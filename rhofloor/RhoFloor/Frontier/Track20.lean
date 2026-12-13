module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic

/-!
# Track 20 (`Track 17B`):
# Complete Rectangular `X * Yᵀ` Codim-`(b - m + 1)` Surjectivity, Sub-`b` Avoiding Witnesses,
# Exact `q² + q` Covers of `Q_3⁻¹(0)` Over Every `𝔽_q`, & Asymptotically Optimal
# `(1 + O(2^{-k})) · 2^{2k}` Odd-`b` Hyperbolic Sheet Covers

100% self-contained Lean 4 formalization importing only Mathlib4
(zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `maxHeartbeats` overrides;
axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`).

## Contents
- **Section 1 — `[FRONTIER B1]` Complete Rectangular `X * Yᵀ` Codim-`(b - m + 1)` Surjectivity,
  Exact `m = 2` Classification, & Universal Sub-`b` Avoiding Witnesses (`2 ≤ m < b`, Every Field `K`):**
  - `rank_one_rigidity_of_hits_all_m_subspaces`: Rank-1 common-column-space rigidity for
    `(b - m + 1)`-dim subspaces of `K^{m×b}` hitting every `m`-subspace of `K^b`.
  - `matmul_surjective_of_codim_le_b_sub_m_add_one`: **Unconditional surjectivity of EVERY
    codim-`≤ b - m + 1` affine sheet (strictly coupled included!)** for all `2 ≤ m < b`
    over every field `K`.
  - `matmul_rect_sheet_cover_lb`: Upgraded `≥ |K|^{b - m + 2}` avoiding sheet-cover lower
    bound over every finite field `𝔽_q` (`2 ≤ m < b`).
  - `matmul_m2_rect_exact_min_avoid_codim`: Complete exact `m = 2` classification
    `minAvoidCodim(2, b, K) = b` for all `b ≥ 3` and every field `K`.
  - `matmul_rect_zero_row_avoiding_witness` & `matmul_rect_upper_triangular_avoiding_witness`:
    Universal codim-`b` witness AND new universal unit-upper-triangular witness of codim
    `(b - m + 1)(b - m + 2)` (`2 ≤ m ≤ b ≤ 2m - 1`), strictly beating `codim = b` whenever
    `(b - m + 1)(b - m + 2) < b` (e.g., `codim = 6 < 7 = b` at `(m = 6, b = 7)`).
- **Section 2 — `[FRONTIER B2]` Exact `q² + q` Covers of `Q_3⁻¹(0)` Over Every `𝔽_q`,
  Universal `𝔽_q` Odd-`b` Upper Bounds, & Asymptotically Optimal `(1 + O(2^{-k})) · 2^{2k}`
  Odd-`b` Hyperbolic Covers Over `𝔽₂`:**
  - `hyperbolic_affine_sheet_lifts_to_linear`: Over every field `K` with `|K| ≥ 3`, every affine
    sheet in `Q_b⁻¹(0)` extends to a linear `b`-dimensional totally singular subspace.
  - `klein_max_isotropic_dichotomy` & `pg3q_line_cover_lb`: Explicit Plücker/Klein point-star
    vs plane-star dichotomy + primal-dual first-moment lower bound `g + ℓ ≥ q² + q`.
  - `hyperbolic_b3_fiber0_cover_ub_general`, `hyperbolic_b3_fiber0_cover_lb_general`,
    `hyperbolic_b3_exact_cover_general`: **Exact minimum cover `q² + q`** for `Q_3⁻¹(0)` over
    every finite field `𝔽_q`.
  - `hyperbolic_spread_extension_step`: Unified arbitrary-`𝔽_q` spread-lifting recursion
    `Q_m → Q_{r + m}` (`q^{r + m - 1} + N - 2` linear sheets preserving a disjoint pair).
  - `hyperbolic_odd_fiber0_cover_ub_fq`: Universal `𝔽_q` all-odd-`b` upper bound
    (`q² + q` at `b = 3`, `q⁴ + q² + q - 2` at `b = 5`).
  - `ip_f2_b5_cover_le_20`, `ip_f2_b5_full_cube_cover_le_51`,
    `ip_f2_odd_fiber0_cover_ub_asymptotic_one`, `ip_f2_odd_full_cube_cover_ub_asymptotic_one`:
    Crushes `Q_5⁻¹(0)` over `𝔽₂` from `24` to **`20`** (`[18, 20]`, full cube `[49, 51]`),
    `Q_7⁻¹(0)` to `82`, `Q_9⁻¹(0)` to `274`, and proves **`cover(Q_{2k+1}⁻¹(0)) ≤ 2^{2k} + 3 · 2^k`**
    (`(1 + O(2^{-k})) · 2^{2k}`) for ALL `k ≥ 1`!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track20

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 1: `[FRONTIER B1]` Complete Rectangular `X * Yᵀ` Surjectivity & Witnesses (`2 ≤ m < b`) -/

section RectangularMatmul

/-- Frobenius inner product on `m × b` matrices over an arbitrary field `K`. -/
def matDot {K : Type*} [Field K] {m b : ℕ} (A B : Matrix (Fin m) (Fin b) K) : K :=
  ∑ i : Fin m, ∑ j : Fin b, A i j * B i j

lemma matDot_add_right {K : Type*} [Field K] {m b : ℕ}
    (A B₁ B₂ : Matrix (Fin m) (Fin b) K) :
    matDot A (B₁ + B₂) = matDot A B₁ + matDot A B₂ := by
  simp only [matDot, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma matDot_smul_right {K : Type*} [Field K] {m b : ℕ}
    (A B : Matrix (Fin m) (Fin b) K) (t : K) :
    matDot A (t • B) = t * matDot A B := by
  simp only [matDot, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma matDot_comm {K : Type*} [Field K] {m b : ℕ}
    (A B : Matrix (Fin m) (Fin b) K) :
    matDot A B = matDot B A := by
  unfold matDot
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma matDot_transpose_mul_eq {K : Type*} [Field K] {m b : ℕ}
    (C : Matrix (Fin m) (Fin m) K) (X B : Matrix (Fin m) (Fin b) K) :
    matDot (Cᵀ * X) B = matDot C (X * Bᵀ) := by
  unfold matDot
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  calc (∑ j : Fin m, ∑ k : Fin b, ∑ i : Fin m, C i j * X i k * B j k)
      = ∑ j : Fin m, ∑ i : Fin m, ∑ k : Fin b, C i j * X i k * B j k :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin b, C i j * X i k * B j k := Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin b, C i j * (X i k * B j k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring

/-- Every `d`-dimensional subspace `U ≤ K^{m × b}` has a subspace `H ≤ K^b` of dimension `≤ d`
such that every nonzero matrix `M ∈ U` has at least one nonzero row lying in `H`. -/
lemma row_filtration_hitting_subspace {K : Type*} [Field K] {m b : ℕ}
    (U : Submodule K (Matrix (Fin m) (Fin b) K)) :
    ∃ H : Submodule K (Fin b → K),
      finrank K H ≤ finrank K U ∧
      ∀ M ∈ U, M ≠ 0 → ∃ j : Fin m, M j ≠ 0 ∧ M j ∈ H := by
  classical
  let F : ℕ → Submodule K (Matrix (Fin m) (Fin b) K) := fun r =>
    { carrier := { M | M ∈ U ∧ ∀ j : Fin m, j.1 < r → M j = 0 }
      zero_mem' := ⟨U.zero_mem, fun _ _ => rfl⟩
      add_mem' := fun {M₁ M₂} h₁ h₂ => ⟨U.add_mem h₁.1 h₂.1, fun j hj => by
        change M₁ j + M₂ j = 0; rw [h₁.2 j hj, h₂.2 j hj, add_zero]⟩
      smul_mem' := fun c {M} hM => ⟨U.smul_mem c hM.1, fun j hj => by
        change c • M j = 0; rw [hM.2 j hj, smul_zero]⟩ }
  have hF0 : F 0 = U := by
    ext M; simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, fun _ hj => by omega⟩⟩
  have hFm : F m = ⊥ := by
    ext M; simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      Submodule.mem_bot]
    exact ⟨fun h => Matrix.ext fun j t => congrFun (h.2 j j.isLt) t,
      fun h => by subst h; exact ⟨U.zero_mem, fun _ _ => rfl⟩⟩
  have hex_H : ∀ r ≤ m, ∃ H : Submodule K (Fin b → K),
      finrank K H + finrank K (F r) ≤ finrank K U ∧
      ∀ M ∈ U, M ∉ F r → ∃ j : Fin m, M j ≠ 0 ∧ M j ∈ H := by
    intro r
    induction r with
    | zero =>
      intro _; exact ⟨⊥, by rw [finrank_bot, zero_add, hF0],
        fun M hM hnot => by rw [hF0] at hnot; exact absurd hM hnot⟩
    | succ r ih =>
      intro hr
      obtain ⟨Hr, hdimHr, hpropHr⟩ := ih (by omega)
      let i : Fin m := ⟨r, by omega⟩
      let rowMap : F r →ₗ[K] (Fin b → K) :=
        { toFun := fun M => M.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let Hi : Submodule K (Fin b → K) := LinearMap.range rowMap
      let eKer : LinearMap.ker rowMap ≃ₗ[K] F (r + 1) :=
        { toFun := fun M => ⟨M.1.1, M.1.2.1, fun j hj => by
            by_cases hlt : j.1 < r
            · exact M.1.2.2 j hlt
            · have hji : j = i := Fin.ext (by dsimp only [i]; omega)
              subst hji; exact M.2⟩
          invFun := fun M => ⟨⟨M.1, M.2.1, fun j hj => M.2.2 j (by omega)⟩, M.2.2 i (by simp [i])⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hstep : finrank K Hi + finrank K (F (r + 1)) = finrank K (F r) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker rowMap
        rwa [eKer.finrank_eq] at hrn
      refine ⟨Hr ⊔ Hi, ?_, fun M hMU hnot => ?_⟩
      · have := Submodule.finrank_sup_add_finrank_inf_eq Hr Hi; omega
      · by_cases hMr : M ∈ F r
        · have hMi_ne : M i ≠ 0 := by
            intro hMi0; apply hnot
            refine ⟨hMU, fun j hj => ?_⟩
            by_cases hlt : j.1 < r
            · exact hMr.2 j hlt
            · have hji : j = i := Fin.ext (by dsimp only [i]; omega)
              subst hji; exact hMi0
          exact ⟨i, hMi_ne, Submodule.mem_sup_right ⟨⟨M, hMr⟩, rfl⟩⟩
        · obtain ⟨j, hjne, hjHr⟩ := hpropHr M hMU hMr
          exact ⟨j, hjne, Submodule.mem_sup_left hjHr⟩
  obtain ⟨H, hdimH', hHprop⟩ := hex_H m (le_refl m)
  refine ⟨H, by rw [hFm, finrank_bot, add_zero] at hdimH'; exact hdimH', fun M hM hne => ?_⟩
  exact hHprop M hM (by rw [hFm, Submodule.mem_bot]; exact hne)

/-- Any subspace `U ≤ K^{m × b}` of dimension `≤ b - m` is avoided by some `m`-dimensional
subspace `S ≤ K^b` (no nonzero `M ∈ U` has all rows in `S`). -/
lemma exists_m_subspace_avoiding_of_finrank_le {K : Type*} [Field K] {m b : ℕ}
    (hmb : m ≤ b) (U : Submodule K (Matrix (Fin m) (Fin b) K))
    (hU : finrank K U ≤ b - m) :
    ∃ S : Submodule K (Fin b → K),
      finrank K S = m ∧ ∀ M ∈ U, (∀ i : Fin m, M i ∈ S) → M = 0 := by
  classical
  obtain ⟨H, hdimH, hHprop⟩ := row_filtration_hitting_subspace U
  obtain ⟨C, hHC⟩ := Submodule.exists_isCompl H
  have hdimC : m ≤ finrank K C := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq H C
    rw [hHC.sup_eq_top, hHC.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
    have hdimV : finrank K (Fin b → K) = b := by simp
    rw [hdimV] at hsum; omega
  -- Extract an `m`-dimensional subspace `S ≤ C` via a basis of `C`.
  let eC : (Fin (finrank K C) → K) ≃ₗ[K] C := (Module.finBasis K C).equivFun.symm
  let inc : (Fin m → K) →ₗ[K] (Fin (finrank K C) → K) :=
    { toFun := fun v j => if hj : j.1 < m then v ⟨j.1, hj⟩ else 0
      map_add' := fun u v => by ext j; by_cases hj : j.1 < m <;> simp [hj]
      map_smul' := fun c v => by ext j; by_cases hj : j.1 < m <;> simp [hj] }
  have hinc_inj : Function.Injective inc := by
    intro u v huv; funext i
    have h := congrFun huv ⟨i.1, by omega⟩
    simpa [inc, i.isLt] using h
  let φ : (Fin m → K) →ₗ[K] (Fin b → K) := C.subtype.comp (eC.toLinearMap.comp inc)
  have hφ_inj : Function.Injective φ :=
    (Subtype.val_injective).comp (eC.injective.comp hinc_inj)
  let S : Submodule K (Fin b → K) := LinearMap.range φ
  have hS_dim : finrank K S = m := by
    rw [LinearMap.finrank_range_of_inj hφ_inj]; simp
  have hS_le_C : S ≤ C := by
    rintro v ⟨u, rfl⟩; exact (eC (inc u)).2
  refine ⟨S, hS_dim, fun M hMU hrows => ?_⟩
  by_contra hMne
  obtain ⟨j, hjne, hjH⟩ := hHprop M hMU hMne
  have hjinf : M j ∈ H ⊓ C := ⟨hjH, hS_le_C (hrows j)⟩
  rw [hHC.inf_eq_bot, Submodule.mem_bot] at hjinf
  exact hjne hjinf

/-- **`[ADVANCE B1.1 — RANK-1 COMMON-COLUMN-SPACE RIGIDITY]`:**
Over **EVERY** field `K` and all `1 ≤ m < b`, if a `(b - m + 1)`-dimensional subspace
`V ≤ K^{m × b}` contains a nonzero matrix with all rows in `S` for EVERY `m`-dimensional
subspace `S ≤ K^b`, then all matrices in `V` have rank `≤ 1` sharing a **single** 1-dimensional
column space `K · u` (`∀ M ∈ V, ∃ w, ∀ i j, M i j = u i * w j`)! -/
theorem rank_one_rigidity_of_hits_all_m_subspaces {K : Type*} [Field K] {m b : ℕ}
    (_hm : 1 ≤ m) (hmb : m < b)
    (V : Submodule K (Matrix (Fin m) (Fin b) K))
    (hVdim : finrank K V = b - m + 1)
    (hhits : ∀ S : Submodule K (Fin b → K), finrank K S = m →
      ∃ M ∈ V, M ≠ 0 ∧ ∀ i : Fin m, M i ∈ S) :
    ∃ u : Fin m → K, u ≠ 0 ∧
      ∀ M ∈ V, ∃ w : Fin b → K, ∀ i j, M i j = u i * w j := by
  classical
  -- Step 1: For EVERY `n₀ : Fin b → K`, `finrank {M *ᵥ n₀ : M ∈ V} ≤ 1`!
  have hcol_le_one : ∀ n₀ : Fin b → K,
      finrank K (LinearMap.range
        ({ toFun := fun M : V => M.1.mulVec n₀
           map_add' := fun M₁ M₂ => by
             change (M₁.1 + M₂.1).mulVec n₀ = M₁.1.mulVec n₀ + M₂.1.mulVec n₀
             exact Matrix.add_mulVec M₁.1 M₂.1 n₀
           map_smul' := fun c M => by
             change (c • M.1).mulVec n₀ = c • M.1.mulVec n₀
             exact Matrix.smul_mulVec c M.1 n₀ } : V →ₗ[K] (Fin m → K))) ≤ 1 := by
    intro n₀
    let eval : V →ₗ[K] (Fin m → K) :=
      { toFun := fun M => M.1.mulVec n₀
        map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁.1 M₂.1 n₀
        map_smul' := fun c M => Matrix.smul_mulVec c M.1 n₀ }
    by_cases hn₀ : n₀ = 0
    · subst hn₀
      have hrg : LinearMap.range eval = ⊥ := by
        rw [Submodule.eq_bot_iff]; rintro _ ⟨M, rfl⟩; simp [eval]
      rw [hrg, finrank_bot]; omega
    · -- Hyperplane `H_n₀ := {v : Fin b → K | dotProduct v n₀ = 0}` has dimension `b - 1 ≥ m`.
      let dotL : (Fin b → K) →ₗ[K] K :=
        { toFun := fun v => dotProduct v n₀
          map_add' := fun _ _ => add_dotProduct _ _ _
          map_smul' := fun _ _ => by simp [smul_dotProduct] }
      have hdot_surj : Function.Surjective dotL := by
        have hex : ∃ j : Fin b, n₀ j ≠ 0 := by
          by_contra hall; push Not at hall; exact hn₀ (funext hall)
        obtain ⟨j, hj⟩ := hex
        intro c
        refine ⟨Pi.single j (c * (n₀ j)⁻¹), ?_⟩
        change dotProduct (Pi.single j (c * (n₀ j)⁻¹)) n₀ = c
        rw [single_dotProduct, mul_assoc, inv_mul_cancel₀ hj, mul_one]
      let Hn : Submodule K (Fin b → K) := LinearMap.ker dotL
      have hHn_dim : finrank K Hn = b - 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker dotL
        rw [LinearMap.range_eq_top.mpr hdot_surj, finrank_top, Module.finrank_self] at hrn
        have hdimV : finrank K (Fin b → K) = b := by simp
        rw [hdimV] at hrn; dsimp only [Hn]; omega
      let eH : Hn ≃ₗ[K] (Fin (b - 1) → K) :=
        LinearEquiv.ofFinrankEq Hn (Fin (b - 1) → K) (by simp [hHn_dim])
      -- Embed `ker eval` into `Matrix (Fin m) (Fin (b - 1)) K`!
      let emb : LinearMap.ker eval →ₗ[K] Matrix (Fin m) (Fin (b - 1)) K :=
        { toFun := fun M => Matrix.of fun i =>
            eH ⟨M.1.1 i, by
              change dotProduct (M.1.1 i) n₀ = 0
              exact congrFun M.2 i⟩
          map_add' := fun M₁ M₂ => by
            ext i j
            have : (⟨(M₁.1.1 + M₂.1.1) i, _⟩ : Hn) =
                ⟨M₁.1.1 i, by exact congrFun M₁.2 i⟩ + ⟨M₂.1.1 i, by exact congrFun M₂.2 i⟩ := rfl
            change eH ⟨(M₁.1.1 + M₂.1.1) i, _⟩ j = eH _ j + eH _ j
            rw [this, map_add]; rfl
          map_smul' := fun c M => by
            ext i j
            have : (⟨(c • M.1.1) i, _⟩ : Hn) = c • ⟨M.1.1 i, by exact congrFun M.2 i⟩ := rfl
            change eH ⟨(c • M.1.1) i, _⟩ j = c * eH _ j
            rw [this, map_smul]; rfl }
      have hemb_inj : Function.Injective emb := by
        intro M₁ M₂ hEq
        apply Subtype.ext; apply Subtype.ext; ext i j
        have hi : eH ⟨M₁.1.1 i, congrFun M₁.2 i⟩ = eH ⟨M₂.1.1 i, congrFun M₂.2 i⟩ :=
          funext fun t => congrFun (congrFun hEq i) t
        have := congrArg Subtype.val (eH.injective hi)
        exact congrFun this j
      -- Show `finrank (ker eval) ≥ b - m` by contradiction against `exists_m_subspace_avoiding_of_finrank_le`!
      have hker_ge : b - m ≤ finrank K (LinearMap.ker eval) := by
        by_contra hlt; push Not at hlt
        have hrg_dim : finrank K (LinearMap.range emb) ≤ (b - 1) - m := by
          rw [LinearMap.finrank_range_of_inj hemb_inj]; omega
        obtain ⟨S', hS'_dim, hS'_avoid⟩ :=
          exists_m_subspace_avoiding_of_finrank_le (by omega : m ≤ b - 1) (LinearMap.range emb) hrg_dim
        -- Pull `S'` back to an `m`-subspace `S ≤ Hn ≤ K^b`!
        let S : Submodule K (Fin b → K) := (S'.map eH.symm.toLinearMap).map Hn.subtype
        have hS_dim : finrank K S = m := by
          rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq, hS'_dim]
        obtain ⟨M, hMV, hMne, hMrows⟩ := hhits S hS_dim
        have hMker : (⟨M, hMV⟩ : V) ∈ LinearMap.ker eval := by
          change M.mulVec n₀ = 0
          funext i
          obtain ⟨v, ⟨v', _, rfl⟩, hv⟩ := hMrows i
          have hmemHn : M i ∈ Hn := by rw [← hv]; exact (eH.symm v').2
          exact hmemHn
        have hemb_rows : ∀ i : Fin m, emb ⟨⟨M, hMV⟩, hMker⟩ i ∈ S' := by
          intro i
          obtain ⟨v, ⟨v', hv'S', rfl⟩, hv⟩ := hMrows i
          have heqH : (⟨M i, congrFun hMker i⟩ : Hn) = eH.symm v' := Subtype.ext hv.symm
          change eH ⟨M i, congrFun hMker i⟩ ∈ S'
          rw [heqH, eH.apply_symm_apply]; exact hv'S'
        have h0 := hS'_avoid (emb ⟨⟨M, hMV⟩, hMker⟩) ⟨⟨⟨M, hMV⟩, hMker⟩, rfl⟩ hemb_rows
        have hM0 : (⟨⟨M, hMV⟩, hMker⟩ : LinearMap.ker eval) = 0 := hemb_inj (h0.trans (map_zero emb).symm)
        exact hMne (congrArg (fun x : LinearMap.ker eval => x.1.1) hM0)
      have hrn := LinearMap.finrank_range_add_finrank_ker eval
      rw [hVdim] at hrn
      have heval_le : finrank K (LinearMap.range eval) ≤ 1 := by omega
      exact heval_le
  -- Helper: from `hcol_le_one n`, if `M₁ ∈ V`, `M₂ ∈ V`, and `M₁ *ᵥ n ≠ 0`, then `∃ c, M₂ *ᵥ n = c • (M₁ *ᵥ n)`!
  have hprop_col : ∀ (M₁ M₂ : Matrix (Fin m) (Fin b) K), M₁ ∈ V → M₂ ∈ V →
      ∀ n : Fin b → K, M₁.mulVec n ≠ 0 → ∃ c : K, M₂.mulVec n = c • M₁.mulVec n := by
    intro M₁ M₂ hM₁ hM₂ n hne
    let eval : V →ₗ[K] (Fin m → K) :=
      { toFun := fun M => M.1.mulVec n
        map_add' := fun A B => Matrix.add_mulVec A.1 B.1 n
        map_smul' := fun c A => Matrix.smul_mulVec c A.1 n }
    have hdim1 : finrank K (LinearMap.range eval) ≤ 1 := hcol_le_one n
    let L : Submodule K (Fin m → K) := Submodule.span K {M₁.mulVec n}
    have hL_le : L ≤ LinearMap.range eval :=
      Submodule.span_le.mpr (by rintro v rfl; exact ⟨⟨M₁, hM₁⟩, rfl⟩)
    have hL_dim : finrank K L = 1 := finrank_span_singleton hne
    have hL_eq : L = LinearMap.range eval :=
      Submodule.eq_of_le_of_finrank_eq hL_le (le_antisymm (Submodule.finrank_mono hL_le) (by omega))
    have hmem : M₂.mulVec n ∈ L := hL_eq.symm ▸ ⟨⟨M₂, hM₂⟩, rfl⟩
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc.symm⟩
  -- Step 2: Every `M₁ ∈ V` has rank `≤ 1` (all `M₁ *ᵥ n` are pairwise proportional)!
  have hrank1 : ∀ M₁ ∈ V, ∀ n₁ n₂ : Fin b → K, M₁.mulVec n₁ ≠ 0 →
      ∃ c : K, M₁.mulVec n₂ = c • M₁.mulVec n₁ := by
    intro M₁ hM₁ n₁ n₂ hv₁_ne
    by_contra hnot
    -- `v₁ = M₁ *ᵥ n₁` and `v₂ = M₁ *ᵥ n₂` are linearly independent!
    let v₁ := M₁.mulVec n₁
    let v₂ := M₁.mulVec n₂
    have hind : ∀ a c : K, a • v₁ + c • v₂ = 0 → a = 0 ∧ c = 0 := by
      intro a c hac
      by_cases hc : c = 0
      · subst hc; simp only [zero_smul, add_zero] at hac
        exact ⟨(smul_eq_zero.mp hac).resolve_right hv₁_ne, rfl⟩
      · exfalso; apply hnot
        refine ⟨-(c⁻¹ * a), ?_⟩
        have h1 : c • v₂ = (-a) • v₁ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hac
        calc v₂ = c⁻¹ • (c • v₂) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          _ = c⁻¹ • ((-a) • v₁) := by rw [h1]
          _ = (-(c⁻¹ * a)) • v₁ := by rw [smul_smul, mul_neg]
    have hv₂_ne : v₂ ≠ 0 := fun h0 => hnot ⟨0, by change v₂ = 0 • v₁; simp [h0]⟩
    have hv12_ne : v₁ + v₂ ≠ 0 := fun h0 => by
      have h := hind 1 1 (by simpa using h0)
      exact one_ne_zero h.1
    -- Since `finrank K V = b - m + 1 ≥ 2`, pick `M₂ ∈ V \ span {M₁}`!
    have hexM₂ : ∃ M₂ ∈ V, ∀ lam : K, M₂ ≠ lam • M₁ := by
      have hM₁_ne : M₁ ≠ 0 := fun h0 => hv₁_ne (by simp [h0])
      let S₁ : Submodule K V := Submodule.span K {⟨M₁, hM₁⟩}
      have hS₁_lt : S₁ ≠ ⊤ := by
        intro htop
        have h1 : finrank K S₁ = 1 := finrank_span_singleton (fun h => hM₁_ne (congrArg Subtype.val h))
        rw [htop, finrank_top, hVdim] at h1; omega
      have hex : ∃ x : V, x ∉ S₁ := by
        by_contra hall; push Not at hall
        exact hS₁_lt (Submodule.eq_top_iff'.mpr hall)
      obtain ⟨⟨M₂, hM₂⟩, hnotS⟩ := hex
      refine ⟨M₂, hM₂, fun lam hlam => hnotS ?_⟩
      rw [Submodule.mem_span_singleton]
      exact ⟨lam, Subtype.ext hlam.symm⟩
    obtain ⟨M₂, hM₂, hM₂_ind⟩ := hexM₂
    obtain ⟨lam1, hlam1⟩ := hprop_col M₁ M₂ hM₁ hM₂ n₁ hv₁_ne
    obtain ⟨lam2, hlam2⟩ := hprop_col M₁ M₂ hM₁ hM₂ n₂ hv₂_ne
    obtain ⟨mu, hmu⟩ := hprop_col M₁ M₂ hM₁ hM₂ (n₁ + n₂) (by rw [Matrix.mulVec_add]; exact hv12_ne)
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hlam1, hlam2, smul_add] at hmu
    have hlam_eq : lam1 = lam2 := by
      have h0 : (lam1 - mu) • v₁ + (lam2 - mu) • v₂ = 0 := by
        rw [sub_smul, sub_smul]
        have hsub : (lam1 • v₁ + lam2 • v₂) - (mu • v₁ + mu • v₂) = 0 := sub_eq_zero.mpr hmu
        calc (lam1 • v₁ - mu • v₁) + (lam2 • v₂ - mu • v₂)
            = (lam1 • v₁ + lam2 • v₂) - (mu • v₁ + mu • v₂) := by abel
          _ = 0 := hsub
      have h := hind (lam1 - mu) (lam2 - mu) h0
      have h1 : lam1 = mu := sub_eq_zero.mp h.1
      have h2 : lam2 = mu := sub_eq_zero.mp h.2
      exact h1.trans h2.symm
    let M₃ : Matrix (Fin m) (Fin b) K := M₂ - lam1 • M₁
    have hM₃_mem : M₃ ∈ V := V.sub_mem hM₂ (V.smul_mem lam1 hM₁)
    have hM₃_ne : M₃ ≠ 0 := fun h0 => hM₂_ind lam1 (sub_eq_zero.mp h0)
    have hex_n₃ : ∃ n₃ : Fin b → K, M₃.mulVec n₃ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hM₃_ne; ext i j
      have h := congrFun (hall (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using h
    obtain ⟨n₃, hw_ne⟩ := hex_n₃
    let w := M₃.mulVec n₃
    have hM₃_n₁ : M₃.mulVec n₁ = 0 := by
      simp only [M₃, Matrix.sub_mulVec, Matrix.smul_mulVec, hlam1, sub_self]
    have hM₃_n₂ : M₃.mulVec n₂ = 0 := by
      simp only [M₃, Matrix.sub_mulVec, Matrix.smul_mulVec, hlam2, hlam_eq, sub_self]
    obtain ⟨a₀, ha₀⟩ := hprop_col M₃ M₁ hM₃_mem hM₁ n₃ hw_ne
    obtain ⟨a₁, ha₁⟩ := hprop_col M₃ M₁ hM₃_mem hM₁ (n₁ + n₃) (by
      rw [Matrix.mulVec_add, hM₃_n₁, zero_add]; exact hw_ne)
    obtain ⟨a₂, ha₂⟩ := hprop_col M₃ M₁ hM₃_mem hM₁ (n₂ + n₃) (by
      rw [Matrix.mulVec_add, hM₃_n₂, zero_add]; exact hw_ne)
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hM₃_n₁, zero_add, ha₀] at ha₁
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hM₃_n₂, zero_add, ha₀] at ha₂
    have hv₁_w : v₁ = (a₁ - a₀) • w := by
      rw [sub_smul]; change v₁ = a₁ • w - a₀ • w
      calc v₁ = (v₁ + a₀ • w) - a₀ • w := by abel
        _ = a₁ • w - a₀ • w := by rw [ha₁]
    have hv₂_w : v₂ = (a₂ - a₀) • w := by
      rw [sub_smul]; change v₂ = a₂ • w - a₀ • w
      calc v₂ = (v₂ + a₀ • w) - a₀ • w := by abel
        _ = a₂ • w - a₀ • w := by rw [ha₂]
    have hdep : (a₂ - a₀) • v₁ + (-(a₁ - a₀)) • v₂ = 0 := by
      rw [hv₁_w, hv₂_w, smul_smul, smul_smul, ← add_smul]
      have : (a₂ - a₀) * (a₁ - a₀) + -(a₁ - a₀) * (a₂ - a₀) = 0 := by ring
      rw [this, zero_smul]
    have h0 := hind (a₂ - a₀) (-(a₁ - a₀)) hdep
    have ha10 : a₁ - a₀ = 0 := neg_eq_zero.mp h0.2
    rw [ha10, zero_smul] at hv₁_w
    exact hv₁_ne hv₁_w
  -- Step 3: Pick `M₁ ∈ V \ {0}` and `u := M₁ *ᵥ n₁ ≠ 0`; show EVERY `M ∈ V` has all columns in `K · u`!
  have hV_ne_bot : V ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hVdim; omega
  obtain ⟨M₁, hM₁, hM₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne_bot
  have hex_n₁ : ∃ n₁ : Fin b → K, M₁.mulVec n₁ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hM₁_ne; ext i j
    have h := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using h
  obtain ⟨n₁, hu_ne⟩ := hex_n₁
  let u : Fin m → K := M₁.mulVec n₁
  have hex_i₀ : ∃ i₀ : Fin m, u i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu_ne (funext hall)
  obtain ⟨i₀, hui₀⟩ := hex_i₀
  refine ⟨u, hu_ne, fun M hM => ?_⟩
  have hcol_in_u : ∀ n : Fin b → K, ∃ c : K, M.mulVec n = c • u := by
    intro n
    by_cases h1 : M₁.mulVec n = 0
    · have h12 : M₁.mulVec (n + n₁) ≠ 0 := by
        rw [Matrix.mulVec_add, h1, zero_add]; exact hu_ne
      obtain ⟨c₁, hc₁⟩ := hprop_col M₁ M hM₁ hM (n + n₁) h12
      obtain ⟨c₂, hc₂⟩ := hprop_col M₁ M hM₁ hM n₁ hu_ne
      rw [Matrix.mulVec_add, Matrix.mulVec_add, h1, zero_add] at hc₁
      refine ⟨c₁ - c₂, ?_⟩
      rw [sub_smul]
      calc M.mulVec n = (M.mulVec n + M.mulVec n₁) - M.mulVec n₁ := by abel
        _ = c₁ • u - c₂ • u := by rw [hc₁, hc₂]
    · obtain ⟨c₁, hc₁⟩ := hprop_col M₁ M hM₁ hM n h1
      obtain ⟨c₂, hc₂⟩ := hrank1 M₁ hM₁ n₁ n hu_ne
      exact ⟨c₁ * c₂, by rw [hc₁, hc₂, smul_smul]⟩
  refine ⟨fun j => M i₀ j * (u i₀)⁻¹, fun i j => ?_⟩
  obtain ⟨c, hc⟩ := hcol_in_u (Pi.single j 1)
  have hMi : M i j = c * u i := by
    have h := congrFun hc i
    simpa [Matrix.mulVec_single] using h
  have hMi₀ : M i₀ j = c * u i₀ := by
    have h := congrFun hc i₀
    simpa [Matrix.mulVec_single] using h
  change M i j = u i * (M i₀ j * (u i₀)⁻¹)
  rw [hMi, hMi₀]
  field_simp [hui₀]

/-- Helper: given any nonzero `u : Fin m → K`, there exists an invertible matrix `P ∈ (Mat_m(K))ˣ`
whose row `0` equals `u`! -/
private lemma exists_unit_matrix_row_zero {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → K) (hu : u ≠ 0) :
    ∃ P : (Matrix (Fin m) (Fin m) K)ˣ, P.1 ⟨0, hm⟩ = u := by
  classical
  -- Extend `{u}` to a basis of `Fin m → K` via `Submodule.exists_isCompl`!
  let L : Submodule K (Fin m → K) := Submodule.span K {u}
  have hL_dim : finrank K L = 1 := finrank_span_singleton hu
  obtain ⟨C, hLC⟩ := Submodule.exists_isCompl L
  have hC_dim : finrank K C = m - 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L C
    rw [hLC.sup_eq_top, hLC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hL_dim] at h
    have hV : finrank K (Fin m → K) = m := by simp
    rw [hV] at h; omega
  let bC : Module.Basis (Fin (m - 1)) K C := (Module.finBasis K C).reindex (finCongr hC_dim)
  let Pmat : Matrix (Fin m) (Fin m) K := Matrix.of fun i =>
    if hi : i.1 = 0 then u else (bC ⟨i.1 - 1, by omega⟩).1
  have hP_row0 : Pmat ⟨0, hm⟩ = u := by
    funext j; simp [Pmat]
  -- Show rows of `Pmat` are linearly independent, hence `Pmat.det ≠ 0`!
  have hlin : LinearIndependent K (fun i : Fin m => Pmat i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let i0 : Fin m := ⟨0, hm⟩
    have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin m => g i • Pmat i) (Finset.mem_univ i0)
    rw [hg] at hsplit
    have hmemL : g i0 • Pmat i0 ∈ L := by
      have : Pmat i0 = u := hP_row0
      rw [this]; exact L.smul_mem (g i0) (Submodule.subset_span rfl)
    have hmemC : ∑ i ∈ Finset.univ.erase i0, g i • Pmat i ∈ C := by
      refine C.sum_mem fun i hi => ?_
      have hne0 : i.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hi (Fin.ext h0)
      have hPi : Pmat i = (bC ⟨i.1 - 1, by omega⟩).1 := by funext j; simp [Pmat, hne0]
      rw [hPi]; exact C.smul_mem (g i) (bC ⟨i.1 - 1, by omega⟩).2
    have h0L : g i0 • Pmat i0 = 0 := by
      have heq : g i0 • Pmat i0 = -(∑ i ∈ Finset.univ.erase i0, g i • Pmat i) :=
        eq_neg_of_add_eq_zero_left hsplit
      have hinf : g i0 • Pmat i0 ∈ L ⊓ C := ⟨hmemL, heq ▸ C.neg_mem hmemC⟩
      rw [hLC.inf_eq_bot, Submodule.mem_bot] at hinf; exact hinf
    have hg0 : g i0 = 0 := (smul_eq_zero.mp (by rwa [hP_row0] at h0L)).resolve_right hu
    have hsumC0 : (∑ j : Fin (m - 1), g ⟨j.1 + 1, by omega⟩ • bC j) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      have hsum_er : ∑ i ∈ Finset.univ.erase i0, g i • Pmat i = 0 := by
        rw [h0L, zero_add] at hsplit; exact hsplit
      rw [← hsum_er]
      refine Finset.sum_nbij (fun j : Fin (m - 1) => (⟨j.1 + 1, by omega⟩ : Fin m))
        (fun j _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega, Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi => by
          have hne0 : i.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hi (Fin.ext h0)
          exact ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun j _ => by
          have hne0 : j.1 + 1 ≠ 0 := by omega
          have hP : Pmat ⟨j.1 + 1, by omega⟩ = (bC j).1 := by
            funext t; simp [Pmat]
          change (g ⟨j.1 + 1, by omega⟩ • bC j).1 = g ⟨j.1 + 1, by omega⟩ • Pmat ⟨j.1 + 1, by omega⟩
          rw [SetLike.val_smul, hP])
    have hg_rest : ∀ j : Fin (m - 1), g ⟨j.1 + 1, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp bC.linearIndependent _ hsumC0
    intro i
    by_cases hi0 : i.1 = 0
    · exact (Fin.ext hi0 : i = i0) ▸ hg0
    · have : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]; exact hg_rest ⟨i.1 - 1, by omega⟩
  -- `Pmat` has linearly independent rows, so `Pmatᵀ` has `mulVec` injective, hence `Pmat` is a unit!
  have hmul_inj : Function.Injective Pmatᵀ.mulVec := by
    change Function.Injective (Matrix.mulVecLin Pmatᵀ)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h0 : ∑ i : Fin m, v i • Pmat i = 0 := by
      funext j
      have hj := congrFun hv j
      have hj' : ∑ x : Fin m, v x * Pmat x j = 0 := by
        simpa [Matrix.mulVecLin_apply, Matrix.vecMul, dotProduct] using hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj'
    exact funext (Fintype.linearIndependent_iff.mp hlin v h0)
  have hdet_ne : Pmat.det ≠ 0 := by
    intro hd
    have hdT : Pmatᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdT
    exact hv_ne (hmul_inj (by rw [hv0, Matrix.mulVec_zero]))
  let Punit : (Matrix (Fin m) (Fin m) K)ˣ :=
    (Matrix.isUnit_iff_isUnit_det Pmat).mpr (isUnit_iff_ne_zero.mpr hdet_ne) |>.unit
  exact ⟨Punit, hP_row0⟩

/-- Helper: given `k` linearly independent vectors `v_1, …, v_k ∈ K^b`, the map
`y ↦ (dotProduct (v r) y)_r : K^b →ₗ K^k` is surjective. -/
private lemma dotProduct_map_surjective_of_linearIndependent {K : Type*} [Field K] {k b : ℕ}
    (v : Fin k → (Fin b → K)) (hv : LinearIndependent K v) :
    Function.Surjective
      ({ toFun := fun y r => dotProduct (v r) y
         map_add' := fun _ _ => funext fun r => dotProduct_add _ _ _
         map_smul' := fun _ _ => funext fun r => by simp [dotProduct_smul] } :
        (Fin b → K) →ₗ[K] (Fin k → K)) := by
  classical
  let φ : (Fin b → K) →ₗ[K] (Fin k → K) :=
    { toFun := fun y r => dotProduct (v r) y
      map_add' := fun _ _ => funext fun r => dotProduct_add _ _ _
      map_smul' := fun _ _ => funext fun r => by simp [dotProduct_smul] }
  by_contra hns
  have hne : LinearMap.range φ ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.mp h)
  have hqpos : 0 < finrank K ((Fin k → K) ⧸ LinearMap.range φ) := by
    by_contra h0; push Not at h0
    have hsub := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
    have : finrank K ((Fin k → K) ⧸ LinearMap.range φ) = 0 := by omega
    rw [this, zero_add] at hsub
    exact hne (Submodule.eq_top_of_finrank_eq hsub)
  let Bq := Module.Basis.ofVectorSpace K ((Fin k → K) ⧸ LinearMap.range φ)
  have hneIdx : Nonempty (Module.Basis.ofVectorSpaceIndex K ((Fin k → K) ⧸ LinearMap.range φ)) := by
    by_contra hE; rw [not_nonempty_iff] at hE
    have := Module.finrank_eq_card_basis Bq; simp at this; omega
  obtain ⟨idx⟩ := hneIdx
  let ψ : (Fin k → K) →ₗ[K] K := (Bq.coord idx).comp (LinearMap.range φ).mkQ
  let c : Fin k → K := fun r => ψ (Pi.single r 1)
  have hψ_dot : ∀ w : Fin k → K, ψ w = dotProduct c w := by
    intro w
    have hw : w = ∑ r : Fin k, w r • Pi.single r (1 : K) := by
      funext s; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]; unfold dotProduct
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h1 : Bq.coord idx (Bq idx) = 1 := by simp
    obtain ⟨w, hw⟩ := Submodule.mkQ_surjective (LinearMap.range φ) (Bq idx)
    have h0 : ψ w = 0 := by rw [hψ_dot, hc0, zero_dotProduct]
    change Bq.coord idx ((LinearMap.range φ).mkQ w) = 0 at h0
    rw [hw, h1] at h0; exact one_ne_zero h0
  have hcomb : ∑ r : Fin k, c r • v r = 0 := by
    funext j
    have hφ : ψ (φ (Pi.single j 1)) = 0 := by
      change Bq.coord idx ((LinearMap.range φ).mkQ (φ (Pi.single j 1))) = 0
      have : (LinearMap.range φ).mkQ (φ (Pi.single j 1)) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨Pi.single j 1, rfl⟩
      rw [this, map_zero]
    rw [hψ_dot] at hφ
    have hφ' : ∑ r : Fin k, c r * v r j = 0 := by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct] at hφ
      rw [← hφ]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hφ'
  exact hc_ne (funext (Fintype.linearIndependent_iff.mp hv c hcomb))

/-- Helper: given a nondegenerate pairing on `A₁ × A₂` (`A₁, A₂ ≤ K^b`, `dim A₁ ≥ r`),
any `r × r` target matrix `M` can be realized as `(x_i · y_j)` with `x_i ∈ A₁, y_j ∈ A₂`! -/
private lemma nondegenerate_subspaces_realize_matrix {K : Type*} [Field K] {b r : ℕ}
    (A₁ A₂ : Submodule K (Fin b → K))
    (hdim₁ : r ≤ finrank K A₁)
    (hnd : ∀ v ∈ A₁, (∀ w ∈ A₂, dotProduct v w = 0) → v = 0)
    (M : Matrix (Fin r) (Fin r) K) :
    ∃ (x y : Fin r → (Fin b → K)),
      (∀ i, x i ∈ A₁) ∧ (∀ j, y j ∈ A₂) ∧ ∀ i j, dotProduct (x i) (y j) = M i j := by
  classical
  let bA₁ := Module.finBasis K A₁
  let x : Fin r → (Fin b → K) := fun i => (bA₁ ⟨i.1, by omega⟩).1
  have hx_mem : ∀ i, x i ∈ A₁ := fun i => (bA₁ ⟨i.1, by omega⟩).2
  have hx_ind : LinearIndependent K x := by
    have hinj : Function.Injective (fun i : Fin r => (⟨i.1, by omega⟩ : Fin (finrank K A₁))) :=
      fun i₁ i₂ h => Fin.ext (by simpa using congrArg Fin.val h)
    have hsub : LinearIndependent K (fun i : Fin r => bA₁ ⟨i.1, by omega⟩) :=
      bA₁.linearIndependent.comp _ hinj
    rw [Fintype.linearIndependent_iff] at hsub ⊢
    intro g hg
    exact hsub g (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hg))
  let φ : A₂ →ₗ[K] (Fin r → K) :=
    { toFun := fun w i => dotProduct (x i) w.1
      map_add' := fun _ _ => funext fun i => dotProduct_add _ _ _
      map_smul' := fun _ _ => funext fun i => by simp [dotProduct_smul] }
  have hφ_surj : Function.Surjective φ := by
    by_contra hns
    have hne : LinearMap.range φ ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.mp h)
    have hqpos : 0 < finrank K ((Fin r → K) ⧸ LinearMap.range φ) := by
      by_contra h0; push Not at h0
      have hsub := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
      have : finrank K ((Fin r → K) ⧸ LinearMap.range φ) = 0 := by omega
      rw [this, zero_add] at hsub
      exact hne (Submodule.eq_top_of_finrank_eq hsub)
    let Bq := Module.Basis.ofVectorSpace K ((Fin r → K) ⧸ LinearMap.range φ)
    have hneIdx : Nonempty (Module.Basis.ofVectorSpaceIndex K ((Fin r → K) ⧸ LinearMap.range φ)) := by
      by_contra hE; rw [not_nonempty_iff] at hE
      have := Module.finrank_eq_card_basis Bq; simp at this; omega
    obtain ⟨idx⟩ := hneIdx
    let ψ : (Fin r → K) →ₗ[K] K := (Bq.coord idx).comp (LinearMap.range φ).mkQ
    let c : Fin r → K := fun i => ψ (Pi.single i 1)
    have hψ_dot : ∀ v : Fin r → K, ψ v = dotProduct c v := by
      intro v
      have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : K) := by
        funext s; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]; unfold dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hc_ne : c ≠ 0 := by
      intro hc0
      have h1 : Bq.coord idx (Bq idx) = 1 := by simp
      obtain ⟨v, hv⟩ := Submodule.mkQ_surjective (LinearMap.range φ) (Bq idx)
      have h0 : ψ v = 0 := by rw [hψ_dot, hc0, zero_dotProduct]
      change Bq.coord idx ((LinearMap.range φ).mkQ v) = 0 at h0
      rw [hv, h1] at h0; exact one_ne_zero h0
    let vcomb : Fin b → K := ∑ i : Fin r, c i • x i
    have hvcomb_mem : vcomb ∈ A₁ := A₁.sum_mem fun i _ => A₁.smul_mem (c i) (hx_mem i)
    have hvcomb_orth : ∀ w ∈ A₂, dotProduct vcomb w = 0 := by
      intro w hw
      have hφw : ψ (φ ⟨w, hw⟩) = 0 := by
        change Bq.coord idx ((LinearMap.range φ).mkQ (φ ⟨w, hw⟩)) = 0
        have : (LinearMap.range φ).mkQ (φ ⟨w, hw⟩) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨⟨w, hw⟩, rfl⟩
        rw [this, map_zero]
      rw [hψ_dot] at hφw
      have hrew : dotProduct vcomb w = dotProduct c (φ ⟨w, hw⟩) := by
        simp only [vcomb, φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, hφw]
    have hvcomb0 : vcomb = 0 := hnd vcomb hvcomb_mem hvcomb_orth
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hx_ind c hvcomb0))
  choose y hy using fun j : Fin r => hφ_surj (fun i => M i j)
  refine ⟨x, fun j => (y j).1, hx_mem, fun j => (y j).2, fun i j => ?_⟩
  exact congrFun (hy j) i

/-- Helper: Frobenius orthogonal complement `Dperp = {M | ∀ Y ∈ D, matDot M Y = 0}` with exact finrank. -/
private def matFrobPerp {K : Type*} [Field K] {m b : ℕ}
    (D : Submodule K (Matrix (Fin m) (Fin b) K)) :
    Submodule K (Matrix (Fin m) (Fin b) K) where
  carrier := { M | ∀ Y ∈ D, matDot M Y = 0 }
  zero_mem' Y _ := by simp [matDot]
  add_mem' {M₁ M₂} h₁ h₂ Y hY := by
    change matDot (M₁ + M₂) Y = 0
    rw [matDot_comm, matDot_add_right, matDot_comm Y M₁, matDot_comm Y M₂, h₁ Y hY, h₂ Y hY, add_zero]
  smul_mem' c {M} hM Y hY := by
    change matDot (c • M) Y = 0
    rw [matDot_comm, matDot_smul_right, matDot_comm Y M, hM Y hY, mul_zero]

private lemma matDot_single_right {K : Type*} [Field K] {m b : ℕ}
    (A : Matrix (Fin m) (Fin b) K) (r : Fin m) (s : Fin b) (v : K) :
    matDot A (Matrix.single r s v) = A r s * v := by
  unfold matDot
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp [Matrix.single]
    · intro j _ hjs; simp [Matrix.single, hjs.symm]
    · intro hm; exact absurd (Finset.mem_univ s) hm
  · intro i _ hir
    refine Finset.sum_eq_zero fun j _ => by simp [Matrix.single, hir.symm]
  · intro hm; exact absurd (Finset.mem_univ r) hm

private lemma finrank_add_finrank_matFrobPerp {K : Type*} [Field K] {m b : ℕ}
    (D : Submodule K (Matrix (Fin m) (Fin b) K)) :
    finrank K D + finrank K (matFrobPerp D) = m * b := by
  classical
  have hdimMat : finrank K (Matrix (Fin m) (Fin b) K) = m * b := by
    rw [Module.finrank_matrix]; simp
  let frob : Matrix (Fin m) (Fin b) K →ₗ[K] Matrix (Fin m) (Fin b) K →ₗ[K] K :=
    { toFun := fun M =>
        { toFun := fun Y => matDot M Y
          map_add' := fun Y₁ Y₂ => matDot_add_right M Y₁ Y₂
          map_smul' := fun c Y => by simp [matDot_smul_right] }
      map_add' := fun M₁ M₂ => by
        apply LinearMap.ext; intro Y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, matDot,
          Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        apply LinearMap.ext; intro Y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          matDot, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
  have hfrob_inj : Function.Injective frob := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro M hM; ext r s
    have h := LinearMap.congr_fun hM (Matrix.single r s 1)
    simpa [frob, matDot_single_right] using h
  have hfrob_surj : Function.Surjective frob := by
    have hdim : finrank K (Matrix (Fin m) (Fin b) K) =
        finrank K (Matrix (Fin m) (Fin b) K →ₗ[K] K) := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hfrob_inj
  let restD : Matrix (Fin m) (Fin b) K →ₗ[K] (D →ₗ[K] K) :=
    { toFun := fun M => (frob M).comp D.subtype
      map_add' := fun _ _ => by ext y; simp
      map_smul' := fun _ _ => by ext y; simp }
  have hrestD_surj : Function.Surjective restD := by
    intro ψ
    obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective D.subtype (Submodule.ker_subtype D)
    obtain ⟨M, hM⟩ := hfrob_surj (ψ.comp ret)
    refine ⟨M, ?_⟩; ext y
    change frob M y.1 = ψ y
    rw [LinearMap.congr_fun hM y.1]
    change ψ (ret y.1) = ψ y
    rw [show ret y.1 = y from LinearMap.congr_fun hret y]
  have hker : LinearMap.ker restD = matFrobPerp D := by
    ext M
    simp only [LinearMap.mem_ker, restD, matFrobPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro h Y hY; exact LinearMap.congr_fun h ⟨Y, hY⟩
    · intro h; apply LinearMap.ext; intro ⟨Y, hY⟩; exact h Y hY
  have hrn := LinearMap.finrank_range_add_finrank_ker restD
  rw [LinearMap.range_eq_top.mpr hrestD_surj, finrank_top, Module.finrank_linearMap,
    Module.finrank_self, mul_one, hker, hdimMat] at hrn
  exact hrn

/-- Self-contained full-row-rank affine sheet theorem (`codim ≤ b - m` all `m ≤ b`, OR `2 ≤ m ∧ codim ≤ b - m + 1`). -/
private lemma affine_sheet_contains_full_row_rank_gen {K : Type*} [Field K] {m b : ℕ}
    (hmb : m ≤ b)
    (z₀ : Matrix (Fin m) (Fin b) K)
    (U : Submodule K (Matrix (Fin m) (Fin b) K))
    (hU : m * b - finrank K U ≤ b - m ∨ (2 ≤ m ∧ m * b - finrank K U ≤ b - m + 1)) :
    ∃ u ∈ U, LinearIndependent K (fun i : Fin m => (z₀ + u) i) := by
  classical
  have hdimMat : finrank K (Matrix (Fin m) (Fin b) K) = m * b := by
    rw [Module.finrank_matrix]; simp
  have hdimVec : finrank K (Fin b → K) = b := by simp
  let F : ℕ → Submodule K (Matrix (Fin m) (Fin b) K) := fun r =>
    { carrier := { A | A ∈ U ∧ ∀ i : Fin m, i.1 < r → A i = 0 }
      zero_mem' := ⟨U.zero_mem, fun _ _ => rfl⟩
      add_mem' := fun {A₁ A₂} h₁ h₂ => ⟨U.add_mem h₁.1 h₂.1, fun i hi => by
        change A₁ i + A₂ i = 0; rw [h₁.2 i hi, h₂.2 i hi, add_zero]⟩
      smul_mem' := fun c {A} hA => ⟨U.smul_mem c hA.1, fun i hi => by
        change c • A i = 0; rw [hA.2 i hi, smul_zero]⟩ }
  let rowEv : ∀ i : Fin m, F i.1 →ₗ[K] (Fin b → K) := fun i =>
    { toFun := fun A => A.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let S : Fin m → Submodule K (Fin b → K) := fun i => LinearMap.range (rowEv i)
  have hF0 : F 0 = U := by
    ext A; simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, fun _ hi => by omega⟩⟩
  have hFm : F m = ⊥ := by
    ext A; simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      Submodule.mem_bot]
    exact ⟨fun h => Matrix.ext fun i j => congrFun (h.2 i i.isLt) j,
      fun h => by subst h; exact ⟨U.zero_mem, fun _ _ => rfl⟩⟩
  have hstep : ∀ i : Fin m, finrank K (S i) + finrank K (F (i.1 + 1)) = finrank K (F i.1) := by
    intro i
    let eKer : LinearMap.ker (rowEv i) ≃ₗ[K] F (i.1 + 1) :=
      { toFun := fun A => ⟨A.1.1, A.1.2.1, fun j hj => by
          by_cases hlt : j.1 < i.1
          · exact A.1.2.2 j hlt
          · have hji : j = i := Fin.ext (by omega)
            subst hji; exact A.2⟩
        invFun := fun A => ⟨⟨A.1, A.2.1, fun j hj => A.2.2 j (by omega)⟩, A.2.2 i (by omega)⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker (rowEv i)
    rwa [eKer.finrank_eq] at hrn
  have hsum_S : ∑ i : Fin m, finrank K (S i) = finrank K U := by
    have htel : ∀ r ≤ m, (∑ i ∈ Finset.univ.filter (fun j : Fin m => j.1 < r), finrank K (S i)) +
        finrank K (F r) = finrank K U := by
      intro r
      induction r with
      | zero => intro _; simp; rw [hF0]
      | succ r ih =>
        intro hr
        let ir : Fin m := ⟨r, by omega⟩
        have hfilt : Finset.univ.filter (fun j : Fin m => j.1 < r + 1) =
            insert ir (Finset.univ.filter (fun j : Fin m => j.1 < r)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, ir]; omega
        have hnot : ir ∉ Finset.univ.filter (fun j : Fin m => j.1 < r) := by simp [ir]
        rw [hfilt, Finset.sum_insert hnot]
        have hst : finrank K (S ir) + finrank K (F (r + 1)) = finrank K (F r) := hstep ir
        have hih := ih (by omega); omega
    have hm_all := htel m (le_refl m)
    have hfilt_all : Finset.univ.filter (fun j : Fin m => j.1 < m) = Finset.univ := by ext j; simp
    rw [hfilt_all, hFm, finrank_bot, add_zero] at hm_all; exact hm_all
  have hSi_le : ∀ i : Fin m, finrank K (S i) ≤ b := fun i =>
    calc finrank K (S i) ≤ finrank K (Fin b → K) := Submodule.finrank_le _
      _ = b := hdimVec
  have hsum_codim : ∑ i : Fin m, (b - finrank K (S i)) = m * b - finrank K U := by
    have hadd : (∑ i : Fin m, (b - finrank K (S i))) + ∑ i : Fin m, finrank K (S i) = m * b := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i : Fin m, (b - finrank K (S i)) + finrank K (S i) = b := fun i =>
        Nat.sub_add_cancel (hSi_le i)
      simp [this]
    omega
  have hextend : ∀ (r : Fin m) (u : Matrix (Fin m) (Fin b) K), u ∈ U →
      ¬ (S r ≤ Submodule.span K (Set.range fun j : Fin r.1 => (z₀ + u) ⟨j.1, by omega⟩)) →
      ∃ u' ∈ U, (∀ j : Fin m, j.1 < r.1 → (z₀ + u') j = (z₀ + u) j) ∧
        (z₀ + u') r ∉ Submodule.span K (Set.range fun j : Fin r.1 => (z₀ + u') ⟨j.1, by omega⟩) := by
    intro r u hu hnotle
    let L := Submodule.span K (Set.range fun j : Fin r.1 => (z₀ + u) ⟨j.1, by omega⟩)
    have hex_s : ∃ s ∈ S r, (z₀ + u) r + s ∉ L := by
      by_contra hall; push Not at hall
      have hv0 : (z₀ + u) r ∈ L := by simpa using hall 0 (S r).zero_mem
      apply hnotle; intro s hs
      have := L.sub_mem (hall s hs) hv0; simpa using this
    obtain ⟨s, ⟨⟨a, ha⟩, rfl⟩, hnotin⟩ := hex_s
    refine ⟨u + a, U.add_mem hu ha.1, fun j hj => ?_, ?_⟩
    · change z₀ j + (u j + a j) = z₀ j + u j; rw [ha.2 j hj, add_zero]
    · have hrow_eq : ∀ j : Fin r.1, (z₀ + (u + a)) ⟨j.1, by omega⟩ = (z₀ + u) ⟨j.1, by omega⟩ := fun j => by
        change z₀ ⟨j.1, _⟩ + (u ⟨j.1, _⟩ + a ⟨j.1, _⟩) = z₀ ⟨j.1, _⟩ + u ⟨j.1, _⟩
        rw [ha.2 ⟨j.1, _⟩ j.isLt, add_zero]
      have hL_eq : Submodule.span K (Set.range fun j : Fin r.1 => (z₀ + (u + a)) ⟨j.1, by omega⟩) = L := by
        congr 1; ext v; simp only [Set.mem_range, hrow_eq]
      rw [hL_eq]
      have heq : (z₀ + (u + a)) r = (z₀ + u) r + a r := by
        funext t; change z₀ r t + (u r t + a r t) = (z₀ r t + u r t) + a r t; ring
      rw [heq]; exact hnotin
  have hlin_of_prefix : ∀ (X : Matrix (Fin m) (Fin b) K),
      (∀ i : Fin m, X i ∉ Submodule.span K (Set.range fun j : Fin i.1 => X ⟨j.1, by omega⟩)) →
      LinearIndependent K (fun i : Fin m => X i) := by
    intro X hpref
    rw [Fintype.linearIndependent_iff]; intro c hc
    by_contra hne
    have hex : ∃ i : Fin m, c i ≠ 0 := by by_contra hall; push Not at hall; exact hne hall
    let Ssupp : Finset (Fin m) := Finset.univ.filter (fun i => c i ≠ 0)
    have hneS : Ssupp.Nonempty := by
      obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let imax : Fin m := Ssupp.max' hneS
    have hc_max : c imax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem Ssupp hneS)).2
    have hzero_gt : ∀ j : Fin m, imax.1 < j.1 → c j = 0 := by
      intro j hj; by_contra hcj
      have hle : j ≤ imax := Finset.le_max' Ssupp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
      have : j.1 ≤ imax.1 := hle; omega
    have hsplit : c imax • X imax +
        ∑ j : Fin imax.1, c ⟨j.1, by omega⟩ • X ⟨j.1, by omega⟩ = 0 := by
      rw [← hc]
      have hfilt : ∑ j : Fin m, c j • X j =
          c imax • X imax + ∑ j ∈ Finset.univ.filter (fun r : Fin m => r.1 < imax.1), c j • X j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ imax)]; congr 1
        refine (Finset.sum_subset (fun r hr => Finset.mem_erase.mpr
          ⟨Fin.ne_of_lt (Finset.mem_filter.mp hr).2, Finset.mem_univ r⟩) (fun r hr hnot => ?_)).symm
        rw [Finset.mem_erase] at hr
        have hnotlt : ¬ (r.1 < imax.1) := fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩)
        have hne' : r.1 ≠ imax.1 := fun h => hr.1 (Fin.ext h)
        rw [hzero_gt r (by omega), zero_smul]
      rw [hfilt]; congr 1
      refine Finset.sum_bij (fun (j : Fin imax.1) _ => (⟨j.1, by omega⟩ : Fin m))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun r hr => ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hXin : X imax ∈ Submodule.span K (Set.range fun j : Fin imax.1 => X ⟨j.1, by omega⟩) := by
      have heq : X imax = -(c imax)⁻¹ • ∑ j : Fin imax.1, c ⟨j.1, by omega⟩ • X ⟨j.1, by omega⟩ := by
        have h1 : c imax • X imax = -∑ j : Fin imax.1, c ⟨j.1, by omega⟩ • X ⟨j.1, by omega⟩ :=
          eq_neg_of_add_eq_zero_left hsplit
        calc X imax = (c imax)⁻¹ • (c imax • X imax) := by rw [smul_smul, inv_mul_cancel₀ hc_max, one_smul]
          _ = (c imax)⁻¹ • (-∑ j : Fin imax.1, c ⟨j.1, by omega⟩ • X ⟨j.1, by omega⟩) := by rw [h1]
          _ = -(c imax)⁻¹ • ∑ j : Fin imax.1, c ⟨j.1, by omega⟩ • X ⟨j.1, by omega⟩ := by rw [smul_neg, neg_smul]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    exact hpref imax hXin
  have hspan_le : ∀ (r : ℕ) (f : Fin r → (Fin b → K)),
      finrank K (Submodule.span K (Set.range f)) ≤ r := by
    intro r f
    have h1 := finrank_span_le_card (R := K) (Set.range f)
    have h2 : (Set.range f).toFinset.card ≤ r := by
      calc (Set.range f).toFinset.card = (Finset.univ.image f).card := by congr 1; ext v; simp
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = r := by simp
    exact le_trans (by simpa [Set.toFinset_card] using h1) h2
  by_cases hA : ∀ i : Fin m, i.1 < finrank K (S i)
  · have hex : ∀ r ≤ m, ∃ u ∈ U, ∀ i : Fin m, i.1 < r →
        (z₀ + u) i ∉ Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + u) ⟨j.1, by omega⟩) := by
      intro r; induction r with
      | zero => intro _; exact ⟨0, U.zero_mem, fun _ hi => by omega⟩
      | succ r ih =>
        intro hr; obtain ⟨u, hu, hprev⟩ := ih (by omega)
        let ir : Fin m := ⟨r, by omega⟩
        have hnotle : ¬ (S ir ≤ Submodule.span K (Set.range fun j : Fin ir.1 => (z₀ + u) ⟨j.1, by omega⟩)) := by
          intro hle
          have := Submodule.finrank_mono hle
          have := hspan_le ir.1 (fun j : Fin ir.1 => (z₀ + u) ⟨j.1, by omega⟩)
          have := hA ir; omega
        obtain ⟨u', hu', hkeep, hnew⟩ := hextend ir u hu hnotle
        refine ⟨u', hu', fun i hi => ?_⟩
        by_cases hilt : i.1 < r
        · have hsp : Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + u') ⟨j.1, by omega⟩) =
              Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + u) ⟨j.1, by omega⟩) := by
            congr 1; ext v; simp only [Set.mem_range]
            exact ⟨fun ⟨j, hj⟩ => ⟨j, (hkeep ⟨j.1, by omega⟩ (lt_trans j.isLt hilt)).symm.trans hj⟩,
              fun ⟨j, hj⟩ => ⟨j, (hkeep ⟨j.1, by omega⟩ (lt_trans j.isLt hilt)).trans hj⟩⟩
          rw [hkeep i hilt, hsp]; exact hprev i hilt
        · have hir : i = ir := Fin.ext (by dsimp only [ir]; omega); subst hir; exact hnew
    obtain ⟨u, hu, hall⟩ := hex m (le_refl m)
    exact ⟨u, hu, hlin_of_prefix (z₀ + u) (fun i => hall i i.isLt)⟩
  · push Not at hA; obtain ⟨i₀, hi₀⟩ := hA
    have hsingle_le : b - finrank K (S i₀) ≤ m * b - finrank K U := by
      rw [← hsum_codim]
      exact Finset.single_le_sum (f := fun i : Fin m => b - finrank K (S i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    have hm2 : 2 ≤ m ∧ m * b - finrank K U ≤ b - m + 1 := by
      rcases hU with hle | h2 <;> [omega; exact h2]
    have hi₀_last : i₀.1 = m - 1 := by omega
    have hSi₀_dim : finrank K (S i₀) = m - 1 := by omega
    have hSother_dim : ∀ j : Fin m, j ≠ i₀ → finrank K (S j) = b := by
      intro j hji
      have hpair : (b - finrank K (S j)) + (b - finrank K (S i₀)) ≤ m * b - finrank K U := by
        rw [← hsum_codim]
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := {j, i₀}) (t := Finset.univ)
          (f := fun i : Fin m => b - finrank K (S i)) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_pair hji] at hsub
      have := hSi_le j; omega
    have hSother_top : ∀ j : Fin m, j ≠ i₀ → S j = ⊤ := fun j hji =>
      Submodule.eq_top_of_finrank_eq (by rw [hdimVec, hSother_dim j hji])
    have hSi₀_ne_top : S i₀ ≠ ⊤ := fun htop => by
      have : finrank K (S i₀) = b := by rw [htop, finrank_top, hdimVec]
      omega
    obtain ⟨vstar, hvstar_not⟩ : ∃ vstar : Fin b → K, vstar ∉ S i₀ := by
      by_contra hall; push Not at hall; exact hSi₀_ne_top (eq_top_iff.mpr fun v _ => hall v)
    have hvstar_ne0 : vstar ≠ 0 := fun h => hvstar_not (h ▸ (S i₀).zero_mem)
    let iZero : Fin m := ⟨0, by omega⟩
    have hiZero_ne : iZero ≠ i₀ := Fin.ne_of_lt (by change 0 < i₀.1; omega)
    have hv_mem : vstar - z₀ iZero ∈ S iZero := by rw [hSother_top iZero hiZero_ne]; trivial
    obtain ⟨⟨u₀, hu₀⟩, hu₀_row⟩ := hv_mem
    have hrow0 : (z₀ + u₀) iZero = vstar := by
      change z₀ iZero + u₀ iZero = vstar; rw [show u₀ iZero = vstar - z₀ iZero from hu₀_row]; abel
    have hex_mid : ∀ r : ℕ, 1 ≤ r → r ≤ m - 1 →
        ∃ u ∈ U, (z₀ + u) iZero = vstar ∧
          ∀ i : Fin m, i.1 < r →
            (z₀ + u) i ∉ Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + u) ⟨j.1, by omega⟩) := by
      intro r hr1 hrm; induction r with
      | zero => omega
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0
          refine ⟨u₀, hu₀.1, hrow0, fun i hi => ?_⟩
          have hi0 : i = iZero := Fin.ext (by change i.1 = 0; omega); subst hi0; rw [hrow0]
          have hbot : Submodule.span K (Set.range fun j : Fin iZero.1 => (z₀ + u₀) ⟨j.1, by omega⟩) = ⊥ := by
            rw [Submodule.span_eq_bot]; rintro _ ⟨j, _⟩; exact Fin.elim0 j
          rw [hbot, Submodule.mem_bot]; exact hvstar_ne0
        · obtain ⟨u, hu, h0v, hprev⟩ := ih (by omega) (by omega)
          let ir : Fin m := ⟨r, by omega⟩
          have hir_ne : ir ≠ i₀ := Fin.ne_of_lt (by change r < i₀.1; omega)
          have hnotle : ¬ (S ir ≤ Submodule.span K (Set.range fun j : Fin ir.1 => (z₀ + u) ⟨j.1, by omega⟩)) := by
            intro hle
            have := Submodule.finrank_mono hle
            have := hspan_le ir.1 (fun j : Fin ir.1 => (z₀ + u) ⟨j.1, by omega⟩)
            have := hSother_dim ir hir_ne; omega
          obtain ⟨u', hu', hkeep, hnew⟩ := hextend ir u hu hnotle
          refine ⟨u', hu', by rw [hkeep iZero (by change 0 < r; omega)]; exact h0v, fun i hi => ?_⟩
          by_cases hilt : i.1 < r
          · have hsp : Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + u') ⟨j.1, by omega⟩) =
                Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + u) ⟨j.1, by omega⟩) := by
              congr 1; ext v; simp only [Set.mem_range]
              exact ⟨fun ⟨j, hj⟩ => ⟨j, (hkeep ⟨j.1, by omega⟩ (lt_trans j.isLt hilt)).symm.trans hj⟩,
                fun ⟨j, hj⟩ => ⟨j, (hkeep ⟨j.1, by omega⟩ (lt_trans j.isLt hilt)).trans hj⟩⟩
            rw [hkeep i hilt, hsp]; exact hprev i hilt
          · have hir : i = ir := Fin.ext (by dsimp only [ir]; omega); subst hir; exact hnew
    obtain ⟨um, hum, h0v, hprevm⟩ := hex_mid (m - 1) (by omega) (le_refl _)
    let L : Submodule K (Fin b → K) :=
      Submodule.span K (Set.range fun j : Fin i₀.1 => (z₀ + um) ⟨j.1, by omega⟩)
    have hnotle_last : ¬ (S i₀ ≤ L) := by
      intro hle
      have hdim_le : finrank K L ≤ finrank K (S i₀) := by
        have hsp := hspan_le i₀.1 (fun j : Fin i₀.1 => (z₀ + um) ⟨j.1, by omega⟩)
        change finrank K L ≤ i₀.1 at hsp; omega
      have heq : S i₀ = L := Submodule.eq_of_le_of_finrank_le hle hdim_le
      have hvL : vstar ∈ L := by rw [← h0v]; exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      exact hvstar_not (heq ▸ hvL)
    obtain ⟨uf, huf, hkeep, hnew⟩ := hextend i₀ um hum hnotle_last
    refine ⟨uf, huf, hlin_of_prefix (z₀ + uf) fun i => ?_⟩
    by_cases hilt : i.1 < m - 1
    · have hilt' : i.1 < i₀.1 := by omega
      have hsp : Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + uf) ⟨j.1, by omega⟩) =
          Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + um) ⟨j.1, by omega⟩) := by
        congr 1; ext v; simp only [Set.mem_range]
        exact ⟨fun ⟨j, hj⟩ => ⟨j, (hkeep ⟨j.1, by omega⟩ (lt_trans j.isLt hilt')).symm.trans hj⟩,
          fun ⟨j, hj⟩ => ⟨j, (hkeep ⟨j.1, by omega⟩ (lt_trans j.isLt hilt')).trans hj⟩⟩
      rw [hkeep i hilt', hsp]; exact hprevm i hilt
    · have hi : i = i₀ := Fin.ext (by omega); subst hi; exact hnew

/-- Helper: if `X ∈ K^{m × b}` has linearly independent rows and no nonzero matrix in `matFrobPerp D`
has all rows in `rowspan(X)`, then `B ↦ X * Bᵀ : D →ₗ K^{m × m}` is surjective. -/
private lemma mul_transpose_surjective_of_avoids_perp {K : Type*} [Field K] {m b : ℕ}
    (D : Submodule K (Matrix (Fin m) (Fin b) K))
    (X : Matrix (Fin m) (Fin b) K)
    (hXlin : LinearIndependent K (fun i : Fin m => X i))
    (havoid : ∀ M ∈ matFrobPerp D,
      (∀ i : Fin m, M i ∈ Submodule.span K (Set.range fun r : Fin m => X r)) → M = 0)
    (M0 : Matrix (Fin m) (Fin m) K) :
    ∃ B ∈ D, X * Bᵀ = M0 := by
  classical
  let ΦX : D →ₗ[K] Matrix (Fin m) (Fin m) K :=
    { toFun := fun B => X * B.1ᵀ
      map_add' := fun _ _ => by simp [Matrix.mul_add]
      map_smul' := fun _ _ => by simp [Matrix.mul_smul] }
  have hsurj : Function.Surjective ΦX := by
    by_contra hns
    have hne : LinearMap.range ΦX ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.mp h)
    have hqpos : 0 < finrank K (Matrix (Fin m) (Fin m) K ⧸ LinearMap.range ΦX) := by
      by_contra h0; push Not at h0
      have hsub := Submodule.finrank_quotient_add_finrank (LinearMap.range ΦX)
      have : finrank K (Matrix (Fin m) (Fin m) K ⧸ LinearMap.range ΦX) = 0 := by omega
      rw [this, zero_add] at hsub
      exact hne (Submodule.eq_top_of_finrank_eq hsub)
    let Bq := Module.Basis.ofVectorSpace K (Matrix (Fin m) (Fin m) K ⧸ LinearMap.range ΦX)
    have hneIdx : Nonempty (Module.Basis.ofVectorSpaceIndex K
        (Matrix (Fin m) (Fin m) K ⧸ LinearMap.range ΦX)) := by
      by_contra hE; rw [not_nonempty_iff] at hE
      have := Module.finrank_eq_card_basis Bq; simp at this; omega
    obtain ⟨idx⟩ := hneIdx
    let ψ : Matrix (Fin m) (Fin m) K →ₗ[K] K := (Bq.coord idx).comp (LinearMap.range ΦX).mkQ
    let C : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => ψ (Matrix.single i j 1)
    have hψ_dot : ∀ M : Matrix (Fin m) (Fin m) K, ψ M = matDot C M := by
      intro M
      have hM : M = ∑ i : Fin m, ∑ j : Fin m, M i j • Matrix.single i j (1 : K) := by
        ext r s; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single s]
          · simp [Matrix.single]
          · intro j _ hjs; simp [Matrix.single, hjs]
          · intro hm; exact absurd (Finset.mem_univ s) hm
        · intro i _ hir; exact Finset.sum_eq_zero fun j _ => by simp [Matrix.single, hir]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      conv_lhs => rw [hM]
      rw [map_sum]; unfold matDot
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
    have hC_ne : C ≠ 0 := by
      intro hC0
      have h1 : Bq.coord idx (Bq idx) = 1 := by simp
      obtain ⟨M, hM⟩ := Submodule.mkQ_surjective (LinearMap.range ΦX) (Bq idx)
      have h0 : ψ M = 0 := by rw [hψ_dot, hC0]; simp [matDot]
      change Bq.coord idx ((LinearMap.range ΦX).mkQ M) = 0 at h0
      rw [hM, h1] at h0; exact one_ne_zero h0
    have hCtX_mem : Cᵀ * X ∈ matFrobPerp D := by
      intro B hB
      rw [matDot_transpose_mul_eq, ← hψ_dot (X * Bᵀ)]
      change Bq.coord idx ((LinearMap.range ΦX).mkQ (ΦX ⟨B, hB⟩)) = 0
      have : (LinearMap.range ΦX).mkQ (ΦX ⟨B, hB⟩) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨⟨B, hB⟩, rfl⟩
      rw [this, map_zero]
    have hCtX_rows : ∀ j : Fin m, (Cᵀ * X) j ∈ Submodule.span K (Set.range fun r : Fin m => X r) := by
      intro j
      have hrow : (Cᵀ * X) j = ∑ r : Fin m, C r j • X r := by
        funext t
        simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrow]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hCtX0 : Cᵀ * X = 0 := havoid (Cᵀ * X) hCtX_mem hCtX_rows
    apply hC_ne; ext i j
    have hrow0 : ∑ r : Fin m, C r j • X r = 0 := by
      funext t
      have h := congrFun (congrFun hCtX0 j) t
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    exact Fintype.linearIndependent_iff.mp hXlin (fun r => C r j) hrow0 i
  obtain ⟨⟨B, hB⟩, hEq⟩ := hsurj M0
  exact ⟨B, hB, hEq⟩

/-- Self-contained left-split surjectivity helper (`d ≤ b - m` and `a + d ≤ b - m` or `2 ≤ m ∧ a + d ≤ b - m + 1`). -/
private lemma matmul_surjective_from_left_split {K : Type*} [Field K] {m b : ℕ}
    (hmb : m ≤ b)
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hcond :
      let U := W.map (LinearMap.fst K _ _)
      let D : Submodule K (Matrix (Fin m) (Fin b) K) :=
        { carrier := { Y | ((0 : Matrix (Fin m) (Fin b) K), Y) ∈ W }
          zero_mem' := W.zero_mem
          add_mem' := fun h1 h2 => by simpa using W.add_mem h1 h2
          smul_mem' := fun c _ h => by simpa using W.smul_mem c h }
      let a := m * b - finrank K U
      let d := m * b - finrank K D
      (d ≤ b - m ∧ a + d ≤ b - m) ∨ (2 ≤ m ∧ d ≤ b - m ∧ a + d ≤ b - m + 1))
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := by
  classical
  have hdimMat : finrank K (Matrix (Fin m) (Fin b) K) = m * b := by
    rw [Module.finrank_matrix]; simp
  let U : Submodule K (Matrix (Fin m) (Fin b) K) := W.map (LinearMap.fst K _ _)
  let D : Submodule K (Matrix (Fin m) (Fin b) K) :=
    { carrier := { Y | ((0 : Matrix (Fin m) (Fin b) K), Y) ∈ W }
      zero_mem' := W.zero_mem
      add_mem' := fun h1 h2 => by simpa using W.add_mem h1 h2
      smul_mem' := fun c _ h => by simpa using W.smul_mem c h }
  let a : ℕ := m * b - finrank K U
  let d : ℕ := m * b - finrank K D
  have hd_le_bm : d ≤ b - m := by rcases hcond with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> exact h1
  have hdimDperp : finrank K (matFrobPerp D) = d := by
    have h := finrank_add_finrank_matFrobPerp D; dsimp only [d]; omega
  obtain ⟨H, hdimH', hH_nonzero⟩ := row_filtration_hitting_subspace (matFrobPerp D)
  have hdimH : finrank K H ≤ d := by omega
  let b' : ℕ := finrank K ((Fin b → K) ⧸ H)
  have hb'_eq : b' + finrank K H = b := by
    have h := Submodule.finrank_quotient_add_finrank H; simpa using h
  have hmb' : m ≤ b' := by omega
  let eQ : ((Fin b → K) ⧸ H) ≃ₗ[K] (Fin b' → K) := LinearEquiv.ofFinrankEq _ _ (by simp [b'])
  let qVec : (Fin b → K) →ₗ[K] (Fin b' → K) := eQ.toLinearMap.comp H.mkQ
  have hqVec_surj : Function.Surjective qVec := eQ.surjective.comp (Submodule.mkQ_surjective H)
  have hqVec_ker : ∀ v, qVec v = 0 ↔ v ∈ H := fun v => by simp [qVec, Submodule.Quotient.mk_eq_zero]
  let proj : Matrix (Fin m) (Fin b) K →ₗ[K] Matrix (Fin m) (Fin b') K :=
    { toFun := fun A => Matrix.of fun i => qVec (A i)
      map_add' := fun A B => by ext i t; change qVec (A i + B i) t = qVec (A i) t + qVec (B i) t; rw [map_add]; rfl
      map_smul' := fun c A => by ext i t; change qVec (c • A i) t = c * qVec (A i) t; rw [map_smul]; rfl }
  have hproj_surj : Function.Surjective proj := fun A' => by
    choose f hf using fun i : Fin m => hqVec_surj (A' i)
    exact ⟨Matrix.of f, by ext i t; exact congrFun (hf i) t⟩
  let U' : Submodule K (Matrix (Fin m) (Fin b') K) := U.map proj
  have hU'_codim : m * b' - finrank K U' ≤ a := by
    let ψ : Matrix (Fin m) (Fin b) K →ₗ[K] (Matrix (Fin m) (Fin b') K ⧸ U') := U'.mkQ.comp proj
    have hψ_surj : Function.Surjective ψ := (Submodule.mkQ_surjective U').comp hproj_surj
    have hU_le_ker : U ≤ LinearMap.ker ψ := fun u hu => by
      change U'.mkQ (proj u) = 0; rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨u, hu, rfl⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, hdimMat] at hrn
    have hq_dim := Submodule.finrank_quotient_add_finrank U'
    have hdimMat' : finrank K (Matrix (Fin m) (Fin b') K) = m * b' := by rw [Module.finrank_matrix]; simp
    rw [hdimMat'] at hq_dim
    have hker_ge : finrank K U ≤ finrank K (LinearMap.ker ψ) := Submodule.finrank_mono hU_le_ker
    dsimp only [a]; omega
  have hU'_cond : m * b' - finrank K U' ≤ b' - m ∨ (2 ≤ m ∧ m * b' - finrank K U' ≤ b' - m + 1) := by
    rcases hcond with ⟨_, had⟩ | ⟨hm2, _, had⟩
    · have had' : a + d ≤ b - m := had; left; omega
    · have had' : a + d ≤ b - m + 1 := had; right; exact ⟨hm2, by omega⟩
  obtain ⟨u', ⟨u, hu, rfl⟩, hlin'⟩ := affine_sheet_contains_full_row_rank_gen hmb' (proj z₀.1) U' hU'_cond
  obtain ⟨w₁, hw₁, hw₁_fst⟩ := hu
  have hw₁_eq : w₁.1 = u := hw₁_fst
  let X : Matrix (Fin m) (Fin b) K := z₀.1 + w₁.1
  let Y₀ : Matrix (Fin m) (Fin b) K := z₀.2 + w₁.2
  have hX_modH : ∀ c : Fin m → K, (∑ i : Fin m, c i • X i) ∈ H → c = 0 := by
    intro c hc
    have hq0 : ∑ i : Fin m, c i • (proj z₀.1 + proj u) i = 0 := by
      have heq : (∑ i : Fin m, c i • (proj z₀.1 + proj u) i) = qVec (∑ i : Fin m, c i • X i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]; congr 1
        change qVec (z₀.1 i) + qVec (u i) = qVec (z₀.1 i + w₁.1 i)
        rw [← map_add, hw₁_eq]
      rw [heq]; exact (hqVec_ker _).mpr hc
    funext i; exact Fintype.linearIndependent_iff.mp hlin' c hq0 i
  have hXlin : LinearIndependent K (fun i : Fin m => X i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc; exact congrFun (hX_modH c (hc ▸ H.zero_mem))
  have havoid : ∀ M ∈ matFrobPerp D,
      (∀ i : Fin m, M i ∈ Submodule.span K (Set.range fun r : Fin m => X r)) → M = 0 := by
    intro M hM hrows
    by_contra hMne
    obtain ⟨j, hjne, hjH⟩ := hH_nonzero M hM hMne
    have hj_sp := hrows j
    rw [Submodule.mem_span_range_iff_exists_fun] at hj_sp
    obtain ⟨c, hc⟩ := hj_sp
    have hc0 : c = 0 := hX_modH c (hc.symm ▸ hjH)
    apply hjne; rw [← hc, hc0]; simp
  obtain ⟨B, hBD, hB⟩ := mul_transpose_surjective_of_avoids_perp D X hXlin havoid (T - X * Y₀ᵀ)
  refine ⟨w₁ + (0, B), W.add_mem hw₁ hBD, ?_⟩
  have h1 : (z₀ + (w₁ + (0, B))).1 = X := by change z₀.1 + (w₁.1 + 0) = z₀.1 + w₁.1; simp
  have h2 : (z₀ + (w₁ + (0, B))).2 = Y₀ + B := by change z₀.2 + (w₁.2 + B) = (z₀.2 + w₁.2) + B; abel
  rw [h1, h2, Matrix.transpose_add, Matrix.mul_add, hB, add_sub_cancel]

/-- Self-contained `codim ≤ b - m` surjectivity (`1 ≤ m ≤ b`, every field `K`). -/
private lemma matmul_surjective_of_codim_le_b_sub_m {K : Type*} [Field K] {m b k : ℕ}
    (hmb : m ≤ b) (hk : k ≤ b - m)
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hW : 2 * m * b - k ≤ finrank K W)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := by
  have hdimMat : finrank K (Matrix (Fin m) (Fin b) K) = m * b := by rw [Module.finrank_matrix]; simp
  let U : Submodule K (Matrix (Fin m) (Fin b) K) := W.map (LinearMap.fst K _ _)
  let D : Submodule K (Matrix (Fin m) (Fin b) K) :=
    { carrier := { Y | ((0 : Matrix (Fin m) (Fin b) K), Y) ∈ W }
      zero_mem' := W.zero_mem
      add_mem' := fun h1 h2 => by simpa using W.add_mem h1 h2
      smul_mem' := fun c _ h => by simpa using W.smul_mem c h }
  have hUD : finrank K U + finrank K D = finrank K W := by
    let φ : W →ₗ[K] Matrix (Fin m) (Fin b) K := (LinearMap.fst K _ _).comp W.subtype
    have hrg : LinearMap.range φ = U := by
      ext X; simp only [LinearMap.mem_range, φ, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.fst_apply, U, Submodule.mem_map]
      exact ⟨fun ⟨⟨z, hz⟩, h⟩ => ⟨z, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨⟨z, hz⟩, h⟩⟩
    let eD : LinearMap.ker φ ≃ₗ[K] D :=
      { toFun := fun v => ⟨v.1.1.2, by
          have heq : ((0 : Matrix (Fin m) (Fin b) K), v.1.1.2) = v.1.1 := Prod.ext (v.2 : v.1.1.1 = 0).symm rfl
          change ((0 : Matrix (Fin m) (Fin b) K), v.1.1.2) ∈ W; rw [heq]; exact v.1.2⟩
        invFun := fun y => ⟨⟨(0, y.1), y.2⟩, rfl⟩
        left_inv := fun v => by apply Subtype.ext; apply Subtype.ext; exact Prod.ext (v.2 : v.1.1.1 = 0).symm rfl
        right_inv := fun _ => by apply Subtype.ext; rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rwa [hrg, eD.finrank_eq] at hrn
  have hU_le : finrank K U ≤ m * b := by rw [← hdimMat]; exact Submodule.finrank_le _
  have hD_le : finrank K D ≤ m * b := by rw [← hdimMat]; exact Submodule.finrank_le _
  have h2mb : 2 * m * b = m * b + m * b := by ring
  refine matmul_surjective_from_left_split hmb z₀ W ?_ T
  left
  change (m * b - finrank K D ≤ b - m) ∧ ((m * b - finrank K U) + (m * b - finrank K D) ≤ b - m)
  omega

/-- Helper: every codimension-`k` subspace `W ≤ (K^{m × b})²` is the kernel of `k` Frobenius
functionals `(X, Y) ↦ matDot (U r) X + matDot (V r) Y`. -/
private lemma exists_codim_equations {K : Type*} [Field K] {m b k : ℕ}
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hcodim : finrank K W + k = 2 * m * b) :
    ∃ (U V : Fin k → Matrix (Fin m) (Fin b) K),
      (∀ X Y : Matrix (Fin m) (Fin b) K,
        (X, Y) ∈ W ↔ ∀ r : Fin k, matDot (U r) X + matDot (V r) Y = 0) := by
  classical
  have hdimAmb : finrank K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = 2 * m * b := by
    rw [Module.finrank_prod, Module.finrank_matrix]; simp; ring
  have hqdim : finrank K ((Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) ⧸ W) = k := by
    have h := Submodule.finrank_quotient_add_finrank W; rw [hdimAmb] at h; omega
  let eQ : ((Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) ⧸ W) ≃ₗ[K] (Fin k → K) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hqdim])
  let ψ : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] (Fin k → K) :=
    eQ.toLinearMap.comp W.mkQ
  have hker : ∀ z, z ∈ W ↔ ∀ r : Fin k, ψ z r = 0 := fun z => by
    constructor
    · intro hz r
      have h0 : ψ z = 0 := by
        change eQ (W.mkQ z) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hz, map_zero]
      exact congrFun h0 r
    · intro hr
      have h0 : ψ z = 0 := funext hr
      have hq0 : W.mkQ z = 0 := eQ.injective (by simpa [ψ] using h0)
      exact (Submodule.Quotient.mk_eq_zero W).mp hq0
  let U : Fin k → Matrix (Fin m) (Fin b) K := fun r => Matrix.of fun i j => ψ (Matrix.single i j 1, 0) r
  let V : Fin k → Matrix (Fin m) (Fin b) K := fun r => Matrix.of fun i j => ψ (0, Matrix.single i j 1) r
  have hψ_eq : ∀ X Y r, ψ (X, Y) r = matDot (U r) X + matDot (V r) Y := by
    intro X Y r
    have hdecomp : ∀ A : Matrix (Fin m) (Fin b) K,
        A = ∑ i : Fin m, ∑ j : Fin b, A i j • Matrix.single i j (1 : K) := fun A => by
      ext i' j'; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i']
      · rw [Finset.sum_eq_single j']
        · simp [Matrix.single]
        · intro j _ hjs; simp [Matrix.single, hjs]
        · intro hm; exact absurd (Finset.mem_univ j') hm
      · intro i _ hir; exact Finset.sum_eq_zero fun j _ => by simp [Matrix.single, hir]
      · intro hm; exact absurd (Finset.mem_univ i') hm
    have hsplit : (X, Y) = (X, 0) + (0, Y) := by ext <;> simp
    rw [hsplit, map_add, Pi.add_apply]
    have h1 : ψ (X, 0) r = matDot (U r) X := by
      have hpair : (X, (0 : Matrix (Fin m) (Fin b) K)) =
          ∑ i : Fin m, ∑ j : Fin b, X i j • (Matrix.single i j (1 : K), (0 : Matrix (Fin m) (Fin b) K)) := by
        conv_lhs => rw [hdecomp X]
        ext i' j' <;> simp [Prod.fst_sum, Prod.snd_sum]
      rw [hpair, map_sum, Finset.sum_apply]; unfold matDot
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
    have h2 : ψ (0, Y) r = matDot (V r) Y := by
      have hpair : ((0 : Matrix (Fin m) (Fin b) K), Y) =
          ∑ i : Fin m, ∑ j : Fin b, Y i j • ((0 : Matrix (Fin m) (Fin b) K), Matrix.single i j (1 : K)) := by
        conv_lhs => rw [hdecomp Y]
        ext i' j' <;> simp [Prod.fst_sum, Prod.snd_sum]
      rw [hpair, map_sum, Finset.sum_apply]; unfold matDot
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
    rw [h1, h2]
  exact ⟨U, V, fun X Y => by simp_rw [hker (X, Y), hψ_eq]⟩

/-- **`[HEADLINE B1.2 — UNCONDITIONAL RECTANGULAR CODIM-(b - m + 1) SURJECTIVITY (STRICTLY COUPLED INCLUDED!)]`:**
Over **EVERY** field `K` (finite or infinite, any characteristic, including `𝔽₂`) and **ALL**
`2 ≤ m < b`, **EVERY** affine sheet `z₀ + W ⊆ (K^{m × b})²` of codimension `≤ b - m + 1`
— **including strictly coupled sheets (`W.map fst = ⊤ ∧ W.map snd = ⊤`)** — maps surjectively
onto **ALL of `K^{m × m}`** under `(X, Y) ↦ X * Yᵀ`! -/
theorem matmul_surjective_of_codim_le_b_sub_m_add_one {K : Type*} [Field K] {m b : ℕ}
    (hm : 2 ≤ m) (hmb : m < b)
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hW : 2 * m * b - (b - m + 1) ≤ finrank K W)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := by
  classical
  have hdimMat : finrank K (Matrix (Fin m) (Fin b) K) = m * b := by rw [Module.finrank_matrix]; simp
  have hdimAmb : finrank K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = 2 * m * b := by
    rw [Module.finrank_prod, hdimMat]; ring
  have hW_le : finrank K W ≤ 2 * m * b := by rw [← hdimAmb]; exact Submodule.finrank_le W
  -- Step 1: If codim ≤ b - m, already surjective!
  by_cases hle_bm : 2 * m * b - (b - m) ≤ finrank K W
  · exact matmul_surjective_of_codim_le_b_sub_m (le_of_lt hmb) (le_refl _) z₀ W hle_bm T
  have hW_eq : finrank K W + (b - m + 1) = 2 * m * b := by omega
  -- Helper for the uncoupled left case `W'.map fst ≠ ⊤`.
  have huncoup_left : ∀ (z : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
      (W' : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)),
      2 * m * b - (b - m + 1) ≤ finrank K W' →
      W'.map (LinearMap.fst K _ _) ≠ ⊤ →
      ∀ T' : Matrix (Fin m) (Fin m) K, ∃ w ∈ W', (z + w).1 * (z + w).2ᵀ = T' := by
    intro z W' hW' hne T'
    let U : Submodule K (Matrix (Fin m) (Fin b) K) := W'.map (LinearMap.fst K _ _)
    let D : Submodule K (Matrix (Fin m) (Fin b) K) :=
      { carrier := { Y | ((0 : Matrix (Fin m) (Fin b) K), Y) ∈ W' }
        zero_mem' := W'.zero_mem
        add_mem' := fun h1 h2 => by simpa using W'.add_mem h1 h2
        smul_mem' := fun c _ h => by simpa using W'.smul_mem c h }
    have hUD : finrank K U + finrank K D = finrank K W' := by
      let φ : W' →ₗ[K] Matrix (Fin m) (Fin b) K := (LinearMap.fst K _ _).comp W'.subtype
      have hrg : LinearMap.range φ = U := by
        ext X; simp only [LinearMap.mem_range, φ, LinearMap.comp_apply, Submodule.coe_subtype,
          LinearMap.fst_apply, U, Submodule.mem_map]
        exact ⟨fun ⟨⟨p, hp⟩, h⟩ => ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩
      let eD : LinearMap.ker φ ≃ₗ[K] D :=
        { toFun := fun v => ⟨v.1.1.2, by
            have heq : ((0 : Matrix (Fin m) (Fin b) K), v.1.1.2) = v.1.1 := Prod.ext (v.2 : v.1.1.1 = 0).symm rfl
            change ((0 : Matrix (Fin m) (Fin b) K), v.1.1.2) ∈ W'; rw [heq]; exact v.1.2⟩
          invFun := fun y => ⟨⟨(0, y.1), y.2⟩, rfl⟩
          left_inv := fun v => by apply Subtype.ext; apply Subtype.ext; exact Prod.ext (v.2 : v.1.1.1 = 0).symm rfl
          right_inv := fun _ => by apply Subtype.ext; rfl
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rwa [hrg, eD.finrank_eq] at hrn
    have hU_lt : finrank K U < m * b := by
      have hle : finrank K U ≤ m * b := by rw [← hdimMat]; exact Submodule.finrank_le _
      by_contra hge; push Not at hge
      exact hne (Submodule.eq_top_of_finrank_eq (by rw [hdimMat]; exact le_antisymm hle hge))
    have hD_le : finrank K D ≤ m * b := by rw [← hdimMat]; exact Submodule.finrank_le _
    have h2mb : 2 * m * b = m * b + m * b := by ring
    refine matmul_surjective_from_left_split (le_of_lt hmb) z W' ?_ T'
    right
    change 2 ≤ m ∧ (m * b - finrank K D ≤ b - m) ∧
      ((m * b - finrank K U) + (m * b - finrank K D) ≤ b - m + 1)
    exact ⟨hm, by omega, by omega⟩
  -- Step 2: If uncoupled on either factor, done!
  by_cases hfst_top : W.map (LinearMap.fst K _ _) ≠ ⊤
  · exact huncoup_left z₀ W hW hfst_top T
  push Not at hfst_top
  by_cases hsnd_top : W.map (LinearMap.snd K _ _) ≠ ⊤
  · let swap : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) ≃ₗ[K]
        (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) := LinearEquiv.prodComm K _ _
    let W' := W.map swap.toLinearMap
    have hW'_dim : finrank K W' = finrank K W := LinearEquiv.finrank_map_eq swap W
    have hne' : W'.map (LinearMap.fst K _ _) ≠ ⊤ := by
      have heq : W'.map (LinearMap.fst K _ _) = W.map (LinearMap.snd K _ _) := by
        ext Y; simp only [Submodule.mem_map, LinearMap.fst_apply, LinearMap.snd_apply, W', swap]
        exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, h⟩ => ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ => ⟨(p.2, p.1), ⟨p, hp, rfl⟩, h⟩⟩
      rwa [heq]
    obtain ⟨w', ⟨w, hw, rfl⟩, hEq⟩ := huncoup_left (z₀.2, z₀.1) W' (by omega) hne' Tᵀ
    have hEq' : ((z₀.2, z₀.1) + (w.2, w.1)).1 * ((z₀.2, z₀.1) + (w.2, w.1)).2ᵀ = Tᵀ := hEq
    refine ⟨w, hw, ?_⟩
    calc (z₀ + w).1 * (z₀ + w).2ᵀ = ((z₀ + w).2 * (z₀ + w).1ᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (((z₀.2, z₀.1) + (w.2, w.1)).1 * ((z₀.2, z₀.1) + (w.2, w.1)).2ᵀ)ᵀ := rfl
      _ = Tᵀᵀ := by rw [hEq']
      _ = T := Matrix.transpose_transpose T
  push Not at hsnd_top
  -- Step 3: Strictly coupled case (`W.map fst = ⊤ ∧ W.map snd = ⊤`, `finrank W + (b - m + 1) = 2mb`)!
  let DY : Submodule K (Matrix (Fin m) (Fin b) K) :=
    { carrier := { Y | ((0 : Matrix (Fin m) (Fin b) K), Y) ∈ W }
      zero_mem' := W.zero_mem
      add_mem' := fun h1 h2 => by simpa using W.add_mem h1 h2
      smul_mem' := fun c _ h => by simpa using W.smul_mem c h }
  let DX : Submodule K (Matrix (Fin m) (Fin b) K) :=
    { carrier := { X | (X, (0 : Matrix (Fin m) (Fin b) K)) ∈ W }
      zero_mem' := W.zero_mem
      add_mem' := fun h1 h2 => by simpa using W.add_mem h1 h2
      smul_mem' := fun c _ h => by simpa using W.smul_mem c h }
  have hDY_dim : finrank K DY + (b - m + 1) = m * b := by
    let φ : W →ₗ[K] Matrix (Fin m) (Fin b) K := (LinearMap.fst K _ _).comp W.subtype
    have hrg : LinearMap.range φ = ⊤ := by
      rw [← hfst_top]; ext X
      simp only [LinearMap.mem_range, φ, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.fst_apply, Submodule.mem_map]
      exact ⟨fun ⟨⟨p, hp⟩, h⟩ => ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩
    let eD : LinearMap.ker φ ≃ₗ[K] DY :=
      { toFun := fun v => ⟨v.1.1.2, by
          have heq : ((0 : Matrix (Fin m) (Fin b) K), v.1.1.2) = v.1.1 := Prod.ext (v.2 : v.1.1.1 = 0).symm rfl
          change ((0 : Matrix (Fin m) (Fin b) K), v.1.1.2) ∈ W; rw [heq]; exact v.1.2⟩
        invFun := fun y => ⟨⟨(0, y.1), y.2⟩, rfl⟩
        left_inv := fun v => by apply Subtype.ext; apply Subtype.ext; exact Prod.ext (v.2 : v.1.1.1 = 0).symm rfl
        right_inv := fun _ => by apply Subtype.ext; rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrg, finrank_top, hdimMat, eD.finrank_eq] at hrn
    have h2mb : 2 * m * b = m * b + m * b := by ring
    omega
  have hDX_dim : finrank K DX + (b - m + 1) = m * b := by
    let φ : W →ₗ[K] Matrix (Fin m) (Fin b) K := (LinearMap.snd K _ _).comp W.subtype
    have hrg : LinearMap.range φ = ⊤ := by
      rw [← hsnd_top]; ext Y
      simp only [LinearMap.mem_range, φ, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.snd_apply, Submodule.mem_map]
      exact ⟨fun ⟨⟨p, hp⟩, h⟩ => ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩
    let eD : LinearMap.ker φ ≃ₗ[K] DX :=
      { toFun := fun v => ⟨v.1.1.1, by
          have heq : (v.1.1.1, (0 : Matrix (Fin m) (Fin b) K)) = v.1.1 := Prod.ext rfl (v.2 : v.1.1.2 = 0).symm
          change (v.1.1.1, (0 : Matrix (Fin m) (Fin b) K)) ∈ W; rw [heq]; exact v.1.2⟩
        invFun := fun x => ⟨⟨(x.1, 0), x.2⟩, rfl⟩
        left_inv := fun v => by apply Subtype.ext; apply Subtype.ext; exact Prod.ext rfl (v.2 : v.1.1.2 = 0).symm
        right_inv := fun _ => by apply Subtype.ext; rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrg, finrank_top, hdimMat, eD.finrank_eq] at hrn
    have h2mb : 2 * m * b = m * b + m * b := by ring
    omega
  have hDYperp_dim : finrank K (matFrobPerp DY) = b - m + 1 := by
    have := finrank_add_finrank_matFrobPerp DY; omega
  have hDXperp_dim : finrank K (matFrobPerp DX) = b - m + 1 := by
    have := finrank_add_finrank_matFrobPerp DX; omega
  -- Helper: if some `m`-subspace `S ≤ K^b` avoids `matFrobPerp DY`, then we hit `T` directly!
  by_cases hY_hits : ∀ S : Submodule K (Fin b → K), finrank K S = m →
      ∃ M ∈ matFrobPerp DY, M ≠ 0 ∧ ∀ i : Fin m, M i ∈ S
  · -- Symmetrically check `matFrobPerp DX`!
    by_cases hX_hits : ∀ S : Submodule K (Fin b → K), finrank K S = m →
        ∃ M ∈ matFrobPerp DX, M ≠ 0 ∧ ∀ i : Fin m, M i ∈ S
    · -- **BOTH `matFrobPerp DX` AND `matFrobPerp DY` HIT EVERY `m`-SUBSPACE!**
      -- Apply `rank_one_rigidity_of_hits_all_m_subspaces` to BOTH!
      obtain ⟨uX, huX_ne, huX_spec⟩ :=
        rank_one_rigidity_of_hits_all_m_subspaces (by omega) hmb (matFrobPerp DX) hDXperp_dim hX_hits
      obtain ⟨uY, huY_ne, huY_spec⟩ :=
        rank_one_rigidity_of_hits_all_m_subspaces (by omega) hmb (matFrobPerp DY) hDYperp_dim hY_hits
      let k : ℕ := b - m + 1
      obtain ⟨U, V, hW_iff⟩ := exists_codim_equations W hW_eq
      -- Show `U r ∈ matFrobPerp DX` and `V r ∈ matFrobPerp DY`!
      have hU_mem : ∀ r : Fin k, U r ∈ matFrobPerp DX := fun r X hX => by
        have h0 := (hW_iff X 0).mp hX r
        simpa [matDot] using h0
      have hV_mem : ∀ r : Fin k, V r ∈ matFrobPerp DY := fun r Y hY => by
        have h0 := (hW_iff 0 Y).mp hY r
        simpa [matDot] using h0
      choose a ha using fun r : Fin k => huX_spec (U r) (hU_mem r)
      choose bv hbv using fun r : Fin k => huY_spec (V r) (hV_mem r)
      -- Show `a : Fin k → (Fin b → K)` and `bv : Fin k → (Fin b → K)` are linearly independent!
      have ha_ind : LinearIndependent K a := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hU0 : ∑ r : Fin k, g r • U r = 0 := by
          ext i j
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
          have hgj : ∑ r : Fin k, g r * a r j = 0 := by
            have := congrFun hg j
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
          calc ∑ r : Fin k, g r * U r i j
              = ∑ r : Fin k, g r * (uX i * a r j) := Finset.sum_congr rfl fun r _ => by rw [ha r i j]
            _ = uX i * ∑ r : Fin k, g r * a r j := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
            _ = 0 := by rw [hgj, mul_zero]
        -- Since `W.map snd = ⊤`, for every `Y`, `∃ X, ∀ r, matDot (U r) X + matDot (V r) Y = 0`.
        -- Wait: linear independence of `(U r, V r)` + `U r` gives `g = 0` via surjectivity of `X ↦ (matDot (U r) X)_r`!
        -- Even cleaner: `∀ Y, ∑ r, g r * matDot (V r) Y = 0` ⇒ `∑ r, g r • V r = 0`!
        have hV0 : ∑ r : Fin k, g r • V r = 0 := by
          ext i j
          have hmem : Matrix.single i j (1 : K) ∈ W.map (LinearMap.snd K _ _) := by rw [hsnd_top]; trivial
          obtain ⟨⟨X, Y⟩, hXY, hYeq⟩ := hmem
          have hYeq' : Y = Matrix.single i j (1 : K) := hYeq
          have hsum0 : ∑ r : Fin k, g r * (matDot (U r) X + matDot (V r) Y) = 0 :=
            Finset.sum_eq_zero fun r _ => by rw [(hW_iff X Y).mp hXY r, mul_zero]
          have hUX0 : ∑ r : Fin k, g r * matDot (U r) X = 0 := by
            have hrew : (∑ r : Fin k, g r * matDot (U r) X) = matDot (∑ r : Fin k, g r • U r) X := by
              unfold matDot; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i' _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j' _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [hrew, hU0]; simp [matDot]
          have hVY0 : ∑ r : Fin k, g r * matDot (V r) Y = 0 := by
            have : (∑ r : Fin k, g r * (matDot (U r) X + matDot (V r) Y)) =
                (∑ r : Fin k, g r * matDot (U r) X) + ∑ r : Fin k, g r * matDot (V r) Y := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [this, hUX0, zero_add] at hsum0; exact hsum0
          have hrew : (∑ r : Fin k, g r * matDot (V r) (Matrix.single i j 1)) =
              (∑ r : Fin k, g r • V r) i j := by
            simp only [matDot_single_right, mul_one, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [← hrew, ← hYeq']; exact hVY0
        -- Now `(U r, V r)` span a `k`-dim space since `ker (X, Y) ↦ (matDot (U r) X + matDot (V r) Y)_r = W` has codim `k`!
        let Φ : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] (Fin k → K) :=
          { toFun := fun p r => matDot (U r) p.1 + matDot (V r) p.2
            map_add' := fun p₁ p₂ => funext fun r => by
              change matDot (U r) (p₁.1 + p₂.1) + matDot (V r) (p₁.2 + p₂.2) =
                (matDot (U r) p₁.1 + matDot (V r) p₁.2) + (matDot (U r) p₂.1 + matDot (V r) p₂.2)
              rw [matDot_add_right, matDot_add_right]; ring
            map_smul' := fun c p => funext fun r => by
              change matDot (U r) (c • p.1) + matDot (V r) (c • p.2) =
                c * (matDot (U r) p.1 + matDot (V r) p.2)
              rw [matDot_smul_right, matDot_smul_right]; ring }
        have hkerΦ : LinearMap.ker Φ = W := by
          ext ⟨X, Y⟩
          simp only [LinearMap.mem_ker, Φ, LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply]
          exact (hW_iff X Y).symm
        have hΦ_surj : Function.Surjective Φ := by
          have hrn := LinearMap.finrank_range_add_finrank_ker Φ
          rw [hkerΦ, hdimAmb] at hrn
          have htop : LinearMap.range Φ = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by simp; omega)
          exact LinearMap.range_eq_top.mp htop
        intro r₀
        obtain ⟨p, hp⟩ := hΦ_surj (Pi.single r₀ 1)
        have h1 : ∑ r : Fin k, g r * Φ p r = g r₀ := by
          rw [hp]
          rw [Finset.sum_eq_single r₀]
          · simp
          · intro r _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ r₀) hm
        have h2 : ∑ r : Fin k, g r * Φ p r = 0 := by
          have hrew : (∑ r : Fin k, g r * Φ p r) =
              matDot (∑ r : Fin k, g r • U r) p.1 + matDot (∑ r : Fin k, g r • V r) p.2 := by
            have hL : (∑ r : Fin k, g r * matDot (U r) p.1) = matDot (∑ r : Fin k, g r • U r) p.1 := by
              unfold matDot; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
            have hR : (∑ r : Fin k, g r * matDot (V r) p.2) = matDot (∑ r : Fin k, g r • V r) p.2 := by
              unfold matDot; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [← hL, ← hR, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by change g r * (matDot (U r) p.1 + matDot (V r) p.2) = _; ring
          rw [hrew, hU0, hV0]; simp [matDot]
        exact h1.symm.trans h2
      have hbv_ind : LinearIndependent K bv := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hV0 : ∑ r : Fin k, g r • V r = 0 := by
          ext i j
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
          have hgj : ∑ r : Fin k, g r * bv r j = 0 := by
            have := congrFun hg j; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
          calc ∑ r : Fin k, g r * V r i j
              = ∑ r : Fin k, g r * (uY i * bv r j) := Finset.sum_congr rfl fun r _ => by rw [hbv r i j]
            _ = uY i * ∑ r : Fin k, g r * bv r j := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
            _ = 0 := by rw [hgj, mul_zero]
        have hU0 : ∑ r : Fin k, g r • U r = 0 := by
          ext i j
          have hmem : Matrix.single i j (1 : K) ∈ W.map (LinearMap.fst K _ _) := by rw [hfst_top]; trivial
          obtain ⟨⟨X, Y⟩, hXY, hXeq⟩ := hmem
          have hXeq' : X = Matrix.single i j (1 : K) := hXeq
          have hsum0 : ∑ r : Fin k, g r * (matDot (U r) X + matDot (V r) Y) = 0 :=
            Finset.sum_eq_zero fun r _ => by rw [(hW_iff X Y).mp hXY r, mul_zero]
          have hVY0 : ∑ r : Fin k, g r * matDot (V r) Y = 0 := by
            have hrew : (∑ r : Fin k, g r * matDot (V r) Y) = matDot (∑ r : Fin k, g r • V r) Y := by
              unfold matDot; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [hrew, hV0]; simp [matDot]
          have hUX0 : ∑ r : Fin k, g r * matDot (U r) X = 0 := by
            have : (∑ r : Fin k, g r * (matDot (U r) X + matDot (V r) Y)) =
                (∑ r : Fin k, g r * matDot (U r) X) + ∑ r : Fin k, g r * matDot (V r) Y := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [this, hVY0, add_zero] at hsum0; exact hsum0
          have hrew : (∑ r : Fin k, g r * matDot (U r) (Matrix.single i j 1)) =
              (∑ r : Fin k, g r • U r) i j := by
            simp only [matDot_single_right, mul_one, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [← hrew, ← hXeq']; exact hUX0
        let Φ : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] (Fin k → K) :=
          { toFun := fun p r => matDot (U r) p.1 + matDot (V r) p.2
            map_add' := fun p₁ p₂ => funext fun r => by
              change matDot (U r) (p₁.1 + p₂.1) + matDot (V r) (p₁.2 + p₂.2) =
                (matDot (U r) p₁.1 + matDot (V r) p₁.2) + (matDot (U r) p₂.1 + matDot (V r) p₂.2)
              rw [matDot_add_right, matDot_add_right]; ring
            map_smul' := fun c p => funext fun r => by
              change matDot (U r) (c • p.1) + matDot (V r) (c • p.2) =
                c * (matDot (U r) p.1 + matDot (V r) p.2)
              rw [matDot_smul_right, matDot_smul_right]; ring }
        have hkerΦ : LinearMap.ker Φ = W := by
          ext ⟨X, Y⟩
          simp only [LinearMap.mem_ker, Φ, LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply]
          exact (hW_iff X Y).symm
        have hΦ_surj : Function.Surjective Φ := by
          have hrn := LinearMap.finrank_range_add_finrank_ker Φ
          rw [hkerΦ, hdimAmb] at hrn
          exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by simp; omega))
        intro r₀
        obtain ⟨p, hp⟩ := hΦ_surj (Pi.single r₀ 1)
        have h1 : ∑ r : Fin k, g r * Φ p r = g r₀ := by
          rw [hp, Finset.sum_eq_single r₀]
          · simp
          · intro r _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ r₀) hm
        have h2 : ∑ r : Fin k, g r * Φ p r = 0 := by
          have hrew : (∑ r : Fin k, g r * Φ p r) =
              matDot (∑ r : Fin k, g r • U r) p.1 + matDot (∑ r : Fin k, g r • V r) p.2 := by
            have hL : (∑ r : Fin k, g r * matDot (U r) p.1) = matDot (∑ r : Fin k, g r • U r) p.1 := by
              unfold matDot; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
            have hR : (∑ r : Fin k, g r * matDot (V r) p.2) = matDot (∑ r : Fin k, g r • V r) p.2 := by
              unfold matDot; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [← hL, ← hR, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by change g r * (matDot (U r) p.1 + matDot (V r) p.2) = _; ring
          rw [hrew, hU0, hV0]; simp [matDot]
        exact h1.symm.trans h2
      -- Row-basis change via invertible `P₁, P₂` with row 0 = `uX, uY`!
      obtain ⟨P₁, hP₁⟩ := exists_unit_matrix_row_zero (by omega : 1 ≤ m) uX huX_ne
      obtain ⟨P₂, hP₂⟩ := exists_unit_matrix_row_zero (by omega : 1 ≤ m) uY huY_ne
      let T' : Matrix (Fin m) (Fin m) K := P₁.1 * T * P₂.1ᵀ
      let c : Fin k → K := fun r => matDot (U r) z₀.1 + matDot (V r) z₀.2
      let i0 : Fin m := ⟨0, by omega⟩
      -- Suffices to build `X', Y' : Matrix (Fin m) (Fin b) K` with `X' * Y'ᵀ = T'` and
      -- `∀ r, dotProduct (a r) (X' i0) + dotProduct (bv r) (Y' i0) = c r`!
      suffices hred : ∃ X' Y' : Matrix (Fin m) (Fin b) K,
          X' * Y'ᵀ = T' ∧ ∀ r : Fin k, dotProduct (a r) (X' i0) + dotProduct (bv r) (Y' i0) = c r by
        obtain ⟨X', Y', hXY', hrow0⟩ := hred
        let X : Matrix (Fin m) (Fin b) K := (P₁⁻¹).1 * X'
        let Y : Matrix (Fin m) (Fin b) K := (P₂⁻¹).1 * Y'
        have hdotX : ∀ r : Fin k, matDot (U r) X = dotProduct (a r) (X' i0) := by
          intro r
          have hP₁X : (P₁.1 * X) i0 = X' i0 := by
            have : P₁.1 * X = X' := by rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
            rw [this]
          calc matDot (U r) X
              = ∑ i : Fin m, ∑ j : Fin b, uX i * a r j * X i j := by
                  unfold matDot; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [ha r i j]
            _ = ∑ j : Fin b, a r j * ∑ i : Fin m, P₁.1 i0 i * X i j := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
                    rw [show P₁.1 i0 i = uX i from congrFun hP₁ i]; ring
            _ = dotProduct (a r) (X' i0) := by
                  unfold dotProduct; refine Finset.sum_congr rfl fun j _ => ?_
                  have : (∑ i : Fin m, P₁.1 i0 i * X i j) = (P₁.1 * X) i0 j := rfl
                  rw [this, hP₁X]
        have hdotY : ∀ r : Fin k, matDot (V r) Y = dotProduct (bv r) (Y' i0) := by
          intro r
          have hP₂Y : (P₂.1 * Y) i0 = Y' i0 := by
            have : P₂.1 * Y = Y' := by rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
            rw [this]
          calc matDot (V r) Y
              = ∑ i : Fin m, ∑ j : Fin b, uY i * bv r j * Y i j := by
                  unfold matDot; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hbv r i j]
            _ = ∑ j : Fin b, bv r j * ∑ i : Fin m, P₂.1 i0 i * Y i j := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
                    rw [show P₂.1 i0 i = uY i from congrFun hP₂ i]; ring
            _ = dotProduct (bv r) (Y' i0) := by
                  unfold dotProduct; refine Finset.sum_congr rfl fun j _ => ?_
                  have : (∑ i : Fin m, P₂.1 i0 i * Y i j) = (P₂.1 * Y) i0 j := rfl
                  rw [this, hP₂Y]
        refine ⟨(X - z₀.1, Y - z₀.2), ?_, ?_⟩
        · rw [hW_iff]; intro r
          have h1 : matDot (U r) (X - z₀.1) = matDot (U r) X - matDot (U r) z₀.1 := by
            rw [sub_eq_add_neg, matDot_add_right, ← neg_one_smul K z₀.1, matDot_smul_right]; ring
          have h2 : matDot (V r) (Y - z₀.2) = matDot (V r) Y - matDot (V r) z₀.2 := by
            rw [sub_eq_add_neg, matDot_add_right, ← neg_one_smul K z₀.2, matDot_smul_right]; ring
          rw [h1, h2, hdotX r, hdotY r]
          have hc_eq : dotProduct (a r) (X' i0) + dotProduct (bv r) (Y' i0) = matDot (U r) z₀.1 + matDot (V r) z₀.2 := hrow0 r
          linear_combination hc_eq
        · have h1 : (z₀ + (X - z₀.1, Y - z₀.2)).1 = X := by change z₀.1 + (X - z₀.1) = X; abel
          have h2 : (z₀ + (X - z₀.1, Y - z₀.2)).2 = Y := by change z₀.2 + (Y - z₀.2) = Y; abel
          rw [h1, h2]
          calc X * Yᵀ = ((P₁⁻¹).1 * X') * (Y'ᵀ * ((P₂⁻¹).1)ᵀ) := by rw [Matrix.transpose_mul]
            _ = (P₁⁻¹).1 * (X' * Y'ᵀ) * ((P₂⁻¹).1)ᵀ := by simp only [Matrix.mul_assoc]
            _ = (P₁⁻¹).1 * (P₁.1 * T * P₂.1ᵀ) * ((P₂⁻¹).1)ᵀ := by rw [hXY']
            _ = ((P₁⁻¹).1 * P₁.1) * T * (P₂.1ᵀ * ((P₂⁻¹).1)ᵀ) := by simp only [Matrix.mul_assoc]
            _ = T := by
                have hR : P₂.1ᵀ * ((P₂⁻¹).1)ᵀ = 1 := by
                  rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
                rw [Units.inv_mul, Matrix.one_mul, hR, Matrix.mul_one]
      -- Now solve `hred` by splitting on `T' i0 i0 ≠ 0` vs `T' i0 i0 = 0`!
      by_cases hT00 : T' i0 i0 ≠ 0
      · -- **Case 4A (`T' 0 0 ≠ 0`):** use `m = 1` surjectivity (`codim k = b - m + 1 ≤ b - 1`)!
        let ψ1 : (Matrix (Fin 1) (Fin b) K × Matrix (Fin 1) (Fin b) K) →ₗ[K] (Fin k → K) :=
          { toFun := fun p r => dotProduct (a r) (p.1 0) + dotProduct (bv r) (p.2 0)
            map_add' := fun p₁ p₂ => funext fun r => by
              change dotProduct (a r) (p₁.1 0 + p₂.1 0) + dotProduct (bv r) (p₁.2 0 + p₂.2 0) =
                (dotProduct (a r) (p₁.1 0) + dotProduct (bv r) (p₁.2 0)) +
                (dotProduct (a r) (p₂.1 0) + dotProduct (bv r) (p₂.2 0))
              rw [dotProduct_add, dotProduct_add]; ring
            map_smul' := fun s p => funext fun r => by
              change dotProduct (a r) (s • p.1 0) + dotProduct (bv r) (s • p.2 0) =
                s * (dotProduct (a r) (p.1 0) + dotProduct (bv r) (p.2 0))
              rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring }
        have hψ1_surj : Function.Surjective ψ1 := fun target => by
          obtain ⟨y, hy⟩ := dotProduct_map_surjective_of_linearIndependent bv hbv_ind target
          refine ⟨(0, Matrix.of fun _ => y), funext fun r => ?_⟩
          change dotProduct (a r) 0 + dotProduct (bv r) y = target r
          rw [dotProduct_zero, zero_add]; exact congrFun hy r
        obtain ⟨z1, hz1⟩ := hψ1_surj c
        have hker1_dim : 2 * 1 * b - k ≤ finrank K (LinearMap.ker ψ1) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker ψ1
          rw [LinearMap.range_eq_top.mpr hψ1_surj, finrank_top, Module.finrank_prod, Module.finrank_matrix] at hrn
          simp only [Fintype.card_fin, Module.finrank_self, mul_one, Module.finrank_pi] at hrn
          omega
        obtain ⟨w1, hw1, hdot00⟩ := matmul_surjective_of_codim_le_b_sub_m (m := 1) (b := b) (k := k)
          (by omega) (by dsimp only [k]; omega) z1 (LinearMap.ker ψ1) hker1_dim
          (Matrix.of fun _ _ => T' i0 i0)
        let x0 : Fin b → K := (z1 + w1).1 0
        let y0 : Fin b → K := (z1 + w1).2 0
        have hx0y0 : dotProduct x0 y0 = T' i0 i0 := by
          have h := congrFun (congrFun hdot00 0) 0
          simpa [Matrix.mul_apply, x0, y0, dotProduct] using h
        have hrow0_eq : ∀ r : Fin k, dotProduct (a r) x0 + dotProduct (bv r) y0 = c r := by
          intro r
          have hw1r : dotProduct (a r) (w1.1 0) + dotProduct (bv r) (w1.2 0) = 0 := congrFun hw1 r
          have hz1r : dotProduct (a r) (z1.1 0) + dotProduct (bv r) (z1.2 0) = c r := congrFun hz1 r
          change dotProduct (a r) (z1.1 0 + w1.1 0) + dotProduct (bv r) (z1.2 0 + w1.2 0) = c r
          rw [dotProduct_add, dotProduct_add]; linear_combination hz1r + hw1r
        -- Extend `(x0, y0)` via nondegenerate pairing on `y0⊥ × x0⊥` (dim `b - 1 ≥ m - 1`)!
        let dotY0 : (Fin b → K) →ₗ[K] K :=
          { toFun := fun v => dotProduct v y0, map_add' := fun _ _ => add_dotProduct _ _ _,
            map_smul' := fun _ _ => by simp [smul_dotProduct] }
        let dotX0 : (Fin b → K) →ₗ[K] K :=
          { toFun := fun w => dotProduct x0 w, map_add' := fun _ _ => dotProduct_add _ _ _,
            map_smul' := fun _ _ => by simp [dotProduct_smul] }
        let A₁ : Submodule K (Fin b → K) := LinearMap.ker dotY0
        let A₂ : Submodule K (Fin b → K) := LinearMap.ker dotX0
        have hA₁_dim : m - 1 ≤ finrank K A₁ := by
          have hsurj : Function.Surjective dotY0 := fun s =>
            ⟨(s * (T' i0 i0)⁻¹) • x0, by
              change dotProduct ((s * (T' i0 i0)⁻¹) • x0) y0 = s
              rw [smul_dotProduct, hx0y0, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hT00, mul_one]⟩
          have hrn := LinearMap.finrank_range_add_finrank_ker dotY0
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrn
          have hV : finrank K (Fin b → K) = b := by simp
          rw [hV] at hrn; dsimp only [A₁]; omega
        have hnd : ∀ v ∈ A₁, (∀ w ∈ A₂, dotProduct v w = 0) → v = 0 := by
          intro v hvA₁ hvorth
          -- Every `z : Fin b → K` decomposes as `((x0 · z)/(x0 · y0)) • y0 + w` with `w ∈ A₂`!
          have hall0 : ∀ z : Fin b → K, dotProduct v z = 0 := by
            intro z
            let lam : K := dotProduct x0 z * (T' i0 i0)⁻¹
            let w : Fin b → K := z - lam • y0
            have hwA₂ : w ∈ A₂ := by
              change dotProduct x0 (z - lam • y0) = 0
              rw [dotProduct_sub, dotProduct_smul, hx0y0, smul_eq_mul]
              dsimp only [lam]; field_simp [hT00]; ring
            have hvw := hvorth w hwA₂
            have hvy0 : dotProduct v y0 = 0 := hvA₁
            calc dotProduct v z = dotProduct v (w + lam • y0) := by
                  congr 1; dsimp only [w]; abel
              _ = dotProduct v w + lam * dotProduct v y0 := by
                  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
              _ = 0 := by rw [hvw, hvy0, mul_zero, add_zero]
          funext j; simpa [dotProduct_single] using hall0 (Pi.single j 1)
        let M : Matrix (Fin (m - 1)) (Fin (m - 1)) K := Matrix.of fun i j =>
          T' ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ -
            (T' i0 i0)⁻¹ * T' ⟨i.1 + 1, by omega⟩ i0 * T' i0 ⟨j.1 + 1, by omega⟩
        obtain ⟨x', y', hx'_mem, hy'_mem, hxy'⟩ :=
          nondegenerate_subspaces_realize_matrix A₁ A₂ hA₁_dim hnd M
        let X' : Matrix (Fin m) (Fin b) K := Matrix.of fun i =>
          if hi : i.1 = 0 then x0 else ((T' i0 i0)⁻¹ * T' i i0) • x0 + x' ⟨i.1 - 1, by omega⟩
        let Y' : Matrix (Fin m) (Fin b) K := Matrix.of fun j =>
          if hj : j.1 = 0 then y0 else ((T' i0 i0)⁻¹ * T' i0 j) • y0 + y' ⟨j.1 - 1, by omega⟩
        have hX'0 : X' i0 = x0 := by funext t; simp [X', i0]
        have hY'0 : Y' i0 = y0 := by funext t; simp [Y', i0]
        refine ⟨X', Y', ?_, fun r => by rw [hX'0, hY'0]; exact hrow0_eq r⟩
        ext i j
        change dotProduct (X' i) (Y' j) = T' i j
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
        · have hi' : i = i0 := Fin.ext hi; have hj' : j = i0 := Fin.ext hj
          subst hi'; subst hj'; rw [hX'0, hY'0, hx0y0]
        · have hi' : i = i0 := Fin.ext hi; subst hi'
          have hYj : Y' j = ((T' i0 i0)⁻¹ * T' i0 j) • y0 + y' ⟨j.1 - 1, by omega⟩ := by
            funext t; simp [Y', hj]
          rw [hX'0, hYj, dotProduct_add, dotProduct_smul, smul_eq_mul, hx0y0,
            show dotProduct x0 (y' ⟨j.1 - 1, by omega⟩) = 0 from hy'_mem ⟨j.1 - 1, by omega⟩]
          field_simp [hT00]; ring
        · have hj' : j = i0 := Fin.ext hj; subst hj'
          have hXi : X' i = ((T' i0 i0)⁻¹ * T' i i0) • x0 + x' ⟨i.1 - 1, by omega⟩ := by
            funext t; simp [X', hi]
          rw [hY'0, hXi, add_dotProduct, smul_dotProduct, smul_eq_mul, hx0y0,
            show dotProduct (x' ⟨i.1 - 1, by omega⟩) y0 = 0 from hx'_mem ⟨i.1 - 1, by omega⟩]
          field_simp [hT00]; ring
        · have hXi : X' i = ((T' i0 i0)⁻¹ * T' i i0) • x0 + x' ⟨i.1 - 1, by omega⟩ := by
            funext t; simp [X', hi]
          have hYj : Y' j = ((T' i0 i0)⁻¹ * T' i0 j) • y0 + y' ⟨j.1 - 1, by omega⟩ := by
            funext t; simp [Y', hj]
          rw [hXi, hYj, add_dotProduct, dotProduct_add, dotProduct_add,
            smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hx0y0,
            show dotProduct x0 (y' ⟨j.1 - 1, by omega⟩) = 0 from hy'_mem ⟨j.1 - 1, by omega⟩,
            show dotProduct (x' ⟨i.1 - 1, by omega⟩) y0 = 0 from hx'_mem ⟨i.1 - 1, by omega⟩,
            hxy' ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩]
          have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          have hj_eq : (⟨(j.1 - 1) + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
          simp only [M, Matrix.of_apply, hi_eq, hj_eq]
          field_simp [hT00]; ring
      · -- **Case 4B (`T' 0 0 = 0`):** find `x0 ≠ 0, y0 ≠ 0, x0 · y0 = 0` satisfying constraints, then extend!
        push Not at hT00
        let H1 : Submodule K (Fin b → K) := Submodule.span K (Set.range bv)
        have hH1_dim : finrank K H1 = k := by rw [finrank_span_eq_card hbv_ind, Fintype.card_fin]
        have hH1_ne_top : H1 ≠ ⊤ := fun htop => by
          have : finrank K H1 = b := by rw [htop, finrank_top]; simp
          dsimp only [k] at hH1_dim; omega
        obtain ⟨v0, hv0_not⟩ : ∃ v0 : Fin b → K, v0 ∉ H1 := by
          by_contra hall; push Not at hall; exact hH1_ne_top (eq_top_iff.mpr fun v _ => hall v)
        -- Helper: for ANY `x0 ∉ H1`, `bv` extended by `x0` is linearly independent (`k + 1` vectors)!
        have hext_ind : ∀ x0 : Fin b → K, x0 ∉ H1 →
            LinearIndependent K (Fin.snoc bv x0) := by
          intro x0 hx0
          rw [Fintype.linearIndependent_iff]; intro g hg
          have hsplit : (∑ r : Fin k, g r.castSucc • bv r) + g (Fin.last k) • x0 = 0 := by
            have h1 := Fin.sum_univ_castSucc (fun i : Fin (k + 1) => g i • (Fin.snoc bv x0 : Fin (k + 1) → Fin b → K) i)
            rw [hg] at h1
            have h2 : (∑ r : Fin k, g r.castSucc • (Fin.snoc bv x0 : Fin (k + 1) → Fin b → K) r.castSucc) =
                ∑ r : Fin k, g r.castSucc • bv r :=
              Finset.sum_congr rfl fun r _ => by rw [Fin.snoc_castSucc]
            have h3 : g (Fin.last k) • (Fin.snoc bv x0 : Fin (k + 1) → Fin b → K) (Fin.last k) =
                g (Fin.last k) • x0 := by rw [Fin.snoc_last]
            rw [h2, h3] at h1; exact h1.symm
          have hglast : g (Fin.last k) = 0 := by
            by_contra hne
            have hx_in : x0 ∈ H1 := by
              have h1 : x0 = -(g (Fin.last k))⁻¹ • ∑ r : Fin k, g r.castSucc • bv r := by
                have h2 : g (Fin.last k) • x0 = -∑ r : Fin k, g r.castSucc • bv r :=
                  eq_neg_of_add_eq_zero_right hsplit
                calc x0 = (g (Fin.last k))⁻¹ • (g (Fin.last k) • x0) := by
                      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
                  _ = -(g (Fin.last k))⁻¹ • ∑ r : Fin k, g r.castSucc • bv r := by
                      rw [h2, smul_neg, neg_smul]
              rw [h1]
              exact H1.smul_mem _ (H1.sum_mem fun r _ => H1.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩))
            exact hx0 hx_in
          rw [hglast, zero_smul, add_zero] at hsplit
          have hginit := Fintype.linearIndependent_iff.mp hbv_ind (fun r => g r.castSucc) hsplit
          intro i
          refine Fin.lastCases hglast (fun r => hginit r) i
        -- Build `(x0, y0)` with `x0 ≠ 0`, `y0 ≠ 0`, `x0 · y0 = 0`, `∀ r, a r · x0 + bv r · y0 = c r`!
        have hex_x0y0 : ∃ x0 y0 : Fin b → K, x0 ≠ 0 ∧ y0 ≠ 0 ∧ dotProduct x0 y0 = 0 ∧
            ∀ r : Fin k, dotProduct (a r) x0 + dotProduct (bv r) y0 = c r := by
          by_cases hm3 : 3 ≤ m
          · -- `m ≥ 3`: use `x0 = v0 ∉ H1`, kernel of `y ↦ (bv r · y, x0 · y)` has dim `b - (k + 1) = m - 2 ≥ 1`!
            have hv0_ne : v0 ≠ 0 := fun h => hv0_not (h ▸ H1.zero_mem)
            let bv0 : Fin (k + 1) → Fin b → K := Fin.snoc bv v0
            let φ : (Fin b → K) →ₗ[K] (Fin (k + 1) → K) :=
              { toFun := fun y i => dotProduct (bv0 i) y
                map_add' := fun y₁ y₂ => funext fun i => dotProduct_add (bv0 i) y₁ y₂
                map_smul' := fun s y => funext fun i => by
                  change dotProduct (bv0 i) (s • y) = s * dotProduct (bv0 i) y
                  rw [dotProduct_smul, smul_eq_mul] }
            have hφ_surj : Function.Surjective φ :=
              dotProduct_map_surjective_of_linearIndependent bv0 (hext_ind v0 hv0_not)
            obtain ⟨y1, hy1⟩ := hφ_surj (Fin.snoc (fun r => c r - dotProduct (a r) v0) 0)
            have hker_pos : 0 < finrank K (LinearMap.ker φ) := by
              have hrn := LinearMap.finrank_range_add_finrank_ker φ
              rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top] at hrn
              have h1 : finrank K (Fin (k + 1) → K) = k + 1 := by simp
              have h2 : finrank K (Fin b → K) = b := by simp
              rw [h1, h2] at hrn; dsimp only [k] at hrn; omega
            have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot => by
              rw [hbot, finrank_bot] at hker_pos; omega
            obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
            let y0 : Fin b → K := if y1 ≠ 0 then y1 else y1 + w
            have hy0_ne : y0 ≠ 0 := by
              by_cases h1 : y1 ≠ 0
              · simp [y0, h1]
              · push Not at h1; simp [y0, h1, hw_ne]
            have hφy0 : φ y0 = Fin.snoc (fun r => c r - dotProduct (a r) v0) 0 := by
              by_cases h1 : y1 ≠ 0
              · simp [y0, h1, hy1]
              · have hw0 : φ w = 0 := hw_ker
                simp only [y0, h1, ↓reduceIte, map_add, hy1, hw0, add_zero]
            refine ⟨v0, y0, hv0_ne, hy0_ne, ?_, fun r => ?_⟩
            · have h := congrFun hφy0 (Fin.last k)
              simpa [φ, bv0, Fin.snoc_last] using h
            · have h := congrFun hφy0 r.castSucc
              simp only [φ, bv0, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc] at h
              linear_combination h
          · -- `m = 2`: `k = b - 1 ≥ 2 > 1 = b - k`, so `∃ h ∈ H1, ∃ r0, a r0 · h ≠ 0`!
            have hm2 : m = 2 := by omega
            have hk_eq : k = b - 1 := by dsimp only [k]; omega
            let φA : (Fin b → K) →ₗ[K] (Fin k → K) :=
              { toFun := fun x r => dotProduct (a r) x
                map_add' := fun _ _ => funext fun r => dotProduct_add _ _ _
                map_smul' := fun _ _ => funext fun r => by simp [dotProduct_smul] }
            have hφA_surj : Function.Surjective φA :=
              dotProduct_map_surjective_of_linearIndependent a ha_ind
            have hkerA_dim : finrank K (LinearMap.ker φA) = 1 := by
              have hrn := LinearMap.finrank_range_add_finrank_ker φA
              rw [LinearMap.range_eq_top.mpr hφA_surj, finrank_top] at hrn
              have h1 : finrank K (Fin k → K) = k := by simp
              have h2 : finrank K (Fin b → K) = b := by simp
              rw [h1, h2] at hrn; omega
            have hnotle : ¬ (H1 ≤ LinearMap.ker φA) := fun hle => by
              have := Submodule.finrank_mono hle; omega
            obtain ⟨h, hhH1, hhnot⟩ : ∃ h ∈ H1, h ∉ LinearMap.ker φA := by
              by_contra hall; push Not at hall; exact hnotle hall
            have hex_r0 : ∃ r0 : Fin k, dotProduct (a r0) h ≠ 0 := by
              by_contra hall; push Not at hall; exact hhnot (funext hall)
            obtain ⟨r0, hr0⟩ := hex_r0
            let x0 : Fin b → K := if dotProduct (a r0) v0 ≠ c r0 then v0 else v0 + h
            have hx0_notH1 : x0 ∉ H1 := by
              by_cases hc0 : dotProduct (a r0) v0 ≠ c r0
              · simp [x0, hc0, hv0_not]
              · simp only [x0, hc0, ↓reduceIte]
                intro hmem; exact hv0_not (by simpa using H1.sub_mem hmem hhH1)
            have hx0_ne : x0 ≠ 0 := fun h0 => hx0_notH1 (h0 ▸ H1.zero_mem)
            have hx0_diff : dotProduct (a r0) x0 ≠ c r0 := by
              by_cases hc0 : dotProduct (a r0) v0 ≠ c r0
              · simp [x0, hc0]
              · push Not at hc0; simp only [x0, hc0, ne_eq, not_true_eq_false, ↓reduceIte]
                rw [dotProduct_add, hc0]; intro heq
                exact hr0 (by linear_combination heq)
            obtain ⟨y0, hy0⟩ := dotProduct_map_surjective_of_linearIndependent (Fin.snoc bv x0)
              (hext_ind x0 hx0_notH1) (Fin.snoc (fun r => c r - dotProduct (a r) x0) 0)
            have hy0_ne : y0 ≠ 0 := by
              intro h0
              have h : dotProduct (bv r0) y0 = c r0 - dotProduct (a r0) x0 := by
                have h' := congrFun hy0 r0.castSucc
                simpa [Fin.snoc_castSucc] using h'
              rw [h0, dotProduct_zero] at h
              exact hx0_diff (by linear_combination h)
            refine ⟨x0, y0, hx0_ne, hy0_ne, ?_, fun r => ?_⟩
            · have h := congrFun hy0 (Fin.last k); simpa [Fin.snoc_last] using h
            · have h : dotProduct (bv r) y0 = c r - dotProduct (a r) x0 := by
                have h' := congrFun hy0 r.castSucc
                simpa [Fin.snoc_castSucc] using h'
              linear_combination h
        obtain ⟨x0, y0, hx0_ne, hy0_ne, hx0y0, hrow0_eq⟩ := hex_x0y0
        -- Pick `e_x, e_y` with `e_x · y0 = 1` and `x0 · e_y = 1`!
        have hex_ex : ∃ ex : Fin b → K, dotProduct ex y0 = 1 := by
          have hex : ∃ j : Fin b, y0 j ≠ 0 := by
            by_contra hall; push Not at hall; exact hy0_ne (funext hall)
          obtain ⟨j, hj⟩ := hex
          exact ⟨Pi.single j (y0 j)⁻¹, by rw [single_dotProduct, inv_mul_cancel₀ hj]⟩
        have hex_ey : ∃ ey : Fin b → K, dotProduct x0 ey = 1 := by
          have hex : ∃ j : Fin b, x0 j ≠ 0 := by
            by_contra hall; push Not at hall; exact hx0_ne (funext hall)
          obtain ⟨j, hj⟩ := hex
          exact ⟨Pi.single j (x0 j)⁻¹, by rw [dotProduct_single, mul_inv_cancel₀ hj]⟩
        obtain ⟨ex, hex1⟩ := hex_ex
        obtain ⟨ey, hey1⟩ := hex_ey
        -- Define `A₁ = {v | v · y0 = 0 ∧ v · ey = 0}` and `A₂ = {w | x0 · w = 0 ∧ ex · w = 0}`!
        let fA₁ : (Fin b → K) →ₗ[K] (K × K) :=
          { toFun := fun v => (dotProduct v y0, dotProduct v ey)
            map_add' := fun v₁ v₂ => Prod.ext (add_dotProduct v₁ v₂ y0) (add_dotProduct v₁ v₂ ey)
            map_smul' := fun s v => Prod.ext (by simp [smul_dotProduct]) (by simp [smul_dotProduct]) }
        let A₁ : Submodule K (Fin b → K) := LinearMap.ker fA₁
        let fA₂ : (Fin b → K) →ₗ[K] (K × K) :=
          { toFun := fun w => (dotProduct x0 w, dotProduct ex w)
            map_add' := fun w₁ w₂ => Prod.ext (dotProduct_add x0 w₁ w₂) (dotProduct_add ex w₁ w₂)
            map_smul' := fun s w => Prod.ext (by simp [dotProduct_smul]) (by simp [dotProduct_smul]) }
        let A₂ : Submodule K (Fin b → K) := LinearMap.ker fA₂
        have hA₁_dim : m - 1 ≤ finrank K A₁ := by
          have hrn := LinearMap.finrank_range_add_finrank_ker fA₁
          have hrg_le : finrank K (LinearMap.range fA₁) ≤ 2 := by
            calc finrank K (LinearMap.range fA₁) ≤ finrank K (K × K) := Submodule.finrank_le _
              _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
          have hV : finrank K (Fin b → K) = b := by simp
          rw [hV] at hrn; dsimp only [A₁]; omega
        have hnd : ∀ v ∈ A₁, (∀ w ∈ A₂, dotProduct v w = 0) → v = 0 := by
          intro v hvA₁ hvorth
          have hvy0 : dotProduct v y0 = 0 := congrArg Prod.fst hvA₁
          have hvey : dotProduct v ey = 0 := congrArg Prod.snd hvA₁
          -- Decompose any `z : Fin b → K` as `a • ey + c • y0 + w` with `w ∈ A₂`!
          have hall0 : ∀ z : Fin b → K, dotProduct v z = 0 := by
            intro z
            let a1 : K := dotProduct x0 z
            let c1 : K := dotProduct ex z - a1 * dotProduct ex ey
            let w : Fin b → K := z - a1 • ey - c1 • y0
            have hwA₂ : w ∈ A₂ := by
              apply Prod.ext
              · change dotProduct x0 (z - a1 • ey - c1 • y0) = 0
                rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
                  smul_eq_mul, smul_eq_mul, hey1, hx0y0]
                dsimp only [a1]; ring
              · change dotProduct ex (z - a1 • ey - c1 • y0) = 0
                rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
                  smul_eq_mul, smul_eq_mul, hex1]
                dsimp only [c1]; ring
            have hvw := hvorth w hwA₂
            calc dotProduct v z = dotProduct v (w + a1 • ey + c1 • y0) := by
                  congr 1; dsimp only [w]; abel
              _ = dotProduct v w + a1 * dotProduct v ey + c1 * dotProduct v y0 := by
                  rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
              _ = 0 := by rw [hvw, hvey, hvy0]; ring
          funext j; simpa [dotProduct_single] using hall0 (Pi.single j 1)
        let M : Matrix (Fin (m - 1)) (Fin (m - 1)) K := Matrix.of fun i j =>
          T' ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ -
            T' ⟨i.1 + 1, by omega⟩ i0 * T' i0 ⟨j.1 + 1, by omega⟩ * dotProduct ex ey
        obtain ⟨x', y', hx'_mem, hy'_mem, hxy'⟩ :=
          nondegenerate_subspaces_realize_matrix A₁ A₂ hA₁_dim hnd M
        let X' : Matrix (Fin m) (Fin b) K := Matrix.of fun i =>
          if hi : i.1 = 0 then x0 else T' i i0 • ex + x' ⟨i.1 - 1, by omega⟩
        let Y' : Matrix (Fin m) (Fin b) K := Matrix.of fun j =>
          if hj : j.1 = 0 then y0 else T' i0 j • ey + y' ⟨j.1 - 1, by omega⟩
        have hX'0 : X' i0 = x0 := by funext t; simp [X', i0]
        have hY'0 : Y' i0 = y0 := by funext t; simp [Y', i0]
        refine ⟨X', Y', ?_, fun r => by rw [hX'0, hY'0]; exact hrow0_eq r⟩
        ext i j
        change dotProduct (X' i) (Y' j) = T' i j
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
        · have hi' : i = i0 := Fin.ext hi; have hj' : j = i0 := Fin.ext hj
          subst hi'; subst hj'; rw [hX'0, hY'0, hx0y0, hT00]
        · have hi' : i = i0 := Fin.ext hi; subst hi'
          have hYj : Y' j = T' i0 j • ey + y' ⟨j.1 - 1, by omega⟩ := by funext t; simp [Y', hj]
          rw [hX'0, hYj, dotProduct_add, dotProduct_smul, smul_eq_mul, hey1,
            show dotProduct x0 (y' ⟨j.1 - 1, by omega⟩) = 0 from congrArg Prod.fst (hy'_mem ⟨j.1 - 1, by omega⟩)]
          ring
        · have hj' : j = i0 := Fin.ext hj; subst hj'
          have hXi : X' i = T' i i0 • ex + x' ⟨i.1 - 1, by omega⟩ := by funext t; simp [X', hi]
          rw [hY'0, hXi, add_dotProduct, smul_dotProduct, smul_eq_mul, hex1,
            show dotProduct (x' ⟨i.1 - 1, by omega⟩) y0 = 0 from congrArg Prod.fst (hx'_mem ⟨i.1 - 1, by omega⟩)]
          ring
        · have hXi : X' i = T' i i0 • ex + x' ⟨i.1 - 1, by omega⟩ := by funext t; simp [X', hi]
          have hYj : Y' j = T' i0 j • ey + y' ⟨j.1 - 1, by omega⟩ := by funext t; simp [Y', hj]
          rw [hXi, hYj, add_dotProduct, dotProduct_add, dotProduct_add,
            smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            show dotProduct ex (y' ⟨j.1 - 1, by omega⟩) = 0 from congrArg Prod.snd (hy'_mem ⟨j.1 - 1, by omega⟩),
            show dotProduct (x' ⟨i.1 - 1, by omega⟩) ey = 0 from congrArg Prod.snd (hx'_mem ⟨i.1 - 1, by omega⟩),
            hxy' ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩]
          have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          have hj_eq : (⟨(j.1 - 1) + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
          simp only [M, Matrix.of_apply, hi_eq, hj_eq]; ring
    · -- `matFrobPerp DX` is avoided by some `m`-subspace `S`! Swap factors & transpose `T`!
      push Not at hX_hits
      obtain ⟨S, hSdim, hSavoid⟩ := hX_hits
      let bS : Module.Basis (Fin m) K S := (Module.finBasis K S).reindex (finCongr hSdim)
      let Y : Matrix (Fin m) (Fin b) K := Matrix.of fun i => (bS i).1
      have hYlin : LinearIndependent K (fun i : Fin m => Y i) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact Fintype.linearIndependent_iff.mp bS.linearIndependent g
          (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hg))
      have hYspan : Submodule.span K (Set.range fun r : Fin m => Y r) = S := by
        apply le_antisymm
        · exact Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact (bS r).2)
        · intro v hv
          have hrep := bS.sum_repr ⟨v, hv⟩
          have hv' : v = ∑ r : Fin m, bS.repr ⟨v, hv⟩ r • Y r := by
            have h1 := congrArg Subtype.val hrep
            rw [Submodule.coe_sum] at h1; exact h1.symm
          rw [hv']
          exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      have hYmem : Y - z₀.2 ∈ W.map (LinearMap.snd K _ _) := by rw [hsnd_top]; trivial
      obtain ⟨w₁, hw₁, hw₁_snd⟩ := hYmem
      let X₀ : Matrix (Fin m) (Fin b) K := z₀.1 + w₁.1
      have hYeq : z₀.2 + w₁.2 = Y := by
        have : w₁.2 = Y - z₀.2 := hw₁_snd; rw [this]; abel
      obtain ⟨A, hADX, hA⟩ := mul_transpose_surjective_of_avoids_perp DX Y hYlin
        (fun M hM hrows => by
          by_contra hMne
          have ⟨i, hi⟩ := hSavoid M hM hMne
          exact hi (hYspan ▸ hrows i))
        (Tᵀ - Y * X₀ᵀ)
      refine ⟨w₁ + (A, 0), W.add_mem hw₁ hADX, ?_⟩
      have h1 : (z₀ + (w₁ + (A, 0))).1 = X₀ + A := by change z₀.1 + (w₁.1 + A) = (z₀.1 + w₁.1) + A; abel
      have h2 : (z₀ + (w₁ + (A, 0))).2 = Y := by change z₀.2 + (w₁.2 + 0) = Y; rw [add_zero]; exact hYeq
      rw [h1, h2]
      calc (X₀ + A) * Yᵀ = (Y * (X₀ + A)ᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (Y * X₀ᵀ + Y * Aᵀ)ᵀ := by rw [Matrix.transpose_add, Matrix.mul_add]
        _ = Tᵀᵀ := by rw [hA, add_sub_cancel]
        _ = T := Matrix.transpose_transpose T
  · -- `matFrobPerp DY` is avoided by some `m`-subspace `S`!
    push Not at hY_hits
    obtain ⟨S, hSdim, hSavoid⟩ := hY_hits
    let bS : Module.Basis (Fin m) K S := (Module.finBasis K S).reindex (finCongr hSdim)
    let X : Matrix (Fin m) (Fin b) K := Matrix.of fun i => (bS i).1
    have hXlin : LinearIndependent K (fun i : Fin m => X i) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      exact Fintype.linearIndependent_iff.mp bS.linearIndependent g
        (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hg))
    have hXspan : Submodule.span K (Set.range fun r : Fin m => X r) = S := by
      apply le_antisymm
      · exact Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact (bS r).2)
      · intro v hv
        have hrep := bS.sum_repr ⟨v, hv⟩
        have hv' : v = ∑ r : Fin m, bS.repr ⟨v, hv⟩ r • X r := by
          have h1 := congrArg Subtype.val hrep
          rw [Submodule.coe_sum] at h1; exact h1.symm
        rw [hv']
        exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hXmem : X - z₀.1 ∈ W.map (LinearMap.fst K _ _) := by rw [hfst_top]; trivial
    obtain ⟨w₁, hw₁, hw₁_fst⟩ := hXmem
    let Y₀ : Matrix (Fin m) (Fin b) K := z₀.2 + w₁.2
    have hXeq : z₀.1 + w₁.1 = X := by
      have : w₁.1 = X - z₀.1 := hw₁_fst; rw [this]; abel
    obtain ⟨B, hBDY, hB⟩ := mul_transpose_surjective_of_avoids_perp DY X hXlin
      (fun M hM hrows => by
        by_contra hMne
        have ⟨i, hi⟩ := hSavoid M hM hMne
        exact hi (hXspan ▸ hrows i))
      (T - X * Y₀ᵀ)
    refine ⟨w₁ + (0, B), W.add_mem hw₁ hBDY, ?_⟩
    have h1 : (z₀ + (w₁ + (0, B))).1 = X := by change z₀.1 + (w₁.1 + 0) = X; rw [add_zero]; exact hXeq
    have h2 : (z₀ + (w₁ + (0, B))).2 = Y₀ + B := by change z₀.2 + (w₁.2 + B) = (z₀.2 + w₁.2) + B; abel
    rw [h1, h2, Matrix.transpose_add, Matrix.mul_add, hB, add_sub_cancel]

/-- **`[ADVANCE B1.3 — UPGRADED RECTANGULAR SHEET-COVER LOWER BOUND ≥ |K|^{b - m + 2}]`:**
Over **EVERY** finite field `K` and **ALL** `2 ≤ m < b`, any finite cover of `(K^{m × b})²`
by affine sheets each avoiding at least one target of `(X, Y) ↦ X * Yᵀ` has size
**at least `|K|^{b - m + 2}`** (upgrading Track 14/17's `|K|^{b - m + 1}` bound by a full factor of `|K|`)! -/
theorem matmul_rect_sheet_cover_lb {K : Type*} [Field K] [Fintype K] {m b : ℕ}
    (hm : 2 ≤ m) (hmb : m < b)
    {ι : Type*} (I : Finset ι)
    (z : ι → Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : ι → Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (havoid : ∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) K,
      ∀ w ∈ W α, (z α + w).1 * (z α + w).2ᵀ ≠ T)
    (hcover : ∀ p : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K,
      ∃ α ∈ I, p - z α ∈ W α) :
    Fintype.card K ^ (b - m + 2) ≤ I.card := by
  classical
  have hdimAmb : finrank K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = 2 * m * b := by
    rw [Module.finrank_prod, Module.finrank_matrix]; simp; ring
  have hdim_le : ∀ α ∈ I, finrank K (W α) + (b - m + 2) ≤ 2 * m * b := by
    intro α hα
    obtain ⟨T, hT⟩ := havoid α hα
    by_contra hgt; push Not at hgt
    have hge : 2 * m * b - (b - m + 1) ≤ finrank K (W α) := by omega
    obtain ⟨w, hw, hEq⟩ := matmul_surjective_of_codim_le_b_sub_m_add_one hm hmb (z α) (W α) hge T
    exact hT w hw hEq
  let q := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos
  have hcard_amb : Fintype.card (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = q ^ (2 * m * b) := by
    rw [Module.card_eq_pow_finrank (K := K), hdimAmb]
  have hsheet_le : ∀ α ∈ I, Fintype.card (W α) * q ^ (b - m + 2) ≤ q ^ (2 * m * b) := by
    intro α hα
    rw [Module.card_eq_pow_finrank (K := K) (V := W α), ← pow_add]
    exact Nat.pow_le_pow_right hq_pos (hdim_le α hα)
  have hunion : Fintype.card (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) ≤
      ∑ α ∈ I, Fintype.card (W α) := by
    let S : ι → Finset (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) :=
      fun α => Finset.univ.filter (fun p => p - z α ∈ W α)
    have hsub : Finset.univ ⊆ I.biUnion S := fun p _ => by
      obtain ⟨α, hα, hp⟩ := hcover p
      exact Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
    have hcardS : ∀ α, (S α).card = Fintype.card (W α) := fun α => by
      have heq : S α = Finset.univ.image (fun w : W α => z α + w.1) := by
        ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hp => ⟨⟨p - z α, hp⟩, add_sub_cancel (z α) p⟩,
          fun ⟨w, hw⟩ => by rw [← hw]; simp [w.2]⟩
      rw [heq, Finset.card_image_of_injective _ (fun w₁ w₂ h => Subtype.ext (add_left_cancel h))]; simp
    calc Fintype.card (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
        = Finset.univ.card := Finset.card_univ.symm
      _ ≤ (I.biUnion S).card := Finset.card_le_card hsub
      _ ≤ ∑ α ∈ I, (S α).card := Finset.card_biUnion_le
      _ = ∑ α ∈ I, Fintype.card (W α) := Finset.sum_congr rfl fun α _ => hcardS α
  have hmul : q ^ (2 * m * b) * q ^ (b - m + 2) ≤ I.card * q ^ (2 * m * b) := by
    calc q ^ (2 * m * b) * q ^ (b - m + 2)
        = Fintype.card (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) * q ^ (b - m + 2) := by rw [hcard_amb]
      _ ≤ (∑ α ∈ I, Fintype.card (W α)) * q ^ (b - m + 2) := Nat.mul_le_mul_right _ hunion
      _ = ∑ α ∈ I, Fintype.card (W α) * q ^ (b - m + 2) := Finset.sum_mul _ _ _
      _ ≤ ∑ _α ∈ I, q ^ (2 * m * b) := Finset.sum_le_sum hsheet_le
      _ = I.card * q ^ (2 * m * b) := by simp
  rw [mul_comm] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hq_pos _)

/-- Universal codimension-`b` avoiding witness `{row 0 of X = 0}` avoiding `I_m` (`1 ≤ m ≤ b`, every field `K`). -/
theorem matmul_rect_zero_row_avoiding_witness {K : Type*} [Field K] {m b : ℕ}
    (hm : 1 ≤ m) (_hmb : m ≤ b) :
    ∃ (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
      (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
      (T : Matrix (Fin m) (Fin m) K),
      finrank K W + b = 2 * m * b ∧
      ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T := by
  classical
  let i0 : Fin m := ⟨0, hm⟩
  let φ : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] (Fin b → K) :=
    { toFun := fun p => p.1 i0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ_surj : Function.Surjective φ := fun v =>
    ⟨(Matrix.of fun i => if i = i0 then v else 0, 0), by
      funext j; change (if i0 = i0 then v else 0) j = v j; simp⟩
  have hdim : finrank K (LinearMap.ker φ) + b = 2 * m * b := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_prod, Module.finrank_matrix] at hrn
    simp only [Fintype.card_fin, Module.finrank_self, mul_one, Module.finrank_pi] at hrn
    have h2mb : m * b + m * b = 2 * m * b := by ring
    omega
  refine ⟨0, LinearMap.ker φ, 1, hdim, fun w hw hEq => ?_⟩
  have h00 := congrFun (congrFun hEq i0) i0
  have hw0 : w.1 i0 = 0 := hw
  simp [Matrix.mul_apply, hw0] at h00

/-- **`[ADVANCE B1.4 — COMPLETE EXACT CLASSIFICATION FOR m = 2, b ≥ 3 (EVERY FIELD K)]`:**
For **EVERY** field `K` and **EVERY** `b ≥ 3`, `minAvoidCodim(2, b, K) = b`:
1. Every affine sheet of codimension `≤ b - 1` in `(K^{2 × b})²` is surjective onto `K^{2 × 2}`, AND
2. There exists a codimension-`b` affine sheet avoiding `I_2`! -/
theorem matmul_m2_rect_exact_min_avoid_codim {K : Type*} [Field K] {b : ℕ} (hb : 3 ≤ b) :
    (∀ (z₀ : Matrix (Fin 2) (Fin b) K × Matrix (Fin 2) (Fin b) K)
       (W : Submodule K (Matrix (Fin 2) (Fin b) K × Matrix (Fin 2) (Fin b) K)),
       2 * 2 * b - (b - 1) ≤ finrank K W →
       ∀ T : Matrix (Fin 2) (Fin 2) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 2) (Fin b) K × Matrix (Fin 2) (Fin b) K)
       (W : Submodule K (Matrix (Fin 2) (Fin b) K × Matrix (Fin 2) (Fin b) K))
       (T : Matrix (Fin 2) (Fin 2) K),
       finrank K W + b = 2 * 2 * b ∧
       ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) := by
  refine ⟨fun z₀ W hW T => ?_, matmul_rect_zero_row_avoiding_witness (by omega) (by omega)⟩
  exact matmul_surjective_of_codim_le_b_sub_m_add_one (le_refl 2) (by omega) z₀ W (by omega) T

/-- **`[ADVANCE B1.5 — UNIVERSAL SUB-b RECTANGULAR AVOIDING WITNESS OF CODIM (b - m + 1)(b - m + 2)]`:**
For **EVERY** field `K` and **ALL** `2 ≤ m ≤ b ≤ 2 * m - 1` (setting `s := b - m + 1`, so `1 ≤ s ≤ m`),
fixing the leading `s × s` blocks of the bottom `s` rows of BOTH `X` and `Y` to be unit
upper-triangular (`1` on diagonal, `0` below diagonal) gives an explicit affine sheet of
codimension **`s * (s + 1) = (b - m + 1) * (b - m + 2)`** avoiding `T = diag(I_{m - s}, 0_s)`!
- At `m = b` (`s = 1`): recovers Track 17's exact codim-`2` square witness.
- At `b = m + 1, m ≥ 6` (`s = 2`): gives codim **`6 < b`**, strictly refuting `minAvoidCodim(m, b, K) = b`
  for rectangular `m ≥ 3`! -/
theorem matmul_rect_upper_triangular_avoiding_witness {K : Type*} [Field K] {m b : ℕ}
    (hm : 2 ≤ m) (hmb : m ≤ b) (hb_le : b ≤ 2 * m - 1) :
    ∃ (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
      (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
      (T : Matrix (Fin m) (Fin m) K),
      finrank K W + (b - m + 1) * (b - m + 2) = 2 * m * b ∧
      ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T := by
  classical
  let s : ℕ := b - m + 1
  have hs1 : 1 ≤ s := by omega
  have hsm : s ≤ m := by omega
  have hsb : s ≤ b := by omega
  let r : ℕ := m - s
  have hrm : r + s = m := by omega
  -- Index set `LowerTri s = {(i, j) : Fin s × Fin s | j.1 ≤ i.1}` of cardinality `s * (s + 1) / 2`!
  let idxSet : Finset (Fin s × Fin s) := Finset.univ.filter (fun p => p.2.1 ≤ p.1.1)
  have hidx_card : 2 * idxSet.card = s * (s + 1) := by
    have hsum : idxSet.card = ∑ i : Fin s, (i.1 + 1) := by
      have hbi : idxSet = Finset.univ.biUnion (fun i : Fin s =>
          (Finset.univ.filter (fun j : Fin s => j.1 ≤ i.1)).image (fun j => (i, j))) := by
        ext ⟨i, j⟩
        simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨fun h => ⟨i, j, h, rfl⟩, fun ⟨i', j', hj', hEq⟩ => by
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact hj'⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj h).2)]
        have hcard : (Finset.univ.filter (fun j : Fin s => j.1 ≤ i.1)).card = (Finset.range (i.1 + 1)).card := by
          refine Finset.card_bij (fun j _ => j.1)
            (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
            (fun _ _ _ _ h => Fin.ext h)
            (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hn; change n ≤ i.1; omega⟩, rfl⟩)
        rw [hcard, Finset.card_range]
      · intro i₁ _ i₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        rintro _ h1 h2
        rw [Finset.mem_image] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    rw [hsum]
    have hgauss : ∀ n : ℕ, 2 * ∑ i : Fin n, (i.1 + 1) = n * (n + 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc, mul_add]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]; ring
    exact hgauss s
  -- Linear map extracting the lower-triangular entries of the bottom `s` rows of `X` and `Y`!
  let φ : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] ((idxSet → K) × (idxSet → K)) :=
    { toFun := fun p =>
        (fun ij => p.1 ⟨r + ij.1.1.1, by omega⟩ ⟨ij.1.2.1, by omega⟩,
         fun ij => p.2 ⟨r + ij.1.1.1, by omega⟩ ⟨ij.1.2.1, by omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨f, g⟩
    let X : Matrix (Fin m) (Fin b) K := Matrix.of fun i j =>
      if h : r ≤ i.1 ∧ j.1 < s ∧ j.1 ≤ i.1 - r then
        f ⟨(⟨i.1 - r, by omega⟩, ⟨j.1, h.2.1⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2⟩⟩
      else 0
    let Y : Matrix (Fin m) (Fin b) K := Matrix.of fun i j =>
      if h : r ≤ i.1 ∧ j.1 < s ∧ j.1 ≤ i.1 - r then
        g ⟨(⟨i.1 - r, by omega⟩, ⟨j.1, h.2.1⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2⟩⟩
      else 0
    refine ⟨(X, Y), Prod.ext (funext fun ij => ?_) (funext fun ij => ?_)⟩
    · have hij : ij.1.2.1 ≤ ij.1.1.1 := (Finset.mem_filter.mp ij.2).2
      have hcond : r ≤ r + ij.1.1.1 ∧ ij.1.2.1 < s ∧ ij.1.2.1 ≤ (r + ij.1.1.1) - r :=
        ⟨by omega, ij.1.2.isLt, by omega⟩
      change X ⟨r + ij.1.1.1, by omega⟩ ⟨ij.1.2.1, by omega⟩ = f ij
      simp only [X, Matrix.of_apply]
      split_ifs
      congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp
    · have hij : ij.1.2.1 ≤ ij.1.1.1 := (Finset.mem_filter.mp ij.2).2
      have hcond : r ≤ r + ij.1.1.1 ∧ ij.1.2.1 < s ∧ ij.1.2.1 ≤ (r + ij.1.1.1) - r :=
        ⟨by omega, ij.1.2.isLt, by omega⟩
      change Y ⟨r + ij.1.1.1, by omega⟩ ⟨ij.1.2.1, by omega⟩ = g ij
      simp only [Y, Matrix.of_apply]
      split_ifs
      congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp
  have hdimW : finrank K (LinearMap.ker φ) + s * (s + 1) = 2 * m * b := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_matrix] at hrn
    simp only [Fintype.card_fin, Module.finrank_self, mul_one, Module.finrank_pi, Fintype.card_coe] at hrn
    have h2 : idxSet.card + idxSet.card = s * (s + 1) := by omega
    have h2mb : m * b + m * b = 2 * m * b := by ring
    omega
  -- Shift `z₀` putting `1` on the diagonal of the leading `s × s` block of the bottom `s` rows of `X` and `Y`!
  let diagMat : Matrix (Fin m) (Fin b) K := Matrix.of fun i j =>
    if r ≤ i.1 ∧ j.1 < s ∧ i.1 = r + j.1 then 1 else 0
  let z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K := (diagMat, diagMat)
  let T : Matrix (Fin m) (Fin m) K := Matrix.diagonal fun i => if i.1 < r then 1 else 0
  refine ⟨z₀, LinearMap.ker φ, T, by simpa [s, show b - m + 1 + 1 = b - m + 2 by omega] using hdimW, ?_⟩
  intro w hw hEq
  set X := (z₀ + w).1; set Y := (z₀ + w).2
  -- Show the bottom `s` rows of `X` and `Y` are BOTH linearly independent (unit lower-triangular leading `s × s` block)!
  have htri_ind : ∀ (M : Matrix (Fin m) (Fin b) K),
      (∀ i j : Fin s, j.1 ≤ i.1 → M ⟨r + i.1, by omega⟩ ⟨j.1, by omega⟩ = if i = j then 1 else 0) →
      LinearIndependent K (fun i : Fin s => M ⟨r + i.1, by omega⟩) := by
    intro M htri
    rw [Fintype.linearIndependent_iff]; intro g hg
    -- Strong induction downwards from `s - 1`? Even simpler: strong induction upwards on `j`!
    -- Wait: lower-triangular (`M i j = 0` for `j < i`? No, we set `j ≤ i` to `δ_{ij}`, so column `j` has `1` at `i = j` and `0` BELOW `i > j`, i.e., UPPER triangular in the bottom `s` rows — so `i = 0` is checked at `j = 0`, wait: `∑_i g i * M (r + i) j = g j + ∑_{i < j} g i * M (r + i) j = 0`, so induction UPWARDS on `j`!!)
    have hall : ∀ n ≤ s, ∀ j : Fin s, j.1 < n → g j = 0 := by
      intro n; induction n with
      | zero => intro _ j hj; omega
      | succ n ih =>
        intro hn j hj
        by_cases hlt : j.1 < n
        · exact ih (by omega) j hlt
        · have hjn : j.1 = n := by omega
          have hcol := congrFun hg ⟨j.1, by omega⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
          rw [Finset.sum_eq_single j] at hcol
          · have hjj := htri j j (le_refl _)
            simp only [↓reduceIte] at hjj
            rw [hjj, mul_one] at hcol; exact hcol
          · intro i _ hij
            by_cases hilt : i.1 < j.1
            · rw [ih (by omega) i (by omega), zero_mul]
            · have hji : j.1 ≤ i.1 := by omega
              rw [htri i j hji]; simp [hij]
          · intro hm; exact absurd (Finset.mem_univ j) hm
    intro j; exact hall s (le_refl s) j j.isLt
  have hX_tri : ∀ i j : Fin s, j.1 ≤ i.1 → X ⟨r + i.1, by omega⟩ ⟨j.1, by omega⟩ = if i = j then 1 else 0 := by
    intro i j hij
    have hw0 : w.1 ⟨r + i.1, by omega⟩ ⟨j.1, by omega⟩ = 0 :=
      congrFun (congrArg Prod.fst hw) ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    change diagMat ⟨r + i.1, by omega⟩ ⟨j.1, by omega⟩ + w.1 ⟨r + i.1, by omega⟩ ⟨j.1, by omega⟩ = _
    rw [hw0, add_zero]; simp only [diagMat, Matrix.of_apply]
    by_cases hEqij : i = j
    · subst hEqij; simp [i.isLt]
    · have hne : i.1 ≠ j.1 := fun h => hEqij (Fin.ext h)
      simp [hne, hEqij]
  have hY_tri : ∀ i j : Fin s, j.1 ≤ i.1 → Y ⟨r + i.1, by omega⟩ ⟨j.1, by omega⟩ = if i = j then 1 else 0 := by
    intro i j hij
    have hw0 : w.2 ⟨r + i.1, by omega⟩ ⟨j.1, by omega⟩ = 0 :=
      congrFun (congrArg Prod.snd hw) ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    change diagMat ⟨r + i.1, by omega⟩ ⟨j.1, by omega⟩ + w.2 ⟨r + i.1, by omega⟩ ⟨j.1, by omega⟩ = _
    rw [hw0, add_zero]; simp only [diagMat, Matrix.of_apply]
    by_cases hEqij : i = j
    · subst hEqij; simp [i.isLt]
    · have hne : i.1 ≠ j.1 := fun h => hEqij (Fin.ext h)
      simp [hne, hEqij]
  have hX2_ind : LinearIndependent K (fun i : Fin s => X ⟨r + i.1, by omega⟩) := htri_ind X hX_tri
  have hY2_ind : LinearIndependent K (fun i : Fin s => Y ⟨r + i.1, by omega⟩) := htri_ind Y hY_tri
  -- Show ALL `m` rows of `X` are linearly independent (using `X₁ * Y₁ᵀ = I_r`, `X₂ * Y₁ᵀ = 0`, and `hX2_ind`)!
  have hX_all_ind : LinearIndependent K (fun i : Fin m => X i) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg1 : ∀ j : Fin m, j.1 < r → g j = 0 := by
      intro j hj
      have hdot : dotProduct (∑ i : Fin m, g i • X i) (Y j) = 0 := by rw [hg, zero_dotProduct]
      have hlin_sum : dotProduct (∑ i : Fin m, g i • X i) (Y j) = ∑ i : Fin m, g i * dotProduct (X i) (Y j) := by
        simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      rw [hlin_sum] at hdot
      have hTij : ∀ i : Fin m, dotProduct (X i) (Y j) = T i j := fun i => congrFun (congrFun hEq i) j
      simp_rw [hTij] at hdot
      rw [Finset.sum_eq_single j] at hdot
      · simp [T, Matrix.diagonal, hj] at hdot; exact hdot
      · intro i _ hij; simp [T, Matrix.diagonal, hij]
      · intro hm'; exact absurd (Finset.mem_univ j) hm'
    have hsum2 : ∑ i : Fin s, g ⟨r + i.1, by omega⟩ • X ⟨r + i.1, by omega⟩ = 0 := by
      rw [← hg]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < r)]
      have hpart1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < r), g i • X i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hg1 i (Finset.mem_filter.mp hi).2, zero_smul]
      rw [hpart1, zero_add]
      refine (Finset.sum_bij (fun (i : Fin s) _ => (⟨r + i.1, by omega⟩ : Fin m))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬(r + i.1 < r); omega⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi => ⟨⟨i.1 - r, by have := (Finset.mem_filter.mp hi).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
        (fun _ _ => rfl)).symm
    have hg2 := Fintype.linearIndependent_iff.mp hX2_ind (fun i => g ⟨r + i.1, by omega⟩) hsum2
    intro i
    by_cases hilt : i.1 < r
    · exact hg1 i hilt
    · have : i = ⟨r + (i.1 - r), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]; exact hg2 ⟨i.1 - r, by omega⟩
  -- Since `X * Y₂ᵀ = 0`, `rowspan(Y₂) ≤ ker(v ↦ X *ᵥ v)` which has dimension `b - m = s - 1`, contradicting `dim(rowspan Y₂) = s`!
  let ΦX : (Fin b → K) →ₗ[K] (Fin m → K) :=
    { toFun := fun v i => dotProduct (X i) v
      map_add' := fun _ _ => funext fun i => dotProduct_add _ _ _
      map_smul' := fun _ _ => funext fun i => by simp [dotProduct_smul] }
  have hΦX_surj : Function.Surjective ΦX :=
    dotProduct_map_surjective_of_linearIndependent (fun i => X i) hX_all_ind
  have hker_dim : finrank K (LinearMap.ker ΦX) = b - m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ΦX
    rw [LinearMap.range_eq_top.mpr hΦX_surj, finrank_top] at hrn
    have h1 : finrank K (Fin m → K) = m := by simp
    have h2 : finrank K (Fin b → K) = b := by simp
    rw [h1, h2] at hrn; omega
  let RY₂ : Submodule K (Fin b → K) := Submodule.span K (Set.range fun j : Fin s => Y ⟨r + j.1, by omega⟩)
  have hRY₂_dim : finrank K RY₂ = s := by rw [finrank_span_eq_card hY2_ind, Fintype.card_fin]
  have hRY₂_le : RY₂ ≤ LinearMap.ker ΦX := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    funext i
    change dotProduct (X i) (Y ⟨r + j.1, by omega⟩) = 0
    have h := congrFun (congrFun hEq i) ⟨r + j.1, by omega⟩
    have hT0 : T i ⟨r + j.1, by omega⟩ = 0 := by
      simp only [T, Matrix.diagonal]
      by_cases hEq' : i = ⟨r + j.1, by omega⟩
      · subst hEq'; simp [show ¬(r + j.1 < r) by omega]
      · simp [hEq']
    exact h.trans hT0
  have hle := Submodule.finrank_mono hRY₂_le
  rw [hRY₂_dim, hker_dim] at hle
  omega

end RectangularMatmul

/-! ## Section 2: `[FRONTIER B2]` Exact `q² + q` Covers of `Q_3⁻¹(0)`, Universal `𝔽_q` Odd-`b` Bounds, & Asymptotically Optimal `(1 + O(2^{-k})) · 2^{2k}` Odd-`b` Covers Over `𝔽₂` -/

section OddHyperbolicCovers

/-! ### 2.1 Hyperbolic Quadratic Form, Polar Form, Orthocomplement, & Affine-to-Linear Lifting (`|K| ≥ 3`) -/

/-- Affine sheet `z₀ + W = { z | z - z₀ ∈ W }` inside any `K`-vector space `V`. -/
def affineSheetSet {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (z₀ : V) (W : Submodule K V) : Set V :=
  { z | z - z₀ ∈ W }

/-- Standard hyperbolic quadratic form `Q_b(x, y) = x · y` on `K^b × K^b`. -/
def hyperbolicQ (K : Type*) [Field K] (b : ℕ) (z : (Fin b → K) × (Fin b → K)) : K :=
  dotProduct z.1 z.2

/-- Symmetric polar bilinear form `ω((x₁, y₁), (x₂, y₂)) = x₁ · y₂ + x₂ · y₁` of `Q_b`. -/
def hyperbolicPolar (K : Type*) [Field K] (b : ℕ) :
    ((Fin b → K) × (Fin b → K)) →ₗ[K] (((Fin b → K) × (Fin b → K)) →ₗ[K] K) where
  toFun z₁ :=
    { toFun := fun z₂ => dotProduct z₁.1 z₂.2 + dotProduct z₂.1 z₁.2
      map_add' := fun a c => by
        simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_dotProduct]; ring
      map_smul' := fun c a => by
        simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, RingHom.id_apply]; ring }
  map_add' a c := by
    apply LinearMap.ext; intro z₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]; ring
  map_smul' c a := by
    apply LinearMap.ext; intro z₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, RingHom.id_apply]; ring

lemma hyperbolicQ_add {K : Type*} [Field K] {b : ℕ}
    (z₁ z₂ : (Fin b → K) × (Fin b → K)) :
    hyperbolicQ K b (z₁ + z₂) =
      hyperbolicQ K b z₁ + hyperbolicPolar K b z₁ z₂ + hyperbolicQ K b z₂ := by
  simp only [hyperbolicQ, hyperbolicPolar, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
  ring

lemma hyperbolicQ_smul {K : Type*} [Field K] {b : ℕ}
    (c : K) (z : (Fin b → K) × (Fin b → K)) :
    hyperbolicQ K b (c • z) = c * c * hyperbolicQ K b z := by
  simp only [hyperbolicQ, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  ring

lemma hyperbolicPolar_symm {K : Type*} [Field K] {b : ℕ}
    (z₁ z₂ : (Fin b → K) × (Fin b → K)) :
    hyperbolicPolar K b z₁ z₂ = hyperbolicPolar K b z₂ z₁ := by
  simp only [hyperbolicPolar, LinearMap.coe_mk, AddHom.coe_mk]
  ring

lemma hyperbolicPolar_self {K : Type*} [Field K] {b : ℕ}
    (z : (Fin b → K) × (Fin b → K)) :
    hyperbolicPolar K b z z = 2 * hyperbolicQ K b z := by
  simp only [hyperbolicPolar, hyperbolicQ, LinearMap.coe_mk, AddHom.coe_mk]
  ring

lemma hyperbolicPolar_nondegen {K : Type*} [Field K] {b : ℕ}
    (z : (Fin b → K) × (Fin b → K))
    (h : ∀ w : (Fin b → K) × (Fin b → K), hyperbolicPolar K b z w = 0) :
    z = 0 := by
  apply Prod.ext
  · funext i
    have hi := h (0, Pi.single i 1)
    simp only [hyperbolicPolar, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_single,
      zero_dotProduct, add_zero, mul_one] at hi
    exact hi
  · funext i
    have hi := h (Pi.single i 1, 0)
    simp only [hyperbolicPolar, LinearMap.coe_mk, AddHom.coe_mk, single_dotProduct,
      dotProduct_zero, zero_add, one_mul] at hi
    exact hi

/-- Polar orthocomplement `W⊥` in `K^b × K^b` with respect to `hyperbolicPolar K b`. -/
def hypPerp {K : Type*} [Field K] {b : ℕ}
    (W : Submodule K ((Fin b → K) × (Fin b → K))) :
    Submodule K ((Fin b → K) × (Fin b → K)) where
  carrier := { z | ∀ w ∈ W, hyperbolicPolar K b z w = 0 }
  zero_mem' := fun _ _ => by simp
  add_mem' := fun h1 h2 w hw => by
    simp only [map_add, LinearMap.add_apply, h1 w hw, h2 w hw, add_zero]
  smul_mem' := fun c _ h w hw => by
    simp only [map_smul, LinearMap.smul_apply, h w hw, smul_zero]

lemma finrank_add_finrank_hypPerp {K : Type*} [Field K] {b : ℕ}
    (W : Submodule K ((Fin b → K) × (Fin b → K))) :
    finrank K W + finrank K (hypPerp W) = 2 * b := by
  classical
  let φ : ((Fin b → K) × (Fin b → K)) →ₗ[K] (W →ₗ[K] K) :=
    { toFun := fun z => (hyperbolicPolar K b z).comp W.subtype
      map_add' := fun z₁ z₂ => by
        apply LinearMap.ext; intro w; simp [map_add]
      map_smul' := fun c z => by
        apply LinearMap.ext; intro w; simp [map_smul] }
  have hker : LinearMap.ker φ = hypPerp W := by
    ext z
    simp only [LinearMap.mem_ker, φ, LinearMap.ext_iff, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply, Subtype.forall]
    rfl
  have hsurj : Function.Surjective φ := by
    -- Injectivity of `hyperbolicPolar K b : V →ₗ (V →ₗ K)` implies bijectivity (equal finrank `2*b`).
    have hinj : Function.Injective (hyperbolicPolar K b) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      exact hyperbolicPolar_nondegen z fun w => by simpa using LinearMap.congr_fun hz w
    have hdimV : finrank K ((Fin b → K) × (Fin b → K)) =
        finrank K (((Fin b → K) × (Fin b → K)) →ₗ[K] K) := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    have hbij : Function.Surjective (hyperbolicPolar K b) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimV).mp hinj
    intro ψ
    obtain ⟨π, hπ⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    obtain ⟨z, hz⟩ := hbij (ψ.comp π)
    refine ⟨z, ?_⟩
    apply LinearMap.ext; intro w
    change hyperbolicPolar K b z w.1 = ψ w
    rw [hz]
    have hπw : π w.1 = w := LinearMap.congr_fun hπ w
    change ψ (π w.1) = ψ w
    rw [hπw]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
    Module.finrank_linearMap, Module.finrank_self, mul_one,
    Module.finrank_prod, Module.finrank_fin_fun] at hrn
  omega

lemma hypPerp_hypPerp {K : Type*} [Field K] {b : ℕ}
    (W : Submodule K ((Fin b → K) × (Fin b → K))) :
    hypPerp (hypPerp W) = W := by
  have hle : W ≤ hypPerp (hypPerp W) := fun w hw z hz => by
    rw [hyperbolicPolar_symm]; exact hz w hw
  have h1 := finrank_add_finrank_hypPerp W
  have h2 := finrank_add_finrank_hypPerp (hypPerp W)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

lemma hypPerp_sup_eq_inf {K : Type*} [Field K] {b : ℕ}
    (W₁ W₂ : Submodule K ((Fin b → K) × (Fin b → K))) :
    hypPerp (W₁ ⊔ W₂) = hypPerp W₁ ⊓ hypPerp W₂ := by
  ext z
  constructor
  · intro hz
    exact ⟨fun w hw => hz w (Submodule.mem_sup_left hw),
      fun w hw => hz w (Submodule.mem_sup_right hw)⟩
  · rintro ⟨h1, h2⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    rw [map_add, h1 u hu, h2 v hv, add_zero]

lemma hypPerp_inf_eq_sup {K : Type*} [Field K] {b : ℕ}
    (W₁ W₂ : Submodule K ((Fin b → K) × (Fin b → K))) :
    hypPerp (W₁ ⊓ W₂) = hypPerp W₁ ⊔ hypPerp W₂ := by
  calc hypPerp (W₁ ⊓ W₂)
      = hypPerp (hypPerp (hypPerp W₁) ⊓ hypPerp (hypPerp W₂)) := by
          rw [hypPerp_hypPerp, hypPerp_hypPerp]
    _ = hypPerp (hypPerp (hypPerp W₁ ⊔ hypPerp W₂)) := by rw [hypPerp_sup_eq_inf]
    _ = hypPerp W₁ ⊔ hypPerp W₂ := hypPerp_hypPerp _

/-- Every constant-`Q_b` affine sheet has totally polar-isotropic direction `W ≤ W⊥` and `finrank W ≤ b`. -/
lemma hyperbolic_const_sheet_totally_isotropic {K : Type*} [Field K] {b : ℕ}
    (z₀ : (Fin b → K) × (Fin b → K))
    (W : Submodule K ((Fin b → K) × (Fin b → K))) (val : K)
    (hconst : ∀ w ∈ W, hyperbolicQ K b (z₀ + w) = val) :
    W ≤ hypPerp W ∧ finrank K W ≤ b := by
  have hQ0 : hyperbolicQ K b z₀ = val := by simpa using hconst 0 W.zero_mem
  have hiso : W ≤ hypPerp W := by
    intro u hu v hv
    have h1 := hconst u hu
    have h2 := hconst v hv
    have h3 := hconst (u + v) (W.add_mem hu hv)
    rw [hyperbolicQ_add, hQ0] at h1 h2
    rw [hyperbolicQ_add, hQ0, map_add, hyperbolicQ_add] at h3
    linear_combination h3 - h1 - h2
  have hdim : finrank K W ≤ b := by
    have hle := Submodule.finrank_mono hiso
    have hsum := finrank_add_finrank_hypPerp W
    omega
  exact ⟨hiso, hdim⟩

/-- General-field pairwise nonempty intersection of `b`-dimensional affine sheets in `Q_b⁻¹(0)`. -/
lemma hyperbolic_dim_b_sheets_nonempty_inter_general {K : Type*} [Field K] {b : ℕ}
    (z₁ z₂ : (Fin b → K) × (Fin b → K))
    (W₁ W₂ : Submodule K ((Fin b → K) × (Fin b → K)))
    (hd₁ : finrank K W₁ = b) (hd₂ : finrank K W₂ = b)
    (hQ₁ : ∀ w ∈ W₁, hyperbolicQ K b (z₁ + w) = 0)
    (hQ₂ : ∀ w ∈ W₂, hyperbolicQ K b (z₂ + w) = 0) :
    ∃ z : (Fin b → K) × (Fin b → K), z ∈ affineSheetSet z₁ W₁ ∧ z ∈ affineSheetSet z₂ W₂ := by
  have hiso₁ := (hyperbolic_const_sheet_totally_isotropic z₁ W₁ 0 hQ₁).1
  have hiso₂ := (hyperbolic_const_sheet_totally_isotropic z₂ W₂ 0 hQ₂).1
  have hperp₁ : hypPerp W₁ = W₁ :=
    (Submodule.eq_of_le_of_finrank_eq hiso₁ (by have := finrank_add_finrank_hypPerp W₁; omega)).symm
  have hperp₂ : hypPerp W₂ = W₂ :=
    (Submodule.eq_of_le_of_finrank_eq hiso₂ (by have := finrank_add_finrank_hypPerp W₂; omega)).symm
  have hQz₁ : hyperbolicQ K b z₁ = 0 := by simpa using hQ₁ 0 W₁.zero_mem
  have hQz₂ : hyperbolicQ K b z₂ = 0 := by simpa using hQ₂ 0 W₂.zero_mem
  have hdiff_perp : z₁ - z₂ ∈ hypPerp (W₁ ⊓ W₂) := by
    intro w hw
    have h1 := hQ₁ w hw.1
    have h2 := hQ₂ w hw.2
    rw [hyperbolicQ_add, hQz₁, zero_add] at h1
    rw [hyperbolicQ_add, hQz₂, zero_add] at h2
    rw [map_sub, LinearMap.sub_apply]
    linear_combination h1 - h2
  rw [hypPerp_inf_eq_sup, hperp₁, hperp₂, Submodule.mem_sup] at hdiff_perp
  rcases hdiff_perp with ⟨u₁, hu₁, u₂, hu₂, heq⟩
  refine ⟨z₂ + u₂, ?_, ?_⟩
  · change (z₂ + u₂) - z₁ ∈ W₁
    have hrew : (z₂ + u₂) - z₁ = -u₁ := by
      have : z₁ - z₂ = u₁ + u₂ := heq.symm
      calc (z₂ + u₂) - z₁ = -(z₁ - z₂) + u₂ := by abel
        _ = -(u₁ + u₂) + u₂ := by rw [this]
        _ = -u₁ := by abel
    rw [hrew]; exact W₁.neg_mem hu₁
  · change (z₂ + u₂) - z₂ ∈ W₂
    simpa using hu₂

open Classical in
/-- Exact cardinality `|Q_b⁻¹(0)| = q^(b-1) * (q^b + q - 1)` over every finite field `K` (`1 ≤ b`). -/
lemma hyperbolic_fiber0_card_general {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b) :
    (Finset.univ.filter fun z : (Fin b → K) × (Fin b → K) => hyperbolicQ K b z = 0).card =
      Fintype.card K ^ (b - 1) * (Fintype.card K ^ b + Fintype.card K - 1) := by
  classical
  let q := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos
  have hfiber_y : ∀ y : Fin b → K,
      (Finset.univ.filter fun x : Fin b → K => dotProduct x y = 0).card =
        if y = 0 then q ^ b else q ^ (b - 1) := by
    intro y
    by_cases hy : y = 0
    · subst hy
      simp only [dotProduct_zero, ↓reduceIte, Finset.filter_true, Finset.card_univ,
        Fintype.card_pi, Finset.prod_const, Fintype.card_fin, q]
    · simp only [hy, ↓reduceIte]
      let L : (Fin b → K) →ₗ[K] K :=
        { toFun := fun x => dotProduct x y
          map_add' := fun _ _ => add_dotProduct _ _ _
          map_smul' := fun _ _ => by simp [smul_dotProduct] }
      have hL_surj : Function.Surjective L := by
        have hex : ∃ i : Fin b, y i ≠ 0 := by
          by_contra hall; push Not at hall; exact hy (funext hall)
        obtain ⟨i, hi⟩ := hex
        intro c
        refine ⟨Pi.single i (c * (y i)⁻¹), ?_⟩
        change dotProduct (Pi.single i (c * (y i)⁻¹)) y = c
        rw [single_dotProduct, mul_assoc, inv_mul_cancel₀ hi, mul_one]
      have hker_dim : finrank K (LinearMap.ker L) = b - 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker L
        rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self] at hrn
        have hdimV : finrank K (Fin b → K) = b := by simp
        rw [hdimV] at hrn; omega
      have hcard_ker : Fintype.card (LinearMap.ker L) = q ^ (b - 1) := by
        rw [Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker L), hker_dim]
      have hcard_filt : (Finset.univ.filter fun x : Fin b → K => dotProduct x y = 0).card =
          Fintype.card (LinearMap.ker L) := by
        rw [Fintype.card_subtype]; rfl
      rw [hcard_filt, hcard_ker]
  have hcount :
      (Finset.univ.filter fun z : (Fin b → K) × (Fin b → K) => hyperbolicQ K b z = 0).card =
      ∑ y : Fin b → K, (Finset.univ.filter fun x : Fin b → K => dotProduct x y = 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter]; rfl
  rw [hcount]
  simp_rw [hfiber_y]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin b → K))]
  simp only [↓reduceIte]
  have herase : ∑ y ∈ Finset.univ.erase (0 : Fin b → K), (if y = 0 then q ^ b else q ^ (b - 1)) =
      (q ^ b - 1) * q ^ (b - 1) := by
    have hcongr : ∀ y ∈ Finset.univ.erase (0 : Fin b → K),
        (if y = 0 then q ^ b else q ^ (b - 1)) = q ^ (b - 1) := fun y hy => by
      simp [Finset.ne_of_mem_erase hy]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [herase]
  have hqb : q ^ b = q ^ (b - 1) * q := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
  have hqb_pos : 1 ≤ q ^ b := Nat.one_le_pow b q hq_pos
  have hZ : ((q ^ b + (q ^ b - 1) * q ^ (b - 1) : ℕ) : ℤ) =
      ((q ^ (b - 1) * (q ^ b + q - 1) : ℕ) : ℤ) := by
    rw [hqb]
    have h2 : 1 ≤ q ^ (b - 1) * q := by omega
    have h3 : 1 ≤ q ^ (b - 1) * q + q := by omega
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_sub h3]
    push_cast; ring
  exact_mod_cast hZ

/-- **`[ADVANCE B2.1 — ONE-STEP AFFINE-TO-LINEAR MAXIMAL SINGULAR LIFTING OVER EVERY FIELD |K| ≥ 3]`:**
Over **EVERY** field `K` with `∃ lam : K, lam ≠ 0 ∧ lam ≠ 1` (i.e., `|K| ≥ 3`, arbitrary characteristic!)
and every `b ≥ 0`, every affine sheet `z₀ + W ⊆ Q_b⁻¹(0)` is contained in a **linear `b`-dimensional
totally singular subspace `W' ≤ K^b × K^b`** (`∀ w ∈ W', Q_b(w) = 0`)!
Constructed explicitly in ONE step (zero Witt's theorem needed): `W' := U ⊔ (hypPerp U ⊓ {(x, 0)})`
where `U := (K ∙ z₀) ⊔ W`! -/
theorem hyperbolic_affine_sheet_lifts_to_linear {K : Type*} [Field K] {b : ℕ}
    (hK : ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1)
    (z₀ : (Fin b → K) × (Fin b → K))
    (W : Submodule K ((Fin b → K) × (Fin b → K)))
    (hQ : ∀ w ∈ W, hyperbolicQ K b (z₀ + w) = 0) :
    ∃ W' : Submodule K ((Fin b → K) × (Fin b → K)),
      finrank K W' = b ∧
      (∀ z ∈ affineSheetSet z₀ W, z ∈ W') ∧
      (∀ w ∈ W', hyperbolicQ K b w = 0) := by
  obtain ⟨lam, hlam0, hlam1⟩ := hK
  have hQz₀ : hyperbolicQ K b z₀ = 0 := by simpa using hQ 0 W.zero_mem
  have hW_sing : ∀ w ∈ W, hyperbolicQ K b w = 0 ∧ hyperbolicPolar K b z₀ w = 0 := by
    intro w hw
    have h1 := hQ w hw
    have hlam := hQ (lam • w) (W.smul_mem lam hw)
    rw [hyperbolicQ_add, hQz₀, zero_add] at h1 hlam
    rw [map_smul, smul_eq_mul, hyperbolicQ_smul] at hlam
    have hdiff : (lam * (lam - 1)) * hyperbolicQ K b w = 0 := by
      linear_combination hlam - lam * h1
    have hfac : lam * (lam - 1) ≠ 0 := mul_ne_zero hlam0 (sub_ne_zero.mpr hlam1)
    have hQw : hyperbolicQ K b w = 0 := (mul_eq_zero.mp hdiff).resolve_left hfac
    have hpol : hyperbolicPolar K b z₀ w = 0 := by linear_combination h1 - hQw
    exact ⟨hQw, hpol⟩
  -- `U := (K ∙ z₀) ⊔ W` is a linear totally singular subspace containing `z₀ + W`!
  let U : Submodule K ((Fin b → K) × (Fin b → K)) := (K ∙ z₀) ⊔ W
  have hU_sing : ∀ u ∈ U, hyperbolicQ K b u = 0 := by
    intro u hu
    rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu₁ with ⟨c, rfl⟩
    rw [hyperbolicQ_add, hyperbolicQ_smul, hQz₀, mul_zero, zero_add,
      map_smul, LinearMap.smul_apply, smul_eq_mul, (hW_sing w hw).2, (hW_sing w hw).1]
    ring
  have hU_iso : U ≤ hypPerp U := by
    intro u₁ hu₁ u₂ hu₂
    have h1 := hU_sing u₁ hu₁
    have h2 := hU_sing u₂ hu₂
    have h3 := hU_sing (u₁ + u₂) (U.add_mem hu₁ hu₂)
    rw [hyperbolicQ_add] at h3
    linear_combination h3 - h1 - h2
  -- Standard totally singular coordinate subspace `W₀ := {(x, 0)}`.
  let W₀ : Submodule K ((Fin b → K) × (Fin b → K)) :=
    { carrier := { p | p.2 = 0 }
      zero_mem' := rfl
      add_mem' := fun {p q} hp hq => by change p.2 + q.2 = 0; rw [hp, hq, add_zero]
      smul_mem' := fun c {p} hp => by change c • p.2 = 0; rw [hp, smul_zero] }
  have hW₀_sing : ∀ v ∈ W₀, hyperbolicQ K b v = 0 := fun v hv => by
    change dotProduct v.1 v.2 = 0; rw [hv, dotProduct_zero]
  have hW₀_dim : finrank K W₀ = b := by
    let eW₀ : W₀ ≃ₗ[K] (Fin b → K) :=
      { toFun := fun v => v.1.1
        invFun := fun x => ⟨(x, 0), rfl⟩
        left_inv := fun ⟨⟨x, y⟩, hy⟩ => Subtype.ext (Prod.ext rfl hy.symm)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eW₀.finrank_eq, Module.finrank_fin_fun]
  have hW₀_perp : hypPerp W₀ = W₀ := by
    have hle : W₀ ≤ hypPerp W₀ := fun v₁ hv₁ v₂ hv₂ => by
      change dotProduct v₁.1 v₂.2 + dotProduct v₂.1 v₁.2 = 0
      rw [hv₁, hv₂, dotProduct_zero, dotProduct_zero, add_zero]
    have hsum := finrank_add_finrank_hypPerp W₀
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  -- One-step maximal extension `W' := U ⊔ (hypPerp U ⊓ W₀)`!
  let W' : Submodule K ((Fin b → K) × (Fin b → K)) := U ⊔ (hypPerp U ⊓ W₀)
  refine ⟨W', ?_, ?_, ?_⟩
  · have hinf_eq : U ⊓ (hypPerp U ⊓ W₀) = U ⊓ W₀ := by
      ext z; constructor
      · rintro ⟨hu, _, hw0⟩; exact ⟨hu, hw0⟩
      · rintro ⟨hu, hw0⟩; exact ⟨hu, hU_iso hu, hw0⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (hypPerp U ⊓ W₀)
    rw [hinf_eq] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (hypPerp U) W₀
    have h3 : hypPerp U ⊔ W₀ = hypPerp (U ⊓ W₀) := by
      rw [hypPerp_inf_eq_sup, hW₀_perp]
    rw [h3] at h2
    have h4 := finrank_add_finrank_hypPerp U
    have h5 := finrank_add_finrank_hypPerp (U ⊓ W₀)
    change finrank K ↥(U ⊔ (hypPerp U ⊓ W₀)) = b
    omega
  · intro z hz
    have hz_eq : z = z₀ + (z - z₀) := (add_sub_cancel z₀ z).symm
    rw [hz_eq]
    exact Submodule.mem_sup_left (U.add_mem
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self z₀))
      (Submodule.mem_sup_right hz))
  · intro z hz
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, ⟨hv_perp, hv0⟩, rfl⟩
    rw [hyperbolicQ_add, hU_sing u hu, hW₀_sing v hv0, hyperbolicPolar_symm, hv_perp u hu]
    ring

/-! ### 2.2 Exact `q² + q` Cover Classification for `Q_3⁻¹(0)` Over Every Finite Field `𝔽_q` -/

/-- **`[ADVANCE B2.2 — UNIVERSAL q² + q LINEAR COVER OF Q_3⁻¹(0) OVER EVERY FINITE FIELD 𝔽_q]`:**
Over **EVERY** finite field `K` (`q = |K|`), there exist **`q² + q`** linear `3`-dimensional
totally singular subspaces covering all of `Q_3⁻¹(0) ⊆ K³ × K³`, containing a disjoint pair
(`W(inl (0,0)) ⊓ W(inr 0) = ⊥`, ready for the spread-extension recursion)! -/
theorem hyperbolic_b3_fiber0_cover_ub_general (K : Type*) [Field K] [Fintype K] :
    ∃ (WOf : Fin (Fintype.card K ^ 2 + Fintype.card K) → Submodule K ((Fin 3 → K) × (Fin 3 → K)))
      (αA αB : Fin (Fintype.card K ^ 2 + Fintype.card K)),
      αA ≠ αB ∧ WOf αA ⊓ WOf αB = ⊥ ∧
      (∀ α, finrank K (WOf α) = 3) ∧
      (∀ α, ∀ w ∈ WOf α, hyperbolicQ K 3 w = 0) ∧
      (∀ z : (Fin 3 → K) × (Fin 3 → K), hyperbolicQ K 3 z = 0 → ∃ α, z ∈ WOf α) := by
  classical
  let ι := (K × K) ⊕ K
  have hcard : Fintype.card ι = Fintype.card K ^ 2 + Fintype.card K := by
    rw [Fintype.card_sum, Fintype.card_prod, sq]
  let eι : ι ≃ Fin (Fintype.card K ^ 2 + Fintype.card K) := Fintype.equivFinOfCardEq hcard
  let Wraw : ι → Submodule K ((Fin 3 → K) × (Fin 3 → K))
    | Sum.inl c =>
        { carrier := { p | p.1 0 = -(p.1 1 * c.1 + p.1 2 * c.2) ∧
                           p.2 1 = p.2 0 * c.1 ∧ p.2 2 = p.2 0 * c.2 }
          zero_mem' := by simp
          add_mem' := fun {p q} hp hq => by
            refine ⟨?_, ?_, ?_⟩
            · change p.1 0 + q.1 0 = -((p.1 1 + q.1 1) * c.1 + (p.1 2 + q.1 2) * c.2)
              rw [hp.1, hq.1]; ring
            · change p.2 1 + q.2 1 = (p.2 0 + q.2 0) * c.1; rw [hp.2.1, hq.2.1]; ring
            · change p.2 2 + q.2 2 = (p.2 0 + q.2 0) * c.2; rw [hp.2.2, hq.2.2]; ring
          smul_mem' := fun s {p} hp => by
            refine ⟨?_, ?_, ?_⟩
            · change s * p.1 0 = -((s * p.1 1) * c.1 + (s * p.1 2) * c.2)
              rw [hp.1]; ring
            · change s * p.2 1 = (s * p.2 0) * c.1; rw [hp.2.1]; ring
            · change s * p.2 2 = (s * p.2 0) * c.2; rw [hp.2.2]; ring }
    | Sum.inr t =>
        { carrier := { p | p.2 0 = 0 ∧ p.1 1 = t * p.2 2 ∧ p.1 2 = -(t * p.2 1) }
          zero_mem' := by simp
          add_mem' := fun {p q} hp hq => by
            refine ⟨?_, ?_, ?_⟩
            · change p.2 0 + q.2 0 = 0; rw [hp.1, hq.1, add_zero]
            · change p.1 1 + q.1 1 = t * (p.2 2 + q.2 2); rw [hp.2.1, hq.2.1]; ring
            · change p.1 2 + q.1 2 = -(t * (p.2 1 + q.2 1)); rw [hp.2.2, hq.2.2]; ring
          smul_mem' := fun s {p} hp => by
            refine ⟨?_, ?_, ?_⟩
            · change s * p.2 0 = 0; rw [hp.1, mul_zero]
            · change s * p.1 1 = t * (s * p.2 2); rw [hp.2.1]; ring
            · change s * p.1 2 = -(t * (s * p.2 1)); rw [hp.2.2]; ring }
  let WOf := fun i => Wraw (eι.symm i)
  refine ⟨WOf, eι (Sum.inl (0, 0)), eι (Sum.inr 0),
    fun h => Sum.inl_ne_inr (eι.injective h), ?_, ?_, ?_, ?_⟩
  · simp only [WOf, Equiv.symm_apply_apply]
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, y⟩ ⟨⟨hx0, hy1, hy2⟩, ⟨hy0, hx1, hx2⟩⟩
    simp only [mul_zero, add_zero, neg_zero, zero_mul] at hx0 hy1 hy2 hx1 hx2
    apply Prod.ext <;> funext i <;> fin_cases i <;> assumption
  · intro i
    suffices ∀ α : ι, finrank K (Wraw α) = 3 from this (eι.symm i)
    intro α
    cases α with
    | inl c =>
      let eqv : Wraw (Sum.inl c) ≃ₗ[K] (Fin 3 → K) :=
        { toFun := fun p => ![p.1.1 1, p.1.1 2, p.1.2 0]
          invFun := fun v => ⟨(![-(v 0 * c.1 + v 1 * c.2), v 0, v 1], ![v 2, v 2 * c.1, v 2 * c.2]),
            ⟨by simp, by simp, by simp⟩⟩
          left_inv := fun ⟨⟨x, y⟩, hx0, hy1, hy2⟩ => by
            apply Subtype.ext; apply Prod.ext <;> funext i <;> fin_cases i
            · simpa using hx0.symm
            · rfl
            · rfl
            · rfl
            · simpa using hy1.symm
            · simpa using hy2.symm
          right_inv := fun v => by funext i; fin_cases i <;> rfl
          map_add' := fun p q => by funext i; fin_cases i <;> rfl
          map_smul' := fun s p => by funext i; fin_cases i <;> rfl }
      rw [eqv.finrank_eq, Module.finrank_fin_fun]
    | inr t =>
      let eqv : Wraw (Sum.inr t) ≃ₗ[K] (Fin 3 → K) :=
        { toFun := fun p => ![p.1.1 0, p.1.2 1, p.1.2 2]
          invFun := fun v => ⟨(![v 0, t * v 2, -(t * v 1)], ![0, v 1, v 2]),
            ⟨by simp, by simp, by simp⟩⟩
          left_inv := fun ⟨⟨x, y⟩, hy0, hx1, hx2⟩ => by
            apply Subtype.ext; apply Prod.ext <;> funext i <;> fin_cases i
            · rfl
            · simpa using hx1.symm
            · simpa using hx2.symm
            · simpa using hy0.symm
            · rfl
            · rfl
          right_inv := fun v => by funext i; fin_cases i <;> rfl
          map_add' := fun p q => by funext i; fin_cases i <;> rfl
          map_smul' := fun s p => by funext i; fin_cases i <;> rfl }
      rw [eqv.finrank_eq, Module.finrank_fin_fun]
  · intro i ⟨x, y⟩ hw
    dsimp only [WOf] at hw
    change ∑ j : Fin 3, x j * y j = 0
    rw [Fin.sum_univ_three]
    generalize eι.symm i = α at hw
    cases α with
    | inl c =>
      rcases hw with ⟨hx0, hy1, hy2⟩
      dsimp only at hx0 hy1 hy2
      rw [hx0, hy1, hy2]; ring
    | inr t =>
      rcases hw with ⟨hy0, hx1, hx2⟩
      dsimp only at hy0 hx1 hx2
      rw [hy0, hx1, hx2]; ring
  · rintro ⟨x, y⟩ hQ
    suffices ∃ α : ι, (x, y) ∈ Wraw α by
      obtain ⟨α, hα⟩ := this
      exact ⟨eι α, by simpa [WOf] using hα⟩
    change ∑ i : Fin 3, x i * y i = 0 at hQ
    rw [Fin.sum_univ_three] at hQ
    by_cases hy0 : y 0 ≠ 0
    · refine ⟨Sum.inl (y 1 * (y 0)⁻¹, y 2 * (y 0)⁻¹), ?_, ?_, ?_⟩
      · change x 0 = -(x 1 * (y 1 * (y 0)⁻¹) + x 2 * (y 2 * (y 0)⁻¹))
        have h1 : y 0 * (x 0 + (x 1 * (y 1 * (y 0)⁻¹) + x 2 * (y 2 * (y 0)⁻¹))) = 0 := by
          have : y 0 * (x 0 + (x 1 * (y 1 * (y 0)⁻¹) + x 2 * (y 2 * (y 0)⁻¹))) =
              x 0 * y 0 + x 1 * y 1 * (y 0 * (y 0)⁻¹) + x 2 * y 2 * (y 0 * (y 0)⁻¹) := by ring
          rw [this, mul_inv_cancel₀ hy0, mul_one, mul_one]; exact hQ
        have h2 := (mul_eq_zero.mp h1).resolve_left hy0
        linear_combination h2
      · change y 1 = y 0 * (y 1 * (y 0)⁻¹)
        rw [← mul_assoc, mul_comm (y 0) (y 1), mul_assoc, mul_inv_cancel₀ hy0, mul_one]
      · change y 2 = y 0 * (y 2 * (y 0)⁻¹)
        rw [← mul_assoc, mul_comm (y 0) (y 2), mul_assoc, mul_inv_cancel₀ hy0, mul_one]
    · push Not at hy0
      rw [hy0, mul_zero, zero_add] at hQ
      by_cases hy2 : y 2 ≠ 0
      · refine ⟨Sum.inr (x 1 * (y 2)⁻¹), hy0, ?_, ?_⟩
        · change x 1 = x 1 * (y 2)⁻¹ * y 2
          rw [mul_assoc, inv_mul_cancel₀ hy2, mul_one]
        · change x 2 = -(x 1 * (y 2)⁻¹ * y 1)
          have h1 : y 2 * (x 2 + x 1 * (y 2)⁻¹ * y 1) = 0 := by
            have : y 2 * (x 2 + x 1 * (y 2)⁻¹ * y 1) =
                x 1 * y 1 * (y 2 * (y 2)⁻¹) + x 2 * y 2 := by ring
            rw [this, mul_inv_cancel₀ hy2, mul_one]; exact hQ
          have h2 := (mul_eq_zero.mp h1).resolve_left hy2
          linear_combination h2
      · push Not at hy2
        rw [hy2, mul_zero, add_zero] at hQ
        by_cases hy1 : y 1 ≠ 0
        · have hx1 : x 1 = 0 := (mul_eq_zero.mp hQ).resolve_right hy1
          refine ⟨Sum.inr (-(x 2 * (y 1)⁻¹)), hy0, ?_, ?_⟩
          · change x 1 = -(x 2 * (y 1)⁻¹) * y 2
            rw [hy2, mul_zero]; exact hx1
          · change x 2 = -(-(x 2 * (y 1)⁻¹) * y 1)
            rw [neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hy1, mul_one]
        · push Not at hy1
          by_cases hx1 : x 1 ≠ 0
          · refine ⟨Sum.inl (-(x 0 * (x 1)⁻¹), 0), ?_, ?_, ?_⟩
            · change x 0 = -(x 1 * -(x 0 * (x 1)⁻¹) + x 2 * 0)
              rw [mul_zero, add_zero, mul_neg, neg_neg, ← mul_assoc, mul_comm (x 1) (x 0),
                mul_assoc, mul_inv_cancel₀ hx1, mul_one]
            · change y 1 = y 0 * -(x 0 * (x 1)⁻¹)
              rw [hy0, zero_mul]; exact hy1
            · change y 2 = y 0 * 0
              rw [hy0, zero_mul]; exact hy2
          · push Not at hx1
            by_cases hx2 : x 2 ≠ 0
            · refine ⟨Sum.inl (0, -(x 0 * (x 2)⁻¹)), ?_, ?_, ?_⟩
              · change x 0 = -(x 1 * 0 + x 2 * -(x 0 * (x 2)⁻¹))
                rw [mul_zero, zero_add, mul_neg, neg_neg, ← mul_assoc, mul_comm (x 2) (x 0),
                  mul_assoc, mul_inv_cancel₀ hx2, mul_one]
              · change y 1 = y 0 * 0
                rw [hy0, zero_mul]; exact hy1
              · change y 2 = y 0 * -(x 0 * (x 2)⁻¹)
                rw [hy0, zero_mul]; exact hy2
            · push Not at hx2
              refine ⟨Sum.inr 0, hy0, ?_, ?_⟩
              · change x 1 = 0 * y 2; rw [zero_mul]; exact hx1
              · change x 2 = -(0 * y 1); rw [zero_mul, neg_zero]; exact hx2

/-- Explicit Plücker/Klein map `Λ²(K⁴) → K³ × K³` sending lines of `PG(3, K)` onto `Q_3⁻¹(0)`. -/
def plucker {K : Type*} [CommRing K] (u v : Fin 4 → K) : (Fin 3 → K) × (Fin 3 → K) :=
  (![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0, u 0 * v 3 - u 3 * v 0],
   ![u 2 * v 3 - u 3 * v 2, u 3 * v 1 - u 1 * v 3, u 1 * v 2 - u 2 * v 1])

lemma hyperbolicQ_plucker {K : Type*} [Field K] (u v : Fin 4 → K) :
    hyperbolicQ K 3 (plucker u v) = 0 := by
  change ∑ i : Fin 3, (plucker u v).1 i * (plucker u v).2 i = 0
  rw [Fin.sum_univ_three]
  simp only [plucker, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma hyperbolicPolar_plucker {K : Type*} [Field K] (u₁ v₁ u₂ v₂ : Fin 4 → K) :
    hyperbolicPolar K 3 (plucker u₁ v₁) (plucker u₂ v₂) =
      Matrix.det (Matrix.of ![u₁, v₁, u₂, v₂]) := by
  change (∑ i : Fin 3, (plucker u₁ v₁).1 i * (plucker u₂ v₂).2 i) +
         (∑ i : Fin 3, (plucker u₂ v₂).1 i * (plucker u₁ v₁).2 i) = _
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [plucker, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    show (3 : Fin 4).val = 3 from rfl,
    show Fin.succAbove (0 : Fin 4) 0 = 1 from by decide,
    show Fin.succAbove (0 : Fin 4) 1 = 2 from by decide,
    show Fin.succAbove (0 : Fin 4) 2 = 3 from by decide,
    show Fin.succAbove (1 : Fin 4) 0 = 0 from by decide,
    show Fin.succAbove (1 : Fin 4) 1 = 2 from by decide,
    show Fin.succAbove (1 : Fin 4) 2 = 3 from by decide,
    show Fin.succAbove (2 : Fin 4) 0 = 0 from by decide,
    show Fin.succAbove (2 : Fin 4) 1 = 1 from by decide,
    show Fin.succAbove (2 : Fin 4) 2 = 3 from by decide,
    show Fin.succAbove (3 : Fin 4) 0 = 0 from by decide,
    show Fin.succAbove (3 : Fin 4) 1 = 1 from by decide,
    show Fin.succAbove (3 : Fin 4) 2 = 2 from by decide]
  ring

lemma plucker_add_left {K : Type*} [Field K] (u₁ u₂ v : Fin 4 → K) :
    plucker (u₁ + u₂) v = plucker u₁ v + plucker u₂ v := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [plucker] <;> ring

lemma plucker_add_right {K : Type*} [Field K] (u v₁ v₂ : Fin 4 → K) :
    plucker u (v₁ + v₂) = plucker u v₁ + plucker u v₂ := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [plucker] <;> ring

lemma plucker_smul_left {K : Type*} [Field K] (c : K) (u v : Fin 4 → K) :
    plucker (c • u) v = c • plucker u v := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [plucker] <;> ring

lemma plucker_smul_right {K : Type*} [Field K] (c : K) (u v : Fin 4 → K) :
    plucker u (c • v) = c • plucker u v := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [plucker] <;> ring

lemma plucker_self {K : Type*} [Field K] (u : Fin 4 → K) :
    plucker u u = 0 := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [plucker] <;> ring

lemma plucker_swap {K : Type*} [Field K] (u v : Fin 4 → K) :
    plucker v u = -plucker u v := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [plucker] <;> ring

lemma plucker_linear_comb {K : Type*} [Field K] (u v : Fin 4 → K) (a b c d : K) :
    plucker (a • u + b • v) (c • u + d • v) = (a * d - b * c) • plucker u v := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [plucker] <;> ring

/-- `plucker u v ≠ 0` iff `u, v` span a 2-dimensional subspace of `K⁴`. -/
lemma plucker_ne_zero_iff_finrank_span_eq_two {K : Type*} [Field K] (u v : Fin 4 → K) :
    plucker u v ≠ 0 ↔ finrank K (Submodule.span K ({u, v} : Set (Fin 4 → K))) = 2 := by
  classical
  have hlin_iff : plucker u v ≠ 0 ↔ LinearIndependent K ![u, v] := by
    constructor
    · intro hne
      rw [Fintype.linearIndependent_iff]; intro g hg
      rw [Fin.sum_univ_two] at hg
      have hg0 : g 0 • u + g 1 • v = 0 := by simpa using hg
      have h0 : g 0 = 0 := by
        by_contra h
        have hu : u = (-(g 0)⁻¹ * g 1) • v := by
          funext i
          have hi := congrFun hg0 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          have hmul : g 0 * (u i - (-(g 0)⁻¹ * g 1) * v i) = 0 := by
            have : g 0 * (u i - (-(g 0)⁻¹ * g 1) * v i) =
                g 0 * u i + (g 0 * (g 0)⁻¹) * g 1 * v i := by ring
            rw [this, mul_inv_cancel₀ h, one_mul]; exact hi
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h)
        apply hne
        rw [hu, plucker_smul_left, plucker_self, smul_zero]
      have h1 : g 1 = 0 := by
        rw [h0, zero_smul, zero_add] at hg0
        by_contra h
        have hv : v = 0 := by
          funext i
          have hi := congrFun hg0 i
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          exact (mul_eq_zero.mp hi).resolve_left h
        apply hne
        rw [hv]; apply Prod.ext <;> funext i <;> fin_cases i <;> simp [plucker]
      intro i; fin_cases i <;> [exact h0; exact h1]
    · intro hind h0
      have hcoords : ∀ i j : Fin 4, u i * v j - u j * v i = 0 := by
        have h10 := congrFun (congrArg Prod.fst h0) 0
        have h11 := congrFun (congrArg Prod.fst h0) 1
        have h12 := congrFun (congrArg Prod.fst h0) 2
        have h20 := congrFun (congrArg Prod.snd h0) 0
        have h21 := congrFun (congrArg Prod.snd h0) 1
        have h22 := congrFun (congrArg Prod.snd h0) 2
        simp only [plucker, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h10 h11 h12 h20 h21 h22
        intro i j; fin_cases i <;> fin_cases j <;> dsimp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
          first | ring | exact h10 | exact h11 | exact h12 | exact h20 | exact h21 | exact h22
                | linear_combination -h10 | linear_combination -h11 | linear_combination -h12
                | linear_combination -h20 | linear_combination -h21 | linear_combination -h22
      have hu_ne : u ≠ 0 := by
        intro hu0
        have := Fintype.linearIndependent_iff.mp hind ![1, 0] (by simp [Fin.sum_univ_two, hu0]) 0
        simp at this
      have hex : ∃ i : Fin 4, u i ≠ 0 := by
        by_contra hall; push Not at hall; exact hu_ne (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hdep : (v i) • u + (-u i) • v = 0 := by
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination -hcoords i j
      have hcontra := Fintype.linearIndependent_iff.mp hind ![v i, -u i]
        (by simpa [Fin.sum_univ_two] using hdep) 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero] at hcontra
      exact hi hcontra
  rw [hlin_iff]
  have hrange : Set.range ![u, v] = ({u, v} : Set (Fin 4 → K)) := by
    ext w; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hrange]
  constructor
  · intro hind
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  · intro hdim
    by_contra hnot
    -- If `![u, v]` is linearly dependent, then `u ∈ K·v` or `v ∈ K·u`, so `finrank span ≤ 1`, contradicting `hdim`!
    rw [Fintype.linearIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨g, hg_sum, i₀, hi₀⟩ := hnot
    rw [Fin.sum_univ_two] at hg_sum
    have hg' : g 0 • u + g 1 • v = 0 := by simpa using hg_sum
    have hle1 : finrank K (Submodule.span K (Set.range ![u, v])) ≤ 1 := by
      have hsub_single : ∃ w : Fin 4 → K, Submodule.span K (Set.range ![u, v]) ≤ K ∙ w := by
        by_cases hg0 : g 0 ≠ 0
        · refine ⟨v, Submodule.span_le.mpr ?_⟩
          rintro _ ⟨i, rfl⟩; fin_cases i
          · have hu : u = (-(g 0)⁻¹ * g 1) • v := by
              funext t
              have ht := congrFun hg' t
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
              have hmul : g 0 * (u t - (-(g 0)⁻¹ * g 1) * v t) = 0 := by
                have : g 0 * (u t - (-(g 0)⁻¹ * g 1) * v t) =
                    g 0 * u t + (g 0 * (g 0)⁻¹) * g 1 * v t := by ring
                rw [this, mul_inv_cancel₀ hg0, one_mul]; exact ht
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hg0)
            change u ∈ K ∙ v; rw [hu]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
          · exact Submodule.mem_span_singleton_self v
        · push Not at hg0
          have hg1 : g 1 ≠ 0 := by fin_cases i₀ <;> [exact absurd hg0 hi₀; exact hi₀]
          rw [hg0, zero_smul, zero_add] at hg'
          have hv0 : v = 0 := (smul_eq_zero.mp hg').resolve_left hg1
          refine ⟨u, Submodule.span_le.mpr ?_⟩
          rintro _ ⟨i, rfl⟩; fin_cases i
          · exact Submodule.mem_span_singleton_self u
          · change v ∈ K ∙ u; rw [hv0]; exact Submodule.zero_mem _
      obtain ⟨w, hw⟩ := hsub_single
      have h1 : finrank K (K ∙ w) ≤ 1 := by
        by_cases hw0 : w = 0
        · have hbot : (K ∙ (0 : Fin 4 → K)) = ⊥ := by simp
          rw [hw0, hbot, finrank_bot]; omega
        · rw [finrank_span_singleton hw0]
      exact le_trans (Submodule.finrank_mono hw) h1
    omega

/-- Every nonzero point of `Q_3⁻¹(0)` is in the image of `plucker`. -/
lemma plucker_surjective_nonzero {K : Type*} [Field K]
    (z : (Fin 3 → K) × (Fin 3 → K)) (hQ : hyperbolicQ K 3 z = 0) (hz : z ≠ 0) :
    ∃ u v : Fin 4 → K, plucker u v = z := by
  rcases z with ⟨x, y⟩
  change ∑ i : Fin 3, x i * y i = 0 at hQ
  rw [Fin.sum_univ_three] at hQ
  by_cases hx0 : x 0 ≠ 0
  · refine ⟨![1, 0, -(y 2 * (x 0)⁻¹), y 1 * (x 0)⁻¹], ![0, x 0, x 1, x 2], ?_⟩
    apply Prod.ext <;> funext i <;> fin_cases i <;>
      dsimp only [plucker, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    · ring
    · ring
    · ring
    · have h1 : x 0 * (-(y 2 * (x 0)⁻¹) * x 2 - y 1 * (x 0)⁻¹ * x 1 - y 0) = 0 := by
        have : x 0 * (-(y 2 * (x 0)⁻¹) * x 2 - y 1 * (x 0)⁻¹ * x 1 - y 0) =
            -(x 0 * y 0 + (x 0 * (x 0)⁻¹) * (x 1 * y 1 + x 2 * y 2)) := by ring
        rw [this, mul_inv_cancel₀ hx0, one_mul]; linear_combination -hQ
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hx0)
    · rw [zero_mul, sub_zero, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    · rw [zero_mul, zero_sub, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
  · by_cases hx1 : x 1 ≠ 0
    · refine ⟨![1, y 2 * (x 1)⁻¹, 0, -(y 0 * (x 1)⁻¹)], ![0, x 0, x 1, x 2], ?_⟩
      apply Prod.ext <;> funext i <;> fin_cases i <;>
        dsimp only [plucker, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      · ring
      · ring
      · ring
      · rw [zero_mul, zero_sub, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hx1, mul_one]
      · have h1 : x 1 * (-(y 0 * (x 1)⁻¹) * x 0 - y 2 * (x 1)⁻¹ * x 2 - y 1) = 0 := by
          have : x 1 * (-(y 0 * (x 1)⁻¹) * x 0 - y 2 * (x 1)⁻¹ * x 2 - y 1) =
              -(x 1 * y 1 + (x 1 * (x 1)⁻¹) * (x 0 * y 0 + x 2 * y 2)) := by ring
          rw [this, mul_inv_cancel₀ hx1, one_mul]
          linear_combination -hQ
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hx1)
      · rw [zero_mul, sub_zero, mul_assoc, inv_mul_cancel₀ hx1, mul_one]
    · by_cases hx2 : x 2 ≠ 0
      · refine ⟨![1, -(y 1 * (x 2)⁻¹), y 0 * (x 2)⁻¹, 0], ![0, x 0, x 1, x 2], ?_⟩
        apply Prod.ext <;> funext i <;> fin_cases i <;>
          dsimp only [plucker, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
        · ring
        · ring
        · ring
        · rw [zero_mul, sub_zero, mul_assoc, inv_mul_cancel₀ hx2, mul_one]
        · rw [zero_mul, zero_sub, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hx2, mul_one]
        · have h1 : x 2 * (-(y 1 * (x 2)⁻¹) * x 1 - y 0 * (x 2)⁻¹ * x 0 - y 2) = 0 := by
            have : x 2 * (-(y 1 * (x 2)⁻¹) * x 1 - y 0 * (x 2)⁻¹ * x 0 - y 2) =
                -(x 2 * y 2 + (x 2 * (x 2)⁻¹) * (x 0 * y 0 + x 1 * y 1)) := by ring
            rw [this, mul_inv_cancel₀ hx2, one_mul]
            linear_combination -hQ
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hx2)
      · push Not at hx0 hx1 hx2
        by_cases hy0 : y 0 ≠ 0
        · refine ⟨![0, -(y 1 * (y 0)⁻¹), 1, 0], ![0, -y 2, 0, y 0], ?_⟩
          apply Prod.ext <;> funext i <;> fin_cases i <;>
            dsimp only [plucker, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
          · simp [hx0]
          · simp [hx1]
          · simp [hx2]
          · ring
          · rw [zero_mul, zero_sub, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
          · ring
        · by_cases hy1 : y 1 ≠ 0
          · refine ⟨![0, 0, -(y 2 * (y 1)⁻¹), 1], ![0, y 1, -y 0, 0], ?_⟩
            apply Prod.ext <;> funext i <;> fin_cases i <;>
              dsimp only [plucker, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
            · simp [hx0]
            · simp [hx1]
            · simp [hx2]
            · ring
            · ring
            · rw [zero_mul, zero_sub, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hy1, mul_one]
          · by_cases hy2 : y 2 ≠ 0
            · refine ⟨![0, 1, 0, -(y 0 * (y 2)⁻¹)], ![0, 0, y 2, -y 1], ?_⟩
              apply Prod.ext <;> funext i <;> fin_cases i <;>
                dsimp only [plucker, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
              · simp [hx0]
              · simp [hx1]
              · simp [hx2]
              · rw [zero_mul, zero_sub, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hy2, mul_one]
              · ring
              · ring
            · push Not at hy0 hy1 hy2
              exfalso; apply hz
              apply Prod.ext <;> funext i <;> fin_cases i <;> assumption

/-- Two lines `L₁ = span{u₁, v₁}` and `L₂ = span{u₂, v₂}` in `K⁴` meet nontrivially iff
`hyperbolicPolar (plucker u₁ v₁) (plucker u₂ v₂) = 0`. -/
lemma lines_inf_ne_bot_of_polar_zero {K : Type*} [Field K]
    (u₁ v₁ u₂ v₂ : Fin 4 → K)
    (h1 : plucker u₁ v₁ ≠ 0) (h2 : plucker u₂ v₂ ≠ 0)
    (hpol : hyperbolicPolar K 3 (plucker u₁ v₁) (plucker u₂ v₂) = 0) :
    Submodule.span K ({u₁, v₁} : Set (Fin 4 → K)) ⊓
      Submodule.span K ({u₂, v₂} : Set (Fin 4 → K)) ≠ ⊥ := by
  let L₁ := Submodule.span K ({u₁, v₁} : Set (Fin 4 → K))
  let L₂ := Submodule.span K ({u₂, v₂} : Set (Fin 4 → K))
  have hd1 : finrank K L₁ = 2 := (plucker_ne_zero_iff_finrank_span_eq_two u₁ v₁).mp h1
  have hd2 : finrank K L₂ = 2 := (plucker_ne_zero_iff_finrank_span_eq_two u₂ v₂).mp h2
  rw [hyperbolicPolar_plucker] at hpol
  -- `det = 0` means `![u₁, v₁, u₂, v₂]` is linearly dependent!
  have hnot_ind : ¬ LinearIndependent K ![u₁, v₁, u₂, v₂] := by
    intro hind
    let M : Matrix (Fin 4) (Fin 4) K := Matrix.of ![u₁, v₁, u₂, v₂]
    have hker : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro g hg
      have hcomb : ∑ i : Fin 4, g i • ![u₁, v₁, u₂, v₂] i = 0 := by
        funext j
        have hj := congrFun hg j
        simpa [M, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
      exact funext (Fintype.linearIndependent_iff.mp hind g hcomb)
    have hsurj : Function.Surjective Mᵀ.mulVecLin :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
        (LinearMap.ker_eq_bot.mp hker)
    obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective Mᵀ.mulVecLin
      (LinearMap.range_eq_top.mpr hsurj)
    let R : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j => sec (Pi.single j 1) i
    have hMR : Mᵀ * R = 1 := by
      ext i j
      have h := congrFun (LinearMap.congr_fun hsec (Pi.single j 1)) i
      change ∑ k : Fin 4, Mᵀ i k * R k j = (1 : Matrix (Fin 4) (Fin 4) K) i j
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, R, Matrix.of_apply, Matrix.one_apply,
        Pi.single_apply, eq_comm] using h
    have hdet : Mᵀ.det * R.det = 1 := by rw [← Matrix.det_mul, hMR, Matrix.det_one]
    rw [Matrix.det_transpose] at hdet
    rw [hpol, zero_mul] at hdet
    exact zero_ne_one hdet
  -- Hence `dim (L₁ ⊔ L₂) < 4`, so `dim (L₁ ⊓ L₂) ≥ 1`!
  have hsup_lt : finrank K ↥(L₁ ⊔ L₂) < 4 := by
    have hsp : L₁ ⊔ L₂ = Submodule.span K (Set.range ![u₁, v₁, u₂, v₂]) := by
      apply le_antisymm
      · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro w (rfl | rfl)
          · exact Submodule.subset_span ⟨0, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩
        · rintro w (rfl | rfl)
          · exact Submodule.subset_span ⟨2, rfl⟩
          · exact Submodule.subset_span ⟨3, rfl⟩
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
        · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
        · exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
        · exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
    rw [hsp]
    have hle : finrank K (Submodule.span K (Set.range ![u₁, v₁, u₂, v₂])) ≤ 4 := by
      simpa using Submodule.finrank_le (Submodule.span K (Set.range ![u₁, v₁, u₂, v₂]))
    by_contra hge
    have heq4 : finrank K (Submodule.span K (Set.range ![u₁, v₁, u₂, v₂])) = 4 := by omega
    have htop : Submodule.span K (Set.range ![u₁, v₁, u₂, v₂]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simp [heq4])
    exact hnot_ind (linearIndependent_of_top_le_span_of_card_eq_finrank
      (by rw [htop]) (by simp))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  intro hbot
  rw [hbot, finrank_bot, add_zero, hd1, hd2] at hdim
  omega

/-- If `span{u₁, v₁} = span{u₂, v₂}` then `plucker u₁ v₁` and `plucker u₂ v₂` are scalar multiples. -/
lemma plucker_eq_smul_of_span_eq {K : Type*} [Field K] (u₁ v₁ u₂ v₂ : Fin 4 → K)
    (heq : Submodule.span K ({u₁, v₁} : Set (Fin 4 → K)) =
           Submodule.span K ({u₂, v₂} : Set (Fin 4 → K))) :
    ∃ c : K, plucker u₁ v₁ = c • plucker u₂ v₂ := by
  have hu₁ : u₁ ∈ Submodule.span K ({u₂, v₂} : Set (Fin 4 → K)) := by
    rw [← heq]; exact Submodule.subset_span (by simp)
  have hv₁ : v₁ ∈ Submodule.span K ({u₂, v₂} : Set (Fin 4 → K)) := by
    rw [← heq]; exact Submodule.subset_span (by simp)
  rw [Submodule.mem_span_pair] at hu₁ hv₁
  obtain ⟨a, b, hab⟩ := hu₁
  obtain ⟨c, d, hcd⟩ := hv₁
  refine ⟨a * d - b * c, ?_⟩
  rw [← hab, ← hcd, plucker_linear_comb]

/-- **`[ADVANCE B2.3 — KLEIN/PLÜCKER MAXIMAL TOTALLY SINGULAR DICHOTOMY FOR Q_3⁻¹(0)]`:**
Over **EVERY** field `K`, every `3`-dimensional linear totally singular subspace `W ≤ Q_3⁻¹(0)`
is EITHER contained in a **point-star** (`∃ p` of dim `1`, every line in `W` contains `p`)
OR contained in a **plane-star** (`∃ H` of dim `3`, every line in `W` lies in `H`)! -/
theorem klein_max_isotropic_dichotomy {K : Type*} [Field K]
    (W : Submodule K ((Fin 3 → K) × (Fin 3 → K)))
    (hdim : finrank K W = 3)
    (hQ : ∀ w ∈ W, hyperbolicQ K 3 w = 0) :
    (∃ p : Submodule K (Fin 4 → K), finrank K p = 1 ∧
      ∀ u v : Fin 4 → K, plucker u v ∈ W → plucker u v ≠ 0 →
        p ≤ Submodule.span K ({u, v} : Set (Fin 4 → K))) ∨
    (∃ H : Submodule K (Fin 4 → K), finrank K H = 3 ∧
      ∀ u v : Fin 4 → K, plucker u v ∈ W → plucker u v ≠ 0 →
        Submodule.span K ({u, v} : Set (Fin 4 → K)) ≤ H) := by
  classical
  have hiso : W ≤ hypPerp W := (hyperbolic_const_sheet_totally_isotropic 0 W 0
    (fun w hw => by simpa using hQ w hw)).1
  let bW : Module.Basis (Fin 3) K W := (Module.finBasis K W).reindex (finCongr hdim)
  have hne_z : ∀ i : Fin 3, (bW i).1 ≠ 0 := fun i h0 =>
    bW.ne_zero i (Subtype.ext h0)
  have hlift : ∀ i : Fin 3, ∃ uv : (Fin 4 → K) × (Fin 4 → K), plucker uv.1 uv.2 = (bW i).1 :=
    fun i => by
      obtain ⟨u, v, huv⟩ := plucker_surjective_nonzero (bW i).1 (hQ _ (bW i).2) (hne_z i)
      exact ⟨(u, v), huv⟩
  choose uv huv using hlift
  let L : Fin 3 → Submodule K (Fin 4 → K) := fun i =>
    Submodule.span K ({(uv i).1, (uv i).2} : Set (Fin 4 → K))
  have hL_dim : ∀ i : Fin 3, finrank K (L i) = 2 := fun i =>
    (plucker_ne_zero_iff_finrank_span_eq_two _ _).mp (huv i ▸ hne_z i)
  have hL_ne : ∀ i j : Fin 3, i ≠ j → L i ≠ L j := by
    intro i j hij hEq
    obtain ⟨c, hc⟩ := plucker_eq_smul_of_span_eq _ _ _ _ hEq
    rw [huv i, huv j] at hc
    have hdep : bW i + -(c • bW j) = 0 := by
      apply Subtype.ext; simp [hc]
    have hind := Fintype.linearIndependent_iff.mp bW.linearIndependent
      (fun k => if k = i then 1 else if k = j then -c else 0)
      (by
        rw [Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp_all [neg_smul] <;>
          (rw [add_comm]; exact hdep))
    have h1 := hind i
    simp at h1
  have hL_meet : ∀ (i : Fin 3) (u v : Fin 4 → K),
      plucker u v ∈ W → plucker u v ≠ 0 →
      Submodule.span K ({u, v} : Set (Fin 4 → K)) ⊓ L i ≠ ⊥ := by
    intro i u v hmem hne
    refine lines_inf_ne_bot_of_polar_zero u v (uv i).1 (uv i).2 hne (huv i ▸ hne_z i) ?_
    rw [huv i]
    exact hiso hmem _ (bW i).2
  have h12_meet : L 0 ⊓ L 1 ≠ ⊥ := by
    have := hL_meet 1 (uv 0).1 (uv 0).2 (huv 0 ▸ (bW 0).2) (huv 0 ▸ hne_z 0)
    exact this
  let P₀ := L 0 ⊓ L 1
  let H₀ := L 0 ⊔ L 1
  have hP₀_dim : finrank K P₀ = 1 := by
    have hpos : 0 < finrank K P₀ := by
      by_contra h0; push Not at h0
      exact h12_meet (Submodule.finrank_eq_zero.mp (by dsimp only [P₀] at h0; omega))
    have hle : finrank K P₀ ≤ 2 := by
      have := Submodule.finrank_mono (inf_le_left : P₀ ≤ L 0); rw [hL_dim 0] at this; exact this
    by_contra hne1
    have heq2 : finrank K P₀ = 2 := by omega
    have h0 : P₀ = L 0 := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [heq2, hL_dim 0])
    have h1 : P₀ = L 1 := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [heq2, hL_dim 1])
    exact hL_ne 0 1 (by decide) (h0.symm.trans h1)
  have hH₀_dim : finrank K H₀ = 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (L 0) (L 1)
    change finrank K H₀ + finrank K P₀ = finrank K (L 0) + finrank K (L 1) at h
    rw [hP₀_dim, hL_dim 0, hL_dim 1] at h; omega
  -- Helper: any 2-dim subspace `M` with `¬ (P₀ ≤ M)` meeting `L 0` and `L 1` nontrivially satisfies `M ≤ H₀`.
  have hM_le_H₀ : ∀ M : Submodule K (Fin 4 → K), finrank K M = 2 →
      ¬ (P₀ ≤ M) → M ⊓ L 0 ≠ ⊥ → M ⊓ L 1 ≠ ⊥ → M ≤ H₀ := by
    intro M hMdim hnotP hM0 hM1
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
    obtain ⟨w₁, hw₁_mem, hw₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM1
    have hw₀_notP : w₀ ∉ P₀ := fun hP => hnotP (by
      have hspan : Submodule.span K ({w₀} : Set (Fin 4 → K)) = P₀ :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hP))
          (by rw [finrank_span_singleton hw₀_ne, hP₀_dim])
      rw [← hspan]; exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀_mem.1))
    have hlin01 : LinearIndependent K ![w₀, w₁] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      rw [Fin.sum_univ_two] at hg
      have hg' : g 0 • w₀ + g 1 • w₁ = 0 := by simpa using hg
      have hg0 : g 0 = 0 := by
        by_contra h
        have hw0_in_L1 : w₀ ∈ L 1 := by
          have : w₀ = (-(g 0)⁻¹ * g 1) • w₁ := by
            funext t
            have ht := congrFun hg' t
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
            have hmul : g 0 * (w₀ t - (-(g 0)⁻¹ * g 1) * w₁ t) = 0 := by
              have : g 0 * (w₀ t - (-(g 0)⁻¹ * g 1) * w₁ t) =
                  g 0 * w₀ t + (g 0 * (g 0)⁻¹) * g 1 * w₁ t := by ring
              rw [this, mul_inv_cancel₀ h, one_mul]; exact ht
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h)
          rw [this]; exact (L 1).smul_mem _ hw₁_mem.2
        exact hw₀_notP ⟨hw₀_mem.2, hw0_in_L1⟩
      have hg1 : g 1 = 0 := by
        rw [hg0, zero_smul, zero_add] at hg'
        exact (smul_eq_zero.mp hg').resolve_right hw₁_ne
      intro i; fin_cases i <;> [exact hg0; exact hg1]
    have hsp_le_M : Submodule.span K (Set.range ![w₀, w₁]) ≤ M := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact hw₀_mem.1; exact hw₁_mem.1]
    have hsp_eq_M : Submodule.span K (Set.range ![w₀, w₁]) = M :=
      Submodule.eq_of_le_of_finrank_eq hsp_le_M (by rw [finrank_span_eq_card hlin01, Fintype.card_fin, hMdim])
    rw [← hsp_eq_M]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩; fin_cases i
    · exact Submodule.mem_sup_left hw₀_mem.2
    · exact Submodule.mem_sup_right hw₁_mem.2
  by_cases hP3 : P₀ ≤ L 2
  · -- Case 1 (`P₀ ≤ L 2`): Show `¬ (L 2 ≤ H₀)`, then every line in `W` must contain `P₀`!
    left
    have hL2_not_H₀ : ¬ (L 2 ≤ H₀) := by
      intro hleH₀
      -- If `P₀ ≤ L 0, L 1, L 2 ≤ H₀`, then `bW 0, bW 1, bW 2` all lie in a 2-dim subspace!
      have hP₀_ne : P₀ ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hP₀_dim; omega
      obtain ⟨p, hp_mem, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP₀_ne
      have hP₀_eq : Submodule.span K ({p} : Set (Fin 4 → K)) = P₀ :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem))
          (by rw [finrank_span_singleton hp_ne, hP₀_dim])
      -- Pick `a ∈ L 0 \ P₀` and `b ∈ L 1 \ P₀`; then `H₀ = span{p, a, b}` and every `L i` has `p` + one vector!
      have hex_other : ∀ i : Fin 3, ∃ v ∈ L i, L i = Submodule.span K ({p, v} : Set (Fin 4 → K)) := by
        intro i
        have hp_in : P₀ ≤ L i := by
          fin_cases i
          · exact inf_le_left
          · exact inf_le_right
          · exact hP3
        have hlt : P₀ < L i := lt_of_le_of_ne hp_in fun hEq => by
          have := congrArg (fun S : Submodule K (Fin 4 → K) => finrank K S) hEq
          rw [hP₀_dim, hL_dim i] at this; omega
        obtain ⟨v, hv_mem, hv_notP⟩ : ∃ v ∈ L i, v ∉ P₀ := by
          by_contra hall; push Not at hall; exact hlt.ne (le_antisymm hp_in hall)
        refine ⟨v, hv_mem, ?_⟩
        have hle : Submodule.span K ({p, v} : Set (Fin 4 → K)) ≤ L i :=
          Submodule.span_le.mpr (by rintro w (rfl | rfl); exact hp_in hp_mem; exact hv_mem)
        have hlin : LinearIndependent K ![p, v] := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          rw [Fin.sum_univ_two] at hg
          have hg' : g 0 • p + g 1 • v = 0 := by simpa using hg
          have hg1 : g 1 = 0 := by
            by_contra h
            have hv_in : v ∈ P₀ := by
              have : v = (-(g 1)⁻¹ * g 0) • p := by
                funext t
                have ht := congrFun hg' t
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
                have hmul : g 1 * (v t - (-(g 1)⁻¹ * g 0) * p t) = 0 := by
                  have : g 1 * (v t - (-(g 1)⁻¹ * g 0) * p t) =
                      g 1 * v t + (g 1 * (g 1)⁻¹) * g 0 * p t := by ring
                  rw [this, mul_inv_cancel₀ h, one_mul]; linear_combination ht
                exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h)
              rw [this]; exact P₀.smul_mem _ hp_mem
            exact hv_notP hv_in
          have hg0 : g 0 = 0 := by
            rw [hg1, zero_smul, add_zero] at hg'
            exact (smul_eq_zero.mp hg').resolve_right hp_ne
          intro k; fin_cases k <;> [exact hg0; exact hg1]
        have hsp_dim : finrank K (Submodule.span K ({p, v} : Set (Fin 4 → K))) = 2 := by
          have hr : Set.range ![p, v] = ({p, v} : Set (Fin 4 → K)) := by
            ext w; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact ⟨fun ⟨k, hk⟩ => by fin_cases k <;> simp [← hk],
              fun h => by rcases h with rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩⟩
          rw [← hr, finrank_span_eq_card hlin, Fintype.card_fin]
        exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hsp_dim, hL_dim i])).symm
      obtain ⟨a, ha_L0, hL0_eq⟩ := hex_other 0
      obtain ⟨b, hb_L1, hL1_eq⟩ := hex_other 1
      obtain ⟨v2, hv2_L2, hL2_eq⟩ := hex_other 2
      have hv2_H0 : v2 ∈ H₀ := hleH₀ hv2_L2
      rcases Submodule.mem_sup.mp hv2_H0 with ⟨x0, hx0, x1, hx1, hv2_sum⟩
      rw [hL0_eq, Submodule.mem_span_pair] at hx0
      rw [hL1_eq, Submodule.mem_span_pair] at hx1
      obtain ⟨c0, d0, hx0_eq⟩ := hx0
      obtain ⟨c1, d1, hx1_eq⟩ := hx1
      have hv2_comb : v2 = (c0 + c1) • p + d0 • a + d1 • b := by
        rw [← hv2_sum, ← hx0_eq, ← hx1_eq]; module
      -- Show `bW 0, bW 1, bW 2` all lie in `span{plucker p a, plucker p b}` (dim ≤ 2), contradicting `finrank W = 3`!
      let S2 : Submodule K ((Fin 3 → K) × (Fin 3 → K)) :=
        Submodule.span K ({plucker p a, plucker p b} : Set _)
      have hS2_dim : finrank K S2 ≤ 2 := by
        have h := finrank_span_le_card (R := K) ({plucker p a, plucker p b} : Set _)
        have hc : ({plucker p a, plucker p b} : Set ((Fin 3 → K) × (Fin 3 → K))).toFinset.card ≤ 2 := by
          calc ({plucker p a, plucker p b} : Set _).toFinset.card
              ≤ ({plucker p a, plucker p b} : Finset _).card := by
                  refine Finset.card_le_card fun x hx => ?_; simpa using hx
            _ ≤ 2 := Finset.card_le_two
        exact le_trans h hc
      have hW_le_S2 : W ≤ S2 := by
        have hspan_W : Submodule.span K (Set.range fun i : Fin 3 => (bW i).1) = W := by
          apply le_antisymm
          · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bW i).2)
          · intro w hw
            have hrep := bW.sum_repr ⟨w, hw⟩
            have hw' : w = ∑ i : Fin 3, bW.repr ⟨w, hw⟩ i • (bW i).1 := by
              have := congrArg Subtype.val hrep; rw [Submodule.coe_sum] at this; exact this.symm
            rw [hw']
            exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        rw [← hspan_W]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        dsimp only
        rw [← huv i]
        fin_cases i <;> dsimp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
        · obtain ⟨c, hc⟩ := plucker_eq_smul_of_span_eq _ _ p a hL0_eq
          rw [hc]; exact S2.smul_mem c (Submodule.subset_span (by simp))
        · obtain ⟨c, hc⟩ := plucker_eq_smul_of_span_eq _ _ p b hL1_eq
          rw [hc]; exact S2.smul_mem c (Submodule.subset_span (by simp))
        · obtain ⟨c, hc⟩ := plucker_eq_smul_of_span_eq _ _ p v2 hL2_eq
          rw [hc, hv2_comb, plucker_add_right, plucker_add_right, plucker_smul_right,
            plucker_smul_right, plucker_smul_right, plucker_self, smul_zero, zero_add]
          exact S2.smul_mem c (S2.add_mem
            (S2.smul_mem d0 (Submodule.subset_span (by simp)))
            (S2.smul_mem d1 (Submodule.subset_span (by simp))))
      have hle := Submodule.finrank_mono hW_le_S2
      omega
    refine ⟨P₀, hP₀_dim, fun u v hmem hne => ?_⟩
    by_contra hnotP
    let M := Submodule.span K ({u, v} : Set (Fin 4 → K))
    have hMdim : finrank K M = 2 := (plucker_ne_zero_iff_finrank_span_eq_two u v).mp hne
    have hM_H0 : M ≤ H₀ := hM_le_H₀ M hMdim hnotP (hL_meet 0 u v hmem hne) (hL_meet 1 u v hmem hne)
    have hM_L2 : M ⊓ L 2 ≠ ⊥ := hL_meet 2 u v hmem hne
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_L2
    -- `H₀ ⊓ L 2 = P₀` since `P₀ ≤ H₀ ⊓ L 2 < L 2`!
    have hinf_eq : H₀ ⊓ L 2 = P₀ := by
      have hge : P₀ ≤ H₀ ⊓ L 2 := le_inf (le_trans inf_le_left le_sup_left) hP3
      have hlt : finrank K ↥(H₀ ⊓ L 2) < 2 := by
        have hle := Submodule.finrank_mono (inf_le_right : H₀ ⊓ L 2 ≤ L 2)
        rw [hL_dim 2] at hle
        by_contra hge2
        have heq2 : finrank K ↥(H₀ ⊓ L 2) = 2 := by omega
        have heqL : H₀ ⊓ L 2 = L 2 := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [heq2, hL_dim 2])
        exact hL2_not_H₀ (heqL ▸ inf_le_left)
      exact (Submodule.eq_of_le_of_finrank_eq hge (by have := Submodule.finrank_mono hge; rw [hP₀_dim] at this ⊢; omega)).symm
    have hw_P0 : w ∈ P₀ := by rw [← hinf_eq]; exact ⟨hM_H0 hw_mem.1, hw_mem.2⟩
    have hP_eq : Submodule.span K ({w} : Set (Fin 4 → K)) = P₀ :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_P0))
        (by rw [finrank_span_singleton hw_ne, hP₀_dim])
    exact hnotP (hP_eq ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem.1))
  · -- Case 2 (`¬ (P₀ ≤ L 2)`): `L 2 ≤ H₀`, and every line in `W` must lie in `H₀`!
    right
    have hL2_H0 : L 2 ≤ H₀ := hM_le_H₀ (L 2) (hL_dim 2) hP3
      (hL_meet 0 (uv 2).1 (uv 2).2 (huv 2 ▸ (bW 2).2) (huv 2 ▸ hne_z 2))
      (hL_meet 1 (uv 2).1 (uv 2).2 (huv 2 ▸ (bW 2).2) (huv 2 ▸ hne_z 2))
    refine ⟨H₀, hH₀_dim, fun u v hmem hne => ?_⟩
    by_contra hnotH
    let M := Submodule.span K ({u, v} : Set (Fin 4 → K))
    have hMdim : finrank K M = 2 := (plucker_ne_zero_iff_finrank_span_eq_two u v).mp hne
    have hMH_lt : finrank K ↥(M ⊓ H₀) ≤ 1 := by
      have hle := Submodule.finrank_mono (inf_le_left : M ⊓ H₀ ≤ M)
      rw [hMdim] at hle
      by_contra hgt; push Not at hgt
      have heq2 : finrank K ↥(M ⊓ H₀) = 2 := by omega
      have heqM : M ⊓ H₀ = M := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [heq2, hMdim])
      exact hnotH (show M ≤ H₀ by rw [← heqM]; exact inf_le_right)
    -- Every `M ⊓ L i` (`i = 0, 1, 2`) is a nonzero subspace of `M ⊓ H₀` (`dim ≤ 1`), hence all equal `M ⊓ H₀`!
    have hLi_H0 : ∀ i : Fin 3, L i ≤ H₀ := fun i => by
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
      · exact hL2_H0
    have hEq_i : ∀ i : Fin 3, M ⊓ L i = M ⊓ H₀ := fun i => by
      have hle : M ⊓ L i ≤ M ⊓ H₀ := inf_le_inf_left M (hLi_H0 i)
      have hpos : 0 < finrank K ↥(M ⊓ L i) := by
        by_contra h0; push Not at h0
        exact hL_meet i u v hmem hne (Submodule.finrank_eq_zero.mp (by dsimp only [M] at h0; omega))
      have hmono := Submodule.finrank_mono hle
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hMH_dim1 : finrank K ↥(M ⊓ H₀) = 1 := by
      have hpos : 0 < finrank K ↥(M ⊓ L 0) := by
        by_contra h0; push Not at h0
        exact hL_meet 0 u v hmem hne (Submodule.finrank_eq_zero.mp (by dsimp only [M] at h0; omega))
      rw [hEq_i 0] at hpos; omega
    have hMH_le_P0 : M ⊓ H₀ ≤ P₀ := le_inf
      (by rw [← hEq_i 0]; exact inf_le_right)
      (by rw [← hEq_i 1]; exact inf_le_right)
    have hMH_eq_P0 : M ⊓ H₀ = P₀ := Submodule.eq_of_le_of_finrank_eq hMH_le_P0 (by rw [hMH_dim1, hP₀_dim])
    exact hP3 (by rw [← hMH_eq_P0, ← hEq_i 2]; exact inf_le_right)

/-- Universal count of 1-dimensional subspaces of any finite-dimensional `V` over `𝔽_q`:
`(q - 1) * |{ p ≤ V | finrank K p = 1 }| = q^(finrank K V) - 1`. -/
private lemma card_submodules_dim_one {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] :
    (Fintype.card K - 1) *
      (Finset.univ.filter fun p : Submodule K V => finrank K p = 1).card =
      Fintype.card K ^ finrank K V - 1 := by
  classical
  let q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let P1 := Finset.univ.filter fun p : Submodule K V => finrank K p = 1
  let NZ : Finset V := Finset.univ.erase 0
  have hNZ_card : NZ.card = q ^ finrank K V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      Module.card_eq_pow_finrank (K := K) (V := V)]
  -- Fiber of `v ↦ K ∙ v` over each `p ∈ P1` has exact cardinality `q - 1`!
  let f : V → Submodule K V := fun v => K ∙ v
  have hmaps : ∀ v ∈ NZ, f v ∈ P1 := fun v hv => by
    have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, finrank_span_singleton hv0⟩
  have hfiber : ∀ p ∈ P1, (NZ.filter fun v => f v = p).card = q - 1 := by
    intro p hp
    have hdim1 : finrank K p = 1 := (Finset.mem_filter.mp hp).2
    have heq : NZ.filter (fun v => f v = p) = (Finset.univ.filter fun v : V => v ∈ p).erase 0 := by
      ext v
      simp only [NZ, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨hv0, hfp⟩
        exact ⟨hv0, hfp ▸ Submodule.mem_span_singleton_self v⟩
      · rintro ⟨hv0, hvp⟩
        refine ⟨hv0, Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvp))
          (by rw [finrank_span_singleton hv0, hdim1])⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.zero_mem⟩)]
    have hc : (Finset.univ.filter fun v : V => v ∈ p).card = q := by
      rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := K) (V := p), hdim1, pow_one]
    rw [hc]
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hNZ_card] at hsum
  have hsum2 : ∑ p ∈ P1, (NZ.filter fun v => f v = p).card = P1.card * (q - 1) := by
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  rw [hsum, hsum2, mul_comm]

private lemma card_submodules_dim_one_of_finrank_2 {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] (hdim : finrank K V = 2) :
    (Finset.univ.filter fun p : Submodule K V => finrank K p = 1).card = Fintype.card K + 1 := by
  classical
  have h := card_submodules_dim_one (K := K) (V := V)
  rw [hdim] at h
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hZ : ((Fintype.card K - 1 : ℕ) : ℤ) *
      (((Finset.univ.filter fun p : Submodule K V => finrank K p = 1).card : ℕ) : ℤ) =
      ((Fintype.card K - 1 : ℕ) : ℤ) * ((Fintype.card K + 1 : ℕ) : ℤ) := by
    have h1 : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have h' : (((Fintype.card K - 1) * (Finset.univ.filter fun p : Submodule K V => finrank K p = 1).card : ℕ) : ℤ) =
        ((Fintype.card K ^ 2 - 1 : ℕ) : ℤ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub h1] at h'
    rw [h', Nat.cast_sub (by omega : 1 ≤ Fintype.card K)]
    push_cast; ring
  have hpos : ((Fintype.card K - 1 : ℕ) : ℤ) ≠ 0 := by omega
  exact_mod_cast mul_left_cancel₀ hpos hZ

private lemma card_submodules_dim_one_of_finrank_3 {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] (hdim : finrank K V = 3) :
    (Finset.univ.filter fun p : Submodule K V => finrank K p = 1).card =
      Fintype.card K ^ 2 + Fintype.card K + 1 := by
  classical
  have h := card_submodules_dim_one (K := K) (V := V)
  rw [hdim] at h
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hZ : ((Fintype.card K - 1 : ℕ) : ℤ) *
      (((Finset.univ.filter fun p : Submodule K V => finrank K p = 1).card : ℕ) : ℤ) =
      ((Fintype.card K - 1 : ℕ) : ℤ) * ((Fintype.card K ^ 2 + Fintype.card K + 1 : ℕ) : ℤ) := by
    have h1 : 1 ≤ Fintype.card K ^ 3 := Nat.one_le_pow 3 _ (by omega)
    have h' : (((Fintype.card K - 1) * (Finset.univ.filter fun p : Submodule K V => finrank K p = 1).card : ℕ) : ℤ) =
        ((Fintype.card K ^ 3 - 1 : ℕ) : ℤ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub h1] at h'
    rw [h', Nat.cast_sub (by omega : 1 ≤ Fintype.card K)]
    push_cast; ring
  have hpos : ((Fintype.card K - 1 : ℕ) : ℤ) ≠ 0 := by omega
  exact_mod_cast mul_left_cancel₀ hpos hZ

private lemma card_submodules_dim_one_of_finrank_4 {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] (hdim : finrank K V = 4) :
    (Finset.univ.filter fun p : Submodule K V => finrank K p = 1).card =
      Fintype.card K ^ 3 + Fintype.card K ^ 2 + Fintype.card K + 1 := by
  classical
  have h := card_submodules_dim_one (K := K) (V := V)
  rw [hdim] at h
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hZ : ((Fintype.card K - 1 : ℕ) : ℤ) *
      (((Finset.univ.filter fun p : Submodule K V => finrank K p = 1).card : ℕ) : ℤ) =
      ((Fintype.card K - 1 : ℕ) : ℤ) *
        ((Fintype.card K ^ 3 + Fintype.card K ^ 2 + Fintype.card K + 1 : ℕ) : ℤ) := by
    have h1 : 1 ≤ Fintype.card K ^ 4 := Nat.one_le_pow 4 _ (by omega)
    have h' : (((Fintype.card K - 1) * (Finset.univ.filter fun p : Submodule K V => finrank K p = 1).card : ℕ) : ℤ) =
        ((Fintype.card K ^ 4 - 1 : ℕ) : ℤ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub h1] at h'
    rw [h', Nat.cast_sub (by omega : 1 ≤ Fintype.card K)]
    push_cast; ring
  have hpos : ((Fintype.card K - 1 : ℕ) : ℤ) ≠ 0 := by omega
  exact_mod_cast mul_left_cancel₀ hpos hZ

/-- Dot-product orthocomplement on `K⁴` (order-reversing duality of `PG(3, q)`). -/
private def vecPerp4 {K : Type*} [Field K] (U : Submodule K (Fin 4 → K)) : Submodule K (Fin 4 → K) where
  carrier := { v | ∀ u ∈ U, dotProduct v u = 0 }
  zero_mem' := fun _ _ => by simp
  add_mem' := fun h1 h2 u hu => by rw [add_dotProduct, h1 u hu, h2 u hu, add_zero]
  smul_mem' := fun c _ h u hu => by rw [smul_dotProduct, h u hu, smul_zero]

private lemma finrank_add_vecPerp4 {K : Type*} [Field K] (U : Submodule K (Fin 4 → K)) :
    finrank K U + finrank K (vecPerp4 U) = 4 := by
  classical
  let φ : (Fin 4 → K) →ₗ[K] (U →ₗ[K] K) :=
    { toFun := fun v =>
        { toFun := fun u => dotProduct v u.1
          map_add' := fun _ _ => dotProduct_add _ _ _
          map_smul' := fun _ _ => by simp [dotProduct_smul] }
      map_add' := fun v₁ v₂ => by apply LinearMap.ext; intro u; exact add_dotProduct v₁ v₂ u.1
      map_smul' := fun c v => by apply LinearMap.ext; intro u; simp [smul_dotProduct] }
  have hker : LinearMap.ker φ = vecPerp4 U := by
    ext v; simp [φ, vecPerp4, LinearMap.ext_iff]
  have hsurj : Function.Surjective φ := by
    intro ψ
    obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
    let v : Fin 4 → K := fun i => ψ (π (Pi.single i 1))
    refine ⟨v, ?_⟩
    apply LinearMap.ext; intro u
    change dotProduct v u.1 = ψ u
    have hu : u.1 = ∑ i : Fin 4, u.1 i • Pi.single i (1 : K) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have hπu : π u.1 = u := LinearMap.congr_fun hπ u
    calc dotProduct v u.1 = ∑ i : Fin 4, ψ (π (Pi.single i 1)) * u.1 i := rfl
      _ = ∑ i : Fin 4, u.1 i • ψ (π (Pi.single i 1)) := by
            refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul, mul_comm]
      _ = ψ (π (∑ i : Fin 4, u.1 i • Pi.single i (1 : K))) := by simp [map_sum, map_smul]
      _ = ψ (π u.1) := by rw [← hu]
      _ = ψ u := by rw [hπu]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
    Module.finrank_linearMap, Module.finrank_self, mul_one, Module.finrank_fin_fun] at hrn
  omega

private lemma vecPerp4_vecPerp4 {K : Type*} [Field K] (U : Submodule K (Fin 4 → K)) :
    vecPerp4 (vecPerp4 U) = U := by
  have hle : U ≤ vecPerp4 (vecPerp4 U) := fun u hu v hv => by
    rw [dotProduct_comm]; exact hv u hu
  have h1 := finrank_add_vecPerp4 U
  have h2 := finrank_add_vecPerp4 (vecPerp4 U)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma vecPerp4_le_vecPerp4_iff {K : Type*} [Field K] (U V : Submodule K (Fin 4 → K)) :
    vecPerp4 V ≤ vecPerp4 U ↔ U ≤ V := by
  constructor
  · intro h
    have h' : vecPerp4 (vecPerp4 U) ≤ vecPerp4 (vecPerp4 V) :=
      fun x hx y hy => hx y (h hy)
    rwa [vecPerp4_vecPerp4, vecPerp4_vecPerp4] at h'
  · exact fun h v hv u hu => hv u (h hu)

/-- Primal first-moment inequality in `PG(3, q)`: if `g` points and `ℓ` planes cover all lines
of `K⁴` with `g + ℓ = q² + q - 1`, then `a * (q³ + q² + q + 1 - g) ≤ ℓ * (q² + q + 1)` where
`a = (ℓ + q) / q`. -/
private lemma pg3q_primal_first_moment {K : Type*} [Field K] [Fintype K]
    (P Pl : Finset (Submodule K (Fin 4 → K)))
    (hP_dim : ∀ p ∈ P, finrank K p = 1)
    (hPl_dim : ∀ H ∈ Pl, finrank K H = 3)
    (hcov : ∀ L : Submodule K (Fin 4 → K), finrank K L = 2 →
      (∃ p ∈ P, p ≤ L) ∨ (∃ H ∈ Pl, L ≤ H))
    (hsum : P.card + Pl.card = Fintype.card K ^ 2 + Fintype.card K - 1) :
    ((Pl.card + Fintype.card K) / Fintype.card K) *
      (Fintype.card K ^ 3 + Fintype.card K ^ 2 + Fintype.card K + 1 - P.card) ≤
      Pl.card * (Fintype.card K ^ 2 + Fintype.card K + 1) := by
  classical
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let Pt := Finset.univ.filter fun p : Submodule K (Fin 4 → K) => finrank K p = 1
  have hPt_card : Pt.card = q ^ 3 + q ^ 2 + q + 1 :=
    card_submodules_dim_one_of_finrank_4 (by simp)
  have hP_sub : P ⊆ Pt := fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_dim p hp⟩
  let a := (Pl.card + q) / q
  -- Step 1: For EVERY `x ∈ Pt \ P`, `a ≤ (Pl.filter (x ≤ ·)).card`!
  have hmx_ge : ∀ x ∈ Pt \ P, a ≤ (Pl.filter fun H => x ≤ H).card := by
    intro x hx
    have hx_dim : finrank K x = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    have hx_notP : x ∉ P := (Finset.mem_sdiff.mp hx).2
    have hQ_dim : finrank K ((Fin 4 → K) ⧸ x) = 3 := by
      have h := Submodule.finrank_quotient_add_finrank x
      rw [hx_dim, Module.finrank_fin_fun] at h; omega
    let Ln_x := Finset.univ.filter fun L : Submodule K (Fin 4 → K) => finrank K L = 2 ∧ x ≤ L
    -- Exact count `Ln_x.card = q² + q + 1` via quotient bijection `L ↦ L.map x.mkQ`!
    have hLnx_card : Ln_x.card = q ^ 2 + q + 1 := by
      let P1Q := Finset.univ.filter fun p : Submodule K ((Fin 4 → K) ⧸ x) => finrank K p = 1
      have hP1Q_card : P1Q.card = q ^ 2 + q + 1 := card_submodules_dim_one_of_finrank_3 hQ_dim
      rw [← hP1Q_card]
      refine Finset.card_bij (fun L _ => L.map x.mkQ) ?_ ?_ ?_
      · intro L hL
        rcases (Finset.mem_filter.mp hL).2 with ⟨hLdim, hxL⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        let φ : L →ₗ[K] ((Fin 4 → K) ⧸ x) := x.mkQ.comp L.subtype
        have hrg : LinearMap.range φ = L.map x.mkQ := by
          ext v; simp [φ, LinearMap.mem_range, Submodule.mem_map, Submodule.mkQ_apply]
        have hker : finrank K (LinearMap.ker φ) = 1 := by
          let eK : LinearMap.ker φ ≃ₗ[K] x :=
            { toFun := fun v => ⟨v.1.1, by
                have hv : x.mkQ v.1.1 = 0 := v.2
                rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv⟩
              invFun := fun v => ⟨⟨v.1, hxL v.2⟩, by
                change x.mkQ v.1 = 0
                rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact v.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          rw [eK.finrank_eq, hx_dim]
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [hrg, hker, hLdim] at hrn; omega
      · intro L₁ hL₁ L₂ hL₂ heq
        have hx1 : x ≤ L₁ := (Finset.mem_filter.mp hL₁).2.2
        have hx2 : x ≤ L₂ := (Finset.mem_filter.mp hL₂).2.2
        have hcomap : ∀ L : Submodule K (Fin 4 → K), x ≤ L → (L.map x.mkQ).comap x.mkQ = L := by
          intro L hxL
          ext v; simp only [Submodule.mem_comap, Submodule.mem_map]
          constructor
          · rintro ⟨w, hw, hvw⟩
            have hsub : v - w ∈ x := by
              rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
              exact hvw.symm
            have : v = w + (v - w) := by abel
            rw [this]; exact L.add_mem hw (hxL hsub)
          · intro hv; exact ⟨v, hv, rfl⟩
        rw [← hcomap L₁ hx1, ← hcomap L₂ hx2, heq]
      · intro p hp
        have hp1 : finrank K p = 1 := (Finset.mem_filter.mp hp).2
        let L := p.comap x.mkQ
        have hxL : x ≤ L := fun v hv => by
          change x.mkQ v ∈ p
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero x).mpr hv]; exact p.zero_mem
        have hmap : L.map x.mkQ = p := by
          ext v; simp only [L, Submodule.mem_map, Submodule.mem_comap]
          constructor
          · rintro ⟨w, hw, rfl⟩; exact hw
          · intro hv; obtain ⟨w, hw⟩ := Submodule.mkQ_surjective x v; exact ⟨w, by simpa [hw] using hv, hw⟩
        have hLdim : finrank K L = 2 := by
          let φ : L →ₗ[K] ((Fin 4 → K) ⧸ x) := x.mkQ.comp L.subtype
          have hrg : LinearMap.range φ = p := by
            rw [← hmap]; ext v; simp [φ, LinearMap.mem_range, Submodule.mem_map, Submodule.mkQ_apply]
          have hker : finrank K (LinearMap.ker φ) = 1 := by
            let eK : LinearMap.ker φ ≃ₗ[K] x :=
              { toFun := fun v => ⟨v.1.1, by
                  have hv : x.mkQ v.1.1 = 0 := v.2
                  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv⟩
                invFun := fun v => ⟨⟨v.1, hxL v.2⟩, by
                  change x.mkQ v.1 = 0
                  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact v.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            rw [eK.finrank_eq, hx_dim]
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [hrg, hker, hp1] at hrn; omega
        exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLdim, hxL⟩, hmap⟩
    -- Lines in `Ln_x` covered by `P` have count `≤ P.card` (since `p ≠ x ⇒ L = x ⊔ p`).
    let covP := Ln_x.filter fun L => ∃ p ∈ P, p ≤ L
    have hcovP_le : covP.card ≤ P.card := by
      have hsub : covP ⊆ P.image (fun p => x ⊔ p) := by
        intro L hL
        have hL_ln : finrank K L = 2 ∧ x ≤ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2
        obtain ⟨p, hpP, hpL⟩ := (Finset.mem_filter.mp hL).2
        refine Finset.mem_image.mpr ⟨p, hpP, ?_⟩
        have hne : x ≠ p := fun h => hx_notP (h ▸ hpP)
        have hinf : x ⊓ p = ⊥ := by
          have hle := Submodule.finrank_mono (inf_le_left : x ⊓ p ≤ x)
          rw [hx_dim] at hle
          by_contra hbot
          have hpos : 0 < finrank K ↥(x ⊓ p) := by
            by_contra h0; exact hbot (Submodule.finrank_eq_zero.mp (by omega))
          have h1 : finrank K ↥(x ⊓ p) = 1 := by omega
          have heq1 : x ⊓ p = x := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h1, hx_dim])
          have heq2 : x ⊓ p = p := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h1, hP_dim p hpP])
          exact hne (heq1.symm.trans heq2)
        have hsup_dim : finrank K ↥(x ⊔ p) = 2 := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq x p
          rw [hinf, finrank_bot, add_zero, hx_dim, hP_dim p hpP] at h; omega
        exact Submodule.eq_of_le_of_finrank_eq (sup_le hL_ln.2 hpL) (by rw [hsup_dim, hL_ln.1])
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    -- For each `H ∈ Pl` containing `x`, `(Ln_x.filter (· ≤ H)).card = q + 1`.
    let Pl_x := Pl.filter fun H => x ≤ H
    have hH_lines : ∀ H ∈ Pl_x, (Ln_x.filter fun L => L ≤ H).card = q + 1 := by
      intro H hH
      have hH_dim : finrank K H = 3 := hPl_dim H (Finset.mem_filter.mp hH).1
      have hxH : x ≤ H := (Finset.mem_filter.mp hH).2
      let Hbar : Submodule K ((Fin 4 → K) ⧸ x) := H.map x.mkQ
      have hHbar_dim : finrank K Hbar = 2 := by
        let φ : H →ₗ[K] ((Fin 4 → K) ⧸ x) := x.mkQ.comp H.subtype
        have hrg : LinearMap.range φ = Hbar := by
          ext v; simp [φ, Hbar, LinearMap.mem_range, Submodule.mem_map, Submodule.mkQ_apply]
        have hker : finrank K (LinearMap.ker φ) = 1 := by
          let eK : LinearMap.ker φ ≃ₗ[K] x :=
            { toFun := fun v => ⟨v.1.1, by
                have hv : x.mkQ v.1.1 = 0 := v.2
                rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv⟩
              invFun := fun v => ⟨⟨v.1, hxH v.2⟩, by
                change x.mkQ v.1 = 0
                rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact v.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          rw [eK.finrank_eq, hx_dim]
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [hrg, hker, hH_dim] at hrn; omega
      let P1Hbar := Finset.univ.filter fun p : Submodule K Hbar => finrank K p = 1
      have hP1Hbar_card : P1Hbar.card = q + 1 := card_submodules_dim_one_of_finrank_2 hHbar_dim
      rw [← hP1Hbar_card]
      have hcomap_x : ∀ U : Submodule K (Fin 4 → K), x ≤ U → (U.map x.mkQ).comap x.mkQ = U := by
        intro U hxU
        ext v; simp only [Submodule.mem_comap, Submodule.mem_map]
        constructor
        · rintro ⟨w, hw, hvw⟩
          have hsub : v - w ∈ x := by
            rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
            exact hvw.symm
          have : v = w + (v - w) := by abel
          rw [this]; exact U.add_mem hw (hxU hsub)
        · intro hv; exact ⟨v, hv, rfl⟩
      refine Finset.card_bij (fun L _ => (L.map x.mkQ).comap Hbar.subtype) ?_ ?_ ?_
      · intro L hL
        have hL_ln := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2
        have hLH : L ≤ H := (Finset.mem_filter.mp hL).2
        have hLbar_le : L.map x.mkQ ≤ Hbar := Submodule.map_mono hLH
        have hLbar_dim : finrank K (L.map x.mkQ) = 1 := by
          let φ : L →ₗ[K] ((Fin 4 → K) ⧸ x) := x.mkQ.comp L.subtype
          have hrg : LinearMap.range φ = L.map x.mkQ := by
            ext v; simp [φ, LinearMap.mem_range, Submodule.mem_map, Submodule.mkQ_apply]
          have hker : finrank K (LinearMap.ker φ) = 1 := by
            let eK : LinearMap.ker φ ≃ₗ[K] x :=
              { toFun := fun v => ⟨v.1.1, by
                  have hv : x.mkQ v.1.1 = 0 := v.2
                  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv⟩
                invFun := fun v => ⟨⟨v.1, hL_ln.2 v.2⟩, by
                  change x.mkQ v.1 = 0
                  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact v.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            rw [eK.finrank_eq, hx_dim]
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [hrg, hker, hL_ln.1] at hrn; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        let e : (L.map x.mkQ).comap Hbar.subtype ≃ₗ[K] L.map x.mkQ :=
          { toFun := fun v => ⟨v.1.1, v.2⟩
            invFun := fun v => ⟨⟨v.1, hLbar_le v.2⟩, v.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [e.finrank_eq, hLbar_dim]
      · intro L₁ hL₁ L₂ hL₂ heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hL₁).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hL₂).1).2
        have hL1H : L₁ ≤ H := (Finset.mem_filter.mp hL₁).2
        have hL2H : L₂ ≤ H := (Finset.mem_filter.mp hL₂).2
        have hmap_eq : L₁.map x.mkQ = L₂.map x.mkQ := by
          ext v; constructor
          · intro hv
            have : (⟨v, Submodule.map_mono hL1H hv⟩ : Hbar) ∈ (L₁.map x.mkQ).comap Hbar.subtype := hv
            rw [heq] at this; exact this
          · intro hv
            have : (⟨v, Submodule.map_mono hL2H hv⟩ : Hbar) ∈ (L₂.map x.mkQ).comap Hbar.subtype := hv
            rw [← heq] at this; exact this
        rw [← hcomap_x L₁ h1.2, ← hcomap_x L₂ h2.2, hmap_eq]
      · intro p hp
        have hp1 : finrank K p = 1 := (Finset.mem_filter.mp hp).2
        let pQ : Submodule K ((Fin 4 → K) ⧸ x) := p.map Hbar.subtype
        have hpQ_dim : finrank K pQ = 1 := by rw [Submodule.finrank_map_subtype_eq, hp1]
        have hpQ_le : pQ ≤ Hbar := fun v hv => by rcases hv with ⟨w, _, rfl⟩; exact w.2
        let L : Submodule K (Fin 4 → K) := pQ.comap x.mkQ
        have hxL : x ≤ L := fun v hv => by
          change x.mkQ v ∈ pQ
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero x).mpr hv]; exact pQ.zero_mem
        have hmap_L : L.map x.mkQ = pQ := by
          ext v; simp only [L, Submodule.mem_map, Submodule.mem_comap]
          exact ⟨fun ⟨w, hw, hvw⟩ => hvw ▸ hw,
            fun hv => by obtain ⟨w, hw⟩ := Submodule.mkQ_surjective x v; exact ⟨w, by simpa [hw] using hv, hw⟩⟩
        have hLH : L ≤ H := by
          rw [← hcomap_x H hxH]
          intro v hv; exact hpQ_le hv
        have hL_dim : finrank K L = 2 := by
          let φ : L →ₗ[K] ((Fin 4 → K) ⧸ x) := x.mkQ.comp L.subtype
          have hrg : LinearMap.range φ = pQ := by
            rw [← hmap_L]; ext v; simp [φ, LinearMap.mem_range, Submodule.mem_map, Submodule.mkQ_apply]
          have hker : finrank K (LinearMap.ker φ) = 1 := by
            let eK : LinearMap.ker φ ≃ₗ[K] x :=
              { toFun := fun v => ⟨v.1.1, by
                  have hv : x.mkQ v.1.1 = 0 := v.2
                  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv⟩
                invFun := fun v => ⟨⟨v.1, hxL v.2⟩, by
                  change x.mkQ v.1 = 0
                  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact v.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            rw [eK.finrank_eq, hx_dim]
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [hrg, hker, hpQ_dim] at hrn; omega
        refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_dim, hxL⟩, hLH⟩, ?_⟩
        rw [hmap_L]
        ext v; simp only [pQ, Submodule.mem_comap, Submodule.mem_map, Submodule.coe_subtype]
        exact ⟨fun ⟨w, hw, hvw⟩ => by convert hw; exact Subtype.ext hvw.symm, fun hv => ⟨v, hv, rfl⟩⟩
    -- Show `Pl_x.Nonempty`, then `(Ln_x.filter (∃ H ∈ Pl_x, · ≤ H)).card ≤ Pl_x.card * q + 1`!
    have hcov_ln : Ln_x ⊆ covP ∪ Pl_x.biUnion (fun H => Ln_x.filter fun L => L ≤ H) := by
      intro L hL
      have hL_ln := (Finset.mem_filter.mp hL).2
      rcases hcov L hL_ln.1 with ⟨p, hpP, hpL⟩ | ⟨H, hHPl, hLH⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, p, hpP, hpL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨H, Finset.mem_filter.mpr ⟨hHPl, le_trans hL_ln.2 hLH⟩, Finset.mem_filter.mpr ⟨hL, hLH⟩⟩)
    by_cases hPlx0 : Pl_x = ∅
    · rw [hPlx0, Finset.biUnion_empty, Finset.union_empty] at hcov_ln
      have hle := le_trans (Finset.card_le_card hcov_ln) hcovP_le
      rw [hLnx_card] at hle
      have : 1 ≤ q ^ 2 + q := by nlinarith
      omega
    · obtain ⟨H₀, hH₀⟩ := Finset.nonempty_iff_ne_empty.mpr hPlx0
      have hH₀_dim : finrank K H₀ = 3 := hPl_dim H₀ (Finset.mem_filter.mp hH₀).1
      have hxH₀ : x ≤ H₀ := (Finset.mem_filter.mp hH₀).2
      let S0 := Ln_x.filter fun L => L ≤ H₀
      have hbi_eq : Pl_x.biUnion (fun H => Ln_x.filter fun L => L ≤ H) ⊆
          S0 ∪ (Pl_x.erase H₀).biUnion (fun H => (Ln_x.filter fun L => L ≤ H).erase (H ⊓ H₀)) := by
        intro L hL
        rcases Finset.mem_biUnion.mp hL with ⟨H, hH, hLH⟩
        by_cases heq0 : H = H₀
        · subst heq0; exact Finset.mem_union_left _ hLH
        · by_cases hL0 : L ≤ H₀
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hLH).1, hL0⟩)
          · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨H, Finset.mem_erase.mpr ⟨heq0, hH⟩, Finset.mem_erase.mpr ⟨?_, hLH⟩⟩)
            intro hEq; exact hL0 (hEq ▸ inf_le_right)
      have her_le : ∀ H ∈ Pl_x.erase H₀,
          ((Ln_x.filter fun L => L ≤ H).erase (H ⊓ H₀)).card = q := by
        intro H hH
        have hne : H ≠ H₀ := Finset.ne_of_mem_erase hH
        have hH_mem : H ∈ Pl_x := Finset.mem_of_mem_erase hH
        have hH_dim : finrank K H = 3 := hPl_dim H (Finset.mem_filter.mp hH_mem).1
        have hxH : x ≤ H := (Finset.mem_filter.mp hH_mem).2
        have hinf_dim : finrank K ↥(H ⊓ H₀) = 2 := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq H H₀
          have hsup_le : finrank K ↥(H ⊔ H₀) ≤ 4 := by
            simpa using Submodule.finrank_le (H ⊔ H₀)
          have hinf_lt : finrank K ↥(H ⊓ H₀) < 3 := by
            by_contra hge
            have heq3 : finrank K ↥(H ⊓ H₀) = 3 := by
              have := Submodule.finrank_mono (inf_le_left : H ⊓ H₀ ≤ H); omega
            have e1 : H ⊓ H₀ = H := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [heq3, hH_dim])
            have e2 : H ⊓ H₀ = H₀ := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [heq3, hH₀_dim])
            exact hne (e1.symm.trans e2)
          omega
        have hmem_inf : H ⊓ H₀ ∈ Ln_x.filter (fun L => L ≤ H) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinf_dim, le_inf hxH hxH₀⟩, inf_le_left⟩
        rw [Finset.card_erase_of_mem hmem_inf, hH_lines H hH_mem]; omega
      have hbi_le : (Pl_x.biUnion (fun H => Ln_x.filter fun L => L ≤ H)).card ≤ Pl_x.card * q + 1 := by
        calc (Pl_x.biUnion (fun H => Ln_x.filter fun L => L ≤ H)).card
            ≤ (S0 ∪ (Pl_x.erase H₀).biUnion (fun H => (Ln_x.filter fun L => L ≤ H).erase (H ⊓ H₀))).card :=
                Finset.card_le_card hbi_eq
          _ ≤ S0.card + ((Pl_x.erase H₀).biUnion (fun H => (Ln_x.filter fun L => L ≤ H).erase (H ⊓ H₀))).card :=
                Finset.card_union_le _ _
          _ ≤ S0.card + ∑ H ∈ Pl_x.erase H₀, ((Ln_x.filter fun L => L ≤ H).erase (H ⊓ H₀)).card :=
                Nat.add_le_add_left Finset.card_biUnion_le _
          _ = (q + 1) + (Pl_x.card - 1) * q := by
                rw [hH_lines H₀ hH₀, Finset.sum_congr rfl her_le, Finset.sum_const, smul_eq_mul,
                  Finset.card_erase_of_mem hH₀]
          _ = Pl_x.card * q + 1 := by
                have hpos : 1 ≤ Pl_x.card := Finset.card_pos.mpr ⟨H₀, hH₀⟩
                have : (Pl_x.card - 1) * q + q = Pl_x.card * q := by
                  conv_rhs => rw [show Pl_x.card = (Pl_x.card - 1) + 1 by omega, add_mul, one_mul]
                omega
      have htot := le_trans (Finset.card_le_card hcov_ln) (Finset.card_union_le _ _)
      rw [hLnx_card] at htot
      have hqm : Pl.card + 1 ≤ Pl_x.card * q := by
        have : 1 ≤ q ^ 2 + q := by nlinarith
        omega
      -- `Pl.card + 1 ≤ Pl_x.card * q` implies `(Pl.card + q) / q ≤ Pl_x.card`!
      have hdiv : (Pl.card + q) / q ≤ Pl_x.card := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < q)]
        rw [mul_comm]; omega
      exact hdiv
  -- Step 2: Sum `m(x) := (Pl.filter (x ≤ ·)).card` over `x ∈ Pt \ P`!
  have hH_pts : ∀ H ∈ Pl, (Pt.filter fun x => x ≤ H).card = q ^ 2 + q + 1 := by
    intro H hH
    have hH_dim : finrank K H = 3 := hPl_dim H hH
    let P1H := Finset.univ.filter fun p : Submodule K H => finrank K p = 1
    have hP1H_card : P1H.card = q ^ 2 + q + 1 := card_submodules_dim_one_of_finrank_3 hH_dim
    rw [← hP1H_card]
    refine Finset.card_bij (fun x _ => x.comap H.subtype) ?_ ?_ ?_
    · intro x hx
      have hx1 : finrank K x = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hxH : x ≤ H := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      let e : x.comap H.subtype ≃ₗ[K] x :=
        { toFun := fun v => ⟨v.1.1, v.2⟩
          invFun := fun v => ⟨⟨v.1, hxH v.2⟩, v.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e.finrank_eq, hx1]
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁ ≤ H := (Finset.mem_filter.mp hx₁).2
      have h2 : x₂ ≤ H := (Finset.mem_filter.mp hx₂).2
      ext v; constructor
      · intro hv
        have : (⟨v, h1 hv⟩ : H) ∈ x₁.comap H.subtype := hv
        rw [heq] at this; exact this
      · intro hv
        have : (⟨v, h2 hv⟩ : H) ∈ x₂.comap H.subtype := hv
        rw [← heq] at this; exact this
    · intro p hp
      have hp1 : finrank K p = 1 := (Finset.mem_filter.mp hp).2
      let x := p.map H.subtype
      have hx1 : finrank K x = 1 := by rw [Submodule.finrank_map_subtype_eq, hp1]
      have hxH : x ≤ H := fun v hv => by rcases hv with ⟨w, _, rfl⟩; exact w.2
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, hxH⟩, ?_⟩
      ext v; simp only [x, Submodule.mem_comap, Submodule.mem_map, Submodule.coe_subtype]
      exact ⟨fun ⟨w, hw, hvw⟩ => by convert hw; exact Subtype.ext hvw.symm, fun hv => ⟨v, hv, rfl⟩⟩
  calc a * (q ^ 3 + q ^ 2 + q + 1 - P.card)
      = a * (Pt \ P).card := by rw [Finset.card_sdiff_of_subset hP_sub, hPt_card]
    _ = ∑ _x ∈ Pt \ P, a := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ Pt \ P, (Pl.filter fun H => x ≤ H).card := Finset.sum_le_sum hmx_ge
    _ ≤ ∑ x ∈ Pt, (Pl.filter fun H => x ≤ H).card :=
          Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
    _ = ∑ H ∈ Pl, (Pt.filter fun x => x ≤ H).card := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ _H ∈ Pl, (q ^ 2 + q + 1) := Finset.sum_congr rfl hH_pts
    _ = Pl.card * (q ^ 2 + q + 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- Pure-`ℕ` arithmetic contradiction closing the primal-dual `PG(3, q)` first-moment inequality. -/
private lemma pg3q_arith_contradiction {q g l : ℕ} (hq2 : 2 ≤ q)
    (hsum : g + l = q ^ 2 + q - 1)
    (hprimal : ((l + q) / q) * (q ^ 3 + q ^ 2 + q + 1 - g) ≤ l * (q ^ 2 + q + 1))
    (hdual : ((g + q) / q) * (q ^ 3 + q ^ 2 + q + 1 - l) ≤ g * (q ^ 2 + q + 1)) :
    False := by
  set a := (l + q) / q
  set b := (g + q) / q
  have hqa_le : q * a ≤ l + q := Nat.mul_div_le (l + q) q
  have hqb_le : q * b ≤ g + q := Nat.mul_div_le (g + q) q
  have hqa_ge : l + 1 ≤ q * a := by
    have hdm := Nat.div_add_mod (l + q) q
    have hmod : (l + q) % q < q := Nat.mod_lt _ (by omega)
    dsimp only [a]; omega
  have hqb_ge : g + 1 ≤ q * b := by
    have hdm := Nat.div_add_mod (g + q) q
    have hmod : (g + q) % q < q := Nat.mod_lt _ (by omega)
    dsimp only [b]; omega
  have hq2q_pos : 1 ≤ q ^ 2 + q := by nlinarith
  have hab_ge : q + 2 ≤ a + b := by
    have h1 : q * (q + 1) < q * (a + b) := by
      have hmul : q * (a + b) = q * a + q * b := mul_add q a b
      have hsum' : g + l + 1 = q ^ 2 + q := by omega
      have : q * (q + 1) = q ^ 2 + q := by ring
      omega
    have : q + 1 < a + b := lt_of_mul_lt_mul_left h1 (by omega)
    omega
  have hg_le : g ≤ q ^ 3 + q ^ 2 + q + 1 := by
    have : q ^ 2 + q ≤ q ^ 3 + q ^ 2 + q + 1 := by nlinarith
    omega
  have hl_le : l ≤ q ^ 3 + q ^ 2 + q + 1 := by
    have : q ^ 2 + q ≤ q ^ 3 + q ^ 2 + q + 1 := by nlinarith
    omega
  have hprimalZ : (a : ℤ) * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1 - (g : ℤ)) ≤
      (l : ℤ) * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by
    have h := (Nat.cast_le (α := ℤ)).mpr hprimal
    rw [Nat.cast_mul, Nat.cast_sub hg_le] at h
    push_cast at h; exact h
  have hdualZ : (b : ℤ) * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1 - (l : ℤ)) ≤
      (g : ℤ) * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by
    have h := (Nat.cast_le (α := ℤ)).mpr hdual
    rw [Nat.cast_mul, Nat.cast_sub hl_le] at h
    push_cast at h; exact h
  have hsumZ : (g : ℤ) + (l : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) - 1 := by
    have h := (Nat.cast_inj (R := ℤ)).mpr hsum
    rw [Nat.cast_add, Nat.cast_sub hq2q_pos] at h; push_cast at h; exact h
  have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
  have habZ : (q : ℤ) + 2 ≤ (a : ℤ) + (b : ℤ) := by exact_mod_cast hab_ge
  have hqaZ : (q : ℤ) * (a : ℤ) ≤ (l : ℤ) + (q : ℤ) := by exact_mod_cast hqa_le
  have hqbZ : (q : ℤ) * (b : ℤ) ≤ (g : ℤ) + (q : ℤ) := by exact_mod_cast hqb_le
  have hcomb : (q : ℤ) * ((a : ℤ) + (b : ℤ)) * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1) ≤
      (q : ℤ) * ((g : ℤ) + (l : ℤ)) * ((q : ℤ) ^ 2 + (q : ℤ) + 1) +
      ((q : ℤ) * (a : ℤ)) * (g : ℤ) + ((q : ℤ) * (b : ℤ)) * (l : ℤ) := by
    have hq0 : (0 : ℤ) ≤ (q : ℤ) := by positivity
    have hp := mul_le_mul_of_nonneg_left hprimalZ hq0
    have hd := mul_le_mul_of_nonneg_left hdualZ hq0
    linarith
  have hstep2 : (q : ℤ) * ((q : ℤ) + 2) * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1) ≤
      (q : ℤ) * ((g : ℤ) + (l : ℤ)) * ((q : ℤ) ^ 2 + (q : ℤ) + 1) +
      ((l : ℤ) + (q : ℤ)) * (g : ℤ) + ((g : ℤ) + (q : ℤ)) * (l : ℤ) := by
    have h1 : (q : ℤ) * ((q : ℤ) + 2) * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1) ≤
        (q : ℤ) * ((a : ℤ) + (b : ℤ)) * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1) := by
      have hpos : (0 : ℤ) ≤ (q : ℤ) * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1) := by positivity
      have hm := mul_le_mul_of_nonneg_right habZ hpos
      linarith
    have h2 : ((q : ℤ) * (a : ℤ)) * (g : ℤ) ≤ ((l : ℤ) + (q : ℤ)) * (g : ℤ) :=
      mul_le_mul_of_nonneg_right hqaZ (Int.natCast_nonneg g)
    have h3 : ((q : ℤ) * (b : ℤ)) * (l : ℤ) ≤ ((g : ℤ) + (q : ℤ)) * (l : ℤ) :=
      mul_le_mul_of_nonneg_right hqbZ (Int.natCast_nonneg l)
    linarith
  have h4gl : 4 * (g : ℤ) * (l : ℤ) ≤ ((g : ℤ) + (l : ℤ)) ^ 2 := by
    have hsq : (0 : ℤ) ≤ ((g : ℤ) - (l : ℤ)) ^ 2 := sq_nonneg _
    linarith
  have hstep3 : 2 * ((q : ℤ) * ((q : ℤ) + 2) * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1)) ≤
      2 * ((q : ℤ) * ((g : ℤ) + (l : ℤ)) * ((q : ℤ) ^ 2 + (q : ℤ) + 1)) +
      ((g : ℤ) + (l : ℤ)) ^ 2 + 2 * (q : ℤ) * ((g : ℤ) + (l : ℤ)) := by
    linarith [hstep2, h4gl]
  rw [hsumZ] at hstep3
  have hident :
      2 * ((q : ℤ) * ((q : ℤ) + 2) * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1)) -
      (2 * ((q : ℤ) * ((q : ℤ) ^ 2 + (q : ℤ) - 1) * ((q : ℤ) ^ 2 + (q : ℤ) + 1)) +
      ((q : ℤ) ^ 2 + (q : ℤ) - 1) ^ 2 + 2 * (q : ℤ) * ((q : ℤ) ^ 2 + (q : ℤ) - 1)) =
      (q : ℤ) ^ 4 + 5 * (q : ℤ) ^ 2 + 10 * (q : ℤ) - 1 := by ring
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := by positivity
  have hq2' : (0 : ℤ) ≤ (q : ℤ) ^ 2 := by positivity
  linarith

/-- **`[ADVANCE B2.4 — SHARP PG(3, q) LINE-COVER LOWER BOUND ≥ q² + q OVER EVERY FINITE FIELD 𝔽_q]`:**
Covering all lines of `PG(3, q)` by `g` point-stars and `ℓ` plane-stars requires **`g + ℓ ≥ q² + q`**!
(Proved by primal-dual first moments via `vecPerp4` polarity + quadratic completion in `ℤ`.) -/
theorem pg3q_line_cover_lb {K : Type*} [Field K] [Fintype K]
    (P Pl : Finset (Submodule K (Fin 4 → K)))
    (hP_dim : ∀ p ∈ P, finrank K p = 1)
    (hPl_dim : ∀ H ∈ Pl, finrank K H = 3)
    (hcov : ∀ L : Submodule K (Fin 4 → K), finrank K L = 2 →
      (∃ p ∈ P, p ≤ L) ∨ (∃ H ∈ Pl, L ≤ H)) :
    Fintype.card K ^ 2 + Fintype.card K ≤ P.card + Pl.card := by
  classical
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  by_contra hlt; push Not at hlt
  have hle : P.card + Pl.card ≤ q ^ 2 + q - 1 := by omega
  -- Pad `P` with extra distinct 1-dim subspaces so `P'.card + Pl.card = q² + q - 1`.
  let Pt := Finset.univ.filter fun p : Submodule K (Fin 4 → K) => finrank K p = 1
  have hPt_card : Pt.card = q ^ 3 + q ^ 2 + q + 1 :=
    card_submodules_dim_one_of_finrank_4 (by simp)
  have hP_sub : P ⊆ Pt := fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_dim p hp⟩
  have hdiff_ge : (q ^ 2 + q - 1) - (P.card + Pl.card) ≤ (Pt \ P).card := by
    rw [Finset.card_sdiff_of_subset hP_sub, hPt_card]
    have : q ^ 2 + q ≤ q ^ 3 + q ^ 2 + q + 1 := by nlinarith
    omega
  obtain ⟨P_extra, hP_extra_sub, hP_extra_card⟩ := Finset.exists_subset_card_eq hdiff_ge
  let P' := P ∪ P_extra
  have hdisj : Disjoint P P_extra :=
    Finset.disjoint_left.mpr fun p hp hpe => (Finset.mem_sdiff.mp (hP_extra_sub hpe)).2 hp
  have hP'_dim : ∀ p ∈ P', finrank K p = 1 := fun p hp => by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hP_dim p hp
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hP_extra_sub hp)).1).2
  have hP'_cov : ∀ L : Submodule K (Fin 4 → K), finrank K L = 2 →
      (∃ p ∈ P', p ≤ L) ∨ (∃ H ∈ Pl, L ≤ H) := fun L hL => by
    rcases hcov L hL with ⟨p, hp, hpL⟩ | hPl
    · exact Or.inl ⟨p, Finset.mem_union_left _ hp, hpL⟩
    · exact Or.inr hPl
  have hsum : P'.card + Pl.card = q ^ 2 + q - 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hP_extra_card]; omega
  -- Primal first moment on `(P', Pl)`:
  have hprimal := pg3q_primal_first_moment P' Pl hP'_dim hPl_dim hP'_cov hsum
  -- Dual first moment on `(Pl⊥, P'⊥)` via `vecPerp4`!
  let Pld := Pl.image vecPerp4
  let Pd := P'.image vecPerp4
  have hinj_perp : Function.Injective (vecPerp4 (K := K)) :=
    Function.LeftInverse.injective vecPerp4_vecPerp4
  have hPld_card : Pld.card = Pl.card := Finset.card_image_of_injective Pl hinj_perp
  have hPd_card : Pd.card = P'.card := Finset.card_image_of_injective P' hinj_perp
  have hPld_dim : ∀ p ∈ Pld, finrank K p = 1 := fun p hp => by
    rcases Finset.mem_image.mp hp with ⟨H, hH, rfl⟩
    have := finrank_add_vecPerp4 H; have := hPl_dim H hH; omega
  have hPd_dim : ∀ H ∈ Pd, finrank K H = 3 := fun H hH => by
    rcases Finset.mem_image.mp hH with ⟨p, hp, rfl⟩
    have := finrank_add_vecPerp4 p; have := hP'_dim p hp; omega
  have hdual_cov : ∀ L : Submodule K (Fin 4 → K), finrank K L = 2 →
      (∃ p ∈ Pld, p ≤ L) ∨ (∃ H ∈ Pd, L ≤ H) := fun L hL => by
    have hLd_dim : finrank K (vecPerp4 L) = 2 := by have := finrank_add_vecPerp4 L; omega
    rcases hP'_cov (vecPerp4 L) hLd_dim with ⟨p, hp, hpL⟩ | ⟨H, hH, hLH⟩
    · refine Or.inr ⟨vecPerp4 p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
      rw [← vecPerp4_vecPerp4 L]
      exact (vecPerp4_le_vecPerp4_iff p (vecPerp4 L)).mpr hpL
    · refine Or.inl ⟨vecPerp4 H, Finset.mem_image.mpr ⟨H, hH, rfl⟩, ?_⟩
      have := (vecPerp4_le_vecPerp4_iff (vecPerp4 L) H).mpr hLH
      rwa [vecPerp4_vecPerp4] at this
  have hsum_dual : Pld.card + Pd.card = q ^ 2 + q - 1 := by rw [hPld_card, hPd_card]; omega
  have hdual := pg3q_primal_first_moment Pld Pd hPld_dim hPd_dim hdual_cov hsum_dual
  rw [hPld_card, hPd_card] at hdual
  exact pg3q_arith_contradiction hq2 hsum hprimal hdual

/-- Elementary 12-line obstruction: every alternating bilinear form on a `3`-dimensional space is degenerate! -/
private lemma alternating_dim3_degenerate {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W]
    (hdim : finrank K W = 3)
    (B : W →ₗ[K] W →ₗ[K] K) (halt : ∀ v : W, B v v = 0) :
    ∃ v : W, v ≠ 0 ∧ ∀ w : W, B v w = 0 := by
  let e : Module.Basis (Fin 3) K W := (Module.finBasis K W).reindex (finCongr hdim)
  have hskew : ∀ u v : W, B v u = -B u v := fun u v => by
    have h := halt (u + v)
    rw [map_add B, LinearMap.add_apply, map_add, map_add, halt u, halt v] at h
    linear_combination h
  by_cases hall0 : B (e 1) (e 2) = 0 ∧ B (e 0) (e 2) = 0 ∧ B (e 0) (e 1) = 0
  · refine ⟨e 0, e.ne_zero 0, fun w => ?_⟩
    rw [← e.sum_repr w, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    fin_cases i <;> dsimp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    · rw [halt, mul_zero]
    · rw [hall0.2.2, mul_zero]
    · rw [hall0.2.1, mul_zero]
  · let v : W := B (e 1) (e 2) • e 0 - B (e 0) (e 2) • e 1 + B (e 0) (e 1) • e 2
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hcomb : ∑ i : Fin 3, ![B (e 1) (e 2), -B (e 0) (e 2), B (e 0) (e 1)] i • e i = 0 := by
        rw [Fin.sum_univ_three]
        simpa [v, sub_eq_add_neg, neg_smul] using hv0
      have h0 := Fintype.linearIndependent_iff.mp e.linearIndependent _ hcomb
      exact hall0 ⟨by simpa using h0 0, by simpa using h0 1, by simpa using h0 2⟩
    refine ⟨v, hv_ne, fun w => ?_⟩
    rw [← e.sum_repr w, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    suffices B v (e i) = 0 by rw [this, mul_zero]
    dsimp only [v]
    rw [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply,
      map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    fin_cases i <;> dsimp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    · rw [halt (e 0), hskew (e 0) (e 1), hskew (e 0) (e 2)]; ring
    · rw [halt (e 1), hskew (e 1) (e 2)]; ring
    · rw [halt (e 2)]; ring

/-- Self-contained `b = 3`, `|K| = 2` lower bound (`6 ≤ I.card`) for arbitrary affine-sheet covers
of `Q_3⁻¹(0)`. -/
private lemma hyperbolic_b3_card2_fiber0_cover_lb {K : Type*} [Field K] [Fintype K]
    (hK2 : Fintype.card K = 2)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 3 → K) × (Fin 3 → K))
    (W : ι → Submodule K ((Fin 3 → K) × (Fin 3 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 3 (z α + w) = 0)
    (hcover : ∀ p : (Fin 3 → K) × (Fin 3 → K),
      hyperbolicQ K 3 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    6 ≤ I.card := by
  classical
  let F0 := Finset.univ.filter fun p : (Fin 3 → K) × (Fin 3 → K) => hyperbolicQ K 3 p = 0
  have hF0_card : F0.card = 36 := by
    have h := hyperbolic_fiber0_card_general (K := K) (b := 3) (by omega)
    rw [hK2] at h; norm_num at h; exact h
  let S : ι → Finset ((Fin 3 → K) × (Fin 3 → K)) :=
    fun α => Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α)
  have hS_sub : ∀ α ∈ I, S α ⊆ F0 := fun α hα p hp => by
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ p, ?_⟩
    rw [← add_sub_cancel (z α) p]; exact hin α hα _ hp.2
  have hS_card : ∀ α, (S α).card = 2 ^ finrank K (W α) := fun α => by
    have heq : S α = Finset.univ.image (fun w : W α => z α + w.1) := by
      ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hp => ⟨⟨p - z α, hp⟩, add_sub_cancel (z α) p⟩,
        fun ⟨w, hw⟩ => by change p - z α ∈ W α; rw [← hw]; simp [w.2]⟩
    rw [heq, Finset.card_image_of_injective _ (fun w₁ w₂ h => Subtype.ext (add_left_cancel h)),
      Finset.card_univ, Module.card_eq_pow_finrank (K := K) (V := W α), hK2]
  have hdim_le : ∀ α ∈ I, finrank K (W α) ≤ 3 := fun α hα =>
    (hyperbolic_const_sheet_totally_isotropic (z α) (W α) 0 (hin α hα)).2
  have hcov_sub : F0 ⊆ I.biUnion S := fun p hp => by
    obtain ⟨α, hα, hmem⟩ := hcover p (Finset.mem_filter.mp hp).2
    exact Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hmem⟩⟩
  by_contra hlt; push Not at hlt
  have hI_eq : I.card = 5 := by
    by_contra hne
    have hsum : F0.card ≤ I.card * 8 :=
      calc F0.card ≤ (I.biUnion S).card := Finset.card_le_card hcov_sub
        _ ≤ ∑ α ∈ I, (S α).card := Finset.card_biUnion_le
        _ ≤ ∑ _α ∈ I, 8 := Finset.sum_le_sum fun α hα => by
            rw [hS_card α]; exact Nat.pow_le_pow_right (by omega) (hdim_le α hα)
        _ = I.card * 8 := by simp
    omega
  -- Show EVERY `α ∈ I` has `finrank K (W α) = 3` (if one has `≤ 2`, sum `≤ 4 + 32 = 36`, and 2 dim-3 sheets overlap!).
  have hall3 : ∀ α ∈ I, finrank K (W α) = 3 := by
    intro α₀ hα₀
    by_contra hne3
    have hS0 : (S α₀).card ≤ 4 := by
      rw [hS_card α₀]
      exact Nat.pow_le_pow_right (by omega) (show finrank K (W α₀) ≤ 2 by have := hdim_le α₀ hα₀; omega)
    by_cases hex : ∃ α₁ ∈ I.erase α₀, finrank K (W α₁) ≤ 2
    · obtain ⟨α₁, hα₁, hd1⟩ := hex
      have hS1 : (S α₁).card ≤ 4 := by rw [hS_card α₁]; exact Nat.pow_le_pow_right (by omega) hd1
      have hsum : F0.card ≤ ∑ α ∈ I, (S α).card :=
        le_trans (Finset.card_le_card hcov_sub) Finset.card_biUnion_le
      rw [← Finset.add_sum_erase _ _ hα₀, ← Finset.add_sum_erase _ _ hα₁] at hsum
      have hrest : ∑ α ∈ (I.erase α₀).erase α₁, (S α).card ≤ 24 := by
        calc _ ≤ ∑ _α ∈ (I.erase α₀).erase α₁, 8 := Finset.sum_le_sum fun α hα => by
                rw [hS_card α]
                exact Nat.pow_le_pow_right (by omega)
                  (hdim_le α (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hα)))
          _ = ((I.erase α₀).erase α₁).card * 8 := by simp
          _ = 24 := by rw [Finset.card_erase_of_mem hα₁, Finset.card_erase_of_mem hα₀, hI_eq]
      omega
    · push Not at hex
      obtain ⟨α₁, hα₁⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hα₀, hI_eq]; omega : 0 < (I.erase α₀).card)
      obtain ⟨α₂, hα₂⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hα₁, Finset.card_erase_of_mem hα₀, hI_eq]; omega :
        0 < ((I.erase α₀).erase α₁).card)
      have hα₁I := Finset.mem_of_mem_erase hα₁
      have hα₂I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hα₂)
      have hd1 : finrank K (W α₁) = 3 := le_antisymm (hdim_le α₁ hα₁I) (by have := hex α₁ hα₁; omega)
      have hd2 : finrank K (W α₂) = 3 := le_antisymm (hdim_le α₂ hα₂I) (by have := hex α₂ (Finset.mem_of_mem_erase hα₂); omega)
      obtain ⟨p₀, hp1, hp2⟩ := hyperbolic_dim_b_sheets_nonempty_inter_general
        (z α₁) (z α₂) (W α₁) (W α₂) hd1 hd2 (hin α₁ hα₁I) (hin α₂ hα₂I)
      have hsum_ub : ∑ α ∈ I, (S α).card ≤ 36 := by
        rw [← Finset.add_sum_erase _ _ hα₀]
        have hrest : ∑ α ∈ I.erase α₀, (S α).card ≤ 32 := by
          calc _ ≤ ∑ _α ∈ I.erase α₀, 8 := Finset.sum_le_sum fun α hα => by
                  rw [hS_card α]; exact Nat.pow_le_pow_right (by omega) (hdim_le α (Finset.mem_of_mem_erase hα))
            _ = (I.erase α₀).card * 8 := by simp
            _ = 32 := by rw [Finset.card_erase_of_mem hα₀, hI_eq]
        omega
      -- `p₀` is counted twice, so `(I.biUnion S).card + 1 ≤ ∑ (S α).card ≤ 36`, contradicting `F0.card = 36`!
      let m := fun p => (I.filter fun α => p ∈ S α).card
      have hsum_m : ∑ p ∈ I.biUnion S, m p = ∑ α ∈ I, (S α).card := by
        simp only [m, Finset.card_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [← Finset.card_filter]; congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun h => h.2, fun h => ⟨⟨α, hα, h⟩, h⟩⟩
      have hp₀_mem : p₀ ∈ I.biUnion S :=
        Finset.mem_biUnion.mpr ⟨α₁, hα₁I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩⟩
      have hmp0 : 2 ≤ m p₀ := by
        have hsub2 : ({α₁, α₂} : Finset ι) ⊆ I.filter fun α => p₀ ∈ S α := by
          intro α hα; rcases Finset.mem_insert.mp hα with rfl | hα
          · exact Finset.mem_filter.mpr ⟨hα₁I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩⟩
          · rw [Finset.mem_singleton.mp hα]
            exact Finset.mem_filter.mpr ⟨hα₂I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩⟩
        calc 2 = ({α₁, α₂} : Finset ι).card := (Finset.card_pair (Finset.ne_of_mem_erase hα₂).symm).symm
          _ ≤ m p₀ := Finset.card_le_card hsub2
      have hstrict : (I.biUnion S).card + 1 ≤ ∑ p ∈ I.biUnion S, m p := by
        rw [← Finset.add_sum_erase _ _ hp₀_mem]
        have hrest : ((I.biUnion S).erase p₀).card ≤ ∑ p ∈ (I.biUnion S).erase p₀, m p := by
          calc _ = ∑ _p ∈ (I.biUnion S).erase p₀, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun p hp => by
                obtain ⟨α, hα, hpα⟩ := Finset.mem_biUnion.mp (Finset.mem_of_mem_erase hp)
                exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hpα⟩⟩
        have := Finset.card_erase_of_mem hp₀_mem
        have := Finset.card_pos.mpr ⟨p₀, hp₀_mem⟩
        omega
      have := Finset.card_le_card hcov_sub
      omega
  -- Overlap budget = `40 - 36 = 4`: forces unique star point `z₀` with pairwise disjoint `W α`!
  let m := fun p => (I.filter fun α => p ∈ S α).card
  let d := fun p => m p - 1
  have hm1 : ∀ p ∈ F0, 1 ≤ m p := fun p hp => by
    obtain ⟨α, hα, hpα⟩ := hcover p (Finset.mem_filter.mp hp).2
    exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpα⟩⟩⟩
  have hsum_m : ∑ p ∈ F0, m p = 40 := by
    simp only [m, Finset.card_filter]; rw [Finset.sum_comm]
    have hcongr : ∀ α ∈ I, (∑ p ∈ F0, if p ∈ S α then 1 else 0) = 8 := fun α hα => by
      rw [← Finset.card_filter]
      have : F0.filter (fun p => p ∈ S α) = S α := by
        ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hp => hS_sub α hα hp
      rw [this, hS_card α, hall3 α hα]; norm_num
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hI_eq]
  have hsum_d : ∑ p ∈ F0, d p = 4 := by
    have hadd : (∑ p ∈ F0, d p) + F0.card = ∑ p ∈ F0, m p := by
      calc _ = ∑ p ∈ F0, (d p + 1) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ = _ := Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hm1 p hp)
    omega
  have hpairs : 20 ≤ ∑ p ∈ F0, m p * (m p - 1) := by
    have h1 : 20 ≤ ∑ α ∈ I, ∑ β ∈ I.erase α, (S α ∩ S β).card := by
      have hle : ∑ α ∈ I, ∑ β ∈ I.erase α, 1 ≤ ∑ α ∈ I, ∑ β ∈ I.erase α, (S α ∩ S β).card :=
        Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => by
          have hβI := Finset.mem_of_mem_erase hβ
          obtain ⟨p, hp1, hp2⟩ := hyperbolic_dim_b_sheets_nonempty_inter_general
            (z α) (z β) (W α) (W β) (hall3 α hα) (hall3 β hβI) (hin α hα) (hin β hβI)
          exact Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩⟩⟩
      have hlhs : ∑ α ∈ I, ∑ _β ∈ I.erase α, 1 = 20 := by
        have hc : ∀ α ∈ I, (∑ _β ∈ I.erase α, 1) = 4 := fun α hα => by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hα, hI_eq]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, hI_eq]
      omega
    have h2 : ∑ α ∈ I, ∑ β ∈ I.erase α, (S α ∩ S β).card = ∑ p ∈ F0, m p * (m p - 1) := by
      have hr : ∀ α ∈ I, ∀ β ∈ I.erase α,
          (S α ∩ S β).card = ∑ p ∈ F0, if p ∈ S α ∧ p ∈ S β then 1 else 0 := fun α hα β _ => by
        rw [← Finset.card_filter]; congr 1; ext p; simp only [Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun h => ⟨hS_sub α hα h.1, h⟩, fun h => h.2⟩
      calc ∑ α ∈ I, ∑ β ∈ I.erase α, (S α ∩ S β).card
          = ∑ α ∈ I, ∑ β ∈ I.erase α, ∑ p ∈ F0, if p ∈ S α ∧ p ∈ S β then 1 else 0 :=
              Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => hr α hα β hβ
        _ = ∑ α ∈ I, ∑ p ∈ F0, ∑ β ∈ I.erase α, if p ∈ S α ∧ p ∈ S β then 1 else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p ∈ F0, ∑ α ∈ I, ∑ β ∈ I.erase α, if p ∈ S α ∧ p ∈ S β then 1 else 0 := Finset.sum_comm
        _ = ∑ p ∈ F0, m p * (m p - 1) := Finset.sum_congr rfl fun p _ => by
              have hin' : ∀ α ∈ I, (∑ β ∈ I.erase α, if p ∈ S α ∧ p ∈ S β then 1 else 0) =
                  if p ∈ S α then m p - 1 else 0 := fun α hα => by
                by_cases hpα : p ∈ S α
                · simp only [hpα, true_and, ↓reduceIte, ← Finset.card_filter]
                  have : (I.erase α).filter (fun β => p ∈ S β) = (I.filter fun β => p ∈ S β).erase α := by
                    ext β; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
                  rw [this, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hα, hpα⟩)]
                · simp [hpα]
              rw [Finset.sum_congr rfl hin', ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    omega
  have hdsq : 16 ≤ ∑ p ∈ F0, d p * d p := by
    have hsplit : ∑ p ∈ F0, m p * (m p - 1) = (∑ p ∈ F0, d p * d p) + ∑ p ∈ F0, d p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p hp => by
        have h := (Nat.sub_add_cancel (hm1 p hp)).symm
        change m p * d p = d p * d p + d p; rw [h]; ring
    omega
  have hsq : (∑ p ∈ F0, d p) * (∑ p ∈ F0, d p) =
      (∑ p ∈ F0, d p * d p) + ∑ p ∈ F0, ∑ p' ∈ F0.erase p, d p * d p' := by
    rw [Finset.sum_mul]
    have hs : ∀ p ∈ F0, d p * (∑ p' ∈ F0, d p') = d p * d p + ∑ p' ∈ F0.erase p, d p * d p' :=
      fun p hp => by rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hp]
    rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib]
  have hcross0 : ∑ p ∈ F0, ∑ p' ∈ F0.erase p, d p * d p' = 0 := by rw [hsum_d] at hsq; omega
  obtain ⟨z₀, hz₀_F0, hdz₀_ne⟩ : ∃ z₀ ∈ F0, d z₀ ≠ 0 := by
    by_contra hall; push Not at hall; have := Finset.sum_eq_zero hall; omega
  have hd_other : ∀ p ∈ F0, p ≠ z₀ → d p = 0 := fun p hpF hpne => by
    have h1 := (Finset.sum_eq_zero_iff.mp hcross0) z₀ hz₀_F0
    have h2 := (Finset.sum_eq_zero_iff.mp h1) p (Finset.mem_erase.mpr ⟨hpne, hpF⟩)
    exact (mul_eq_zero.mp h2).resolve_left hdz₀_ne
  have hmz₀ : m z₀ = I.card := by
    have hrest : ∑ p ∈ F0.erase z₀, d p = 0 :=
      Finset.sum_eq_zero fun p hp => hd_other p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
    rw [← Finset.add_sum_erase _ _ hz₀_F0, hrest, add_zero] at hsum_d
    have := hm1 z₀ hz₀_F0
    have hdz : m z₀ - 1 = 4 := hsum_d
    omega
  have hz₀_all : ∀ α ∈ I, z₀ ∈ S α := by
    have heq : I.filter (fun α => z₀ ∈ S α) = I :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ I) (le_of_eq hmz₀.symm)
    intro α hα; rw [← heq] at hα; exact (Finset.mem_filter.mp hα).2
  have hQz₀ : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 3 (z₀ + w) = 0 := fun α hα w hw => by
    have h1 : z₀ - z α ∈ W α := (Finset.mem_filter.mp (hz₀_all α hα)).2
    have hrew : z₀ + w = z α + ((z₀ - z α) + w) := by abel
    rw [hrew]; exact hin α hα _ ((W α).add_mem h1 hw)
  have hdisjW : ∀ α ∈ I, ∀ β ∈ I, α ≠ β → W α ⊓ W β = ⊥ := fun α hα β hβ hne => by
    rw [Submodule.eq_bot_iff]; intro w ⟨hwα, hwβ⟩; by_contra hw0
    let p := z₀ + w
    have hp_ne : p ≠ z₀ := fun h => hw0 (add_left_cancel (show z₀ + w = z₀ + 0 by simpa [p] using h))
    have hp_F0 : p ∈ F0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQz₀ α hα w hwα⟩
    have hp_S : ∀ γ ∈ I, w ∈ W γ → p ∈ S γ := fun γ hγ hwγ => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (z₀ + w) - z γ ∈ W γ
      have h1 : z₀ - z γ ∈ W γ := (Finset.mem_filter.mp (hz₀_all γ hγ)).2
      rw [show (z₀ + w) - z γ = (z₀ - z γ) + w by abel]; exact (W γ).add_mem h1 hwγ
    have hmp2 : 2 ≤ m p := by
      have hsub2 : ({α, β} : Finset ι) ⊆ I.filter fun γ => p ∈ S γ := by
        intro γ hγ; rcases Finset.mem_insert.mp hγ with hγα | hγ
        · rw [hγα]; exact Finset.mem_filter.mpr ⟨hα, hp_S α hα hwα⟩
        · rw [Finset.mem_singleton.mp hγ]; exact Finset.mem_filter.mpr ⟨hβ, hp_S β hβ hwβ⟩
      calc 2 = ({α, β} : Finset ι).card := (Finset.card_pair hne).symm
        _ ≤ m p := Finset.card_le_card hsub2
    have hdp0 := hd_other p hp_F0 hp_ne
    dsimp only [d] at hdp0; omega
  -- Pick 3 distinct sheets `α₁, α₂, α₃ ∈ I` and contradict `alternating_dim3_degenerate`!
  obtain ⟨α₁, hα₁⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  obtain ⟨α₂, hα₂'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hα₁, hI_eq]; omega : 0 < (I.erase α₁).card)
  obtain ⟨α₃, hα₃'⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hα₂', Finset.card_erase_of_mem hα₁, hI_eq]; omega :
    0 < ((I.erase α₁).erase α₂).card)
  have hα₂ := Finset.mem_of_mem_erase hα₂'
  have hα₃ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hα₃')
  let W₁ := W α₁; let W₂ := W α₂; let W₃ := W α₃
  have h12 : W₁ ⊓ W₂ = ⊥ := hdisjW α₁ hα₁ α₂ hα₂ (Finset.ne_of_mem_erase hα₂').symm
  have h13 : W₁ ⊓ W₃ = ⊥ := hdisjW α₁ hα₁ α₃ hα₃ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα₃')).symm
  have h23 : W₂ ⊓ W₃ = ⊥ := hdisjW α₂ hα₂ α₃ hα₃ (Finset.ne_of_mem_erase hα₃').symm
  have hd1 := hall3 α₁ hα₁; have hd2 := hall3 α₂ hα₂; have hd3 := hall3 α₃ hα₃
  have hiso1 := (hyperbolic_const_sheet_totally_isotropic z₀ W₁ 0 (hQz₀ α₁ hα₁)).1
  have hsup12 : W₁ ⊔ W₂ = ⊤ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [h12, finrank_bot, add_zero, hd1, hd2] at h
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_prod, Module.finrank_fin_fun]; omega)
  let addMap : (W₁ × W₂) →ₗ[K] ((Fin 3 → K) × (Fin 3 → K)) :=
    { toFun := fun uv => uv.1.1 + uv.2.1
      map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add] }
  have hadd_inj : Function.Injective addMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ huv
    have hsum0 : u + v = 0 := huv
    have hu_eq : u = -v := eq_neg_of_add_eq_zero_left hsum0
    have hu0 : u = 0 := by
      have : u ∈ W₁ ⊓ W₂ := ⟨hu, hu_eq ▸ W₂.neg_mem hv⟩
      rwa [h12, Submodule.mem_bot] at this
    have hv0 : v = 0 := by rw [hu0, zero_add] at hsum0; exact hsum0
    ext <;> simp [hu0, hv0]
  have hadd_surj : Function.Surjective addMap := fun z => by
    have hz : z ∈ W₁ ⊔ W₂ := by rw [hsup12]; trivial
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  let eSplit := (LinearEquiv.ofBijective addMap ⟨hadd_inj, hadd_surj⟩).symm
  have heSplit : ∀ z, (eSplit z).1.1 + (eSplit z).2.1 = z :=
    (LinearEquiv.ofBijective addMap ⟨hadd_inj, hadd_surj⟩).apply_symm_apply
  let p₂ : W₃ →ₗ[K] W₂ := (LinearMap.snd K W₁ W₂).comp (eSplit.toLinearMap.comp W₃.subtype)
  have hp₂_inj : Function.Injective p₂ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hp0
    have hv2 : (eSplit v).2.1 = 0 := congrArg Subtype.val hp0
    have hv1 : (eSplit v).1.1 = v := by have := heSplit v; rw [hv2, add_zero] at this; exact this
    have hv_inf : v ∈ W₁ ⊓ W₃ := ⟨hv1 ▸ (eSplit v).1.2, hv⟩
    rw [h13, Submodule.mem_bot] at hv_inf; exact Subtype.ext hv_inf
  have hp₂_surj : Function.Surjective p₂ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hd3, hd2])).mp hp₂_inj
  let e32 : W₂ ≃ₗ[K] W₃ := (LinearEquiv.ofBijective p₂ ⟨hp₂_inj, hp₂_surj⟩).symm
  let M : W₂ →ₗ[K] W₁ := (LinearMap.fst K W₁ W₂).comp (eSplit.toLinearMap.comp (W₃.subtype.comp e32.toLinearMap))
  have hM_sum : ∀ v : W₂, (M v).1 + v.1 = (e32 v).1 := fun v => by
    have h2 : (eSplit (e32 v).1).2 = v := (LinearEquiv.ofBijective p₂ ⟨hp₂_inj, hp₂_surj⟩).apply_symm_apply v
    calc (M v).1 + v.1 = (eSplit (e32 v).1).1.1 + (eSplit (e32 v).1).2.1 := by rw [h2]; rfl
      _ = (e32 v).1 := heSplit (e32 v).1
  let B : W₂ →ₗ[K] W₂ →ₗ[K] K :=
    { toFun := fun v₁ => (hyperbolicPolar K 3 (M v₁).1).comp W₂.subtype
      map_add' := fun v₁ v₂ => by
        apply LinearMap.ext; intro w
        change hyperbolicPolar K 3 (M (v₁ + v₂)).1 w.1 =
          hyperbolicPolar K 3 (M v₁).1 w.1 + hyperbolicPolar K 3 (M v₂).1 w.1
        rw [map_add, Submodule.coe_add, map_add, LinearMap.add_apply]
      map_smul' := fun c v => by
        apply LinearMap.ext; intro w
        change hyperbolicPolar K 3 (M (c • v)).1 w.1 = c * hyperbolicPolar K 3 (M v).1 w.1
        rw [map_smul, SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] }
  have hQz0_0 : hyperbolicQ K 3 z₀ = 0 := by simpa using hQz₀ α₁ hα₁ 0 W₁.zero_mem
  have hB_alt : ∀ v : W₂, B v v = 0 := fun v => by
    change hyperbolicPolar K 3 (M v).1 v.1 = 0
    have h1 := hQz₀ α₁ hα₁ (M v).1 (M v).2
    have h2 := hQz₀ α₂ hα₂ v.1 v.2
    have h3 := hQz₀ α₃ hα₃ ((M v).1 + v.1) (by rw [hM_sum v]; exact (e32 v).2)
    rw [hyperbolicQ_add, hQz0_0, zero_add] at h1 h2
    rw [hyperbolicQ_add, hQz0_0, zero_add, map_add, hyperbolicQ_add] at h3
    linear_combination h3 - h1 - h2
  obtain ⟨v₁, hv₁_ne, hv₁_rad⟩ := alternating_dim3_degenerate hd2 B hB_alt
  have hM_zero : (M v₁).1 = 0 := hyperbolicPolar_nondegen (M v₁).1 fun z => by
    have h2 : hyperbolicPolar K 3 (M v₁).1 (eSplit z).2.1 = 0 := hv₁_rad (eSplit z).2
    rw [← heSplit z, map_add, hiso1 (M v₁).2 _ (eSplit z).1.2, h2, add_zero]
  have hv₁_in3 : v₁.1 ∈ W₃ := by have h := hM_sum v₁; rw [hM_zero, zero_add] at h; rw [h]; exact (e32 v₁).2
  have hv₁_bot : v₁.1 ∈ W₂ ⊓ W₃ := ⟨v₁.2, hv₁_in3⟩
  rw [h23, Submodule.mem_bot] at hv₁_bot
  exact hv₁_ne (Subtype.ext hv₁_bot)

/-- **`[HEADLINE B2.1 — EXACT LOWER BOUND q² + q FOR Q_3⁻¹(0) OVER EVERY FINITE FIELD 𝔽_q]`:**
Over **EVERY** finite field `K` (`q = |K|`), ANY cover of `Q_3⁻¹(0) ⊆ K³ × K³` by affine sheets
contained in `Q_3⁻¹(0)` has size **AT LEAST `q² + q`** (`6` at `q = 2`, `12` at `q = 3`,
`20` at `q = 4`, `30` at `q = 5`, …)! -/
theorem hyperbolic_b3_fiber0_cover_lb_general {K : Type*} [Field K] [Fintype K]
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 3 → K) × (Fin 3 → K))
    (W : ι → Submodule K ((Fin 3 → K) × (Fin 3 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 3 (z α + w) = 0)
    (hcover : ∀ p : (Fin 3 → K) × (Fin 3 → K),
      hyperbolicQ K 3 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    Fintype.card K ^ 2 + Fintype.card K ≤ I.card := by
  classical
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  by_cases hq_eq2 : Fintype.card K = 2
  · rw [hq_eq2]
    exact hyperbolic_b3_card2_fiber0_cover_lb hq_eq2 I z W hin hcover
  · -- `|K| ≥ 3`: lift every affine sheet to a linear 3-subspace, classify by Klein dichotomy, apply `pg3q_line_cover_lb`!
    have hK3 : ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 := by
      have hcard : 2 < Fintype.card K := by omega
      have hne : (Finset.univ \ ({0, 1} : Finset K)).Nonempty := by
        refine Finset.card_pos.mp ?_
        have hsub : ({0, 1} : Finset K) ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ]
        have : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨lam, hlam⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hlam
      exact ⟨lam, fun h => hlam.2 (Or.inl h), fun h => hlam.2 (Or.inr h)⟩
    -- Lift each `α ∈ I` to a linear 3-subspace `W' α` containing `z α + W α`, and tag as Point or Plane!
    have hlift : ∀ α : I, ∃ (W' : Submodule K ((Fin 3 → K) × (Fin 3 → K))),
        finrank K W' = 3 ∧ (∀ p ∈ affineSheetSet (z α.1) (W α.1), p ∈ W') ∧
        (∀ w ∈ W', hyperbolicQ K 3 w = 0) :=
      fun α => hyperbolic_affine_sheet_lifts_to_linear hK3 (z α.1) (W α.1) (hin α.1 α.2)
    choose W' hW'_dim hW'_sub hW'_Q using hlift
    have htag : ∀ α : I,
        ∃ (tag : Submodule K (Fin 4 → K) ⊕ Submodule K (Fin 4 → K)),
          match tag with
          | Sum.inl p => finrank K p = 1 ∧
              ∀ u v : Fin 4 → K, plucker u v ∈ W' α → plucker u v ≠ 0 →
                p ≤ Submodule.span K ({u, v} : Set (Fin 4 → K))
          | Sum.inr H => finrank K H = 3 ∧
              ∀ u v : Fin 4 → K, plucker u v ∈ W' α → plucker u v ≠ 0 →
                Submodule.span K ({u, v} : Set (Fin 4 → K)) ≤ H := fun α => by
      rcases klein_max_isotropic_dichotomy (W' α) (hW'_dim α) (hW'_Q α) with ⟨p, hp⟩ | ⟨H, hH⟩
      · exact ⟨Sum.inl p, hp⟩
      · exact ⟨Sum.inr H, hH⟩
    choose tag htag using htag
    let I_pts := Finset.univ.filter fun α : I => (tag α).isLeft
    let I_pls := Finset.univ.filter fun α : I => !(tag α).isLeft
    let P : Finset (Submodule K (Fin 4 → K)) :=
      I_pts.image fun α => match tag α with | Sum.inl p => p | Sum.inr _ => ⊥
    let Pl : Finset (Submodule K (Fin 4 → K)) :=
      I_pls.image fun α => match tag α with | Sum.inl _ => ⊥ | Sum.inr H => H
    have hP_dim : ∀ p ∈ P, finrank K p = 1 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨α, hα, rfl⟩
      have hL : (tag α).isLeft = true := (Finset.mem_filter.mp hα).2
      have ht := htag α
      cases h : tag α with
      | inl p₀ => rw [h] at ht; exact ht.1
      | inr H₀ => rw [h] at hL; simp at hL
    have hPl_dim : ∀ H ∈ Pl, finrank K H = 3 := by
      intro H hH
      rcases Finset.mem_image.mp hH with ⟨α, hα, rfl⟩
      have hR : (!(tag α).isLeft) = true := (Finset.mem_filter.mp hα).2
      have ht := htag α
      cases h : tag α with
      | inl p₀ => rw [h] at hR; simp at hR
      | inr H₀ => rw [h] at ht; exact ht.1
    have hcov_lines : ∀ L : Submodule K (Fin 4 → K), finrank K L = 2 →
        (∃ p ∈ P, p ≤ L) ∨ (∃ H ∈ Pl, L ≤ H) := by
      intro L hLdim
      let bL : Module.Basis (Fin 2) K L := (Module.finBasis K L).reindex (finCongr hLdim)
      let u := (bL 0).1; let v := (bL 1).1
      have hspanL : Submodule.span K ({u, v} : Set (Fin 4 → K)) = L := by
        apply le_antisymm
        · exact Submodule.span_le.mpr (by rintro w (rfl | rfl); exact (bL 0).2; exact (bL 1).2)
        · intro w hw
          have hrep := bL.sum_repr ⟨w, hw⟩
          have hw' : w = bL.repr ⟨w, hw⟩ 0 • u + bL.repr ⟨w, hw⟩ 1 • v := by
            have := congrArg Subtype.val hrep
            rw [Fin.sum_univ_two, Submodule.coe_add] at this; exact this.symm
          rw [hw']
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hp_ne : plucker u v ≠ 0 :=
        (plucker_ne_zero_iff_finrank_span_eq_two u v).mpr (hspanL.symm ▸ hLdim)
      obtain ⟨α, hαI, hmem⟩ := hcover (plucker u v) (hyperbolicQ_plucker u v)
      have hmem' : plucker u v ∈ W' ⟨α, hαI⟩ := hW'_sub ⟨α, hαI⟩ _ hmem
      have ht := htag ⟨α, hαI⟩
      cases h : tag ⟨α, hαI⟩ with
      | inl p₀ =>
        rw [h] at ht
        left
        refine ⟨p₀, Finset.mem_image.mpr ⟨⟨α, hαI⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩, by simp [h]⟩, ?_⟩
        rw [← hspanL]; exact ht.2 u v hmem' hp_ne
      | inr H₀ =>
        rw [h] at ht
        right
        refine ⟨H₀, Finset.mem_image.mpr ⟨⟨α, hαI⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩, by simp [h]⟩, ?_⟩
        rw [← hspanL]; exact ht.2 u v hmem' hp_ne
    have hlb := pg3q_line_cover_lb P Pl hP_dim hPl_dim hcov_lines
    have hcard_le : P.card + Pl.card ≤ I.card := by
      have h1 : P.card ≤ I_pts.card := Finset.card_image_le
      have h2 : Pl.card ≤ I_pls.card := Finset.card_image_le
      have hsum_I : I_pts.card + I_pls.card = I.card := by
        have hdisj : Disjoint I_pts I_pls := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
        have hun : I_pts ∪ I_pls = Finset.univ := by
          ext α; simp only [I_pts, I_pls, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases (tag α).isLeft <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_coe]
      omega
    omega

/-- **`[HEADLINE B2.2 — COMPLETE EXACT CLASSIFICATION: cover(Q_3⁻¹(0), 𝔽_q) = q² + q FOR EVERY 𝔽_q]`:**
Over **EVERY** finite field `K` (`q = |K|`), the minimum affine-sheet cover size of `Q_3⁻¹(0) ⊆ K³ × K³`
is **EXACTLY `q² + q`** (`6` over `𝔽₂`, `12` over `𝔽₃`, `20` over `𝔽₄`, `30` over `𝔽₅`, …)! -/
theorem hyperbolic_b3_exact_cover_general (K : Type*) [Field K] [Fintype K] :
    (∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin 3 → K) × (Fin 3 → K))
      (W : ι → Submodule K ((Fin 3 → K) × (Fin 3 → K))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 3 (z α + w) = 0) →
      (∀ p : (Fin 3 → K) × (Fin 3 → K), hyperbolicQ K 3 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      Fintype.card K ^ 2 + Fintype.card K ≤ I.card) ∧
    (∃ (WOf : Fin (Fintype.card K ^ 2 + Fintype.card K) → Submodule K ((Fin 3 → K) × (Fin 3 → K))),
      (∀ α, finrank K (WOf α) = 3) ∧
      (∀ α, ∀ w ∈ WOf α, hyperbolicQ K 3 w = 0) ∧
      (∀ z : (Fin 3 → K) × (Fin 3 → K), hyperbolicQ K 3 z = 0 → ∃ α, z ∈ WOf α)) := by
  refine ⟨fun I z W hin hcov => hyperbolic_b3_fiber0_cover_lb_general I z W hin hcov, ?_⟩
  obtain ⟨WOf, _, _, _, _, hdim, hQ, hcov⟩ := hyperbolic_b3_fiber0_cover_ub_general K
  exact ⟨WOf, hdim, hQ, hcov⟩

/-! ### 2.3 Unified Spread-Extension Recursion, Universal `𝔽_q` Odd-`b` Covers, & Asymptotically Optimal `(1 + O(2^{-k})) · 2^{2k}` `𝔽₂` Covers -/

/-- Every finite field `K` admits a finite field extension `F / K` of arbitrary degree `m ≥ 1`
(realized concretely as the splitting field of `X^(|K|^m) - X` over `K`). -/
private lemma exists_finite_field_extension_finrank.{u} {K : Type u} [Field K] [Fintype K]
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (F : Type u) (_ : Field F) (_ : Fintype F) (_ : Algebra K F),
      finrank K F = m := by
  classical
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqm : 2 ≤ q ^ m := by
    calc 2 ≤ q := hq2
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
  let f : Polynomial K := Polynomial.X ^ (q ^ m) - Polynomial.X
  let F := f.SplittingField
  have _ : FiniteDimensional K F := Polynomial.IsSplittingField.finiteDimensional F f
  have _ : Finite F := Module.finite_of_finite K
  let _ : Fintype F := Fintype.ofFinite F
  refine ⟨F, inferInstance, inferInstance, inferInstance, ?_⟩
  obtain ⟨p, hp_char⟩ := CharP.exists K
  have _ : CharP K p := hp_char
  obtain ⟨n, hp_prime, hq_eq⟩ := FiniteField.card K p
  have _ : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have _ : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have hq_eq' : q = p ^ (n : ℕ) := hq_eq
  have hqm_pow : q ^ m = p ^ ((n : ℕ) * m) := by rw [hq_eq', ← pow_mul]
  have hf_deg : f.natDegree = q ^ m := by
    have hlt : (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ (q ^ m) : Polynomial K).natDegree := by
      simp; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hf_monic : f.Monic := by
    have hlt : (Polynomial.X : Polynomial K).degree < (Polynomial.X ^ (q ^ m) : Polynomial K).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_X]; exact_mod_cast (by omega : 1 < q ^ m)
    exact (Polynomial.monic_X_pow (q ^ m)).sub_of_left hlt
  have hq_cast0 : ((q ^ m : ℕ) : K) = 0 := by
    rw [hqm_pow, Nat.cast_pow]
    have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
    rw [hp0, zero_pow (by have := n.2; positivity)]
  have hf_deriv : Polynomial.derivative f = -1 := by
    dsimp only [f]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      hq_cast0, map_zero, zero_mul, zero_sub]
  have hf_sep : f.Separable := by
    rw [Polynomial.Separable, hf_deriv]
    exact ⟨0, -1, by ring⟩
  have hfF_map_sep : (f.map (algebraMap K F)).Separable := hf_sep.map
  have hfF_splits : (f.map (algebraMap K F)).Splits := Polynomial.SplittingField.splits f
  have hroots_nodup : (f.map (algebraMap K F)).roots.Nodup := Polynomial.nodup_roots hfF_map_sep
  have hroots_card : (f.map (algebraMap K F)).roots.card = q ^ m := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hfF_splits,
      Polynomial.natDegree_map_eq_of_injective (algebraMap K F).injective, hf_deg]
  let S : Subalgebra K F :=
    { carrier := { x : F | x ^ (q ^ m) = x }
      mul_mem' := fun {a b} ha hb => by change (a * b) ^ (q ^ m) = a * b; rw [mul_pow, ha, hb]
      one_mem' := by change (1 : F) ^ (q ^ m) = 1; exact one_pow _
      add_mem' := fun {a b} ha hb => by
        change (a + b) ^ (q ^ m) = a + b
        rw [hqm_pow, add_pow_char_pow, ← hqm_pow, ha, hb]
      zero_mem' := by change (0 : F) ^ (q ^ m) = 0; exact zero_pow (by omega)
      algebraMap_mem' := fun c => by
        change (algebraMap K F c) ^ (q ^ m) = algebraMap K F c
        rw [← map_pow]
        congr 1
        have hpow : ∀ k : ℕ, c ^ (q ^ k) = c := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
        exact hpow m }
  have hrootSet_le : f.rootSet F ⊆ (S : Set F) := by
    intro x hx
    rw [Polynomial.mem_rootSet_of_ne hf_monic.ne_zero] at hx
    have hx' : x ^ (q ^ m) - x = 0 := by simpa [f, Polynomial.aeval_def] using hx
    exact sub_eq_zero.mp hx'
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← Polynomial.IsSplittingField.adjoin_rootSet F f]
    exact Algebra.adjoin_le hrootSet_le
  have hall_roots : (f.map (algebraMap K F)).roots.toFinset = Finset.univ := by
    ext x
    simp only [Multiset.mem_toFinset, Finset.mem_univ, iff_true]
    rw [Polynomial.mem_roots (hf_monic.map (algebraMap K F)).ne_zero, Polynomial.IsRoot]
    have hxS : x ∈ S := by rw [hS_top]; trivial
    have hx_eq : x ^ (q ^ m) = x := hxS
    simp [f, hx_eq]
  have hcardF : Fintype.card F = q ^ m := by
    rw [← Finset.card_univ, ← hall_roots, Multiset.toFinset_card_of_nodup hroots_nodup, hroots_card]
  have hcard_dim : Fintype.card F = q ^ finrank K F :=
    Module.card_eq_pow_finrank (K := K) (V := F)
  have hpow_eq : q ^ finrank K F = q ^ m := hcard_dim.symm.trans hcardF
  exact Nat.pow_right_injective (by omega : 2 ≤ q) hpow_eq

/-- Standard-form hyperbolic isometry: any disjoint pair `W_A ⊓ W_B = ⊥` of `m`-dimensional
totally singular subspaces of `Q_m⁻¹(0)` is transported to `{y = 0}` and `{x = 0}` by a
hyperbolic linear equivalence `Φ` preserving `Q_m`. -/
private lemma hyperbolic_disjoint_pair_to_coord {K : Type*} [Field K] {m : ℕ}
    (W_A W_B : Submodule K ((Fin m → K) × (Fin m → K)))
    (hdA : finrank K W_A = m) (hdB : finrank K W_B = m)
    (hQA : ∀ w ∈ W_A, hyperbolicQ K m w = 0) (hQB : ∀ w ∈ W_B, hyperbolicQ K m w = 0)
    (hdisj : W_A ⊓ W_B = ⊥) :
    ∃ Φ : ((Fin m → K) × (Fin m → K)) ≃ₗ[K] ((Fin m → K) × (Fin m → K)),
      (∀ z, hyperbolicQ K m (Φ z) = hyperbolicQ K m z) ∧
      (∀ z, z ∈ W_A ↔ (Φ z).2 = 0) ∧
      (∀ z, z ∈ W_B ↔ (Φ z).1 = 0) := by
  classical
  have hisoA : W_A ≤ hypPerp W_A := (hyperbolic_const_sheet_totally_isotropic 0 W_A 0
    (fun w hw => by simpa using hQA w hw)).1
  have hisoB : W_B ≤ hypPerp W_B := (hyperbolic_const_sheet_totally_isotropic 0 W_B 0
    (fun w hw => by simpa using hQB w hw)).1
  have hsup : W_A ⊔ W_B = ⊤ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W_A W_B
    rw [hdisj, finrank_bot, add_zero, hdA, hdB] at h
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_prod, Module.finrank_fin_fun]; omega)
  let addMap : (W_A × W_B) →ₗ[K] ((Fin m → K) × (Fin m → K)) :=
    { toFun := fun uv => uv.1.1 + uv.2.1
      map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add] }
  have hadd_inj : Function.Injective addMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ huv
    have hsum0 : u + v = 0 := huv
    have hu_eq : u = -v := eq_neg_of_add_eq_zero_left hsum0
    have hu0 : u = 0 := by
      have : u ∈ W_A ⊓ W_B := ⟨hu, hu_eq ▸ W_B.neg_mem hv⟩
      rwa [hdisj, Submodule.mem_bot] at this
    have hv0 : v = 0 := by rw [hu0, zero_add] at hsum0; exact hsum0
    ext <;> simp [hu0, hv0]
  have hadd_surj : Function.Surjective addMap := fun z => by
    have hz : z ∈ W_A ⊔ W_B := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  let eSplit : ((Fin m → K) × (Fin m → K)) ≃ₗ[K] (W_A × W_B) :=
    (LinearEquiv.ofBijective addMap ⟨hadd_inj, hadd_surj⟩).symm
  have heSplit : ∀ z, (eSplit z).1.1 + (eSplit z).2.1 = z :=
    (LinearEquiv.ofBijective addMap ⟨hadd_inj, hadd_surj⟩).apply_symm_apply
  let bA : Module.Basis (Fin m) K W_A := (Module.finBasis K W_A).reindex (finCongr hdA)
  -- Nondegenerate polar pairing `ψ : W_B →ₗ (Fin m → K)`, `v ↦ (i ↦ ω (bA i) v)`.
  let ψ : W_B →ₗ[K] (Fin m → K) :=
    { toFun := fun v i => hyperbolicPolar K m (bA i).1 v.1
      map_add' := fun _ _ => funext fun i => by simp [map_add]
      map_smul' := fun c _ => funext fun i => by simp [map_smul] }
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hvA : ∀ u ∈ W_A, hyperbolicPolar K m u v.1 = 0 := by
      intro u hu
      have hrep := (bA.sum_repr ⟨u, hu⟩).symm
      have hu' : u = ∑ i : Fin m, bA.repr ⟨u, hu⟩ i • (bA i).1 := by
        have := congrArg Subtype.val hrep; rw [Submodule.coe_sum] at this; exact this
      rw [hu', map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hi := congrFun hv i
      change hyperbolicPolar K m (bA i).1 v.1 = 0 at hi
      rw [hi, mul_zero]
    have hv_all : ∀ z, hyperbolicPolar K m v.1 z = 0 := fun z => by
      rw [← heSplit z, map_add, hyperbolicPolar_symm v.1 (eSplit z).1.1,
        hvA _ (eSplit z).1.2, hisoB v.2 _ (eSplit z).2.2, add_zero]
    exact Subtype.ext (hyperbolicPolar_nondegen v.1 hv_all)
  have hψ_surj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdB, Module.finrank_fin_fun])).mp hψ_inj
  let eB : W_B ≃ₗ[K] (Fin m → K) := LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  let Φ : ((Fin m → K) × (Fin m → K)) ≃ₗ[K] ((Fin m → K) × (Fin m → K)) :=
    eSplit.trans (LinearEquiv.prodCongr bA.equivFun eB)
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro z
    set u := (eSplit z).1
    set v := (eSplit z).2
    have hzu : z = u.1 + v.1 := (heSplit z).symm
    rw [hzu, hyperbolicQ_add, hQA u.1 u.2, hQB v.1 v.2, zero_add, add_zero]
    -- Show `hyperbolicQ (Φ (u + v)) = hyperbolicPolar u v`!
    have hΦ1 : (Φ (u.1 + v.1)).1 = bA.equivFun u := by
      change (bA.equivFun (eSplit (u.1 + v.1)).1) = bA.equivFun u
      congr 1; exact congrArg Prod.fst (eSplit.apply_symm_apply (u, v))
    have hΦ2 : (Φ (u.1 + v.1)).2 = eB v := by
      change (eB (eSplit (u.1 + v.1)).2) = eB v
      congr 1; exact congrArg Prod.snd (eSplit.apply_symm_apply (u, v))
    change dotProduct (Φ (u.1 + v.1)).1 (Φ (u.1 + v.1)).2 = hyperbolicPolar K m u.1 v.1
    rw [hΦ1, hΦ2]
    have hu' : u.1 = ∑ i : Fin m, bA.equivFun u i • (bA i).1 := by
      have := congrArg Subtype.val (bA.sum_repr u).symm
      rw [Submodule.coe_sum] at this; exact this
    conv_rhs => rw [hu', map_sum, LinearMap.sum_apply]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl
  · intro z
    constructor
    · intro hz
      have hsp : eSplit z = (⟨z, hz⟩, 0) :=
        eSplit.symm.injective (by rw [eSplit.symm_apply_apply]; change z = z + 0; rw [add_zero])
      change eB (eSplit z).2 = 0
      rw [hsp, map_zero]
    · intro h0
      have hv0 : (eSplit z).2 = 0 := eB.injective (by simpa [Φ] using h0)
      have hz_eq : z = (eSplit z).1.1 := by have := heSplit z; rw [hv0, ZeroMemClass.coe_zero, add_zero] at this; exact this.symm
      rw [hz_eq]; exact (eSplit z).1.2
  · intro z
    constructor
    · intro hz
      have hsp : eSplit z = (0, ⟨z, hz⟩) :=
        eSplit.symm.injective (by rw [eSplit.symm_apply_apply]; change z = 0 + z; rw [zero_add])
      change bA.equivFun (eSplit z).1 = 0
      rw [hsp, map_zero]
    · intro h0
      have hu0 : (eSplit z).1 = 0 := bA.equivFun.injective (by simpa [Φ] using h0)
      have hz_eq : z = (eSplit z).2.1 := by have := heSplit z; rw [hu0, ZeroMemClass.coe_zero, zero_add] at this; exact this.symm
      rw [hz_eq]; exact (eSplit z).2.2

/-- **`[HEADLINE B2.3 — UNIFIED ARBITRARY-𝔽_q SPREAD-EXTENSION RECURSION Q_m → Q_{r+m}]`:**
Over **EVERY** finite field `K` (`q = |K|`), given:
- `2 ≤ r ≤ m`, `3 ≤ N`,
- an `r`-dimensional `K`-space `E` with a symmetric nondegenerate bilinear form `β` and a spread
  of `q^{r - 1}` alternating maps `M : A → (E →ₗ E)` (`M α₀ = 0`, `M α₁` injective, covering `y⊥`
  for every `y ≠ 0`),
- a linear `m`-subspace cover of `Q_m⁻¹(0)` of size `N` containing two disjoint sheets `W_A ⊓ W_B = ⊥`,
there exists a linear `(r + m)`-subspace cover of `Q_{r+m}⁻¹(0)` of exact size
**`q^{r + m - 1} + N - 2`** that STILL contains two disjoint `(r + m)`-subspaces! -/
theorem hyperbolic_spread_extension_step {K : Type*} [Field K] [Fintype K]
    {r m N : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) (hN : 3 ≤ N)
    {E : Type*} [AddCommGroup E] [Module K E] [Fintype E]
    (hdimE : finrank K E = r)
    (β : E →ₗ[K] E →ₗ[K] K)
    (hβ_symm : ∀ x y : E, β x y = β y x)
    (hβ_nd : ∀ x : E, (∀ y : E, β x y = 0) → x = 0)
    {A : Type*} [Fintype A] (hcardA : Fintype.card A = Fintype.card K ^ (r - 1))
    (α₀ α₁ : A) (hα₀₁ : α₀ ≠ α₁)
    (M : A → (E →ₗ[K] E))
    (hM_alt : ∀ α (y : E), β (M α y) y = 0)
    (hM₀ : M α₀ = 0)
    (hM₁_inj : Function.Injective (M α₁))
    (hM_cov : ∀ x y : E, y ≠ 0 → β x y = 0 → ∃ α : A, M α y = x)
    (Wm : Fin N → Submodule K ((Fin m → K) × (Fin m → K)))
    (αA αB : Fin N) (hAB : αA ≠ αB) (hdisj : Wm αA ⊓ Wm αB = ⊥)
    (hWm_dim : ∀ i, finrank K (Wm i) = m)
    (hWm_Q : ∀ i, ∀ w ∈ Wm i, hyperbolicQ K m w = 0)
    (hWm_cov : ∀ z : (Fin m → K) × (Fin m → K), hyperbolicQ K m z = 0 → ∃ i, z ∈ Wm i) :
    ∃ (W : Fin (Fintype.card K ^ (r + m - 1) + N - 2) →
        Submodule K ((Fin (r + m) → K) × (Fin (r + m) → K)))
      (αA' αB' : Fin (Fintype.card K ^ (r + m - 1) + N - 2)),
      αA' ≠ αB' ∧ W αA' ⊓ W αB' = ⊥ ∧
      (∀ i, finrank K (W i) = r + m) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ K (r + m) w = 0) ∧
      (∀ z : (Fin (r + m) → K) × (Fin (r + m) → K), hyperbolicQ K (r + m) z = 0 → ∃ i, z ∈ W i) := by
  classical
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  -- Step 1: Transport `Wm` so that `Wm' αA = {y = 0}` and `Wm' αB = {x = 0}`!
  obtain ⟨Ψ, hΨ_Q, hΨ_A, hΨ_B⟩ := hyperbolic_disjoint_pair_to_coord (Wm αA) (Wm αB)
    (hWm_dim αA) (hWm_dim αB) (hWm_Q αA) (hWm_Q αB) hdisj
  let Wm' : Fin N → Submodule K ((Fin m → K) × (Fin m → K)) := fun i => (Wm i).map Ψ.toLinearMap
  have hWm'_dim : ∀ i, finrank K (Wm' i) = m := fun i => by
    rw [LinearEquiv.finrank_map_eq, hWm_dim i]
  have hWm'_Q : ∀ i, ∀ w ∈ Wm' i, hyperbolicQ K m w = 0 := fun i w hw => by
    rcases hw with ⟨u, hu, rfl⟩
    change hyperbolicQ K m (Ψ u) = 0
    rw [hΨ_Q]; exact hWm_Q i u hu
  have hWm'_cov : ∀ z, hyperbolicQ K m z = 0 → ∃ i, z ∈ Wm' i := fun z hz => by
    have hinv : hyperbolicQ K m (Ψ.symm z) = 0 := by rw [← hΨ_Q, Ψ.apply_symm_apply]; exact hz
    obtain ⟨i, hi⟩ := hWm_cov (Ψ.symm z) hinv
    exact ⟨i, ⟨Ψ.symm z, hi, Ψ.apply_symm_apply z⟩⟩
  have hWm'_A : ∀ z, z ∈ Wm' αA ↔ z.2 = 0 := fun z => by
    simp only [Wm', Submodule.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (hΨ_A u).mp hu
    · intro hz; refine ⟨Ψ.symm z, (hΨ_A (Ψ.symm z)).mpr (by simpa using hz), Ψ.apply_symm_apply z⟩
  have hWm'_B : ∀ z, z ∈ Wm' αB ↔ z.1 = 0 := fun z => by
    simp only [Wm', Submodule.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (hΨ_B u).mp hu
    · intro hz; refine ⟨Ψ.symm z, (hΨ_B (Ψ.symm z)).mpr (by simpa using hz), Ψ.apply_symm_apply z⟩
  -- Step 2: Construct degree-`m` finite field extension `F / K` with nondegenerate trace pairing `Tr(u * v)`!
  obtain ⟨F, _, _, _, hdimF⟩ := exists_finite_field_extension_finrank (K := K) (m := m) (by omega)
  have _ : FiniteDimensional K F := Module.finite_of_finrank_pos (by omega)
  let tr : F →ₗ[K] K := Algebra.trace K F
  have htr_nd : ∀ u : F, (∀ v : F, tr (u * v) = 0) → u = 0 := fun u hu =>
    (traceForm_nondegenerate K F).1 u hu
  have hcardF : Fintype.card F = q ^ m := by
    rw [Module.card_eq_pow_finrank (K := K) (V := F), hdimF]
  -- Build a hyperbolic isometry `Θm : (F × F) ≃ₗ[K] ((Fin m → K) × (Fin m → K))` with `Q_m (Θm (x', y')) = tr (x' * y')`!
  let trBil : F →ₗ[K] F →ₗ[K] K :=
    { toFun := fun u =>
        { toFun := fun v => tr (u * v)
          map_add' := fun v₁ v₂ => by simp [mul_add]
          map_smul' := fun c v => by simp }
      map_add' := fun u₁ u₂ => by apply LinearMap.ext; intro v; simp [add_mul]
      map_smul' := fun c u => by apply LinearMap.ext; intro v; simp }
  have htrBil_inj : Function.Injective trBil := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu; exact htr_nd u fun v => by simpa [trBil] using LinearMap.congr_fun hu v
  have htrBil_surj : Function.Surjective trBil :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_linearMap, Module.finrank_self, mul_one])).mp htrBil_inj
  let trEquiv : F ≃ₗ[K] (F →ₗ[K] K) := LinearEquiv.ofBijective trBil ⟨htrBil_inj, htrBil_surj⟩
  let bF : Module.Basis (Fin m) K F := (Module.finBasis K F).reindex (finCongr hdimF)
  let evalF : (Fin m → K) ≃ₗ[K] (F →ₗ[K] K) :=
    { toFun := fun y =>
        { toFun := fun u => dotProduct (bF.repr u) y
          map_add' := fun _ _ => by simp [add_dotProduct]
          map_smul' := fun _ _ => by simp [smul_dotProduct] }
      invFun := fun ψ i => ψ (bF i)
      left_inv := fun y => by ext i; simp [dotProduct, Finsupp.single_apply]
      right_inv := fun ψ => by
        apply LinearMap.ext; intro u
        have hu := (bF.sum_repr u).symm
        change ∑ i : Fin m, bF.repr u i * ψ (bF i) = ψ u
        conv_rhs => rw [hu, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul]
      map_add' := fun _ _ => by apply LinearMap.ext; intro u; simp [dotProduct_add]
      map_smul' := fun _ _ => by apply LinearMap.ext; intro u; simp [dotProduct_smul] }
  let ΘmL : F ≃ₗ[K] (Fin m → K) := bF.equivFun
  let ΘmR : F ≃ₗ[K] (Fin m → K) := trEquiv.trans evalF.symm
  let Θm : (F × F) ≃ₗ[K] ((Fin m → K) × (Fin m → K)) := LinearEquiv.prodCongr ΘmL ΘmR
  have hΘm_Q : ∀ p : F × F, hyperbolicQ K m (Θm p) = tr (p.1 * p.2) := fun ⟨u, v⟩ => by
    change dotProduct (bF.equivFun u) (evalF.symm (trEquiv v)) = tr (u * v)
    have h1 : evalF (evalF.symm (trEquiv v)) u = trEquiv v u :=
      LinearMap.congr_fun (evalF.apply_symm_apply (trEquiv v)) u
    have h2 : evalF (evalF.symm (trEquiv v)) u = dotProduct (bF.equivFun u) (evalF.symm (trEquiv v)) := rfl
    rw [← h2, h1]; change tr (v * u) = tr (u * v); rw [mul_comm]
  -- Similarly build a hyperbolic isometry `Φ : ((Fin (r + m) → K)²) ≃ₗ[K] ((E × F) × (E × F))`
  -- with `β (Φ z).1.1 (Φ z).2.1 + tr ((Φ z).1.2 * (Φ z).2.2) = hyperbolicQ K (r + m) z`!
  let EF := E × F
  let βEF : EF →ₗ[K] EF →ₗ[K] K :=
    { toFun := fun p₁ =>
        { toFun := fun p₂ => β p₁.1 p₂.1 + tr (p₁.2 * p₂.2)
          map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
            change β p₁.1 (a₁ + a₂) + tr (p₁.2 * (b₁ + b₂)) =
              (β p₁.1 a₁ + tr (p₁.2 * b₁)) + (β p₁.1 a₂ + tr (p₁.2 * b₂))
            rw [map_add, mul_add, map_add]; ring
          map_smul' := fun c ⟨a, b⟩ => by
            change β p₁.1 (c • a) + tr (p₁.2 * (c • b)) = c * (β p₁.1 a + tr (p₁.2 * b))
            rw [map_smul, mul_smul_comm, map_smul, smul_eq_mul, smul_eq_mul]; ring }
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
        apply LinearMap.ext; intro p₂
        change β (a₁ + a₂) p₂.1 + tr ((b₁ + b₂) * p₂.2) =
          (β a₁ p₂.1 + tr (b₁ * p₂.2)) + (β a₂ p₂.1 + tr (b₂ * p₂.2))
        rw [map_add, LinearMap.add_apply, add_mul, map_add]; ring
      map_smul' := fun c ⟨a, b⟩ => by
        apply LinearMap.ext; intro p₂
        change β (c • a) p₂.1 + tr ((c • b) * p₂.2) = c * (β a p₂.1 + tr (b * p₂.2))
        rw [map_smul, LinearMap.smul_apply, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul]; ring }
  have hβEF_symm : ∀ p₁ p₂ : EF, βEF p₁ p₂ = βEF p₂ p₁ := fun p₁ p₂ => by
    change β p₁.1 p₂.1 + tr (p₁.2 * p₂.2) = β p₂.1 p₁.1 + tr (p₂.2 * p₁.2)
    rw [hβ_symm, mul_comm]
  have hβEF_nd : ∀ p : EF, (∀ q : EF, βEF p q = 0) → p = 0 := fun ⟨e, u⟩ h => by
    have he : e = 0 := hβ_nd e fun y => by simpa [βEF] using h (y, 0)
    have hu : u = 0 := htr_nd u fun v => by simpa [βEF] using h (0, v)
    exact Prod.ext he hu
  have hdimEF : finrank K EF = r + m := by rw [Module.finrank_prod, hdimE, hdimF]
  have hβEF_inj : Function.Injective βEF := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp; exact hβEF_nd p fun q => by simpa using LinearMap.congr_fun hp q
  have hβEF_surj : Function.Surjective βEF :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_linearMap, Module.finrank_self, mul_one])).mp hβEF_inj
  let βEFEquiv : EF ≃ₗ[K] (EF →ₗ[K] K) := LinearEquiv.ofBijective βEF ⟨hβEF_inj, hβEF_surj⟩
  let bEF : Module.Basis (Fin (r + m)) K EF := (Module.finBasis K EF).reindex (finCongr hdimEF)
  let evalEF : (Fin (r + m) → K) ≃ₗ[K] (EF →ₗ[K] K) :=
    { toFun := fun y =>
        { toFun := fun p => dotProduct (bEF.repr p) y
          map_add' := fun _ _ => by simp [add_dotProduct]
          map_smul' := fun _ _ => by simp [smul_dotProduct] }
      invFun := fun ψ i => ψ (bEF i)
      left_inv := fun y => by ext i; simp [dotProduct, Finsupp.single_apply]
      right_inv := fun ψ => by
        apply LinearMap.ext; intro p
        have hp := (bEF.sum_repr p).symm
        change ∑ i : Fin (r + m), bEF.repr p i * ψ (bEF i) = ψ p
        conv_rhs => rw [hp, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul]
      map_add' := fun _ _ => by apply LinearMap.ext; intro p; simp [dotProduct_add]
      map_smul' := fun _ _ => by apply LinearMap.ext; intro p; simp [dotProduct_smul] }
  let Φ : ((Fin (r + m) → K) × (Fin (r + m) → K)) ≃ₗ[K] (EF × EF) :=
    LinearEquiv.prodCongr bEF.equivFun.symm (evalEF.trans βEFEquiv.symm)
  have hΦ_Q : ∀ z, βEF (Φ z).1 (Φ z).2 = hyperbolicQ K (r + m) z := fun ⟨x, y⟩ => by
    change βEF (bEF.equivFun.symm x) (βEFEquiv.symm (evalEF y)) = dotProduct x y
    rw [hβEF_symm]
    have h1 : βEF (βEFEquiv.symm (evalEF y)) (bEF.equivFun.symm x) = evalEF y (bEF.equivFun.symm x) :=
      LinearMap.congr_fun (βEFEquiv.apply_symm_apply (evalEF y)) _
    rw [h1]
    change dotProduct (bEF.repr (bEF.equivFun.symm x)) y = dotProduct x y
    have h2 : bEF.repr (bEF.equivFun.symm x) = x := by
      ext i; exact congrFun (bEF.equivFun.apply_symm_apply x) i
    rw [h2]
  -- Step 3: Build injective `Ω : E →ₗ[K] F` and its `β`/`Tr`-adjoint `Ωstar : F →ₗ[K] E`!
  let bE : Module.Basis (Fin r) K E := (Module.finBasis K E).reindex (finCongr hdimE)
  let Ω : E →ₗ[K] F := bE.constr K (fun i => bF ⟨i.1, lt_of_lt_of_le i.isLt hrm⟩)
  have hΩ_inj : Function.Injective Ω := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro e he
    have hsum : ∑ i : Fin r, bE.repr e i • bF ⟨i.1, lt_of_lt_of_le i.isLt hrm⟩ = 0 := by
      have h1 : Ω e = ∑ i : Fin r, bE.repr e i • bF ⟨i.1, lt_of_lt_of_le i.isLt hrm⟩ := by
        conv_lhs => rw [← bE.sum_repr e, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [Ω]
      exact h1.symm.trans he
    have h0 : ∀ i : Fin r, bE.repr e i = 0 := fun i => by
      let c : Fin m → K := fun j => if h : j.1 < r then bE.repr e ⟨j.1, h⟩ else 0
      have hcomb : ∑ j : Fin m, c j • bF j = 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin m => j.1 < r)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.1 < r), c j • bF j = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [c, (Finset.mem_filter.mp hj).2]
        rw [hzero, add_zero, ← hsum]
        symm
        refine Finset.sum_nbij (fun i : Fin r => (⟨i.1, lt_of_lt_of_le i.isLt hrm⟩ : Fin m))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => by simp [c, i.isLt])
      have hc := Fintype.linearIndependent_iff.mp bF.linearIndependent c hcomb ⟨i.1, lt_of_lt_of_le i.isLt hrm⟩
      simpa [c, i.isLt] using hc
    rw [← bE.sum_repr e]
    exact Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_smul]
  have hβ_inj : Function.Injective β := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro e he; exact hβ_nd e fun y => by simpa using LinearMap.congr_fun he y
  have hβ_surj : Function.Surjective β :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_linearMap, Module.finrank_self, mul_one])).mp hβ_inj
  let βEquiv : E ≃ₗ[K] (E →ₗ[K] K) := LinearEquiv.ofBijective β ⟨hβ_inj, hβ_surj⟩
  let Ωstar : F →ₗ[K] E :=
    { toFun := fun u => βEquiv.symm
        { toFun := fun y => tr (u * Ω y)
          map_add' := fun y₁ y₂ => by simp [mul_add]
          map_smul' := fun c y => by simp }
      map_add' := fun u₁ u₂ => βEquiv.injective (by
        rw [map_add, βEquiv.apply_symm_apply, βEquiv.apply_symm_apply, βEquiv.apply_symm_apply]
        apply LinearMap.ext; intro y
        change tr ((u₁ + u₂) * Ω y) = tr (u₁ * Ω y) + tr (u₂ * Ω y)
        rw [add_mul, map_add])
      map_smul' := fun c u => βEquiv.injective (by
        rw [map_smul, βEquiv.apply_symm_apply, βEquiv.apply_symm_apply]
        apply LinearMap.ext; intro y
        change tr ((c • u) * Ω y) = c * tr (u * Ω y)
        rw [smul_mul_assoc, map_smul, smul_eq_mul]) }
  have hΩ_adj : ∀ (u : F) (y : E), β (Ωstar u) y = tr (u * Ω y) := fun u y =>
    LinearMap.congr_fun (βEquiv.apply_symm_apply _) y
  have hΩstar_mul_surj : ∀ (a : F), a ≠ 0 → Function.Surjective (fun t : F => -(Ωstar (a * t))) := by
    intro a ha
    let φa : F →ₗ[K] E :=
      { toFun := fun t => -(Ωstar (a * t))
        map_add' := fun t₁ t₂ => by
          change -(Ωstar (a * (t₁ + t₂))) = -(Ωstar (a * t₁)) + -(Ωstar (a * t₂))
          rw [mul_add, map_add, neg_add]
        map_smul' := fun c t => by
          change -(Ωstar (a * (c • t))) = c • -(Ωstar (a * t))
          rw [mul_smul_comm, map_smul, smul_neg] }
    change Function.Surjective φa
    rw [← LinearMap.range_eq_top]
    by_contra hne_top
    have hlt : finrank K (LinearMap.range φa) < r := by
      have hle : finrank K (LinearMap.range φa) ≤ r := by rw [← hdimE]; exact Submodule.finrank_le _
      by_contra hge
      exact hne_top (Submodule.eq_top_of_finrank_eq (by rw [hdimE]; omega))
    -- Pick nonzero `y ∈ E` orthogonal to `range φa` under `β`!
    let ψ : E →ₗ[K] (LinearMap.range φa →ₗ[K] K) :=
      { toFun := fun y => (β y).comp (LinearMap.range φa).subtype
        map_add' := fun y₁ y₂ => by apply LinearMap.ext; intro v; simp
        map_smul' := fun c y => by apply LinearMap.ext; intro v; simp }
    have hker_pos : 0 < finrank K (LinearMap.ker ψ) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      have hrg_le : finrank K (LinearMap.range ψ) ≤ finrank K (LinearMap.range φa) := by
        have h := Submodule.finrank_le (LinearMap.range ψ)
        rwa [Module.finrank_linearMap, Module.finrank_self, mul_one] at h
      rw [hdimE] at hrn; omega
    have hker_ne : LinearMap.ker ψ ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨y, hy_ker, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have htr0 : ∀ t : F, tr ((a * Ω y) * t) = 0 := fun t => by
      have h := LinearMap.congr_fun hy_ker ⟨φa t, ⟨t, rfl⟩⟩
      change β y (-(Ωstar (a * t))) = 0 at h
      rw [map_neg, neg_eq_zero, hβ_symm, hΩ_adj] at h
      have hrew : (a * Ω y) * t = a * t * Ω y := by ring
      rw [hrew]; exact h
    have haΩ : a * Ω y = 0 := htr_nd (a * Ω y) htr0
    have hΩy : Ω y = 0 := (mul_eq_zero.mp haΩ).resolve_left ha
    exact hy_ne (hΩ_inj (by rw [hΩy, map_zero]))
  -- Step 4: Define the `((A \ {α₀}) × F) ⊕ F ⊕ (Fin N \ {αA, αB})` family of linear `(r+m)`-subspaces in `EF × EF`!
  let Anz := { α : A // α ≠ α₀ }
  let Rest := { i : Fin N // i ≠ αA ∧ i ≠ αB }
  let ι := (Anz × F) ⊕ (F ⊕ Rest)
  have hcardAnz : Fintype.card Anz = q ^ (r - 1) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcardA]
  have hcardRest : Fintype.card Rest = N - 2 := by
    have heq : (Finset.univ.filter fun i : Fin N => i ≠ αA ∧ i ≠ αB) =
        ((Finset.univ : Finset (Fin N)).erase αA).erase αB := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact and_comm
    rw [Fintype.card_subtype, heq,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hAB.symm, Finset.mem_univ αB⟩),
      Finset.card_erase_of_mem (Finset.mem_univ αA), Finset.card_univ, Fintype.card_fin]
    omega
  have hcardι : Fintype.card ι = q ^ (r + m - 1) + N - 2 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_sum, hcardAnz, hcardF, hcardRest]
    have h1 : 1 ≤ q ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
    have hmul : (q ^ (r - 1) - 1) * q ^ m + q ^ m = q ^ (r - 1) * q ^ m := by
      conv_rhs => rw [show q ^ (r - 1) = (q ^ (r - 1) - 1) + 1 by omega, add_mul, one_mul]
    have hpow : q ^ (r - 1) * q ^ m = q ^ (r + m - 1) := by
      rw [← pow_add]; congr 1; omega
    omega
  let eι : ι ≃ Fin (q ^ (r + m - 1) + N - 2) := Fintype.equivFinOfCardEq hcardι
  let subEF : ι → Submodule K (EF × EF)
    | Sum.inl (α, t) =>
        { carrier := { p | p.1.1 = -(Ωstar (p.1.2 * t)) + M α.1 p.2.1 ∧ p.2.2 = Ω p.2.1 * t }
          zero_mem' := by simp
          add_mem' := fun {p₁ p₂} h₁ h₂ => by
            refine ⟨?_, ?_⟩
            · change p₁.1.1 + p₂.1.1 = -(Ωstar ((p₁.1.2 + p₂.1.2) * t)) + M α.1 (p₁.2.1 + p₂.2.1)
              rw [h₁.1, h₂.1, add_mul, map_add, map_add, neg_add]; abel
            · change p₁.2.2 + p₂.2.2 = Ω (p₁.2.1 + p₂.2.1) * t
              rw [h₁.2, h₂.2, map_add, add_mul]
          smul_mem' := fun c {p} hp => by
            refine ⟨?_, ?_⟩
            · change c • p.1.1 = -(Ωstar ((c • p.1.2) * t)) + M α.1 (c • p.2.1)
              rw [hp.1, smul_mul_assoc, map_smul, map_smul, smul_add, smul_neg]
            · change c • p.2.2 = Ω (c • p.2.1) * t
              rw [hp.2, map_smul, smul_mul_assoc] }
    | Sum.inr (Sum.inl s) =>
        { carrier := { p | p.1.1 = -(Ωstar (p.2.2 * s)) ∧ p.1.2 = Ω p.2.1 * s }
          zero_mem' := by simp
          add_mem' := fun {p₁ p₂} h₁ h₂ => by
            refine ⟨?_, ?_⟩
            · change p₁.1.1 + p₂.1.1 = -(Ωstar ((p₁.2.2 + p₂.2.2) * s))
              rw [h₁.1, h₂.1, add_mul, map_add, neg_add]
            · change p₁.1.2 + p₂.1.2 = Ω (p₁.2.1 + p₂.2.1) * s
              rw [h₁.2, h₂.2, map_add, add_mul]
          smul_mem' := fun c {p} hp => by
            refine ⟨?_, ?_⟩
            · change c • p.1.1 = -(Ωstar ((c • p.2.2) * s))
              rw [hp.1, smul_mul_assoc, map_smul, smul_neg]
            · change c • p.1.2 = Ω (c • p.2.1) * s
              rw [hp.2, map_smul, smul_mul_assoc] }
    | Sum.inr (Sum.inr j) =>
        { carrier := { p | p.2.1 = 0 ∧ Θm (p.1.2, p.2.2) ∈ Wm' j.1 }
          zero_mem' := ⟨rfl, by
            change Θm ((0 : F), (0 : F)) ∈ Wm' j.1
            rw [show ((0 : F), (0 : F)) = (0 : F × F) from rfl, map_zero]
            exact (Wm' j.1).zero_mem⟩
          add_mem' := fun {p₁ p₂} h₁ h₂ => by
            refine ⟨?_, ?_⟩
            · change p₁.2.1 + p₂.2.1 = 0; rw [h₁.1, h₂.1, add_zero]
            · change Θm (p₁.1.2 + p₂.1.2, p₁.2.2 + p₂.2.2) ∈ Wm' j.1
              have : (p₁.1.2 + p₂.1.2, p₁.2.2 + p₂.2.2) = (p₁.1.2, p₁.2.2) + (p₂.1.2, p₂.2.2) := rfl
              rw [this, map_add]; exact (Wm' j.1).add_mem h₁.2 h₂.2
          smul_mem' := fun c {p} hp => by
            refine ⟨?_, ?_⟩
            · change c • p.2.1 = 0; rw [hp.1, smul_zero]
            · change Θm (c • p.1.2, c • p.2.2) ∈ Wm' j.1
              have : (c • p.1.2, c • p.2.2) = c • (p.1.2, p.2.2) := rfl
              rw [this, map_smul]; exact (Wm' j.1).smul_mem c hp.2 }
  let W : Fin (q ^ (r + m - 1) + N - 2) → Submodule K ((Fin (r + m) → K) × (Fin (r + m) → K)) :=
    fun idx => (subEF (eι.symm idx)).comap Φ.toLinearMap
  let idxA := eι (Sum.inl (⟨α₁, hα₀₁.symm⟩, 0))
  let idxB := eι (Sum.inr (Sum.inl 0))
  refine ⟨W, idxA, idxB, fun h => Sum.inl_ne_inr (eι.injective h), ?_, ?_, ?_, ?_⟩
  · -- Disjoint pair `G_{α₁, 0} ⊓ L_0 = ⊥`!
    rw [Submodule.eq_bot_iff]
    intro z ⟨hzA, hzB⟩
    simp only [W, idxA, idxB, Equiv.symm_apply_apply] at hzA hzB
    rcases hzA with ⟨hxH_A, hy'_A⟩
    rcases hzB with ⟨hxH_B, hx'_B⟩
    simp only [mul_zero, map_zero, neg_zero, zero_add] at hxH_A hy'_A hxH_B hx'_B
    have hM1y : M α₁ (Φ z).2.1 = 0 := hxH_A.symm.trans hxH_B
    have hyH0 : (Φ z).2.1 = 0 := hM₁_inj (by rw [hM1y, map_zero])
    have hΦ0 : Φ z = 0 := Prod.ext (Prod.ext hxH_B hx'_B) (Prod.ext hyH0 hy'_A)
    exact Φ.injective (by rw [hΦ0, map_zero])
  · -- Every sheet has `finrank = r + m`!
    intro idx
    have hcomap : finrank K (W idx) = finrank K (subEF (eι.symm idx)) := by
      have hmap : (W idx).map Φ.toLinearMap = subEF (eι.symm idx) := by
        ext v; simp only [Submodule.mem_map, W, Submodule.mem_comap]
        exact ⟨fun ⟨u, hu, hvu⟩ => hvu ▸ hu, fun hv => ⟨Φ.symm v, by simpa using hv, Φ.apply_symm_apply v⟩⟩
      rw [← hmap, LinearEquiv.finrank_map_eq]
    rw [hcomap]
    suffices ∀ γ : ι, finrank K (subEF γ) = r + m from this (eι.symm idx)
    intro γ
    rcases γ with ⟨α, t⟩ | s | j
    · let eqv : subEF (Sum.inl (α, t)) ≃ₗ[K] (F × E) :=
        { toFun := fun p => (p.1.1.2, p.1.2.1)
          invFun := fun xy => ⟨((-(Ωstar (xy.1 * t)) + M α.1 xy.2, xy.1), (xy.2, Ω xy.2 * t)), ⟨rfl, rfl⟩⟩
          left_inv := fun p => by
            rcases p with ⟨⟨⟨xH, x'⟩, ⟨yH, y'⟩⟩, hxH, hy'⟩
            exact Subtype.ext (Prod.ext (Prod.ext hxH.symm rfl) (Prod.ext rfl hy'.symm))
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [eqv.finrank_eq, Module.finrank_prod, hdimF, hdimE, add_comm]
    · let eqv : subEF (Sum.inr (Sum.inl s)) ≃ₗ[K] (E × F) :=
        { toFun := fun p => (p.1.2.1, p.1.2.2)
          invFun := fun xy => ⟨((-(Ωstar (xy.2 * s)), Ω xy.1 * s), (xy.1, xy.2)), ⟨rfl, rfl⟩⟩
          left_inv := fun p => by
            rcases p with ⟨⟨⟨xH, x'⟩, ⟨yH, y'⟩⟩, hxH, hx'⟩
            exact Subtype.ext (Prod.ext (Prod.ext hxH.symm hx'.symm) (Prod.ext rfl rfl))
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [eqv.finrank_eq, Module.finrank_prod, hdimE, hdimF]
    · let eqv : subEF (Sum.inr (Sum.inr j)) ≃ₗ[K] (E × Wm' j.1) :=
        { toFun := fun p => (p.1.1.1, ⟨Θm (p.1.1.2, p.1.2.2), p.2.2⟩)
          invFun := fun xw => ⟨((xw.1, (Θm.symm xw.2.1).1), (0, (Θm.symm xw.2.1).2)),
            ⟨rfl, by simp [Prod.mk.eta]⟩⟩
          left_inv := fun p => by
            rcases p with ⟨⟨⟨xH, x'⟩, ⟨yH, y'⟩⟩, hyH, hW⟩
            apply Subtype.ext; apply Prod.ext
            · apply Prod.ext
              · rfl
              · exact congrArg Prod.fst (Θm.symm_apply_apply (x', y'))
            · apply Prod.ext
              · exact hyH.symm
              · change (Θm.symm (Θm (x', y'))).2 = y'
                exact congrArg Prod.snd (Θm.symm_apply_apply (x', y'))
          right_inv := fun xw => by
            rcases xw with ⟨xH, ⟨w, hw⟩⟩
            apply Prod.ext
            · rfl
            · apply Subtype.ext
              change Θm ((Θm.symm w).1, (Θm.symm w).2) = w
              rw [Prod.mk.eta, Θm.apply_symm_apply]
          map_add' := fun p q => by
            apply Prod.ext
            · rfl
            · apply Subtype.ext
              change Θm (p.1.1.2 + q.1.1.2, p.1.2.2 + q.1.2.2) = Θm (p.1.1.2, p.1.2.2) + Θm (q.1.1.2, q.1.2.2)
              rw [← map_add]; rfl
          map_smul' := fun c p => by
            apply Prod.ext
            · rfl
            · apply Subtype.ext
              change Θm (c • p.1.1.2, c • p.1.2.2) = c • Θm (p.1.1.2, p.1.2.2)
              rw [← map_smul]; rfl }
      rw [eqv.finrank_eq, Module.finrank_prod, hdimE, hWm'_dim j.1]
  · -- Every sheet is totally singular (`Q_{r+m} = 0`)!
    intro idx w hw
    rw [← hΦ_Q w]
    change β (Φ w).1.1 (Φ w).2.1 + tr ((Φ w).1.2 * (Φ w).2.2) = 0
    have hw' : Φ w ∈ subEF (eι.symm idx) := hw
    generalize eι.symm idx = γ at hw'
    rcases γ with ⟨α, t⟩ | s | j
    · rcases hw' with ⟨hxH, hy'⟩
      rw [hxH, hy', map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply,
        hΩ_adj, hM_alt α.1, add_zero]
      have hrew : (Φ w).1.2 * (Ω (Φ w).2.1 * t) = (Φ w).1.2 * t * Ω (Φ w).2.1 := by ring
      rw [hrew, neg_add_cancel]
    · rcases hw' with ⟨hxH, hx'⟩
      rw [hxH, hx', map_neg, LinearMap.neg_apply, hΩ_adj]
      have hrew : Ω (Φ w).2.1 * s * (Φ w).2.2 = (Φ w).2.2 * s * Ω (Φ w).2.1 := by ring
      rw [hrew, neg_add_cancel]
    · rcases hw' with ⟨hyH, hW⟩
      rw [hyH, map_zero, zero_add, ← hΘm_Q ((Φ w).1.2, (Φ w).2.2)]
      exact hWm'_Q j.1 _ hW
  · -- 100% coverage of `Q_{r+m}⁻¹(0)`!
    intro z hQ
    rw [← hΦ_Q z] at hQ
    change β (Φ z).1.1 (Φ z).2.1 + tr ((Φ z).1.2 * (Φ z).2.2) = 0 at hQ
    suffices ∃ γ : ι, Φ z ∈ subEF γ by
      obtain ⟨γ, hγ⟩ := this
      exact ⟨eι γ, by simpa [W] using hγ⟩
    set xH := (Φ z).1.1; set x' := (Φ z).1.2; set yH := (Φ z).2.1; set y' := (Φ z).2.2
    by_cases hyH : yH ≠ 0
    · have hΩy : Ω yH ≠ 0 := fun h0 => hyH (hΩ_inj (by rw [h0, map_zero]))
      let t : F := (Ω yH)⁻¹ * y'
      let s : F := (Ω yH)⁻¹ * x'
      have hxt_eq_ys : x' * t = y' * s := by dsimp only [t, s]; ring
      let xBase : E := -(Ωstar (x' * t))
      have hβ_diff : β (xH - xBase) yH = 0 := by
        rw [map_sub, LinearMap.sub_apply]
        dsimp only [xBase]
        rw [map_neg, LinearMap.neg_apply, sub_neg_eq_add, hΩ_adj]
        have hmul : x' * t * Ω yH = x' * y' := by
          dsimp only [t]
          calc x' * ((Ω yH)⁻¹ * y') * Ω yH = x' * y' * ((Ω yH)⁻¹ * Ω yH) := by ring
            _ = x' * y' := by rw [inv_mul_cancel₀ hΩy, mul_one]
        rw [hmul]; exact hQ
      obtain ⟨α, hα⟩ := hM_cov (xH - xBase) yH hyH hβ_diff
      by_cases hα0 : α = α₀
      · subst hα0
        rw [hM₀, LinearMap.zero_apply] at hα
        have hxH_eq : xH = -(Ωstar (y' * s)) := by
          have : xH = xBase := sub_eq_zero.mp hα.symm
          rw [this]; dsimp only [xBase]; rw [hxt_eq_ys]
        have hx'_eq : x' = Ω yH * s := by
          dsimp only [s]; rw [← mul_assoc, mul_inv_cancel₀ hΩy, one_mul]
        exact ⟨Sum.inr (Sum.inl s), ⟨hxH_eq, hx'_eq⟩⟩
      · refine ⟨Sum.inl (⟨α, hα0⟩, t), ⟨?_, ?_⟩⟩
        · change xH = -(Ωstar (x' * t)) + M α yH
          rw [hα]; dsimp only [xBase]; abel
        · change y' = Ω yH * t
          dsimp only [t]; rw [← mul_assoc, mul_inv_cancel₀ hΩy, one_mul]
    · push Not at hyH
      rw [hyH, map_zero, zero_add] at hQ
      by_cases hy' : y' = 0
      · by_cases hx' : x' = 0
        · -- `((xH, 0), (0, 0))` lies in ANY lifted sheet `j ∈ Rest` (exists since `3 ≤ N`)!
          have hRest_pos : 0 < Fintype.card Rest := by rw [hcardRest]; omega
          obtain ⟨j⟩ := Fintype.card_pos_iff.mp hRest_pos
          refine ⟨Sum.inr (Sum.inr j), ⟨hyH, ?_⟩⟩
          change Θm (x', y') ∈ Wm' j.1
          rw [hx', hy', show ((0 : F), (0 : F)) = (0 : F × F) from rfl, map_zero]
          exact (Wm' j.1).zero_mem
        · -- `yH = 0, y' = 0, x' ≠ 0`: covered by `G_{α₁, t}`!
          obtain ⟨t, ht⟩ := hΩstar_mul_surj x' hx' xH
          refine ⟨Sum.inl (⟨α₁, hα₀₁.symm⟩, t), ⟨?_, ?_⟩⟩
          · change xH = -(Ωstar (x' * t)) + M α₁ yH
            rw [hyH, map_zero, add_zero]; exact ht.symm
          · change y' = Ω yH * t
            rw [hy', hyH, map_zero, zero_mul]
      · by_cases hx' : x' = 0
        · -- `yH = 0, x' = 0, y' ≠ 0`: covered by `L_s`!
          obtain ⟨s, hs⟩ := hΩstar_mul_surj y' hy' xH
          refine ⟨Sum.inr (Sum.inl s), ⟨hs.symm, ?_⟩⟩
          change x' = Ω yH * s
          rw [hx', hyH, map_zero, zero_mul]
        · -- `yH = 0, x' ≠ 0, y' ≠ 0`: `Θm (x', y') ∈ Q_m⁻¹(0)` lies outside `Wm' αA` and `Wm' αB`, hence in `Rest`!
          have hQm : hyperbolicQ K m (Θm (x', y')) = 0 := by rw [hΘm_Q]; exact hQ
          obtain ⟨i, hi⟩ := hWm'_cov (Θm (x', y')) hQm
          have hiA : i ≠ αA := fun hEq => by
            subst hEq
            have h2 := (hWm'_A (Θm (x', y'))).mp hi
            have : y' = 0 := ΘmR.injective (by simpa [Θm] using h2)
            exact hy' this
          have hiB : i ≠ αB := fun hEq => by
            subst hEq
            have h1 := (hWm'_B (Θm (x', y'))).mp hi
            have : x' = 0 := ΘmL.injective (by simpa [Θm] using h1)
            exact hx' this
          exact ⟨Sum.inr (Sum.inr ⟨i, hiA, hiB⟩), ⟨hyH, hi⟩⟩

/-- Exact universal `𝔽_q` odd-`b` (`b = 2k + 1`) upper-bound recurrence (`r = 2` step):
`oddCoverUBFq q 1 = q² + q`, `oddCoverUBFq q (k + 1) = q^{2(k+1)} + oddCoverUBFq q k - 2`. -/
def oddCoverUBFq (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => q ^ 2 + q
  | k + 1 => q ^ (2 * (k + 1)) + oddCoverUBFq q k - 2

private lemma oddCoverUBFq_ge_three {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    3 ≤ oddCoverUBFq q k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change 3 ≤ q ^ 2 + q
      nlinarith
    | succ k' =>
      change 3 ≤ q ^ (2 * (k' + 2)) + oddCoverUBFq q (k' + 1) - 2
      have h1 := ih (by omega)
      have h2 : 4 ≤ q ^ (2 * (k' + 2)) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
          _ ≤ q ^ (2 * (k' + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- **`[HEADLINE B2.4 — UNIVERSAL ALL-ODD-b LINEAR COVER UPPER BOUND OVER EVERY FINITE FIELD 𝔽_q]`:**
Over **EVERY** finite field `K` (`q = |K|`) and EVERY `k ≥ 1` (`b = 2k + 1 ≥ 3`), there exist
**`oddCoverUBFq q k`** linear `(2k + 1)`-dimensional totally singular subspaces covering all of
`Q_{2k+1}⁻¹(0) ⊆ K^{2k+1} × K^{2k+1}` (with a disjoint pair):
- `b = 3` (`k = 1`): **`q² + q`** (EXACT!),
- `b = 5` (`k = 2`): **`q⁴ + q² + q - 2`** (`20` over `𝔽₂`, `91` over `𝔽₃`, `274` over `𝔽₄`),
- General `k ≥ 1`: **`q^{2k} + q^{2k - 2} + … + q² + q - 2(k - 1)`**! -/
theorem hyperbolic_odd_fiber0_cover_ub_fq (K : Type*) [Field K] [Fintype K] {k : ℕ} (hk : 1 ≤ k) :
    ∃ (W : Fin (oddCoverUBFq (Fintype.card K) k) →
        Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)))
      (αA αB : Fin (oddCoverUBFq (Fintype.card K) k)),
      αA ≠ αB ∧ W αA ⊓ W αB = ⊥ ∧
      (∀ i, finrank K (W i) = 2 * k + 1) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ K (2 * k + 1) w = 0) ∧
      (∀ z : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K),
        hyperbolicQ K (2 * k + 1) z = 0 → ∃ i, z ∈ W i) := by
  classical
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : oddCoverUBFq (Fintype.card K) 1 = Fintype.card K ^ 2 + Fintype.card K := rfl
      rw [h1]; exact hyperbolic_b3_fiber0_cover_ub_general K
    | succ k' =>
      set m := 2 * (k' + 1) + 1
      obtain ⟨Wm, αA, αB, hAB, hdisj, hdim, hQ, hcov⟩ := ih (by omega)
      -- Apply `hyperbolic_spread_extension_step` with `r = 2`, `E = K × K`, `M α (y₀, y₁) = (α y₁, -(α y₀))`!
      let β2 : (K × K) →ₗ[K] (K × K) →ₗ[K] K :=
        { toFun := fun p =>
            { toFun := fun q => p.1 * q.1 + p.2 * q.2
              map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring
              map_smul' := fun c _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
          map_add' := fun _ _ => by apply LinearMap.ext; intro q; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add]; ring
          map_smul' := fun c _ => by apply LinearMap.ext; intro q; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
      have hβ2_symm : ∀ x y : K × K, β2 x y = β2 y x := fun x y => by change x.1 * y.1 + x.2 * y.2 = y.1 * x.1 + y.2 * x.2; ring
      have hβ2_nd : ∀ x : K × K, (∀ y : K × K, β2 x y = 0) → x = 0 := fun ⟨a, b⟩ h =>
        Prod.ext (by simpa [β2] using h (1, 0)) (by simpa [β2] using h (0, 1))
      let M2 : K → ((K × K) →ₗ[K] (K × K)) := fun α =>
        { toFun := fun y => (α * y.2, -(α * y.1))
          map_add' := fun _ _ => by apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
          map_smul' := fun c _ => by apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring }
      have hM2_alt : ∀ α (y : K × K), β2 (M2 α y) y = 0 := fun α ⟨y₀, y₁⟩ => by
        change (α * y₁) * y₀ + (-(α * y₀)) * y₁ = 0; ring
      have hM2_0 : M2 0 = 0 := by apply LinearMap.ext; intro y; simp [M2]
      have hM2_1_inj : Function.Injective (M2 1) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        simp only [M2, LinearMap.coe_mk, AddHom.coe_mk, one_mul, neg_inj] at h1 h2
        exact Prod.ext h2 h1
      have hM2_cov : ∀ x y : K × K, y ≠ 0 → β2 x y = 0 → ∃ α : K, M2 α y = x := fun ⟨x₀, x₁⟩ ⟨y₀, y₁⟩ hy hβ0 => by
        change x₀ * y₀ + x₁ * y₁ = 0 at hβ0
        by_cases hy1 : y₁ ≠ 0
        · refine ⟨x₀ * y₁⁻¹, Prod.ext ?_ ?_⟩
          · change x₀ * y₁⁻¹ * y₁ = x₀; rw [mul_assoc, inv_mul_cancel₀ hy1, mul_one]
          · change -(x₀ * y₁⁻¹ * y₀) = x₁
            have h1 : y₁ * (-(x₀ * y₁⁻¹ * y₀) - x₁) = 0 := by
              have : y₁ * (-(x₀ * y₁⁻¹ * y₀) - x₁) = -(x₀ * y₀ * (y₁ * y₁⁻¹) + x₁ * y₁) := by ring
              rw [this, mul_inv_cancel₀ hy1, mul_one, hβ0, neg_zero]
            exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hy1)
        · push Not at hy1
          have hy0 : y₀ ≠ 0 := fun h0 => hy (Prod.ext h0 hy1)
          rw [hy1, mul_zero, add_zero] at hβ0
          have hx0 : x₀ = 0 := (mul_eq_zero.mp hβ0).resolve_right hy0
          refine ⟨-(x₁ * y₀⁻¹), Prod.ext ?_ ?_⟩
          · change -(x₁ * y₀⁻¹) * y₁ = x₀; rw [hy1, mul_zero, hx0]
          · change -(-(x₁ * y₀⁻¹) * y₀) = x₁; rw [neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
      have hN3 : 3 ≤ oddCoverUBFq (Fintype.card K) (k' + 1) := oddCoverUBFq_ge_three hq2 (by omega)
      have hdimE2 : finrank K (K × K) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
      obtain ⟨W', αA', αB', hAB', hdisj', hdim', hQ', hcov'⟩ :=
        hyperbolic_spread_extension_step (r := 2) (m := m) (N := oddCoverUBFq (Fintype.card K) (k' + 1))
          (le_refl 2) (by dsimp only [m]; omega) hN3 hdimE2 β2 hβ2_symm hβ2_nd
          (by simp) (0 : K) (1 : K) zero_ne_one M2 hM2_alt hM2_0 hM2_1_inj hM2_cov
          Wm αA αB hAB hdisj hdim hQ hcov
      have hdim_eq : 2 + m = 2 * (k' + 2) + 1 := by dsimp only [m]; omega
      have hcard_eq : Fintype.card K ^ (2 + m - 1) + oddCoverUBFq (Fintype.card K) (k' + 1) - 2 =
          oddCoverUBFq (Fintype.card K) (k' + 2) := by
        change Fintype.card K ^ (2 + m - 1) + oddCoverUBFq (Fintype.card K) (k' + 1) - 2 =
          Fintype.card K ^ (2 * (k' + 2)) + oddCoverUBFq (Fintype.card K) (k' + 1) - 2
        congr 3; dsimp only [m]; omega
      -- Transport across `hdim_eq` and `hcard_eq`!
      let eIdx := finCongr hcard_eq
      let eVec : (Fin (2 * (k' + 2) + 1) → K) ≃ₗ[K] (Fin (2 + m) → K) :=
        LinearEquiv.funCongrLeft K K (finCongr hdim_eq)
      let eProd := LinearEquiv.prodCongr eVec eVec
      have heProd_Q : ∀ z, hyperbolicQ K (2 + m) (eProd z) = hyperbolicQ K (2 * (k' + 2) + 1) z := fun ⟨x, y⟩ => by
        change ∑ i : Fin (2 + m), x (finCongr hdim_eq i) * y (finCongr hdim_eq i) =
          ∑ j : Fin (2 * (k' + 2) + 1), x j * y j
        exact Fintype.sum_equiv (finCongr hdim_eq) _ _ fun _ => rfl
      refine ⟨fun i => (W' (eIdx.symm i)).comap eProd.toLinearMap, eIdx αA', eIdx αB',
        fun h => hAB' (eIdx.injective h), ?_, ?_, ?_, ?_⟩
      · simp only [Equiv.symm_apply_apply]
        rw [Submodule.eq_bot_iff]; intro z ⟨hzA, hzB⟩
        have h0 : eProd z ∈ W' αA' ⊓ W' αB' := ⟨hzA, hzB⟩
        rw [hdisj', Submodule.mem_bot] at h0
        exact eProd.injective (by rw [h0, map_zero])
      · intro i
        have hmap : ((W' (eIdx.symm i)).comap eProd.toLinearMap).map eProd.toLinearMap = W' (eIdx.symm i) := by
          ext v; simp only [Submodule.mem_map, Submodule.mem_comap]
          exact ⟨fun ⟨u, hu, hvu⟩ => hvu ▸ hu, fun hv => ⟨eProd.symm v, by simpa using hv, eProd.apply_symm_apply v⟩⟩
        rw [← LinearEquiv.finrank_map_eq eProd, hmap, hdim', hdim_eq]
      · intro i w hw
        rw [← heProd_Q w]; exact hQ' (eIdx.symm i) (eProd w) hw
      · intro z hz
        rw [← heProd_Q z] at hz
        obtain ⟨i, hi⟩ := hcov' (eProd z) hz
        exact ⟨eIdx i, by simpa using hi⟩

/-- Explicit `b = 5` universal `𝔽_q` corollary: **`q⁴ + q² + q - 2`** linear `5`-sheets cover
`Q_5⁻¹(0)` over EVERY finite field `𝔽_q` (`20` over `𝔽₂`, `91` over `𝔽₃`, `274` over `𝔽₄`)! -/
theorem hyperbolic_b5_fiber0_cover_ub_fq (K : Type*) [Field K] [Fintype K] :
    ∃ (W : Fin (Fintype.card K ^ 4 + Fintype.card K ^ 2 + Fintype.card K - 2) →
        Submodule K ((Fin 5 → K) × (Fin 5 → K))),
      (∀ i, finrank K (W i) = 5) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ K 5 w = 0) ∧
      (∀ z : (Fin 5 → K) × (Fin 5 → K), hyperbolicQ K 5 z = 0 → ∃ i, z ∈ W i) := by
  have heq : oddCoverUBFq (Fintype.card K) 2 =
      Fintype.card K ^ 4 + Fintype.card K ^ 2 + Fintype.card K - 2 := by
    simp [oddCoverUBFq, add_assoc]
  obtain ⟨W, _, _, _, _, hdim, hQ, hcov⟩ := hyperbolic_odd_fiber0_cover_ub_fq K (k := 2) (by omega)
  exact ⟨fun i => W (finCongr heq.symm i), fun i => hdim _, fun i => hQ _,
    fun z hz => by obtain ⟨i, hi⟩ := hcov z hz; exact ⟨finCongr heq i, by simpa using hi⟩⟩

/-! ### 2.4 Asymptotically Optimal `(1 + O(2^{-k})) · 2^{2k}` Odd-`b` Hyperbolic Covers Over `𝔽₂` -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide
private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl
private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma trace_sq_galoisField_two {d : ℕ} (x : GaloisField 2 d) :
    Algebra.trace (ZMod 2) (GaloisField 2 d) (x ^ 2) =
      Algebra.trace (ZMod 2) (GaloisField 2 d) x := by
  let F := GaloisField 2 d
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have hfrob_inj : Function.Injective (fun y : F => y ^ 2) := fun a c hac => by
    dsimp only at hac
    have hsub : (a - c) ^ 2 = 0 := by
      have : (a - c) ^ 2 = a ^ 2 - (2 : F) * a * c + c ^ 2 := by ring
      rw [this, h2, zero_mul, zero_mul, sub_zero, hac]
      have : c ^ 2 + c ^ 2 = (2 : F) * c ^ 2 := by ring
      rw [this, h2, zero_mul]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
  let fEquiv : F ≃ F := Equiv.ofBijective (fun y : F => y ^ 2) ((Finite.injective_iff_bijective).mp hfrob_inj)
  let e : F ≃ₗ[ZMod 2] F :=
    { toEquiv := fEquiv
      map_add' := fun a c => by
        change (a + c) ^ 2 = a ^ 2 + c ^ 2
        have : (a + c) ^ 2 = a ^ 2 + (2 : F) * a * c + c ^ 2 := by ring
        rw [this, h2, zero_mul, zero_mul, add_zero]
      map_smul' := fun c a => by
        change (c • a) ^ 2 = c • a ^ 2
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
  have hconj : e.conj (Algebra.lmul (ZMod 2) F x) = Algebra.lmul (ZMod 2) F (x ^ 2) := by
    apply LinearMap.ext; intro y
    change (x * fEquiv.symm y) ^ 2 = x ^ 2 * y
    have hy : (fEquiv.symm y) ^ 2 = y := fEquiv.apply_symm_apply y
    rw [mul_pow, hy]
  calc Algebra.trace (ZMod 2) F (x ^ 2)
      = LinearMap.trace (ZMod 2) F (Algebra.lmul (ZMod 2) F (x ^ 2)) := rfl
    _ = LinearMap.trace (ZMod 2) F (e.conj (Algebra.lmul (ZMod 2) F x)) := by rw [hconj]
    _ = LinearMap.trace (ZMod 2) F (Algebra.lmul (ZMod 2) F x) := LinearMap.trace_conj' _ e
    _ = Algebra.trace (ZMod 2) F x := rfl

private lemma trace_one_galoisField_two_odd {t : ℕ} (ht : 1 ≤ t) :
    Algebra.trace (ZMod 2) (GaloisField 2 (2 * t - 1)) 1 = 1 := by
  have hd : 2 * t - 1 ≠ 0 := by omega
  have h1 := Algebra.trace_algebraMap (R := ZMod 2) (S := GaloisField 2 (2 * t - 1)) (1 : ZMod 2)
  rw [map_one, GaloisField.finrank 2 hd, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  have hodd : (2 * t - 1) % 2 = 1 := by omega
  have hcast : ((2 * t - 1 : ℕ) : ZMod 2) = (((2 * t - 1) % 2 : ℕ) : ZMod 2) := by rw [ZMod.natCast_mod]
  rw [hcast, hodd]; rfl

/-- **`[ADVANCE B2.5 — EVEN-r KERDOCK SPREAD STEP Q_m → Q_{2t+m} OVER 𝔽₂]`:**
For ANY `t ≥ 1` (`r = 2t ≥ 2`) and `m ≥ 2t`, lifting a linear `m`-subspace cover of `Q_m⁻¹(0)`
(size `N ≥ 3`, containing a disjoint pair) via the Kerdock spread over `𝔽_{2^{2t-1}}` produces a
linear `(2t + m)`-subspace cover of `Q_{2t+m}⁻¹(0)` of exact size **`2^{2t + m - 1} + N - 2`**
(with a preserved disjoint pair)! -/
theorem ip_f2_hyperbolic_even_r_step {t m N : ℕ} (ht : 1 ≤ t) (htm : 2 * t ≤ m) (hN : 3 ≤ N)
    (Wm : Fin N → Submodule (ZMod 2) ((Fin m → ZMod 2) × (Fin m → ZMod 2)))
    (αA αB : Fin N) (hAB : αA ≠ αB) (hdisj : Wm αA ⊓ Wm αB = ⊥)
    (hWm_dim : ∀ i, finrank (ZMod 2) (Wm i) = m)
    (hWm_Q : ∀ i, ∀ w ∈ Wm i, hyperbolicQ (ZMod 2) m w = 0)
    (hWm_cov : ∀ z : (Fin m → ZMod 2) × (Fin m → ZMod 2), hyperbolicQ (ZMod 2) m z = 0 → ∃ i, z ∈ Wm i) :
    ∃ (W : Fin (2 ^ (2 * t + m - 1) + N - 2) →
        Submodule (ZMod 2) ((Fin (2 * t + m) → ZMod 2) × (Fin (2 * t + m) → ZMod 2)))
      (αA' αB' : Fin (2 ^ (2 * t + m - 1) + N - 2)),
      αA' ≠ αB' ∧ W αA' ⊓ W αB' = ⊥ ∧
      (∀ i, finrank (ZMod 2) (W i) = 2 * t + m) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) (2 * t + m) w = 0) ∧
      (∀ z : (Fin (2 * t + m) → ZMod 2) × (Fin (2 * t + m) → ZMod 2),
        hyperbolicQ (ZMod 2) (2 * t + m) z = 0 → ∃ i, z ∈ W i) := by
  classical
  let d : ℕ := 2 * t - 1
  have hd : d ≠ 0 := by omega
  let F := GaloisField 2 d
  let _ : Fintype F := Fintype.ofFinite F
  let tr : F →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) F
  have htr1 : tr 1 = 1 := trace_one_galoisField_two_odd ht
  have htr_sq : ∀ x : F, tr (x ^ 2) = tr x := trace_sq_galoisField_two
  have h2F : ∀ x : F, x + x = 0 := fun x => by
    have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
    have : x + x = (2 : F) * x := by ring
    rw [this, h2, zero_mul]
  let E := F × ZMod 2
  let β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun p₁ =>
        { toFun := fun p₂ => tr (p₁.1 * p₂.1) + p₁.2 * p₂.2
          map_add' := fun ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ => by
            change tr (p₁.1 * (u₁ + u₂)) + p₁.2 * (b₁ + b₂) =
              (tr (p₁.1 * u₁) + p₁.2 * b₁) + (tr (p₁.1 * u₂) + p₁.2 * b₂)
            rw [mul_add, map_add]; ring
          map_smul' := fun c ⟨u, b⟩ => by
            change tr (p₁.1 * (c • u)) + p₁.2 * (c * b) = c * (tr (p₁.1 * u) + p₁.2 * b)
            rw [mul_smul_comm, map_smul, smul_eq_mul]; ring }
      map_add' := fun ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ => by
        apply LinearMap.ext; intro p₂
        change tr ((u₁ + u₂) * p₂.1) + (b₁ + b₂) * p₂.2 =
          (tr (u₁ * p₂.1) + b₁ * p₂.2) + (tr (u₂ * p₂.1) + b₂ * p₂.2)
        rw [add_mul, map_add]; ring
      map_smul' := fun c ⟨u, b⟩ => by
        apply LinearMap.ext; intro p₂
        change tr ((c • u) * p₂.1) + (c * b) * p₂.2 = c * (tr (u * p₂.1) + b * p₂.2)
        rw [smul_mul_assoc, map_smul, smul_eq_mul]; ring }
  have hβ_symm : ∀ p q : E, β p q = β q p := fun p q => by
    simp only [β, LinearMap.coe_mk, AddHom.coe_mk, mul_comm]
  have hβ_nd : ∀ p : E, (∀ q : E, β p q = 0) → p = 0 := fun ⟨u, a⟩ h => by
    have ha : a = 0 := by simpa [β] using h (0, 1)
    have hu : u = 0 := by
      by_contra hu0
      have h1 := h (u⁻¹, 0)
      simp only [β, LinearMap.coe_mk, AddHom.coe_mk, mul_inv_cancel₀ hu0, mul_zero, add_zero, htr1] at h1
      exact one_ne_zero h1
    exact Prod.ext hu ha
  have hdimE : finrank (ZMod 2) E = 2 * t := by
    rw [Module.finrank_prod, GaloisField.finrank 2 hd, Module.finrank_self]; dsimp only [d]; omega
  let M : F → (E →ₗ[ZMod 2] E) := fun α =>
    { toFun := fun p => (tr (α * p.1) • α + α ^ 2 * p.1 + p.2 • α, tr (α * p.1))
      map_add' := fun ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ => by
        apply Prod.ext
        · change tr (α * (u₁ + u₂)) • α + α ^ 2 * (u₁ + u₂) + (a₁ + a₂) • α =
            (tr (α * u₁) • α + α ^ 2 * u₁ + a₁ • α) + (tr (α * u₂) • α + α ^ 2 * u₂ + a₂ • α)
          rw [mul_add, mul_add, map_add, add_smul, add_smul]; abel
        · change tr (α * (u₁ + u₂)) = tr (α * u₁) + tr (α * u₂); rw [mul_add, map_add]
      map_smul' := fun c ⟨u, a⟩ => by
        apply Prod.ext
        · change tr (α * (c • u)) • α + α ^ 2 * (c • u) + (c * a) • α =
            c • (tr (α * u) • α + α ^ 2 * u + a • α)
          rw [mul_smul_comm, mul_smul_comm, map_smul, smul_add, smul_add, smul_assoc, mul_smul]
        · change tr (α * (c • u)) = c * tr (α * u); rw [mul_smul_comm, map_smul, smul_eq_mul] }
  have hM_alt : ∀ (α : F) (y : E), β (M α y) y = 0 := fun α ⟨u, a⟩ => by
    simp only [β, M, LinearMap.coe_mk, AddHom.coe_mk]
    have hmul : (tr (α * u) • α + α ^ 2 * u + a • α) * u =
        tr (α * u) • (α * u) + (α * u) ^ 2 + a • (α * u) := by
      simp only [add_mul, smul_mul_assoc]; ring
    rw [hmul, map_add, map_add, map_smul, map_smul, htr_sq (α * u), smul_eq_mul, smul_eq_mul,
      zmod2_mul_self (tr (α * u)), zmod2_add_self (tr (α * u)), zero_add,
      mul_comm (tr (α * u)) a, zmod2_add_self]
  have hM0 : M 0 = 0 := by
    apply LinearMap.ext; intro ⟨u, a⟩
    apply Prod.ext <;> simp [M]
  have hM_diff_inj : ∀ (α γ : F), α ≠ γ → ∀ y : E, M α y = M γ y → y = 0 := by
    intro α γ hne ⟨u, a⟩ heq
    have h2 : tr (α * u) = tr (γ * u) := congrArg Prod.snd heq
    have h1 : tr (α * u) • α + α ^ 2 * u + a • α = tr (γ * u) • γ + γ ^ 2 * u + a • γ :=
      congrArg Prod.fst heq
    set c : ZMod 2 := tr (α * u)
    have hts_tr : tr ((α + γ) * u) = 0 := by rw [add_mul, map_add, ← h2]; exact zmod2_add_self _
    have hts_ne : α + γ ≠ 0 := fun h0 => hne (by
      have := congrArg (· + γ) h0; rw [add_assoc, h2F γ, add_zero, zero_add] at this; exact this)
    have h1' : (α + γ) ^ 2 * u = (c + a) • (α + γ) := by
      have hsq_sum : (α + γ) ^ 2 = α ^ 2 + γ ^ 2 := by
        have h2zero : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
        have : (α + γ) ^ 2 = α ^ 2 + (2 : F) * α * γ + γ ^ 2 := by ring
        rw [this, h2zero, zero_mul, zero_mul, add_zero]
      rw [hsq_sum, add_mul, add_smul, smul_add, smul_add]
      have h_rhs : c • α + α ^ 2 * u + a • α + (c • γ + γ ^ 2 * u + a • γ) = 0 := by
        rw [show c • α + α ^ 2 * u + a • α = c • γ + γ ^ 2 * u + a • γ by simpa [c, ← h2] using h1]
        exact h2F _
      have h_add : (α ^ 2 * u + γ ^ 2 * u) + (c • α + c • γ + (a • α + a • γ)) = 0 := by
        have hrw : (α ^ 2 * u + γ ^ 2 * u) + (c • α + c • γ + (a • α + a • γ)) =
            c • α + α ^ 2 * u + a • α + (c • γ + γ ^ 2 * u + a • γ) := by abel
        rw [hrw, h_rhs]
      have h_fin := congrArg (· + (c • α + c • γ + (a • α + a • γ))) h_add
      rw [add_assoc, h2F, add_zero, zero_add] at h_fin; exact h_fin
    have hmul_u : (α + γ) * u = (c + a) • (1 : F) := by
      have hdiv : (α + γ) * ((α + γ) * u) = (α + γ) * ((c + a) • (1 : F)) := by
        rw [← mul_assoc, ← sq, h1', mul_smul_comm, mul_one]
      exact mul_left_cancel₀ hts_ne hdiv
    have hca : c + a = 0 := by
      have h := congrArg tr hmul_u
      rw [hts_tr, map_smul, htr1, smul_eq_mul, mul_one] at h; exact h.symm
    have htsu0 : (α + γ) * u = 0 := by rw [hmul_u, hca, zero_smul]
    have hu0 : u = 0 := (mul_eq_zero.mp htsu0).resolve_left hts_ne
    have hc0 : c = 0 := by simp [c, hu0]
    have ha0 : a = 0 := by rw [hc0, zero_add] at hca; exact hca
    exact Prod.ext hu0 ha0
  have hM1_inj : Function.Injective (M 1) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy; exact hM_diff_inj 1 0 one_ne_zero y (by simpa [hM0] using hy)
  have hcardF : Fintype.card F = 2 ^ d := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 d hd]
  have hM_cov : ∀ x y : E, y ≠ 0 → β x y = 0 → ∃ α : F, M α y = x := by
    intro x y hy hβ0
    let perpY : Submodule (ZMod 2) E := LinearMap.ker (β.flip y)
    have hcardPerp : Fintype.card perpY = 2 ^ d := by
      have hsurj : Function.Surjective (β.flip y) := by
        have hne : β.flip y ≠ 0 := fun h0 => hy (hβ_nd y fun q => by
          rw [hβ_symm]; exact LinearMap.congr_fun h0 q)
        obtain ⟨q, hq⟩ : ∃ q : E, β.flip y q ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
        intro c; refine ⟨(c * (β.flip y q)⁻¹) • q, ?_⟩
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hq, mul_one]
      have hrn := LinearMap.finrank_range_add_finrank_ker (β.flip y)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdimE] at hrn
      change 1 + finrank (ZMod 2) perpY = 2 * t at hrn
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := perpY), ZMod.card]
      congr 1; dsimp only [d]; omega
    let g : F → perpY := fun α => ⟨M α y, hM_alt α y⟩
    have hg_inj : Function.Injective g := fun α γ hαγ => by
      by_contra hne; exact hy (hM_diff_inj α γ hne y (congrArg Subtype.val hαγ))
    have hg_surj : Function.Surjective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcardF.trans hcardPerp.symm⟩ |>.2
    obtain ⟨α, hα⟩ := hg_surj ⟨x, hβ0⟩
    exact ⟨α, congrArg Subtype.val hα⟩
  have hcardF' : Fintype.card F = Fintype.card (ZMod 2) ^ (2 * t - 1) := by
    rw [hcardF, ZMod.card]
  obtain ⟨W', αA', αB', hAB', hdisj', hdim', hQ', hcov'⟩ :=
    hyperbolic_spread_extension_step (K := ZMod 2) (r := 2 * t) (m := m) (N := N)
      (by omega) htm hN hdimE β hβ_symm hβ_nd hcardF' (0 : F) (1 : F) zero_ne_one
      M hM_alt hM0 hM1_inj hM_cov Wm αA αB hAB hdisj hWm_dim hWm_Q hWm_cov
  have hcard_eq : Fintype.card (ZMod 2) ^ (2 * t + m - 1) + N - 2 = 2 ^ (2 * t + m - 1) + N - 2 := by
    rw [ZMod.card]
  let e := finCongr hcard_eq
  refine ⟨fun i => W' (e.symm i), e αA', e αB', fun h => hAB' (e.injective h),
    by simpa using hdisj', fun i => hdim' _, fun i => hQ' _,
    fun z hz => by obtain ⟨i, hi⟩ := hcov' z hz; exact ⟨e i, by simpa using hi⟩⟩

/-- Exact asymptotically optimal `𝔽₂` odd-`b` (`b = 2k + 1`) cover-size recurrence:
- `k = 1` (`b = 3`): `6`
- `k ≥ 2`: `2^{2k} + oddCoverUBF2 (k - k / 2) - 2`
Values: `b=3 → 6`, `b=5 → 20`, `b=7 → 82`, `b=9 → 274`, `b=11 → 1104`, `b=13 → 4176`,
`b=15 → 16656`, `b=17 → 65808` (ratio `→ 1 + O(2^{-k})`)! -/
def oddCoverUBF2 : ℕ → ℕ
  | 0 => 0
  | 1 => 6
  | k + 2 =>
    2 ^ (2 * (k + 2)) + oddCoverUBF2 (k + 2 - (k + 2) / 2) - 2
termination_by k => k
decreasing_by omega

lemma oddCoverUBF2_eval :
    oddCoverUBF2 1 = 6 ∧ oddCoverUBF2 2 = 20 ∧ oddCoverUBF2 3 = 82 ∧
    oddCoverUBF2 4 = 274 ∧ oddCoverUBF2 5 = 1104 ∧ oddCoverUBF2 6 = 4176 := by
  have h1 : oddCoverUBF2 1 = 6 := by simp [oddCoverUBF2]
  have h2 : oddCoverUBF2 2 = 20 := by rw [oddCoverUBF2]; norm_num [h1]
  have h3 : oddCoverUBF2 3 = 82 := by rw [oddCoverUBF2]; norm_num [h2]
  have h4 : oddCoverUBF2 4 = 274 := by rw [oddCoverUBF2]; norm_num [h2]
  have h5 : oddCoverUBF2 5 = 1104 := by rw [oddCoverUBF2]; norm_num [h3]
  have h6 : oddCoverUBF2 6 = 4176 := by rw [oddCoverUBF2]; norm_num [h3]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma oddCoverUBF2_ge_three {k : ℕ} (hk : 1 ≤ k) : 3 ≤ oddCoverUBF2 k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simp [oddCoverUBF2]
    | k' + 2 =>
      rw [oddCoverUBF2]
      have h1 := ih (k' + 2 - (k' + 2) / 2) (by omega) (by omega)
      have h2 : 4 ≤ 2 ^ (2 * (k' + 2)) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * (k' + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- Quantitative upper bound `oddCoverUBF2 k ≤ 2^{2k} + 3 · 2^k` for ALL `k ≥ 1`
(and `≤ 2^{2k} + 2^{k+1}` for all even `k ≥ 2`). -/
theorem oddCoverUBF2_le_asymptotic_one {k : ℕ} (hk : 1 ≤ k) :
    oddCoverUBF2 k ≤ 2 ^ (2 * k) + 3 * 2 ^ k ∧
    (Even k → 2 ≤ k → oddCoverUBF2 k ≤ 2 ^ (2 * k) + 2 ^ (k + 1)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 =>
      refine ⟨by simp [oddCoverUBF2], fun _ h => by omega⟩
    | 2 =>
      have h20 : oddCoverUBF2 2 = 20 := oddCoverUBF2_eval.2.1
      rw [h20]; refine ⟨by norm_num, fun _ _ => by norm_num⟩
    | 3 =>
      have h82 : oddCoverUBF2 3 = 82 := oddCoverUBF2_eval.2.2.1
      rw [h82]; refine ⟨by norm_num, fun hev _ => by rcases hev with ⟨m, hm⟩; omega⟩
    | k' + 4 =>
      set n := k' + 4
      set t := n / 2
      have ht2 : 2 ≤ t := by dsimp only [t, n]; omega
      have hsub_lt : n - t < n := by dsimp only [t, n]; omega
      have hsub_ge : 1 ≤ n - t := by dsimp only [t, n]; omega
      have hrec : oddCoverUBF2 n = 2 ^ (2 * n) + oddCoverUBF2 (n - t) - 2 := by
        dsimp only [n, t]; rw [oddCoverUBF2]
      have hih := (ih (n - t) hsub_lt hsub_ge).1
      rw [hrec]
      rcases Nat.even_or_odd n with hev | hodd
      · have hnt : n - t = t := by rcases hev with ⟨m, hm⟩; dsimp only [t]; omega
        have hn2t : n = 2 * t := by rcases hev with ⟨m, hm⟩; dsimp only [t]; omega
        rw [hnt] at hih ⊢
        have h3_le : 3 * 2 ^ t ≤ 2 ^ (2 * t) := by
          have h4 : 4 ≤ 2 ^ t := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht2
          have hsq : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [two_mul, pow_add]
          rw [hsq]; nlinarith
        have h2pow : 2 ^ (n + 1) = 2 * 2 ^ (2 * t) := by rw [hn2t, pow_succ']
        have h3pow : 2 ^ (n + 1) ≤ 3 * 2 ^ n := by rw [pow_succ']; omega
        have hle_even : oddCoverUBF2 t ≤ 2 ^ (n + 1) := by rw [h2pow]; omega
        refine ⟨?_, fun _ _ => ?_⟩
        · exact le_trans (Nat.sub_le _ _) (Nat.add_le_add_left (le_trans hle_even h3pow) _)
        · exact le_trans (Nat.sub_le _ _) (Nat.add_le_add_left hle_even _)
      · have hnt : n - t = t + 1 := by rcases hodd with ⟨m, hm⟩; dsimp only [t]; omega
        have hn2t : n = 2 * t + 1 := by rcases hodd with ⟨m, hm⟩; dsimp only [t]; omega
        rw [hnt] at hih ⊢
        have h3_le : 3 * 2 ^ (t + 1) ≤ 2 * 2 ^ (2 * t) := by
          have h4 : 4 ≤ 2 ^ t := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht2
          have hsq : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [two_mul, pow_add]
          have hpow1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
          rw [hsq, hpow1]; nlinarith
        have h1 : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
          rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]; ring
        have h2 : 3 * 2 ^ n = 6 * 2 ^ (2 * t) := by
          rw [hn2t, pow_succ']; ring
        have hle_odd : oddCoverUBF2 (t + 1) ≤ 3 * 2 ^ n := by rw [h2]; omega
        refine ⟨le_trans (Nat.sub_le _ _) (Nat.add_le_add_left hle_odd _),
          fun hev _ => absurd hev (Nat.not_even_iff_odd.mpr hodd)⟩

/-- **`[HEADLINE B2.5 — ASYMPTOTICALLY OPTIMAL (1 + O(2^{-k})) · 2^{2k} ODD-b COVER OVER 𝔽₂]`:**
For **EVERY** `k ≥ 1` (`b = 2k + 1 ≥ 3`), there exists an explicit linear `(2k + 1)`-subspace
cover of `Q_{2k+1}⁻¹(0) ⊆ 𝔽₂^{2(2k+1)}` of exact size **`oddCoverUBF2 k`** (with a disjoint pair),
satisfying **`oddCoverUBF2 k ≤ 2^{2k} + 3 · 2^k`** (and `≤ 2^{2k} + 2^{k+1}` for even `k ≥ 2`)!
This closes Track 17's asymptotic ratio `3/2` all the way down to **`1 + O(2^{-k}) → 1`**! -/
theorem ip_f2_odd_fiber0_cover_ub_asymptotic_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ (W : Fin (oddCoverUBF2 k) →
        Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)))
      (αA αB : Fin (oddCoverUBF2 k)),
      oddCoverUBF2 k ≤ 2 ^ (2 * k) + 3 * 2 ^ k ∧
      αA ≠ αB ∧ W αA ⊓ W αB = ⊥ ∧
      (∀ i, finrank (ZMod 2) (W i) = 2 * k + 1) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) (2 * k + 1) w = 0) ∧
      (∀ z : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
        hyperbolicQ (ZMod 2) (2 * k + 1) z = 0 → ∃ i, z ∈ W i) := by
  classical
  suffices ∃ (W : Fin (oddCoverUBF2 k) →
      Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)))
      (αA αB : Fin (oddCoverUBF2 k)),
      αA ≠ αB ∧ W αA ⊓ W αB = ⊥ ∧
      (∀ i, finrank (ZMod 2) (W i) = 2 * k + 1) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) (2 * k + 1) w = 0) ∧
      (∀ z : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
        hyperbolicQ (ZMod 2) (2 * k + 1) z = 0 → ∃ i, z ∈ W i) by
    obtain ⟨W, αA, αB, h1, h2, h3, h4, h5⟩ := this
    exact ⟨W, αA, αB, (oddCoverUBF2_le_asymptotic_one hk).1, h1, h2, h3, h4, h5⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 =>
      have h6 : Fintype.card (ZMod 2) ^ 2 + Fintype.card (ZMod 2) = oddCoverUBF2 1 := by
        simp [ZMod.card, oddCoverUBF2]
      obtain ⟨W, αA, αB, hAB, hdisj, hdim, hQ, hcov⟩ := hyperbolic_b3_fiber0_cover_ub_general (ZMod 2)
      let e := finCongr h6
      refine ⟨fun i => W (e.symm i), e αA, e αB, fun h => hAB (e.injective h),
        by simpa using hdisj, fun i => hdim _, fun i => hQ _,
        fun z hz => by obtain ⟨i, hi⟩ := hcov z hz; exact ⟨e i, by simpa using hi⟩⟩
    | k' + 2 =>
      set n := k' + 2
      set t := n / 2
      set k1 := n - t
      have ht : 1 ≤ t := by dsimp only [t, n]; omega
      have hk1_lt : k1 < n := by dsimp only [k1, t, n]; omega
      have hk1_ge : 1 ≤ k1 := by dsimp only [k1, t, n]; omega
      set m := 2 * k1 + 1
      have htm : 2 * t ≤ m := by dsimp only [m, k1, t, n]; omega
      have hN3 : 3 ≤ oddCoverUBF2 k1 := oddCoverUBF2_ge_three hk1_ge
      obtain ⟨Wm, αA, αB, hAB, hdisj, hdim, hQ, hcov⟩ := ih k1 hk1_lt hk1_ge
      obtain ⟨W', αA', αB', hAB', hdisj', hdim', hQ', hcov'⟩ :=
        ip_f2_hyperbolic_even_r_step ht htm hN3 Wm αA αB hAB hdisj hdim hQ hcov
      have hdim_eq : 2 * t + m = 2 * n + 1 := by dsimp only [m, k1, t, n]; omega
      have hcard_eq : 2 ^ (2 * t + m - 1) + oddCoverUBF2 k1 - 2 = oddCoverUBF2 n := by
        have hrec : oddCoverUBF2 n = 2 ^ (2 * n) + oddCoverUBF2 k1 - 2 := by
          dsimp only [n, k1, t]; rw [oddCoverUBF2]
        rw [hrec]; congr 3; omega
      let eIdx := finCongr hcard_eq
      let eVec : (Fin (2 * n + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * t + m) → ZMod 2) :=
        LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hdim_eq)
      let eProd := LinearEquiv.prodCongr eVec eVec
      have heProd_Q : ∀ z, hyperbolicQ (ZMod 2) (2 * t + m) (eProd z) =
          hyperbolicQ (ZMod 2) (2 * n + 1) z := fun ⟨x, y⟩ => by
        change ∑ i : Fin (2 * t + m), x (finCongr hdim_eq i) * y (finCongr hdim_eq i) =
          ∑ j : Fin (2 * n + 1), x j * y j
        exact Fintype.sum_equiv (finCongr hdim_eq) _ _ fun _ => rfl
      refine ⟨fun i => (W' (eIdx.symm i)).comap eProd.toLinearMap, eIdx αA', eIdx αB',
        fun h => hAB' (eIdx.injective h), ?_, ?_, ?_, ?_⟩
      · simp only [Equiv.symm_apply_apply]
        rw [Submodule.eq_bot_iff]; intro z ⟨hzA, hzB⟩
        have h0 : eProd z ∈ W' αA' ⊓ W' αB' := ⟨hzA, hzB⟩
        rw [hdisj', Submodule.mem_bot] at h0
        exact eProd.injective (by rw [h0, map_zero])
      · intro i
        have hmap : ((W' (eIdx.symm i)).comap eProd.toLinearMap).map eProd.toLinearMap = W' (eIdx.symm i) := by
          ext v; simp only [Submodule.mem_map, Submodule.mem_comap]
          exact ⟨fun ⟨u, hu, hvu⟩ => hvu ▸ hu, fun hv => ⟨eProd.symm v, by simpa using hv, eProd.apply_symm_apply v⟩⟩
        rw [← LinearEquiv.finrank_map_eq eProd, hmap, hdim', hdim_eq]
      · intro i w hw
        rw [← heProd_Q w]; exact hQ' (eIdx.symm i) (eProd w) hw
      · intro z hz
        rw [← heProd_Q z] at hz
        obtain ⟨i, hi⟩ := hcov' (eProd z) hz
        exact ⟨eIdx i, by simpa using hi⟩

/-- Explicit `2^b - 1` affine cover of `Q_b⁻¹(1) ⊆ 𝔽₂^{2b}` (all `b ≥ 1`). -/
private lemma ip_f2_fiber1_cover_ub {b : ℕ} (_hb : 1 ≤ b) :
    ∃ (zOf : Fin (2 ^ b - 1) → (Fin b → ZMod 2) × (Fin b → ZMod 2))
      (WOf : Fin (2 ^ b - 1) → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2))),
      (∀ i, ∀ w ∈ WOf i, hyperbolicQ (ZMod 2) b (zOf i + w) = 1) ∧
      (∀ z : (Fin b → ZMod 2) × (Fin b → ZMod 2),
        hyperbolicQ (ZMod 2) b z = 1 → ∃ i, z ∈ affineSheetSet (zOf i) (WOf i)) := by
  classical
  let ι := { y : Fin b → ZMod 2 // y ≠ 0 }
  have hcard : Fintype.card ι = 2 ^ b - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; simp [ZMod.card]
  let e := Fintype.equivFinOfCardEq hcard
  have hex_x : ∀ y : ι, ∃ x : Fin b → ZMod 2, dotProduct x y.1 = 1 := fun y => by
    have hex : ∃ i : Fin b, y.1 i ≠ 0 := by
      by_contra hall; push Not at hall; exact y.2 (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hi1 : y.1 i = 1 := (zmod2_eq_zero_or_one _).resolve_left hi
    exact ⟨Pi.single i 1, by simp [single_dotProduct, hi1]⟩
  choose x0 hx0 using hex_x
  let zRaw : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun y => (x0 y, y.1)
  let WRaw : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) := fun y =>
    { carrier := { p | dotProduct p.1 y.1 = 0 ∧ p.2 = 0 }
      zero_mem' := by simp
      add_mem' := fun {p q} hp hq =>
        ⟨by change dotProduct (p.1 + q.1) y.1 = 0; rw [add_dotProduct, hp.1, hq.1, add_zero],
         by change p.2 + q.2 = 0; rw [hp.2, hq.2, add_zero]⟩
      smul_mem' := fun c {p} hp =>
        ⟨by change dotProduct (c • p.1) y.1 = 0; rw [smul_dotProduct, hp.1, smul_zero],
         by change c • p.2 = 0; rw [hp.2, smul_zero]⟩ }
  refine ⟨fun i => zRaw (e.symm i), fun i => WRaw (e.symm i), ?_, ?_⟩
  · intro i w hw
    change dotProduct (x0 (e.symm i) + w.1) ((e.symm i).1 + w.2) = 1
    rw [hw.2, add_zero, add_dotProduct, hx0 (e.symm i), hw.1, add_zero]
  · intro ⟨x, y⟩ hxy
    have hy0 : y ≠ 0 := fun h0 => by subst h0; simp [hyperbolicQ] at hxy
    refine ⟨e ⟨y, hy0⟩, ?_⟩
    simp only [affineSheetSet, Equiv.symm_apply_apply]
    change dotProduct (x - x0 ⟨y, hy0⟩) y = 0 ∧ y - y = 0
    refine ⟨?_, sub_self y⟩
    rw [sub_dotProduct, show dotProduct x y = 1 from hxy, hx0 ⟨y, hy0⟩, sub_self]

/-- **`[HEADLINE B2.6 — CONCRETE BREAKTHROUGH BOUNDS OVER 𝔽₂: Q_5 ≤ 20 (FULL CUBE ≤ 51), Q_7 ≤ 82, Q_9 ≤ 274]`:**
1. `Q_5⁻¹(0) ⊆ 𝔽₂^{10}` is covered by **`20`** explicit linear `5`-subspaces (shattering Track 17's `24`,
   narrowing the exact bracket to **`[18, 20]`**!).
2. Full cube `𝔽₂^{10}` is covered monochromatically for `Q_5` by **`51`** affine sheets (narrowing `[49, 55]`
   to **`[49, 51]`**!).
3. `Q_7⁻¹(0) ⊆ 𝔽₂^{14}` is covered by **`82`** linear `7`-subspaces (vs Track 17's `96`), and
   `Q_9⁻¹(0) ⊆ 𝔽₂^{18}` is covered by **`274`** linear `9`-subspaces (vs Track 17's `384`)! -/
theorem ip_f2_b5_cover_le_20 :
    ∃ (W : Fin 20 → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ i, finrank (ZMod 2) (W i) = 5) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 5 w = 0) ∧
      (∀ z : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ i, z ∈ W i) := by
  have h20 : oddCoverUBF2 2 = 20 := oddCoverUBF2_eval.2.1
  obtain ⟨W, _, _, _, _, _, hdim, hQ, hcov⟩ := ip_f2_odd_fiber0_cover_ub_asymptotic_one (k := 2) (by omega)
  exact ⟨fun i => W (finCongr h20.symm i), fun i => hdim _, fun i => hQ _,
    fun z hz => by obtain ⟨i, hi⟩ := hcov z hz; exact ⟨finCongr h20 i, by simpa using hi⟩⟩

theorem ip_f2_b7_cover_le_82 :
    ∃ (W : Fin 82 → Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2))),
      (∀ i, finrank (ZMod 2) (W i) = 7) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 7 w = 0) ∧
      (∀ z : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2), hyperbolicQ (ZMod 2) 7 z = 0 → ∃ i, z ∈ W i) := by
  have h82 : oddCoverUBF2 3 = 82 := oddCoverUBF2_eval.2.2.1
  obtain ⟨W, _, _, _, _, _, hdim, hQ, hcov⟩ := ip_f2_odd_fiber0_cover_ub_asymptotic_one (k := 3) (by omega)
  exact ⟨fun i => W (finCongr h82.symm i), fun i => hdim _, fun i => hQ _,
    fun z hz => by obtain ⟨i, hi⟩ := hcov z hz; exact ⟨finCongr h82 i, by simpa using hi⟩⟩

theorem ip_f2_b9_cover_le_274 :
    ∃ (W : Fin 274 → Submodule (ZMod 2) ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2))),
      (∀ i, finrank (ZMod 2) (W i) = 9) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 9 w = 0) ∧
      (∀ z : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2), hyperbolicQ (ZMod 2) 9 z = 0 → ∃ i, z ∈ W i) := by
  have h274 : oddCoverUBF2 4 = 274 := oddCoverUBF2_eval.2.2.2.1
  obtain ⟨W, _, _, _, _, _, hdim, hQ, hcov⟩ := ip_f2_odd_fiber0_cover_ub_asymptotic_one (k := 4) (by omega)
  exact ⟨fun i => W (finCongr h274.symm i), fun i => hdim _, fun i => hQ _,
    fun z hz => by obtain ⟨i, hi⟩ := hcov z hz; exact ⟨finCongr h274 i, by simpa using hi⟩⟩

/-- **`[HEADLINE B2.7 — ASYMPTOTICALLY OPTIMAL FULL-CUBE MONOCHROMATIC COVER OVER 𝔽₂: ≤ 3 · 2^{2k} + 3 · 2^k - 1]`:**
For EVERY `k ≥ 1` (`b = 2k + 1 ≥ 3`), the entire Boolean cube `𝔽₂^{2(2k+1)}` is covered by
`oddCoverUBF2 k + (2^{2k+1} - 1) ≤ 3 · 2^{2k} + 3 · 2^k - 1` monochromatic affine sheets for `Q_{2k+1}`
(matching Track 17's lower bound `3 · 2^{2k} + 1` up to `O(2^{-k})` relative error)! -/
theorem ip_f2_odd_full_cube_cover_ub_asymptotic_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ (N : ℕ)
      (zOf : Fin N → (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))
      (WOf : Fin N → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))),
      N = oddCoverUBF2 k + (2 ^ (2 * k + 1) - 1) ∧
      N ≤ 3 * 2 ^ (2 * k) + 3 * 2 ^ k - 1 ∧
      (∀ i, ∃ val : ZMod 2, ∀ w ∈ WOf i, hyperbolicQ (ZMod 2) (2 * k + 1) (zOf i + w) = val) ∧
      (∀ p : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
        ∃ i, p ∈ affineSheetSet (zOf i) (WOf i)) := by
  classical
  obtain ⟨W0, _, _, hbd0, _, _, _, hQ0, hcov0⟩ := ip_f2_odd_fiber0_cover_ub_asymptotic_one hk
  obtain ⟨z1, W1, hQ1, hcov1⟩ := ip_f2_fiber1_cover_ub (b := 2 * k + 1) (by omega)
  let N := oddCoverUBF2 k + (2 ^ (2 * k + 1) - 1)
  have hcard : Fintype.card (Fin (oddCoverUBF2 k) ⊕ Fin (2 ^ (2 * k + 1) - 1)) = N := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hcard
  let zRaw : Fin (oddCoverUBF2 k) ⊕ Fin (2 ^ (2 * k + 1) - 1) → _
    | Sum.inl _ => 0
    | Sum.inr j => z1 j
  let WRaw : Fin (oddCoverUBF2 k) ⊕ Fin (2 ^ (2 * k + 1) - 1) → _
    | Sum.inl i => W0 i
    | Sum.inr j => W1 j
  have hN_le : N ≤ 3 * 2 ^ (2 * k) + 3 * 2 ^ k - 1 := by
    have hpow : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ']
    have hpos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ 2 (by omega)
    dsimp only [N]; omega
  refine ⟨N, fun i => zRaw (e.symm i), fun i => WRaw (e.symm i), rfl, hN_le, ?_, ?_⟩
  · intro i
    suffices ∀ α, ∃ val : ZMod 2, ∀ w ∈ WRaw α,
        hyperbolicQ (ZMod 2) (2 * k + 1) (zRaw α + w) = val from this (e.symm i)
    intro α
    cases α with
    | inl i0 => exact ⟨0, fun w hw => by simpa [zRaw, WRaw] using hQ0 i0 w hw⟩
    | inr i1 => exact ⟨1, fun w hw => hQ1 i1 w hw⟩
  · intro p
    rcases zmod2_eq_zero_or_one (hyperbolicQ (ZMod 2) (2 * k + 1) p) with h0 | h1
    · obtain ⟨i0, hi0⟩ := hcov0 p h0
      exact ⟨e (Sum.inl i0), by simpa [affineSheetSet, zRaw, WRaw] using hi0⟩
    · obtain ⟨i1, hi1⟩ := hcov1 p h1
      exact ⟨e (Sum.inr i1), by simpa [affineSheetSet, zRaw, WRaw] using hi1⟩

/-- Concrete `b = 5` full-cube corollary: `51` monochromatic affine sheets cover all of `𝔽₂^{10}`
for `Q_5` (bracketing Track 17's `49` lower bound to **`[49, 51]`**)! -/
theorem ip_f2_b5_full_cube_cover_le_51 :
    ∃ (zOf : Fin 51 → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
      (WOf : Fin 51 → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ i, ∃ val : ZMod 2, ∀ w ∈ WOf i, hyperbolicQ (ZMod 2) 5 (zOf i + w) = val) ∧
      (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), ∃ i, p ∈ affineSheetSet (zOf i) (WOf i)) := by
  obtain ⟨N, zOf, WOf, hN, _, hmono, hcov⟩ := ip_f2_odd_full_cube_cover_ub_asymptotic_one (k := 2) (by omega)
  have h51 : N = 51 := by rw [hN, oddCoverUBF2_eval.2.1]; norm_num
  exact ⟨fun i => zOf (finCongr h51.symm i), fun i => WOf (finCongr h51.symm i),
    fun i => hmono _, fun p => by obtain ⟨i, hi⟩ := hcov p; exact ⟨finCongr h51 i, by simpa using hi⟩⟩

end OddHyperbolicCovers

end RhoFloor.Frontier.Track20
