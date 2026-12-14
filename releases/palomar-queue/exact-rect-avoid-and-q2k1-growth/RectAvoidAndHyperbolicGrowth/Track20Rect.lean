module

public import RectAvoidAndHyperbolicGrowth.Defs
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
# Embedded Rectangular Matrix-Multiplication Surjectivity & Witnesses (`2 ≤ m < b`)

Self-contained pure-Mathlib4 foundation for rectangular `X * Yᵀ` codimension surjectivity
(`matmul_surjective_of_codim_le_b_sub_m_add_one`), avoiding sheet-cover lower bounds
(`matmul_rect_sheet_cover_lb`), zero-row avoiding witnesses
(`matmul_rect_zero_row_avoiding_witness`), and exact `m = 2` avoiding codimension
(`matmul_m2_rect_exact_min_avoid_codim`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RectAvoidAndHyperbolicGrowth.Proofs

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

end RectAvoidAndHyperbolicGrowth.Proofs
