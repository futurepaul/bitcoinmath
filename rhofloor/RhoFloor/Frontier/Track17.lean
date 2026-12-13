module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic

/-!
# Track 17 (`Track 12B` + `Track 14B`):
# Crossing the `h = n²/2` Polarized Compression Fence (`1/4 → 6 - 4√2`),
# Exact Avoiding-Codimension Classification of `X * Yᵀ`, & Universal Odd-`b` Hyperbolic Sheet Covers

100% self-contained Lean 4 formalization importing only Mathlib4
(zero `sorry`, zero custom `axiom`, zero `native_decide`;
axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`).

## Contents
- **Section 0 — Shared Linear Algebra Infrastructure:**
  - Nondegenerate alternating bilinear forms force **even dimension** over every field `K`
    (`alternating_nondegenerate_even_finrank`), plus rank-`≤ 2` alternating decomposition over `𝔽₂`.
- **Section 1 — `[FRONTIER A: Track 12B]` Crossing the `h = n²/2` Polarized Compression Fence:**
  - Single-side rank-drop (`stepB_single_side_rank_drop`, zero `GL_n` machinery, zero `+ 1` slack)
    + two-sided inner-cut linear correction (`stepB_two_sided_correction`).
  - **Row-Filtration Projection Back-Substitution (`row_filtration_backsub_proj`)** purely over `𝔽₂`.
  - **Hybrid Polarized Rectangular Step B (`polarized_hybrid_rect_extraction`)** and the
    **Beyond-`n²/2` Breakthrough (`polarized_hybrid_beyond_half_nsq`)** valid up to the exact
    analytic threshold **`h < (12 - 8√2) n² ≈ 0.68629 n²`** (`num² + 16 · den² > 24 · num · den`),
    plus concrete `h ≤ (2/3) n²` milestone and pure-`A` extraction all the way to **`h_A < n²`**.
  - **Subspace-to-MM Tensor-Rank Reduction (`track17_subspace_deg2_hybrid_tensor_rank_le`)**
    pushing Track 12's degree-3 / affine-stepped cubic-wire constant from **`1/4 = 0.25`** to
    **`6 - 4√2 ≈ 0.34315`** (under external `ω_{𝔽₂} = 9/4` and `m = o(n^{9/4})`).
  - **Sharp Algebraic Walls** (`oblivious_two_sided_pureA_wall_half_nsq`, `hybrid_balanced_parameter_wall`).
- **Section 2 — `[FRONTIER B1: Track 14B]` Exact Avoiding-Codimension Classification of `X * Yᵀ`:**
  - **Complete Codim-1 Classification Over Every Field `K` (`matmul_codim1_surjective_general`,
    `matmul_codim1_surjective_iff`):** Codim-1 hyperplanes are surjective onto `K^{m×m}` iff
    `(m, b) ≠ (1, 1)` and `¬(m = 2 ∧ b = 2 ∧ |K| = 2)`.
  - **Exact Square `m = b` Min Avoiding Codimension (`matmul_square_codim2_avoiding_witness`,
    `matmul_square_exact_min_avoid_codim`, `matmul_square_sheet_cover_lb_sq`):** Exact `2` (cover `≥ q²`)
    for all `m ≥ 3` (every `K`) and `m = 2` (`|K| ≥ 3`), strictly refuting tightness of `b - m + 1`.
  - **Universal Semi-Coupled `b - m + 1` Surjectivity Upgrade (`affine_sheet_contains_full_row_rank`,
    `matmul_surjective_codim_b_sub_m_add_one_of_uncoupled`):** Every codim-`(b - m + 1)` sheet with
    `π₁(W) ≠ ⊤ ∨ π₂(W) ≠ ⊤` is surjective for all `2 ≤ m ≤ b` over every field `K`.
- **Section 3 — `[FRONTIER B2: Track 14B]` Universal Odd-`b` Hyperbolic Sheet Covers:**
  - **Three-Disjoint Maximal-Isotropic Evenness Obstruction (`hyperbolic_three_disjoint_max_isotropic_even`).**
  - **Universal Odd-`b` Cover Lower Bound Over Every Finite Field `𝔽_q`
    (`hyperbolic_odd_fiber0_cover_lb_general`):** `cover(Q_{2k+1}⁻¹(0)) ≥ q^{2k} + 2` for every `k ≥ 1`.
  - **Pure-`ℤ` Walsh Bound & Odd-`b` Full-Cube Lower Bound (`ip_f2_odd_full_cube_cover_lb`):**
    `full_cube_cover(Q_{2k+1}) ≥ 3 · 2^{2k} + 1` (`13` at `b = 3`).
  - **All-Odd-`b` Explicit Upper Bound (`ip_f2_odd_fiber0_cover_ub`) & Exact `b = 3` Tightness
    (`ip_f2_b3_exact_covers`):** `cover(Q_{2k+1}⁻¹(0)) ≤ 3 · 2^{2k-1}` for every `k ≥ 1`,
    giving exact `6` (`Q_3⁻¹(0)`) and exact `13` (full cube `Q_3`) at `b = 3`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track17

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 0: Shared Alternating Bilinear Forms & Even Dimension Over Every Field `K` -/

section AlternatingForms

/-- Over **every** field `K` (characteristic `2` or odd), any finite-dimensional `K`-vector space `E`
admitting a nondegenerate alternating bilinear form `B : E →ₗ[K] E →ₗ[K] K` (`∀ v, B v v = 0`)
has **even dimension** (`Even (finrank K E)`). -/
theorem alternating_nondegenerate_even_finrank {K : Type*} [Field K] :
    ∀ (d : ℕ) {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E],
      finrank K E = d →
      ∀ (B : E →ₗ[K] E →ₗ[K] K),
        (∀ v : E, B v v = 0) →
        (∀ v : E, (∀ w : E, B v w = 0) → v = 0) →
        Even d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro E _ _ _ hd B halt hnd
    rcases d with _ | d'
    · exact ⟨0, rfl⟩
    · -- `finrank K E = d' + 1 > 0`, so pick `e₁ ≠ 0`.
      have hpos : 0 < finrank K E := by omega
      have hne_bot : (⊤ : Submodule K E) ≠ ⊥ := by
        intro hbot
        have h0 : finrank K E = 0 := by rw [← finrank_top (R := K) (M := E), hbot, finrank_bot]
        omega
      obtain ⟨e₁, -, he₁⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hskew : ∀ u v : E, B u v = -B v u := by
        intro u v
        have h0 := halt (u + v)
        simp only [map_add, LinearMap.add_apply, halt u, halt v, zero_add, add_zero] at h0
        exact eq_neg_of_add_eq_zero_right h0
      -- By nondegeneracy, `∃ e₂', B e₁ e₂' ≠ 0`; rescale so `B e₁ e₂ = 1`.
      have hex₂ : ∃ e₂' : E, B e₁ e₂' ≠ 0 := by
        by_contra hall; push Not at hall
        exact he₁ (hnd e₁ hall)
      obtain ⟨e₂', he₂'⟩ := hex₂
      let e₂ : E := (B e₁ e₂')⁻¹ • e₂'
      have hB12 : B e₁ e₂ = 1 := by simp [e₂, inv_mul_cancel₀ he₂']
      have hB21 : B e₂ e₁ = -1 := by rw [hskew e₂ e₁, hB12]
      -- Symplectic orthogonal complement `P⊥ = {w | B e₁ w = 0 ∧ B e₂ w = 0}`.
      let Pperp : Submodule K E :=
        { carrier := { w | B e₁ w = 0 ∧ B e₂ w = 0 }
          zero_mem' := by simp
          add_mem' := fun {u v} hu hv => ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
          smul_mem' := fun c {u} hu => ⟨by simp [hu.1], by simp [hu.2]⟩ }
      -- Explicit linear equivalence `E ≃ₗ[K] (K × K) × Pperp`!
      let projP : E → Pperp := fun v =>
        ⟨v - B v e₂ • e₁ + B v e₁ • e₂, by
          refine ⟨?_, ?_⟩
          · simp only [map_add, map_sub, map_smul, halt e₁, hB12, smul_eq_mul,
              mul_zero, mul_one, sub_zero]
            rw [hskew v e₁]; ring
          · simp only [map_add, map_sub, map_smul, halt e₂, hB21, smul_eq_mul,
              mul_zero, mul_neg, mul_one, add_zero]
            rw [hskew v e₂]; ring⟩
      let eSplit : E ≃ₗ[K] (K × K) × Pperp :=
        { toFun := fun v => ((B v e₂, -B v e₁), projP v)
          invFun := fun p => p.1.1 • e₁ + p.1.2 • e₂ + p.2.1
          map_add' := fun u v => by
            apply Prod.ext
            · apply Prod.ext
              · simp [map_add]
              · simp [map_add]; ring
            · apply Subtype.ext
              change (u + v) - B (u + v) e₂ • e₁ + B (u + v) e₁ • e₂ =
                (u - B u e₂ • e₁ + B u e₁ • e₂) + (v - B v e₂ • e₁ + B v e₁ • e₂)
              simp only [map_add, LinearMap.add_apply, add_smul]
              abel
          map_smul' := fun c u => by
            apply Prod.ext
            · apply Prod.ext <;> simp [map_smul]
            · apply Subtype.ext
              change c • u - B (c • u) e₂ • e₁ + B (c • u) e₁ • e₂ =
                c • (u - B u e₂ • e₁ + B u e₁ • e₂)
              simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, smul_add, smul_sub]
          left_inv := fun v => by
            change B v e₂ • e₁ + (-B v e₁) • e₂ + (v - B v e₂ • e₁ + B v e₁ • e₂) = v
            rw [neg_smul]; abel
          right_inv := fun ⟨⟨a, b⟩, ⟨w, hw⟩⟩ => by
            apply Prod.ext
            · apply Prod.ext
              · change B (a • e₁ + b • e₂ + w) e₂ = a
                simp [halt e₂, hB12, hskew w e₂, hw.2]
              · change -B (a • e₁ + b • e₂ + w) e₁ = b
                simp [halt e₁, hB21, hskew w e₁, hw.1]
            · apply Subtype.ext
              change (a • e₁ + b • e₂ + w) - B (a • e₁ + b • e₂ + w) e₂ • e₁ +
                B (a • e₁ + b • e₂ + w) e₁ • e₂ = w
              have h1 : B (a • e₁ + b • e₂ + w) e₂ = a := by simp [halt e₂, hB12, hskew w e₂, hw.2]
              have h2 : B (a • e₁ + b • e₂ + w) e₁ = -b := by simp [halt e₁, hB21, hskew w e₁, hw.1]
              rw [h1, h2, neg_smul]; abel }
      have hdim_split : finrank K E = 2 + finrank K Pperp := by
        have h1 := eSplit.finrank_eq
        rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h1
        omega
      -- Restrict `B` to `Pperp`: still alternating and nondegenerate!
      let B' : Pperp →ₗ[K] Pperp →ₗ[K] K :=
        { toFun := fun u => (B u.1).comp Pperp.subtype
          map_add' := fun u₁ u₂ => by ext v; simp
          map_smul' := fun c u => by ext v; simp }
      have hB'_alt : ∀ u : Pperp, B' u u = 0 := fun u => halt u.1
      have hB'_nd : ∀ u : Pperp, (∀ v : Pperp, B' u v = 0) → u = 0 := by
        intro u hu
        apply Subtype.ext
        apply hnd u.1
        intro w
        have hdecomp : w = B w e₂ • e₁ - B w e₁ • e₂ + (projP w).1 := by
          change w = B w e₂ • e₁ - B w e₁ • e₂ + (w - B w e₂ • e₁ + B w e₁ • e₂)
          abel
        have hu1 : B u.1 e₁ = 0 := by rw [hskew u.1 e₁, u.2.1, neg_zero]
        have hu2 : B u.1 e₂ = 0 := by rw [hskew u.1 e₂, u.2.2, neg_zero]
        have huw' : B u.1 (projP w).1 = 0 := hu (projP w)
        calc B u.1 w
            = B u.1 (B w e₂ • e₁ - B w e₁ • e₂ + (projP w).1) := by rw [← hdecomp]
          _ = B w e₂ * B u.1 e₁ - B w e₁ * B u.1 e₂ + B u.1 (projP w).1 := by
              simp [map_add, map_sub, map_smul]
          _ = 0 := by rw [hu1, hu2, huw']; ring
      have hlt : finrank K Pperp < d' + 1 := by omega
      have heven' : Even (finrank K Pperp) := ih (finrank K Pperp) hlt rfl B' hB'_alt hB'_nd
      rcases heven' with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩

/-- Over `𝔽₂`, any alternating bilinear form `B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2` whose range
(as a linear map `E →ₗ (E →ₗ ZMod 2)`) has `finrank ≤ 2` is of the form
`L₁ x * L₂ y + L₂ x * L₁ y`. -/
lemma alternating_rank_le_two_decomp {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (halt : ∀ v : E, B v v = 0)
    (hrk : finrank (ZMod 2) (LinearMap.range B) ≤ 2) :
    ∃ L₁ L₂ : E →ₗ[ZMod 2] ZMod 2,
      ∀ x y : E, B x y = L₁ x * L₂ y + L₂ x * L₁ y := by
  have hsymm : ∀ x y : E, B x y = B y x := by
    intro x y
    have h0 := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h0
    have h2 : ∀ z : ZMod 2, z + z = 0 := by intro z; fin_cases z <;> rfl
    calc B x y = B x y + (B y x + B y x) := by rw [h2, add_zero]
      _ = (B y x + B x y) + B y x := by ring
      _ = B y x := by rw [h0, zero_add]
  by_cases h0 : ∀ x y : E, B x y = 0
  · exact ⟨0, 0, fun x y => by simp [h0 x y]⟩
  · push Not at h0
    obtain ⟨e₁, e₂, hne⟩ := h0
    have h1 : B e₁ e₂ = 1 := by
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact (hz2 (B e₁ e₂)).resolve_left hne
    have h21 : B e₂ e₁ = 1 := by rw [hsymm, h1]
    -- Show `B e₁` and `B e₂` span `LinearMap.range B`!
    let S : Submodule (ZMod 2) (E →ₗ[ZMod 2] ZMod 2) := Submodule.span (ZMod 2) {B e₁, B e₂}
    have hS_le : S ≤ LinearMap.range B := by
      refine Submodule.span_le.mpr ?_
      intro φ hφ
      rcases hφ with rfl | rfl
      · exact ⟨e₁, rfl⟩
      · exact ⟨e₂, rfl⟩
    have hS_dim : finrank (ZMod 2) S = 2 := by
      have hind : LinearIndependent (ZMod 2) (![B e₁, B e₂] : Fin 2 → (E →ₗ[ZMod 2] ZMod 2)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hge₁ := LinearMap.congr_fun hg e₁
        have hge₂ := LinearMap.congr_fun hg e₂
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
          halt e₁, halt e₂, h1, h21, mul_zero, mul_one, zero_add, add_zero] at hge₁ hge₂
        intro i; fin_cases i
        · exact hge₂
        · exact hge₁
      have hsp : Submodule.span (ZMod 2) (Set.range (![B e₁, B e₂] : Fin 2 → (E →ₗ[ZMod 2] ZMod 2))) = S := by
        congr 1; ext φ
        simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [← hsp, finrank_span_eq_card hind, Fintype.card_fin]
    have hS_eq : S = LinearMap.range B :=
      Submodule.eq_of_le_of_finrank_eq hS_le (le_antisymm (Submodule.finrank_mono hS_le) (by omega))
    -- Every `B x` is a linear combination `a • B e₁ + b • B e₂`; evaluating at `e₂, e₁` gives `a = B x e₂, b = B x e₁`!
    refine ⟨B e₂, B e₁, fun x y => ?_⟩
    have hmem : B x ∈ S := hS_eq.symm ▸ ⟨x, rfl⟩
    rw [Submodule.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have ha : a = B x e₂ := by
      have h := LinearMap.congr_fun hab e₂
      simp [halt e₂, h1] at h
      exact h
    have hb : b = B x e₁ := by
      have h := LinearMap.congr_fun hab e₁
      simp [halt e₁, h21] at h
      exact h
    have hy := LinearMap.congr_fun hab y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ha, hb] at hy
    rw [← hy, hsymm x e₂, hsymm x e₁]

end AlternatingForms

/-! ## Section 1: `[FRONTIER A: Track 12B]` Crossing `h = n²/2` in Polarized `MM_n` Compression (`1/4 → 6 - 4√2`) -/

section PolarizedHybrid

/-! ### 1.1 Basic `ZMod 2` / `Bool` / Matrix / Circuit / Tensor-Rank Foundation (Aligned with `Track12.lean`) -/

def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl
lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by fin_cases x <;> rfl
lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by rw [sub_eq_add_neg, zmod2_neg_eq]
lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

lemma boolToZ2_z2ToBool (z : ZMod 2) : boolToZ2 (z2ToBool z) = z := by fin_cases z <;> rfl
lemma z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by cases b <;> rfl
lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> rfl
lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> rfl

/-- Pure-`ℤ` sign `(-1)^x` for `x : ZMod 2`. -/
def z2Sign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

lemma z2Sign_zero : z2Sign 0 = 1 := rfl
lemma z2Sign_one : z2Sign 1 = -1 := rfl

lemma z2Sign_add (a b : ZMod 2) : z2Sign (a + b) = z2Sign a * z2Sign b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma z2Sign_sq (a : ZMod 2) : z2Sign a * z2Sign a = 1 := by
  fin_cases a <;> rfl

lemma sum_z2Sign_linear_eq_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (L : E →ₗ[ZMod 2] ZMod 2) (hL : L ≠ 0) :
    ∑ x : E, z2Sign (L x) = 0 := by
  have hex : ∃ v : E, L v = 1 := by
    by_contra h; push Not at h
    apply hL; ext x
    rcases zmod2_eq_zero_or_one (L x) with hx | hx
    · exact hx
    · exact absurd hx (h x)
  obtain ⟨v, hv⟩ := hex
  have hshift : ∑ x : E, z2Sign (L x) = -(∑ x : E, z2Sign (L x)) := by
    calc ∑ x : E, z2Sign (L x)
        = ∑ x : E, z2Sign (L (x + v)) :=
            (Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _ => rfl)).symm
      _ = ∑ x : E, (-1 : ℤ) * z2Sign (L x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_add, hv, z2Sign_add, z2Sign_one]; ring
      _ = -(∑ x : E, z2Sign (L x)) := by rw [← Finset.mul_sum]; ring
  omega

/-- Multiplicative complexity circuit model (aligned identically with `Track12.lean`). -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

def MCAffine.evalZ2 {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : ZMod 2 :=
  boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (v i)

def MCAffine.eval {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : Bool :=
  z2ToBool (a.evalZ2 v)

structure MCGate (n g : ℕ) : Type where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)

inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)

structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

def MCProgram.allWires {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (Fin n → Bool) → Fin (n + g) → Bool
  | 0, .empty, x => x
  | _ + 1, .gate prev line, x =>
      let w := prev.allWires x
      Fin.snoc w (line.lhs.eval w && line.rhs.eval w)

def MCProgram.wireZ2 {n g : ℕ} (P : MCProgram n g) (i : Fin (n + g))
    (x : Fin n → ZMod 2) : ZMod 2 :=
  boolToZ2 (P.allWires (fun j => z2ToBool (x j)) i)

def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.program.allWires x)

def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

def f2MMRect (p k q : ℕ) (x : Fin (p * k + k * q) → Bool) : Fin (p * q) → Bool := fun idx =>
  if hq : 0 < q then
    let i := idx.1 / q
    let j := idx.1 % q
    have hi : i < p := Nat.div_lt_of_lt_mul (mul_comm p q ▸ idx.isLt)
    have hj : j < q := Nat.mod_lt _ hq
    (List.finRange k).foldl
      (fun acc r =>
        xor acc (x (Fin.castAdd (k * q) ⟨i * k + r.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (i * k))
            (Nat.succ_mul i k ▸ Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi))⟩) &&
        x (Fin.natAdd (p * k) ⟨r.1 * q + j,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r.1 * q))
            (Nat.succ_mul r.1 q ▸ Nat.mul_le_mul_right q (Nat.succ_le_of_lt r.isLt))⟩)))
      false
  else false

abbrev f2MM (n : ℕ) : (Fin (n * n + n * n) → Bool) → Fin (n * n) → Bool := f2MMRect n n n

lemma foldl_xor_eq_sum {k : ℕ} (g : Fin k → Bool) :
    ∀ (l : List (Fin k)) (init : Bool),
      boolToZ2 (l.foldl (fun acc r => xor acc (g r)) init) =
        boolToZ2 init + (l.map fun r => boolToZ2 (g r)).sum := by
  intro l; induction l with
  | nil => intro init; simp
  | cons a t ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToZ2_xor, add_assoc]

def matRectIdxEquiv (p q : ℕ) : Fin p × Fin q ≃ Fin (p * q) := finProdFinEquiv
def matRectIdx {p q : ℕ} (i : Fin p) (j : Fin q) : Fin (p * q) := matRectIdxEquiv p q (i, j)
def matIdx {n : ℕ} (i j : Fin n) : Fin (n * n) := matRectIdx i j

lemma matRectIdx_val {p q : ℕ} (i : Fin p) (j : Fin q) : (matRectIdx i j).1 = i.1 * q + j.1 := by
  simp [matRectIdx, matRectIdxEquiv, finProdFinEquiv]; ring

def matRectFlattenEquiv (p q : ℕ) :
    Matrix (Fin p) (Fin q) (ZMod 2) ≃ₗ[ZMod 2] (Fin (p * q) → ZMod 2) where
  toFun A idx := let ij := (matRectIdxEquiv p q).symm idx; A ij.1 ij.2
  invFun v i j := v (matRectIdx i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext i j; simp [matRectIdx]
  right_inv v := by funext idx; simp [matRectIdx]

lemma matRectFlattenEquiv_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) (ZMod 2)) (i : Fin p) (j : Fin q) :
    matRectFlattenEquiv p q A (matRectIdx i j) = A i j := by
  change A ((matRectIdxEquiv p q).symm (matRectIdxEquiv p q (i, j))).1
      ((matRectIdxEquiv p q).symm (matRectIdxEquiv p q (i, j))).2 = A i j
  simp

lemma matRectFlattenEquiv_symm_apply {p q : ℕ} (v : Fin (p * q) → ZMod 2) (i : Fin p) (j : Fin q) :
    (matRectFlattenEquiv p q).symm v i j = v (matRectIdx i j) := rfl

def matFlattenEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) ≃ₗ[ZMod 2] (Fin (n * n) → ZMod 2) :=
  matRectFlattenEquiv n n

def packMatRectPair (p k q : ℕ) :
    (Matrix (Fin p) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin q) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (p * k + k * q) → ZMod 2) where
  toFun AB idx :=
    if h : idx.1 < p * k then
      matRectFlattenEquiv p k AB.1 ⟨idx.1, h⟩
    else
      matRectFlattenEquiv k q AB.2 ⟨idx.1 - p * k, by omega⟩
  invFun z :=
    ((matRectFlattenEquiv p k).symm (fun i => z (Fin.castAdd (k * q) i)),
     (matRectFlattenEquiv k q).symm (fun j => z (Fin.natAdd (p * k) j)))
  map_add' AB₁ AB₂ := by
    funext idx; by_cases h : idx.1 < p * k <;> simp [h]
  map_smul' c AB := by
    funext idx; by_cases h : idx.1 < p * k <;> simp [h]
  left_inv AB := by
    apply Prod.ext
    · ext i j; dsimp only
      rw [matRectFlattenEquiv_symm_apply]
      have hlt : (Fin.castAdd (k * q) (matRectIdx i j)).1 < p * k := (matRectIdx i j).isLt
      simp only [hlt, ↓reduceDIte]
      exact matRectFlattenEquiv_apply AB.1 i j
    · ext i j; dsimp only
      rw [matRectFlattenEquiv_symm_apply]
      have hge : ¬ (p * k + (matRectIdx i j).1 < p * k) := by omega
      simp only [Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      exact matRectFlattenEquiv_apply AB.2 i j
  right_inv z := by
    funext idx
    by_cases h : idx.1 < p * k
    · simp only [h, ↓reduceDIte]
      have h1 : (matRectFlattenEquiv p k) ((matRectFlattenEquiv p k).symm (fun i => z (Fin.castAdd (k * q) i)))
          ⟨idx.1, h⟩ = z (Fin.castAdd (k * q) ⟨idx.1, h⟩) :=
        congrFun ((matRectFlattenEquiv p k).apply_symm_apply _) ⟨idx.1, h⟩
      rw [h1]; exact congrArg z (Fin.ext rfl)
    · simp only [h, ↓reduceDIte]
      have h1 : (matRectFlattenEquiv k q) ((matRectFlattenEquiv k q).symm (fun j => z (Fin.natAdd (p * k) j)))
          ⟨idx.1 - p * k, by omega⟩ = z (Fin.natAdd (p * k) ⟨idx.1 - p * k, by omega⟩) :=
        congrFun ((matRectFlattenEquiv k q).apply_symm_apply _) ⟨idx.1 - p * k, by omega⟩
      rw [h1]; exact congrArg z (Fin.ext (by simp; omega))

def packMatPair (n : ℕ) :
    (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (n * n + n * n) → ZMod 2) :=
  packMatRectPair n n n

lemma packMatRectPair_symm_single_left {p k q : ℕ} (a : Fin p) (b : Fin k) :
    (packMatRectPair p k q).symm (Pi.single (Fin.castAdd (k * q) (matRectIdx a b)) 1) =
      (Matrix.single a b 1, 0) := by
  apply Prod.ext
  · ext i j
    change (matRectFlattenEquiv p k).symm _ i j = _
    rw [matRectFlattenEquiv_symm_apply]
    simp only [Pi.single_apply, Matrix.single, Matrix.of_apply]
    by_cases h : a = i ∧ b = j
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : Fin.castAdd (k * q) (matRectIdx i j) ≠ Fin.castAdd (k * q) (matRectIdx a b) := by
        intro heq
        have h1 : matRectIdx i j = matRectIdx a b := Fin.ext (by simpa using congrArg Fin.val heq)
        have h2 := (matRectIdxEquiv p k).injective h1
        exact h ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩
      simp [h, hne]
  · ext i j
    change (matRectFlattenEquiv k q).symm _ i j = 0
    rw [matRectFlattenEquiv_symm_apply]
    have hne : Fin.natAdd (p * k) (matRectIdx i j) ≠ Fin.castAdd (k * q) (matRectIdx a b) := by
      intro heq
      have h1 := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      have := (matRectIdx a b).isLt
      omega
    simp [hne]

lemma packMatRectPair_symm_single_right {p k q : ℕ} (c : Fin k) (d : Fin q) :
    (packMatRectPair p k q).symm (Pi.single (Fin.natAdd (p * k) (matRectIdx c d)) 1) =
      (0, Matrix.single c d 1) := by
  apply Prod.ext
  · ext i j
    change (matRectFlattenEquiv p k).symm _ i j = 0
    rw [matRectFlattenEquiv_symm_apply]
    have hne : Fin.castAdd (k * q) (matRectIdx i j) ≠ Fin.natAdd (p * k) (matRectIdx c d) := by
      intro heq
      have h1 := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      have := (matRectIdx i j).isLt
      omega
    simp [hne]
  · ext i j
    change (matRectFlattenEquiv k q).symm _ i j = _
    rw [matRectFlattenEquiv_symm_apply]
    simp only [Pi.single_apply, Matrix.single, Matrix.of_apply]
    by_cases h : c = i ∧ d = j
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : Fin.natAdd (p * k) (matRectIdx i j) ≠ Fin.natAdd (p * k) (matRectIdx c d) := by
        intro heq
        have h1 : matRectIdx i j = matRectIdx c d := Fin.ext (by
          have := congrArg Fin.val heq; simp at this; exact this)
        have h2 := (matRectIdxEquiv k q).injective h1
        exact h ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩
      simp [h, hne]

lemma boolToZ2_f2MM_packMatPair {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    boolToZ2 (f2MM n (fun k => z2ToBool (packMatPair n (A, B) k)) (matIdx i j)) = (A * B) i j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold f2MM f2MMRect
  simp only [hn, ↓reduceDIte]
  have hval : (matIdx i j).1 = i.1 * n + j.1 := matRectIdx_val i j
  have hdiv : (matIdx i j).1 / n = i.1 := by
    rw [hval, mul_comm i.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (matIdx i j).1 % n = j.1 := by
    rw [hval, mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [foldl_xor_eq_sum]
  have hf0 : boolToZ2 false = 0 := rfl
  rw [hf0, zero_add, ← Fin.sum_univ_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [boolToZ2_and, boolToZ2_z2ToBool, boolToZ2_z2ToBool]
  congr 1
  · have hidx : (⟨(matIdx i j).1 / n * n + r.1, by
        rw [hdiv]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (i.1 * n))
          (Nat.succ_mul i.1 n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt))⟩ : Fin (n * n)) =
        matRectIdx i r := Fin.ext (by simp [hdiv, matRectIdx_val])
    have hlt : (Fin.castAdd (n * n) (matRectIdx i r)).1 < n * n := (matRectIdx i r).isLt
    change packMatPair n (A, B) (Fin.castAdd (n * n) _) = A i r
    rw [hidx]
    change (if h : (Fin.castAdd (n * n) (matRectIdx i r)).1 < n * n then
      matRectFlattenEquiv n n A ⟨(Fin.castAdd (n * n) (matRectIdx i r)).1, h⟩ else _) = A i r
    simp only [hlt, ↓reduceDIte]
    exact matRectFlattenEquiv_apply A i r
  · have hidx : (⟨r.1 * n + (matIdx i j).1 % n, by
        rw [hmod]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (r.1 * n))
          (Nat.succ_mul r.1 n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt r.isLt))⟩ : Fin (n * n)) =
        matRectIdx r j := Fin.ext (by simp [hmod, matRectIdx_val])
    have hge : ¬ (n * n + (matRectIdx r j).1 < n * n) := by omega
    change packMatPair n (A, B) (Fin.natAdd (n * n) _) = B r j
    rw [hidx]
    change (if h : (Fin.natAdd (n * n) (matRectIdx r j)).1 < n * n then _ else
      matRectFlattenEquiv n n B ⟨(Fin.natAdd (n * n) (matRectIdx r j)).1 - n * n, by omega⟩) = B r j
    simp only [Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    exact matRectFlattenEquiv_apply B r j

/-- Formal bilinear tensor decomposition of rectangular `MM_{p, k, q}` over `𝔽₂`. -/
structure F2MMRectBilinearDecomp (p k q R : ℕ) : Type where
  U : Fin R → Fin p → Fin k → ZMod 2
  V : Fin R → Fin k → Fin q → ZMod 2
  W : Fin R → Fin p → Fin q → ZMod 2
  spec : ∀ (i : Fin p) (j : Fin q) (a : Fin p) (b : Fin k) (c : Fin k) (d : Fin q),
    ∑ t : Fin R, U t a b * V t c d * W t i j =
      if i = a ∧ b = c ∧ d = j then 1 else 0

def f2MMRectBilinearDecomp_schoolbook (p k q : ℕ) : F2MMRectBilinearDecomp p k q (p * k * q) :=
  let e : Fin (p * k * q) ≃ (Fin p × Fin k) × Fin q :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin q)))
  { U := fun t a b => if (e t).1.1 = a ∧ (e t).1.2 = b then 1 else 0
    V := fun t c d => if (e t).1.2 = c ∧ (e t).2 = d then 1 else 0
    W := fun t i j => if (e t).1.1 = i ∧ (e t).2 = j then 1 else 0
    spec := fun i j a b c d => by
      rw [← Equiv.sum_comp e.symm]
      by_cases h : i = a ∧ b = c ∧ d = j
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single ((i, b), d)]
        · simp
        · intro x _ hx
          simp only [Equiv.apply_symm_apply]
          by_cases h1 : x.1.1 = i ∧ x.1.2 = b
          · by_cases h2 : x.1.2 = b ∧ x.2 = d
            · exact absurd (Prod.ext (Prod.ext h1.1 h1.2) h2.2) hx
            · simp [h2]
          · simp [h1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        simp only [Equiv.apply_symm_apply]
        by_cases h1 : x.1.1 = a ∧ x.1.2 = b
        · by_cases h2 : x.1.2 = c ∧ x.2 = d
          · by_cases h3 : x.1.1 = i ∧ x.2 = j
            · exact absurd ⟨h3.1.symm.trans h1.1, h1.2.symm.trans h2.1, h2.2.symm.trans h3.2⟩ h
            · simp [h3]
          · simp [h2]
        · simp [h1] }

open Classical in
noncomputable def f2MMRectTensorRank (p k q : ℕ) : ℕ :=
  Nat.find (⟨p * k * q, ⟨f2MMRectBilinearDecomp_schoolbook p k q⟩⟩ :
    ∃ R, Nonempty (F2MMRectBilinearDecomp p k q R))

noncomputable abbrev f2MMTensorRank (n : ℕ) : ℕ := f2MMRectTensorRank n n n

open Classical in
noncomputable def f2MMRectTensorRank_decomp (p k q : ℕ) :
    F2MMRectBilinearDecomp p k q (f2MMRectTensorRank p k q) :=
  Classical.choice (Nat.find_spec (⟨p * k * q, ⟨f2MMRectBilinearDecomp_schoolbook p k q⟩⟩ :
    ∃ R, Nonempty (F2MMRectBilinearDecomp p k q R)))

open Classical in
lemma f2MMRectTensorRank_le_of_decomp {p k q R : ℕ} (D : F2MMRectBilinearDecomp p k q R) :
    f2MMRectTensorRank p k q ≤ R :=
  Nat.find_min' (⟨p * k * q, ⟨f2MMRectBilinearDecomp_schoolbook p k q⟩⟩ :
    ∃ R, Nonempty (F2MMRectBilinearDecomp p k q R)) ⟨D⟩

lemma f2MMRectTensorRank_cyclic (p k q : ℕ) :
    f2MMRectTensorRank p k q = f2MMRectTensorRank k q p := by
  have hcyc : ∀ a b c : ℕ, f2MMRectTensorRank b c a ≤ f2MMRectTensorRank a b c := fun a b c => by
    let D := f2MMRectTensorRank_decomp a b c
    exact f2MMRectTensorRank_le_of_decomp
      { U := fun t i j => D.V t i j
        V := fun t j l => D.W t l j
        W := fun t i l => D.U t l i
        spec := fun i l x y z w => by
          have heq : (∑ t : Fin (f2MMRectTensorRank a b c),
              D.V t x y * D.W t w z * D.U t l i) =
              ∑ t : Fin (f2MMRectTensorRank a b c),
              D.U t l i * D.V t x y * D.W t w z := by
            refine Finset.sum_congr rfl fun t _ => by ring
          rw [heq, D.spec]
          by_cases h1 : i = x ∧ y = z ∧ w = l
          · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
          · have h2 : ¬ (w = l ∧ i = x ∧ y = z) := fun ⟨a1, a2, a3⟩ => h1 ⟨a2, a3, a1⟩
            simp [h1, h2] }
  exact le_antisymm (le_trans (hcyc q p k) (hcyc k q p)) (hcyc p k q)

lemma f2MMRectTensorRank_kron_le (p₁ k₁ q₁ p₂ k₂ q₂ : ℕ) :
    f2MMRectTensorRank (p₁ * p₂) (k₁ * k₂) (q₁ * q₂) ≤
      f2MMRectTensorRank p₁ k₁ q₁ * f2MMRectTensorRank p₂ k₂ q₂ := by
  let D₁ := f2MMRectTensorRank_decomp p₁ k₁ q₁
  let D₂ := f2MMRectTensorRank_decomp p₂ k₂ q₂
  let R₁ := f2MMRectTensorRank p₁ k₁ q₁
  let R₂ := f2MMRectTensorRank p₂ k₂ q₂
  let eR : Fin (R₁ * R₂) ≃ Fin R₁ × Fin R₂ := finProdFinEquiv.symm
  let eP : Fin (p₁ * p₂) ≃ Fin p₁ × Fin p₂ := finProdFinEquiv.symm
  let eK : Fin (k₁ * k₂) ≃ Fin k₁ × Fin k₂ := finProdFinEquiv.symm
  let eQ : Fin (q₁ * q₂) ≃ Fin q₁ × Fin q₂ := finProdFinEquiv.symm
  exact f2MMRectTensorRank_le_of_decomp
    { U := fun t a b => D₁.U (eR t).1 (eP a).1 (eK b).1 * D₂.U (eR t).2 (eP a).2 (eK b).2
      V := fun t c d => D₁.V (eR t).1 (eK c).1 (eQ d).1 * D₂.V (eR t).2 (eK c).2 (eQ d).2
      W := fun t i j => D₁.W (eR t).1 (eP i).1 (eQ j).1 * D₂.W (eR t).2 (eP i).2 (eQ j).2
      spec := fun i j a b c d => by
        rw [← Equiv.sum_comp eR.symm, Fintype.sum_prod_type]
        have hfac : (∑ t₁ : Fin R₁, ∑ t₂ : Fin R₂,
            (D₁.U t₁ (eP a).1 (eK b).1 * D₂.U t₂ (eP a).2 (eK b).2) *
            (D₁.V t₁ (eK c).1 (eQ d).1 * D₂.V t₂ (eK c).2 (eQ d).2) *
            (D₁.W t₁ (eP i).1 (eQ j).1 * D₂.W t₂ (eP i).2 (eQ j).2)) =
            (∑ t₁ : Fin R₁, D₁.U t₁ (eP a).1 (eK b).1 * D₁.V t₁ (eK c).1 (eQ d).1 * D₁.W t₁ (eP i).1 (eQ j).1) *
            (∑ t₂ : Fin R₂, D₂.U t₂ (eP a).2 (eK b).2 * D₂.V t₂ (eK c).2 (eQ d).2 * D₂.W t₂ (eP i).2 (eQ j).2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₂ _ => by ring
        simp only [Equiv.apply_symm_apply]
        rw [hfac, D₁.spec, D₂.spec]
        by_cases h : i = a ∧ b = c ∧ d = j
        · rcases h with ⟨rfl, rfl, rfl⟩; simp
        · have hnot : ¬ ((eP i).1 = (eP a).1 ∧ (eK b).1 = (eK c).1 ∧ (eQ d).1 = (eQ j).1) ∨
              ¬ ((eP i).2 = (eP a).2 ∧ (eK b).2 = (eK c).2 ∧ (eQ d).2 = (eQ j).2) := by
            by_contra hboth; push Not at hboth; apply h
            exact ⟨eP.injective (Prod.ext hboth.1.1 hboth.2.1),
              eK.injective (Prod.ext hboth.1.2.1 hboth.2.2.1),
              eQ.injective (Prod.ext hboth.1.2.2 hboth.2.2.2)⟩
          rcases hnot with h1 | h2
          · simp [h, h1]
          · simp [h, h2] }

/-- Exact cyclic-Kronecker cube bound: `R_{𝔽₂}(MM_{p * k * q}) ≤ (R_{𝔽₂}(MM_{p, k, q}))^3`. -/
theorem f2MMTensorRank_cube_le_rect (p k q : ℕ) :
    f2MMTensorRank (p * k * q) ≤ (f2MMRectTensorRank p k q) ^ 3 := by
  have h1 := f2MMRectTensorRank_kron_le p k q k q p
  have h2 := f2MMRectTensorRank_kron_le (p * k) (k * q) (q * p) q p k
  have hc1 : f2MMRectTensorRank k q p = f2MMRectTensorRank p k q := (f2MMRectTensorRank_cyclic p k q).symm
  have hc2 : f2MMRectTensorRank q p k = f2MMRectTensorRank p k q := f2MMRectTensorRank_cyclic q p k
  have hdim1 : k * q * p = p * k * q := by ring
  have hdim2 : q * p * k = p * k * q := by ring
  have hle : f2MMRectTensorRank (p * k * q) (k * q * p) (q * p * k) ≤ (f2MMRectTensorRank p k q) ^ 3 := by
    calc f2MMRectTensorRank (p * k * q) (k * q * p) (q * p * k)
        ≤ f2MMRectTensorRank (p * k) (k * q) (q * p) * f2MMRectTensorRank q p k := h2
      _ ≤ (f2MMRectTensorRank p k q * f2MMRectTensorRank k q p) * f2MMRectTensorRank q p k :=
          Nat.mul_le_mul_right _ h1
      _ = (f2MMRectTensorRank p k q) ^ 3 := by rw [hc1, hc2]; ring
  rwa [hdim1, hdim2] at hle

/-! ### 1.2 Discrete Derivatives, `IsDegLe`, Pure-`ℤ` Walsh Degree-2 Polar Bridge, & Circuit Pullback -/

def f2Deriv {E : Type*} [AddCommGroup E] (a : E) (f : E → ZMod 2) : E → ZMod 2 :=
  fun x => f (x + a) + f x

def f2DerivIter {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ}, (Fin k → E) → (E → ZMod 2) → (E → ZMod 2)
  | 0, _, f => f
  | _ + 1, dirs, f => f2Deriv (dirs 0) (f2DerivIter (fun i => dirs i.succ) f)

def IsDegLe {E : Type*} [AddCommGroup E] (d : ℕ) (f : E → ZMod 2) : Prop :=
  ∀ (dirs : Fin (d + 1) → E) (x : E), f2DerivIter dirs f x = 0

def IsDegLeProgram {n g : ℕ} (d : ℕ) (P : MCProgram n g) : Prop :=
  ∀ i : Fin (n + g), IsDegLe d (P.wireZ2 i)

def polarForm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) : ZMod 2 :=
  f (x + y) + f x + f y + f 0

lemma f2Deriv_const {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) :
    f2Deriv a (fun _ => c) = 0 := by
  funext x; exact zmod2_add_self c

lemma f2Deriv_add {E : Type*} [AddCommGroup E] (a : E) (f g : E → ZMod 2) :
    f2Deriv a (f + g) = f2Deriv a f + f2Deriv a g := by
  funext x; simp [f2Deriv]; ring

lemma f2Deriv_smul {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) (f : E → ZMod 2) :
    f2Deriv a (fun x => c * f x) = fun x => c * f2Deriv a f x := by
  funext x; simp [f2Deriv, mul_add]

lemma f2DerivIter_zero {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (dirs : Fin k → E), f2DerivIter dirs (0 : E → ZMod 2) = 0
  | 0, _ => rfl
  | _ + 1, dirs => by simp only [f2DerivIter, f2DerivIter_zero]; funext x; simp [f2Deriv]

lemma f2DerivIter_add {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (dirs : Fin k → E) (f g : E → ZMod 2),
      f2DerivIter dirs (f + g) = f2DerivIter dirs f + f2DerivIter dirs g
  | 0, _, _, _ => rfl
  | _ + 1, dirs, f, g => by simp [f2DerivIter, f2DerivIter_add, f2Deriv_add]

lemma f2DerivIter_smul {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (dirs : Fin k → E) (c : ZMod 2) (f : E → ZMod 2),
      f2DerivIter dirs (fun x => c * f x) = fun x => c * f2DerivIter dirs f x
  | 0, _, _, _ => rfl
  | _ + 1, dirs, c, f => by simp [f2DerivIter, f2DerivIter_smul, f2Deriv_smul]

lemma f2DerivIter_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] (Φ : E →ₗ[ZMod 2] E') :
    ∀ {k : ℕ} (dirs : Fin k → E) (f : E' → ZMod 2) (x : E),
      f2DerivIter dirs (fun z => f (Φ z)) x = f2DerivIter (fun i => Φ (dirs i)) f (Φ x)
  | 0, _, _, _ => rfl
  | _ + 1, dirs, f, x => by
      simp only [f2DerivIter, f2Deriv]
      rw [f2DerivIter_comp_linear Φ, f2DerivIter_comp_linear Φ, map_add]

lemma isDegLe_const {E : Type*} [AddCommGroup E] (d : ℕ) (c : ZMod 2) :
    IsDegLe d (fun _ : E => c) := by
  induction d with
  | zero => intro dirs x; simp [f2DerivIter, f2Deriv, zmod2_add_self]
  | succ d ih =>
      intro dirs x
      have h0 : f2DerivIter (fun i : Fin (d + 1) => dirs i.succ) (fun _ : E => c) = 0 :=
        funext fun y => ih (fun i => dirs i.succ) y
      change f2Deriv (dirs 0) (f2DerivIter (fun i : Fin (d + 1) => dirs i.succ) (fun _ : E => c)) x = 0
      rw [h0]; simp [f2Deriv]

lemma isDegLe_add {E : Type*} [AddCommGroup E] {d : ℕ} {f g : E → ZMod 2}
    (hf : IsDegLe d f) (hg : IsDegLe d g) : IsDegLe d (f + g) := fun dirs x => by
  rw [f2DerivIter_add, Pi.add_apply, hf dirs x, hg dirs x, add_zero]

lemma isDegLe_smul {E : Type*} [AddCommGroup E] {d : ℕ} (c : ZMod 2) {f : E → ZMod 2}
    (hf : IsDegLe d f) : IsDegLe d (fun x => c * f x) := fun dirs x => by
  rw [f2DerivIter_smul]; dsimp only; rw [hf dirs x, mul_zero]

lemma isDegLe_sum {E ι : Type*} [AddCommGroup E] {d : ℕ} (s : Finset ι)
    (F : ι → E → ZMod 2) (hF : ∀ i ∈ s, IsDegLe d (F i)) :
    IsDegLe d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDegLe_const d (0 : ZMod 2)
  | @insert a t ha ih =>
      have hfun : (fun x => ∑ i ∈ insert a t, F i x) = F a + (fun x => ∑ i ∈ t, F i x) := by
        funext x; simp [Finset.sum_insert ha]
      rw [hfun]
      exact isDegLe_add (hF a (Finset.mem_insert_self a t))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma isDegLe_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] {d : ℕ}
    (Φ : E →ₗ[ZMod 2] E') {f : E' → ZMod 2} (hf : IsDegLe d f) :
    IsDegLe d (fun z => f (Φ z)) := fun dirs x => by
  rw [f2DerivIter_comp_linear]; exact hf _ _

lemma isDegLe_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) : IsDegLe 2 (fun x => L x) := fun dirs x => by
  have h1 : f2Deriv (dirs 2) (fun z => L z) = fun _ => L (dirs 2) := by
    funext z; simp [f2Deriv, map_add]
    calc L z + L (dirs 2) + L z = (L z + L z) + L (dirs 2) := by ring
      _ = L (dirs 2) := by rw [zmod2_add_self, zero_add]
  change f2Deriv (dirs 0) (f2Deriv (dirs 1) (f2Deriv (dirs 2) (fun z => L z))) x = 0
  rw [h1, f2Deriv_const]; simp [f2Deriv]

lemma polarForm_const {E : Type*} [AddCommGroup E] (c : ZMod 2) (x y : E) :
    polarForm (fun _ => c) x y = 0 := by
  unfold polarForm
  calc c + c + c + c = (c + c) + (c + c) := by ring
    _ = 0 := by rw [zmod2_add_self]

lemma polarForm_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) (x y : E) : polarForm (fun z => L z) x y = 0 := by
  unfold polarForm; dsimp only; rw [map_add, map_zero, add_zero]
  calc L x + L y + L x + L y = (L x + L x) + (L y + L y) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_add_fn {E : Type*} [AddCommGroup E] (f g : E → ZMod 2) (x y : E) :
    polarForm (f + g) x y = polarForm f x y + polarForm g x y := by
  simp only [polarForm, Pi.add_apply]; ring

lemma polarForm_smul_fn {E : Type*} [AddCommGroup E] (c : ZMod 2) (f : E → ZMod 2) (x y : E) :
    polarForm (fun z => c * f z) x y = c * polarForm f x y := by
  simp only [polarForm]; ring

lemma polarForm_sum_fn {E ι : Type*} [AddCommGroup E] (s : Finset ι)
    (F : ι → E → ZMod 2) (x y : E) :
    polarForm (fun z => ∑ i ∈ s, F i z) x y = ∑ i ∈ s, polarForm (F i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polarForm_const (0 : ZMod 2) x y
  | @insert a t ha ih =>
      have hfun : (fun z => ∑ i ∈ insert a t, F i z) = F a + (fun z => ∑ i ∈ t, F i z) := by
        funext z; simp [Finset.sum_insert ha]
      rw [hfun, polarForm_add_fn, ih, Finset.sum_insert ha]

lemma polarForm_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (x : E) : polarForm f x x = 0 := by
  unfold polarForm
  have h2 : x + x = 0 := by
    calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
      _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
      _ = 0 := by rw [zmod2_one_add_one, zero_smul]
  rw [h2]
  calc f 0 + f x + f x + f 0 = (f 0 + f 0) + (f x + f x) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_symm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) :
    polarForm f x y = polarForm f y x := by
  unfold polarForm; rw [add_comm x y]; ring

lemma polarForm_bilinear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f : E → ZMod 2} (hf : IsDegLe 2 f) :
    ∃ B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2, ∀ x y : E, B x y = polarForm f x y := by
  have hadd_left : ∀ x₁ x₂ y : E, polarForm f (x₁ + x₂) y = polarForm f x₁ y + polarForm f x₂ y := by
    intro x₁ x₂ y
    have h0 := hf ![x₁, x₂, y] 0
    change f2Deriv x₁ (f2Deriv x₂ (f2Deriv y f)) 0 = 0 at h0
    simp only [f2Deriv, zero_add] at h0
    have hsum : polarForm f (x₁ + x₂) y + polarForm f x₁ y + polarForm f x₂ y = 0 := by
      unfold polarForm
      have hcomm1 : x₁ + x₂ + y = x₁ + (x₂ + y) := add_assoc _ _ _
      have hcomm2 : x₁ + x₂ = x₂ + x₁ := add_comm _ _
      rw [hcomm1]
      have h0' : f (x₁ + x₂ + y) + f (x₁ + x₂) + f (x₁ + y) + f x₁ +
          f (x₂ + y) + f x₂ + f y + f 0 = 0 := by
        simpa [add_assoc, add_comm, add_left_comm] using h0
      rw [hcomm1] at h0'
      calc f (x₁ + (x₂ + y)) + f (x₁ + x₂) + f y + f 0 +
            (f (x₁ + y) + f x₁ + f y + f 0) + (f (x₂ + y) + f x₂ + f y + f 0)
          = (f (x₁ + (x₂ + y)) + f (x₁ + x₂) + f (x₁ + y) + f x₁ +
              f (x₂ + y) + f x₂ + f y + f 0) + (f y + f y) + (f 0 + f 0) := by ring
        _ = 0 := by rw [h0', zmod2_add_self, add_zero, zmod2_add_self, add_zero]
    calc polarForm f (x₁ + x₂) y
        = (polarForm f (x₁ + x₂) y + polarForm f x₁ y + polarForm f x₂ y) +
            (polarForm f x₁ y + polarForm f x₂ y) := by
          calc polarForm f (x₁ + x₂) y
              = polarForm f (x₁ + x₂) y + (polarForm f x₁ y + polarForm f x₁ y) +
                  (polarForm f x₂ y + polarForm f x₂ y) := by
                rw [zmod2_add_self, add_zero, zmod2_add_self, add_zero]
            _ = _ := by ring
      _ = polarForm f x₁ y + polarForm f x₂ y := by rw [hsum, zero_add]
  have hadd_right : ∀ x y₁ y₂ : E, polarForm f x (y₁ + y₂) = polarForm f x y₁ + polarForm f x y₂ := by
    intro x y₁ y₂; rw [polarForm_symm f x (y₁ + y₂), hadd_left, polarForm_symm f y₁ x, polarForm_symm f y₂ x]
  have hzero_left : ∀ y : E, polarForm f 0 y = 0 := fun y => by
    unfold polarForm; rw [zero_add]
    calc f y + f 0 + f y + f 0 = (f y + f y) + (f 0 + f 0) := by ring
      _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]
  have hzero_right : ∀ x : E, polarForm f x 0 = 0 := fun x => by
    rw [polarForm_symm]; exact hzero_left x
  refine ⟨{
    toFun := fun x =>
      { toFun := fun y => polarForm f x y
        map_add' := hadd_right x
        map_smul' := fun c y => by
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simp [hzero_right]
          · simp }
    map_add' := fun x₁ x₂ => by ext y; exact hadd_left x₁ x₂ y
    map_smul' := fun c x => by
      ext y
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp [hzero_left]
      · simp }, fun _ _ => rfl⟩

/-- **Pure-`ℤ` Walsh Squaring Bound for Quadratic Boolean Functions (`IsDegLe 2`):**
`((∑ x, (-1)^{q(x)}) : ℤ)² ≤ |E| * |ker(polarForm q)|`! -/
lemma walsh_sq_le_card_ker {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {q : E → ZMod 2}
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (hB : ∀ x y, B x y = polarForm q x y)
    (Sker : Finset E) (hSker : ∀ y : E, y ∈ Sker ↔ B y = 0) :
    (∑ x : E, z2Sign (q x)) ^ 2 ≤ (Fintype.card E : ℤ) * (Sker.card : ℤ) := by
  classical
  have hsq : (∑ x : E, z2Sign (q x)) ^ 2 =
      ∑ y : E, z2Sign (q y + q 0) * ∑ x : E, z2Sign (B y x) := by
    rw [sq, Finset.sum_mul]
    calc ∑ x : E, z2Sign (q x) * ∑ y : E, z2Sign (q y)
        = ∑ x : E, ∑ y : E, z2Sign (q x) * z2Sign (q (x + y)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)).symm
      _ = ∑ y : E, ∑ x : E, z2Sign (q x) * z2Sign (q (x + y)) := Finset.sum_comm
      _ = ∑ y : E, z2Sign (q y + q 0) * ∑ x : E, z2Sign (B y x) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← z2Sign_add, ← z2Sign_add, hB y x]
            unfold polarForm
            have hcomm : y + x = x + y := add_comm y x
            rw [hcomm]
            have heq : q y + q 0 + (q (x + y) + q y + q x + q 0) = q x + q (x + y) := by
              calc q y + q 0 + (q (x + y) + q y + q x + q 0)
                  = (q y + q y) + (q 0 + q 0) + (q x + q (x + y)) := by ring
                _ = q x + q (x + y) := by rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]
            rw [heq]
  rw [hsq]
  have hterm : ∀ y : E, z2Sign (q y + q 0) * ∑ x : E, z2Sign (B y x) ≤
      if y ∈ Sker then (Fintype.card E : ℤ) else 0 := by
    intro y
    by_cases hy : y ∈ Sker
    · have hBy : B y = 0 := (hSker y).mp hy
      simp only [hy, ↓reduceIte, hBy, LinearMap.zero_apply, z2Sign_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      have hle1 : z2Sign (q y + q 0) ≤ 1 := by unfold z2Sign; split_ifs <;> omega
      have hnn : (0 : ℤ) ≤ (Fintype.card E : ℤ) := Int.natCast_nonneg _
      nlinarith
    · have hBy : B y ≠ 0 := fun h0 => hy ((hSker y).mpr h0)
      simp only [hy, ↓reduceIte]
      rw [sum_z2Sign_linear_eq_zero (B y) hBy, mul_zero]
  calc ∑ y : E, z2Sign (q y + q 0) * ∑ x : E, z2Sign (B y x)
      ≤ ∑ y : E, if y ∈ Sker then (Fintype.card E : ℤ) else 0 :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = (Sker.card : ℤ) * (Fintype.card E : ℤ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hf : Finset.univ.filter (fun y : E => y ∈ Sker) = Sker := by ext y; simp
        rw [hf]
    _ = (Fintype.card E : ℤ) * (Sker.card : ℤ) := mul_comm _ _

/-- **Light-Fiber Quadratic Polar-Rank Bound (`4 * wt(q) ≤ 2^N → polarForm q = L₁ x L₂ y + L₂ x L₁ y`):**
Short pure-`ℤ` Walsh proof using `alternating_rank_le_two_decomp`! -/
lemma light_deg2_polarForm_rank_le_two {N : ℕ} {q : (Fin N → ZMod 2) → ZMod 2}
    (hq : IsDegLe 2 q)
    (hwt : 4 * (Finset.univ.filter fun x : Fin N → ZMod 2 => q x = 1).card ≤ 2 ^ N) :
    ∃ L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      ∀ x y, polarForm q x y = L₁ x * L₂ y + L₂ x * L₁ y := by
  classical
  obtain ⟨B, hB⟩ := polarForm_bilinear hq
  have halt : ∀ x, B x x = 0 := fun x => by rw [hB, polarForm_self]
  have hcardE : Fintype.card (Fin N → ZMod 2) = 2 ^ N := by simp [ZMod.card]
  let wt := (Finset.univ.filter fun x : Fin N → ZMod 2 => q x = 1).card
  have hwalsh : ∑ x : Fin N → ZMod 2, z2Sign (q x) = (2 ^ N : ℤ) - 2 * (wt : ℤ) := by
    have hsplit : ∑ x : Fin N → ZMod 2, z2Sign (q x) =
        ∑ x : Fin N → ZMod 2, (1 - 2 * (if q x = 1 then (1 : ℤ) else 0)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases zmod2_eq_zero_or_one (q x) with hx | hx <;> simp [hx, z2Sign]
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcardE,
      ← Finset.mul_sum, Finset.sum_boole]
    simp [wt]
  have hge_half : (2 ^ N : ℤ) ≤ 2 * (∑ x : Fin N → ZMod 2, z2Sign (q x)) := by
    rw [hwalsh]
    have hwtZ : 4 * (wt : ℤ) ≤ (2 ^ N : ℤ) := by exact_mod_cast hwt
    linarith
  have hsq_lb : ((2 ^ N : ℤ)) ^ 2 ≤ 4 * (∑ x : Fin N → ZMod 2, z2Sign (q x)) ^ 2 := by
    have hnn : (0 : ℤ) ≤ (2 ^ N : ℤ) := by positivity
    nlinarith
  let Sker : Finset (Fin N → ZMod 2) := Finset.univ.filter fun y => B y = 0
  have hsq_ub := walsh_sq_le_card_ker B hB Sker (fun y => by simp [Sker])
  rw [hcardE] at hsq_ub
  have hcard_ker : Sker.card = 2 ^ finrank (ZMod 2) (LinearMap.ker B) := by
    have h1 : Sker.card = Fintype.card (LinearMap.ker B) := by
      rw [← Fintype.card_subtype]; rfl
    rw [h1]
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker B)
  rw [hcard_ker] at hsq_ub
  push_cast at hsq_ub
  have hpow_le : (2 ^ N : ℤ) ^ 2 ≤ 4 * ((2 ^ N : ℤ) * (2 ^ finrank (ZMod 2) (LinearMap.ker B) : ℤ)) :=
    le_trans hsq_lb (by linarith)
  have hpow_nat : 2 ^ N ≤ 2 ^ (2 + finrank (ZMod 2) (LinearMap.ker B)) := by
    have hZ : (2 ^ N : ℤ) * (2 ^ N : ℤ) ≤ (2 ^ N : ℤ) * (2 ^ (2 + finrank (ZMod 2) (LinearMap.ker B)) : ℤ) := by
      rw [pow_add]
      calc (2 ^ N : ℤ) * (2 ^ N : ℤ) = (2 ^ N : ℤ) ^ 2 := (sq _).symm
        _ ≤ 4 * ((2 ^ N : ℤ) * (2 ^ finrank (ZMod 2) (LinearMap.ker B) : ℤ)) := hpow_le
        _ = (2 ^ N : ℤ) * (2 ^ 2 * (2 ^ finrank (ZMod 2) (LinearMap.ker B) : ℤ)) := by ring
    have hpos : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
    have h2 : (2 ^ N : ℤ) ≤ (2 ^ (2 + finrank (ZMod 2) (LinearMap.ker B)) : ℤ) :=
      le_of_mul_le_mul_left hZ hpos
    exact_mod_cast h2
  have hker_ge : N ≤ 2 + finrank (ZMod 2) (LinearMap.ker B) :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_nat
  have hrn := LinearMap.finrank_range_add_finrank_ker B
  rw [Module.finrank_fin_fun] at hrn
  have hrk : finrank (ZMod 2) (LinearMap.range B) ≤ 2 := by omega
  obtain ⟨L₁, L₂, hdec⟩ := alternating_rank_le_two_decomp B halt hrk
  exact ⟨L₁, L₂, fun x y => by rw [← hB x y, hdec x y]⟩

/-- Light-fiber quadratic product step: if `u, v, u * v` all have `IsDegLe 2`, then
`polarForm (u * v) = cu * polarForm u + cv * polarForm v + (L₁ x * L₂ y + L₂ x * L₁ y)`. -/
theorem deg2_product_polarForm_step {N : ℕ} {u v : (Fin N → ZMod 2) → ZMod 2}
    (hu : IsDegLe 2 u) (hv : IsDegLe 2 v) (hw : IsDegLe 2 (fun x => u x * v x)) :
    ∃ (cu cv : ZMod 2) (L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      ∀ x y : Fin N → ZMod 2,
        polarForm (fun z => u z * v z) x y =
          cu * polarForm u x y + cv * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by
  let f11 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x
  let f10 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x + u x
  let f01 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x + v x
  let f00 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x + u x + v x + 1
  let wt : ((Fin N → ZMod 2) → ZMod 2) → ℕ := fun f =>
    (Finset.univ.filter fun x => f x = 1).card
  have hsum_wt : wt f11 + wt f10 + wt f01 + wt f00 = 2 ^ N := by
    have hcard : Fintype.card (Fin N → ZMod 2) = 2 ^ N := by simp [ZMod.card]
    rw [← hcard]
    simp only [wt, Finset.card_filter, ← Finset.sum_add_distrib]
    trans (∑ _x : Fin N → ZMod 2, 1)
    · refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f11, f10, f01, f00]
      rcases zmod2_eq_zero_or_one (u x) with hu' | hu' <;>
      rcases zmod2_eq_zero_or_one (v x) with hv' | hv'
      · simp [hu', hv']
      · simp [hu', hv']
      · simp [hu', hv']
      · simp [hu', hv']; decide
    · simp
  have hfour : 4 * wt f11 ≤ 2 ^ N ∨ 4 * wt f10 ≤ 2 ^ N ∨ 4 * wt f01 ≤ 2 ^ N ∨ 4 * wt f00 ≤ 2 ^ N := by
    omega
  rcases hfour with h11 | h10 | h01 | h00
  · obtain ⟨L₁, L₂, hpf⟩ := light_deg2_polarForm_rank_le_two hw h11
    exact ⟨0, 0, L₁, L₂, fun x y => by simpa [f11] using hpf x y⟩
  · obtain ⟨L₁, L₂, hpf⟩ := light_deg2_polarForm_rank_le_two (isDegLe_add hw hu) h10
    refine ⟨1, 0, L₁, L₂, fun x y => ?_⟩
    have h := hpf x y
    rw [polarForm_add_fn (fun z => u z * v z) u x y] at h
    calc polarForm (fun z => u z * v z) x y
        = polarForm u x y + (polarForm (fun z => u z * v z) x y + polarForm u x y) := by
            calc polarForm (fun z => u z * v z) x y
                = polarForm (fun z => u z * v z) x y + (polarForm u x y + polarForm u x y) := by
                    rw [zmod2_add_self, add_zero]
              _ = _ := by ring
      _ = 1 * polarForm u x y + 0 * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by rw [h]; ring
  · obtain ⟨L₁, L₂, hpf⟩ := light_deg2_polarForm_rank_le_two (isDegLe_add hw hv) h01
    refine ⟨0, 1, L₁, L₂, fun x y => ?_⟩
    have h := hpf x y
    rw [polarForm_add_fn (fun z => u z * v z) v x y] at h
    calc polarForm (fun z => u z * v z) x y
        = polarForm v x y + (polarForm (fun z => u z * v z) x y + polarForm v x y) := by
            calc polarForm (fun z => u z * v z) x y
                = polarForm (fun z => u z * v z) x y + (polarForm v x y + polarForm v x y) := by
                    rw [zmod2_add_self, add_zero]
              _ = _ := by ring
      _ = 0 * polarForm u x y + 1 * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by rw [h]; ring
  · obtain ⟨L₁, L₂, hpf⟩ := light_deg2_polarForm_rank_le_two
        (isDegLe_add (isDegLe_add (isDegLe_add hw hu) hv) (isDegLe_const 2 1)) h00
    refine ⟨1, 1, L₁, L₂, fun x y => ?_⟩
    have h := hpf x y
    change polarForm f00 x y = L₁ x * L₂ y + L₂ x * L₁ y at h
    have hadd : polarForm f00 x y =
        polarForm (fun z => u z * v z) x y + polarForm u x y + polarForm v x y := by
      have hf00 : f00 = ((fun z => u z * v z) + u + v) + (fun _ => 1) := rfl
      rw [hf00, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn]
    rw [hadd] at h
    calc polarForm (fun z => u z * v z) x y
        = polarForm u x y + polarForm v x y +
            (polarForm (fun z => u z * v z) x y + polarForm u x y + polarForm v x y) := by
            calc polarForm (fun z => u z * v z) x y
                = polarForm (fun z => u z * v z) x y +
                  (polarForm u x y + polarForm u x y) + (polarForm v x y + polarForm v x y) := by
                    rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
              _ = _ := by ring
      _ = 1 * polarForm u x y + 1 * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by rw [h]; ring

def coordLin {N : ℕ} (i : Fin N) : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem deg2_program_polarForm_span {d : ℕ} :
    ∀ {m : ℕ} (P : MCProgram d m), IsDegLeProgram 2 P →
      ∃ (L₁ L₂ : Fin m → ((Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)),
        ∀ w : Fin (d + m), ∃ c : Fin m → ZMod 2,
          ∀ x y : Fin d → ZMod 2,
            polarForm (P.wireZ2 w) x y =
              ∑ k : Fin m, c k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
  intro m P
  induction P with
  | empty =>
      intro _
      refine ⟨Fin.elim0, Fin.elim0, fun w => ⟨Fin.elim0, fun x y => ?_⟩⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have hw : MCProgram.empty.wireZ2 w = coordLin w := by
        funext z; simp [MCProgram.wireZ2, MCProgram.allWires, boolToZ2_z2ToBool, coordLin]
      rw [hw]; exact polarForm_linear (coordLin w) x y
  | @gate g prev line ih =>
      intro hdeg
      have hprev_eq : ∀ i : Fin (d + g),
          (MCProgram.gate prev line).wireZ2 i.castSucc = prev.wireZ2 i := fun i => by
        funext x; simp [MCProgram.wireZ2, MCProgram.allWires]
      have hdeg_prev : IsDegLeProgram 2 prev := fun i => by
        rw [← hprev_eq i]; exact hdeg i.castSucc
      obtain ⟨L₁, L₂, hspan⟩ := ih hdeg_prev
      let u : (Fin d → ZMod 2) → ZMod 2 :=
        fun z => line.lhs.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))
      let v : (Fin d → ZMod 2) → ZMod 2 :=
        fun z => line.rhs.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))
      have hlast_eq : (MCProgram.gate prev line).wireZ2 (Fin.last (d + g)) = fun z => u z * v z := by
        funext z; unfold MCProgram.wireZ2
        change boolToZ2 (Fin.snoc (α := fun _ => Bool)
          (prev.allWires (fun j => z2ToBool (z j)))
          (line.lhs.eval (prev.allWires (fun j => z2ToBool (z j))) &&
            line.rhs.eval (prev.allWires (fun j => z2ToBool (z j)))) (Fin.last (d + g))) = _
        rw [Fin.snoc_last, boolToZ2_and]; simp only [MCAffine.eval, boolToZ2_z2ToBool, u, v]
      have hu_deg : IsDegLe 2 u :=
        isDegLe_add (isDegLe_const 2 _) (isDegLe_sum Finset.univ _ fun i _ => isDegLe_smul _ (hdeg_prev i))
      have hv_deg : IsDegLe 2 v :=
        isDegLe_add (isDegLe_const 2 _) (isDegLe_sum Finset.univ _ fun i _ => isDegLe_smul _ (hdeg_prev i))
      have hw_deg : IsDegLe 2 (fun z => u z * v z) := by rw [← hlast_eq]; exact hdeg (Fin.last (d + g))
      have aff_in_span : ∀ A : MCAffine (d + g),
          ∃ c : Fin g → ZMod 2, ∀ x y : Fin d → ZMod 2,
            polarForm (fun z => A.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))) x y =
              ∑ k : Fin g, c k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
        intro A
        choose coeff hcoeff using hspan
        refine ⟨fun k => ∑ i : Fin (d + g), boolToZ2 (A.mask i) * coeff i k, fun x y => ?_⟩
        have hA : (fun z : Fin d → ZMod 2 => A.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))) =
            (fun _ => boolToZ2 A.const) +
            (fun z => ∑ i : Fin (d + g), boolToZ2 (A.mask i) * prev.wireZ2 i z) := rfl
        rw [hA, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
        have hterm : ∀ i : Fin (d + g),
            polarForm (fun z => boolToZ2 (A.mask i) * prev.wireZ2 i z) x y =
            ∑ k : Fin g, (boolToZ2 (A.mask i) * coeff i k) * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
          intro i; rw [polarForm_smul_fn, hcoeff i x y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hterm]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      obtain ⟨cu_vec, hcu⟩ := aff_in_span line.lhs
      obtain ⟨cv_vec, hcv⟩ := aff_in_span line.rhs
      obtain ⟨cu, cv, L₁new, L₂new, hstep⟩ := deg2_product_polarForm_step hu_deg hv_deg hw_deg
      refine ⟨Fin.snoc L₁ L₁new, Fin.snoc L₂ L₂new, fun w => ?_⟩
      refine Fin.lastCases ?_ ?_ w
      · refine ⟨Fin.snoc (fun k => cu * cu_vec k + cv * cv_vec k) 1, fun x y => ?_⟩
        change polarForm ((MCProgram.gate prev line).wireZ2 (Fin.last (d + g))) x y = _
        rw [hlast_eq, hstep x y, hcu x y, hcv x y, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul]
        congr 1; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      · intro i; obtain ⟨ci, hci⟩ := hspan i
        refine ⟨Fin.snoc ci 0, fun x y => ?_⟩
        rw [hprev_eq i, hci x y, Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Perturbed polarized rectangular degree-2 bridge: `R_{𝔽₂}(⟨p, k, q⟩) ≤ 2 * C.mcSize`. -/
theorem deg2_mc_polarized_f2mmRect_tensor_rank_le {p k q : ℕ}
    (C : MCCircuit (p * k + k * q) (p * q))
    (hdeg : IsDegLeProgram 2 C.program)
    (hpol : ∀ (i : Fin p) (j : Fin q) (a : Fin p) (b : Fin k) (c : Fin k) (d : Fin q),
      polarForm (fun z : Fin (p * k + k * q) → ZMod 2 =>
          boolToZ2 (C.eval (fun r => z2ToBool (z r)) (matRectIdx i j)))
        (Pi.single (Fin.castAdd (k * q) (matRectIdx a b)) 1)
        (Pi.single (Fin.natAdd (p * k) (matRectIdx c d)) 1) =
      if i = a ∧ b = c ∧ d = j then 1 else 0) :
    f2MMRectTensorRank p k q ≤ 2 * C.mcSize := by
  obtain ⟨L₁, L₂, hspan⟩ := deg2_program_polarForm_span C.program hdeg
  choose wireCoeff hwireCoeff using hspan
  let cOut : Fin p → Fin q → Fin C.mcSize → ZMod 2 := fun i j t =>
    ∑ w : Fin (p * k + k * q + C.mcSize),
      boolToZ2 ((C.outputs (matRectIdx i j)).mask w) * wireCoeff w t
  have hout_pf : ∀ (i : Fin p) (j : Fin q) (x y : Fin (p * k + k * q) → ZMod 2),
      polarForm (fun z => boolToZ2 (C.eval (fun r => z2ToBool (z r)) (matRectIdx i j))) x y =
        ∑ t : Fin C.mcSize, cOut i j t * (L₁ t x * L₂ t y + L₂ t x * L₁ t y) := by
    intro i j x y
    let A := C.outputs (matRectIdx i j)
    have hfn : (fun z : Fin (p * k + k * q) → ZMod 2 =>
        boolToZ2 (C.eval (fun r => z2ToBool (z r)) (matRectIdx i j))) =
        (fun _ => boolToZ2 A.const) +
        (fun z => ∑ w : Fin (p * k + k * q + C.mcSize), boolToZ2 (A.mask w) * C.program.wireZ2 w z) := by
      funext z; simp [MCCircuit.eval, MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, A, MCProgram.wireZ2]
    rw [hfn, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    have hterm : ∀ w : Fin (p * k + k * q + C.mcSize),
        polarForm (fun z => boolToZ2 (A.mask w) * C.program.wireZ2 w z) x y =
        ∑ t : Fin C.mcSize, (boolToZ2 (A.mask w) * wireCoeff w t) * (L₁ t x * L₂ t y + L₂ t x * L₁ t y) := by
      intro w; rw [polarForm_smul_fn, hwireCoeff w x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]
  let eA : Fin p → Fin k → (Fin (p * k + k * q) → ZMod 2) := fun a b =>
    Pi.single (Fin.castAdd (k * q) (matRectIdx a b)) 1
  let eB : Fin k → Fin q → (Fin (p * k + k * q) → ZMod 2) := fun c d =>
    Pi.single (Fin.natAdd (p * k) (matRectIdx c d)) 1
  let e2 : Fin (2 * C.mcSize) ≃ Fin 2 × Fin C.mcSize := finProdFinEquiv.symm
  exact f2MMRectTensorRank_le_of_decomp
    { U := fun s a b => if (e2 s).1 = 0 then L₁ (e2 s).2 (eA a b) else L₂ (e2 s).2 (eA a b)
      V := fun s c d => if (e2 s).1 = 0 then L₂ (e2 s).2 (eB c d) else L₁ (e2 s).2 (eB c d)
      W := fun s i j => cOut i j (e2 s).2
      spec := fun i j a b c d => by
        rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [Equiv.apply_symm_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
        rw [← Finset.sum_add_distrib, ← hpol i j a b c d, hout_pf i j (eA a b) (eB c d)]
        refine Finset.sum_congr rfl fun t _ => by ring }

def MCAffine.pullback {N N' g : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) (a : MCAffine (N + g)) :
    MCAffine (N' + g) where
  const := a.const
  mask := fun idx =>
    if h : idx.1 < N' then
      z2ToBool (∑ r : Fin N, boolToZ2 (a.mask (Fin.castAdd g r)) * Φ (Pi.single ⟨idx.1, h⟩ 1) r)
    else
      a.mask (Fin.natAdd N ⟨idx.1 - N', by omega⟩)

def MCProgram.pullback {N N' : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) :
    ∀ {m : ℕ}, MCProgram N m → MCProgram N' m
  | 0, .empty => .empty
  | _ + 1, .gate prev line => .gate (prev.pullback Φ) ⟨line.lhs.pullback Φ, line.rhs.pullback Φ⟩

lemma mcAffine_pullback_evalZ2 {N N' g : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2))
    (a : MCAffine (N + g)) (z : Fin N' → ZMod 2)
    (wOld : Fin (N + g) → Bool) (wNew : Fin (N' + g) → Bool)
    (hInOld : ∀ r : Fin N, boolToZ2 (wOld (Fin.castAdd g r)) = Φ z r)
    (hInNew : ∀ s : Fin N', boolToZ2 (wNew (Fin.castAdd g s)) = z s)
    (hGate : ∀ j : Fin g, wNew (Fin.natAdd N' j) = wOld (Fin.natAdd N j)) :
    (a.pullback Φ).evalZ2 wNew = a.evalZ2 wOld := by
  unfold MCAffine.evalZ2
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hconst : (a.pullback Φ).const = a.const := rfl
  rw [hconst]
  congr 1; congr 1
  · have hleft : ∑ s : Fin N', boolToZ2 ((a.pullback Φ).mask (Fin.castAdd g s)) *
        boolToZ2 (wNew (Fin.castAdd g s)) =
        ∑ r : Fin N, boolToZ2 (a.mask (Fin.castAdd g r)) * Φ z r := by
      have hs : ∀ s : Fin N', boolToZ2 ((a.pullback Φ).mask (Fin.castAdd g s)) *
          boolToZ2 (wNew (Fin.castAdd g s)) =
          ∑ r : Fin N, boolToZ2 (a.mask (Fin.castAdd g r)) * (z s * Φ (Pi.single s 1) r) := by
        intro s
        simp only [MCAffine.pullback, Fin.val_castAdd, s.isLt, ↓reduceDIte, boolToZ2_z2ToBool,
          hInNew s, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hs]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]; congr 1
      have hdecomp : z = ∑ s : Fin N', z s • Pi.single s (1 : ZMod 2) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecomp, map_sum]
      simp [Finset.sum_apply]
    rw [hleft]; refine Finset.sum_congr rfl fun r _ => by rw [hInOld r]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hge : ¬ (N' + j.1 < N') := by omega
    simp only [MCAffine.pullback, Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left,
      Fin.eta, hGate j]

lemma mcProgram_input_wire_eq {N : ℕ} :
    ∀ {m : ℕ} (P : MCProgram N m) (r : Fin N) (x : Fin N → ZMod 2),
      boolToZ2 (P.allWires (fun j => z2ToBool (x j)) (Fin.castAdd m r)) = x r
  | 0, .empty, r, x => by simp [MCProgram.allWires, boolToZ2_z2ToBool]
  | g + 1, .gate prev line, r, x => by
      change boolToZ2 (Fin.snoc (α := fun _ => Bool) (prev.allWires (fun j => z2ToBool (x j)))
        _ (Fin.castAdd (g + 1) r)) = x r
      have hcast : Fin.castAdd (g + 1) r = (Fin.castAdd g r).castSucc := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]
      exact mcProgram_input_wire_eq prev r x

lemma mcProgram_pullback_wires {N N' : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) :
    ∀ {m : ℕ} (P : MCProgram N m) (z : Fin N' → ZMod 2),
      (∀ s : Fin N', boolToZ2 ((P.pullback Φ).allWires (fun r => z2ToBool (z r)) (Fin.castAdd m s)) = z s) ∧
      (∀ j : Fin m, (P.pullback Φ).wireZ2 (Fin.natAdd N' j) z = P.wireZ2 (Fin.natAdd N j) (Φ z))
  | 0, .empty, z => ⟨fun s => by simp [MCProgram.pullback, MCProgram.allWires, boolToZ2_z2ToBool],
      fun j => Fin.elim0 j⟩
  | g + 1, .gate prev line, z => by
      obtain ⟨hIn, hGate⟩ := mcProgram_pullback_wires Φ prev z
      refine ⟨fun s => mcProgram_input_wire_eq (MCProgram.gate prev line |>.pullback Φ) s z, fun j => ?_⟩
      refine Fin.lastCases ?_ ?_ j
      · have hOldIn := fun r => mcProgram_input_wire_eq prev r (Φ z)
        have hGateB : ∀ j' : Fin g,
            (prev.pullback Φ).allWires (fun r => z2ToBool (z r)) (Fin.natAdd N' j') =
            prev.allWires (fun r => z2ToBool (Φ z r)) (Fin.natAdd N j') := fun j' => by
          have hj := hGate j'; unfold MCProgram.wireZ2 at hj
          simpa [z2ToBool_boolToZ2] using congrArg z2ToBool hj
        have hL := mcAffine_pullback_evalZ2 Φ line.lhs z _ _ hOldIn hIn hGateB
        have hR := mcAffine_pullback_evalZ2 Φ line.rhs z _ _ hOldIn hIn hGateB
        have hlast1 : Fin.natAdd N' (Fin.last g) = Fin.last (N' + g) := Fin.ext rfl
        have hlast2 : Fin.natAdd N (Fin.last g) = Fin.last (N + g) := Fin.ext rfl
        unfold MCProgram.wireZ2
        rw [hlast1, hlast2]
        change boolToZ2 (Fin.snoc (α := fun _ => Bool) _ _ (Fin.last (N' + g))) =
          boolToZ2 (Fin.snoc (α := fun _ => Bool) _ _ (Fin.last (N + g)))
        rw [Fin.snoc_last, Fin.snoc_last, boolToZ2_and, boolToZ2_and]
        simp only [MCAffine.eval, boolToZ2_z2ToBool, hL, hR]
      · intro j'
        have hc1 : Fin.natAdd N' j'.castSucc = (Fin.natAdd N' j').castSucc := Fin.ext rfl
        have hc2 : Fin.natAdd N j'.castSucc = (Fin.natAdd N j').castSucc := Fin.ext rfl
        unfold MCProgram.wireZ2
        rw [hc1, hc2]
        change boolToZ2 (Fin.snoc (α := fun _ => Bool) _ _ (Fin.natAdd N' j').castSucc) =
          boolToZ2 (Fin.snoc (α := fun _ => Bool) _ _ (Fin.natAdd N j').castSucc)
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hGate j'

/-! ### 1.3 Matrix Duality, Polarized Splitting, Single-Side Rank Drop (No `GL_n`!), & Two-Sided Correction -/

def matDot {n : ℕ} (M A : Matrix (Fin n) (Fin n) (ZMod 2)) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n, M i j * A i j

lemma matDot_comm {n : ℕ} (M A : Matrix (Fin n) (Fin n) (ZMod 2)) : matDot M A = matDot A M := by
  unfold matDot; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma matDot_transpose {n : ℕ} (M A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot Mᵀ Aᵀ = matDot M A := by
  unfold matDot; rw [Finset.sum_comm]; rfl

lemma matDot_add_left {n : ℕ} (M₁ M₂ A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot (M₁ + M₂) A = matDot M₁ A + matDot M₂ A := by
  unfold matDot; simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma matDot_add_right {n : ℕ} (M A₁ A₂ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot M (A₁ + A₂) = matDot M A₁ + matDot M A₂ := by
  rw [matDot_comm, matDot_add_left, matDot_comm, matDot_comm A₂]

lemma matDot_smul_left {n : ℕ} (c : ZMod 2) (M A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot (c • M) A = c * matDot M A := by
  unfold matDot; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [mul_assoc]

lemma matDot_smul_right {n : ℕ} (c : ZMod 2) (M A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot M (c • A) = c * matDot M A := by
  rw [matDot_comm, matDot_smul_left, matDot_comm]

def vecPerp {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := { v | ∀ w ∈ W, dotProduct v w = 0 }
  zero_mem' _ _ := by simp
  add_mem' h1 h2 w hw := by rw [add_dotProduct, h1 w hw, h2 w hw, add_zero]
  smul_mem' c _ h w hw := by rw [smul_dotProduct, h w hw, smul_zero]

def matPerp {n : ℕ} (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) where
  carrier := { A | ∀ M ∈ H, matDot M A = 0 }
  zero_mem' M _ := by simp [matDot]
  add_mem' h1 h2 M hM := by rw [matDot_add_right, h1 M hM, h2 M hM, add_zero]
  smul_mem' c _ h M hM := by rw [matDot_smul_right, h M hM, mul_zero]

def vecDotToDual (n : ℕ) : (Fin n → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin n → ZMod 2) where
  toFun v :=
    { toFun := fun w => dotProduct v w
      map_add' := fun w₁ w₂ => dotProduct_add v w₁ w₂
      map_smul' := fun c w => by simp [dotProduct_smul] }
  invFun φ i := φ (Pi.single i 1)
  map_add' v₁ v₂ := by apply LinearMap.ext; intro w; exact add_dotProduct v₁ v₂ w
  map_smul' c v := by apply LinearMap.ext; intro w; simp [smul_dotProduct]
  left_inv v := by ext i; simp [dotProduct_single]
  right_inv φ := by
    apply LinearMap.ext; intro w
    have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw, map_sum]
    simp [dotProduct, map_smul, mul_comm]

lemma vecDotToDual_apply {n : ℕ} (v w : Fin n → ZMod 2) : vecDotToDual n v w = dotProduct v w := rfl

lemma finrank_vecPerp_add {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    finrank (ZMod 2) (vecPerp W) + finrank (ZMod 2) W = n := by
  let rest : (Fin n → ZMod 2) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun v => (vecDotToDual n v).comp W.subtype
      map_add' := fun _ _ => by ext w; simp
      map_smul' := fun _ _ => by ext w; simp }
  have hker : LinearMap.ker rest = vecPerp W := by
    ext v; simp only [LinearMap.mem_ker, vecPerp, Submodule.mem_mk]
    constructor
    · intro h w hw; simpa [rest, vecDotToDual_apply] using LinearMap.congr_fun h ⟨w, hw⟩
    · intro h; ext ⟨w, hw⟩; simpa [rest, vecDotToDual_apply] using h w hw
  have hsurj : Function.Surjective rest := by
    intro φ
    obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
    refine ⟨(vecDotToDual n).symm (φ.comp ret), ?_⟩
    ext ⟨w, hw⟩
    change (vecDotToDual n ((vecDotToDual n).symm (φ.comp ret))) w = φ ⟨w, hw⟩
    rw [(vecDotToDual n).apply_symm_apply]
    change φ (ret w) = φ ⟨w, hw⟩
    have hretw : ret w = ⟨w, hw⟩ := LinearMap.congr_fun hret ⟨w, hw⟩
    rw [hretw]
  have hrn := LinearMap.finrank_range_add_finrank_ker rest
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_linearMap,
    Module.finrank_self, mul_one, Module.finrank_fin_fun] at hrn
  omega

lemma vecPerp_vecPerp {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    vecPerp (vecPerp W) = W := by
  have hle : W ≤ vecPerp (vecPerp W) := fun w hw v hv => by
    rw [dotProduct_comm]; exact hv w hw
  have h1 := finrank_vecPerp_add W
  have h2 := finrank_vecPerp_add (vecPerp W)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

lemma finrank_matPerp_add {n : ℕ} (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))) :
    finrank (ZMod 2) (matPerp H) + finrank (ZMod 2) H = n * n := by
  let e := matFlattenEquiv n
  have hdot : ∀ M A : Matrix (Fin n) (Fin n) (ZMod 2), matDot M A = dotProduct (e M) (e A) := by
    intro M A; unfold matDot dotProduct
    rw [← Equiv.sum_comp (matRectIdxEquiv n n), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change M i j * A i j = matRectFlattenEquiv n n M (matRectIdx i j) * matRectFlattenEquiv n n A (matRectIdx i j)
    rw [matRectFlattenEquiv_apply, matRectFlattenEquiv_apply]
  have hmap : (matPerp H).map e.toLinearMap = vecPerp (H.map e.toLinearMap) := by
    ext v; simp only [Submodule.mem_map, matPerp, vecPerp, Submodule.mem_mk]
    constructor
    · rintro ⟨A, hA, rfl⟩ w ⟨M, hM, rfl⟩
      change dotProduct (e A) (e M) = 0
      rw [dotProduct_comm, ← hdot]; exact hA M hM
    · intro hv
      refine ⟨e.symm v, fun M hM => ?_, e.apply_symm_apply v⟩
      rw [hdot, e.apply_symm_apply, dotProduct_comm]
      exact hv (e M) ⟨M, hM, rfl⟩
  have h1 := finrank_vecPerp_add (H.map e.toLinearMap)
  rw [← hmap, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq] at h1
  exact h1

lemma matPerp_matPerp {n : ℕ} (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))) :
    matPerp (matPerp H) = H := by
  have hle : H ≤ matPerp (matPerp H) := fun M hM A hA => by rw [matDot_comm]; exact hA M hM
  have h1 := finrank_matPerp_add H
  have h2 := finrank_matPerp_add (matPerp H)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

lemma matPerp_inf {n : ℕ} (H₁ H₂ : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))) :
    matPerp (H₁ ⊓ H₂) = matPerp H₁ ⊔ matPerp H₂ := by
  have hle : matPerp H₁ ⊔ matPerp H₂ ≤ matPerp (H₁ ⊓ H₂) := by
    refine sup_le ?_ ?_
    · intro A hA M hM; exact hA M hM.1
    · intro A hA M hM; exact hA M hM.2
  have hinf : matPerp H₁ ⊓ matPerp H₂ = matPerp (H₁ ⊔ H₂) := by
    ext A; simp only [Submodule.mem_inf, matPerp, Submodule.mem_mk]
    constructor
    · rintro ⟨h1, h2⟩ M hM
      rcases Submodule.mem_sup.mp hM with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
      rw [matDot_add_left, h1 M₁ hM₁, h2 M₂ hM₂, add_zero]
    · intro h; exact ⟨fun M hM => h M (Submodule.mem_sup_left hM),
        fun M hM => h M (Submodule.mem_sup_right hM)⟩
  have hd1 := finrank_matPerp_add H₁
  have hd2 := finrank_matPerp_add H₂
  have hdsup := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
  have hdpsup := Submodule.finrank_sup_add_finrank_inf_eq (matPerp H₁) (matPerp H₂)
  have hdinf := finrank_matPerp_add (H₁ ⊓ H₂)
  have hdp := finrank_matPerp_add (H₁ ⊔ H₂)
  rw [hinf] at hdpsup
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

def corrSubspace {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) where
  carrier := { C | ∀ j : Fin n, (fun i => C i j) ∈ U }
  zero_mem' _ := U.zero_mem
  add_mem' h1 h2 j := U.add_mem (h1 j) (h2 j)
  smul_mem' c _ h j := U.smul_mem c (h j)

def dataSubspace {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) where
  carrier := { A | ∀ i : Fin n, A i ∈ V }
  zero_mem' _ := V.zero_mem
  add_mem' h1 h2 i := V.add_mem (h1 i) (h2 i)
  smul_mem' c _ h i := V.smul_mem c (h i)

lemma finrank_dataSubspace {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    finrank (ZMod 2) (dataSubspace V) = n * finrank (ZMod 2) V := by
  let e : dataSubspace V ≃ₗ[ZMod 2] (Fin n → V) :=
    { toFun := fun A i => ⟨A.1 i, A.2 i⟩
      invFun := fun f => ⟨fun i j => (f i).1 j, fun i => (f i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

lemma mem_matPerp_corrSubspace_iff {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    M ∈ matPerp (corrSubspace U) ↔ ∀ u ∈ U, Mᵀ.mulVec u = 0 := by
  constructor
  · intro h u hu; funext j
    let C : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j' => if j' = j then u i else 0
    have hC : C ∈ corrSubspace U := fun j' => by
      by_cases hj : j' = j
      · simpa [C, hj] using hu
      · simp only [C, hj, ↓reduceIte]; exact U.zero_mem
    have h0 := h C hC
    rw [matDot_comm] at h0
    have heq : matDot M C = Mᵀ.mulVec u j := by
      unfold matDot Matrix.mulVec dotProduct
      calc ∑ i : Fin n, ∑ j' : Fin n, M i j' * C i j'
          = ∑ i : Fin n, M i j * u i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single j]
              · simp [C]
              · intro j' _ hne; simp [C, hne]
              · intro hm; exact absurd (Finset.mem_univ j) hm
        _ = ∑ i : Fin n, Mᵀ j i * u i := rfl
    rw [← heq]; exact h0
  · intro h C hC
    rw [matDot_comm]
    unfold matDot
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun (h (fun i => C i j) (hC j)) j
    simpa [Matrix.mulVec, dotProduct] using hj

lemma mem_matPerp_dataSubspace_iff {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    M ∈ matPerp (dataSubspace V) ↔ ∀ v ∈ V, M.mulVec v = 0 := by
  constructor
  · intro h v hv; funext i
    let A : Matrix (Fin n) (Fin n) (ZMod 2) := fun i' j => if i' = i then v j else 0
    have hA : A ∈ dataSubspace V := fun i' => by
      by_cases hi : i' = i
      · simpa [A, hi] using hv
      · simp only [A, hi, ↓reduceIte]; exact V.zero_mem
    have h0 := h A hA
    rw [matDot_comm] at h0
    have heq : matDot M A = M.mulVec v i := by
      unfold matDot Matrix.mulVec dotProduct
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ => by simp [A]
      · intro i' _ hne; exact Finset.sum_eq_zero fun j _ => by simp [A, hne]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [← heq]; exact h0
  · intro h A hA
    rw [matDot_comm]; unfold matDot
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congrFun (h (A i) (hA i)) i
    simpa [Matrix.mulVec, dotProduct] using hi

lemma mul_corrSubspace_eq_zero {n k : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {P : Matrix (Fin k) (Fin n) (ZMod 2)} (hP : ∀ i : Fin k, P i ∈ vecPerp U)
    {C : Matrix (Fin n) (Fin n) (ZMod 2)} (hC : C ∈ corrSubspace U) :
    P * C = 0 := by
  ext i j
  exact hP i (fun r => C r j) (hC j)

/-- **Exact Rank-Nullity Polarized Constraint Splitting** (aligned with Track 12):
Every subspace `V ≤ Mat_n × Mat_n` splits into `HA, HBT ≤ Mat_n` with
`dim HA + dim HBT = 2n² - dim V` plus a linear section `Λ` with `(A, 0) ∈ V` for `A ∈ matPerp HA`
and `(Λ B, B) ∈ V` for `Bᵀ ∈ matPerp HBT`. -/
theorem polarized_constraint_split {n : ℕ}
    (V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2))) :
    ∃ (HA HBT : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
      (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
      finrank (ZMod 2) HA + finrank (ZMod 2) HBT = (n * n + n * n) - finrank (ZMod 2) V ∧
      (∀ A ∈ matPerp HA, (A, (0 : Matrix (Fin n) (Fin n) (ZMod 2))) ∈ V) ∧
      (∀ B : Matrix (Fin n) (Fin n) (ZMod 2), Bᵀ ∈ matPerp HBT → (Λ B, B) ∈ V) := by
  classical
  let VA : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    { carrier := { A | (A, 0) ∈ V }
      zero_mem' := V.zero_mem
      add_mem' := fun h1 h2 => by simpa using V.add_mem h1 h2
      smul_mem' := fun c _ h => by simpa using V.smul_mem c h }
  let πB : V →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) := (LinearMap.snd (ZMod 2) _ _).comp V.subtype
  let VB : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) := LinearMap.range πB
  let VBT : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    { carrier := { M | Mᵀ ∈ VB }
      zero_mem' := by simp [VB.zero_mem]
      add_mem' := fun h1 h2 => by simpa [Matrix.transpose_add] using VB.add_mem h1 h2
      smul_mem' := fun c _ h => by simpa [Matrix.transpose_smul] using VB.smul_mem c h }
  let HA := matPerp VA
  let HBT := matPerp VBT
  have hker : finrank (ZMod 2) (LinearMap.ker πB) = finrank (ZMod 2) VA := by
    let e : LinearMap.ker πB ≃ₗ[ZMod 2] VA :=
      { toFun := fun x => ⟨x.1.1.1, by
          have h0 : x.1.1.2 = 0 := x.2
          have hx : (x.1.1.1, x.1.1.2) ∈ V := x.1.2
          rwa [h0] at hx⟩
        invFun := fun A => ⟨⟨(A.1, 0), A.2⟩, rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; apply Prod.ext; rfl; exact x.2.symm
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hVBT_dim : finrank (ZMod 2) VBT = finrank (ZMod 2) VB := by
    let e : VBT ≃ₗ[ZMod 2] VB :=
      { toFun := fun M => ⟨M.1ᵀ, M.2⟩
        invFun := fun B => ⟨B.1ᵀ, by change (B.1ᵀ)ᵀ ∈ VB; rw [Matrix.transpose_transpose]; exact B.2⟩
        map_add' := fun _ _ => Subtype.ext (Matrix.transpose_add _ _)
        map_smul' := fun _ _ => Subtype.ext (Matrix.transpose_smul _ _)
        left_inv := fun _ => Subtype.ext (Matrix.transpose_transpose _)
        right_inv := fun _ => Subtype.ext (Matrix.transpose_transpose _) }
    exact e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker πB
  have h1 := finrank_matPerp_add VA
  have h2 := finrank_matPerp_add VBT
  have hdim_sum : finrank (ZMod 2) HA + finrank (ZMod 2) HBT = (n * n + n * n) - finrank (ZMod 2) V := by
    change finrank (ZMod 2) VB + finrank (ZMod 2) (LinearMap.ker πB) = finrank (ZMod 2) V at hrn
    change finrank (ZMod 2) HA + finrank (ZMod 2) VA = n * n at h1
    change finrank (ZMod 2) HBT + finrank (ZMod 2) VBT = n * n at h2
    omega
  -- Build linear section `Λ` from a basis of `VB` + left inverse of `VB.subtype`!
  let bB := Module.finBasis (ZMod 2) VB
  have hex : ∀ t, ∃ A, (A, (bB t).1) ∈ V := fun t => by
    rcases (bB t).2 with ⟨⟨⟨A, B⟩, hAB⟩, hBeq⟩
    exact ⟨A, by simpa [πB, ← hBeq] using hAB⟩
  choose liftB hliftB using hex
  let Λsub : VB →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) := bB.constr (ZMod 2) liftB
  obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective VB.subtype (Submodule.ker_subtype VB)
  let Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) := Λsub.comp ret
  refine ⟨HA, HBT, Λ, hdim_sum, ?_, ?_⟩
  · intro A hA
    rw [matPerp_matPerp] at hA; exact hA
  · intro B hB
    rw [matPerp_matPerp] at hB
    have hB_mem : B ∈ VB := by
      have : (Bᵀ)ᵀ ∈ VB := hB
      rwa [Matrix.transpose_transpose] at this
    have hretB : ret B = ⟨B, hB_mem⟩ := LinearMap.congr_fun hret ⟨B, hB_mem⟩
    have hΛB : Λ B = Λsub ⟨B, hB_mem⟩ := by change Λsub (ret B) = _; rw [hretB]
    rw [hΛB]
    have hrep : (⟨B, hB_mem⟩ : VB) = ∑ t, bB.repr ⟨B, hB_mem⟩ t • bB t := (bB.sum_repr _).symm
    have hpair : (Λsub ⟨B, hB_mem⟩, B) = ∑ t, bB.repr ⟨B, hB_mem⟩ t • (liftB t, (bB t).1) := by
      apply Prod.ext
      · change Λsub ⟨B, hB_mem⟩ = (∑ t, bB.repr ⟨B, hB_mem⟩ t • (liftB t, (bB t).1)).1
        rw [Prod.fst_sum]
        conv_lhs => rw [hrep, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul, Prod.smul_fst]; simp [Λsub]
      · change B = (∑ t, bB.repr ⟨B, hB_mem⟩ t • (liftB t, (bB t).1)).2
        have hBsum : B = (∑ t, bB.repr ⟨B, hB_mem⟩ t • bB t).1 := congrArg Subtype.val hrep
        conv_lhs => rw [hBsum]
        rw [Submodule.coe_sum, Prod.snd_sum]; rfl
    rw [hpair]
    exact Submodule.sum_mem _ fun t _ => V.smul_mem _ (hliftB t)

/-- **Ultra-Clean Single-Side Rank-Drop Lemma (Pure Finite Counting — ZERO `GL_n`, ZERO `+ 1` Slack!):**
Given ANY subspace `H ≤ Mat_n(𝔽₂)` with `finrank H ≤ (a₁ + a₂) * (b + 1)` (or `finrank H = 0`),
averaging over all tuples `(u, v) ∈ (Fin a₁ → 𝔽₂^n) × (Fin a₂ → 𝔽₂^n)` immediately produces
subspaces `U₁, V₁ ≤ 𝔽₂^n` (`dim U₁ ≤ a₁, dim V₁ ≤ a₂`) such that every `M ∈ H` satisfying
`Mᵀ *ᵥ U₁ = 0` and `M *ᵥ V₁ = 0` has `Matrix.rank M ≤ b`! -/
theorem stepB_single_side_rank_drop {n a₁ a₂ b : ℕ}
    (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (hcond : finrank (ZMod 2) H = 0 ∨ finrank (ZMod 2) H ≤ (a₁ + a₂) * (b + 1)) :
    ∃ U₁ V₁ : Submodule (ZMod 2) (Fin n → ZMod 2),
      finrank (ZMod 2) U₁ ≤ a₁ ∧ finrank (ZMod 2) V₁ ≤ a₂ ∧
      ∀ M ∈ H, (∀ u ∈ U₁, Mᵀ.mulVec u = 0) → (∀ v ∈ V₁, M.mulVec v = 0) → Matrix.rank M ≤ b := by
  classical
  rcases hcond with h0 | hbound
  · refine ⟨⊥, ⊥, by simp, by simp, fun M hM _ _ => ?_⟩
    have hbot : H = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [hbot, Submodule.mem_bot] at hM; subst hM; simp [Matrix.rank_zero]
  · -- Count bad matrices `S_bad = {M ∈ H | b + 1 ≤ Matrix.rank M}` (note `0 ∉ S_bad`, so `|S_bad| < 2^{dim H}`)!
    let Sbad : Finset (Matrix (Fin n) (Fin n) (ZMod 2)) :=
      Finset.univ.filter fun M => M ∈ H ∧ b + 1 ≤ Matrix.rank M
    have h0not : (0 : Matrix (Fin n) (Fin n) (ZMod 2)) ∉ Sbad := by
      simp [Sbad, Matrix.rank_zero]
    have hSbad_lt : Sbad.card < 2 ^ finrank (ZMod 2) H := by
      have hsub : Sbad ⊂ Finset.univ.filter (· ∈ H) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun M hM => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2.1⟩,
          fun heq => h0not (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩)⟩
      have hcardH : (Finset.univ.filter (· ∈ H)).card = 2 ^ finrank (ZMod 2) H := by
        rw [← Fintype.card_subtype]
        simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := H)
      exact lt_of_lt_of_le (Finset.card_lt_card hsub) (le_of_eq hcardH)
    -- Ambient tuple space `Ω = (Fin a₁ → Fin n → 𝔽₂) × (Fin a₂ → Fin n → 𝔽₂)` of size `2^{(a₁ + a₂) * n}`!
    let Ω := (Fin a₁ → Fin n → ZMod 2) × (Fin a₂ → Fin n → ZMod 2)
    have hcardΩ : Fintype.card Ω = 2 ^ ((a₁ + a₂) * n) := by
      simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    -- For each `M ∈ Sbad`, `|{(u, v) ∈ Ω : ∀ i, Mᵀ (u i) = 0 ∧ ∀ j, M (v j) = 0}| * 2^{(a₁+a₂)*(b+1)} ≤ |Ω|`!
    have hbad_pair : ∀ M ∈ Sbad,
        (Finset.univ.filter fun p : Ω =>
          (∀ i : Fin a₁, Mᵀ.mulVec (p.1 i) = 0) ∧ (∀ j : Fin a₂, M.mulVec (p.2 j) = 0)).card *
          2 ^ ((a₁ + a₂) * (b + 1)) ≤ Fintype.card Ω := by
      intro M hM
      have hrk : b + 1 ≤ Matrix.rank M := (Finset.mem_filter.mp hM).2.2
      have hfilt : (Finset.univ.filter fun p : Ω =>
          (∀ i : Fin a₁, Mᵀ.mulVec (p.1 i) = 0) ∧ (∀ j : Fin a₂, M.mulVec (p.2 j) = 0)).card =
          (Fintype.card (LinearMap.ker Mᵀ.mulVecLin)) ^ a₁ *
          (Fintype.card (LinearMap.ker M.mulVecLin)) ^ a₂ := by
        let e : { p : Ω // (∀ i, Mᵀ.mulVec (p.1 i) = 0) ∧ (∀ j, M.mulVec (p.2 j) = 0) } ≃
            (Fin a₁ → LinearMap.ker Mᵀ.mulVecLin) × (Fin a₂ → LinearMap.ker M.mulVecLin) :=
          { toFun := fun p => (fun i => ⟨p.1.1 i, p.2.1 i⟩, fun j => ⟨p.1.2 j, p.2.2 j⟩)
            invFun := fun q => ⟨(fun i => (q.1 i).1, fun j => (q.2 j).1),
              ⟨fun i => (q.1 i).2, fun j => (q.2 j).2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [hfilt, hcardΩ]
      have hk1 : Fintype.card (LinearMap.ker Mᵀ.mulVecLin) = 2 ^ (n - Matrix.rank M) := by
        have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker Mᵀ.mulVecLin)
        have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
        rw [Module.finrank_fin_fun] at hrn
        have hrkT : finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) = Matrix.rank M := by
          change Matrix.rank Mᵀ = Matrix.rank M; exact Matrix.rank_transpose M
        rw [hrkT] at hrn
        simpa [ZMod.card, show finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) = n - Matrix.rank M by omega] using hc
      have hk2 : Fintype.card (LinearMap.ker M.mulVecLin) = 2 ^ (n - Matrix.rank M) := by
        have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker M.mulVecLin)
        have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
        rw [Module.finrank_fin_fun] at hrn
        have hrkM : finrank (ZMod 2) (LinearMap.range M.mulVecLin) = Matrix.rank M := rfl
        rw [hrkM] at hrn
        simpa [ZMod.card, show finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = n - Matrix.rank M by omega] using hc
      rw [hk1, hk2, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      have hrk_le_n : Matrix.rank M ≤ n := by
        have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
        rw [Module.finrank_fin_fun] at this; change Matrix.rank M + _ = n at this; omega
      refine Nat.pow_le_pow_right (by omega) ?_
      have h1 : (n - Matrix.rank M) * a₁ + (n - Matrix.rank M) * a₂ + (a₁ + a₂) * (b + 1) =
          (a₁ + a₂) * ((n - Matrix.rank M) + (b + 1)) := by ring
      rw [h1]
      exact Nat.mul_le_mul_left (a₁ + a₂) (by omega)
    -- Double-count bad pairs `(p, M)`: total `< |Ω|`, so some `p ∈ Ω` kills ALL `M ∈ Sbad`!
    let hitCount : Ω → ℕ := fun p =>
      (Sbad.filter fun M =>
        (∀ i : Fin a₁, Mᵀ.mulVec (p.1 i) = 0) ∧ (∀ j : Fin a₂, M.mulVec (p.2 j) = 0)).card
    have hsum_eq : ∑ p : Ω, hitCount p =
        ∑ M ∈ Sbad, (Finset.univ.filter fun p : Ω =>
          (∀ i : Fin a₁, Mᵀ.mulVec (p.1 i) = 0) ∧ (∀ j : Fin a₂, M.mulVec (p.2 j) = 0)).card := by
      simp only [hitCount, Finset.card_filter]; exact Finset.sum_comm
    have hsum_lt : ∑ p : Ω, hitCount p < Fintype.card Ω := by
      have hmul : (∑ p : Ω, hitCount p) * 2 ^ ((a₁ + a₂) * (b + 1)) <
          Fintype.card Ω * 2 ^ ((a₁ + a₂) * (b + 1)) := by
        rw [hsum_eq, Finset.sum_mul]
        calc ∑ M ∈ Sbad, (Finset.univ.filter fun p : Ω =>
                (∀ i : Fin a₁, Mᵀ.mulVec (p.1 i) = 0) ∧ (∀ j : Fin a₂, M.mulVec (p.2 j) = 0)).card *
                2 ^ ((a₁ + a₂) * (b + 1))
            ≤ ∑ _M ∈ Sbad, Fintype.card Ω := Finset.sum_le_sum hbad_pair
          _ = Sbad.card * Fintype.card Ω := by rw [Finset.sum_const, smul_eq_mul]
          _ < 2 ^ ((a₁ + a₂) * (b + 1)) * Fintype.card Ω := by
              have hSlt : Sbad.card < 2 ^ ((a₁ + a₂) * (b + 1)) :=
                lt_of_lt_of_le hSbad_lt (Nat.pow_le_pow_right (by omega) hbound)
              exact Nat.mul_lt_mul_of_pos_right hSlt (by rw [hcardΩ]; positivity)
          _ = Fintype.card Ω * 2 ^ ((a₁ + a₂) * (b + 1)) := mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hex_p : ∃ p : Ω, hitCount p = 0 := by
      by_contra hall; push Not at hall
      have hge : Fintype.card Ω ≤ ∑ p : Ω, hitCount p := by
        calc Fintype.card Ω = ∑ _p : Ω, 1 := by simp
          _ ≤ ∑ p : Ω, hitCount p := Finset.sum_le_sum fun p _ => Nat.pos_of_ne_zero (hall p)
      omega
    obtain ⟨⟨u, v⟩, hp0⟩ := hex_p
    let U₁ := Submodule.span (ZMod 2) (Set.range u)
    let V₁ := Submodule.span (ZMod 2) (Set.range v)
    have hU₁ : finrank (ZMod 2) U₁ ≤ a₁ := by
      have h1 := finrank_span_le_card (R := ZMod 2) (Set.range u)
      have h2 : (Set.range u).toFinset.card ≤ a₁ := by
        calc (Set.range u).toFinset.card = (Finset.univ.image u).card := by congr 1; ext x; simp
          _ ≤ (Finset.univ : Finset (Fin a₁)).card := Finset.card_image_le
          _ = a₁ := Fintype.card_fin a₁
      simpa [Nat.card_eq_fintype_card] using le_trans h1 h2
    have hV₁ : finrank (ZMod 2) V₁ ≤ a₂ := by
      have h1 := finrank_span_le_card (R := ZMod 2) (Set.range v)
      have h2 : (Set.range v).toFinset.card ≤ a₂ := by
        calc (Set.range v).toFinset.card = (Finset.univ.image v).card := by congr 1; ext x; simp
          _ ≤ (Finset.univ : Finset (Fin a₂)).card := Finset.card_image_le
          _ = a₂ := Fintype.card_fin a₂
      simpa [Nat.card_eq_fintype_card] using le_trans h1 h2
    refine ⟨U₁, V₁, hU₁, hV₁, fun M hMH hMU hMV => ?_⟩
    by_contra hgt; push Not at hgt
    have hmem : M ∈ Sbad.filter (fun M =>
        (∀ i : Fin a₁, Mᵀ.mulVec (u i) = 0) ∧ (∀ j : Fin a₂, M.mulVec (v j) = 0)) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMH, hgt⟩,
        fun i => hMU (u i) (Submodule.subset_span ⟨i, rfl⟩),
        fun j => hMV (v j) (Submodule.subset_span ⟨j, rfl⟩)⟩
    have hpos : 0 < hitCount (u, v) := Finset.card_pos.mpr ⟨M, hmem⟩
    omega

/-- **Two-Sided Inner-Cut Linear Correction over `𝔽₂`** (aligned with Track 12). -/
theorem stepB_two_sided_correction {n b : ℕ}
    (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (U₁ V₁ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hrk : ∀ M ∈ H, (∀ u ∈ U₁, Mᵀ.mulVec u = 0) → (∀ v ∈ V₁, M.mulVec v = 0) → Matrix.rank M ≤ b) :
    ∃ (U W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      finrank (ZMod 2) U ≤ finrank (ZMod 2) U₁ + b ∧
      finrank (ZMod 2) W ≤ b ∧
      ∃ (Γ₁ : dataSubspace (vecPerp W) →ₗ[ZMod 2] corrSubspace U)
        (Γ₂ : dataSubspace (vecPerp W) →ₗ[ZMod 2] dataSubspace V₁),
        ∀ A₀ : dataSubspace (vecPerp W), A₀.1 + (Γ₁ A₀).1 + (Γ₂ A₀).1 ∈ matPerp H := by
  classical
  let H' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    H ⊓ matPerp (corrSubspace U₁) ⊓ matPerp (dataSubspace V₁)
  let sH' : Finset (Matrix (Fin n) (Fin n) (ZMod 2)) := Finset.univ.filter (· ∈ H')
  have hsH'_ne : sH'.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, H'.zero_mem⟩⟩
  obtain ⟨Mstar, hMstar_mem, hMstar_max⟩ := Finset.exists_max_image sH' Matrix.rank hsH'_ne
  have hMstar_H' : Mstar ∈ H' := (Finset.mem_filter.mp hMstar_mem).2
  set r := Matrix.rank Mstar
  have hr_le : r ≤ b := hrk Mstar hMstar_H'.1.1
    ((mem_matPerp_corrSubspace_iff U₁ Mstar).mp hMstar_H'.1.2)
    ((mem_matPerp_dataSubspace_iff V₁ Mstar).mp hMstar_H'.2)
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.range Mstarᵀ.mulVecLin
  have hW_dim : finrank (ZMod 2) W = r := by
    change Matrix.rank Mstarᵀ = Matrix.rank Mstar; exact Matrix.rank_transpose Mstar
  let bW : Module.Basis (Fin r) (ZMod 2) W := Module.finBasisOfFinrankEq (ZMod 2) W hW_dim
  choose v hv using fun i : Fin r => (bW i).2
  let U₂ : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) := U₁ ⊔ U₂
  have hU₂_dim : finrank (ZMod 2) U₂ ≤ r := by
    have h1 := finrank_span_le_card (R := ZMod 2) (Set.range v)
    have h2 : (Set.range v).toFinset.card ≤ r := by
      calc (Set.range v).toFinset.card = (Finset.univ.image v).card := by congr 1; ext x; simp
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = r := Fintype.card_fin r
    simpa [Nat.card_eq_fintype_card] using le_trans h1 h2
  have hU_dim : finrank (ZMod 2) U ≤ finrank (ZMod 2) U₁ + b := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    show finrank (ZMod 2) ↥(U₁ ⊔ U₂) ≤ _; omega
  have himmune : ∀ N ∈ H ⊓ matPerp (corrSubspace U) ⊓ matPerp (dataSubspace V₁),
      LinearMap.range Nᵀ.mulVecLin ≤ W := by
    intro N ⟨⟨hNH, hNU⟩, hNV⟩
    change N ∈ H at hNH
    change N ∈ matPerp (corrSubspace U) at hNU
    change N ∈ matPerp (dataSubspace V₁) at hNV
    rw [mem_matPerp_corrSubspace_iff] at hNU
    have hNH' : N ∈ H' := ⟨⟨hNH, (mem_matPerp_corrSubspace_iff U₁ N).mpr fun x hx =>
      hNU x (Submodule.mem_sup_left hx)⟩, hNV⟩
    have hsum_H' : Mstar + N ∈ H' := H'.add_mem hMstar_H' hNH'
    have hsum_rk : Matrix.rank (Mstar + N) ≤ r :=
      hMstar_max (Mstar + N) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_H'⟩)
    have hW_le_sum : W ≤ LinearMap.range (Mstar + N)ᵀ.mulVecLin := by
      intro w hw
      have hw_eq : w = ∑ i : Fin r, bW.repr ⟨w, hw⟩ i • (bW i).1 := by
        have hsp := (bW.sum_repr ⟨w, hw⟩).symm
        calc w = (∑ i : Fin r, bW.repr ⟨w, hw⟩ i • bW i).1 := congrArg Subtype.val hsp
          _ = ∑ i : Fin r, bW.repr ⟨w, hw⟩ i • (bW i).1 := by rw [Submodule.coe_sum]; rfl
      rw [hw_eq]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨v i, ?_⟩
      change (Mstar + N)ᵀ.mulVec (v i) = (bW i).1
      have hvi : Mstarᵀ.mulVec (v i) = (bW i).1 := hv i
      rw [Matrix.transpose_add, Matrix.add_mulVec, hvi,
          hNU (v i) (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)), add_zero]
    have hsum_dim : finrank (ZMod 2) (LinearMap.range (Mstar + N)ᵀ.mulVecLin) ≤ finrank (ZMod 2) W := by
      have hrkT : finrank (ZMod 2) (LinearMap.range (Mstar + N)ᵀ.mulVecLin) = Matrix.rank (Mstar + N) := by
        change Matrix.rank (Mstar + N)ᵀ = Matrix.rank (Mstar + N); exact Matrix.rank_transpose _
      rw [hrkT, hW_dim]; exact hsum_rk
    have hW_eq_sum : W = LinearMap.range (Mstar + N)ᵀ.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hW_le_sum (le_antisymm (Submodule.finrank_mono hW_le_sum) hsum_dim)
    rintro _ ⟨x, rfl⟩
    have h1 : (Mstar + N)ᵀ.mulVecLin x ∈ W := by rw [hW_eq_sum]; exact ⟨x, rfl⟩
    have h2 : Mstarᵀ.mulVecLin x ∈ W := ⟨x, rfl⟩
    have hadd : (Mstar + N)ᵀ.mulVecLin x + Mstarᵀ.mulVecLin x = Nᵀ.mulVecLin x := by
      funext j; simp only [Matrix.mulVecLin_apply, Pi.add_apply, Matrix.transpose_add, Matrix.add_mulVec]
      calc (Mstarᵀ.mulVec x j + Nᵀ.mulVec x j) + Mstarᵀ.mulVec x j
          = (Mstarᵀ.mulVec x j + Mstarᵀ.mulVec x j) + Nᵀ.mulVec x j := by ring
        _ = Nᵀ.mulVec x j := by rw [zmod2_add_self, zero_add]
    rw [← hadd]; exact W.add_mem h1 h2
  have hdata_le : dataSubspace (vecPerp W) ≤ matPerp H ⊔ corrSubspace U ⊔ dataSubspace V₁ := by
    intro A₀ hA₀
    have hperp : A₀ ∈ matPerp (H ⊓ matPerp (corrSubspace U) ⊓ matPerp (dataSubspace V₁)) := by
      intro N hN; unfold matDot
      refine Finset.sum_eq_zero fun i _ => ?_
      have hrow_W : N i ∈ W := by
        have hmem : Nᵀ.mulVecLin (Pi.single i 1) ∈ W := himmune N hN ⟨Pi.single i 1, rfl⟩
        have heq : Nᵀ.mulVecLin (Pi.single i 1) = N i := by funext j; simp
        rwa [heq] at hmem
      simpa [dotProduct, mul_comm] using hA₀ i (N i) hrow_W
    rw [matPerp_inf, matPerp_inf, matPerp_matPerp, matPerp_matPerp] at hperp
    exact hperp
  let bD := Module.finBasis (ZMod 2) (dataSubspace (vecPerp W))
  have hex_corr : ∀ t, ∃ p : corrSubspace U × dataSubspace V₁,
      (bD t).1 + p.1.1 + p.2.1 ∈ matPerp H := by
    intro t
    have hmem := hdata_le (bD t).2
    rcases Submodule.mem_sup.mp hmem with ⟨A12, hA12, C₂, hC₂, hsum1⟩
    rcases Submodule.mem_sup.mp hA12 with ⟨A', hA', C₁, hC₁, hsum2⟩
    refine ⟨(⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩), ?_⟩
    have heq : (bD t).1 + C₁ + C₂ = A' := by
      rw [← hsum1, ← hsum2]; ext i j; simp only [Matrix.add_apply]
      calc A' i j + C₁ i j + C₂ i j + C₁ i j + C₂ i j
          = A' i j + (C₁ i j + C₁ i j) + (C₂ i j + C₂ i j) := by ring
        _ = A' i j := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
    rw [heq]; exact hA'
  choose corr hcorr using hex_corr
  let Γ₁ : dataSubspace (vecPerp W) →ₗ[ZMod 2] corrSubspace U := bD.constr (ZMod 2) (fun t => (corr t).1)
  let Γ₂ : dataSubspace (vecPerp W) →ₗ[ZMod 2] dataSubspace V₁ := bD.constr (ZMod 2) (fun t => (corr t).2)
  refine ⟨U, W, hU_dim, by omega, Γ₁, Γ₂, fun A₀ => ?_⟩
  have hrep : A₀ = ∑ t, bD.repr A₀ t • bD t := (bD.sum_repr A₀).symm
  have hA₀ : A₀.1 + (Γ₁ A₀).1 + (Γ₂ A₀).1 =
      ∑ t, bD.repr A₀ t • ((bD t).1 + (corr t).1.1 + (corr t).2.1) := by
    conv_lhs => rw [hrep, map_sum, map_sum]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_smul, Γ₁, Γ₂,
      Module.Basis.constr_basis, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by simp [smul_add]
  rw [hA₀]
  exact Submodule.sum_mem _ fun t _ => (matPerp H).smul_mem _ (hcorr t)

/-- Given `U ≤ 𝔽₂^n` and `k + dim U ≤ n`, constructs `P ∈ 𝔽₂^{k×n}` (rows in `vecPerp U`)
and `L ∈ 𝔽₂^{n×k}` with `P * L = 1`. -/
lemma exists_outer_proj_right_inv {n k : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hk : k + finrank (ZMod 2) U ≤ n) :
    ∃ (P : Matrix (Fin k) (Fin n) (ZMod 2)) (L : Matrix (Fin n) (Fin k) (ZMod 2)),
      (∀ i : Fin k, P i ∈ vecPerp U) ∧ P * L = 1 := by
  classical
  have hdim : k ≤ finrank (ZMod 2) (vecPerp U) := by have := finrank_vecPerp_add U; omega
  let bU := Module.finBasis (ZMod 2) (vecPerp U)
  let P : Matrix (Fin k) (Fin n) (ZMod 2) :=
    Matrix.of fun i => (bU ⟨i.1, lt_of_lt_of_le i.isLt hdim⟩).1
  have hP_rows : ∀ i : Fin k, P i ∈ vecPerp U := fun i =>
    (bU ⟨i.1, lt_of_lt_of_le i.isLt hdim⟩).2
  have hsurj : Function.Surjective P.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : finrank (ZMod 2) (LinearMap.range P.mulVecLin) < k := by
      have hle : finrank (ZMod 2) (LinearMap.range P.mulVecLin) ≤ k := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range P.mulVecLin)
      by_contra hge; exact hne (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
    have hperp_pos : 0 < finrank (ZMod 2) (vecPerp (LinearMap.range P.mulVecLin)) := by
      have := finrank_vecPerp_add (LinearMap.range P.mulVecLin); omega
    have hperp_ne : vecPerp (LinearMap.range P.mulVecLin) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hperp_pos; omega
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne
    have hlin : ∑ i : Fin k, c i • (bU ⟨i.1, lt_of_lt_of_le i.isLt hdim⟩) = 0 := by
      apply Subtype.ext; ext j
      have h0 := hc_mem (P.mulVec (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
      simp only [dotProduct, Matrix.mulVec, P, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      simpa [Submodule.coe_sum, Finset.sum_apply, mul_comm] using h0
    have hind := bU.linearIndependent
    rw [Fintype.linearIndependent_iff] at hind
    let cExt : Fin (finrank (ZMod 2) (vecPerp U)) → ZMod 2 := fun t =>
      if h : t.1 < k then c ⟨t.1, h⟩ else 0
    have hsum_ext : ∑ t : Fin (finrank (ZMod 2) (vecPerp U)), cExt t • bU t = 0 := by
      rw [← hlin]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun t : Fin (finrank (ZMod 2) (vecPerp U)) => t.1 < k)]
      have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin (finrank (ZMod 2) (vecPerp U)) => ¬ t.1 < k),
          cExt t • bU t = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have hnt := (Finset.mem_filter.mp ht).2
          simp [cExt, hnt]
      rw [h0, add_zero]
      symm
      refine Finset.sum_nbij (fun i : Fin k => (⟨i.1, lt_of_lt_of_le i.isLt hdim⟩ : Fin (finrank (ZMod 2) (vecPerp U))))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun t ht => ⟨⟨t.1, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp [cExt, i.isLt])
    have hall0 := hind cExt hsum_ext
    apply hc_ne; ext i
    have hi := hall0 ⟨i.1, lt_of_lt_of_le i.isLt hdim⟩
    simpa [cExt, i.isLt] using hi
  obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective P.mulVecLin
    (LinearMap.range_eq_top.mpr hsurj)
  let L : Matrix (Fin n) (Fin k) (ZMod 2) := Matrix.of fun i j => sec (Pi.single j 1) i
  refine ⟨P, L, hP_rows, ?_⟩
  ext i j
  have h1 := congrFun (LinearMap.congr_fun hsec (Pi.single j 1)) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, L, Matrix.one_apply, Pi.single_apply, eq_comm] using h1

/-! ### 1.4 `[NEW CORE INFRA]` Row-Filtration Projection Back-Substitution Over `𝔽₂` -/

/-- **Row-Filtration Projection Back-Substitution Lemma (Purely Over `𝔽₂`, Zero Field Extensions!):**
Given ANY matrix subspace `V_A ≤ Mat_n(𝔽₂)` of codimension `≤ h_A`, and ANY subspaces
`V₁B, W_B ≤ 𝔽₂^n` (`dim V₁B ≤ a₂, dim W_B ≤ b`):
for ANY integers `m, k, p` with `1 ≤ m`, `k + 1 ≤ m`, and
`2 * p * n ≤ (n * n - h_A - n * (a₂ + b)) - n * (m - 1)` (assuming `h_A + n * (a₂ + b) + n * (m - 1) ≤ n * n`
and `0 < n`), there exist:
- `P ∈ 𝔽₂^{p×n}` (row-selector matrix for `p` distinct rows),
- `T ∈ 𝔽₂^{n×k}` with **all columns in `vecPerp W_B`**,
- a linear map `ΦA : Mat_{p×k}(𝔽₂) →ₗ[𝔽₂] Mat_n(𝔽₂)` such that:
  1. `ΦA X ∈ V_A` AND **all rows of `ΦA X` lie in `vecPerp V₁B`** (killing any `D₂` with columns in `V₁B`!),
  2. **`P * ΦA X * T = X` identically** for ALL `X ∈ Mat_{p×k}(𝔽₂)`! -/
theorem row_filtration_backsub_proj {n h_A a₂ b m k p : ℕ}
    (hn_pos : 0 < n)
    (V_A : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (V₁B W_B : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hVA_codim : n * n - finrank (ZMod 2) V_A ≤ h_A)
    (hV₁B : finrank (ZMod 2) V₁B ≤ a₂)
    (hW_B : finrank (ZMod 2) W_B ≤ b)
    (hm : 1 ≤ m) (hkm : k + 1 ≤ m)
    (hp_bound : h_A + n * (a₂ + b) + n * (m - 1) + 2 * p * n ≤ n * n) :
    ∃ (P : Matrix (Fin p) (Fin n) (ZMod 2))
      (T : Matrix (Fin n) (Fin k) (ZMod 2))
      (ΦA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
      (∀ r : Fin k, (fun j => T j r) ∈ vecPerp W_B) ∧
      (∀ X, ΦA X ∈ V_A) ∧
      (∀ X (i : Fin n), (ΦA X) i ∈ vecPerp V₁B) ∧
      (∀ X, P * ΦA X * T = X) := by
  classical
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨0, 0, 0, fun _ => (vecPerp W_B).zero_mem, fun _ => V_A.zero_mem,
      fun _ _ => (vecPerp V₁B).zero_mem, fun X => ?_⟩
    ext i j; exact Fin.elim0 i
  · -- Step 1: Restrict `V_A` to `V_A' = V_A ⊓ dataSubspace (vecPerp V₁B)`.
    let VA' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
      V_A ⊓ dataSubspace (vecPerp V₁B)
    have hVA'_dim : n * n ≤ finrank (ZMod 2) VA' + h_A + n * a₂ := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V_A (dataSubspace (vecPerp V₁B))
      change finrank (ZMod 2) ↥(V_A ⊔ dataSubspace (vecPerp V₁B)) + finrank (ZMod 2) VA' =
        finrank (ZMod 2) V_A + finrank (ZMod 2) (dataSubspace (vecPerp V₁B)) at hsup
      have hsup_le : finrank (ZMod 2) ↥(V_A ⊔ dataSubspace (vecPerp V₁B)) ≤ n * n := by
        have h := Submodule.finrank_le (V_A ⊔ dataSubspace (vecPerp V₁B))
        rwa [(matFlattenEquiv n).finrank_eq, Module.finrank_fin_fun] at h
      have hdata : finrank (ZMod 2) (dataSubspace (vecPerp V₁B)) = n * finrank (ZMod 2) (vecPerp V₁B) :=
        finrank_dataSubspace (vecPerp V₁B)
      have hvp := finrank_vecPerp_add V₁B
      have hmul : n * finrank (ZMod 2) (vecPerp V₁B) + n * finrank (ZMod 2) V₁B = n * n := by
        rw [← mul_add, hvp]
      have hna₂ : n * finrank (ZMod 2) V₁B ≤ n * a₂ := Nat.mul_le_mul_left n hV₁B
      have hVA_le : finrank (ZMod 2) V_A ≤ n * n := by
        have h := Submodule.finrank_le V_A
        rwa [(matFlattenEquiv n).finrank_eq, Module.finrank_fin_fun] at h
      omega
    -- Step 2: Row filtration `F r = {A ∈ VA' | ∀ i < r, A i = 0}` and pivot row spaces `S i`.
    let F : ℕ → Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) := fun r =>
      { carrier := { A | A ∈ VA' ∧ ∀ i : Fin n, i.1 < r → A i = 0 }
        zero_mem' := ⟨VA'.zero_mem, fun _ _ => rfl⟩
        add_mem' := fun h1 h2 => ⟨VA'.add_mem h1.1 h2.1, fun i hi => by
          funext j; simp [Matrix.add_apply, h1.2 i hi, h2.2 i hi]⟩
        smul_mem' := fun c _ h => ⟨VA'.smul_mem c h.1, fun i hi => by
          funext j; simp [Matrix.smul_apply, h.2 i hi]⟩ }
    let rowMap : ∀ i : Fin n, F i.1 →ₗ[ZMod 2] (Fin n → ZMod 2) := fun i =>
      { toFun := fun A => A.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let S : Fin n → Submodule (ZMod 2) (Fin n → ZMod 2) := fun i => LinearMap.range (rowMap i)
    have hF_step : ∀ r : ℕ, (hr : r < n) →
        finrank (ZMod 2) (S ⟨r, hr⟩) + finrank (ZMod 2) (F (r + 1)) = finrank (ZMod 2) (F r) := by
      intro r hr
      let i : Fin n := ⟨r, hr⟩
      let eKer : LinearMap.ker (rowMap i) ≃ₗ[ZMod 2] F (r + 1) :=
        { toFun := fun A => ⟨A.1.1, A.1.2.1, fun j hj => by
            by_cases hlt : j.1 < r
            · exact A.1.2.2 j hlt
            · have hji : j = i := Fin.ext (by change j.1 = r; omega)
              subst hji; exact A.2⟩
          invFun := fun A => ⟨⟨A.1, A.2.1, fun j hj => A.2.2 j (by
              have hjr : j.1 < r := hj; omega)⟩,
            A.2.2 i (show i.1 < r + 1 by change r < r + 1; omega)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hrn := LinearMap.finrank_range_add_finrank_ker (rowMap i)
      rwa [eKer.finrank_eq] at hrn
    have hF0 : finrank (ZMod 2) (F 0) = finrank (ZMod 2) VA' := by
      have heq : F 0 = VA' := by
        ext A; simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, fun i hi => by omega⟩⟩
      rw [heq]
    have hFn : finrank (ZMod 2) (F n) = 0 := by
      have heq : F n = ⊥ := by
        ext A; simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, Submodule.mem_bot]
        constructor
        · intro h; ext i j; exact congrFun (h.2 i i.isLt) j
        · intro h; subst h; exact ⟨VA'.zero_mem, fun _ _ => rfl⟩
      rw [heq, finrank_bot]
    have hsum_S : ∑ i : Fin n, finrank (ZMod 2) (S i) = finrank (ZMod 2) VA' := by
      have htel : ∀ r : ℕ, r ≤ n →
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), finrank (ZMod 2) (S i)) +
            finrank (ZMod 2) (F r) = finrank (ZMod 2) VA' := by
        intro r; induction r with
        | zero =>
            intro _; simp [hF0]
        | succ r ih =>
            intro hr
            have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < r + 1) =
                insert ⟨r, by omega⟩ (Finset.univ.filter (fun i : Fin n => i.1 < r)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · intro h; by_cases hlt : i.1 < r
                · exact Or.inr hlt
                · exact Or.inl (Fin.ext (by change i.1 = r; omega))
              · rintro (rfl | hlt)
                · change r < r + 1; omega
                · omega
            have hnot : (⟨r, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.1 < r) := by
              simp
            rw [hfilt, Finset.sum_insert hnot]
            have h1 := ih (by omega)
            have h2 := hF_step r (by omega)
            omega
      have h := htel n (le_refl n)
      have hall : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by
        ext i; simp
      rw [hall, hFn, add_zero] at h
      exact h
    -- Step 3: Project `S i` onto `(vecPerp W_B) →ₗ 𝔽₂` via `π(v)(w) = dotProduct v w` (`ker π = W_B`)!
    let π : (Fin n → ZMod 2) →ₗ[ZMod 2] (vecPerp W_B →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun v => (vecDotToDual n v).comp (vecPerp W_B).subtype
        map_add' := fun _ _ => by ext w; simp
        map_smul' := fun _ _ => by ext w; simp }
    have hkerπ : LinearMap.ker π = W_B := by
      have h1 : LinearMap.ker π = vecPerp (vecPerp W_B) := by
        ext v
        change π v = 0 ↔ ∀ w ∈ vecPerp W_B, dotProduct v w = 0
        constructor
        · intro h w hw; simpa [π, vecDotToDual_apply] using LinearMap.congr_fun h ⟨w, hw⟩
        · intro h; ext ⟨w, hw⟩; simpa [π, vecDotToDual_apply] using h w hw
      rw [h1, vecPerp_vecPerp]
    let Sbar : Fin n → Submodule (ZMod 2) (vecPerp W_B →ₗ[ZMod 2] ZMod 2) := fun i => (S i).map π
    have hSbar_ge : ∀ i : Fin n, finrank (ZMod 2) (S i) ≤ finrank (ZMod 2) (Sbar i) + b := by
      intro i
      let φ : S i →ₗ[ZMod 2] (vecPerp W_B →ₗ[ZMod 2] ZMod 2) := π.comp (S i).subtype
      have hrg : LinearMap.range φ = Sbar i := by
        ext f; simp [φ, Sbar, LinearMap.mem_range, Submodule.mem_map]
      have hker_le : finrank (ZMod 2) (LinearMap.ker φ) ≤ b := by
        let ι : LinearMap.ker φ →ₗ[ZMod 2] W_B :=
          { toFun := fun x => ⟨x.1.1, by
              have hx : x.1.1 ∈ LinearMap.ker π := x.2
              rwa [hkerπ] at hx⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hinj : Function.Injective ι := fun x y h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : W_B => z.1) h))
        exact le_trans (LinearMap.finrank_le_finrank_of_injective hinj) hW_B
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [hrg] at hrn; omega
    have hSbar_le_n : ∀ i : Fin n, finrank (ZMod 2) (Sbar i) ≤ n := by
      intro i
      have h1 := Submodule.finrank_le (Sbar i)
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at h1
      have h2 := finrank_vecPerp_add W_B
      omega
    -- Markov bound: `I₀ = {i | m ≤ finrank (Sbar i)}` has `2 * p ≤ I₀.card`!
    let I₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => m ≤ finrank (ZMod 2) (Sbar i)
    have hI₀_card : 2 * p ≤ I₀.card := by
      have hsum_ge : finrank (ZMod 2) VA' ≤ (∑ i : Fin n, finrank (ZMod 2) (Sbar i)) + n * b := by
        rw [← hsum_S]
        calc ∑ i : Fin n, finrank (ZMod 2) (S i)
            ≤ ∑ i : Fin n, (finrank (ZMod 2) (Sbar i) + b) := Finset.sum_le_sum fun i _ => hSbar_ge i
          _ = (∑ i : Fin n, finrank (ZMod 2) (Sbar i)) + ∑ _i : Fin n, b := Finset.sum_add_distrib
          _ = (∑ i : Fin n, finrank (ZMod 2) (Sbar i)) + n * b := by simp
      have hsum_ub : ∑ i : Fin n, finrank (ZMod 2) (Sbar i) ≤ I₀.card * n + n * (m - 1) := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin n => m ≤ finrank (ZMod 2) (Sbar i))]
        have h1 : ∑ i ∈ I₀, finrank (ZMod 2) (Sbar i) ≤ I₀.card * n := by
          calc ∑ i ∈ I₀, finrank (ZMod 2) (Sbar i)
              ≤ ∑ _i ∈ I₀, n := Finset.sum_le_sum fun i _ => hSbar_le_n i
            _ = I₀.card * n := by simp
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ m ≤ finrank (ZMod 2) (Sbar i)),
            finrank (ZMod 2) (Sbar i) ≤ n * (m - 1) := by
          calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n => ¬ m ≤ finrank (ZMod 2) (Sbar i)), (m - 1) :=
                Finset.sum_le_sum fun i hi => by
                  have := (Finset.mem_filter.mp hi).2; omega
            _ = (Finset.univ.filter (fun i : Fin n => ¬ m ≤ finrank (ZMod 2) (Sbar i))).card * (m - 1) := by simp
            _ ≤ n * (m - 1) := Nat.mul_le_mul_right _ (by
                simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)
        exact Nat.add_le_add h1 h2
      have hmul : 2 * p * n ≤ I₀.card * n := by
        have hna : n * (a₂ + b) = n * a₂ + n * b := mul_add n a₂ b
        omega
      exact Nat.le_of_mul_le_mul_right hmul hn_pos
    -- Step 4: Pure `ℕ` averaging over `T : Fin k → vecPerp W_B`!
    let evalT : (Fin k → vecPerp W_B) → (i : Fin n) → S i →ₗ[ZMod 2] (Fin k → ZMod 2) :=
      fun T i =>
        { toFun := fun v r => dotProduct v.1 (T r).1
          map_add' := fun _ _ => by funext r; exact add_dotProduct _ _ _
          map_smul' := fun _ _ => by funext r; simp [smul_dotProduct] }
    have hbad_count : ∀ i ∈ I₀,
        (Finset.univ.filter fun T : Fin k → vecPerp W_B =>
          ¬ Function.Surjective (evalT T i)).card * 2 ^ m ≤
          (2 ^ k - 1) * Fintype.card (Fin k → vecPerp W_B) := by
      intro i hi
      have hmi : m ≤ finrank (ZMod 2) (Sbar i) := (Finset.mem_filter.mp hi).2
      -- `K_i = {w ∈ vecPerp W_B | ∀ v ∈ S i, dotProduct v w = 0}` has `dim K_i + dim (Sbar i) = dim (vecPerp W_B)`.
      let Ki : Submodule (ZMod 2) (vecPerp W_B) :=
        { carrier := { w | ∀ v ∈ S i, dotProduct v w.1 = 0 }
          zero_mem' := fun _ _ => by simp
          add_mem' := fun h1 h2 v hv => by rw [Submodule.coe_add, dotProduct_add, h1 v hv, h2 v hv, add_zero]
          smul_mem' := fun c _ h v hv => by rw [Submodule.coe_smul_of_tower, dotProduct_smul, h v hv, smul_zero] }
      have hKi_dim : finrank (ZMod 2) Ki + finrank (ZMod 2) (Sbar i) = finrank (ZMod 2) (vecPerp W_B) := by
        -- `Ki ≃ₗ vecPerp (S i ⊔ W_B)`!
        let eKi : Ki ≃ₗ[ZMod 2] vecPerp (S i ⊔ W_B) :=
          { toFun := fun w => ⟨w.1.1, fun u hu => by
              rcases Submodule.mem_sup.mp hu with ⟨v, hv, z, hz, rfl⟩
              rw [dotProduct_add, dotProduct_comm w.1.1 v, w.2 v hv, w.1.2 z hz, add_zero]⟩
            invFun := fun w => ⟨⟨w.1, fun z hz => w.2 z (Submodule.mem_sup_right hz)⟩,
              fun v hv => by rw [dotProduct_comm]; exact w.2 v (Submodule.mem_sup_left hv)⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        -- `dim (Sbar i) + dim (S i ⊓ W_B) = dim (S i)` from rank-nullity on `π |_{S i}`!
        let φi : S i →ₗ[ZMod 2] (vecPerp W_B →ₗ[ZMod 2] ZMod 2) := π.comp (S i).subtype
        have hrg_i : LinearMap.range φi = Sbar i := by
          ext f; simp [φi, Sbar, LinearMap.mem_range, Submodule.mem_map]
        let eKer_i : LinearMap.ker φi ≃ₗ[ZMod 2] ↥(S i ⊓ W_B) :=
          { toFun := fun x => ⟨x.1.1, x.1.2, by have hx : x.1.1 ∈ LinearMap.ker π := x.2; rwa [hkerπ] at hx⟩
            invFun := fun x => ⟨⟨x.1, x.2.1⟩, by change x.1 ∈ LinearMap.ker π; rw [hkerπ]; exact x.2.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hrn_i := LinearMap.finrank_range_add_finrank_ker φi
        rw [hrg_i, eKer_i.finrank_eq] at hrn_i
        have hsup_i := Submodule.finrank_sup_add_finrank_inf_eq (S i) W_B
        have hp1 := finrank_vecPerp_add (S i ⊔ W_B)
        have hp2 := finrank_vecPerp_add W_B
        rw [eKi.finrank_eq]
        omega
      -- Every bad `T` has some nonzero `c : Fin k → 𝔽₂` with `∑ r, c r • T r ∈ Ki`!
      let nzC : Finset (Fin k → ZMod 2) := Finset.univ.filter (· ≠ 0)
      have hnzC_card : nzC.card = 2 ^ k - 1 := by
        have h0 : (0 : Fin k → ZMod 2) ∈ (Finset.univ : Finset (Fin k → ZMod 2)) := Finset.mem_univ 0
        have hfilt : nzC = Finset.univ.erase 0 := by ext c; simp [nzC]
        rw [hfilt, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have hsub_union : (Finset.univ.filter fun T : Fin k → vecPerp W_B => ¬ Function.Surjective (evalT T i)) ⊆
          nzC.biUnion (fun c => Finset.univ.filter fun T : Fin k → vecPerp W_B => (∑ r : Fin k, c r • T r) ∈ Ki) := by
        intro T hT
        have hns := (Finset.mem_filter.mp hT).2
        have hne_top : LinearMap.range (evalT T i) ≠ ⊤ := fun htop => hns (LinearMap.range_eq_top.mp htop)
        have hperp_ne : vecPerp (LinearMap.range (evalT T i)) ≠ ⊥ := by
          intro hbot
          have h1 := finrank_vecPerp_add (LinearMap.range (evalT T i))
          rw [hbot, finrank_bot, zero_add] at h1
          exact hne_top (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact h1))
        obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne
        refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ne⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩⟩
        have h0 := hc_mem (evalT T i ⟨v, hv⟩) ⟨⟨v, hv⟩, rfl⟩
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, dotProduct_sum, dotProduct_smul,
          smul_eq_mul]
        simpa [dotProduct, evalT, mul_comm] using h0
      -- For each `c ≠ 0`, `|{T | ∑ c_r • T_r ∈ Ki}| * 2^{dim Sbar i} = |Fin k → vecPerp W_B|`!
      have hfiber_card : ∀ c ∈ nzC,
          (Finset.univ.filter fun T : Fin k → vecPerp W_B => (∑ r : Fin k, c r • T r) ∈ Ki).card *
            2 ^ m ≤ Fintype.card (Fin k → vecPerp W_B) := by
        intro c hc
        have hc_ne : c ≠ 0 := (Finset.mem_filter.mp hc).2
        have hex_r0 : ∃ r₀ : Fin k, c r₀ = 1 := by
          by_contra hall; push Not at hall
          apply hc_ne; ext r
          rcases zmod2_eq_zero_or_one (c r) with h | h
          · exact h
          · exact absurd h (hall r)
        obtain ⟨r₀, hr₀⟩ := hex_r0
        let Lc : (Fin k → vecPerp W_B) →ₗ[ZMod 2] vecPerp W_B :=
          { toFun := fun T => ∑ r : Fin k, c r • T r
            map_add' := fun _ _ => by simp [smul_add, Finset.sum_add_distrib]
            map_smul' := fun s T => by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [smul_comm]; rfl }
        have hLc_surj : Function.Surjective Lc := fun w => by
          refine ⟨fun r => if r = r₀ then w else 0, ?_⟩
          change ∑ r : Fin k, c r • (if r = r₀ then w else 0) = w
          rw [Finset.sum_eq_single r₀]
          · simp [hr₀]
          · intro r _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ r₀) hm
        -- `Lc⁻¹(Ki)` is a submodule of codimension `dim (vecPerp W_B) - dim Ki = dim (Sbar i)`!
        let Pre : Submodule (ZMod 2) (Fin k → vecPerp W_B) := Ki.comap Lc
        have hPre_dim : finrank (ZMod 2) Pre + finrank (ZMod 2) (Sbar i) =
            finrank (ZMod 2) (Fin k → vecPerp W_B) := by
          let q : (Fin k → vecPerp W_B) →ₗ[ZMod 2] (vecPerp W_B ⧸ Ki) := Ki.mkQ.comp Lc
          have hq_surj : Function.Surjective q := (Submodule.mkQ_surjective Ki).comp hLc_surj
          have hq_ker : LinearMap.ker q = Pre := by
            ext T; simp [q, Pre, Submodule.Quotient.mk_eq_zero]
          have hrn := LinearMap.finrank_range_add_finrank_ker q
          have hquot := Submodule.finrank_quotient_add_finrank Ki
          rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top, hq_ker] at hrn
          omega
        have hcard_Pre : (Finset.univ.filter fun T : Fin k → vecPerp W_B => Lc T ∈ Ki).card =
            2 ^ finrank (ZMod 2) Pre := by
          change (Finset.univ.filter fun T => T ∈ Pre).card = _
          rw [← Fintype.card_subtype]
          simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := Pre)
        have hcard_dom : Fintype.card (Fin k → vecPerp W_B) =
            2 ^ finrank (ZMod 2) (Fin k → vecPerp W_B) := by
          simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := Fin k → vecPerp W_B)
        change (Finset.univ.filter fun T : Fin k → vecPerp W_B => Lc T ∈ Ki).card * 2 ^ m ≤ _
        rw [hcard_Pre, hcard_dom, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      calc (Finset.univ.filter fun T : Fin k → vecPerp W_B => ¬ Function.Surjective (evalT T i)).card * 2 ^ m
          ≤ (nzC.biUnion fun c => Finset.univ.filter fun T : Fin k → vecPerp W_B =>
              (∑ r : Fin k, c r • T r) ∈ Ki).card * 2 ^ m :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub_union)
        _ ≤ (∑ c ∈ nzC, (Finset.univ.filter fun T : Fin k → vecPerp W_B =>
              (∑ r : Fin k, c r • T r) ∈ Ki).card) * 2 ^ m :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ c ∈ nzC, (Finset.univ.filter fun T : Fin k → vecPerp W_B =>
              (∑ r : Fin k, c r • T r) ∈ Ki).card * 2 ^ m := Finset.sum_mul _ _ _
        _ ≤ ∑ _c ∈ nzC, Fintype.card (Fin k → vecPerp W_B) := Finset.sum_le_sum hfiber_card
        _ = (2 ^ k - 1) * Fintype.card (Fin k → vecPerp W_B) := by rw [Finset.sum_const, smul_eq_mul, hnzC_card]
    -- Pigeonhole over `T : Fin k → vecPerp W_B`: `∃ T` with `p ≤ |{i ∈ I₀ : evalT T i surjective}|`!
    let goodSet : (Fin k → vecPerp W_B) → Finset (Fin n) := fun T =>
      I₀.filter fun i => Function.Surjective (evalT T i)
    have hsum_good : I₀.card * (2 ^ m - (2 ^ k - 1)) * Fintype.card (Fin k → vecPerp W_B) ≤
        (∑ T : Fin k → vecPerp W_B, (goodSet T).card) * 2 ^ m := by
      have hswap : ∑ T : Fin k → vecPerp W_B, (goodSet T).card =
          ∑ i ∈ I₀, (Finset.univ.filter fun T : Fin k → vecPerp W_B => Function.Surjective (evalT T i)).card := by
        simp only [goodSet, Finset.card_filter]; exact Finset.sum_comm
      rw [hswap, Finset.sum_mul]
      have hterm : ∀ i ∈ I₀,
          (2 ^ m - (2 ^ k - 1)) * Fintype.card (Fin k → vecPerp W_B) ≤
            (Finset.univ.filter fun T : Fin k → vecPerp W_B => Function.Surjective (evalT T i)).card * 2 ^ m := by
        intro i hi
        have htot : (Finset.univ.filter fun T : Fin k → vecPerp W_B => Function.Surjective (evalT T i)).card +
            (Finset.univ.filter fun T : Fin k → vecPerp W_B => ¬ Function.Surjective (evalT T i)).card =
            Fintype.card (Fin k → vecPerp W_B) := by
          have h := Finset.sum_filter_add_sum_filter_not
            (s := (Finset.univ : Finset (Fin k → vecPerp W_B)))
            (p := fun T => Function.Surjective (evalT T i)) (f := fun _ => (1 : ℕ))
          simpa using h
        have hbad := hbad_count i hi
        have hpow_le : 2 ^ k - 1 ≤ 2 ^ m := le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by omega) (by omega))
        have hsub : (2 ^ m - (2 ^ k - 1)) * Fintype.card (Fin k → vecPerp W_B) +
            (2 ^ k - 1) * Fintype.card (Fin k → vecPerp W_B) =
            2 ^ m * Fintype.card (Fin k → vecPerp W_B) := by
          rw [← add_mul, Nat.sub_add_cancel hpow_le]
        have hmul_tot : (Finset.univ.filter fun T => Function.Surjective (evalT T i)).card * 2 ^ m +
            (Finset.univ.filter fun T => ¬ Function.Surjective (evalT T i)).card * 2 ^ m =
            2 ^ m * Fintype.card (Fin k → vecPerp W_B) := by
          rw [← add_mul, htot, mul_comm]
        omega
      calc I₀.card * (2 ^ m - (2 ^ k - 1)) * Fintype.card (Fin k → vecPerp W_B)
          = ∑ _i ∈ I₀, (2 ^ m - (2 ^ k - 1)) * Fintype.card (Fin k → vecPerp W_B) := by
              rw [Finset.sum_const, smul_eq_mul, mul_assoc]
        _ ≤ ∑ i ∈ I₀, (Finset.univ.filter fun T => Function.Surjective (evalT T i)).card * 2 ^ m :=
              Finset.sum_le_sum hterm
    have hex_T : ∃ T : Fin k → vecPerp W_B, p ≤ (goodSet T).card := by
      by_contra hall; push Not at hall
      have hcardT_pos : 0 < Fintype.card (Fin k → vecPerp W_B) := Fintype.card_pos
      have h2m_half : 2 ^ m ≤ 2 * (2 ^ m - (2 ^ k - 1)) := by
        have h1 : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hkm
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        have h3 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        omega
      have hsum_le : ∑ T : Fin k → vecPerp W_B, (goodSet T).card ≤
          (p - 1) * Fintype.card (Fin k → vecPerp W_B) := by
        calc ∑ T : Fin k → vecPerp W_B, (goodSet T).card
            ≤ ∑ _T : Fin k → vecPerp W_B, (p - 1) := Finset.sum_le_sum fun T _ => by have := hall T; omega
          _ = (p - 1) * Fintype.card (Fin k → vecPerp W_B) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      have h1 : 2 * p * 2 ^ m * Fintype.card (Fin k → vecPerp W_B) ≤
          2 * (p - 1) * 2 ^ m * Fintype.card (Fin k → vecPerp W_B) := by
        calc 2 * p * 2 ^ m * Fintype.card (Fin k → vecPerp W_B)
            ≤ I₀.card * 2 ^ m * Fintype.card (Fin k → vecPerp W_B) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hI₀_card)
          _ ≤ I₀.card * (2 * (2 ^ m - (2 ^ k - 1))) * Fintype.card (Fin k → vecPerp W_B) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2m_half)
          _ = 2 * (I₀.card * (2 ^ m - (2 ^ k - 1)) * Fintype.card (Fin k → vecPerp W_B)) := by ring
          _ ≤ 2 * ((∑ T : Fin k → vecPerp W_B, (goodSet T).card) * 2 ^ m) :=
              Nat.mul_le_mul_left 2 hsum_good
          _ ≤ 2 * (((p - 1) * Fintype.card (Fin k → vecPerp W_B)) * 2 ^ m) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hsum_le)
          _ = 2 * (p - 1) * 2 ^ m * Fintype.card (Fin k → vecPerp W_B) := by ring
      have hpos : 0 < 2 ^ m * Fintype.card (Fin k → vecPerp W_B) := by positivity
      have hlt : 2 * (p - 1) < 2 * p := by omega
      have h2 := Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using h1) hpos
      omega
    obtain ⟨Tvec, hTvec⟩ := hex_T
    -- Step 5: Pick `p` strictly increasing good rows `i₀ < i₁ < … < i_{p-1}` & build linear back-substitution `ΦA`!
    let emb : Fin (goodSet Tvec).card ↪o Fin n := (goodSet Tvec).orderEmbOfFin rfl
    let idx : Fin p → Fin n := fun a => emb ⟨a.1, lt_of_lt_of_le a.isLt hTvec⟩
    have hidx_mono : ∀ {a₁ a₂ : Fin p}, a₁.1 < a₂.1 → (idx a₁).1 < (idx a₂).1 := fun h =>
      emb.strictMono (by exact h)
    have hidx_good : ∀ a : Fin p, Function.Surjective (evalT Tvec (idx a)) := fun a =>
      (Finset.mem_filter.mp ((goodSet Tvec).orderEmbOfFin_mem rfl ⟨a.1, lt_of_lt_of_le a.isLt hTvec⟩)).2
    let Tmat : Matrix (Fin n) (Fin k) (ZMod 2) := Matrix.of fun j r => (Tvec r).1 j
    let Pmat : Matrix (Fin p) (Fin n) (ZMod 2) := Matrix.of fun a j => if j = idx a then 1 else 0
    -- For each `a : Fin p`, `ψ a : F (idx a).1 →ₗ (Fin k → 𝔽₂)` (`A ↦ row (idx a) of A * Tmat`) is surjective!
    let ψ : ∀ a : Fin p, F (idx a).1 →ₗ[ZMod 2] (Fin k → ZMod 2) := fun a =>
      { toFun := fun A r => dotProduct (A.1 (idx a)) (Tvec r).1
        map_add' := fun _ _ => by funext r; exact add_dotProduct _ _ _
        map_smul' := fun c A => by
          funext r; change dotProduct (c • A.1 (idx a)) (Tvec r).1 = c * dotProduct (A.1 (idx a)) (Tvec r).1
          rw [smul_dotProduct, smul_eq_mul] }
    have hψ_surj : ∀ a : Fin p, Function.Surjective (ψ a) := by
      intro a y
      obtain ⟨⟨v, hv⟩, hvy⟩ := hidx_good a y
      rcases hv with ⟨A, rfl⟩
      exact ⟨A, hvy⟩
    have hex_sec : ∀ a : Fin p, ∃ sec : (Fin k → ZMod 2) →ₗ[ZMod 2] F (idx a).1,
        ∀ y, ψ a (sec y) = y := fun a => by
      obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective (ψ a)
        (LinearMap.range_eq_top.mpr (hψ_surj a))
      exact ⟨sec, fun y => LinearMap.congr_fun hsec y⟩
    choose sec hsec using hex_sec
    -- Inductive linear back-substitution constructing `ΦA_sub : Mat_{p×k} →ₗ VA'`!
    have hex_build : ∀ (r : ℕ), r ≤ p →
        ∃ build : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] VA',
          ∀ (X : Matrix (Fin p) (Fin k) (ZMod 2)) (a : Fin p), a.1 < r → ∀ j : Fin k,
            dotProduct ((build X).1 (idx a)) (Tvec j).1 = X a j := by
      intro r
      induction r with
      | zero => exact fun _ => ⟨0, fun _ _ ha => by omega⟩
      | succ r ih =>
          intro hr
          obtain ⟨prev, hprev⟩ := ih (by omega)
          let a_cur : Fin p := ⟨r, by omega⟩
          let resid : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
            { toFun := fun X j => X a_cur j + dotProduct ((prev X).1 (idx a_cur)) (Tvec j).1
              map_add' := fun X₁ X₂ => by
                funext j
                have hrow : ((prev (X₁ + X₂)).1 (idx a_cur)) = (prev X₁).1 (idx a_cur) + (prev X₂).1 (idx a_cur) := by
                  rw [map_add]; rfl
                change (X₁ a_cur j + X₂ a_cur j) + dotProduct ((prev (X₁ + X₂)).1 (idx a_cur)) (Tvec j).1 =
                  (X₁ a_cur j + dotProduct ((prev X₁).1 (idx a_cur)) (Tvec j).1) +
                  (X₂ a_cur j + dotProduct ((prev X₂).1 (idx a_cur)) (Tvec j).1)
                rw [hrow, add_dotProduct]; ring
              map_smul' := fun c X => by
                funext j
                have hrow : ((prev (c • X)).1 (idx a_cur)) = c • ((prev X).1 (idx a_cur)) := by
                  rw [map_smul]; rfl
                change c * X a_cur j + dotProduct ((prev (c • X)).1 (idx a_cur)) (Tvec j).1 =
                  c * (X a_cur j + dotProduct ((prev X).1 (idx a_cur)) (Tvec j).1)
                rw [hrow, smul_dotProduct, smul_eq_mul]; ring }
          let liftF : F (idx a_cur).1 →ₗ[ZMod 2] VA' :=
            { toFun := fun A => ⟨A.1, A.2.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          refine ⟨prev + liftF.comp ((sec a_cur).comp resid), fun X a ha j => ?_⟩
          set stepA : F (idx a_cur).1 := sec a_cur (resid X)
          have hrow_add : ((prev + liftF.comp ((sec a_cur).comp resid)) X).1 (idx a) =
              (prev X).1 (idx a) + stepA.1 (idx a) := rfl
          rw [hrow_add, add_dotProduct]
          by_cases hlt : a.1 < r
          · have hzero : stepA.1 (idx a) = 0 := stepA.2.2 (idx a) (hidx_mono hlt)
            rw [hzero, zero_dotProduct, add_zero]
            exact hprev X a hlt j
          · have ha_eq : a = a_cur := Fin.ext (by change a.1 = r; omega)
            subst ha_eq
            have hhit : dotProduct (stepA.1 (idx a_cur)) (Tvec j).1 = resid X j :=
              congrFun (hsec a_cur (resid X)) j
            rw [hhit]
            change dotProduct ((prev X).1 (idx a_cur)) (Tvec j).1 +
              (X a_cur j + dotProduct ((prev X).1 (idx a_cur)) (Tvec j).1) = X a_cur j
            calc dotProduct ((prev X).1 (idx a_cur)) (Tvec j).1 +
                  (X a_cur j + dotProduct ((prev X).1 (idx a_cur)) (Tvec j).1)
                = X a_cur j + (dotProduct ((prev X).1 (idx a_cur)) (Tvec j).1 +
                  dotProduct ((prev X).1 (idx a_cur)) (Tvec j).1) := by ring
              _ = X a_cur j := by rw [zmod2_add_self, add_zero]
    obtain ⟨buildP, hbuildP⟩ := hex_build p (le_refl p)
    let ΦA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
      VA'.subtype.comp buildP
    refine ⟨Pmat, Tmat, ΦA, fun r => (Tvec r).2, fun X => (buildP X).2.1,
      fun X i => (buildP X).2.2 i, fun X => ?_⟩
    ext a j
    rw [Matrix.mul_apply]
    have hPA : ∀ c : Fin n, (Pmat * ΦA X) a c = (ΦA X) (idx a) c := fun c => by
      rw [Matrix.mul_apply, Finset.sum_eq_single (idx a)]
      · simp [Pmat]
      · intro r _ hne; simp [Pmat, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hPA]
    have hdot : ∑ c : Fin n, (ΦA X) (idx a) c * Tmat c j =
        dotProduct ((buildP X).1 (idx a)) (Tvec j).1 := rfl
    rw [hdot]
    exact hbuildP X a a.isLt j

/-! ### 1.5 `[HEADLINE A]` Hybrid Polarized Rectangular Extraction & Breaking `h = n²/2` Up to `(12 - 8√2) n²` -/

/-- **Hybrid Polarized Extraction (Left Branch — Two-Sided Correction on `H_Bᵀ`, Row-Filtration Back-Substitution on `V_A`):**
Given `V ≤ Mat_n × Mat_n` split into `(HA, HBT, Λ)`, applies `stepB_single_side_rank_drop` +
`stepB_two_sided_correction` ONLY to `HBT` (no orthogonality constraint!) and
`row_filtration_backsub_proj` to `matPerp HA` — extracting exact polarized rectangular `MM_{p, k, q}`! -/
theorem polarized_hybrid_rect_extraction_left {n a₁B a₂B bB m p k q : ℕ}
    (hn_pos : 0 < n)
    (V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)))
    (HA HBT : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hVA : ∀ A ∈ matPerp HA, (A, (0 : Matrix (Fin n) (Fin n) (ZMod 2))) ∈ V)
    (hVB : ∀ B : Matrix (Fin n) (Fin n) (ZMod 2), Bᵀ ∈ matPerp HBT → (Λ B, B) ∈ V)
    (hB_cond : finrank (ZMod 2) HBT = 0 ∨ finrank (ZMod 2) HBT ≤ (a₁B + a₂B) * (bB + 1))
    (hq_bound : q + (a₁B + bB) ≤ n)
    (hm : 1 ≤ m) (hkm : k + 1 ≤ m)
    (hp_bound : finrank (ZMod 2) HA + n * (a₂B + bB) + n * (m - 1) + 2 * p * n ≤ n * n) :
    ∃ (ΦA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (ΦB : Matrix (Fin k) (Fin q) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (P : Matrix (Fin p) (Fin n) (ZMod 2))
      (Q : Matrix (Fin n) (Fin q) (ZMod 2)),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  classical
  -- Step 1: Single-side rank drop + two-sided correction on `HBT`.
  obtain ⟨U₁B, V₁B, hU₁B, hV₁B, hrkB⟩ := stepB_single_side_rank_drop HBT hB_cond
  obtain ⟨UB, WB, hUB, hWB, ΓB1, ΓB2, hΓB⟩ := stepB_two_sided_correction HBT U₁B V₁B hrkB
  -- Step 2: Outer projection `QT ∈ Mat_{q×n}` (rows in `vecPerp UB`) and `RT ∈ Mat_{n×q}` with `QT * RT = 1`.
  obtain ⟨QT, RT, hQT_rows, hQTRT⟩ := exists_outer_proj_right_inv (k := q) UB (by omega)
  let Q : Matrix (Fin n) (Fin q) (ZMod 2) := QTᵀ
  let R : Matrix (Fin q) (Fin n) (ZMod 2) := RTᵀ
  have hRQ : R * Q = 1 := by
    calc R * Q = RTᵀ * QTᵀ := rfl
      _ = (QT * RT)ᵀ := (Matrix.transpose_mul QT RT).symm
      _ = (1 : Matrix (Fin q) (Fin q) (ZMod 2))ᵀ := by rw [hQTRT]
      _ = 1 := Matrix.transpose_one
  -- Step 3: Row-filtration projection back-substitution on `matPerp HA`!
  have hVA_codim : n * n - finrank (ZMod 2) (matPerp HA) ≤ finrank (ZMod 2) HA := by
    have := finrank_matPerp_add HA; omega
  obtain ⟨P, T, ΦA, hT_cols, hΦA_mem, hΦA_rows, hPAT⟩ :=
    row_filtration_backsub_proj hn_pos (matPerp HA) V₁B WB hVA_codim hV₁B hWB hm hkm hp_bound
  -- Step 4: Construct `ΦB(Y) = T * Y * R + D₁(Y) + D₂(Y)` with `(ΦB Y)ᵀ ∈ matPerp HBT`!
  let dataBT : Matrix (Fin k) (Fin q) (ZMod 2) →ₗ[ZMod 2] dataSubspace (vecPerp WB) :=
    { toFun := fun Y => ⟨(T * Y * R)ᵀ, fun i => by
        have hrow : (T * Y * R)ᵀ i = ∑ a : Fin k, (Y * R) a i • (fun r => T r a) := by
          funext r
          simp only [Matrix.transpose_apply, Matrix.mul_assoc, Matrix.mul_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [hrow]
        exact Submodule.sum_mem _ fun a _ => (vecPerp WB).smul_mem _ (hT_cols a)⟩
      map_add' := fun _ _ => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add])
      map_smul' := fun _ _ => Subtype.ext (by simp [Matrix.transpose_smul]) }
  let ΦB : Matrix (Fin k) (Fin q) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
    { toFun := fun Y => T * Y * R + ((ΓB1 (dataBT Y)).1)ᵀ + ((ΓB2 (dataBT Y)).1)ᵀ
      map_add' := fun _ _ => by
        simp only [Matrix.mul_add, Matrix.add_mul, map_add, Submodule.coe_add, Matrix.transpose_add]; abel
      map_smul' := fun _ _ => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, Submodule.coe_smul,
          Matrix.transpose_smul, smul_add, RingHom.id_apply] }
  refine ⟨ΦA, ΦB, P, Q, ?_, ?_⟩
  · intro X Y
    have hA_mem : (ΦA X, (0 : Matrix (Fin n) (Fin n) (ZMod 2))) ∈ V := hVA (ΦA X) (hΦA_mem X)
    have hBT_mem : (ΦB Y)ᵀ ∈ matPerp HBT := by
      have htr : (ΦB Y)ᵀ = (dataBT Y).1 + (ΓB1 (dataBT Y)).1 + (ΓB2 (dataBT Y)).1 := by
        simp [ΦB, dataBT, Matrix.transpose_add]
      rw [htr]; exact hΓB (dataBT Y)
    have hB_mem : (Λ (ΦB Y), ΦB Y) ∈ V := hVB (ΦB Y) hBT_mem
    simpa using V.add_mem hA_mem hB_mem
  · intro X Y
    let D₂ : Matrix (Fin n) (Fin n) (ZMod 2) := ((ΓB2 (dataBT Y)).1)ᵀ
    have hBQ : ΦB Y * Q = T * Y + D₂ * Q := by
      have hD1Q : ((ΓB1 (dataBT Y)).1)ᵀ * Q = 0 := by
        have h1 : QT * (ΓB1 (dataBT Y)).1 = 0 := mul_corrSubspace_eq_zero hQT_rows (ΓB1 (dataBT Y)).2
        calc ((ΓB1 (dataBT Y)).1)ᵀ * Q = (QT * (ΓB1 (dataBT Y)).1)ᵀ := (Matrix.transpose_mul _ _).symm
          _ = 0 := by rw [h1, Matrix.transpose_zero]
      calc ΦB Y * Q = (T * Y * R + ((ΓB1 (dataBT Y)).1)ᵀ + D₂) * Q := rfl
        _ = (T * Y * R) * Q + ((ΓB1 (dataBT Y)).1)ᵀ * Q + D₂ * Q := by simp [Matrix.add_mul]
        _ = (T * Y) * (R * Q) + D₂ * Q := by rw [hD1Q, add_zero]; simp [Matrix.mul_assoc]
        _ = T * Y + D₂ * Q := by rw [hRQ, Matrix.mul_one]
    have hAD2 : ΦA X * D₂ = 0 := by
      ext i j
      have hcol : (fun r => D₂ r j) ∈ V₁B := (ΓB2 (dataBT Y)).2 j
      exact hΦA_rows X i (fun r => D₂ r j) hcol
    calc P * (ΦA X * ΦB Y) * Q = P * (ΦA X * (ΦB Y * Q)) := by simp [Matrix.mul_assoc]
      _ = P * (ΦA X * (T * Y + D₂ * Q)) := by rw [hBQ]
      _ = (P * ΦA X * T) * Y + P * ((ΦA X * D₂) * Q) := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = X * Y := by rw [hPAT X, hAD2, Matrix.zero_mul, Matrix.mul_zero, add_zero]

/-- **Hybrid Polarized Extraction (Right Branch — Symmetric Mirror when `h_A < h_B`):**
Applies two-sided correction ONLY to `HA` and row-filtration back-substitution to `matPerp HBT`,
transposing cleanly to extract exact polarized `MM_{p, k, q}` inside `V`! -/
theorem polarized_hybrid_rect_extraction_right {n a₁A a₂A bA m p k q : ℕ}
    (hn_pos : 0 < n)
    (V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)))
    (HA HBT : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hVA : ∀ A ∈ matPerp HA, (A, (0 : Matrix (Fin n) (Fin n) (ZMod 2))) ∈ V)
    (hVB : ∀ B : Matrix (Fin n) (Fin n) (ZMod 2), Bᵀ ∈ matPerp HBT → (Λ B, B) ∈ V)
    (hA_cond : finrank (ZMod 2) HA = 0 ∨ finrank (ZMod 2) HA ≤ (a₁A + a₂A) * (bA + 1))
    (hp_bound : p + (a₁A + bA) ≤ n)
    (hm : 1 ≤ m) (hkm : k + 1 ≤ m)
    (hq_bound : finrank (ZMod 2) HBT + n * (a₂A + bA) + n * (m - 1) + 2 * q * n ≤ n * n) :
    ∃ (ΦA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (ΦB : Matrix (Fin k) (Fin q) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (P : Matrix (Fin p) (Fin n) (ZMod 2))
      (Q : Matrix (Fin n) (Fin q) (ZMod 2)),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  classical
  -- Step 1: Single-side rank drop + two-sided correction on `HA`.
  obtain ⟨U₁A, V₁A, hU₁A, hV₁A, hrkA⟩ := stepB_single_side_rank_drop HA hA_cond
  obtain ⟨UA, WA, hUA, hWA, ΓA1, ΓA2, hΓA⟩ := stepB_two_sided_correction HA U₁A V₁A hrkA
  -- Step 2: Outer projection `P ∈ Mat_{p×n}` (rows in `vecPerp UA`) and `L ∈ Mat_{n×p}` with `P * L = 1`.
  obtain ⟨P, L, hP_rows, hPL⟩ := exists_outer_proj_right_inv (k := p) UA (by omega)
  -- Step 3: Row-filtration projection back-substitution on `matPerp HBT`!
  have hVBT_codim : n * n - finrank (ZMod 2) (matPerp HBT) ≤ finrank (ZMod 2) HBT := by
    have := finrank_matPerp_add HBT; omega
  obtain ⟨QT, ST, ΦBT, hST_cols, hΦBT_mem, hΦBT_rows, hQΦBTST⟩ :=
    row_filtration_backsub_proj hn_pos (matPerp HBT) V₁A WA hVBT_codim hV₁A hWA hm hkm hq_bound
  let S : Matrix (Fin k) (Fin n) (ZMod 2) := STᵀ
  let Q : Matrix (Fin n) (Fin q) (ZMod 2) := QTᵀ
  -- Step 4: Construct `ΦA(X) = L * X * S + C₁(X) + C₂(X) ∈ matPerp HA` and `ΦB(Y) = (ΦBT Yᵀ)ᵀ`!
  let dataA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] dataSubspace (vecPerp WA) :=
    { toFun := fun X => ⟨L * X * S, fun i => by
        have hrow : (L * X * S) i = ∑ a : Fin k, (L * X) i a • S a := by
          funext j; simp [Matrix.mul_apply, Finset.sum_apply]
        rw [hrow]
        exact Submodule.sum_mem _ fun a _ => (vecPerp WA).smul_mem _ (hST_cols a)⟩
      map_add' := fun _ _ => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun _ _ => Subtype.ext (by simp) }
  let ΦA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
    { toFun := fun X => (dataA X).1 + (ΓA1 (dataA X)).1 + (ΓA2 (dataA X)).1
      map_add' := fun _ _ => by simp [map_add]; abel
      map_smul' := fun _ _ => by simp [map_smul, smul_add] }
  let ΦB : Matrix (Fin k) (Fin q) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
    { toFun := fun Y => (ΦBT Yᵀ)ᵀ
      map_add' := fun _ _ => by simp [Matrix.transpose_add, map_add]
      map_smul' := fun _ _ => by simp [Matrix.transpose_smul, map_smul] }
  refine ⟨ΦA, ΦB, P, Q, ?_, ?_⟩
  · intro X Y
    have hA_mem : (ΦA X, (0 : Matrix (Fin n) (Fin n) (ZMod 2))) ∈ V := hVA (ΦA X) (hΓA (dataA X))
    have hBT_mem : (ΦB Y)ᵀ ∈ matPerp HBT := by
      change ((ΦBT Yᵀ)ᵀ)ᵀ ∈ matPerp HBT
      rw [Matrix.transpose_transpose]; exact hΦBT_mem Yᵀ
    have hB_mem : (Λ (ΦB Y), ΦB Y) ∈ V := hVB (ΦB Y) hBT_mem
    simpa using V.add_mem hA_mem hB_mem
  · intro X Y
    let C₂ : Matrix (Fin n) (Fin n) (ZMod 2) := (ΓA2 (dataA X)).1
    have hPA : P * ΦA X = X * S + P * C₂ := by
      have hPC1 : P * (ΓA1 (dataA X)).1 = 0 := mul_corrSubspace_eq_zero hP_rows (ΓA1 (dataA X)).2
      calc P * ΦA X = P * ((L * X * S + (ΓA1 (dataA X)).1) + C₂) := rfl
        _ = P * (L * X * S) + P * (ΓA1 (dataA X)).1 + P * C₂ := by simp [Matrix.mul_add]
        _ = (P * L) * (X * S) + P * C₂ := by rw [hPC1, add_zero]; simp [Matrix.mul_assoc]
        _ = X * S + P * C₂ := by rw [hPL, Matrix.one_mul]
    have hC2B : C₂ * ΦB Y = 0 := by
      ext i j
      have hrow : C₂ i ∈ V₁A := (ΓA2 (dataA X)).2 i
      have hdot := hΦBT_rows Yᵀ j (C₂ i) hrow
      simpa [Matrix.mul_apply, dotProduct, mul_comm, ΦB] using hdot
    have hSBQ : S * ΦB Y * Q = Y := by
      have htr : (QT * ΦBT Yᵀ * ST)ᵀ = Y := by rw [hQΦBTST Yᵀ, Matrix.transpose_transpose]
      conv_rhs => rw [← htr]
      calc S * ΦB Y * Q = STᵀ * (ΦBT Yᵀ)ᵀ * QTᵀ := rfl
        _ = (ΦBT Yᵀ * ST)ᵀ * QTᵀ := by rw [Matrix.transpose_mul]
        _ = (QT * (ΦBT Yᵀ * ST))ᵀ := (Matrix.transpose_mul _ _).symm
        _ = (QT * ΦBT Yᵀ * ST)ᵀ := by rw [Matrix.mul_assoc]
    calc P * (ΦA X * ΦB Y) * Q = (P * ΦA X) * (ΦB Y * Q) := by simp [Matrix.mul_assoc]
      _ = (X * S + P * C₂) * (ΦB Y * Q) := by rw [hPA]
      _ = X * (S * ΦB Y * Q) + P * (C₂ * ΦB Y) * Q := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = X * Y := by rw [hSBQ, hC2B, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- Helper (Pure-`ℤ` quadratic bound for Case A of the Hybrid parameter solver):
isolated from `let`-bindings so `nlinarith` runs instantaneously. -/
private lemma hybrid_caseA_quad_bound {num den n hA hB g_num gamma_n X_n hA_ceil : ℕ}
    (hden : 0 < den) (hnd : num < den)
    (hgap : 24 * num * den < num * num + 16 * den * den)
    (hn_pos : 0 < n)
    (hBA : hB ≤ hA)
    (hsum : den * (hA + hB) ≤ num * (n * n))
    (hhA_le_70 : 10 * hA ≤ 7 * (n * n))
    (hgamma_le_n20 : 20 * gamma_n ≤ n)
    (hgamma_ub : gamma_n * (64 * den * den) ≤ g_num * n + 64 * den * den)
    (hn_large : 64 * (64 * den * den) ≤ g_num * n)
    (hg_le_gap : g_num ≤ num * num + 16 * den * den - 24 * num * den)
    (hhA_ceil_ub : hA_ceil * n ≤ hA + n)
    (hX_eq : X_n + hA_ceil + gamma_n = n) :
    8 * hB ≤ (n + X_n - 2 * gamma_n) * (n + X_n) := by
  suffices hZ : ((8 * hB * (n * n) : ℕ) : ℤ) ≤
      (((n + X_n - 2 * gamma_n) * (n + X_n) * (n * n) : ℕ) : ℤ) by
    have hnat : 8 * hB * (n * n) ≤ (n + X_n - 2 * gamma_n) * (n + X_n) * (n * n) := by
      exact_mod_cast hZ
    exact Nat.le_of_mul_le_mul_right hnat (Nat.mul_pos hn_pos hn_pos)
  have hnX_lb : (2 * n * n - hA - n - n * gamma_n : ℤ) ≤ ((n + X_n : ℕ) : ℤ) * (n : ℤ) := by
    have h1 : ((hA_ceil : ℤ) * n) ≤ (hA : ℤ) + n := by exact_mod_cast hhA_ceil_ub
    have h2 : ((X_n : ℤ) + hA_ceil + gamma_n) = n := by exact_mod_cast hX_eq
    have h3 : ((X_n : ℤ) + hA_ceil + gamma_n) * n = (n : ℤ) * n := congrArg (· * (n : ℤ)) h2
    push_cast; linarith
  have h2g_le : 2 * gamma_n ≤ n + X_n := by omega
  have hfac1 : (2 * n * n - hA - n - 3 * n * gamma_n : ℤ) ≤
      ((n + X_n - 2 * gamma_n : ℕ) : ℤ) * (n : ℤ) := by
    have hsub : ((n + X_n - 2 * gamma_n : ℕ) : ℤ) = (n : ℤ) + X_n - 2 * gamma_n := by omega
    rw [hsub]; push_cast at hnX_lb; linarith
  have hfac1_nn : (0 : ℤ) ≤ (2 * n * n - hA - n - 3 * n * gamma_n : ℤ) := by
    have h1 : (10 * hA : ℤ) ≤ 7 * ((n : ℤ) * n) := by exact_mod_cast hhA_le_70
    have h2 : (20 * gamma_n : ℤ) * n ≤ (n : ℤ) * n := by
      have : 20 * gamma_n * n ≤ n * n := Nat.mul_le_mul_right n hgamma_le_n20
      exact_mod_cast this
    have h3 : (n : ℤ) ≤ (n : ℤ) * n := by
      have : n ≤ n * n := Nat.le_mul_of_pos_right n hn_pos
      exact_mod_cast this
    linarith
  have hfac2_nn : (0 : ℤ) ≤ (2 * n * n - hA - n - n * gamma_n : ℤ) := by
    have h1 : (0 : ℤ) ≤ (n * gamma_n : ℤ) := by positivity
    linarith
  have hprod_Z :
      (2 * n * n - hA - n - 3 * n * gamma_n : ℤ) * (2 * n * n - hA - n - n * gamma_n : ℤ) ≤
      (((n + X_n - 2 * gamma_n) * (n + X_n) * (n * n) : ℕ) : ℤ) := by
    have hmul := mul_le_mul hfac1 hnX_lb hfac2_nn (by positivity)
    push_cast at hmul ⊢
    linarith
  let h : ℕ := hA + hB
  have hquad :
      ((num * num + 16 * den * den - 24 * num * den : ℕ) : ℤ) * (n : ℤ) ^ 4 ≤
      (4 * den * den : ℤ) * ((2 * n * n - hA : ℤ) ^ 2 - 8 * hB * n * n) := by
    have h1 : (h : ℤ) ≤ (2 * hA : ℤ) := by dsimp only [h]; omega
    have h2 : (den : ℤ) * h ≤ (num : ℤ) * (n * n) := by exact_mod_cast hsum
    have h3 : (h : ℤ) ^ 2 + 16 * (n : ℤ) ^ 4 - 24 * h * (n : ℤ) ^ 2 ≤
        4 * ((2 * n * n - hA : ℤ) ^ 2 - 8 * hB * n * n) := by
      have hAB : (hA + hB : ℤ) = h := by dsimp only [h]; omega
      have hdiff : 4 * ((2 * n * n - hA : ℤ) ^ 2 - 8 * hB * n * n) -
          ((h : ℤ) ^ 2 + 16 * (n : ℤ) ^ 4 - 24 * h * (n : ℤ) ^ 2) =
          (2 * hA - h : ℤ) * (2 * hA + h + 8 * n * n : ℤ) := by
        rw [← hAB]; ring
      have hnn := mul_nonneg (show (0 : ℤ) ≤ 2 * hA - h by linarith)
        (show (0 : ℤ) ≤ 2 * hA + h + 8 * n * n by positivity)
      linarith
    have h4 : ((num * num + 16 * den * den - 24 * num * den : ℕ) : ℤ) * (n : ℤ) ^ 4 ≤
        (den * den : ℤ) * ((h : ℤ) ^ 2 + 16 * (n : ℤ) ^ 4 - 24 * h * (n : ℤ) ^ 2) := by
      have hgapZ : ((num * num + 16 * den * den - 24 * num * den : ℕ) : ℤ) =
          (num : ℤ) * num + 16 * den * den - 24 * num * den := by
        rw [Nat.cast_sub (le_of_lt hgap)]; push_cast; ring
      rw [hgapZ]
      have hfac : (den * den : ℤ) * ((h : ℤ) ^ 2 + 16 * (n : ℤ) ^ 4 - 24 * h * (n : ℤ) ^ 2) -
          ((num : ℤ) * num + 16 * den * den - 24 * num * den) * (n : ℤ) ^ 4 =
          ((num : ℤ) * (n * n) - den * h) * (24 * den * (n * n) - num * (n * n) - den * h) := by
        ring
      have hd1 : (0 : ℤ) ≤ (num : ℤ) * (n * n) - den * h := by linarith
      have hd2 : (0 : ℤ) ≤ 24 * (den : ℤ) * (n * n) - num * (n * n) - den * h := by
        have hlt : (num : ℤ) * (n * n) ≤ (den : ℤ) * (n * n) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hnd) (by positivity)
        have hnn_d : (0 : ℤ) ≤ (den : ℤ) * (n * n) := by positivity
        have hrew : 24 * (den : ℤ) * (n * n) = 24 * ((den : ℤ) * (n * n)) := by ring
        linarith
      have hnn := mul_nonneg hd1 hd2
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℤ) ≤ (den * den : ℤ) by positivity)
    linarith
  have herr : (2 * n * n - hA : ℤ) ^ 2 -
      (2 * n * n - hA - n - 3 * n * gamma_n : ℤ) * (2 * n * n - hA - n - n * gamma_n : ℤ) ≤
      8 * (n : ℤ) ^ 3 * gamma_n + 4 * (n : ℤ) ^ 3 := by
    have hrem : (8 * (n : ℤ) ^ 3 * gamma_n + 4 * (n : ℤ) ^ 3) -
        ((2 * n * n - hA : ℤ) ^ 2 -
          (2 * n * n - hA - n - 3 * n * gamma_n : ℤ) * (2 * n * n - hA - n - n * gamma_n : ℤ)) =
        (4 * gamma_n + 2 : ℤ) * (n : ℤ) * hA +
        (n : ℤ) ^ 2 * (3 * gamma_n ^ 2 + 4 * gamma_n + 1) := by ring
    have hnn : (0 : ℤ) ≤ (4 * gamma_n + 2 : ℤ) * (n : ℤ) * hA +
        (n : ℤ) ^ 2 * (3 * gamma_n ^ 2 + 4 * gamma_n + 1) := by positivity
    linarith
  have herr_le : (4 * den * den : ℤ) * (8 * (n : ℤ) ^ 3 * gamma_n + 4 * (n : ℤ) ^ 3) ≤
      ((num * num + 16 * den * den - 24 * num * den : ℕ) : ℤ) * (n : ℤ) ^ 4 := by
    have hgn_ub : (gamma_n : ℤ) * (64 * den * den) ≤ (g_num : ℤ) * n + 64 * den * den := by
      exact_mod_cast hgamma_ub
    have hn_big : (64 * (64 * den * den) : ℤ) ≤ (g_num : ℤ) * n := by exact_mod_cast hn_large
    have hg_gap : (g_num : ℤ) ≤ ((num * num + 16 * den * den - 24 * num * den : ℕ) : ℤ) := by
      exact_mod_cast hg_le_gap
    have hlin : (32 * den * den : ℤ) * gamma_n + 16 * den * den ≤ (g_num : ℤ) * n := by
      have hhalf : (32 * den * den : ℤ) * gamma_n * 2 = (gamma_n : ℤ) * (64 * den * den) := by ring
      have hfour : (64 * den * den : ℤ) = 4 * (16 * den * den) := by ring
      have hnn : (0 : ℤ) ≤ (16 * den * den : ℤ) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlin (show (0 : ℤ) ≤ (n : ℤ) ^ 3 by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hg_gap (show (0 : ℤ) ≤ (n : ℤ) ^ 4 by positivity)
    have hrew1 : (n : ℤ) ^ 3 * ((32 * den * den : ℤ) * gamma_n + 16 * den * den) =
        (4 * den * den : ℤ) * (8 * (n : ℤ) ^ 3 * gamma_n + 4 * (n : ℤ) ^ 3) := by ring
    have hrew2 : (n : ℤ) ^ 3 * ((g_num : ℤ) * n) = (g_num : ℤ) * (n : ℤ) ^ 4 := by ring
    linarith
  have hden2_pos : (0 : ℤ) < (4 * den * den : ℤ) := by positivity
  have hdiff_nn : (8 * hB * n * n : ℤ) ≤ (2 * n * n - hA - n - 3 * n * gamma_n : ℤ) *
      (2 * n * n - hA - n - n * gamma_n : ℤ) := by
    have hmul_le : (4 * den * den : ℤ) * (8 * hB * n * n) ≤
        (4 * den * den : ℤ) * ((2 * n * n - hA - n - 3 * n * gamma_n : ℤ) *
          (2 * n * n - hA - n - n * gamma_n : ℤ)) := by
      have herr_mul := mul_le_mul_of_nonneg_left herr (le_of_lt hden2_pos)
      linarith
    exact le_of_mul_le_mul_left hmul_le hden2_pos
  have hlhs : ((8 * hB * (n * n) : ℕ) : ℤ) = (8 * hB * n * n : ℤ) := by push_cast; ring
  linarith

/-- **Helper (Pure-`ℕ` Parameter Solver up to `h < (12 - 8√2) n²`):**
For ANY `num, den` with `0 < den`, `num < den`, and `24 * num * den < num² + 16 * den²`,
setting `g_num := min (num² + 16 * den² - 24 * num * den) (2 * den²)` and `g_den := 64 * den²`,
for EVERY `n` with `64 * g_den ≤ g_num * n` and EVERY `hA, hB` with `hB ≤ hA` and
`den * (hA + hB) ≤ num * (n * n)`, produces explicit `(a₁, a₂, b, m, p, k, q)` with
`p, k, q ≥ (g_num * n) / (8 * g_den)` satisfying ALL obligations of `polarized_hybrid_rect_extraction_left`! -/
lemma hybrid_param_solver_beyond_half_nsq {num den n hA hB : ℕ}
    (hden : 0 < den) (hnd : num < den)
    (hgap : 24 * num * den < num * num + 16 * den * den)
    (hn_large : 64 * (64 * den * den) ≤
      min (num * num + 16 * den * den - 24 * num * den) (2 * den * den) * n)
    (hBA : hB ≤ hA)
    (hsum : den * (hA + hB) ≤ num * (n * n)) :
    let g_num := min (num * num + 16 * den * den - 24 * num * den) (2 * den * den)
    let g_den := 64 * den * den
    let c := (g_num * n) / (8 * g_den)
    ∃ a₁ a₂ b m p k q : ℕ,
      c ≤ p ∧ c ≤ k ∧ c ≤ q ∧
      (hB = 0 ∨ hB ≤ (a₁ + a₂) * (b + 1)) ∧
      q + (a₁ + b) ≤ n ∧
      1 ≤ m ∧ k + 1 ≤ m ∧
      hA + n * (a₂ + b) + n * (m - 1) + 2 * p * n ≤ n * n := by
  intro g_num g_den c
  have hgap_pos : 0 < num * num + 16 * den * den - 24 * num * den := by omega
  have hg_num_pos : 0 < g_num := by
    change 0 < min _ _; exact lt_min hgap_pos (by nlinarith)
  have hg_den_pos : 0 < g_den := by change 0 < 64 * den * den; nlinarith
  have hg_le_gap : g_num ≤ num * num + 16 * den * den - 24 * num * den := Nat.min_le_left _ _
  have hg_le_2d : g_num ≤ 2 * den * den := Nat.min_le_right _ _
  have h32g : 32 * g_num ≤ g_den := by
    change 32 * g_num ≤ 64 * den * den
    linarith [hg_le_2d]
  have h70 : 10 * num < 7 * den := by
    by_contra hge; push Not at hge
    have hZ : (24 * num * den : ℤ) < (num * num + 16 * den * den : ℤ) := by exact_mod_cast hgap
    have h1 : (7 * den : ℤ) ≤ (10 * num : ℤ) := by exact_mod_cast hge
    have h2 : (num : ℤ) < (den : ℤ) := by exact_mod_cast hnd
    nlinarith
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    rw [hn0, mul_zero] at hn_large; omega
  have h64_div : 64 ≤ (g_num * n) / g_den := by
    rw [Nat.le_div_iff_mul_le hg_den_pos]; exact hn_large
  let gamma_n : ℕ := (g_num * n) / g_den + 1
  have hgamma_ub : gamma_n * g_den ≤ g_num * n + g_den := by
    have h1 := Nat.mul_div_le (g_num * n) g_den
    rw [mul_comm] at h1
    dsimp only [gamma_n]; rw [add_mul, one_mul]; omega
  have hgamma_le_n20 : 20 * gamma_n ≤ n := by
    have h1 : 64 * (gamma_n * g_den) ≤ 65 * (g_num * n) := by
      have : 64 * g_den ≤ g_num * n := hn_large
      linarith
    have h2 : 65 * (g_num * n) ≤ 3 * (n * g_den) := by
      have h3 : 65 * g_num ≤ 3 * g_den := by omega
      have h4 := Nat.mul_le_mul_right n h3
      linarith
    have h3 : 20 * gamma_n * g_den ≤ n * g_den := by
      have h12 : 64 * (gamma_n * g_den) ≤ 3 * (n * g_den) := le_trans h1 h2
      have hmul : 20 * gamma_n * g_den = 20 * (gamma_n * g_den) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h3 hg_den_pos
  have hgamma_ge_65 : 65 ≤ gamma_n := by dsimp only [gamma_n]; omega
  let hA_ceil : ℕ := (hA + n - 1) / n
  have hhA_ceil_lb : hA ≤ hA_ceil * n := by
    have h1 := Nat.div_add_mod (hA + n - 1) n
    rw [mul_comm] at h1
    have h2 := Nat.mod_lt (hA + n - 1) hn_pos
    dsimp only [hA_ceil]; omega
  have hhA_ceil_ub : hA_ceil * n ≤ hA + n := by
    have h1 := Nat.mul_div_le (hA + n - 1) n
    rw [mul_comm] at h1
    dsimp only [hA_ceil]; omega
  have hhA_le_70 : 10 * hA ≤ 7 * (n * n) := by
    have h1 : den * hA ≤ num * (n * n) :=
      le_trans (Nat.mul_le_mul_left den (Nat.le_add_right hA hB)) hsum
    have h2 : den * (10 * hA) ≤ den * (7 * (n * n)) := by
      have h3 := Nat.mul_le_mul_left 10 h1
      have h4 := Nat.mul_le_mul_right (n * n) (le_of_lt h70)
      linarith
    exact Nat.le_of_mul_le_mul_left h2 hden
  have hA_ceil_ub70 : 10 * hA_ceil ≤ 7 * n + 10 := by
    have h1 : 10 * hA_ceil * n ≤ (7 * n + 10) * n := by
      have h2 : 10 * (hA_ceil * n) ≤ 10 * hA + 10 * n := by omega
      linarith
    exact Nat.le_of_mul_le_mul_right h1 hn_pos
  have hX_nonneg : hA_ceil + gamma_n + n / 5 ≤ n := by
    have hn_big : 200 ≤ n := by
      have h1 : 20 * 65 ≤ n := le_trans (Nat.mul_le_mul_left 20 hgamma_ge_65) hgamma_le_n20
      omega
    omega
  let X_n : ℕ := n - hA_ceil - gamma_n
  have hX_eq : X_n + hA_ceil + gamma_n = n := by dsimp only [X_n]; omega
  have hX_lb : n / 5 ≤ X_n := by dsimp only [X_n]; omega
  let q : ℕ := gamma_n
  let k : ℕ := gamma_n / 4
  let m : ℕ := k + 1
  let p : ℕ := gamma_n / 8
  have hc_le_p : c ≤ p := by
    dsimp only [c, p, gamma_n]
    have h1 : (g_num * n) / (8 * g_den) = ((g_num * n) / g_den) / 8 := by
      rw [mul_comm 8 g_den, Nat.div_div_eq_div_mul]
    rw [h1]
    exact Nat.div_le_div_right (Nat.le_succ _)
  have hc_le_k : c ≤ k := le_trans hc_le_p (by dsimp only [p, k]; omega)
  have hc_le_q : c ≤ q := le_trans hc_le_k (by dsimp only [k, q]; omega)
  have hp_ok : hA + n * X_n + n * (m - 1) + 2 * p * n ≤ n * n := by
    have hmk : m - 1 = k := Nat.add_sub_cancel k 1
    rw [hmk]
    have hk2p : k + 2 * p ≤ gamma_n := by dsimp only [k, p]; omega
    have heq : hA_ceil * n + n * X_n + n * gamma_n = n * n := by
      have := congrArg (· * n) hX_eq
      linarith
    have h2 : n * k + 2 * p * n ≤ n * gamma_n := by
      have hmul := Nat.mul_le_mul_left n hk2p
      linarith
    omega
  by_cases hcase : n ≤ 3 * X_n
  · -- Case A: `b = (n + X_n) / 4`, `a₂ = X_n - b`, `a₁ = n - b - gamma_n`.
    let b : ℕ := (n + X_n) / 4
    have hb_le_X : b ≤ X_n := by dsimp only [b]; omega
    have h4b_gt : n + X_n < 4 * (b + 1) := by
      have h1 := Nat.div_add_mod (n + X_n) 4
      have h2 := Nat.mod_lt (n + X_n) (by omega : 0 < 4)
      dsimp only [b]; omega
    let a₂ : ℕ := X_n - b
    let a₁ : ℕ := n - b - gamma_n
    refine ⟨a₁, a₂, b, m, p, k, q, hc_le_p, hc_le_k, hc_le_q, Or.inr ?_, ?_, ?_, ?_, ?_⟩
    · have ha12_ge : n + X_n - 2 * gamma_n ≤ 2 * (a₁ + a₂) := by
        have h1 : a₁ + a₂ + 2 * b + gamma_n = n + X_n := by dsimp only [a₁, a₂]; omega
        omega
      have hprod_lb : (n + X_n - 2 * gamma_n) * (n + X_n) ≤ 8 * ((a₁ + a₂) * (b + 1)) := by
        have h1 : (n + X_n - 2 * gamma_n) * (n + X_n) ≤ (2 * (a₁ + a₂)) * (4 * (b + 1)) :=
          Nat.mul_le_mul ha12_ge (le_of_lt h4b_gt)
        linarith
      have h8 : 8 * hB ≤ (n + X_n - 2 * gamma_n) * (n + X_n) :=
        hybrid_caseA_quad_bound hden hnd hgap hn_pos hBA hsum hhA_le_70 hgamma_le_n20
          hgamma_ub hn_large hg_le_gap hhA_ceil_ub hX_eq
      omega
    · dsimp only [a₁, q]; omega
    · exact Nat.succ_pos k
    · exact le_refl m
    · have hab : a₂ + b = X_n := by dsimp only [a₂]; omega
      rw [hab]; exact hp_ok
  · -- Case B: `3 * X_n < n`: set `a₂ = 0`, `b = X_n`, `a₁ = n - X_n - gamma_n`!
    push Not at hcase
    let a₂ : ℕ := 0
    let b : ℕ := X_n
    let a₁ : ℕ := n - X_n - gamma_n
    refine ⟨a₁, a₂, b, m, p, k, q, hc_le_p, hc_le_k, hc_le_q, Or.inr ?_, ?_, ?_, ?_, ?_⟩
    · have hn_big : 1300 ≤ n := by
        have h1 : 20 * 65 ≤ n := le_trans (Nat.mul_le_mul_left 20 hgamma_ge_65) hgamma_le_n20
        omega
      have ha1_lb : 37 * n ≤ 60 * a₁ := by
        have h1 : a₁ + X_n + gamma_n = n := by dsimp only [a₁]; omega
        omega
      have hb_lb : n ≤ 5 * (b + 1) := by dsimp only [b]; omega
      have hB_ub : 12 * hB ≤ n * n + 12 * n := by
        have h1 : 2 * n ≤ 3 * hA_ceil + 3 * gamma_n := by omega
        have h2 : 2 * (n * n) ≤ 3 * (hA_ceil * n) + 3 * (gamma_n * n) := by
          have := Nat.mul_le_mul_right n h1; linarith
        have h3 : 20 * (gamma_n * n) ≤ n * n := by
          have := Nat.mul_le_mul_right n hgamma_le_n20; linarith
        have h4 : 10 * (hA + hB) ≤ 7 * (n * n) := by
          have h4a := Nat.mul_le_mul_left 10 hsum
          have h4b := Nat.mul_le_mul_right (n * n) (le_of_lt h70)
          have h4c : den * (10 * (hA + hB)) ≤ den * (7 * (n * n)) := by linarith
          exact Nat.le_of_mul_le_mul_left h4c hden
        omega
      have hprod : 37 * (n * n) ≤ 300 * ((a₁ + a₂) * (b + 1)) := by
        have h1 : (37 * n) * n ≤ (60 * a₁) * (5 * (b + 1)) := Nat.mul_le_mul ha1_lb hb_lb
        dsimp only [a₂]; linarith
      have hn_sq : 1300 * n ≤ n * n := Nat.mul_le_mul_right n hn_big
      omega
    · dsimp only [a₁, b, q]; omega
    · exact Nat.succ_pos k
    · exact le_refl m
    · have hab : a₂ + b = X_n := by dsimp only [a₂, b]; omega
      rw [hab]; exact hp_ok

/-- **`[HEADLINE A1 — CROSSING h = n²/2 UP TO (12 - 8√2) n² ≈ 0.68629 n² PURELY OVER 𝔽₂!]`:**
For EVERY rational threshold `num / den < 12 - 8√2` (characterized in pure `ℕ` by `0 < den`,
`num < den`, and `24 * num * den < num² + 16 * den²`), setting
`g_num := min (num² + 16 * den² - 24 * num * den) (2 * den²)` and `g_den := 64 * den²`:
for EVERY `n` with `64 * g_den ≤ g_num * n` and EVERY codimension-`≤ h` subspace
`V ≤ Mat_n(𝔽₂) × Mat_n(𝔽₂)` with `den * h ≤ num * n²`, there exist `p, k, q ≥ (g_num * n) / (8 * g_den)`
(all three `= Ω(n)`!) and linear maps `(ΦA, ΦB, Λ, P, Q)` extracting exact polarized **`MM_{p, k, q}`** inside `V`! -/
theorem polarized_hybrid_beyond_half_nsq {num den n h : ℕ}
    (hden : 0 < den) (hnd : num < den)
    (hgap : 24 * num * den < num * num + 16 * den * den)
    (hn_large : 64 * (64 * den * den) ≤
      min (num * num + 16 * den * den - 24 * num * den) (2 * den * den) * n)
    (V : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)))
    (hcodim : (n * n + n * n) - finrank (ZMod 2) V ≤ h)
    (hfrac : den * h ≤ num * (n * n)) :
    let g_num := min (num * num + 16 * den * den - 24 * num * den) (2 * den * den)
    let g_den := 64 * den * den
    let c := (g_num * n) / (8 * g_den)
    ∃ (p k q : ℕ)
      (ΦA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (ΦB : Matrix (Fin k) (Fin q) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (P : Matrix (Fin p) (Fin n) (ZMod 2))
      (Q : Matrix (Fin n) (Fin q) (ZMod 2)),
      c ≤ p ∧ c ≤ k ∧ c ≤ q ∧
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  intro g_num g_den c
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    rw [hn0, mul_zero] at hn_large
    have : 0 < 64 * (64 * den * den) := by nlinarith
    omega
  obtain ⟨HA, HBT, Λ, hsum_dim, hVA, hVB⟩ := polarized_constraint_split V
  have hsum_le : den * (finrank (ZMod 2) HA + finrank (ZMod 2) HBT) ≤ num * (n * n) :=
    le_trans (Nat.mul_le_mul_left den (by omega)) hfrac
  by_cases hcmp : finrank (ZMod 2) HBT ≤ finrank (ZMod 2) HA
  · obtain ⟨a₁, a₂, b, m, p, k, q, hp, hk, hq, hB_c, hqb, hm, hkm, hpb⟩ :=
      hybrid_param_solver_beyond_half_nsq hden hnd hgap hn_large hcmp hsum_le
    obtain ⟨ΦA, ΦB, P, Q, hMem, hEx⟩ :=
      polarized_hybrid_rect_extraction_left hn_pos V HA HBT Λ hVA hVB hB_c hqb hm hkm hpb
    exact ⟨p, k, q, ΦA, ΦB, Λ, P, Q, hp, hk, hq, hMem, hEx⟩
  · push Not at hcmp
    have hsum_comm : den * (finrank (ZMod 2) HBT + finrank (ZMod 2) HA) ≤ num * (n * n) := by
      rwa [add_comm]
    obtain ⟨a₁, a₂, b, m, q, k, p, hq, hk, hp, hA_c, hpb, hm, hkm, hqb⟩ :=
      hybrid_param_solver_beyond_half_nsq hden hnd hgap hn_large (le_of_lt hcmp) hsum_comm
    obtain ⟨ΦA, ΦB, P, Q, hMem, hEx⟩ :=
      polarized_hybrid_rect_extraction_right hn_pos V HA HBT Λ hVA hVB hA_c hpb hm hkm hqb
    exact ⟨p, k, q, ΦA, ΦB, Λ, P, Q, hp, hk, hq, hMem, hEx⟩

/-- **`[ADVANCE A2 — PURE-A EXTRACTION ALL THE WAY UP TO h_A < n²!]`:**
On ANY pure-`A` subspace `V = {(A, B) | A ∈ matPerp HA}` of codimension `h_A` with
`den * h_A ≤ num * n²` for ANY `num < den` (all the way to `n²`, doubling Track 12's `n²/2` ceiling!),
setting `ε = den - num`, for `8 * den ≤ ε * n`, extracts exact **`MM_{p, k, n}`** with
`p, k ≥ (ε * n) / (8 * den)`! -/
theorem polarized_pureA_extraction_all_the_way_to_nsq {num den n : ℕ}
    (hden : 0 < den) (hnd : num < den)
    (hn_large : 8 * den ≤ (den - num) * n)
    (HA : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (hfrac : den * finrank (ZMod 2) HA ≤ num * (n * n)) :
    let c := ((den - num) * n) / (8 * den)
    ∃ (p k : ℕ)
      (ΦA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (ΦB : Matrix (Fin k) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (P : Matrix (Fin p) (Fin n) (ZMod 2)),
      c ≤ p ∧ c ≤ k ∧
      (∀ X, ΦA X ∈ matPerp HA) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) = X * Y) := by
  intro c
  have hε_pos : 0 < den - num := by omega
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    rw [hn0, mul_zero] at hn_large; omega
  let Vpure : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    { carrier := { p | p.1 ∈ matPerp HA }
      zero_mem' := (matPerp HA).zero_mem
      add_mem' := fun h1 h2 => (matPerp HA).add_mem h1 h2
      smul_mem' := fun s _ h => (matPerp HA).smul_mem s h }
  let k : ℕ := ((den - num) * n) / (4 * den)
  let m : ℕ := k + 1
  let p : ℕ := ((den - num) * n) / (8 * den)
  have hVA_codim : n * n - finrank (ZMod 2) (matPerp HA) ≤ finrank (ZMod 2) HA := by
    have := finrank_matPerp_add HA; omega
  have hpb : finrank (ZMod 2) HA + n * (0 + 0) + n * (m - 1) + 2 * p * n ≤ n * n := by
    have hmk : m - 1 = k := Nat.add_sub_cancel k 1
    rw [hmk, add_zero, mul_zero, add_zero]
    have h1 : 4 * den * k ≤ (den - num) * n := Nat.mul_div_le ((den - num) * n) (4 * den)
    have h2 : 8 * den * p ≤ (den - num) * n := Nat.mul_div_le ((den - num) * n) (8 * den)
    have h3 : den * (finrank (ZMod 2) HA + n * k + 2 * p * n) ≤ den * (n * n) := by
      have hsub : num * (n * n) + (den - num) * (n * n) = den * (n * n) := by
        rw [← add_mul, Nat.add_sub_cancel' (le_of_lt hnd)]
      have h4 : 2 * den * (n * k + 2 * p * n) ≤ (den - num) * (n * n) := by nlinarith
      nlinarith
    exact Nat.le_of_mul_le_mul_left h3 hden
  obtain ⟨P, T, ΦA, -, hΦA_mem, -, hPAT⟩ :=
    row_filtration_backsub_proj hn_pos (matPerp HA) ⊥ ⊥ hVA_codim (by simp) (by simp)
      (Nat.succ_pos k) (le_refl m) hpb
  let ΦB : Matrix (Fin k) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
    { toFun := fun Y => T * Y
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  refine ⟨p, k, ΦA, ΦB, P, le_refl _, ?_, hΦA_mem, fun X Y => ?_⟩
  · dsimp only [c, k]
    have h1 : 8 * den * (((den - num) * n) / (8 * den)) ≤ (den - num) * n :=
      Nat.mul_div_le _ _
    rw [Nat.le_div_iff_mul_le (by omega)]
    linarith
  · calc P * (ΦA X * ΦB Y) = P * (ΦA X * (T * Y)) := rfl
      _ = (P * ΦA X * T) * Y := by simp [Matrix.mul_assoc]
      _ = X * Y := by rw [hPAT X]

/-! ### 1.6 `[HEADLINE A2]` Subspace-to-MM Polarized Circuit Reduction (`1/4 → 6 - 4√2 ≈ 0.3431`!) -/

/-- **General Rectangular Polarized Subspace-to-MM Tensor-Rank Reduction:**
If all wires of an `m`-AND circuit `C` computing `f2MM n` drop to semantic Boolean degree `≤ 2`
on a subspace `V ≤ 𝔽₂^{2n²}`, and `V` (in matrix form) admits a polarized rectangular extraction
`(ΦA, ΦB, Λ, P, Q)` of `MM_{p, k, q}`, then unconditionally:
`R_{𝔽₂}(MM_{p, k, q}) ≤ 2 * C.mcSize` AND `R_{𝔽₂}(MM_{p * k * q}) ≤ (2 * C.mcSize) ^ 3`! -/
theorem track17_subspace_deg2_of_polarized_rect {n p k q : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1))
    (ΦA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (ΦB : Matrix (Fin k) (Fin q) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (Pmat : Matrix (Fin p) (Fin n) (ZMod 2))
    (Qmat : Matrix (Fin n) (Fin q) (ZMod 2))
    (hMem : ∀ X Y, packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V)
    (hExact : ∀ X Y, Pmat * (ΦA X * ΦB Y) * Qmat = X * Y) :
    f2MMRectTensorRank p k q ≤ 2 * C.mcSize ∧
    f2MMTensorRank (p * k * q) ≤ (2 * C.mcSize) ^ 3 := by
  let Φpair : (Matrix (Fin p) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin q) (ZMod 2)) →ₗ[ZMod 2]
      (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    { toFun := fun xy => (ΦA xy.1 + Λ (ΦB xy.2), ΦB xy.2)
      map_add' := fun _ _ => by
        apply Prod.ext
        · simp [map_add]; abel
        · simp [map_add]
      map_smul' := fun _ _ => by apply Prod.ext <;> simp [map_smul, smul_add] }
  let Φ : (Fin (p * k + k * q) → ZMod 2) →ₗ[ZMod 2] (Fin (n * n + n * n) → ZMod 2) :=
    (packMatPair n).toLinearMap.comp (Φpair.comp (packMatRectPair p k q).symm.toLinearMap)
  have hΦ_mem : ∀ z : Fin (p * k + k * q) → ZMod 2, Φ z ∈ V := fun z => by
    let xy := (packMatRectPair p k q).symm z
    exact hMem xy.1 xy.2
  let P' : MCProgram (p * k + k * q) C.mcSize := C.program.pullback Φ
  let outPulled : Fin n → Fin n → MCAffine (p * k + k * q + C.mcSize) :=
    fun a b => (C.outputs (matIdx a b)).pullback Φ
  let outProj : Fin (p * q) → MCAffine (p * k + k * q + C.mcSize) := fun idx =>
    let ij := (matRectIdxEquiv p q).symm idx
    { const := z2ToBool (∑ a : Fin n, ∑ b : Fin n,
        Pmat ij.1 a * Qmat b ij.2 * boolToZ2 (outPulled a b).const)
      mask := fun w => z2ToBool (∑ a : Fin n, ∑ b : Fin n,
        Pmat ij.1 a * Qmat b ij.2 * boolToZ2 ((outPulled a b).mask w)) }
  let C' : MCCircuit (p * k + k * q) (p * q) := { mcSize := C.mcSize, program := P', outputs := outProj }
  have hC'_deg2 : IsDegLeProgram 2 C'.program := by
    intro i
    by_cases hi : i.1 < p * k + k * q
    · have heq : C'.program.wireZ2 i = coordLin ⟨i.1, hi⟩ := by
        funext z
        have h := (mcProgram_pullback_wires Φ C.program z).1 ⟨i.1, hi⟩
        have hidx : Fin.castAdd C.mcSize ⟨i.1, hi⟩ = i := Fin.ext rfl
        rwa [hidx] at h
      rw [heq]; exact isDegLe_linear (coordLin ⟨i.1, hi⟩)
    · have hi_lt : i.1 < p * k + k * q + C.mcSize := i.isLt
      let j : Fin C.mcSize := ⟨i.1 - (p * k + k * q), by omega⟩
      let ΦV : (Fin (p * k + k * q) → ZMod 2) →ₗ[ZMod 2] V :=
        { toFun := fun z => ⟨Φ z, hΦ_mem z⟩
          map_add' := fun _ _ => Subtype.ext (map_add Φ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul Φ _ _) }
      have heq : C'.program.wireZ2 i =
          fun z => (fun x : V => C.program.wireZ2 (Fin.natAdd (n * n + n * n) j) x.1) (ΦV z) := by
        funext z
        have h := (mcProgram_pullback_wires Φ C.program z).2 j
        have hidx : Fin.natAdd (p * k + k * q) j = i := Fin.ext (by simp [j]; omega)
        rw [← hidx]; exact h
      rw [heq]
      exact isDegLe_comp_linear ΦV (hdeg2 (Fin.natAdd (n * n + n * n) j))
  have hC'_eval : ∀ (z : Fin (p * k + k * q) → ZMod 2) (i : Fin p) (j : Fin q),
      boolToZ2 (C'.eval (fun r => z2ToBool (z r)) (matRectIdx i j)) =
        let XY := (packMatRectPair p k q).symm z
        (XY.1 * XY.2) i j + (Pmat * (Λ (ΦB XY.2) * ΦB XY.2) * Qmat) i j := by
    intro z i j
    let zBool : Fin (p * k + k * q) → Bool := fun r => z2ToBool (z r)
    let XY := (packMatRectPair p k q).symm z
    have hΦz_pack : Φ z = packMatPair n (ΦA XY.1 + Λ (ΦB XY.2), ΦB XY.2) := rfl
    have hInOld : ∀ r : Fin (n * n + n * n),
        boolToZ2 (C.program.allWires (fun r' => z2ToBool (Φ z r')) (Fin.castAdd C.mcSize r)) = Φ z r :=
      fun r => mcProgram_input_wire_eq C.program r (Φ z)
    have hInNew : ∀ s : Fin (p * k + k * q),
        boolToZ2 (P'.allWires zBool (Fin.castAdd C.mcSize s)) = z s :=
      (mcProgram_pullback_wires Φ C.program z).1
    have hGate : ∀ j' : Fin C.mcSize,
        P'.allWires zBool (Fin.natAdd (p * k + k * q) j') =
        C.program.allWires (fun r' => z2ToBool (Φ z r')) (Fin.natAdd (n * n + n * n) j') := by
      intro j'
      have hj := (mcProgram_pullback_wires Φ C.program z).2 j'
      unfold MCProgram.wireZ2 at hj
      simpa [z2ToBool_boolToZ2, zBool] using congrArg z2ToBool hj
    have hout_eval : ∀ a b : Fin n,
        (outPulled a b).evalZ2 (P'.allWires zBool) =
          ((ΦA XY.1 + Λ (ΦB XY.2)) * ΦB XY.2) a b := by
      intro a b
      rw [mcAffine_pullback_evalZ2 Φ (C.outputs (matIdx a b)) z _ _ hInOld hInNew hGate]
      have hc := congrFun (hcomp (fun r' => z2ToBool (Φ z r'))) (matIdx a b)
      have hc2 : (C.outputs (matIdx a b)).evalZ2 (C.program.allWires (fun r' => z2ToBool (Φ z r'))) =
          boolToZ2 (f2MM n (fun r' => z2ToBool (Φ z r')) (matIdx a b)) := by
        rw [← hc]; simp [MCCircuit.eval, MCAffine.eval, boolToZ2_z2ToBool]
      rw [hc2, hΦz_pack, boolToZ2_f2MM_packMatPair]
    have hLHS : boolToZ2 (C'.eval zBool (matRectIdx i j)) =
        (Pmat * ((ΦA XY.1 + Λ (ΦB XY.2)) * ΦB XY.2) * Qmat) i j := by
      change boolToZ2 ((outProj (matRectIdx i j)).eval (P'.allWires zBool)) = _
      have hij : (matRectIdxEquiv p q).symm (matRectIdx i j) = (i, j) := by simp [matRectIdx]
      simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, outProj, hij]
      have hswap :
          (∑ w : Fin (p * k + k * q + C.mcSize),
            (∑ a : Fin n, ∑ b : Fin n, Pmat i a * Qmat b j * boolToZ2 ((outPulled a b).mask w)) *
              boolToZ2 (P'.allWires zBool w)) =
          ∑ a : Fin n, ∑ b : Fin n, Pmat i a * Qmat b j *
            (∑ w : Fin (p * k + k * q + C.mcSize),
              boolToZ2 ((outPulled a b).mask w) * boolToZ2 (P'.allWires zBool w)) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by rw [mul_assoc]
      rw [hswap, ← Finset.sum_add_distrib]
      have hsum_eq :
          (∑ a : Fin n,
            ((∑ b : Fin n, Pmat i a * Qmat b j * boolToZ2 (outPulled a b).const) +
             (∑ b : Fin n, Pmat i a * Qmat b j *
               ∑ w, boolToZ2 ((outPulled a b).mask w) * boolToZ2 (P'.allWires zBool w)))) =
          ∑ a : Fin n, ∑ b : Fin n, Pmat i a * Qmat b j * ((ΦA XY.1 + Λ (ΦB XY.2)) * ΦB XY.2) a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hout_eval a b]; unfold MCAffine.evalZ2; ring
      rw [hsum_eq]
      have hPQ : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2),
          (Pmat * M * Qmat) i j = ∑ a : Fin n, ∑ b : Fin n, Pmat i a * Qmat b j * M a b := fun M => by
        rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hPQ]
    rw [hLHS, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hExact XY.1 XY.2]
  have hrect : f2MMRectTensorRank p k q ≤ 2 * C.mcSize := by
    refine deg2_mc_polarized_f2mmRect_tensor_rank_le C' hC'_deg2 fun i j a b c d => ?_
    unfold polarForm; dsimp only
    rw [hC'_eval, hC'_eval, hC'_eval, hC'_eval]
    have h0 : (packMatRectPair p k q).symm 0 = (0, 0) := map_zero _
    have hA := packMatRectPair_symm_single_left (p := p) (k := k) (q := q) a b
    have hB := packMatRectPair_symm_single_right (p := p) (k := k) (q := q) c d
    have hAB : (packMatRectPair p k q).symm
        (Pi.single (Fin.castAdd (k * q) (matRectIdx a b)) 1 +
         Pi.single (Fin.natAdd (p * k) (matRectIdx c d)) 1) =
        (Matrix.single a b (1 : ZMod 2), Matrix.single c d (1 : ZMod 2)) := by
      rw [map_add, hA, hB]; ext <;> simp
    simp only [h0, hA, hB, hAB, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply, map_zero, zero_add]
    set gY := (Pmat * (Λ (ΦB (Matrix.single c d 1)) * ΦB (Matrix.single c d 1)) * Qmat) i j
    have hcancel : ((Matrix.single a b (1 : ZMod 2) * Matrix.single c d (1 : ZMod 2)) i j + gY) +
        0 + gY + 0 = (Matrix.single a b (1 : ZMod 2) * Matrix.single c d (1 : ZMod 2)) i j := by
      calc _ = (Matrix.single a b (1 : ZMod 2) * Matrix.single c d (1 : ZMod 2)) i j + (gY + gY) := by ring
        _ = _ := by rw [zmod2_add_self, add_zero]
    rw [hcancel, Matrix.mul_apply]
    by_cases h : i = a ∧ b = c ∧ d = j
    · rcases h with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp [Matrix.single]
      · intro r _ hrb; simp [Matrix.single, hrb.symm]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp only [Matrix.single, Matrix.of_apply]
      by_cases h1 : a = i ∧ b = r
      · by_cases h2 : c = r ∧ d = j
        · exact absurd ⟨h1.1.symm, h1.2.trans h2.1.symm, h2.2⟩ h
        · simp [h2]
      · simp [h1]
  exact ⟨hrect, le_trans (f2MMTensorRank_cube_le_rect p k q) (Nat.pow_le_pow_left hrect 3)⟩

/-- **`[HEADLINE A2' — BREAKING THE 1/4 CUBIC-WIRE THRESHOLD ALL THE WAY TO 6 - 4√2 ≈ 0.3431!]`:**
For EVERY rational threshold `num / den < 12 - 8√2 ≈ 0.68629` (`24 * num * den < num² + 16 * den²`)
and EVERY arbitrary-depth Boolean circuit `C` computing `f2MM n` whose wires drop to `IsDegLe 2`
on a subspace `V ≤ 𝔽₂^{2n²}` of codimension `≤ h` with `den * h ≤ num * n²`:
unconditionally over `𝔽₂`, there exist `p, k, q ≥ (g_num * n) / (8 * g_den)` (`= Ω(n)`) with
$$R_{\mathbb{F}_2}\!\big(\mathrm{MM}_{p, k, q}\big) \;\le\; 2 \cdot C.\mathrm{mcSize}
  \quad\text{and}\quad
  R_{\mathbb{F}_2}\!\big(\mathrm{MM}_{p \cdot k \cdot q}\big) \;\le\; (2 \cdot C.\mathrm{mcSize})^3.$$
Plugging into Track 12's `stepA_deg3_program_erasure` (`h = 2 * cubicSpanDim`) and external
`R_{𝔽₂}(MM_N) ≥ N^{9/4}` pushes the asymptotic cubic-wire lower bound for `m = o(n^{9/4})`
from **`1/4 = 0.25`** to **`6 - 4√2 ≈ 0.34314575`**! -/
theorem track17_subspace_deg2_hybrid_tensor_rank_le {num den n h : ℕ}
    (hden : 0 < den) (hnd : num < den)
    (hgap : 24 * num * den < num * num + 16 * den * den)
    (hn_large : 64 * (64 * den * den) ≤
      min (num * num + 16 * den * den - 24 * num * den) (2 * den * den) * n)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - finrank (ZMod 2) V ≤ h)
    (hfrac : den * h ≤ num * (n * n))
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    let g_num := min (num * num + 16 * den * den - 24 * num * den) (2 * den * den)
    let g_den := 64 * den * den
    let c := (g_num * n) / (8 * g_den)
    ∃ p k q : ℕ, c ≤ p ∧ c ≤ k ∧ c ≤ q ∧
      f2MMRectTensorRank p k q ≤ 2 * C.mcSize ∧
      f2MMTensorRank (p * k * q) ≤ (2 * C.mcSize) ^ 3 := by
  intro g_num g_den c
  let Vmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    V.map (packMatPair n).symm.toLinearMap
  have hVmat_codim : (n * n + n * n) - finrank (ZMod 2) Vmat ≤ h := by
    rwa [LinearEquiv.finrank_map_eq]
  obtain ⟨p, k, q, ΦA, ΦB, Λ, Pmat, Qmat, hp, hk, hq, hMem, hEx⟩ :=
    polarized_hybrid_beyond_half_nsq hden hnd hgap hn_large Vmat hVmat_codim hfrac
  have hMemV : ∀ X Y, packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V := by
    intro X Y
    rcases hMem X Y with ⟨v, hv, hveq⟩
    have heq : packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) = v := by
      rw [← hveq]; exact (packMatPair n).apply_symm_apply v
    rwa [heq]
  obtain ⟨hR1, hR3⟩ :=
    track17_subspace_deg2_of_polarized_rect C hcomp V hdeg2 ΦA ΦB Λ Pmat Qmat hMemV hEx
  exact ⟨p, k, q, hp, hk, hq, hR1, hR3⟩

/-- **Concrete `2/3` Milestone (`h ≤ (2/3) n²` → `t / n² → 1/3`, Strictly Beating Track 12's `1/4`!):** -/
theorem track17_subspace_deg2_two_thirds_tensor_rank_le {n h : ℕ}
    (hn : 9216 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - finrank (ZMod 2) V ≤ h)
    (hfrac : 3 * h ≤ 2 * (n * n))
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    ∃ p k q : ℕ, n / 1152 ≤ p ∧ n / 1152 ≤ k ∧ n / 1152 ≤ q ∧
      f2MMRectTensorRank p k q ≤ 2 * C.mcSize ∧
      f2MMTensorRank (p * k * q) ≤ (2 * C.mcSize) ^ 3 := by
  have h1 := track17_subspace_deg2_hybrid_tensor_rank_le (num := 2) (den := 3)
    (by omega) (by omega) (by decide)
    (by show 64 * (64 * 3 * 3) ≤ min (2 * 2 + 16 * 3 * 3 - 24 * 2 * 3) (2 * 3 * 3) * n; norm_num; omega)
    C hcomp V hcodim hfrac hdeg2
  dsimp only at h1
  rcases h1 with ⟨p, k, q, hp, hk, hq, hR1, hR3⟩
  have hc : n / 1152 ≤ (4 * n) / (8 * 576) := by
    have : 4 * n / (8 * 576) = n / 1152 := by omega
    omega
  exact ⟨p, k, q, le_trans hc hp, le_trans hc hk, le_trans hc hq, hR1, hR3⟩

/-! ### 1.7 `[FRONTIER A WALLS]` Exact Sharp Parameter Walls: Oblivious `n²/2` vs Hybrid `(12 - 8√2) n²` -/

/-- **`[WALL A1]` Exact Oblivious Two-Sided Pure-`A` Ceiling at `h_A = n²/2`:**
Track 12's oblivious two-sided parameter system `(a₁ + a₂) * b ≥ h_A` with `a₁ + b ≤ n, a₂ + b ≤ n`
forces `2 * h_A ≤ n²` (so it dies at `h_A = n²/2`), whereas `polarized_pureA_extraction_all_the_way_to_nsq`
extracts `MM_{p, k, n}` with `p, k = Ω((1 - h_A/n²) n)` ALL THE WAY up to `h_A < n²`! -/
theorem oblivious_two_sided_pureA_wall_half_nsq {n h_A a₁ a₂ b : ℕ}
    (h1 : a₁ + b ≤ n) (h2 : a₂ + b ≤ n) (h3 : h_A ≤ (a₁ + a₂) * b) :
    2 * h_A ≤ n * n := by
  have h4 : (a₁ + a₂) * b ≤ 2 * (n - b) * b := by
    have ha : a₁ + a₂ ≤ 2 * (n - b) := by omega
    calc (a₁ + a₂) * b ≤ (2 * (n - b)) * b := Nat.mul_le_mul_right b ha
      _ = 2 * (n - b) * b := by ring
  have h5 : 4 * ((n - b) * b) ≤ n * n := by
    have hZ : (4 * ((n - b : ℕ) * b : ℕ) : ℤ) ≤ (n * n : ℤ) := by
      have hb : b ≤ n := by omega
      have hsub : ((n - b : ℕ) : ℤ) = (n : ℤ) - b := by omega
      push_cast; rw [hsub]; nlinarith [sq_nonneg ((n : ℤ) - 2 * b)]
    exact_mod_cast hZ
  calc 2 * h_A ≤ 2 * ((a₁ + a₂) * b) := Nat.mul_le_mul_left 2 h3
    _ ≤ 2 * (2 * (n - b) * b) := Nat.mul_le_mul_left 2 h4
    _ = 4 * ((n - b) * b) := by ring
    _ ≤ n * n := h5

/-- **`[WALL A2]` Exact Balanced Hybrid Parameter Wall at `h = (12 - 8√2) n² ≈ 0.68629 n²`:**
At a balanced split `h_A = h_B = h / 2`, ANY nonnegative parameters `(a₁, a₂, b)` satisfying the
Hybrid system `a₁ + b ≤ n`, `n * (a₂ + b) + h / 2 ≤ n²`, and `h / 2 ≤ (a₁ + a₂) * b` MUST satisfy
`24 * h * n² ≤ h² + 16 * n⁴` (the exact pure-`ℕ` equivalent of `h ≤ (12 - 8√2) n²` for `h ≤ n²`),
marking `[(12 - 8√2) n², n²)` as the sharp remaining open polarized fence! -/
theorem hybrid_balanced_parameter_wall {n h a₁ a₂ b : ℕ}
    (h1 : a₁ + b ≤ n)
    (h2 : n * (a₂ + b) + h / 2 ≤ n * n)
    (h3 : h / 2 ≤ (a₁ + a₂) * b)
    (heven : 2 ∣ h) :
    24 * h * (n * n) ≤ h * h + 16 * (n * n) * (n * n) := by
  obtain ⟨r, rfl⟩ := heven
  have hr : (2 * r) / 2 = r := by omega
  rw [hr] at h2 h3
  have hZ : (24 * (2 * r) * (n * n) : ℤ) ≤ ((2 * r) * (2 * r) + 16 * (n * n) * (n * n) : ℤ) := by
    have h1Z : (a₁ : ℤ) + b ≤ n := by exact_mod_cast h1
    have h2Z : (n : ℤ) * (a₂ + b) + r ≤ n * n := by exact_mod_cast h2
    have h3Z : (r : ℤ) ≤ (a₁ + a₂) * b := by exact_mod_cast h3
    have hb_nn : (0 : ℤ) ≤ b := Int.natCast_nonneg b
    have hn_nn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    set x : ℤ := (a₂ : ℤ) + b
    have hx_nn : (0 : ℤ) ≤ x := by positivity
    -- Step 1: `a₁ + a₂ ≤ n + x - 2b`, so `8 r ≤ 8 (n + x - 2b) b ≤ (n + x)²`.
    have hsum_le : (a₁ : ℤ) + a₂ ≤ n + x - 2 * b := by dsimp only [x]; linarith
    have hr_le : (r : ℤ) ≤ (n + x - 2 * b) * b := le_trans h3Z (mul_le_mul_of_nonneg_right hsum_le hb_nn)
    have h8r : 8 * (r : ℤ) ≤ (n + x) ^ 2 := by nlinarith [sq_nonneg (n + x - 4 * b)]
    -- Step 2: `n * (n + x) ≤ 2 n² - r`, and `0 ≤ n * (n + x)`.
    have hnx_ub : (n : ℤ) * (n + x) ≤ 2 * (n : ℤ) * n - r := by nlinarith
    have hnx_nn : (0 : ℤ) ≤ (n : ℤ) * (n + x) := by positivity
    -- Step 3: `8 r n² ≤ (n * (n + x))² ≤ (2 n² - r)² = 4 n⁴ - 4 r n² + r²`!
    have hsq : ((n : ℤ) * (n + x)) ^ 2 ≤ (2 * (n : ℤ) * n - r) ^ 2 := by nlinarith
    nlinarith
  exact_mod_cast hZ

end PolarizedHybrid

end RhoFloor.Frontier.Track17
