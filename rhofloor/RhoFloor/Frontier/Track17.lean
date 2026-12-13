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

/-- **Concrete `2/3` Milestone (`h ≤ (2/3) n²` → conditional `liminf t / n² ≥ 1/3` for `m = o(n^{9/4})` under external `ω_{𝔽₂} = 9/4`, strictly beating Track 12's `1/4`):** -/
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

/-! ## Section 2: `[FRONTIER B1]` Exact Avoiding-Codimension Classification of `X * Yᵀ` Over Every Field `K` -/

section MatmulTightness

/-- Frobenius inner product on `m × b` matrices over an arbitrary field `K`. -/
def matDotGen {K : Type*} [Field K] {m b : ℕ} (A B : Matrix (Fin m) (Fin b) K) : K :=
  ∑ i : Fin m, ∑ j : Fin b, A i j * B i j

lemma matDotGen_add_right {K : Type*} [Field K] {m b : ℕ}
    (A B₁ B₂ : Matrix (Fin m) (Fin b) K) :
    matDotGen A (B₁ + B₂) = matDotGen A B₁ + matDotGen A B₂ := by
  simp only [matDotGen, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma matDotGen_smul_right {K : Type*} [Field K] {m b : ℕ}
    (A B : Matrix (Fin m) (Fin b) K) (t : K) :
    matDotGen A (t • B) = t * matDotGen A B := by
  simp only [matDotGen, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma matDotGen_single_right {K : Type*} [Field K] {m b : ℕ}
    (A : Matrix (Fin m) (Fin b) K) (r : Fin m) (s : Fin b) (v : K) :
    matDotGen A (Matrix.single r s v) = A r s * v := by
  unfold matDotGen
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp [Matrix.single]
    · intro j _ hjs; simp [Matrix.single, hjs.symm]
    · intro hm; exact absurd (Finset.mem_univ s) hm
  · intro i _ hir
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Matrix.single, hir.symm]
  · intro hm; exact absurd (Finset.mem_univ r) hm

lemma matDotGen_eq_trace_transpose_mul {K : Type*} [Field K] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) K) :
    matDotGen A B = (Aᵀ * B).trace := by
  simp only [matDotGen, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma matDotGen_comm {K : Type*} [Field K] {m b : ℕ}
    (A B : Matrix (Fin m) (Fin b) K) :
    matDotGen A B = matDotGen B A := by
  unfold matDotGen
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Every codimension-`1` subspace `W ≤ (K^{m×b})²` is the kernel of a nonzero Frobenius functional
`(X, Y) ↦ matDotGen U X + matDotGen V Y` with `(U, V) ≠ (0, 0)`. -/
lemma exists_hyperplane_eq_of_codim_one {K : Type*} [Field K] {m b : ℕ}
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hcodim : finrank K W + 1 = 2 * m * b) :
    ∃ U V : Matrix (Fin m) (Fin b) K,
      (U, V) ≠ 0 ∧
      ∀ X Y : Matrix (Fin m) (Fin b) K,
        (X, Y) ∈ W ↔ matDotGen U X + matDotGen V Y = 0 := by
  classical
  have hdimAmb : finrank K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = 2 * m * b := by
    rw [Module.finrank_prod, Module.finrank_matrix]
    simp only [Fintype.card_fin, Module.finrank_self, mul_one]
    ring
  have hqdim : finrank K ((Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) ⧸ W) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank W
    rw [hdimAmb] at h; omega
  have heq_dim :
      finrank K ((Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) ⧸ W) =
      finrank K K := by rw [hqdim, Module.finrank_self]
  let eQ : ((Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) ⧸ W) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ heq_dim
  let ψ : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] K :=
    eQ.toLinearMap.comp W.mkQ
  have hker : ∀ z, z ∈ W ↔ ψ z = 0 := fun z => by
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let U : Matrix (Fin m) (Fin b) K := Matrix.of fun i j => ψ (Matrix.single i j 1, 0)
  let V : Matrix (Fin m) (Fin b) K := Matrix.of fun i j => ψ (0, Matrix.single i j 1)
  have hψ_eq : ∀ X Y : Matrix (Fin m) (Fin b) K,
      ψ (X, Y) = matDotGen U X + matDotGen V Y := by
    intro X Y
    have hX : X = ∑ i : Fin m, ∑ j : Fin b, X i j • Matrix.single i j (1 : K) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp [Matrix.single]
        · intro j _ hjs; simp [Matrix.single, hjs]
        · intro hm; exact absurd (Finset.mem_univ s) hm
      · intro i _ hir
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [Matrix.single, hir]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    have hY : Y = ∑ i : Fin m, ∑ j : Fin b, Y i j • Matrix.single i j (1 : K) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp [Matrix.single]
        · intro j _ hjs; simp [Matrix.single, hjs]
        · intro hm; exact absurd (Finset.mem_univ s) hm
      · intro i _ hir
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [Matrix.single, hir]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    have hsplit : (X, Y) = (X, 0) + (0, Y) := by ext <;> simp
    rw [hsplit, map_add]
    have h1 : ψ (X, 0) = matDotGen U X := by
      conv_lhs => rw [hX]
      have hpair :
          (∑ i : Fin m, ∑ j : Fin b, X i j • Matrix.single i j (1 : K),
            (0 : Matrix (Fin m) (Fin b) K)) =
          ∑ i : Fin m, ∑ j : Fin b, X i j • (Matrix.single i j (1 : K), (0 : Matrix (Fin m) (Fin b) K)) := by
        ext r s <;> simp [Prod.snd_sum, Prod.fst_sum]
      rw [hpair, map_sum]
      unfold matDotGen
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    have h2 : ψ (0, Y) = matDotGen V Y := by
      conv_lhs => rw [hY]
      have hpair :
          ((0 : Matrix (Fin m) (Fin b) K),
            ∑ i : Fin m, ∑ j : Fin b, Y i j • Matrix.single i j (1 : K)) =
          ∑ i : Fin m, ∑ j : Fin b, Y i j • ((0 : Matrix (Fin m) (Fin b) K), Matrix.single i j (1 : K)) := by
        ext r s <;> simp [Prod.snd_sum, Prod.fst_sum]
      rw [hpair, map_sum]
      unfold matDotGen
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rw [h1, h2]
  refine ⟨U, V, ?_, fun X Y => by rw [hker (X, Y), hψ_eq X Y]⟩
  intro hUV
  have hU0 : U = 0 := congrArg Prod.fst hUV
  have hV0 : V = 0 := congrArg Prod.snd hUV
  obtain ⟨z, hz⟩ : ∃ z, ψ z = 1 := by
    obtain ⟨q, hq⟩ := eQ.surjective 1
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective W q
    exact ⟨z, hq⟩
  rw [hψ_eq z.1 z.2, hU0, hV0] at hz
  simp only [matDotGen, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hz
  exact zero_ne_one hz

/-! ### 2.1 Singular-Target Surjectivity of Every Codimension-`1` Hyperplane (All `m ≥ 1`, Every Field `K`) -/

/-- Helper for `matmul_codim1_hits_singular` assuming `U ≠ 0`. -/
private lemma matmul_codim1_hits_singular_left {K : Type*} [Field K] {m : ℕ}
    (T : Matrix (Fin m) (Fin m) K) (hT : T.det = 0)
    (U V : Matrix (Fin m) (Fin m) K) (hU : U ≠ 0) (c : K) :
    ∃ X Y : Matrix (Fin m) (Fin m) K,
      X * Yᵀ = T ∧ matDotGen U X + matDotGen V Y = c := by
  classical
  -- Step 1: Pick `(r, s)` with `U r s ≠ 0`.
  have hexU : ∃ r s : Fin m, U r s ≠ 0 := by
    by_contra hall; push Not at hall
    apply hU; ext i j; exact hall i j
  obtain ⟨r, s, hUrs⟩ := hexU
  -- Step 2: Since `T.det = 0`, pick `v₀ ≠ 0` with `T *ᵥ v₀ = 0`, and `j₀` with `v₀ j₀ ≠ 0`.
  obtain ⟨v₀, hv₀_ne, hTv₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hT
  have hexj₀ : ∃ j₀ : Fin m, v₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hv₀_ne; funext j; exact hall j
  obtain ⟨j₀, hv₀j₀⟩ := hexj₀
  -- Step 3: Factor `T = A₀ * Yᵀ` with column `s` of `Y` identically `0`!
  let σ : Equiv.Perm (Fin m) := Equiv.swap s j₀
  let coeff : Fin m → K := fun l => -((v₀ j₀)⁻¹ * v₀ l)
  let A₀ : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => T i (σ j)
  let Y : Matrix (Fin m) (Fin m) K := Matrix.of fun k j =>
    if j = s then 0
    else (if k = σ j then 1 else 0) + (if k = j₀ then coeff (σ j) else 0)
  have hA₀Y : A₀ * Yᵀ = T := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A₀, Y, Matrix.of_apply]
    have hsum_eq :
        (∑ j : Fin m, T i (σ j) *
          if j = s then 0 else (if k = σ j then 1 else 0) + (if k = j₀ then coeff (σ j) else 0)) =
        ∑ l : Fin m, T i l *
          if l = j₀ then 0 else (if k = l then 1 else 0) + (if k = j₀ then coeff l else 0) := by
      refine Fintype.sum_equiv σ _ _ fun j => ?_
      have hiff : j = s ↔ σ j = j₀ := by
        constructor
        · rintro rfl; simp [σ]
        · intro h; apply σ.injective; simpa [σ] using h
      by_cases hjs : j = s
      · subst hjs; simp [σ]
      · have hlj : σ j ≠ j₀ := fun h => hjs (hiff.mpr h)
        simp only [hjs, hlj, ↓reduceIte]
    rw [hsum_eq]
    by_cases hkj : k = j₀
    · subst hkj
      have hterm : ∀ l : Fin m,
          T i l * (if l = k then 0 else (if k = l then 1 else 0) + coeff l) =
          if l = k then 0 else T i l * coeff l := by
        intro l
        by_cases hlk : l = k
        · simp [hlk]
        · have hkl : k ≠ l := Ne.symm hlk
          simp [hlk, hkl]
      simp only [↓reduceIte, hterm]
      have hTv_i : ∑ l : Fin m, T i l * v₀ l = 0 := congrFun hTv₀ i
      have hsplit := Finset.add_sum_erase Finset.univ (fun l : Fin m => T i l * v₀ l) (Finset.mem_univ k)
      rw [hTv_i] at hsplit
      have herase : ∑ l ∈ Finset.univ.erase k, T i l * v₀ l = -(T i k * v₀ k) := by
        calc ∑ l ∈ Finset.univ.erase k, T i l * v₀ l
            = (T i k * v₀ k + ∑ l ∈ Finset.univ.erase k, T i l * v₀ l) - T i k * v₀ k := by ring
          _ = 0 - T i k * v₀ k := by rw [hsplit]
          _ = -(T i k * v₀ k) := by ring
      have hsum_er :
          (∑ l : Fin m, if l = k then (0 : K) else T i l * coeff l) =
          -((v₀ k)⁻¹ * ∑ l ∈ Finset.univ.erase k, T i l * v₀ l) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        simp only [↓reduceIte, zero_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlk : l ≠ k := Finset.ne_of_mem_erase hl
        simp only [hlk, ↓reduceIte, coeff]; ring
      rw [hsum_er, herase]
      field_simp [hv₀j₀]
    · rw [Finset.sum_eq_single k]
      · simp [hkj]
      · intro l _ hlk
        by_cases hlj : l = j₀
        · simp [hlj]
        · simp [hlj, hkj, Ne.symm hlk]
      · intro hm; exact absurd (Finset.mem_univ k) hm
  -- Step 4: Perturb the single entry `(r, s)` of `A₀`! Since col `s` of `Y` is `0`, `X(t) * Yᵀ = T`!
  let t : K := (U r s)⁻¹ * (c - (matDotGen U A₀ + matDotGen V Y))
  let X : Matrix (Fin m) (Fin m) K := A₀ + t • Matrix.single r s (1 : K)
  refine ⟨X, Y, ?_, ?_⟩
  · have hsingleY : Matrix.single r s (1 : K) * Yᵀ = 0 := by
      ext i k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjs : j = s
      · subst hjs; simp [Y]
      · simp [Matrix.single, Ne.symm hjs]
    calc X * Yᵀ = (A₀ + t • Matrix.single r s 1) * Yᵀ := rfl
      _ = A₀ * Yᵀ + t • (Matrix.single r s 1 * Yᵀ) := by
          rw [Matrix.add_mul, Matrix.smul_mul]
      _ = T := by rw [hA₀Y, hsingleY, smul_zero, add_zero]
  · calc matDotGen U X + matDotGen V Y
        = matDotGen U A₀ + t * matDotGen U (Matrix.single r s 1) + matDotGen V Y := by
            rw [matDotGen_add_right, matDotGen_smul_right]
      _ = matDotGen U A₀ + matDotGen V Y + t * U r s := by
            rw [matDotGen_single_right]; ring
      _ = c := by
            dsimp only [t]
            field_simp [hUrs]
            ring

/-- **`[ADVANCE B1.1]` Every Codimension-`1` Hyperplane Hits Every Singular Matrix (All `m ≥ 1`, Every Field `K`):**
For EVERY field `K`, every `m ≥ 1`, every singular `T ∈ Mat_m(K)` (`T.det = 0`), every nonzero
pair `(U, V) ≠ (0, 0)`, and every `c ∈ K`, there exist `X, Y ∈ Mat_m(K)` with `X * Yᵀ = T` and
`⟨U, X⟩ + ⟨V, Y⟩ = c`. -/
theorem matmul_codim1_hits_singular {K : Type*} [Field K] {m : ℕ}
    (T : Matrix (Fin m) (Fin m) K) (hT : T.det = 0)
    (U V : Matrix (Fin m) (Fin m) K) (hUV : (U, V) ≠ 0) (c : K) :
    ∃ X Y : Matrix (Fin m) (Fin m) K,
      X * Yᵀ = T ∧ matDotGen U X + matDotGen V Y = c := by
  by_cases hU : U ≠ 0
  · exact matmul_codim1_hits_singular_left T hT U V hU c
  · push Not at hU
    have hV : V ≠ 0 := by
      intro hV0; exact hUV (Prod.ext hU hV0)
    have hTtr : Tᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨Y, X, hYX, hdot⟩ := matmul_codim1_hits_singular_left Tᵀ hTtr V U hV c
    refine ⟨X, Y, ?_, by rw [add_comm]; exact hdot⟩
    calc X * Yᵀ = (Y * Xᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Tᵀᵀ := by rw [hYX]
      _ = T := Matrix.transpose_transpose T

/-! ### 2.2 Invertible-Target Surjectivity of Every Codimension-`1` Hyperplane (All `(m, K) ≠ (2, 𝔽₂)`) -/

private lemma single_mul_single_eq_zero {K : Type*} [Field K] {m : ℕ}
    {i j : Fin m} (hij : i ≠ j) :
    Matrix.single i j (1 : K) * Matrix.single i j (1 : K) = 0 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkj : k = j
  · subst hkj; simp [Matrix.single, hij]
  · simp [Matrix.single, Ne.symm hkj]

private lemma trace_mul_single {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (M * Matrix.single i j (1 : K)).trace = M j i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp [Matrix.single]
    · intro k _ hki; simp [Matrix.single, Ne.symm hki]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · intro r _ hrj
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [Matrix.single, Ne.symm hrj]
  · intro hm; exact absurd (Finset.mem_univ j) hm

private lemma trace_single_mul {K : Type*} [Field K] {m : ℕ}
    (N : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (Matrix.single i j (1 : K) * N).trace = N j i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.single]
    · intro k _ hkj; simp [Matrix.single, Ne.symm hkj]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  · intro r _ hri
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [Matrix.single, Ne.symm hri]
  · intro hm; exact absurd (Finset.mem_univ i) hm

/-- Elementary transvection unit `1 + t • E_{i, j}` (`i ≠ j`) in `(Mat_m(K))ˣ`. -/
private def transvectionUnit {K : Type*} [Field K] {m : ℕ}
    (i j : Fin m) (hij : i ≠ j) (t : K) : (Matrix (Fin m) (Fin m) K)ˣ where
  val := 1 + t • Matrix.single i j 1
  inv := 1 - t • Matrix.single i j 1
  val_inv := by
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      single_mul_single_eq_zero hij, smul_zero, smul_zero, add_zero]
    abel
  inv_val := by
    rw [Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      single_mul_single_eq_zero hij, smul_zero, smul_zero, sub_zero]
    abel

/-- Scalar unit `u • 1` in `(Mat_m(K))ˣ`. -/
private def scalarMatUnit {K : Type*} [Field K] {m : ℕ} (u : Kˣ) :
    (Matrix (Fin m) (Fin m) K)ˣ where
  val := (u : K) • (1 : Matrix (Fin m) (Fin m) K)
  inv := ((u⁻¹ : Kˣ) : K) • (1 : Matrix (Fin m) (Fin m) K)
  val_inv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Units.mul_inv, one_smul]
  inv_val := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Units.inv_mul, one_smul]

/-- Single-entry diagonal unit (`u` at `(i, i)`, `1` elsewhere) in `(Mat_m(K))ˣ`. -/
private def diagSingleUnit {K : Type*} [Field K] {m : ℕ} (i : Fin m) (u : Kˣ) :
    (Matrix (Fin m) (Fin m) K)ˣ where
  val := Matrix.diagonal fun r => if r = i then (u : K) else 1
  inv := Matrix.diagonal fun r => if r = i then ((u⁻¹ : Kˣ) : K) else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext r s
    by_cases hrs : r = s
    · subst hrs
      by_cases hri : r = i <;> simp [hri]
    · simp [Matrix.diagonal, hrs]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext r s
    by_cases hrs : r = s
    · subst hrs
      by_cases hri : r = i <;> simp [hri]
    · simp [Matrix.diagonal, hrs]

/-- Permutation matrix unit `P_σ` (`(P_σ) r s = 1` iff `r = σ s`) in `(Mat_m(K))ˣ`. -/
private def permMatUnit {K : Type*} [Field K] {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (Matrix (Fin m) (Fin m) K)ˣ where
  val := Matrix.of fun r s => if r = σ s then 1 else 0
  inv := Matrix.of fun r s => if r = σ⁻¹ s then 1 else 0
  val_inv := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ⁻¹ s)]
    · by_cases hrs : r = s <;> simp [hrs]
    · intro k _ hk
      have hk' : k ≠ σ.symm s := hk
      simp [hk']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  inv_val := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ s)]
    · by_cases hrs : r = s
      · subst hrs; simp
      · simp [hrs]
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **`[ADVANCE B1.2]` Every Codimension-`1` Hyperplane Hits Every Invertible Matrix Except `(m=2, |K|=2)`:**
For EVERY field `K` (finite or infinite) and EVERY `m ≥ 2` satisfying
`3 ≤ m ∨ ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1`, every codimension-`1` hyperplane
`⟨U, X⟩ + ⟨V, Y⟩ = c` (`(U, V) ≠ (0, 0)`) hits every invertible `T ∈ GL_m(K)` under `X * Yᵀ`. -/
theorem matmul_codim1_hits_invertible {K : Type*} [Field K] {m : ℕ}
    (hm : 2 ≤ m)
    (hcase : 3 ≤ m ∨ ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1)
    (T : Matrix (Fin m) (Fin m) K) (hT : IsUnit T.det)
    (U V : Matrix (Fin m) (Fin m) K) (hUV : (U, V) ≠ 0) (c : K) :
    ∃ X Y : Matrix (Fin m) (Fin m) K,
      X * Yᵀ = T ∧ matDotGen U X + matDotGen V Y = c := by
  classical
  let A : Matrix (Fin m) (Fin m) K := Uᵀ
  let B : Matrix (Fin m) (Fin m) K := T * V
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨hA0, hB0⟩
    have hU0 : U = 0 := by
      have : Uᵀᵀ = (0 : Matrix (Fin m) (Fin m) K)ᵀ := congrArg Matrix.transpose hA0
      simpa using this
    have hV0 : V = 0 := by
      let Tinv : Matrix (Fin m) (Fin m) K := T⁻¹
      have hmul : Tinv * T = 1 := Matrix.nonsing_inv_mul T hT
      calc V = (Tinv * T) * V := by rw [hmul, Matrix.one_mul]
        _ = Tinv * (T * V) := by rw [Matrix.mul_assoc]
        _ = 0 := by
            have hTV : T * V = 0 := hB0
            rw [hTV, Matrix.mul_zero]
    exact hUV (Prod.ext hU0 hV0)
  let f : (Matrix (Fin m) (Fin m) K)ˣ → K := fun g => (A * g.1).trace + ((g⁻¹).1 * B).trace
  have hunit_sol : ∀ g : (Matrix (Fin m) (Fin m) K)ˣ, f g = c →
      ∃ X Y : Matrix (Fin m) (Fin m) K, X * Yᵀ = T ∧ matDotGen U X + matDotGen V Y = c := by
    intro g hg
    refine ⟨g.1, Tᵀ * (g⁻¹).1ᵀ, ?_, ?_⟩
    · calc g.1 * (Tᵀ * (g⁻¹).1ᵀ)ᵀ
          = g.1 * ((g⁻¹).1 * T) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
        _ = (g.1 * (g⁻¹).1) * T := by rw [Matrix.mul_assoc]
        _ = T := by rw [Units.mul_inv, Matrix.one_mul]
    · have h1 : matDotGen U g.1 = (A * g.1).trace := matDotGen_eq_trace_transpose_mul U g.1
      have h2 : matDotGen V (Tᵀ * (g⁻¹).1ᵀ) = ((g⁻¹).1 * B).trace := by
        rw [matDotGen_eq_trace_transpose_mul]
        calc (Vᵀ * (Tᵀ * (g⁻¹).1ᵀ)).trace
            = ((Vᵀ * (Tᵀ * (g⁻¹).1ᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
          _ = (((g⁻¹).1 * T) * V).trace := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                Matrix.transpose_transpose, Matrix.transpose_transpose]
          _ = ((g⁻¹).1 * B).trace := by rw [Matrix.mul_assoc]
      rw [h1, h2]; exact hg
  -- Suppose for contradiction `f` misses `c` on all of `GL_m(K)`.
  by_contra hmiss
  have hf_ne : ∀ g : (Matrix (Fin m) (Fin m) K)ˣ, f g ≠ c :=
    fun g hg => hmiss (hunit_sol g hg)
  -- Key transvection equation: `∀ g, ∀ i ≠ j, (A * g.1) i j = ((g⁻¹).1 * B) i j`!
  have hoff : ∀ (g : (Matrix (Fin m) (Fin m) K)ˣ) (i j : Fin m), i ≠ j →
      (A * g.1) i j = ((g⁻¹).1 * B) i j := by
    intro g i j hij
    by_contra hne
    have hdiff_ne : (A * g.1) i j - ((g⁻¹).1 * B) i j ≠ 0 := sub_ne_zero.mpr hne
    let t : K := ((A * g.1) i j - ((g⁻¹).1 * B) i j)⁻¹ * (c - f g)
    let g' : (Matrix (Fin m) (Fin m) K)ˣ := g * transvectionUnit j i (Ne.symm hij) t
    have hfg' : f g' = c := by
      have hg'1 : g'.1 = g.1 + t • (g.1 * Matrix.single j i 1) := by
        change g.1 * (1 + t • Matrix.single j i 1) = _
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
      have hg'inv : (g'⁻¹).1 = (g⁻¹).1 - t • (Matrix.single j i 1 * (g⁻¹).1) := by
        change (1 - t • Matrix.single j i 1) * (g⁻¹).1 = _
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      have htr1 : (A * g'.1).trace = (A * g.1).trace + t * (A * g.1) i j := by
        rw [hg'1, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul, ← Matrix.mul_assoc, trace_mul_single]
      have htr2 : ((g'⁻¹).1 * B).trace = ((g⁻¹).1 * B).trace - t * ((g⁻¹).1 * B) i j := by
        rw [hg'inv, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul, Matrix.mul_assoc, trace_single_mul]
      dsimp only [f]
      rw [htr1, htr2]
      have halg : (A * g.1).trace + t * (A * g.1) i j + (((g⁻¹).1 * B).trace - t * ((g⁻¹).1 * B) i j) =
          f g + t * ((A * g.1) i j - ((g⁻¹).1 * B) i j) := by dsimp only [f]; ring
      rw [halg]
      dsimp only [t]
      field_simp [hdiff_ne]
      ring
    exact hf_ne g' hfg'
  -- Setting `g = 1`: `A i j = B i j` for all `i ≠ j`!
  have hAB_off : ∀ i j : Fin m, i ≠ j → A i j = B i j := by
    intro i j hij
    have h := hoff 1 i j hij
    simpa using h
  -- Helper: once `A` and `B` are diagonal, transvection `1 + E_{i,j}` gives `A i i = - B j j`!
  have hdiag_neg :
      (∀ i j : Fin m, i ≠ j → A i j = 0) →
      (∀ i j : Fin m, i ≠ j → B i j = 0) →
      ∀ i j : Fin m, i ≠ j → A i i = -B j j := by
    intro hAdiag hBdiag i j hij
    let g : (Matrix (Fin m) (Fin m) K)ˣ := transvectionUnit i j hij 1
    have h := hoff g i j hij
    have hL : (A * g.1) i j = A i i := by
      simp only [Matrix.mul_apply, g, transvectionUnit, Matrix.add_apply, Matrix.one_apply,
        one_smul, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · simp [hij]
      · intro k _ hki; simp [hAdiag i k (Ne.symm hki)]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hR : ((g⁻¹).1 * B) i j = -B j j := by
      simp only [Matrix.mul_apply, g, transvectionUnit, one_smul, Matrix.single]
      rw [Finset.sum_eq_single j]
      · simp [hij]
      · intro k _ hkj; simp [hBdiag k j hkj]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [hL, hR] at h; exact h
  -- Helper to derive `False` from `A = 0 ∧ B = 0`.
  have hcontra : (∀ i j, A i j = 0) → (∀ i j, B i j = 0) → False := by
    intro hA0 hB0
    rcases hAB with hAne | hBne
    · exact hAne (Matrix.ext hA0)
    · exact hBne (Matrix.ext hB0)
  -- Helper: every `i : Fin m` has some `j ≠ i` (since `2 ≤ m`).
  have hex_ne : ∀ i : Fin m, ∃ j : Fin m, i ≠ j := by
    intro i
    by_cases hi0 : i.1 = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have := congrArg Fin.val h; dsimp at this; omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have := congrArg Fin.val h; dsimp at this; omega
  -- Split into the three exhaustive cases!
  rcases hcase with hm3 | ⟨lam, hlam0, hlam1⟩
  · -- **Case 3 (`3 ≤ m`, covers `K = 𝔽₂` and every field for `m ≥ 3`):**
    have hex_third : ∀ j k : Fin m, j ≠ k → ∃ i : Fin m, i ≠ j ∧ i ≠ k := by
      intro j k hjk
      have hcard : (Finset.univ.erase j |>.erase k).card ≥ 1 := by
        have h1 : (Finset.univ.erase j).card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        have hk_mem : k ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
        rw [Finset.card_erase_of_mem hk_mem, h1]; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase j).erase k).card)
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      exact ⟨i, hi.2.1, hi.1⟩
    have hBdiag : ∀ j k : Fin m, j ≠ k → B j k = 0 := by
      intro j k hjk
      obtain ⟨i, hij, hik⟩ := hex_third j k hjk
      let g : (Matrix (Fin m) (Fin m) K)ˣ := transvectionUnit i j hij 1
      have h := hoff g i k hik
      have hL : (A * g.1) i k = A i k := by
        simp only [Matrix.mul_apply, g, transvectionUnit, Matrix.add_apply, Matrix.one_apply,
          one_smul, Matrix.single, Matrix.of_apply]
        rw [Finset.sum_eq_single k]
        · simp [hik]
        · intro r _ hrk
          have h1 : (if r = k then (1 : K) else 0) = 0 := by simp [hrk]
          have h2 : (if i = r ∧ j = k then (1 : K) else 0) = 0 := by simp [hjk]
          rw [h1, h2, add_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      have hR : ((g⁻¹).1 * B) i k = B i k - B j k := by
        change (((1 : Matrix (Fin m) (Fin m) K) - (1 : K) • Matrix.single i j (1 : K)) * B) i k = B i k - B j k
        rw [one_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
        congr 1
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [Matrix.single]
        · intro r _ hrj; simp [Matrix.single, hrj.symm]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      rw [hL, hR, hAB_off i k hik] at h
      have : B j k = B i k - (B i k - B j k) := by ring
      rw [this, ← h, sub_self]
    have hAdiag : ∀ j k : Fin m, j ≠ k → A j k = 0 := fun j k hjk =>
      (hAB_off j k hjk).trans (hBdiag j k hjk)
    -- Now use 3-cycle `σ = swap j k * swap i j` (`j ↦ i ↦ k ↦ j`) to kill `A i i` and `B i i`!
    have hdiag0 : ∀ i : Fin m, A i i = 0 ∧ B i i = 0 := by
      intro i
      obtain ⟨j, hij⟩ := hex_ne i
      obtain ⟨k, hki, hkj⟩ := hex_third i j hij
      let σ : Equiv.Perm (Fin m) := Equiv.swap j k * Equiv.swap i j
      have hσj : σ j = i := by
        change Equiv.swap j k (Equiv.swap i j j) = i
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij (Ne.symm hki)]
      have hσi : σ i = k := by
        change Equiv.swap j k (Equiv.swap i j i) = k
        rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
      have hσk : σ k = j := by
        change Equiv.swap j k (Equiv.swap i j k) = j
        rw [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_right]
      have hσinv_j : σ.symm j = k := σ.symm_apply_eq.mpr hσk.symm
      have hσinv_i : σ.symm i = j := σ.symm_apply_eq.mpr hσj.symm
      let g : (Matrix (Fin m) (Fin m) K)ˣ := permMatUnit σ
      have h1 := hoff g i j hij
      have hL1 : (A * g.1) i j = A i i := by
        simp only [Matrix.mul_apply, g, permMatUnit, Matrix.of_apply]
        rw [Finset.sum_eq_single i]
        · simp [hσj]
        · intro r _ hri; simp [hAdiag i r (Ne.symm hri)]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      have hR1 : ((g⁻¹).1 * B) i j = 0 := by
        simp only [Matrix.mul_apply, g, permMatUnit]
        rw [Finset.sum_eq_single j]
        · simp [hσinv_j, Ne.symm hki]
        · intro r _ hrj; simp [hBdiag r j hrj]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have hAii : A i i = 0 := by rw [hL1, hR1] at h1; exact h1
      have h2 := hoff g j i (Ne.symm hij)
      have hL2 : (A * g.1) j i = 0 := by
        simp only [Matrix.mul_apply, g, permMatUnit, Matrix.of_apply]
        rw [Finset.sum_eq_single j]
        · simp [hσi, Ne.symm hkj]
        · intro r _ hrj; simp [hAdiag j r (Ne.symm hrj)]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have hR2 : ((g⁻¹).1 * B) j i = B i i := by
        simp only [Matrix.mul_apply, g, permMatUnit]
        rw [Finset.sum_eq_single i]
        · simp [hσinv_i]
        · intro r _ hri; simp [hBdiag r i hri]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      have hBii : B i i = 0 := by rw [hL2, hR2] at h2; exact h2.symm
      exact ⟨hAii, hBii⟩
    exact hcontra
      (fun i j => if h : i = j then h ▸ (hdiag0 i).1 else hAdiag i j h)
      (fun i j => if h : i = j then h ▸ (hdiag0 i).2 else hBdiag i j h)
  · -- Remaining case: `∃ lam : K, lam ≠ 0 ∧ lam ≠ 1`. Split on `(2 : K) ≠ 0` vs `(2 : K) = 0`!
    by_cases h2 : (2 : K) ≠ 0
    · -- **Case 2 (`char K ≠ 2`, covers `|K| = 3` and every odd-char field!):**
      have hneg1_ne0 : (-1 : K) ≠ 0 := by simp
      let uNeg : Kˣ := Units.mk0 (-1 : K) hneg1_ne0
      have huNeg_inv' : ((uNeg⁻¹ : Kˣ) : K) = -1 := by
        have hmul : (uNeg : K) * ((uNeg⁻¹ : Kˣ) : K) = 1 := Units.mul_inv uNeg
        change (-1 : K) * ((uNeg⁻¹ : Kˣ) : K) = 1 at hmul
        calc ((uNeg⁻¹ : Kˣ) : K) = -((-1 : K) * ((uNeg⁻¹ : Kˣ) : K)) := by ring
          _ = -1 := by rw [hmul]
      have hAdiag : ∀ i j : Fin m, i ≠ j → A i j = 0 := by
        intro i j hij
        let g : (Matrix (Fin m) (Fin m) K)ˣ := diagSingleUnit i uNeg
        have h := hoff g i j hij
        have hL : (A * g.1) i j = A i j := by
          simp only [Matrix.mul_apply, g, diagSingleUnit, Matrix.diagonal]
          rw [Finset.sum_eq_single j]
          · simp [Ne.symm hij]
          · intro k _ hkj; simp [hkj]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        have hR : ((g⁻¹).1 * B) i j = -B i j := by
          simp only [Matrix.mul_apply, g, diagSingleUnit, Matrix.diagonal]
          rw [Finset.sum_eq_single i]
          · simp [huNeg_inv']
          · intro k _ hki; simp [Ne.symm hki]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        rw [hL, hR, ← hAB_off i j hij] at h
        have h2A : (2 : K) * A i j = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2A).resolve_left h2
      have hBdiag : ∀ i j : Fin m, i ≠ j → B i j = 0 := fun i j hij =>
        (hAB_off i j hij).symm.trans (hAdiag i j hij)
      have hdiag0 : ∀ i : Fin m, A i i = 0 ∧ B i i = 0 := by
        intro i
        obtain ⟨j, hij⟩ := hex_ne i
        have hneg := hdiag_neg hAdiag hBdiag i j hij
        let g1 : (Matrix (Fin m) (Fin m) K)ˣ := permMatUnit (Equiv.swap i j)
        have hswap := hoff g1 i j hij
        have hL : (A * g1.1) i j = A i i := by
          simp only [Matrix.mul_apply, g1, permMatUnit, Matrix.of_apply]
          rw [Finset.sum_eq_single i]
          · simp [Equiv.swap_apply_right]
          · intro r _ hri; simp [hAdiag i r (Ne.symm hri)]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        have hR : ((g1⁻¹).1 * B) i j = B j j := by
          simp only [Matrix.mul_apply, g1, permMatUnit]
          rw [Finset.sum_eq_single j]
          · simp [Equiv.swap_inv, Equiv.swap_apply_right]
          · intro r _ hrj; simp [hBdiag r j hrj]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        rw [hL, hR] at hswap
        have h2A : (2 : K) * A i i = 0 := by linear_combination hneg + hswap
        have hAii : A i i = 0 := (mul_eq_zero.mp h2A).resolve_left h2
        have hneg2 := hdiag_neg hAdiag hBdiag j i (Ne.symm hij)
        let g2 : (Matrix (Fin m) (Fin m) K)ˣ := permMatUnit (Equiv.swap j i)
        have hswap2 := hoff g2 j i (Ne.symm hij)
        have hL2 : (A * g2.1) j i = A j j := by
          simp only [Matrix.mul_apply, g2, permMatUnit, Matrix.of_apply]
          rw [Finset.sum_eq_single j]
          · simp [Equiv.swap_apply_right]
          · intro r _ hrj; simp [hAdiag j r (Ne.symm hrj)]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        have hR2 : ((g2⁻¹).1 * B) j i = B i i := by
          simp only [Matrix.mul_apply, g2, permMatUnit]
          rw [Finset.sum_eq_single i]
          · simp [Equiv.swap_inv, Equiv.swap_apply_right]
          · intro r _ hri; simp [hBdiag r i hri]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        rw [hL2, hR2] at hswap2
        have h2B : (2 : K) * B i i = 0 := by linear_combination hneg2 - hswap2
        exact ⟨hAii, (mul_eq_zero.mp h2B).resolve_left h2⟩
      exact hcontra
        (fun i j => if h : i = j then h ▸ (hdiag0 i).1 else hAdiag i j h)
        (fun i j => if h : i = j then h ▸ (hdiag0 i).2 else hBdiag i j h)
    · -- **Case 1 (`char K = 2`, `lam ≠ 0 ∧ lam ≠ 1`, so `lam² ≠ 1`!):**
      push Not at h2
      have hlam_sq : lam * lam ≠ 1 := by
        intro hsq
        have hfac : (lam - 1) * (lam - 1) = 0 := by
          calc (lam - 1) * (lam - 1) = lam * lam - 2 * lam + 1 := by ring
            _ = 1 - 0 * lam + 1 := by rw [hsq, h2]
            _ = 2 := by ring
            _ = 0 := h2
        exact hlam1 (sub_eq_zero.mp ((mul_self_eq_zero).mp hfac))
      let u : Kˣ := Units.mk0 lam hlam0
      have hAdiag : ∀ i j : Fin m, i ≠ j → A i j = 0 := by
        intro i j hij
        let g : (Matrix (Fin m) (Fin m) K)ˣ := scalarMatUnit u
        have h := hoff g i j hij
        have hL : (A * g.1) i j = lam * A i j := by
          change (A * (lam • (1 : Matrix (Fin m) (Fin m) K))) i j = _
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
        have hR : ((g⁻¹).1 * B) i j = lam⁻¹ * B i j := by
          change (((u⁻¹ : Kˣ) : K) • (1 : Matrix (Fin m) (Fin m) K) * B) i j = _
          rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
          rfl
        rw [hL, hR, ← hAB_off i j hij] at h
        have hmul : (lam * lam - 1) * A i j = 0 := by
          have h1 := congrArg (lam * ·) h
          have hinv : lam * (lam⁻¹ * A i j) = A i j := by
            rw [← mul_assoc, mul_inv_cancel₀ hlam0, one_mul]
          rw [hinv] at h1
          calc (lam * lam - 1) * A i j = lam * (lam * A i j) - A i j := by ring
            _ = A i j - A i j := by rw [h1]
            _ = 0 := sub_self _
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlam_sq)
      have hBdiag : ∀ i j : Fin m, i ≠ j → B i j = 0 := fun i j hij =>
        (hAB_off i j hij).symm.trans (hAdiag i j hij)
      have hdiag0 : ∀ i : Fin m, A i i = 0 ∧ B i i = 0 := by
        intro i
        obtain ⟨j, hij⟩ := hex_ne i
        have hneg := hdiag_neg hAdiag hBdiag i j hij
        let g1 : (Matrix (Fin m) (Fin m) K)ˣ := diagSingleUnit i u * transvectionUnit i j hij 1
        have hg := hoff g1 i j hij
        have hL : (A * g1.1) i j = lam * A i i := by
          change (A * ((diagSingleUnit (K := K) i u).1 * (transvectionUnit (K := K) i j hij 1).1)) i j = _
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single i]
          · simp only [Matrix.mul_apply, diagSingleUnit, transvectionUnit, Matrix.diagonal,
              Matrix.add_apply, Matrix.one_apply, one_smul, Matrix.single, Matrix.of_apply]
            rw [Finset.sum_eq_single i]
            · simp [u, hij]; ring
            · intro k _ hki; simp [Ne.symm hki]
            · intro hm; exact absurd (Finset.mem_univ i) hm
          · intro r _ hri; simp [hAdiag i r (Ne.symm hri)]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        have hR : ((g1⁻¹).1 * B) i j = -B j j := by
          change ((((transvectionUnit (K := K) i j hij 1)⁻¹).1 * ((diagSingleUnit (K := K) i u)⁻¹).1) * B) i j = _
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single j]
          · simp only [Matrix.mul_apply, diagSingleUnit, transvectionUnit, Matrix.diagonal,
              one_smul, Matrix.single]
            rw [Finset.sum_eq_single j]
            · simp [hij, Ne.symm hij]
            · intro k _ hkj; simp [hkj]
            · intro hm; exact absurd (Finset.mem_univ j) hm
          · intro r _ hrj; simp [hBdiag r j hrj]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        rw [hL, hR] at hg
        have hlamA : (lam - 1) * A i i = 0 := by linear_combination hg - hneg
        have hAii : A i i = 0 := (mul_eq_zero.mp hlamA).resolve_left (sub_ne_zero.mpr hlam1)
        have hneg2 := hdiag_neg hAdiag hBdiag j i (Ne.symm hij)
        let g2 : (Matrix (Fin m) (Fin m) K)ˣ := diagSingleUnit j u * transvectionUnit j i (Ne.symm hij) 1
        have hg2 := hoff g2 j i (Ne.symm hij)
        have hL2 : (A * g2.1) j i = lam * A j j := by
          change (A * ((diagSingleUnit (K := K) j u).1 * (transvectionUnit (K := K) j i (Ne.symm hij) 1).1)) j i = _
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single j]
          · simp only [Matrix.mul_apply, diagSingleUnit, transvectionUnit, Matrix.diagonal,
              Matrix.add_apply, Matrix.one_apply, one_smul, Matrix.single, Matrix.of_apply]
            rw [Finset.sum_eq_single j]
            · simp [u, Ne.symm hij]; ring
            · intro k _ hkj; simp [Ne.symm hkj]
            · intro hm; exact absurd (Finset.mem_univ j) hm
          · intro r _ hrj; simp [hAdiag j r (Ne.symm hrj)]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        have hR2 : ((g2⁻¹).1 * B) j i = -B i i := by
          change ((((transvectionUnit (K := K) j i (Ne.symm hij) 1)⁻¹).1 * ((diagSingleUnit (K := K) j u)⁻¹).1) * B) j i = _
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single i]
          · simp only [Matrix.mul_apply, diagSingleUnit, transvectionUnit, Matrix.diagonal,
              one_smul, Matrix.single]
            rw [Finset.sum_eq_single i]
            · simp [hij, Ne.symm hij]
            · intro k _ hki; simp [hki]
            · intro hm; exact absurd (Finset.mem_univ i) hm
          · intro r _ hri; simp [hBdiag r i hri]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        rw [hL2, hR2] at hg2
        have hAjj : A j j = 0 := by
          have hlamAj : (lam - 1) * A j j = 0 := by linear_combination hg2 - hneg2
          exact (mul_eq_zero.mp hlamAj).resolve_left (sub_ne_zero.mpr hlam1)
        have hBii : B i i = 0 := by linear_combination hneg2 - hAjj
        exact ⟨hAii, hBii⟩
      exact hcontra
        (fun i j => if h : i = j then h ▸ (hdiag0 i).1 else hAdiag i j h)
        (fun i j => if h : i = j then h ▸ (hdiag0 i).2 else hBdiag i j h)

/-! ### 2.3 Universal Codimension-`2` Avoiding Witness & Sole `(2, 2, 𝔽₂)` Codimension-`1` Wall -/

/-- **`[ADVANCE B1.3]` Universal Codimension-`2` Avoiding Witness (Every Field `K`, Every `m ≥ 2`):**
For EVERY field `K` and EVERY `m ≥ 2`, the codimension-`2` affine sheet
`{(X, Y) ∈ (K^{m×m})² | X (m-1) 0 = 1 ∧ Y (m-1) 0 = 1}` avoids `T = diag(1, …, 1, 0)` under `X * Yᵀ`,
proving that `minAvoidCodim(m, m, K) = 2` whenever `(m, |K|) ≠ (2, 2)` and `m ≥ 2`! -/
theorem matmul_square_codim2_avoiding_witness {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m) :
    ∃ (z₀ : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K)
      (W : Submodule K (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K))
      (T : Matrix (Fin m) (Fin m) K),
      finrank K W + 2 = 2 * m * m ∧
      ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T := by
  classical
  let iLast : Fin m := ⟨m - 1, by omega⟩
  let iZero : Fin m := ⟨0, by omega⟩
  let z₀ : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K :=
    (Matrix.single iLast iZero 1, Matrix.single iLast iZero 1)
  let φ : (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) →ₗ[K] (K × K) :=
    { toFun := fun p => (p.1 iLast iZero, p.2 iLast iZero)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W : Submodule K (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) := LinearMap.ker φ
  let T : Matrix (Fin m) (Fin m) K := Matrix.diagonal fun i => if i = iLast then 0 else 1
  have hφ_surj : Function.Surjective φ := fun ab =>
    ⟨(Matrix.single iLast iZero ab.1, Matrix.single iLast iZero ab.2),
      Prod.ext (by change Matrix.single iLast iZero ab.1 iLast iZero = ab.1; simp [Matrix.single])
        (by change Matrix.single iLast iZero ab.2 iLast iZero = ab.2; simp [Matrix.single])⟩
  have hW_dim : finrank K W + 2 = 2 * m * m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_matrix] at hrn
    simp only [Fintype.card_fin, Module.finrank_self, mul_one] at hrn
    have h2m : m * m + m * m = 2 * m * m := by ring
    change 1 + 1 + finrank K W = m * m + m * m at hrn
    omega
  refine ⟨z₀, W, T, hW_dim, fun w hw hEq => ?_⟩
  set X : Matrix (Fin m) (Fin m) K := (z₀ + w).1
  set Y : Matrix (Fin m) (Fin m) K := (z₀ + w).2
  have hwX : w.1 iLast iZero = 0 := congrArg Prod.fst hw
  have hwY : w.2 iLast iZero = 0 := congrArg Prod.snd hw
  have hX1 : X iLast iZero = 1 := by
    change z₀.1 iLast iZero + w.1 iLast iZero = 1
    simp [z₀, Matrix.single, hwX]
  have hY1 : Y iLast iZero = 1 := by
    change z₀.2 iLast iZero + w.2 iLast iZero = 1
    simp [z₀, Matrix.single, hwY]
  -- Show `Xᵀ *ᵥ c = 0 → c = 0`, hence `X` is nonsingular!
  have hXtr_inj : Function.Injective Xᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hcomb : ∀ k : Fin m, ∑ i : Fin m, c i * X i k = 0 := fun k => by
      have hk := congrFun hc k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply] at hk
      simpa [mul_comm] using hk
    have hcj : ∀ j : Fin m, j ≠ iLast → c j = 0 := by
      intro j hj
      have hdot : ∑ k : Fin m, (∑ i : Fin m, c i * X i k) * Y j k = 0 := by
        simp [hcomb]
      have hswap :
          (∑ k : Fin m, (∑ i : Fin m, c i * X i k) * Y j k) =
          ∑ i : Fin m, c i * (X * Yᵀ) i j := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by simp [mul_assoc]
      rw [hswap, hEq] at hdot
      rw [Finset.sum_eq_single j] at hdot
      · simp [T, Matrix.diagonal, hj] at hdot; exact hdot
      · intro i _ hij; simp [T, Matrix.diagonal, hij]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have hcLast : c iLast = 0 := by
      have h0 := hcomb iZero
      rw [Finset.sum_eq_single iLast] at h0
      · rw [hX1, mul_one] at h0; exact h0
      · intro i _ hi; rw [hcj i hi, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ iLast) hm
    funext i
    by_cases hi : i = iLast
    · subst hi; exact hcLast
    · exact hcj i hi
  have hXdet : IsUnit X.det := by
    have htr_det : Xᵀ.det ≠ 0 := by
      intro h0
      obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hc0' : Xᵀ.mulVecLin c = Xᵀ.mulVecLin 0 := by rw [map_zero]; exact hc0
      exact hc_ne (hXtr_inj hc0')
    rw [Matrix.det_transpose] at htr_det
    exact isUnit_iff_ne_zero.mpr htr_det
  -- Now `X *ᵥ (Y iLast) = 0` contradicts `Y iLast iZero = 1`!
  have hXYlast : X *ᵥ (Y iLast) = 0 := by
    funext i
    have h1 := congrFun (congrFun hEq i) iLast
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T, Matrix.diagonal] at h1
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [h1]; by_cases hi : i = iLast <;> simp [hi]
  have hYlast0 : Y iLast = 0 := by
    have hinv := Matrix.nonsing_inv_mul X hXdet
    calc Y iLast = (1 : Matrix (Fin m) (Fin m) K) *ᵥ Y iLast := (Matrix.one_mulVec _).symm
      _ = (X⁻¹ * X) *ᵥ Y iLast := by rw [hinv]
      _ = X⁻¹ *ᵥ (X *ᵥ Y iLast) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hXYlast, Matrix.mulVec_zero]
  have h01 : (1 : K) = 0 := hY1.symm.trans (congrFun hYlast0 iZero)
  exact one_ne_zero h01

/-- **`[WALL B1]` Sole `m ≥ 2` Codimension-`1` Avoiding Hyperplane (`m = b = 2, K = 𝔽₂`):**
Over `𝔽₂` at `m = b = 2`, the codimension-`1` hyperplane `{X 0 1 + Y 0 0 = 1}` misses the
swap matrix `!![0, 1; 1, 0]` because `det X = 1` forces `Y 0 0 = X 0 1` identically on that fiber. -/
theorem matmul_f2_m2_b2_adjugate_hyperplane_wall :
    ∃ (z₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2))
      (W : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)))
      (T : Matrix (Fin 2) (Fin 2) (ZMod 2)),
      finrank (ZMod 2) W + 1 = 2 * 2 * 2 ∧
      ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T := by
  let φ : (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun p => p.1 0 1 + p.2 0 0
      map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply]; ring
      map_smul' := fun _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let z₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    (Matrix.single 0 1 1, 0)
  let T : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]
  have hφ_surj : Function.Surjective φ := fun c =>
    ⟨(Matrix.single 0 1 c, 0), by simp [φ, Matrix.single]⟩
  have hW_dim : finrank (ZMod 2) (LinearMap.ker φ) + 1 = 2 * 2 * 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_prod, Module.finrank_matrix] at hrn
    simp only [Fintype.card_fin, Module.finrank_self, mul_one] at hrn; omega
  refine ⟨z₀, LinearMap.ker φ, T, hW_dim, fun w hw hEq => ?_⟩
  set X : Matrix (Fin 2) (Fin 2) (ZMod 2) := (z₀ + w).1
  set Y : Matrix (Fin 2) (Fin 2) (ZMod 2) := (z₀ + w).2
  have hsum1 : X 0 1 + Y 0 0 = 1 := by
    have hw0 : w.1 0 1 + w.2 0 0 = 0 := hw
    change (z₀.1 0 1 + w.1 0 1) + (z₀.2 0 0 + w.2 0 0) = 1
    have hz1 : z₀.1 0 1 = 1 := by simp [z₀, Matrix.single]
    have hz2 : z₀.2 0 0 = 0 := rfl
    rw [hz1, hz2]; linear_combination hw0
  have hdet : X.det * Y.det = 1 := by
    have hd := congrArg Matrix.det hEq
    rw [Matrix.det_mul, Matrix.det_transpose] at hd
    have hTd : T.det = 1 := by decide
    rwa [hTd] at hd
  have hXdet : X.det = 1 := by
    have hne : X.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) X.det with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hXdet_exp : X 0 0 * X 1 1 + X 0 1 * X 1 0 = 1 := by
    rw [Matrix.det_fin_two] at hXdet
    have hneg : ∀ a : ZMod 2, -a = a := fun a => by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl <;> decide
    simpa [sub_eq_add_neg, hneg] using hXdet
  have h00 : X 0 0 * Y 0 0 + X 0 1 * Y 0 1 = 0 := by
    have h := congrFun (congrFun hEq 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, T] using h
  have h10 : X 1 0 * Y 0 0 + X 1 1 * Y 0 1 = 1 := by
    have h := congrFun (congrFun hEq 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, T] using h
  have h01_eq : X 0 1 * Y 0 1 = X 0 0 * Y 0 0 := by
    calc X 0 1 * Y 0 1 = (X 0 0 * Y 0 0 + X 0 1 * Y 0 1) + X 0 0 * Y 0 0 := by
          have : X 0 0 * Y 0 0 + X 0 0 * Y 0 0 = 0 := zmod2_add_self _
          linear_combination -this
      _ = X 0 0 * Y 0 0 := by rw [h00, zero_add]
  have heq : X 0 1 = Y 0 0 := by
    calc X 0 1 = X 0 1 * (X 1 0 * Y 0 0 + X 1 1 * Y 0 1) := by rw [h10, mul_one]
      _ = X 0 1 * X 1 0 * Y 0 0 + X 1 1 * (X 0 1 * Y 0 1) := by ring
      _ = (X 0 0 * X 1 1 + X 0 1 * X 1 0) * Y 0 0 := by rw [h01_eq]; ring
      _ = Y 0 0 := by rw [hXdet_exp, one_mul]
  rw [heq, zmod2_add_self] at hsum1
  exact zero_ne_one hsum1

/-! ### 2.4 Universal Row-Rank Lemma & Semi-Coupled `b - m + 1` Surjectivity Upgrade (Every Field `K`) -/

/-- **Unified Full-Row-Rank Affine Sheet Lemma (Every Field `K`):**
In `Matrix (Fin m) (Fin b) K` (`m ≤ b`), ANY affine sheet `z₀ + U` whose codimension satisfies
`codim U ≤ b - m` (all `m ≤ b`) OR `2 ≤ m ∧ codim U ≤ b - m + 1` contains a matrix `z₀ + u`
(`u ∈ U`) with linearly independent rows! -/
theorem affine_sheet_contains_full_row_rank_gen {K : Type*} [Field K] {m b : ℕ}
    (hmb : m ≤ b)
    (z₀ : Matrix (Fin m) (Fin b) K)
    (U : Submodule K (Matrix (Fin m) (Fin b) K))
    (hU : m * b - finrank K U ≤ b - m ∨ (2 ≤ m ∧ m * b - finrank K U ≤ b - m + 1)) :
    ∃ u ∈ U, LinearIndependent K (fun i : Fin m => (z₀ + u) i) := by
  classical
  have hdimMat : finrank K (Matrix (Fin m) (Fin b) K) = m * b := by
    rw [Module.finrank_matrix]; simp
  have hdimVec : finrank K (Fin b → K) = b := by simp
  -- Row filtration `F r = {A ∈ U | ∀ i < r, A i = 0}` and pivot row spaces `S i`.
  let F : ℕ → Submodule K (Matrix (Fin m) (Fin b) K) := fun r =>
    { carrier := { A | A ∈ U ∧ ∀ i : Fin m, i.1 < r → A i = 0 }
      zero_mem' := ⟨U.zero_mem, fun _ _ => rfl⟩
      add_mem' := fun {A₁ A₂} h₁ h₂ => ⟨U.add_mem h₁.1 h₂.1, fun i hi => by
        change A₁ i + A₂ i = 0; rw [h₁.2 i hi, h₂.2 i hi, add_zero]⟩
      smul_mem' := fun c {A} hA => ⟨U.smul_mem c hA.1, fun i hi => by
        change c • A i = 0; rw [hA.2 i hi, smul_zero]⟩ }
  let rowEv : ∀ i : Fin m, F i.1 →ₗ[K] (Fin b → K) := fun i =>
    { toFun := fun A => A.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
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
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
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
        have hnot : ir ∉ Finset.univ.filter (fun j : Fin m => j.1 < r) := by
          simp [ir]
        rw [hfilt, Finset.sum_insert hnot]
        have hst : finrank K (S ir) + finrank K (F (r + 1)) = finrank K (F r) := hstep ir
        have hih := ih (by omega)
        omega
    have hm_all := htel m (le_refl m)
    have hfilt_all : Finset.univ.filter (fun j : Fin m => j.1 < m) = Finset.univ := by
      ext j; simp
    rw [hfilt_all, hFm, finrank_bot, add_zero] at hm_all
    exact hm_all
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
  -- Helper: if `A ∈ U` has rows `0..r-1` independent with span `L`, and `¬ (S r ≤ L)`,
  -- we can extend to rows `0..r` independent without changing rows `< r`!
  have hextend : ∀ (r : Fin m) (u : Matrix (Fin m) (Fin b) K), u ∈ U →
      ¬ (S r ≤ Submodule.span K (Set.range fun j : Fin r.1 => (z₀ + u) ⟨j.1, by omega⟩)) →
      ∃ u' ∈ U, (∀ j : Fin m, j.1 < r.1 → (z₀ + u') j = (z₀ + u) j) ∧
        (z₀ + u') r ∉ Submodule.span K (Set.range fun j : Fin r.1 => (z₀ + u') ⟨j.1, by omega⟩) := by
    intro r u hu hnotle
    let L := Submodule.span K (Set.range fun j : Fin r.1 => (z₀ + u) ⟨j.1, by omega⟩)
    have hex_s : ∃ s ∈ S r, (z₀ + u) r + s ∉ L := by
      by_contra hall; push Not at hall
      have hv0 : (z₀ + u) r ∈ L := by simpa using hall 0 (S r).zero_mem
      apply hnotle
      intro s hs
      have hsum := hall s hs
      have := L.sub_mem hsum hv0
      simpa using this
    obtain ⟨s, ⟨⟨a, ha⟩, rfl⟩, hnotin⟩ := hex_s
    refine ⟨u + a, U.add_mem hu ha.1, fun j hj => ?_, ?_⟩
    · change z₀ j + (u j + a j) = z₀ j + u j
      rw [ha.2 j hj, add_zero]
    · have hrow_eq : ∀ j : Fin r.1, (z₀ + (u + a)) ⟨j.1, by omega⟩ = (z₀ + u) ⟨j.1, by omega⟩ := fun j => by
        change z₀ ⟨j.1, _⟩ + (u ⟨j.1, _⟩ + a ⟨j.1, _⟩) = z₀ ⟨j.1, _⟩ + u ⟨j.1, _⟩
        rw [ha.2 ⟨j.1, _⟩ j.isLt, add_zero]
      have hL_eq :
          Submodule.span K (Set.range fun j : Fin r.1 => (z₀ + (u + a)) ⟨j.1, by omega⟩) = L := by
        congr 1; ext v; simp only [Set.mem_range, hrow_eq]
      rw [hL_eq]
      have hnotin' : z₀ r + (u r + a r) ∉ L := by
        have heq : z₀ r + (u r + a r) = (z₀ + u) r + a r := by
          funext t; change z₀ r t + (u r t + a r t) = (z₀ r t + u r t) + a r t; ring
        rw [heq]; exact hnotin
      exact hnotin'
  -- Helper: prefix non-membership `∀ i < r, row i ∉ span {row j | j < i}` implies `LinearIndependent`!
  have hlin_of_prefix : ∀ (X : Matrix (Fin m) (Fin b) K),
      (∀ i : Fin m, X i ∉ Submodule.span K (Set.range fun j : Fin i.1 => X ⟨j.1, by omega⟩)) →
      LinearIndependent K (fun i : Fin m => X i) := by
    intro X hpref
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hex : ∃ i : Fin m, c i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne hall
    -- Pick the LARGEST `i` with `c i ≠ 0`!
    let Ssupp : Finset (Fin m) := Finset.univ.filter (fun i => c i ≠ 0)
    have hneS : Ssupp.Nonempty := by
      obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let imax : Fin m := Ssupp.max' hneS
    have himax_mem : imax ∈ Ssupp := Finset.max'_mem Ssupp hneS
    have hc_max : c imax ≠ 0 := (Finset.mem_filter.mp himax_mem).2
    have hzero_gt : ∀ j : Fin m, imax.1 < j.1 → c j = 0 := by
      intro j hj
      by_contra hcj
      have hjmem : j ∈ Ssupp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
      have hle : j ≤ imax := Finset.le_max' Ssupp j hjmem
      have : j.1 ≤ imax.1 := hle
      omega
    -- Express `X imax` as a linear combination of `X j` (`j < imax`)!
    have hsplit : c imax • X imax +
        ∑ j : Fin imax.1, c ⟨j.1, by omega⟩ • X ⟨j.1, by omega⟩ = 0 := by
      rw [← hc]
      have hfilt : ∑ j : Fin m, c j • X j =
          c imax • X imax + ∑ j ∈ Finset.univ.filter (fun r : Fin m => r.1 < imax.1), c j • X j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ imax)]
        congr 1
        refine (Finset.sum_subset (fun r hr => ?_) (fun r hr hnot => ?_)).symm
        · rw [Finset.mem_filter] at hr
          exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt hr.2, Finset.mem_univ r⟩
        · rw [Finset.mem_erase] at hr
          have hnotlt : ¬ (r.1 < imax.1) := fun hlt =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩)
          have hne' : r.1 ≠ imax.1 := fun h => hr.1 (Fin.ext h)
          have hgt : imax.1 < r.1 := by omega
          rw [hzero_gt r hgt, zero_smul]
      rw [hfilt]
      congr 1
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
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨j, rfl⟩
    exact hpref imax hXin
  -- Helper: `finrank K (span (range (f : Fin r → V))) ≤ r`!
  have hspan_le : ∀ (r : ℕ) (f : Fin r → (Fin b → K)),
      finrank K (Submodule.span K (Set.range f)) ≤ r := by
    intro r f
    have h1 := finrank_span_le_card (R := K) (Set.range f)
    have h2 : (Set.range f).toFinset.card ≤ r := by
      calc (Set.range f).toFinset.card = (Finset.univ.image f).card := by
            congr 1; ext v; simp
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = r := by simp
    exact le_trans (by simpa [Set.toFinset_card] using h1) h2
  -- Now split on whether `∀ i : Fin m, i.1 < finrank K (S i)`!
  by_cases hA : ∀ i : Fin m, i.1 < finrank K (S i)
  · -- **Case A (`∀ i, i < finrank (S i)`):** greedy row selection works directly!
    have hex : ∀ r ≤ m, ∃ u ∈ U, ∀ i : Fin m, i.1 < r →
        (z₀ + u) i ∉ Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + u) ⟨j.1, by omega⟩) := by
      intro r
      induction r with
      | zero => intro _; exact ⟨0, U.zero_mem, fun _ hi => by omega⟩
      | succ r ih =>
        intro hr
        obtain ⟨u, hu, hprev⟩ := ih (by omega)
        let ir : Fin m := ⟨r, by omega⟩
        have hnotle : ¬ (S ir ≤ Submodule.span K (Set.range fun j : Fin ir.1 => (z₀ + u) ⟨j.1, by omega⟩)) := by
          intro hle
          have hd1 := Submodule.finrank_mono hle
          have hd2 := hspan_le ir.1 (fun j : Fin ir.1 => (z₀ + u) ⟨j.1, by omega⟩)
          have hd3 := hA ir
          omega
        obtain ⟨u', hu', hkeep, hnew⟩ := hextend ir u hu hnotle
        refine ⟨u', hu', fun i hi => ?_⟩
        by_cases hilt : i.1 < r
        · have hrow : (z₀ + u') i = (z₀ + u) i := hkeep i hilt
          have hsp : Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + u') ⟨j.1, by omega⟩) =
              Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + u) ⟨j.1, by omega⟩) := by
            congr 1; ext v; simp only [Set.mem_range]
            constructor
            · rintro ⟨j, rfl⟩; exact ⟨j, (hkeep ⟨j.1, by omega⟩ (lt_trans j.isLt hilt)).symm⟩
            · rintro ⟨j, rfl⟩; exact ⟨j, hkeep ⟨j.1, by omega⟩ (lt_trans j.isLt hilt)⟩
          rw [hrow, hsp]; exact hprev i hilt
        · have hir : i = ir := Fin.ext (by dsimp only [ir]; omega)
          subst hir; exact hnew
    obtain ⟨u, hu, hall⟩ := hex m (le_refl m)
    exact ⟨u, hu, hlin_of_prefix (z₀ + u) (fun i => hall i i.isLt)⟩
  · -- **Case B (`∃ i₀, finrank (S i₀) ≤ i₀.1`):** forces `2 ≤ m`, `i₀ = m - 1`, `S j = ⊤` for `j < m - 1`!
    push Not at hA
    obtain ⟨i₀, hi₀⟩ := hA
    have hci₀ : b - m + 1 ≤ b - finrank K (S i₀) := by omega
    have hsingle_le : b - finrank K (S i₀) ≤ m * b - finrank K U := by
      rw [← hsum_codim]
      exact Finset.single_le_sum (f := fun i : Fin m => b - finrank K (S i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    have hm2 : 2 ≤ m ∧ m * b - finrank K U ≤ b - m + 1 := by
      rcases hU with hle | h2
      · omega
      · exact h2
    have hi₀_last : i₀.1 = m - 1 := by omega
    have hSi₀_dim : finrank K (S i₀) = m - 1 := by omega
    have hSother_dim : ∀ j : Fin m, j ≠ i₀ → finrank K (S j) = b := by
      intro j hji
      have hpair : (b - finrank K (S j)) + (b - finrank K (S i₀)) ≤ m * b - finrank K U := by
        rw [← hsum_codim]
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := {j, i₀}) (t := Finset.univ)
          (f := fun i : Fin m => b - finrank K (S i)) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hji] at hsub
        exact hsub
      have := hSi_le j
      omega
    have hSother_top : ∀ j : Fin m, j ≠ i₀ → S j = ⊤ := fun j hji =>
      Submodule.eq_top_of_finrank_eq (by rw [hdimVec, hSother_dim j hji])
    -- Pick `vstar ∉ S i₀` (exists since `finrank (S i₀) = m - 1 < b`).
    have hSi₀_ne_top : S i₀ ≠ ⊤ := by
      intro htop
      have : finrank K (S i₀) = b := by rw [htop, finrank_top, hdimVec]
      omega
    obtain ⟨vstar, hvstar_not⟩ : ∃ vstar : Fin b → K, vstar ∉ S i₀ := by
      by_contra hall; push Not at hall
      exact hSi₀_ne_top (eq_top_iff.mpr fun v _ => hall v)
    have hvstar_ne0 : vstar ≠ 0 := fun h => hvstar_not (h ▸ (S i₀).zero_mem)
    -- Step B1: Set row `0` equal to `vstar` using `S 0 = ⊤`!
    let iZero : Fin m := ⟨0, by omega⟩
    have hiZero_ne : iZero ≠ i₀ := Fin.ne_of_lt (by change 0 < i₀.1; omega)
    have hv_mem : vstar - z₀ iZero ∈ S iZero := by rw [hSother_top iZero hiZero_ne]; trivial
    obtain ⟨⟨u₀, hu₀⟩, hu₀_row⟩ := hv_mem
    have hrow0 : (z₀ + u₀) iZero = vstar := by
      change z₀ iZero + u₀ iZero = vstar
      have : u₀ iZero = vstar - z₀ iZero := hu₀_row
      rw [this]; abel
    -- Step B2: Greedily pick rows `1 .. m - 2` (keeping row `0 = vstar`)!
    have hex_mid : ∀ r : ℕ, 1 ≤ r → r ≤ m - 1 →
        ∃ u ∈ U, (z₀ + u) iZero = vstar ∧
          ∀ i : Fin m, i.1 < r →
            (z₀ + u) i ∉ Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + u) ⟨j.1, by omega⟩) := by
      intro r hr1 hrm
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0
          refine ⟨u₀, hu₀.1, hrow0, fun i hi => ?_⟩
          have hi0 : i = iZero := Fin.ext (by change i.1 = 0; omega)
          subst hi0
          rw [hrow0]
          have hbot : Submodule.span K (Set.range fun j : Fin iZero.1 => (z₀ + u₀) ⟨j.1, by omega⟩) = ⊥ := by
            rw [Submodule.span_eq_bot]
            rintro _ ⟨j, _⟩; exact Fin.elim0 j
          rw [hbot, Submodule.mem_bot]
          exact hvstar_ne0
        · obtain ⟨u, hu, h0v, hprev⟩ := ih (by omega) (by omega)
          let ir : Fin m := ⟨r, by omega⟩
          have hir_ne : ir ≠ i₀ := Fin.ne_of_lt (by change r < i₀.1; omega)
          have hnotle : ¬ (S ir ≤ Submodule.span K (Set.range fun j : Fin ir.1 => (z₀ + u) ⟨j.1, by omega⟩)) := by
            intro hle
            have hd1 := Submodule.finrank_mono hle
            have hd2 := hspan_le ir.1 (fun j : Fin ir.1 => (z₀ + u) ⟨j.1, by omega⟩)
            have hd3 := hSother_dim ir hir_ne
            omega
          obtain ⟨u', hu', hkeep, hnew⟩ := hextend ir u hu hnotle
          refine ⟨u', hu', ?_, fun i hi => ?_⟩
          · rw [hkeep iZero (by change 0 < r; omega)]; exact h0v
          · by_cases hilt : i.1 < r
            · have hrow : (z₀ + u') i = (z₀ + u) i := hkeep i hilt
              have hsp : Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + u') ⟨j.1, by omega⟩) =
                  Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + u) ⟨j.1, by omega⟩) := by
                congr 1; ext v; simp only [Set.mem_range]
                constructor
                · rintro ⟨j, rfl⟩; exact ⟨j, (hkeep ⟨j.1, by omega⟩ (lt_trans j.isLt hilt)).symm⟩
                · rintro ⟨j, rfl⟩; exact ⟨j, hkeep ⟨j.1, by omega⟩ (lt_trans j.isLt hilt)⟩
              rw [hrow, hsp]; exact hprev i hilt
            · have hir : i = ir := Fin.ext (by dsimp only [ir]; omega)
              subst hir; exact hnew
    obtain ⟨um, hum, h0v, hprevm⟩ := hex_mid (m - 1) (by omega) (le_refl _)
    -- Step B3: At row `i₀` (`m - 1`), `vstar ∈ L` and `vstar ∉ S i₀` with `dim L ≤ m - 1 = dim (S i₀)`
    -- forces `¬ (S i₀ ≤ L)`!
    let L : Submodule K (Fin b → K) :=
      Submodule.span K (Set.range fun j : Fin i₀.1 => (z₀ + um) ⟨j.1, by omega⟩)
    have hnotle_last : ¬ (S i₀ ≤ L) := by
      intro hle
      have hdim_le : finrank K L ≤ finrank K (S i₀) := by
        have hsp := hspan_le i₀.1 (fun j : Fin i₀.1 => (z₀ + um) ⟨j.1, by omega⟩)
        change finrank K L ≤ i₀.1 at hsp
        omega
      have heq : S i₀ = L := Submodule.eq_of_le_of_finrank_le hle hdim_le
      have hvL : vstar ∈ L := by
        rw [← h0v]
        exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      exact hvstar_not (heq ▸ hvL)
    obtain ⟨uf, huf, hkeep, hnew⟩ := hextend i₀ um hum hnotle_last
    refine ⟨uf, huf, hlin_of_prefix (z₀ + uf) fun i => ?_⟩
    by_cases hilt : i.1 < m - 1
    · have hilt' : i.1 < i₀.1 := by omega
      have hrow : (z₀ + uf) i = (z₀ + um) i := hkeep i hilt'
      have hsp : Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + uf) ⟨j.1, by omega⟩) =
          Submodule.span K (Set.range fun j : Fin i.1 => (z₀ + um) ⟨j.1, by omega⟩) := by
        congr 1; ext v; simp only [Set.mem_range]
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨j, (hkeep ⟨j.1, by omega⟩ (lt_trans j.isLt hilt')).symm⟩
        · rintro ⟨j, rfl⟩; exact ⟨j, hkeep ⟨j.1, by omega⟩ (lt_trans j.isLt hilt')⟩
      rw [hrow, hsp]; exact hprevm i hilt
    · have hi : i = i₀ := Fin.ext (by omega)
      subst hi; exact hnew

/-- **`[ADVANCE B1.4]` Full-Row-Rank Affine Sheet Theorem (`codim ≤ b - m + 1`, `2 ≤ m ≤ b`, Every Field `K`):** -/
theorem affine_sheet_contains_full_row_rank {K : Type*} [Field K] {m b : ℕ}
    (hm : 2 ≤ m) (hmb : m ≤ b)
    (z₀ : Matrix (Fin m) (Fin b) K)
    (U : Submodule K (Matrix (Fin m) (Fin b) K))
    (hU : m * b - finrank K U ≤ b - m + 1) :
    ∃ u ∈ U, LinearIndependent K (fun i : Fin m => (z₀ + u) i) :=
  affine_sheet_contains_full_row_rank_gen hmb z₀ U (Or.inr ⟨hm, hU⟩)

/-- Helper: Core duality + `Dperp` row-filtration engine lifting `affine_sheet_contains_full_row_rank_gen`
to full surjectivity of `(X, Y) ↦ X * Yᵀ`! -/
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
  -- Step 1: Build `Dperp = {M | ∀ Y ∈ D, matDotGen M Y = 0}` of dimension `d`.
  let frob : Matrix (Fin m) (Fin b) K →ₗ[K] Matrix (Fin m) (Fin b) K →ₗ[K] K :=
    { toFun := fun M =>
        { toFun := fun Y => matDotGen M Y
          map_add' := fun Y₁ Y₂ => matDotGen_add_right M Y₁ Y₂
          map_smul' := fun c Y => by simp [matDotGen_smul_right] }
      map_add' := fun M₁ M₂ => by
        apply LinearMap.ext; intro Y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, matDotGen,
          Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        apply LinearMap.ext; intro Y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          matDotGen, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
  have hfrob_inj : Function.Injective frob := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro M hM
    ext r s
    have h := LinearMap.congr_fun hM (Matrix.single r s 1)
    simpa [frob, matDotGen_single_right] using h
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
    refine ⟨M, ?_⟩
    ext y
    change frob M y.1 = ψ y
    rw [LinearMap.congr_fun hM y.1]
    change ψ (ret y.1) = ψ y
    rw [show ret y.1 = y from LinearMap.congr_fun hret y]
  let Dperp : Submodule K (Matrix (Fin m) (Fin b) K) := LinearMap.ker restD
  have hdimDperp : finrank K Dperp = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker restD
    rw [LinearMap.range_eq_top.mpr hrestD_surj, finrank_top, Module.finrank_linearMap,
      Module.finrank_self, mul_one, hdimMat] at hrn
    change finrank K D + finrank K Dperp = m * b at hrn
    dsimp only [d]; omega
  -- Step 2: Row filtration of `Dperp` produces `H ≤ (Fin b → K)` of dim `≤ d` hitting every nonzero `M ∈ Dperp`.
  let F : ℕ → Submodule K (Matrix (Fin m) (Fin b) K) := fun r =>
    { carrier := { M | M ∈ Dperp ∧ ∀ j : Fin m, j.1 < r → M j = 0 }
      zero_mem' := ⟨Dperp.zero_mem, fun _ _ => rfl⟩
      add_mem' := fun {M₁ M₂} h₁ h₂ => ⟨Dperp.add_mem h₁.1 h₂.1, fun j hj => by
        change M₁ j + M₂ j = 0; rw [h₁.2 j hj, h₂.2 j hj, add_zero]⟩
      smul_mem' := fun c {M} hM => ⟨Dperp.smul_mem c hM.1, fun j hj => by
        change c • M j = 0; rw [hM.2 j hj, smul_zero]⟩ }
  have hF0 : F 0 = Dperp := by
    ext M; simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, fun _ hj => by omega⟩⟩
  have hFm : F m = ⊥ := by
    ext M; simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      Submodule.mem_bot]
    exact ⟨fun h => Matrix.ext fun j t => congrFun (h.2 j j.isLt) t,
      fun h => by subst h; exact ⟨Dperp.zero_mem, fun _ _ => rfl⟩⟩
  have hex_H : ∀ r ≤ m, ∃ H : Submodule K (Fin b → K),
      finrank K H + finrank K (F r) ≤ d ∧
      ∀ M ∈ Dperp, M ∉ F r → ∃ j : Fin m, M j ≠ 0 ∧ M j ∈ H := by
    intro r
    induction r with
    | zero =>
      intro _; exact ⟨⊥, by rw [finrank_bot, zero_add, hF0, hdimDperp],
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
      refine ⟨Hr ⊔ Hi, ?_, fun M hMperp hnot => ?_⟩
      · have := Submodule.finrank_sup_add_finrank_inf_eq Hr Hi; omega
      · by_cases hMr : M ∈ F r
        · have hMi_ne : M i ≠ 0 := by
            intro hMi0; apply hnot
            refine ⟨hMperp, fun j hj => ?_⟩
            by_cases hlt : j.1 < r
            · exact hMr.2 j hlt
            · have hji : j = i := Fin.ext (by dsimp only [i]; omega)
              subst hji; exact hMi0
          exact ⟨i, hMi_ne, Submodule.mem_sup_right ⟨⟨M, hMr⟩, rfl⟩⟩
        · obtain ⟨j, hjne, hjHr⟩ := hpropHr M hMperp hMr
          exact ⟨j, hjne, Submodule.mem_sup_left hjHr⟩
  obtain ⟨H, hdimH', hHprop⟩ := hex_H m (le_refl m)
  have hdimH : finrank K H ≤ d := by rw [hFm, finrank_bot, add_zero] at hdimH'; exact hdimH'
  have hH_nonzero : ∀ M ∈ Dperp, M ≠ 0 → ∃ j : Fin m, M j ≠ 0 ∧ M j ∈ H := fun M hM hne =>
    hHprop M hM (by rw [hFm, Submodule.mem_bot]; exact hne)
  -- Step 3: Quotient `(Fin b → K) ⧸ H ≃ₗ (Fin b' → K)` with `b' = b - finrank H ≥ m`!
  let b' : ℕ := finrank K ((Fin b → K) ⧸ H)
  have hb'_eq : b' + finrank K H = b := by
    have h := Submodule.finrank_quotient_add_finrank H
    simpa using h
  have hmb' : m ≤ b' := by omega
  let eQ : ((Fin b → K) ⧸ H) ≃ₗ[K] (Fin b' → K) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [b'])
  let qVec : (Fin b → K) →ₗ[K] (Fin b' → K) := eQ.toLinearMap.comp H.mkQ
  have hqVec_surj : Function.Surjective qVec := eQ.surjective.comp (Submodule.mkQ_surjective H)
  have hqVec_ker : ∀ v, qVec v = 0 ↔ v ∈ H := fun v => by
    simp [qVec, Submodule.Quotient.mk_eq_zero]
  let proj : Matrix (Fin m) (Fin b) K →ₗ[K] Matrix (Fin m) (Fin b') K :=
    { toFun := fun A => Matrix.of fun i => qVec (A i)
      map_add' := fun A B => by
        ext i t
        change qVec (A i + B i) t = qVec (A i) t + qVec (B i) t
        rw [map_add]; rfl
      map_smul' := fun c A => by
        ext i t
        change qVec (c • A i) t = c * qVec (A i) t
        rw [map_smul]; rfl }
  have hproj_surj : Function.Surjective proj := by
    intro A'
    choose f hf using fun i : Fin m => hqVec_surj (A' i)
    refine ⟨Matrix.of f, ?_⟩
    ext i t; exact congrFun (hf i) t
  -- Bound codimension of `U' := U.map proj` in `Matrix (Fin m) (Fin b') K`: `≤ a`!
  let U' : Submodule K (Matrix (Fin m) (Fin b') K) := U.map proj
  have hU'_codim : m * b' - finrank K U' ≤ a := by
    let ψ : Matrix (Fin m) (Fin b) K →ₗ[K] (Matrix (Fin m) (Fin b') K ⧸ U') :=
      U'.mkQ.comp proj
    have hψ_surj : Function.Surjective ψ := (Submodule.mkQ_surjective U').comp hproj_surj
    have hU_le_ker : U ≤ LinearMap.ker ψ := by
      intro u hu
      change U'.mkQ (proj u) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨u, hu, rfl⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, hdimMat] at hrn
    have hq_dim := Submodule.finrank_quotient_add_finrank U'
    have hdimMat' : finrank K (Matrix (Fin m) (Fin b') K) = m * b' := by
      rw [Module.finrank_matrix]; simp
    rw [hdimMat'] at hq_dim
    have hker_ge : finrank K U ≤ finrank K (LinearMap.ker ψ) := Submodule.finrank_mono hU_le_ker
    dsimp only [a]; omega
  -- Apply `affine_sheet_contains_full_row_rank_gen` to `(proj z₀.1, U')`!
  have hU'_cond : m * b' - finrank K U' ≤ b' - m ∨
      (2 ≤ m ∧ m * b' - finrank K U' ≤ b' - m + 1) := by
    rcases hcond with ⟨_, had⟩ | ⟨hm2, _, had⟩
    · have had' : a + d ≤ b - m := had
      left; omega
    · have had' : a + d ≤ b - m + 1 := had
      right; exact ⟨hm2, by omega⟩
  obtain ⟨u', ⟨u, hu, rfl⟩, hlin'⟩ :=
    affine_sheet_contains_full_row_rank_gen hmb' (proj z₀.1) U' hU'_cond
  -- Lift `u ∈ U = W.map fst` to `w₁ = (u, v₁) ∈ W`, set `X = z₀.1 + u`, `Y₀ = z₀.2 + v₁`.
  obtain ⟨w₁, hw₁, hw₁_fst⟩ := hu
  have hw₁_eq : w₁.1 = u := hw₁_fst
  let X : Matrix (Fin m) (Fin b) K := z₀.1 + w₁.1
  let Y₀ : Matrix (Fin m) (Fin b) K := z₀.2 + w₁.2
  -- Show rows of `X` are linearly independent modulo `H`!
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
    funext i
    exact Fintype.linearIndependent_iff.mp hlin' c hq0 i
  -- Step 4: Show `Φ_X : D →ₗ Matrix (Fin m) (Fin m) K`, `B ↦ X * Bᵀ`, is surjective!
  let ΦX : D →ₗ[K] Matrix (Fin m) (Fin m) K :=
    { toFun := fun B => X * B.1ᵀ
      map_add' := fun _ _ => by simp [Matrix.mul_add]
      map_smul' := fun _ _ => by simp [Matrix.mul_smul] }
  have hΦX_surj : Function.Surjective ΦX := by
    by_contra hns
    have hne : LinearMap.range ΦX ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.mp h)
    -- Quotient `Mat_{m×m} ⧸ range ΦX` has dim `≥ 1`, so pick nonzero functional `ψ` killing `range ΦX`!
    have hqpos : 0 < finrank K (Matrix (Fin m) (Fin m) K ⧸ LinearMap.range ΦX) := by
      by_contra h0; push Not at h0
      have h0' : finrank K (Matrix (Fin m) (Fin m) K ⧸ LinearMap.range ΦX) = 0 := by omega
      have hsub := Submodule.finrank_quotient_add_finrank (LinearMap.range ΦX)
      rw [h0', zero_add] at hsub
      exact hne (Submodule.eq_top_of_finrank_eq hsub)
    have hex_dual : ∃ ψ : (Matrix (Fin m) (Fin m) K ⧸ LinearMap.range ΦX) →ₗ[K] K, ψ ≠ 0 := by
      let Bq := Module.Basis.ofVectorSpace K (Matrix (Fin m) (Fin m) K ⧸ LinearMap.range ΦX)
      have hneIdx : Nonempty (Module.Basis.ofVectorSpaceIndex K
          (Matrix (Fin m) (Fin m) K ⧸ LinearMap.range ΦX)) := by
        by_contra hE; rw [not_nonempty_iff] at hE
        have := Module.finrank_eq_card_basis Bq
        simp at this; omega
      obtain ⟨idx⟩ := hneIdx
      refine ⟨Bq.coord idx, fun h0 => ?_⟩
      have := LinearMap.congr_fun h0 (Bq idx)
      simp at this
    obtain ⟨ψq, hψq_ne⟩ := hex_dual
    let ψ : Matrix (Fin m) (Fin m) K →ₗ[K] K := ψq.comp (LinearMap.range ΦX).mkQ
    let C : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => ψ (Matrix.single i j 1)
    have hψ_dot : ∀ M : Matrix (Fin m) (Fin m) K, ψ M = matDotGen C M := by
      intro M
      have hM : M = ∑ i : Fin m, ∑ j : Fin m, M i j • Matrix.single i j (1 : K) := by
        ext r s; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single s]
          · simp [Matrix.single]
          · intro j _ hjs; simp [Matrix.single, hjs]
          · intro hm; exact absurd (Finset.mem_univ s) hm
        · intro i _ hir; refine Finset.sum_eq_zero fun j _ => by simp [Matrix.single, hir]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      conv_lhs => rw [hM]
      rw [map_sum]; unfold matDotGen
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    have hC_ne : C ≠ 0 := by
      intro hC0
      apply hψq_ne
      apply LinearMap.ext; intro q
      obtain ⟨M, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range ΦX) q
      change ψ M = 0
      rw [hψ_dot M, hC0]
      simp [matDotGen]
    -- Show `Cᵀ * X ∈ Dperp` and `Cᵀ * X ≠ 0`!
    have hCtX_mem : Cᵀ * X ∈ Dperp := by
      change restD (Cᵀ * X) = 0
      apply LinearMap.ext; intro B
      change matDotGen (Cᵀ * X) B.1 = 0
      have hadj : matDotGen (Cᵀ * X) B.1 = matDotGen C (X * B.1ᵀ) := by
        unfold matDotGen
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        calc (∑ j : Fin m, ∑ k : Fin b, ∑ i : Fin m, C i j * X i k * B.1 j k)
            = ∑ j : Fin m, ∑ i : Fin m, ∑ k : Fin b, C i j * X i k * B.1 j k :=
                Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin b, C i j * X i k * B.1 j k := Finset.sum_comm
          _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin b, C i j * (X i k * B.1 j k) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun k _ => by ring
      rw [hadj, ← hψ_dot (X * B.1ᵀ)]
      change ψq ((LinearMap.range ΦX).mkQ (ΦX B)) = 0
      have : (LinearMap.range ΦX).mkQ (ΦX B) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨B, rfl⟩
      rw [this, map_zero]
    have hCtX_ne : Cᵀ * X ≠ 0 := by
      intro h0
      have hexC : ∃ i j : Fin m, C i j ≠ 0 := by
        by_contra hall; push Not at hall
        exact hC_ne (Matrix.ext hall)
      obtain ⟨i, j, hCij⟩ := hexC
      have hrow_j : (∑ r : Fin m, C r j • X r) = 0 := by
        funext t
        have h := congrFun (congrFun h0 j) t
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
      have hc0 := hX_modH (fun r => C r j) (hrow_j ▸ H.zero_mem)
      exact hCij (congrFun hc0 i)
    obtain ⟨j, hj_ne, hj_H⟩ := hH_nonzero (Cᵀ * X) hCtX_mem hCtX_ne
    have hrow_eq : (Cᵀ * X) j = ∑ r : Fin m, C r j • X r := by
      funext t
      simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrow_eq] at hj_ne hj_H
    have hc0 := hX_modH (fun r => C r j) hj_H
    have hc0_all : ∀ r : Fin m, C r j = 0 := congrFun hc0
    apply hj_ne
    simp [hc0_all]
  -- Step 5: Solve `X * Bᵀ = T - X * Y₀ᵀ` for `B ∈ D`, and set `w = w₁ + (0, B) ∈ W`!
  obtain ⟨B, hB⟩ := hΦX_surj (T - X * Y₀ᵀ)
  refine ⟨w₁ + (0, B.1), W.add_mem hw₁ B.2, ?_⟩
  have h1 : (z₀ + (w₁ + (0, B.1))).1 = X := by change z₀.1 + (w₁.1 + 0) = z₀.1 + w₁.1; simp
  have h2 : (z₀ + (w₁ + (0, B.1))).2 = Y₀ + B.1 := by
    change z₀.2 + (w₁.2 + B.1) = (z₀.2 + w₁.2) + B.1; abel
  rw [h1, h2, Matrix.transpose_add, Matrix.mul_add]
  have hB' : X * B.1ᵀ = T - X * Y₀ᵀ := hB
  rw [hB', add_sub_cancel]

/-- Self-contained Track 14 sharp surjectivity for `codim ≤ b - m` (`1 ≤ m ≤ b`, every field `K`). -/
theorem matmul_surjective_of_codim_le_b_sub_m {K : Type*} [Field K] {m b k : ℕ}
    (hmb : m ≤ b) (hk : k ≤ b - m)
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hW : 2 * m * b - k ≤ finrank K W)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := by
  have hdimMat : finrank K (Matrix (Fin m) (Fin b) K) = m * b := by
    rw [Module.finrank_matrix]; simp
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
          have hx0 : v.1.1.1 = 0 := v.2
          have heq : ((0 : Matrix (Fin m) (Fin b) K), v.1.1.2) = v.1.1 := Prod.ext hx0.symm rfl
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

/-- **`[ADVANCE B1.5]` Universal Semi-Coupled `b - m + 1` Surjectivity Upgrade (Every Field `K`, All `2 ≤ m ≤ b`):**
Over EVERY field `K` (finite or infinite) and ALL `2 ≤ m ≤ b`, EVERY affine sheet `z₀ + W` in
`(K^{m×b})²` of codimension `≤ b - m + 1` whose projection onto at least one factor is proper
(`W.map fst ≠ ⊤ ∨ W.map snd ≠ ⊤`) maps **surjectively onto all of `K^{m×m}`** under `X * Yᵀ`!
(In particular, EVERY avoiding sheet of codimension `b - m + 1` MUST be strictly coupled on BOTH
factors: `W.map fst = ⊤` AND `W.map snd = ⊤`!) -/
theorem matmul_surjective_codim_b_sub_m_add_one_of_uncoupled {K : Type*} [Field K] {m b : ℕ}
    (hm : 2 ≤ m) (hmb : m ≤ b)
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hW : 2 * m * b - (b - m + 1) ≤ finrank K W)
    (huncoup : W.map (LinearMap.fst K _ _) ≠ ⊤ ∨ W.map (LinearMap.snd K _ _) ≠ ⊤)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := by
  have hdimMat : finrank K (Matrix (Fin m) (Fin b) K) = m * b := by
    rw [Module.finrank_matrix]; simp
  have hleft_case : ∀ (z : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
      (W' : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
      (hW' : 2 * m * b - (b - m + 1) ≤ finrank K W')
      (hne : W'.map (LinearMap.fst K _ _) ≠ ⊤) (T' : Matrix (Fin m) (Fin m) K),
      ∃ w ∈ W', (z + w).1 * (z + w).2ᵀ = T' := by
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
            have hx0 : v.1.1.1 = 0 := v.2
            have heq : ((0 : Matrix (Fin m) (Fin b) K), v.1.1.2) = v.1.1 := Prod.ext hx0.symm rfl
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
      have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hdimMat]; omega)
      exact hne htop
    have hD_le : finrank K D ≤ m * b := by rw [← hdimMat]; exact Submodule.finrank_le _
    have h2mb : 2 * m * b = m * b + m * b := by ring
    refine matmul_surjective_from_left_split hmb z W' ?_ T'
    right
    change 2 ≤ m ∧ (m * b - finrank K D ≤ b - m) ∧
      ((m * b - finrank K U) + (m * b - finrank K D) ≤ b - m + 1)
    exact ⟨hm, by omega, by omega⟩
  rcases huncoup with h1 | h2
  · exact hleft_case z₀ W hW h1 T
  · -- Swap factors `(X, Y) ↦ (Y, X)` and transpose `T`!
    let swap : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) ≃ₗ[K]
        (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) := LinearEquiv.prodComm K _ _
    let W' := W.map swap.toLinearMap
    have hW'_dim : finrank K W' = finrank K W := LinearEquiv.finrank_map_eq swap W
    have hne' : W'.map (LinearMap.fst K _ _) ≠ ⊤ := by
      have heq : W'.map (LinearMap.fst K _ _) = W.map (LinearMap.snd K _ _) := by
        ext Y; simp only [Submodule.mem_map, LinearMap.fst_apply, LinearMap.snd_apply, W', swap]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
        · rintro ⟨p, hp, rfl⟩; exact ⟨(p.2, p.1), ⟨p, hp, rfl⟩, rfl⟩
      rwa [heq]
    obtain ⟨w', ⟨w, hw, rfl⟩, hEq⟩ := hleft_case (z₀.2, z₀.1) W' (by omega) hne' Tᵀ
    have hEq' : ((z₀.2, z₀.1) + (w.2, w.1)).1 * ((z₀.2, z₀.1) + (w.2, w.1)).2ᵀ = Tᵀ := hEq
    refine ⟨w, hw, ?_⟩
    calc (z₀ + w).1 * (z₀ + w).2ᵀ = ((z₀ + w).2 * (z₀ + w).1ᵀ)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (((z₀.2, z₀.1) + (w.2, w.1)).1 * ((z₀.2, z₀.1) + (w.2, w.1)).2ᵀ)ᵀ := rfl
      _ = Tᵀᵀ := by rw [hEq']
      _ = T := Matrix.transpose_transpose T

/-! ### 2.5 `[HEADLINE B1]` Complete Universal Codim-1 Classification & Exact Square `minAvoidCodim` -/

/-- **`[HEADLINE B1.1]` Universal Codimension-`1` Surjectivity Theorem (Every Field `K`, Finite or Infinite!):**
For EVERY field `K` and EVERY `1 ≤ m ≤ b` such that
`m < b ∨ 3 ≤ m ∨ (m = 2 ∧ ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1)`
(i.e. EVERY `(m, b, K)` EXCEPT `(1, 1, K)` and `(2, 2, 𝔽₂)`!), EVERY codimension-`1` affine
hyperplane in `(K^{m×b})²` maps **surjectively onto all of `K^{m×m}`** under `(X, Y) ↦ X * Yᵀ`! -/
theorem matmul_codim1_surjective_general {K : Type*} [Field K] {m b : ℕ}
    (_hm : 1 ≤ m) (hmb : m ≤ b)
    (hnonex : m < b ∨ 3 ≤ m ∨ (m = 2 ∧ ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1))
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hcodim : finrank K W + 1 = 2 * m * b)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := by
  by_cases hlt : m < b
  · exact matmul_surjective_of_codim_le_b_sub_m hmb (by omega : 1 ≤ b - m) z₀ W (by omega) T
  · have heq : b = m := by omega
    subst b
    have hcase : 3 ≤ m ∨ ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 := by
      rcases hnonex with h | h | ⟨_, h⟩
      · omega
      · exact Or.inl h
      · exact Or.inr h
    have hm2 : 2 ≤ m := by
      rcases hnonex with h | h | ⟨h, _⟩ <;> omega
    obtain ⟨U, V, hUV, hW_iff⟩ := exists_hyperplane_eq_of_codim_one W hcodim
    let c : K := matDotGen U z₀.1 + matDotGen V z₀.2
    have hsol : ∃ X Y : Matrix (Fin m) (Fin m) K,
        X * Yᵀ = T ∧ matDotGen U X + matDotGen V Y = c := by
      by_cases hdet : T.det = 0
      · exact matmul_codim1_hits_singular T hdet U V hUV c
      · exact matmul_codim1_hits_invertible hm2 hcase T (isUnit_iff_ne_zero.mpr hdet) U V hUV c
    obtain ⟨X, Y, hXY, hdot⟩ := hsol
    refine ⟨(X - z₀.1, Y - z₀.2), ?_, ?_⟩
    · rw [hW_iff]
      have h1 : matDotGen U (X - z₀.1) = matDotGen U X - matDotGen U z₀.1 := by
        rw [sub_eq_add_neg, matDotGen_add_right, ← neg_one_smul K z₀.1, matDotGen_smul_right]; ring
      have h2 : matDotGen V (Y - z₀.2) = matDotGen V Y - matDotGen V z₀.2 := by
        rw [sub_eq_add_neg, matDotGen_add_right, ← neg_one_smul K z₀.2, matDotGen_smul_right]; ring
      rw [h1, h2]; dsimp only [c] at hdot; linear_combination hdot
    · have hX : (z₀ + (X - z₀.1, Y - z₀.2)).1 = X := by change z₀.1 + (X - z₀.1) = X; abel
      have hY : (z₀ + (X - z₀.1, Y - z₀.2)).2 = Y := by change z₀.2 + (Y - z₀.2) = Y; abel
      rw [hX, hY]; exact hXY

/-- **`[HEADLINE B1.2]` Exact `iff` Classification of Codimension-`1` Surjectivity Over Every Finite Field `𝔽_q`:**
For EVERY finite field `K` and EVERY `1 ≤ m ≤ b`, EVERY codimension-`1` affine hyperplane in
`(K^{m×b})²` is surjective onto `K^{m×m}` under `(X, Y) ↦ X * Yᵀ` **if and only if**
`¬(m = 1 ∧ b = 1) ∧ ¬(m = 2 ∧ b = 2 ∧ Fintype.card K = 2)`! -/
theorem matmul_codim1_surjective_iff {K : Type*} [Field K] [Fintype K] {m b : ℕ}
    (hm : 1 ≤ m) (hmb : m ≤ b) :
    (∀ (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
       (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)),
       finrank K W + 1 = 2 * m * b →
       ∀ T : Matrix (Fin m) (Fin m) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ↔
    (¬(m = 1 ∧ b = 1) ∧ ¬(m = 2 ∧ b = 2 ∧ Fintype.card K = 2)) := by
  classical
  constructor
  · intro hsurj
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, rfl⟩
      -- At `m = b = 1`, `{X 0 0 = 0}` has codim `1` and avoids `T = !![1]`!
      let φ : (Matrix (Fin 1) (Fin 1) K × Matrix (Fin 1) (Fin 1) K) →ₗ[K] K :=
        { toFun := fun p => p.1 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hφ_surj : Function.Surjective φ := fun c =>
        ⟨(Matrix.single 0 0 c, 0), by change Matrix.single 0 0 c 0 0 = c; simp [Matrix.single]⟩
      have hdim : finrank K (LinearMap.ker φ) + 1 = 2 * 1 * 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
          Module.finrank_prod, Module.finrank_matrix] at hrn
        simp only [Fintype.card_fin, Module.finrank_self, mul_one] at hrn; omega
      obtain ⟨w, hw, hEq⟩ := hsurj 0 (LinearMap.ker φ) hdim (1 : Matrix (Fin 1) (Fin 1) K)
      have hw0 : w.1 0 0 = 0 := hw
      have h1 := congrFun (congrFun hEq 0) 0
      simp [Matrix.mul_apply, hw0] at h1
    · rintro ⟨rfl, rfl, hcard2⟩
      -- Every field of cardinality `2` is isomorphic to `ZMod 2` (in fact `∀ x : K, x = 0 ∨ x = 1`)!
      have hall01 : ∀ x : K, x = 0 ∨ x = 1 := by
        intro x
        by_contra h
        push Not at h
        have h3 : ({0, 1, x} : Finset K).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Ne.symm h.2]
          · simp [zero_ne_one, Ne.symm h.1]
        have hle : ({0, 1, x} : Finset K).card ≤ Fintype.card K := Finset.card_le_univ _
        omega
      have hchar2 : ∀ a : K, a + a = 0 := by
        intro a
        have h11 : (1 : K) + 1 = 0 := by
          rcases hall01 (1 + 1) with h0 | h1
          · exact h0
          · exfalso
            have h10 : (1 : K) = 0 := by linear_combination h1
            exact one_ne_zero h10
        rcases hall01 a with rfl | rfl
        · simp
        · exact h11
      -- Use the exact same adjugate hyperplane `{X 0 1 + Y 0 0 = 1}` avoiding `!![0, 1; 1, 0]`!
      let φ : (Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K) →ₗ[K] K :=
        { toFun := fun p => p.1 0 1 + p.2 0 0
          map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply]; ring
          map_smul' := fun _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      have hφ_surj : Function.Surjective φ := fun c =>
        ⟨(Matrix.single 0 1 c, 0), by change Matrix.single 0 1 c 0 1 + (0 : Matrix (Fin 2) (Fin 2) K) 0 0 = c; simp [Matrix.single]⟩
      have hdim : finrank K (LinearMap.ker φ) + 1 = 2 * 2 * 2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
          Module.finrank_prod, Module.finrank_matrix] at hrn
        simp only [Fintype.card_fin, Module.finrank_self, mul_one] at hrn; omega
      let z₀ : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K := (Matrix.single 0 1 1, 0)
      let T : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
      obtain ⟨w, hw, hEq⟩ := hsurj z₀ (LinearMap.ker φ) hdim T
      set X := (z₀ + w).1; set Y := (z₀ + w).2
      have hsum1 : X 0 1 + Y 0 0 = 1 := by
        have hw0 : w.1 0 1 + w.2 0 0 = 0 := hw
        change (z₀.1 0 1 + w.1 0 1) + (z₀.2 0 0 + w.2 0 0) = 1
        have hz1 : z₀.1 0 1 = 1 := by simp [z₀, Matrix.single]
        have hz2 : z₀.2 0 0 = 0 := rfl
        rw [hz1, hz2]; linear_combination hw0
      have hdet : X.det * Y.det = 1 := by
        have hd := congrArg Matrix.det hEq
        rw [Matrix.det_mul, Matrix.det_transpose] at hd
        have hTd : T.det = 1 := by
          rw [Matrix.det_fin_two]; simp only [T, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one, zero_sub]
          have : (-1 : K) = 1 := by linear_combination -(hchar2 1)
          exact this
        rwa [hTd] at hd
      have hXdet : X.det = 1 := by
        rcases hall01 X.det with h0 | h1
        · rw [h0, zero_mul] at hdet; exact absurd hdet zero_ne_one
        · exact h1
      have hXdet_exp : X 0 0 * X 1 1 + X 0 1 * X 1 0 = 1 := by
        rw [Matrix.det_fin_two] at hXdet
        have hneg : ∀ a : K, -a = a := fun a => by linear_combination -hchar2 a
        simpa [sub_eq_add_neg, hneg] using hXdet
      have h00 : X 0 0 * Y 0 0 + X 0 1 * Y 0 1 = 0 := by
        have h := congrFun (congrFun hEq 0) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two, T] using h
      have h10 : X 1 0 * Y 0 0 + X 1 1 * Y 0 1 = 1 := by
        have h := congrFun (congrFun hEq 1) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two, T] using h
      have h01_eq : X 0 1 * Y 0 1 = X 0 0 * Y 0 0 := by
        linear_combination h00 - hchar2 (X 0 0 * Y 0 0)
      have heq : X 0 1 = Y 0 0 := by
        calc X 0 1 = X 0 1 * (X 1 0 * Y 0 0 + X 1 1 * Y 0 1) := by rw [h10, mul_one]
          _ = X 0 1 * X 1 0 * Y 0 0 + X 1 1 * (X 0 1 * Y 0 1) := by ring
          _ = (X 0 0 * X 1 1 + X 0 1 * X 1 0) * Y 0 0 := by rw [h01_eq]; ring
          _ = Y 0 0 := by rw [hXdet_exp, one_mul]
      rw [heq, hchar2] at hsum1
      exact zero_ne_one hsum1
  · rintro ⟨h11, h22⟩ z₀ W hcodim T
    have hnonex : m < b ∨ 3 ≤ m ∨ (m = 2 ∧ ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1) := by
      by_cases hlt : m < b
      · exact Or.inl hlt
      · have hbm : b = m := by omega
        by_cases hm3 : 3 ≤ m
        · exact Or.inr (Or.inl hm3)
        · have hm2 : m = 2 := by omega
          have hcard_ge3 : 3 ≤ Fintype.card K := by
            have hge2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
            by_contra hlt3; push Not at hlt3
            exact h22 ⟨hm2, by omega, by omega⟩
          have hex : ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 := by
            have hsub : (Finset.univ \ ({0, 1} : Finset K)).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hle : Fintype.card K ≤ ({0, 1} : Finset K).card := by
                have := Finset.sdiff_eq_empty_iff_subset.mp hemp
                exact Finset.card_le_card this
              have hc2 : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
              omega
            obtain ⟨lam, hlam⟩ := hsub
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hlam
            push Not at hlam
            exact ⟨lam, hlam.2.1, hlam.2.2⟩
          exact Or.inr (Or.inr ⟨hm2, hex⟩)
    exact matmul_codim1_surjective_general hm hmb hnonex z₀ W hcodim T

/-- **`[HEADLINE B1.3]` Square Matrix-Multiplication Sheet-Cover Lower Bound `≥ |K|²`:**
Over EVERY finite field `K` and EVERY `m ≥ 2` with `3 ≤ m ∨ 3 ≤ Fintype.card K`, any finite
cover of `(K^{m×m})²` by affine sheets each missing at least one target of `X * Yᵀ` has size
**at least `|K|²`** (strictly improving Track 14's `|K|¹` bound at `m = b`!). -/
theorem matmul_square_sheet_cover_lb_sq {K : Type*} [Field K] [Fintype K] {m : ℕ}
    (hm : 2 ≤ m) (hnonex : 3 ≤ m ∨ 3 ≤ Fintype.card K)
    {ι : Type*} (I : Finset ι)
    (z : ι → Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K)
    (W : ι → Submodule K (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K))
    (havoid : ∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) K,
      ∀ w ∈ W α, (z α + w).1 * (z α + w).2ᵀ ≠ T)
    (hcover : ∀ p : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K,
      ∃ α ∈ I, p - z α ∈ W α) :
    Fintype.card K ^ 2 ≤ I.card := by
  classical
  have hdimAmb : finrank K (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) = 2 * m * m := by
    rw [Module.finrank_prod, Module.finrank_matrix]
    simp only [Fintype.card_fin, Module.finrank_self, mul_one]
    ring
  have hdim_le : ∀ α ∈ I, finrank K (W α) + 2 ≤ 2 * m * m := by
    intro α hα
    obtain ⟨T, hT⟩ := havoid α hα
    have hle : finrank K (W α) ≤ 2 * m * m := by rw [← hdimAmb]; exact Submodule.finrank_le _
    by_contra hgt; push Not at hgt
    have hcases : finrank K (W α) = 2 * m * m ∨ finrank K (W α) + 1 = 2 * m * m := by omega
    rcases hcases with htop | h1
    · have hWtop : W α = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hdimAmb]; exact htop)
      have hsol : ((T, (1 : Matrix (Fin m) (Fin m) K)) - z α) ∈ W α := by rw [hWtop]; trivial
      have hbad := hT _ hsol
      have h1' : (z α + ((T, (1 : Matrix (Fin m) (Fin m) K)) - z α)).1 = T := by
        change (z α).1 + (T - (z α).1) = T; abel
      have h2' : (z α + ((T, (1 : Matrix (Fin m) (Fin m) K)) - z α)).2 = 1 := by
        change (z α).2 + (1 - (z α).2) = 1; abel
      rw [h1', h2', Matrix.transpose_one, Matrix.mul_one] at hbad
      exact hbad rfl
    · have hiff := (matmul_codim1_surjective_iff (K := K) (m := m) (b := m)
        (by omega) (le_refl m)).mpr ⟨by omega, by rintro ⟨rfl, _, hc⟩; omega⟩
      obtain ⟨w, hw, hEq⟩ := hiff (z α) (W α) h1 T
      exact hT w hw hEq
  let q := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos
  have hcard_amb : Fintype.card (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) =
      q ^ (2 * m * m) := by
    rw [Module.card_eq_pow_finrank (K := K), hdimAmb]
  have hsheet_le : ∀ α ∈ I, Fintype.card (W α) * q ^ 2 ≤ q ^ (2 * m * m) := by
    intro α hα
    rw [Module.card_eq_pow_finrank (K := K) (V := W α), ← pow_add]
    exact Nat.pow_le_pow_right hq_pos (hdim_le α hα)
  -- Union bound: `|Amb| ≤ ∑_{α ∈ I} |W α|`.
  have hunion : Fintype.card (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) ≤
      ∑ α ∈ I, Fintype.card (W α) := by
    let S : ι → Finset (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) :=
      fun α => Finset.univ.filter (fun p => p - z α ∈ W α)
    have hsub : (Finset.univ : Finset (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K)) ⊆
        I.biUnion S := by
      intro p _
      obtain ⟨α, hα, hp⟩ := hcover p
      exact Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
    have hcardS : ∀ α, (S α).card = Fintype.card (W α) := fun α => by
      have heq : S α = Finset.univ.image (fun w : W α => z α + w.1) := by
        ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hp => ⟨⟨p - z α, hp⟩, add_sub_cancel (z α) p⟩,
          fun ⟨w, hw⟩ => by rw [← hw]; simp [w.2]⟩
      rw [heq, Finset.card_image_of_injective _ (fun w₁ w₂ h => Subtype.ext (add_left_cancel h))]
      simp
    calc Fintype.card (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K)
        = Finset.univ.card := (Finset.card_univ).symm
      _ ≤ (I.biUnion S).card := Finset.card_le_card hsub
      _ ≤ ∑ α ∈ I, (S α).card := Finset.card_biUnion_le
      _ = ∑ α ∈ I, Fintype.card (W α) := Finset.sum_congr rfl fun α _ => hcardS α
  have hmul : q ^ (2 * m * m) * q ^ 2 ≤ I.card * q ^ (2 * m * m) := by
    calc q ^ (2 * m * m) * q ^ 2
        = Fintype.card (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) * q ^ 2 := by
            rw [hcard_amb]
      _ ≤ (∑ α ∈ I, Fintype.card (W α)) * q ^ 2 := Nat.mul_le_mul_right _ hunion
      _ = ∑ α ∈ I, Fintype.card (W α) * q ^ 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ _α ∈ I, q ^ (2 * m * m) := Finset.sum_le_sum hsheet_le
      _ = I.card * q ^ (2 * m * m) := by simp
  rw [mul_comm] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hq_pos _)

end MatmulTightness

/-! ## Section 3: `[FRONTIER B2]` Universal Odd-`b` Hyperbolic Sheet Covers (`≥ q^{2k} + 2`, `≤ 3 · 2^{2k-1}`, Exact `b = 3`) -/

section OddHyperbolicCovers

/-- The standard split hyperbolic quadratic form `Q_b(x, y) = x · y` on `K^b × K^b`. -/
def hyperbolicQ (K : Type*) [Field K] (b : ℕ) (z : (Fin b → K) × (Fin b → K)) : K :=
  dotProduct z.1 z.2

/-- Associated symmetric bilinear polar form `ω((x₁, y₁), (x₂, y₂)) = x₁ · y₂ + y₁ · x₂`. -/
def hyperbolicPolar (K : Type*) [Field K] (b : ℕ) :
    ((Fin b → K) × (Fin b → K)) →ₗ[K] ((Fin b → K) × (Fin b → K)) →ₗ[K] K where
  toFun u :=
    { toFun := fun v => dotProduct u.1 v.2 + dotProduct u.2 v.1
      map_add' := fun v₁ v₂ => by
        simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
      map_smul' := fun c v => by
        simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' u₁ u₂ := by
    apply LinearMap.ext; intro v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      add_dotProduct]
    ring
  map_smul' c u := by
    apply LinearMap.ext; intro v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_dotProduct, smul_eq_mul, RingHom.id_apply]
    ring

lemma hyperbolicQ_add {K : Type*} [Field K] {b : ℕ}
    (u v : (Fin b → K) × (Fin b → K)) :
    hyperbolicQ K b (u + v) =
      hyperbolicQ K b u + hyperbolicPolar K b u v + hyperbolicQ K b v := by
  simp only [hyperbolicQ, hyperbolicPolar, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm u.2 v.1]
  ring

lemma hyperbolicPolar_symm {K : Type*} [Field K] {b : ℕ}
    (u v : (Fin b → K) × (Fin b → K)) :
    hyperbolicPolar K b u v = hyperbolicPolar K b v u := by
  simp only [hyperbolicPolar, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_comm u.1 v.2,
    dotProduct_comm u.2 v.1, add_comm]

lemma hyperbolicPolar_nondegen {K : Type*} [Field K] {b : ℕ}
    (u : (Fin b → K) × (Fin b → K))
    (h : ∀ v, hyperbolicPolar K b u v = 0) : u = 0 := by
  apply Prod.ext
  · funext i
    have h1 := h (0, Pi.single i 1)
    simpa [hyperbolicPolar, dotProduct_single] using h1
  · funext i
    have h2 := h (Pi.single i 1, 0)
    simpa [hyperbolicPolar, dotProduct_single] using h2

/-- Orthogonal complement of `W ≤ K^b × K^b` with respect to `hyperbolicPolar K b`. -/
def hypPerp {K : Type*} [Field K] {b : ℕ}
    (W : Submodule K ((Fin b → K) × (Fin b → K))) :
    Submodule K ((Fin b → K) × (Fin b → K)) where
  carrier := { u | ∀ w ∈ W, hyperbolicPolar K b u w = 0 }
  zero_mem' w _ := by simp
  add_mem' {u₁ u₂} h₁ h₂ w hw := by
    change hyperbolicPolar K b (u₁ + u₂) w = 0
    rw [map_add, LinearMap.add_apply, h₁ w hw, h₂ w hw, add_zero]
  smul_mem' c {u} hu w hw := by
    change hyperbolicPolar K b (c • u) w = 0
    rw [map_smul, LinearMap.smul_apply, hu w hw, smul_zero]

/-- Affine sheet `z₀ + W = {z | z - z₀ ∈ W}`. -/
def affineSheetSet {K : Type*} [Field K] {b : ℕ}
    (z₀ : (Fin b → K) × (Fin b → K))
    (W : Submodule K ((Fin b → K) × (Fin b → K))) :
    Set ((Fin b → K) × (Fin b → K)) :=
  { z | z - z₀ ∈ W }

lemma finrank_add_finrank_hypPerp {K : Type*} [Field K] {b : ℕ}
    (W : Submodule K ((Fin b → K) × (Fin b → K))) :
    finrank K W + finrank K (hypPerp W) = 2 * b := by
  classical
  have hdimAmb : finrank K ((Fin b → K) × (Fin b → K)) = 2 * b := by
    rw [Module.finrank_prod]; simp; omega
  have hpol_inj : Function.Injective (hyperbolicPolar K b) :=
    LinearMap.ker_eq_bot.mp (by
      rw [Submodule.eq_bot_iff]; intro u hu
      exact hyperbolicPolar_nondegen u fun v => by simpa using LinearMap.congr_fun hu v)
  have hpol_surj : Function.Surjective (hyperbolicPolar K b) := by
    have hdim : finrank K ((Fin b → K) × (Fin b → K)) =
        finrank K (((Fin b → K) × (Fin b → K)) →ₗ[K] K) := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hpol_inj
  let rest : ((Fin b → K) × (Fin b → K)) →ₗ[K] (W →ₗ[K] K) :=
    { toFun := fun u => (hyperbolicPolar K b u).comp W.subtype
      map_add' := fun _ _ => by ext w; simp
      map_smul' := fun _ _ => by ext w; simp }
  have hrest_surj : Function.Surjective rest := by
    intro ψ
    obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
    obtain ⟨u, hu⟩ := hpol_surj (ψ.comp ret)
    refine ⟨u, ?_⟩
    ext w
    change hyperbolicPolar K b u w.1 = ψ w
    rw [LinearMap.congr_fun hu w.1]
    change ψ (ret w.1) = ψ w
    rw [show ret w.1 = w from LinearMap.congr_fun hret w]
  have hker : LinearMap.ker rest = hypPerp W := by
    ext u
    simp only [LinearMap.mem_ker, rest, hypPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro h w hw; exact LinearMap.congr_fun h ⟨w, hw⟩
    · intro h; apply LinearMap.ext; intro ⟨w, hw⟩; exact h w hw
  have hrn := LinearMap.finrank_range_add_finrank_ker rest
  rw [LinearMap.range_eq_top.mpr hrest_surj, finrank_top, Module.finrank_linearMap,
    Module.finrank_self, mul_one, hker, hdimAmb] at hrn
  exact hrn

lemma hypPerp_inf_eq_sup {K : Type*} [Field K] {b : ℕ}
    (W₁ W₂ : Submodule K ((Fin b → K) × (Fin b → K))) :
    hypPerp (W₁ ⊓ W₂) = hypPerp W₁ ⊔ hypPerp W₂ := by
  have hle : hypPerp W₁ ⊔ hypPerp W₂ ≤ hypPerp (W₁ ⊓ W₂) := by
    refine sup_le ?_ ?_
    · intro u hu w hw; exact hu w hw.1
    · intro u hu w hw; exact hu w hw.2
  have hinf_eq : hypPerp W₁ ⊓ hypPerp W₂ = hypPerp (W₁ ⊔ W₂) := by
    ext u
    simp only [Submodule.mem_inf, hypPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ w hw
      rw [Submodule.mem_sup] at hw
      rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rw [map_add, h1 w₁ hw₁, h2 w₂ hw₂, add_zero]
    · intro h
      exact ⟨fun w hw => h w (Submodule.mem_sup_left hw),
        fun w hw => h w (Submodule.mem_sup_right hw)⟩
  have hdim_eq : finrank K ↥(hypPerp W₁ ⊔ hypPerp W₂) = finrank K ↥(hypPerp (W₁ ⊓ W₂)) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (hypPerp W₁) (hypPerp W₂)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    have h3 := finrank_add_finrank_hypPerp W₁
    have h4 := finrank_add_finrank_hypPerp W₂
    have h5 := finrank_add_finrank_hypPerp (W₁ ⊔ W₂)
    have h6 := finrank_add_finrank_hypPerp (W₁ ⊓ W₂)
    rw [hinf_eq] at h1
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim_eq).symm

/-! ### 3.1 Totally Isotropic Sheet Bounds, Pairwise Intersection, & Three-Disjoint Even-Dimension Obstruction -/

/-- Any affine sheet `z₀ + W` on which `hyperbolicQ K b` is constant (in particular `≡ 0` or `≡ 1`)
satisfies `W ≤ hypPerp W` and hence `finrank K W ≤ b`, over EVERY field `K`! -/
lemma hyperbolic_const_sheet_totally_isotropic {K : Type*} [Field K] {b : ℕ}
    (z₀ : (Fin b → K) × (Fin b → K))
    (W : Submodule K ((Fin b → K) × (Fin b → K))) (val : K)
    (hconst : ∀ w ∈ W, hyperbolicQ K b (z₀ + w) = val) :
    W ≤ hypPerp W ∧ finrank K W ≤ b := by
  have hQ0 : hyperbolicQ K b z₀ = val := by simpa using hconst 0 W.zero_mem
  have hiso : W ≤ hypPerp W := by
    intro u hu v hv
    have h1 : hyperbolicQ K b (z₀ + u) = val := hconst u hu
    have h2 : hyperbolicQ K b (z₀ + v) = val := hconst v hv
    have h3 : hyperbolicQ K b (z₀ + (u + v)) = val := hconst (u + v) (W.add_mem hu hv)
    rw [hyperbolicQ_add, hQ0] at h1 h2
    rw [hyperbolicQ_add, hQ0, map_add, hyperbolicQ_add] at h3
    linear_combination h3 - h1 - h2
  have hdim : finrank K W ≤ b := by
    have hle := Submodule.finrank_mono hiso
    have hsum := finrank_add_finrank_hypPerp W
    omega
  exact ⟨hiso, hdim⟩

/-- **General-Field Pairwise Nonempty Intersection of `b`-Sheets in `Q_b⁻¹(0)` (Every Field `K`):**
Over EVERY field `K` (finite or infinite, even or odd characteristic), any two `b`-dimensional
affine sheets contained in `Q_b⁻¹(0)` have **nonempty intersection**! -/
theorem hyperbolic_dim_b_sheets_nonempty_inter_general {K : Type*} [Field K] {b : ℕ}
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

/-- **`[KEY GEOMETRIC OBSTRUCTION]` Three Pairwise-Transverse Maximal Isotropic `b`-Subspaces Force `Even b`:**
Over **EVERY** field `K` (any characteristic), if three `b`-dimensional affine sheets passing
through a common point `z₀` lie in `Q_b⁻¹(0)` and meet pairwise ONLY at `z₀` (`W_i ⊓ W_j = ⊥`
for `i ≠ j`), then **`b` MUST BE EVEN**!
(Proof: `W₁ ⊕ W₂ = ⊤`, `W₃ = {(M v, v) : v ∈ W₂}` for a bijective `M : W₂ →ₗ W₁`, and
`B(v₁, v₂) := hyperbolicPolar K b (M v₁) v₂` is a nondegenerate alternating form on `W₂`, so
Section 0's `alternating_nondegenerate_even_finrank` forces `Even b`!) -/
theorem hyperbolic_three_disjoint_max_isotropic_even {K : Type*} [Field K] {b : ℕ}
    (z₀ : (Fin b → K) × (Fin b → K))
    (W₁ W₂ W₃ : Submodule K ((Fin b → K) × (Fin b → K)))
    (hd₁ : finrank K W₁ = b) (hd₂ : finrank K W₂ = b) (hd₃ : finrank K W₃ = b)
    (hQ₁ : ∀ w ∈ W₁, hyperbolicQ K b (z₀ + w) = 0)
    (hQ₂ : ∀ w ∈ W₂, hyperbolicQ K b (z₀ + w) = 0)
    (hQ₃ : ∀ w ∈ W₃, hyperbolicQ K b (z₀ + w) = 0)
    (h12 : W₁ ⊓ W₂ = ⊥) (h13 : W₁ ⊓ W₃ = ⊥) (h23 : W₂ ⊓ W₃ = ⊥) :
    Even b := by
  classical
  have hdimAmb : finrank K ((Fin b → K) × (Fin b → K)) = 2 * b := by
    rw [Module.finrank_prod]; simp; omega
  have hiso₁ := (hyperbolic_const_sheet_totally_isotropic z₀ W₁ 0 hQ₁).1
  have hsup12 : W₁ ⊔ W₂ = ⊤ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [h12, finrank_bot, add_zero, hd₁, hd₂] at h
    exact Submodule.eq_top_of_finrank_eq (by rw [hdimAmb]; omega)
  -- The linear map `addMap : W₁ × W₂ →ₗ Amb`, `(u, v) ↦ u + v`, is bijective!
  let addMap : (W₁ × W₂) →ₗ[K] ((Fin b → K) × (Fin b → K)) :=
    { toFun := fun uv => uv.1.1 + uv.2.1
      map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add] }
  have hadd_inj : Function.Injective addMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ huv
    have hsum0 : u + v = 0 := huv
    have hu_eq : u = -v := eq_neg_of_add_eq_zero_left hsum0
    have hu_inf : u ∈ W₁ ⊓ W₂ := ⟨hu, hu_eq ▸ W₂.neg_mem hv⟩
    rw [h12, Submodule.mem_bot] at hu_inf
    have hv0 : v = 0 := by rw [hu_inf, zero_add] at hsum0; exact hsum0
    ext <;> simp [hu_inf, hv0]
  have hadd_surj : Function.Surjective addMap := by
    intro z
    have hz : z ∈ W₁ ⊔ W₂ := by rw [hsup12]; trivial
    rw [Submodule.mem_sup] at hz
    rcases hz with ⟨u, hu, v, hv, rfl⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  let eSplit : ((Fin b → K) × (Fin b → K)) ≃ₗ[K] (W₁ × W₂) :=
    (LinearEquiv.ofBijective addMap ⟨hadd_inj, hadd_surj⟩).symm
  have heSplit_sum : ∀ z, (eSplit z).1.1 + (eSplit z).2.1 = z := fun z =>
    (LinearEquiv.ofBijective addMap ⟨hadd_inj, hadd_surj⟩).apply_symm_apply z
  -- Project `W₃` onto `W₂` via `p₂`: injective since `W₁ ⊓ W₃ = ⊥`, hence bijective (equal dim `b`)!
  let p₂ : W₃ →ₗ[K] W₂ := (LinearMap.snd K W₁ W₂).comp (eSplit.toLinearMap.comp W₃.subtype)
  have hp₂_inj : Function.Injective p₂ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨z, hz⟩ hp0
    have hz2 : (eSplit z).2.1 = 0 := congrArg Subtype.val hp0
    have hz1 : (eSplit z).1.1 = z := by
      have h := heSplit_sum z; rw [hz2, add_zero] at h; exact h
    have hz_inf : z ∈ W₁ ⊓ W₃ := ⟨hz1 ▸ (eSplit z).1.2, hz⟩
    rw [h13, Submodule.mem_bot] at hz_inf
    exact Subtype.ext hz_inf
  have hp₂_surj : Function.Surjective p₂ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hd₃, hd₂])).mp hp₂_inj
  let e32 : W₂ ≃ₗ[K] W₃ := (LinearEquiv.ofBijective p₂ ⟨hp₂_inj, hp₂_surj⟩).symm
  -- Define `M : W₂ →ₗ[K] W₁` by `M v = (eSplit (e32 v).1).1`, so `(M v).1 + v.1 = (e32 v).1 ∈ W₃`!
  let M : W₂ →ₗ[K] W₁ :=
    (LinearMap.fst K W₁ W₂).comp (eSplit.toLinearMap.comp (W₃.subtype.comp e32.toLinearMap))
  have hM_sum : ∀ v : W₂, (M v).1 + v.1 = (e32 v).1 := fun v => by
    have h2 : (eSplit (e32 v).1).2 = v :=
      (LinearEquiv.ofBijective p₂ ⟨hp₂_inj, hp₂_surj⟩).apply_symm_apply v
    calc (M v).1 + v.1
        = (eSplit (e32 v).1).1.1 + (eSplit (e32 v).1).2.1 := by rw [h2]; rfl
      _ = (e32 v).1 := heSplit_sum (e32 v).1
  -- Define bilinear form `B : W₂ →ₗ W₂ →ₗ K` by `B v₁ v₂ = hyperbolicPolar K b (M v₁).1 v₂.1`!
  let B : W₂ →ₗ[K] W₂ →ₗ[K] K :=
    { toFun := fun v₁ => (hyperbolicPolar K b (M v₁).1).comp W₂.subtype
      map_add' := fun v₁ v₂ => by
        apply LinearMap.ext; intro w
        change hyperbolicPolar K b (M (v₁ + v₂)).1 w.1 =
          hyperbolicPolar K b (M v₁).1 w.1 + hyperbolicPolar K b (M v₂).1 w.1
        rw [map_add, Submodule.coe_add, map_add, LinearMap.add_apply]
      map_smul' := fun c v => by
        apply LinearMap.ext; intro w
        change hyperbolicPolar K b (M (c • v)).1 w.1 = c * hyperbolicPolar K b (M v).1 w.1
        rw [map_smul, SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] }
  -- Check `B` is alternating (`∀ v : W₂, B v v = 0`) using `Q(z₀ + M v + v) = 0`!
  have hQz₀ : hyperbolicQ K b z₀ = 0 := by simpa using hQ₁ 0 W₁.zero_mem
  have hB_alt : ∀ v : W₂, B v v = 0 := by
    intro v
    change hyperbolicPolar K b (M v).1 v.1 = 0
    have h1 := hQ₁ (M v).1 (M v).2
    have h2 := hQ₂ v.1 v.2
    have h3 := hQ₃ ((M v).1 + v.1) (by rw [hM_sum v]; exact (e32 v).2)
    rw [hyperbolicQ_add, hQz₀, zero_add] at h1 h2
    rw [hyperbolicQ_add, hQz₀, zero_add, map_add, hyperbolicQ_add] at h3
    linear_combination h3 - h1 - h2
  -- Check `B` is nondegenerate (`∀ v₁, (∀ v₂, B v₁ v₂ = 0) → v₁ = 0`)!
  have hB_nd : ∀ v₁ : W₂, (∀ v₂ : W₂, B v₁ v₂ = 0) → v₁ = 0 := by
    intro v₁ hv₁
    have hM_zero_amb : ∀ z : (Fin b → K) × (Fin b → K), hyperbolicPolar K b (M v₁).1 z = 0 := by
      intro z
      rw [← heSplit_sum z, map_add]
      have h1 : hyperbolicPolar K b (M v₁).1 (eSplit z).1.1 = 0 := hiso₁ (M v₁).2 _ (eSplit z).1.2
      have h2 : hyperbolicPolar K b (M v₁).1 (eSplit z).2.1 = 0 := hv₁ (eSplit z).2
      rw [h1, h2, add_zero]
    have hMv₁ : (M v₁).1 = 0 := hyperbolicPolar_nondegen (M v₁).1 hM_zero_amb
    have hv1_in3 : v₁.1 ∈ W₃ := by
      have h := hM_sum v₁
      rw [hMv₁, zero_add] at h
      rw [h]; exact (e32 v₁).2
    have hv1_inf : v₁.1 ∈ W₂ ⊓ W₃ := ⟨v₁.2, hv1_in3⟩
    rw [h23, Submodule.mem_bot] at hv1_inf
    exact Subtype.ext hv1_inf
  exact alternating_nondegenerate_even_finrank b hd₂ B hB_alt hB_nd

/-! ### 3.2 Exact `|Q_b⁻¹(0)|` Count & Universal Odd-`b` Cover Lower Bound (`≥ q^{b-1} + 2`, Every `𝔽_q`) -/

open Classical in
/-- Exact cardinality `|Q_b⁻¹(0)| = q^(b-1) * (q^b + q - 1)` over EVERY finite field `K` (`1 ≤ b`),
proved in 15 elementary lines without character sums! -/
theorem hyperbolic_fiber0_card_general {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b) :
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
        rw [Fintype.card_subtype]
        rfl
      rw [hcard_filt, hcard_ker]
  -- Sum over `y : Fin b → K` using `Finset.card_filter` and `Fintype.sum_prod_type`!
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

/-- **`[HEADLINE B2.1 — UNIVERSAL ODD-b HYPERBOLIC ZERO-FIBER COVER LOWER BOUND OVER EVERY 𝔽_q]`:**
For EVERY finite field `K` (`q = |K|`) and EVERY **odd** `b = 2k + 1 ≥ 3`, ANY cover of
`Q_b⁻¹(0) ⊆ K^b × K^b` by affine sheets contained in `Q_b⁻¹(0)` has size
**AT LEAST `|K|^{b - 1} + 2`** (strictly beating the counting floor `|K|^{b - 1} + 1` achieved by
Kerdock spreads at even `b`!)! -/
theorem hyperbolic_odd_fiber0_cover_lb_general {K : Type*} [Field K] [Fintype K] {b : ℕ}
    (hb : 3 ≤ b) (hodd : Odd b)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin b → K) × (Fin b → K))
    (W : ι → Submodule K ((Fin b → K) × (Fin b → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K b (z α + w) = 0)
    (hcover : ∀ p : (Fin b → K) × (Fin b → K),
      hyperbolicQ K b p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    Fintype.card K ^ (b - 1) + 2 ≤ I.card := by
  classical
  let q := Fintype.card K
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : 0 < q := by omega
  let N : ℕ := q ^ (b - 1) + 1
  have hqbm1_ge4 : 4 ≤ q ^ (b - 1) := by
    have h1 : 4 ≤ q ^ 2 := by
      have : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge2 2
      norm_num at this; exact this
    have h2 : q ^ 2 ≤ q ^ (b - 1) := Nat.pow_le_pow_right hq_pos (by omega)
    omega
  have hN_ge5 : 5 ≤ N := by dsimp only [N]; omega
  let F0 : Finset ((Fin b → K) × (Fin b → K)) :=
    Finset.univ.filter (fun p => hyperbolicQ K b p = 0)
  have hF0_card : F0.card = q ^ (b - 1) * (q ^ b + q - 1) :=
    hyperbolic_fiber0_card_general (by omega)
  have hqb_eq : q ^ b = q ^ (b - 1) * q := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
  have hF0_N : F0.card + (N - 1) = N * q ^ b := by
    have hZ : ((F0.card + (N - 1) : ℕ) : ℤ) = ((N * q ^ b : ℕ) : ℤ) := by
      rw [hF0_card]
      have h1 : 1 ≤ q ^ b + q := by
        have := Nat.one_le_pow b q hq_pos; omega
      have h2 : 1 ≤ N := by omega
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_mul]
      dsimp only [N]; rw [hqb_eq]; push_cast; ring
    exact_mod_cast hZ
  -- Sheet finsets `S α ⊆ F0` of exact size `q ^ (finrank K (W α))`.
  let S : ι → Finset ((Fin b → K) × (Fin b → K)) :=
    fun α => Finset.univ.filter (fun p => p ∈ affineSheetSet (z α) (W α))
  have hS_sub : ∀ α ∈ I, S α ⊆ F0 := by
    intro α hα p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ p, ?_⟩
    have hrew : z α + (p - z α) = p := add_sub_cancel (z α) p
    rw [← hrew]; exact hin α hα (p - z α) hp.2
  have hS_card : ∀ α : ι, (S α).card = q ^ finrank K (W α) := by
    intro α
    have heq : S α = Finset.univ.image (fun w : W α => z α + w.1) := by
      ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hp => ⟨⟨p - z α, hp⟩, add_sub_cancel (z α) p⟩,
        fun ⟨w, hw⟩ => by change p - z α ∈ W α; rw [← hw]; simp [w.2]⟩
    rw [heq, Finset.card_image_of_injective _ (fun w₁ w₂ h => Subtype.ext (add_left_cancel h)),
      Finset.card_univ, Module.card_eq_pow_finrank (K := K) (V := W α)]
  have hdim_le_b : ∀ α ∈ I, finrank K (W α) ≤ b := fun α hα =>
    (hyperbolic_const_sheet_totally_isotropic (z α) (W α) 0 (hin α hα)).2
  have hcov_sub : F0 ⊆ I.biUnion S := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨α, hα, hmem⟩ := hcover p hp.2
    exact Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hmem⟩⟩
  -- Suppose for contradiction `I.card ≤ N`!
  by_contra hlt; push Not at hlt
  have hI_le : I.card ≤ N := by
    change I.card ≤ Fintype.card K ^ (b - 1) + 1
    omega
  -- Step 1: Show `I.card = N`!
  have hI_eq : I.card = N := by
    by_contra hne
    have hI_lt : I.card ≤ N - 1 := by omega
    have hsum_le : F0.card ≤ (N - 1) * q ^ b := by
      calc F0.card ≤ (I.biUnion S).card := Finset.card_le_card hcov_sub
        _ ≤ ∑ α ∈ I, (S α).card := Finset.card_biUnion_le
        _ ≤ ∑ _α ∈ I, q ^ b := Finset.sum_le_sum fun α hα => by
            rw [hS_card α]; exact Nat.pow_le_pow_right hq_pos (hdim_le_b α hα)
        _ = I.card * q ^ b := by simp
        _ ≤ (N - 1) * q ^ b := Nat.mul_le_mul_right _ hI_lt
    have hqb_gt : N - 1 < q ^ b := by
      have hN1 : N - 1 = q ^ (b - 1) := by dsimp only [N]; omega
      rw [hN1, hqb_eq]
      have : 0 < q ^ (b - 1) := pow_pos hq_pos _
      nlinarith
    have hN_mul : N * q ^ b = (N - 1) * q ^ b + q ^ b := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, add_mul, one_mul]
    omega
  -- Step 2: Show EVERY `α ∈ I` has `finrank K (W α) = b`!
  have hall_dim_b : ∀ α ∈ I, finrank K (W α) = b := by
    intro α₀ hα₀
    by_contra hne_b
    have hdim0 : finrank K (W α₀) ≤ b - 1 := by have := hdim_le_b α₀ hα₀; omega
    have hS0 : (S α₀).card ≤ q ^ (b - 1) := by
      rw [hS_card α₀]; exact Nat.pow_le_pow_right hq_pos hdim0
    have h2qb : 2 * q ^ (b - 1) ≤ q ^ b := by rw [hqb_eq]; nlinarith
    by_cases hother : ∃ α₁ ∈ I.erase α₀, finrank K (W α₁) ≤ b - 1
    · obtain ⟨α₁, hα₁_er, hdim1⟩ := hother
      have hα₁_mem : α₁ ∈ I := Finset.mem_of_mem_erase hα₁_er
      have hne01 : α₁ ≠ α₀ := Finset.ne_of_mem_erase hα₁_er
      have hS1 : (S α₁).card ≤ q ^ (b - 1) := by
        rw [hS_card α₁]; exact Nat.pow_le_pow_right hq_pos hdim1
      have hsum_le : ∑ α ∈ I, (S α).card ≤ 2 * q ^ (b - 1) + (N - 2) * q ^ b := by
        rw [← Finset.add_sum_erase _ _ hα₀, ← Finset.add_sum_erase _ _ hα₁_er]
        have hrest : ∑ α ∈ (I.erase α₀).erase α₁, (S α).card ≤ (N - 2) * q ^ b := by
          calc ∑ α ∈ (I.erase α₀).erase α₁, (S α).card
              ≤ ∑ _α ∈ (I.erase α₀).erase α₁, q ^ b := Finset.sum_le_sum fun α hα => by
                  rw [hS_card α]
                  exact Nat.pow_le_pow_right hq_pos
                    (hdim_le_b α (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hα)))
            _ = ((I.erase α₀).erase α₁).card * q ^ b := by simp
            _ = (N - 2) * q ^ b := by
                rw [Finset.card_erase_of_mem hα₁_er, Finset.card_erase_of_mem hα₀, hI_eq]; rfl
        omega
      have hcov_le : F0.card ≤ ∑ α ∈ I, (S α).card :=
        le_trans (Finset.card_le_card hcov_sub) Finset.card_biUnion_le
      have hN_split : N * q ^ b = (N - 2) * q ^ b + 2 * q ^ b := by
        conv_lhs => rw [show N = (N - 2) + 2 by omega, add_mul]
      have h3lt : 3 * q ^ (b - 1) < 2 * q ^ b := by rw [hqb_eq]; nlinarith
      have hN1 : N - 1 = q ^ (b - 1) := by dsimp only [N]; omega
      omega
    · push Not at hother
      -- Every `α ∈ I.erase α₀` has `finrank = b`! Pick two distinct `α₁, α₂ ∈ I.erase α₀`!
      have her_card : (I.erase α₀).card = N - 1 := by
        rw [Finset.card_erase_of_mem hα₀, hI_eq]
      obtain ⟨α₁, hα₁_er⟩ := Finset.card_pos.mp (by omega : 0 < (I.erase α₀).card)
      obtain ⟨α₂, hα₂_er⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hα₁_er, her_card]; omega : 0 < ((I.erase α₀).erase α₁).card)
      have hα₁ : α₁ ∈ I := Finset.mem_of_mem_erase hα₁_er
      have hα₂_er' : α₂ ∈ I.erase α₀ := Finset.mem_of_mem_erase hα₂_er
      have hα₂ : α₂ ∈ I := Finset.mem_of_mem_erase hα₂_er'
      have hne12 : α₂ ≠ α₁ := Finset.ne_of_mem_erase hα₂_er
      have hd1 : finrank K (W α₁) = b := le_antisymm (hdim_le_b α₁ hα₁) (by have := hother α₁ hα₁_er; omega)
      have hd2 : finrank K (W α₂) = b := le_antisymm (hdim_le_b α₂ hα₂) (by have := hother α₂ hα₂_er'; omega)
      obtain ⟨p₀, hp₁, hp₂⟩ := hyperbolic_dim_b_sheets_nonempty_inter_general
        (z α₁) (z α₂) (W α₁) (W α₂) hd1 hd2 (hin α₁ hα₁) (hin α₂ hα₂)
      -- Since `p₀ ∈ S α₁ ∩ S α₂`, `(I.biUnion S).card + 1 ≤ ∑ α ∈ I, (S α).card`!
      have hstrict : (I.biUnion S).card + 1 ≤ ∑ α ∈ I, (S α).card := by
        let m : ((Fin b → K) × (Fin b → K)) → ℕ := fun p => (I.filter (fun α => p ∈ S α)).card
        have hsum_m : ∑ p ∈ I.biUnion S, m p = ∑ α ∈ I, (S α).card := by
          simp only [m, Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α hα => ?_
          rw [← Finset.card_filter]
          congr 1; ext p
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun h => h.2, fun h => ⟨⟨α, hα, h⟩, h⟩⟩
        have hm_ge1 : ∀ p ∈ I.biUnion S, 1 ≤ m p := by
          intro p hp
          obtain ⟨α, hα, hpα⟩ := Finset.mem_biUnion.mp hp
          exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hpα⟩⟩
        have hp₀_mem : p₀ ∈ I.biUnion S :=
          Finset.mem_biUnion.mpr ⟨α₁, hα₁, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₁⟩⟩
        have hm_p₀ : 2 ≤ m p₀ := by
          have hsub2 : ({α₁, α₂} : Finset ι) ⊆ I.filter (fun α => p₀ ∈ S α) := by
            intro α hα
            rw [Finset.mem_insert, Finset.mem_singleton] at hα
            rcases hα with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hα₁, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₁⟩⟩
            · exact Finset.mem_filter.mpr ⟨hα₂, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₂⟩⟩
          calc 2 = ({α₁, α₂} : Finset ι).card := (Finset.card_pair hne12.symm).symm
            _ ≤ m p₀ := Finset.card_le_card hsub2
        have hsum_ge : (I.biUnion S).card + 1 ≤ ∑ p ∈ I.biUnion S, m p := by
          rw [← Finset.add_sum_erase _ _ hp₀_mem]
          have hrest : ((I.biUnion S).erase p₀).card ≤ ∑ p ∈ (I.biUnion S).erase p₀, m p := by
            calc ((I.biUnion S).erase p₀).card = ∑ _p ∈ (I.biUnion S).erase p₀, 1 := by simp
              _ ≤ ∑ p ∈ (I.biUnion S).erase p₀, m p :=
                  Finset.sum_le_sum fun p hp => hm_ge1 p (Finset.mem_of_mem_erase hp)
          have her := Finset.card_erase_of_mem hp₀_mem
          have hpos : 1 ≤ (I.biUnion S).card := Finset.card_pos.mpr ⟨p₀, hp₀_mem⟩
          omega
        omega
      have hsum_ub : ∑ α ∈ I, (S α).card ≤ q ^ (b - 1) + (N - 1) * q ^ b := by
        rw [← Finset.add_sum_erase _ _ hα₀]
        have hrest : ∑ α ∈ I.erase α₀, (S α).card = (N - 1) * q ^ b := by
          have hcongr : ∀ α ∈ I.erase α₀, (S α).card = q ^ b := fun α hα => by
            rw [hS_card α]
            have := hother α hα; have := hdim_le_b α (Finset.mem_of_mem_erase hα)
            congr 1; omega
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, her_card]
        omega
      have hcov_le : F0.card ≤ (I.biUnion S).card := Finset.card_le_card hcov_sub
      have hN_split : N * q ^ b = (N - 1) * q ^ b + q ^ b := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, add_mul, one_mul]
      have hN1 : N - 1 = q ^ (b - 1) := by dsimp only [N]; omega
      omega
  -- Step 3: Exact overlap-budget star collapse!
  let m : ((Fin b → K) × (Fin b → K)) → ℕ := fun p => (I.filter (fun α => p ∈ S α)).card
  let d : ((Fin b → K) × (Fin b → K)) → ℕ := fun p => m p - 1
  have hm_ge1 : ∀ p ∈ F0, 1 ≤ m p := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨α, hα, hpα⟩ := hcover p hp.2
    exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpα⟩⟩⟩
  have hsum_m : ∑ p ∈ F0, m p = N * q ^ b := by
    simp only [m, Finset.card_filter]
    rw [Finset.sum_comm]
    have hcongr : ∀ α ∈ I, (∑ p ∈ F0, if p ∈ S α then 1 else 0) = q ^ b := fun α hα => by
      rw [← Finset.card_filter]
      have hfilt : F0.filter (fun p => p ∈ S α) = S α := by
        ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hp => hS_sub α hα hp
      rw [hfilt, hS_card α, hall_dim_b α hα]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hI_eq]
  have hsum_d : ∑ p ∈ F0, d p = N - 1 := by
    have hadd : (∑ p ∈ F0, d p) + F0.card = ∑ p ∈ F0, m p := by
      calc (∑ p ∈ F0, d p) + F0.card = ∑ p ∈ F0, (d p + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ p ∈ F0, m p := Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hm_ge1 p hp)
    omega
  -- Double-count ordered distinct sheet intersections `∑_{α ≠ β} |S α ∩ S β|`!
  have hpairs_lb : N * (N - 1) ≤ ∑ p ∈ F0, m p * (m p - 1) := by
    have h1 : N * (N - 1) ≤ ∑ α ∈ I, ∑ β ∈ I.erase α, (S α ∩ S β).card := by
      have hle : ∑ α ∈ I, ∑ β ∈ I.erase α, 1 ≤ ∑ α ∈ I, ∑ β ∈ I.erase α, (S α ∩ S β).card := by
        refine Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => ?_
        have hβI : β ∈ I := Finset.mem_of_mem_erase hβ
        obtain ⟨p, hp1, hp2⟩ := hyperbolic_dim_b_sheets_nonempty_inter_general
          (z α) (z β) (W α) (W β) (hall_dim_b α hα) (hall_dim_b β hβI) (hin α hα) (hin β hβI)
        exact Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp2⟩⟩⟩
      have hlhs : ∑ α ∈ I, ∑ _β ∈ I.erase α, 1 = N * (N - 1) := by
        have hcongr : ∀ α ∈ I, (∑ _β ∈ I.erase α, 1) = N - 1 := fun α hα => by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hα, hI_eq]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hI_eq]
      rwa [hlhs] at hle
    have h2 : ∑ α ∈ I, ∑ β ∈ I.erase α, (S α ∩ S β).card = ∑ p ∈ F0, m p * (m p - 1) := by
      have hrew : ∀ α ∈ I, ∀ β ∈ I.erase α,
          (S α ∩ S β).card = ∑ p ∈ F0, if p ∈ S α ∧ p ∈ S β then 1 else 0 := fun α hα β _ => by
        rw [← Finset.card_filter]
        congr 1; ext p; simp only [Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun h => ⟨hS_sub α hα h.1, h⟩, fun h => h.2⟩
      calc ∑ α ∈ I, ∑ β ∈ I.erase α, (S α ∩ S β).card
          = ∑ α ∈ I, ∑ β ∈ I.erase α, ∑ p ∈ F0, if p ∈ S α ∧ p ∈ S β then 1 else 0 :=
              Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => hrew α hα β hβ
        _ = ∑ α ∈ I, ∑ p ∈ F0, ∑ β ∈ I.erase α, if p ∈ S α ∧ p ∈ S β then 1 else 0 :=
              Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = ∑ p ∈ F0, ∑ α ∈ I, ∑ β ∈ I.erase α, if p ∈ S α ∧ p ∈ S β then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ p ∈ F0, m p * (m p - 1) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              have hinner : ∀ α ∈ I,
                  (∑ β ∈ I.erase α, if p ∈ S α ∧ p ∈ S β then 1 else 0) =
                  if p ∈ S α then m p - 1 else 0 := by
                intro α hα
                by_cases hpα : p ∈ S α
                · simp only [hpα, true_and, ↓reduceIte, ← Finset.card_filter]
                  have hfilt : (I.erase α).filter (fun β => p ∈ S β) =
                      (I.filter (fun β => p ∈ S β)).erase α := by
                    ext β; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
                  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hα, hpα⟩)]
                · simp [hpα]
              rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    omega
  -- Compare `∑ d(p)²` with `(∑ d(p))² = (N - 1)²`!
  have hsum_dsq_ge : (N - 1) * (N - 1) ≤ ∑ p ∈ F0, d p * d p := by
    have hm_eq : ∀ p ∈ F0, m p * (m p - 1) = d p * d p + d p := fun p hp => by
      have hm1 : m p = d p + 1 := (Nat.sub_add_cancel (hm_ge1 p hp)).symm
      rw [hm1]; change (d p + 1) * d p = d p * d p + d p; ring
    have hsplit : ∑ p ∈ F0, m p * (m p - 1) = (∑ p ∈ F0, d p * d p) + ∑ p ∈ F0, d p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hm_eq
    have hmul_id : N * (N - 1) = (N - 1) * (N - 1) + (N - 1) := by
      have hN1 : (N - 1) + 1 = N := by omega
      calc N * (N - 1) = ((N - 1) + 1) * (N - 1) := by rw [hN1]
        _ = (N - 1) * (N - 1) + (N - 1) := by ring
    omega
  have hsq_expand : (∑ p ∈ F0, d p) * (∑ p ∈ F0, d p) =
      (∑ p ∈ F0, d p * d p) + ∑ p ∈ F0, ∑ p' ∈ F0.erase p, d p * d p' := by
    rw [Finset.sum_mul]
    have hstep : ∀ p ∈ F0, d p * (∑ p' ∈ F0, d p') =
        d p * d p + ∑ p' ∈ F0.erase p, d p * d p' := fun p hp => by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hp]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  have hcross_zero : ∑ p ∈ F0, ∑ p' ∈ F0.erase p, d p * d p' = 0 := by
    rw [hsum_d] at hsq_expand; omega
  -- Extract the unique common point `z₀ ∈ F0` with `d z₀ = N - 1` and `∀ p ≠ z₀, d p = 0`!
  have hex_z₀ : ∃ z₀ ∈ F0, d z₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have : ∑ p ∈ F0, d p = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨z₀, hz₀_F0, hdz₀_ne⟩ := hex_z₀
  have hd_other_zero : ∀ p ∈ F0, p ≠ z₀ → d p = 0 := by
    intro p hpF hpne
    have houter : (∑ p' ∈ F0.erase z₀, d z₀ * d p') = 0 :=
      (Finset.sum_eq_zero_iff.mp hcross_zero) z₀ hz₀_F0
    have hprod : d z₀ * d p = 0 :=
      (Finset.sum_eq_zero_iff.mp houter) p (Finset.mem_erase.mpr ⟨hpne, hpF⟩)
    exact (mul_eq_zero.mp hprod).resolve_left hdz₀_ne
  have hdz₀_eq : d z₀ = N - 1 := by
    rw [← hsum_d, ← Finset.add_sum_erase _ _ hz₀_F0]
    have hrest : ∑ p ∈ F0.erase z₀, d p = 0 :=
      Finset.sum_eq_zero fun p hp => hd_other_zero p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
    omega
  have hmz₀_eq : m z₀ = I.card := by
    have := hm_ge1 z₀ hz₀_F0
    dsimp only [d] at hdz₀_eq; omega
  -- Hence EVERY `α ∈ I` contains `z₀` (so `z α + W α = z₀ + W α`), and `W α ⊓ W β = ⊥` for `α ≠ β`!
  have hz₀_in_all : ∀ α ∈ I, z₀ ∈ S α := by
    have hfilt_eq : I.filter (fun α => z₀ ∈ S α) = I := by
      have hcard_eq : (I.filter (fun α => z₀ ∈ S α)).card = I.card := hmz₀_eq
      exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ I) (by omega)
    intro α hα
    rw [← hfilt_eq] at hα
    exact (Finset.mem_filter.mp hα).2
  have hQ_z₀ : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K b (z₀ + w) = 0 := by
    intro α hα w hw
    have hz0α : z₀ - z α ∈ W α := (Finset.mem_filter.mp (hz₀_in_all α hα)).2
    have hrew : z₀ + w = z α + ((z₀ - z α) + w) := by abel
    rw [hrew]
    exact hin α hα _ (W α |>.add_mem hz0α hw)
  have hdisj_W : ∀ α ∈ I, ∀ β ∈ I, α ≠ β → W α ⊓ W β = ⊥ := by
    intro α hα β hβ hne
    rw [Submodule.eq_bot_iff]
    intro w ⟨hwα, hwβ⟩
    by_contra hw0
    let p := z₀ + w
    have hp_ne : p ≠ z₀ := fun h => hw0 (by
      have : z₀ + w = z₀ + 0 := by simpa [p] using h
      exact add_left_cancel this)
    have hp_F0 : p ∈ F0 := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hQ_z₀ α hα w hwα⟩
    have hp_Sα : p ∈ S α := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
      change (z₀ + w) - z α ∈ W α
      have h1 : z₀ - z α ∈ W α := (Finset.mem_filter.mp (hz₀_in_all α hα)).2
      have hrew : (z₀ + w) - z α = (z₀ - z α) + w := by abel
      rw [hrew]; exact (W α).add_mem h1 hwα
    have hp_Sβ : p ∈ S β := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
      change (z₀ + w) - z β ∈ W β
      have h1 : z₀ - z β ∈ W β := (Finset.mem_filter.mp (hz₀_in_all β hβ)).2
      have hrew : (z₀ + w) - z β = (z₀ - z β) + w := by abel
      rw [hrew]; exact (W β).add_mem h1 hwβ
    have hmp_ge2 : 2 ≤ m p := by
      have hsub2 : ({α, β} : Finset ι) ⊆ I.filter (fun γ => p ∈ S γ) := by
        intro γ hγ; rw [Finset.mem_insert, Finset.mem_singleton] at hγ
        rcases hγ with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hα, hp_Sα⟩
        · exact Finset.mem_filter.mpr ⟨hβ, hp_Sβ⟩
      calc 2 = ({α, β} : Finset ι).card := (Finset.card_pair hne).symm
        _ ≤ m p := Finset.card_le_card hsub2
    have hdp0 : d p = 0 := hd_other_zero p hp_F0 hp_ne
    dsimp only [d] at hdp0; omega
  -- Step 4: Pick 3 pairwise distinct `α₁, α₂, α₃ ∈ I` (`|I| = N ≥ 5 ≥ 3`) and derive `Even b`!
  obtain ⟨α₁, hα₁⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  obtain ⟨α₂, hα₂'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hα₁]; omega : 0 < (I.erase α₁).card)
  obtain ⟨α₃, hα₃'⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hα₂', Finset.card_erase_of_mem hα₁]; omega :
    0 < ((I.erase α₁).erase α₂).card)
  have hα₂ : α₂ ∈ I := Finset.mem_of_mem_erase hα₂'
  have hα₃ : α₃ ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hα₃')
  have h12 : α₁ ≠ α₂ := (Finset.ne_of_mem_erase hα₂').symm
  have h13 : α₁ ≠ α₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα₃')).symm
  have h23 : α₂ ≠ α₃ := (Finset.ne_of_mem_erase hα₃').symm
  have heven : Even b := hyperbolic_three_disjoint_max_isotropic_even z₀ (W α₁) (W α₂) (W α₃)
    (hall_dim_b α₁ hα₁) (hall_dim_b α₂ hα₂) (hall_dim_b α₃ hα₃)
    (hQ_z₀ α₁ hα₁) (hQ_z₀ α₂ hα₂) (hQ_z₀ α₃ hα₃)
    (hdisj_W α₁ hα₁ α₂ hα₂ h12) (hdisj_W α₁ hα₁ α₃ hα₃ h13) (hdisj_W α₂ hα₂ α₃ hα₃ h23)
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-! ### 3.3 Pure-`ℤ` Walsh Bound for `Q_b⁻¹(1)` & Odd-`b` Full-Cube Lower Bound (`≥ 3 · 2^{b-1} + 1`) -/

/-- Exact Walsh sum `∑_{x,y ∈ 𝔽₂^b} (-1)^{x·y} = 2^b` in pure `ℤ` (no complex characters!). -/
lemma ip_f2_walsh_sum_eq_pow (b : ℕ) :
    (∑ z : (Fin b → ZMod 2) × (Fin b → ZMod 2), z2Sign (hyperbolicQ (ZMod 2) b z)) =
      (2 ^ b : ℤ) := by
  classical
  rw [Fintype.sum_prod_type_right]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin b → ZMod 2))]
  have h0 : (∑ x : Fin b → ZMod 2, z2Sign (hyperbolicQ (ZMod 2) b (x, 0))) = (2 ^ b : ℤ) := by
    simp [hyperbolicQ, z2Sign]
  have hrest : ∑ y ∈ Finset.univ.erase (0 : Fin b → ZMod 2),
      ∑ x : Fin b → ZMod 2, z2Sign (hyperbolicQ (ZMod 2) b (x, y)) = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
    let L : (Fin b → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => dotProduct x y
        map_add' := fun _ _ => add_dotProduct _ _ _
        map_smul' := fun _ _ => by simp [smul_dotProduct] }
    have hLne : L ≠ 0 := by
      intro h0
      apply hy0; funext i
      have hi := LinearMap.congr_fun h0 (Pi.single i 1)
      simpa [L, single_dotProduct] using hi
    exact sum_z2Sign_linear_eq_zero L hLne
  rw [h0, hrest, add_zero]

/-- **Pure-`ℤ` Walsh Proof that Every Affine Sheet in `Q_b⁻¹(1) ⊆ 𝔽₂^{2b}` Has `finrank ≤ b - 1`:** -/
theorem ip_f2_fiber1_dim_le_pred_walsh {b : ℕ} (hb : 1 ≤ b)
    (z₀ : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (h1 : ∀ w ∈ W, hyperbolicQ (ZMod 2) b (z₀ + w) = 1) :
    finrank (ZMod 2) W ≤ b - 1 := by
  classical
  have hiso := hyperbolic_const_sheet_totally_isotropic z₀ W 1 h1
  have hle_b : finrank (ZMod 2) W ≤ b := hiso.2
  by_contra hgt; push Not at hgt
  have hdim_b : finrank (ZMod 2) W = b := by omega
  have hperp_eq : hypPerp W = W :=
    (Submodule.eq_of_le_of_finrank_eq hiso.1 (by have := finrank_add_finrank_hypPerp W; omega)).symm
  have hQz₀ : hyperbolicQ (ZMod 2) b z₀ = 1 := by simpa using h1 0 W.zero_mem
  have hQw_eq : ∀ w ∈ W, hyperbolicQ (ZMod 2) b w = hyperbolicPolar (ZMod 2) b z₀ w := by
    intro w hw
    have hw1 := h1 w hw
    rw [hyperbolicQ_add, hQz₀] at hw1
    have h0 : hyperbolicPolar (ZMod 2) b z₀ w + hyperbolicQ (ZMod 2) b w = 0 := by
      have := congrArg (· + (1 : ZMod 2)) hw1
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      calc hyperbolicPolar (ZMod 2) b z₀ w + hyperbolicQ (ZMod 2) b w
          = (1 + hyperbolicPolar (ZMod 2) b z₀ w + hyperbolicQ (ZMod 2) b w) + 1 := by
              have h11' : (1 : ZMod 2) + 1 = 0 := h11; linear_combination -h11'
        _ = 1 + 1 := by rw [hw1]
        _ = 0 := h11
    calc hyperbolicQ (ZMod 2) b w
        = hyperbolicPolar (ZMod 2) b z₀ w + (hyperbolicPolar (ZMod 2) b z₀ w + hyperbolicQ (ZMod 2) b w) := by
            have := zmod2_add_self (hyperbolicPolar (ZMod 2) b z₀ w); linear_combination -this
      _ = hyperbolicPolar (ZMod 2) b z₀ w := by rw [h0, add_zero]
  have hcardW : (Fintype.card W : ℤ) = (2 ^ b : ℤ) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card, hdim_b]; push_cast; rfl
  -- Average `∑ z, z2Sign (Q z)` over `w ∈ W`: gives `(2^b) * (2^b) = -(2^b * 2^b)`!
  have havg : (Fintype.card W : ℤ) * (2 ^ b : ℤ) = -((Fintype.card W : ℤ) * (Fintype.card W : ℤ)) := by
    calc (Fintype.card W : ℤ) * (2 ^ b : ℤ)
        = ∑ _w : W, ∑ z : (Fin b → ZMod 2) × (Fin b → ZMod 2), z2Sign (hyperbolicQ (ZMod 2) b z) := by
            rw [← ip_f2_walsh_sum_eq_pow b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ w : W, ∑ z : (Fin b → ZMod 2) × (Fin b → ZMod 2), z2Sign (hyperbolicQ (ZMod 2) b (z + w.1)) := by
            refine Finset.sum_congr rfl fun w _ =>
              (Fintype.sum_equiv (Equiv.addRight w.1) _ _ (fun _ => rfl)).symm
      _ = ∑ z : (Fin b → ZMod 2) × (Fin b → ZMod 2),
            ∑ w : W, z2Sign (hyperbolicQ (ZMod 2) b (z + w.1)) := Finset.sum_comm
      _ = ∑ z : (Fin b → ZMod 2) × (Fin b → ZMod 2),
            if z - z₀ ∈ W then -(Fintype.card W : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : z - z₀ ∈ W
            · simp only [hz, ↓reduceIte]
              have hall : ∀ w : W, z2Sign (hyperbolicQ (ZMod 2) b (z + w.1)) = -1 := fun w => by
                have hrew : z + w.1 = z₀ + ((z - z₀) + w.1) := by abel
                rw [hrew, h1 _ (W.add_mem hz w.2)]; rfl
              simp [hall]
            · simp only [hz, ↓reduceIte]
              have hnot_perp : z + z₀ ∉ hypPerp W := by
                rw [hperp_eq]
                have hzz : z + z₀ = z - z₀ := by
                  have hneg : ∀ a : ZMod 2, -a = a := fun a => by
                    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
                  rw [sub_eq_add_neg]
                  apply Prod.ext
                  · funext i; change z.1 i + z₀.1 i = z.1 i + (-z₀.1 i); rw [hneg]
                  · funext i; change z.2 i + z₀.2 i = z.2 i + (-z₀.2 i); rw [hneg]
                rwa [hzz]
              let Lz : W →ₗ[ZMod 2] ZMod 2 := (hyperbolicPolar (ZMod 2) b (z + z₀)).comp W.subtype
              have hLz_ne : Lz ≠ 0 := by
                intro h0; apply hnot_perp
                intro w hw; exact LinearMap.congr_fun h0 ⟨w, hw⟩
              have hfac : ∑ w : W, z2Sign (hyperbolicQ (ZMod 2) b (z + w.1)) =
                  z2Sign (hyperbolicQ (ZMod 2) b z) * ∑ w : W, z2Sign (Lz w) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [hyperbolicQ_add, hQw_eq w.1 w.2, add_assoc, z2Sign_add]
                congr 2
                change hyperbolicPolar (ZMod 2) b z w.1 + hyperbolicPolar (ZMod 2) b z₀ w.1 =
                  hyperbolicPolar (ZMod 2) b (z + z₀) w.1
                rw [map_add, LinearMap.add_apply]
              rw [hfac, sum_z2Sign_linear_eq_zero Lz hLz_ne, mul_zero]
      _ = -((Fintype.card W : ℤ) * (Fintype.card W : ℤ)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard_coset : (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) => z - z₀ ∈ W).card =
                Fintype.card W := by
              have heq : (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) => z - z₀ ∈ W) =
                  Finset.univ.image (fun w : W => z₀ + w.1) := by
                ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun hp => ⟨⟨p - z₀, hp⟩, add_sub_cancel z₀ p⟩,
                  fun ⟨w, hw⟩ => by rw [← hw]; simp [w.2]⟩
              rw [heq, Finset.card_image_of_injective _ (fun w₁ w₂ h => Subtype.ext (add_left_cancel h)),
                Finset.card_univ]
            rw [hcard_coset]; ring
  rw [hcardW] at havg
  have hpos : (0 : ℤ) < (2 ^ b : ℤ) * (2 ^ b : ℤ) := by positivity
  linarith

/-- Lower bound `2^b - 1 ≤ I.card` for covering `Q_b⁻¹(1) ⊆ 𝔽₂^{2b}` (`b ≥ 1`). -/
theorem ip_f2_fiber1_cover_lb {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = 1)
    (hcover : ∀ p : (Fin b → ZMod 2) × (Fin b → ZMod 2),
      hyperbolicQ (ZMod 2) b p = 1 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    2 ^ b - 1 ≤ I.card := by
  classical
  let F1 := Finset.univ.filter (fun p : (Fin b → ZMod 2) × (Fin b → ZMod 2) => hyperbolicQ (ZMod 2) b p = 1)
  let F0 := Finset.univ.filter (fun p : (Fin b → ZMod 2) × (Fin b → ZMod 2) => hyperbolicQ (ZMod 2) b p = 0)
  have hF0_card : F0.card = 2 ^ (b - 1) * (2 ^ b + 1) := by
    have h := hyperbolic_fiber0_card_general (K := ZMod 2) hb
    rw [ZMod.card, show 2 ^ b + 2 - 1 = 2 ^ b + 1 by generalize 2 ^ b = x; omega] at h
    convert h
  have hF1_card : F1.card = 2 ^ (b - 1) * (2 ^ b - 1) := by
    have hdisj : Disjoint F0 F1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => zero_ne_one (h0.symm.trans h1)
    have hunion : F0 ∪ F1 = Finset.univ := by
      ext p; simp only [F0, F1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact zmod2_eq_zero_or_one _
    have htot : F0.card + F1.card = 2 ^ (2 * b) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
        Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
        ← pow_add, two_mul]
    have hpow : 2 ^ (2 * b) = 2 ^ (b - 1) * (2 ^ b + 1) + 2 ^ (b - 1) * (2 ^ b - 1) := by
      have h1 : 2 ^ (b - 1) * (2 ^ b + 1) + 2 ^ (b - 1) * (2 ^ b - 1) =
          2 ^ (b - 1) * (2 * 2 ^ b) := by
        rw [← mul_add]
        congr 1
        have : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
        omega
      rw [h1, ← mul_assoc, mul_comm (2 ^ (b - 1)) 2, ← pow_succ', Nat.sub_add_cancel hb, ← pow_add, two_mul]
    omega
  let S : ι → Finset ((Fin b → ZMod 2) × (Fin b → ZMod 2)) :=
    fun α => Finset.univ.filter (fun p => p ∈ affineSheetSet (z α) (W α))
  have hsub : F1 ⊆ I.biUnion S := by
    intro p hp; rw [Finset.mem_filter] at hp
    obtain ⟨α, hα, hmem⟩ := hcover p hp.2
    exact Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hmem⟩⟩
  have hS_le : ∀ α ∈ I, (S α).card ≤ 2 ^ (b - 1) := by
    intro α hα
    have heq : S α = Finset.univ.image (fun w : W α => z α + w.1) := by
      ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hp => ⟨⟨p - z α, hp⟩, add_sub_cancel (z α) p⟩,
        fun ⟨w, hw⟩ => by change p - z α ∈ W α; rw [← hw]; simp [w.2]⟩
    rw [heq, Finset.card_image_of_injective _ (fun w₁ w₂ h => Subtype.ext (add_left_cancel h)),
      Finset.card_univ, Module.card_eq_pow_finrank (K := ZMod 2) (V := W α), ZMod.card]
    exact Nat.pow_le_pow_right (by omega) (ip_f2_fiber1_dim_le_pred_walsh hb (z α) (W α) (hin α hα))
  have hmul : 2 ^ (b - 1) * (2 ^ b - 1) ≤ I.card * 2 ^ (b - 1) := by
    calc 2 ^ (b - 1) * (2 ^ b - 1) = F1.card := hF1_card.symm
      _ ≤ (I.biUnion S).card := Finset.card_le_card hsub
      _ ≤ ∑ α ∈ I, (S α).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ I, 2 ^ (b - 1) := Finset.sum_le_sum hS_le
      _ = I.card * 2 ^ (b - 1) := by simp
  rw [mul_comm] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega : 0 < 2) _)

/-- **`[HEADLINE B2.2 — ODD-b FULL-CUBE MONOCHROMATIC COVER LOWER BOUND: ≥ 3 · 2^{b-1} + 1`]:**
For EVERY **odd** `b = 2k + 1 ≥ 3`, covering all of `𝔽₂^{2b}` by affine sheets on which `Q_b(x, y) = x · y`
is constant (two-sided monochromatic cover `DNF_⊕(Q_b) + DNF_⊕(¬Q_b)`) requires
**at least `3 · 2^{b - 1} + 1`** sheets (`13` at `b = 3` — EXACT!, `49` at `b = 5`)! -/
theorem ip_f2_odd_full_cube_cover_lb {b : ℕ} (hb : 3 ≤ b) (hodd : Odd b)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hmono : ∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = val)
    (hcover : ∀ p : (Fin b → ZMod 2) × (Fin b → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    3 * 2 ^ (b - 1) + 1 ≤ I.card := by
  classical
  let I0 := I.filter (fun α => hyperbolicQ (ZMod 2) b (z α) = 0)
  let I1 := I.filter (fun α => hyperbolicQ (ZMod 2) b (z α) = 1)
  have hI0_in : ∀ α ∈ I0, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = 0 := by
    intro α hα w hw
    rw [Finset.mem_filter] at hα
    obtain ⟨val, hval⟩ := hmono α hα.1
    have h0 : hyperbolicQ (ZMod 2) b (z α) = val := by simpa using hval 0 (W α).zero_mem
    rw [hval w hw, ← h0, hα.2]
  have hI1_in : ∀ α ∈ I1, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = 1 := by
    intro α hα w hw
    rw [Finset.mem_filter] at hα
    obtain ⟨val, hval⟩ := hmono α hα.1
    have h0 : hyperbolicQ (ZMod 2) b (z α) = val := by simpa using hval 0 (W α).zero_mem
    rw [hval w hw, ← h0, hα.2]
  have hI0_cov : ∀ p, hyperbolicQ (ZMod 2) b p = 0 → ∃ α ∈ I0, p ∈ affineSheetSet (z α) (W α) := by
    intro p hp
    obtain ⟨α, hα, hmem⟩ := hcover p
    obtain ⟨val, hval⟩ := hmono α hα
    have h0 : hyperbolicQ (ZMod 2) b (z α) = val := by simpa using hval 0 (W α).zero_mem
    have hpv : hyperbolicQ (ZMod 2) b p = val := by
      have hrew : z α + (p - z α) = p := add_sub_cancel (z α) p
      rw [← hrew]; exact hval (p - z α) hmem
    exact ⟨α, Finset.mem_filter.mpr ⟨hα, h0.trans (hpv.symm.trans hp)⟩, hmem⟩
  have hI1_cov : ∀ p, hyperbolicQ (ZMod 2) b p = 1 → ∃ α ∈ I1, p ∈ affineSheetSet (z α) (W α) := by
    intro p hp
    obtain ⟨α, hα, hmem⟩ := hcover p
    obtain ⟨val, hval⟩ := hmono α hα
    have h0 : hyperbolicQ (ZMod 2) b (z α) = val := by simpa using hval 0 (W α).zero_mem
    have hpv : hyperbolicQ (ZMod 2) b p = val := by
      have hrew : z α + (p - z α) = p := add_sub_cancel (z α) p
      rw [← hrew]; exact hval (p - z α) hmem
    exact ⟨α, Finset.mem_filter.mpr ⟨hα, h0.trans (hpv.symm.trans hp)⟩, hmem⟩
  have hlb0 : 2 ^ (b - 1) + 2 ≤ I0.card := by
    have h := hyperbolic_odd_fiber0_cover_lb_general (K := ZMod 2) hb hodd I0 z W hI0_in hI0_cov
    simpa [ZMod.card] using h
  have hlb1 : 2 ^ b - 1 ≤ I1.card := ip_f2_fiber1_cover_lb (by omega) I1 z W hI1_in hI1_cov
  have hdisj : Disjoint I0 I1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => zero_ne_one (h0.symm.trans h1)
  have hsub : I0 ∪ I1 ⊆ I := Finset.union_subset (Finset.filter_subset _ I) (Finset.filter_subset _ I)
  have hsum : I0.card + I1.card ≤ I.card := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
  have h2b : 2 ^ b = 2 * 2 ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
  have hpow_pos : 1 ≤ 2 ^ (b - 1) := Nat.one_le_pow _ 2 (by omega)
  omega

/-! ### 3.4 All-Odd-`b` Explicit Upper Bound (`3 · 2^{2k-1}`) & Exact `b = 3` Tightness (`6` and `13`) -/

/-- Kerdock Helper 1 (`Tr(x^2) = Tr(x)` over `𝔽_{2^d}`). -/
private lemma trace_sq_galoisField_two {d : ℕ} (x : GaloisField 2 d) :
    Algebra.trace (ZMod 2) (GaloisField 2 d) (x ^ 2) =
      Algebra.trace (ZMod 2) (GaloisField 2 d) x := by
  let F := GaloisField 2 d
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have hfrob_inj : Function.Injective (fun y : F => y ^ 2) := by
    intro a c hac; dsimp only at hac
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

/-- Kerdock Helper 2 (`Tr(1) = 1` over `𝔽_{2^{2k-1}}` for `k ≥ 1`). -/
private lemma trace_one_galoisField_two_odd {k : ℕ} (hk : 1 ≤ k) :
    Algebra.trace (ZMod 2) (GaloisField 2 (2 * k - 1)) 1 = 1 := by
  have hd : 2 * k - 1 ≠ 0 := by omega
  have h1 := Algebra.trace_algebraMap (R := ZMod 2) (S := GaloisField 2 (2 * k - 1)) (1 : ZMod 2)
  rw [map_one, GaloisField.finrank 2 hd, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  have hodd : (2 * k - 1) % 2 = 1 := by omega
  have hcast : ((2 * k - 1 : ℕ) : ZMod 2) = (((2 * k - 1) % 2 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_mod]
  rw [hcast, hodd]; rfl

/-- **`[HEADLINE B2.3 — ALL-ODD-b EXPLICIT LINEAR COVER OF Q_{2k+1}⁻¹(0) OF SIZE 3 · 2^{2k-1}]`:**
For EVERY `k ≥ 1` (`b = 2k + 1 ≥ 3`), there exist **`3 · 2^{2k - 1}`** linear `(2k + 1)`-dimensional
subspaces contained in `Q_{2k+1}⁻¹(0) ⊆ 𝔽₂^{2(2k+1)}` that cover ALL of `Q_{2k+1}⁻¹(0)`
(`6` sheets at `b = 3`, `24` sheets at `b = 5`, constructed from `2^{2k}` linear coset sheets `S_c`
plus `2^{2k-1}` lifted Kerdock spread sheets `T_t` over `𝔽_{2^{2k-1}}`)! -/
theorem ip_f2_odd_fiber0_cover_ub {k : ℕ} (hk : 1 ≤ k) :
    ∃ (ι : Type) (_ : Fintype ι) (I : Finset ι)
      (zOf : ι → (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))
      (WOf : ι → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))),
      I.card = 3 * 2 ^ (2 * k - 1) ∧
      (∀ α ∈ I, finrank (ZMod 2) (WOf α) = 2 * k + 1) ∧
      (∀ α ∈ I, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) (2 * k + 1) (zOf α + w) = 0) ∧
      (∀ z : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
        hyperbolicQ (ZMod 2) (2 * k + 1) z = 0 → ∃ α ∈ I, z ∈ affineSheetSet (zOf α) (WOf α)) := by
  classical
  let d : ℕ := 2 * k - 1
  have hd : d ≠ 0 := by omega
  let F := GaloisField 2 d
  let _ : Fintype F := Fintype.ofFinite F
  let tr : F →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) F
  have htr1 : tr 1 = 1 := trace_one_galoisField_two_odd hk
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
  have hβ_nondegen : ∀ p : E, (∀ q : E, β p q = 0) → p = 0 := by
    intro ⟨u, a⟩ h
    have ha : a = 0 := by simpa [β] using h (0, 1)
    have hu : u = 0 := by
      by_contra hu0
      have h1 := h (u⁻¹, 0)
      simp only [β, LinearMap.coe_mk, AddHom.coe_mk, mul_inv_cancel₀ hu0, mul_zero, add_zero, htr1] at h1
      exact one_ne_zero h1
    ext <;> [exact hu; exact ha]
  have hdimE : finrank (ZMod 2) E = 2 * k := by
    rw [Module.finrank_prod, GaloisField.finrank 2 hd, Module.finrank_self]; omega
  -- Lift to `E₁ := ZMod 2 × E` (dim `2 * k + 1`) with pairing `β₁ ((a₁, p₁), (a₂, p₂)) = a₁*a₂ + β p₁ p₂`!
  let E₁ := ZMod 2 × E
  let β₁ : E₁ →ₗ[ZMod 2] E₁ →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x =>
        { toFun := fun y => x.1 * y.1 + β x.2 y.2
          map_add' := fun y₁ y₂ => by
            change x.1 * (y₁.1 + y₂.1) + β x.2 (y₁.2 + y₂.2) =
              (x.1 * y₁.1 + β x.2 y₁.2) + (x.1 * y₂.1 + β x.2 y₂.2)
            rw [map_add]; ring
          map_smul' := fun c y => by
            change x.1 * (c * y.1) + β x.2 (c • y.2) = c * (x.1 * y.1 + β x.2 y.2)
            rw [map_smul, smul_eq_mul]; ring }
      map_add' := fun x₁ x₂ => by
        apply LinearMap.ext; intro y
        change (x₁.1 + x₂.1) * y.1 + β (x₁.2 + x₂.2) y.2 =
          (x₁.1 * y.1 + β x₁.2 y.2) + (x₂.1 * y.1 + β x₂.2 y.2)
        rw [map_add, LinearMap.add_apply]; ring
      map_smul' := fun c x => by
        apply LinearMap.ext; intro y
        change (c * x.1) * y.1 + β (c • x.2) y.2 = c * (x.1 * y.1 + β x.2 y.2)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
  have hβ₁_symm : ∀ x y : E₁, β₁ x y = β₁ y x := fun x y => by
    change x.1 * y.1 + β x.2 y.2 = y.1 * x.1 + β y.2 x.2
    rw [mul_comm, hβ_symm]
  have hβ₁_nondegen : ∀ x : E₁, (∀ y : E₁, β₁ x y = 0) → x = 0 := by
    intro ⟨a, p⟩ h
    have ha : a = 0 := by simpa [β₁] using h (1, 0)
    have hp : p = 0 := hβ_nondegen p fun q => by simpa [β₁] using h (0, q)
    exact Prod.ext ha hp
  have hdimE₁ : finrank (ZMod 2) E₁ = 2 * k + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, hdimE]; omega
  -- Identify `(Fin (2*k+1) → ZMod 2)² ≃ₗ (E₁ × E₁)` preserving `dotProduct x y = β₁ (φL x) (φR y)`!
  let eB : Module.Basis (Fin (2 * k + 1)) (ZMod 2) E₁ :=
    (Module.finBasis (ZMod 2) E₁).reindex (finCongr hdimE₁)
  have hβ₁_inj : Function.Injective β₁ := LinearMap.ker_eq_bot.mp (by
    rw [Submodule.eq_bot_iff]; intro x hx
    exact hβ₁_nondegen x fun y => by simpa using LinearMap.congr_fun hx y)
  have hβ₁_surj : Function.Surjective β₁ := by
    have hdim : finrank (ZMod 2) E₁ = finrank (ZMod 2) (E₁ →ₗ[ZMod 2] ZMod 2) := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hβ₁_inj
  let β₁Equiv : E₁ ≃ₗ[ZMod 2] (E₁ →ₗ[ZMod 2] ZMod 2) := LinearEquiv.ofBijective β₁ ⟨hβ₁_inj, hβ₁_surj⟩
  let φL : (Fin (2 * k + 1) → ZMod 2) ≃ₗ[ZMod 2] E₁ := eB.equivFun.symm
  let dualEval : (Fin (2 * k + 1) → ZMod 2) ≃ₗ[ZMod 2] (E₁ →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun y =>
        { toFun := fun p => dotProduct (eB.repr p) y
          map_add' := fun _ _ => by simp [add_dotProduct]
          map_smul' := fun _ _ => by simp [smul_dotProduct] }
      invFun := fun ψ i => ψ (eB i)
      left_inv := fun y => by ext i; simp [dotProduct, Finsupp.single_apply]
      right_inv := fun ψ => by
        apply LinearMap.ext; intro p
        have hp := (eB.sum_repr p).symm
        change ∑ i : Fin (2 * k + 1), eB.repr p i * ψ (eB i) = ψ p
        conv_rhs => rw [hp, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul]
      map_add' := fun _ _ => by apply LinearMap.ext; intro p; simp [dotProduct_add]
      map_smul' := fun _ _ => by apply LinearMap.ext; intro p; simp [dotProduct_smul] }
  let φR : (Fin (2 * k + 1) → ZMod 2) ≃ₗ[ZMod 2] E₁ := dualEval.trans β₁Equiv.symm
  let Φ : ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)) ≃ₗ[ZMod 2] (E₁ × E₁) :=
    LinearEquiv.prodCongr φL φR
  have hΦ_Q : ∀ z, β₁ (Φ z).1 (Φ z).2 = hyperbolicQ (ZMod 2) (2 * k + 1) z := by
    intro ⟨x, y⟩
    change β₁ (φL x) (φR y) = dotProduct x y
    rw [hβ₁_symm]
    have h1 : β₁ (φR y) (φL x) = dualEval y (φL x) := by
      change (β₁Equiv (β₁Equiv.symm (dualEval y))) (φL x) = dualEval y (φL x)
      rw [β₁Equiv.apply_symm_apply]
    rw [h1]
    change dotProduct (eB.repr (eB.equivFun.symm x)) y = dotProduct x y
    have h2 : eB.repr (eB.equivFun.symm x) = x := by
      ext i; exact congrFun (eB.equivFun.apply_symm_apply x) i
    rw [h2]
  -- Define Kerdock alternating maps `M : F → (E →ₗ E)`!
  let M : F → (E →ₗ[ZMod 2] E) := fun t =>
    { toFun := fun p => (tr (t * p.1) • t + t ^ 2 * p.1 + p.2 • t, tr (t * p.1))
      map_add' := fun ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ => by
        apply Prod.ext
        · change tr (t * (u₁ + u₂)) • t + t ^ 2 * (u₁ + u₂) + (a₁ + a₂) • t =
            (tr (t * u₁) • t + t ^ 2 * u₁ + a₁ • t) + (tr (t * u₂) • t + t ^ 2 * u₂ + a₂ • t)
          rw [mul_add, mul_add, map_add, add_smul, add_smul]; abel
        · change tr (t * (u₁ + u₂)) = tr (t * u₁) + tr (t * u₂); rw [mul_add, map_add]
      map_smul' := fun c ⟨u, a⟩ => by
        apply Prod.ext
        · change tr (t * (c • u)) • t + t ^ 2 * (c • u) + (c * a) • t =
            c • (tr (t * u) • t + t ^ 2 * u + a • t)
          rw [mul_smul_comm, mul_smul_comm, map_smul, smul_add, smul_add, smul_assoc, mul_smul]
        · change tr (t * (c • u)) = c * tr (t * u); rw [mul_smul_comm, map_smul, smul_eq_mul] }
  have hM_alt : ∀ (t : F) (y : E), β (M t y) y = 0 := by
    intro t ⟨u, a⟩
    simp only [β, M, LinearMap.coe_mk, AddHom.coe_mk]
    have hmul : (tr (t * u) • t + t ^ 2 * u + a • t) * u =
        tr (t * u) • (t * u) + (t * u) ^ 2 + a • (t * u) := by
      simp only [add_mul, smul_mul_assoc]; ring
    rw [hmul, map_add, map_add, map_smul, map_smul, htr_sq (t * u), smul_eq_mul, smul_eq_mul]
    rw [zmod2_mul_self (tr (t * u)), zmod2_add_self (tr (t * u)), zero_add,
      mul_comm (tr (t * u)) a, zmod2_add_self]
  have hM_diff_inj : ∀ (t s : F), t ≠ s → ∀ y : E, M t y = M s y → y = 0 := by
    intro t s hne ⟨u, a⟩ heq
    have h2 : tr (t * u) = tr (s * u) := congrArg Prod.snd heq
    have h1 : tr (t * u) • t + t ^ 2 * u + a • t = tr (s * u) • s + s ^ 2 * u + a • s :=
      congrArg Prod.fst heq
    set c : ZMod 2 := tr (t * u)
    have hts_tr : tr ((t + s) * u) = 0 := by rw [add_mul, map_add, ← h2]; exact zmod2_add_self _
    have hts_ne : t + s ≠ 0 := by
      intro h0; apply hne
      have := congrArg (· + s) h0
      rw [add_assoc, h2F s, add_zero, zero_add] at this; exact this
    have h1' : (t + s) ^ 2 * u = (c + a) • (t + s) := by
      have hsq_sum : (t + s) ^ 2 = t ^ 2 + s ^ 2 := by
        have h2zero : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
        have : (t + s) ^ 2 = t ^ 2 + (2 : F) * t * s + s ^ 2 := by ring
        rw [this, h2zero, zero_mul, zero_mul, add_zero]
      rw [hsq_sum, add_mul, add_smul, smul_add, smul_add]
      have h_rhs : c • t + t ^ 2 * u + a • t + (c • s + s ^ 2 * u + a • s) = 0 := by
        rw [show c • t + t ^ 2 * u + a • t = c • s + s ^ 2 * u + a • s by
          simpa [c, ← h2] using h1]
        exact h2F _
      have h_add : (t ^ 2 * u + s ^ 2 * u) + (c • t + c • s + (a • t + a • s)) = 0 := by
        have hrw : (t ^ 2 * u + s ^ 2 * u) + (c • t + c • s + (a • t + a • s)) =
            c • t + t ^ 2 * u + a • t + (c • s + s ^ 2 * u + a • s) := by abel
        rw [hrw, h_rhs]
      have h_fin := congrArg (· + (c • t + c • s + (a • t + a • s))) h_add
      rw [add_assoc, h2F, add_zero, zero_add] at h_fin; exact h_fin
    have hmul_u : (t + s) * u = (c + a) • (1 : F) := by
      have hdiv : (t + s) * ((t + s) * u) = (t + s) * ((c + a) • (1 : F)) := by
        rw [← mul_assoc, ← sq, h1', mul_smul_comm, mul_one]
      exact mul_left_cancel₀ hts_ne hdiv
    have hca : c + a = 0 := by
      have h := congrArg tr hmul_u
      rw [hts_tr, map_smul, htr1, smul_eq_mul, mul_one] at h; exact h.symm
    have htsu0 : (t + s) * u = 0 := by rw [hmul_u, hca, zero_smul]
    have hu0 : u = 0 := (mul_eq_zero.mp htsu0).resolve_left hts_ne
    have hc0 : c = 0 := by simp [c, hu0]
    have ha0 : a = 0 := by rw [hc0, zero_add] at hca; exact hca
    ext <;> [exact hu0; exact ha0]
  have hM_cover : ∀ (x y : E), y ≠ 0 → β x y = 0 → ∃ t : F, M t y = x := by
    intro x y hy hβ0
    let perpY : Submodule (ZMod 2) E := LinearMap.ker (β.flip y)
    have hcardF : Fintype.card F = 2 ^ d := by
      rw [Fintype.card_eq_nat_card, GaloisField.card 2 d hd]
    have hcardPerp : Fintype.card perpY = 2 ^ d := by
      have hsurj : Function.Surjective (β.flip y) := by
        have hne : β.flip y ≠ 0 := by
          intro h0; apply hy
          exact hβ_nondegen y fun q => by rw [hβ_symm]; exact LinearMap.congr_fun h0 q
        obtain ⟨q, hq⟩ : ∃ q : E, β.flip y q ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
        intro c; refine ⟨(c * (β.flip y q)⁻¹) • q, ?_⟩
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hq, mul_one]
      have hrn := LinearMap.finrank_range_add_finrank_ker (β.flip y)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdimE] at hrn
      change 1 + finrank (ZMod 2) perpY = 2 * k at hrn
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := perpY), ZMod.card]
      congr 1; dsimp only [d]; omega
    let g : F → perpY := fun t => ⟨M t y, hM_alt t y⟩
    have hg_inj : Function.Injective g := fun t s hts => by
      by_contra hne; exact hy (hM_diff_inj t s hne y (congrArg Subtype.val hts))
    have hg_surj : Function.Surjective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcardF.trans hcardPerp.symm⟩ |>.2
    obtain ⟨t, ht⟩ := hg_surj ⟨x, hβ0⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  -- Build the `E ⊕ F` family of `2^(2k) + 2^(2k-1) = 3 * 2^(2k-1)` linear `(2k+1)`-subspaces of `E₁ × E₁`!
  let subE₁ : E ⊕ F → Submodule (ZMod 2) (E₁ × E₁)
    | Sum.inl c =>
        { carrier := { p | p.1.1 = β p.1.2 c ∧ p.2.2 = p.2.1 • c }
          zero_mem' := by simp
          add_mem' := fun {p q} hp hq => by
            refine ⟨?_, ?_⟩
            · change p.1.1 + q.1.1 = β (p.1.2 + q.1.2) c
              rw [map_add, LinearMap.add_apply, hp.1, hq.1]
            · change p.2.2 + q.2.2 = (p.2.1 + q.2.1) • c
              rw [add_smul, hp.2, hq.2]
          smul_mem' := fun s {p} hp => by
            refine ⟨?_, ?_⟩
            · change s * p.1.1 = β (s • p.1.2) c
              rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hp.1]
            · change s • p.2.2 = (s * p.2.1) • c
              rw [mul_smul, hp.2] }
    | Sum.inr t =>
        { carrier := { p | p.2.1 = 0 ∧ p.1.2 = M t p.2.2 }
          zero_mem' := by simp
          add_mem' := fun {p q} hp hq => by
            refine ⟨?_, ?_⟩
            · change p.2.1 + q.2.1 = 0; rw [hp.1, hq.1, add_zero]
            · change p.1.2 + q.1.2 = M t (p.2.2 + q.2.2); rw [map_add, hp.2, hq.2]
          smul_mem' := fun s {p} hp => by
            refine ⟨?_, ?_⟩
            · change s * p.2.1 = 0; rw [hp.1, mul_zero]
            · change s • p.1.2 = M t (s • p.2.2); rw [map_smul, hp.2] }
  let WOf : E ⊕ F → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)) :=
    fun α => (subE₁ α).comap Φ.toLinearMap
  refine ⟨E ⊕ F, inferInstance, Finset.univ, fun _ => 0, WOf, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_sum]
    have hcardF : Fintype.card F = 2 ^ d := by
      rw [Fintype.card_eq_nat_card, GaloisField.card 2 d hd]
    have hcardE : Fintype.card E = 2 * 2 ^ d := by
      rw [Fintype.card_prod, hcardF, ZMod.card, mul_comm]
    rw [hcardE, hcardF]; dsimp only [d]; ring
  · intro α _
    have hdim_sub : finrank (ZMod 2) (subE₁ α) = 2 * k + 1 := by
      cases α with
      | inl c =>
        let eqv : subE₁ (Sum.inl c) ≃ₗ[ZMod 2] (E × ZMod 2) :=
          { toFun := fun p => (p.1.1.2, p.1.2.1)
            invFun := fun xy => ⟨((β xy.1 c, xy.1), (xy.2, xy.2 • c)), ⟨rfl, rfl⟩⟩
            left_inv := fun ⟨⟨⟨x₀, x'⟩, ⟨y₀, y'⟩⟩, hx, hy⟩ =>
              Subtype.ext (Prod.ext (Prod.ext hx.symm rfl) (Prod.ext rfl hy.symm))
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [eqv.finrank_eq, Module.finrank_prod, hdimE, Module.finrank_self]
      | inr t =>
        let eqv : subE₁ (Sum.inr t) ≃ₗ[ZMod 2] (ZMod 2 × E) :=
          { toFun := fun p => (p.1.1.1, p.1.2.2)
            invFun := fun xy => ⟨((xy.1, M t xy.2), (0, xy.2)), ⟨rfl, rfl⟩⟩
            left_inv := fun ⟨⟨⟨x₀, x'⟩, ⟨y₀, y'⟩⟩, hy₀, hx'⟩ =>
              Subtype.ext (Prod.ext (Prod.ext rfl hx'.symm) (Prod.ext hy₀.symm rfl))
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [eqv.finrank_eq, Module.finrank_prod, Module.finrank_self, hdimE]; omega
    have hcomap_dim : finrank (ZMod 2) (WOf α) = finrank (ZMod 2) (subE₁ α) := by
      have hmap : (WOf α).map Φ.toLinearMap = subE₁ α := by
        ext v; simp only [Submodule.mem_map, WOf, Submodule.mem_comap]
        exact ⟨fun ⟨u, hu, hvu⟩ => hvu ▸ hu, fun hv => ⟨Φ.symm v, by simpa using hv, Φ.apply_symm_apply v⟩⟩
      rw [← hmap, LinearEquiv.finrank_map_eq]
    rw [hcomap_dim, hdim_sub]
  · intro α _ w hw
    rw [zero_add, ← hΦ_Q w]
    cases α with
    | inl c =>
      have hx₀ : (Φ w).1.1 = β (Φ w).1.2 c := hw.1
      have hy' : (Φ w).2.2 = (Φ w).2.1 • c := hw.2
      change (Φ w).1.1 * (Φ w).2.1 + β (Φ w).1.2 (Φ w).2.2 = 0
      rw [hx₀, hy', map_smul, smul_eq_mul, mul_comm (β (Φ w).1.2 c) (Φ w).2.1, zmod2_add_self]
    | inr t =>
      have hy₀ : (Φ w).2.1 = 0 := hw.1
      have hx' : (Φ w).1.2 = M t (Φ w).2.2 := hw.2
      change (Φ w).1.1 * (Φ w).2.1 + β (Φ w).1.2 (Φ w).2.2 = 0
      rw [hy₀, mul_zero, zero_add, hx', hM_alt t]
  · intro z hz
    rw [← hΦ_Q z] at hz
    rcases zmod2_eq_zero_or_one (Φ z).2.1 with hy₀ | hy₀
    · by_cases hy' : (Φ z).2.2 = 0
      · by_cases hx' : (Φ z).1.2 = 0
        · refine ⟨Sum.inr 0, Finset.mem_univ _, ?_⟩
          change Φ (z - 0) ∈ subE₁ (Sum.inr 0)
          rw [sub_zero]; exact ⟨hy₀, by rw [hx', hy', map_zero]⟩
        · have hex_c : ∃ c : E, β (Φ z).1.2 c = (Φ z).1.1 := by
            have hne : β (Φ z).1.2 ≠ 0 := fun h0 =>
              hx' (hβ_nondegen _ fun q => by simpa using LinearMap.congr_fun h0 q)
            obtain ⟨q, hq⟩ : ∃ q : E, β (Φ z).1.2 q ≠ 0 := by
              by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
            rcases zmod2_eq_zero_or_one (Φ z).1.1 with ha | ha
            · exact ⟨0, by simp [ha]⟩
            · have hq1 : β (Φ z).1.2 q = 1 :=
                (zmod2_eq_zero_or_one _).resolve_left hq
              exact ⟨q, hq1.trans ha.symm⟩
          obtain ⟨c, hc⟩ := hex_c
          refine ⟨Sum.inl c, Finset.mem_univ _, ?_⟩
          change Φ (z - 0) ∈ subE₁ (Sum.inl c)
          rw [sub_zero]; exact ⟨hc.symm, by rw [hy', hy₀, zero_smul]⟩
      · have hβ0 : β (Φ z).1.2 (Φ z).2.2 = 0 := by
          change (Φ z).1.1 * (Φ z).2.1 + β (Φ z).1.2 (Φ z).2.2 = 0 at hz
          rwa [hy₀, mul_zero, zero_add] at hz
        obtain ⟨t, ht⟩ := hM_cover (Φ z).1.2 (Φ z).2.2 hy' hβ0
        refine ⟨Sum.inr t, Finset.mem_univ _, ?_⟩
        change Φ (z - 0) ∈ subE₁ (Sum.inr t)
        rw [sub_zero]; exact ⟨hy₀, ht.symm⟩
    · refine ⟨Sum.inl (Φ z).2.2, Finset.mem_univ _, ?_⟩
      change Φ (z - 0) ∈ subE₁ (Sum.inl (Φ z).2.2)
      rw [sub_zero]
      refine ⟨?_, by rw [hy₀, one_smul]⟩
      change (Φ z).1.1 * (Φ z).2.1 + β (Φ z).1.2 (Φ z).2.2 = 0 at hz
      rw [hy₀, mul_one] at hz
      calc (Φ z).1.1 = ((Φ z).1.1 + β (Φ z).1.2 (Φ z).2.2) + β (Φ z).1.2 (Φ z).2.2 := by
            have := zmod2_add_self (β (Φ z).1.2 (Φ z).2.2); linear_combination -this
        _ = β (Φ z).1.2 (Φ z).2.2 := by rw [hz, zero_add]

/-- Explicit `2^b - 1` affine cover of `Q_b⁻¹(1) ⊆ 𝔽₂^{2b}` (all `b ≥ 1`, indexing by `y ≠ 0`). -/
lemma ip_f2_fiber1_cover_ub {b : ℕ} (_hb : 1 ≤ b) :
    ∃ (ι : Type) (_ : Fintype ι) (I : Finset ι)
      (zOf : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
      (WOf : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2))),
      I.card = 2 ^ b - 1 ∧
      (∀ α ∈ I, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) b (zOf α + w) = 1) ∧
      (∀ z : (Fin b → ZMod 2) × (Fin b → ZMod 2),
        hyperbolicQ (ZMod 2) b z = 1 → ∃ α ∈ I, z ∈ affineSheetSet (zOf α) (WOf α)) := by
  classical
  let ι := { y : Fin b → ZMod 2 // y ≠ 0 }
  have hex_x : ∀ y : ι, ∃ x : Fin b → ZMod 2, dotProduct x y.1 = 1 := by
    intro y
    have hex : ∃ i : Fin b, y.1 i ≠ 0 := by
      by_contra hall; push Not at hall; exact y.2 (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hi1 : y.1 i = 1 := (zmod2_eq_zero_or_one _).resolve_left hi
    exact ⟨Pi.single i 1, by simp [single_dotProduct, hi1]⟩
  choose x0 hx0 using hex_x
  let zOf : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun y => (x0 y, y.1)
  let WOf : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) := fun y =>
    { carrier := { p | dotProduct p.1 y.1 = 0 ∧ p.2 = 0 }
      zero_mem' := by simp
      add_mem' := fun {p q} hp hq => ⟨by change dotProduct (p.1 + q.1) y.1 = 0; rw [add_dotProduct, hp.1, hq.1, add_zero],
        by change p.2 + q.2 = 0; rw [hp.2, hq.2, add_zero]⟩
      smul_mem' := fun c {p} hp => ⟨by change dotProduct (c • p.1) y.1 = 0; rw [smul_dotProduct, hp.1, smul_zero],
        by change c • p.2 = 0; rw [hp.2, smul_zero]⟩ }
  refine ⟨ι, inferInstance, Finset.univ, zOf, WOf, ?_, ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp [ZMod.card]
  · intro y _ w hw
    change dotProduct (x0 y + w.1) (y.1 + w.2) = 1
    rw [hw.2, add_zero, add_dotProduct, hx0 y, hw.1, add_zero]
  · intro ⟨x, y⟩ hxy
    have hy0 : y ≠ 0 := by intro h0; subst h0; simp [hyperbolicQ] at hxy
    refine ⟨⟨y, hy0⟩, Finset.mem_univ _, ?_⟩
    change dotProduct (x - x0 ⟨y, hy0⟩) y = 0 ∧ y - y = 0
    refine ⟨?_, sub_self y⟩
    rw [sub_dotProduct, show dotProduct x y = 1 from hxy, hx0 ⟨y, hy0⟩, sub_self]

/-- **`[HEADLINE B2.4 — EXACT MINIMUM COVER SIZES FOR Q_3⁻¹(0) (= 6) AND FULL CUBE Q_3 (= 13)]`:**
At `b = 3` (`k = 1`), the universal odd-`b` lower bounds and the explicit Kerdock-lifted upper
bound meet ON THE NOSE:
1. Every affine-sheet cover of `Q_3⁻¹(0) ⊆ 𝔽₂^6` has size **`≥ 6`**, and an explicit `6`-sheet
   linear `3`-subspace cover exists (EXACT minimum = **`6`**!).
2. Every full-cube monochromatic affine-sheet cover of `𝔽₂^6` for `Q_3` has size **`≥ 13`**, and
   an explicit `13`-sheet cover exists (EXACT minimum = **`13`**!)! -/
theorem ip_f2_b3_exact_covers :
    (∀ {ι : Type*} (I : Finset ι)
       (z : ι → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))
       (W : ι → Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))),
       (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 3 (z α + w) = 0) →
       (∀ p, hyperbolicQ (ZMod 2) 3 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
       6 ≤ I.card) ∧
    (∃ (ι : Type) (_ : Fintype ι) (I : Finset ι)
       (z : ι → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))
       (W : ι → Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))),
       I.card = 6 ∧
       (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 3 (z α + w) = 0) ∧
       (∀ p, hyperbolicQ (ZMod 2) 3 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α))) ∧
    (∀ {ι : Type*} (I : Finset ι)
       (z : ι → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))
       (W : ι → Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))),
       (∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 3 (z α + w) = val) →
       (∀ p, ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
       13 ≤ I.card) ∧
    (∃ (ι : Type) (_ : Fintype ι) (I : Finset ι)
       (z : ι → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))
       (W : ι → Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))),
       I.card = 13 ∧
       (∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 3 (z α + w) = val) ∧
       (∀ p, ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α))) := by
  classical
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι I z W hin hcov
    have h := hyperbolic_odd_fiber0_cover_lb_general (K := ZMod 2) (b := 3) (le_refl 3) hodd3 I z W hin hcov
    simpa [ZMod.card] using h
  · obtain ⟨ι0, inst0, I0, z0, W0, hcard0, _, hin0, hcov0⟩ := ip_f2_odd_fiber0_cover_ub (k := 1) (le_refl 1)
    exact ⟨ι0, inst0, I0, z0, W0, by simpa using hcard0, hin0, hcov0⟩
  · intro ι I z W hmono hcov
    have h := ip_f2_odd_full_cube_cover_lb (b := 3) (le_refl 3) hodd3 I z W hmono hcov
    simpa using h
  · obtain ⟨ι0, inst0, I0, z0, W0, hcard0, _, hin0, hcov0⟩ := ip_f2_odd_fiber0_cover_ub (k := 1) (le_refl 1)
    obtain ⟨ι1, inst1, I1, z1, W1, hcard1, hin1, hcov1⟩ := ip_f2_fiber1_cover_ub (b := 3) (by omega)
    let I : Finset (ι0 ⊕ ι1) := I0.disjSum I1
    let z : ι0 ⊕ ι1 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) := Sum.elim z0 z1
    let W : ι0 ⊕ ι1 → Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) := Sum.elim W0 W1
    refine ⟨ι0 ⊕ ι1, inferInstance, I, z, W, ?_, ?_, ?_⟩
    · rw [Finset.card_disjSum, hcard0, hcard1]; norm_num
    · intro α hα
      cases α with
      | inl a => exact ⟨0, hin0 a (Finset.inl_mem_disjSum.mp hα)⟩
      | inr b => exact ⟨1, hin1 b (Finset.inr_mem_disjSum.mp hα)⟩
    · intro p
      rcases zmod2_eq_zero_or_one (hyperbolicQ (ZMod 2) 3 p) with h0 | h1
      · obtain ⟨a, ha, hmem⟩ := hcov0 p h0
        exact ⟨Sum.inl a, Finset.inl_mem_disjSum.mpr ha, hmem⟩
      · obtain ⟨b, hb, hmem⟩ := hcov1 p h1
        exact ⟨Sum.inr b, Finset.inr_mem_disjSum.mpr hb, hmem⟩

end OddHyperbolicCovers

end RhoFloor.Frontier.Track17
