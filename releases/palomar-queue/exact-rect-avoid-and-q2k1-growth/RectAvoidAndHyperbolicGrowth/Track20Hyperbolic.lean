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
# Embedded Hyperbolic Form Infrastructure & Exact `q² + q` Covers of `Q_3⁻¹(0)`

Self-contained pure-Mathlib4 foundation for hyperbolic polar forms, orthocomplements,
nonempty pairwise intersection of `b`-dimensional zero-fiber sheets
(`hyperbolic_dim_b_sheets_nonempty_inter_general`), exact zero-fiber cardinality
(`hyperbolic_fiber0_card_general`), affine-to-linear lifting for `|K| ≥ 3`
(`hyperbolic_affine_sheet_lifts_to_linear`), and the exact classification
`cover(Q_3⁻¹(0), 𝔽_q) = q² + q` (`hyperbolic_b3_exact_cover_general`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RectAvoidAndHyperbolicGrowth.Proofs

/-- Standard `b`-dimensional totally singular coordinate subspace `W₀ = {(x, 0)} ⊆ K^b × K^b`. -/
def stdW0 (K : Type*) [Field K] (b : ℕ) : Submodule K ((Fin b → K) × (Fin b → K)) where
  carrier := { p | p.2 = 0 }
  zero_mem' := rfl
  add_mem' {p q} hp hq := by change p.2 + q.2 = 0; rw [hp, hq, add_zero]
  smul_mem' c {p} hp := by change c • p.2 = 0; rw [hp, smul_zero]

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 2: `[FRONTIER B2]` Exact `q² + q` Covers of `Q_3⁻¹(0)`, Universal `𝔽_q` Odd-`b` Bounds, & Asymptotically Optimal `(1 + O(2^{-k})) · 2^{2k}` Odd-`b` Covers Over `𝔽₂` -/

section OddHyperbolicCovers

/-! ### 2.1 Hyperbolic Quadratic Form, Polar Form, Orthocomplement, & Affine-to-Linear Lifting (`|K| ≥ 3`) -/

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


end OddHyperbolicCovers

end RectAvoidAndHyperbolicGrowth.Proofs
