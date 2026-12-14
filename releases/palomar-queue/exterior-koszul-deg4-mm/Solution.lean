module

public import ExteriorKoszulDeg4

/-!
# Solution Module for `exterior-koszul-deg4-mm`

Exports complete, kernel-checked proofs of all 30 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace
`ExteriorKoszulDeg4`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ExteriorKoszulDeg4

open scoped BigOperators Matrix

/-! ### Section 1 — Exact Algebraic Bridge (`RM(3)` ↔ `Λ⁴`) -/

/-- The 4th iterated discrete derivative of a product of two quadratics over `𝔽₂` equals the
exterior 4-form wedge product of their alternating polar forms. -/
theorem quad_mul_deg4_part_eq_wedge {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {q₁ q₂ : E → ZMod 2} (hq₁ : IsDegLe 2 q₁) (hq₂ : IsDegLe 2 q₂)
    {B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2}
    (hB₁ : ∀ x y, B₁ x y = polarForm q₁ x y) (hB₂ : ∀ x y, B₂ x y = polarForm q₂ x y)
    (v₁ v₂ v₃ v₄ x : E) :
    f2DerivIter ![v₁, v₂, v₃, v₄] (fun z => q₁ z * q₂ z) x =
      wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ :=
  Proofs.quad_mul_deg4_part_eq_wedge hq₁ hq₂ hB₁ hB₂ v₁ v₂ v₃ v₄ x

/-- A product of two quadratics over `𝔽₂` has algebraic degree `≤ 3` if and only if the wedge
product of their polar forms vanishes identically in `Λ⁴(E)`. -/
theorem quad_mul_isDegLe3_iff_wedge_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {q₁ q₂ : E → ZMod 2} (hq₁ : IsDegLe 2 q₁) (hq₂ : IsDegLe 2 q₂)
    {B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2}
    (hB₁ : ∀ x y, B₁ x y = polarForm q₁ x y) (hB₂ : ∀ x y, B₂ x y = polarForm q₂ x y) :
    IsDegLe 3 (fun z => q₁ z * q₂ z) ↔
      ∀ v₁ v₂ v₃ v₄ : E, wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ = 0 :=
  Proofs.quad_mul_isDegLe3_iff_wedge_zero hq₁ hq₂ hB₁ hB₂

/-- A sum of `s` products of quadratics over `𝔽₂` has algebraic degree `≤ 3` if and only if the
corresponding sum of exterior 4-forms vanishes identically in `Λ⁴(E)`. -/
theorem sum_quad_mul_isDegLe3_iff_syzygy {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {s : ℕ} {q r : Fin s → E → ZMod 2}
    (hq : ∀ i, IsDegLe 2 (q i)) (hr : ∀ i, IsDegLe 2 (r i))
    {Bq Br : Fin s → E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2}
    (hBq : ∀ i x y, Bq i x y = polarForm (q i) x y)
    (hBr : ∀ i x y, Br i x y = polarForm (r i) x y) :
    IsDegLe 3 (fun z => ∑ i : Fin s, q i z * r i z) ↔
      ∀ v₁ v₂ v₃ v₄ : E, ∑ i : Fin s, wedge22EvalBilin (Bq i) (Br i) v₁ v₂ v₃ v₄ = 0 :=
  Proofs.sum_quad_mul_isDegLe3_iff_syzygy hq hr hBq hBr

/-! ### Section 2 — General-`s` Exterior 4-Form Koszul Rigidity (`4s + 2`) & Sharp Galois Family `𝔽_{2^s}^4` -/

/-- Exterior 3-form rigidity at minimum rank `≥ 2s + 2`: if every nonzero `𝔽₂`-linear combination
of `Ω₁, …, Ω_s ∈ Λ²(H)` has rank `≥ 2s + 2`, then `∑ α_i ∧ Ω_i = 0` in `Λ³(H)` forces every
linear functional `α_i` to vanish. -/
theorem exterior_threeForm_contraction_rigidity
    {H : Type*} [AddCommGroup H] [Module (ZMod 2) H] [FiniteDimensional (ZMod 2) H]
    {s : ℕ} (Ω : Fin s → Alt2FormOn H)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ Module.finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (Ω i).bilin)))
    (α : Fin s → (H →ₗ[ZMod 2] ZMod 2))
    (h3 : ∀ w₁ w₂ w₃ : H, ∑ i : Fin s, wedge12Eval (α i) (Ω i).bilin w₁ w₂ w₃ = 0) :
    ∀ i : Fin s, α i = 0 :=
  Proofs.exterior_threeForm_contraction_rigidity Ω hrk α h3

/-- Local-to-global linear-operator span rigidity over `𝔽₂` at minimum rank `≥ 2s + 2`: if every
nonzero `𝔽₂`-linear combination of `T₁, …, T_s : E →ₗ W` has rank `≥ 2s + 2`, and `Tu v` lies in
the pointwise span of `T₁ v, …, T_s v` for every `v ∈ E`, then `Tu` lies in the global span of
`T₁, …, T_s`. -/
theorem local_span_implies_global_span
    {E W : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    {s : ℕ} (T : Fin s → (E →ₗ[ZMod 2] W))
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ Module.finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • T i)))
    (Tu : E →ₗ[ZMod 2] W)
    (hloc : ∀ v : E, ∃ a : Fin s → ZMod 2, Tu v = ∑ j : Fin s, a j • T j v) :
    ∃ a : Fin s → ZMod 2, Tu = ∑ j : Fin s, a j • T j :=
  Proofs.local_span_implies_global_span T hrk Tu hloc

/-- Wedge-pair symmetry at minimum rank `≥ 2s + 2`: if every nonzero `𝔽₂`-linear combination of
`ω₁, …, ω_s ∈ Λ²(E)` has rank `≥ 2s + 2` and `∑_{i, j} α_{i, j} (ω_i ∧ ω_j) = 0` in `Λ⁴(E)`,
then `α` is symmetric. -/
theorem exterior_wedge_pair_symmetric_of_sum_zero
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ Module.finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (α : Matrix (Fin s) (Fin s) (ZMod 2))
    (hsum : ∀ v₁ v₂ v₃ v₄ : E,
      ∑ i : Fin s, ∑ j : Fin s, α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄ = 0) :
    ∀ i j : Fin s, α i j = α j i :=
  Proofs.exterior_wedge_pair_symmetric_of_sum_zero ω hrk α hsum

/-- Linear independence of the `C(s, 2)` exterior 4-forms `{ω_i ∧ ω_j : i < j}` in `Λ⁴(E)`
whenever every nonzero `𝔽₂`-linear combination of `ω₁, …, ω_s` has rank `≥ 2s + 2`. -/
theorem exterior_wedge_pair_linear_independent
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ Module.finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (γ : Fin s → Fin s → ZMod 2)
    (hsum : ∀ v₁ v₂ v₃ v₄ : E,
      ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j),
        γ i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄ = 0) :
    ∀ i j : Fin s, i < j → γ i j = 0 :=
  Proofs.exterior_wedge_pair_linear_independent ω hrk γ hsum

/-- Coordinate-free general-`s` exterior 4-form Koszul rigidity at minimum rank `≥ 4s + 2`:
every 4-form syzygy `∑ ω_i ∧ u_i = 0` in `Λ⁴(E)` is Koszul-trivial. -/
theorem exterior_4form_koszul_rigidity_on
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (ω u : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      4 * s + 2 ≤ Module.finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (hsyz : IsFourFormSyzygyOn ω u) :
    IsKoszulSyzygyOn ω u :=
  Proofs.exterior_4form_koszul_rigidity_on ω u hrk hsyz

/-- Matrix-coordinate general-`s` exterior 4-form Koszul rigidity at minimum rank `≥ 4s + 2`:
every 4-form syzygy `IsFourFormSyzygy ω u` over `𝔽₂^N` is Koszul-trivial. -/
theorem exterior_4form_koszul_rigidity_general_s
    {N s : ℕ} (ω u : Fin s → Alt2Form N)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      4 * s + 2 ≤ Module.finrank (ZMod 2)
        (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat))))
    (hsyz : IsFourFormSyzygy ω u) :
    IsKoszulSyzygy ω u :=
  Proofs.exterior_4form_koszul_rigidity_general_s ω u hrk hsyz

/-- Sharp `s = 1` Koszul rigidity: if `ω : Alt2Form N` has symplectic rank `≥ 6` and
`IsFourFormSyzygy ![ω] ![u]`, then `u = 0` or `u = ω`. -/
theorem exterior_4form_koszul_rigidity_s1
    {N : ℕ} (ω u : Alt2Form N)
    (hrk : 6 ≤ ω.sympRank)
    (hsyz : IsFourFormSyzygy ![ω] ![u]) :
    u = Alt2Form.zero N ∨ u = ω :=
  Proofs.exterior_4form_koszul_rigidity_s1 ω u hrk hsyz

/-- Sharp `s = 2` Koszul rigidity: if `ω₁, ω₂, ω₁ + ω₂ : Alt2Form N` each have symplectic rank
`≥ 10`, then every 4-form syzygy `IsFourFormSyzygy ![ω₁, ω₂] ![u, v]` is Koszul-trivial. -/
theorem exterior_4form_koszul_rigidity_s2
    {N : ℕ} (ω₁ ω₂ u v : Alt2Form N)
    (hr1 : 10 ≤ ω₁.sympRank)
    (hr2 : 10 ≤ ω₂.sympRank)
    (hr12 : 10 ≤ (Alt2Form.add ω₁ ω₂).sympRank)
    (hsyz : IsFourFormSyzygy ![ω₁, ω₂] ![u, v]) :
    IsKoszulSyzygy ![ω₁, ω₂] ![u, v] :=
  Proofs.exterior_4form_koszul_rigidity_s2 ω₁ ω₂ u v hr1 hr2 hr12 hsyz

/-- Exact dimension of the 4-form syzygy kernel: whenever every nonzero `𝔽₂`-linear combination
of `ω₁, …, ω_s ∈ Λ²(E)` has rank `≥ 4s + 2`, `finrank (syzygySubmodule ω) = s * (s + 1) / 2`. -/
theorem finrank_syzygySubmodule_eq
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      4 * s + 2 ≤ Module.finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) :
    Module.finrank (ZMod 2) (syzygySubmodule ω) = s * (s + 1) / 2 :=
  Proofs.finrank_syzygySubmodule_eq ω hrk

/-- Pointwise sharpness for every `s ≥ 1`: on `𝔽₂^{4s}`, there exist `ω, u : Fin s → Alt2Form (4 * s)`
such that every nonzero `𝔽₂`-linear combination of `ω` has full symplectic rank `4 * s`, yet
`(ω, u)` is a non-Koszul 4-form syzygy. -/
theorem galois_obstruction_family_general_s (s : ℕ) (hs : 1 ≤ s) :
    ∃ (ω u : Fin s → Alt2Form (4 * s)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat))) = 4 * s) ∧
      IsFourFormSyzygy ω u ∧
      ¬ IsKoszulSyzygy ω u :=
  Proofs.galois_obstruction_family_general_s s hs

/-- Pointwise sharpness at `s = 1`: existence of a non-Koszul 4-form syzygy at rank `4` on `𝔽₂^4`. -/
theorem s1_f2_4_counterexample_rank4 :
    ∃ (ω u : Alt2Form 4),
      ω.sympRank = 4 ∧
      IsFourFormSyzygy ![ω] ![u] ∧
      ¬ IsKoszulSyzygy ![ω] ![u] :=
  Proofs.s1_f2_4_counterexample_rank4

/-- Pointwise sharpness at `s = 2`: existence of a non-Koszul 4-form syzygy with
`rank(ω₁) = rank(ω₂) = rank(ω₁ + ω₂) = 8` on `𝔽₂^8`. -/
theorem s2_f4_4_counterexample_rank8 :
    ∃ (ω₁ ω₂ u v : Alt2Form 8),
      ω₁.sympRank = 8 ∧ ω₂.sympRank = 8 ∧
      (Alt2Form.add ω₁ ω₂).sympRank = 8 ∧
      IsFourFormSyzygy ![ω₁, ω₂] ![u, v] ∧
      ¬ IsKoszulSyzygy ![ω₁, ω₂] ![u, v] :=
  Proofs.s2_f4_4_counterexample_rank8

/-- Pointwise sharpness at `s = 3`: existence of a non-Koszul 4-form syzygy at uniform rank `12`
on `𝔽₂^{12}`. -/
theorem s3_f8_4_counterexample_rank12 :
    ∃ (ω u : Fin 3 → Alt2Form 12),
      (∀ c : Fin 3 → ZMod 2, c ≠ 0 →
        Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (∑ i : Fin 3, c i • (ω i).mat))) = 12) ∧
      IsFourFormSyzygy ω u ∧
      ¬ IsKoszulSyzygy ω u :=
  Proofs.s3_f8_4_counterexample_rank12

/-- Pointwise-sharp exterior 4-form Koszul rigidity threshold dichotomy for every `s ≥ 1`:
rigidity holds universally at minimum rank `≥ 4s + 2` and fails at minimum rank `= 4s`. -/
theorem exterior_4form_koszul_threshold_exact_dichotomy (s : ℕ) (hs : 1 ≤ s) :
    (∀ {N : ℕ} (ω u : Fin s → Alt2Form N),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        4 * s + 2 ≤ Module.finrank (ZMod 2)
          (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat)))) →
      IsFourFormSyzygy ω u → IsKoszulSyzygy ω u) ∧
    (∃ (ω u : Fin s → Alt2Form (4 * s)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat))) = 4 * s) ∧
      IsFourFormSyzygy ω u ∧ ¬ IsKoszulSyzygy ω u) :=
  Proofs.exterior_4form_koszul_threshold_exact_dichotomy s hs

/-! ### Section 3 — Unstructured `(2, 2)` Degree-4 `MM_n` Collapse (`deg4GateCount ≤ t₄`) -/

/-- Unstructured `(2, 2)` degree-4 program collapse: every `MCProgram N m` satisfying
`IsDeg3OrUnstructured22Program P` with `deg4GateCount P ≤ t₄` collapses on a subspace
`W₁ ≤ 𝔽₂^N` of codimension `≤ 2 * t₄ ^ 2 + 3 * t₄` to a pure degree-`≤ 3` program `P'` with
`degQuotDimOn P' 2 W₁ ≤ degQuotDim P 2` reproducing every globally degree-`≤ 3` affine wire
combination of `P` on `W₁`. -/
theorem unstructured_deg4_collapse_to_deg3_subspace {N m t₄ : ℕ} (P : MCProgram N m)
    (h22 : IsDeg3OrUnstructured22Program P)
    (hcnt : deg4GateCount P ≤ t₄) :
    ∃ (W₁ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
      N - Module.finrank (ZMod 2) W₁ ≤ 2 * t₄ ^ 2 + 3 * t₄ ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₁ => P'.wireZ2 i x.1)) ∧
      degQuotDimOn P' 2 W₁ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₁, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) :=
  Proofs.unstructured_deg4_collapse_to_deg3_subspace P h22 hcnt

/-- Unconditional tensor-rank extraction upper bound (gate-count variant, codimension
`d₂ + 2 t₄² + 3 t₄`) for `IsDeg3OrUnstructured22Program` circuits computing `f2MM n` over `𝔽₂`. -/
theorem track35_unstructured_deg4_mm_peeling_tight {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤
      3150 * C.mcSize :=
  Proofs.track35_unstructured_deg4_mm_peeling_tight C hcomp h22 hcnt

/-- Unconditional tensor-rank extraction upper bound (gate-count variant, codimension
`d₂ + 4 t₄² + 2 t₄`) for `IsDeg3OrUnstructured22Program` circuits computing `f2MM n` over `𝔽₂`. -/
theorem track35_unstructured_deg4_mm_peeling {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 4 * t₄ ^ 2 + 2 * t₄)) ≤
      3150 * C.mcSize :=
  Proofs.track35_unstructured_deg4_mm_peeling C hcomp h22 hcnt

/-- Linear-scale tensor-rank extraction for `IsDeg3OrUnstructured22Program` circuits computing
`f2MM n` whenever `den * (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄) ≤ num * n²` with
`num < den`. -/
theorem track35_unstructured_deg4_mm_linear_scale {n t₄ num den : ℕ}
    (hnum : num < den)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄)
    (hbound : den * (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄) ≤ num * (n * n)) :
    ((den - num) * n) / (2 * den) ≤
      n - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄) ∧
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤
      3150 * C.mcSize :=
  Proofs.track35_unstructured_deg4_mm_linear_scale hnum C hcomp h22 hcnt hbound

/-! ### Section 4 — Degree-4 Gate Anatomy & Exact `4r² + 8r + 2` `polarForm` Wall -/

/-- Exact 4-term Fourier identity for a product of two bits over any field `F` of characteristic
not equal to `2`. -/
theorem fourier_quad_prod_four_term_field {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : ZMod 2) :
    (if a * b = 0 then (1 : F) else -1) =
      (1 / 2 : F) * (1 + (if a = 0 then (1 : F) else -1) +
        (if b = 0 then (1 : F) else -1) - (if a + b = 0 then (1 : F) else -1)) :=
  Proofs.fourier_quad_prod_four_term_field h2 a b

/-- Exact 4-term Walsh correlation sum identity for a product `q₁ * q₂` against any Boolean test
function `h : E → 𝔽₂`. -/
theorem walsh_quad_prod_four_term_sum {E : Type*} [Fintype E] (q₁ q₂ h : E → ZMod 2) :
    2 * (∑ x : E, z2Sign (q₁ x * q₂ x + h x)) =
      (∑ x : E, z2Sign (h x)) + (∑ x : E, z2Sign (q₁ x + h x)) +
      (∑ x : E, z2Sign (q₂ x + h x)) - (∑ x : E, z2Sign (q₁ x + q₂ x + h x)) :=
  Proofs.walsh_quad_prod_four_term_sum q₁ q₂ h

/-- Exact Hamming weight of the canonical symplectic bent quadratic `sympQuad r` on `𝔽₂^{2r}`. -/
theorem sympQuad_wt_exact (r : ℕ) :
    2 * wtZ2 (sympQuad r) + 2 ^ r = 2 ^ (2 * r) :=
  Proofs.sympQuad_wt_exact r

/-- Exact closed-form Hamming weight of the product of two disjoint canonical bent quadratics
`disjointBentQuartic r` on `𝔽₂^{4r}`. -/
theorem disjointBentQuartic_wt_exact (r : ℕ) :
    4 * wtZ2 (disjointBentQuartic r) = (2 ^ (2 * r) - 2 ^ r) ^ 2 :=
  Proofs.disjointBentQuartic_wt_exact r

/-- Strict quarter-weight bound for the product of two disjoint canonical bent quadratics
`disjointBentQuartic r` for every `r ≥ 1`. -/
theorem disjointBentQuartic_strict_quarter_weight (r : ℕ) (hr : 1 ≤ r) :
    4 * wtZ2 (disjointBentQuartic r) < 2 ^ (4 * r) :=
  Proofs.disjointBentQuartic_strict_quarter_weight r hr

/-- Exact integer Walsh sum and `> 1/2` bias inequality for `disjointBentQuartic r` (`r ≥ 1`). -/
theorem disjointBentQuartic_bias_exact_int (r : ℕ) (hr : 1 ≤ r) :
    2 * walshZ2 (disjointBentQuartic r) = (2 : ℤ) ^ (4 * r) + 2 * (2 : ℤ) ^ (3 * r) - (2 : ℤ) ^ (2 * r) ∧
    (2 : ℤ) ^ (4 * r) < 2 * walshZ2 (disjointBentQuartic r) :=
  Proofs.disjointBentQuartic_bias_exact_int r hr

/-- Upper bound `4r² + 8r + 2` on the separable `𝔽₂`-rank of `polarForm (disjointBentQuartic r)`. -/
theorem disjointBentQuartic_polarForm_rank_le (r : ℕ) :
    HasSeparableF2RankLe (polarForm (disjointBentQuartic r)) (4 * r ^ 2 + 8 * r + 2) :=
  Proofs.disjointBentQuartic_polarForm_rank_le r

/-- Matching lower bound `4r² + 8r + 2` on the separable `𝔽₂`-rank of
`polarForm (disjointBentQuartic r)` for every `r ≥ 1`. -/
theorem disjointBentQuartic_polarForm_rank_ge (r : ℕ) (hr : 1 ≤ r) (R : ℕ)
    (hR : HasSeparableF2RankLe (polarForm (disjointBentQuartic r)) R) :
    4 * r ^ 2 + 8 * r + 2 ≤ R :=
  Proofs.disjointBentQuartic_polarForm_rank_ge r hr R hR

/-- Combined degree-4 gate anatomy and exact `4r² + 8r + 2` two-argument `polarForm` rank wall
for the product of two disjoint canonical bent quadratics (`r ≥ 1`). -/
theorem deg4_gate_anatomy_and_polarform_rank_exact {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (r : ℕ) (hr : 1 ≤ r) :
    (∀ a b : ZMod 2,
      (if a * b = 0 then (1 : F) else -1) =
        (1 / 2 : F) * (1 + (if a = 0 then (1 : F) else -1) +
          (if b = 0 then (1 : F) else -1) - (if a + b = 0 then (1 : F) else -1))) ∧
    (4 * wtZ2 (disjointBentQuartic r) < 2 ^ (4 * r)) ∧
    ((2 : ℤ) ^ (4 * r) < 2 * walshZ2 (disjointBentQuartic r)) ∧
    HasSeparableF2RankLe (polarForm (disjointBentQuartic r)) (4 * r ^ 2 + 8 * r + 2) ∧
    ¬ HasSeparableF2RankLe (polarForm (disjointBentQuartic r)) (4 * r ^ 2 + 8 * r + 1) :=
  Proofs.deg4_gate_anatomy_and_polarform_rank_exact h2 r hr

end ExteriorKoszulDeg4
