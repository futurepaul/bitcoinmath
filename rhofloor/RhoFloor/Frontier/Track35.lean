module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track23

/-!
# Track 35: Sharp General-`s` Exterior 4-Form Koszul Rigidity (`min_rank ≥ 4s + 2`),
  Exact Galois Obstruction Family `𝔽_{2^s}^4`, Unstructured `(2, 2)` Degree-4 `MM_n`
  Collapse (`deg4GateCount ≤ t₄`), & Exact `4r² + 8r + 2` Degree-4 `polarForm` Wall

Self-contained Lean 4 formalization importing only Mathlib4 and `RhoFloor.Frontier.Track23`
(transitive `RhoFloor` closure = 1 module; zero gaps, pure Lean kernel proofs).

## Structure & Scholarly Context
1. **Section 1 — Exterior 2-Forms, 3-Forms, & 4-Forms Over `𝔽₂`, Algebraic Bridge, & Linear Engine:**
   - Coordinate-free `Alt2FormOn E`, matrix `Alt2Form N`, `Λ¹ ∧ Λ² → Λ³`, `Λ² ∧ Λ² → Λ⁴`, and contraction.
   - Exact Algebraic Bridge (`quad_mul_deg4_part_eq_wedge`, `sum_quad_mul_isDegLe3_iff_syzygy`):
     4th Boolean derivative of `q₁ · q₂` equals `ω₁ ∧ ω₂`, so `IsDegLe 3 (∑ q_i r_i) ↔ ∑ ω_i ∧ u_i = 0`.
2. **Section 2 — General-`s` Exterior 4-Form Koszul Rigidity (`4s + 2`) & Sharp Galois Family `𝔽_{2^s}^4`:**
   - Three-step binary contraction proof (L1: 3-form rigidity at `2s + 2`; L2: local-to-global linear
     span at `2s + 2`, cf. de Seguins Pazzis 2014 `arXiv:1406.3367` Thm 1.4; L3: wedge independence).
   - `exterior_4form_koszul_rigidity_general_s` (`min_rank ≥ 4s + 2 ⇒ IsKoszulSyzygy`, exact
     `finrank = s(s + 1)/2`, cf. generic complex pencils in Crispin Quiñonez–Lundqvist–Nenashev 2018),
     specializing to `s = 1` (`min_rank ≥ 6`) and `s = 2` (`min_rank ≥ 10`).
   - Sharp Galois obstruction family `galois_obstruction_family_general_s` over `GaloisField 2 s`
     (cf. Weil-descent degree-4 relations in Hodges–Petit–Schlather 2014): for every `s ≥ 1`, explicit
     `ω, u : Fin s → Alt2Form (4 * s)` with `min_rank = 4s` yet exhibiting a non-Koszul 4-form syzygy.
3. **Section 3 — Unstructured `(2, 2)` Degree-4 Gates in `MM_n` Circuits (`IsDeg3OrUnstructured22Program`):**
   - Exact two-branch semantic class: every gate has an equivalent earlier-wire factorization that is
     EITHER (a) a `deg ≤ 3` output with both operands `deg ≤ 3`, OR (b) a product of two `deg ≤ 2`
     operands with unrestricted symplectic rank (nonlinear quartic reuse creating a cubic without a
     `deg ≤ 3` factorization is excluded, e.g. `H = (ab·cd + 1 + ab)(c + d + cd) = c+d+cd+abc+abd`).
     Proves the `deg4GateCount ≤ t₄` gate-count variant of B2.4 (`degQuotDim P 3 ≤ t₄` remains open).
   - Peeling (`≤ 2 t₄² + t₄` cuts), affine-tail cuts (`≤ 2 t₄`), and chronological elimination feed
     into `Track23.deg3_non_erasure_one_cut_peeling` to yield the improved upper bound
     `f2MMTensorRank (n - Nat.sqrt (d₂ + 2 * t₄² + 3 * t₄)) ≤ 3150 * C.mcSize` (and `d₂ + 4 * t₄² + 2 * t₄`),
     giving linear-scale extraction whenever `d₂ + 2 * t₄² + 3 * t₄ ≤ (1 - ε) * n²` (note `d₂ = degQuotDim P 2`
     counts all wires mod `deg ≤ 2`, including quartic classes; Track 30 is a separate coupled track).
4. **Section 4 — Degree-4 Gate Anatomy & Exact `4r² + 8r + 2` `polarForm` Wall:**
   - Exact 4-term Fourier identity over `ℤ` and every field of characteristic `≠ 2`.
   - Exact weight `(2^{2r-1} - 2^{r-1})²` (via Dickson-form symplectic quadratics) and bias `> 1/2`
     of `disjointBentQuartic r` (the product of two disjoint bent quadratics on `4r` variables).
   - Exact separable `𝔽₂`-rank `= 4r² + 8r + 2` of `polarForm (disjointBentQuartic r)` for all `r ≥ 1`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track35

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track23

/-! ## Section 1: Exterior 2-Forms, 3-Forms, & 4-Forms Over `𝔽₂`, Algebraic Bridge, & Linear Engine -/

section ExteriorAlgebra

/-! ### 1.1 Coordinate-Free Alternating 2-Forms (`Alt2FormOn E`) & Matrix Coordinates (`Alt2Form N`) -/

/-- A coordinate-free alternating 2-form on an `𝔽₂`-vector space `E`. -/
structure Alt2FormOn (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] : Type _ where
  bilin : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2
  alt : ∀ x : E, bilin x x = 0

lemma Alt2FormOn.symm {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) (x y : E) : ω.bilin x y = ω.bilin y x := by
  have h := alternating_skew ω.bilin ω.alt x y
  rw [zmod2_neg_eq] at h
  exact h.symm

/-- Symplectic rank of a coordinate-free alternating 2-form `ω : Alt2FormOn E`. -/
noncomputable def Alt2FormOn.sympRank {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) : ℕ :=
  finrank (ZMod 2) (LinearMap.range ω.bilin)

/-- Restriction of a bilinear form `B : E →ₗ E →ₗ 𝔽₂` to a linear subspace `H ≤ E`. -/
def restrictBilin {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (H : Submodule (ZMod 2) E) :
    H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2 where
  toFun x := (B x.1).comp H.subtype
  map_add' _ _ := LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
  map_smul' _ _ := LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul]

/-- Restriction of an alternating 2-form `ω : Alt2FormOn E` to a linear subspace `H ≤ E`. -/
def Alt2FormOn.restrict {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) (H : Submodule (ZMod 2) E) : Alt2FormOn H where
  bilin := restrictBilin ω.bilin H
  alt x := ω.alt x.1

/-- An alternating 2-form on `𝔽₂^N`, represented as a symmetric zero-diagonal `N × N` binary matrix. -/
structure Alt2Form (N : ℕ) : Type where
  mat : Matrix (Fin N) (Fin N) (ZMod 2)
  symm : ∀ i j, mat i j = mat j i
  diag_zero : ∀ i, mat i i = 0

/-- Symplectic rank of `ω : Alt2Form N` (always even). -/
noncomputable def Alt2Form.sympRank {N : ℕ} (ω : Alt2Form N) : ℕ :=
  finrank (ZMod 2) (LinearMap.range (Matrix.toLin' ω.mat))

/-- Zero alternating 2-form on `𝔽₂^N`. -/
def Alt2Form.zero (N : ℕ) : Alt2Form N where
  mat := 0
  symm _ _ := rfl
  diag_zero _ := rfl

/-- Sum of two alternating 2-forms on `𝔽₂^N`. -/
def Alt2Form.add {N : ℕ} (ω₁ ω₂ : Alt2Form N) : Alt2Form N where
  mat := ω₁.mat + ω₂.mat
  symm i j := by simp [ω₁.symm, ω₂.symm]
  diag_zero i := by simp [ω₁.diag_zero, ω₂.diag_zero]

/-- Scalar multiple of an alternating 2-form on `𝔽₂^N`. -/
def Alt2Form.smul {N : ℕ} (c : ZMod 2) (ω : Alt2Form N) : Alt2Form N where
  mat := c • ω.mat
  symm i j := by simp [ω.symm]
  diag_zero i := by simp [ω.diag_zero]

/-- Bilinear form `(x, y) ↦ xᵀ ω.mat y` associated to `ω : Alt2Form N`. -/
def Alt2Form.toBilin {N : ℕ} (ω : Alt2Form N) :
    (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x :=
    { toFun := fun y => ∑ i : Fin N, ∑ j : Fin N, x i * ω.mat i j * y j
      map_add' := fun y₁ y₂ => by
        simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
  map_add' x₁ x₂ := LinearMap.ext fun y => by
    change ∑ i : Fin N, ∑ j : Fin N, (x₁ i + x₂ i) * ω.mat i j * y j =
      (∑ i : Fin N, ∑ j : Fin N, x₁ i * ω.mat i j * y j) +
      (∑ i : Fin N, ∑ j : Fin N, x₂ i * ω.mat i j * y j)
    simp_rw [add_mul, Finset.sum_add_distrib]
  map_smul' c x := LinearMap.ext fun y => by
    change ∑ i : Fin N, ∑ j : Fin N, (c * x i) * ω.mat i j * y j =
      c * ∑ i : Fin N, ∑ j : Fin N, x i * ω.mat i j * y j
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma Alt2Form.toBilin_apply {N : ℕ} (ω : Alt2Form N) (x y : Fin N → ZMod 2) :
    ω.toBilin x y = ∑ i : Fin N, ∑ j : Fin N, x i * ω.mat i j * y j := rfl

lemma Alt2Form.toBilin_single {N : ℕ} (ω : Alt2Form N) (a b : Fin N) :
    ω.toBilin (Pi.single a 1) (Pi.single b 1) = ω.mat a b := by
  rw [Alt2Form.toBilin_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [Pi.single_eq_of_ne hjb]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Pi.single_eq_of_ne hia]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma Alt2Form.toBilin_self {N : ℕ} (ω : Alt2Form N) (x : Fin N → ZMod 2) :
    ω.toBilin x x = 0 := by
  rw [Alt2Form.toBilin_apply]
  -- Pair off-diagonal terms `(i, j)` and `(j, i)` using `ω.symm`, kill diagonal via `ω.diag_zero`.
  have h1 : (∑ i : Fin N, ∑ j : Fin N, x i * ω.mat i j * x j) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), x i * ω.mat i j * x j) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), x i * ω.mat i j * x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : Finset.univ =
        insert i ((Finset.univ.filter fun j : Fin N => i < j) ∪
          (Finset.univ.filter fun j : Fin N => j < i)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hnot : i ∉ (Finset.univ.filter fun j : Fin N => i < j) ∪
        (Finset.univ.filter fun j : Fin N => j < i) := by
      simp
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin N => i < j)
        (Finset.univ.filter fun j : Fin N => j < i) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact lt_asymm hj1 hj2
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert hnot, ω.diag_zero, mul_zero, zero_mul, zero_add, Finset.sum_union hdisj]
  rw [h1]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), x i * ω.mat i j * x j) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), x i * ω.mat i j * x j) := by
    have hleft : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), x i * ω.mat i j * x j) =
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1),
          x p.1 * ω.mat p.1 p.2 * x p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    have hright : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), x i * ω.mat i j * x j) =
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
          x p.1 * ω.mat p.1 p.2 * x p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    rw [hleft, hright]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
    · intro p _; dsimp only; rw [ω.symm]; ring
  rw [hswap, zmod2_add_self]

/-- View `ω : Alt2Form N` as a coordinate-free `Alt2FormOn (Fin N → ZMod 2)`. -/
def Alt2Form.toAlt2FormOn {N : ℕ} (ω : Alt2Form N) : Alt2FormOn (Fin N → ZMod 2) where
  bilin := ω.toBilin
  alt := ω.toBilin_self

/-- Coordinate linear equivalence `(Fin N → ZMod 2) ≃ₗ ((Fin N → ZMod 2) →ₗ ZMod 2)` via dot product. -/
def dualEquivFin (N : ℕ) : (Fin N → ZMod 2) ≃ₗ[ZMod 2] ((Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) where
  toFun v :=
    { toFun := fun y => ∑ j : Fin N, v j * y j
      map_add' := fun y₁ y₂ => by simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  invFun φ j := φ (Pi.single j 1)
  map_add' v₁ v₂ := LinearMap.ext fun y => by
    change ∑ j : Fin N, (v₁ j + v₂ j) * y j =
      (∑ j : Fin N, v₁ j * y j) + (∑ j : Fin N, v₂ j * y j)
    simp_rw [add_mul, Finset.sum_add_distrib]
  map_smul' c v := LinearMap.ext fun y => by
    change ∑ j : Fin N, (c * v j) * y j = c * ∑ j : Fin N, v j * y j
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  left_inv v := by
    funext j
    change ∑ k : Fin N, v k * (Pi.single j (1 : ZMod 2) : Fin N → ZMod 2) k = v j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  right_inv φ := LinearMap.ext fun y => by
    have hy : y = ∑ j : Fin N, y j • (Pi.single j (1 : ZMod 2) : Fin N → ZMod 2) := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro h; exact absurd (Finset.mem_univ k) h
    change ∑ j : Fin N, φ (Pi.single j 1) * y j = φ y
    conv_rhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]

lemma toLin'_eq_dualEquiv_comp_toBilin {N : ℕ} (ω : Alt2Form N) :
    (dualEquivFin N).toLinearMap.comp (Matrix.toLin' ω.mat) = ω.toBilin := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  change ∑ j : Fin N, (Matrix.mulVec ω.mat x) j * y j =
    ∑ i : Fin N, ∑ j : Fin N, x i * ω.mat i j * y j
  simp only [Matrix.mulVec, dotProduct]
  calc ∑ j : Fin N, (∑ i : Fin N, ω.mat j i * x i) * y j
      = ∑ j : Fin N, ∑ i : Fin N, x i * ω.mat i j * y j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [ω.symm j i]; ring
    _ = ∑ i : Fin N, ∑ j : Fin N, x i * ω.mat i j * y j := Finset.sum_comm

lemma Alt2Form.sympRank_eq_toAlt2FormOn {N : ℕ} (ω : Alt2Form N) :
    ω.sympRank = ω.toAlt2FormOn.sympRank := by
  change finrank (ZMod 2) (LinearMap.range (Matrix.toLin' ω.mat)) =
    finrank (ZMod 2) (LinearMap.range ω.toBilin)
  rw [← toLin'_eq_dualEquiv_comp_toBilin ω, LinearMap.range_comp]
  exact ((dualEquivFin N).finrank_map_eq _).symm

lemma sum_toBilin_eq_mat_sum {N s : ℕ} (ω : Fin s → Alt2Form N) (c : Fin s → ZMod 2) :
    (∑ i : Fin s, c i • (ω i).toBilin) =
      (Alt2Form.mk (∑ i : Fin s, c i • (ω i).mat)
        (fun a b => by simp only [Matrix.sum_apply, Matrix.smul_apply]; exact Finset.sum_congr rfl fun i _ => by rw [(ω i).symm])
        (fun a => by simp only [Matrix.sum_apply, Matrix.smul_apply]; exact Finset.sum_eq_zero fun i _ => by rw [(ω i).diag_zero, smul_zero])).toBilin := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Alt2Form.toBilin_apply, Matrix.sum_apply, Matrix.smul_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma finrank_range_sum_toBilin {N s : ℕ} (ω : Fin s → Alt2Form N) (c : Fin s → ZMod 2) :
    finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).toBilin)) =
      finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat))) := by
  let Ω : Alt2Form N :=
    ⟨∑ i : Fin s, c i • (ω i).mat,
      fun a b => by simp only [Matrix.sum_apply, Matrix.smul_apply]; exact Finset.sum_congr rfl fun i _ => by rw [(ω i).symm],
      fun a => by simp only [Matrix.sum_apply, Matrix.smul_apply]; exact Finset.sum_eq_zero fun i _ => by rw [(ω i).diag_zero, smul_zero]⟩
  have h1 : (∑ i : Fin s, c i • (ω i).toBilin) = Ω.toBilin := sum_toBilin_eq_mat_sum ω c
  rw [h1]
  exact (Ω.sympRank_eq_toAlt2FormOn).symm

/-- Build an `Alt2Form N` from a coordinate-free `Alt2FormOn (Fin N → ZMod 2)`. -/
def Alt2Form.ofAlt2FormOn {N : ℕ} (ω : Alt2FormOn (Fin N → ZMod 2)) : Alt2Form N where
  mat i j := ω.bilin (Pi.single i 1) (Pi.single j 1)
  symm _ _ := ω.symm _ _
  diag_zero _ := ω.alt _

lemma Alt2Form.ofAlt2FormOn_toBilin {N : ℕ} (ω : Alt2FormOn (Fin N → ZMod 2)) :
    (Alt2Form.ofAlt2FormOn ω).toBilin = ω.bilin := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have hx : x = ∑ i : Fin N, x i • (Pi.single i (1 : ZMod 2) : Fin N → ZMod 2) := by
    funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hy : y = ∑ j : Fin N, y j • (Pi.single j (1 : ZMod 2) : Fin N → ZMod 2) := by
    funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro h; exact absurd (Finset.mem_univ k) h
  conv_rhs => rw [hx, hy]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Alt2Form.toBilin_apply, Alt2Form.ofAlt2FormOn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-! ### 1.2 Exterior Wedge Products (`Λ¹ ∧ Λ² → Λ³` and `Λ² ∧ Λ² → Λ⁴`) & Contraction Rule -/

/-- Exterior wedge product `(α ∧ B)(w₁, w₂, w₃)` in `Λ³(E)` over `𝔽₂`. -/
def wedge12Eval {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (α : E →ₗ[ZMod 2] ZMod 2) (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (w₁ w₂ w₃ : E) : ZMod 2 :=
  α w₁ * B w₂ w₃ + α w₂ * B w₁ w₃ + α w₃ * B w₁ w₂

/-- Exterior wedge product `(B₁ ∧ B₂)(v₁, v₂, v₃, v₄)` in `Λ⁴(E)` over `𝔽₂`. -/
def wedge22EvalBilin {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (v₁ v₂ v₃ v₄ : E) : ZMod 2 :=
  B₁ v₁ v₂ * B₂ v₃ v₄ + B₁ v₁ v₃ * B₂ v₂ v₄ + B₁ v₁ v₄ * B₂ v₂ v₃ +
  B₁ v₃ v₄ * B₂ v₁ v₂ + B₁ v₂ v₄ * B₂ v₁ v₃ + B₁ v₂ v₃ * B₂ v₁ v₄

/-- Coordinate alternating 4-form `(ω₁ ∧ ω₂)_{a, b, c, d}` in `Λ⁴(𝔽₂^N)` (matching Blueprint B). -/
def wedge22Eval {N : ℕ} (ω₁ ω₂ : Alt2Form N) (a b c d : Fin N) : ZMod 2 :=
  ω₁.mat a b * ω₂.mat c d + ω₁.mat a c * ω₂.mat b d + ω₁.mat a d * ω₂.mat b c +
  ω₁.mat c d * ω₂.mat a b + ω₁.mat b d * ω₂.mat a c + ω₁.mat b c * ω₂.mat a d

/-- Pointwise equality in `Λ⁴(𝔽₂^N)` for a sum of `s` wedge pairs `∑_i ω_i ∧ u_i = 0`. -/
def IsFourFormSyzygy {N s : ℕ} (ω u : Fin s → Alt2Form N) : Prop :=
  ∀ a b c d : Fin N, a < b → b < c → c < d →
    ∑ i : Fin s, wedge22Eval (ω i) (u i) a b c d = 0

/-- Koszul-trivial syzygy `u_i = ∑_j α_{ij} ω_j` with symmetric `α : Matrix (Fin s) (Fin s) (ZMod 2)`. -/
def IsKoszulSyzygy {N s : ℕ} (ω u : Fin s → Alt2Form N) : Prop :=
  ∃ α : Matrix (Fin s) (Fin s) (ZMod 2),
    (∀ i j, α i j = α j i) ∧
    (∀ i x y, (u i).mat x y = ∑ j : Fin s, α i j * (ω j).mat x y)

/-- Coordinate-free 4-form syzygy `∑_i ω_i ∧ u_i = 0` in `Λ⁴(E)`. -/
def IsFourFormSyzygyOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (ω u : Fin s → Alt2FormOn E) : Prop :=
  ∀ v₁ v₂ v₃ v₄ : E, ∑ i : Fin s, wedge22EvalBilin (ω i).bilin (u i).bilin v₁ v₂ v₃ v₄ = 0

/-- Coordinate-free Koszul-trivial syzygy `u_i = ∑_j α_{ij} ω_j` with symmetric `α`. -/
def IsKoszulSyzygyOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (ω u : Fin s → Alt2FormOn E) : Prop :=
  ∃ α : Matrix (Fin s) (Fin s) (ZMod 2),
    (∀ i j, α i j = α j i) ∧
    (∀ i, (u i).bilin = ∑ j : Fin s, α i j • (ω j).bilin)

lemma wedge22EvalBilin_comm {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ = wedge22EvalBilin B₂ B₁ v₁ v₂ v₃ v₄ := by
  unfold wedge22EvalBilin; ring

lemma wedge22EvalBilin_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin B B v₁ v₂ v₃ v₄ = 0 := by
  unfold wedge22EvalBilin
  calc B v₁ v₂ * B v₃ v₄ + B v₁ v₃ * B v₂ v₄ + B v₁ v₄ * B v₂ v₃ +
        B v₃ v₄ * B v₁ v₂ + B v₂ v₄ * B v₁ v₃ + B v₂ v₃ * B v₁ v₄
      = (B v₁ v₂ * B v₃ v₄ + B v₁ v₂ * B v₃ v₄) +
        (B v₁ v₃ * B v₂ v₄ + B v₁ v₃ * B v₂ v₄) +
        (B v₁ v₄ * B v₂ v₃ + B v₁ v₄ * B v₂ v₃) := by ring
    _ = 0 := by simp [zmod2_add_self]

/-- Graded Leibniz contraction rule: `ι_v(B₁ ∧ B₂) = (ι_v B₁) ∧ B₂ + (ι_v B₂) ∧ B₁` in `Λ³(E)`. -/
lemma wedge22EvalBilin_contraction {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v w₁ w₂ w₃ : E) :
    wedge22EvalBilin B₁ B₂ v w₁ w₂ w₃ =
      wedge12Eval (B₁ v) B₂ w₁ w₂ w₃ + wedge12Eval (B₂ v) B₁ w₁ w₂ w₃ := by
  unfold wedge22EvalBilin wedge12Eval; ring

lemma wedge22EvalBilin_add_right {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B₁ B₂ B₃ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin B₁ (B₂ + B₃) v₁ v₂ v₃ v₄ =
      wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ + wedge22EvalBilin B₁ B₃ v₁ v₂ v₃ v₄ := by
  unfold wedge22EvalBilin
  simp only [LinearMap.add_apply]; ring

lemma wedge22EvalBilin_smul_right {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin B₁ (c • B₂) v₁ v₂ v₃ v₄ =
      c * wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ := by
  unfold wedge22EvalBilin
  simp only [LinearMap.smul_apply, smul_eq_mul]; ring

lemma wedge22EvalBilin_sum_right {E ι : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B₁ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (s : Finset ι)
    (F : ι → E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin B₁ (∑ i ∈ s, F i) v₁ v₂ v₃ v₄ =
      ∑ i ∈ s, wedge22EvalBilin B₁ (F i) v₁ v₂ v₃ v₄ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedge22EvalBilin]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, wedge22EvalBilin_add_right, ih, Finset.sum_insert ha]

lemma wedge22EvalBilin_sum_left {E ι : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (s : Finset ι) (F : ι → E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin (∑ i ∈ s, F i) B₂ v₁ v₂ v₃ v₄ =
      ∑ i ∈ s, wedge22EvalBilin (F i) B₂ v₁ v₂ v₃ v₄ := by
  rw [wedge22EvalBilin_comm, wedge22EvalBilin_sum_right]
  exact Finset.sum_congr rfl fun i _ => wedge22EvalBilin_comm _ _ _ _ _ _

lemma wedge22EvalBilin_smul_left {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (c : ZMod 2) (B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin (c • B₁) B₂ v₁ v₂ v₃ v₄ =
      c * wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ := by
  rw [wedge22EvalBilin_comm, wedge22EvalBilin_smul_right, wedge22EvalBilin_comm]

/-- Every Koszul syzygy is automatically a 4-form syzygy in `Λ⁴(E)`. -/
lemma isFourFormSyzygyOn_of_isKoszulSyzygyOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {s : ℕ} {ω u : Fin s → Alt2FormOn E} (hk : IsKoszulSyzygyOn ω u) :
    IsFourFormSyzygyOn ω u := by
  obtain ⟨α, hsymm, hu⟩ := hk
  intro v₁ v₂ v₃ v₄
  have h1 : ∑ i : Fin s, wedge22EvalBilin (ω i).bilin (u i).bilin v₁ v₂ v₃ v₄ =
      ∑ i : Fin s, ∑ j : Fin s, α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu i, wedge22EvalBilin_sum_right]
    refine Finset.sum_congr rfl fun j _ => wedge22EvalBilin_smul_right _ _ _ _ _ _ _
  rw [h1]
  have hsplit : (∑ i : Fin s, ∑ j : Fin s, α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) =
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j),
        α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) +
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i),
        α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : Finset.univ =
        insert i ((Finset.univ.filter fun j : Fin s => i < j) ∪
          (Finset.univ.filter fun j : Fin s => j < i)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hnot : i ∉ (Finset.univ.filter fun j : Fin s => i < j) ∪
        (Finset.univ.filter fun j : Fin s => j < i) := by simp
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin s => i < j)
        (Finset.univ.filter fun j : Fin s => j < i) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    conv_lhs => rw [hs]
    rw [Finset.sum_insert hnot, wedge22EvalBilin_self, mul_zero, zero_add, Finset.sum_union hdisj]
  rw [hsplit]
  have hswap : (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i),
        α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) =
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j),
        α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) := by
    have hL : (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i),
          α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) =
        ∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.2 < p.1),
          α p.1 p.2 * wedge22EvalBilin (ω p.1).bilin (ω p.2).bilin v₁ v₂ v₃ v₄ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    have hR : (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j),
          α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) =
        ∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2),
          α p.1 p.2 * wedge22EvalBilin (ω p.1).bilin (ω p.2).bilin v₁ v₂ v₃ v₄ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
    · intro p _; dsimp only; rw [hsymm p.1 p.2, wedge22EvalBilin_comm]
  rw [hswap, zmod2_add_self]

/-! #### Symmetry, Alternating Property, & Coordinate Basis Equivalence for `wedge22Eval` -/

lemma wedge22Eval_swap12 {N : ℕ} (ω₁ ω₂ : Alt2Form N) (a b c d : Fin N) :
    wedge22Eval ω₁ ω₂ b a c d = wedge22Eval ω₁ ω₂ a b c d := by
  unfold wedge22Eval
  rw [ω₁.symm b a, ω₂.symm b a]; ring

lemma wedge22Eval_swap23 {N : ℕ} (ω₁ ω₂ : Alt2Form N) (a b c d : Fin N) :
    wedge22Eval ω₁ ω₂ a c b d = wedge22Eval ω₁ ω₂ a b c d := by
  unfold wedge22Eval
  rw [ω₁.symm c b, ω₂.symm c b]; ring

lemma wedge22Eval_swap34 {N : ℕ} (ω₁ ω₂ : Alt2Form N) (a b c d : Fin N) :
    wedge22Eval ω₁ ω₂ a b d c = wedge22Eval ω₁ ω₂ a b c d := by
  unfold wedge22Eval
  rw [ω₁.symm d c, ω₂.symm d c]; ring

lemma wedge22Eval_eq_zero_of_eq12 {N : ℕ} (ω₁ ω₂ : Alt2Form N) (a c d : Fin N) :
    wedge22Eval ω₁ ω₂ a a c d = 0 := by
  unfold wedge22Eval
  rw [ω₁.diag_zero, ω₂.diag_zero, zero_mul, mul_zero, zero_add]
  calc ω₁.mat a c * ω₂.mat a d + ω₁.mat a d * ω₂.mat a c + 0 +
        ω₁.mat a d * ω₂.mat a c + ω₁.mat a c * ω₂.mat a d
      = (ω₁.mat a c * ω₂.mat a d + ω₁.mat a c * ω₂.mat a d) +
        (ω₁.mat a d * ω₂.mat a c + ω₁.mat a d * ω₂.mat a c) := by ring
    _ = 0 := by simp [zmod2_add_self]

lemma wedge22Eval_eq_zero_of_not_distinct {N : ℕ} (ω₁ ω₂ : Alt2Form N) (a b c d : Fin N)
    (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
    wedge22Eval ω₁ ω₂ a b c d = 0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact wedge22Eval_eq_zero_of_eq12 ω₁ ω₂ a c d
  · rw [← wedge22Eval_swap23]; exact wedge22Eval_eq_zero_of_eq12 ω₁ ω₂ a b d
  · rw [← wedge22Eval_swap34, ← wedge22Eval_swap23]; exact wedge22Eval_eq_zero_of_eq12 ω₁ ω₂ a b c
  · rw [← wedge22Eval_swap12, ← wedge22Eval_swap23]; exact wedge22Eval_eq_zero_of_eq12 ω₁ ω₂ b a d
  · rw [← wedge22Eval_swap34, ← wedge22Eval_swap12, ← wedge22Eval_swap23]
    exact wedge22Eval_eq_zero_of_eq12 ω₁ ω₂ b a c
  · rw [← wedge22Eval_swap23, ← wedge22Eval_swap12, ← wedge22Eval_swap34, ← wedge22Eval_swap23]
    exact wedge22Eval_eq_zero_of_eq12 ω₁ ω₂ c a b

lemma wedge22Eval_all_of_ordered {N s : ℕ} {ω u : Fin s → Alt2Form N}
    (hord : IsFourFormSyzygy ω u) (a b c d : Fin N) :
    ∑ i : Fin s, wedge22Eval (ω i) (u i) a b c d = 0 := by
  -- Bubble-sort `(a, b, c, d)` into sorted order using adjacent swaps (which preserve `wedge22Eval`).
  have hswap12 : ∀ x y z w,
      (∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w) =
      (∑ i : Fin s, wedge22Eval (ω i) (u i) y x z w) := fun x y z w =>
    Finset.sum_congr rfl fun i _ => (wedge22Eval_swap12 (ω i) (u i) x y z w).symm
  have hswap23 : ∀ x y z w,
      (∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w) =
      (∑ i : Fin s, wedge22Eval (ω i) (u i) x z y w) := fun x y z w =>
    Finset.sum_congr rfl fun i _ => (wedge22Eval_swap23 (ω i) (u i) x y z w).symm
  have hswap34 : ∀ x y z w,
      (∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w) =
      (∑ i : Fin s, wedge22Eval (ω i) (u i) x y w z) := fun x y z w =>
    Finset.sum_congr rfl fun i _ => (wedge22Eval_swap34 (ω i) (u i) x y z w).symm
  have hsorted : ∀ x y z w : Fin N, x ≤ y → y ≤ z → z ≤ w →
      ∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w = 0 := by
    intro x y z w hxy hyz hzw
    rcases eq_or_lt_of_le hxy with rfl | h1
    · exact Finset.sum_eq_zero fun i _ => wedge22Eval_eq_zero_of_not_distinct _ _ _ _ _ _ (Or.inl rfl)
    rcases eq_or_lt_of_le hyz with rfl | h2
    · exact Finset.sum_eq_zero fun i _ =>
        wedge22Eval_eq_zero_of_not_distinct _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rcases eq_or_lt_of_le hzw with rfl | h3
    · exact Finset.sum_eq_zero fun i _ =>
        wedge22Eval_eq_zero_of_not_distinct _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    exact hord x y z w h1 h2 h3
  -- Sort 4 elements via 5 comparisons (sorting network).
  have hstep1 : ∀ x y z w : Fin N,
      (x ≤ y → ∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w = 0) →
      (y ≤ x → ∑ i : Fin s, wedge22Eval (ω i) (u i) y x z w = 0) →
      ∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w = 0 := fun x y z w h1 h2 => by
    rcases le_total x y with h | h
    · exact h1 h
    · rw [hswap12]; exact h2 h
  have hstep2 : ∀ x y z w : Fin N,
      (z ≤ w → ∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w = 0) →
      (w ≤ z → ∑ i : Fin s, wedge22Eval (ω i) (u i) x y w z = 0) →
      ∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w = 0 := fun x y z w h1 h2 => by
    rcases le_total z w with h | h
    · exact h1 h
    · rw [hswap34]; exact h2 h
  have h3 : ∀ x y z w : Fin N, x ≤ y → z ≤ w →
      ∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w = 0 := by
    intro x y z w hxy hzw
    rcases le_total y z with hyz | hzy
    · exact hsorted x y z w hxy hyz hzw
    · rcases le_total x z with hxz | hzx
      · rcases le_total y w with hyw | hwy
        · rw [hswap23]; exact hsorted x z y w hxz hzy hyw
        · rw [hswap23, hswap34]; exact hsorted x z w y hxz hzw hwy
      · rcases le_total y w with hyw | hwy
        · rw [hswap23, hswap12]; exact hsorted z x y w hzx hxy hyw
        · rcases le_total x w with hxw | hwx
          · rw [hswap23, hswap12, hswap34]; exact hsorted z x w y hzx hxw hwy
          · rw [hswap23, hswap12, hswap34, hswap23]; exact hsorted z w x y hzw hwx hxy
  exact hstep1 a b c d
    (fun hab => hstep2 a b c d (fun hcd => h3 a b c d hab hcd) (fun hdc => h3 a b d c hab hdc))
    (fun hba => hstep2 b a c d (fun hcd => h3 b a c d hba hcd) (fun hdc => h3 b a d c hba hdc))

lemma wedge22EvalBilin_toBilin_expand {N : ℕ} (ω₁ ω₂ : Alt2Form N) (v₁ v₂ v₃ v₄ : Fin N → ZMod 2) :
    wedge22EvalBilin ω₁.toBilin ω₂.toBilin v₁ v₂ v₃ v₄ =
      ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
        v₁ a * v₂ b * v₃ c * v₄ d * wedge22Eval ω₁ ω₂ a b c d := by
  have hterm : ∀ (f₁ f₂ : Alt2Form N) (p₁ p₂ p₃ p₄ : Fin N → ZMod 2),
      f₁.toBilin p₁ p₂ * f₂.toBilin p₃ p₄ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          p₁ a * p₂ b * p₃ c * p₄ d * (f₁.mat a b * f₂.mat c d) := by
    intro f₁ f₂ p₁ p₂ p₃ p₄
    simp only [Alt2Form.toBilin_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  have h2 : ∀ (f₁ f₂ : Alt2Form N),
      f₁.toBilin v₁ v₃ * f₂.toBilin v₂ v₄ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          v₁ a * v₂ b * v₃ c * v₄ d * (f₁.mat a c * f₂.mat b d) := by
    intro f₁ f₂
    rw [hterm f₁ f₂ v₁ v₃ v₂ v₄]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => by ring
  have h3 : ∀ (f₁ f₂ : Alt2Form N),
      f₁.toBilin v₁ v₄ * f₂.toBilin v₂ v₃ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          v₁ a * v₂ b * v₃ c * v₄ d * (f₁.mat a d * f₂.mat b c) := by
    intro f₁ f₂
    rw [hterm f₁ f₂ v₁ v₄ v₂ v₃]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ d : Fin N, ∑ b : Fin N, ∑ c : Fin N, v₁ a * v₄ d * v₂ b * v₃ c * (f₁.mat a d * f₂.mat b c)
        = ∑ b : Fin N, ∑ d : Fin N, ∑ c : Fin N, v₁ a * v₄ d * v₂ b * v₃ c * (f₁.mat a d * f₂.mat b c) :=
          Finset.sum_comm
      _ = ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, v₁ a * v₂ b * v₃ c * v₄ d * (f₁.mat a d * f₂.mat b c) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have h4 : ∀ (f₁ f₂ : Alt2Form N),
      f₁.toBilin v₃ v₄ * f₂.toBilin v₁ v₂ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          v₁ a * v₂ b * v₃ c * v₄ d * (f₁.mat c d * f₂.mat a b) := by
    intro f₁ f₂
    rw [mul_comm, hterm f₂ f₁ v₁ v₂ v₃ v₄]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have h5 : ∀ (f₁ f₂ : Alt2Form N),
      f₁.toBilin v₂ v₄ * f₂.toBilin v₁ v₃ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          v₁ a * v₂ b * v₃ c * v₄ d * (f₁.mat b d * f₂.mat a c) := by
    intro f₁ f₂
    rw [mul_comm, h2 f₂ f₁]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have h6 : ∀ (f₁ f₂ : Alt2Form N),
      f₁.toBilin v₂ v₃ * f₂.toBilin v₁ v₄ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          v₁ a * v₂ b * v₃ c * v₄ d * (f₁.mat b c * f₂.mat a d) := by
    intro f₁ f₂
    rw [mul_comm, h3 f₂ f₁]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  unfold wedge22EvalBilin wedge22Eval
  rw [hterm ω₁ ω₂ v₁ v₂ v₃ v₄, h2 ω₁ ω₂, h3 ω₁ ω₂, h4 ω₁ ω₂, h5 ω₁ ω₂, h6 ω₁ ω₂]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- Exact equivalence between coordinate `IsFourFormSyzygy` (on `a < b < c < d`) and
coordinate-free `IsFourFormSyzygyOn` (on all 4-tuples `(v₁, v₂, v₃, v₄)`). -/
theorem isFourFormSyzygy_iff_on {N s : ℕ} (ω u : Fin s → Alt2Form N) :
    IsFourFormSyzygy ω u ↔
      IsFourFormSyzygyOn (fun i => (ω i).toAlt2FormOn) (fun i => (u i).toAlt2FormOn) := by
  constructor
  · intro hsyz v₁ v₂ v₃ v₄
    change ∑ i : Fin s, wedge22EvalBilin (ω i).toBilin (u i).toBilin v₁ v₂ v₃ v₄ = 0
    simp_rw [wedge22EvalBilin_toBilin_expand]
    calc ∑ i : Fin s, ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
            v₁ a * v₂ b * v₃ c * v₄ d * wedge22Eval (ω i) (u i) a b c d
        = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
            v₁ a * v₂ b * v₃ c * v₄ d * (∑ i : Fin s, wedge22Eval (ω i) (u i) a b c d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
      _ = 0 := by
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
            Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
          rw [wedge22Eval_all_of_ordered hsyz a b c d, mul_zero]
  · intro hon a b c d _ _ _
    have h := hon (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) (Pi.single d 1)
    convert h using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change wedge22Eval (ω i) (u i) a b c d =
      wedge22EvalBilin (ω i).toBilin (u i).toBilin
        (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) (Pi.single d 1)
    unfold wedge22Eval wedge22EvalBilin
    simp only [Alt2Form.toBilin_single]

lemma isKoszulSyzygy_iff_on {N s : ℕ} (ω u : Fin s → Alt2Form N) :
    IsKoszulSyzygy ω u ↔
      IsKoszulSyzygyOn (fun i => (ω i).toAlt2FormOn) (fun i => (u i).toAlt2FormOn) := by
  constructor
  · rintro ⟨α, hsymm, hu⟩
    refine ⟨α, hsymm, fun i => LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
    change (u i).toBilin x y = (∑ j : Fin s, α i j • (ω j).toBilin) x y
    rw [sum_toBilin_eq_mat_sum ω (fun j => α i j)]
    simp only [Alt2Form.toBilin_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hu i a b]
  · rintro ⟨α, hsymm, hu⟩
    refine ⟨α, hsymm, fun i a b => ?_⟩
    have h := LinearMap.congr_fun (LinearMap.congr_fun (hu i) (Pi.single a 1)) (Pi.single b 1)
    change (u i).toBilin (Pi.single a 1) (Pi.single b 1) =
      (∑ j : Fin s, α i j • (ω j).toBilin) (Pi.single a 1) (Pi.single b 1) at h
    rw [Alt2Form.toBilin_single] at h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Alt2Form.toBilin_single] at h
    exact h

/-! ### 1.3 Exact Algebraic Bridge (`quad_mul_deg4_part_eq_wedge`) -/

/-- For any quadratic `q : E → 𝔽₂` (`IsDegLe 2 q`), the second discrete derivative
`f2Deriv a (f2Deriv b q) x` is independent of `x` and equals `polarForm q a b`. -/
lemma f2Deriv_two_eq_polarForm_of_isDegLe2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {q : E → ZMod 2} (hq : IsDegLe 2 q) (a b x : E) :
    f2Deriv a (f2Deriv b q) x = polarForm q a b := by
  have h3 := hq ![x, a, b] 0
  change f2Deriv x (f2Deriv a (f2Deriv b q)) 0 = 0 at h3
  simp only [f2Deriv, zero_add] at h3
  have h1 : f2Deriv a (f2Deriv b q) x = q (x + a + b) + q (x + a) + q (x + b) + q x :=
    f2Deriv_two_eq a b q x
  have h2 : f2Deriv a (f2Deriv b q) 0 = polarForm q a b := by
    rw [f2Deriv_two_eq, zero_add, zero_add]; rfl
  have h3' : f2Deriv a (f2Deriv b q) x + f2Deriv a (f2Deriv b q) 0 = 0 := by
    rw [h1, f2Deriv_two_eq, zero_add, zero_add]
    calc q (x + a + b) + q (x + a) + q (x + b) + q x + (q (a + b) + q a + q b + q 0)
        = q (x + a + b) + q (x + a) + (q (x + b) + q x) + (q (a + b) + q a + (q b + q 0)) := by ring
      _ = 0 := by simpa [add_assoc] using h3
  calc f2Deriv a (f2Deriv b q) x
      = (f2Deriv a (f2Deriv b q) x + f2Deriv a (f2Deriv b q) 0) + f2Deriv a (f2Deriv b q) 0 := by
        rw [add_assoc, zmod2_add_self, add_zero]
    _ = polarForm q a b := by rw [h3', zero_add, h2]

lemma f2Deriv_mul_symm {E : Type*} [AddCommGroup E] (a : E) (f g : E → ZMod 2) (x : E) :
    f2Deriv a (fun z => f z * g z) x =
      f2Deriv a f x * g x + f x * f2Deriv a g x + f2Deriv a f x * f2Deriv a g x := by
  rw [f2Deriv_mul]
  have hg : g (x + a) = g x + f2Deriv a g x := by
    unfold f2Deriv
    calc g (x + a) = g (x + a) + (g x + g x) := by rw [zmod2_add_self, add_zero]
      _ = g x + (g (x + a) + g x) := by ring
  rw [hg]; ring

lemma f2Deriv_const_mul {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) (f : E → ZMod 2) :
    f2Deriv a (fun x => c * f x) = fun x => c * f2Deriv a f x :=
  f2Deriv_smul a c f

lemma f2DerivIter_const_mul {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (dirs : Fin k → E) (c : ZMod 2) (f : E → ZMod 2),
      f2DerivIter dirs (fun x => c * f x) = fun x => c * f2DerivIter dirs f x :=
  fun dirs c f => f2DerivIter_smul dirs c f

lemma f2Deriv_three_mul_deg1_deg2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f g : E → ZMod 2} (hf : IsDegLe 1 f) (hg : IsDegLe 2 g) (a b c x : E) :
    f2Deriv a (f2Deriv b (f2Deriv c (fun z => f z * g z))) x =
      f2Deriv a f x * polarForm g b c +
      f2Deriv b f x * polarForm g a c +
      f2Deriv c f x * polarForm g a b := by
  have hstep : ∀ u (p q : E → ZMod 2),
      f2Deriv u (fun z => p z * q z) =
        (fun z => f2Deriv u p z * q z) + (fun z => p z * f2Deriv u q z) +
        (fun z => f2Deriv u p z * f2Deriv u q z) := fun u p q =>
    funext fun z => f2Deriv_mul_symm u p q z
  have hkill2 : ∀ (p : E → ZMod 2), IsDegLe 1 p → f2Deriv a (f2Deriv b p) x = 0 := fun p hp =>
    hp ![a, b] x
  have hkill1 : ∀ (p : E → ZMod 2), IsDegLe 0 p → f2Deriv a p x = 0 := fun p hp =>
    hp ![a] x
  have hconst_deriv1 : ∀ u (p : E → ZMod 2), IsDegLe 1 p → ∀ z, f2Deriv u p z = f2Deriv u p x := by
    intro u p hp z
    have h0 := hp ![z + x, u] x
    change f2Deriv (z + x) (f2Deriv u p) x = 0 at h0
    simp only [f2Deriv] at h0
    have hzx : x + (z + x) = z := by
      have hxx : x + x = 0 := by
        have h := add_smul (1 : ZMod 2) (1 : ZMod 2) x
        have h11 : (1 : ZMod 2) + 1 = 0 := rfl
        rw [h11, zero_smul, one_smul] at h; exact h.symm
      calc x + (z + x) = z + (x + x) := by abel
        _ = z := by rw [hxx, add_zero]
    rw [hzx] at h0
    calc f2Deriv u p z
        = (f2Deriv u p z + f2Deriv u p x) + f2Deriv u p x := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = f2Deriv u p x := by
        have h0' : f2Deriv u p z + f2Deriv u p x = 0 := by simpa [f2Deriv] using h0
        rw [h0', zero_add]
  -- Expand `f2Deriv c (f * g)` and kill the `deg ≤ 1` cross-term under `f2Deriv a (f2Deriv b _)`.
  rw [hstep c f g, f2Deriv_add, f2Deriv_add, f2Deriv_add, f2Deriv_add, Pi.add_apply, Pi.add_apply]
  have hcross_c : f2Deriv a (f2Deriv b (fun z => f2Deriv c f z * f2Deriv c g z)) x = 0 :=
    hkill2 _ (by simpa using isDegLe_mul (isDegLe_deriv hf c) (isDegLe_deriv hg c))
  rw [hcross_c, add_zero]
  -- First term: `f2Deriv c f` is constant!
  have hfc_const : (fun z => f2Deriv c f z * g z) = fun z => f2Deriv c f x * g z :=
    funext fun z => by rw [hconst_deriv1 c f hf z]
  have hterm1 : f2Deriv a (f2Deriv b (fun z => f2Deriv c f z * g z)) x =
      f2Deriv c f x * polarForm g a b := by
    rw [hfc_const, f2Deriv_smul, f2Deriv_smul]; dsimp only
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hg]
  rw [hterm1]
  -- Second term: `f * f2Deriv c g`, expand `f2Deriv b`!
  rw [hstep b f (f2Deriv c g), f2Deriv_add, f2Deriv_add, Pi.add_apply, Pi.add_apply]
  have hcross_b : f2Deriv a (fun z => f2Deriv b f z * f2Deriv b (f2Deriv c g) z) x = 0 :=
    hkill1 _ (by simpa using isDegLe_mul (isDegLe_deriv hf b) (isDegLe_deriv (isDegLe_deriv hg c) b))
  rw [hcross_b, add_zero]
  have hfb_const : (fun z => f2Deriv b f z * f2Deriv c g z) = fun z => f2Deriv b f x * f2Deriv c g z :=
    funext fun z => by rw [hconst_deriv1 b f hf z]
  have hterm2 : f2Deriv a (fun z => f2Deriv b f z * f2Deriv c g z) x =
      f2Deriv b f x * polarForm g a c := by
    rw [hfb_const, f2Deriv_smul]; dsimp only
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hg]
  rw [hterm2]
  -- Third term: `f2Deriv b (f2Deriv c g)` is constant `polarForm g b c`!
  have hgbc_const : (fun z => f z * f2Deriv b (f2Deriv c g) z) =
      fun z => polarForm g b c * f z :=
    funext fun z => by rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hg b c z, mul_comm]
  rw [hgbc_const, f2Deriv_smul]
  ring

/-- **`[EXACT ALGEBRAIC BRIDGE — SINGLE PRODUCT]`:**
For ANY two quadratic functions `q₁, q₂ : E → 𝔽₂` (`IsDegLe 2`) with alternating bilinear polar
forms `B₁, B₂`, the 4th discrete Boolean derivative of `q₁ · q₂` in directions `(v₁, v₂, v₃, v₄)`
equals the exterior 4-form wedge product `wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄` identically! -/
theorem quad_mul_deg4_part_eq_wedge {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {q₁ q₂ : E → ZMod 2} (hq₁ : IsDegLe 2 q₁) (hq₂ : IsDegLe 2 q₂)
    {B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2}
    (hB₁ : ∀ x y, B₁ x y = polarForm q₁ x y) (hB₂ : ∀ x y, B₂ x y = polarForm q₂ x y)
    (v₁ v₂ v₃ v₄ x : E) :
    f2DerivIter ![v₁, v₂, v₃, v₄] (fun z => q₁ z * q₂ z) x =
      wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ := by
  change f2Deriv v₁ (f2Deriv v₂ (f2Deriv v₃ (f2Deriv v₄ (fun z => q₁ z * q₂ z)))) x = _
  have hstep : f2Deriv v₄ (fun z => q₁ z * q₂ z) =
      (fun z => f2Deriv v₄ q₁ z * q₂ z) + (fun z => q₁ z * f2Deriv v₄ q₂ z) +
      (fun z => f2Deriv v₄ q₁ z * f2Deriv v₄ q₂ z) :=
    funext fun z => f2Deriv_mul_symm v₄ q₁ q₂ z
  rw [hstep]
  simp only [f2Deriv_add, Pi.add_apply]
  have hcross : f2Deriv v₁ (f2Deriv v₂ (f2Deriv v₃ (fun z => f2Deriv v₄ q₁ z * f2Deriv v₄ q₂ z))) x = 0 :=
    (isDegLe_mul (isDegLe_deriv hq₁ v₄) (isDegLe_deriv hq₂ v₄)) ![v₁, v₂, v₃] x
  rw [hcross, add_zero]
  have hA := f2Deriv_three_mul_deg1_deg2 (isDegLe_deriv hq₁ v₄) hq₂ v₁ v₂ v₃ x
  have hB_comm : (fun z => q₁ z * f2Deriv v₄ q₂ z) = fun z => f2Deriv v₄ q₂ z * q₁ z :=
    funext fun z => mul_comm _ _
  rw [hB_comm]
  have hB := f2Deriv_three_mul_deg1_deg2 (isDegLe_deriv hq₂ v₄) hq₁ v₁ v₂ v₃ x
  rw [hA, hB]
  have h14 : f2Deriv v₁ (f2Deriv v₄ q₁) x = B₁ v₁ v₄ := by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq₁, hB₁]
  have h24 : f2Deriv v₂ (f2Deriv v₄ q₁) x = B₁ v₂ v₄ := by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq₁, hB₁]
  have h34 : f2Deriv v₃ (f2Deriv v₄ q₁) x = B₁ v₃ v₄ := by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq₁, hB₁]
  have g14 : f2Deriv v₁ (f2Deriv v₄ q₂) x = B₂ v₁ v₄ := by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq₂, hB₂]
  have g24 : f2Deriv v₂ (f2Deriv v₄ q₂) x = B₂ v₂ v₄ := by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq₂, hB₂]
  have g34 : f2Deriv v₃ (f2Deriv v₄ q₂) x = B₂ v₃ v₄ := by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq₂, hB₂]
  rw [h14, h24, h34, g14, g24, g34, ← hB₁ v₁ v₂, ← hB₁ v₁ v₃, ← hB₁ v₂ v₃,
    ← hB₂ v₁ v₂, ← hB₂ v₁ v₃, ← hB₂ v₂ v₃]
  unfold wedge22EvalBilin; ring

/-- **`[EXACT ALGEBRAIC BRIDGE — SINGLE PRODUCT EQUIVALENCE]`:**
`q₁ · q₂` lies in `RM(3)` (`IsDegLe 3`) if and only if `ω₁ ∧ ω₂ = 0` in `Λ⁴(E)`! -/
theorem quad_mul_isDegLe3_iff_wedge_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {q₁ q₂ : E → ZMod 2} (hq₁ : IsDegLe 2 q₁) (hq₂ : IsDegLe 2 q₂)
    {B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2}
    (hB₁ : ∀ x y, B₁ x y = polarForm q₁ x y) (hB₂ : ∀ x y, B₂ x y = polarForm q₂ x y) :
    IsDegLe 3 (fun z => q₁ z * q₂ z) ↔
      ∀ v₁ v₂ v₃ v₄ : E, wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ = 0 := by
  constructor
  · intro h3 v₁ v₂ v₃ v₄
    rw [← quad_mul_deg4_part_eq_wedge hq₁ hq₂ hB₁ hB₂ v₁ v₂ v₃ v₄ 0]
    exact h3 ![v₁, v₂, v₃, v₄] 0
  · intro hw dirs x
    have hdirs : dirs = ![dirs 0, dirs 1, dirs 2, dirs 3] := by
      funext i; fin_cases i <;> rfl
    rw [hdirs, quad_mul_deg4_part_eq_wedge hq₁ hq₂ hB₁ hB₂]
    exact hw _ _ _ _

lemma f2DerivIter_sum {E ι : Type*} [AddCommGroup E] (s : Finset ι) :
    ∀ {k : ℕ} (dirs : Fin k → E) (F : ι → E → ZMod 2) (x : E),
      f2DerivIter dirs (fun z => ∑ i ∈ s, F i z) x = ∑ i ∈ s, f2DerivIter dirs (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
          intro dirs F x
          simp only [Finset.sum_empty, f2DerivIter, f2Deriv]
          have h0 : ∀ y, f2DerivIter (fun i : Fin k => dirs i.succ) (fun _ => (0 : ZMod 2)) y = 0 := fun y => by
            simpa [Finset.sum_empty] using ih (fun i => dirs i.succ) F y
          rw [h0, h0, add_zero]
  | @insert a t ha ih =>
      intro k dirs F x
      have hfn : (fun z => ∑ i ∈ insert a t, F i z) = F a + (fun z => ∑ i ∈ t, F i z) :=
        funext fun z => Finset.sum_insert ha
      rw [hfn, f2DerivIter_add, Pi.add_apply, ih, Finset.sum_insert ha]

/-- **`[EXACT ALGEBRAIC BRIDGE — GENERAL s-SUM SYZYGY EQUIVALENCE]`:**
A sum `∑_{i=1}^s q_i · r_i` of products of quadratics lies in `RM(3)` (`IsDegLe 3`)
if and only if `∑_{i=1}^s ω_i ∧ u_i = 0` in `Λ⁴(E)`! -/
theorem sum_quad_mul_isDegLe3_iff_syzygy {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {s : ℕ} {q r : Fin s → E → ZMod 2}
    (hq : ∀ i, IsDegLe 2 (q i)) (hr : ∀ i, IsDegLe 2 (r i))
    {Bq Br : Fin s → E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2}
    (hBq : ∀ i x y, Bq i x y = polarForm (q i) x y)
    (hBr : ∀ i x y, Br i x y = polarForm (r i) x y) :
    IsDegLe 3 (fun z => ∑ i : Fin s, q i z * r i z) ↔
      ∀ v₁ v₂ v₃ v₄ : E, ∑ i : Fin s, wedge22EvalBilin (Bq i) (Br i) v₁ v₂ v₃ v₄ = 0 := by
  constructor
  · intro h3 v₁ v₂ v₃ v₄
    have h0 := h3 ![v₁, v₂, v₃, v₄] 0
    rw [f2DerivIter_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (quad_mul_deg4_part_eq_wedge (hq i) (hr i) (hBq i) (hBr i) v₁ v₂ v₃ v₄ 0).symm
  · intro hw dirs x
    have hdirs : dirs = ![dirs 0, dirs 1, dirs 2, dirs 3] := by
      funext i; fin_cases i <;> rfl
    rw [hdirs, f2DerivIter_sum]
    calc ∑ i : Fin s, f2DerivIter ![dirs 0, dirs 1, dirs 2, dirs 3] (fun z => q i z * r i z) x
        = ∑ i : Fin s, wedge22EvalBilin (Bq i) (Br i) (dirs 0) (dirs 1) (dirs 2) (dirs 3) :=
          Finset.sum_congr rfl fun i _ =>
            quad_mul_deg4_part_eq_wedge (hq i) (hr i) (hBq i) (hBr i) _ _ _ _ x
      _ = 0 := hw _ _ _ _

/-! ### 1.4 Core Linear-Algebraic Engine (Rank-Restriction & Kernel-Inclusion Duality) -/

/-- Generic rank inequality for linear composition over any field `K`:
`rank(f) ≤ rank(g ∘ f) + dim(ker g)`. -/
lemma finrank_range_le_comp_add_ker {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) :
    finrank K (LinearMap.range f) ≤
      finrank K (LinearMap.range (g.comp f)) + finrank K (LinearMap.ker g) := by
  let gR : LinearMap.range f →ₗ[K] C := g.comp (LinearMap.range f).subtype
  have hrg : LinearMap.range gR = LinearMap.range (g.comp f) := by
    ext z; simp [gR, LinearMap.mem_range]
  have hker : finrank K (LinearMap.ker gR) ≤ finrank K (LinearMap.ker g) := by
    have hle : (LinearMap.ker gR).map (LinearMap.range f).subtype ≤ LinearMap.ker g := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.range f) (LinearMap.ker gR)]
    exact Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker gR
  rw [hrg] at hrn
  omega

/-- Restricting ANY bilinear form `B : E →ₗ E →ₗ 𝔽₂` to a subspace `H ≤ E` drops its rank
by at most `2 * codim(H)`: `rank(B) ≤ rank(B|_H) + 2 * (dim E - dim H)`. -/
lemma finrank_range_restrict_ge {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (H : Submodule (ZMod 2) E) :
    finrank (ZMod 2) (LinearMap.range B) ≤
      finrank (ZMod 2) (LinearMap.range (restrictBilin B H)) +
        2 * (finrank (ZMod 2) E - finrank (ZMod 2) H) := by
  let B₁ : H →ₗ[ZMod 2] (E →ₗ[ZMod 2] ZMod 2) := B.comp H.subtype
  have hker₁ : finrank (ZMod 2) (LinearMap.ker B₁) ≤ finrank (ZMod 2) (LinearMap.ker B) := by
    have hle : (LinearMap.ker B₁).map H.subtype ≤ LinearMap.ker B := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    rw [← Submodule.finrank_map_subtype_eq H (LinearMap.ker B₁)]
    exact Submodule.finrank_mono hle
  have hrnB := LinearMap.finrank_range_add_finrank_ker B
  have hrnB₁ := LinearMap.finrank_range_add_finrank_ker B₁
  have hH_le : finrank (ZMod 2) H ≤ finrank (ZMod 2) E := Submodule.finrank_le H
  let res : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (H →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun φ => φ.comp H.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have hres_surj : Function.Surjective res := by
    intro ψ
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl H
    refine ⟨ψ.comp (Submodule.projectionOnto H C hC), LinearMap.ext fun x => ?_⟩
    change ψ (Submodule.projectionOnto H C hC x.1) = ψ x
    rw [Submodule.projectionOnto_apply_left hC x]
  have hker_res : finrank (ZMod 2) (LinearMap.ker res) = finrank (ZMod 2) E - finrank (ZMod 2) H := by
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top,
      Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at hrn
    omega
  have hcomp : restrictBilin B H = res.comp B₁ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  have hstep2 := finrank_range_le_comp_add_ker B₁ res
  rw [← hcomp] at hstep2
  omega

/-- If a bilinear form `B : E →ₗ E →ₗ 𝔽₂` vanishes identically on `K × K`, then
`rank(B) ≤ 2 * (dim E - dim K)`. -/
lemma finrank_range_le_two_mul_codim_of_vanish {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (K : Submodule (ZMod 2) E)
    (hvan : ∀ x ∈ K, ∀ y ∈ K, B x y = 0) :
    finrank (ZMod 2) (LinearMap.range B) ≤ 2 * (finrank (ZMod 2) E - finrank (ZMod 2) K) := by
  have h0 : restrictBilin B K = 0 := LinearMap.ext fun x => LinearMap.ext fun y => hvan x.1 x.2 y.1 y.2
  have h := finrank_range_restrict_ge B K
  rw [h0, LinearMap.range_zero, finrank_bot, zero_add] at h
  exact h

/-- Codimension of an intersection of `s` linear functional kernels is at most `s`. -/
lemma codim_iInf_ker_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (g : Fin s → (E →ₗ[ZMod 2] ZMod 2)) :
    finrank (ZMod 2) E - finrank (ZMod 2) (↥(⨅ j : Fin s, LinearMap.ker (g j))) ≤ s := by
  let Φ : E →ₗ[ZMod 2] (Fin s → ZMod 2) :=
    { toFun := fun x j => g j x
      map_add' := fun x y => by funext j; exact map_add (g j) x y
      map_smul' := fun c x => by funext j; exact map_smul (g j) c x }
  have hker : LinearMap.ker Φ = ⨅ j : Fin s, LinearMap.ker (g j) := by
    ext x; simp only [LinearMap.mem_ker, Submodule.mem_iInf]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hker] at hrn
  have hrg : finrank (ZMod 2) (LinearMap.range Φ) ≤ s := by
    have hle := Submodule.finrank_le (LinearMap.range Φ)
    rwa [Module.finrank_fin_fun] at hle
  omega

/-- Finite-dimensional kernel-inclusion duality: if `⋂_j ker(g j) ≤ ker f`, then `f` lies in
`span {g j}`. -/
lemma exists_linComb_of_iInf_ker_le_ker {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {s : ℕ} (f : E →ₗ[ZMod 2] ZMod 2) (g : Fin s → (E →ₗ[ZMod 2] ZMod 2))
    (hle : (⨅ j : Fin s, LinearMap.ker (g j)) ≤ LinearMap.ker f) :
    ∃ a : Fin s → ZMod 2, f = ∑ j : Fin s, a j • g j := by
  let Φ : E →ₗ[ZMod 2] (Fin s → ZMod 2) :=
    { toFun := fun x j => g j x
      map_add' := fun x y => by funext j; exact map_add (g j) x y
      map_smul' := fun c x => by funext j; exact map_smul (g j) c x }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker f := by
    intro x hx
    apply hle
    rw [Submodule.mem_iInf]
    exact fun j => congrFun hx j
  -- Factor `f` through `range Φ` and extend via a direct complement in `Fin s → ZMod 2`.
  have hex_bar : ∀ y : LinearMap.range Φ, ∃ z : ZMod 2, ∀ x : E, Φ x = y.1 → f x = z := by
    rintro ⟨_, x₀, rfl⟩
    refine ⟨f x₀, fun x hx => ?_⟩
    have hsub : x - x₀ ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker, map_sub, hx, sub_self]
    have hf0 : f (x - x₀) = 0 := hker hsub
    rw [map_sub, sub_eq_zero] at hf0
    exact hf0
  let fbar : LinearMap.range Φ →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y => Classical.choose (hex_bar y)
      map_add' := fun y₁ y₂ => by
        obtain ⟨x₁, hx₁⟩ := y₁.2
        obtain ⟨x₂, hx₂⟩ := y₂.2
        have h1 := Classical.choose_spec (hex_bar y₁) x₁ hx₁
        have h2 := Classical.choose_spec (hex_bar y₂) x₂ hx₂
        have h12 := Classical.choose_spec (hex_bar (y₁ + y₂)) (x₁ + x₂) (by rw [map_add, hx₁, hx₂]; rfl)
        rw [← h12, map_add, h1, h2]
      map_smul' := fun c y => by
        obtain ⟨x, hx⟩ := y.2
        have h1 := Classical.choose_spec (hex_bar y) x hx
        have h2 := Classical.choose_spec (hex_bar (c • y)) (c • x) (by rw [map_smul, hx]; rfl)
        rw [← h2, map_smul, h1]; rfl }
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range Φ)
  let ftilde : (Fin s → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    fbar.comp (Submodule.projectionOnto (LinearMap.range Φ) C hC)
  refine ⟨fun j => ftilde (Pi.single j 1), LinearMap.ext fun x => ?_⟩
  have hfx : f x = ftilde (Φ x) := by
    have hproj : Submodule.projectionOnto (LinearMap.range Φ) C hC (Φ x) = ⟨Φ x, ⟨x, rfl⟩⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨Φ x, ⟨x, rfl⟩⟩
    change f x = fbar (Submodule.projectionOnto (LinearMap.range Φ) C hC (Φ x))
    rw [hproj]
    exact Classical.choose_spec (hex_bar ⟨Φ x, ⟨x, rfl⟩⟩) x rfl
  rw [hfx]
  have hΦx : Φ x = ∑ j : Fin s, (g j x) • Pi.single j (1 : ZMod 2) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [Φ]
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro h; exact absurd (Finset.mem_univ k) h
  conv_lhs => rw [hΦx]
  rw [map_sum]
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Dual surjectivity: linearly independent functionals `β : Fin r → H*` possess dual vectors
`w ∈ H` with `β k w = 1` and `β j w = 0` for all `j ≠ k`. -/
lemma exists_dual_vector_of_linearIndependent {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    {r : ℕ} (β : Fin r → (H →ₗ[ZMod 2] ZMod 2)) (hli : LinearIndependent (ZMod 2) β)
    (k : Fin r) :
    ∃ w : H, β k w = 1 ∧ ∀ j : Fin r, j ≠ k → β j w = 0 := by
  let Φ : H →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun x j => β j x
      map_add' := fun x y => by funext j; exact map_add (β j) x y
      map_smul' := fun c x => by funext j; exact map_smul (β j) c x }
  have hsurj : Function.Surjective Φ := by
    by_contra hns
    have hrg_ne : LinearMap.range Φ ≠ ⊤ := fun htop => hns (LinearMap.range_eq_top.mp htop)
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range Φ)
    have hC_ne : C ≠ ⊥ := by
      intro hbot
      apply hrg_ne
      have hsup := hC.sup_eq_top
      rwa [hbot, sup_bot_eq] at hsup
    obtain ⟨v₀, hv₀C, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    let v₀C : C := ⟨v₀, hv₀C⟩
    obtain ⟨D, hD⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) ({v₀C} : Set C))
    have hex_ψ : ∃ ψ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        ψ v₀ = 1 ∧ ∀ y ∈ LinearMap.range Φ, ψ y = 0 := by
      let L₀ : Submodule (ZMod 2) (Fin r → ZMod 2) := LinearMap.range Φ
      let pC : (Fin r → ZMod 2) →ₗ[ZMod 2] C := Submodule.projectionOnto C L₀ hC.symm
      let pSpan : C →ₗ[ZMod 2] Submodule.span (ZMod 2) ({v₀C} : Set C) :=
        Submodule.projectionOnto _ D hD
      let coord : Submodule.span (ZMod 2) ({v₀C} : Set C) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun z => if z.1 = 0 then 0 else 1
          map_add' := fun z₁ z₂ => by
            have hz : ∀ z : Submodule.span (ZMod 2) ({v₀C} : Set C),
                z.1 = 0 ∨ z.1 = v₀C := fun z => by
              rcases Submodule.mem_span_singleton.mp z.2 with ⟨c, hc⟩
              rcases zmod2_eq_zero_or_one c with rfl | rfl
              · left; simpa using hc.symm
              · right; simpa using hc.symm
            have hne0 : v₀C ≠ 0 := fun h => hv₀_ne (congrArg Subtype.val h)
            rcases hz z₁ with h1 | h1 <;> rcases hz z₂ with h2 | h2
            · simp [h1, h2]
            · simp [h1, h2, hne0]
            · simp [h1, h2, hne0]
            · have hsum : (z₁ + z₂).1 = 0 := by
                change z₁.1 + z₂.1 = 0; rw [h1, h2]
                have h := add_smul (1 : ZMod 2) (1 : ZMod 2) v₀C
                have h11 : (1 : ZMod 2) + 1 = 0 := rfl
                rw [h11, zero_smul, one_smul] at h; exact h.symm
              simp [h1, h2, hne0, hsum, zmod2_add_self]
          map_smul' := fun c z => by
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · simp
            · simp }
      refine ⟨coord.comp (pSpan.comp pC), ?_, fun y hy => ?_⟩
      · have hp1 : pC v₀ = v₀C := Submodule.projectionOnto_apply_left hC.symm v₀C
        have hmemS : v₀C ∈ Submodule.span (ZMod 2) ({v₀C} : Set C) :=
          Submodule.subset_span (Set.mem_singleton _)
        have hp2 : pSpan v₀C = ⟨v₀C, hmemS⟩ :=
          Submodule.projectionOnto_apply_left hD ⟨v₀C, hmemS⟩
        change coord (pSpan (pC v₀)) = 1
        rw [hp1, hp2]
        have hne0 : v₀C ≠ 0 := fun h => hv₀_ne (congrArg Subtype.val h)
        simp [coord, hne0]
      · have hp1 : pC y = 0 := Submodule.projectionOnto_apply_right hC.symm ⟨y, hy⟩
        change coord (pSpan (pC y)) = 0
        rw [hp1, map_zero, map_zero]
    obtain ⟨ψ, hψ1, hψ0⟩ := hex_ψ
    let c : Fin r → ZMod 2 := fun j => ψ (Pi.single j 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hψ_zero : ψ = 0 := by
        refine LinearMap.ext fun y => ?_
        have hy : y = ∑ j : Fin r, y j • (Pi.single j (1 : ZMod 2) : Fin r → ZMod 2) := by
          funext m; rw [Finset.sum_apply, Finset.sum_eq_single m]
          · simp
          · intro j _ hjm; simp [Pi.single_eq_of_ne (Ne.symm hjm)]
          · intro h; exact absurd (Finset.mem_univ m) h
        conv_lhs => rw [hy]
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, show ψ (Pi.single j 1) = 0 from congrFun hc0 j, smul_zero]
      rw [hψ_zero] at hψ1
      simp at hψ1
    have hlin : ∑ j : Fin r, c j • β j = 0 := by
      refine LinearMap.ext fun x => ?_
      have h0 : ψ (Φ x) = 0 := hψ0 (Φ x) ⟨x, rfl⟩
      have hΦx : Φ x = ∑ j : Fin r, (β j x) • (Pi.single j (1 : ZMod 2) : Fin r → ZMod 2) := by
        funext m; rw [Finset.sum_apply, Finset.sum_eq_single m]
        · simp [Φ]
        · intro j _ hjm; simp [Pi.single_eq_of_ne (Ne.symm hjm)]
        · intro h; exact absurd (Finset.mem_univ m) h
      rw [hΦx, map_sum] at h0
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hzero := (Fintype.linearIndependent_iff.mp hli) c hlin
    exact hc_ne (funext hzero)
  obtain ⟨w, hw⟩ := hsurj (Pi.single k 1)
  refine ⟨w, ?_, fun j hjk => ?_⟩
  · have h := congrFun hw k; simpa [Φ] using h
  · have h := congrFun hw j; simpa [Φ, Pi.single_eq_of_ne hjk] using h

end ExteriorAlgebra

/-! ## Section 2: Flagship General-`s` Exterior 4-Form Koszul Rigidity (`4s + 2`) & Sharp Galois Family `𝔽_{2^s}^4` -/

section KoszulRigidityAndGalois

/-! ### 2.1 Generic Linear-Algebra Helpers & Three Core Rigidity Lemmas (L1, L2, L3) -/

/-- Generic preimage dimension bound over any field `K`:
`dim(f⁻¹(U)) ≤ dim(ker f) + dim(U)`. -/
lemma finrank_comap_le_ker_add {K A B : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (f : A →ₗ[K] B) (U : Submodule K B) :
    finrank K (U.comap f) ≤ finrank K (LinearMap.ker f) + finrank K U := by
  let fU : U.comap f →ₗ[K] U :=
    { toFun := fun x => ⟨f x.1, x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add f _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul f c _) }
  have hrn := LinearMap.finrank_range_add_finrank_ker fU
  have hrg : finrank K (LinearMap.range fU) ≤ finrank K U := Submodule.finrank_le _
  have hker : finrank K (LinearMap.ker fU) ≤ finrank K (LinearMap.ker f) := by
    have hle : (LinearMap.ker fU).map (U.comap f).subtype ≤ LinearMap.ker f := by
      rintro _ ⟨x, hx, rfl⟩
      exact congrArg Subtype.val hx
    rw [← Submodule.finrank_map_subtype_eq (U.comap f) (LinearMap.ker fU)]
    exact Submodule.finrank_mono hle
  omega

/-- Generic finite-spanning basis extraction over ANY field `K`:
any nonzero tuple `α : Fin s → M` spans an `r`-dimensional subspace (`1 ≤ r ≤ s`) with a basis
`β : Fin r → M` such that `α i = ∑ j, M i j • β j` and column `0` of `M` is nonzero. -/
lemma exists_basis_of_nonzero_tuple {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {s : ℕ} (α : Fin s → M) (hne : ∃ i : Fin s, α i ≠ 0) :
    ∃ (r : ℕ) (hr1 : 1 ≤ r) (_ : r ≤ s) (β : Fin r → M) (Mat : Fin s → Fin r → K),
      LinearIndependent K β ∧
      (∀ i : Fin s, α i = ∑ j : Fin r, Mat i j • β j) ∧
      (∃ i : Fin s, Mat i ⟨0, by omega⟩ ≠ 0) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  let W : Submodule K M := Submodule.span K (Set.range α)
  let ψ : (Fin s → K) →ₗ[K] M :=
    { toFun := fun c => ∑ i : Fin s, c i • α i
      map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun k _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hrg : LinearMap.range ψ = W := by
    ext f; simp only [LinearMap.mem_range, W, Submodule.mem_span_range_iff_exists_fun]; rfl
  have : FiniteDimensional K W := by
    rw [← hrg]; infer_instance
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have hmem : α i₀ ∈ W := Submodule.subset_span ⟨i₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hi₀ hmem
  have hr_pos : 1 ≤ finrank K W := by
    have h0 : finrank K W ≠ 0 := fun hz => hW_ne (Submodule.finrank_eq_zero.mp hz)
    omega
  have hr_le : finrank K W ≤ s := by
    rw [← hrg]
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [Module.finrank_fin_fun] at hrn
    omega
  set r : ℕ := finrank K W
  let b := Module.finBasis K W
  let β : Fin r → M := fun j => (b j).1
  have hβ_li : LinearIndependent K β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcW : ∑ j : Fin r, c j • b j = 0 := by
      apply Subtype.ext
      change (∑ j : Fin r, c j • b j).1 = 0
      rw [Submodule.coe_sum]
      simpa [β] using hc
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) c hcW
  let Mat : Fin s → Fin r → K := fun i j =>
    b.repr ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩ j
  have hα_exp : ∀ i : Fin s, α i = ∑ j : Fin r, Mat i j • β j := fun i => by
    have h := b.sum_repr ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hv := congrArg Subtype.val h
    rw [Submodule.coe_sum] at hv
    simpa [Mat, β] using hv.symm
  let k₀ : Fin r := ⟨0, by omega⟩
  have hcol : ∃ i : Fin s, Mat i k₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hb0_mem : (b k₀).1 ∈ Submodule.span K (Set.range α) := (b k₀).2
    rw [Submodule.mem_span_range_iff_exists_fun] at hb0_mem
    obtain ⟨lam, hlam⟩ := hb0_mem
    have hbk : b k₀ = ∑ j : Fin r, (∑ i : Fin s, lam i * Mat i j) • b j := by
      apply Subtype.ext
      rw [← hlam, Submodule.coe_sum]
      calc ∑ i : Fin s, lam i • α i
          = ∑ i : Fin s, lam i • (∑ j : Fin r, Mat i j • β j) :=
            Finset.sum_congr rfl fun i _ => by rw [hα_exp i]
        _ = ∑ i : Fin s, ∑ j : Fin r, (lam i * Mat i j) • β j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
        _ = ∑ j : Fin r, ∑ i : Fin s, (lam i * Mat i j) • β j := Finset.sum_comm
        _ = ∑ j : Fin r, (∑ i : Fin s, lam i * Mat i j) • (b j).1 :=
            Finset.sum_congr rfl fun j _ => by rw [Finset.sum_smul]
    have hrepr := congrArg (b.coord k₀) hbk
    rw [b.coord_apply, b.repr_self, Finsupp.single_eq_same, map_sum] at hrepr
    rw [Finset.sum_eq_single k₀] at hrepr
    · rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hrepr
      have hzero : ∑ i : Fin s, lam i * Mat i k₀ = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
      rw [hzero] at hrepr
      exact one_ne_zero hrepr
    · intro j _ hjk
      rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hjk), smul_zero]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  exact ⟨r, hr_pos, hr_le, β, Mat, hβ_li, hα_exp, hcol⟩

/-- **`[LEMMA L1 — 3-FORM CONTRACTION RIGIDITY AT min_rank ≥ 2s + 2]`:**
If `Ω₁, …, Ω_s ∈ Λ²(H)` satisfy `rank(∑ c_i Ω_i) ≥ 2s + 2` for every nonzero `c : Fin s → 𝔽₂`,
then `∑_i α_i ∧ Ω_i = 0` in `Λ³(H)` forces `α_i = 0` for all `i`. -/
theorem exterior_threeForm_contraction_rigidity
    {H : Type*} [AddCommGroup H] [Module (ZMod 2) H] [FiniteDimensional (ZMod 2) H]
    {s : ℕ} (Ω : Fin s → Alt2FormOn H)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (Ω i).bilin)))
    (α : Fin s → (H →ₗ[ZMod 2] ZMod 2))
    (h3 : ∀ w₁ w₂ w₃ : H, ∑ i : Fin s, wedge12Eval (α i) (Ω i).bilin w₁ w₂ w₃ = 0) :
    ∀ i : Fin s, α i = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr1, hr_le, β, Mat, hβ_li, hα_exp, i_col, hi_col⟩ :=
    exists_basis_of_nonzero_tuple (K := ZMod 2) α hnot
  let k₀ : Fin r := ⟨0, by omega⟩
  let c₀ : Fin s → ZMod 2 := fun i => Mat i k₀
  have hc₀_ne : c₀ ≠ 0 := fun hc0 => hi_col (congrFun hc0 i_col)
  obtain ⟨w, hw1, hw0⟩ := exists_dual_vector_of_linearIndependent β hβ_li k₀
  let K : Submodule (ZMod 2) H := ⨅ j : Fin r, LinearMap.ker (β j)
  have hK_codim : finrank (ZMod 2) H - finrank (ZMod 2) K ≤ r := codim_iInf_ker_le β
  have hvan : ∀ x ∈ K, ∀ y ∈ K, (∑ i : Fin s, c₀ i • (Ω i).bilin) x y = 0 := by
    intro x hx y hy
    have hβx : ∀ j : Fin r, β j x = 0 := fun j => by
      have hx' : x ∈ ⨅ m : Fin r, LinearMap.ker (β m) := hx
      rw [Submodule.mem_iInf] at hx'
      exact hx' j
    have hβy : ∀ j : Fin r, β j y = 0 := fun j => by
      have hy' : y ∈ ⨅ m : Fin r, LinearMap.ker (β m) := hy
      rw [Submodule.mem_iInf] at hy'
      exact hy' j
    have hαx : ∀ i : Fin s, α i x = 0 := fun i => by
      rw [hα_exp i, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun j _ => by simp [hβx j]
    have hαy : ∀ i : Fin s, α i y = 0 := fun i => by
      rw [hα_exp i, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun j _ => by simp [hβy j]
    have hαw : ∀ i : Fin s, α i w = c₀ i := fun i => by
      rw [hα_exp i, LinearMap.sum_apply]
      rw [Finset.sum_eq_single k₀]
      · simp [c₀, hw1]
      · intro j _ hjk; simp [hw0 j hjk]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    have heval := h3 w x y
    simp only [wedge12Eval, hαw, hαx, hαy, zero_mul, add_zero] at heval
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using heval
  have hle := finrank_range_le_two_mul_codim_of_vanish (∑ i : Fin s, c₀ i • (Ω i).bilin) K hvan
  have hge := hrk c₀ hc₀_ne
  omega

/-- **`[LEMMA L2 — LOCAL-TO-GLOBAL LINEAR SPAN AT min_rank ≥ 2s + 2]`:**
If `T₁, …, T_s : E →ₗ W` over `𝔽₂` satisfy `rank(∑ c_i T_i) ≥ 2s + 2` for every nonzero `c`,
and `Tu : E →ₗ W` satisfies `∀ v ∈ E, Tu v ∈ span{T_1 v, …, T_s v}`, then
`Tu ∈ span{T_1, …, T_s}` globally! -/
theorem local_span_implies_global_span
    {E W : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    {s : ℕ} (T : Fin s → (E →ₗ[ZMod 2] W))
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • T i)))
    (Tu : E →ₗ[ZMod 2] W)
    (hloc : ∀ v : E, ∃ a : Fin s → ZMod 2, Tu v = ∑ j : Fin s, a j • T j v) :
    ∃ a : Fin s → ZMod 2, Tu = ∑ j : Fin s, a j • T j := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · refine ⟨0, LinearMap.ext fun v => ?_⟩
    obtain ⟨a, ha⟩ := hloc v
    simpa using ha
  let eE : E ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) E) → ZMod 2) := finEquivOfFinrankEq rfl
  have : Fintype E := Fintype.ofEquiv (Fin (finrank (ZMod 2) E) → ZMod 2) eE.symm.toEquiv
  let N : ℕ := finrank (ZMod 2) E
  have hN_eq : finrank (ZMod 2) E = N := rfl
  have hcardE : Fintype.card E = 2 ^ N := by
    simpa [ZMod.card, hN_eq] using Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
  have hN_ge : 2 * s + 2 ≤ N := by
    let c1 : Fin s → ZMod 2 := Pi.single ⟨0, hs_pos⟩ 1
    have hc1 : c1 ≠ 0 := fun h0 => by
      have h := congrFun h0 ⟨0, hs_pos⟩; simp [c1] at h
    have h1 := hrk c1 hc1
    have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c1 i • T i)
    rw [hN_eq] at hrn
    omega
  choose a ha using hloc
  let Tc : (Fin s → ZMod 2) → (E →ₗ[ZMod 2] W) := fun c => ∑ i : Fin s, c i • T i
  let Sv : E → Submodule (ZMod 2) W := fun v =>
    Submodule.span (ZMod 2) (Set.range fun j : Fin s => T j v)
  have hSv_dim : ∀ v : E, finrank (ZMod 2) (Sv v) ≤ s := fun v => by
    let ψ : (Fin s → ZMod 2) →ₗ[ZMod 2] W :=
      { toFun := fun c => ∑ j : Fin s, c j • T j v
        map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun k _ => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hrg : LinearMap.range ψ = Sv v := by
      ext z; simp only [LinearMap.mem_range, Sv, Submodule.mem_span_range_iff_exists_fun]; rfl
    rw [← hrg]
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [Module.finrank_fin_fun] at hrn
    omega
  let isReg : E → Prop := fun v => ∀ c : Fin s → ZMod 2, c ≠ 0 → Tc c v ≠ 0
  have hpair : ∀ v w : E, isReg v → isReg w → Sv v ⊓ Sv w = ⊥ → a v = a w := by
    intro v w hv hw hdisj
    have heq1 : Tu (v + w) = (∑ j : Fin s, a v j • T j v) + (∑ j : Fin s, a w j • T j w) := by
      rw [map_add, ha v, ha w]
    have heq2 : Tu (v + w) = (∑ j : Fin s, a (v + w) j • T j v) + (∑ j : Fin s, a (v + w) j • T j w) := by
      rw [ha (v + w)]
      simp_rw [map_add, smul_add, Finset.sum_add_distrib]
    have hdiff : ∑ j : Fin s, (a v j - a (v + w) j) • T j v =
        ∑ j : Fin s, (a (v + w) j - a w j) • T j w := by
      have h := heq1.symm.trans heq2
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_sub_iff_add_eq_add]
      calc (∑ j : Fin s, a v j • T j v) + (∑ j : Fin s, a w j • T j w)
          = (∑ j : Fin s, a (v + w) j • T j v) + (∑ j : Fin s, a (v + w) j • T j w) := h
        _ = (∑ j : Fin s, a (v + w) j • T j w) + (∑ j : Fin s, a (v + w) j • T j v) := add_comm _ _
    have hmem_v : (∑ j : Fin s, (a v j - a (v + w) j) • T j v) ∈ Sv v := by
      dsimp only [Sv]; rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun j => a v j - a (v + w) j, rfl⟩
    have hmem_w : (∑ j : Fin s, (a v j - a (v + w) j) • T j v) ∈ Sv w := by
      rw [hdiff]; dsimp only [Sv]; rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun j => a (v + w) j - a w j, rfl⟩
    have h0 : ∑ j : Fin s, (a v j - a (v + w) j) • T j v = 0 := by
      have hinf : (∑ j : Fin s, (a v j - a (v + w) j) • T j v) ∈ Sv v ⊓ Sv w := ⟨hmem_v, hmem_w⟩
      rwa [hdisj, Submodule.mem_bot] at hinf
    have h0w : ∑ j : Fin s, (a (v + w) j - a w j) • T j w = 0 := by rw [← hdiff, h0]
    have hav : a v = a (v + w) := by
      by_contra hne
      have hcne : (fun j => a v j - a (v + w) j) ≠ 0 := fun hz =>
        hne (funext fun j => sub_eq_zero.mp (congrFun hz j))
      exact hv _ hcne (by simpa [Tc, LinearMap.sum_apply, LinearMap.smul_apply] using h0)
    have haw : a (v + w) = a w := by
      by_contra hne
      have hcne : (fun j => a (v + w) j - a w j) ≠ 0 := fun hz =>
        hne (funext fun j => sub_eq_zero.mp (congrFun hz j))
      exact hw _ hcne (by simpa [Tc, LinearMap.sum_apply, LinearMap.smul_apply] using h0w)
    exact hav.trans haw
  have hpre_card : ∀ (v : E) (c : Fin s → ZMod 2), c ≠ 0 →
      (Finset.univ.filter fun w : E => Tc c w ∈ Sv v).card ≤ 2 ^ (N - (s + 2)) := by
    intro v c hc
    have hdim_ker : finrank (ZMod 2) (LinearMap.ker (Tc c)) ≤ N - (2 * s + 2) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (Tc c)
      rw [hN_eq] at hrn
      have hge : 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (Tc c)) := hrk c hc
      omega
    have hdim_pre : finrank (ZMod 2) ((Sv v).comap (Tc c)) ≤ N - (s + 2) := by
      have h1 := finrank_comap_le_ker_add (Tc c) (Sv v)
      have h2 := hSv_dim v
      omega
    have hcard_pre : (Finset.univ.filter fun w : E => Tc c w ∈ Sv v).card =
        2 ^ finrank (ZMod 2) ((Sv v).comap (Tc c)) := by
      rw [← Fintype.card_subtype]
      simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := (Sv v).comap (Tc c))
    rw [hcard_pre]
    exact Nat.pow_le_pow_right (by omega) hdim_pre
  have hker_card : ∀ (c : Fin s → ZMod 2), c ≠ 0 →
      (Finset.univ.filter fun v : E => Tc c v = 0).card ≤ 2 ^ (N - (2 * s + 2)) := by
    intro c hc
    have hdim_ker : finrank (ZMod 2) (LinearMap.ker (Tc c)) ≤ N - (2 * s + 2) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (Tc c)
      rw [hN_eq] at hrn
      have hge : 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (Tc c)) := hrk c hc
      omega
    have hcard_ker : (Finset.univ.filter fun v : E => Tc c v = 0).card =
        2 ^ finrank (ZMod 2) (LinearMap.ker (Tc c)) := by
      rw [← Fintype.card_subtype]
      simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (Tc c))
    rw [hcard_ker]
    exact Nat.pow_le_pow_right (by omega) hdim_ker
  let nzC : Finset (Fin s → ZMod 2) := Finset.univ.filter (· ≠ 0)
  have hnzC_card : nzC.card < 2 ^ s := by
    have h0 : (0 : Fin s → ZMod 2) ∈ (Finset.univ : Finset (Fin s → ZMod 2)) := Finset.mem_univ 0
    have hfilt : nzC = Finset.univ.erase 0 := by ext c; simp [nzC]
    rw [hfilt, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hpos : 0 < 2 ^ s := Nat.pos_of_ne_zero (by positivity)
    omega
  have hex_bridge : ∀ v₁ v₂ : E, ∃ w : E, isReg w ∧ Sv v₁ ⊓ Sv w = ⊥ ∧ Sv v₂ ⊓ Sv w = ⊥ := by
    intro v₁ v₂
    let bad : Finset E :=
      (nzC.biUnion fun c => Finset.univ.filter fun w : E => Tc c w ∈ Sv v₁) ∪
      (nzC.biUnion fun c => Finset.univ.filter fun w : E => Tc c w ∈ Sv v₂)
    have hbad_le : bad.card < Fintype.card E := by
      have h1 : (nzC.biUnion fun c => Finset.univ.filter fun w : E => Tc c w ∈ Sv v₁).card ≤
          nzC.card * 2 ^ (N - (s + 2)) :=
        le_trans Finset.card_biUnion_le
          (by simpa [Finset.sum_const, smul_eq_mul] using
            Finset.sum_le_sum fun c hc => hpre_card v₁ c (Finset.mem_filter.mp hc).2)
      have h2 : (nzC.biUnion fun c => Finset.univ.filter fun w : E => Tc c w ∈ Sv v₂).card ≤
          nzC.card * 2 ^ (N - (s + 2)) :=
        le_trans Finset.card_biUnion_le
          (by simpa [Finset.sum_const, smul_eq_mul] using
            Finset.sum_le_sum fun c hc => hpre_card v₂ c (Finset.mem_filter.mp hc).2)
      have hu : bad.card ≤ 2 * (nzC.card * 2 ^ (N - (s + 2))) := by
        dsimp only [bad]
        have := Finset.card_union_le
          (nzC.biUnion fun c => Finset.univ.filter fun w : E => Tc c w ∈ Sv v₁)
          (nzC.biUnion fun c => Finset.univ.filter fun w : E => Tc c w ∈ Sv v₂)
        omega
      have hpow : 2 * (2 ^ s * 2 ^ (N - (s + 2))) = 2 ^ (N - 1) := by
        calc 2 * (2 ^ s * 2 ^ (N - (s + 2)))
            = 2 ^ (1 + (s + (N - (s + 2)))) := by rw [pow_add, pow_add, pow_one]
          _ = 2 ^ (N - 1) := by congr 1; omega
      have hlt1 : 2 * (nzC.card * 2 ^ (N - (s + 2))) < 2 * (2 ^ s * 2 ^ (N - (s + 2))) := by
        have hpos : 0 < 2 ^ (N - (s + 2)) := Nat.pos_of_ne_zero (by positivity)
        nlinarith
      have hlt2 : 2 ^ (N - 1) < 2 ^ N :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      rw [hcardE]
      calc bad.card ≤ 2 * (nzC.card * 2 ^ (N - (s + 2))) := hu
        _ < 2 * (2 ^ s * 2 ^ (N - (s + 2))) := hlt1
        _ = 2 ^ (N - 1) := hpow
        _ < 2 ^ N := hlt2
    have hne : (Finset.univ \ bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset E) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨w, hw⟩ := hne
    have hw_not : w ∉ bad := (Finset.mem_sdiff.mp hw).2
    have hnot1 : ∀ c : Fin s → ZMod 2, c ≠ 0 → Tc c w ∉ Sv v₁ := fun c hc hmem =>
      hw_not (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩))
    have hnot2 : ∀ c : Fin s → ZMod 2, c ≠ 0 → Tc c w ∉ Sv v₂ := fun c hc hmem =>
      hw_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩))
    refine ⟨w, fun c hc h0 => hnot1 c hc (h0 ▸ (Sv v₁).zero_mem), ?_, ?_⟩
    · rw [eq_bot_iff]; rintro z ⟨hz1, hz2⟩
      have hz2' : z ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin s => T j w) := hz2
      rw [Submodule.mem_span_range_iff_exists_fun] at hz2'
      obtain ⟨c, rfl⟩ := hz2'
      by_cases hc : c = 0
      · subst hc; simp
      · exact absurd (by simpa [Tc, LinearMap.sum_apply, LinearMap.smul_apply] using hz1) (hnot1 c hc)
    · rw [eq_bot_iff]; rintro z ⟨hz1, hz2⟩
      have hz2' : z ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin s => T j w) := hz2
      rw [Submodule.mem_span_range_iff_exists_fun] at hz2'
      obtain ⟨c, rfl⟩ := hz2'
      by_cases hc : c = 0
      · subst hc; simp
      · exact absurd (by simpa [Tc, LinearMap.sum_apply, LinearMap.smul_apply] using hz1) (hnot2 c hc)
  let nonReg : Finset E := nzC.biUnion fun c => Finset.univ.filter fun v : E => Tc c v = 0
  have hnonReg_lt : nonReg.card < 2 ^ (N - 1) := by
    have h1 : nonReg.card ≤ nzC.card * 2 ^ (N - (2 * s + 2)) :=
      le_trans Finset.card_biUnion_le
        (by simpa [Finset.sum_const, smul_eq_mul] using
          Finset.sum_le_sum fun c hc => hker_card c (Finset.mem_filter.mp hc).2)
    have hpos : 0 < 2 ^ (N - (2 * s + 2)) := Nat.pos_of_ne_zero (by positivity)
    have hlt1 : nzC.card * 2 ^ (N - (2 * s + 2)) < 2 ^ s * 2 ^ (N - (2 * s + 2)) := by nlinarith
    have hpow : 2 ^ s * 2 ^ (N - (2 * s + 2)) ≤ 2 ^ (N - 1) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let Reg : Finset E := Finset.univ \ nonReg
  have hReg_gt : 2 ^ (N - 1) < Reg.card := by
    have hcard : Reg.card = Fintype.card E - nonReg.card := by
      simp [Reg, Finset.card_sdiff]
    rw [hcard, hcardE]
    have h2 : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, pow_succ]
      ring
    omega
  have hReg_mem : ∀ v ∈ Reg, isReg v := by
    intro v hv c hc h0
    have hnot : v ∉ nonReg := (Finset.mem_sdiff.mp hv).2
    exact hnot (Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)
  have hReg_ne : Reg.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hReg_ne
  refine ⟨a v₀, ?_⟩
  let D : E →ₗ[ZMod 2] W := Tu - Tc (a v₀)
  have hReg_ker : Reg ⊆ Finset.univ.filter fun v : E => D v = 0 := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨w, hw_reg, hdisj1, hdisj2⟩ := hex_bridge v₀ v
    have hav : a v = a v₀ :=
      (hpair v w (hReg_mem v hv) hw_reg hdisj2).trans (hpair v₀ w (hReg_mem v₀ hv₀) hw_reg hdisj1).symm
    change Tu v - Tc (a v₀) v = 0
    rw [sub_eq_zero, ha v, hav]
    simp [Tc, LinearMap.sum_apply, LinearMap.smul_apply]
  have hker_card_D : (Finset.univ.filter fun v : E => D v = 0).card =
      2 ^ finrank (ZMod 2) (LinearMap.ker D) := by
    rw [← Fintype.card_subtype]
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker D)
  have hdim_D : finrank (ZMod 2) (LinearMap.ker D) = N := by
    have hcard_le := Finset.card_le_card hReg_ker
    rw [hker_card_D] at hcard_le
    have hlt : 2 ^ (N - 1) < 2 ^ finrank (ZMod 2) (LinearMap.ker D) := lt_of_lt_of_le hReg_gt hcard_le
    have hgt : N - 1 < finrank (ZMod 2) (LinearMap.ker D) :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    have hle : finrank (ZMod 2) (LinearMap.ker D) ≤ N := Submodule.finrank_le _
    omega
  have hker_top : LinearMap.ker D = ⊤ :=
    Submodule.eq_top_of_finrank_eq hdim_D
  refine LinearMap.ext fun v => ?_
  have hv0 : D v = 0 := by
    have : v ∈ LinearMap.ker D := by rw [hker_top]; trivial
    exact this
  exact sub_eq_zero.mp hv0

/-- **`[LEMMA L3 — WEDGE PAIR SYMMETRY / INDEPENDENCE AT min_rank ≥ 2s + 2]`:**
If `ω₁, …, ω_s ∈ Λ²(E)` satisfy `rank(∑ c_i ω_i) ≥ 2s + 2` for every nonzero `c : Fin s → 𝔽₂`,
and `∑_{i, j} α_{i, j} (ω_i ∧ ω_j) = 0` in `Λ⁴(E)`, then `α` is symmetric (`α i j = α j i`)!
Equivalently, the `C(s, 2)` wedge products `{ω_i ∧ ω_j : i < j}` are linearly independent in `Λ⁴(E)`. -/
theorem exterior_wedge_pair_symmetric_of_sum_zero
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (α : Matrix (Fin s) (Fin s) (ZMod 2))
    (hsum : ∀ v₁ v₂ v₃ v₄ : E,
      ∑ i : Fin s, ∑ j : Fin s, α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄ = 0) :
    ∀ i j : Fin s, α i j = α j i := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · intro i; exact Fin.elim0 i
  let eE : E ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) E) → ZMod 2) := finEquivOfFinrankEq rfl
  have : Fintype E := Fintype.ofEquiv (Fin (finrank (ZMod 2) E) → ZMod 2) eE.symm.toEquiv
  let N : ℕ := finrank (ZMod 2) E
  have hN_eq : finrank (ZMod 2) E = N := rfl
  have hcardE : Fintype.card E = 2 ^ N := by
    simpa [ZMod.card, hN_eq] using Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
  have hN_ge : 2 * s + 2 ≤ N := by
    let c1 : Fin s → ZMod 2 := Pi.single ⟨0, hs_pos⟩ 1
    have hc1 : c1 ≠ 0 := fun h0 => by have h := congrFun h0 ⟨0, hs_pos⟩; simp [c1] at h
    have h1 := hrk c1 hc1
    have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c1 i • (ω i).bilin)
    rw [hN_eq] at hrn
    omega
  let Tc : (Fin s → ZMod 2) → (E →ₗ[ZMod 2] (E →ₗ[ZMod 2] ZMod 2)) :=
    fun c => ∑ i : Fin s, c i • (ω i).bilin
  let nzC : Finset (Fin s → ZMod 2) := Finset.univ.filter (· ≠ 0)
  have hnzC_card : nzC.card < 2 ^ s := by
    have h0 : (0 : Fin s → ZMod 2) ∈ (Finset.univ : Finset (Fin s → ZMod 2)) := Finset.mem_univ 0
    have hfilt : nzC = Finset.univ.erase 0 := by ext c; simp [nzC]
    rw [hfilt, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hpos : 0 < 2 ^ s := Nat.pos_of_ne_zero (by positivity)
    omega
  let nonReg : Finset E := nzC.biUnion fun c => Finset.univ.filter fun v : E => Tc c v = 0
  have hnonReg_lt : nonReg.card < Fintype.card E := by
    have hker : ∀ c ∈ nzC, (Finset.univ.filter fun v : E => Tc c v = 0).card ≤ 2 ^ (N - (2 * s + 2)) := by
      intro c hc
      have hdim_ker : finrank (ZMod 2) (LinearMap.ker (Tc c)) ≤ N - (2 * s + 2) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (Tc c)
        rw [hN_eq] at hrn
        have hge : 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (Tc c)) := hrk c (Finset.mem_filter.mp hc).2
        omega
      have hcard_ker : (Finset.univ.filter fun v : E => Tc c v = 0).card =
          2 ^ finrank (ZMod 2) (LinearMap.ker (Tc c)) := by
        rw [← Fintype.card_subtype]
        simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (Tc c))
      rw [hcard_ker]
      exact Nat.pow_le_pow_right (by omega) hdim_ker
    have h1 : nonReg.card ≤ nzC.card * 2 ^ (N - (2 * s + 2)) :=
      le_trans Finset.card_biUnion_le
        (by simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hker)
    have hpos : 0 < 2 ^ (N - (2 * s + 2)) := Nat.pos_of_ne_zero (by positivity)
    have hlt1 : nzC.card * 2 ^ (N - (2 * s + 2)) < 2 ^ s * 2 ^ (N - (2 * s + 2)) := by nlinarith
    have hpow : 2 ^ s * 2 ^ (N - (2 * s + 2)) ≤ 2 ^ N := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [hcardE]; omega
  have hex_reg : ∃ v₀ : E, v₀ ∉ nonReg := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset E) ⊆ nonReg := fun v _ => hall v
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨v₀, hv₀⟩ := hex_reg
  let β : Fin s → (E →ₗ[ZMod 2] ZMod 2) := fun k => (ω k).bilin v₀
  have hβ_li : LinearIndependent (ZMod 2) β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hc_ne : c ≠ 0 := fun h0 => hne (fun i => congrFun h0 i)
    have hTc0 : Tc c v₀ = 0 := by
      simpa [Tc, β, LinearMap.sum_apply, LinearMap.smul_apply] using hc
    exact hv₀ (Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTc0⟩⟩)
  let K : Submodule (ZMod 2) E := ⨅ ℓ : Fin s, LinearMap.ker (β ℓ)
  have hK_codim : finrank (ZMod 2) E - finrank (ZMod 2) K ≤ s := codim_iInf_ker_le β
  intro k j
  obtain ⟨w, hw1, hw0⟩ := exists_dual_vector_of_linearIndependent β hβ_li k
  let γ : Fin s → ZMod 2 := fun m => α k m + α m k
  have hvan : ∀ x ∈ K, ∀ y ∈ K, (∑ m : Fin s, γ m • (ω m).bilin) x y = 0 := by
    intro x hx y hy
    have hβx : ∀ ℓ : Fin s, β ℓ x = 0 := fun ℓ => by
      have hx' : x ∈ ⨅ m : Fin s, LinearMap.ker (β m) := hx
      rw [Submodule.mem_iInf] at hx'
      exact hx' ℓ
    have hβy : ∀ ℓ : Fin s, β ℓ y = 0 := fun ℓ => by
      have hy' : y ∈ ⨅ m : Fin s, LinearMap.ker (β m) := hy
      rw [Submodule.mem_iInf] at hy'
      exact hy' ℓ
    have h0 := hsum v₀ w x y
    have hcontr : ∀ a b : Fin s,
        wedge22EvalBilin (ω a).bilin (ω b).bilin v₀ w x y =
          β a w * (ω b).bilin x y + β b w * (ω a).bilin x y := fun a b => by
      rw [wedge22EvalBilin_contraction]
      unfold wedge12Eval
      change β a w * (ω b).bilin x y + β a x * (ω b).bilin w y + β a y * (ω b).bilin w x +
        (β b w * (ω a).bilin x y + β b x * (ω a).bilin w y + β b y * (ω a).bilin w x) = _
      rw [hβx a, hβy a, hβx b, hβy b]; ring
    simp_rw [hcontr] at h0
    have hsplit : (∑ a : Fin s, ∑ b : Fin s, α a b * (β a w * (ω b).bilin x y + β b w * (ω a).bilin x y)) =
        (∑ a : Fin s, ∑ b : Fin s, α a b * β a w * (ω b).bilin x y) +
        (∑ a : Fin s, ∑ b : Fin s, α a b * β b w * (ω a).bilin x y) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit] at h0
    have hfirst : (∑ a : Fin s, ∑ b : Fin s, α a b * β a w * (ω b).bilin x y) =
        ∑ m : Fin s, α k m * (ω m).bilin x y := by
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun m _ => by rw [hw1, mul_one]
      · intro a _ hak
        exact Finset.sum_eq_zero fun m _ => by rw [hw0 a hak, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hsecond : (∑ a : Fin s, ∑ b : Fin s, α a b * β b w * (ω a).bilin x y) =
        ∑ m : Fin s, α m k * (ω m).bilin x y := by
      rw [Finset.sum_comm, Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun m _ => by rw [hw1, mul_one]
      · intro b _ hbk
        exact Finset.sum_eq_zero fun m _ => by rw [hw0 b hbk, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hfirst, hsecond, ← Finset.sum_add_distrib] at h0
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, γ]
    rw [← h0]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hγ0 : γ = 0 := by
    by_contra hne
    have hle := finrank_range_le_two_mul_codim_of_vanish (∑ m : Fin s, γ m • (ω m).bilin) K hvan
    have hge := hrk γ hne
    omega
  have hkj : α k j + α j k = 0 := congrFun hγ0 j
  calc α k j = (α k j + α j k) + α j k := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = α j k := by rw [hkj, zero_add]

/-- Corollary of Lemma L3: when `min_rank ≥ 2s + 2`, the `C(s, 2)` wedge products
`{ω_i ∧ ω_j : i < j}` are linearly independent in `Λ⁴(E)`. -/
theorem exterior_wedge_pair_linear_independent
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (γ : Fin s → Fin s → ZMod 2)
    (hsum : ∀ v₁ v₂ v₃ v₄ : E,
      ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j),
        γ i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄ = 0) :
    ∀ i j : Fin s, i < j → γ i j = 0 := by
  let α : Matrix (Fin s) (Fin s) (ZMod 2) := fun i j => if i < j then γ i j else 0
  have hα_sum : ∀ v₁ v₂ v₃ v₄ : E,
      ∑ i : Fin s, ∑ j : Fin s, α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄ = 0 := by
    intro v₁ v₂ v₃ v₄
    rw [← hsum v₁ v₂ v₃ v₄]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by
      dsimp only [α]; split_ifs <;> simp
  have hsymm := exterior_wedge_pair_symmetric_of_sum_zero ω hrk α hα_sum
  intro i j hij
  have h := hsymm i j
  have hnot : ¬ j < i := lt_asymm hij
  simpa [α, hij, hnot] using h

/-! ### 2.2 Flagship Theorem (`B2.3`): Sharp General-`s` Exterior 4-Form Koszul Rigidity (`4s + 2`) -/

/-- **`[FLAGSHIP — COORDINATE-FREE GENERAL-s EXTERIOR 4-FORM KOSZUL RIGIDITY AT 4s + 2]`:**
For EVERY `s : ℕ`, EVERY finite-dimensional `𝔽₂`-vector space `E`, and EVERY tuple
`ω₁, …, ω_s ∈ Λ²(E)` whose every nonzero `𝔽₂`-linear combination has symplectic rank `≥ 4s + 2`,
EVERY 4-form syzygy `∑_{i=1}^s ω_i ∧ u_i = 0` in `Λ⁴(E)` is Koszul-trivial! -/
theorem exterior_4form_koszul_rigidity_on
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (ω u : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (hsyz : IsFourFormSyzygyOn ω u) :
    IsKoszulSyzygyOn ω u := by
  have hloc : ∀ (i : Fin s) (v : E), ∃ a : Fin s → ZMod 2,
      (u i).bilin v = ∑ j : Fin s, a j • (ω j).bilin v := by
    intro i v
    let Hv : Submodule (ZMod 2) E := ⨅ j : Fin s, LinearMap.ker ((ω j).bilin v)
    have hHv_codim : finrank (ZMod 2) E - finrank (ZMod 2) Hv ≤ s :=
      codim_iInf_ker_le (fun j => (ω j).bilin v)
    have hrk_Hv : ∀ c : Fin s → ZMod 2, c ≠ 0 →
        2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ j : Fin s, c j • ((ω j).restrict Hv).bilin)) := by
      intro c hc
      have hres_eq : (∑ j : Fin s, c j • ((ω j).restrict Hv).bilin) =
          restrictBilin (∑ j : Fin s, c j • (ω j).bilin) Hv := by
        refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
        simp [Alt2FormOn.restrict, restrictBilin, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [hres_eq]
      have h1 := finrank_range_restrict_ge (∑ j : Fin s, c j • (ω j).bilin) Hv
      have h2 := hrk c hc
      omega
    have h3_Hv : ∀ w₁ w₂ w₃ : Hv,
        ∑ j : Fin s, wedge12Eval (((u j).bilin v).comp Hv.subtype) ((ω j).restrict Hv).bilin w₁ w₂ w₃ = 0 := by
      intro w₁ w₂ w₃
      have h0 := hsyz v w₁.1 w₂.1 w₃.1
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [wedge22EvalBilin_contraction]
      have hmem1 : w₁.1 ∈ ⨅ m : Fin s, LinearMap.ker ((ω m).bilin v) := w₁.2
      have hmem2 : w₂.1 ∈ ⨅ m : Fin s, LinearMap.ker ((ω m).bilin v) := w₂.2
      have hmem3 : w₃.1 ∈ ⨅ m : Fin s, LinearMap.ker ((ω m).bilin v) := w₃.2
      rw [Submodule.mem_iInf] at hmem1 hmem2 hmem3
      have h1 : (ω j).bilin v w₁.1 = 0 := hmem1 j
      have h2 : (ω j).bilin v w₂.1 = 0 := hmem2 j
      have h3 : (ω j).bilin v w₃.1 = 0 := hmem3 j
      have hvan1 : wedge12Eval ((ω j).bilin v) (u j).bilin w₁.1 w₂.1 w₃.1 = 0 := by
        unfold wedge12Eval; rw [h1, h2, h3]; ring
      rw [hvan1, zero_add]; rfl
    have hzero := exterior_threeForm_contraction_rigidity
      (fun j => (ω j).restrict Hv) hrk_Hv
      (fun j => ((u j).bilin v).comp Hv.subtype) h3_Hv i
    have hle : Hv ≤ LinearMap.ker ((u i).bilin v) := fun x hx => by
      have := LinearMap.congr_fun hzero ⟨x, hx⟩
      exact this
    exact exists_linComb_of_iInf_ker_le_ker ((u i).bilin v) (fun j => (ω j).bilin v) hle
  have hrk_2s : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ j : Fin s, c j • (ω j).bilin)) := fun c hc => by
    have := hrk c hc; omega
  have hex_α : ∀ i : Fin s, ∃ a : Fin s → ZMod 2, (u i).bilin = ∑ j : Fin s, a j • (ω j).bilin :=
    fun i => local_span_implies_global_span (fun j => (ω j).bilin) hrk_2s (u i).bilin (hloc i)
  choose α hα using hex_α
  have hsum_α : ∀ v₁ v₂ v₃ v₄ : E,
      ∑ i : Fin s, ∑ j : Fin s, α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄ = 0 := by
    intro v₁ v₂ v₃ v₄
    have h0 := hsyz v₁ v₂ v₃ v₄
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hα i, wedge22EvalBilin_sum_right]
    refine Finset.sum_congr rfl fun j _ => (wedge22EvalBilin_smul_right _ _ _ _ _ _ _).symm
  exact ⟨α, exterior_wedge_pair_symmetric_of_sum_zero ω hrk_2s α hsum_α, hα⟩

/-- **`[FLAGSHIP — MATRIX-COORDINATE GENERAL-s KOSZUL RIGIDITY (B2.3)]`:**
For EVERY `N, s : ℕ` and EVERY `ω, u : Fin s → Alt2Form N`:
if every nonzero `𝔽₂`-linear combination `∑ i, c i • ω i` has symplectic rank `≥ 4s + 2`,
then EVERY 4-form syzygy `∑_i ω_i ∧ u_i = 0` in `Λ⁴(𝔽₂^N)` is Koszul-trivial! -/
theorem exterior_4form_koszul_rigidity_general_s
    {N s : ℕ} (ω u : Fin s → Alt2Form N)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      4 * s + 2 ≤ finrank (ZMod 2)
        (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat))))
    (hsyz : IsFourFormSyzygy ω u) :
    IsKoszulSyzygy ω u := by
  rw [isKoszulSyzygy_iff_on]
  refine exterior_4form_koszul_rigidity_on (fun i => (ω i).toAlt2FormOn) (fun i => (u i).toAlt2FormOn)
    (fun c hc => ?_) ((isFourFormSyzygy_iff_on ω u).mp hsyz)
  change 4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).toBilin))
  rw [finrank_range_sum_toBilin]
  exact hrk c hc

/-- **`[s = 1 COROLLARY — SHARP min_rank ≥ 6 BASE CASE]`:**
For any alternating 2-form `ω : Alt2Form N` with `sympRank ω ≥ 6`, `ω ∧ u = 0` in `Λ⁴(𝔽₂^N)`
forces `u = 0` or `u = ω`. -/
theorem exterior_4form_koszul_rigidity_s1
    {N : ℕ} (ω u : Alt2Form N)
    (hrk : 6 ≤ ω.sympRank)
    (hsyz : IsFourFormSyzygy ![ω] ![u]) :
    u = Alt2Form.zero N ∨ u = ω := by
  have hrk1 : ∀ c : Fin 1 → ZMod 2, c ≠ 0 →
      4 * 1 + 2 ≤ finrank (ZMod 2)
        (LinearMap.range (Matrix.toLin' (∑ i : Fin 1, c i • (![ω] i).mat))) := by
    intro c hc
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h1
    · exfalso; exact hc (funext fun i => by fin_cases i; exact h0)
    · have hmat : (∑ i : Fin 1, c i • (![ω] i).mat) = ω.mat := by
        rw [Fin.sum_univ_one]; simp [h1]
      rw [hmat]; exact hrk
  obtain ⟨α, _, hu⟩ := exterior_4form_koszul_rigidity_general_s ![ω] ![u] hrk1 hsyz
  rcases zmod2_eq_zero_or_one (α 0 0) with h0 | h1
  · left
    cases u with
    | mk mat _ _ =>
      congr 1; ext a b
      have := hu 0 a b
      simpa [h0, Alt2Form.zero] using this
  · right
    cases u with
    | mk mat _ _ =>
      cases ω with
      | mk wmat _ _ =>
        congr 1; ext a b
        have := hu 0 a b
        simpa [h1] using this

/-- **`[FLAGSHIP COROLLARY (B2.2b) — SHARP s = 2 KOSZUL RIGIDITY AT min_rank ≥ 10]`:**
For ANY `N : ℕ` and ANY two alternating 2-forms `ω₁, ω₂ : Alt2Form N` with
`rank(ω₁) ≥ 10`, `rank(ω₂) ≥ 10`, and `rank(ω₁ + ω₂) ≥ 10`, EVERY 4-form syzygy
`ω₁ ∧ u + ω₂ ∧ v = 0` in `Λ⁴(𝔽₂^N)` is Koszul-trivial! -/
theorem exterior_4form_koszul_rigidity_s2
    {N : ℕ} (ω₁ ω₂ u v : Alt2Form N)
    (hr1 : 10 ≤ ω₁.sympRank)
    (hr2 : 10 ≤ ω₂.sympRank)
    (hr12 : 10 ≤ (Alt2Form.add ω₁ ω₂).sympRank)
    (hsyz : IsFourFormSyzygy ![ω₁, ω₂] ![u, v]) :
    IsKoszulSyzygy ![ω₁, ω₂] ![u, v] := by
  refine exterior_4form_koszul_rigidity_general_s ![ω₁, ω₂] ![u, v] ?_ hsyz
  intro c hc
  rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
  · exfalso; exact hc (funext fun i => by fin_cases i <;> assumption)
  · have hmat : (∑ i : Fin 2, c i • (![ω₁, ω₂] i).mat) = ω₂.mat := by
      rw [Fin.sum_univ_two]; simp [h0, h1]
    rw [hmat]; exact hr2
  · have hmat : (∑ i : Fin 2, c i • (![ω₁, ω₂] i).mat) = ω₁.mat := by
      rw [Fin.sum_univ_two]; simp [h0, h1]
    rw [hmat]; exact hr1
  · have hmat : (∑ i : Fin 2, c i • (![ω₁, ω₂] i).mat) = (Alt2Form.add ω₁ ω₂).mat := by
      rw [Fin.sum_univ_two]; simp [h0, h1, Alt2Form.add]
    rw [hmat]; exact hr12

/-! ### 2.3 Exact Syzygy Kernel Dimension `s(s + 1) / 2` -/

/-- The `𝔽₂`-vector space of alternating 4-form syzygies `(u_1, …, u_s)` of `ω : Fin s → Alt2FormOn E`. -/
def syzygySubmodule {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E) :
    Submodule (ZMod 2) (Fin s → (E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)) where
  carrier := { u | (∀ i x, u i x x = 0) ∧
    (∀ v₁ v₂ v₃ v₄ : E, ∑ i : Fin s, wedge22EvalBilin (ω i).bilin (u i) v₁ v₂ v₃ v₄ = 0) }
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => Finset.sum_eq_zero fun _ _ => by simp [wedge22EvalBilin]⟩
  add_mem' {u₁ u₂} h1 h2 :=
    ⟨fun i x => by simp [h1.1 i x, h2.1 i x],
     fun v₁ v₂ v₃ v₄ => by
      have ha := h1.2 v₁ v₂ v₃ v₄
      have hb := h2.2 v₁ v₂ v₃ v₄
      calc ∑ i : Fin s, wedge22EvalBilin (ω i).bilin ((u₁ + u₂) i) v₁ v₂ v₃ v₄
          = (∑ i : Fin s, wedge22EvalBilin (ω i).bilin (u₁ i) v₁ v₂ v₃ v₄) +
            (∑ i : Fin s, wedge22EvalBilin (ω i).bilin (u₂ i) v₁ v₂ v₃ v₄) := by
            simp_rw [Pi.add_apply, wedge22EvalBilin_add_right, Finset.sum_add_distrib]
        _ = 0 := by rw [ha, hb, add_zero]⟩
  smul_mem' c {u} h :=
    ⟨fun i x => by simp [h.1 i x],
     fun v₁ v₂ v₃ v₄ => by
      have ha := h.2 v₁ v₂ v₃ v₄
      calc ∑ i : Fin s, wedge22EvalBilin (ω i).bilin ((c • u) i) v₁ v₂ v₃ v₄
          = c * ∑ i : Fin s, wedge22EvalBilin (ω i).bilin (u i) v₁ v₂ v₃ v₄ := by
            simp_rw [Pi.smul_apply, wedge22EvalBilin_smul_right, ← Finset.mul_sum]
        _ = 0 := by rw [ha, mul_zero]⟩

/-- Exact triangular-pair cardinality: `|{ (i, j) : Fin s × Fin s | i ≤ j }| = s * (s + 1) / 2`. -/
lemma card_upperTriPairs (s : ℕ) :
    ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2)).card = s * (s + 1) / 2 := by
  have hdouble : 2 * ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2)).card =
      s * (s + 1) := by
    have hle : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2)).card =
        ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2)).card + s := by
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2))
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 = p.2)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact ne_of_lt h1 h2
      have hunion : (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2) =
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2)) ∪
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 = p.2)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact le_iff_lt_or_eq
      have hdiag : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 = p.2)).card = s := by
        have hbij : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 = p.2)).card =
            (Finset.univ : Finset (Fin s)).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
          · intro i _; exact ⟨(i, i), by simp, rfl⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [hunion, Finset.card_union_of_disjoint hdisj, hdiag]
    have hlt_gt : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2)).card =
        ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.2 < p.1)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
    have hall : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2)).card +
        ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.2 < p.1)).card = s * s := by
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2))
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact not_lt_of_ge h1 h2
      have hunion : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2)) ∪
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.2 < p.1)) = Finset.univ := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_or_gt p.1 p.2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin]
    have hmul : s * (s + 1) = s * s + s := by ring
    omega
  omega

/-- **`[EXACT KERNEL DIMENSION]`:**
Whenever every nonzero `𝔽₂`-combination of `ω₁, …, ω_s` has symplectic rank `≥ 4s + 2`,
the space of 4-form syzygies `syzygySubmodule ω` has exact dimension `s * (s + 1) / 2`
(`1` at `s = 1`, `3` at `s = 2`, `6` at `s = 3`). -/
theorem finrank_syzygySubmodule_eq
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) :
    finrank (ZMod 2) (syzygySubmodule ω) = s * (s + 1) / 2 := by
  let U := { p : Fin s × Fin s // p.1 ≤ p.2 }
  let toSym : (U → ZMod 2) → Matrix (Fin s) (Fin s) (ZMod 2) := fun f i j =>
    if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩
  have htoSym_symm : ∀ f i j, toSym f i j = toSym f j i := fun f i j => by
    dsimp only [toSym]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 : i ≤ j := le_of_lt hlt
      have h2 : ¬ j ≤ i := not_le_of_gt hlt
      simp [h1, h2]
    · simp
    · have h1 : ¬ i ≤ j := not_le_of_gt hgt
      have h2 : j ≤ i := le_of_lt hgt
      simp [h1, h2]
  have hω_li : ∀ c : Fin s → ZMod 2, ∑ j : Fin s, c j • (ω j).bilin = 0 → c = 0 := by
    intro c h0
    by_contra hne
    have hge := hrk c hne
    rw [h0, LinearMap.range_zero, finrank_bot] at hge
    omega
  let Φ : (U → ZMod 2) →ₗ[ZMod 2] syzygySubmodule ω :=
    { toFun := fun f =>
        ⟨fun i => ∑ j : Fin s, toSym f i j • (ω j).bilin,
         ⟨fun i x => by
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
            exact Finset.sum_eq_zero fun j _ => by rw [(ω j).alt x, mul_zero],
          isFourFormSyzygyOn_of_isKoszulSyzygyOn
            (u := fun i => ⟨∑ j : Fin s, toSym f i j • (ω j).bilin, fun x => by
              simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
              exact Finset.sum_eq_zero fun j _ => by rw [(ω j).alt x, mul_zero]⟩)
            ⟨toSym f, htoSym_symm f, fun _ => rfl⟩⟩⟩
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext; funext i
        change (∑ j : Fin s, toSym (f₁ + f₂) i j • (ω j).bilin) =
          (∑ j : Fin s, toSym f₁ i j • (ω j).bilin) + (∑ j : Fin s, toSym f₂ i j • (ω j).bilin)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hadd : toSym (f₁ + f₂) i j = toSym f₁ i j + toSym f₂ i j := by
          dsimp only [toSym]; split_ifs <;> rfl
        rw [hadd, add_smul]
      map_smul' := fun c f => by
        apply Subtype.ext; funext i
        change (∑ j : Fin s, toSym (c • f) i j • (ω j).bilin) =
          c • (∑ j : Fin s, toSym f i j • (ω j).bilin)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsm : toSym (c • f) i j = c * toSym f i j := by
          dsimp only [toSym]; split_ifs <;> rfl
        rw [hsm, smul_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    funext ⟨⟨i, j⟩, hij⟩
    have hi : ∑ m : Fin s, toSym f i m • (ω m).bilin = 0 := congrArg (fun z : syzygySubmodule ω => z.1 i) hf
    have hc0 := hω_li (fun m => toSym f i m) hi
    have hval := congrFun hc0 j
    simpa [toSym, hij] using hval
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨u, hu_alt, hu_syz⟩
    let uForm : Fin s → Alt2FormOn E := fun i => ⟨u i, hu_alt i⟩
    obtain ⟨α, hsymm, hα⟩ := exterior_4form_koszul_rigidity_on ω uForm hrk hu_syz
    refine ⟨fun p => α p.1.1 p.1.2, ?_⟩
    apply Subtype.ext; funext i
    change ∑ j : Fin s, toSym (fun p => α p.1.1 p.1.2) i j • (ω j).bilin = (uForm i).bilin
    rw [hα i]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : toSym (fun p => α p.1.1 p.1.2) i j = α i j := by
      dsimp only [toSym]
      split_ifs with h
      · rfl
      · exact hsymm j i
    rw [heq]
  let e : (U → ZMod 2) ≃ₗ[ZMod 2] syzygySubmodule ω := LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  change Fintype.card { p : Fin s × Fin s // p.1 ≤ p.2 } = s * (s + 1) / 2
  rw [Fintype.card_subtype]
  exact card_upperTriPairs s

/-! ### 2.4 Universal Sharp Galois Obstruction Family `𝔽_{2^s}^4 ≅ 𝔽₂^{4s}` (Sharp for ALL `s ≥ 1`!) -/

/-- Char-2 exterior identity `Ω ∧_K Ω' = 0` on `K^4` for `Ω = e₀*∧e₁* + e₂*∧e₃*`, `Ω' = e₀*∧e₂*`. -/
private lemma galois_omega_wedge_zero {K : Type*} [Field K] [CharP K 2] (v₁ v₂ v₃ v₄ : Fin 4 → K) :
    (v₁ 0 * v₂ 1 + v₁ 1 * v₂ 0 + v₁ 2 * v₂ 3 + v₁ 3 * v₂ 2) * (v₃ 0 * v₄ 2 + v₃ 2 * v₄ 0) +
    (v₁ 0 * v₃ 1 + v₁ 1 * v₃ 0 + v₁ 2 * v₃ 3 + v₁ 3 * v₃ 2) * (v₂ 0 * v₄ 2 + v₂ 2 * v₄ 0) +
    (v₁ 0 * v₄ 1 + v₁ 1 * v₄ 0 + v₁ 2 * v₄ 3 + v₁ 3 * v₄ 2) * (v₂ 0 * v₃ 2 + v₂ 2 * v₃ 0) +
    (v₃ 0 * v₄ 1 + v₃ 1 * v₄ 0 + v₃ 2 * v₄ 3 + v₃ 3 * v₄ 2) * (v₁ 0 * v₂ 2 + v₁ 2 * v₂ 0) +
    (v₂ 0 * v₄ 1 + v₂ 1 * v₄ 0 + v₂ 2 * v₄ 3 + v₂ 3 * v₄ 2) * (v₁ 0 * v₃ 2 + v₁ 2 * v₃ 0) +
    (v₂ 0 * v₃ 1 + v₂ 1 * v₃ 0 + v₂ 2 * v₃ 3 + v₂ 3 * v₃ 2) * (v₁ 0 * v₄ 2 + v₁ 2 * v₄ 0) = 0 := by
  have h2 : (2 : K) = 0 := by
    have := CharP.cast_eq_zero K 2; simpa using this
  have hexp :
      (v₁ 0 * v₂ 1 + v₁ 1 * v₂ 0 + v₁ 2 * v₂ 3 + v₁ 3 * v₂ 2) * (v₃ 0 * v₄ 2 + v₃ 2 * v₄ 0) +
      (v₁ 0 * v₃ 1 + v₁ 1 * v₃ 0 + v₁ 2 * v₃ 3 + v₁ 3 * v₃ 2) * (v₂ 0 * v₄ 2 + v₂ 2 * v₄ 0) +
      (v₁ 0 * v₄ 1 + v₁ 1 * v₄ 0 + v₁ 2 * v₄ 3 + v₁ 3 * v₄ 2) * (v₂ 0 * v₃ 2 + v₂ 2 * v₃ 0) +
      (v₃ 0 * v₄ 1 + v₃ 1 * v₄ 0 + v₃ 2 * v₄ 3 + v₃ 3 * v₄ 2) * (v₁ 0 * v₂ 2 + v₁ 2 * v₂ 0) +
      (v₂ 0 * v₄ 1 + v₂ 1 * v₄ 0 + v₂ 2 * v₄ 3 + v₂ 3 * v₄ 2) * (v₁ 0 * v₃ 2 + v₁ 2 * v₃ 0) +
      (v₂ 0 * v₃ 1 + v₂ 1 * v₃ 0 + v₂ 2 * v₃ 3 + v₂ 3 * v₃ 2) * (v₁ 0 * v₄ 2 + v₁ 2 * v₄ 0) =
      2 * (v₁ 0 * v₂ 0 * v₃ 1 * v₄ 2 + v₁ 0 * v₂ 0 * v₃ 2 * v₄ 1 +
           v₁ 0 * v₂ 1 * v₃ 0 * v₄ 2 + v₁ 0 * v₂ 1 * v₃ 2 * v₄ 0 +
           v₁ 0 * v₂ 2 * v₃ 0 * v₄ 1 + v₁ 0 * v₂ 2 * v₃ 1 * v₄ 0 +
           v₁ 0 * v₂ 2 * v₃ 2 * v₄ 3 + v₁ 0 * v₂ 2 * v₃ 3 * v₄ 2 +
           v₁ 0 * v₂ 3 * v₃ 2 * v₄ 2 +
           v₁ 1 * v₂ 0 * v₃ 0 * v₄ 2 + v₁ 1 * v₂ 0 * v₃ 2 * v₄ 0 +
           v₁ 1 * v₂ 2 * v₃ 0 * v₄ 0 +
           v₁ 2 * v₂ 0 * v₃ 0 * v₄ 1 + v₁ 2 * v₂ 0 * v₃ 1 * v₄ 0 +
           v₁ 2 * v₂ 0 * v₃ 2 * v₄ 3 + v₁ 2 * v₂ 0 * v₃ 3 * v₄ 2 +
           v₁ 2 * v₂ 1 * v₃ 0 * v₄ 0 +
           v₁ 2 * v₂ 2 * v₃ 0 * v₄ 3 + v₁ 2 * v₂ 2 * v₃ 3 * v₄ 0 +
           v₁ 2 * v₂ 3 * v₃ 0 * v₄ 2 + v₁ 2 * v₂ 3 * v₃ 2 * v₄ 0 +
           v₁ 3 * v₂ 0 * v₃ 2 * v₄ 2 +
           v₁ 3 * v₂ 2 * v₃ 0 * v₄ 2 + v₁ 3 * v₂ 2 * v₃ 2 * v₄ 0) := by ring
  rw [hexp, h2, zero_mul]

/-- Coordinate-free Galois obstruction on `V = Fin 4 → K` for any char-2 field `K` of dim `s`. -/
private lemma galois_obstruction_on_field_space
    (K : Type*) [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K] [CharP K 2]
    (s : ℕ) (hs : 1 ≤ s) (hK_dim : finrank (ZMod 2) K = s) :
    ∃ (ω u : Fin s → Alt2FormOn (Fin 4 → K)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 4 * s) ∧
      IsFourFormSyzygyOn ω u ∧
      ¬ IsKoszulSyzygyOn ω u := by
  classical
  have hchar2 : ∀ z : K, z + z = 0 := fun z => by
    have h2 : ((2 : ℕ) : K) = 0 := CharP.cast_eq_zero K 2
    calc z + z = ((2 : ℕ) : K) * z := by push_cast; ring
      _ = 0 := by rw [h2, zero_mul]
  let b : Module.Basis (Fin s) (ZMod 2) K :=
    (Module.finBasis (ZMod 2) K).reindex (finCongr hK_dim)
  let k₀ : Fin s := ⟨0, by omega⟩
  let τ : K →ₗ[ZMod 2] ZMod 2 := b.coord k₀
  let V := Fin 4 → K
  have hV_dim : finrank (ZMod 2) V = 4 * s := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hK_dim]
  let Ω : V → V → K := fun x y => x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2
  let Ω' : V → V → K := fun x y => x 0 * y 2 + x 2 * y 0
  have hΩ_self : ∀ x : V, Ω x x = 0 := fun x => by
    dsimp only [Ω]
    calc x 0 * x 1 + x 1 * x 0 + x 2 * x 3 + x 3 * x 2
        = (x 0 * x 1 + x 0 * x 1) + (x 2 * x 3 + x 2 * x 3) := by ring
      _ = 0 := by rw [hchar2, hchar2, add_zero]
  have hΩ'_self : ∀ x : V, Ω' x x = 0 := fun x => by
    dsimp only [Ω']
    calc x 0 * x 2 + x 2 * x 0 = x 0 * x 2 + x 0 * x 2 := by ring
      _ = 0 := hchar2 _
  let ωV : Fin s → Alt2FormOn V := fun i =>
    { bilin :=
        { toFun := fun x =>
            { toFun := fun y => b.coord i (Ω x y)
              map_add' := fun y₁ y₂ => by
                have h : Ω x (y₁ + y₂) = Ω x y₁ + Ω x y₂ := by
                  change x 0 * (y₁ 1 + y₂ 1) + x 1 * (y₁ 0 + y₂ 0) +
                    x 2 * (y₁ 3 + y₂ 3) + x 3 * (y₁ 2 + y₂ 2) = _
                  dsimp only [Ω]; ring
                rw [h, map_add]
              map_smul' := fun c y => by
                have h : Ω x (c • y) = c • Ω x y := by
                  change x 0 * (c • y 1) + x 1 * (c • y 0) +
                    x 2 * (c • y 3) + x 3 * (c • y 2) = c • Ω x y
                  dsimp only [Ω]; simp only [Algebra.smul_def]; ring
                rw [h, map_smul]; rfl }
          map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
            change b.coord i (Ω (x₁ + x₂) y) = b.coord i (Ω x₁ y) + b.coord i (Ω x₂ y)
            have h : Ω (x₁ + x₂) y = Ω x₁ y + Ω x₂ y := by
              change (x₁ 0 + x₂ 0) * y 1 + (x₁ 1 + x₂ 1) * y 0 +
                (x₁ 2 + x₂ 2) * y 3 + (x₁ 3 + x₂ 3) * y 2 = _
              dsimp only [Ω]; ring
            rw [h, map_add]
          map_smul' := fun c x => LinearMap.ext fun y => by
            change b.coord i (Ω (c • x) y) = c • b.coord i (Ω x y)
            have h : Ω (c • x) y = c • Ω x y := by
              change (c • x 0) * y 1 + (c • x 1) * y 0 +
                (c • x 2) * y 3 + (c • x 3) * y 2 = c • Ω x y
              dsimp only [Ω]; simp only [Algebra.smul_def]; ring
            rw [h, map_smul] }
      alt := fun x => by change b.coord i (Ω x x) = 0; rw [hΩ_self x, map_zero] }
  let uV : Fin s → Alt2FormOn V := fun i =>
    { bilin :=
        { toFun := fun x =>
            { toFun := fun y => τ (b i * Ω' x y)
              map_add' := fun y₁ y₂ => by
                have h : b i * Ω' x (y₁ + y₂) = b i * Ω' x y₁ + b i * Ω' x y₂ := by
                  change b i * (x 0 * (y₁ 2 + y₂ 2) + x 2 * (y₁ 0 + y₂ 0)) = _
                  dsimp only [Ω']; ring
                rw [h, map_add]
              map_smul' := fun c y => by
                have h : b i * Ω' x (c • y) = c • (b i * Ω' x y) := by
                  change b i * (x 0 * (c • y 2) + x 2 * (c • y 0)) = c • (b i * Ω' x y)
                  dsimp only [Ω']; simp only [Algebra.smul_def]; ring
                rw [h, map_smul]; rfl }
          map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
            change τ (b i * Ω' (x₁ + x₂) y) = τ (b i * Ω' x₁ y) + τ (b i * Ω' x₂ y)
            have h : b i * Ω' (x₁ + x₂) y = b i * Ω' x₁ y + b i * Ω' x₂ y := by
              change b i * ((x₁ 0 + x₂ 0) * y 2 + (x₁ 2 + x₂ 2) * y 0) = _
              dsimp only [Ω']; ring
            rw [h, map_add]
          map_smul' := fun c x => LinearMap.ext fun y => by
            change τ (b i * Ω' (c • x) y) = c • τ (b i * Ω' x y)
            have h : b i * Ω' (c • x) y = c • (b i * Ω' x y) := by
              change b i * ((c • x 0) * y 2 + (c • x 2) * y 0) = c • (b i * Ω' x y)
              dsimp only [Ω']; simp only [Algebra.smul_def]; ring
            rw [h, map_smul] }
      alt := fun x => by change τ (b i * Ω' x x) = 0; rw [hΩ'_self x, mul_zero, map_zero] }
  have hrkV : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)) = 4 * s := by
    intro c hc
    let φ : K →ₗ[ZMod 2] ZMod 2 := ∑ i : Fin s, c i • b.coord i
    have hφ_ne : φ ≠ 0 := by
      intro h0
      apply hc; funext i
      have hi := LinearMap.congr_fun h0 (b i)
      simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa [b.coord_apply] using hi
      · intro j _ hji
        rw [b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hji, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hex_z : ∃ z : K, φ z = 1 := by
      by_contra hall; push Not at hall
      apply hφ_ne; refine LinearMap.ext fun z => ?_
      rcases zmod2_eq_zero_or_one (φ z) with h0 | h1
      · exact h0
      · exact absurd h1 (hall z)
    obtain ⟨z, hz⟩ := hex_z
    have hker_bot : LinearMap.ker (∑ i : Fin s, c i • (ωV i).bilin) = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      rw [Submodule.mem_bot]
      have hx0 : ∀ y : V, φ (Ω x y) = 0 := fun y => by
        have h := LinearMap.congr_fun hx y
        simpa [φ, ωV, LinearMap.sum_apply, LinearMap.smul_apply] using h
      funext idx; fin_cases idx
      · by_contra hne
        have hne' : x 0 ≠ 0 := hne
        have h := hx0 ![0, (x 0)⁻¹ * z, 0, 0]
        have hΩv : Ω x ![0, (x 0)⁻¹ * z, 0, 0] = z := by
          dsimp only [Ω]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          calc x 0 * ((x 0)⁻¹ * z) + x 1 * 0 + x 2 * 0 + x 3 * 0
              = (x 0 * (x 0)⁻¹) * z := by ring
            _ = z := by rw [mul_inv_cancel₀ hne', one_mul]
        rw [hΩv, hz] at h; exact one_ne_zero h
      · by_contra hne
        have hne' : x 1 ≠ 0 := hne
        have h := hx0 ![(x 1)⁻¹ * z, 0, 0, 0]
        have hΩv : Ω x ![(x 1)⁻¹ * z, 0, 0, 0] = z := by
          dsimp only [Ω]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          calc x 0 * 0 + x 1 * ((x 1)⁻¹ * z) + x 2 * 0 + x 3 * 0
              = (x 1 * (x 1)⁻¹) * z := by ring
            _ = z := by rw [mul_inv_cancel₀ hne', one_mul]
        rw [hΩv, hz] at h; exact one_ne_zero h
      · by_contra hne
        have hne' : x 2 ≠ 0 := hne
        have h := hx0 ![0, 0, 0, (x 2)⁻¹ * z]
        have hΩv : Ω x ![0, 0, 0, (x 2)⁻¹ * z] = z := by
          dsimp only [Ω]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          calc x 0 * 0 + x 1 * 0 + x 2 * ((x 2)⁻¹ * z) + x 3 * 0
              = (x 2 * (x 2)⁻¹) * z := by ring
            _ = z := by rw [mul_inv_cancel₀ hne', one_mul]
        rw [hΩv, hz] at h; exact one_ne_zero h
      · by_contra hne
        have hne' : x 3 ≠ 0 := hne
        have h := hx0 ![0, 0, (x 3)⁻¹ * z, 0]
        have hΩv : Ω x ![0, 0, (x 3)⁻¹ * z, 0] = z := by
          dsimp only [Ω]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          calc x 0 * 0 + x 1 * 0 + x 2 * 0 + x 3 * ((x 3)⁻¹ * z)
              = (x 3 * (x 3)⁻¹) * z := by ring
            _ = z := by rw [mul_inv_cancel₀ hne', one_mul]
        rw [hΩv, hz] at h; exact one_ne_zero h
    have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c i • (ωV i).bilin)
    rw [hker_bot, finrank_bot, add_zero, hV_dim] at hrn
    exact hrn
  have hprod_id : ∀ a d : K, ∑ i : Fin s, b.coord i a * τ (b i * d) = τ (a * d) := fun a d => by
    have ha : a = ∑ i : Fin s, b.coord i a • b i := (b.sum_repr a).symm
    conv_rhs => rw [ha, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
  have hsyzV : IsFourFormSyzygyOn ωV uV := by
    intro v₁ v₂ v₃ v₄
    unfold wedge22EvalBilin
    simp only [Finset.sum_add_distrib]
    change (∑ i : Fin s, b.coord i (Ω v₁ v₂) * τ (b i * Ω' v₃ v₄)) +
      (∑ i : Fin s, b.coord i (Ω v₁ v₃) * τ (b i * Ω' v₂ v₄)) +
      (∑ i : Fin s, b.coord i (Ω v₁ v₄) * τ (b i * Ω' v₂ v₃)) +
      (∑ i : Fin s, b.coord i (Ω v₃ v₄) * τ (b i * Ω' v₁ v₂)) +
      (∑ i : Fin s, b.coord i (Ω v₂ v₄) * τ (b i * Ω' v₁ v₃)) +
      (∑ i : Fin s, b.coord i (Ω v₂ v₃) * τ (b i * Ω' v₁ v₄)) = 0
    simp_rw [hprod_id, ← map_add]
    rw [galois_omega_wedge_zero v₁ v₂ v₃ v₄, map_zero]
  have hnotKoszulV : ¬ IsKoszulSyzygyOn ωV uV := by
    rintro ⟨α, _, hα⟩
    have hu0_ne : (uV k₀).bilin ≠ 0 := by
      intro h0
      have h := LinearMap.congr_fun (LinearMap.congr_fun h0 ![1, 0, 0, 0]) ![0, 0, 1, 0]
      change τ (b k₀ * Ω' ![1, 0, 0, 0] ![0, 0, 1, 0]) = 0 at h
      have h1 : Ω' ![1, 0, 0, 0] ![0, 0, 1, 0] = 1 := by dsimp only [Ω']; simp
      rw [h1, mul_one] at h
      have h2 : τ (b k₀) = 1 := by simp [τ, b.coord_apply]
      rw [h2] at h
      exact one_ne_zero h
    have hα_ne : (fun j => α k₀ j) ≠ 0 := by
      intro h0
      apply hu0_ne
      rw [hα k₀]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : α k₀ j = 0 := congrFun h0 j
      rw [hj, zero_smul]
    have hker_mem : (![0, 1, 0, 0] : V) ∈ LinearMap.ker (uV k₀).bilin := by
      refine LinearMap.ext fun y => ?_
      change τ (b k₀ * Ω' ![0, 1, 0, 0] y) = 0
      have h0 : Ω' ![0, 1, 0, 0] y = 0 := by dsimp only [Ω']; simp
      rw [h0, mul_zero, map_zero]
    have hx_ne : (![0, 1, 0, 0] : V) ≠ 0 := fun h0 => by
      have h := congrFun h0 1; simp at h
    have hker_pos : 1 ≤ finrank (ZMod 2) (LinearMap.ker (uV k₀).bilin) := by
      have hne_bot : LinearMap.ker (uV k₀).bilin ≠ ⊥ := fun hbot => by
        rw [hbot, Submodule.mem_bot] at hker_mem; exact hx_ne hker_mem
      have h0 : finrank (ZMod 2) (LinearMap.ker (uV k₀).bilin) ≠ 0 := fun hz =>
        hne_bot (Submodule.finrank_eq_zero.mp hz)
      omega
    have hrn := LinearMap.finrank_range_add_finrank_ker (uV k₀).bilin
    have hrg_eq : finrank (ZMod 2) (LinearMap.range (uV k₀).bilin) = 4 * s := by
      rw [hα k₀]; exact hrkV (fun j => α k₀ j) hα_ne
    rw [hrg_eq, hV_dim] at hrn
    omega
  exact ⟨ωV, uV, hrkV, hsyzV, hnotKoszulV⟩

/-- Transport a coordinate-free full-rank non-Koszul obstruction along a linear equivalence
`eV : V ≃ₗ[ZMod 2] (Fin N → ZMod 2)` into matrix coordinates `Alt2Form N`. -/
private lemma transport_alt2Form_obstruction
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {N s : ℕ} (eV : V ≃ₗ[ZMod 2] (Fin N → ZMod 2))
    (ωV uV : Fin s → Alt2FormOn V)
    (hrkV : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)) = N)
    (hsyzV : IsFourFormSyzygyOn ωV uV)
    (hnotKoszulV : ¬ IsKoszulSyzygyOn ωV uV) :
    ∃ (ω u : Fin s → Alt2Form N),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat))) = N) ∧
      IsFourFormSyzygy ω u ∧
      ¬ IsKoszulSyzygy ω u := by
  have hV_dim : finrank (ZMod 2) V = N := by
    rw [eV.finrank_eq, Module.finrank_fin_fun]
  let transport : Alt2FormOn V → Alt2FormOn (Fin N → ZMod 2) := fun F =>
    { bilin :=
        { toFun := fun x => (F.bilin (eV.symm x)).comp eV.symm.toLinearMap
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [map_add]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [map_smul] }
      alt := fun x => F.alt (eV.symm x) }
  let ωOn : Fin s → Alt2FormOn (Fin N → ZMod 2) := fun i => transport (ωV i)
  let uOn : Fin s → Alt2FormOn (Fin N → ZMod 2) := fun i => transport (uV i)
  let ω : Fin s → Alt2Form N := fun i => Alt2Form.ofAlt2FormOn (ωOn i)
  let u : Fin s → Alt2Form N := fun i => Alt2Form.ofAlt2FormOn (uOn i)
  have hω_bilin : ∀ i, (ω i).toBilin = (ωOn i).bilin := fun i => Alt2Form.ofAlt2FormOn_toBilin (ωOn i)
  have hu_bilin : ∀ i, (u i).toBilin = (uOn i).bilin := fun i => Alt2Form.ofAlt2FormOn_toBilin (uOn i)
  refine ⟨ω, u, ?_, ?_, ?_⟩
  · intro c hc
    rw [← finrank_range_sum_toBilin ω c]
    have hsum_eq : (∑ i : Fin s, c i • (ω i).toBilin) = ∑ i : Fin s, c i • (ωOn i).bilin :=
      Finset.sum_congr rfl fun i _ => by rw [hω_bilin i]
    rw [hsum_eq]
    let B_V : V →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) := ∑ i : Fin s, c i • (ωV i).bilin
    let B_F : (Fin N → ZMod 2) →ₗ[ZMod 2] ((Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
      ∑ i : Fin s, c i • (ωOn i).bilin
    have hB_eq : ∀ x y, B_F x y = B_V (eV.symm x) (eV.symm y) := fun x y => by
      change ((∑ i : Fin s, c i • (ωOn i).bilin) x) y =
        ((∑ i : Fin s, c i • (ωV i).bilin) (eV.symm x)) (eV.symm y)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rfl
    have hkerV : LinearMap.ker B_V = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker B_V
      have hrg : finrank (ZMod 2) (LinearMap.range B_V) = N := hrkV c hc
      rw [hrg, hV_dim] at hrn
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hkerF : LinearMap.ker B_F = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      rw [Submodule.mem_bot]
      have hBV0 : B_V (eV.symm x) = 0 := LinearMap.ext fun y => by
        have h := LinearMap.congr_fun hx (eV y)
        rw [hB_eq, eV.symm_apply_apply] at h; exact h
      have hmem : eV.symm x ∈ LinearMap.ker B_V := hBV0
      rw [hkerV, Submodule.mem_bot] at hmem
      have h2 := congrArg eV hmem
      rw [eV.apply_symm_apply, map_zero] at h2
      exact h2
    have hrnF := LinearMap.finrank_range_add_finrank_ker B_F
    rw [hkerF, finrank_bot, add_zero, Module.finrank_fin_fun] at hrnF
    exact hrnF
  · rw [isFourFormSyzygy_iff_on]
    intro v₁ v₂ v₃ v₄
    change ∑ i : Fin s, wedge22EvalBilin (ω i).toBilin (u i).toBilin v₁ v₂ v₃ v₄ = 0
    simp_rw [hω_bilin, hu_bilin]
    exact hsyzV (eV.symm v₁) (eV.symm v₂) (eV.symm v₃) (eV.symm v₄)
  · rw [isKoszulSyzygy_iff_on]
    rintro ⟨α, hsymm, hα⟩
    apply hnotKoszulV
    refine ⟨α, hsymm, fun i => LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
    have h := LinearMap.congr_fun (LinearMap.congr_fun (hα i) (eV x)) (eV y)
    change (u i).toBilin (eV x) (eV y) = (∑ j : Fin s, α i j • (ω j).toBilin) (eV x) (eV y) at h
    rw [hu_bilin] at h
    have hL : (uOn i).bilin (eV x) (eV y) = (uV i).bilin x y := by
      change (uV i).bilin (eV.symm (eV x)) (eV.symm (eV y)) = (uV i).bilin x y
      rw [eV.symm_apply_apply, eV.symm_apply_apply]
    have hR : (∑ j : Fin s, α i j • (ω j).toBilin) (eV x) (eV y) =
        (∑ j : Fin s, α i j • (ωV j).bilin) x y := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hω_bilin j]
      change α i j * (ωV j).bilin (eV.symm (eV x)) (eV.symm (eV y)) = α i j * (ωV j).bilin x y
      rw [eV.symm_apply_apply, eV.symm_apply_apply]
    rw [← hL, ← hR]; exact h

/-- **`[FLAGSHIP SHARPNESS — UNIVERSAL GALOIS OBSTRUCTION FAMILY 𝔽_{2^s}^4]`:**
For **EVERY** `s ≥ 1`, over `GaloisField 2 s`, there exist `ω, u : Fin s → Alt2Form (4 * s)` such that:
1. EVERY nonzero `𝔽₂`-linear combination `∑ i, c i • ω i` has full symplectic rank **`4 * s`**,
2. `IsFourFormSyzygy ω u` holds,
3. `¬ IsKoszulSyzygy ω u` holds!

Combined with `exterior_4form_koszul_rigidity_general_s`, this proves that **`4s + 2` is the
exact pointwise-sharp threshold for EVERY `s ≥ 1`**! -/
theorem galois_obstruction_family_general_s (s : ℕ) (hs : 1 ≤ s) :
    ∃ (ω u : Fin s → Alt2Form (4 * s)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat))) = 4 * s) ∧
      IsFourFormSyzygy ω u ∧
      ¬ IsKoszulSyzygy ω u := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK_dim : finrank (ZMod 2) (GaloisField 2 s) = s := GaloisField.finrank 2 (by omega)
  have hV_dim : finrank (ZMod 2) (Fin 4 → GaloisField 2 s) = 4 * s := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hK_dim]
  obtain ⟨ωV, uV, hrkV, hsyzV, hnkV⟩ :=
    galois_obstruction_on_field_space (GaloisField 2 s) s hs hK_dim
  exact transport_alt2Form_obstruction (finEquivOfFinrankEq hV_dim) ωV uV hrkV hsyzV hnkV

/-- **`[SHARP s = 1 COUNTEREXAMPLE AT RANK 4 (𝔽₂^4)]`:** -/
theorem s1_f2_4_counterexample_rank4 :
    ∃ (ω u : Alt2Form 4),
      ω.sympRank = 4 ∧
      IsFourFormSyzygy ![ω] ![u] ∧
      ¬ IsKoszulSyzygy ![ω] ![u] := by
  obtain ⟨ωf, uf, hrk, hsyz, hnk⟩ := galois_obstruction_family_general_s 1 (le_refl 1)
  have hω : ωf = ![ωf 0] := funext fun i => by fin_cases i; rfl
  have hu : uf = ![uf 0] := funext fun i => by fin_cases i; rfl
  refine ⟨ωf 0, uf 0, ?_, ?_, ?_⟩
  · have h := hrk (fun _ => 1) (fun h0 => by have := congrFun h0 0; simp at this)
    have hmat : (∑ i : Fin 1, (1 : ZMod 2) • (ωf i).mat) = (ωf 0).mat := by
      rw [Fin.sum_univ_one]; simp
    rw [hmat] at h; exact h
  · rwa [← hω, ← hu]
  · rwa [← hω, ← hu]

/-- **`[SHARP s = 2 COUNTEREXAMPLE AT RANK 8 (𝔽₄^4, B2.2a)]`:**
Exact sharpness witness for `s = 2` Exterior 4-Form Koszul Rigidity at `min_rank = 8`. -/
theorem s2_f4_4_counterexample_rank8 :
    ∃ (ω₁ ω₂ u v : Alt2Form 8),
      ω₁.sympRank = 8 ∧ ω₂.sympRank = 8 ∧
      (Alt2Form.add ω₁ ω₂).sympRank = 8 ∧
      IsFourFormSyzygy ![ω₁, ω₂] ![u, v] ∧
      ¬ IsKoszulSyzygy ![ω₁, ω₂] ![u, v] := by
  obtain ⟨ωf, uf, hrk, hsyz, hnk⟩ := galois_obstruction_family_general_s 2 (by omega)
  have hω : ωf = ![ωf 0, ωf 1] := funext fun i => by fin_cases i <;> rfl
  have hu : uf = ![uf 0, uf 1] := funext fun i => by fin_cases i <;> rfl
  refine ⟨ωf 0, ωf 1, uf 0, uf 1, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hrk (![1, 0] : Fin 2 → ZMod 2) (fun h0 => by have := congrFun h0 0; simp at this)
    have hmat : (∑ i : Fin 2, (![1, 0] : Fin 2 → ZMod 2) i • (ωf i).mat) = (ωf 0).mat := by
      rw [Fin.sum_univ_two]; simp
    rw [hmat] at h; exact h
  · have h := hrk (![0, 1] : Fin 2 → ZMod 2) (fun h0 => by have := congrFun h0 1; simp at this)
    have hmat : (∑ i : Fin 2, (![0, 1] : Fin 2 → ZMod 2) i • (ωf i).mat) = (ωf 1).mat := by
      rw [Fin.sum_univ_two]; simp
    rw [hmat] at h; exact h
  · have h := hrk (![1, 1] : Fin 2 → ZMod 2) (fun h0 => by have := congrFun h0 0; simp at this)
    have hmat : (∑ i : Fin 2, (![1, 1] : Fin 2 → ZMod 2) i • (ωf i).mat) = (Alt2Form.add (ωf 0) (ωf 1)).mat := by
      rw [Fin.sum_univ_two]; simp [Alt2Form.add]
    rw [hmat] at h; exact h
  · rwa [← hω, ← hu]
  · rwa [← hω, ← hu]

/-- **`[SHARP s = 3 COUNTEREXAMPLE AT RANK 12 (𝔽₈^4)]`:** -/
theorem s3_f8_4_counterexample_rank12 :
    ∃ (ω u : Fin 3 → Alt2Form 12),
      (∀ c : Fin 3 → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (∑ i : Fin 3, c i • (ω i).mat))) = 12) ∧
      IsFourFormSyzygy ω u ∧
      ¬ IsKoszulSyzygy ω u :=
  galois_obstruction_family_general_s 3 (by omega)

/-- **`[EXACT POINTWISE-SHARP DICHOTOMY FOR EVERY s ≥ 1]`:**
1. Above threshold (`min_rank ≥ 4s + 2`): EVERY 4-form syzygy is Koszul-trivial!
2. At threshold (`min_rank = 4s`): `𝔽_{2^s}^4 ≅ 𝔽₂^{4s}` exhibits a non-Koszul 4-form syzygy! -/
theorem exterior_4form_koszul_threshold_exact_dichotomy (s : ℕ) (hs : 1 ≤ s) :
    (∀ {N : ℕ} (ω u : Fin s → Alt2Form N),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        4 * s + 2 ≤ finrank (ZMod 2)
          (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat)))) →
      IsFourFormSyzygy ω u → IsKoszulSyzygy ω u) ∧
    (∃ (ω u : Fin s → Alt2Form (4 * s)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat))) = 4 * s) ∧
      IsFourFormSyzygy ω u ∧ ¬ IsKoszulSyzygy ω u) :=
  ⟨fun ω u hrk hsyz => exterior_4form_koszul_rigidity_general_s ω u hrk hsyz,
   galois_obstruction_family_general_s s hs⟩

end KoszulRigidityAndGalois

/-! ## Section 3: Unstructured Arbitrary-Rank `(2, 2)` Degree-4 Gates in `MM_n` Circuits (`B2.4`, `t₄ = o(n)`) -/

section UnstructuredDeg4MM

/-! ### 3.1 Generic Submodule Strict-Drop, Iterative Low-Rank Alternating Peeling, & Chronological Basis -/

/-- Generic strict rank drop over any field `K` on two finite families `v : Fin L → M`,
`w : Fin L → N`: if every linear relation among `v` holds for `w`, and some combination is
nonzero for `v` yet zero for `w`, then `dim(span w) + 1 ≤ dim(span v)`.
Avoids constructing any higher-order `LinearMap M N`! -/
lemma finrank_span_strict_lt_of_ker_rel {K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N]
    {L : ℕ} (v : Fin L → M) (w : Fin L → N)
    (hrel : ∀ c : Fin L → K, (∑ i : Fin L, c i • v i) = 0 → (∑ i : Fin L, c i • w i) = 0)
    (hstrict : ∃ c : Fin L → K, (∑ i : Fin L, c i • v i) ≠ 0 ∧ (∑ i : Fin L, c i • w i) = 0) :
    finrank K (Submodule.span K (Set.range w)) + 1 ≤
      finrank K (Submodule.span K (Set.range v)) := by
  let ψv : (Fin L → K) →ₗ[K] M :=
    { toFun := fun c => ∑ i : Fin L, c i • v i
      map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun k _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let ψw : (Fin L → K) →ₗ[K] N :=
    { toFun := fun c => ∑ i : Fin L, c i • w i
      map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun k _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hrgv : LinearMap.range ψv = Submodule.span K (Set.range v) := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]; rfl
  have hrgw : LinearMap.range ψw = Submodule.span K (Set.range w) := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]; rfl
  have hker_le : LinearMap.ker ψv ≤ LinearMap.ker ψw := fun c hc => hrel c hc
  obtain ⟨c, hc_ne, hc_zero⟩ := hstrict
  have hker_lt : LinearMap.ker ψv < LinearMap.ker ψw :=
    lt_of_le_of_ne hker_le fun heq => hc_ne (show c ∈ LinearMap.ker ψv from heq ▸ hc_zero)
  have hker_dim : finrank K (LinearMap.ker ψv) < finrank K (LinearMap.ker ψw) :=
    Submodule.finrank_lt_finrank_of_lt hker_lt
  have hrnv := LinearMap.finrank_range_add_finrank_ker ψv
  have hrnw := LinearMap.finrank_range_add_finrank_ker ψw
  rw [hrgv] at hrnv
  rw [hrgw] at hrnw
  omega

/-- Generic dimension bound for the span of `L` vectors over ANY field `K`: `dim(span (range v)) ≤ L`. -/
lemma finrank_span_range_le_card {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] {L : ℕ} (v : Fin L → M) :
    finrank K (Submodule.span K (Set.range v)) ≤ L := by
  let ψ : (Fin L → K) →ₗ[K] M :=
    { toFun := fun c => ∑ i : Fin L, c i • v i
      map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun k _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hrg : LinearMap.range ψ = Submodule.span K (Set.range v) := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]; rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrg, Module.finrank_fin_fun] at hrn
  omega

/-- Generic `ℕ` triangular step identity: if `s₁ + 1 ≤ s`, then `s₁ * (s₁ + 1) / 2 + s ≤ s * (s + 1) / 2`. -/
lemma tri_step_le {s₁ s : ℕ} (h : s₁ + 1 ≤ s) :
    s₁ * (s₁ + 1) / 2 + s ≤ s * (s + 1) / 2 := by
  have heven : ∀ k : ℕ, 2 ∣ k * (k + 1) := fun k => by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  have h1 : 2 * (s₁ * (s₁ + 1) / 2) = s₁ * (s₁ + 1) := Nat.mul_div_cancel' (heven s₁)
  have h2 : 2 * (s * (s + 1) / 2) = s * (s + 1) := Nat.mul_div_cancel' (heven s)
  have h3 : s₁ * (s₁ + 1) + 2 * s ≤ s * (s + 1) := by nlinarith
  omega

/-- **`[ITERATIVE LOW-RANK ALTERNATING-SPAN PEELING]`:**
Given ANY finite family `B : Fin L → Alt2FormOn E` on a subspace `V ≤ E` with span dimension `s`,
and any target rank multiplier `mult : ℕ` (`mult = 1` for `2 s* + 2`, `mult = 2` for `4 s* + 2`),
there exists a subspace `V* ≤ V` of codimension `≤ mult * (s * (s + 1) / 2)` on which EVERY
nonzero alternating 2-form in the restricted span has symplectic rank `≥ 2 * mult * s* + 2`! -/
theorem peel_alt2_span_to_min_rank
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {L : ℕ} (B : Fin L → Alt2FormOn E) (mult : ℕ) :
    ∀ (s : ℕ) (V : Submodule (ZMod 2) E),
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin)) = s →
      ∃ V' : Submodule (ZMod 2) E, V' ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) V' ≤ mult * (s * (s + 1) / 2) ∧
        ∀ Ω ∈ Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V').bilin),
          Ω ≠ 0 →
          2 * mult * finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V').bilin)) + 2 ≤
            finrank (ZMod 2) (LinearMap.range Ω) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      intro V hs
      let SV : Submodule (ZMod 2) (V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) :=
        Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin)
      by_cases hall : ∀ Ω ∈ SV, Ω ≠ 0 → 2 * mult * s + 2 ≤ finrank (ZMod 2) (LinearMap.range Ω)
      · refine ⟨V, le_refl V, by omega, ?_⟩
        intro Ω hΩ hne
        change 2 * mult * finrank (ZMod 2) SV + 2 ≤ finrank (ZMod 2) (LinearMap.range Ω)
        rw [hs]
        exact hall Ω hΩ hne
      · push Not at hall
        obtain ⟨Ω, hΩ_mem, hΩ_ne, hΩ_lt⟩ := hall
        -- Every element of `SV` is alternating (`Ω x x = 0`).
        have hΩ_alt : ∀ x : V, Ω x x = 0 := by
          have hmem' : Ω ∈ Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin) := hΩ_mem
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem'
          obtain ⟨c, rfl⟩ := hmem'
          intro x
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun p _ => by rw [((B p).restrict V).alt x, mul_zero]
        -- Since alternating rank is even, `rank(Ω) < 2 * mult * s + 2 ⇒ rank(Ω) ≤ 2 * (mult * s)`.
        have hΩ_even : Even (finrank (ZMod 2) (LinearMap.range Ω)) :=
          even_finrank_range_alternating (finrank (ZMod 2) V) rfl Ω hΩ_alt
        have hΩ_le : finrank (ZMod 2) (LinearMap.range Ω) ≤ 2 * (mult * s) := by
          have hmul : 2 * (mult * s) = 2 * mult * s := by ring
          rcases hΩ_even with ⟨k, hk⟩
          omega
        -- Kill `Ω` on an isotropic subspace `I_V ≤ V` of codimension `≤ mult * s`.
        obtain ⟨I_V, hIV_codim, hIV_iso⟩ := alternating_exists_isotropic_codim_le (mult * s) Ω hΩ_alt hΩ_le
        let V₁ : Submodule (ZMod 2) E := I_V.map V.subtype
        have hV₁_le : V₁ ≤ V := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hV₁_dim : finrank (ZMod 2) V₁ = finrank (ZMod 2) I_V :=
          Submodule.finrank_map_subtype_eq V I_V
        -- Every relation among `{B p|_V}` restricts to `{B p|_{V₁}}`, and `Ω ≠ 0` restricts to `0`!
        let SV₁ : Submodule (ZMod 2) (V₁ →ₗ[ZMod 2] V₁ →ₗ[ZMod 2] ZMod 2) :=
          Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V₁).bilin)
        have hdrop : finrank (ZMod 2) SV₁ + 1 ≤ s := by
          rw [← hs]
          refine finrank_span_strict_lt_of_ker_rel
            (fun p : Fin L => ((B p).restrict V).bilin)
            (fun p : Fin L => ((B p).restrict V₁).bilin) ?_ ?_
          · intro c hc
            refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
            have hxy := LinearMap.congr_fun (LinearMap.congr_fun hc ⟨x.1, hV₁_le x.2⟩) ⟨y.1, hV₁_le y.2⟩
            simpa [LinearMap.sum_apply, LinearMap.smul_apply, Alt2FormOn.restrict, restrictBilin] using hxy
          · have hmem' : Ω ∈ Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin) := hΩ_mem
            rw [Submodule.mem_span_range_iff_exists_fun] at hmem'
            obtain ⟨c, hc⟩ := hmem'
            refine ⟨c, by rwa [hc], LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
            rcases x.2 with ⟨xv, hxv, hxeq⟩
            rcases y.2 with ⟨yv, hyv, hyeq⟩
            have hxy := LinearMap.congr_fun (LinearMap.congr_fun hc xv) yv
            have h0 : Ω xv yv = 0 := hIV_iso xv hxv yv hyv
            rw [h0] at hxy
            simpa [LinearMap.sum_apply, LinearMap.smul_apply, Alt2FormOn.restrict, restrictBilin,
              ← hxeq, ← hyeq] using hxy
        set s₁ : ℕ := finrank (ZMod 2) SV₁
        obtain ⟨V', hle', hcodim', hmin'⟩ := ih s₁ (by omega) V₁ rfl
        have hV₁_le_dim : finrank (ZMod 2) V₁ ≤ finrank (ZMod 2) V := Submodule.finrank_mono hV₁_le
        have hV'_le_dim : finrank (ZMod 2) V' ≤ finrank (ZMod 2) V₁ := Submodule.finrank_mono hle'
        have htri : mult * (s₁ * (s₁ + 1) / 2) + mult * s ≤ mult * (s * (s + 1) / 2) := by
          rw [← mul_add]
          exact Nat.mul_le_mul_left mult (tri_step_le hdrop)
        refine ⟨V', le_trans hle' hV₁_le, ?_, hmin'⟩
        omega

/-- **`[CHRONOLOGICAL BASIS SELECTION]`:**
For ANY finite list of vectors `v : Fin L → M` over ANY field `K`, the explicit greedy subset
`J := {k : Fin L | v k ∉ span {v j | j < k}}` is linearly independent, spans `v k` using ONLY
indices `{a ∈ J | a ≤ k}` for every `k : Fin L`, and has cardinality `finrank K (span (range v))`! -/
theorem chronological_basis_subset {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {L : ℕ} (v : Fin L → M) :
    ∃ J : Finset (Fin L),
      LinearIndependent K (fun a : J => v a.1) ∧
      (∀ k : Fin L, ∃ c : Fin L → K,
        (∀ a : Fin L, c a ≠ 0 → a ∈ J ∧ a ≤ k) ∧
        v k = ∑ a ∈ J, c a • v a) ∧
      J.card = finrank K (Submodule.span K (Set.range v)) := by
  classical
  let J : Finset (Fin L) := Finset.univ.filter fun k : Fin L =>
    v k ∉ Submodule.span K (Set.range fun j : {j : Fin L // j < k} => v j.1)
  -- 1. Linear independence: if a nontrivial relation existed, its largest index would lie in the earlier span!
  have hli : LinearIndependent K (fun a : J => v a.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    let supp : Finset (Fin L) := J.filter fun a => ∃ ha : a ∈ J, c ⟨a, ha⟩ ≠ 0
    have hsupp_ne : supp.Nonempty := by
      obtain ⟨a, ha⟩ := hnot
      exact ⟨a.1, Finset.mem_filter.mpr ⟨a.2, a.2, ha⟩⟩
    let amax : Fin L := supp.max' hsupp_ne
    have hamax_mem : amax ∈ supp := Finset.max'_mem supp hsupp_ne
    have hamax_J : amax ∈ J := (Finset.mem_filter.mp hamax_mem).1
    obtain ⟨_, hca_ne⟩ := (Finset.mem_filter.mp hamax_mem).2
    have hle_max : ∀ a : J, c a ≠ 0 → a.1 ≤ amax := fun a hca =>
      Finset.le_max' supp a.1 (Finset.mem_filter.mpr ⟨a.2, a.2, hca⟩)
    -- Rewrite `∑ a : J, c a • v a.1 = 0` to express `v amax` in terms of `{j < amax}`.
    have hsum_J : ∑ a ∈ J.attach, c a • v a.1 = 0 := hc
    have hmem_att : (⟨amax, hamax_J⟩ : J) ∈ J.attach := Finset.mem_attach J ⟨amax, hamax_J⟩
    rw [← Finset.add_sum_erase _ _ hmem_att] at hsum_J
    have hv_eq : v amax = ∑ a ∈ J.attach.erase ⟨amax, hamax_J⟩, (-(c ⟨amax, hamax_J⟩)⁻¹ * c a) • v a.1 := by
      have h1 : c ⟨amax, hamax_J⟩ • v amax = - ∑ a ∈ J.attach.erase ⟨amax, hamax_J⟩, c a • v a.1 :=
        eq_neg_of_add_eq_zero_left hsum_J
      calc v amax = (c ⟨amax, hamax_J⟩)⁻¹ • (c ⟨amax, hamax_J⟩ • v amax) := by
            rw [smul_smul, inv_mul_cancel₀ hca_ne, one_smul]
        _ = (c ⟨amax, hamax_J⟩)⁻¹ • (- ∑ a ∈ J.attach.erase ⟨amax, hamax_J⟩, c a • v a.1) := by rw [h1]
        _ = ∑ a ∈ J.attach.erase ⟨amax, hamax_J⟩, (-(c ⟨amax, hamax_J⟩)⁻¹ * c a) • v a.1 := by
            rw [← Finset.sum_neg_distrib, Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
    have hmem_span : v amax ∈ Submodule.span K (Set.range fun j : {j : Fin L // j < amax} => v j.1) := by
      rw [hv_eq]
      refine Submodule.sum_mem _ fun a ha => ?_
      by_cases hca : c a = 0
      · rw [hca, mul_zero, zero_smul]; exact Submodule.zero_mem _
      · have hne : a.1 ≠ amax := fun heq => (Finset.mem_erase.mp ha).1 (Subtype.ext heq)
        have hlt : a.1 < amax := lt_of_le_of_ne (hle_max a hca) hne
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a.1, hlt⟩, rfl⟩)
    exact (Finset.mem_filter.mp hamax_J).2 hmem_span
  -- 2. Chronological spanning: strong induction on `k.1`.
  have hspan : ∀ m : ℕ, ∀ (hm : m < L), ∃ c : Fin L → K,
      (∀ a : Fin L, c a ≠ 0 → a ∈ J ∧ a ≤ ⟨m, hm⟩) ∧
      v ⟨m, hm⟩ = ∑ a ∈ J, c a • v a := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro hm
        let k : Fin L := ⟨m, hm⟩
        by_cases hkJ : k ∈ J
        · refine ⟨fun a => if a = k then 1 else 0, fun a ha => ?_, ?_⟩
          · dsimp only at ha
            split_ifs at ha with h
            · subst h; exact ⟨hkJ, le_refl _⟩
            · exact absurd rfl ha
          · rw [Finset.sum_eq_single k]
            · simp [k]
            · intro a _ hak; simp [hak]
            · intro h; exact absurd hkJ h
        · have hmem : v k ∈ Submodule.span K (Set.range fun j : {j : Fin L // j < k} => v j.1) := by
            by_contra hnot
            exact hkJ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnot⟩)
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem
          obtain ⟨d, hd⟩ := hmem
          have hprev : ∀ j : {j : Fin L // j < k}, ∃ c : Fin L → K,
              (∀ a : Fin L, c a ≠ 0 → a ∈ J ∧ a ≤ j.1) ∧ v j.1 = ∑ a ∈ J, c a • v a :=
            fun j => ih j.1.1 j.2 j.1.isLt
          choose cj hcj_supp hcj_eq using hprev
          refine ⟨fun a => ∑ j : {j : Fin L // j < k}, d j * cj j a, fun a ha => ?_, ?_⟩
          · have hex : ∃ j : {j : Fin L // j < k}, d j * cj j a ≠ 0 := by
              by_contra hall; push Not at hall
              exact ha (Finset.sum_eq_zero fun j _ => hall j)
            obtain ⟨j, hj⟩ := hex
            have hcj_ne : cj j a ≠ 0 := fun h0 => hj (by rw [h0, mul_zero])
            have ⟨haJ, hale⟩ := hcj_supp j a hcj_ne
            exact ⟨haJ, le_trans hale (le_of_lt j.2)⟩
          · rw [← hd]
            calc ∑ j : {j : Fin L // j < k}, d j • v j.1
                = ∑ j : {j : Fin L // j < k}, d j • ∑ a ∈ J, cj j a • v a :=
                  Finset.sum_congr rfl fun j _ => by rw [hcj_eq j]
              _ = ∑ j : {j : Fin L // j < k}, ∑ a ∈ J, (d j * cj j a) • v a := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun a _ => by rw [smul_smul]
              _ = ∑ a ∈ J, ∑ j : {j : Fin L // j < k}, (d j * cj j a) • v a := Finset.sum_comm
              _ = ∑ a ∈ J, (∑ j : {j : Fin L // j < k}, d j * cj j a) • v a :=
                  Finset.sum_congr rfl fun a _ => by rw [Finset.sum_smul]
  -- 3. Cardinality = `finrank K (span (range v))`.
  have hcard : J.card = finrank K (Submodule.span K (Set.range v)) := by
    have hsp_eq : Submodule.span K (Set.range fun a : J => v a.1) = Submodule.span K (Set.range v) := by
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_; rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨a.1, rfl⟩
      · refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩
        obtain ⟨c, _, hc⟩ := hspan k.1 k.isLt
        rw [hc]
        exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
    let ψ : (J → K) →ₗ[K] M :=
      { toFun := fun c => ∑ a : J, c a • v a.1
        map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun k _ => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hrg : LinearMap.range ψ = Submodule.span K (Set.range v) := by
      rw [← hsp_eq]; ext z; simp only [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]; rfl
    have hker : LinearMap.ker ψ = ⊥ := by
      rw [eq_bot_iff]; intro c hc; rw [Submodule.mem_bot]
      exact funext ((Fintype.linearIndependent_iff.mp hli) c hc)
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hrg, hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
    exact hrn.symm
  exact ⟨J, hli, fun k => hspan k.1 k.isLt, hcard⟩

/-- Symmetric quadratic form cancellation over `𝔽₂`: for ANY symmetric matrix `M` over `𝔽₂`,
`∑ a ∈ J, ∑ b ∈ J, M a b * (y a * y b) = ∑ a ∈ J, M a a * y a`. -/
lemma sum_symm_quad_zmod2 {ι : Type*} [LinearOrder ι] (J : Finset ι)
    (M : ι → ι → ZMod 2) (hsymm : ∀ a ∈ J, ∀ b ∈ J, M a b = M b a) (y : ι → ZMod 2) :
    ∑ a ∈ J, ∑ b ∈ J, M a b * (y a * y b) = ∑ a ∈ J, M a a * y a := by
  have hsplit : (∑ a ∈ J, ∑ b ∈ J, M a b * (y a * y b)) =
      (∑ a ∈ J, M a a * (y a * y a)) +
      ((∑ a ∈ J, ∑ b ∈ J.filter (fun b => a < b), M a b * (y a * y b)) +
       (∑ a ∈ J, ∑ b ∈ J.filter (fun b => b < a), M a b * (y a * y b))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hdecomp : J = insert a (J.filter (fun b => a < b) ∪ J.filter (fun b => b < a)) := by
      ext b; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hb
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨hb, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hb, hgt⟩)
      · rintro (rfl | ⟨hb, _⟩ | ⟨hb, _⟩)
        · exact ha
        · exact hb
        · exact hb
    have hnot : a ∉ J.filter (fun b => a < b) ∪ J.filter (fun b => b < a) := by simp
    have hdisj : Disjoint (J.filter (fun b => a < b)) (J.filter (fun b => b < a)) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_insert hnot, Finset.sum_union hdisj]
  rw [hsplit]
  have hswap : (∑ a ∈ J, ∑ b ∈ J.filter (fun b => b < a), M a b * (y a * y b)) =
      (∑ a ∈ J, ∑ b ∈ J.filter (fun b => a < b), M a b * (y a * y b)) := by
    have hL : (∑ a ∈ J, ∑ b ∈ J.filter (fun b => b < a), M a b * (y a * y b)) =
        ∑ p ∈ (J ×ˢ J).filter (fun p => p.2 < p.1), M p.1 p.2 * (y p.1 * y p.2) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
    have hR : (∑ a ∈ J, ∑ b ∈ J.filter (fun b => a < b), M a b * (y a * y b)) =
        ∑ p ∈ (J ×ˢ J).filter (fun p => p.1 < p.2), M p.1 p.2 * (y p.1 * y p.2) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      dsimp only
      rw [hsymm p.1 hp.1.1 p.2 hp.1.2]; ring
  rw [hswap, zmod2_add_self, add_zero]
  refine Finset.sum_congr rfl fun a _ => by rw [zmod2_mul_self]

/-! ### 3.2 Output-Only Bi-Polar Tensor-Rank Bridge & Rebuilt `MCProgram` Helper -/

/-- Output-only bi-polar tensor-rank bridge: if on a subspace `W ≤ 𝔽₂^{2n²}` of codimension `≤ h`,
the two-argument `polarForm` of EVERY `MM_n` output entry `(A * B) i j` restricted to `W` lies in
the span of `R` separable products `G r x * H r y`, then `f2MMTensorRank (n - Nat.sqrt h) ≤ R`. -/
theorem separable_polarForm_outputs_on_subspace_tensor_rank_le {n h R : ℕ}
    (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - finrank (ZMod 2) W ≤ h)
    (G H : Fin R → W → ZMod 2)
    (hout : ∀ (i j : Fin n), ∃ coeff : Fin R → ZMod 2,
      ∀ x y : W,
        polarForm (fun z : W => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) x y =
          ∑ r : Fin R, coeff r * (G r x * H r y)) :
    f2MMTensorRank (n - Nat.sqrt h) ≤ R := by
  classical
  let Vmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    W.comap (packMatPair n).toLinearMap
  have hVmat_dim : finrank (ZMod 2) Vmat = finrank (ZMod 2) W := by
    have heq : Vmat.map (packMatPair n).toLinearMap = W := by
      ext z; simp only [Submodule.mem_map, Vmat, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    rw [← heq, (packMatPair n).finrank_map_eq]
  have hcodim_mat : (n * n + n * n) - finrank (ZMod 2) Vmat ≤ h := by rw [hVmat_dim]; exact hcodim
  obtain ⟨ΦA, ΦB, Λ, P, Q, hMem, hEx⟩ := polarized_sharp_square_extraction Vmat hcodim_mat
  let c : ℕ := n - Nat.sqrt h
  have hA_in : ∀ X : Matrix (Fin c) (Fin c) (ZMod 2), packMatPair n (ΦA X, 0) ∈ W := fun X => by
    have h : (ΦA X, (0 : Matrix (Fin n) (Fin n) (ZMod 2))) ∈ Vmat := by simpa [map_zero] using hMem X 0
    exact h
  have hB_in : ∀ Y : Matrix (Fin c) (Fin c) (ZMod 2), packMatPair n (Λ (ΦB Y), ΦB Y) ∈ W := fun Y => by
    have h : (Λ (ΦB Y), ΦB Y) ∈ Vmat := by simpa [map_zero] using hMem 0 Y
    exact h
  choose outCoeff hout_pf using hout
  let p₁ : Matrix (Fin c) (Fin c) (ZMod 2) → W := fun X => ⟨packMatPair n (ΦA X, 0), hA_in X⟩
  let p₂ : Matrix (Fin c) (Fin c) (ZMod 2) → W := fun Y => ⟨packMatPair n (Λ (ΦB Y), ΦB Y), hB_in Y⟩
  exact mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r (p₁ (Matrix.single a b 1))
      V := fun r c' d => H r (p₂ (Matrix.single c' d 1))
      W := fun r i j => ∑ s : Fin n, ∑ t : Fin n, P i s * outCoeff s t r * Q t j
      spec := fun i j a b c' d => by
        let X : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single a b 1
        let Y : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single c' d 1
        have hpf_entry : ∀ s t : Fin n,
            polarForm (fun z : W => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) s t)
              (p₁ X) (p₂ Y) = (ΦA X * ΦB Y) s t := by
          intro s t
          have hadd : (p₁ X + p₂ Y).1 = packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) := by
            change packMatPair n (ΦA X, 0) + packMatPair n (Λ (ΦB Y), ΦB Y) = _
            rw [← map_add]; simp
          have h0 : ((0 : W).1) = packMatPair n (0, 0) := by
            change (0 : Fin (n * n + n * n) → ZMod 2) = packMatPair n (0, 0); exact (map_zero _).symm
          dsimp only [polarForm]
          rw [hadd, h0]
          change (((packMatPair n).symm (packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y))).1 *
              ((packMatPair n).symm (packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y))).2) s t +
            (((packMatPair n).symm (packMatPair n (ΦA X, 0))).1 *
              ((packMatPair n).symm (packMatPair n (ΦA X, 0))).2) s t +
            (((packMatPair n).symm (packMatPair n (Λ (ΦB Y), ΦB Y))).1 *
              ((packMatPair n).symm (packMatPair n (Λ (ΦB Y), ΦB Y))).2) s t +
            (((packMatPair n).symm (packMatPair n (0, 0))).1 *
              ((packMatPair n).symm (packMatPair n (0, 0))).2) s t = (ΦA X * ΦB Y) s t
          simp only [LinearEquiv.symm_apply_apply, Matrix.add_mul, Matrix.mul_zero,
            Matrix.add_apply, Matrix.zero_apply, add_zero]
          calc (ΦA X * ΦB Y) s t + (Λ (ΦB Y) * ΦB Y) s t + (Λ (ΦB Y) * ΦB Y) s t
              = (ΦA X * ΦB Y) s t + ((Λ (ΦB Y) * ΦB Y) s t + (Λ (ΦB Y) * ΦB Y) s t) := by ring
            _ = (ΦA X * ΦB Y) s t := by rw [zmod2_add_self, add_zero]
        have hLHS : ∑ r : Fin R, G r (p₁ X) * H r (p₂ Y) *
              (∑ s : Fin n, ∑ t : Fin n, P i s * outCoeff s t r * Q t j) =
            (P * (ΦA X * ΦB Y) * Q) i j := by
          calc ∑ r : Fin R, G r (p₁ X) * H r (p₂ Y) *
                (∑ s : Fin n, ∑ t : Fin n, P i s * outCoeff s t r * Q t j)
              = ∑ r : Fin R, ∑ s : Fin n, ∑ t : Fin n,
                  P i s * (outCoeff s t r * (G r (p₁ X) * H r (p₂ Y))) * Q t j := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by ring
            _ = ∑ s : Fin n, ∑ t : Fin n,
                  P i s * (∑ r : Fin R, outCoeff s t r * (G r (p₁ X) * H r (p₂ Y))) * Q t j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => by
                  rw [Finset.mul_sum, Finset.sum_mul]
            _ = ∑ s : Fin n, ∑ t : Fin n, P i s * (ΦA X * ΦB Y) s t * Q t j := by
                refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
                rw [← hout_pf s t (p₁ X) (p₂ Y), hpf_entry s t]
            _ = (P * (ΦA X * ΦB Y) * Q) i j := by
                rw [Matrix.mul_apply]
                calc ∑ s : Fin n, ∑ t : Fin n, P i s * (ΦA X * ΦB Y) s t * Q t j
                    = ∑ t : Fin n, ∑ s : Fin n, P i s * (ΦA X * ΦB Y) s t * Q t j := Finset.sum_comm
                  _ = ∑ t : Fin n, (P * (ΦA X * ΦB Y)) i t * Q t j := by
                      refine Finset.sum_congr rfl fun t _ => ?_
                      rw [Matrix.mul_apply, Finset.sum_mul]
        have hXY : (X * Y) i j = if i = a ∧ b = c' ∧ d = j then 1 else 0 := by
          dsimp only [X, Y]
          rw [Matrix.mul_apply]
          by_cases hia : i = a
          · subst hia
            rw [Finset.sum_eq_single b]
            · by_cases hbc : b = c' <;> by_cases hdj : d = j <;>
                simp [hbc, hdj, eq_comm]
            · intro k _ hkb
              simp [Matrix.single_apply, Ne.symm hkb]
            · intro hm; exact absurd (Finset.mem_univ b) hm
          · have hzero : ∑ k : Fin c, Matrix.single a b (1 : ZMod 2) i k *
                Matrix.single c' d (1 : ZMod 2) k j = 0 :=
              Finset.sum_eq_zero fun k _ => by
                have hne : ¬ (a = i ∧ b = k) := fun h => hia h.1.symm
                simp [Matrix.single_apply, hne]
            rw [hzero]
            simp [hia]
        rw [hLHS, hEx X Y, hXY] }

/-- Construct an `MCProgram N m` from a chronological sequence of `m` gates. -/
def mkMCProgram {N : ℕ} : ∀ (m : ℕ), (∀ g : ℕ, g < m → MCGate N g) → MCProgram N m
  | 0, _ => .empty
  | m + 1, gates => .gate (mkMCProgram m fun g hg => gates g (Nat.lt_succ_of_lt hg))
      (gates m (Nat.lt_succ_self m))

lemma mkMCProgram_gate_wire_eq {N : ℕ} :
    ∀ (m : ℕ) (gates : ∀ g : ℕ, g < m → MCGate N g) (g : ℕ) (hg : g < m) (x : Fin N → ZMod 2),
      (mkMCProgram m gates).wireZ2 ⟨N + g, by omega⟩ x =
        (boolToZ2 (gates g hg).lhs.const +
          ∑ j : Fin (N + g), boolToZ2 ((gates g hg).lhs.mask j) *
            (mkMCProgram m gates).wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 (gates g hg).rhs.const +
          ∑ j : Fin (N + g), boolToZ2 ((gates g hg).rhs.mask j) *
            (mkMCProgram m gates).wireZ2 ⟨j.1, by omega⟩ x)
  | 0, _, _, hg, _ => by omega
  | m + 1, gates, g, hg, x => by
      by_cases hgm : g = m
      · subst hgm
        have hlast := mcProgram_wireZ2_last
          (mkMCProgram g fun g' hg' => gates g' (Nat.lt_succ_of_lt hg'))
          (gates g (Nat.lt_succ_self g)) x
        have hcast : ∀ j : Fin (N + g),
            (mkMCProgram (g + 1) gates).wireZ2 ⟨j.1, by omega⟩ x =
              (mkMCProgram g fun g' hg' => gates g' (Nat.lt_succ_of_lt hg')).wireZ2 j x := fun j => by
          have := mcProgram_wireZ2_castSucc
            (mkMCProgram g fun g' hg' => gates g' (Nat.lt_succ_of_lt hg'))
            (gates g (Nat.lt_succ_self g)) j x
          exact this
        simp_rw [hcast]
        exact hlast
      · have hlt : g < m := by omega
        have hstep := mcProgram_wireZ2_castSucc
          (mkMCProgram m fun g' hg' => gates g' (Nat.lt_succ_of_lt hg'))
          (gates m (Nat.lt_succ_self m)) ⟨N + g, by omega⟩ x
        have hcast : ∀ j : Fin (N + g),
            (mkMCProgram (m + 1) gates).wireZ2 ⟨j.1, by omega⟩ x =
              (mkMCProgram m fun g' hg' => gates g' (Nat.lt_succ_of_lt hg')).wireZ2 ⟨j.1, by omega⟩ x := fun j => by
          have := mcProgram_wireZ2_castSucc
            (mkMCProgram m fun g' hg' => gates g' (Nat.lt_succ_of_lt hg'))
            (gates m (Nat.lt_succ_self m)) ⟨j.1, by omega⟩ x
          exact this
        simp_rw [hcast]
        change (mkMCProgram (m + 1) gates).wireZ2 (Fin.castSucc (⟨N + g, Nat.add_lt_add_left hlt N⟩ : Fin (N + m))) x = _
        dsimp only [mkMCProgram]
        rw [hstep]
        exact mkMCProgram_gate_wire_eq m (fun g' hg' => gates g' (Nat.lt_succ_of_lt hg')) g hlt x

/-! ### 3.3 Unstructured Arbitrary-Rank `(2, 2)` Degree-4 Program Predicate & `B2.4` Headlines -/

/-- Every gate `g < m` of `P : MCProgram N m` has an equivalent factorization `u * v`
through earlier wires `< N + g` where EITHER:
1. wire `g` and both operands `u, v` have `IsDegLe 3`, OR
2. both operands `u, v` are quadratic (`IsDegLe 2`), with **ZERO symplectic-rank cap** on `u, v`! -/
def IsDeg3OrUnstructured22Program {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : Fin N → ZMod 2,
        P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      ((IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) ∧
        IsDegLe 3 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe 3 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∨
       (IsDegLe 2 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe 2 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)))

section
open Classical
/-- Exact number of gate wires of `P : MCProgram N m` exceeding degree 3. -/
noncomputable def deg4GateCount {N m : ℕ} (P : MCProgram N m) : ℕ :=
  (Finset.univ.filter fun g : Fin m => ¬ IsDegLe 3 (P.wireZ2 ⟨N + g.1, by omega⟩)).card
end

/-- Helper for Section 3: given a degree-4 sum `∑ p, αBadP p * opOf (leftIdx p) * opOf (rightIdx p)`
that collapses to `IsDegLe 3` on `Vstar`, where the basis `{Bop a | a ∈ J}` has `min_rank ≥ 2|J| + 2`
and every `opOf κ` has zero affine tail on `W₁`, Lemma L3 forces the quadratic cross-term matrix
`M a b` to be symmetric, so on `W₁` the entire degree-4 sum collapses to `c_bad + ∑ a ∈ J, eta a * opOf a`! -/
private lemma deg4_bad_sum_eq_linear_on_W1 {N k : ℕ}
    (Vstar W₁ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (opOf : Fin (2 * k) → (Fin N → ZMod 2) → ZMod 2)
    (hopOf_deg2 : ∀ κ, IsDegLe 2 (opOf κ))
    (Bop : Fin (2 * k) → Alt2FormOn (Fin N → ZMod 2))
    (hBop : ∀ κ x y, (Bop κ).bilin x y = polarForm (opOf κ) x y)
    (J : Finset (Fin (2 * k)))
    (eJ : Fin J.card ≃ J)
    (hωJ_rk : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vstar).bilin)))
    (lam : Fin (2 * k) → Fin (2 * k) → ZMod 2)
    (hlam_eq : ∀ κ, ((Bop κ).restrict Vstar).bilin = ∑ a ∈ J, lam κ a • ((Bop a).restrict Vstar).bilin)
    (ctail : Fin (2 * k) → ZMod 2)
    (hop_W₁ : ∀ κ (x : W₁), opOf κ x.1 = ctail κ + ∑ a ∈ J, lam κ a * opOf a x.1)
    (leftIdx rightIdx : Fin k → Fin (2 * k))
    (αBadP : Fin k → ZMod 2)
    (hbad_deg3 : IsDegLe 3 (fun z : Vstar =>
      ∑ p : Fin k, (αBadP p * opOf (leftIdx p) z.1) * opOf (rightIdx p) z.1)) :
    ∃ (c_bad : ZMod 2) (eta : Fin (2 * k) → ZMod 2),
      (∀ a ∈ J, eta a ≠ 0 →
        ∃ p : Fin k, αBadP p ≠ 0 ∧ (lam (leftIdx p) a ≠ 0 ∨ lam (rightIdx p) a ≠ 0)) ∧
      ∀ x : W₁,
        (∑ p : Fin k, αBadP p * (opOf (leftIdx p) x.1 * opOf (rightIdx p) x.1)) =
          c_bad + ∑ a ∈ J, eta a * opOf a x.1 := by
  let ωJ : Fin J.card → Alt2FormOn Vstar := fun idx => (Bop (eJ idx).1).restrict Vstar
  -- Step A: Algebraic Bridge on `Vstar` gives the exterior 4-form syzygy.
  have h4syz : ∀ v₁ v₂ v₃ v₄ : Vstar,
      ∑ p : Fin k, αBadP p *
        wedge22EvalBilin ((Bop (leftIdx p)).restrict Vstar).bilin
          ((Bop (rightIdx p)).restrict Vstar).bilin v₁ v₂ v₃ v₄ = 0 := by
    have hbr := (sum_quad_mul_isDegLe3_iff_syzygy
      (q := fun p (z : Vstar) => αBadP p * opOf (leftIdx p) z.1)
      (r := fun p (z : Vstar) => opOf (rightIdx p) z.1)
      (fun p => isDegLe_smul (αBadP p) (isDegLe_comp_linear Vstar.subtype (hopOf_deg2 (leftIdx p))))
      (fun p => isDegLe_comp_linear Vstar.subtype (hopOf_deg2 (rightIdx p)))
      (Bq := fun p => αBadP p • ((Bop (leftIdx p)).restrict Vstar).bilin)
      (Br := fun p => ((Bop (rightIdx p)).restrict Vstar).bilin)
      (fun p x y => by
        change αBadP p * (Bop (leftIdx p)).bilin x.1 y.1 = _
        rw [hBop, polarForm_smul_fn]; rfl)
      (fun p x y => by
        change (Bop (rightIdx p)).bilin x.1 y.1 = _
        rw [hBop]; rfl)).mp hbad_deg3
    intro v₁ v₂ v₃ v₄
    rw [← hbr v₁ v₂ v₃ v₄]
    refine Finset.sum_congr rfl fun p _ => (wedge22EvalBilin_smul_left _ _ _ _ _ _ _).symm
  -- Step B: Expand in `{ωJ}` and apply Lemma L3 to prove `M a b = M b a` for `a, b ∈ J`.
  let M : Fin (2 * k) → Fin (2 * k) → ZMod 2 := fun a b =>
    ∑ p : Fin k, αBadP p * lam (leftIdx p) a * lam (rightIdx p) b
  have hM_symm : ∀ a ∈ J, ∀ b ∈ J, M a b = M b a := by
    let Mmat : Matrix (Fin J.card) (Fin J.card) (ZMod 2) := fun i₁ i₂ => M (eJ i₁).1 (eJ i₂).1
    have hM_sum : ∀ v₁ v₂ v₃ v₄ : Vstar,
        ∑ i₁ : Fin J.card, ∑ i₂ : Fin J.card,
          Mmat i₁ i₂ * wedge22EvalBilin (ωJ i₁).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄ = 0 := by
      intro v₁ v₂ v₃ v₄
      rw [← h4syz v₁ v₂ v₃ v₄]
      calc ∑ i₁ : Fin J.card, ∑ i₂ : Fin J.card,
              Mmat i₁ i₂ * wedge22EvalBilin (ωJ i₁).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄
          = ∑ a ∈ J, ∑ b ∈ J,
              M a b * wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄ := by
            rw [← Equiv.sum_comp eJ.symm]
            calc ∑ a : J, ∑ i₂ : Fin J.card,
                    Mmat (eJ.symm a) i₂ * wedge22EvalBilin (ωJ (eJ.symm a)).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄
                = ∑ a : J, ∑ b : J,
                    M a.1 b.1 * wedge22EvalBilin ((Bop a.1).restrict Vstar).bilin ((Bop b.1).restrict Vstar).bilin v₁ v₂ v₃ v₄ := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [← Equiv.sum_comp eJ.symm]
                  refine Finset.sum_congr rfl fun b _ => by simp [Mmat, ωJ]
              _ = ∑ a : J, ∑ b ∈ J,
                    M a.1 b * wedge22EvalBilin ((Bop a.1).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄ :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_coe_sort J (fun b =>
                    M a.1 b * wedge22EvalBilin ((Bop a.1).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄)
              _ = ∑ a ∈ J, ∑ b ∈ J,
                    M a b * wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄ :=
                  Finset.sum_coe_sort J (fun a => ∑ b ∈ J,
                    M a b * wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄)
        _ = ∑ p : Fin k, αBadP p *
              (∑ a ∈ J, ∑ b ∈ J, lam (leftIdx p) a * lam (rightIdx p) b *
                wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄) := by
            simp only [M, Finset.sum_mul]
            calc ∑ a ∈ J, ∑ b ∈ J, ∑ p : Fin k,
                    αBadP p * lam (leftIdx p) a * lam (rightIdx p) b *
                      wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄
                = ∑ a ∈ J, ∑ p : Fin k, ∑ b ∈ J,
                    αBadP p * lam (leftIdx p) a * lam (rightIdx p) b *
                      wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄ :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J,
                    αBadP p * lam (leftIdx p) a * lam (rightIdx p) b *
                      wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄ :=
                  Finset.sum_comm
              _ = ∑ p : Fin k, αBadP p *
                    (∑ a ∈ J, ∑ b ∈ J, lam (leftIdx p) a * lam (rightIdx p) b *
                      wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄) := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ p : Fin k, αBadP p *
              wedge22EvalBilin ((Bop (leftIdx p)).restrict Vstar).bilin
                ((Bop (rightIdx p)).restrict Vstar).bilin v₁ v₂ v₃ v₄ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            congr 1
            rw [hlam_eq (leftIdx p), hlam_eq (rightIdx p), wedge22EvalBilin_sum_left]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [wedge22EvalBilin_sum_right]
            refine Finset.sum_congr rfl fun b _ => by
              rw [wedge22EvalBilin_smul_left, wedge22EvalBilin_smul_right]; ring
    have hsym := exterior_wedge_pair_symmetric_of_sum_zero ωJ hωJ_rk Mmat hM_sum
    intro a ha b hb
    simpa [Mmat] using hsym (eJ.symm ⟨a, ha⟩) (eJ.symm ⟨b, hb⟩)
  -- Step C: Expand on `W₁` and cancel symmetric quadratic cross-terms via `sum_symm_quad_zmod2`.
  let c_bad : ZMod 2 := ∑ p : Fin k, αBadP p * ctail (leftIdx p) * ctail (rightIdx p)
  let eta : Fin (2 * k) → ZMod 2 := fun a =>
    M a a + (∑ p : Fin k, αBadP p * lam (leftIdx p) a * ctail (rightIdx p)) +
    (∑ p : Fin k, αBadP p * ctail (leftIdx p) * lam (rightIdx p) a)
  refine ⟨c_bad, eta, ?_, ?_⟩
  · intro a _ heta_ne
    by_contra hall; push Not at hall
    apply heta_ne
    dsimp only [eta, M]
    have h1 : ∀ p : Fin k, αBadP p * lam (leftIdx p) a * lam (rightIdx p) a = 0 := fun p => by
      by_cases hα : αBadP p = 0
      · rw [hα, zero_mul, zero_mul]
      · rw [(hall p hα).1, mul_zero, zero_mul]
    have h2 : ∀ p : Fin k, αBadP p * lam (leftIdx p) a * ctail (rightIdx p) = 0 := fun p => by
      by_cases hα : αBadP p = 0
      · rw [hα, zero_mul, zero_mul]
      · rw [(hall p hα).1, mul_zero, zero_mul]
    have h3 : ∀ p : Fin k, αBadP p * ctail (leftIdx p) * lam (rightIdx p) a = 0 := fun p => by
      by_cases hα : αBadP p = 0
      · rw [hα, zero_mul, zero_mul]
      · rw [(hall p hα).2, mul_zero]
    simp [h1, h2, h3]
  · intro x
    have hexp : ∀ p : Fin k,
        αBadP p * (opOf (leftIdx p) x.1 * opOf (rightIdx p) x.1) =
          αBadP p * ctail (leftIdx p) * ctail (rightIdx p) +
          (∑ a ∈ J, αBadP p * lam (leftIdx p) a * ctail (rightIdx p) * opOf a x.1) +
          (∑ b ∈ J, αBadP p * ctail (leftIdx p) * lam (rightIdx p) b * opOf b x.1) +
          (∑ a ∈ J, ∑ b ∈ J, αBadP p * lam (leftIdx p) a * lam (rightIdx p) b * (opOf a x.1 * opOf b x.1)) := by
      intro p
      rw [hop_W₁ (leftIdx p) x, hop_W₁ (rightIdx p) x]
      set cL := ctail (leftIdx p); set cR := ctail (rightIdx p)
      set sL := ∑ a ∈ J, lam (leftIdx p) a * opOf a x.1
      set sR := ∑ b ∈ J, lam (rightIdx p) b * opOf b x.1
      have h1 : αBadP p * ((cL + sL) * (cR + sR)) =
          αBadP p * cL * cR + αBadP p * cR * sL + αBadP p * cL * sR + αBadP p * (sL * sR) := by ring
      rw [h1]
      have hA : αBadP p * cR * sL = ∑ a ∈ J, αBadP p * lam (leftIdx p) a * cR * opOf a x.1 := by
        dsimp only [sL]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hB : αBadP p * cL * sR = ∑ b ∈ J, αBadP p * cL * lam (rightIdx p) b * opOf b x.1 := by
        dsimp only [sR]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have hC : αBadP p * (sL * sR) =
          ∑ a ∈ J, ∑ b ∈ J, αBadP p * lam (leftIdx p) a * lam (rightIdx p) b * (opOf a x.1 * opOf b x.1) := by
        dsimp only [sL, sR]; rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hA, hB, hC]
    simp_rw [hexp, Finset.sum_add_distrib]
    have hQ : (∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J,
          αBadP p * lam (leftIdx p) a * lam (rightIdx p) b * (opOf a x.1 * opOf b x.1)) =
        ∑ a ∈ J, M a a * opOf a x.1 := by
      calc ∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J,
              αBadP p * lam (leftIdx p) a * lam (rightIdx p) b * (opOf a x.1 * opOf b x.1)
          = ∑ a ∈ J, ∑ p : Fin k, ∑ b ∈ J,
              αBadP p * lam (leftIdx p) a * lam (rightIdx p) b * (opOf a x.1 * opOf b x.1) := Finset.sum_comm
        _ = ∑ a ∈ J, ∑ b ∈ J, ∑ p : Fin k,
              αBadP p * lam (leftIdx p) a * lam (rightIdx p) b * (opOf a x.1 * opOf b x.1) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a ∈ J, ∑ b ∈ J, M a b * (opOf a x.1 * opOf b x.1) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            dsimp only [M]; rw [Finset.sum_mul]
        _ = ∑ a ∈ J, M a a * opOf a x.1 :=
            sum_symm_quad_zmod2 J M hM_symm (fun a => opOf a x.1)
    have hL1 : (∑ p : Fin k, ∑ a ∈ J, αBadP p * lam (leftIdx p) a * ctail (rightIdx p) * opOf a x.1) =
        ∑ a ∈ J, (∑ p : Fin k, αBadP p * lam (leftIdx p) a * ctail (rightIdx p)) * opOf a x.1 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
    have hL2 : (∑ p : Fin k, ∑ b ∈ J, αBadP p * ctail (leftIdx p) * lam (rightIdx p) b * opOf b x.1) =
        ∑ a ∈ J, (∑ p : Fin k, αBadP p * ctail (leftIdx p) * lam (rightIdx p) a) * opOf a x.1 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
    rw [hQ, hL1, hL2]
    dsimp only [c_bad, eta]
    rw [add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ => by ring

/-- Helper for Section 3: given a chronological elimination oracle `hchron_elim` on `W₁` for all
wires `< idx`, rebuild a pure degree-3 program `P' : MCProgram N m` matching `P` on every
`IsDegLe 3` wire and setting every higher-degree gate wire to `0` on `W₁`. -/
private lemma build_deg3_program_from_elim {N m : ℕ} (P : MCProgram N m)
    (L₁ L₂ : ∀ (g : ℕ), g < m → MCAffine (N + g))
    (hgate : ∀ (g : ℕ) (hg : g < m) (x : Fin N → ZMod 2),
      P.wireZ2 ⟨N + g, by omega⟩ x =
        (boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))
    (hdeg3_ops : ∀ (g : ℕ) (hg : g < m), IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
      IsDegLe 3 (fun x => boolToZ2 (L₁ g hg).const +
        ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe 3 (fun x => boolToZ2 (L₂ g hg).const +
        ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))
    (Vstar W₁ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hchron_elim : ∀ (idx : ℕ), idx ≤ N + m →
      ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        (∀ j : Fin (N + m), α j ≠ 0 → j.1 < idx) →
        IsDegLe 3 (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          (∀ j : Fin (N + m), β j ≠ 0 → j.1 < idx ∧ IsDegLe 3 (P.wireZ2 j)) ∧
          ∀ x : W₁, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P.wireZ2 j x.1) :
    ∃ P' : MCProgram N m,
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₁ => P'.wireZ2 i x.1)) ∧
      degQuotDimOn P' 2 W₁ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₁, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  let uOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let vOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  have hgate_elim : ∀ (g : ℕ) (hg : g < m),
      ∃ (gate' : MCGate N g),
        (IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
          (∀ j : Fin (N + g), gate'.lhs.mask j = true → IsDegLe 3 (P.wireZ2 ⟨j.1, by omega⟩)) ∧
          (∀ j : Fin (N + g), gate'.rhs.mask j = true → IsDegLe 3 (P.wireZ2 ⟨j.1, by omega⟩)) ∧
          (∀ x : W₁, uOp g hg x.1 = boolToZ2 gate'.lhs.const +
            ∑ j : Fin (N + g), boolToZ2 (gate'.lhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
          (∀ x : W₁, vOp g hg x.1 = boolToZ2 gate'.rhs.const +
            ∑ j : Fin (N + g), boolToZ2 (gate'.rhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
        (¬ IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
          gate' = ⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩) := by
    intro g hg
    by_cases h3 : IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩)
    · have ⟨hu3, hv3⟩ := hdeg3_ops g hg h3
      have elimAff : ∀ (L : MCAffine (N + g)),
          IsDegLe 3 (fun x : Fin N → ZMod 2 =>
            boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) →
          ∃ L' : MCAffine (N + g),
            (∀ j : Fin (N + g), L'.mask j = true → IsDegLe 3 (P.wireZ2 ⟨j.1, by omega⟩)) ∧
            ∀ x : W₁,
              boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
              boolToZ2 L'.const + ∑ j : Fin (N + g), boolToZ2 (L'.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := by
        intro L hL3
        let αL : Fin (N + m) → ZMod 2 := fun j =>
          if h : j.1 < N + g then boolToZ2 (L.mask ⟨j.1, h⟩) else 0
        have hL_eq : ∀ x : Fin N → ZMod 2,
            boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x =
              boolToZ2 L.const + ∑ j : Fin (N + m), αL j * P.wireZ2 j x := fun x => by
          congr 1; symm
          calc ∑ j : Fin (N + m), αL j * P.wireZ2 j x
              = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), αL j * P.wireZ2 j x := by
                symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αL, hj]
            _ = ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x := by
                refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                · intro j hj; have hlt := (Finset.mem_filter.mp hj).2; simp [αL, hlt]
        obtain ⟨c', β', hβ_supp, hβ_eq⟩ := hchron_elim (N + g) (by omega)
          (boolToZ2 L.const) αL
          (fun j hj => by by_contra hge; exact hj (by dsimp only [αL]; simp [hge]))
          (by
            have hdeg_V := isDegLe_comp_linear Vstar.subtype hL3
            have hfn : (fun z : Vstar => boolToZ2 L.const + ∑ j : Fin (N + m), αL j * P.wireZ2 j z.1) =
                fun z : Vstar => (fun x => boolToZ2 L.const +
                  ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) (Vstar.subtype z) :=
              funext fun z => (hL_eq z.1).symm
            rw [hfn]; exact hdeg_V)
        refine ⟨⟨z2ToBool c', fun j => z2ToBool (β' ⟨j.1, by omega⟩)⟩, ?_, ?_⟩
        · intro j hj
          have hne : β' ⟨j.1, by omega⟩ ≠ 0 := fun h0 => by simp [h0, z2ToBool] at hj
          exact (hβ_supp ⟨j.1, by omega⟩ hne).2
        · intro x
          rw [hL_eq x.1, hβ_eq x, boolToZ2_z2ToBool]
          congr 1
          calc ∑ j : Fin (N + m), β' j * P.wireZ2 j x.1
              = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), β' j * P.wireZ2 j x.1 := by
                symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                have h0 : β' j = 0 := by by_contra hne; exact hj (hβ_supp j hne).1
                rw [h0, zero_mul]
            _ = ∑ j : Fin (N + g), boolToZ2 (z2ToBool (β' ⟨j.1, by omega⟩)) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := by
                refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                · intro j _; simp [boolToZ2_z2ToBool]
      obtain ⟨L₁', hL₁'_mask, hL₁'_eq⟩ := elimAff (L₁ g hg) hu3
      obtain ⟨L₂', hL₂'_mask, hL₂'_eq⟩ := elimAff (L₂ g hg) hv3
      exact ⟨⟨L₁', L₂'⟩, fun _ => ⟨hL₁'_mask, hL₂'_mask, hL₁'_eq, hL₂'_eq⟩, fun hnot => absurd h3 hnot⟩
    · exact ⟨⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩, fun h3' => absurd h3' h3, fun _ => rfl⟩
  choose gates' hgates'_good hgates'_bad using hgate_elim
  let P' : MCProgram N m := mkMCProgram m gates'
  have hP'_wires : ∀ (idx : ℕ) (hidx : idx < N + m) (x : W₁),
      (IsDegLe 3 (P.wireZ2 ⟨idx, hidx⟩) → P'.wireZ2 ⟨idx, hidx⟩ x.1 = P.wireZ2 ⟨idx, hidx⟩ x.1) ∧
      (¬ IsDegLe 3 (P.wireZ2 ⟨idx, hidx⟩) → P'.wireZ2 ⟨idx, hidx⟩ x.1 = 0) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx x
        by_cases hin : idx < N
        · have h1 : P'.wireZ2 ⟨idx, hidx⟩ x.1 = x.1 ⟨idx, hin⟩ := mcProgram_input_wire_eq P' ⟨idx, hin⟩ x.1
          have h2 : P.wireZ2 ⟨idx, hidx⟩ x.1 = x.1 ⟨idx, hin⟩ := mcProgram_input_wire_eq P ⟨idx, hin⟩ x.1
          have h3 : IsDegLe 3 (P.wireZ2 ⟨idx, hidx⟩) := by
            have hlin : P.wireZ2 ⟨idx, hidx⟩ = coordLin ⟨idx, hin⟩ :=
              funext fun y => mcProgram_input_wire_eq P ⟨idx, hin⟩ y
            rw [hlin]; exact isDegLe_linear 3 (by omega) _
          exact ⟨fun _ => by rw [h1, h2], fun hnot => absurd h3 hnot⟩
        · let g : ℕ := idx - N
          have hg : g < m := by omega
          have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g, by omega⟩ := Fin.ext (by dsimp only [g]; omega)
          rw [hidx_eq]
          constructor
          · intro h3
            have ⟨hml, hmr, hul, hur⟩ := hgates'_good g hg h3
            rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hgate g hg x.1]
            have hL : boolToZ2 (gates' g hg).lhs.const +
                ∑ j : Fin (N + g), boolToZ2 ((gates' g hg).lhs.mask j) * P'.wireZ2 ⟨j.1, by omega⟩ x.1 =
                uOp g hg x.1 := by
              rw [hul x]; congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              cases hm : (gates' g hg).lhs.mask j
              · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega) x).1 (hml j hm)]
            have hR : boolToZ2 (gates' g hg).rhs.const +
                ∑ j : Fin (N + g), boolToZ2 ((gates' g hg).rhs.mask j) * P'.wireZ2 ⟨j.1, by omega⟩ x.1 =
                vOp g hg x.1 := by
              rw [hur x]; congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              cases hm : (gates' g hg).rhs.mask j
              · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega) x).1 (hmr j hm)]
            rw [hL, hR]
          · intro hnot
            rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hgates'_bad g hg hnot]
            simp [boolToZ2]
  refine ⟨P', ?_, ?_, ?_⟩
  · intro i
    by_cases h3 : IsDegLe 3 (P.wireZ2 i)
    · have hfn : (fun x : W₁ => P'.wireZ2 i x.1) = fun x : W₁ => P.wireZ2 i x.1 :=
        funext fun x => (hP'_wires i.1 i.isLt x).1 h3
      rw [hfn]; exact isDegLe_comp_linear W₁.subtype h3
    · have hfn : (fun x : W₁ => P'.wireZ2 i x.1) = fun _ : W₁ => 0 :=
        funext fun x => (hP'_wires i.1 i.isLt x).2 h3
      rw [hfn]; exact isDegLe_const 3 0
  · have hle1 : degQuotDimOn P' 2 W₁ ≤ degQuotDimOn P 2 W₁ := by
      refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      by_cases h3 : IsDegLe 3 (P.wireZ2 i)
      · have hfn : (fun x : W₁ => P'.wireZ2 i x.1) = fun x : W₁ => P.wireZ2 i x.1 :=
          funext fun x => (hP'_wires i.1 i.isLt x).1 h3
        dsimp only; rw [hfn]; exact Submodule.subset_span ⟨i, rfl⟩
      · have hfn : (fun x : W₁ => P'.wireZ2 i x.1) = fun _ : W₁ => 0 :=
          funext fun x => (hP'_wires i.1 i.isLt x).2 h3
        dsimp only; rw [hfn]
        have h0 : Submodule.Quotient.mk (p := degLeSubmodule W₁ 2) (fun _ : W₁ => (0 : ZMod 2)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (isDegLe_const 2 0)
        rw [h0]; exact Submodule.zero_mem _
    exact le_trans hle1 (degQuotDimOn_le_of_le P 2 le_top)
  · intro c₀ α h3
    have h3V := isDegLe_comp_linear Vstar.subtype h3
    obtain ⟨c', β, hβ_supp, hβ_eq⟩ := hchron_elim (N + m) (le_refl _) c₀ α
      (fun j _ => j.isLt) h3V
    refine ⟨c', β, fun x => ?_⟩
    rw [hβ_eq x]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hβ0 : β j = 0
    · rw [hβ0, zero_mul, zero_mul]
    · rw [(hP'_wires j.1 j.isLt x).1 (hβ_supp j hβ0).2]

/-- **`[CORE UNSTRUCTURED DEGREE-4 COLLAPSE ENGINE]`:**
For ANY `P : MCProgram N m` satisfying `IsDeg3OrUnstructured22Program P` with at most `t₄`
degree-4 gates (`deg4GateCount P ≤ t₄`), there exist:
- a linear subspace `W₁ ≤ 𝔽₂^N` of codimension `≤ 2 * t₄² + 3 * t₄`, AND
- a pure degree-3 program `P' : MCProgram N m` on `W₁` (same gate count `m`!)
such that:
1. EVERY wire of `P'` satisfies `IsDegLe 3` on `W₁`,
2. `degQuotDimOn P' 2 W₁ ≤ degQuotDim P 2`,
3. EVERY affine wire combination of `P` that has `IsDegLe 3` globally (in particular EVERY output
   of any `MM_n` circuit!) equals an affine wire combination of `P'` on `W₁`! -/
theorem unstructured_deg4_collapse_to_deg3_subspace {N m t₄ : ℕ} (P : MCProgram N m)
    (h22 : IsDeg3OrUnstructured22Program P)
    (hcnt : deg4GateCount P ≤ t₄) :
    ∃ (W₁ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
      N - finrank (ZMod 2) W₁ ≤ 2 * t₄ ^ 2 + 3 * t₄ ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₁ => P'.wireZ2 i x.1)) ∧
      degQuotDimOn P' 2 W₁ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₁, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  -- Step 1: Extract operands `(L₁ g, L₂ g)` for every gate `g < m`, and enumerate `G₄`.
  choose L₁ L₂ hgate hbranch using h22
  let uOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let vOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let G₄ : Finset (Fin m) := Finset.univ.filter fun g : Fin m => ¬ IsDegLe 3 (P.wireZ2 ⟨N + g.1, by omega⟩)
  have hG₄_card : G₄.card ≤ t₄ := by
    have heq : G₄.card = deg4GateCount P := by
      unfold deg4GateCount
      dsimp only [G₄]
    omega
  have hG₄_deg2 : ∀ g ∈ G₄, IsDegLe 2 (uOp g.1 g.isLt) ∧ IsDegLe 2 (vOp g.1 g.isLt) := by
    intro g hg
    have hnot3 : ¬ IsDegLe 3 (P.wireZ2 ⟨N + g.1, by omega⟩) := (Finset.mem_filter.mp hg).2
    rcases hbranch g.1 g.isLt with ⟨h3, _, _⟩ | h2
    · exact absurd h3 hnot3
    · exact h2
  have hdeg3_ops : ∀ (g : ℕ) (hg : g < m), IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
      IsDegLe 3 (uOp g hg) ∧ IsDegLe 3 (vOp g hg) := by
    intro g hg _
    rcases hbranch g hg with ⟨_, hu3, hv3⟩ | ⟨hu2, hv2⟩
    · exact ⟨hu3, hv3⟩
    · exact ⟨isDegLe_mono (by omega) hu2, isDegLe_mono (by omega) hv2⟩
  -- Step 2: Order `G₄` chronologically and index all `2 * G₄.card` operands `opOf κ`.
  let eG₄ : Fin G₄.card ↪o Fin m := G₄.orderEmbOfFin rfl
  let gateOf : Fin (2 * G₄.card) → Fin m := fun κ => eG₄ ⟨κ.1 / 2, by have := κ.isLt; omega⟩
  have hgateOf_mem : ∀ κ : Fin (2 * G₄.card), gateOf κ ∈ G₄ := fun κ =>
    G₄.orderEmbOfFin_mem rfl ⟨κ.1 / 2, by have := κ.isLt; omega⟩
  have hgateOf_mono : ∀ {κ₁ κ₂ : Fin (2 * G₄.card)}, κ₁ ≤ κ₂ → (gateOf κ₁).1 ≤ (gateOf κ₂).1 := by
    intro κ₁ κ₂ hle
    exact eG₄.monotone (show (⟨κ₁.1 / 2, by have := κ₁.isLt; omega⟩ : Fin G₄.card) ≤
      ⟨κ₂.1 / 2, by have := κ₂.isLt; omega⟩ from Nat.div_le_div_right hle)
  let opOf : Fin (2 * G₄.card) → (Fin N → ZMod 2) → ZMod 2 := fun κ =>
    if κ.1 % 2 = 0 then uOp (gateOf κ).1 (gateOf κ).isLt else vOp (gateOf κ).1 (gateOf κ).isLt
  have hopOf_deg2 : ∀ κ : Fin (2 * G₄.card), IsDegLe 2 (opOf κ) := fun κ => by
    dsimp only [opOf]; split_ifs
    · exact (hG₄_deg2 (gateOf κ) (hgateOf_mem κ)).1
    · exact (hG₄_deg2 (gateOf κ) (hgateOf_mem κ)).2
  have hex_Bop : ∀ κ : Fin (2 * G₄.card),
      ∃ B : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        ∀ x y, B x y = polarForm (opOf κ) x y :=
    fun κ => polarForm_bilinear (hopOf_deg2 κ)
  choose BopRaw hBopRaw using hex_Bop
  let Bop : Fin (2 * G₄.card) → Alt2FormOn (Fin N → ZMod 2) := fun κ =>
    ⟨BopRaw κ, fun x => by rw [hBopRaw κ x x, polarForm_self]⟩
  -- Step 3: Peel `span {Bop κ}` down to `Vstar` with `min_rank ≥ 2 * s* + 2` in `≤ 2 * t₄² + t₄` cuts!
  let s₀ : ℕ := finrank (ZMod 2) (Submodule.span (ZMod 2)
    (Set.range fun κ : Fin (2 * G₄.card) => ((Bop κ).restrict (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2))).bilin))
  have hs₀_le : s₀ ≤ 2 * t₄ :=
    le_trans (finrank_span_range_le_card (fun κ : Fin (2 * G₄.card) =>
      ((Bop κ).restrict (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2))).bilin)) (by omega)
  obtain ⟨Vstar, _, hVstar_codim, hVstar_min⟩ := peel_alt2_span_to_min_rank Bop 1 s₀ ⊤ rfl
  rw [finrank_top, Module.finrank_fin_fun] at hVstar_codim
  have hVstar_codim' : N - finrank (ZMod 2) Vstar ≤ 2 * t₄ ^ 2 + t₄ := by
    have h1 : s₀ * (s₀ + 1) / 2 ≤ (2 * t₄) * (2 * t₄ + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hs₀_le (by omega))
    have h2 : (2 * t₄) * (2 * t₄ + 1) / 2 = 2 * t₄ ^ 2 + t₄ := by
      have : (2 * t₄) * (2 * t₄ + 1) = 2 * (2 * t₄ ^ 2 + t₄) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    omega
  -- Step 4: Chronological basis `J` of `{((Bop κ).restrict Vstar).bilin}`.
  obtain ⟨J, hJ_li, hJ_span, hJ_card⟩ :=
    chronological_basis_subset (K := ZMod 2) (fun κ : Fin (2 * G₄.card) => ((Bop κ).restrict Vstar).bilin)
  choose lam hlam_supp hlam_eq using hJ_span
  -- Step 5: Affine-tail cuts `W₁ ≤ Vstar` (at most `2 * G₄.card ≤ 2 * t₄` cuts!).
  have hex_aff : ∀ κ : Fin (2 * G₄.card),
      ∃ (L : Vstar →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
        ∀ z : Vstar, opOf κ z.1 = L z + c + ∑ a ∈ J, lam κ a * opOf a z.1 := by
    intro κ
    let diff : Vstar → ZMod 2 := fun z => opOf κ z.1 + ∑ a ∈ J, lam κ a * opOf a z.1
    have hpf0 : ∀ x y : Vstar, polarForm diff x y = 0 := by
      intro x y
      have h1 : polarForm diff x y = polarForm (fun z : Vstar => opOf κ z.1) x y +
          ∑ a ∈ J, lam κ a * polarForm (fun z : Vstar => opOf a z.1) x y := by
        change polarForm ((fun z : Vstar => opOf κ z.1) +
          fun z : Vstar => ∑ a ∈ J, lam κ a * opOf a z.1) x y = _
        rw [polarForm_add_fn, polarForm_sum_fn]
        congr 1; refine Finset.sum_congr rfl fun a _ => polarForm_smul_fn _ _ _ _
      rw [h1]
      have hB : ∀ k : Fin (2 * G₄.card),
          polarForm (fun z : Vstar => opOf k z.1) x y = ((Bop k).restrict Vstar).bilin x y :=
        fun k => (hBopRaw k x.1 y.1).symm
      simp_rw [hB]
      have hlin := LinearMap.congr_fun (LinearMap.congr_fun (hlam_eq κ) x) y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hlin
      rw [hlin, zmod2_add_self]
    obtain ⟨L, c, hLc⟩ := (polarForm_eq_zero_iff_affine diff).mp hpf0
    refine ⟨L, c, fun z => ?_⟩
    have hz := hLc z
    dsimp only [diff] at hz
    calc opOf κ z.1
        = (opOf κ z.1 + ∑ a ∈ J, lam κ a * opOf a z.1) + ∑ a ∈ J, lam κ a * opOf a z.1 := by
          rw [add_assoc, zmod2_add_self, add_zero]
      _ = L z + c + ∑ a ∈ J, lam κ a * opOf a z.1 := by rw [hz]
  choose Ltail ctail htail using hex_aff
  let K_V : Submodule (ZMod 2) Vstar := ⨅ κ : Fin (2 * G₄.card), LinearMap.ker (Ltail κ)
  have hKV_codim : finrank (ZMod 2) Vstar - finrank (ZMod 2) K_V ≤ 2 * G₄.card :=
    codim_iInf_ker_le Ltail
  let W₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map Vstar.subtype
  have hW₁_le : W₁ ≤ Vstar := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hW₁_dim : finrank (ZMod 2) W₁ = finrank (ZMod 2) K_V := Submodule.finrank_map_subtype_eq Vstar K_V
  have hW₁_codim : N - finrank (ZMod 2) W₁ ≤ 2 * t₄ ^ 2 + 3 * t₄ := by
    have hV_le_N : finrank (ZMod 2) Vstar ≤ N := by
      have := Submodule.finrank_le Vstar; rwa [Module.finrank_fin_fun] at this
    have hW_le_V : finrank (ZMod 2) W₁ ≤ finrank (ZMod 2) Vstar := Submodule.finrank_mono hW₁_le
    omega
  have hop_W₁ : ∀ (κ : Fin (2 * G₄.card)) (x : W₁),
      opOf κ x.1 = ctail κ + ∑ a ∈ J, lam κ a * opOf a x.1 := by
    intro κ x
    rcases x.2 with ⟨z, hz, hzx⟩
    have hz' : z ∈ ⨅ m : Fin (2 * G₄.card), LinearMap.ker (Ltail m) := hz
    rw [Submodule.mem_iInf] at hz'
    have h := htail κ z
    rw [hz' κ, zero_add] at h
    rwa [← hzx]
  -- Step 6: Minimum rank `≥ 2|J| + 2` for the basis `{Bop a | a ∈ J}` on `Vstar`.
  let eJ : Fin J.card ≃ J := (finCongr (Fintype.card_coe J).symm).trans (Fintype.equivFin J).symm
  have hωJ_rk : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vstar).bilin)) := by
    intro c hc
    have hmem : (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vstar).bilin) ∈
        Submodule.span (ZMod 2) (Set.range fun κ : Fin (2 * G₄.card) => ((Bop κ).restrict Vstar).bilin) :=
      Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(eJ idx).1, rfl⟩)
    have hne : (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vstar).bilin) ≠ 0 := by
      intro h0
      apply hc; funext idx
      have hli_c : ∑ a : J, c (eJ.symm a) • ((Bop a.1).restrict Vstar).bilin = 0 := by
        rw [← h0, ← Equiv.sum_comp eJ]
        refine Finset.sum_congr rfl fun i _ => by simp
      simpa using (Fintype.linearIndependent_iff.mp hJ_li) (fun a => c (eJ.symm a)) hli_c (eJ idx)
    have h := hVstar_min _ hmem hne
    rw [← hJ_card, mul_one] at h
    exact h
  -- Step 7: Chronological Elimination Lemma on `W₁`!
  let leftIdx : Fin G₄.card → Fin (2 * G₄.card) := fun p => ⟨2 * p.1, by have := p.isLt; omega⟩
  let rightIdx : Fin G₄.card → Fin (2 * G₄.card) := fun p => ⟨2 * p.1 + 1, by have := p.isLt; omega⟩
  have hop_left : ∀ p : Fin G₄.card, opOf (leftIdx p) = uOp (eG₄ p).1 (eG₄ p).isLt := fun p => by
    have h1 : (leftIdx p).1 % 2 = 0 := by dsimp only [leftIdx]; omega
    have h2 : gateOf (leftIdx p) = eG₄ p := by
      dsimp only [gateOf, leftIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
    dsimp only [opOf]; split_ifs
    rw [h2]
  have hop_right : ∀ p : Fin G₄.card, opOf (rightIdx p) = vOp (eG₄ p).1 (eG₄ p).isLt := fun p => by
    have h1 : (rightIdx p).1 % 2 ≠ 0 := by dsimp only [rightIdx]; omega
    have h2 : gateOf (rightIdx p) = eG₄ p := by
      dsimp only [gateOf, rightIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
    dsimp only [opOf]; split_ifs
    · contradiction
    · rw [h2]
  have hchron_elim : ∀ (idx : ℕ), idx ≤ N + m →
      ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        (∀ j : Fin (N + m), α j ≠ 0 → j.1 < idx) →
        IsDegLe 3 (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          (∀ j : Fin (N + m), β j ≠ 0 → j.1 < idx ∧ IsDegLe 3 (P.wireZ2 j)) ∧
          ∀ x : W₁, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P.wireZ2 j x.1 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx_le c₀ α hα_supp hdeg3
        let αGood : Fin (N + m) → ZMod 2 := fun j => if IsDegLe 3 (P.wireZ2 j) then α j else 0
        let αBadP : Fin G₄.card → ZMod 2 := fun p =>
          if N + (eG₄ p).1 < idx then α ⟨N + (eG₄ p).1, by omega⟩ else 0
        have hsplit_sum : ∀ x : Fin N → ZMod 2,
            c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x =
              (c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x) +
              ∑ p : Fin G₄.card, αBadP p * (opOf (leftIdx p) x * opOf (rightIdx p) x) := by
          intro x
          have hbad_eq : (∑ p : Fin G₄.card, αBadP p * (opOf (leftIdx p) x * opOf (rightIdx p) x)) =
              ∑ j : Fin (N + m), (if ¬ IsDegLe 3 (P.wireZ2 j) then α j else 0) * P.wireZ2 j x := by
            have h1 : (∑ j : Fin (N + m), (if ¬ IsDegLe 3 (P.wireZ2 j) then α j else 0) * P.wireZ2 j x) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => ¬ IsDegLe 3 (P.wireZ2 j)),
                  α j * P.wireZ2 j x := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
            rw [h1]
            refine Finset.sum_bij (fun p _ => (⟨N + (eG₄ p).1, by omega⟩ : Fin (N + m))) ?_ ?_ ?_ ?_
            · intro p _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (G₄.orderEmbOfFin_mem rfl p)).2⟩
            · intro p₁ _ p₂ _ hEq
              apply eG₄.injective
              exact Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)
            · intro j hj
              have hjn : ¬ j.1 < N := fun h => by
                have hlin : P.wireZ2 j = coordLin ⟨j.1, h⟩ := funext fun y => mcProgram_input_wire_eq P ⟨j.1, h⟩ y
                exact (Finset.mem_filter.mp hj).2 (by rw [hlin]; exact isDegLe_linear 3 (by omega) _)
              let g : Fin m := ⟨j.1 - N, by omega⟩
              have hg_mem : g ∈ G₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ g, by
                have heq : (⟨N + g.1, by omega⟩ : Fin (N + m)) = j := Fin.ext (by dsimp only [g]; omega)
                rw [heq]; exact (Finset.mem_filter.mp hj).2⟩
              have hmem_range : g ∈ Set.range eG₄ := by rw [G₄.range_orderEmbOfFin rfl]; exact hg_mem
              obtain ⟨p, hp⟩ := hmem_range
              have hval : (eG₄ p).1 = j.1 - N := by rw [hp]
              exact ⟨p, Finset.mem_univ p, Fin.ext (by dsimp only; omega)⟩
            · intro p _
              rw [hop_left p, hop_right p, ← hgate (eG₄ p).1 (eG₄ p).isLt x]
              dsimp only [αBadP]
              by_cases hlt : N + (eG₄ p).1 < idx
              · simp [hlt]
              · have hα0 : α ⟨N + (eG₄ p).1, by omega⟩ = 0 := by
                  by_contra hne; exact hlt (hα_supp _ hne)
                simp [hα0]
          rw [hbad_eq, add_assoc, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [αGood]; split_ifs <;> simp
        have hbad_deg3 : IsDegLe 3 (fun z : Vstar =>
            ∑ p : Fin G₄.card, (αBadP p * opOf (leftIdx p) z.1) * opOf (rightIdx p) z.1) := by
          have hfn : (fun z : Vstar => ∑ p : Fin G₄.card, (αBadP p * opOf (leftIdx p) z.1) * opOf (rightIdx p) z.1) =
              (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) +
              (fun z : Vstar => c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j z.1) := by
            funext z; simp only [Pi.add_apply]
            have hs := hsplit_sum z.1
            have hmul : ∀ p : Fin G₄.card,
                (αBadP p * opOf (leftIdx p) z.1) * opOf (rightIdx p) z.1 =
                  αBadP p * (opOf (leftIdx p) z.1 * opOf (rightIdx p) z.1) := fun _ => by ring
            simp_rw [hmul]
            rw [hs, add_comm (c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j z.1),
              add_assoc, zmod2_add_self, add_zero]
          rw [hfn]
          refine isDegLe_add hdeg3 (isDegLe_add (isDegLe_const 3 c₀) (isDegLe_sum Finset.univ _ fun j _ => ?_))
          dsimp only [αGood]
          split_ifs with h3
          · exact isDegLe_smul (α j) (isDegLe_comp_linear Vstar.subtype h3)
          · simpa using isDegLe_const 3 (0 : ZMod 2)
        obtain ⟨c_bad, eta, heta_supp, hbad_W₁⟩ :=
          deg4_bad_sum_eq_linear_on_W1 Vstar W₁ opOf hopOf_deg2 Bop hBopRaw J eJ hωJ_rk
            lam hlam_eq ctail hop_W₁ leftIdx rightIdx αBadP hbad_deg3
        have heta_lt : ∀ a ∈ J, eta a ≠ 0 → N + (gateOf a).1 < idx := by
          intro a haJ heta_ne
          obtain ⟨p, hp_ne, hlam_ne⟩ := heta_supp a haJ heta_ne
          have hp_lt : N + (eG₄ p).1 < idx := by
            by_contra hge; exact hp_ne (by dsimp only [αBadP]; simp [hge])
          rcases hlam_ne with hL | hR
          · have hle := hgateOf_mono (hlam_supp (leftIdx p) a hL).2
            have hgl : gateOf (leftIdx p) = eG₄ p := by
              dsimp only [gateOf, leftIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
            rw [hgl] at hle; omega
          · have hle := hgateOf_mono (hlam_supp (rightIdx p) a hR).2
            have hgr : gateOf (rightIdx p) = eG₄ p := by
              dsimp only [gateOf, rightIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
            rw [hgr] at hle; omega
        have helim_J : ∀ a : J, ∃ (ca : ZMod 2) (βa : Fin (N + m) → ZMod 2),
            (∀ j : Fin (N + m), βa j ≠ 0 → j.1 < idx ∧ IsDegLe 3 (P.wireZ2 j)) ∧
            ∀ x : W₁, eta a.1 * opOf a.1 x.1 = ca + ∑ j : Fin (N + m), βa j * P.wireZ2 j x.1 := by
          intro a
          by_cases heta0 : eta a.1 = 0
          · refine ⟨0, 0, fun _ h => absurd rfl h, fun _ => by simp [heta0]⟩
          · have hlt : N + (gateOf a.1).1 < idx := heta_lt a.1 a.2 heta0
            let g := gateOf a.1
            let La : MCAffine (N + g.1) :=
              if a.1.1 % 2 = 0 then L₁ g.1 g.isLt else L₂ g.1 g.isLt
            let αa : Fin (N + m) → ZMod 2 := fun j =>
              if h : j.1 < N + g.1 then boolToZ2 (La.mask ⟨j.1, h⟩) else 0
            have hop_eq : ∀ x : Fin N → ZMod 2,
                opOf a.1 x = boolToZ2 La.const + ∑ j : Fin (N + m), αa j * P.wireZ2 j x := by
              intro x
              have hsum_eq : ∑ j : Fin (N + m), αa j * P.wireZ2 j x =
                  ∑ j : Fin (N + g.1), boolToZ2 (La.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x := by
                calc ∑ j : Fin (N + m), αa j * P.wireZ2 j x
                    = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g.1),
                        αa j * P.wireZ2 j x := by
                      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                      simp [αa, hj]
                  _ = ∑ j : Fin (N + g.1), boolToZ2 (La.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x := by
                      refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
                      · intro _ _; exact Finset.mem_univ _
                      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                      · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                      · intro j hj; have hltj := (Finset.mem_filter.mp hj).2; simp [αa, hltj]
              rw [hsum_eq]
              dsimp only [opOf, La, uOp, vOp, g]
              split_ifs <;> rfl
            have hdeg3_a : IsDegLe 3 (fun z : Vstar =>
                boolToZ2 La.const + ∑ j : Fin (N + m), αa j * P.wireZ2 j z.1) := by
              have hfun : (fun z : Vstar => boolToZ2 La.const + ∑ j : Fin (N + m), αa j * P.wireZ2 j z.1) =
                  fun z : Vstar => opOf a.1 z.1 := funext fun z => (hop_eq z.1).symm
              rw [hfun]
              exact isDegLe_mono (by omega) (isDegLe_comp_linear Vstar.subtype (hopOf_deg2 a.1))
            have hsupp_a : ∀ j : Fin (N + m), αa j ≠ 0 → j.1 < N + g.1 := fun j hj => by
              by_contra hge; exact hj (by dsimp only [αa]; simp [hge])
            obtain ⟨ca', βa', hβa'_supp, hβa'_eq⟩ :=
              ih (N + g.1) hlt (by omega) (boolToZ2 La.const) αa hsupp_a hdeg3_a
            refine ⟨eta a.1 * ca', fun j => eta a.1 * βa' j, fun j hj => ?_, fun x => ?_⟩
            · have hne : βa' j ≠ 0 := fun h0 => hj (by dsimp only; rw [h0, mul_zero])
              have ⟨h1, h2⟩ := hβa'_supp j hne
              exact ⟨by omega, h2⟩
            · rw [hop_eq x.1, hβa'_eq x, mul_add, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        choose ca βa hβa_supp hβa_eq using helim_J
        refine ⟨c₀ + c_bad + ∑ a : J, ca a,
          fun j => αGood j + ∑ a : J, βa a j, ?_, fun x => ?_⟩
        · intro j hj
          by_cases h1 : αGood j ≠ 0
          · dsimp only [αGood] at h1
            split_ifs at h1 with h3
            · exact ⟨hα_supp j h1, h3⟩
            · exact absurd rfl h1
          · push Not at h1
            have hex : ∃ a : J, βa a j ≠ 0 := by
              by_contra hall; push Not at hall
              apply hj; dsimp only; rw [h1, zero_add]; exact Finset.sum_eq_zero fun a _ => hall a
            obtain ⟨a, ha⟩ := hex
            exact hβa_supp a j ha
        · rw [hsplit_sum x.1, hbad_W₁ x]
          have hsum_J : ∑ a ∈ J, eta a * opOf a x.1 =
              (∑ a : J, ca a) + ∑ j : Fin (N + m), (∑ a : J, βa a j) * P.wireZ2 j x.1 := by
            rw [← Finset.sum_coe_sort J]
            simp_rw [hβa_eq _ x, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
          rw [hsum_J]
          simp_rw [add_mul, Finset.sum_add_distrib]
          ring
  -- Step 8: Build the pure degree-3 program `P'` on `W₁` via `build_deg3_program_from_elim`.
  obtain ⟨P', hP'_deg3, hP'_dim, hP'_elim⟩ :=
    build_deg3_program_from_elim P L₁ L₂ hgate hdeg3_ops Vstar W₁ hchron_elim
  exact ⟨W₁, P', hW₁_codim, hP'_deg3, hP'_dim, hP'_elim⟩

private lemma track35_unstructured_deg4_mm_peeling_of_le {n t₄ h : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄)
    (hh : degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄ ≤ h) :
    f2MMTensorRank (n - Nat.sqrt h) ≤ 3150 * C.mcSize := by
  let N := n * n + n * n
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, hP'_dim, helim⟩ :=
    unstructured_deg4_collapse_to_deg3_subspace C.program h22 hcnt
  obtain ⟨W₂, hW₂_le, hW₂_codim, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₁) W₁ rfl hP'_deg3
  have hW₂_tot_codim : N - finrank (ZMod 2) W₂ ≤ h := by
    have h1 : finrank (ZMod 2) W₁ ≤ N := by
      have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le
    omega
  refine separable_polarForm_outputs_on_subspace_tensor_rank_le W₂ hW₂_tot_codim G H ?_
  intro i j
  -- Every output `(A * B) i j` is a global quadratic (`IsDegLe 2`, hence `IsDegLe 3`).
  have hout_eq : ∀ x : Fin N → ZMod 2,
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (N + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [← h1]
    have h2 := congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)
    rw [← h2]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
    rfl
  have hout_deg3 : IsDegLe 3 (fun x : Fin N → ZMod 2 =>
      boolToZ2 (C.outputs (matIdx i j)).const +
        ∑ w : Fin (N + C.mcSize),
          boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x) := by
    have hfn : (fun x : Fin N → ZMod 2 => boolToZ2 (C.outputs (matIdx i j)).const +
        ∑ w : Fin (N + C.mcSize),
          boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x) =
        fun x : Fin N → ZMod 2 => ∑ k : Fin n,
          (((packMatPair n).symm x).1 i k) * (((packMatPair n).symm x).2 k j) :=
      funext fun x => by rw [← hout_eq x, Matrix.mul_apply]
    rw [hfn]
    refine isDegLe_mono (by omega : 2 ≤ 3) (isDegLe_sum Finset.univ _ fun k _ => ?_)
    let LA : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ((packMatPair n).symm x).1 i k
        map_add' := fun x₁ x₂ => by rw [map_add]; rfl
        map_smul' := fun c x => by rw [map_smul]; rfl }
    let LB : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ((packMatPair n).symm x).2 k j
        map_add' := fun x₁ x₂ => by rw [map_add]; rfl
        map_smul' := fun c x => by rw [map_smul]; rfl }
    exact isDegLe_mul (isDegLe_linear 1 (le_refl 1) LA) (isDegLe_linear 1 (le_refl 1) LB)
  obtain ⟨c', β, hβ_W₁⟩ := helim _ _ hout_deg3
  choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w : Fin (N + C.mcSize), β w * wcoeff w r, fun x y => ?_⟩
  have hfun_W₂ : (fun z : W₂ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) =
      (fun _ : W₂ => c') + (fun z : W₂ => ∑ w : Fin (N + C.mcSize), β w * P'.wireZ2 w z.1) := by
    funext z
    rw [hout_eq z.1]
    exact hβ_W₁ ⟨z.1, hW₂_le z.2⟩
  rw [hfun_W₂, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w : Fin (N + C.mcSize), polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w : Fin (N + C.mcSize), β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) := by
        refine Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = ∑ r : Fin (3150 * C.mcSize), (∑ w : Fin (N + C.mcSize), β w * wcoeff w r) * (G r x * H r y) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm

/-- **`[HEADLINE BREAKTHROUGH (B2.4 — IMPROVED UPPER BOUND, GATE-COUNT VARIANT)]`:**
For EVERY `n, t₄ : ℕ` and EVERY `MCCircuit` `C` computing `f2MM n` satisfying
`IsDeg3OrUnstructured22Program C.program` and `deg4GateCount C.program ≤ t₄` (ZERO symplectic-rank cap!):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + 2 t_4^2 + 3 t_4}\rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$
Note `2 t₄² + 3 t₄` is an improved upper bound over `4 t₄² + 2 t₄` (not a proved optimal codimension;
e.g. at `t₄ = 1`, `0` cuts suffice vs `5`), and `d₂ = degQuotDim C.program 2` counts all wires mod `deg ≤ 2`. -/
theorem track35_unstructured_deg4_mm_peeling_tight {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤
      3150 * C.mcSize :=
  track35_unstructured_deg4_mm_peeling_of_le C hcomp h22 hcnt (le_refl _)

/-- **`[HEADLINE COROLLARY (B2.4 — BLUEPRINT B EXACT FORMULA)]`:**
Because `2 * t₄ ^ 2 + 3 * t₄ ≤ 4 * t₄ ^ 2 + 2 * t₄` holds for EVERY `t₄ : ℕ`, we immediately
obtain Blueprint B's exact `4 * t₄² + 2 * t₄` bound as well! -/
theorem track35_unstructured_deg4_mm_peeling {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 4 * t₄ ^ 2 + 2 * t₄)) ≤
      3150 * C.mcSize :=
  track35_unstructured_deg4_mm_peeling_of_le C hcomp h22 hcnt (by
    rcases t₄ with _ | t
    · simp
    · nlinarith)

/-- **`[LINEAR-SCALE COROLLARY — EXACT SUFFICIENT CONDITION d₂ + 2 t₄² + 3 t₄ ≤ (1 - ε) n²]`:**
For ANY `num < den`, whenever `den * (d₂ + 2 * t₄² + 3 * t₄) ≤ num * n²` (where `d₂ = degQuotDim C.program 2`
counts all wires mod `deg ≤ 2`, including quartic classes), we obtain an unconditional linear-scale extraction
`c ≥ ((den - num) * n) / (2 * den)` with `f2MMTensorRank c ≤ 3150 * C.mcSize`! -/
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
  ⟨sub_sqrt_ge_half_gap (by omega) hnum hbound,
   track35_unstructured_deg4_mm_peeling_tight C hcomp h22 hcnt⟩

end UnstructuredDeg4MM

/-! ## Section 4: Degree-4 Gate Anatomy, 4-Term Fourier Identity, & Exact `4r² + 8r + 2` `polarForm` Wall (`B2.1`) -/

section Degree4GateAnatomy

/-! ### 4.1 Exact 4-Term Fourier Identity for `(-1)^{q₁ · q₂}` -/

/-- Exact integer 4-term Fourier identity for a product of two bits over `𝔽₂`:
`2 · (-1)^{a · b} = 1 + (-1)^a + (-1)^b - (-1)^{a + b}`. -/
lemma fourier_quad_prod_four_term_int (a b : ZMod 2) :
    2 * z2Sign (a * b) = 1 + z2Sign a + z2Sign b - z2Sign (a + b) := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Exact 4-term Fourier identity over ANY field `F` of characteristic `≠ 2` (covers `ℚ`, `ℝ`, `ℂ`):
`(-1)^{a · b} = ½ (1 + (-1)^a + (-1)^b - (-1)^{a + b})`. -/
theorem fourier_quad_prod_four_term_field {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : ZMod 2) :
    (if a * b = 0 then (1 : F) else -1) =
      (1 / 2 : F) * (1 + (if a = 0 then (1 : F) else -1) +
        (if b = 0 then (1 : F) else -1) - (if a + b = 0 then (1 : F) else -1)) := by
  fin_cases a <;> fin_cases b
  · change (1 : F) = (1 / 2 : F) * (1 + 1 + 1 - 1); field_simp [h2]; ring
  · change (1 : F) = (1 / 2 : F) * (1 + 1 + -1 - -1); field_simp [h2]; ring
  · change (1 : F) = (1 / 2 : F) * (1 + -1 + 1 - -1); field_simp [h2]; ring
  · change (-1 : F) = (1 / 2 : F) * (1 + -1 + -1 - 1); field_simp [h2]; ring

/-- Exact 4-term Walsh correlation sum identity against ANY Boolean test function `h : E → 𝔽₂`:
`2 · ∑_x (-1)^{q₁(x) q₂(x) + h(x)} = ∑_x (-1)^{h(x)} + ∑_x (-1)^{q₁(x)+h(x)} + ∑_x (-1)^{q₂(x)+h(x)} - ∑_x (-1)^{q₁(x)+q₂(x)+h(x)}`. -/
theorem walsh_quad_prod_four_term_sum {E : Type*} [Fintype E] (q₁ q₂ h : E → ZMod 2) :
    2 * (∑ x : E, z2Sign (q₁ x * q₂ x + h x)) =
      (∑ x : E, z2Sign (h x)) + (∑ x : E, z2Sign (q₁ x + h x)) +
      (∑ x : E, z2Sign (q₂ x + h x)) - (∑ x : E, z2Sign (q₁ x + q₂ x + h x)) := by
  rw [Finset.mul_sum]
  calc ∑ x : E, 2 * z2Sign (q₁ x * q₂ x + h x)
      = ∑ x : E, (z2Sign (h x) + z2Sign (q₁ x + h x) + z2Sign (q₂ x + h x) -
          z2Sign (q₁ x + q₂ x + h x)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 := fourier_quad_prod_four_term_int (q₁ x) (q₂ x)
        simp only [z2Sign_add]
        calc 2 * (z2Sign (q₁ x * q₂ x) * z2Sign (h x))
            = (2 * z2Sign (q₁ x * q₂ x)) * z2Sign (h x) := by ring
          _ = (1 + z2Sign (q₁ x) + z2Sign (q₂ x) - z2Sign (q₁ x) * z2Sign (q₂ x)) * z2Sign (h x) := by
              rw [h1, z2Sign_add]
          _ = z2Sign (h x) + z2Sign (q₁ x) * z2Sign (h x) + z2Sign (q₂ x) * z2Sign (h x) -
              z2Sign (q₁ x) * z2Sign (q₂ x) * z2Sign (h x) := by ring
    _ = (∑ x : E, z2Sign (h x)) + (∑ x : E, z2Sign (q₁ x + h x)) +
        (∑ x : E, z2Sign (q₂ x + h x)) - (∑ x : E, z2Sign (q₁ x + q₂ x + h x)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-! ### 4.2 Exact Weight & Bias of `disjointBentQuartic r` (`4r` Variables) -/

/-- Canonical symplectic bent quadratic `∑_{i < r} u_{2i} · u_{2i+1}` on `𝔽₂^{2r}`. -/
def sympQuad (r : ℕ) (u : Fin (2 * r) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin r, u ⟨2 * i.val, by omega⟩ * u ⟨2 * i.val + 1, by omega⟩

/-- Product of two disjoint canonical symplectic bent quadratics `q₁ · q₂` on `𝔽₂^{4r}` (matching Blueprint B). -/
def disjointBentQuartic (r : ℕ) (x : Fin (4 * r) → ZMod 2) : ZMod 2 :=
  (∑ i : Fin r, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩) *
  (∑ i : Fin r, x ⟨2 * r + 2 * i.val, by omega⟩ * x ⟨2 * r + 2 * i.val + 1, by omega⟩)

/-- Separable `𝔽₂`-rank `≤ R` for a two-argument binary function `P : E → E → 𝔽₂`. -/
def HasSeparableF2RankLe {E : Type*} (P : E → E → ZMod 2) (R : ℕ) : Prop :=
  ∃ (G H : Fin R → E → ZMod 2), ∀ x y, P x y = ∑ t : Fin R, G t x * H t y

/-- Exact Walsh sum of the bent symplectic quadratic: `walshZ2 (sympQuad r) = 2 ^ r`. -/
lemma walshZ2_sympQuad (r : ℕ) : walshZ2 (sympQuad r) = (2 : ℤ) ^ r := by
  induction r with
  | zero =>
      unfold walshZ2 sympQuad
      have h0 : ∀ u : Fin (2 * 0) → ZMod 2,
          z2Sign (∑ i : Fin 0, u ⟨2 * i.1, by omega⟩ * u ⟨2 * i.1 + 1, by omega⟩) = 1 :=
        fun _ => rfl
      simp_rw [h0]
      rw [Finset.sum_const, Finset.card_univ, card_fin_fun_zmod2]
      rfl
  | succ r ih =>
      let e : (Fin (2 * (r + 1)) → ZMod 2) ≃ (Fin (2 * r) → ZMod 2) × (ZMod 2 × ZMod 2) :=
        { toFun := fun u =>
            (fun j => u ⟨j.1, by have := j.isLt; omega⟩, (u ⟨2 * r, by omega⟩, u ⟨2 * r + 1, by omega⟩))
          invFun := fun p j =>
            if h : j.1 < 2 * r then p.1 ⟨j.1, h⟩
            else if j.1 = 2 * r then p.2.1 else p.2.2
          left_inv := fun u => by
            funext j; dsimp only
            split_ifs with h1 h2
            · rfl
            · congr 1; exact Fin.ext h2.symm
            · congr 1; exact Fin.ext (by dsimp only; have := j.isLt; omega)
          right_inv := fun ⟨v, a, b⟩ => by
            apply Prod.ext
            · funext j; simp [j.isLt]
            · apply Prod.ext
              · simp
              · simp }
      have hsplit : ∀ u : Fin (2 * (r + 1)) → ZMod 2,
          sympQuad (r + 1) u = sympQuad r (e u).1 + (e u).2.1 * (e u).2.2 := fun u => by
        unfold sympQuad
        rw [Fin.sum_univ_castSucc]
        rfl
      unfold walshZ2
      simp_rw [hsplit, z2Sign_add]
      rw [Equiv.sum_comp e (fun p => z2Sign (sympQuad r p.1) * z2Sign (p.2.1 * p.2.2)),
        Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hpair : ∑ p : ZMod 2 × ZMod 2, z2Sign (p.1 * p.2) = 2 := by decide
      simp_rw [hpair, ← Finset.sum_mul]
      change walshZ2 (sympQuad r) * 2 = (2 : ℤ) ^ (r + 1)
      rw [ih, pow_succ]

/-- Exact Hamming weight of `sympQuad r`: `2 * wtZ2 (sympQuad r) + 2 ^ r = 2 ^ (2 * r)`. -/
theorem sympQuad_wt_exact (r : ℕ) :
    2 * wtZ2 (sympQuad r) + 2 ^ r = 2 ^ (2 * r) := by
  have h1 := walshZ2_eq_card_sub_two_wt (sympQuad r)
  rw [walshZ2_sympQuad, card_fin_fun_zmod2] at h1
  have hz : ((2 * wtZ2 (sympQuad r) + 2 ^ r : ℕ) : ℤ) = ((2 ^ (2 * r) : ℕ) : ℤ) := by
    push_cast at h1 ⊢; linarith
  exact Int.ofNat.inj hz

/-- Split equivalence `(Fin (4 * r) → ZMod 2) ≃ (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2)`. -/
def split4rEquiv (r : ℕ) :
    (Fin (4 * r) → ZMod 2) ≃ (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) where
  toFun x := (fun j => x ⟨j.1, by have := j.isLt; omega⟩, fun k => x ⟨2 * r + k.1, by have := k.isLt; omega⟩)
  invFun p j := if h : j.1 < 2 * r then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - 2 * r, by have := j.isLt; omega⟩
  left_inv x := by
    funext j; dsimp only
    split_ifs with h
    · rfl
    · congr 1; exact Fin.ext (by dsimp only; have := j.isLt; omega)
  right_inv p := by
    apply Prod.ext
    · funext j; simp [j.isLt]
    · funext k
      have hnot : ¬ 2 * r + k.1 < 2 * r := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

lemma disjointBentQuartic_eq_prod (r : ℕ) (x : Fin (4 * r) → ZMod 2) :
    disjointBentQuartic r x = sympQuad r (split4rEquiv r x).1 * sympQuad r (split4rEquiv r x).2 := by
  unfold disjointBentQuartic sympQuad split4rEquiv; rfl

/-- Exact Hamming weight of `disjointBentQuartic r`: `wt(q₁ q₂) = wt(q₁) · wt(q₂)`. -/
theorem disjointBentQuartic_wt_eq_sq (r : ℕ) :
    wtZ2 (disjointBentQuartic r) = wtZ2 (sympQuad r) * wtZ2 (sympQuad r) := by
  unfold wtZ2
  have hcard : (Finset.univ.filter fun x : Fin (4 * r) → ZMod 2 => disjointBentQuartic r x = 1).card =
      ((Finset.univ.filter fun u : Fin (2 * r) → ZMod 2 => sympQuad r u = 1) ×ˢ
       (Finset.univ.filter fun v : Fin (2 * r) → ZMod 2 => sympQuad r v = 1)).card := by
    refine Finset.card_bij (fun x _ => split4rEquiv r x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, disjointBentQuartic_eq_prod] at hx
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_eq_zero_or_one (sympQuad r (split4rEquiv r x).1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (sympQuad r (split4rEquiv r x).2) with h2 | h2
      · rw [h1, h2] at hx; exact absurd hx (by decide)
      · rw [h1, h2] at hx; exact absurd hx (by decide)
      · rw [h1, h2] at hx; exact absurd hx (by decide)
      · exact ⟨h1, h2⟩
    · intro x₁ _ x₂ _ h; exact (split4rEquiv r).injective h
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(split4rEquiv r).symm p, ?_, (split4rEquiv r).apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, disjointBentQuartic_eq_prod,
        Equiv.apply_symm_apply, hp.1, hp.2, mul_one]
  rw [hcard, Finset.card_product]

/-- Exact closed-form Hamming weight: `4 * wt(disjointBentQuartic r) = (2^(2r) - 2^r)^2`. -/
theorem disjointBentQuartic_wt_exact (r : ℕ) :
    4 * wtZ2 (disjointBentQuartic r) = (2 ^ (2 * r) - 2 ^ r) ^ 2 := by
  have h1 := sympQuad_wt_exact r
  rw [disjointBentQuartic_wt_eq_sq]
  have hsub : 2 ^ (2 * r) - 2 ^ r = 2 * wtZ2 (sympQuad r) := by omega
  rw [hsub]; ring

/-- Falsification of naive `RM(4)` quarter-weight dichotomy: for ALL `r ≥ 1`,
`4 * wt(disjointBentQuartic r) < 2^(4r)` (strictly below quarter weight!). -/
theorem disjointBentQuartic_strict_quarter_weight (r : ℕ) (hr : 1 ≤ r) :
    4 * wtZ2 (disjointBentQuartic r) < 2 ^ (4 * r) := by
  rw [disjointBentQuartic_wt_exact]
  have hlt : 2 ^ (2 * r) - 2 ^ r < 2 ^ (2 * r) := by
    have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    have hle : 2 ^ r ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsq : (2 ^ (2 * r) - 2 ^ r) ^ 2 < (2 ^ (2 * r)) ^ 2 :=
    Nat.pow_lt_pow_left hlt (by omega)
  have h4r : (2 ^ (2 * r)) ^ 2 = 2 ^ (4 * r) := by
    rw [← pow_mul]; congr 1; ring
  omega

/-- Exact integer bias identity sealing why naive rank-vs-bias fails (`bias > 1/2`):
`2 · walshZ2(disjointBentQuartic r) = 2^(4r) + 2 · 2^(3r) - 2^(2r) > 2^(4r)`. -/
theorem disjointBentQuartic_bias_exact_int (r : ℕ) (hr : 1 ≤ r) :
    2 * walshZ2 (disjointBentQuartic r) = (2 : ℤ) ^ (4 * r) + 2 * (2 : ℤ) ^ (3 * r) - (2 : ℤ) ^ (2 * r) ∧
    (2 : ℤ) ^ (4 * r) < 2 * walshZ2 (disjointBentQuartic r) := by
  have hw := walshZ2_eq_card_sub_two_wt (disjointBentQuartic r)
  rw [card_fin_fun_zmod2] at hw
  have hw_z : walshZ2 (disjointBentQuartic r) = (2 : ℤ) ^ (4 * r) - 2 * (wtZ2 (disjointBentQuartic r) : ℤ) := by
    simpa using hw
  have hwt := disjointBentQuartic_wt_exact r
  have hle : 2 ^ r ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
  have hwt_z : (4 : ℤ) * (wtZ2 (disjointBentQuartic r) : ℤ) =
      ((2 : ℤ) ^ (2 * r) - (2 : ℤ) ^ r) ^ 2 := by
    have := congrArg (Nat.cast (R := ℤ)) hwt
    push_cast [Nat.cast_sub hle] at this
    exact this
  have hpow4 : ((2 : ℤ) ^ (2 * r)) ^ 2 = (2 : ℤ) ^ (4 * r) := by
    rw [← pow_mul]; congr 1; ring
  have hpow3 : (2 : ℤ) ^ (2 * r) * (2 : ℤ) ^ r = (2 : ℤ) ^ (3 * r) := by
    rw [← pow_add]; congr 1; ring
  have hpow2 : ((2 : ℤ) ^ r) ^ 2 = (2 : ℤ) ^ (2 * r) := by
    rw [← pow_mul]; congr 1; ring
  have heq : 2 * walshZ2 (disjointBentQuartic r) =
      (2 : ℤ) ^ (4 * r) + 2 * (2 : ℤ) ^ (3 * r) - (2 : ℤ) ^ (2 * r) := by
    calc 2 * walshZ2 (disjointBentQuartic r)
        = 2 * (2 : ℤ) ^ (4 * r) - 4 * (wtZ2 (disjointBentQuartic r) : ℤ) := by linarith [hw_z]
      _ = 2 * (2 : ℤ) ^ (4 * r) - ((2 : ℤ) ^ (2 * r) - (2 : ℤ) ^ r) ^ 2 := by rw [hwt_z]
      _ = 2 * (2 : ℤ) ^ (4 * r) - (((2 : ℤ) ^ (2 * r)) ^ 2 - 2 * ((2 : ℤ) ^ (2 * r) * (2 : ℤ) ^ r) + ((2 : ℤ) ^ r) ^ 2) := by ring
      _ = (2 : ℤ) ^ (4 * r) + 2 * (2 : ℤ) ^ (3 * r) - (2 : ℤ) ^ (2 * r) := by
          rw [hpow4, hpow3, hpow2]; ring
  refine ⟨heq, ?_⟩
  have hlt : (2 : ℤ) ^ (2 * r) < (2 : ℤ) ^ (3 * r) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (3 * r) := by positivity
  linarith

/-! ### 4.3 Exact `4r² + 8r + 2` Separable `𝔽₂`-Rank of `polarForm (disjointBentQuartic r)` -/

/-- General exact separable-rank lower bound: if `P(x, y) = ∑_{t : Fin R} G t x * H t y`
where BOTH `{G t}` and `{H t}` are linearly independent over `𝔽₂`, then ANY separable
decomposition of `P` requires at least `R` terms! -/
theorem separable_rank_ge_of_linearIndependent {E : Type*} [Fintype E] {R R' : ℕ}
    {P : E → E → ZMod 2} (G H : Fin R → E → ZMod 2)
    (hP : ∀ x y, P x y = ∑ t : Fin R, G t x * H t y)
    (hG : LinearIndependent (ZMod 2) G)
    (hH : LinearIndependent (ZMod 2) H)
    (hR' : HasSeparableF2RankLe P R') :
    R ≤ R' := by
  classical
  obtain ⟨A, B, hAB⟩ := hR'
  -- Build evaluation functionals `β t : (E → ZMod 2) →ₗ ZMod 2` sending `μ ↦ ∑ y, μ y * H t y`.
  let β : Fin R → ((E → ZMod 2) →ₗ[ZMod 2] ZMod 2) := fun t =>
    { toFun := fun μ => ∑ y : E, μ y * H t y
      map_add' := fun μ₁ μ₂ => by simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c μ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring }
  have hβ_li : LinearIndependent (ZMod 2) β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hH0 : ∑ t : Fin R, c t • H t = 0 := by
      funext y
      have h := LinearMap.congr_fun hc (Pi.single y 1)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h
      have hsing : ∀ t : Fin R, β t (Pi.single y 1) = H t y := fun t => by
        change ∑ z : E, (Pi.single y (1 : ZMod 2) : E → ZMod 2) z * H t z = H t y
        rw [Finset.sum_eq_single y]
        · simp
        · intro z _ hzy; simp [Pi.single_eq_of_ne hzy]
        · intro hm; exact absurd (Finset.mem_univ y) hm
      simp_rw [hsing] at h
      simpa [Finset.sum_apply] using h
    exact (Fintype.linearIndependent_iff.mp hH) c hH0
  -- Every `G t₀` lies in `V_A := span (range A)` by contracting `P` with the dual vector `μ` to `β t₀`.
  let VA : Submodule (ZMod 2) (E → ZMod 2) := Submodule.span (ZMod 2) (Set.range A)
  have hG_mem : ∀ t₀ : Fin R, G t₀ ∈ VA := by
    intro t₀
    obtain ⟨μ, hμ1, hμ0⟩ := exists_dual_vector_of_linearIndependent β hβ_li t₀
    dsimp only [VA]
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun s => ∑ y : E, μ y * B s y, funext fun x => ?_⟩
    have hsum_eq : ∑ y : E, μ y * P x y = ∑ y : E, μ y * ∑ s : Fin R', A s x * B s y :=
      Finset.sum_congr rfl fun y _ => by rw [hAB x y]
    have hLHS : ∑ y : E, μ y * P x y = G t₀ x := by
      calc ∑ y : E, μ y * P x y
          = ∑ y : E, μ y * ∑ t : Fin R, G t x * H t y :=
            Finset.sum_congr rfl fun y _ => by rw [hP x y]
        _ = ∑ t : Fin R, G t x * β t μ := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            change ∑ y : E, μ y * (G t x * H t y) = G t x * ∑ y : E, μ y * H t y
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
        _ = G t₀ x := by
            rw [Finset.sum_eq_single t₀]
            · rw [hμ1, mul_one]
            · intro t _ htt; rw [hμ0 t htt, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ t₀) hm
    have hRHS : ∑ y : E, μ y * ∑ s : Fin R', A s x * B s y =
        (∑ s : Fin R', (∑ y : E, μ y * B s y) • A s) x := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    exact (hRHS.symm.trans (hsum_eq.symm.trans hLHS))
  -- Compare dimensions: `R ≤ finrank (span (range G)) ≤ finrank VA ≤ R'`.
  let VG : Submodule (ZMod 2) (E → ZMod 2) := Submodule.span (ZMod 2) (Set.range G)
  have hVG_le : VG ≤ VA := Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact hG_mem t)
  have hVG_dim : finrank (ZMod 2) VG = R := by
    let ψG : (Fin R → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
      { toFun := fun c => ∑ t : Fin R, c t • G t
        map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun k _ => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hrg : LinearMap.range ψG = VG := by
      ext f; simp only [LinearMap.mem_range, VG, Submodule.mem_span_range_iff_exists_fun]; rfl
    have hker : LinearMap.ker ψG = ⊥ := by
      rw [eq_bot_iff]; intro c hc
      rw [Submodule.mem_bot]
      exact funext ((Fintype.linearIndependent_iff.mp hG) c hc)
    have hrn := LinearMap.finrank_range_add_finrank_ker ψG
    rw [hrg, hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
    exact hrn
  have hVA_dim : finrank (ZMod 2) VA ≤ R' := by
    let ψA : (Fin R' → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
      { toFun := fun c => ∑ s : Fin R', c s • A s
        map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun k _ => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hrg : LinearMap.range ψA = VA := by
      ext f; simp only [LinearMap.mem_range, VA, Submodule.mem_span_range_iff_exists_fun]; rfl
    have hrn := LinearMap.finrank_range_add_finrank_ker ψA
    rw [hrg, Module.finrank_fin_fun] at hrn
    omega
  have hmono := Submodule.finrank_mono hVG_le
  omega

/-- Symplectic partner involution on `Fin (2 * r)`: swaps `2i ↔ 2i + 1`. -/
def sympFlip (r : ℕ) (j : Fin (2 * r)) : Fin (2 * r) :=
  if h : j.1 % 2 = 0 then ⟨j.1 + 1, by have := j.isLt; omega⟩ else ⟨j.1 - 1, by have := j.isLt; omega⟩

lemma sympFlip_invol (r : ℕ) (j : Fin (2 * r)) : sympFlip r (sympFlip r j) = j := by
  unfold sympFlip
  split_ifs with h1 h2 h3
  · dsimp only at h2; omega
  · exact Fin.ext (by dsimp only; omega)
  · exact Fin.ext (by dsimp only; omega)
  · dsimp only at h3; omega

lemma sympFlip_even (r : ℕ) (i : Fin r) :
    sympFlip r ⟨2 * i.1, by omega⟩ = ⟨2 * i.1 + 1, by omega⟩ := by
  unfold sympFlip; apply Fin.ext; dsimp only; split_ifs with h
  · rfl
  · omega

lemma sympFlip_odd (r : ℕ) (i : Fin r) :
    sympFlip r ⟨2 * i.1 + 1, by omega⟩ = ⟨2 * i.1, by omega⟩ := by
  unfold sympFlip; apply Fin.ext; dsimp only; split_ifs with h
  · omega
  · dsimp only; omega

/-- Exact `polarForm` expansion of `sympQuad r`:
`polarForm (sympQuad r) u v = ∑ j : Fin (2 * r), u j * v (sympFlip r j)`. -/
lemma polarForm_sympQuad_eq_sum (r : ℕ) (u v : Fin (2 * r) → ZMod 2) :
    polarForm (sympQuad r) u v = ∑ j : Fin (2 * r), u j * v (sympFlip r j) := by
  have h0 : sympQuad r 0 = 0 := Finset.sum_eq_zero fun _ _ => by simp
  have hpf : polarForm (sympQuad r) u v =
      ∑ i : Fin r, (u ⟨2 * i.1, by omega⟩ * v ⟨2 * i.1 + 1, by omega⟩ +
        u ⟨2 * i.1 + 1, by omega⟩ * v ⟨2 * i.1, by omega⟩) := by
    unfold polarForm
    rw [h0, add_zero]
    unfold sympQuad
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    set a := u ⟨2 * i.1, by omega⟩
    set b := u ⟨2 * i.1 + 1, by omega⟩
    set c := v ⟨2 * i.1, by omega⟩
    set d := v ⟨2 * i.1 + 1, by omega⟩
    calc (a + c) * (b + d) + a * b + c * d
        = (a * b + a * b) + (c * d + c * d) + (a * d + b * c) := by ring
      _ = a * d + b * c := by rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]
  rw [hpf]
  -- Pair `j = 2i` and `j = 2i + 1` in `∑ j : Fin (2 * r)`.
  let e2 : Fin r × Fin 2 ≃ Fin (2 * r) :=
    { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun j => (⟨j.1 / 2, by have := j.isLt; omega⟩, ⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨i, b⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> have := b.isLt <;> omega
      right_inv := fun j => Fin.ext (by dsimp only; omega) }
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  have he0 : e2 (i, 0) = ⟨2 * i.1, by omega⟩ := Fin.ext (by change 2 * i.1 + 0 = 2 * i.1; omega)
  have he1 : e2 (i, 1) = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by change 2 * i.1 + 1 = 2 * i.1 + 1; rfl)
  rw [he0, he1, sympFlip_even, sympFlip_odd]

/-- The 7-block index type for the exact `4r² + 8r + 2` separable decomposition of
`polarForm (disjointBentQuartic r)`. -/
abbrev QuarticPolarIdx (r : ℕ) : Type :=
  Unit ⊕ Unit ⊕ Fin (2 * r) ⊕ Fin (2 * r) ⊕ Fin (2 * r) ⊕ Fin (2 * r) ⊕ (Fin (2 * r) × Fin (2 * r))

lemma card_quarticPolarIdx (r : ℕ) :
    Fintype.card (QuarticPolarIdx r) = 4 * r ^ 2 + 8 * r + 2 := by
  unfold QuarticPolarIdx
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Left separable factors `G_t(x₁, x₂)` of `polarForm (disjointBentQuartic r)`. -/
def quarticPolarG (r : ℕ) : QuarticPolarIdx r → (Fin (4 * r) → ZMod 2) → ZMod 2
  | Sum.inl (), x => sympQuad r (split4rEquiv r x).1
  | Sum.inr (Sum.inl ()), x => sympQuad r (split4rEquiv r x).2
  | Sum.inr (Sum.inr (Sum.inl k)), x => sympQuad r (split4rEquiv r x).1 * (split4rEquiv r x).2 k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))), x => sympQuad r (split4rEquiv r x).2 * (split4rEquiv r x).1 j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))), x => (split4rEquiv r x).1 j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))), x => (split4rEquiv r x).2 k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k)))))), x =>
      (split4rEquiv r x).1 j * (split4rEquiv r x).2 k

/-- Right separable factors `H_t(y₁, y₂)` of `polarForm (disjointBentQuartic r)`. -/
def quarticPolarH (r : ℕ) : QuarticPolarIdx r → (Fin (4 * r) → ZMod 2) → ZMod 2
  | Sum.inl (), y => sympQuad r (split4rEquiv r y).2
  | Sum.inr (Sum.inl ()), y => sympQuad r (split4rEquiv r y).1
  | Sum.inr (Sum.inr (Sum.inl k)), y => (split4rEquiv r y).2 (sympFlip r k)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))), y => (split4rEquiv r y).1 (sympFlip r j)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))), y =>
      sympQuad r (split4rEquiv r y).2 * (split4rEquiv r y).1 (sympFlip r j)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))), y =>
      sympQuad r (split4rEquiv r y).1 * (split4rEquiv r y).2 (sympFlip r k)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k)))))), y =>
      (split4rEquiv r y).1 (sympFlip r j) * (split4rEquiv r y).2 (sympFlip r k)

/-- Exact 7-block expansion identity for `polarForm (disjointBentQuartic r)`. -/
lemma polarForm_disjointBentQuartic_eq_sum (r : ℕ) (x y : Fin (4 * r) → ZMod 2) :
    polarForm (disjointBentQuartic r) x y =
      ∑ t : QuarticPolarIdx r, quarticPolarG r t x * quarticPolarH r t y := by
  let x1 := (split4rEquiv r x).1
  let x2 := (split4rEquiv r x).2
  let y1 := (split4rEquiv r y).1
  let y2 := (split4rEquiv r y).2
  have h0q : sympQuad r 0 = 0 := Finset.sum_eq_zero fun _ _ => by simp
  have hadd1 : (split4rEquiv r (x + y)).1 = x1 + y1 := rfl
  have hadd2 : (split4rEquiv r (x + y)).2 = x2 + y2 := rfl
  have hq1_add : sympQuad r (x1 + y1) = sympQuad r x1 + sympQuad r y1 + polarForm (sympQuad r) x1 y1 := by
    unfold polarForm; rw [h0q, add_zero]
    calc sympQuad r (x1 + y1)
        = sympQuad r (x1 + y1) + (sympQuad r x1 + sympQuad r x1) + (sympQuad r y1 + sympQuad r y1) := by
          rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      _ = _ := by ring
  have hq2_add : sympQuad r (x2 + y2) = sympQuad r x2 + sympQuad r y2 + polarForm (sympQuad r) x2 y2 := by
    unfold polarForm; rw [h0q, add_zero]
    calc sympQuad r (x2 + y2)
        = sympQuad r (x2 + y2) + (sympQuad r x2 + sympQuad r x2) + (sympQuad r y2 + sympQuad r y2) := by
          rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      _ = _ := by ring
  have h0f : disjointBentQuartic r 0 = 0 := by
    rw [disjointBentQuartic_eq_prod]; change sympQuad r 0 * sympQuad r 0 = 0; rw [h0q, mul_zero]
  have hLHS : polarForm (disjointBentQuartic r) x y =
      sympQuad r x1 * sympQuad r y2 + sympQuad r x2 * sympQuad r y1 +
      sympQuad r x1 * polarForm (sympQuad r) x2 y2 +
      sympQuad r x2 * polarForm (sympQuad r) x1 y1 +
      polarForm (sympQuad r) x1 y1 * sympQuad r y2 +
      polarForm (sympQuad r) x2 y2 * sympQuad r y1 +
      polarForm (sympQuad r) x1 y1 * polarForm (sympQuad r) x2 y2 := by
    change disjointBentQuartic r (x + y) + disjointBentQuartic r x +
        disjointBentQuartic r y + disjointBentQuartic r 0 = _
    rw [h0f, add_zero, disjointBentQuartic_eq_prod, disjointBentQuartic_eq_prod,
      disjointBentQuartic_eq_prod, hadd1, hadd2, hq1_add, hq2_add]
    change (sympQuad r x1 + sympQuad r y1 + polarForm (sympQuad r) x1 y1) *
        (sympQuad r x2 + sympQuad r y2 + polarForm (sympQuad r) x2 y2) +
      sympQuad r x1 * sympQuad r x2 + sympQuad r y1 * sympQuad r y2 = _
    set q1x := sympQuad r x1; set q1y := sympQuad r y1; set b1 := polarForm (sympQuad r) x1 y1
    set q2x := sympQuad r x2; set q2y := sympQuad r y2; set b2 := polarForm (sympQuad r) x2 y2
    calc (q1x + q1y + b1) * (q2x + q2y + b2) + q1x * q2x + q1y * q2y
        = (q1x * q2x + q1x * q2x) + (q1y * q2y + q1y * q2y) +
          (q1x * q2y + q2x * q1y + q1x * b2 + q2x * b1 + b1 * q2y + b2 * q1y + b1 * b2) := by ring
      _ = q1x * q2y + q2x * q1y + q1x * b2 + q2x * b1 + b1 * q2y + b2 * q1y + b1 * b2 := by
          rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]
  rw [hLHS, polarForm_sympQuad_eq_sum, polarForm_sympQuad_eq_sum]
  -- Expand the 7-way sum over `QuarticPolarIdx r`.
  unfold QuarticPolarIdx
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    quarticPolarG, quarticPolarH]
  change sympQuad r x1 * sympQuad r y2 + sympQuad r x2 * sympQuad r y1 +
      sympQuad r x1 * (∑ k : Fin (2 * r), x2 k * y2 (sympFlip r k)) +
      sympQuad r x2 * (∑ j : Fin (2 * r), x1 j * y1 (sympFlip r j)) +
      (∑ j : Fin (2 * r), x1 j * y1 (sympFlip r j)) * sympQuad r y2 +
      (∑ k : Fin (2 * r), x2 k * y2 (sympFlip r k)) * sympQuad r y1 +
      (∑ j : Fin (2 * r), x1 j * y1 (sympFlip r j)) * (∑ k : Fin (2 * r), x2 k * y2 (sympFlip r k)) =
    sympQuad r x1 * sympQuad r y2 +
    (sympQuad r x2 * sympQuad r y1 +
    ((∑ k : Fin (2 * r), sympQuad r x1 * x2 k * y2 (sympFlip r k)) +
    ((∑ j : Fin (2 * r), sympQuad r x2 * x1 j * y1 (sympFlip r j)) +
    ((∑ j : Fin (2 * r), x1 j * (sympQuad r y2 * y1 (sympFlip r j))) +
    ((∑ k : Fin (2 * r), x2 k * (sympQuad r y1 * y2 (sympFlip r k))) +
    ∑ j : Fin (2 * r), ∑ k : Fin (2 * r), x1 j * x2 k * (y1 (sympFlip r j) * y2 (sympFlip r k)))))))
  have h3 : sympQuad r x1 * (∑ k : Fin (2 * r), x2 k * y2 (sympFlip r k)) =
      ∑ k : Fin (2 * r), sympQuad r x1 * x2 k * y2 (sympFlip r k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have h4 : sympQuad r x2 * (∑ j : Fin (2 * r), x1 j * y1 (sympFlip r j)) =
      ∑ j : Fin (2 * r), sympQuad r x2 * x1 j * y1 (sympFlip r j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have h5 : (∑ j : Fin (2 * r), x1 j * y1 (sympFlip r j)) * sympQuad r y2 =
      ∑ j : Fin (2 * r), x1 j * (sympQuad r y2 * y1 (sympFlip r j)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  have h6 : (∑ k : Fin (2 * r), x2 k * y2 (sympFlip r k)) * sympQuad r y1 =
      ∑ k : Fin (2 * r), x2 k * (sympQuad r y1 * y2 (sympFlip r k)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  have h7 : (∑ j : Fin (2 * r), x1 j * y1 (sympFlip r j)) * (∑ k : Fin (2 * r), x2 k * y2 (sympFlip r k)) =
      ∑ j : Fin (2 * r), ∑ k : Fin (2 * r), x1 j * x2 k * (y1 (sympFlip r j) * y2 (sympFlip r k)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h3, h4, h5, h6, h7]; ring

/-- 7-block sparse-evaluation proof of linear independence of `{quarticPolarG r t}` for all `r ≥ 1`. -/
lemma linearIndependent_quarticPolarG (r : ℕ) (hr : 1 ≤ r) :
    LinearIndependent (ZMod 2) (quarticPolarG r) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Helper: construct input `(u, v)` in `Fin (4 * r) → ZMod 2`.
  let mkPt : (Fin (2 * r) → ZMod 2) → (Fin (2 * r) → ZMod 2) → (Fin (4 * r) → ZMod 2) :=
    fun u v => (split4rEquiv r).symm (u, v)
  have hEval : ∀ u v : Fin (2 * r) → ZMod 2,
      c (Sum.inl ()) * sympQuad r u +
      c (Sum.inr (Sum.inl ())) * sympQuad r v +
      (∑ k : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inl k))) * (sympQuad r u * v k)) +
      (∑ j : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) * (sympQuad r v * u j)) +
      (∑ j : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) * u j) +
      (∑ k : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))) * v k) +
      (∑ j : Fin (2 * r), ∑ k : Fin (2 * r),
        c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k))))))) * (u j * v k)) = 0 := by
    intro u v
    have h0 := congrFun hc (mkPt u v)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    unfold QuarticPolarIdx at h0
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
      quarticPolarG, mkPt, Equiv.apply_symm_apply] at h0
    rw [← h0]; ring
  -- Evaluation values of `sympQuad r` on `0`, `Pi.single j 1`, and `e01 := Pi.single 0 1 + Pi.single 1 1`.
  have hq_zero : sympQuad r 0 = 0 := Finset.sum_eq_zero fun _ _ => by simp
  have hq_single : ∀ j : Fin (2 * r), sympQuad r (Pi.single j 1) = 0 := fun j =>
    Finset.sum_eq_zero fun i _ => by
      by_cases h : (⟨2 * i.1, by omega⟩ : Fin (2 * r)) = j
      · have hne : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * r)) ≠ j := fun h' => by
          have h1 := congrArg Fin.val h; have h2 := congrArg Fin.val h'; dsimp only at h1 h2; omega
        rw [Pi.single_eq_of_ne hne, mul_zero]
      · rw [Pi.single_eq_of_ne h, zero_mul]
  let e01 : Fin (2 * r) → ZMod 2 := Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1
  have hq_e01 : sympQuad r e01 = 1 := by
    unfold sympQuad
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · have h0 : e01 ⟨0, by omega⟩ = 1 := by
        dsimp only [e01]; rw [Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; dsimp only at this; omega), add_zero]
      have h1 : e01 ⟨1, by omega⟩ = 1 := by
        dsimp only [e01]; rw [Pi.add_apply,
          Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
          Pi.single_eq_same, zero_add]
      change e01 ⟨0, by omega⟩ * e01 ⟨1, by omega⟩ = 1
      rw [h0, h1, mul_one]
    · intro i _ hi
      have hi_pos : 1 ≤ i.1 := by
        have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
        omega
      have hne0 : (⟨2 * i.1, by omega⟩ : Fin (2 * r)) ≠ ⟨0, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hne1 : (⟨2 * i.1, by omega⟩ : Fin (2 * r)) ≠ ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hz : e01 ⟨2 * i.1, by omega⟩ = 0 := by
        dsimp only [e01]; rw [Pi.add_apply, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, add_zero]
      rw [hz, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Step 1: Kill block 5 (`x1 j`) via `(Pi.single j 1, 0)`.
  have hc5 : ∀ j : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = 0 := fun j => by
    have h := hEval (Pi.single j 1) 0
    simp only [hq_single, hq_zero, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add] at h
    rw [Finset.sum_eq_single j] at h
    · simpa using h
    · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
    · intro hm; exact absurd (Finset.mem_univ j) hm
  -- Step 2: Kill block 6 (`x2 k`) via `(0, Pi.single k 1)`.
  have hc6 : ∀ k : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))) = 0 := fun k => by
    have h := hEval 0 (Pi.single k 1)
    simp only [hq_single, hq_zero, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add] at h
    rw [Finset.sum_eq_single k] at h
    · simpa using h
    · intro k' _ hk'; simp [Pi.single_eq_of_ne hk']
    · intro hm; exact absurd (Finset.mem_univ k) hm
  -- Step 3: Kill block 7 (`x1 j * x2 k`) via `(Pi.single j 1, Pi.single k 1)`.
  have hc7 : ∀ j k : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k))))))) = 0 := fun j k => by
    have h := hEval (Pi.single j 1) (Pi.single k 1)
    simp only [hq_single, hc5, hc6, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at h
    rw [Finset.sum_eq_single j] at h
    · rw [Finset.sum_eq_single k] at h
      · simpa using h
      · intro k' _ hk'; simp [Pi.single_eq_of_ne hk']
      · intro hm; exact absurd (Finset.mem_univ k) hm
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun k' _ => by simp [Pi.single_eq_of_ne hj']
    · intro hm; exact absurd (Finset.mem_univ j) hm
  -- Step 4: Kill block 1 (`q(x1)`) via `(e01, 0)`.
  have hc1 : c (Sum.inl ()) = 0 := by
    have h := hEval e01 0
    simp only [hq_e01, hq_zero, hc5, hc6, hc7, Pi.zero_apply, mul_zero, zero_mul, mul_one,
      Finset.sum_const_zero, add_zero] at h
    exact h
  -- Step 5: Kill block 2 (`q(x2)`) via `(0, e01)`.
  have hc2 : c (Sum.inr (Sum.inl ())) = 0 := by
    have h := hEval 0 e01
    simp only [hq_e01, hq_zero, hc1, hc5, hc6, hc7, Pi.zero_apply, mul_zero, zero_mul, mul_one,
      Finset.sum_const_zero, add_zero, zero_add] at h
    exact h
  -- Step 6: Kill block 3 (`q(x1) * x2 k`) via `(e01, Pi.single k 1)`.
  have hc3 : ∀ k : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inl k))) = 0 := fun k => by
    have h := hEval e01 (Pi.single k 1)
    simp only [hq_e01, hq_single, hc1, hc2, hc5, hc6, hc7, mul_zero, zero_mul, one_mul,
      Finset.sum_const_zero, add_zero, zero_add] at h
    rw [Finset.sum_eq_single k] at h
    · simpa using h
    · intro k' _ hk'; simp [Pi.single_eq_of_ne hk']
    · intro hm; exact absurd (Finset.mem_univ k) hm
  -- Step 7: Kill block 4 (`q(x2) * x1 j`) via `(Pi.single j 1, e01)`.
  have hc4 : ∀ j : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = 0 := fun j => by
    have h := hEval (Pi.single j 1) e01
    simp only [hq_e01, hq_single, hc1, hc2, hc3, hc5, hc6, hc7, mul_zero, zero_mul, one_mul,
      Finset.sum_const_zero, add_zero, zero_add] at h
    rw [Finset.sum_eq_single j] at h
    · simpa using h
    · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
    · intro hm; exact absurd (Finset.mem_univ j) hm
  intro t
  rcases t with ⟨⟩ | ⟨⟩ | k | j | j | k | ⟨j, k⟩
  · exact hc1
  · exact hc2
  · exact hc3 k
  · exact hc4 j
  · exact hc5 j
  · exact hc6 k
  · exact hc7 j k

/-- Linear independence of `{quarticPolarH r t}` follows in 10 lines by composing
`quarticPolarG r` with the involution `(y₁, y₂) ↦ (y₂ ∘ sympFlip, y₁ ∘ sympFlip)` and
permuting the 7 blocks! -/
lemma linearIndependent_quarticPolarH (r : ℕ) (hr : 1 ≤ r) :
    LinearIndependent (ZMod 2) (quarticPolarH r) := by
  -- Define the bijection `σ` on `Fin (4 * r) → ZMod 2` swapping blocks and applying `sympFlip`,
  -- and the block-swap bijection `π` on `QuarticPolarIdx r` such that `H t y = G (π t) (σ y)`.
  let σ : (Fin (4 * r) → ZMod 2) ≃ (Fin (4 * r) → ZMod 2) :=
    { toFun := fun y => (split4rEquiv r).symm
        (fun j => (split4rEquiv r y).2 (sympFlip r j),
         fun k => (split4rEquiv r y).1 (sympFlip r k))
      invFun := fun y => (split4rEquiv r).symm
        (fun j => (split4rEquiv r y).2 (sympFlip r j),
         fun k => (split4rEquiv r y).1 (sympFlip r k))
      left_inv := fun y => by
        apply (split4rEquiv r).injective
        simp only [Equiv.apply_symm_apply]
        apply Prod.ext <;> funext i <;> simp [sympFlip_invol]
      right_inv := fun y => by
        apply (split4rEquiv r).injective
        simp only [Equiv.apply_symm_apply]
        apply Prod.ext <;> funext i <;> simp [sympFlip_invol] }
  let π : QuarticPolarIdx r ≃ QuarticPolarIdx r :=
    { toFun := fun t => match t with
        | Sum.inl () => Sum.inl ()
        | Sum.inr (Sum.inl ()) => Sum.inr (Sum.inl ())
        | Sum.inr (Sum.inr (Sum.inl k)) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => Sum.inr (Sum.inr (Sum.inl j))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k)))))) =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j))))))
      invFun := fun t => match t with
        | Sum.inl () => Sum.inl ()
        | Sum.inr (Sum.inl ()) => Sum.inr (Sum.inl ())
        | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => Sum.inr (Sum.inr (Sum.inl k))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j)))))) =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k))))))
      left_inv := fun t => by rcases t with ⟨⟩ | ⟨⟩ | k | j | j | k | ⟨j, k⟩ <;> rfl
      right_inv := fun t => by rcases t with ⟨⟩ | ⟨⟩ | k | j | j | k | ⟨j, k⟩ <;> rfl }
  have hsymp_flip : ∀ u : Fin (2 * r) → ZMod 2, sympQuad r (fun j => u (sympFlip r j)) = sympQuad r u := fun u => by
    unfold sympQuad
    refine Finset.sum_congr rfl fun i _ => by dsimp only; rw [sympFlip_even, sympFlip_odd, mul_comm]
  have hHG : ∀ t y, quarticPolarH r t y = quarticPolarG r (π t) (σ y) := by
    intro t y
    rcases t with ⟨⟩ | ⟨⟩ | k | j | j | k | ⟨j, k⟩
    · simp only [quarticPolarH, quarticPolarG, π, σ, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      exact (hsymp_flip _).symm
    · simp only [quarticPolarH, quarticPolarG, π, σ, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      exact (hsymp_flip _).symm
    · simp [quarticPolarH, quarticPolarG, π, σ]
    · simp [quarticPolarH, quarticPolarG, π, σ]
    · simp only [quarticPolarH, quarticPolarG, π, σ, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      rw [hsymp_flip]
    · simp only [quarticPolarH, quarticPolarG, π, σ, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      rw [hsymp_flip]
    · simp only [quarticPolarH, quarticPolarG, π, σ, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      ring
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hG0 : ∑ t' : QuarticPolarIdx r, c (π.symm t') • quarticPolarG r t' = 0 := by
    funext x
    have h0 := congrFun hc (σ.symm x)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
    rw [← Equiv.sum_comp π]
    rw [← h0]
    refine Finset.sum_congr rfl fun t _ => by
      rw [hHG t (σ.symm x), σ.apply_symm_apply, π.symm_apply_apply]
  have hc0 := (Fintype.linearIndependent_iff.mp (linearIndependent_quarticPolarG r hr))
    (fun t' => c (π.symm t')) hG0
  intro t
  simpa using hc0 (π t)

/-- Exact upper bound: `polarForm (disjointBentQuartic r)` has separable `𝔽₂`-rank `≤ 4r² + 8r + 2`. -/
theorem disjointBentQuartic_polarForm_rank_le (r : ℕ) :
    HasSeparableF2RankLe (polarForm (disjointBentQuartic r)) (4 * r ^ 2 + 8 * r + 2) := by
  let e : QuarticPolarIdx r ≃ Fin (4 * r ^ 2 + 8 * r + 2) :=
    (Fintype.equivFin (QuarticPolarIdx r)).trans (finCongr (card_quarticPolarIdx r))
  refine ⟨fun t => quarticPolarG r (e.symm t), fun t => quarticPolarH r (e.symm t), fun x y => ?_⟩
  rw [polarForm_disjointBentQuartic_eq_sum, ← Equiv.sum_comp e.symm]

/-- Exact lower bound: for ALL `r ≥ 1`, ANY separable `𝔽₂`-decomposition of
`polarForm (disjointBentQuartic r)` requires at least `4r² + 8r + 2` terms! -/
theorem disjointBentQuartic_polarForm_rank_ge (r : ℕ) (hr : 1 ≤ r) (R : ℕ)
    (hR : HasSeparableF2RankLe (polarForm (disjointBentQuartic r)) R) :
    4 * r ^ 2 + 8 * r + 2 ≤ R := by
  let e : QuarticPolarIdx r ≃ Fin (4 * r ^ 2 + 8 * r + 2) :=
    (Fintype.equivFin (QuarticPolarIdx r)).trans (finCongr (card_quarticPolarIdx r))
  have hG : LinearIndependent (ZMod 2) (fun t : Fin (4 * r ^ 2 + 8 * r + 2) => quarticPolarG r (e.symm t)) :=
    (linearIndependent_quarticPolarG r hr).comp e.symm e.symm.injective
  have hH : LinearIndependent (ZMod 2) (fun t : Fin (4 * r ^ 2 + 8 * r + 2) => quarticPolarH r (e.symm t)) :=
    (linearIndependent_quarticPolarH r hr).comp e.symm e.symm.injective
  exact separable_rank_ge_of_linearIndependent
    (fun t => quarticPolarG r (e.symm t)) (fun t => quarticPolarH r (e.symm t))
    (fun x y => by rw [polarForm_disjointBentQuartic_eq_sum, ← Equiv.sum_comp e.symm])
    hG hH hR

/-- **`[FLAGSHIP WALL (B2.1) — COMPLETE ANATOMY OF A SINGLE UNSTRUCTURED DEGREE-4 GATE]`:**
For EVERY `r ≥ 1` and ANY field `F` of characteristic `≠ 2`:
1. Exact 4-term Fourier identity for `(-1)^{a · b}`,
2. Strict quarter-weight violation `4 * wt(disjointBentQuartic r) < 2^(4r)` (and bias `> 1/2`),
3. Exact separable `𝔽₂`-rank of `polarForm (disjointBentQuartic r)` equals **`4r² + 8r + 2`**
   (both `≤ 4r² + 8r + 2` and `¬ ≤ 4r² + 8r + 1`)! -/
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
  ⟨fourier_quad_prod_four_term_field h2,
   disjointBentQuartic_strict_quarter_weight r hr,
   (disjointBentQuartic_bias_exact_int r hr).2,
   disjointBentQuartic_polarForm_rank_le r,
   fun h => by have := disjointBentQuartic_polarForm_rank_ge r hr _ h; omega⟩

end Degree4GateAnatomy

end RhoFloor.Frontier.Track35
