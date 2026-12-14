module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track23
public import RhoFloor.Frontier.Track30
public import RhoFloor.Frontier.Track35
public import RhoFloor.Frontier.Track36
public import RhoFloor.Frontier.Track39
public import RhoFloor.Frontier.Track42SingleForm
public import RhoFloor.Frontier.Track42MultiForm

/-!
# Track 42 (Part III): Zero-Cut 3-Stage `(3, 3) → (2, 3) → (1, 3) → 3` Boolean Cascade,
  Hybrid `(3, 3) + (2, 2)` Decoupling, `MM_n` / `f2MatSq` Degree-6 Circuit Collapse,
  and Rim Wall 42A (Unbounded Annihilation Codimension for Low-Contraction-Rank Cubics)

This module connects Parts I–II (`Track42SingleForm`, `Track42MultiForm`) directly to the
`Track23` / `Track30` / `Track39` `MM_n` and `f2MatSq` multiplicative-complexity engine:

1. **Zero-Cut 3-Stage Boolean Cascade (`multiform_cubic_mul_cubic_deg3_zero_cut_collapse`)**:
   Under uniform contraction rank `≥ cubicKoszulRankBound s` (`14` for `s = 1`, `9 s² + 9 s + 2`
   for `s ≥ 2`), ANY degree-`≤ 3` sum `∑ c_i · d_i` (`deg c_i, d_i ≤ 3`) collapses identically
   on the ENTIRE ambient space `E` to a pure scalar combination `∑ coeff_i · c_i` with ZERO
   linear multipliers and ZERO subspace cuts, preserving support (`d_i = 0 → coeff_i = 0`).
2. **Hybrid `(1, 3) + (2, 2)` Decoupling (`hybrid_lin_cubic_plus_quad_quad_decoupling`)**:
   Coupling `s₆` high-contraction-rank cubics with `s₂` high-rank quadratics in a degree-4
   syzygy `∑ L_a ∧ τ_a + ∑ ω_i ∧ η_i = 0` forces `∀ a, L_a = 0`, cleanly decoupling the
   `(3, 3)` and `(2, 2)` sectors.
3. **`MM_n` & `f2MatSq` Headlines (`track42_deg6_cubic_cubic_mm`,
   `track42_deg6_cubic_cubic_matsq_quarter_nsq`, `track42_hybrid_deg6_deg4_mm`,
   `track42_hybrid_deg6_deg4_matsq_quarter_nsq`)**:
   - Pure high-contraction-rank `(3, 3)` gates collapse to pure degree-`≤ 3` with **0 extra
     subspace cuts** (`degQuotDim P' 2 ≤ degQuotDim P 2`).
   - Simultaneous `t₂` completely unstructured `(2, 2)` gates + `t₆` high-contraction-rank
     `(3, 3)` gates collapse with codimension `≤ 3 t₂² + 2 t₂ t₆ + 2 t₂`.
4. **Rim Wall 42A (`low_contraction_rank_cubic_unbounded_kill_codim`)**:
   Constructs for every `m ≥ 1` an explicit 3-form `τ ∈ Λ³(𝔽₂^{3 + 3m})` with minimal
   contraction rank `2` (`rank(ι_{e₀} τ) = 2`) that cannot be annihilated on ANY subspace of
   codimension `< m`, proving why low-contraction-rank cubics cannot be unconditionally peeled
   in `O(1)` cuts.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track42

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track23
open RhoFloor.Frontier.Track30
open RhoFloor.Frontier.Track35
open RhoFloor.Frontier.Track36
open RhoFloor.Frontier.Track39

/-! ============================================================================
    SECTION 1: ZERO-CUT 3-STAGE BOOLEAN CASCADE & HYBRID `(1, 3) + (2, 2)` DECOUPLING
    ============================================================================ -/

/-- Unified sufficient uniform contraction-rank threshold for `s`-tuple `Λ³ ∧ Λ³ → Λ⁶` rigidity:
`14` at `s = 1` (from `cubic_wedge_cubic_koszul_rigidity_14`), and `9 s² + 9 s + 2` for `s ≥ 2`
(from `multiform_cubic_wedge_cubic_koszul_rigidity`). -/
def cubicKoszulRankBound (s : ℕ) : ℕ :=
  if s ≤ 1 then 14 else 9 * s ^ 2 + 9 * s + 2

lemma cubicKoszulRankBound_mono {s t : ℕ} (hst : s ≤ t) :
    cubicKoszulRankBound s ≤ cubicKoszulRankBound t := by
  unfold cubicKoszulRankBound
  split_ifs with hs ht ht
  · exact le_refl 14
  · have h2 : 2 ≤ t := by omega
    have hsq : 4 ≤ t ^ 2 := by nlinarith
    omega
  · omega
  · have hsq : s ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hst 2
    omega

lemma six_mul_add_two_le_cubicKoszulRankBound (s : ℕ) :
    6 * s + 2 ≤ cubicKoszulRankBound s := by
  unfold cubicKoszulRankBound
  split_ifs with hs
  · omega
  · have : 2 ≤ s := by omega
    nlinarith

lemma two_mul_add_two_le_cubicKoszulRankBound (s : ℕ) :
    2 * s + 2 ≤ cubicKoszulRankBound s := by
  have := six_mul_add_two_le_cubicKoszulRankBound s
  omega

/-- Combined uniform contraction-rank threshold for the hybrid `(2, 2) + (3, 3)` collapse:
preserves both `cubicKoszulRankBound t₆` and `2 t₂ + 2 t₆ + 2` across the `≤ 2 t₂² + t₂ t₆ + 2 t₂`
quadratic peeling cuts. Reduces identically to `cubicKoszulRankBound t₆` when `t₂ = 0`. -/
def hybridCubicRankBound (t₂ t₆ : ℕ) : ℕ :=
  max (cubicKoszulRankBound t₆) (2 * t₂ + 2 * t₆ + 2) + 2 * (2 * t₂ ^ 2 + t₂ * t₆ + 2 * t₂)

lemma hybridCubicRankBound_zero_left (t₆ : ℕ) :
    hybridCubicRankBound 0 t₆ = cubicKoszulRankBound t₆ := by
  have hle := two_mul_add_two_le_cubicKoszulRankBound t₆
  simp [hybridCubicRankBound, hle]

/-- **Stage 1 (`6 → (2, 3)` Zero-Cut Boolean Cubic × Cubic Collapse):**
If `c₁, …, c_s, d₁, …, d_s ∈ IsDegLe 3` on a finite-dimensional `𝔽₂`-space `E`, the top 3-forms
of `c_i` satisfy uniform contraction rank `≥ cubicKoszulRankBound s`, and `∑ c_i · d_i ∈ IsDegLe 5`,
then there exist a symmetric scalar matrix `C_{ij} = C_{ji} ∈ 𝔽₂` and quadratics `q_i ∈ IsDegLe 2`
such that `d_i = ∑_j C_{ij} c_j + q_i`, `∑ c_i · d_i = ∑ C_{ii} c_i + ∑ q_i · c_i` identically
on ALL of `E` (using `c_i² = c_i` and `c_i c_j + c_j c_i = 0` in char 2), and `d_i = 0` forces
`∀ j, C_{ij} = 0` and `q_i = 0`. -/
theorem multiform_cubic_mul_cubic_deg5_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (c d : Fin s → E → ZMod 2) (hc : ∀ i, IsDegLe 3 (c i)) (hd : ∀ i, IsDegLe 3 (d i))
    (hrk : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      cubicKoszulRankBound s ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin))
    (hdeg5 : IsDegLe 5 (fun x => ∑ i : Fin s, c i x * d i x)) :
    ∃ (C : Fin s → Fin s → ZMod 2) (q : Fin s → E → ZMod 2),
      (∀ i j, C i j = C j i) ∧
      (∀ i, IsDegLe 2 (q i)) ∧
      (∀ i x, d i x = (∑ j : Fin s, C i j * c j x) + q i x) ∧
      (∀ x, ∑ i : Fin s, c i x * d i x =
        (∑ i : Fin s, C i i * c i x) + ∑ i : Fin s, q i x * c i x) ∧
      (∀ i, d i = 0 → (∀ j, C i j = 0) ∧ q i = 0) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun _ => by simp, fun i => Fin.elim0 i⟩
  let τ : Fin s → AltFormOn E 3 := fun i => topFormOn 3 (c i) (hc i)
  let u : Fin s → AltFormOn E 3 := fun i => topFormOn 3 (d i) (hd i)
  by_cases hE0 : ∀ v : E, v = 0
  · refine ⟨fun _ _ => 0, d, fun _ _ => rfl, ?_, fun i x => by simp, fun x => ?_,
      fun i hdi => ⟨fun _ => rfl, hdi⟩⟩
    · intro i dirs x
      have h0 : dirs 0 = 0 := hE0 (dirs 0)
      change f2Deriv (dirs 0) _ x = 0; rw [h0]; simp [f2Deriv, zmod2_add_self]
    · simp only [zero_mul, Finset.sum_const_zero, zero_add]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · push Not at hE0; obtain ⟨v₀, hv₀⟩ := hE0
    have hτ_li : LinearIndependent (ZMod 2) τ := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      by_contra hne
      have ha_ne : a ≠ 0 := fun h0 => hne (fun i => congrFun h0 i)
      have h1 := hrk a ha_ne v₀ hv₀
      have h0 : ∑ i, a i • τ i = 0 := ha
      rw [show (∑ i, a i • topFormOn 3 (c i) (hc i)) = 0 from h0] at h1
      have hcb : (contractAlt3 (0 : AltFormOn E 3) v₀).bilin = 0 := by ext x y; rfl
      rw [hcb, LinearMap.range_zero, finrank_bot] at h1
      have : 14 ≤ cubicKoszulRankBound s := by
        have := cubicKoszulRankBound_mono (show 0 ≤ s from Nat.zero_le s)
        simpa [cubicKoszulRankBound] using this
      omega
    have hτ_ne : τ ≠ 0 := fun h0 => by
      have h00 : τ ⟨0, hs⟩ = 0 := congrFun h0 ⟨0, hs⟩
      have := (Fintype.linearIndependent_iff.mp hτ_li) (Pi.single ⟨0, hs⟩ (1 : ZMod 2))
        (by simp [h00]) ⟨0, hs⟩
      simp at this
    have hsyz : ∑ i : Fin s, wedgeAlt (τ i) (u i) = 0 := by
      ext dirs; rw [altFormOn_sum_apply]; simp only [zero_apply]
      have h6 : f2DerivIter dirs (fun x => ∑ i : Fin s, c i x * d i x) 0 = 0 :=
        hdeg5 dirs 0
      rw [f2DerivIter_sum] at h6
      rw [← h6]
      exact Finset.sum_congr rfl fun i _ => (f2DerivIter_six_cubic_mul_cubic (hc i) (hd i) dirs 0).symm
    have hexC : ∃ C : Fin s → Fin s → ZMod 2, (∀ i j, C i j = C j i) ∧
        ∀ i : Fin s, u i = ∑ j : Fin s, C i j • τ j := by
      by_cases hs1 : s = 1
      · subst hs1
        have hrk1 : ∀ v : E, v ≠ 0 → 14 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (τ 0) v).bilin) := by
          intro v hv
          have h1 := hrk (fun _ => 1) (fun h => by have := congrFun h 0; simp at this) v hv
          rw [Fin.sum_univ_one, one_smul] at h1
          exact h1
        have hτ0_ne : τ 0 ≠ 0 := fun h0 => hτ_ne (funext fun i => by fin_cases i; exact h0)
        have hsyz1 : wedgeAlt (τ 0) (u 0) = 0 := by rw [Fin.sum_univ_one] at hsyz; exact hsyz
        rcases (cubic_wedge_cubic_koszul_rigidity_14 (τ 0) hτ0_ne hrk1).1 (u 0) hsyz1 with hu0 | hu1
        · exact ⟨fun _ _ => 0, fun _ _ => rfl, fun i => by fin_cases i; simp [hu0]⟩
        · exact ⟨fun _ _ => 1, fun _ _ => rfl, fun i => by fin_cases i; simp [hu1]⟩
      · have hs2 : 2 ≤ s := by omega
        have hrk_gen : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
            9 * s ^ 2 + 9 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • τ i) v).bilin) := by
          intro a ha v hv
          have h1 := hrk a ha v hv
          have hcb : cubicKoszulRankBound s = 9 * s ^ 2 + 9 * s + 2 := by
            unfold cubicKoszulRankBound; split_ifs with h; omega; rfl
          rwa [hcb] at h1
        exact (multiform_cubic_wedge_cubic_koszul_rigidity hs τ hτ_ne hrk_gen).1 u hsyz
    obtain ⟨C, hCsym, hCu⟩ := hexC
    let q : Fin s → E → ZMod 2 := fun i x => d i x + ∑ j : Fin s, C i j * c j x
    have hq_deg2 : ∀ i : Fin s, IsDegLe 2 (q i) := fun i dirs x => by
      have hq3 : IsDegLe 3 (q i) :=
        isDegLe_add (hd i) (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul (C i j) (hc j))
      rw [f2DerivIter_base_indep hq3 dirs x]
      change f2DerivIter dirs (d i + fun z => ∑ j : Fin s, C i j * c j z) 0 = 0
      rw [f2DerivIter_add, Pi.add_apply, f2DerivIter_sum]
      have h1 : f2DerivIter dirs (d i) 0 = ∑ j : Fin s, C i j * f2DerivIter dirs (c j) 0 := by
        have hv := congrArg (fun f : AltFormOn E 3 => f dirs) (hCu i)
        simpa [u, τ, topFormOn_apply, altFormOn_sum_apply, smul_apply, smul_eq_mul] using hv
      have h2 : ∑ j : Fin s, f2DerivIter dirs (fun z => C i j * c j z) 0 =
          ∑ j : Fin s, C i j * f2DerivIter dirs (c j) 0 :=
        Finset.sum_congr rfl fun j _ => congrFun (f2DerivIter_smul dirs (C i j) (c j)) 0
      rw [h1, h2, zmod2_add_self]
    have hd_eq : ∀ i x, d i x = (∑ j : Fin s, C i j * c j x) + q i x := fun i x => by
      dsimp only [q]; rw [add_comm (d i x), ← add_assoc, zmod2_add_self, zero_add]
    have hsum_eq : ∀ x : E, ∑ i : Fin s, c i x * d i x =
        (∑ i : Fin s, C i i * c i x) + ∑ i : Fin s, q i x * c i x := fun x => by
      have hexp : ∑ i : Fin s, c i x * d i x =
          (∑ i : Fin s, ∑ j : Fin s, C i j * (c i x * c j x)) + ∑ i : Fin s, q i x * c i x := by
        have hstep : ∀ i : Fin s, c i x * d i x =
            (∑ j : Fin s, C i j * (c i x * c j x)) + q i x * c i x := fun i => by
          rw [hd_eq i x, mul_add, Finset.mul_sum]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by ring) (mul_comm _ _)
        simp_rw [hstep, Finset.sum_add_distrib]
      rw [hexp]; refine congrArg₂ (· + ·) ?_ rfl
      rw [← Finset.sum_product', Finset.univ_product_univ]
      have hu : (Finset.univ : Finset (Fin s × Fin s)) =
          (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2) ∪
          ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
           (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
        ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto
      have hd1 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2)
          ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
           (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
        rcases h2 with h | h <;> omega
      have hd2 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2)
          (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      conv_lhs => rw [hu]
      rw [Finset.sum_union hd1, Finset.sum_union hd2]
      have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 = p.2),
          C p.1 p.2 * (c p.1 x * c p.2 x) = ∑ i : Fin s, C i i * c i x :=
        Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by
            rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2, h]))
          (fun i _ => ⟨(i, i), by simp, rfl⟩)
          (fun p hp => by
            rw [(Finset.mem_filter.mp hp).2]
            have hsq : c p.2 x * c p.2 x = c p.2 x := by
              rcases zmod2_eq_zero_or_one (c p.2 x) with h | h <;> simp [h]
            rw [hsq])
      have hsw : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1),
          C p.1 p.2 * (c p.1 x * c p.2 x) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2),
          C p.1 p.2 * (c p.1 x * c p.2 x) :=
        Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
          (fun p _ => by dsimp only; rw [hCsym p.1 p.2, mul_comm (c p.1 x) (c p.2 x)])
      rw [hdiag, hsw, zmod2_add_self, add_zero]
    have hsupp : ∀ i : Fin s, d i = 0 → (∀ j, C i j = 0) ∧ q i = 0 := fun i hdi => by
      have hu0 : u i = 0 := by
        ext dirs; change f2DerivIter dirs (d i) 0 = 0
        rw [hdi]; exact f2DerivIter_eq_zero_of_isDegLe_lt (isDegLe_const 0 (0 : ZMod 2)) (by omega) dirs 0
      have hC0 : ∀ j : Fin s, C i j = 0 :=
        Fintype.linearIndependent_iff.mp hτ_li (C i) (by rw [← hCu i, hu0])
      refine ⟨hC0, funext fun x => by dsimp only [q]; simp [hdi, hC0]⟩
    exact ⟨C, q, hCsym, hq_deg2, hd_eq, hsum_eq, hsupp⟩

/-- **Stage 2 (`(2, 3) → (1, 3)` Zero-Cut Boolean Collapse at `6s + 2`):**
If `c₁, …, c_s ∈ IsDegLe 3` satisfy uniform contraction rank `≥ 6s + 2`, `q₁, …, q_s ∈ IsDegLe 2`,
and `∑ q_i · c_i ∈ IsDegLe 4`, then EVERY `q_i` is affine (`IsDegLe 1 (q i)`). -/
theorem multiform_quad_mul_cubic_deg4_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (c q : Fin s → E → ZMod 2) (hc : ∀ i, IsDegLe 3 (c i)) (hq : ∀ i, IsDegLe 2 (q i))
    (hrk : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      6 * s + 2 ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin))
    (hdeg4 : IsDegLe 4 (fun x => ∑ i : Fin s, q i x * c i x)) :
    ∀ i : Fin s, IsDegLe 1 (q i) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact fun i => Fin.elim0 i
  choose Braw hBraw using fun i : Fin s => polarForm_bilinear (hq i)
  let ω : Fin s → Alt2FormOn E := fun i => ⟨Braw i, fun x => by rw [hBraw i x x, polarForm_self]⟩
  have hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (topFormOn 3 (c i) (hc i)) = 0 := by
    ext dirs; rw [altFormOn_sum_apply]; simp only [zero_apply]
    have h5 : f2DerivIter dirs (fun x => ∑ i : Fin s, q i x * c i x) 0 = 0 := hdeg4 dirs 0
    rw [f2DerivIter_sum] at h5; rw [← h5]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [f2DerivIter_mul_eq_wedgeAlt (hq i) (hc i) dirs 0,
        topFormOn_two_eq (q i) (hq i) (ω i) (hBraw i)]
  have hω0 := multiform_quad_wedge_cubic_rigidity hs (fun i => topFormOn 3 (c i) (hc i)) hrk ω hsyz
  intro i
  obtain ⟨L, d, hLd⟩ := (polarForm_eq_zero_iff_affine (q i)).mp fun x y => by
    rw [← hBraw i x y]; exact LinearMap.congr_fun (LinearMap.congr_fun (hω0 i) x) y
  exact (isDegLe_one_iff_affine (q i)).mpr ⟨L, d, hLd⟩

/-- **Stage 3 (`(1, 3) → 3` Zero-Cut Boolean Collapse at `2s + 2`):**
If `c₁, …, c_s ∈ IsDegLe 3` satisfy uniform contraction rank `≥ 2s + 2`, `ℓ₁, …, ℓ_s ∈ IsDegLe 1`,
and `∑ ℓ_i · c_i ∈ IsDegLe 3`, then EVERY `ℓ_i` is constant (`∃ e_i, ∀ x, ℓ_i x = e_i`). -/
theorem multiform_lin_mul_cubic_deg3_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (c ℓ : Fin s → E → ZMod 2) (hc : ∀ i, IsDegLe 3 (c i)) (hℓ : ∀ i, IsDegLe 1 (ℓ i))
    (hrk : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      2 * s + 2 ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin))
    (hdeg3 : IsDegLe 3 (fun x => ∑ i : Fin s, ℓ i x * c i x)) :
    ∃ e : Fin s → ZMod 2, (∀ i x, ℓ i x = e i) ∧
      (∀ x, ∑ i : Fin s, ℓ i x * c i x = ∑ i : Fin s, e i * c i x) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ => rfl⟩
  choose L e hLe using fun i : Fin s => (isDegLe_one_iff_affine (ℓ i)).mp (hℓ i)
  have hsyz : ∑ i : Fin s, wedgeAlt (linToAlt1 (L i)) (topFormOn 3 (c i) (hc i)) = 0 := by
    ext dirs; rw [altFormOn_sum_apply]; simp only [zero_apply]
    have h4 : f2DerivIter dirs (fun x => ∑ i : Fin s, ℓ i x * c i x) 0 = 0 := hdeg3 dirs 0
    rw [f2DerivIter_sum] at h4; rw [← h4]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hLi : IsDegLe 1 (fun x => L i x + e i) :=
      isDegLe_add (isDegLe_linear 1 (le_refl 1) (L i)) (isDegLe_const 1 (e i))
    rw [show ℓ i = fun x => L i x + e i from funext (hLe i),
        f2DerivIter_mul_eq_wedgeAlt hLi (hc i) dirs 0,
        topFormOn_one_eq_linear (L i) (e i) hLi]
  have hL0 := multiform_lin_wedge_cubic_rigidity hs (fun i => topFormOn 3 (c i) (hc i)) hrk L hsyz
  refine ⟨e, fun i x => by rw [hLe i x, hL0 i, LinearMap.zero_apply, zero_add], fun x =>
    Finset.sum_congr rfl fun i _ => by rw [hLe i x, hL0 i, LinearMap.zero_apply, zero_add]⟩

/-- **ZERO-CUT 3-STAGE BOOLEAN CASCADE (`(3, 3) → (2, 3) → (1, 3) → 3`):**
If `c₁, …, c_s, d₁, …, d_s ∈ IsDegLe 3` on a finite-dimensional `𝔽₂`-space `E`, the top 3-forms
of `c_i` satisfy uniform contraction rank `≥ cubicKoszulRankBound s` (`14` at `s = 1`,
`9 s² + 9 s + 2` for `s ≥ 2`), and `∑ c_i · d_i ∈ IsDegLe 3`, then there exist pure scalars
`coeff : Fin s → ZMod 2` such that:
1. `∀ x : E, ∑ i, c i x * d i x = ∑ i, coeff i * c i x` on ALL of `E` (ZERO cuts, ZERO linear terms!);
2. Chronological support preservation: `d i = 0 → coeff i = 0`. -/
theorem multiform_cubic_mul_cubic_deg3_zero_cut_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (c d : Fin s → E → ZMod 2) (hc : ∀ i, IsDegLe 3 (c i)) (hd : ∀ i, IsDegLe 3 (d i))
    (hrk : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      cubicKoszulRankBound s ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin))
    (hdeg3 : IsDegLe 3 (fun x => ∑ i : Fin s, c i x * d i x)) :
    ∃ coeff : Fin s → ZMod 2,
      (∀ x : E, ∑ i : Fin s, c i x * d i x = ∑ i : Fin s, coeff i * c i x) ∧
      (∀ i : Fin s, d i = 0 → coeff i = 0) := by
  obtain ⟨C, q, _, hq2, _, hsum5, hsupp⟩ :=
    multiform_cubic_mul_cubic_deg5_collapse c d hc hd hrk (isDegLe_mono (by omega : 3 ≤ 5) hdeg3)
  have hqc_deg3 : IsDegLe 3 (fun x => ∑ i : Fin s, q i x * c i x) := by
    have heq : (fun x => ∑ i : Fin s, q i x * c i x) =
        (fun x => ∑ i : Fin s, c i x * d i x) + (fun x => ∑ i : Fin s, C i i * c i x) := funext fun x => by
      dsimp only [Pi.add_apply]; rw [hsum5 x, add_comm (∑ i, C i i * c i x), add_assoc, zmod2_add_self, add_zero]
    rw [heq]
    exact isDegLe_add hdeg3 (isDegLe_sum Finset.univ _ fun i _ => isDegLe_smul (C i i) (hc i))
  have hrk6 : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin) :=
    fun a ha v hv => le_trans (six_mul_add_two_le_cubicKoszulRankBound s) (hrk a ha v hv)
  have hq1 : ∀ i : Fin s, IsDegLe 1 (q i) :=
    multiform_quad_mul_cubic_deg4_collapse c q hc hq2 hrk6 (isDegLe_mono (by omega : 3 ≤ 4) hqc_deg3)
  have hrk2 : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin) :=
    fun a ha v hv => le_trans (two_mul_add_two_le_cubicKoszulRankBound s) (hrk a ha v hv)
  obtain ⟨e, he_eq, he_sum⟩ := multiform_lin_mul_cubic_deg3_collapse c q hc hq1 hrk2 hqc_deg3
  refine ⟨fun i => C i i + e i, fun x => ?_, fun i hdi => ?_⟩
  · rw [hsum5 x, he_sum x, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · obtain ⟨hC0, hq0⟩ := hsupp i hdi
    have he0 : e i = 0 := by
      have := (he_eq i 0).symm
      rw [hq0] at this; exact this
    dsimp only; rw [hC0 i, he0, add_zero]

/-- **Hybrid `(1, 3) + (2, 2)` Degree-4 Decoupling Theorem:**
On a finite-dimensional `𝔽₂`-space `W`, suppose:
- `ω₁, …, ω_{s₂} ∈ Λ²(W)` have minimum nonzero combination rank `≥ 4 s₂ + 2 s₆ + 2`,
- `τ₁, …, τ_{s₆} ∈ Λ³(W)` have uniform contraction rank `≥ 2 s₂ + 2 s₆ + 2`,
- and `∑_{i=1}^{s₂} ω_i ∧ η_i + ∑_{a=1}^{s₆} L_a ∧ τ_a = 0` in `Λ⁴(W)`.
Then **`∀ a, L a = 0`** (complete decoupling of the `(1, 3)` sector from the `(2, 2)` sector!). -/
theorem hybrid_lin_cubic_plus_quad_quad_decoupling {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {s₂ s₆ : ℕ}
    (ω : Fin s₂ → Alt2FormOn W) (η : Fin s₂ → AltFormOn W 2)
    (L : Fin s₆ → W →ₗ[ZMod 2] ZMod 2) (τ : Fin s₆ → AltFormOn W 3)
    (hrk_ω : ∀ b : Fin s₂ → ZMod 2, b ≠ 0 →
      4 * s₂ + 2 * s₆ + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, b i • (ω i).bilin)))
    (hrk_τ : ∀ a : Fin s₆ → ZMod 2, a ≠ 0 → ∀ v : W, v ≠ 0 →
      2 * s₂ + 2 * s₆ + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ r, a r • τ r) v).bilin))
    (hsyz : ∑ i : Fin s₂, wedgeAlt (alt2ToAltForm (ω i)) (η i) +
            ∑ a : Fin s₆, wedgeAlt (linToAlt1 (L a)) (τ a) = 0) :
    ∀ a : Fin s₆, L a = 0 := by
  classical
  rcases Nat.eq_zero_or_pos s₆ with rfl | hs₆
  · exact fun a => Fin.elim0 a
  rcases Nat.eq_zero_or_pos s₂ with rfl | hs₂
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hsyz
    exact multiform_lin_wedge_cubic_rigidity hs₆ τ (by simpa using hrk_τ) L hsyz
  by_contra hne; push Not at hne; obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨J, hJ_li, hJ_span, _⟩ := chronological_basis_subset (K := ZMod 2) L
  choose μ hμ_supp hμ_eq using hJ_span
  have hJ_pos : 1 ≤ J.card := by
    by_contra h0
    have hJe : J = ∅ := Finset.card_eq_zero.mp (by omega)
    have hL0 := hμ_eq a₀; rw [hJe, Finset.sum_empty] at hL0
    exact ha₀ hL0
  have hJ_le : J.card ≤ s₆ := by have := Finset.card_le_univ J; simpa using this
  let eJ : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (by simp)).symm
  let q' : Fin J.card → W →ₗ[ZMod 2] ZMod 2 := fun b => L (eJ b).1
  have hq'_li : LinearIndependent (ZMod 2) q' := hJ_li.comp eJ eJ.injective
  let σ' : Fin J.card → AltFormOn W 3 := fun b => ∑ a : Fin s₆, μ a (eJ b).1 • τ a
  have hL_rew : ∑ a : Fin s₆, wedgeAlt (linToAlt1 (L a)) (τ a) =
      ∑ b : Fin J.card, wedgeAlt (linToAlt1 (q' b)) (σ' b) := by
    have h1 : ∀ a : Fin s₆, wedgeAlt (linToAlt1 (L a)) (τ a) =
        ∑ b : Fin J.card, μ a (eJ b).1 • wedgeAlt (linToAlt1 (q' b)) (τ a) := fun a => by
      have hLa : linToAlt1 (L a) = ∑ b : Fin J.card, μ a (eJ b).1 • linToAlt1 (q' b) := by
        ext v; rw [altFormOn_sum_apply]
        have hv := LinearMap.congr_fun (hμ_eq a) (v 0)
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hv
        change L a (v 0) = ∑ b : Fin J.card, μ a (eJ b).1 * q' b (v 0)
        rw [hv, ← Finset.sum_attach J]
        exact (Fintype.sum_equiv eJ _ _ fun _ => rfl).symm
      rw [hLa, wedgeAlt_sum_left]
      exact Finset.sum_congr rfl fun b _ => wedgeAlt_smul_left _ _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show σ' b = ∑ a : Fin s₆, μ a (eJ b).1 • τ a from rfl, wedgeAlt_sum_right]
    exact Finset.sum_congr rfl fun a _ => (wedgeAlt_smul_right _ _ _).symm
  rw [hL_rew] at hsyz
  have hrk_K_hyp : ∀ (K : Submodule (ZMod 2) W), finrank (ZMod 2) W - finrank (ZMod 2) K ≤ J.card →
      ∀ c : Fin s₂ → ZMod 2, c ≠ 0 →
        4 * s₂ + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • ((ω i).restrict K).bilin)) := by
    intro K hK_cod c hc
    have hsum_eq : (∑ i : Fin s₂, c i • ((ω i).restrict K).bilin) =
        restrictBilin (∑ i : Fin s₂, c i • (ω i).bilin) K := by
      ext x y; simp [Alt2FormOn.restrict, restrictBilin]
    rw [hsum_eq]
    have hdrop := finrank_range_restrict_ge (∑ i : Fin s₂, c i • (ω i).bilin) K
    have hfull := hrk_ω c hc
    omega
  obtain ⟨K, wK, hK_cod, hwK_ne, hrk_w_K⟩ :=
    hyperplane_collapse_step2_on_ker hs₂ hJ_pos ω η q' σ' hq'_li hsyz hrk_K_hyp
  let b0 : Fin J.card := ⟨0, hJ_pos⟩
  have hμ_diag : μ (eJ b0).1 (eJ b0).1 = 1 := by
    have hEq := hμ_eq (eJ b0).1
    have hlin := Fintype.linearIndependent_iff.mp hJ_li
      (fun r : J => μ (eJ b0).1 r.1 + if r = eJ b0 then 1 else 0)
    have hzero : ∑ r : J, (μ (eJ b0).1 r.1 + if r = eJ b0 then 1 else 0) • L r.1 = 0 := by
      simp_rw [add_smul, Finset.sum_add_distrib]
      have h1 : ∑ r : J, μ (eJ b0).1 r.1 • L r.1 = L (eJ b0).1 := by
        rw [← Finset.sum_attach J] at hEq; exact hEq.symm
      have h2 : ∑ r : J, (if r = eJ b0 then (1 : ZMod 2) else 0) • L r.1 = L (eJ b0).1 := by
        simp
      rw [h1, h2]; exact mod2_add_self _
    have h0 := hlin hzero (eJ b0)
    simp only [↓reduceIte] at h0
    rcases zmod2_eq_zero_or_one (μ (eJ b0).1 (eJ b0).1) with h | h
    · rw [h, zero_add] at h0; exact absurd h0 one_ne_zero
    · exact h
  have hcoeff_ne : (fun a : Fin s₆ => μ a (eJ b0).1) ≠ 0 := fun h0 => by
    have := congrFun h0 (eJ b0).1; rw [hμ_diag] at this; exact one_ne_zero this
  have hw_ne : wK.1 ≠ 0 := fun h0 => hwK_ne (Subtype.ext h0)
  have hfull := hrk_τ (fun a => μ a (eJ b0).1) hcoeff_ne wK.1 hw_ne
  have hdrop := finrank_range_restrict_ge (contractAlt3 (σ' b0) wK.1).bilin K
  change finrank (ZMod 2) (LinearMap.range (restrictBilin (contractAlt3 (σ' b0) wK.1).bilin K)) ≤ 2 * s₂ at hrk_w_K
  change 2 * s₂ + 2 * s₆ + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (σ' b0) wK.1).bilin) at hfull
  omega

/-- **Hybrid `(3, 3) + (2, 2)` Simultaneous Boolean Collapse on `W`:**
If `c : Fin s₆ → W → ZMod 2` (`IsDegLe 3`, contraction rank `≥ max (cubicKoszulRankBound s₆) (2 s₂ + 2 s₆ + 2)`)
and `q : Fin s₂ → W → ZMod 2` (`IsDegLe 2`, polar rank `≥ 4 s₂ + 2 s₆ + 2`) satisfy
`∑ c_a · d_a + ∑ q_i · p_i ∈ IsDegLe 3` with `d_a ∈ IsDegLe 3` and `p_i ∈ IsDegLe 2`, then:
1. The `(3, 3)` sector collapses with ZERO linear terms to `∑ coeff_a · c_a` (with `d_a = 0 → coeff_a = 0`);
2. The `(2, 2)` sector collapses to `∑ (L_i x + e_i) · q_i x`. -/
theorem hybrid_deg6_cubic_and_deg4_quad_collapse {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {s₂ s₆ : ℕ}
    (q : Fin s₂ → W → ZMod 2) (hq : ∀ i, IsDegLe 2 (q i))
    (ω : Fin s₂ → Alt2FormOn W) (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (c : Fin s₆ → W → ZMod 2) (hc : ∀ a, IsDegLe 3 (c a))
    (hrk_ω : ∀ b : Fin s₂ → ZMod 2, b ≠ 0 →
      4 * s₂ + 2 * s₆ + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, b i • (ω i).bilin)))
    (hrk_τ : ∀ a : Fin s₆ → ZMod 2, a ≠ 0 → ∀ v : W, v ≠ 0 →
      max (cubicKoszulRankBound s₆) (2 * s₂ + 2 * s₆ + 2) ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ r, a r • topFormOn 3 (c r) (hc r)) v).bilin))
    (p : Fin s₂ → W → ZMod 2) (hp : ∀ i, IsDegLe 2 (p i))
    (d : Fin s₆ → W → ZMod 2) (hd : ∀ a, IsDegLe 3 (d a))
    (hdeg3 : IsDegLe 3 (fun x => (∑ i : Fin s₂, q i x * p i x) + ∑ a : Fin s₆, c a x * d a x)) :
    ∃ (coeff : Fin s₆ → ZMod 2) (L : Fin s₂ → W →ₗ[ZMod 2] ZMod 2) (e : Fin s₂ → ZMod 2),
      (∀ x : W, ∑ a : Fin s₆, c a x * d a x = ∑ a : Fin s₆, coeff a * c a x) ∧
      (∀ a : Fin s₆, d a = 0 → coeff a = 0) ∧
      (∀ x : W, ∑ i : Fin s₂, q i x * p i x = ∑ i : Fin s₂, (L i x + e i) * q i x) := by
  have hqp4 : IsDegLe 4 (fun x => ∑ i : Fin s₂, q i x * p i x) :=
    isDegLe_sum Finset.univ _ fun i _ => isDegLe_mul (hq i) (hp i)
  have hcd5 : IsDegLe 5 (fun x => ∑ a : Fin s₆, c a x * d a x) := by
    have heq : (fun x => ∑ a : Fin s₆, c a x * d a x) =
        (fun x => (∑ i : Fin s₂, q i x * p i x) + ∑ a : Fin s₆, c a x * d a x) +
        (fun x => ∑ i : Fin s₂, q i x * p i x) := funext fun x => by
      dsimp only [Pi.add_apply]; rw [add_comm (∑ i, _), add_assoc, zmod2_add_self, add_zero]
    rw [heq]; exact isDegLe_add (isDegLe_mono (by omega : 3 ≤ 5) hdeg3) (isDegLe_mono (by omega : 4 ≤ 5) hqp4)
  have hrk_c : ∀ a : Fin s₆ → ZMod 2, a ≠ 0 → ∀ v : W, v ≠ 0 →
      cubicKoszulRankBound s₆ ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ r, a r • topFormOn 3 (c r) (hc r)) v).bilin) :=
    fun a ha v hv => le_trans (le_max_left _ _) (hrk_τ a ha v hv)
  obtain ⟨C, r, _, hr2, _, hsum5, hsupp⟩ :=
    multiform_cubic_mul_cubic_deg5_collapse c d hc hd hrk_c hcd5
  have hrc4 : IsDegLe 4 (fun x => ∑ a : Fin s₆, r a x * c a x) := by
    have heq : (fun x => ∑ a : Fin s₆, r a x * c a x) =
        ((fun x => (∑ i : Fin s₂, q i x * p i x) + ∑ a : Fin s₆, c a x * d a x) +
         (fun x => ∑ i : Fin s₂, q i x * p i x)) +
        (fun x => ∑ a : Fin s₆, C a a * c a x) := funext fun x => by
      dsimp only [Pi.add_apply]; rw [hsum5 x]
      have h2 : (2 : ZMod 2) = 0 := by decide
      ring_nf; simp [h2]
    rw [heq]
    exact isDegLe_add (isDegLe_add (isDegLe_mono (by omega : 3 ≤ 4) hdeg3) hqp4)
      (isDegLe_mono (by omega : 3 ≤ 4) (isDegLe_sum Finset.univ _ fun a _ => isDegLe_smul (C a a) (hc a)))
  have hr1 : ∀ a : Fin s₆, IsDegLe 1 (r a) :=
    multiform_quad_mul_cubic_deg4_collapse c r hc hr2
      (fun a ha v hv => le_trans (six_mul_add_two_le_cubicKoszulRankBound s₆) (hrk_c a ha v hv)) hrc4
  choose M f hMf using fun a : Fin s₆ => (isDegLe_one_iff_affine (r a)).mp (hr1 a)
  have hsyz4 : ∑ i : Fin s₂, wedgeAlt (alt2ToAltForm (ω i)) (topFormOn 2 (p i) (hp i)) +
      ∑ a : Fin s₆, wedgeAlt (linToAlt1 (M a)) (topFormOn 3 (c a) (hc a)) = 0 := by
    ext dirs; rw [add_apply, altFormOn_sum_apply, altFormOn_sum_apply]; simp only [zero_apply]
    have hdeg3_red : IsDegLe 3 (fun x => (∑ i : Fin s₂, q i x * p i x) + ∑ a : Fin s₆, r a x * c a x) := by
      have heq : (fun x => (∑ i : Fin s₂, q i x * p i x) + ∑ a : Fin s₆, r a x * c a x) =
          (fun x => (∑ i : Fin s₂, q i x * p i x) + ∑ a : Fin s₆, c a x * d a x) +
          (fun x => ∑ a : Fin s₆, C a a * c a x) := funext fun x => by
        dsimp only [Pi.add_apply]; rw [hsum5 x]
        have h2 : (2 : ZMod 2) = 0 := by decide
        ring_nf; simp [h2]
      rw [heq]; exact isDegLe_add hdeg3 (isDegLe_sum Finset.univ _ fun a _ => isDegLe_smul (C a a) (hc a))
    have h4 : f2DerivIter dirs (fun x => (∑ i : Fin s₂, q i x * p i x) + ∑ a : Fin s₆, r a x * c a x) 0 = 0 :=
      hdeg3_red dirs 0
    change f2DerivIter dirs ((fun x => ∑ i : Fin s₂, q i x * p i x) + fun x => ∑ a : Fin s₆, r a x * c a x) 0 = 0 at h4
    rw [f2DerivIter_add, Pi.add_apply, f2DerivIter_sum, f2DerivIter_sum] at h4
    rw [← h4]; refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [f2DerivIter_mul_eq_wedgeAlt (hq i) (hp i) dirs 0, topFormOn_two_eq (q i) (hq i) (ω i) (hω i)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hMa : IsDegLe 1 (fun x => M a x + f a) :=
        isDegLe_add (isDegLe_linear 1 (le_refl 1) (M a)) (isDegLe_const 1 (f a))
      rw [show r a = fun x => M a x + f a from funext (hMf a),
          f2DerivIter_mul_eq_wedgeAlt hMa (hc a) dirs 0,
          topFormOn_one_eq_linear (M a) (f a) hMa]
  have hM0 := hybrid_lin_cubic_plus_quad_quad_decoupling ω (fun i => topFormOn 2 (p i) (hp i))
    M (fun a => topFormOn 3 (c a) (hc a)) hrk_ω
    (fun a ha v hv => le_trans (le_max_right _ _) (hrk_τ a ha v hv)) hsyz4
  have hcd_eq : ∀ x : W, ∑ a : Fin s₆, c a x * d a x = ∑ a : Fin s₆, (C a a + f a) * c a x := fun x => by
    rw [hsum5 x, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [hMf a x, hM0 a, LinearMap.zero_apply, zero_add]; ring
  have hqp_deg3 : IsDegLe 3 (fun x => ∑ i : Fin s₂, q i x * p i x) := by
    have heq : (fun x => ∑ i : Fin s₂, q i x * p i x) =
        (fun x => (∑ i : Fin s₂, q i x * p i x) + ∑ a : Fin s₆, c a x * d a x) +
        (fun x => ∑ a : Fin s₆, (C a a + f a) * c a x) := funext fun x => by
      dsimp only [Pi.add_apply]; rw [hcd_eq x, add_assoc, zmod2_add_self, add_zero]
    rw [heq]; exact isDegLe_add hdeg3 (isDegLe_sum Finset.univ _ fun a _ => isDegLe_smul _ (hc a))
  have hrk_4s : ∀ b : Fin s₂ → ZMod 2, b ≠ 0 →
      2 * (4 - 2) * s₂ + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, b i • (ω i).bilin)) := fun b hb => by
    have := hrk_ω b hb; omega
  obtain ⟨L, e, hLe⟩ := downward_koszul_collapse_to_deg3 (D := 4) q hq ω hω hrk_4s 2 (le_refl 2) p hp hqp_deg3
  refine ⟨fun a => C a a + f a, L, e, hcd_eq, fun a hda => ?_, hLe⟩
  obtain ⟨hC0, hr0⟩ := hsupp a hda
  have hf0 : f a = 0 := by
    have := hMf a 0; rw [hr0, hM0 a, LinearMap.zero_apply, zero_add] at this; exact this.symm
  dsimp only; rw [hC0 a, hf0, add_zero]

/-! ============================================================================
    SECTION 2: ZERO-CUT PURE `(3, 3)` CIRCUIT COLLAPSE & `MM_n` / `f2MatSq` HEADLINES
    ============================================================================ -/

private def IsGoodWire42 {N m : ℕ} (P : MCProgram N m) (j : Fin (N + m)) : Prop :=
  if _ : j.1 < N then True else IsGoodDeg3Gate P ⟨j.1 - N, by omega⟩

private lemma isGoodWire42_deg3 {N m : ℕ} (P : MCProgram N m) (j : Fin (N + m))
    (hj : IsGoodWire42 P j) : IsDegLe 3 (P.wireZ2 j) := by
  dsimp only [IsGoodWire42] at hj; split_ifs at hj with h
  · rw [show P.wireZ2 j = coordLin ⟨j.1, h⟩ from funext fun x => mcProgram_input_wire_eq P ⟨j.1, h⟩ x]
    exact isDegLe_linear 3 (by omega) _
  · obtain ⟨_, _, _, h3, _, _⟩ := hj
    have hj_eq : j = ⟨N + (j.1 - N), by omega⟩ := Fin.ext (by dsimp only; omega)
    rwa [hj_eq]

/-- A program `P : MCProgram N m` is a *high-contraction-rank `(3, 3)` cubic × cubic program*
if there exist earlier-wire `IsDegLe 3` affine factorizations `c_g · d_g` for every non-good
gate (`¬ IsGoodDeg3Gate P g`) whose chosen left cubic operands `{c_g : g ∈ G_hi}` satisfy the
sufficient uniform contraction-rank bound `cubicKoszulRankBound G_hi.card` across every nonzero
linear combination (`14` for `|G_hi| = 1`; `9 s² + 9 s + 2` for `s = |G_hi| ≥ 2`). -/
def IsDeg3OrHighRankCubicCubicProgram {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∃ (Lc Ld : ∀ g : Fin m, MCAffine (N + g.1)),
    (∀ g : Fin m, ¬ IsGoodDeg3Gate P g →
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 (Lc g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lc g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 (Ld g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Ld g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      IsDegLe 3 (fun x => boolToZ2 (Lc g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lc g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe 3 (fun x => boolToZ2 (Ld g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Ld g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
    ∀ (G : Finset (Fin m)), (∀ g : Fin m, g ∈ G ↔ ¬ IsGoodDeg3Gate P g) →
      ∀ (hc : ∀ g : G, IsDegLe 3 (fun x => boolToZ2 (Lc g.1).const + ∑ j : Fin (N + g.1.1), boolToZ2 ((Lc g.1).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)),
        ∀ (a : G → ZMod 2), a ≠ 0 → ∀ v : Fin N → ZMod 2, v ≠ 0 →
          cubicKoszulRankBound G.card ≤
            finrank (ZMod 2) (LinearMap.range (contractAlt3
              (∑ g : G, a g • topFormOn 3 _ (hc g)) v).bilin)

/-- **Zero-Cut Master `(3, 3)` Cubic × Cubic Collapse to Pure Degree-`≤ 3`:**
EVERY high-contraction-rank `(3, 3)` program `P : MCProgram N m` collapses on ALL of `𝔽₂^N`
(ZERO cuts!) to a pure `IsDegLe 3` program `P'` (`degQuotDim P' 2 ≤ degQuotDim P 2`) that
re-expresses every globally `IsDegLe 3` affine wire combination (zeroing non-good gates). -/
theorem deg6_cubic_cubic_zero_cut_collapse_to_deg3 {N m : ℕ} (P : MCProgram N m)
    (h33 : IsDeg3OrHighRankCubicCubicProgram P) :
    ∃ P' : MCProgram N m,
      (∀ i : Fin (N + m), IsDegLe 3 (P'.wireZ2 i)) ∧
      (∀ i : Fin (N + m), (∀ x, P'.wireZ2 i x = P.wireZ2 i x) ∨ (∀ x, P'.wireZ2 i x = 0)) ∧
      degQuotDim P' 2 ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x) := by
  classical
  obtain ⟨Lc, Ld, hgates, hrkG⟩ := h33
  let G : Finset (Fin m) := Finset.univ.filter fun g : Fin m => ¬ IsGoodDeg3Gate P g
  let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (by simp)).symm
  let cOp : Fin G.card → (Fin N → ZMod 2) → ZMod 2 := fun κ x =>
    boolToZ2 (Lc (eG κ).1).const +
      ∑ j : Fin (N + (eG κ).1.1), boolToZ2 ((Lc (eG κ).1).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let dOp : Fin G.card → (Fin N → ZMod 2) → ZMod 2 := fun κ x =>
    boolToZ2 (Ld (eG κ).1).const +
      ∑ j : Fin (N + (eG κ).1.1), boolToZ2 ((Ld (eG κ).1).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  have hc_deg : ∀ κ : Fin G.card, IsDegLe 3 (cOp κ) := fun κ =>
    (hgates (eG κ).1 (Finset.mem_filter.mp (eG κ).2).2).2.1
  have hd_deg : ∀ κ : Fin G.card, IsDegLe 3 (dOp κ) := fun κ =>
    (hgates (eG κ).1 (Finset.mem_filter.mp (eG κ).2).2).2.2
  have hgate_eq : ∀ κ : Fin G.card, ∀ x, P.wireZ2 ⟨N + (eG κ).1.1, by omega⟩ x = cOp κ x * dOp κ x := fun κ =>
    (hgates (eG κ).1 (Finset.mem_filter.mp (eG κ).2).2).1
  have hrk_fin : ∀ a : Fin G.card → ZMod 2, a ≠ 0 → ∀ v : Fin N → ZMod 2, v ≠ 0 →
      cubicKoszulRankBound G.card ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3
          (∑ κ : Fin G.card, a κ • topFormOn 3 (cOp κ) (hc_deg κ)) v).bilin) := by
    intro a ha v hv
    let aG : G → ZMod 2 := fun g => a (eG.symm g)
    have haG : aG ≠ 0 := fun h0 => ha (funext fun κ => by
      have := congrFun h0 (eG κ); simpa [aG] using this)
    have hcG : ∀ g : G, IsDegLe 3 (fun x => boolToZ2 (Lc g.1).const +
        ∑ j : Fin (N + g.1.1), boolToZ2 ((Lc g.1).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) :=
      fun g => (hgates g.1 (Finset.mem_filter.mp g.2).2).2.1
    have hsum_eq : (∑ κ : Fin G.card, a κ • topFormOn 3 (cOp κ) (hc_deg κ)) =
        ∑ g : G, aG g • topFormOn 3 _ (hcG g) :=
      Fintype.sum_equiv eG _ _ fun κ => by
        dsimp only [aG]; rw [eG.symm_apply_apply]
    rw [hsum_eq]
    exact hrkG G (fun g => by simp [G]) hcG aG haG v hv
  -- Step 1: Chronological elimination of every degree-≤ 3 affine wire combination with ZERO cuts!
  have hchron_elim : ∀ (idx : ℕ), idx ≤ N + m →
      ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        (∀ j, α j ≠ 0 → j.1 < idx) →
        IsDegLe 3 (fun x => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          (∀ j, β j ≠ 0 → j.1 < idx ∧ IsGoodWire42 P j) ∧
          ∀ x, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x = c' + ∑ j : Fin (N + m), β j * P.wireZ2 j x := by
    intro idx; induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx c₀ α hα_supp hα_deg3
      let αGood : Fin (N + m) → ZMod 2 := fun j => if IsGoodWire42 P j then α j else 0
      let dEff : Fin G.card → (Fin N → ZMod 2) → ZMod 2 := fun κ x =>
        α ⟨N + (eG κ).1.1, by omega⟩ * dOp κ x
      have hsplit : ∀ x : Fin N → ZMod 2,
          c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x =
            (c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x) +
            ∑ κ : Fin G.card, cOp κ x * dEff κ x := fun x => by
        have hpart : ∑ j : Fin (N + m), α j * P.wireZ2 j x =
            (∑ j : Fin (N + m), αGood j * P.wireZ2 j x) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => ¬ IsGoodWire42 P j), α j * P.wireZ2 j x := by
          have hu : (Finset.univ : Finset (Fin (N + m))) =
              (Finset.univ.filter fun j : Fin (N + m) => IsGoodWire42 P j) ∪
              (Finset.univ.filter fun j : Fin (N + m) => ¬ IsGoodWire42 P j) := by
            ext j; simp [em]
          have hd : Disjoint (Finset.univ.filter fun j : Fin (N + m) => IsGoodWire42 P j)
              (Finset.univ.filter fun j : Fin (N + m) => ¬ IsGoodWire42 P j) :=
            Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hgood_sum : ∑ j : Fin (N + m), αGood j * P.wireZ2 j x =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => IsGoodWire42 P j), α j * P.wireZ2 j x := by
            rw [← Finset.sum_subset (Finset.filter_subset (fun j => IsGoodWire42 P j) Finset.univ)]
            · exact Finset.sum_congr rfl fun j hj => by simp [αGood, (Finset.mem_filter.mp hj).2]
            · intro j _ hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αGood, hj]
          rw [hgood_sum, ← Finset.sum_union hd, ← hu]
        have hbad_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => ¬ IsGoodWire42 P j),
            α j * P.wireZ2 j x = ∑ κ : Fin G.card, cOp κ x * dEff κ x := by
          symm
          refine Finset.sum_bij (fun κ _ => (⟨N + (eG κ).1.1, by omega⟩ : Fin (N + m)))
            (fun κ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp only [IsGoodWire42, show ¬ (N + (eG κ).1.1 < N) by omega, ↓reduceDIte,
                Nat.add_sub_cancel_left]
              exact (Finset.mem_filter.mp (eG κ).2).2⟩)
            (fun κ₁ _ κ₂ _ hEq => by
              have hval : (eG κ₁).1.1 = (eG κ₂).1.1 := by
                have := congrArg Fin.val hEq; dsimp only at this; omega
              exact eG.injective (Subtype.ext (Fin.ext hval)))
            (fun j hj => by
              have hnot : ¬ IsGoodWire42 P j := (Finset.mem_filter.mp hj).2
              have hge : ¬ j.1 < N := fun h => hnot (by simp [IsGoodWire42, h])
              let g : Fin m := ⟨j.1 - N, by omega⟩
              have hgG : g ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hgd =>
                hnot (by simp [IsGoodWire42, hge, g, hgd])⟩
              refine ⟨eG.symm ⟨g, hgG⟩, Finset.mem_univ _, Fin.ext ?_⟩
              have heq := congrArg (fun x : G => x.1.1) (eG.apply_symm_apply ⟨g, hgG⟩)
              dsimp only [g] at heq ⊢; omega)
            (fun κ _ => by dsimp only [dEff]; rw [hgate_eq κ x]; ring)
        rw [hpart, hbad_sum, add_assoc]
      have hgood_deg3 : IsDegLe 3 (fun x => c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x) := by
        refine isDegLe_add (isDegLe_const 3 c₀) (isDegLe_sum Finset.univ _ fun j _ => ?_)
        by_cases hgd : IsGoodWire42 P j
        · exact isDegLe_smul _ (isGoodWire42_deg3 P j hgd)
        · simp [αGood, hgd, isDegLe_const 3 0]
      have hcd_deg3 : IsDegLe 3 (fun x => ∑ κ : Fin G.card, cOp κ x * dEff κ x) := by
        have heq : (fun x => ∑ κ : Fin G.card, cOp κ x * dEff κ x) =
            (fun x => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) +
            (fun x => c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x) := funext fun x => by
          dsimp only [Pi.add_apply]
          rw [hsplit x, add_comm (c₀ + _), add_assoc, zmod2_add_self, add_zero]
        rw [heq]; exact isDegLe_add hα_deg3 hgood_deg3
      obtain ⟨coeff, hcoeff_eq, hcoeff_supp⟩ :=
        multiform_cubic_mul_cubic_deg3_zero_cut_collapse cOp dEff hc_deg
          (fun κ => isDegLe_smul _ (hd_deg κ)) hrk_fin hcd_deg3
      let Rlt : Finset (Fin G.card) := Finset.univ.filter fun κ => N + (eG κ).1.1 < idx
      have hcoeff_out : ∀ κ ∉ Rlt, coeff κ = 0 := fun κ hκ => by
        have hnot : ¬ N + (eG κ).1.1 < idx := fun h => hκ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hα0 : α ⟨N + (eG κ).1.1, by omega⟩ = 0 := by
          by_contra hne; exact hnot (hα_supp _ hne)
        exact hcoeff_supp κ (funext fun x => by simp [dEff, hα0])
      have hc_elim : ∀ κ : Rlt, ∃ (cc : ZMod 2) (βc : Fin (N + m) → ZMod 2),
          (∀ j, βc j ≠ 0 → j.1 < idx ∧ IsGoodWire42 P j) ∧
          ∀ x, cOp κ.1 x = cc + ∑ j : Fin (N + m), βc j * P.wireZ2 j x := fun κ => by
        have hlt : N + (eG κ.1).1.1 < idx := (Finset.mem_filter.mp κ.2).2
        let αc : Fin (N + m) → ZMod 2 := fun j =>
          if h : j.1 < N + (eG κ.1).1.1 then boolToZ2 ((Lc (eG κ.1).1).mask ⟨j.1, h⟩) else 0
        have hc_aff : ∀ x, cOp κ.1 x = boolToZ2 (Lc (eG κ.1).1).const + ∑ j : Fin (N + m), αc j * P.wireZ2 j x := fun x => by
          dsimp only [cOp]; congr 1; symm
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + (eG κ.1).1.1),
                αc j * P.wireZ2 j x := by
                  symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αc, hj]
            _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
                (fun j hj => by simp [αc, (Finset.mem_filter.mp hj).2])
        obtain ⟨cc, βc, hβs, hβeq⟩ := ih (N + (eG κ.1).1.1) hlt (by omega)
          (boolToZ2 (Lc (eG κ.1).1).const) αc
          (fun j hj => by by_contra hge; exact hj (by simp [αc, hge]))
          (by rw [show (fun x => boolToZ2 (Lc (eG κ.1).1).const + ∑ j, αc j * P.wireZ2 j x) = cOp κ.1 from
                funext fun x => (hc_aff x).symm]
              exact hc_deg κ.1)
        exact ⟨cc, βc, fun j hj => ⟨lt_trans (hβs j hj).1 hlt, (hβs j hj).2⟩, fun x => by rw [hc_aff x, hβeq x]⟩
      choose cc βc hβc_s hβc_eq using hc_elim
      refine ⟨c₀ + ∑ κ : Rlt, coeff κ.1 * cc κ,
        fun i => αGood i + ∑ κ : Rlt, coeff κ.1 * βc κ i, ?_, ?_⟩
      · intro i hi
        have hne_or : αGood i ≠ 0 ∨ (∑ κ : Rlt, coeff κ.1 * βc κ i) ≠ 0 := by
          by_contra h; push Not at h; exact hi (by dsimp only; rw [h.1, h.2, add_zero])
        rcases hne_or with h1 | h2
        · have hgd : IsGoodWire42 P i := by by_contra h; exact h1 (by simp [αGood, h])
          have hαi : α i ≠ 0 := by simpa [αGood, hgd] using h1
          exact ⟨hα_supp i hαi, hgd⟩
        · obtain ⟨κ, _, hκ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
          exact hβc_s κ i (fun h0 => hκ (by simp [h0]))
      · intro x
        rw [hsplit x, hcoeff_eq x]
        have hsumR : ∑ κ : Fin G.card, coeff κ * cOp κ x =
            ∑ κ : Rlt, coeff κ.1 * (cc κ + ∑ i : Fin (N + m), βc κ i * P.wireZ2 i x) := by
          calc ∑ κ : Fin G.card, coeff κ * cOp κ x = ∑ κ ∈ Rlt, coeff κ * cOp κ x := by
                symm; exact Finset.sum_subset (Finset.subset_univ _) fun κ _ hκ => by rw [hcoeff_out κ hκ, zero_mul]
            _ = ∑ κ ∈ Rlt.attach, coeff κ.1 * cOp κ.1 x := (Finset.sum_attach _ _).symm
            _ = _ := Finset.sum_congr rfl fun κ _ => by rw [hβc_eq κ x]
        rw [hsumR]
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm (f := fun (κ : Rlt) (i : Fin (N + m)) => coeff κ.1 * (βc κ i * P.wireZ2 i x))]
        ring
  -- Step 2: Rebuild the pure degree-≤ 3 program `P'` on ALL of `𝔽₂^N` (ZERO cuts)!
  have hgate_rebuild : ∀ (g : ℕ) (hg : g < m), ∃ gate' : MCGate N g,
      (IsGoodDeg3Gate P ⟨g, hg⟩ →
        (∀ j : Fin (N + g), gate'.lhs.mask j = true → IsGoodWire42 P ⟨j.1, by omega⟩) ∧
        (∀ j : Fin (N + g), gate'.rhs.mask j = true → IsGoodWire42 P ⟨j.1, by omega⟩) ∧
        ∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 gate'.lhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.lhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 gate'.rhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.rhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      (¬ IsGoodDeg3Gate P ⟨g, hg⟩ → gate' = ⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩) := fun g hg => by
    by_cases hgd : IsGoodDeg3Gate P ⟨g, hg⟩
    · have ⟨L₁, L₂, hgt, _, hu3, hv3⟩ := hgd
      have elimAff : ∀ (L : MCAffine (N + g)),
          IsDegLe 3 (fun x => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) →
          ∃ L' : MCAffine (N + g),
            (∀ j : Fin (N + g), L'.mask j = true → IsGoodWire42 P ⟨j.1, by omega⟩) ∧
            ∀ x, boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x =
              boolToZ2 L'.const + ∑ j : Fin (N + g), boolToZ2 (L'.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x := fun L hL3 => by
        let αL : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + g then boolToZ2 (L.mask ⟨j.1, h⟩) else 0
        have hL_eq : ∀ x, boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x =
            boolToZ2 L.const + ∑ j : Fin (N + m), αL j * P.wireZ2 j x := fun x => by
          congr 1; symm
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), αL j * P.wireZ2 j x := by
                symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αL, hj]
            _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
                (fun j hj => by simp [αL, (Finset.mem_filter.mp hj).2])
        obtain ⟨c', β', hβs, hβeq⟩ := hchron_elim (N + g) (by omega) (boolToZ2 L.const) αL
          (fun j hj => by by_contra hge; exact hj (by simp [αL, hge]))
          (by rw [show (fun x => boolToZ2 L.const + ∑ j, αL j * P.wireZ2 j x) =
                fun x => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x from
                funext fun x => (hL_eq x).symm]
              exact hL3)
        refine ⟨⟨z2ToBool c', fun j => z2ToBool (β' ⟨j.1, by omega⟩)⟩,
          fun j hj => (hβs ⟨j.1, by omega⟩ (fun h0 => by simp [h0, z2ToBool] at hj)).2, fun x => ?_⟩
        rw [hL_eq x, hβeq x, boolToZ2_z2ToBool]; congr 1
        calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), β' j * P.wireZ2 j x := by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rw [show β' j = 0 by by_contra hne; exact hj (hβs j hne).1, zero_mul]
          _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
              (fun _ _ => by simp [boolToZ2_z2ToBool])
      obtain ⟨L₁', h1m, h1e⟩ := elimAff L₁ hu3; obtain ⟨L₂', h2m, h2e⟩ := elimAff L₂ hv3
      exact ⟨⟨L₁', L₂'⟩, fun _ => ⟨h1m, h2m, fun x => by rw [hgt x, h1e x, h2e x]⟩, fun h => absurd hgd h⟩
    · exact ⟨⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩, fun h => absurd h hgd, fun _ => rfl⟩
  choose gates' hg_good hg_bad using hgate_rebuild
  let P' : MCProgram N m := mkMCProgram m gates'
  have hP'_wires : ∀ (idx : ℕ) (hidx : idx < N + m) (x : Fin N → ZMod 2),
      (IsGoodWire42 P ⟨idx, hidx⟩ → P'.wireZ2 ⟨idx, hidx⟩ x = P.wireZ2 ⟨idx, hidx⟩ x) ∧
      (¬ IsGoodWire42 P ⟨idx, hidx⟩ → P'.wireZ2 ⟨idx, hidx⟩ x = 0) := by
    intro idx; induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx x; by_cases hin : idx < N
      · exact ⟨fun _ => by rw [mcProgram_input_wire_eq P' ⟨idx, hin⟩ x, mcProgram_input_wire_eq P ⟨idx, hin⟩ x],
          fun h => absurd (by simp [IsGoodWire42, hin]) h⟩
      · let g : ℕ := idx - N; have hg : g < m := by omega
        have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g, by omega⟩ := Fin.ext (by dsimp only [g]; omega)
        rw [hidx_eq, show IsGoodWire42 P ⟨N + g, by omega⟩ ↔ IsGoodDeg3Gate P ⟨g, hg⟩ by simp [IsGoodWire42]]
        constructor
        · intro hgd; obtain ⟨h1m, h2m, hgt⟩ := hg_good g hg hgd
          rw [mkMCProgram_gate_wire_eq m gates' g hg x, hgt x]
          congr 1 <;> (congr 1; refine Finset.sum_congr rfl fun j _ => ?_)
          · cases hm : (gates' g hg).lhs.mask j
            · simp [boolToZ2]
            · rw [(ih j.1 (by omega) (by omega) x).1 (h1m j hm)]
          · cases hm : (gates' g hg).rhs.mask j
            · simp [boolToZ2]
            · rw [(ih j.1 (by omega) (by omega) x).1 (h2m j hm)]
        · intro hbad; rw [mkMCProgram_gate_wire_eq m gates' g hg x, hg_bad g hg hbad]; simp [boolToZ2]
  have hP'_eq0 : ∀ i : Fin (N + m), (∀ x, P'.wireZ2 i x = P.wireZ2 i x) ∨ (∀ x, P'.wireZ2 i x = 0) := fun i =>
    if h : IsGoodWire42 P i then Or.inl fun x => (hP'_wires i.1 i.isLt x).1 h
    else Or.inr fun x => (hP'_wires i.1 i.isLt x).2 h
  have hP'_deg3 : ∀ i : Fin (N + m), IsDegLe 3 (P'.wireZ2 i) := fun i => by
    by_cases h : IsGoodWire42 P i
    · rw [show P'.wireZ2 i = P.wireZ2 i from funext fun x => (hP'_wires i.1 i.isLt x).1 h]
      exact isGoodWire42_deg3 P i h
    · rw [show P'.wireZ2 i = fun _ => 0 from funext fun x => (hP'_wires i.1 i.isLt x).2 h]
      exact isDegLe_const 3 0
  have hdim_le : degQuotDim P' 2 ≤ degQuotDim P 2 := by
    have hle : Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
        (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) 2).mkQ
          (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P'.wireZ2 i x.1)) ≤
        Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) 2).mkQ
            (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P.wireZ2 i x.1)) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
      dsimp only
      rcases hP'_eq0 i with heq | hzero
      · rw [show (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P'.wireZ2 i x.1) =
            fun x => P.wireZ2 i x.1 from funext fun x => heq x.1]
        exact Submodule.subset_span ⟨i, rfl⟩
      · rw [show (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P'.wireZ2 i x.1) = 0 from
            funext fun x => hzero x.1, map_zero]
        exact Submodule.zero_mem _
    exact Submodule.finrank_mono hle
  refine ⟨P', hP'_deg3, hP'_eq0, hdim_le, fun c₀ α h3 => ?_⟩
  obtain ⟨c', β, hβs, hβeq⟩ := hchron_elim (N + m) (le_refl _) c₀ α (fun j _ => j.isLt) h3
  exact ⟨c', β, fun x => by
    rw [hβeq x]; congr 1
    exact Finset.sum_congr rfl fun j _ => by
      by_cases hβj : β j = 0
      · simp [hβj]
      · rw [(hP'_wires j.1 j.isLt x).1 (hβs j hβj).2]⟩

/-- **`[FRONT C HEADLINE 1 — ZERO-CUT DEGREE-6 CUBIC × CUBIC MM_n BOUND]`:**
Any `MM_n` circuit whose gates are degree-`≤ 3` gates plus ANY number of high-contraction-rank
`(3, 3)` cubic × cubic gates obeys the EXACT Track 30 `MM_n` tensor-rank lower bound with
**ZERO extra codimension loss** from all `(3, 3)` gates! -/
theorem track42_deg6_cubic_cubic_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (h33 : IsDeg3OrHighRankCubicCubicProgram C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize := by
  obtain ⟨P', hP'_deg3, _, hP'_dim, helim⟩ := deg6_cubic_cubic_zero_cut_collapse_to_deg3 C.program h33
  obtain ⟨W₂, _, hW₂_codim, G, H, hspan⟩ := deg3_non_erasure_one_cut_peeling P' (degQuotDim P' 2) ⊤ rfl
    (fun i => isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => x.1)
      (fun _ _ => rfl) (hP'_deg3 i))
  have hW₂_tot : n * n + n * n - finrank (ZMod 2) W₂ ≤ degQuotDim C.program 2 := by
    rw [finrank_top, Module.finrank_fin_fun] at hW₂_codim; omega
  refine separable_polarForm_outputs_on_subspace_tensor_rank_le W₂ hW₂_tot G H fun i j => ?_
  have hout_eq : ∀ x : Fin (n * n + n * n) → ZMod 2,
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [← h1, ← congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ⟩ := helim _ _ (f2MM_output_isDegLe3 C hcomp i j)
  choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w, β w * wcoeff w r, fun x y => ?_⟩
  rw [show (fun z : W₂ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) =
        (fun _ : W₂ => c') + (fun z : W₂ => ∑ w, β w * P'.wireZ2 w z.1) from
        funext fun z => by rw [hout_eq z.1]; exact hβ z.1,
      polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w, polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w, β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) :=
          Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-- **`[FRONT C HEADLINE 2 — ZERO-CUT DEGREE-6 CUBIC × CUBIC MATRIX SQUARING AT SHARP 5/4 n²]`:**
Any `f2MatSq n` circuit whose gates are degree-`≤ 3` gates plus ANY number of high-contraction-rank
`(3, 3)` cubic × cubic gates obeys the sharp `5/4 n²` Track 30 tensor-rank lower bound with
**ZERO extra codimension loss** from all `(3, 3)` gates! -/
theorem track42_deg6_cubic_cubic_matsq_quarter_nsq {n : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (h33 : IsDeg3OrHighRankCubicCubicProgram C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize := by
  obtain ⟨P', hP'_deg3, _, hP'_dim, helim⟩ := deg6_cubic_cubic_zero_cut_collapse_to_deg3 C.program h33
  obtain ⟨W₂, _, hW₂_codim, G, H, hspan⟩ := deg3_non_erasure_one_cut_peeling P' (degQuotDim P' 2) ⊤ rfl
    (fun i => isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n) → ZMod 2)) => x.1)
      (fun _ _ => rfl) (hP'_deg3 i))
  have hW₂_tot : n * n - finrank (ZMod 2) W₂ ≤ degQuotDim C.program 2 := by
    rw [finrank_top, Module.finrank_fin_fun] at hW₂_codim; omega
  refine separable_polarForm_matsq_outputs_tensor_rank_le W₂ hW₂_tot G H (fun i j => ?_)
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)
  have hout_eq : ∀ x : Fin (n * n) → ZMod 2,
      boolToZ2 (f2MatSq n (fun k => z2ToBool (x k)) (matIdx i j)) =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    rw [← congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ⟩ := helim _ _ (f2MatSq_output_isDegLe3 C hcomp i j)
  choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w, β w * wcoeff w r, fun x y => ?_⟩
  rw [show (fun z : W₂ => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) =
        (fun _ : W₂ => c') + (fun z : W₂ => ∑ w, β w * P'.wireZ2 w z.1) from
        funext fun z => by rw [hout_eq z.1]; exact hβ z.1,
      polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w, polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w, β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) :=
          Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-! ============================================================================
    SECTION 3: SIMULTANEOUS HYBRID `(2, 2) + (3, 3)` COLLAPSE IN `MM_n` & `f2MatSq`
    ============================================================================ -/

/-- Hybrid `(2, 2) + (3, 3)` program: non-good gates partition into `G₂` (`|G₂| ≤ t₂`, existential
earlier-wire `(2, 2)` factorizations with ZERO rank cap) and `G₆` (`|G₆| ≤ t₆`, existential
earlier-wire `(3, 3)` factorizations whose chosen left cubic operands satisfy uniform contraction
rank `≥ hybridCubicRankBound t₂ t₆` across every nonzero linear combination). -/
def IsDeg3OrHybridDeg4AndHighRankDeg6Program (t₂ t₆ : ℕ) {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∃ (G₂ G₆ : Finset (Fin m))
    (Lq Lp Lc Ld : ∀ g : Fin m, MCAffine (N + g.1)),
    Disjoint G₂ G₆ ∧
    G₂.card ≤ t₂ ∧ G₆.card ≤ t₆ ∧
    (∀ g : Fin m, ¬ IsGoodDeg3Gate P g → g ∈ G₂ ∨ g ∈ G₆) ∧
    (∀ g ∈ G₂, ¬ IsGoodDeg3Gate P g ∧
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 (Lq g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lq g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 (Lp g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lp g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      IsDegLe 2 (fun x => boolToZ2 (Lq g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lq g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe 2 (fun x => boolToZ2 (Lp g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lp g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
    (∀ g ∈ G₆, ¬ IsGoodDeg3Gate P g ∧
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 (Lc g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lc g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 (Ld g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Ld g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      IsDegLe 3 (fun x => boolToZ2 (Lc g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lc g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe 3 (fun x => boolToZ2 (Ld g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Ld g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
    ∀ (hc : ∀ g : G₆, IsDegLe 3 (fun x => boolToZ2 (Lc g.1).const + ∑ j : Fin (N + g.1.1), boolToZ2 ((Lc g.1).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)),
      ∀ (a : G₆ → ZMod 2), a ≠ 0 → ∀ v : Fin N → ZMod 2, v ≠ 0 →
        hybridCubicRankBound t₂ t₆ ≤
          finrank (ZMod 2) (LinearMap.range (contractAlt3
            (∑ g : G₆, a g • topFormOn 3 _ (hc g)) v).bilin)

private lemma build_hybrid_wire_rep_on_W1 {N m K₂ s₂ s₆ : ℕ} (P : MCProgram N m)
    (W₁ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (G₂ G₆ : Finset (Fin m)) (_hdisj : Disjoint G₂ G₆)
    (hpart : ∀ g : Fin m, ¬ IsGoodDeg3Gate P g → g ∈ G₂ ∨ g ∈ G₆)
    (eG₂ : Fin K₂ ↪o Fin m) (_hG₂_mem : ∀ κ, eG₂ κ ∈ G₂) (hG₂_surj : ∀ g ∈ G₂, ∃ κ, eG₂ κ = g)
    (eG₆ : Fin s₆ ≃ G₆)
    (Lp : ∀ κ : Fin K₂, MCAffine (N + (eG₂ κ).1))
    (qOp pOp : Fin K₂ → (Fin N → ZMod 2) → ZMod 2)
    (hpOp_def : ∀ κ x, pOp κ x = boolToZ2 (Lp κ).const + ∑ j : Fin (N + (eG₂ κ).1), boolToZ2 ((Lp κ).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
    (hgate₂ : ∀ κ x, P.wireZ2 ⟨N + (eG₂ κ).1, by omega⟩ x = qOp κ x * pOp κ x)
    (hp_deg : ∀ κ, IsDegLe 2 (pOp κ))
    (cOp dOp : Fin s₆ → (Fin N → ZMod 2) → ZMod 2)
    (hgate₆ : ∀ a x, P.wireZ2 ⟨N + (eG₆ a).1.1, by omega⟩ x = cOp a x * dOp a x)
    (hd_deg : ∀ a, IsDegLe 3 (dOp a))
    (J : Finset (Fin K₂)) (eJ : Fin s₂ ≃ J) (qJ : Fin s₂ → W₁ → ZMod 2) (hqJ : ∀ r x, qJ r x = qOp (eJ r).1 x.1)
    (ctail : Fin K₂ → ZMod 2) (lam : Fin K₂ → Fin K₂ → ZMod 2)
    (hlam_supp : ∀ κ a, a ∈ J → lam κ a ≠ 0 → a ≤ κ)
    (hq_W₁ : ∀ κ (x : W₁), qOp κ x.1 = ctail κ + ∑ a ∈ J, lam κ a * qOp a x.1) :
    ∀ (idx : ℕ) (hidx : idx < N + m),
      ∃ (rc : ZMod 2) (rvec : Fin (N + m) → ZMod 2)
        (Pmat : Fin s₂ → W₁ → ZMod 2) (Dmat : Fin s₆ → W₁ → ZMod 2),
        (∀ i, rvec i ≠ 0 → i.1 ≤ idx ∧ IsGoodWire42 P i) ∧
        (∀ r, IsDegLe 2 (Pmat r)) ∧ (∀ a, IsDegLe 3 (Dmat a)) ∧
        (∀ r, idx < N + (eG₂ (eJ r).1).1 → Pmat r = 0) ∧
        (∀ a, idx < N + (eG₆ a).1.1 → Dmat a = 0) ∧
        (IsGoodWire42 P ⟨idx, hidx⟩ → (∀ r, Pmat r = 0) ∧ (∀ a, Dmat a = 0)) ∧
        (∀ x : W₁, P.wireZ2 ⟨idx, hidx⟩ x.1 =
          rc + (∑ i, rvec i * P.wireZ2 i x.1) +
          (∑ r, qJ r x * Pmat r x) + (∑ a, cOp a x.1 * Dmat a x)) := by
  intro idx; induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro hidx; by_cases hgd : IsGoodWire42 P ⟨idx, hidx⟩
    · exact ⟨0, Pi.single ⟨idx, hidx⟩ 1, fun _ _ => 0, fun _ _ => 0,
        fun i hi => by
          have heq : i = ⟨idx, hidx⟩ := by by_contra hne; exact hi (Pi.single_eq_of_ne hne 1)
          subst heq; exact ⟨le_refl _, hgd⟩,
        fun _ => isDegLe_const 2 0, fun _ => isDegLe_const 3 0,
        fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩,
        fun x => by simp [Pi.single_apply]⟩
    · have hgeN : ¬ idx < N := fun h => hgd (by simp [IsGoodWire42, h])
      let g : Fin m := ⟨idx - N, by omega⟩
      have hg_bad : ¬ IsGoodDeg3Gate P g := fun hg => hgd (by simp [IsGoodWire42, hgeN, g, hg])
      rcases hpart g hg_bad with hg₂ | hg₆
      · obtain ⟨κ, hκ_eq⟩ := hG₂_surj g hg₂
        have hκ_val : (eG₂ κ).1 = idx - N := congrArg Fin.val hκ_eq
        have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + (eG₂ κ).1, by omega⟩ := Fin.ext (by dsimp only; omega)
        choose rcj rvj pmj dmj hrvj hpmj_deg hdmj_deg hpmj_supp hdmj_supp _ hwirej using
          fun j : Fin (N + (eG₂ κ).1) => ih j.1 (by have := j.isLt; omega) (by omega)
        refine ⟨ctail κ * (boolToZ2 (Lp κ).const + ∑ j, boolToZ2 ((Lp κ).mask j) * rcj j),
          fun i => ctail κ * ∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i,
          fun r x => ctail κ * (∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) + lam κ (eJ r).1 * pOp κ x.1,
          fun a x => ctail κ * (∑ j, boolToZ2 ((Lp κ).mask j) * dmj j a x),
          ?_, ?_, ?_, ?_, ?_, fun h => absurd h hgd, ?_⟩
        · intro i hi
          have hsum_ne : ∑ j : Fin (N + (eG₂ κ).1), boolToZ2 ((Lp κ).mask j) * rvj j i ≠ 0 :=
            fun h0 => hi (by dsimp only; rw [h0, mul_zero])
          obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
          obtain ⟨hle, hgi⟩ := hrvj j i (fun h0 => hj (by rw [h0, mul_zero]))
          exact ⟨by have := j.isLt; omega, hgi⟩
        · intro r
          exact isDegLe_add (isDegLe_smul _ (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hpmj_deg j r)))
            (isDegLe_smul _ (isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) (hp_deg κ)))
        · intro a
          exact isDegLe_smul _ (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hdmj_deg j a))
        · intro r hlt; funext x
          have hj0 : ∀ j : Fin (N + (eG₂ κ).1), pmj j r x = 0 := fun j =>
            congrFun (hpmj_supp j r (by have := j.isLt; omega)) x
          have hlam0 : lam κ (eJ r).1 = 0 := by
            by_contra hne
            have hle_g : (eG₂ (eJ r).1).1 ≤ (eG₂ κ).1 := eG₂.monotone (hlam_supp κ (eJ r).1 (eJ r).2 hne)
            omega
          simp [hj0, hlam0]
        · intro a hlt; funext x
          have hj0 : ∀ j : Fin (N + (eG₂ κ).1), dmj j a x = 0 := fun j =>
            congrFun (hdmj_supp j a (by have := j.isLt; omega)) x
          simp [hj0]
        · intro x; rw [hidx_eq, hgate₂ κ x.1, hq_W₁ κ x, add_mul, Finset.sum_mul]
          have hsumJ : ∑ a ∈ J, lam κ a * qOp a x.1 * pOp κ x.1 = ∑ r, qJ r x * (lam κ (eJ r).1 * pOp κ x.1) := by
            rw [← Finset.sum_attach J]; exact (Fintype.sum_equiv eJ _ _ fun r => by rw [hqJ]; ring).symm
          have hp_exp : pOp κ x.1 = (boolToZ2 (Lp κ).const + ∑ j, boolToZ2 ((Lp κ).mask j) * rcj j) +
              (∑ i, (∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1) +
              (∑ r, qJ r x * ∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) +
              (∑ a, cOp a x.1 * ∑ j, boolToZ2 ((Lp κ).mask j) * dmj j a x) := by
            rw [hpOp_def κ x.1]
            have hw : ∑ j : Fin (N + (eG₂ κ).1), boolToZ2 ((Lp κ).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
                (∑ j, boolToZ2 ((Lp κ).mask j) * rcj j) +
                (∑ j, ∑ i, boolToZ2 ((Lp κ).mask j) * (rvj j i * P.wireZ2 i x.1)) +
                (∑ j, ∑ r, boolToZ2 ((Lp κ).mask j) * (qJ r x * pmj j r x)) +
                (∑ j, ∑ a, boolToZ2 ((Lp κ).mask j) * (cOp a x.1 * dmj j a x)) := by
              have hterm : ∀ j : Fin (N + (eG₂ κ).1), boolToZ2 ((Lp κ).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
                  ((boolToZ2 ((Lp κ).mask j) * rcj j + ∑ i, boolToZ2 ((Lp κ).mask j) * (rvj j i * P.wireZ2 i x.1)) +
                   ∑ r, boolToZ2 ((Lp κ).mask j) * (qJ r x * pmj j r x)) +
                  ∑ a, boolToZ2 ((Lp κ).mask j) * (cOp a x.1 * dmj j a x) := fun j => by
                rw [hwirej j x, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              simp_rw [hterm, Finset.sum_add_distrib]
            rw [hw, Finset.sum_comm (f := fun j i => boolToZ2 ((Lp κ).mask j) * (rvj j i * P.wireZ2 i x.1)),
                Finset.sum_comm (f := fun j r => boolToZ2 ((Lp κ).mask j) * (qJ r x * pmj j r x)),
                Finset.sum_comm (f := fun j a => boolToZ2 ((Lp κ).mask j) * (cOp a x.1 * dmj j a x))]
            have hrv_pull : (∑ i : Fin (N + m), ∑ j : Fin (N + (eG₂ κ).1), boolToZ2 ((Lp κ).mask j) * (rvj j i * P.wireZ2 i x.1)) =
                ∑ i, (∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1 :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
            have hq_pull : (∑ r : Fin s₂, ∑ j : Fin (N + (eG₂ κ).1), boolToZ2 ((Lp κ).mask j) * (qJ r x * pmj j r x)) =
                ∑ r, qJ r x * ∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x :=
              Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            have hc_pull : (∑ a : Fin s₆, ∑ j : Fin (N + (eG₂ κ).1), boolToZ2 ((Lp κ).mask j) * (cOp a x.1 * dmj j a x)) =
                ∑ a, cOp a x.1 * ∑ j, boolToZ2 ((Lp κ).mask j) * dmj j a x :=
              Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            rw [hrv_pull, hq_pull, hc_pull]; ring
          rw [hsumJ]; conv_lhs => arg 1; rw [hp_exp]
          have hcombQ : ctail κ * (∑ r : Fin s₂, qJ r x * ∑ j : Fin (N + (eG₂ κ).1), boolToZ2 ((Lp κ).mask j) * pmj j r x) +
              (∑ r : Fin s₂, qJ r x * (lam κ (eJ r).1 * pOp κ x.1)) =
              ∑ r : Fin s₂, qJ r x * (ctail κ * (∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) + lam κ (eJ r).1 * pOp κ x.1) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
          have hcombC : ctail κ * (∑ a : Fin s₆, cOp a x.1 * ∑ j : Fin (N + (eG₂ κ).1), boolToZ2 ((Lp κ).mask j) * dmj j a x) =
              ∑ a : Fin s₆, cOp a x.1 * (ctail κ * ∑ j, boolToZ2 ((Lp κ).mask j) * dmj j a x) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
          have hcombR : ctail κ * (∑ i : Fin (N + m), (∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1) =
              ∑ i : Fin (N + m), (ctail κ * ∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [mul_add, mul_add, mul_add, hcombR, hcombC]
          calc ctail κ * (boolToZ2 (Lp κ).const + ∑ j, boolToZ2 ((Lp κ).mask j) * rcj j) +
                (∑ i, ctail κ * (∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1) +
                ctail κ * (∑ r, qJ r x * ∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) +
                (∑ a, cOp a x.1 * (ctail κ * ∑ j, boolToZ2 ((Lp κ).mask j) * dmj j a x)) +
                ∑ r, qJ r x * (lam κ (eJ r).1 * pOp κ x.1)
              = ctail κ * (boolToZ2 (Lp κ).const + ∑ j, boolToZ2 ((Lp κ).mask j) * rcj j) +
                (∑ i, ctail κ * (∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1) +
                (ctail κ * (∑ r, qJ r x * ∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) +
                  ∑ r, qJ r x * (lam κ (eJ r).1 * pOp κ x.1)) +
                ∑ a, cOp a x.1 * (ctail κ * ∑ j, boolToZ2 ((Lp κ).mask j) * dmj j a x) := by ring
            _ = _ := by rw [hcombQ]
      · -- Case `(3, 3)` gate `g ∈ G₆`: wire value is directly `cOp a₀ * dOp a₀`!
        let a₀ : Fin s₆ := eG₆.symm ⟨g, hg₆⟩
        have ha₀_val : (eG₆ a₀).1 = g := congrArg Subtype.val (eG₆.apply_symm_apply ⟨g, hg₆⟩)
        have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + (eG₆ a₀).1.1, by omega⟩ :=
          Fin.ext (by dsimp only; rw [ha₀_val]; dsimp only [g]; omega)
        refine ⟨0, 0, fun _ _ => 0, fun a x => if a = a₀ then dOp a₀ x.1 else 0,
          fun _ hi => absurd rfl hi,
          fun _ => isDegLe_const 2 0,
          fun a => by
            by_cases ha : a = a₀
            · subst ha; simpa using isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) (hd_deg a₀)
            · simpa [ha] using isDegLe_const 3 0,
          fun _ _ => rfl,
          fun a hlt => funext fun x => by
            have hne : a ≠ a₀ := fun h => by
              subst h; have : (eG₆ a₀).1.1 = idx - N := congrArg Fin.val ha₀_val; omega
            simp [hne],
          fun h => absurd h hgd,
          fun x => by
            rw [hidx_eq, hgate₆ a₀ x.1]
            simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, zero_add]
            rw [Finset.sum_eq_single a₀]
            · simp
            · intro a _ hne; simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ a₀) hmem⟩

private structure HybridWireRepW1 {N m : ℕ} (t₂ t₆ : ℕ) (P : MCProgram N m) where
  W₁ : Submodule (ZMod 2) (Fin N → ZMod 2)
  s₂ : ℕ
  s₆ : ℕ
  gIdx₂ : Fin s₂ → Fin m
  gIdx₆ : Fin s₆ → Fin m
  G_hi : Finset (Fin m)
  qJ : Fin s₂ → W₁ → ZMod 2
  ωJ : Fin s₂ → Alt2FormOn W₁
  LqJ : ∀ r : Fin s₂, MCAffine (N + (gIdx₂ r).1)
  cJ : Fin s₆ → W₁ → ZMod 2
  LcJ : ∀ a : Fin s₆, MCAffine (N + (gIdx₆ a).1)
  rcW : Fin (N + m) → ZMod 2
  rvW : Fin (N + m) → Fin (N + m) → ZMod 2
  pmW : Fin (N + m) → Fin s₂ → W₁ → ZMod 2
  dmW : Fin (N + m) → Fin s₆ → W₁ → ZMod 2
  hcod : N - finrank (ZMod 2) W₁ ≤ 2 * t₂ ^ 2 + t₂ * t₆ + 2 * t₂
  hs₂_le : s₂ ≤ t₂
  hs₆_le : s₆ ≤ t₆
  hG_hi_card : G_hi.card ≤ t₂ + t₆
  hG_hi_mem : ∀ g : Fin m, ¬ IsGoodDeg3Gate P g → g ∈ G_hi
  hqJ_deg : ∀ r, IsDegLe 2 (qJ r)
  hqJ_aff : ∀ r (x : W₁), qJ r x = boolToZ2 (LqJ r).const + ∑ j : Fin (N + (gIdx₂ r).1), boolToZ2 ((LqJ r).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
  hωJ_eq : ∀ r (x y : W₁), (ωJ r).bilin x y = polarForm (qJ r) x y
  hcJ_deg : ∀ a, IsDegLe 3 (cJ a)
  hcJ_aff : ∀ a (x : W₁), cJ a x = boolToZ2 (LcJ a).const + ∑ j : Fin (N + (gIdx₆ a).1), boolToZ2 ((LcJ a).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
  hrk_ω : ∀ b : Fin s₂ → ZMod 2, b ≠ 0 → 4 * s₂ + 2 * s₆ + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ r, b r • (ωJ r).bilin))
  hrk_τ : ∀ a : Fin s₆ → ZMod 2, a ≠ 0 → ∀ v : W₁, v ≠ 0 →
    max (cubicKoszulRankBound s₆) (2 * s₂ + 2 * s₆ + 2) ≤
      finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ r, a r • topFormOn 3 (cJ r) (hcJ_deg r)) v).bilin)
  hrvW_supp : ∀ j i, rvW j i ≠ 0 → i.1 ≤ j.1 ∧ IsGoodWire42 P i
  hpmW_deg : ∀ j r, IsDegLe 2 (pmW j r)
  hdmW_deg : ∀ j a, IsDegLe 3 (dmW j a)
  hpmW_supp : ∀ j r, j.1 < N + (gIdx₂ r).1 → pmW j r = 0
  hdmW_supp : ∀ j a, j.1 < N + (gIdx₆ a).1 → dmW j a = 0
  hpmW_good : ∀ j, IsGoodWire42 P j → (∀ r, pmW j r = 0) ∧ (∀ a, dmW j a = 0)
  hwireW : ∀ j (x : W₁), P.wireZ2 j x.1 = rcW j + (∑ i, rvW j i * P.wireZ2 i x.1) +
    (∑ r, qJ r x * pmW j r x) + (∑ a, cJ a x * dmW j a x)

private lemma hybrid_wire_rep_on_W1 {N m t₂ t₆ : ℕ} (P : MCProgram N m)
    (hhyb : IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ P) :
    Nonempty (HybridWireRepW1 t₂ t₆ P) := by
  classical
  obtain ⟨G₂, G₆, Lq, Lp, Lc, Ld, hdisj, hG₂_card, hG₆_card, hpart, hG₂_spec, hG₆_spec, hrk₆⟩ := hhyb
  let eG₂ : Fin G₂.card ↪o Fin m := G₂.orderEmbOfFin rfl
  let eG₆ : Fin G₆.card ≃ G₆ := (Fintype.equivFinOfCardEq (by simp)).symm
  let qOp : Fin G₂.card → (Fin N → ZMod 2) → ZMod 2 := fun κ x =>
    boolToZ2 (Lq (eG₂ κ)).const + ∑ j : Fin (N + (eG₂ κ).1), boolToZ2 ((Lq (eG₂ κ)).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let pOp : Fin G₂.card → (Fin N → ZMod 2) → ZMod 2 := fun κ x =>
    boolToZ2 (Lp (eG₂ κ)).const + ∑ j : Fin (N + (eG₂ κ).1), boolToZ2 ((Lp (eG₂ κ)).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let cOp : Fin G₆.card → (Fin N → ZMod 2) → ZMod 2 := fun a x =>
    boolToZ2 (Lc (eG₆ a).1).const + ∑ j : Fin (N + (eG₆ a).1.1), boolToZ2 ((Lc (eG₆ a).1).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let dOp : Fin G₆.card → (Fin N → ZMod 2) → ZMod 2 := fun a x =>
    boolToZ2 (Ld (eG₆ a).1).const + ∑ j : Fin (N + (eG₆ a).1.1), boolToZ2 ((Ld (eG₆ a).1).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  have hq_deg : ∀ κ, IsDegLe 2 (qOp κ) := fun κ => (hG₂_spec (eG₂ κ) (G₂.orderEmbOfFin_mem rfl κ)).2.2.1
  have hp_deg : ∀ κ, IsDegLe 2 (pOp κ) := fun κ => (hG₂_spec (eG₂ κ) (G₂.orderEmbOfFin_mem rfl κ)).2.2.2
  have hc_deg : ∀ a, IsDegLe 3 (cOp a) := fun a => (hG₆_spec (eG₆ a).1 (eG₆ a).2).2.2.1
  have hd_deg : ∀ a, IsDegLe 3 (dOp a) := fun a => (hG₆_spec (eG₆ a).1 (eG₆ a).2).2.2.2
  choose BopRaw hBopRaw using fun κ : Fin G₂.card => polarForm_bilinear (hq_deg κ)
  let Bop : Fin G₂.card → Alt2FormOn (Fin N → ZMod 2) := fun κ =>
    ⟨BopRaw κ, fun x => by rw [hBopRaw κ x x, polarForm_self]⟩
  let s₀ := finrank (ZMod 2) (Submodule.span (ZMod 2)
    (Set.range fun κ : Fin G₂.card => ((Bop κ).restrict (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2))).bilin))
  have hs₀_le : s₀ ≤ t₂ :=
    le_trans (finrank_span_range_le_card (fun κ : Fin G₂.card =>
      ((Bop κ).restrict (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2))).bilin)) hG₂_card
  obtain ⟨Vstar, _, hVstar_codim, hVstar_min⟩ :=
    peel_alt2_span_to_min_rank_add Bop 2 (t₂ + t₆) s₀ ⊤ rfl
  rw [finrank_top, Module.finrank_fin_fun] at hVstar_codim
  obtain ⟨J, hJ_li, hJ_span, hJ_card⟩ :=
    chronological_basis_subset (K := ZMod 2) (fun κ : Fin G₂.card => ((Bop κ).restrict Vstar).bilin)
  choose lam hlam_supp hlam_eq using hJ_span
  have hex_aff : ∀ κ : Fin G₂.card, ∃ (L : Vstar →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
      ∀ z : Vstar, qOp κ z.1 = L z + c + ∑ a ∈ J, lam κ a * qOp a z.1 := fun κ => by
    let diff : Vstar → ZMod 2 := fun z => qOp κ z.1 + ∑ a ∈ J, lam κ a * qOp a z.1
    obtain ⟨L, c, hLc⟩ := (polarForm_eq_zero_iff_affine diff).mp fun x y => by
      have h1 : polarForm diff x y = polarForm (fun z : Vstar => qOp κ z.1) x y +
          ∑ a ∈ J, lam κ a * polarForm (fun z : Vstar => qOp a z.1) x y := by
        change polarForm ((fun z : Vstar => qOp κ z.1) + fun z : Vstar => ∑ a ∈ J, lam κ a * qOp a z.1) x y = _
        rw [polarForm_add_fn, polarForm_sum_fn]; congr 1
        exact Finset.sum_congr rfl fun a _ => polarForm_smul_fn _ _ _ _
      rw [h1]
      simp_rw [show ∀ k, polarForm (fun z : Vstar => qOp k z.1) x y = ((Bop k).restrict Vstar).bilin x y from
        fun k => (hBopRaw k x.1 y.1).symm]
      have hl := LinearMap.congr_fun (LinearMap.congr_fun (hlam_eq κ) x) y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hl; rw [hl, zmod2_add_self]
    exact ⟨L, c, fun z => by
      have hz := hLc z; dsimp only [diff] at hz
      calc qOp κ z.1 = (qOp κ z.1 + ∑ a ∈ J, lam κ a * qOp a z.1) + ∑ a ∈ J, lam κ a * qOp a z.1 := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [hz]⟩
  choose Ltail ctail htail using hex_aff
  let W1_V : Submodule (ZMod 2) Vstar := ⨅ κ : Fin G₂.card, LinearMap.ker (Ltail κ)
  let W₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := W1_V.map Vstar.subtype
  have hW₁_le : W₁ ≤ Vstar := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hW₁_codim : finrank (ZMod 2) Vstar - finrank (ZMod 2) W₁ ≤ G₂.card := by
    rw [Submodule.finrank_map_subtype_eq Vstar W1_V]
    exact codim_iInf_ker_le Ltail
  have hq_W₁ : ∀ (κ : Fin G₂.card) (x : W₁), qOp κ x.1 = ctail κ + ∑ a ∈ J, lam κ a * qOp a x.1 := fun κ x => by
    rcases x.2 with ⟨z, hz, hzx⟩; have h := htail κ z
    have hL0 : Ltail κ z = 0 := (Submodule.mem_iInf _).mp hz κ
    have hzx' : z.1 = x.1 := hzx; rw [hL0, zero_add, hzx'] at h; exact h
  have hcod_tot : N - finrank (ZMod 2) W₁ ≤ 2 * t₂ ^ 2 + t₂ * t₆ + 2 * t₂ := by
    have htri : 2 * (s₀ * (s₀ + 1) / 2) ≤ t₂ ^ 2 + t₂ := by
      have hdiv : 2 * (s₀ * (s₀ + 1) / 2) ≤ s₀ * (s₀ + 1) := Nat.mul_div_le _ 2
      have hmul : s₀ * (s₀ + 1) ≤ t₂ * (t₂ + 1) := Nat.mul_le_mul hs₀_le (by omega)
      nlinarith
    have hbon : (t₂ + t₆) * s₀ ≤ t₂ ^ 2 + t₂ * t₆ := by nlinarith
    have h1 : finrank (ZMod 2) Vstar ≤ N := by have := Submodule.finrank_le Vstar; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₁ ≤ finrank (ZMod 2) Vstar := Submodule.finrank_mono hW₁_le
    omega
  let eJ : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (by simp)).symm
  let qJ : Fin J.card → W₁ → ZMod 2 := fun r x => qOp (eJ r).1 x.1
  let ωJ : Fin J.card → Alt2FormOn W₁ := fun r => (Bop (eJ r).1).restrict W₁
  let cJ : Fin G₆.card → W₁ → ZMod 2 := fun a x => cOp a x.1
  have hJ_le : J.card ≤ t₂ := le_trans (by have := Finset.card_le_univ J; simpa using this) hG₂_card
  have hrk_ω : ∀ b : Fin J.card → ZMod 2, b ≠ 0 →
      4 * J.card + 2 * G₆.card + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ r, b r • (ωJ r).bilin)) := fun b hb => by
    let ΩV := ∑ r : Fin J.card, b r • ((Bop (eJ r).1).restrict Vstar).bilin
    have hΩV_ne : ΩV ≠ 0 := fun h0 => hb (funext fun r => by
      have hlin := Fintype.linearIndependent_iff.mp hJ_li (fun a : J => b (eJ.symm a))
      simpa using hlin (by rw [← h0]; exact Fintype.sum_equiv eJ.symm _ _ fun r => by simp) (eJ r))
    have hminV := hVstar_min ΩV (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(eJ r).1, rfl⟩)) hΩV_ne
    rw [← hJ_card] at hminV
    let eW : W1_V ≃ₗ[ZMod 2] W₁ := Submodule.equivMapOfInjective Vstar.subtype Subtype.val_injective W1_V
    have hrk_eq : finrank (ZMod 2) (LinearMap.range (∑ r, b r • (ωJ r).bilin)) =
        finrank (ZMod 2) (LinearMap.range (restrictBilin ΩV W1_V)) := by
      let Φ : (W₁ →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (W1_V →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun f => f.comp eW.toLinearMap, invFun := fun g => g.comp eW.symm.toLinearMap,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
          left_inv := fun f => LinearMap.ext fun x => by simp,
          right_inv := fun g => LinearMap.ext fun x => by simp }
      have hmap : (LinearMap.range (∑ r, b r • (ωJ r).bilin)).map Φ.toLinearMap =
          LinearMap.range (restrictBilin ΩV W1_V) := by
        ext f; simp only [Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; refine ⟨eW.symm x, LinearMap.ext fun y => ?_⟩
          have hx : (eW.symm x).1.1 = x.1 := congrArg Subtype.val (eW.apply_symm_apply x)
          simp [Φ, ΩV, ωJ, Alt2FormOn.restrict, restrictBilin, hx]; rfl
        · rintro ⟨x, rfl⟩; refine ⟨(∑ r, b r • (ωJ r).bilin) (eW x), ⟨eW x, rfl⟩, LinearMap.ext fun y => ?_⟩
          simp [Φ, ΩV, ωJ, Alt2FormOn.restrict, restrictBilin]; rfl
      rw [← hmap, Φ.finrank_map_eq]
    have hdrop := finrank_range_restrict_ge ΩV W1_V
    have hdim_eq : finrank (ZMod 2) W₁ = finrank (ZMod 2) W1_V := Submodule.finrank_map_subtype_eq Vstar W1_V
    rw [hrk_eq]; omega
  have hcJ_deg : ∀ a : Fin G₆.card, IsDegLe 3 (cJ a) := fun a =>
    isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) (hc_deg a)
  have hrk_τ : ∀ a : Fin G₆.card → ZMod 2, a ≠ 0 → ∀ v : W₁, v ≠ 0 →
      max (cubicKoszulRankBound G₆.card) (2 * J.card + 2 * G₆.card + 2) ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ r, a r • topFormOn 3 (cJ r) (hcJ_deg r)) v).bilin) := by
    intro a ha v hv
    let aG : G₆ → ZMod 2 := fun g => a (eG₆.symm g)
    have haG : aG ≠ 0 := fun h0 => ha (funext fun r => by have := congrFun h0 (eG₆ r); simpa [aG] using this)
    have hcG : ∀ g : G₆, IsDegLe 3 (fun x => boolToZ2 (Lc g.1).const +
        ∑ j : Fin (N + g.1.1), boolToZ2 ((Lc g.1).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) :=
      fun g => (hG₆_spec g.1 g.2).2.2.1
    have hv_ne : v.1 ≠ 0 := fun h0 => hv (Subtype.ext h0)
    have hfull := hrk₆ hcG aG haG v.1 hv_ne
    have hbilin_eq : (contractAlt3 (∑ r, a r • topFormOn 3 (cJ r) (hcJ_deg r)) v).bilin =
        restrictBilin (contractAlt3 (∑ g : G₆, aG g • topFormOn 3 _ (hcG g)) v.1).bilin W₁ := by
      ext x y
      change (∑ r, a r • topFormOn 3 (cJ r) (hcJ_deg r)) ![v, x, y] =
        (∑ g : G₆, aG g • topFormOn 3 _ (hcG g)) ![v.1, x.1, y.1]
      rw [altFormOn_sum_apply, altFormOn_sum_apply]
      refine Fintype.sum_equiv eG₆ _ _ fun r => ?_
      simp only [smul_apply, smul_eq_mul, aG, eG₆.symm_apply_apply]
      refine congrArg (a r * ·) ?_
      change f2DerivIter ![v, x, y] (fun z : W₁ => cOp r z.1) 0 = f2DerivIter ![v.1, x.1, y.1] (cOp r) 0
      rw [f2DerivIter_comp_add (fun z : W₁ => z.1) (fun _ _ => rfl)]
      congr 1; ext i; fin_cases i <;> rfl
    rw [hbilin_eq]
    have hdrop := finrank_range_restrict_ge (contractAlt3 (∑ g : G₆, aG g • topFormOn 3 _ (hcG g)) v.1).bilin W₁
    rw [Module.finrank_fin_fun] at hdrop
    have hmono : max (cubicKoszulRankBound G₆.card) (2 * J.card + 2 * G₆.card + 2) ≤
        max (cubicKoszulRankBound t₆) (2 * t₂ + 2 * t₆ + 2) :=
      max_le_max (cubicKoszulRankBound_mono hG₆_card) (by omega)
    unfold hybridCubicRankBound at hfull
    omega
  have hrep := build_hybrid_wire_rep_on_W1 P W₁ G₂ G₆ hdisj hpart eG₂
    (fun κ => G₂.orderEmbOfFin_mem rfl κ)
    (fun g hg => ⟨(G₂.orderIsoOfFin rfl).symm ⟨g, hg⟩,
      Subtype.ext_iff.mp ((G₂.orderIsoOfFin rfl).apply_symm_apply ⟨g, hg⟩)⟩)
    eG₆ (fun κ => Lp (eG₂ κ)) qOp pOp (fun _ _ => rfl)
    (fun κ => (hG₂_spec (eG₂ κ) (G₂.orderEmbOfFin_mem rfl κ)).2.1) hp_deg
    cOp dOp (fun a => (hG₆_spec (eG₆ a).1 (eG₆ a).2).2.1) hd_deg
    J eJ qJ (fun _ _ => rfl) ctail lam (fun κ a _ h => (hlam_supp κ a h).2) hq_W₁
  choose rcW rvW pmW dmW hrvW_supp hpmW_deg hdmW_deg hpmW_supp hdmW_supp hpmW_good hwireW using
    fun j : Fin (N + m) => hrep j.1 j.isLt
  refine ⟨⟨W₁, J.card, G₆.card, fun r => eG₂ (eJ r).1, fun a => (eG₆ a).1, G₂ ∪ G₆,
    qJ, ωJ, fun r => Lq (eG₂ (eJ r).1), cJ, fun a => Lc (eG₆ a).1,
    rcW, rvW, pmW, dmW, hcod_tot, hJ_le, hG₆_card,
    le_trans (Finset.card_union_le G₂ G₆) (by omega),
    fun g hg => Finset.mem_union.mpr (hpart g hg),
    fun r => isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) (hq_deg (eJ r).1),
    fun _ _ => rfl, fun r x y => hBopRaw (eJ r).1 x.1 y.1,
    hcJ_deg, fun _ _ => rfl, hrk_ω, hrk_τ,
    hrvW_supp, hpmW_deg, hdmW_deg, hpmW_supp, hdmW_supp, hpmW_good, hwireW⟩⟩

private lemma hybrid_chron_elim_on_W2 {N m t₂ t₆ : ℕ} (P : MCProgram N m)
    (R : HybridWireRepW1 t₂ t₆ P) :
    ∃ W₂ : Submodule (ZMod 2) (Fin N → ZMod 2),
      W₂ ≤ R.W₁ ∧ finrank (ZMod 2) R.W₁ - finrank (ZMod 2) W₂ ≤ t₂ * (t₂ + t₆) ∧
      ∀ (idx : ℕ), idx ≤ N + m → ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        (∀ j, α j ≠ 0 → j.1 < idx) →
        IsDegLe 3 (fun x : R.W₁ => c₀ + ∑ j, α j * P.wireZ2 j x.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          (∀ j, β j ≠ 0 → j.1 < idx ∧ IsGoodWire42 P j) ∧
          ∀ x : W₂, c₀ + ∑ j, α j * P.wireZ2 j x.1 = c' + ∑ j, β j * P.wireZ2 j x.1 := by
  classical
  rcases R with ⟨W₁, s₂, s₆, gIdx₂, gIdx₆, G_hi, qJ, ωJ, LqJ, cJ, LcJ, rcW, rvW, pmW, dmW,
    _, hs₂_le, hs₆_le, hG_hi_card, hG_hi_mem, hqJ_deg, hqJ_aff, hωJ_eq, hcJ_deg, hcJ_aff,
    hrk_ω, hrk_τ, hrvW_supp, hpmW_deg, hdmW_deg, hpmW_supp, hdmW_supp, hpmW_good, hwireW⟩
  let Kdeg3 : Submodule (ZMod 2) (Fin (N + m) → ZMod 2) :=
    { carrier := {α | IsDegLe 3 (fun x : W₁ => ∑ j : Fin (N + m), α j * P.wireZ2 j x.1)}
      zero_mem' := by simpa using isDegLe_const 3 (0 : ZMod 2)
      add_mem' := fun {α β} hα hβ => by
        change IsDegLe 3 (fun x : W₁ => ∑ j, (α + β) j * P.wireZ2 j x.1)
        rw [show (fun x : W₁ => ∑ j, (α + β) j * P.wireZ2 j x.1) = (fun x => ∑ j, α j * P.wireZ2 j x.1) +
          (fun x => ∑ j, β j * P.wireZ2 j x.1) from funext fun x => by simp [add_mul, Finset.sum_add_distrib]]
        exact isDegLe_add hα hβ
      smul_mem' := fun c {α} hα => by
        change IsDegLe 3 (fun x : W₁ => ∑ j, (c • α) j * P.wireZ2 j x.1)
        rw [show (fun x : W₁ => ∑ j, (c • α) j * P.wireZ2 j x.1) = fun x => c * ∑ j, α j * P.wireZ2 j x.1 from
          funext fun x => by simp [Finset.mul_sum, mul_assoc]]
        exact isDegLe_smul c hα }
  have hcollapse_K : ∀ α : Kdeg3,
      ∃ (coeff : Fin s₆ → ZMod 2) (L : Fin s₂ → W₁ →ₗ[ZMod 2] ZMod 2) (e : Fin s₂ → ZMod 2),
        (∀ x : W₁, ∑ a, cJ a x * (∑ j, α.1 j * dmW j a x) = ∑ a, coeff a * cJ a x) ∧
        (∀ a, (fun x : W₁ => ∑ j, α.1 j * dmW j a x) = 0 → coeff a = 0) ∧
        (∀ x : W₁, ∑ r, qJ r x * (∑ j, α.1 j * pmW j r x) = ∑ r, (L r x + e r) * qJ r x) := fun α => by
    have hsum_deg3 : IsDegLe 3 (fun x : W₁ =>
        (∑ r, qJ r x * (∑ j, α.1 j * pmW j r x)) + ∑ a, cJ a x * (∑ j, α.1 j * dmW j a x)) := by
      rw [show (fun x : W₁ => (∑ r, qJ r x * (∑ j, α.1 j * pmW j r x)) + ∑ a, cJ a x * (∑ j, α.1 j * dmW j a x)) =
          (fun x : W₁ => ∑ j, α.1 j * P.wireZ2 j x.1) +
          (fun x : W₁ => (∑ j, α.1 j * rcW j) + ∑ j, ∑ i, (α.1 j * rvW j i) * P.wireZ2 i x.1) from funext fun x => by
        have h1 : ∑ j, α.1 j * P.wireZ2 j x.1 =
            ((∑ j, α.1 j * rcW j) + ∑ j, ∑ i, (α.1 j * rvW j i) * P.wireZ2 i x.1) +
            ((∑ r, qJ r x * ∑ j, α.1 j * pmW j r x) + ∑ a, cJ a x * ∑ j, α.1 j * dmW j a x) := by
          calc ∑ j, α.1 j * P.wireZ2 j x.1
              = ∑ j, α.1 j * (rcW j + (∑ i, rvW j i * P.wireZ2 i x.1) +
                  (∑ r, qJ r x * pmW j r x) + (∑ a, cJ a x * dmW j a x)) :=
                  Finset.sum_congr rfl fun j _ => by rw [hwireW j x]
            _ = _ := by
                  have hexp : ∀ j : Fin (N + m), α.1 j * (rcW j + (∑ i, rvW j i * P.wireZ2 i x.1) +
                      (∑ r, qJ r x * pmW j r x) + (∑ a, cJ a x * dmW j a x)) =
                      ((α.1 j * rcW j + ∑ i, (α.1 j * rvW j i) * P.wireZ2 i x.1) +
                       ∑ r, α.1 j * (qJ r x * pmW j r x)) + ∑ a, α.1 j * (cJ a x * dmW j a x) := fun j => by
                    rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
                      (Finset.sum_congr rfl fun i _ => by ring)) rfl) rfl
                  simp_rw [hexp, Finset.sum_add_distrib]
                  rw [Finset.sum_comm (f := fun j r => α.1 j * (qJ r x * pmW j r x)),
                      Finset.sum_comm (f := fun j a => α.1 j * (cJ a x * dmW j a x))]
                  have hq' : ∑ r, ∑ j, α.1 j * (qJ r x * pmW j r x) = ∑ r, qJ r x * ∑ j, α.1 j * pmW j r x :=
                    Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
                  have hc' : ∑ a, ∑ j, α.1 j * (cJ a x * dmW j a x) = ∑ a, cJ a x * ∑ j, α.1 j * dmW j a x :=
                    Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
                  rw [hq', hc']; ring
        dsimp only [Pi.add_apply]; rw [h1]
        have h2 : (2 : ZMod 2) = 0 := by decide
        ring_nf; simp [h2]]
      refine isDegLe_add α.2 (isDegLe_add (isDegLe_const 3 _) (isDegLe_sum Finset.univ _ fun j _ =>
        isDegLe_sum Finset.univ _ fun i _ => ?_))
      by_cases hrv : rvW j i = 0
      · simp [hrv, isDegLe_const 3 0]
      · exact isDegLe_smul _ (isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) (isGoodWire42_deg3 P i (hrvW_supp j i hrv).2))
    exact hybrid_deg6_cubic_and_deg4_quad_collapse qJ hqJ_deg ωJ hωJ_eq cJ hcJ_deg hrk_ω hrk_τ
      (fun r x => ∑ j, α.1 j * pmW j r x) (fun r => isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hpmW_deg j r))
      (fun a x => ∑ j, α.1 j * dmW j a x) (fun a => isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hdmW_deg j a))
      hsum_deg3
  choose coeffK LK eK hcoeffK hcoeffK_supp hLK using hcollapse_K
  have hrk_2s : ∀ b : Fin s₂ → ZMod 2, b ≠ 0 → 2 * s₂ + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ r, b r • (ωJ r).bilin)) :=
    fun b hb => by have := hrk_ω b hb; omega
  have hLK_uniq : ∀ (α : Kdeg3) (L' : Fin s₂ → W₁ →ₗ[ZMod 2] ZMod 2) (e' : Fin s₂ → ZMod 2),
      (∀ x : W₁, ∑ r, qJ r x * (∑ j, α.1 j * pmW j r x) = ∑ r, (L' r x + e' r) * qJ r x) →
      (∀ r, L' r = LK α r) ∧ (∀ r, e' r = eK α r) := fun α L' e' h' => by
    have hdiff := linear_quad_sum_unique qJ hqJ_deg ωJ hωJ_eq hrk_2s
      (fun r => L' r + LK α r) (fun r => e' r + eK α r) fun x => by
      have h1 : ∑ r, (L' r x + LK α r x + (e' r + eK α r)) * qJ r x =
          (∑ r, (L' r x + e' r) * qJ r x) + (∑ r, (LK α r x + eK α r) * qJ r x) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
      change ∑ r, (L' r x + LK α r x + (e' r + eK α r)) * qJ r x = 0
      rw [h1, ← h' x, ← hLK α x, zmod2_add_self]
    refine ⟨fun r => LinearMap.ext fun x => ?_, fun r => ?_⟩
    · have h0 := LinearMap.congr_fun (hdiff.1 r) x; simp only [LinearMap.add_apply, LinearMap.zero_apply] at h0
      calc L' r x = (L' r x + LK α r x) + LK α r x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [h0, zero_add]
    · have h0 := hdiff.2 r
      calc e' r = (e' r + eK α r) + eK α r := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [h0, zero_add]
  let ΦL : Fin s₂ → Kdeg3 →ₗ[ZMod 2] (W₁ →ₗ[ZMod 2] ZMod 2) := fun r =>
    { toFun := fun α => LK α r
      map_add' := fun α β => (hLK_uniq (α + β) (fun r' => LK α r' + LK β r') (fun r' => eK α r' + eK β r') fun x => by
        have hL : ∑ r', qJ r' x * ∑ j, (α + β).1 j * pmW j r' x =
            (∑ r', qJ r' x * ∑ j, α.1 j * pmW j r' x) + (∑ r', qJ r' x * ∑ j, β.1 j * pmW j r' x) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r' _ => ?_
          rw [← mul_add, ← Finset.sum_add_distrib]; refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
          change (α.1 j + β.1 j) * pmW j r' x = _; ring
        rw [hL, hLK α x, hLK β x, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r' _ => by simp only [LinearMap.add_apply]; ring).1 r |>.symm
      map_smul' := fun c α => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp only [zero_smul, map_zero]; exact ((hLK_uniq 0 (fun _ => 0) (fun _ => 0) fun x => by simp).1 r).symm
        · simp }
  let projHi : Kdeg3 →ₗ[ZMod 2] (G_hi → ZMod 2) :=
    { toFun := fun α g => α.1 ⟨N + g.1.1, by omega⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker_le : ∀ r : Fin s₂, LinearMap.ker projHi ≤ LinearMap.ker (ΦL r) := fun r α hα => by
    have hpm0 : ∀ r' x, ∑ j, α.1 j * pmW j r' x = 0 := fun r' x => Finset.sum_eq_zero fun j _ => by
      by_cases hgd : IsGoodWire42 P j
      · rw [(hpmW_good j hgd).1 r']; simp
      · have hgeN : ¬ j.1 < N := fun h => hgd (by simp [IsGoodWire42, h])
        let g : Fin m := ⟨j.1 - N, by omega⟩
        have hg_mem : g ∈ G_hi := hG_hi_mem g fun hg => hgd (by simp [IsGoodWire42, hgeN, g, hg])
        have hα0 : α.1 j = 0 := by
          rw [show j = ⟨N + g.1, by omega⟩ from Fin.ext (by dsimp only [g]; omega)]
          exact congrFun hα ⟨g, hg_mem⟩
        rw [hα0, zero_mul]
    exact ((hLK_uniq α (fun _ => 0) (fun _ => 0) fun x => by simp [hpm0]).1 r).symm
  let d := finrank (ZMod 2) (LinearMap.range projHi)
  have hd_le : d ≤ t₂ + t₆ := by
    have h1 : d ≤ G_hi.card := by
      have := Submodule.finrank_le (LinearMap.range projHi); rw [Module.finrank_pi_fintype] at this; simpa [d] using this
    exact le_trans h1 hG_hi_card
  let bRange := Module.finBasis (ZMod 2) (LinearMap.range projHi)
  choose αBasis hαBasis using fun i : Fin d => (LinearMap.mem_range.mp (bRange i).2)
  let evalBasis : W₁ →ₗ[ZMod 2] (Fin s₂ × Fin d → ZMod 2) :=
    { toFun := fun z p => ΦL p.1 (αBasis p.2) z
      map_add' := fun x y => funext fun p => map_add _ x y
      map_smul' := fun c x => funext fun p => map_smul _ c x }
  let W₂ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker evalBasis).map W₁.subtype
  have hW₂_le : W₂ ≤ W₁ := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hW₂_codim : finrank (ZMod 2) W₁ - finrank (ZMod 2) W₂ ≤ t₂ * (t₂ + t₆) := by
    rw [Submodule.finrank_map_subtype_eq W₁ (LinearMap.ker evalBasis)]
    have hrn := LinearMap.finrank_range_add_finrank_ker evalBasis
    have hrg : finrank (ZMod 2) (LinearMap.range evalBasis) ≤ s₂ * d := by
      have := Submodule.finrank_le (LinearMap.range evalBasis); rw [Module.finrank_pi_fintype] at this; simpa using this
    have hsd : s₂ * d ≤ t₂ * (t₂ + t₆) := Nat.mul_le_mul hs₂_le hd_le
    omega
  have hLK_W₂ : ∀ (α : Kdeg3) (r : Fin s₂) (x : W₂), LK α r ⟨x.1, hW₂_le x.2⟩ = 0 := fun α r x => by
    rcases x.2 with ⟨z, hz, hzx⟩; rw [show (⟨x.1, hW₂_le x.2⟩ : W₁) = z from Subtype.ext hzx.symm]
    let y : LinearMap.range projHi := ⟨projHi α, ⟨α, rfl⟩⟩; let c : Fin d → ZMod 2 := bRange.repr y
    have hy_eq : projHi α = ∑ i : Fin d, c i • projHi (αBasis i) := by
      have h1 := congrArg Subtype.val (bRange.sum_repr y).symm
      simp only [y, Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
      rw [h1]; exact Finset.sum_congr rfl fun i _ => by rw [hαBasis i]
    have hker_diff : α + ∑ i : Fin d, c i • αBasis i ∈ LinearMap.ker projHi := by
      change projHi (α + ∑ i, c i • αBasis i) = 0; rw [map_add, map_sum]; simp_rw [map_smul]; rw [← hy_eq]
      exact funext fun g => zmod2_add_self _
    have hΦ_diff : ΦL r (α + ∑ i : Fin d, c i • αBasis i) = 0 := hker_le r hker_diff
    rw [map_add, map_sum] at hΦ_diff; simp_rw [map_smul] at hΦ_diff
    have hev := LinearMap.congr_fun hΦ_diff z
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hev
    have hzero : ∀ i : Fin d, ΦL r (αBasis i) z = 0 := fun i => congrFun hz (r, i)
    simp only [hzero, mul_zero, Finset.sum_const_zero, add_zero] at hev; exact hev
  refine ⟨W₂, hW₂_le, hW₂_codim, ?_⟩
  intro idx; induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro hidx c₀ α hα_supp hα_deg3
    have hα_mem : α ∈ Kdeg3 := by
      rw [show α ∈ Kdeg3 ↔ IsDegLe 3 (fun x : W₁ => ∑ j, α j * P.wireZ2 j x.1) from Iff.rfl,
          show (fun x : W₁ => ∑ j, α j * P.wireZ2 j x.1) = (fun _ => c₀) + fun x => c₀ + ∑ j, α j * P.wireZ2 j x.1 from
            funext fun x => by dsimp only [Pi.add_apply]; rw [← add_assoc, zmod2_add_self, zero_add]]
      exact isDegLe_add (isDegLe_const 3 c₀) hα_deg3
    let αK : Kdeg3 := ⟨α, hα_mem⟩
    let Rlt₂ : Finset (Fin s₂) := Finset.univ.filter fun r => N + (gIdx₂ r).1 < idx
    let Rlt₆ : Finset (Fin s₆) := Finset.univ.filter fun a => N + (gIdx₆ a).1 < idx
    have hpm_lt : ∀ r ∉ Rlt₂, ∀ x : W₁, ∑ j, α j * pmW j r x = 0 := fun r hr x => Finset.sum_eq_zero fun j _ => by
      by_cases hαj : α j = 0
      · rw [hαj, zero_mul]
      · have hjlt := hα_supp j hαj
        have hnot : ¬ N + (gIdx₂ r).1 < idx := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [hpmW_supp j r (by omega)]; simp
    have hcoeff_out : ∀ a ∉ Rlt₆, coeffK αK a = 0 := fun a ha => by
      have hnot : ¬ N + (gIdx₆ a).1 < idx := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact hcoeffK_supp αK a (funext fun x => Finset.sum_eq_zero fun j _ => by
        change α j * dmW j a x = 0
        by_cases hαj : α j = 0
        · rw [hαj, zero_mul]
        · have hjlt := hα_supp j hαj; rw [hdmW_supp j a (by omega)]; simp)
    let eR : Fin Rlt₂.card ≃ Rlt₂ := (Fintype.equivFinOfCardEq (by simp)).symm
    have hrk_R : ∀ c : Fin Rlt₂.card → ZMod 2, c ≠ 0 →
        2 * (4 - 2) * Rlt₂.card + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ u, c u • (ωJ (eR u).1).bilin)) := fun c hc => by
      let cExt : Fin s₂ → ZMod 2 := fun r => if h : r ∈ Rlt₂ then c (eR.symm ⟨r, h⟩) else 0
      have hcExt : cExt ≠ 0 := fun h0 => hc (funext fun u => by have := congrFun h0 (eR u).1; simp [cExt, (eR u).2] at this; exact this)
      have hsum_eq : ∑ u, c u • (ωJ (eR u).1).bilin = ∑ r, cExt r • (ωJ r).bilin := by
        symm
        calc ∑ r, cExt r • (ωJ r).bilin = ∑ r ∈ Rlt₂, cExt r • (ωJ r).bilin := by
              symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by simp [cExt, hr]
          _ = ∑ r ∈ Rlt₂.attach, c (eR.symm r) • (ωJ r.1).bilin := by
              rw [← Finset.sum_attach]; exact Finset.sum_congr rfl fun r _ => by simp [cExt, r.2]
          _ = _ := (Fintype.sum_equiv eR _ _ fun u => by simp).symm
      rw [hsum_eq]; have hRle : Rlt₂.card ≤ s₂ := by have := Finset.card_le_univ Rlt₂; simpa using this
      have := hrk_ω cExt hcExt; omega
    have hsum_R : ∀ x : W₁, ∑ u : Fin Rlt₂.card, qJ (eR u).1 x * (∑ j, α j * pmW j (eR u).1 x) =
        ∑ r, qJ r x * (∑ j, α j * pmW j r x) := fun x => by
      symm
      calc ∑ r, qJ r x * (∑ j, α j * pmW j r x) = ∑ r ∈ Rlt₂, qJ r x * (∑ j, α j * pmW j r x) := by
            symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by rw [hpm_lt r hr x, mul_zero]
        _ = ∑ r ∈ Rlt₂.attach, qJ r.1 x * (∑ j, α j * pmW j r.1 x) := (Finset.sum_attach _ _).symm
        _ = _ := (Fintype.sum_equiv eR _ _ fun _ => rfl).symm
    obtain ⟨LR, eR_val, hLR⟩ := downward_koszul_collapse_to_deg3 (D := 4)
      (fun u => qJ (eR u).1) (fun u => hqJ_deg _) (fun u => ωJ (eR u).1) (fun u => hωJ_eq _) hrk_R 2 (le_refl 2)
      (fun u x => ∑ j, α j * pmW j (eR u).1 x) (fun u => isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hpmW_deg j _))
      (by rw [show (fun x : W₁ => ∑ u : Fin Rlt₂.card, qJ (eR u).1 x * (∑ j, α j * pmW j (eR u).1 x)) =
            fun x : W₁ => ∑ r, (LK αK r x + eK αK r) * qJ r x from funext fun x => by rw [hsum_R x, hLK αK x]]
          exact isDegLe_sum Finset.univ _ fun r _ => isDegLe_mul (isDegLe_add (isDegLe_linear 1 (le_refl 1) (LK αK r)) (isDegLe_const 1 _)) (hqJ_deg r))
    let Lext : Fin s₂ → W₁ →ₗ[ZMod 2] ZMod 2 := fun r => if h : r ∈ Rlt₂ then LR (eR.symm ⟨r, h⟩) else 0
    let eext : Fin s₂ → ZMod 2 := fun r => if h : r ∈ Rlt₂ then eR_val (eR.symm ⟨r, h⟩) else 0
    have heK_eq : ∀ r, eext r = eK αK r := (hLK_uniq αK Lext eext fun x => by
      rw [← hsum_R x, hLR x]; symm
      calc ∑ r, (Lext r x + eext r) * qJ r x = ∑ r ∈ Rlt₂, (Lext r x + eext r) * qJ r x := by
            symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by simp [Lext, eext, hr]
        _ = ∑ r ∈ Rlt₂.attach, (LR (eR.symm r) x + eR_val (eR.symm r)) * qJ r.1 x := by
            rw [← Finset.sum_attach]; exact Finset.sum_congr rfl fun r _ => by simp [Lext, eext, r.2]
        _ = _ := (Fintype.sum_equiv eR _ _ fun u => by simp).symm).2
    have hq_elim : ∀ r : Rlt₂, ∃ (cq : ZMod 2) (βq : Fin (N + m) → ZMod 2),
        (∀ j, βq j ≠ 0 → j.1 < idx ∧ IsGoodWire42 P j) ∧
        ∀ x : W₂, qJ r.1 ⟨x.1, hW₂_le x.2⟩ = cq + ∑ j, βq j * P.wireZ2 j x.1 := fun r => by
      have hlt : N + (gIdx₂ r.1).1 < idx := (Finset.mem_filter.mp r.2).2
      let αq : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + (gIdx₂ r.1).1 then boolToZ2 ((LqJ r.1).mask ⟨j.1, h⟩) else 0
      have hq_eq : ∀ x : W₁, qJ r.1 x = boolToZ2 (LqJ r.1).const + ∑ j, αq j * P.wireZ2 j x.1 := fun x => by
        rw [hqJ_aff r.1 x]; congr 1; symm
        calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + (gIdx₂ r.1).1), αq j * P.wireZ2 j x.1 := by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αq, hj]
          _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
              (fun j hj => by simp [αq, (Finset.mem_filter.mp hj).2])
      obtain ⟨cq, βq, hβs, hβeq⟩ := ih (N + (gIdx₂ r.1).1) hlt (by omega) (boolToZ2 (LqJ r.1).const) αq
        (fun j hj => by by_contra hge; exact hj (by simp [αq, hge]))
        (by rw [show (fun x : W₁ => boolToZ2 (LqJ r.1).const + ∑ j, αq j * P.wireZ2 j x.1) = qJ r.1 from funext fun x => (hq_eq x).symm]
            exact isDegLe_mono (by omega : 2 ≤ 3) (hqJ_deg r.1))
      exact ⟨cq, βq, fun j hj => ⟨lt_trans (hβs j hj).1 hlt, (hβs j hj).2⟩, fun x => by rw [hq_eq ⟨x.1, hW₂_le x.2⟩, hβeq x]⟩
    have hc_elim : ∀ a : Rlt₆, ∃ (cc : ZMod 2) (βc : Fin (N + m) → ZMod 2),
        (∀ j, βc j ≠ 0 → j.1 < idx ∧ IsGoodWire42 P j) ∧
        ∀ x : W₂, cJ a.1 ⟨x.1, hW₂_le x.2⟩ = cc + ∑ j, βc j * P.wireZ2 j x.1 := fun a => by
      have hlt : N + (gIdx₆ a.1).1 < idx := (Finset.mem_filter.mp a.2).2
      let αc : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + (gIdx₆ a.1).1 then boolToZ2 ((LcJ a.1).mask ⟨j.1, h⟩) else 0
      have hc_eq : ∀ x : W₁, cJ a.1 x = boolToZ2 (LcJ a.1).const + ∑ j, αc j * P.wireZ2 j x.1 := fun x => by
        rw [hcJ_aff a.1 x]; congr 1; symm
        calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + (gIdx₆ a.1).1), αc j * P.wireZ2 j x.1 := by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αc, hj]
          _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
              (fun j hj => by simp [αc, (Finset.mem_filter.mp hj).2])
      obtain ⟨cc, βc, hβs, hβeq⟩ := ih (N + (gIdx₆ a.1).1) hlt (by omega) (boolToZ2 (LcJ a.1).const) αc
        (fun j hj => by by_contra hge; exact hj (by simp [αc, hge]))
        (by rw [show (fun x : W₁ => boolToZ2 (LcJ a.1).const + ∑ j, αc j * P.wireZ2 j x.1) = cJ a.1 from funext fun x => (hc_eq x).symm]
            exact hcJ_deg a.1)
      exact ⟨cc, βc, fun j hj => ⟨lt_trans (hβs j hj).1 hlt, (hβs j hj).2⟩, fun x => by rw [hc_eq ⟨x.1, hW₂_le x.2⟩, hβeq x]⟩
    choose cq βq hβq_s hβq_eq using hq_elim
    choose cc βc hβc_s hβc_eq using hc_elim
    refine ⟨c₀ + (∑ j, α j * rcW j) + (∑ r : Rlt₂, eK αK r.1 * cq r) + (∑ a : Rlt₆, coeffK αK a.1 * cc a),
      fun i => (∑ j, α j * rvW j i) + (∑ r : Rlt₂, eK αK r.1 * βq r i) + (∑ a : Rlt₆, coeffK αK a.1 * βc a i),
      ?_, ?_⟩
    · intro i hi
      have hne_or : (∑ j, α j * rvW j i) ≠ 0 ∨ (∑ r : Rlt₂, eK αK r.1 * βq r i) ≠ 0 ∨
          (∑ a : Rlt₆, coeffK αK a.1 * βc a i) ≠ 0 := by
        by_contra h; push Not at h; exact hi (by dsimp only; rw [h.1, h.2.1, h.2.2, add_zero, add_zero])
      rcases hne_or with h1 | h2 | h3
      · obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
        exact ⟨lt_of_le_of_lt (hrvW_supp j i (fun h => hj (by simp [h]))).1 (hα_supp j (fun h => hj (by simp [h]))),
          (hrvW_supp j i (fun h => hj (by simp [h]))).2⟩
      · obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2; exact hβq_s r i fun h => hr (by simp [h])
      · obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3; exact hβc_s a i fun h => ha (by simp [h])
    · intro x
      have hstep1 : c₀ + ∑ j, α j * P.wireZ2 j x.1 = (c₀ + ∑ j, α j * rcW j) +
          (∑ i, (∑ j, α j * rvW j i) * P.wireZ2 i x.1) +
          (∑ r, eK αK r * qJ r ⟨x.1, hW₂_le x.2⟩) +
          (∑ a, coeffK αK a * cJ a ⟨x.1, hW₂_le x.2⟩) := by
        calc c₀ + ∑ j, α j * P.wireZ2 j x.1
            = c₀ + ∑ j, α j * (rcW j + (∑ i, rvW j i * P.wireZ2 i x.1) +
                (∑ r, qJ r ⟨x.1, hW₂_le x.2⟩ * pmW j r ⟨x.1, hW₂_le x.2⟩) +
                (∑ a, cJ a ⟨x.1, hW₂_le x.2⟩ * dmW j a ⟨x.1, hW₂_le x.2⟩)) := by
                congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hwireW j ⟨x.1, hW₂_le x.2⟩]
          _ = (c₀ + ∑ j, α j * rcW j) + (∑ i, (∑ j, α j * rvW j i) * P.wireZ2 i x.1) +
              (∑ r, qJ r ⟨x.1, hW₂_le x.2⟩ * ∑ j, α j * pmW j r ⟨x.1, hW₂_le x.2⟩) +
              (∑ a, cJ a ⟨x.1, hW₂_le x.2⟩ * ∑ j, α j * dmW j a ⟨x.1, hW₂_le x.2⟩) := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
                rw [Finset.sum_comm (f := fun j i => α j * (rvW j i * P.wireZ2 i x.1)),
                    Finset.sum_comm (f := fun j r => α j * (qJ r ⟨x.1, hW₂_le x.2⟩ * pmW j r ⟨x.1, hW₂_le x.2⟩)),
                    Finset.sum_comm (f := fun j a => α j * (cJ a ⟨x.1, hW₂_le x.2⟩ * dmW j a ⟨x.1, hW₂_le x.2⟩))]
                have hq' : ∑ r, ∑ j, α j * (qJ r ⟨x.1, hW₂_le x.2⟩ * pmW j r ⟨x.1, hW₂_le x.2⟩) =
                    ∑ r, ∑ j, qJ r ⟨x.1, hW₂_le x.2⟩ * (α j * pmW j r ⟨x.1, hW₂_le x.2⟩) :=
                  Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
                have hc' : ∑ a, ∑ j, α j * (cJ a ⟨x.1, hW₂_le x.2⟩ * dmW j a ⟨x.1, hW₂_le x.2⟩) =
                    ∑ a, ∑ j, cJ a ⟨x.1, hW₂_le x.2⟩ * (α j * dmW j a ⟨x.1, hW₂_le x.2⟩) :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
                rw [hq', hc']; ring
          _ = _ := by
                rw [hcoeffK αK ⟨x.1, hW₂_le x.2⟩, hLK αK ⟨x.1, hW₂_le x.2⟩]
                refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
                exact Finset.sum_congr rfl fun r _ => by rw [hLK_W₂ αK r x, zero_add]
      have hsumR₂ : ∑ r, eK αK r * qJ r ⟨x.1, hW₂_le x.2⟩ =
          ∑ r : Rlt₂, eK αK r.1 * (cq r + ∑ i, βq r i * P.wireZ2 i x.1) := by
        calc ∑ r, eK αK r * qJ r ⟨x.1, hW₂_le x.2⟩ = ∑ r ∈ Rlt₂, eK αK r * qJ r ⟨x.1, hW₂_le x.2⟩ := by
              symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by rw [← heK_eq r]; simp [eext, hr]
          _ = ∑ r ∈ Rlt₂.attach, eK αK r.1 * qJ r.1 ⟨x.1, hW₂_le x.2⟩ := (Finset.sum_attach _ _).symm
          _ = _ := Finset.sum_congr rfl fun r _ => by rw [← hβq_eq r x]
      have hsumR₆ : ∑ a, coeffK αK a * cJ a ⟨x.1, hW₂_le x.2⟩ =
          ∑ a : Rlt₆, coeffK αK a.1 * (cc a + ∑ i, βc a i * P.wireZ2 i x.1) := by
        calc ∑ a, coeffK αK a * cJ a ⟨x.1, hW₂_le x.2⟩ = ∑ a ∈ Rlt₆, coeffK αK a * cJ a ⟨x.1, hW₂_le x.2⟩ := by
              symm; exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hcoeff_out a ha, zero_mul]
          _ = ∑ a ∈ Rlt₆.attach, coeffK αK a.1 * cJ a.1 ⟨x.1, hW₂_le x.2⟩ := (Finset.sum_attach _ _).symm
          _ = _ := Finset.sum_congr rfl fun a _ => by rw [← hβc_eq a x]
      rw [hstep1, hsumR₂, hsumR₆]
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun (r : Rlt₂) (i : Fin (N + m)) => eK αK r.1 * (βq r i * P.wireZ2 i x.1)),
          Finset.sum_comm (f := fun (a : Rlt₆) (i : Fin (N + m)) => coeffK αK a.1 * (βc a i * P.wireZ2 i x.1))]
      ring

/-- **Master Hybrid `(2, 2) + (3, 3)` Collapse to Pure Degree-`≤ 3`:**
Collapses ANY program with up to `t₂` completely unstructured `(2, 2)` gates AND up to `t₆`
high-contraction-rank `(3, 3)` gates to a pure `IsDegLe 3` program `P'` on a subspace `W₂` of
codimension `≤ 3 t₂² + 2 t₂ t₆ + 2 t₂`! -/
theorem hybrid_deg6_cubic_and_deg4_collapse_to_deg3 {N m t₂ t₆ : ℕ}
    (P : MCProgram N m) (hhyb : IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ P) :
    ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
      N - finrank (ZMod 2) W₂ ≤ 3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂ ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      (∀ i : Fin (N + m), (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
      degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  obtain ⟨R⟩ := hybrid_wire_rep_on_W1 P hhyb
  obtain ⟨W₂, hW₂_le, hW₂_cod, hchron_elim⟩ := hybrid_chron_elim_on_W2 P R
  let W₁ := R.W₁; have hW₁_cod := R.hcod
  have hgate_rebuild : ∀ (g : ℕ) (hg : g < m), ∃ gate' : MCGate N g,
      (IsGoodDeg3Gate P ⟨g, hg⟩ →
        (∀ j : Fin (N + g), gate'.lhs.mask j = true → IsGoodWire42 P ⟨j.1, by omega⟩) ∧
        (∀ j : Fin (N + g), gate'.rhs.mask j = true → IsGoodWire42 P ⟨j.1, by omega⟩) ∧
        ∀ x : W₂, P.wireZ2 ⟨N + g, by omega⟩ x.1 =
          (boolToZ2 gate'.lhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.lhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
          (boolToZ2 gate'.rhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.rhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      (¬ IsGoodDeg3Gate P ⟨g, hg⟩ → gate' = ⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩) := fun g hg => by
    by_cases hgd : IsGoodDeg3Gate P ⟨g, hg⟩
    · have ⟨L₁, L₂, hgt, _, hu3, hv3⟩ := hgd
      have elimAff : ∀ (L : MCAffine (N + g)),
          IsDegLe 3 (fun x : Fin N → ZMod 2 => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) →
          ∃ L' : MCAffine (N + g), (∀ j : Fin (N + g), L'.mask j = true → IsGoodWire42 P ⟨j.1, by omega⟩) ∧
            ∀ x : W₂, boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
              boolToZ2 L'.const + ∑ j : Fin (N + g), boolToZ2 (L'.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := fun L hL3 => by
        let αL : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + g then boolToZ2 (L.mask ⟨j.1, h⟩) else 0
        have hL_eq : ∀ x : Fin N → ZMod 2, boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x =
            boolToZ2 L.const + ∑ j, αL j * P.wireZ2 j x := fun x => by
          congr 1; symm
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), αL j * P.wireZ2 j x := by
                symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αL, hj]
            _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
                (fun j hj => by simp [αL, (Finset.mem_filter.mp hj).2])
        obtain ⟨c', β', hβs, hβeq⟩ := hchron_elim (N + g) (by omega) (boolToZ2 L.const) αL
          (fun j hj => by by_contra hge; exact hj (by simp [αL, hge]))
          (by rw [show (fun x : W₁ => boolToZ2 L.const + ∑ j, αL j * P.wireZ2 j x.1) =
              fun x : W₁ => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 from
              funext fun x => (hL_eq x.1).symm]
              exact isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) hL3)
        refine ⟨⟨z2ToBool c', fun j => z2ToBool (β' ⟨j.1, by omega⟩)⟩,
          fun j hj => (hβs ⟨j.1, by omega⟩ (fun h0 => by simp [h0, z2ToBool] at hj)).2, fun x => ?_⟩
        rw [hL_eq x.1, hβeq x, boolToZ2_z2ToBool]; congr 1
        calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), β' j * P.wireZ2 j x.1 := by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rw [show β' j = 0 by by_contra hne; exact hj (hβs j hne).1, zero_mul]
          _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
              (fun _ _ => by simp [boolToZ2_z2ToBool])
      obtain ⟨L₁', h1m, h1e⟩ := elimAff L₁ hu3; obtain ⟨L₂', h2m, h2e⟩ := elimAff L₂ hv3
      exact ⟨⟨L₁', L₂'⟩, fun _ => ⟨h1m, h2m, fun x => by rw [hgt x.1, h1e x, h2e x]⟩, fun h => absurd hgd h⟩
    · exact ⟨⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩, fun h => absurd h hgd, fun _ => rfl⟩
  choose gates' hg_good hg_bad using hgate_rebuild
  let P' : MCProgram N m := mkMCProgram m gates'
  have hP'_wires : ∀ (idx : ℕ) (hidx : idx < N + m) (x : W₂),
      (IsGoodWire42 P ⟨idx, hidx⟩ → P'.wireZ2 ⟨idx, hidx⟩ x.1 = P.wireZ2 ⟨idx, hidx⟩ x.1) ∧
      (¬ IsGoodWire42 P ⟨idx, hidx⟩ → P'.wireZ2 ⟨idx, hidx⟩ x.1 = 0) := by
    intro idx; induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx x; by_cases hin : idx < N
      · exact ⟨fun _ => by rw [mcProgram_input_wire_eq P' ⟨idx, hin⟩ x.1, mcProgram_input_wire_eq P ⟨idx, hin⟩ x.1],
          fun h => absurd (by simp [IsGoodWire42, hin]) h⟩
      · let g : ℕ := idx - N; have hg : g < m := by omega
        have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g, by omega⟩ := Fin.ext (by dsimp only [g]; omega)
        rw [hidx_eq, show IsGoodWire42 P ⟨N + g, by omega⟩ ↔ IsGoodDeg3Gate P ⟨g, hg⟩ by simp [IsGoodWire42]]
        constructor
        · intro hgd; obtain ⟨h1m, h2m, hgt⟩ := hg_good g hg hgd
          rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hgt x]
          congr 1 <;> (congr 1; refine Finset.sum_congr rfl fun j _ => ?_)
          · cases hm : (gates' g hg).lhs.mask j; · simp [boolToZ2]
            · rw [(ih j.1 (by omega) (by omega) x).1 (h1m j hm)]
          · cases hm : (gates' g hg).rhs.mask j; · simp [boolToZ2]
            · rw [(ih j.1 (by omega) (by omega) x).1 (h2m j hm)]
        · intro hbad; rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hg_bad g hg hbad]; simp [boolToZ2]
  have hP'_eq0 : ∀ i, (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0) := fun i =>
    if h : IsGoodWire42 P i then Or.inl fun x => (hP'_wires i.1 i.isLt x).1 h
    else Or.inr fun x => (hP'_wires i.1 i.isLt x).2 h
  have hP'_deg3 : ∀ i, IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1) := fun i => by
    by_cases h : IsGoodWire42 P i
    · rw [show (fun x : W₂ => P'.wireZ2 i x.1) = fun x => P.wireZ2 i x.1 from funext fun x => (hP'_wires i.1 i.isLt x).1 h]
      exact isDegLe_comp_add (fun x : W₂ => x.1) (fun _ _ => rfl) (isGoodWire42_deg3 P i h)
    · rw [show (fun x : W₂ => P'.wireZ2 i x.1) = fun _ => 0 from funext fun x => (hP'_wires i.1 i.isLt x).2 h]
      exact isDegLe_const 3 0
  have hW₂_tot : N - finrank (ZMod 2) W₂ ≤ 3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂ := by
    have h1 : finrank (ZMod 2) W₁ ≤ N := by have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le
    have hW₁_eq : finrank (ZMod 2) W₁ = finrank (ZMod 2) R.W₁ := rfl
    have h3 : t₂ * (t₂ + t₆) = t₂ ^ 2 + t₂ * t₆ := by ring
    have h4 : 2 * t₂ * t₆ = 2 * (t₂ * t₆) := by ring
    omega
  have hdim_le : degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 := by
    let res : ((⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) → ZMod 2) →ₗ[ZMod 2] (W₂ → ZMod 2) :=
      { toFun := fun f x => f ⟨x.1, trivial⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let qMap := Submodule.mapQ (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) 2) (degLeSubmodule W₂ 2) res
      (fun f hf => isDegLe_comp_add (fun x : W₂ => (⟨x.1, trivial⟩ : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)))) (fun _ _ => rfl) hf)
    have hle : Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) => (degLeSubmodule W₂ 2).mkQ (fun x : W₂ => P'.wireZ2 i x.1)) ≤
        Submodule.map qMap (Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) 2).mkQ (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P.wireZ2 i x.1))) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
      dsimp only
      rcases hP'_eq0 i with heq | hzero
      · exact ⟨_, Submodule.subset_span ⟨i, rfl⟩, congrArg (degLeSubmodule W₂ 2).mkQ (funext fun x => (heq x).symm)⟩
      · rw [show (fun x : W₂ => P'.wireZ2 i x.1) = 0 from funext hzero, map_zero]; exact Submodule.zero_mem _
    exact le_trans (Submodule.finrank_mono hle) (Submodule.finrank_map_le qMap _)
  refine ⟨W₂, P', hW₂_tot, hP'_deg3, hP'_eq0, hdim_le, fun c₀ α h3 => ?_⟩
  obtain ⟨c', β, hβs, hβeq⟩ := hchron_elim (N + m) (le_refl _) c₀ α (fun j _ => j.isLt)
    (isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) h3)
  exact ⟨c', β, fun x => by
    rw [hβeq x]; congr 1; exact Finset.sum_congr rfl fun j _ => by
      by_cases hβj : β j = 0; · simp [hβj]
      · rw [(hP'_wires j.1 j.isLt x).1 (hβs j hβj).2]⟩

/-- **`[FRONT C HEADLINE 3 — HYBRID (2, 2) + (3, 3) MM_n BOUND]`:** -/
theorem track42_hybrid_deg6_deg4_mm {n t₂ t₆ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hhyb : IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂))) ≤
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, _, hP'_dim, helim⟩ :=
    hybrid_deg6_cubic_and_deg4_collapse_to_deg3 C.program hhyb
  obtain ⟨W₂, hW₂_le, hW₂_codim, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₁) W₁ rfl hP'_deg3
  have hW₂_tot : n * n + n * n - finrank (ZMod 2) W₂ ≤
      degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂) := by
    have h1 : finrank (ZMod 2) W₁ ≤ n * n + n * n := by have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le; omega
  refine separable_polarForm_outputs_on_subspace_tensor_rank_le W₂ hW₂_tot G H fun i j => ?_
  have hout_eq : ∀ x : Fin (n * n + n * n) → ZMod 2,
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [← h1, ← congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ_W₁⟩ := helim _ _ (f2MM_output_isDegLe3 C hcomp i j); choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w, β w * wcoeff w r, fun x y => ?_⟩
  rw [show (fun z : W₂ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) =
        (fun _ : W₂ => c') + (fun z : W₂ => ∑ w, β w * P'.wireZ2 w z.1) from
        funext fun z => by rw [hout_eq z.1]; exact hβ_W₁ ⟨z.1, hW₂_le z.2⟩,
      polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w, polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w, β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) :=
          Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-- **`[FRONT C HEADLINE 4 — HYBRID (2, 2) + (3, 3) MATRIX SQUARING AT SHARP 5/4 n²]`:** -/
theorem track42_hybrid_deg6_deg4_matsq_quarter_nsq {n t₂ t₆ : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (hhyb : IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂))) ≤
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, _, hP'_dim, helim⟩ :=
    hybrid_deg6_cubic_and_deg4_collapse_to_deg3 C.program hhyb
  obtain ⟨W₂, hW₂_le, hW₂_codim, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₁) W₁ rfl hP'_deg3
  have hW₂_tot : n * n - finrank (ZMod 2) W₂ ≤
      degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂) := by
    have h1 : finrank (ZMod 2) W₁ ≤ n * n := by have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le; omega
  refine separable_polarForm_matsq_outputs_tensor_rank_le W₂ hW₂_tot G H (fun i j => ?_)
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)
  have hout_eq : ∀ x : Fin (n * n) → ZMod 2,
      boolToZ2 (f2MatSq n (fun k => z2ToBool (x k)) (matIdx i j)) =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    rw [← congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ_W₁⟩ := helim _ _ (f2MatSq_output_isDegLe3 C hcomp i j); choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w, β w * wcoeff w r, fun x y => ?_⟩
  rw [show (fun z : W₂ => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) =
        (fun _ : W₂ => c') + (fun z : W₂ => ∑ w, β w * P'.wireZ2 w z.1) from
        funext fun z => by rw [hout_eq z.1]; exact hβ_W₁ ⟨z.1, hW₂_le z.2⟩,
      polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w, polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w, β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) :=
          Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-! ============================================================================
    SECTION 4: RIM WALL 42A — UNBOUNDED KILL CODIMENSION FOR LOW-CONTRACTION-RANK CUBICS
    ============================================================================ -/

/-- **RIM WALL 42A — Structural Obstruction to Unconditional `O(1)`-Cut Cubic Peeling:**
For EVERY `m ≥ 1`, there exists an explicit alternating 3-form `τ ∈ Λ³(𝔽₂^{3 + 3m})`
(namely `e₀ ∧ e₁ ∧ e₂ ⊕ coord₀(det₃)` on `𝔽₂³ ⊕ (𝔽_{2^m})³`) and a nonzero vector `v₀` such that:
1. `τ` has minimal positive contraction rank `rank(ι_{v₀} τ) = 2` (failing every contraction-rank
   rigidity bound `≥ 4`); YET
2. `τ` does NOT vanish on ANY subspace `W ≤ 𝔽₂^{3 + 3m}` of codimension `< m`!
Thus, unlike quadratic 2-forms (where low rank `≤ 2r` immediately yields an annihilating isotropic
subspace of codimension `≤ r`), a single low-rank contraction of a 3-form does NOT yield a
bounded-codimension annihilating subspace. -/
theorem low_contraction_rank_cubic_unbounded_kill_codim (m : ℕ) (hm : 1 ≤ m) :
    ∃ (τ : AltFormOn (Fin (3 + 3 * m) → ZMod 2) 3) (v₀ : Fin (3 + 3 * m) → ZMod 2),
      v₀ ≠ 0 ∧
      finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v₀).bilin) = 2 ∧
      ∀ W : Submodule (ZMod 2) (Fin (3 + 3 * m) → ZMod 2),
        (3 + 3 * m) - finrank (ZMod 2) W < m →
        τ.compLinearMap W.subtype ≠ 0 := by
  obtain ⟨τFam, hτFam⟩ := galois_det3_multiform_contraction_rank_exact 1 m (le_refl 1) hm
  let τ₂ : AltFormOn (Fin (3 * m) → ZMod 2) 3 := τFam 0
  have hτ₂_rk : ∀ x : Fin (3 * m) → ZMod 2, x ≠ 0 →
      finrank (ZMod 2) (LinearMap.range (contractAlt3 τ₂ x).bilin) = 2 * m := fun x hx => by
    have h1 := hτFam (fun _ => 1) (fun h => by have := congrFun h 0; simp at this) x hx
    rw [Fin.sum_univ_one, one_smul] at h1; exact h1
  let π₁ : (Fin (3 + 3 * m) → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun x i => x (Fin.castAdd (3 * m) i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let π₂ : (Fin (3 + 3 * m) → ZMod 2) →ₗ[ZMod 2] (Fin (3 * m) → ZMod 2) :=
    { toFun := fun x j => x (Fin.natAdd 3 j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let ι₂ : (Fin (3 * m) → ZMod 2) →ₗ[ZMod 2] (Fin (3 + 3 * m) → ZMod 2) :=
    { toFun := fun y k => if h : k.1 < 3 then 0 else y ⟨k.1 - 3, by omega⟩
      map_add' := fun x y => funext fun k => by by_cases h : k.1 < 3 <;> simp [h]
      map_smul' := fun c x => funext fun k => by by_cases h : k.1 < 3 <;> simp [h] }
  have hπ₁ι₂ : ∀ y, π₁ (ι₂ y) = 0 := fun y => funext fun i => by
    change (if h : (Fin.castAdd (3 * m) i).1 < 3 then (0 : ZMod 2) else _) = 0
    simp [i.isLt]
  have hπ₂ι₂ : ∀ y, π₂ (ι₂ y) = y := fun y => funext fun j => by
    change (if h : (Fin.natAdd 3 j).1 < 3 then (0 : ZMod 2) else y ⟨(Fin.natAdd 3 j).1 - 3, _⟩) = y j
    simp
  have hι₂_inj : Function.Injective ι₂ := fun x y h => by
    have := congrArg π₂ h; rwa [hπ₂ι₂, hπ₂ι₂] at this
  let τ₁ : AltFormOn (Fin 3 → ZMod 2) 3 := Matrix.detRowAlternating
  let τ : AltFormOn (Fin (3 + 3 * m) → ZMod 2) 3 := τ₁.compLinearMap π₁ + τ₂.compLinearMap π₂
  let i0 : Fin (3 + 3 * m) := Fin.castAdd (3 * m) (0 : Fin 3)
  let i1 : Fin (3 + 3 * m) := Fin.castAdd (3 * m) (1 : Fin 3)
  let i2 : Fin (3 + 3 * m) := Fin.castAdd (3 * m) (2 : Fin 3)
  have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  have hi02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i0, i2] at this
  have hi12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
  let v₀ : Fin (3 + 3 * m) → ZMod 2 := Pi.single i0 1
  have hv₀_ne : v₀ ≠ 0 := fun h => by
    have := congrFun h i0; simp [v₀] at this
  refine ⟨τ, v₀, hv₀_ne, ?_, ?_⟩
  · -- Part 1: `rank(ι_{v₀} τ) = 2`!
    have hbilin : ∀ x y : Fin (3 + 3 * m) → ZMod 2,
        (contractAlt3 τ v₀).bilin x y = x i1 * y i2 + x i2 * y i1 := fun x y => by
      have hπ₂v : π₂ v₀ = 0 := funext fun j => by
        change Pi.single (M := fun _ => ZMod 2) i0 (1 : ZMod 2) (Fin.natAdd 3 j) = 0
        exact Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp [i0] at this) _
      have hτ₂0 : (τ₂.compLinearMap π₂) ![v₀, x, y] = 0 := by
        have hcomp : π₂ ∘ ![v₀, x, y] = ![0, π₂ x, π₂ y] := by ext r; fin_cases r <;> simp [hπ₂v]
        change τ₂ (π₂ ∘ ![v₀, x, y]) = 0; rw [hcomp]
        exact LinearMap.congr_fun (LinearMap.congr_fun (contractAlt3_zero_vec τ₂) (π₂ x)) (π₂ y)
      change τ₁ (π₁ ∘ ![v₀, x, y]) + (τ₂.compLinearMap π₂) ![v₀, x, y] = _
      rw [hτ₂0, add_zero]
      change (Matrix.of (fun r c => π₁ (![v₀, x, y] r) c)).det = _
      rw [Matrix.det_fin_three]
      have h00 : π₁ v₀ 0 = 1 := by simp [π₁, v₀, i0]
      have h01 : π₁ v₀ 1 = 0 := by
        change Pi.single (M := fun _ => ZMod 2) i0 (1 : ZMod 2) i1 = 0
        exact Pi.single_eq_of_ne hi01.symm _
      have h02 : π₁ v₀ 2 = 0 := by
        change Pi.single (M := fun _ => ZMod 2) i0 (1 : ZMod 2) i2 = 0
        exact Pi.single_eq_of_ne hi02.symm _
      have hsub : ∀ a b : ZMod 2, a - b = a + b := fun a b => by
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, h00, h01, h02, hsub]
      simp only [π₁, LinearMap.coe_mk, AddHom.coe_mk]
      change 1 * x i1 * y i2 + 1 * x i2 * y i1 + 0 * x i0 * y i2 + 0 * x i2 * y i0 + 0 * x i0 * y i1 + 0 * x i1 * y i0 =
        x i1 * y i2 + x i2 * y i1
      ring
    have hrange : LinearMap.range (contractAlt3 τ v₀).bilin =
        Submodule.span (ZMod 2) ({coordLin i1, coordLin i2} : Set ((Fin (3 + 3 * m) → ZMod 2) →ₗ[ZMod 2] ZMod 2)) := by
      apply le_antisymm
      · rintro f ⟨x, rfl⟩
        have hfeq : (contractAlt3 τ v₀).bilin x = x i2 • coordLin i1 + x i1 • coordLin i2 :=
          LinearMap.ext fun y => by rw [hbilin x y]; simp [coordLin, mul_comm, add_comm]
        rw [hfeq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      · rw [Submodule.span_le]; rintro f (rfl | rfl)
        · refine ⟨Pi.single i2 1, LinearMap.ext fun y => ?_⟩
          rw [hbilin]; simp [coordLin, Pi.single_eq_of_ne hi12]
        · refine ⟨Pi.single i1 1, LinearMap.ext fun y => ?_⟩
          rw [hbilin]; simp [coordLin, Pi.single_eq_of_ne hi12.symm]
    rw [hrange]
    let pair : Fin 2 → ((Fin (3 + 3 * m) → ZMod 2) →ₗ[ZMod 2] ZMod 2) := ![coordLin i1, coordLin i2]
    have hset : ({coordLin i1, coordLin i2} : Set ((Fin (3 + 3 * m) → ZMod 2) →ₗ[ZMod 2] ZMod 2)) = Set.range pair := by
      ext f; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, pair]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨k, rfl⟩
        fin_cases k
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hli : LinearIndependent (ZMod 2) pair := by
      rw [Fintype.linearIndependent_iff]; intro c hc k
      have h0 := LinearMap.congr_fun hc (Pi.single i1 1)
      have h1 := LinearMap.congr_fun hc (Pi.single i2 1)
      simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply, pair, Matrix.cons_val_zero, Matrix.cons_val_one, coordLin] at h0 h1
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hi12, Pi.single_eq_of_ne hi12.symm] at h0 h1
      fin_cases k; exact h0; exact h1
    rw [hset, finrank_span_eq_card hli, Fintype.card_fin]
  · -- Part 2: `codim(W) < m → τ|_W ≠ 0`!
    intro W hW_cod hzero
    let U : Submodule (ZMod 2) (Fin (3 * m) → ZMod 2) := W.comap ι₂
    let WI : Submodule (ZMod 2) (Fin (3 + 3 * m) → ZMod 2) := W ⊓ LinearMap.range ι₂
    let WS : Submodule (ZMod 2) (Fin (3 + 3 * m) → ZMod 2) := W ⊔ LinearMap.range ι₂
    have hU_map : U.map ι₂ = WI := by
      ext z; simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_range, U, WI]
      exact ⟨fun ⟨y, hy, hyz⟩ => ⟨hyz ▸ hy, y, hyz⟩, fun ⟨hzW, y, hyz⟩ => ⟨y, hyz.symm ▸ hzW, hyz⟩⟩
    have hU_dim : finrank (ZMod 2) WI = finrank (ZMod 2) U := by
      rw [← hU_map]; exact (Submodule.equivMapOfInjective ι₂ hι₂_inj U).finrank_eq.symm
    have hrng_dim : finrank (ZMod 2) (LinearMap.range ι₂) = 3 * m := by
      rw [LinearMap.finrank_range_of_inj hι₂_inj, Module.finrank_fin_fun]
    have hgrass : finrank (ZMod 2) WS + finrank (ZMod 2) WI =
        finrank (ZMod 2) W + finrank (ZMod 2) (LinearMap.range ι₂) :=
      Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.range ι₂)
    have hsup_le : finrank (ZMod 2) WS ≤ 3 + 3 * m := by
      have := Submodule.finrank_le WS; rwa [Module.finrank_fin_fun] at this
    have hU_cod : 3 * m - finrank (ZMod 2) U < m := by omega
    have hU_pos : 0 < finrank (ZMod 2) U := by omega
    obtain ⟨u, hu_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hU_pos
    have hu1_ne : u.1 ≠ 0 := fun h => hu_ne (Subtype.ext h)
    have hrk_u := hτ₂_rk u.1 hu1_ne
    have hdrop := finrank_range_restrict_ge (contractAlt3 τ₂ u.1).bilin U
    rw [Module.finrank_fin_fun] at hdrop
    have hpos : 0 < finrank (ZMod 2) (LinearMap.range (restrictBilin (contractAlt3 τ₂ u.1).bilin U)) := by omega
    have hne_bilin : restrictBilin (contractAlt3 τ₂ u.1).bilin U ≠ 0 := fun h0 => by
      rw [h0, LinearMap.range_zero, finrank_bot] at hpos; omega
    have hex : ∃ y z : U, τ₂ ![u.1, y.1, z.1] ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne_bilin (LinearMap.ext fun y => LinearMap.ext fun z => hall y z)
    obtain ⟨y, z, hyz⟩ := hex
    let wu : W := ⟨ι₂ u.1, u.2⟩
    let wy : W := ⟨ι₂ y.1, y.2⟩
    let wz : W := ⟨ι₂ z.1, z.2⟩
    have hval := congrArg (fun f : AltFormOn W 3 => f ![wu, wy, wz]) hzero
    simp only [AlternatingMap.compLinearMap_apply, zero_apply] at hval
    have hπ₁_vec : π₁ ∘ W.subtype ∘ ![wu, wy, wz] = ![0, 0, 0] := by
      funext r; fin_cases r <;> exact hπ₁ι₂ _
    have hπ₂_vec : π₂ ∘ W.subtype ∘ ![wu, wy, wz] = ![u.1, y.1, z.1] := by
      funext r; fin_cases r <;> exact hπ₂ι₂ _
    change τ₁ (π₁ ∘ W.subtype ∘ ![wu, wy, wz]) + τ₂ (π₂ ∘ W.subtype ∘ ![wu, wy, wz]) = 0 at hval
    rw [hπ₁_vec, hπ₂_vec] at hval
    have hτ₁0 : τ₁ ![0, 0, 0] = 0 :=
      LinearMap.congr_fun (LinearMap.congr_fun (contractAlt3_zero_vec τ₁) 0) 0
    rw [hτ₁0, zero_add] at hval
    exact hyz hval

end RhoFloor.Frontier.Track42
