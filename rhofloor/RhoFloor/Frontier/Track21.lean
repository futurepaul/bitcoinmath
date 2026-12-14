module

public import Mathlib
public import RhoFloor.Secp256k1
public import RhoFloor.WeilCharSumEngine

/-!
# Track 21 Frontier Formalization: 100% Unconditional Full `E1` Lang-Twisted Sharp Weil
Exponential-Sum Bounds (`α ≠ 0` AND `α = 0`) on Smooth Elliptic Curves & Bitcoin's `secp256k1`

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`,
zero `maxHeartbeats` overrides; standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536
set_option linter.concreteInstances false

namespace RhoFloor.Frontier.Track21

open scoped BigOperators Polynomial
open Finset Polynomial
open RhoFloor.WeilCharSumEngine
open RhoFloor.Secp256k1

/-! ## Section 1: Self-Contained Bombieri (1973) Engine, Genus-1 Elliptic Coordinate Ring,
    Galois-Twist Cancellation, & Step 3 Power-Sum Root Descent -/

section Section1BombieriCore

open scoped Classical

/-- Short Weierstrass curve `y² = x³ + a x + b` over any commutative ring `R`. -/
def shortWeierstrass {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

/-- Affine `x`-coordinate of a point on `W.toAffine.Point` (`0` at the point at infinity). -/
def affPointX {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} : W.Point → R
  | .zero => 0
  | .some x _ _ => x

/-- Affine `y`-coordinate of a point on `W.toAffine.Point` (`0` at the point at infinity). -/
def affPointY {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} : W.Point → R
  | .zero => 0
  | .some _ y _ => y

/-- Explicit equivalence between `W.Point` and `Option { xy : R × R // W.Nonsingular xy.1 xy.2 }`. -/
def affPointEquivOption {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R) :
    W.Point ≃ Option { xy : R × R // W.Nonsingular xy.1 xy.2 } where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h⟩
  invFun
    | none => .zero
    | some ⟨xy, h⟩ => .some xy.1 xy.2 h
  left_inv P := by cases P <;> rfl
  right_inv o := by rcases o with _ | ⟨⟨x, y⟩, h⟩ <;> rfl

/-- Noncomputable `Fintype` instance on `W.Point` over any finite commutative ring `R`. -/
noncomputable scoped instance affPointFintype {R : Type*} [CommRing R] [Fintype R]
    (W : WeierstrassCurve.Affine R) : Fintype W.Point :=
  Fintype.ofEquiv (Option { xy : R × R // W.Nonsingular xy.1 xy.2 }) (affPointEquivOption W).symm

lemma shortWeierstrass_Δ {R : Type*} [CommRing R] (a b : R) :
    (shortWeierstrass a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma shortWeierstrass_equation_iff {R : Type*} [CommRing R] (a b x y : R) :
    (shortWeierstrass a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + a * x + b ↔ _
  constructor <;> intro h <;> linear_combination h

lemma shortWeierstrass_negY {R : Type*} [CommRing R] (a b x y : R) :
    (shortWeierstrass a b).toAffine.negY x y = -y := by
  change -y - 0 * x - 0 = -y; ring

lemma shortWeierstrass_addX {R : Type*} [CommRing R] (a b x₁ x₂ ℓ : R) :
    (shortWeierstrass a b).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  change ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂ = ℓ ^ 2 - x₁ - x₂; ring

lemma shortWeierstrass_addY {R : Type*} [CommRing R] (a b x₁ x₂ y₁ ℓ : R) :
    (shortWeierstrass a b).toAffine.addY x₁ x₂ y₁ ℓ =
      -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    shortWeierstrass_negY, shortWeierstrass_addX]

/-- Helper: smoothness `Δ ≠ 0` implies `H(x) = x³ + ax + b` and `H'(x) = 3x² + a` never vanish
simultaneously. -/
lemma smooth_cubic_deriv_ne_zero {F : Type*} [Field F]
    {a b : F} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {x : F}
    (hx : x ^ 3 + a * x + b = 0) : 3 * x ^ 2 + a ≠ 0 := by
  intro hd
  have h4a27b : 4 * a ^ 3 + 27 * b ^ 2 = 0 := by
    have ha : a = -3 * x ^ 2 := by linear_combination hd
    have hb : b = 2 * x ^ 3 := by linear_combination hx - x * hd
    rw [ha, hb]; ring
  have hΔ0 : (shortWeierstrass a b).Δ = 0 := by rw [shortWeierstrass_Δ, h4a27b, mul_zero]
  exact hΔ hΔ0

lemma card_sq_eq_one_add_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (u : F) :
    ((Finset.univ.filter fun y : F => y ^ 2 = u).card : ℤ) = 1 + (quadraticChar F u : ℤ) := by
  by_cases hu : u = 0
  · subst hu
    have hset : (Finset.univ.filter fun y : F => y ^ 2 = 0) = {0} := by ext y; simp
    rw [hset, Finset.card_singleton, MulChar.map_zero]; simp
  · by_cases hsq : IsSquare u
    · rcases hsq with ⟨r, hr⟩
      have hr2 : r ^ 2 = u := by rw [sq, ← hr]
      have hr0 : r ≠ 0 := fun h0 => hu (by rw [← hr2, h0, zero_pow two_ne_zero])
      have hne : r ≠ -r := fun heq => by
        have : (2 : F) * r = 0 := by linear_combination heq
        rcases mul_eq_zero.mp this with h20 | hr0'
        · exact h2 h20
        · exact hr0 hr0'
      have hset : (Finset.univ.filter fun y : F => y ^ 2 = u) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hr2, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, Finset.card_pair hne, (quadraticChar_one_iff_isSquare hu).mpr ⟨r, hr⟩]; norm_num
    · have hset : (Finset.univ.filter fun y : F => y ^ 2 = u) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy; exact hsq ⟨y, by rw [← hy, sq]⟩
      rw [hset, Finset.card_empty, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; norm_num

lemma cubic_monic_deg3_not_isSquare {F : Type*} [Field F] (a b : F) :
    (X ^ 3 + C a * X + C b : F[X]).Monic ∧
    (X ^ 3 + C a * X + C b : F[X]).natDegree = 3 ∧
    ¬ IsSquare (X ^ 3 + C a * X + C b : F[X]) := by
  have hlow_deg : (C a * X + C b : F[X]).degree < ((X ^ 3 : F[X])).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · calc (C a * X : F[X]).degree ≤ (C a : F[X]).degree + X.degree := degree_mul_le _ _
        _ ≤ (0 : WithBot ℕ) + (1 : ℕ) := add_le_add degree_C_le (by rw [degree_X]; exact le_rfl)
        _ = (1 : ℕ) := zero_add _
        _ < (3 : ℕ) := WithBot.coe_lt_coe.mpr (by decide)
    · exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  have hrew : (X ^ 3 + C a * X + C b : F[X]) = X ^ 3 + (C a * X + C b) := by ring
  have hmon : (X ^ 3 + C a * X + C b : F[X]).Monic := by
    rw [hrew]; exact (monic_X_pow 3).add_of_left hlow_deg
  have hdeg : (X ^ 3 + C a * X + C b : F[X]).natDegree = 3 := by
    rw [hrew]
    exact natDegree_eq_of_degree_eq_some
      (by rw [degree_add_eq_left_of_degree_lt hlow_deg, degree_X_pow])
  refine ⟨hmon, hdeg, ?_⟩
  rintro ⟨g, hg⟩
  have hg_ne : g ≠ 0 := fun h0 => hmon.ne_zero (by rw [hg, h0, mul_zero])
  have hd := congrArg natDegree hg
  rw [hdeg, natDegree_mul hg_ne hg_ne] at hd
  omega

/-- Minimal algebraic structure for Bombieri's (1973) elementary Stepanov upper bound on any
algebraic curve over a finite field `F`: an `F`-algebra integral domain `R` equipped with a
pole-order degree function `degInf : R → WithBot ℕ` having degree-1 residue field at `∞`. -/
structure BombieriCurveRing (F : Type*) [Field F]
    (R : Type*) [CommRing R] [IsDomain R] [Algebra F R] where
  degInf : R → WithBot ℕ
  degInf_zero : degInf 0 = ⊥
  degInf_eq_bot_iff : ∀ a, degInf a = ⊥ ↔ a = 0
  degInf_add_le : ∀ a b, degInf (a + b) ≤ max (degInf a) (degInf b)
  degInf_mul : ∀ a b, degInf (a * b) = degInf a + degInf b
  degInf_algebraMap : ∀ c : F, c ≠ 0 → degInf (algebraMap F R c) = 0
  degInf_cancel : ∀ a b : R, ∀ n : ℕ, degInf a = (n : ℕ) → degInf b = (n : ℕ) →
    ∃ c : F, degInf (a - c • b) < (n : ℕ)

namespace BombieriCurveRing

variable {F R : Type*} [Field F] [CommRing R] [IsDomain R] [Algebra F R]

lemma degInf_smul (B : BombieriCurveRing F R) {c : F} (hc : c ≠ 0) (a : R) :
    B.degInf (c • a) = B.degInf a := by
  rw [Algebra.smul_def, B.degInf_mul, B.degInf_algebraMap c hc, zero_add]

lemma degInf_smul_le (B : BombieriCurveRing F R) (c : F) (a : R) :
    B.degInf (c • a) ≤ B.degInf a := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, B.degInf_zero]; exact bot_le
  · rw [B.degInf_smul hc]

lemma degInf_neg (B : BombieriCurveRing F R) (a : R) : B.degInf (-a) = B.degInf a := by
  have h : -a = (-1 : F) • a := by simp
  rw [h, B.degInf_smul (by norm_num : (-1 : F) ≠ 0)]

lemma degInf_sub_le (B : BombieriCurveRing F R) (a b : R) :
    B.degInf (a - b) ≤ max (B.degInf a) (B.degInf b) := by
  rw [sub_eq_add_neg]; exact (B.degInf_add_le a (-b)).trans (by rw [B.degInf_neg])

lemma degInf_add_eq_left_of_lt (B : BombieriCurveRing F R) {a b : R}
    (h : B.degInf b < B.degInf a) : B.degInf (a + b) = B.degInf a := by
  apply le_antisymm
  · exact (B.degInf_add_le a b).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have hle := B.degInf_sub_le (a + b) b
    rw [add_sub_cancel_right] at hle
    exact (lt_of_le_of_lt hle (max_lt hlt h)).false

lemma degInf_pow_nat (B : BombieriCurveRing F R) {a : R} {d : ℕ}
    (ha : B.degInf a = (d : ℕ)) : ∀ m : ℕ, B.degInf (a ^ m) = ((m * d : ℕ) : WithBot ℕ)
  | 0 => by
    rw [pow_zero, zero_mul]
    have h1 : (1 : R) = algebraMap F R 1 := (map_one _).symm
    rw [h1, B.degInf_algebraMap 1 one_ne_zero]; rfl
  | m + 1 => by
    rw [pow_succ, B.degInf_mul, degInf_pow_nat B ha m, ha]; norm_cast; ring

lemma degInf_sum_le {ι : Type*} (B : BombieriCurveRing F R) (s : Finset ι) (f : ι → R)
    (M : WithBot ℕ) (h : ∀ i ∈ s, B.degInf (f i) ≤ M) :
    B.degInf (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction with
  | empty => simp [B.degInf_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (B.degInf_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a t))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def space (B : BombieriCurveRing F R) (m : ℕ) : Submodule F R where
  carrier := {a : R | B.degInf a ≤ (m : ℕ)}
  add_mem' ha hb := (B.degInf_add_le _ _).trans (max_le ha hb)
  zero_mem' := by simp [B.degInf_zero]
  smul_mem' c _ ha := (B.degInf_smul_le c _).trans ha

noncomputable def natDegInf (B : BombieriCurveRing F R) (a : R) : ℕ :=
  (B.degInf a).unbotD 0

lemma degInf_eq_natDegInf (B : BombieriCurveRing F R) {a : R} (ha : a ≠ 0) :
    B.degInf a = (B.natDegInf a : ℕ) := by
  unfold natDegInf
  cases h : B.degInf a with
  | bot => exact absurd ((B.degInf_eq_bot_iff a).mp h) ha
  | coe n => rfl

lemma sum_ne_zero_of_unique_max_degInf {ι : Type*} (B : BombieriCurveRing F R) (s : Finset ι)
    (f : ι → R) {i₀ : ι} (hi₀ : i₀ ∈ s) (hfi₀ : f i₀ ≠ 0)
    (hmax : ∀ i ∈ s, i ≠ i₀ → B.degInf (f i) < B.degInf (f i₀)) :
    ∑ i ∈ s, f i ≠ 0 := by
  classical
  rw [← Finset.add_sum_erase s f hi₀]
  have hlt : B.degInf (∑ i ∈ s.erase i₀, f i) < B.degInf (f i₀) := by
    have hsub : ∀ t : Finset ι, (∀ i ∈ t, B.degInf (f i) < B.degInf (f i₀)) →
        B.degInf (∑ i ∈ t, f i) < B.degInf (f i₀) := by
      intro t ht
      induction t using Finset.induction with
      | empty =>
        rw [Finset.sum_empty, B.degInf_zero, B.degInf_eq_natDegInf hfi₀]
        exact WithBot.bot_lt_coe _
      | insert a u hau ih =>
        rw [Finset.sum_insert hau]
        exact (B.degInf_add_le _ _).trans_lt
          (max_lt (ht a (Finset.mem_insert_self a u))
            (ih fun i hi => ht i (Finset.mem_insert_of_mem hi)))
    exact hsub (s.erase i₀) fun i hi => hmax i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  have heq := B.degInf_add_eq_left_of_lt hlt
  intro h0
  rw [h0, B.degInf_zero] at heq
  exact hfi₀ ((B.degInf_eq_bot_iff _).mp heq.symm)

noncomputable def nonGaps (B : BombieriCurveRing F R) (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (m + 1)).filter fun d => ∃ a : R, B.degInf a = (d : ℕ)

theorem exists_distinct_degInf_basis (B : BombieriCurveRing F R) (m : ℕ) :
    ∃ (u : (B.nonGaps m) → B.space m),
      (∀ d : B.nonGaps m, B.degInf (u d : R) = ((d : ℕ) : WithBot ℕ)) ∧
      LinearIndependent F u ∧
      Submodule.span F (Set.range u) = ⊤ := by
  classical
  have hex : ∀ d : B.nonGaps m, ∃ a : R, B.degInf a = ((d : ℕ) : WithBot ℕ) := fun d =>
    (Finset.mem_filter.mp d.2).2
  choose raw hraw using hex
  let u : (B.nonGaps m) → B.space m := fun d =>
    ⟨raw d, by
      change B.degInf (raw d) ≤ (m : ℕ)
      rw [hraw d]
      have hlt : d.val < m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp d.2).1
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp hlt)⟩
  have hu_deg : ∀ d : B.nonGaps m, B.degInf (u d : R) = ((d : ℕ) : WithBot ℕ) := hraw
  have hli : LinearIndependent F u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    obtain ⟨d_nz, hd_nz⟩ := hnot
    let T : Finset (B.nonGaps m) := Finset.univ.filter fun d => c d ≠ 0
    have hT_ne : T.Nonempty := ⟨d_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_nz⟩⟩
    obtain ⟨d₀, hd₀_T, hd₀_max⟩ := Finset.exists_max_image T (fun d => (d : ℕ)) hT_ne
    have hsum0 : (∑ d ∈ T, c d • (u d : R)) = 0 := by
      have hval := congrArg (B.space m).subtype hc
      rw [map_sum, map_zero] at hval
      simp only [Submodule.coe_subtype, SetLike.val_smul] at hval
      rw [← hval]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd_not => ?_
      have hc0 : c d = 0 := by
        by_contra hne; exact hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hc0, zero_smul]
    have hd₀_ne : c d₀ • (u d₀ : R) ≠ 0 := by
      intro h0
      have hd := B.degInf_smul (Finset.mem_filter.mp hd₀_T).2 (u d₀ : R)
      rw [h0, B.degInf_zero, hu_deg d₀] at hd
      exact WithBot.bot_ne_coe hd
    exact B.sum_ne_zero_of_unique_max_degInf T (fun d => c d • (u d : R)) hd₀_T hd₀_ne
      (fun d hd hne => by
        rw [B.degInf_smul (Finset.mem_filter.mp hd).2, B.degInf_smul (Finset.mem_filter.mp hd₀_T).2,
          hu_deg d, hu_deg d₀]
        have hle := hd₀_max d hd
        have hval_ne : (d : ℕ) ≠ (d₀ : ℕ) := fun e => hne (Subtype.ext e)
        exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hle hval_ne)) hsum0
  have hspan : Submodule.span F (Set.range u) = ⊤ := by
    rw [eq_top_iff]
    have hind : ∀ n : ℕ, ∀ x : B.space m, B.degInf (x : R) ≤ (n : ℕ) →
        x ∈ Submodule.span F (Set.range u) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x hx
        by_cases hx0 : (x : R) = 0
        · rw [show x = 0 from Subtype.ext hx0]; exact Submodule.zero_mem _
        · have hdegx : B.degInf (x : R) = (B.natDegInf (x : R) : ℕ) := B.degInf_eq_natDegInf hx0
          set d := B.natDegInf (x : R)
          have hd_le_n : d ≤ n := by rw [hdegx] at hx; exact_mod_cast hx
          have hd_le_m : d ≤ m := by
            have hx2 : B.degInf (x : R) ≤ (m : ℕ) := x.2
            rw [hdegx] at hx2; exact_mod_cast hx2
          have hd_mem : d ∈ B.nonGaps m :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨(x : R), hdegx⟩⟩
          let d_sub : B.nonGaps m := ⟨d, hd_mem⟩
          obtain ⟨c, hc_lt⟩ := B.degInf_cancel (x : R) (u d_sub : R) d hdegx (hu_deg d_sub)
          let y : B.space m := x - c • u d_sub
          have hy_lt : B.degInf (y : R) < (d : ℕ) := hc_lt
          have hy_mem : y ∈ Submodule.span F (Set.range u) := by
            by_cases hy0 : (y : R) = 0
            · rw [show y = 0 from Subtype.ext hy0]; exact Submodule.zero_mem _
            · have hdegy : B.degInf (y : R) = (B.natDegInf (y : R) : ℕ) := B.degInf_eq_natDegInf hy0
              have hlt_nat : B.natDegInf (y : R) < d := by rw [hdegy] at hy_lt; exact_mod_cast hy_lt
              exact ih (B.natDegInf (y : R)) (by omega) y (by rw [hdegy])
          have hx_eq : x = y + c • u d_sub := by dsimp only [y]; abel
          rw [hx_eq]
          exact Submodule.add_mem _ hy_mem
            (Submodule.smul_mem _ c (Submodule.subset_span ⟨d_sub, rfl⟩))
    intro x _; exact hind m x x.2
  exact ⟨u, hu_deg, hli, hspan⟩

lemma space_finite_and_finrank (B : BombieriCurveRing F R) (m : ℕ) :
    Module.Finite F (B.space m) ∧
    Module.finrank F (B.space m) = (B.nonGaps m).card ∧
    Module.finrank F (B.space m) ≤ m + 1 := by
  obtain ⟨u, _, hli, hspan⟩ := B.exists_distinct_degInf_basis m
  let b : Module.Basis (B.nonGaps m) F (B.space m) := Module.Basis.mk hli (by rw [hspan])
  have hfin : Module.Finite F (B.space m) := Module.Finite.of_basis b
  have hrank : Module.finrank F (B.space m) = (B.nonGaps m).card := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_coe]
  have hle : (B.nonGaps m).card ≤ m + 1 :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range (m + 1))
  exact ⟨hfin, hrank, hrank ▸ hle⟩

theorem bombieri_frob_linIndep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : BombieriCurveRing F R) {Q : ℕ}
    (u : ι → R) (d : ι → ℕ) (hu : ∀ i, B.degInf (u i) = (d i : ℕ))
    (hd_inj : Function.Injective d) (hd_lt : ∀ i, d i < Q)
    (g : ι → R) (hsum : ∑ i : ι, u i * (g i) ^ Q = 0) :
    ∀ i : ι, g i = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i_nz, hi_nz⟩ := hnot
  let T : Finset ι := Finset.univ.filter fun i => g i ≠ 0
  have hT_ne : T.Nonempty := ⟨i_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_nz⟩⟩
  let wdeg : ι → ℕ := fun i => d i + Q * B.natDegInf (g i)
  have hterm_deg : ∀ i ∈ T, B.degInf (u i * (g i) ^ Q) = (wdeg i : ℕ) := fun i hi => by
    have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
    rw [B.degInf_mul, hu i, B.degInf_pow_nat (B.degInf_eq_natDegInf hgi) Q]; norm_cast
  have hwdeg_inj : Set.InjOn wdeg (T : Set ι) := by
    intro i _ j _ hij
    dsimp only [wdeg] at hij
    have hmod := congrArg (· % Q) hij
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hd_lt i), Nat.mod_eq_of_lt (hd_lt j)] at hmod
    exact hd_inj hmod
  obtain ⟨i₀, hi₀_T, hi₀_max⟩ := Finset.exists_max_image T wdeg hT_ne
  have hsumT : ∑ i ∈ T, u i * (g i) ^ Q = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi_not => ?_
    have hgi0 : g i = 0 := by
      by_contra hne; exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hQ_pos : Q ≠ 0 := by have := hd_lt i; omega
    rw [hgi0, zero_pow hQ_pos, mul_zero]
  have hti₀_ne : u i₀ * (g i₀) ^ Q ≠ 0 := by
    intro h0
    have h := hterm_deg i₀ hi₀_T
    rw [h0, B.degInf_zero] at h
    exact WithBot.bot_ne_coe h
  exact B.sum_ne_zero_of_unique_max_degInf T (fun i => u i * (g i) ^ Q) hi₀_T hti₀_ne
    (fun i hi hne => by
      rw [hterm_deg i hi, hterm_deg i₀ hi₀_T]
      have hle := hi₀_max i hi
      have hval_ne : wdeg i ≠ wdeg i₀ := fun e => hne (hwdeg_inj hi hi₀_T e)
      exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hle hval_ne)) hsumT

theorem bombieri_stepanov_point_bound_any_genus
    {p k g : ℕ} [hp : Fact p.Prime] [Fintype F] [CharP F p]
    (_hk : 1 ≤ k) (hcard : Fintype.card F = (p ^ k) ^ 2)
    (B : BombieriCurveRing F R)
    (hQ_big : g ^ 2 + 3 * g + 1 < p ^ k)
    (hRR1 : p ^ k - g ≤ Module.finrank F (B.space (p ^ k - 1)))
    (hRR2 : p ^ k + g + 1 ≤ Module.finrank F (B.space (p ^ k + 2 * g)))
    (S : Finset (R →ₐ[F] F))
    (hbezout : ∀ W : R, W ≠ 0 → ∀ d : ℕ, B.degInf W ≤ (d : ℕ) →
      (S.filter fun P => P W = 0).card ≤ d) :
    (∃ W : R, W ≠ 0 ∧
      B.degInf W ≤ (((p ^ k) ^ 2 + (2 * g + 1) * (p ^ k) - 1 : ℕ) : WithBot ℕ) ∧
      ∀ P ∈ S, P W = 0) ∧
    S.card ≤ (p ^ k) ^ 2 + (2 * g + 1) * (p ^ k) - 1 := by
  classical
  set Q := p ^ k
  have hQ_pos : 1 ≤ Q := Nat.one_le_pow k p hp.out.pos
  set D := Q - 1
  set L := Q + 2 * g
  set M := Q * D + L
  have hM_eq : M = Q ^ 2 + 2 * g := by
    dsimp only [M, D, L]
    have h1 : Q * (Q - 1) + Q = Q * Q := by
      calc Q * (Q - 1) + Q = Q * (Q - 1) + Q * 1 := by ring
        _ = Q * (Q - 1 + 1) := (mul_add Q (Q - 1) 1).symm
        _ = Q * Q := by rw [Nat.sub_add_cancel hQ_pos]
    rw [sq]; omega
  obtain ⟨u, hu_deg, hu_li, hu_span⟩ := B.exists_distinct_degInf_basis D
  obtain ⟨v, hv_deg, hv_li, hv_span⟩ := B.exists_distinct_degInf_basis L
  have hfinD := B.space_finite_and_finrank D
  have hfinL := B.space_finite_and_finrank L
  have hfinM := B.space_finite_and_finrank M
  have : Module.Finite F (B.space M) := hfinM.1
  have hmemM : ∀ (i : B.nonGaps D) (j : B.nonGaps L),
      (u i : R) ^ Q * (v j : R) ∈ B.space M := fun i j => by
    change B.degInf ((u i : R) ^ Q * (v j : R)) ≤ (M : ℕ)
    rw [B.degInf_mul, B.degInf_pow_nat (hu_deg i) Q, hv_deg j]
    have hi_le : (i : ℕ) ≤ D := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1; omega
    have hj_le : (j : ℕ) ≤ L := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp j.2).1; omega
    norm_cast
    exact Nat.add_le_add (Nat.mul_le_mul_left Q hi_le) hj_le
  let Φ : (B.nonGaps D × B.nonGaps L → F) →ₗ[F] B.space M :=
    { toFun := fun a =>
        ∑ ij : B.nonGaps D × B.nonGaps L,
          a ij • ⟨(u ij.1 : R) ^ Q * (v ij.2 : R), hmemM ij.1 ij.2⟩
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hrank_lt : Module.finrank F (B.space M) <
      Module.finrank F (B.nonGaps D × B.nonGaps L → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_coe, Module.finrank_self, smul_eq_mul, mul_one]
    have hD_ge : Q - g ≤ (B.nonGaps D).card := hfinD.2.1 ▸ hRR1
    have hL_ge : Q + g + 1 ≤ (B.nonGaps L).card := hfinL.2.1 ▸ hRR2
    have hM_le : Module.finrank F (B.space M) ≤ Q ^ 2 + 2 * g + 1 := hM_eq ▸ hfinM.2.2
    have hprod_gt : Q ^ 2 + 2 * g + 1 < (Q - g) * (Q + g + 1) := by
      have hg_le : g ≤ Q := by nlinarith
      zify [hg_le]; nlinarith
    have hmono : (Q - g) * (Q + g + 1) ≤ (B.nonGaps D).card * (B.nonGaps L).card :=
      Nat.mul_le_mul hD_ge hL_ge
    omega
  have hker_nontriv : ∃ a : B.nonGaps D × B.nonGaps L → F, a ≠ 0 ∧ Φ a = 0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective Φ := (LinearMap.ker_eq_bot).mp (by
      rw [Submodule.eq_bot_iff]; intro a ha; by_contra ha0; exact h a ha0 ha)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨a, ha_ne0, hΦa⟩ := hker_nontriv
  have ha_sum0 : ∑ i : B.nonGaps D, ∑ j : B.nonGaps L,
      algebraMap F R (a (i, j)) * (u i : R) ^ Q * (v j : R) = 0 := by
    have hval := congrArg (B.space M).subtype hΦa
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zero, Submodule.coe_subtype,
      SetLike.val_smul, Fintype.sum_prod_type] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]; ring
  let gfn : B.nonGaps D → R := fun i => ∑ j : B.nonGaps L, (a (i, j)) • (v j : R)
  let W : R := ∑ i : B.nonGaps D, (u i : R) * (gfn i) ^ Q
  have hW_ne0 : W ≠ 0 := by
    intro hW0
    have hg0 : ∀ i : B.nonGaps D, gfn i = 0 :=
      B.bombieri_frob_linIndep (fun i => (u i : R)) (fun i => (i : ℕ)) hu_deg
        (fun i₁ i₂ h => Subtype.ext h)
        (fun i => by have := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1; omega)
        gfn hW0
    apply ha_ne0; ext ⟨i, j⟩
    have hlin : ∑ j' : B.nonGaps L, a (i, j') • v j' = 0 := by
      apply Subtype.ext
      change (B.space L).subtype (∑ j' : B.nonGaps L, a (i, j') • v j') = 0
      rw [map_sum]; simpa only [Submodule.coe_subtype, SetLike.val_smul] using hg0 i
    exact Fintype.linearIndependent_iff.mp hv_li (fun j' => a (i, j')) hlin j
  have hbound_eq : D + Q * L = Q ^ 2 + (2 * g + 1) * Q - 1 := by
    dsimp only [D, L]
    have h1 : Q * (Q + 2 * g) = Q ^ 2 + 2 * g * Q := by ring
    have h2 : (2 * g + 1) * Q = 2 * g * Q + Q := by ring
    omega
  have hW_deg : B.degInf W ≤ ((Q ^ 2 + (2 * g + 1) * Q - 1 : ℕ) : WithBot ℕ) := by
    rw [← hbound_eq]
    refine B.degInf_sum_le Finset.univ _ _ fun i _ => ?_
    by_cases hgi0 : gfn i = 0
    · rw [hgi0, zero_pow (by omega : Q ≠ 0), mul_zero, B.degInf_zero]; exact bot_le
    · have hgi_le : B.degInf (gfn i) ≤ (L : ℕ) :=
        B.degInf_sum_le Finset.univ _ _ fun j _ => (B.degInf_smul_le _ _).trans (v j).2
      have hgi_nat : B.natDegInf (gfn i) ≤ L := by
        rw [B.degInf_eq_natDegInf hgi0] at hgi_le; exact_mod_cast hgi_le
      rw [B.degInf_mul, hu_deg i, B.degInf_pow_nat (B.degInf_eq_natDegInf hgi0) Q]
      have hi_le : (i : ℕ) ≤ D := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1; omega
      norm_cast
      exact Nat.add_le_add hi_le (Nat.mul_le_mul_left Q hgi_nat)
  have hsum_pow_Q : ∀ (s : Finset (B.nonGaps D)) (f : B.nonGaps D → F),
      (∑ x ∈ s, f x) ^ Q = ∑ x ∈ s, (f x) ^ Q := fun s f => by
    induction s using Finset.induction with
    | empty => simp [zero_pow (by omega : Q ≠ 0)]
    | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_pow_char_pow, ih]
  have hpow_Q2 : ∀ x : F, (x ^ Q) ^ Q = x := fun x => by
    rw [← pow_mul, ← sq, ← hcard, FiniteField.pow_card]
  have hW_vanish : ∀ P ∈ S, P W = 0 := by
    intro P _
    have hPQ : (P W) ^ Q = 0 := by
      have hPW : P W = ∑ i : B.nonGaps D, P (u i : R) * (∑ j : B.nonGaps L, a (i, j) * P (v j : R)) ^ Q := by
        dsimp only [W, gfn]; rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_pow, map_sum]; congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
      rw [hPW, hsum_pow_Q]
      have hstep :
          ∑ i : B.nonGaps D, (P (u i : R) * (∑ j : B.nonGaps L, a (i, j) * P (v j : R)) ^ Q) ^ Q =
          ∑ i : B.nonGaps D, ∑ j : B.nonGaps L, a (i, j) * (P (u i : R)) ^ Q * P (v j : R) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, hpow_Q2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hstep]
      have hmap0 := congrArg P ha_sum0
      rw [map_zero, map_sum] at hmap0
      rw [← hmap0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, map_pow, AlgHom.commutes]; rfl
    exact eq_zero_of_pow_eq_zero hPQ
  have hfilt_eq : (S.filter fun P => P W = 0) = S := Finset.filter_true_of_mem hW_vanish
  have hcard_le := hbezout W hW_ne0 (Q ^ 2 + (2 * g + 1) * Q - 1) hW_deg
  rw [hfilt_eq] at hcard_le
  exact ⟨⟨W, hW_ne0, hW_deg, hW_vanish⟩, hcard_le⟩

end BombieriCurveRing

/-! ### 1B. Concrete Genus-1 `EllipticCoordRing` (`y² = c_lead (x³ + a x + b)`) -/

@[ext]
structure EllipticCoordRing (F : Type*) [Field F] (c_lead a b : F) where
  fst : F[X]
  snd : F[X]

namespace EllipticCoordRing

variable {F : Type*} [Field F] {c_lead a b : F}

noncomputable def H (c_lead a b : F) : F[X] :=
  C c_lead * (X ^ 3 + C a * X + C b)

lemma H_natDegree (hc : c_lead ≠ 0) : (H c_lead a b).natDegree = 3 := by
  obtain ⟨_, hdeg, _⟩ := cubic_monic_deg3_not_isSquare a b
  unfold H; rw [natDegree_C_mul hc, hdeg]

lemma H_ne_zero (hc : c_lead ≠ 0) : H c_lead a b ≠ 0 := by
  obtain ⟨hmon, _, _⟩ := cubic_monic_deg3_not_isSquare a b
  unfold H; exact mul_ne_zero (C_ne_zero.mpr hc) hmon.ne_zero

noncomputable instance : Zero (EllipticCoordRing F c_lead a b) := ⟨⟨0, 0⟩⟩
noncomputable instance : One (EllipticCoordRing F c_lead a b) := ⟨⟨1, 0⟩⟩
noncomputable instance : Add (EllipticCoordRing F c_lead a b) :=
  ⟨fun u v => ⟨u.fst + v.fst, u.snd + v.snd⟩⟩
noncomputable instance : Neg (EllipticCoordRing F c_lead a b) :=
  ⟨fun u => ⟨-u.fst, -u.snd⟩⟩
noncomputable instance : Sub (EllipticCoordRing F c_lead a b) :=
  ⟨fun u v => ⟨u.fst - v.fst, u.snd - v.snd⟩⟩
noncomputable instance : Mul (EllipticCoordRing F c_lead a b) :=
  ⟨fun u v => ⟨u.fst * v.fst + H c_lead a b * u.snd * v.snd, u.fst * v.snd + u.snd * v.fst⟩⟩
noncomputable instance : SMul F (EllipticCoordRing F c_lead a b) :=
  ⟨fun r u => ⟨C r * u.fst, C r * u.snd⟩⟩

noncomputable instance : CommRing (EllipticCoordRing F c_lead a b) where
  add_assoc u v w := by
    apply EllipticCoordRing.ext
    · change u.fst + v.fst + w.fst = u.fst + (v.fst + w.fst); ring
    · change u.snd + v.snd + w.snd = u.snd + (v.snd + w.snd); ring
  zero_add u := by
    apply EllipticCoordRing.ext
    · change 0 + u.fst = u.fst; ring
    · change 0 + u.snd = u.snd; ring
  add_zero u := by
    apply EllipticCoordRing.ext
    · change u.fst + 0 = u.fst; ring
    · change u.snd + 0 = u.snd; ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by
    apply EllipticCoordRing.ext
    · change -u.fst + u.fst = 0; ring
    · change -u.snd + u.snd = 0; ring
  add_comm u v := by
    apply EllipticCoordRing.ext
    · change u.fst + v.fst = v.fst + u.fst; ring
    · change u.snd + v.snd = v.snd + u.snd; ring
  sub_eq_add_neg u v := by
    apply EllipticCoordRing.ext
    · change u.fst - v.fst = u.fst + -v.fst; ring
    · change u.snd - v.snd = u.snd + -v.snd; ring
  mul_assoc u v w := by
    apply EllipticCoordRing.ext
    · change (u.fst * v.fst + H c_lead a b * u.snd * v.snd) * w.fst +
        H c_lead a b * (u.fst * v.snd + u.snd * v.fst) * w.snd =
        u.fst * (v.fst * w.fst + H c_lead a b * v.snd * w.snd) +
        H c_lead a b * u.snd * (v.fst * w.snd + v.snd * w.fst); ring
    · change (u.fst * v.fst + H c_lead a b * u.snd * v.snd) * w.snd +
        (u.fst * v.snd + u.snd * v.fst) * w.fst =
        u.fst * (v.fst * w.snd + v.snd * w.fst) +
        u.snd * (v.fst * w.fst + H c_lead a b * v.snd * w.snd); ring
  one_mul u := by
    apply EllipticCoordRing.ext
    · change 1 * u.fst + H c_lead a b * 0 * u.snd = u.fst; ring
    · change 1 * u.snd + 0 * u.fst = u.snd; ring
  mul_one u := by
    apply EllipticCoordRing.ext
    · change u.fst * 1 + H c_lead a b * u.snd * 0 = u.fst; ring
    · change u.fst * 0 + u.snd * 1 = u.snd; ring
  left_distrib u v w := by
    apply EllipticCoordRing.ext
    · change u.fst * (v.fst + w.fst) + H c_lead a b * u.snd * (v.snd + w.snd) =
        (u.fst * v.fst + H c_lead a b * u.snd * v.snd) +
        (u.fst * w.fst + H c_lead a b * u.snd * w.snd); ring
    · change u.fst * (v.snd + w.snd) + u.snd * (v.fst + w.fst) =
        (u.fst * v.snd + u.snd * v.fst) + (u.fst * w.snd + u.snd * w.fst); ring
  right_distrib u v w := by
    apply EllipticCoordRing.ext
    · change (u.fst + v.fst) * w.fst + H c_lead a b * (u.snd + v.snd) * w.snd =
        (u.fst * w.fst + H c_lead a b * u.snd * w.snd) +
        (v.fst * w.fst + H c_lead a b * v.snd * w.snd); ring
    · change (u.fst + v.fst) * w.snd + (u.snd + v.snd) * w.fst =
        (u.fst * w.snd + u.snd * w.fst) + (v.fst * w.snd + v.snd * w.fst); ring
  zero_mul u := by
    apply EllipticCoordRing.ext
    · change 0 * u.fst + H c_lead a b * 0 * u.snd = 0; ring
    · change 0 * u.snd + 0 * u.fst = 0; ring
  mul_zero u := by
    apply EllipticCoordRing.ext
    · change u.fst * 0 + H c_lead a b * u.snd * 0 = 0; ring
    · change u.fst * 0 + u.snd * 0 = 0; ring
  mul_comm u v := by
    apply EllipticCoordRing.ext
    · change u.fst * v.fst + H c_lead a b * u.snd * v.snd =
        v.fst * u.fst + H c_lead a b * v.snd * u.snd; ring
    · change u.fst * v.snd + u.snd * v.fst = v.fst * u.snd + v.snd * u.fst; ring

noncomputable instance : Algebra F (EllipticCoordRing F c_lead a b) where
  algebraMap :=
    { toFun := fun r => ⟨C r, 0⟩
      map_one' := by apply EllipticCoordRing.ext <;> [change C (1 : F) = 1; change (0 : F[X]) = 0] <;> simp
      map_mul' := fun r s => by
        apply EllipticCoordRing.ext
        · change C (r * s) = C r * C s + H c_lead a b * 0 * 0; simp
        · change (0 : F[X]) = C r * 0 + 0 * C s; ring
      map_zero' := by apply EllipticCoordRing.ext <;> [change C (0 : F) = 0; change (0 : F[X]) = 0] <;> simp
      map_add' := fun r s => by
        apply EllipticCoordRing.ext
        · change C (r + s) = C r + C s; simp
        · change (0 : F[X]) = 0 + 0; ring }
  commutes' := fun _ _ => mul_comm _ _
  smul_def' := fun r u => by
    apply EllipticCoordRing.ext
    · change C r * u.fst = C r * u.fst + H c_lead a b * 0 * u.snd; ring
    · change C r * u.snd = C r * u.snd + 0 * u.fst; ring

noncomputable def normPoly (u : EllipticCoordRing F c_lead a b) : F[X] :=
  u.fst ^ 2 - H c_lead a b * u.snd ^ 2

lemma normPoly_zero : normPoly (0 : EllipticCoordRing F c_lead a b) = 0 := by
  unfold normPoly; change (0 : F[X]) ^ 2 - H c_lead a b * 0 ^ 2 = 0; ring

lemma normPoly_mul (u v : EllipticCoordRing F c_lead a b) :
    normPoly (u * v) = normPoly u * normPoly v := by
  unfold normPoly
  change (u.fst * v.fst + H c_lead a b * u.snd * v.snd) ^ 2 -
      H c_lead a b * (u.fst * v.snd + u.snd * v.fst) ^ 2 =
    (u.fst ^ 2 - H c_lead a b * u.snd ^ 2) * (v.fst ^ 2 - H c_lead a b * v.snd ^ 2)
  ring

lemma normPoly_algebraMap (r : F) :
    normPoly (algebraMap F (EllipticCoordRing F c_lead a b) r) = C (r ^ 2) := by
  unfold normPoly; change (C r : F[X]) ^ 2 - H c_lead a b * 0 ^ 2 = C (r ^ 2); simp

lemma normPoly_degree_eq_max (hc : c_lead ≠ 0) (u : EllipticCoordRing F c_lead a b) :
    (normPoly u).degree =
      max (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
          (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) := by
  unfold normPoly
  have hH_ne : H c_lead a b ≠ 0 := H_ne_zero hc
  have hH_deg : (H c_lead a b).natDegree = 3 := H_natDegree hc
  by_cases hf : u.fst = 0
  · by_cases hg : u.snd = 0
    · simp [hf, hg]
    · simp only [hf, hg, ↓reduceIte, zero_pow two_ne_zero, zero_sub, degree_neg, bot_le, max_eq_right]
      have hne : H c_lead a b * u.snd ^ 2 ≠ 0 := mul_ne_zero hH_ne (pow_ne_zero 2 hg)
      rw [degree_eq_natDegree hne, natDegree_mul hH_ne (pow_ne_zero 2 hg), hH_deg, natDegree_pow]
      congr 1; omega
  · by_cases hg : u.snd = 0
    · simp only [hf, hg, ↓reduceIte, zero_pow two_ne_zero, mul_zero, sub_zero, bot_le, max_eq_left]
      rw [degree_eq_natDegree (pow_ne_zero 2 hf), natDegree_pow]
    · simp only [hf, hg, ↓reduceIte]
      have hd1 : (u.fst ^ 2).degree = ((2 * u.fst.natDegree : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree (pow_ne_zero 2 hf), natDegree_pow]
      have hd2 : (H c_lead a b * u.snd ^ 2).degree = ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree (mul_ne_zero hH_ne (pow_ne_zero 2 hg)),
          natDegree_mul hH_ne (pow_ne_zero 2 hg), hH_deg, natDegree_pow]; congr 1; omega
      rcases lt_or_gt_of_ne (by omega : 2 * u.fst.natDegree ≠ 2 * u.snd.natDegree + 3) with hlt | hgt
      · have hlt_d : (u.fst ^ 2).degree < (-(H c_lead a b * u.snd ^ 2)).degree := by
          rw [degree_neg, hd1, hd2]; exact WithBot.coe_lt_coe.mpr hlt
        rw [sub_eq_add_neg, degree_add_eq_right_of_degree_lt hlt_d, degree_neg, hd2]
        exact (max_eq_right (WithBot.coe_le_coe.mpr hlt.le)).symm
      · have hlt_d : (-(H c_lead a b * u.snd ^ 2)).degree < (u.fst ^ 2).degree := by
          rw [degree_neg, hd1, hd2]; exact WithBot.coe_lt_coe.mpr hgt
        rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt hlt_d, hd1]
        exact (max_eq_left (WithBot.coe_le_coe.mpr hgt.le)).symm

lemma normPoly_eq_zero_iff (hc : c_lead ≠ 0) (u : EllipticCoordRing F c_lead a b) :
    normPoly u = 0 ↔ u = 0 := by
  constructor
  · intro h0
    have hd := normPoly_degree_eq_max hc u
    rw [h0, degree_zero] at hd
    have h1 : (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ)) = ⊥ :=
      le_antisymm ((le_max_left _ _).trans hd.symm.le) bot_le
    have h2 : (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) = ⊥ :=
      le_antisymm ((le_max_right _ _).trans hd.symm.le) bot_le
    have hf : u.fst = 0 := by
      by_contra hne; rw [ite_eq_right (fun h => absurd h hne)] at h1; exact WithBot.coe_ne_bot h1
    have hg : u.snd = 0 := by
      by_contra hne; rw [ite_eq_right (fun h => absurd h hne)] at h2; exact WithBot.coe_ne_bot h2
    exact EllipticCoordRing.ext hf hg
  · rintro rfl; exact normPoly_zero

lemma isDomain_of_ne_zero (hc : c_lead ≠ 0) : IsDomain (EllipticCoordRing F c_lead a b) := by
  have : Nontrivial (EllipticCoordRing F c_lead a b) :=
    ⟨⟨1, 0, fun h => one_ne_zero (congrArg EllipticCoordRing.fst h)⟩⟩
  have : NoZeroDivisors (EllipticCoordRing F c_lead a b) := ⟨fun {u v} huv => by
    have hN : normPoly u * normPoly v = 0 := by rw [← normPoly_mul, huv, normPoly_zero]
    rcases mul_eq_zero.mp hN with hu | hv
    · exact Or.inl ((normPoly_eq_zero_iff hc u).mp hu)
    · exact Or.inr ((normPoly_eq_zero_iff hc v).mp hv)⟩
  exact NoZeroDivisors.to_isDomain _

noncomputable def toBombieriCurveRing (hc : c_lead ≠ 0) :
    letI : IsDomain (EllipticCoordRing F c_lead a b) := isDomain_of_ne_zero hc
    BombieriCurveRing F (EllipticCoordRing F c_lead a b) := by
  letI : IsDomain (EllipticCoordRing F c_lead a b) := isDomain_of_ne_zero hc
  refine
    { degInf := fun u => (normPoly u).degree
      degInf_zero := by rw [normPoly_zero, degree_zero]
      degInf_eq_bot_iff := fun u => by rw [degree_eq_bot, normPoly_eq_zero_iff hc]
      degInf_add_le := ?_
      degInf_mul := fun u v => by rw [normPoly_mul, degree_mul]
      degInf_algebraMap := fun r hr => by rw [normPoly_algebraMap, degree_C (pow_ne_zero 2 hr)]
      degInf_cancel := ?_ }
  · intro u v
    rw [normPoly_degree_eq_max hc (u + v), normPoly_degree_eq_max hc u, normPoly_degree_eq_max hc v]
    have hfst : (if (u + v).fst = 0 then ⊥ else ((2 * (u + v).fst.natDegree : ℕ) : WithBot ℕ)) ≤
        max (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
            (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ)) := by
      change (if u.fst + v.fst = 0 then ⊥ else ((2 * (u.fst + v.fst).natDegree : ℕ) : WithBot ℕ)) ≤ _
      by_cases huv : u.fst + v.fst = 0
      · rw [ite_eq_left huv]; exact bot_le
      · rw [ite_eq_right (fun h => absurd h huv)]
        by_cases hu : u.fst = 0
        · have hv : v.fst ≠ 0 := fun h => huv (by rw [hu, h, add_zero])
          rw [ite_eq_left hu, ite_eq_right (fun h => absurd h hv), max_eq_right bot_le, hu, zero_add]
        · by_cases hv : v.fst = 0
          · rw [ite_eq_right (fun h => absurd h hu), ite_eq_left hv, max_eq_left bot_le, hv, add_zero]
          · rw [ite_eq_right (fun h => absurd h hu), ite_eq_right (fun h => absurd h hv)]
            rcases le_max_iff.mp (natDegree_add_le u.fst v.fst) with h1 | h2
            · exact le_trans (by exact_mod_cast (by omega : 2 * (u.fst + v.fst).natDegree ≤ 2 * u.fst.natDegree)) (le_max_left _ _)
            · exact le_trans (by exact_mod_cast (by omega : 2 * (u.fst + v.fst).natDegree ≤ 2 * v.fst.natDegree)) (le_max_right _ _)
    have hsnd : (if (u + v).snd = 0 then ⊥ else ((2 * (u + v).snd.natDegree + 3 : ℕ) : WithBot ℕ)) ≤
        max (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ)) := by
      change (if u.snd + v.snd = 0 then ⊥ else ((2 * (u.snd + v.snd).natDegree + 3 : ℕ) : WithBot ℕ)) ≤ _
      by_cases huv : u.snd + v.snd = 0
      · rw [ite_eq_left huv]; exact bot_le
      · rw [ite_eq_right (fun h => absurd h huv)]
        by_cases hu : u.snd = 0
        · have hv : v.snd ≠ 0 := fun h => huv (by rw [hu, h, add_zero])
          rw [ite_eq_left hu, ite_eq_right (fun h => absurd h hv), max_eq_right bot_le, hu, zero_add]
        · by_cases hv : v.snd = 0
          · rw [ite_eq_right (fun h => absurd h hu), ite_eq_left hv, max_eq_left bot_le, hv, add_zero]
          · rw [ite_eq_right (fun h => absurd h hu), ite_eq_right (fun h => absurd h hv)]
            rcases le_max_iff.mp (natDegree_add_le u.snd v.snd) with h1 | h2
            · exact le_trans (by exact_mod_cast (by omega : 2 * (u.snd + v.snd).natDegree + 3 ≤ 2 * u.snd.natDegree + 3)) (le_max_left _ _)
            · exact le_trans (by exact_mod_cast (by omega : 2 * (u.snd + v.snd).natDegree + 3 ≤ 2 * v.snd.natDegree + 3)) (le_max_right _ _)
    exact max_le
      (hfst.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))))
      (hsnd.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _))))
  · intro u v n hu hv
    rw [normPoly_degree_eq_max hc u] at hu
    rw [normPoly_degree_eq_max hc v] at hv
    by_cases hev : n % 2 = 0
    · have hu_snd_lt : (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) < (n : ℕ) := by
        by_cases hg : u.snd = 0
        · rw [ite_eq_left hg]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h hg)]
          have hle : ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ) ≤ (n : ℕ) := by
            have h1 := le_max_right (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
              (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            rw [hu, ite_eq_right (fun h' => absurd h' hg)] at h1; exact h1
          have hnat : 2 * u.snd.natDegree + 3 ≤ n := by exact_mod_cast hle
          exact_mod_cast (by omega : 2 * u.snd.natDegree + 3 < n)
      have hv_snd_lt : (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ)) < (n : ℕ) := by
        by_cases hg : v.snd = 0
        · rw [ite_eq_left hg]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h hg)]
          have hle : ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ) ≤ (n : ℕ) := by
            have h1 := le_max_right (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ))
              (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            rw [hv, ite_eq_right (fun h' => absurd h' hg)] at h1; exact h1
          have hnat : 2 * v.snd.natDegree + 3 ≤ n := by exact_mod_cast hle
          exact_mod_cast (by omega : 2 * v.snd.natDegree + 3 < n)
      have hu_fst : (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ)) = (n : ℕ) := by
        rcases max_choice (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
            (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
        · rwa [h1] at hu
        · exfalso; rw [h2] at hu; exact (ne_of_lt hu_snd_lt) hu
      have hv_fst : (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ)) = (n : ℕ) := by
        rcases max_choice (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ))
            (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
        · rwa [h1] at hv
        · exfalso; rw [h2] at hv; exact (ne_of_lt hv_snd_lt) hv
      have huf_ne : u.fst ≠ 0 := fun h => by rw [ite_eq_left h] at hu_fst; exact WithBot.bot_ne_coe hu_fst
      have hvf_ne : v.fst ≠ 0 := fun h => by rw [ite_eq_left h] at hv_fst; exact WithBot.bot_ne_coe hv_fst
      rw [ite_eq_right (fun h => absurd h huf_ne)] at hu_fst
      rw [ite_eq_right (fun h => absurd h hvf_ne)] at hv_fst
      have hdu : 2 * u.fst.natDegree = n := by exact_mod_cast hu_fst
      have hdv : 2 * v.fst.natDegree = n := by exact_mod_cast hv_fst
      have hdeq : u.fst.natDegree = v.fst.natDegree := by omega
      let c : F := u.fst.leadingCoeff / v.fst.leadingCoeff
      refine ⟨c, ?_⟩
      rw [normPoly_degree_eq_max hc (u - c • v)]
      refine max_lt ?_ ?_
      · change (if u.fst - C c * v.fst = 0 then ⊥ else ((2 * (u.fst - C c * v.fst).natDegree : ℕ) : WithBot ℕ)) < (n : ℕ)
        by_cases h0 : u.fst - C c * v.fst = 0
        · rw [ite_eq_left h0]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h h0)]
          have hlt_deg : (u.fst - C c * v.fst).natDegree < u.fst.natDegree := by
            have hle_deg : (u.fst - C c * v.fst).natDegree ≤ u.fst.natDegree :=
              (natDegree_sub_le u.fst (C c * v.fst)).trans
                (max_le le_rfl ((natDegree_C_mul_le c v.fst).trans hdeq.symm.le))
            refine lt_of_le_of_ne hle_deg fun heq => ?_
            have hcoeff : (u.fst - C c * v.fst).coeff u.fst.natDegree = 0 := by
              rw [coeff_sub, coeff_C_mul, hdeq]
              have hvl : v.fst.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hvf_ne
              have : u.fst.coeff v.fst.natDegree = u.fst.leadingCoeff := by rw [← hdeq]; rfl
              rw [this]; change u.fst.leadingCoeff - c * v.fst.leadingCoeff = 0
              dsimp only [c]; rw [div_mul_cancel₀ _ hvl, sub_self]
            have hlc_ne : (u.fst - C c * v.fst).coeff (u.fst - C c * v.fst).natDegree ≠ 0 :=
              leadingCoeff_ne_zero.mpr h0
            rw [heq] at hlc_ne; exact hlc_ne hcoeff
          exact_mod_cast (by omega : 2 * (u.fst - C c * v.fst).natDegree < n)
      · change (if u.snd - C c * v.snd = 0 then ⊥ else ((2 * (u.snd - C c * v.snd).natDegree + 3 : ℕ) : WithBot ℕ)) < (n : ℕ)
        by_cases h0 : u.snd - C c * v.snd = 0
        · rw [ite_eq_left h0]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h h0)]
          rcases le_max_iff.mp (natDegree_sub_le u.snd (C c * v.snd)) with h1 | h2
          · by_cases hus : u.snd = 0
            · have hvs : v.snd ≠ 0 := fun hv0 => h0 (by rw [hus, hv0, mul_zero, sub_zero])
              rw [ite_eq_right (fun h => absurd h hvs)] at hv_snd_lt
              have hv_nat : 2 * v.snd.natDegree + 3 < n := by exact_mod_cast hv_snd_lt
              have hcv : (u.snd - C c * v.snd).natDegree ≤ v.snd.natDegree := by
                rw [hus, zero_sub, natDegree_neg]; exact natDegree_C_mul_le c v.snd
              exact_mod_cast (by omega : 2 * (u.snd - C c * v.snd).natDegree + 3 < n)
            · rw [ite_eq_right (fun h => absurd h hus)] at hu_snd_lt
              have hu_nat : 2 * u.snd.natDegree + 3 < n := by exact_mod_cast hu_snd_lt
              exact_mod_cast (by omega : 2 * (u.snd - C c * v.snd).natDegree + 3 < n)
          · by_cases hvs' : v.snd = 0
            · have hus : u.snd ≠ 0 := fun hu0 => h0 (by rw [hu0, hvs', mul_zero, sub_zero])
              rw [ite_eq_right (fun h => absurd h hus)] at hu_snd_lt
              have hu_nat : 2 * u.snd.natDegree + 3 < n := by exact_mod_cast hu_snd_lt
              rw [hvs', mul_zero, sub_zero]; exact_mod_cast hu_nat
            · rw [ite_eq_right (fun h => absurd h hvs')] at hv_snd_lt
              have hv_nat : 2 * v.snd.natDegree + 3 < n := by exact_mod_cast hv_snd_lt
              have hle' := h2.trans (natDegree_C_mul_le c v.snd)
              exact_mod_cast (by omega : 2 * (u.snd - C c * v.snd).natDegree + 3 < n)
    · have hu_fst_lt : (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ)) < (n : ℕ) := by
        by_cases hf : u.fst = 0
        · rw [ite_eq_left hf]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h hf)]
          have hle : ((2 * u.fst.natDegree : ℕ) : WithBot ℕ) ≤ (n : ℕ) := by
            have h1 := le_max_left (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
              (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            rw [hu, ite_eq_right (fun h' => absurd h' hf)] at h1; exact h1
          have hnat : 2 * u.fst.natDegree ≤ n := by exact_mod_cast hle
          exact_mod_cast (by omega : 2 * u.fst.natDegree < n)
      have hv_fst_lt : (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ)) < (n : ℕ) := by
        by_cases hf : v.fst = 0
        · rw [ite_eq_left hf]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h hf)]
          have hle : ((2 * v.fst.natDegree : ℕ) : WithBot ℕ) ≤ (n : ℕ) := by
            have h1 := le_max_left (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ))
              (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ))
            rw [hv, ite_eq_right (fun h' => absurd h' hf)] at h1; exact h1
          have hnat : 2 * v.fst.natDegree ≤ n := by exact_mod_cast hle
          exact_mod_cast (by omega : 2 * v.fst.natDegree < n)
      have hu_snd : (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) = (n : ℕ) := by
        rcases max_choice (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
            (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
        · exfalso; rw [h1] at hu; exact (ne_of_lt hu_fst_lt) hu
        · rwa [h2] at hu
      have hv_snd : (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ)) = (n : ℕ) := by
        rcases max_choice (if v.fst = 0 then ⊥ else ((2 * v.fst.natDegree : ℕ) : WithBot ℕ))
            (if v.snd = 0 then ⊥ else ((2 * v.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
        · exfalso; rw [h1] at hv; exact (ne_of_lt hv_fst_lt) hv
        · rwa [h2] at hv
      have hus_ne : u.snd ≠ 0 := fun h => by rw [ite_eq_left h] at hu_snd; exact WithBot.bot_ne_coe hu_snd
      have hvs_ne : v.snd ≠ 0 := fun h => by rw [ite_eq_left h] at hv_snd; exact WithBot.bot_ne_coe hv_snd
      rw [ite_eq_right (fun h => absurd h hus_ne)] at hu_snd
      rw [ite_eq_right (fun h => absurd h hvs_ne)] at hv_snd
      have hdu : 2 * u.snd.natDegree + 3 = n := by exact_mod_cast hu_snd
      have hdv : 2 * v.snd.natDegree + 3 = n := by exact_mod_cast hv_snd
      have hdeq : u.snd.natDegree = v.snd.natDegree := by omega
      let c : F := u.snd.leadingCoeff / v.snd.leadingCoeff
      refine ⟨c, ?_⟩
      rw [normPoly_degree_eq_max hc (u - c • v)]
      refine max_lt ?_ ?_
      · change (if u.fst - C c * v.fst = 0 then ⊥ else ((2 * (u.fst - C c * v.fst).natDegree : ℕ) : WithBot ℕ)) < (n : ℕ)
        by_cases h0 : u.fst - C c * v.fst = 0
        · rw [ite_eq_left h0]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h h0)]
          rcases le_max_iff.mp (natDegree_sub_le u.fst (C c * v.fst)) with h1 | h2
          · by_cases huf : u.fst = 0
            · have hvf : v.fst ≠ 0 := fun hv0 => h0 (by rw [huf, hv0, mul_zero, sub_zero])
              rw [ite_eq_right (fun h => absurd h hvf)] at hv_fst_lt
              have hv_nat : 2 * v.fst.natDegree < n := by exact_mod_cast hv_fst_lt
              have hcv : (u.fst - C c * v.fst).natDegree ≤ v.fst.natDegree := by
                rw [huf, zero_sub, natDegree_neg]; exact natDegree_C_mul_le c v.fst
              exact_mod_cast (by omega : 2 * (u.fst - C c * v.fst).natDegree < n)
            · rw [ite_eq_right (fun h => absurd h huf)] at hu_fst_lt
              have hu_nat : 2 * u.fst.natDegree < n := by exact_mod_cast hu_fst_lt
              exact_mod_cast (by omega : 2 * (u.fst - C c * v.fst).natDegree < n)
          · by_cases hvf : v.fst = 0
            · have huf : u.fst ≠ 0 := fun hu0 => h0 (by rw [hu0, hvf, mul_zero, sub_zero])
              rw [ite_eq_right (fun h => absurd h huf)] at hu_fst_lt
              have hu_nat : 2 * u.fst.natDegree < n := by exact_mod_cast hu_fst_lt
              rw [hvf, mul_zero, sub_zero]; exact_mod_cast hu_nat
            · rw [ite_eq_right (fun h => absurd h hvf)] at hv_fst_lt
              have hv_nat : 2 * v.fst.natDegree < n := by exact_mod_cast hv_fst_lt
              have hle' := h2.trans (natDegree_C_mul_le c v.fst)
              exact_mod_cast (by omega : 2 * (u.fst - C c * v.fst).natDegree < n)
      · change (if u.snd - C c * v.snd = 0 then ⊥ else ((2 * (u.snd - C c * v.snd).natDegree + 3 : ℕ) : WithBot ℕ)) < (n : ℕ)
        by_cases h0 : u.snd - C c * v.snd = 0
        · rw [ite_eq_left h0]; exact WithBot.bot_lt_coe n
        · rw [ite_eq_right (fun h => absurd h h0)]
          have hlt_deg : (u.snd - C c * v.snd).natDegree < u.snd.natDegree := by
            have hle_deg : (u.snd - C c * v.snd).natDegree ≤ u.snd.natDegree :=
              (natDegree_sub_le u.snd (C c * v.snd)).trans
                (max_le le_rfl ((natDegree_C_mul_le c v.snd).trans hdeq.symm.le))
            refine lt_of_le_of_ne hle_deg fun heq => ?_
            have hcoeff : (u.snd - C c * v.snd).coeff u.snd.natDegree = 0 := by
              rw [coeff_sub, coeff_C_mul, hdeq]
              have hvl : v.snd.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hvs_ne
              have : u.snd.coeff v.snd.natDegree = u.snd.leadingCoeff := by rw [← hdeq]; rfl
              rw [this]; change u.snd.leadingCoeff - c * v.snd.leadingCoeff = 0
              dsimp only [c]; rw [div_mul_cancel₀ _ hvl, sub_self]
            have hlc_ne : (u.snd - C c * v.snd).coeff (u.snd - C c * v.snd).natDegree ≠ 0 :=
              leadingCoeff_ne_zero.mpr h0
            rw [heq] at hlc_ne; exact hlc_ne hcoeff
          exact_mod_cast (by omega : 2 * (u.snd - C c * v.snd).natDegree + 3 < n)

lemma exists_degInf_eq (hc : c_lead ≠ 0) {d : ℕ} (hd : d ≠ 1) :
    ∃ u : EllipticCoordRing F c_lead a b, (normPoly u).degree = (d : ℕ) := by
  by_cases hev : d % 2 = 0
  · refine ⟨⟨X ^ (d / 2), 0⟩, ?_⟩
    rw [normPoly_degree_eq_max hc]
    have hne : (X ^ (d / 2) : F[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    simp only [hne, ↓reduceIte, natDegree_X_pow, bot_le, max_eq_left]
    exact_mod_cast (by omega : 2 * (d / 2) = d)
  · have hd3 : 3 ≤ d := by omega
    refine ⟨⟨0, X ^ ((d - 3) / 2)⟩, ?_⟩
    rw [normPoly_degree_eq_max hc]
    have hne : (X ^ ((d - 3) / 2) : F[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    simp only [hne, ↓reduceIte, natDegree_X_pow, bot_le, max_eq_right]
    exact_mod_cast (by omega : 2 * ((d - 3) / 2) + 3 = d)

lemma degInf_ne_one (hc : c_lead ≠ 0) (u : EllipticCoordRing F c_lead a b) :
    (normPoly u).degree ≠ (1 : ℕ) := by
  intro hu
  rw [normPoly_degree_eq_max hc u] at hu
  rcases max_choice (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
      (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
  · rw [h1] at hu
    by_cases hf : u.fst = 0
    · rw [ite_eq_left hf] at hu; exact WithBot.bot_ne_coe hu
    · rw [ite_eq_right (fun h => absurd h hf)] at hu
      have : 2 * u.fst.natDegree = 1 := by exact_mod_cast hu
      omega
  · rw [h2] at hu
    by_cases hg : u.snd = 0
    · rw [ite_eq_left hg] at hu; exact WithBot.bot_ne_coe hu
    · rw [ite_eq_right (fun h => absurd h hg)] at hu
      have : 2 * u.snd.natDegree + 3 = 1 := by exact_mod_cast hu
      omega

theorem ellBombieri_finrank_eq (hc : c_lead ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    let _ : IsDomain (EllipticCoordRing F c_lead a b) := isDomain_of_ne_zero hc
    Module.finrank F ((toBombieriCurveRing (F := F) (a := a) (b := b) hc).space m) = m := by
  let _ : IsDomain (EllipticCoordRing F c_lead a b) := isDomain_of_ne_zero hc
  let B := toBombieriCurveRing (F := F) (a := a) (b := b) hc
  have hBdeg : ∀ u : EllipticCoordRing F c_lead a b, B.degInf u = (normPoly u).degree := fun _ => rfl
  rw [(B.space_finite_and_finrank m).2.1]
  have hng : B.nonGaps m = (Finset.range (m + 1)).erase 1 := by
    ext d
    simp only [BombieriCurveRing.nonGaps, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hBdeg]
    constructor
    · rintro ⟨hlt, ⟨u, hu⟩⟩
      exact ⟨fun hd1 => degInf_ne_one hc u (hd1 ▸ hu), hlt⟩
    · rintro ⟨hd1, hlt⟩
      exact ⟨hlt, exists_degInf_eq hc hd1⟩
  rw [hng, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  omega

noncomputable def evalAlgHom {x y : F} (hxy : y ^ 2 = c_lead * (x ^ 3 + a * x + b)) :
    EllipticCoordRing F c_lead a b →ₐ[F] F where
  toFun u := u.fst.eval x + y * u.snd.eval x
  map_one' := by change (1 : F[X]).eval x + y * (0 : F[X]).eval x = 1; simp
  map_mul' u v := by
    change (u.fst * v.fst + H c_lead a b * u.snd * v.snd).eval x +
        y * (u.fst * v.snd + u.snd * v.fst).eval x =
      (u.fst.eval x + y * u.snd.eval x) * (v.fst.eval x + y * v.snd.eval x)
    have hH : (H c_lead a b).eval x = y ^ 2 := by unfold H; simp [hxy]
    simp only [eval_add, eval_mul, hH]; ring
  map_zero' := by change (0 : F[X]).eval x + y * (0 : F[X]).eval x = 0; simp
  map_add' u v := by
    change (u.fst + v.fst).eval x + y * (u.snd + v.snd).eval x =
      (u.fst.eval x + y * u.snd.eval x) + (v.fst.eval x + y * v.snd.eval x)
    simp only [eval_add]; ring
  commutes' r := by change (C r : F[X]).eval x + y * (0 : F[X]).eval x = r; simp

lemma evalAlgHom_injective {x₁ y₁ x₂ y₂ : F}
    (h₁ : y₁ ^ 2 = c_lead * (x₁ ^ 3 + a * x₁ + b))
    (h₂ : y₂ ^ 2 = c_lead * (x₂ ^ 3 + a * x₂ + b))
    (heq : evalAlgHom h₁ = evalAlgHom h₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hx := congrArg (fun φ : EllipticCoordRing F c_lead a b →ₐ[F] F => φ ⟨X, 0⟩) heq
  have hy := congrArg (fun φ : EllipticCoordRing F c_lead a b →ₐ[F] F => φ ⟨0, 1⟩) heq
  change X.eval x₁ + y₁ * (0 : F[X]).eval x₁ = X.eval x₂ + y₂ * (0 : F[X]).eval x₂ at hx
  change (0 : F[X]).eval x₁ + y₁ * (1 : F[X]).eval x₁ = (0 : F[X]).eval x₂ + y₂ * (1 : F[X]).eval x₂ at hy
  simp at hx hy; exact ⟨hx, hy⟩

theorem bombieri_twisted_elliptic_affine_le
    {p k : ℕ} [hp : Fact p.Prime] [Fintype F] [DecidableEq F] [CharP F p]
    (hp5 : 5 ≤ p) (hk : 1 ≤ k) (hcard : Fintype.card F = (p ^ k) ^ 2)
    (hQ6 : 6 ≤ p ^ k) (hc : c_lead ≠ 0) :
    (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = c_lead * (xy.1 ^ 3 + a * xy.1 + b)).card ≤
      (p ^ k) ^ 2 + 3 * (p ^ k) - 1 := by
  classical
  have h2_ne : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  let _ : IsDomain (EllipticCoordRing F c_lead a b) := isDomain_of_ne_zero hc
  let B := toBombieriCurveRing (F := F) (a := a) (b := b) hc
  let Pts : Finset (F × F) :=
    Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = c_lead * (xy.1 ^ 3 + a * xy.1 + b)
  let S : Finset (EllipticCoordRing F c_lead a b →ₐ[F] F) :=
    Pts.attach.image fun q => evalAlgHom (x := q.1.1) (y := q.1.2)
      (by have h := q.2; simp only [Pts, Finset.mem_filter] at h; exact h.2)
  have hS_card : S.card = Pts.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro p₁ p₂ h
    have hxy := evalAlgHom_injective
      (by have h := p₁.2; simp only [Pts, Finset.mem_filter] at h; exact h.2)
      (by have h := p₂.2; simp only [Pts, Finset.mem_filter] at h; exact h.2) h
    exact Subtype.ext (Prod.ext hxy.1 hxy.2)
  have hbezout : ∀ W : EllipticCoordRing F c_lead a b, W ≠ 0 → ∀ d : ℕ, B.degInf W ≤ (d : ℕ) →
      (S.filter fun P => P W = 0).card ≤ d := by
    intro W hW0 d hWd
    have hN_ne0 : normPoly W ≠ 0 := mt (normPoly_eq_zero_iff hc W).mp hW0
    have hN_deg : (normPoly W).natDegree ≤ d := by
      have h1 : (normPoly W).degree ≤ (d : ℕ) := hWd
      rw [degree_eq_natDegree hN_ne0] at h1; exact WithBot.coe_le_coe.mp h1
    let Z : Finset (F × F) := Pts.filter fun xy => W.fst.eval xy.1 + xy.2 * W.snd.eval xy.1 = 0
    have hcard_Z : (S.filter fun P => P W = 0).card ≤ Z.card := by
      have hsub : S.filter (fun P => P W = 0) ⊆
          Z.attach.image (fun q => evalAlgHom (x := q.1.1) (y := q.1.2)
            (by have h := q.2; simp only [Z, Pts, Finset.mem_filter] at h; exact h.1.2)) := by
        intro P hP
        rcases Finset.mem_filter.mp hP with ⟨hPS, hPW⟩
        rcases Finset.mem_image.mp hPS with ⟨q, _, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨q.1, Finset.mem_filter.mpr ⟨q.2, hPW⟩⟩, Finset.mem_attach _ _, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_attach]))
    have hZ_root : ∀ xy ∈ Z, xy.1 ∈ (normPoly W).roots.toFinset := fun xy hxy => by
      rcases Finset.mem_filter.mp hxy with ⟨hPt, hWxy⟩
      have heq : xy.2 ^ 2 = (H c_lead a b).eval xy.1 := by
        unfold H; simp [(Finset.mem_filter.mp hPt).2]
      rw [Multiset.mem_toFinset, mem_roots hN_ne0, IsRoot]
      unfold normPoly; simp only [eval_sub, eval_pow, eval_mul, ← heq]
      linear_combination (W.fst.eval xy.1 - xy.2 * W.snd.eval xy.1) * hWxy
    have hfiber_le : ∀ x : F, (Z.filter fun xy => xy.1 = x).card ≤ (normPoly W).roots.count x := by
      intro x
      set F_x := Z.filter fun xy => xy.1 = x
      by_cases h0 : F_x.card = 0
      · omega
      · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero h0) with ⟨⟨x₀, y₀⟩, hmem₀⟩
        have hx₀ : x₀ = x := (Finset.mem_filter.mp hmem₀).2; subst x₀
        have hmemZ₀ : (x, y₀) ∈ Z := (Finset.mem_filter.mp hmem₀).1
        have hPt₀ : (x, y₀) ∈ Pts := (Finset.mem_filter.mp hmemZ₀).1
        have hW₀ : W.fst.eval x + y₀ * W.snd.eval x = 0 := (Finset.mem_filter.mp hmemZ₀).2
        have hsub2 : F_x ⊆ {(x, y₀), (x, -y₀)} := by
          intro ⟨x', y'⟩ hmem
          have hx' : x' = x := (Finset.mem_filter.mp hmem).2; subst x'
          have hPt' : (x, y') ∈ Pts := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1
          have hy2 : y' ^ 2 = y₀ ^ 2 := (Finset.mem_filter.mp hPt').2.trans (Finset.mem_filter.mp hPt₀).2.symm
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | rfl <;> simp
        have hcard_le2 : F_x.card ≤ 2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
        by_cases h1 : F_x.card = 1
        · rw [h1]; exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hZ_root (x, y₀) hmemZ₀))
        · have hcard2 : F_x.card = 2 := by omega
          have hne_neg : y₀ ≠ -y₀ := fun heq => by
            have hsub1 : F_x ⊆ {(x, y₀)} := hsub2.trans (by rw [← heq]; simp)
            have hle1 : F_x.card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
            omega
          have hneg_mem : (x, -y₀) ∈ F_x := by
            by_contra hnot
            have hsub1 : F_x ⊆ {(x, y₀)} := fun p hp => by
              rcases Finset.mem_insert.mp (hsub2 hp) with rfl | h2
              · simp
              · exact absurd ((Finset.mem_singleton.mp h2) ▸ hp) hnot
            have hle1 : F_x.card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
            omega
          have hW_neg : W.fst.eval x + (-y₀) * W.snd.eval x = 0 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hneg_mem).1).2
          have hf0 : W.fst.eval x = 0 :=
            (mul_eq_zero.mp (by linear_combination hW₀ + hW_neg : (2 : F) * W.fst.eval x = 0)).resolve_left h2_ne
          have hy0_ne : y₀ ≠ 0 := fun h => hne_neg (by rw [h, neg_zero])
          have hg0 : W.snd.eval x = 0 :=
            (mul_eq_zero.mp (by linear_combination hW₀ - hf0 : y₀ * W.snd.eval x = 0)).resolve_left hy0_ne
          have hdvd_N : (X - C x) ^ 2 ∣ normPoly W :=
            dvd_sub (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hf0) 2)
              (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hg0) 2) _)
          rw [hcard2, count_roots, le_rootMultiplicity_iff hN_ne0]; exact hdvd_N
    have hZ_card_le : Z.card ≤ (normPoly W).natDegree := by
      calc Z.card = ∑ x ∈ (normPoly W).roots.toFinset, (Z.filter fun xy => xy.1 = x).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext xy; simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun h => ⟨xy.1, hZ_root xy h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
            · intro x₁ _ x₂ _ hne
              exact Finset.disjoint_left.mpr fun xy h1 h2 =>
                hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ ≤ ∑ x ∈ (normPoly W).roots.toFinset, (normPoly W).roots.count x :=
            Finset.sum_le_sum fun x _ => hfiber_le x
        _ = (normPoly W).roots.card := Multiset.toFinset_sum_count_eq _
        _ ≤ (normPoly W).natDegree := card_roots' _
    exact hcard_Z.trans (hZ_card_le.trans hN_deg)
  have hRR1 : p ^ k - 1 ≤ Module.finrank F (B.space (p ^ k - 1)) := by
    rw [ellBombieri_finrank_eq hc (by omega)]
  have hRR2 : p ^ k + 1 + 1 ≤ Module.finrank F (B.space (p ^ k + 2 * 1)) := by
    rw [ellBombieri_finrank_eq hc (by omega)]
  have hB := B.bombieri_stepanov_point_bound_any_genus (g := 1) hk hcard (by omega) hRR1 hRR2 S
    (fun W hW0 d hWd => by convert hbezout W hW0 d hWd)
  rw [← hS_card]; simpa using hB.2

theorem bombieri_elliptic_affine_lower
    {p k : ℕ} [hp : Fact p.Prime] [Fintype F] [DecidableEq F] [CharP F p]
    (hp5 : 5 ≤ p) (hk : 1 ≤ k) (hcard : Fintype.card F = (p ^ k) ^ 2)
    (hQ6 : 6 ≤ p ^ k) (a b : F) :
    (((p ^ k) ^ 2 : ℕ) : ℝ) - 3 * ((p ^ k : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card : ℝ) := by
  classical
  have h2_ne : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hrc : ringChar F ≠ 2 := by rw [ringChar.eq F p]; omega
  obtain ⟨d, hd_ns⟩ := FiniteField.exists_nonsquare (F := F) hrc
  have hd_ne : d ≠ 0 := fun h0 => hd_ns (h0 ▸ ⟨0, by simp⟩)
  have hup_tw := bombieri_twisted_elliptic_affine_le (F := F) (c_lead := d) (a := a) (b := b)
    hp5 hk hcard hQ6 hd_ne
  have hchi_d : quadraticChar F d = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hd_ns
  have hsum_aff :
      ((Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = 1 * (xy.1 ^ 3 + a * xy.1 + b)).card : ℤ) +
      ((Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = d * (xy.1 ^ 3 + a * xy.1 + b)).card : ℤ) =
      2 * (Fintype.card F : ℤ) := by
    have hgroup : ∀ c : F,
        (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = c * (xy.1 ^ 3 + a * xy.1 + b)).card =
        ∑ x : F, (Finset.univ.filter fun y : F => y ^ 2 = c * (x ^ 3 + a * x + b)).card := fun c => by
      have hfilt : (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = c * (xy.1 ^ 3 + a * xy.1 + b)) =
          (Finset.univ.sigma (fun x : F => Finset.univ.filter fun y : F =>
            y ^ 2 = c * (x ^ 3 + a * x + b))).map
            ⟨fun p => (p.1, p.2), fun p q h => by cases p; cases q; cases h; rfl⟩ := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
        exact ⟨fun h => ⟨⟨x, y⟩, h, rfl⟩, fun ⟨⟨x', y'⟩, h, heq⟩ => by
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
      rw [hfilt, Finset.card_map, Finset.card_sigma]
    rw [hgroup 1, hgroup d]; push_cast; rw [← Finset.sum_add_distrib]
    calc ∑ x : F, (((Finset.univ.filter fun y : F => y ^ 2 = 1 * (x ^ 3 + a * x + b)).card : ℤ) +
            ((Finset.univ.filter fun y : F => y ^ 2 = d * (x ^ 3 + a * x + b)).card : ℤ))
        = ∑ x : F, ((1 + (quadraticChar F (1 * (x ^ 3 + a * x + b)) : ℤ)) +
            (1 + (quadraticChar F (d * (x ^ 3 + a * x + b)) : ℤ))) :=
          Finset.sum_congr rfl fun x _ => by
            rw [card_sq_eq_one_add_quadraticChar h2_ne, card_sq_eq_one_add_quadraticChar h2_ne]
      _ = ∑ _x : F, (2 : ℤ) :=
          Finset.sum_congr rfl fun x _ => by rw [one_mul, map_mul (quadraticChar F), hchi_d]; ring
      _ = 2 * (Fintype.card F : ℤ) := by simp [mul_comm]
  have h1 : 1 ≤ (p ^ k) ^ 2 + 3 * p ^ k := by nlinarith
  have htw_z : ((Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = d * (xy.1 ^ 3 + a * xy.1 + b)).card : ℤ) ≤
      ((p ^ k) ^ 2 : ℕ) + 3 * (p ^ k : ℤ) - 1 := by zify [h1] at hup_tw; exact hup_tw
  rw [hcard] at hsum_aff
  have heq1 : (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = 1 * (xy.1 ^ 3 + a * xy.1 + b)) =
      (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b) := by
    ext xy; simp
  rw [heq1] at hsum_aff
  have hlo_z : (((p ^ k) ^ 2 : ℕ) : ℤ) - 3 * (p ^ k : ℤ) + 1 ≤
      ((Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card : ℤ) := by linarith
  have hlo_r : (((p ^ k) ^ 2 : ℕ) : ℝ) - 3 * ((p ^ k : ℕ) : ℝ) + 1 ≤
      ((Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card : ℝ) := by
    exact_mod_cast hlo_z
  linarith

end EllipticCoordRing

/-! ### 1C. Galois-Twist Cancellation & Step 3 Power-Sum Root Descent -/

theorem galois_twist_upper_to_charSum_and_lower
    {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℝ) (M : ℝ) (hM : ∀ g, N g ≤ M) :
    (∀ χ : ι → ℂ, (∀ g, ‖χ g‖ = 1) → (∑ g : ι, χ g) = 0 →
      ‖∑ g : ι, (N g : ℂ) * χ g‖ ≤ (Fintype.card ι : ℝ) * M - ∑ g : ι, N g) ∧
    (∀ g₀ : ι, (∑ g : ι, N g) - ((Fintype.card ι - 1 : ℕ) : ℝ) * M ≤ N g₀) := by
  refine ⟨fun χ hχ1 hχ0 => ?_, fun g₀ => ?_⟩
  · have hrew : (∑ g : ι, (N g : ℂ) * χ g) = -(∑ g : ι, ((M - N g : ℝ) : ℂ) * χ g) := by
      have hM0 : (∑ g : ι, (M : ℂ) * χ g) = 0 := by rw [← Finset.mul_sum, hχ0, mul_zero]
      rw [← sub_zero (∑ g : ι, (N g : ℂ) * χ g), ← hM0, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun g _ => by push_cast; ring
    rw [hrew, norm_neg]
    calc ‖∑ g : ι, ((M - N g : ℝ) : ℂ) * χ g‖
        ≤ ∑ g : ι, ‖((M - N g : ℝ) : ℂ) * χ g‖ := norm_sum_le _ _
      _ = ∑ g : ι, (M - N g) := Finset.sum_congr rfl fun g _ => by
          rw [norm_mul, hχ1 g, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (hM g))]
      _ = (Fintype.card ι : ℝ) * M - ∑ g : ι, N g := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · have hsplit : ∑ g : ι, N g = N g₀ + ∑ g ∈ Finset.univ.erase g₀, N g :=
      (Finset.add_sum_erase Finset.univ N (Finset.mem_univ g₀)).symm
    have hrest : ∑ g ∈ Finset.univ.erase g₀, N g ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * M := by
      calc ∑ g ∈ Finset.univ.erase g₀, N g
          ≤ ∑ _g ∈ Finset.univ.erase g₀, M := Finset.sum_le_sum fun g _ => hM g
        _ = ((Finset.univ.erase g₀).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * M := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ]
    linarith

theorem norm_le_sqrt_of_power_sum_arithProg_bound
    (R : Multiset ℂ) {p d₀ : ℕ} (hp_pos : 0 < p) (hd₀ : 1 ≤ d₀) (A : ℝ) (k₀ : ℕ)
    (hbound : ∀ k ≥ k₀,
      ‖(R.map fun ω => ω ^ (d₀ * k)).sum‖ ≤ A * (Real.sqrt (p : ℝ)) ^ (d₀ * k)) :
    (∀ ω ∈ R, ‖ω‖ ≤ Real.sqrt (p : ℝ)) ∧
    ‖(R.map fun ω => ω).sum‖ ≤ (R.card : ℝ) * Real.sqrt (p : ℝ) := by
  have hroots : ∀ ω ∈ R, ‖ω‖ ≤ Real.sqrt (p : ℝ) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨ω_bad, hω_bad, hgt_sqrt⟩ := hnot
    have hR_ne : R.toFinset.Nonempty := ⟨ω_bad, Multiset.mem_toFinset.mpr hω_bad⟩
    obtain ⟨ω₀, hω₀_fs, hω₀_max⟩ := Finset.exists_max_image R.toFinset (fun ω => ‖ω‖) hR_ne
    have hω₀_mem : ω₀ ∈ R := Multiset.mem_toFinset.mp hω₀_fs
    set M : ℝ := ‖ω₀‖
    have hM_gt : Real.sqrt (p : ℝ) < M :=
      hgt_sqrt.trans_le (hω₀_max ω_bad (Multiset.mem_toFinset.mpr hω_bad))
    have hM_pos : 0 < M := lt_of_le_of_lt (Real.sqrt_nonneg _) hM_gt
    have hd₀_ne : d₀ ≠ 0 := by omega
    have hsqrt_pow_lt : (Real.sqrt (p : ℝ)) ^ d₀ < M ^ d₀ :=
      pow_lt_pow_left₀ hM_gt (Real.sqrt_nonneg _) hd₀_ne
    set r : ℝ := (Real.sqrt (p : ℝ)) ^ d₀ / M ^ d₀
    have hr_nn : 0 ≤ r := by positivity
    have hr_lt_one : r < 1 := (div_lt_one (by positivity)).mpr hsqrt_pow_lt
    have hA_nn : 0 ≤ A := by
      have h0 := hbound k₀ le_rfl
      have hnn : 0 ≤ ‖(R.map fun ω => ω ^ (d₀ * k₀)).sum‖ := norm_nonneg _
      have hp_pos' : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp_pos)
      have hpow_pos : 0 < (Real.sqrt (p : ℝ)) ^ (d₀ * k₀) := pow_pos hp_pos' _
      nlinarith
    set θ : ℂ := ω₀ ^ d₀
    have hθ_norm : ‖θ‖ = M ^ d₀ := by dsimp only [θ]; rw [norm_pow]
    have hθ_ne : θ ≠ 0 := by
      intro h0; have := congrArg norm h0; rw [hθ_norm, norm_zero] at this
      exact (ne_of_gt (pow_pos hM_pos d₀)) this
    let z : ℂ → ℂ := fun ω => ω ^ d₀ / θ
    have hz_norm : ∀ ω ∈ R, ‖z ω‖ ≤ 1 := fun ω hω => by
      dsimp only [z]; rw [norm_div, norm_pow, hθ_norm]
      exact (div_le_one (by positivity)).mpr
        (pow_le_pow_left₀ (norm_nonneg _) (hω₀_max ω (Multiset.mem_toFinset.mpr hω)) d₀)
    have hz_ω₀ : z ω₀ = 1 := div_self hθ_ne
    set R₁ := R.filter (fun ω => z ω = 1)
    set R₂ := R.filter (fun ω => z ω ≠ 1)
    have hR_split : R = R₁ + R₂ := (Multiset.filter_add_not (fun ω => z ω = 1) R).symm
    have hR₁_pos : 1 ≤ R₁.card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨ω₀, Multiset.mem_filter.mpr ⟨hω₀_mem, hz_ω₀⟩⟩
    set B : ℝ := (R₂.map fun ω => 2 / ‖z ω - 1‖).sum
    have hN_bound : ∀ N : ℕ, (R₁.card : ℝ) * (N : ℝ) ≤ B + A * r ^ k₀ / (1 - r) := by
      intro N
      have hupper : ‖∑ j ∈ Finset.range N, (R.map fun ω => (z ω) ^ (k₀ + j)).sum‖ ≤
          A * r ^ k₀ / (1 - r) := by
        have hterm : ∀ j ∈ Finset.range N,
            ‖(R.map fun ω => (z ω) ^ (k₀ + j)).sum‖ ≤ A * r ^ (k₀ + j) := fun j _ => by
          have hrew : (R.map fun ω => (z ω) ^ (k₀ + j)).sum =
              (R.map fun ω => ω ^ (d₀ * (k₀ + j))).sum / θ ^ (k₀ + j) := by
            have h1 : ∀ S : Multiset ℂ, (S.map fun ω => (z ω) ^ (k₀ + j)).sum =
                (S.map fun ω => ω ^ (d₀ * (k₀ + j))).sum / θ ^ (k₀ + j) := fun S => by
              induction S using Multiset.induction with
              | empty => simp
              | cons a s ih =>
                simp only [Multiset.map_cons, Multiset.sum_cons, ih, add_div]
                congr 1; dsimp only [z]; rw [div_pow, ← pow_mul]
            exact h1 R
          rw [hrew, norm_div, norm_pow, hθ_norm]
          have hbk := hbound (k₀ + j) (Nat.le_add_right k₀ j)
          calc ‖(R.map fun ω => ω ^ (d₀ * (k₀ + j))).sum‖ / (M ^ d₀) ^ (k₀ + j)
              ≤ (A * (Real.sqrt (p : ℝ)) ^ (d₀ * (k₀ + j))) / (M ^ d₀) ^ (k₀ + j) :=
                div_le_div_of_nonneg_right hbk (by positivity)
            _ = A * ((Real.sqrt (p : ℝ)) ^ d₀ / M ^ d₀) ^ (k₀ + j) := by
                rw [pow_mul, div_pow, mul_div_assoc]
        calc ‖∑ j ∈ Finset.range N, (R.map fun ω => (z ω) ^ (k₀ + j)).sum‖
            ≤ ∑ j ∈ Finset.range N, ‖(R.map fun ω => (z ω) ^ (k₀ + j)).sum‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range N, A * r ^ (k₀ + j) := Finset.sum_le_sum hterm
          _ = A * r ^ k₀ * ∑ j ∈ Finset.range N, r ^ j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
          _ = A * r ^ k₀ * ((r ^ N - 1) / (r - 1)) := by rw [geom_sum_eq hr_lt_one.ne]
          _ ≤ A * r ^ k₀ * (1 / (1 - r)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
                field_simp [sub_ne_zero.mpr hr_lt_one.ne, sub_ne_zero.mpr hr_lt_one.ne']; ring]
              exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn N]) (by linarith)
          _ = A * r ^ k₀ / (1 - r) := by ring
      have hswap : ∀ S : Multiset ℂ,
          ∑ j ∈ Finset.range N, (S.map fun ω => (z ω) ^ (k₀ + j)).sum =
          (S.map fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)).sum := fun S => by
        induction S using Multiset.induction with
        | empty => simp
        | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
      have hsplit_eq : ∑ j ∈ Finset.range N, (R.map fun ω => (z ω) ^ (k₀ + j)).sum =
          (R₁.card : ℂ) * (N : ℂ) + (R₂.map fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)).sum := by
        rw [hswap, hR_split, Multiset.map_add, Multiset.sum_add]
        congr 1
        have h1 : R₁.map (fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)) =
            Multiset.replicate R₁.card (N : ℂ) := by
          refine Multiset.eq_replicate.mpr ⟨by simp, fun y hy => ?_⟩
          obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hy
          rw [(Multiset.mem_filter.mp hω).2]; simp
        rw [h1, Multiset.sum_replicate, nsmul_eq_mul]
      have hR₂_bound : ‖(R₂.map fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)).sum‖ ≤ B := by
        have hms : ∀ S : Multiset ℂ, (∀ ω ∈ S, ‖z ω‖ ≤ 1 ∧ z ω ≠ 1) →
            ‖(S.map fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)).sum‖ ≤
              (S.map fun ω => 2 / ‖z ω - 1‖).sum := fun S hS => by
          induction S using Multiset.induction with
          | empty => simp
          | cons ω s ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            obtain ⟨hω_le, hω_ne⟩ := hS ω (Multiset.mem_cons_self _ _)
            have hs_le := ih fun u hu => hS u (Multiset.mem_cons_of_mem hu)
            have hterm_le : ‖∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)‖ ≤ 2 / ‖z ω - 1‖ := by
              have hfac : ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j) =
                  (z ω) ^ k₀ * (((z ω) ^ N - 1) / (z ω - 1)) := by
                rw [← geom_sum_eq hω_ne, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
              rw [hfac, norm_mul, norm_div, norm_pow]
              have h1 : ‖z ω‖ ^ k₀ ≤ 1 := pow_le_one₀ (norm_nonneg _) hω_le
              have h2 : ‖(z ω) ^ N - 1‖ ≤ 2 := by
                calc ‖(z ω) ^ N - 1‖ ≤ ‖(z ω) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                  _ = ‖z ω‖ ^ N + 1 := by rw [norm_pow, norm_one]
                  _ ≤ 1 + 1 := add_le_add (pow_le_one₀ (norm_nonneg _) hω_le) le_rfl
                  _ = 2 := by norm_num
              have hden_pos : 0 < ‖z ω - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω_ne)
              calc ‖z ω‖ ^ k₀ * (‖(z ω) ^ N - 1‖ / ‖z ω - 1‖)
                  ≤ 1 * (2 / ‖z ω - 1‖) :=
                    mul_le_mul h1 (div_le_div_of_nonneg_right h2 hden_pos.le) (by positivity) zero_le_one
                _ = 2 / ‖z ω - 1‖ := one_mul _
            exact (norm_add_le _ _).trans (add_le_add hterm_le hs_le)
        exact hms R₂ fun ω hω => ⟨hz_norm ω (Multiset.mem_filter.mp hω).1, (Multiset.mem_filter.mp hω).2⟩
      have htri : (R₁.card : ℝ) * (N : ℝ) - B ≤
          ‖∑ j ∈ Finset.range N, (R.map fun ω => (z ω) ^ (k₀ + j)).sum‖ := by
        rw [hsplit_eq]
        have h1 : ‖((R₁.card : ℂ) * (N : ℂ))‖ = (R₁.card : ℝ) * (N : ℝ) := by
          rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        have h2 := norm_sub_norm_le ((R₁.card : ℂ) * (N : ℂ))
          (-(R₂.map fun ω => ∑ j ∈ Finset.range N, (z ω) ^ (k₀ + j)).sum)
        rw [sub_neg_eq_add, norm_neg, h1] at h2; linarith
      linarith
    set N₀ : ℕ := Nat.ceil (B + A * r ^ k₀ / (1 - r)) + 1
    have hcontra := hN_bound N₀
    have hR1_ge : (1 : ℝ) ≤ (R₁.card : ℝ) := Nat.one_le_cast.mpr hR₁_pos
    have hN0_gt : B + A * r ^ k₀ / (1 - r) < (N₀ : ℝ) := by
      have hceil := Nat.le_ceil (B + A * r ^ k₀ / (1 - r)); dsimp only [N₀]; push_cast; linarith
    have hmul_ge : (N₀ : ℝ) ≤ (R₁.card : ℝ) * (N₀ : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
    linarith
  refine ⟨hroots, ?_⟩
  have hms_norm : ∀ S : Multiset ℂ, (∀ ω ∈ S, ‖ω‖ ≤ Real.sqrt (p : ℝ)) →
      ‖(S.map fun ω => ω).sum‖ ≤ (S.card : ℝ) * Real.sqrt (p : ℝ) := by
    intro S hS
    induction S using Multiset.induction with
    | empty => simp
    | cons ω s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      calc ‖ω + (s.map fun ω => ω).sum‖ ≤ ‖ω‖ + ‖(s.map fun ω => ω).sum‖ := norm_add_le _ _
        _ ≤ Real.sqrt (p : ℝ) + (s.card : ℝ) * Real.sqrt (p : ℝ) :=
            add_le_add (hS ω (Multiset.mem_cons_self _ _)) (ih fun u hu => hS u (Multiset.mem_cons_of_mem hu))
        _ = ((s.card : ℝ) + 1) * Real.sqrt (p : ℝ) := by ring
  exact hms_norm R hroots

theorem bombieri_stepanov_langSheaf_master_assembly
    {p D d₀ k₀ : ℕ} (hp_pos : 0 < p) (hd₀ : 1 ≤ d₀) (S : ℕ → ℂ)
    (R : Multiset ℂ) (hR_card : R.card ≤ D)
    (hL_trace : ∀ m ≥ 1, S m = -(R.map fun ω => ω ^ m).sum)
    (C C₀ : ℝ)
    (htwists : ∀ k ≥ k₀,
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
        (N : ι → ℝ) (χ : ι → ℂ),
        (∀ g, N g ≤ (Real.sqrt (p : ℝ)) ^ (2 * (d₀ * k)) + C * (Real.sqrt (p : ℝ)) ^ (d₀ * k)) ∧
        (Fintype.card ι : ℝ) * ((Real.sqrt (p : ℝ)) ^ (2 * (d₀ * k)) -
            C₀ * (Real.sqrt (p : ℝ)) ^ (d₀ * k)) ≤ ∑ g : ι, N g ∧
        (∀ g, ‖χ g‖ = 1) ∧
        (∑ g : ι, χ g) = 0 ∧
        S (d₀ * k) = ((Fintype.card ι : ℝ) : ℂ)⁻¹ * ∑ g : ι, (N g : ℂ) * χ g) :
    (∀ ω ∈ R, ‖ω‖ ≤ Real.sqrt (p : ℝ)) ∧
    (∀ m ≥ 1, ‖S m‖ ≤ (D : ℝ) * (Real.sqrt (p : ℝ)) ^ m) ∧
    ‖S 1‖ ≤ (D : ℝ) * Real.sqrt (p : ℝ) := by
  have hbound : ∀ k ≥ max 1 k₀,
      ‖(R.map fun ω => ω ^ (d₀ * k)).sum‖ ≤ (C + C₀) * (Real.sqrt (p : ℝ)) ^ (d₀ * k) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans (le_max_left 1 k₀) hk
    have hkk0 : k₀ ≤ k := le_trans (le_max_right 1 k₀) hk
    have hdm1 : 1 ≤ d₀ * k := Nat.mul_pos (by omega) (by omega)
    obtain ⟨ι, hfin, hdec, hne, N, χ, hN_up, hN_sum, hχ1, hχ0, hS_eq⟩ := htwists k hkk0
    let _ : Fintype ι := hfin
    let _ : DecidableEq ι := hdec
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcancel := (galois_twist_upper_to_charSum_and_lower N
      ((Real.sqrt (p : ℝ)) ^ (2 * (d₀ * k)) + C * (Real.sqrt (p : ℝ)) ^ (d₀ * k)) hN_up).1
      χ hχ1 hχ0
    have hS_norm : ‖S (d₀ * k)‖ ≤ (C + C₀) * (Real.sqrt (p : ℝ)) ^ (d₀ * k) := by
      rw [hS_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcard_pos]
      have hdiff : (Fintype.card ι : ℝ) *
            ((Real.sqrt (p : ℝ)) ^ (2 * (d₀ * k)) + C * (Real.sqrt (p : ℝ)) ^ (d₀ * k)) -
            ∑ g : ι, N g ≤
          (Fintype.card ι : ℝ) * ((C + C₀) * (Real.sqrt (p : ℝ)) ^ (d₀ * k)) := by linarith
      calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ g : ι, (N g : ℂ) * χ g‖
          ≤ (Fintype.card ι : ℝ)⁻¹ *
              ((Fintype.card ι : ℝ) * ((C + C₀) * (Real.sqrt (p : ℝ)) ^ (d₀ * k))) :=
            mul_le_mul_of_nonneg_left (hcancel.trans hdiff) (by positivity)
        _ = (C + C₀) * (Real.sqrt (p : ℝ)) ^ (d₀ * k) := inv_mul_cancel_left₀ hcard_pos.ne' _
    rw [hL_trace (d₀ * k) hdm1, norm_neg] at hS_norm; exact hS_norm
  have hdesc := norm_le_sqrt_of_power_sum_arithProg_bound R hp_pos hd₀ (C + C₀) (max 1 k₀) hbound
  have hroots : ∀ ω ∈ R, ‖ω‖ ≤ Real.sqrt (p : ℝ) := hdesc.1
  have hall_m : ∀ m ≥ 1, ‖S m‖ ≤ (D : ℝ) * (Real.sqrt (p : ℝ)) ^ m := fun m hm => by
    rw [hL_trace m hm, norm_neg]
    have hms : ∀ T : Multiset ℂ, (∀ ω ∈ T, ‖ω‖ ≤ Real.sqrt (p : ℝ)) →
        ‖(T.map fun ω => ω ^ m).sum‖ ≤ (T.card : ℝ) * (Real.sqrt (p : ℝ)) ^ m := fun T hT => by
      induction T using Multiset.induction with
      | empty => simp
      | cons ω s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        have hω : ‖ω ^ m‖ ≤ (Real.sqrt (p : ℝ)) ^ m := by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hT ω (Multiset.mem_cons_self _ _)) m
        have hs := ih fun u hu => hT u (Multiset.mem_cons_of_mem hu)
        calc ‖ω ^ m + (s.map fun ω => ω ^ m).sum‖
            ≤ ‖ω ^ m‖ + ‖(s.map fun ω => ω ^ m).sum‖ := norm_add_le _ _
          _ ≤ (Real.sqrt (p : ℝ)) ^ m + (s.card : ℝ) * (Real.sqrt (p : ℝ)) ^ m := add_le_add hω hs
          _ = ((s.card : ℝ) + 1) * (Real.sqrt (p : ℝ)) ^ m := by ring
    exact (hms R hroots).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR_card) (pow_nonneg (Real.sqrt_nonneg _) m))
  refine ⟨hroots, hall_m, ?_⟩
  simpa only [pow_one] using hall_m 1 le_rfl

end Section1BombieriCore

section Section1BHelpers

open scoped Classical

variable {p : ℕ} {F : Type*} [Field F]

/-- Characteristic-`p` power series Frobenius identity:
`coeff n (f ^ p) = if p ∣ n then (coeff (n / p) f) ^ p else 0`! -/
lemma powerSeries_coeff_pow_char [hp : Fact p.Prime] [CharP F p] (f : PowerSeries F) (n : ℕ) :
    PowerSeries.coeff n (f ^ p) = if p ∣ n then (PowerSeries.coeff (n / p) f) ^ p else 0 := by
  have hcharPS : CharP (PowerSeries F) p :=
    charP_of_injective_algebraMap (PowerSeries.C : F →+* PowerSeries F).injective p
  let q : PowerSeries F :=
    ∑ k ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k
  have hq_coeff : ∀ m < n + 1, PowerSeries.coeff m q = PowerSeries.coeff m f := fun m hm => by
    dsimp only [q]
    rw [map_sum]
    rw [Finset.sum_eq_single m]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro k _ hkm
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (Ne.symm hkm), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
  have hdvd : PowerSeries.X ^ (n + 1) ∣ f - q := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm; rw [map_sub, hq_coeff m hm, sub_self]
  rcases hdvd with ⟨h, hh⟩
  have hf_eq : f = q + PowerSeries.X ^ (n + 1) * h := by linear_combination hh
  have hfp : f ^ p = q ^ p + PowerSeries.X ^ ((n + 1) * p) * h ^ p := by
    rw [hf_eq, add_pow_char, mul_pow, ← pow_mul]
  have htail0 : PowerSeries.coeff n (PowerSeries.X ^ ((n + 1) * p) * h ^ p) = 0 := by
    have hd : PowerSeries.X ^ ((n + 1) * p) ∣ PowerSeries.X ^ ((n + 1) * p) * h ^ p := dvd_mul_right _ _
    exact (PowerSeries.X_pow_dvd_iff.mp hd) n (by nlinarith [hp.out.pos])
  rw [hfp, map_add, htail0, add_zero]
  have hsum_pow : ∀ (s : Finset ℕ) (g : ℕ → PowerSeries F),
      (∑ k ∈ s, g k) ^ p = ∑ k ∈ s, (g k) ^ p := fun s g => by
    induction s using Finset.induction with
    | empty => simp [zero_pow hp.out.ne_zero]
    | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_pow_char, ih]
  have hqp : q ^ p = ∑ k ∈ Finset.range (n + 1),
      PowerSeries.C ((PowerSeries.coeff k f) ^ p) * PowerSeries.X ^ (k * p) := by
    dsimp only [q]
    rw [hsum_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, ← pow_mul]
  rw [hqp, map_sum]
  by_cases hdiv : p ∣ n
  · rw [ite_eq_left hdiv]
    have hlt : n / p < n + 1 := Nat.lt_succ_of_le (Nat.div_le_self n p)
    have hmul : (n / p) * p = n := Nat.div_mul_cancel hdiv
    rw [Finset.sum_eq_single (n / p)]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hmul, ite_eq_left rfl, mul_one]
    · intro k _ hkne
      have hne : n ≠ k * p := fun e => hkne (by rw [← hmul] at e; exact Nat.eq_of_mul_eq_mul_right hp.out.pos e.symm)
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  · rw [ite_eq_right hdiv]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : n ≠ k * p := fun e => hdiv ⟨k, by linarith⟩
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero]

/-- Universal 1-line Artin–Schreier power-series lift `t(u) ∈ F[[u]]` solving `t^p - t = Γ`
with `t(0) = t₀` whenever `t₀^p - t₀ = Γ(0)`! -/
private noncomputable def psASCoeff (p : ℕ) (hp : 2 ≤ p) (Γ : PowerSeries F) (t₀ : F) : ℕ → F
  | 0 => t₀
  | n + 1 =>
    (if p ∣ n + 1 then (psASCoeff p hp Γ t₀ ((n + 1) / p)) ^ p else 0) - PowerSeries.coeff (n + 1) Γ
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) (by omega)

lemma exists_powerSeries_artinSchreier_root [hp : Fact p.Prime] [CharP F p]
    (Γ : PowerSeries F) (t₀ : F) (ht₀ : t₀ ^ p - t₀ = PowerSeries.constantCoeff Γ) :
    ∃ T : PowerSeries F, PowerSeries.constantCoeff T = t₀ ∧ T ^ p - T = Γ := by
  have hp2 : 2 ≤ p := hp.out.two_le
  let T : PowerSeries F := PowerSeries.mk (psASCoeff p hp2 Γ t₀)
  refine ⟨T, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, psASCoeff]
  · apply PowerSeries.ext
    intro n
    rw [map_sub, powerSeries_coeff_pow_char]
    cases n with
    | zero =>
      have h0 : p ∣ 0 := dvd_zero p
      rw [ite_eq_left h0, Nat.zero_div, PowerSeries.coeff_mk, psASCoeff,
        PowerSeries.coeff_zero_eq_constantCoeff, ht₀]
    | succ m =>
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, psASCoeff]
      split_ifs <;> ring


end Section1BHelpers

section Section1CHilbert90

open scoped Classical

/-- Frobenius fixed-field characterization over any `ZMod p`-algebra field `K`:
`x ^ p = x ↔ ∃ c : ZMod p, algebraMap (ZMod p) K c = x`. -/
theorem frob_fix_iff_mem_zmod {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] (x : K) :
    x ^ p = x ↔ ∃ c : ZMod p, algebraMap (ZMod p) K c = x := by
  constructor
  · intro hxp
    let P : K[X] := X ^ p - X
    have hP_deg : P.natDegree = p := by
      have hlt : (X : K[X]).degree < (X ^ p : K[X]).degree := by
        rw [degree_X, degree_X_pow]; exact WithBot.coe_lt_coe.mpr hp.out.one_lt
      exact natDegree_eq_of_degree_eq_some
        (by dsimp only [P]; rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt (by rwa [degree_neg]),
          degree_X_pow])
    have hP_ne0 : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hP_deg; have := hp.out.pos; omega
    let img : Finset K := Finset.univ.image (algebraMap (ZMod p) K)
    have himg_card : img.card = p := by
      rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective,
        Finset.card_univ, ZMod.card]
    have himg_sub : img ⊆ P.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hP_ne0, IsRoot]
      dsimp only [P]; rw [eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
    have hrt_le : P.roots.toFinset.card ≤ p :=
      (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hP_deg.le)
    have heq_sets : img = P.roots.toFinset := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hx_rt : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hP_ne0, IsRoot]
      dsimp only [P]; rw [eval_sub, eval_pow, eval_X, hxp, sub_self]
    rw [← heq_sets] at hx_rt
    rcases Finset.mem_image.mp hx_rt with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩; rw [← map_pow, ZMod.pow_card]

/-- Frobenius trace `Tr_{K / 𝔽_p} : K → ZMod p` for any finite extension `K / ZMod p` of cardinality `p^m`. -/
noncomputable def fieldFrobTrace {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (m : ℕ) (x : K) : ZMod p :=
  if h : ∃ c : ZMod p, algebraMap (ZMod p) K c = ∑ i ∈ Finset.range m, x ^ (p ^ i)
  then Classical.choose h else 0

lemma algebraMap_fieldFrobTrace {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) (x : K) :
    algebraMap (ZMod p) K (fieldFrobTrace m x) = ∑ i ∈ Finset.range m, x ^ (p ^ i) := by
  have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hex : ∃ c : ZMod p, algebraMap (ZMod p) K c = ∑ i ∈ Finset.range m, x ^ (p ^ i) := by
    rw [← frob_fix_iff_mem_zmod]
    have hsum_pow : ∀ (s : Finset ℕ) (f : ℕ → K), (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := fun s f => by
      induction s using Finset.induction with
      | empty => simp [zero_pow hp.out.ne_zero]
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
    rw [hsum_pow]
    have hshift : ∑ i ∈ Finset.range m, (x ^ (p ^ i)) ^ p = ∑ i ∈ Finset.range m, x ^ (p ^ (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_succ]
    rw [hshift]
    have hm1 : m = (m - 1) + 1 := by omega
    have hcard_pow : x ^ (p ^ m) = x := by rw [← hcard, FiniteField.pow_card]
    conv_rhs => rw [hm1, Finset.sum_range_succ']
    conv_lhs => rw [hm1, Finset.sum_range_succ]
    rw [← hm1, hcard_pow, pow_zero, pow_one, add_comm]
  unfold fieldFrobTrace
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

lemma fieldFrobTrace_add {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) (x y : K) :
    fieldFrobTrace (p := p) m (x + y) = fieldFrobTrace (p := p) m x + fieldFrobTrace (p := p) m y := by
  have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  apply (algebraMap (ZMod p) K).injective
  rw [map_add, algebraMap_fieldFrobTrace hm hcard, algebraMap_fieldFrobTrace hm hcard,
    algebraMap_fieldFrobTrace hm hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => add_pow_char_pow x y p i

lemma fieldFrobTrace_sub {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) (x y : K) :
    fieldFrobTrace (p := p) m (x - y) = fieldFrobTrace (p := p) m x - fieldFrobTrace (p := p) m y := by
  have h := fieldFrobTrace_add hm hcard (x - y) y
  rw [sub_add_cancel] at h; linear_combination -h

lemma fieldFrobTrace_zmod_mul {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) (c : ZMod p) (x : K) :
    fieldFrobTrace (p := p) m (algebraMap (ZMod p) K c * x) = c * fieldFrobTrace (p := p) m x := by
  have hcp : ∀ i : ℕ, c ^ (p ^ i) = c := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  apply (algebraMap (ZMod p) K).injective
  rw [map_mul, algebraMap_fieldFrobTrace hm hcard, algebraMap_fieldFrobTrace hm hcard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, ← map_pow, hcp i]

lemma fieldFrobTrace_one {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    fieldFrobTrace (p := p) (K := ZMod p) 1 x = x := by
  have h := algebraMap_fieldFrobTrace (p := p) (m := 1) (K := ZMod p) le_rfl
    (by rw [ZMod.card, pow_one]) x
  simpa using h

private lemma addMonoidHom_natCard_range_mul_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : Nat.card f.range * Nat.card f.ker = Nat.card A := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have h2 : Nat.card (A ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [← h2, ← h1]

/-- `[ADVANCE]` **All-`m` Additive Hilbert 90 (Including `p ∣ m`!):**
For EVERY prime `p`, EVERY `m ≥ 1` (**no `p ∤ m` hypothesis!**), and EVERY finite extension
`K / ZMod p` of cardinality `p ^ m`:
1. `fieldFrobTrace m : K → ZMod p` is **SURJECTIVE** (in particular `∃ θ : K, fieldFrobTrace m θ = 1`),
2. `∀ z : K, (∃ t : K, t ^ p - t = z) ↔ fieldFrobTrace m z = 0`, AND
3. **Exact Fiber Count:** `#{t : K | t ^ p - t = z} = if fieldFrobTrace m z = 0 then p else 0`! -/
theorem additive_hilbert90_all_m {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) :
    (∃ θ : K, fieldFrobTrace (p := p) m θ = 1) ∧
    (∀ z : K, (Finset.univ.filter fun t : K => t ^ p - t = z).card =
      if fieldFrobTrace (p := p) m z = 0 then p else 0) := by
  have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  let TrPoly : K[X] := ∑ i ∈ Finset.range m, X ^ (p ^ i)
  have hTrPoly_deg : TrPoly.degree = ((p ^ (m - 1) : ℕ) : WithBot ℕ) := by
    have hm1 : m = (m - 1) + 1 := by omega
    dsimp only [TrPoly]
    rw [hm1, Finset.sum_range_succ, ← hm1]
    have hlt : (∑ i ∈ Finset.range (m - 1), (X ^ (p ^ i) : K[X])).degree <
        (X ^ (p ^ (m - 1)) : K[X]).degree := by
      rw [degree_X_pow]
      have hsub : ∀ s : Finset ℕ, (∀ i ∈ s, i < m - 1) →
          (∑ i ∈ s, (X ^ (p ^ i) : K[X])).degree < ((p ^ (m - 1) : ℕ) : WithBot ℕ) := fun s hs => by
        induction s using Finset.induction with
        | empty => rw [Finset.sum_empty, degree_zero]; exact WithBot.bot_lt_coe _
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          refine (degree_add_le _ _).trans_lt (max_lt ?_ (ih fun x hx => hs x (Finset.mem_insert_of_mem hx)))
          rw [degree_X_pow]
          exact WithBot.coe_lt_coe.mpr (Nat.pow_lt_pow_right hp.out.one_lt (hs a (Finset.mem_insert_self a t)))
      exact hsub _ fun i hi => Finset.mem_range.mp hi
    rw [degree_add_eq_right_of_degree_lt hlt, degree_X_pow]
  have hTrPoly_ne0 : TrPoly ≠ 0 := fun h0 => by
    rw [h0, degree_zero] at hTrPoly_deg; exact WithBot.bot_ne_coe hTrPoly_deg
  have hex_nz : ∃ x₀ : K, fieldFrobTrace (p := p) m x₀ ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have hall_rt : ∀ x : K, x ∈ TrPoly.roots.toFinset := fun x => by
      rw [Multiset.mem_toFinset, mem_roots hTrPoly_ne0, IsRoot]
      dsimp only [TrPoly]
      have hsum_ev : (∑ i ∈ Finset.range m, (X ^ (p ^ i) : K[X])).eval x =
          ∑ i ∈ Finset.range m, (X ^ (p ^ i) : K[X]).eval x := by
        change Polynomial.evalRingHom x (∑ i ∈ Finset.range m, _) = _
        rw [map_sum]; rfl
      rw [hsum_ev]
      have hev : ∑ i ∈ Finset.range m, (X ^ (p ^ i) : K[X]).eval x =
          algebraMap (ZMod p) K (fieldFrobTrace (p := p) m x) := by
        rw [algebraMap_fieldFrobTrace hm hcard x]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [hev, hnot x, map_zero]
    have hcard_le : Fintype.card K ≤ TrPoly.natDegree := by
      have hsub : (Finset.univ : Finset K) ⊆ TrPoly.roots.toFinset := fun x _ => hall_rt x
      exact (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (card_roots' TrPoly))
    have hnat : TrPoly.natDegree = p ^ (m - 1) := by
      rw [degree_eq_natDegree hTrPoly_ne0] at hTrPoly_deg; exact WithBot.coe_injective hTrPoly_deg
    rw [hcard, hnat] at hcard_le
    have hlt : p ^ (m - 1) < p ^ m := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    omega
  obtain ⟨x₀, hx₀⟩ := hex_nz
  let θ : K := algebraMap (ZMod p) K (fieldFrobTrace (p := p) m x₀)⁻¹ * x₀
  have hθ : fieldFrobTrace (p := p) m θ = 1 := by
    dsimp only [θ]
    rw [fieldFrobTrace_zmod_mul hm hcard, inv_mul_cancel₀ hx₀]
  let wp : K →+ K :=
    { toFun := fun t => t ^ p - t
      map_zero' := by simp [zero_pow hp.out.ne_zero]
      map_add' := fun x y => by rw [add_pow_char]; ring }
  let Tr : K →+ ZMod p :=
    { toFun := fieldFrobTrace (p := p) m
      map_zero' := by
        apply (algebraMap (ZMod p) K).injective
        rw [map_zero, algebraMap_fieldFrobTrace hm hcard]
        refine Finset.sum_eq_zero fun i _ => zero_pow (pow_ne_zero i hp.out.ne_zero)
      map_add' := fieldFrobTrace_add hm hcard }
  have hker_wp : Nat.card wp.ker = p := by
    have hker_eq : (wp.ker : Set K) = Set.range (algebraMap (ZMod p) K) := by
      ext t; simp only [SetLike.mem_coe, Set.mem_range]
      change t ^ p - t = 0 ↔ _
      rw [sub_eq_zero, frob_fix_iff_mem_zmod]
    have hbij : Function.Bijective (fun c : ZMod p => (⟨algebraMap (ZMod p) K c, by
        rw [AddMonoidHom.mem_ker]; change (algebraMap (ZMod p) K c) ^ p - algebraMap (ZMod p) K c = 0
        rw [← map_pow, ZMod.pow_card, sub_self]⟩ : wp.ker)) := by
      refine ⟨fun c₁ c₂ h => (algebraMap (ZMod p) K).injective (congrArg Subtype.val h), fun ⟨t, ht⟩ => ?_⟩
      have ht' : t ∈ Set.range (algebraMap (ZMod p) K) := by rw [← hker_eq]; exact ht
      rcases ht' with ⟨c, rfl⟩; exact ⟨c, rfl⟩
    rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hbij, ZMod.card]
  have hTr_surj : Tr.range = ⊤ := by
    rw [eq_top_iff]
    intro c _
    exact ⟨algebraMap (ZMod p) K c * θ, by
      change fieldFrobTrace (p := p) m (algebraMap (ZMod p) K c * θ) = c
      rw [fieldFrobTrace_zmod_mul hm hcard, hθ, mul_one]⟩
  have hTr_range_card : Nat.card Tr.range = p := by
    rw [hTr_surj, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hwp_le_ker : wp.range ≤ Tr.ker := by
    rintro _ ⟨t, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply (algebraMap (ZMod p) K).injective
    rw [map_zero]
    change algebraMap (ZMod p) K (fieldFrobTrace (p := p) m (t ^ p - t)) = 0
    rw [algebraMap_fieldFrobTrace hm hcard]
    have htele : ∀ r : ℕ, ∑ i ∈ Finset.range r, (t ^ p - t) ^ (p ^ i) = t ^ (p ^ r) - t := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih, sub_pow_char_pow, ← pow_mul, ← pow_succ']
        ring
    rw [htele m, ← hcard, FiniteField.pow_card, sub_self]
  have hwp_range_eq : wp.range = Tr.ker := by
    have h1 := addMonoidHom_natCard_range_mul_ker wp
    have h2 := addMonoidHom_natCard_range_mul_ker Tr
    have hmul : p * Nat.card wp.range = p * Nat.card Tr.ker := by
      calc p * Nat.card wp.range = Nat.card wp.range * Nat.card wp.ker := by rw [hker_wp, mul_comm]
        _ = Nat.card Tr.range * Nat.card Tr.ker := h1.trans h2.symm
        _ = p * Nat.card Tr.ker := by rw [hTr_range_card]
    have hcard_eq := Nat.eq_of_mul_eq_mul_left hp.out.pos hmul
    exact AddSubgroup.eq_of_le_of_card_ge hwp_le_ker hcard_eq.ge
  refine ⟨⟨θ, hθ⟩, fun z => ?_⟩
  by_cases hz : fieldFrobTrace (p := p) m z = 0
  · rw [ite_eq_left hz]
    have hmem : z ∈ wp.range := by rw [hwp_range_eq]; exact hz
    rcases hmem with ⟨t₀, ht₀⟩
    have hfib : (Finset.univ.filter fun t : K => t ^ p - t = z) =
        Finset.univ.image (fun k : wp.ker => t₀ + (k : K)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ht
        have hdiff : t - t₀ ∈ wp.ker := by
          rw [AddMonoidHom.mem_ker]; change wp (t - t₀) = 0
          rw [map_sub]; exact sub_eq_zero.mpr (ht.trans ht₀.symm)
        exact ⟨⟨t - t₀, hdiff⟩, add_sub_cancel t₀ t⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩
        change wp (t₀ + k) = z
        rw [map_add, ht₀, AddMonoidHom.mem_ker.mp hk, add_zero]
    rw [hfib, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (add_left_cancel h)),
      Finset.card_univ, ← Nat.card_eq_fintype_card, hker_wp]
  · rw [ite_eq_right hz]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ ht
    have hmem : z ∈ wp.range := ⟨t, ht⟩
    rw [hwp_range_eq] at hmem
    exact hz hmem


end Section1CHilbert90

/-! ## Section 3: Elementary `A / (f)` Matrix-Trace Theorem (ZERO Differentials, ZERO Residue Theorem!) -/

section Section3QuotientTrace

open scoped Classical

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

/-- Generic short-exact-sequence trace additivity over any field `K`:
if `0 → U --i--> V --p--> W → 0` is exact with finite-dimensional `U, W` and linear endomorphisms
`TU, TV, TW` intertwined by `i, p`, then `trace K V TV = trace K U TU + trace K W TW`! -/
theorem linearMap_trace_exact_seq
    {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (i : U →ₗ[K] V) (p : V →ₗ[K] W)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    (TU : U →ₗ[K] U) (TV : V →ₗ[K] V) (TW : W →ₗ[K] W)
    (hcomm_i : TV ∘ₗ i = i ∘ₗ TU) (hcomm_p : TW ∘ₗ p = p ∘ₗ TV) :
    LinearMap.trace K V TV = LinearMap.trace K U TU + LinearMap.trace K W TW := by
  let bU := Module.finBasis K U
  let bW := Module.finBasis K W
  -- Choose a section `s_vec : Fin (finrank K W) → V` lifting `bW`:
  choose s_vec hs_vec using fun j : Fin (Module.finrank K W) => hp (bW j)
  let v : Fin (Module.finrank K U) ⊕ Fin (Module.finrank K W) → V :=
    Sum.elim (fun a => i (bU a)) s_vec
  have hv_li : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hp_sum : ∑ b : Fin (Module.finrank K W), c (Sum.inr b) • bW b = 0 := by
      have hp0 := congrArg p hc
      rw [map_zero, map_sum, Fintype.sum_sum_type] at hp0
      have hleft : ∑ a : Fin (Module.finrank K U), p (c (Sum.inl a) • v (Sum.inl a)) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [map_smul]
        have hmem : i (bU a) ∈ LinearMap.ker p := by rw [← hex]; exact ⟨bU a, rfl⟩
        rw [show v (Sum.inl a) = i (bU a) from rfl, LinearMap.mem_ker.mp hmem, smul_zero]
      rw [hleft, zero_add] at hp0
      rw [← hp0]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul]; change _ = c (Sum.inr b) • p (s_vec b); rw [hs_vec b]
    have hc_inr : ∀ b, c (Sum.inr b) = 0 := Fintype.linearIndependent_iff.mp bW.linearIndependent _ hp_sum
    have hc_inl_sum : i (∑ a : Fin (Module.finrank K U), c (Sum.inl a) • bU a) = 0 := by
      rw [Fintype.sum_sum_type] at hc
      have hright : ∑ b : Fin (Module.finrank K W), c (Sum.inr b) • v (Sum.inr b) = 0 :=
        Finset.sum_eq_zero fun b _ => by rw [hc_inr b, zero_smul]
      rw [hright, add_zero] at hc
      rw [map_sum]; simpa [v] using hc
    have hu0 : ∑ a : Fin (Module.finrank K U), c (Sum.inl a) • bU a = 0 := hi (hc_inl_sum.trans (map_zero i).symm)
    have hc_inl : ∀ a, c (Sum.inl a) = 0 := Fintype.linearIndependent_iff.mp bU.linearIndependent _ hu0
    rintro (a | b)
    · exact hc_inl a
    · exact hc_inr b
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    let w_part : V := ∑ b : Fin (Module.finrank K W), (bW.repr (p x) b) • s_vec b
    have hp_diff : p (x - w_part) = 0 := by
      rw [map_sub, map_sum]
      have hpw : ∑ b : Fin (Module.finrank K W), p ((bW.repr (p x) b) • s_vec b) = p x := by
        calc _ = ∑ b : Fin (Module.finrank K W), (bW.repr (p x) b) • bW b :=
              Finset.sum_congr rfl fun b _ => by rw [map_smul, hs_vec b]
          _ = p x := bW.sum_repr (p x)
      rw [hpw, sub_self]
    have hmem : x - w_part ∈ LinearMap.range i := by rw [hex]; exact LinearMap.mem_ker.mpr hp_diff
    rcases hmem with ⟨u, hu⟩
    have hx_eq : x = (∑ a : Fin (Module.finrank K U), (bU.repr u a) • v (Sum.inl a)) +
        (∑ b : Fin (Module.finrank K W), (bW.repr (p x) b) • v (Sum.inr b)) := by
      have hu' : x - w_part = ∑ a : Fin (Module.finrank K U), (bU.repr u a) • v (Sum.inl a) := by
        rw [← hu]
        conv_lhs => rw [← bU.sum_repr u]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl
      calc x = (x - w_part) + w_part := by abel
        _ = _ := by rw [hu']; rfl
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩))
      (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩))
  let bV : Module.Basis (Fin (Module.finrank K U) ⊕ Fin (Module.finrank K W)) K V :=
    Module.Basis.mk hv_li hv_span
  have hbV_inl : ∀ a, bV (Sum.inl a) = i (bU a) := fun a => by simp [bV, v]
  have hbV_inr : ∀ b, bV (Sum.inr b) = s_vec b := fun b => by simp [bV, v]
  rw [LinearMap.trace_eq_matrix_trace K bV, LinearMap.trace_eq_matrix_trace K bU,
    LinearMap.trace_eq_matrix_trace K bW]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : TV (bV (Sum.inl a)) = ∑ a' : Fin (Module.finrank K U), (bU.repr (TU (bU a)) a') • bV (Sum.inl a') := by
      rw [hbV_inl]
      have hc := LinearMap.congr_fun hcomm_i (bU a)
      simp only [LinearMap.comp_apply] at hc
      rw [hc]
      conv_lhs => rw [← bU.sum_repr (TU (bU a))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a' _ => by rw [map_smul, hbV_inl]
    rw [h1, map_sum, finsupp_sum_apply]
    rw [Finset.sum_eq_single a]
    · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro a' _ ha'
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply,
        ite_eq_right (fun h => ha' (Sum.inl.inj h)), smul_eq_mul, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ a) hnot
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hproj : p (TV (bV (Sum.inr b))) = ∑ b' : Fin (Module.finrank K W),
        (bV.repr (TV (bV (Sum.inr b))) (Sum.inr b')) • bW b' := by
      conv_lhs => rw [← bV.sum_repr (TV (bV (Sum.inr b)))]
      rw [map_sum, Fintype.sum_sum_type]
      have hleft : ∑ a' : Fin (Module.finrank K U), p (bV.repr (TV (bV (Sum.inr b))) (Sum.inl a') • bV (Sum.inl a')) = 0 := by
        refine Finset.sum_eq_zero fun a' _ => ?_
        rw [map_smul, hbV_inl]
        have hmem : i (bU a') ∈ LinearMap.ker p := by rw [← hex]; exact ⟨bU a', rfl⟩
        rw [LinearMap.mem_ker.mp hmem, smul_zero]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun b' _ => by rw [map_smul, hbV_inr b', hs_vec b']
    have hTW : p (TV (bV (Sum.inr b))) = TW (bW b) := by
      have hc := LinearMap.congr_fun hcomm_p (bV (Sum.inr b))
      simp only [LinearMap.comp_apply] at hc
      rw [← hc, hbV_inr b, hs_vec b]
    rw [hTW] at hproj
    have hrepr := congrArg (fun w => bW.repr w b) hproj
    rw [map_sum, finsupp_sum_apply] at hrepr
    rw [Finset.sum_eq_single b] at hrepr
    · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_left rfl, smul_eq_mul, mul_one] at hrepr
      exact hrepr.symm
    · intro b' _ hb'
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_right hb', smul_eq_mul, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ b) hnot

namespace EllipticCoordRing

variable {K : Type*} [Field K] {a b : K}

/-- Canonical monic pole-order basis `e_n` of `EllipticCoordRing K 1 a b`:
`e_0 = 1`, `e_1 = 0` (Weierstrass gap), `e_{2m} = x^m`, `e_{2m+3} = x^m y`. -/
noncomputable def eBasis (a b : K) (n : ℕ) : EllipticCoordRing K 1 a b :=
  if n = 1 then 0
  else if n % 2 = 0 then ⟨X ^ (n / 2), 0⟩
  else ⟨0, X ^ ((n - 3) / 2)⟩

/-- Coefficient of `e_n` in `u ∈ EllipticCoordRing K 1 a b` (`0` at the gap `n = 1`). -/
noncomputable def coeffE (u : EllipticCoordRing K 1 a b) (n : ℕ) : K :=
  if n = 1 then 0
  else if n % 2 = 0 then u.fst.coeff (n / 2)
  else u.snd.coeff ((n - 3) / 2)

lemma eBasis_zero : eBasis a b 0 = 1 := by
  unfold eBasis; simp; rfl

lemma eBasis_one : eBasis a b 1 = 0 := by unfold eBasis; simp

lemma eBasis_two : eBasis a b 2 = ⟨X, 0⟩ := by unfold eBasis; simp

lemma eBasis_three : eBasis a b 3 = ⟨0, 1⟩ := by unfold eBasis; simp

lemma eBasis_four : eBasis a b 4 = ⟨X ^ 2, 0⟩ := by unfold eBasis; simp

lemma degInf_eBasis {n : ℕ} (hn : n ≠ 1) :
    (normPoly (eBasis a b n)).degree = (n : ℕ) := by
  unfold eBasis
  rw [ite_eq_right hn]
  split_ifs with hev
  · rw [normPoly_degree_eq_max one_ne_zero]
    have hne : (X ^ (n / 2) : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    simp only [hne, ↓reduceIte, natDegree_X_pow, bot_le, max_eq_left]
    exact_mod_cast (by omega : 2 * (n / 2) = n)
  · rw [normPoly_degree_eq_max one_ne_zero]
    have hne : (X ^ ((n - 3) / 2) : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    simp only [hne, ↓reduceIte, natDegree_X_pow, bot_le, max_eq_right]
    exact_mod_cast (by omega : 2 * ((n - 3) / 2) + 3 = n)

lemma coeffE_zero (n : ℕ) : coeffE (0 : EllipticCoordRing K 1 a b) n = 0 := by
  unfold coeffE; split_ifs <;> rfl

lemma coeffE_add (u v : EllipticCoordRing K 1 a b) (n : ℕ) :
    coeffE (u + v) n = coeffE u n + coeffE v n := by
  unfold coeffE
  split_ifs
  · ring
  · exact coeff_add u.fst v.fst _
  · exact coeff_add u.snd v.snd _

lemma coeffE_sub (u v : EllipticCoordRing K 1 a b) (n : ℕ) :
    coeffE (u - v) n = coeffE u n - coeffE v n := by
  unfold coeffE
  split_ifs
  · ring
  · exact coeff_sub u.fst v.fst _
  · exact coeff_sub u.snd v.snd _

lemma coeffE_neg (u : EllipticCoordRing K 1 a b) (n : ℕ) :
    coeffE (-u) n = -coeffE u n := by
  unfold coeffE
  split_ifs
  · ring
  · exact coeff_neg u.fst _
  · exact coeff_neg u.snd _

lemma coeffE_smul (c : K) (u : EllipticCoordRing K 1 a b) (n : ℕ) :
    coeffE (c • u) n = c * coeffE u n := by
  unfold coeffE
  split_ifs
  · ring
  · exact coeff_C_mul u.fst
  · exact coeff_C_mul u.snd

lemma coeffE_sum {ι : Type*} (s : Finset ι) (f : ι → EllipticCoordRing K 1 a b) (n : ℕ) :
    coeffE (∑ i ∈ s, f i) n = ∑ i ∈ s, coeffE (f i) n := by
  induction s using Finset.induction with
  | empty => simp [coeffE_zero]
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, coeffE_add, ih]

lemma coeffE_eBasis (m n : ℕ) :
    coeffE (eBasis a b m) n = if n ≠ 1 ∧ m = n then 1 else 0 := by
  by_cases hm1 : m = 1
  · subst m; rw [eBasis_one, coeffE_zero, ite_eq_right (by omega)]
  · unfold coeffE eBasis
    by_cases hn1 : n = 1
    · simp [hn1]
    · rw [ite_eq_right hn1, ite_eq_right hm1]
      by_cases hmev : m % 2 = 0 <;> by_cases hnev : n % 2 = 0
      · simp only [hmev, hnev, ↓reduceIte, hn1, ne_eq, not_false_eq_true, true_and, coeff_X_pow]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl
      · simp only [hmev, hnev, ↓reduceIte, hn1, ne_eq, not_false_eq_true, true_and, coeff_zero]
        exact (ite_eq_right (by omega : m ≠ n)).symm
      · simp only [hmev, hnev, ↓reduceIte, hn1, ne_eq, not_false_eq_true, true_and, coeff_zero]
        exact (ite_eq_right (by omega : m ≠ n)).symm
      · simp only [hmev, hnev, ↓reduceIte, hn1, ne_eq, not_false_eq_true, true_and, coeff_X_pow]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl

lemma coeffE_eq_zero_of_degInf_lt {u : EllipticCoordRing K 1 a b} {n : ℕ}
    (h : (normPoly u).degree < (n : ℕ)) : coeffE u n = 0 := by
  rw [normPoly_degree_eq_max one_ne_zero u] at h
  unfold coeffE
  split_ifs with hn1 hnev
  · rfl
  · by_cases hf : u.fst = 0
    · rw [hf, coeff_zero]
    · have h1 := lt_of_le_of_lt (le_max_left _ _) h
      rw [ite_eq_right (fun e => absurd e hf)] at h1
      have hlt : 2 * u.fst.natDegree < n := WithBot.coe_lt_coe.mp h1
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · by_cases hg : u.snd = 0
    · rw [hg, coeff_zero]
    · have h2 := lt_of_le_of_lt (le_max_right _ _) h
      rw [ite_eq_right (fun e => absurd e hg)] at h2
      have hlt : 2 * u.snd.natDegree + 3 < n := WithBot.coe_lt_coe.mp h2
      exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma coeffE_eq_zero_of_degInf_le_lt {u : EllipticCoordRing K 1 a b} {D n : ℕ}
    (h : (normPoly u).degree ≤ (D : ℕ)) (hn : D < n) : coeffE u n = 0 :=
  coeffE_eq_zero_of_degInf_lt (h.trans_lt (WithBot.coe_lt_coe.mpr hn))

lemma ext_coeffE {u v : EllipticCoordRing K 1 a b}
    (h : ∀ n : ℕ, coeffE u n = coeffE v n) : u = v := by
  apply EllipticCoordRing.ext
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
    have h2m := h (2 * m)
    unfold coeffE at h2m
    have hne1 : 2 * m ≠ 1 := by omega
    have hev : (2 * m) % 2 = 0 := by omega
    rw [ite_eq_right hne1, ite_eq_left hev, ite_eq_right hne1, ite_eq_left hev] at h2m
    simpa [Nat.mul_div_cancel_left m (by decide : 0 < 2)] using h2m
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
    have h2m3 := h (2 * m + 3)
    unfold coeffE at h2m3
    have hne1 : 2 * m + 3 ≠ 1 := by omega
    have hodd : ¬ (2 * m + 3) % 2 = 0 := by omega
    rw [ite_eq_right hne1, ite_eq_right hodd, ite_eq_right hne1, ite_eq_right hodd] at h2m3
    simpa [show (2 * m + 3 - 3) / 2 = m by omega] using h2m3

lemma eq_sum_coeffE_of_degInf_le {u : EllipticCoordRing K 1 a b} {M : ℕ}
    (h : (normPoly u).degree ≤ (M : ℕ)) :
    u = ∑ n ∈ (Finset.range (M + 1)).erase 1, coeffE u n • eBasis a b n := by
  apply ext_coeffE; intro k
  rw [coeffE_sum]
  simp_rw [coeffE_smul, coeffE_eBasis]
  by_cases hk1 : k = 1
  · subst hk1
    simp [coeffE]
  · by_cases hkM : k ≤ M
    · rw [Finset.sum_eq_single k]
      · simp [hk1]
      · intro n _ hnk; simp [hnk]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hk1, Finset.mem_range.mpr (by omega)⟩) hnot
    · rw [coeffE_eq_zero_of_degInf_le_lt h (by omega)]
      refine (Finset.sum_eq_zero fun n hn => ?_).symm
      have hnM : n ≤ M := by have := Finset.mem_range.mp (Finset.mem_erase.mp hn).2; omega
      simp [show n ≠ k by omega]

lemma degInf_le_of_coeffE_zero {u : EllipticCoordRing K 1 a b} {M : ℕ}
    (h : ∀ n, M < n → coeffE u n = 0) : (normPoly u).degree ≤ (M : ℕ) := by
  rw [normPoly_degree_eq_max one_ne_zero u]
  refine max_le ?_ ?_
  · by_cases hf : u.fst = 0
    · rw [ite_eq_left hf]; exact bot_le
    · rw [ite_eq_right (fun e => absurd e hf)]
      have hne : u.fst.coeff u.fst.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hf
      have hle : 2 * u.fst.natDegree ≤ M := by
        by_contra hgt; push Not at hgt
        have h0 := h (2 * u.fst.natDegree) hgt
        unfold coeffE at h0
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h0
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h0
        exact hne h0
      exact WithBot.coe_le_coe.mpr hle
  · by_cases hg : u.snd = 0
    · rw [ite_eq_left hg]; exact bot_le
    · rw [ite_eq_right (fun e => absurd e hg)]
      have hne : u.snd.coeff u.snd.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hg
      have hle : 2 * u.snd.natDegree + 3 ≤ M := by
        by_contra hgt; push Not at hgt
        have h0 := h (2 * u.snd.natDegree + 3) hgt
        unfold coeffE at h0
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show (2 * u.snd.natDegree + 3 - 3) / 2 = u.snd.natDegree by omega] at h0
        exact hne h0
      exact WithBot.coe_le_coe.mpr hle

lemma leadCoeffE_ne_zero {u : EllipticCoordRing K 1 a b} {D : ℕ}
    (hdeg : (normPoly u).degree = (D : ℕ)) : coeffE u D ≠ 0 := by
  have hne1 : D ≠ 1 := fun h1 => degInf_ne_one one_ne_zero u (h1 ▸ hdeg)
  rw [normPoly_degree_eq_max one_ne_zero u] at hdeg
  unfold coeffE; rw [ite_eq_right hne1]
  by_cases hD : D % 2 = 0
  · rw [ite_eq_left hD]
    have hsnd_lt : (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) < (D : ℕ) := by
      by_cases hg : u.snd = 0
      · rw [ite_eq_left hg]; exact WithBot.bot_lt_coe D
      · rw [ite_eq_right (fun e => absurd e hg)]
        have hle := le_max_right (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
          (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ))
        rw [hdeg, ite_eq_right (fun e => absurd e hg)] at hle
        have hnat : 2 * u.snd.natDegree + 3 ≤ D := by exact_mod_cast hle
        exact_mod_cast (by omega : 2 * u.snd.natDegree + 3 < D)
    have hfst_eq : (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ)) = (D : ℕ) := by
      rcases max_choice (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
          (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
      · rwa [h1] at hdeg
      · exfalso; rw [h2] at hdeg; exact hsnd_lt.ne hdeg
    have hf : u.fst ≠ 0 := fun h0 => by rw [ite_eq_left h0] at hfst_eq; exact WithBot.bot_ne_coe hfst_eq
    rw [ite_eq_right (fun e => absurd e hf)] at hfst_eq
    have hnat_eq : 2 * u.fst.natDegree = D := WithBot.coe_injective hfst_eq
    have hnat : u.fst.natDegree = D / 2 := by omega
    rw [← hnat]; exact leadingCoeff_ne_zero.mpr hf
  · rw [ite_eq_right hD]
    have hfst_lt : (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ)) < (D : ℕ) := by
      by_cases hf : u.fst = 0
      · rw [ite_eq_left hf]; exact WithBot.bot_lt_coe D
      · rw [ite_eq_right (fun e => absurd e hf)]
        have hle := le_max_left (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
          (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ))
        rw [hdeg, ite_eq_right (fun e => absurd e hf)] at hle
        have hnat : 2 * u.fst.natDegree ≤ D := by exact_mod_cast hle
        exact_mod_cast (by omega : 2 * u.fst.natDegree < D)
    have hsnd_eq : (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) = (D : ℕ) := by
      rcases max_choice (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
          (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
      · exfalso; rw [h1] at hdeg; exact hfst_lt.ne hdeg
      · rwa [h2] at hdeg
    have hg : u.snd ≠ 0 := fun h0 => by rw [ite_eq_left h0] at hsnd_eq; exact WithBot.bot_ne_coe hsnd_eq
    rw [ite_eq_right (fun e => absurd e hg)] at hsnd_eq
    have hnat_eq : 2 * u.snd.natDegree + 3 = D := WithBot.coe_injective hsnd_eq
    have hnat : u.snd.natDegree = (D - 3) / 2 := by omega
    rw [← hnat]; exact leadingCoeff_ne_zero.mpr hg

/-- Exact coefficient shift under multiplication by `e_2 = x`. -/
lemma coeffE_eBasis2_mul (u : EllipticCoordRing K 1 a b) (m : ℕ) :
    coeffE (eBasis a b 2 * u) m = if 2 ≤ m then coeffE u (m - 2) else 0 := by
  have hmul : eBasis a b 2 * u = ⟨X * u.fst, X * u.snd⟩ := by
    rw [eBasis_two]; apply EllipticCoordRing.ext <;> [change X * u.fst + H 1 a b * 0 * u.snd = _; change X * u.snd + 0 * u.fst = _] <;> ring
  rw [hmul]; unfold coeffE
  by_cases hm2 : 2 ≤ m
  · rw [ite_eq_left hm2, ite_eq_right (by omega : m ≠ 1)]
    by_cases hmev : m % 2 = 0
    · rw [ite_eq_left hmev, ite_eq_right (by omega : m - 2 ≠ 1), ite_eq_left (by omega : (m - 2) % 2 = 0)]
      have hdiv : m / 2 = (m - 2) / 2 + 1 := by omega
      rw [hdiv, coeff_X_mul]
    · rw [ite_eq_right hmev]
      by_cases hm3 : m = 3
      · subst hm3; simp
      · rw [ite_eq_right (by omega : m - 2 ≠ 1), ite_eq_right (by omega : (m - 2) % 2 ≠ 0)]
        have hdiv : (m - 3) / 2 = (m - 2 - 3) / 2 + 1 := by omega
        rw [hdiv, coeff_X_mul]
  · rw [ite_eq_right hm2]
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · simp
    · simp

/-- Exact coefficient shift under multiplication by `e_4 = x^2`. -/
lemma coeffE_eBasis4_mul (u : EllipticCoordRing K 1 a b) (m : ℕ) :
    coeffE (eBasis a b 4 * u) m = if 4 ≤ m then coeffE u (m - 4) else 0 := by
  have h4 : eBasis a b 4 = eBasis a b 2 * eBasis a b 2 := by
    rw [eBasis_four, eBasis_two]
    apply EllipticCoordRing.ext <;> [change X ^ 2 = X * X + H 1 a b * 0 * 0; change (0 : K[X]) = X * 0 + 0 * X] <;> ring
  rw [h4, mul_assoc, coeffE_eBasis2_mul, coeffE_eBasis2_mul]
  split_ifs with h1 h2 h3
  · rw [show m - 2 - 2 = m - 4 by omega]
  · omega
  · omega
  · rfl
  · omega
  · rfl

/-- Exact multiplication formula for `e_3 = y`: for any `u` and any `m`,
`coeffE (e_3 * u) m` equals `coeffE u (m - 3)` (for `m ≥ 3` odd, or `m ≥ 4` even up to `a, b` terms
from `coeffE u (m + 1)` and `coeffE u (m + 3)`!). -/
lemma coeffE_eBasis3_mul (u : EllipticCoordRing K 1 a b) (m : ℕ) :
    coeffE (eBasis a b 3 * u) m =
      if m = 1 then 0
      else if m % 2 = 0 then
        (if 6 ≤ m then coeffE u (m - 3) else 0) +
        (if 2 ≤ m then a * coeffE u (m + 1) else 0) +
        b * coeffE u (m + 3)
      else coeffE u (m - 3) := by
  have hmul : eBasis a b 3 * u = ⟨(X ^ 3 + C a * X + C b) * u.snd, u.fst⟩ := by
    rw [eBasis_three]; apply EllipticCoordRing.ext
    · change 0 * u.fst + H 1 a b * 1 * u.snd = _; unfold H; simp
    · change 0 * u.snd + 1 * u.fst = _; ring
  rw [hmul]; unfold coeffE
  by_cases hm1 : m = 1
  · simp [hm1]
  · rw [ite_eq_right hm1, ite_eq_right hm1]
    by_cases hmev : m % 2 = 0
    · rw [ite_eq_left hmev, ite_eq_left hmev]
      have hrew : ((X ^ 3 + C a * X + C b) * u.snd : K[X]) =
          X ^ 3 * u.snd + C a * (X * u.snd) + C b * u.snd := by ring
      rw [hrew, coeff_add, coeff_add, coeff_X_pow_mul', coeff_C_mul, coeff_C_mul]
      congr 1
      · congr 1
        · by_cases hm6 : 6 ≤ m
          · rw [ite_eq_left (by omega : 3 ≤ m / 2), ite_eq_left hm6,
              ite_eq_right (by omega : m - 3 ≠ 1), ite_eq_right (by omega : (m - 3) % 2 ≠ 0)]
            congr 1; omega
          · rw [ite_eq_right (by omega : ¬ 3 ≤ m / 2), ite_eq_right hm6]
        · by_cases hm2 : 2 ≤ m
          · rw [ite_eq_left hm2, ite_eq_right (by omega : m + 1 ≠ 1), ite_eq_right (by omega : (m + 1) % 2 ≠ 0)]
            have hdiv : m / 2 = (m + 1 - 3) / 2 + 1 := by omega
            rw [hdiv, coeff_X_mul]
          · have hm0 : m = 0 := by omega
            subst hm0; simp
      · rw [ite_eq_right (by omega : m + 3 ≠ 1), ite_eq_right (by omega : (m + 3) % 2 ≠ 0)]
        have hdiv : m / 2 = (m + 3 - 3) / 2 := by omega
        rw [hdiv]
    · rw [ite_eq_right hmev, ite_eq_right hmev, ite_eq_right (by omega : m - 3 ≠ 1),
        ite_eq_left (by omega : (m - 3) % 2 = 0)]

/-- **KEY `y`-SHIFT COLLAPSE:** When `degInf f ≤ D` (`D ≥ 2`) and `m ≥ max D 3`, ALL `a, b` terms
in `coeffE (e_3 * f) m` vanish identically, giving `coeffE (e_3 * f) m = coeffE f (m - 3)`! -/
lemma coeffE_eBasis3_mul_of_ge {f : EllipticCoordRing K 1 a b} {D m : ℕ}
    (hf : (normPoly f).degree ≤ (D : ℕ)) (hmD : D ≤ m) (hm3 : 3 ≤ m) :
    coeffE (eBasis a b 3 * f) m = coeffE f (m - 3) := by
  rw [coeffE_eBasis3_mul, ite_eq_right (by omega : m ≠ 1)]
  by_cases hmev : m % 2 = 0
  · rw [ite_eq_left hmev]
    have h1 : coeffE f (m + 1) = 0 := coeffE_eq_zero_of_degInf_le_lt hf (by omega)
    have h3 : coeffE f (m + 3) = 0 := coeffE_eq_zero_of_degInf_le_lt hf (by omega)
    rw [h1, h3]
    by_cases hm6 : 6 ≤ m
    · rw [ite_eq_left hm6, ite_eq_left (by omega : 2 ≤ m)]; ring
    · have hm4 : m = 4 := by omega
      subst hm4
      rw [ite_eq_right (by decide : ¬ 6 ≤ 4), ite_eq_left (by decide : 2 ≤ 4)]
      simp [coeffE]
  · rw [ite_eq_right hmev]

/-- Monic element `f ∈ A` of exact pole order `degInf f = D ≥ 2`. -/
def IsMonicDeg (f : EllipticCoordRing K 1 a b) (D : ℕ) : Prop :=
  2 ≤ D ∧ (normPoly f).degree = (D : ℕ) ∧ coeffE f D = 1

/-- Index set `I_D = {0, 2, 3, ..., D - 1, D + 1}` of the canonical `K`-basis of `A / (f)`. -/
def basisIdx (D : ℕ) : Finset ℕ :=
  (Finset.range D).erase 1 ∪ {D + 1}

lemma basisIdx_card {D : ℕ} (hD : 2 ≤ D) : (basisIdx D).card = D := by
  unfold basisIdx
  have hdisj : Disjoint ((Finset.range D).erase 1) {D + 1} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_erase, Finset.mem_range]; omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  omega

lemma mem_basisIdx_iff {D k : ℕ} (hD : 2 ≤ D) :
    k ∈ basisIdx D ↔ k ≠ 1 ∧ (k < D ∨ k = D + 1) := by
  unfold basisIdx
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_range, Finset.mem_singleton]
  omega

/-- Canonical `K`-basis `B_D = {e_k mod (f) : k ∈ I_D}` of `A / (f)` for any monic `f` of degree `D ≥ 2`. -/
noncomputable def quotBasis {f : EllipticCoordRing K 1 a b} {D : ℕ} (hf : IsMonicDeg f D) :
    Module.Basis (basisIdx D) K (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f} : Set _)) := by
  let _ : IsDomain (EllipticCoordRing K 1 a b) := isDomain_of_ne_zero one_ne_zero
  let I : Ideal (EllipticCoordRing K 1 a b) := Ideal.span ({f} : Set _)
  let mkQ : EllipticCoordRing K 1 a b →ₗ[K] (EllipticCoordRing K 1 a b ⧸ I) := I.mkQ
  let v : basisIdx D → (EllipticCoordRing K 1 a b ⧸ I) := fun k => mkQ (eBasis a b k.1)
  have hD2 : 2 ≤ D := hf.1
  have hv_li : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : (∑ k : basisIdx D, c k • eBasis a b k.1) ∈ I := by
      have h0 : mkQ (∑ k : basisIdx D, c k • eBasis a b k.1) = 0 := by
        rw [map_sum]; simpa [v] using hc
      exact (Submodule.Quotient.mk_eq_zero I).mp h0
    rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hq_ne
      have hNq_ne : normPoly q ≠ 0 := mt (normPoly_eq_zero_iff one_ne_zero q).mp hq_ne
      set dq := (normPoly q).natDegree
      have hdq : (normPoly q).degree = (dq : ℕ) := degree_eq_natDegree hNq_ne
      have hdq_ne1 : dq ≠ 1 := fun h1 => degInf_ne_one one_ne_zero q (h1 ▸ hdq)
      have hdeg_qf : (normPoly (f * q)).degree = ((D + dq : ℕ) : WithBot ℕ) := by
        rw [normPoly_mul, degree_mul, hf.2.1, hdq]; norm_cast
      have hlead_ne : coeffE (f * q) (D + dq) ≠ 0 := leadCoeffE_ne_zero hdeg_qf
      have hnot_mem : D + dq ∉ basisIdx D := by
        rw [mem_basisIdx_iff hf.1]; omega
      have hcoeff_lhs : coeffE (∑ k : basisIdx D, c k • eBasis a b k.1) (D + dq) = 0 := by
        rw [coeffE_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [coeffE_smul, coeffE_eBasis, ite_eq_right (by intro h; exact hnot_mem (h.2 ▸ k.2)), mul_zero]
      rw [← hq] at hlead_ne
      exact hlead_ne hcoeff_lhs
    rw [hq0, mul_zero] at hq
    intro k
    have hk := congrArg (fun u => coeffE u k.1) hq
    rw [coeffE_sum, coeffE_zero] at hk
    have hk1 : k.1 ≠ 1 := ((mem_basisIdx_iff hf.1).mp k.2).1
    rw [Finset.sum_eq_single k] at hk
    · rw [coeffE_smul, coeffE_eBasis, ite_eq_left ⟨hk1, rfl⟩, mul_one] at hk; exact hk
    · intro j _ hjk
      rw [coeffE_smul, coeffE_eBasis, ite_eq_right (by intro h; exact hjk (Subtype.ext h.2)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    have hind : ∀ n : ℕ, ∀ u : EllipticCoordRing K 1 a b,
        (normPoly u).degree ≤ (n : ℕ) → mkQ u ∈ Submodule.span K (Set.range v) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u hu
        by_cases hu0 : u = 0
        · subst hu0; rw [map_zero]; exact Submodule.zero_mem _
        · have hNu_ne : normPoly u ≠ 0 := mt (normPoly_eq_zero_iff one_ne_zero u).mp hu0
          set d := (normPoly u).natDegree
          have hdu : (normPoly u).degree = (d : ℕ) := degree_eq_natDegree hNu_ne
          have hd_le : d ≤ n := by rw [hdu] at hu; exact WithBot.coe_le_coe.mp hu
          by_cases hd_lt : d < D
          · rw [eq_sum_coeffE_of_degInf_le (M := d) hdu.le, map_sum]
            refine Submodule.sum_mem _ fun k hk => ?_
            have hk_mem : k ∈ basisIdx D := by
              rw [mem_basisIdx_iff hf.1]
              have h1 := Finset.mem_erase.mp hk
              have h2 := Finset.mem_range.mp h1.2
              exact ⟨h1.1, Or.inl (by omega)⟩
            rw [map_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk_mem⟩, rfl⟩)
          · by_cases hd_eq1 : d = D + 1
            · set w := u - coeffE u (D + 1) • eBasis a b (D + 1)
              have hw_deg : (normPoly w).degree ≤ (D : ℕ) := by
                refine degInf_le_of_coeffE_zero fun m hm => ?_
                rw [coeffE_sub, coeffE_smul, coeffE_eBasis]
                by_cases hm1 : m = D + 1
                · subst m; rw [ite_eq_left ⟨by omega, rfl⟩, mul_one, sub_self]
                · rw [ite_eq_right (by intro h; exact hm1 h.2.symm), mul_zero, sub_zero]
                  exact coeffE_eq_zero_of_degInf_le_lt hdu.le (by omega)
              have hw_mem : mkQ w ∈ Submodule.span K (Set.range v) := ih D (by omega) w hw_deg
              have hu_eq : mkQ u = mkQ w + coeffE u (D + 1) • v ⟨D + 1, (mem_basisIdx_iff hf.1).mpr ⟨by omega, Or.inr rfl⟩⟩ := by
                dsimp only [w, v]; rw [map_sub, map_smul]; abel
              rw [hu_eq]
              exact Submodule.add_mem _ hw_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
            · have hdD_ne1 : d - D ≠ 1 := by omega
              have hprod_deg : (normPoly (eBasis a b (d - D) * f)).degree = (d : ℕ) := by
                rw [normPoly_mul, degree_mul, degInf_eBasis hdD_ne1, hf.2.1]
                exact_mod_cast (by omega : d - D + D = d)
              have hlc_ne : coeffE (eBasis a b (d - D) * f) d ≠ 0 := leadCoeffE_ne_zero hprod_deg
              set α : K := coeffE u d / coeffE (eBasis a b (d - D) * f) d
              set w := u - α • (eBasis a b (d - D) * f)
              have hw_deg : (normPoly w).degree ≤ ((d - 1 : ℕ) : WithBot ℕ) := by
                refine degInf_le_of_coeffE_zero fun m hm => ?_
                rw [coeffE_sub, coeffE_smul]
                by_cases hmd : m = d
                · subst m; dsimp only [α]; rw [div_mul_cancel₀ _ hlc_ne, sub_self]
                · have h1 := coeffE_eq_zero_of_degInf_le_lt (D := d) (n := m) hdu.le (by omega)
                  have h2 := coeffE_eq_zero_of_degInf_le_lt (D := d) (n := m) hprod_deg.le (by omega)
                  rw [h1, h2, mul_zero, sub_zero]
              have hw_mem : mkQ w ∈ Submodule.span K (Set.range v) := ih (d - 1) (by omega) w hw_deg
              have hmk_eq : mkQ u = mkQ w := by
                dsimp only [w]; rw [map_sub, map_smul]
                have hmemI : eBasis a b (d - D) * f ∈ I :=
                  Ideal.mem_span_singleton.mpr ⟨eBasis a b (d - D), mul_comm _ _⟩
                have h0 : mkQ (eBasis a b (d - D) * f) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hmemI
                rw [h0, smul_zero, sub_zero]
              rwa [hmk_eq]
    intro x _
    rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
    by_cases hu0 : u = 0
    · subst hu0; change mkQ 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
    · have hNu : normPoly u ≠ 0 := mt (normPoly_eq_zero_iff one_ne_zero u).mp hu0
      exact hind (normPoly u).natDegree u (degree_eq_natDegree hNu).le
  exact Module.Basis.mk hv_li hv_span

lemma quotBasis_apply {f : EllipticCoordRing K 1 a b} {D : ℕ} (hf : IsMonicDeg f D) (k : basisIdx D) :
    quotBasis hf k = Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b k.1) := by
  simp [quotBasis]

/-- Coordinate reading lemma: if `u - q * f = r` where `r` is supported only on `basisIdx D`,
then `(quotBasis hf).repr (mk u) k = coeffE r k` for all `k ∈ basisIdx D`! -/
lemma quotBasis_repr_eq {f : EllipticCoordRing K 1 a b} {D : ℕ} (hf : IsMonicDeg f D)
    {u q r : EllipticCoordRing K 1 a b} (hsub : u - q * f = r)
    (hsupp : ∀ m, m ∉ basisIdx D → coeffE r m = 0) (k : basisIdx D) :
    (quotBasis hf).repr (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) u) k = coeffE r k.1 := by
  have hr_deg : (normPoly r).degree ≤ ((D + 1 : ℕ) : WithBot ℕ) :=
    degInf_le_of_coeffE_zero fun m hm => hsupp m (by rw [mem_basisIdx_iff hf.1]; omega)
  have hr_eq : r = ∑ j : basisIdx D, coeffE r j.1 • eBasis a b j.1 := by
    apply ext_coeffE; intro m
    rw [coeffE_sum]
    simp_rw [coeffE_smul, coeffE_eBasis]
    by_cases hm : m ∈ basisIdx D
    · have hm1 : m ≠ 1 := ((mem_basisIdx_iff hf.1).mp hm).1
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [hm1]
      · intro j _ hjm; simp [show j.1 ≠ m from fun e => hjm (Subtype.ext e)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [hsupp m hm]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      simp [show j.1 ≠ m from fun e => hm (e ▸ j.2)]
  have hmk_eq : Ideal.Quotient.mk (Ideal.span ({f} : Set _)) u =
      ∑ j : basisIdx D, coeffE r j.1 • quotBasis hf j := by
    have hdiff : Ideal.Quotient.mk (Ideal.span ({f} : Set _)) u =
        Ideal.Quotient.mk (Ideal.span ({f} : Set _)) r := by
      rw [← hsub, map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f)),
        mul_zero, sub_zero]
    rw [hdiff]
    conv_lhs => rw [hr_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsm : Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (coeffE r j.1 • eBasis a b j.1) =
        coeffE r j.1 • Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b j.1) :=
      map_smul (Ideal.Quotient.mkₐ K (Ideal.span ({f} : Set _))) (coeffE r j.1) (eBasis a b j.1)
    rw [hsm, quotBasis_apply hf j]
  rw [hmk_eq, map_sum, finsupp_sum_apply]
  rw [Finset.sum_eq_single k]
  · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro j _ hjk
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_right hjk, smul_eq_mul, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

/-- Every nonzero `f ∈ A` yields a finite-dimensional quotient `A / (f)` over `K`. -/
lemma finite_quotient_of_ne_zero {f : EllipticCoordRing K 1 a b} (hf : f ≠ 0) :
    Module.Finite K (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f} : Set _)) := by
  have hNf : normPoly f ≠ 0 := mt (normPoly_eq_zero_iff one_ne_zero f).mp hf
  set D := (normPoly f).natDegree
  have hdeg : (normPoly f).degree = (D : ℕ) := degree_eq_natDegree hNf
  have hD_ne1 : D ≠ 1 := fun h1 => degInf_ne_one one_ne_zero f (h1 ▸ hdeg)
  by_cases hD0 : D = 0
  · set c0 : K := coeffE f 0
    have hlc : c0 ≠ 0 := leadCoeffE_ne_zero (hD0 ▸ hdeg)
    have hf_eq : f = algebraMap K (EllipticCoordRing K 1 a b) c0 := by
      have hsum := eq_sum_coeffE_of_degInf_le (u := f) (M := 0) (hD0 ▸ hdeg).le
      have hset : (Finset.range 1).erase 1 = {0} := by decide
      rw [hset, Finset.sum_singleton, eBasis_zero, Algebra.smul_def, mul_one] at hsum
      exact hsum
    have htop : Ideal.span ({f} : Set _) = ⊤ := by
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
      exact ⟨algebraMap K _ c0⁻¹, by rw [hf_eq, ← map_mul, mul_inv_cancel₀ hlc, map_one]⟩
    have : Subsingleton (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f} : Set _)) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    exact ⟨⟨∅, Submodule.eq_top_iff'.mpr fun x => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩⟩
  · have hD2 : 2 ≤ D := by omega
    have hlc : coeffE f D ≠ 0 := leadCoeffE_ne_zero hdeg
    set f' : EllipticCoordRing K 1 a b := (coeffE f D)⁻¹ • f
    have hspan_eq : Ideal.span ({f} : Set _) = Ideal.span ({f'} : Set _) := by
      apply le_antisymm
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        refine ⟨algebraMap K _ (coeffE f D), ?_⟩
        dsimp only [f']
        rw [mul_comm, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hlc, one_smul]
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        refine ⟨algebraMap K _ (coeffE f D)⁻¹, ?_⟩
        dsimp only [f']
        rw [mul_comm, ← Algebra.smul_def]
    have hf'_mon : IsMonicDeg f' D := by
      refine ⟨hD2, ?_, ?_⟩
      · let _ : IsDomain (EllipticCoordRing K 1 a b) := isDomain_of_ne_zero one_ne_zero
        let B := toBombieriCurveRing (F := K) (c_lead := 1) (a := a) (b := b) one_ne_zero
        change B.degInf ((coeffE f D)⁻¹ • f) = (D : ℕ)
        rw [B.degInf_smul (inv_ne_zero hlc) f]; exact hdeg
      · dsimp only [f']; rw [coeffE_smul, inv_mul_cancel₀ hlc]
    rw [hspan_eq]
    exact Module.Finite.of_basis (quotBasis hf'_mon)

/-- The trace `Tr_K(M_g |_{A / (f)})` of multiplication by `g` on the quotient ring `A / (f)`. -/
noncomputable def quotTrace (f g : EllipticCoordRing K 1 a b) : K :=
  LinearMap.trace K (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f} : Set _))
    (Algebra.lmul K (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f} : Set _))
      (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) g))

lemma quotTrace_add (f g₁ g₂ : EllipticCoordRing K 1 a b) :
    quotTrace f (g₁ + g₂) = quotTrace f g₁ + quotTrace f g₂ := by
  unfold quotTrace; rw [map_add, map_add, map_add]

lemma quotTrace_smul (f : EllipticCoordRing K 1 a b) (c : K) (g : EllipticCoordRing K 1 a b) :
    quotTrace f (c • g) = c * quotTrace f g := by
  unfold quotTrace
  have hmk : Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (c • g) =
      c • Ideal.Quotient.mk (Ideal.span ({f} : Set _)) g :=
    map_smul (Ideal.Quotient.mkₐ K (Ideal.span ({f} : Set _))) c g
  rw [hmk, map_smul, map_smul, smul_eq_mul]

lemma quotTrace_eq_of_span_eq {f₁ f₂ : EllipticCoordRing K 1 a b}
    (h : Ideal.span ({f₁} : Set _) = Ideal.span ({f₂} : Set _)) (g : EllipticCoordRing K 1 a b) :
    quotTrace f₁ g = quotTrace f₂ g := by
  unfold quotTrace
  let e := Ideal.quotientEquivAlgOfEq K h
  have hconj : e.toLinearEquiv.conj
      (Algebra.lmul K _ (Ideal.Quotient.mk (Ideal.span ({f₁} : Set _)) g)) =
      Algebra.lmul K _ (Ideal.Quotient.mk (Ideal.span ({f₂} : Set _)) g) := by
    ext x
    rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
    change e (Ideal.Quotient.mk (Ideal.span ({f₁} : Set _)) g *
        e.symm (Ideal.Quotient.mk (Ideal.span ({f₂} : Set _)) u)) =
      Ideal.Quotient.mk (Ideal.span ({f₂} : Set _)) g * Ideal.Quotient.mk (Ideal.span ({f₂} : Set _)) u
    rw [map_mul, AlgEquiv.apply_symm_apply]; rfl
  rw [← hconj, LinearMap.trace_conj']

lemma quotTrace_of_degInf_zero {f : EllipticCoordRing K 1 a b}
    (h0 : (normPoly f).degree = (0 : ℕ)) (g : EllipticCoordRing K 1 a b) :
    quotTrace f g = 0 := by
  set c0 : K := coeffE f 0
  have hlc : c0 ≠ 0 := leadCoeffE_ne_zero h0
  have hf_eq : f = algebraMap K (EllipticCoordRing K 1 a b) c0 := by
    have hsum := eq_sum_coeffE_of_degInf_le (u := f) (M := 0) h0.le
    have hset : (Finset.range 1).erase 1 = {0} := by decide
    rw [hset, Finset.sum_singleton, eBasis_zero, Algebra.smul_def, mul_one] at hsum
    exact hsum
  have htop : Ideal.span ({f} : Set _) = ⊤ := by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    exact ⟨algebraMap K _ c0⁻¹, by rw [hf_eq, ← map_mul, mul_inv_cancel₀ hlc, map_one]⟩
  have : Subsingleton (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f} : Set _)) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  unfold quotTrace
  rw [show Algebra.lmul K _ (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) g) = 0 from Subsingleton.elim _ _,
    map_zero]

/-- `[ADVANCE]` **Principal-Product Trace Additivity:**
For ANY nonzero `f₁, f₂ ∈ A` and ANY `g ∈ A`:
`quotTrace (f₁ * f₂) g = quotTrace f₁ g + quotTrace f₂ g`! -/
theorem quotTrace_mul {f₁ f₂ : EllipticCoordRing K 1 a b} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (g : EllipticCoordRing K 1 a b) :
    quotTrace (f₁ * f₂) g = quotTrace f₁ g + quotTrace f₂ g := by
  let _ : IsDomain (EllipticCoordRing K 1 a b) := isDomain_of_ne_zero one_ne_zero
  have _ : Module.Finite K (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f₁} : Set _)) :=
    finite_quotient_of_ne_zero hf₁
  have _ : Module.Finite K (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f₂} : Set _)) :=
    finite_quotient_of_ne_zero hf₂
  let I₁ := Ideal.span ({f₁} : Set (EllipticCoordRing K 1 a b))
  let I₂ := Ideal.span ({f₂} : Set (EllipticCoordRing K 1 a b))
  let I₁₂ := Ideal.span ({f₁ * f₂} : Set (EllipticCoordRing K 1 a b))
  let iA : (EllipticCoordRing K 1 a b ⧸ I₂) →ₗ[EllipticCoordRing K 1 a b] (EllipticCoordRing K 1 a b ⧸ I₁₂) :=
    I₂.liftQ ((I₁₂.mkQ).comp (LinearMap.mulLeft (EllipticCoordRing K 1 a b) f₁)) (by
      intro u hu
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rcases Ideal.mem_span_singleton.mp hu with ⟨q, rfl⟩
      exact Ideal.mem_span_singleton.mpr ⟨q, by ring⟩)
  let i : (EllipticCoordRing K 1 a b ⧸ I₂) →ₗ[K] (EllipticCoordRing K 1 a b ⧸ I₁₂) :=
    iA.restrictScalars K
  have hi_apply : ∀ u : EllipticCoordRing K 1 a b,
      i (Ideal.Quotient.mk I₂ u) = Ideal.Quotient.mk I₁₂ (f₁ * u) := fun _ => rfl
  have hi_inj : Function.Injective i := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
    rw [LinearMap.mem_ker, hi_apply] at hx
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx) with ⟨q, hq⟩
    have hu : u = f₂ * q := mul_left_cancel₀ hf₁ (by linear_combination hq)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨q, hu⟩)
  have hle : I₁₂ ≤ I₁ := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨f₂, rfl⟩
  let p : (EllipticCoordRing K 1 a b ⧸ I₁₂) →ₗ[K] (EllipticCoordRing K 1 a b ⧸ I₁) :=
    (Submodule.factor hle).restrictScalars K
  have hp_apply : ∀ v : EllipticCoordRing K 1 a b,
      p (Ideal.Quotient.mk I₁₂ v) = Ideal.Quotient.mk I₁ v := fun _ => rfl
  have hp_surj : Function.Surjective p := fun w => by
    rcases Ideal.Quotient.mk_surjective w with ⟨v, rfl⟩
    exact ⟨Ideal.Quotient.mk I₁₂ v, rfl⟩
  have hex : LinearMap.range i = LinearMap.ker p := by
    ext x
    rcases Ideal.Quotient.mk_surjective x with ⟨v, rfl⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, hp_apply]
    constructor
    · rintro ⟨y, hy⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨u, rfl⟩
      rw [hi_apply] at hy
      have hsub : f₁ * u - v ∈ I₁₂ := Ideal.Quotient.eq.mp hy
      have hsub1 : f₁ * u - v ∈ I₁ := hle hsub
      have hv1 : v ∈ I₁ := by
        have hfu : f₁ * u ∈ I₁ := Ideal.mem_span_singleton.mpr ⟨u, rfl⟩
        have h := I₁.sub_mem hfu hsub1
        simpa using h
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hv1
    · intro hv0
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hv0) with ⟨u, rfl⟩
      exact ⟨Ideal.Quotient.mk I₂ u, rfl⟩
  have hcomm_i :
      (Algebra.lmul K _ (Ideal.Quotient.mk I₁₂ g)) ∘ₗ i =
      i ∘ₗ (Algebra.lmul K _ (Ideal.Quotient.mk I₂ g)) := by
    apply LinearMap.ext; intro x
    rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
    simp only [LinearMap.comp_apply]
    change Ideal.Quotient.mk I₁₂ g * i (Ideal.Quotient.mk I₂ u) =
      i (Ideal.Quotient.mk I₂ g * Ideal.Quotient.mk I₂ u)
    rw [hi_apply, ← map_mul, ← map_mul, hi_apply]; congr 1; ring
  have hcomm_p :
      (Algebra.lmul K _ (Ideal.Quotient.mk I₁ g)) ∘ₗ p =
      p ∘ₗ (Algebra.lmul K _ (Ideal.Quotient.mk I₁₂ g)) := by
    apply LinearMap.ext; intro x
    rcases Ideal.Quotient.mk_surjective x with ⟨v, rfl⟩
    simp only [LinearMap.comp_apply]
    change Ideal.Quotient.mk I₁ g * p (Ideal.Quotient.mk I₁₂ v) =
      p (Ideal.Quotient.mk I₁₂ g * Ideal.Quotient.mk I₁₂ v)
    rw [hp_apply, ← map_mul, ← map_mul, hp_apply]
  have htr := linearMap_trace_exact_seq i p hi_inj hp_surj hex
    (Algebra.lmul K _ (Ideal.Quotient.mk I₂ g))
    (Algebra.lmul K _ (Ideal.Quotient.mk I₁₂ g))
    (Algebra.lmul K _ (Ideal.Quotient.mk I₁ g))
    hcomm_i hcomm_p
  unfold quotTrace; rw [htr, add_comm]

/-- `[ADVANCE]` **Universal Closed-Form `M_x`-Trace Theorem (ZERO `a, b` Terms, ALL `D ≥ 2`!):**
For ANY field `K`, ANY `a, b ∈ K`, and ANY monic `f ∈ EllipticCoordRing K 1 a b` of `degInf f = D ≥ 2`:
`quotTrace f (eBasis a b 2) = -2 * coeffE f (D - 2) + (coeffE f (D - 1)) ^ 2`! -/
theorem quotTrace_X {f : EllipticCoordRing K 1 a b} {D : ℕ} (hf : IsMonicDeg f D) :
    quotTrace f (eBasis a b 2) = -2 * coeffE f (D - 2) + (coeffE f (D - 1)) ^ 2 := by
  have hD2 : 2 ≤ D := hf.1
  unfold quotTrace
  rw [LinearMap.trace_eq_matrix_trace K (quotBasis hf)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, quotBasis_apply]
  have hf_le : (normPoly f).degree ≤ (D : ℕ) := hf.2.1.le
  have hdiag : ∀ k : basisIdx D,
      (quotBasis hf).repr
        (Algebra.lmul K _ (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b 2))
          (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b k.1))) k =
      if k.1 = D - 2 then -coeffE f (D - 2)
      else if k.1 = D + 1 then -coeffE f (D - 2) + (coeffE f (D - 1)) ^ 2
      else 0 := by
    intro k
    change (quotBasis hf).repr
        (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b 2 * eBasis a b k.1)) k = _
    have hk_mem := (mem_basisIdx_iff hf.1).mp k.2
    by_cases hk1 : k.1 = D - 2
    · rw [ite_eq_left hk1]
      set r := eBasis a b 2 * eBasis a b k.1 - 1 * f
      have hsupp : ∀ m, m ∉ basisIdx D → coeffE r m = 0 := fun m hm => by
        rw [mem_basisIdx_iff hf.1] at hm
        dsimp only [r]; rw [coeffE_sub, one_mul, coeffE_eBasis2_mul]
        by_cases hm1 : m = 1
        · subst m; simp [coeffE]
        · have hmD : D ≤ m ∧ m ≠ D + 1 := by omega
          rw [ite_eq_left (by omega : 2 ≤ m), coeffE_eBasis]
          by_cases hmeq : m = D
          · subst m; rw [ite_eq_left ⟨by omega, by omega⟩, hf.2.2, sub_self]
          · rw [ite_eq_right (by omega), coeffE_eq_zero_of_degInf_le_lt hf_le (by omega), sub_self]
      rw [quotBasis_repr_eq hf (q := 1) (r := r) rfl hsupp k]
      dsimp only [r]
      rw [coeffE_sub, one_mul, coeffE_eBasis2_mul]
      by_cases hD2' : D = 2
      · have hk0 : k.1 = 0 := by omega
        rw [hk0, ite_eq_right (by decide : ¬ 2 ≤ 0), zero_sub, hD2']
      · rw [ite_eq_left (by omega : 2 ≤ k.1), coeffE_eBasis, ite_eq_right (by omega), zero_sub, hk1]
    · rw [ite_eq_right hk1]
      by_cases hk2 : k.1 = D + 1
      · rw [ite_eq_left hk2]
        let q₀ : EllipticCoordRing K 1 a b := eBasis a b 3 - coeffE f (D - 1) • eBasis a b 2
        let u₀ : EllipticCoordRing K 1 a b := eBasis a b 2 * eBasis a b (D + 1) - q₀ * f
        let α : K := coeffE u₀ D
        let q : EllipticCoordRing K 1 a b := q₀ + α • 1
        let r : EllipticCoordRing K 1 a b := u₀ - α • f
        have hsub : eBasis a b 2 * eBasis a b k.1 - q * f = r := by
          rw [hk2]; dsimp only [r, u₀, q]; rw [add_mul, smul_mul_assoc, one_mul]; ring
        have hu₀_coeff : ∀ m, D + 1 ≤ m →
            coeffE u₀ m = if m = D + 1 then -coeffE f (D - 2) + (coeffE f (D - 1)) ^ 2 else 0 := fun m hm => by
          dsimp only [u₀, q₀]
          rw [sub_mul, smul_mul_assoc, coeffE_sub, coeffE_sub, coeffE_smul,
            coeffE_eBasis2_mul, coeffE_eBasis2_mul, coeffE_eBasis3_mul_of_ge hf_le (by omega) (by omega),
            ite_eq_left (by omega : 2 ≤ m), ite_eq_left (by omega : 2 ≤ m), coeffE_eBasis]
          by_cases hm3 : m = D + 3
          · subst m
            rw [ite_eq_right (by omega : D + 3 ≠ D + 1), ite_eq_left ⟨by omega, by omega⟩,
              show D + 3 - 3 = D by omega, hf.2.2,
              coeffE_eq_zero_of_degInf_le_lt (D := D) (n := D + 3 - 2) hf_le (by omega)]
            ring
          · by_cases hm2 : m = D + 2
            · subst m
              rw [ite_eq_right (by omega : D + 2 ≠ D + 1), ite_eq_right (by omega),
                show D + 2 - 3 = D - 1 by omega, show D + 2 - 2 = D by omega, hf.2.2]
              ring
            · by_cases hm1 : m = D + 1
              · subst m
                rw [ite_eq_left rfl, ite_eq_right (by omega),
                  show D + 1 - 3 = D - 2 by omega, show D + 1 - 2 = D - 1 by omega]
                ring
              · have hm_gt : D + 3 < m := by omega
                rw [ite_eq_right (by omega : m ≠ D + 1), ite_eq_right (by omega),
                  coeffE_eq_zero_of_degInf_le_lt (D := D) (n := m - 3) hf_le (by omega),
                  coeffE_eq_zero_of_degInf_le_lt (D := D) (n := m - 2) hf_le (by omega)]
                ring
        have hsupp : ∀ m, m ∉ basisIdx D → coeffE r m = 0 := fun m hm => by
          rw [mem_basisIdx_iff hf.1] at hm
          dsimp only [r]; rw [coeffE_sub, coeffE_smul]
          by_cases hm1 : m = 1
          · subst m; simp [coeffE]
          · by_cases hmD : m = D
            · subst m; dsimp only [α]; rw [hf.2.2, mul_one, sub_self]
            · have hm_gt : D + 2 ≤ m := by omega
              rw [hu₀_coeff m (by omega), ite_eq_right (by omega),
                coeffE_eq_zero_of_degInf_le_lt (D := D) (n := m) hf_le (by omega), mul_zero, sub_self]
        rw [quotBasis_repr_eq hf hsub hsupp k, hk2]
        dsimp only [r]
        rw [coeffE_sub, coeffE_smul, hu₀_coeff (D + 1) le_rfl, ite_eq_left rfl,
          coeffE_eq_zero_of_degInf_le_lt (D := D) (n := D + 1) hf_le (by omega), mul_zero, sub_zero]
      · rw [ite_eq_right hk2]
        have hsupp : ∀ m, m ∉ basisIdx D → coeffE (eBasis a b 2 * eBasis a b k.1) m = 0 := fun m hm => by
          rw [coeffE_eBasis2_mul]
          split_ifs with hm2
          · rw [coeffE_eBasis, ite_eq_right]
            intro h
            have hm_eq : m = k.1 + 2 := by omega
            apply hm; rw [mem_basisIdx_iff hf.1]; omega
          · rfl
        rw [quotBasis_repr_eq hf (q := 0) (r := eBasis a b 2 * eBasis a b k.1) (by simp) hsupp k,
          coeffE_eBasis2_mul]
        split_ifs with h2
        · rw [coeffE_eBasis, ite_eq_right (by omega)]
        · rfl
  simp_rw [hdiag]
  by_cases hD3 : D = 3
  · subst hD3
    have hcoeff1 : coeffE f 1 = 0 := by unfold coeffE; simp
    rw [Finset.sum_eq_single (⟨4, (mem_basisIdx_iff (by decide : 2 ≤ 3)).mpr ⟨by decide, Or.inr rfl⟩⟩ : basisIdx 3)]
    · rw [ite_eq_right (by decide : (4 : ℕ) ≠ 3 - 2), ite_eq_left rfl, hcoeff1]; ring
    · intro k _ hk4
      have hk_ne1 : k.1 ≠ 1 := ((mem_basisIdx_iff (by decide : 2 ≤ 3)).mp k.2).1
      have hk_ne4 : k.1 ≠ 4 := fun e => hk4 (Subtype.ext e)
      rw [ite_eq_right (by omega), ite_eq_right hk_ne4]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · have hmem1 : D - 2 ∈ basisIdx D := (mem_basisIdx_iff hf.1).mpr ⟨by omega, Or.inl (by omega)⟩
    have hmem2 : D + 1 ∈ basisIdx D := (mem_basisIdx_iff hf.1).mpr ⟨by omega, Or.inr rfl⟩
    let k1 : basisIdx D := ⟨D - 2, hmem1⟩
    let k2 : basisIdx D := ⟨D + 1, hmem2⟩
    have hne12 : k1 ≠ k2 := fun h => by have := congrArg Subtype.val h; dsimp only [k1, k2] at this; omega
    have hsum_pair :
        ∑ k : basisIdx D, (if k.1 = D - 2 then -coeffE f (D - 2)
          else if k.1 = D + 1 then -coeffE f (D - 2) + (coeffE f (D - 1)) ^ 2 else 0) =
        (-coeffE f (D - 2)) + (-coeffE f (D - 2) + (coeffE f (D - 1)) ^ 2) := by
      rw [← Finset.sum_subset (s₁ := {k1, k2}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne12]
        dsimp only [k1, k2]
        rw [ite_eq_left rfl, ite_eq_right (by omega : D + 1 ≠ D - 2), ite_eq_left rfl]
      · intro k _ hk_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
        have h1 : k.1 ≠ D - 2 := fun e => hk_not.1 (Subtype.ext e)
        have h2 : k.1 ≠ D + 1 := fun e => hk_not.2 (Subtype.ext e)
        rw [ite_eq_right h1, ite_eq_right h2]
    rw [hsum_pair]; ring

/-- `[ADVANCE]` **Universal Closed-Form `M_y`-Trace Theorem (ZERO `a, b` Terms, ALL `D ≥ 2`!):**
For ANY field `K`, ANY `a, b ∈ K`, and ANY monic `f ∈ EllipticCoordRing K 1 a b` of `degInf f = D ≥ 2`:
`quotTrace f (eBasis a b 3) = (if D = 2 then 0 else -3 * coeffE f (D - 3)) + 3 * coeffE f (D - 2) * coeffE f (D - 1) - (coeffE f (D - 1)) ^ 3`! -/
theorem quotTrace_Y {f : EllipticCoordRing K 1 a b} {D : ℕ} (hf : IsMonicDeg f D) :
    quotTrace f (eBasis a b 3) =
      (if D = 2 then 0 else -3 * coeffE f (D - 3)) +
        3 * coeffE f (D - 2) * coeffE f (D - 1) - (coeffE f (D - 1)) ^ 3 := by
  have hD2_ge : 2 ≤ D := hf.1
  unfold quotTrace
  rw [LinearMap.trace_eq_matrix_trace K (quotBasis hf)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, quotBasis_apply]
  have hf_le : (normPoly f).degree ≤ (D : ℕ) := hf.2.1.le
  -- Helper: `coeffE (e_3 * e_j) m = 0` whenever `m ≠ j + 3` and `m ≥ j` (no `a, b` collisions above `j - 1`!)
  have he3_ej_ge : ∀ {j m : ℕ}, j ≠ 1 → j ≤ m →
      coeffE (eBasis a b 3 * eBasis a b j) m = if m = j + 3 then 1 else 0 := fun {j m} hj hjm => by
    by_cases hm3 : 3 ≤ m
    · rw [coeffE_eBasis3_mul_of_ge (D := j) (degInf_eBasis hj).le hjm hm3, coeffE_eBasis]
      by_cases hmeq : m = j + 3
      · subst m; rw [ite_eq_left rfl, ite_eq_left ⟨by omega, by omega⟩]
      · rw [ite_eq_right hmeq, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega : m ≠ j + 3), coeffE_eBasis3_mul]
      by_cases hm1 : m = 1
      · rw [ite_eq_left hm1]
      · rw [ite_eq_right hm1]
        have hm_ev : m % 2 = 0 := by omega
        rw [ite_eq_left hm_ev, ite_eq_right (by omega : ¬ 6 ≤ m)]
        simp only [coeffE_eBasis]
        rw [ite_eq_right (by omega : ¬ (m + 3 ≠ 1 ∧ j = m + 3))]
        by_cases hm2 : 2 ≤ m
        · rw [ite_eq_left hm2, ite_eq_right (by omega : ¬ (m + 1 ≠ 1 ∧ j = m + 1))]; ring
        · rw [ite_eq_right hm2]; ring
  have hdiag : ∀ k : basisIdx D,
      (quotBasis hf).repr
        (Algebra.lmul K _ (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b 3))
          (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b k.1))) k =
      if k.1 + 3 = D then -coeffE f (D - 3)
      else if k.1 + 1 = D then -coeffE f (D - 3) + coeffE f (D - 2) * coeffE f (D - 1)
      else if k.1 = D + 1 then
        (if D = 2 then 0 else -coeffE f (D - 3)) +
          2 * coeffE f (D - 2) * coeffE f (D - 1) - (coeffE f (D - 1)) ^ 3
      else 0 := by
    intro k
    change (quotBasis hf).repr
        (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b 3 * eBasis a b k.1)) k = _
    have hk_mem := (mem_basisIdx_iff hf.1).mp k.2
    have hdiag0 : coeffE (eBasis a b 3 * eBasis a b k.1) k.1 = 0 := by
      rw [he3_ej_ge hk_mem.1 le_rfl, ite_eq_right (by omega)]
    by_cases hk1 : k.1 + 3 = D
    · rw [ite_eq_left hk1]
      set r := eBasis a b 3 * eBasis a b k.1 - 1 * f
      have hsupp : ∀ m, m ∉ basisIdx D → coeffE r m = 0 := fun m hm => by
        rw [mem_basisIdx_iff hf.1] at hm
        dsimp only [r]; rw [coeffE_sub, one_mul]
        by_cases hm1 : m = 1
        · subst m; simp [coeffE]
        · rw [he3_ej_ge hk_mem.1 (by omega)]
          by_cases hmeq : m = D
          · subst m; rw [ite_eq_left hk1.symm, hf.2.2, sub_self]
          · rw [ite_eq_right (by omega), coeffE_eq_zero_of_degInf_le_lt hf_le (by omega), sub_self]
      rw [quotBasis_repr_eq hf (q := 1) (r := r) rfl hsupp k]
      dsimp only [r]; rw [coeffE_sub, one_mul, hdiag0, zero_sub, show k.1 = D - 3 by omega]
    · rw [ite_eq_right hk1]
      by_cases hk2 : k.1 + 1 = D
      · rw [ite_eq_left hk2]
        let q : EllipticCoordRing K 1 a b := eBasis a b 2 - coeffE f (D - 2) • 1
        let r : EllipticCoordRing K 1 a b := eBasis a b 3 * eBasis a b k.1 - q * f
        have hsupp : ∀ m, m ∉ basisIdx D → coeffE r m = 0 := fun m hm => by
          rw [mem_basisIdx_iff hf.1] at hm
          dsimp only [r, q]; rw [sub_mul, smul_mul_assoc, one_mul, coeffE_sub, coeffE_sub, coeffE_smul,
            coeffE_eBasis2_mul]
          by_cases hm1 : m = 1
          · subst m; simp [coeffE]
          · rw [ite_eq_left (by omega : 2 ≤ m), he3_ej_ge hk_mem.1 (by omega)]
            by_cases hm2 : m = D + 2
            · subst m
              rw [ite_eq_left (by omega), show D + 2 - 2 = D by omega, hf.2.2,
                coeffE_eq_zero_of_degInf_le_lt (D := D) (n := D + 2) hf_le (by omega)]
              ring
            · by_cases hm0 : m = D
              · subst m
                rw [ite_eq_right (by omega), hf.2.2]; ring
              · rw [ite_eq_right (by omega),
                  coeffE_eq_zero_of_degInf_le_lt (D := D) (n := m - 2) hf_le (by omega),
                  coeffE_eq_zero_of_degInf_le_lt (D := D) (n := m) hf_le (by omega)]
                ring
        rw [quotBasis_repr_eq hf (q := q) (r := r) rfl hsupp k]
        dsimp only [r, q]
        rw [sub_mul, smul_mul_assoc, one_mul, coeffE_sub, coeffE_sub, coeffE_smul,
          hdiag0, coeffE_eBasis2_mul, ite_eq_left (by omega : 2 ≤ k.1),
          show k.1 - 2 = D - 3 by omega, show k.1 = D - 1 by omega]
        ring
      · rw [ite_eq_right hk2]
        by_cases hk3 : k.1 = D + 1
        · rw [ite_eq_left hk3]
          let q₀ : EllipticCoordRing K 1 a b :=
            eBasis a b 4 - coeffE f (D - 1) • eBasis a b 3 +
              ((coeffE f (D - 1)) ^ 2 - coeffE f (D - 2)) • eBasis a b 2
          let u₀ : EllipticCoordRing K 1 a b := eBasis a b 3 * eBasis a b (D + 1) - q₀ * f
          let α : K := coeffE u₀ D
          let q : EllipticCoordRing K 1 a b := q₀ + α • 1
          let r : EllipticCoordRing K 1 a b := u₀ - α • f
          have hsub : eBasis a b 3 * eBasis a b k.1 - q * f = r := by
            rw [hk3]; dsimp only [r, u₀, q]; rw [add_mul, smul_mul_assoc, one_mul]; ring
          have hu₀_coeff : ∀ m, D + 1 ≤ m →
              coeffE u₀ m =
                if m = D + 1 then
                  (if D = 2 then 0 else -coeffE f (D - 3)) +
                    2 * coeffE f (D - 2) * coeffE f (D - 1) - (coeffE f (D - 1)) ^ 3
                else 0 := fun m hm => by
            dsimp only [u₀, q₀]
            rw [add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, coeffE_sub, coeffE_add, coeffE_sub,
              coeffE_smul, coeffE_smul, coeffE_eBasis4_mul,
              coeffE_eBasis3_mul_of_ge hf_le (by omega) (by omega),
              coeffE_eBasis2_mul, ite_eq_left (by omega : 2 ≤ m),
              he3_ej_ge (by omega : D + 1 ≠ 1) hm]
            by_cases hm4 : m = D + 4
            · subst m
              rw [ite_eq_right (by omega : D + 4 ≠ D + 1), ite_eq_left (by omega : 4 ≤ D + 4),
                ite_eq_left (by omega : D + 4 = D + 1 + 3),
                show D + 4 - 4 = D by omega, hf.2.2,
                coeffE_eq_zero_of_degInf_le_lt (D := D) (n := D + 4 - 3) hf_le (by omega),
                coeffE_eq_zero_of_degInf_le_lt (D := D) (n := D + 4 - 2) hf_le (by omega)]
              ring
            · by_cases hm3 : m = D + 3
              · subst m
                rw [ite_eq_right (by omega : D + 3 ≠ D + 1), ite_eq_left (by omega : 4 ≤ D + 3),
                  ite_eq_right (by omega), show D + 3 - 4 = D - 1 by omega,
                  show D + 3 - 3 = D by omega, hf.2.2,
                  coeffE_eq_zero_of_degInf_le_lt (D := D) (n := D + 3 - 2) hf_le (by omega)]
                ring
              · by_cases hm2 : m = D + 2
                · subst m
                  rw [ite_eq_right (by omega : D + 2 ≠ D + 1), ite_eq_left (by omega : 4 ≤ D + 2),
                    ite_eq_right (by omega), show D + 2 - 4 = D - 2 by omega,
                    show D + 2 - 3 = D - 1 by omega, show D + 2 - 2 = D by omega, hf.2.2]
                  ring
                · by_cases hm1 : m = D + 1
                  · subst m
                    rw [ite_eq_left rfl, ite_eq_right (by omega), show D + 1 - 3 = D - 2 by omega,
                      show D + 1 - 2 = D - 1 by omega]
                    by_cases hD2 : D = 2
                    · subst hD2
                      rw [ite_eq_right (by decide : ¬ 4 ≤ 3), ite_eq_left rfl]
                      have hc1 : coeffE f 1 = 0 := by unfold coeffE; simp
                      rw [hc1]; ring
                    · rw [ite_eq_left (by omega : 4 ≤ D + 1), ite_eq_right hD2,
                        show D + 1 - 4 = D - 3 by omega]
                      ring
                  · have hm_gt : D + 4 < m := by omega
                    rw [ite_eq_right (by omega : m ≠ D + 1), ite_eq_left (by omega : 4 ≤ m),
                      ite_eq_right (by omega),
                      coeffE_eq_zero_of_degInf_le_lt hf_le (by omega : D < m - 4),
                      coeffE_eq_zero_of_degInf_le_lt hf_le (by omega : D < m - 3),
                      coeffE_eq_zero_of_degInf_le_lt hf_le (by omega : D < m - 2)]
                    ring
          have hsupp : ∀ m, m ∉ basisIdx D → coeffE r m = 0 := fun m hm => by
            rw [mem_basisIdx_iff hf.1] at hm
            dsimp only [r]; rw [coeffE_sub, coeffE_smul]
            by_cases hm1 : m = 1
            · subst m; simp [coeffE]
            · by_cases hmD : m = D
              · subst m; dsimp only [α]; rw [hf.2.2, mul_one, sub_self]
              · rw [hu₀_coeff m (by omega), ite_eq_right (by omega),
                  coeffE_eq_zero_of_degInf_le_lt hf_le (by omega), mul_zero, sub_self]
          rw [quotBasis_repr_eq hf hsub hsupp k, hk3]
          dsimp only [r]
          rw [coeffE_sub, coeffE_smul, hu₀_coeff (D + 1) le_rfl, ite_eq_left rfl,
            coeffE_eq_zero_of_degInf_le_lt hf_le (by omega : D < D + 1), mul_zero, sub_zero]
        · rw [ite_eq_right hk3]
          have hsupp : ∀ m, m ∉ basisIdx D → coeffE (eBasis a b 3 * eBasis a b k.1) m = 0 := fun m hm => by
            rw [mem_basisIdx_iff hf.1] at hm
            by_cases hm1 : m = 1
            · subst m; simp [coeffE]
            · have hm_ge : D ≤ m ∧ m ≠ D + 1 := by omega
              rw [he3_ej_ge hk_mem.1 (by omega), ite_eq_right (by omega)]
          rw [quotBasis_repr_eq hf (q := 0) (r := eBasis a b 3 * eBasis a b k.1) (by simp) hsupp k,
            hdiag0]
  simp_rw [hdiag]
  by_cases hD2 : D = 2
  · subst hD2
    have hc1 : coeffE f 1 = 0 := by unfold coeffE; simp
    rw [Finset.sum_eq_single (⟨3, (mem_basisIdx_iff (by decide : 2 ≤ 2)).mpr ⟨by decide, Or.inr rfl⟩⟩ : basisIdx 2)]
    · rw [ite_eq_right (by decide : ¬ 3 + 3 = 2), ite_eq_right (by decide : ¬ 3 + 1 = 2),
        ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, hc1]; ring
    · intro k _ hk3
      have hk_mem := (mem_basisIdx_iff (by decide : 2 ≤ 2)).mp k.2
      have hk_ne3 : k.1 ≠ 3 := fun e => hk3 (Subtype.ext e)
      have hk0 : k.1 = 0 := by omega
      rw [hk0, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp_rw [ite_eq_right hD2]
    have hmem2 : D - 1 ∈ basisIdx D := (mem_basisIdx_iff hf.1).mpr ⟨by omega, Or.inl (by omega)⟩
    have hmem3 : D + 1 ∈ basisIdx D := (mem_basisIdx_iff hf.1).mpr ⟨by omega, Or.inr rfl⟩
    let k2 : basisIdx D := ⟨D - 1, hmem2⟩
    let k3 : basisIdx D := ⟨D + 1, hmem3⟩
    have hne23 : k2 ≠ k3 := fun h => by have := congrArg Subtype.val h; dsimp only [k2, k3] at this; omega
    by_cases hD4 : D = 4
    · subst hD4
      have hc1 : coeffE f 1 = 0 := by unfold coeffE; simp
      have hsum :
          ∑ k : basisIdx 4, (if k.1 + 3 = 4 then -coeffE f 1
            else if k.1 + 1 = 4 then -coeffE f 1 + coeffE f 2 * coeffE f 3
            else if k.1 = 5 then -coeffE f 1 + 2 * coeffE f 2 * coeffE f 3 - (coeffE f 3) ^ 3 else 0) =
          (-coeffE f 1 + coeffE f 2 * coeffE f 3) +
            (-coeffE f 1 + 2 * coeffE f 2 * coeffE f 3 - (coeffE f 3) ^ 3) := by
        rw [← Finset.sum_subset (s₁ := {k2, k3}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne23]; dsimp only [k2, k3]; simp
        · intro k _ hk_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
          have hk1 : k.1 ≠ 1 := ((mem_basisIdx_iff (by decide : 2 ≤ 4)).mp k.2).1
          have h2 : k.1 ≠ 3 := fun e => hk_not.1 (Subtype.ext e)
          have h3 : k.1 ≠ 5 := fun e => hk_not.2 (Subtype.ext e)
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h3]
      change (∑ k : basisIdx 4, (if k.1 + 3 = 4 then -coeffE f 1
            else if k.1 + 1 = 4 then -coeffE f 1 + coeffE f 2 * coeffE f 3
            else if k.1 = 5 then -coeffE f 1 + 2 * coeffE f 2 * coeffE f 3 - (coeffE f 3) ^ 3 else 0)) =
        -3 * coeffE f 1 + 3 * coeffE f 2 * coeffE f 3 - (coeffE f 3) ^ 3
      rw [hsum, hc1]; ring
    · have hmem1 : D - 3 ∈ basisIdx D := (mem_basisIdx_iff hf.1).mpr ⟨by omega, Or.inl (by omega)⟩
      let k1 : basisIdx D := ⟨D - 3, hmem1⟩
      have hne12 : k1 ≠ k2 := fun h => by have := congrArg Subtype.val h; dsimp only [k1, k2] at this; omega
      have hne13 : k1 ≠ k3 := fun h => by have := congrArg Subtype.val h; dsimp only [k1, k3] at this; omega
      have hsum :
          ∑ k : basisIdx D, (if k.1 + 3 = D then -coeffE f (D - 3)
            else if k.1 + 1 = D then -coeffE f (D - 3) + coeffE f (D - 2) * coeffE f (D - 1)
            else if k.1 = D + 1 then -coeffE f (D - 3) +
              2 * coeffE f (D - 2) * coeffE f (D - 1) - (coeffE f (D - 1)) ^ 3 else 0) =
          (-coeffE f (D - 3)) + (-coeffE f (D - 3) + coeffE f (D - 2) * coeffE f (D - 1)) +
            (-coeffE f (D - 3) + 2 * coeffE f (D - 2) * coeffE f (D - 1) - (coeffE f (D - 1)) ^ 3) := by
        rw [← Finset.sum_subset (s₁ := {k1, k2, k3}) (Finset.subset_univ _)]
        · rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]
          dsimp only [k1, k2, k3]
          rw [ite_eq_left (by omega : D - 3 + 3 = D),
            ite_eq_right (by omega : ¬ (D - 1 + 3 = D)), ite_eq_left (by omega : D - 1 + 1 = D),
            ite_eq_right (by omega : ¬ (D + 1 + 3 = D)), ite_eq_right (by omega : ¬ (D + 1 + 1 = D)),
            ite_eq_left rfl]
          ring
        · intro k _ hk_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
          have h1 : k.1 ≠ D - 3 := fun e => hk_not.1 (Subtype.ext e)
          have h2 : k.1 ≠ D - 1 := fun e => hk_not.2.1 (Subtype.ext e)
          have h3 : k.1 ≠ D + 1 := fun e => hk_not.2.2 (Subtype.ext e)
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h3]
      rw [hsum]; ring

end EllipticCoordRing

end Section3QuotientTrace

/-! ## Section 4: Elementary Ideal Factorization, Point-Sum Trace Equivalence, Exact Bijection
    `{Frob_p-invariant effective affine divisors of degree d} ↔ {(Q, f)}`, & `c_d = 0` -/

section Section4IdealFactorizationAndBijection

open scoped Classical nonZeroDivisors

/-! ### 4A. Canonical `K`-Algebra Isomorphism `EllipticCoordRing K 1 a b ≃ₐ[K] W.CoordinateRing` -/

namespace EllipticCoordRing

variable {K : Type*} [Field K]

/-- Forward `K`-algebra homomorphism `EllipticCoordRing K 1 a b →ₐ[K] (shortWeierstrass a b).toAffine.CoordinateRing`
sending `⟨p, q⟩ ↦ p • 1 + q • Y`. -/
noncomputable def toCoordRingHom (a b : K) :
    EllipticCoordRing K 1 a b →ₐ[K] (shortWeierstrass a b).toAffine.CoordinateRing where
  toFun u := u.fst • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
    u.snd • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X
  map_one' := by
    change (1 : K[X]) • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
      (0 : K[X]) • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X = 1
    simp
  map_zero' := by
    change (0 : K[X]) • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
      (0 : K[X]) • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X = 0
    simp
  map_add' u v := by
    change (u.fst + v.fst) • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
      (u.snd + v.snd) • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X = _
    simp only [add_smul]; abel
  map_mul' u v := by
    let W := (shortWeierstrass a b).toAffine
    have hY2 : (WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X) ^ 2 =
        (H 1 a b) • (1 : W.CoordinateRing) := by
      have h1 := WeierstrassCurve.Affine.CoordinateRing.smul_basis_mul_Y (W' := W) 0 1
      simp only [zero_smul, zero_add, one_smul, zero_sub] at h1
      have ha1 : W.a₁ = 0 := rfl
      have ha2 : W.a₂ = 0 := rfl
      have ha3 : W.a₃ = 0 := rfl
      have ha4 : W.a₄ = a := rfl
      have ha6 : W.a₆ = b := rfl
      rw [ha1, ha2, ha3, ha4, ha6] at h1
      have hH : H 1 a b = X ^ 3 + C (0 : K) * X ^ 2 + C a * X + C b := by unfold H; simp
      rw [sq, h1, ← hH]
      simp
    have hsm : ∀ (p : K[X]) (z : W.CoordinateRing),
        p • z = WeierstrassCurve.Affine.CoordinateRing.mk W (C p) * z :=
      WeierstrassCurve.Affine.CoordinateRing.smul
    change (u.fst * v.fst + H 1 a b * u.snd * v.snd) • (1 : W.CoordinateRing) +
        (u.fst * v.snd + u.snd * v.fst) • WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X =
      (u.fst • (1 : W.CoordinateRing) + u.snd • WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X) *
      (v.fst • (1 : W.CoordinateRing) + v.snd • WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X)
    simp only [hsm, map_add, map_mul]
    have hY2' : WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X *
        WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X =
        WeierstrassCurve.Affine.CoordinateRing.mk W (C (H 1 a b)) * 1 := by
      rw [← sq, hY2, hsm]
    linear_combination -WeierstrassCurve.Affine.CoordinateRing.mk W (C u.snd) *
      WeierstrassCurve.Affine.CoordinateRing.mk W (C v.snd) * hY2'
  commutes' r := by
    change (C r : K[X]) • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
      (0 : K[X]) • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X =
      algebraMap K (shortWeierstrass a b).toAffine.CoordinateRing r
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one]
    exact (IsScalarTower.algebraMap_apply K K[X] (shortWeierstrass a b).toAffine.CoordinateRing r).symm

/-- Canonical `K`-algebra isomorphism `EllipticCoordRing K 1 a b ≃ₐ[K] (shortWeierstrass a b).toAffine.CoordinateRing`. -/
noncomputable def toCoordRing (a b : K) :
    EllipticCoordRing K 1 a b ≃ₐ[K] (shortWeierstrass a b).toAffine.CoordinateRing :=
  AlgEquiv.ofBijective (toCoordRingHom a b) (by
    constructor
    · intro u v huv
      have h0 : (u.fst - v.fst) • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
          (u.snd - v.snd) • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X = 0 := by
        calc (u.fst - v.fst) • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
              (u.snd - v.snd) • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X
            = (u.fst • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
                u.snd • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X) -
              (v.fst • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
                v.snd • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X) := by
              simp only [sub_smul]; abel
          _ = 0 := sub_eq_zero.mpr huv
      obtain ⟨h1, h2⟩ := WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero h0
      exact EllipticCoordRing.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    · intro z
      obtain ⟨p, q, hpq⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq z
      exact ⟨⟨p, q⟩, hpq⟩)

lemma toCoordRing_apply (a b : K) (u : EllipticCoordRing K 1 a b) :
    toCoordRing a b u = u.fst • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
      u.snd • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X := rfl

lemma toCoordRing_X_sub_C (a b x : K) :
    toCoordRing a b ⟨X - C x, 0⟩ =
      WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrass a b).toAffine x := by
  rw [toCoordRing_apply, zero_smul, add_zero, WeierstrassCurve.Affine.CoordinateRing.smul, mul_one]
  rfl

lemma toCoordRing_Y_sub_line (a b : K) (ℓ : K[X]) :
    toCoordRing a b ⟨-ℓ, 1⟩ =
      WeierstrassCurve.Affine.CoordinateRing.YClass (shortWeierstrass a b).toAffine ℓ := by
  rw [toCoordRing_apply, one_smul, WeierstrassCurve.Affine.CoordinateRing.smul, mul_one, map_neg, map_neg]
  unfold WeierstrassCurve.Affine.CoordinateRing.YClass
  rw [map_sub]; abel

/-- Evaluation vanishes at `(x, y)` on `E` iff `toCoordRing a b u ∈ XYIdeal W x (C y)`! -/
lemma toCoordRing_mem_XYIdeal_iff {a b x y : K}
    (hxy : (shortWeierstrass a b).toAffine.Equation x y) (u : EllipticCoordRing K 1 a b) :
    toCoordRing a b u ∈ WeierstrassCurve.Affine.CoordinateRing.XYIdeal (shortWeierstrass a b).toAffine x (C y) ↔
      u.fst.eval x + y * u.snd.eval x = 0 := by
  let W := (shortWeierstrass a b).toAffine
  let I := WeierstrassCurve.Affine.CoordinateRing.XYIdeal W x (C y)
  have hX_mem : WeierstrassCurve.Affine.CoordinateRing.XClass W x ∈ I :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hY_mem : WeierstrassCurve.Affine.CoordinateRing.YClass W (C y) ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  -- Write `u - C(u.fst.eval x + y * u.snd.eval x) ∈ span {⟨X - C x, 0⟩, ⟨-C y, 1⟩}`!
  have hdvd_fst : X - C x ∣ u.fst - C (u.fst.eval x) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self]
  have hdvd_snd : X - C x ∣ u.snd - C (u.snd.eval x) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self]
  rcases hdvd_fst with ⟨q₁, hq₁⟩
  rcases hdvd_snd with ⟨q₂, hq₂⟩
  have hdecomp : u - algebraMap K (EllipticCoordRing K 1 a b) (u.fst.eval x + y * u.snd.eval x) =
      ⟨X - C x, 0⟩ * ⟨q₁, q₂⟩ + ⟨-C y, 1⟩ * ⟨C (u.snd.eval x), 0⟩ := by
    apply EllipticCoordRing.ext
    · change u.fst - C (u.fst.eval x + y * u.snd.eval x) =
        ((X - C x) * q₁ + H 1 a b * 0 * q₂) + (-C y * C (u.snd.eval x) + H 1 a b * 1 * 0)
      rw [← hq₁, map_add, map_mul]; ring
    · change u.snd - 0 = ((X - C x) * q₂ + 0 * q₁) + (-C y * 0 + 1 * C (u.snd.eval x))
      rw [← hq₂]; ring
  have hdiff_mem : toCoordRing a b u -
      algebraMap K W.CoordinateRing (u.fst.eval x + y * u.snd.eval x) ∈ I := by
    have h1 := congrArg (toCoordRing a b) hdecomp
    rw [map_sub (toCoordRing a b), AlgEquiv.commutes, map_add (toCoordRing a b),
      map_mul (toCoordRing a b), map_mul (toCoordRing a b),
      toCoordRing_X_sub_C, toCoordRing_Y_sub_line] at h1
    rw [h1]
    exact I.add_mem (I.mul_mem_right _ hX_mem) (I.mul_mem_right _ hY_mem)
  have h1_not_mem : (1 : W.CoordinateRing) ∉ I := by
    intro h1
    have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr h1
    have hev_poly : (W.polynomial.eval (C y)).eval x = 0 := by
      have h1' := (WeierstrassCurve.Affine.equation_iff x y).mp hxy
      unfold WeierstrassCurve.Affine.polynomial
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      linear_combination h1'
    let e : (W.CoordinateRing ⧸ I) ≃ₐ[K] K :=
      WeierstrassCurve.Affine.CoordinateRing.quotientXYIdealEquiv hev_poly
    have hsub : Subsingleton (W.CoordinateRing ⧸ I) := Submodule.Quotient.subsingleton_iff.mpr htop
    exact one_ne_zero (e.symm.injective (Subsingleton.elim (e.symm (1 : K)) (e.symm (0 : K))))
  constructor
  · intro huI
    have hc_mem : algebraMap K W.CoordinateRing (u.fst.eval x + y * u.snd.eval x) ∈ I := by
      have := I.sub_mem huI hdiff_mem
      simpa using this
    by_contra hne
    have h1 : (1 : W.CoordinateRing) ∈ I := by
      have := I.mul_mem_left (algebraMap K W.CoordinateRing (u.fst.eval x + y * u.snd.eval x)⁻¹) hc_mem
      rw [← map_mul, inv_mul_cancel₀ hne, map_one] at this
      exact this
    exact h1_not_mem h1
  · intro hev0
    rw [hev0, map_zero, sub_zero] at hdiff_mem
    exact hdiff_mem

end EllipticCoordRing

/-! ### 4B. Elementary Ideal Factorization & Point-Sum Trace Equivalence over Algebraically Closed `L` -/

/-- Nonzero (affine) points of the short Weierstrass curve `y² = x³ + a x + b` over `K`. -/
abbrev AffPt {K : Type*} [Field K] (a b : K) : Type _ :=
  { P : (shortWeierstrass a b).toAffine.Point // P ≠ 0 }

namespace AffPt

variable {K : Type*} [Field K] {a b : K}

def x (P : AffPt a b) : K := affPointX P.1
def y (P : AffPt a b) : K := affPointY P.1

lemma ns (P : AffPt a b) : (shortWeierstrass a b).toAffine.Nonsingular P.x P.y := by
  cases h : P.1 with
  | zero => exact absurd h P.2
  | some x₀ y₀ hns => simpa [AffPt.x, AffPt.y, affPointX, affPointY, h] using hns

lemma pt_eq_some (P : AffPt a b) :
    P.1 = WeierstrassCurve.Affine.Point.some P.x P.y P.ns := by
  cases h : P.1 with
  | zero => exact absurd h P.2
  | some x₀ y₀ hns =>
    simp only [AffPt.x, AffPt.y, affPointX, affPointY, h]

lemma eq_eq (P : AffPt a b) : P.y ^ 2 = P.x ^ 3 + a * P.x + b :=
  (shortWeierstrass_equation_iff a b P.x P.y).mp P.ns.1

@[ext]
lemma ext_xy {P Q : AffPt a b} (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  apply Subtype.ext
  rw [P.pt_eq_some, Q.pt_eq_some]
  simp only [hx, hy]

/-- Negation on affine points `-(x, y) = (x, -y)`. -/
def neg (P : AffPt a b) : AffPt a b :=
  ⟨-P.1, by intro h; exact P.2 (by rw [← neg_neg P.1, h, neg_zero])⟩

lemma neg_val (P : AffPt a b) : (neg P).1 = -P.1 := rfl

lemma neg_x (P : AffPt a b) : (neg P).x = P.x := by
  dsimp only [neg, AffPt.x]
  rw [P.pt_eq_some, WeierstrassCurve.Affine.Point.neg_some]; rfl

lemma neg_y (P : AffPt a b) : (neg P).y = -P.y := by
  dsimp only [neg, AffPt.y]
  conv_lhs => rw [P.pt_eq_some]
  rw [WeierstrassCurve.Affine.Point.neg_some, affPointY, shortWeierstrass_negY]; rfl

lemma neg_neg_pt (P : AffPt a b) : neg (neg P) = P :=
  Subtype.ext (neg_neg P.1)

/-- Maximal ideal `m_P = ⟨X - x_P, Y - y_P⟩` in `W.CoordinateRing`. -/
noncomputable def ptIdeal (P : AffPt a b) :
    Ideal (shortWeierstrass a b).toAffine.CoordinateRing :=
  WeierstrassCurve.Affine.CoordinateRing.XYIdeal (shortWeierstrass a b).toAffine P.x (C P.y)

/-- Product ideal `I(D) = ∏_{P ∈ D} m_P` of an effective affine divisor `D : Multiset (AffPt a b)`. -/
noncomputable def divIdeal (D : Multiset (AffPt a b)) :
    Ideal (shortWeierstrass a b).toAffine.CoordinateRing :=
  (D.map ptIdeal).prod

/-- Elliptic-curve sum `∑_{P ∈ D} P ∈ E(K)` of an effective affine divisor `D`. -/
noncomputable def divSum [DecidableEq K] (D : Multiset (AffPt a b)) :
    (shortWeierstrass a b).toAffine.Point :=
  (D.map Subtype.val).sum

lemma divIdeal_zero : divIdeal (0 : Multiset (AffPt a b)) = ⊤ := by
  unfold divIdeal; simp

lemma divIdeal_cons (P : AffPt a b) (D : Multiset (AffPt a b)) :
    divIdeal (P ::ₘ D) = ptIdeal P * divIdeal D := by
  unfold divIdeal; simp

lemma divIdeal_add (D₁ D₂ : Multiset (AffPt a b)) :
    divIdeal (D₁ + D₂) = divIdeal D₁ * divIdeal D₂ := by
  unfold divIdeal; rw [Multiset.map_add, Multiset.prod_add]

lemma divSum_zero [DecidableEq K] : divSum (0 : Multiset (AffPt a b)) = 0 := by unfold divSum; simp

lemma divSum_cons [DecidableEq K] (P : AffPt a b) (D : Multiset (AffPt a b)) :
    divSum (P ::ₘ D) = P.1 + divSum D := by unfold divSum; simp

lemma divSum_add [DecidableEq K] (D₁ D₂ : Multiset (AffPt a b)) :
    divSum (D₁ + D₂) = divSum D₁ + divSum D₂ := by
  unfold divSum; rw [Multiset.map_add, Multiset.sum_add]

lemma ptIdeal_neg_mul (P : AffPt a b) :
    ptIdeal (neg P) * ptIdeal P =
      WeierstrassCurve.Affine.CoordinateRing.XIdeal (shortWeierstrass a b).toAffine P.x := by
  unfold ptIdeal
  rw [neg_x, neg_y]
  have hneg : -P.y = (shortWeierstrass a b).toAffine.negY P.x P.y := (shortWeierstrass_negY a b P.x P.y).symm
  rw [hneg]
  exact WeierstrassCurve.Affine.CoordinateRing.XYIdeal_neg_mul P.ns

lemma ptIdeal_isMaximal (P : AffPt a b) : (ptIdeal P).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hev_poly : ((shortWeierstrass a b).toAffine.polynomial.eval (C P.y)).eval P.x = 0 := by
    have h1 := (WeierstrassCurve.Affine.equation_iff P.x P.y).mp P.ns.1
    unfold WeierstrassCurve.Affine.polynomial
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination h1
  let e := WeierstrassCurve.Affine.CoordinateRing.quotientXYIdealEquiv hev_poly
  exact e.toMulEquiv.isField (Field.toIsField K)

lemma ptIdeal_isPrime (P : AffPt a b) : (ptIdeal P).IsPrime :=
  (ptIdeal_isMaximal P).isPrime

lemma ptIdeal_eq_iff {P Q : AffPt a b} : ptIdeal P = ptIdeal Q ↔ P = Q := by
  constructor
  · intro heq
    have hx_mem : EllipticCoordRing.toCoordRing a b ⟨X - C P.x, 0⟩ ∈
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal (shortWeierstrass a b).toAffine Q.x (C Q.y) := by
      change _ ∈ ptIdeal Q
      rw [← heq, EllipticCoordRing.toCoordRing_X_sub_C]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have hy_mem : EllipticCoordRing.toCoordRing a b ⟨-C P.y, 1⟩ ∈
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal (shortWeierstrass a b).toAffine Q.x (C Q.y) := by
      change _ ∈ ptIdeal Q
      rw [← heq, EllipticCoordRing.toCoordRing_Y_sub_line]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1] at hx_mem hy_mem
    simp only [eval_sub, eval_X, eval_C, eval_zero, eval_neg, eval_one, mul_zero, mul_one, add_zero] at hx_mem hy_mem
    exact ext_xy (sub_eq_zero.mp hx_mem).symm (by linear_combination -hy_mem)
  · rintro rfl; rfl

lemma ideal_cancel_span_singleton {R : Type*} [CommRing R] [IsDomain R]
    {z : R} (hz : z ≠ 0) {J₁ J₂ : Ideal R}
    (heq : Ideal.span ({z} : Set R) * J₁ = Ideal.span ({z} : Set R) * J₂) :
    J₁ = J₂ := by
  have hmem_mul : ∀ (J : Ideal R) (w : R), w ∈ Ideal.span ({z} : Set R) * J ↔ ∃ y ∈ J, w = z * y := by
    intro J w
    constructor
    · intro hw
      refine Submodule.smul_induction_on hw ?_ ?_
      · intro r hr j hj
        rcases Ideal.mem_span_singleton.mp hr with ⟨q, rfl⟩
        exact ⟨q * j, J.mul_mem_left q hj, by ring⟩
      · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, J.add_mem hy₁ hy₂, by ring⟩
    · rintro ⟨y, hy, rfl⟩
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton z)) hy
  ext u
  constructor
  · intro hu
    have hzu : z * u ∈ Ideal.span ({z} : Set R) * J₂ := by
      rw [← heq]; exact (hmem_mul J₁ (z * u)).mpr ⟨u, hu, rfl⟩
    rcases (hmem_mul J₂ (z * u)).mp hzu with ⟨v, hv, hzv⟩
    rwa [mul_left_cancel₀ hz hzv]
  · intro hu
    have hzu : z * u ∈ Ideal.span ({z} : Set R) * J₁ := by
      rw [heq]; exact (hmem_mul J₂ (z * u)).mpr ⟨u, hu, rfl⟩
    rcases (hmem_mul J₁ (z * u)).mp hzu with ⟨v, hv, hzv⟩
    rwa [mul_left_cancel₀ hz hzv]

lemma mem_span_singleton_mul_iff {R : Type*} [CommRing R] {z : R} {J : Ideal R} {w : R} :
    w ∈ Ideal.span ({z} : Set R) * J ↔ ∃ y ∈ J, w = z * y := by
  constructor
  · intro hw
    refine Submodule.smul_induction_on hw ?_ ?_
    · intro r hr j hj
      rcases Ideal.mem_span_singleton.mp hr with ⟨q, rfl⟩
      exact ⟨q * j, J.mul_mem_left q hj, by ring⟩
    · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, J.add_mem hy₁ hy₂, by ring⟩
  · rintro ⟨y, hy, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton z)) hy

/-- `[ADVANCE]` **Unique Ideal Factorization of Effective Affine Divisors (`D₁ = D₂`):**
If `∏_{P ∈ D₁} m_P = ∏_{P ∈ D₂} m_P` in `W.CoordinateRing`, then `D₁ = D₂` as multisets! -/
theorem divIdeal_injective : Function.Injective (divIdeal (K := K) (a := a) (b := b)) := by
  have hind : ∀ n : ℕ, ∀ D₁ D₂ : Multiset (AffPt a b),
      D₁.card = n → divIdeal D₁ = divIdeal D₂ → D₁ = D₂ := by
    intro n
    induction n with
    | zero =>
      intro D₁ D₂ hcard heq
      have hD₁ : D₁ = 0 := Multiset.card_eq_zero.mp hcard
      subst hD₁
      rw [divIdeal_zero] at heq
      by_contra hne
      rcases Multiset.exists_mem_of_ne_zero (Ne.symm hne) with ⟨P, hP⟩
      rcases Multiset.exists_cons_of_mem hP with ⟨D₂', rfl⟩
      rw [divIdeal_cons] at heq
      have hle : (⊤ : Ideal (shortWeierstrass a b).toAffine.CoordinateRing) ≤ ptIdeal P := by
        rw [heq]; exact Ideal.mul_le_left
      exact (ptIdeal_isMaximal P).ne_top (top_le_iff.mp hle)
    | succ n ih =>
      intro D₁ D₂ hcard heq
      rcases Multiset.exists_mem_of_ne_zero (s := D₁) (by intro h0; rw [h0] at hcard; simp at hcard) with ⟨P, hP⟩
      rcases Multiset.exists_cons_of_mem hP with ⟨D₁', rfl⟩
      have hle : divIdeal D₂ ≤ ptIdeal P := by rw [← heq, divIdeal_cons]; exact Ideal.mul_le_left
      have hmem₂ : P ∈ D₂ := by
        have hsub : ∀ S : Multiset (AffPt a b), divIdeal S ≤ ptIdeal P → P ∈ S := fun S => by
          induction S using Multiset.induction with
          | empty =>
            intro htop; rw [divIdeal_zero] at htop
            exact absurd (top_le_iff.mp htop) (ptIdeal_isMaximal P).ne_top
          | cons Q T ihS =>
            intro hmul
            rw [divIdeal_cons] at hmul
            rcases (ptIdeal_isPrime P).mul_le.mp hmul with hQ | hT
            · have hQP : ptIdeal Q = ptIdeal P := (ptIdeal_isMaximal Q).eq_of_le (ptIdeal_isMaximal P).ne_top hQ
              rw [ptIdeal_eq_iff.mp hQP]; exact Multiset.mem_cons_self _ _
            · exact Multiset.mem_cons_of_mem (ihS hT)
        exact hsub D₂ hle
      rcases Multiset.exists_cons_of_mem hmem₂ with ⟨D₂', rfl⟩
      rw [divIdeal_cons, divIdeal_cons] at heq
      have hmul_neg :
          WeierstrassCurve.Affine.CoordinateRing.XIdeal (shortWeierstrass a b).toAffine P.x * divIdeal D₁' =
          WeierstrassCurve.Affine.CoordinateRing.XIdeal (shortWeierstrass a b).toAffine P.x * divIdeal D₂' := by
        rw [← ptIdeal_neg_mul P, mul_assoc, mul_assoc, heq]
      have heq' : divIdeal D₁' = divIdeal D₂' :=
        ideal_cancel_span_singleton (WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero P.x) hmul_neg
      have hcard' : D₁'.card = n := by rw [Multiset.card_cons] at hcard; omega
      rw [ih D₁' D₂' hcard' heq']
  intro D₁ D₂ heq
  exact hind D₁.card D₁ D₂ rfl heq

/-- Helper: `divIdeal D` represents `Point.toClass (divSum D)` in `ClassGroup W.CoordinateRing`,
so `divSum D = 0` implies `divIdeal D` is principal! -/
lemma exists_generator_of_divSum_eq_zero (D : Multiset (AffPt a b)) (hsum : divSum D = 0) :
    ∃ z : (shortWeierstrass a b).toAffine.CoordinateRing,
      z ≠ 0 ∧ Ideal.span ({z} : Set _) = divIdeal D := by
  let W := (shortWeierstrass a b).toAffine
  -- Build the fractional-ideal unit `∏_{P ∈ D} XYIdeal' P.ns`:
  have hfrac : ∀ S : Multiset (AffPt a b),
      ∃ I : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ,
        (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = (divIdeal S : Ideal W.CoordinateRing) ∧
        ClassGroup.mk W.FunctionField I = (WeierstrassCurve.Affine.Point.toClass (divSum S)).toMul := by
    intro S
    induction S using Multiset.induction with
    | empty =>
      refine ⟨1, ?_, ?_⟩
      · simp [divIdeal_zero]
      · simp [divSum_zero]
    | cons P T ih =>
      obtain ⟨IT, hIT_eq, hIT_cls⟩ := ih
      let IP := WeierstrassCurve.Affine.CoordinateRing.XYIdeal' P.ns
      refine ⟨IP * IT, ?_, ?_⟩
      · rw [Units.val_mul, hIT_eq, WeierstrassCurve.Affine.CoordinateRing.XYIdeal'_eq,
          ← FractionalIdeal.coeIdeal_mul, divIdeal_cons]; rfl
      · rw [map_mul, hIT_cls, divSum_cons, map_add, toMul_add]
        congr 1
        rw [P.pt_eq_some, WeierstrassCurve.Affine.Point.toClass_some]; rfl
  obtain ⟨I, hI_eq, hI_cls⟩ := hfrac D
  rw [hsum, map_zero, toMul_zero] at hI_cls
  rcases (ClassGroup.mk_eq_one_of_coe_ideal hI_eq).mp hI_cls with ⟨z, hz0, hz_span⟩
  exact ⟨z, hz0, hz_span.symm⟩

/-- Helper: exact degree-2 and degree-3 base cases for point-sum trace equivalence. -/
lemma quotTrace_X_sub_C (x : K) :
    EllipticCoordRing.quotTrace (⟨X - C x, 0⟩ : EllipticCoordRing K 1 a b) (EllipticCoordRing.eBasis a b 2) = 2 * x ∧
    EllipticCoordRing.quotTrace (⟨X - C x, 0⟩ : EllipticCoordRing K 1 a b) (EllipticCoordRing.eBasis a b 3) = 0 := by
  let f : EllipticCoordRing K 1 a b := ⟨X - C x, 0⟩
  have hf_mon : EllipticCoordRing.IsMonicDeg f 2 := by
    refine ⟨le_rfl, ?_, ?_⟩
    · rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
      have hne : (X - C x : K[X]) ≠ 0 := X_sub_C_ne_zero x
      simp only [f, hne, ↓reduceIte, natDegree_X_sub_C, bot_le, max_eq_left]
    · unfold EllipticCoordRing.coeffE; simp [f]
  have hc0 : EllipticCoordRing.coeffE f 0 = -x := by unfold EllipticCoordRing.coeffE; simp [f]
  have hc1 : EllipticCoordRing.coeffE f 1 = 0 := by unfold EllipticCoordRing.coeffE; simp
  constructor
  · rw [EllipticCoordRing.quotTrace_X hf_mon]; simp only [Nat.sub_self, show 2 - 1 = 1 by decide, hc0, hc1]; ring
  · rw [EllipticCoordRing.quotTrace_Y hf_mon]; simp only [↓reduceIte, show 2 - 1 = 1 by decide, hc1]; ring

lemma quotTrace_Y_sub_line (ℓ μ : K) :
    EllipticCoordRing.quotTrace (⟨-(C ℓ * X + C μ), 1⟩ : EllipticCoordRing K 1 a b) (EllipticCoordRing.eBasis a b 2) = ℓ ^ 2 ∧
    EllipticCoordRing.quotTrace (⟨-(C ℓ * X + C μ), 1⟩ : EllipticCoordRing K 1 a b) (EllipticCoordRing.eBasis a b 3) = ℓ ^ 3 + 3 * μ := by
  let f : EllipticCoordRing K 1 a b := ⟨-(C ℓ * X + C μ), 1⟩
  have hf_mon : EllipticCoordRing.IsMonicDeg f 3 := by
    refine ⟨by decide, ?_, ?_⟩
    · rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
      have h1 : (1 : K[X]) ≠ 0 := one_ne_zero
      have hfst : (if (-(C ℓ * X + C μ) : K[X]) = 0 then ⊥
          else ((2 * (-(C ℓ * X + C μ) : K[X]).natDegree : ℕ) : WithBot ℕ)) ≤ (2 : ℕ) := by
        by_cases h0 : (-(C ℓ * X + C μ) : K[X]) = 0
        · rw [ite_eq_left h0]; exact bot_le
        · rw [ite_eq_right (fun e => absurd e h0)]
          have hdeg : (-(C ℓ * X + C μ) : K[X]).natDegree ≤ 1 := by
            rw [natDegree_neg]
            exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le ℓ X).trans (by simp)) (by simp))
          exact_mod_cast (by omega : 2 * (-(C ℓ * X + C μ) : K[X]).natDegree ≤ 2)
      change max (if (-(C ℓ * X + C μ) : K[X]) = 0 then ⊥
          else ((2 * (-(C ℓ * X + C μ) : K[X]).natDegree : ℕ) : WithBot ℕ))
        (if (1 : K[X]) = 0 then ⊥ else ((2 * (1 : K[X]).natDegree + 3 : ℕ) : WithBot ℕ)) = (3 : ℕ)
      rw [ite_eq_right (fun e => absurd e h1), natDegree_one, mul_zero, zero_add]
      exact max_eq_right (hfst.trans (WithBot.coe_le_coe.mpr (by decide)))
    · unfold EllipticCoordRing.coeffE; simp [f]
  have hc0 : EllipticCoordRing.coeffE f 0 = -μ := by unfold EllipticCoordRing.coeffE; simp [f]
  have hc1 : EllipticCoordRing.coeffE f 1 = 0 := by unfold EllipticCoordRing.coeffE; simp
  have hc2 : EllipticCoordRing.coeffE f 2 = -ℓ := by unfold EllipticCoordRing.coeffE; simp [f]
  constructor
  · rw [EllipticCoordRing.quotTrace_X hf_mon]; simp only [show 3 - 2 = 1 by decide, show 3 - 1 = 2 by decide, hc1, hc2]; ring
  · rw [EllipticCoordRing.quotTrace_Y hf_mon]; simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
      Nat.sub_self, show 3 - 2 = 1 by decide, show 3 - 1 = 2 by decide, hc0, hc1, hc2]; ring

/-- Helper: exact `linePolynomial` form `C ℓ * X + C (y₁ - ℓ * x₁)`. -/
lemma linePolynomial_eq_C_mul_X_add (x₁ y₁ ℓ : K) :
    WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ = C ℓ * X + C (y₁ - ℓ * x₁) := by
  unfold WeierstrassCurve.Affine.linePolynomial
  simp only [map_sub, map_mul]; ring

/-- `[ADVANCE]` **Forward Map & Point-Sum Trace Equivalence (ZERO Differentials, ZERO Residues!):**
For ANY field `K`, ANY `a, b ∈ K`, and ANY effective affine divisor `D : Multiset (AffPt a b)` with
`divSum D = 0`, there EXISTS a **UNIQUE** monic `f : EllipticCoordRing K 1 a b` of `degInf f = D.card`
such that `Ideal.span {toCoordRing a b f} = divIdeal D`, AND:
- `quotTrace f (eBasis 2) = ∑_{P ∈ D} P.x`,
- `quotTrace f (eBasis 3) = ∑_{P ∈ D} P.y`! -/
theorem exists_monic_of_divSum_eq_zero (D : Multiset (AffPt a b)) (hsum : divSum D = 0) :
    ∃ f : EllipticCoordRing K 1 a b,
      (EllipticCoordRing.normPoly f).degree = (D.card : ℕ) ∧
      EllipticCoordRing.coeffE f D.card = 1 ∧
      Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = divIdeal D ∧
      EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 2) = (D.map AffPt.x).sum ∧
      EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 3) = (D.map AffPt.y).sum := by
  let _ : IsDomain (EllipticCoordRing K 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  -- Helper: given ANY `z ≠ 0` with `span {z} = divIdeal S` and `degInf = S.card`, normalize to monic `f`:
  have hnorm : ∀ (S : Multiset (AffPt a b)) (f0 : EllipticCoordRing K 1 a b),
      (EllipticCoordRing.normPoly f0).degree = (S.card : ℕ) →
      Ideal.span ({EllipticCoordRing.toCoordRing a b f0} : Set _) = divIdeal S →
      EllipticCoordRing.quotTrace f0 (EllipticCoordRing.eBasis a b 2) = (S.map AffPt.x).sum →
      EllipticCoordRing.quotTrace f0 (EllipticCoordRing.eBasis a b 3) = (S.map AffPt.y).sum →
      ∃ f : EllipticCoordRing K 1 a b,
        (EllipticCoordRing.normPoly f).degree = (S.card : ℕ) ∧
        EllipticCoordRing.coeffE f S.card = 1 ∧
        Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = divIdeal S ∧
        EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 2) = (S.map AffPt.x).sum ∧
        EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 3) = (S.map AffPt.y).sum := by
    intro S f0 hdeg hsp htx hty
    have hlc : EllipticCoordRing.coeffE f0 S.card ≠ 0 := EllipticCoordRing.leadCoeffE_ne_zero hdeg
    let f : EllipticCoordRing K 1 a b := (EllipticCoordRing.coeffE f0 S.card)⁻¹ • f0
    have hspan_f : Ideal.span ({f} : Set _) = Ideal.span ({f0} : Set _) := by
      apply le_antisymm
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        exact ⟨algebraMap K _ (EllipticCoordRing.coeffE f0 S.card)⁻¹, by dsimp only [f]; rw [mul_comm, ← Algebra.smul_def]⟩
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        exact ⟨algebraMap K _ (EllipticCoordRing.coeffE f0 S.card), by
          dsimp only [f]; rw [mul_comm, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hlc, one_smul]⟩
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · let B := EllipticCoordRing.toBombieriCurveRing (F := K) (c_lead := 1) (a := a) (b := b) one_ne_zero
      change B.degInf ((EllipticCoordRing.coeffE f0 S.card)⁻¹ • f0) = (S.card : ℕ)
      rw [B.degInf_smul (inv_ne_zero hlc) f0]; exact hdeg
    · dsimp only [f]; rw [EllipticCoordRing.coeffE_smul, inv_mul_cancel₀ hlc]
    · rw [← hsp]
      have hmap := congrArg (Ideal.map (EllipticCoordRing.toCoordRing a b).toRingHom) hspan_f
      rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hmap
      exact hmap
    · rw [EllipticCoordRing.quotTrace_eq_of_span_eq hspan_f, htx]
    · rw [EllipticCoordRing.quotTrace_eq_of_span_eq hspan_f, hty]
  -- Strong induction on `n = D.card`:
  have hind : ∀ n : ℕ, ∀ S : Multiset (AffPt a b), S.card = n → divSum S = 0 →
      ∃ f : EllipticCoordRing K 1 a b,
        (EllipticCoordRing.normPoly f).degree = (S.card : ℕ) ∧
        EllipticCoordRing.coeffE f S.card = 1 ∧
        Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = divIdeal S ∧
        EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 2) = (S.map AffPt.x).sum ∧
        EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 3) = (S.map AffPt.y).sum := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hcard hS
      match n with
      | 0 =>
        have hS0 : S = 0 := Multiset.card_eq_zero.mp hcard
        subst hS0
        refine ⟨1, ?_, ?_, ?_, ?_, ?_⟩
        · have h1 : (1 : EllipticCoordRing K 1 a b) = algebraMap K _ 1 := (map_one _).symm
          rw [h1, EllipticCoordRing.normPoly_algebraMap, one_pow, degree_C one_ne_zero]; rfl
        · rw [← EllipticCoordRing.eBasis_zero, EllipticCoordRing.coeffE_eBasis]; simp
        · rw [map_one, Ideal.span_singleton_one, divIdeal_zero]
        · have hdeg0 : (EllipticCoordRing.normPoly (1 : EllipticCoordRing K 1 a b)).degree = (0 : ℕ) := by
            have h1 : (1 : EllipticCoordRing K 1 a b) = algebraMap K _ 1 := (map_one _).symm
            rw [h1, EllipticCoordRing.normPoly_algebraMap, one_pow, degree_C one_ne_zero]; rfl
          rw [EllipticCoordRing.quotTrace_of_degInf_zero hdeg0]; simp
        · have hdeg0 : (EllipticCoordRing.normPoly (1 : EllipticCoordRing K 1 a b)).degree = (0 : ℕ) := by
            have h1 : (1 : EllipticCoordRing K 1 a b) = algebraMap K _ 1 := (map_one _).symm
            rw [h1, EllipticCoordRing.normPoly_algebraMap, one_pow, degree_C one_ne_zero]; rfl
          rw [EllipticCoordRing.quotTrace_of_degInf_zero hdeg0]; simp
      | 1 =>
        rcases Multiset.card_eq_one.mp hcard with ⟨P, rfl⟩
        unfold divSum at hS; simp at hS
        exact absurd hS P.2
      | 2 =>
        rcases Multiset.card_eq_two.mp hcard with ⟨P, Q, rfl⟩
        have hS' : P.1 + Q.1 = 0 := by unfold divSum at hS; simpa using hS
        have hQP : Q = neg P := Subtype.ext (eq_neg_of_add_eq_zero_right hS')
        subst hQP
        let f : EllipticCoordRing K 1 a b := ⟨X - C P.x, 0⟩
        have hdeg : (EllipticCoordRing.normPoly f).degree = (({P, neg P} : Multiset (AffPt a b)).card : ℕ) := by
          rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
          have hne : (X - C P.x : K[X]) ≠ 0 := X_sub_C_ne_zero P.x
          simp only [f, hne, ↓reduceIte, natDegree_X_sub_C, bot_le, max_eq_left]; rfl
        have hsp : Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = divIdeal {P, neg P} := by
          rw [EllipticCoordRing.toCoordRing_X_sub_C]
          change WeierstrassCurve.Affine.CoordinateRing.XIdeal _ P.x = _
          rw [← ptIdeal_neg_mul P, show ({P, neg P} : Multiset (AffPt a b)) = P ::ₘ neg P ::ₘ 0 from rfl,
            divIdeal_cons, divIdeal_cons, divIdeal_zero, Ideal.mul_top, mul_comm]
        have htr := quotTrace_X_sub_C (a := a) (b := b) P.x
        refine hnorm {P, neg P} f hdeg hsp ?_ ?_
        · rw [htr.1]; simp [neg_x]; ring
        · rw [htr.2]; simp [neg_y]
      | m + 3 =>
        rcases Multiset.exists_mem_of_ne_zero (s := S) (by intro h0; rw [h0] at hcard; simp at hcard) with ⟨P, hP⟩
        rcases Multiset.exists_cons_of_mem hP with ⟨S1, rfl⟩
        have hS1_card : S1.card = m + 2 := by rw [Multiset.card_cons] at hcard; omega
        rcases Multiset.exists_mem_of_ne_zero (s := S1) (by intro h0; rw [h0] at hS1_card; simp at hS1_card) with ⟨Q, hQ⟩
        rcases Multiset.exists_cons_of_mem hQ with ⟨S', rfl⟩
        have hS'_card : S'.card = m + 1 := by rw [Multiset.card_cons] at hS1_card; omega
        by_cases hPQ0 : P.1 + Q.1 = 0
        · -- Subcase 1: `Q = -P`, so `divSum S' = 0`! Multiply IH(`S'`) by `⟨X - C P.x, 0⟩`!
          have hQP : Q = neg P := Subtype.ext (eq_neg_of_add_eq_zero_right hPQ0)
          subst hQP
          have hS'_sum : divSum S' = 0 := by
            rw [divSum_cons, divSum_cons, neg_val, ← add_assoc, add_neg_cancel, zero_add] at hS
            exact hS
          obtain ⟨f', hf'_deg, _, hf'_sp, hf'_tx, hf'_ty⟩ := ih (m + 1) (by omega) S' hS'_card hS'_sum
          let fx : EllipticCoordRing K 1 a b := ⟨X - C P.x, 0⟩
          have hfx_deg : (EllipticCoordRing.normPoly fx).degree = (2 : ℕ) := by
            rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
            have hne : (X - C P.x : K[X]) ≠ 0 := X_sub_C_ne_zero P.x
            simp only [fx, hne, ↓reduceIte, natDegree_X_sub_C, bot_le, max_eq_left]
          have hfx_ne : fx ≠ 0 := fun h0 => by
            rw [h0, EllipticCoordRing.normPoly_zero, degree_zero] at hfx_deg; exact WithBot.bot_ne_coe hfx_deg
          have hf'_ne : f' ≠ 0 := fun h0 => by
            rw [h0, EllipticCoordRing.normPoly_zero, degree_zero] at hf'_deg; exact WithBot.bot_ne_coe hf'_deg
          have hdeg : (EllipticCoordRing.normPoly (fx * f')).degree =
              (((P ::ₘ neg P ::ₘ S').card : ℕ) : WithBot ℕ) := by
            rw [EllipticCoordRing.normPoly_mul, degree_mul, hfx_deg, hf'_deg]
            simp only [Multiset.card_cons]; norm_cast; ring
          have hsp : Ideal.span ({EllipticCoordRing.toCoordRing a b (fx * f')} : Set _) =
              divIdeal (P ::ₘ neg P ::ₘ S') := by
            rw [map_mul, ← Ideal.span_singleton_mul_span_singleton,
              EllipticCoordRing.toCoordRing_X_sub_C, hf'_sp]
            change WeierstrassCurve.Affine.CoordinateRing.XIdeal _ P.x * divIdeal S' = _
            rw [← ptIdeal_neg_mul P, divIdeal_cons, divIdeal_cons, mul_comm (ptIdeal (neg P)), mul_assoc]
          have htr := quotTrace_X_sub_C (a := a) (b := b) P.x
          refine hnorm (P ::ₘ neg P ::ₘ S') (fx * f') hdeg hsp ?_ ?_
          · rw [EllipticCoordRing.quotTrace_mul hfx_ne hf'_ne, htr.1, hf'_tx]
            simp only [Multiset.map_cons, Multiset.sum_cons, neg_x]; ring
          · rw [EllipticCoordRing.quotTrace_mul hfx_ne hf'_ne, htr.2, hf'_ty]
            simp only [Multiset.map_cons, Multiset.sum_cons, neg_y]; ring
        · -- Subcase 2: `P + Q ≠ 0`! Set `R := ⟨P + Q, hPQ0⟩`, `D'' := R ::ₘ S'` (size `m + 2 < m + 3`)!
          let R : AffPt a b := ⟨P.1 + Q.1, hPQ0⟩
          have hD''_card : (R ::ₘ S').card = m + 2 := by rw [Multiset.card_cons, hS'_card]
          have hD''_sum : divSum (R ::ₘ S') = 0 := by
            rw [divSum_cons]; dsimp only [R]
            rw [divSum_cons, divSum_cons, ← add_assoc] at hS; exact hS
          obtain ⟨f'', hf''_deg, _, hf''_sp, hf''_tx, hf''_ty⟩ := ih (m + 2) (by omega) (R ::ₘ S') hD''_card hD''_sum
          -- Get principal generator `z` of `divIdeal (P ::ₘ Q ::ₘ S')` from Mathlib's `Point.toClass`!
          obtain ⟨z, hz_ne, hz_sp⟩ := exists_generator_of_divSum_eq_zero (P ::ₘ Q ::ₘ S') hS
          let f0 : EllipticCoordRing K 1 a b := (EllipticCoordRing.toCoordRing a b).symm z
          have hf0_sp : Ideal.span ({EllipticCoordRing.toCoordRing a b f0} : Set _) = divIdeal (P ::ₘ Q ::ₘ S') := by
            dsimp only [f0]; rw [AlgEquiv.apply_symm_apply]; exact hz_sp
          have hf0_ne : f0 ≠ 0 := fun h0 => hz_ne (by
            have := congrArg (EllipticCoordRing.toCoordRing a b) h0
            dsimp only [f0] at this; rwa [AlgEquiv.apply_symm_apply, map_zero] at this)
          -- Use Mathlib's `XYIdeal_mul_XYIdeal` for `(P, Q)`!
          have hxy : ¬ (P.x = Q.x ∧ P.y = (shortWeierstrass a b).toAffine.negY Q.x Q.y) := by
            rintro ⟨hx, hy⟩
            apply hPQ0
            rw [P.pt_eq_some, Q.pt_eq_some, WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy]
          have hR_eq : R.1 = WeierstrassCurve.Affine.Point.some
              ((shortWeierstrass a b).toAffine.addX P.x Q.x ((shortWeierstrass a b).toAffine.slope P.x Q.x P.y Q.y))
              ((shortWeierstrass a b).toAffine.addY P.x Q.x P.y ((shortWeierstrass a b).toAffine.slope P.x Q.x P.y Q.y))
              (WeierstrassCurve.Affine.nonsingular_add P.ns Q.ns hxy) := by
            dsimp only [R]; rw [P.pt_eq_some, Q.pt_eq_some, WeierstrassCurve.Affine.Point.add_some hxy]
          set ℓ : K := (shortWeierstrass a b).toAffine.slope P.x Q.x P.y Q.y
          have hRx : R.x = ℓ ^ 2 - P.x - Q.x := by
            dsimp only [AffPt.x]; rw [hR_eq, affPointX, shortWeierstrass_addX]; rfl
          have hRy : R.y = -(ℓ * (R.x - P.x) + P.y) := by
            dsimp only [AffPt.y]; rw [hR_eq, affPointY, shortWeierstrass_addY, hRx]; rfl
          have hQy : Q.y = ℓ * (Q.x - P.x) + P.y := by
            by_cases hxPQ : P.x = Q.x
            · have hyPQ : P.y ≠ (shortWeierstrass a b).toAffine.negY Q.x Q.y := fun hy => hxy ⟨hxPQ, hy⟩
              have hy_eq : P.y = Q.y := by
                have hsq : P.y ^ 2 = Q.y ^ 2 := by rw [P.eq_eq, Q.eq_eq, hxPQ]
                rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
                · exact h
                · exfalso; apply hyPQ; rw [shortWeierstrass_negY]; exact h
              rw [hxPQ, hy_eq]; ring
            · have hsl : ℓ = (P.y - Q.y) / (P.x - Q.x) := by
                dsimp only [ℓ]; exact WeierstrassCurve.Affine.slope_of_X_ne hxPQ
              have hne : P.x - Q.x ≠ 0 := sub_ne_zero.mpr hxPQ
              rw [hsl]; field_simp [hne]; ring
          have hideal_rel :
              WeierstrassCurve.Affine.CoordinateRing.XIdeal (shortWeierstrass a b).toAffine R.x *
                (ptIdeal P * ptIdeal Q) =
              WeierstrassCurve.Affine.CoordinateRing.YIdeal (shortWeierstrass a b).toAffine
                (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) * ptIdeal R := by
            have h := WeierstrassCurve.Affine.CoordinateRing.XYIdeal_mul_XYIdeal P.ns.1 Q.ns.1 hxy
            have hRx' : (shortWeierstrass a b).toAffine.addX P.x Q.x ℓ = R.x := by
              rw [shortWeierstrass_addX, hRx]
            have hRy' : (shortWeierstrass a b).toAffine.addY P.x Q.x P.y ℓ = R.y := by
              rw [shortWeierstrass_addY, hRy, hRx]
            dsimp only [ptIdeal]
            rwa [← hRx', ← hRy']
          let fx : EllipticCoordRing K 1 a b := ⟨X - C R.x, 0⟩
          let fy : EllipticCoordRing K 1 a b := ⟨-(C ℓ * X + C (P.y - ℓ * P.x)), 1⟩
          have hspan_prod : Ideal.span ({fx * f0} : Set _) = Ideal.span ({fy * f''} : Set _) := by
            have hW : Ideal.span ({EllipticCoordRing.toCoordRing a b (fx * f0)} : Set _) =
                Ideal.span ({EllipticCoordRing.toCoordRing a b (fy * f'')} : Set _) := by
              rw [map_mul, map_mul, ← Ideal.span_singleton_mul_span_singleton,
                ← Ideal.span_singleton_mul_span_singleton, hf0_sp, hf''_sp,
                EllipticCoordRing.toCoordRing_X_sub_C]
              have hfy : EllipticCoordRing.toCoordRing a b fy =
                  WeierstrassCurve.Affine.CoordinateRing.YClass (shortWeierstrass a b).toAffine
                    (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) := by
                dsimp only [fy]; rw [← linePolynomial_eq_C_mul_X_add, EllipticCoordRing.toCoordRing_Y_sub_line]
              rw [hfy]
              change WeierstrassCurve.Affine.CoordinateRing.XIdeal _ R.x * divIdeal (P ::ₘ Q ::ₘ S') =
                WeierstrassCurve.Affine.CoordinateRing.YIdeal _ _ * divIdeal (R ::ₘ S')
              rw [divIdeal_cons, divIdeal_cons, divIdeal_cons]
              calc WeierstrassCurve.Affine.CoordinateRing.XIdeal (shortWeierstrass a b).toAffine R.x *
                      (ptIdeal P * (ptIdeal Q * divIdeal S'))
                  = (WeierstrassCurve.Affine.CoordinateRing.XIdeal (shortWeierstrass a b).toAffine R.x *
                      (ptIdeal P * ptIdeal Q)) * divIdeal S' := by ring
                _ = (WeierstrassCurve.Affine.CoordinateRing.YIdeal (shortWeierstrass a b).toAffine
                      (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) * ptIdeal R) * divIdeal S' := by rw [hideal_rel]
                _ = _ := by ring
            have hback := congrArg (Ideal.map (EllipticCoordRing.toCoordRing a b).symm.toRingHom) hW
            rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hback
            change Ideal.span {(EllipticCoordRing.toCoordRing a b).symm _} =
              Ideal.span {(EllipticCoordRing.toCoordRing a b).symm _} at hback
            rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hback
          -- From `span {fx * f0} = span {fy * f''}`, deduce `degInf f0 = S.card` AND point-sum traces!
          have hfx_deg : (EllipticCoordRing.normPoly fx).degree = (2 : ℕ) := by
            rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
            have hne : (X - C R.x : K[X]) ≠ 0 := X_sub_C_ne_zero R.x
            simp only [fx, hne, ↓reduceIte, natDegree_X_sub_C, bot_le, max_eq_left]
          have hfy_deg : (EllipticCoordRing.normPoly fy).degree = (3 : ℕ) := by
            rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
            have h1 : (1 : K[X]) ≠ 0 := one_ne_zero
            have hfst : (if (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]) = 0 then ⊥
                else ((2 * (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]).natDegree : ℕ) : WithBot ℕ)) ≤ (2 : ℕ) := by
              by_cases h0 : (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]) = 0
              · rw [ite_eq_left h0]; exact bot_le
              · rw [ite_eq_right (fun e => absurd e h0)]
                have hdeg : (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]).natDegree ≤ 1 := by
                  rw [natDegree_neg]
                  exact (natDegree_add_le _ _).trans
                    (max_le ((natDegree_C_mul_le ℓ X).trans natDegree_X_le) (by rw [natDegree_C]; exact zero_le_one))
                exact_mod_cast (by omega : 2 * (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]).natDegree ≤ 2)
            change max (if (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]) = 0 then ⊥
                else ((2 * (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]).natDegree : ℕ) : WithBot ℕ))
              (if (1 : K[X]) = 0 then ⊥ else ((2 * (1 : K[X]).natDegree + 3 : ℕ) : WithBot ℕ)) = (3 : ℕ)
            rw [ite_eq_right (fun e => absurd e h1), natDegree_one, mul_zero, zero_add]
            exact max_eq_right (hfst.trans (WithBot.coe_le_coe.mpr (by decide)))
          have hfx_ne : fx ≠ 0 := fun h0 => by
            rw [h0, EllipticCoordRing.normPoly_zero, degree_zero] at hfx_deg; exact WithBot.bot_ne_coe hfx_deg
          have hfy_ne : fy ≠ 0 := fun h0 => by
            rw [h0, EllipticCoordRing.normPoly_zero, degree_zero] at hfy_deg; exact WithBot.bot_ne_coe hfy_deg
          have hf''_ne : f'' ≠ 0 := fun h0 => by
            rw [h0, EllipticCoordRing.normPoly_zero, degree_zero] at hf''_deg; exact WithBot.bot_ne_coe hf''_deg
          have hdeg_prod_eq : (EllipticCoordRing.normPoly (fx * f0)).degree =
              (EllipticCoordRing.normPoly (fy * f'')).degree := by
            have h1 : fx * f0 ∈ Ideal.span ({fy * f''} : Set _) := by
              rw [← hspan_prod]; exact Ideal.subset_span (Set.mem_singleton _)
            have h2 : fy * f'' ∈ Ideal.span ({fx * f0} : Set _) := by
              rw [hspan_prod]; exact Ideal.subset_span (Set.mem_singleton _)
            rcases Ideal.mem_span_singleton.mp h1 with ⟨u, hu⟩
            rcases Ideal.mem_span_singleton.mp h2 with ⟨v, hv⟩
            have huv : u * v = 1 := mul_left_cancel₀ (mul_ne_zero hfy_ne hf''_ne) (by rw [hu] at hv; linear_combination -hv)
            have hu_deg : (EllipticCoordRing.normPoly u).degree = (0 : ℕ) := by
              have hNuv : (EllipticCoordRing.normPoly u).degree + (EllipticCoordRing.normPoly v).degree = (0 : ℕ) := by
                rw [← degree_mul, ← EllipticCoordRing.normPoly_mul, huv]
                have h1' : (1 : EllipticCoordRing K 1 a b) = algebraMap K _ 1 := (map_one _).symm
                rw [h1', EllipticCoordRing.normPoly_algebraMap, one_pow, degree_C one_ne_zero]; rfl
              cases hu' : (EllipticCoordRing.normPoly u).degree with
              | bot => rw [hu', WithBot.bot_add] at hNuv; exact absurd hNuv WithBot.bot_ne_coe
              | coe nu =>
                cases hv' : (EllipticCoordRing.normPoly v).degree with
                | bot => rw [hv', WithBot.add_bot] at hNuv; exact absurd hNuv WithBot.bot_ne_coe
                | coe nv =>
                  rw [hu', hv'] at hNuv
                  have hadd : nu + nv = 0 := WithBot.coe_injective hNuv
                  exact congrArg (Nat.cast : ℕ → WithBot ℕ) (by omega)
            rw [hu, EllipticCoordRing.normPoly_mul, degree_mul, hu_deg]
            change (EllipticCoordRing.normPoly (fy * f'')).degree + 0 = _
            exact add_zero _
          have hf0_deg : (EllipticCoordRing.normPoly f0).degree =
              (((P ::ₘ Q ::ₘ S').card : ℕ) : WithBot ℕ) := by
            rw [EllipticCoordRing.normPoly_mul, degree_mul, hfx_deg,
              EllipticCoordRing.normPoly_mul, degree_mul, hfy_deg, hf''_deg] at hdeg_prod_eq
            have hNf0 : EllipticCoordRing.normPoly f0 ≠ 0 :=
              mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero f0).mp hf0_ne
            rw [degree_eq_natDegree hNf0] at hdeg_prod_eq ⊢
            have hnat : 2 + (EllipticCoordRing.normPoly f0).natDegree = 3 + (R ::ₘ S').card :=
              WithBot.coe_injective hdeg_prod_eq
            simp only [Multiset.card_cons] at hnat ⊢
            exact congrArg (Nat.cast : ℕ → WithBot ℕ) (by omega)
          have htrx_eq := EllipticCoordRing.quotTrace_eq_of_span_eq hspan_prod (EllipticCoordRing.eBasis a b 2)
          have htry_eq := EllipticCoordRing.quotTrace_eq_of_span_eq hspan_prod (EllipticCoordRing.eBasis a b 3)
          rw [EllipticCoordRing.quotTrace_mul hfx_ne hf0_ne,
            EllipticCoordRing.quotTrace_mul hfy_ne hf''_ne,
            (quotTrace_X_sub_C R.x).1, (quotTrace_Y_sub_line ℓ (P.y - ℓ * P.x)).1, hf''_tx] at htrx_eq
          rw [EllipticCoordRing.quotTrace_mul hfx_ne hf0_ne,
            EllipticCoordRing.quotTrace_mul hfy_ne hf''_ne,
            (quotTrace_X_sub_C R.x).2, (quotTrace_Y_sub_line ℓ (P.y - ℓ * P.x)).2, hf''_ty] at htry_eq
          refine hnorm (P ::ₘ Q ::ₘ S') f0 hf0_deg hf0_sp ?_ ?_
          · simp only [Multiset.map_cons, Multiset.sum_cons] at htrx_eq ⊢
            linear_combination htrx_eq - hRx
          · simp only [Multiset.map_cons, Multiset.sum_cons] at htry_eq ⊢
            linear_combination htry_eq + hRy - hQy - ℓ * hRx
  exact hind D.card D rfl hsum

/-- Helper: tangent-line inclusion `f ∈ ptIdeal Q * ptIdeal Q` when `Q.y ≠ 0`, `f(Q) = 0`,
`f(-Q) ≠ 0`, and `(X - C Q.x)^2 ∣ normPoly f` (ZERO derivatives — pure polynomial identity!). -/
lemma mem_ptIdeal_sq_of_sq_dvd_normPoly (h2 : (2 : K) ≠ 0) {Q : AffPt a b}
    (hQy : Q.y ≠ 0) {f : EllipticCoordRing K 1 a b}
    (hfnQ : EllipticCoordRing.toCoordRing a b f ∉ ptIdeal (neg Q))
    (hdvd2 : (X - C Q.x) ^ 2 ∣ EllipticCoordRing.normPoly f) :
    EllipticCoordRing.toCoordRing a b f ∈ ptIdeal Q * ptIdeal Q := by
  let W := (shortWeierstrass a b).toAffine
  set ℓ : K := (3 * Q.x ^ 2 + a) / (2 * Q.y)
  have h2y : 2 * Q.y ≠ 0 := mul_ne_zero h2 hQy
  have h2y_ℓ : 2 * Q.y * ℓ = 3 * Q.x ^ 2 + a := mul_div_cancel₀ _ h2y
  let Lpoly : K[X] := C Q.y + C ℓ * (X - C Q.x)
  -- Step 1: `Y - Lpoly(X) ∈ ptIdeal Q * ptIdeal Q`!
  have hY_sub_L : EllipticCoordRing.toCoordRing a b ⟨-Lpoly, 1⟩ ∈ ptIdeal Q * ptIdeal Q := by
    let dx : EllipticCoordRing K 1 a b := ⟨X - C Q.x, 0⟩
    let dy : EllipticCoordRing K 1 a b := ⟨-C Q.y, 1⟩
    have hdx_mem : EllipticCoordRing.toCoordRing a b dx ∈ ptIdeal Q := by
      rw [EllipticCoordRing.toCoordRing_X_sub_C]; exact Ideal.subset_span (Set.mem_insert _ _)
    have hdy_mem : EllipticCoordRing.toCoordRing a b dy ∈ ptIdeal Q := by
      rw [EllipticCoordRing.toCoordRing_Y_sub_line]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    -- Universal elliptic identity: `2 Q.y * ⟨-Lpoly, 1⟩ = (X + 2 Q.x) * dx^2 - dy^2`!
    have hid : algebraMap K (EllipticCoordRing K 1 a b) (2 * Q.y) * ⟨-Lpoly, 1⟩ =
        ⟨X + C (2 * Q.x), 0⟩ * (dx * dx) - dy * dy := by
      apply EllipticCoordRing.ext
      · change C (2 * Q.y) * (-Lpoly) + EllipticCoordRing.H 1 a b * 0 * 1 =
          ((X + C (2 * Q.x)) * ((X - C Q.x) * (X - C Q.x) + EllipticCoordRing.H 1 a b * 0 * 0) +
            EllipticCoordRing.H 1 a b * 0 * _) -
          ((-C Q.y) * (-C Q.y) + EllipticCoordRing.H 1 a b * 1 * 1)
        have hQeq : (C (Q.y ^ 2) : K[X]) = C (Q.x ^ 3 + a * Q.x + b) := congrArg C Q.eq_eq
        have h2y' : (C (2 * Q.y) * C ℓ : K[X]) = C (3 * Q.x ^ 2 + a) := by rw [← map_mul, h2y_ℓ]
        unfold Lpoly EllipticCoordRing.H
        simp only [map_add, map_mul, map_pow, map_ofNat, map_one, one_mul] at hQeq h2y' ⊢
        linear_combination -(X - C Q.x) * h2y' - hQeq
      · change C (2 * Q.y) * 1 + 0 * (-Lpoly) =
          ((X + C (2 * Q.x)) * ((X - C Q.x) * 0 + 0 * (X - C Q.x)) + 0 * _) -
          ((-C Q.y) * 1 + 1 * (-C Q.y))
        simp only [map_mul, map_ofNat]; ring
    have hmul_mem : algebraMap K W.CoordinateRing (2 * Q.y) *
        EllipticCoordRing.toCoordRing a b ⟨-Lpoly, 1⟩ ∈ ptIdeal Q * ptIdeal Q := by
      have h1 := congrArg (EllipticCoordRing.toCoordRing a b) hid
      rw [map_mul (EllipticCoordRing.toCoordRing a b), AlgEquiv.commutes,
        map_sub (EllipticCoordRing.toCoordRing a b), map_mul (EllipticCoordRing.toCoordRing a b),
        map_mul (EllipticCoordRing.toCoordRing a b), map_mul (EllipticCoordRing.toCoordRing a b)] at h1
      rw [h1]
      exact (ptIdeal Q * ptIdeal Q).sub_mem
        ((ptIdeal Q * ptIdeal Q).mul_mem_left _ (Ideal.mul_mem_mul hdx_mem hdx_mem))
        (Ideal.mul_mem_mul hdy_mem hdy_mem)
    have hinv := (ptIdeal Q * ptIdeal Q).mul_mem_left (algebraMap K W.CoordinateRing (2 * Q.y)⁻¹) hmul_mem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2y, map_one, one_mul] at hinv
  -- Step 2: `(X - C Q.x)^2 ∣ f.fst + f.snd * Lpoly` using `H(X) - Lpoly^2 = (X - C Q.x)^2 * (X + C(2 Q.x - ℓ^2))`!
  let Ppoly : K[X] := f.fst + f.snd * Lpoly
  have hHL : EllipticCoordRing.H 1 a b - Lpoly ^ 2 =
      (X - C Q.x) ^ 2 * (X + C (2 * Q.x - ℓ ^ 2)) := by
    have hQeq : (C (Q.y ^ 2) : K[X]) = C (Q.x ^ 3 + a * Q.x + b) := congrArg C Q.eq_eq
    have h2y' : (C (2 * Q.y) * C ℓ : K[X]) = C (3 * Q.x ^ 2 + a) := by rw [← map_mul, h2y_ℓ]
    unfold EllipticCoordRing.H Lpoly
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, one_mul] at hQeq h2y' ⊢
    linear_combination -hQeq - (X - C Q.x) * h2y'
  have hprod_dvd : (X - C Q.x) ^ 2 ∣ Ppoly * (f.fst - f.snd * Lpoly) := by
    have hrew : Ppoly * (f.fst - f.snd * Lpoly) =
        EllipticCoordRing.normPoly f + (EllipticCoordRing.H 1 a b - Lpoly ^ 2) * f.snd ^ 2 := by
      dsimp only [Ppoly]; unfold EllipticCoordRing.normPoly; ring
    rw [hrew, hHL]
    exact dvd_add hdvd2 (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hother_ne : (f.fst - f.snd * Lpoly).eval Q.x ≠ 0 := by
    intro h0
    apply hfnQ
    change EllipticCoordRing.toCoordRing a b f ∈
      WeierstrassCurve.Affine.CoordinateRing.XYIdeal (shortWeierstrass a b).toAffine (neg Q).x (C (neg Q).y)
    rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff (neg Q).ns.1, neg_x, neg_y]
    have hL_ev : Lpoly.eval Q.x = Q.y := by dsimp only [Lpoly]; simp
    simp only [eval_sub, eval_mul, hL_ev] at h0
    linear_combination h0
  have hcop : IsCoprime ((X - C Q.x) ^ 2) (f.fst - f.snd * Lpoly) := by
    refine IsCoprime.pow_left ?_
    exact (Polynomial.irreducible_X_sub_C Q.x).coprime_iff_not_dvd.mpr
      (fun hd => hother_ne (dvd_iff_isRoot.mp hd))
  have hP_dvd : (X - C Q.x) ^ 2 ∣ Ppoly := hcop.dvd_of_dvd_mul_right hprod_dvd
  -- Step 3: `f = ⟨Ppoly, 0⟩ + ⟨f.snd, 0⟩ * ⟨-Lpoly, 1⟩ ∈ ptIdeal Q * ptIdeal Q`!
  rcases hP_dvd with ⟨q, hq⟩
  have hf_eq : f = ⟨q, 0⟩ * (⟨X - C Q.x, 0⟩ * ⟨X - C Q.x, 0⟩) + ⟨f.snd, 0⟩ * ⟨-Lpoly, 1⟩ := by
    apply EllipticCoordRing.ext
    · change f.fst = (q * ((X - C Q.x) * (X - C Q.x) + EllipticCoordRing.H 1 a b * 0 * 0) + _) +
        (f.snd * (-Lpoly) + EllipticCoordRing.H 1 a b * 0 * 1)
      have hP : f.fst = Ppoly - f.snd * Lpoly := by dsimp only [Ppoly]; ring
      rw [hP, hq, sq]; ring
    · change f.snd = (q * ((X - C Q.x) * 0 + 0 * (X - C Q.x)) + 0 * _) + (f.snd * 1 + 0 * (-Lpoly))
      ring
  rw [hf_eq, map_add, map_mul, map_mul, map_mul, EllipticCoordRing.toCoordRing_X_sub_C]
  have hdx_mem : WeierstrassCurve.Affine.CoordinateRing.XClass W Q.x ∈ ptIdeal Q :=
    Ideal.subset_span (Set.mem_insert _ _)
  exact (ptIdeal Q * ptIdeal Q).add_mem
    ((ptIdeal Q * ptIdeal Q).mul_mem_left _ (Ideal.mul_mem_mul hdx_mem hdx_mem))
    ((ptIdeal Q * ptIdeal Q).mul_mem_left _ hY_sub_L)

/-- `[ADVANCE]` **Surjectivity / Elementary Prime-Ideal Factorization over Algebraically Closed `L`:**
For ANY algebraically closed field `L` (`2 ≠ 0`), ANY smooth `y² = x³ + a x + b` (`Δ ≠ 0`),
and ANY nonzero `f : EllipticCoordRing L 1 a b`, there EXISTS a multiset `D : Multiset (AffPt a b)`
with `Ideal.span {toCoordRing a b f} = divIdeal D`, `(normPoly f).degree = D.card`, and `divSum D = 0`! -/
theorem exists_divIdeal_eq_span {L : Type*} [Field L] [IsAlgClosed L] (h2 : (2 : L) ≠ 0)
    {a b : L} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (f : EllipticCoordRing L 1 a b) (hf : f ≠ 0) :
    ∃ D : Multiset (AffPt a b),
      Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = divIdeal D ∧
      (EllipticCoordRing.normPoly f).degree = (D.card : ℕ) ∧
      divSum D = 0 := by
  let _ : IsDomain (EllipticCoordRing L 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  let W := (shortWeierstrass a b).toAffine
  -- Helper: from any root `x₀` of `normPoly h`, construct `P : AffPt a b` with `P.x = x₀` and `toCoordRing h ∈ ptIdeal P`!
  have hex_pt_of_root : ∀ (h : EllipticCoordRing L 1 a b) (x₀ : L),
      (EllipticCoordRing.normPoly h).eval x₀ = 0 →
      ∃ P : AffPt a b, P.x = x₀ ∧ EllipticCoordRing.toCoordRing a b h ∈ ptIdeal P := by
    intro h x₀ hx₀
    -- Square root `y₀ ∈ L` of `x₀^3 + a*x₀ + b`:
    have hex_y : ∃ y₀ : L, y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b := by
      have hdeg2 : (X ^ 2 - C (x₀ ^ 3 + a * x₀ + b) : L[X]).degree = (2 : ℕ) := by
        have hlt : (C (x₀ ^ 3 + a * x₀ + b) : L[X]).degree < (X ^ 2 : L[X]).degree := by
          rw [degree_X_pow]; exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
        rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt (by rwa [degree_neg]), degree_X_pow]
      obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root (X ^ 2 - C (x₀ ^ 3 + a * x₀ + b) : L[X])
        (by rw [hdeg2]; intro he; exact absurd (WithBot.coe_injective he) (by decide))
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy₀
      exact ⟨y₀, hy₀⟩
    obtain ⟨y₀, hy₀⟩ := hex_y
    have hprod0 : (h.fst.eval x₀ + y₀ * h.snd.eval x₀) * (h.fst.eval x₀ + (-y₀) * h.snd.eval x₀) = 0 := by
      unfold EllipticCoordRing.normPoly EllipticCoordRing.H at hx₀
      simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_C, eval_X, one_mul, ← hy₀] at hx₀
      linear_combination hx₀
    rcases mul_eq_zero.mp hprod0 with hpos | hneg
    · have hns : W.Nonsingular x₀ y₀ :=
        (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
          ((shortWeierstrass_equation_iff a b x₀ y₀).mpr hy₀)
      let P : AffPt a b := ⟨WeierstrassCurve.Affine.Point.some x₀ y₀ hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩
      refine ⟨P, rfl, (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff P.ns.1 h).mpr hpos⟩
    · have hy₀' : (-y₀) ^ 2 = x₀ ^ 3 + a * x₀ + b := by simpa [neg_sq] using hy₀
      have hns : W.Nonsingular x₀ (-y₀) :=
        (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
          ((shortWeierstrass_equation_iff a b x₀ (-y₀)).mpr hy₀')
      let P : AffPt a b := ⟨WeierstrassCurve.Affine.Point.some x₀ (-y₀) hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩
      refine ⟨P, rfl, (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff P.ns.1 h).mpr hneg⟩
  -- Core single-state strong induction on `n`:
  -- for every `Q : AffPt a b` and `h` with `degInf h = n + 1` and `toCoordRing h ∈ ptIdeal Q`,
  -- `∃ D` of card `n` with `span {toCoordRing h} = ptIdeal Q * divIdeal D`!
  have hind : ∀ n : ℕ, ∀ (Q : AffPt a b) (h : EllipticCoordRing L 1 a b),
      (EllipticCoordRing.normPoly h).degree = ((n + 1 : ℕ) : WithBot ℕ) →
      EllipticCoordRing.toCoordRing a b h ∈ ptIdeal Q →
      ∃ D : Multiset (AffPt a b), D.card = n ∧
        Ideal.span ({EllipticCoordRing.toCoordRing a b h} : Set _) = ptIdeal Q * divIdeal D := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Q h hdeg hQ
      match n with
      | 0 =>
        exact absurd hdeg (EllipticCoordRing.degInf_ne_one one_ne_zero h)
      | 1 =>
        -- `degInf h = 2`: `h.snd = 0` and `h.fst = c * (X - C Q.x)`!
        have hsnd0 : h.snd = 0 := by
          by_contra hs
          rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero h] at hdeg
          have hle := le_max_right (if h.fst = 0 then ⊥ else ((2 * h.fst.natDegree : ℕ) : WithBot ℕ))
            (if h.snd = 0 then ⊥ else ((2 * h.snd.natDegree + 3 : ℕ) : WithBot ℕ))
          rw [hdeg, ite_eq_right (fun e => absurd e hs)] at hle
          have : 2 * h.snd.natDegree + 3 ≤ 2 := by exact_mod_cast hle
          omega
        have hfst_deg : h.fst.natDegree = 1 := by
          rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero h, ite_eq_left hsnd0, max_eq_left bot_le] at hdeg
          have hfst_ne : h.fst ≠ 0 := fun h0 => by rw [ite_eq_left h0] at hdeg; exact WithBot.bot_ne_coe hdeg
          rw [ite_eq_right (fun e => absurd e hfst_ne)] at hdeg
          have : 2 * h.fst.natDegree = 2 := WithBot.coe_injective hdeg
          omega
        have hev0 : h.fst.eval Q.x = 0 := by
          have := (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1 h).mp hQ
          rw [hsnd0, eval_zero, mul_zero, add_zero] at this; exact this
        rcases dvd_iff_isRoot.mpr hev0 with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hq; rw [hq, natDegree_zero] at hfst_deg; omega
        have hq_deg : q.natDegree = 0 := by
          have := congrArg natDegree hq
          rw [hfst_deg, natDegree_mul (X_sub_C_ne_zero Q.x) hq_ne, natDegree_X_sub_C] at this; omega
        have hq_eq : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
        have hq0_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hq_eq, h0, map_zero])
        have hh_eq : h = algebraMap L _ (q.coeff 0) * ⟨X - C Q.x, 0⟩ := by
          apply EllipticCoordRing.ext
          · change h.fst = C (q.coeff 0) * (X - C Q.x) + EllipticCoordRing.H 1 a b * 0 * 0
            rw [hq]; conv_lhs => rw [hq_eq]
            ring
          · change h.snd = C (q.coeff 0) * 0 + 0 * (X - C Q.x); rw [hsnd0]; ring
        refine ⟨{neg Q}, by simp, ?_⟩
        rw [show ({neg Q} : Multiset (AffPt a b)) = neg Q ::ₘ 0 from rfl,
          divIdeal_cons, divIdeal_zero, Ideal.mul_top, mul_comm, ptIdeal_neg_mul Q,
          hh_eq, map_mul, AlgEquiv.commutes, EllipticCoordRing.toCoordRing_X_sub_C]
        change Ideal.span ({algebraMap L W.CoordinateRing (q.coeff 0) *
          WeierstrassCurve.Affine.CoordinateRing.XClass W Q.x} : Set _) =
          Ideal.span ({WeierstrassCurve.Affine.CoordinateRing.XClass W Q.x} : Set _)
        apply le_antisymm
        · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
          exact ⟨algebraMap L _ (q.coeff 0), mul_comm _ _⟩
        · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
          exact ⟨algebraMap L _ (q.coeff 0)⁻¹, by
            rw [mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq0_ne, map_one, one_mul]⟩
      | k + 2 =>
        -- `degInf h = k + 3 ≥ 3`, `h(Q) = 0`, so `(X - C Q.x) ∣ normPoly h` with quotient `r` of degree `k + 2 ≥ 2`!
        have hNh_ev : (EllipticCoordRing.normPoly h).eval Q.x = 0 := by
          have h1 := (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1 h).mp hQ
          unfold EllipticCoordRing.normPoly EllipticCoordRing.H
          simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_C, eval_X, one_mul, ← Q.eq_eq]
          linear_combination (h.fst.eval Q.x - Q.y * h.snd.eval Q.x) * h1
        rcases dvd_iff_isRoot.mpr hNh_ev with ⟨r, hr⟩
        have hNh_ne : EllipticCoordRing.normPoly h ≠ 0 := fun h0 => by
          rw [h0, degree_zero] at hdeg; exact WithBot.bot_ne_coe hdeg
        have hr_ne : r ≠ 0 := fun h0 => hNh_ne (by rw [hr, h0, mul_zero])
        have hr_deg : r.degree = ((k + 2 : ℕ) : WithBot ℕ) := by
          have hd := congrArg degree hr
          rw [hdeg, degree_mul, degree_X_sub_C, degree_eq_natDegree hr_ne] at hd
          have hnat : 1 + r.natDegree = k + 3 := WithBot.coe_injective hd.symm
          rw [degree_eq_natDegree hr_ne]
          exact congrArg (Nat.cast : ℕ → WithBot ℕ) (by omega)
        obtain ⟨x₁, hx₁⟩ := IsAlgClosed.exists_root r
          (by rw [hr_deg]; intro he; have : k + 2 = 0 := WithBot.coe_injective (he.trans WithBot.coe_zero.symm); omega)
        -- Helper for factoring via `(X - C x_R) * h = (Y - ℓ) * h'` when `toCoordRing h ∈ ptIdeal P * ptIdeal Q` and `P + Q ≠ 0`!
        have hstep_line : ∀ (P : AffPt a b), P.1 + Q.1 ≠ 0 →
            EllipticCoordRing.toCoordRing a b h ∈ ptIdeal P * ptIdeal Q →
            ∃ D : Multiset (AffPt a b), D.card = k + 2 ∧
              Ideal.span ({EllipticCoordRing.toCoordRing a b h} : Set _) = ptIdeal Q * divIdeal D := by
          intro P hPQ_ne hmemPQ
          let R : AffPt a b := ⟨P.1 + Q.1, hPQ_ne⟩
          have hxy : ¬ (P.x = Q.x ∧ P.y = W.negY Q.x Q.y) := by
            rintro ⟨hx, hy⟩; apply hPQ_ne
            rw [P.pt_eq_some, Q.pt_eq_some, WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy]
          set ℓ : L := W.slope P.x Q.x P.y Q.y
          have hR_eq : R.1 = WeierstrassCurve.Affine.Point.some (W.addX P.x Q.x ℓ) (W.addY P.x Q.x P.y ℓ)
              (WeierstrassCurve.Affine.nonsingular_add P.ns Q.ns hxy) := by
            dsimp only [R]; rw [P.pt_eq_some, Q.pt_eq_some, WeierstrassCurve.Affine.Point.add_some hxy]
          have hRx' : W.addX P.x Q.x ℓ = R.x := by dsimp only [AffPt.x]; rw [hR_eq]; rfl
          have hRy' : W.addY P.x Q.x P.y ℓ = R.y := by dsimp only [AffPt.y]; rw [hR_eq]; rfl
          have hrel : WeierstrassCurve.Affine.CoordinateRing.XIdeal W R.x * (ptIdeal P * ptIdeal Q) =
              WeierstrassCurve.Affine.CoordinateRing.YIdeal W (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) * ptIdeal R := by
            have h' := WeierstrassCurve.Affine.CoordinateRing.XYIdeal_mul_XYIdeal P.ns.1 Q.ns.1 hxy
            dsimp only [ptIdeal]; rwa [← hRx', ← hRy']
          have hxh_mem : WeierstrassCurve.Affine.CoordinateRing.XClass W R.x *
              EllipticCoordRing.toCoordRing a b h ∈
              WeierstrassCurve.Affine.CoordinateRing.YIdeal W (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) * ptIdeal R := by
            rw [← hrel]
            exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hmemPQ
          rcases mem_span_singleton_mul_iff.mp hxh_mem with ⟨z', hz'_mem, hz'_eq⟩
          let h' : EllipticCoordRing L 1 a b := (EllipticCoordRing.toCoordRing a b).symm z'
          have hh'_mem : EllipticCoordRing.toCoordRing a b h' ∈ ptIdeal R := by
            dsimp only [h']; rwa [AlgEquiv.apply_symm_apply]
          let fx : EllipticCoordRing L 1 a b := ⟨X - C R.x, 0⟩
          let fy : EllipticCoordRing L 1 a b := ⟨-(C ℓ * X + C (P.y - ℓ * P.x)), 1⟩
          have hmul_eq : fx * h = fy * h' := by
            apply (EllipticCoordRing.toCoordRing a b).injective
            rw [map_mul, map_mul, EllipticCoordRing.toCoordRing_X_sub_C]
            have hfy : EllipticCoordRing.toCoordRing a b fy =
                WeierstrassCurve.Affine.CoordinateRing.YClass W (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) := by
              dsimp only [fy]; rw [← linePolynomial_eq_C_mul_X_add, EllipticCoordRing.toCoordRing_Y_sub_line]
            rw [hfy]
            dsimp only [h']; rw [AlgEquiv.apply_symm_apply]; exact hz'_eq
          have hfx_deg : (EllipticCoordRing.normPoly fx).degree = (2 : ℕ) := by
            rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
            have hne : (X - C R.x : L[X]) ≠ 0 := X_sub_C_ne_zero R.x
            simp only [fx, hne, ↓reduceIte, natDegree_X_sub_C, bot_le, max_eq_left]
          have hfy_deg : (EllipticCoordRing.normPoly fy).degree = (3 : ℕ) := by
            rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
            have h1 : (1 : L[X]) ≠ 0 := one_ne_zero
            have hfst : (if (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]) = 0 then ⊥
                else ((2 * (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]).natDegree : ℕ) : WithBot ℕ)) ≤ (2 : ℕ) := by
              by_cases h0 : (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]) = 0
              · rw [ite_eq_left h0]; exact bot_le
              · rw [ite_eq_right (fun e => absurd e h0)]
                have hdeg' : (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]).natDegree ≤ 1 := by
                  rw [natDegree_neg]
                  exact (natDegree_add_le _ _).trans
                    (max_le ((natDegree_C_mul_le ℓ X).trans natDegree_X_le) (by rw [natDegree_C]; exact zero_le_one))
                exact_mod_cast (by omega : 2 * (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]).natDegree ≤ 2)
            change max (if (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]) = 0 then ⊥
                else ((2 * (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]).natDegree : ℕ) : WithBot ℕ))
              (if (1 : L[X]) = 0 then ⊥ else ((2 * (1 : L[X]).natDegree + 3 : ℕ) : WithBot ℕ)) = (3 : ℕ)
            rw [ite_eq_right (fun e => absurd e h1), natDegree_one, mul_zero, zero_add]
            exact max_eq_right (hfst.trans (WithBot.coe_le_coe.mpr (by decide)))
          have hh'_deg : (EllipticCoordRing.normPoly h').degree = ((k + 1 + 1 : ℕ) : WithBot ℕ) := by
            have hd := congrArg (fun u => (EllipticCoordRing.normPoly u).degree) hmul_eq
            rw [EllipticCoordRing.normPoly_mul, degree_mul, hfx_deg, hdeg,
              EllipticCoordRing.normPoly_mul, degree_mul, hfy_deg] at hd
            cases h'd : (EllipticCoordRing.normPoly h').degree with
            | bot => rw [h'd, WithBot.add_bot] at hd; exact absurd hd WithBot.coe_ne_bot
            | coe d' =>
              rw [h'd] at hd
              have hnat : 2 + (k + 2 + 1) = 3 + d' := WithBot.coe_injective hd
              exact congrArg (Nat.cast : ℕ → WithBot ℕ) (by omega)
          obtain ⟨D', hD'_card, hD'_sp⟩ := ih (k + 1) (by omega) R h' hh'_deg hh'_mem
          refine ⟨P ::ₘ D', by rw [Multiset.card_cons, hD'_card], ?_⟩
          have hmul_sp : WeierstrassCurve.Affine.CoordinateRing.XIdeal W R.x *
              Ideal.span ({EllipticCoordRing.toCoordRing a b h} : Set _) =
              WeierstrassCurve.Affine.CoordinateRing.XIdeal W R.x * (ptIdeal Q * divIdeal (P ::ₘ D')) := by
            calc WeierstrassCurve.Affine.CoordinateRing.XIdeal W R.x *
                  Ideal.span ({EllipticCoordRing.toCoordRing a b h} : Set _)
                = Ideal.span ({EllipticCoordRing.toCoordRing a b (fx * h)} : Set _) := by
                  rw [map_mul, EllipticCoordRing.toCoordRing_X_sub_C, ← Ideal.span_singleton_mul_span_singleton]; rfl
              _ = Ideal.span ({EllipticCoordRing.toCoordRing a b (fy * h')} : Set _) := by rw [hmul_eq]
              _ = WeierstrassCurve.Affine.CoordinateRing.YIdeal W (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) *
                  Ideal.span ({EllipticCoordRing.toCoordRing a b h'} : Set _) := by
                  rw [map_mul, ← Ideal.span_singleton_mul_span_singleton]
                  have hfy : EllipticCoordRing.toCoordRing a b fy =
                      WeierstrassCurve.Affine.CoordinateRing.YClass W (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) := by
                    dsimp only [fy]; rw [← linePolynomial_eq_C_mul_X_add, EllipticCoordRing.toCoordRing_Y_sub_line]
                  rw [hfy]; rfl
              _ = WeierstrassCurve.Affine.CoordinateRing.YIdeal W (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) *
                  (ptIdeal R * divIdeal D') := by rw [hD'_sp]
              _ = (WeierstrassCurve.Affine.CoordinateRing.XIdeal W R.x * (ptIdeal P * ptIdeal Q)) * divIdeal D' := by
                  rw [← mul_assoc, ← hrel]
              _ = _ := by rw [divIdeal_cons]; ring
          exact ideal_cancel_span_singleton (WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero R.x) hmul_sp
        -- Helper for dividing out `(X - C Q.x)` when `(X - C Q.x) ∣ h.fst` and `(X - C Q.x) ∣ h.snd`!
        have hstep_divX : (X - C Q.x ∣ h.fst) → (X - C Q.x ∣ h.snd) →
            ∃ D : Multiset (AffPt a b), D.card = k + 2 ∧
              Ideal.span ({EllipticCoordRing.toCoordRing a b h} : Set _) = ptIdeal Q * divIdeal D := by
          rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
          let h' : EllipticCoordRing L 1 a b := ⟨q₁, q₂⟩
          let fx : EllipticCoordRing L 1 a b := ⟨X - C Q.x, 0⟩
          have hh_eq : h = fx * h' := by
            apply EllipticCoordRing.ext
            · change h.fst = (X - C Q.x) * q₁ + EllipticCoordRing.H 1 a b * 0 * q₂; rw [hq₁]; ring
            · change h.snd = (X - C Q.x) * q₂ + 0 * q₁; rw [hq₂]; ring
          have hfx_deg : (EllipticCoordRing.normPoly fx).degree = (2 : ℕ) := by
            rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
            have hne : (X - C Q.x : L[X]) ≠ 0 := X_sub_C_ne_zero Q.x
            simp only [fx, hne, ↓reduceIte, natDegree_X_sub_C, bot_le, max_eq_left]
          have hh'_deg : (EllipticCoordRing.normPoly h').degree = ((k + 1 : ℕ) : WithBot ℕ) := by
            have hd := congrArg (fun u => (EllipticCoordRing.normPoly u).degree) hh_eq
            rw [hdeg, EllipticCoordRing.normPoly_mul, degree_mul, hfx_deg] at hd
            cases h'd : (EllipticCoordRing.normPoly h').degree with
            | bot => rw [h'd, WithBot.add_bot] at hd; exact absurd hd WithBot.coe_ne_bot
            | coe d' =>
              rw [h'd] at hd
              have hnat : k + 2 + 1 = 2 + d' := WithBot.coe_injective hd
              exact congrArg (Nat.cast : ℕ → WithBot ℕ) (by omega)
          have hk_pos : 1 ≤ k := by
            by_contra hk0
            have hk' : k = 0 := by omega
            rw [hk'] at hh'_deg
            exact EllipticCoordRing.degInf_ne_one one_ne_zero h' hh'_deg
          obtain ⟨x', hx'⟩ := IsAlgClosed.exists_root (EllipticCoordRing.normPoly h')
            (by rw [hh'_deg]; intro he; have : k + 1 = 0 := WithBot.coe_injective (he.trans WithBot.coe_zero.symm); omega)
          obtain ⟨P', _, hP'_mem⟩ := hex_pt_of_root h' x' hx'
          obtain ⟨D', hD'_card, hD'_sp⟩ := ih k (by omega) P' h' hh'_deg hP'_mem
          refine ⟨neg Q ::ₘ P' ::ₘ D', by simp [hD'_card], ?_⟩
          rw [hh_eq, map_mul, ← Ideal.span_singleton_mul_span_singleton,
            EllipticCoordRing.toCoordRing_X_sub_C, hD'_sp]
          change WeierstrassCurve.Affine.CoordinateRing.XIdeal W Q.x * (ptIdeal P' * divIdeal D') = _
          rw [← ptIdeal_neg_mul Q, divIdeal_cons, divIdeal_cons]; ring
        -- Split on `x₁ ≠ Q.x` vs `x₁ = Q.x`:
        by_cases hx1 : x₁ = Q.x
        · subst x₁
          -- `(X - C Q.x)^2 ∣ normPoly h`!
          have hdvd2 : (X - C Q.x) ^ 2 ∣ EllipticCoordRing.normPoly h := by
            rcases dvd_iff_isRoot.mpr hx₁ with ⟨s, hs⟩
            exact ⟨s, by rw [hr, hs, sq]; ring⟩
          by_cases hQy : Q.y = 0
          · -- 2-torsion point `(Q.x, 0)`: smoothness `3 Q.x^2 + a ≠ 0` forces `(X - C Q.x) ∣ h.fst` and `∣ h.snd`!
            have hf0 : h.fst.eval Q.x = 0 := by
              have := (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1 h).mp hQ
              rw [hQy, zero_mul, add_zero] at this; exact this
            have hdvd_f : X - C Q.x ∣ h.fst := dvd_iff_isRoot.mpr hf0
            have hdvd_f2 : (X - C Q.x) ^ 2 ∣ h.fst ^ 2 := pow_dvd_pow_of_dvd hdvd_f 2
            have hdvd_Hg2 : (X - C Q.x) ^ 2 ∣ EllipticCoordRing.H 1 a b * h.snd ^ 2 := by
              have hrew : EllipticCoordRing.H 1 a b * h.snd ^ 2 = h.fst ^ 2 - EllipticCoordRing.normPoly h := by
                unfold EllipticCoordRing.normPoly; ring
              rw [hrew]; exact dvd_sub hdvd_f2 hdvd2
            have hH0 : Q.x ^ 3 + a * Q.x + b = 0 := by have := Q.eq_eq; rw [hQy] at this; linear_combination -this
            have hH_decomp : EllipticCoordRing.H 1 a b =
                (X - C Q.x) * (X ^ 2 + C Q.x * X + C (Q.x ^ 2 + a)) := by
              unfold EllipticCoordRing.H
              have hC0 : C (Q.x ^ 3 + a * Q.x + b) = (0 : L[X]) := by rw [hH0, map_zero]
              simp only [map_add, map_mul, map_pow, map_one, one_mul] at hC0 ⊢
              linear_combination hC0
            have hquad_ne : (X ^ 2 + C Q.x * X + C (Q.x ^ 2 + a)).eval Q.x ≠ 0 := by
              have hderiv := smooth_cubic_deriv_ne_zero hΔ hH0
              simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X]
              convert hderiv using 1; ring
            have hdvd_g2 : X - C Q.x ∣ h.snd ^ 2 := by
              rw [hH_decomp, sq, mul_assoc] at hdvd_Hg2
              rcases hdvd_Hg2 with ⟨t, ht⟩
              have ht' : (X ^ 2 + C Q.x * X + C (Q.x ^ 2 + a)) * h.snd ^ 2 = (X - C Q.x) * t :=
                mul_left_cancel₀ (X_sub_C_ne_zero Q.x) (by linear_combination ht)
              have hev := congrArg (eval Q.x) ht'
              simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at hev
              have hg0 : (h.snd ^ 2).eval Q.x = 0 := (mul_eq_zero.mp hev).resolve_left hquad_ne
              exact dvd_iff_isRoot.mpr hg0
            have hdvd_g : X - C Q.x ∣ h.snd := by
              have hg0 : h.snd.eval Q.x = 0 := by
                have := dvd_iff_isRoot.mp hdvd_g2; rw [IsRoot, eval_pow] at this; exact eq_zero_of_pow_eq_zero this
              exact dvd_iff_isRoot.mpr hg0
            exact hstep_divX hdvd_f hdvd_g
          · -- `Q.y ≠ 0`: split on whether `h(-Q) = 0` or `h(-Q) ≠ 0`!
            by_cases hfnQ : EllipticCoordRing.toCoordRing a b h ∈ ptIdeal (neg Q)
            · have h1 := (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1 h).mp hQ
              have h2' := (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff (neg Q).ns.1 h).mp hfnQ
              rw [neg_x, neg_y] at h2'
              have hf0 : h.fst.eval Q.x = 0 :=
                (mul_eq_zero.mp (by linear_combination h1 + h2' : (2 : L) * h.fst.eval Q.x = 0)).resolve_left h2
              have hg0 : h.snd.eval Q.x = 0 :=
                (mul_eq_zero.mp (by linear_combination h1 - hf0 : Q.y * h.snd.eval Q.x = 0)).resolve_left hQy
              exact hstep_divX (dvd_iff_isRoot.mpr hf0) (dvd_iff_isRoot.mpr hg0)
            · -- `Q.y ≠ 0`, `h(Q) = 0`, `h(-Q) ≠ 0`, `(X - C Q.x)^2 ∣ normPoly h` ⇒ `h ∈ ptIdeal Q * ptIdeal Q`!
              have hmemQQ : EllipticCoordRing.toCoordRing a b h ∈ ptIdeal Q * ptIdeal Q :=
                mem_ptIdeal_sq_of_sq_dvd_normPoly h2 hQy hfnQ hdvd2
              have hQQ_ne : Q.1 + Q.1 ≠ 0 := by
                rw [Q.pt_eq_some]
                have hne_neg : Q.y ≠ W.negY Q.x Q.y := by
                  rw [shortWeierstrass_negY]; intro he; exact (mul_eq_zero.mp (by linear_combination he : (2 : L) * Q.y = 0)).elim h2 hQy
                rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hne_neg]
                exact WeierstrassCurve.Affine.Point.some_ne_zero _
              exact hstep_line Q hQQ_ne hmemQQ
        · -- `x₁ ≠ Q.x`: pick `P` with `P.x = x₁`, `h(P) = 0`, `P + Q ≠ 0`, comaximal `ptIdeal P` & `ptIdeal Q`!
          have hNh_x1 : (EllipticCoordRing.normPoly h).eval x₁ = 0 := by
            rw [hr, eval_mul, hx₁, mul_zero]
          obtain ⟨P, hPx, hP_mem⟩ := hex_pt_of_root h x₁ hNh_x1
          have hPQ_ne : P.1 + Q.1 ≠ 0 := by
            rw [P.pt_eq_some, Q.pt_eq_some]
            have hx_ne : P.x ≠ Q.x := by rw [hPx]; exact hx1
            rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne]
            exact WeierstrassCurve.Affine.Point.some_ne_zero _
          have hcop : IsCoprime (ptIdeal P) (ptIdeal Q) := by
            rw [Ideal.isCoprime_iff_exists]
            have hne : Q.x - P.x ≠ 0 := sub_ne_zero.mpr (by rw [hPx]; exact Ne.symm hx1)
            let c : W.CoordinateRing := algebraMap L W.CoordinateRing (Q.x - P.x)⁻¹
            refine ⟨c * WeierstrassCurve.Affine.CoordinateRing.XClass W P.x,
              (ptIdeal P).mul_mem_left c (Ideal.subset_span (Set.mem_insert _ _)),
              -(c * WeierstrassCurve.Affine.CoordinateRing.XClass W Q.x),
              (ptIdeal Q).neg_mem ((ptIdeal Q).mul_mem_left c (Ideal.subset_span (Set.mem_insert _ _))), ?_⟩
            rw [← EllipticCoordRing.toCoordRing_X_sub_C, ← EllipticCoordRing.toCoordRing_X_sub_C]
            have hsub : EllipticCoordRing.toCoordRing a b ⟨X - C P.x, 0⟩ -
                EllipticCoordRing.toCoordRing a b ⟨X - C Q.x, 0⟩ =
                algebraMap L W.CoordinateRing (Q.x - P.x) := by
              rw [← map_sub, ← AlgEquiv.commutes (EllipticCoordRing.toCoordRing a b)]
              congr 1; apply EllipticCoordRing.ext
              · change (X - C P.x) - (X - C Q.x) = C (Q.x - P.x); rw [map_sub]; ring
              · change (0 : L[X]) - 0 = 0; ring
            calc c * EllipticCoordRing.toCoordRing a b ⟨X - C P.x, 0⟩ +
                  -(c * EllipticCoordRing.toCoordRing a b ⟨X - C Q.x, 0⟩)
                = c * (EllipticCoordRing.toCoordRing a b ⟨X - C P.x, 0⟩ -
                    EllipticCoordRing.toCoordRing a b ⟨X - C Q.x, 0⟩) := by ring
              _ = algebraMap L W.CoordinateRing ((Q.x - P.x)⁻¹ * (Q.x - P.x)) := by rw [hsub, map_mul]
              _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
          have hmemPQ : EllipticCoordRing.toCoordRing a b h ∈ ptIdeal P * ptIdeal Q := by
            rw [Ideal.mul_eq_inf_of_isCoprime hcop]; exact ⟨hP_mem, hQ⟩
          exact hstep_line P hPQ_ne hmemPQ
  -- Finish for arbitrary nonzero `f`:
  have hNf_ne : EllipticCoordRing.normPoly f ≠ 0 := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero f).mp hf
  set d := (EllipticCoordRing.normPoly f).natDegree
  have hdeg : (EllipticCoordRing.normPoly f).degree = (d : ℕ) := degree_eq_natDegree hNf_ne
  by_cases hd0 : d = 0
  · refine ⟨0, ?_, by simpa [hd0] using hdeg, divSum_zero⟩
    set c0 : L := EllipticCoordRing.coeffE f 0
    have hlc : c0 ≠ 0 := EllipticCoordRing.leadCoeffE_ne_zero (hd0 ▸ hdeg)
    have hf_eq : f = algebraMap L _ c0 := by
      have hsum := EllipticCoordRing.eq_sum_coeffE_of_degInf_le (u := f) (M := 0) (hd0 ▸ hdeg).le
      have hset : (Finset.range 1).erase 1 = {0} := by decide
      rw [hset, Finset.sum_singleton, EllipticCoordRing.eBasis_zero, Algebra.smul_def, mul_one] at hsum
      exact hsum
    rw [divIdeal_zero, hf_eq, AlgEquiv.commutes, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    exact ⟨algebraMap L _ c0⁻¹, by rw [← map_mul, mul_inv_cancel₀ hlc, map_one]⟩
  · have hd_pos : 1 ≤ d := by omega
    obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root (EllipticCoordRing.normPoly f)
      (by rw [hdeg]; intro he; exact absurd (WithBot.coe_injective he) (by omega))
    obtain ⟨P, _, hP_mem⟩ := hex_pt_of_root f x₀ hx₀
    have hd_succ : (EllipticCoordRing.normPoly f).degree = ((d - 1 + 1 : ℕ) : WithBot ℕ) := by
      rw [hdeg, Nat.sub_add_cancel hd_pos]
    obtain ⟨D', hD'_card, hD'_sp⟩ := hind (d - 1) P f hd_succ hP_mem
    let D : Multiset (AffPt a b) := P ::ₘ D'
    have hD_sp : Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = divIdeal D := by
      dsimp only [D]; rw [divIdeal_cons, hD'_sp]
    have hD_card : D.card = d := by dsimp only [D]; rw [Multiset.card_cons, hD'_card]; omega
    -- Deduce `divSum D = 0` from `Point.toClass_eq_zero`!
    have hD_sum : divSum D = 0 := by
      rw [← WeierstrassCurve.Affine.Point.toClass_eq_zero]
      have hfrac : ∀ S : Multiset (AffPt a b),
          ∃ I : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ,
            (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = (divIdeal S : Ideal W.CoordinateRing) ∧
            ClassGroup.mk W.FunctionField I = (WeierstrassCurve.Affine.Point.toClass (divSum S)).toMul := by
        intro S
        induction S using Multiset.induction with
        | empty => exact ⟨1, by simp [divIdeal_zero], by simp [divSum_zero]⟩
        | cons Q T ih =>
          obtain ⟨IT, hIT_eq, hIT_cls⟩ := ih
          refine ⟨WeierstrassCurve.Affine.CoordinateRing.XYIdeal' Q.ns * IT, ?_, ?_⟩
          · rw [Units.val_mul, hIT_eq, WeierstrassCurve.Affine.CoordinateRing.XYIdeal'_eq,
              ← FractionalIdeal.coeIdeal_mul, divIdeal_cons]; rfl
          · rw [map_mul, hIT_cls, divSum_cons, map_add, toMul_add]
            congr 1; rw [Q.pt_eq_some, WeierstrassCurve.Affine.Point.toClass_some]; rfl
      obtain ⟨ID, hID_eq, hID_cls⟩ := hfrac D
      have hmk1 : ClassGroup.mk W.FunctionField ID = 1 :=
        (ClassGroup.mk_eq_one_of_coe_ideal hID_eq).mpr
          ⟨EllipticCoordRing.toCoordRing a b f,
            fun h0 => hf ((EllipticCoordRing.toCoordRing a b).injective (by rwa [map_zero])), hD_sp.symm⟩
      exact Additive.toMul.injective (by rw [← hID_cls, hmk1, toMul_zero])
    exact ⟨D, hD_sp, hD_card ▸ hdeg, hD_sum⟩

end AffPt

/-! ### 4C. Frobenius Descent, Exact Bijection `FrobInvDiv_d ≃ {(Q, f)}`, & Vanishing `c_d = 0` -/

section FrobeniusDescentAndBijection

open Polynomial

/-- Base-change ring homomorphism `EllipticCoordRing K 1 a b →+* EllipticCoordRing K' 1 (φ a) (φ b)`
induced by any field homomorphism `φ : K →+* K'`. -/
noncomputable def EllipticCoordRing.mapRingHom {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') (a b : K) :
    EllipticCoordRing K 1 a b →+* EllipticCoordRing K' 1 (φ a) (φ b) where
  toFun u := ⟨u.fst.map φ, u.snd.map φ⟩
  map_one' := by
    apply EllipticCoordRing.ext
    · change (1 : K[X]).map φ = 1; simp
    · change (0 : K[X]).map φ = 0; simp
  map_mul' u v := by
    apply EllipticCoordRing.ext
    · change (u.fst * v.fst + EllipticCoordRing.H 1 a b * u.snd * v.snd).map φ =
        u.fst.map φ * v.fst.map φ + EllipticCoordRing.H 1 (φ a) (φ b) * u.snd.map φ * v.snd.map φ
      have hH : (EllipticCoordRing.H 1 a b).map φ = EllipticCoordRing.H 1 (φ a) (φ b) := by
        unfold EllipticCoordRing.H; simp
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, hH]
    · change (u.fst * v.snd + u.snd * v.fst).map φ =
        u.fst.map φ * v.snd.map φ + u.snd.map φ * v.fst.map φ
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
  map_zero' := by
    apply EllipticCoordRing.ext
    · change (0 : K[X]).map φ = 0; simp
    · change (0 : K[X]).map φ = 0; simp
  map_add' u v := by
    apply EllipticCoordRing.ext
    · change (u.fst + v.fst).map φ = u.fst.map φ + v.fst.map φ; exact Polynomial.map_add φ
    · change (u.snd + v.snd).map φ = u.snd.map φ + v.snd.map φ; exact Polynomial.map_add φ

lemma EllipticCoordRing.mapRingHom_injective {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') (a b : K) : Function.Injective (EllipticCoordRing.mapRingHom φ a b) := by
  intro u v huv
  apply EllipticCoordRing.ext
  · exact Polynomial.map_injective φ φ.injective (congrArg EllipticCoordRing.fst huv)
  · exact Polynomial.map_injective φ φ.injective (congrArg EllipticCoordRing.snd huv)

lemma EllipticCoordRing.coeffE_mapRingHom {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} (u : EllipticCoordRing K 1 a b) (n : ℕ) :
    EllipticCoordRing.coeffE (EllipticCoordRing.mapRingHom φ a b u) n =
      φ (EllipticCoordRing.coeffE u n) := by
  unfold EllipticCoordRing.coeffE
  split_ifs
  · exact (map_zero φ).symm
  · exact Polynomial.coeff_map φ _
  · exact Polynomial.coeff_map φ _

lemma EllipticCoordRing.normPoly_mapRingHom {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} (u : EllipticCoordRing K 1 a b) :
    EllipticCoordRing.normPoly (EllipticCoordRing.mapRingHom φ a b u) =
      (EllipticCoordRing.normPoly u).map φ := by
  unfold EllipticCoordRing.normPoly
  have hH : (EllipticCoordRing.H 1 a b).map φ = EllipticCoordRing.H 1 (φ a) (φ b) := by
    unfold EllipticCoordRing.H; simp
  change (u.fst.map φ) ^ 2 - EllipticCoordRing.H 1 (φ a) (φ b) * (u.snd.map φ) ^ 2 = _
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_pow, hH]

lemma EllipticCoordRing.degInf_mapRingHom {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} (u : EllipticCoordRing K 1 a b) :
    (EllipticCoordRing.normPoly (EllipticCoordRing.mapRingHom φ a b u)).degree =
      (EllipticCoordRing.normPoly u).degree := by
  rw [normPoly_mapRingHom, Polynomial.degree_map_eq_of_injective φ.injective]

lemma EllipticCoordRing.isMonicDeg_mapRingHom_iff {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} {u : EllipticCoordRing K 1 a b} {D : ℕ} :
    EllipticCoordRing.IsMonicDeg (EllipticCoordRing.mapRingHom φ a b u) D ↔
      EllipticCoordRing.IsMonicDeg u D := by
  unfold EllipticCoordRing.IsMonicDeg
  rw [degInf_mapRingHom, coeffE_mapRingHom]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, φ.injective (by rw [h3, map_one])⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h3, map_one]⟩

lemma EllipticCoordRing.quotTrace_X_mapRingHom {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} {f : EllipticCoordRing K 1 a b} {D : ℕ}
    (hf : EllipticCoordRing.IsMonicDeg f D) :
    EllipticCoordRing.quotTrace (EllipticCoordRing.mapRingHom φ a b f)
      (EllipticCoordRing.eBasis (φ a) (φ b) 2) =
    φ (EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 2)) := by
  have hf' := (isMonicDeg_mapRingHom_iff φ).mpr hf
  rw [quotTrace_X hf', quotTrace_X hf]
  simp only [coeffE_mapRingHom, map_add, map_mul, map_neg, map_pow, map_ofNat]

lemma EllipticCoordRing.quotTrace_Y_mapRingHom {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') {a b : K} {f : EllipticCoordRing K 1 a b} {D : ℕ}
    (hf : EllipticCoordRing.IsMonicDeg f D) :
    EllipticCoordRing.quotTrace (EllipticCoordRing.mapRingHom φ a b f)
      (EllipticCoordRing.eBasis (φ a) (φ b) 3) =
    φ (EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 3)) := by
  have hf' := (isMonicDeg_mapRingHom_iff φ).mpr hf
  rw [quotTrace_Y hf', quotTrace_Y hf]
  split_ifs <;> simp only [coeffE_mapRingHom, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_zero]

lemma shortWeierstrass_nonsingular_iff {K : Type*} [Field K] (a b x y : K) :
    (shortWeierstrass a b).toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 + a * x + b ∧ (3 * x ^ 2 + a ≠ 0 ∨ 2 * y ≠ 0) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', shortWeierstrass_equation_iff]
  change _ ∧ (0 * y - (3 * x ^ 2 + 2 * 0 * x + a) ≠ 0 ∨ 2 * y + 0 * x + 0 ≠ 0) ↔ _
  simp only [zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]

lemma shortWeierstrass_nonsingular_map_iff {K K' : Type*} [Field K] [Field K']
    (φ : K →+* K') (a b x y : K) :
    (shortWeierstrass (φ a) (φ b)).toAffine.Nonsingular (φ x) (φ y) ↔
      (shortWeierstrass a b).toAffine.Nonsingular x y := by
  rw [shortWeierstrass_nonsingular_iff, shortWeierstrass_nonsingular_iff]
  have heq : φ y ^ 2 = φ x ^ 3 + φ a * φ x + φ b ↔ y ^ 2 = x ^ 3 + a * x + b := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_add]
    exact φ.injective.eq_iff
  have h1 : 3 * φ x ^ 2 + φ a ≠ 0 ↔ 3 * x ^ 2 + a ≠ 0 := by
    have : 3 * φ x ^ 2 + φ a = φ (3 * x ^ 2 + a) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
    rw [this]; exact _root_.map_ne_zero φ
  have h2 : 2 * φ y ≠ 0 ↔ 2 * y ≠ 0 := by
    have : 2 * φ y = φ (2 * y) := by simp only [map_mul, map_ofNat]
    rw [this]; exact _root_.map_ne_zero φ
  rw [heq, h1, h2]

lemma shortWeierstrass_slope_map {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']
    (φ : K →+* K') (a b x₁ x₂ y₁ y₂ : K) :
    φ ((shortWeierstrass a b).toAffine.slope x₁ x₂ y₁ y₂) =
      (shortWeierstrass (φ a) (φ b)).toAffine.slope (φ x₁) (φ x₂) (φ y₁) (φ y₂) := by
  unfold WeierstrassCurve.Affine.slope
  by_cases hx : x₁ = x₂
  · rw [ite_eq_left hx, ite_eq_left (congrArg φ hx)]
    simp only [shortWeierstrass_negY]
    by_cases hy : y₁ = -y₂
    · rw [ite_eq_left hy, ite_eq_left (by rw [hy, map_neg]), map_zero]
    · have hy' : φ y₁ ≠ -φ y₂ := fun h => hy (φ.injective (by rw [h, map_neg]))
      rw [ite_eq_right hy, ite_eq_right hy']
      change φ ((3 * x₁ ^ 2 + 2 * 0 * x₁ + a - 0 * y₁) / (y₁ - -y₁)) =
        (3 * φ x₁ ^ 2 + 2 * 0 * φ x₁ + φ a - 0 * φ y₁) / (φ y₁ - -φ y₁)
      simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, map_zero]
  · have hx' : φ x₁ ≠ φ x₂ := fun h => hx (φ.injective h)
    rw [ite_eq_right hx, ite_eq_right hx', map_div₀, map_sub, map_sub]

/-- Group homomorphism `(shortWeierstrass a b).toAffine.Point →+ (shortWeierstrass (φ a) (φ b)).toAffine.Point`
induced by any field homomorphism `φ : K →+* K'`. -/
noncomputable def shortWeierstrassPointMap {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']
    (φ : K →+* K') (a b : K) :
    (shortWeierstrass a b).toAffine.Point →+ (shortWeierstrass (φ a) (φ b)).toAffine.Point where
  toFun P := match P with
    | 0 => 0
    | WeierstrassCurve.Affine.Point.some x y h =>
        WeierstrassCurve.Affine.Point.some (φ x) (φ y) ((shortWeierstrass_nonsingular_map_iff φ a b x y).mpr h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = (shortWeierstrass a b).toAffine.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        have hxy' : φ x₁ = φ x₂ ∧ φ y₁ = (shortWeierstrass (φ a) (φ b)).toAffine.negY (φ x₂) (φ y₂) := by
          refine ⟨congrArg φ hxy.1, ?_⟩
          rw [shortWeierstrass_negY, hxy.2, shortWeierstrass_negY, map_neg]
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
      · have hxy' : ¬ (φ x₁ = φ x₂ ∧ φ y₁ = (shortWeierstrass (φ a) (φ b)).toAffine.negY (φ x₂) (φ y₂)) := by
          rintro ⟨hx, hy⟩
          apply hxy
          refine ⟨φ.injective hx, ?_⟩
          rw [shortWeierstrass_negY] at hy ⊢
          exact φ.injective (by rw [hy, map_neg])
        rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.add_some hxy']
        dsimp only
        have hax : φ ((shortWeierstrass a b).toAffine.addX x₁ x₂ ((shortWeierstrass a b).toAffine.slope x₁ x₂ y₁ y₂)) =
            (shortWeierstrass (φ a) (φ b)).toAffine.addX (φ x₁) (φ x₂)
              ((shortWeierstrass (φ a) (φ b)).toAffine.slope (φ x₁) (φ x₂) (φ y₁) (φ y₂)) := by
          rw [shortWeierstrass_addX, shortWeierstrass_addX, ← shortWeierstrass_slope_map]
          simp only [map_sub, map_pow]
        have hay : φ ((shortWeierstrass a b).toAffine.addY x₁ x₂ y₁ ((shortWeierstrass a b).toAffine.slope x₁ x₂ y₁ y₂)) =
            (shortWeierstrass (φ a) (φ b)).toAffine.addY (φ x₁) (φ x₂) (φ y₁)
              ((shortWeierstrass (φ a) (φ b)).toAffine.slope (φ x₁) (φ x₂) (φ y₁) (φ y₂)) := by
          rw [shortWeierstrass_addY, shortWeierstrass_addY, ← shortWeierstrass_slope_map]
          simp only [map_neg, map_add, map_mul, map_sub, map_pow]
        simp only [hax, hay]

lemma shortWeierstrassPointMap_injective {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']
    (φ : K →+* K') (a b : K) : Function.Injective (shortWeierstrassPointMap φ a b) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · cases h
  · cases h
  · simp only [shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      WeierstrassCurve.Affine.Point.some.injEq] at h ⊢
    exact ⟨φ.injective h.1, φ.injective h.2⟩

/-- Functorial map on affine points induced by `φ : K →+* K'`. -/
noncomputable def AffPt.map {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']
    (φ : K →+* K') {a b : K} (P : AffPt a b) : AffPt (φ a) (φ b) :=
  ⟨shortWeierstrassPointMap φ a b P.1, fun h0 =>
    P.2 (shortWeierstrassPointMap_injective φ a b (h0.trans (map_zero _).symm))⟩

lemma AffPt.map_val {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']
    (φ : K →+* K') {a b : K} (P : AffPt a b) :
    (P.map φ).1 = shortWeierstrassPointMap φ a b P.1 := rfl

lemma AffPt.map_x {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']
    (φ : K →+* K') {a b : K} (P : AffPt a b) : (P.map φ).x = φ P.x := by
  dsimp only [AffPt.map, AffPt.x]
  rw [P.pt_eq_some]; rfl

lemma AffPt.map_y {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']
    (φ : K →+* K') {a b : K} (P : AffPt a b) : (P.map φ).y = φ P.y := by
  dsimp only [AffPt.map, AffPt.y]
  rw [P.pt_eq_some]; rfl

lemma AffPt.map_neg {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']
    (φ : K →+* K') {a b : K} (P : AffPt a b) : (P.neg).map φ = (P.map φ).neg := by
  apply Subtype.ext
  exact AddMonoidHom.map_neg (shortWeierstrassPointMap φ a b) P.1

lemma AffPt.map_injective {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']
    (φ : K →+* K') (a b : K) : Function.Injective (AffPt.map (a := a) (b := b) φ) := by
  intro P Q h
  exact Subtype.ext (shortWeierstrassPointMap_injective φ a b (congrArg Subtype.val h))

lemma AffPt.divSum_map {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']
    (φ : K →+* K') {a b : K} (D : Multiset (AffPt a b)) :
    AffPt.divSum (D.map (AffPt.map φ)) = shortWeierstrassPointMap φ a b (AffPt.divSum D) := by
  unfold AffPt.divSum
  rw [Multiset.map_map, map_multiset_sum, Multiset.map_map]
  rfl

/-- Coordinate-ring automorphism induced by a field automorphism `σ : K ≃+* K` fixing `a, b`. -/
noncomputable def EllipticCoordRing.autOfFixed {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) :
    EllipticCoordRing K 1 a b ≃+* EllipticCoordRing K 1 a b :=
  let fwd : EllipticCoordRing K 1 a b →+* EllipticCoordRing K 1 a b :=
    { toFun := fun u => ⟨u.fst.map σ.toRingHom, u.snd.map σ.toRingHom⟩
      map_one' := by
        apply EllipticCoordRing.ext
        · change (1 : K[X]).map σ.toRingHom = 1; simp
        · change (0 : K[X]).map σ.toRingHom = 0; simp
      map_mul' := fun u v => by
        apply EllipticCoordRing.ext
        · change (u.fst * v.fst + EllipticCoordRing.H 1 a b * u.snd * v.snd).map σ.toRingHom =
            u.fst.map σ.toRingHom * v.fst.map σ.toRingHom +
              EllipticCoordRing.H 1 a b * u.snd.map σ.toRingHom * v.snd.map σ.toRingHom
          have hH : (EllipticCoordRing.H 1 a b).map σ.toRingHom = EllipticCoordRing.H 1 a b := by
            unfold EllipticCoordRing.H; simp [hσa, hσb]
          rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, hH]
        · change (u.fst * v.snd + u.snd * v.fst).map σ.toRingHom =
            u.fst.map σ.toRingHom * v.snd.map σ.toRingHom + u.snd.map σ.toRingHom * v.fst.map σ.toRingHom
          rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
      map_zero' := by
        apply EllipticCoordRing.ext
        · change (0 : K[X]).map σ.toRingHom = 0; simp
        · change (0 : K[X]).map σ.toRingHom = 0; simp
      map_add' := fun u v => by
        apply EllipticCoordRing.ext
        · exact Polynomial.map_add σ.toRingHom
        · exact Polynomial.map_add σ.toRingHom }
  let inv : EllipticCoordRing K 1 a b → EllipticCoordRing K 1 a b :=
    fun u => ⟨u.fst.map σ.symm.toRingHom, u.snd.map σ.symm.toRingHom⟩
  RingEquiv.ofBijective fwd ⟨fun u v h => by
      apply EllipticCoordRing.ext
      · exact Polynomial.map_injective σ.toRingHom σ.injective (congrArg EllipticCoordRing.fst h)
      · exact Polynomial.map_injective σ.toRingHom σ.injective (congrArg EllipticCoordRing.snd h),
    fun u => ⟨inv u, by
      have hcomp : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id K := by
        ext z; exact σ.apply_symm_apply z
      apply EllipticCoordRing.ext
      · change (u.fst.map σ.symm.toRingHom).map σ.toRingHom = u.fst
        rw [Polynomial.map_map, hcomp, Polynomial.map_id]
      · change (u.snd.map σ.symm.toRingHom).map σ.toRingHom = u.snd
        rw [Polynomial.map_map, hcomp, Polynomial.map_id]⟩⟩

lemma EllipticCoordRing.coeffE_autOfFixed {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b)
    (u : EllipticCoordRing K 1 a b) (n : ℕ) :
    EllipticCoordRing.coeffE (EllipticCoordRing.autOfFixed σ hσa hσb u) n =
      σ (EllipticCoordRing.coeffE u n) := by
  unfold EllipticCoordRing.coeffE
  split_ifs
  · exact (map_zero σ).symm
  · exact Polynomial.coeff_map σ.toRingHom _
  · exact Polynomial.coeff_map σ.toRingHom _

lemma EllipticCoordRing.degInf_autOfFixed {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b)
    (u : EllipticCoordRing K 1 a b) :
    (EllipticCoordRing.normPoly (EllipticCoordRing.autOfFixed σ hσa hσb u)).degree =
      (EllipticCoordRing.normPoly u).degree := by
  have hN : EllipticCoordRing.normPoly (EllipticCoordRing.autOfFixed σ hσa hσb u) =
      (EllipticCoordRing.normPoly u).map σ.toRingHom := by
    unfold EllipticCoordRing.normPoly
    have hH : (EllipticCoordRing.H 1 a b).map σ.toRingHom = EllipticCoordRing.H 1 a b := by
      unfold EllipticCoordRing.H; simp [hσa, hσb]
    change (u.fst.map σ.toRingHom) ^ 2 - EllipticCoordRing.H 1 a b * (u.snd.map σ.toRingHom) ^ 2 = _
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_pow, hH]
  rw [hN, Polynomial.degree_map_eq_of_injective σ.injective]

lemma EllipticCoordRing.isMonicDeg_autOfFixed {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b)
    {u : EllipticCoordRing K 1 a b} {D : ℕ} (hu : EllipticCoordRing.IsMonicDeg u D) :
    EllipticCoordRing.IsMonicDeg (EllipticCoordRing.autOfFixed σ hσa hσb u) D :=
  ⟨hu.1, (degInf_autOfFixed σ hσa hσb u).trans hu.2.1,
    by rw [coeffE_autOfFixed, hu.2.2, map_one]⟩

/-- Automorphism of `W.CoordinateRing` induced by a field automorphism `σ : K ≃+* K` fixing `a, b`. -/
noncomputable def wCoordAut {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) :
    (shortWeierstrass a b).toAffine.CoordinateRing ≃+*
      (shortWeierstrass a b).toAffine.CoordinateRing :=
  ((EllipticCoordRing.toCoordRing a b).symm.toRingEquiv.trans
    (EllipticCoordRing.autOfFixed σ hσa hσb)).trans
    (EllipticCoordRing.toCoordRing a b).toRingEquiv

lemma wCoordAut_toCoordRing {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b)
    (u : EllipticCoordRing K 1 a b) :
    wCoordAut σ hσa hσb (EllipticCoordRing.toCoordRing a b u) =
      EllipticCoordRing.toCoordRing a b (EllipticCoordRing.autOfFixed σ hσa hσb u) := by
  change (EllipticCoordRing.toCoordRing a b)
    (EllipticCoordRing.autOfFixed σ hσa hσb
      ((EllipticCoordRing.toCoordRing a b).symm (EllipticCoordRing.toCoordRing a b u))) = _
  rw [AlgEquiv.symm_apply_apply]

/-- Helper: transport an elliptic-point group hom along `a₁ = a₂` and `b₁ = b₂`. -/
noncomputable def castWeierstrassHom {K : Type*} [Field K] [DecidableEq K] {a₁ b₁ a₂ b₂ : K}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : (shortWeierstrass a₂ b₂).toAffine.Point →+ (shortWeierstrass a₁ b₁).toAffine.Point) :
    (shortWeierstrass a₂ b₂).toAffine.Point →+ (shortWeierstrass a₂ b₂).toAffine.Point := by
  subst ha; subst hb; exact f

lemma castWeierstrassHom_some {K : Type*} [Field K] [DecidableEq K] {a₁ b₁ a₂ b₂ : K}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : (shortWeierstrass a₂ b₂).toAffine.Point →+ (shortWeierstrass a₁ b₁).toAffine.Point)
    (P : (shortWeierstrass a₂ b₂).toAffine.Point)
    (x y : K) (h₁ : (shortWeierstrass a₁ b₁).toAffine.Nonsingular x y)
    (h₂ : (shortWeierstrass a₂ b₂).toAffine.Nonsingular x y)
    (hf : f P = WeierstrassCurve.Affine.Point.some x y h₁) :
    castWeierstrassHom ha hb f P = WeierstrassCurve.Affine.Point.some x y h₂ := by
  subst ha; subst hb; exact hf

/-- Automorphism of `E(K)` and `AffPt a b` induced by a field automorphism `σ : K ≃+* K` fixing `a, b`. -/
noncomputable def pointAutOfFixed {K : Type*} [Field K] [DecidableEq K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) :
    (shortWeierstrass a b).toAffine.Point →+ (shortWeierstrass a b).toAffine.Point :=
  castWeierstrassHom (a₁ := σ.toRingHom a) (b₁ := σ.toRingHom b) hσa hσb
    (shortWeierstrassPointMap σ.toRingHom a b)

noncomputable def affPtAut {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) :
    AffPt a b ≃ AffPt a b where
  toFun P :=
    have hns : (shortWeierstrass a b).toAffine.Nonsingular (σ P.x) (σ P.y) := by
      have h := (shortWeierstrass_nonsingular_map_iff σ.toRingHom a b P.x P.y).mpr P.ns
      rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hσa, hσb] at h
    ⟨WeierstrassCurve.Affine.Point.some (σ P.x) (σ P.y) hns,
      WeierstrassCurve.Affine.Point.some_ne_zero _⟩
  invFun P :=
    have hσa' : σ.symm a = a := σ.injective (by rw [σ.apply_symm_apply, hσa])
    have hσb' : σ.symm b = b := σ.injective (by rw [σ.apply_symm_apply, hσb])
    have hns : (shortWeierstrass a b).toAffine.Nonsingular (σ.symm P.x) (σ.symm P.y) := by
      have h := (shortWeierstrass_nonsingular_map_iff σ.symm.toRingHom a b P.x P.y).mpr P.ns
      rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hσa', hσb'] at h
    ⟨WeierstrassCurve.Affine.Point.some (σ.symm P.x) (σ.symm P.y) hns,
      WeierstrassCurve.Affine.Point.some_ne_zero _⟩
  left_inv P := by
    apply AffPt.ext_xy
    · exact σ.symm_apply_apply P.x
    · exact σ.symm_apply_apply P.y
  right_inv P := by
    apply AffPt.ext_xy
    · exact σ.apply_symm_apply P.x
    · exact σ.apply_symm_apply P.y

lemma affPtAut_x {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) (P : AffPt a b) :
    (affPtAut σ hσa hσb P).x = σ P.x := rfl

lemma affPtAut_y {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) (P : AffPt a b) :
    (affPtAut σ hσa hσb P).y = σ P.y := rfl

lemma affPtAut_neg {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) (P : AffPt a b) :
    affPtAut σ hσa hσb P.neg = (affPtAut σ hσa hσb P).neg := by
  apply AffPt.ext_xy
  · rw [affPtAut_x, AffPt.neg_x, AffPt.neg_x, affPtAut_x]
  · rw [affPtAut_y, AffPt.neg_y, AffPt.neg_y, affPtAut_y, map_neg]

lemma pointAutOfFixed_some {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b)
    (P : AffPt a b) :
    pointAutOfFixed σ hσa hσb P.1 = (affPtAut σ hσa hσb P).1 := by
  dsimp only [pointAutOfFixed]
  refine castWeierstrassHom_some hσa hσb (shortWeierstrassPointMap σ.toRingHom a b) P.1
    (σ P.x) (σ P.y) ((shortWeierstrass_nonsingular_map_iff σ.toRingHom a b P.x P.y).mpr P.ns) _ ?_
  conv_lhs => rw [P.pt_eq_some]
  rfl

lemma pointAutOfFixed_divSum {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b)
    (D : Multiset (AffPt a b)) :
    pointAutOfFixed σ hσa hσb (AffPt.divSum D) =
      AffPt.divSum (D.map (affPtAut σ hσa hσb)) := by
  unfold AffPt.divSum
  rw [map_multiset_sum, Multiset.map_map, Multiset.map_map]
  congr 1; refine Multiset.map_congr rfl fun P _ => ?_
  exact pointAutOfFixed_some σ hσa hσb P

lemma map_ptIdeal_wCoordAut {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) (P : AffPt a b) :
    Ideal.map (wCoordAut σ hσa hσb).toRingHom P.ptIdeal = (affPtAut σ hσa hσb P).ptIdeal := by
  unfold AffPt.ptIdeal WeierstrassCurve.Affine.CoordinateRing.XYIdeal
  rw [Ideal.map_span, Set.image_pair]
  have hX : (wCoordAut σ hσa hσb).toRingHom
      (WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrass a b).toAffine P.x) =
      WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrass a b).toAffine (σ P.x) := by
    change wCoordAut σ hσa hσb _ = _
    rw [← EllipticCoordRing.toCoordRing_X_sub_C, wCoordAut_toCoordRing,
      ← EllipticCoordRing.toCoordRing_X_sub_C]
    congr 1; apply EllipticCoordRing.ext
    · change (X - C P.x).map σ.toRingHom = X - C (σ P.x); simp
    · change (0 : K[X]).map σ.toRingHom = 0; simp
  have hY : (wCoordAut σ hσa hσb).toRingHom
      (WeierstrassCurve.Affine.CoordinateRing.YClass (shortWeierstrass a b).toAffine (C P.y)) =
      WeierstrassCurve.Affine.CoordinateRing.YClass (shortWeierstrass a b).toAffine (C (σ P.y)) := by
    change wCoordAut σ hσa hσb _ = _
    rw [← EllipticCoordRing.toCoordRing_Y_sub_line, wCoordAut_toCoordRing,
      ← EllipticCoordRing.toCoordRing_Y_sub_line]
    congr 1; apply EllipticCoordRing.ext
    · change (-C P.y).map σ.toRingHom = -C (σ P.y); simp
    · change (1 : K[X]).map σ.toRingHom = 1; simp
  rw [hX, hY]; rfl

lemma map_divIdeal_wCoordAut {K : Type*} [Field K]
    (σ : K ≃+* K) {a b : K} (hσa : σ a = a) (hσb : σ b = b) (D : Multiset (AffPt a b)) :
    Ideal.map (wCoordAut σ hσa hσb).toRingHom (AffPt.divIdeal D) =
      AffPt.divIdeal (D.map (affPtAut σ hσa hσb)) := by
  induction D using Multiset.induction with
  | empty =>
    rw [AffPt.divIdeal_zero, Multiset.map_zero, AffPt.divIdeal_zero, Ideal.eq_top_iff_one]
    rw [← map_one (wCoordAut σ hσa hσb).toRingHom]
    exact Ideal.mem_map_of_mem _ trivial
  | cons P T ih =>
    rw [AffPt.divIdeal_cons, Multiset.map_cons, AffPt.divIdeal_cons,
      Ideal.map_mul, map_ptIdeal_wCoordAut, ih]

lemma EllipticCoordRing.IsMonicDeg.ne_zero {K : Type*} [Field K] {a b : K}
    {f : EllipticCoordRing K 1 a b} {D : ℕ} (hf : EllipticCoordRing.IsMonicDeg f D) : f ≠ 0 := by
  intro h0
  have hd := hf.2.1
  rw [h0, normPoly_zero, degree_zero] at hd
  exact WithBot.bot_ne_coe hd

/-- Triangle inequality for `degInf` on `EllipticCoordRing K 1 a b`. -/
lemma EllipticCoordRing.degInf_add_le {K : Type*} [Field K] {a b : K}
    (u v : EllipticCoordRing K 1 a b) :
    (EllipticCoordRing.normPoly (u + v)).degree ≤
      max (EllipticCoordRing.normPoly u).degree (EllipticCoordRing.normPoly v).degree := by
  rw [normPoly_degree_eq_max one_ne_zero (u + v),
    normPoly_degree_eq_max one_ne_zero u, normPoly_degree_eq_max one_ne_zero v]
  apply max_le
  · by_cases h0 : (u + v).fst = 0
    · rw [ite_eq_left h0]; exact bot_le
    · rw [ite_eq_right h0]
      by_cases hu : u.fst = 0
      · have hv : v.fst ≠ 0 := fun hv => h0 (by change u.fst + v.fst = 0; rw [hu, hv, add_zero])
        have hEq : (u + v).fst = v.fst := by change u.fst + v.fst = v.fst; rw [hu, zero_add]
        exact le_trans (by rw [hEq, ite_eq_right hv]) (le_trans (le_max_left _ _) (le_max_right _ _))
      · by_cases hv : v.fst = 0
        · have hEq : (u + v).fst = u.fst := by change u.fst + v.fst = u.fst; rw [hv, add_zero]
          exact le_trans (by rw [hEq, ite_eq_right hu]) (le_trans (le_max_left _ _) (le_max_left _ _))
        · rcases le_max_iff.mp (Polynomial.natDegree_add_le u.fst v.fst) with h1 | h2
          · have hlt : 2 * (u + v).fst.natDegree ≤ 2 * u.fst.natDegree := by change 2 * (u.fst + v.fst).natDegree ≤ _; omega
            exact le_trans (by rw [ite_eq_right hu]; exact WithBot.coe_le_coe.mpr hlt)
              (le_trans (le_max_left _ _) (le_max_left _ _))
          · have hlt : 2 * (u + v).fst.natDegree ≤ 2 * v.fst.natDegree := by change 2 * (u.fst + v.fst).natDegree ≤ _; omega
            exact le_trans (by rw [ite_eq_right hv]; exact WithBot.coe_le_coe.mpr hlt)
              (le_trans (le_max_left _ _) (le_max_right _ _))
  · by_cases h0 : (u + v).snd = 0
    · rw [ite_eq_left h0]; exact bot_le
    · rw [ite_eq_right h0]
      by_cases hu : u.snd = 0
      · have hv : v.snd ≠ 0 := fun hv => h0 (by change u.snd + v.snd = 0; rw [hu, hv, add_zero])
        have hEq : (u + v).snd = v.snd := by change u.snd + v.snd = v.snd; rw [hu, zero_add]
        exact le_trans (by rw [hEq, ite_eq_right hv]) (le_trans (le_max_right _ _) (le_max_right _ _))
      · by_cases hv : v.snd = 0
        · have hEq : (u + v).snd = u.snd := by change u.snd + v.snd = u.snd; rw [hv, add_zero]
          exact le_trans (by rw [hEq, ite_eq_right hu]) (le_trans (le_max_right _ _) (le_max_left _ _))
        · rcases le_max_iff.mp (Polynomial.natDegree_add_le u.snd v.snd) with h1 | h2
          · have hlt : 2 * (u + v).snd.natDegree + 3 ≤ 2 * u.snd.natDegree + 3 := by change 2 * (u.snd + v.snd).natDegree + 3 ≤ _; omega
            exact le_trans (by rw [ite_eq_right hu]; exact WithBot.coe_le_coe.mpr hlt)
              (le_trans (le_max_right _ _) (le_max_left _ _))
          · have hlt : 2 * (u + v).snd.natDegree + 3 ≤ 2 * v.snd.natDegree + 3 := by change 2 * (u.snd + v.snd).natDegree + 3 ≤ _; omega
            exact le_trans (by rw [ite_eq_right hv]; exact WithBot.coe_le_coe.mpr hlt)
              (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Any two monic elements of `EllipticCoordRing K 1 a b` generating the same principal ideal are equal! -/
lemma EllipticCoordRing.eq_of_isMonicDeg_of_span_eq {K : Type*} [Field K] {a b : K}
    {f₁ f₂ : EllipticCoordRing K 1 a b} {D₁ D₂ : ℕ}
    (hf₁ : EllipticCoordRing.IsMonicDeg f₁ D₁) (hf₂ : EllipticCoordRing.IsMonicDeg f₂ D₂)
    (hsp : Ideal.span ({EllipticCoordRing.toCoordRing a b f₁} : Set _) =
      Ideal.span ({EllipticCoordRing.toCoordRing a b f₂} : Set _)) :
    f₁ = f₂ := by
  let _ : IsDomain (EllipticCoordRing K 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  have hspA : Ideal.span ({f₁} : Set _) = Ideal.span ({f₂} : Set _) := by
    have hback := congrArg (Ideal.map (EllipticCoordRing.toCoordRing a b).symm.toRingHom) hsp
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hback
    change Ideal.span {(EllipticCoordRing.toCoordRing a b).symm _} =
      Ideal.span {(EllipticCoordRing.toCoordRing a b).symm _} at hback
    rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hback
  have hf₁_ne : f₁ ≠ 0 := hf₁.ne_zero
  have h1 : f₁ ∈ Ideal.span ({f₂} : Set _) := by rw [← hspA]; exact Ideal.subset_span (Set.mem_singleton _)
  have h2 : f₂ ∈ Ideal.span ({f₁} : Set _) := by rw [hspA]; exact Ideal.subset_span (Set.mem_singleton _)
  rcases Ideal.mem_span_singleton.mp h1 with ⟨u, hu⟩
  rcases Ideal.mem_span_singleton.mp h2 with ⟨v, hv⟩
  have huv : u * v = 1 := mul_left_cancel₀ hf₁_ne (by rw [hv] at hu; linear_combination -hu)
  have hu_deg : (normPoly u).degree = (0 : ℕ) := by
    have hNuv : (normPoly u).degree + (normPoly v).degree = (0 : ℕ) := by
      rw [← degree_mul, ← normPoly_mul, huv]
      have h1' : (1 : EllipticCoordRing K 1 a b) = algebraMap K _ 1 := (map_one _).symm
      rw [h1', normPoly_algebraMap, one_pow, degree_C one_ne_zero]; rfl
    cases hu' : (normPoly u).degree with
    | bot => rw [hu', WithBot.bot_add] at hNuv; exact absurd hNuv WithBot.bot_ne_coe
    | coe nu =>
      cases hv' : (normPoly v).degree with
      | bot => rw [hv', WithBot.add_bot] at hNuv; exact absurd hNuv WithBot.bot_ne_coe
      | coe nv =>
        rw [hu', hv'] at hNuv
        have hadd : nu + nv = 0 := WithBot.coe_injective hNuv
        exact congrArg (Nat.cast : ℕ → WithBot ℕ) (by omega)
  have hu_eq : u = algebraMap K _ (coeffE u 0) := by
    have hsum := eq_sum_coeffE_of_degInf_le (u := u) (M := 0) hu_deg.le
    have hset : (Finset.range 1).erase 1 = {0} := by decide
    rw [hset, Finset.sum_singleton, eBasis_zero, Algebra.smul_def, mul_one] at hsum
    exact hsum
  have hD_eq : D₁ = D₂ := by
    have hd := congrArg (fun x => (normPoly x).degree) hu
    rw [hf₁.2.1, normPoly_mul, degree_mul, hf₂.2.1, hu_deg] at hd
    change (D₁ : WithBot ℕ) = (D₂ : WithBot ℕ) + 0 at hd
    rw [add_zero] at hd
    exact WithBot.coe_injective hd
  subst hD_eq
  have hc1 : coeffE u 0 = 1 := by
    have hcf := congrArg (fun x => coeffE x D₁) hu
    rw [hf₁.2.2, hu_eq, mul_comm, ← Algebra.smul_def, coeffE_smul, hf₂.2.2, mul_one] at hcf
    exact hcf.symm
  rw [hu, hu_eq, hc1, map_one, mul_one]

/-- Point-sum trace equivalence for ANY monic `f` whose ideal equals `divIdeal D` (with `divSum D = 0`). -/
lemma EllipticCoordRing.quotTrace_of_divIdeal_eq_span {K : Type*} [Field K] {a b : K}
    {f : EllipticCoordRing K 1 a b} {D : Multiset (AffPt a b)}
    (hsum : AffPt.divSum D = 0)
    (hsp : Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = AffPt.divIdeal D) :
    EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 2) = (D.map AffPt.x).sum ∧
    EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 3) = (D.map AffPt.y).sum := by
  obtain ⟨f', _, _, hf'_sp, hf'_tx, hf'_ty⟩ := AffPt.exists_monic_of_divSum_eq_zero D hsum
  have hspA : Ideal.span ({f} : Set _) = Ideal.span ({f'} : Set _) := by
    have hW : Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) =
        Ideal.span ({EllipticCoordRing.toCoordRing a b f'} : Set _) := hsp.trans hf'_sp.symm
    have hback := congrArg (Ideal.map (EllipticCoordRing.toCoordRing a b).symm.toRingHom) hW
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hback
    change Ideal.span {(EllipticCoordRing.toCoordRing a b).symm _} =
      Ideal.span {(EllipticCoordRing.toCoordRing a b).symm _} at hback
    rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hback
  exact ⟨(quotTrace_eq_of_span_eq hspA _).trans hf'_tx,
         (quotTrace_eq_of_span_eq hspA _).trans hf'_ty⟩

/-- Frobenius automorphism `z ↦ z ^ p` of `L = AlgebraicClosure (ZMod p)`. -/
noncomputable def frobAlgClos (p : ℕ) [hp : Fact p.Prime] :
    AlgebraicClosure (ZMod p) ≃+* AlgebraicClosure (ZMod p) := by
  let L := AlgebraicClosure (ZMod p)
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  refine RingEquiv.ofBijective (frobenius L p) ⟨(frobenius L p).injective, fun z => ?_⟩
  have hdeg : (X ^ p - C z : L[X]).degree ≠ 0 := by
    have hnat : (X ^ p - C z : L[X]).natDegree = p := by
      have hlt : (C z : L[X]).natDegree < (X ^ p : L[X]).natDegree := by
        rw [natDegree_C, natDegree_X_pow]; exact hp.out.pos
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    have hne : (X ^ p - C z : L[X]) ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hnat; exact hp.out.ne_zero hnat.symm
    rw [degree_eq_natDegree hne, hnat]
    intro he; have : p = 0 := WithBot.coe_injective (he.trans WithBot.coe_zero.symm)
    exact hp.out.ne_zero this
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ p - C z : L[X]) hdeg
  refine ⟨r, ?_⟩
  rw [frobenius_def]
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hr
  exact sub_eq_zero.mp hr

lemma frobAlgClos_apply {p : ℕ} [Fact p.Prime] (z : AlgebraicClosure (ZMod p)) :
    frobAlgClos p z = z ^ p := by
  have : CharP (AlgebraicClosure (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
  change frobenius (AlgebraicClosure (ZMod p)) p z = z ^ p
  simp [frobenius_def]

lemma frobAlgClos_algebraMap {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    frobAlgClos p (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c := by
  rw [frobAlgClos_apply, ← map_pow, ZMod.pow_card]

/-- Elements of `AlgebraicClosure (ZMod p)` fixed by `z ↦ z^p` are precisely `range (algebraMap (ZMod p) L)`. -/
lemma frobAlgClos_fixed_iff {p : ℕ} [hp : Fact p.Prime] (z : AlgebraicClosure (ZMod p)) :
    frobAlgClos p z = z ↔ ∃ c : ZMod p, algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c = z := by
  let L := AlgebraicClosure (ZMod p)
  constructor
  · intro hfix
    let S : Finset L := Finset.univ.image (algebraMap (ZMod p) L)
    let P : L[X] := X ^ p - X
    have hP_deg : P.natDegree = p := by
      have hlt : (X : L[X]).natDegree < (X ^ p : L[X]).natDegree := by
        rw [natDegree_X, natDegree_X_pow]; exact hp.out.one_lt
      exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow p)
    have hP_ne : P ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hP_deg; exact hp.out.ne_zero hP_deg.symm
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) L).injective, Finset.card_univ, ZMod.card]
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot]
      simp only [P, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
    have hR_le : P.roots.toFinset.card ≤ p :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg.le)
    have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (hS_card.symm ▸ hR_le)
    have hz_mem : z ∈ S := by
      rw [hS_eq, Multiset.mem_toFinset, mem_roots hP_ne, IsRoot]
      simp only [P, eval_sub, eval_pow, eval_X]
      rw [frobAlgClos_apply] at hfix; exact sub_eq_zero.mpr hfix
    rcases Finset.mem_image.mp hz_mem with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩; exact frobAlgClos_algebraMap c

/-- Frobenius automorphism on affine points `AffPt aL bL` over `L = AlgebraicClosure (ZMod p)`. -/
noncomputable abbrev frobAffPt {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b) ≃
    AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b) :=
  affPtAut (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b)

/-- Frobenius automorphism on `EllipticCoordRing L 1 aL bL`. -/
noncomputable abbrev frobCoord {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    EllipticCoordRing (AlgebraicClosure (ZMod p)) 1
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b) ≃+*
    EllipticCoordRing (AlgebraicClosure (ZMod p)) 1
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b) :=
  EllipticCoordRing.autOfFixed (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b)

/-- Frobenius automorphism on `W_L.CoordinateRing`. -/
noncomputable abbrev frobWCoord {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.CoordinateRing ≃+*
    (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.CoordinateRing :=
  wCoordAut (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b)

/-- Frobenius group endomorphism on `E(L)`. -/
noncomputable abbrev frobPt {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Point →+
    (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Point :=
  pointAutOfFixed (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b)

lemma frobCoord_fixed_iff {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (f : EllipticCoordRing (AlgebraicClosure (ZMod p)) 1
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) :
    frobCoord a b f = f ↔
      ∃ f₀ : EllipticCoordRing (ZMod p) 1 a b,
        EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀ = f := by
  let L := AlgebraicClosure (ZMod p)
  let ι := algebraMap (ZMod p) L
  constructor
  · intro hfix
    have hcoeff : ∀ n : ℕ, ∃ c : ZMod p, ι c = EllipticCoordRing.coeffE f n := fun n => by
      rw [← frobAlgClos_fixed_iff,
        ← EllipticCoordRing.coeffE_autOfFixed (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b),
        hfix]
    choose c hc using hcoeff
    -- Reconstruct `f₀` directly from its `fst` and `snd` coefficients!
    have hfst_ex : ∃ P₀ : (ZMod p)[X], P₀.map ι = f.fst := by
      refine ⟨∑ k ∈ Finset.range (f.fst.natDegree + 1), C (c (2 * k)) * X ^ k, ?_⟩
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      change ((∑ j ∈ Finset.range (f.fst.natDegree + 1), C (c (2 * j)) * X ^ j).map ι).coeff k = f.fst.coeff k
      rw [Polynomial.coeff_map]
      change ι ((Polynomial.lcoeff (ZMod p) k) (∑ j ∈ Finset.range (f.fst.natDegree + 1), C (c (2 * j)) * X ^ j)) = _
      rw [map_sum]
      change ι (∑ j ∈ Finset.range (f.fst.natDegree + 1), (C (c (2 * j)) * X ^ j).coeff k) = _
      by_cases hk : k < f.fst.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one, hc (2 * k)]
          unfold EllipticCoordRing.coeffE
          rw [ite_eq_right (by omega : 2 * k ≠ 1), ite_eq_left (by omega : (2 * k) % 2 = 0)]
          congr 1; omega
        · intro j _ hjk
          rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hjk), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      · rw [Finset.sum_eq_zero, map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
        intro j hj
        rw [Finset.mem_range] at hj
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : k ≠ j), mul_zero]
    have hsnd_ex : ∃ Q₀ : (ZMod p)[X], Q₀.map ι = f.snd := by
      refine ⟨∑ k ∈ Finset.range (f.snd.natDegree + 1), C (c (2 * k + 3)) * X ^ k, ?_⟩
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      change ((∑ j ∈ Finset.range (f.snd.natDegree + 1), C (c (2 * j + 3)) * X ^ j).map ι).coeff k = f.snd.coeff k
      rw [Polynomial.coeff_map]
      change ι ((Polynomial.lcoeff (ZMod p) k) (∑ j ∈ Finset.range (f.snd.natDegree + 1), C (c (2 * j + 3)) * X ^ j)) = _
      rw [map_sum]
      change ι (∑ j ∈ Finset.range (f.snd.natDegree + 1), (C (c (2 * j + 3)) * X ^ j).coeff k) = _
      by_cases hk : k < f.snd.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one, hc (2 * k + 3)]
          unfold EllipticCoordRing.coeffE
          rw [ite_eq_right (by omega : 2 * k + 3 ≠ 1), ite_eq_right (by omega : (2 * k + 3) % 2 ≠ 0)]
          congr 1; omega
        · intro j _ hjk
          rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hjk), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      · rw [Finset.sum_eq_zero, map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
        intro j hj
        rw [Finset.mem_range] at hj
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : k ≠ j), mul_zero]
    rcases hfst_ex with ⟨P₀, hP₀⟩
    rcases hsnd_ex with ⟨Q₀, hQ₀⟩
    exact ⟨⟨P₀, Q₀⟩, EllipticCoordRing.ext hP₀ hQ₀⟩
  · rintro ⟨f₀, rfl⟩
    apply EllipticCoordRing.ext_coeffE; intro n
    rw [EllipticCoordRing.coeffE_autOfFixed, EllipticCoordRing.coeffE_mapRingHom, frobAlgClos_algebraMap]

/-- **Frobenius Descent for Monic Divisors:**
If `f` over `L = AlgebraicClosure (ZMod p)` is monic of degree `D` with `span {toCoordRing f} = divIdeal M`,
then `M` is Frobenius-invariant iff `f` descends to `EllipticCoordRing (ZMod p) 1 a b`! -/
lemma frob_descent_monic {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {M : Multiset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                         (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    {f : EllipticCoordRing (AlgebraicClosure (ZMod p)) 1
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    {D : ℕ} (hf : EllipticCoordRing.IsMonicDeg f D)
    (hsp : Ideal.span ({EllipticCoordRing.toCoordRing _ _ f} : Set _) = AffPt.divIdeal M) :
    M.map (frobAffPt a b) = M ↔
      ∃ f₀ : EllipticCoordRing (ZMod p) 1 a b,
        EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀ = f := by
  rw [← frobCoord_fixed_iff]
  constructor
  · intro hM
    have hsp_frob : Ideal.span ({EllipticCoordRing.toCoordRing _ _ (frobCoord a b f)} : Set _) =
        Ideal.span ({EllipticCoordRing.toCoordRing _ _ f} : Set _) := by
      have hmap := congrArg (Ideal.map (frobWCoord a b).toRingHom) hsp
      rw [Ideal.map_span, Set.image_singleton] at hmap
      change Ideal.span {frobWCoord a b (EllipticCoordRing.toCoordRing _ _ f)} = _ at hmap
      rw [wCoordAut_toCoordRing, map_divIdeal_wCoordAut, hM, ← hsp] at hmap
      exact hmap
    exact EllipticCoordRing.eq_of_isMonicDeg_of_span_eq
      (EllipticCoordRing.isMonicDeg_autOfFixed _ _ _ hf) hf hsp_frob
  · intro hfix
    apply AffPt.divIdeal_injective
    rw [← map_divIdeal_wCoordAut, ← hsp, Ideal.map_span, Set.image_singleton]
    change Ideal.span {frobWCoord a b (EllipticCoordRing.toCoordRing _ _ f)} = _
    rw [wCoordAut_toCoordRing, hfix, hsp]

/-- Monic elements of `EllipticCoordRing K 1 a b` of exact degree `D`. -/
abbrev MonicDeg {K : Type*} [Field K] (a b : K) (D : ℕ) : Type _ :=
  { f : EllipticCoordRing K 1 a b // EllipticCoordRing.IsMonicDeg f D }

/-- Monic elements of `EllipticCoordRing K 1 a b` of exact degree `D` vanishing at `Q : AffPt a b`. -/
abbrev MonicDegVanish {K : Type*} [Field K] (a b : K) (D : ℕ) (Q : AffPt a b) : Type _ :=
  { f : EllipticCoordRing K 1 a b // EllipticCoordRing.IsMonicDeg f D ∧
      f.fst.eval Q.x + Q.y * f.snd.eval Q.x = 0 }

/-- Explicit equivalence `MonicDeg a b D ≃ ((Finset.range D).erase 1 → K)` for `D ≥ 2`. -/
noncomputable def monicDegEquiv {K : Type*} [Field K] (a b : K) {D : ℕ} (hD : 2 ≤ D) :
    MonicDeg a b D ≃ (((Finset.range D).erase 1 : Finset ℕ) → K) where
  toFun f j := EllipticCoordRing.coeffE f.1 j.1
  invFun c :=
    let u : EllipticCoordRing K 1 a b :=
      EllipticCoordRing.eBasis a b D +
        ∑ j : ((Finset.range D).erase 1 : Finset ℕ), c j • EllipticCoordRing.eBasis a b j.1
    have hcoeff : ∀ n : ℕ, EllipticCoordRing.coeffE u n =
        if n = D then 1
        else if h : n ∈ (Finset.range D).erase 1 then c ⟨n, h⟩ else 0 := fun n => by
      dsimp only [u]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_eBasis, EllipticCoordRing.coeffE_sum]
      by_cases hnD : n = D
      · subst n
        rw [ite_eq_left ⟨by omega, rfl⟩, ite_eq_left rfl]
        have h0 : ∑ j : ((Finset.range D).erase 1 : Finset ℕ),
            EllipticCoordRing.coeffE (c j • EllipticCoordRing.eBasis a b j.1) D = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hj : j.1 < D := Finset.mem_range.mp (Finset.mem_of_mem_erase j.2)
          rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis, ite_eq_right (by omega), mul_zero]
        rw [h0, add_zero]
      · rw [ite_eq_right (by omega), ite_eq_right hnD, zero_add]
        by_cases hmem : n ∈ (Finset.range D).erase 1
        · rw [dite_eq_left hmem]
          rw [Finset.sum_eq_single (⟨n, hmem⟩ : ((Finset.range D).erase 1 : Finset ℕ))]
          · have hn1 : n ≠ 1 := (Finset.mem_erase.mp hmem).1
            rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
              ite_eq_left ⟨hn1, rfl⟩, mul_one]
          · intro j _ hjn
            rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
              ite_eq_right (by intro h; exact hjn (Subtype.ext h.2)), mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [dite_eq_right hmem]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : j.1 ≠ n := fun h => hmem (h ▸ j.2)
          rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
            ite_eq_right (by omega), mul_zero]
    have hle : (EllipticCoordRing.normPoly u).degree ≤ (D : ℕ) := by
      have hsub : u = EllipticCoordRing.eBasis a b D +
          ∑ j : ((Finset.range D).erase 1 : Finset ℕ), c j • EllipticCoordRing.eBasis a b j.1 := rfl
      rw [hsub]
      refine (EllipticCoordRing.degInf_add_le _ _).trans (max_le
        (EllipticCoordRing.degInf_eBasis (by omega)).le ?_)
      have hsum_le : ∀ s : Finset ((Finset.range D).erase 1 : Finset ℕ),
          (EllipticCoordRing.normPoly (∑ j ∈ s, c j • EllipticCoordRing.eBasis a b j.1)).degree ≤ (D : ℕ) := fun s => by
        induction s using Finset.induction with
        | empty => simp [EllipticCoordRing.normPoly_zero]
        | insert x t hx ih =>
          rw [Finset.sum_insert hx]
          refine (EllipticCoordRing.degInf_add_le _ _).trans (max_le ?_ ih)
          by_cases hcx : c x = 0
          · rw [hcx, zero_smul, EllipticCoordRing.normPoly_zero, degree_zero]; exact bot_le
          · have hx1 : x.1 ≠ 1 := (Finset.mem_erase.mp x.2).1
            have hxD : x.1 < D := Finset.mem_range.mp (Finset.mem_of_mem_erase x.2)
            rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, degree_mul,
              EllipticCoordRing.normPoly_algebraMap, degree_C (pow_ne_zero 2 hcx), zero_add,
              EllipticCoordRing.degInf_eBasis hx1]
            exact WithBot.coe_le_coe.mpr hxD.le
      exact hsum_le Finset.univ
    have hdeg : (EllipticCoordRing.normPoly u).degree = (D : ℕ) := by
      apply le_antisymm hle
      by_contra hlt
      push Not at hlt
      have h0 : EllipticCoordRing.coeffE u D = 0 := EllipticCoordRing.coeffE_eq_zero_of_degInf_lt hlt
      rw [hcoeff D, ite_eq_left rfl] at h0
      exact one_ne_zero h0
    ⟨u, ⟨hD, hdeg, by rw [hcoeff D, ite_eq_left rfl]⟩⟩
  left_inv f := by
    apply Subtype.ext; apply EllipticCoordRing.ext_coeffE; intro n
    have hsum := EllipticCoordRing.eq_sum_coeffE_of_degInf_le (u := f.1) (M := D) f.2.2.1.le
    rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_eBasis, EllipticCoordRing.coeffE_sum]
    by_cases hnD : n = D
    · subst n
      rw [ite_eq_left ⟨by omega, rfl⟩, f.2.2.2]
      have h0 : ∑ j : ((Finset.range D).erase 1 : Finset ℕ),
          EllipticCoordRing.coeffE (EllipticCoordRing.coeffE f.1 j.1 • EllipticCoordRing.eBasis a b j.1) D = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : j.1 < D := Finset.mem_range.mp (Finset.mem_of_mem_erase j.2)
        rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis, ite_eq_right (by omega), mul_zero]
      rw [h0, add_zero]
    · rw [ite_eq_right (by omega), zero_add]
      by_cases hmem : n ∈ (Finset.range D).erase 1
      · rw [Finset.sum_eq_single (⟨n, hmem⟩ : ((Finset.range D).erase 1 : Finset ℕ))]
        · have hn1 : n ≠ 1 := (Finset.mem_erase.mp hmem).1
          rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
            ite_eq_left ⟨hn1, rfl⟩, mul_one]
        · intro j _ hjn
          rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
            ite_eq_right (by intro h; exact hjn (Subtype.ext h.2)), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [Finset.sum_eq_zero]
        · by_cases hn1 : n = 1
          · subst n; simp [EllipticCoordRing.coeffE]
          · have hgt : D < n := by
              simp only [Finset.mem_erase, Finset.mem_range, not_and_or, not_lt] at hmem
              omega
            exact (EllipticCoordRing.coeffE_eq_zero_of_degInf_le_lt f.2.2.1.le hgt).symm
        · intro j _
          have hne : j.1 ≠ n := fun h => hmem (h ▸ j.2)
          rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
            ite_eq_right (by omega), mul_zero]
  right_inv c := by
    funext j
    have hjD : j.1 < D := Finset.mem_range.mp (Finset.mem_of_mem_erase j.2)
    have hj1 : j.1 ≠ 1 := (Finset.mem_erase.mp j.2).1
    dsimp only
    rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_eBasis,
      ite_eq_right (by omega), zero_add, EllipticCoordRing.coeffE_sum]
    rw [Finset.sum_eq_single j]
    · rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_left ⟨hj1, rfl⟩, mul_one]
    · intro i _ hij
      rw [EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_right (by intro h; exact hij (Subtype.ext h.2)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot

noncomputable instance instFintypeMonicDeg {p : ℕ} [Fact p.Prime] (a b : ZMod p) (D : ℕ) :
    Fintype (MonicDeg a b D) := by
  by_cases hD : 2 ≤ D
  · exact Fintype.ofEquiv _ (monicDegEquiv a b hD).symm
  · refine ⟨∅, fun f => absurd f.2.1 hD⟩

noncomputable instance instFintypeMonicDegVanish {p : ℕ} [Fact p.Prime]
    (a b : ZMod p) (D : ℕ) (Q : AffPt a b) :
    Fintype (MonicDegVanish a b D Q) :=
  let emb : MonicDegVanish a b D Q ↪ MonicDeg a b D :=
    ⟨fun f => ⟨f.1, f.2.1⟩, fun _ _ h => Subtype.ext (congrArg (fun g : MonicDeg a b D => g.1) h)⟩
  Fintype.ofInjective emb emb.injective

noncomputable instance instFintypeAffPt {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Fintype (AffPt a b) :=
  Fintype.ofInjective (fun P : AffPt a b => (P.x, P.y))
    (fun _ _ h => AffPt.ext_xy (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Frobenius-invariant effective affine divisors of degree `d` on `E` over `L = AlgebraicClosure (ZMod p)`. -/
abbrev FrobInvDiv {p : ℕ} [Fact p.Prime] (a b : ZMod p) (d : ℕ) : Type _ :=
  { D : Multiset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) //
    D.card = d ∧ D.map (frobAffPt a b) = D }

lemma frob_sum_x_fixed {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {D : Multiset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                         (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (hfrob : D.map (frobAffPt a b) = D) :
    frobAlgClos p (D.map AffPt.x).sum = (D.map AffPt.x).sum := by
  rw [map_multiset_sum, Multiset.map_map]
  conv_rhs => rw [← hfrob]
  rw [Multiset.map_map]; rfl

lemma frob_sum_y_fixed {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {D : Multiset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                         (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (hfrob : D.map (frobAffPt a b) = D) :
    frobAlgClos p (D.map AffPt.y).sum = (D.map AffPt.y).sum := by
  rw [map_multiset_sum, Multiset.map_map]
  conv_rhs => rw [← hfrob]
  rw [Multiset.map_map]; rfl

/-- Unique `ZMod p` sum of `x`-coordinates of a Frobenius-invariant effective divisor `D`. -/
noncomputable def divCoordSumX {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ}
    (D : FrobInvDiv a b d) : ZMod p :=
  ((frobAlgClos_fixed_iff _).mp (frob_sum_x_fixed D.2.2)).choose

/-- Unique `ZMod p` sum of `y`-coordinates of a Frobenius-invariant effective divisor `D`. -/
noncomputable def divCoordSumY {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ}
    (D : FrobInvDiv a b d) : ZMod p :=
  ((frobAlgClos_fixed_iff _).mp (frob_sum_y_fixed D.2.2)).choose

lemma algebraMap_divCoordSumX {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ}
    (D : FrobInvDiv a b d) :
    algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (divCoordSumX D) = (D.1.map AffPt.x).sum :=
  ((frobAlgClos_fixed_iff _).mp (frob_sum_x_fixed D.2.2)).choose_spec

lemma algebraMap_divCoordSumY {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ}
    (D : FrobInvDiv a b d) :
    algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (divCoordSumY D) = (D.1.map AffPt.y).sum :=
  ((frobAlgClos_fixed_iff _).mp (frob_sum_y_fixed D.2.2)).choose_spec

/-- Helper: if `divIdeal D ≤ ptIdeal Q`, then `Q ∈ D`. -/
lemma mem_of_divIdeal_le_ptIdeal {K : Type*} [Field K] {a b : K}
    {D : Multiset (AffPt a b)} {Q : AffPt a b} (hle : AffPt.divIdeal D ≤ Q.ptIdeal) :
    Q ∈ D := by
  induction D using Multiset.induction with
  | empty =>
    rw [AffPt.divIdeal_zero] at hle
    exact absurd (top_le_iff.mp hle) (AffPt.ptIdeal_isMaximal Q).ne_top
  | cons P T ih =>
    rw [AffPt.divIdeal_cons] at hle
    rcases (AffPt.ptIdeal_isPrime Q).mul_le.mp hle with hP | hT
    · have hPQ : P.ptIdeal = Q.ptIdeal :=
        (AffPt.ptIdeal_isMaximal P).eq_of_le (AffPt.ptIdeal_isMaximal Q).ne_top hP
      rw [AffPt.ptIdeal_eq_iff.mp hPQ]; exact Multiset.mem_cons_self _ _
    · exact Multiset.mem_cons_of_mem (ih hT)

lemma two_ne_zero_algClos {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h2 : (2 : AlgebraicClosure (ZMod p)) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) 2 :=
    (map_ofNat (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) 2).symm
  rw [h2]; exact (_root_.map_ne_zero (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).mpr h2p

lemma delta_ne_zero_algClos {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hΔ : (shortWeierstrass a b).Δ ≠ 0) :
    (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).Δ ≠ 0 := by
  have hmap : (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).Δ =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (shortWeierstrass a b).Δ := by
    rw [shortWeierstrass_Δ, shortWeierstrass_Δ]
    simp only [map_neg, map_mul, map_add, map_pow, map_ofNat]
  rw [hmap]; exact (_root_.map_ne_zero (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).mpr hΔ

lemma exists_base_affPt_of_frob_fix {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))
    (hP : frobAffPt a b P = P) :
    ∃ Q : AffPt a b, Q.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) = P := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hx_fix : frobAlgClos p P.x = P.x := congrArg AffPt.x hP
  have hy_fix : frobAlgClos p P.y = P.y := congrArg AffPt.y hP
  rcases (frobAlgClos_fixed_iff P.x).mp hx_fix with ⟨x₀, hx₀⟩
  rcases (frobAlgClos_fixed_iff P.y).mp hy_fix with ⟨y₀, hy₀⟩
  have hns₀ : (shortWeierstrass a b).toAffine.Nonsingular x₀ y₀ := by
    rw [← shortWeierstrass_nonsingular_map_iff ι a b x₀ y₀, hx₀, hy₀]; exact P.ns
  refine ⟨⟨WeierstrassCurve.Affine.Point.some x₀ y₀ hns₀,
    WeierstrassCurve.Affine.Point.some_ne_zero _⟩, ?_⟩
  apply AffPt.ext_xy
  · rw [AffPt.map_x]; exact hx₀
  · rw [AffPt.map_y]; exact hy₀

lemma frobAffPt_map_base {p : ℕ} [Fact p.Prime] {a b : ZMod p} (Q : AffPt a b) :
    frobAffPt a b (Q.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) =
      Q.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) := by
  apply AffPt.ext_xy
  · rw [affPtAut_x, AffPt.map_x, frobAlgClos_algebraMap]
  · rw [affPtAut_y, AffPt.map_y, frobAlgClos_algebraMap]

/-- Forward map `FrobInvDiv a b d → MonicDeg a b d ⊕ Σ Q, MonicDegVanish a b (d + 1) Q.neg`. -/
noncomputable def divToParam {p : ℕ} [Fact p.Prime]
    {a b : ZMod p} (d : ℕ) (hd : 1 ≤ d) (D : FrobInvDiv a b d) :
    MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg :=
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  if hs : AffPt.divSum D.1 = 0 then
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      rcases Multiset.card_eq_one.mp (D.2.1.trans hd1) with ⟨P, hP⟩
      rw [hP, show ({P} : Multiset _) = P ::ₘ 0 from rfl, AffPt.divSum_cons, AffPt.divSum_zero, add_zero] at hs
      exact P.2 hs
    let hex := AffPt.exists_monic_of_divSum_eq_zero D.1 hs
    have hfL_monic : EllipticCoordRing.IsMonicDeg hex.choose d :=
      ⟨hd2, hex.choose_spec.1.trans (congrArg (Nat.cast : ℕ → WithBot ℕ) D.2.1),
        (congrArg (EllipticCoordRing.coeffE hex.choose) D.2.1.symm).trans hex.choose_spec.2.1⟩
    let hdesc := (frob_descent_monic hfL_monic hex.choose_spec.2.2.1).mp D.2.2
    Sum.inl ⟨hdesc.choose,
      (EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mp (hdesc.choose_spec.symm ▸ hfL_monic)⟩
  else
    let QL : AffPt (ι a) (ι b) := ⟨AffPt.divSum D.1, hs⟩
    have hQL_fix : frobAffPt a b QL = QL := by
      apply Subtype.ext
      rw [← pointAutOfFixed_some]
      change frobPt a b (AffPt.divSum D.1) = AffPt.divSum D.1
      rw [pointAutOfFixed_divSum, D.2.2]
    let hQ_ex := exists_base_affPt_of_frob_fix QL hQL_fix
    let Q : AffPt a b := hQ_ex.choose
    let D' : Multiset (AffPt (ι a) (ι b)) := QL.neg ::ₘ D.1
    have hD'_sum : AffPt.divSum D' = 0 := by
      dsimp only [D', QL]; rw [AffPt.divSum_cons, AffPt.neg_val]; exact neg_add_cancel _
    have hD'_card : D'.card = d + 1 := by dsimp only [D']; rw [Multiset.card_cons, D.2.1]
    have hD'_frob : D'.map (frobAffPt a b) = D' := by
      dsimp only [D']; rw [Multiset.map_cons, affPtAut_neg, hQL_fix, D.2.2]
    let hex := AffPt.exists_monic_of_divSum_eq_zero D' hD'_sum
    have hfL_monic : EllipticCoordRing.IsMonicDeg hex.choose (d + 1) :=
      ⟨by omega, hex.choose_spec.1.trans (congrArg (Nat.cast : ℕ → WithBot ℕ) hD'_card),
        (congrArg (EllipticCoordRing.coeffE hex.choose) hD'_card.symm).trans hex.choose_spec.2.1⟩
    let hdesc := (frob_descent_monic hfL_monic hex.choose_spec.2.2.1).mp hD'_frob
    have hf₀_van : hdesc.choose.fst.eval Q.neg.x + Q.neg.y * hdesc.choose.snd.eval Q.neg.x = 0 := by
      have hmem : EllipticCoordRing.toCoordRing (ι a) (ι b) hex.choose ∈ QL.neg.ptIdeal :=
        Ideal.mul_le_left ((AffPt.divIdeal_cons QL.neg D.1).le
          (hex.choose_spec.2.2.1.le (Ideal.subset_span (Set.mem_singleton _))))
      have hev := (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff QL.neg.ns.1 hex.choose).mp hmem
      have hQLneg : Q.neg.map ι = QL.neg := by rw [AffPt.map_neg, hQ_ex.choose_spec]
      rw [← hQLneg, AffPt.map_x, AffPt.map_y, ← hdesc.choose_spec] at hev
      change (hdesc.choose.fst.map ι).eval (ι Q.neg.x) +
        ι Q.neg.y * (hdesc.choose.snd.map ι).eval (ι Q.neg.x) = 0 at hev
      rw [Polynomial.eval_map_apply, Polynomial.eval_map_apply, ← map_mul, ← map_add] at hev
      exact ι.injective (hev.trans (map_zero ι).symm)
    Sum.inr ⟨Q, ⟨hdesc.choose,
      (EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mp (hdesc.choose_spec.symm ▸ hfL_monic),
      hf₀_van⟩⟩

lemma divToParam_inl_spec {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {d : ℕ} (hd : 1 ≤ d) (D : FrobInvDiv a b d) (hs : AffPt.divSum D.1 = 0) :
    ∃ f₀ : MonicDeg a b d,
      divToParam d hd D = Sum.inl f₀ ∧
      Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing _ _
        (EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀.1))) =
        AffPt.divIdeal D.1 := by
  unfold divToParam
  rw [dite_eq_left hs]
  refine ⟨_, rfl, ?_⟩
  set hex := AffPt.exists_monic_of_divSum_eq_zero D.1 hs
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rcases Multiset.card_eq_one.mp (D.2.1.trans hd1) with ⟨P, hP⟩
    rw [hP, show ({P} : Multiset _) = P ::ₘ 0 from rfl, AffPt.divSum_cons, AffPt.divSum_zero, add_zero] at hs
    exact P.2 hs
  have hfL_monic : EllipticCoordRing.IsMonicDeg hex.choose d :=
    ⟨hd2, hex.choose_spec.1.trans (congrArg (Nat.cast : ℕ → WithBot ℕ) D.2.1),
      (congrArg (EllipticCoordRing.coeffE hex.choose) D.2.1.symm).trans hex.choose_spec.2.1⟩
  have hdesc := (frob_descent_monic hfL_monic hex.choose_spec.2.2.1).mp D.2.2
  change Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing _ _
    (EllipticCoordRing.mapRingHom _ a b hdesc.choose))) = _
  rw [hdesc.choose_spec]; exact hex.choose_spec.2.2.1

lemma divToParam_inr_spec {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {d : ℕ} (hd : 1 ≤ d) (D : FrobInvDiv a b d) (hs : AffPt.divSum D.1 ≠ 0) :
    ∃ (Q : AffPt a b) (f₀ : MonicDegVanish a b (d + 1) Q.neg),
      divToParam d hd D = Sum.inr ⟨Q, f₀⟩ ∧
      (Q.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).1 = AffPt.divSum D.1 ∧
      Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing _ _
        (EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀.1))) =
        AffPt.divIdeal (Q.neg.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) ::ₘ D.1) := by
  unfold divToParam
  rw [dite_eq_right hs]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · let QL : AffPt _ _ := ⟨AffPt.divSum D.1, hs⟩
    have hQL_fix : frobAffPt a b QL = QL := by
      apply Subtype.ext; rw [← pointAutOfFixed_some]
      change frobPt a b (AffPt.divSum D.1) = AffPt.divSum D.1
      rw [pointAutOfFixed_divSum, D.2.2]
    exact congrArg Subtype.val (exists_base_affPt_of_frob_fix QL hQL_fix).choose_spec
  · let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    let QL : AffPt (ι a) (ι b) := ⟨AffPt.divSum D.1, hs⟩
    have hQL_fix : frobAffPt a b QL = QL := by
      apply Subtype.ext; rw [← pointAutOfFixed_some]
      change frobPt a b (AffPt.divSum D.1) = AffPt.divSum D.1
      rw [pointAutOfFixed_divSum, D.2.2]
    have hQ_eq := (exists_base_affPt_of_frob_fix QL hQL_fix).choose_spec
    have hQLneg : (exists_base_affPt_of_frob_fix QL hQL_fix).choose.neg.map ι = QL.neg := by
      rw [AffPt.map_neg, hQ_eq]
    rw [hQLneg]
    let D' : Multiset (AffPt (ι a) (ι b)) := QL.neg ::ₘ D.1
    have hD'_sum : AffPt.divSum D' = 0 := by
      dsimp only [D', QL]; rw [AffPt.divSum_cons, AffPt.neg_val]; exact neg_add_cancel _
    have hD'_card : D'.card = d + 1 := by dsimp only [D']; rw [Multiset.card_cons, D.2.1]
    have hD'_frob : D'.map (frobAffPt a b) = D' := by
      dsimp only [D']; rw [Multiset.map_cons, affPtAut_neg, hQL_fix, D.2.2]
    set hex := AffPt.exists_monic_of_divSum_eq_zero D' hD'_sum
    have hfL_monic : EllipticCoordRing.IsMonicDeg hex.choose (d + 1) :=
      ⟨by omega, hex.choose_spec.1.trans (congrArg (Nat.cast : ℕ → WithBot ℕ) hD'_card),
        (congrArg (EllipticCoordRing.coeffE hex.choose) hD'_card.symm).trans hex.choose_spec.2.1⟩
    have hdesc := (frob_descent_monic hfL_monic hex.choose_spec.2.2.1).mp hD'_frob
    change Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing _ _
      (EllipticCoordRing.mapRingHom ι a b hdesc.choose))) = AffPt.divIdeal D'
    rw [hdesc.choose_spec]; exact hex.choose_spec.2.2.1

/-- Backward map `MonicDeg a b d ⊕ Σ Q, MonicDegVanish a b (d + 1) Q.neg → FrobInvDiv a b d`. -/
noncomputable def paramToDiv {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (d : ℕ)
    (x : MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg) :
    FrobInvDiv a b d :=
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  match x with
  | Sum.inl f₀ =>
    let fL := EllipticCoordRing.mapRingHom ι a b f₀.1
    have hfL_monic : EllipticCoordRing.IsMonicDeg fL d :=
      (EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₀.2
    let hex := AffPt.exists_divIdeal_eq_span (two_ne_zero_algClos hp5) (delta_ne_zero_algClos hΔ) fL hfL_monic.ne_zero
    ⟨hex.choose,
      WithBot.coe_injective (hex.choose_spec.2.1.symm.trans hfL_monic.2.1),
      (frob_descent_monic hfL_monic hex.choose_spec.1).mpr ⟨f₀.1, rfl⟩⟩
  | Sum.inr ⟨Q, f₀⟩ =>
    let fL := EllipticCoordRing.mapRingHom ι a b f₀.1
    have hfL_monic : EllipticCoordRing.IsMonicDeg fL (d + 1) :=
      (EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₀.2.1
    let hex := AffPt.exists_divIdeal_eq_span (two_ne_zero_algClos hp5) (delta_ne_zero_algClos hΔ) fL hfL_monic.ne_zero
    let D' := hex.choose
    have hD'_card : D'.card = d + 1 := WithBot.coe_injective (hex.choose_spec.2.1.symm.trans hfL_monic.2.1)
    have hD'_frob : D'.map (frobAffPt a b) = D' :=
      (frob_descent_monic hfL_monic hex.choose_spec.1).mpr ⟨f₀.1, rfl⟩
    let QLneg : AffPt (ι a) (ι b) := Q.neg.map ι
    have hmem : QLneg ∈ D' := by
      apply mem_of_divIdeal_le_ptIdeal
      rw [← hex.choose_spec.1, Ideal.span_singleton_le_iff_mem]
      unfold AffPt.ptIdeal
      rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff QLneg.ns.1]
      dsimp only [QLneg, fL]
      rw [AffPt.map_x, AffPt.map_y]
      change (f₀.1.fst.map ι).eval (ι Q.neg.x) + ι Q.neg.y * (f₀.1.snd.map ι).eval (ι Q.neg.x) = 0
      rw [Polynomial.eval_map_apply, Polynomial.eval_map_apply, ← map_mul, ← map_add, f₀.2.2, map_zero]
    let D := D'.erase QLneg
    have hcons : QLneg ::ₘ D = D' := Multiset.cons_erase hmem
    have hD_card : D.card = d := by
      have := congrArg Multiset.card hcons
      rw [Multiset.card_cons, hD'_card] at this; omega
    have hD_frob : D.map (frobAffPt a b) = D := by
      have h1 : QLneg ::ₘ D.map (frobAffPt a b) = QLneg ::ₘ D := calc
        QLneg ::ₘ D.map (frobAffPt a b)
            = frobAffPt a b QLneg ::ₘ D.map (frobAffPt a b) := by rw [frobAffPt_map_base Q.neg]
        _ = (QLneg ::ₘ D).map (frobAffPt a b) := (Multiset.map_cons _ _ _).symm
        _ = D' := by rw [hcons, hD'_frob]
        _ = QLneg ::ₘ D := hcons.symm
      exact (Multiset.cons_inj_right QLneg).mp h1
    ⟨D, hD_card, hD_frob⟩

lemma paramToDiv_inl_spec {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (d : ℕ) (f₀ : MonicDeg a b d) :
    Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing _ _
      (EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀.1))) =
      AffPt.divIdeal (paramToDiv hp5 hΔ d (Sum.inl f₀)).1 ∧
    AffPt.divSum (paramToDiv hp5 hΔ d (Sum.inl f₀)).1 = 0 := by
  unfold paramToDiv
  set fL := EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀.1
  have hfL_monic : EllipticCoordRing.IsMonicDeg fL d :=
    (EllipticCoordRing.isMonicDeg_mapRingHom_iff _).mpr f₀.2
  set hex := AffPt.exists_divIdeal_eq_span (two_ne_zero_algClos hp5) (delta_ne_zero_algClos hΔ) fL hfL_monic.ne_zero
  exact ⟨hex.choose_spec.1, hex.choose_spec.2.2⟩

lemma paramToDiv_inr_spec {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (d : ℕ)
    (Q : AffPt a b) (f₀ : MonicDegVanish a b (d + 1) Q.neg) :
    Ideal.span (Set.singleton (EllipticCoordRing.toCoordRing _ _
      (EllipticCoordRing.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b f₀.1))) =
      AffPt.divIdeal (Q.neg.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) ::ₘ
        (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f₀⟩)).1) ∧
    AffPt.divSum (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f₀⟩)).1 =
      (Q.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).1 := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  unfold paramToDiv
  set fL := EllipticCoordRing.mapRingHom ι a b f₀.1
  have hfL_monic : EllipticCoordRing.IsMonicDeg fL (d + 1) :=
    (EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₀.2.1
  set hex := AffPt.exists_divIdeal_eq_span (two_ne_zero_algClos hp5) (delta_ne_zero_algClos hΔ) fL hfL_monic.ne_zero
  set D' := hex.choose
  set QLneg : AffPt (ι a) (ι b) := Q.neg.map ι
  have hmem : QLneg ∈ D' := by
    apply mem_of_divIdeal_le_ptIdeal
    rw [← hex.choose_spec.1, Ideal.span_singleton_le_iff_mem]
    unfold AffPt.ptIdeal
    rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff QLneg.ns.1]
    dsimp only [QLneg, fL]
    rw [AffPt.map_x, AffPt.map_y]
    change (f₀.1.fst.map ι).eval (ι Q.neg.x) + ι Q.neg.y * (f₀.1.snd.map ι).eval (ι Q.neg.x) = 0
    rw [Polynomial.eval_map_apply, Polynomial.eval_map_apply, ← map_mul, ← map_add, f₀.2.2, map_zero]
  have hcons : QLneg ::ₘ D'.erase QLneg = D' := Multiset.cons_erase hmem
  refine ⟨by change Ideal.span _ = AffPt.divIdeal (QLneg ::ₘ D'.erase QLneg); rw [hcons]; exact hex.choose_spec.1, ?_⟩
  change AffPt.divSum (D'.erase QLneg) = (Q.map ι).1
  have h0 : AffPt.divSum D' = 0 := hex.choose_spec.2.2
  rw [← hcons, AffPt.divSum_cons] at h0
  have hneg : QLneg.1 = -(Q.map ι).1 := by dsimp only [QLneg]; rw [AffPt.map_neg, AffPt.neg_val]
  rw [hneg] at h0
  exact (eq_of_neg_add_eq_zero h0).symm

/-- `[ADVANCE]` **EXACT BIJECTION `FrobInvDiv a b d ≃ MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg`:**
Every Frobenius-invariant effective affine divisor `D` of degree `d ≥ 1` on a smooth elliptic curve `E / 𝔽_p`
(`p ≥ 5`) corresponds bijectively to either:
- (`divSum D = 0`) a unique monic `f ∈ A` of `degInf f = d`, or
- (`divSum D = Q ∈ E_aff(𝔽_p)`) a unique pair `(Q, f)` with `f ∈ A` monic of `degInf f = d + 1` vanishing at `-Q`! -/
noncomputable def divEquivParam {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (d : ℕ) (hd : 1 ≤ d) :
    FrobInvDiv a b d ≃
      (MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg) where
  toFun := divToParam d hd
  invFun := paramToDiv hp5 hΔ d
  left_inv D := by
    apply Subtype.ext
    by_cases hs : AffPt.divSum D.1 = 0
    · obtain ⟨f₀, hto, hsp1⟩ := divToParam_inl_spec hd D hs
      rw [hto]
      exact AffPt.divIdeal_injective ((paramToDiv_inl_spec hp5 hΔ d f₀).1.symm.trans hsp1)
    · obtain ⟨Q, f₀, hto, _, hsp1⟩ := divToParam_inr_spec hd D hs
      rw [hto]
      have hcons_eq : Q.neg.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) ::ₘ
          (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f₀⟩)).1 =
          Q.neg.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) ::ₘ D.1 :=
        AffPt.divIdeal_injective ((paramToDiv_inr_spec hp5 hΔ d Q f₀).1.symm.trans hsp1)
      exact (Multiset.cons_inj_right _).mp hcons_eq
  right_inv x := by
    let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    cases x with
    | inl f₀ =>
      obtain ⟨hsp1, hsum1⟩ := paramToDiv_inl_spec hp5 hΔ d f₀
      obtain ⟨f₁, hto, hsp2⟩ := divToParam_inl_spec hd (paramToDiv hp5 hΔ d (Sum.inl f₀)) hsum1
      rw [hto]; congr 1; apply Subtype.ext
      apply EllipticCoordRing.mapRingHom_injective ι a b
      exact EllipticCoordRing.eq_of_isMonicDeg_of_span_eq
        ((EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₁.2)
        ((EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₀.2)
        (hsp2.trans hsp1.symm)
    | inr Qf =>
      rcases Qf with ⟨Q, f₀⟩
      obtain ⟨hsp1, hsum1⟩ := paramToDiv_inr_spec hp5 hΔ d Q f₀
      have hs : AffPt.divSum (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f₀⟩)).1 ≠ 0 := by
        rw [hsum1]; exact (Q.map ι).2
      obtain ⟨Q₁, f₁, hto, hQ1_sum, hsp2⟩ := divToParam_inr_spec hd (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f₀⟩)) hs
      rw [hto]; congr 1
      have hQ_eq : Q₁ = Q := AffPt.map_injective ι a b (Subtype.ext (hQ1_sum.trans hsum1))
      subst hQ_eq
      congr 1; apply Subtype.ext
      apply EllipticCoordRing.mapRingHom_injective ι a b
      exact EllipticCoordRing.eq_of_isMonicDeg_of_span_eq
        ((EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₁.2.1)
        ((EllipticCoordRing.isMonicDeg_mapRingHom_iff ι).mpr f₀.2.1)
        (hsp2.trans hsp1.symm)

/-- Coordinate-sum formulas on the parameter side of `divEquivParam`. -/
noncomputable def paramSumX {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ} :
    (MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg) → ZMod p
  | Sum.inl f₀ => EllipticCoordRing.quotTrace f₀.1 (EllipticCoordRing.eBasis a b 2)
  | Sum.inr ⟨Q, f₀⟩ => EllipticCoordRing.quotTrace f₀.1 (EllipticCoordRing.eBasis a b 2) - Q.x

noncomputable def paramSumY {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ} :
    (MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg) → ZMod p
  | Sum.inl f₀ => EllipticCoordRing.quotTrace f₀.1 (EllipticCoordRing.eBasis a b 3)
  | Sum.inr ⟨Q, f₀⟩ => EllipticCoordRing.quotTrace f₀.1 (EllipticCoordRing.eBasis a b 3) + Q.y

lemma divCoordSum_eq_paramSum {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    (x : MonicDeg a b d ⊕ Σ Q : AffPt a b, MonicDegVanish a b (d + 1) Q.neg) :
    divCoordSumX ((divEquivParam hp5 hΔ d hd).symm x) = paramSumX x ∧
    divCoordSumY ((divEquivParam hp5 hΔ d hd).symm x) = paramSumY x := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  cases x with
  | inl f₀ =>
    dsimp only [paramSumX, paramSumY, divEquivParam, Equiv.coe_fn_symm_mk]
    obtain ⟨hsp, hsum⟩ := paramToDiv_inl_spec hp5 hΔ d f₀
    have htr := EllipticCoordRing.quotTrace_of_divIdeal_eq_span hsum hsp
    constructor
    · apply ι.injective
      rw [algebraMap_divCoordSumX, ← EllipticCoordRing.quotTrace_X_mapRingHom ι f₀.2]
      exact htr.1.symm
    · apply ι.injective
      rw [algebraMap_divCoordSumY, ← EllipticCoordRing.quotTrace_Y_mapRingHom ι f₀.2]
      exact htr.2.symm
  | inr Qf =>
    rcases Qf with ⟨Q, f₀⟩
    dsimp only [paramSumX, paramSumY, divEquivParam, Equiv.coe_fn_symm_mk]
    obtain ⟨hsp, hsum⟩ := paramToDiv_inr_spec hp5 hΔ d Q f₀
    have hsum' : AffPt.divSum (Q.neg.map ι ::ₘ (paramToDiv hp5 hΔ d (Sum.inr ⟨Q, f₀⟩)).1) = 0 := by
      rw [AffPt.divSum_cons, AffPt.map_neg, AffPt.neg_val, hsum, neg_add_cancel]
    have htr := EllipticCoordRing.quotTrace_of_divIdeal_eq_span hsum' hsp
    constructor
    · apply ι.injective
      rw [algebraMap_divCoordSumX, map_sub, ← EllipticCoordRing.quotTrace_X_mapRingHom ι f₀.2.1, htr.1]
      rw [Multiset.map_cons, Multiset.sum_cons, AffPt.map_x, AffPt.neg_x]; ring
    · apply ι.injective
      rw [algebraMap_divCoordSumY, map_add, ← EllipticCoordRing.quotTrace_Y_mapRingHom ι f₀.2.1, htr.2]
      rw [Multiset.map_cons, Multiset.sum_cons, AffPt.map_y, AffPt.neg_y, map_neg]; ring

/-- `Fintype (FrobInvDiv a b d)` for all `d : ℕ` (for smooth curves over `𝔽_p`, `p ≥ 5`). -/
@[instance_reducible]
noncomputable def fintypeFrobInvDiv {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (d : ℕ) :
    Fintype (FrobInvDiv a b d) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨{⟨0, rfl, by simp⟩}, fun D => ?_⟩
    rw [Finset.mem_singleton]; apply Subtype.ext; exact Multiset.card_eq_zero.mp D.2.1
  · exact Fintype.ofEquiv _ (divEquivParam hp5 hΔ d (by omega)).symm



/-! ### 4D. Lang-Twisted Divisor Character Sums & Unconditional Fiber-Constant Cancellation -/

/-- General point-group transport along curve-parameter equalities `a₁ = a₂`, `b₁ = b₂`. -/
noncomputable def castWeierstrassMap {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [DecidableEq K₁] [DecidableEq K₂] {a₀ b₀ : K₁} {a₁ b₁ a₂ b₂ : K₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : (shortWeierstrass a₀ b₀).toAffine.Point →+ (shortWeierstrass a₁ b₁).toAffine.Point) :
    (shortWeierstrass a₀ b₀).toAffine.Point →+ (shortWeierstrass a₂ b₂).toAffine.Point := by
  subst ha; subst hb; exact f

lemma castWeierstrassMap_some {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [DecidableEq K₁] [DecidableEq K₂] {a₀ b₀ : K₁} {a₁ b₁ a₂ b₂ : K₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : (shortWeierstrass a₀ b₀).toAffine.Point →+ (shortWeierstrass a₁ b₁).toAffine.Point)
    (P : (shortWeierstrass a₀ b₀).toAffine.Point)
    (x y : K₂) (h₁ : (shortWeierstrass a₁ b₁).toAffine.Nonsingular x y)
    (h₂ : (shortWeierstrass a₂ b₂).toAffine.Nonsingular x y)
    (hf : f P = WeierstrassCurve.Affine.Point.some x y h₁) :
    castWeierstrassMap ha hb f P = WeierstrassCurve.Affine.Point.some x y h₂ := by
  subst ha; subst hb; exact hf

/-- For any Frobenius-invariant divisor `D` over `L = AlgebraicClosure (ZMod p)`, its elliptic-curve
sum `AffPt.divSum D` is fixed by `frobPt a b`. -/
lemma frob_divSum_fixed {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {D : Multiset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                         (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (hfrob : D.map (frobAffPt a b) = D) :
    frobPt a b (AffPt.divSum D) = AffPt.divSum D := by
  unfold AffPt.divSum
  rw [map_multiset_sum, Multiset.map_map]
  conv_rhs => rw [← hfrob]
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P _ => ?_
  change pointAutOfFixed (frobAlgClos p) (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b) P.1 =
    (frobAffPt a b P).1
  rw [AffPt.pt_eq_some P]
  dsimp only [frobAffPt, affPtAut, Equiv.coe_fn_mk, pointAutOfFixed]
  apply castWeierstrassHom_some
  rfl

/-- Points of `E(L)` fixed by `frobPt a b` are precisely the image of `E(𝔽_p)`. -/
lemma frobPt_fixed_iff_mem_base {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (P : (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                           (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Point) :
    frobPt a b P = P ↔
      ∃ Q : (shortWeierstrass a b).toAffine.Point,
        shortWeierstrassPointMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b Q = P := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  constructor
  · intro hfix
    cases P with
    | zero => exact ⟨0, map_zero _⟩
    | some x y hns =>
      let Paff : AffPt (ι a) (ι b) := ⟨WeierstrassCurve.Affine.Point.some x y hns,
        WeierstrassCurve.Affine.Point.some_ne_zero _⟩
      have haff_fix : frobAffPt a b Paff = Paff := by
        apply Subtype.ext
        have h1 : (frobAffPt a b Paff).1 = frobPt a b Paff.1 := by
          dsimp only [frobAffPt, affPtAut, Equiv.coe_fn_mk, frobPt, pointAutOfFixed]
          exact (castWeierstrassHom_some (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b)
            (shortWeierstrassPointMap (frobAlgClos p).toRingHom (ι a) (ι b)) Paff.1
            (frobAlgClos p x) (frobAlgClos p y) _ _ rfl).symm
        exact h1.trans hfix
      obtain ⟨Q, hQ⟩ := exists_base_affPt_of_frob_fix Paff haff_fix
      exact ⟨Q.1, congrArg Subtype.val hQ⟩
  · rintro ⟨Q, rfl⟩
    cases Q with
    | zero =>
      change frobPt a b (shortWeierstrassPointMap ι a b 0) = shortWeierstrassPointMap ι a b 0
      rw [map_zero, map_zero]
    | some x y hns =>
      dsimp only [shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, frobPt, pointAutOfFixed]
      have hx : (frobAlgClos p).toRingHom (ι x) = ι x := frobAlgClos_algebraMap x
      have hy : (frobAlgClos p).toRingHom (ι y) = ι y := frobAlgClos_algebraMap y
      have hnsL : (shortWeierstrass (ι a) (ι b)).toAffine.Nonsingular (ι x) (ι y) :=
        (shortWeierstrass_nonsingular_map_iff ι a b x y).mpr hns
      have hnsF : (shortWeierstrass ((frobAlgClos p).toRingHom (ι a)) ((frobAlgClos p).toRingHom (ι b))).toAffine.Nonsingular
          (ι x) (ι y) := by
        rw [← hx, ← hy]
        exact (shortWeierstrass_nonsingular_map_iff (frobAlgClos p).toRingHom (ι a) (ι b) (ι x) (ι y)).mpr hnsL
      have h1 : shortWeierstrassPointMap (frobAlgClos p).toRingHom (ι a) (ι b)
          (WeierstrassCurve.Affine.Point.some (ι x) (ι y) hnsL) =
          WeierstrassCurve.Affine.Point.some (ι x) (ι y) hnsF := by
        dsimp only [shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        simp only [hx, hy]
      exact castWeierstrassHom_some (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b) _ _ (ι x) (ι y) hnsF hnsL h1

/-- Unique base-field elliptic point `divSumBase D ∈ E(𝔽_p)` whose image in `E(L)` is `AffPt.divSum D.1`. -/
noncomputable def divSumBase {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ}
    (D : FrobInvDiv a b d) : (shortWeierstrass a b).toAffine.Point :=
  ((frobPt_fixed_iff_mem_base (AffPt.divSum D.1)).mp (frob_divSum_fixed D.2.2)).choose

lemma shortWeierstrassPointMap_divSumBase {p : ℕ} [Fact p.Prime] {a b : ZMod p} {d : ℕ}
    (D : FrobInvDiv a b d) :
    shortWeierstrassPointMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b (divSumBase D) =
      AffPt.divSum D.1 :=
  ((frobPt_fixed_iff_mem_base (AffPt.divSum D.1)).mp (frob_divSum_fixed D.2.2)).choose_spec

lemma divSumBase_paramToDiv_inl {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    (f₀ : MonicDeg a b d) :
    divSumBase ((divEquivParam hp5 hΔ d hd).symm (Sum.inl f₀)) = 0 := by
  apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b
  rw [shortWeierstrassPointMap_divSumBase, map_zero]
  exact (paramToDiv_inl_spec hp5 hΔ d f₀).2

lemma divSumBase_paramToDiv_inr {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    (Q : AffPt a b) (f₀ : MonicDegVanish a b (d + 1) Q.neg) :
    divSumBase ((divEquivParam hp5 hΔ d hd).symm (Sum.inr ⟨Q, f₀⟩)) = Q.1 := by
  apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b
  rw [shortWeierstrassPointMap_divSumBase]
  exact (paramToDiv_inr_spec hp5 hΔ d Q f₀).2

/-- Effective-divisor Lang-twisted `L`-series coefficient
`c_d(χ, ξ, η) = ∑_{|D|=d, Frob(D)=D} χ(divSumBase D) * ψ(ξ ∑ P.x + η ∑ P.y)`. -/
noncomputable def langDivCharSum {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p) (d : ℕ) : ℂ :=
  letI : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
  ∑ D : FrobInvDiv a b d,
    χ (divSumBase D) * (ZMod.stdAddChar (ξ * divCoordSumX D + η * divCoordSumY D) : ℂ)

lemma langDivCharSum_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p) :
    langDivCharSum hp5 hΔ χ ξ η 0 = 1 := by
  unfold langDivCharSum
  let _ : Fintype (FrobInvDiv a b 0) := fintypeFrobInvDiv hp5 hΔ 0
  let D0 : FrobInvDiv a b 0 := ⟨0, rfl, by simp⟩
  have huniq : ∀ D : FrobInvDiv a b 0, D = D0 := fun D =>
    Subtype.ext (Multiset.card_eq_zero.mp D.2.1)
  have h0s : divSumBase D0 = 0 := by
    apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b
    rw [shortWeierstrassPointMap_divSumBase, map_zero]; exact AffPt.divSum_zero
  have h0x : divCoordSumX D0 = 0 := by
    apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
    rw [algebraMap_divCoordSumX, map_zero]; simp [D0]
  have h0y : divCoordSumY D0 = 0 := by
    apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
    rw [algebraMap_divCoordSumY, map_zero]; simp [D0]
  rw [Finset.sum_eq_single D0]
  · rw [h0s, h0x, h0y]; simp
  · intro D _ hne; exact absurd (huniq D) hne
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Exact fiber-constant decomposition of `langDivCharSum` under `divEquivParam`:
`χ(Q)` pulls completely outside every `Q`-fiber sum over monic generators! -/
lemma langDivCharSum_eq_param_sum {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p) {d : ℕ} (hd : 1 ≤ d) :
    langDivCharSum hp5 hΔ χ ξ η d =
      (∑ f : MonicDeg a b d,
        (ZMod.stdAddChar (ξ * EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) +
          η * EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3)) : ℂ)) +
      ∑ Q : AffPt a b, χ Q.1 * ∑ f : MonicDegVanish a b (d + 1) Q.neg,
        (ZMod.stdAddChar (ξ * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) - Q.x) +
          η * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3) + Q.y)) : ℂ) := by
  unfold langDivCharSum
  let _ : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
  rw [← Equiv.sum_comp (divEquivParam hp5 hΔ d hd).symm, Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [divSumBase_paramToDiv_inl hp5 hΔ hd f, AddChar.map_zero_eq_one, one_mul,
      (divCoordSum_eq_paramSum hp5 hΔ hd (Sum.inl f)).1,
      (divCoordSum_eq_paramSum hp5 hΔ hd (Sum.inl f)).2]
    rfl
  · refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [divSumBase_paramToDiv_inr hp5 hΔ hd Q f,
      (divCoordSum_eq_paramSum hp5 hΔ hd (Sum.inr ⟨Q, f⟩)).1,
      (divCoordSum_eq_paramSum hp5 hΔ hd (Sum.inr ⟨Q, f⟩)).2]
    rfl

/-- Reusable averaging lemma: if `shift : ZMod p → α → α` is bijective for every `t` and shifts
`val` linearly by `c * t` (`c ≠ 0`), then `∑ x : α, ψ(val x) = 0`. -/
lemma sum_stdAddChar_shift_eq_zero {p : ℕ} [hp : Fact p.Prime] {α : Type*} [Fintype α]
    (shift : ZMod p → α → α) (hbij : ∀ t : ZMod p, Function.Bijective (shift t))
    (val : α → ZMod p) (c : ZMod p) (hc : c ≠ 0)
    (hval : ∀ (t : ZMod p) (x : α), val (shift t x) = val x + c * t) :
    ∑ x : α, (ZMod.stdAddChar (val x) : ℂ) = 0 := by
  let S : ℂ := ∑ x : α, (ZMod.stdAddChar (val x) : ℂ)
  have hpS : (p : ℂ) * S = 0 := by
    have hsum_t : (p : ℂ) * S = ∑ t : ZMod p, ∑ x : α, (ZMod.stdAddChar (val (shift t x)) : ℂ) := by
      have h1 : ∀ t : ZMod p, ∑ x : α, (ZMod.stdAddChar (val (shift t x)) : ℂ) = S := fun t =>
        Fintype.sum_bijective (shift t) (hbij t) _ _ (fun _ => rfl)
      simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [hsum_t, Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hsplit : ∑ t : ZMod p, (ZMod.stdAddChar (val (shift t x)) : ℂ) =
        (ZMod.stdAddChar (val x) : ℂ) * ∑ t : ZMod p, (ZMod.stdAddChar (c * t) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hval t x, AddChar.map_add_eq_mul]
    rw [hsplit]
    have h0 : ∑ t : ZMod p, (ZMod.stdAddChar (c * t) : ℂ) = 0 := by
      have hmul := sum_stdAddChar_mul (N := p) c
      rw [ite_eq_right hc] at hmul; exact hmul
    rw [h0, mul_zero]
  exact (mul_eq_zero.mp hpS).resolve_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)

lemma isMonicDeg_add_lt {K : Type*} [Field K] {a b : K} {f v : EllipticCoordRing K 1 a b} {D : ℕ}
    (hf : EllipticCoordRing.IsMonicDeg f D) (hv : (EllipticCoordRing.normPoly v).degree < (D : ℕ)) :
    EllipticCoordRing.IsMonicDeg (f + v) D := by
  have hle : (EllipticCoordRing.normPoly (f + v)).degree ≤ (D : ℕ) :=
    (EllipticCoordRing.degInf_add_le f v).trans (max_le hf.2.1.le hv.le)
  have hcD : EllipticCoordRing.coeffE (f + v) D = 1 := by
    rw [EllipticCoordRing.coeffE_add, hf.2.2, EllipticCoordRing.coeffE_eq_zero_of_degInf_lt hv, add_zero]
  have hdeg : (EllipticCoordRing.normPoly (f + v)).degree = (D : ℕ) := by
    apply le_antisymm hle
    by_contra hlt; push Not at hlt
    have h0 := EllipticCoordRing.coeffE_eq_zero_of_degInf_lt hlt
    rw [hcD] at h0; exact one_ne_zero h0
  exact ⟨hf.1, hdeg, hcD⟩

/-- `[ADVANCE]` **UNCONDITIONAL LANG-TWISTED FENCE 1 VANISHING (`η ≠ 0`, EVERY `χ`, ALL `d ≥ 5`):**
For EVERY prime `p ≥ 5`, EVERY smooth short Weierstrass curve `E / 𝔽_p`, EVERY group character
`χ : AddChar E(𝔽_p) ℂ` (including ALL nontrivial Lang twists `α ≠ 0`!), every `(ξ, η)` with `η ≠ 0`,
and every `d ≥ 5`, `langDivCharSum hp5 hΔ χ ξ η d = 0`! -/
theorem langDivCharSum_eq_zero_of_eta_ne_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ η : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (hη : η ≠ 0)
    {d : ℕ} (hd : 5 ≤ d) :
    langDivCharSum hp5 hΔ χ ξ η d = 0 := by
  have hneg3 : (-3 * η : ZMod p) ≠ 0 := by
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
      have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      omega
    exact mul_ne_zero (neg_ne_zero.mpr h3) hη
  rw [langDivCharSum_eq_param_sum hp5 hΔ χ ξ η (by omega : 1 ≤ d)]
  have h1 : ∑ f : MonicDeg a b d,
      (ZMod.stdAddChar (ξ * EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) +
        η * EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3)) : ℂ) = 0 := by
    let v : EllipticCoordRing (ZMod p) 1 a b := EllipticCoordRing.eBasis a b (d - 3)
    have hv_lt : ∀ t : ZMod p, (EllipticCoordRing.normPoly (t • v)).degree < (d : ℕ) := fun t => by
      by_cases ht : t = 0
      · rw [ht, zero_smul, EllipticCoordRing.normPoly_zero, degree_zero]; exact WithBot.bot_lt_coe d
      · rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, degree_mul,
          EllipticCoordRing.normPoly_algebraMap, degree_C (pow_ne_zero 2 ht), zero_add,
          EllipticCoordRing.degInf_eBasis (by omega : d - 3 ≠ 1)]
        exact WithBot.coe_lt_coe.mpr (by omega : d - 3 < d)
    let shift : ZMod p → MonicDeg a b d → MonicDeg a b d :=
      fun t f => ⟨f.1 + t • v, isMonicDeg_add_lt f.2 (hv_lt t)⟩
    have hbij : ∀ t : ZMod p, Function.Bijective (shift t) := fun t =>
      Function.bijective_iff_has_inverse.mpr ⟨shift (-t),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_neg_cancel_right]),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_assoc, neg_add_cancel, add_zero])⟩
    refine sum_stdAddChar_shift_eq_zero shift hbij _ (-3 * η) hneg3 (fun t f => ?_)
    have hcf1 : EllipticCoordRing.coeffE (shift t f).1 (d - 1) = EllipticCoordRing.coeffE f.1 (d - 1) := by
      dsimp only [shift, v]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_right (by omega), mul_zero, add_zero]
    have hcf2 : EllipticCoordRing.coeffE (shift t f).1 (d - 2) = EllipticCoordRing.coeffE f.1 (d - 2) := by
      dsimp only [shift, v]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_right (by omega), mul_zero, add_zero]
    have hcf3 : EllipticCoordRing.coeffE (shift t f).1 (d - 3) = EllipticCoordRing.coeffE f.1 (d - 3) + t := by
      dsimp only [shift, v]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_left ⟨by omega, rfl⟩, mul_one]
    rw [EllipticCoordRing.quotTrace_X (shift t f).2, EllipticCoordRing.quotTrace_X f.2,
      EllipticCoordRing.quotTrace_Y (shift t f).2, EllipticCoordRing.quotTrace_Y f.2]
    simp_rw [ite_eq_right (by omega : d ≠ 2), hcf1, hcf2, hcf3]
    ring
  have h2 : ∑ Q : AffPt a b, χ Q.1 * ∑ f : MonicDegVanish a b (d + 1) Q.neg,
      (ZMod.stdAddChar (ξ * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) - Q.x) +
        η * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3) + Q.y)) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun Q _ => ?_
    suffices hinner : ∑ f : MonicDegVanish a b (d + 1) Q.neg,
        (ZMod.stdAddChar (ξ * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) - Q.x) +
          η * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3) + Q.y)) : ℂ) = 0 by
      rw [hinner, mul_zero]
    let e0 := EllipticCoordRing.eBasis a b (d - 2)
    let cQ : ZMod p := e0.fst.eval Q.neg.x + Q.neg.y * e0.snd.eval Q.neg.x
    let v : EllipticCoordRing (ZMod p) 1 a b := e0 - algebraMap (ZMod p) _ cQ
    have hv_van : v.fst.eval Q.neg.x + Q.neg.y * v.snd.eval Q.neg.x = 0 := by
      change (e0.fst - C cQ).eval Q.neg.x + Q.neg.y * (e0.snd - 0).eval Q.neg.x = 0
      simp only [eval_sub, eval_C, sub_zero, cQ]; ring
    have hv_lt : ∀ t : ZMod p, (EllipticCoordRing.normPoly (t • v)).degree < ((d + 1 : ℕ) : WithBot ℕ) := fun t => by
      by_cases ht : t = 0
      · rw [ht, zero_smul, EllipticCoordRing.normPoly_zero, degree_zero]; exact WithBot.bot_lt_coe (d + 1)
      · rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, degree_mul,
          EllipticCoordRing.normPoly_algebraMap, degree_C (pow_ne_zero 2 ht), zero_add]
        have hdeg_v : (EllipticCoordRing.normPoly v).degree ≤ ((d - 2 : ℕ) : WithBot ℕ) := by
          dsimp only [v]; rw [sub_eq_add_neg]
          refine (EllipticCoordRing.degInf_add_le _ _).trans (max_le
            (EllipticCoordRing.degInf_eBasis (by omega : d - 2 ≠ 1)).le ?_)
          rw [show -(algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) cQ) =
            algebraMap (ZMod p) _ (-cQ) from (map_neg _ _).symm, EllipticCoordRing.normPoly_algebraMap]
          exact degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _))
        exact hdeg_v.trans_lt (WithBot.coe_lt_coe.mpr (by omega : d - 2 < d + 1))
    let shift : ZMod p → MonicDegVanish a b (d + 1) Q.neg → MonicDegVanish a b (d + 1) Q.neg :=
      fun t f => ⟨f.1 + t • v, isMonicDeg_add_lt f.2.1 (hv_lt t), by
        change (f.1.fst + C t * v.fst).eval Q.neg.x + Q.neg.y * (f.1.snd + C t * v.snd).eval Q.neg.x = 0
        simp only [eval_add, eval_mul, eval_C]
        linear_combination f.2.2 + t * hv_van⟩
    have hbij : ∀ t : ZMod p, Function.Bijective (shift t) := fun t =>
      Function.bijective_iff_has_inverse.mpr ⟨shift (-t),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_neg_cancel_right]),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_assoc, neg_add_cancel, add_zero])⟩
    refine sum_stdAddChar_shift_eq_zero shift hbij _ (-3 * η) hneg3 (fun t f => ?_)
    have hcf_cQ : ∀ m ≥ 2, EllipticCoordRing.coeffE (algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) cQ) m = 0 := by
      intro m hm
      have hle : (EllipticCoordRing.normPoly (algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) cQ)).degree ≤ (0 : ℕ) := by
        rw [EllipticCoordRing.normPoly_algebraMap]; exact degree_C_le
      exact EllipticCoordRing.coeffE_eq_zero_of_degInf_le_lt hle (by omega)
    have hcf1 : EllipticCoordRing.coeffE (shift t f).1 d = EllipticCoordRing.coeffE f.1 d := by
      dsimp only [shift, v, e0]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_sub,
        EllipticCoordRing.coeffE_eBasis, ite_eq_right (by omega), hcf_cQ d (by omega)]; ring
    have hcf2 : EllipticCoordRing.coeffE (shift t f).1 (d - 1) = EllipticCoordRing.coeffE f.1 (d - 1) := by
      dsimp only [shift, v, e0]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_sub,
        EllipticCoordRing.coeffE_eBasis, ite_eq_right (by omega), hcf_cQ (d - 1) (by omega)]; ring
    have hcf3 : EllipticCoordRing.coeffE (shift t f).1 (d - 2) = EllipticCoordRing.coeffE f.1 (d - 2) + t := by
      dsimp only [shift, v, e0]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_sub,
        EllipticCoordRing.coeffE_eBasis, ite_eq_left ⟨by omega, rfl⟩, hcf_cQ (d - 2) (by omega)]; ring
    rw [EllipticCoordRing.quotTrace_X (shift t f).2.1, EllipticCoordRing.quotTrace_X f.2.1,
      EllipticCoordRing.quotTrace_Y (shift t f).2.1, EllipticCoordRing.quotTrace_Y f.2.1]
    simp_rw [ite_eq_right (by omega : d + 1 ≠ 2),
      show d + 1 - 1 = d by omega, show d + 1 - 2 = d - 1 by omega, show d + 1 - 3 = d - 2 by omega,
      hcf1, hcf2, hcf3]
    ring
  rw [h1, h2, add_zero]

/-- `[ADVANCE]` **UNCONDITIONAL LANG-TWISTED FENCE 1 VANISHING (`η = 0, ξ ≠ 0`, EVERY `χ`, ALL `d ≥ 4`):** -/
theorem langDivCharSum_eq_zero_of_eta_eq_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (hξ : ξ ≠ 0)
    {d : ℕ} (hd : 4 ≤ d) :
    langDivCharSum hp5 hΔ χ ξ 0 d = 0 := by
  have hneg2 : (-2 * ξ : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    exact mul_ne_zero (neg_ne_zero.mpr h2) hξ
  rw [langDivCharSum_eq_param_sum hp5 hΔ χ ξ 0 (by omega : 1 ≤ d)]
  have h1 : ∑ f : MonicDeg a b d,
      (ZMod.stdAddChar (ξ * EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) +
        0 * EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3)) : ℂ) = 0 := by
    let v : EllipticCoordRing (ZMod p) 1 a b := EllipticCoordRing.eBasis a b (d - 2)
    have hv_lt : ∀ t : ZMod p, (EllipticCoordRing.normPoly (t • v)).degree < (d : ℕ) := fun t => by
      by_cases ht : t = 0
      · rw [ht, zero_smul, EllipticCoordRing.normPoly_zero, degree_zero]; exact WithBot.bot_lt_coe d
      · rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, degree_mul,
          EllipticCoordRing.normPoly_algebraMap, degree_C (pow_ne_zero 2 ht), zero_add,
          EllipticCoordRing.degInf_eBasis (by omega : d - 2 ≠ 1)]
        exact WithBot.coe_lt_coe.mpr (by omega : d - 2 < d)
    let shift : ZMod p → MonicDeg a b d → MonicDeg a b d :=
      fun t f => ⟨f.1 + t • v, isMonicDeg_add_lt f.2 (hv_lt t)⟩
    have hbij : ∀ t : ZMod p, Function.Bijective (shift t) := fun t =>
      Function.bijective_iff_has_inverse.mpr ⟨shift (-t),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_neg_cancel_right]),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_assoc, neg_add_cancel, add_zero])⟩
    refine sum_stdAddChar_shift_eq_zero shift hbij _ (-2 * ξ) hneg2 (fun t f => ?_)
    have hcf1 : EllipticCoordRing.coeffE (shift t f).1 (d - 1) = EllipticCoordRing.coeffE f.1 (d - 1) := by
      dsimp only [shift, v]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_right (by omega), mul_zero, add_zero]
    have hcf2 : EllipticCoordRing.coeffE (shift t f).1 (d - 2) = EllipticCoordRing.coeffE f.1 (d - 2) + t := by
      dsimp only [shift, v]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_eBasis,
        ite_eq_left ⟨by omega, rfl⟩, mul_one]
    rw [EllipticCoordRing.quotTrace_X (shift t f).2, EllipticCoordRing.quotTrace_X f.2, hcf1, hcf2]
    ring
  have h2 : ∑ Q : AffPt a b, χ Q.1 * ∑ f : MonicDegVanish a b (d + 1) Q.neg,
      (ZMod.stdAddChar (ξ * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) - Q.x) +
        0 * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3) + Q.y)) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun Q _ => ?_
    suffices hinner : ∑ f : MonicDegVanish a b (d + 1) Q.neg,
        (ZMod.stdAddChar (ξ * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 2) - Q.x) +
          0 * (EllipticCoordRing.quotTrace f.1 (EllipticCoordRing.eBasis a b 3) + Q.y)) : ℂ) = 0 by
      rw [hinner, mul_zero]
    let e0 := EllipticCoordRing.eBasis a b (d - 1)
    let cQ : ZMod p := e0.fst.eval Q.neg.x + Q.neg.y * e0.snd.eval Q.neg.x
    let v : EllipticCoordRing (ZMod p) 1 a b := e0 - algebraMap (ZMod p) _ cQ
    have hv_van : v.fst.eval Q.neg.x + Q.neg.y * v.snd.eval Q.neg.x = 0 := by
      change (e0.fst - C cQ).eval Q.neg.x + Q.neg.y * (e0.snd - 0).eval Q.neg.x = 0
      simp only [eval_sub, eval_C, sub_zero, cQ]; ring
    have hv_lt : ∀ t : ZMod p, (EllipticCoordRing.normPoly (t • v)).degree < ((d + 1 : ℕ) : WithBot ℕ) := fun t => by
      by_cases ht : t = 0
      · rw [ht, zero_smul, EllipticCoordRing.normPoly_zero, degree_zero]; exact WithBot.bot_lt_coe (d + 1)
      · rw [Algebra.smul_def, EllipticCoordRing.normPoly_mul, degree_mul,
          EllipticCoordRing.normPoly_algebraMap, degree_C (pow_ne_zero 2 ht), zero_add]
        have hdeg_v : (EllipticCoordRing.normPoly v).degree ≤ ((d - 1 : ℕ) : WithBot ℕ) := by
          dsimp only [v]; rw [sub_eq_add_neg]
          refine (EllipticCoordRing.degInf_add_le _ _).trans (max_le
            (EllipticCoordRing.degInf_eBasis (by omega : d - 1 ≠ 1)).le ?_)
          rw [show -(algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) cQ) =
            algebraMap (ZMod p) _ (-cQ) from (map_neg _ _).symm, EllipticCoordRing.normPoly_algebraMap]
          exact degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _))
        exact hdeg_v.trans_lt (WithBot.coe_lt_coe.mpr (by omega : d - 1 < d + 1))
    let shift : ZMod p → MonicDegVanish a b (d + 1) Q.neg → MonicDegVanish a b (d + 1) Q.neg :=
      fun t f => ⟨f.1 + t • v, isMonicDeg_add_lt f.2.1 (hv_lt t), by
        change (f.1.fst + C t * v.fst).eval Q.neg.x + Q.neg.y * (f.1.snd + C t * v.snd).eval Q.neg.x = 0
        simp only [eval_add, eval_mul, eval_C]
        linear_combination f.2.2 + t * hv_van⟩
    have hbij : ∀ t : ZMod p, Function.Bijective (shift t) := fun t =>
      Function.bijective_iff_has_inverse.mpr ⟨shift (-t),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_neg_cancel_right]),
        fun f => Subtype.ext (by dsimp only [shift]; rw [neg_smul, add_assoc, neg_add_cancel, add_zero])⟩
    refine sum_stdAddChar_shift_eq_zero shift hbij _ (-2 * ξ) hneg2 (fun t f => ?_)
    have hcf_cQ : ∀ m ≥ 2, EllipticCoordRing.coeffE (algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) cQ) m = 0 := by
      intro m hm
      have hle : (EllipticCoordRing.normPoly (algebraMap (ZMod p) (EllipticCoordRing (ZMod p) 1 a b) cQ)).degree ≤ (0 : ℕ) := by
        rw [EllipticCoordRing.normPoly_algebraMap]; exact degree_C_le
      exact EllipticCoordRing.coeffE_eq_zero_of_degInf_le_lt hle (by omega)
    have hcf1 : EllipticCoordRing.coeffE (shift t f).1 d = EllipticCoordRing.coeffE f.1 d := by
      dsimp only [shift, v, e0]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_sub,
        EllipticCoordRing.coeffE_eBasis, ite_eq_right (by omega), hcf_cQ d (by omega)]; ring
    have hcf2 : EllipticCoordRing.coeffE (shift t f).1 (d - 1) = EllipticCoordRing.coeffE f.1 (d - 1) + t := by
      dsimp only [shift, v, e0]
      rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_smul, EllipticCoordRing.coeffE_sub,
        EllipticCoordRing.coeffE_eBasis, ite_eq_left ⟨by omega, rfl⟩, hcf_cQ (d - 1) (by omega)]; ring
    rw [EllipticCoordRing.quotTrace_X (shift t f).2.1, EllipticCoordRing.quotTrace_X f.2.1,
      show d + 1 - 1 = d by omega, show d + 1 - 2 = d - 1 by omega, hcf1, hcf2]
    ring
  rw [h1, h2, add_zero]

/-- Exact cardinality of `MonicDeg a b d` is `p ^ (d - 1)` for `d ≥ 2`, and `0` for `d = 1`. -/
lemma card_monicDeg {p : ℕ} [Fact p.Prime] (a b : ZMod p) {d : ℕ} (hd : 2 ≤ d) :
    Fintype.card (MonicDeg a b d) = p ^ (d - 1) := by
  rw [Fintype.card_congr (monicDegEquiv a b hd), Fintype.card_fun, ZMod.card, Fintype.card_coe]
  congr 1
  have h1 : 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  rw [Finset.card_erase_of_mem h1, Finset.card_range]

lemma card_monicDeg_one {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Fintype.card (MonicDeg a b 1) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun f => absurd f.2.1 (by omega)⟩

/-- Explicit equivalence `MonicDegVanish a b D Q ≃ (((Finset.range D).erase 1).erase 0 → K)` for `D ≥ 2`. -/
noncomputable def monicDegVanishEquiv {K : Type*} [Field K] (a b : K) {D : ℕ} (hD : 2 ≤ D)
    (Q : AffPt a b) :
    MonicDegVanish a b D Q ≃ ((((Finset.range D).erase 1).erase 0 : Finset ℕ) → K) where
  toFun f j := EllipticCoordRing.coeffE f.1 j.1
  invFun c :=
    let raw : MonicDeg a b D := (monicDegEquiv a b hD).symm fun j =>
      if h0 : j.1 = 0 then 0 else c ⟨j.1, Finset.mem_erase.mpr ⟨h0, j.2⟩⟩
    let c0 : K := -(raw.1.fst.eval Q.x + Q.y * raw.1.snd.eval Q.x)
    let u : EllipticCoordRing K 1 a b := raw.1 + algebraMap K _ c0
    have hu_monic : EllipticCoordRing.IsMonicDeg u D := by
      refine isMonicDeg_add_lt raw.2 ?_
      rw [EllipticCoordRing.normPoly_algebraMap]
      exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega : 0 < D))
    have hu_van : u.fst.eval Q.x + Q.y * u.snd.eval Q.x = 0 := by
      change (raw.1.fst + C c0).eval Q.x + Q.y * (raw.1.snd + 0).eval Q.x = 0
      simp only [eval_add, eval_C, add_zero, c0]; ring
    ⟨u, hu_monic, hu_van⟩
  left_inv f := by
    apply Subtype.ext; apply EllipticCoordRing.ext_coeffE; intro n
    let raw : MonicDeg a b D := (monicDegEquiv a b hD).symm fun j =>
      if h0 : j.1 = 0 then 0 else EllipticCoordRing.coeffE f.1 j.1
    let c0 : K := -(raw.1.fst.eval Q.x + Q.y * raw.1.snd.eval Q.x)
    have hraw_coeff : ∀ m, EllipticCoordRing.coeffE raw.1 m =
        if m = 0 then 0 else EllipticCoordRing.coeffE f.1 m := fun m => by
      by_cases hmD : m = D
      · subst m
        rw [ite_eq_right (by omega : D ≠ 0), raw.2.2.2, f.2.1.2.2]
      · by_cases hmem : m ∈ (Finset.range D).erase 1
        · have h := congrFun ((monicDegEquiv a b hD).apply_symm_apply
            (fun j => if h0 : j.1 = 0 then 0 else EllipticCoordRing.coeffE f.1 j.1)) ⟨m, hmem⟩
          simpa [raw, monicDegEquiv] using h
        · by_cases hm1 : m = 1
          · subst m; simp [EllipticCoordRing.coeffE]
          · have hgt : D < m := by
              simp only [Finset.mem_erase, Finset.mem_range, not_and_or, not_lt] at hmem; omega
            rw [ite_eq_right (by omega : m ≠ 0),
              EllipticCoordRing.coeffE_eq_zero_of_degInf_le_lt raw.2.2.1.le hgt,
              EllipticCoordRing.coeffE_eq_zero_of_degInf_le_lt f.2.1.2.1.le hgt]
    have hdiff : f.1 - raw.1 = algebraMap K _ (EllipticCoordRing.coeffE f.1 0) := by
      apply EllipticCoordRing.ext_coeffE; intro m
      rw [EllipticCoordRing.coeffE_sub, hraw_coeff m]
      by_cases hm0 : m = 0
      · subst m
        rw [ite_eq_left rfl, sub_zero]
        change EllipticCoordRing.coeffE f.1 0 = (C (EllipticCoordRing.coeffE f.1 0)).coeff 0
        rw [coeff_C_zero]
      · rw [ite_eq_right hm0, sub_self]
        have hle : (EllipticCoordRing.normPoly (algebraMap K (EllipticCoordRing K 1 a b)
            (EllipticCoordRing.coeffE f.1 0))).degree ≤ (0 : ℕ) := by
          rw [EllipticCoordRing.normPoly_algebraMap]; exact degree_C_le
        exact (EllipticCoordRing.coeffE_eq_zero_of_degInf_le_lt hle (by omega)).symm
    have hc0_eq : c0 = EllipticCoordRing.coeffE f.1 0 := by
      have hf_eq : f.1 = raw.1 + algebraMap K _ (EllipticCoordRing.coeffE f.1 0) := by
        linear_combination hdiff
      have hvan := f.2.2
      rw [hf_eq] at hvan
      change (raw.1.fst + C (EllipticCoordRing.coeffE f.1 0)).eval Q.x +
        Q.y * (raw.1.snd + 0).eval Q.x = 0 at hvan
      simp only [eval_add, eval_C, add_zero] at hvan
      dsimp only [c0]; linear_combination -hvan
    change EllipticCoordRing.coeffE (raw.1 + algebraMap K _ c0) n = EllipticCoordRing.coeffE f.1 n
    rw [hc0_eq, ← hdiff]; congr 1; ring
  right_inv c := by
    funext j
    have hj0 : j.1 ≠ 0 := (Finset.mem_erase.mp j.2).1
    have hj_in : j.1 ∈ (Finset.range D).erase 1 := (Finset.mem_erase.mp j.2).2
    have hle : ∀ x : K, (EllipticCoordRing.normPoly (algebraMap K (EllipticCoordRing K 1 a b) x)).degree ≤ (0 : ℕ) := fun x => by
      rw [EllipticCoordRing.normPoly_algebraMap]; exact degree_C_le
    dsimp only
    rw [EllipticCoordRing.coeffE_add, EllipticCoordRing.coeffE_eq_zero_of_degInf_le_lt (hle _) (by omega), add_zero]
    have h := congrFun ((monicDegEquiv a b hD).apply_symm_apply
      (fun k : ((Finset.range D).erase 1 : Finset ℕ) =>
        if h0 : k.1 = 0 then 0 else c ⟨k.1, Finset.mem_erase.mpr ⟨h0, k.2⟩⟩)) ⟨j.1, hj_in⟩
    simpa [monicDegEquiv, hj0] using h

/-- Exact cardinality of `MonicDegVanish a b (d + 1) Q` is `p ^ (d - 1)` for EVERY `d ≥ 1` and `Q`! -/
lemma card_monicDegVanish {p : ℕ} [Fact p.Prime] (a b : ZMod p) {d : ℕ} (hd : 1 ≤ d)
    (Q : AffPt a b) :
    Fintype.card (MonicDegVanish a b (d + 1) Q) = p ^ (d - 1) := by
  rw [Fintype.card_congr (monicDegVanishEquiv a b (by omega : 2 ≤ d + 1) Q),
    Fintype.card_fun, ZMod.card, Fintype.card_coe]
  congr 1
  have h1 : 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have h0 : 0 ∈ (Finset.range (d + 1)).erase 1 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
  rw [Finset.card_erase_of_mem h0, Finset.card_erase_of_mem h1, Finset.card_range]
  omega

/-- Character orthogonality on ANY finite `AddCommGroup`: if `χ ≠ 1`, then `∑ x : A, χ x = 0`. -/
lemma sum_addChar_eq_zero_of_ne_one {A : Type*} [AddCommGroup A] [Fintype A]
    (χ : AddChar A ℂ) (hχ : χ ≠ 1) :
    ∑ x : A, χ x = 0 := by
  have hex : ∃ a : A, χ a ≠ 1 := by
    by_contra h; push Not at h; apply hχ; ext a; exact h a
  obtain ⟨a, ha⟩ := hex
  have hmul : χ a * (∑ x : A, χ x) = ∑ x : A, χ x := by
    rw [Finset.mul_sum]
    simp_rw [← AddChar.map_add_eq_mul]
    exact Fintype.sum_bijective (fun x => a + x)
      ⟨fun _ _ h => add_left_cancel h, fun y => ⟨y - a, add_sub_cancel a y⟩⟩ _ _ (fun _ => rfl)
  have h0 : (χ a - 1) * (∑ x : A, χ x) = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha)

/-- Helper: splitting `∑ P : E(𝔽_p), χ P = 1 + ∑ Q : AffPt a b, χ Q.1`. -/
lemma sum_elliptic_addChar_split {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) :
    (∑ P : (shortWeierstrass a b).toAffine.Point, χ P) =
      1 + ∑ Q : AffPt a b, χ Q.1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : (shortWeierstrass a b).toAffine.Point)),
    AddChar.map_zero_eq_one]
  congr 1
  refine Finset.sum_bij (fun P hP => (⟨P, (Finset.mem_erase.mp hP).1⟩ : AffPt a b))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun Q _ => ⟨Q.1, Finset.mem_erase.mpr ⟨Q.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    (fun _ _ => rfl)

/-- `[ADVANCE]` **PURE LANG-CHARACTER SLICE (`ξ = η = 0, χ ≠ 1`): `c_1(χ, 0, 0) = -1` AND `c_d(χ, 0, 0) = 0` (`∀ d ≥ 2`)!** -/
theorem langDivCharSum_one_of_zero_zero
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (hχ : χ ≠ 1) :
    langDivCharSum hp5 hΔ χ 0 0 1 = -1 := by
  rw [langDivCharSum_eq_param_sum hp5 hΔ χ 0 0 le_rfl]
  simp only [zero_mul, add_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, card_monicDeg_one, card_monicDegVanish a b le_rfl,
    Nat.sub_self, pow_zero, Nat.cast_zero, Nat.cast_one, zero_add]
  have hsum0 := sum_addChar_eq_zero_of_ne_one χ hχ
  rw [sum_elliptic_addChar_split] at hsum0
  linear_combination hsum0

theorem langDivCharSum_eq_zero_of_zero_zero
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (hχ : χ ≠ 1)
    {d : ℕ} (hd : 2 ≤ d) :
    langDivCharSum hp5 hΔ χ 0 0 d = 0 := by
  rw [langDivCharSum_eq_param_sum hp5 hΔ χ 0 0 (by omega : 1 ≤ d)]
  simp only [zero_mul, add_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, card_monicDeg a b hd, card_monicDegVanish a b (by omega : 1 ≤ d)]
  have hfac : ((p ^ (d - 1) : ℕ) : ℂ) + ∑ Q : AffPt a b, χ Q.1 * ((p ^ (d - 1) : ℕ) : ℂ) =
      ((p ^ (d - 1) : ℕ) : ℂ) * (1 + ∑ Q : AffPt a b, χ Q.1) := by
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun Q _ => by ring
  rw [hfac, ← sum_elliptic_addChar_split, sum_addChar_eq_zero_of_ne_one χ hχ, mul_zero]

end FrobeniusDescentAndBijection

end Section4IdealFactorizationAndBijection

/-! ## Section 5: Lang-Twisted Euler Product, Newton's Identities, Complete Stage 1 Fence 1 Discharge,
    & Unconditional All-Smooth All-`m` Lang Exact Sequence -/

section Section5LangEulerProductAndFence1

open scoped Classical
open Polynomial

/-! ### 5A. Elliptic Frobenius, Trace, & Lang-Twisted Character Sums over Arbitrary Finite `K / 𝔽_p` -/

/-- Frobenius `p`-th power `ZMod p`-algebra endomorphism on any `K` of char `p`. -/
noncomputable def frobRingHom (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K] :
    K →+* K :=
  letI : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  frobenius K p

lemma frobRingHom_apply {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K] (x : K) :
    frobRingHom p K x = x ^ p := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  change frobenius K p x = x ^ p; simp [frobenius_def]

lemma frobRingHom_algebraMap {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K]
    (c : ZMod p) :
    frobRingHom p K (algebraMap (ZMod p) K c) = algebraMap (ZMod p) K c := by
  rw [frobRingHom_apply, ← map_pow, ZMod.pow_card]

/-- Frobenius endomorphism `Frob_p(x, y) = (x^p, y^p)` on `E(K)` for ANY `ZMod p`-algebra field `K`. -/
noncomputable def frobPtK {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] :
    (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point →+
      (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point :=
  castWeierstrassHom (frobRingHom_algebraMap K a) (frobRingHom_algebraMap K b)
    (shortWeierstrassPointMap (frobRingHom p K) (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b))

/-- Lang endomorphism `L(Q) = Frob_p(Q) - Q` on `E(K)`. -/
noncomputable def langPtK {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] :
    (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point →+
      (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point :=
  frobPtK K - AddMonoidHom.id _

private lemma addMonoidHom_iterate_add' {A : Type*} [AddCommMonoid A] (f : A →+ A) (i : ℕ)
    (x y : A) : (f^[i]) (x + y) = (f^[i]) x + (f^[i]) y := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- Elliptic-curve trace `Tr_m(P) = ∑_{i < m} Frob_p^i(P)` on `E(K)`. -/
noncomputable def tracePtK {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K] (m : ℕ) :
    (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point →+
      (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point where
  toFun P := ∑ i ∈ Finset.range m, ((frobPtK (a := a) (b := b) K)^[i]) P
  map_zero' := by
    have hz : ∀ i : ℕ, ((frobPtK (a := a) (b := b) K)^[i]) 0 = 0 := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]
    simp [hz]
  map_add' P Q := by simp only [addMonoidHom_iterate_add', Finset.sum_add_distrib]

lemma frobPtK_some {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K]
    {x y : K} (hns : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Nonsingular x y)
    (hns' : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Nonsingular (x ^ p) (y ^ p)) :
    frobPtK (a := a) (b := b) K (WeierstrassCurve.Affine.Point.some x y hns) =
      WeierstrassCurve.Affine.Point.some (x ^ p) (y ^ p) hns' := by
  dsimp only [frobPtK]
  have h1 : shortWeierstrassPointMap (frobRingHom p K) (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)
      (WeierstrassCurve.Affine.Point.some x y hns) =
      WeierstrassCurve.Affine.Point.some (x ^ p) (y ^ p)
        (by rw [← frobRingHom_apply K x, ← frobRingHom_apply K y]
            exact (shortWeierstrass_nonsingular_map_iff (frobRingHom p K) _ _ x y).mpr hns) := by
    dsimp only [shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp only [frobRingHom_apply]
  exact castWeierstrassHom_some (frobRingHom_algebraMap K a) (frobRingHom_algebraMap K b) _ _ (x ^ p) (y ^ p) _ hns' h1

lemma frobPtK_iter_some {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K]
    {x y : K} (hns : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Nonsingular x y) :
    ∀ i : ℕ, ∃ hns',
      ((frobPtK (a := a) (b := b) K)^[i]) (WeierstrassCurve.Affine.Point.some x y hns) =
        WeierstrassCurve.Affine.Point.some (x ^ (p ^ i)) (y ^ (p ^ i)) hns'
  | 0 => ⟨by simpa using hns, by simp⟩
  | i + 1 => by
    obtain ⟨hns_i, hi⟩ := frobPtK_iter_some K hns i
    have hns_next : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Nonsingular
        ((x ^ (p ^ i)) ^ p) ((y ^ (p ^ i)) ^ p) := by
      have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p K)
        (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) (x ^ (p ^ i)) (y ^ (p ^ i))).mpr hns_i
      rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
    have hxpow : (x ^ (p ^ i)) ^ p = x ^ (p ^ (i + 1)) := by rw [← pow_mul, ← pow_succ]
    have hypow : (y ^ (p ^ i)) ^ p = y ^ (p ^ (i + 1)) := by rw [← pow_mul, ← pow_succ]
    have hns' : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Nonsingular
        (x ^ (p ^ (i + 1))) (y ^ (p ^ (i + 1))) := by
      rwa [hxpow, hypow] at hns_next
    refine ⟨hns', ?_⟩
    rw [Function.iterate_succ_apply', hi, frobPtK_some K hns_i hns_next]
    simp only [hxpow, hypow]

lemma frobPtK_iter_card {p m : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m)
    (P : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point) :
    ((frobPtK (a := a) (b := b) K)^[m]) P = P := by
  cases P with
  | zero =>
    have hz : ∀ i : ℕ, ((frobPtK (a := a) (b := b) K)^[i]) 0 = 0 := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]
    exact hz m
  | some x y hns =>
    obtain ⟨hns', hiter⟩ := frobPtK_iter_some K hns m
    rw [hiter]
    have hx : x ^ (p ^ m) = x := by rw [← hcard, FiniteField.pow_card]
    have hy : y ^ (p ^ m) = y := by rw [← hcard, FiniteField.pow_card]
    simp only [hx, hy]

lemma frobPtK_fixed_iff_mem_base {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod p) K]
    (P : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point) :
    frobPtK (a := a) (b := b) K P = P ↔
      ∃ Q : (shortWeierstrass a b).toAffine.Point,
        shortWeierstrassPointMap (algebraMap (ZMod p) K) a b Q = P := by
  constructor
  · intro hfix
    cases P with
    | zero => exact ⟨0, map_zero _⟩
    | some x y hns =>
      have hns' : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Nonsingular (x ^ p) (y ^ p) := by
        have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p K)
          (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) x y).mpr hns
        rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
      rw [frobPtK_some K hns hns', WeierstrassCurve.Affine.Point.some.injEq] at hfix
      obtain ⟨x₀, hx₀⟩ := (frob_fix_iff_mem_zmod x).mp hfix.1
      obtain ⟨y₀, hy₀⟩ := (frob_fix_iff_mem_zmod y).mp hfix.2
      have hns₀ : (shortWeierstrass a b).toAffine.Nonsingular x₀ y₀ := by
        rw [← shortWeierstrass_nonsingular_map_iff (algebraMap (ZMod p) K) a b x₀ y₀, hx₀, hy₀]
        exact hns
      refine ⟨WeierstrassCurve.Affine.Point.some x₀ y₀ hns₀, ?_⟩
      dsimp only [shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      simp only [hx₀, hy₀]
  · rintro ⟨Q, rfl⟩
    cases Q with
    | zero =>
      change frobPtK K (shortWeierstrassPointMap (algebraMap (ZMod p) K) a b 0) =
        shortWeierstrassPointMap (algebraMap (ZMod p) K) a b 0
      rw [map_zero, map_zero]
    | some x y hns =>
      dsimp only [shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hx : (algebraMap (ZMod p) K x) ^ p = algebraMap (ZMod p) K x := by rw [← map_pow, ZMod.pow_card]
      have hy : (algebraMap (ZMod p) K y) ^ p = algebraMap (ZMod p) K y := by rw [← map_pow, ZMod.pow_card]
      have hns' : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Nonsingular
          ((algebraMap (ZMod p) K x) ^ p) ((algebraMap (ZMod p) K y) ^ p) := by
        rw [hx, hy]; exact (shortWeierstrass_nonsingular_map_iff (algebraMap (ZMod p) K) a b x y).mpr hns
      rw [frobPtK_some K _ hns']
      simp only [hx, hy]

lemma frobPtK_tracePtK {p m : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) (hm : 1 ≤ m)
    (P : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point) :
    frobPtK (a := a) (b := b) K (tracePtK (a := a) (b := b) K m P) = tracePtK (a := a) (b := b) K m P := by
  dsimp only [tracePtK, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum]
  have hshift : ∀ i : ℕ, frobPtK K (((frobPtK K)^[i]) P) = ((frobPtK K)^[i + 1]) P := fun i =>
    (Function.iterate_succ_apply' (frobPtK K) i P).symm
  simp_rw [hshift]
  have hm1 : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm1, Finset.sum_range_succ, ← hm1, frobPtK_iter_card K hcard P]
  conv_rhs => rw [hm1, Finset.sum_range_succ', Function.iterate_zero_apply]

lemma tracePtK_langPtK_eq_zero {p m : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m)
    (Q : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point) :
    tracePtK (a := a) (b := b) K m (langPtK (a := a) (b := b) K Q) = 0 := by
  dsimp only [tracePtK, langPtK, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.sub_apply,
    AddMonoidHom.id_apply]
  have hiter_sub : ∀ i : ℕ, ((frobPtK K)^[i]) (frobPtK K Q - Q) =
      ((frobPtK K)^[i + 1]) Q - ((frobPtK K)^[i]) Q := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, map_sub,
        ← Function.iterate_succ_apply' (frobPtK K) (i + 1) Q,
        ← Function.iterate_succ_apply' (frobPtK K) i Q]
  simp_rw [hiter_sub]
  have htele : ∀ r : ℕ, ∑ i ∈ Finset.range r, (((frobPtK K)^[i + 1]) Q - ((frobPtK K)^[i]) Q) =
      ((frobPtK K)^[r]) Q - Q := fun r => by
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; abel
  rw [htele m, frobPtK_iter_card K hcard Q, sub_self]

/-- Base-field projection `Tr_{K/𝔽_p}(P) ∈ E(𝔽_p)` of `tracePtK K m P`. -/
noncomputable def tracePtBase {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] (m : ℕ)
    (P : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point) :
    (shortWeierstrass a b).toAffine.Point :=
  if h : ∃ Q : (shortWeierstrass a b).toAffine.Point,
      shortWeierstrassPointMap (algebraMap (ZMod p) K) a b Q = tracePtK (a := a) (b := b) K m P
  then Classical.choose h else 0

lemma shortWeierstrassPointMap_tracePtBase {p m : ℕ} [Fact p.Prime] {a b : ZMod p}
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m) (hm : 1 ≤ m)
    (P : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point) :
    shortWeierstrassPointMap (algebraMap (ZMod p) K) a b (tracePtBase (a := a) (b := b) K m P) =
      tracePtK (a := a) (b := b) K m P := by
  have hex : ∃ Q : (shortWeierstrass a b).toAffine.Point,
      shortWeierstrassPointMap (algebraMap (ZMod p) K) a b Q = tracePtK (a := a) (b := b) K m P :=
    (frobPtK_fixed_iff_mem_base K _).mp (frobPtK_tracePtK K hcard hm P)
  unfold tracePtBase
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

lemma tracePtBase_one {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (P : (shortWeierstrass a b).toAffine.Point) :
    tracePtBase (a := a) (b := b) (ZMod p) 1 P = P := by
  have hcard : Fintype.card (ZMod p) = p ^ 1 := by rw [ZMod.card, pow_one]
  have h := shortWeierstrassPointMap_tracePtBase (a := a) (b := b) (ZMod p) hcard le_rfl P
  have hid : ∀ Q : (shortWeierstrass a b).toAffine.Point,
      shortWeierstrassPointMap (algebraMap (ZMod p) (ZMod p)) a b Q = Q := fun Q => by
    cases Q <;> rfl
  have htr : tracePtK (a := a) (b := b) (ZMod p) 1 P = P := by
    dsimp only [tracePtK, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; simp
  rw [hid, htr] at h
  exact h

/-- **The Full `E1` Lang-Twisted Elliptic Character Sum over ANY finite extension `K / 𝔽_p`:**
`S_m(χ, ξ, η) = ∑_{P ∈ E_aff(K)} χ(Tr_m(P)) * ψ_p(Tr_{K/𝔽_p}(ξ x(P) + η y(P)))`. -/
noncomputable def langEllipticCharSum {p : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (m : ℕ) (a b : ZMod p)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p) : ℂ :=
  let WK := (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine
  ∑ P ∈ (Finset.univ : Finset WK.Point).erase 0,
    χ (tracePtBase (a := a) (b := b) K m P) *
      (ZMod.stdAddChar (fieldFrobTrace (p := p) m
        (algebraMap (ZMod p) K ξ * affPointX P + algebraMap (ZMod p) K η * affPointY P)) : ℂ)

lemma langEllipticCharSum_one {p : ℕ} [Fact p.Prime] (a b : ZMod p)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p) :
    langEllipticCharSum (ZMod p) 1 a b χ ξ η =
      ∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0,
        χ P * (ZMod.stdAddChar (ξ * affPointX P + η * affPointY P) : ℂ) := by
  unfold langEllipticCharSum
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [Algebra.algebraMap_self, RingHom.id_apply, fieldFrobTrace_one, tracePtBase_one]

/-- Canonical sequence `S_m(χ, ξ, η)` over `ZMod p` (at `m = 1`) and `GaloisField p m` (at `m ≥ 2`). -/
noncomputable def langEllipticSumSeq {p : ℕ} [Fact p.Prime] (a b : ZMod p)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p) (m : ℕ) : ℂ :=
  if m = 1 then
    langEllipticCharSum (ZMod p) 1 a b χ ξ η
  else if 1 ≤ m then
    letI : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
    langEllipticCharSum (GaloisField p m) m a b χ ξ η
  else 0

lemma langEllipticCharSum_congr {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    {K₁ K₂ : Type*} [Field K₁] [Fintype K₁] [DecidableEq K₁] [Algebra (ZMod p) K₁]
    [Field K₂] [Fintype K₂] [DecidableEq K₂] [Algebra (ZMod p) K₂]
    (hcard₁ : Fintype.card K₁ = p ^ m) (hcard₂ : Fintype.card K₂ = p ^ m)
    (e : K₁ ≃ₐ[ZMod p] K₂) (a b : ZMod p)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p) :
    langEllipticCharSum K₁ m a b χ ξ η = langEllipticCharSum K₂ m a b χ ξ η := by
  have htr : ∀ z : K₁, fieldFrobTrace (p := p) m (e z) = fieldFrobTrace (p := p) m z := fun z => by
    apply (algebraMap (ZMod p) K₂).injective
    rw [algebraMap_fieldFrobTrace hm hcard₂, ← AlgEquiv.commutes e,
      algebraMap_fieldFrobTrace hm hcard₁, map_sum]
    refine Finset.sum_congr rfl fun i _ => (map_pow e z (p ^ i)).symm
  have hea : e.toRingHom (algebraMap (ZMod p) K₁ a) = algebraMap (ZMod p) K₂ a := AlgEquiv.commutes e a
  have heb : e.toRingHom (algebraMap (ZMod p) K₁ b) = algebraMap (ZMod p) K₂ b := AlgEquiv.commutes e b
  let mapE : (shortWeierstrass (algebraMap (ZMod p) K₁ a) (algebraMap (ZMod p) K₁ b)).toAffine.Point →+
      (shortWeierstrass (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b)).toAffine.Point :=
    castWeierstrassMap hea heb
      (shortWeierstrassPointMap e.toRingHom (algebraMap (ZMod p) K₁ a) (algebraMap (ZMod p) K₁ b))
  have hmapE_some : ∀ x y hns hns',
      mapE (WeierstrassCurve.Affine.Point.some x y hns) =
        WeierstrassCurve.Affine.Point.some (e x) (e y) hns' := fun x y hns hns' => by
    dsimp only [mapE]
    exact castWeierstrassMap_some hea heb _ _ _ _ _ _ rfl
  have hmapE_inj : Function.Injective mapE := by
    intro P Q hPQ
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y hns =>
        have hns' : (shortWeierstrass (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b)).toAffine.Nonsingular (e x) (e y) := by
          have h := (shortWeierstrass_nonsingular_map_iff e.toRingHom (algebraMap (ZMod p) K₁ a) (algebraMap (ZMod p) K₁ b) x y).mpr hns
          rwa [hea, heb] at h
        change mapE 0 = _ at hPQ
        rw [map_zero, hmapE_some x y hns hns'] at hPQ
        exact absurd hPQ.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        have hns' : (shortWeierstrass (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b)).toAffine.Nonsingular (e x₁) (e y₁) := by
          have h := (shortWeierstrass_nonsingular_map_iff e.toRingHom (algebraMap (ZMod p) K₁ a) (algebraMap (ZMod p) K₁ b) x₁ y₁).mpr h₁
          rwa [hea, heb] at h
        change _ = mapE 0 at hPQ
        rw [map_zero, hmapE_some x₁ y₁ h₁ hns'] at hPQ
        exact absurd hPQ (WeierstrassCurve.Affine.Point.some_ne_zero _)
      | some x₂ y₂ h₂ =>
        have hns₁' : (shortWeierstrass (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b)).toAffine.Nonsingular (e x₁) (e y₁) := by
          have h := (shortWeierstrass_nonsingular_map_iff e.toRingHom (algebraMap (ZMod p) K₁ a) (algebraMap (ZMod p) K₁ b) x₁ y₁).mpr h₁
          rwa [hea, heb] at h
        have hns₂' : (shortWeierstrass (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b)).toAffine.Nonsingular (e x₂) (e y₂) := by
          have h := (shortWeierstrass_nonsingular_map_iff e.toRingHom (algebraMap (ZMod p) K₁ a) (algebraMap (ZMod p) K₁ b) x₂ y₂).mpr h₂
          rwa [hea, heb] at h
        rw [hmapE_some x₁ y₁ h₁ hns₁', hmapE_some x₂ y₂ h₂ hns₂', WeierstrassCurve.Affine.Point.some.injEq] at hPQ
        have hx := e.injective hPQ.1
        have hy := e.injective hPQ.2
        subst hx; subst hy; rfl
  have hmapE_frob : ∀ P, mapE (frobPtK K₁ P) = frobPtK K₂ (mapE P) := fun P => by
    cases P with
    | zero => change mapE (frobPtK K₁ 0) = frobPtK K₂ (mapE 0); rw [map_zero, map_zero, map_zero]
    | some x y hns =>
      have hns1 : (shortWeierstrass (algebraMap (ZMod p) K₁ a) (algebraMap (ZMod p) K₁ b)).toAffine.Nonsingular (x ^ p) (y ^ p) := by
        have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p K₁) (algebraMap (ZMod p) K₁ a) (algebraMap (ZMod p) K₁ b) x y).mpr hns
        rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
      have hns2 : (shortWeierstrass (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b)).toAffine.Nonsingular (e x) (e y) := by
        have h := (shortWeierstrass_nonsingular_map_iff e.toRingHom (algebraMap (ZMod p) K₁ a) (algebraMap (ZMod p) K₁ b) x y).mpr hns
        rwa [hea, heb] at h
      have hns3 : (shortWeierstrass (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b)).toAffine.Nonsingular ((e x) ^ p) ((e y) ^ p) := by
        have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p K₂) (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b) (e x) (e y)).mpr hns2
        rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
      have hns3' : (shortWeierstrass (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b)).toAffine.Nonsingular (e (x ^ p)) (e (y ^ p)) := by
        rwa [map_pow, map_pow]
      rw [frobPtK_some K₁ hns hns1, hmapE_some _ _ hns1 hns3', hmapE_some x y hns hns2, frobPtK_some K₂ hns2 hns3]
      simp only [map_pow]
  have hmapE_iter : ∀ i P, mapE (((frobPtK K₁)^[i]) P) = ((frobPtK K₂)^[i]) (mapE P) := fun i P => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hmapE_frob, ih]
  have hmapE_base : ∀ Q : (shortWeierstrass a b).toAffine.Point,
      mapE (shortWeierstrassPointMap (algebraMap (ZMod p) K₁) a b Q) =
        shortWeierstrassPointMap (algebraMap (ZMod p) K₂) a b Q := fun Q => by
    cases Q with
    | zero =>
      change mapE (shortWeierstrassPointMap (algebraMap (ZMod p) K₁) a b 0) =
        shortWeierstrassPointMap (algebraMap (ZMod p) K₂) a b 0
      rw [map_zero, map_zero, map_zero]
    | some x y hns =>
      have hns1 := (shortWeierstrass_nonsingular_map_iff (algebraMap (ZMod p) K₁) a b x y).mpr hns
      have hns2 := (shortWeierstrass_nonsingular_map_iff (algebraMap (ZMod p) K₂) a b x y).mpr hns
      have hns2' : (shortWeierstrass (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b)).toAffine.Nonsingular
          (e (algebraMap (ZMod p) K₁ x)) (e (algebraMap (ZMod p) K₁ y)) := by
        rwa [AlgEquiv.commutes, AlgEquiv.commutes]
      change mapE (WeierstrassCurve.Affine.Point.some _ _ hns1) = WeierstrassCurve.Affine.Point.some _ _ hns2
      rw [hmapE_some _ _ hns1 hns2']
      simp only [AlgEquiv.commutes]
  have hmapE_trBase : ∀ P, tracePtBase (a := a) (b := b) K₂ m (mapE P) = tracePtBase (a := a) (b := b) K₁ m P := fun P => by
    apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) K₂) a b
    rw [shortWeierstrassPointMap_tracePtBase K₂ hcard₂ hm, ← hmapE_base,
      shortWeierstrassPointMap_tracePtBase K₁ hcard₁ hm]
    dsimp only [tracePtK, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => (hmapE_iter i P).symm
  unfold langEllipticCharSum
  refine Finset.sum_bij (fun P _ => mapE P) ?_ ?_ ?_ ?_
  · intro P hP
    refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hP).1 (hmapE_inj (h0.trans (map_zero mapE).symm)),
      Finset.mem_univ _⟩
  · intro P₁ _ P₂ _ h; exact hmapE_inj h
  · intro Q hQ
    cases Q with
    | zero => exact absurd rfl (Finset.mem_erase.mp hQ).1
    | some x y hns =>
      have hns1 : (shortWeierstrass (algebraMap (ZMod p) K₁ a) (algebraMap (ZMod p) K₁ b)).toAffine.Nonsingular
          (e.symm x) (e.symm y) := by
        have h := (shortWeierstrass_nonsingular_map_iff e.symm.toRingHom
          (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b) x y).mpr hns
        have ha' : e.symm.toRingHom (algebraMap (ZMod p) K₂ a) = algebraMap (ZMod p) K₁ a := AlgEquiv.commutes e.symm a
        have hb' : e.symm.toRingHom (algebraMap (ZMod p) K₂ b) = algebraMap (ZMod p) K₁ b := AlgEquiv.commutes e.symm b
        rwa [ha', hb'] at h
      refine ⟨WeierstrassCurve.Affine.Point.some (e.symm x) (e.symm y) hns1,
        Finset.mem_erase.mpr ⟨WeierstrassCurve.Affine.Point.some_ne_zero _, Finset.mem_univ _⟩, ?_⟩
      have hns' : (shortWeierstrass (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b)).toAffine.Nonsingular
          (e (e.symm x)) (e (e.symm y)) := by rwa [e.apply_symm_apply, e.apply_symm_apply]
      rw [hmapE_some _ _ hns1 hns']; simp only [e.apply_symm_apply]
  · intro P hP
    rw [hmapE_trBase P]
    congr 3
    cases P with
    | zero => exact absurd rfl (Finset.mem_erase.mp hP).1
    | some x y hns =>
      have hns' : (shortWeierstrass (algebraMap (ZMod p) K₂ a) (algebraMap (ZMod p) K₂ b)).toAffine.Nonsingular (e x) (e y) := by
        have h := (shortWeierstrass_nonsingular_map_iff e.toRingHom (algebraMap (ZMod p) K₁ a) (algebraMap (ZMod p) K₁ b) x y).mpr hns
        rwa [hea, heb] at h
      rw [hmapE_some x y hns hns']
      change fieldFrobTrace (p := p) m (algebraMap (ZMod p) K₁ ξ * x + algebraMap (ZMod p) K₁ η * y) =
        fieldFrobTrace (p := p) m (algebraMap (ZMod p) K₂ ξ * e x + algebraMap (ZMod p) K₂ η * e y)
      rw [← htr]
      congr 1; simp only [map_add, map_mul, AlgEquiv.commutes]

/-! ### 5B. Fixed Subfields, Frobenius-Fixed Points, Closed-Point Lang-Twisted Euler Product, & Newton's Identities -/

/-- `m`-th iterate of Frobenius `z ↦ z^(p^m)` as a ring automorphism of `AlgebraicClosure (ZMod p)`. -/
noncomputable def frobPow (p : ℕ) [Fact p.Prime] : ℕ →
    (AlgebraicClosure (ZMod p) ≃+* AlgebraicClosure (ZMod p))
  | 0 => RingEquiv.refl _
  | m + 1 => (frobPow p m).trans (frobAlgClos p)

lemma frobPow_apply {p : ℕ} [Fact p.Prime] (m : ℕ) (z : AlgebraicClosure (ZMod p)) :
    frobPow p m z = z ^ (p ^ m) := by
  induction m with
  | zero => simp [frobPow]
  | succ m ih =>
    change frobAlgClos p (frobPow p m z) = _
    rw [frobAlgClos_apply, ih, ← pow_mul, pow_succ]

lemma frobPow_algebraMap {p : ℕ} [Fact p.Prime] (m : ℕ) (c : ZMod p) :
    frobPow p m (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change frobAlgClos p (frobPow p m _) = _
    rw [ih, frobAlgClos_algebraMap]

lemma frobAffPt_iterate_x {p : ℕ} [Fact p.Prime] {a b : ZMod p} (m : ℕ)
    (P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) :
    ((frobAffPt a b)^[m] P).x = P.x ^ (p ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', affPtAut_x, frobAlgClos_apply, ih, ← pow_mul, pow_succ]

lemma frobAffPt_iterate_y {p : ℕ} [Fact p.Prime] {a b : ZMod p} (m : ℕ)
    (P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) :
    ((frobAffPt a b)^[m] P).y = P.y ^ (p ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', affPtAut_y, frobAlgClos_apply, ih, ← pow_mul, pow_succ]

/-- The fixed subfield `K_m = {z ∈ AlgebraicClosure (ZMod p) | z^(p^m) = z}` of cardinality `p^m`. -/
noncomputable def fixedSubfield (p m : ℕ) [Fact p.Prime] : Subfield (AlgebraicClosure (ZMod p)) where
  carrier := { z | frobPow p m z = z }
  mul_mem' {x y} hx hy := by change frobPow p m (x * y) = x * y; rw [map_mul, hx, hy]
  one_mem' := map_one (frobPow p m)
  add_mem' {x y} hx hy := by change frobPow p m (x + y) = x + y; rw [map_add, hx, hy]
  zero_mem' := map_zero (frobPow p m)
  neg_mem' {x} hx := by change frobPow p m (-x) = -x; rw [map_neg, hx]
  inv_mem' {x} hx := by change frobPow p m x⁻¹ = x⁻¹; rw [map_inv₀, hx]

noncomputable instance instAlgebraFixedSubfield (p m : ℕ) [Fact p.Prime] :
    Algebra (ZMod p) (fixedSubfield p m) :=
  RingHom.toAlgebra
    { toFun := fun c => ⟨algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c, frobPow_algebraMap m c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }

lemma algebraMap_fixedSubfield_val {p m : ℕ} [Fact p.Prime] (c : ZMod p) :
    (algebraMap (ZMod p) (fixedSubfield p m) c : AlgebraicClosure (ZMod p)) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c := rfl

lemma fixedSubfield_fintype_and_card {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m) :
    ∃ inst : Fintype (fixedSubfield p m), @Fintype.card (fixedSubfield p m) inst = p ^ m := by
  let L := AlgebraicClosure (ZMod p)
  have hchar : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  let P : L[X] := X ^ (p ^ m) - X
  have hpm_gt1 : 1 < p ^ m := by
    calc 1 < p := hp.out.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.out.pos hm
  have hP_deg : P.natDegree = p ^ m := by
    have hlt : (X : L[X]).natDegree < (X ^ (p ^ m) : L[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]; exact hpm_gt1
    exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow (p ^ m))
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hP_deg; exact (by omega : p ^ m ≠ 0) hP_deg.symm
  have hderiv : Polynomial.derivative P = -1 := by
    dsimp only [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hpm0 : ((p ^ m : ℕ) : L) = 0 := by
      rw [CharP.cast_eq_zero_iff L p]
      exact dvd_pow_self p (by omega)
    rw [hpm0, map_zero, zero_mul, zero_sub]
  have hsep : Polynomial.Separable P := by
    unfold Polynomial.Separable
    refine ⟨0, -1, ?_⟩
    rw [hderiv]; ring
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots hsep
  have hcards : P.roots.card = p ^ m := by
    rw [← hP_deg]
    exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have hmem_iff : ∀ z : L, z ∈ fixedSubfield p m ↔ z ∈ P.roots.toFinset := fun z => by
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot]
    change frobPow p m z = z ↔ eval z (X ^ (p ^ m) - X) = 0
    rw [frobPow_apply, eval_sub, eval_pow, eval_X, sub_eq_zero]
  let e : fixedSubfield p m ≃ { z : L // z ∈ P.roots.toFinset } :=
    { toFun := fun z => ⟨z.1, (hmem_iff z.1).mp z.2⟩
      invFun := fun z => ⟨z.1, (hmem_iff z.1).mpr z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Fintype (fixedSubfield p m) := Fintype.ofEquiv _ e.symm
  refine ⟨inferInstance, ?_⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcards]


/-- Points of `AffPt aL bL` fixed by `(frobAffPt a b)^[m]`. -/
abbrev FixPt {p : ℕ} [Fact p.Prime] (a b : ZMod p) (m : ℕ) : Type _ :=
  { P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
              (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b) //
    (frobAffPt a b)^[m] P = P }

lemma fixPt_x_mem {p : ℕ} [Fact p.Prime] {a b : ZMod p} {m : ℕ} (P : FixPt a b m) :
    P.1.x ∈ fixedSubfield p m := by
  change frobPow p m P.1.x = P.1.x
  rw [frobPow_apply, ← frobAffPt_iterate_x, P.2]

lemma fixPt_y_mem {p : ℕ} [Fact p.Prime] {a b : ZMod p} {m : ℕ} (P : FixPt a b m) :
    P.1.y ∈ fixedSubfield p m := by
  change frobPow p m P.1.y = P.1.y
  rw [frobPow_apply, ← frobAffPt_iterate_y, P.2]

/-- The `m`-step Frobenius trace `∑_{i < m} (ξ x + η y)^(p^i) ∈ ZMod p` of any `P : FixPt a b m`. -/
lemma fixPt_trace_sum_fixed {p : ℕ} [Fact p.Prime] {a b : ZMod p} {m : ℕ} (hm : 1 ≤ m)
    (ξ η : ZMod p) (P : FixPt a b m) :
    let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    frobAlgClos p (∑ i ∈ Finset.range m, (ι ξ * P.1.x + ι η * P.1.y) ^ (p ^ i)) =
      ∑ i ∈ Finset.range m, (ι ξ * P.1.x + ι η * P.1.y) ^ (p ^ i) := by
  intro ι
  set z := ι ξ * P.1.x + ι η * P.1.y
  have hz_fix : z ^ (p ^ m) = z := by
    have hmem : z ∈ fixedSubfield p m :=
      (fixedSubfield p m).add_mem
        ((fixedSubfield p m).mul_mem (frobPow_algebraMap m ξ) (fixPt_x_mem P))
        ((fixedSubfield p m).mul_mem (frobPow_algebraMap m η) (fixPt_y_mem P))
    rw [← frobPow_apply]; exact hmem
  rw [map_sum]
  have hshift : ∀ i : ℕ, frobAlgClos p (z ^ (p ^ i)) = z ^ (p ^ (i + 1)) := fun i => by
    rw [frobAlgClos_apply, ← pow_mul, pow_succ]
  simp_rw [hshift]
  have h1 : ∑ i ∈ Finset.range m, z ^ (p ^ (i + 1)) =
      (∑ i ∈ Finset.range (m - 1), z ^ (p ^ (i + 1))) + z ^ (p ^ m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Finset.sum_range_succ, Nat.sub_add_cancel hm]
  have h2 : ∑ i ∈ Finset.range m, z ^ (p ^ i) =
      z ^ (p ^ 0) + ∑ i ∈ Finset.range (m - 1), z ^ (p ^ (i + 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Finset.sum_range_succ']
    ring
  rw [h1, h2, hz_fix, pow_zero, pow_one, add_comm]

noncomputable def ptOrbitTrace {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ξ η : ZMod p) {m : ℕ} (hm : 1 ≤ m) (P : FixPt a b m) : ZMod p :=
  ((frobAlgClos_fixed_iff _).mp (fixPt_trace_sum_fixed hm ξ η P)).choose

lemma algebraMap_ptOrbitTrace {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ξ η : ZMod p) {m : ℕ} (hm : 1 ≤ m) (P : FixPt a b m) :
    algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (ptOrbitTrace ξ η hm P) =
      ∑ i ∈ Finset.range m,
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ξ * P.1.x +
          algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) η * P.1.y) ^ (p ^ i) :=
  ((frobAlgClos_fixed_iff _).mp (fixPt_trace_sum_fixed hm ξ η P)).choose_spec

/-- Exact equivalence `FixPt a b m ≃ {xy ∈ K_m × K_m | y² = x³ + a x + b}` for smooth curves (`p ≥ 5`). -/
noncomputable def fixPtEquivCurve {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (m : ℕ) :
    FixPt a b m ≃
      { xy : fixedSubfield p m × fixedSubfield p m //
        xy.2 ^ 2 = xy.1 ^ 3 + algebraMap (ZMod p) (fixedSubfield p m) a * xy.1 +
          algebraMap (ZMod p) (fixedSubfield p m) b } where
  toFun P :=
    ⟨(⟨P.1.x, fixPt_x_mem P⟩, ⟨P.1.y, fixPt_y_mem P⟩), by
      apply Subtype.ext; exact P.1.eq_eq⟩
  invFun xy :=
    have heq : xy.1.2.1 ^ 2 = xy.1.1.1 ^ 3 +
        algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a * xy.1.1.1 +
        algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b := congrArg Subtype.val xy.2
    have hns : (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Nonsingular xy.1.1.1 xy.1.2.1 := by
      rw [shortWeierstrass_nonsingular_iff]
      refine ⟨heq, ?_⟩
      by_cases hy0 : xy.1.2.1 = 0
      · left
        have hH0 : xy.1.1.1 ^ 3 + algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a * xy.1.1.1 +
            algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b = 0 := by
          rw [hy0] at heq; linear_combination -heq
        exact smooth_cubic_deriv_ne_zero (delta_ne_zero_algClos hΔ) hH0
      · right; exact mul_ne_zero (two_ne_zero_algClos hp5) hy0
    let P : AffPt _ _ := ⟨WeierstrassCurve.Affine.Point.some xy.1.1.1 xy.1.2.1 hns,
      WeierstrassCurve.Affine.Point.some_ne_zero _⟩
    ⟨P, by
      apply AffPt.ext_xy
      · rw [frobAffPt_iterate_x]; change xy.1.1.1 ^ (p ^ m) = xy.1.1.1
        rw [← frobPow_apply]; exact xy.1.1.2
      · rw [frobAffPt_iterate_y]; change xy.1.2.1 ^ (p ^ m) = xy.1.2.1
        rw [← frobPow_apply]; exact xy.1.2.2⟩
  left_inv P := Subtype.ext (AffPt.ext_xy rfl rfl)
  right_inv xy := Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))


/-- Minimal Frobenius period `degPt P ≥ 1` of any algebraic point `P` with a finite orbit. -/
noncomputable def degPt {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) : ℕ :=
  Nat.find hper

lemma degPt_pos {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) :
    1 ≤ degPt hper :=
  (Nat.find_spec hper).1

lemma frobAffPt_iterate_degPt {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) :
    (frobAffPt a b)^[degPt hper] P = P :=
  (Nat.find_spec hper).2

lemma frobAffPt_iterate_eq_iff_dvd {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) (m : ℕ) :
    (frobAffPt a b)^[m] P = P ↔ degPt hper ∣ m := by
  set r := degPt hper
  have hr_pos : 1 ≤ r := degPt_pos hper
  have hr_fix : (frobAffPt a b)^[r] P = P := frobAffPt_iterate_degPt hper
  have hmul_fix : ∀ q : ℕ, (frobAffPt a b)^[r * q] P = P := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hr_fix, ih]
  constructor
  · intro hm
    set rem := m % r
    have hrem_lt : rem < r := Nat.mod_lt m (by omega)
    have hrem_fix : (frobAffPt a b)^[rem] P = P := by
      have hdiv : rem + r * (m / r) = m := by rw [add_comm]; exact Nat.div_add_mod m r
      rw [← hdiv, Function.iterate_add_apply, hmul_fix (m / r)] at hm
      exact hm
    have hrem0 : rem = 0 := by
      by_contra hne
      have hge1 : 1 ≤ rem := by omega
      exact Nat.find_min hper hrem_lt ⟨hge1, hrem_fix⟩
    exact Nat.dvd_of_mod_eq_zero hrem0
  · rintro ⟨q, rfl⟩; exact hmul_fix q

/-- Frobenius orbit `orb P = {P, F(P), ..., F^{r-1}(P)}` as a `Finset`. -/
noncomputable def frobOrbit {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) :
    Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) :=
  (Finset.range (degPt hper)).image (fun i => (frobAffPt a b)^[i] P)

lemma mem_frobOrbit_self {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) :
    P ∈ frobOrbit hper := by
  unfold frobOrbit
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (degPt_pos hper), rfl⟩

lemma frobOrbit_card {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) :
    (frobOrbit hper).card = degPt hper := by
  unfold frobOrbit
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hdiff : (frobAffPt a b)^[j - i] P = P := by
      have hiter : (frobAffPt a b)^[i] ((frobAffPt a b)^[j - i] P) = (frobAffPt a b)^[i] P := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hij.symm
      exact (frobAffPt a b).injective.iterate i hiter
    have hdvd : degPt hper ∣ (j - i) := (frobAffPt_iterate_eq_iff_dvd hper (j - i)).mp hdiff
    have hle : degPt hper ≤ j - i := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hdiff : (frobAffPt a b)^[i - j] P = P := by
      have hiter : (frobAffPt a b)^[j] ((frobAffPt a b)^[i - j] P) = (frobAffPt a b)^[j] P := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hij
      exact (frobAffPt a b).injective.iterate j hiter
    have hdvd : degPt hper ∣ (i - j) := (frobAffPt_iterate_eq_iff_dvd hper (i - j)).mp hdiff
    have hle : degPt hper ≤ i - j := Nat.le_of_dvd (by omega) hdvd
    omega

lemma frobOrbit_closed {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P)
    {Q : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hQ : Q ∈ frobOrbit hper) :
    frobAffPt a b Q ∈ frobOrbit hper := by
  rcases Finset.mem_image.mp hQ with ⟨i, hi, rfl⟩
  rw [Finset.mem_range] at hi
  rw [← Function.iterate_succ_apply' (frobAffPt a b) i P]
  change (frobAffPt a b)^[i + 1] P ∈ frobOrbit hper
  by_cases hlast : i + 1 = degPt hper
  · rw [hlast, frobAffPt_iterate_degPt hper]; exact mem_frobOrbit_self hper
  · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩

lemma frobOrbit_eq_of_mem {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P Q : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                 (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hP : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P)
    (hQ : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] Q = Q)
    (hmem : Q ∈ frobOrbit hP) :
    frobOrbit hQ = frobOrbit hP := by
  rcases Finset.mem_image.mp hmem with ⟨r, hr, rfl⟩
  have hiter_iff : ∀ k : ℕ, (frobAffPt a b)^[k] ((frobAffPt a b)^[r] P) = (frobAffPt a b)^[r] P ↔
      (frobAffPt a b)^[k] P = P := fun k => by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    exact (frobAffPt a b).injective.iterate r |>.eq_iff
  have hdeg_eq : degPt hQ = degPt hP := by
    apply le_antisymm
    · exact Nat.find_min' hQ ⟨degPt_pos hP, (hiter_iff _).mpr (frobAffPt_iterate_degPt hP)⟩
    · exact Nat.find_min' hP ⟨degPt_pos hQ, (hiter_iff _).mp (frobAffPt_iterate_degPt hQ)⟩
  have hsub : frobOrbit hQ ⊆ frobOrbit hP := by
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨j, _, rfl⟩
    have hiter_in : ∀ n : ℕ, (frobAffPt a b)^[n] P ∈ frobOrbit hP := fun n => by
      induction n with
      | zero => exact mem_frobOrbit_self hP
      | succ n ih => rw [Function.iterate_succ_apply']; exact frobOrbit_closed hP ih
    rw [← Function.iterate_add_apply]
    exact hiter_in (j + r)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [frobOrbit_card hP, frobOrbit_card hQ, hdeg_eq])

lemma frobOrbit_val_frob {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P) :
    (frobOrbit hper).val.map (frobAffPt a b) = (frobOrbit hper).val := by
  have himg : (frobOrbit hper).image (frobAffPt a b) = frobOrbit hper := by
    apply Finset.eq_of_subset_of_card_le
    · intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨R, hR, rfl⟩
      exact frobOrbit_closed hper hR
    · rw [Finset.card_image_of_injective _ (frobAffPt a b).injective]
  have h1 : ((frobOrbit hper).image (frobAffPt a b)).val = (frobOrbit hper).val :=
    congrArg Finset.val himg
  have h2 : ((frobOrbit hper).image (frobAffPt a b)).val = (frobOrbit hper).val.map (frobAffPt a b) := by
    rw [Finset.image_val, Multiset.dedup_eq_self.mpr
      ((frobOrbit hper).nodup.map (frobAffPt a b).injective)]
  exact h2.symm.trans h1

/-- Character value `χ(𝔭) = ψ(∑_{Q ∈ 𝔭} (ξ Q.x + η Q.y))` of any Frobenius-invariant `Finset` `𝔭`. -/
lemma place_sum_fixed {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ξ η : ZMod p)
    (𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)))
    (hfrob : 𝔭.val.map (frobAffPt a b) = 𝔭.val) :
    let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    frobAlgClos p (∑ Q ∈ 𝔭, (ι ξ * Q.x + ι η * Q.y)) =
      ∑ Q ∈ 𝔭, (ι ξ * Q.x + ι η * Q.y) := by
  intro ι
  have hx : frobAlgClos p (𝔭.val.map AffPt.x).sum = (𝔭.val.map AffPt.x).sum := frob_sum_x_fixed hfrob
  have hy : frobAlgClos p (𝔭.val.map AffPt.y).sum = (𝔭.val.map AffPt.y).sum := frob_sum_y_fixed hfrob
  have hrew : ∑ Q ∈ 𝔭, (ι ξ * Q.x + ι η * Q.y) =
      ι ξ * (𝔭.val.map AffPt.x).sum + ι η * (𝔭.val.map AffPt.y).sum := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
  rw [hrew, map_add, map_mul, map_mul, frobAlgClos_algebraMap, frobAlgClos_algebraMap, hx, hy]

/-- Single-place geometric power series `∑_{m ≥ 0} w^m T^{m r}` in `PowerSeries ℂ`. -/
noncomputable def geomStepSeries (r : ℕ) (w : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if r ∣ n then w ^ (n / r) else 0

/-- Formal logarithmic-derivative operator `Θ(f)_n = n * f_n` on `PowerSeries ℂ`. -/
noncomputable def eulerOp (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n : ℂ) * PowerSeries.coeff n f

lemma eulerOp_add (f g : PowerSeries ℂ) : eulerOp (f + g) = eulerOp f + eulerOp g := by
  ext n; simp [eulerOp, mul_add]

lemma eulerOp_mul (f g : PowerSeries ℂ) : eulerOp (f * g) = eulerOp f * g + f * eulerOp g := by
  ext n
  simp only [eulerOp, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hsum : (ij.1 : ℂ) + (ij.2 : ℂ) = (n : ℂ) := by
    have := HasAntidiagonal.mem_antidiagonal.mp hij; exact_mod_cast this
  rw [← hsum]; ring

lemma eulerOp_finset_prod {ι : Type*} (s : Finset ι) (F H : ι → PowerSeries ℂ)
    (hF : ∀ i ∈ s, eulerOp (F i) = H i * F i) :
    eulerOp (∏ i ∈ s, F i) = (∑ i ∈ s, H i) * (∏ i ∈ s, F i) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, zero_mul]
    ext n; simp only [eulerOp, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split_ifs with h
    · subst h; simp
    · simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, eulerOp_mul,
      hF x (Finset.mem_insert_self x t),
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]
    ring

lemma eulerOp_multiset_prod (M : Multiset ℂ) (F H : ℂ → PowerSeries ℂ)
    (hF : ∀ ω ∈ M, eulerOp (F ω) = H ω * F ω) :
    eulerOp (M.map F).prod = (M.map H).sum * (M.map F).prod := by
  induction M using Multiset.induction with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, zero_mul]
    ext n; simp only [eulerOp, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split_ifs with h
    · subst h; simp
    · simp
  | cons ω T ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, eulerOp_mul,
      hF ω (Multiset.mem_cons_self ω T),
      ih (fun x hx => hF x (Multiset.mem_cons_of_mem hx))]
    ring

lemma one_sub_mul_geomStepSeries {r : ℕ} (hr : 1 ≤ r) (w : ℂ) :
    (1 - PowerSeries.C w * PowerSeries.X ^ r) * geomStepSeries r w = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  have hmul : PowerSeries.coeff n (PowerSeries.C w * PowerSeries.X ^ r * geomStepSeries r w) =
      if r ≤ n then w * PowerSeries.coeff (n - r) (geomStepSeries r w) else 0 := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, mul_comm (PowerSeries.X ^ r),
      PowerSeries.coeff_mul_X_pow']
    split_ifs <;> ring
  rw [hmul]
  simp only [geomStepSeries, PowerSeries.coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0
    rw [ite_eq_left rfl, ite_eq_left (dvd_zero r), ite_eq_right (by omega : ¬ r ≤ 0),
      Nat.zero_div, pow_zero, sub_zero]
  · rw [ite_eq_right hn0]
    by_cases hnr : r ≤ n
    · rw [ite_eq_left hnr]
      by_cases hdvd : r ∣ n
      · have hdvd' : r ∣ (n - r) := Nat.dvd_sub hdvd dvd_rfl
        rw [ite_eq_left hdvd, ite_eq_left hdvd']
        have hdiv : n / r = (n - r) / r + 1 := by
          rcases hdvd with ⟨q, rfl⟩
          have hq : 1 ≤ q := by nlinarith
          have hsub : r * q - r = r * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          rw [hsub, Nat.mul_div_cancel_left q (by omega), Nat.mul_div_cancel_left (q - 1) (by omega)]
          omega
        rw [hdiv, pow_succ']; ring
      · have hdvd' : ¬ r ∣ (n - r) := fun h => hdvd (by
          rw [← Nat.sub_add_cancel hnr]; exact dvd_add h dvd_rfl)
        rw [ite_eq_right hdvd, ite_eq_right hdvd']; ring
    · rw [ite_eq_right hnr, sub_zero]
      have hndvd : ¬ r ∣ n := fun h => hnr (Nat.le_of_dvd (by omega) h)
      rw [ite_eq_right hndvd]

lemma eulerOp_geomStepSeries {r : ℕ} (hr : 1 ≤ r) (w : ℂ) :
    eulerOp (geomStepSeries r w) =
      (PowerSeries.mk fun n => if n ≠ 0 ∧ r ∣ n then (r : ℂ) * w ^ (n / r) else 0) *
        geomStepSeries r w := by
  let U : PowerSeries ℂ := 1 - PowerSeries.C w * PowerSeries.X ^ r
  let G : PowerSeries ℂ := geomStepSeries r w
  have hUG : U * G = 1 := one_sub_mul_geomStepSeries hr w
  have heU : eulerOp U = -(r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r) := by
    ext n
    simp only [U, eulerOp, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, map_smul, smul_eq_mul]
    by_cases hn0 : n = 0
    · subst hn0; simp [show (0 : ℕ) ≠ r by omega]
    · rw [ite_eq_right hn0, zero_sub]
      by_cases hnr : n = r
      · subst hnr; simp
      · simp [hnr]
  have he1 : eulerOp (U * G) = 0 := by
    rw [hUG]; ext n; simp only [eulerOp, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split_ifs with h
    · subst h; simp
    · simp
  rw [eulerOp_mul, heU] at he1
  have hstep : U * eulerOp G = ((r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r)) * G := by
    have hneg : (-(r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r)) * G =
        -(((r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r)) * G) := by
      rw [neg_smul, neg_mul]
    rw [hneg] at he1
    exact (eq_of_neg_add_eq_zero he1).symm
  have hres : eulerOp G = (((r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r)) * G) * G := by
    calc eulerOp G = (G * U) * eulerOp G := by rw [mul_comm G U, hUG, one_mul]
      _ = G * (U * eulerOp G) := mul_assoc _ _ _
      _ = G * (((r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r)) * G) := by rw [hstep]
      _ = (((r : ℂ) • (PowerSeries.C w * PowerSeries.X ^ r)) * G) * G := by ring
  rw [hres]
  congr 1
  ext n
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc, PowerSeries.coeff_C_mul,
    mul_comm (PowerSeries.X ^ r), PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  by_cases hnr : r ≤ n
  · rw [ite_eq_left hnr]
    simp only [G, geomStepSeries, PowerSeries.coeff_mk]
    by_cases hdvd : r ∣ n
    · have hdvd' : r ∣ (n - r) := Nat.dvd_sub hdvd dvd_rfl
      rw [ite_eq_left hdvd', ite_eq_left ⟨by omega, hdvd⟩]
      have hdiv : n / r = (n - r) / r + 1 := by
        rcases hdvd with ⟨q, rfl⟩
        have hq : 1 ≤ q := by nlinarith
        have hsub : r * q - r = r * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        rw [hsub, Nat.mul_div_cancel_left q (by omega), Nat.mul_div_cancel_left (q - 1) (by omega)]
        omega
      rw [hdiv, pow_succ']
    · have hdvd' : ¬ r ∣ (n - r) := fun h => hdvd (by rw [← Nat.sub_add_cancel hnr]; exact dvd_add h dvd_rfl)
      rw [ite_eq_right hdvd', ite_eq_right (fun h => hdvd h.2)]; ring
  · rw [ite_eq_right hnr, mul_zero, mul_zero]
    have hndvd : ¬ (n ≠ 0 ∧ r ∣ n) := fun ⟨hn0, hd⟩ => hnr (Nat.le_of_dvd (by omega) hd)
    rw [ite_eq_right hndvd]

/-- Closed points (Frobenius orbits) of degree `≤ N` on `E_aff(L)`. -/
noncomputable def placesLe {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (N : ℕ) :
    Finset (Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))) :=
  (Finset.Icc 1 N).attach.biUnion fun m =>
    have hm : 1 ≤ m.1 := (Finset.mem_Icc.mp m.2).1
    letI : Fintype (fixedSubfield p m.1) := (fixedSubfield_fintype_and_card hm).choose
    letI : Fintype (FixPt a b m.1) := Fintype.ofEquiv _ (fixPtEquivCurve hp5 hΔ m.1).symm
    (Finset.univ : Finset (FixPt a b m.1)).image fun P =>
      frobOrbit (p := p) (a := a) (b := b) (P := P.1) ⟨m.1, hm, P.2⟩

lemma mem_placesLe_iff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {N : ℕ}
    {𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))} :
    𝔭 ∈ placesLe hp5 hΔ N ↔
      ∃ (P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                   (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))
        (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P),
        degPt hper ≤ N ∧ 𝔭 = frobOrbit hper := by
  unfold placesLe
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image, Finset.mem_univ]
  constructor
  · rintro ⟨⟨m, hmIcc⟩, P, rfl⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hmIcc).2
    refine ⟨P.1, ⟨m, hm1, P.2⟩, ?_, rfl⟩
    exact (Nat.find_min' ⟨m, hm1, P.2⟩ ⟨hm1, P.2⟩).trans hmN
  · rintro ⟨P, hper, hle, rfl⟩
    let r := degPt hper
    have hr1 : 1 ≤ r := degPt_pos hper
    have hrIcc : r ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hr1, hle⟩
    refine ⟨⟨r, hrIcc⟩, ⟨P, frobAffPt_iterate_degPt hper⟩, ?_⟩
    exact frobOrbit_eq_of_mem hper ⟨r, hr1, frobAffPt_iterate_degPt hper⟩ (mem_frobOrbit_self hper)

lemma placesLe_card_pos {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {N : ℕ}
    {𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (h𝔭 : 𝔭 ∈ placesLe hp5 hΔ N) : 1 ≤ 𝔭.card := by
  rcases (mem_placesLe_iff hp5 hΔ).mp h𝔭 with ⟨_, hper, _, rfl⟩
  rw [frobOrbit_card]; exact degPt_pos hper

lemma placesLe_val_frob {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {N : ℕ}
    {𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (h𝔭 : 𝔭 ∈ placesLe hp5 hΔ N) : 𝔭.val.map (frobAffPt a b) = 𝔭.val := by
  rcases (mem_placesLe_iff hp5 hΔ).mp h𝔭 with ⟨_, hper, _, rfl⟩
  exact frobOrbit_val_frob hper

lemma placesLe_disjoint {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) {N : ℕ}
    {𝔭₁ 𝔭₂ : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                           (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (h₁ : 𝔭₁ ∈ placesLe hp5 hΔ N) (h₂ : 𝔭₂ ∈ placesLe hp5 hΔ N) (hne : 𝔭₁ ≠ 𝔭₂) :
    Disjoint 𝔭₁ 𝔭₂ := by
  rw [Finset.disjoint_left]
  intro Q hQ₁ hQ₂
  rcases (mem_placesLe_iff hp5 hΔ).mp h₁ with ⟨_, hP₁, _, rfl⟩
  rcases (mem_placesLe_iff hp5 hΔ).mp h₂ with ⟨_, hP₂, _, rfl⟩
  have hQper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] Q = Q := by
    rcases Finset.mem_image.mp hQ₁ with ⟨r, _, rfl⟩
    refine ⟨degPt hP₁, degPt_pos hP₁, ?_⟩
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, frobAffPt_iterate_degPt hP₁]
  exact hne ((frobOrbit_eq_of_mem hP₁ hQper hQ₁).symm.trans (frobOrbit_eq_of_mem hP₂ hQper hQ₂))

/-- Helper: power of `ZMod.stdAddChar` is additive-multiple. -/
lemma stdAddChar_pow {p : ℕ} [Fact p.Prime] (c : ZMod p) (q : ℕ) :
    ((ZMod.stdAddChar c : ℂ)) ^ q = (ZMod.stdAddChar ((q : ZMod p) * c) : ℂ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, AddChar.map_add_eq_mul]



/-- Elliptic-curve Frobenius trace `∑_{i < m} Frob_p^i(P) ∈ E(𝔽_p)` of any `P : FixPt a b m`. -/
lemma fixPt_ptSum_fixed {p : ℕ} [Fact p.Prime] {a b : ZMod p} {m : ℕ} (hm : 1 ≤ m)
    (P : FixPt a b m) :
    frobPt a b (∑ i ∈ Finset.range m, ((frobAffPt a b)^[i] P.1).1) =
      ∑ i ∈ Finset.range m, ((frobAffPt a b)^[i] P.1).1 := by
  have hstep : ∀ Q : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b),
      frobPt a b Q.1 = (frobAffPt a b Q).1 := fun Q => by
    rw [AffPt.pt_eq_some Q]
    dsimp only [frobAffPt, affPtAut, Equiv.coe_fn_mk, frobPt, pointAutOfFixed]
    apply castWeierstrassHom_some; rfl
  rw [map_sum]
  simp_rw [hstep, ← Function.iterate_succ_apply' (frobAffPt a b)]
  set Q := P.1
  have hQm : (frobAffPt a b)^[m] Q = Q := P.2
  have hm1 : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm1, Finset.sum_range_succ, show (m - 1).succ = m by omega, hQm]
  conv_rhs => rw [hm1, Finset.sum_range_succ', Function.iterate_zero_apply]

noncomputable def ptOrbitSumBase {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {m : ℕ} (hm : 1 ≤ m) (P : FixPt a b m) : (shortWeierstrass a b).toAffine.Point :=
  ((frobPt_fixed_iff_mem_base _).mp (fixPt_ptSum_fixed hm P)).choose

lemma shortWeierstrassPointMap_ptOrbitSumBase {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {m : ℕ} (hm : 1 ≤ m) (P : FixPt a b m) :
    shortWeierstrassPointMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b
      (ptOrbitSumBase hm P) = ∑ i ∈ Finset.range m, ((frobAffPt a b)^[i] P.1).1 :=
  ((frobPt_fixed_iff_mem_base _).mp (fixPt_ptSum_fixed hm P)).choose_spec

/-- `langEllipticSumSeq a b χ ξ η m` equals the `FixPt` sum `∑ P : FixPt m, χ(ptOrbitSumBase P) * ψ(ptOrbitTrace P)`! -/
theorem langEllipticSumSeq_eq_fixPt_sum {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p)
    {m : ℕ} (hm : 1 ≤ m) :
    let hKm := fixedSubfield_fintype_and_card (p := p) hm
    letI : Fintype (fixedSubfield p m) := hKm.choose
    letI : Fintype (FixPt a b m) := Fintype.ofEquiv _ (fixPtEquivCurve hp5 hΔ m).symm
    langEllipticSumSeq a b χ ξ η m =
      ∑ P : FixPt a b m, χ (ptOrbitSumBase hm P) * (ZMod.stdAddChar (ptOrbitTrace ξ η hm P) : ℂ) := by
  intro hKm
  let _ : Fintype (fixedSubfield p m) := hKm.choose
  have hcard_Km : Fintype.card (fixedSubfield p m) = p ^ m := hKm.choose_spec
  let _ : Fintype (FixPt a b m) := Fintype.ofEquiv _ (fixPtEquivCurve hp5 hΔ m).symm
  have hKm_eq : langEllipticSumSeq a b χ ξ η m = langEllipticCharSum (fixedSubfield p m) m a b χ ξ η := by
    unfold langEllipticSumSeq
    by_cases hm1 : m = 1
    · subst hm1
      rw [ite_eq_left rfl]
      let e1 : ZMod p ≃ₐ[ZMod p] fixedSubfield p 1 :=
        AlgEquiv.ofBijective (Algebra.ofId (ZMod p) (fixedSubfield p 1))
          ⟨fun x y h => (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (congrArg Subtype.val h),
           fun z => by
             have hfix : frobAlgClos p z.1 = z.1 := by
               have hz := z.2; change frobPow p 1 z.1 = z.1 at hz
               rw [frobPow_apply, pow_one, ← frobAlgClos_apply] at hz; exact hz
             rcases (frobAlgClos_fixed_iff z.1).mp hfix with ⟨c, hc⟩
             exact ⟨c, Subtype.ext hc⟩⟩
      exact langEllipticCharSum_congr le_rfl (by rw [ZMod.card, pow_one]) hcard_Km e1 a b χ ξ η
    · rw [ite_eq_right hm1, ite_eq_left hm]
      let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
      have hcard_G : Fintype.card (GaloisField p m) = p ^ m := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p m (by omega)
      let eG : fixedSubfield p m ≃ₐ[ZMod p] GaloisField p m :=
        GaloisField.algEquivGaloisFieldOfFintype p m hcard_Km
      exact (langEllipticCharSum_congr hm hcard_Km hcard_G eG a b χ ξ η).symm
  rw [hKm_eq]
  let Km := fixedSubfield p m
  let sub : Km →+* AlgebraicClosure (ZMod p) := Km.subtype
  let WK := (shortWeierstrass (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b)).toAffine
  let embPt : WK.Point →+ (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Point :=
    shortWeierstrassPointMap sub (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b)
  have hemb_frob : ∀ P : WK.Point, embPt (frobPtK Km P) = frobPt a b (embPt P) := fun P => by
    cases P with
    | zero => change embPt (frobPtK Km 0) = frobPt a b (embPt 0); rw [map_zero, map_zero, map_zero]
    | some x y hns =>
      have hns1 : WK.Nonsingular (x ^ p) (y ^ p) := by
        have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p Km)
          (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b) x y).mpr hns
        rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
      rw [frobPtK_some Km hns hns1]
      have hx : (frobAlgClos p).toRingHom (sub x) = sub (x ^ p) := by
        change frobAlgClos p x.1 = (x ^ p).1; rw [frobAlgClos_apply]; rfl
      have hy : (frobAlgClos p).toRingHom (sub y) = sub (y ^ p) := by
        change frobAlgClos p y.1 = (y ^ p).1; rw [frobAlgClos_apply]; rfl
      have hnsL : (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Nonsingular (sub x) (sub y) :=
        (shortWeierstrass_nonsingular_map_iff sub (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b) x y).mpr hns
      have hnsLp : (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)).toAffine.Nonsingular (sub (x ^ p)) (sub (y ^ p)) :=
        (shortWeierstrass_nonsingular_map_iff sub (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b) (x ^ p) (y ^ p)).mpr hns1
      have hnsF : (shortWeierstrass ((frobAlgClos p).toRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a))
          ((frobAlgClos p).toRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))).toAffine.Nonsingular
          (sub (x ^ p)) (sub (y ^ p)) := by
        rw [← hx, ← hy]
        exact (shortWeierstrass_nonsingular_map_iff (frobAlgClos p).toRingHom _ _ (sub x) (sub y)).mpr hnsL
      have h1 : shortWeierstrassPointMap (frobAlgClos p).toRingHom
          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)
          (WeierstrassCurve.Affine.Point.some (sub x) (sub y) hnsL) =
          WeierstrassCurve.Affine.Point.some (sub (x ^ p)) (sub (y ^ p)) hnsF := by
        dsimp only [shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        simp only [hx, hy]
      have h2 := castWeierstrassHom_some (frobAlgClos_algebraMap a) (frobAlgClos_algebraMap b) _ _ _ _ hnsF hnsLp h1
      exact h2.symm
  have hemb_iter : ∀ i (P : WK.Point), embPt (((frobPtK Km)^[i]) P) = ((frobPt a b)^[i]) (embPt P) := fun i P => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hemb_frob, ih]
  have hfrob_aff_iter : ∀ i (Q : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)),
      ((frobAffPt a b)^[i] Q).1 = ((frobPt a b)^[i]) Q.1 := fun i Q => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      set R := (frobAffPt a b)^[i] Q
      rw [AffPt.pt_eq_some R]
      dsimp only [frobAffPt, affPtAut, Equiv.coe_fn_mk, frobPt, pointAutOfFixed]
      symm; apply castWeierstrassHom_some; rfl
  let toPt : FixPt a b m → WK.Point := fun P =>
    let xy := (fixPtEquivCurve hp5 hΔ m P).1
    have hns : WK.Nonsingular xy.1 xy.2 :=
      (shortWeierstrass_nonsingular_map_iff sub (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b) xy.1 xy.2).mp P.1.ns
    WeierstrassCurve.Affine.Point.some xy.1 xy.2 hns
  have htoPt_emb : ∀ P : FixPt a b m, embPt (toPt P) = P.1.1 := fun P => by
    dsimp only [toPt, embPt, shortWeierstrassPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [AffPt.pt_eq_some P.1]; rfl
  unfold langEllipticCharSum
  symm
  refine Finset.sum_bij (fun P _ => toPt P) ?_ ?_ ?_ ?_
  · intro P _
    exact Finset.mem_erase.mpr ⟨WeierstrassCurve.Affine.Point.some_ne_zero _, Finset.mem_univ _⟩
  · intro P₁ _ P₂ _ h
    have h1 := congrArg embPt h
    rw [htoPt_emb, htoPt_emb] at h1
    exact Subtype.ext (Subtype.ext h1)
  · intro Q hQ
    cases Q with
    | zero => exact absurd rfl (Finset.mem_erase.mp hQ).1
    | some x y hns =>
      have heq : y ^ 2 = x ^ 3 + algebraMap (ZMod p) Km a * x + algebraMap (ZMod p) Km b :=
        (shortWeierstrass_equation_iff _ _ x y).mp hns.1
      let P : FixPt a b m := (fixPtEquivCurve hp5 hΔ m).symm ⟨(x, y), heq⟩
      refine ⟨P, Finset.mem_univ _, ?_⟩
      apply shortWeierstrassPointMap_injective sub (algebraMap (ZMod p) Km a) (algebraMap (ZMod p) Km b)
      change embPt (toPt P) = embPt (WeierstrassCurve.Affine.Point.some x y hns)
      rw [htoPt_emb]
      dsimp only [P, fixPtEquivCurve, Equiv.coe_fn_symm_mk, embPt, shortWeierstrassPointMap,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rfl
  · intro P _
    congr 1
    · congr 1
      apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b
      rw [shortWeierstrassPointMap_ptOrbitSumBase]
      have hcomp : ∀ Q : (shortWeierstrass a b).toAffine.Point,
          shortWeierstrassPointMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b Q =
          embPt (shortWeierstrassPointMap (algebraMap (ZMod p) Km) a b Q) := fun Q => by
        cases Q <;> rfl
      rw [hcomp, shortWeierstrassPointMap_tracePtBase Km hcard_Km hm]
      dsimp only [tracePtK, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hfrob_aff_iter, hemb_iter, htoPt_emb]
    · congr 2
      apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
      rw [algebraMap_ptOrbitTrace]
      have htr_Km := algebraMap_fieldFrobTrace (p := p) (K := Km) hm hcard_Km
        (algebraMap (ZMod p) Km ξ * affPointX (toPt P) + algebraMap (ZMod p) Km η * affPointY (toPt P))
      have hval := congrArg Subtype.val htr_Km
      rw [algebraMap_fixedSubfield_val] at hval
      rw [hval]
      have hsum_sub : (∑ i ∈ Finset.range m,
          (algebraMap (ZMod p) Km ξ * affPointX (toPt P) + algebraMap (ZMod p) Km η * affPointY (toPt P)) ^ (p ^ i) : Km).1 =
          ∑ i ∈ Finset.range m,
            ((algebraMap (ZMod p) Km ξ * affPointX (toPt P) + algebraMap (ZMod p) Km η * affPointY (toPt P)) ^ (p ^ i) : Km).1 :=
        map_sum Km.subtype _ _
      rw [hsum_sub]
      refine Finset.sum_congr rfl fun i _ => rfl

/-- Lang-twisted closed-point character weight `χ(∑_{Q ∈ 𝔭} Q) * ψ(∑_{Q ∈ 𝔭} (ξ Q.x + η Q.y))`. -/
noncomputable def langPlaceChar {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p)
    (𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))) : ℂ :=
  if hf : 𝔭.val.map (frobAffPt a b) = 𝔭.val then
    χ (((frobPt_fixed_iff_mem_base (AffPt.divSum 𝔭.val)).mp (frob_divSum_fixed hf)).choose) *
    (ZMod.stdAddChar (((frobAlgClos_fixed_iff _).mp (place_sum_fixed ξ η 𝔭 hf)).choose) : ℂ)
  else 1

lemma langPlaceChar_eq {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p)
    (𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)))
    (hf : 𝔭.val.map (frobAffPt a b) = 𝔭.val)
    (Q₀ : (shortWeierstrass a b).toAffine.Point)
    (hQ₀ : shortWeierstrassPointMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b Q₀ = AffPt.divSum 𝔭.val)
    (c : ZMod p)
    (hc : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c =
      ∑ Q ∈ 𝔭, (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) ξ * Q.x +
        algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) η * Q.y)) :
    langPlaceChar χ ξ η 𝔭 = χ Q₀ * (ZMod.stdAddChar c : ℂ) := by
  unfold langPlaceChar
  rw [dite_eq_left hf]
  congr 1
  · congr 1
    apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b
    rw [((frobPt_fixed_iff_mem_base (AffPt.divSum 𝔭.val)).mp (frob_divSum_fixed hf)).choose_spec, hQ₀]
  · congr 2
    apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
    rw [((frobAlgClos_fixed_iff _).mp (place_sum_fixed ξ η 𝔭 hf)).choose_spec, hc]

/-- Logarithmic-derivative coefficient of the Lang-twisted finite Euler product equals `langEllipticSumSeq`! -/
lemma sum_placesLe_lang_logDeriv_coeff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (∑ 𝔭 ∈ placesLe hp5 hΔ N,
      if k ≠ 0 ∧ 𝔭.card ∣ k then (𝔭.card : ℂ) * (langPlaceChar χ ξ η 𝔭) ^ (k / 𝔭.card) else 0) =
    langEllipticSumSeq a b χ ξ η k := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hKm := fixedSubfield_fintype_and_card (p := p) hk1
  let _ : Fintype (fixedSubfield p k) := hKm.choose
  let _ : Fintype (FixPt a b k) := Fintype.ofEquiv _ (fixPtEquivCurve hp5 hΔ k).symm
  rw [langEllipticSumSeq_eq_fixPt_sum hp5 hΔ χ ξ η hk1]
  have hk0 : k ≠ 0 := by omega
  let S := (placesLe hp5 hΔ N).filter (fun 𝔭 => 𝔭.card ∣ k)
  have hlhs_filt :
      (∑ 𝔭 ∈ placesLe hp5 hΔ N,
        if k ≠ 0 ∧ 𝔭.card ∣ k then (𝔭.card : ℂ) * (langPlaceChar χ ξ η 𝔭) ^ (k / 𝔭.card) else 0) =
      ∑ 𝔭 ∈ S, (𝔭.card : ℂ) * (langPlaceChar χ ξ η 𝔭) ^ (k / 𝔭.card) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun 𝔭 _ => by simp [hk0]
  rw [hlhs_filt]
  have hQ_fix : ∀ 𝔭 ∈ S, ∀ Q ∈ 𝔭, (frobAffPt a b)^[k] Q = Q := by
    intro 𝔭 h𝔭 Q hQ
    have h𝔭P := (Finset.mem_filter.mp h𝔭).1
    have hdvd := (Finset.mem_filter.mp h𝔭).2
    rcases (mem_placesLe_iff hp5 hΔ).mp h𝔭P with ⟨P, hP, _, rfl⟩
    rw [frobOrbit_card] at hdvd
    rcases Finset.mem_image.mp hQ with ⟨r, _, rfl⟩
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
      (frobAffPt_iterate_eq_iff_dvd hP k).mpr hdvd]
  have hQ_val : ∀ 𝔭 (h𝔭 : 𝔭 ∈ S), ∀ Q (hQ : Q ∈ 𝔭),
      (langPlaceChar χ ξ η 𝔭) ^ (k / 𝔭.card) =
        χ (ptOrbitSumBase hk1 ⟨Q, hQ_fix 𝔭 h𝔭 Q hQ⟩) *
        (ZMod.stdAddChar (ptOrbitTrace ξ η hk1 ⟨Q, hQ_fix 𝔭 h𝔭 Q hQ⟩) : ℂ) := by
    intro 𝔭 h𝔭 Q hQ
    have h𝔭P := (Finset.mem_filter.mp h𝔭).1
    have hdvd : 𝔭.card ∣ k := (Finset.mem_filter.mp h𝔭).2
    have hQper : ∃ m : ℕ, 1 ≤ m ∧ (frobAffPt a b)^[m] Q = Q := ⟨k, hk1, hQ_fix 𝔭 h𝔭 Q hQ⟩
    have h𝔭_eq : 𝔭 = frobOrbit hQper := by
      rcases (mem_placesLe_iff hp5 hΔ).mp h𝔭P with ⟨P, hP, _, rfl⟩
      exact (frobOrbit_eq_of_mem hP hQper hQ).symm
    have hr_eq : degPt hQper = 𝔭.card := by rw [h𝔭_eq, frobOrbit_card]
    set r := 𝔭.card
    set q := k / r
    have hk_eq : r * q = k := Nat.mul_div_cancel' hdvd
    have hfrob_𝔭 : 𝔭.val.map (frobAffPt a b) = 𝔭.val := placesLe_val_frob hp5 hΔ h𝔭P
    let Q𝔭 := ((frobPt_fixed_iff_mem_base (AffPt.divSum 𝔭.val)).mp (frob_divSum_fixed hfrob_𝔭)).choose
    have hQ𝔭 := ((frobPt_fixed_iff_mem_base (AffPt.divSum 𝔭.val)).mp (frob_divSum_fixed hfrob_𝔭)).choose_spec
    let c𝔭 : ZMod p := ((frobAlgClos_fixed_iff _).mp (place_sum_fixed ξ η 𝔭 hfrob_𝔭)).choose
    have hc𝔭 : ι c𝔭 = ∑ R ∈ 𝔭, (ι ξ * R.x + ι η * R.y) :=
      ((frobAlgClos_fixed_iff _).mp (place_sum_fixed ξ η 𝔭 hfrob_𝔭)).choose_spec
    have hinj_orb : Set.InjOn (fun i => (frobAffPt a b)^[i] Q) (Finset.range (degPt hQper) : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hdiff : (frobAffPt a b)^[j - i] Q = Q := by
          have hiter : (frobAffPt a b)^[i] ((frobAffPt a b)^[j - i] Q) = (frobAffPt a b)^[i] Q := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hij.symm
          exact (frobAffPt a b).injective.iterate i hiter
        have hdv : degPt hQper ∣ (j - i) := (frobAffPt_iterate_eq_iff_dvd hQper (j - i)).mp hdiff
        have := Nat.le_of_dvd (by omega) hdv; omega
      · have hdiff : (frobAffPt a b)^[i - j] Q = Q := by
          have hiter : (frobAffPt a b)^[j] ((frobAffPt a b)^[i - j] Q) = (frobAffPt a b)^[j] Q := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hij
          exact (frobAffPt a b).injective.iterate j hiter
        have hdv : degPt hQper ∣ (i - j) := (frobAffPt_iterate_eq_iff_dvd hQper (i - j)).mp hdiff
        have := Nat.le_of_dvd (by omega) hdv; omega
    rw [langPlaceChar_eq χ ξ η 𝔭 hfrob_𝔭 Q𝔭 hQ𝔭 c𝔭 hc𝔭, mul_pow, ← AddChar.map_nsmul_eq_pow, stdAddChar_pow]
    congr 1
    · congr 1
      apply shortWeierstrassPointMap_injective ι a b
      rw [map_nsmul, hQ𝔭, shortWeierstrassPointMap_ptOrbitSumBase]
      have hsum_orb : AffPt.divSum 𝔭.val = ∑ t ∈ Finset.range r, ((frobAffPt a b)^[t] Q).1 := by
        unfold AffPt.divSum
        change ∑ R ∈ 𝔭, R.1 = _
        conv_lhs => rw [h𝔭_eq]
        unfold frobOrbit
        rw [Finset.sum_image hinj_orb, hr_eq]
      have hblocks : ∀ n : ℕ, ∑ i ∈ Finset.range (r * n), ((frobAffPt a b)^[i] Q).1 =
          n • ∑ t ∈ Finset.range r, ((frobAffPt a b)^[t] Q).1 := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1
          rw [Function.iterate_add_apply]
          have hfix_rn : (frobAffPt a b)^[r * n] Q = Q :=
            (frobAffPt_iterate_eq_iff_dvd hQper (r * n)).mpr (hr_eq ▸ dvd_mul_right r n)
          rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix_rn]
      rw [hsum_orb, ← hblocks q, hk_eq]
    · congr 2
      apply ι.injective
      rw [algebraMap_ptOrbitTrace, map_mul, map_natCast, hc𝔭]
      let g : AffPt (ι a) (ι b) → AlgebraicClosure (ZMod p) := fun R => ι ξ * R.x + ι η * R.y
      have hg_iter : ∀ i : ℕ, (g Q) ^ (p ^ i) = g ((frobAffPt a b)^[i] Q) := fun i => by
        dsimp only [g]
        rw [← frobPow_apply, map_add, map_mul, map_mul, frobPow_algebraMap, frobPow_algebraMap,
          frobPow_apply, frobPow_apply, ← frobAffPt_iterate_x, ← frobAffPt_iterate_y]
      have hsum_orb : ∑ R ∈ 𝔭, g R = ∑ t ∈ Finset.range r, g ((frobAffPt a b)^[t] Q) := by
        conv_lhs => rw [h𝔭_eq]; unfold frobOrbit; rw [Finset.sum_image hinj_orb, hr_eq]
      have hblocks : ∀ n : ℕ, ∑ i ∈ Finset.range (r * n), g ((frobAffPt a b)^[i] Q) =
          (n : AlgebraicClosure (ZMod p)) * ∑ t ∈ Finset.range r, g ((frobAffPt a b)^[t] Q) := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1
          rw [Function.iterate_add_apply]
          have hfix_rn : (frobAffPt a b)^[r * n] Q = Q :=
            (frobAffPt_iterate_eq_iff_dvd hQper (r * n)).mpr (hr_eq ▸ dvd_mul_right r n)
          rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix_rn]
      change (q : AlgebraicClosure (ZMod p)) * (∑ R ∈ 𝔭, g R) =
        ∑ i ∈ Finset.range k, (g Q) ^ (p ^ i)
      simp_rw [hg_iter]
      rw [hsum_orb, ← hk_eq, hblocks q]
  let F : AffPt (ι a) (ι b) → ℂ := fun Q =>
    if h : (frobAffPt a b)^[k] Q = Q then
      χ (ptOrbitSumBase hk1 ⟨Q, h⟩) * (ZMod.stdAddChar (ptOrbitTrace ξ η hk1 ⟨Q, h⟩) : ℂ)
    else 0
  have h1 : ∑ 𝔭 ∈ S, (𝔭.card : ℂ) * (langPlaceChar χ ξ η 𝔭) ^ (k / 𝔭.card) =
      ∑ 𝔭 ∈ S, ∑ Q ∈ 𝔭, F Q := by
    refine Finset.sum_congr rfl fun 𝔭 h𝔭 => ?_
    have hconst : ∑ Q ∈ 𝔭, F Q = ∑ _Q ∈ 𝔭, (langPlaceChar χ ξ η 𝔭) ^ (k / 𝔭.card) := by
      refine Finset.sum_congr rfl fun Q hQ => by
        dsimp only [F]; rw [dite_eq_left (hQ_fix 𝔭 h𝔭 Q hQ), hQ_val 𝔭 h𝔭 Q hQ]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [h1, ← Finset.sum_biUnion (fun 𝔭₁ h₁ 𝔭₂ h₂ hne =>
      placesLe_disjoint hp5 hΔ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne)]
  have hbiU : S.biUnion id = (Finset.univ : Finset (FixPt a b k)).image Subtype.val := by
    ext Q
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨𝔭, h𝔭, hQ⟩; exact ⟨⟨Q, hQ_fix 𝔭 h𝔭 Q hQ⟩, rfl⟩
    · rintro ⟨P, rfl⟩
      have hQper : ∃ m : ℕ, 1 ≤ m ∧ (frobAffPt a b)^[m] P.1 = P.1 := ⟨k, hk1, P.2⟩
      have hdvd : degPt hQper ∣ k := (frobAffPt_iterate_eq_iff_dvd hQper k).mp P.2
      have hle : degPt hQper ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans hkN
      refine ⟨frobOrbit hQper, Finset.mem_filter.mpr ⟨(mem_placesLe_iff hp5 hΔ).mpr ⟨P.1, hQper, hle, rfl⟩, ?_⟩,
        mem_frobOrbit_self hQper⟩
      rw [frobOrbit_card]; exact hdvd
  change ∑ x ∈ S.biUnion id, F x = _
  rw [hbiU, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
  refine Finset.sum_congr rfl fun P _ => by dsimp only [F]; rw [dite_eq_left P.2]

/-- Lang-twisted divisor weight is strictly multiplicative under addition of divisors! -/
lemma langChar_div_add {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p)
    {d₁ d₂ : ℕ} (D₁ : FrobInvDiv a b d₁) (D₂ : FrobInvDiv a b d₂)
    (D₁₂ : FrobInvDiv a b (d₁ + d₂)) (hadd : D₁₂.1 = D₁.1 + D₂.1) :
    χ (divSumBase D₁₂) * (ZMod.stdAddChar (ξ * divCoordSumX D₁₂ + η * divCoordSumY D₁₂) : ℂ) =
      (χ (divSumBase D₁) * (ZMod.stdAddChar (ξ * divCoordSumX D₁ + η * divCoordSumY D₁) : ℂ)) *
      (χ (divSumBase D₂) * (ZMod.stdAddChar (ξ * divCoordSumX D₂ + η * divCoordSumY D₂) : ℂ)) := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hs : divSumBase D₁₂ = divSumBase D₁ + divSumBase D₂ := by
    apply shortWeierstrassPointMap_injective ι a b
    rw [shortWeierstrassPointMap_divSumBase, map_add, shortWeierstrassPointMap_divSumBase,
      shortWeierstrassPointMap_divSumBase, hadd, AffPt.divSum_add]
  have hx : divCoordSumX D₁₂ = divCoordSumX D₁ + divCoordSumX D₂ := by
    apply ι.injective
    rw [algebraMap_divCoordSumX, map_add, algebraMap_divCoordSumX, algebraMap_divCoordSumX,
      hadd, Multiset.map_add, Multiset.sum_add]
  have hy : divCoordSumY D₁₂ = divCoordSumY D₁ + divCoordSumY D₂ := by
    apply ι.injective
    rw [algebraMap_divCoordSumY, map_add, algebraMap_divCoordSumY, algebraMap_divCoordSumY,
      hadd, Multiset.map_add, Multiset.sum_add]
  rw [hs, hx, hy, AddChar.map_add_eq_mul,
    show ξ * (divCoordSumX D₁ + divCoordSumX D₂) + η * (divCoordSumY D₁ + divCoordSumY D₂) =
      (ξ * divCoordSumX D₁ + η * divCoordSumY D₁) + (ξ * divCoordSumX D₂ + η * divCoordSumY D₂) by ring,
    AddChar.map_add_eq_mul]
  ring

/-- Lang-twisted divisor weight of `m • 𝔭.val` equals `(langPlaceChar χ ξ η 𝔭) ^ m`! -/
lemma langChar_div_nsmul_place {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p)
    {𝔭 : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (hfrob : 𝔭.val.map (frobAffPt a b) = 𝔭.val) (m : ℕ)
    (D : FrobInvDiv a b (m * 𝔭.card)) (hD : D.1 = m • 𝔭.val) :
    χ (divSumBase D) * (ZMod.stdAddChar (ξ * divCoordSumX D + η * divCoordSumY D) : ℂ) =
      (langPlaceChar χ ξ η 𝔭) ^ m := by
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  let Q𝔭 := ((frobPt_fixed_iff_mem_base (AffPt.divSum 𝔭.val)).mp (frob_divSum_fixed hfrob)).choose
  have hQ𝔭 := ((frobPt_fixed_iff_mem_base (AffPt.divSum 𝔭.val)).mp (frob_divSum_fixed hfrob)).choose_spec
  let c𝔭 : ZMod p := ((frobAlgClos_fixed_iff _).mp (place_sum_fixed ξ η 𝔭 hfrob)).choose
  have hc𝔭 : ι c𝔭 = ∑ Q ∈ 𝔭, (ι ξ * Q.x + ι η * Q.y) :=
    ((frobAlgClos_fixed_iff _).mp (place_sum_fixed ξ η 𝔭 hfrob)).choose_spec
  rw [langPlaceChar_eq χ ξ η 𝔭 hfrob Q𝔭 hQ𝔭 c𝔭 hc𝔭, mul_pow, ← AddChar.map_nsmul_eq_pow, stdAddChar_pow]
  congr 1
  · congr 1
    apply shortWeierstrassPointMap_injective ι a b
    rw [shortWeierstrassPointMap_divSumBase, map_nsmul, hQ𝔭, hD]
    unfold AffPt.divSum
    rw [Multiset.map_nsmul, Multiset.sum_nsmul]
  · congr 2
    apply ι.injective
    rw [map_add, map_mul, map_mul, algebraMap_divCoordSumX, algebraMap_divCoordSumY,
      map_mul, map_natCast, hc𝔭, hD, Multiset.map_nsmul, Multiset.map_nsmul,
      Multiset.sum_nsmul, Multiset.sum_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    have hsum_eq : ∑ Q ∈ 𝔭, (ι ξ * Q.x + ι η * Q.y) =
        ι ξ * (𝔭.val.map AffPt.x).sum + ι η * (𝔭.val.map AffPt.y).sum := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    rw [hsum_eq]; ring

lemma frobInv_count_eq_on_orbit {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {M : Multiset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                         (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))}
    (hM : M.map (frobAffPt a b) = M)
    {P : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hper : ∃ k : ℕ, 1 ≤ k ∧ (frobAffPt a b)^[k] P = P)
    {Q : AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
               (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)}
    (hQ : Q ∈ frobOrbit hper) :
    M.count Q = M.count P := by
  have hstep : ∀ R, M.count (frobAffPt a b R) = M.count R := fun R => by
    conv_lhs => rw [← hM]
    by_cases hR : R ∈ M
    · exact Multiset.count_map_eq_count (frobAffPt a b) M (frobAffPt a b).injective.injOn R hR
    · have hR' : frobAffPt a b R ∉ M.map (frobAffPt a b) := by
        intro hmem; rcases Multiset.mem_map.mp hmem with ⟨S, hS, hSR⟩
        exact hR ((frobAffPt a b).injective hSR ▸ hS)
      rw [Multiset.count_eq_zero.mpr hR', Multiset.count_eq_zero.mpr hR]
  have hiter : ∀ i : ℕ, M.count ((frobAffPt a b)^[i] P) = M.count P := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hstep, ih]
  rcases Finset.mem_image.mp hQ with ⟨i, _, rfl⟩
  exact hiter i

lemma coeff_prod_placesLe_lang_subset {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p)
    {N : ℕ} (s : Finset (Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                                       (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b))))
    (hs : s ⊆ placesLe hp5 hΔ N) :
    ∀ d : ℕ,
      letI : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
      PowerSeries.coeff d (∏ 𝔭 ∈ s, geomStepSeries 𝔭.card (langPlaceChar χ ξ η 𝔭)) =
        ∑ D ∈ Finset.univ.filter (fun D : FrobInvDiv a b d => ∀ P ∈ D.1, ∃ 𝔭 ∈ s, P ∈ 𝔭),
          χ (divSumBase D) * (ZMod.stdAddChar (ξ * divCoordSumX D + η * divCoordSumY D) : ℂ) := by
  induction s using Finset.induction with
  | empty =>
    intro d
    let _ : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hd0 : d = 0
    · subst hd0
      rw [ite_eq_left rfl]
      have hfilt : (Finset.univ.filter fun D : FrobInvDiv a b 0 =>
          ∀ P ∈ D.1, ∃ 𝔭 ∈ (∅ : Finset (Finset (AffPt _ _))), P ∈ 𝔭) = Finset.univ := by
        ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro P hP; rw [Multiset.card_eq_zero.mp D.2.1] at hP; exact absurd hP (Multiset.notMem_zero P)
      rw [hfilt]; exact (langDivCharSum_zero hp5 hΔ χ ξ η).symm
    · rw [ite_eq_right hd0]
      have hemp : (Finset.univ.filter fun D : FrobInvDiv a b d =>
          ∀ P ∈ D.1, ∃ 𝔭 ∈ (∅ : Finset (Finset (AffPt _ _))), P ∈ 𝔭) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro D _ h
        rcases Multiset.exists_mem_of_ne_zero (s := D.1)
          (by intro h0; have hc := D.2.1; rw [h0, Multiset.card_zero] at hc; exact hd0 hc.symm) with ⟨P, hP⟩
        rcases h P hP with ⟨𝔭, h𝔭, _⟩; exact Finset.notMem_empty 𝔭 h𝔭
      rw [hemp, Finset.sum_empty]
  | insert 𝔭 t h𝔭_not ih =>
    intro d
    have h𝔭_in : 𝔭 ∈ placesLe hp5 hΔ N := hs (Finset.mem_insert_self 𝔭 t)
    have ht_sub : t ⊆ placesLe hp5 hΔ N := (Finset.subset_insert 𝔭 t).trans hs
    have h𝔭_pos : 1 ≤ 𝔭.card := placesLe_card_pos hp5 hΔ h𝔭_in
    have h𝔭_frob : 𝔭.val.map (frobAffPt a b) = 𝔭.val := placesLe_val_frob hp5 hΔ h𝔭_in
    rcases (mem_placesLe_iff hp5 hΔ).mp h𝔭_in with ⟨P₀, hP₀per, _, h𝔭_orb⟩
    have hP₀_mem : P₀ ∈ 𝔭 := h𝔭_orb ▸ mem_frobOrbit_self hP₀per
    have hdisj_t : ∀ 𝔮 ∈ t, Disjoint 𝔭 𝔮 := fun 𝔮 h𝔮 =>
      placesLe_disjoint hp5 hΔ h𝔭_in (ht_sub h𝔮) (fun he => h𝔭_not (he ▸ h𝔮))
    let _ : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
    rw [Finset.prod_insert h𝔭_not, PowerSeries.coeff_mul]
    simp_rw [ih ht_sub]
    let r := 𝔭.card
    have hlhs_m :
        ∑ ij ∈ HasAntidiagonal.antidiagonal d,
          PowerSeries.coeff ij.1 (geomStepSeries r (langPlaceChar χ ξ η 𝔭)) *
            (letI : Fintype (FrobInvDiv a b ij.2) := fintypeFrobInvDiv hp5 hΔ ij.2
             ∑ D' ∈ Finset.univ.filter (fun D : FrobInvDiv a b ij.2 => ∀ P ∈ D.1, ∃ 𝔮 ∈ t, P ∈ 𝔮),
               χ (divSumBase D') * (ZMod.stdAddChar (ξ * divCoordSumX D' + η * divCoordSumY D') : ℂ)) =
        ∑ m ∈ (Finset.range (d + 1)).filter (fun m => m * r ≤ d),
          (letI : Fintype (FrobInvDiv a b (d - m * r)) := fintypeFrobInvDiv hp5 hΔ (d - m * r)
           ∑ D' ∈ Finset.univ.filter (fun D : FrobInvDiv a b (d - m * r) => ∀ P ∈ D.1, ∃ 𝔮 ∈ t, P ∈ 𝔮),
             (langPlaceChar χ ξ η 𝔭) ^ m *
               (χ (divSumBase D') * (ZMod.stdAddChar (ξ * divCoordSumX D' + η * divCoordSumY D') : ℂ))) := by
      have hfilt_anti :
          ∑ ij ∈ HasAntidiagonal.antidiagonal d,
            PowerSeries.coeff ij.1 (geomStepSeries r (langPlaceChar χ ξ η 𝔭)) *
              (letI : Fintype (FrobInvDiv a b ij.2) := fintypeFrobInvDiv hp5 hΔ ij.2
               ∑ D' ∈ Finset.univ.filter (fun D : FrobInvDiv a b ij.2 => ∀ P ∈ D.1, ∃ 𝔮 ∈ t, P ∈ 𝔮),
                 χ (divSumBase D') * (ZMod.stdAddChar (ξ * divCoordSumX D' + η * divCoordSumY D') : ℂ)) =
          ∑ ij ∈ (HasAntidiagonal.antidiagonal d).filter (fun ij => r ∣ ij.1),
            (langPlaceChar χ ξ η 𝔭) ^ (ij.1 / r) *
              (letI : Fintype (FrobInvDiv a b ij.2) := fintypeFrobInvDiv hp5 hΔ ij.2
               ∑ D' ∈ Finset.univ.filter (fun D : FrobInvDiv a b ij.2 => ∀ P ∈ D.1, ∃ 𝔮 ∈ t, P ∈ 𝔮),
                 χ (divSumBase D') * (ZMod.stdAddChar (ξ * divCoordSumX D' + η * divCoordSumY D') : ℂ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ij _ => by simp only [geomStepSeries, PowerSeries.coeff_mk]; split_ifs <;> ring
      rw [hfilt_anti]
      refine Finset.sum_bij (fun ij _ => ij.1 / r) ?_ ?_ ?_ ?_
      · intro ij hij
        rcases Finset.mem_filter.mp hij with ⟨hanti, hdvd⟩
        have hsum := HasAntidiagonal.mem_antidiagonal.mp hanti
        have hmul : ij.1 / r * r = ij.1 := Nat.div_mul_cancel hdvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), by omega⟩
      · intro ij₁ h₁ ij₂ h₂ heq
        rcases Finset.mem_filter.mp h₁ with ⟨ha₁, hd₁⟩
        rcases Finset.mem_filter.mp h₂ with ⟨ha₂, hd₂⟩
        have hs₁ := HasAntidiagonal.mem_antidiagonal.mp ha₁
        have hs₂ := HasAntidiagonal.mem_antidiagonal.mp ha₂
        have hfst : ij₁.1 = ij₂.1 := by rw [← Nat.div_mul_cancel hd₁, ← Nat.div_mul_cancel hd₂, heq]
        exact Prod.ext hfst (by omega)
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨_, hmr⟩
        refine ⟨(m * r, d - m * r), Finset.mem_filter.mpr
          ⟨HasAntidiagonal.mem_antidiagonal.mpr (by omega), dvd_mul_left r m⟩,
          Nat.mul_div_cancel m (by omega)⟩
      · rintro ⟨a₁, a₂⟩ hij
        rcases Finset.mem_filter.mp hij with ⟨hanti, hdvd⟩
        have hsum : a₁ + a₂ = d := HasAntidiagonal.mem_antidiagonal.mp hanti
        have hmul : a₁ / r * r = a₁ := Nat.div_mul_cancel hdvd
        have hj : a₂ = d - a₁ / r * r := by omega
        subst a₂; rw [Finset.mul_sum]
    rw [hlhs_m]
    let SuppAll := Finset.univ.filter (fun D : FrobInvDiv a b d => ∀ P ∈ D.1, ∃ 𝔮 ∈ insert 𝔭 t, P ∈ 𝔮)
    have hpart :
        ∑ D ∈ SuppAll, χ (divSumBase D) * (ZMod.stdAddChar (ξ * divCoordSumX D + η * divCoordSumY D) : ℂ) =
        ∑ m ∈ (Finset.range (d + 1)).filter (fun m => m * r ≤ d),
          ∑ D ∈ SuppAll.filter (fun D => D.1.count P₀ = m),
            χ (divSumBase D) * (ZMod.stdAddChar (ξ * divCoordSumX D + η * divCoordSumY D) : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun D : FrobInvDiv a b d => D.1.count P₀)
        (t := (Finset.range (d + 1)).filter (fun m => m * r ≤ d))]
      intro D _
      set m := D.1.count P₀
      have hle_mr : m * r ≤ d := by
        have hsub : m • 𝔭.val ≤ D.1 := by
          rw [Multiset.le_iff_count]; intro Q
          by_cases hQ : Q ∈ 𝔭
          · rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem 𝔭.nodup hQ, mul_one]
            exact (frobInv_count_eq_on_orbit D.2.2 hP₀per (h𝔭_orb ▸ hQ)).symm.le
          · rw [Multiset.count_nsmul, Multiset.count_eq_zero.mpr hQ, mul_zero]; exact Nat.zero_le _
        have hcard := Multiset.card_le_card hsub
        rw [Multiset.card_nsmul, D.2.1] at hcard; exact hcard
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), hle_mr⟩
    rw [hpart]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmr : m * r ≤ d := (Finset.mem_filter.mp hm).2
    let _ : Fintype (FrobInvDiv a b (d - m * r)) := fintypeFrobInvDiv hp5 hΔ (d - m * r)
    refine Finset.sum_bij (fun D' _ =>
      ⟨m • 𝔭.val + D'.1,
        by rw [Multiset.card_add, Multiset.card_nsmul, D'.2.1]; change m * r + (d - m * r) = d; omega,
        by rw [Multiset.map_add, Multiset.map_nsmul, h𝔭_frob, D'.2.2]⟩) ?_ ?_ ?_ ?_
    · intro D' hD'
      have hsupp' := (Finset.mem_filter.mp hD').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun P hP => ?_⟩, ?_⟩
      · rcases Multiset.mem_add.mp hP with hP1 | hP2
        · exact ⟨𝔭, Finset.mem_insert_self 𝔭 t, Multiset.mem_of_mem_nsmul hP1⟩
        · rcases hsupp' P hP2 with ⟨𝔮, h𝔮t, hP𝔮⟩; exact ⟨𝔮, Finset.mem_insert_of_mem h𝔮t, hP𝔮⟩
      · rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_eq_one_of_mem 𝔭.nodup hP₀_mem, mul_one]
        have hP₀_not : P₀ ∉ D'.1 := fun hmem => by
          rcases hsupp' P₀ hmem with ⟨𝔮, h𝔮t, hP₀𝔮⟩
          exact Finset.disjoint_left.mp (hdisj_t 𝔮 h𝔮t) hP₀_mem hP₀𝔮
        rw [Multiset.count_eq_zero.mpr hP₀_not, add_zero]
    · intro D₁ _ D₂ _ heq; exact Subtype.ext (add_left_cancel (congrArg Subtype.val heq))
    · intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hDall, hcntm⟩
      have hsupp := (Finset.mem_filter.mp hDall).2
      let M' := D.1.filter (fun Q => Q ∉ 𝔭)
      have hdecomp : D.1 = m • 𝔭.val + M' := by
        rw [Multiset.ext]; intro Q
        rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_filter]
        by_cases hQ : Q ∈ 𝔭
        · rw [ite_eq_right (not_not.mpr hQ), add_zero, Multiset.count_eq_one_of_mem 𝔭.nodup hQ, mul_one]
          exact (frobInv_count_eq_on_orbit D.2.2 hP₀per (h𝔭_orb ▸ hQ)).trans hcntm
        · rw [ite_eq_left hQ, Multiset.count_eq_zero.mpr hQ, mul_zero, zero_add]
      have hM'_card : M'.card = d - m * r := by
        have hc := congrArg Multiset.card hdecomp
        rw [D.2.1, Multiset.card_add, Multiset.card_nsmul] at hc; change d = m * r + M'.card at hc; omega
      have hM'_frob : M'.map (frobAffPt a b) = M' := by
        have hmap := congrArg (Multiset.map (frobAffPt a b)) hdecomp
        rw [D.2.2, Multiset.map_add, Multiset.map_nsmul, h𝔭_frob] at hmap
        exact add_left_cancel (hmap.symm.trans hdecomp)
      refine ⟨⟨M', hM'_card, hM'_frob⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun Q hQ => ?_⟩,
        Subtype.ext hdecomp.symm⟩
      rcases hsupp Q (Multiset.mem_filter.mp hQ).1 with ⟨𝔮, h𝔮in, hQ𝔮⟩
      rcases Finset.mem_insert.mp h𝔮in with rfl | h𝔮t
      · exact absurd hQ𝔮 (Multiset.mem_filter.mp hQ).2
      · exact ⟨𝔮, h𝔮t, hQ𝔮⟩
    · intro D' _
      let D𝔭 : FrobInvDiv a b (m * r) :=
        ⟨m • 𝔭.val, by rw [Multiset.card_nsmul]; rfl, by rw [Multiset.map_nsmul, h𝔭_frob]⟩
      let Dtot : FrobInvDiv a b (m * r + (d - m * r)) :=
        ⟨m • 𝔭.val + D'.1, by rw [Multiset.card_add, Multiset.card_nsmul, D'.2.1]; rfl,
         by rw [Multiset.map_add, Multiset.map_nsmul, h𝔭_frob, D'.2.2]⟩
      let Dtot' : FrobInvDiv a b d :=
        ⟨m • 𝔭.val + D'.1,
          by rw [Multiset.card_add, Multiset.card_nsmul, D'.2.1]; change m * r + (d - m * r) = d; omega,
          by rw [Multiset.map_add, Multiset.map_nsmul, h𝔭_frob, D'.2.2]⟩
      have hmul := langChar_div_add χ ξ η D𝔭 D' Dtot rfl
      rw [langChar_div_nsmul_place χ ξ η h𝔭_frob m D𝔭 rfl] at hmul
      rw [← hmul]
      have hs : divSumBase Dtot = divSumBase Dtot' := by
        apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) a b
        rw [shortWeierstrassPointMap_divSumBase, shortWeierstrassPointMap_divSumBase]
      have hx : divCoordSumX Dtot = divCoordSumX Dtot' := by
        apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        rw [algebraMap_divCoordSumX, algebraMap_divCoordSumX]
      have hy : divCoordSumY Dtot = divCoordSumY Dtot' := by
        apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        rw [algebraMap_divCoordSumY, algebraMap_divCoordSumY]
      rw [hs, hx, hy]

lemma coeff_prod_placesLe_eq_langDivCharSum {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p)
    {N d : ℕ} (hdN : d ≤ N) :
    PowerSeries.coeff d
      (∏ 𝔭 ∈ placesLe hp5 hΔ N, geomStepSeries 𝔭.card (langPlaceChar χ ξ η 𝔭)) =
    langDivCharSum hp5 hΔ χ ξ η d := by
  rw [coeff_prod_placesLe_lang_subset hp5 hΔ χ ξ η (placesLe hp5 hΔ N) Subset.rfl d]
  unfold langDivCharSum
  let _ : Fintype (FrobInvDiv a b d) := fintypeFrobInvDiv hp5 hΔ d
  congr 1; ext D
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro P hP
  have hiter_mem : ∀ i : ℕ, (frobAffPt a b)^[i] P ∈ D.1.toFinset := fun i => by
    rw [Multiset.mem_toFinset]
    induction i with
    | zero => exact hP
    | succ i ih => rw [Function.iterate_succ_apply', ← D.2.2]; exact Multiset.mem_map_of_mem _ ih
  have hcard_lt : Fintype.card { Q // Q ∈ D.1.toFinset } < Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    have h1 : D.1.toFinset.card ≤ D.1.card := Multiset.toFinset_card_le D.1
    rw [D.2.1] at h1; omega
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (d + 1) => (⟨(frobAffPt a b)^[k.1] P, hiter_mem k.1⟩ : { Q // Q ∈ D.1.toFinset })) hcard_lt
  have hper : ∃ k : ℕ, 1 ≤ k ∧ k ≤ d ∧ (frobAffPt a b)^[k] P = P := by
    have hv : (frobAffPt a b)^[i.1] P = (frobAffPt a b)^[j.1] P := congrArg Subtype.val hij_eq
    rcases lt_or_gt_of_ne (fun h => hij_ne (Fin.ext h)) with hlt | hgt
    · refine ⟨j.1 - i.1, by omega, by omega, ?_⟩
      have hiter : (frobAffPt a b)^[i.1] ((frobAffPt a b)^[j.1 - i.1] P) = (frobAffPt a b)^[i.1] P := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hv.symm
      exact (frobAffPt a b).injective.iterate i.1 hiter
    · refine ⟨i.1 - j.1, by omega, by omega, ?_⟩
      have hiter : (frobAffPt a b)^[j.1] ((frobAffPt a b)^[i.1 - j.1] P) = (frobAffPt a b)^[j.1] P := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le]; exact hv
      exact (frobAffPt a b).injective.iterate j.1 hiter
  rcases hper with ⟨k, hk1, hkd, hkfix⟩
  have hex : ∃ m : ℕ, 1 ≤ m ∧ (frobAffPt a b)^[m] P = P := ⟨k, hk1, hkfix⟩
  have hdeg_le : degPt hex ≤ N := (Nat.find_min' hex ⟨hk1, hkfix⟩).trans (hkd.trans hdN)
  exact ⟨frobOrbit hex, (mem_placesLe_iff hp5 hΔ).mpr ⟨P, hex, hdeg_le, rfl⟩, mem_frobOrbit_self hex⟩

/-- `[ADVANCE]` **EXACT LANG-TWISTED NEWTON RECURRENCE (`d * c_d = ∑_{k=1}^d S_k * c_{d-k}`):** -/
theorem langDivCharSum_newton_rec
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p)
    {d : ℕ} (hd : 1 ≤ d) :
    (d : ℂ) * langDivCharSum hp5 hΔ χ ξ η d =
      ∑ k ∈ Finset.Icc 1 d,
        langEllipticSumSeq a b χ ξ η k * langDivCharSum hp5 hΔ χ ξ η (d - k) := by
  let F : PowerSeries ℂ := ∏ 𝔭 ∈ placesLe hp5 hΔ d, geomStepSeries 𝔭.card (langPlaceChar χ ξ η 𝔭)
  let H : Finset (AffPt (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
                        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)) → PowerSeries ℂ := fun 𝔭 =>
    PowerSeries.mk fun n => if n ≠ 0 ∧ 𝔭.card ∣ n then (𝔭.card : ℂ) * (langPlaceChar χ ξ η 𝔭) ^ (n / 𝔭.card) else 0
  have heul : eulerOp F = (∑ 𝔭 ∈ placesLe hp5 hΔ d, H 𝔭) * F :=
    eulerOp_finset_prod (placesLe hp5 hΔ d) _ H (fun 𝔭 h𝔭 =>
      eulerOp_geomStepSeries (placesLe_card_pos hp5 hΔ h𝔭) (langPlaceChar χ ξ η 𝔭))
  have hcd := congrArg (PowerSeries.coeff d) heul
  rw [show PowerSeries.coeff d (eulerOp F) = (d : ℂ) * PowerSeries.coeff d F by simp [eulerOp],
    coeff_prod_placesLe_eq_langDivCharSum hp5 hΔ χ ξ η le_rfl, PowerSeries.coeff_mul] at hcd
  rw [hcd]
  have hH0 : PowerSeries.coeff 0 (∑ 𝔭 ∈ placesLe hp5 hΔ d, H 𝔭) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun 𝔭 _ => by simp [H]
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.1) ?_ ?_ ?_ ?_
  · intro ij hij hne
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
    have hi0 : ij.1 ≠ 0 := by intro h0; rw [h0, hH0, zero_mul] at hne; exact hne rfl
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro ij₁ h₁ _ ij₂ h₂ _ heq
    have hs₁ := HasAntidiagonal.mem_antidiagonal.mp h₁
    have hs₂ := HasAntidiagonal.mem_antidiagonal.mp h₂
    exact Prod.ext heq (by omega)
  · intro k hk hne
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
    refine ⟨(k, d - k), HasAntidiagonal.mem_antidiagonal.mpr (by omega), ?_, rfl⟩
    intro h0
    have hval : PowerSeries.coeff k (∑ 𝔭 ∈ placesLe hp5 hΔ d, H 𝔭) * PowerSeries.coeff (d - k) F =
        langEllipticSumSeq a b χ ξ η k * langDivCharSum hp5 hΔ χ ξ η (d - k) := by
      rw [map_sum]
      simp_rw [show ∀ 𝔭, PowerSeries.coeff k (H 𝔭) =
        if k ≠ 0 ∧ 𝔭.card ∣ k then (𝔭.card : ℂ) * (langPlaceChar χ ξ η 𝔭) ^ (k / 𝔭.card) else 0 from
          fun _ => PowerSeries.coeff_mk _ _]
      rw [sum_placesLe_lang_logDeriv_coeff hp5 hΔ χ ξ η hk1 hkd,
        coeff_prod_placesLe_eq_langDivCharSum hp5 hΔ χ ξ η (Nat.sub_le d k)]
    exact hne (hval.symm.trans h0)
  · intro ij hij hne
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
    have hi0 : ij.1 ≠ 0 := by intro h0; rw [h0, hH0, zero_mul] at hne; exact hne rfl
    have hj : ij.2 = d - ij.1 := by omega
    rw [hj, map_sum]
    simp_rw [show ∀ 𝔭, PowerSeries.coeff ij.1 (H 𝔭) =
      if ij.1 ≠ 0 ∧ 𝔭.card ∣ ij.1 then (𝔭.card : ℂ) * (langPlaceChar χ ξ η 𝔭) ^ (ij.1 / 𝔭.card) else 0 from
        fun _ => PowerSeries.coeff_mk _ _]
    rw [sum_placesLe_lang_logDeriv_coeff hp5 hΔ χ ξ η (by omega) (by omega),
      coeff_prod_placesLe_eq_langDivCharSum hp5 hΔ χ ξ η (Nat.sub_le d ij.1)]

/-- Reciprocal polynomial coefficient identity:
`coeff (M.card - k) (∏_{ω ∈ M} (X - C ω)) = coeff k (∏_{ω ∈ M} (1 - C ω * X))` for all `k ≤ M.card`. -/
lemma prod_X_sub_C_rev_coeff (M : Multiset ℂ) :
    ∀ k ≤ M.card,
      ((M.map fun ω => (X : ℂ[X]) - C ω).prod).coeff (M.card - k) =
        ((M.map fun ω => (1 : ℂ[X]) - C ω * X).prod).coeff k := by
  induction M using Multiset.induction with
  | empty =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  | cons ω T ih =>
    intro k hk
    rw [Multiset.card_cons] at hk ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    set P := (T.map fun z => (X : ℂ[X]) - C z).prod
    set Q := (T.map fun z => (1 : ℂ[X]) - C z * X).prod
    have hP_deg : P.natDegree ≤ T.card := by
      have h0 : ∀ S : Multiset ℂ, ((S.map fun z => (X : ℂ[X]) - C z).prod).natDegree ≤ S.card := fun S => by
        induction S using Multiset.induction with
        | empty => simp
        | cons z U ihU =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          exact (natDegree_mul_le).trans (by rw [natDegree_X_sub_C]; omega)
      exact h0 T
    have hQ_deg : Q.natDegree ≤ T.card := by
      have h0 : ∀ S : Multiset ℂ, ((S.map fun z => (1 : ℂ[X]) - C z * X).prod).natDegree ≤ S.card := fun S => by
        induction S using Multiset.induction with
        | empty => simp
        | cons z U ihU =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          have h1 : ((1 : ℂ[X]) - C z * X).natDegree ≤ 1 :=
            (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le z X).trans natDegree_X_le))
          exact (natDegree_mul_le).trans (by omega)
      exact h0 T
    have hlhs : (((X : ℂ[X]) - C ω) * P).coeff (T.card + 1 - k) =
        (if k ≤ T.card then P.coeff (T.card - k) else 0) - ω * P.coeff (T.card + 1 - k) := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
      congr 1
      by_cases hkT : k ≤ T.card
      · rw [ite_eq_left hkT, show T.card + 1 - k = (T.card - k) + 1 by omega, coeff_X_mul]
      · have hkeq : k = T.card + 1 := by omega
        rw [ite_eq_right hkT, hkeq, Nat.sub_self, coeff_X_mul_zero]
    have hrhs : (((1 : ℂ[X]) - C ω * X) * Q).coeff k =
        Q.coeff k - ω * (if 1 ≤ k then Q.coeff (k - 1) else 0) := by
      rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul]
      congr 2
      by_cases hk1 : 1 ≤ k
      · rw [ite_eq_left hk1]; conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [coeff_X_mul]
      · have hk0 : k = 0 := by omega
        rw [ite_eq_right hk1, hk0, coeff_X_mul_zero]
    rw [hlhs, hrhs]
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_left (Nat.zero_le _), ite_eq_right (by decide : ¬ 1 ≤ 0), mul_zero, sub_zero,
        Nat.sub_zero, Nat.sub_zero, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < T.card + 1),
        mul_zero, sub_zero]
      exact ih 0 (Nat.zero_le _)
    · by_cases hkT : k ≤ T.card
      · rw [ite_eq_left hkT, ite_eq_left (by omega : 1 ≤ k),
          show T.card + 1 - k = T.card - (k - 1) by omega,
          ih k hkT, ih (k - 1) (by omega)]
      · have hkeq : k = T.card + 1 := by omega
        rw [ite_eq_right hkT, ite_eq_left (by omega : 1 ≤ k), hkeq, Nat.sub_self,
          show T.card + 1 - 1 = T.card by omega,
          coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < T.card + 1)]
        have hih := ih T.card le_rfl
        rw [Nat.sub_self] at hih
        rw [hih]

/-- `[ADVANCE]` **PURELY ALGEBRAIC ROOT EXTRACTION FROM NEWTON'S IDENTITIES:**
Given ANY sequences `S, c : ℕ → ℂ` with `c 0 = 1`, `c d = 0` for `d > D`, and Newton's identities
`d * c d = ∑_{k=1}^d S k * c (d - k)` for all `d ≥ 1`, there exists `R : Multiset ℂ` of cardinality
`R.card ≤ D` such that `S m = -(R.map (· ^ m)).sum` for EVERY `m ≥ 1`! -/
theorem exists_roots_of_newton_rec
    (S c : ℕ → ℂ) (D : ℕ)
    (hc0 : c 0 = 1)
    (hvan : ∀ d : ℕ, D < d → c d = 0)
    (hnewt : ∀ d : ℕ, 1 ≤ d → (d : ℂ) * c d = ∑ k ∈ Finset.Icc 1 d, S k * c (d - k)) :
    ∃ R : Multiset ℂ, R.card ≤ D ∧ ∀ m : ℕ, 1 ≤ m → S m = -(R.map (· ^ m)).sum := by
  let Prev : ℂ[X] := ∑ d ∈ Finset.range (D + 1), C (c d) * X ^ (D - d)
  have hPrev_coeff : ∀ j : ℕ, Prev.coeff j = if j ≤ D then c (D - j) else 0 := fun j => by
    dsimp only [Prev]
    change (Polynomial.lcoeff ℂ j) (∑ d ∈ Finset.range (D + 1), C (c d) * X ^ (D - d)) = _
    rw [map_sum]
    change ∑ d ∈ Finset.range (D + 1), (C (c d) * X ^ (D - d)).coeff j = _
    by_cases hj : j ≤ D
    · rw [ite_eq_left hj, Finset.sum_eq_single (D - j)]
      · rw [coeff_C_mul, coeff_X_pow, ite_eq_left (by omega : j = D - (D - j)), mul_one]
      · intro d hd hne
        rw [Finset.mem_range] at hd
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : j ≠ D - d), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_range] at hd
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : j ≠ D - d), mul_zero]
  have hPrev_deg : Prev.natDegree = D := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj; rw [hPrev_coeff, ite_eq_right (by omega)]
    · apply le_natDegree_of_ne_zero
      rw [hPrev_coeff, ite_eq_left le_rfl, Nat.sub_self, hc0]; exact one_ne_zero
  have hPrev_monic : Prev.Monic := by
    rw [Monic, leadingCoeff, hPrev_deg, hPrev_coeff, ite_eq_left le_rfl, Nat.sub_self, hc0]
  let R : Multiset ℂ := Prev.roots
  have hR_card : R.card = D := by
    rw [← hPrev_deg]; exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits Prev)
  have hPrev_prod : Prev = (R.map fun ω => (X : ℂ[X]) - C ω).prod :=
    (IsAlgClosed.splits Prev).eq_prod_roots_of_monic hPrev_monic
  -- Show `PowerSeries.mk c = (R.map fun ω => 1 - PowerSeries.C ω * PowerSeries.X).prod`!
  let Lps : PowerSeries ℂ := PowerSeries.mk c
  have hLps_eq : Lps = (R.map fun ω => (1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X).prod := by
    let Qpoly : ℂ[X] := (R.map fun ω => (1 : ℂ[X]) - C ω * X).prod
    have hQpoly_deg : Qpoly.natDegree ≤ D := by
      have h0 : ∀ S : Multiset ℂ, ((S.map fun z => (1 : ℂ[X]) - C z * X).prod).natDegree ≤ S.card := fun S => by
        induction S using Multiset.induction with
        | empty => simp
        | cons z U ihU =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          have h1 : ((1 : ℂ[X]) - C z * X).natDegree ≤ 1 :=
            (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le z X).trans natDegree_X_le))
          exact (natDegree_mul_le).trans (by omega)
      exact (h0 R).trans hR_card.le
    have hQpoly_coeff : ∀ k : ℕ, Qpoly.coeff k = c k := fun k => by
      by_cases hk : k ≤ D
      · have hrev := prod_X_sub_C_rev_coeff R k (hR_card.symm ▸ hk)
        rw [← hPrev_prod, hR_card, hPrev_coeff, ite_eq_left (Nat.sub_le D k),
          show D - (D - k) = k by omega] at hrev
        exact hrev.symm
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : Qpoly.natDegree < k), hvan k (by omega)]
    have hcoe : (Qpoly : PowerSeries ℂ) =
        (R.map fun ω => (1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X).prod := by
      change Polynomial.coeToPowerSeries.ringHom ((R.map fun ω => (1 : ℂ[X]) - C ω * X).prod) = _
      rw [map_multiset_prod, Multiset.map_map]
      congr 1; refine Multiset.map_congr rfl fun ω _ => ?_
      simp [Polynomial.coeToPowerSeries.ringHom]
    rw [← hcoe]
    ext k
    simp only [Lps, PowerSeries.coeff_mk, Polynomial.coeff_coe, hQpoly_coeff]
  -- Apply `eulerOp` to `Lps = ∏_{ω ∈ R} (1 - C ω * X)`!
  have heul_factor : ∀ ω : ℂ,
      eulerOp ((1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X) =
        (PowerSeries.mk fun k => if k = 0 then 0 else -(ω ^ k)) *
          ((1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X) := fun ω => by
    have h1 : ((1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X) * geomStepSeries 1 ω = 1 := by
      simpa using one_sub_mul_geomStepSeries (r := 1) le_rfl ω
    have he1 : eulerOp ((1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X) =
        -(PowerSeries.C ω * PowerSeries.X) := by
      ext n
      simp only [eulerOp, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, map_neg]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · by_cases hn1 : n = 1
        · subst hn1; simp
        · simp [hn0, hn1]
    have hneg_ser : (PowerSeries.mk fun k => if k = 0 then 0 else -(ω ^ k)) =
        -(PowerSeries.C ω * PowerSeries.X) * geomStepSeries 1 ω := by
      ext n
      rw [neg_mul, map_neg, mul_assoc, PowerSeries.coeff_C_mul, mul_comm PowerSeries.X,
        show (PowerSeries.X : PowerSeries ℂ) = PowerSeries.X ^ 1 from (pow_one _).symm,
        PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [ite_eq_right hn0, ite_eq_left (by omega : 1 ≤ n)]
        simp only [geomStepSeries, PowerSeries.coeff_mk, one_dvd, ↓reduceIte, Nat.div_one]
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ']
    rw [he1, hneg_ser]
    calc -(PowerSeries.C ω * PowerSeries.X)
        = -(PowerSeries.C ω * PowerSeries.X) * 1 := (mul_one _).symm
      _ = -(PowerSeries.C ω * PowerSeries.X) *
            (((1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X) * geomStepSeries 1 ω) := by rw [h1]
      _ = (-(PowerSeries.C ω * PowerSeries.X) * geomStepSeries 1 ω) *
            ((1 : PowerSeries ℂ) - PowerSeries.C ω * PowerSeries.X) := by ring
  have heul_Lps : eulerOp Lps =
      (PowerSeries.mk fun k => if k = 0 then 0 else -(R.map (· ^ k)).sum) * Lps := by
    rw [hLps_eq, eulerOp_multiset_prod R _ _ (fun ω _ => heul_factor ω)]
    congr 1
    ext k
    rw [PowerSeries.coeff_mk]
    change (PowerSeries.coeff k) ((R.map fun ω => PowerSeries.mk fun n => if n = 0 then 0 else -(ω ^ n)).sum) = _
    rw [map_multiset_sum, Multiset.map_map]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [ite_eq_right hk0]
      have hrew : (R.map ((PowerSeries.coeff k) ∘ fun ω => PowerSeries.mk fun n => if n = 0 then 0 else -(ω ^ n))) =
          R.map (fun ω => -(ω ^ k)) := by
        refine Multiset.map_congr rfl fun ω _ => by simp [hk0]
      rw [hrew, show (R.map fun ω => -(ω ^ k)).sum = -(R.map (· ^ k)).sum by
        induction R using Multiset.induction with
        | empty => simp
        | cons z U ihU => simp [ihU]; ring]
  -- Extract the Newton recurrence for `T k := -(R.map (· ^ k)).sum`:
  let T : ℕ → ℂ := fun k => -(R.map (· ^ k)).sum
  have hnewt_T : ∀ d : ℕ, 1 ≤ d → (d : ℂ) * c d = ∑ k ∈ Finset.Icc 1 d, T k * c (d - k) := by
    intro d hd
    have hcd := congrArg (PowerSeries.coeff d) heul_Lps
    simp only [Lps, eulerOp, PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hcd
    rw [hcd]
    refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.1) ?_ ?_ ?_ ?_
    · intro ij hij hne
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
      have hi0 : ij.1 ≠ 0 := by intro h0; rw [h0, ite_eq_left rfl, zero_mul] at hne; exact hne rfl
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro ij₁ h₁ _ ij₂ h₂ _ heq
      have hs₁ := HasAntidiagonal.mem_antidiagonal.mp h₁
      have hs₂ := HasAntidiagonal.mem_antidiagonal.mp h₂
      exact Prod.ext heq (by omega)
    · intro k hk hne
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
      refine ⟨(k, d - k), HasAntidiagonal.mem_antidiagonal.mpr (by omega), ?_, rfl⟩
      rw [ite_eq_right (by omega : k ≠ 0)]; exact hne
    · intro ij hij hne
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
      have hi0 : ij.1 ≠ 0 := by intro h0; rw [h0, ite_eq_left rfl, zero_mul] at hne; exact hne rfl
      rw [ite_eq_right hi0, show ij.2 = d - ij.1 by omega]
  -- Deduce `S m = T m` for all `m ≥ 1` by strong induction using `c 0 = 1`!
  refine ⟨R, hR_card.le, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hdiff : ∑ k ∈ Finset.Icc 1 m, (S k - T k) * c (m - k) = 0 := by
      have heq := (hnewt m hm).symm.trans (hnewt_T m hm)
      have hsub : ∑ k ∈ Finset.Icc 1 m, S k * c (m - k) -
          ∑ k ∈ Finset.Icc 1 m, T k * c (m - k) = 0 := sub_eq_zero.mpr heq
      rw [← Finset.sum_sub_distrib] at hsub
      simpa [sub_mul] using hsub
    have hsplit : ∑ k ∈ Finset.Icc 1 m, (S k - T k) * c (m - k) = (S m - T m) * c 0 := by
      rw [Finset.sum_eq_single m]
      · rw [Nat.sub_self]
      · intro k hk hkm
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm' : k < m := lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkm
        rw [ih k hkm' hk1, sub_self, zero_mul]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩) hnot
    rw [hsplit, hc0, mul_one] at hdiff
    exact sub_eq_zero.mp hdiff


/-- `[BREAKTHROUGH]` **STAGE 1 UNCONDITIONAL FENCE 1 DISCHARGE (`η ≠ 0`, EVERY `χ` — ALL `α ≠ 0` AND `α = 0`):** -/
theorem exists_lang_Lpoly_roots_of_eta_ne_zero
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ η : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (hη : η ≠ 0) :
    ∃ R : Multiset ℂ, R.card ≤ 4 ∧
      ∀ m ≥ 1, langEllipticSumSeq a b χ ξ η m = -(R.map (· ^ m)).sum :=
  exists_roots_of_newton_rec
    (langEllipticSumSeq a b χ ξ η)
    (langDivCharSum hp5 hΔ χ ξ η) 4
    (langDivCharSum_zero hp5 hΔ χ ξ η)
    (fun d hd => langDivCharSum_eq_zero_of_eta_ne_zero hp5 hΔ χ hη (by omega))
    (fun _ hd => langDivCharSum_newton_rec hp5 hΔ χ ξ η hd)

/-- `[BREAKTHROUGH]` **STAGE 1 UNCONDITIONAL FENCE 1 DISCHARGE (`η = 0, ξ ≠ 0`, EVERY `χ`):** -/
theorem exists_lang_Lpoly_roots_of_eta_eq_zero
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (hξ : ξ ≠ 0) :
    ∃ R : Multiset ℂ, R.card ≤ 3 ∧
      ∀ m ≥ 1, langEllipticSumSeq a b χ ξ 0 m = -(R.map (· ^ m)).sum :=
  exists_roots_of_newton_rec
    (langEllipticSumSeq a b χ ξ 0)
    (langDivCharSum hp5 hΔ χ ξ 0) 3
    (langDivCharSum_zero hp5 hΔ χ ξ 0)
    (fun d hd => langDivCharSum_eq_zero_of_eta_eq_zero hp5 hΔ χ hξ (by omega))
    (fun _ hd => langDivCharSum_newton_rec hp5 hΔ χ ξ 0 hd)

/-- `[BREAKTHROUGH]` **STAGE 1 PURE LANG CHARACTER IDENTITY (`ξ = η = 0, χ ≠ 1`):**
For EVERY prime `p ≥ 5`, EVERY smooth elliptic curve `E / 𝔽_p` (ANY group order!),
EVERY nontrivial group character `χ ≠ 1`, and EVERY `m ≥ 1`:
`langEllipticSumSeq a b χ 0 0 m = -1`! -/
theorem langEllipticSumSeq_eq_neg_one_of_nontriv
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (hχ : χ ≠ 1) :
    ∀ m ≥ 1, langEllipticSumSeq a b χ 0 0 m = -1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hrec := langDivCharSum_newton_rec hp5 hΔ χ 0 0 hm
    by_cases hm1 : m = 1
    · subst hm1
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
        langDivCharSum_zero, langDivCharSum_one_of_zero_zero hp5 hΔ χ hχ] at hrec
      simpa using hrec.symm
    · have hm2 : 2 ≤ m := by omega
      rw [langDivCharSum_eq_zero_of_zero_zero hp5 hΔ χ hχ hm2, mul_zero] at hrec
      have hsplit : ∑ k ∈ Finset.Icc 1 m,
          langEllipticSumSeq a b χ 0 0 k * langDivCharSum hp5 hΔ χ 0 0 (m - k) =
          langEllipticSumSeq a b χ 0 0 m * langDivCharSum hp5 hΔ χ 0 0 0 +
          langEllipticSumSeq a b χ 0 0 (m - 1) * langDivCharSum hp5 hΔ χ 0 0 1 := by
        have hsub : ({m, m - 1} : Finset ℕ) ⊆ Finset.Icc 1 m := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by omega : m ≠ m - 1), Nat.sub_self, show m - (m - 1) = 1 by omega]
        · intro k hk hnot
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hkm := (Finset.mem_Icc.mp hk).2
          have hne1 : k ≠ m := fun h => hnot (by simp [h])
          have hne2 : k ≠ m - 1 := fun h => hnot (by simp [h])
          rw [langDivCharSum_eq_zero_of_zero_zero hp5 hΔ χ hχ (by omega : 2 ≤ m - k), mul_zero]
      rw [hsplit, langDivCharSum_zero, langDivCharSum_one_of_zero_zero hp5 hΔ χ hχ,
        ih (m - 1) (by omega) (by omega)] at hrec
      linear_combination -hrec

/-- For ANY proper subgroup `H ≠ ⊤` of a finite `AddCommGroup A`, there exists a nontrivial
character `χ : AddChar A ℂ` trivial on `H`. -/
lemma exists_nontriv_addChar_trivial_on {A : Type*} [AddCommGroup A] [Fintype A]
    (H : AddSubgroup A) (hH : H ≠ ⊤) :
    ∃ χ : AddChar A ℂ, χ ≠ 1 ∧ ∀ h ∈ H, χ h = 1 := by
  have hQ_nontriv : ∃ q : A ⧸ H, q ≠ 0 := by
    by_contra h; push Not at h; apply hH
    rw [eq_top_iff]; intro a _
    exact (QuotientAddGroup.eq_zero_iff a).mp (h (QuotientAddGroup.mk a))
  obtain ⟨q, hq_ne⟩ := hQ_nontriv
  obtain ⟨ι, _, p, hp, e, ⟨iso⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (A ⧸ H)
  have hne_ds : iso q ≠ 0 := fun h0 => hq_ne (iso.injective (h0.trans (map_zero iso).symm))
  have hex_i : ∃ i : ι, (iso q) i ≠ 0 := by
    by_contra h; push Not at h; apply hne_ds; ext i; exact h i
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hN_pos : 0 < p i₀ ^ e i₀ := pow_pos (hp i₀).pos _
  have : NeZero (p i₀ ^ e i₀) := ⟨hN_pos.ne'⟩
  let proj : A →+ ZMod (p i₀ ^ e i₀) :=
    { toFun := fun a => iso (QuotientAddGroup.mk' H a) i₀
      map_zero' := by simp
      map_add' := fun x y => by simp }
  let χ : AddChar A ℂ := (ZMod.stdAddChar (N := p i₀ ^ e i₀)).compAddMonoidHom proj
  refine ⟨χ, ?_, fun h hh => ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    intro h1
    have ha := congrArg (fun f : AddChar A ℂ => f a) h1
    simp only [χ, AddChar.compAddMonoidHom_apply, one_apply] at ha
    rw [← (ZMod.stdAddChar (N := p i₀ ^ e i₀)).map_zero_eq_one] at ha
    exact hi₀ (ZMod.injective_stdAddChar ha)
  · simp only [χ, AddChar.compAddMonoidHom_apply]
    have hq0 : QuotientAddGroup.mk' H h = 0 := by
      rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff h).mpr hh]
    have h0 : proj h = 0 := by
      change iso (QuotientAddGroup.mk' H h) i₀ = 0
      rw [hq0, map_zero, DirectSum.zero_apply]
    rw [h0, AddChar.map_zero_eq_one]

/-- `[BREAKTHROUGH]` **STAGE 1 COROLLARY — UNCONDITIONAL ALL-`m` EXACT LANG SEQUENCE FOR EVERY SMOOTH
ELLIPTIC CURVE `E / 𝔽_p` (`p ≥ 5`, ANY GROUP ORDER `n`, INCLUDING EVEN/COMPOSITE ORDER, `n ∣ m`, AND `p ∣ m`!):** -/
theorem lang_exact_sequence_all_smooth_all_m
    {p m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hm : 1 ≤ m)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcardK : Fintype.card K = p ^ m) :
    let W0 := (shortWeierstrass a b).toAffine
    let WK := (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine
    let ιPt := shortWeierstrassPointMap (algebraMap (ZMod p) K) a b
    let L := langPtK (a := a) (b := b) K
    let T := tracePtK (a := a) (b := b) K m
    let n := Fintype.card W0.Point
    T.range = ιPt.range ∧
    L.range = T.ker ∧
    ∃ R : W0.Point → WK.Point,
      R 0 = 0 ∧
      (∀ P₀, T (R P₀) = ιPt P₀) ∧
      (∀ (P : WK.Point) (P₀ : W0.Point),
        (Finset.univ.filter fun Q => L Q = P - R P₀).card =
          if T P = ιPt P₀ then n else 0) ∧
      (∀ (f : WK.Point → ℂ) (χ : W0.Point → ℂ),
        (∑ P : WK.Point, f P * χ (tracePtBase (a := a) (b := b) K m P)) =
        ((n : ℝ) : ℂ)⁻¹ *
          ∑ P₀ : W0.Point, χ P₀ * ∑ Q : WK.Point, f (L Q + R P₀)) := by
  intro W0 WK ιPt L T n
  have hkerL : L.ker = ιPt.range := by
    ext P
    rw [AddMonoidHom.mem_ker]
    change frobPtK K P - P = 0 ↔ P ∈ ιPt.range
    rw [sub_eq_zero, frobPtK_fixed_iff_mem_base K P]
    rfl
  have hrange_card : Fintype.card ιPt.range = n := by
    have heq := Fintype.card_of_bijective (f := ιPt.rangeRestrict)
      ⟨fun x y h => shortWeierstrassPointMap_injective (algebraMap (ZMod p) K) a b (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by rcases hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩
    exact heq.symm
  have hTr_le : T.range ≤ ιPt.range := by
    rintro P ⟨Q, rfl⟩
    exact (frobPtK_fixed_iff_mem_base K (T Q)).mp (frobPtK_tracePtK K hcardK hm Q)
  let trBaseHom : WK.Point →+ W0.Point :=
    { toFun := tracePtBase (a := a) (b := b) K m
      map_zero' := by
        apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) K) a b
        rw [shortWeierstrassPointMap_tracePtBase K hcardK hm, map_zero, map_zero]
      map_add' := fun P Q => by
        apply shortWeierstrassPointMap_injective (algebraMap (ZMod p) K) a b
        rw [map_add, shortWeierstrassPointMap_tracePtBase K hcardK hm,
          shortWeierstrassPointMap_tracePtBase K hcardK hm,
          shortWeierstrassPointMap_tracePtBase K hcardK hm, map_add] }
  have htrBase_surj : trBaseHom.range = ⊤ := by
    by_contra hne
    obtain ⟨χ, hχ_ne, hχ_triv⟩ := exists_nontriv_addChar_trivial_on trBaseHom.range hne
    have hS_neg1 : langEllipticCharSum K m a b χ 0 0 = -1 := by
      have hseq := langEllipticSumSeq_eq_neg_one_of_nontriv hp5 hΔ χ hχ_ne m hm
      rw [← hseq]; unfold langEllipticSumSeq
      by_cases hm1 : m = 1
      · subst hm1; rw [ite_eq_left rfl]
        let e1 : ZMod p ≃ₐ[ZMod p] K := AlgEquiv.ofBijective (Algebra.ofId (ZMod p) K)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨(algebraMap (ZMod p) K).injective, by rw [ZMod.card, hcardK, pow_one]⟩)
        exact (langEllipticCharSum_congr le_rfl (by rw [ZMod.card, pow_one]) hcardK e1 a b χ 0 0).symm
      · rw [ite_eq_right hm1, ite_eq_left hm]
        let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
        have hcardG : Fintype.card (GaloisField p m) = p ^ m := by
          rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p m (by omega)
        let eG : K ≃ₐ[ZMod p] GaloisField p m := GaloisField.algEquivGaloisFieldOfFintype p m hcardK
        exact langEllipticCharSum_congr hm hcardK hcardG eG a b χ 0 0
    have hS_nonneg : langEllipticCharSum K m a b χ 0 0 = (((Finset.univ : Finset WK.Point).erase 0).card : ℂ) := by
      unfold langEllipticCharSum
      have h1 : ∀ P ∈ (Finset.univ : Finset WK.Point).erase 0,
          χ (tracePtBase (a := a) (b := b) K m P) *
            (ZMod.stdAddChar (fieldFrobTrace (p := p) m
              (algebraMap (ZMod p) K 0 * affPointX P + algebraMap (ZMod p) K 0 * affPointY P)) : ℂ) = 1 := fun P _ => by
        have htr0 : fieldFrobTrace (p := p) m
            (algebraMap (ZMod p) K 0 * affPointX P + algebraMap (ZMod p) K 0 * affPointY P) = 0 := by
          apply (algebraMap (ZMod p) K).injective
          rw [algebraMap_fieldFrobTrace hm hcardK, map_zero]
          refine Finset.sum_eq_zero fun i _ => by
            simp only [zero_mul, add_zero, zero_pow (pow_ne_zero i hp.out.ne_zero)]
        rw [htr0, AddChar.map_zero_eq_one, mul_one]
        exact hχ_triv (trBaseHom P) ⟨P, rfl⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hS_nonneg] at hS_neg1
    have hre := congrArg Complex.re hS_neg1
    simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
    have hnn : (0 : ℝ) ≤ (((Finset.univ : Finset WK.Point).erase 0).card : ℝ) := Nat.cast_nonneg _
    linarith
  have hTr_eq : T.range = ιPt.range := by
    apply le_antisymm hTr_le
    rintro _ ⟨Q, rfl⟩
    have hmem : Q ∈ trBaseHom.range := by rw [htrBase_surj]; trivial
    rcases hmem with ⟨P, hP⟩
    exact ⟨P, by rw [← shortWeierstrassPointMap_tracePtBase K hcardK hm P]; exact congrArg ιPt hP⟩
  have hLr_le : L.range ≤ T.ker := fun _ ⟨Q, hQ⟩ => hQ ▸ tracePtK_langPtK_eq_zero K hcardK Q
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨0⟩
  have hkerL_card : Nat.card L.ker = n := by rw [hkerL, Nat.card_eq_fintype_card, hrange_card]
  have hTr_card : Nat.card T.range = n := by rw [hTr_eq, Nat.card_eq_fintype_card, hrange_card]
  have hLr_card_eq : Nat.card L.range = Nat.card T.ker := by
    have h1 := addMonoidHom_natCard_range_mul_ker L
    have h2 := addMonoidHom_natCard_range_mul_ker T
    have hmul : n * Nat.card L.range = n * Nat.card T.ker := by
      calc n * Nat.card L.range = Nat.card L.range * Nat.card L.ker := by rw [hkerL_card, mul_comm]
        _ = Nat.card T.range * Nat.card T.ker := h1.trans h2.symm
        _ = n * Nat.card T.ker := by rw [hTr_card]
    exact Nat.eq_of_mul_eq_mul_left hn_pos hmul
  have hLr_eq : L.range = T.ker := AddSubgroup.eq_of_le_of_card_ge hLr_le hLr_card_eq.ge
  have hex_R : ∀ P₀ : W0.Point, ∃ r : WK.Point, T r = ιPt P₀ := fun P₀ => by
    have hmem : ιPt P₀ ∈ T.range := by rw [hTr_eq]; exact ⟨P₀, rfl⟩
    exact hmem
  let R : W0.Point → WK.Point := fun P₀ => if P₀ = 0 then 0 else (hex_R P₀).choose
  have hR0 : R 0 = 0 := by simp [R]
  have hR : ∀ P₀ : W0.Point, T (R P₀) = ιPt P₀ := fun P₀ => by
    dsimp only [R]; split_ifs with h0
    · subst h0; rw [map_zero, map_zero]
    · exact (hex_R P₀).choose_spec
  have hfib : ∀ (P : WK.Point) (P₀ : W0.Point),
      (Finset.univ.filter fun Q => L Q = P - R P₀).card =
        if T P = ιPt P₀ then n else 0 := fun P P₀ => by
    have hT_sub : T (P - R P₀) = T P - ιPt P₀ := by rw [map_sub, hR P₀]
    by_cases hcond : T P = ιPt P₀
    · rw [ite_eq_left hcond]
      have hmem_ker : P - R P₀ ∈ T.ker := by rw [AddMonoidHom.mem_ker, hT_sub, hcond, sub_self]
      rw [← hLr_eq] at hmem_ker
      rcases hmem_ker with ⟨Q₀, hQ₀⟩
      have hset : (Finset.univ.filter fun Q => L Q = P - R P₀) =
          Finset.univ.image (fun K0 : L.ker => Q₀ + (K0 : _)) := by
        ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hLQ
          have hdiff : Q - Q₀ ∈ L.ker := by rw [AddMonoidHom.mem_ker, map_sub, hLQ, hQ₀, sub_self]
          exact ⟨⟨Q - Q₀, hdiff⟩, add_sub_cancel Q₀ Q⟩
        · rintro ⟨⟨K0, hK0⟩, rfl⟩
          rw [map_add, hQ₀, AddMonoidHom.mem_ker.mp hK0, add_zero]
      rw [hset, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (add_left_cancel h)),
        Finset.card_univ, ← Nat.card_eq_fintype_card, hkerL_card]
    · rw [ite_eq_right hcond, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro Q _ hLQ
      have hmem : P - R P₀ ∈ L.range := ⟨Q, hLQ⟩
      rw [hLr_eq, AddMonoidHom.mem_ker, hT_sub, sub_eq_zero] at hmem
      exact hcond hmem
  refine ⟨hTr_eq, hLr_eq, R, hR0, hR, hfib, fun f χ => ?_⟩
  have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hinner : ∀ P₀ : W0.Point,
      (∑ Q : WK.Point, f (L Q + R P₀)) =
      ((n : ℝ) : ℂ) * ∑ P : WK.Point, if tracePtBase (a := a) (b := b) K m P = P₀ then f P else 0 := fun P₀ => by
    calc ∑ Q, f (L Q + R P₀)
        = ∑ Q, ∑ P, if L Q + R P₀ = P then f P else 0 := Finset.sum_congr rfl fun Q _ => by simp
      _ = ∑ P, ∑ Q, if L Q + R P₀ = P then f P else 0 := Finset.sum_comm
      _ = ∑ P, ((Finset.univ.filter fun Q => L Q = P - R P₀).card : ℂ) * f P :=
          Finset.sum_congr rfl fun P _ => by
            have heq : (∑ Q, if L Q + R P₀ = P then f P else 0) =
                ∑ Q ∈ Finset.univ.filter (fun Q => L Q = P - R P₀), f P := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun Q _ => by
                have hiff : L Q + R P₀ = P ↔ L Q = P - R P₀ := eq_sub_iff_add_eq.symm
                simp only [hiff]
            rw [heq, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ P, ((if T P = ιPt P₀ then n else 0 : ℕ) : ℂ) * f P :=
          Finset.sum_congr rfl fun P _ => by rw [hfib P P₀]
      _ = ((n : ℝ) : ℂ) * ∑ P, if tracePtBase (a := a) (b := b) K m P = P₀ then f P else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          have hiff : T P = ιPt P₀ ↔ tracePtBase (a := a) (b := b) K m P = P₀ := by
            rw [← shortWeierstrassPointMap_tracePtBase K hcardK hm P]
            exact (shortWeierstrassPointMap_injective (algebraMap (ZMod p) K) a b).eq_iff
          simp only [hiff]; split_ifs <;> simp
  simp_rw [hinner]
  rw [show (∑ P₀ : W0.Point, χ P₀ * (((n : ℝ) : ℂ) * ∑ P : WK.Point,
        if tracePtBase (a := a) (b := b) K m P = P₀ then f P else 0)) =
      ((n : ℝ) : ℂ) * ∑ P₀ : W0.Point, ∑ P : WK.Point,
        if tracePtBase (a := a) (b := b) K m P = P₀ then f P * χ P₀ else 0 by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P₀ _ => by
      rw [mul_left_comm, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun P _ => by split_ifs <;> ring]
  rw [inv_mul_cancel_left₀ hn_ne, Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => by simp

/-- **Surjectivity of `L = Frob_p - id` onto `E(K)` inside `E(AlgebraicClosure K)`:**
For EVERY smooth `E / 𝔽_p` (`p ≥ 5`), EVERY finite extension `K / 𝔽_p` (`|K| = p^m`, `m ≥ 1`),
and EVERY `R₀ ∈ E(K)`, there exists `Q₀ ∈ E(AlgebraicClosure K)` with `L(Q₀) = -R₀`! -/
theorem exists_langPt_eq_neg_of_mem_K
    {p m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hm : 1 ≤ m)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcardK : Fintype.card K = p ^ m)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point) :
    ∃ Q₀ : (shortWeierstrass (algebraMap (ZMod p) (AlgebraicClosure K) a)
                             (algebraMap (ZMod p) (AlgebraicClosure K) b)).toAffine.Point,
      langPtK (a := a) (b := b) (AlgebraicClosure K) Q₀ =
        -(castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) a).symm
          (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) b).symm
          (shortWeierstrassPointMap (algebraMap K (AlgebraicClosure K))
            (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)) R₀) := by
  let L := AlgebraicClosure K
  let n := Fintype.card (shortWeierstrass a b).toAffine.Point
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨0⟩
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn_pos
  have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  let K' : Subfield L :=
    { carrier := { z : L | z ^ (p ^ (m * n)) = z }
      mul_mem' := fun {x y} hx hy => by change (x * y) ^ _ = _; rw [mul_pow, hx, hy]
      one_mem' := by change (1 : L) ^ _ = 1; exact one_pow _
      add_mem' := fun {x y} hx hy => by change (x + y) ^ _ = _; rw [add_pow_char_pow, hx, hy]
      zero_mem' := by change (0 : L) ^ _ = 0; exact zero_pow (pow_ne_zero _ hp.out.ne_zero)
      neg_mem' := fun {x} hx => by
        change (-x) ^ (p ^ (m * n)) = -x
        have hodd : Odd (p ^ (m * n)) := Odd.pow (hp.out.odd_of_ne_two (by omega))
        rw [hodd.neg_pow, hx]
      inv_mem' := fun {x} hx => by change x⁻¹ ^ _ = x⁻¹; rw [inv_pow, hx] }
  let algK' : Algebra (ZMod p) K' := RingHom.toAlgebra
    { toFun := fun c => ⟨algebraMap (ZMod p) L c, by
        change (algebraMap (ZMod p) L c) ^ (p ^ (m * n)) = _
        have hcp : ∀ r : ℕ, c ^ (p ^ r) = c := fun r => by
          induction r with
          | zero => simp
          | succ r ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
        rw [← map_pow, hcp]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  let _ : Algebra (ZMod p) K' := algK'
  have hcardK'_ex : ∃ inst : Fintype K', @Fintype.card K' inst = p ^ (m * n) := by
    let P : L[X] := X ^ (p ^ (m * n)) - X
    have hpm_gt1 : 1 < p ^ (m * n) := calc 1 < p := hp.out.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (m * n) := Nat.pow_le_pow_right hp.out.pos hmn
    have hP_deg : P.natDegree = p ^ (m * n) := by
      have hlt : (X : L[X]).natDegree < (X ^ (p ^ (m * n)) : L[X]).natDegree := by
        rw [natDegree_X, natDegree_X_pow]; exact hpm_gt1
      exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow _)
    have hP_ne : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hP_deg; exact (by omega : p ^ (m * n) ≠ 0) hP_deg.symm
    have hsep : Polynomial.Separable P := by
      unfold Polynomial.Separable; refine ⟨0, -1, ?_⟩
      dsimp only [P]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      have h0 : ((p ^ (m * n) : ℕ) : L) = 0 := by rw [CharP.cast_eq_zero_iff L p]; exact dvd_pow_self p (by omega)
      rw [h0, map_zero]; ring
    have hmem_iff : ∀ z : L, z ∈ K' ↔ z ∈ P.roots.toFinset := fun z => by
      rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot]
      change z ^ (p ^ (m * n)) = z ↔ eval z (X ^ (p ^ (m * n)) - X) = 0
      rw [eval_sub, eval_pow, eval_X, sub_eq_zero]
    let e : K' ≃ { z : L // z ∈ P.roots.toFinset } :=
      ⟨fun z => ⟨z.1, (hmem_iff z.1).mp z.2⟩, fun z => ⟨z.1, (hmem_iff z.1).mpr z.2⟩, fun _ => rfl, fun _ => rfl⟩
    let _ : Fintype K' := Fintype.ofEquiv _ e.symm
    refine ⟨inferInstance, ?_⟩
    rw [Fintype.card_congr e, Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← hP_deg, ← Polynomial.splits_iff_card_roots]
    exact IsAlgClosed.splits P
  let _ : Fintype K' := hcardK'_ex.choose
  have hcardK' : Fintype.card K' = p ^ (m * n) := hcardK'_ex.choose_spec
  let embKK' : K →+* K' :=
    { toFun := fun x => ⟨algebraMap K L x, by
        change (algebraMap K L x) ^ (p ^ (m * n)) = algebraMap K L x
        have hstep : ∀ r : ℕ, x ^ (p ^ (m * r)) = x := fun r => by
          induction r with
          | zero => simp
          | succ r ih =>
            rw [Nat.mul_succ, pow_add, pow_mul, ih, ← hcardK, FiniteField.pow_card]
        rw [← map_pow, hstep n]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  have hemb_zmod : ∀ c : ZMod p, embKK' (algebraMap (ZMod p) K c) = algebraMap (ZMod p) K' c := fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply (ZMod p) K L c).symm
  let mapKK' := castWeierstrassMap (hemb_zmod a) (hemb_zmod b)
    (shortWeierstrassPointMap embKK' (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b))
  have hmap_frob : ∀ P, mapKK' (frobPtK K P) = frobPtK K' (mapKK' P) := fun P => by
    cases P with
    | zero => change mapKK' (frobPtK K 0) = frobPtK K' (mapKK' 0); rw [map_zero, map_zero, map_zero]
    | some x y hns =>
      have hns1 : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Nonsingular (x ^ p) (y ^ p) := by
        have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p K) (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) x y).mpr hns
        rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
      have hns2 : (shortWeierstrass (algebraMap (ZMod p) K' a) (algebraMap (ZMod p) K' b)).toAffine.Nonsingular (embKK' x) (embKK' y) := by
        have h := (shortWeierstrass_nonsingular_map_iff embKK' (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) x y).mpr hns
        rwa [hemb_zmod a, hemb_zmod b] at h
      have hns3 : (shortWeierstrass (algebraMap (ZMod p) K' a) (algebraMap (ZMod p) K' b)).toAffine.Nonsingular ((embKK' x) ^ p) ((embKK' y) ^ p) := by
        have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p K') (algebraMap (ZMod p) K' a) (algebraMap (ZMod p) K' b) (embKK' x) (embKK' y)).mpr hns2
        rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
      have hns3' : (shortWeierstrass (algebraMap (ZMod p) K' a) (algebraMap (ZMod p) K' b)).toAffine.Nonsingular (embKK' (x ^ p)) (embKK' (y ^ p)) := by
        rwa [map_pow, map_pow]
      rw [frobPtK_some K hns hns1,
        castWeierstrassMap_some (hemb_zmod a) (hemb_zmod b) _ _ _ _ _ hns3' rfl,
        castWeierstrassMap_some (hemb_zmod a) (hemb_zmod b) _ _ _ _ _ hns2 rfl,
        frobPtK_some K' hns2 hns3]
      simp only [map_pow]
  have hmap_iter : ∀ i P, mapKK' (((frobPtK K)^[i]) P) = ((frobPtK K')^[i]) (mapKK' P) := fun i P => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hmap_frob, ih]
  let R' := mapKK' R₀
  have hfix_mr : ∀ r : ℕ, ((frobPtK K)^[m * r]) R₀ = R₀ := fun r => by
    induction r with
    | zero => rfl
    | succ r ihr => rw [Nat.mul_succ, Function.iterate_add_apply, frobPtK_iter_card K hcardK, ihr]
  have hTr_mn : tracePtK (a := a) (b := b) K' (m * n) (-R') = 0 := by
    rw [map_neg, neg_eq_zero]
    have hblocks : ∀ r : ℕ, ∑ i ∈ Finset.range (m * r), ((frobPtK K')^[i]) R' =
        r • ∑ t ∈ Finset.range m, ((frobPtK K')^[t]) R' := fun r => by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
        congr 1; refine Finset.sum_congr rfl fun t _ => ?_
        rw [← hmap_iter (m * r + t) R₀, ← hmap_iter t R₀]
        congr 1
        rw [add_comm, Function.iterate_add_apply, hfix_mr r]
    change ∑ i ∈ Finset.range (m * n), ((frobPtK K')^[i]) R' = 0
    rw [hblocks n]
    have htm : ∑ t ∈ Finset.range m, ((frobPtK K')^[t]) R' = mapKK' (tracePtK K m R₀) := by
      dsimp only [tracePtK, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [map_sum]; refine Finset.sum_congr rfl fun t _ => (hmap_iter t R₀).symm
    rw [htm, ← shortWeierstrassPointMap_tracePtBase K hcardK hm R₀, ← map_nsmul, ← map_nsmul]
    have hcard_nsmul : n • tracePtBase (a := a) (b := b) K m R₀ = 0 := card_nsmul_eq_zero
    rw [hcard_nsmul, map_zero, map_zero]
  have hexact := (lang_exact_sequence_all_smooth_all_m hp5 hmn hΔ K' hcardK').2.1
  have hmem : -R' ∈ (langPtK (a := a) (b := b) K').range := by rw [hexact, AddMonoidHom.mem_ker]; exact hTr_mn
  rcases hmem with ⟨Q', hQ'⟩
  let subK' : K' →+* L := K'.subtype
  have hsub_zmod : ∀ c : ZMod p, subK' (algebraMap (ZMod p) K' c) = algebraMap (ZMod p) L c := fun _ => rfl
  let mapK'L := castWeierstrassMap (hsub_zmod a) (hsub_zmod b)
    (shortWeierstrassPointMap subK' (algebraMap (ZMod p) K' a) (algebraMap (ZMod p) K' b))
  refine ⟨mapK'L Q', ?_⟩
  have hK'L_frob : ∀ P, mapK'L (frobPtK K' P) = frobPtK L (mapK'L P) := fun P => by
    cases P with
    | zero => change mapK'L (frobPtK K' 0) = frobPtK L (mapK'L 0); rw [map_zero, map_zero, map_zero]
    | some x y hns =>
      have hns1 : (shortWeierstrass (algebraMap (ZMod p) K' a) (algebraMap (ZMod p) K' b)).toAffine.Nonsingular (x ^ p) (y ^ p) := by
        have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p K') (algebraMap (ZMod p) K' a) (algebraMap (ZMod p) K' b) x y).mpr hns
        rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
      have hns2 : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular (subK' x) (subK' y) :=
        (shortWeierstrass_nonsingular_map_iff subK' (algebraMap (ZMod p) K' a) (algebraMap (ZMod p) K' b) x y).mpr hns
      have hns3 : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular ((subK' x) ^ p) ((subK' y) ^ p) := by
        have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p L) (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b) (subK' x) (subK' y)).mpr hns2
        rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
      have hns3' : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular (subK' (x ^ p)) (subK' (y ^ p)) := by
        rwa [map_pow, map_pow]
      rw [frobPtK_some K' hns hns1,
        castWeierstrassMap_some (hsub_zmod a) (hsub_zmod b) _ _ _ _ _ hns3' rfl,
        castWeierstrassMap_some (hsub_zmod a) (hsub_zmod b) _ _ _ _ _ hns2 rfl,
        frobPtK_some L hns2 hns3]
      simp only [map_pow]
  have hcomp_eq : mapK'L R' =
      castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
        (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
        (shortWeierstrassPointMap (algebraMap K L) (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)) R₀ := by
    cases R₀ with
    | zero =>
      change mapK'L (mapKK' 0) = castWeierstrassMap _ _ _ 0
      rw [map_zero, map_zero, map_zero]
    | some x y hns =>
      have hns2 : (shortWeierstrass (algebraMap (ZMod p) K' a) (algebraMap (ZMod p) K' b)).toAffine.Nonsingular (embKK' x) (embKK' y) := by
        have h := (shortWeierstrass_nonsingular_map_iff embKK' (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) x y).mpr hns
        rwa [hemb_zmod a, hemb_zmod b] at h
      have hnsL : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
          (algebraMap K L x) (algebraMap K L y) := by
        have h := (shortWeierstrass_nonsingular_map_iff (algebraMap K L) (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) x y).mpr hns
        rwa [(IsScalarTower.algebraMap_apply (ZMod p) K L a).symm,
          (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm] at h
      have hR' : R' = WeierstrassCurve.Affine.Point.some (embKK' x) (embKK' y) hns2 :=
        castWeierstrassMap_some (hemb_zmod a) (hemb_zmod b) _ _ _ _ _ hns2 rfl
      rw [hR', castWeierstrassMap_some (hsub_zmod a) (hsub_zmod b) _ _ _ _ _ hnsL rfl]
      symm; exact castWeierstrassMap_some (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
        (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm _ _ _ _ _ hnsL rfl
  change frobPtK L (mapK'L Q') - mapK'L Q' = _
  rw [← hK'L_frob, ← map_sub]
  change mapK'L (langPtK K' Q') = _
  rw [hQ', map_neg, hcomp_eq]

end Section5LangEulerProductAndFence1


/-!
## Section 6. Unconditional Stage 2 — Multi-Pole Bombieri–Stepanov Engine, Universal Laurent Embeddings, and Artin–Schreier Valuation
-/

section Section6MultiPoleEngine

open scoped Classical

lemma finset_sum_pow_char_pow {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [CharP A p]
    (k : ℕ) {α : Type*} (s : Finset α) (f : α → A) :
    (∑ x ∈ s, f x) ^ (p ^ k) = ∑ x ∈ s, (f x) ^ (p ^ k) := by
  have hQ0 : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
  induction s using Finset.induction with
  | empty => simp [zero_pow hQ0]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

/-- Abstract discrete valuation with 1-dimensional residue field on an `L`-algebra `R_L`
(supporting multi-pole Bombieri–Stepanov Frobenius linear independence via change of basis over `L`). -/
structure MultiPoleVal (L R_L : Type*) [Field L] [CommRing R_L] [Algebra L R_L] where
  val : R_L → WithTop ℤ
  val_zero : val 0 = ⊤
  val_one : val 1 = (0 : ℤ)
  val_eq_top_iff : ∀ x, val x = ⊤ ↔ x = 0
  val_add_ge : ∀ x y, min (val x) (val y) ≤ val (x + y)
  val_mul : ∀ x y, val (x * y) = val x + val y
  val_smul : ∀ {c : L}, c ≠ 0 → ∀ x, val (c • x) = val x
  val_cancel : ∀ x y (d : ℤ), val x = (d : ℤ) → val y = (d : ℤ) →
    ∃ c : L, (d : ℤ) < val (x - c • y)

namespace MultiPoleVal

variable {L R_L : Type*} [Field L] [CommRing R_L] [Algebra L R_L] (V : MultiPoleVal L R_L)

lemma nontrivial (V : MultiPoleVal L R_L) : Nontrivial R_L :=
  ⟨⟨1, 0, fun h => by
    have h1 := V.val_one
    rw [h, V.val_zero] at h1
    exact WithTop.top_ne_coe h1⟩⟩

lemma val_ne_top_of_ne_zero {x : R_L} (hx : x ≠ 0) : V.val x ≠ ⊤ :=
  fun h => hx ((V.val_eq_top_iff x).mp h)

noncomputable def intVal (x : R_L) : ℤ := (V.val x).untopD 0

lemma val_eq_intVal {x : R_L} (hx : x ≠ 0) : V.val x = (V.intVal x : ℤ) := by
  have hnt := V.val_ne_top_of_ne_zero hx
  cases h : V.val x with
  | top => exact absurd h hnt
  | coe d => simp [intVal, h]

lemma val_neg (x : R_L) : V.val (-x) = V.val x := by
  have h : -x = (-1 : L) • x := by rw [neg_one_smul]
  rw [h, V.val_smul (neg_ne_zero.mpr one_ne_zero)]

lemma val_pow_coe {x : R_L} {d : ℤ} (hx : V.val x = (d : ℤ)) :
    ∀ n : ℕ, V.val (x ^ n) = (((n : ℤ) * d : ℤ) : WithTop ℤ)
  | 0 => by simp [V.val_one]
  | n + 1 => by
    rw [pow_succ, V.val_mul, val_pow_coe hx n, hx, ← WithTop.coe_add]
    congr 1; push_cast; ring

lemma val_add_eq_left_of_lt {x y : R_L} (h : V.val x < V.val y) :
    V.val (x + y) = V.val x := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have h1 : min (V.val (x + y)) (V.val (-y)) ≤ V.val ((x + y) + (-y)) := V.val_add_ge _ _
    rw [add_neg_cancel_right, V.val_neg] at h1
    have hlt : V.val x < min (V.val (x + y)) (V.val y) := lt_min hgt h
    exact not_le_of_gt hlt h1
  · exact (min_eq_left h.le).symm ▸ V.val_add_ge x y

lemma sum_ne_zero_of_unique_min_val {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → R_L) {i₀ : ι} (hi₀ : i₀ ∈ s) (hfi₀ : f i₀ ≠ 0)
    (hmin : ∀ i ∈ s, i ≠ i₀ → V.val (f i₀) < V.val (f i)) :
    ∑ i ∈ s, f i ≠ 0 := by
  rw [← Finset.add_sum_erase s f hi₀]
  have hlt : V.val (f i₀) < V.val (∑ i ∈ s.erase i₀, f i) := by
    have hsub : ∀ t : Finset ι, (∀ i ∈ t, V.val (f i₀) < V.val (f i)) →
        V.val (f i₀) < V.val (∑ i ∈ t, f i) := fun t ht => by
      induction t using Finset.induction with
      | empty =>
        rw [Finset.sum_empty, V.val_zero, V.val_eq_intVal hfi₀]
        exact WithTop.coe_lt_top _
      | insert a u hau ih =>
        rw [Finset.sum_insert hau]
        exact (lt_min (ht a (Finset.mem_insert_self a u))
          (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))).trans_le (V.val_add_ge _ _)
    exact hsub (s.erase i₀) fun i hi => hmin i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  have heq := V.val_add_eq_left_of_lt hlt
  intro h0
  rw [h0, V.val_zero] at heq
  exact hfi₀ ((V.val_eq_top_iff _).mp heq.symm)

/-- Automatic distinct-valuation basis of any `L`-subspace `W ⊆ R_L` whose nonzero elements
have valuations bounded inside `[A, B]`. -/
theorem exists_distinct_val_basis (W : Submodule L R_L) (A B : ℤ)
    (hbound : ∀ x : W, (x : R_L) ≠ 0 → (A : WithTop ℤ) ≤ V.val x.1 ∧ V.val x.1 ≤ (B : WithTop ℤ)) :
    let vals : Finset ℤ := (Finset.Icc A B).filter fun d => ∃ x : W, V.val x.1 = (d : ℤ)
    ∃ w : vals → W,
      (∀ d : vals, V.val (w d : R_L) = (d.1 : ℤ)) ∧
      LinearIndependent L w ∧
      Submodule.span L (Set.range w) = ⊤ := by
  intro vals
  have hex : ∀ d : vals, ∃ x : W, V.val x.1 = (d.1 : ℤ) := fun d => (Finset.mem_filter.mp d.2).2
  choose w hw using hex
  have hli : LinearIndependent L w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot; push Not at hnot
    obtain ⟨d_nz, hd_nz⟩ := hnot
    let T : Finset vals := Finset.univ.filter fun d => c d ≠ 0
    have hT_ne : T.Nonempty := ⟨d_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_nz⟩⟩
    obtain ⟨d₀, hd₀_T, hd₀_min⟩ := Finset.exists_min_image T (fun d => d.1) hT_ne
    have hsum0 : (∑ d ∈ T, c d • (w d : R_L)) = 0 := by
      have hval := congrArg W.subtype hc
      rw [map_sum, map_zero] at hval
      simp only [Submodule.coe_subtype, SetLike.val_smul] at hval
      rw [← hval]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd_not => ?_
      have hc0 : c d = 0 := by by_contra hne; exact hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hc0, zero_smul]
    have hd₀_ne : c d₀ • (w d₀ : R_L) ≠ 0 := by
      intro h0
      have hd := V.val_smul (Finset.mem_filter.mp hd₀_T).2 (w d₀ : R_L)
      rw [h0, V.val_zero, hw d₀] at hd
      exact WithTop.top_ne_coe hd
    exact V.sum_ne_zero_of_unique_min_val T (fun d => c d • (w d : R_L)) hd₀_T hd₀_ne
      (fun d hd hne => by
        rw [V.val_smul (Finset.mem_filter.mp hd).2, V.val_smul (Finset.mem_filter.mp hd₀_T).2, hw d, hw d₀]
        have hle := hd₀_min d hd
        have hval_ne : d₀.1 ≠ d.1 := fun e => hne (Subtype.ext e.symm)
        exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hle hval_ne)) hsum0
  have hspan : Submodule.span L (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    have hind : ∀ k : ℕ, ∀ x : W, ((x : R_L) ≠ 0 → (B - V.intVal x.1).toNat ≤ k) →
        x ∈ Submodule.span L (Set.range w) := fun k => by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x hx
        by_cases hx0 : (x : R_L) = 0
        · rw [show x = 0 from Subtype.ext hx0]; exact Submodule.zero_mem _
        · have hvx : V.val x.1 = (V.intVal x.1 : ℤ) := V.val_eq_intVal hx0
          obtain ⟨hA, hB⟩ := hbound x hx0
          rw [hvx] at hA hB
          have hA' : A ≤ V.intVal x.1 := WithTop.coe_le_coe.mp hA
          have hB' : V.intVal x.1 ≤ B := WithTop.coe_le_coe.mp hB
          have hmem : V.intVal x.1 ∈ vals :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hA', hB'⟩, ⟨x, hvx⟩⟩
          let d_sub : vals := ⟨V.intVal x.1, hmem⟩
          obtain ⟨c, hc_gt⟩ := V.val_cancel x.1 (w d_sub).1 (V.intVal x.1) hvx (hw d_sub)
          let y : W := x - c • w d_sub
          have hy_mem : y ∈ Submodule.span L (Set.range w) := by
            by_cases hy0 : (y : R_L) = 0
            · rw [show y = 0 from Subtype.ext hy0]; exact Submodule.zero_mem _
            · have hvy : V.val y.1 = (V.intVal y.1 : ℤ) := V.val_eq_intVal hy0
              have hgt : V.intVal x.1 < V.intVal y.1 := by
                have hc' : ((V.intVal x.1 : ℤ) : WithTop ℤ) < V.val y.1 := hc_gt
                rw [hvy] at hc'; exact WithTop.coe_lt_coe.mp hc'
              have hBy' : V.intVal y.1 ≤ B := WithTop.coe_le_coe.mp (hvy ▸ (hbound y hy0).2)
              have hlt_k : (B - V.intVal y.1).toNat < k := by
                have hxk := hx hx0; omega
              exact ih (B - V.intVal y.1).toNat hlt_k y (fun _ => le_rfl)
          have hx_eq : x = y + c • w d_sub := by dsimp only [y]; abel
          rw [hx_eq]
          exact Submodule.add_mem _ hy_mem
            (Submodule.smul_mem _ c (Submodule.subset_span ⟨d_sub, rfl⟩))
    intro x _
    by_cases hx0 : (x : R_L) = 0
    · rw [show x = 0 from Subtype.ext hx0]; exact Submodule.zero_mem _
    · exact hind (B - V.intVal x.1).toNat x (fun _ => le_rfl)
  exact ⟨w, hw, hli, hspan⟩

/-- Multi-pole Bombieri Frobenius linear independence for a distinct-valuation family with
valuations in `[A, B]` of width `B - A < Q`. -/
theorem frob_linIndep_distinct_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ℕ} {A B : ℤ} (hwidth : B - A < (Q : ℤ))
    (w : ι → R_L) (d : ι → ℤ) (hw : ∀ i, V.val (w i) = (d i : ℤ))
    (hd_inj : Function.Injective d) (hd_rng : ∀ i, A ≤ d i ∧ d i ≤ B)
    (g : ι → R_L) (hsum : ∑ i : ι, w i * (g i) ^ Q = 0) :
    ∀ i : ι, g i = 0 := by
  by_contra hnot; push Not at hnot
  obtain ⟨i_nz, hi_nz⟩ := hnot
  have hQ_pos : 0 < Q := by have := hd_rng i_nz; omega
  let T : Finset ι := Finset.univ.filter fun i => g i ≠ 0
  have hT_ne : T.Nonempty := ⟨i_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_nz⟩⟩
  let wval : ι → ℤ := fun i => d i + (Q : ℤ) * V.intVal (g i)
  have hterm_val : ∀ i ∈ T, V.val (w i * (g i) ^ Q) = (wval i : ℤ) := fun i hi => by
    have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
    rw [V.val_mul, hw i, V.val_pow_coe (V.val_eq_intVal hgi) Q, ← WithTop.coe_add]
  have hwval_inj : Set.InjOn wval (T : Set ι) := by
    intro i _ j _ hij
    dsimp only [wval] at hij
    have h1 := hd_rng i; have h2 := hd_rng j
    have hdiff : d i - d j = (Q : ℤ) * (V.intVal (g j) - V.intVal (g i)) := by linarith
    have hq0 : V.intVal (g j) - V.intVal (g i) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (Q : ℤ) * (V.intVal (g j) - V.intVal (g i)) ≤ -(Q : ℤ) := by nlinarith
        linarith
      · have : (Q : ℤ) ≤ (Q : ℤ) * (V.intVal (g j) - V.intVal (g i)) := by nlinarith
        linarith
    have hdi : d i = d j := by rw [hq0, mul_zero] at hdiff; linarith
    exact hd_inj hdi
  obtain ⟨i₀, hi₀_T, hi₀_min⟩ := Finset.exists_min_image T wval hT_ne
  have hsumT : ∑ i ∈ T, w i * (g i) ^ Q = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi_not => ?_
    have hgi0 : g i = 0 := by by_contra hne; exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [hgi0, zero_pow hQ_pos.ne', mul_zero]
  have hti₀_ne : w i₀ * (g i₀) ^ Q ≠ 0 := by
    intro h0
    have h := hterm_val i₀ hi₀_T
    rw [h0, V.val_zero] at h
    exact WithTop.top_ne_coe h
  exact V.sum_ne_zero_of_unique_min_val T (fun i => w i * (g i) ^ Q) hi₀_T hti₀_ne
    (fun i hi hne => by
      rw [hterm_val i hi, hterm_val i₀ hi₀_T]
      have hle := hi₀_min i hi
      have hval_ne : wval i₀ ≠ wval i := fun e => hne (hwval_inj hi hi₀_T e.symm)
      exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hle hval_ne)) hsumT

/-- Frobenius linear independence transferred through ANY `L`-basis change over a perfect field `L`! -/
theorem frob_linIndep_changeOfBasis {p k : ℕ} [hp : Fact p.Prime] [CharP L p]
    (hperf : ∀ c : L, ∃ r : L, r ^ (p ^ k) = c)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ℤ} (hwidth : B - A < ((p ^ k : ℕ) : ℤ))
    (u : ι → R_L) (hu_li : LinearIndependent L u)
    (hbound : ∀ x ∈ Submodule.span L (Set.range u), x ≠ 0 →
      (A : WithTop ℤ) ≤ V.val x ∧ V.val x ≤ (B : WithTop ℤ))
    (g : ι → R_L) (hsum : ∑ i : ι, u i * (g i) ^ (p ^ k) = 0) :
    ∀ i : ι, g i = 0 := by
  have : Nontrivial R_L := MultiPoleVal.nontrivial V
  have hcharR : CharP R_L p := charP_of_injective_algebraMap (algebraMap L R_L).injective p
  set Q := p ^ k
  have hQ0 : Q ≠ 0 := pow_ne_zero k hp.out.ne_zero
  let W : Submodule L R_L := Submodule.span L (Set.range u)
  let bU : Module.Basis ι L W := Module.Basis.span hu_li
  have hbU_val : ∀ i : ι, (bU i : R_L) = u i := fun i => by
    dsimp only [bU]; rw [Module.Basis.span_apply]
  obtain ⟨w, hw_val, hw_li, hw_span⟩ := V.exists_distinct_val_basis W A B
    (fun x hx => hbound x.1 x.2 hx)
  let vals := (Finset.Icc A B).filter fun d => ∃ x : W, V.val x.1 = (d : ℤ)
  let bW : Module.Basis vals L W := Module.Basis.mk hw_li (by rw [hw_span])
  have hbW_val : ∀ r : vals, (bW r : R_L) = (w r : R_L) := fun r => by
    dsimp only [bW]; rw [Module.Basis.coe_mk]
  let M : ι → vals → L := fun i r => bW.repr (bU i) r
  let N : vals → ι → L := fun r j => bU.repr (bW r) j
  have hu_expand : ∀ i : ι, u i = ∑ r : vals, M i r • (w r : R_L) := fun i => by
    have h := bW.sum_repr (bU i)
    have hval := congrArg W.subtype h
    rw [map_sum] at hval
    simp only [Submodule.coe_subtype, SetLike.val_smul, hbU_val, hbW_val] at hval
    exact hval.symm
  have hMN : ∀ i j : ι, ∑ r : vals, M i r * N r j = if i = j then 1 else 0 := fun i j => by
    have h1 := congrArg (Finsupp.applyAddHom j) (congrArg bU.repr (bW.sum_repr (bU i)))
    rw [map_sum, map_sum, bU.repr_self] at h1
    simpa only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply] using h1
  choose c hc using fun i r => hperf (M i r)
  choose d hd using fun r j => hperf (N r j)
  have hcd : ∀ i j : ι, ∑ r : vals, c i r * d r j = if i = j then 1 else 0 := fun i j => by
    have hpow : (∑ r : vals, c i r * d r j) ^ Q = (if i = j then (1 : L) else 0) ^ Q := by
      rw [finset_sum_pow_char_pow k]
      have hterm : ∑ r : vals, (c i r * d r j) ^ Q = ∑ r : vals, M i r * N r j :=
        Finset.sum_congr rfl fun r _ => by rw [mul_pow, hc i r, hd r j]
      rw [hterm, hMN i j]
      split_ifs
      · simp
      · simp [zero_pow hQ0]
    have hsub : ((∑ r : vals, c i r * d r j) - (if i = j then (1 : L) else 0)) ^ Q = 0 := by
      rw [sub_pow_char_pow, hpow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  -- Rewrite `∑ i, u i * (g i) ^ Q = ∑ r, (w r) * (∑ i, c i r • g i) ^ Q = 0`!
  have hsum_w : ∑ r : vals, (w r : R_L) * (∑ i : ι, c i r • g i) ^ Q = 0 := by
    rw [← hsum]
    calc ∑ r : vals, (w r : R_L) * (∑ i : ι, c i r • g i) ^ Q
        = ∑ r : vals, (w r : R_L) * ∑ i : ι, (c i r • g i) ^ Q := by
            refine Finset.sum_congr rfl fun r _ => by rw [finset_sum_pow_char_pow k]
      _ = ∑ r : vals, ∑ i : ι, M i r • (w r : R_L) * (g i) ^ Q := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [_root_.smul_pow, hc i r, Algebra.smul_def, Algebra.smul_def]; ring
      _ = ∑ i : ι, (∑ r : vals, M i r • (w r : R_L)) * (g i) ^ Q := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i : ι, u i * (g i) ^ Q :=
            Finset.sum_congr rfl fun i _ => by rw [← hu_expand i]
  have hcg0 : ∀ r : vals, ∑ i : ι, c i r • g i = 0 :=
    V.frob_linIndep_distinct_val hwidth (fun r : vals => (w r : R_L)) (fun r : vals => r.1)
      hw_val (fun _ _ h => Subtype.ext h)
      (fun r => Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1)
      (fun r => ∑ i : ι, c i r • g i) hsum_w
  intro j
  calc g j = ∑ i : ι, (if i = j then (1 : L) else 0) • g i := by simp
    _ = ∑ i : ι, (∑ r : vals, c i r * d r j) • g i :=
          Finset.sum_congr rfl fun i _ => by rw [hcd i j]
    _ = ∑ r : vals, d r j • ∑ i : ι, c i r • g i := by
          simp_rw [Finset.sum_smul, Finset.smul_sum, mul_comm (c _ _), mul_smul]
          exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun r _ => by rw [hcg0 r, smul_zero]

end MultiPoleVal

/-- `[ADVANCE]` **ABSTRACT MULTI-POLE BOMBIERI–STEPANOV POINT-BOUND ENGINE:**
Handles arbitrary multi-pole covers over `K = 𝔽_{p^{2k}}` (even when NONE of the poles is
`K`-rational!) by passing to a perfect extension `L / K` for the valuation window & Frobenius
change-of-basis non-vanishing argument! -/
theorem multiPole_bombieri_point_bound
    {p k : ℕ} [hp : Fact p.Prime]
    {K L R R_L : Type*} [Field K] [Fintype K] [CharP K p]
    [Field L] [CharP L p] [Algebra K L]
    [CommRing R] [Algebra K R]
    [CommRing R_L] [Algebra K R_L] [Algebra L R_L] [IsScalarTower K L R_L]
    (hcard : Fintype.card K = (p ^ k) ^ 2)
    (hperf : ∀ c : L, ∃ r : L, r ^ (p ^ k) = c)
    (emb : R →ₐ[K] R_L) (hemb_inj : Function.Injective emb)
    (V : MultiPoleVal L R_L)
    (V₁ V₂ V₃ V₁₂ : Submodule K R)
    [Module.Finite K V₁] [Module.Finite K V₂] [Module.Finite K V₃]
    (hprod3 : ∀ x ∈ V₁, ∀ y ∈ V₂, x ^ (p ^ k) * y ∈ V₃)
    (hprod12 : ∀ x ∈ V₁, ∀ y ∈ V₂, x * y ^ (p ^ k) ∈ V₁₂)
    (hdim : Module.finrank K V₃ < Module.finrank K V₁ * Module.finrank K V₂)
    (A B : ℤ) (hwidth : B - A < ((p ^ k : ℕ) : ℤ))
    (hLI_L : ∀ (u : Fin (Module.finrank K V₁) → V₁),
      LinearIndependent K u → LinearIndependent L (fun i => emb (u i).1))
    (hwin : ∀ x ∈ Submodule.span L (emb '' (V₁ : Set R)), x ≠ 0 →
      (A : WithTop ℤ) ≤ V.val x ∧ V.val x ≤ (B : WithTop ℤ))
    (S : Finset (R →ₐ[K] K)) (Dzero : ℕ)
    (hbezout : ∀ W ∈ V₁₂, W ≠ 0 → (S.filter fun P => P W = 0).card ≤ Dzero) :
    (∃ W ∈ V₁₂, W ≠ 0 ∧ ∀ P ∈ S, P W = 0) ∧ S.card ≤ Dzero := by
  set Q := p ^ k
  have hQ0 : Q ≠ 0 := pow_ne_zero k hp.out.ne_zero
  have : Nontrivial R_L := MultiPoleVal.nontrivial V
  have : Nontrivial R := ⟨⟨1, 0, fun h => by
    have h1 := congrArg emb h; rw [map_one, map_zero] at h1; exact one_ne_zero h1⟩⟩
  have hcharR : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  let b₁ : Module.Basis (Fin (Module.finrank K V₁)) K V₁ := Module.finBasis K V₁
  let b₂ : Module.Basis (Fin (Module.finrank K V₂)) K V₂ := Module.finBasis K V₂
  let Φ : (Fin (Module.finrank K V₁) × Fin (Module.finrank K V₂) → K) →ₗ[K] V₃ :=
    { toFun := fun a =>
        ∑ ij : Fin (Module.finrank K V₁) × Fin (Module.finrank K V₂),
          a ij • ⟨(b₁ ij.1 : R) ^ Q * (b₂ ij.2 : R), hprod3 _ (b₁ ij.1).2 _ (b₂ ij.2).2⟩
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hrank_lt : Module.finrank K V₃ <
      Module.finrank K (Fin (Module.finrank K V₁) × Fin (Module.finrank K V₂) → K) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]
    exact hdim
  have hker : ∃ a, a ≠ 0 ∧ Φ a = 0 := by
    by_contra h; push Not at h
    have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp (by
      rw [Submodule.eq_bot_iff]; intro a ha; by_contra ha0; exact h a ha0 ha)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨a, ha_ne0, hΦa⟩ := hker
  have ha_sum0 : ∑ i, ∑ j, a (i, j) • ((b₁ i : R) ^ Q * (b₂ j : R)) = 0 := by
    have hval := congrArg V₃.subtype hΦa
    rw [map_zero] at hval
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at hval
    rw [map_sum] at hval
    simp only [Submodule.coe_subtype, SetLike.val_smul] at hval
    rwa [Fintype.sum_prod_type] at hval
  let g : Fin (Module.finrank K V₁) → R := fun i => ∑ j, a (i, j) • (b₂ j : R)
  let W : R := ∑ i, (b₁ i : R) * (g i) ^ Q
  have hW_expand : W = ∑ i, ∑ j, (a (i, j) ^ Q) • ((b₁ i : R) * (b₂ j : R) ^ Q) := by
    dsimp only [W, g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finset_sum_pow_char_pow k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.smul_pow, Algebra.smul_def, Algebra.smul_def]; ring
  have hW_mem : W ∈ V₁₂ := by
    rw [hW_expand]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (hprod12 _ (b₁ i).2 _ (b₂ j).2)
  have hW_van : ∀ P ∈ S, P W = 0 := fun P _ => by
    rw [hW_expand, map_sum]
    have hterm : ∑ i, P (∑ j, (a (i, j) ^ Q) • ((b₁ i : R) * (b₂ j : R) ^ Q)) =
        (P (∑ i, ∑ j, a (i, j) • ((b₁ i : R) ^ Q * (b₂ j : R)))) ^ Q := by
      rw [map_sum, finset_sum_pow_char_pow k]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum, finset_sum_pow_char_pow k]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_smul, map_mul, map_pow, smul_eq_mul, mul_pow, ← pow_mul]
      have hcard_pow : P (b₁ i : R) ^ (Q * Q) = P (b₁ i : R) := by
        rw [← sq, ← hcard, FiniteField.pow_card]
      rw [hcard_pow]
    rw [hterm, ha_sum0, map_zero, zero_pow hQ0]
  have hW_ne0 : W ≠ 0 := by
    intro hW0
    have hemb0 : ∑ i, emb (b₁ i : R) * (emb (g i)) ^ Q = 0 := by
      have h := congrArg emb hW0
      rw [map_zero] at h
      dsimp only [W] at h
      rw [map_sum] at h
      simpa only [map_mul, map_pow] using h
    have hspan_sub : Submodule.span L (Set.range (fun i => emb (b₁ i : R))) ≤
        Submodule.span L (emb '' (V₁ : Set R)) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨(b₁ i : R), (b₁ i).2, rfl⟩
    have hg0_emb := V.frob_linIndep_changeOfBasis hperf hwidth
      (fun i => emb (b₁ i : R)) (hLI_L b₁ b₁.linearIndependent)
      (fun x hx hx0 => hwin x (hspan_sub hx) hx0)
      (fun i => emb (g i)) hemb0
    apply ha_ne0
    funext ⟨i, j⟩
    have hgi0 : g i = 0 := hemb_inj ((hg0_emb i).trans (map_zero emb).symm)
    have hgi_sub : ∑ j', a (i, j') • b₂ j' = 0 := by
      apply Subtype.ext
      change V₂.subtype (∑ j', a (i, j') • b₂ j') = 0
      rw [map_sum]
      exact hgi0
    exact (Fintype.linearIndependent_iff.mp b₂.linearIndependent (fun j' => a (i, j')) hgi_sub) j
  have hcard_le : S.card ≤ Dzero := by
    have hfilt : S.filter (fun P => P W = 0) = S := Finset.filter_true_of_mem hW_van
    rw [← hfilt]
    exact hbezout W hW_mem hW_ne0
  exact ⟨⟨W, hW_mem, hW_ne0, hW_van⟩, hcard_le⟩


/-! ### 6B-1. Universal Elliptic Laurent Series `(xO, yO) ∈ E(K((u)))` & Exact Order Lemmas -/

/-! ### 1. Universal Elliptic Laurent Series `(xO, yO) ∈ E(K((u)))` -/

/-- Strong recursion defining `u_n` of `U(T) ∈ K[[T]]` solving
`U + 2 U^2 + U^3 + a T^2 + a T^2 U + b T^3 = 0` with `u_0 = u_1 = 0`. -/
def ellUCoeff {K : Type*} [CommRing K] (a b : K) : ℕ → K :=
  WellFounded.fix Nat.lt_wfRel.wf fun m ih =>
    match m with
    | 0 => 0
    | 1 => 0
    | k + 2 =>
      let s2 := (Finset.HasAntidiagonal.antidiagonal (k + 2)).filter
        (fun p => p.1 < k + 2 ∧ p.2 < k + 2)
      let c2 : K := ∑ p ∈ s2.attach,
        ih p.1.1 (Finset.mem_filter.mp p.2).2.1 * ih p.1.2 (Finset.mem_filter.mp p.2).2.2
      let c3 : K := ∑ p ∈ s2.attach,
        ih p.1.1 (Finset.mem_filter.mp p.2).2.1 *
          ∑ q ∈ ((Finset.HasAntidiagonal.antidiagonal p.1.2).filter
              (fun q => q.1 < k + 2 ∧ q.2 < k + 2)).attach,
            ih q.1.1 (Finset.mem_filter.mp q.2).2.1 * ih q.1.2 (Finset.mem_filter.mp q.2).2.2
      let tot : K := 2 * c2 + c3 + (if k = 0 then a else 0) + a * ih k (show k < k + 2 by omega) + (if k = 1 then b else 0);
      -tot

lemma ellUCoeff_zero {K : Type*} [CommRing K] (a b : K) : ellUCoeff a b 0 = 0 := by
  unfold ellUCoeff; rw [WellFounded.fix_eq]

lemma ellUCoeff_one {K : Type*} [CommRing K] (a b : K) : ellUCoeff a b 1 = 0 := by
  unfold ellUCoeff; rw [WellFounded.fix_eq]

lemma ellUCoeff_succ_succ {K : Type*} [CommRing K] (a b : K) (k : ℕ) :
    ellUCoeff a b (k + 2) =
      -(2 * (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k + 2)).filter
            (fun p => p.1 < k + 2 ∧ p.2 < k + 2),
          ellUCoeff a b p.1 * ellUCoeff a b p.2) +
        (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k + 2)).filter
            (fun p => p.1 < k + 2 ∧ p.2 < k + 2),
          ellUCoeff a b p.1 *
            ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal p.2).filter
                (fun q => q.1 < k + 2 ∧ q.2 < k + 2),
              ellUCoeff a b q.1 * ellUCoeff a b q.2) +
        (if k = 0 then a else 0) + a * ellUCoeff a b k + (if k = 1 then b else 0)) := by
  conv_lhs => unfold ellUCoeff; rw [WellFounded.fix_eq]
  dsimp only
  congr 1; congr 1; congr 1; congr 1; congr 1
  · congr 1
    rw [← Finset.sum_attach (s := (Finset.HasAntidiagonal.antidiagonal (k + 2)).filter
      (fun p => p.1 < k + 2 ∧ p.2 < k + 2))]
    rfl
  · rw [← Finset.sum_attach (s := (Finset.HasAntidiagonal.antidiagonal (k + 2)).filter
      (fun p => p.1 < k + 2 ∧ p.2 < k + 2))]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [← Finset.sum_attach (s := (Finset.HasAntidiagonal.antidiagonal p.1.2).filter
      (fun q => q.1 < k + 2 ∧ q.2 < k + 2))]
    rfl

lemma ellUCoeff_map {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K') (a b : K) :
    ∀ n : ℕ, ellUCoeff (φ a) (φ b) n = φ (ellUCoeff a b n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [ellUCoeff_zero, ellUCoeff_zero, map_zero]
    | 1 => rw [ellUCoeff_one, ellUCoeff_one, map_zero]
    | n + 2 =>
      rw [ellUCoeff_succ_succ, ellUCoeff_succ_succ]
      simp only [map_neg, map_add, map_mul, map_ofNat, map_sum]
      congr 1
      have h2 : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter
            (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
          ellUCoeff (φ a) (φ b) p.1 * ellUCoeff (φ a) (φ b) p.2 =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter
            (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
            φ (ellUCoeff a b p.1) * φ (ellUCoeff a b p.2) :=
        Finset.sum_congr rfl fun p hp => by
          have hlt := (Finset.mem_filter.mp hp).2
          rw [ih p.1 hlt.1, ih p.2 hlt.2]
      have h3 : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter
            (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
          ellUCoeff (φ a) (φ b) p.1 *
            ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal p.2).filter
              (fun q => q.1 < n + 2 ∧ q.2 < n + 2),
              ellUCoeff (φ a) (φ b) q.1 * ellUCoeff (φ a) (φ b) q.2 =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter
            (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
            φ (ellUCoeff a b p.1) *
              ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal p.2).filter
                (fun q => q.1 < n + 2 ∧ q.2 < n + 2),
                φ (ellUCoeff a b q.1) * φ (ellUCoeff a b q.2) :=
        Finset.sum_congr rfl fun p hp => by
          have hlt := (Finset.mem_filter.mp hp).2
          rw [ih p.1 hlt.1]
          congr 1
          exact Finset.sum_congr rfl fun q hq => by
            have hqlt := (Finset.mem_filter.mp hq).2
            rw [ih q.1 hqlt.1, ih q.2 hqlt.2]
      rw [h2, h3, ih n (by omega)]
      have hif1 : (if n = 0 then φ a else 0) = φ (if n = 0 then a else 0) := by split_ifs <;> simp
      have hif2 : (if n = 1 then φ b else 0) = φ (if n = 1 then b else 0) := by split_ifs <;> simp
      rw [hif1, hif2]

noncomputable def ellU {K : Type*} [CommRing K] (a b : K) : PowerSeries K :=
  PowerSeries.mk (ellUCoeff a b)

noncomputable def ellW {K : Type*} [CommRing K] (a b : K) : PowerSeries K :=
  1 + ellU a b

lemma ellW_coeff_zero {K : Type*} [CommRing K] (a b : K) :
    PowerSeries.coeff 0 (ellW a b) = 1 := by
  simp [ellW, ellU, ellUCoeff_zero]

lemma ellW_eq {K : Type*} [CommRing K] (a b : K) :
    (ellW a b) ^ 3 - (ellW a b) ^ 2 + PowerSeries.C a * PowerSeries.X ^ 2 * ellW a b +
      PowerSeries.C b * PowerSeries.X ^ 3 = 0 := by
  have hU : ellU a b + 2 * (ellU a b) ^ 2 + (ellU a b) ^ 3 +
      PowerSeries.C a * PowerSeries.X ^ 2 + PowerSeries.C a * PowerSeries.X ^ 2 * ellU a b +
      PowerSeries.C b * PowerSeries.X ^ 3 = 0 := by
    ext n
    simp only [map_add, map_zero]
    have hcoeff_U : ∀ k, PowerSeries.coeff k (ellU a b) = ellUCoeff a b k := fun k => by
      simp [ellU]
    have hcoeff_U2 : ∀ k, PowerSeries.coeff k ((ellU a b) ^ 2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ellUCoeff a b p.1 * ellUCoeff a b p.2 := fun k => by
      rw [sq, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun p _ => by rw [hcoeff_U, hcoeff_U]
    have hcoeff_U3 : ∀ k, PowerSeries.coeff k ((ellU a b) ^ 3) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ellUCoeff a b p.1 *
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ellUCoeff a b q.1 * ellUCoeff a b q.2 := fun k => by
      rw [pow_succ', PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun p _ => by rw [hcoeff_U, hcoeff_U2]
    have hcoeff_X2 : ∀ k, PowerSeries.coeff k (PowerSeries.C a * PowerSeries.X ^ 2) =
        if k = 2 then a else 0 := fun k => by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> simp
    have hcoeff_X3 : ∀ k, PowerSeries.coeff k (PowerSeries.C b * PowerSeries.X ^ 3) =
        if k = 3 then b else 0 := fun k => by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> simp
    have hcoeff_X2U : ∀ k, PowerSeries.coeff k (PowerSeries.C a * PowerSeries.X ^ 2 * ellU a b) =
        if 2 ≤ k then a * ellUCoeff a b (k - 2) else 0 := fun k => by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
      split_ifs with hk
      · rw [Finset.sum_eq_single (2, k - 2)]
        · rw [PowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul, hcoeff_U]
        · intro p hp hne
          rw [PowerSeries.coeff_X_pow]
          have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hp1 : p.1 ≠ 2 := fun h => hne (Prod.ext h (by omega))
          rw [ite_eq_right hp1, zero_mul]
        · intro hnot
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
      · rw [Finset.sum_eq_zero]
        · rw [mul_zero]
        · intro p hp
          have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), zero_mul]
    have h2mul : PowerSeries.coeff n (2 * (ellU a b) ^ 2) = 2 * PowerSeries.coeff n ((ellU a b) ^ 2) := by
      have h : (2 : PowerSeries K) * (ellU a b) ^ 2 = (ellU a b) ^ 2 + (ellU a b) ^ 2 := two_mul _
      rw [h, map_add, two_mul]
    rw [hcoeff_U, h2mul, hcoeff_U2, hcoeff_U3, hcoeff_X2, hcoeff_X2U, hcoeff_X3]
    match n with
    | 0 =>
      have h0 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 0, ellUCoeff a b p.1 * ellUCoeff a b p.2 = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hsum : p.1 + p.2 = 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hp1 : p.1 = 0 := by omega
          rw [hp1, ellUCoeff_zero, zero_mul]
      have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 0, ellUCoeff a b p.1 *
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ellUCoeff a b q.1 * ellUCoeff a b q.2 = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hsum : p.1 + p.2 = 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hp1 : p.1 = 0 := by omega
          rw [hp1, ellUCoeff_zero, zero_mul]
      rw [h0, h1, ellUCoeff_zero]; simp
    | 1 =>
      have h0 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 1, ellUCoeff a b p.1 * ellUCoeff a b p.2 = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hsum : p.1 + p.2 = 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have : p.1 = 0 ∨ p.1 = 1 := by omega
          rcases this with h | h
          · rw [h, ellUCoeff_zero, zero_mul]
          · rw [h, ellUCoeff_one, zero_mul]
      have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 1, ellUCoeff a b p.1 *
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ellUCoeff a b q.1 * ellUCoeff a b q.2 = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hsum : p.1 + p.2 = 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have : p.1 = 0 ∨ p.1 = 1 := by omega
          rcases this with h | h
          · rw [h, ellUCoeff_zero, zero_mul]
          · rw [h, ellUCoeff_one, zero_mul]
      rw [h0, h1, ellUCoeff_one]; simp
    | n + 2 =>
      have hfilt2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), ellUCoeff a b p.1 * ellUCoeff a b p.2 =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
            ellUCoeff a b p.1 * ellUCoeff a b p.2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
        have hsum : p.1 + p.2 = n + 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hor : n + 2 ≤ p.1 ∨ n + 2 ≤ p.2 := by
          by_contra h; push Not at h; exact hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
        rcases hor with h1 | h2
        · have : p.2 = 0 := by omega
          rw [this, ellUCoeff_zero, mul_zero]
        · have : p.1 = 0 := by omega
          rw [this, ellUCoeff_zero, zero_mul]
      have hfilt3 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), ellUCoeff a b p.1 *
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ellUCoeff a b q.1 * ellUCoeff a b q.2 =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
            ellUCoeff a b p.1 *
              ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal p.2).filter (fun q => q.1 < n + 2 ∧ q.2 < n + 2),
                ellUCoeff a b q.1 * ellUCoeff a b q.2 := by
        calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), ellUCoeff a b p.1 *
              ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ellUCoeff a b q.1 * ellUCoeff a b q.2
            = ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
                ellUCoeff a b p.1 *
                  ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ellUCoeff a b q.1 * ellUCoeff a b q.2 := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
              have hsum : p.1 + p.2 = n + 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
              have hor : n + 2 ≤ p.1 ∨ n + 2 ≤ p.2 := by
                by_contra h; push Not at h; exact hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
              rcases hor with h1 | h2
              · have hp2 : p.2 = 0 := by omega
                rw [hp2]
                have hq0 : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal 0, ellUCoeff a b q.1 * ellUCoeff a b q.2 = 0 :=
                  Finset.sum_eq_zero fun q hq => by
                    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
                    have hq1 : q.1 = 0 := by omega
                    rw [hq1, ellUCoeff_zero, zero_mul]
                rw [hq0, mul_zero]
              · have hp1 : p.1 = 0 := by omega
                rw [hp1, ellUCoeff_zero, zero_mul]
          _ = _ := Finset.sum_congr rfl fun p hp => by
              congr 1
              have hp2 : p.2 < n + 2 := (Finset.mem_filter.mp hp).2.2
              have heq : (Finset.HasAntidiagonal.antidiagonal p.2).filter (fun q => q.1 < n + 2 ∧ q.2 < n + 2) =
                  Finset.HasAntidiagonal.antidiagonal p.2 :=
                Finset.filter_true_of_mem fun q hq => by
                  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq; omega
              rw [heq]
      rw [hfilt2, hfilt3, ite_eq_left (by omega : 2 ≤ n + 2), Nat.add_sub_cancel]
      have hif2 : (if n + 2 = 2 then a else 0) = if n = 0 then a else 0 := by
        split_ifs <;> first | rfl | omega
      have hif3 : (if n + 2 = 3 then b else 0) = if n = 1 then b else 0 := by
        split_ifs <;> first | rfl | omega
      rw [hif2, hif3, ellUCoeff_succ_succ]
      ring
  unfold ellW
  linear_combination hU

/-- The doubling-exponent ring hom `f(T) ↦ f(u^2)` on `LaurentSeries K`. -/
noncomputable def laurentSubstSq (K : Type*) [CommRing K] : LaurentSeries K →+* LaurentSeries K :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (2 : ℤ))
    (fun a b h => by dsimp at h; omega)
    (fun a b => by dsimp; omega)

lemma laurentSubstSq_coeff_even {K : Type*} [CommRing K] (f : LaurentSeries K) (k : ℤ) :
    (laurentSubstSq K f).coeff (2 * k) = f.coeff k := by
  let emb : ℤ ↪o ℤ :=
    ⟨⟨AddMonoidHom.mulLeft (2 : ℤ), fun a b h => by dsimp at h; omega⟩,
      fun {a b} => show 2 * a ≤ 2 * b ↔ a ≤ b by omega⟩
  exact HahnSeries.embDomain_coeff (f := emb) (x := f) (a := k)

lemma laurentSubstSq_coeff_odd {K : Type*} [CommRing K] (f : LaurentSeries K) {m : ℤ}
    (hm : ∀ k : ℤ, 2 * k ≠ m) : (laurentSubstSq K f).coeff m = 0 := by
  let emb : ℤ ↪o ℤ :=
    ⟨⟨AddMonoidHom.mulLeft (2 : ℤ), fun a b h => by dsimp at h; omega⟩,
      fun {a b} => show 2 * a ≤ 2 * b ↔ a ≤ b by omega⟩
  exact HahnSeries.embDomain_of_notMem_range (f := emb) (x := f) (fun ⟨k, hk⟩ => hm k hk)

lemma laurentSubstSq_single {K : Type*} [CommRing K] (n : ℤ) (r : K) :
    laurentSubstSq K (HahnSeries.single n r) = HahnSeries.single (2 * n) r := by
  ext m
  by_cases hm : ∃ k : ℤ, 2 * k = m
  · rcases hm with ⟨k, rfl⟩
    rw [laurentSubstSq_coeff_even, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> first | rfl | omega
  · rw [laurentSubstSq_coeff_odd _ (fun k hk => hm ⟨k, hk⟩), HahnSeries.coeff_single,
      ite_eq_right (fun h => hm ⟨n, h.symm⟩)]

lemma ofPowerSeries_coeff_nat {K : Type*} [CommRing K] (f : PowerSeries K) (n : ℕ) :
    (HahnSeries.ofPowerSeries ℤ K f).coeff (n : ℤ) = PowerSeries.coeff n f := by
  rw [HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_coeff (f := Nat.castOrderEmbedding) (a := n)

lemma ofPowerSeries_coeff_neg {K : Type*} [CommRing K] (f : PowerSeries K) {m : ℤ} (hm : m < 0) :
    (HahnSeries.ofPowerSeries ℤ K f).coeff m = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩; change (n : ℤ) = m at hn; omega

lemma ofPowerSeries_X {K : Type*} [CommRing K] :
    HahnSeries.ofPowerSeries ℤ K (PowerSeries.X : PowerSeries K) = HahnSeries.single (1 : ℤ) 1 := by
  ext m
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    rw [ofPowerSeries_coeff_nat, PowerSeries.coeff_X, HahnSeries.coeff_single]
    split_ifs <;> first | rfl | omega
  · rw [ofPowerSeries_coeff_neg _ (not_le.mp hm), HahnSeries.coeff_single, ite_eq_right (by omega)]

/-- `ellWSq a b = W(u^2) ∈ K((u))`, satisfying `w^3 - w^2 + a u^4 w + b u^6 = 0` and `w(0) = 1`. -/
noncomputable def ellWSq {K : Type*} [CommRing K] (a b : K) : LaurentSeries K :=
  laurentSubstSq K (HahnSeries.ofPowerSeries ℤ K (ellW a b))

lemma ellWSq_coeff_zero {K : Type*} [CommRing K] (a b : K) :
    (ellWSq a b).coeff 0 = 1 := by
  have h : (0 : ℤ) = 2 * (0 : ℤ) := by norm_num
  rw [ellWSq, h, laurentSubstSq_coeff_even]
  exact (ofPowerSeries_coeff_nat (ellW a b) 0).trans (ellW_coeff_zero a b)

lemma ellWSq_coeff_neg {K : Type*} [CommRing K] (a b : K) {m : ℤ} (hm : m < 0) :
    (ellWSq a b).coeff m = 0 := by
  unfold ellWSq
  by_cases h : ∃ k : ℤ, 2 * k = m
  · rcases h with ⟨k, rfl⟩
    rw [laurentSubstSq_coeff_even]
    exact ofPowerSeries_coeff_neg _ (by omega)
  · exact laurentSubstSq_coeff_odd _ (fun k hk => h ⟨k, hk⟩)

lemma orderTop_ge_of_coeff_zero_lt {K : Type*} [Field K] {f : LaurentSeries K} {a : ℤ}
    (h : ∀ m : ℤ, m < a → f.coeff m = 0) : (a : WithTop ℤ) ≤ f.orderTop := by
  by_cases hf : f = 0
  · subst hf; simp [HahnSeries.orderTop_zero]
  · rw [HahnSeries.orderTop_of_ne_zero hf]
    apply WithTop.coe_le_coe.mpr
    by_contra hlt
    have hmem := Set.IsWF.min_mem f.isPWO_support.isWF (HahnSeries.support_nonempty_iff.mpr hf)
    exact hmem (h _ (not_le.mp hlt))

lemma ellWSq_orderTop {K : Type*} [Field K] (a b : K) :
    (ellWSq a b).orderTop = ((0 : ℤ) : WithTop ℤ) :=
  le_antisymm
    (HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [ellWSq_coeff_zero]; exact one_ne_zero))
    (orderTop_ge_of_coeff_zero_lt fun _ hm => ellWSq_coeff_neg a b hm)

lemma ellWSq_eq {K : Type*} [CommRing K] (a b : K) :
    (ellWSq a b) ^ 3 - (ellWSq a b) ^ 2 +
      HahnSeries.C a * HahnSeries.single 4 1 * ellWSq a b +
      HahnSeries.C b * HahnSeries.single 6 1 = 0 := by
  have h1 := congrArg ((laurentSubstSq K).comp (HahnSeries.ofPowerSeries ℤ K)) (ellW_eq a b)
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, RingHom.comp_apply,
    HahnSeries.ofPowerSeries_C, ofPowerSeries_X] at h1
  have hC : ∀ c : K, laurentSubstSq K (HahnSeries.C c) = HahnSeries.C c := fun c => by
    rw [HahnSeries.C_apply, laurentSubstSq_single, mul_zero]
  have h1s : laurentSubstSq K (HahnSeries.single (1 : ℤ) 1) = HahnSeries.single (2 : ℤ) 1 := by
    rw [laurentSubstSq_single, mul_one]
  rw [hC, hC, h1s] at h1
  have h2 : (HahnSeries.single (2 : ℤ) (1 : K)) ^ 2 = HahnSeries.single 4 1 := by
    rw [sq, HahnSeries.single_mul_single]; norm_num
  have h3 : (HahnSeries.single (2 : ℤ) (1 : K)) ^ 3 = HahnSeries.single 6 1 := by
    rw [pow_succ, h2, HahnSeries.single_mul_single]; norm_num
  rw [h2, h3] at h1
  exact h1

/-- Universal elliptic Laurent coordinates `(xO, yO) ∈ E(K((u)))`. -/
noncomputable def xO {K : Type*} [CommRing K] (a b : K) : LaurentSeries K :=
  HahnSeries.single (-2 : ℤ) 1 * ellWSq a b

noncomputable def yO {K : Type*} [CommRing K] (a b : K) : LaurentSeries K :=
  HahnSeries.single (-3 : ℤ) 1 * ellWSq a b

lemma yO_sq {K : Type*} [CommRing K] (a b : K) :
    (yO a b) ^ 2 = (xO a b) ^ 3 + HahnSeries.C a * xO a b + HahnSeries.C b := by
  unfold xO yO
  have hs : ∀ (m n : ℤ), HahnSeries.single m (1 : K) * HahnSeries.single n 1 =
      HahnSeries.single (m + n) 1 := fun m n => by rw [HahnSeries.single_mul_single, one_mul]
  have h1 : (HahnSeries.single (-3 : ℤ) (1 : K) * ellWSq a b) ^ 2 =
      HahnSeries.single (-6 : ℤ) 1 * (ellWSq a b) ^ 2 := by
    rw [mul_pow, sq, hs]; norm_num
  have h2 : (HahnSeries.single (-2 : ℤ) (1 : K) * ellWSq a b) ^ 3 =
      HahnSeries.single (-6 : ℤ) 1 * (ellWSq a b) ^ 3 := by
    rw [mul_pow, pow_succ, sq, hs, hs]; norm_num
  have h3 : HahnSeries.C a * (HahnSeries.single (-2 : ℤ) 1 * ellWSq a b) =
      HahnSeries.single (-6 : ℤ) 1 * (HahnSeries.C a * HahnSeries.single 4 1 * ellWSq a b) := by
    calc HahnSeries.C a * (HahnSeries.single (-2 : ℤ) 1 * ellWSq a b)
        = HahnSeries.C a * ((HahnSeries.single (-6 : ℤ) 1 * HahnSeries.single 4 1) * ellWSq a b) := by
          rw [hs]; norm_num
      _ = _ := by ring
  have h4 : HahnSeries.C b = HahnSeries.single (-6 : ℤ) 1 * (HahnSeries.C b * HahnSeries.single 6 1) := by
    calc HahnSeries.C b = HahnSeries.C b * HahnSeries.single (0 : ℤ) 1 := by
          rw [← HahnSeries.C_apply, map_one, mul_one]
      _ = HahnSeries.C b * (HahnSeries.single (-6 : ℤ) 1 * HahnSeries.single 6 1) := by
          rw [hs]; norm_num
      _ = _ := by ring
  rw [h1, h2, h3, h4]
  have hEq := ellWSq_eq a b
  linear_combination -(HahnSeries.single (-6 : ℤ) (1 : K)) * hEq

lemma xO_orderTop {K : Type*} [Field K] (a b : K) :
    (xO a b).orderTop = ((-2 : ℤ) : WithTop ℤ) := by
  unfold xO
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero, ellWSq_orderTop]
  rfl

lemma yO_orderTop {K : Type*} [Field K] (a b : K) :
    (yO a b).orderTop = ((-3 : ℤ) : WithTop ℤ) := by
  unfold yO
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero, ellWSq_orderTop]
  rfl

/-! ### 2. Helper Lemmas for `HahnSeries.orderTop` on `LaurentSeries K` -/

lemma orderTop_pow {K : Type*} [Field K] (x : LaurentSeries K) :
    ∀ n : ℕ, (x ^ n).orderTop = match x.orderTop with
      | ⊤ => if n = 0 then (0 : ℤ) else ⊤
      | (d : ℤ) => ((n : ℤ) * d : ℤ)
  | 0 => by cases h : x.orderTop <;> simp [HahnSeries.orderTop_one]
  | n + 1 => by
    rw [pow_succ, HahnSeries.orderTop_mul, orderTop_pow x n]
    cases h : x.orderTop with
    | top => simp
    | coe d =>
      rw [← WithTop.coe_add]
      congr 1; push_cast; ring

lemma orderTop_pow_of_eq {K : Type*} [Field K] {x : LaurentSeries K} {d : ℤ}
    (hx : x.orderTop = (d : ℤ)) (n : ℕ) :
    (x ^ n).orderTop = (((n : ℤ) * d : ℤ) : WithTop ℤ) := by
  rw [orderTop_pow, hx]

lemma orderTop_C_of_ne {K : Type*} [Field K] {c : K} (hc : c ≠ 0) :
    (HahnSeries.C c : LaurentSeries K).orderTop = ((0 : ℤ) : WithTop ℤ) := by
  rw [HahnSeries.C_apply, HahnSeries.orderTop_single hc]

lemma orderTop_C_ge_zero {K : Type*} [Field K] (c : K) :
    ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C c : LaurentSeries K).orderTop := by
  by_cases hc : c = 0
  · subst hc; simp [HahnSeries.orderTop_zero]
  · rw [orderTop_C_of_ne hc]

lemma orderTop_neg_eq {K : Type*} [Field K] (x : LaurentSeries K) :
    (-x).orderTop = x.orderTop := by
  have h : -x = HahnSeries.C (-1 : K) * x := by rw [map_neg, map_one, neg_one_mul]
  rw [h, HahnSeries.orderTop_mul, orderTop_C_of_ne (neg_ne_zero.mpr one_ne_zero)]
  cases x.orderTop <;> simp

lemma orderTop_sub_ge {K : Type*} [Field K] (x y : LaurentSeries K) :
    min x.orderTop y.orderTop ≤ (x - y).orderTop := by
  rw [sub_eq_add_neg, ← orderTop_neg_eq y]
  exact HahnSeries.min_orderTop_le_orderTop_add

lemma orderTop_sub_eq_left {K : Type*} [Field K] {x y : LaurentSeries K}
    (h : x.orderTop < y.orderTop) : (x - y).orderTop = x.orderTop := by
  rw [sub_eq_add_neg]
  exact HahnSeries.orderTop_add_eq_left (by rwa [orderTop_neg_eq])

lemma orderTop_div_of_eq {K : Type*} [Field K] {x y : LaurentSeries K} {dx dy : ℤ}
    (hx : x.orderTop = (dx : ℤ)) (hy : y.orderTop = (dy : ℤ)) :
    (x / y).orderTop = ((dx - dy : ℤ) : WithTop ℤ) := by
  have hy0 : y ≠ 0 := fun h => by rw [h, HahnSeries.orderTop_zero] at hy; cases hy
  have hmul : (x / y * y).orderTop = x.orderTop := by rw [div_mul_cancel₀ _ hy0]
  rw [HahnSeries.orderTop_mul, hx, hy] at hmul
  cases h : (x / y).orderTop with
  | top => rw [h, WithTop.top_add] at hmul; cases hmul
  | coe dz =>
    rw [h, ← WithTop.coe_add] at hmul
    have := WithTop.coe_injective hmul
    congr 1; omega

lemma orderTop_div_ge {K : Type*} [Field K] {x y : LaurentSeries K} {dx dy : ℤ}
    (hx : (dx : WithTop ℤ) ≤ x.orderTop) (hy : y.orderTop = (dy : ℤ)) :
    ((dx - dy : ℤ) : WithTop ℤ) ≤ (x / y).orderTop := by
  have hy0 : y ≠ 0 := fun h => by rw [h, HahnSeries.orderTop_zero] at hy; cases hy
  have hmul : (x / y * y).orderTop = x.orderTop := by rw [div_mul_cancel₀ _ hy0]
  rw [HahnSeries.orderTop_mul, hy] at hmul
  cases h : (x / y).orderTop with
  | top => exact le_top
  | coe dz =>
    rw [h, ← WithTop.coe_add] at hmul
    rw [← hmul] at hx
    exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_le_coe.mp hx; omega)

lemma orderTop_mul_ge {K : Type*} [Field K] {x y : LaurentSeries K} {dx dy : ℤ}
    (hx : (dx : WithTop ℤ) ≤ x.orderTop) (hy : (dy : WithTop ℤ) ≤ y.orderTop) :
    ((dx + dy : ℤ) : WithTop ℤ) ≤ (x * y).orderTop := by
  rw [HahnSeries.orderTop_mul, WithTop.coe_add]
  exact add_le_add hx hy

lemma orderTop_add_ge {K : Type*} [Field K] {x y : LaurentSeries K} {d : ℤ}
    (hx : (d : WithTop ℤ) ≤ x.orderTop) (hy : (d : WithTop ℤ) ≤ y.orderTop) :
    (d : WithTop ℤ) ≤ (x + y).orderTop :=
  (le_min hx hy).trans HahnSeries.min_orderTop_le_orderTop_add

lemma orderTop_sub_ge_of {K : Type*} [Field K] {x y : LaurentSeries K} {d : ℤ}
    (hx : (d : WithTop ℤ) ≤ x.orderTop) (hy : (d : WithTop ℤ) ≤ y.orderTop) :
    (d : WithTop ℤ) ≤ (x - y).orderTop :=
  (le_min hx hy).trans (orderTop_sub_ge x y)

lemma orderTop_add_gt_of {K : Type*} [Field K] {x y : LaurentSeries K} {d : ℤ}
    (hx : (d : WithTop ℤ) < x.orderTop) (hy : (d : WithTop ℤ) < y.orderTop) :
    (d : WithTop ℤ) < (x + y).orderTop :=
  (lt_min hx hy).trans_le HahnSeries.min_orderTop_le_orderTop_add

lemma orderTop_sub_gt_of {K : Type*} [Field K] {x y : LaurentSeries K} {d : ℤ}
    (hx : (d : WithTop ℤ) < x.orderTop) (hy : (d : WithTop ℤ) < y.orderTop) :
    (d : WithTop ℤ) < (x - y).orderTop :=
  (lt_min hx hy).trans_le (orderTop_sub_ge x y)

/-! ### 3. The Two 2-Line `ring` Order Lemmas (`lang_laurent_orders` & `add_const_laurent_orders`) -/

/-- Exact Laurent orders of `L(P_u) = Frob(P_u) - P_u`: `X_L` has order `-2`, `Y_L` has order `-3`. -/
theorem lang_laurent_orders {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K] (a b : ZMod p) :
    let aK : K := algebraMap (ZMod p) K a
    let bK : K := algebraMap (ZMod p) K b
    let X₀ : LaurentSeries K := xO aK bK
    let Y₀ : LaurentSeries K := yO aK bK
    let Xp : LaurentSeries K := X₀ ^ p
    let Yp : LaurentSeries K := Y₀ ^ p
    let lam : LaurentSeries K := (Yp + Y₀) / (Xp - X₀)
    let XL : LaurentSeries K := lam ^ 2 - Xp - X₀
    let YL : LaurentSeries K := -(lam * (XL - Xp) + Yp)
    Xp ≠ X₀ ∧ XL.orderTop = ((-2 : ℤ) : WithTop ℤ) ∧
      (YL ^ 2 = XL ^ 3 + HahnSeries.C aK * XL + HahnSeries.C bK →
        YL.orderTop = ((-3 : ℤ) : WithTop ℤ)) := by
  intro aK bK X₀ Y₀ Xp Yp lam XL YL
  have hX₀ : X₀.orderTop = ((-2 : ℤ) : WithTop ℤ) := xO_orderTop aK bK
  have hY₀ : Y₀.orderTop = ((-3 : ℤ) : WithTop ℤ) := yO_orderTop aK bK
  have hXp : Xp.orderTop = ((-(2 * (p : ℤ)) : ℤ) : WithTop ℤ) := by
    dsimp only [Xp]; rw [orderTop_pow_of_eq hX₀ p]; congr 1; ring
  have hYp : Yp.orderTop = ((-(3 * (p : ℤ)) : ℤ) : WithTop ℤ) := by
    dsimp only [Yp]; rw [orderTop_pow_of_eq hY₀ p]; congr 1; ring
  have hden : (Xp - X₀).orderTop = ((-(2 * (p : ℤ)) : ℤ) : WithTop ℤ) := by
    rw [orderTop_sub_eq_left (by rw [hXp, hX₀]; exact WithTop.coe_lt_coe.mpr (by omega)), hXp]
  have hne : Xp ≠ X₀ := fun h => by rw [h, sub_self, HahnSeries.orderTop_zero] at hden; cases hden
  have hsub_ne : Xp - X₀ ≠ 0 := sub_ne_zero.mpr hne
  have heq0 : Y₀ ^ 2 = X₀ ^ 3 + HahnSeries.C aK * X₀ + HahnSeries.C bK := yO_sq aK bK
  have heqp : Yp ^ 2 = Xp ^ 3 + HahnSeries.C aK * Xp + HahnSeries.C bK := by
    have hpow := congrArg (· ^ p) heq0
    have hCa : (HahnSeries.C aK : LaurentSeries K) ^ p = HahnSeries.C aK := by
      rw [← map_pow, show aK ^ p = aK by
        dsimp only [aK]; rw [← map_pow, ZMod.pow_card]]
    have hCb : (HahnSeries.C bK : LaurentSeries K) ^ p = HahnSeries.C bK := by
      rw [← map_pow, show bK ^ p = bK by
        dsimp only [bK]; rw [← map_pow, ZMod.pow_card]]
    have hchar : CharP (LaurentSeries K) p :=
      charP_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective p
    simp only [add_pow_char, mul_pow, ← pow_mul, hCa, hCb] at hpow
    have h2p : 2 * p = p * 2 := mul_comm 2 p
    have h3p : 3 * p = p * 3 := mul_comm 3 p
    rw [h2p, h3p, pow_mul, pow_mul] at hpow
    exact hpow
  have hid : (Xp - X₀) ^ 2 * XL =
      Xp ^ 2 * X₀ + (Xp * X₀ ^ 2 + (2 : LaurentSeries K) * Yp * Y₀ +
        HahnSeries.C aK * (Xp + X₀) + HahnSeries.C (2 * bK)) := by
    dsimp only [XL, lam]
    have h1 : (Xp - X₀) ^ 2 * (((Yp + Y₀) / (Xp - X₀)) ^ 2 - Xp - X₀) =
        (Yp + Y₀) ^ 2 - (Xp + X₀) * (Xp - X₀) ^ 2 := by
      field_simp [hsub_ne]; ring
    rw [h1]
    have h2 : HahnSeries.C (2 * bK) = (2 : LaurentSeries K) * HahnSeries.C bK := by
      rw [map_mul, map_ofNat]
    rw [h2]
    linear_combination heqp + heq0
  have ht1 : (Xp ^ 2 * X₀).orderTop = ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) := by
    rw [HahnSeries.orderTop_mul, orderTop_pow_of_eq hXp 2, hX₀, ← WithTop.coe_add]
    congr 1; ring
  have hgt_rest : ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) <
      (Xp * X₀ ^ 2 + (2 : LaurentSeries K) * Yp * Y₀ +
        HahnSeries.C aK * (Xp + X₀) + HahnSeries.C (2 * bK)).orderTop := by
    have h2_ge : ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) < (Xp * X₀ ^ 2).orderTop := by
      rw [HahnSeries.orderTop_mul, hXp, orderTop_pow_of_eq hX₀ 2, ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by omega)
    have h3_ge : ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) < ((2 : LaurentSeries K) * Yp * Y₀).orderTop := by
      rw [mul_assoc, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hYp, hY₀]
      have h2C : ((0 : ℤ) : WithTop ℤ) ≤ (2 : LaurentSeries K).orderTop := by
        simpa [map_ofNat] using orderTop_C_ge_zero (2 : K)
      calc ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ)
          < ((-(3 * (p : ℤ) + 3) : ℤ) : WithTop ℤ) := WithTop.coe_lt_coe.mpr (by omega)
        _ = ((0 : ℤ) : WithTop ℤ) + ((-(3 * (p : ℤ)) : ℤ) + (-3 : ℤ)) := by
            rw [← WithTop.coe_add, ← WithTop.coe_add]; congr 1; ring
        _ ≤ (2 : LaurentSeries K).orderTop + ((-(3 * (p : ℤ)) : ℤ) + (-3 : ℤ)) :=
            add_le_add h2C le_rfl
    have h4_ge : ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) < (HahnSeries.C aK * (Xp + X₀)).orderTop := by
      rw [HahnSeries.orderTop_mul]
      have hsum_ge : ((-(2 * (p : ℤ)) : ℤ) : WithTop ℤ) ≤ (Xp + X₀).orderTop :=
        orderTop_add_ge (by rw [hXp]) (by rw [hX₀]; exact WithTop.coe_le_coe.mpr (by omega))
      calc ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ)
          < ((0 : ℤ) : WithTop ℤ) + (-(2 * (p : ℤ)) : ℤ) := by
            rw [← WithTop.coe_add]; exact WithTop.coe_lt_coe.mpr (by omega)
        _ ≤ (HahnSeries.C aK : LaurentSeries K).orderTop + (Xp + X₀).orderTop :=
            add_le_add (orderTop_C_ge_zero aK) hsum_ge
    have h5_ge : ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) < (HahnSeries.C (2 * bK) : LaurentSeries K).orderTop :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) (orderTop_C_ge_zero _)
    exact orderTop_add_gt_of (orderTop_add_gt_of (orderTop_add_gt_of h2_ge h3_ge) h4_ge) h5_ge
  have hnum : ((Xp - X₀) ^ 2 * XL).orderTop = ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) := by
    rw [hid, HahnSeries.orderTop_add_eq_left (by rwa [ht1]), ht1]
  have hXL : XL.orderTop = ((-2 : ℤ) : WithTop ℤ) := by
    have hden2 : ((Xp - X₀) ^ 2).orderTop = ((-(4 * (p : ℤ)) : ℤ) : WithTop ℤ) := by
      rw [orderTop_pow_of_eq hden 2]; congr 1; ring
    have heq : XL = ((Xp - X₀) ^ 2 * XL) / (Xp - X₀) ^ 2 := by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hsub_ne)]
    rw [heq, orderTop_div_of_eq hnum hden2]; congr 1; ring
  refine ⟨hne, hXL, fun hYL_eq => ?_⟩
  have hrhs : (XL ^ 3 + HahnSeries.C aK * XL + HahnSeries.C bK).orderTop = ((-6 : ℤ) : WithTop ℤ) := by
    have h3 : (XL ^ 3).orderTop = ((-6 : ℤ) : WithTop ℤ) := by rw [orderTop_pow_of_eq hXL 3]; rfl
    have ha : ((-6 : ℤ) : WithTop ℤ) < (HahnSeries.C aK * XL).orderTop := by
      rw [HahnSeries.orderTop_mul, hXL]
      calc ((-6 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) + (-2 : ℤ) := by decide
        _ ≤ _ := add_le_add (orderTop_C_ge_zero aK) le_rfl
    have hb : ((-6 : ℤ) : WithTop ℤ) < (HahnSeries.C bK : LaurentSeries K).orderTop :=
      lt_of_lt_of_le (by decide) (orderTop_C_ge_zero bK)
    rw [add_assoc, HahnSeries.orderTop_add_eq_left (by rw [h3]; exact orderTop_add_gt_of ha hb), h3]
  have hsq : (YL ^ 2).orderTop = ((-6 : ℤ) : WithTop ℤ) := hYL_eq ▸ hrhs
  rw [orderTop_pow] at hsq
  cases ho : YL.orderTop with
  | top => exact absurd (by simpa [ho] using hsq : (⊤ : WithTop ℤ) = ((-6 : ℤ) : WithTop ℤ)) WithTop.top_ne_coe
  | coe d =>
    rw [ho] at hsq
    have := WithTop.coe_injective hsq
    congr 1; omega

/-- Exact Laurent orders of adding a constant affine point `S = (xS, yS)` to any point `(X₀, Y₀)`
on `y^2 = x^3 + a x + b` with `orderTop X₀ = -2`, `orderTop Y₀ = -3`. -/
theorem add_const_laurent_orders {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a b xS yS : K} (hS_eq : yS ^ 2 = xS ^ 3 + a * xS + b)
    (hS_ns : 3 * xS ^ 2 + a ≠ 0 ∨ 2 * yS ≠ 0)
    {X₀ Y₀ : LaurentSeries K}
    (h0_eq : Y₀ ^ 2 = X₀ ^ 3 + HahnSeries.C a * X₀ + HahnSeries.C b)
    (hX₀ : X₀.orderTop = ((-2 : ℤ) : WithTop ℤ)) (hY₀ : Y₀.orderTop = ((-3 : ℤ) : WithTop ℤ)) :
    let lam : LaurentSeries K := (Y₀ - HahnSeries.C yS) / (X₀ - HahnSeries.C xS)
    let X' : LaurentSeries K := lam ^ 2 - X₀ - HahnSeries.C xS
    let Y' : LaurentSeries K := -(lam * (X' - X₀) + Y₀)
    X₀ ≠ HahnSeries.C xS ∧
      (yS ≠ 0 → (X' - HahnSeries.C xS).orderTop = ((1 : ℤ) : WithTop ℤ)) ∧
      (yS = 0 → (X' - HahnSeries.C xS).orderTop = ((2 : ℤ) : WithTop ℤ)) ∧
      (((1 : ℤ) : WithTop ℤ) ≤ (Y' - HahnSeries.C yS).orderTop) ∧
      (yS = 0 → (Y' - HahnSeries.C yS).orderTop = ((1 : ℤ) : WithTop ℤ)) := by
  intro lam X' Y'
  have hden : (X₀ - HahnSeries.C xS).orderTop = ((-2 : ℤ) : WithTop ℤ) := by
    rw [orderTop_sub_eq_left (by rw [hX₀]; exact lt_of_lt_of_le (by decide) (orderTop_C_ge_zero xS)), hX₀]
  have hne : X₀ ≠ HahnSeries.C xS := fun h => by
    rw [h, sub_self, HahnSeries.orderTop_zero] at hden; cases hden
  have hsub_ne : X₀ - HahnSeries.C xS ≠ 0 := sub_ne_zero.mpr hne
  have hSC : (HahnSeries.C yS : LaurentSeries K) ^ 2 =
      (HahnSeries.C xS) ^ 3 + HahnSeries.C a * HahnSeries.C xS + HahnSeries.C b := by
    have := congrArg (HahnSeries.C (Γ := ℤ)) hS_eq
    simpa only [map_pow, map_add, map_mul] using this
  have hidX : (X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS) =
      HahnSeries.C (-(2 * yS)) * Y₀ +
      HahnSeries.C (3 * xS ^ 2 + a) * X₀ +
      HahnSeries.C (a * xS + 2 * b - xS ^ 3) := by
    dsimp only [X', lam]
    have h1 : (X₀ - HahnSeries.C xS) ^ 2 *
        (((Y₀ - HahnSeries.C yS) / (X₀ - HahnSeries.C xS)) ^ 2 - X₀ - HahnSeries.C xS - HahnSeries.C xS) =
        (Y₀ - HahnSeries.C yS) ^ 2 - (X₀ + 2 * HahnSeries.C xS) * (X₀ - HahnSeries.C xS) ^ 2 := by
      field_simp [hsub_ne]; ring
    rw [h1]
    simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination h0_eq + hSC
  have hidY : (X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS) =
      HahnSeries.C (-(3 * xS ^ 2 + a)) * (X₀ * Y₀) +
      HahnSeries.C (6 * xS * yS) * X₀ ^ 2 +
      HahnSeries.C (xS ^ 3 - a * xS - 2 * b - 2 * yS ^ 2) * Y₀ +
      HahnSeries.C (3 * a * yS - 3 * xS ^ 2 * yS) * X₀ +
      HahnSeries.C (2 * b * yS + xS ^ 3 * yS + a * xS * yS + 2 * b * yS) := by
    have hY_rew : (X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS) =
        -2 * HahnSeries.C yS * (X₀ - HahnSeries.C xS) ^ 3 -
        (Y₀ - HahnSeries.C yS) * ((X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS)) := by
      dsimp only [Y', lam]
      field_simp [hsub_ne]; ring
    rw [hY_rew, hidX]
    simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination 2 * HahnSeries.C yS * h0_eq
  have hden2 : ((X₀ - HahnSeries.C xS) ^ 2).orderTop = ((-4 : ℤ) : WithTop ℤ) := by
    rw [orderTop_pow_of_eq hden 2]; rfl
  have hden3 : ((X₀ - HahnSeries.C xS) ^ 3).orderTop = ((-6 : ℤ) : WithTop ℤ) := by
    rw [orderTop_pow_of_eq hden 3]; rfl
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · intro hyS
    have hterm1 : (HahnSeries.C (-(2 * yS)) * Y₀).orderTop = ((-3 : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_mul, orderTop_C_of_ne (neg_ne_zero.mpr (mul_ne_zero h2 hyS)), hY₀]; rfl
    have hrest : ((-3 : ℤ) : WithTop ℤ) <
        (HahnSeries.C (3 * xS ^ 2 + a) * X₀ + HahnSeries.C (a * xS + 2 * b - xS ^ 3)).orderTop := by
      refine orderTop_add_gt_of ?_ (lt_of_lt_of_le (by decide) (orderTop_C_ge_zero _))
      rw [HahnSeries.orderTop_mul, hX₀]
      exact lt_of_lt_of_le (by decide : ((-3 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) + (-2 : ℤ))
        (add_le_add (orderTop_C_ge_zero _) le_rfl)
    have hnum : ((X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS)).orderTop = ((-3 : ℤ) : WithTop ℤ) := by
      rw [hidX, add_assoc, HahnSeries.orderTop_add_eq_left (by rwa [hterm1]), hterm1]
    have heq : X' - HahnSeries.C xS =
        ((X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS)) / (X₀ - HahnSeries.C xS) ^ 2 := by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hsub_ne)]
    rw [heq, orderTop_div_of_eq hnum hden2]; rfl
  · intro hyS
    have hderiv : 3 * xS ^ 2 + a ≠ 0 := hS_ns.resolve_right (by rw [hyS, mul_zero]; exact not_not.mpr rfl)
    have hidX0 : (X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS) =
        HahnSeries.C (3 * xS ^ 2 + a) * X₀ + HahnSeries.C (a * xS + 2 * b - xS ^ 3) := by
      rw [hidX, hyS, mul_zero, neg_zero, map_zero, zero_mul, zero_add]
    have hterm2 : (HahnSeries.C (3 * xS ^ 2 + a) * X₀).orderTop = ((-2 : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_mul, orderTop_C_of_ne hderiv, hX₀]; rfl
    have hnum : ((X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS)).orderTop = ((-2 : ℤ) : WithTop ℤ) := by
      rw [hidX0, HahnSeries.orderTop_add_eq_left
        (by rw [hterm2]; exact lt_of_lt_of_le (by decide) (orderTop_C_ge_zero _)), hterm2]
    have heq : X' - HahnSeries.C xS =
        ((X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS)) / (X₀ - HahnSeries.C xS) ^ 2 := by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hsub_ne)]
    rw [heq, orderTop_div_of_eq hnum hden2]; rfl
  · have hnum_ge : ((-5 : ℤ) : WithTop ℤ) ≤
        ((X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS)).orderTop := by
      rw [hidY]
      have ht1 : ((-5 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C (-(3 * xS ^ 2 + a)) * (X₀ * Y₀)).orderTop := by
        have hXY : (X₀ * Y₀).orderTop = ((-5 : ℤ) : WithTop ℤ) := by rw [HahnSeries.orderTop_mul, hX₀, hY₀]; rfl
        exact orderTop_mul_ge (dx := 0) (dy := -5) (orderTop_C_ge_zero _) (by rw [hXY])
      have ht2 : ((-5 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C (6 * xS * yS) * X₀ ^ 2).orderTop := by
        have hX2 : (X₀ ^ 2).orderTop = ((-4 : ℤ) : WithTop ℤ) := by rw [orderTop_pow_of_eq hX₀ 2]; rfl
        have h := orderTop_mul_ge (dx := 0) (dy := -4) (orderTop_C_ge_zero (6 * xS * yS)) (by rw [hX2])
        exact le_trans (by decide : ((-5 : ℤ) : WithTop ℤ) ≤ ((0 + -4 : ℤ) : WithTop ℤ)) h
      have ht3 : ((-5 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C (xS ^ 3 - a * xS - 2 * b - 2 * yS ^ 2) * Y₀).orderTop := by
        have h := orderTop_mul_ge (dx := 0) (dy := -3) (orderTop_C_ge_zero (xS ^ 3 - a * xS - 2 * b - 2 * yS ^ 2)) (by rw [hY₀])
        exact le_trans (by decide : ((-5 : ℤ) : WithTop ℤ) ≤ ((0 + -3 : ℤ) : WithTop ℤ)) h
      have ht4 : ((-5 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C (3 * a * yS - 3 * xS ^ 2 * yS) * X₀).orderTop := by
        have h := orderTop_mul_ge (dx := 0) (dy := -2) (orderTop_C_ge_zero (3 * a * yS - 3 * xS ^ 2 * yS)) (by rw [hX₀])
        exact le_trans (by decide : ((-5 : ℤ) : WithTop ℤ) ≤ ((0 + -2 : ℤ) : WithTop ℤ)) h
      have ht5 : ((-5 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C (2 * b * yS + xS ^ 3 * yS + a * xS * yS + 2 * b * yS) : LaurentSeries K).orderTop :=
        le_trans (by decide) (orderTop_C_ge_zero _)
      exact orderTop_add_ge (orderTop_add_ge (orderTop_add_ge (orderTop_add_ge ht1 ht2) ht3) ht4) ht5
    have heq : Y' - HahnSeries.C yS =
        ((X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS)) / (X₀ - HahnSeries.C xS) ^ 3 := by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 3 hsub_ne)]
    rw [heq]
    exact orderTop_div_ge hnum_ge hden3
  · intro hyS
    have hderiv : 3 * xS ^ 2 + a ≠ 0 := hS_ns.resolve_right (by rw [hyS, mul_zero]; exact not_not.mpr rfl)
    have hidY0 : (X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS) =
        HahnSeries.C (-(3 * xS ^ 2 + a)) * (X₀ * Y₀) +
        HahnSeries.C (xS ^ 3 - a * xS - 2 * b) * Y₀ := by
      rw [hidY, hyS]
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero, map_zero, zero_mul]
    have ht1 : (HahnSeries.C (-(3 * xS ^ 2 + a)) * (X₀ * Y₀)).orderTop = ((-5 : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_mul, orderTop_C_of_ne (neg_ne_zero.mpr hderiv),
        HahnSeries.orderTop_mul, hX₀, hY₀]; rfl
    have ht2 : ((-5 : ℤ) : WithTop ℤ) < (HahnSeries.C (xS ^ 3 - a * xS - 2 * b) * Y₀).orderTop := by
      rw [HahnSeries.orderTop_mul, hY₀]
      exact lt_of_lt_of_le (by decide : ((-5 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) + (-3 : ℤ))
        (add_le_add (orderTop_C_ge_zero _) le_rfl)
    have hnum : ((X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS)).orderTop = ((-5 : ℤ) : WithTop ℤ) := by
      rw [hidY0, HahnSeries.orderTop_add_eq_left (by rwa [ht1]), ht1]
    have heq : Y' - HahnSeries.C yS =
        ((X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS)) / (X₀ - HahnSeries.C xS) ^ 3 := by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 3 hsub_ne)]
    rw [heq, orderTop_div_of_eq hnum hden3]; rfl


/-! ### 6C-1. Artin–Schreier Ramified `MultiPoleVal`, Galois Automorphisms, Galois Norm, & RR Sum -/

section ArtinSchreierValuation

variable {p : ℕ} [hp : Fact p.Prime]
variable {L F : Type*} [Field L] [Field F] [Algebra L F]

/-- The monic Artin–Schreier polynomial `X^p - X - C α` over `F`. -/
noncomputable def asPoly (p : ℕ) (α : F) : F[X] :=
  X ^ p - X - C α

lemma asPoly_degree_lt (α : F) :
    (X + C α : F[X]).degree < (X ^ p : F[X]).degree := by
  have hp2 : 2 ≤ p := hp.out.two_le
  rw [Polynomial.degree_X_pow]
  have h1 : (X : F[X]).degree ≤ ((1 : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_X]; rfl
  have h2 : (C α : F[X]).degree ≤ ((1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (by omega))
  exact (Polynomial.degree_add_le _ _).trans_lt
    (lt_of_le_of_lt (max_le h1 h2) (WithBot.coe_lt_coe.mpr (show 1 < p by omega)))

lemma asPoly_monic (α : F) : (asPoly p α).Monic := by
  unfold asPoly; rw [sub_sub]
  exact (Polynomial.monic_X_pow p).sub_of_left (asPoly_degree_lt (p := p) α)

lemma asPoly_natDegree (α : F) : (asPoly p α).natDegree = p := by
  unfold asPoly; rw [sub_sub]
  have hlt := asPoly_degree_lt (p := p) α
  have hnat_lt : (X + C α : F[X]).natDegree < (X ^ p : F[X]).natDegree := by
    by_cases h0 : (X + C α : F[X]) = 0
    · rw [h0, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow]; exact hp.out.pos
    · exact Polynomial.natDegree_lt_natDegree h0 hlt
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnat_lt, Polynomial.natDegree_X_pow]

abbrev ASRing (p : ℕ) (α : F) : Type _ := AdjoinRoot (asPoly p α)

/-- Power basis `{1, t, ..., t^{p-1}}` of `ASRing p α` over `F`. -/
noncomputable def asPB (α : F) : PowerBasis F (ASRing p α) :=
  AdjoinRoot.powerBasis' (asPoly_monic (p := p) α)

lemma asPB_dim (α : F) : (asPB (p := p) α).dim = p := by
  unfold asPB; rw [AdjoinRoot.powerBasis'_dim, asPoly_natDegree]

lemma asPB_gen (α : F) : (asPB (p := p) α).gen = AdjoinRoot.root (asPoly p α) := by
  unfold asPB; exact AdjoinRoot.powerBasis'_gen _

/-- Extract the `r`-th `F`-coefficient (`0 ≤ r < p`) of `x ∈ ASRing p α`. -/
noncomputable def asCoeff (α : F) (x : ASRing p α) (r : Fin p) : F :=
  (asPB (p := p) α).basis.repr x (r.cast (asPB_dim (p := p) α).symm)

lemma asCoeff_sum (α : F) (x : ASRing p α) :
    ∑ r : Fin p, AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α x r) *
      (AdjoinRoot.root (asPoly p α)) ^ r.1 = x := by
  have h := (asPB (p := p) α).basis.sum_repr x
  conv_rhs => rw [← h]
  refine Fintype.sum_equiv (finCongr (asPB_dim (p := p) α).symm) _ _ fun r => ?_
  change AdjoinRoot.of (asPoly p α) ((asPB (p := p) α).basis.repr x (r.cast (asPB_dim (p := p) α).symm)) *
      (AdjoinRoot.root (asPoly p α)) ^ r.1 =
    ((asPB (p := p) α).basis.repr x (r.cast (asPB_dim (p := p) α).symm)) •
      (asPB (p := p) α).basis (r.cast (asPB_dim (p := p) α).symm)
  rw [PowerBasis.coe_basis, asPB_gen, Algebra.smul_def]
  rfl

lemma asCoeff_add (α : F) (x y : ASRing p α) (r : Fin p) :
    asCoeff (p := p) α (x + y) r = asCoeff (p := p) α x r + asCoeff (p := p) α y r := by
  unfold asCoeff; rw [map_add, Finsupp.add_apply]

lemma asCoeff_sub (α : F) (x y : ASRing p α) (r : Fin p) :
    asCoeff (p := p) α (x - y) r = asCoeff (p := p) α x r - asCoeff (p := p) α y r := by
  unfold asCoeff; rw [map_sub, Finsupp.sub_apply]

lemma asCoeff_smul_F (α : F) (u : F) (x : ASRing p α) (r : Fin p) :
    asCoeff (p := p) α (u • x) r = u * asCoeff (p := p) α x r := by
  unfold asCoeff; rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

lemma asCoeff_smul_L (α : F) (c : L) (x : ASRing p α) (r : Fin p) :
    asCoeff (p := p) α (c • x) r = c • asCoeff (p := p) α x r := by
  have h : c • x = (algebraMap L F c) • x := by
    rw [← algebraMap_smul F c x]
  rw [h, asCoeff_smul_F, Algebra.smul_def]

lemma asCoeff_of_mul_root_pow (α : F) (u : F) (k : Fin p) (r : Fin p) :
    asCoeff (p := p) α (AdjoinRoot.of (asPoly p α) u * (AdjoinRoot.root (asPoly p α)) ^ k.1) r =
      if r = k then u else 0 := by
  have heq : AdjoinRoot.of (asPoly p α) u * (AdjoinRoot.root (asPoly p α)) ^ k.1 =
      u • (asPB (p := p) α).basis (k.cast (asPB_dim (p := p) α).symm) := by
    rw [PowerBasis.coe_basis, asPB_gen, Algebra.smul_def]; rfl
  rw [heq, asCoeff_smul_F]
  unfold asCoeff
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : r = k
  · subst h; simp
  · have h' : k.cast (asPB_dim (p := p) α).symm ≠ r.cast (asPB_dim (p := p) α).symm :=
      fun e => h (Fin.ext (by simpa using congrArg Fin.val e.symm))
    rw [ite_eq_right h', ite_eq_right h, mul_zero]

lemma asCoeff_of (α : F) (u : F) (r : Fin p) :
    asCoeff (p := p) α (AdjoinRoot.of (asPoly p α) u) r = if r.1 = 0 then u else 0 := by
  have h := asCoeff_of_mul_root_pow (p := p) α u ⟨0, hp.out.pos⟩ r
  simp only [pow_zero, mul_one] at h
  rw [h]
  by_cases hr : r.1 = 0
  · rw [ite_eq_left (Fin.ext hr), ite_eq_left hr]
  · rw [ite_eq_right (fun e => hr (congrArg Fin.val e)), ite_eq_right hr]

lemma asCoeff_root_pow (α : F) (k : Fin p) (r : Fin p) :
    asCoeff (p := p) α ((AdjoinRoot.root (asPoly p α)) ^ k.1) r = if r = k then 1 else 0 := by
  have h := asCoeff_of_mul_root_pow (p := p) α 1 k r
  simpa using h

lemma asCoeff_zero (α : F) (r : Fin p) : asCoeff (p := p) α 0 r = 0 := by
  unfold asCoeff; simp

lemma asCoeff_eq_zero_iff (α : F) (x : ASRing p α) :
    (∀ r : Fin p, asCoeff (p := p) α x r = 0) ↔ x = 0 := by
  constructor
  · intro h
    rw [← asCoeff_sum (p := p) α x]
    exact Finset.sum_eq_zero fun r _ => by rw [h r, map_zero, zero_mul]
  · rintro rfl r; exact asCoeff_zero α r

omit hp in
lemma root_pow_p (α : F) :
    (AdjoinRoot.root (asPoly p α)) ^ p =
      AdjoinRoot.root (asPoly p α) + AdjoinRoot.of (asPoly p α) α := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (asPoly p α)) (AdjoinRoot.root (asPoly p α))
      (X ^ p - X - C α) = 0 := AdjoinRoot.eval₂_root (asPoly p α)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  linear_combination h

/-! ### Ramified `MultiPoleVal` on `ASRing p α` from a Laurent embedding `ι : F →ₐ[L] LaurentSeries L` -/

/-- Term valuation `p * orderTop(ι u) - m * r`. -/
noncomputable def asTermVal (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (u : F) (r : Fin p) : WithTop ℤ :=
  match (ι u).orderTop with
  | ⊤ => ⊤
  | (d : ℤ) => (((p : ℤ) * d - (m : ℤ) * (r.1 : ℤ) : ℤ) : WithTop ℤ)

/-- Total valuation on `ASRing p α`: minimum over `r : Fin p` of `p * v_F(asCoeff x r) - m * r`. -/
noncomputable def asVal (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (α : F) (x : ASRing p α) : WithTop ℤ :=
  Finset.univ.inf fun r : Fin p => asTermVal (p := p) ι m (asCoeff (p := p) α x r) r

omit hp in
lemma asTermVal_eq_top_iff (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (u : F) (r : Fin p) :
    asTermVal (p := p) ι m u r = ⊤ ↔ u = 0 := by
  unfold asTermVal
  cases ho : (ι u).orderTop with
  | top =>
    have h0 : ι u = 0 := HahnSeries.orderTop_eq_top.mp ho
    have hu0 : u = 0 := ι.injective (h0.trans (map_zero ι).symm)
    simp [hu0]
  | coe d =>
    constructor
    · intro h; exact absurd h WithTop.coe_ne_top
    · intro hu; subst hu; rw [map_zero, HahnSeries.orderTop_zero] at ho; cases ho

omit hp in
lemma asTermVal_add_ge (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (u v : F) (r : Fin p) :
    min (asTermVal (p := p) ι m u r) (asTermVal (p := p) ι m v r) ≤
      asTermVal (p := p) ι m (u + v) r := by
  have hge : min (ι u).orderTop (ι v).orderTop ≤ (ι (u + v)).orderTop := by
    rw [map_add]; exact HahnSeries.min_orderTop_le_orderTop_add
  unfold asTermVal
  cases huv : (ι (u + v)).orderTop with
  | top => exact le_top
  | coe d =>
    rw [huv] at hge
    cases hu : (ι u).orderTop with
    | top =>
      cases hv : (ι v).orderTop with
      | top => rw [hu, hv] at hge; exact absurd hge (by simp)
      | coe dv =>
        rw [hu, hv, min_eq_right le_top] at hge
        have hle := WithTop.coe_le_coe.mp hge
        rw [min_eq_right le_top]
        exact WithTop.coe_le_coe.mpr (by nlinarith)
    | coe du =>
      cases hv : (ι v).orderTop with
      | top =>
        rw [hu, hv, min_eq_left le_top] at hge
        have hle := WithTop.coe_le_coe.mp hge
        rw [min_eq_left le_top]
        exact WithTop.coe_le_coe.mpr (by nlinarith)
      | coe dv =>
        rw [hu, hv, ← WithTop.coe_min] at hge
        have hle := WithTop.coe_le_coe.mp hge
        rw [← WithTop.coe_min]
        apply WithTop.coe_le_coe.mpr
        rcases le_total du dv with h | h
        · rw [min_eq_left h] at hle
          rw [min_eq_left (by nlinarith : (p : ℤ) * du - m * r.1 ≤ (p : ℤ) * dv - m * r.1)]
          nlinarith
        · rw [min_eq_right h] at hle
          rw [min_eq_right (by nlinarith : (p : ℤ) * dv - m * r.1 ≤ (p : ℤ) * du - m * r.1)]
          nlinarith

lemma laurent_smul_eq_C_mul (c : L) (f : LaurentSeries L) :
    c • f = HahnSeries.C c * f := by
  ext n
  rw [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

lemma algebraMap_laurent_eq_C (c : L) :
    algebraMap L (LaurentSeries L) c = HahnSeries.C c := by
  exact HahnSeries.ofPowerSeries_C c

lemma laurent_orderTop_eq_order {f : LaurentSeries L} (hf : f ≠ 0) :
    f.orderTop = (f.order : ℤ) := by
  rw [HahnSeries.orderTop_of_ne_zero hf, HahnSeries.order, dite_eq_right hf]

omit hp in
lemma asTermVal_smul (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) {c : L} (hc : c ≠ 0) (u : F) (r : Fin p) :
    asTermVal (p := p) ι m (c • u) r = asTermVal (p := p) ι m u r := by
  have heq : (ι (c • u)).orderTop = (ι u).orderTop := by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent_eq_C,
      HahnSeries.orderTop_mul, HahnSeries.C_apply, HahnSeries.orderTop_single hc]
    cases (ι u).orderTop <;> simp
  unfold asTermVal; rw [heq]

lemma asVal_le_term (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (α : F) (x : ASRing p α) (r : Fin p) :
    asVal (p := p) ι m α x ≤ asTermVal (p := p) ι m (asCoeff (p := p) α x r) r :=
  Finset.inf_le (Finset.mem_univ r)

lemma asVal_add_ge (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (α : F) (x y : ASRing p α) :
    min (asVal (p := p) ι m α x) (asVal (p := p) ι m α y) ≤ asVal (p := p) ι m α (x + y) := by
  refine Finset.le_inf fun r _ => ?_
  rw [asCoeff_add]
  exact (min_le_min (asVal_le_term ι m α x r) (asVal_le_term ι m α y r)).trans (asTermVal_add_ge ι m _ _ r)

lemma asVal_of_mul_root_pow (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (α : F) (u : F) (k : Fin p) :
    asVal (p := p) ι m α (AdjoinRoot.of (asPoly p α) u * (AdjoinRoot.root (asPoly p α)) ^ k.1) =
      asTermVal (p := p) ι m u k := by
  apply le_antisymm
  · have h := asVal_le_term (p := p) ι m α (AdjoinRoot.of (asPoly p α) u * (AdjoinRoot.root (asPoly p α)) ^ k.1) k
    rwa [asCoeff_of_mul_root_pow, ite_eq_left rfl] at h
  · refine Finset.le_inf fun r _ => ?_
    rw [asCoeff_of_mul_root_pow]
    split_ifs with h
    · subst h; exact le_rfl
    · rw [(asTermVal_eq_top_iff ι m 0 r).mpr rfl]; exact le_top

lemma asTermVal_distinct_mod_p (ι : F →ₐ[L] LaurentSeries L) {m : ℕ} (hm_ndvd : ¬ p ∣ m)
    {u v : F} {r₁ r₂ : Fin p} {d : ℤ}
    (h1 : asTermVal (p := p) ι m u r₁ = (d : ℤ))
    (h2 : asTermVal (p := p) ι m v r₂ = (d : ℤ)) :
    r₁ = r₂ ∧ (ι u).orderTop = (ι v).orderTop := by
  unfold asTermVal at h1 h2
  cases hu : (ι u).orderTop with
  | top => rw [hu] at h1; exact absurd h1 WithTop.top_ne_coe
  | coe du =>
    cases hv : (ι v).orderTop with
    | top => rw [hv] at h2; exact absurd h2 WithTop.top_ne_coe
    | coe dv =>
      rw [hu] at h1; rw [hv] at h2
      have h1' : (p : ℤ) * du - (m : ℤ) * (r₁.1 : ℤ) = d := WithTop.coe_injective h1
      have h2' : (p : ℤ) * dv - (m : ℤ) * (r₂.1 : ℤ) = d := WithTop.coe_injective h2
      have hdvd : (p : ℤ) ∣ (m : ℤ) * ((r₁.1 : ℤ) - (r₂.1 : ℤ)) :=
        ⟨du - dv, by linarith⟩
      have hcop : IsCoprime (p : ℤ) (m : ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
        exact (hp.out.coprime_iff_not_dvd).mpr hm_ndvd
      have hdvd_r : (p : ℤ) ∣ ((r₁.1 : ℤ) - (r₂.1 : ℤ)) := hcop.dvd_of_dvd_mul_left hdvd
      rcases hdvd_r with ⟨q, hq⟩
      have hq0 : q = 0 := by
        have hr1 := r₁.2; have hr2 := r₂.2
        by_contra hqne
        rcases lt_or_gt_of_ne hqne with hlt | hgt
        · nlinarith
        · nlinarith
      have hr : r₁ = r₂ := Fin.ext (by rw [hq0, mul_zero] at hq; omega)
      subst hr
      have hduv : du = dv := by
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
        nlinarith
      exact ⟨rfl, by rw [hduv]⟩

lemma asVal_unique_min (ι : F →ₐ[L] LaurentSeries L) {m : ℕ} (hm_ndvd : ¬ p ∣ m)
    (α : F) {x : ASRing p α} (hx : x ≠ 0) :
    ∃ r₀ : Fin p,
      asVal (p := p) ι m α x = asTermVal (p := p) ι m (asCoeff (p := p) α x r₀) r₀ ∧
      asCoeff (p := p) α x r₀ ≠ 0 ∧
      ∀ r : Fin p, r ≠ r₀ → asVal (p := p) ι m α x < asTermVal (p := p) ι m (asCoeff (p := p) α x r) r := by
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin p))
    (fun r => asTermVal (p := p) ι m (asCoeff (p := p) α x r) r) hne
  have hval_eq : asVal (p := p) ι m α x = asTermVal (p := p) ι m (asCoeff (p := p) α x r₀) r₀ :=
    le_antisymm (asVal_le_term ι m α x r₀) (Finset.le_inf fun r hr => hr₀_min r hr)
  have hnt : asTermVal (p := p) ι m (asCoeff (p := p) α x r₀) r₀ ≠ ⊤ := by
    intro htop
    apply hx
    rw [← asCoeff_eq_zero_iff (p := p) α x]
    intro r
    have hge := hr₀_min r (Finset.mem_univ r)
    rw [htop] at hge
    exact (asTermVal_eq_top_iff ι m _ r).mp (top_unique hge)
  have hne0 : asCoeff (p := p) α x r₀ ≠ 0 := fun h0 => hnt ((asTermVal_eq_top_iff ι m _ r₀).mpr h0)
  cases hd : asTermVal (p := p) ι m (asCoeff (p := p) α x r₀) r₀ with
  | top => exact absurd hd hnt
  | coe d =>
    refine ⟨r₀, hval_eq, hne0, fun r hne_r => ?_⟩
    rw [hval_eq]
    have hle := hr₀_min r (Finset.mem_univ r)
    refine lt_of_le_of_ne hle fun heq => hne_r ?_
    exact (asTermVal_distinct_mod_p ι hm_ndvd hd (heq.symm.trans hd)).1.symm

lemma asVal_add_eq_left (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (α : F) {x y : ASRing p α}
    (h : asVal (p := p) ι m α x < asVal (p := p) ι m α y) :
    asVal (p := p) ι m α (x + y) = asVal (p := p) ι m α x := by
  have hneg : ∀ z : ASRing p α, asVal (p := p) ι m α (-z) = asVal (p := p) ι m α z := fun z => by
    have hz : -z = (-1 : L) • z := (neg_one_smul L z).symm
    rw [hz]
    unfold asVal
    congr 1; ext r
    rw [asCoeff_smul_L, asTermVal_smul ι m (neg_ne_zero.mpr one_ne_zero)]
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have h1 := asVal_add_ge (p := p) ι m α (x + y) (-y)
    rw [add_neg_cancel_right, hneg] at h1
    exact not_le_of_gt (lt_min hgt h) h1
  · exact (min_eq_left h.le).symm ▸ asVal_add_ge ι m α x y

/-- Complete `MultiPoleVal L (ASRing p α)` instance for ANY `α ∈ F` with `orderTop (ι α) = -m`, `0 < m`, `¬ p ∣ m`! -/
noncomputable def asMultiPoleVal (ι : F →ₐ[L] LaurentSeries L) {m : ℕ}
    (hm_pos : 0 < m) (hm_ndvd : ¬ p ∣ m)
    {α : F} (hα : (ι α).orderTop = ((-(m : ℤ) : ℤ) : WithTop ℤ)) :
    MultiPoleVal L (ASRing p α) where
  val := asVal (p := p) ι m α
  val_zero := by
    unfold asVal
    rw [Finset.inf_eq_top_iff]
    intro r _; rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
  val_one := by
    have h1 : (1 : ASRing p α) = AdjoinRoot.of (asPoly p α) 1 * (AdjoinRoot.root (asPoly p α)) ^ (0 : Fin p).1 := by
      simp
    rw [h1, asVal_of_mul_root_pow]
    unfold asTermVal
    rw [map_one, HahnSeries.orderTop_one]
    simp
  val_eq_top_iff x := by
    constructor
    · intro h
      rw [← asCoeff_eq_zero_iff (p := p) α x]
      intro r
      have hge : (⊤ : WithTop ℤ) ≤ asTermVal (p := p) ι m (asCoeff (p := p) α x r) r :=
        h ▸ asVal_le_term ι m α x r
      exact (asTermVal_eq_top_iff ι m _ r).mp (top_unique hge)
    · rintro rfl
      unfold asVal
      rw [Finset.inf_eq_top_iff]
      intro r _; rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
  val_add_ge := asVal_add_ge ι m α
  val_smul {c} hc x := by
    unfold asVal; congr 1; ext r
    rw [asCoeff_smul_L, asTermVal_smul ι m hc]
  val_cancel x y d hx hy := by
    have hx0 : x ≠ 0 := fun h0 => by
      subst h0
      have hz : asVal (p := p) ι m α 0 = ⊤ := by
        unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
        rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
      rw [hz] at hx; exact WithTop.top_ne_coe hx
    have hy0 : y ≠ 0 := fun h0 => by
      subst h0
      have hz : asVal (p := p) ι m α 0 = ⊤ := by
        unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
        rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
      rw [hz] at hy; exact WithTop.top_ne_coe hy
    obtain ⟨rx, hrx_eq, hrx_ne, hrx_min⟩ := asVal_unique_min ι hm_ndvd α hx0
    obtain ⟨ry, hry_eq, hry_ne, hry_min⟩ := asVal_unique_min ι hm_ndvd α hy0
    have hrx_d : asTermVal (p := p) ι m (asCoeff (p := p) α x rx) rx = (d : ℤ) := hrx_eq.symm.trans hx
    have hry_d : asTermVal (p := p) ι m (asCoeff (p := p) α y ry) ry = (d : ℤ) := hry_eq.symm.trans hy
    obtain ⟨hr_eq, hord_eq⟩ := asTermVal_distinct_mod_p ι hm_ndvd hrx_d hry_d
    subst hr_eq
    set fx := ι (asCoeff (p := p) α x rx)
    set fy := ι (asCoeff (p := p) α y rx)
    have hfx_ne : fx ≠ 0 := fun h => hrx_ne (ι.injective (h.trans (map_zero ι).symm))
    have hfy_ne : fy ≠ 0 := fun h => hry_ne (ι.injective (h.trans (map_zero ι).symm))
    have hfy_lc : fy.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hfy_ne
    let c : L := fx.leadingCoeff / fy.leadingCoeff
    refine ⟨c, ?_⟩
    -- Show `d < asTermVal ι m (asCoeff (x - c • y) r) r` for EVERY `r : Fin p`!
    have hall : ∀ r : Fin p, ((d : ℤ) : WithTop ℤ) < asTermVal (p := p) ι m (asCoeff (p := p) α (x - c • y) r) r := by
      intro r
      rw [asCoeff_sub, asCoeff_smul_L]
      by_cases hrr : r = rx
      · subst hrr
        -- At `r = rx`: cancel leading coefficients in `LaurentSeries L`!
        have hfx_ord : fx.orderTop = (fx.order : ℤ) := laurent_orderTop_eq_order hfx_ne
        have hfy_ord : fy.orderTop = (fy.order : ℤ) := laurent_orderTop_eq_order hfy_ne
        have hord_int : fx.order = fy.order := WithTop.coe_injective (hfx_ord.symm.trans (hord_eq.trans hfy_ord))
        have hsub_gt : (fx.order : WithTop ℤ) < (fx - c • fy).orderTop := by
          have hge_min : (fx.order : WithTop ℤ) ≤ (fx - c • fy).orderTop := by
            rw [sub_eq_add_neg]
            refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
            rw [le_min_iff]
            refine ⟨by rw [hfx_ord], ?_⟩
            have hneg_ord : (-(c • fy)).orderTop = (c • fy).orderTop := by
              have h1 : -(c • fy) = HahnSeries.C (-1 : L) * (c • fy) := by rw [map_neg, map_one, neg_one_mul]
              rw [h1, HahnSeries.orderTop_mul, HahnSeries.C_apply,
                HahnSeries.orderTop_single (neg_ne_zero.mpr one_ne_zero)]
              cases (c • fy).orderTop <;> simp
            rw [hneg_ord]
            by_cases hc0 : c = 0
            · rw [hc0, zero_smul, HahnSeries.orderTop_zero]; exact le_top
            · have hc_ord : (c • fy).orderTop = fy.orderTop := by
                rw [laurent_smul_eq_C_mul, HahnSeries.orderTop_mul, HahnSeries.C_apply,
                  HahnSeries.orderTop_single hc0]
                cases fy.orderTop <;> simp
              rw [hc_ord, ← hord_eq, hfx_ord]
          refine lt_of_le_of_ne hge_min fun heq => ?_
          have hne_sub : fx - c • fy ≠ 0 := fun h0 => by
            rw [h0, HahnSeries.orderTop_zero] at heq; exact WithTop.coe_ne_top heq
          have hmem := Set.IsWF.min_mem (fx - c • fy).isPWO_support.isWF
            (HahnSeries.support_nonempty_iff.mpr hne_sub)
          have hmin_eq : (fx - c • fy).isPWO_support.isWF.min (HahnSeries.support_nonempty_iff.mpr hne_sub) = fx.order := by
            have h1 := HahnSeries.orderTop_of_ne_zero hne_sub
            exact WithTop.coe_injective (h1.symm.trans heq.symm)
          have hcoeff_ne : (fx - c • fy).coeff fx.order ≠ 0 := by rwa [← hmin_eq]
          apply hcoeff_ne
          rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul,
            ← HahnSeries.leadingCoeff_eq, hord_int, ← HahnSeries.leadingCoeff_eq]
          dsimp only [c]; rw [div_mul_cancel₀ _ hfy_lc, sub_self]
        have hι_eq : ι (asCoeff (p := p) α x r - c • asCoeff (p := p) α y r) = fx - c • fy := by
          rw [map_sub, Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent_eq_C,
            laurent_smul_eq_C_mul]
        unfold asTermVal at hrx_d ⊢
        rw [hι_eq]
        rw [show ι (asCoeff (p := p) α x r) = fx from rfl, hfx_ord] at hrx_d
        dsimp only at hrx_d
        have hd_eq : (p : ℤ) * fx.order - (m : ℤ) * (r.1 : ℤ) = d := WithTop.coe_injective hrx_d
        cases ho : (fx - c • fy).orderTop with
        | top => exact WithTop.coe_lt_top d
        | coe dz =>
          rw [ho] at hsub_gt
          have hlt_z : fx.order < dz := WithTop.coe_lt_coe.mp hsub_gt
          have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
          exact WithTop.coe_lt_coe.mpr (by nlinarith)
      · -- At `r ≠ rx`: BOTH terms have `asTermVal > d`!
        have hx_gt : ((d : ℤ) : WithTop ℤ) < asTermVal (p := p) ι m (asCoeff (p := p) α x r) r :=
          hx ▸ hrx_min r hrr
        have hy_gt : ((d : ℤ) : WithTop ℤ) < asTermVal (p := p) ι m (-(c • asCoeff (p := p) α y r)) r := by
          by_cases hc0 : c = 0
          · rw [hc0, zero_smul, neg_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
            exact WithTop.coe_lt_top d
          · have hneg : -(c • asCoeff (p := p) α y r) = (-c) • asCoeff (p := p) α y r := by rw [neg_smul]
            rw [hneg, asTermVal_smul ι m (neg_ne_zero.mpr hc0)]
            exact hy ▸ hry_min r hrr
        rw [sub_eq_add_neg]
        exact (lt_min hx_gt hy_gt).trans_le (asTermVal_add_ge ι m _ _ r)
    -- `Finset.inf` over finite nonempty `Fin p` of terms `> d` is `> d`!
    have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
    obtain ⟨r₀, _, hr₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin p))
      (fun r => asTermVal (p := p) ι m (asCoeff (p := p) α (x - c • y) r) r) hne
    have heq : asVal (p := p) ι m α (x - c • y) =
        asTermVal (p := p) ι m (asCoeff (p := p) α (x - c • y) r₀) r₀ :=
      le_antisymm (asVal_le_term ι m α _ r₀) (Finset.le_inf fun r hr => hr₀_min r hr)
    rw [heq]; exact hall r₀
  val_mul x y := by
    by_cases hx0 : x = 0
    · subst hx0
      have hz : asVal (p := p) ι m α 0 = ⊤ := by
        unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
        rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
      rw [zero_mul, hz, WithTop.top_add]
    by_cases hy0 : y = 0
    · subst hy0
      have hz : asVal (p := p) ι m α 0 = ⊤ := by
        unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
        rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
      rw [mul_zero, hz, WithTop.add_top]
    -- Key monomial multiplication lemma: `asVal ((u * t^i) * (v * t^j)) = asTermVal u i + asTermVal v j`!
    have hmono : ∀ (u v : F) (i j : Fin p),
        asVal (p := p) ι m α ((AdjoinRoot.of (asPoly p α) u * (AdjoinRoot.root (asPoly p α)) ^ i.1) *
            (AdjoinRoot.of (asPoly p α) v * (AdjoinRoot.root (asPoly p α)) ^ j.1)) =
          asTermVal (p := p) ι m u i + asTermVal (p := p) ι m v j := fun u v i j => by
      by_cases hu0 : u = 0
      · subst hu0
        have hz : asVal (p := p) ι m α 0 = ⊤ := by
          unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
          rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
        rw [map_zero, zero_mul, zero_mul, hz, (asTermVal_eq_top_iff ι m 0 i).mpr rfl, WithTop.top_add]
      by_cases hv0 : v = 0
      · subst hv0
        have hz : asVal (p := p) ι m α 0 = ⊤ := by
          unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
          rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
        rw [map_zero, zero_mul, mul_zero, hz, (asTermVal_eq_top_iff ι m 0 j).mpr rfl, WithTop.add_top]
      have hfu_ne : ι u ≠ 0 := fun h => hu0 (ι.injective (h.trans (map_zero ι).symm))
      have hfv_ne : ι v ≠ 0 := fun h => hv0 (ι.injective (h.trans (map_zero ι).symm))
      have hdu : (ι u).orderTop = ((ι u).order : ℤ) := laurent_orderTop_eq_order hfu_ne
      have hdv : (ι v).orderTop = ((ι v).order : ℤ) := laurent_orderTop_eq_order hfv_ne
      have hduv : (ι (u * v)).orderTop = (((ι u).order + (ι v).order : ℤ) : WithTop ℤ) := by
        rw [map_mul, HahnSeries.orderTop_mul, hdu, hdv, ← WithTop.coe_add]
      have hmul_rew : (AdjoinRoot.of (asPoly p α) u * (AdjoinRoot.root (asPoly p α)) ^ i.1) *
            (AdjoinRoot.of (asPoly p α) v * (AdjoinRoot.root (asPoly p α)) ^ j.1) =
          AdjoinRoot.of (asPoly p α) (u * v) * (AdjoinRoot.root (asPoly p α)) ^ (i.1 + j.1) := by
        rw [map_mul, pow_add]; ring
      rw [hmul_rew]
      by_cases hij : i.1 + j.1 < p
      · have hval := asVal_of_mul_root_pow (p := p) ι m α (u * v) ⟨i.1 + j.1, hij⟩
        rw [hval]
        unfold asTermVal
        rw [hdu, hdv, hduv]
        dsimp only
        rw [← WithTop.coe_add]
        congr 1; push_cast; ring
      · -- `p ≤ i + j < 2p - 1`: set `s = i + j - p < p - 1`, use `t^p = t + α`!
        set s := i.1 + j.1 - p
        have hs_lt : s + 1 < p := by have := i.2; have := j.2; omega
        have hij_eq : i.1 + j.1 = p + s := by omega
        have hsplit : AdjoinRoot.of (asPoly p α) (u * v) * (AdjoinRoot.root (asPoly p α)) ^ (i.1 + j.1) =
            AdjoinRoot.of (asPoly p α) (u * v * α) * (AdjoinRoot.root (asPoly p α)) ^ s +
            AdjoinRoot.of (asPoly p α) (u * v) * (AdjoinRoot.root (asPoly p α)) ^ (s + 1) := by
          rw [hij_eq, pow_add, root_pow_p, map_mul (AdjoinRoot.of (asPoly p α)) (u * v) α, pow_succ]
          ring
        rw [hsplit]
        have h1 : asVal (p := p) ι m α
            (AdjoinRoot.of (asPoly p α) (u * v * α) * (AdjoinRoot.root (asPoly p α)) ^ s) =
            asTermVal (p := p) ι m (u * v * α) ⟨s, by omega⟩ :=
          asVal_of_mul_root_pow (p := p) ι m α (u * v * α) ⟨s, by omega⟩
        have h2 : asVal (p := p) ι m α
            (AdjoinRoot.of (asPoly p α) (u * v) * (AdjoinRoot.root (asPoly p α)) ^ (s + 1)) =
            asTermVal (p := p) ι m (u * v) ⟨s + 1, hs_lt⟩ :=
          asVal_of_mul_root_pow (p := p) ι m α (u * v) ⟨s + 1, hs_lt⟩
        have hduvα : (ι (u * v * α)).orderTop = (((ι u).order + (ι v).order - (m : ℤ) : ℤ) : WithTop ℤ) := by
          rw [map_mul, HahnSeries.orderTop_mul, hduv, hα, ← WithTop.coe_add]; rfl
        have hlt : asVal (p := p) ι m α
            (AdjoinRoot.of (asPoly p α) (u * v * α) * (AdjoinRoot.root (asPoly p α)) ^ s) <
            asVal (p := p) ι m α
            (AdjoinRoot.of (asPoly p α) (u * v) * (AdjoinRoot.root (asPoly p α)) ^ (s + 1)) := by
          rw [h1, h2]
          unfold asTermVal
          rw [hduvα, hduv]
          dsimp only
          apply WithTop.coe_lt_coe.mpr
          have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
          have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm_pos
          push_cast; nlinarith
        rw [asVal_add_eq_left ι m α hlt, h1]
        unfold asTermVal
        rw [hdu, hdv, hduvα]
        dsimp only
        rw [← WithTop.coe_add]
        congr 1
        have hs_z : (s : ℤ) = (i.1 : ℤ) + (j.1 : ℤ) - (p : ℤ) := by omega
        rw [hs_z]; ring
    -- Expand `x * y = main + rest` via `asVal_unique_min`!
    obtain ⟨rx, hrx_eq, _, hrx_min⟩ := asVal_unique_min ι hm_ndvd α hx0
    obtain ⟨ry, hry_eq, _, hry_min⟩ := asVal_unique_min ι hm_ndvd α hy0
    let term : Fin p × Fin p → ASRing p α := fun ij =>
      (AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α x ij.1) * (AdjoinRoot.root (asPoly p α)) ^ ij.1.1) *
      (AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α y ij.2) * (AdjoinRoot.root (asPoly p α)) ^ ij.2.1)
    have hxy_eq : x * y = term (rx, ry) + ∑ ij ∈ Finset.univ.erase (rx, ry), term ij := by
      rw [Finset.add_sum_erase Finset.univ term (Finset.mem_univ (rx, ry))]
      calc x * y = (∑ i : Fin p, AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α x i) *
              (AdjoinRoot.root (asPoly p α)) ^ i.1) *
            (∑ j : Fin p, AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α y j) *
              (AdjoinRoot.root (asPoly p α)) ^ j.1) := by rw [asCoeff_sum, asCoeff_sum]
        _ = ∑ i : Fin p, ∑ j : Fin p, term (i, j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ ij : Fin p × Fin p, term ij := (Fintype.sum_prod_type term).symm
    have hmain : asVal (p := p) ι m α (term (rx, ry)) = asVal (p := p) ι m α x + asVal (p := p) ι m α y := by
      rw [hmono, ← hrx_eq, ← hry_eq]
    have hrest_gt : asVal (p := p) ι m α (term (rx, ry)) <
        asVal (p := p) ι m α (∑ ij ∈ Finset.univ.erase (rx, ry), term ij) := by
      have hsub : ∀ S : Finset (Fin p × Fin p),
          (∀ ij ∈ S, asVal (p := p) ι m α (term (rx, ry)) < asVal (p := p) ι m α (term ij)) →
          asVal (p := p) ι m α (term (rx, ry)) < asVal (p := p) ι m α (∑ ij ∈ S, term ij) := fun S hS => by
        induction S using Finset.induction with
        | empty =>
          rw [Finset.sum_empty]
          have hz : asVal (p := p) ι m α 0 = ⊤ := by
            unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
            rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
          rw [hz, hmain, hrx_eq, hry_eq]
          cases h1 : asTermVal (p := p) ι m (asCoeff (p := p) α x rx) rx with
          | top =>
            exfalso
            have hx_top : asVal (p := p) ι m α x = ⊤ := hrx_eq.trans h1
            have : x = 0 := by
              rw [← asCoeff_eq_zero_iff (p := p) α x]
              intro r; exact (asTermVal_eq_top_iff ι m _ r).mp (top_unique (hx_top ▸ asVal_le_term ι m α x r))
            exact hx0 this
          | coe d1 =>
            cases h2 : asTermVal (p := p) ι m (asCoeff (p := p) α y ry) ry with
            | top =>
              exfalso
              have hy_top : asVal (p := p) ι m α y = ⊤ := hry_eq.trans h2
              have : y = 0 := by
                rw [← asCoeff_eq_zero_iff (p := p) α y]
                intro r; exact (asTermVal_eq_top_iff ι m _ r).mp (top_unique (hy_top ▸ asVal_le_term ι m α y r))
              exact hy0 this
            | coe d2 =>
              rw [← WithTop.coe_add]; exact WithTop.coe_lt_top _
        | insert a s has ih =>
          rw [Finset.sum_insert has]
          exact (lt_min (hS a (Finset.mem_insert_self a s))
            (ih fun b hb => hS b (Finset.mem_insert_of_mem hb))).trans_le (asVal_add_ge ι m α _ _)
      refine hsub _ fun ij hij => ?_
      have hne : ij ≠ (rx, ry) := Finset.ne_of_mem_erase hij
      rw [hmain, hmono]
      have hle1 : asVal (p := p) ι m α x ≤ asTermVal (p := p) ι m (asCoeff (p := p) α x ij.1) ij.1 :=
        asVal_le_term ι m α x ij.1
      have hle2 : asVal (p := p) ι m α y ≤ asTermVal (p := p) ι m (asCoeff (p := p) α y ij.2) ij.2 :=
        asVal_le_term ι m α y ij.2
      -- Both `asVal x` and `asVal y` are finite (`≠ ⊤`):
      have hx_fin : ∃ dx : ℤ, asVal (p := p) ι m α x = (dx : ℤ) := by
        cases h : asVal (p := p) ι m α x with
        | top =>
          exfalso; apply hx0; rw [← asCoeff_eq_zero_iff (p := p) α x]
          intro r; exact (asTermVal_eq_top_iff ι m _ r).mp (top_unique (h ▸ asVal_le_term ι m α x r))
        | coe dx => exact ⟨dx, rfl⟩
      have hy_fin : ∃ dy : ℤ, asVal (p := p) ι m α y = (dy : ℤ) := by
        cases h : asVal (p := p) ι m α y with
        | top =>
          exfalso; apply hy0; rw [← asCoeff_eq_zero_iff (p := p) α y]
          intro r; exact (asTermVal_eq_top_iff ι m _ r).mp (top_unique (h ▸ asVal_le_term ι m α y r))
        | coe dy => exact ⟨dy, rfl⟩
      obtain ⟨dx, hdx⟩ := hx_fin
      obtain ⟨dy, hdy⟩ := hy_fin
      by_cases h1 : ij.1 ≠ rx
      · have hlt1 := hrx_min ij.1 h1
        rw [hdx] at hlt1 ⊢; rw [hdy] at hle2 ⊢
        cases hA : asTermVal (p := p) ι m (asCoeff (p := p) α x ij.1) ij.1 with
        | top => rw [WithTop.top_add, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
        | coe a =>
          cases hB : asTermVal (p := p) ι m (asCoeff (p := p) α y ij.2) ij.2 with
          | top => rw [WithTop.add_top, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
          | coe b =>
            rw [hA] at hlt1; rw [hB] at hle2
            rw [← WithTop.coe_add, ← WithTop.coe_add]
            exact WithTop.coe_lt_coe.mpr (add_lt_add_of_lt_of_le (WithTop.coe_lt_coe.mp hlt1) (WithTop.coe_le_coe.mp hle2))
      · push Not at h1
        have h2 : ij.2 ≠ ry := fun e => hne (Prod.ext h1 e)
        have hlt2 := hry_min ij.2 h2
        rw [hdx] at hle1 ⊢; rw [hdy] at hlt2 ⊢
        cases hA : asTermVal (p := p) ι m (asCoeff (p := p) α x ij.1) ij.1 with
        | top => rw [WithTop.top_add, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
        | coe a =>
          cases hB : asTermVal (p := p) ι m (asCoeff (p := p) α y ij.2) ij.2 with
          | top => rw [WithTop.add_top, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
          | coe b =>
            rw [hA] at hle1; rw [hB] at hlt2
            rw [← WithTop.coe_add, ← WithTop.coe_add]
            exact WithTop.coe_lt_coe.mpr (add_lt_add_of_le_of_lt (WithTop.coe_le_coe.mp hle1) (WithTop.coe_lt_coe.mp hlt2))
    rw [hxy_eq, asVal_add_eq_left ι m α hrest_gt, hmain]

/-! ### Artin–Schreier Galois Automorphisms `σ_j : t ↦ t + j` and Galois Norm `N(W) ∈ F` -/

/-- Artin–Schreier Galois automorphism `t ↦ t + j` on `ASRing p α`. -/
noncomputable def asAut [CharP F p] (α : F) (j : ZMod p) : ASRing p α →+* ASRing p α :=
  AdjoinRoot.lift (AdjoinRoot.of (asPoly p α))
    (AdjoinRoot.root (asPoly p α) + (j.val : ASRing p α))
    (by
      have hchar : CharP (ASRing p α) p := by
        have h : Function.Injective (algebraMap F (ASRing p α)) := by
          intro a b hab
          have := congrArg (fun x => asCoeff (p := p) α x ⟨0, hp.out.pos⟩) hab
          simpa [asCoeff_of] using this
        exact charP_of_injective_algebraMap h p
      change Polynomial.eval₂ (AdjoinRoot.of (asPoly p α))
          (AdjoinRoot.root (asPoly p α) + (j.val : ASRing p α)) (X ^ p - X - C α) = 0
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [add_pow_char, root_pow_p]
      have hjp : ((j.val : ASRing p α)) ^ p = (j.val : ASRing p α) := by
        have hnat : ∀ n : ℕ, (n : ASRing p α) ^ p = (n : ASRing p α) := fun n => by
          induction n with
          | zero => simp [zero_pow hp.out.ne_zero]
          | succ n ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]
        exact hnat j.val
      rw [hjp]; ring)

lemma asAut_of [CharP F p] (α : F) (j : ZMod p) (u : F) :
    asAut (p := p) α j (AdjoinRoot.of (asPoly p α) u) = AdjoinRoot.of (asPoly p α) u :=
  AdjoinRoot.lift_of _

lemma asAut_root [CharP F p] (α : F) (j : ZMod p) :
    asAut (p := p) α j (AdjoinRoot.root (asPoly p α)) =
      AdjoinRoot.root (asPoly p α) + (j.val : ASRing p α) :=
  AdjoinRoot.lift_root _

lemma asAut_comp [CharP F p] (α : F) (j k : ZMod p) (x : ASRing p α) :
    asAut (p := p) α j (asAut (p := p) α k x) = asAut (p := p) α (j + k) x := by
  have hchar : CharP (ASRing p α) p := by
    have h : Function.Injective (algebraMap F (ASRing p α)) := by
      intro a b hab
      have := congrArg (fun x => asCoeff (p := p) α x ⟨0, hp.out.pos⟩) hab
      simpa [asCoeff_of] using this
    exact charP_of_injective_algebraMap h p
  rw [← asCoeff_sum (p := p) α x]
  simp only [map_sum, map_mul, map_pow, map_add, map_natCast, asAut_of, asAut_root]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1; congr 1
  have hjk : ((k.val : ASRing p α) + (j.val : ASRing p α)) = ((j + k).val : ASRing p α) := by
    have h1 : (((k.val + j.val : ℕ) : ZMod p)) = ((j + k).val : ZMod p) := by
      simp [add_comm]
    have h2 := congrArg (ZMod.castHom (dvd_refl p) (ASRing p α)) h1
    simpa [map_add, map_natCast] using h2
  rw [add_assoc, add_comm (j.val : ASRing p α), hjk]

lemma asAut_zero [CharP F p] (α : F) (x : ASRing p α) : asAut (p := p) α 0 x = x := by
  rw [← asCoeff_sum (p := p) α x]
  simp only [map_sum, map_mul, map_pow, asAut_of, asAut_root, ZMod.val_zero, Nat.cast_zero, add_zero]

lemma asAut_injective [CharP F p] (α : F) (j : ZMod p) : Function.Injective (asAut (p := p) α j) := by
  intro x y h
  have h1 := congrArg (asAut (p := p) α (-j)) h
  rwa [asAut_comp, asAut_comp, neg_add_cancel, asAut_zero, asAut_zero] at h1

/-- Fixed elements of `asAut 1` lie in `F` (i.e. `AdjoinRoot.of`). -/
theorem exists_of_asAut_one_fixed [CharP F p] (α : F) {x : ASRing p α}
    (hfix : asAut (p := p) α 1 x = x) :
    ∃ u : F, x = AdjoinRoot.of (asPoly p α) u := by
  refine ⟨asCoeff (p := p) α x ⟨0, hp.out.pos⟩, ?_⟩
  by_contra hne
  have hex : ∃ r : Fin p, 1 ≤ r.1 ∧ asCoeff (p := p) α x r ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne
    conv_lhs => rw [← asCoeff_sum (p := p) α x]
    rw [Finset.sum_eq_single ⟨0, hp.out.pos⟩]
    · simp
    · intro r _ hr
      have hpos : 1 ≤ r.1 := Nat.pos_of_ne_zero (fun h0 => hr (Fin.ext h0))
      rw [hall r hpos, map_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  let S : Finset (Fin p) := Finset.univ.filter fun r => 1 ≤ r.1 ∧ asCoeff (p := p) α x r ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨r, hr1, hr2⟩ := hex; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr1, hr2⟩⟩
  obtain ⟨d, hd_S, hd_max⟩ := Finset.exists_max_image S (fun r => r.1) hS
  have hd_pos : 1 ≤ d.1 := (Finset.mem_filter.mp hd_S).2.1
  have hd_ne : asCoeff (p := p) α x d ≠ 0 := (Finset.mem_filter.mp hd_S).2.2
  have hgt_zero : ∀ r : Fin p, d.1 < r.1 → asCoeff (p := p) α x r = 0 := fun r hr => by
    by_contra hr0
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega, hr0⟩
    have := hd_max r hrS; omega
  let dm1 : Fin p := ⟨d.1 - 1, by have := d.2; omega⟩
  have h1val : ((1 : ZMod p).val : ASRing p α) = 1 := by
    rw [ZMod.val_one]; exact Nat.cast_one
  have hdiff0 : asCoeff (p := p) α (asAut (p := p) α 1 x - x) dm1 = 0 := by
    rw [hfix, sub_self, asCoeff_zero]
  have hdiff_eq : asAut (p := p) α 1 x - x =
      ∑ r : Fin p, AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α x r) *
        ((AdjoinRoot.root (asPoly p α) + 1) ^ r.1 - (AdjoinRoot.root (asPoly p α)) ^ r.1) := by
    conv_lhs => rw [← asCoeff_sum (p := p) α x]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, asAut_of, asAut_root, h1val]; ring
  have hbinom : ∀ r : Fin p,
      asCoeff (p := p) α (AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α x r) *
        ((AdjoinRoot.root (asPoly p α) + 1) ^ r.1 - (AdjoinRoot.root (asPoly p α)) ^ r.1)) dm1 =
      if r = d then (d.1 : F) * asCoeff (p := p) α x d else 0 := fun r => by
    have hexp : (AdjoinRoot.root (asPoly p α) + 1) ^ r.1 - (AdjoinRoot.root (asPoly p α)) ^ r.1 =
        ∑ k ∈ Finset.range r.1, AdjoinRoot.of (asPoly p α) ((r.1.choose k : ℕ) : F) *
          (AdjoinRoot.root (asPoly p α)) ^ k := by
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_pow, mul_one,
        mul_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun k _ => by simp [map_natCast, mul_comm]
    rw [hexp, Finset.mul_sum]
    have hlin : ∀ (s : Finset ℕ) (f : ℕ → ASRing p α),
        asCoeff (p := p) α (∑ k ∈ s, f k) dm1 = ∑ k ∈ s, asCoeff (p := p) α (f k) dm1 := fun s f => by
      induction s using Finset.induction with
      | empty => simp [asCoeff_zero]
      | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, asCoeff_add, ih]
    rw [hlin]
    by_cases hrd : r = d
    · subst hrd
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single (r.1 - 1)]
      · rw [← mul_assoc, ← map_mul, asCoeff_of_mul_root_pow (k := dm1), ite_eq_left rfl]
        have hch : r.1.choose (r.1 - 1) = r.1 := by
          have := Nat.choose_symm hd_pos
          rw [this, Nat.choose_one_right]
        rw [hch, mul_comm]
      · intro k hk hkne
        have hlt : k < p := lt_trans (Finset.mem_range.mp hk) r.2
        rw [← mul_assoc, ← map_mul, asCoeff_of_mul_root_pow (k := ⟨k, hlt⟩)]
        exact ite_eq_right (fun he => hkne (congrArg Fin.val he).symm)
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hrd]
      by_cases hgt : d.1 < r.1
      · refine Finset.sum_eq_zero fun k _ => ?_
        rw [hgt_zero r hgt, map_zero, zero_mul, asCoeff_zero]
      · refine Finset.sum_eq_zero fun k hk => ?_
        have hkr : k < r.1 := Finset.mem_range.mp hk
        have hlt : k < p := lt_trans hkr r.2
        have hk_ne : k ≠ d.1 - 1 := by
          have : r.1 < d.1 := lt_of_le_of_ne (not_lt.mp hgt) (fun e => hrd (Fin.ext e))
          omega
        rw [← mul_assoc, ← map_mul, asCoeff_of_mul_root_pow (k := ⟨k, hlt⟩)]
        exact ite_eq_right (fun he => hk_ne (congrArg Fin.val he).symm)
  have hsum_coeff : asCoeff (p := p) α (asAut (p := p) α 1 x - x) dm1 =
      (d.1 : F) * asCoeff (p := p) α x d := by
    rw [hdiff_eq]
    have hlin : ∀ (s : Finset (Fin p)) (f : Fin p → ASRing p α),
        asCoeff (p := p) α (∑ r ∈ s, f r) dm1 = ∑ r ∈ s, asCoeff (p := p) α (f r) dm1 := fun s f => by
      induction s using Finset.induction with
      | empty => simp [asCoeff_zero]
      | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, asCoeff_add, ih]
    rw [hlin]
    simp_rw [hbinom]
    simp
  rw [hsum_coeff] at hdiff0
  have hd_cast_ne : (d.1 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ d.1 := (CharP.cast_eq_zero_iff F p d.1).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    have := d.2; omega
  exact mul_ne_zero hd_cast_ne hd_ne hdiff0

/-- Galois norm of `x ∈ ASRing p α` lies in `F` and satisfies `AdjoinRoot.of N = ∏ j, asAut j x`. -/
theorem exists_asNorm [CharP F p] (α : F) (x : ASRing p α) :
    ∃ N : F, AdjoinRoot.of (asPoly p α) N = ∏ j : ZMod p, asAut (p := p) α j x := by
  have hfix : asAut (p := p) α 1 (∏ j : ZMod p, asAut (p := p) α j x) =
      ∏ j : ZMod p, asAut (p := p) α j x := by
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun j => ?_
    exact asAut_comp α 1 j x
  obtain ⟨N, hN⟩ := exists_of_asAut_one_fixed α hfix
  exact ⟨N, hN.symm⟩

/-- `asAut j` preserves `asVal` (in fact `asVal (asAut j x) = asVal x`). -/
lemma asVal_asAut [CharP F p] (ι : F →ₐ[L] LaurentSeries L) {m : ℕ}
    (hm_pos : 0 < m) (hm_ndvd : ¬ p ∣ m)
    {α : F} (hα : (ι α).orderTop = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (j : ZMod p) (x : ASRing p α) :
    asVal (p := p) ι m α (asAut (p := p) α j x) = asVal (p := p) ι m α x := by
  let V := asMultiPoleVal (p := p) ι hm_pos hm_ndvd hα
  have hle : ∀ k : ZMod p, ∀ y : ASRing p α,
      V.val y ≤ V.val (asAut (p := p) α k y) := fun k y => by
    have hval_t : V.val (AdjoinRoot.root (asPoly p α)) = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
      have hp2 : 1 < p := hp.out.one_lt
      have h := asVal_of_mul_root_pow (p := p) ι m α 1 ⟨1, hp2⟩
      simp only [map_one, pow_one, one_mul] at h
      change asVal (p := p) ι m α (AdjoinRoot.root (asPoly p α)) = _
      rw [h]; unfold asTermVal; rw [map_one, HahnSeries.orderTop_one]; simp
    have hval_tj : V.val (AdjoinRoot.root (asPoly p α) + (k.val : ASRing p α)) =
        ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
      have h0 : ((0 : ℤ) : WithTop ℤ) ≤ V.val (k.val : ASRing p α) := by
        have hk : (k.val : ASRing p α) = AdjoinRoot.of (asPoly p α) (k.val : F) *
            (AdjoinRoot.root (asPoly p α)) ^ (0 : Fin p).1 := by
          rw [map_natCast, Fin.val_zero, pow_zero, mul_one]
        change ((0 : ℤ) : WithTop ℤ) ≤ asVal (p := p) ι m α (k.val : ASRing p α)
        rw [hk, asVal_of_mul_root_pow]
        unfold asTermVal
        by_cases hk0 : (k.val : F) = 0
        · rw [hk0, map_zero, HahnSeries.orderTop_zero]; exact le_top
        · have hord : (ι (k.val : F)).orderTop = ((0 : ℤ) : WithTop ℤ) := by
            have h1 : ι (k.val : F) = HahnSeries.C (k.val : L) := by
              rw [map_natCast, map_natCast]
            rw [h1, HahnSeries.C_apply, HahnSeries.orderTop_single]
            intro h0; apply hk0
            have h2 := congrArg (algebraMap L F) h0
            rwa [map_natCast, map_zero] at h2
          rw [hord]; simp
      have hlt : V.val (AdjoinRoot.root (asPoly p α)) < V.val (k.val : ASRing p α) := by
        rw [hval_t]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) h0
      rw [← hval_t]
      exact asVal_add_eq_left ι m α hlt
    have hval_pow : ∀ r : ℕ, V.val ((AdjoinRoot.root (asPoly p α) + (k.val : ASRing p α)) ^ r) =
        ((-(m : ℤ) * (r : ℤ) : ℤ) : WithTop ℤ) := fun r => by
      induction r with
      | zero => simp [V.val_one]
      | succ r ih =>
        rw [pow_succ, V.val_mul, ih, hval_tj, ← WithTop.coe_add]
        congr 1; push_cast; ring
    have hterm_ge : ∀ r : Fin p,
        V.val y ≤ V.val (AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α y r) *
          (AdjoinRoot.root (asPoly p α) + (k.val : ASRing p α)) ^ r.1) := fun r => by
      rw [V.val_mul, hval_pow]
      have hof : V.val (AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α y r)) =
          asTermVal (p := p) ι m (asCoeff (p := p) α y r) ⟨0, hp.out.pos⟩ := by
        have h := asVal_of_mul_root_pow (p := p) ι m α (asCoeff (p := p) α y r) ⟨0, hp.out.pos⟩
        change asVal (p := p) ι m α _ = _
        simpa using h
      rw [hof]
      have hcomb : asTermVal (p := p) ι m (asCoeff (p := p) α y r) ⟨0, hp.out.pos⟩ +
          ((-(m : ℤ) * (r.1 : ℤ) : ℤ) : WithTop ℤ) =
          asTermVal (p := p) ι m (asCoeff (p := p) α y r) r := by
        unfold asTermVal
        cases (ι (asCoeff (p := p) α y r)).orderTop with
        | top => simp
        | coe d => rw [← WithTop.coe_add]; congr 1; ring
      rw [hcomb]
      exact asVal_le_term ι m α y r
    have hsum_ge : ∀ s : Finset (Fin p),
        V.val y ≤ V.val (∑ r ∈ s, AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α y r) *
          (AdjoinRoot.root (asPoly p α) + (k.val : ASRing p α)) ^ r.1) := fun s => by
      induction s using Finset.induction with
      | empty => rw [Finset.sum_empty, V.val_zero]; exact le_top
      | insert a t hat ih =>
        rw [Finset.sum_insert hat]
        exact (le_min (hterm_ge a) ih).trans (V.val_add_ge _ _)
    have hrew : asAut (p := p) α k y = ∑ r : Fin p,
        AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α y r) *
          (AdjoinRoot.root (asPoly p α) + (k.val : ASRing p α)) ^ r.1 := by
      conv_lhs => rw [← asCoeff_sum (p := p) α y]
      simp only [map_sum, map_mul, map_pow, asAut_of, asAut_root]
    rw [hrew]; exact hsum_ge Finset.univ
  apply le_antisymm
  · have h2 := hle (-j) (asAut (p := p) α j x)
    rwa [asAut_comp, neg_add_cancel, asAut_zero] at h2
  · exact hle j x

end ArtinSchreierValuation

/-! ### Exact Artin–Schreier Riemann–Roch Direct-Sum Dimension Identity -/

/-- For odd prime `p`, `¬ p ∣ m`, and `M ≥ m * (p - 1) + p`,
`∑_{r < p} ⌊(M - m * r) / p⌋ = M - (m + 1) * ((p - 1) / 2)`. -/
theorem artinSchreier_rr_dim_sum {p m M : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hm_ndvd : ¬ p ∣ m) (hM : m * (p - 1) + p ≤ M) :
    ∑ r : Fin p, (M - m * r.1) / p = M - (m + 1) * ((p - 1) / 2) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hp_even : 2 ∣ p - 1 := by obtain ⟨k, rfl⟩ := hp_odd; exact ⟨k, by omega⟩
  have h2div : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' hp_even
  have hm_unit : IsUnit (m : ZMod p) := by
    rw [isUnit_iff_ne_zero]
    intro h0; exact hm_ndvd ((ZMod.natCast_eq_zero_iff m p).mp h0)
  -- Bijection `r ↦ (M - m * r) mod p` on `ZMod p`!
  let e : Fin p ≃ ZMod p :=
    { toFun := fun r => (r.1 : ZMod p)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun r => Fin.ext (ZMod.val_natCast_of_lt r.2)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  let f : ZMod p ≃ ZMod p :=
    (Equiv.mulLeft₀ (-(m : ZMod p)) (neg_ne_zero.mpr hm_unit.ne_zero)).trans (Equiv.addLeft (M : ZMod p))
  have hmod_eq : ∀ r : Fin p, (M - m * r.1) % p = (f (r.1 : ZMod p)).val := fun r => by
    have hle : m * r.1 ≤ M := by
      have hr : r.1 ≤ p - 1 := by have := r.2; omega
      have : m * r.1 ≤ m * (p - 1) := Nat.mul_le_mul_left m hr
      omega
    have hcast : ((M - m * r.1 : ℕ) : ZMod p) = f (r.1 : ZMod p) := by
      rw [Nat.cast_sub hle, Nat.cast_mul]
      change (M : ZMod p) - (m : ZMod p) * (r.1 : ZMod p) = (M : ZMod p) + (-(m : ZMod p)) * (r.1 : ZMod p)
      ring
    rw [← hcast, ZMod.val_natCast]
  have hsum_mod : ∑ r : Fin p, (M - m * r.1) % p = p * ((p - 1) / 2) := by
    have h1 : ∑ r : Fin p, (M - m * r.1) % p = ∑ z : ZMod p, z.val := by
      calc ∑ r : Fin p, (M - m * r.1) % p
          = ∑ r : Fin p, (f (r.1 : ZMod p)).val := Finset.sum_congr rfl fun r _ => hmod_eq r
        _ = ∑ z : ZMod p, (f z).val := Fintype.sum_equiv e _ _ fun _ => rfl
        _ = ∑ z : ZMod p, z.val := Fintype.sum_equiv f _ _ fun _ => rfl
    rw [h1]
    have h2 : ∑ z : ZMod p, z.val = ∑ k ∈ Finset.range p, k := by
      calc ∑ z : ZMod p, z.val
          = ∑ r : Fin p, r.1 := Fintype.sum_equiv e.symm _ _ fun _ => rfl
        _ = ∑ k ∈ Finset.range p, k := Fin.sum_univ_eq_sum_range (fun k => k) p
    rw [h2]
    have hgauss := Finset.sum_range_id_mul_two p
    nlinarith
  have hsum_r : ∑ r : Fin p, r.1 = p * ((p - 1) / 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k) p]
    have hgauss := Finset.sum_range_id_mul_two p
    nlinarith
  have hsum_div : p * ∑ r : Fin p, (M - m * r.1) / p + ∑ r : Fin p, (M - m * r.1) % p =
      ∑ r : Fin p, (M - m * r.1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => Nat.div_add_mod _ _
  have hsum_sub : ∑ r : Fin p, (M - m * r.1) + m * ∑ r : Fin p, r.1 = p * M := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have : ∀ r : Fin p, (M - m * r.1) + m * r.1 = M := fun r => by
      have hr : r.1 ≤ p - 1 := by have := r.2; omega
      have : m * r.1 ≤ m * (p - 1) := Nat.mul_le_mul_left m hr
      omega
    simp_rw [this]
    simp
  rw [hsum_mod] at hsum_div
  rw [hsum_r] at hsum_sub
  have hle_M : (m + 1) * ((p - 1) / 2) ≤ M := by
    have h1 : (p - 1) / 2 ≤ p - 1 := Nat.div_le_self _ _
    have h2 : m * ((p - 1) / 2) ≤ m * (p - 1) := Nat.mul_le_mul_left m h1
    rw [add_mul, one_mul]; omega
  have hmul_eq : p * ∑ r : Fin p, (M - m * r.1) / p = p * (M - (m + 1) * ((p - 1) / 2)) := by
    have : p * (M - (m + 1) * ((p - 1) / 2)) + p * ((m + 1) * ((p - 1) / 2)) = p * M := by
      rw [← mul_add, Nat.sub_add_cancel hle_M]
    nlinarith
  exact Nat.eq_of_mul_eq_mul_left hp_pos hmul_eq



/-! ### 6B-2. Local Laurent Embeddings `ιRing P`, `ιField P`, Product Formula, Divisibility, & `frobQ` Descent -/

section LocalLaurentAndProductFormula

open Polynomial

local instance instIsDomainEllipticCoordRingOne {K : Type*} [Field K] {a b : K} :
    IsDomain (EllipticCoordRing K 1 a b) :=
  EllipticCoordRing.isDomain_of_ne_zero one_ne_zero

/-- Universal `K`-algebra hom `EllipticCoordRing K 1 a b →ₐ[K] R` sending `(X, Y) ↦ (x, y)`
for any `(x, y)` on `y^2 = x^3 + a x + b` in a `K`-algebra `R`. -/
noncomputable def ellLift {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {a b : K} {x y : R}
    (hxy : y ^ 2 = x ^ 3 + algebraMap K R a * x + algebraMap K R b) :
    EllipticCoordRing K 1 a b →ₐ[K] R where
  toFun u := Polynomial.aeval x u.fst + y * Polynomial.aeval x u.snd
  map_one' := by
    change Polynomial.aeval x (1 : K[X]) + y * Polynomial.aeval x (0 : K[X]) = 1
    simp
  map_mul' u v := by
    change Polynomial.aeval x (u.fst * v.fst + EllipticCoordRing.H 1 a b * u.snd * v.snd) +
        y * Polynomial.aeval x (u.fst * v.snd + u.snd * v.fst) =
      (Polynomial.aeval x u.fst + y * Polynomial.aeval x u.snd) *
      (Polynomial.aeval x v.fst + y * Polynomial.aeval x v.snd)
    have hH : Polynomial.aeval x (EllipticCoordRing.H 1 a b) = y ^ 2 := by
      unfold EllipticCoordRing.H
      simp only [map_one, one_mul, map_add, map_mul, map_pow, aeval_X, aeval_C]
      exact hxy.symm
    simp only [map_add, map_mul, hH]; ring
  map_zero' := by
    change Polynomial.aeval x (0 : K[X]) + y * Polynomial.aeval x (0 : K[X]) = 0
    simp
  map_add' u v := by
    change Polynomial.aeval x (u.fst + v.fst) + y * Polynomial.aeval x (u.snd + v.snd) =
      (Polynomial.aeval x u.fst + y * Polynomial.aeval x u.snd) +
      (Polynomial.aeval x v.fst + y * Polynomial.aeval x v.snd)
    simp only [map_add]; ring
  commutes' r := by
    change Polynomial.aeval x (C r) + y * Polynomial.aeval x (0 : K[X]) = algebraMap K R r
    simp

lemma ellLift_X {K R : Type*} [Field K] [CommRing R] [Algebra K R] {a b : K} {x y : R}
    (hxy : y ^ 2 = x ^ 3 + algebraMap K R a * x + algebraMap K R b) :
    ellLift hxy ⟨X, 0⟩ = x := by
  change Polynomial.aeval x (X : K[X]) + y * Polynomial.aeval x (0 : K[X]) = x; simp

lemma ellLift_Y {K R : Type*} [Field K] [CommRing R] [Algebra K R] {a b : K} {x y : R}
    (hxy : y ^ 2 = x ^ 3 + algebraMap K R a * x + algebraMap K R b) :
    ellLift hxy ⟨0, 1⟩ = y := by
  change Polynomial.aeval x (0 : K[X]) + y * Polynomial.aeval x (1 : K[X]) = y; simp

/-- The universal Laurent point `P_u = (xO, yO)` on `y^2 = x^3 + a x + b` over `LaurentSeries K`. -/
lemma ptO_nonsingular {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K) :
    (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Nonsingular
      (xO a b) (yO a b) := by
  rw [shortWeierstrass_nonsingular_iff]
  refine ⟨yO_sq a b, Or.inr ?_⟩
  have h2_ne : (2 : LaurentSeries K) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : LaurentSeries K => f.coeff 0) h0
    have h2' : ((2 : LaurentSeries K)).coeff 0 = (2 : K) := by
      have hC2 : (2 : LaurentSeries K) = HahnSeries.C (2 : K) := (map_ofNat (HahnSeries.C (Γ := ℤ)) 2).symm
      rw [hC2, HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl]
    rw [h2', HahnSeries.coeff_zero] at h1
    exact h2 h1
  have hy_ne : yO a b ≠ 0 := fun h0 => by
    have := yO_orderTop a b
    rw [h0, HahnSeries.orderTop_zero] at this
    exact WithTop.top_ne_coe this
  exact mul_ne_zero h2_ne hy_ne

noncomputable def ptO {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K) :
    (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (xO a b) (yO a b) (ptO_nonsingular h2 a b)

/-- Local Laurent point `P_u + P` in `E(K((u)))` for any `P ∈ E(K)`. -/
noncomputable def laurentPt {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Point :=
  ptO h2 a b + shortWeierstrassPointMap (HahnSeries.C : K →+* LaurentSeries K) a b P

lemma laurentPt_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K) :
    laurentPt h2 (0 : (shortWeierstrass a b).toAffine.Point) = ptO h2 a b := by
  unfold laurentPt; rw [map_zero, add_zero]

lemma laurentPt_some_spec {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b xS yS : K}
    (hS : (shortWeierstrass a b).toAffine.Nonsingular xS yS) :
    ∃ (X' Y' : LaurentSeries K)
      (hns' : (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Nonsingular X' Y'),
      laurentPt h2 (WeierstrassCurve.Affine.Point.some xS yS hS) =
        WeierstrassCurve.Affine.Point.some X' Y' hns' ∧
      (yS ≠ 0 → (X' - HahnSeries.C xS).orderTop = ((1 : ℤ) : WithTop ℤ)) ∧
      (yS = 0 → (X' - HahnSeries.C xS).orderTop = ((2 : ℤ) : WithTop ℤ)) ∧
      (((1 : ℤ) : WithTop ℤ) ≤ (Y' - HahnSeries.C yS).orderTop) ∧
      (yS = 0 → (Y' - HahnSeries.C yS).orderTop = ((1 : ℤ) : WithTop ℤ)) := by
  have hS_iff := (shortWeierstrass_nonsingular_iff a b xS yS).mp hS
  obtain ⟨hne, hx1, hx2, hy1, hy2⟩ := add_const_laurent_orders h2 hS_iff.1 hS_iff.2
    (yO_sq a b) (xO_orderTop a b) (yO_orderTop a b)
  have hadd : laurentPt h2 (WeierstrassCurve.Affine.Point.some xS yS hS) =
      WeierstrassCurve.Affine.Point.some (xO a b) (yO a b) (ptO_nonsingular h2 a b) +
      WeierstrassCurve.Affine.Point.some (HahnSeries.C xS) (HahnSeries.C yS)
        ((shortWeierstrass_nonsingular_map_iff (HahnSeries.C : K →+* LaurentSeries K) a b xS yS).mpr hS) := rfl
  rw [hadd, WeierstrassCurve.Affine.Point.add_of_X_ne hne]
  have hsl : (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.slope
      (xO a b) (HahnSeries.C xS) (yO a b) (HahnSeries.C yS) =
      (yO a b - HahnSeries.C yS) / (xO a b - HahnSeries.C xS) := by
    unfold WeierstrassCurve.Affine.slope; rw [ite_eq_right hne]
  refine ⟨_, _, _, rfl, ?_, ?_, ?_, ?_⟩
  · simpa only [shortWeierstrass_addX, hsl] using hx1
  · simpa only [shortWeierstrass_addX, hsl] using hx2
  · simpa only [shortWeierstrass_addY, shortWeierstrass_addX, hsl] using hy1
  · simpa only [shortWeierstrass_addY, shortWeierstrass_addX, hsl] using hy2

lemma laurentPt_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    laurentPt h2 P ≠ 0 := by
  cases P with
  | zero =>
    change laurentPt h2 0 ≠ 0
    rw [laurentPt_zero]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
  | some xS yS hS =>
    obtain ⟨X', Y', hns', hEq, _⟩ := laurentPt_some_spec h2 hS
    rw [hEq]; exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- Coordinates `(xP, yP)` of `laurentPt h2 P`. -/
noncomputable def laurentPtX {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) : LaurentSeries K :=
  match laurentPt h2 P with
  | 0 => 0
  | WeierstrassCurve.Affine.Point.some x _ _ => x

noncomputable def laurentPtY {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) : LaurentSeries K :=
  match laurentPt h2 P with
  | 0 => 0
  | WeierstrassCurve.Affine.Point.some _ y _ => y

lemma laurentPt_eq_some {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    ∃ hns : (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Nonsingular
        (laurentPtX h2 P) (laurentPtY h2 P),
      laurentPt h2 P = WeierstrassCurve.Affine.Point.some (laurentPtX h2 P) (laurentPtY h2 P) hns := by
  have hne := laurentPt_ne_zero h2 P
  unfold laurentPtX laurentPtY
  cases h : laurentPt h2 P with
  | zero => exact absurd h hne
  | some x y hns => exact ⟨hns, rfl⟩

lemma laurentPt_zero_coords {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K) :
    laurentPtX h2 (0 : (shortWeierstrass a b).toAffine.Point) = xO a b ∧
    laurentPtY h2 (0 : (shortWeierstrass a b).toAffine.Point) = yO a b := by
  unfold laurentPtX laurentPtY
  rw [laurentPt_zero]; exact ⟨rfl, rfl⟩

lemma laurentPt_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    (laurentPtY h2 P) ^ 2 = (laurentPtX h2 P) ^ 3 +
      algebraMap K (LaurentSeries K) a * laurentPtX h2 P + algebraMap K (LaurentSeries K) b := by
  obtain ⟨hns, _⟩ := laurentPt_eq_some h2 P
  rw [algebraMap_laurent_eq_C, algebraMap_laurent_eq_C]
  exact (shortWeierstrass_equation_iff _ _ _ _).mp hns.1

/-- Local Laurent embedding on the coordinate ring: `ιRing h2 P : EllipticCoordRing K 1 a b →ₐ[K] LaurentSeries K`. -/
noncomputable def ιRing {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    EllipticCoordRing K 1 a b →ₐ[K] LaurentSeries K :=
  ellLift (laurentPt_eq h2 P)

lemma ιRing_X {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    ιRing h2 P ⟨X, 0⟩ = laurentPtX h2 P :=
  ellLift_X (laurentPt_eq h2 P)

lemma ιRing_Y {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    ιRing h2 P ⟨0, 1⟩ = laurentPtY h2 P :=
  ellLift_Y (laurentPt_eq h2 P)

/-- At `P = 0` (`O`), `orderTop (ιRing 0 u) = -(degInf u)` for every nonzero `u ∈ E0`! -/
lemma ιRing_zero_orderTop {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    {u : EllipticCoordRing K 1 a b} (hu : u ≠ 0) :
    (ιRing h2 (0 : (shortWeierstrass a b).toAffine.Point) u).orderTop =
      (-((EllipticCoordRing.normPoly u).natDegree : ℤ) : WithTop ℤ) := by
  have hpoly : ∀ f : K[X], f ≠ 0 →
      (Polynomial.aeval (xO a b) f).orderTop = ((-(2 * (f.natDegree : ℤ)) : ℤ) : WithTop ℤ) := by
    intro f hf
    have hX := xO_orderTop a b
    have hsum_eq : Polynomial.aeval (xO a b) f =
        HahnSeries.C f.leadingCoeff * (xO a b) ^ f.natDegree +
        ∑ k ∈ f.support.erase f.natDegree, HahnSeries.C (f.coeff k) * (xO a b) ^ k := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow f]
      rw [map_sum]
      have hmem : f.natDegree ∈ f.support := Polynomial.natDegree_mem_support_of_ne_zero hf
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      · rw [map_mul, aeval_C, algebraMap_laurent_eq_C, map_pow, aeval_X, Polynomial.leadingCoeff]
      · refine Finset.sum_congr rfl fun k _ => by
          rw [map_mul, aeval_C, algebraMap_laurent_eq_C, map_pow, aeval_X]
    have hlead : (HahnSeries.C f.leadingCoeff * (xO a b) ^ f.natDegree).orderTop =
        ((-(2 * (f.natDegree : ℤ)) : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_mul, orderTop_C_of_ne (Polynomial.leadingCoeff_ne_zero.mpr hf),
        orderTop_pow_of_eq hX, ← WithTop.coe_add]
      congr 1; ring
    have hrest : ∀ S : Finset ℕ, (∀ k ∈ S, k < f.natDegree) →
        ((-(2 * (f.natDegree : ℤ)) : ℤ) : WithTop ℤ) <
          (∑ k ∈ S, HahnSeries.C (f.coeff k) * (xO a b) ^ k).orderTop := fun S hS => by
      induction S using Finset.induction with
      | empty => rw [Finset.sum_empty, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top _
      | insert k t hkt ih =>
        rw [Finset.sum_insert hkt]
        refine orderTop_add_gt_of ?_ (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))
        have hk := hS k (Finset.mem_insert_self k t)
        rw [HahnSeries.orderTop_mul, orderTop_pow_of_eq hX]
        calc ((-(2 * (f.natDegree : ℤ)) : ℤ) : WithTop ℤ)
            < ((0 : ℤ) : WithTop ℤ) + ((k : ℤ) * (-2 : ℤ) : ℤ) := by
              rw [← WithTop.coe_add]; exact WithTop.coe_lt_coe.mpr (by omega)
          _ ≤ (HahnSeries.C (f.coeff k) : LaurentSeries K).orderTop + _ :=
              add_le_add (orderTop_C_ge_zero _) le_rfl
    have hlt_rest : (HahnSeries.C f.leadingCoeff * (xO a b) ^ f.natDegree).orderTop <
        (∑ k ∈ f.support.erase f.natDegree, HahnSeries.C (f.coeff k) * (xO a b) ^ k).orderTop := by
      rw [hlead]
      refine hrest _ fun k hk => ?_
      have hle := Polynomial.le_natDegree_of_mem_supp k (Finset.mem_of_mem_erase hk)
      exact lt_of_le_of_ne hle (Finset.ne_of_mem_erase hk)
    rw [hsum_eq, HahnSeries.orderTop_add_eq_left hlt_rest, hlead]
  have hval : ιRing h2 (0 : (shortWeierstrass a b).toAffine.Point) u =
      Polynomial.aeval (xO a b) u.fst + yO a b * Polynomial.aeval (xO a b) u.snd := by
    unfold ιRing ellLift
    change Polynomial.aeval (laurentPtX h2 0) u.fst + laurentPtY h2 0 * Polynomial.aeval (laurentPtX h2 0) u.snd = _
    rw [(laurentPt_zero_coords h2 a b).1, (laurentPt_zero_coords h2 a b).2]
  rw [hval]
  have hN_ne : EllipticCoordRing.normPoly u ≠ 0 :=
    mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero u).mp hu
  have hdeg := EllipticCoordRing.normPoly_degree_eq_max one_ne_zero u
  rw [Polynomial.degree_eq_natDegree hN_ne] at hdeg
  by_cases hf : u.fst = 0
  · by_cases hg : u.snd = 0
    · exfalso; exact hu (EllipticCoordRing.ext hf hg)
    · rw [hf, map_zero, zero_add, HahnSeries.orderTop_mul, yO_orderTop, hpoly u.snd hg, ← WithTop.coe_add]
      simp only [hf, hg, ↓reduceIte, bot_le, max_eq_right] at hdeg
      have hnd : (EllipticCoordRing.normPoly u).natDegree = 2 * u.snd.natDegree + 3 :=
        WithBot.coe_injective hdeg
      rw [hnd]; congr 1; push_cast; ring
  · by_cases hg : u.snd = 0
    · rw [hg, map_zero, mul_zero, add_zero, hpoly u.fst hf]
      simp only [hf, hg, ↓reduceIte, bot_le, max_eq_left] at hdeg
      have hnd : (EllipticCoordRing.normPoly u).natDegree = 2 * u.fst.natDegree :=
        WithBot.coe_injective hdeg
      rw [hnd]; push_cast; rfl
    · have hf_ord := hpoly u.fst hf
      have hg_ord : (yO a b * Polynomial.aeval (xO a b) u.snd).orderTop =
          ((-(2 * (u.snd.natDegree : ℤ) + 3) : ℤ) : WithTop ℤ) := by
        rw [HahnSeries.orderTop_mul, yO_orderTop, hpoly u.snd hg, ← WithTop.coe_add]
        congr 1; ring
      simp only [hf, hg, ↓reduceIte] at hdeg
      rcases lt_or_gt_of_ne (by omega : 2 * u.fst.natDegree ≠ 2 * u.snd.natDegree + 3) with hlt | hgt
      · have hnd : (EllipticCoordRing.normPoly u).natDegree = 2 * u.snd.natDegree + 3 :=
          WithBot.coe_injective (hdeg.trans (max_eq_right (WithBot.coe_le_coe.mpr hlt.le)))
        have hlt_ord : (yO a b * Polynomial.aeval (xO a b) u.snd).orderTop <
            (Polynomial.aeval (xO a b) u.fst).orderTop := by
          rw [hf_ord, hg_ord]; exact WithTop.coe_lt_coe.mpr (by omega)
        rw [add_comm, HahnSeries.orderTop_add_eq_left hlt_ord, hg_ord, hnd]
        push_cast; rfl
      · have hnd : (EllipticCoordRing.normPoly u).natDegree = 2 * u.fst.natDegree :=
          WithBot.coe_injective (hdeg.trans (max_eq_left (WithBot.coe_le_coe.mpr hgt.le)))
        have hlt_ord : (Polynomial.aeval (xO a b) u.fst).orderTop <
            (yO a b * Polynomial.aeval (xO a b) u.snd).orderTop := by
          rw [hf_ord, hg_ord]; exact WithTop.coe_lt_coe.mpr (by omega)
        rw [HahnSeries.orderTop_add_eq_left hlt_ord, hf_ord, hnd]
        push_cast; rfl

/-- `ιRing h2 P` is ALWAYS injective (for both `P = 0` and affine `P = (xS, yS)`). -/
lemma ιRing_injective {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    Function.Injective (ιRing h2 P) := by
  rw [injective_iff_map_eq_zero]
  intro u hu0
  by_contra hu
  cases P with
  | zero =>
    change ιRing h2 0 u = 0 at hu0
    have hord := ιRing_zero_orderTop h2 hu
    rw [hu0, HahnSeries.orderTop_zero] at hord
    exact WithTop.top_ne_coe hord
  | some xS yS hS =>
    obtain ⟨X', Y', hns', hEq, hx1, hx2, _, _⟩ := laurentPt_some_spec h2 hS
    have hX' : laurentPtX h2 (WeierstrassCurve.Affine.Point.some xS yS hS) = X' := by
      unfold laurentPtX; rw [hEq]
    have hY' : laurentPtY h2 (WeierstrassCurve.Affine.Point.some xS yS hS) = Y' := by
      unfold laurentPtY; rw [hEq]
    have hnorm0 : Polynomial.aeval X' (EllipticCoordRing.normPoly u) = 0 := by
      have hH : Polynomial.aeval X' (EllipticCoordRing.H 1 a b) = Y' ^ 2 := by
        unfold EllipticCoordRing.H
        simp only [map_one, one_mul, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_laurent_eq_C]
        exact ((shortWeierstrass_equation_iff _ _ _ _).mp hns'.1).symm
      have h1 : Polynomial.aeval X' u.fst + Y' * Polynomial.aeval X' u.snd = 0 := by
        simpa [ιRing, ellLift, hX', hY'] using hu0
      unfold EllipticCoordRing.normPoly
      simp only [map_sub, map_pow, map_mul, hH]
      linear_combination (Polynomial.aeval X' u.fst - Y' * Polynomial.aeval X' u.snd) * h1
    have hN_ne : EllipticCoordRing.normPoly u ≠ 0 :=
      mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero u).mp hu
    let M : K[X] := (EllipticCoordRing.normPoly u).comp (X + C xS)
    have hM_ne : M ≠ 0 := by
      intro h0
      apply hN_ne
      have hcomp := congrArg (fun q : K[X] => q.comp (X - C xS)) h0
      rw [Polynomial.zero_comp, Polynomial.comp_assoc] at hcomp
      have hid : (X + C xS).comp (X - C xS) = X := by simp
      rw [hid, Polynomial.comp_X] at hcomp
      exact hcomp
    have hM_eval : Polynomial.aeval (X' - HahnSeries.C xS) M = 0 := by
      dsimp only [M]
      rw [Polynomial.aeval_comp, map_add, aeval_X, aeval_C, algebraMap_laurent_eq_C, sub_add_cancel]
      exact hnorm0
    have he_pos : ∃ e : ℤ, 0 < e ∧ (X' - HahnSeries.C xS).orderTop = ((e : ℤ) : WithTop ℤ) := by
      by_cases hy : yS = 0
      · exact ⟨2, by decide, hx2 hy⟩
      · exact ⟨1, by decide, hx1 hy⟩
    obtain ⟨e, he_pos, he_ord⟩ := he_pos
    have hsupp_ne : M.support.Nonempty := Polynomial.support_nonempty.mpr hM_ne
    obtain ⟨k₀, hk₀_supp, hk₀_min⟩ := Finset.exists_min_image M.support id hsupp_ne
    have hsum_eq : Polynomial.aeval (X' - HahnSeries.C xS) M =
        HahnSeries.C (M.coeff k₀) * (X' - HahnSeries.C xS) ^ k₀ +
        ∑ k ∈ M.support.erase k₀, HahnSeries.C (M.coeff k) * (X' - HahnSeries.C xS) ^ k := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow M]
      rw [map_sum, ← Finset.add_sum_erase _ _ hk₀_supp]
      congr 1
      · rw [map_mul, aeval_C, algebraMap_laurent_eq_C, map_pow, aeval_X]
      · refine Finset.sum_congr rfl fun k _ => by
          rw [map_mul, aeval_C, algebraMap_laurent_eq_C, map_pow, aeval_X]
    have hlead : (HahnSeries.C (M.coeff k₀) * (X' - HahnSeries.C xS) ^ k₀).orderTop =
        (((k₀ : ℤ) * e : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_mul, orderTop_C_of_ne (Polynomial.mem_support_iff.mp hk₀_supp),
        orderTop_pow_of_eq he_ord, ← WithTop.coe_add, zero_add]
    have hrest : ∀ S : Finset ℕ, (∀ k ∈ S, k₀ < k) →
        (((k₀ : ℤ) * e : ℤ) : WithTop ℤ) <
          (∑ k ∈ S, HahnSeries.C (M.coeff k) * (X' - HahnSeries.C xS) ^ k).orderTop := fun S hS => by
      induction S using Finset.induction with
      | empty => rw [Finset.sum_empty, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top _
      | insert k t hkt ih =>
        rw [Finset.sum_insert hkt]
        refine orderTop_add_gt_of ?_ (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))
        have hk := hS k (Finset.mem_insert_self k t)
        rw [HahnSeries.orderTop_mul, orderTop_pow_of_eq he_ord]
        calc (((k₀ : ℤ) * e : ℤ) : WithTop ℤ)
            < ((0 : ℤ) : WithTop ℤ) + ((k : ℤ) * e : ℤ) := by
              rw [← WithTop.coe_add, zero_add]; exact WithTop.coe_lt_coe.mpr (by nlinarith)
          _ ≤ (HahnSeries.C (M.coeff k) : LaurentSeries K).orderTop + _ :=
              add_le_add (orderTop_C_ge_zero _) le_rfl
    have hlt_rest : (HahnSeries.C (M.coeff k₀) * (X' - HahnSeries.C xS) ^ k₀).orderTop <
        (∑ k ∈ M.support.erase k₀, HahnSeries.C (M.coeff k) * (X' - HahnSeries.C xS) ^ k).orderTop := by
      rw [hlead]
      refine hrest _ fun k hk =>
        lt_of_le_of_ne (hk₀_min k (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk).symm
    have hord_eq : (Polynomial.aeval (X' - HahnSeries.C xS) M).orderTop = (((k₀ : ℤ) * e : ℤ) : WithTop ℤ) := by
      rw [hsum_eq, HahnSeries.orderTop_add_eq_left hlt_rest, hlead]
    rw [hM_eval, HahnSeries.orderTop_zero] at hord_eq
    exact WithTop.top_ne_coe hord_eq

/-- Local Laurent embedding on the function field `FractionRing (EllipticCoordRing K 1 a b)`. -/
noncomputable def ιField {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    FractionRing (EllipticCoordRing K 1 a b) →ₐ[K] LaurentSeries K :=
  IsFractionRing.liftAlgHom (ιRing_injective h2 P)

lemma ιField_algebraMap {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) (u : EllipticCoordRing K 1 a b) :
    ιField h2 P (algebraMap (EllipticCoordRing K 1 a b) _ u) = ιRing h2 P u := by
  simp [ιField, IsFractionRing.liftAlgHom]

/-- At any affine point `P = (xS, yS)`, `ιRing h2 P u` has `orderTop ≥ 0` and `coeff 0 = u(P)`. -/
lemma ιRing_affine_orderTop_and_coeff_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a b xS yS : K} (hS : (shortWeierstrass a b).toAffine.Nonsingular xS yS)
    (u : EllipticCoordRing K 1 a b) :
    ((0 : ℤ) : WithTop ℤ) ≤ (ιRing h2 (WeierstrassCurve.Affine.Point.some xS yS hS) u).orderTop ∧
    (ιRing h2 (WeierstrassCurve.Affine.Point.some xS yS hS) u).coeff 0 =
      u.fst.eval xS + yS * u.snd.eval xS := by
  obtain ⟨X', Y', hns', hEq, hx1, hx2, hy1, _⟩ := laurentPt_some_spec h2 hS
  have hX' : laurentPtX h2 (WeierstrassCurve.Affine.Point.some xS yS hS) = X' := by
    unfold laurentPtX; rw [hEq]
  have hY' : laurentPtY h2 (WeierstrassCurve.Affine.Point.some xS yS hS) = Y' := by
    unfold laurentPtY; rw [hEq]
  have hdx : ((1 : ℤ) : WithTop ℤ) ≤ (X' - HahnSeries.C xS).orderTop := by
    by_cases hy : yS = 0
    · rw [hx2 hy]; decide
    · rw [hx1 hy]
  have hX_ge : ((0 : ℤ) : WithTop ℤ) ≤ X'.orderTop := by
    have h1 : X' = HahnSeries.C xS + (X' - HahnSeries.C xS) := by ring
    rw [h1]
    exact orderTop_add_ge (orderTop_C_ge_zero xS) (le_trans (by decide) hdx)
  have hY_ge : ((0 : ℤ) : WithTop ℤ) ≤ Y'.orderTop := by
    have h1 : Y' = HahnSeries.C yS + (Y' - HahnSeries.C yS) := by ring
    rw [h1]
    exact orderTop_add_ge (orderTop_C_ge_zero yS) (le_trans (by decide) hy1)
  have hX_c0 : X'.coeff 0 = xS := by
    have h1 : X' = HahnSeries.C xS + (X' - HahnSeries.C xS) := by ring
    have h0 : (X' - HahnSeries.C xS).coeff 0 = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide : ((0 : ℤ) : WithTop ℤ) < (1 : ℤ)) hdx)
    rw [h1, HahnSeries.coeff_add, h0, add_zero, HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl]
  have hY_c0 : Y'.coeff 0 = yS := by
    have h1 : Y' = HahnSeries.C yS + (Y' - HahnSeries.C yS) := by ring
    have h0 : (Y' - HahnSeries.C yS).coeff 0 = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide : ((0 : ℤ) : WithTop ℤ) < (1 : ℤ)) hy1)
    rw [h1, HahnSeries.coeff_add, h0, add_zero, HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl]
  have hmul_c0 : ∀ f g : LaurentSeries K,
      ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop → ((0 : ℤ) : WithTop ℤ) ≤ g.orderTop →
      (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := fun f g hf hg => by
    rw [HahnSeries.coeff_mul]
    by_cases h00 : (0 : ℤ) ∈ f.support ∧ (0 : ℤ) ∈ g.support
    · rw [Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))]
      · intro pq hpq hne
        have hmem := Finset.mem_antidiagonal.mp hpq
        have hsum : pq.1 + pq.2 = 0 := hmem.2.2
        have h1 : 0 ≤ pq.1 := by
          by_contra hlt
          exact hmem.1 (HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (not_le.mp hlt)) hf))
        have h2 : 0 ≤ pq.2 := by
          by_contra hlt
          exact hmem.2.1 (HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (not_le.mp hlt)) hg))
        exact absurd (Prod.ext (by omega) (by omega)) hne
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr ⟨h00.1, h00.2, by omega⟩) hnot
    · have hprod0 : f.coeff 0 * g.coeff 0 = 0 := by
        by_cases hf0 : f.coeff 0 = 0
        · rw [hf0, zero_mul]
        · have hg0 : g.coeff 0 = 0 := by
            by_contra hg0; exact h00 ⟨hf0, hg0⟩
          rw [hg0, mul_zero]
      rw [hprod0]
      refine Finset.sum_eq_zero fun pq hpq => ?_
      have hmem := Finset.mem_antidiagonal.mp hpq
      have h1 : 0 ≤ pq.1 := by
        by_contra hlt
        exact hmem.1 (HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (not_le.mp hlt)) hf))
      have h2 : 0 ≤ pq.2 := by
        by_contra hlt
        exact hmem.2.1 (HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (not_le.mp hlt)) hg))
      have hpq0 : pq.1 = 0 ∧ pq.2 = 0 := by omega
      rw [hpq0.1, hpq0.2] at hmem
      exact absurd ⟨hmem.1, hmem.2.1⟩ h00
  have haeval : ∀ f : K[X],
      ((0 : ℤ) : WithTop ℤ) ≤ (Polynomial.aeval X' f).orderTop ∧
      (Polynomial.aeval X' f).coeff 0 = f.eval xS := fun f => by
    induction f using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, Polynomial.eval_add, HahnSeries.coeff_add]
      exact ⟨orderTop_add_ge ihp.1 ihq.1, by rw [ihp.2, ihq.2]⟩
    | monomial n c =>
      rw [Polynomial.aeval_monomial, algebraMap_laurent_eq_C, Polynomial.eval_monomial]
      have hpow : ∀ k : ℕ, ((0 : ℤ) : WithTop ℤ) ≤ (X' ^ k).orderTop ∧ (X' ^ k).coeff 0 = xS ^ k := fun k => by
        induction k with
        | zero =>
          refine ⟨by simp [HahnSeries.orderTop_one], ?_⟩
          rw [pow_zero, pow_zero, HahnSeries.coeff_one, ite_eq_left rfl]
        | succ k ih =>
          rw [pow_succ, pow_succ]
          refine ⟨by simpa using orderTop_mul_ge ih.1 hX_ge, ?_⟩
          rw [hmul_c0 _ _ ih.1 hX_ge, ih.2, hX_c0]
      refine ⟨by simpa using orderTop_mul_ge (orderTop_C_ge_zero c) (hpow n).1, ?_⟩
      rw [hmul_c0 _ _ (orderTop_C_ge_zero c) (hpow n).1, (hpow n).2,
        HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl]
  have hu_eq : ιRing h2 (WeierstrassCurve.Affine.Point.some xS yS hS) u =
      Polynomial.aeval X' u.fst + Y' * Polynomial.aeval X' u.snd := by
    change Polynomial.aeval (laurentPtX h2 _) u.fst + laurentPtY h2 _ * Polynomial.aeval (laurentPtX h2 _) u.snd = _
    rw [hX', hY']
  rw [hu_eq]
  have hf := haeval u.fst
  have hg := haeval u.snd
  have hYg_ge : ((0 : ℤ) : WithTop ℤ) ≤ (Y' * Polynomial.aeval X' u.snd).orderTop := by
    simpa using orderTop_mul_ge hY_ge hg.1
  refine ⟨orderTop_add_ge hf.1 hYg_ge, ?_⟩
  rw [HahnSeries.coeff_add, hmul_c0 Y' _ hY_ge hg.1, hf.2, hY_c0, hg.2]

/-- Exact local valuation of ideals `divIdeal D` via `ιRing`:
every `u ∈ divIdeal D` has `orderTop (ιRing P u) ≥ D.count P`, and some `u ∈ divIdeal D` realizes `=`. -/
lemma ιRing_divIdeal_val {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (D : Multiset (AffPt a b)) (P : AffPt a b) :
    (∀ u : EllipticCoordRing K 1 a b,
      EllipticCoordRing.toCoordRing a b u ∈ AffPt.divIdeal D →
      ((D.count P : ℤ) : WithTop ℤ) ≤ (ιRing h2 P.1 u).orderTop) ∧
    (∃ u : EllipticCoordRing K 1 a b,
      EllipticCoordRing.toCoordRing a b u ∈ AffPt.divIdeal D ∧
      (ιRing h2 P.1 u).orderTop = ((D.count P : ℤ) : WithTop ℤ)) := by
  have hP_some : P.1 = WeierstrassCurve.Affine.Point.some P.x P.y P.ns := AffPt.pt_eq_some P
  have hge0 : ∀ u : EllipticCoordRing K 1 a b, ((0 : ℤ) : WithTop ℤ) ≤ (ιRing h2 P.1 u).orderTop := fun u => by
    rw [hP_some]; exact (ιRing_affine_orderTop_and_coeff_zero h2 P.ns u).1
  have hpt_lb : ∀ Q : AffPt a b, ∀ u : EllipticCoordRing K 1 a b,
      EllipticCoordRing.toCoordRing a b u ∈ AffPt.ptIdeal Q →
      (((if Q = P then 1 else 0 : ℕ) : ℤ) : WithTop ℤ) ≤ (ιRing h2 P.1 u).orderTop := by
    intro Q u hu
    by_cases hQP : Q = P
    · subst hQP
      rw [ite_eq_left rfl, Nat.cast_one]
      have hev0 : u.fst.eval Q.x + Q.y * u.snd.eval Q.x = 0 :=
        (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1 u).mp hu
      have h0 := ιRing_affine_orderTop_and_coeff_zero h2 Q.ns u
      rw [hP_some]
      refine orderTop_ge_of_coeff_zero_lt fun m hm => ?_
      by_cases hm0 : m = 0
      · subst hm0; exact h0.2.trans hev0
      · exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) h0.1)
    · rw [ite_eq_right hQP, Nat.cast_zero]; exact hge0 u
  have hpt_ex : ∀ Q : AffPt a b, ∃ u : EllipticCoordRing K 1 a b,
      EllipticCoordRing.toCoordRing a b u ∈ AffPt.ptIdeal Q ∧
      (ιRing h2 P.1 u).orderTop = (((if Q = P then 1 else 0 : ℕ) : ℤ) : WithTop ℤ) := by
    intro Q
    by_cases hQP : Q = P
    · subst hQP
      rw [ite_eq_left rfl, Nat.cast_one]
      obtain ⟨X', Y', hns', hEq, hx1, _, _, hy2⟩ := laurentPt_some_spec h2 Q.ns
      have hX' : laurentPtX h2 Q.1 = X' := by unfold laurentPtX; rw [hP_some, hEq]
      have hY' : laurentPtY h2 Q.1 = Y' := by unfold laurentPtY; rw [hP_some, hEq]
      by_cases hy0 : Q.y = 0
      · refine ⟨⟨0, 1⟩, ?_, ?_⟩
        · unfold AffPt.ptIdeal; rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1]; simp [hy0]
        · rw [ιRing_Y, hY']
          have h := hy2 hy0
          rwa [hy0, map_zero, sub_zero] at h
      · refine ⟨⟨X - C Q.x, 0⟩, ?_, ?_⟩
        · unfold AffPt.ptIdeal; rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1]; simp
        · have hrew : (⟨X - C Q.x, 0⟩ : EllipticCoordRing K 1 a b) =
              ⟨X, 0⟩ - algebraMap K _ Q.x := by
            apply EllipticCoordRing.ext
            · change X - C Q.x = X - C Q.x; rfl
            · change (0 : K[X]) = 0 - 0; simp
          rw [hrew, map_sub, ιRing_X, AlgHom.commutes, algebraMap_laurent_eq_C, hX']
          exact hx1 hy0
    · rw [ite_eq_right hQP, Nat.cast_zero]
      by_cases hx : Q.x ≠ P.x
      · refine ⟨⟨X - C Q.x, 0⟩, ?_, ?_⟩
        · unfold AffPt.ptIdeal; rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1]; simp
        · rw [hP_some]
          have h0 := ιRing_affine_orderTop_and_coeff_zero h2 P.ns ⟨X - C Q.x, 0⟩
          refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero ?_) h0.1
          rw [h0.2]; simp [sub_ne_zero.mpr hx.symm]
      · push Not at hx
        have hy : Q.y ≠ P.y := fun hy => hQP (Subtype.ext (by rw [AffPt.pt_eq_some Q, AffPt.pt_eq_some P]; congr 1))
        refine ⟨⟨-C Q.y, 1⟩, ?_, ?_⟩
        · unfold AffPt.ptIdeal; rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1]; simp
        · rw [hP_some]
          have h0 := ιRing_affine_orderTop_and_coeff_zero h2 P.ns ⟨-C Q.y, 1⟩
          refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero ?_) h0.1
          rw [h0.2]; simp only [eval_neg, eval_C, eval_one, mul_one]
          intro h0'; exact hy (by linear_combination -h0')
  induction D using Multiset.induction with
  | empty =>
    refine ⟨fun u _ => by simpa using hge0 u, ⟨1, by simp [AffPt.divIdeal_zero], by simp [HahnSeries.orderTop_one]⟩⟩
  | cons Q S ih =>
    have hcnt : (Q ::ₘ S).count P = (if Q = P then 1 else 0) + S.count P := by
      rw [Multiset.count_cons]
      by_cases h : Q = P
      · subst h; simp [add_comm]
      · have h' : P ≠ Q := Ne.symm h
        simp [h, h']
    refine ⟨fun u hu => ?_, ?_⟩
    · rw [AffPt.divIdeal_cons] at hu
      -- Induct over `Submodule.mul_induction_on` via `toCoordRing.symm`!
      have hind : ∀ z ∈ AffPt.ptIdeal Q * AffPt.divIdeal S,
          (((Q ::ₘ S).count P : ℤ) : WithTop ℤ) ≤
            (ιRing h2 P.1 ((EllipticCoordRing.toCoordRing a b).symm z)).orderTop := fun z hz => by
        refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) (fun z₁ z₂ h₁ h₂ => ?_)
        · rw [map_mul, map_mul, HahnSeries.orderTop_mul]
          have h1 := hpt_lb Q ((EllipticCoordRing.toCoordRing a b).symm x) (by simpa using hx)
          have h2' := ih.1 ((EllipticCoordRing.toCoordRing a b).symm y) (by simpa using hy)
          rw [hcnt, Nat.cast_add, WithTop.coe_add]
          exact add_le_add h1 h2'
        · rw [map_add, map_add]
          exact orderTop_add_ge h₁ h₂
      simpa using hind (EllipticCoordRing.toCoordRing a b u) hu
    · obtain ⟨u₁, hu₁_mem, hu₁_ord⟩ := hpt_ex Q
      obtain ⟨u₂, hu₂_mem, hu₂_ord⟩ := ih.2
      refine ⟨u₁ * u₂, ?_, ?_⟩
      · rw [AffPt.divIdeal_cons, map_mul]
        exact Ideal.mul_mem_mul hu₁_mem hu₂_mem
      · rw [map_mul, HahnSeries.orderTop_mul, hu₁_ord, hu₂_ord, ← WithTop.coe_add, hcnt, Nat.cast_add]

/-- Exact affine valuation of any nonzero `g ∈ E0` with `span {g} = divIdeal D`:
`orderTop (ιRing P g) = D.count P`! -/
lemma ιRing_orderTop_eq_count {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    {g : EllipticCoordRing K 1 a b} {D : Multiset (AffPt a b)}
    (hsp : Ideal.span ({EllipticCoordRing.toCoordRing a b g} : Set _) = AffPt.divIdeal D)
    (P : AffPt a b) :
    (ιRing h2 P.1 g).orderTop = ((D.count P : ℤ) : WithTop ℤ) := by
  obtain ⟨hlb, u, hu_mem, hu_ord⟩ := ιRing_divIdeal_val h2 D P
  apply le_antisymm
  · rw [← hsp, Ideal.mem_span_singleton] at hu_mem
    rcases hu_mem with ⟨r, hr⟩
    set r' := (EllipticCoordRing.toCoordRing a b).symm r
    have hu_eq : u = g * r' := (EllipticCoordRing.toCoordRing a b).injective (by simp [r', hr])
    rw [hu_eq, map_mul, HahnSeries.orderTop_mul] at hu_ord
    have hr_ge : ((0 : ℤ) : WithTop ℤ) ≤ (ιRing h2 P.1 r').orderTop := by
      rw [AffPt.pt_eq_some P]; exact (ιRing_affine_orderTop_and_coeff_zero h2 P.ns r').1
    rw [← hu_ord]
    calc (ιRing h2 P.1 g).orderTop = (ιRing h2 P.1 g).orderTop + ((0 : ℤ) : WithTop ℤ) := by
            cases (ιRing h2 P.1 g).orderTop <;> simp
      _ ≤ (ιRing h2 P.1 g).orderTop + (ιRing h2 P.1 r').orderTop := add_le_add le_rfl hr_ge
  · exact hlb g (hsp ▸ Ideal.subset_span (Set.mem_singleton _))

/-- `[BREAKTHROUGH]` **EXACT PRODUCT FORMULA ON SMOOTH ELLIPTIC CURVES OVER ALGEBRAICALLY CLOSED `L`:**
For any nonzero `z ∈ FractionRing (EllipticCoordRing L 1 a b)`, `∑_{P ∈ E(L)} v_P(z) = 0`,
immediately giving BOTH the multi-pole valuation upper bound AND the Bézout zero count! -/
theorem product_formula_elliptic {L : Type*} [Field L] [IsAlgClosed L] (h2 : (2 : L) ≠ 0)
    {a b : L} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    {z : FractionRing (EllipticCoordRing L 1 a b)} (hz : z ≠ 0) :
    ∃ S₀ : Finset (AffPt a b),
      (∀ P : AffPt a b, P ∉ S₀ → (ιField h2 P.1 z).order = 0) ∧
      ∀ S : Finset (AffPt a b), S₀ ⊆ S →
        (ιField h2 0 z).order + ∑ P ∈ S, (ιField h2 P.1 z).order = 0 := by
  obtain ⟨⟨A, ⟨B, hB_mem⟩⟩, hz_eq⟩ := IsLocalization.surj (nonZeroDivisors (EllipticCoordRing L 1 a b)) z
  have hB : B ≠ 0 := nonZeroDivisors.ne_zero hB_mem
  have hA : A ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hz_eq
    have hB_ne : algebraMap (EllipticCoordRing L 1 a b) (FractionRing (EllipticCoordRing L 1 a b)) B ≠ 0 :=
      fun h => hB (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    exact hz ((mul_eq_zero.mp hz_eq).resolve_right hB_ne)
  obtain ⟨DA, hDA_sp, hDA_deg, _⟩ := AffPt.exists_divIdeal_eq_span h2 hΔ A hA
  obtain ⟨DB, hDB_sp, hDB_deg, _⟩ := AffPt.exists_divIdeal_eq_span h2 hΔ B hB
  have hord_z : ∀ P : (shortWeierstrass a b).toAffine.Point,
      (ιField h2 P z).order = (ιRing h2 P A).order - (ιRing h2 P B).order := fun P => by
    have hmul := congrArg (ιField h2 P) hz_eq
    rw [map_mul, ιField_algebraMap, ιField_algebraMap] at hmul
    have hzP : ιField h2 P z ≠ 0 := fun h => hz ((ιField h2 P).injective (h.trans (map_zero _).symm))
    have hAP : ιRing h2 P A ≠ 0 := fun h => hA (ιRing_injective h2 P (h.trans (map_zero _).symm))
    have hBP : ιRing h2 P B ≠ 0 := fun h => hB (ιRing_injective h2 P (h.trans (map_zero _).symm))
    have htop := congrArg HahnSeries.orderTop hmul
    rw [HahnSeries.orderTop_mul, laurent_orderTop_eq_order hzP, laurent_orderTop_eq_order hBP,
      laurent_orderTop_eq_order hAP, ← WithTop.coe_add] at htop
    have := WithTop.coe_injective htop; omega
  have hord_aff : ∀ P : AffPt a b,
      (ιField h2 P.1 z).order = (DA.count P : ℤ) - (DB.count P : ℤ) := fun P => by
    rw [hord_z P.1]
    have hAP : ιRing h2 P.1 A ≠ 0 := fun h => hA (ιRing_injective h2 P.1 (h.trans (map_zero _).symm))
    have hBP : ιRing h2 P.1 B ≠ 0 := fun h => hB (ιRing_injective h2 P.1 (h.trans (map_zero _).symm))
    have h1 := (laurent_orderTop_eq_order hAP).symm.trans (ιRing_orderTop_eq_count h2 hDA_sp P)
    have h2' := (laurent_orderTop_eq_order hBP).symm.trans (ιRing_orderTop_eq_count h2 hDB_sp P)
    rw [WithTop.coe_injective h1, WithTop.coe_injective h2']
  have hord_O : (ιField h2 0 z).order = (DB.card : ℤ) - (DA.card : ℤ) := by
    rw [hord_z 0]
    have hA0 : ιRing h2 0 A ≠ 0 := fun h => hA (ιRing_injective h2 0 (h.trans (map_zero _).symm))
    have hB0 : ιRing h2 0 B ≠ 0 := fun h => hB (ιRing_injective h2 0 (h.trans (map_zero _).symm))
    have hNA : (EllipticCoordRing.normPoly A).natDegree = DA.card := by
      have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero A).mp hA
      rw [Polynomial.degree_eq_natDegree hne] at hDA_deg; exact WithBot.coe_injective hDA_deg
    have hNB : (EllipticCoordRing.normPoly B).natDegree = DB.card := by
      have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero B).mp hB
      rw [Polynomial.degree_eq_natDegree hne] at hDB_deg; exact WithBot.coe_injective hDB_deg
    have h1 := (laurent_orderTop_eq_order hA0).symm.trans (ιRing_zero_orderTop h2 hA)
    have h2' := (laurent_orderTop_eq_order hB0).symm.trans (ιRing_zero_orderTop h2 hB)
    rw [WithTop.coe_injective h1, WithTop.coe_injective h2', hNA, hNB]; ring
  refine ⟨DA.toFinset ∪ DB.toFinset, ?_, ?_⟩
  · intro P hP
    rw [hord_aff P]
    have hA0 : DA.count P = 0 := Multiset.count_eq_zero.mpr fun h =>
      hP (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h))
    have hB0 : DB.count P = 0 := Multiset.count_eq_zero.mpr fun h =>
      hP (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h))
    simp [hA0, hB0]
  · intro S hS
    have hsum_A : ∑ P ∈ S, (DA.count P : ℤ) = (DA.card : ℤ) := by
      have hsub : DA.toFinset ⊆ S := (Finset.subset_union_left).trans hS
      rw [← Finset.sum_subset hsub (fun P _ hP => by
        simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hP)])]
      exact_mod_cast Multiset.toFinset_sum_count_eq DA
    have hsum_B : ∑ P ∈ S, (DB.count P : ℤ) = (DB.card : ℤ) := by
      have hsub : DB.toFinset ⊆ S := (Finset.subset_union_right).trans hS
      rw [← Finset.sum_subset hsub (fun P _ hP => by
        simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hP)])]
      exact_mod_cast Multiset.toFinset_sum_count_eq DB
    rw [hord_O]
    have hrew : ∑ P ∈ S, (ιField h2 P.1 z).order = ∑ P ∈ S, ((DA.count P : ℤ) - (DB.count P : ℤ)) :=
      Finset.sum_congr rfl fun P _ => hord_aff P
    rw [hrew, Finset.sum_sub_distrib, hsum_A, hsum_B]; ring

/-- Dual corollary of `product_formula_elliptic`:
if `z ≠ 0` has poles ONLY in `S_poles` of order `≤ M` (i.e. `v_P(z) ≥ -M` on `S_poles`, `v_P(z) ≥ 0` outside),
then (1) at every `P₁ ∈ S_poles`, `v_{P₁}(z) ≤ (|S_poles| - 1) * M`, and
(2) for any finite set `T` of affine points disjoint from `S_poles`, `∑_{Q ∈ T} v_Q(z) ≤ |S_poles| * M`! -/
theorem product_formula_le_zero {L : Type*} [Field L] [IsAlgClosed L] (h2 : (2 : L) ≠ 0)
    {a b : L} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    {z : FractionRing (EllipticCoordRing L 1 a b)} (hz : z ≠ 0)
    (S_poles : Finset (shortWeierstrass a b).toAffine.Point) (M : ℤ)
    (hpoles : ∀ P ∈ S_poles, ((-M : ℤ) : WithTop ℤ) ≤ (ιField h2 P z).orderTop)
    (hreg : ∀ P ∉ S_poles, ((0 : ℤ) : WithTop ℤ) ≤ (ιField h2 P z).orderTop) :
    (∀ P₁ ∈ S_poles, (ιField h2 P₁ z).orderTop ≤ ((((S_poles.card - 1 : ℕ) : ℤ) * M : ℤ) : WithTop ℤ)) ∧
    (∀ T : Finset (AffPt a b), (∀ Q ∈ T, Q.1 ∉ S_poles) →
      ∑ Q ∈ T, (ιField h2 Q.1 z).order ≤ (S_poles.card : ℤ) * M) := by
  obtain ⟨S₀, hS₀_zero, hS₀_sum⟩ := product_formula_elliptic h2 hΔ hz
  have hord_pole : ∀ P ∈ S_poles, -M ≤ (ιField h2 P z).order := fun P hP => by
    have hne : ιField h2 P z ≠ 0 := fun h => hz ((ιField h2 P).injective (h.trans (map_zero _).symm))
    have h := hpoles P hP
    rw [laurent_orderTop_eq_order hne] at h
    exact WithTop.coe_le_coe.mp h
  have hord_reg : ∀ P ∉ S_poles, 0 ≤ (ιField h2 P z).order := fun P hP => by
    have hne : ιField h2 P z ≠ 0 := fun h => hz ((ιField h2 P).injective (h.trans (map_zero _).symm))
    have h := hreg P hP
    rw [laurent_orderTop_eq_order hne] at h
    exact WithTop.coe_le_coe.mp h
  -- Convert `S_poles` into affine part `S_poles_aff` + optional `0`!
  let S_poles_aff : Finset (AffPt a b) :=
    (S_poles.erase 0).attach.image fun P => ⟨P.1, Finset.ne_of_mem_erase P.2⟩
  have hmem_aff : ∀ Q : AffPt a b, Q ∈ S_poles_aff ↔ Q.1 ∈ S_poles := fun Q => by
    simp only [S_poles_aff, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hx, hEq⟩; rw [← congrArg Subtype.val hEq]; exact Finset.mem_of_mem_erase hx
    · intro hQ; exact ⟨Q.1, Finset.mem_erase.mpr ⟨Q.2, hQ⟩, Subtype.ext rfl⟩
  have hsum_le : ∀ S : Finset (AffPt a b), S₀ ∪ S_poles_aff ⊆ S →
      ∑ P ∈ S_poles, (ιField h2 P z).order +
        ∑ Q ∈ S \ S_poles_aff, (ιField h2 Q.1 z).order ≤ 0 := fun S hS => by
    have htot := hS₀_sum S (Finset.subset_union_left.trans hS)
    have hsp_sub : S_poles_aff ⊆ S := Finset.subset_union_right.trans hS
    rw [← Finset.sum_sdiff hsp_sub] at htot
    have haff_sum : ∑ Q ∈ S_poles_aff, (ιField h2 Q.1 z).order =
        ∑ P ∈ S_poles.erase 0, (ιField h2 P z).order := by
      refine Finset.sum_bij (fun Q _ => Q.1) ?_ ?_ ?_ ?_
      · intro Q hQ; exact Finset.mem_erase.mpr ⟨Q.2, (hmem_aff Q).mp hQ⟩
      · intro Q₁ _ Q₂ _ h; exact Subtype.ext h
      · intro P hP; exact ⟨⟨P, Finset.ne_of_mem_erase hP⟩, (hmem_aff _).mpr (Finset.mem_of_mem_erase hP), rfl⟩
      · intro _ _; rfl
    by_cases h0 : (0 : (shortWeierstrass a b).toAffine.Point) ∈ S_poles
    · rw [← Finset.add_sum_erase S_poles _ h0, ← haff_sum]; linarith
    · have h0_ge : 0 ≤ (ιField h2 0 z).order := hord_reg 0 h0
      rw [Finset.erase_eq_of_notMem h0] at haff_sum; linarith
  refine ⟨fun P₁ hP₁ => ?_, fun T hT => ?_⟩
  · have hne1 : ιField h2 P₁ z ≠ 0 := fun h => hz ((ιField h2 P₁).injective (h.trans (map_zero _).symm))
    rw [laurent_orderTop_eq_order hne1]
    apply WithTop.coe_le_coe.mpr
    have h1 := hsum_le (S₀ ∪ S_poles_aff) le_rfl
    have hreg_sum : 0 ≤ ∑ Q ∈ (S₀ ∪ S_poles_aff) \ S_poles_aff, (ιField h2 Q.1 z).order :=
      Finset.sum_nonneg fun Q hQ => hord_reg Q.1 (mt (hmem_aff Q).mpr (Finset.mem_sdiff.mp hQ).2)
    have hpoles_le : ∑ P ∈ S_poles, (ιField h2 P z).order ≤ 0 := by linarith
    rw [← Finset.add_sum_erase S_poles _ hP₁] at hpoles_le
    have her_ge : -(((S_poles.card - 1 : ℕ) : ℤ) * M) ≤
        ∑ P ∈ S_poles.erase P₁, (ιField h2 P z).order := by
      calc -(((S_poles.card - 1 : ℕ) : ℤ) * M)
          = ∑ _P ∈ S_poles.erase P₁, (-M) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hP₁, nsmul_eq_mul]; ring
        _ ≤ ∑ P ∈ S_poles.erase P₁, (ιField h2 P z).order :=
              Finset.sum_le_sum fun P hP => hord_pole P (Finset.mem_of_mem_erase hP)
    linarith
  · let S := S₀ ∪ S_poles_aff ∪ T
    have h1 := hsum_le S Finset.subset_union_left
    have hT_sub : T ⊆ S \ S_poles_aff := fun Q hQ =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hQ, mt (hmem_aff Q).mp (hT Q hQ)⟩
    have hT_le : ∑ Q ∈ T, (ιField h2 Q.1 z).order ≤
        ∑ Q ∈ S \ S_poles_aff, (ιField h2 Q.1 z).order :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun Q hQ _ =>
        hord_reg Q.1 (mt (hmem_aff Q).mpr (Finset.mem_sdiff.mp hQ).2)
    have hpoles_ge : -((S_poles.card : ℤ) * M) ≤ ∑ P ∈ S_poles, (ιField h2 P z).order := by
      calc -((S_poles.card : ℤ) * M) = ∑ _P ∈ S_poles, (-M) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ P ∈ S_poles, (ιField h2 P z).order := Finset.sum_le_sum hord_pole
    linarith

/-- Divisibility in `EllipticCoordRing L 1 a b` from affine valuations over algebraically closed `L`. -/
lemma dvd_of_forall_orderTop_le {L : Type*} [Field L] [IsAlgClosed L] (h2 : (2 : L) ≠ 0)
    {a b : L} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    {A B : EllipticCoordRing L 1 a b} (hB : B ≠ 0)
    (hle : ∀ P : AffPt a b, (ιRing h2 P.1 B).orderTop ≤ (ιRing h2 P.1 A).orderTop) :
    B ∣ A := by
  by_cases hA : A = 0
  · subst hA; exact dvd_zero B
  obtain ⟨DA, hDA_sp, _, _⟩ := AffPt.exists_divIdeal_eq_span h2 hΔ A hA
  obtain ⟨DB, hDB_sp, _, _⟩ := AffPt.exists_divIdeal_eq_span h2 hΔ B hB
  have hD_le : DB ≤ DA := by
    rw [Multiset.le_iff_count]
    intro P
    have h := hle P
    rw [ιRing_orderTop_eq_count h2 hDA_sp P, ιRing_orderTop_eq_count h2 hDB_sp P] at h
    exact Int.ofNat_le.mp (WithTop.coe_le_coe.mp h)
  obtain ⟨D', hD'⟩ := Multiset.le_iff_exists_add.mp hD_le
  have hid_le : AffPt.divIdeal DA ≤ AffPt.divIdeal DB := by
    rw [hD']
    unfold AffPt.divIdeal
    rw [Multiset.map_add, Multiset.prod_add]
    exact Ideal.mul_le_left (I := AffPt.divIdeal DB) (J := AffPt.divIdeal D')
  have hmem : EllipticCoordRing.toCoordRing a b A ∈
      Ideal.span ({EllipticCoordRing.toCoordRing a b B} : Set _) := by
    rw [hDB_sp]
    exact hid_le (hDA_sp ▸ Ideal.subset_span (Set.mem_singleton _))
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨r, hr⟩
  refine ⟨(EllipticCoordRing.toCoordRing a b).symm r, ?_⟩
  apply (EllipticCoordRing.toCoordRing a b).injective
  rw [map_mul (EllipticCoordRing.toCoordRing a b), AlgEquiv.apply_symm_apply]
  exact hr

/-- Existence of a `K`-linear functional `ℓ : L →ₗ[K] K` sending any nonzero `c ∈ L` to `1`. -/
lemma exists_linear_retract {K L : Type*} [Field K] [Field L] [Algebra K L]
    {c : L} (hc : c ≠ 0) :
    ∃ ℓ : L →ₗ[K] K, ℓ c = 1 := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span K ({c} : Set L))
  let proj : L →ₗ[K] Submodule.span K ({c} : Set L) := Submodule.projectionOnto _ W hW
  let toK : Submodule.span K ({c} : Set L) ≃ₗ[K] K := (LinearEquiv.toSpanNonzeroSingleton K L c hc).symm
  refine ⟨toK.toLinearMap.comp proj, ?_⟩
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, proj, toK]
  have hc_mem : c ∈ Submodule.span K ({c} : Set L) := Submodule.subset_span (Set.mem_singleton c)
  have hp : Submodule.projectionOnto _ W hW c = ⟨c, hc_mem⟩ :=
    Submodule.projectionOnto_apply_left hW ⟨c, hc_mem⟩
  rw [hp]
  have h1 : LinearEquiv.toSpanNonzeroSingleton K L c hc (1 : K) = ⟨c, hc_mem⟩ := by
    apply Subtype.ext; simp [LinearEquiv.toSpanNonzeroSingleton]
  rw [← h1, LinearEquiv.symm_apply_apply]

/-- Coefficientwise application of a `K`-linear map `ℓ : L →ₗ[K] K` to polynomials in `L[X]`. -/
noncomputable def polyRetract {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ℓ : L →ₗ[K] K) (f : L[X]) : K[X] :=
  ∑ n ∈ f.support, Polynomial.monomial n (ℓ (f.coeff n))

lemma coeff_polyRetract {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ℓ : L →ₗ[K] K) (f : L[X]) (n : ℕ) :
    (polyRetract ℓ f).coeff n = ℓ (f.coeff n) := by
  unfold polyRetract
  change Polynomial.lcoeff K n (∑ k ∈ f.support, Polynomial.monomial k (ℓ (f.coeff k))) = _
  rw [map_sum]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn]
    · intro hnot; exact absurd hn hnot
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkn : k ≠ n := fun h => hn (h ▸ hk)
    simp [hkn]

lemma polyRetract_add {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ℓ : L →ₗ[K] K) (f g : L[X]) :
    polyRetract ℓ (f + g) = polyRetract ℓ f + polyRetract ℓ g := by
  ext n; simp only [coeff_polyRetract, Polynomial.coeff_add, map_add]

lemma polyRetract_map_mul {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ℓ : L →ₗ[K] K) (p : K[X]) (q : L[X]) :
    polyRetract ℓ (p.map (algebraMap K L) * q) = p * polyRetract ℓ q := by
  ext n
  rw [coeff_polyRetract, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Polynomial.coeff_map, coeff_polyRetract, ← Algebra.smul_def, map_smul, smul_eq_mul]

lemma polyRetract_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ℓ : L →ₗ[K] K} (hℓ1 : ℓ 1 = 1) (p : K[X]) :
    polyRetract ℓ (p.map (algebraMap K L)) = p := by
  ext n
  rw [coeff_polyRetract, Polynomial.coeff_map, Algebra.algebraMap_eq_smul_one, map_smul,
    hℓ1, smul_eq_mul, mul_one]

/-- Descent of divisibility in `EllipticCoordRing K 1 a b` from any field extension `L / K`
via a `K`-linear retraction `ℓ : L →ₗ[K] K` with `ℓ 1 = 1`! -/
lemma dvd_of_mapRingHom_dvd {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a b : K} {A B : EllipticCoordRing K 1 a b}
    (hdvd : EllipticCoordRing.mapRingHom (algebraMap K L) a b B ∣
      EllipticCoordRing.mapRingHom (algebraMap K L) a b A) :
    B ∣ A := by
  obtain ⟨ℓ, hℓ1⟩ := exists_linear_retract (K := K) (L := L) (one_ne_zero : (1 : L) ≠ 0)
  rcases hdvd with ⟨C_L, hC_L⟩
  let C_K : EllipticCoordRing K 1 a b := ⟨polyRetract ℓ C_L.fst, polyRetract ℓ C_L.snd⟩
  refine ⟨C_K, ?_⟩
  have hfst := congrArg EllipticCoordRing.fst hC_L
  have hsnd := congrArg EllipticCoordRing.snd hC_L
  change A.fst.map (algebraMap K L) =
      B.fst.map (algebraMap K L) * C_L.fst +
      EllipticCoordRing.H 1 (algebraMap K L a) (algebraMap K L b) * B.snd.map (algebraMap K L) * C_L.snd at hfst
  change A.snd.map (algebraMap K L) =
      B.fst.map (algebraMap K L) * C_L.snd + B.snd.map (algebraMap K L) * C_L.fst at hsnd
  have hH_map : EllipticCoordRing.H 1 (algebraMap K L a) (algebraMap K L b) =
      (EllipticCoordRing.H 1 a b).map (algebraMap K L) := by
    unfold EllipticCoordRing.H; simp
  apply EllipticCoordRing.ext
  · have h1 := congrArg (polyRetract ℓ) hfst
    rw [polyRetract_map hℓ1, polyRetract_add, polyRetract_map_mul, hH_map, ← Polynomial.map_mul,
      polyRetract_map_mul] at h1
    exact h1
  · have h2 := congrArg (polyRetract ℓ) hsnd
    rw [polyRetract_map hℓ1, polyRetract_add, polyRetract_map_mul, polyRetract_map_mul] at h2
    exact h2

/-- `K`-linear independence in `EllipticCoordRing K 1 a b` transfers to `L`-linear independence
after `mapRingHom (algebraMap K L)`! -/
lemma linearIndependent_mapRingHom {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a b : K} {ι : Type*} [Fintype ι] (u : ι → EllipticCoordRing K 1 a b)
    (hu : LinearIndependent K u) :
    LinearIndependent L (fun i => EllipticCoordRing.mapRingHom (algebraMap K L) a b (u i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot; push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  obtain ⟨ℓ, hℓ⟩ := exists_linear_retract (K := K) (L := L) hi₀
  have hsumK : ∑ i : ι, ℓ (c i) • u i = 0 := by
    have hcoeff : ∀ n : ℕ, EllipticCoordRing.coeffE (∑ i : ι, ℓ (c i) • u i) n = 0 := fun n => by
      have hL := congrArg (fun x => EllipticCoordRing.coeffE x n) hc
      rw [EllipticCoordRing.coeffE_zero] at hL
      have hlinL : ∀ (s : Finset ι) (f : ι → L) (v : ι → EllipticCoordRing L 1 (algebraMap K L a) (algebraMap K L b)),
          EllipticCoordRing.coeffE (∑ i ∈ s, f i • v i) n =
            ∑ i ∈ s, f i * EllipticCoordRing.coeffE (v i) n := fun s f v => by
        induction s using Finset.induction with
        | empty => simp [EllipticCoordRing.coeffE_zero]
        | insert x t hxt ih =>
          rw [Finset.sum_insert hxt, Finset.sum_insert hxt, EllipticCoordRing.coeffE_add,
            EllipticCoordRing.coeffE_smul, ih]
      have hlinK : ∀ (s : Finset ι) (f : ι → K) (v : ι → EllipticCoordRing K 1 a b),
          EllipticCoordRing.coeffE (∑ i ∈ s, f i • v i) n =
            ∑ i ∈ s, f i * EllipticCoordRing.coeffE (v i) n := fun s f v => by
        induction s using Finset.induction with
        | empty => simp [EllipticCoordRing.coeffE_zero]
        | insert x t hxt ih =>
          rw [Finset.sum_insert hxt, Finset.sum_insert hxt, EllipticCoordRing.coeffE_add,
            EllipticCoordRing.coeffE_smul, ih]
      rw [hlinL] at hL
      rw [hlinK]
      have hℓ0 := congrArg ℓ hL
      rw [map_zero, map_sum] at hℓ0
      rw [← hℓ0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EllipticCoordRing.coeffE_mapRingHom, mul_comm (c i), ← Algebra.smul_def, map_smul,
        smul_eq_mul, mul_comm]
    apply EllipticCoordRing.ext_coeffE; intro n
    rw [hcoeff n, EllipticCoordRing.coeffE_zero]
  have hzero := Fintype.linearIndependent_iff.mp hu (fun i => ℓ (c i)) hsumK i₀
  exact one_ne_zero (hℓ.symm.trans hzero)

/-! ### `q`-Power Frobenius Descent over Finite Field `K` (`L = AlgebraicClosure K`) -/

/-- `q`-power Frobenius automorphism `z ↦ z ^ |K|` on `AlgebraicClosure K` for finite `K` of char `p`. -/
noncomputable def frobQAlgClos {p : ℕ} [hp : Fact p.Prime] (K : Type*) [Field K] [Fintype K] [CharP K p] :
    AlgebraicClosure K ≃+* AlgebraicClosure K := by
  have hchar : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  have hpow : ∀ x y : AlgebraicClosure K, (x + y) ^ Fintype.card K = x ^ Fintype.card K + y ^ Fintype.card K := by
    intro x y
    obtain ⟨m, _, hcard⟩ := FiniteField.card K p
    rw [hcard]; exact add_pow_char_pow (R := AlgebraicClosure K) (p := p) x y m
  have hcard_pos : 0 < Fintype.card K := Fintype.card_pos
  let hhom : AlgebraicClosure K →+* AlgebraicClosure K :=
    { toFun := fun z => z ^ Fintype.card K
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y _
      map_zero' := zero_pow hcard_pos.ne'
      map_add' := hpow }
  have hsurj : Function.Surjective hhom := fun y => by
    have hdeg : (X ^ Fintype.card K - C y : (AlgebraicClosure K)[X]).degree ≠ 0 := by
      have hcard_ge2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
      have hlt : (C y : (AlgebraicClosure K)[X]).degree < (X ^ Fintype.card K : (AlgebraicClosure K)[X]).degree := by
        rw [Polynomial.degree_X_pow]
        exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hcard_pos)
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
      intro h0; exact hcard_pos.ne' (WithBot.coe_injective h0)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ Fintype.card K - C y) hdeg
    refine ⟨x, ?_⟩
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hx
    exact hx
  exact RingEquiv.ofBijective hhom ⟨hhom.injective, hsurj⟩

lemma frobQAlgClos_apply {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [CharP K p]
    (z : AlgebraicClosure K) :
    frobQAlgClos K z = z ^ Fintype.card K := rfl

lemma frobQAlgClos_algebraMap {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [CharP K p]
    (c : K) :
    frobQAlgClos K (algebraMap K (AlgebraicClosure K) c) = algebraMap K (AlgebraicClosure K) c := by
  rw [frobQAlgClos_apply, ← map_pow, FiniteField.pow_card]

lemma frobQAlgClos_fixed_iff {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [CharP K p]
    (z : AlgebraicClosure K) :
    frobQAlgClos K z = z ↔ ∃ c : K, algebraMap K (AlgebraicClosure K) c = z := by
  constructor
  · intro hfix
    let q := Fintype.card K
    let P : (AlgebraicClosure K)[X] := X ^ q - X
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hP_ne : P ≠ 0 := by
      intro h0
      have hlt : (X : (AlgebraicClosure K)[X]).degree < (X ^ q : (AlgebraicClosure K)[X]).degree := by
        rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr (show 1 < q by omega)
      have hdeg := Polynomial.degree_sub_eq_left_of_degree_lt hlt
      rw [show X ^ q - X = P from rfl, h0, Polynomial.degree_zero, Polynomial.degree_X_pow] at hdeg
      exact WithBot.bot_ne_coe hdeg
    have hP_deg : P.natDegree = q := by
      have hlt : (X : (AlgebraicClosure K)[X]).natDegree < (X ^ q : (AlgebraicClosure K)[X]).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    let imgK : Finset (AlgebraicClosure K) := Finset.univ.image (algebraMap K (AlgebraicClosure K))
    have himg_sub : imgK ⊆ P.roots.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
      dsimp only [q]
      rw [FiniteField.pow_card, sub_self]
    have hcard_img : imgK.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap K (AlgebraicClosure K)).injective, Finset.card_univ]
    have hcard_roots : P.roots.toFinset.card ≤ q :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans (le_of_eq hP_deg))
    have heq_fs : imgK = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hz_mem : z ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      exact hfix
    rw [← heq_fs] at hz_mem
    rcases Finset.mem_image.mp hz_mem with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩; exact frobQAlgClos_algebraMap K c

/-- `q`-power Frobenius descent of a monic generator `f ∈ E0_{AlgClos K}` to `E0_K`! -/
lemma frobQ_descent_monic {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [CharP K p]
    {a b : K}
    {M : Multiset (AffPt (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b))}
    {f : EllipticCoordRing (AlgebraicClosure K) 1
      (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b)}
    {D : ℕ} (hf : EllipticCoordRing.IsMonicDeg f D)
    (hsp : Ideal.span ({EllipticCoordRing.toCoordRing _ _ f} : Set _) = AffPt.divIdeal M)
    (hM : M.map (affPtAut (frobQAlgClos K) (frobQAlgClos_algebraMap K a) (frobQAlgClos_algebraMap K b)) = M) :
    ∃ f₀ : EllipticCoordRing K 1 a b,
      EllipticCoordRing.mapRingHom (algebraMap K (AlgebraicClosure K)) a b f₀ = f := by
  let σ := frobQAlgClos K
  have hσa := frobQAlgClos_algebraMap K a
  have hσb := frobQAlgClos_algebraMap K b
  let φC := EllipticCoordRing.autOfFixed σ hσa hσb
  let φW := wCoordAut σ hσa hσb
  have hsp_frob : Ideal.span ({EllipticCoordRing.toCoordRing _ _ (φC f)} : Set _) =
      Ideal.span ({EllipticCoordRing.toCoordRing _ _ f} : Set _) := by
    have hmap := congrArg (Ideal.map φW.toRingHom) hsp
    rw [Ideal.map_span, Set.image_singleton] at hmap
    change Ideal.span {φW (EllipticCoordRing.toCoordRing _ _ f)} = _ at hmap
    rw [wCoordAut_toCoordRing, map_divIdeal_wCoordAut, hM, ← hsp] at hmap
    exact hmap
  have hfix : φC f = f :=
    EllipticCoordRing.eq_of_isMonicDeg_of_span_eq
      (EllipticCoordRing.isMonicDeg_autOfFixed σ hσa hσb hf) hf hsp_frob
  have hcoeff_mem : ∀ n : ℕ, ∃ c : K, algebraMap K (AlgebraicClosure K) c = EllipticCoordRing.coeffE f n := fun n => by
    rw [← frobQAlgClos_fixed_iff K]
    have h1 := congrArg (fun u => EllipticCoordRing.coeffE u n) hfix
    rwa [EllipticCoordRing.coeffE_autOfFixed] at h1
  choose cK hcK using hcoeff_mem
  have hdeg_le : (EllipticCoordRing.normPoly f).degree ≤ (D : ℕ) := hf.2.1.le
  let f₀ : EllipticCoordRing K 1 a b :=
    ∑ n ∈ (Finset.range (D + 1)).erase 1, cK n • EllipticCoordRing.eBasis a b n
  refine ⟨f₀, ?_⟩
  apply EllipticCoordRing.ext_coeffE; intro n
  rw [EllipticCoordRing.coeffE_mapRingHom]
  have hmap_sum : EllipticCoordRing.mapRingHom (algebraMap K (AlgebraicClosure K)) a b f₀ =
      ∑ k ∈ (Finset.range (D + 1)).erase 1,
        algebraMap K (AlgebraicClosure K) (cK k) •
          EllipticCoordRing.eBasis (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b) k := by
    dsimp only [f₀]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : k ≠ 1 := Finset.ne_of_mem_erase hk
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    congr 1
    · apply EllipticCoordRing.ext
      · change (C (cK k)).map (algebraMap K (AlgebraicClosure K)) = C (algebraMap K (AlgebraicClosure K) (cK k))
        simp
      · change (0 : K[X]).map (algebraMap K (AlgebraicClosure K)) = 0; simp
    · unfold EllipticCoordRing.eBasis
      rw [ite_eq_right hk1, ite_eq_right hk1]
      split_ifs <;> (apply EllipticCoordRing.ext <;> simp [EllipticCoordRing.mapRingHom])
  have hf_sum : f = ∑ k ∈ (Finset.range (D + 1)).erase 1,
      EllipticCoordRing.coeffE f k •
        EllipticCoordRing.eBasis (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b) k :=
    EllipticCoordRing.eq_sum_coeffE_of_degInf_le hdeg_le
  have hmap_eq : EllipticCoordRing.mapRingHom (algebraMap K (AlgebraicClosure K)) a b f₀ = f := by
    rw [hmap_sum, hf_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [hcK k]
  rw [← EllipticCoordRing.coeffE_mapRingHom (algebraMap K (AlgebraicClosure K)), hmap_eq]

end LocalLaurentAndProductFormula



/-! ### 6B-3. Base-Change Functoriality of `ιRing`/`ιField`, `f_{P_0}` Valuations, and Monic Denominator `H` & Numerator `N_{P_0}` -/

section LangFunctionAndDenominator

open Polynomial

local instance instIsDomainEllipticCoordRingOne' {K : Type*} [Field K] {a b : K} :
    IsDomain (EllipticCoordRing K 1 a b) :=
  EllipticCoordRing.isDomain_of_ne_zero one_ne_zero

/-- Ring homomorphism `LaurentSeries K →+* LaurentSeries K'` induced by any field hom `φ : K →+* K'`. -/
noncomputable def laurentMapHom {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') :
    LaurentSeries K →+* LaurentSeries K' where
  toFun f := f.map φ
  map_zero' := by ext m; simp
  map_one' := by
    ext m
    change φ ((1 : LaurentSeries K).coeff m) = (1 : LaurentSeries K').coeff m
    rw [HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_add' f g := by ext m; simp [HahnSeries.coeff_add]
  map_mul' f g := by
    ext m
    change φ ((f * g).coeff m) = (f.map φ * g.map φ).coeff m
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, map_sum]
    have hsf : (f.map φ).support = f.support := by
      ext k; change φ (f.coeff k) ≠ 0 ↔ f.coeff k ≠ 0; exact map_ne_zero_iff φ φ.injective
    have hsg : (g.map φ).support = g.support := by
      ext k; change φ (g.coeff k) ≠ 0 ↔ g.coeff k ≠ 0; exact map_ne_zero_iff φ φ.injective
    have hanti : Finset.antidiagonal f.isPWO_support g.isPWO_support m =
        Finset.antidiagonal (f.map φ).isPWO_support (g.map φ).isPWO_support m := by
      ext pq; simp only [Finset.mem_antidiagonal, hsf, hsg]
    rw [hanti]
    refine Finset.sum_congr rfl fun pq _ => by rw [map_mul]; rfl

lemma laurentMapHom_coeff {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (f : LaurentSeries K) (m : ℤ) :
    (laurentMapHom φ f).coeff m = φ (f.coeff m) := rfl

lemma laurentMapHom_C {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (c : K) :
    laurentMapHom φ (HahnSeries.C c) = HahnSeries.C (φ c) := by
  ext m
  rw [laurentMapHom_coeff, HahnSeries.C_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma laurentMapHom_single {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (n : ℤ) (c : K) :
    laurentMapHom φ (HahnSeries.single n c) = HahnSeries.single n (φ c) := by
  ext m
  rw [laurentMapHom_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma laurentMapHom_orderTop {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (f : LaurentSeries K) :
    (laurentMapHom φ f).orderTop = f.orderTop := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hne : laurentMapHom φ f ≠ 0 := fun h0 => hf (by
      ext m; exact φ.injective (by rw [HahnSeries.coeff_zero, map_zero, ← laurentMapHom_coeff φ f m, h0, HahnSeries.coeff_zero]))
    have hsupp : (laurentMapHom φ f).support = f.support := by
      ext m; change φ (f.coeff m) ≠ 0 ↔ f.coeff m ≠ 0; exact map_ne_zero_iff φ φ.injective
    apply le_antisymm
    · rw [HahnSeries.orderTop_of_ne_zero hf]
      have hmem := Set.IsWF.min_mem f.isPWO_support.isWF (HahnSeries.support_nonempty_iff.mpr hf)
      exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [laurentMapHom_coeff]; exact (map_ne_zero_iff φ φ.injective).mpr hmem)
    · rw [HahnSeries.orderTop_of_ne_zero hne]
      have hmem := Set.IsWF.min_mem (laurentMapHom φ f).isPWO_support.isWF (HahnSeries.support_nonempty_iff.mpr hne)
      have hmem' : (laurentMapHom φ f).isPWO_support.isWF.min (HahnSeries.support_nonempty_iff.mpr hne) ∈ f.support := by
        rw [← hsupp]; exact hmem
      exact HahnSeries.orderTop_le_of_coeff_ne_zero hmem'

lemma laurentMapHom_xO_yO {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (a b : K) :
    laurentMapHom φ (xO a b) = xO (φ a) (φ b) ∧
    laurentMapHom φ (yO a b) = yO (φ a) (φ b) := by
  have hW : laurentMapHom φ (ellWSq a b) = ellWSq (φ a) (φ b) := by
    ext m
    rw [laurentMapHom_coeff]
    by_cases heven : ∃ k : ℤ, 2 * k = m
    · rcases heven with ⟨k, rfl⟩
      unfold ellWSq
      rw [laurentSubstSq_coeff_even, laurentSubstSq_coeff_even]
      by_cases hk : 0 ≤ k
      · lift k to ℕ using hk
        rw [ofPowerSeries_coeff_nat, ofPowerSeries_coeff_nat]
        unfold ellW ellU
        rw [map_add, map_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ellUCoeff_map]
        cases k with
        | zero => simp
        | succ k => simp
      · rw [ofPowerSeries_coeff_neg _ (not_le.mp hk), ofPowerSeries_coeff_neg _ (not_le.mp hk), map_zero]
    · unfold ellWSq
      rw [laurentSubstSq_coeff_odd _ (fun k hk => heven ⟨k, hk⟩),
        laurentSubstSq_coeff_odd _ (fun k hk => heven ⟨k, hk⟩), map_zero]
  unfold xO yO
  rw [map_mul, map_mul, laurentMapHom_single, laurentMapHom_single, map_one, hW]
  exact ⟨rfl, rfl⟩

lemma laurentMapHom_laurentPt {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (h2 : (2 : K) ≠ 0) (h2' : (2 : K') ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    castWeierstrassMap (laurentMapHom_C φ a) (laurentMapHom_C φ b)
      (shortWeierstrassPointMap (laurentMapHom φ) (HahnSeries.C a) (HahnSeries.C b))
      (laurentPt h2 P) =
    laurentPt h2' (shortWeierstrassPointMap φ a b P) := by
  unfold laurentPt
  rw [map_add]
  congr 1
  · unfold ptO
    have hxy := laurentMapHom_xO_yO φ a b
    have hns_map : (shortWeierstrass (HahnSeries.C (φ a) : LaurentSeries K')
        (HahnSeries.C (φ b))).toAffine.Nonsingular (laurentMapHom φ (xO a b)) (laurentMapHom φ (yO a b)) := by
      rw [hxy.1, hxy.2]; exact ptO_nonsingular h2' (φ a) (φ b)
    rw [castWeierstrassMap_some (laurentMapHom_C φ a) (laurentMapHom_C φ b) _ _ _ _ _ hns_map rfl]
    simp only [hxy.1, hxy.2]
  · cases P with
    | zero =>
      change castWeierstrassMap _ _ _ (shortWeierstrassPointMap _ _ _ 0) =
        shortWeierstrassPointMap _ _ _ (shortWeierstrassPointMap _ _ _ 0)
      rw [map_zero, map_zero, map_zero, map_zero]
    | some x y hns =>
      have hns1 : (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Nonsingular
          (HahnSeries.C x) (HahnSeries.C y) :=
        (shortWeierstrass_nonsingular_map_iff (HahnSeries.C : K →+* LaurentSeries K) a b x y).mpr hns
      have hns2 : (shortWeierstrass (HahnSeries.C (φ a) : LaurentSeries K') (HahnSeries.C (φ b))).toAffine.Nonsingular
          (laurentMapHom φ (HahnSeries.C x)) (laurentMapHom φ (HahnSeries.C y)) := by
        rw [laurentMapHom_C, laurentMapHom_C]
        exact (shortWeierstrass_nonsingular_map_iff (HahnSeries.C : K' →+* LaurentSeries K') (φ a) (φ b) (φ x) (φ y)).mpr
          ((shortWeierstrass_nonsingular_map_iff φ a b x y).mpr hns)
      change castWeierstrassMap (laurentMapHom_C φ a) (laurentMapHom_C φ b)
          (shortWeierstrassPointMap (laurentMapHom φ) (HahnSeries.C a) (HahnSeries.C b))
          (WeierstrassCurve.Affine.Point.some (HahnSeries.C x) (HahnSeries.C y) hns1) =
        WeierstrassCurve.Affine.Point.some (HahnSeries.C (φ x)) (HahnSeries.C (φ y)) _
      rw [castWeierstrassMap_some (laurentMapHom_C φ a) (laurentMapHom_C φ b) _ _ _ _ _ hns2 rfl]
      simp only [laurentMapHom_C]

lemma laurentMapHom_ιRing {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (h2 : (2 : K) ≠ 0) (h2' : (2 : K') ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) (u : EllipticCoordRing K 1 a b) :
    laurentMapHom φ (ιRing h2 P u) =
      ιRing h2' (shortWeierstrassPointMap φ a b P) (EllipticCoordRing.mapRingHom φ a b u) := by
  have hpt := laurentMapHom_laurentPt φ h2 h2' P
  obtain ⟨hnsP, hP⟩ := laurentPt_eq_some h2 P
  obtain ⟨hnsP', hP'⟩ := laurentPt_eq_some h2' (shortWeierstrassPointMap φ a b P)
  have hns_map : (shortWeierstrass (HahnSeries.C (φ a) : LaurentSeries K')
      (HahnSeries.C (φ b))).toAffine.Nonsingular
      (laurentMapHom φ (laurentPtX h2 P)) (laurentMapHom φ (laurentPtY h2 P)) := by
    have h := (shortWeierstrass_nonsingular_map_iff (laurentMapHom φ) (HahnSeries.C a) (HahnSeries.C b)
      (laurentPtX h2 P) (laurentPtY h2 P)).mpr hnsP
    rwa [laurentMapHom_C, laurentMapHom_C] at h
  rw [hP, hP', castWeierstrassMap_some (laurentMapHom_C φ a) (laurentMapHom_C φ b) _ _ _ _ _ hns_map rfl] at hpt
  rcases WeierstrassCurve.Affine.Point.some.inj hpt with ⟨hXeq, hYeq⟩
  have hpoly : ∀ f : K[X],
      laurentMapHom φ (Polynomial.aeval (laurentPtX h2 P) f) =
        Polynomial.aeval (laurentPtX h2' (shortWeierstrassPointMap φ a b P)) (f.map φ) := fun f => by
    induction f using Polynomial.induction_on' with
    | add p q ihp ihq => rw [map_add, map_add, Polynomial.map_add, map_add, ihp, ihq]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, algebraMap_laurent_eq_C, map_mul, laurentMapHom_C, map_pow,
        hXeq, Polynomial.map_monomial, Polynomial.aeval_monomial, algebraMap_laurent_eq_C]
  change laurentMapHom φ (Polynomial.aeval (laurentPtX h2 P) u.fst +
      laurentPtY h2 P * Polynomial.aeval (laurentPtX h2 P) u.snd) =
    Polynomial.aeval (laurentPtX h2' (shortWeierstrassPointMap φ a b P)) (u.fst.map φ) +
      laurentPtY h2' (shortWeierstrassPointMap φ a b P) *
      Polynomial.aeval (laurentPtX h2' (shortWeierstrassPointMap φ a b P)) (u.snd.map φ)
  rw [map_add, map_mul, hYeq, hpoly u.fst, hpoly u.snd]

/-- Induced field homomorphism `FractionRing (EllipticCoordRing K 1 a b) →+* FractionRing (EllipticCoordRing K' 1 (φ a) (φ b))`. -/
noncomputable def mapFracHom {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (a b : K) :
    FractionRing (EllipticCoordRing K 1 a b) →+* FractionRing (EllipticCoordRing K' 1 (φ a) (φ b)) :=
  IsFractionRing.lift
    (show Function.Injective ((algebraMap (EllipticCoordRing K' 1 (φ a) (φ b))
        (FractionRing (EllipticCoordRing K' 1 (φ a) (φ b)))).comp (EllipticCoordRing.mapRingHom φ a b)) from
      (IsFractionRing.injective _ _).comp (EllipticCoordRing.mapRingHom_injective φ a b))

lemma mapFracHom_algebraMap {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (a b : K)
    (u : EllipticCoordRing K 1 a b) :
    mapFracHom φ a b (algebraMap (EllipticCoordRing K 1 a b) _ u) =
      algebraMap (EllipticCoordRing K' 1 (φ a) (φ b)) _ (EllipticCoordRing.mapRingHom φ a b u) :=
  IsFractionRing.lift_algebraMap _ u

lemma mapFracHom_algebraMap_base {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (a b : K) (c : K) :
    mapFracHom φ a b (algebraMap K (FractionRing (EllipticCoordRing K 1 a b)) c) =
      algebraMap K' (FractionRing (EllipticCoordRing K' 1 (φ a) (φ b))) (φ c) := by
  rw [IsScalarTower.algebraMap_apply K (EllipticCoordRing K 1 a b), mapFracHom_algebraMap,
    IsScalarTower.algebraMap_apply K' (EllipticCoordRing K' 1 (φ a) (φ b))]
  congr 1
  apply EllipticCoordRing.ext
  · change (C c).map φ = C (φ c); simp
  · change (0 : K[X]).map φ = 0; simp

lemma laurentMapHom_ιField {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (h2 : (2 : K) ≠ 0) (h2' : (2 : K') ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point)
    (z : FractionRing (EllipticCoordRing K 1 a b)) :
    laurentMapHom φ (ιField h2 P z) =
      ιField h2' (shortWeierstrassPointMap φ a b P) (mapFracHom φ a b z) := by
  obtain ⟨⟨A, ⟨B, hB_mem⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (EllipticCoordRing K 1 a b)) z
  have hB : B ≠ 0 := nonZeroDivisors.ne_zero hB_mem
  have h1 := congrArg (fun w => laurentMapHom φ (ιField h2 P w)) hz
  have h2_eq := congrArg (fun w => ιField h2' (shortWeierstrassPointMap φ a b P) (mapFracHom φ a b w)) hz
  simp only [map_mul, ιField_algebraMap, mapFracHom_algebraMap] at h1 h2_eq
  rw [laurentMapHom_ιRing φ h2 h2' P B, laurentMapHom_ιRing φ h2 h2' P A] at h1
  have hB_ne : ιRing h2' (shortWeierstrassPointMap φ a b P) (EllipticCoordRing.mapRingHom φ a b B) ≠ 0 := by
    intro h0
    have h1 : EllipticCoordRing.mapRingHom φ a b B = 0 :=
      ιRing_injective h2' (shortWeierstrassPointMap φ a b P)
        (h0.trans (map_zero (ιRing h2' (shortWeierstrassPointMap φ a b P))).symm)
    exact hB (EllipticCoordRing.mapRingHom_injective φ a b (h1.trans (map_zero _).symm))
  exact mul_right_cancel₀ hB_ne (h1.trans h2_eq.symm)

/-! ### Generic Point, `f_{P_0} = ξ x(L(Q) + R₀) + η y(L(Q) + R₀) + c`, and Exact Local Valuations -/

section LangRationalFunction

variable {p : ℕ} [hp : Fact p.Prime]

/-- `shortWeierstrassPointMap` commutes with `frobPtK` for ANY field hom `φ : F₁ →+* F₂` between `ZMod p`-algebras! -/
lemma shortWeierstrassPointMap_frobPtK {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [CharP F₁ p] [CharP F₂ p] [Algebra (ZMod p) F₁] [Algebra (ZMod p) F₂]
    (φ : F₁ →+* F₂) (hφ_zmod : ∀ c : ZMod p, φ (algebraMap (ZMod p) F₁ c) = algebraMap (ZMod p) F₂ c)
    {a b : ZMod p}
    (P : (shortWeierstrass (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)).toAffine.Point) :
    castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
      (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b))
      (frobPtK F₁ P) =
    frobPtK F₂ (castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
      (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)) P) := by
  cases P with
  | zero =>
    change castWeierstrassMap _ _ _ (frobPtK F₁ 0) = frobPtK F₂ (castWeierstrassMap _ _ _ 0)
    rw [map_zero, map_zero, map_zero]
  | some x y hns =>
    have hns1 : (shortWeierstrass (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)).toAffine.Nonsingular
        (x ^ p) (y ^ p) := by
      have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p F₁)
        (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b) x y).mpr hns
      rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
    have hns2 : (shortWeierstrass (algebraMap (ZMod p) F₂ a) (algebraMap (ZMod p) F₂ b)).toAffine.Nonsingular
        (φ x) (φ y) := by
      have h := (shortWeierstrass_nonsingular_map_iff φ
        (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b) x y).mpr hns
      rwa [hφ_zmod a, hφ_zmod b] at h
    have hns3 : (shortWeierstrass (algebraMap (ZMod p) F₂ a) (algebraMap (ZMod p) F₂ b)).toAffine.Nonsingular
        ((φ x) ^ p) ((φ y) ^ p) := by
      have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p F₂)
        (algebraMap (ZMod p) F₂ a) (algebraMap (ZMod p) F₂ b) (φ x) (φ y)).mpr hns2
      rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
    have hns3' : (shortWeierstrass (algebraMap (ZMod p) F₂ a) (algebraMap (ZMod p) F₂ b)).toAffine.Nonsingular
        (φ (x ^ p)) (φ (y ^ p)) := by rwa [map_pow, map_pow]
    rw [frobPtK_some F₁ hns hns1,
      castWeierstrassMap_some (hφ_zmod a) (hφ_zmod b) _ _ _ _ _ hns3' rfl,
      castWeierstrassMap_some (hφ_zmod a) (hφ_zmod b) _ _ _ _ _ hns2 rfl,
      frobPtK_some F₂ hns2 hns3]
    simp only [map_pow]

lemma shortWeierstrassPointMap_langPtK {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [CharP F₁ p] [CharP F₂ p] [Algebra (ZMod p) F₁] [Algebra (ZMod p) F₂]
    (φ : F₁ →+* F₂) (hφ_zmod : ∀ c : ZMod p, φ (algebraMap (ZMod p) F₁ c) = algebraMap (ZMod p) F₂ c)
    {a b : ZMod p}
    (P : (shortWeierstrass (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)).toAffine.Point) :
    castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
      (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b))
      (langPtK F₁ P) =
    langPtK F₂ (castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
      (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)) P) := by
  change castWeierstrassMap _ _ _ (frobPtK F₁ P - P) = frobPtK F₂ _ - _
  rw [map_sub, shortWeierstrassPointMap_frobPtK φ hφ_zmod P]; rfl

lemma map_lang_add_pt {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [CharP F₁ p] [CharP F₂ p] [Algebra (ZMod p) F₁] [Algebra (ZMod p) F₂]
    (φ : F₁ →+* F₂) (hφ_zmod : ∀ r : ZMod p, φ (algebraMap (ZMod p) F₁ r) = algebraMap (ZMod p) F₂ r)
    {a b : ZMod p} (P R : (shortWeierstrass (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)).toAffine.Point) :
    castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
        (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b))
        (langPtK F₁ P + R) =
      langPtK F₂ (castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
        (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)) P) +
      castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
        (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)) R := by
  rw [map_add, shortWeierstrassPointMap_langPtK φ hφ_zmod P]

lemma castWeierstrassMap_injective {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [DecidableEq K₁] [DecidableEq K₂] {a₀ b₀ : K₁} {a₁ b₁ a₂ b₂ : K₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f : (shortWeierstrass a₀ b₀).toAffine.Point →+ (shortWeierstrass a₁ b₁).toAffine.Point}
    (hf : Function.Injective f) :
    Function.Injective (castWeierstrassMap ha hb f) := by
  subst ha; subst hb; exact hf

lemma zmod_algebraMap_laurent {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    [CharP (LaurentSeries K) p] (r : ZMod p) :
    HahnSeries.C (algebraMap (ZMod p) K r) = algebraMap (ZMod p) (LaurentSeries K) r := by
  rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast, map_natCast]

lemma algebraMap_laurent_zmod {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    [CharP (LaurentSeries K) p] (r : ZMod p) :
    algebraMap K (LaurentSeries K) (algebraMap (ZMod p) K r) =
      algebraMap (ZMod p) (LaurentSeries K) r := by
  rw [algebraMap_laurent_eq_C, zmod_algebraMap_laurent]

/-- Exact `langPtK` of `ptO` in `LaurentSeries K`: `L(ptO) = Point.some XL YL hL` with
`XL.orderTop = -2` and `YL.orderTop = -3`! -/
lemma langPtK_ptO_spec (hp5 : 5 ≤ p) {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    [CharP (LaurentSeries K) p]
    (h2 : (2 : K) ≠ 0) (a b : ZMod p) :
    let aK := algebraMap (ZMod p) K a
    let bK := algebraMap (ZMod p) K b
    let ptO' : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries K) a)
        (algebraMap (ZMod p) (LaurentSeries K) b)).toAffine.Point :=
      WeierstrassCurve.Affine.Point.some (xO aK bK) (yO aK bK)
        (by
          rw [← zmod_algebraMap_laurent (K := K) a, ← zmod_algebraMap_laurent (K := K) b]
          exact ptO_nonsingular h2 aK bK)
    ∃ (XL YL : LaurentSeries K)
      (hnsL : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries K) a)
        (algebraMap (ZMod p) (LaurentSeries K) b)).toAffine.Nonsingular XL YL),
      langPtK (LaurentSeries K) ptO' = WeierstrassCurve.Affine.Point.some XL YL hnsL ∧
      XL.orderTop = ((-2 : ℤ) : WithTop ℤ) ∧
      YL.orderTop = ((-3 : ℤ) : WithTop ℤ) := by
  intro aK bK ptO'
  have hCa : (HahnSeries.C aK : LaurentSeries K) = algebraMap (ZMod p) (LaurentSeries K) a :=
    zmod_algebraMap_laurent (K := K) a
  have hCb : (HahnSeries.C bK : LaurentSeries K) = algebraMap (ZMod p) (LaurentSeries K) b :=
    zmod_algebraMap_laurent (K := K) b
  obtain ⟨hne, hXL_ord, hYL_of_eq⟩ := lang_laurent_orders hp5 (K := K) a b
  have hns0 : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries K) a)
      (algebraMap (ZMod p) (LaurentSeries K) b)).toAffine.Nonsingular (xO aK bK) (yO aK bK) := by
    rw [← hCa, ← hCb]; exact ptO_nonsingular h2 aK bK
  have hns0_neg : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries K) a)
      (algebraMap (ZMod p) (LaurentSeries K) b)).toAffine.Nonsingular (xO aK bK) (-(yO aK bK)) := by
    rw [shortWeierstrass_nonsingular_iff] at hns0 ⊢
    refine ⟨by rw [neg_sq]; exact hns0.1, ?_⟩
    rcases hns0.2 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [mul_neg, neg_ne_zero]; exact h)
  have hns_p : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries K) a)
      (algebraMap (ZMod p) (LaurentSeries K) b)).toAffine.Nonsingular ((xO aK bK) ^ p) ((yO aK bK) ^ p) := by
    have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p (LaurentSeries K))
      (algebraMap (ZMod p) (LaurentSeries K) a) (algebraMap (ZMod p) (LaurentSeries K) b)
      (xO aK bK) (yO aK bK)).mpr hns0
    rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
  have hlang_eq : langPtK (LaurentSeries K) ptO' =
      WeierstrassCurve.Affine.Point.some ((xO aK bK) ^ p) ((yO aK bK) ^ p) hns_p +
      (-WeierstrassCurve.Affine.Point.some (xO aK bK) (yO aK bK) hns0) := by
    change frobPtK (LaurentSeries K) ptO' - ptO' = _
    rw [sub_eq_add_neg, frobPtK_some (LaurentSeries K) hns0 hns_p]
  have hneg : -WeierstrassCurve.Affine.Point.some (xO aK bK) (yO aK bK) hns0 =
      WeierstrassCurve.Affine.Point.some (xO aK bK) (-(yO aK bK)) hns0_neg := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [shortWeierstrass_negY]
  rw [hneg, WeierstrassCurve.Affine.Point.add_of_X_ne hne] at hlang_eq
  have hsl : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries K) a)
      (algebraMap (ZMod p) (LaurentSeries K) b)).toAffine.slope
      ((xO aK bK) ^ p) (xO aK bK) ((yO aK bK) ^ p) (-(yO aK bK)) =
      ((yO aK bK) ^ p + yO aK bK) / ((xO aK bK) ^ p - xO aK bK) := by
    unfold WeierstrassCurve.Affine.slope; rw [ite_eq_right hne, sub_neg_eq_add]
  refine ⟨_, _, _, hlang_eq, ?_, ?_⟩
  · rw [shortWeierstrass_addX, hsl]; exact hXL_ord
  · rw [shortWeierstrass_addY, hsl]
    apply hYL_of_eq
    have hEq := (shortWeierstrass_equation_iff _ _ _ _).mp
      (WeierstrassCurve.Affine.nonsingular_add hns_p hns0_neg (fun h => hne h.1)).1
    rw [shortWeierstrass_addY, shortWeierstrass_addX, hsl, ← hCa, ← hCb] at hEq
    exact hEq

/-- Abstract polymorphic helper: for ANY field `FE` of char `p` containing `K` with a generic point
`(Xgen, Ygen)` and Laurent evaluations `eval P : FE →+* LaurentSeries L`, constructs `(Xphi, Yphi)`
of `Φ = L(Pgen) + R₀_FE`! Keeping `FE` abstract ensures `FractionRing (EllipticCoordRing ...)` is
never unfolded by `whnf` or the kernel. -/
private lemma exists_langPhi_of_generic (hp5 : 5 ≤ p)
    {K FE : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    [Field FE] [CharP FE p] [Algebra (ZMod p) FE]
    (a b : ZMod p)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point)
    (ιK : K →+* FE)
    (hιK_zmod : ∀ r : ZMod p, ιK (algebraMap (ZMod p) K r) = algebraMap (ZMod p) FE r)
    (Xgen Ygen : FE)
    (hgen_ns : (shortWeierstrass (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)).toAffine.Nonsingular Xgen Ygen)
    [CharP (AlgebraicClosure K) p] [CharP (LaurentSeries (AlgebraicClosure K)) p]
    (h2L : (2 : AlgebraicClosure K) ≠ 0)
    (eval : (shortWeierstrass (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
        (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))).toAffine.Point →
      (FE →+* LaurentSeries (AlgebraicClosure K)))
    (heval_K : ∀ P r, eval P (ιK r) =
      algebraMap (AlgebraicClosure K) (LaurentSeries (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K) r))
    (heval_X : ∀ P, eval P Xgen = laurentPtX h2L P)
    (heval_Y : ∀ P, eval P Ygen = laurentPtY h2L P) :
    let aK := algebraMap (ZMod p) K a
    let bK := algebraMap (ZMod p) K b
    let L := AlgebraicClosure K
    let aL := algebraMap K L aK
    let bL := algebraMap K L bK
    let ptO_zmod : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
        (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Point :=
      WeierstrassCurve.Affine.Point.some
        (xO (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b))
        (yO (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b))
        (by
          rw [← zmod_algebraMap_laurent (K := L) a, ← zmod_algebraMap_laurent (K := L) b]
          exact ptO_nonsingular h2L _ _)
    ∃ Xphi Yphi : FE,
      ∀ P : (shortWeierstrass aL bL).toAffine.Point,
        let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
        let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
            (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
        ∃ hns : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
            (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular
            (eval P Xphi) (eval P Yphi),
          WeierstrassCurve.Affine.Point.some (eval P Xphi) (eval P Yphi) hns =
            langPtK (LaurentSeries L) ptO_zmod +
              castWeierstrassMap (algebraMap_laurent_zmod (K := L) a) (algebraMap_laurent_zmod (K := L) b)
                (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _)
                (langPtK L P_zmod + R₀_zmod) := by
  intro aK bK L aL bL ptO_zmod
  let Pgen : (shortWeierstrass (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.some Xgen Ygen hgen_ns
  let R₀_FE : (shortWeierstrass (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)).toAffine.Point :=
    castWeierstrassMap (hιK_zmod a) (hιK_zmod b)
      (shortWeierstrassPointMap ιK aK bK) R₀
  let Φ : (shortWeierstrass (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)).toAffine.Point :=
    langPtK FE Pgen + R₀_FE
  have hL_zmod : ∀ r : ZMod p,
      algebraMap L (LaurentSeries L) (algebraMap (ZMod p) L r) =
        algebraMap (ZMod p) (LaurentSeries L) r :=
    algebraMap_laurent_zmod (K := L)
  have hCa : (HahnSeries.C aL : LaurentSeries L) = algebraMap (ZMod p) (LaurentSeries L) a := by
    change HahnSeries.C (algebraMap K L (algebraMap (ZMod p) K a)) = _
    rw [← IsScalarTower.algebraMap_apply (ZMod p) K L, zmod_algebraMap_laurent (K := L)]
  have hCb : (HahnSeries.C bL : LaurentSeries L) = algebraMap (ZMod p) (LaurentSeries L) b := by
    change HahnSeries.C (algebraMap K L (algebraMap (ZMod p) K b)) = _
    rw [← IsScalarTower.algebraMap_apply (ZMod p) K L, zmod_algebraMap_laurent (K := L)]
  have hptO_img : castWeierstrassMap hCa hCb (AddMonoidHom.id _) (ptO h2L aL bL) = ptO_zmod := by
    unfold ptO
    rw [castWeierstrassMap_some hCa hCb _ _ _ _ _ (by rw [← hCa, ← hCb]; exact ptO_nonsingular h2L aL bL) rfl]
    dsimp only [ptO_zmod]
    congr 1
  have heval_zmod : ∀ P (r : ZMod p), eval P (algebraMap (ZMod p) FE r) = algebraMap (ZMod p) (LaurentSeries L) r :=
    fun P r => by
      rw [← hιK_zmod r, heval_K P, ← IsScalarTower.algebraMap_apply (ZMod p) K L, hL_zmod r]
  have hmap_Φ : ∀ P : (shortWeierstrass aL bL).toAffine.Point,
      let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
        castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
          (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
      let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
        castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
          (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
          (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
      castWeierstrassMap (heval_zmod P a) (heval_zmod P b)
        (shortWeierstrassPointMap (eval P) (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)) Φ =
      langPtK (LaurentSeries L) ptO_zmod +
        castWeierstrassMap (hL_zmod a) (hL_zmod b)
          (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _)
          (langPtK L P_zmod + R₀_zmod) := by
    intro P P_zmod R₀_zmod
    have hPgen_img : castWeierstrassMap (heval_zmod P a) (heval_zmod P b)
        (shortWeierstrassPointMap (eval P) (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)) Pgen =
        ptO_zmod + castWeierstrassMap (hL_zmod a) (hL_zmod b)
          (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _) P_zmod := by
      obtain ⟨hnsP, hP_eq⟩ := laurentPt_eq_some h2L P
      have hns_z : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
          (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular (eval P Xgen) (eval P Ygen) := by
        rw [heval_X P, heval_Y P, ← hCa, ← hCb]; exact hnsP
      have hlhs : castWeierstrassMap (heval_zmod P a) (heval_zmod P b)
          (shortWeierstrassPointMap (eval P) (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)) Pgen =
          castWeierstrassMap hCa hCb (AddMonoidHom.id _) (laurentPt h2L P) := by
        rw [hP_eq,
          castWeierstrassMap_some (heval_zmod P a) (heval_zmod P b) _ _ _ _ _ hns_z rfl,
          castWeierstrassMap_some hCa hCb _ _ _ _ _ (by rw [← heval_X P, ← heval_Y P]; exact hns_z) rfl]
        simp only [heval_X P, heval_Y P]
      rw [hlhs]
      unfold laurentPt
      rw [map_add]
      have h2_part : castWeierstrassMap hCa hCb (AddMonoidHom.id _)
            (shortWeierstrassPointMap (HahnSeries.C : L →+* LaurentSeries L) aL bL P) =
          castWeierstrassMap (hL_zmod a) (hL_zmod b)
            (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _) P_zmod := by
        cases P with
        | zero =>
          dsimp only [P_zmod]
          rw [show (WeierstrassCurve.Affine.Point.zero : (shortWeierstrass aL bL).toAffine.Point) = 0 from rfl,
            map_zero, map_zero, map_zero, map_zero]
        | some x y hns =>
          have hns_zP : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular x y := by
            have hns' : (shortWeierstrass (algebraMap K L (algebraMap (ZMod p) K a))
                (algebraMap K L (algebraMap (ZMod p) K b))).toAffine.Nonsingular x y := hns
            rwa [← IsScalarTower.algebraMap_apply (ZMod p) K L a,
              ← IsScalarTower.algebraMap_apply (ZMod p) K L b] at hns'
          have hns_LL : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
              (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular
              (HahnSeries.C x) (HahnSeries.C y) := by
            rw [← hCa, ← hCb]
            exact (shortWeierstrass_nonsingular_map_iff (HahnSeries.C : L →+* LaurentSeries L) aL bL x y).mpr hns
          have hP_z : P_zmod = WeierstrassCurve.Affine.Point.some x y hns_zP :=
            castWeierstrassMap_some (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
              (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm _ _ _ _ _ hns_zP rfl
          rw [hP_z]
          change castWeierstrassMap hCa hCb (AddMonoidHom.id _)
              (WeierstrassCurve.Affine.Point.some (HahnSeries.C x) (HahnSeries.C y) _) =
            castWeierstrassMap (hL_zmod a) (hL_zmod b)
              (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _)
              (WeierstrassCurve.Affine.Point.some x y hns_zP)
          rw [castWeierstrassMap_some hCa hCb _ _ _ _ _ hns_LL rfl,
            castWeierstrassMap_some (hL_zmod a) (hL_zmod b) _ _ _ _ _
              (by simpa only [algebraMap_laurent_eq_C] using hns_LL) rfl]
          simp only [algebraMap_laurent_eq_C]
      exact congrArg₂ (· + ·) hptO_img h2_part
    have hR₀_img : castWeierstrassMap (heval_zmod P a) (heval_zmod P b)
        (shortWeierstrassPointMap (eval P) (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)) R₀_FE =
        castWeierstrassMap (hL_zmod a) (hL_zmod b)
          (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _) R₀_zmod := by
      cases R₀ with
      | zero =>
        dsimp only [R₀_FE, R₀_zmod]
        rw [show (WeierstrassCurve.Affine.Point.zero : (shortWeierstrass aK bK).toAffine.Point) = 0 from rfl,
          map_zero, map_zero, map_zero, map_zero]
      | some x y hns =>
        have hns_FE : (shortWeierstrass (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)).toAffine.Nonsingular
            (ιK x) (ιK y) := by
          have h := (shortWeierstrass_nonsingular_map_iff ιK aK bK x y).mpr hns
          rwa [hιK_zmod a, hιK_zmod b] at h
        have hns_L : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
            (algebraMap K L x) (algebraMap K L y) := by
          have h := (shortWeierstrass_nonsingular_map_iff (algebraMap K L) aK bK x y).mpr hns
          rwa [← IsScalarTower.algebraMap_apply (ZMod p) K L a,
            ← IsScalarTower.algebraMap_apply (ZMod p) K L b] at h
        have hns_LL : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
            (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular
            (algebraMap L (LaurentSeries L) (algebraMap K L x))
            (algebraMap L (LaurentSeries L) (algebraMap K L y)) := by
          have h := (shortWeierstrass_nonsingular_map_iff (algebraMap L (LaurentSeries L)) _ _ _ _).mpr hns_L
          rwa [hL_zmod a, hL_zmod b] at h
        have hR1 : R₀_FE = WeierstrassCurve.Affine.Point.some (ιK x) (ιK y) hns_FE :=
          castWeierstrassMap_some (hιK_zmod a) (hιK_zmod b) _ _ _ _ _ hns_FE rfl
        have hR2 : R₀_zmod = WeierstrassCurve.Affine.Point.some (algebraMap K L x) (algebraMap K L y) hns_L :=
          castWeierstrassMap_some (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm _ _ _ _ _ hns_L rfl
        have heval_K' : ∀ r : K, eval P (ιK r) = algebraMap L (LaurentSeries L) (algebraMap K L r) := heval_K P
        rw [hR1, hR2,
          castWeierstrassMap_some (heval_zmod P a) (heval_zmod P b) _ _ _ _ _
            (by rw [heval_K' x, heval_K' y]; exact hns_LL) rfl,
          castWeierstrassMap_some (hL_zmod a) (hL_zmod b) _ _ _ _ _ hns_LL rfl]
        simp only [heval_K']
    dsimp only [Φ]
    rw [map_add, shortWeierstrassPointMap_langPtK (eval P) (heval_zmod P) Pgen,
      hPgen_img, hR₀_img, map_add (langPtK (LaurentSeries L)),
      ← shortWeierstrassPointMap_langPtK (algebraMap L (LaurentSeries L)) hL_zmod P_zmod,
      add_assoc, ← map_add]
  have hΦ_ne0 : Φ ≠ 0 := by
    intro h0
    have hm := hmap_Φ 0
    dsimp only at hm
    rw [h0, map_zero] at hm
    obtain ⟨XL, YL, hnsL, hL_eq, hXL_ord, _⟩ := langPtK_ptO_spec hp5 (K := L) h2L a b
    set S₀ := langPtK L (castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
        (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _)
        (0 : (shortWeierstrass aL bL).toAffine.Point)) +
      castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
        (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
        (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
    rw [hL_eq] at hm
    cases hS₀ : S₀ with
    | zero =>
      rw [hS₀, show (WeierstrassCurve.Affine.Point.zero : (shortWeierstrass (algebraMap (ZMod p) L a)
        (algebraMap (ZMod p) L b)).toAffine.Point) = 0 from rfl, map_zero, add_zero] at hm
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hm.symm
    | some xS yS hS =>
      rw [hS₀] at hm
      have hnsS : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
          (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular
          (algebraMap L (LaurentSeries L) xS) (algebraMap L (LaurentSeries L) yS) := by
        have h := (shortWeierstrass_nonsingular_map_iff (algebraMap L (LaurentSeries L)) _ _ _ _).mpr hS
        rwa [hL_zmod a, hL_zmod b] at h
      rw [castWeierstrassMap_some (hL_zmod a) (hL_zmod b) _ _ _ _ _ hnsS rfl] at hm
      have hne_X : XL ≠ algebraMap L (LaurentSeries L) xS := by
        intro heq
        rw [heq, algebraMap_laurent_eq_C] at hXL_ord
        have hge := orderTop_C_ge_zero xS
        rw [hXL_ord] at hge
        exact absurd hge (by decide)
      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne_X] at hm
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hm.symm
  rcases hΦ_some : Φ with _ | ⟨Xphi, Yphi, hnsPhi⟩
  · exact absurd hΦ_some hΦ_ne0
  refine ⟨Xphi, Yphi, fun P => ?_⟩
  have hns_φPhi : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
      (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular (eval P Xphi) (eval P Yphi) := by
    have h := (shortWeierstrass_nonsingular_map_iff (eval P) _ _ _ _).mpr hnsPhi
    rwa [heval_zmod P a, heval_zmod P b] at h
  refine ⟨hns_φPhi, ?_⟩
  have hm := hmap_Φ P
  rw [hΦ_some, castWeierstrassMap_some (heval_zmod P a) (heval_zmod P b) _ _ _ _ _ hns_φPhi rfl] at hm
  exact hm

/-- Helper for `exists_langRatFn_spec`: instantiates `exists_langPhi_of_generic` on the concrete
function field `FE = FractionRing (EllipticCoordRing K 1 aK bK)`. -/
private lemma exists_langPhi_coords (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    (a b : ZMod p)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point) :
    let aK := algebraMap (ZMod p) K a
    let bK := algebraMap (ZMod p) K b
    let L := AlgebraicClosure K
    let aL := algebraMap K L aK
    let bL := algebraMap K L bK
    have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    have hcharLL : CharP (LaurentSeries L) p :=
      charP_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective p
    have h2L : (2 : L) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd; omega
    let ptO_zmod : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
        (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Point :=
      WeierstrassCurve.Affine.Point.some
        (xO (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b))
        (yO (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b))
        (by
          rw [← zmod_algebraMap_laurent (K := L) a, ← zmod_algebraMap_laurent (K := L) b]
          exact ptO_nonsingular h2L _ _)
    ∃ Xphi Yphi : FractionRing (EllipticCoordRing K 1 aK bK),
      ∀ P : (shortWeierstrass aL bL).toAffine.Point,
        let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
        let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
            (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
        ∃ hns : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
            (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular
            (ιField h2L P (mapFracHom (algebraMap K L) aK bK Xphi))
            (ιField h2L P (mapFracHom (algebraMap K L) aK bK Yphi)),
          WeierstrassCurve.Affine.Point.some
              (ιField h2L P (mapFracHom (algebraMap K L) aK bK Xphi))
              (ιField h2L P (mapFracHom (algebraMap K L) aK bK Yphi)) hns =
            langPtK (LaurentSeries L) ptO_zmod +
              castWeierstrassMap (algebraMap_laurent_zmod (K := L) a) (algebraMap_laurent_zmod (K := L) b)
                (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _)
                (langPtK L P_zmod + R₀_zmod) := by
  intro aK bK L aL bL hcharL hcharLL h2L ptO_zmod
  have h2K : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  let FE := FractionRing (EllipticCoordRing K 1 aK bK)
  have hcharFE : CharP FE p := charP_of_injective_algebraMap (algebraMap K FE).injective p
  let _ : Algebra (ZMod p) FE := ZMod.algebra FE p
  have hFE_zmod : ∀ r : ZMod p, algebraMap K FE (algebraMap (ZMod p) K r) = algebraMap (ZMod p) FE r := fun r => by
    rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast, map_natCast]
  let Xgen : FE := algebraMap (EllipticCoordRing K 1 aK bK) FE ⟨X, 0⟩
  let Ygen : FE := algebraMap (EllipticCoordRing K 1 aK bK) FE ⟨0, 1⟩
  have hgen_eq : Ygen ^ 2 = Xgen ^ 3 + algebraMap (ZMod p) FE a * Xgen + algebraMap (ZMod p) FE b := by
    rw [← hFE_zmod a, ← hFE_zmod b,
      IsScalarTower.algebraMap_apply K (EllipticCoordRing K 1 aK bK) FE,
      IsScalarTower.algebraMap_apply K (EllipticCoordRing K 1 aK bK) FE]
    dsimp only [Xgen, Ygen]
    rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_add]
    congr 1
    have hX2 : (⟨X, 0⟩ : EllipticCoordRing K 1 aK bK) ^ 2 = ⟨X ^ 2, 0⟩ := by
      rw [pow_two]; apply EllipticCoordRing.ext
      · change X * X + EllipticCoordRing.H 1 aK bK * 0 * 0 = X ^ 2; ring
      · change X * 0 + 0 * X = 0; ring
    have hX3 : (⟨X, 0⟩ : EllipticCoordRing K 1 aK bK) ^ 3 = ⟨X ^ 3, 0⟩ := by
      rw [pow_succ, hX2]; apply EllipticCoordRing.ext
      · change X ^ 2 * X + EllipticCoordRing.H 1 aK bK * 0 * 0 = X ^ 3; ring
      · change X ^ 2 * 0 + 0 * X = 0; ring
    have hY2 : (⟨0, 1⟩ : EllipticCoordRing K 1 aK bK) ^ 2 = ⟨X ^ 3 + C aK * X + C bK, 0⟩ := by
      rw [pow_two]; apply EllipticCoordRing.ext
      · change (0 : K[X]) * 0 + EllipticCoordRing.H 1 aK bK * 1 * 1 = X ^ 3 + C aK * X + C bK
        unfold EllipticCoordRing.H; simp
      · change (0 : K[X]) * 1 + 1 * 0 = 0; ring
    rw [hY2, hX3]
    apply EllipticCoordRing.ext
    · change X ^ 3 + C aK * X + C bK = (X ^ 3 + (C aK * X + EllipticCoordRing.H 1 aK bK * 0 * 0)) + C bK
      ring
    · change (0 : K[X]) = (0 + (C aK * 0 + 0 * X)) + 0
      ring
  have hgen_ns : (shortWeierstrass (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)).toAffine.Nonsingular
      Xgen Ygen := by
    rw [shortWeierstrass_nonsingular_iff]
    refine ⟨hgen_eq, Or.inr ?_⟩
    have h2FE : (2 : FE) ≠ 0 := by
      have : (2 : FE) = algebraMap K FE 2 := (map_ofNat (algebraMap K FE) 2).symm
      rw [this]; exact (map_ne_zero_iff _ (algebraMap K FE).injective).mpr h2K
    have hY_ne : Ygen ≠ 0 := by
      intro h0
      have h1 : (⟨0, 1⟩ : EllipticCoordRing K 1 aK bK) = 0 :=
        IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
      have h2' := congrArg EllipticCoordRing.snd h1
      exact one_ne_zero h2'
    exact mul_ne_zero h2FE hY_ne
  let eval : (shortWeierstrass aL bL).toAffine.Point → (FE →+* LaurentSeries L) := fun P =>
    (ιField h2L P).toRingHom.comp (mapFracHom (algebraMap K L) aK bK)
  have heval_K : ∀ P r, eval P (algebraMap K FE r) = algebraMap L (LaurentSeries L) (algebraMap K L r) := fun P r => by
    dsimp only [eval]
    rw [RingHom.comp_apply, mapFracHom_algebraMap_base, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  have heval_X : ∀ P, eval P Xgen = laurentPtX h2L P := fun P => by
    dsimp only [eval, Xgen]
    rw [RingHom.comp_apply, mapFracHom_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ιField_algebraMap]
    have hmapX : EllipticCoordRing.mapRingHom (algebraMap K L) aK bK ⟨X, 0⟩ = ⟨X, 0⟩ := by
      apply EllipticCoordRing.ext <;> simp [EllipticCoordRing.mapRingHom]
    rw [hmapX, ιRing_X]
  have heval_Y : ∀ P, eval P Ygen = laurentPtY h2L P := fun P => by
    dsimp only [eval, Ygen]
    rw [RingHom.comp_apply, mapFracHom_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ιField_algebraMap]
    have hmapY : EllipticCoordRing.mapRingHom (algebraMap K L) aK bK ⟨0, 1⟩ = ⟨0, 1⟩ := by
      apply EllipticCoordRing.ext <;> simp [EllipticCoordRing.mapRingHom]
    rw [hmapY, ιRing_Y]
  exact exists_langPhi_of_generic hp5 a b R₀ (algebraMap K FE) hFE_zmod Xgen Ygen hgen_ns h2L eval heval_K heval_X heval_Y

/-- Existence & exact local valuations of the Lang rational function `fP0_c = ξ x(L(Q) + R₀) + η y(L(Q) + R₀) + c`
in `FractionRing (EllipticCoordRing K 1 aK bK)`! -/
theorem exists_langRatFn_spec (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    (a b : ZMod p)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point)
    (ξ η : ZMod p) (hξη : ξ ≠ 0 ∨ η ≠ 0) (c : K) :
    let aK := algebraMap (ZMod p) K a
    let bK := algebraMap (ZMod p) K b
    let L := AlgebraicClosure K
    let aL := algebraMap K L aK
    let bL := algebraMap K L bK
    let mInf : ℕ := if η ≠ 0 then 3 else 2
    have h2L : (2 : L) ≠ 0 := by
      have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
      intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd; omega
    ∃ fP0_c : FractionRing (EllipticCoordRing K 1 aK bK),
      (∀ P : (shortWeierstrass aL bL).toAffine.Point,
        let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
        let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
            (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
        let S := langPtK L P_zmod + R₀_zmod
        (S = 0 → (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c)).orderTop =
          ((-(mInf : ℤ) : ℤ) : WithTop ℤ)) ∧
        (∀ xS yS hS, S = WeierstrassCurve.Affine.Point.some xS yS hS →
          ((0 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c)).orderTop ∧
          (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c)).coeff 0 =
            algebraMap (ZMod p) L ξ * xS + algebraMap (ZMod p) L η * yS + algebraMap K L c)) := by
  intro aK bK L aL bL mInf h2L
  let FE := FractionRing (EllipticCoordRing K 1 aK bK)
  have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hcharLL : CharP (LaurentSeries L) p :=
    charP_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective p
  have hL_zmod : ∀ r : ZMod p,
      algebraMap L (LaurentSeries L) (algebraMap (ZMod p) L r) =
        algebraMap (ZMod p) (LaurentSeries L) r :=
    algebraMap_laurent_zmod (K := L)
  obtain ⟨Xphi, Yphi, hPhi_spec⟩ := exists_langPhi_coords hp5 a b R₀
  let fP0_c : FE := algebraMap K FE (algebraMap (ZMod p) K ξ) * Xphi +
      algebraMap K FE (algebraMap (ZMod p) K η) * Yphi + algebraMap K FE c
  refine ⟨fP0_c, fun P => ?_⟩
  intro P_zmod R₀_zmod S
  let φ : FE →+* LaurentSeries L :=
    (ιField h2L P).toRingHom.comp (mapFracHom (algebraMap K L) aK bK)
  have hφ_K : ∀ r : K, φ (algebraMap K FE r) = HahnSeries.C (algebraMap K L r) := fun r => by
    dsimp only [φ]
    rw [RingHom.comp_apply, mapFracHom_algebraMap_base, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.commutes, algebraMap_laurent_eq_C]
  let Ximg : LaurentSeries L := ιField h2L P (mapFracHom (algebraMap K L) aK bK Xphi)
  let Yimg : LaurentSeries L := ιField h2L P (mapFracHom (algebraMap K L) aK bK Yphi)
  have hφ_f : ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c) =
      HahnSeries.C (algebraMap (ZMod p) L ξ) * Ximg +
      HahnSeries.C (algebraMap (ZMod p) L η) * Yimg +
      HahnSeries.C (algebraMap K L c) := by
    change φ fP0_c = _
    dsimp only [fP0_c]
    rw [map_add, map_add, map_mul, map_mul, hφ_K, hφ_K, hφ_K,
      ← IsScalarTower.algebraMap_apply (ZMod p) K L ξ,
      ← IsScalarTower.algebraMap_apply (ZMod p) K L η]
    rfl
  obtain ⟨hns_φPhi, hm⟩ := hPhi_spec P
  obtain ⟨XL, YL, hnsL, hL_eq, hXL_ord, hYL_ord⟩ := langPtK_ptO_spec hp5 (K := L) h2L a b
  rw [hL_eq] at hm
  constructor
  · -- Case 1: `S = 0` (`P ∈ SInf`): `orderTop = -mInf`!
    intro hS0
    have hS0' : langPtK L P_zmod + R₀_zmod = 0 := hS0
    rw [hS0', map_zero, add_zero] at hm
    rcases WeierstrassCurve.Affine.Point.some.inj hm with ⟨hXeq, hYeq⟩
    rw [hφ_f]
    dsimp only [Ximg, Yimg]
    rw [hXeq, hYeq]
    by_cases hη : η ≠ 0
    · have hmInf : mInf = 3 := ite_eq_left hη
      rw [hmInf]
      have hηL : algebraMap (ZMod p) L η ≠ 0 := (map_ne_zero_iff _ (algebraMap (ZMod p) L).injective).mpr hη
      have htY : (HahnSeries.C (algebraMap (ZMod p) L η) * YL).orderTop = ((-3 : ℤ) : WithTop ℤ) := by
        rw [HahnSeries.orderTop_mul, orderTop_C_of_ne hηL, hYL_ord]; rfl
      have htX : ((-3 : ℤ) : WithTop ℤ) < (HahnSeries.C (algebraMap (ZMod p) L ξ) * XL).orderTop := by
        rw [HahnSeries.orderTop_mul, hXL_ord]
        exact lt_of_lt_of_le (by decide : ((-3 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) + (-2 : ℤ))
          (add_le_add (orderTop_C_ge_zero _) le_rfl)
      have htC : ((-3 : ℤ) : WithTop ℤ) < (HahnSeries.C (algebraMap K L c) : LaurentSeries L).orderTop :=
        lt_of_lt_of_le (by decide) (orderTop_C_ge_zero _)
      have hrew : HahnSeries.C (algebraMap (ZMod p) L ξ) * XL +
            HahnSeries.C (algebraMap (ZMod p) L η) * YL + HahnSeries.C (algebraMap K L c) =
          HahnSeries.C (algebraMap (ZMod p) L η) * YL +
            (HahnSeries.C (algebraMap (ZMod p) L ξ) * XL + HahnSeries.C (algebraMap K L c)) := by ring
      rw [hrew, HahnSeries.orderTop_add_eq_left (by rw [htY]; exact orderTop_add_gt_of htX htC), htY]
      rfl
    · push Not at hη
      have hmInf : mInf = 2 := ite_eq_right (not_not.mpr hη)
      have hξ : ξ ≠ 0 := hξη.resolve_right (not_not.mpr hη)
      have hξL : algebraMap (ZMod p) L ξ ≠ 0 := (map_ne_zero_iff _ (algebraMap (ZMod p) L).injective).mpr hξ
      rw [hmInf, hη, map_zero, map_zero, zero_mul, add_zero]
      have htX : (HahnSeries.C (algebraMap (ZMod p) L ξ) * XL).orderTop = ((-2 : ℤ) : WithTop ℤ) := by
        rw [HahnSeries.orderTop_mul, orderTop_C_of_ne hξL, hXL_ord]; rfl
      have htC : ((-2 : ℤ) : WithTop ℤ) < (HahnSeries.C (algebraMap K L c) : LaurentSeries L).orderTop :=
        lt_of_lt_of_le (by decide) (orderTop_C_ge_zero _)
      rw [HahnSeries.orderTop_add_eq_left (by rwa [htX]), htX]; rfl
  · -- Case 2: `S = Point.some xS yS hS` (`P ∉ SInf`): `orderTop ≥ 0` and `coeff 0 = ξ xS + η yS + c`!
    intro xS yS hS hSeq
    have hSeq' : langPtK L P_zmod + R₀_zmod = WeierstrassCurve.Affine.Point.some xS yS hS := hSeq
    rw [hSeq'] at hm
    have hnsS : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
        (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular
        (HahnSeries.C xS) (HahnSeries.C yS) := by
      have h := (shortWeierstrass_nonsingular_map_iff (algebraMap L (LaurentSeries L)) _ _ _ _).mpr hS
      rwa [hL_zmod a, hL_zmod b, algebraMap_laurent_eq_C, algebraMap_laurent_eq_C] at h
    rw [castWeierstrassMap_some (hL_zmod a) (hL_zmod b) _ _ _ _ _
      (by simpa only [algebraMap_laurent_eq_C] using hnsS) rfl] at hm
    simp only [algebraMap_laurent_eq_C] at hm
    have hS_iff := (shortWeierstrass_nonsingular_iff _ _ xS yS).mp hS
    have hL_eq_C : YL ^ 2 = XL ^ 3 + HahnSeries.C (algebraMap (ZMod p) L a) * XL +
        HahnSeries.C (algebraMap (ZMod p) L b) := by
      have h := (shortWeierstrass_equation_iff _ _ _ _).mp hnsL.1
      rwa [← hL_zmod a, ← hL_zmod b, algebraMap_laurent_eq_C, algebraMap_laurent_eq_C] at h
    obtain ⟨hneX, hx1, hx2, hy1, _⟩ := add_const_laurent_orders h2L hS_iff.1 hS_iff.2 hL_eq_C hXL_ord hYL_ord
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hneX] at hm
    rcases WeierstrassCurve.Affine.Point.some.inj hm with ⟨hXeq, hYeq⟩
    have hsl : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
        (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.slope XL (HahnSeries.C xS) YL (HahnSeries.C yS) =
        (YL - HahnSeries.C yS) / (XL - HahnSeries.C xS) := by
      unfold WeierstrassCurve.Affine.slope; rw [ite_eq_right hneX]
    have hdx : ((1 : ℤ) : WithTop ℤ) ≤ (Ximg - HahnSeries.C xS).orderTop := by
      change ((1 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K L) aK bK Xphi) - HahnSeries.C xS).orderTop
      rw [hXeq, shortWeierstrass_addX, hsl]
      by_cases hy : yS = 0
      · rw [hx2 hy]; decide
      · rw [hx1 hy]
    have hdy : ((1 : ℤ) : WithTop ℤ) ≤ (Yimg - HahnSeries.C yS).orderTop := by
      change ((1 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K L) aK bK Yphi) - HahnSeries.C yS).orderTop
      rw [hYeq, shortWeierstrass_addY, hsl]; exact hy1
    have hdiff : ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c) -
        HahnSeries.C (algebraMap (ZMod p) L ξ * xS + algebraMap (ZMod p) L η * yS + algebraMap K L c) =
        HahnSeries.C (algebraMap (ZMod p) L ξ) * (Ximg - HahnSeries.C xS) +
        HahnSeries.C (algebraMap (ZMod p) L η) * (Yimg - HahnSeries.C yS) := by
      rw [hφ_f]; simp only [map_add, map_mul]; ring
    have hdiff_ge1 : ((1 : ℤ) : WithTop ℤ) ≤
        (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c) -
          HahnSeries.C (algebraMap (ZMod p) L ξ * xS + algebraMap (ZMod p) L η * yS + algebraMap K L c)).orderTop := by
      rw [hdiff]
      exact orderTop_add_ge
        (by simpa only [zero_add] using orderTop_mul_ge (dx := 0) (dy := 1) (orderTop_C_ge_zero (algebraMap (ZMod p) L ξ)) hdx)
        (by simpa only [zero_add] using orderTop_mul_ge (dx := 0) (dy := 1) (orderTop_C_ge_zero (algebraMap (ZMod p) L η)) hdy)
    have hrew : ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c) =
        HahnSeries.C (algebraMap (ZMod p) L ξ * xS + algebraMap (ZMod p) L η * yS + algebraMap K L c) +
        (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c) -
          HahnSeries.C (algebraMap (ZMod p) L ξ * xS + algebraMap (ZMod p) L η * yS + algebraMap K L c)) := by ring
    refine ⟨?_, ?_⟩
    · rw [hrew]
      exact orderTop_add_ge (orderTop_C_ge_zero _) (le_trans (by decide) hdiff_ge1)
    · have h0 : (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c) -
          HahnSeries.C (algebraMap (ZMod p) L ξ * xS + algebraMap (ZMod p) L η * yS + algebraMap K L c)).coeff 0 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide : ((0 : ℤ) : WithTop ℤ) < (1 : ℤ)) hdiff_ge1)
      rw [hrew, HahnSeries.coeff_add, h0, add_zero, HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl]

end LangRationalFunction

end LangFunctionAndDenominator


/-! ### 6C-2a. Multi-Pole Set `S_∞(R₀)`, Monic Denominator `H`, Numerator `N_{P_0}`, and Triangular `d`-Jet Surjectivity -/

section MultiPoleDenominatorAndJets

open Polynomial

local instance instIsDomainEllipticCoordRingOne'' {K : Type*} [Field K] {a b : K} :
    IsDomain (EllipticCoordRing K 1 a b) :=
  EllipticCoordRing.isDomain_of_ne_zero one_ne_zero

/-- Helper for `exists_multiPole_H_and_NP0`: builds the `n`-element pole set `SInf`, its
`K`-rational affine sum `QSigmaK`, and the monic `K`-rational denominator `H ∈ E0_K`! -/
private lemma exists_multiPole_SInf_and_H {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point) :
    let aK := algebraMap (ZMod p) K a
    let bK := algebraMap (ZMod p) K b
    let L := AlgebraicClosure K
    let aL := algebraMap K L aK
    let bL := algebraMap K L bK
    let n : ℕ := Fintype.card (shortWeierstrass a b).toAffine.Point
    have h2L : (2 : L) ≠ 0 := by
      have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
      intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd; omega
    ∃ (SInf : Finset (shortWeierstrass aL bL).toAffine.Point)
      (QSigmaK : (shortWeierstrass aK bK).toAffine.Point)
      (H : EllipticCoordRing K 1 aK bK),
      let δ : ℕ := if QSigmaK = 0 then 0 else 1
      let eO : ℕ := if R₀ = 0 then 1 else 0
      SInf.card = n ∧
      (∀ P : (shortWeierstrass aL bL).toAffine.Point,
        let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
        let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
            (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
        P ∈ SInf ↔ langPtK L P_zmod + R₀_zmod = 0) ∧
      ((0 : (shortWeierstrass aL bL).toAffine.Point) ∈ SInf ↔ R₀ = 0) ∧
      H ≠ 0 ∧
      (EllipticCoordRing.normPoly H).degree = ((n - eO + δ : ℕ) : WithBot ℕ) ∧
      (∀ P : AffPt aL bL,
        (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H)).orderTop =
          (((if P.1 ∈ SInf then 1 else 0) +
            (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) : ℕ) : ℤ)) := by
  intro aK bK L aL bL n h2L
  have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hKL_zmod : ∀ r : ZMod p, algebraMap K L (algebraMap (ZMod p) K r) = algebraMap (ZMod p) L r :=
    fun r => (IsScalarTower.algebraMap_apply (ZMod p) K L r).symm
  have haL_eq : aL = algebraMap (ZMod p) L a := hKL_zmod a
  have hbL_eq : bL = algebraMap (ZMod p) L b := hKL_zmod b
  obtain ⟨mK, _, hcard_K⟩ := FiniteField.card K p
  obtain ⟨Q₀_z, hQ₀_z⟩ := exists_langPt_eq_neg_of_mem_K hp5 mK.2 hΔ K hcard_K R₀
  -- Map `W_{ZMod p}.Point → W_{aL, bL}.Point` and `W_{zmod L}.Point ≃ W_{aL, bL}.Point`:
  let toZmod : (shortWeierstrass aL bL).toAffine.Point →+
      (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
    castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _)
  let fromZmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point →+
      (shortWeierstrass aL bL).toAffine.Point :=
    castWeierstrassMap haL_eq.symm hbL_eq.symm (AddMonoidHom.id _)
  have hto_from : ∀ P, toZmod (fromZmod P) = P := fun P => by
    cases P with
    | zero => change toZmod (fromZmod 0) = 0; simp
    | some x y hns =>
      have hns1 : (shortWeierstrass aL bL).toAffine.Nonsingular x y := by rwa [haL_eq, hbL_eq]
      dsimp only [toZmod, fromZmod]
      rw [castWeierstrassMap_some haL_eq.symm hbL_eq.symm _ _ _ _ _ hns1 rfl,
        castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hns rfl]
  have hfrom_to : ∀ P, fromZmod (toZmod P) = P := fun P => by
    cases P with
    | zero => change fromZmod (toZmod 0) = 0; simp
    | some x y hns =>
      have hns1 : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular x y := by
        rwa [← haL_eq, ← hbL_eq]
      dsimp only [toZmod, fromZmod]
      rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hns1 rfl,
        castWeierstrassMap_some haL_eq.symm hbL_eq.symm _ _ _ _ _ hns rfl]
  let embFp : (shortWeierstrass a b).toAffine.Point →+
      (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
    shortWeierstrassPointMap (algebraMap (ZMod p) L) a b
  have hembFp_inj : Function.Injective embFp := shortWeierstrassPointMap_injective _ _ _
  have hker_lang : ∀ P : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point,
      langPtK L P = 0 ↔ ∃ A : (shortWeierstrass a b).toAffine.Point, embFp A = P := fun P => by
    have hsub : langPtK L P = 0 ↔ frobPtK L P = P := sub_eq_zero
    rw [hsub]
    constructor
    · intro hfix
      cases P with
      | zero => exact ⟨0, map_zero embFp⟩
      | some x y hns =>
        have hns_p : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
            (x ^ p) (y ^ p) := by
          have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p L) _ _ x y).mpr hns
          rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
        rw [frobPtK_some L hns hns_p] at hfix
        rcases WeierstrassCurve.Affine.Point.some.inj hfix with ⟨hx, hy⟩
        obtain ⟨x₀, hx₀⟩ := (frob_fix_iff_mem_zmod x).mp hx
        obtain ⟨y₀, hy₀⟩ := (frob_fix_iff_mem_zmod y).mp hy
        have hns₀ : (shortWeierstrass a b).toAffine.Nonsingular x₀ y₀ :=
          (shortWeierstrass_nonsingular_map_iff (algebraMap (ZMod p) L) a b x₀ y₀).mp (by rwa [hx₀, hy₀])
        refine ⟨WeierstrassCurve.Affine.Point.some x₀ y₀ hns₀, ?_⟩
        change WeierstrassCurve.Affine.Point.some (algebraMap (ZMod p) L x₀) (algebraMap (ZMod p) L y₀) _ = _
        simp only [hx₀, hy₀]
    · rintro ⟨A, rfl⟩
      cases A with
      | zero => change frobPtK L (embFp 0) = embFp 0; rw [map_zero, map_zero]
      | some x₀ y₀ hns₀ =>
        have hnsL : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
            (algebraMap (ZMod p) L x₀) (algebraMap (ZMod p) L y₀) :=
          (shortWeierstrass_nonsingular_map_iff (algebraMap (ZMod p) L) a b x₀ y₀).mpr hns₀
        have hxp : (algebraMap (ZMod p) L x₀) ^ p = algebraMap (ZMod p) L x₀ := by
          rw [← map_pow, ZMod.pow_card]
        have hyp : (algebraMap (ZMod p) L y₀) ^ p = algebraMap (ZMod p) L y₀ := by
          rw [← map_pow, ZMod.pow_card]
        have hnsL' : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
            ((algebraMap (ZMod p) L x₀) ^ p) ((algebraMap (ZMod p) L y₀) ^ p) := by rwa [hxp, hyp]
        change frobPtK L (WeierstrassCurve.Affine.Point.some _ _ hnsL) =
          WeierstrassCurve.Affine.Point.some _ _ hnsL
        rw [frobPtK_some L hnsL hnsL']
        simp only [hxp, hyp]
  let SInf : Finset (shortWeierstrass aL bL).toAffine.Point :=
    Finset.univ.image fun A : (shortWeierstrass a b).toAffine.Point => fromZmod (Q₀_z + embFp A)
  have hSInf_card : SInf.card = n := by
    rw [Finset.card_image_of_injective]
    · rfl
    · intro A₁ A₂ h
      have h1 := congrArg toZmod h
      rw [hto_from, hto_from] at h1
      exact hembFp_inj (add_left_cancel h1)
  have hSInf_iff : ∀ P : (shortWeierstrass aL bL).toAffine.Point,
      P ∈ SInf ↔ langPtK L (toZmod P) +
        castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀ = 0 := by
    intro P
    simp only [SInf, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, rfl⟩
      rw [hto_from, map_add, (hker_lang (embFp A)).mpr ⟨A, rfl⟩, add_zero, hQ₀_z, neg_add_cancel]
    · intro h0
      have hlang_sub : langPtK L (toZmod P - Q₀_z) = 0 := by
        rw [map_sub, hQ₀_z, sub_neg_eq_add]; exact h0
      obtain ⟨A, hA⟩ := (hker_lang _).mp hlang_sub
      refine ⟨A, ?_⟩
      have hsum : Q₀_z + embFp A = toZmod P := by rw [hA]; abel
      rw [hsum, hfrom_to]
  -- Step 3: Affine part `SInfAff : Multiset (AffPt aL bL)` and its `frobQ`-invariance!
  let SInfAff_fs : Finset (AffPt aL bL) :=
    (SInf.erase 0).attach.image fun P => ⟨P.1, Finset.ne_of_mem_erase P.2⟩
  let SInfAff : Multiset (AffPt aL bL) := SInfAff_fs.val
  have hmem_SInfAff : ∀ P : AffPt aL bL, P ∈ SInfAff ↔ P.1 ∈ SInf := fun P => by
    change P ∈ SInfAff_fs ↔ P.1 ∈ SInf
    simp only [SInfAff_fs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hx, hEq⟩; rw [← congrArg Subtype.val hEq]; exact Finset.mem_of_mem_erase hx
    · intro hP; exact ⟨P.1, Finset.mem_erase.mpr ⟨P.2, hP⟩, Subtype.ext rfl⟩
  have hcount_SInfAff : ∀ P : AffPt aL bL, SInfAff.count P = if P.1 ∈ SInf then 1 else 0 := fun P => by
    change Multiset.count P SInfAff_fs.val = _
    by_cases h : P.1 ∈ SInf
    · have hmem : P ∈ SInfAff_fs.val := (hmem_SInfAff P).mpr h
      rw [ite_eq_left h, Multiset.count_eq_one_of_mem SInfAff_fs.nodup hmem]
    · have hnot : P ∉ SInfAff_fs.val := fun hm => h ((hmem_SInfAff P).mp hm)
      rw [ite_eq_right h, Multiset.count_eq_zero_of_notMem hnot]
  have h0_mem_SInf : (0 : (shortWeierstrass aL bL).toAffine.Point) ∈ SInf ↔ R₀ = 0 := by
    rw [hSInf_iff 0]
    have h0z : toZmod 0 = 0 := map_zero toZmod
    rw [h0z, map_zero, zero_add]
    constructor
    · intro h0
      have h1 := congrArg fromZmod h0
      rw [map_zero] at h1
      have hcomp : fromZmod (castWeierstrassMap haL_eq hbL_eq
          (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀) =
          shortWeierstrassPointMap (algebraMap K L) aK bK R₀ := by
        cases R₀ with
        | zero => change fromZmod (castWeierstrassMap _ _ _ (shortWeierstrassPointMap _ _ _ 0)) = shortWeierstrassPointMap _ _ _ 0; simp only [map_zero]
        | some x y hns =>
          have hnsL := (shortWeierstrass_nonsingular_map_iff (algebraMap K L) aK bK x y).mpr hns
          have hnsZ : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
              (algebraMap K L x) (algebraMap K L y) := by rwa [← haL_eq, ← hbL_eq]
          dsimp only [fromZmod]
          rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hnsZ rfl,
            castWeierstrassMap_some haL_eq.symm hbL_eq.symm _ _ _ _ _ hnsL rfl]
          rfl
      rw [hcomp] at h1
      exact shortWeierstrassPointMap_injective (algebraMap K L) aK bK (h1.trans (map_zero _).symm)
    · rintro rfl; exact map_zero _
  have hSInfAff_card : SInfAff.card = n - (if R₀ = 0 then 1 else 0) := by
    change SInfAff_fs.card = _
    have hinj : Function.Injective (fun P : {x // x ∈ SInf.erase 0} => (⟨P.1, Finset.ne_of_mem_erase P.2⟩ : AffPt aL bL)) :=
      fun x y h => Subtype.ext (congrArg (fun q : AffPt aL bL => q.1) h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    by_cases hR0 : R₀ = 0
    · rw [ite_eq_left hR0, Finset.card_erase_of_mem (h0_mem_SInf.mpr hR0), hSInf_card]
    · rw [ite_eq_right hR0, Finset.erase_eq_of_notMem (mt h0_mem_SInf.mp hR0), hSInf_card, Nat.sub_zero]
  -- `frobQAlgClos K` permutes `SInf` and `SInfAff`!
  let σ := frobQAlgClos K
  have hσa := frobQAlgClos_algebraMap K aK
  have hσb := frobQAlgClos_algebraMap K bK
  have hσ_zmod : ∀ r : ZMod p, σ.toRingHom (algebraMap (ZMod p) L r) = algebraMap (ZMod p) L r := fun r => by
    change σ (algebraMap (ZMod p) L r) = algebraMap (ZMod p) L r
    rw [← hKL_zmod r]; exact frobQAlgClos_algebraMap K _
  let σPt := pointAutOfFixed σ hσa hσb
  let σAff := affPtAut σ hσa hσb
  have hσ_SInf : ∀ P : (shortWeierstrass aL bL).toAffine.Point, σPt P ∈ SInf ↔ P ∈ SInf := by
    intro P
    have hcomm : toZmod (σPt P) =
        castWeierstrassMap (hσ_zmod a) (hσ_zmod b)
          (shortWeierstrassPointMap σ.toRingHom (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)) (toZmod P) := by
      cases P with
      | zero =>
        change toZmod (σPt 0) = castWeierstrassMap _ _ _ (toZmod 0)
        simp only [map_zero]
      | some x y hns =>
        have hns1 : (shortWeierstrass aL bL).toAffine.Nonsingular (σ x) (σ y) := by
          have h := (shortWeierstrass_nonsingular_map_iff σ.toRingHom aL bL x y).mpr hns
          rwa [show σ.toRingHom aL = aL from hσa, show σ.toRingHom bL = bL from hσb] at h
        have hnsZ : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular x y := by
          rwa [← haL_eq, ← hbL_eq]
        have hnsZ1 : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular (σ x) (σ y) := by
          rwa [← haL_eq, ← hbL_eq]
        have hσPt_some : σPt (WeierstrassCurve.Affine.Point.some x y hns) =
            WeierstrassCurve.Affine.Point.some (σ x) (σ y) hns1 :=
          pointAutOfFixed_some σ hσa hσb ⟨WeierstrassCurve.Affine.Point.some x y hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩
        rw [hσPt_some]
        dsimp only [toZmod]
        rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hnsZ1 rfl,
          castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hnsZ rfl,
          castWeierstrassMap_some (hσ_zmod a) (hσ_zmod b)
            (shortWeierstrassPointMap σ.toRingHom (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b))
            _ _ _ _ hnsZ1 rfl]
    have hσR₀ : castWeierstrassMap (hσ_zmod a) (hσ_zmod b)
        (shortWeierstrassPointMap σ.toRingHom (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b))
        (castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀) =
        castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀ := by
      cases R₀ with
      | zero =>
        change castWeierstrassMap _ _ _ (castWeierstrassMap _ _ _ (shortWeierstrassPointMap _ _ _ 0)) =
          castWeierstrassMap _ _ _ (shortWeierstrassPointMap _ _ _ 0)
        simp only [map_zero]
      | some x y hns =>
        have hnsZ : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
            (algebraMap K L x) (algebraMap K L y) := by
          have h := (shortWeierstrass_nonsingular_map_iff (algebraMap K L) aK bK x y).mpr hns
          rwa [hKL_zmod a, hKL_zmod b] at h
        have hnsZσ : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
            (σ.toRingHom (algebraMap K L x)) (σ.toRingHom (algebraMap K L y)) := by
          change (shortWeierstrass _ _).toAffine.Nonsingular (σ (algebraMap K L x)) (σ (algebraMap K L y))
          rw [frobQAlgClos_algebraMap, frobQAlgClos_algebraMap]; exact hnsZ
        rw [castWeierstrassMap_some haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) _ _ _ _ hnsZ rfl,
          castWeierstrassMap_some (hσ_zmod a) (hσ_zmod b)
            (shortWeierstrassPointMap σ.toRingHom (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b))
            _ _ _ _ hnsZσ rfl]
        have hxσ : σ.toRingHom (algebraMap K L x) = algebraMap K L x := frobQAlgClos_algebraMap K x
        have hyσ : σ.toRingHom (algebraMap K L y) = algebraMap K L y := frobQAlgClos_algebraMap K y
        simp only [hxσ, hyσ]
    set τ := castWeierstrassMap (hσ_zmod a) (hσ_zmod b)
      (shortWeierstrassPointMap σ.toRingHom (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b))
    have hτ_lang : τ (langPtK L (toZmod P)) = langPtK L (τ (toZmod P)) :=
      shortWeierstrassPointMap_langPtK σ.toRingHom hσ_zmod (toZmod P)
    rw [hSInf_iff, hSInf_iff]
    conv_lhs => rw [hcomm, ← hτ_lang, ← hσR₀, ← map_add τ]
    constructor
    · intro h0
      have hinj : Function.Injective τ :=
        castWeierstrassMap_injective (hσ_zmod a) (hσ_zmod b)
          (shortWeierstrassPointMap_injective σ.toRingHom _ _)
      exact hinj (h0.trans (map_zero τ).symm)
    · intro h0; rw [h0, map_zero τ]
  have hSInfAff_frob : SInfAff.map σAff = SInfAff := by
    apply Multiset.ext.mpr
    intro P
    have hbij : Function.Bijective σAff := σAff.bijective
    obtain ⟨Q, rfl⟩ := hbij.2 P
    rw [Multiset.count_map_eq_count' _ _ hbij.1, hcount_SInfAff, hcount_SInfAff]
    have hiff : (σAff Q).1 ∈ SInf ↔ Q.1 ∈ SInf := by
      have hpt : (σAff Q).1 = σPt Q.1 := (pointAutOfFixed_some σ hσa hσb Q).symm
      rw [hpt]; exact hσ_SInf Q.1
    by_cases hQ : Q.1 ∈ SInf
    · rw [ite_eq_left hQ, ite_eq_left (hiff.mpr hQ)]
    · rw [ite_eq_right hQ, ite_eq_right (mt hiff.mp hQ)]
  -- Step 4: Descend `QSigma = divSum SInfAff` to `QSigmaK ∈ E(K)`!
  let QSigma : (shortWeierstrass aL bL).toAffine.Point := AffPt.divSum SInfAff
  have hQSigma_fix : σPt QSigma = QSigma := by
    dsimp only [QSigma, σPt]
    rw [pointAutOfFixed_divSum σ hσa hσb SInfAff, hSInfAff_frob]
  have hex_QSigmaK : ∃ QSigmaK : (shortWeierstrass aK bK).toAffine.Point,
      shortWeierstrassPointMap (algebraMap K L) aK bK QSigmaK = QSigma := by
    cases hQ : QSigma with
    | zero => exact ⟨0, map_zero _⟩
    | some x y hns =>
      have hQ_fix : σPt (WeierstrassCurve.Affine.Point.some x y hns) =
          WeierstrassCurve.Affine.Point.some x y hns := by rwa [hQ] at hQSigma_fix
      rw [pointAutOfFixed_some σ hσa hσb ⟨WeierstrassCurve.Affine.Point.some x y hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩] at hQ_fix
      have hQ_fix' : WeierstrassCurve.Affine.Point.some (σ x) (σ y)
            ((affPtAut σ hσa hσb ⟨WeierstrassCurve.Affine.Point.some x y hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩).ns) =
          WeierstrassCurve.Affine.Point.some x y hns := hQ_fix
      rcases WeierstrassCurve.Affine.Point.some.inj hQ_fix' with ⟨hx, hy⟩
      obtain ⟨xK, hxK⟩ := (frobQAlgClos_fixed_iff K x).mp hx
      obtain ⟨yK, hyK⟩ := (frobQAlgClos_fixed_iff K y).mp hy
      have hxK' : algebraMap K L xK = x := hxK
      have hyK' : algebraMap K L yK = y := hyK
      have hnsK : (shortWeierstrass aK bK).toAffine.Nonsingular xK yK :=
        (shortWeierstrass_nonsingular_map_iff (algebraMap K L) aK bK xK yK).mp (by rwa [hxK', hyK'])
      refine ⟨WeierstrassCurve.Affine.Point.some xK yK hnsK, ?_⟩
      change WeierstrassCurve.Affine.Point.some (algebraMap K L xK) (algebraMap K L yK) _ = _
      simp only [hxK', hyK']
  obtain ⟨QSigmaK, hQSigmaK⟩ := hex_QSigmaK
  have hQSigma_eq0 : QSigma = 0 ↔ QSigmaK = 0 := by
    rw [← hQSigmaK]
    exact ⟨fun h => shortWeierstrassPointMap_injective _ _ _ (h.trans (map_zero _).symm),
      fun h => by rw [h, map_zero]⟩
  -- Step 5: Build `D_H` of `divSum = 0` and descend monic `H` to `E0_K`!
  let D_H : Multiset (AffPt aL bL) :=
    if h : QSigma = 0 then SInfAff else AffPt.neg ⟨QSigma, h⟩ ::ₘ SInfAff
  have hDH_sum : AffPt.divSum D_H = 0 := by
    dsimp only [D_H]
    split_ifs with h
    · exact h
    · rw [AffPt.divSum_cons, AffPt.neg_val]; change -QSigma + QSigma = 0; exact neg_add_cancel QSigma
  have hDH_card : D_H.card = n - (if R₀ = 0 then 1 else 0) + (if QSigmaK = 0 then 0 else 1) := by
    dsimp only [D_H]
    by_cases h : QSigma = 0
    · rw [dite_eq_left h, ite_eq_left (hQSigma_eq0.mp h), add_zero, hSInfAff_card]
    · rw [dite_eq_right h, ite_eq_right (mt hQSigma_eq0.mpr h), Multiset.card_cons, hSInfAff_card]
  have hDH_count : ∀ P : AffPt aL bL, D_H.count P =
      (if P.1 ∈ SInf then 1 else 0) +
      (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) := fun P => by
    dsimp only [D_H]
    by_cases h : QSigma = 0
    · have hK0 : QSigmaK = 0 := hQSigma_eq0.mp h
      have h2_0 : (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) = 0 :=
        ite_eq_right (fun hc => hc.1 hK0)
      rw [dite_eq_left h, hcount_SInfAff, h2_0, add_zero]
    · have hKne : QSigmaK ≠ 0 := mt hQSigma_eq0.mpr h
      rw [dite_eq_right h, Multiset.count_cons, hcount_SInfAff]
      congr 1
      have hneg_eq : (AffPt.neg ⟨QSigma, h⟩).1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) := by
        rw [AffPt.neg_val, map_neg, hQSigmaK]
      by_cases hP : P = AffPt.neg ⟨QSigma, h⟩
      · subst hP
        rw [ite_eq_left rfl, ite_eq_left (⟨hKne, hneg_eq⟩ : QSigmaK ≠ 0 ∧ (AffPt.neg ⟨QSigma, h⟩).1 = _)]
      · have hP1 : P.1 ≠ shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) :=
          fun he => hP (Subtype.ext (he.trans hneg_eq.symm))
        rw [ite_eq_right hP, ite_eq_right (fun hc : QSigmaK ≠ 0 ∧ P.1 = _ => hP1 hc.2)]
  have hDH_frob : D_H.map σAff = D_H := by
    dsimp only [D_H]
    split_ifs with h
    · exact hSInfAff_frob
    · rw [Multiset.map_cons, hSInfAff_frob]
      congr 1
      apply Subtype.ext
      rw [(pointAutOfFixed_some σ hσa hσb (AffPt.neg ⟨QSigma, h⟩)).symm, AffPt.neg_val, map_neg, hQSigma_fix]
  -- Obtain monic `H : E0_K` (separating `D_H = 0` where `H = 1` vs `D_H ≠ 0` where `2 ≤ D_H.card`!)
  have hex_H : ∃ H : EllipticCoordRing K 1 aK bK,
      (EllipticCoordRing.normPoly H).degree = ((D_H.card : ℕ) : WithBot ℕ) ∧
      Ideal.span ({EllipticCoordRing.toCoordRing aL bL (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H)} : Set _) =
        AffPt.divIdeal D_H := by
    by_cases hDH0 : D_H = 0
    · refine ⟨1, ?_, ?_⟩
      · rw [hDH0, Multiset.card_zero]
        have h1 : (1 : EllipticCoordRing K 1 aK bK) = algebraMap K _ 1 := (map_one _).symm
        rw [h1, EllipticCoordRing.normPoly_algebraMap, one_pow, Polynomial.degree_C one_ne_zero]; rfl
      · rw [hDH0, AffPt.divIdeal_zero, map_one, map_one, Ideal.span_singleton_one]
    · have hDH_ge2 : 2 ≤ D_H.card := by
        by_contra hlt
        have hle1 : D_H.card ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · exact hDH0 (Multiset.card_eq_zero.mp h0)
        · obtain ⟨P, hP⟩ := Multiset.card_eq_one.mp h1
          rw [hP, ← Multiset.cons_zero, AffPt.divSum_cons, AffPt.divSum_zero, add_zero] at hDH_sum
          exact P.2 hDH_sum
      obtain ⟨HL, hHL_deg, hHL_coeff, hHL_sp, _, _⟩ := AffPt.exists_monic_of_divSum_eq_zero D_H hDH_sum
      have hHL_monic : EllipticCoordRing.IsMonicDeg HL D_H.card := ⟨hDH_ge2, hHL_deg, hHL_coeff⟩
      obtain ⟨H, hH_map⟩ := frobQ_descent_monic K hHL_monic hHL_sp hDH_frob
      refine ⟨H, ?_, ?_⟩
      · rw [← EllipticCoordRing.degInf_mapRingHom (algebraMap K L), hH_map]; exact hHL_deg
      · rw [hH_map]; exact hHL_sp
  obtain ⟨H, hH_deg, hH_sp⟩ := hex_H
  have hH_ne : H ≠ 0 := by
    intro h0; rw [h0, EllipticCoordRing.normPoly_zero, Polynomial.degree_zero] at hH_deg
    exact WithBot.bot_ne_coe hH_deg
  have hH_val : ∀ P : AffPt aL bL,
      (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H)).orderTop =
        (((if P.1 ∈ SInf then 1 else 0) +
          (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) : ℕ) : ℤ) := fun P => by
    rw [ιRing_orderTop_eq_count h2L hH_sp P, hDH_count P]
  refine ⟨SInf, QSigmaK, H, hSInf_card, hSInf_iff, h0_mem_SInf, hH_ne, ?_, hH_val⟩
  rw [hH_deg, hDH_card]

/-- Helper for `exists_multiPole_H_and_NP0`: bounds `degInf NP0 ≤ mInf * (n + δ)` from `NP0 = H^{mInf} * fP0_c`
and the order-at-`O` lower bound on `fP0_c`. -/
private lemma multiPole_NP0_deg_le {K : Type*} [Field K]
    {aK bK : K} (h2L : (2 : AlgebraicClosure K) ≠ 0)
    {n mInf δ : ℕ} (hn_pos : 1 ≤ n) (eO_eq : Bool)
    {H NP0 : EllipticCoordRing K 1 aK bK} {fP0_c : FractionRing (EllipticCoordRing K 1 aK bK)}
    (hH_ne : H ≠ 0)
    (hH_deg : (EllipticCoordRing.normPoly H).degree = (((n - (if eO_eq then 1 else 0) + δ : ℕ) : ℕ) : WithBot ℕ))
    (hNP0_FE : algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) NP0 =
      (algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) H) ^ mInf * fP0_c)
    (hf0_ge : ((-(if eO_eq then (mInf : ℤ) else 0) : ℤ) : WithTop ℤ) ≤
      (ιField h2L (0 : (shortWeierstrass (algebraMap K (AlgebraicClosure K) aK)
        (algebraMap K (AlgebraicClosure K) bK)).toAffine.Point)
        (mapFracHom (algebraMap K (AlgebraicClosure K)) aK bK fP0_c)).orderTop) :
    (EllipticCoordRing.normPoly NP0).degree ≤ ((mInf * (n + δ) : ℕ) : WithBot ℕ) := by
  let L := AlgebraicClosure K
  by_cases hN0 : NP0 = 0
  · rw [hN0, EllipticCoordRing.normPoly_zero, Polynomial.degree_zero]; exact bot_le
  have hNP0_L_ne : EllipticCoordRing.mapRingHom (algebraMap K L) aK bK NP0 ≠ 0 :=
    fun h0 => hN0 (EllipticCoordRing.mapRingHom_injective _ _ _ (h0.trans (map_zero _).symm))
  have h0_eq : ιRing h2L 0 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK NP0) =
      (ιRing h2L 0 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H)) ^ mInf *
      ιField h2L 0 (mapFracHom (algebraMap K L) aK bK fP0_c) := by
    have h1 := congrArg (fun w => ιField h2L 0 (mapFracHom (algebraMap K L) aK bK w)) hNP0_FE
    rw [mapFracHom_algebraMap, map_mul, map_pow, mapFracHom_algebraMap,
      ιField_algebraMap, map_mul, map_pow, ιField_algebraMap] at h1
    exact h1
  have hHL_ne : EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H ≠ 0 :=
    fun h0 => hH_ne (EllipticCoordRing.mapRingHom_injective _ _ _ (h0.trans (map_zero _).symm))
  set dH : ℕ := n - (if eO_eq then 1 else 0) + δ
  have hH_natDeg : (EllipticCoordRing.normPoly (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H)).natDegree = dH := by
    have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hHL_ne
    have hd := (EllipticCoordRing.degInf_mapRingHom (algebraMap K L) H).trans hH_deg
    rw [Polynomial.degree_eq_natDegree hne] at hd
    exact WithBot.coe_injective hd
  have hH0_ord : (ιRing h2L 0 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H)).orderTop =
      ((-(dH : ℤ) : ℤ) : WithTop ℤ) := by
    rw [ιRing_zero_orderTop h2L hHL_ne, hH_natDeg]; push_cast; rfl
  have hH0_pow := orderTop_pow_of_eq hH0_ord mInf
  have hN0_ord : ((-((EllipticCoordRing.normPoly (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK NP0)).natDegree : ℤ) : ℤ) : WithTop ℤ) =
      (((mInf : ℤ) * -(dH : ℤ) : ℤ) : WithTop ℤ) +
        (ιField h2L 0 (mapFracHom (algebraMap K L) aK bK fP0_c)).orderTop := by
    have h1 := congrArg HahnSeries.orderTop h0_eq
    rw [ιRing_zero_orderTop h2L hNP0_L_ne, HahnSeries.orderTop_mul, hH0_pow] at h1
    push_cast at h1 ⊢; exact h1
  have hge := add_le_add (le_rfl (a := (((mInf : ℤ) * -(dH : ℤ) : ℤ) : WithTop ℤ))) hf0_ge
  rw [← hN0_ord, ← WithTop.coe_add] at hge
  have hle_z := WithTop.coe_le_coe.mp hge
  set Ndeg := (EllipticCoordRing.normPoly (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK NP0)).natDegree
  have hnat_le : Ndeg ≤ mInf * (n + δ) := by
    cases eO_eq with
    | true =>
      have hdH : dH = n - 1 + δ := rfl
      have hle1 : (mInf : ℤ) * -((n - 1 + δ : ℕ) : ℤ) + -(mInf : ℤ) ≤ -(Ndeg : ℤ) := by
        simpa only [hdH, ↓reduceIte] using hle_z
      have hsub : ((n - 1 + δ : ℕ) : ℤ) + 1 = ((n + δ : ℕ) : ℤ) := by omega
      have hprod : (mInf : ℤ) * -((n - 1 + δ : ℕ) : ℤ) + -(mInf : ℤ) = -((mInf * (n + δ) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, ← hsub]; ring
      rw [hprod] at hle1; omega
    | false =>
      have hdH : dH = n + δ := by dsimp only [dH]; simp
      have hle1 : (mInf : ℤ) * -((n + δ : ℕ) : ℤ) ≤ -(Ndeg : ℤ) := by
        simpa only [hdH, Bool.false_eq_true, ↓reduceIte, neg_zero, add_zero] using hle_z
      have hprod : (mInf : ℤ) * -((n + δ : ℕ) : ℤ) = -((mInf * (n + δ) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hprod] at hle1; omega
  rw [← EllipticCoordRing.degInf_mapRingHom (algebraMap K L) NP0]
  have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hNP0_L_ne
  rw [Polynomial.degree_eq_natDegree hne]
  exact WithBot.coe_le_coe.mpr hnat_le

/-- For any finite field `K` of char `p ≥ 5` and any `R₀ ∈ E(K)`, constructs:
- the finite pole set `SInf : Finset (W_L.Point)` of exact size `n = |E(𝔽_p)|` (`P ∈ SInf ↔ L(P) + R₀ = 0`),
- the `K`-rational affine sum `QSigmaK : W_K.Point` of `SInf \ {0}`, with `δ := if QSigmaK = 0 then 0 else 1`,
- a monic `H ∈ EllipticCoordRing K 1 aK bK` (`H ≠ 0`) with exact degree `n - e_O + δ` and exact divisor `SInfAff + δ · (-QSigma)`,
- and the numerator `NP0 ∈ EllipticCoordRing K 1 aK bK` such that `NP0 = H^{mInf} * fP0_c` in `FE_K`! -/
theorem exists_multiPole_H_and_NP0 {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point)
    (ξ η : ZMod p) (hξη : ξ ≠ 0 ∨ η ≠ 0) (c : K) :
    let aK := algebraMap (ZMod p) K a
    let bK := algebraMap (ZMod p) K b
    let L := AlgebraicClosure K
    let aL := algebraMap K L aK
    let bL := algebraMap K L bK
    let n : ℕ := Fintype.card (shortWeierstrass a b).toAffine.Point
    let mInf : ℕ := if η ≠ 0 then 3 else 2
    have h2K : (2 : K) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd; omega
    have h2L : (2 : L) ≠ 0 := by
      have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
      intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd; omega
    ∃ (fP0_c : FractionRing (EllipticCoordRing K 1 aK bK))
      (SInf : Finset (shortWeierstrass aL bL).toAffine.Point)
      (QSigmaK : (shortWeierstrass aK bK).toAffine.Point)
      (H NP0 : EllipticCoordRing K 1 aK bK),
      let δ : ℕ := if QSigmaK = 0 then 0 else 1
      let eO : ℕ := if R₀ = 0 then 1 else 0
      -- 1. `SInf` characterizes `L(P) + R₀ = 0` and has exact size `n`:
      SInf.card = n ∧
      (∀ P : (shortWeierstrass aL bL).toAffine.Point,
        let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
        let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
            (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
        P ∈ SInf ↔ langPtK L P_zmod + R₀_zmod = 0) ∧
      -- 2. Exact `fP0_c` valuations at ALL `P ∈ E(L)`:
      (∀ P ∈ SInf, (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c)).orderTop =
        ((-(mInf : ℤ) : ℤ) : WithTop ℤ)) ∧
      (∀ P ∉ SInf,
        let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
        let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
            (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
        ∀ xS yS hS, langPtK L P_zmod + R₀_zmod = WeierstrassCurve.Affine.Point.some xS yS hS →
          ((0 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c)).orderTop ∧
          (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c)).coeff 0 =
            algebraMap (ZMod p) L ξ * xS + algebraMap (ZMod p) L η * yS + algebraMap K L c) ∧
      -- 3. `H ≠ 0`, exact degree `n - eO + δ`, exact valuations at all `P ∈ E(L)`:
      H ≠ 0 ∧
      (EllipticCoordRing.normPoly H).degree = ((n - eO + δ : ℕ) : WithBot ℕ) ∧
      (∀ P : AffPt aL bL,
        (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK H)).orderTop =
          (((if P.1 ∈ SInf then 1 else 0) +
            (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) : ℕ) : ℤ)) ∧
      -- 4. `NP0 = H^{mInf} * fP0_c` in `FE_K`, with exact degree & vanishing at `-QSigmaK`:
      algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) NP0 =
        (algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) H) ^ mInf * fP0_c ∧
      (EllipticCoordRing.normPoly NP0).degree ≤ ((mInf * (n + δ) : ℕ) : WithBot ℕ) ∧
      (QSigmaK ≠ 0 → ((mInf : ℤ) : WithTop ℤ) ≤ (ιRing h2K (-QSigmaK) NP0).orderTop) := by
  intro aK bK L aL bL n mInf h2K h2L
  have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hKL_zmod : ∀ r : ZMod p, algebraMap K L (algebraMap (ZMod p) K r) = algebraMap (ZMod p) L r :=
    fun r => (IsScalarTower.algebraMap_apply (ZMod p) K L r).symm
  have haL_eq : aL = algebraMap (ZMod p) L a := hKL_zmod a
  have hbL_eq : bL = algebraMap (ZMod p) L b := hKL_zmod b
  let toZmod : (shortWeierstrass aL bL).toAffine.Point →+
      (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
    castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _)
  obtain ⟨fP0_c, hfP0_spec⟩ := exists_langRatFn_spec hp5 (K := K) a b R₀ ξ η hξη c
  obtain ⟨SInf, QSigmaK, H, hSInf_card, hSInf_iff, h0_mem_SInf, hH_ne, hH_deg, hH_val⟩ :=
    exists_multiPole_SInf_and_H hp5 hΔ R₀
  -- Step 6: Prove `H^{mInf} * fP0_c` lies in `E0_K` (giving `NP0`) with exact degree & `-QSigmaK` vanishing!
  let fP0_c' : FractionRing (EllipticCoordRing K 1 aK bK) := fP0_c
  obtain ⟨⟨A, ⟨B, hB_mem⟩⟩, hf_eq⟩ := IsLocalization.surj (nonZeroDivisors (EllipticCoordRing K 1 aK bK)) fP0_c'
  have hf_eq' : fP0_c' * algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) B =
      algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) A := hf_eq
  have hB_ne : B ≠ 0 := nonZeroDivisors.ne_zero hB_mem
  have hBL_ne : EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B ≠ 0 :=
    fun h0 => hB_ne (EllipticCoordRing.mapRingHom_injective _ _ _ (h0.trans (map_zero _).symm))
  -- Generic lower bound on `orderTop (ιField P fP0_c')` for EVERY `P ∈ E(L)`:
  have hf_ge_all : ∀ P : (shortWeierstrass aL bL).toAffine.Point,
      ((-(if P ∈ SInf then (mInf : ℤ) else 0) : ℤ) : WithTop ℤ) ≤
        (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c')).orderTop := fun P => by
    have hsp := hfP0_spec P
    by_cases hP : P ∈ SInf
    · rw [ite_eq_left hP, hsp.1 ((hSInf_iff P).mp hP)]
    · rw [ite_eq_right hP, neg_zero]
      have hSne : langPtK L (toZmod P) +
          castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀ ≠ 0 :=
        mt (hSInf_iff P).mpr hP
      cases hS : langPtK L (toZmod P) +
          castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀ with
      | zero => exact absurd hS hSne
      | some xS yS hSns => exact (hsp.2 xS yS hSns hS).1
  -- Check affine valuation of `H^{mInf} * fP0_c` at every `P : AffPt aL bL`:
  have hval_prod : ∀ P : AffPt aL bL,
      (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B)).orderTop +
        (((if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then mInf else 0 : ℕ) : ℤ) : WithTop ℤ) ≤
      (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK (H ^ mInf * A))).orderTop := by
    intro P
    have hmul_F : ιField h2L P.1 (mapFracHom (algebraMap K L) aK bK fP0_c') *
        ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B) =
        ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK A) := by
      have h1 := congrArg (fun w => ιField h2L P.1 (mapFracHom (algebraMap K L) aK bK w)) hf_eq'
      rw [map_mul, mapFracHom_algebraMap, mapFracHom_algebraMap, map_mul,
        ιField_algebraMap, ιField_algebraMap] at h1
      exact h1
    have hHm : (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK (H ^ mInf))).orderTop =
        (((mInf : ℤ) * ((if P.1 ∈ SInf then 1 else 0) +
          (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) : ℕ) : ℤ) : WithTop ℤ) := by
      rw [map_pow, map_pow, orderTop_pow_of_eq (hH_val P) mInf]
    have hf_ge := hf_ge_all P.1
    rw [map_mul, map_mul, HahnSeries.orderTop_mul, ← hmul_F, HahnSeries.orderTop_mul, hHm]
    have hcomm : ∀ x y z : WithTop ℤ, x + (y + z) = z + (x + y) := fun x y z => by ac_rfl
    rw [hcomm]
    refine add_le_add le_rfl ?_
    have hstep := add_le_add (le_rfl (a := (((mInf : ℤ) * ((if P.1 ∈ SInf then 1 else 0) +
      (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then 1 else 0) : ℕ) : ℤ) : WithTop ℤ))) hf_ge
    refine le_trans ?_ hstep
    rw [← WithTop.coe_add]
    apply WithTop.coe_le_coe.mpr
    split_ifs <;> push_cast <;> linarith
  have hdvd_L : EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B ∣
      EllipticCoordRing.mapRingHom (algebraMap K L) aK bK (H ^ mInf * A) := by
    have hΔL : (shortWeierstrass aL bL).Δ ≠ 0 := by
      have hmapΔ : (shortWeierstrass aL bL).Δ = algebraMap (ZMod p) L (shortWeierstrass a b).Δ := by
        simp only [shortWeierstrass_Δ, haL_eq, hbL_eq, map_neg, map_add, map_mul, map_pow, map_ofNat]
      rw [hmapΔ]; exact (map_ne_zero_iff _ (algebraMap (ZMod p) L).injective).mpr hΔ
    refine dvd_of_forall_orderTop_le h2L hΔL hBL_ne fun P => ?_
    have h := hval_prod P
    have hnn : ((0 : ℤ) : WithTop ℤ) ≤
        (((if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) then mInf else 0 : ℕ) : ℤ) : WithTop ℤ) :=
      WithTop.coe_le_coe.mpr (by positivity)
    refine le_trans ?_ h
    calc (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B)).orderTop
        = (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B)).orderTop + ((0 : ℤ) : WithTop ℤ) := by
          cases (ιRing h2L P.1 _).orderTop <;> simp
      _ ≤ _ := add_le_add le_rfl hnn
  obtain ⟨NP0, hNP0_mul⟩ := dvd_of_mapRingHom_dvd hdvd_L
  have hNP0_FE : algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) NP0 =
      (algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) H) ^ mInf * fP0_c' := by
    have hB_FE : algebraMap (EllipticCoordRing K 1 aK bK) (FractionRing (EllipticCoordRing K 1 aK bK)) B ≠ 0 :=
      fun h0 => hB_ne (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ hB_FE
    rw [← map_mul, mul_comm NP0 B, ← hNP0_mul, map_mul, map_pow, mul_assoc, hf_eq']
  -- Bound `degInf NP0 ≤ mInf * (n + δ)` via `multiPole_NP0_deg_le`:
  have hNP0_deg : (EllipticCoordRing.normPoly NP0).degree ≤
      ((mInf * (n + (if QSigmaK = 0 then 0 else 1)) : ℕ) : WithBot ℕ) := by
    have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨0⟩
    have hf0_ge : ((-(if decide (R₀ = 0) then (mInf : ℤ) else 0) : ℤ) : WithTop ℤ) ≤
        (ιField h2L 0 (mapFracHom (algebraMap K L) aK bK fP0_c')).orderTop := by
      have h0 := hf_ge_all 0
      by_cases hR0 : R₀ = 0
      · simp only [hR0, decide_true, ↓reduceIte]; rwa [ite_eq_left (h0_mem_SInf.mpr hR0)] at h0
      · simp only [hR0, decide_false, Bool.false_eq_true, ↓reduceIte]
        rwa [ite_eq_right (mt h0_mem_SInf.mp hR0)] at h0
    have hH_deg' : (EllipticCoordRing.normPoly H).degree =
        (((n - (if decide (R₀ = 0) then 1 else 0) + (if QSigmaK = 0 then 0 else 1) : ℕ) : ℕ) : WithBot ℕ) := by
      by_cases hR0 : R₀ = 0 <;> simp only [hR0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hH_deg ⊢ <;> exact hH_deg
    exact multiPole_NP0_deg_le h2L hn_pos (decide (R₀ = 0)) hH_ne hH_deg' hNP0_FE hf0_ge
  -- Check `v_{-QSigmaK}(NP0) ≥ mInf` when `QSigmaK ≠ 0`!
  have hNP0_van : QSigmaK ≠ 0 → ((mInf : ℤ) : WithTop ℤ) ≤ (ιRing h2K (-QSigmaK) NP0).orderTop := by
    intro hKne
    have hL_ne : shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK) ≠ 0 :=
      fun h0 => hKne (neg_eq_zero.mp (shortWeierstrassPointMap_injective _ _ _ (h0.trans (map_zero _).symm)))
    let P_neg : AffPt aL bL := ⟨shortWeierstrassPointMap (algebraMap K L) aK bK (-QSigmaK), hL_ne⟩
    have hval := hval_prod P_neg
    rw [ite_eq_left ⟨hKne, rfl⟩, hNP0_mul, map_mul, map_mul, HahnSeries.orderTop_mul] at hval
    have hB_ord : (ιRing h2L P_neg.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B)).orderTop =
        ((ιRing h2L P_neg.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK B)).order : ℤ) :=
      laurent_orderTop_eq_order (fun h0 => hBL_ne (ιRing_injective h2L P_neg.1 (h0.trans (map_zero _).symm)))
    rw [← laurentMapHom_orderTop (algebraMap K L), laurentMapHom_ιRing (algebraMap K L) h2K h2L (-QSigmaK) NP0]
    change ((mInf : ℤ) : WithTop ℤ) ≤ (ιRing h2L P_neg.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK NP0)).orderTop
    cases ho : (ιRing h2L P_neg.1 (EllipticCoordRing.mapRingHom (algebraMap K L) aK bK NP0)).orderTop with
    | top => exact le_top
    | coe d =>
      rw [hB_ord, ho, ← WithTop.coe_add, ← WithTop.coe_add] at hval
      have := WithTop.coe_le_coe.mp hval
      exact WithTop.coe_le_coe.mpr (by omega)
  refine ⟨fP0_c', SInf, QSigmaK, H, NP0, hSInf_card, hSInf_iff, ?_, ?_, hH_ne, hH_deg, hH_val, hNP0_FE, hNP0_deg, hNP0_van⟩
  · intro P hP; exact (hfP0_spec P).1 ((hSInf_iff P).mp hP)
  · intro P _ P_zmod R₀_zmod xS yS hS hSeq
    exact (hfP0_spec P).2 xS yS hS hSeq

/-- Triangular `d`-jet surjectivity at any `K`-rational affine point `Q : AffPt aK bK`:
the map `w ↦ (coeff 0, ..., coeff (d-1))` of `ιRing h2K Q.1 w` is surjective from `ellSpace (d * (n + 1))`
onto `Fin d → K` for ALL `d ≥ 1`, `n ≥ 1`! -/
theorem jetMap_surjective {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (Q : AffPt a b) {d n : ℕ} (_hd : 1 ≤ d) (hn : 1 ≤ n) :
    let B := EllipticCoordRing.toBombieriCurveRing (F := K) (c_lead := 1) (a := a) (b := b) one_ne_zero
    let V := B.space (d * (n + 1))
    let jetMap : V →ₗ[K] (Fin d → K) :=
      { toFun := fun w j => (ιRing h2 Q.1 w.1).coeff (j.1 : ℤ)
        map_add' := fun u v => by ext j; simp [map_add, HahnSeries.coeff_add]
        map_smul' := fun c u => by
          ext j; simp only [SetLike.val_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent_eq_C,
            ← laurent_smul_eq_C_mul, HahnSeries.coeff_smul, smul_eq_mul] }
    Function.Surjective jetMap := by
  intro B V jetMap
  obtain ⟨X', Y', hns', hEq, hx1, hx2, _, hy2⟩ := laurentPt_some_spec h2 Q.ns
  have hQ_some := AffPt.pt_eq_some Q
  have hX' : laurentPtX h2 Q.1 = X' := by unfold laurentPtX; rw [hQ_some, hEq]
  have hY' : laurentPtY h2 Q.1 = Y' := by unfold laurentPtY; rw [hQ_some, hEq]
  -- Construct triangular family `g : Fin d → V` with `(ιRing h2 Q.1 (g j).1).orderTop = j.1`!
  have hex_g : ∀ j : Fin d, ∃ w : V, (ιRing h2 Q.1 w.1).orderTop = ((j.1 : ℤ) : WithTop ℤ) := by
    intro j
    by_cases hy0 : Q.y = 0
    · by_cases heven : j.1 % 2 = 0
      · set r := j.1 / 2
        let u : EllipticCoordRing K 1 a b := ⟨(X - C Q.x) ^ r, 0⟩
        have hdeg : B.degInf u ≤ ((d * (n + 1) : ℕ) : WithBot ℕ) := by
          change (EllipticCoordRing.normPoly u).degree ≤ _
          rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero u]
          have hne : (X - C Q.x : K[X]) ^ r ≠ 0 := pow_ne_zero r (Polynomial.X_sub_C_ne_zero Q.x)
          have hnd : ((X - C Q.x : K[X]) ^ r).natDegree = r := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          simp only [u, hne, ↓reduceIte, max_eq_left bot_le, hnd]
          apply WithBot.coe_le_coe.mpr
          have hj : j.1 < d := j.2
          have h2r : 2 * r = j.1 := by omega
          nlinarith
        refine ⟨⟨u, hdeg⟩, ?_⟩
        have hι : ιRing h2 Q.1 u = (X' - HahnSeries.C Q.x) ^ r := by
          change Polynomial.aeval (laurentPtX h2 Q.1) ((X - C Q.x) ^ r) +
              laurentPtY h2 Q.1 * Polynomial.aeval (laurentPtX h2 Q.1) 0 = _
          rw [hX', map_zero, mul_zero, add_zero, map_pow, map_sub, aeval_X, aeval_C, algebraMap_laurent_eq_C]
        rw [hι, orderTop_pow_of_eq (hx2 hy0) r]
        congr 1; omega
      · set r := j.1 / 2
        let u : EllipticCoordRing K 1 a b := ⟨0, (X - C Q.x) ^ r⟩
        have hdeg : B.degInf u ≤ ((d * (n + 1) : ℕ) : WithBot ℕ) := by
          change (EllipticCoordRing.normPoly u).degree ≤ _
          rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero u]
          have hne : (X - C Q.x : K[X]) ^ r ≠ 0 := pow_ne_zero r (Polynomial.X_sub_C_ne_zero Q.x)
          have hnd : ((X - C Q.x : K[X]) ^ r).natDegree = r := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          simp only [u, hne, ↓reduceIte, max_eq_right bot_le, hnd]
          apply WithBot.coe_le_coe.mpr
          have hj : j.1 < d := j.2
          have h2r : 2 * r + 1 = j.1 := by omega
          nlinarith
        refine ⟨⟨u, hdeg⟩, ?_⟩
        have hι : ιRing h2 Q.1 u = Y' * (X' - HahnSeries.C Q.x) ^ r := by
          change Polynomial.aeval (laurentPtX h2 Q.1) 0 +
              laurentPtY h2 Q.1 * Polynomial.aeval (laurentPtX h2 Q.1) ((X - C Q.x) ^ r) = _
          rw [hX', hY', map_zero, zero_add, map_pow, map_sub, aeval_X, aeval_C, algebraMap_laurent_eq_C]
        have hY_ord : Y'.orderTop = ((1 : ℤ) : WithTop ℤ) := by
          have h := hy2 hy0; rwa [hy0, map_zero, sub_zero] at h
        rw [hι, HahnSeries.orderTop_mul, hY_ord, orderTop_pow_of_eq (hx2 hy0) r, ← WithTop.coe_add]
        congr 1; omega
    · let u : EllipticCoordRing K 1 a b := ⟨(X - C Q.x) ^ j.1, 0⟩
      have hdeg : B.degInf u ≤ ((d * (n + 1) : ℕ) : WithBot ℕ) := by
        change (EllipticCoordRing.normPoly u).degree ≤ _
        rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero u]
        have hne : (X - C Q.x : K[X]) ^ j.1 ≠ 0 := pow_ne_zero j.1 (Polynomial.X_sub_C_ne_zero Q.x)
        have hnd : ((X - C Q.x : K[X]) ^ j.1).natDegree = j.1 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        simp only [u, hne, ↓reduceIte, max_eq_left bot_le, hnd]
        apply WithBot.coe_le_coe.mpr
        have hj : j.1 < d := j.2
        nlinarith
      refine ⟨⟨u, hdeg⟩, ?_⟩
      have hι : ιRing h2 Q.1 u = (X' - HahnSeries.C Q.x) ^ j.1 := by
        change Polynomial.aeval (laurentPtX h2 Q.1) ((X - C Q.x) ^ j.1) +
            laurentPtY h2 Q.1 * Polynomial.aeval (laurentPtX h2 Q.1) 0 = _
        rw [hX', map_zero, mul_zero, add_zero, map_pow, map_sub, aeval_X, aeval_C, algebraMap_laurent_eq_C]
      rw [hι, orderTop_pow_of_eq (hx1 hy0) j.1]
      congr 1; ring
  choose g hg using hex_g
  have hg_lt : ∀ j k : Fin d, k.1 < j.1 → jetMap (g j) k = 0 := fun j k hk => by
    change (ιRing h2 Q.1 (g j).1).coeff (k.1 : ℤ) = 0
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hg j]; exact WithTop.coe_lt_coe.mpr (by omega))
  have hg_diag : ∀ j : Fin d, jetMap (g j) j ≠ 0 := fun j => by
    change (ιRing h2 Q.1 (g j).1).coeff (j.1 : ℤ) ≠ 0
    have hne : ιRing h2 Q.1 (g j).1 ≠ 0 := fun h0 => by
      have hgj := hg j; rw [h0, HahnSeries.orderTop_zero] at hgj; exact WithTop.top_ne_coe hgj
    have hord : (ιRing h2 Q.1 (g j).1).order = (j.1 : ℤ) :=
      WithTop.coe_injective ((laurent_orderTop_eq_order hne).symm.trans (hg j))
    rw [← hord, ← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hne
  -- Downward induction on `t = d - m`: every `v` vanishing below `m` is in `range jetMap`!
  have hind : ∀ t : ℕ, t ≤ d → ∀ v : Fin d → K, (∀ k : Fin d, k.1 < d - t → v k = 0) →
      v ∈ LinearMap.range jetMap := fun t => by
    induction t with
    | zero =>
      intro _ v hv
      have hv0 : v = 0 := funext fun k => hv k (by have := k.2; omega)
      rw [hv0]; exact Submodule.zero_mem _
    | succ t ih =>
      intro ht v hv
      let m : Fin d := ⟨d - (t + 1), by omega⟩
      let c : K := v m / jetMap (g m) m
      let v' : Fin d → K := v - c • jetMap (g m)
      have hv'_van : ∀ k : Fin d, k.1 < d - t → v' k = 0 := fun k hk => by
        dsimp only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hkm : k.1 < d - (t + 1)
        · rw [hv k hkm, hg_lt m k hkm, mul_zero, sub_zero]
        · have heq : k = m := Fin.ext (by dsimp only [m]; omega)
          subst heq
          rw [div_mul_cancel₀ _ (hg_diag m), sub_self]
      have hv'_mem : v' ∈ LinearMap.range jetMap := ih (by omega) v' hv'_van
      have hv_eq : v = v' + c • jetMap (g m) := by dsimp only [v']; abel
      rw [hv_eq]
      exact Submodule.add_mem _ hv'_mem (Submodule.smul_mem _ c ⟨g m, rfl⟩)
  intro v
  exact hind d le_rfl v (fun k hk => by omega)

end MultiPoleDenominatorAndJets

/-! ### 6C-2b. Concrete Multi-Pole Lang–Artin–Schreier Curve Space, Exact RR `finrank`, Bézout Zero Count, & Unconditional Point Upper Bound -/

section ConcreteMultiPolePointBound

open Polynomial

local instance instIsDomainEllipticCoordRingOne''' {K : Type*} [Field K] {a b : K} :
    IsDomain (EllipticCoordRing K 1 a b) :=
  EllipticCoordRing.isDomain_of_ne_zero one_ne_zero

noncomputable local instance instAlgebraK_FEL {K : Type*} [Field K] {a b : AlgebraicClosure K} :
    Algebra K (FractionRing (EllipticCoordRing (AlgebraicClosure K) 1 a b)) :=
  Algebra.compHom _ (algebraMap K (AlgebraicClosure K))

local instance instScalarTowerK_FEL {K : Type*} [Field K] {a b : AlgebraicClosure K} :
    IsScalarTower K (AlgebraicClosure K) (FractionRing (EllipticCoordRing (AlgebraicClosure K) 1 a b)) :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance instScalarTowerK_ASRing {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {a b : AlgebraicClosure K} (α : FractionRing (EllipticCoordRing (AlgebraicClosure K) 1 a b)) :
    IsScalarTower K (AlgebraicClosure K) (ASRing p α) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- Helper: lift any Laurent series `f : LaurentSeries L` with `0 ≤ f.orderTop` to a `PowerSeries L`. -/
lemma exists_ofPowerSeries_of_orderTop_ge_zero {L : Type*} [Field L] {f : LaurentSeries L}
    (hf : ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop) :
    ∃ Γ : PowerSeries L, HahnSeries.ofPowerSeries ℤ L Γ = f ∧ PowerSeries.constantCoeff Γ = f.coeff 0 := by
  let Γ : PowerSeries L := PowerSeries.mk fun n => f.coeff (n : ℤ)
  refine ⟨Γ, ?_, ?_⟩
  · ext m
    by_cases hm : 0 ≤ m
    · lift m to ℕ using hm
      rw [ofPowerSeries_coeff_nat, PowerSeries.coeff_mk]
    · rw [ofPowerSeries_coeff_neg _ (not_le.mp hm)]
      exact (HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (not_le.mp hm)) hf)).symm
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; rfl

/-- Helper: for two regular Laurent series (`orderTop ≥ 0`), the constant term is multiplicative. -/
lemma laurent_coeff_zero_mul {L : Type*} [Field L] {f g : LaurentSeries L}
    (hf : ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop) (hg : ((0 : ℤ) : WithTop ℤ) ≤ g.orderTop) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [HahnSeries.coeff_mul]
  by_cases h00 : (0 : ℤ) ∈ f.support ∧ (0 : ℤ) ∈ g.support
  · rw [Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))]
    · intro pq hpq hne
      have hmem := Finset.mem_antidiagonal.mp hpq
      have h1 : 0 ≤ pq.1 := by
        by_contra hlt
        exact hmem.1 (HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (not_le.mp hlt)) hf))
      have h2 : 0 ≤ pq.2 := by
        by_contra hlt
        exact hmem.2.1 (HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (not_le.mp hlt)) hg))
      exact absurd (Prod.ext (by omega) (by omega)) hne
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr ⟨h00.1, h00.2, by omega⟩) hnot
  · have hprod0 : f.coeff 0 * g.coeff 0 = 0 := by
      by_cases hf0 : f.coeff 0 = 0
      · rw [hf0, zero_mul]
      · have hg0 : g.coeff 0 = 0 := by by_contra hg0; exact h00 ⟨hf0, hg0⟩
        rw [hg0, mul_zero]
    rw [hprod0]
    refine Finset.sum_eq_zero fun pq hpq => ?_
    have hmem := Finset.mem_antidiagonal.mp hpq
    have h1 : 0 ≤ pq.1 := by
      by_contra hlt
      exact hmem.1 (HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (not_le.mp hlt)) hf))
    have h2 : 0 ≤ pq.2 := by
      by_contra hlt
      exact hmem.2.1 (HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (not_le.mp hlt)) hg))
    have hpq0 : pq.1 = 0 ∧ pq.2 = 0 := by omega
    rw [hpq0.1, hpq0.2] at hmem; exact absurd ⟨hmem.1, hmem.2.1⟩ h00

/-- Helper: in any field `K` of char `p`, for fixed `rhs : K`, the equation `t^p - t = rhs`
has at most `p` solutions `t ∈ K`. -/
lemma card_artinSchreier_fiber_le {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    (rhs : K) :
    (Finset.univ.filter fun t : K => t ^ p - t = rhs).card ≤ p := by
  let P : K[X] := X ^ p - X - C rhs
  have hP_deg : P.natDegree = p := asPoly_natDegree (p := p) rhs
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; exact hp.out.ne_zero hP_deg.symm
  have hsub : (Finset.univ.filter fun t : K => t ^ p - t = rhs) ⊆ P.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero]
    exact (Finset.mem_filter.mp ht).2
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans (le_of_eq hP_deg)))

/-- Helper: `asPoly` over ANY nontrivial commutative ring `B` is monic of degree `p`. -/
lemma asPoly_monic_ring {p : ℕ} [hp : Fact p.Prime] {B : Type*} [CommRing B] [Nontrivial B] (α : B) :
    (X ^ p - X - C α : B[X]).Monic ∧ (X ^ p - X - C α : B[X]).natDegree = p := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hlt : (X + C α : B[X]).degree < (X ^ p : B[X]).degree := by
    rw [Polynomial.degree_X_pow]
    have h1 : (X : B[X]).degree ≤ ((1 : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_X]; rfl
    have h2 : (C α : B[X]).degree ≤ ((1 : ℕ) : WithBot ℕ) :=
      Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (by omega))
    exact (Polynomial.degree_add_le _ _).trans_lt
      (lt_of_le_of_lt (max_le h1 h2) (WithBot.coe_lt_coe.mpr (show 1 < p by omega)))
  rw [sub_sub]
  refine ⟨(Polynomial.monic_X_pow p).sub_of_left hlt, ?_⟩
  have hnat_lt : (X + C α : B[X]).natDegree < (X ^ p : B[X]).natDegree := by
    by_cases h0 : (X + C α : B[X]) = 0
    · rw [h0, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow]; exact hp.out.pos
    · exact Polynomial.natDegree_lt_natDegree h0 hlt
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnat_lt, Polynomial.natDegree_X_pow]

/-- Bundled setup data from `exists_multiPole_H_and_NP0`, keeping every downstream proof modular
and well under Lean's default heartbeat budget. -/
private structure MPSetup {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    (a b : ZMod p)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point)
    (ξ η : ZMod p) (c : K) where
  hp5 : 5 ≤ p
  hΔ : (shortWeierstrass a b).Δ ≠ 0
  h2K : (2 : K) ≠ 0
  h2L : (2 : AlgebraicClosure K) ≠ 0
  hcharL : CharP (AlgebraicClosure K) p
  hΔL : (shortWeierstrass (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
          (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))).Δ ≠ 0
  hn_pos : 1 ≤ Fintype.card (shortWeierstrass a b).toAffine.Point
  hmInf_pos : 0 < (if η ≠ 0 then 3 else 2)
  hmInf_ndvd : ¬ p ∣ (if η ≠ 0 then 3 else 2)
  fP0_c : FractionRing (EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b))
  SInf : Finset (shortWeierstrass (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
          (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))).toAffine.Point
  QSigmaK : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point
  H : EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)
  NP0 : EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)
  hSInf_card : SInf.card = Fintype.card (shortWeierstrass a b).toAffine.Point
  hSInf_iff : ∀ P : (shortWeierstrass (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
        (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))).toAffine.Point,
      P ∈ SInf ↔
        langPtK (AlgebraicClosure K)
          (castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) b).symm
            (AddMonoidHom.id _) P) +
        castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) a).symm
          (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) b).symm
          (shortWeierstrassPointMap (algebraMap K (AlgebraicClosure K))
            (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)) R₀ = 0
  hfP0_pole : ∀ P ∈ SInf,
      (ιField h2L P (mapFracHom (algebraMap K (AlgebraicClosure K))
        (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) fP0_c)).orderTop =
        ((-((if η ≠ 0 then 3 else 2 : ℕ) : ℤ) : ℤ) : WithTop ℤ)
  hfP0_reg : ∀ P ∉ SInf,
      ∀ xS yS hS,
        langPtK (AlgebraicClosure K)
          (castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) b).symm
            (AddMonoidHom.id _) P) +
        castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) a).symm
          (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) b).symm
          (shortWeierstrassPointMap (algebraMap K (AlgebraicClosure K))
            (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)) R₀ =
          WeierstrassCurve.Affine.Point.some xS yS hS →
        ((0 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K (AlgebraicClosure K))
          (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) fP0_c)).orderTop ∧
        (ιField h2L P (mapFracHom (algebraMap K (AlgebraicClosure K))
          (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) fP0_c)).coeff 0 =
          algebraMap (ZMod p) (AlgebraicClosure K) ξ * xS +
          algebraMap (ZMod p) (AlgebraicClosure K) η * yS +
          algebraMap K (AlgebraicClosure K) c
  hH_ne : H ≠ 0
  hH_deg : (EllipticCoordRing.normPoly H).degree =
      ((Fintype.card (shortWeierstrass a b).toAffine.Point - (if R₀ = 0 then 1 else 0) +
        (if QSigmaK = 0 then 0 else 1) : ℕ) : WithBot ℕ)
  hH_val : ∀ P : AffPt (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
        (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b)),
      (ιRing h2L P.1 (EllipticCoordRing.mapRingHom (algebraMap K (AlgebraicClosure K))
        (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) H)).orderTop =
        (((if P.1 ∈ SInf then 1 else 0) +
          (if QSigmaK ≠ 0 ∧ P.1 = shortWeierstrassPointMap (algebraMap K (AlgebraicClosure K))
            (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) (-QSigmaK) then 1 else 0) : ℕ) : ℤ)
  hNP0_FE : algebraMap (EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b))
        (FractionRing (EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b))) NP0 =
      (algebraMap (EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b))
        (FractionRing (EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b))) H) ^
        (if η ≠ 0 then 3 else 2) * fP0_c
  hNP0_deg : (EllipticCoordRing.normPoly NP0).degree ≤
      (((if η ≠ 0 then 3 else 2) * (Fintype.card (shortWeierstrass a b).toAffine.Point +
        (if QSigmaK = 0 then 0 else 1)) : ℕ) : WithBot ℕ)
  hNP0_van : QSigmaK ≠ 0 →
      (((if η ≠ 0 then 3 else 2 : ℕ) : ℤ) : WithTop ℤ) ≤ (ιRing h2K (-QSigmaK) NP0).orderTop

namespace MPSetup

section Helpers

variable {p : ℕ} [hp : Fact p.Prime]
  {K : Type*} [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
  {a b : ZMod p}
  {R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point}
  {ξ η : ZMod p} {c : K}

private abbrev aK (_ : MPSetup a b R₀ ξ η c) : K := algebraMap (ZMod p) K a
private abbrev bK (_ : MPSetup a b R₀ ξ η c) : K := algebraMap (ZMod p) K b
private abbrev L (_ : MPSetup a b R₀ ξ η c) : Type _ := AlgebraicClosure K
private noncomputable abbrev aL (_ : MPSetup a b R₀ ξ η c) : AlgebraicClosure K := algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a)
private noncomputable abbrev bL (_ : MPSetup a b R₀ ξ η c) : AlgebraicClosure K := algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b)
private noncomputable abbrev n (_ : MPSetup a b R₀ ξ η c) : ℕ := Fintype.card (shortWeierstrass a b).toAffine.Point
private abbrev mInf (_ : MPSetup a b R₀ ξ η c) : ℕ := if η ≠ 0 then 3 else 2
private noncomputable abbrev g (_ : MPSetup a b R₀ ξ η c) : ℕ :=
  1 + Fintype.card (shortWeierstrass a b).toAffine.Point * ((if η ≠ 0 then 3 else 2) + 1) * ((p - 1) / 2)
private noncomputable abbrev δ (S : MPSetup a b R₀ ξ η c) : ℕ := if S.QSigmaK = 0 then 0 else 1
private noncomputable abbrev eO (_ : MPSetup a b R₀ ξ η c) : ℕ := if R₀ = 0 then 1 else 0
private abbrev E0K (_ : MPSetup a b R₀ ξ η c) : Type _ := EllipticCoordRing K 1 (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)
private abbrev E0L (_ : MPSetup a b R₀ ξ η c) : Type _ :=
  EllipticCoordRing (AlgebraicClosure K) 1
    (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
    (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))
private abbrev FEL (_ : MPSetup a b R₀ ξ η c) : Type _ :=
  FractionRing (EllipticCoordRing (AlgebraicClosure K) 1
    (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
    (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b)))
private abbrev AH (S : MPSetup a b R₀ ξ η c) : Type _ := Localization.Away S.H

private noncomputable abbrev αL (S : MPSetup a b R₀ ξ η c) : S.FEL :=
  mapFracHom (algebraMap K S.L) S.aK S.bK S.fP0_c

private noncomputable abbrev mapKL (S : MPSetup a b R₀ ξ η c) : S.E0K →+* S.E0L :=
  EllipticCoordRing.mapRingHom (algebraMap K S.L) S.aK S.bK

private noncomputable def powH (S : MPSetup a b R₀ ξ η c) (d : ℕ) : Submonoid.powers S.H :=
  ⟨S.H ^ d, d, rfl⟩

private noncomputable def mapE0_FEL (S : MPSetup a b R₀ ξ η c) : S.E0K →+* S.FEL :=
  (algebraMap S.E0L S.FEL).comp S.mapKL

private lemma mapE0_FEL_injective (S : MPSetup a b R₀ ξ η c) : Function.Injective S.mapE0_FEL :=
  (IsFractionRing.injective S.E0L S.FEL).comp
    (EllipticCoordRing.mapRingHom_injective (algebraMap K S.L) S.aK S.bK)

private lemma H_unit_FEL (S : MPSetup a b R₀ ξ η c) : IsUnit (S.mapE0_FEL S.H) :=
  isUnit_iff_ne_zero.mpr (fun h0 => S.hH_ne (S.mapE0_FEL_injective (h0.trans (map_zero _).symm)))

private noncomputable def embA (S : MPSetup a b R₀ ξ η c) : S.AH →ₐ[K] S.FEL :=
  { toRingHom := IsLocalization.Away.lift S.H S.H_unit_FEL
    commutes' := fun r => by
      rw [IsScalarTower.algebraMap_apply K S.E0K S.AH]
      change IsLocalization.Away.lift S.H S.H_unit_FEL (algebraMap S.E0K S.AH (algebraMap K S.E0K r)) =
        algebraMap S.L S.FEL (algebraMap K S.L r)
      rw [IsLocalization.Away.lift_eq S.H S.H_unit_FEL, IsScalarTower.algebraMap_apply S.L S.E0L S.FEL]
      change algebraMap S.E0L S.FEL (S.mapKL (algebraMap K S.E0K r)) = _
      congr 1
      apply EllipticCoordRing.ext
      · change (C r).map (algebraMap K S.L) = C (algebraMap K S.L r); simp
      · change (0 : K[X]).map (algebraMap K S.L) = 0; simp }

private lemma embA_algMap (S : MPSetup a b R₀ ξ η c) (u : S.E0K) :
    S.embA (algebraMap S.E0K S.AH u) = S.mapE0_FEL u :=
  IsLocalization.Away.lift_eq S.H S.H_unit_FEL u

private lemma embA_mk (S : MPSetup a b R₀ ξ η c) (w : S.E0K) (d : ℕ) :
    S.embA (Localization.mk w (S.powH d)) = S.mapE0_FEL w / (S.mapE0_FEL S.H) ^ d := by
  have hmul : (Localization.mk w (S.powH d) : S.AH) * algebraMap S.E0K S.AH (S.H ^ d) = algebraMap S.E0K S.AH w := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff]
    exact Localization.r_of_eq (by dsimp [powH]; ring)
  have h1 := congrArg S.embA hmul
  rw [map_mul, S.embA_algMap, S.embA_algMap, map_pow] at h1
  exact eq_div_of_mul_eq (pow_ne_zero d (isUnit_iff_ne_zero.mp S.H_unit_FEL)) h1

private lemma embA_injective (S : MPSetup a b R₀ ξ η c) : Function.Injective S.embA := by
  intro x y hxy
  obtain ⟨⟨w₁, ⟨s₁, hs₁⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers S.H) x
  obtain ⟨⟨w₂, ⟨s₂, hs₂⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers S.H) y
  change x * algebraMap S.E0K S.AH s₁ = algebraMap S.E0K S.AH w₁ at hx
  change y * algebraMap S.E0K S.AH s₂ = algebraMap S.E0K S.AH w₂ at hy
  have hmul : S.embA (algebraMap S.E0K S.AH (w₁ * s₂)) = S.embA (algebraMap S.E0K S.AH (w₂ * s₁)) := by
    rw [map_mul (algebraMap S.E0K S.AH), map_mul (algebraMap S.E0K S.AH), ← hx, ← hy,
        map_mul, map_mul, map_mul, map_mul, hxy]; ring
  rw [S.embA_algMap, S.embA_algMap] at hmul
  have heq0 : w₁ * s₂ = w₂ * s₁ := S.mapE0_FEL_injective hmul
  have hs1_unit : IsUnit (algebraMap S.E0K S.AH s₁) := IsLocalization.map_units S.AH ⟨s₁, hs₁⟩
  have hs2_unit : IsUnit (algebraMap S.E0K S.AH s₂) := IsLocalization.map_units S.AH ⟨s₂, hs₂⟩
  have h1 : x * (algebraMap S.E0K S.AH s₁ * algebraMap S.E0K S.AH s₂) =
      y * (algebraMap S.E0K S.AH s₁ * algebraMap S.E0K S.AH s₂) := by
    calc x * (algebraMap S.E0K S.AH s₁ * algebraMap S.E0K S.AH s₂)
        = (x * algebraMap S.E0K S.AH s₁) * algebraMap S.E0K S.AH s₂ := by ring
      _ = algebraMap S.E0K S.AH (w₁ * s₂) := by rw [hx, map_mul]
      _ = algebraMap S.E0K S.AH (w₂ * s₁) := by rw [heq0]
      _ = (y * algebraMap S.E0K S.AH s₂) * algebraMap S.E0K S.AH s₁ := by rw [map_mul, ← hy]
      _ = y * (algebraMap S.E0K S.AH s₁ * algebraMap S.E0K S.AH s₂) := by ring
  exact (hs1_unit.mul hs2_unit).mul_right_cancel h1

private lemma nontriv_AH (S : MPSetup a b R₀ ξ η c) : Nontrivial S.AH :=
  ⟨⟨1, 0, fun h => by have := congrArg S.embA h; rw [map_one, map_zero] at this; exact one_ne_zero this⟩⟩

private noncomputable def fAH (S : MPSetup a b R₀ ξ η c) : S.AH :=
  Localization.mk S.NP0 (S.powH S.mInf)

private lemma embA_fAH (S : MPSetup a b R₀ ξ η c) : S.embA S.fAH = S.αL := by
  dsimp only [fAH, αL]
  rw [S.embA_mk S.NP0 S.mInf]
  have h1 := congrArg (mapFracHom (algebraMap K S.L) S.aK S.bK) S.hNP0_FE
  rw [map_mul, map_pow, mapFracHom_algebraMap, mapFracHom_algebraMap] at h1
  exact div_eq_of_eq_mul (pow_ne_zero S.mInf (isUnit_iff_ne_zero.mp S.H_unit_FEL))
    (by change S.mapE0_FEL S.NP0 = mapFracHom (algebraMap K S.L) S.aK S.bK S.fP0_c * S.mapE0_FEL S.H ^ S.mInf
        rw [mul_comm]; exact h1)

private noncomputable def polyR (S : MPSetup a b R₀ ξ η c) : S.AH[X] :=
  X ^ p - X - C S.fAH

private lemma polyR_monic_deg (S : MPSetup a b R₀ ξ η c) :
    S.polyR.Monic ∧ S.polyR.natDegree = p := by
  have _ : Nontrivial S.AH := S.nontriv_AH
  exact asPoly_monic_ring (p := p) S.fAH

private abbrev R (S : MPSetup a b R₀ ξ η c) : Type _ := AdjoinRoot S.polyR
private abbrev RL (S : MPSetup a b R₀ ξ η c) : Type _ := ASRing p S.αL

private lemma charP_RL (S : MPSetup a b R₀ ξ η c) : CharP S.RL p := by
  have _ := S.hcharL
  have hcharFEL : CharP S.FEL p := charP_of_injective_algebraMap (algebraMap S.L S.FEL).injective p
  have hinj : Function.Injective (algebraMap S.FEL S.RL) := fun u v huv => by
    have h := congrArg (fun x => asCoeff (p := p) S.αL x ⟨0, hp.out.pos⟩) huv
    simpa [asCoeff_of] using h
  exact charP_of_injective_algebraMap hinj p

private noncomputable def pbR (S : MPSetup a b R₀ ξ η c) : PowerBasis S.AH S.R :=
  AdjoinRoot.powerBasis' S.polyR_monic_deg.1

private lemma pbR_dim (S : MPSetup a b R₀ ξ η c) : S.pbR.dim = p := by
  dsimp only [pbR]; rw [AdjoinRoot.powerBasis'_dim, S.polyR_monic_deg.2]

private lemma pbR_gen (S : MPSetup a b R₀ ξ η c) : S.pbR.gen = AdjoinRoot.root S.polyR :=
  AdjoinRoot.powerBasis'_gen S.polyR_monic_deg.1

private noncomputable def coeffR (S : MPSetup a b R₀ ξ η c) (x : S.R) (r : Fin p) : S.AH :=
  S.pbR.basis.repr x (r.cast S.pbR_dim.symm)

private lemma coeffR_sum (S : MPSetup a b R₀ ξ η c) (x : S.R) :
    ∑ r : Fin p, AdjoinRoot.of S.polyR (S.coeffR x r) * (AdjoinRoot.root S.polyR) ^ r.1 = x := by
  have h := S.pbR.basis.sum_repr x
  conv_rhs => rw [← h]
  refine Fintype.sum_equiv (finCongr S.pbR_dim.symm) _ _ fun r => ?_
  change AdjoinRoot.of S.polyR (S.pbR.basis.repr x (r.cast S.pbR_dim.symm)) * (AdjoinRoot.root S.polyR) ^ r.1 =
    (S.pbR.basis.repr x (r.cast S.pbR_dim.symm)) • S.pbR.basis (r.cast S.pbR_dim.symm)
  rw [PowerBasis.coe_basis, S.pbR_gen, Algebra.smul_def]; rfl

private lemma coeffR_of_mul (S : MPSetup a b R₀ ξ η c) (u : S.AH) (k r : Fin p) :
    S.coeffR (AdjoinRoot.of S.polyR u * (AdjoinRoot.root S.polyR) ^ k.1) r = if r = k then u else 0 := by
  have heq : AdjoinRoot.of S.polyR u * (AdjoinRoot.root S.polyR) ^ k.1 =
      u • S.pbR.basis (k.cast S.pbR_dim.symm) := by
    rw [PowerBasis.coe_basis, S.pbR_gen, Algebra.smul_def]; rfl
  dsimp only [coeffR]; rw [heq, map_smul, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : r = k
  · subst h; simp
  · have h' : k.cast S.pbR_dim.symm ≠ r.cast S.pbR_dim.symm :=
      fun e => h (Fin.ext (by simpa using congrArg Fin.val e.symm))
    rw [ite_eq_right h', ite_eq_right h, mul_zero]

private lemma rootR_pow_p (S : MPSetup a b R₀ ξ η c) :
    (AdjoinRoot.root S.polyR) ^ p = AdjoinRoot.root S.polyR + AdjoinRoot.of S.polyR S.fAH := by
  have h : Polynomial.eval₂ (AdjoinRoot.of S.polyR) (AdjoinRoot.root S.polyR) (X ^ p - X - C S.fAH) = 0 :=
    AdjoinRoot.eval₂_root S.polyR
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  linear_combination h

private lemma emb_eval2 (S : MPSetup a b R₀ ξ η c) :
    Polynomial.eval₂ ((AdjoinRoot.of (asPoly p S.αL)).comp S.embA.toRingHom)
      (AdjoinRoot.root (asPoly p S.αL)) S.polyR = 0 := by
  change Polynomial.eval₂ ((AdjoinRoot.of (asPoly p S.αL)).comp S.embA.toRingHom)
    (AdjoinRoot.root (asPoly p S.αL)) (X ^ p - X - C S.fAH) = 0
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, S.embA_fAH]
  rw [root_pow_p]; ring

private noncomputable def emb (S : MPSetup a b R₀ ξ η c) : S.R →ₐ[K] S.RL :=
  { toRingHom := AdjoinRoot.lift ((AdjoinRoot.of (asPoly p S.αL)).comp S.embA.toRingHom)
      (AdjoinRoot.root (asPoly p S.αL)) S.emb_eval2
    commutes' := fun r => by
      change AdjoinRoot.lift _ _ S.emb_eval2 (AdjoinRoot.of S.polyR (algebraMap K S.AH r)) =
        AdjoinRoot.of (asPoly p S.αL) (algebraMap K S.FEL r)
      rw [AdjoinRoot.lift_of, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.commutes] }

private lemma emb_of (S : MPSetup a b R₀ ξ η c) (u : S.AH) :
    S.emb (AdjoinRoot.of S.polyR u) = AdjoinRoot.of (asPoly p S.αL) (S.embA u) := by
  change AdjoinRoot.lift ((AdjoinRoot.of (asPoly p S.αL)).comp S.embA.toRingHom)
    (AdjoinRoot.root (asPoly p S.αL)) S.emb_eval2 (AdjoinRoot.of S.polyR u) = _
  rw [AdjoinRoot.lift_of]; rfl

private lemma emb_root (S : MPSetup a b R₀ ξ η c) :
    S.emb (AdjoinRoot.root S.polyR) = AdjoinRoot.root (asPoly p S.αL) := by
  change AdjoinRoot.lift ((AdjoinRoot.of (asPoly p S.αL)).comp S.embA.toRingHom)
    (AdjoinRoot.root (asPoly p S.αL)) S.emb_eval2 (AdjoinRoot.root S.polyR) = _
  exact AdjoinRoot.lift_root S.emb_eval2

private lemma emb_coeff (S : MPSetup a b R₀ ξ η c) (x : S.R) (r : Fin p) :
    asCoeff (p := p) S.αL (S.emb x) r = S.embA (S.coeffR x r) := by
  conv_lhs => rw [← S.coeffR_sum x]
  rw [map_sum]
  have hlin : ∀ (s : Finset (Fin p)) (f : Fin p → S.RL),
      asCoeff (p := p) S.αL (∑ k ∈ s, f k) r = ∑ k ∈ s, asCoeff (p := p) S.αL (f k) r := fun s f => by
    induction s using Finset.induction with
    | empty => simp [asCoeff_zero]
    | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, asCoeff_add, ih]
  rw [hlin, Finset.sum_eq_single r]
  · rw [map_mul, map_pow, S.emb_of, S.emb_root, asCoeff_of_mul_root_pow, ite_eq_left rfl]
  · intro k _ hkr
    rw [map_mul, map_pow, S.emb_of, S.emb_root, asCoeff_of_mul_root_pow, ite_eq_right hkr.symm]
  · intro hnot; exact absurd (Finset.mem_univ r) hnot

private lemma emb_injective (S : MPSetup a b R₀ ξ η c) : Function.Injective S.emb := by
  intro x y hxy
  rw [← S.coeffR_sum x, ← S.coeffR_sum y]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := congrArg (fun z => asCoeff (p := p) S.αL z r) hxy
  rw [S.emb_coeff x r, S.emb_coeff y r] at h
  rw [S.embA_injective h]

-- Part 2: `LE_num d`, `divH d`, `LE_SInf d`, exact RR `finrank`, algebraic closures, and L-span valuations!

private noncomputable def Bcurve (S : MPSetup a b R₀ ξ η c) :=
  EllipticCoordRing.toBombieriCurveRing (F := K) (c_lead := 1) (a := S.aK) (b := S.bK) one_ne_zero

private noncomputable def LE_num (S : MPSetup a b R₀ ξ η c) (d : ℕ) : Submodule K S.E0K :=
  { carrier := { w : S.E0K | S.Bcurve.degInf w ≤ ((d * (S.n + S.δ) : ℕ) : WithBot ℕ) ∧
      (S.QSigmaK ≠ 0 → ((d : ℤ) : WithTop ℤ) ≤ (ιRing S.h2K (-S.QSigmaK) w).orderTop) }
    zero_mem' := ⟨by simp [S.Bcurve.degInf_zero], fun _ => by simp⟩
    add_mem' := fun {u v} hu hv =>
      ⟨(S.Bcurve.degInf_add_le u v).trans (max_le hu.1 hv.1),
        fun hQne => by rw [map_add]; exact orderTop_add_ge (hu.2 hQne) (hv.2 hQne)⟩
    smul_mem' := fun r {u} hu =>
      ⟨(S.Bcurve.degInf_smul_le r u).trans hu.1, fun hQne => by
        rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent_eq_C]
        simpa only [zero_add] using orderTop_mul_ge (dx := 0) (dy := (d : ℤ)) (orderTop_C_ge_zero r) (hu.2 hQne)⟩ }

private noncomputable def divH (S : MPSetup a b R₀ ξ η c) (d : ℕ) : S.E0K →ₗ[K] S.AH :=
  { toFun := fun w => Localization.mk w (S.powH d)
    map_add' := fun u v => by
      apply S.embA_injective; rw [map_add, S.embA_mk, S.embA_mk, S.embA_mk, map_add, add_div]
    map_smul' := fun r u => by
      apply S.embA_injective
      change S.embA (Localization.mk (r • u) (S.powH d)) = S.embA (r • Localization.mk u (S.powH d))
      rw [map_smul, S.embA_mk, Algebra.smul_def, Algebra.smul_def, map_mul, S.embA_mk]
      have hcr : S.mapE0_FEL (algebraMap K S.E0K r) = algebraMap K S.FEL r := by
        change algebraMap S.E0L S.FEL (S.mapKL (algebraMap K S.E0K r)) = algebraMap S.L S.FEL (algebraMap K S.L r)
        rw [IsScalarTower.algebraMap_apply S.L S.E0L S.FEL]; congr 1
        apply EllipticCoordRing.ext
        · change (C r).map (algebraMap K S.L) = C (algebraMap K S.L r); simp
        · change (0 : K[X]).map (algebraMap K S.L) = 0; simp
      rw [hcr, mul_div_assoc] }

private lemma divH_injective (S : MPSetup a b R₀ ξ η c) (d : ℕ) : Function.Injective (S.divH d) := fun u v huv => by
  have h := congrArg S.embA huv
  change S.embA (Localization.mk u (S.powH d)) = S.embA (Localization.mk v (S.powH d)) at h
  rw [S.embA_mk, S.embA_mk] at h
  have hpow_ne : (S.mapE0_FEL S.H) ^ d ≠ 0 := pow_ne_zero d (isUnit_iff_ne_zero.mp S.H_unit_FEL)
  exact S.mapE0_FEL_injective ((div_left_inj₀ hpow_ne).mp h)

private noncomputable def LE_SInf (S : MPSetup a b R₀ ξ η c) (d : ℕ) : Submodule K S.AH :=
  (S.LE_num d).map (S.divH d)

private lemma LE_finite_and_finrank (S : MPSetup a b R₀ ξ η c) {d : ℕ} (hd : 1 ≤ d) :
    Module.Finite K (S.LE_SInf d) ∧ Module.finrank K (S.LE_SInf d) = d * S.n := by
  have hsub_le : S.LE_num d ≤ S.Bcurve.space (d * (S.n + S.δ)) := fun w hw => hw.1
  have hfin_B : Module.Finite K (S.Bcurve.space (d * (S.n + S.δ))) := (S.Bcurve.space_finite_and_finrank _).1
  have hfin_num : Module.Finite K (S.LE_num d) := by
    let incl : S.LE_num d →ₗ[K] S.Bcurve.space (d * (S.n + S.δ)) := Submodule.inclusion hsub_le
    exact Module.Finite.of_injective incl (Submodule.inclusion_injective hsub_le)
  have hequiv : S.LE_num d ≃ₗ[K] S.LE_SInf d :=
    LinearEquiv.ofBijective ((S.divH d).submoduleMap (S.LE_num d))
      ⟨fun x y h => Subtype.ext (S.divH_injective d (congrArg Subtype.val h)),
        fun ⟨z, hz⟩ => by rcases hz with ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩⟩
  refine ⟨Module.Finite.equiv hequiv, ?_⟩
  rw [← hequiv.finrank_eq]
  by_cases hQ0 : S.QSigmaK = 0
  · have hδ0 : S.δ = 0 := ite_eq_left hQ0
    have heq_sub : S.LE_num d = S.Bcurve.space (d * (S.n + S.δ)) := by
      ext w; exact ⟨fun h => h.1, fun h => ⟨h, fun hc => absurd hQ0 hc⟩⟩
    rw [heq_sub, hδ0, add_zero]
    exact EllipticCoordRing.ellBombieri_finrank_eq (F := K) (c_lead := 1) (a := S.aK) (b := S.bK)
      one_ne_zero (by have := S.hn_pos; nlinarith)
  · have hδ1 : S.δ = 1 := ite_eq_right hQ0
    have hfin_B1 : Module.Finite K (S.Bcurve.space (d * (S.n + 1))) := by rw [← hδ1]; exact hfin_B
    have hneg_ne : -S.QSigmaK ≠ 0 := neg_ne_zero.mpr hQ0
    let Q_aff : AffPt S.aK S.bK := ⟨-S.QSigmaK, hneg_ne⟩
    let jetMap : S.Bcurve.space (d * (S.n + 1)) →ₗ[K] (Fin d → K) :=
      { toFun := fun w j => (ιRing S.h2K Q_aff.1 w.1).coeff (j.1 : ℤ)
        map_add' := fun u v => by ext j; simp [map_add, HahnSeries.coeff_add]
        map_smul' := fun r u => by
          ext j; simp only [SetLike.val_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent_eq_C,
            ← laurent_smul_eq_C_mul, HahnSeries.coeff_smul, smul_eq_mul] }
    have hsurj : Function.Surjective jetMap := jetMap_surjective S.h2K Q_aff hd S.hn_pos
    let kerMap : S.LE_num d →ₗ[K] LinearMap.ker jetMap :=
      { toFun := fun w => ⟨⟨w.1, by rw [← hδ1]; exact w.2.1⟩, by
          rw [LinearMap.mem_ker]; ext j
          change (ιRing S.h2K (-S.QSigmaK) w.1).coeff (j.1 : ℤ) = 0
          exact HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by have := j.2; omega)) (w.2.2 hQ0))⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let hker_eq : S.LE_num d ≃ₗ[K] LinearMap.ker jetMap :=
      LinearEquiv.ofBijective kerMap
        ⟨fun x y h => Subtype.ext (congrArg (fun z : LinearMap.ker jetMap => z.1.1) h),
          fun ⟨⟨w, hw_deg⟩, hw_ker⟩ => by
            rw [LinearMap.mem_ker] at hw_ker
            have hord_d : ((d : ℤ) : WithTop ℤ) ≤ (ιRing S.h2K (-S.QSigmaK) w).orderTop := by
              have hge0 : ((0 : ℤ) : WithTop ℤ) ≤ (ιRing S.h2K (-S.QSigmaK) w).orderTop := by
                change ((0 : ℤ) : WithTop ℤ) ≤ (ιRing S.h2K Q_aff.1 w).orderTop
                rw [AffPt.pt_eq_some Q_aff]; exact (ιRing_affine_orderTop_and_coeff_zero S.h2K Q_aff.ns w).1
              refine orderTop_ge_of_coeff_zero_lt fun m hm => ?_
              by_cases hm0 : m < 0
              · exact HahnSeries.coeff_eq_zero_of_lt_orderTop
                  (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hm0) hge0)
              · lift m to ℕ using (not_lt.mp hm0)
                have hm_lt : m < d := by omega
                exact congrFun hw_ker ⟨m, hm_lt⟩
            exact ⟨⟨w, ⟨by rwa [hδ1], fun _ => hord_d⟩⟩, rfl⟩⟩
    have hrr := LinearMap.finrank_range_add_finrank_ker jetMap
    have hrange : LinearMap.range jetMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hfin_range : Module.finrank K (LinearMap.range jetMap) = d := by
      rw [hrange, finrank_top, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]
    have hfin_dom : Module.finrank K (S.Bcurve.space (d * (S.n + 1))) = d * (S.n + 1) :=
      EllipticCoordRing.ellBombieri_finrank_eq (F := K) (c_lead := 1) (a := S.aK) (b := S.bK)
        one_ne_zero (by have := S.hn_pos; nlinarith)
    rw [hfin_range, hfin_dom] at hrr
    rw [hker_eq.finrank_eq]
    nlinarith

private lemma LE_mono (S : MPSetup a b R₀ ξ η c) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) :
    S.LE_SInf d₁ ≤ S.LE_SInf d₂ := by
  intro x hx
  rcases hx with ⟨w, hw, rfl⟩
  refine ⟨w * S.H ^ (d₂ - d₁), ⟨?_, ?_⟩, ?_⟩
  · change (EllipticCoordRing.normPoly (w * S.H ^ (d₂ - d₁))).degree ≤ _
    rw [EllipticCoordRing.normPoly_mul, Polynomial.degree_mul]
    have hHpow : (EllipticCoordRing.normPoly (S.H ^ (d₂ - d₁))).degree ≤
        (((d₂ - d₁) * (S.n + S.δ) : ℕ) : WithBot ℕ) := by
      have hmul : ∀ t : ℕ, (EllipticCoordRing.normPoly (S.H ^ t)).degree =
          ((t * (S.n - S.eO + S.δ) : ℕ) : WithBot ℕ) := fun t => by
        induction t with
        | zero =>
          rw [pow_zero, zero_mul]
          have h1 : (1 : S.E0K) = algebraMap K S.E0K 1 := (map_one _).symm
          rw [h1, EllipticCoordRing.normPoly_algebraMap, one_pow, Polynomial.degree_C one_ne_zero]; rfl
        | succ t ih =>
          rw [pow_succ, EllipticCoordRing.normPoly_mul, Polynomial.degree_mul, ih, S.hH_deg,
            ← Nat.cast_add]
          congr 1; dsimp only [n, eO, δ]; ring
      rw [hmul (d₂ - d₁)]
      exact WithBot.coe_le_coe.mpr (Nat.mul_le_mul_left _ (by omega))
    calc (EllipticCoordRing.normPoly w).degree + (EllipticCoordRing.normPoly (S.H ^ (d₂ - d₁))).degree
        ≤ ((d₁ * (S.n + S.δ) : ℕ) : WithBot ℕ) + (((d₂ - d₁) * (S.n + S.δ) : ℕ) : WithBot ℕ) := add_le_add hw.1 hHpow
      _ = ((d₂ * (S.n + S.δ) : ℕ) : WithBot ℕ) := by
          rw [← Nat.cast_add]; congr 1; rw [← add_mul, Nat.add_sub_of_le hle]
  · intro hQne
    rw [map_mul, map_pow]
    have hH1 : ((1 : ℤ) : WithTop ℤ) ≤ (ιRing S.h2K (-S.QSigmaK) S.H).orderTop := by
      rw [← laurentMapHom_orderTop (algebraMap K S.L), laurentMapHom_ιRing (algebraMap K S.L) S.h2K S.h2L (-S.QSigmaK) S.H]
      have hL_ne : shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK (-S.QSigmaK) ≠ 0 :=
        fun h0 => hQne (neg_eq_zero.mp (shortWeierstrassPointMap_injective _ _ _ (h0.trans (map_zero _).symm)))
      let P_neg : AffPt S.aL S.bL := ⟨shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK (-S.QSigmaK), hL_ne⟩
      have hval := S.hH_val P_neg
      have hite2 : (if S.QSigmaK ≠ 0 ∧ P_neg.1 = shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK (-S.QSigmaK)
          then (1 : ℕ) else 0) = 1 := ite_eq_left ⟨hQne, rfl⟩
      rw [hite2] at hval
      change ((1 : ℤ) : WithTop ℤ) ≤ (ιRing S.h2L P_neg.1 (S.mapKL S.H)).orderTop
      rw [hval]; exact WithTop.coe_le_coe.mpr (by omega)
    have hHp : (((d₂ - d₁ : ℕ) : ℤ) : WithTop ℤ) ≤ ((ιRing S.h2K (-S.QSigmaK) S.H) ^ (d₂ - d₁)).orderTop := by
      have hind : ∀ t : ℕ, ((t : ℤ) : WithTop ℤ) ≤ ((ιRing S.h2K (-S.QSigmaK) S.H) ^ t).orderTop := fun t => by
        induction t with
        | zero => simp [HahnSeries.orderTop_one]
        | succ t ih => rw [pow_succ]; simpa [Nat.cast_succ] using orderTop_mul_ge ih hH1
      exact hind (d₂ - d₁)
    have hcomb := orderTop_mul_ge (hw.2 hQne) hHp
    refine le_trans ?_ hcomb
    apply WithTop.coe_le_coe.mpr; omega
  · apply S.embA_injective
    change S.embA (Localization.mk (w * S.H ^ (d₂ - d₁)) (S.powH d₂)) =
      S.embA (Localization.mk w (S.powH d₁))
    rw [S.embA_mk, S.embA_mk, map_mul, map_pow]
    have hH0 : S.mapE0_FEL S.H ≠ 0 := isUnit_iff_ne_zero.mp S.H_unit_FEL
    rw [show (S.mapE0_FEL S.H) ^ d₂ = (S.mapE0_FEL S.H) ^ d₁ * (S.mapE0_FEL S.H) ^ (d₂ - d₁) by
      rw [← pow_add, Nat.add_sub_of_le hle]]
    field_simp [pow_ne_zero d₁ hH0, pow_ne_zero (d₂ - d₁) hH0]

private lemma LE_mul (S : MPSetup a b R₀ ξ η c) {d₁ d₂ : ℕ} {x y : S.AH}
    (hx : x ∈ S.LE_SInf d₁) (hy : y ∈ S.LE_SInf d₂) : x * y ∈ S.LE_SInf (d₁ + d₂) := by
  rcases hx with ⟨w₁, hw₁, rfl⟩
  rcases hy with ⟨w₂, hw₂, rfl⟩
  refine ⟨w₁ * w₂, ⟨?_, ?_⟩, ?_⟩
  · change (EllipticCoordRing.normPoly (w₁ * w₂)).degree ≤ _
    rw [EllipticCoordRing.normPoly_mul, Polynomial.degree_mul]
    calc (EllipticCoordRing.normPoly w₁).degree + (EllipticCoordRing.normPoly w₂).degree
        ≤ ((d₁ * (S.n + S.δ) : ℕ) : WithBot ℕ) + ((d₂ * (S.n + S.δ) : ℕ) : WithBot ℕ) := add_le_add hw₁.1 hw₂.1
      _ = (((d₁ + d₂) * (S.n + S.δ) : ℕ) : WithBot ℕ) := by rw [← Nat.cast_add]; congr 1; ring
  · intro hQne; rw [map_mul]
    simpa [Nat.cast_add] using orderTop_mul_ge (hw₁.2 hQne) (hw₂.2 hQne)
  · apply S.embA_injective
    change S.embA (Localization.mk (w₁ * w₂) (S.powH (d₁ + d₂))) =
      S.embA ((Localization.mk w₁ (S.powH d₁) : S.AH) * (Localization.mk w₂ (S.powH d₂) : S.AH))
    rw [map_mul, S.embA_mk, S.embA_mk, S.embA_mk, map_mul, pow_add]; ring

private lemma one_mem_LE0 (S : MPSetup a b R₀ ξ η c) : (1 : S.AH) ∈ S.LE_SInf 0 := by
  refine ⟨1, ⟨?_, ?_⟩, ?_⟩
  · change (EllipticCoordRing.normPoly (1 : S.E0K)).degree ≤ ((0 * (S.n + S.δ) : ℕ) : WithBot ℕ)
    have h1 : (1 : S.E0K) = algebraMap K S.E0K 1 := (map_one _).symm
    rw [h1, EllipticCoordRing.normPoly_algebraMap, one_pow, Polynomial.degree_C one_ne_zero]; simp
  · intro _; simp [HahnSeries.orderTop_one]
  · apply S.embA_injective; change S.embA (Localization.mk 1 (S.powH 0)) = S.embA 1
    rw [S.embA_mk, map_one, pow_zero, div_one, map_one]

private lemma fAH_mem_LE (S : MPSetup a b R₀ ξ η c) : S.fAH ∈ S.LE_SInf S.mInf :=
  ⟨S.NP0, ⟨S.hNP0_deg, S.hNP0_van⟩, rfl⟩

private lemma LE_Lspan_val (S : MPSetup a b R₀ ξ η c) (d : ℕ) (u : S.FEL)
    (hu : u ∈ Submodule.span S.L (S.embA '' (S.LE_SInf d : Set S.AH))) :
    (∀ P ∈ S.SInf, (-(d : ℤ) : WithTop ℤ) ≤ (ιField S.h2L P u).orderTop) ∧
    (∀ P ∉ S.SInf, ((0 : ℤ) : WithTop ℤ) ≤ (ιField S.h2L P u).orderTop) := by
  have _ := S.hcharL
  have hKL_zmod : ∀ r : ZMod p, algebraMap K S.L (algebraMap (ZMod p) K r) = algebraMap (ZMod p) S.L r :=
    fun r => (IsScalarTower.algebraMap_apply (ZMod p) K S.L r).symm
  have haL_eq : S.aL = algebraMap (ZMod p) S.L a := hKL_zmod a
  have hbL_eq : S.bL = algebraMap (ZMod p) S.L b := hKL_zmod b
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x, ⟨w, hw, rfl⟩, rfl⟩
    have hx_eq : S.embA (S.divH d w) = S.mapE0_FEL w / (S.mapE0_FEL S.H) ^ d := S.embA_mk w d
    have hι_eq : ∀ P, ιField S.h2L P (S.embA (S.divH d w)) =
        ιRing S.h2L P (S.mapKL w) / (ιRing S.h2L P (S.mapKL S.H)) ^ d := fun P => by
      rw [hx_eq, map_div₀, map_pow]; simp only [mapE0_FEL, RingHom.comp_apply, ιField_algebraMap]
    have hH_L_ne : S.mapKL S.H ≠ 0 :=
      fun h0 => S.hH_ne (EllipticCoordRing.mapRingHom_injective _ _ _ (h0.trans (map_zero _).symm))
    have hH0_ord : (ιRing S.h2L 0 (S.mapKL S.H)).orderTop = ((-((S.n - S.eO + S.δ : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
      rw [ιRing_zero_orderTop S.h2L hH_L_ne]
      have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hH_L_ne
      have hd := (EllipticCoordRing.degInf_mapRingHom (algebraMap K S.L) S.H).trans S.hH_deg
      rw [Polynomial.degree_eq_natDegree hne] at hd
      have hnat : (EllipticCoordRing.normPoly (S.mapKL S.H)).natDegree = S.n - S.eO + S.δ :=
        WithBot.coe_injective hd
      rw [hnat]; rfl
    have hw0_ge : ((-((d * (S.n + S.δ) : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ (ιRing S.h2L 0 (S.mapKL w)).orderTop := by
      by_cases hw0 : w = 0
      · rw [hw0, map_zero, map_zero, HahnSeries.orderTop_zero]; exact le_top
      have hwL_ne : S.mapKL w ≠ 0 :=
        fun h0 => hw0 (EllipticCoordRing.mapRingHom_injective _ _ _ (h0.trans (map_zero _).symm))
      rw [ιRing_zero_orderTop S.h2L hwL_ne]
      have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero _).mp hwL_ne
      have hd : (EllipticCoordRing.normPoly (S.mapKL w)).degree ≤ ((d * (S.n + S.δ) : ℕ) : WithBot ℕ) := by
        rw [EllipticCoordRing.degInf_mapRingHom]; exact hw.1
      rw [Polynomial.degree_eq_natDegree hne] at hd
      have hle_n := WithBot.coe_le_coe.mp hd
      exact WithTop.coe_le_coe.mpr (neg_le_neg (Nat.cast_le.mpr hle_n))
    have hcheck : ∀ P : (shortWeierstrass S.aL S.bL).toAffine.Point,
        ((-(if P ∈ S.SInf then (d : ℤ) else 0) : ℤ) : WithTop ℤ) ≤
          (ιField S.h2L P (S.embA (S.divH d w))).orderTop := fun P => by
      rw [hι_eq P]
      cases P with
      | zero =>
        change _ ≤ (ιRing S.h2L 0 (S.mapKL w) / (ιRing S.h2L 0 (S.mapKL S.H)) ^ d).orderTop
        have hden := orderTop_pow_of_eq hH0_ord d
        have hdiv := orderTop_div_ge hw0_ge hden
        refine le_trans ?_ hdiv
        apply WithTop.coe_le_coe.mpr
        by_cases h0 : (0 : (shortWeierstrass S.aL S.bL).toAffine.Point) ∈ S.SInf
        · have hR0 : R₀ = 0 := by
            have hiff := (S.hSInf_iff 0).mp h0
            have h0z : castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _)
                (0 : (shortWeierstrass S.aL S.bL).toAffine.Point) = 0 := map_zero _
            rw [h0z, map_zero, zero_add] at hiff
            cases hR : R₀ with
            | zero => rfl
            | some x y hns =>
              rw [hR] at hiff
              have hnsZ : (shortWeierstrass (algebraMap (ZMod p) S.L a) (algebraMap (ZMod p) S.L b)).toAffine.Nonsingular
                  (algebraMap K S.L x) (algebraMap K S.L y) := by
                have h := (shortWeierstrass_nonsingular_map_iff (algebraMap K S.L) S.aK S.bK x y).mpr hns
                change (shortWeierstrass S.aL S.bL).toAffine.Nonsingular _ _ at h
                rwa [haL_eq, hbL_eq] at h
              rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hnsZ rfl] at hiff
              cases hiff
          have heO1 : S.eO = 1 := ite_eq_left hR0
          have hn1 : 1 ≤ S.n := S.hn_pos
          change (-if (0 : (shortWeierstrass S.aL S.bL).toAffine.Point) ∈ S.SInf then (d : ℤ) else 0) ≤ _
          rw [ite_eq_left h0, heO1]
          have hsub : ((S.n - 1 + S.δ : ℕ) : ℤ) + 1 = ((S.n + S.δ : ℕ) : ℤ) := by omega
          have hrew : -((d * (S.n + S.δ) : ℕ) : ℤ) - (d : ℤ) * -((S.n - 1 + S.δ : ℕ) : ℤ) = -(d : ℤ) := by
            rw [Nat.cast_mul, ← hsub]; ring
          linarith
        · have hR0 : R₀ ≠ 0 := by
            intro hR0; apply h0; rw [S.hSInf_iff 0, hR0]
            change langPtK S.L (castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _) 0) +
              castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK) 0 = 0
            simp only [map_zero, add_zero]
          have heO0 : S.eO = 0 := ite_eq_right hR0
          change (-if (0 : (shortWeierstrass S.aL S.bL).toAffine.Point) ∈ S.SInf then (d : ℤ) else 0) ≤ _
          rw [ite_eq_right h0, heO0, Nat.sub_zero, neg_zero]
          rw [Nat.cast_mul]; linarith
      | some x y hns =>
        let P_aff : AffPt S.aL S.bL := ⟨WeierstrassCurve.Affine.Point.some x y hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩
        have hden := orderTop_pow_of_eq (S.hH_val P_aff) d
        have hnum : (((if S.QSigmaK ≠ 0 ∧ P_aff.1 = shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK (-S.QSigmaK) then d else 0 : ℕ) : ℤ) : WithTop ℤ) ≤
            (ιRing S.h2L P_aff.1 (S.mapKL w)).orderTop := by
          by_cases hQ : S.QSigmaK ≠ 0 ∧ P_aff.1 = shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK (-S.QSigmaK)
          · rw [ite_eq_left hQ, hQ.2, ← laurentMapHom_ιRing (algebraMap K S.L) S.h2K S.h2L (-S.QSigmaK) w,
              laurentMapHom_orderTop]
            exact hw.2 hQ.1
          · rw [ite_eq_right hQ, Nat.cast_zero]
            exact (ιRing_affine_orderTop_and_coeff_zero S.h2L hns (S.mapKL w)).1
        have hdiv := orderTop_div_ge hnum hden
        refine le_trans ?_ hdiv
        apply WithTop.coe_le_coe.mpr
        split_ifs <;> push_cast <;> linarith
    exact ⟨fun P hP => by simpa [hP] using hcheck P, fun P hP => by simpa [hP] using hcheck P⟩
  · exact ⟨fun P _ => by simp, fun P _ => by simp⟩
  · intro x y _ _ ihx ihy
    exact ⟨fun P hP => by rw [map_add]; exact orderTop_add_ge (ihx.1 P hP) (ihy.1 P hP),
      fun P hP => by rw [map_add]; exact orderTop_add_ge (ihx.2 P hP) (ihy.2 P hP)⟩
  · intro r x _ ihx
    have hsmul : ∀ P (z : ℤ), (z : WithTop ℤ) ≤ (ιField S.h2L P x).orderTop →
        (z : WithTop ℤ) ≤ (ιField S.h2L P (r • x)).orderTop := fun P z hz => by
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent_eq_C]
      simpa only [zero_add] using orderTop_mul_ge (dx := 0) (dy := z) (orderTop_C_ge_zero r) hz
    exact ⟨fun P hP => hsmul P _ (ihx.1 P hP), fun P hP => hsmul P _ (ihx.2 P hP)⟩

-- Part 3: `LC_DInf M`, exact RR `finrank`, mul/pow closure, valuation window, and `LI_L`!

private noncomputable def LC_DInf (S : MPSetup a b R₀ ξ η c) (M : ℕ) : Submodule K S.R :=
  { carrier := { x : S.R | ∀ r : Fin p,
      if S.mInf * r.1 ≤ M then S.coeffR x r ∈ S.LE_SInf ((M - S.mInf * r.1) / p) else S.coeffR x r = 0 }
    zero_mem' := fun r => by
      have h0 : S.coeffR 0 r = 0 := by dsimp only [coeffR]; simp
      rw [h0]; split_ifs
      · exact Submodule.zero_mem _
      · rfl
    add_mem' := fun {x y} hx hy r => by
      have ha : S.coeffR (x + y) r = S.coeffR x r + S.coeffR y r := by
        dsimp only [coeffR]; rw [map_add, Finsupp.add_apply]
      have hx' := hx r; have hy' := hy r
      rw [ha]; split_ifs with h
      · rw [ite_eq_left h] at hx' hy'; exact Submodule.add_mem _ hx' hy'
      · rw [ite_eq_right h] at hx' hy'; rw [hx', hy', add_zero]
    smul_mem' := fun c₀ {x} hx r => by
      have hs : S.coeffR (c₀ • x) r = c₀ • S.coeffR x r := by
        have h1 : c₀ • x = (algebraMap K S.AH c₀) • x := by rw [← algebraMap_smul S.AH c₀ x]
        dsimp only [coeffR]; rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def]
      have hx' := hx r
      rw [hs]; split_ifs with h
      · rw [ite_eq_left h] at hx'; exact Submodule.smul_mem _ c₀ hx'
      · rw [ite_eq_right h] at hx'; rw [hx', smul_zero] }

private lemma LC_finite_and_finrank (S : MPSetup a b R₀ ξ η c) {M : ℕ}
    (hM : S.mInf * (p - 1) + p ≤ M) :
    Module.Finite K (S.LC_DInf M) ∧ Module.finrank K (S.LC_DInf M) = S.n * M + 1 - S.g := by
  have hm_le : ∀ r : Fin p, S.mInf * r.1 ≤ M := fun r => by
    have hr : r.1 ≤ p - 1 := by have := r.2; omega
    have hmr : S.mInf * r.1 ≤ S.mInf * (p - 1) := Nat.mul_le_mul_left S.mInf hr
    omega
  have hdr_pos : ∀ r : Fin p, 1 ≤ (M - S.mInf * r.1) / p := fun r => by
    have hr : r.1 ≤ p - 1 := by have := r.2; omega
    have hmr : S.mInf * r.1 ≤ S.mInf * (p - 1) := Nat.mul_le_mul_left S.mInf hr
    exact Nat.div_pos (by omega) hp.out.pos
  have hfin_r : ∀ r : Fin p, Module.Finite K (S.LE_SInf ((M - S.mInf * r.1) / p)) := fun r =>
    (S.LE_finite_and_finrank (hdr_pos r)).1
  have hlin : ∀ (s : Finset (Fin p)) (f : Fin p → S.R) (r : Fin p),
      S.coeffR (∑ k ∈ s, f k) r = ∑ k ∈ s, S.coeffR (f k) r := fun s f r => by
    induction s using Finset.induction with
    | empty => dsimp only [coeffR]; simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      change S.pbR.basis.repr (f a + ∑ k ∈ t, f k) _ = _
      rw [map_add, Finsupp.add_apply]; exact congrArg (_ + ·) ih
  let toPi : S.LC_DInf M ≃ₗ[K] (∀ r : Fin p, S.LE_SInf ((M - S.mInf * r.1) / p)) :=
    { toFun := fun x r => ⟨S.coeffR x.1 r, by have := x.2 r; rwa [ite_eq_left (hm_le r)] at this⟩
      invFun := fun f => ⟨∑ r : Fin p, AdjoinRoot.of S.polyR (f r).1 * (AdjoinRoot.root S.polyR) ^ r.1, fun r => by
        rw [ite_eq_left (hm_le r), hlin, Finset.sum_eq_single r]
        · rw [S.coeffR_of_mul, ite_eq_left rfl]; exact (f r).2
        · intro k _ hkr; rw [S.coeffR_of_mul, ite_eq_right hkr.symm]
        · intro hnot; exact absurd (Finset.mem_univ r) hnot⟩
      map_add' := fun x y => by
        ext r; change S.coeffR (x.1 + y.1) r = S.coeffR x.1 r + S.coeffR y.1 r
        dsimp only [coeffR]; rw [map_add, Finsupp.add_apply]
      map_smul' := fun c₀ x => by
        ext r; change S.coeffR (c₀ • x.1) r = c₀ • S.coeffR x.1 r
        have h1 : c₀ • x.1 = (algebraMap K S.AH c₀) • x.1 := by rw [← algebraMap_smul S.AH c₀ x.1]
        dsimp only [coeffR]; rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def]
      left_inv := fun x => Subtype.ext (S.coeffR_sum x.1)
      right_inv := fun f => by
        ext r
        change S.coeffR (∑ k : Fin p, AdjoinRoot.of S.polyR (f k).1 * (AdjoinRoot.root S.polyR) ^ k.1) r = (f r).1
        rw [hlin, Finset.sum_eq_single r]
        · rw [S.coeffR_of_mul, ite_eq_left rfl]
        · intro k _ hkr; rw [S.coeffR_of_mul, ite_eq_right hkr.symm]
        · intro hnot; exact absurd (Finset.mem_univ r) hnot }
  have hfin_pi : Module.Finite K (∀ r : Fin p, S.LE_SInf ((M - S.mInf * r.1) / p)) := inferInstance
  refine ⟨Module.Finite.equiv toPi.symm, ?_⟩
  rw [toPi.finrank_eq, Module.finrank_pi_fintype]
  have hterm : ∀ r : Fin p, Module.finrank K (S.LE_SInf ((M - S.mInf * r.1) / p)) = S.n * ((M - S.mInf * r.1) / p) := fun r => by
    rw [(S.LE_finite_and_finrank (hdr_pos r)).2, mul_comm]
  simp_rw [hterm]
  rw [← Finset.mul_sum, artinSchreier_rr_dim_sum S.hp5 S.hmInf_ndvd hM]
  have hle_M : (S.mInf + 1) * ((p - 1) / 2) ≤ M := by
    have h1 : (p - 1) / 2 ≤ p - 1 := Nat.div_le_self _ _
    have h2 : S.mInf * ((p - 1) / 2) ≤ S.mInf * (p - 1) := Nat.mul_le_mul_left S.mInf h1
    rw [add_mul, one_mul]; omega
  have hmul_sub : S.n * (M - (S.mInf + 1) * ((p - 1) / 2)) = S.n * M - S.n * ((S.mInf + 1) * ((p - 1) / 2)) :=
    Nat.mul_sub_left_distrib S.n M _
  have hg_eq : S.g = 1 + S.n * ((S.mInf + 1) * ((p - 1) / 2)) := by dsimp only [g, n, mInf]; ring
  rw [hmul_sub, hg_eq]
  have hge_g : S.n * ((S.mInf + 1) * ((p - 1) / 2)) ≤ S.n * M := Nat.mul_le_mul_left S.n hle_M
  omega

private lemma LC_mono_term (S : MPSetup a b R₀ ξ η c) (M : ℕ) (u : S.AH) (k : Fin p)
    (hk : S.mInf * k.1 ≤ M) (hu : u ∈ S.LE_SInf ((M - S.mInf * k.1) / p)) :
    AdjoinRoot.of S.polyR u * (AdjoinRoot.root S.polyR) ^ k.1 ∈ S.LC_DInf M := fun r => by
  rw [S.coeffR_of_mul]
  by_cases h1 : r = k
  · subst h1; rw [ite_eq_left rfl, ite_eq_left hk]; exact hu
  · rw [ite_eq_right h1]; split_ifs
    · exact Submodule.zero_mem _
    · rfl

private lemma LC_mul (S : MPSetup a b R₀ ξ η c) {M₁ M₂ : ℕ} {x y : S.R}
    (hx : x ∈ S.LC_DInf M₁) (hy : y ∈ S.LC_DInf M₂) : x * y ∈ S.LC_DInf (M₁ + M₂) := by
  rw [← S.coeffR_sum x, ← S.coeffR_sum y, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hrew : (AdjoinRoot.of S.polyR (S.coeffR x i) * (AdjoinRoot.root S.polyR) ^ i.1) *
      (AdjoinRoot.of S.polyR (S.coeffR y j) * (AdjoinRoot.root S.polyR) ^ j.1) =
      AdjoinRoot.of S.polyR (S.coeffR x i * S.coeffR y j) * (AdjoinRoot.root S.polyR) ^ (i.1 + j.1) := by
    rw [map_mul, pow_add]; ring
  rw [hrew]
  by_cases hi : S.mInf * i.1 ≤ M₁
  · by_cases hj : S.mInf * j.1 ≤ M₂
    · have hxi : S.coeffR x i ∈ S.LE_SInf ((M₁ - S.mInf * i.1) / p) := by have := hx i; rwa [ite_eq_left hi] at this
      have hyj : S.coeffR y j ∈ S.LE_SInf ((M₂ - S.mInf * j.1) / p) := by have := hy j; rwa [ite_eq_left hj] at this
      have hprod_mem := S.LE_mul hxi hyj
      have hdi : p * ((M₁ - S.mInf * i.1) / p) ≤ M₁ - S.mInf * i.1 := Nat.mul_div_le _ _
      have hdj : p * ((M₂ - S.mInf * j.1) / p) ≤ M₂ - S.mInf * j.1 := Nat.mul_div_le _ _
      have hmul_add_ij : S.mInf * (i.1 + j.1) = S.mInf * i.1 + S.mInf * j.1 := mul_add _ _ _
      by_cases hij : i.1 + j.1 < p
      · have hle_dr : (M₁ - S.mInf * i.1) / p + (M₂ - S.mInf * j.1) / p ≤ (M₁ + M₂ - S.mInf * (i.1 + j.1)) / p := by
          rw [Nat.le_div_iff_mul_le hp.out.pos]
          have hlin : ((M₁ - S.mInf * i.1) / p + (M₂ - S.mInf * j.1) / p) * p =
              p * ((M₁ - S.mInf * i.1) / p) + p * ((M₂ - S.mInf * j.1) / p) := by ring
          omega
        exact S.LC_mono_term (M₁ + M₂) _ ⟨i.1 + j.1, hij⟩ (by rw [hmul_add_ij]; exact add_le_add hi hj)
          (S.LE_mono hle_dr hprod_mem)
      · set s := i.1 + j.1 - p
        have hs_lt : s + 1 < p := by have := i.2; have := j.2; omega
        have hij_eq : i.1 + j.1 = p + s := by omega
        have hsplit : AdjoinRoot.of S.polyR (S.coeffR x i * S.coeffR y j) * (AdjoinRoot.root S.polyR) ^ (i.1 + j.1) =
            AdjoinRoot.of S.polyR (S.coeffR x i * S.coeffR y j * S.fAH) * (AdjoinRoot.root S.polyR) ^ s +
            AdjoinRoot.of S.polyR (S.coeffR x i * S.coeffR y j) * (AdjoinRoot.root S.polyR) ^ (s + 1) := by
          rw [hij_eq, pow_add, S.rootR_pow_p, map_mul (AdjoinRoot.of S.polyR) _ S.fAH, pow_succ]; ring
        rw [hsplit]
        refine Submodule.add_mem _ ?_ ?_
        · have hms : S.mInf * s ≤ M₁ + M₂ := by
            have : S.mInf * s ≤ S.mInf * (i.1 + j.1) := Nat.mul_le_mul_left S.mInf (by omega)
            omega
          have hle_s : (M₁ - S.mInf * i.1) / p + (M₂ - S.mInf * j.1) / p + S.mInf ≤ (M₁ + M₂ - S.mInf * s) / p := by
            rw [Nat.le_div_iff_mul_le hp.out.pos]
            have h2 : S.mInf * (i.1 + j.1) = S.mInf * p + S.mInf * s := by rw [hij_eq, mul_add]
            have hlin : ((M₁ - S.mInf * i.1) / p + (M₂ - S.mInf * j.1) / p + S.mInf) * p =
                p * ((M₁ - S.mInf * i.1) / p) + p * ((M₂ - S.mInf * j.1) / p) + S.mInf * p := by ring
            omega
          exact S.LC_mono_term (M₁ + M₂) _ ⟨s, by omega⟩ hms
            (S.LE_mono hle_s (S.LE_mul hprod_mem S.fAH_mem_LE))
        · have hms : S.mInf * (s + 1) ≤ M₁ + M₂ := by
            have : S.mInf * (s + 1) ≤ S.mInf * (i.1 + j.1) := Nat.mul_le_mul_left S.mInf (by omega)
            omega
          have hle_s1 : (M₁ - S.mInf * i.1) / p + (M₂ - S.mInf * j.1) / p ≤ (M₁ + M₂ - S.mInf * (s + 1)) / p := by
            rw [Nat.le_div_iff_mul_le hp.out.pos]
            have h2 : S.mInf * (s + 1) ≤ S.mInf * (i.1 + j.1) := Nat.mul_le_mul_left S.mInf (by omega)
            have hlin : ((M₁ - S.mInf * i.1) / p + (M₂ - S.mInf * j.1) / p) * p =
                p * ((M₁ - S.mInf * i.1) / p) + p * ((M₂ - S.mInf * j.1) / p) := by ring
            omega
          exact S.LC_mono_term (M₁ + M₂) _ ⟨s + 1, hs_lt⟩ hms (S.LE_mono hle_s1 hprod_mem)
    · have hy0 : S.coeffR y j = 0 := by have := hy j; rwa [ite_eq_right hj] at this
      rw [hy0, mul_zero, map_zero, zero_mul]; exact Submodule.zero_mem _
  · have hx0 : S.coeffR x i = 0 := by have := hx i; rwa [ite_eq_right hi] at this
    rw [hx0, zero_mul, map_zero, zero_mul]; exact Submodule.zero_mem _

private lemma LC_pow (S : MPSetup a b R₀ ξ η c) {M : ℕ} {x : S.R} (hx : x ∈ S.LC_DInf M) (e : ℕ) :
    x ^ e ∈ S.LC_DInf (e * M) := by
  induction e with
  | zero =>
    have h1eq : (1 : S.R) = AdjoinRoot.of S.polyR 1 * (AdjoinRoot.root S.polyR) ^ (0 : Fin p).1 := by simp
    rw [pow_zero, zero_mul, h1eq]
    exact S.LC_mono_term 0 1 ⟨0, hp.out.pos⟩ (by simp) (by simpa using S.one_mem_LE0)
  | succ e ih =>
    rw [pow_succ, show (e + 1) * M = e * M + M by ring]
    exact S.LC_mul ih hx

private lemma LC_Lspan_val (S : MPSetup a b R₀ ξ η c) (M : ℕ) (x : S.RL)
    (hx : x ∈ Submodule.span S.L (S.emb '' (S.LC_DInf M : Set S.R))) :
    ∀ r : Fin p, asCoeff (p := p) S.αL x r ∈
      if S.mInf * r.1 ≤ M then Submodule.span S.L (S.embA '' (S.LE_SInf ((M - S.mInf * r.1) / p) : Set S.AH)) else ⊥ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, hy, rfl⟩ r
    rw [S.emb_coeff y r]
    have hyr := hy r
    split_ifs with h
    · rw [ite_eq_left h] at hyr
      exact Submodule.subset_span ⟨S.coeffR y r, hyr, rfl⟩
    · rw [ite_eq_right h] at hyr
      rw [hyr, map_zero]; exact Submodule.zero_mem _
  · intro r; rw [asCoeff_zero]; split_ifs <;> exact Submodule.zero_mem _
  · intro x y _ _ ihx ihy r
    rw [asCoeff_add]; have h1 := ihx r; have h2 := ihy r
    split_ifs with h
    · rw [ite_eq_left h] at h1 h2; exact Submodule.add_mem _ h1 h2
    · rw [ite_eq_right h] at h1 h2; exact Submodule.add_mem _ h1 h2
  · intro c₀ x _ ihx r
    rw [asCoeff_smul_L]; have h1 := ihx r
    split_ifs with h
    · rw [ite_eq_left h] at h1; exact Submodule.smul_mem _ c₀ h1
    · rw [ite_eq_right h] at h1; exact Submodule.smul_mem _ c₀ h1

private lemma LC_window (S : MPSetup a b R₀ ξ η c)
    {P₁ : (shortWeierstrass S.aL S.bL).toAffine.Point} (hP₁ : P₁ ∈ S.SInf)
    (M : ℕ) (x : S.RL)
    (hx : x ∈ Submodule.span S.L (S.emb '' (S.LC_DInf M : Set S.R))) (hx0 : x ≠ 0) :
    let V := asMultiPoleVal (p := p) (ιField S.h2L P₁) S.hmInf_pos S.hmInf_ndvd (S.hfP0_pole P₁ hP₁)
    ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤ V.val x ∧
    V.val x ≤ ((((S.n - 1) * M : ℕ) : ℤ) : WithTop ℤ) := by
  intro V
  have hcoeff_mem := S.LC_Lspan_val M x hx
  constructor
  · change ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤
      Finset.univ.inf (fun r : Fin p => asTermVal (p := p) (ιField S.h2L P₁) S.mInf (asCoeff (p := p) S.αL x r) r)
    refine Finset.le_inf fun r _ => ?_
    have hr := hcoeff_mem r
    by_cases hmr : S.mInf * r.1 ≤ M
    · rw [ite_eq_left hmr] at hr
      have hvp := (S.LE_Lspan_val ((M - S.mInf * r.1) / p) _ hr).1 P₁ hP₁
      unfold asTermVal
      cases ho : (ιField S.h2L P₁ (asCoeff (p := p) S.αL x r)).orderTop with
      | top => exact le_top
      | coe d =>
        rw [ho] at hvp
        have hle_z := WithTop.coe_le_coe.mp hvp
        apply WithTop.coe_le_coe.mpr
        have hdiv : p * ((M - S.mInf * r.1) / p) ≤ M - S.mInf * r.1 := Nat.mul_div_le _ _
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
        have hdiv_z : (p : ℤ) * (((M - S.mInf * r.1) / p : ℕ) : ℤ) ≤ (M : ℤ) - (S.mInf : ℤ) * (r.1 : ℤ) := by
          have := Nat.cast_le (α := ℤ).mpr hdiv; push_cast at this; omega
        nlinarith
    · rw [ite_eq_right hmr, Submodule.mem_bot] at hr
      rw [hr, (asTermVal_eq_top_iff (ιField S.h2L P₁) S.mInf 0 r).mpr rfl]; exact le_top
  · obtain ⟨r₀, hr₀_eq, hr₀_ne, _⟩ := asVal_unique_min (ιField S.h2L P₁) S.hmInf_ndvd S.αL hx0
    change asVal (p := p) (ιField S.h2L P₁) S.mInf S.αL x ≤ _
    rw [hr₀_eq]
    have hr := hcoeff_mem r₀
    have hmr : S.mInf * r₀.1 ≤ M := by
      by_contra hnot; rw [ite_eq_right hnot, Submodule.mem_bot] at hr; exact hr₀_ne hr
    rw [ite_eq_left hmr] at hr
    have hvals := S.LE_Lspan_val ((M - S.mInf * r₀.1) / p) _ hr
    have hup := (product_formula_le_zero S.h2L S.hΔL hr₀_ne S.SInf ((M - S.mInf * r₀.1) / p : ℕ)
      hvals.1 hvals.2).1 P₁ hP₁
    rw [S.hSInf_card] at hup
    have hne_ι : ιField S.h2L P₁ (asCoeff (p := p) S.αL x r₀) ≠ 0 :=
      fun h0 => hr₀_ne ((ιField S.h2L P₁).injective (h0.trans (map_zero _).symm))
    have hord := laurent_orderTop_eq_order hne_ι
    rw [hord] at hup
    have hup_z := WithTop.coe_le_coe.mp hup
    unfold asTermVal; rw [hord]
    apply WithTop.coe_le_coe.mpr
    have hdiv : p * ((M - S.mInf * r₀.1) / p) ≤ M - S.mInf * r₀.1 := Nat.mul_div_le _ _
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    have hdiv_z : (p : ℤ) * (((M - S.mInf * r₀.1) / p : ℕ) : ℤ) ≤ (M : ℤ) - (S.mInf : ℤ) * (r₀.1 : ℤ) := by
      have := Nat.cast_le (α := ℤ).mpr hdiv; push_cast at this; omega
    have hnm1 : (0 : ℤ) ≤ ((S.n - 1 : ℕ) : ℤ) := by positivity
    have hmr_nn : (0 : ℤ) ≤ (S.mInf : ℤ) * (r₀.1 : ℤ) := by positivity
    have h1 : (p : ℤ) * (ιField S.h2L P₁ (asCoeff (p := p) S.αL x r₀)).order ≤
        (p : ℤ) * ((((S.n - 1) * ((M - S.mInf * r₀.1) / p) : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_left hup_z hp_pos.le
    have h2 : (p : ℤ) * ((((S.n - 1) * ((M - S.mInf * r₀.1) / p) : ℕ) : ℤ)) =
        ((S.n - 1 : ℕ) : ℤ) * ((p : ℤ) * (((M - S.mInf * r₀.1) / p : ℕ) : ℤ)) := by
      push_cast; ring
    have h3 : ((S.n - 1 : ℕ) : ℤ) * ((p : ℤ) * (((M - S.mInf * r₀.1) / p : ℕ) : ℤ)) ≤
        ((S.n - 1 : ℕ) : ℤ) * ((M : ℤ) - (S.mInf : ℤ) * (r₀.1 : ℤ)) :=
      mul_le_mul_of_nonneg_left hdiv_z hnm1
    have h3' : ((S.n - 1 : ℕ) : ℤ) * ((M : ℤ) - (S.mInf : ℤ) * (r₀.1 : ℤ)) =
        ((S.n - 1 : ℕ) : ℤ) * (M : ℤ) - ((S.n - 1 : ℕ) : ℤ) * ((S.mInf : ℤ) * (r₀.1 : ℤ)) := by ring
    have h4 : (0 : ℤ) ≤ ((S.n - 1 : ℕ) : ℤ) * ((S.mInf : ℤ) * (r₀.1 : ℤ)) := mul_nonneg hnm1 hmr_nn
    rw [Nat.cast_mul]; linarith

private lemma LI_L (S : MPSetup a b R₀ ξ η c) (M s : ℕ) (u : Fin s → S.LC_DInf M)
    (hu : LinearIndependent K u) : LinearIndependent S.L (fun i => S.emb (u i).1) := by
  rw [Fintype.linearIndependent_iff]
  intro cs hcs
  by_contra hnot; push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  obtain ⟨ℓ, hℓ⟩ := exists_linear_retract (K := K) (L := S.L) hi₀
  have hsumR : ∑ i : Fin s, ℓ (cs i) • (u i).1 = 0 := by
    have hcoeff0 : ∀ r : Fin p, S.coeffR (∑ i : Fin s, ℓ (cs i) • (u i).1) r = 0 := fun r => by
      have hlinR : ∀ (t : Finset (Fin s)) (f : Fin s → K),
          S.coeffR (∑ i ∈ t, f i • (u i).1) r = ∑ i ∈ t, f i • S.coeffR (u i).1 r := fun t f => by
        induction t using Finset.induction with
        | empty => dsimp only [coeffR]; simp
        | insert a t hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat]
          change S.pbR.basis.repr (f a • (u a).1 + ∑ i ∈ t, f i • (u i).1) _ = _
          rw [map_add, Finsupp.add_apply, ← ih]
          congr 1
          have h1 : f a • (u a).1 = (algebraMap K S.AH (f a)) • (u a).1 := by
            rw [← algebraMap_smul S.AH (f a) (u a).1]
          dsimp only [coeffR]; rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def]
      rw [hlinR]
      by_cases hmr : S.mInf * r.1 ≤ M
      · set d := (M - S.mInf * r.1) / p
        have hex_w : ∀ i : Fin s, ∃ w : S.E0K, S.divH d w = S.coeffR (u i).1 r := fun i => by
          have hi := (u i).2 r; rw [ite_eq_left hmr] at hi
          rcases hi with ⟨w, _, hw⟩; exact ⟨w, hw⟩
        choose w hw using hex_w
        have hL_r : ∑ i : Fin s, cs i • S.embA (S.coeffR (u i).1 r) = 0 := by
          have h := congrArg (fun x => asCoeff (p := p) S.αL x r) hcs
          rw [asCoeff_zero] at h
          have hlinL : ∀ (t : Finset (Fin s)),
              asCoeff (p := p) S.αL (∑ i ∈ t, cs i • S.emb (u i).1) r =
                ∑ i ∈ t, cs i • S.embA (S.coeffR (u i).1 r) := fun t => by
            induction t using Finset.induction with
            | empty => simp [asCoeff_zero]
            | insert a t hat ih =>
              rw [Finset.sum_insert hat, Finset.sum_insert hat, asCoeff_add, asCoeff_smul_L, S.emb_coeff, ih]
          rwa [hlinL] at h
        have hE0L_0 : ∑ i : Fin s, cs i • S.mapKL (w i) = 0 := by
          have hmul : ∑ i : Fin s, cs i • S.mapE0_FEL (w i) = 0 := by
            have h1 := congrArg (· * (S.mapE0_FEL S.H) ^ d) hL_r
            rw [zero_mul, Finset.sum_mul] at h1
            rw [← h1]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hw i]
            change cs i • S.mapE0_FEL (w i) = (cs i • S.embA (Localization.mk (w i) (S.powH d))) * (S.mapE0_FEL S.H) ^ d
            rw [S.embA_mk, Algebra.smul_def, Algebra.smul_def, mul_assoc,
              div_mul_cancel₀ _ (pow_ne_zero d (isUnit_iff_ne_zero.mp S.H_unit_FEL))]
          apply IsFractionRing.injective S.E0L S.FEL
          rw [map_zero, map_sum, ← hmul]
          refine Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, Algebra.smul_def]; rfl
        have hE0K_0 : ∑ i : Fin s, ℓ (cs i) • w i = 0 := by
          apply EllipticCoordRing.ext_coeffE; intro m
          rw [EllipticCoordRing.coeffE_zero]
          have hL_m := congrArg (fun x => EllipticCoordRing.coeffE x m) hE0L_0
          rw [EllipticCoordRing.coeffE_zero] at hL_m
          have hlinL : ∀ (t : Finset (Fin s)),
              EllipticCoordRing.coeffE (∑ i ∈ t, cs i • S.mapKL (w i)) m =
                ∑ i ∈ t, cs i * EllipticCoordRing.coeffE (S.mapKL (w i)) m := fun t => by
            induction t using Finset.induction with
            | empty => simp [EllipticCoordRing.coeffE_zero]
            | insert a t hat ih =>
              rw [Finset.sum_insert hat, Finset.sum_insert hat, EllipticCoordRing.coeffE_add,
                EllipticCoordRing.coeffE_smul, ih]
          have hlinK : ∀ (t : Finset (Fin s)),
              EllipticCoordRing.coeffE (∑ i ∈ t, ℓ (cs i) • w i) m =
                ∑ i ∈ t, ℓ (cs i) * EllipticCoordRing.coeffE (w i) m := fun t => by
            induction t using Finset.induction with
            | empty => simp [EllipticCoordRing.coeffE_zero]
            | insert a t hat ih =>
              rw [Finset.sum_insert hat, Finset.sum_insert hat, EllipticCoordRing.coeffE_add,
                EllipticCoordRing.coeffE_smul, ih]
          rw [hlinL] at hL_m; rw [hlinK]
          have hℓ0 := congrArg ℓ hL_m
          rw [map_zero, map_sum] at hℓ0
          rw [← hℓ0]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [EllipticCoordRing.coeffE_mapRingHom, mul_comm (cs i), ← Algebra.smul_def,
            map_smul, smul_eq_mul, mul_comm]
        have hdiv := congrArg (S.divH d) hE0K_0
        rw [map_zero, map_sum] at hdiv
        rw [← hdiv]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, hw i]
      · refine Finset.sum_eq_zero fun i _ => ?_
        have hi := (u i).2 r; rw [ite_eq_right hmr] at hi; rw [hi, smul_zero]
    rw [← S.coeffR_sum (∑ i : Fin s, ℓ (cs i) • (u i).1)]
    exact Finset.sum_eq_zero fun r _ => by rw [hcoeff0 r, map_zero, zero_mul]
  have hsum_sub : ∑ i : Fin s, ℓ (cs i) • u i = 0 := by
    apply Subtype.ext
    change (S.LC_DInf M).subtype (∑ i : Fin s, ℓ (cs i) • u i) = 0
    rw [map_sum]; exact hsumR
  exact one_ne_zero (hℓ.symm.trans (Fintype.linearIndependent_iff.mp hu (fun i => ℓ (cs i)) hsum_sub i₀))

-- Part 4: Good points `Pts_good`, evaluation homs `evA` / `evR`, and `Pts.card ≤ Pts_good.card + 2 * p`!

private noncomputable def Pts (S : MPSetup a b R₀ ξ η c) :
    Finset ((shortWeierstrass S.aK S.bK).toAffine.Point × K) :=
  Finset.univ.filter fun Qt =>
    langPtK K Qt.1 + R₀ ≠ 0 ∧
    Qt.2 ^ p - Qt.2 =
      algebraMap (ZMod p) K ξ * affPointX (langPtK K Qt.1 + R₀) +
      algebraMap (ZMod p) K η * affPointY (langPtK K Qt.1 + R₀) + c

private noncomputable def Pts_good (S : MPSetup a b R₀ ξ η c) :
    Finset ((shortWeierstrass S.aK S.bK).toAffine.Point × K) :=
  S.Pts.filter fun Qt => Qt.1 ≠ 0 ∧ Qt.1 ≠ -S.QSigmaK

private lemma Pts_bad_le (S : MPSetup a b R₀ ξ η c) : S.Pts.card ≤ S.Pts_good.card + 2 * p := by
  have hsplit : S.Pts = S.Pts_good ∪ (S.Pts.filter fun Qt => Qt.1 = 0 ∨ Qt.1 = -S.QSigmaK) := by
    ext Qt; simp only [Pts_good, Finset.mem_union, Finset.mem_filter]; tauto
  have hbad_le : (S.Pts.filter fun Qt => Qt.1 = 0 ∨ Qt.1 = -S.QSigmaK).card ≤ 2 * p := by
    have hsub : (S.Pts.filter fun Qt => Qt.1 = 0 ∨ Qt.1 = -S.QSigmaK) ⊆
        (S.Pts.filter fun Qt => Qt.1 = 0) ∪ (S.Pts.filter fun Qt => Qt.1 = -S.QSigmaK) := by
      intro Qt hQt; simp only [Finset.mem_union, Finset.mem_filter] at hQt ⊢
      rcases hQt.2 with h | h <;> [left; right] <;> exact ⟨hQt.1, h⟩
    have hfib : ∀ Q₀ : (shortWeierstrass S.aK S.bK).toAffine.Point,
        (S.Pts.filter fun Qt => Qt.1 = Q₀).card ≤ p := fun Q₀ => by
      let rhs : K := algebraMap (ZMod p) K ξ * affPointX (langPtK K Q₀ + R₀) +
        algebraMap (ZMod p) K η * affPointY (langPtK K Q₀ + R₀) + c
      have hinj : Set.InjOn (Prod.snd : (shortWeierstrass S.aK S.bK).toAffine.Point × K → K)
          ↑(S.Pts.filter fun Qt => Qt.1 = Q₀) := by
        intro u hu v hv huv
        exact Prod.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) huv
      have himg : (S.Pts.filter fun Qt => Qt.1 = Q₀).image Prod.snd ⊆
          Finset.univ.filter fun t : K => t ^ p - t = rhs := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨⟨Q, t'⟩, hQt, rfl⟩
        have h1 := Finset.mem_filter.mp hQt
        have hQ0 : Q = Q₀ := h1.2
        have h2 := (Finset.mem_filter.mp h1.1).2.2
        rw [hQ0] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      calc (S.Pts.filter fun Qt => Qt.1 = Q₀).card
          = ((S.Pts.filter fun Qt => Qt.1 = Q₀).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.filter fun t : K => t ^ p - t = rhs).card := Finset.card_le_card himg
        _ ≤ p := card_artinSchreier_fiber_le rhs
    calc (S.Pts.filter fun Qt => Qt.1 = 0 ∨ Qt.1 = -S.QSigmaK).card
        ≤ ((S.Pts.filter fun Qt => Qt.1 = 0) ∪ (S.Pts.filter fun Qt => Qt.1 = -S.QSigmaK)).card :=
          Finset.card_le_card hsub
      _ ≤ (S.Pts.filter fun Qt => Qt.1 = 0).card + (S.Pts.filter fun Qt => Qt.1 = -S.QSigmaK).card :=
          Finset.card_union_le _ _
      _ ≤ p + p := add_le_add (hfib 0) (hfib (-S.QSigmaK))
      _ = 2 * p := by ring
  calc S.Pts.card = (S.Pts_good ∪ (S.Pts.filter fun Qt => Qt.1 = 0 ∨ Qt.1 = -S.QSigmaK)).card := by rw [← hsplit]
    _ ≤ S.Pts_good.card + (S.Pts.filter fun Qt => Qt.1 = 0 ∨ Qt.1 = -S.QSigmaK).card := Finset.card_union_le _ _
    _ ≤ S.Pts_good.card + 2 * p := Nat.add_le_add_left hbad_le _

private lemma map_lang_add_R0_eq (S : MPSetup a b R₀ ξ η c)
    (Q : (shortWeierstrass S.aK S.bK).toAffine.Point) :
    have _ := S.hcharL
    have haL_eq : S.aL = algebraMap (ZMod p) S.L a := (IsScalarTower.algebraMap_apply (ZMod p) K S.L a).symm
    have hbL_eq : S.bL = algebraMap (ZMod p) S.L b := (IsScalarTower.algebraMap_apply (ZMod p) K S.L b).symm
    castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK)
        (langPtK K Q + R₀) =
      langPtK S.L (castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _)
        (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK Q)) +
      castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK) R₀ := by
  dsimp only
  have _ := S.hcharL
  have hKL_zmod : ∀ r : ZMod p, algebraMap K S.L (algebraMap (ZMod p) K r) = algebraMap (ZMod p) S.L r :=
    fun r => (IsScalarTower.algebraMap_apply (ZMod p) K S.L r).symm
  have haL_eq : S.aL = algebraMap (ZMod p) S.L a := hKL_zmod a
  have hbL_eq : S.bL = algebraMap (ZMod p) S.L b := hKL_zmod b
  rw [map_add, shortWeierstrassPointMap_langPtK (algebraMap K S.L) hKL_zmod Q]
  congr 1

private lemma notMem_SInf_of_lang_ne_zero (S : MPSetup a b R₀ ξ η c)
    {Q : (shortWeierstrass S.aK S.bK).toAffine.Point} (hLR0 : langPtK K Q + R₀ ≠ 0) :
    shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK Q ∉ S.SInf := by
  have _ := S.hcharL
  have haL_eq : S.aL = algebraMap (ZMod p) S.L a := (IsScalarTower.algebraMap_apply (ZMod p) K S.L a).symm
  have hbL_eq : S.bL = algebraMap (ZMod p) S.L b := (IsScalarTower.algebraMap_apply (ZMod p) K S.L b).symm
  intro hmem
  have h0 := (S.hSInf_iff _).mp hmem
  rw [← S.map_lang_add_R0_eq Q] at h0
  cases hS : langPtK K Q + R₀ with
  | zero => exact hLR0 hS
  | some xS yS hSns =>
    rw [hS] at h0
    have hnsZ : (shortWeierstrass (algebraMap (ZMod p) S.L a) (algebraMap (ZMod p) S.L b)).toAffine.Nonsingular
        (algebraMap K S.L xS) (algebraMap K S.L yS) := by
      have h := (shortWeierstrass_nonsingular_map_iff (algebraMap K S.L) S.aK S.bK xS yS).mpr hSns
      change (shortWeierstrass S.aL S.bL).toAffine.Nonsingular _ _ at h
      rwa [haL_eq, hbL_eq] at h
    rw [castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hnsZ rfl] at h0
    cases h0

private lemma evalA_spec (S : MPSetup a b R₀ ξ η c)
    (Q : (shortWeierstrass S.aK S.bK).toAffine.Point)
    (hQ0 : Q ≠ 0) (hLR0 : langPtK K Q + R₀ ≠ 0) (hQneg : Q ≠ -S.QSigmaK) :
    ∃ evA : S.AH →ₐ[K] K,
      (∀ u : S.E0K, evA (algebraMap S.E0K S.AH u) =
        u.fst.eval (affPointX Q) + affPointY Q * u.snd.eval (affPointX Q)) ∧
      (∀ z : S.AH, ((0 : ℤ) : WithTop ℤ) ≤ (ιField S.h2L (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK Q) (S.embA z)).orderTop ∧
        (ιField S.h2L (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK Q) (S.embA z)).coeff 0 =
          algebraMap K S.L (evA z)) ∧
      evA S.fAH =
        algebraMap (ZMod p) K ξ * affPointX (langPtK K Q + R₀) +
        algebraMap (ZMod p) K η * affPointY (langPtK K Q + R₀) + c := by
  have _ := S.hcharL
  have hKL_zmod : ∀ r : ZMod p, algebraMap K S.L (algebraMap (ZMod p) K r) = algebraMap (ZMod p) S.L r :=
    fun r => (IsScalarTower.algebraMap_apply (ZMod p) K S.L r).symm
  have haL_eq : S.aL = algebraMap (ZMod p) S.L a := hKL_zmod a
  have hbL_eq : S.bL = algebraMap (ZMod p) S.L b := hKL_zmod b
  let Q_aff : AffPt S.aK S.bK := ⟨Q, hQ0⟩
  have hQ_some : Q = WeierstrassCurve.Affine.Point.some Q_aff.x Q_aff.y Q_aff.ns := AffPt.pt_eq_some Q_aff
  have hQx : affPointX Q = Q_aff.x := by rw [hQ_some]; rfl
  have hQy : affPointY Q = Q_aff.y := by rw [hQ_some]; rfl
  let QL := shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK Q
  have hQL_ne0 : QL ≠ 0 := fun h => hQ0 (shortWeierstrassPointMap_injective _ _ _ (h.trans (map_zero _).symm))
  let QL_aff : AffPt S.aL S.bL := ⟨QL, hQL_ne0⟩
  have hQL_notSInf : QL ∉ S.SInf := S.notMem_SInf_of_lang_ne_zero hLR0
  have hH_ord0 : (ιRing S.h2L QL (S.mapKL S.H)).orderTop = ((0 : ℤ) : WithTop ℤ) := by
    have h := S.hH_val QL_aff
    have hne_neg : QL ≠ shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK (-S.QSigmaK) :=
      fun he => hQneg (shortWeierstrassPointMap_injective _ _ _ he)
    change (ιRing S.h2L QL_aff.1 (S.mapKL S.H)).orderTop = _
    rw [h, ite_eq_right hQL_notSInf, ite_eq_right (fun hc => hne_neg hc.2)]; rfl
  have hev_H_ne0 : S.H.fst.eval Q_aff.x + Q_aff.y * S.H.snd.eval Q_aff.x ≠ 0 := by
    intro h0
    have hc0 : (ιRing S.h2L QL (S.mapKL S.H)).coeff 0 = 0 := by
      rw [← laurentMapHom_ιRing (algebraMap K S.L) S.h2K S.h2L Q S.H, laurentMapHom_coeff]
      rw [hQ_some, (ιRing_affine_orderTop_and_coeff_zero S.h2K Q_aff.ns S.H).2, h0, map_zero]
    have hne_ι : ιRing S.h2L QL (S.mapKL S.H) ≠ 0 := fun h => by
      rw [h, HahnSeries.orderTop_zero] at hH_ord0; exact WithTop.top_ne_coe hH_ord0
    have hord0 : (ιRing S.h2L QL (S.mapKL S.H)).order = 0 :=
      WithTop.coe_injective ((laurent_orderTop_eq_order hne_ι).symm.trans hH_ord0)
    have hlc := HahnSeries.leadingCoeff_ne_zero.mpr hne_ι
    rw [HahnSeries.leadingCoeff_eq, hord0] at hlc
    exact hlc hc0
  let evE0 : S.E0K →ₐ[K] K := EllipticCoordRing.evalAlgHom (by
    have h := (shortWeierstrass_equation_iff S.aK S.bK Q_aff.x Q_aff.y).mp Q_aff.ns.1; simpa using h)
  have hH_unit_K : IsUnit (evE0 S.H) := isUnit_iff_ne_zero.mpr hev_H_ne0
  let evA : S.AH →ₐ[K] K :=
    { toRingHom := IsLocalization.Away.lift S.H hH_unit_K
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply K S.E0K S.AH]
        change IsLocalization.Away.lift S.H hH_unit_K (algebraMap S.E0K S.AH (algebraMap K S.E0K r)) = r
        rw [IsLocalization.Away.lift_eq S.H hH_unit_K, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.commutes]; rfl }
  have hevA_alg : ∀ u : S.E0K, evA (algebraMap S.E0K S.AH u) =
      u.fst.eval (affPointX Q) + affPointY Q * u.snd.eval (affPointX Q) := fun u => by
    change IsLocalization.Away.lift S.H hH_unit_K (algebraMap S.E0K S.AH u) = _
    rw [IsLocalization.Away.lift_eq S.H hH_unit_K, hQx, hQy]; rfl
  have hevA_compat : ∀ z : S.AH,
      ((0 : ℤ) : WithTop ℤ) ≤ (ιField S.h2L QL (S.embA z)).orderTop ∧
      (ιField S.h2L QL (S.embA z)).coeff 0 = algebraMap K S.L (evA z) := by
    intro z
    obtain ⟨⟨w, ⟨s, d, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers S.H) z
    have hι_mul : ιField S.h2L QL (S.embA z) * (ιRing S.h2L QL (S.mapKL S.H)) ^ d = ιRing S.h2L QL (S.mapKL w) := by
      have h1 := congrArg (fun x => ιField S.h2L QL (S.embA x)) hz
      rw [map_mul, map_mul] at h1
      have hs1 : ιField S.h2L QL (S.embA (algebraMap S.E0K S.AH (S.H ^ d))) = (ιRing S.h2L QL (S.mapKL S.H)) ^ d := by
        rw [S.embA_algMap]; simp only [mapE0_FEL, RingHom.comp_apply, map_pow, ιField_algebraMap]
      have hs2 : ιField S.h2L QL (S.embA (algebraMap S.E0K S.AH w)) = ιRing S.h2L QL (S.mapKL w) := by
        rw [S.embA_algMap]; simp only [mapE0_FEL, RingHom.comp_apply, ιField_algebraMap]
      rwa [hs1, hs2] at h1
    have hw_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ (ιRing S.h2L QL (S.mapKL w)).orderTop := by
      rw [← laurentMapHom_ιRing (algebraMap K S.L) S.h2K S.h2L Q w, laurentMapHom_orderTop, hQ_some]
      exact (ιRing_affine_orderTop_and_coeff_zero S.h2K Q_aff.ns w).1
    have hden_ord : ((ιRing S.h2L QL (S.mapKL S.H)) ^ d).orderTop = ((0 : ℤ) : WithTop ℤ) := by
      rw [orderTop_pow_of_eq hH_ord0 d]; simp
    have hz_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ (ιField S.h2L QL (S.embA z)).orderTop := by
      have hpow_ne : (ιRing S.h2L QL (S.mapKL S.H)) ^ d ≠ 0 := fun h0 => by
        rw [h0, HahnSeries.orderTop_zero] at hden_ord; exact WithTop.top_ne_coe hden_ord
      have heq : ιField S.h2L QL (S.embA z) = ιRing S.h2L QL (S.mapKL w) / (ιRing S.h2L QL (S.mapKL S.H)) ^ d :=
        eq_div_of_mul_eq hpow_ne hι_mul
      rw [heq]; simpa using orderTop_div_ge hw_ge0 hden_ord
    have hc0_eq : (ιField S.h2L QL (S.embA z)).coeff 0 * (algebraMap K S.L (evE0 S.H)) ^ d =
        algebraMap K S.L (evE0 w) := by
      have hc := congrArg (fun f : LaurentSeries S.L => f.coeff 0) hι_mul
      rw [laurent_coeff_zero_mul hz_ge0 (by rw [hden_ord])] at hc
      have hpow_c0 : ∀ t : ℕ, ((ιRing S.h2L QL (S.mapKL S.H)) ^ t).coeff 0 = (algebraMap K S.L (evE0 S.H)) ^ t := fun t => by
        induction t with
        | zero => rw [pow_zero, pow_zero, HahnSeries.coeff_one, ite_eq_left rfl]
        | succ t ih =>
          rw [pow_succ, pow_succ, laurent_coeff_zero_mul (by rw [orderTop_pow_of_eq hH_ord0 t]; simp) (by rw [hH_ord0]), ih]
          congr 1
          rw [← laurentMapHom_ιRing (algebraMap K S.L) S.h2K S.h2L Q S.H, laurentMapHom_coeff,
            hQ_some, (ιRing_affine_orderTop_and_coeff_zero S.h2K Q_aff.ns S.H).2]; rfl
      have hw_c0 : (ιRing S.h2L QL (S.mapKL w)).coeff 0 = algebraMap K S.L (evE0 w) := by
        rw [← laurentMapHom_ιRing (algebraMap K S.L) S.h2K S.h2L Q w, laurentMapHom_coeff,
          hQ_some, (ιRing_affine_orderTop_and_coeff_zero S.h2K Q_aff.ns w).2]; rfl
      rwa [hpow_c0 d, hw_c0] at hc
    have hev_mul : algebraMap K S.L (evA z) * (algebraMap K S.L (evE0 S.H)) ^ d = algebraMap K S.L (evE0 w) := by
      have h1 := congrArg (fun x => algebraMap K S.L (evA x)) hz
      rw [map_mul, map_mul] at h1
      have hs1 : evA (algebraMap S.E0K S.AH (S.H ^ d)) = (evE0 S.H) ^ d := by
        change IsLocalization.Away.lift S.H hH_unit_K (algebraMap S.E0K S.AH (S.H ^ d)) = _
        rw [IsLocalization.Away.lift_eq S.H hH_unit_K, map_pow]; rfl
      have hs2 : evA (algebraMap S.E0K S.AH w) = evE0 w := by
        change IsLocalization.Away.lift S.H hH_unit_K (algebraMap S.E0K S.AH w) = _
        rw [IsLocalization.Away.lift_eq S.H hH_unit_K]; rfl
      rw [hs1, hs2, map_pow] at h1; exact h1
    have hden_ne0 : (algebraMap K S.L (evE0 S.H)) ^ d ≠ 0 :=
      pow_ne_zero d ((map_ne_zero_iff _ (algebraMap K S.L).injective).mpr hev_H_ne0)
    exact ⟨hz_ge0, mul_right_cancel₀ hden_ne0 (hc0_eq.trans hev_mul.symm)⟩
  have hevA_fAH : evA S.fAH =
      algebraMap (ZMod p) K ξ * affPointX (langPtK K Q + R₀) +
      algebraMap (ZMod p) K η * affPointY (langPtK K Q + R₀) + c := by
    apply (algebraMap K S.L).injective
    rw [← (hevA_compat S.fAH).2, S.embA_fAH]
    cases hLR : langPtK K Q + R₀ with
    | zero => exact absurd hLR hLR0
    | some xS yS hSns =>
      have hnsZ : (shortWeierstrass (algebraMap (ZMod p) S.L a) (algebraMap (ZMod p) S.L b)).toAffine.Nonsingular
          (algebraMap K S.L xS) (algebraMap K S.L yS) := by
        have h := (shortWeierstrass_nonsingular_map_iff (algebraMap K S.L) S.aK S.bK xS yS).mpr hSns
        change (shortWeierstrass S.aL S.bL).toAffine.Nonsingular _ _ at h
        rwa [haL_eq, hbL_eq] at h
      have hS_eq : langPtK S.L (castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _) QL) +
          castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK) R₀ =
          WeierstrassCurve.Affine.Point.some (algebraMap K S.L xS) (algebraMap K S.L yS) hnsZ := by
        rw [← S.map_lang_add_R0_eq Q, hLR, castWeierstrassMap_some haL_eq hbL_eq _ _ _ _ _ hnsZ rfl]
      have hreg := (S.hfP0_reg QL hQL_notSInf (algebraMap K S.L xS) (algebraMap K S.L yS) hnsZ hS_eq).2
      rw [hreg]
      simp only [affPointX, affPointY, map_add, map_mul, hKL_zmod]
  exact ⟨evA, hevA_alg, hevA_compat, hevA_fAH⟩

private lemma exists_evalR_good (S : MPSetup a b R₀ ξ η c) :
    ∃ evR : { x // x ∈ S.Pts_good } → (S.R →ₐ[K] K),
      Function.Injective evR ∧
      (∀ q, evR q (AdjoinRoot.root S.polyR) = q.1.2) ∧
      (∀ q (z : S.AH), ((0 : ℤ) : WithTop ℤ) ≤
          (ιField S.h2L (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1) (S.embA z)).orderTop ∧
        (ιField S.h2L (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1) (S.embA z)).coeff 0 =
          algebraMap K S.L (evR q (AdjoinRoot.of S.polyR z))) := by
  have hex : ∀ Qt : { x // x ∈ S.Pts_good },
      ∃ evR : S.R →ₐ[K] K,
        (∀ u : S.E0K, evR (AdjoinRoot.of S.polyR (algebraMap S.E0K S.AH u)) =
          u.fst.eval (affPointX Qt.1.1) + affPointY Qt.1.1 * u.snd.eval (affPointX Qt.1.1)) ∧
        evR (AdjoinRoot.root S.polyR) = Qt.1.2 ∧
        (∀ z : S.AH, ((0 : ℤ) : WithTop ℤ) ≤
          (ιField S.h2L (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK Qt.1.1) (S.embA z)).orderTop ∧
          (ιField S.h2L (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK Qt.1.1) (S.embA z)).coeff 0 =
            algebraMap K S.L (evR (AdjoinRoot.of S.polyR z))) := by
    intro ⟨⟨Q, t⟩, hQt⟩
    have h1 := Finset.mem_filter.mp hQt
    have h2 := (Finset.mem_filter.mp h1.1).2
    obtain ⟨evA, hevA_alg, hevA_compat, hevA_fAH⟩ := S.evalA_spec Q h1.2.1 h2.1 h1.2.2
    let evR_ring : S.R →+* K := AdjoinRoot.lift evA.toRingHom t (by
      change Polynomial.eval₂ evA.toRingHom t (X ^ p - X - C S.fAH) = 0
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hevA_fAH]
      linear_combination h2.2)
    let evR : S.R →ₐ[K] K :=
      { toRingHom := evR_ring
        commutes' := fun r => by
          rw [IsScalarTower.algebraMap_apply K S.AH S.R]
          change AdjoinRoot.lift evA.toRingHom t _ (AdjoinRoot.of S.polyR (algebraMap K S.AH r)) = r
          rw [AdjoinRoot.lift_of, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]; rfl }
    refine ⟨evR, ?_, ?_, ?_⟩
    · intro u; change evR_ring (AdjoinRoot.of S.polyR (algebraMap S.E0K S.AH u)) = _
      rw [AdjoinRoot.lift_of]; exact hevA_alg u
    · change evR_ring (AdjoinRoot.root S.polyR) = t
      exact AdjoinRoot.lift_root _
    · intro z; have hc := hevA_compat z
      change _ ∧ _ = algebraMap K S.L (evR_ring (AdjoinRoot.of S.polyR z))
      rwa [AdjoinRoot.lift_of]
  choose evR hevR_E0 hevR_root hevR_compat using hex
  have hevR_inj : Function.Injective evR := by
    intro q₁ q₂ heq
    have hx := congrArg (fun f : S.R →ₐ[K] K => f (AdjoinRoot.of S.polyR (algebraMap S.E0K S.AH ⟨X, 0⟩))) heq
    have hy := congrArg (fun f : S.R →ₐ[K] K => f (AdjoinRoot.of S.polyR (algebraMap S.E0K S.AH ⟨0, 1⟩))) heq
    have ht := congrArg (fun f : S.R →ₐ[K] K => f (AdjoinRoot.root S.polyR)) heq
    rw [hevR_E0 q₁, hevR_E0 q₂] at hx hy
    rw [hevR_root q₁, hevR_root q₂] at ht
    simp only [Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one, mul_zero, add_zero,
      zero_add, mul_one] at hx hy
    have hQ1_ne : q₁.1.1 ≠ 0 := (Finset.mem_filter.mp q₁.2).2.1
    have hQ2_ne : q₂.1.1 ≠ 0 := (Finset.mem_filter.mp q₂.2).2.1
    have hQeq : q₁.1.1 = q₂.1.1 := by
      cases h1 : q₁.1.1 with
      | zero => exact absurd h1 hQ1_ne
      | some x₁ y₁ hns₁ =>
        cases h2 : q₂.1.1 with
        | zero => exact absurd h2 hQ2_ne
        | some x₂ y₂ hns₂ =>
          rw [h1, h2] at hx hy
          change x₁ = x₂ at hx; change y₁ = y₂ at hy
          subst hx; subst hy; rfl
    exact Subtype.ext (Prod.ext hQeq ht)
  exact ⟨evR, hevR_inj, hevR_root, hevR_compat⟩

-- Part 5: Non-pole Artin–Schreier power-series lift & Galois-Norm Bézout Zero Count!

private lemma nonpole_lift (S : MPSetup a b R₀ ξ η c)
    {M : ℕ} {W : S.R} (hWM : W ∈ S.LC_DInf M)
    (P : (shortWeierstrass S.aL S.bL).toAffine.Point) (hP : P ∉ S.SInf)
    (t₀ : S.L) (ht₀ : t₀ ^ p - t₀ = (ιField S.h2L P S.αL).coeff 0) :
    let WL := S.emb W
    have _ := S.hcharL
    have _ : CharP S.FEL p := charP_of_injective_algebraMap (algebraMap S.L S.FEL).injective p
    ∃ ev : S.RL →+* LaurentSeries S.L,
      (∀ u : S.FEL, ev (AdjoinRoot.of (asPoly p S.αL) u) = ιField S.h2L P u) ∧
      (∀ j : ZMod p, ((0 : ℤ) : WithTop ℤ) ≤ (ev (asAut (p := p) S.αL j WL)).orderTop) ∧
      (∀ j : ZMod p, (ev (asAut (p := p) S.αL j WL)).coeff 0 =
        ∑ r : Fin p, (ιField S.h2L P (asCoeff (p := p) S.αL WL r)).coeff 0 * (t₀ + (j.val : S.L)) ^ r.1) := by
  intro WL _ _
  have haL_eq : S.aL = algebraMap (ZMod p) S.L a := (IsScalarTower.algebraMap_apply (ZMod p) K S.L a).symm
  have hbL_eq : S.bL = algebraMap (ZMod p) S.L b := (IsScalarTower.algebraMap_apply (ZMod p) K S.L b).symm
  have hα_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ (ιField S.h2L P S.αL).orderTop := by
    have hSne : langPtK S.L (castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _) P) +
        castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK) R₀ ≠ 0 :=
      mt (S.hSInf_iff P).mpr hP
    cases hS : langPtK S.L (castWeierstrassMap haL_eq hbL_eq (AddMonoidHom.id _) P) +
        castWeierstrassMap haL_eq hbL_eq (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK) R₀ with
    | zero => exact absurd hS hSne
    | some xS yS hSns => exact (S.hfP0_reg P hP xS yS hSns hS).1
  obtain ⟨Γ, hΓ_eq, hΓ_c0⟩ := exists_ofPowerSeries_of_orderTop_ge_zero hα_ge0
  obtain ⟨Tps, hTps_c0, hTps_eq⟩ := exists_powerSeries_artinSchreier_root Γ t₀ (ht₀.trans hΓ_c0.symm)
  let Tl : LaurentSeries S.L := HahnSeries.ofPowerSeries ℤ S.L Tps
  have hTl_eq : Tl ^ p - Tl = ιField S.h2L P S.αL := by
    dsimp only [Tl]; rw [← map_pow, ← map_sub, hTps_eq, hΓ_eq]
  have hTl_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ Tl.orderTop :=
    orderTop_ge_of_coeff_zero_lt fun m hm => ofPowerSeries_coeff_neg Tps hm
  have hTl_c0 : Tl.coeff 0 = t₀ := by
    change (HahnSeries.ofPowerSeries ℤ S.L Tps).coeff ((0 : ℕ) : ℤ) = t₀
    rw [ofPowerSeries_coeff_nat, PowerSeries.coeff_zero_eq_constantCoeff, hTps_c0]
  let ev : S.RL →+* LaurentSeries S.L := AdjoinRoot.lift (ιField S.h2L P).toRingHom Tl (by
    change Polynomial.eval₂ (ιField S.h2L P).toRingHom Tl (X ^ p - X - C S.αL) = 0
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    linear_combination hTl_eq)
  have hcoeff_ge0 : ∀ r : Fin p, ((0 : ℤ) : WithTop ℤ) ≤ (ιField S.h2L P (asCoeff (p := p) S.αL WL r)).orderTop := fun r => by
    have hr := S.LC_Lspan_val M WL (Submodule.subset_span ⟨W, hWM, rfl⟩) r
    by_cases hmr : S.mInf * r.1 ≤ M
    · rw [ite_eq_left hmr] at hr
      exact (S.LE_Lspan_val ((M - S.mInf * r.1) / p) _ hr).2 P hP
    · rw [ite_eq_right hmr, Submodule.mem_bot] at hr; rw [hr, map_zero, HahnSeries.orderTop_zero]; exact le_top
  have hev_expand : ∀ j : ZMod p, ev (asAut (p := p) S.αL j WL) =
      ∑ r : Fin p, ιField S.h2L P (asCoeff (p := p) S.αL WL r) * (Tl + HahnSeries.C (j.val : S.L)) ^ r.1 := fun j => by
    conv_lhs => rw [← asCoeff_sum (p := p) S.αL WL]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, asAut_of, asAut_root, map_mul, map_pow, map_add, map_natCast,
      AdjoinRoot.lift_of, AdjoinRoot.lift_root, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hjC : (j.val : LaurentSeries S.L) = HahnSeries.C (j.val : S.L) := (map_natCast (HahnSeries.C (Γ := ℤ)) j.val).symm
    rw [hjC]
  have hTj_ge0_c0 : ∀ (j : ZMod p) (k : ℕ),
      ((0 : ℤ) : WithTop ℤ) ≤ ((Tl + HahnSeries.C (j.val : S.L)) ^ k).orderTop ∧
      ((Tl + HahnSeries.C (j.val : S.L)) ^ k).coeff 0 = (t₀ + (j.val : S.L)) ^ k := fun j k => by
    have hbase_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ (Tl + HahnSeries.C (j.val : S.L)).orderTop :=
      orderTop_add_ge hTl_ge0 (orderTop_C_ge_zero _)
    have hbase_c0 : (Tl + HahnSeries.C (j.val : S.L)).coeff 0 = t₀ + (j.val : S.L) := by
      rw [HahnSeries.coeff_add, hTl_c0, HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl]
    induction k with
    | zero =>
      refine ⟨by simp [HahnSeries.orderTop_one], ?_⟩
      rw [pow_zero, pow_zero, HahnSeries.coeff_one, ite_eq_left rfl]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      refine ⟨by simpa only [zero_add] using orderTop_mul_ge ih.1 hbase_ge0, ?_⟩
      rw [laurent_coeff_zero_mul ih.1 hbase_ge0, ih.2, hbase_c0]
  refine ⟨ev, fun u => AdjoinRoot.lift_of _, fun j => ?_, fun j => ?_⟩
  · rw [hev_expand j]
    have hsum_ge : ∀ s : Finset (Fin p), ((0 : ℤ) : WithTop ℤ) ≤
        (∑ r ∈ s, ιField S.h2L P (asCoeff (p := p) S.αL WL r) * (Tl + HahnSeries.C (j.val : S.L)) ^ r.1).orderTop := fun s => by
      induction s using Finset.induction with
      | empty => simp [HahnSeries.orderTop_zero]
      | insert a t hat ih =>
        rw [Finset.sum_insert hat]
        exact orderTop_add_ge (by simpa only [zero_add] using orderTop_mul_ge (hcoeff_ge0 a) (hTj_ge0_c0 j a.1).1) ih
    exact hsum_ge Finset.univ
  · rw [hev_expand j]
    have hsum_c0 : ∀ s : Finset (Fin p),
        (∑ r ∈ s, ιField S.h2L P (asCoeff (p := p) S.αL WL r) * (Tl + HahnSeries.C (j.val : S.L)) ^ r.1).coeff 0 =
        ∑ r ∈ s, (ιField S.h2L P (asCoeff (p := p) S.αL WL r)).coeff 0 * (t₀ + (j.val : S.L)) ^ r.1 := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat, HahnSeries.coeff_add,
          laurent_coeff_zero_mul (hcoeff_ge0 a) (hTj_ge0_c0 j a.1).1, (hTj_ge0_c0 j a.1).2, ih]
    exact hsum_c0 Finset.univ

private lemma asMultiPoleVal_of_eq {p : ℕ} [hp : Fact p.Prime] {L F : Type*}
    [Field L] [Field F] [Algebra L F]
    (ι : F →ₐ[L] LaurentSeries L) {m : ℕ} (hm_pos : 0 < m) (hm_ndvd : ¬ p ∣ m)
    {α : F} (hα : (ι α).orderTop = ((-(m : ℤ) : ℤ) : WithTop ℤ)) (N : F) :
    (asMultiPoleVal (p := p) ι hm_pos hm_ndvd hα).val (AdjoinRoot.of (asPoly p α) N) =
      asTermVal (p := p) ι m N ⟨0, hp.out.pos⟩ := by
  have h := asVal_of_mul_root_pow (p := p) ι m α N ⟨0, hp.out.pos⟩
  rw [pow_zero, mul_one] at h
  exact h

private lemma asNorm_pole_val_ge {p : ℕ} [hp : Fact p.Prime] {L F : Type*}
    [Field L] [Field F] [Algebra L F] [CharP F p]
    (ι : F →ₐ[L] LaurentSeries L) {m : ℕ} (hm_pos : 0 < m) (hm_ndvd : ¬ p ∣ m)
    {α : F} (hα : (ι α).orderTop = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    {WL : ASRing p α} (hWL0 : WL ≠ 0) {N : F}
    (hN_eq : AdjoinRoot.of (asPoly p α) N = ∏ j : ZMod p, asAut (p := p) α j WL) :
    N ≠ 0 ∧
    (∀ M : ℕ, ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤ (asMultiPoleVal (p := p) ι hm_pos hm_ndvd hα).val WL →
      ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤ (ι N).orderTop) := by
  let V := asMultiPoleVal (p := p) ι hm_pos hm_ndvd hα
  have hprod_val : ∀ s : Finset (ZMod p),
      V.val (∏ j ∈ s, asAut (p := p) α j WL) = ∑ j ∈ s, V.val (asAut (p := p) α j WL) := fun s => by
    induction s using Finset.induction with
    | empty => simp [V.val_one]
    | insert a t hat ih => rw [Finset.prod_insert hat, Finset.sum_insert hat, V.val_mul, ih]
  have hN_val : V.val (AdjoinRoot.of (asPoly p α) N) = ∑ _j : ZMod p, V.val WL := by
    rw [hN_eq, hprod_val]
    refine Finset.sum_congr rfl fun j _ => asVal_asAut ι hm_pos hm_ndvd hα j WL
  have hWL_fin : V.val WL ≠ ⊤ := fun h => hWL0 ((V.val_eq_top_iff WL).mp h)
  cases hval : V.val WL with
  | top => exact absurd hval hWL_fin
  | coe dw =>
    have hsum_dw : ∑ _j : ZMod p, ((dw : ℤ) : WithTop ℤ) = (((p : ℤ) * dw : ℤ) : WithTop ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← WithTop.coe_nsmul, nsmul_eq_mul]
    rw [hval, hsum_dw] at hN_val
    have hN0 : N ≠ 0 := by
      intro h0; rw [h0, map_zero, V.val_zero] at hN_val
      exact WithTop.top_ne_coe hN_val
    refine ⟨hN0, fun M hW_ge => ?_⟩
    have hdw : -(M : ℤ) ≤ dw := WithTop.coe_le_coe.mp hW_ge
    have hN_lhs := asMultiPoleVal_of_eq ι hm_pos hm_ndvd hα N
    rw [hN_lhs] at hN_val
    have hN_ne : ι N ≠ 0 := fun h => hN0 (ι.injective (h.trans (map_zero _).symm))
    have hN_ord := laurent_orderTop_eq_order hN_ne
    rw [hN_ord]
    unfold asTermVal at hN_val; rw [hN_ord] at hN_val; dsimp only at hN_val
    have heq_z : (p : ℤ) * (ι N).order - (m : ℤ) * (0 : ℤ) = (p : ℤ) * dw :=
      WithTop.coe_injective hN_val
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    exact WithTop.coe_le_coe.mpr (by nlinarith)

private lemma galois_norm_poles_and_reg (S : MPSetup a b R₀ ξ η c)
    {P₁ : (shortWeierstrass S.aL S.bL).toAffine.Point} (hP₁ : P₁ ∈ S.SInf)
    {M : ℕ} {W : S.R} (hWM : W ∈ S.LC_DInf M) (hW0 : W ≠ 0) :
    have _ := S.hcharL
    have _ : CharP S.FEL p := charP_of_injective_algebraMap (algebraMap S.L S.FEL).injective p
    ∃ N : S.FEL,
      AdjoinRoot.of (asPoly p S.αL) N = ∏ j : ZMod p, asAut (p := p) S.αL j (S.emb W) ∧
      N ≠ 0 ∧
      (∀ P ∈ S.SInf, ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤ (ιField S.h2L P N).orderTop) ∧
      (∀ P ∉ S.SInf, ((0 : ℤ) : WithTop ℤ) ≤ (ιField S.h2L P N).orderTop) := by
  have _ := S.hcharL
  have _ : CharP S.FEL p := charP_of_injective_algebraMap (algebraMap S.L S.FEL).injective p
  let WL := S.emb W
  have hWL0 : WL ≠ 0 := fun h0 => hW0 (S.emb_injective (h0.trans (map_zero S.emb).symm))
  obtain ⟨N, hN_eq⟩ := exists_asNorm (p := p) S.αL WL
  have hN0 : N ≠ 0 :=
    (asNorm_pole_val_ge (ιField S.h2L P₁) S.hmInf_pos S.hmInf_ndvd (S.hfP0_pole P₁ hP₁) hWL0 hN_eq).1
  have hN_poles : ∀ P ∈ S.SInf, ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤ (ιField S.h2L P N).orderTop := fun P hP =>
    (asNorm_pole_val_ge (ιField S.h2L P) S.hmInf_pos S.hmInf_ndvd (S.hfP0_pole P hP) hWL0 hN_eq).2 M
      (S.LC_window hP M WL (Submodule.subset_span ⟨W, hWM, rfl⟩) hWL0).1
  have hN_reg : ∀ P ∉ S.SInf, ((0 : ℤ) : WithTop ℤ) ≤ (ιField S.h2L P N).orderTop := by
    intro P hP
    have hdeg : (X ^ p - X - C ((ιField S.h2L P S.αL).coeff 0) : (S.L)[X]).degree ≠ 0 := by
      have hd := asPoly_natDegree (p := p) ((ιField S.h2L P S.αL).coeff 0)
      have hne : asPoly p ((ιField S.h2L P S.αL).coeff 0) ≠ 0 := fun h0 => by
        rw [h0, Polynomial.natDegree_zero] at hd; exact hp.out.ne_zero hd.symm
      change (asPoly p _).degree ≠ 0
      rw [Polynomial.degree_eq_natDegree hne, hd]
      exact Nat.cast_ne_zero.mpr hp.out.ne_zero
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root (X ^ p - X - C ((ιField S.h2L P S.αL).coeff 0)) hdeg
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ht₀
    obtain ⟨ev, hev_of, hev_ge0, _⟩ := S.nonpole_lift hWM P hP t₀ ht₀
    have hprod_eq : ιField S.h2L P N = ∏ j : ZMod p, ev (asAut (p := p) S.αL j WL) := by
      rw [← hev_of N, hN_eq, map_prod]
    rw [hprod_eq]
    have hprod_ge : ∀ s : Finset (ZMod p),
        ((0 : ℤ) : WithTop ℤ) ≤ (∏ j ∈ s, ev (asAut (p := p) S.αL j WL)).orderTop := fun s => by
      induction s using Finset.induction with
      | empty => simp [HahnSeries.orderTop_one]
      | insert a t hat ih =>
        rw [Finset.prod_insert hat]
        simpa only [zero_add] using orderTop_mul_ge (hev_ge0 a) ih
    exact hprod_ge Finset.univ
  exact ⟨N, hN_eq, hN0, hN_poles, hN_reg⟩

private lemma galois_norm_fiber_le (S : MPSetup a b R₀ ξ η c)
    [CharP S.FEL p]
    (evR : { x // x ∈ S.Pts_good } → (S.R →ₐ[K] K))
    (hevR_root : ∀ q, evR q (AdjoinRoot.root S.polyR) = q.1.2)
    (hevR_compat : ∀ q (z : S.AH), ((0 : ℤ) : WithTop ℤ) ≤
        (ιField S.h2L (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1) (S.embA z)).orderTop ∧
      (ιField S.h2L (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1) (S.embA z)).coeff 0 =
        algebraMap K S.L (evR q (AdjoinRoot.of S.polyR z)))
    {M : ℕ} {W : S.R} (hWM : W ∈ S.LC_DInf M)
    (N : S.FEL) (hN0 : N ≠ 0)
    (hN_eq : AdjoinRoot.of (asPoly p S.αL) N = ∏ j : ZMod p, asAut (p := p) S.αL j (S.emb W))
    (hN_reg : ∀ P ∉ S.SInf, ((0 : ℤ) : WithTop ℤ) ≤ (ιField S.h2L P N).orderTop)
    (QL : AffPt S.aL S.bL) (hQL_not : QL.1 ∉ S.SInf) :
    (((S.Pts_good.attach.filter fun q => evR q W = 0).filter
        fun q => shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1 = QL.1).card : ℤ) ≤
      (ιField S.h2L QL.1 N).order := by
  have _ := S.hcharL
  have hKL_zmod : ∀ r : ZMod p, algebraMap K S.L (algebraMap (ZMod p) K r) = algebraMap (ZMod p) S.L r :=
    fun r => (IsScalarTower.algebraMap_apply (ZMod p) K S.L r).symm
  let WL := S.emb W
  set Z_good : Finset { x // x ∈ S.Pts_good } := S.Pts_good.attach.filter fun q => evR q W = 0
  set F_Q := Z_good.filter fun q => shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1 = QL.1
  by_cases hF_empty : F_Q.card = 0
  · rw [hF_empty, Nat.cast_zero]
    have hN_ne : ιField S.h2L QL.1 N ≠ 0 := fun h => hN0 ((ιField S.h2L QL.1).injective (h.trans (map_zero _).symm))
    have hge := hN_reg QL.1 hQL_not
    rw [laurent_orderTop_eq_order hN_ne] at hge
    exact WithTop.coe_le_coe.mp hge
  · obtain ⟨q₁, hq₁_F⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hF_empty)
    have hq₁_Q : shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q₁.1.1 = QL.1 :=
      (Finset.mem_filter.mp hq₁_F).2
    have hq₁_t : (algebraMap K S.L q₁.1.2) ^ p - algebraMap K S.L q₁.1.2 = (ιField S.h2L QL.1 S.αL).coeff 0 := by
      have hcompat := (hevR_compat q₁ S.fAH).2
      rw [hq₁_Q, S.embA_fAH] at hcompat
      rw [hcompat, ← map_pow, ← map_sub]
      congr 1
      have hev_p := congrArg (evR q₁) S.rootR_pow_p
      rw [map_pow, map_add, hevR_root q₁] at hev_p
      linear_combination hev_p
    obtain ⟨ev, hev_of, hev_ge0, hev_c0⟩ := S.nonpole_lift hWM QL.1 hQL_not (algebraMap K S.L q₁.1.2) hq₁_t
    have hex_j : ∀ q : { x // x ∈ F_Q }, ∃ j : ZMod p,
        algebraMap (ZMod p) K j = q.1.1.2 - q₁.1.2 := fun ⟨q, hq⟩ => by
      have hq_Q : q.1.1 = q₁.1.1 :=
        shortWeierstrassPointMap_injective _ _ _ ((Finset.mem_filter.mp hq).2.trans hq₁_Q.symm)
      have hq_eq : q.1.2 ^ p - q.1.2 = q₁.1.2 ^ p - q₁.1.2 := by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp q.2).1).2.2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp q₁.2).1).2.2
        rw [hq_Q] at h1; exact h1.trans h2.symm
      have hfix : (q.1.2 - q₁.1.2) ^ p = q.1.2 - q₁.1.2 := by
        rw [sub_pow_char]; linear_combination hq_eq
      exact (frob_fix_iff_mem_zmod (q.1.2 - q₁.1.2)).mp hfix
    choose jOf hjOf using hex_j
    have hjOf_inj : Function.Injective jOf := fun u v huv => by
      have hQeq : u.1.1.1 = v.1.1.1 :=
        shortWeierstrassPointMap_injective _ _ _
          ((Finset.mem_filter.mp u.2).2.trans (Finset.mem_filter.mp v.2).2.symm)
      have hteq : u.1.1.2 = v.1.1.2 := by
        have h1 := hjOf u; have h2 := hjOf v; rw [huv] at h1
        linear_combination h1.symm.trans h2
      exact Subtype.ext (Subtype.ext (Prod.ext hQeq hteq))
    let J : Finset (ZMod p) := F_Q.attach.image jOf
    have hJ_card : J.card = F_Q.card := by
      rw [Finset.card_image_of_injective _ hjOf_inj, Finset.card_attach]
    have hJ_ge1 : ∀ j ∈ J, ((1 : ℤ) : WithTop ℤ) ≤ (ev (asAut (p := p) S.αL j WL)).orderTop := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨⟨q, hq⟩, _, rfl⟩
      have hc0_zero : (ev (asAut (p := p) S.αL (jOf ⟨q, hq⟩) WL)).coeff 0 = 0 := by
        rw [hev_c0]
        have hq_Q : shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1 = QL.1 :=
          (Finset.mem_filter.mp hq).2
        have ht_eq : algebraMap K S.L q₁.1.2 + ((jOf ⟨q, hq⟩).val : S.L) = algebraMap K S.L q.1.2 := by
          have hjL : ((jOf ⟨q, hq⟩).val : S.L) = algebraMap K S.L (algebraMap (ZMod p) K (jOf ⟨q, hq⟩)) := by
            rw [hKL_zmod, ← map_natCast (algebraMap (ZMod p) S.L), ZMod.natCast_zmod_val]
          rw [hjL, hjOf ⟨q, hq⟩, map_sub]; ring
        have hW_eval : algebraMap K S.L (evR q W) =
            ∑ r : Fin p, (ιField S.h2L QL.1 (asCoeff (p := p) S.αL WL r)).coeff 0 *
              (algebraMap K S.L q.1.2) ^ r.1 := by
          conv_lhs => rw [← S.coeffR_sum W]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_mul, map_pow, map_mul, map_pow, hevR_root q, S.emb_coeff W r]
          have hc := (hevR_compat q (S.coeffR W r)).2
          rw [hq_Q] at hc
          rw [hc]
        have hq_W0 : evR q W = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        rw [ht_eq, ← hW_eval, hq_W0, map_zero]
      refine orderTop_ge_of_coeff_zero_lt fun m hm => ?_
      by_cases hm0 : m = 0
      · subst hm0; exact hc0_zero
      · exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) (hev_ge0 _))
    have hprod_eq : ιField S.h2L QL.1 N = ∏ j : ZMod p, ev (asAut (p := p) S.αL j WL) := by
      rw [← hev_of N, hN_eq, map_prod]
    have hN_ne : ιField S.h2L QL.1 N ≠ 0 := fun h => hN0 ((ιField S.h2L QL.1).injective (h.trans (map_zero _).symm))
    let fOrd : ZMod p → WithTop ℤ := fun j => (ev (asAut (p := p) S.αL j WL)).orderTop
    have hprod_ord : ∀ s : Finset (ZMod p),
        (∏ j ∈ s, ev (asAut (p := p) S.αL j WL)).orderTop = ∑ j ∈ s, fOrd j := fun s => by
      induction s using Finset.induction with
      | empty => simp [HahnSeries.orderTop_one]
      | insert a t hat ih => rw [Finset.prod_insert hat, Finset.sum_insert hat, HahnSeries.orderTop_mul, ih]
    have hsum_ge : ((J.card : ℤ) : WithTop ℤ) ≤ ∑ j : ZMod p, fOrd j := by
      have h1 : ∑ j : ZMod p, fOrd j = ∑ j ∈ Finset.univ \ J, fOrd j + ∑ j ∈ J, fOrd j :=
        (Finset.sum_sdiff (Finset.subset_univ J)).symm
      rw [h1]
      have hJ_sum : ((J.card : ℤ) : WithTop ℤ) ≤ ∑ j ∈ J, fOrd j := by
        have hind : ∀ s : Finset (ZMod p), (∀ j ∈ s, ((1 : ℤ) : WithTop ℤ) ≤ fOrd j) →
            ((s.card : ℤ) : WithTop ℤ) ≤ ∑ j ∈ s, fOrd j := fun s hs => by
          induction s using Finset.induction with
          | empty => simp
          | insert a t hat ih =>
            rw [Finset.card_insert_of_notMem hat, Finset.sum_insert hat, Nat.cast_succ, add_comm, WithTop.coe_add]
            exact add_le_add (hs a (Finset.mem_insert_self a t))
              (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
        exact hind J hJ_ge1
      have hrest_sum : ((0 : ℤ) : WithTop ℤ) ≤ ∑ j ∈ Finset.univ \ J, fOrd j := by
        have hind : ∀ s : Finset (ZMod p), ((0 : ℤ) : WithTop ℤ) ≤ ∑ j ∈ s, fOrd j := fun s => by
          induction s using Finset.induction with
          | empty => simp
          | insert a t hat ih =>
            rw [Finset.sum_insert hat]
            have hadd := add_le_add (hev_ge0 a) ih
            rw [← WithTop.coe_add, zero_add] at hadd
            exact hadd
        exact hind _
      have hadd := add_le_add hrest_sum hJ_sum
      rw [← WithTop.coe_add, zero_add] at hadd
      exact hadd
    rw [← hprod_ord, ← hprod_eq, laurent_orderTop_eq_order hN_ne, hJ_card] at hsum_ge
    exact WithTop.coe_le_coe.mp hsum_ge

private lemma galois_norm_bezout (S : MPSetup a b R₀ ξ η c)
    {P₁ : (shortWeierstrass S.aL S.bL).toAffine.Point} (hP₁ : P₁ ∈ S.SInf)
    (evR : { x // x ∈ S.Pts_good } → (S.R →ₐ[K] K))
    (hevR_root : ∀ q, evR q (AdjoinRoot.root S.polyR) = q.1.2)
    (hevR_compat : ∀ q (z : S.AH), ((0 : ℤ) : WithTop ℤ) ≤
        (ιField S.h2L (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1) (S.embA z)).orderTop ∧
      (ιField S.h2L (shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1) (S.embA z)).coeff 0 =
        algebraMap K S.L (evR q (AdjoinRoot.of S.polyR z)))
    {M : ℕ} {W : S.R} (hWM : W ∈ S.LC_DInf M) (hW0 : W ≠ 0) :
    ((S.Pts_good.attach.image evR).filter fun P => P W = 0).card ≤ S.n * M := by
  have _ := S.hcharL
  have _ : CharP S.FEL p := charP_of_injective_algebraMap (algebraMap S.L S.FEL).injective p
  obtain ⟨N, hN_eq, hN0, hN_poles, hN_reg⟩ := S.galois_norm_poles_and_reg hP₁ hWM hW0
  let S_good := S.Pts_good.attach.image evR
  let Z_good : Finset { x // x ∈ S.Pts_good } := S.Pts_good.attach.filter fun q => evR q W = 0
  have hcard_Z : (S_good.filter fun P => P W = 0).card ≤ Z_good.card := by
    have hsub : S_good.filter (fun P => P W = 0) ⊆ Z_good.image evR := by
      intro P hP
      rcases Finset.mem_filter.mp hP with ⟨hPS, hPW⟩
      rcases Finset.mem_image.mp hPS with ⟨q, _, rfl⟩
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hPW⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  let Qs : Finset (AffPt S.aL S.bL) :=
    (Z_good.image fun q => q.1.1).attach.image fun Q =>
      ⟨shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK Q.1, by
        rcases Finset.mem_image.mp Q.2 with ⟨q, _, hEq⟩
        have hQ0 : Q.1 ≠ 0 := hEq ▸ (Finset.mem_filter.mp q.2).2.1
        exact fun h0 => hQ0 (shortWeierstrassPointMap_injective _ _ _ (h0.trans (map_zero _).symm))⟩
  have hQs_disj : ∀ QL ∈ Qs, QL.1 ∉ S.SInf := by
    intro QL hQL
    rcases Finset.mem_image.mp hQL with ⟨⟨Q, hQ_img⟩, _, hQL_eq⟩
    rcases Finset.mem_image.mp hQ_img with ⟨q, _, hQeq⟩
    have hLR0 : langPtK K Q + R₀ ≠ 0 := hQeq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp q.2).1).2.1
    rw [← congrArg Subtype.val hQL_eq]
    exact S.notMem_SInf_of_lang_ne_zero hLR0
  have hfiber_le : ∀ QL ∈ Qs,
      ((Z_good.filter fun q => shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1 = QL.1).card : ℤ) ≤
        (ιField S.h2L QL.1 N).order := fun QL hQL =>
    S.galois_norm_fiber_le evR hevR_root hevR_compat hWM N hN0 hN_eq hN_reg QL (hQs_disj QL hQL)
  have hZ_sum : (Z_good.card : ℤ) =
      ∑ QL ∈ Qs, ((Z_good.filter fun q => shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1 = QL.1).card : ℤ) := by
    have hbiU : Z_good = Qs.biUnion (fun QL =>
        Z_good.filter fun q => shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1 = QL.1) := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hq
        have hQ_img : q.1.1 ∈ Z_good.image (fun x => x.1.1) := Finset.mem_image.mpr ⟨q, hq, rfl⟩
        have hQ0 : q.1.1 ≠ 0 := (Finset.mem_filter.mp q.2).2.1
        have hQL_ne0 : shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1 ≠ 0 :=
          fun h0 => hQ0 (shortWeierstrassPointMap_injective _ _ _ (h0.trans (map_zero _).symm))
        refine ⟨⟨shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1, hQL_ne0⟩, ?_, hq, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨q.1.1, hQ_img⟩, Finset.mem_attach _ _, rfl⟩
      · rintro ⟨_, _, hq, _⟩; exact hq
    have hdisj : (Qs : Set (AffPt S.aL S.bL)).PairwiseDisjoint
        (fun QL => Z_good.filter fun q => shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1 = QL.1) := by
      intro QL₁ _ QL₂ _ hne
      exact Finset.disjoint_left.mpr fun q h1 h2 =>
        hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hcard_eq : Z_good.card =
        ∑ QL ∈ Qs, (Z_good.filter fun q => shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1 = QL.1).card := by
      conv_lhs => rw [hbiU]
      exact Finset.card_biUnion hdisj
    exact_mod_cast hcard_eq
  have hZ_le_z : (Z_good.card : ℤ) ≤ (S.n * M : ℤ) := by
    calc (Z_good.card : ℤ)
        = ∑ QL ∈ Qs, ((Z_good.filter fun q => shortWeierstrassPointMap (algebraMap K S.L) S.aK S.bK q.1.1 = QL.1).card : ℤ) := hZ_sum
      _ ≤ ∑ QL ∈ Qs, (ιField S.h2L QL.1 N).order := Finset.sum_le_sum hfiber_le
      _ ≤ (S.SInf.card : ℤ) * (M : ℤ) := (product_formula_le_zero S.h2L S.hΔL hN0 S.SInf (M : ℤ) hN_poles hN_reg).2 Qs hQs_disj
      _ = (S.n * M : ℤ) := by rw [S.hSInf_card]
  have hZ_le : Z_good.card ≤ S.n * M := by exact_mod_cast hZ_le_z
  exact hcard_Z.trans hZ_le

end Helpers

end MPSetup

-- Part 6: Pure-ℕ arithmetic helper + Main Theorem `multiPole_lang_artinSchreier_affine_le`!

private lemma multiPole_bombieri_dim_arith {p n mInf g Q : ℕ}
    (hn_pos : 1 ≤ n) (hg1 : 1 ≤ g)
    (hQ : 2 * n * (mInf * (p - 1) + p + 2 * g + 4) + 2 * (g + n) ^ 2 + 2 * n + 4 ≤ Q) :
    let m₁ : ℕ := (Q - 1) / n
    let m₂ : ℕ := (Q + 2 * g) / n + 1
    mInf * (p - 1) + p ≤ m₁ ∧
    mInf * (p - 1) + p ≤ m₂ ∧
    mInf * (p - 1) + p ≤ Q * m₁ + m₂ ∧
    n * (Q * m₁ + m₂) + 1 - g < (n * m₁ + 1 - g) * (n * m₂ + 1 - g) ∧
    ((((n - 1) * m₁ : ℕ) : ℤ)) - (-(m₁ : ℤ)) < (Q : ℤ) ∧
    n * (m₁ + Q * m₂) ≤ Q ^ 2 + (2 * g + n + 1) * Q := by
  intro m₁ m₂
  have hm1_ge : mInf * (p - 1) + p ≤ m₁ := by
    dsimp only [m₁]; rw [Nat.le_div_iff_mul_le hn_pos]
    have hmul : (mInf * (p - 1) + p) * n ≤ 2 * n * (mInf * (p - 1) + p + 2 * g + 4) := by
      rw [mul_comm]
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hm2_ge : mInf * (p - 1) + p ≤ m₂ := by
    dsimp only [m₂]
    have h1 : m₁ ≤ (Q + 2 * g) / n := Nat.div_le_div_right (by omega)
    omega
  have hm3_ge : mInf * (p - 1) + p ≤ Q * m₁ + m₂ := by
    have : 1 ≤ Q := by omega
    nlinarith
  have hnm1_le : n * m₁ ≤ Q - 1 := Nat.mul_div_le (Q - 1) n
  have hnm1_ge : Q ≤ n * m₁ + n := by
    have hmod := Nat.div_add_mod (Q - 1) n
    have hlt := Nat.mod_lt (Q - 1) hn_pos
    change n * m₁ + (Q - 1) % n = Q - 1 at hmod
    omega
  have hnm2_ge : Q + 2 * g + 1 ≤ n * m₂ := by
    dsimp only [m₂]; rw [mul_add, mul_one]
    have hmod := Nat.div_add_mod (Q + 2 * g) n
    have hlt := Nat.mod_lt (Q + 2 * g) hn_pos
    omega
  have hnm2_le : n * m₂ ≤ Q + 2 * g + n := by
    dsimp only [m₂]; rw [mul_add, mul_one]
    have := Nat.mul_div_le (Q + 2 * g) n; omega
  have hdim_lt : n * (Q * m₁ + m₂) + 1 - g < (n * m₁ + 1 - g) * (n * m₂ + 1 - g) := by
    have hgn : g + n ≤ (g + n) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (g + n)
    have h1_ge : g ≤ n * m₁ := by omega
    have h2_ge : g ≤ n * m₂ := by omega
    have h3_ge : g ≤ n * (Q * m₁ + m₂) := by
      have : n * m₂ ≤ n * (Q * m₁ + m₂) := Nat.mul_le_mul_left n (by omega)
      omega
    zify [show g ≤ n * m₁ + 1 by omega, show g ≤ n * m₂ + 1 by omega,
      show g ≤ n * (Q * m₁ + m₂) + 1 by omega]
    set A₁ : ℤ := (n : ℤ) * (m₁ : ℤ)
    set A₂ : ℤ := (n : ℤ) * (m₂ : ℤ)
    have hA1_ge : (Q : ℤ) - (n : ℤ) ≤ A₁ := by
      have h : (Q : ℤ) ≤ ((n * m₁ : ℕ) : ℤ) + (n : ℤ) := by exact_mod_cast hnm1_ge
      rw [Nat.cast_mul] at h; dsimp only [A₁]; linarith
    have hA2_ge : (Q : ℤ) + 2 * (g : ℤ) + 1 ≤ A₂ := by
      have h : ((Q + 2 * g + 1 : ℕ) : ℤ) ≤ ((n * m₂ : ℕ) : ℤ) := by exact_mod_cast hnm2_ge
      push_cast at h; dsimp only [A₂]; linarith
    have hA2_le : A₂ ≤ (Q : ℤ) + 2 * (g : ℤ) + (n : ℤ) := by
      have h : ((n * m₂ : ℕ) : ℤ) ≤ ((Q + 2 * g + n : ℕ) : ℤ) := by exact_mod_cast hnm2_le
      push_cast at h; dsimp only [A₂]; linarith
    have hQ_z : 2 * ((g : ℤ) + (n : ℤ)) ^ 2 + 2 * (n : ℤ) + 4 ≤ (Q : ℤ) := by
      have : 2 * (g + n) ^ 2 + 2 * n + 4 ≤ Q := by omega
      exact_mod_cast this
    have hmul_eq : (n : ℤ) * ((Q : ℤ) * (m₁ : ℤ) + (m₂ : ℤ)) = (Q : ℤ) * A₁ + A₂ := by
      dsimp only [A₁, A₂]; ring
    rw [hmul_eq]
    have hdiff : (A₁ + 1 - (g : ℤ)) * (A₂ + 1 - (g : ℤ)) - ((Q : ℤ) * A₁ + A₂ + 1 - (g : ℤ)) =
        A₁ * (A₂ - (Q : ℤ) + 1 - (g : ℤ)) - (g : ℤ) * A₂ + (g : ℤ) * ((g : ℤ) - 1) := by ring
    have hg_nn : (0 : ℤ) ≤ (g : ℤ) := by positivity
    have hA1_nn : (0 : ℤ) ≤ A₁ := by positivity
    have hgg1 : (0 : ℤ) ≤ (g : ℤ) * ((g : ℤ) - 1) := by nlinarith
    have hstep1 : A₁ * ((g : ℤ) + 2) ≤ A₁ * (A₂ - (Q : ℤ) + 1 - (g : ℤ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hA1_nn
    have hstep2 : ((Q : ℤ) - (n : ℤ)) * ((g : ℤ) + 2) ≤ A₁ * ((g : ℤ) + 2) :=
      mul_le_mul_of_nonneg_right hA1_ge (by linarith)
    have hstep3 : (g : ℤ) * A₂ ≤ (g : ℤ) * ((Q : ℤ) + 2 * (g : ℤ) + (n : ℤ)) :=
      mul_le_mul_of_nonneg_left hA2_le hg_nn
    nlinarith
  have hwidth : ((((n - 1) * m₁ : ℕ) : ℤ)) - (-(m₁ : ℤ)) < (Q : ℤ) := by
    have h1 : (((n - 1) * m₁ : ℕ) : ℤ) + (m₁ : ℤ) = ((n * m₁ : ℕ) : ℤ) := by
      have : (n - 1) * m₁ + m₁ = n * m₁ := by rw [← add_one_mul, Nat.sub_add_cancel hn_pos]
      exact_mod_cast this
    have h2 : ((n * m₁ : ℕ) : ℤ) < (Q : ℤ) := by exact_mod_cast (show n * m₁ < Q by omega)
    linarith
  have hDzero_le : n * (m₁ + Q * m₂) ≤ Q ^ 2 + (2 * g + n + 1) * Q := by
    have h1 : n * (m₁ + Q * m₂) = n * m₁ + Q * (n * m₂) := by ring
    rw [h1]
    have h2 : Q * (n * m₂) ≤ Q * (Q + 2 * g + n) := Nat.mul_le_mul_left Q hnm2_le
    have h3 : Q * (Q + 2 * g + n) + Q = Q ^ 2 + (2 * g + n + 1) * Q := by ring
    omega
  exact ⟨hm1_ge, hm2_ge, hm3_ge, hdim_lt, hwidth, hDzero_le⟩

private lemma algClosed_surj_pow {L : Type*} [Field L] [IsAlgClosed L] {q : ℕ} (hq : 2 ≤ q) (c₀ : L) :
    ∃ r : L, r ^ q = c₀ := by
  have hdeg : (X ^ q - C c₀ : L[X]).degree ≠ 0 := by
    have hlt : (C c₀ : L[X]).degree < (X ^ q : L[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact Polynomial.degree_C_le.trans_lt (Nat.cast_pos.mpr (by omega))
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ q - C c₀) hdeg
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr
  exact ⟨r, hr⟩

private lemma MPSetup.Pts_card_le
    {p k : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K p] [Algebra (ZMod p) K]
    {a b : ZMod p}
    {R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point}
    {ξ η : ZMod p} {c : K}
    (S : MPSetup a b R₀ ξ η c)
    (hcard : Fintype.card K = (p ^ k) ^ 2)
    (hQ : 2 * S.n * (S.mInf * (p - 1) + p + 2 * S.g + 4) +
        2 * (S.g + S.n) ^ 2 + 2 * S.n + 4 ≤ p ^ k) :
    S.Pts.card ≤ (p ^ k) ^ 2 + (2 * S.g + S.n + 2 * p + 1) * (p ^ k) := by
  have _ := S.hcharL
  have hQ_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
  have hSInf_ne : S.SInf.Nonempty := Finset.card_pos.mp (by rw [S.hSInf_card]; exact S.hn_pos)
  obtain ⟨P₁, hP₁⟩ := hSInf_ne
  obtain ⟨evR, hevR_inj, hevR_root, hevR_compat⟩ := S.exists_evalR_good
  have hS_good_card : (S.Pts_good.attach.image evR).card = S.Pts_good.card := by
    rw [Finset.card_image_of_injective _ hevR_inj, Finset.card_attach]
  have hg1 : 1 ≤ S.g := by dsimp only [MPSetup.g]; omega
  obtain ⟨hm1_ge, hm2_ge, hm3_ge, hdim_arith, hwidth, hDzero_le⟩ :=
    multiPole_bombieri_dim_arith (p := p) (n := S.n) (mInf := S.mInf) (g := S.g) (Q := p ^ k) S.hn_pos hg1 hQ
  set m₁ : ℕ := (p ^ k - 1) / S.n
  set m₂ : ℕ := (p ^ k + 2 * S.g) / S.n + 1
  have hfin1 := S.LC_finite_and_finrank hm1_ge
  have hfin2 := S.LC_finite_and_finrank hm2_ge
  have hfin3 := S.LC_finite_and_finrank hm3_ge
  have _ : Module.Finite K (S.LC_DInf m₁) := hfin1.1
  have _ : Module.Finite K (S.LC_DInf m₂) := hfin2.1
  have _ : Module.Finite K (S.LC_DInf (p ^ k * m₁ + m₂)) := hfin3.1
  have hdim_lt : Module.finrank K (S.LC_DInf (p ^ k * m₁ + m₂)) <
      Module.finrank K (S.LC_DInf m₁) * Module.finrank K (S.LC_DInf m₂) := by
    rw [hfin1.2, hfin2.2, hfin3.2]; exact hdim_arith
  have hQ2 : 2 ≤ p ^ k := le_trans (by decide : 2 ≤ 4) (le_trans (Nat.le_add_left 4 _) hQ)
  have hperfL : ∀ c₀ : S.L, ∃ r : S.L, r ^ (p ^ k) = c₀ := fun c₀ => algClosed_surj_pow hQ2 c₀
  have hB := multiPole_bombieri_point_bound (p := p) (k := k) (K := K) (L := S.L) (R := S.R) (R_L := S.RL)
    hcard hperfL S.emb S.emb_injective
    (asMultiPoleVal (p := p) (ιField S.h2L P₁) S.hmInf_pos S.hmInf_ndvd (S.hfP0_pole P₁ hP₁))
    (S.LC_DInf m₁) (S.LC_DInf m₂) (S.LC_DInf (p ^ k * m₁ + m₂)) (S.LC_DInf (m₁ + p ^ k * m₂))
    (fun x hx y hy => S.LC_mul (S.LC_pow hx (p ^ k)) hy)
    (fun x hx y hy => S.LC_mul hx (S.LC_pow hy (p ^ k)))
    hdim_lt (-(m₁ : ℤ)) (((S.n - 1) * m₁ : ℕ) : ℤ) hwidth
    (fun u hu => S.LI_L m₁ _ u hu)
    (fun x hx hx0 => S.LC_window hP₁ m₁ x hx hx0)
    (S.Pts_good.attach.image evR) (S.n * (m₁ + p ^ k * m₂))
    (fun W hW hW0 => S.galois_norm_bezout hP₁ evR hevR_root hevR_compat hW hW0)
  have hgood_le : S.Pts_good.card ≤ S.n * (m₁ + p ^ k * m₂) := hS_good_card ▸ hB.2
  have h2p_le : 2 * p ≤ 2 * p * p ^ k := Nat.le_mul_of_pos_right (2 * p) hQ_pos
  calc S.Pts.card ≤ S.Pts_good.card + 2 * p := S.Pts_bad_le
    _ ≤ ((p ^ k) ^ 2 + (2 * S.g + S.n + 1) * p ^ k) + 2 * p * p ^ k := add_le_add (hgood_le.trans hDzero_le) h2p_le
    _ = (p ^ k) ^ 2 + (2 * S.g + S.n + 2 * p + 1) * p ^ k := by ring

/-- `[BREAKTHROUGH]` **100% UNCONDITIONAL MULTI-POLE BOMBIERI–STEPANOV POINT UPPER BOUND FOR
THE FULL LANG–ARTIN–SCHREIER COVER `t^p - t = ξ x(L(Q) + R₀) + η y(L(Q) + R₀) + c`:**
Holds for EVERY smooth elliptic curve `E/𝔽_p` (`p ≥ 5`), EVERY `R₀ ∈ E(K)` (`K = 𝔽_{p^{2k}}`),
EVERY `(ξ, η) ≠ (0, 0)`, and EVERY `c ∈ K`, with NO `K`-rational pole assumption! -/
theorem multiPole_lang_artinSchreier_affine_le
    {p k : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K p] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = (p ^ k) ^ 2)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point)
    (ξ η : ZMod p) (hξη : ξ ≠ 0 ∨ η ≠ 0) (c : K)
    (hQ : 2 * (Fintype.card (shortWeierstrass a b).toAffine.Point) *
        ((if η ≠ 0 then 3 else 2) * (p - 1) + p +
          2 * (1 + Fintype.card (shortWeierstrass a b).toAffine.Point * ((if η ≠ 0 then 3 else 2) + 1) * ((p - 1) / 2)) + 4) +
        2 * (1 + Fintype.card (shortWeierstrass a b).toAffine.Point * ((if η ≠ 0 then 3 else 2) + 1) * ((p - 1) / 2) +
          Fintype.card (shortWeierstrass a b).toAffine.Point) ^ 2 +
        2 * Fintype.card (shortWeierstrass a b).toAffine.Point + 4 ≤ p ^ k) :
    let n : ℕ := Fintype.card (shortWeierstrass a b).toAffine.Point
    let mInf : ℕ := if η ≠ 0 then 3 else 2
    let g : ℕ := 1 + n * (mInf + 1) * ((p - 1) / 2)
    let Q : ℕ := p ^ k
    (Finset.univ.filter fun Qt :
        (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point × K =>
      langPtK K Qt.1 + R₀ ≠ 0 ∧
      Qt.2 ^ p - Qt.2 =
        algebraMap (ZMod p) K ξ * affPointX (langPtK K Qt.1 + R₀) +
        algebraMap (ZMod p) K η * affPointY (langPtK K Qt.1 + R₀) + c).card ≤
      Q ^ 2 + (2 * g + n + 2 * p + 1) * Q := by
  intro n mInf g Q
  have hcharL : CharP (AlgebraicClosure K) p := charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  have h2K : (2 : K) ≠ 0 := by
    intro h0; have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h2L : (2 : AlgebraicClosure K) ≠ 0 := by
    intro h0; have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (AlgebraicClosure K) p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have haL_eq : algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a) = algebraMap (ZMod p) (AlgebraicClosure K) a :=
    (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) a).symm
  have hbL_eq : algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b) = algebraMap (ZMod p) (AlgebraicClosure K) b :=
    (IsScalarTower.algebraMap_apply (ZMod p) K (AlgebraicClosure K) b).symm
  have hΔL : (shortWeierstrass (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
      (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))).Δ ≠ 0 := by
    have hmapΔ : (shortWeierstrass (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
        (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))).Δ =
        algebraMap (ZMod p) (AlgebraicClosure K) (shortWeierstrass a b).Δ := by
      simp only [shortWeierstrass_Δ, haL_eq, hbL_eq, map_neg, map_add, map_mul, map_pow, map_ofNat]
    rw [hmapΔ]; exact (map_ne_zero_iff _ (algebraMap (ZMod p) (AlgebraicClosure K)).injective).mpr hΔ
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨0⟩
  have hmInf_pos : 0 < mInf := by dsimp only [mInf]; split_ifs <;> omega
  have hmInf_ndvd : ¬ p ∣ mInf := by
    dsimp only [mInf]; split_ifs <;> (intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega)
  obtain ⟨fP0_c, SInf, QSigmaK, H, NP0, hSInf_card, hSInf_iff, hfP0_pole, hfP0_reg,
    hH_ne, hH_deg, hH_val, hNP0_FE, hNP0_deg, hNP0_van⟩ :=
    exists_multiPole_H_and_NP0 hp5 hΔ R₀ ξ η hξη c
  obtain ⟨S⟩ : Nonempty (MPSetup a b R₀ ξ η c) :=
    ⟨{ hp5, hΔ, h2K, h2L, hcharL, hΔL, hn_pos, hmInf_pos, hmInf_ndvd,
       fP0_c, SInf, QSigmaK, H, NP0, hSInf_card, hSInf_iff, hfP0_pole, hfP0_reg,
       hH_ne, hH_deg, hH_val, hNP0_FE, hNP0_deg, hNP0_van }⟩
  have hcard_eq : (Finset.univ.filter fun Qt :
      (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point × K =>
    langPtK K Qt.1 + R₀ ≠ 0 ∧
    Qt.2 ^ p - Qt.2 =
      algebraMap (ZMod p) K ξ * affPointX (langPtK K Qt.1 + R₀) +
      algebraMap (ZMod p) K η * affPointY (langPtK K Qt.1 + R₀) + c).card = S.Pts.card := by
    congr 1; ext Qt; simp only [MPSetup.Pts, Finset.mem_filter, Finset.mem_univ, true_and]
    have hAdd := congrArg (fun (d : DecidableEq K) =>
        @HAdd.hAdd _ _ _ (@instHAdd _ (@WeierstrassCurve.Affine.Point.instAdd K _
          (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine d))
          ((@langPtK p hp a b K _ d _) Qt.1) R₀)
      (Subsingleton.elim ‹DecidableEq K› (fun x y => Classical.propDecidable (x = y)))
    rw [hAdd]
  rw [hcard_eq]
  exact S.Pts_card_le hcard hQ

end ConcreteMultiPolePointBound


end Section6MultiPoleEngine

/-! ## Section 6D: 100% Unconditional Full `E1` Lang-Twisted Weil Bounds & Satoshi's Bitcoin `secp256k1` -/

section Section6DUnconditionalFullE1

open scoped Classical
open Polynomial

/-- Standard additive character `ZMod.stdAddChar` in explicit `Complex.exp (2 π i · / N)` form. -/
lemma stdAddChar_eq_complex_exp {N : ℕ} [NeZero N] (x : ZMod N) :
    (ZMod.stdAddChar x : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (N : ℂ)) := by
  have h := ZMod.stdAddChar_coe (N := N) (x.val : ℤ)
  simpa [ZMod.natCast_zmod_val] using h

/-- Every additive character on a finite `AddCommGroup` takes values on the unit circle `‖χ x‖ = 1`. -/
lemma norm_addChar_eq_one {A : Type*} [AddCommGroup A] [Fintype A]
    (χ : AddChar A ℂ) (x : A) : ‖χ x‖ = 1 := by
  have hN_pos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨0⟩
  have hpow : (χ x) ^ Fintype.card A = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hnorm : ‖χ x‖ ^ Fintype.card A = 1 := by rw [← norm_pow, hpow, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖χ x‖ ^ Fintype.card A < 1 ^ Fintype.card A :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) hN_pos.ne'
    rw [one_pow] at this; linarith
  · have : 1 ^ Fintype.card A < ‖χ x‖ ^ Fintype.card A :=
      pow_lt_pow_left₀ hgt zero_le_one hN_pos.ne'
    rw [one_pow] at this; linarith

/-- Exact `(n · p)`-fold Lang–Artin–Schreier double-counting identity linking the twist point counts
`N(P₀, j)` on `t^p - t = ξ x(L(Q) + R(P₀)) + η y(L(Q) + R(P₀)) - j·θ` to BOTH the total affine
point count `|E_aff(K)|` and the Lang-twisted character sum `langEllipticCharSum K m a b χ ξ η`! -/
private lemma langEllipticCharSum_twist_double_count
    {p m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ m)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (ξ η : ZMod p) :
    let W0 := (shortWeierstrass a b).toAffine
    let WK := (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine
    ∃ (R : W0.Point → WK.Point) (cOf : ZMod p → K),
      let N : W0.Point × ZMod p → ℕ := fun x =>
        (Finset.univ.filter fun Qt : WK.Point × K =>
          langPtK K Qt.1 + R x.1 ≠ 0 ∧
          Qt.2 ^ p - Qt.2 =
            algebraMap (ZMod p) K ξ * affPointX (langPtK K Qt.1 + R x.1) +
            algebraMap (ZMod p) K η * affPointY (langPtK K Qt.1 + R x.1) + cOf x.2).card
      (∑ x : W0.Point × ZMod p, (N x : ℝ)) =
        (Fintype.card (W0.Point × ZMod p) : ℝ) * (((Finset.univ : Finset WK.Point).erase 0).card : ℝ) ∧
      langEllipticCharSum K m a b χ ξ η =
        ((Fintype.card (W0.Point × ZMod p) : ℝ) : ℂ)⁻¹ *
          ∑ x : W0.Point × ZMod p, (N x : ℂ) * (χ x.1 * (ZMod.stdAddChar x.2 : ℂ)) := by
  intro W0 WK
  obtain ⟨_, _, R, _, _, _, hsumL⟩ := lang_exact_sequence_all_smooth_all_m hp5 hm hΔ K hcard
  obtain ⟨⟨θ, hθ⟩, hfibAS⟩ := additive_hilbert90_all_m (p := p) (m := m) hm hcard
  let cOf : ZMod p → K := fun j => -(algebraMap (ZMod p) K j * θ)
  let fK : WK.Point → K := fun P =>
    algebraMap (ZMod p) K ξ * affPointX P + algebraMap (ZMod p) K η * affPointY P
  let N : W0.Point × ZMod p → ℕ := fun x =>
    (Finset.univ.filter fun Qt : WK.Point × K =>
      langPtK K Qt.1 + R x.1 ≠ 0 ∧
      Qt.2 ^ p - Qt.2 = fK (langPtK K Qt.1 + R x.1) + cOf x.2).card
  have hN_fib : ∀ (P₀ : W0.Point) (j : ZMod p),
      N (P₀, j) = ∑ Q ∈ Finset.univ.filter (fun Q : WK.Point => langPtK K Q + R P₀ ≠ 0),
        if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then p else 0 := fun P₀ j => by
    have hfilt : (Finset.univ.filter fun Qt : WK.Point × K =>
          langPtK K Qt.1 + R P₀ ≠ 0 ∧
          Qt.2 ^ p - Qt.2 = fK (langPtK K Qt.1 + R P₀) + cOf j) =
        ((Finset.univ.filter fun Q : WK.Point => langPtK K Q + R P₀ ≠ 0).sigma
          (fun Q => Finset.univ.filter fun t : K =>
            t ^ p - t = fK (langPtK K Q + R P₀) + cOf j)).map
          ⟨fun q => (q.1, q.2), fun q₁ q₂ h => by cases q₁; cases q₂; cases h; rfl⟩ := by
      ext ⟨Q, t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
      exact ⟨fun h => ⟨⟨Q, t⟩, ⟨h.1, h.2⟩, rfl⟩,
        fun ⟨⟨Q', t'⟩, h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
    change (Finset.univ.filter _).card = _
    rw [hfilt, Finset.card_map, Finset.card_sigma]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [hfibAS (fK (langPtK K Q + R P₀) + cOf j)]
    have htr : fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀) + cOf j) =
        fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) - j := by
      dsimp only [cOf]
      rw [← sub_eq_add_neg, fieldFrobTrace_sub hm hcard, fieldFrobTrace_zmod_mul hm hcard, hθ, mul_one]
    have hiff : fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀) + cOf j) = 0 ↔
        j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) := by
      rw [htr, sub_eq_zero, eq_comm]
    by_cases h : j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀))
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  have hn_pos : 0 < Fintype.card W0.Point := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_prod : Fintype.card (W0.Point × ZMod p) = Fintype.card W0.Point * p := by
    rw [Fintype.card_prod, ZMod.card]
  have hcard_ne0 : ((Fintype.card (W0.Point × ZMod p) : ℝ) : ℂ) ≠ 0 := by
    rw [hcard_prod]
    exact_mod_cast (mul_ne_zero hn_pos.ne' hp.out.ne_zero)
  have hn_ne0 : ((Fintype.card W0.Point : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  refine ⟨R, cOf, ?_, ?_⟩
  -- Part 1: Total unweighted sum over `(P₀, j)` equals `n * p * |E_aff(K)|`
  · have hC : ∑ x : W0.Point × ZMod p, (N x : ℂ) =
        ((Fintype.card (W0.Point × ZMod p) : ℝ) : ℂ) * (((Finset.univ : Finset WK.Point).erase 0).card : ℂ) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ P₀ : W0.Point,
          ∑ j : ZMod p, (N (P₀, j) : ℂ) =
            (p : ℂ) * ∑ Q : WK.Point, if langPtK K Q + R P₀ ≠ 0 then (1 : ℂ) else 0 := fun P₀ => by
        simp_rw [hN_fib P₀, Nat.cast_sum]
        rw [Finset.sum_comm]
        have h1 : ∀ Q ∈ Finset.univ.filter (fun Q : WK.Point => langPtK K Q + R P₀ ≠ 0),
            ∑ j : ZMod p, ((if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then p else 0 : ℕ) : ℂ) =
              (p : ℂ) := fun Q _ => by
          have hite : ∀ j : ZMod p,
              ((if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then p else 0 : ℕ) : ℂ) =
              if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then (p : ℂ) else 0 := fun j => by
            split_ifs <;> simp
          simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [hinner, ← Finset.mul_sum]
      have hL1 := hsumL (fun P : WK.Point => if P ≠ 0 then (1 : ℂ) else 0) (fun _ => 1)
      have hL1' : ∑ P₀ : W0.Point, ∑ Q : WK.Point, (if langPtK K Q + R P₀ ≠ 0 then (1 : ℂ) else 0) =
          (Fintype.card W0.Point : ℂ) * (((Finset.univ : Finset WK.Point).erase 0).card : ℂ) := by
        have hmul := congrArg (((Fintype.card W0.Point : ℝ) : ℂ) * ·) hL1
        rw [mul_inv_cancel_left₀ hn_ne0] at hmul
        simp only [one_mul, mul_one] at hmul
        rw [← hmul]
        have herase : ∑ P : WK.Point, (if P ≠ 0 then (1 : ℂ) else 0) =
            (((Finset.univ : Finset WK.Point).erase 0).card : ℂ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext P; simp [Finset.mem_erase]
        rw [herase]; push_cast; rfl
      rw [hL1', hcard_prod]; push_cast; ring
    have hC' : ((∑ x : W0.Point × ZMod p, (N x : ℝ) : ℝ) : ℂ) =
        (((Fintype.card (W0.Point × ZMod p) : ℝ) * (((Finset.univ : Finset WK.Point).erase 0).card : ℝ) : ℝ) : ℂ) := by
      push_cast; exact hC
    exact Complex.ofReal_injective hC'
  -- Part 2: Weighted sum over `(P₀, j)` equals `n * p * langEllipticCharSum K m a b χ ξ η`
  · have hW : ∑ x : W0.Point × ZMod p, (N x : ℂ) * (χ x.1 * (ZMod.stdAddChar x.2 : ℂ)) =
        ((Fintype.card (W0.Point × ZMod p) : ℝ) : ℂ) * langEllipticCharSum K m a b χ ξ η := by
      rw [Fintype.sum_prod_type]
      let g : WK.Point → ℂ := fun P =>
        if P ≠ 0 then (ZMod.stdAddChar (fieldFrobTrace (p := p) m (fK P)) : ℂ) else 0
      have hinner : ∀ P₀ : W0.Point,
          ∑ j : ZMod p, (N (P₀, j) : ℂ) * (χ P₀ * (ZMod.stdAddChar j : ℂ)) =
            (p : ℂ) * (χ P₀ * ∑ Q : WK.Point, g (langPtK K Q + R P₀)) := fun P₀ => by
        have hpull : ∑ j : ZMod p, (N (P₀, j) : ℂ) * (χ P₀ * (ZMod.stdAddChar j : ℂ)) =
            χ P₀ * ∑ j : ZMod p, (N (P₀, j) : ℂ) * (ZMod.stdAddChar j : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hpull]
        have hsum_j : ∑ j : ZMod p, (N (P₀, j) : ℂ) * (ZMod.stdAddChar j : ℂ) =
            (p : ℂ) * ∑ Q : WK.Point, g (langPtK K Q + R P₀) := by
          simp_rw [hN_fib P₀, Nat.cast_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          have hterm : ∀ Q ∈ Finset.univ.filter (fun Q : WK.Point => langPtK K Q + R P₀ ≠ 0),
              ∑ j : ZMod p,
                ((if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then p else 0 : ℕ) : ℂ) *
                  (ZMod.stdAddChar j : ℂ) =
                (p : ℂ) * (ZMod.stdAddChar (fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀))) : ℂ) := fun Q _ => by
            have hite : ∀ j : ZMod p,
                ((if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then p else 0 : ℕ) : ℂ) *
                  (ZMod.stdAddChar j : ℂ) =
                if j = fieldFrobTrace (p := p) m (fK (langPtK K Q + R P₀)) then
                  (p : ℂ) * (ZMod.stdAddChar j : ℂ) else 0 := fun j => by
              split_ifs <;> simp
            simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          congr 1
          dsimp only [g]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        rw [hsum_j]; ring
      simp_rw [hinner, ← Finset.mul_sum]
      have hLg := hsumL g (fun P₀ => χ P₀)
      have hLg' : ∑ P₀ : W0.Point, χ P₀ * ∑ Q : WK.Point, g (langPtK K Q + R P₀) =
          (Fintype.card W0.Point : ℂ) * langEllipticCharSum K m a b χ ξ η := by
        have hmul := congrArg (((Fintype.card W0.Point : ℝ) : ℂ) * ·) hLg
        rw [mul_inv_cancel_left₀ hn_ne0] at hmul
        rw [← hmul]
        have hsum_eq : ∑ P : WK.Point, g P * χ (tracePtBase (a := a) (b := b) K m P) =
            langEllipticCharSum K m a b χ ξ η := by
          unfold langEllipticCharSum
          have hsplit : ∑ P : WK.Point, g P * χ (tracePtBase (a := a) (b := b) K m P) =
              g 0 * χ (tracePtBase (a := a) (b := b) K m 0) +
              ∑ P ∈ (Finset.univ : Finset WK.Point).erase 0,
                g P * χ (tracePtBase (a := a) (b := b) K m P) :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
          rw [hsplit]
          have hg0 : g 0 = 0 := by dsimp only [g]; simp
          rw [hg0, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun P hP => ?_
          have hP0 : P ≠ 0 := (Finset.mem_erase.mp hP).1
          dsimp only [g, fK]; rw [ite_eq_left hP0, mul_comm]
        rw [hsum_eq]; push_cast; rfl
      rw [hLg', hcard_prod]; push_cast; ring
    rw [hW, inv_mul_cancel_left₀ hcard_ne0]

/-- `[BREAKTHROUGH]` **100% UNCONDITIONAL STAGE 2 (FENCE 2) FOR THE FULL `E1` LANG-TWISTED FAMILY:**
Discharges ALL FIVE twist obligations of `bombieri_stepanov_langSheaf_master_assembly` at `d₀ = 2`
for EVERY prime `p ≥ 5`, EVERY smooth elliptic curve `E/𝔽_p`, EVERY group character
`χ : AddChar E(𝔽_p) ℂ` (ALL nontrivial Lang twists `α ≠ 0` AND `α = 0`!), and EVERY `(ξ, η) ≠ (0, 0)`! -/
theorem langEllipticSumSeq_fence2_twists
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ η : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ)
    (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    let n : ℕ := Fintype.card (shortWeierstrass a b).toAffine.Point
    let mInf : ℕ := if η ≠ 0 then 3 else 2
    let g : ℕ := 1 + n * (mInf + 1) * ((p - 1) / 2)
    let C : ℝ := ((2 * g + n + 2 * p + 1 : ℕ) : ℝ)
    let k₀ : ℕ := 2 * n * (mInf * (p - 1) + p + 2 * g + 4) + 2 * (g + n) ^ 2 + 2 * n + 6
    ∀ k ≥ k₀,
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
        (N : ι → ℝ) (ψ : ι → ℂ),
        (∀ x, N x ≤ (Real.sqrt (p : ℝ)) ^ (2 * (2 * k)) + C * (Real.sqrt (p : ℝ)) ^ (2 * k)) ∧
        (Fintype.card ι : ℝ) * ((Real.sqrt (p : ℝ)) ^ (2 * (2 * k)) -
            3 * (Real.sqrt (p : ℝ)) ^ (2 * k)) ≤ ∑ x : ι, N x ∧
        (∀ x, ‖ψ x‖ = 1) ∧
        (∑ x : ι, ψ x) = 0 ∧
        langEllipticSumSeq a b χ ξ η (2 * k) =
          ((Fintype.card ι : ℝ) : ℂ)⁻¹ * ∑ x : ι, (N x : ℂ) * ψ x := by
  intro n mInf g C k₀ k hk
  have hk0_ge6 : 6 ≤ k₀ := by dsimp only [k₀]; omega
  have hk1 : 1 ≤ k := by omega
  have h2k_ne1 : 2 * k ≠ 1 := by omega
  have h2k_pos : 1 ≤ 2 * k := by omega
  have hQ_ge_k : k ≤ p ^ k :=
    le_trans (Nat.lt_two_pow_self (n := k)).le (Nat.pow_le_pow_left (by omega : 2 ≤ p) k)
  have hQ_ge_k0 : k₀ ≤ p ^ k := le_trans hk hQ_ge_k
  have hQ_thresh : 2 * n * (mInf * (p - 1) + p + 2 * g + 4) + 2 * (g + n) ^ 2 + 2 * n + 4 ≤ p ^ k := by
    dsimp only [k₀] at hQ_ge_k0; omega
  have hQ6 : 6 ≤ p ^ k := le_trans hk0_ge6 hQ_ge_k0
  let K := GaloisField p (2 * k)
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ (2 * k) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (2 * k) (by omega)
  have hcard2 : Fintype.card K = (p ^ k) ^ 2 := by rw [hcard, ← pow_mul, mul_comm]
  have hseq : langEllipticSumSeq a b χ ξ η (2 * k) = langEllipticCharSum K (2 * k) a b χ ξ η := by
    unfold langEllipticSumSeq
    rw [ite_eq_right h2k_ne1, ite_eq_left h2k_pos]
  obtain ⟨R, cOf, hsum_N, hS_eq⟩ := langEllipticCharSum_twist_double_count hp5 h2k_pos hcard hΔ χ ξ η
  let W0 := (shortWeierstrass a b).toAffine
  let WK := (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine
  let N_nat : W0.Point × ZMod p → ℕ := fun x =>
    (Finset.univ.filter fun Qt : WK.Point × K =>
      langPtK K Qt.1 + R x.1 ≠ 0 ∧
      Qt.2 ^ p - Qt.2 =
        algebraMap (ZMod p) K ξ * affPointX (langPtK K Qt.1 + R x.1) +
        algebraMap (ZMod p) K η * affPointY (langPtK K Qt.1 + R x.1) + cOf x.2).card
  let ψ : W0.Point × ZMod p → ℂ := fun x => χ x.1 * (ZMod.stdAddChar x.2 : ℂ)
  have hsqrt_pow : (Real.sqrt (p : ℝ)) ^ (2 * k) = ((p ^ k : ℕ) : ℝ) := by
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg p), Nat.cast_pow]
  have hsqrt_pow2 : (Real.sqrt (p : ℝ)) ^ (2 * (2 * k)) = (((p ^ k) ^ 2 : ℕ) : ℝ) := by
    rw [mul_comm 2 (2 * k), pow_mul, hsqrt_pow, ← Nat.cast_pow]
  have hΔK : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).Δ ≠ 0 := by
    have hmapΔ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).Δ =
        algebraMap (ZMod p) K (shortWeierstrass a b).Δ := by
      simp only [shortWeierstrass_Δ, map_neg, map_add, map_mul, map_pow, map_ofNat]
    rw [hmapΔ]; exact (map_ne_zero_iff _ (algebraMap (ZMod p) K).injective).mpr hΔ
  have haff_eq : ((Finset.univ : Finset WK.Point).erase 0).card =
      (Finset.univ.filter fun xy : K × K =>
        xy.2 ^ 2 = xy.1 ^ 3 + algebraMap (ZMod p) K a * xy.1 + algebraMap (ZMod p) K b).card := by
    have h1 : ((Finset.univ : Finset WK.Point).erase 0).card + 1 = Fintype.card WK.Point := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
      exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨0⟩)
    have h2 : Fintype.card WK.Point =
        Fintype.card { xy : K × K // WK.Nonsingular xy.1 xy.2 } + 1 := by
      rw [Fintype.card_congr (affPointEquivOption WK), Fintype.card_option]
    have h3 : Fintype.card { xy : K × K // WK.Nonsingular xy.1 xy.2 } =
        (Finset.univ.filter fun xy : K × K =>
          xy.2 ^ 2 = xy.1 ^ 3 + algebraMap (ZMod p) K a * xy.1 + algebraMap (ZMod p) K b).card := by
      rw [Fintype.card_subtype]; congr 1; ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (shortWeierstrass_equation_iff _ _ x y).mp h.1,
        fun h => (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔK).mp
          ((shortWeierstrass_equation_iff _ _ x y).mpr h)⟩
    omega
  refine ⟨W0.Point × ZMod p, inferInstance, inferInstance, ⟨(0, 0)⟩, fun x => (N_nat x : ℝ), ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hup := multiPole_lang_artinSchreier_affine_le hp5 hcard2 hΔ (R x.1) ξ η hξη (cOf x.2) hQ_thresh
    have hup_r : (N_nat x : ℝ) ≤ (((p ^ k) ^ 2 + (2 * g + n + 2 * p + 1) * p ^ k : ℕ) : ℝ) :=
      Nat.cast_le.mpr hup
    rw [hsqrt_pow2, hsqrt_pow]; dsimp only [C]; push_cast at hup_r ⊢; linarith
  · rw [hsum_N, haff_eq, hsqrt_pow2, hsqrt_pow]
    have hlo := EllipticCoordRing.bombieri_elliptic_affine_lower (F := K) hp5 hk1 hcard2 hQ6
      (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)
    exact mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)
  · intro x
    dsimp only [ψ]
    rw [norm_mul, norm_addChar_eq_one χ x.1, norm_addChar_eq_one (ZMod.stdAddChar (N := p)) x.2, mul_one]
  · dsimp only [ψ]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ P₀ : W0.Point,
        ∑ j : ZMod p, χ P₀ * (ZMod.stdAddChar j : ℂ) = 0 := fun P₀ => by
      rw [← Finset.mul_sum]
      have h0 : ∑ j : ZMod p, (ZMod.stdAddChar j : ℂ) = 0 := by
        have hmul := sum_stdAddChar_mul (N := p) (1 : ZMod p)
        simpa [one_ne_zero] using hmul
      rw [h0, mul_zero]
    exact Finset.sum_eq_zero fun P₀ _ => h1 P₀
  · rw [hseq, hS_eq]
    simp only [N_nat, ψ, Complex.ofReal_natCast]
    rfl

/-- `[BREAKTHROUGH]` **100% UNCONDITIONAL FULL `E1` SHARP WEIL BOUND (`η ≠ 0`, EVERY `χ` — ALL `α ≠ 0` AND `α = 0`!):**
For EVERY prime `p ≥ 5`, EVERY smooth elliptic curve `E : y² = x³ + a x + b` over `𝔽_p` (`Δ ≠ 0`),
EVERY group character `χ : AddChar E(𝔽_p) ℂ`, and EVERY `(ξ, η) ∈ 𝔽_p²` with `η ≠ 0`:
1. `∀ m ≥ 1, ‖S_m(χ, ξ, η)‖ ≤ 4 · p^{m/2}`, and
2. `‖∑_{P ∈ E_aff(𝔽_p)} χ(P) · ψ_p(ξ x(P) + η y(P))‖ ≤ 4 √p`! -/
theorem elliptic_lang_expSum_sharp_weil_eta_ne_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ η : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (hη : η ≠ 0) :
    (∀ m ≥ 1, ‖langEllipticSumSeq a b χ ξ η m‖ ≤ 4 * (Real.sqrt (p : ℝ)) ^ m) ∧
    ‖∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0,
        χ P * (ZMod.stdAddChar (ξ * affPointX P + η * affPointY P) : ℂ)‖ ≤
      4 * Real.sqrt (p : ℝ) := by
  obtain ⟨R, hR_card, hL_trace⟩ := exists_lang_Lpoly_roots_of_eta_ne_zero (ξ := ξ) hp5 hΔ χ hη
  have htwists := langEllipticSumSeq_fence2_twists (ξ := ξ) hp5 hΔ χ (Or.inr hη)
  let n : ℕ := Fintype.card (shortWeierstrass a b).toAffine.Point
  let mInf : ℕ := if η ≠ 0 then 3 else 2
  let g : ℕ := 1 + n * (mInf + 1) * ((p - 1) / 2)
  let C : ℝ := ((2 * g + n + 2 * p + 1 : ℕ) : ℝ)
  let k₀ : ℕ := 2 * n * (mInf * (p - 1) + p + 2 * g + 4) + 2 * (g + n) ^ 2 + 2 * n + 6
  have hmaster := bombieri_stepanov_langSheaf_master_assembly (p := p) (D := 4) (d₀ := 2) (k₀ := k₀)
    hp.out.pos (by decide) (langEllipticSumSeq a b χ ξ η) R hR_card hL_trace C 3 htwists
  refine ⟨?_, ?_⟩
  · simpa using hmaster.2.1
  · have h1 := hmaster.2.2
    have hS1 : langEllipticSumSeq a b χ ξ η 1 =
        ∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0,
          χ P * (ZMod.stdAddChar (ξ * affPointX P + η * affPointY P) : ℂ) := by
      unfold langEllipticSumSeq
      rw [ite_eq_left rfl, langEllipticCharSum_one]
    rw [hS1] at h1
    simpa using h1

/-- `[BREAKTHROUGH]` **100% UNCONDITIONAL FULL `E1` SHARP WEIL BOUND (`η = 0, ξ ≠ 0`, EVERY `χ` — ALL `α ≠ 0` AND `α = 0`!):**
For EVERY prime `p ≥ 5`, EVERY smooth elliptic curve `E : y² = x³ + a x + b` over `𝔽_p` (`Δ ≠ 0`),
EVERY group character `χ : AddChar E(𝔽_p) ℂ`, and EVERY `ξ ∈ 𝔽_p \ {0}`:
1. `∀ m ≥ 1, ‖S_m(χ, ξ, 0)‖ ≤ 3 · p^{m/2}`, and
2. `‖∑_{P ∈ E_aff(𝔽_p)} χ(P) · ψ_p(ξ x(P))‖ ≤ 3 √p`! -/
theorem elliptic_lang_expSum_sharp_weil_eta_eq_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (hξ : ξ ≠ 0) :
    (∀ m ≥ 1, ‖langEllipticSumSeq a b χ ξ 0 m‖ ≤ 3 * (Real.sqrt (p : ℝ)) ^ m) ∧
    ‖∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0,
        χ P * (ZMod.stdAddChar (ξ * affPointX P) : ℂ)‖ ≤
      3 * Real.sqrt (p : ℝ) := by
  obtain ⟨R, hR_card, hL_trace⟩ := exists_lang_Lpoly_roots_of_eta_eq_zero hp5 hΔ χ hξ
  have htwists := langEllipticSumSeq_fence2_twists (ξ := ξ) (η := 0) hp5 hΔ χ (Or.inl hξ)
  let n : ℕ := Fintype.card (shortWeierstrass a b).toAffine.Point
  let mInf : ℕ := if (0 : ZMod p) ≠ 0 then 3 else 2
  let g : ℕ := 1 + n * (mInf + 1) * ((p - 1) / 2)
  let C : ℝ := ((2 * g + n + 2 * p + 1 : ℕ) : ℝ)
  let k₀ : ℕ := 2 * n * (mInf * (p - 1) + p + 2 * g + 4) + 2 * (g + n) ^ 2 + 2 * n + 6
  have hmaster := bombieri_stepanov_langSheaf_master_assembly (p := p) (D := 3) (d₀ := 2) (k₀ := k₀)
    hp.out.pos (by decide) (langEllipticSumSeq a b χ ξ 0) R hR_card hL_trace C 3 htwists
  refine ⟨?_, ?_⟩
  · simpa using hmaster.2.1
  · have h1 := hmaster.2.2
    have hS1 : langEllipticSumSeq a b χ ξ 0 1 =
        ∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0,
          χ P * (ZMod.stdAddChar (ξ * affPointX P) : ℂ) := by
      unfold langEllipticSumSeq
      rw [ite_eq_left rfl, langEllipticCharSum_one]
      refine Finset.sum_congr rfl fun P _ => by simp
    rw [hS1] at h1
    simpa using h1

/-- `[BREAKTHROUGH]` **100% UNCONDITIONAL PURE LANG CHARACTER IDENTITY (`ξ = η = 0, χ ≠ 1`):**
For EVERY prime `p ≥ 5`, EVERY smooth elliptic curve `E/𝔽_p`, and EVERY nontrivial character `χ ≠ 1`:
1. `∀ m ≥ 1, S_m(χ, 0, 0) = -1`, and
2. `∑_{P ∈ E_aff(𝔽_p)} χ(P) = -1`! -/
theorem elliptic_lang_expSum_zero_zero_eq_neg_one
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (hχ : χ ≠ 1) :
    (∀ m ≥ 1, langEllipticSumSeq a b χ 0 0 m = -1) ∧
    (∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0, χ P) = -1 := by
  have hall := langEllipticSumSeq_eq_neg_one_of_nontriv hp5 hΔ χ hχ
  refine ⟨hall, ?_⟩
  have h1 := hall 1 le_rfl
  unfold langEllipticSumSeq at h1
  rw [ite_eq_left rfl, langEllipticCharSum_one] at h1
  have hrew : (∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0,
      χ P * (ZMod.stdAddChar ((0 : ZMod p) * affPointX P + 0 * affPointY P) : ℂ)) =
      ∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0, χ P := by
    refine Finset.sum_congr rfl fun P _ => by simp
  rwa [hrew] at h1

/-- General cofactor-1 additive group isomorphism `ZMod n ≃+ E(𝔽_p)`:
for ANY smooth short Weierstrass curve over `ZMod p` (`p ≥ 5` prime) and generator `G` of prime
order `n` satisfying the Hasse margin `p + 1 + 2 √p < 2 n` (`p + 1 ≤ 2 n` and `4 p < (2 n - (p + 1))²`),
the map `k ↦ k.val • G` is an `AddEquiv : ZMod n ≃+ (shortWeierstrass a b).toAffine.Point`! -/
lemma shortWeierstrass_cofactor_one_addEquiv
    {p n : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2) :
    ∃ e : ZMod n ≃+ (shortWeierstrass a b).toAffine.Point,
      (∀ k : ZMod n, e k = k.val • G) ∧
      Fintype.card (shortWeierstrass a b).toAffine.Point = n := by
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
  let W := (shortWeierstrass a b).toAffine
  have hcard_z : (Fintype.card W.Point : ℤ) =
      (p : ℤ) + 1 + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ) := by
    have hcard_opt : Fintype.card W.Point = 1 + Fintype.card { xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2 } := by
      rw [Fintype.card_congr (affPointEquivOption W), Fintype.card_option, add_comm]
    have hns_iff : ∀ x y : ZMod p, W.Nonsingular x y ↔ y ^ 2 = x ^ 3 + a * x + b := fun x y => by
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, shortWeierstrass_equation_iff]
    have hsub_card : Fintype.card { xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2 } =
        ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).card := by
      rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun xy : ZMod p × ZMod p => W.Nonsingular xy.1 xy.2) =
          (Finset.univ.sigma (fun x : ZMod p => Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b)).map
            ⟨fun q => (q.1, q.2), fun q₁ q₂ h => by cases q₁; cases q₂; cases h; rfl⟩ := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma, hns_iff]
        exact ⟨fun h => ⟨⟨x, y⟩, h, rfl⟩, fun ⟨⟨x', y'⟩, h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
      rw [hfilt, Finset.card_map, Finset.card_sigma]
    rw [hcard_opt, hsub_card]; push_cast
    have hsum : ∑ x : ZMod p, ((Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).card : ℤ) =
        (p : ℤ) + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ) := by
      calc _ = ∑ x : ZMod p, (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ)) :=
            Finset.sum_congr rfl fun x _ => card_sq_eq_one_add_quadraticChar h2 _
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card]; simp
    linarith
  obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := cubic_monic_deg3_not_isSquare a b
  have hweil := norm_sum_quadraticChar_eval_le (p := p) (by omega : 3 ≤ p) hf_mon hf_nsq
  rw [hf_deg] at hweil
  have heval : ∀ x : ZMod p, (X ^ 3 + C a * X + C b).eval x = x ^ 3 + a * x + b := fun x => by simp
  simp_rw [heval] at hweil
  have hhasse : (Fintype.card W.Point : ℝ) ≤ (p : ℝ) + 1 + 2 * Real.sqrt (p : ℝ) := by
    have hnorm : |∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ)| ≤
        2 * Real.sqrt (p : ℝ) := by
      have h1 : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)‖ =
          |∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ)| := by
        rw [show (∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) =
            ((∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ) : ℝ) : ℂ) by
              push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
      rw [← h1]; simpa using hweil
    have hcast : ((Fintype.card W.Point : ℤ) : ℝ) =
        (((p : ℤ) + 1 + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ) : ℤ) : ℝ) :=
      congrArg Int.cast hcard_z
    push_cast at hcast; linarith [(abs_le.mp hnorm).2]
  have hord : addOrderOf G = n := by
    have hdvd : addOrderOf G ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hnG
    rcases hn.out.eq_one_or_self_of_dvd _ hdvd with h1 | hself
    · exfalso
      have : 1 • G = 0 := by rw [← h1]; exact addOrderOf_nsmul_eq_zero (x := G)
      exact hG_ne (by simpa using this)
    · exact hself
  have hdvd_card : n ∣ Fintype.card W.Point := by rw [← hord]; exact addOrderOf_dvd_card (x := G)
  rcases hdvd_card with ⟨h, hcard_nh⟩
  have hlt2n : Fintype.card W.Point < 2 * n := by
    have h2sqrt_lt : 2 * Real.sqrt (p : ℝ) < 2 * (n : ℝ) - ((p : ℝ) + 1) := by
      have hdiff_nn : 0 ≤ 2 * (n : ℝ) - ((p : ℝ) + 1) := by
        have : ((p + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_le.mpr hle
        push_cast at this; linarith
      have hsq_r : (2 * Real.sqrt (p : ℝ)) ^ 2 < (2 * (n : ℝ) - ((p : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hcast : ((4 * p : ℕ) : ℝ) < (((2 * n - (p + 1)) ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr hsq
        rw [Nat.cast_pow, Nat.cast_sub hle] at hcast; push_cast at hcast ⊢; linarith
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
    exact Nat.cast_lt.mp (by push_cast; linarith : (Fintype.card W.Point : ℝ) < ((2 * n : ℕ) : ℝ))
  have hh1 : h = 1 := by
    have hpos : 0 < Fintype.card W.Point := Fintype.card_pos_iff.mpr ⟨0⟩
    have hh_pos : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with rfl | hp'
      · rw [mul_zero] at hcard_nh; omega
      · exact hp'
    by_contra hne
    have hh2 : 2 ≤ h := by omega
    have hge : 2 * n ≤ n * h := by nlinarith
    omega
  have hcard_n : Fintype.card W.Point = n := by rw [hcard_nh, hh1, mul_one]
  have hmod_nsmul : ∀ m : ℕ, (m % n) • G = m • G := fun m => by
    have hdm := Nat.div_add_mod m n
    conv_rhs => rw [← hdm, add_nsmul, mul_nsmul, hnG, nsmul_zero, zero_add]
  let φ : ZMod n →+ W.Point :=
    { toFun := fun k => k.val • G
      map_zero' := by simp
      map_add' := fun k₁ k₂ => by rw [ZMod.val_add, hmod_nsmul, add_nsmul] }
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h => by
    have hdiff : φ (k₁ - k₂) = 0 := by rw [map_sub, h, sub_self]
    have hdvd : n ∣ (k₁ - k₂).val := by
      have h0 : addOrderOf G ∣ (k₁ - k₂).val := addOrderOf_dvd_of_nsmul_eq_zero hdiff
      rwa [hord] at h0
    have hlt : (k₁ - k₂).val < n := ZMod.val_lt _
    have hv0 : (k₁ - k₂).val = 0 := by
      rcases Nat.eq_zero_or_pos (k₁ - k₂).val with h0 | hpos
      · exact h0
      · exfalso; have := Nat.le_of_dvd hpos hdvd; omega
    have hsub0 : k₁ - k₂ = 0 := by rw [← ZMod.natCast_zmod_val (k₁ - k₂), hv0, Nat.cast_zero]
    exact sub_eq_zero.mp hsub0
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [ZMod.card, hcard_n]⟩
  exact ⟨AddEquiv.ofBijective φ hφ_bij, fun k => rfl, hcard_n⟩

/-- `[BREAKTHROUGH]` **100% UNCONDITIONAL FULL `E1` SHARP WEIL BOUND FOR COFACTOR-1 PRIME-ORDER
ELLIPTIC CURVES SATISFYING THE EXPLICIT HASSE MARGINS `p + 1 ≤ 2 n` AND `4 p < (2 n - (p + 1))²`
(EVERY `α ∈ ℤ/nℤ`, INCLUDING ALL NONTRIVIAL MULTIPLICATIVE/LANG TWISTS `α ≠ 0`!):** -/
theorem cofactor_one_full_E1_sharp_weil
    {p n : ℕ} [Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (α : ZMod n) (ξ η : ZMod p) (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G) + η * affPointY (k.val • G)).val : ℂ) / (p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p : ℝ) else 3 * Real.sqrt (p : ℝ) := by
  have : NeZero n := ⟨hn.out.ne_zero⟩
  obtain ⟨e, he_val, _⟩ := shortWeierstrass_cofactor_one_addEquiv hp5 a b hΔ G hG_ne hnG hle hsq
  let χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ :=
    (ZMod.stdAddChar (N := n)).compAddMonoidHom ((AddMonoidHom.mulLeft α).comp e.symm.toAddMonoidHom)
  have hχ_eval : ∀ k : ZMod n, χ (e k) = (ZMod.stdAddChar (α * k) : ℂ) := fun k => by
    simp [χ]
  have hsum_eq :
      (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((ξ * affPointX (k.val • G) + η * affPointY (k.val • G)).val : ℂ) / (p : ℂ))) =
        ∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0,
          χ P * (ZMod.stdAddChar (ξ * affPointX P + η * affPointY P) : ℂ) := by
    simp_rw [← stdAddChar_eq_complex_exp]
    refine Finset.sum_bij (fun k _ => e k) ?_ ?_ ?_ ?_
    · intro k hk
      refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hk).1 (e.injective (h0.trans (map_zero e).symm)),
        Finset.mem_univ _⟩
    · intro k₁ _ k₂ _ h; exact e.injective h
    · intro P hP
      refine ⟨e.symm P, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, e.apply_symm_apply P⟩
      intro h0
      exact (Finset.mem_erase.mp hP).1 (by rw [← e.apply_symm_apply P, h0, map_zero])
    · intro k _; rw [hχ_eval k, he_val k]
  rw [hsum_eq]
  by_cases hη : η ≠ 0
  · rw [ite_eq_left hη]
    exact (elliptic_lang_expSum_sharp_weil_eta_ne_zero hp5 hΔ χ hη).2
  · rw [ite_eq_right hη]
    push Not at hη; subst hη
    have hξ : ξ ≠ 0 := hξη.resolve_right (not_not.mpr rfl)
    have hrew : (∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0,
        χ P * (ZMod.stdAddChar (ξ * affPointX P + 0 * affPointY P) : ℂ)) =
        ∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0,
          χ P * (ZMod.stdAddChar (ξ * affPointX P) : ℂ) :=
      Finset.sum_congr rfl fun P _ => by simp
    rw [hrew]
    exact (elliptic_lang_expSum_sharp_weil_eta_eq_zero hp5 hΔ χ hξ).2

/-- Pure Lang character identity (`ξ = η = 0, α ≠ 0`) on cofactor-1 prime-order curves: exact `= -1`. -/
theorem cofactor_one_zero_additive_nontriv_eq_neg_one
    {p n : ℕ} [Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    {α : ZMod n} (hα : α ≠ 0) :
    (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ))) = -1 := by
  have : NeZero n := ⟨hn.out.ne_zero⟩
  obtain ⟨e, _, _⟩ := shortWeierstrass_cofactor_one_addEquiv hp5 a b hΔ G hG_ne hnG hle hsq
  let χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ :=
    (ZMod.stdAddChar (N := n)).compAddMonoidHom ((AddMonoidHom.mulLeft α).comp e.symm.toAddMonoidHom)
  have hχ_ne : χ ≠ 1 := by
    intro h1
    have h := congrArg (fun f : AddChar _ ℂ => f (e 1)) h1
    simp only [χ, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, one_apply] at h
    change (ZMod.stdAddChar (N := n)) (α * 1) = 1 at h
    rw [mul_one, ← (ZMod.stdAddChar (N := n)).map_zero_eq_one] at h
    exact hα (ZMod.injective_stdAddChar h)
  have hsum_eq :
      (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ))) =
        ∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0, χ P := by
    simp_rw [← stdAddChar_eq_complex_exp]
    refine Finset.sum_bij (fun k _ => e k) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hk).1 (e.injective (h0.trans (map_zero e).symm)),
        Finset.mem_univ _⟩
    · intro k₁ _ k₂ _ h; exact e.injective h
    · intro P hP
      refine ⟨e.symm P, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, e.apply_symm_apply P⟩
      intro h0; exact (Finset.mem_erase.mp hP).1 (by rw [← e.apply_symm_apply P, h0, map_zero])
    · intro k _; simp [χ]
  rw [hsum_eq]
  exact (elliptic_lang_expSum_zero_zero_eq_neg_one hp5 hΔ χ hχ_ne).2

/-- `[BREAKTHROUGH]` **100% UNCONDITIONAL FULL `E1` SHARP WEIL BOUND FOR NIST-TYPE `a = -3`
COFACTOR-1 CURVES SATISFYING THE EXPLICIT HASSE MARGINS `p + 1 ≤ 2 n` AND `4 p < (2 n - (p + 1))²`
(EVERY `α ∈ ℤ/nℤ`, ALL `(ξ, η) ≠ (0, 0)`):** -/
theorem nist_type_a_neg3_full_E1_sharp_weil
    {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (hp5 : 5 ≤ p)
    (b : ZMod p) (hΔ : (shortWeierstrass (-3 : ZMod p) b).Δ ≠ 0)
    (G : (shortWeierstrass (-3 : ZMod p) b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (α : ZMod n) (ξ η : ZMod p) (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G) + η * affPointY (k.val • G)).val : ℂ) / (p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p : ℝ) else 3 * Real.sqrt (p : ℝ) :=
  cofactor_one_full_E1_sharp_weil hp5 (-3) b hΔ G hG_ne hnG hle hsq α ξ η hξη

/-- `[BREAKTHROUGH]` **100% UNCONDITIONAL FULL `E1` SHARP WEIL BOUND ON SATOSHI'S BITCOIN CURVE
`secp256k1` (`η ≠ 0`, EVERY `α ∈ ℤ/nℤ` INCLUDING ALL `α ≠ 0`!):**
ZERO `HasLangSheafEllipticBound`, ZERO étale cohomology, ZERO external hypotheses! -/
theorem secp256k1_full_E1_sharp_weil_eta_ne_zero
    (α : ZMod Secp256k1.n) {ξ η : ZMod Secp256k1.p} (hη : η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod Secp256k1.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (Secp256k1.n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • Secp256k1.G) + η * affPointY (k.val • Secp256k1.G)).val : ℂ) /
          (Secp256k1.p : ℂ))‖ ≤
      4 * Real.sqrt (Secp256k1.p : ℝ) := by
  have h := cofactor_one_full_E1_sharp_weil (by norm_num [Secp256k1.p]) (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    (by norm_num [Secp256k1.p, Secp256k1.n]) (by norm_num [Secp256k1.p, Secp256k1.n])
    α ξ η (Or.inr hη)
  rwa [ite_eq_left hη] at h

/-- `[BREAKTHROUGH]` **100% UNCONDITIONAL FULL `E1` SHARP WEIL BOUND ON SATOSHI'S BITCOIN CURVE
`secp256k1` (`η = 0, ξ ≠ 0`, EVERY `α ∈ ℤ/nℤ` INCLUDING ALL `α ≠ 0`!):** -/
theorem secp256k1_full_E1_sharp_weil_eta_eq_zero
    (α : ZMod Secp256k1.n) {ξ : ZMod Secp256k1.p} (hξ : ξ ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod Secp256k1.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (Secp256k1.n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • Secp256k1.G)).val : ℂ) / (Secp256k1.p : ℂ))‖ ≤
      3 * Real.sqrt (Secp256k1.p : ℝ) := by
  have h := cofactor_one_full_E1_sharp_weil (by norm_num [Secp256k1.p]) (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    (by norm_num [Secp256k1.p, Secp256k1.n]) (by norm_num [Secp256k1.p, Secp256k1.n])
    α ξ 0 (Or.inl hξ)
  rw [ite_eq_right (not_not.mpr rfl)] at h
  simp_rw [zero_mul, add_zero] at h
  exact h

/-- `[BREAKTHROUGH]` **UNIFIED 100% UNCONDITIONAL FULL `E1` SHARP WEIL BOUND ON BITCOIN'S
`secp256k1` FOR EVERY `(α, ξ, η)` WITH `(ξ, η) ≠ (0, 0)` (ALL `α ∈ ℤ/nℤ`, LITERAL `Complex.exp`!):** -/
theorem secp256k1_full_E1_sharp_weil
    (α : ZMod Secp256k1.n) {ξ η : ZMod Secp256k1.p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod Secp256k1.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (Secp256k1.n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • Secp256k1.G) + η * affPointY (k.val • Secp256k1.G)).val : ℂ) /
          (Secp256k1.p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (Secp256k1.p : ℝ) else 3 * Real.sqrt (Secp256k1.p : ℝ) :=
  cofactor_one_full_E1_sharp_weil (by norm_num [Secp256k1.p]) (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    (by norm_num [Secp256k1.p, Secp256k1.n]) (by norm_num [Secp256k1.p, Secp256k1.n])
    α ξ η hξη

/-- Pure Lang twist (`ξ = η = 0, α ≠ 0`) on Bitcoin's `secp256k1`: exact `= -1`. -/
theorem secp256k1_pure_lang_eq_neg_one
    {α : ZMod Secp256k1.n} (hα : α ≠ 0) :
    (∑ k ∈ (Finset.univ : Finset (ZMod Secp256k1.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (Secp256k1.n : ℂ))) = -1 :=
  cofactor_one_zero_additive_nontriv_eq_neg_one (by norm_num [Secp256k1.p]) (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    (by norm_num [Secp256k1.p, Secp256k1.n]) (by norm_num [Secp256k1.p, Secp256k1.n]) hα

end Section6DUnconditionalFullE1

/-! ## Section 7: `#print axioms` Audit -/

section Section7AxiomAudit

-- Stage 1: Unconditional Fence 1 & All-m Exact Lang Sequence (ALL characters χ)
#print axioms langDivCharSum_eq_zero_of_eta_ne_zero
#print axioms langDivCharSum_eq_zero_of_eta_eq_zero
#print axioms langDivCharSum_one_of_zero_zero
#print axioms langDivCharSum_eq_zero_of_zero_zero
#print axioms langDivCharSum_newton_rec
#print axioms exists_lang_Lpoly_roots_of_eta_ne_zero
#print axioms exists_lang_Lpoly_roots_of_eta_eq_zero
#print axioms langEllipticSumSeq_eq_neg_one_of_nontriv
#print axioms lang_exact_sequence_all_smooth_all_m

-- Stage 2: Multi-Pole Bombieri–Stepanov Engine & Concrete Lang–Artin–Schreier Cover
#print axioms multiPole_bombieri_point_bound
#print axioms lang_laurent_orders
#print axioms add_const_laurent_orders
#print axioms artinSchreier_rr_dim_sum
#print axioms product_formula_elliptic
#print axioms product_formula_le_zero
#print axioms exists_langRatFn_spec
#print axioms exists_multiPole_H_and_NP0
#print axioms multiPole_lang_artinSchreier_affine_le
#print axioms langEllipticSumSeq_fence2_twists

-- Headline Unconditional Full E1 Weil Bounds (ALL smooth curves, Cofactor-1, NIST a = -3, Bitcoin secp256k1)
#print axioms bombieri_stepanov_langSheaf_master_assembly
#print axioms elliptic_lang_expSum_sharp_weil_eta_ne_zero
#print axioms elliptic_lang_expSum_sharp_weil_eta_eq_zero
#print axioms elliptic_lang_expSum_zero_zero_eq_neg_one
#print axioms shortWeierstrass_cofactor_one_addEquiv
#print axioms cofactor_one_full_E1_sharp_weil
#print axioms cofactor_one_zero_additive_nontriv_eq_neg_one
#print axioms nist_type_a_neg3_full_E1_sharp_weil
#print axioms secp256k1_full_E1_sharp_weil_eta_ne_zero
#print axioms secp256k1_full_E1_sharp_weil_eta_eq_zero
#print axioms secp256k1_full_E1_sharp_weil
#print axioms secp256k1_pure_lang_eq_neg_one

end Section7AxiomAudit

end RhoFloor.Frontier.Track21
