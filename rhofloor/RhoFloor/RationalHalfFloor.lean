module

public import RhoFloor.RationalFloor
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Full Lange–Winterhof Rational-Function & Division-Circuit Floor (`50%` & Sub-Exponential Accuracy)

This module unifies the two halves of `RhoFloor.RationalFloor` — full rational functions
`P(X, Y) / Q(X, Y)` + field-division arithmetic circuits (`RatArithCircuit`), and the
Lange–Winterhof arbitrary-subset (`Ω(M² / n)`) shift argument — to prove **unconditional,
non-generic exponential degree and depth lower bounds on Bitcoin's `secp256k1` even for
arithmetic circuits WITH division (`/`) gates at `50%` accuracy and arbitrarily tiny subsets
`M ≥ 2`**, with **zero `sorry`s**:

1. **Function Field `K := AdjoinRoot (Y² - (X³ + 7))` over `RatFunc (ZMod p)`:**
   Using `curve_norm_ne_zero` (the odd-vs-even degree obstruction `3 + 2 deg N ≠ 2 deg M`), we
   prove `fIrred := T² - (X³ + 7)` is irreducible over `RatFunc (ZMod p)` (`fIrred_irreducible`),
   forming the elliptic function field `K = 𝔽_p(E)` with generic point `P_gen = (X_K, Y_K)` on
   `E_K := affCurve.baseChange K`. For any shift `R_K = liftPt (r • G)`, we prove the
   **Generic-Point Transcendence Lemma** (`generic_shift_transcendental`): every translate
   `P_m = P_gen + m • R_K` is affine with `X`-coordinate transcendental over `𝔽_p`, guaranteeing
   `Q(P_m) ≠ 0` and `x_m ≠ ptX r` for all `m : ℕ`.

2. **Rational Shift-Obstruction Non-Vanishing (`rat_shift_obstruction_ne_zero`) & Exact
   `(X - x_R)^(3D)` Pole-Cancellation Factorization:**
   Clearing denominators `(X - x_R)^(3D)` (`D = max P.totalDegree Q.totalDegree`) in
   `P(P + R) * Q(P) - (P(P) + r * Q(P)) * Q(P + R)` yields a curve element `Φ = (Φ₀, Φ₁)` that is
   non-zero (otherwise telescoping `f(m + 1) = f(m) + r` around the order-`n` cycle `P_n = P_0`
   forces `n * r ≡ 0 (mod p)`, contradicting non-anomalousness `(n : ZMod p) ≠ 0`).
   Moreover, `Φ` vanishes to order `≥ 3D` at `+R`, allowing us to factor `(X - x_R)^(3D)` out of
   its norm `N_Φ` (`deg ≤ 9D`) using `(7 / p) = -1` (`x_R ≠ 0`), leaving a non-zero polynomial of
   degree `≤ 6D`!

3. **Headline Unconditional Theorems on Bitcoin's `secp256k1`:**
   * **General arbitrary subset (`secp256k1_lange_winterhof_rat_bound`):** For ANY
     `P, Q ∈ 𝔽_p[X, Y]` and ANY subset `S ⊆ {1, ..., n - 1}` of size `M ≥ 2` on which `P / Q`
     matches `secp256k1` ECDLP:
     `M * (M - 1) ≤ 2 * (n - 1) * (12 * max P.totalDegree Q.totalDegree + 2)`.
   * **`50%`-Accurate (`secp256k1_half_rat_degree_gt_2pow249`,
     `secp256k1_half_rat_arith_depth_ge_250`):** Matching even **half** of Bitcoin's keys
     (`2 * |S| ≥ n - 1`) forces **`max P.totalDegree Q.totalDegree > 2 ^ 249`** and every
     `RatArithCircuit` **with division `/` gates** to have **`depth ≥ 250`**!
   * **`1 / 2^64`-Accurate (`secp256k1_tiny_rat_degree_gt_2pow123`,
     `secp256k1_tiny_rat_arith_depth`):** Even matching only a **`1 / 2^64`** fraction of keys
     still forces **`maxDeg > 2 ^ 123`** and **`depth ≥ 124`**!
   * **Exact (`secp256k1_exact_rat_degree_gt_2pow251`,
     `secp256k1_exact_rat_arith_depth_ge_252`):** Upgrades exact division-circuit lower bounds to
     **`maxDeg > 2 ^ 251`** and **`depth ≥ 252`**!
-/

@[expose] public section

namespace RhoFloor.RationalHalfFloor

open RhoFloor.Secp256k1
open RhoFloor.AlgebraicFloor
open RhoFloor.RationalFloor
open scoped Polynomial

/-! ## 1. Function Field `K = 𝔽_p(E)` and the Generic-Point Transcendence Engine -/

/-- The rational function field `F := 𝔽_p(X)`. -/
abbrev F : Type := RatFunc (ZMod p)

/-- The quadratic curve polynomial `T² - (X³ + 7) ∈ F[T]` over `F = 𝔽_p(X)`. -/
noncomputable def fIrred : F[X] :=
  Polynomial.X ^ 2 - Polynomial.C (algebraMap (ZMod p)[X] F hP)

private theorem fIrred_monic : fIrred.Monic := by
  unfold fIrred
  exact Polynomial.monic_X_pow_sub_C (R := F) _ (by decide)

private theorem fIrred_natDegree : fIrred.natDegree = 2 := by
  unfold fIrred
  exact Polynomial.natDegree_X_pow_sub_C (R := F) _

/-- **Irreducibility of `T² - (X³ + 7)` over `𝔽_p(X)`:**
Any root `u = M / N ∈ 𝔽_p(X)` would satisfy `M² - (X³ + 7) N² = 0` in `𝔽_p[X]`, contradicting
`curve_norm_ne_zero` (odd-vs-even degree obstruction `3 + 2 deg N ≠ 2 deg M`). -/
theorem fIrred_irreducible : Irreducible fIrred := by
  have hdeg : fIrred.natDegree = 2 := fIrred_natDegree
  have hne : fIrred ≠ 0 := fIrred_monic.ne_zero
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · by_cases ha : a.natDegree = 0
    · left
      have ha_ne : a ≠ 0 := fun h0 => hne (by rw [hab, h0, zero_mul])
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc
        apply ha_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc, map_zero]))
    · by_cases hb : b.natDegree = 0
      · right
        have hb_ne : b ≠ 0 := fun h0 => hne (by rw [hab, h0, mul_zero])
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro hc
          apply hb_ne
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb, hc, map_zero]))
      · exfalso
        have ha_ne : a ≠ 0 := fun h0 => hne (by rw [hab, h0, zero_mul])
        have hb_ne : b ≠ 0 := fun h0 => hne (by rw [hab, h0, mul_zero])
        have hsum : a.natDegree + b.natDegree = 2 := by
          rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hdeg]
        have ha1 : a.natDegree = 1 := by omega
        obtain ⟨u, hu⟩ := Polynomial.exists_root_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree ha_ne, ha1]; rfl)
        have hroot : fIrred.eval u = 0 := by
          rw [hab, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hu, zero_mul]
        simp only [fIrred, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hroot
        have hnum_div : algebraMap (ZMod p)[X] F u.num / algebraMap (ZMod p)[X] F u.denom = u :=
          RatFunc.num_div_denom u
        have hden_ne : u.denom ≠ 0 := RatFunc.denom_ne_zero u
        have hdenF_ne : algebraMap (ZMod p)[X] F u.denom ≠ 0 :=
          RatFunc.algebraMap_ne_zero hden_ne
        rw [← hnum_div] at hroot
        have heqF : algebraMap (ZMod p)[X] F (u.num ^ 2 - hP * u.denom ^ 2) = 0 := by
          rw [map_sub, map_pow, map_mul, map_pow, ← hroot]
          field_simp [hdenF_ne]
          ring
        have heqP : u.num ^ 2 - hP * u.denom ^ 2 = 0 :=
          RatFunc.algebraMap_injective (K := ZMod p) (heqF.trans (map_zero _).symm)
        exact curve_norm_ne_zero (Or.inr hden_ne) heqP

instance instFactFIrred : Fact (Irreducible fIrred) := ⟨fIrred_irreducible⟩

/-- The elliptic function field `K := 𝔽_p(E) = AdjoinRoot (T² - (X³ + 7))`. -/
abbrev K : Type := AdjoinRoot fIrred

/-- Canonical field embedding `ι : 𝔽_p →+* K`. -/
noncomputable abbrev ι : ZMod p →+* K := algebraMap (ZMod p) K

/-- Generic `X`-coordinate in `K`. -/
noncomputable def X_K : K := AdjoinRoot.of fIrred RatFunc.X

/-- Generic `Y`-coordinate in `K`. -/
noncomputable def Y_K : K := AdjoinRoot.root fIrred

private theorem algebraMap_hP_F :
    algebraMap (ZMod p)[X] F hP = RatFunc.X ^ 3 + 7 := by
  simp only [hP, map_add, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [map_ofNat]

private theorem Y_K_sq : Y_K ^ 2 = X_K ^ 3 + 7 := by
  have h0 : Polynomial.eval₂ (AdjoinRoot.of fIrred) Y_K
      (Polynomial.X ^ 2 - Polynomial.C (algebraMap (ZMod p)[X] F hP)) = 0 :=
    AdjoinRoot.eval₂_root fIrred
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    sub_eq_zero] at h0
  rw [algebraMap_hP_F, map_add, map_pow, map_ofNat] at h0
  exact h0

/-- `X_K` is transcendental over `𝔽_p = ZMod p`. -/
theorem X_K_not_isAlgebraic : ¬ IsAlgebraic (ZMod p) X_K := by
  rintro ⟨q, hq_ne, hq_eval⟩
  have haeval_F : Polynomial.aeval RatFunc.X q = algebraMap (ZMod p)[X] F q := by
    have hhom : Polynomial.aeval (R := ZMod p) RatFunc.X =
        IsScalarTower.toAlgHom (ZMod p) (ZMod p)[X] F := by
      apply Polynomial.algHom_ext
      simp [RatFunc.algebraMap_X]
    exact congrArg (fun φ => φ q) hhom
  have haeval_K : Polynomial.aeval X_K q = algebraMap F K (Polynomial.aeval RatFunc.X q) := by
    have hX : X_K = algebraMap F K RatFunc.X := rfl
    rw [hX, Polynomial.aeval_algebraMap_apply]
  rw [haeval_K, haeval_F] at hq_eval
  have hF0 : algebraMap (ZMod p)[X] F q = 0 :=
    (RingHom.injective (algebraMap F K)) (hq_eval.trans (map_zero _).symm)
  exact hq_ne (RatFunc.algebraMap_injective (K := ZMod p) (hF0.trans (map_zero _).symm))

/-- Base-changed elliptic curve `E_K := affCurve.baseChange K`. -/
noncomputable abbrev E_K : WeierstrassCurve.Affine K := affCurve.baseChange K

private theorem E_K_a₁ : E_K.a₁ = 0 := by
  change ι affCurve.a₁ = 0; change ι 0 = 0; exact map_zero ι
private theorem E_K_a₂ : E_K.a₂ = 0 := by
  change ι affCurve.a₂ = 0; change ι 0 = 0; exact map_zero ι
private theorem E_K_a₃ : E_K.a₃ = 0 := by
  change ι affCurve.a₃ = 0; change ι 0 = 0; exact map_zero ι
private theorem E_K_a₄ : E_K.a₄ = 0 := by
  change ι affCurve.a₄ = 0; change ι 0 = 0; exact map_zero ι
private theorem E_K_a₆ : E_K.a₆ = 7 := by
  change ι affCurve.a₆ = 7; change ι 7 = 7; exact map_ofNat ι 7

private theorem E_K_negY (x y : K) : E_K.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY, E_K_a₁, E_K_a₃]
  ring

private theorem E_K_equation_iff (x y : K) :
    E_K.Equation x y ↔ y ^ 2 = x ^ 3 + 7 := by
  rw [WeierstrassCurve.Affine.equation_iff, E_K_a₁, E_K_a₂, E_K_a₃, E_K_a₄, E_K_a₆]
  simp

private theorem E_K_Δ_ne_zero : E_K.Δ ≠ 0 := by
  have hmap : E_K.Δ = ι affCurve.Δ := WeierstrassCurve.map_Δ affCurve ι
  rw [hmap]
  intro h0
  exact curve_Δ_ne_zero (ι.injective (h0.trans (map_zero ι).symm))

theorem P_gen_nonsingular : E_K.Nonsingular X_K Y_K :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero E_K_Δ_ne_zero).mp
    ((E_K_equation_iff X_K Y_K).mpr Y_K_sq)

/-- The generic point `P_gen = (X_K, Y_K) ∈ E_K(K)`. -/
noncomputable def P_gen : E_K.Point := .some X_K Y_K P_gen_nonsingular

/-- Group homomorphism lifting `secp256k1` points from `𝔽_p` to `E_K(K)`. -/
noncomputable def liftPt : affCurve.Point →+ E_K.Point :=
  WeierstrassCurve.Affine.Point.baseChange (W' := affCurve) (ZMod p) K

private theorem liftPt_some {x y : ZMod p} (h : affCurve.Nonsingular x y) :
    liftPt (.some x y h) =
      .some (ι x) (ι y) ((affCurve.baseChange_nonsingular (A := ZMod p) (B := K)
        (f := Algebra.ofId (ZMod p) K) (RingHom.injective ι) x y).mpr h) :=
  rfl

private theorem isAlgebraic_div {a b : K}
    (ha : IsAlgebraic (ZMod p) a) (hb : IsAlgebraic (ZMod p) b) :
    IsAlgebraic (ZMod p) (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.inv

private theorem isAlgebraic_of_sq {x y : K}
    (hx : IsAlgebraic (ZMod p) x) (hcurve : y ^ 2 = x ^ 3 + 7) :
    IsAlgebraic (ZMod p) y := by
  have hsq : IsAlgebraic (ZMod p) (y ^ 2) := by
    rw [hcurve]
    exact (hx.pow 3).add (isAlgebraic_natCast 7)
  rcases hsq with ⟨q, hq_ne, hq_eval⟩
  refine ⟨q.comp (Polynomial.X ^ 2), ?_, ?_⟩
  · intro h0
    by_cases hdeg : q.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.C_comp] at h0
      exact hq_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0])
    · have hcomp_deg := Polynomial.natDegree_comp (p := q) (q := (Polynomial.X ^ 2 : (ZMod p)[X]))
      rw [h0, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow] at hcomp_deg
      omega
  · rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    exact hq_eval

/-- A point on `E_K` is algebraic over `𝔽_p` if it is `0` or both coordinates are algebraic. -/
private def IsAlgPt : E_K.Point → Prop
  | 0 => True
  | .some x y _ => IsAlgebraic (ZMod p) x ∧ IsAlgebraic (ZMod p) y

private theorem isAlgPt_liftPt (Q : affCurve.Point) : IsAlgPt (liftPt Q) := by
  cases Q with
  | zero => trivial
  | some x y h =>
    rw [liftPt_some h]
    exact ⟨isAlgebraic_algebraMap x, isAlgebraic_algebraMap y⟩

private theorem isAlgPt_neg {P : E_K.Point} (hP : IsAlgPt P) : IsAlgPt (-P) := by
  cases P with
  | zero => trivial
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    refine ⟨hP.1, ?_⟩
    rw [E_K_negY]
    exact hP.2.neg

private theorem isAlgPt_add {P₁ P₂ : E_K.Point} (h₁ : IsAlgPt P₁) (h₂ : IsAlgPt P₂) :
    IsAlgPt (P₁ + P₂) := by
  cases P₁ with
  | zero =>
    rw [show (WeierstrassCurve.Affine.Point.zero : E_K.Point) = 0 from rfl, zero_add]
    exact h₂
  | some x₁ y₁ hn₁ =>
    cases P₂ with
    | zero =>
      rw [show (WeierstrassCurve.Affine.Point.zero : E_K.Point) = 0 from rfl, add_zero]
      exact h₁
    | some x₂ y₂ hn₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = E_K.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]; trivial
      · rw [WeierstrassCurve.Affine.Point.add_some hxy]
        have hslope : IsAlgebraic (ZMod p) (E_K.slope x₁ x₂ y₁ y₂) := by
          unfold WeierstrassCurve.Affine.slope
          split_ifs
          · exact isAlgebraic_zero
          · rw [E_K_a₁, E_K_a₂, E_K_a₄, E_K_negY]
            exact isAlgebraic_div
              ((((isAlgebraic_natCast 3).mul (h₁.1.pow 2)).add
                (((isAlgebraic_natCast 2).mul isAlgebraic_zero).mul h₁.1)).add
                isAlgebraic_zero |>.sub (isAlgebraic_zero.mul h₁.2))
              (h₁.2.sub h₁.2.neg)
          · exact isAlgebraic_div (h₁.2.sub h₂.2) (h₁.1.sub h₂.1)
        have haddX : IsAlgebraic (ZMod p) (E_K.addX x₁ x₂ (E_K.slope x₁ x₂ y₁ y₂)) := by
          rw [WeierstrassCurve.Affine.addX, E_K_a₁, E_K_a₂]
          exact (((hslope.pow 2).add (isAlgebraic_zero.mul hslope)).sub isAlgebraic_zero).sub
            h₁.1 |>.sub h₂.1
        have haddY : IsAlgebraic (ZMod p) (E_K.addY x₁ x₂ y₁ (E_K.slope x₁ x₂ y₁ y₂)) := by
          rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, E_K_negY]
          exact ((hslope.mul (haddX.sub h₁.1)).add h₁.2).neg
        exact ⟨haddX, haddY⟩

/-- **Generic-Point Transcendence Lemma:**
For any `r : ℕ` and any `m : ℕ`, the shifted generic point `P_gen + m • liftPt (r • G)` in `E_K(K)`
is affine (`≠ 0`) AND its `X`-coordinate is transcendental over `𝔽_p = ZMod p`. -/
theorem generic_shift_transcendental (r m : ℕ) :
    ∃ (x y : K) (hns : E_K.Nonsingular x y),
      P_gen + m • liftPt (r • G) = .some x y hns ∧ ¬ IsAlgebraic (ZMod p) x := by
  set R_K : E_K.Point := liftPt (r • G)
  have hshift_alg : IsAlgPt (-(m • R_K)) := by
    apply isAlgPt_neg
    have hEq : m • R_K = liftPt (m • (r • G)) := (map_nsmul liftPt m (r • G)).symm
    rw [hEq]
    exact isAlgPt_liftPt _
  have hgen_not_alg : ¬ IsAlgPt P_gen := fun h => X_K_not_isAlgebraic h.1
  have hPm_not_alg : ¬ IsAlgPt (P_gen + m • R_K) := by
    intro hPm
    apply hgen_not_alg
    have hrec : P_gen = (P_gen + m • R_K) + -(m • R_K) := (add_neg_cancel_right _ _).symm
    rw [hrec]
    exact isAlgPt_add hPm hshift_alg
  cases hPm : P_gen + m • R_K with
  | zero =>
    exfalso
    exact hPm_not_alg (by rw [hPm]; trivial)
  | some x y hns =>
    refine ⟨x, y, hns, rfl, fun hx => ?_⟩
    apply hPm_not_alg
    rw [hPm]
    exact ⟨hx, isAlgebraic_of_sq hx ((E_K_equation_iff x y).mp hns.1)⟩

private theorem transcendental_eval₂_ne_zero {x : K} (hx : ¬ IsAlgebraic (ZMod p) x)
    {q : (ZMod p)[X]} (hq : q ≠ 0) : q.eval₂ ι x ≠ 0 := by
  intro h0
  exact hx ⟨q, hq, by simpa [Polynomial.aeval_def] using h0⟩

private theorem transcendental_ne_algebraMap {x : K} (hx : ¬ IsAlgebraic (ZMod p) x) (c : ZMod p) :
    x ≠ ι c := by
  intro heq
  have hlin_ne : (Polynomial.X - Polynomial.C c : (ZMod p)[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero c
  have hval := transcendental_eval₂_ne_zero hx hlin_ne
  simp [heq] at hval

private theorem transcendental_curveElem_ne_zero {x y : K} (hx : ¬ IsAlgebraic (ZMod p) x)
    (hcurve : y ^ 2 = x ^ 3 + 7) {a b : (ZMod p)[X]} (hne : a ≠ 0 ∨ b ≠ 0) :
    a.eval₂ ι x + y * b.eval₂ ι x ≠ 0 := by
  have hnorm_ne : a ^ 2 - hP * b ^ 2 ≠ 0 := curve_norm_ne_zero hne
  have hval_ne : (a ^ 2 - hP * b ^ 2).eval₂ ι x ≠ 0 :=
    transcendental_eval₂_ne_zero hx hnorm_ne
  intro h0
  apply hval_ne
  simp only [hP, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
    Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_ofNat, map_ofNat]
  linear_combination (a.eval₂ ι x - y * b.eval₂ ι x) * h0 + (b.eval₂ ι x) ^ 2 * hcurve

/-! ## 2. Polymorphic Curve-Ring Shift Algebra, Sharp Degree Bounds & Vanishing at `R` -/

/-- Curve-ring pair `(a, b)` representing `a(X) + Y * b(X)` modulo `Y² = X³ + 7`. -/
abbrev CurveElem : Type := (ZMod p)[X] × (ZMod p)[X]

noncomputable def ceAdd (u v : CurveElem) : CurveElem := (u.1 + v.1, u.2 + v.2)
noncomputable def ceSub (u v : CurveElem) : CurveElem := (u.1 - v.1, u.2 - v.2)
noncomputable def ceMul (u v : CurveElem) : CurveElem :=
  (u.1 * v.1 + hP * u.2 * v.2, u.1 * v.2 + u.2 * v.1)
noncomputable def ceScale (s : (ZMod p)[X]) (u : CurveElem) : CurveElem :=
  (s * u.1, s * u.2)
noncomputable def cePow (u : CurveElem) : ℕ → CurveElem
  | 0 => (1, 0)
  | i + 1 => ceMul (cePow u i) u
noncomputable def sumCE (m : ℕ) (g : ℕ → CurveElem) : CurveElem :=
  (∑ i ∈ Finset.range m, (g i).1, ∑ i ∈ Finset.range m, (g i).2)
noncomputable def ceNorm (u : CurveElem) : (ZMod p)[X] :=
  u.1 ^ 2 - hP * u.2 ^ 2

private theorem ceMul_comm (u v : CurveElem) : ceMul u v = ceMul v u := by
  apply Prod.ext <;> dsimp only [ceMul] <;> ring

private theorem ceMul_assoc (u v w : CurveElem) : ceMul (ceMul u v) w = ceMul u (ceMul v w) := by
  apply Prod.ext <;> dsimp only [ceMul] <;> ring

private theorem ceMul_add (u v w : CurveElem) :
    ceMul u (ceAdd v w) = ceAdd (ceMul u v) (ceMul u w) := by
  apply Prod.ext <;> dsimp only [ceMul, ceAdd] <;> ring

private theorem ceMul_sub (u v w : CurveElem) :
    ceMul u (ceSub v w) = ceSub (ceMul u v) (ceMul u w) := by
  apply Prod.ext <;> dsimp only [ceMul, ceSub] <;> ring

private theorem ceMul_scale (s : (ZMod p)[X]) (u v : CurveElem) :
    ceMul u (ceScale s v) = ceScale s (ceMul u v) := by
  apply Prod.ext <;> dsimp only [ceMul, ceScale] <;> ring

private theorem cePow_add (u : CurveElem) (a : ℕ) :
    ∀ b : ℕ, cePow u (a + b) = ceMul (cePow u a) (cePow u b)
  | 0 => by
    rw [Nat.add_zero]
    apply Prod.ext <;> dsimp only [cePow, ceMul] <;> ring
  | b + 1 => by
    rw [Nat.add_succ, cePow, cePow, cePow_add u a b, ceMul_assoc]

private theorem ceNorm_mul (u v : CurveElem) : ceNorm (ceMul u v) = ceNorm u * ceNorm v := by
  dsimp only [ceNorm, ceMul]; ring

private theorem ceNorm_pow (u : CurveElem) : ∀ k : ℕ, ceNorm (cePow u k) = ceNorm u ^ k
  | 0 => by dsimp only [cePow, ceNorm]; ring
  | k + 1 => by rw [cePow, ceNorm_mul, ceNorm_pow u k, pow_succ]

/-- Polymorphic evaluation of `CurveElem` in any `CommRing L` via `φ : 𝔽_p →+* L`. -/
private noncomputable def ceEvalHom {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (u : CurveElem) (x y : L) : L :=
  u.1.eval₂ φ x + y * u.2.eval₂ φ x

private theorem ceEvalHom_add {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (u v : CurveElem) (x y : L) :
    ceEvalHom φ (ceAdd u v) x y = ceEvalHom φ u x y + ceEvalHom φ v x y := by
  simp only [ceEvalHom, ceAdd, Polynomial.eval₂_add]; ring

private theorem ceEvalHom_sub {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (u v : CurveElem) (x y : L) :
    ceEvalHom φ (ceSub u v) x y = ceEvalHom φ u x y - ceEvalHom φ v x y := by
  simp only [ceEvalHom, ceSub, Polynomial.eval₂_sub]; ring

private theorem ceEvalHom_scale {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (s : (ZMod p)[X]) (u : CurveElem) (x y : L) :
    ceEvalHom φ (ceScale s u) x y = s.eval₂ φ x * ceEvalHom φ u x y := by
  simp only [ceEvalHom, ceScale, Polynomial.eval₂_mul]; ring

private theorem ceEvalHom_mul {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (u v : CurveElem) {x y : L} (hcurve : y ^ 2 = x ^ 3 + 7) :
    ceEvalHom φ (ceMul u v) x y = ceEvalHom φ u x y * ceEvalHom φ v x y := by
  simp only [ceEvalHom, ceMul, hP, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat, map_ofNat]
  linear_combination -(u.2.eval₂ φ x * v.2.eval₂ φ x) * hcurve

private theorem ceEvalHom_pow {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (u : CurveElem) {x y : L} (hcurve : y ^ 2 = x ^ 3 + 7) :
    ∀ i : ℕ, ceEvalHom φ (cePow u i) x y = (ceEvalHom φ u x y) ^ i
  | 0 => by simp [cePow, ceEvalHom]
  | i + 1 => by rw [cePow, ceEvalHom_mul φ _ _ hcurve, ceEvalHom_pow φ u hcurve i, pow_succ]

private theorem ceEvalHom_sumCE {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (m : ℕ) (g : ℕ → CurveElem) (x y : L) :
    ceEvalHom φ (sumCE m g) x y = ∑ i ∈ Finset.range m, ceEvalHom φ (g i) x y := by
  simp only [sumCE, ceEvalHom, Polynomial.eval₂_finsetSum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

private theorem hP_natDegree : hP.natDegree = 3 := by
  unfold hP
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp

private theorem natDegree_sum_le {α : Type*} (s : Finset α)
    (f : α → (ZMod p)[X]) (B : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Exact linear factor `X - x_R`. -/
noncomputable def linR (xR : ZMod p) : (ZMod p)[X] :=
  Polynomial.X - Polynomial.C xR

/-- Numerator of `x(P + R) = shiftXNum / (X - x_R)²` in `CurveElem`. -/
noncomputable def shiftXNum (xR yR : ZMod p) : CurveElem :=
  (Polynomial.C xR * Polynomial.X ^ 2 + Polynomial.C (xR ^ 2) * Polynomial.X + Polynomial.C 14,
   Polynomial.C (-2 * yR))

/-- Reduced numerator of `y(P + R) = shiftYNum / (X - x_R)³` in `CurveElem` with sharp degrees
`(≤ 3, ≤ 1)`! -/
noncomputable def shiftYNum (xR yR : ZMod p) : CurveElem :=
  (Polynomial.C yR * (Polynomial.X ^ 3 + Polynomial.C (3 * xR) * Polynomial.X ^ 2 + Polynomial.C 28),
   -Polynomial.C (3 * xR ^ 2) * Polynomial.X - Polynomial.C (xR ^ 3 + 28))

/-- Polymorphic chord-addition coordinate formula on `affCurve.map φ` for ANY field `L` and
`φ : 𝔽_p →+* L`. -/
private theorem affCurve_map_add_coords {L : Type*} [Field L] [DecidableEq L] (φ : ZMod p →+* L)
    {x y : L} {xR yR : ZMod p}
    (h₁ : (affCurve.map φ).Nonsingular x y)
    (h₂ : (affCurve.map φ).Nonsingular (φ xR) (φ yR))
    (hxne : x ≠ φ xR) :
    ∃ h₃ : (affCurve.map φ).Nonsingular
      (ceEvalHom φ (shiftXNum xR yR) x y / (x - φ xR) ^ 2)
      (ceEvalHom φ (shiftYNum xR yR) x y / (x - φ xR) ^ 3),
      WeierstrassCurve.Affine.Point.some x y h₁ +
          WeierstrassCurve.Affine.Point.some (φ xR) (φ yR) h₂ =
        WeierstrassCurve.Affine.Point.some
          (ceEvalHom φ (shiftXNum xR yR) x y / (x - φ xR) ^ 2)
          (ceEvalHom φ (shiftYNum xR yR) x y / (x - φ xR) ^ 3) h₃ := by
  have ha₁ : (affCurve.map φ).a₁ = 0 := by change φ 0 = 0; exact map_zero φ
  have ha₂ : (affCurve.map φ).a₂ = 0 := by change φ 0 = 0; exact map_zero φ
  have ha₃ : (affCurve.map φ).a₃ = 0 := by change φ 0 = 0; exact map_zero φ
  have ha₄ : (affCurve.map φ).a₄ = 0 := by change φ 0 = 0; exact map_zero φ
  have ha₆ : (affCurve.map φ).a₆ = 7 := by change φ 7 = 7; exact map_ofNat φ 7
  have hck : y ^ 2 = x ^ 3 + 7 := by
    have := (WeierstrassCurve.Affine.equation_iff (W := affCurve.map φ) x y).mp h₁.1
    rw [ha₁, ha₂, ha₃, ha₄, ha₆] at this
    linear_combination this
  have hcr : (φ yR) ^ 2 = (φ xR) ^ 3 + 7 := by
    have := (WeierstrassCurve.Affine.equation_iff (W := affCurve.map φ) (φ xR) (φ yR)).mp h₂.1
    rw [ha₁, ha₂, ha₃, ha₄, ha₆] at this
    linear_combination this
  have hdx : x - φ xR ≠ 0 := sub_ne_zero.mpr hxne
  have hsl : (affCurve.map φ).slope x (φ xR) y (φ yR) = (y - φ yR) / (x - φ xR) :=
    WeierstrassCurve.Affine.slope_of_X_ne hxne
  have hxNum_val : ceEvalHom φ (shiftXNum xR yR) x y =
      φ xR * x ^ 2 + (φ xR) ^ 2 * x + 14 - 2 * φ yR * y := by
    simp only [ceEvalHom, shiftXNum, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_ofNat,
      Polynomial.eval₂_neg, map_mul, map_neg, map_pow, map_ofNat]
    ring
  have hyNum_val : ceEvalHom φ (shiftYNum xR yR) x y =
      (y - φ yR) * (x * (x - φ xR) ^ 2 - ceEvalHom φ (shiftXNum xR yR) x y) -
        y * (x - φ xR) ^ 3 := by
    rw [hxNum_val]
    simp only [ceEvalHom, shiftYNum, Polynomial.eval₂_sub, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_neg, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, Polynomial.eval₂_ofNat, map_add, map_mul, map_pow, map_ofNat]
    linear_combination -2 * φ yR * hck + 2 * y * hcr
  have hx' : (affCurve.map φ).addX x (φ xR) ((affCurve.map φ).slope x (φ xR) y (φ yR)) =
      ceEvalHom φ (shiftXNum xR yR) x y / (x - φ xR) ^ 2 := by
    rw [hsl, WeierstrassCurve.Affine.addX, ha₁, ha₂, hxNum_val]
    apply mul_right_cancel₀ (pow_ne_zero 2 hdx)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
    have hsq : ((y - φ yR) / (x - φ xR)) ^ 2 * (x - φ xR) ^ 2 = (y - φ yR) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
    linear_combination hsq + hck + hcr
  have hy' : (affCurve.map φ).addY x (φ xR) y ((affCurve.map φ).slope x (φ xR) y (φ yR)) =
      ceEvalHom φ (shiftYNum xR yR) x y / (x - φ xR) ^ 3 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, ha₁, ha₃, hx', hsl, hyNum_val]
    apply mul_right_cancel₀ (pow_ne_zero 3 hdx)
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hdx)]
    have h1 : (y - φ yR) / (x - φ xR) * (x - φ xR) = y - φ yR := div_mul_cancel₀ _ hdx
    have h2 : ceEvalHom φ (shiftXNum xR yR) x y / (x - φ xR) ^ 2 * (x - φ xR) ^ 2 =
        ceEvalHom φ (shiftXNum xR yR) x y := div_mul_cancel₀ _ (pow_ne_zero 2 hdx)
    have hprod : (y - φ yR) / (x - φ xR) *
        (ceEvalHom φ (shiftXNum xR yR) x y / (x - φ xR) ^ 2 - x) * (x - φ xR) ^ 3 =
        (y - φ yR) * (ceEvalHom φ (shiftXNum xR yR) x y - x * (x - φ xR) ^ 2) := by
      calc (y - φ yR) / (x - φ xR) *
            (ceEvalHom φ (shiftXNum xR yR) x y / (x - φ xR) ^ 2 - x) * (x - φ xR) ^ 3
          = ((y - φ yR) / (x - φ xR) * (x - φ xR)) *
              ((ceEvalHom φ (shiftXNum xR yR) x y / (x - φ xR) ^ 2 * (x - φ xR) ^ 2) -
                x * (x - φ xR) ^ 2) := by ring
        _ = (y - φ yR) * (ceEvalHom φ (shiftXNum xR yR) x y - x * (x - φ xR) ^ 2) := by
            rw [h1, h2]
    linear_combination -hprod
  have hns₃ : (affCurve.map φ).Nonsingular
      (ceEvalHom φ (shiftXNum xR yR) x y / (x - φ xR) ^ 2)
      (ceEvalHom φ (shiftYNum xR yR) x y / (x - φ xR) ^ 3) := by
    rw [← hx', ← hy']
    exact (affCurve.map φ).nonsingular_add h₁ h₂ (fun h => hxne h.1)
  refine ⟨hns₃, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx', hy'⟩

/-- Denominator-cleared shift operator `liftShift xR yR E u` representing
`(X - x_R)^E * u(P + R)` in `CurveElem`. -/
noncomputable def liftShift (xR yR : ZMod p) (E : ℕ) (u : CurveElem) : CurveElem :=
  let tA : CurveElem := sumCE (u.1.natDegree + 1) fun i =>
    ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i)) (cePow (shiftXNum xR yR) i)
  let tB : CurveElem :=
    if u.2 = 0 then (0, 0)
    else sumCE (u.2.natDegree + 1) fun i =>
      ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
        (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))
  ceAdd tA tB

/-- Polymorphic evaluation identity for `liftShift` in any field `L`. -/
private theorem ceEvalHom_liftShift {L : Type*} [Field L] (φ : ZMod p →+* L)
    {xR yR : ZMod p} {E : ℕ} {u : CurveElem}
    (hEA : 2 * u.1.natDegree ≤ E)
    (hEB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ E)
    {x y : L} (hcurve : y ^ 2 = x ^ 3 + 7) (hxne : x ≠ φ xR) :
    ceEvalHom φ (liftShift xR yR E u) x y =
      (x - φ xR) ^ E *
        ceEvalHom φ u
          (ceEvalHom φ (shiftXNum xR yR) x y / (x - φ xR) ^ 2)
          (ceEvalHom φ (shiftYNum xR yR) x y / (x - φ xR) ^ 3) := by
  have hdx : x - φ xR ≠ 0 := sub_ne_zero.mpr hxne
  have hlin : (linR xR).eval₂ φ x = x - φ xR := by
    simp [linR, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  set x' := ceEvalHom φ (shiftXNum xR yR) x y / (x - φ xR) ^ 2
  set y' := ceEvalHom φ (shiftYNum xR yR) x y / (x - φ xR) ^ 3
  unfold liftShift
  rw [ceEvalHom_add]
  have htA : ceEvalHom φ (sumCE (u.1.natDegree + 1) fun i =>
      ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i)) (cePow (shiftXNum xR yR) i))
      x y = (x - φ xR) ^ E * u.1.eval₂ φ x' := by
    rw [ceEvalHom_sumCE, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [ceEvalHom_scale, ceEvalHom_pow φ _ hcurve, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, hlin]
    simp only [x', div_pow, ← pow_mul]
    have hpow : (x - φ xR) ^ E = (x - φ xR) ^ (E - 2 * i) * (x - φ xR) ^ (2 * i) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    have hne : (x - φ xR) ^ (2 * i) ≠ 0 := pow_ne_zero _ hdx
    field_simp [hne]
  have htB : ceEvalHom φ (if u.2 = 0 then (0, 0) else sumCE (u.2.natDegree + 1) fun i =>
      ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
        (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))) x y =
      (x - φ xR) ^ E * (y' * u.2.eval₂ φ x') := by
    by_cases hB0 : u.2 = 0
    · simp [hB0, ceEvalHom]
    · have hEB' := hEB hB0
      simp only [hB0, ↓reduceIte]
      rw [ceEvalHom_sumCE, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [ceEvalHom_scale, ceEvalHom_mul φ _ _ hcurve, ceEvalHom_pow φ _ hcurve,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, hlin]
      simp only [x', y', div_pow, ← pow_mul]
      have hpow : (x - φ xR) ^ E =
          (x - φ xR) ^ (E - (2 * i + 3)) * ((x - φ xR) ^ 3 * (x - φ xR) ^ (2 * i)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow]
      have hne3 : (x - φ xR) ^ 3 ≠ 0 := pow_ne_zero 3 hdx
      have hne2i : (x - φ xR) ^ (2 * i) ≠ 0 := pow_ne_zero _ hdx
      field_simp [hne3, hne2i]
  rw [htA, htB]
  unfold ceEvalHom
  ring

/-! ### Sharp Degree Bounds for `reduceB`, `liftShift`, and `Φ` -/

private theorem two_mul_natDegree_reduceB_add_three_le (P : MvPolynomial (Fin 2) (ZMod p))
    (hB : reduceB P ≠ 0) :
    2 * (reduceB P).natDegree + 3 ≤ 3 * P.totalDegree := by
  have hP_pos : 1 ≤ P.totalDegree := by
    by_contra h0
    have htd0 : P.totalDegree = 0 := by omega
    apply hB
    unfold reduceB
    refine Finset.sum_eq_zero fun m hm => ?_
    have hsum : m 0 + m 1 ≤ P.totalDegree := by
      have h := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
    have hm1 : m 1 = 0 := by omega
    simp [hm1]
  have hdeg : (reduceB P).natDegree ≤ (3 * P.totalDegree - 3) / 2 := by
    unfold reduceB
    apply natDegree_sum_le
    intro m hm
    split_ifs with hodd
    · have hsum : m 0 + m 1 ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
      have h3 : (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)).natDegree ≤ 3 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
      have hterm : (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
          (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ (m 1 / 2)).natDegree ≤ m 0 + 3 * (m 1 / 2) := by
        have hqpow : ((Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ (m 1 / 2)).natDegree ≤
            (m 1 / 2) * (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)).natDegree :=
          Polynomial.natDegree_pow_le
        calc (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
                (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ (m 1 / 2)).natDegree
            ≤ (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0)).natDegree +
                ((Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ (m 1 / 2)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (P.coeff m)).natDegree + (Polynomial.X ^ (m 0) : (ZMod p)[X]).natDegree) +
                (m 1 / 2) * (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)).natDegree :=
              Nat.add_le_add Polynomial.natDegree_mul_le hqpow
          _ ≤ (0 + m 0) + (m 1 / 2) * 3 := by
              simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
              exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _
          _ = m 0 + 3 * (m 1 / 2) := by ring
      omega
    · simp
  omega

private theorem linR_natDegree_le (xR : ZMod p) : (linR xR).natDegree ≤ 1 := by
  unfold linR
  exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))

private theorem linR_pow_natDegree_le (xR : ZMod p) (m : ℕ) :
    (linR xR ^ m).natDegree ≤ m :=
  le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left m (linR_natDegree_le xR))

private theorem shiftXNum_deg (xR yR : ZMod p) :
    (shiftXNum xR yR).1.natDegree ≤ 2 ∧ (shiftXNum xR yR).2.natDegree = 0 := by
  dsimp only [shiftXNum]
  refine ⟨?_, Polynomial.natDegree_C _⟩
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · exact le_trans Polynomial.natDegree_mul_le (by simp)
  · exact le_trans Polynomial.natDegree_mul_le (by simp)

private theorem shiftYNum_deg (xR yR : ZMod p) :
    (shiftYNum xR yR).1.natDegree ≤ 3 ∧ (shiftYNum xR yR).2.natDegree ≤ 1 := by
  dsimp only [shiftYNum]
  constructor
  · refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    have := Polynomial.natDegree_mul_le (p := Polynomial.C (3 * xR)) (q := Polynomial.X ^ 2)
    simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow] at this; omega
  · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    have := Polynomial.natDegree_mul_le (p := -Polynomial.C (3 * xR ^ 2)) (q := Polynomial.X)
    simp only [Polynomial.natDegree_neg, Polynomial.natDegree_C, Polynomial.natDegree_X] at this
    omega

private theorem cePow_shiftXNum_deg (xR yR : ZMod p) :
    ∀ i : ℕ,
      (cePow (shiftXNum xR yR) i).1.natDegree ≤ 2 * i ∧
      ((cePow (shiftXNum xR yR) i).2 = 0 ∨ (cePow (shiftXNum xR yR) i).2.natDegree + 2 ≤ 2 * i)
  | 0 => by simp [cePow]
  | i + 1 => by
    rcases cePow_shiftXNum_deg xR yR i with ⟨h1, h2⟩
    rcases shiftXNum_deg xR yR with ⟨hpx, hqx⟩
    dsimp only [cePow, ceMul]
    constructor
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · have := Polynomial.natDegree_mul_le (p := (cePow (shiftXNum xR yR) i).1)
          (q := (shiftXNum xR yR).1)
        omega
      · rcases h2 with h20 | h2d
        · simp [h20]
        · have hm1 := Polynomial.natDegree_mul_le
            (p := hP * (cePow (shiftXNum xR yR) i).2) (q := (shiftXNum xR yR).2)
          have hm2 := Polynomial.natDegree_mul_le (p := hP) (q := (cePow (shiftXNum xR yR) i).2)
          rw [hP_natDegree] at hm2; omega
    · right
      have hd : ((cePow (shiftXNum xR yR) i).1 * (shiftXNum xR yR).2 +
          (cePow (shiftXNum xR yR) i).2 * (shiftXNum xR yR).1).natDegree ≤ 2 * i := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · have := Polynomial.natDegree_mul_le (p := (cePow (shiftXNum xR yR) i).1)
            (q := (shiftXNum xR yR).2)
          omega
        · rcases h2 with h20 | h2d
          · simp [h20]
          · have := Polynomial.natDegree_mul_le (p := (cePow (shiftXNum xR yR) i).2)
              (q := (shiftXNum xR yR).1)
            omega
      omega

private theorem ceMul_shiftYNum_pow_deg (xR yR : ZMod p) (i : ℕ) :
    (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i)).1.natDegree ≤ 2 * i + 3 ∧
    (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i)).2.natDegree ≤ 2 * i + 1 := by
  rcases cePow_shiftXNum_deg xR yR i with ⟨h1, h2⟩
  rcases shiftYNum_deg xR yR with ⟨hy1, hy2⟩
  dsimp only [ceMul]
  constructor
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_mul_le (p := (shiftYNum xR yR).1)
        (q := (cePow (shiftXNum xR yR) i).1)
      omega
    · rcases h2 with h20 | h2d
      · simp [h20]
      · have hm1 := Polynomial.natDegree_mul_le (p := hP * (shiftYNum xR yR).2)
          (q := (cePow (shiftXNum xR yR) i).2)
        have hm2 := Polynomial.natDegree_mul_le (p := hP) (q := (shiftYNum xR yR).2)
        rw [hP_natDegree] at hm2; omega
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · rcases h2 with h20 | h2d
      · simp [h20]
      · have := Polynomial.natDegree_mul_le (p := (shiftYNum xR yR).1)
          (q := (cePow (shiftXNum xR yR) i).2)
        omega
    · have := Polynomial.natDegree_mul_le (p := (shiftYNum xR yR).2)
        (q := (cePow (shiftXNum xR yR) i).1)
      omega

private theorem liftShift_deg {xR yR : ZMod p} {E : ℕ} {u : CurveElem}
    (hEA : 2 * u.1.natDegree ≤ E)
    (hEB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ E) :
    (liftShift xR yR E u).1.natDegree ≤ E ∧
    ((liftShift xR yR E u).2 = 0 ∨ (liftShift xR yR E u).2.natDegree + 2 ≤ E) := by
  unfold liftShift
  dsimp only [ceAdd]
  have htA1 : (sumCE (u.1.natDegree + 1) fun i =>
      ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
        (cePow (shiftXNum xR yR) i)).1.natDegree ≤ E := by
    apply natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
    dsimp only [ceScale]
    have h1 := (cePow_shiftXNum_deg xR yR i).1
    have hm1 := Polynomial.natDegree_mul_le
      (p := Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
      (q := (cePow (shiftXNum xR yR) i).1)
    have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (u.1.coeff i))
      (q := linR xR ^ (E - 2 * i))
    have hp := linR_pow_natDegree_le xR (E - 2 * i)
    simp only [Polynomial.natDegree_C] at hm2; omega
  have htA2 : (sumCE (u.1.natDegree + 1) fun i =>
      ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
        (cePow (shiftXNum xR yR) i)).2 = 0 ∨
      (sumCE (u.1.natDegree + 1) fun i =>
        ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
          (cePow (shiftXNum xR yR) i)).2.natDegree + 2 ≤ E := by
    by_cases hE2 : E < 2
    · left
      dsimp only [sumCE]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp [ceScale, cePow]
    · right
      have hle : (sumCE (u.1.natDegree + 1) fun i =>
          ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
            (cePow (shiftXNum xR yR) i)).2.natDegree ≤ E - 2 := by
        apply natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
        dsimp only [ceScale]
        rcases (cePow_shiftXNum_deg xR yR i).2 with h20 | h2d
        · rw [h20, mul_zero, Polynomial.natDegree_zero]; omega
        · have hm1 := Polynomial.natDegree_mul_le
            (p := Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
            (q := (cePow (shiftXNum xR yR) i).2)
          have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (u.1.coeff i))
            (q := linR xR ^ (E - 2 * i))
          have hp := linR_pow_natDegree_le xR (E - 2 * i)
          simp only [Polynomial.natDegree_C] at hm2; omega
      omega
  have htB : (if u.2 = 0 then (0, 0) else sumCE (u.2.natDegree + 1) fun i =>
        ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
          (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))).1.natDegree ≤ E ∧
      ((if u.2 = 0 then (0, 0) else sumCE (u.2.natDegree + 1) fun i =>
        ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
          (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))).2 = 0 ∨
      (if u.2 = 0 then (0, 0) else sumCE (u.2.natDegree + 1) fun i =>
        ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
          (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))).2.natDegree + 2 ≤ E) := by
    by_cases hB0 : u.2 = 0
    · simp [hB0]
    · have hEB' := hEB hB0
      simp only [hB0, ↓reduceIte]
      constructor
      · apply natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
        dsimp only [ceScale]
        have h1 := (ceMul_shiftYNum_pow_deg xR yR i).1
        have hm1 := Polynomial.natDegree_mul_le
          (p := Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
          (q := (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i)).1)
        have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (u.2.coeff i))
          (q := linR xR ^ (E - (2 * i + 3)))
        have hp := linR_pow_natDegree_le xR (E - (2 * i + 3))
        simp only [Polynomial.natDegree_C] at hm2; omega
      · right
        have hle : (sumCE (u.2.natDegree + 1) fun i =>
            ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
              (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))).2.natDegree ≤ E - 2 := by
          apply natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
          dsimp only [ceScale]
          have h2 := (ceMul_shiftYNum_pow_deg xR yR i).2
          have hm1 := Polynomial.natDegree_mul_le
            (p := Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
            (q := (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i)).2)
          have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (u.2.coeff i))
            (q := linR xR ^ (E - (2 * i + 3)))
          have hp := linR_pow_natDegree_le xR (E - (2 * i + 3))
          simp only [Polynomial.natDegree_C] at hm2; omega
        omega
  constructor
  · exact le_trans (Polynomial.natDegree_add_le _ _) (max_le htA1 htB.1)
  · rcases htA2 with hA0 | hAd <;> rcases htB.2 with hB0 | hBd
    · left; rw [hA0, hB0, add_zero]
    · right; rw [hA0, zero_add]; exact hBd
    · right; rw [hB0, add_zero]; exact hAd
    · right
      have := Polynomial.natDegree_add_le
        (sumCE (u.1.natDegree + 1) fun i =>
          ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
            (cePow (shiftXNum xR yR) i)).2
        (if u.2 = 0 then (0, 0) else sumCE (u.2.natDegree + 1) fun i =>
          ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
            (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))).2
      omega

private theorem ceMul_shift_deg {D : ℕ} {u v : CurveElem}
    (hu1 : u.1.natDegree ≤ 3 * D) (hu2 : u.2 = 0 ∨ u.2.natDegree + 2 ≤ 3 * D)
    (hv1 : 2 * v.1.natDegree ≤ 3 * D) (hv2 : v.2 = 0 ∨ 2 * v.2.natDegree + 3 ≤ 3 * D) :
    2 * (ceMul u v).1.natDegree ≤ 9 * D ∧
    ((ceMul u v).2 = 0 ∨ 2 * (ceMul u v).2.natDegree + 3 ≤ 9 * D) := by
  dsimp only [ceMul]
  constructor
  · have h1 : 2 * (u.1 * v.1).natDegree ≤ 9 * D := by
      have := Polynomial.natDegree_mul_le (p := u.1) (q := v.1); omega
    have h2 : 2 * (hP * u.2 * v.2).natDegree ≤ 9 * D := by
      rcases hu2 with hu0 | hud
      · simp [hu0]
      · rcases hv2 with hv0 | hvd
        · simp [hv0]
        · have hm1 := Polynomial.natDegree_mul_le (p := hP * u.2) (q := v.2)
          have hm2 := Polynomial.natDegree_mul_le (p := hP) (q := u.2)
          rw [hP_natDegree] at hm2; omega
    have := Polynomial.natDegree_add_le (u.1 * v.1) (hP * u.2 * v.2)
    omega
  · rcases hu2 with hu0 | hud <;> rcases hv2 with hv0 | hvd
    · left; simp [hu0, hv0]
    · right
      rw [hu0, zero_mul, add_zero]
      have := Polynomial.natDegree_mul_le (p := u.1) (q := v.2); omega
    · right
      rw [hv0, mul_zero, zero_add]
      have := Polynomial.natDegree_mul_le (p := u.2) (q := v.1); omega
    · right
      have h1 := Polynomial.natDegree_mul_le (p := u.1) (q := v.2)
      have h2 := Polynomial.natDegree_mul_le (p := u.2) (q := v.1)
      have h3 := Polynomial.natDegree_add_le (u.1 * v.2) (u.2 * v.1)
      omega

/-! ### Exact Order-`3D` Vanishing at `+R` and `(X - x_R)^(3D)` Norm Factorization -/

/-- `(X - x_R)^k` divides both components of `u : CurveElem`. -/
private def DivByLinPow (xR : ZMod p) (k : ℕ) (u : CurveElem) : Prop :=
  linR xR ^ k ∣ u.1 ∧ linR xR ^ k ∣ u.2

/-- `u : CurveElem` vanishes to order `≥ k` at `(x_R, +y_R)`, certified algebraically via
`(X - x_R)^k ∣ (Y + y_R)^k * u` in `CurveElem`. -/
private def VanishesAtR (xR yR : ZMod p) (k : ℕ) (u : CurveElem) : Prop :=
  DivByLinPow xR k (ceMul (cePow (Polynomial.C yR, 1) k) u)

private theorem divByLinPow_add {xR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hu : DivByLinPow xR k u) (hv : DivByLinPow xR k v) : DivByLinPow xR k (ceAdd u v) :=
  ⟨dvd_add hu.1 hv.1, dvd_add hu.2 hv.2⟩

private theorem divByLinPow_sub {xR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hu : DivByLinPow xR k u) (hv : DivByLinPow xR k v) : DivByLinPow xR k (ceSub u v) :=
  ⟨dvd_sub hu.1 hv.1, dvd_sub hu.2 hv.2⟩

private theorem divByLinPow_mul_right {xR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hu : DivByLinPow xR k u) : DivByLinPow xR k (ceMul u v) := by
  refine ⟨dvd_add (dvd_mul_of_dvd_left hu.1 _) ?_,
    dvd_add (dvd_mul_of_dvd_left hu.1 _) (dvd_mul_of_dvd_left hu.2 _)⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu.2 _) _

private theorem divByLinPow_mul {xR : ZMod p} {k₁ k₂ : ℕ} {u v : CurveElem}
    (hu : DivByLinPow xR k₁ u) (hv : DivByLinPow xR k₂ v) :
    DivByLinPow xR (k₁ + k₂) (ceMul u v) := by
  rw [DivByLinPow, pow_add]
  refine ⟨dvd_add (mul_dvd_mul hu.1 hv.1) ?_,
    dvd_add (mul_dvd_mul hu.1 hv.2) (mul_dvd_mul hu.2 hv.1)⟩
  rw [mul_assoc]
  exact dvd_mul_of_dvd_right (mul_dvd_mul hu.2 hv.2) hP

private theorem vanishesAtR_zero (xR yR : ZMod p) (u : CurveElem) : VanishesAtR xR yR 0 u := by
  simp [VanishesAtR, DivByLinPow]

private theorem vanishesAtR_add {xR yR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hu : VanishesAtR xR yR k u) (hv : VanishesAtR xR yR k v) :
    VanishesAtR xR yR k (ceAdd u v) := by
  unfold VanishesAtR at hu hv ⊢
  rw [ceMul_add]
  exact divByLinPow_add hu hv

private theorem vanishesAtR_sub {xR yR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hu : VanishesAtR xR yR k u) (hv : VanishesAtR xR yR k v) :
    VanishesAtR xR yR k (ceSub u v) := by
  unfold VanishesAtR at hu hv ⊢
  rw [ceMul_sub]
  exact divByLinPow_sub hu hv

private theorem vanishesAtR_mul_right {xR yR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hu : VanishesAtR xR yR k u) : VanishesAtR xR yR k (ceMul u v) := by
  unfold VanishesAtR at hu ⊢
  rw [← ceMul_assoc]
  exact divByLinPow_mul_right hu

private theorem vanishesAtR_mul_left {xR yR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hv : VanishesAtR xR yR k v) : VanishesAtR xR yR k (ceMul u v) := by
  rw [ceMul_comm]
  exact vanishesAtR_mul_right hv

private theorem vanishesAtR_mul {xR yR : ZMod p} {k₁ k₂ : ℕ} {u v : CurveElem}
    (hu : VanishesAtR xR yR k₁ u) (hv : VanishesAtR xR yR k₂ v) :
    VanishesAtR xR yR (k₁ + k₂) (ceMul u v) := by
  unfold VanishesAtR at hu hv ⊢
  have hre : ceMul (cePow (Polynomial.C yR, 1) (k₁ + k₂)) (ceMul u v) =
      ceMul (ceMul (cePow (Polynomial.C yR, 1) k₁) u)
            (ceMul (cePow (Polynomial.C yR, 1) k₂) v) := by
    rw [cePow_add, ceMul_assoc, ← ceMul_assoc (cePow _ k₂) u v,
      ceMul_comm (cePow _ k₂) u, ceMul_assoc u (cePow _ k₂) v, ← ceMul_assoc]
  rw [hre]
  exact divByLinPow_mul hu hv

private theorem vanishesAtR_scale_linPow {xR yR : ZMod p} {k m : ℕ} (s : (ZMod p)[X])
    {u : CurveElem} (hu : VanishesAtR xR yR k u) :
    VanishesAtR xR yR (m + k) (ceScale (s * linR xR ^ m) u) := by
  unfold VanishesAtR at hu ⊢
  rw [ceMul_scale, cePow_add, ceMul_assoc]
  have hmul : DivByLinPow xR k (ceMul (cePow (Polynomial.C yR, 1) m)
      (ceMul (cePow (Polynomial.C yR, 1) k) u)) := by
    rw [ceMul_comm]
    exact divByLinPow_mul_right hu
  rw [DivByLinPow, pow_add]
  dsimp only [ceScale]
  constructor
  · rcases hmul.1 with ⟨q, hq⟩
    exact ⟨s * q, by rw [hq]; ring⟩
  · rcases hmul.2 with ⟨q, hq⟩
    exact ⟨s * q, by rw [hq]; ring⟩

private theorem vanishesAtR_sumCE {xR yR : ZMod p} {k : ℕ} :
    ∀ (m : ℕ) (g : ℕ → CurveElem),
      (∀ i ∈ Finset.range m, VanishesAtR xR yR k (g i)) →
      VanishesAtR xR yR k (sumCE m g)
  | 0, _, _ => by
    unfold VanishesAtR DivByLinPow sumCE
    simp [ceMul]
  | m + 1, g, hg => by
    have hsplit : sumCE (m + 1) g = ceAdd (sumCE m g) (g m) := by
      apply Prod.ext <;> simp [sumCE, ceAdd, Finset.sum_range_succ]
    rw [hsplit]
    exact vanishesAtR_add
      (vanishesAtR_sumCE m g fun i hi => hg i (Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hi; omega)))
      (hg m (Finset.mem_range.mpr (Nat.lt_succ_self m)))

private theorem vanishesAtR_shiftXNum {xR yR : ZMod p} (hcurveR : yR ^ 2 = xR ^ 3 + 7) :
    VanishesAtR xR yR 2 (shiftXNum xR yR) := by
  have hcR : Polynomial.C (yR ^ 2) = Polynomial.C (xR ^ 3) + Polynomial.C (7 : ZMod p) := by
    rw [hcurveR, map_add]
  unfold VanishesAtR DivByLinPow
  dsimp only [cePow, ceMul, shiftXNum, linR, hP]
  constructor
  · refine ⟨Polynomial.C xR * Polynomial.X ^ 3 + Polynomial.C (3 * xR ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (xR ^ 3 - 14) * Polynomial.X - Polynomial.C (14 * xR), ?_⟩
    simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat] at hcR ⊢
    linear_combination
      (Polynomial.C xR * Polynomial.X ^ 2 + Polynomial.C xR ^ 2 * Polynomial.X -
        4 * Polynomial.X ^ 3 - 14) * hcR
  · refine ⟨-Polynomial.C (2 * yR) * Polynomial.X - Polynomial.C (2 * xR * yR), ?_⟩
    simp only [map_mul, map_neg, map_pow, map_ofNat] at hcR ⊢
    linear_combination -2 * Polynomial.C yR * hcR

private theorem vanishesAtR_shiftYNum {xR yR : ZMod p} (hcurveR : yR ^ 2 = xR ^ 3 + 7) :
    VanishesAtR xR yR 3 (shiftYNum xR yR) := by
  have hcR : Polynomial.C (yR ^ 2) = Polynomial.C (xR ^ 3) + Polynomial.C (7 : ZMod p) := by
    rw [hcurveR, map_add]
  unfold VanishesAtR DivByLinPow
  dsimp only [cePow, ceMul, shiftYNum, linR, hP]
  constructor
  · refine ⟨-Polynomial.C (3 * xR ^ 2) * Polynomial.X ^ 4 -
        Polynomial.C (7 * xR ^ 3 + 7) * Polynomial.X ^ 3 +
        Polynomial.C (42 * xR - 3 * xR ^ 4) * Polynomial.X ^ 2 +
        Polynomial.C (42 * xR ^ 2) * Polynomial.X -
        Polynomial.C (7 * xR ^ 3 + 196), ?_⟩
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hcR ⊢
    linear_combination
      (Polynomial.C yR ^ 2 * (Polynomial.X ^ 3 + 3 * Polynomial.C xR * Polynomial.X ^ 2 + 28) +
        (Polynomial.C xR ^ 3 + 7) * (Polynomial.X ^ 3 + 3 * Polynomial.C xR * Polynomial.X ^ 2 + 28) +
        3 * (Polynomial.X ^ 3 + 7) * (-3 * Polynomial.C xR ^ 2 * Polynomial.X - Polynomial.C xR ^ 3 - 28) +
        3 * (Polynomial.X ^ 3 + 7) * (Polynomial.X ^ 3 + 3 * Polynomial.C xR * Polynomial.X ^ 2 + 28)) * hcR
  · refine ⟨Polynomial.C yR * Polynomial.X ^ 3 + Polynomial.C (6 * xR * yR) * Polynomial.X ^ 2 +
        Polynomial.C (6 * xR ^ 2 * yR) * Polynomial.X + Polynomial.C ((xR ^ 3 - 28) * yR), ?_⟩
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hcR ⊢
    linear_combination
      Polynomial.C yR * (3 * (Polynomial.X ^ 3 + 3 * Polynomial.C xR * Polynomial.X ^ 2 + 28) +
        (-3 * Polynomial.C xR ^ 2 * Polynomial.X - Polynomial.C xR ^ 3 - 28)) * hcR

private theorem vanishesAtR_cePow_shiftXNum {xR yR : ZMod p} (hcurveR : yR ^ 2 = xR ^ 3 + 7) :
    ∀ i : ℕ, VanishesAtR xR yR (2 * i) (cePow (shiftXNum xR yR) i)
  | 0 => vanishesAtR_zero xR yR _
  | i + 1 => by
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, cePow]
    exact vanishesAtR_mul (vanishesAtR_cePow_shiftXNum hcurveR i) (vanishesAtR_shiftXNum hcurveR)

private theorem vanishesAtR_liftShift {xR yR : ZMod p} (hcurveR : yR ^ 2 = xR ^ 3 + 7)
    {E : ℕ} {u : CurveElem}
    (hEA : 2 * u.1.natDegree ≤ E)
    (hEB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ E) :
    VanishesAtR xR yR E (liftShift xR yR E u) := by
  unfold liftShift
  refine vanishesAtR_add ?_ ?_
  · apply vanishesAtR_sumCE
    intro i hi
    rw [Finset.mem_range] at hi
    have hEq : E - 2 * i + 2 * i = E := Nat.sub_add_cancel (by omega)
    have hvan := vanishesAtR_scale_linPow (Polynomial.C (u.1.coeff i))
      (m := E - 2 * i) (vanishesAtR_cePow_shiftXNum hcurveR i)
    rwa [hEq] at hvan
  · by_cases hB0 : u.2 = 0
    · simp only [hB0, ↓reduceIte]
      unfold VanishesAtR DivByLinPow; simp [ceMul]
    · have hEB' := hEB hB0
      simp only [hB0, ↓reduceIte]
      apply vanishesAtR_sumCE
      intro i hi
      rw [Finset.mem_range] at hi
      have hEq : E - (2 * i + 3) + (3 + 2 * i) = E := by omega
      have hvan := vanishesAtR_scale_linPow (Polynomial.C (u.2.coeff i))
        (m := E - (2 * i + 3))
        (vanishesAtR_mul (vanishesAtR_shiftYNum hcurveR) (vanishesAtR_cePow_shiftXNum hcurveR i))
      rwa [hEq] at hvan

/-- On Bitcoin's `secp256k1`, `p ≡ 3 (mod 4)` and `p ≡ 1 (mod 7)`, so by quadratic reciprocity
`(7 / p) = -(p / 7) = -(1 / 7) = -1`: `7` is a non-square mod `p`, hence NO point on
`y² = x³ + 7` over `𝔽_p` has `x = 0`! -/
private theorem secp256k1_x_ne_zero {x y : ZMod p} (hcurve : y ^ 2 = x ^ 3 + 7) : x ≠ 0 := by
  intro hx0
  rw [hx0, zero_pow (by decide), zero_add] at hcurve
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hsq7 : IsSquare ((7 : ℕ) : ZMod p) :=
    ⟨y, by simpa only [Nat.cast_ofNat, sq] using hcurve.symm⟩
  have hnot := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 7)
    (by decide) (by decide) (by decide)).mp hsq7
  apply hnot
  have hp7 : (p : ZMod 7) = 1 := by
    rw [← ZMod.natCast_mod p 7]
    have : p % 7 = 1 := by decide
    rw [this]; rfl
  rw [hp7]
  exact ⟨1, by ring⟩

/-- Any `u : CurveElem` vanishing to order `≥ E` at `(x_R, +y_R)` on `secp256k1` has its norm
divisible by `(X - x_R)^E`! -/
private theorem linR_pow_dvd_ceNorm_of_vanishesAtR {xR yR : ZMod p}
    (hcurveR : yR ^ 2 = xR ^ 3 + 7) {E : ℕ} {u : CurveElem}
    (hvan : VanishesAtR xR yR E u) :
    linR xR ^ E ∣ ceNorm u := by
  have hxR_ne : xR ≠ 0 := secp256k1_x_ne_zero hcurveR
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hgt : 3 < p := by decide
    omega
  have h3x2_ne : (3 * xR ^ 2 : ZMod p) ≠ 0 := mul_ne_zero h3_ne (pow_ne_zero 2 hxR_ne)
  -- Norm of `ceMul (cePow (C yR, 1) E) u` is divisible by `(linR xR) ^ (2 * E)`.
  have hdvd2E : linR xR ^ (2 * E) ∣ ceNorm (ceMul (cePow (Polynomial.C yR, 1) E) u) := by
    unfold VanishesAtR DivByLinPow at hvan
    rcases hvan.1 with ⟨q₁, hq₁⟩
    rcases hvan.2 with ⟨q₂, hq₂⟩
    refine ⟨q₁ ^ 2 - hP * q₂ ^ 2, ?_⟩
    dsimp only [ceNorm]
    rw [hq₁, hq₂, two_mul, pow_add]
    ring
  rw [ceNorm_mul, ceNorm_pow] at hdvd2E
  -- Factor `ceNorm (C yR, 1) = -(X - xR) * (X² + xR X + xR²)`.
  set qR : (ZMod p)[X] := Polynomial.X ^ 2 + Polynomial.C xR * Polynomial.X + Polynomial.C (xR ^ 2)
  have hnorm_psi : ceNorm (Polynomial.C yR, 1) = -(linR xR * qR) := by
    dsimp only [ceNorm, linR, qR, hP]
    have hcR : Polynomial.C (yR ^ 2) = Polynomial.C (xR ^ 3) + Polynomial.C (7 : ZMod p) := by
      rw [hcurveR, map_add]
    simp only [map_pow, map_ofNat] at hcR ⊢
    linear_combination hcR
  rw [hnorm_psi, neg_pow, mul_pow] at hdvd2E
  -- Cancel `(linR xR) ^ E` and `(-1) ^ E`.
  have hlin_ne : linR xR ≠ 0 := Polynomial.X_sub_C_ne_zero xR
  have hdvdE_sign : linR xR ^ E ∣ (-1 : (ZMod p)[X]) ^ E * qR ^ E * ceNorm u := by
    have hre : (-1 : (ZMod p)[X]) ^ E * (linR xR ^ E * qR ^ E) * ceNorm u =
        linR xR ^ E * ((-1 : (ZMod p)[X]) ^ E * qR ^ E * ceNorm u) := by ring
    rw [two_mul, pow_add, hre] at hdvd2E
    exact (mul_dvd_mul_iff_left (pow_ne_zero E hlin_ne)).mp hdvd2E
  have hdvdE_q : linR xR ^ E ∣ qR ^ E * ceNorm u := by
    have hmul := dvd_mul_of_dvd_right hdvdE_sign ((-1 : (ZMod p)[X]) ^ E)
    have hcancel : (-1 : (ZMod p)[X]) ^ E * ((-1 : (ZMod p)[X]) ^ E * qR ^ E * ceNorm u) =
        qR ^ E * ceNorm u := by
      calc (-1 : (ZMod p)[X]) ^ E * ((-1 : (ZMod p)[X]) ^ E * qR ^ E * ceNorm u)
          = ((-1 : (ZMod p)[X]) * (-1)) ^ E * (qR ^ E * ceNorm u) := by rw [mul_pow]; ring
        _ = qR ^ E * ceNorm u := by norm_num
    rwa [hcancel] at hmul
  -- Explicit Bézout identity: `IsCoprime (linR xR) qR`.
  have hcop : IsCoprime (linR xR) qR := by
    set c : ZMod p := (3 * xR ^ 2)⁻¹
    refine ⟨-Polynomial.C c * (Polynomial.X + Polynomial.C (2 * xR)), Polynomial.C c, ?_⟩
    have hc_mul : c * (3 * xR ^ 2) = 1 := inv_mul_cancel₀ h3x2_ne
    have hc_poly : Polynomial.C c * Polynomial.C (3 * xR ^ 2) = (1 : (ZMod p)[X]) := by
      rw [← map_mul, hc_mul, map_one]
    dsimp only [linR, qR]
    simp only [map_mul, map_pow, map_ofNat] at hc_poly ⊢
    linear_combination hc_poly
  exact (hcop.pow (m := E) (n := E)).dvd_of_dvd_mul_left hdvdE_q

/-! ## 3. Rational Shift-Obstruction `Φ` and Its Generic-Point Non-Vanishing -/

/-- The denominator-cleared rational shift-obstruction `Φ = (Φ₀, Φ₁) ∈ CurveElem` for `(P, Q)` at
shift `r`:
`Φ(x, y) = (x - x_r)^(3D) * (P(P + R) * Q(P) - (P(P) + r * Q(P)) * Q(P + R))`. -/
noncomputable def ratShiftObs (P Q : MvPolynomial (Fin 2) (ZMod p)) (r : ℕ) : CurveElem :=
  let D := max P.totalDegree Q.totalDegree
  let uP : CurveElem := (reduceA P, reduceB P)
  let uQ : CurveElem := (reduceA Q, reduceB Q)
  let P_shift := liftShift (ptX r) (ptY r) (3 * D) uP
  let Q_shift := liftShift (ptX r) (ptY r) (3 * D) uQ
  ceSub (ceMul P_shift uQ)
    (ceMul (ceAdd uP (ceScale (Polynomial.C (r : ZMod p)) uQ)) Q_shift)

/-- **Rational Shift-Obstruction Non-Vanishing Theorem (`rat_shift_obstruction_ne_zero`):**
For ANY `P, Q ∈ 𝔽_p[X, Y]` with `Q` not identically zero on `y² = x³ + 7` (`reduceA Q ≠ 0 ∨
reduceB Q ≠ 0`) and ANY shift `1 ≤ r < n`, the obstruction `Φ = ratShiftObs P Q r` is NON-ZERO!

Proof: if `Φ = (0, 0)`, evaluating along the generic orbit `P_m = P_gen + m • liftPt (r • G)` in
`E_K(K)` (where `x_m` is transcendental, so `x_m ≠ ι (ptX r)` and `Q(P_m) ≠ 0` for all `m`) yields
`f(m + 1) = f(m) + ι r`. Telescoping to `m = n` with `P_n = P_0` gives `ι (n * r) = 0`,
contradicting non-anomalousness `(n : ZMod p) ≠ 0` and `1 ≤ r < n < p`! -/
theorem rat_shift_obstruction_ne_zero (P Q : MvPolynomial (Fin 2) (ZMod p)) {r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r < n)
    (hQ_ne : reduceA Q ≠ 0 ∨ reduceB Q ≠ 0) :
    (ratShiftObs P Q r).1 ≠ 0 ∨ (ratShiftObs P Q r).2 ≠ 0 := by
  by_contra hboth
  push Not at hboth
  set D := max P.totalDegree Q.totalDegree
  set uP : CurveElem := (reduceA P, reduceB P)
  set uQ : CurveElem := (reduceA Q, reduceB Q)
  have hPD : P.totalDegree ≤ D := le_max_left _ _
  have hQD : Q.totalDegree ≤ D := le_max_right _ _
  have hPA : 2 * uP.1.natDegree ≤ 3 * D :=
    le_trans (two_mul_natDegree_reduceA_le P) (by omega)
  have hPB : uP.2 ≠ 0 → 2 * uP.2.natDegree + 3 ≤ 3 * D := fun h =>
    le_trans (two_mul_natDegree_reduceB_add_three_le P h) (by omega)
  have hQA : 2 * uQ.1.natDegree ≤ 3 * D :=
    le_trans (two_mul_natDegree_reduceA_le Q) (by omega)
  have hQB : uQ.2 ≠ 0 → 2 * uQ.2.natDegree + 3 ≤ 3 * D := fun h =>
    le_trans (two_mul_natDegree_reduceB_add_three_le Q h) (by omega)
  obtain ⟨hns_r, hPr, _, _⟩ := pt_spec hr1 hrn
  set R_K : E_K.Point := liftPt (r • G)
  have hRK_eq : R_K = .some (ι (ptX r)) (ι (ptY r))
      ((affCurve.baseChange_nonsingular (A := ZMod p) (B := K)
        (f := Algebra.ofId (ZMod p) K) (RingHom.injective ι) (ptX r) (ptY r)).mpr hns_r) := by
    dsimp only [R_K]; rw [hPr, liftPt_some]
  -- Extract coordinates `(x_m, y_m)` of `P_gen + m • R_K` for every `m : ℕ`.
  have horb := fun m => generic_shift_transcendental r m
  choose xm ym hnsm hPm htrm using horb
  -- Define the function-field ratio `f m := uP(x_m, y_m) / uQ(x_m, y_m)`.
  let f : ℕ → K := fun m => ceEvalHom ι uP (xm m) (ym m) / ceEvalHom ι uQ (xm m) (ym m)
  -- Step 1: Prove `f (m + 1) = f m + ι (r : ZMod p)` for every `m : ℕ`.
  have hstep : ∀ m : ℕ, f (m + 1) = f m + ι (r : ZMod p) := by
    intro m
    have hcm : ym m ^ 2 = xm m ^ 3 + 7 := (E_K_equation_iff _ _).mp (hnsm m).1
    have hcm1 : ym (m + 1) ^ 2 = xm (m + 1) ^ 3 + 7 := (E_K_equation_iff _ _).mp (hnsm (m + 1)).1
    have hxne : xm m ≠ ι (ptX r) := transcendental_ne_algebraMap (htrm m) (ptX r)
    have hdx_ne : xm m - ι (ptX r) ≠ 0 := sub_ne_zero.mpr hxne
    have hQ_m : ceEvalHom ι uQ (xm m) (ym m) ≠ 0 :=
      transcendental_curveElem_ne_zero (htrm m) hcm hQ_ne
    have hQ_m1 : ceEvalHom ι uQ (xm (m + 1)) (ym (m + 1)) ≠ 0 :=
      transcendental_curveElem_ne_zero (htrm (m + 1)) hcm1 hQ_ne
    -- Relate `(xm (m + 1), ym (m + 1))` to `(xm m, ym m) + (ι (ptX r), ι (ptY r))`.
    have hadd_pt : P_gen + (m + 1) • R_K = (P_gen + m • R_K) + R_K := by
      rw [succ_nsmul, add_assoc]
    obtain ⟨hns_next, hadd_coords⟩ := affCurve_map_add_coords ι (hnsm m)
      ((affCurve.baseChange_nonsingular (A := ZMod p) (B := K)
        (f := Algebra.ofId (ZMod p) K) (RingHom.injective ι) (ptX r) (ptY r)).mpr hns_r) hxne
    have hsome_eq : WeierstrassCurve.Affine.Point.some (xm (m + 1)) (ym (m + 1)) (hnsm (m + 1)) =
        WeierstrassCurve.Affine.Point.some
          (ceEvalHom ι (shiftXNum (ptX r) (ptY r)) (xm m) (ym m) / (xm m - ι (ptX r)) ^ 2)
          (ceEvalHom ι (shiftYNum (ptX r) (ptY r)) (xm m) (ym m) / (xm m - ι (ptX r)) ^ 3)
          hns_next := by
      rw [← hPm (m + 1), hadd_pt, hPm m, hRK_eq]
      exact hadd_coords
    have hcoords := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hsome_eq
    -- Evaluate `Φ = 0` at `(xm m, ym m)`.
    have hPhi0 : ceEvalHom ι (ratShiftObs P Q r) (xm m) (ym m) = 0 := by
      simp [ceEvalHom, hboth.1, hboth.2]
    unfold ratShiftObs at hPhi0
    dsimp only at hPhi0
    rw [ceEvalHom_sub, ceEvalHom_mul ι _ _ hcm, ceEvalHom_mul ι _ _ hcm,
      ceEvalHom_add, ceEvalHom_scale, Polynomial.eval₂_C,
      ceEvalHom_liftShift ι hPA hPB hcm hxne,
      ceEvalHom_liftShift ι hQA hQB hcm hxne,
      ← hcoords.1, ← hcoords.2] at hPhi0
    have hfac : (xm m - ι (ptX r)) ^ (3 * D) *
        (ceEvalHom ι uP (xm (m + 1)) (ym (m + 1)) * ceEvalHom ι uQ (xm m) (ym m) -
          (ceEvalHom ι uP (xm m) (ym m) + ι (r : ZMod p) * ceEvalHom ι uQ (xm m) (ym m)) *
            ceEvalHom ι uQ (xm (m + 1)) (ym (m + 1))) = 0 := by
      linear_combination hPhi0
    have hinner : ceEvalHom ι uP (xm (m + 1)) (ym (m + 1)) * ceEvalHom ι uQ (xm m) (ym m) -
        (ceEvalHom ι uP (xm m) (ym m) + ι (r : ZMod p) * ceEvalHom ι uQ (xm m) (ym m)) *
          ceEvalHom ι uQ (xm (m + 1)) (ym (m + 1)) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hdx_ne)
    dsimp only [f]
    field_simp [hQ_m, hQ_m1]
    linear_combination hinner
  -- Step 2: Telescope `f m = f 0 + m * ι r` for all `m : ℕ`.
  have htelescope : ∀ m : ℕ, f m = f 0 + (m : K) * ι (r : ZMod p) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hstep m, ih, Nat.cast_succ]
      ring
  -- Step 3: For any period `M` with `M • (r • G) = 0`, `M • R_K = 0`, so `P_M = P_0`,
  -- hence `(xm M, ym M) = (xm 0, ym 0)`, `f M = f 0`, and `(M : ZMod p) * (r : ZMod p) = 0`!
  have hperiod : ∀ M : ℕ, M • (r • G) = 0 → (M : ZMod p) * (r : ZMod p) = 0 := by
    intro M hMG
    have hMRK : M • R_K = 0 := by
      dsimp only [R_K]
      rw [← map_nsmul, hMG, map_zero]
    have hPM0 : WeierstrassCurve.Affine.Point.some (xm M) (ym M) (hnsm M) =
        WeierstrassCurve.Affine.Point.some (xm 0) (ym 0) (hnsm 0) := by
      rw [← hPm M, ← hPm 0, hMRK, zero_nsmul]
    have hxy_M0 := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hPM0
    have hfM0 : f M = f 0 := by
      dsimp only [f]; rw [hxy_M0.1, hxy_M0.2]
    have hMrK : (M : K) * ι (r : ZMod p) = 0 := by
      have h := htelescope M
      rw [hfM0] at h
      exact add_left_cancel (h.symm.trans (add_zero (f 0)).symm)
    have hMr_map : ι ((M : ZMod p) * (r : ZMod p)) = 0 := by
      rw [map_mul, map_natCast]; exact hMrK
    exact ι.injective (hMr_map.trans (map_zero ι).symm)
  have hnr_zmod : (n : ZMod p) * (r : ZMod p) = 0 := by
    apply hperiod n
    rw [← mul_nsmul', mul_comm n r, mul_nsmul', n_nsmul_G, nsmul_zero]
  have hr_ne_p : (r : ZMod p) ≠ 0 := by
    intro hr0
    have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp hr0
    have hle : p ≤ r := Nat.le_of_dvd (by omega) hdvd
    have hlt : n < p := by decide
    omega
  exact mul_ne_zero n_ne_zero_mod_p hr_ne_p hnr_zmod

/-! ## 4. Headline Unconditional Rational-Function & Division-Circuit Lower Bounds on `secp256k1` -/

/-- **Master Lange–Winterhof Arbitrary-Subset Rational-Function Bound on `secp256k1` (`Ω(M² / n)`):**
For ANY pair of bivariate polynomials `P, Q ∈ 𝔽_p[X, Y]` and ANY subset `S ⊆ {1, ..., n - 1}` of
size `M = S.card ≥ 2` such that `P / Q` matches `secp256k1` ECDLP on `S` (`∀ k ∈ S, RatMatchesAt P Q k`):
`M * (M - 1) ≤ 2 * (n - 1) * (12 * max P.totalDegree Q.totalDegree + 2)`. -/
theorem secp256k1_lange_winterhof_rat_bound (P Q : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesAt P Q k)
    (hM : 2 ≤ S.card) :
    S.card * (S.card - 1) ≤ 2 * (n - 1) * (12 * max P.totalDegree Q.totalDegree + 2) := by
  classical
  set D := max P.totalDegree Q.totalDegree
  -- Step 1: Pigeonhole over strictly ordered pairs `(k₁, k₂) ∈ S × S` (`k₁ < k₂`)
  -- to select a shift `r ∈ Icc 1 (n - 1)` maximizing `Tr r = {k ∈ S | k + r ∈ S}`.
  let pairs := (S ×ˢ S).filter fun q => q.1 < q.2
  have hpairs_card : 2 * pairs.card = S.card * (S.card - 1) := by
    let sw := (S ×ˢ S).filter fun q => q.2 < q.1
    let diag := (S ×ˢ S).filter fun q => q.1 = q.2
    have hsw : sw.card = pairs.card := by
      refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ h
        simp only [sw, pairs, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
      · intro ⟨a, b⟩ h
        simp only [sw, pairs, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨(b, a), ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
    have hdiag : diag.card = S.card := by
      refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
      · intro ⟨a, b⟩ h; simp only [diag, Finset.mem_filter, Finset.mem_product] at h; exact h.1.1
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
        simp only [diag, Finset.mem_filter] at h₁ h₂
        dsimp only at h
        exact Prod.ext h (h₁.2.symm.trans (h.trans h₂.2))
      · intro a ha; exact ⟨(a, a), by simp [diag, ha], rfl⟩
    have hunion : pairs ∪ sw ∪ diag = S ×ˢ S := by
      ext ⟨a, b⟩
      simp only [pairs, sw, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy a b with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨h, h1⟩)
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl (Or.inr ⟨h, h3⟩)
    have hdisj1 : Disjoint pairs sw := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [pairs, sw, Finset.mem_filter] at h1 h2; omega
    have hdisj2 : Disjoint (pairs ∪ sw) diag := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [pairs, sw, diag, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with h1 | h1 <;> omega
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hsw, hdiag, Finset.card_product] at htot
    have : S.card * S.card = S.card * (S.card - 1) + S.card := by
      cases hc : S.card with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  let Tr : ℕ → Finset ℕ := fun r => S.filter fun k => k + r ∈ S
  have hpart : pairs.card = ∑ r ∈ Finset.Icc 1 (n - 1), (Tr r).card := by
    have hbij : pairs = (Finset.Icc 1 (n - 1)).biUnion fun r =>
        (Tr r).image fun k => (k, k + r) := by
      ext ⟨a, b⟩
      simp only [pairs, Tr, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        have ha_i := Finset.mem_Icc.mp (hS_sub ha)
        have hb_i := Finset.mem_Icc.mp (hS_sub hb)
        refine ⟨b - a, ⟨by omega, by omega⟩, a, ⟨ha, by rwa [Nat.add_sub_of_le (le_of_lt hab)]⟩, ?_⟩
        exact Prod.ext rfl (Nat.add_sub_of_le (le_of_lt hab))
      · rintro ⟨r, ⟨hr1, _⟩, k, ⟨hk, hkr⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨⟨hk, hkr⟩, by omega⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_image_of_injective]
      intro k₁ k₂ h; exact (Prod.mk.inj h).1
    · intro r₁ _ r₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨k₁, _, h1⟩
      rcases h2 with ⟨k₂, _, h2⟩
      have ha : k₁ = k₂ := (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
      have hb : k₁ + r₁ = k₂ + r₂ := (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
      omega
  have hIcc_ne : (Finset.Icc 1 (n - 1)).Nonempty := by
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, ?_⟩⟩
    have : 2 < n := by decide
    omega
  obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image (Finset.Icc 1 (n - 1))
    (fun r => (Tr r).card) hIcc_ne
  have hr_card_bound : pairs.card ≤ (n - 1) * (Tr r).card := by
    rw [hpart]
    calc ∑ r' ∈ Finset.Icc 1 (n - 1), (Tr r').card
        ≤ ∑ _r' ∈ Finset.Icc 1 (n - 1), (Tr r).card := Finset.sum_le_sum hr_max
      _ = (Finset.Icc 1 (n - 1)).card * (Tr r).card := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ = (n - 1) * (Tr r).card := by rw [Nat.card_Icc]; simp
  suffices hTr_bound : (Tr r).card ≤ 12 * D + 2 by
    calc S.card * (S.card - 1)
        = 2 * pairs.card := hpairs_card.symm
      _ ≤ 2 * ((n - 1) * (Tr r).card) := Nat.mul_le_mul_left 2 hr_card_bound
      _ ≤ 2 * ((n - 1) * (12 * D + 2)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (n - 1) hTr_bound)
      _ = 2 * (n - 1) * (12 * D + 2) := by ring
  -- Step 2: `Q` is non-vanishing on at least one point of `S`, hence `reduceA Q ≠ 0 ∨ reduceB Q ≠ 0`.
  have hQ_ne : reduceA Q ≠ 0 ∨ reduceB Q ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hk₀_i := Finset.mem_Icc.mp (hS_sub hk₀)
    obtain ⟨_, _, _, hc₀⟩ := pt_spec hk₀_i.1 (by omega)
    have hQ0 : MvPolynomial.eval ![ptX k₀, ptY k₀] Q ≠ 0 := (hS_match k₀ hk₀).1
    by_contra hboth
    push Not at hboth
    apply hQ0
    rw [eval_reduce_eq Q hc₀, hboth.1, hboth.2]
    simp
  -- Step 3: Build `Φ = ratShiftObs P Q r`, prove `ceNorm Φ ≠ 0`, and factor `(X - x_r)^(3D)`.
  have hr_icc := Finset.mem_Icc.mp hr_mem
  have hrn : r < n := by omega
  obtain ⟨hns_r, hPr, _, hcR⟩ := pt_spec hr_icc.1 hrn
  set Φ : CurveElem := ratShiftObs P Q r
  have hPhi_ne : Φ.1 ≠ 0 ∨ Φ.2 ≠ 0 :=
    rat_shift_obstruction_ne_zero P Q hr_icc.1 hrn hQ_ne
  have hNorm_ne : ceNorm Φ ≠ 0 := curve_norm_ne_zero hPhi_ne
  -- Degree bounds on `uP`, `uQ`, `P_shift`, `Q_shift`, `Φ`, and `ceNorm Φ`.
  set uP : CurveElem := (reduceA P, reduceB P)
  set uQ : CurveElem := (reduceA Q, reduceB Q)
  have hPD : P.totalDegree ≤ D := le_max_left _ _
  have hQD : Q.totalDegree ≤ D := le_max_right _ _
  have hPA : 2 * uP.1.natDegree ≤ 3 * D :=
    le_trans (two_mul_natDegree_reduceA_le P) (by omega)
  have hPB : uP.2 ≠ 0 → 2 * uP.2.natDegree + 3 ≤ 3 * D := fun h =>
    le_trans (two_mul_natDegree_reduceB_add_three_le P h) (by omega)
  have hQA : 2 * uQ.1.natDegree ≤ 3 * D :=
    le_trans (two_mul_natDegree_reduceA_le Q) (by omega)
  have hQB : uQ.2 ≠ 0 → 2 * uQ.2.natDegree + 3 ≤ 3 * D := fun h =>
    le_trans (two_mul_natDegree_reduceB_add_three_le Q h) (by omega)
  have hPR_deg : 2 * (ceAdd uP (ceScale (Polynomial.C (r : ZMod p)) uQ)).1.natDegree ≤ 3 * D ∧
      ((ceAdd uP (ceScale (Polynomial.C (r : ZMod p)) uQ)).2 = 0 ∨
        2 * (ceAdd uP (ceScale (Polynomial.C (r : ZMod p)) uQ)).2.natDegree + 3 ≤ 3 * D) := by
    dsimp only [ceAdd, ceScale]
    constructor
    · have h1 := Polynomial.natDegree_add_le uP.1 (Polynomial.C (r : ZMod p) * uQ.1)
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (r : ZMod p)) (q := uQ.1)
      simp only [Polynomial.natDegree_C] at h2; omega
    · by_cases hPB0 : uP.2 = 0 <;> by_cases hQB0 : uQ.2 = 0
      · left; simp [hPB0, hQB0]
      · right
        have hQB' := hQB hQB0
        rw [hPB0, zero_add]
        have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (r : ZMod p)) (q := uQ.2)
        simp only [Polynomial.natDegree_C] at h2; omega
      · right
        have hPB' := hPB hPB0
        rw [hQB0, mul_zero, add_zero]; omega
      · right
        have hPB' := hPB hPB0
        have hQB' := hQB hQB0
        have h1 := Polynomial.natDegree_add_le uP.2 (Polynomial.C (r : ZMod p) * uQ.2)
        have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (r : ZMod p)) (q := uQ.2)
        simp only [Polynomial.natDegree_C] at h2; omega
  have hPshift_deg := liftShift_deg (xR := ptX r) (yR := ptY r) hPA hPB
  have hQshift_deg := liftShift_deg (xR := ptX r) (yR := ptY r) hQA hQB
  have hT1_deg := ceMul_shift_deg hPshift_deg.1 hPshift_deg.2 hQA
    (by
      by_cases h : uQ.2 = 0
      · exact Or.inl h
      · exact Or.inr (hQB h))
  have hT2_deg := ceMul_shift_deg hQshift_deg.1 hQshift_deg.2 hPR_deg.1 hPR_deg.2
  have hPhi_deg : 2 * Φ.1.natDegree ≤ 9 * D ∧ (Φ.2 = 0 ∨ 2 * Φ.2.natDegree + 3 ≤ 9 * D) := by
    have hPhi_def : Φ = ceSub
        (ceMul (liftShift (ptX r) (ptY r) (3 * D) uP) uQ)
        (ceMul (liftShift (ptX r) (ptY r) (3 * D) uQ)
          (ceAdd uP (ceScale (Polynomial.C (r : ZMod p)) uQ))) := by
      dsimp only [Φ, ratShiftObs]
      rw [ceMul_comm (ceAdd uP (ceScale (Polynomial.C (r : ZMod p)) uQ))]
    rw [hPhi_def]
    dsimp only [ceSub]
    constructor
    · have := Polynomial.natDegree_sub_le
        (ceMul (liftShift (ptX r) (ptY r) (3 * D) uP) uQ).1
        (ceMul (liftShift (ptX r) (ptY r) (3 * D) uQ)
          (ceAdd uP (ceScale (Polynomial.C (r : ZMod p)) uQ))).1
      omega
    · rcases hT1_deg.2 with h10 | h1d <;> rcases hT2_deg.2 with h20 | h2d
      · left; rw [h10, h20, sub_zero]
      · right; rw [h10, zero_sub, Polynomial.natDegree_neg]; exact h2d
      · right; rw [h20, sub_zero]; exact h1d
      · right
        have := Polynomial.natDegree_sub_le
          (ceMul (liftShift (ptX r) (ptY r) (3 * D) uP) uQ).2
          (ceMul (liftShift (ptX r) (ptY r) (3 * D) uQ)
            (ceAdd uP (ceScale (Polynomial.C (r : ZMod p)) uQ))).2
        omega
  have hNorm_deg : (ceNorm Φ).natDegree ≤ 9 * D := by
    dsimp only [ceNorm]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_pow_le (p := Φ.1) (n := 2); omega
    · rcases hPhi_deg.2 with h20 | h2d
      · simp [h20]
      · have h1 := Polynomial.natDegree_mul_le (p := hP) (q := Φ.2 ^ 2)
        have h2 := Polynomial.natDegree_pow_le (p := Φ.2) (n := 2)
        rw [hP_natDegree] at h1; omega
  -- Factor `(X - ptX r)^(3 * D) ∣ ceNorm Φ` via order-`3D` vanishing at `+R`!
  have hPhi_van : VanishesAtR (ptX r) (ptY r) (3 * D) Φ := by
    dsimp only [Φ, ratShiftObs]
    exact vanishesAtR_sub
      (vanishesAtR_mul_right (vanishesAtR_liftShift hcR hPA hPB))
      (vanishesAtR_mul_left (vanishesAtR_liftShift hcR hQA hQB))
  obtain ⟨Q_Φ, hQ_Φ_eq⟩ := linR_pow_dvd_ceNorm_of_vanishesAtR hcR hPhi_van
  have hQ_Φ_ne : Q_Φ ≠ 0 := fun h0 => hNorm_ne (by rw [hQ_Φ_eq, h0, mul_zero])
  have hlin_monic : (linR (ptX r)).Monic := Polynomial.monic_X_sub_C (ptX r)
  have hlin_deg1 : (linR (ptX r)).natDegree = 1 := Polynomial.natDegree_X_sub_C (ptX r)
  have hlinPow_deg : (linR (ptX r) ^ (3 * D)).natDegree = 3 * D := by
    rw [Polynomial.natDegree_pow, hlin_deg1, mul_one]
  have hQ_Φ_deg : Q_Φ.natDegree ≤ 6 * D := by
    have hmul_deg := congrArg Polynomial.natDegree hQ_Φ_eq
    rw [Polynomial.natDegree_mul (hlin_monic.pow (3 * D)).ne_zero hQ_Φ_ne,
      hlinPow_deg] at hmul_deg
    omega
  -- Step 4: Every `k ∈ TrClean := (Tr r).filter (ptX k ≠ ptX r)` is a root of `Q_Φ`!
  let TrClean := (Tr r).filter fun k => ptX k ≠ ptX r
  have hQ_Φ_root : ∀ k ∈ TrClean, Q_Φ.eval (ptX k) = 0 := by
    intro k hk
    simp only [TrClean, Tr, Finset.mem_filter] at hk
    rcases hk with ⟨⟨hkS, hkrS⟩, hxne⟩
    have hk_i := Finset.mem_Icc.mp (hS_sub hkS)
    have hkr_i := Finset.mem_Icc.mp (hS_sub hkrS)
    obtain ⟨hns_k, hPk, _, hck⟩ := pt_spec hk_i.1 (by omega)
    obtain ⟨hns_kr, hPkr, _, hckr⟩ := pt_spec (k := k + r) (by omega) (by omega)
    have hdx : ptX k - ptX r ≠ 0 := sub_ne_zero.mpr hxne
    -- Use our polymorphic chord-addition formula at `φ = RingHom.id (ZMod p)`.
    obtain ⟨hns_add, hadd_coords⟩ := affCurve_map_add_coords (RingHom.id (ZMod p)) hns_k hns_r hxne
    have hadd_eq : WeierstrassCurve.Affine.Point.some (ptX (k + r)) (ptY (k + r)) hns_kr =
        WeierstrassCurve.Affine.Point.some
          (ceEvalHom (RingHom.id (ZMod p)) (shiftXNum (ptX r) (ptY r)) (ptX k) (ptY k) /
            (ptX k - ptX r) ^ 2)
          (ceEvalHom (RingHom.id (ZMod p)) (shiftYNum (ptX r) (ptY r)) (ptX k) (ptY k) /
            (ptX k - ptX r) ^ 3) hns_add := by
      have hsum_G : (k + r) • G = k • G + r • G := add_nsmul G k r
      rw [hPkr, hPk, hPr] at hsum_G
      exact hsum_G.trans hadd_coords
    have hcoords := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hadd_eq
    have heval_id : ∀ (u : CurveElem) (x y : ZMod p),
        ceEvalHom (RingHom.id (ZMod p)) u x y = u.1.eval x + y * u.2.eval x := by
      intro u x y; simp [ceEvalHom, Polynomial.eval₂_id]
    have hPk_eq : ceEvalHom (RingHom.id (ZMod p)) uP (ptX k) (ptY k) =
        MvPolynomial.eval ![ptX k, ptY k] P := by
      rw [heval_id, ← eval_reduce_eq P hck]
    have hQk_eq : ceEvalHom (RingHom.id (ZMod p)) uQ (ptX k) (ptY k) =
        MvPolynomial.eval ![ptX k, ptY k] Q := by
      rw [heval_id, ← eval_reduce_eq Q hck]
    have hPkr_eq : ceEvalHom (RingHom.id (ZMod p)) uP (ptX (k + r)) (ptY (k + r)) =
        MvPolynomial.eval ![ptX (k + r), ptY (k + r)] P := by
      rw [heval_id, ← eval_reduce_eq P hckr]
    have hQkr_eq : ceEvalHom (RingHom.id (ZMod p)) uQ (ptX (k + r)) (ptY (k + r)) =
        MvPolynomial.eval ![ptX (k + r), ptY (k + r)] Q := by
      rw [heval_id, ← eval_reduce_eq Q hckr]
    have hm1 := hS_match k hkS
    have hm2 := hS_match (k + r) hkrS
    have hP1 : MvPolynomial.eval ![ptX k, ptY k] P =
        (k : ZMod p) * MvPolynomial.eval ![ptX k, ptY k] Q :=
      (div_eq_iff hm1.1).mp hm1.2
    have hP2 : MvPolynomial.eval ![ptX (k + r), ptY (k + r)] P =
        ((k + r : ℕ) : ZMod p) * MvPolynomial.eval ![ptX (k + r), ptY (k + r)] Q :=
      (div_eq_iff hm2.1).mp hm2.2
    have hPhi0 : ceEvalHom (RingHom.id (ZMod p)) Φ (ptX k) (ptY k) = 0 := by
      dsimp only [Φ, ratShiftObs]
      rw [ceEvalHom_sub, ceEvalHom_mul _ _ _ hck, ceEvalHom_mul _ _ _ hck,
        ceEvalHom_add, ceEvalHom_scale, Polynomial.eval₂_C,
        ceEvalHom_liftShift _ hPA hPB hck hxne,
        ceEvalHom_liftShift _ hQA hQB hck hxne]
      simp only [RingHom.id_apply]
      rw [← hcoords.1, ← hcoords.2, hPk_eq, hQk_eq, hPkr_eq, hQkr_eq, hP1, hP2]
      simp only [Nat.cast_add]
      ring
    have hNorm0 : (ceNorm Φ).eval (ptX k) = 0 := by
      rw [heval_id] at hPhi0
      simp only [ceNorm, hP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      linear_combination (Φ.1.eval (ptX k) - ptY k * Φ.2.eval (ptX k)) * hPhi0 +
        Φ.2.eval (ptX k) ^ 2 * hck
    rw [hQ_Φ_eq, Polynomial.eval_mul, Polynomial.eval_pow] at hNorm0
    have hlin_val : (linR (ptX r)).eval (ptX k) = ptX k - ptX r := by simp [linR]
    rw [hlin_val] at hNorm0
    exact (mul_eq_zero.mp hNorm0).resolve_left (pow_ne_zero _ hdx)
  -- Step 5: At most 2 elements in `Tr r` have `ptX k = ptX r`, and each `x` has at most 2 preimages.
  have hclean_card : (Tr r).card ≤ TrClean.card + 2 := by
    have hbad_sub : ((Tr r).filter fun k => ptX k = ptX r) ⊆ {r, n - r} := by
      intro k hk
      simp only [Tr, Finset.mem_filter] at hk
      have hk_i := Finset.mem_Icc.mp (hS_sub hk.1.1)
      obtain ⟨hns_k, hPk, _, _⟩ := pt_spec hk_i.1 (by omega)
      have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns_k) (h₂ := hns_r)).mp hk.2
      rw [← hPk, ← hPr] at hiff
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hiff with heq | hneg
      · left
        have hsub : (k : ZMod n) • gen = (r : ZMod n) • gen := by
          ext
          rw [zmod_smul_gen_val, zmod_smul_gen_val, ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega : k < n), Nat.mod_eq_of_lt hrn]
          exact heq
        have hz := congrArg ZMod.val (smul_gen_bijective.1 hsub)
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < n),
          Nat.mod_eq_of_lt hrn] at hz
      · right
        have hsum : (k + r) • G = 0 := by rw [add_nsmul, hneg, neg_add_cancel]
        have hsub : ((k + r : ℕ) : ZMod n) • gen = 0 := by
          ext
          rw [zmod_smul_gen_val, ZMod.val_natCast]
          have hmod : ((k + r) % n) • G = (k + r) • G := by
            conv_rhs => rw [← Nat.div_add_mod (k + r) n, mul_comm n ((k + r) / n)]
            rw [add_nsmul, mul_nsmul', n_nsmul_G, nsmul_zero, zero_add]
          rw [hmod, hsum]; rfl
        have hdvd : n ∣ k + r := (ZMod.natCast_eq_zero_iff (k + r) n).mp
          (smul_gen_bijective.1 (hsub.trans (zero_smul (ZMod n) gen).symm))
        rcases hdvd with ⟨q, hq⟩
        have hq1 : q = 1 := by
          by_cases hq0 : q = 0
          · subst hq0; omega
          · by_cases hq2 : 2 ≤ q
            · have := Nat.mul_le_mul_left n hq2; omega
            · omega
        subst hq1; omega
    have hbad_le : ((Tr r).filter fun k => ptX k = ptX r).card ≤ 2 :=
      le_trans (Finset.card_le_card hbad_sub) (by
        calc ({r, n - r} : Finset ℕ).card ≤ ({n - r} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp)
    have hsplit : (Tr r).card = TrClean.card + ((Tr r).filter fun k => ptX k = ptX r).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext k; simp only [TrClean, Finset.mem_union, Finset.mem_filter]
        by_cases h : ptX k = ptX r <;> simp [h]
      · rw [Finset.disjoint_left]; intro k h1 h2
        simp only [TrClean, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
    omega
  let Zc : Finset (ZMod p) := TrClean.image ptX
  have hZc_card : TrClean.card ≤ 2 * Zc.card := by
    have hpart_fib : TrClean = Zc.biUnion fun z => TrClean.filter fun k => ptX k = z := by
      ext k; simp only [Zc, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hk => ⟨ptX k, ⟨k, hk, rfl⟩, hk, rfl⟩, fun ⟨_, _, hk, _⟩ => hk⟩
    have hfib_le : ∀ z ∈ Zc, (TrClean.filter fun k => ptX k = z).card ≤ 2 := by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨k₀, hk₀, rfl⟩
      have hk₀S : k₀ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₀).1).1
      have hk₀_i := Finset.mem_Icc.mp (hS_sub hk₀S)
      have hsub : (TrClean.filter fun k => ptX k = ptX k₀) ⊆ {k₀, n - k₀} := by
        intro k hk
        simp only [Finset.mem_filter] at hk
        have hkS : k ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hk.1).1).1
        have hk_i := Finset.mem_Icc.mp (hS_sub hkS)
        obtain ⟨hns_k, hPk, _, _⟩ := pt_spec hk_i.1 (by omega)
        obtain ⟨hns_0, hP0, _, _⟩ := pt_spec hk₀_i.1 (by omega)
        have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns_k) (h₂ := hns_0)).mp hk.2
        rw [← hPk, ← hP0] at hiff
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hiff with heq | hneg
        · left
          have hsub : (k : ZMod n) • gen = (k₀ : ZMod n) • gen := by
            ext
            rw [zmod_smul_gen_val, zmod_smul_gen_val, ZMod.val_natCast, ZMod.val_natCast,
              Nat.mod_eq_of_lt (by omega : k < n), Nat.mod_eq_of_lt (by omega : k₀ < n)]
            exact heq
          have hz := congrArg ZMod.val (smul_gen_bijective.1 hsub)
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < n),
            Nat.mod_eq_of_lt (by omega : k₀ < n)] at hz
        · right
          have hsum : (k + k₀) • G = 0 := by rw [add_nsmul, hneg, neg_add_cancel]
          have hsub : ((k + k₀ : ℕ) : ZMod n) • gen = 0 := by
            ext
            rw [zmod_smul_gen_val, ZMod.val_natCast]
            have hmod : ((k + k₀) % n) • G = (k + k₀) • G := by
              conv_rhs => rw [← Nat.div_add_mod (k + k₀) n, mul_comm n ((k + k₀) / n)]
              rw [add_nsmul, mul_nsmul', n_nsmul_G, nsmul_zero, zero_add]
            rw [hmod, hsum]; rfl
          have hdvd : n ∣ k + k₀ := (ZMod.natCast_eq_zero_iff (k + k₀) n).mp
            (smul_gen_bijective.1 (hsub.trans (zero_smul (ZMod n) gen).symm))
          rcases hdvd with ⟨q, hq⟩
          have hq1 : q = 1 := by
            by_cases hq0 : q = 0
            · subst hq0; omega
            · by_cases hq2 : 2 ≤ q
              · have := Nat.mul_le_mul_left n hq2; omega
              · omega
          subst hq1; omega
      exact le_trans (Finset.card_le_card hsub) (by
        calc ({k₀, n - k₀} : Finset ℕ).card ≤ ({n - k₀} : Finset ℕ).card + 1 :=
              Finset.card_insert_le _ _
          _ = 2 := by simp)
    calc TrClean.card
        = (Zc.biUnion fun z => TrClean.filter fun k => ptX k = z).card := by rw [← hpart_fib]
      _ ≤ ∑ z ∈ Zc, (TrClean.filter fun k => ptX k = z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Zc, 2 := Finset.sum_le_sum hfib_le
      _ = 2 * Zc.card := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  have hZc_roots : ∀ z ∈ Zc, z ∈ Q_Φ.roots := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨k, hk, rfl⟩
    rw [Polynomial.mem_roots hQ_Φ_ne, Polynomial.IsRoot.def]
    exact hQ_Φ_root k hk
  have hZc_le : Zc.card ≤ Q_Φ.natDegree :=
    Polynomial.card_le_degree_of_subset_roots fun z hz => hZc_roots z hz
  omega

/-- **Unconditional `50%`-Accurate Rational-Function Degree Floor on Bitcoin's `secp256k1`:**
Every rational function `P(X, Y) / Q(X, Y)` over `𝔽_p` matching `secp256k1` ECDLP on at least
**half** of all non-zero keys (`2 * |S| ≥ n - 1`) must have
**`max P.totalDegree Q.totalDegree > 2 ^ 249`**! -/
theorem secp256k1_half_rat_degree_gt_2pow249 (P Q : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesAt P Q k)
    (hhalf : n - 1 ≤ 2 * S.card) :
    2 ^ 249 < max P.totalDegree Q.totalDegree := by
  have hn_big : 10 ≤ n := by decide
  have hM : 2 ≤ S.card := by omega
  have hbound := secp256k1_lange_winterhof_rat_bound P Q S hS_sub hS_match hM
  by_contra hle
  push Not at hle
  have hsmall : 12 * max P.totalDegree Q.totalDegree + 2 ≤ 12 * 2 ^ 249 + 2 := by omega
  have hrhs : S.card * (S.card - 1) ≤ 2 * (n - 1) * (12 * 2 ^ 249 + 2) :=
    le_trans hbound (Nat.mul_le_mul_left _ hsmall)
  have hS_ge : (n - 1) / 2 ≤ S.card := by omega
  have hS_pred : (n - 1) / 2 - 1 ≤ S.card - 1 := by omega
  have hlhs : ((n - 1) / 2) * ((n - 1) / 2 - 1) ≤ S.card * (S.card - 1) :=
    Nat.mul_le_mul hS_ge hS_pred
  have hcontra : 2 * (n - 1) * (12 * 2 ^ 249 + 2) < ((n - 1) / 2) * ((n - 1) / 2 - 1) := by
    decide
  omega

/-- **Unconditional `50%`-Accurate Arithmetic-With-Division Depth Floor on Bitcoin's `secp256k1`:**
Every fan-in-2 arithmetic circuit over `𝔽_p` — **even allowing arbitrary field-division (`/`)
gates** — matching even **half** of Bitcoin's keys (`2 * |S| ≥ n - 1`) must have
**`depth ≥ 250`**! -/
theorem secp256k1_half_rat_arith_depth_ge_250 (C : RatArithCircuit)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, C.evalOpt (ptX k) (ptY k) = some (k : ZMod p))
    (hhalf : n - 1 ≤ 2 * S.card) :
    250 ≤ C.depth := by
  have hrat : ∀ k ∈ S, RatMatchesAt C.toRat.1 C.toRat.2 k := fun k hk =>
    C.evalOpt_eq_div (ptX k) (ptY k) (k : ZMod p) (hS_match k hk)
  have hgt := secp256k1_half_rat_degree_gt_2pow249 C.toRat.1 C.toRat.2 S hS_sub hrat hhalf
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 249 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Unconditional `1 / 2^64`-Accurate Rational-Function Degree Floor on Bitcoin's `secp256k1`:**
Even matching only a **`1 / 2^64`** fraction of non-zero keys (`2^64 * |S| ≥ n - 1`) still forces
**`max P.totalDegree Q.totalDegree > 2 ^ 123`**! -/
theorem secp256k1_tiny_rat_degree_gt_2pow123 (P Q : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesAt P Q k)
    (htiny : n - 1 ≤ 2 ^ 64 * S.card) :
    2 ^ 123 < max P.totalDegree Q.totalDegree := by
  have hn_big : 2 * 2 ^ 64 < n - 1 := by decide
  have hM : 2 ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hmul : 2 ^ 64 * S.card ≤ 2 ^ 64 * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hbound := secp256k1_lange_winterhof_rat_bound P Q S hS_sub hS_match hM
  by_contra hle
  push Not at hle
  have hsmall : 12 * max P.totalDegree Q.totalDegree + 2 ≤ 12 * 2 ^ 123 + 2 := by omega
  have hrhs : S.card * (S.card - 1) ≤ 2 * (n - 1) * (12 * 2 ^ 123 + 2) :=
    le_trans hbound (Nat.mul_le_mul_left _ hsmall)
  have hS_ge : (n - 1) / 2 ^ 64 ≤ S.card :=
    Nat.div_le_of_le_mul htiny
  have hS_pred : (n - 1) / 2 ^ 64 - 1 ≤ S.card - 1 := by omega
  have hlhs : ((n - 1) / 2 ^ 64) * ((n - 1) / 2 ^ 64 - 1) ≤ S.card * (S.card - 1) :=
    Nat.mul_le_mul hS_ge hS_pred
  have hcontra : 2 * (n - 1) * (12 * 2 ^ 123 + 2) <
      ((n - 1) / 2 ^ 64) * ((n - 1) / 2 ^ 64 - 1) := by
    decide
  omega

/-- **Unconditional `1 / 2^64`-Accurate Arithmetic-With-Division Depth Floor on `secp256k1`:**
Even matching only a **`1 / 2^64`** fraction of keys (`2^64 * |S| ≥ n - 1`), every
`RatArithCircuit` **with field-division (`/`) gates** must have **`depth ≥ 124`**! -/
theorem secp256k1_tiny_rat_arith_depth (C : RatArithCircuit)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, C.evalOpt (ptX k) (ptY k) = some (k : ZMod p))
    (htiny : n - 1 ≤ 2 ^ 64 * S.card) :
    124 ≤ C.depth := by
  have hrat : ∀ k ∈ S, RatMatchesAt C.toRat.1 C.toRat.2 k := fun k hk =>
    C.evalOpt_eq_div (ptX k) (ptY k) (k : ZMod p) (hS_match k hk)
  have hgt := secp256k1_tiny_rat_degree_gt_2pow123 C.toRat.1 C.toRat.2 S hS_sub hrat htiny
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 123 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Upgraded Exact Rational-Function Degree Floor on Bitcoin's `secp256k1`:**
Every rational function `P / Q` computing exact `secp256k1` ECDLP satisfies
**`max P.totalDegree Q.totalDegree > 2 ^ 251`** (upgrading `2 ^ 250` in `RationalFloor`). -/
theorem secp256k1_exact_rat_degree_gt_2pow251 (P Q : MvPolynomial (Fin 2) (ZMod p))
    (hPQ : ∀ k : ℕ, 1 ≤ k → k < n → RatMatchesAt P Q k) :
    2 ^ 251 < max P.totalDegree Q.totalDegree := by
  have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; simp
  have hn_big : 10 ≤ n := by decide
  have hM : 2 ≤ (Finset.Icc 1 (n - 1)).card := by omega
  have hbound := secp256k1_lange_winterhof_rat_bound P Q (Finset.Icc 1 (n - 1))
    (Finset.Subset.refl _)
    (fun k hk => by rw [Finset.mem_Icc] at hk; exact hPQ k hk.1 (by omega)) hM
  rw [hcard] at hbound
  by_contra hle
  push Not at hle
  have hsmall : 12 * max P.totalDegree Q.totalDegree + 2 ≤ 12 * 2 ^ 251 + 2 := by omega
  have hrhs : (n - 1) * (n - 1 - 1) ≤ 2 * (n - 1) * (12 * 2 ^ 251 + 2) :=
    le_trans hbound (Nat.mul_le_mul_left _ hsmall)
  have hcontra : 2 * (n - 1) * (12 * 2 ^ 251 + 2) < (n - 1) * (n - 1 - 1) := by decide
  omega

/-- **Upgraded Exact Arithmetic-With-Division Depth Floor on Bitcoin's `secp256k1`:**
Every fan-in-2 arithmetic circuit **with field-division (`/`) gates** computing exact `secp256k1`
ECDLP must have **`depth ≥ 252`** (matching `AlgebraicFloor`'s polynomial-only bound!). -/
theorem secp256k1_exact_rat_arith_depth_ge_252 (C : RatArithCircuit)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n → C.evalOpt (ptX k) (ptY k) = some (k : ZMod p)) :
    252 ≤ C.depth := by
  have hPQ : ∀ k : ℕ, 1 ≤ k → k < n → RatMatchesAt C.toRat.1 C.toRat.2 k := fun k hk1 hkn =>
    C.evalOpt_eq_div (ptX k) (ptY k) (k : ZMod p) (hC k hk1 hkn)
  have hgt := secp256k1_exact_rat_degree_gt_2pow251 C.toRat.1 C.toRat.2 hPQ
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 251 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end RhoFloor.RationalHalfFloor
