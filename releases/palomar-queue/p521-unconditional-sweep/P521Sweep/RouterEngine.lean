module

public import P521Sweep.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Unconditional `x`-Only Routed Rational-Bank & Shared-Polynomial-Wire Möbius Router Engine

Pure-Mathlib4 algebraic router engine (adapted from short-Weierstrass bivariate reduction modulo
`Y² = X³ + aX + b` and negation-trace root counting):
1. `xonly_non_antisym_rat_bank_floor`: `n - 1 ≤ 6 * B * D`.
2. `xonly_non_antisym_poly_bank_floor`: `n - 1 ≤ 3 * B * D`.
3. `xonly_shared_poly_wire_mobius_floor`: `n - 1 ≤ 6 * B * C.wire.totalDegree` (`deg A ≥ 1`, zero
   trace-exclusion assumption!).
4. `xonly_shared_poly_wire_affine_degA_floor` & `xonly_shared_poly_wire_affine_floor`:
   `n - 1 ≤ 2 * B * deg A` and `n - 1 ≤ 3 * B * C.wire.totalDegree`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace P521Sweep

open scoped BigOperators Polynomial
open Finset Polynomial

/-! ## Section 0: Shared Short-Weierstrass Curve & Scalar-Point Infrastructure -/

section SharedCurveInfra

/- Shared definitions imported from `P521Sweep.Defs` (0). -/

theorem swAffCurve_equation_iff {p : ℕ} {a b x y : ZMod p} :
    (swAffCurve p a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + a * x + b ↔ _
  constructor <;> intro h <;> linear_combination h

theorem swAffCurve_negY {p : ℕ} {a b : ZMod p} (x y : ZMod p) :
    (swAffCurve p a b).negY x y = -y := by
  unfold WeierstrassCurve.Affine.negY
  change -y - 0 * x - 0 = -y
  ring

theorem swAffCurve_addX {p : ℕ} {a b : ZMod p} (x₁ x₂ ℓ : ZMod p) :
    (swAffCurve p a b).addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  unfold WeierstrassCurve.Affine.addX
  change ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂ = ℓ ^ 2 - x₁ - x₂
  ring

theorem swAffCurve_addY {p : ℕ} {a b : ZMod p} (x₁ x₂ y₁ ℓ : ZMod p) :
    (swAffCurve p a b).addY x₁ x₂ y₁ ℓ = ℓ * (x₁ - (ℓ ^ 2 - x₁ - x₂)) - y₁ := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, swAffCurve_negY,
    swAffCurve_addX]
  ring

theorem swCubic_eval {p : ℕ} (a b x : ZMod p) :
    (swCubic a b).eval x = x ^ 3 + a * x + b := by
  simp [swCubic]

theorem swCubic_monic {p : ℕ} [Fact p.Prime] (a b : ZMod p) : (swCubic a b).Monic := by
  unfold swCubic
  have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C b : (ZMod p)[X]).degree <
      (Polynomial.X ^ 3 : (ZMod p)[X]).degree := by
    have hX3 : (Polynomial.X ^ 3 : (ZMod p)[X]).degree = (3 : ℕ) :=
      Polynomial.degree_X_pow 3
    have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b : (ZMod p)[X]).degree ≤ (1 : ℕ) := by
      refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.degree_mul_le _ _) ?_
        calc (Polynomial.C a : (ZMod p)[X]).degree + (Polynomial.X : (ZMod p)[X]).degree
            ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
          _ = 1 := by simp
      · exact le_trans Polynomial.degree_C_le (by decide)
    exact lt_of_le_of_lt hlin (by rw [hX3]; decide)
  rw [add_assoc]
  exact (Polynomial.monic_X_pow 3).add_of_left h1

theorem swCubic_natDegree {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (swCubic a b).natDegree = 3 := by
  have hlt : (Polynomial.C a * Polynomial.X + Polynomial.C b : (ZMod p)[X]).natDegree <
      (Polynomial.X ^ 3 : (ZMod p)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      omega
    · rw [Polynomial.natDegree_C]; omega
  unfold swCubic
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

theorem swCubic_ne_zero {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    swCubic a b ≠ 0 := by
  intro h
  have hd := swCubic_natDegree a b
  rw [h, Polynomial.natDegree_zero] at hd
  omega

/- Shared definitions imported from `P521Sweep.Defs` (1). -/

theorem swPt_spec {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ hns : (swAffCurve p a b).Nonsingular (swPtX G k) (swPtY G k),
      k • G = WeierstrassCurve.Affine.Point.some (swPtX G k) (swPtY G k) hns := by
  have hne : k • G ≠ 0 := by
    intro h0
    have hdvd : n ∣ k := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  unfold swPtX swPtY affPointX affPointY
  cases hP : k • G with
  | zero => exact absurd hP hne
  | some x y hns => exact ⟨hns, rfl⟩

theorem swPt_equation {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (swPtY G k) ^ 2 = (swPtX G k) ^ 3 + a * (swPtX G k) + b := by
  rcases swPt_spec hord hk1 hkn with ⟨hns, _⟩
  exact swAffCurve_equation_iff.mp hns.1

theorem swPt_neg_eq {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {k : ℕ} (hkn : k < n) :
    (n - k) • G = -(k • G) := by
  have hsum : (n - k) • G + k • G = 0 := by
    rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hkn), ← hord, addOrderOf_nsmul_eq_zero]
  exact eq_neg_of_add_eq_zero_left hsum

theorem swPt_neg_coords {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    swPtX G (n - k) = swPtX G k ∧ swPtY G (n - k) = -(swPtY G k) := by
  rcases swPt_spec hord hk1 hkn with ⟨hns, hP⟩
  rcases swPt_spec hord (by omega : 1 ≤ n - k) (by omega : n - k < n) with ⟨hns', hP'⟩
  have hneg : (n - k) • G = -(k • G) := swPt_neg_eq hord hkn
  rw [hP', hP, WeierstrassCurve.Affine.Point.neg_some] at hneg
  injection hneg with hx hy
  rw [swAffCurve_negY] at hy
  exact ⟨hx, hy⟩

theorem swPt_inj_on_Ico {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {k₁ k₂ : ℕ} (h1 : k₁ < n) (h2 : k₂ < n) (heq : k₁ • G = k₂ • G) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0 : (k₂ - k₁) • G = 0 := by
      have : (k₂ - k₁) • G + k₁ • G = 0 + k₁ • G := by
        rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hlt), zero_add, heq]
      exact add_right_cancel this
    have hdvd : n ∣ (k₂ - k₁) := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · have h0 : (k₁ - k₂) • G = 0 := by
      have : (k₁ - k₂) • G + k₂ • G = 0 + k₂ • G := by
        rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hgt), zero_add, heq]
      exact add_right_cancel this
    have hdvd : n ∣ (k₁ - k₂) := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

theorem swPtY_ne_zero_of_odd_order {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (hodd : Odd n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    swPtY G k ≠ 0 := by
  intro hy0
  rcases swPt_spec hord hk1 hkn with ⟨hns, hP⟩
  have hneg := swPt_neg_coords hord hk1 hkn
  have hnk_eq : (n - k) • G = k • G := by
    rcases swPt_spec hord (by omega : 1 ≤ n - k) (by omega : n - k < n) with ⟨hns', hP'⟩
    rw [hP', hP]
    have hx : swPtX G (n - k) = swPtX G k := hneg.1
    have hy : swPtY G (n - k) = swPtY G k := by rw [hneg.2, hy0, neg_zero]
    congr 1
  have hkeq : n - k = k := swPt_inj_on_Ico hord (by omega) hkn hnk_eq
  rcases hodd with ⟨m, hm⟩
  omega

/-- If two nonzero multiples `k₁ • G` and `k₂ • G` (`1 ≤ k₁, k₂ < n`) share the same `x`-coordinate,
then either `k₁ = k₂` or `k₁ = n - k₂`. -/
theorem swPtX_eq_iff {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {k₁ k₂ : ℕ} (h1a : 1 ≤ k₁) (h1b : k₁ < n) (h2a : 1 ≤ k₂) (h2b : k₂ < n)
    (hx : swPtX G k₁ = swPtX G k₂) :
    k₁ = k₂ ∨ k₁ = n - k₂ := by
  have heq1 := swPt_equation hord h1a h1b
  have heq2 := swPt_equation hord h2a h2b
  rw [hx] at heq1
  have hy2 : (swPtY G k₁) ^ 2 = (swPtY G k₂) ^ 2 := by rw [heq1, heq2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy
  · left
    apply swPt_inj_on_Ico hord h1b h2b
    rcases swPt_spec hord h1a h1b with ⟨hns1, hP1⟩
    rcases swPt_spec hord h2a h2b with ⟨hns2, hP2⟩
    rw [hP1, hP2]
    congr 1
  · right
    apply swPt_inj_on_Ico hord h1b (by omega : n - k₂ < n)
    rcases swPt_spec hord h1a h1b with ⟨hns1, hP1⟩
    rcases swPt_spec hord (by omega : 1 ≤ n - k₂) (by omega : n - k₂ < n) with ⟨hns2, hP2⟩
    have hneg := swPt_neg_coords hord h2a h2b
    rw [hP1, hP2]
    have hx' : swPtX G k₁ = swPtX G (n - k₂) := by rw [hx, hneg.1]
    have hy' : swPtY G k₁ = swPtY G (n - k₂) := by rw [hy, hneg.2]
    congr 1

/-- Every `x`-coordinate occurs on at most `2` nonzero multiples `k • G` (`1 ≤ k < n`). -/
theorem card_filter_swPtX_eq_le_two {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (x₀ : ZMod p) :
    ((Finset.Ico 1 n).filter (fun k => swPtX G k = x₀)).card ≤ 2 := by
  set S := (Finset.Ico 1 n).filter (fun k => swPtX G k = x₀)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨k₀, hk₀⟩
    have hk₀_mem := Finset.mem_filter.mp hk₀
    have hk₀_range := Finset.mem_Ico.mp hk₀_mem.1
    have hsub : S ⊆ {k₀, n - k₀} := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      have hk_range := Finset.mem_Ico.mp hk_mem.1
      have hx : swPtX G k = swPtX G k₀ := hk_mem.2.trans hk₀_mem.2.symm
      rcases swPtX_eq_iff hord hk_range.1 hk_range.2 hk₀_range.1 hk₀_range.2 hx with rfl | rfl
      · simp
      · simp
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- A nonzero univariate polynomial `H ∈ 𝔽_p[X]` vanishes at `swPtX G k` for at most
`2 * H.natDegree` scalars `k ∈ {1, ..., n - 1}`. -/
theorem card_filter_poly_eval_swPtX_le {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {H : (ZMod p)[X]} (hH : H ≠ 0) :
    ((Finset.Ico 1 n).filter (fun k => H.eval (swPtX G k) = 0)).card ≤ 2 * H.natDegree := by
  set S := (Finset.Ico 1 n).filter (fun k => H.eval (swPtX G k) = 0)
  have hmaps : ∀ k ∈ S, swPtX G k ∈ H.roots.toFinset := by
    intro k hk
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hH, Polynomial.IsRoot.def]
    exact (Finset.mem_filter.mp hk).2
  have hcard : S.card ≤ ∑ x₀ ∈ H.roots.toFinset, (S.filter (fun k => swPtX G k = x₀)).card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro k hk
      exact Finset.mem_biUnion.mpr ⟨swPtX G k, hmaps k hk, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  have hfiber : ∀ x₀ ∈ H.roots.toFinset, (S.filter (fun k => swPtX G k = x₀)).card ≤ 2 := by
    intro x₀ _
    refine le_trans (Finset.card_le_card ?_) (card_filter_swPtX_eq_le_two hord x₀)
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk'.1).1, hk'.2⟩
  have hroots : H.roots.toFinset.card ≤ H.natDegree :=
    le_trans (Multiset.toFinset_card_le H.roots) (Polynomial.card_roots' H)
  calc S.card
      ≤ ∑ x₀ ∈ H.roots.toFinset, (S.filter (fun k => swPtX G k = x₀)).card := hcard
    _ ≤ ∑ _x₀ ∈ H.roots.toFinset, 2 := Finset.sum_le_sum hfiber
    _ = H.roots.toFinset.card * 2 := by simp
    _ = 2 * H.roots.toFinset.card := Nat.mul_comm _ _
    _ ≤ 2 * H.natDegree := Nat.mul_le_mul_left 2 hroots

end SharedCurveInfra

/-! ## Section 1 (`[ADVANCE 1]`): Unconditional `6BD` / `3BD` Router Floors, Automatic Polynomial-Wire
Non-Antisymmetry, `[m]`-Degree-Gap Repair, & Concrete `secp256k1` Floors -/

section Advance1SixBDRouter

/-! ### 1A. Short-Weierstrass Bivariate Reduction Modulo `Y² - (X³ + aX + b)` -/

/- Shared definitions imported from `P521Sweep.Defs` (2). -/

theorem sw_eval_reduce_eq {p : ℕ} (a b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p))
    {x y : ZMod p} (hcurve : y ^ 2 = x ^ 3 + a * x + b) :
    MvPolynomial.eval ![x, y] P =
      (swReduceA a b P).eval x + y * (swReduceB a b P).eval x := by
  rw [MvPolynomial.eval_eq', swReduceA, swReduceB, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod : (∏ i : Fin 2, ![x, y] i ^ m i) = x ^ (m 0) * y ^ (m 1) := by
    rw [Fin.prod_univ_two]; rfl
  rw [hprod]
  have hdiv : m 1 = 2 * (m 1 / 2) + m 1 % 2 := (Nat.div_add_mod (m 1) 2).symm
  have hypow : y ^ (m 1) = (x ^ 3 + a * x + b) ^ (m 1 / 2) * y ^ (m 1 % 2) := by
    conv_lhs => rw [hdiv, pow_add, pow_mul, hcurve]
  rw [hypow]
  rcases Nat.mod_two_eq_zero_or_one (m 1) with h0 | h1
  · simp [h0, swCubic_eval, mul_assoc]
  · simp [h1, swCubic_eval]; ring

private theorem natDegree_sum_le_bound {p : ℕ} {α : Type*} (s : Finset α)
    (f : α → (ZMod p)[X]) (B : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h x (Finset.mem_insert_self x s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem swCubic_natDegree_le {p : ℕ} (a b : ZMod p) :
    (swCubic a b).natDegree ≤ 3 := by
  unfold swCubic
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (Polynomial.natDegree_X_pow_le 3) ?_)
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C]
  exact le_trans (Nat.zero_add _).le (le_trans Polynomial.natDegree_X_le (by omega))

theorem sw_two_mul_natDegree_reduceA_le {p : ℕ} (a b : ZMod p)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    2 * (swReduceA a b P).natDegree ≤ 3 * P.totalDegree := by
  have hdeg : (swReduceA a b P).natDegree ≤ 3 * P.totalDegree / 2 := by
    apply natDegree_sum_le_bound
    intro m hm
    split_ifs
    · have hsum : m 0 + m 1 ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
      have h3 : (swCubic a b).natDegree ≤ 3 := swCubic_natDegree_le a b
      have hqpow : ((swCubic a b) ^ (m 1 / 2)).natDegree ≤
          (m 1 / 2) * (swCubic a b).natDegree := Polynomial.natDegree_pow_le
      have hterm : (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
          (swCubic a b) ^ (m 1 / 2)).natDegree ≤ m 0 + 3 * (m 1 / 2) := by
        calc (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
                (swCubic a b) ^ (m 1 / 2)).natDegree
            ≤ (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0)).natDegree +
                ((swCubic a b) ^ (m 1 / 2)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (P.coeff m)).natDegree +
                (Polynomial.X ^ (m 0) : (ZMod p)[X]).natDegree) +
                (m 1 / 2) * (swCubic a b).natDegree :=
              Nat.add_le_add Polynomial.natDegree_mul_le hqpow
          _ ≤ (0 + m 0) + (m 1 / 2) * 3 := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add (Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) 0)
                (Nat.mul_le_mul_left _ h3)
          _ = m 0 + 3 * (m 1 / 2) := by ring
      omega
    · simp
  omega

theorem sw_two_mul_natDegree_reduceB_add_three_le {p : ℕ} (a b : ZMod p)
    (P : MvPolynomial (Fin 2) (ZMod p)) (hB : swReduceB a b P ≠ 0) :
    2 * (swReduceB a b P).natDegree + 3 ≤ 3 * P.totalDegree := by
  have hP_pos : 1 ≤ P.totalDegree := by
    by_contra h0
    have htd0 : P.totalDegree = 0 := by omega
    apply hB
    unfold swReduceB
    refine Finset.sum_eq_zero fun m hm => ?_
    have hsum : m 0 + m 1 ≤ P.totalDegree := by
      have h := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
    have hm1 : m 1 = 0 := by omega
    simp [hm1]
  have hdeg : (swReduceB a b P).natDegree ≤ (3 * P.totalDegree - 3) / 2 := by
    apply natDegree_sum_le_bound
    intro m hm
    split_ifs with hodd
    · have hsum : m 0 + m 1 ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
      have h3 : (swCubic a b).natDegree ≤ 3 := swCubic_natDegree_le a b
      have hqpow : ((swCubic a b) ^ (m 1 / 2)).natDegree ≤
          (m 1 / 2) * (swCubic a b).natDegree := Polynomial.natDegree_pow_le
      have hterm : (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
          (swCubic a b) ^ (m 1 / 2)).natDegree ≤ m 0 + 3 * (m 1 / 2) := by
        calc (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
                (swCubic a b) ^ (m 1 / 2)).natDegree
            ≤ (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0)).natDegree +
                ((swCubic a b) ^ (m 1 / 2)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (P.coeff m)).natDegree +
                (Polynomial.X ^ (m 0) : (ZMod p)[X]).natDegree) +
                (m 1 / 2) * (swCubic a b).natDegree :=
              Nat.add_le_add Polynomial.natDegree_mul_le hqpow
          _ ≤ (0 + m 0) + (m 1 / 2) * 3 := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add (Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) 0)
                (Nat.mul_le_mul_left _ h3)
          _ = m 0 + 3 * (m 1 / 2) := by ring
      omega
    · simp
  omega

theorem swReduceA_one {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    swReduceA a b (1 : MvPolynomial (Fin 2) (ZMod p)) = 1 := by
  unfold swReduceA
  rw [MvPolynomial.support_one]
  simp

theorem swReduceB_one {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    swReduceB a b (1 : MvPolynomial (Fin 2) (ZMod p)) = 0 := by
  unfold swReduceB
  rw [MvPolynomial.support_one]
  simp

theorem swReduceA_C {p : ℕ} (a b c : ZMod p) :
    swReduceA a b (MvPolynomial.C c) = Polynomial.C c := by
  classical
  unfold swReduceA
  have hsub : (MvPolynomial.C c : MvPolynomial (Fin 2) (ZMod p)).support ⊆ {0} := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    simp only [Finset.mem_singleton]
    by_contra hne
    simp [Ne.symm hne] at hm
  rw [Finset.sum_subset hsub (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  simp

theorem swReduceB_C {p : ℕ} (a b c : ZMod p) :
    swReduceB a b (MvPolynomial.C c) = 0 := by
  classical
  unfold swReduceB
  have hsub : (MvPolynomial.C c : MvPolynomial (Fin 2) (ZMod p)).support ⊆ {0} := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    simp only [Finset.mem_singleton]
    by_contra hne
    simp [Ne.symm hne] at hm
  rw [Finset.sum_subset hsub (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  simp

theorem swReduceA_add {p : ℕ} (a b : ZMod p) (P Q : MvPolynomial (Fin 2) (ZMod p)) :
    swReduceA a b (P + Q) = swReduceA a b P + swReduceA a b Q := by
  classical
  unfold swReduceA
  have hsub1 : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  rw [Finset.sum_subset hsub1 (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  have hsubP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hsubQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [Finset.sum_subset hsubP (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  rw [Finset.sum_subset hsubQ (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · have hc : (P + Q).coeff m = P.coeff m + Q.coeff m := by
      rw [AddMonoidAlgebra.coeff_add]; rfl
    rw [hc, map_add]; ring
  · simp

theorem swReduceB_add {p : ℕ} (a b : ZMod p) (P Q : MvPolynomial (Fin 2) (ZMod p)) :
    swReduceB a b (P + Q) = swReduceB a b P + swReduceB a b Q := by
  classical
  unfold swReduceB
  have hsub1 : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  rw [Finset.sum_subset hsub1 (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  have hsubP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hsubQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [Finset.sum_subset hsubP (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  rw [Finset.sum_subset hsubQ (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · have hc : (P + Q).coeff m = P.coeff m + Q.coeff m := by
      rw [AddMonoidAlgebra.coeff_add]; rfl
    rw [hc, map_add]; ring
  · simp

theorem swReduceA_C_mul {p : ℕ} (a b c : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    swReduceA a b (MvPolynomial.C c * P) = Polynomial.C c * swReduceA a b P := by
  classical
  unfold swReduceA
  rw [Finset.mul_sum]
  have hsub : (MvPolynomial.C c * P).support ⊆ P.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_C_mul] at hm
    intro h0; rw [h0, mul_zero] at hm; exact hm rfl
  rw [Finset.sum_subset hsub (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [MvPolynomial.coeff_C_mul, map_mul]; ring
  · simp

theorem swReduceB_C_mul {p : ℕ} (a b c : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    swReduceB a b (MvPolynomial.C c * P) = Polynomial.C c * swReduceB a b P := by
  classical
  unfold swReduceB
  rw [Finset.mul_sum]
  have hsub : (MvPolynomial.C c * P).support ⊆ P.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_C_mul] at hm
    intro h0; rw [h0, mul_zero] at hm; exact hm rfl
  rw [Finset.sum_subset hsub (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [MvPolynomial.coeff_C_mul, map_mul]; ring
  · simp

/-! ### 1B. Theorem 3A — Unconditional `x`-Only Non-Antisymmetric `6BD` / `3BD` Router Floor -/

/- Shared definitions imported from `P521Sweep.Defs` (3). -/

theorem tracePoly_eval_eq {p : ℕ} (a b : ZMod p) (n : ℕ)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) {x y : ZMod p}
    (hcurve : y ^ 2 = x ^ 3 + a * x + b) :
    (tracePoly a b n P Q).eval x =
      MvPolynomial.eval ![x, y] P * MvPolynomial.eval ![x, -y] Q +
      MvPolynomial.eval ![x, -y] P * MvPolynomial.eval ![x, y] Q -
      (n : ZMod p) * MvPolynomial.eval ![x, y] Q * MvPolynomial.eval ![x, -y] Q := by
  have hcurve_neg : (-y) ^ 2 = x ^ 3 + a * x + b := by rw [neg_sq]; exact hcurve
  rw [sw_eval_reduce_eq a b P hcurve, sw_eval_reduce_eq a b Q hcurve_neg,
    sw_eval_reduce_eq a b P hcurve_neg, sw_eval_reduce_eq a b Q hcurve]
  unfold tracePoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_ofNat, swCubic_eval]
  linear_combination
    (2 * (swReduceB a b P).eval x * (swReduceB a b Q).eval x -
      (n : ZMod p) * ((swReduceB a b Q).eval x) ^ 2) * hcurve

theorem tracePoly_natDegree_le {p : ℕ} (a b : ZMod p) (n D : ℕ)
    {P Q : MvPolynomial (Fin 2) (ZMod p)}
    (hP : P.totalDegree ≤ D) (hQ : Q.totalDegree ≤ D) :
    (tracePoly a b n P Q).natDegree ≤ 3 * D := by
  unfold tracePoly
  set PA := swReduceA a b P
  set PB := swReduceB a b P
  set QA := swReduceA a b Q
  set QB := swReduceB a b Q
  have hPA : 2 * PA.natDegree ≤ 3 * D :=
    le_trans (sw_two_mul_natDegree_reduceA_le a b P) (Nat.mul_le_mul_left 3 hP)
  have hQA : 2 * QA.natDegree ≤ 3 * D :=
    le_trans (sw_two_mul_natDegree_reduceA_le a b Q) (Nat.mul_le_mul_left 3 hQ)
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 : (2 * PA - Polynomial.C (n : ZMod p) * QA).natDegree ≤
        max PA.natDegree QA.natDegree := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_ofNat 2, zero_add]
        exact le_max_left _ _
      · refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact le_max_right _ _
    omega
  · by_cases hQB0 : QB = 0
    · simp [hQB0]
    · have hQB : 2 * QB.natDegree + 3 ≤ 3 * D :=
        le_trans (sw_two_mul_natDegree_reduceB_add_three_le a b Q hQB0) (Nat.mul_le_mul_left 3 hQ)
      refine le_trans Polynomial.natDegree_mul_le ?_
      have hleft : (swCubic a b * QB).natDegree ≤ 3 + QB.natDegree :=
        le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_right (swCubic_natDegree_le a b) _)
      by_cases hPB0 : PB = 0
      · have hright : (2 * PB - Polynomial.C (n : ZMod p) * QB).natDegree ≤ QB.natDegree := by
          rw [hPB0, mul_zero, zero_sub, Polynomial.natDegree_neg]
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, zero_add]
        omega
      · have hPB : 2 * PB.natDegree + 3 ≤ 3 * D :=
          le_trans (sw_two_mul_natDegree_reduceB_add_three_le a b P hPB0) (Nat.mul_le_mul_left 3 hP)
        have hright : (2 * PB - Polynomial.C (n : ZMod p) * QB).natDegree ≤
            max PB.natDegree QB.natDegree := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · refine le_trans Polynomial.natDegree_mul_le ?_
            rw [Polynomial.natDegree_ofNat 2, zero_add]
            exact le_max_left _ _
          · refine le_trans Polynomial.natDegree_mul_le ?_
            rw [Polynomial.natDegree_C, zero_add]
            exact le_max_right _ _
        omega

/-- Every point `k • G` routed to bucket `j` by an exact `x`-only `RoutedRatBank` is a root of
`tracePoly a b n (bank.num j) (bank.den j)` evaluated at `swPtX G k`. -/
theorem tracePoly_eval_eq_zero_of_exact_xonly {p B n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {bank : RoutedRatBank p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP G n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    let j := bank.route (swPtX G k, swPtY G k)
    (tracePoly a b n (bank.num j) (bank.den j)).eval (swPtX G k) = 0 := by
  dsimp only
  set x := swPtX G k
  set y := swPtY G k
  set j := bank.route (x, y)
  have hcurve : y ^ 2 = x ^ 3 + a * x + b := swPt_equation hord hk1 hkn
  have hneg := swPt_neg_coords hord hk1 hkn
  have hk_exact := hexact k hk1 hkn
  have hnk_exact := hexact (n - k) (by omega) (by omega)
  have hroute_neg : bank.route (swPtX G (n - k), swPtY G (n - k)) = j := by
    rw [hneg.1, hneg.2]
    exact (hxonly x y).symm
  rw [hroute_neg, hneg.1, hneg.2] at hnk_exact
  rw [tracePoly_eval_eq a b n (bank.num j) (bank.den j) hcurve]
  rw [hk_exact.2, hnk_exact.2]
  have hcast : ((n - k : ℕ) : ZMod p) = (n : ZMod p) - (k : ZMod p) :=
    Nat.cast_sub (le_of_lt hkn)
  rw [hcast]
  ring

/-- **`[ADVANCE 1]` — Theorem 3A (Per-Bucket `6D` Cap):** Every non-`n`-antisymmetric bucket of an
exact `x`-only `RoutedRatBank` of degree `≤ D` holds at most `6 * D` curve points. -/
theorem xonly_non_antisym_bucket_card_le {p B n D : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {bank : RoutedRatBank p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP G n)
    (hdeg : bank.BranchDegreeLe D)
    {j : Fin B}
    (htrace : tracePoly a b n (bank.num j) (bank.den j) ≠ 0) :
    ((Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j)).card ≤ 6 * D := by
  have hsub :
      (Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j) ⊆
      (Finset.Ico 1 n).filter (fun k =>
        (tracePoly a b n (bank.num j) (bank.den j)).eval (swPtX G k) = 0) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hr := Finset.mem_Ico.mp hk'.1
    refine Finset.mem_filter.mpr ⟨hk'.1, ?_⟩
    have hz := tracePoly_eval_eq_zero_of_exact_xonly hord hxonly hexact hr.1 hr.2
    rwa [hk'.2] at hz
  have h1 := Finset.card_le_card hsub
  have h2 := card_filter_poly_eval_swPtX_le hord htrace
  have h3 := tracePoly_natDegree_le a b n D (hdeg j).1 (hdeg j).2
  omega

/-- **`[ADVANCE 1]` — Theorem 3A (Polynomial-Branch `3D` Per-Bucket Cap):** When `bank.den j = 1`
(polynomial/affine branch), every non-`n`-antisymmetric bucket holds at most `3 * D` curve points. -/
theorem xonly_non_antisym_poly_bucket_card_le {p B n D : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {bank : RoutedRatBank p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP G n)
    (hdeg : bank.BranchDegreeLe D)
    {j : Fin B} (hden1 : bank.den j = 1)
    (htrace : tracePoly a b n (bank.num j) (bank.den j) ≠ 0) :
    ((Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j)).card ≤ 3 * D := by
  have hsub :
      (Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j) ⊆
      (Finset.Ico 1 n).filter (fun k =>
        (tracePoly a b n (bank.num j) (bank.den j)).eval (swPtX G k) = 0) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hr := Finset.mem_Ico.mp hk'.1
    refine Finset.mem_filter.mpr ⟨hk'.1, ?_⟩
    have hz := tracePoly_eval_eq_zero_of_exact_xonly hord hxonly hexact hr.1 hr.2
    rwa [hk'.2] at hz
  have h1 := Finset.card_le_card hsub
  have h2 := card_filter_poly_eval_swPtX_le hord htrace
  have htp : tracePoly a b n (bank.num j) (bank.den j) =
      2 * swReduceA a b (bank.num j) - Polynomial.C (n : ZMod p) := by
    unfold tracePoly
    rw [hden1, swReduceA_one, swReduceB_one]
    simp
  have hdeg_tp : 2 * (tracePoly a b n (bank.num j) (bank.den j)).natDegree ≤ 3 * D := by
    rw [htp]
    have hPA := le_trans (sw_two_mul_natDegree_reduceA_le a b (bank.num j))
      (Nat.mul_le_mul_left 3 (hdeg j).1)
    have hsub_deg : (2 * swReduceA a b (bank.num j) - Polynomial.C (n : ZMod p)).natDegree ≤
        (swReduceA a b (bank.num j)).natDegree := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_ofNat 2, zero_add]
    omega
  omega

/-- **`[ADVANCE 1]` — Theorem 3A (Unconditional `x`-Only Non-Antisymmetric `6 B D` Floor):**
Any exact `x`-only `RoutedRatBank(p, B)` of branch degree `≤ D` whose used branches are not
identically `n`-antisymmetric satisfies `n - 1 ≤ 6 * B * D`. -/
theorem xonly_non_antisym_rat_bank_floor {p B n D : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {bank : RoutedRatBank p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP G n)
    (hdeg : bank.BranchDegreeLe D)
    (hno_antisym : ∀ j : Fin B, bank.IsUsedBucket G n j →
      tracePoly a b n (bank.num j) (bank.den j) ≠ 0) :
    n - 1 ≤ 6 * B * D := by
  have hpart : (Finset.Ico 1 n).card =
      ∑ j : Fin B, ((Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  have hcard_ico : (Finset.Ico 1 n).card = n - 1 := by simp
  rw [← hcard_ico, hpart]
  calc ∑ j : Fin B, ((Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j)).card
      ≤ ∑ _j : Fin B, 6 * D := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hused : bank.IsUsedBucket G n j
        · exact xonly_non_antisym_bucket_card_le hord hxonly hexact hdeg (hno_antisym j hused)
        · have hemp : (Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro k hk hr
            have hrange := Finset.mem_Ico.mp hk
            exact hused ⟨k, hrange.1, hrange.2, hr⟩
          rw [hemp]; simp
    _ = B * (6 * D) := by simp
    _ = 6 * B * D := by ring

/-- **`[ADVANCE 1]` — Theorem 3A (Unconditional `x`-Only Non-Antisymmetric `3 B D` Polynomial Floor):**
When every branch is polynomial (`den j = 1`), `n - 1 ≤ 3 * B * D`. -/
theorem xonly_non_antisym_poly_bank_floor {p B n D : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {bank : RoutedRatBank p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP G n)
    (hdeg : bank.BranchDegreeLe D)
    (hpoly : ∀ j : Fin B, bank.den j = 1)
    (hno_antisym : ∀ j : Fin B, bank.IsUsedBucket G n j →
      tracePoly a b n (bank.num j) (bank.den j) ≠ 0) :
    n - 1 ≤ 3 * B * D := by
  have hpart : (Finset.Ico 1 n).card =
      ∑ j : Fin B, ((Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  have hcard_ico : (Finset.Ico 1 n).card = n - 1 := by simp
  rw [← hcard_ico, hpart]
  calc ∑ j : Fin B, ((Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j)).card
      ≤ ∑ _j : Fin B, 3 * D := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hused : bank.IsUsedBucket G n j
        · exact xonly_non_antisym_poly_bucket_card_le hord hxonly hexact hdeg (hpoly j)
            (hno_antisym j hused)
        · have hemp : (Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro k hk hr
            have hrange := Finset.mem_Ico.mp hk
            exact hused ⟨k, hrange.1, hrange.2, hr⟩
          rw [hemp]; simp
    _ = B * (3 * D) := by simp
    _ = 3 * B * D := by ring

/-! ### 1C. Corollary 3B — Automatic Non-Antisymmetry for Single Shared Polynomial Wire -/

/- Shared definitions imported from `P521Sweep.Defs` (4). -/

theorem SharedPolyWireCircuit.toRatBank_branchDegreeLe {p B : ℕ}
    (C : SharedPolyWireCircuit p B) :
    C.toRatBank.BranchDegreeLe C.wire.totalDegree := by
  intro j
  constructor
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]

/-- Degree parity kills leading-term cancellation in `A² - g·C²`: whenever `deg A ≥ 1` and
`deg g = 3`, `A² - g·C² ≠ 0` and `(A² - g·C²).natDegree > A.natDegree`. -/
theorem norm_poly_natDegree_gt {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {A Cw : (ZMod p)[X]} (hA : 1 ≤ A.natDegree) :
    A ^ 2 - swCubic a b * Cw ^ 2 ≠ 0 ∧
      A.natDegree < (A ^ 2 - swCubic a b * Cw ^ 2).natDegree := by
  have hA0 : A ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hA; omega
  have hg3 : (swCubic a b).natDegree = 3 := swCubic_natDegree a b
  have hg0 : swCubic a b ≠ 0 := swCubic_ne_zero a b
  have hA2_ne : A ^ 2 ≠ 0 := pow_ne_zero 2 hA0
  have hA2_deg : (A ^ 2).natDegree = 2 * A.natDegree := by
    rw [Polynomial.natDegree_pow]
  by_cases hC0 : Cw = 0
  · subst hC0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    exact ⟨hA2_ne, by rw [hA2_deg]; omega⟩
  · have hC2_ne : Cw ^ 2 ≠ 0 := pow_ne_zero 2 hC0
    have hT_ne : swCubic a b * Cw ^ 2 ≠ 0 := mul_ne_zero hg0 hC2_ne
    have hT_deg : (swCubic a b * Cw ^ 2).natDegree = 3 + 2 * Cw.natDegree := by
      rw [Polynomial.natDegree_mul hg0 hC2_ne, hg3, Polynomial.natDegree_pow]
    have hne_deg : (A ^ 2).natDegree ≠ (swCubic a b * Cw ^ 2).natDegree := by
      rw [hA2_deg, hT_deg]; omega
    rcases lt_or_gt_of_ne hne_deg with hlt | hgt
    · have hd : (A ^ 2 - swCubic a b * Cw ^ 2).natDegree = (swCubic a b * Cw ^ 2).natDegree := by
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
        · rw [Polynomial.natDegree_neg]
        · rw [Polynomial.natDegree_neg]; exact hlt
      refine ⟨?_, by rw [hd, hT_deg]; omega⟩
      intro hz; rw [hz, Polynomial.natDegree_zero, hT_deg] at hd; omega
    · have hd : (A ^ 2 - swCubic a b * Cw ^ 2).natDegree = (A ^ 2).natDegree := by
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        rw [Polynomial.natDegree_neg]; exact hgt
      refine ⟨?_, by rw [hd, hA2_deg]; omega⟩
      intro hz; rw [hz, Polynomial.natDegree_zero, hA2_deg] at hd; omega

/-- Linear independence of `{1, A, A² - g·C²}` in `𝔽_p[X]` whenever `deg A ≥ 1`. -/
theorem poly_one_A_norm_linear_indep {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {A Cw : (ZMod p)[X]} (hA : 1 ≤ A.natDegree)
    {α β γ : ZMod p} (hnz : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) :
    Polynomial.C α * (A ^ 2 - swCubic a b * Cw ^ 2) + Polynomial.C β * A + Polynomial.C γ ≠ 0 := by
  have hA0 : A ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hA; omega
  rcases norm_poly_natDegree_gt (a := a) (b := b) (Cw := Cw) hA with ⟨hN0, hNgt⟩
  set N := A ^ 2 - swCubic a b * Cw ^ 2
  by_cases hα : α = 0
  · subst hα
    simp only [map_zero, zero_mul, zero_add]
    by_cases hβ : β = 0
    · subst hβ
      simp only [map_zero, zero_mul, zero_add]
      have hγ : γ ≠ 0 := by tauto
      exact Polynomial.C_ne_zero.mpr hγ
    · intro hz
      have hdeg_bA : (Polynomial.C β * A).natDegree = A.natDegree := by
        rw [Polynomial.natDegree_C_mul hβ]
      have hlt : (Polynomial.C γ).natDegree < (Polynomial.C β * A).natDegree := by
        rw [Polynomial.natDegree_C, hdeg_bA]; omega
      have hd := Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
      rw [hz, Polynomial.natDegree_zero, hdeg_bA] at hd
      omega
  · intro hz
    have hdeg_aN : (Polynomial.C α * N).natDegree = N.natDegree := by
      rw [Polynomial.natDegree_C_mul hα]
    have hdeg_rest : (Polynomial.C β * A + Polynomial.C γ).natDegree ≤ A.natDegree := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
      · rw [Polynomial.natDegree_C]; omega
    have hlt : (Polynomial.C β * A + Polynomial.C γ).natDegree <
        (Polynomial.C α * N).natDegree := by
      rw [hdeg_aN]; exact lt_of_le_of_lt hdeg_rest hNgt
    rw [add_assoc] at hz
    have hd := Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
    rw [hz, Polynomial.natDegree_zero, hdeg_aN] at hd
    omega

/-- **`[ADVANCE 1]` — Corollary 3B (Automatic Non-Antisymmetry):**
For an exact `x`-only single-shared-polynomial-wire Möbius circuit on an odd-order curve (`n ≤ p`,
`p ≥ 5`), if the wire's even part `A(X) = swReduceA a b wire` is nonconstant (`deg A ≥ 1`), then
**every used bucket is automatically non-`n`-antisymmetric** (`tracePoly ≠ 0`). -/
theorem shared_poly_wire_trace_ne_zero_auto {p B n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a_c b_c : ZMod p} {G : (swAffCurve p a_c b_c).Point}
    (hord : addOrderOf G = n) (hodd : Odd n) (hnp : n ≤ p)
    {C : SharedPolyWireCircuit p B}
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP G n)
    (hA_nonconst : 1 ≤ (swReduceA a_c b_c C.wire).natDegree)
    {j : Fin B} (hused : C.toRatBank.IsUsedBucket G n j) :
    tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j) ≠ 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  -- Step 1: Exactness on an opposite pair (x₀, ±y₀) forces a_j d_j - b_j c_j ≠ 0
  rcases hused with ⟨k₀, hk₀1, hk₀n, hroute₀⟩
  have hk_ex := hexact k₀ hk₀1 hk₀n
  have hnk_ex := hexact (n - k₀) (by omega) (by omega)
  have hneg := swPt_neg_coords hord hk₀1 hk₀n
  have hroute_neg : C.route (swPtX G (n - k₀), swPtY G (n - k₀)) = j := by
    rw [hneg.1, hneg.2]; exact (hxonly _ _).symm.trans hroute₀
  change C.route _ = j at hroute₀
  dsimp only [RoutedRatBank.SolvesExactECDLP, SharedPolyWireCircuit.toRatBank] at hk_ex hnk_ex
  rw [hroute₀] at hk_ex
  rw [hroute_neg] at hnk_ex
  have hk_ne_nk : (k₀ : ZMod p) ≠ ((n - k₀ : ℕ) : ZMod p) := by
    intro heq
    have hval1 : (k₀ : ZMod p).val = k₀ := ZMod.val_natCast_of_lt (by omega)
    have hval2 : ((n - k₀ : ℕ) : ZMod p).val = n - k₀ := ZMod.val_natCast_of_lt (by omega)
    have hnat : k₀ = n - k₀ := hval1.symm.trans ((congrArg ZMod.val heq).trans hval2)
    rcases hodd with ⟨m, hm⟩
    omega
  have hdet_ne : C.coeffA j * C.coeffD j - C.coeffB j * C.coeffC j ≠ 0 := by
    intro hdet0
    set w1 := MvPolynomial.eval ![swPtX G k₀, swPtY G k₀] C.wire
    set w2 := MvPolynomial.eval ![swPtX G (n - k₀), swPtY G (n - k₀)] C.wire
    have h1 : C.coeffC j + C.coeffA j * w1 = (k₀ : ZMod p) * (C.coeffD j + C.coeffB j * w1) := by
      simpa [w1] using hk_ex.2
    have h2 : C.coeffC j + C.coeffA j * w2 =
        ((n - k₀ : ℕ) : ZMod p) * (C.coeffD j + C.coeffB j * w2) := by
      simpa [w2] using hnk_ex.2
    have hd1 : C.coeffD j + C.coeffB j * w1 ≠ 0 := by simpa [w1] using hk_ex.1
    have hd2 : C.coeffD j + C.coeffB j * w2 ≠ 0 := by simpa [w2] using hnk_ex.1
    have hcross : ((k₀ : ZMod p) - ((n - k₀ : ℕ) : ZMod p)) *
        (C.coeffD j + C.coeffB j * w1) * (C.coeffD j + C.coeffB j * w2) = 0 := by
      linear_combination (C.coeffD j + C.coeffB j * w2) * h1.symm
        - (C.coeffD j + C.coeffB j * w1) * h2.symm
        + (w1 - w2) * hdet0
    rcases mul_eq_zero.mp hcross with hkl | hd2'
    · rcases mul_eq_zero.mp hkl with hk0 | hd1'
      · exact hk_ne_nk (sub_eq_zero.mp hk0)
      · exact hd1 hd1'
    · exact hd2 hd2'
  -- Step 2: Expand tracePoly as α(A² - g·C_w²) + β·A + γ with (α, β, γ) ≠ (0, 0, 0)
  set A := swReduceA a_c b_c C.wire
  set Cw := swReduceB a_c b_c C.wire
  set aj := C.coeffA j
  set bj := C.coeffB j
  set cj := C.coeffC j
  set dj := C.coeffD j
  set α := bj * (2 * aj - (n : ZMod p) * bj)
  set β := 2 * (aj * dj + bj * cj - (n : ZMod p) * bj * dj)
  set γ := dj * (2 * cj - (n : ZMod p) * dj)
  have htrace_eq : tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j) =
      Polynomial.C α * (A ^ 2 - swCubic a_c b_c * Cw ^ 2) + Polynomial.C β * A + Polynomial.C γ := by
    unfold tracePoly
    dsimp only [SharedPolyWireCircuit.toRatBank]
    simp only [swReduceA_add, swReduceA_C, swReduceA_C_mul,
        swReduceB_add, swReduceB_C, swReduceB_C_mul, zero_add,
        α, β, γ, map_mul, map_sub, map_add, map_ofNat, A, Cw, aj, bj, cj, dj]
    ring
  have hnz : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hα0, hβ0, hγ0⟩
    by_cases hbj : bj = 0
    · by_cases hdj : dj = 0
      · exact hdet_ne (by simp [hbj, hdj])
      · have h2ad : 2 * aj * dj = 0 := by
          have hβ' : 2 * (aj * dj + bj * cj - (n : ZMod p) * bj * dj) = 0 := hβ0
          rw [hbj] at hβ'
          linear_combination hβ'
        have haj : aj = 0 := by
          rcases mul_eq_zero.mp h2ad with h2a | hd'
          · exact (mul_eq_zero.mp h2a).resolve_left h2ne
          · exact absurd hd' hdj
        exact hdet_ne (by simp [hbj, haj])
    · by_cases hdj : dj = 0
      · have h2bc : 2 * bj * cj = 0 := by
          have hβ' : 2 * (aj * dj + bj * cj - (n : ZMod p) * bj * dj) = 0 := hβ0
          rw [hdj] at hβ'
          linear_combination hβ'
        have hcj : cj = 0 := by
          rcases mul_eq_zero.mp h2bc with h2b | hc'
          · exact absurd ((mul_eq_zero.mp h2b).resolve_left h2ne) hbj
          · exact hc'
        exact hdet_ne (by simp [hdj, hcj])
      · have h1 : 2 * aj - (n : ZMod p) * bj = 0 := (mul_eq_zero.mp hα0).resolve_left hbj
        have h2 : 2 * cj - (n : ZMod p) * dj = 0 := (mul_eq_zero.mp hγ0).resolve_left hdj
        have h2det : 2 * (aj * dj - bj * cj) = 0 := by
          linear_combination dj * h1 - bj * h2
        exact hdet_ne ((mul_eq_zero.mp h2det).resolve_left h2ne)
  rw [htrace_eq]
  exact poly_one_A_norm_linear_indep hA_nonconst hnz

/-- **`[ADVANCE 1]` — Corollary 3B (Unconditional `6 B D_w` Floor for Möbius Combiners of a Single
Shared Polynomial Wire):** Zero trace-exclusion assumption needed when `deg A ≥ 1`. -/
theorem xonly_shared_poly_wire_mobius_floor {p B n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a_c b_c : ZMod p} {G : (swAffCurve p a_c b_c).Point}
    (hord : addOrderOf G = n) (hodd : Odd n) (hnp : n ≤ p)
    {C : SharedPolyWireCircuit p B}
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP G n)
    (hA_nonconst : 1 ≤ (swReduceA a_c b_c C.wire).natDegree) :
    n - 1 ≤ 6 * B * C.wire.totalDegree := by
  exact xonly_non_antisym_rat_bank_floor hord hxonly hexact C.toRatBank_branchDegreeLe
    (fun _ hused => shared_poly_wire_trace_ne_zero_auto hp5 hord hodd hnp hxonly hexact
      hA_nonconst hused)

/-- **`[ADVANCE 1]` — Corollary 3B (Exact `2 B · deg A` Affine Bound for a Single Shared
Polynomial Wire):** When all combiners are affine (`b_j = 0, d_j = 1`) and `deg A ≥ 1`, every used
bucket holds at most `2 * (swReduceA a_c b_c C.wire).natDegree` points, forcing
`n - 1 ≤ 2 * B * (swReduceA a_c b_c C.wire).natDegree` (and hence `n - 1 ≤ 3 * B * C.wire.totalDegree`). -/
theorem xonly_shared_poly_wire_affine_degA_floor {p B n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a_c b_c : ZMod p} {G : (swAffCurve p a_c b_c).Point}
    (hord : addOrderOf G = n) (hodd : Odd n) (hnp : n ≤ p)
    {C : SharedPolyWireCircuit p B}
    (haff : C.IsAffine)
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP G n)
    (hA_nonconst : 1 ≤ (swReduceA a_c b_c C.wire).natDegree) :
    n - 1 ≤ 2 * B * (swReduceA a_c b_c C.wire).natDegree := by
  have hpart : (Finset.Ico 1 n).card =
      ∑ j : Fin B,
        ((Finset.Ico 1 n).filter (fun k => C.route (swPtX G k, swPtY G k) = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext k; simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  have hcard_ico : (Finset.Ico 1 n).card = n - 1 := by simp
  rw [← hcard_ico, hpart]
  calc ∑ j : Fin B,
          ((Finset.Ico 1 n).filter (fun k => C.route (swPtX G k, swPtY G k) = j)).card
      ≤ ∑ _j : Fin B, 2 * (swReduceA a_c b_c C.wire).natDegree := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hused : C.toRatBank.IsUsedBucket G n j
        · have htr := shared_poly_wire_trace_ne_zero_auto hp5 hord hodd hnp hxonly hexact
            hA_nonconst hused
          rcases haff j with ⟨hb0, hd1⟩
          have htp : tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j) =
              Polynomial.C (2 * C.coeffA j) * swReduceA a_c b_c C.wire +
                Polynomial.C (2 * C.coeffC j - (n : ZMod p)) := by
            unfold tracePoly
            dsimp only [SharedPolyWireCircuit.toRatBank]
            rw [hb0, hd1, map_zero, zero_mul, add_zero, map_one,
                swReduceA_one, swReduceB_one, swReduceA_add, swReduceA_C, swReduceA_C_mul]
            simp only [map_mul, map_sub, map_ofNat]
            ring
          have hdeg_tp : (tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j)).natDegree ≤
              (swReduceA a_c b_c C.wire).natDegree := by
            rw [htp]
            refine le_trans (Polynomial.natDegree_add_le _ _)
              (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
            refine le_trans Polynomial.natDegree_mul_le ?_
            rw [Polynomial.natDegree_C, zero_add]
          have hsub :
              (Finset.Ico 1 n).filter (fun k => C.route (swPtX G k, swPtY G k) = j) ⊆
              (Finset.Ico 1 n).filter (fun k =>
                (tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j)).eval
                  (swPtX G k) = 0) := by
            intro k hk
            have hk' := Finset.mem_filter.mp hk
            have hr := Finset.mem_Ico.mp hk'.1
            refine Finset.mem_filter.mpr ⟨hk'.1, ?_⟩
            have hz := tracePoly_eval_eq_zero_of_exact_xonly hord hxonly hexact hr.1 hr.2
            change (tracePoly a_c b_c n (C.toRatBank.num (C.route (swPtX G k, swPtY G k)))
              (C.toRatBank.den (C.route (swPtX G k, swPtY G k)))).eval (swPtX G k) = 0 at hz
            rwa [hk'.2] at hz
          calc ((Finset.Ico 1 n).filter (fun k => C.route (swPtX G k, swPtY G k) = j)).card
              ≤ ((Finset.Ico 1 n).filter (fun k =>
                  (tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j)).eval
                    (swPtX G k) = 0)).card := Finset.card_le_card hsub
            _ ≤ 2 * (tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j)).natDegree :=
                card_filter_poly_eval_swPtX_le hord htr
            _ ≤ 2 * (swReduceA a_c b_c C.wire).natDegree := Nat.mul_le_mul_left 2 hdeg_tp
        · have hemp : (Finset.Ico 1 n).filter (fun k => C.route (swPtX G k, swPtY G k) = j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro k hk hr
            have hrange := Finset.mem_Ico.mp hk
            exact hused ⟨k, hrange.1, hrange.2, hr⟩
          rw [hemp]; simp
    _ = B * (2 * (swReduceA a_c b_c C.wire).natDegree) := by simp
    _ = 2 * B * (swReduceA a_c b_c C.wire).natDegree := by ring

/-- **`[ADVANCE 1]` — Corollary 3B (Sharper `3 B D_w` Floor for Affine Combiners of a
Single Shared Polynomial Wire):** Zero trace-exclusion assumption needed when `deg A ≥ 1`. -/
theorem xonly_shared_poly_wire_affine_floor {p B n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a_c b_c : ZMod p} {G : (swAffCurve p a_c b_c).Point}
    (hord : addOrderOf G = n) (hodd : Odd n) (hnp : n ≤ p)
    {C : SharedPolyWireCircuit p B}
    (haff : C.IsAffine)
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP G n)
    (hA_nonconst : 1 ≤ (swReduceA a_c b_c C.wire).natDegree) :
    n - 1 ≤ 3 * B * C.wire.totalDegree := by
  have hden1 : ∀ j : Fin B, C.toRatBank.den j = 1 := by
    intro j
    rcases haff j with ⟨hb0, hd1⟩
    simp [SharedPolyWireCircuit.toRatBank, hb0, hd1]
  exact xonly_non_antisym_poly_bank_floor hord hxonly hexact C.toRatBank_branchDegreeLe hden1
    (fun _ hused => shared_poly_wire_trace_ne_zero_auto hp5 hord hodd hnp hxonly hexact
      hA_nonconst hused)



end Advance1SixBDRouter

end P521Sweep
