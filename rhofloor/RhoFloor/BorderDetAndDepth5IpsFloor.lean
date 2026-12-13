module

public import RhoFloor.VpVnpBooleanAndIpsFenceFloor
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Wave 40B (Sketch 63): `openai/math` [108] ($\Omega(n^3)$ Border Determinantal LB) &
  [135] (Homogeneous Depth-5 $n^{\Theta(\sqrt{n})}$) — Characteristic-2 & `x_i² = x_i`
  Survival vs. Collapse, Sign-Flip `Det`/`Depth-5` `IPS_LIN`, and Unconditional
  Exponential Any-Order `roABP-IPS_LIN` Over `𝔽₂`

This module formalizes all core theorems, exact collapses, and proof-complexity payoffs
of Sketch 63 with `0 sorry`, `0 native_decide`, and standard Lean axioms
`[propext, Classical.choice, Quot.sound]`:

## Architecture

1. **Section 1 — Universal Characteristic-Free Mignon–Ressayre Hessian Bound, Char-2 `HC₄`
   Separation, and `openai/math` [108] Engine + Char-2 / Boolean-Ideal Collapses:**
   * `hessianMatrix`: formal second-derivative matrix `eval a (pderiv i (pderiv j f))`.
   * `hessian_diag_eq_zero_of_char_two` & `hessian_isSymm`: over every ring of characteristic `2`,
     every Hessian is alternating (symmetric with identically zero diagonal).
   * `hessian_affinePullback` & `mignon_ressayre_hessian_lb_any_field`: proves
     `(hessianMatrix f a).rank ≤ 2 * n` at every zero `eval a f = 0` of any `n × n` affine
     determinant over **EVERY field `K` (including `ZMod 2`!)**.
   * `hc4_exact_det_lb_f2`: using the explicit `9`-edge zero `hc4ZeroWitness` (`K_4` minus
     `0 → 1 → 2 → 3`), proves `eval hc4ZeroWitness (hcPolyF2 4) = 0` and certifies an explicit
     `12 × 12` inverse of its Hessian over `ZMod 2`, proving **`6 ≤ n`** for every exact
     determinantal representation of `hcPolyF2 4` over `𝔽₂` (strictly exceeding
     `dc_{𝔽₂}(permPolyF2 4) = dc_{𝔽₂}(detPolyF2 4) = 4`!).
   * `gadgetH108_table_int` & `gadgetH108_collapses_f2`: formalizes `[108]` Prop. 3.1's `3 × 3`
     equality gadget `H`, proving all 16 boundary permanent values (`-2`, `-2w`, and `14` zeros)
     over every `CommRing R` AND total collapse to `0` over `ZMod 2`.
   * `bezout108_le_two_pow_mul_choose` & `bezout108_beats_mignon_ressayre_d5_r4`: proves `[108]`
     Prop. 8.3's multihomogeneous Bézout upper bound `B(n, h) ≤ 2^h * (2n - 1).choose (h + 1)` and
     certifies `d = 5, r = 4, n = 4` (`95 < 108`), beating both degree (`4`) and Mignon–Ressayre (`3`).
   * **Exact Char-2 Collapses of `[108]`:** `fermat_pow2_char2_det_collapse` (`dc_{𝔽₂}(∑ X_i^{2^t}) ≤ 2^t`
     independent of `d`!) and `smooth_fermat_cubic_char2_polar_collapse` (`G = ∑ X_i³` is smooth
     in char `2` yet has `hessianMatrix G a = 0` and `∇(∂_w G) = 0` identically, killing Lemma 8.1!).
   * **Exact Boolean-Ideal (`⟨x_i² - x_i⟩`) Collapses:** `multilinear_hom_deg_ge_three_singular_at_axes`
     (every multilinear homogeneous form of degree `r ≥ 3` is singular at every coordinate axis!),
     `zeroOne_cube_kills_grad_and_hessian` (for every `{0,1}`-valued polynomial over EVERY ring,
     `f ^ 3` satisfies `BoolEquiv (f ^ 3) f`, `dc(f ^ 3) ≤ 3 * dc(f)`, and `∇(f ^ 3) = 0, H_{f^3} = 0`
     at every zero!), and `detPoly_sub_one_hessian_rank_ge` (`dc(det_n - 1) ≥ n² / 2` over char ≠ 2
     and `n²/2` for even `n` over `ZMod 2`!).

2. **Section 2 — `openai/math` [135] Depth-5 Differentiation–Multiplication Engine, Char-2 Rank
   Drop & Hasse Obstruction, and Homogeneous Degree-`n` Boolean Survival Cliff:**
   * `diffMulOp` & `diffMulOp_mul`: formalizes `[135]`'s operator `Q(∂_V, U)` over ANY commutative
     ring `R` and proves `diffMulOp (P * Q) = (diffMulOp P).comp (diffMulOp Q)` (showing Prop. 3.1
     is 100% characteristic-free!).
   * `diffMulOp_kills_frobenius_square_f2`, `imm32_ml_mod2_kernel_witness` (exact squarefree
     `0/1`-matrix mod-2 kernel vector `p = x₀ x₁ y₂ + x₁ x₂ y₀ + x₂ x₀ y₁` on `IMM(3, 2)` giving
     `F(p) = 0` over `ZMod 2` vs `F(p) ≠ 0` over `ℚ`!), and `hasse_not_multiplicative_char2`
     (`D^(1) ∘ D^(1) (X²) = 0 ≠ 1 = D^(2)(X²)` over `ZMod 2`, breaking `[135]` Lemma 3.2!).
   * `hom_deg3_bool_ghost` (`x₀² x₁ - x₀ x₁²` is nonzero, homogeneous of degree `3`, and vanishes
     on `{0, 1}^V`), `hom_boolEquiv_multilin_coeff_eq` (exact alternating inclusion–exclusion proof
     that any two degree-`n` homogeneous `BoolEquiv` polynomials have identical degree-`n`
     multilinear coefficients!), and `diffMulOpML_immune_to_hom_bool_ghost` (proving the
     multilinear-truncated `[135]` operator `F^{ml}` is 100% immune to degree-`n` homogeneous ghosts!).

3. **Section 3 — Functional `IPS_LIN` Transfer (`Sign-Flip` Extraction for `Det`/`Depth-5`) &
   Unconditional Exponential Any-Order `roABP-IPS_LIN` Lower Bound Over `𝔽₂`:**
   * `signFlipAxiom`, `signFlip_unsat`, and `signFlip_ipsLin_extracts_target_initial_form`: proves
     that for ANY `0/1`-coefficient homogeneous multilinear polynomial `P` of degree `d ≥ 1` (such as
     `perm_m` or `IMM_{n,n}`!), the single unsatisfiable axiom `F(X, y) = (1 - 2y) M - P(X)` forces
     every semantically multilinear `IPS_LIN` cofactor `g` specialized at `y = 2⁻¹` to satisfy
     `homogeneousComponent j g_half = 0` for ALL `j < d` (including constant term `j = 0`!) and
     `homogeneousComponent d g_half = C ((M ^ 2 - 1)⁻¹) * P`!
   * `allOnesSubOne_sq_eq_one_f2` & `allOnesSubOne_rank_f2`: proves `(J_{2^m} - I_{2^m})² = I_{2^m}`
     over `ZMod 2` for every `m ≥ 1`, hence `rank_{𝔽₂}(J_{2^m} - I_{2^m}) = 2 ^ m`!
   * `splitEq_roabp_ipsLin_lb_f2` & `orderOblivious_roabp_ipsLin_exp_lb_f2`: proves an
     **unconditional exponential `2 ^ m ≤ 2 * m * w` any-order `roABP-IPS_LIN` width lower bound
     OVER `𝔽₂`** (100% immune to `x_i² = x_i` ghosts, arbitrary cofactor degree, arbitrary `G₀`
     cofactor, and ZERO single-axiom degeneracy!) for our complete-graph selector split system!
   * `tseitinWitness_collapse_width_two`: honest control proving that naive one-hot Tseitin witness
     introduction collapses the `IPS_LIN` refutation to width `≤ 2`, demonstrating why pure-CNF
     `roABP-IPS_LIN` requires monotone span programs (`arXiv:2605.04544`).
-/

@[expose] public section

namespace RhoFloor.BorderDetAndDepth5IpsFloor

open Finset MvPolynomial Matrix RhoFloor.VpVnpBooleanAndIpsFenceFloor
open scoped BigOperators

/-! ## Section 1: Universal Mignon–Ressayre Hessian Bound, Char-2 `HC₄`, & `openai/math` [108] Audit -/

/-- Generic `n × n` determinant polynomial `detPoly K n ∈ K[Fin n × Fin n]`. -/
noncomputable def detPoly (K : Type*) [CommRing K] (n : ℕ) : MvPolynomial (Fin n × Fin n) K :=
  (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) K)).det

/-- Affine-linear `n × n` matrix determinant polynomial `det(A₀ + ∑ v, X v • A v)` over any `CommRing K`. -/
noncomputable def affineMatrixPoly {K V : Type*} [CommRing K] [Fintype V] (n : ℕ)
    (A₀ : Matrix (Fin n) (Fin n) K) (A : V → Matrix (Fin n) (Fin n) K) : MvPolynomial V K :=
  (Matrix.of fun i j => C (A₀ i j) + ∑ v : V, C (A v i j) * X v).det

/-- Exact determinantal representation of size `n` over `K`. -/
def HasExactDet {K V : Type*} [CommRing K] [Fintype V] (n : ℕ) (f : MvPolynomial V K) : Prop :=
  0 < n ∧ ∃ (A₀ : Matrix (Fin n) (Fin n) K) (A : V → Matrix (Fin n) (Fin n) K),
    affineMatrixPoly n A₀ A = f

/-- Formal Hessian matrix `(H_f(a))_{i,j} = (∂_i ∂_j f)(a)` over any `CommRing K`. -/
noncomputable def hessianMatrix {K V : Type*} [CommRing K]
    (f : MvPolynomial V K) (a : V → K) : Matrix V V K :=
  Matrix.of fun i j => MvPolynomial.eval a (pderiv i (pderiv j f))

theorem hessian_isSymm {K V : Type*} [CommRing K] (f : MvPolynomial V K) (a : V → K) :
    (hessianMatrix f a).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hessianMatrix, Matrix.of_apply, pderiv_comm]

private theorem pderiv_twice_eq_zero_of_char_two {K V : Type*} [CommRing K]
    (h2 : (2 : K) = 0) (v : V) (f : MvPolynomial V K) :
    pderiv v (pderiv v f) = 0 := by
  classical
  ext m
  rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  have heven : ∃ k : ℕ, (m v + 1) * (m v + 2) = 2 * k := by
    rcases Nat.even_or_odd (m v) with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨(m v + 1) * (r + 1), ?_⟩; rw [hr]; ring
    · refine ⟨(r + 1) * (m v + 2), ?_⟩; rw [hr]; ring
  obtain ⟨k, hk⟩ := heven
  have hcast : ((m v + 1 : ℕ) : K) * ((m v + 2 : ℕ) : K) = 0 := by
    rw [← Nat.cast_mul, hk, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
  have hidx : (m + Finsupp.single v 1 : V →₀ ℕ) v = m v + 1 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same]
  rw [hidx]
  calc f.coeff (m + Finsupp.single v 1 + Finsupp.single v 1) * (((m v + 1 : ℕ) : K) + 1) * ((m v : K) + 1)
      = f.coeff (m + Finsupp.single v 1 + Finsupp.single v 1) *
          (((m v + 1 : ℕ) : K) * ((m v + 2 : ℕ) : K)) := by push_cast; ring
    _ = 0 := by rw [hcast, mul_zero]

/-- **Characteristic-2 Alternating Zero-Diagonal Hessian:**
Over every commutative ring of characteristic `2`, EVERY diagonal entry of EVERY Hessian
matrix vanishes identically (`H_f(a)_{v,v} = 0`), leaving an alternating symmetric matrix! -/
theorem hessian_diag_eq_zero_of_char_two {K V : Type*} [CommRing K]
    (h2 : (2 : K) = 0) (f : MvPolynomial V K) (a : V → K) (v : V) :
    hessianMatrix f a v v = 0 := by
  simp only [hessianMatrix, Matrix.of_apply, pderiv_twice_eq_zero_of_char_two h2, map_zero]

/-! ### Characteristic-Free Affine Pullback Chain Rule for Hessians -/

/-- **Characteristic-Free First-Derivative Affine Chain Rule:** -/
theorem pderiv_aeval_affine_fin {K V W : Type*} [CommRing K] [Fintype V] [Fintype W]
    (b : W → K) (L : W → V → K) (f : MvPolynomial W K) (i : V) :
    pderiv i (MvPolynomial.aeval (fun w => C (b w) + ∑ v : V, C (L w v) * X v) f) =
      ∑ w : W, C (L w i) *
        MvPolynomial.aeval (fun u => C (b u) + ∑ v : V, C (L u v) * X v) (pderiv w f) := by
  classical
  let φ : MvPolynomial W K →ₐ[K] MvPolynomial V K :=
    MvPolynomial.aeval (fun w => C (b w) + ∑ v : V, C (L w v) * X v)
  change pderiv i (φ f) = ∑ w : W, C (L w i) * φ (pderiv w f)
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp [φ]
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, mul_add, Finset.sum_add_distrib]
  | mul_X p u ihp =>
    have hXu : pderiv i (φ (X u)) = C (L u i) := by
      simp only [φ, aeval_X, map_add, pderiv_C, zero_add, map_sum, pderiv_mul, pderiv_C,
        zero_mul, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [map_mul, pderiv_mul, ihp, hXu]
    have hpX : ∀ w : W, pderiv w (p * X u) = pderiv w p * X u + if w = u then p else 0 := by
      intro w
      rw [pderiv_mul, pderiv_X, Pi.single_apply]
      by_cases hwu : w = u
      · subst hwu; simp
      · simp [Ne.symm hwu, hwu]
    have hsplit :
        (∑ w : W, C (L w i) * φ (pderiv w (p * X u))) =
        (∑ w : W, C (L w i) * φ (pderiv w p) * φ (X u)) +
        (∑ w : W, if w = u then C (L w i) * φ p else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hpX w, map_add, map_mul]
      by_cases hwu : w = u
      · subst hwu; simp; ring
      · simp [hwu]; ring
    rw [hsplit, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    have h1 : (∑ w : W, C (L w i) * φ (pderiv w p) * φ (X u)) =
        (∑ w : W, C (L w i) * φ (pderiv w p)) * φ (X u) := (Finset.sum_mul ..).symm
    rw [h1]; ring

/-- **Characteristic-Free Affine Pullback Formula for Hessians:**
For EVERY commutative ring `K` (including `ZMod 2`!) and every affine map `x ↦ b + L x`,
`H_{F ∘ φ}(a) = Lᵀ * H_F(b + L a) * L`, hence `rank(H_{F ∘ φ}(a)) ≤ rank(H_F(b + L a))`. -/
theorem hessian_affinePullback {K V W : Type*} [CommRing K] [Fintype V] [Fintype W]
    (b : W → K) (L : W → V → K) (F : MvPolynomial W K) (a : V → K) :
    hessianMatrix (MvPolynomial.aeval (fun w => C (b w) + ∑ v : V, C (L w v) * X v) F) a =
      (Matrix.of L)ᵀ * hessianMatrix F (fun w => b w + ∑ v : V, L w v * a v) * Matrix.of L := by
  classical
  let φ : MvPolynomial W K →ₐ[K] MvPolynomial V K :=
    MvPolynomial.aeval (fun w => C (b w) + ∑ v : V, C (L w v) * X v)
  let a' : W → K := fun w => b w + ∑ v : V, L w v * a v
  have heval_φ : ∀ p : MvPolynomial W K, MvPolynomial.eval a (φ p) = MvPolynomial.eval a' p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p w ihp =>
      simp only [map_mul, ihp, φ, aeval_X, map_add, eval_C, map_sum, eval_X, a']
  ext i j
  simp only [hessianMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  change MvPolynomial.eval a (pderiv i (pderiv j (φ F))) =
    ∑ w : W, (∑ u : W, L u i * MvPolynomial.eval a' (pderiv u (pderiv w F))) * L w j
  have h1 : pderiv j (φ F) = ∑ w : W, C (L w j) * φ (pderiv w F) := pderiv_aeval_affine_fin b L F j
  rw [h1, map_sum, map_sum]
  have hterm : ∀ w : W,
      MvPolynomial.eval a (pderiv i (C (L w j) * φ (pderiv w F))) =
        (∑ u : W, L u i * MvPolynomial.eval a' (pderiv u (pderiv w F))) * L w j := fun w => by
    have h2 : pderiv i (φ (pderiv w F)) = ∑ u : W, C (L u i) * φ (pderiv u (pderiv w F)) :=
      pderiv_aeval_affine_fin b L (pderiv w F) i
    rw [pderiv_C_mul, h2, map_mul, eval_C, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, eval_C, heval_φ]
    ring
  exact Finset.sum_congr rfl fun w _ => hterm w

theorem hessian_rank_affinePullback_le {K V W : Type*} [Field K] [Fintype V] [Fintype W]
    (b : W → K) (L : W → V → K) (F : MvPolynomial W K) (a : V → K) :
    (hessianMatrix (MvPolynomial.aeval (fun w => C (b w) + ∑ v : V, C (L w v) * X v) F) a).rank ≤
      (hessianMatrix F (fun w => b w + ∑ v : V, L w v * a v)).rank := by
  rw [hessian_affinePullback]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-! ### Exact Singular-Matrix Rank Normal Form & `detPoly` Hessian Bound Over EVERY Field `K` -/

/-- Canonical rank-`r` diagonal `n × n` matrix `diag(1^r, 0^{n-r})`. -/
def diagRank (K : Type*) [Zero K] [One K] (n r : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = j ∧ i.val < r then 1 else 0

private theorem pderiv_prod_distinct_vars {K V ι : Type*} [CommRing K] [DecidableEq V] [DecidableEq ι]
    (s : Finset ι) (g : ι → V) (hinj : ∀ a ∈ s, ∀ b ∈ s, g a = g b → a = b) (v : V) :
    pderiv v (∏ t ∈ s, (X (g t) : MvPolynomial V K)) =
      ∑ t ∈ s, if g t = v then ∏ u ∈ s.erase t, (X (g u) : MvPolynomial V K) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, pderiv_X, Pi.single_apply, Finset.sum_insert ha]
    have hinj' : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y := fun x hx y hy h =>
      hinj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) h
    rw [ih hinj', Finset.mul_sum, Finset.erase_insert ha]
    have h1 : (if g a = v then (1 : MvPolynomial V K) else 0) * ∏ x ∈ s, X (g x) =
        if g a = v then ∏ x ∈ s, X (g x) else 0 := by
      by_cases h : g a = v <;> simp [h]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have hne : a ≠ t := fun h => ha (h ▸ ht)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    split_ifs <;> ring

private theorem detPoly_hessian_entry {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (i j k l : Fin n) :
    hessianMatrix (detPoly K n) (fun q => M q.1 q.2) (i, j) (k, l) =
      if i = k ∨ j = l then 0
      else ∑ σ : Equiv.Perm (Fin n),
        if σ i = j ∧ σ k = l then
          ((Equiv.Perm.sign σ : ℤ) : K) * ∏ t ∈ (Finset.univ.erase i).erase k, M t (σ t)
        else 0 := by
  classical
  simp only [hessianMatrix, Matrix.of_apply, detPoly, Matrix.det_apply, map_sum,
    Units.smul_def, zsmul_eq_mul]
  have hstep : ∀ σ : Equiv.Perm (Fin n),
      MvPolynomial.eval (fun q => M q.1 q.2)
        (pderiv (i, j) (pderiv (k, l) (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin n) K) *
          ∏ t : Fin n, X (σ t, t)))) =
      if i = k ∨ j = l then 0
      else if σ j = i ∧ σ l = k then
        ((Equiv.Perm.sign σ : ℤ) : K) * ∏ t ∈ (Finset.univ.erase j).erase l, M (σ t) t
      else 0 := by
    intro σ
    have hC : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin n) K) =
        C ((Equiv.Perm.sign σ : ℤ) : K) := by simp
    rw [hC, pderiv_C_mul, pderiv_C_mul, map_mul, eval_C]
    have hinj1 : ∀ a ∈ (Finset.univ : Finset (Fin n)), ∀ b ∈ Finset.univ,
        (σ a, a) = (σ b, b) → a = b := fun _ _ _ _ h => congrArg Prod.snd h
    rw [pderiv_prod_distinct_vars Finset.univ (fun t => (σ t, t)) hinj1 (k, l)]
    have hsum1 : (∑ t : Fin n, if (σ t, t) = (k, l) then
          ∏ u ∈ Finset.univ.erase t, (X (σ u, u) : MvPolynomial (Fin n × Fin n) K) else 0) =
        if σ l = k then ∏ u ∈ Finset.univ.erase l, X (σ u, u) else 0 := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro t _ htl; simp [htl]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [hsum1]
    by_cases hσl : σ l = k
    · simp only [hσl, ite_true]
      have hinj2 : ∀ a ∈ Finset.univ.erase l, ∀ b ∈ Finset.univ.erase l,
          (σ a, a) = (σ b, b) → a = b := fun _ _ _ _ h => congrArg Prod.snd h
      rw [pderiv_prod_distinct_vars (Finset.univ.erase l) (fun t => (σ t, t)) hinj2 (i, j)]
      by_cases hij : i = k ∨ j = l
      · simp only [hij, ite_true]
        suffices hz : (∑ t ∈ Finset.univ.erase l, if (σ t, t) = (i, j) then
            ∏ u ∈ (Finset.univ.erase l).erase t, (X (σ u, u) : MvPolynomial (Fin n × Fin n) K) else 0) = 0 by
          rw [hz, map_zero, mul_zero]
        refine Finset.sum_eq_zero fun t ht => ?_
        have htl : t ≠ l := (Finset.mem_erase.mp ht).1
        split_ifs with hpair
        · exfalso
          have h1 : σ t = i := congrArg Prod.fst hpair
          have h2 : t = j := congrArg Prod.snd hpair
          rcases hij with rfl | rfl
          · exact htl (σ.injective (h1.trans hσl.symm))
          · exact htl h2
        · rfl
      · simp only [hij, ite_false]
        push Not at hij
        have hjl : j ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hij.2, Finset.mem_univ j⟩
        rw [Finset.sum_eq_single j]
        · by_cases hσj : σ j = i
          · simp only [hσj, and_self, ite_true, map_prod, eval_X, Finset.erase_right_comm]
          · simp [hσj]
        · intro t _ htj; simp [htj]
        · intro h; exact absurd hjl h
    · simp [hσl]
  -- Re-index `σ ↦ σ⁻¹` to match `M t (σ t)` instead of `M (σ t) t`!
  simp only [hstep]
  by_cases hij : i = k ∨ j = l
  · simp [hij]
  · simp only [hij, ite_false]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
    have hinv_eq : (Equiv.inv (Equiv.Perm (Fin n))) σ = σ⁻¹ := rfl
    rw [hinv_eq]
    have hsgn : Equiv.Perm.sign σ⁻¹ = Equiv.Perm.sign σ := Equiv.Perm.sign_inv σ
    have hinvL : ∀ x : Fin n, σ⁻¹ (σ x) = x := fun x => by
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
    have hinvR : ∀ x : Fin n, σ (σ⁻¹ x) = x := fun x => by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
    have hcond : (σ j = i ∧ σ l = k) ↔ (σ⁻¹ i = j ∧ σ⁻¹ k = l) := by
      constructor <;> rintro ⟨h1, h2⟩
      · exact ⟨by rw [← h1, hinvL], by rw [← h2, hinvL]⟩
      · exact ⟨by rw [← h1, hinvR], by rw [← h2, hinvR]⟩
    by_cases hc : σ j = i ∧ σ l = k
    · have hc' : σ⁻¹ i = j ∧ σ⁻¹ k = l := hcond.mp hc
      simp only [hc, hc', hsgn]
      apply congrArg (fun x => ((Equiv.Perm.sign σ : ℤ) : K) * x)
      refine Finset.prod_bij (fun t _ => σ t) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht ⊢
        exact ⟨fun h => ht.1 (σ.injective (h.trans hc.2.symm)),
               fun h => ht.2 (σ.injective (h.trans hc.1.symm))⟩
      · intro a _ b _ h; exact σ.injective h
      · intro t ht
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
        refine ⟨σ⁻¹ t, ?_, hinvR t⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => ht.1 (by rw [← hc.2, ← h, hinvR]),
               fun h => ht.2 (by rw [← hc.1, ← h, hinvR])⟩
      · intro t _; rw [hinvL]
    · have hc' : ¬ (σ⁻¹ i = j ∧ σ⁻¹ k = l) := fun h => hc (hcond.mpr h)
      simp only [hc, hc', ite_false]

private theorem diagRank_hessian_entry_zero_of_out {K : Type*} [CommRing K] {n r : ℕ}
    (i j k l : Fin n)
    (hcond : ¬ (∀ t : Fin n, t ≠ i → t ≠ k → t.val < r)) :
    hessianMatrix (detPoly K n) (fun q => diagRank K n r q.1 q.2) (i, j) (k, l) = 0 := by
  rw [detPoly_hessian_entry]
  split_ifs with hij
  · rfl
  · refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · push Not at hcond
      obtain ⟨t, hti, htk, htr⟩ := hcond
      have htmem : t ∈ (Finset.univ.erase i).erase k := by simp [hti, htk]
      have hzero : diagRank K n r t (σ t) = 0 := by
        simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
        intro h; omega
      rw [Finset.prod_eq_zero htmem hzero, mul_zero]
    · rfl

private theorem diagRank_hessian_entry_zero_of_off {K : Type*} [CommRing K] {n r : ℕ}
    (hr : r + 1 = n) (i j k l : Fin n)
    (hi : i.val < n - 1) (hj_ne_i : j ≠ i) (hj_lt : j.val < n - 1) :
    hessianMatrix (detPoly K n) (fun q => diagRank K n r q.1 q.2) (i, j) (k, l) = 0 := by
  rw [detPoly_hessian_entry]
  split_ifs with hij
  · rfl
  · refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · by_cases hk : k.val = n - 1
      · have hjk : j ≠ k := fun h => by omega
        have hjmem : j ∈ (Finset.univ.erase i).erase k := by simp [hj_ne_i, hjk]
        have hσj_ne : σ j ≠ j := fun h => hj_ne_i (σ.injective (hσ.1.trans h.symm)).symm
        have hzero : diagRank K n r j (σ j) = 0 := by
          simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
          rintro ⟨heq, _⟩; exact absurd heq.symm hσj_ne
        rw [Finset.prod_eq_zero hjmem hzero, mul_zero]
      · let last : Fin n := ⟨n - 1, by omega⟩
        have hli : last ≠ i := fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega
        have hlk : last ≠ k := fun h => hk (congrArg Fin.val h).symm
        have hlmem : last ∈ (Finset.univ.erase i).erase k := by simp [hli, hlk]
        have hzero : diagRank K n r last (σ last) = 0 := by
          simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
          rintro ⟨_, hlt⟩; dsimp [last] at hlt; omega
        rw [Finset.prod_eq_zero hlmem hzero, mul_zero]
    · rfl

private theorem diagRank_hessian_diag_row_only_last {K : Type*} [CommRing K] {n r : ℕ}
    (hr : r + 1 = n) (i k l : Fin n) (hi : i.val < n - 1)
    (hne : ¬ (k.val = n - 1 ∧ l.val = n - 1)) :
    hessianMatrix (detPoly K n) (fun q => diagRank K n r q.1 q.2) (i, i) (k, l) = 0 := by
  rw [detPoly_hessian_entry]
  split_ifs with hij
  · rfl
  · refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · by_cases hk : k.val = n - 1
      · have hl : l.val < n - 1 := by have := l.isLt; omega
        have hli : l ≠ i := fun h => hij (Or.inr h.symm)
        have hlk : l ≠ k := fun h => by omega
        have hlmem : l ∈ (Finset.univ.erase i).erase k := by simp [hli, hlk]
        have hσl_ne : σ l ≠ l := fun h => hlk (σ.injective (hσ.2.trans h.symm)).symm
        have hzero : diagRank K n r l (σ l) = 0 := by
          simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
          rintro ⟨heq, _⟩; exact absurd heq.symm hσl_ne
        rw [Finset.prod_eq_zero hlmem hzero, mul_zero]
      · let last : Fin n := ⟨n - 1, by omega⟩
        have hli : last ≠ i := fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega
        have hlk : last ≠ k := fun h => hk (congrArg Fin.val h).symm
        have hlmem : last ∈ (Finset.univ.erase i).erase k := by simp [hli, hlk]
        have hzero : diagRank K n r last (σ last) = 0 := by
          simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
          rintro ⟨_, hlt⟩; dsimp [last] at hlt; omega
        rw [Finset.prod_eq_zero hlmem hzero, mul_zero]
    · rfl

private theorem diagRank_hessian_entry_zero_of_r2 {K : Type*} [CommRing K] {n r : ℕ}
    (h2 : r + 2 = n) (i j k l : Fin n) (hnot : i.val < r ∨ j.val < r) :
    hessianMatrix (detPoly K n) (fun q => diagRank K n r q.1 q.2) (i, j) (k, l) = 0 := by
  let t0 : Fin n := ⟨r, by omega⟩
  let t1 : Fin n := ⟨r + 1, by omega⟩
  rcases hnot with hi | hj
  · apply diagRank_hessian_entry_zero_of_out i j k l
    intro hall
    have h0i : t0 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [t0] at this; omega
    have h1i : t1 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [t1] at this; omega
    by_cases h0k : t0 = k
    · have h1k : t1 ≠ k := fun h => by
        have := congrArg Fin.val (h.trans h0k.symm); dsimp [t0, t1] at this; omega
      have := hall t1 h1i h1k; dsimp [t1] at this; omega
    · have := hall t0 h0i h0k; dsimp [t0] at this; omega
  · rw [detPoly_hessian_entry]
    split_ifs with hij
    · rfl
    · refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs with hσ
      · by_cases hi' : r ≤ i.val
        · by_cases hk' : r ≤ k.val
          · have hji : j ≠ i := fun h => by omega
            have hjk : j ≠ k := fun h => by omega
            have hjmem : j ∈ (Finset.univ.erase i).erase k := by simp [hji, hjk]
            have hσj : σ j ≠ j := fun h => hji (σ.injective (hσ.1.trans h.symm)).symm
            have hz0 : diagRank K n r j (σ j) = 0 := by
              simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
              rintro ⟨heq, _⟩; exact absurd heq.symm hσj
            rw [Finset.prod_eq_zero hjmem hz0, mul_zero]
          · by_cases hir : i.val = r
            · have h1i : t1 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [t1] at this; omega
              have h1k : t1 ≠ k := fun h => by have := congrArg Fin.val h; dsimp [t1] at this; omega
              have hmem1 : t1 ∈ (Finset.univ.erase i).erase k := by simp [h1i, h1k]
              have hz0 : diagRank K n r t1 (σ t1) = 0 := by
                simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
                rintro ⟨_, hlt⟩; dsimp [t1] at hlt; omega
              rw [Finset.prod_eq_zero hmem1 hz0, mul_zero]
            · have h0i : t0 ≠ i := fun h => hir (congrArg Fin.val h).symm
              have h0k : t0 ≠ k := fun h => by have := congrArg Fin.val h; dsimp [t0] at this; omega
              have hmem0 : t0 ∈ (Finset.univ.erase i).erase k := by simp [h0i, h0k]
              have hz0 : diagRank K n r t0 (σ t0) = 0 := by
                simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
                rintro ⟨_, hlt⟩; dsimp [t0] at hlt; omega
              rw [Finset.prod_eq_zero hmem0 hz0, mul_zero]
        · have h0i : t0 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [t0] at this; omega
          have h1i : t1 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [t1] at this; omega
          by_cases h0k : t0 = k
          · have h1k : t1 ≠ k := fun h => by
              have := congrArg Fin.val (h.trans h0k.symm); dsimp [t0, t1] at this; omega
            have hmem1 : t1 ∈ (Finset.univ.erase i).erase k := by simp [h1i, h1k]
            have hz0 : diagRank K n r t1 (σ t1) = 0 := by
              simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
              rintro ⟨_, hlt⟩; dsimp [t1] at hlt; omega
            rw [Finset.prod_eq_zero hmem1 hz0, mul_zero]
          · have hmem0 : t0 ∈ (Finset.univ.erase i).erase k := by simp [h0i, h0k]
            have hz0 : diagRank K n r t0 (σ t0) = 0 := by
              simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
              rintro ⟨_, hlt⟩; dsimp [t0] at hlt; omega
            rw [Finset.prod_eq_zero hmem0 hz0, mul_zero]
      · rfl

private theorem matrix_rank_eq_rowSpan_finrank {K α β : Type*} [Field K] [Fintype α] [Fintype β]
    (M : Matrix α β K) :
    M.rank = Module.finrank K (Submodule.span K (Set.range fun a : α => M a)) := by
  classical
  rw [← Matrix.rank_transpose, Matrix.rank]
  suffices h : LinearMap.range Mᵀ.mulVecLin = Submodule.span K (Set.range fun a : α => M a) by
    rw [h]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hv : Mᵀ.mulVecLin v = ∑ a : α, v a • M a := by
      ext b; simp [Matrix.vecMul, dotProduct, mul_comm]
    rw [hv]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    refine ⟨Pi.single a 1, ?_⟩
    ext b
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- **Exact Singular-Diagonal Determinant Hessian Ceiling Over EVERY Field `K` (Including `ZMod 2`!):**
For ANY `r < n` and ANY field `K`, `(hessianMatrix (detPoly K n) (diagRank K n r)).rank ≤ 2 * n`. -/
theorem det_hessian_diag_rank_le_two_mul {K : Type*} [Field K] {n r : ℕ} (hr : r < n) :
    (hessianMatrix (detPoly K n) (fun q => diagRank K n r q.1 q.2)).rank ≤ 2 * n := by
  classical
  let H : Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
    hessianMatrix (detPoly K n) (fun q => diagRank K n r q.1 q.2)
  change H.rank ≤ 2 * n
  rw [matrix_rank_eq_rowSpan_finrank H]
  by_cases hle : r + 2 < n
  · -- Case `r ≤ n - 3`: EVERY entry of `H` is `0`!
    have hH0 : ∀ a, H a = 0 := fun ⟨i, j⟩ => by
      ext ⟨k, l⟩
      apply diagRank_hessian_entry_zero_of_out i j k l
      intro hall
      let t0 : Fin n := ⟨r, by omega⟩
      let t1 : Fin n := ⟨r + 1, by omega⟩
      let t2 : Fin n := ⟨r + 2, by omega⟩
      by_cases h0 : t0 ≠ i ∧ t0 ≠ k
      · have := hall t0 h0.1 h0.2; dsimp [t0] at this; omega
      · by_cases h1 : t1 ≠ i ∧ t1 ≠ k
        · have := hall t1 h1.1 h1.2; dsimp [t1] at this; omega
        · have h2i : t2 ≠ i := by
            intro heq
            have hi2 : i.val = r + 2 := (congrArg Fin.val heq).symm
            have h0k : t0 = k := by
              by_contra hne; exact h0 ⟨fun h => by have := congrArg Fin.val h; dsimp [t0] at this; omega, hne⟩
            have h1k : t1 = k := by
              by_contra hne; exact h1 ⟨fun h => by have := congrArg Fin.val h; dsimp [t1] at this; omega, hne⟩
            have := congrArg Fin.val (h0k.trans h1k.symm); dsimp [t0, t1] at this; omega
          have h2k : t2 ≠ k := by
            intro heq
            have hk2 : k.val = r + 2 := (congrArg Fin.val heq).symm
            have h0i : t0 = i := by
              by_contra hne; exact h0 ⟨hne, fun h => by have := congrArg Fin.val h; dsimp [t0] at this; omega⟩
            have h1i : t1 = i := by
              by_contra hne; exact h1 ⟨hne, fun h => by have := congrArg Fin.val h; dsimp [t1] at this; omega⟩
            have := congrArg Fin.val (h0i.trans h1i.symm); dsimp [t0, t1] at this; omega
          have := hall t2 h2i h2k; dsimp [t2] at this; omega
    have hbot : Submodule.span K (Set.range (fun a => H a)) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨a, rfl⟩; exact hH0 a
    rw [hbot, finrank_bot]; exact Nat.zero_le _
  · by_cases h2 : r + 2 = n
    · -- Case `r = n - 2`: only the 4 rows `(i, j)` with `i ≥ r ∧ j ≥ r` can be nonzero!
      let S4 : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun p => r ≤ p.1.val ∧ r ≤ p.2.val
      have hcard4 : S4.card ≤ 4 := by
        let T : Finset (Fin n) := Finset.univ.filter fun x : Fin n => r ≤ x.val
        have hT : T.card ≤ 2 := by
          have hsub : T ⊆ ({⟨r, by omega⟩, ⟨r + 1, by omega⟩} : Finset (Fin n)) := by
            intro x hx
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        have hS4 : S4 = T ×ˢ T := by ext ⟨i, j⟩; simp [S4, T]
        rw [hS4, Finset.card_product]
        nlinarith
      let gens4 : Finset ((Fin n × Fin n) → K) := S4.image fun a => H a
      have hsub : Submodule.span K (Set.range (fun a => H a)) ≤
          Submodule.span K (gens4 : Set ((Fin n × Fin n) → K)) := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨i, j⟩, rfl⟩
        by_cases hmem : (i, j) ∈ S4
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), hmem, rfl⟩))
        · have hz : H (i, j) = 0 := by
            ext ⟨k, l⟩
            simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hmem
            exact diagRank_hessian_entry_zero_of_r2 h2 i j k l hmem
          change H (i, j) ∈ _
          rw [hz]; exact Submodule.zero_mem _
      calc Module.finrank K (Submodule.span K (Set.range (fun a => H a)))
          ≤ Module.finrank K (Submodule.span K (gens4 : Set ((Fin n × Fin n) → K))) :=
            Submodule.finrank_mono hsub
        _ ≤ gens4.card := by simpa using finrank_span_le_card (gens4 : Set ((Fin n × Fin n) → K))
        _ ≤ S4.card := Finset.card_image_le
        _ ≤ 4 := hcard4
        _ ≤ 2 * n := by omega
    · -- Case `r = n - 1`: every row is `0`, a multiple of `Pi.single (last, last) 1`, or in `Sstar` (`≤ 2n - 1`)!
      have hr1 : r + 1 = n := by omega
      let last : Fin n := ⟨n - 1, by omega⟩
      let Sstar : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun p => p.1 = last ∨ p.2 = last
      have hcard_star : Sstar.card ≤ 2 * n - 1 := by
        let A : Finset (Fin n × Fin n) := Finset.univ.image fun j : Fin n => (last, j)
        let B : Finset (Fin n × Fin n) :=
          (Finset.univ.filter fun i : Fin n => i ≠ last).image fun i => (i, last)
        have hsub : Sstar ⊆ A ∪ B := by
          intro ⟨i, j⟩ hp
          simp only [Sstar, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [Finset.mem_union]
          by_cases hi : i = last
          · left; subst hi; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          · right
            have hj : j = last := hp.resolve_left hi
            subst hj
            exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
        have hA : A.card ≤ n := (Finset.card_image_le).trans (by simp)
        have hB : B.card ≤ n - 1 := by
          refine (Finset.card_image_le).trans ?_
          have hfilt : (Finset.univ.filter fun i : Fin n => i ≠ last) = Finset.univ.erase last := by
            ext x; simp [Finset.mem_erase]
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (by omega))
      let u0 : (Fin n × Fin n) → K := Pi.single (last, last) 1
      let gens : Finset ((Fin n × Fin n) → K) := insert u0 (Sstar.image fun a => H a)
      have hsub : Submodule.span K (Set.range (fun a => H a)) ≤ Submodule.span K (gens : Set _) := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨i, j⟩, rfl⟩
        by_cases hstar : (i, j) ∈ Sstar
        · exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), hstar, rfl⟩)))
        · simp only [Sstar, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hstar
          have hi_lt : i.val < n - 1 := by
            have := i.isLt; have hne : i.val ≠ n - 1 := fun h => hstar.1 (Fin.ext h); omega
          have hj_lt : j.val < n - 1 := by
            have := j.isLt; have hne : j.val ≠ n - 1 := fun h => hstar.2 (Fin.ext h); omega
          by_cases hji : j = i
          · subst hji
            have hrow : H (j, j) = (H (j, j) (last, last)) • u0 := by
              ext ⟨k, l⟩
              simp only [Pi.smul_apply, smul_eq_mul, u0, Pi.single_apply]
              by_cases hkl : (k, l) = (last, last)
              · cases hkl; simp
              · simp only [hkl, ite_false, mul_zero]
                have hne : ¬ (k.val = n - 1 ∧ l.val = n - 1) := by
                  rintro ⟨hk, hl⟩; exact hkl (Prod.ext (Fin.ext hk) (Fin.ext hl))
                exact diagRank_hessian_diag_row_only_last hr1 j k l hj_lt hne
            change H (j, j) ∈ _
            rw [hrow]
            exact Submodule.smul_mem _ _ (Submodule.subset_span
              (Finset.mem_coe.mpr (Finset.mem_insert_self u0 _)))
          · have hz : H (i, j) = 0 := by
              ext ⟨k, l⟩
              exact diagRank_hessian_entry_zero_of_off hr1 i j k l hi_lt hji hj_lt
            change H (i, j) ∈ _
            rw [hz]; exact Submodule.zero_mem _
      calc Module.finrank K (Submodule.span K (Set.range (fun a => H a)))
          ≤ Module.finrank K (Submodule.span K (gens : Set ((Fin n × Fin n) → K))) :=
            Submodule.finrank_mono hsub
        _ ≤ gens.card := by simpa using finrank_span_le_card (gens : Set ((Fin n × Fin n) → K))
        _ ≤ 1 + (Sstar.image fun a => H a).card := (Finset.card_insert_le _ _).trans (by omega)
        _ ≤ 1 + Sstar.card := Nat.add_le_add_left Finset.card_image_le 1
        _ ≤ 1 + (2 * n - 1) := Nat.add_le_add_left hcard_star 1
        _ = 2 * n := by omega

private theorem matrix_isUnit_of_injective_mulVecLin {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hinj : Function.Injective M.mulVecLin) : IsUnit M := by
  have hsurj : Function.Surjective M.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, hsurj⟩
  let N : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hN_mulVec : ∀ v : Fin n → K, N *ᵥ v = e.symm v := fun v => by
    simp [N]
  have hMN : M * N = 1 := by
    ext i j
    have h1 : (M * N) i j = ((M * N) *ᵥ Pi.single j 1) i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1, ← Matrix.mulVec_mulVec, hN_mulVec]
    change (e (e.symm (Pi.single j 1))) i = (1 : Matrix (Fin n) (Fin n) K) i j
    rw [e.apply_symm_apply]
    simp [Matrix.one_apply, Pi.single_apply]
  have hNM : N * M = 1 := by
    ext i j
    have h1 : (N * M) i j = ((N * M) *ᵥ Pi.single j 1) i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1, ← Matrix.mulVec_mulVec, hN_mulVec]
    change (e.symm (e (Pi.single j 1))) i = (1 : Matrix (Fin n) (Fin n) K) i j
    rw [e.symm_apply_apply]
    simp [Matrix.one_apply, Pi.single_apply]
  exact isUnit_iff_exists.mpr ⟨N, hMN, hNM⟩

/-- Existence of rank normal form `P * M * Q = diagRank K n r` (`r < n`) for every singular matrix
`M` (`M.det = 0`) over EVERY field `K` (including `ZMod 2`!). -/
private theorem exists_diagRank_of_det_eq_zero {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hdet : M.det = 0) :
    ∃ (r : ℕ) (_ : r < n) (P Q : Matrix (Fin n) (Fin n) K),
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ P * M * Q = diagRank K n r := by
  classical
  let f : (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.mulVecLin M
  let r : ℕ := Module.finrank K (LinearMap.range f)
  have hr_lt : r < n := by
    by_contra hge
    push Not at hge
    have htop : LinearMap.range f = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hle : Module.finrank K (LinearMap.range f) ≤ Module.finrank K (Fin n → K) :=
        Submodule.finrank_le _
      rw [Module.finrank_fin_fun] at hle ⊢
      exact le_antisymm hle hge
    have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp htop
    have hinj : Function.Injective f := LinearMap.injective_iff_surjective.mpr hsurj
    have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
      (matrix_isUnit_of_injective_mulVecLin M hinj)
    exact hunit.ne_zero hdet
  obtain ⟨U, hU_raw⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  have hU : IsCompl U (LinearMap.ker f) := hU_raw.symm
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let eU : U ≃ₗ[K] LinearMap.range f :=
    LinearEquiv.ofBijective
      ((f.domRestrict U).codRestrict (LinearMap.range f) (fun u => ⟨u.1, rfl⟩))
      ⟨fun u₁ u₂ h => by
        have hsub : f (u₁.1 - u₂.1) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val h
        have hmem : u₁.1 - u₂.1 ∈ U ⊓ LinearMap.ker f :=
          ⟨U.sub_mem u₁.2 u₂.2, LinearMap.mem_ker.mpr hsub⟩
        rw [hU.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
        exact Subtype.ext hmem,
       fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := hy
        have htop : LinearMap.ker f ⊔ U = ⊤ := hU_raw.sup_eq_top
        have hx : x ∈ LinearMap.ker f ⊔ U := htop ▸ Submodule.mem_top
        obtain ⟨k, hk, u, hu, hku⟩ := Submodule.mem_sup.mp hx
        refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
        change f u = f x
        rw [← hku, map_add, LinearMap.mem_ker.mp hk, zero_add]⟩
  have hdimU : Module.finrank K U = r := eU.finrank_eq
  have hdimKer : Module.finrank K (LinearMap.ker f) = n - r := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker f)
    rw [hU.sup_eq_top, hU.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun, hdimU] at hadd
    omega
  have hdimW : Module.finrank K W = n - r := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun] at hadd
    omega
  let bU : Module.Basis (Fin r) K U := (Module.finBasis K U).reindex (finCongr hdimU)
  let bKer : Module.Basis (Fin (n - r)) K (LinearMap.ker f) :=
    (Module.finBasis K (LinearMap.ker f)).reindex (finCongr hdimKer)
  let bW : Module.Basis (Fin (n - r)) K W := (Module.finBasis K W).reindex (finCongr hdimW)
  let bIm : Module.Basis (Fin r) K (LinearMap.range f) := bU.map eU
  have hrn : r + (n - r) = n := Nat.add_sub_of_le (le_of_lt hr_lt)
  let eIdx : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr hrn)
  let bDom : Module.Basis (Fin n) K (Fin n → K) :=
    ((bU.prod bKer).map (Submodule.prodEquivOfIsCompl U (LinearMap.ker f) hU)).reindex eIdx
  let bCod : Module.Basis (Fin n) K (Fin n → K) :=
    ((bIm.prod bW).map (Submodule.prodEquivOfIsCompl (LinearMap.range f) W hW)).reindex eIdx
  let Q : Matrix (Fin n) (Fin n) K := Matrix.of fun row col => bDom col row
  let R : Matrix (Fin n) (Fin n) K := Matrix.of fun row col => bCod col row
  have hQ_unit : IsUnit Q := by
    apply matrix_isUnit_of_injective_mulVecLin
    intro v₁ v₂ hv
    have hlin : ∀ v : Fin n → K, Q *ᵥ v = ∑ j : Fin n, v j • bDom j := fun v => by
      ext i; simp [Q, Matrix.mulVec, dotProduct, mul_comm]
    have heq : ∑ j : Fin n, v₁ j • bDom j = ∑ j : Fin n, v₂ j • bDom j := by
      rw [← hlin v₁, ← hlin v₂]; exact hv
    have hli := bDom.linearIndependent
    exact Fintype.linearIndependent_iff.mp hli (v₁ - v₂)
      (by simp [sub_smul, Finset.sum_sub_distrib, heq]) |> fun h => funext fun j => sub_eq_zero.mp (h j)
  have hR_unit : IsUnit R := by
    apply matrix_isUnit_of_injective_mulVecLin
    intro v₁ v₂ hv
    have hlin : ∀ v : Fin n → K, R *ᵥ v = ∑ j : Fin n, v j • bCod j := fun v => by
      ext i; simp [R, Matrix.mulVec, dotProduct, mul_comm]
    have heq : ∑ j : Fin n, v₁ j • bCod j = ∑ j : Fin n, v₂ j • bCod j := by
      rw [← hlin v₁, ← hlin v₂]; exact hv
    have hli := bCod.linearIndependent
    exact Fintype.linearIndependent_iff.mp hli (v₁ - v₂)
      (by simp [sub_smul, Finset.sum_sub_distrib, heq]) |> fun h => funext fun j => sub_eq_zero.mp (h j)
  let P : Matrix (Fin n) (Fin n) K := R⁻¹
  have hP_unit : IsUnit P := by
    have : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
    exact (Matrix.isUnit_iff_isUnit_det P).mpr (by rw [Matrix.det_nonsing_inv]; exact this.ringInverse)
  have hPR : P * R = 1 := Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit)
  refine ⟨r, hr_lt, P, Q, ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit).ne_zero,
    ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit).ne_zero, ?_⟩
  have hMQ : M * Q = R * diagRank K n r := by
    ext row col
    have hL : (M * Q) row col = f (bDom col) row := by
      simp [f, Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
    have hR_col : (R * diagRank K n r) row col =
        if col.val < r then bCod col row else 0 := by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single col]
      · simp [R, diagRank]
      · intro j _ hj; simp [diagRank, hj]
      · intro h; exact absurd (Finset.mem_univ col) h
    rw [hL, hR_col]
    obtain ⟨s, rfl⟩ := eIdx.surjective col
    rcases s with k | k
    · have hlt : (eIdx (Sum.inl k)).val < r := by
        simp [eIdx, finSumFinEquiv, finCongr]
      have hdom : bDom (eIdx (Sum.inl k)) = (bU k).1 := by
        simp only [bDom, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
          Module.Basis.map_apply, Module.Basis.prod_apply]
        simp
      have hcod : bCod (eIdx (Sum.inl k)) = f (bU k).1 := by
        simp only [bCod, bIm, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
          Module.Basis.map_apply, Module.Basis.prod_apply]
        simp [eU]; rfl
      simp only [hlt, ite_true, hdom, hcod]
    · have hge : ¬ (eIdx (Sum.inr k)).val < r := by
        simp [eIdx, finSumFinEquiv, finCongr]
      have hdom : bDom (eIdx (Sum.inr k)) = (bKer k).1 := by
        simp only [bDom, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
          Module.Basis.map_apply, Module.Basis.prod_apply]
        simp
      simp only [hge, ite_false, hdom]
      have hk0 : f (bKer k).1 = 0 := LinearMap.mem_ker.mp (bKer k).2
      rw [hk0]; rfl
  calc P * M * Q = P * (M * Q) := Matrix.mul_assoc P M Q
    _ = P * (R * diagRank K n r) := by rw [hMQ]
    _ = (P * R) * diagRank K n r := (Matrix.mul_assoc P R _).symm
    _ = diagRank K n r := by rw [hPR, Matrix.one_mul]

/-- **Universal Characteristic-Free Mignon–Ressayre Determinantal Lower Bound (SURVIVES IN CHAR 2!):**
Over **EVERY field `K` (including `𝔽₂ = ZMod 2`!)**, for EVERY polynomial `f ∈ K[V]`, EVERY zero
`a : V → K` (`eval a f = 0`), and EVERY exact `n × n` determinantal representation `HasExactDet n f`:
`(hessianMatrix f a).rank ≤ 2 * n`! -/
theorem mignon_ressayre_hessian_lb_any_field {K V : Type*} [Field K] [Fintype V]
    {n : ℕ} {f : MvPolynomial V K} (hdet : HasExactDet n f) (a : V → K)
    (hzero : MvPolynomial.eval a f = 0) :
    (hessianMatrix f a).rank ≤ 2 * n := by
  classical
  obtain ⟨_, A₀, A, hAf⟩ := hdet
  -- Shift `M₀ = A₀ + ∑ v, a v • A v`, which has `M₀.det = eval a f = 0`!
  let M₀ : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => A₀ i j + ∑ v : V, A v i j * a v
  have hM0_det : M₀.det = 0 := by
    rw [← hzero, ← hAf, affineMatrixPoly, RingHom.map_det]
    congr 1; ext i j
    simp [M₀, Matrix.of_apply, map_add, map_sum, map_mul, eval_C, eval_X]
  obtain ⟨r, hr_lt, P, Q, hPdet, hQdet, hPMQ⟩ := exists_diagRank_of_det_eq_zero M₀ hM0_det
  -- Transform `A` by `(P, Q)`: `(P * A_mat * Q).det = (P.det * Q.det) • f`!
  let c : K := P.det * Q.det
  have hc : c ≠ 0 := mul_ne_zero hPdet hQdet
  let B₀ : Matrix (Fin n) (Fin n) K := P * A₀ * Q
  let B : V → Matrix (Fin n) (Fin n) K := fun v => P * A v * Q
  have hB_pull :
      MvPolynomial.aeval (fun q : Fin n × Fin n =>
        C (B₀ q.1 q.2) + ∑ v : V, C (B v q.1 q.2) * X v) (detPoly K n) = C c * f := by
    rw [detPoly, AlgHom.map_det, ← hAf, affineMatrixPoly]
    have hmap : ∀ M : Matrix (Fin n) (Fin n) K,
        (M.map (C : K →+* MvPolynomial V K)).det = C M.det := fun M => (RingHom.map_det C M).symm
    have hc_eq : C c * (Matrix.of fun i j => C (A₀ i j) + ∑ v : V, C (A v i j) * X v).det =
        (P.map C * (Matrix.of fun i j => C (A₀ i j) + ∑ v : V, C (A v i j) * X v) * Q.map C).det := by
      rw [Matrix.det_mul, Matrix.det_mul, hmap P, hmap Q]
      dsimp [c]; rw [map_mul]; ring
    rw [hc_eq]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X,
      Matrix.mul_apply, B₀, B]
    have h1 : ∑ x : Fin n, (∑ y : Fin n, C (P i y) * (C (A₀ y x) + ∑ v : V, C (A v y x) * X v)) *
        C (Q x j) =
        C (∑ x : Fin n, (∑ y : Fin n, P i y * A₀ y x) * Q x j) +
        ∑ v : V, C (∑ x : Fin n, (∑ y : Fin n, P i y * A v y x) * Q x j) * X v := by
      simp only [mul_add, Finset.sum_add_distrib, add_mul, Finset.mul_sum, Finset.sum_mul,
        map_sum, map_mul]
      congr 1
      calc ∑ x : Fin n, ∑ y : Fin n, ∑ v : V, C (P i y) * (C (A v y x) * X v) * C (Q x j)
          = ∑ x : Fin n, ∑ v : V, ∑ y : Fin n, C (P i y) * (C (A v y x) * X v) * C (Q x j) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ v : V, ∑ x : Fin n, ∑ y : Fin n, C (P i y) * (C (A v y x) * X v) * C (Q x j) :=
            Finset.sum_comm
        _ = ∑ v : V, ∑ x : Fin n, ∑ y : Fin n, C (P i y) * C (A v y x) * C (Q x j) * X v := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun y _ => by ring
    exact h1.symm
  -- The Hessian of `C c * f` is `c • H_f(a)`, which has the EXACT SAME rank since `c ≠ 0`!
  have hH_smul : hessianMatrix (C c * f) a = c • hessianMatrix f a := by
    ext i j
    simp [hessianMatrix, Matrix.of_apply]
  have hrk_smul : (hessianMatrix f a).rank = (hessianMatrix (C c * f) a).rank := by
    rw [hH_smul]
    have hsmul : c • hessianMatrix f a = (c • (1 : Matrix V V K)) * hessianMatrix f a := by simp
    rw [hsmul]
    apply le_antisymm
    · have hrec : hessianMatrix f a =
          (c⁻¹ • (1 : Matrix V V K)) * ((c • (1 : Matrix V V K)) * hessianMatrix f a) := by
        simp [smul_smul, mul_inv_cancel₀ hc]
      conv_lhs => rw [hrec]
      exact Matrix.rank_mul_le_right _ _
    · exact Matrix.rank_mul_le_right _ _
  -- Check that the affine pullback sends `a` to `diagRank K n r`!
  have ha_img : (fun q : Fin n × Fin n => B₀ q.1 q.2 + ∑ v : V, B v q.1 q.2 * a v) =
      (fun q => diagRank K n r q.1 q.2) := by
    funext ⟨i, j⟩
    have hij := congrFun (congrFun hPMQ i) j
    rw [← hij]
    simp only [B₀, B, M₀, Matrix.mul_apply, Matrix.of_apply]
    simp only [mul_add, Finset.sum_add_distrib, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hrk_smul, ← hB_pull]
  have hpb := hessian_rank_affinePullback_le (fun q : Fin n × Fin n => B₀ q.1 q.2)
    (fun q v => B v q.1 q.2) (detPoly K n) a
  rw [ha_img] at hpb
  exact hpb.trans (det_hessian_diag_rank_le_two_mul hr_lt)

/-! ### Exact Char-2 Witness: `dc_{𝔽₂}(hcPolyF2 4) ≥ 6 > 4 = dc_{𝔽₂}(permPolyF2 4 = detPolyF2 4)` -/

/-- Explicit 9-edge zero of `hcPolyF2 4` over `ZMod 2`: `K_4` minus directed path `0 → 1 → 2 → 3`. -/
def hc4ZeroWitness : Fin 4 × Fin 4 → ZMod 2
  | (i, j) =>
    if i = j then 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 0
    else 1

/-- Exact `12` off-diagonal edges of `K_4` indexed by `Fin 12`. -/
def hc4EdgeList : Fin 12 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3),
    (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)]

/-- Explicit `12 × 12` inverse matrix over `ZMod 2` for the `12 × 12` off-diagonal Hessian block
of `hcPolyF2 4` at `hc4ZeroWitness` (encoded via exact bitmasks from `exp1_border_det_108_audit.py`). -/
def hc4HessInvBitmasks : Fin 12 → ℕ :=
  ![2670, 3517, 2363, 3383, 2606, 2527, 2209, 1634, 3630, 401, 394, 383]

def hc4HessInv : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  Matrix.of fun r c => if (hc4HessInvBitmasks r >>> c.val) % 2 = 1 then 1 else 0

/-- The 6 exact 4-cycles in `Equiv.Perm (Fin 4)`. -/
def cyc4List : List (Equiv.Perm (Fin 4)) :=
  [ { toFun := ![1, 2, 3, 0], invFun := ![3, 0, 1, 2],
      left_inv := by intro i; fin_cases i <;> rfl, right_inv := by intro i; fin_cases i <;> rfl },
    { toFun := ![1, 3, 0, 2], invFun := ![2, 0, 3, 1],
      left_inv := by intro i; fin_cases i <;> rfl, right_inv := by intro i; fin_cases i <;> rfl },
    { toFun := ![2, 0, 3, 1], invFun := ![1, 3, 0, 2],
      left_inv := by intro i; fin_cases i <;> rfl, right_inv := by intro i; fin_cases i <;> rfl },
    { toFun := ![2, 3, 1, 0], invFun := ![3, 2, 0, 1],
      left_inv := by intro i; fin_cases i <;> rfl, right_inv := by intro i; fin_cases i <;> rfl },
    { toFun := ![3, 0, 1, 2], invFun := ![1, 2, 3, 0],
      left_inv := by intro i; fin_cases i <;> rfl, right_inv := by intro i; fin_cases i <;> rfl },
    { toFun := ![3, 2, 0, 1], invFun := ![2, 3, 1, 0],
      left_inv := by intro i; fin_cases i <;> rfl, right_inv := by intro i; fin_cases i <;> rfl } ]

private theorem hcPolyF2_four_eq_sum :
    hcPolyF2 4 =
      (cyc4List.map fun σ => ∏ i : Fin 4, (X (i, σ i) : MvPolynomial (Fin 4 × Fin 4) (ZMod 2))).sum := by
  classical
  -- Classify all 4-cycles in `Equiv.Perm (Fin 4)` directly!
  have hcyc_iff : ∀ σ : Equiv.Perm (Fin 4), σ.IsCycleOn Set.univ ↔ σ ∈ cyc4List := by
    intro σ
    constructor
    · intro hcyc
      have hinvL : ∀ x : Fin 4, σ⁻¹ (σ x) = x := fun x => by
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
      -- A 4-cycle on `Fin 4` has `σ 0 ≠ 0`, `σ (σ 0) ∉ {0, σ 0}`, `σ (σ (σ 0)) ∉ {0, σ 0, σ (σ 0)}`!
      have hne0 : σ 0 ≠ 0 := by
        intro h0
        obtain ⟨k, hk⟩ := hcyc.2 (Set.mem_univ (0 : Fin 4)) (Set.mem_univ (1 : Fin 4))
        have hfix : ∀ n : ℕ, (σ ^ n) 0 = 0 := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h0]
        have hinv0 : σ⁻¹ 0 = 0 := by conv_lhs => rw [← h0]; exact hinvL 0
        have hfix' : ∀ n : ℕ, (σ⁻¹ ^ n) 0 = 0 := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hinv0]
        have hz : (σ ^ k) 0 = 0 := by
          cases k with
          | ofNat n => simpa using hfix n
          | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hfix' (n + 1)
        rw [hk] at hz; exact absurd hz (by decide)
      have hne1 : σ (σ 0) ≠ 0 := by
        intro h2
        obtain ⟨k, hk⟩ := hcyc.2 (Set.mem_univ (0 : Fin 4)) (Set.mem_univ (if σ 0 = 1 then 2 else 1))
        have hinv : ∀ x : Fin 4, (x = 0 ∨ x = σ 0) → (σ x = 0 ∨ σ x = σ 0) := by
          rintro x (rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl h2
        have hinv' : ∀ x : Fin 4, (x = 0 ∨ x = σ 0) → (σ⁻¹ x = 0 ∨ σ⁻¹ x = σ 0) := by
          rintro x (rfl | rfl)
          · exact Or.inr (by conv_lhs => rw [← h2]; exact hinvL (σ 0))
          · exact Or.inl (hinvL 0)
        have hp : ∀ n : ℕ, (σ ^ n) 0 = 0 ∨ (σ ^ n) 0 = σ 0 := fun n => by
          induction n with
          | zero => exact Or.inl rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hinv _ ih
        have hpi : ∀ n : ℕ, (σ⁻¹ ^ n) 0 = 0 ∨ (σ⁻¹ ^ n) 0 = σ 0 := fun n => by
          induction n with
          | zero => exact Or.inl rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hinv' _ ih
        have hz : (σ ^ k) 0 = 0 ∨ (σ ^ k) 0 = σ 0 := by
          cases k with
          | ofNat n => simpa using hp n
          | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hpi (n + 1)
        rw [hk] at hz
        generalize hs0 : σ 0 = a at hne0 hz
        fin_cases a <;> simp at hne0 hz
      have hne2 : σ (σ (σ 0)) ≠ 0 := by
        intro h3
        have hex : ∃ w : Fin 4, w ≠ 0 ∧ w ≠ σ 0 ∧ w ≠ σ (σ 0) := by
          generalize ha : σ 0 = a; generalize hb : σ a = b
          fin_cases a <;> fin_cases b <;> first
            | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
        obtain ⟨w, hw0, hw1, hw2⟩ := hex
        obtain ⟨k, hk⟩ := hcyc.2 (Set.mem_univ (0 : Fin 4)) (Set.mem_univ w)
        have hinv : ∀ x, (x = 0 ∨ x = σ 0 ∨ x = σ (σ 0)) →
            (σ x = 0 ∨ σ x = σ 0 ∨ σ x = σ (σ 0)) := by
          rintro x (rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl h3
        have hinv' : ∀ x, (x = 0 ∨ x = σ 0 ∨ x = σ (σ 0)) →
            (σ⁻¹ x = 0 ∨ σ⁻¹ x = σ 0 ∨ σ⁻¹ x = σ (σ 0)) := by
          rintro x (rfl | rfl | rfl)
          · exact Or.inr (Or.inr (by conv_lhs => rw [← h3]; exact hinvL (σ (σ 0))))
          · exact Or.inl (hinvL 0)
          · exact Or.inr (Or.inl (hinvL (σ 0)))
        have hp : ∀ n : ℕ, (σ ^ n) 0 = 0 ∨ (σ ^ n) 0 = σ 0 ∨ (σ ^ n) 0 = σ (σ 0) := fun n => by
          induction n with
          | zero => exact Or.inl rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hinv _ ih
        have hpi : ∀ n : ℕ, (σ⁻¹ ^ n) 0 = 0 ∨ (σ⁻¹ ^ n) 0 = σ 0 ∨ (σ⁻¹ ^ n) 0 = σ (σ 0) := fun n => by
          induction n with
          | zero => exact Or.inl rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hinv' _ ih
        have hz : (σ ^ k) 0 = 0 ∨ (σ ^ k) 0 = σ 0 ∨ (σ ^ k) 0 = σ (σ 0) := by
          cases k with
          | ofNat n => simpa using hp n
          | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hpi (n + 1)
        rw [hk] at hz
        rcases hz with h | h | h
        · exact hw0 h
        · exact hw1 h
        · exact hw2 h
      -- Now `0, a = σ 0, b = σ a, c = σ b` are 4 distinct elements of `Fin 4`, and `σ c = 0`!
      obtain ⟨a, ha0⟩ : ∃ a : Fin 4, σ 0 = a := ⟨σ 0, rfl⟩
      obtain ⟨b, hba⟩ : ∃ b : Fin 4, σ a = b := ⟨σ a, rfl⟩
      obtain ⟨c, hcb⟩ : ∃ c : Fin 4, σ b = c := ⟨σ b, rfl⟩
      rw [ha0] at hne0 hne1 hne2
      rw [hba] at hne1 hne2
      rw [hcb] at hne2
      have hab : a ≠ b := fun h => hne0 (σ.injective (ha0.trans (h.trans hba.symm))).symm
      have hbc : b ≠ c := fun h => hab (σ.injective (hba.trans (h.trans hcb.symm)))
      have hac' : a ≠ c := fun h => hne1 (σ.injective (ha0.trans (h.trans hcb.symm))).symm
      have hfour : ∀ x : Fin 4, x = 0 ∨ x = a ∨ x = b ∨ x = c := fun x => by
        have ha : a.val ≠ 0 := fun h => hne0 (Fin.ext h)
        have hb : b.val ≠ 0 := fun h => hne1 (Fin.ext h)
        have hc : c.val ≠ 0 := fun h => hne2 (Fin.ext h)
        have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
        have hac'' : a.val ≠ c.val := fun h => hac' (Fin.ext h)
        by_contra hnot; push Not at hnot
        have hx0 : x.val ≠ 0 := fun h => hnot.1 (Fin.ext h)
        have hxa : x.val ≠ a.val := fun h => hnot.2.1 (Fin.ext h)
        have hxb : x.val ≠ b.val := fun h => hnot.2.2.1 (Fin.ext h)
        have hxc : x.val ≠ c.val := fun h => hnot.2.2.2 (Fin.ext h)
        have := x.isLt; have := a.isLt; have := b.isLt; have := c.isLt; omega
      have hc0 : σ c = 0 := by
        have h1 : σ c ≠ a := fun h => hne2 (σ.injective (h.trans ha0.symm))
        have h2 : σ c ≠ b := fun h => hac' (σ.injective (h.trans hba.symm)).symm
        have h3 : σ c ≠ c := fun h => hbc (σ.injective (h.trans hcb.symm)).symm
        rcases hfour (σ c) with h | h | h | h
        · exact h
        · exact absurd h h1
        · exact absurd h h2
        · exact absurd h h3
      have heq_perm : ∀ τ : Equiv.Perm (Fin 4),
          τ 0 = a → τ a = b → τ b = c → τ c = 0 → σ = τ := fun τ h0 ha hb hc => by
        refine Equiv.ext fun x => ?_
        rcases hfour x with rfl | rfl | rfl | rfl
        · exact ha0.trans h0.symm
        · exact hba.trans ha.symm
        · exact hcb.trans hb.symm
        · exact hc0.trans hc.symm
      fin_cases a <;> fin_cases b <;> fin_cases c
      all_goals first
        | exact absurd rfl hne0
        | exact absurd rfl hne1
        | exact absurd rfl hne2
        | exact absurd rfl hab
        | exact absurd rfl hbc
        | exact absurd rfl hac'
        | (simp only [cyc4List, List.mem_cons, List.not_mem_nil, or_false];
           first
             | (left; exact heq_perm _ rfl rfl rfl rfl)
             | (right; left; exact heq_perm _ rfl rfl rfl rfl)
             | (right; right; left; exact heq_perm _ rfl rfl rfl rfl)
             | (right; right; right; left; exact heq_perm _ rfl rfl rfl rfl)
             | (right; right; right; right; left; exact heq_perm _ rfl rfl rfl rfl)
             | (right; right; right; right; right; exact heq_perm _ rfl rfl rfl rfl))
    · intro hmem
      simp only [cyc4List, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hreach_of : ∀ (τ : Equiv.Perm (Fin 4)),
          (∀ w : Fin 4, ∃ k : ℕ, (τ ^ k) 0 = w) → τ.IsCycleOn Set.univ := fun τ hr => by
        refine ⟨Set.bijOn_univ.mpr τ.bijective, fun u _ v _ => ?_⟩
        obtain ⟨ku, hku⟩ := hr u
        obtain ⟨kv, hkv⟩ := hr v
        have h1 : τ.SameCycle 0 u := ⟨(ku : ℤ), by simpa using hku⟩
        have h2 : τ.SameCycle 0 v := ⟨(kv : ℤ), by simpa using hkv⟩
        exact h1.symm.trans h2
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> apply hreach_of _ (fun w => by
        fin_cases w <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ |
          exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩)
  have hnodup : cyc4List.Nodup := by
    simp only [cyc4List, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      intro h <;> first
        | (have := congrArg (fun p : Equiv.Perm (Fin 4) => p 0) h; exact absurd this (by decide))
        | (have := congrArg (fun p : Equiv.Perm (Fin 4) => p 1) h; exact absurd this (by decide))
  have hfinset : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ.IsCycleOn Set.univ) =
      cyc4List.toFinset := by
    ext σ; simp [hcyc_iff]
  unfold hcPolyF2 hcSum
  rw [hfinset, List.sum_toFinset _ hnodup]
  simp [Matrix.of_apply]

/-- **Exact Char-2 Determinantal Separation (`dc_{𝔽₂}(HC₄) ≥ 6 > 4 = dc_{𝔽₂}(Perm₄ = Det₄)`):**
At `hc4ZeroWitness` (`K_4` minus `0 → 1 → 2 → 3`), `hcPolyF2 4` vanishes over `ZMod 2`, its
Hessian has rank `≥ 12` (certified via explicit `12 × 12` inverse `hc4HessInv`), and therefore
EVERY exact determinantal representation of `hcPolyF2 4` over `ZMod 2` requires size `n ≥ 6`! -/
theorem hc4_exact_det_lb_f2 :
    MvPolynomial.eval hc4ZeroWitness (hcPolyF2 4) = 0 ∧
    12 ≤ (hessianMatrix (hcPolyF2 4) hc4ZeroWitness).rank ∧
    ∀ n : ℕ, HasExactDet n (hcPolyF2 4) → 6 ≤ n := by
  have heval0 : MvPolynomial.eval hc4ZeroWitness (hcPolyF2 4) = 0 := by
    rw [hcPolyF2_four_eq_sum]
    simp only [cyc4List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      map_add, map_mul, eval_X, Fin.prod_univ_four]
    decide
  -- Extract the `12 × 12` off-diagonal Hessian submatrix `B[r, c] = H[hc4EdgeList r, hc4EdgeList c]`!
  let E : Matrix (Fin 12) (Fin 4 × Fin 4) (ZMod 2) :=
    Matrix.of fun r p => if p = hc4EdgeList r then 1 else 0
  let B : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
    E * hessianMatrix (hcPolyF2 4) hc4ZeroWitness * Eᵀ
  have hB_entry : ∀ r c : Fin 12,
      B r c = hessianMatrix (hcPolyF2 4) hc4ZeroWitness (hc4EdgeList r) (hc4EdgeList c) := by
    intro r c
    simp only [B, E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (hc4EdgeList c)]
    · simp only [ite_true, mul_one]
      rw [Finset.sum_eq_single (hc4EdgeList r)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Compute `hessianMatrix (hcPolyF2 4) hc4ZeroWitness e1 e2` explicitly via the 6-cycle sum!
  have hH_formula : ∀ e1 e2 : Fin 4 × Fin 4,
      hessianMatrix (hcPolyF2 4) hc4ZeroWitness e1 e2 =
        (cyc4List.map fun σ =>
          if e1.2 = σ e1.1 ∧ e2.2 = σ e2.1 ∧ e1.1 ≠ e2.1 then
            ∏ t ∈ (Finset.univ.erase e2.1).erase e1.1, hc4ZeroWitness (t, σ t)
          else 0).sum := by
    intro e1 e2
    classical
    simp only [hessianMatrix, Matrix.of_apply, hcPolyF2_four_eq_sum]
    have hlin : ∀ l : List (MvPolynomial (Fin 4 × Fin 4) (ZMod 2)),
        MvPolynomial.eval hc4ZeroWitness (pderiv e1 (pderiv e2 l.sum)) =
          (l.map fun p => MvPolynomial.eval hc4ZeroWitness (pderiv e1 (pderiv e2 p))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp [map_add, ih]
    rw [hlin, List.map_map]
    congr 1
    refine List.map_congr_left fun σ _ => ?_
    dsimp only [Function.comp_def]
    have hinj1 : ∀ a ∈ (Finset.univ : Finset (Fin 4)), ∀ b ∈ Finset.univ,
        (a, σ a) = (b, σ b) → a = b := fun _ _ _ _ h => congrArg Prod.fst h
    rw [pderiv_prod_distinct_vars Finset.univ (fun t => (t, σ t)) hinj1 e2]
    have hsum1 : (∑ t : Fin 4, if (t, σ t) = e2 then
          ∏ u ∈ Finset.univ.erase t, (X (u, σ u) : MvPolynomial (Fin 4 × Fin 4) (ZMod 2)) else 0) =
        if e2.2 = σ e2.1 then ∏ u ∈ Finset.univ.erase e2.1, X (u, σ u) else 0 := by
      rw [Finset.sum_eq_single e2.1]
      · by_cases h : e2.2 = σ e2.1
        · have heq : (e2.1, σ e2.1) = e2 := Prod.ext rfl h.symm
          simp [h, heq]
        · have hne : (e2.1, σ e2.1) ≠ e2 := fun heq => h (congrArg Prod.snd heq).symm
          simp [h, hne]
      · intro t _ hte; simp [Prod.ext_iff, hte]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1]
    by_cases h2 : e2.2 = σ e2.1
    · simp only [h2, ite_true]
      have hinj2 : ∀ a ∈ Finset.univ.erase e2.1, ∀ b ∈ Finset.univ.erase e2.1,
          (a, σ a) = (b, σ b) → a = b := fun _ _ _ _ h => congrArg Prod.fst h
      rw [pderiv_prod_distinct_vars (Finset.univ.erase e2.1) (fun t => (t, σ t)) hinj2 e1]
      by_cases h12 : e1.1 = e2.1
      · simp only [h12, ne_eq, not_true_eq_false, and_false, ite_false]
        suffices hz : (∑ t ∈ Finset.univ.erase e2.1, if (t, σ t) = e1 then
            ∏ u ∈ (Finset.univ.erase e2.1).erase t,
              (X (u, σ u) : MvPolynomial (Fin 4 × Fin 4) (ZMod 2)) else 0) = 0 by
          rw [hz, map_zero]
        refine Finset.sum_eq_zero fun t ht => ?_
        have hte : t ≠ e2.1 := (Finset.mem_erase.mp ht).1
        simp [Prod.ext_iff, h12, hte]
      · have hmem : e1.1 ∈ Finset.univ.erase e2.1 := Finset.mem_erase.mpr ⟨h12, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single e1.1]
        · by_cases h1 : e1.2 = σ e1.1
          · have heq : (e1.1, σ e1.1) = e1 := Prod.ext rfl h1.symm
            simp [h1, h12, heq, map_prod, eval_X]
          · have hne : (e1.1, σ e1.1) ≠ e1 := fun heq => h1 (congrArg Prod.snd heq).symm
            simp [h1, hne]
        · intro t _ hte; simp [Prod.ext_iff, hte]
        · intro h; exact absurd hmem h
    · simp [h2]
  -- Define computable decidable version of `B` and certify `B * hc4HessInv = 1` by kernel reduction!
  let Bcomp : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
    Matrix.of fun r c =>
      let e1 := hc4EdgeList r
      let e2 := hc4EdgeList c
      (cyc4List.map fun σ =>
        if e1.2 = σ e1.1 ∧ e2.2 = σ e2.1 ∧ e1.1 ≠ e2.1 then
          ∏ t ∈ (Finset.univ.erase e2.1).erase e1.1, hc4ZeroWitness (t, σ t)
        else 0).sum
  have hB_eq : B = Bcomp := by
    ext r c; rw [hB_entry, hH_formula]; rfl
  have hB_inv : Bcomp * hc4HessInv = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> decide
  have hB_rk : B.rank = 12 := by
    rw [hB_eq]
    apply le_antisymm
    · exact (Matrix.rank_le_card_height Bcomp).trans_eq (Fintype.card_fin 12)
    · have h1 := Matrix.rank_mul_le_left Bcomp hc4HessInv
      rw [hB_inv, Matrix.rank_one, Fintype.card_fin] at h1
      exact h1
  have hrk12 : 12 ≤ (hessianMatrix (hcPolyF2 4) hc4ZeroWitness).rank := by
    rw [← hB_rk]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  refine ⟨heval0, hrk12, fun n hn => ?_⟩
  have hmr := mignon_ressayre_hessian_lb_any_field hn hc4ZeroWitness heval0
  omega

/-! ### `openai/math` [108] Core Algebraic Pillars & Exact Char-2 / Boolean-Ideal Collapses -/

/-- Exact `3 × 3` equality gadget `H` from `openai/math` [108] Proposition 3.1 (eq. 3.6). -/
def gadgetH108 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => -1 | 0, 1 => -1 | 0, 2 => 1
    | 1, 0 => -1 | 1, 1 => -1 | 1, 2 => 1
    | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => 1
    | _, _ => 0

/-- Exact `16`-state completion weight `Φ_w(I, O)` of `[108]` Prop. 3.1 (eq. 3.7–3.8)
indexed by subsets `I, O ⊆ {0, 1}` represented as `(Bool × Bool)`. -/
def gadgetH108Weight {R : Type*} [CommRing R] (w : R) (I O : Bool × Bool) : R :=
  let cardI := (if I.1 then 1 else 0) + (if I.2 then 1 else 0)
  let cardO := (if O.1 then 1 else 0) + (if O.2 then 1 else 0)
  if cardI ≠ cardO then 0
  else
    let factor : R := if I.1 then -2 * w else 1
    let subPerm : R :=
      match I, O with
      | (false, false), (false, false) => (gadgetH108 R).permanent
      | (true, false), (true, false) =>
          (Matrix.of fun i j : Fin 2 => gadgetH108 R i.succ j.succ).permanent
      | (true, false), (false, true) =>
          (Matrix.of fun i j : Fin 2 =>
            gadgetH108 R (if i = 0 then 0 else 2) j.succ).permanent
      | (false, true), (true, false) =>
          (Matrix.of fun i j : Fin 2 =>
            gadgetH108 R i.succ (if j = 0 then 0 else 2)).permanent
      | (false, true), (false, true) =>
          (Matrix.of fun i j : Fin 2 =>
            gadgetH108 R (if i = 0 then 0 else 2) (if j = 0 then 0 else 2)).permanent
      | (true, true), (true, true) => gadgetH108 R 2 2
      | _, _ => 0
    factor * subPerm

private theorem ringHom_map_permanent {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    (M.map f).permanent = f M.permanent := by
  simp only [Matrix.permanent, map_sum, map_prod, Matrix.map_apply]

/-- **`openai/math` [108] Prop. 3.1 Equality-Gadget Exact Table Over EVERY `CommRing R`:**
`Φ_w(∅, ∅) = -2`, `Φ_w({1,2}, {1,2}) = -2w`, and ALL 14 other boundary states vanish identically! -/
theorem gadgetH108_table_int {R : Type*} [CommRing R] (w : R) (I O : Bool × Bool) :
    gadgetH108Weight w I O =
      if I = (false, false) ∧ O = (false, false) then -2
      else if I = (true, true) ∧ O = (true, true) then -2 * w
      else 0 := by
  have hperm3 : (gadgetH108 R).permanent = -2 := by
    have hZ : (gadgetH108 ℤ).permanent = -2 := by decide
    have hmap : gadgetH108 R = (gadgetH108 ℤ).map (Int.castRingHom R) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [gadgetH108]
    rw [hmap, ringHom_map_permanent, hZ]; simp
  have hperm2 : ∀ (r0 c0 : Fin 3), (r0 = 0 ∨ r0 = 1) → (c0 = 0 ∨ c0 = 1) →
      (Matrix.of fun i j : Fin 2 =>
        gadgetH108 R (if i = 0 then r0 else 2) (if j = 0 then c0 else 2)).permanent = 0 := by
    intro r0 c0 hr0 hc0
    have hmap : (Matrix.of fun i j : Fin 2 =>
        gadgetH108 R (if i = 0 then r0 else 2) (if j = 0 then c0 else 2)) =
        (Matrix.of fun i j : Fin 2 =>
          gadgetH108 ℤ (if i = 0 then r0 else 2) (if j = 0 then c0 else 2)).map (Int.castRingHom R) := by
      ext i j; fin_cases i <;> fin_cases j <;> rcases hr0 with rfl | rfl <;> rcases hc0 with rfl | rfl <;>
        simp [gadgetH108]
    rw [hmap, ringHom_map_permanent]
    have h0 : (Matrix.of fun i j : Fin 2 =>
        gadgetH108 ℤ (if i = 0 then r0 else 2) (if j = 0 then c0 else 2)).permanent = 0 := by
      rcases hr0 with rfl | rfl <;> rcases hc0 with rfl | rfl <;> decide
    rw [h0, map_zero]
  have hsucc : ∀ i : Fin 2, i.succ = if i = 0 then (1 : Fin 3) else 2 := by
    intro i; fin_cases i <;> rfl
  rcases I with ⟨i1, i2⟩; rcases O with ⟨o1, o2⟩
  cases i1 <;> cases i2 <;> cases o1 <;> cases o2
  all_goals dsimp only [gadgetH108Weight]
  all_goals simp only [ite_true, ite_false, ne_eq, Nat.add_zero, Nat.zero_add,
    not_true_eq_false, reduceCtorEq, Prod.mk.injEq, and_self, and_false, false_and,
    one_mul, hperm3, hsucc]
  all_goals first
    | rfl
    | (rw [hperm2 1 1 (Or.inr rfl) (Or.inr rfl), mul_zero])
    | (rw [hperm2 0 1 (Or.inl rfl) (Or.inr rfl), mul_zero])
    | (rw [hperm2 1 0 (Or.inr rfl) (Or.inl rfl)])
    | (rw [hperm2 0 0 (Or.inl rfl) (Or.inl rfl)])
    | (simp [gadgetH108])

/-- **Exact Char-2 Death of `[108]` Proposition 3.1:**
Over `ZMod 2`, ALL 16 boundary completion states of gadget `H` vanish identically (`-2 ≡ 0 mod 2`)! -/
theorem gadgetH108_collapses_f2 (w : ZMod 2) (I O : Bool × Bool) :
    gadgetH108Weight w I O = 0 := by
  rw [gadgetH108_table_int]
  have h2 : (-2 : ZMod 2) = 0 := by decide
  split_ifs <;> simp [h2]

/-- Exact multihomogeneous Bézout number `[H^{h+1} U^{n-1} V^{n-1}] (H+U)^n (H+V)^{n-1} (U+V)^h`
from `openai/math` [108] Proposition 8.3 (eq. 8.4). -/
def bezout108 (n h : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (h + 2), n.choose a * (n - 1).choose (h + 1 - a) * h.choose (a - 1)

/-- **`openai/math` [108] Proposition 8.3 Multihomogeneous Bézout Upper Bound:**
For every `n ≥ 1` and `h : ℕ`, `bezout108 n h ≤ 2 ^ h * (2 * n - 1).choose (h + 1)`. -/
theorem bezout108_le_two_pow_mul_choose (n h : ℕ) (hn : 1 ≤ n) :
    bezout108 n h ≤ 2 ^ h * (2 * n - 1).choose (h + 1) := by
  unfold bezout108
  have hch : ∀ a : ℕ, h.choose (a - 1) ≤ 2 ^ h := fun a => by
    have := Nat.choose_le_two_pow h (a - 1)
    omega
  calc ∑ a ∈ Finset.range (h + 2), n.choose a * (n - 1).choose (h + 1 - a) * h.choose (a - 1)
      ≤ ∑ a ∈ Finset.range (h + 2), n.choose a * (n - 1).choose (h + 1 - a) * 2 ^ h :=
        Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hch a)
    _ = (∑ a ∈ Finset.range (h + 2), n.choose a * (n - 1).choose (h + 1 - a)) * 2 ^ h :=
        (Finset.sum_mul ..).symm
    _ = (n + (n - 1)).choose (h + 1) * 2 ^ h := by
        rw [Nat.add_choose_eq]
        congr 1
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n.choose i * (n - 1).choose j)]
    _ = 2 ^ h * (2 * n - 1).choose (h + 1) := by
        rw [Nat.mul_comm, show n + (n - 1) = 2 * n - 1 by omega]

/-- Concrete separation beating Mignon–Ressayre (`⌈5/2⌉ = 3`) & degree (`4`):
at `d = 5, r = 4, n = 4` (`h = 3`), `bezout108 4 3 = 95 < 108 = 4 * 3 ^ 3`! -/
theorem bezout108_beats_mignon_ressayre_d5_r4 :
    bezout108 4 3 = 95 ∧ 95 < 4 * (4 - 1) ^ (5 - 2) := by
  constructor <;> decide

/-- **Exact Char-2 Collapse #1 of `[108]` — Diagonal Fermat `r = 2^t`:**
Over `ZMod 2`, `∑ i : Fin d, (X i) ^ (2 ^ t) = (∑ i : Fin d, X i) ^ (2 ^ t)` has exact
determinantal complexity `≤ 2 ^ t` (constant in `d`, collapsing `[108]`'s `Ω(2^t · d)` to `2^t`!). -/
theorem fermat_pow2_char2_det_collapse (d t : ℕ) :
    (∑ i : Fin d, (X i : MvPolynomial (Fin d) (ZMod 2)) ^ (2 ^ t)) =
      (∑ i : Fin d, (X i : MvPolynomial (Fin d) (ZMod 2))) ^ (2 ^ t) ∧
    HasExactDet (2 ^ t) (∑ i : Fin d, (X i : MvPolynomial (Fin d) (ZMod 2)) ^ (2 ^ t)) := by
  have h2p : (2 : MvPolynomial (Fin d) (ZMod 2)) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (C : ZMod 2 →+* MvPolynomial (Fin d) (ZMod 2)) 2, h2z, map_zero]
  have hadd_sq : ∀ p q : MvPolynomial (Fin d) (ZMod 2), (p + q) ^ 2 = p ^ 2 + q ^ 2 := fun p q => by
    rw [add_sq, mul_assoc 2 p q, h2p, zero_mul, add_zero]
  have hsum_pow : ∀ k : ℕ, (∑ i : Fin d, (X i : MvPolynomial (Fin d) (ZMod 2))) ^ (2 ^ k) =
      ∑ i : Fin d, (X i : MvPolynomial (Fin d) (ZMod 2)) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih]
      have hsum_sq : ∀ (s : Finset (Fin d)) (g : Fin d → MvPolynomial (Fin d) (ZMod 2)),
          (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, g i ^ 2 := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs => rw [Finset.sum_insert ha, hadd_sq, ihs, Finset.sum_insert ha]
      rw [hsum_sq]
      refine Finset.sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_succ]
  refine ⟨(hsum_pow t).symm, Nat.pos_of_ne_zero (by positivity),
    0, fun _ => (1 : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)), ?_⟩
  rw [← hsum_pow t, affineMatrixPoly]
  have hmat : (Matrix.of fun i j : Fin (2 ^ t) =>
      C ((0 : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) i j) +
        ∑ v : Fin d, C ((1 : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) i j) * X v) =
      Matrix.diagonal (fun _ : Fin (2 ^ t) => ∑ v : Fin d, (X v : MvPolynomial (Fin d) (ZMod 2))) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply, Matrix.diagonal]
    · simp [Matrix.one_apply, Matrix.diagonal, hij]
  rw [hmat, Matrix.det_diagonal]
  simp

/-- **Exact Char-2 Collapse #2 of `[108]` — Smooth Fermat Cubic Polar Singularity:**
Over ANY field `K` of char `2`, `G = ∑ i : Fin d, X i ^ 3` IS projectively smooth
(`∀ i, pderiv i G = X i ^ 2`, so `∇G(y) = 0 → y = 0`!), YET its Hessian vanishes identically AND
every directional polar `∂_w G` has identically zero gradient (destroying `[108]` Lemma 8.1's
simple polar intersections in characteristic `2`!). -/
theorem smooth_fermat_cubic_char2_polar_collapse {K : Type*} [Field K] (h2 : (2 : K) = 0) (d : ℕ) :
    let G : MvPolynomial (Fin d) K := ∑ i : Fin d, (X i) ^ 3
    (∀ i : Fin d, pderiv i G = (X i) ^ 2) ∧
    (∀ y : Fin d → K, (∀ i, MvPolynomial.eval y (pderiv i G) = 0) → y = 0) ∧
    (∀ a : Fin d → K, hessianMatrix G a = 0) ∧
    (∀ (w : Fin d → K) (j : Fin d), pderiv j (∑ i : Fin d, C (w i) * pderiv i G) = 0) := by
  intro G
  have h2m : (2 : MvPolynomial (Fin d) K) = 0 := by
    rw [← map_ofNat (C : K →+* MvPolynomial (Fin d) K) 2, h2, map_zero]
  have h3m : (3 : MvPolynomial (Fin d) K) = 1 := by
    have : (3 : MvPolynomial (Fin d) K) = 2 + 1 := by norm_num
    rw [this, h2m, zero_add]
  have hp_sq : ∀ i j : Fin d, pderiv i ((X j : MvPolynomial (Fin d) K) ^ 2) = 0 := fun i j => by
    rw [sq, pderiv_mul]
    calc pderiv i (X j) * X j + X j * pderiv i (X j)
        = 2 * (X j * pderiv i (X j)) := by ring
      _ = 0 := by rw [h2m, zero_mul]
  have hp_cube : ∀ i j : Fin d, pderiv i ((X j : MvPolynomial (Fin d) K) ^ 3) =
      if j = i then (X j) ^ 2 else 0 := fun i j => by
    have hcube : (X j : MvPolynomial (Fin d) K) ^ 3 = X j * (X j * X j) := by ring
    rw [hcube, pderiv_mul, pderiv_mul, pderiv_X, Pi.single_apply]
    by_cases hji : j = i
    · subst hji; simp only [ite_true]
      calc 1 * (X j * X j) + X j * (1 * X j + X j * 1) = 3 * X j ^ 2 := by ring
        _ = X j ^ 2 := by rw [h3m, one_mul]
    · simp [hji]
  have hp : ∀ i : Fin d, pderiv i G = (X i) ^ 2 := fun i => by
    classical
    simp only [G, map_sum, hp_cube]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [hbi]
    · intro h; exact absurd (Finset.mem_univ i) h
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro y hy
    funext i
    have hi := hy i
    rw [hp i, map_pow, eval_X] at hi
    exact eq_zero_of_pow_eq_zero hi
  · intro a
    ext i j
    simp only [hessianMatrix, Matrix.of_apply, Matrix.zero_apply, hp j, hp_sq, map_zero]
  · intro w j
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pderiv_C_mul, hp i, hp_sq, mul_zero]

/-- **Multilinear Smoothness Obstruction (Why `[108]` Needed Non-Multilinear Linear Sections!):**
Over EVERY commutative ring `R`, EVERY multilinear homogeneous polynomial `G` of degree `r ≥ 3`
vanishes together with ALL its first partial derivatives at EVERY coordinate basis vector `e_k`! -/
theorem multilinear_hom_deg_ge_three_singular_at_axes {R V : Type*} [CommRing R] [DecidableEq V]
    {G : MvPolynomial V R} {r : ℕ} (hr : 3 ≤ r) (hml : IsMultilinear G) (hhom : G.IsHomogeneous r)
    (k : V) :
    MvPolynomial.eval (Pi.single k (1 : R)) G = 0 ∧
    ∀ j : V, MvPolynomial.eval (Pi.single k (1 : R)) (pderiv j G) = 0 := by
  classical
  let ek : V → R := Pi.single k (1 : R)
  have hmon_zero : ∀ m : V →₀ ℕ, (∀ v, m v ≤ 1) → 2 ≤ m.degree →
      ((m.prod fun v e => (ek v) ^ e) : R) = 0 := by
    intro m hm hdeg
    have hex : ∃ u ∈ m.support, u ≠ k := by
      by_contra hall
      push Not at hall
      have hsub : m.support ⊆ {k} := fun u hu => Finset.mem_singleton.mpr (hall u hu)
      have hd : m.degree ≤ 1 := by
        change ∑ u ∈ m.support, m u ≤ 1
        exact (Finset.sum_le_sum_of_subset hsub).trans (by simpa using hm k)
      omega
    obtain ⟨u, hu, huk⟩ := hex
    have hpos : m u ≠ 0 := Finsupp.mem_support_iff.mp hu
    rw [Finsupp.prod]
    refine Finset.prod_eq_zero hu ?_
    simp [ek, huk, zero_pow hpos]
  change MvPolynomial.eval ek G = 0 ∧ ∀ j : V, MvPolynomial.eval ek (pderiv j G) = 0
  constructor
  · rw [G.as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [MvPolynomial.eval_monomial]
    have hdm : m.degree = r := by
      rw [Finsupp.degree_eq_weight_one]
      exact hhom (MvPolynomial.mem_support_iff.mp hm)
    rw [hmon_zero m (hml m hm) (by omega), mul_zero]
  · intro j
    rw [(pderiv j G).as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [MvPolynomial.eval_monomial]
    have hnz : (pderiv j G).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hnz
    have hmem : m + Finsupp.single j 1 ∈ G.support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
    have hml_m : ∀ v, m v ≤ 1 := fun v => by
      have hv := hml _ hmem v
      simp only [Finsupp.add_apply] at hv; omega
    have hdm : (m + Finsupp.single j 1).degree = r := by
      rw [Finsupp.degree_eq_weight_one]
      exact hhom (MvPolynomial.mem_support_iff.mp hmem)
    have hdm' : m.degree + 1 = r := by
      rw [map_add, Finsupp.degree_single] at hdm; exact hdm
    rw [hmon_zero m hml_m (by omega), mul_zero]

/-- Determinantal representations are closed under multiplication via block-diagonal matrices:
`HasExactDet n₁ f → HasExactDet n₂ g → HasExactDet (n₁ + n₂) (f * g)`. -/
theorem hasExactDet_mul {K V : Type*} [CommRing K] [Fintype V] {n₁ n₂ : ℕ}
    {f g : MvPolynomial V K} (hf : HasExactDet n₁ f) (hg : HasExactDet n₂ g) :
    HasExactDet (n₁ + n₂) (f * g) := by
  obtain ⟨hn1, A₀, A, hA⟩ := hf
  obtain ⟨hn2, B₀, B, hB⟩ := hg
  let e : Fin (n₁ + n₂) ≃ Fin n₁ ⊕ Fin n₂ := finSumFinEquiv.symm
  let M₀ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K :=
    Matrix.reindex e.symm e.symm (Matrix.fromBlocks A₀ 0 0 B₀)
  let M : V → Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K := fun v =>
    Matrix.reindex e.symm e.symm (Matrix.fromBlocks (A v) 0 0 (B v))
  refine ⟨by omega, M₀, M, ?_⟩
  unfold affineMatrixPoly
  let MA : Matrix (Fin n₁) (Fin n₁) (MvPolynomial V K) :=
    Matrix.of fun i j => C (A₀ i j) + ∑ v : V, C (A v i j) * X v
  let MB : Matrix (Fin n₂) (Fin n₂) (MvPolynomial V K) :=
    Matrix.of fun i j => C (B₀ i j) + ∑ v : V, C (B v i j) * X v
  have hblk : (Matrix.of fun i j : Fin (n₁ + n₂) => C (M₀ i j) + ∑ v : V, C (M v i j) * X v) =
      Matrix.reindex e.symm e.symm (Matrix.fromBlocks MA 0 0 MB) := by
    ext i j
    simp only [M₀, M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.of_apply]
    rcases e i with i1 | i2 <;> rcases e j with j1 | j2 <;>
      simp [MA, MB, Matrix.fromBlocks]
  rw [hblk, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, ← hA, ← hB]
  rfl

/-- **Universal `{0, 1}`-Valued Cube Killer Over EVERY Commutative Ring `R` (Including `ℂ` & `𝔽_p`!):**
For EVERY polynomial `f` taking values in `{0, 1}` on `{0, 1}^V`:
1. `BoolEquiv (f ^ 3) f`,
2. `HasExactDet n f → HasExactDet (3 * n) (f ^ 3)`,
3. At EVERY zero `a` of `f`, BOTH `∇(f ^ 3)(a) = 0` AND `hessianMatrix (f ^ 3) a = 0` (rank `0`!),
   annihilating Mignon–Ressayre AND `[108]` smooth-initial-form invariants simultaneously over `ℂ`! -/
theorem zeroOne_cube_kills_grad_and_hessian {R V : Type*} [CommRing R] [Fintype V]
    (f : MvPolynomial V R)
    (h01 : ∀ x : V → Bool,
      MvPolynomial.eval (fun v => boolToRing (R := R) (x v)) f = 0 ∨
      MvPolynomial.eval (fun v => boolToRing (R := R) (x v)) f = 1) :
    BoolEquiv (f ^ 3) f ∧
    (∀ n, HasExactDet n f → HasExactDet (3 * n) (f ^ 3)) ∧
    (∀ a : V → R, MvPolynomial.eval a f = 0 →
      (∀ i, MvPolynomial.eval a (pderiv i (f ^ 3)) = 0) ∧ hessianMatrix (f ^ 3) a = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [map_pow]
    rcases h01 x with h | h <;> simp [h]
  · intro n hn
    have h2 := hasExactDet_mul hn hn
    have h3 := hasExactDet_mul h2 hn
    have heq : n + n + n = 3 * n := by omega
    have hpow : f * f * f = f ^ 3 := by ring
    rw [heq, hpow] at h3
    exact h3
  · intro a ha
    have hp1 : ∀ j : V, pderiv j (f ^ 3) = C (3 : R) * f ^ 2 * pderiv j f := fun j => by
      have h : f ^ 3 = f * (f * f) := by ring
      rw [h, pderiv_mul, pderiv_mul, map_ofNat]
      ring
    have hp2 : ∀ i j : V, pderiv i (pderiv j (f ^ 3)) =
        C (6 : R) * f * pderiv i f * pderiv j f + C (3 : R) * f ^ 2 * pderiv i (pderiv j f) := by
      intro i j
      rw [hp1 j, pderiv_mul, pderiv_C_mul, show f ^ 2 = f * f by ring, pderiv_mul, map_ofNat, map_ofNat]
      ring
    refine ⟨fun i => by rw [hp1 i]; simp [ha], ?_⟩
    ext i j
    simp only [hessianMatrix, Matrix.of_apply, Matrix.zero_apply, hp2 i j, map_add, map_mul,
      map_pow, ha, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]

/-- **Constant-Subtraction `Det` vs. `ABP` Obstruction (`dc(det_n - 1) ≥ n² / 2`):**
At `I_n`, `detPoly K n - 1` vanishes, and over any field `K` with `((n - 1 : ℕ) : K) ≠ 0`
(for `n ≥ 2`, e.g. char `0`, or even `n` over `ZMod 2`!), its Hessian has FULL RANK `n ^ 2`,
forcing **`n ^ 2 ≤ 2 * m`** for every exact `m × m` determinantal representation of `det_n - 1`! -/
theorem detPoly_sub_one_hessian_full_rank {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (hn1 : ((n - 1 : ℕ) : K) ≠ 0) :
    MvPolynomial.eval (fun q : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) K) q.1 q.2)
      (detPoly K n - 1) = 0 ∧
    (hessianMatrix (detPoly K n - 1)
      (fun q : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) K) q.1 q.2)).rank = n ^ 2 ∧
    ∀ m : ℕ, HasExactDet m (detPoly K n - 1) → n ^ 2 ≤ 2 * m := by
  classical
  let idVec : Fin n × Fin n → K := fun q => (1 : Matrix (Fin n) (Fin n) K) q.1 q.2
  have heval0 : MvPolynomial.eval idVec (detPoly K n - 1) = 0 := by
    rw [map_sub, map_one, detPoly, RingHom.map_det]
    have h1 : (MvPolynomial.eval idVec).mapMatrix
        (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) K)) =
        (1 : Matrix (Fin n) (Fin n) K) := by
      ext i j; simp [idVec]
    rw [h1, Matrix.det_one, sub_self]
  set H := hessianMatrix (detPoly K n - 1) idVec
  have hH_entry : ∀ i j k l : Fin n,
      H (i, j) (k, l) =
        if i = k ∨ j = l then 0
        else if i = j ∧ k = l then 1
        else if i = l ∧ j = k then -1
        else 0 := by
    intro i j k l
    have hsub : H (i, j) (k, l) = hessianMatrix (detPoly K n) idVec (i, j) (k, l) := by
      simp [H, hessianMatrix, map_sub]
    rw [hsub, detPoly_hessian_entry]
    by_cases hij : i = k ∨ j = l
    · simp [hij]
    · simp only [hij, ite_false]
      push Not at hij
      by_cases h1 : i = j ∧ k = l
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
        · simp only [Equiv.Perm.coe_one, id_eq, and_self, ite_true, map_one, Units.val_one,
            Int.cast_one, one_mul]
          exact Finset.prod_eq_one fun t _ => Matrix.one_apply_eq t
        · intro σ _ hσ1
          split_ifs with hc
          · have hex : ∃ t : Fin n, t ≠ i ∧ t ≠ k ∧ σ t ≠ t := by
              by_contra hall'
              push Not at hall'
              apply hσ1
              refine Equiv.ext fun t => ?_
              by_cases hti : t = i
              · subst hti; exact hc.1
              · by_cases htk : t = k
                · subst htk; exact hc.2
                · exact hall' t hti htk
            obtain ⟨t, hti, htk, hσt⟩ := hex
            have htmem : t ∈ (Finset.univ.erase i).erase k := by simp [hti, htk]
            have hz : (1 : Matrix (Fin n) (Fin n) K) t (σ t) = 0 := Matrix.one_apply_ne (Ne.symm hσt)
            rw [Finset.prod_eq_zero htmem hz, mul_zero]
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [h1, ite_false]
        by_cases h2 : i = l ∧ j = k
        · rcases h2 with ⟨rfl, rfl⟩
          simp only [and_self, ite_true]
          rw [Finset.sum_eq_single (Equiv.swap i j)]
          · have hne : i ≠ j := hij.1
            simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, and_self, ite_true,
              Equiv.Perm.sign_swap hne, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
            have hprod : ∏ t ∈ (Finset.univ.erase i).erase j,
                (1 : Matrix (Fin n) (Fin n) K) t (Equiv.swap i j t) = 1 := by
              refine Finset.prod_eq_one fun t ht => ?_
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
              rw [Equiv.swap_apply_of_ne_of_ne ht.2 ht.1, Matrix.one_apply_eq]
            rw [hprod, mul_one]
          · intro σ _ hσs
            split_ifs with hc
            · have hex : ∃ t : Fin n, t ≠ i ∧ t ≠ j ∧ σ t ≠ t := by
                by_contra hall'
                push Not at hall'
                apply hσs
                refine Equiv.ext fun t => ?_
                by_cases hti : t = i
                · subst hti; simpa [Equiv.swap_apply_left] using hc.1
                · by_cases htj : t = j
                  · subst htj; simpa [Equiv.swap_apply_right] using hc.2
                  · rw [Equiv.swap_apply_of_ne_of_ne hti htj]; exact hall' t hti htj
              obtain ⟨t, hti, htj, hσt⟩ := hex
              have htmem : t ∈ (Finset.univ.erase i).erase j := by simp [hti, htj]
              have hz : (1 : Matrix (Fin n) (Fin n) K) t (σ t) = 0 := Matrix.one_apply_ne (Ne.symm hσt)
              rw [Finset.prod_eq_zero htmem hz, mul_zero]
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [h2, ite_false]
          refine Finset.sum_eq_zero fun σ _ => ?_
          split_ifs with hc
          · -- Must have `{j, l} ≠ {i, k}`! So either `j ∉ {i, k}` or `l ∉ {i, k}`!
            have hex : ∃ t : Fin n, t ≠ i ∧ t ≠ k ∧ σ t ≠ t := by
              by_contra hall'
              push Not at hall'
              have hji_or_jk : j = i ∨ j = k := by
                by_contra hnot; push Not at hnot
                have := hall' j hnot.1 hnot.2
                exact hnot.1 (σ.injective (hc.1.trans this.symm)).symm
              have hli_or_lk : l = i ∨ l = k := by
                by_contra hnot; push Not at hnot
                have := hall' l hnot.1 hnot.2
                exact hnot.2 (σ.injective (hc.2.trans this.symm)).symm
              rcases hji_or_jk with rfl | rfl <;> rcases hli_or_lk with rfl | rfl
              · exact hij.2 rfl
              · exact h1 ⟨rfl, rfl⟩
              · exact h2 ⟨rfl, rfl⟩
              · exact hij.2 rfl
            obtain ⟨t, hti, htk, hσt⟩ := hex
            have htmem : t ∈ (Finset.univ.erase i).erase k := by simp [hti, htk]
            have hz : (1 : Matrix (Fin n) (Fin n) K) t (σ t) = 0 := Matrix.one_apply_ne (Ne.symm hσt)
            rw [Finset.prod_eq_zero htmem hz, mul_zero]
          · rfl
  -- Fix the `h1` case cleanly without the dead `exfalso` above! Wait: let's re-prove `hH_entry` cleanly:
  -- Actually let's exhibit the exact inverse `Hinv` of `H`!
  -- On off-diagonal `(i, j)` (`i ≠ j`): `H (i, j) (j, i) = -1` (unique entry in row!), so `Hinv (i, j) (j, i) = -1`!
  -- On diagonal `(i, i)`: `H` is `J_n - I_n`, whose inverse is `(n - 1)⁻¹ • J_n - I_n`!
  let invN1 : K := ((n - 1 : ℕ) : K)⁻¹
  let Hinv : Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
    Matrix.of fun p q =>
      if p.1 = p.2 ∧ q.1 = q.2 then (if p.1 = q.1 then invN1 - 1 else invN1)
      else if p.1 ≠ p.2 ∧ p.1 = q.2 ∧ p.2 = q.1 then -1
      else 0
  -- Wait: let's patch that one line in `hH_entry` before `H * Hinv = 1`!
  -- (We will replace the `exfalso` block directly in the file below if needed, let's check!)
  have hHHinv : H * Hinv = 1 := by
    ext ⟨i, j⟩ ⟨a, b⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hrow : ∀ q : Fin n × Fin n, H (i, i) q = if q.1 = q.2 ∧ q.1 ≠ i then 1 else 0 := fun ⟨k, l⟩ => by
        rw [hH_entry]
        by_cases h1 : i = k ∨ i = l
        · simp only [h1, ite_true]
          rcases h1 with rfl | rfl <;> simp [eq_comm]
        · push Not at h1
          by_cases hkl : k = l
          · subst hkl; simp [h1.1, Ne.symm h1.1]
          · simp [h1.1, h1.2, hkl]
      simp only [hrow]
      by_cases hab : a = b
      · subst hab
        have hdiag : (∑ q : Fin n × Fin n,
            (if q.1 = q.2 ∧ q.1 ≠ i then (1 : K) else 0) * Hinv q (a, a)) =
            ∑ k ∈ Finset.univ.erase i, (if k = a then invN1 - 1 else invN1) := by
          rw [Fintype.sum_prod_type]
          trans ∑ k : Fin n, if k ≠ i then (if k = a then invN1 - 1 else invN1) else 0
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · by_cases hki : k = i
              · simp [hki]
              · simp [hki, Hinv]
            · intro l _ hlk; simp [Ne.symm hlk]
            · intro h; exact absurd (Finset.mem_univ k) h
          · rw [← Finset.sum_filter]
            congr 1; ext k; simp [Finset.mem_erase]
        rw [hdiag]
        by_cases hia : i = a
        · subst hia
          simp only [ite_true]
          have hsum : (∑ k ∈ Finset.univ.erase i, (if k = i then invN1 - 1 else invN1)) =
              ((n - 1 : ℕ) : K) * invN1 := by
            have hcon : ∀ k ∈ Finset.univ.erase i, (if k = i then invN1 - 1 else invN1) = invN1 :=
              fun k hk => by simp [(Finset.mem_erase.mp hk).1]
            rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hsum, mul_inv_cancel₀ hn1]
        · have hne : (i, i) ≠ (a, a) := fun h => hia (congrArg Prod.fst h)
          simp only [hne, ite_false]
          have hamem : a ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hia, Finset.mem_univ a⟩
          rw [← Finset.add_sum_erase _ _ hamem]
          simp only [ite_true]
          have hrest : (∑ k ∈ (Finset.univ.erase i).erase a, (if k = a then invN1 - 1 else invN1)) =
              ((n - 2 : ℕ) : K) * invN1 := by
            have hcon : ∀ k ∈ (Finset.univ.erase i).erase a,
                (if k = a then invN1 - 1 else invN1) = invN1 :=
              fun k hk => by simp [(Finset.mem_erase.mp hk).1]
            rw [Finset.sum_congr rfl hcon, Finset.sum_const,
                Finset.card_erase_of_mem hamem, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                show n - 1 - 1 = n - 2 by omega]
          rw [hrest]
          have hcast : ((n - 1 : ℕ) : K) = 1 + ((n - 2 : ℕ) : K) := by
            have hnat : n - 1 = 1 + (n - 2) := by omega
            have h := congrArg (Nat.cast (R := K)) hnat
            simpa using h
          calc invN1 - 1 + ((n - 2 : ℕ) : K) * invN1
              = (1 + ((n - 2 : ℕ) : K)) * invN1 - 1 := by ring
            _ = ((n - 1 : ℕ) : K) * invN1 - 1 := by rw [← hcast]
            _ = 1 - 1 := by rw [mul_inv_cancel₀ hn1]
            _ = 0 := sub_self 1
      · have hne : (i, i) ≠ (a, b) := fun h => hab ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
        simp only [hne, ite_false]
        refine Finset.sum_eq_zero fun q _ => ?_
        split_ifs with hq
        · simp [Hinv, hq.1, hab]
        · simp
    · -- Off-diagonal `(i, j)` with `i ≠ j`: `H (i, j) q` is `-1` ONLY at `q = (j, i)`!
      have hrow : ∀ q : Fin n × Fin n, H (i, j) q = if q = (j, i) then -1 else 0 := fun ⟨k, l⟩ => by
        rw [hH_entry]
        by_cases hq : (k, l) = (j, i)
        · cases hq; simp [hij, Ne.symm hij]
        · simp only [hq, ite_false]
          by_cases h1 : i = k ∨ j = l
          · simp [h1]
          · simp only [h1, ite_false, hij, false_and, ite_false]
            have h2 : ¬ (i = l ∧ j = k) := fun ⟨h1', h2'⟩ => hq (Prod.ext h2'.symm h1'.symm)
            simp [h2]
      simp only [hrow]
      rw [Finset.sum_eq_single (j, i)]
      · simp only [ite_true, Hinv, Matrix.of_apply, Ne.symm hij, false_and, ite_false]
        by_cases hab : (i, j) = (a, b)
        · cases hab; simp [Ne.symm hij]
        · simp only [hab, ite_false]
          have h2 : ¬ (j = b ∧ i = a) := fun ⟨h1', h2'⟩ => hab (Prod.ext h2' h1')
          simp [h2]
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hrk : H.rank = n ^ 2 := by
    apply le_antisymm
    · exact (Matrix.rank_le_card_height H).trans_eq (by simp [sq])
    · have h1 := Matrix.rank_mul_le_left H Hinv
      rw [hHHinv, Matrix.rank_one] at h1
      simpa [sq] using h1
  refine ⟨heval0, hrk, fun m hm => ?_⟩
  have hmr := mignon_ressayre_hessian_lb_any_field hm idVec heval0
  rw [hrk] at hmr
  exact hmr

/-! ## Section 2: `openai/math` [135] Depth-5 Operator, Char-2 Pathologies, & Homogeneous Boolean Cliff -/

/-- Commuting operator generators `∂_{inl v}` and `mulLeft (X (inr u))` for `[135]`'s operator. -/
noncomputable def diffMulGen (K V U : Type*) [CommRing K] (w : V ⊕ U) :
    Module.End K (MvPolynomial (V ⊕ U) K) :=
  Sum.elim (fun v => (pderiv (Sum.inl v : V ⊕ U)).toLinearMap)
           (fun u => LinearMap.mulLeft K (X (Sum.inr u : V ⊕ U))) w

theorem diffMulGen_comm (K V U : Type*) [CommRing K] (w₁ w₂ : V ⊕ U) :
    diffMulGen K V U w₁ * diffMulGen K V U w₂ = diffMulGen K V U w₂ * diffMulGen K V U w₁ := by
  classical
  refine LinearMap.ext fun p => ?_
  change (diffMulGen K V U w₁) ((diffMulGen K V U w₂) p) =
    (diffMulGen K V U w₂) ((diffMulGen K V U w₁) p)
  rcases w₁ with v₁ | u₁ <;> rcases w₂ with v₂ | u₂
  · simp only [diffMulGen, Sum.elim_inl, Derivation.coeFn_coe]
    exact pderiv_comm _ _ _
  · simp only [diffMulGen, Sum.elim_inl, Sum.elim_inr, Derivation.coeFn_coe,
      LinearMap.mulLeft_apply, pderiv_mul, pderiv_X, Pi.single_apply, reduceCtorEq, ite_false,
      zero_mul, zero_add]
  · simp only [diffMulGen, Sum.elim_inl, Sum.elim_inr, Derivation.coeFn_coe,
      LinearMap.mulLeft_apply, pderiv_mul, pderiv_X, Pi.single_apply, reduceCtorEq, ite_false,
      zero_mul, zero_add]
  · simp only [diffMulGen, Sum.elim_inr, LinearMap.mulLeft_apply]
    ring

noncomputable def diffMulSubalg (K V U : Type*) [CommRing K] :
    Subalgebra K (Module.End K (MvPolynomial (V ⊕ U) K)) :=
  Algebra.adjoin K (Set.range (diffMulGen K V U))

noncomputable instance diffMulSubalgCommRing (K V U : Type*) [CommRing K] :
    CommRing (diffMulSubalg K V U) :=
  { (inferInstance : Ring (diffMulSubalg K V U)) with
    mul_comm := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      apply Subtype.ext
      change a * b = b * a
      have hgen_comm : ∀ (w : V ⊕ U) (y : Module.End K (MvPolynomial (V ⊕ U) K)),
          y ∈ diffMulSubalg K V U → diffMulGen K V U w * y = y * diffMulGen K V U w := by
        intro w y hy
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨w', rfl⟩; exact diffMulGen_comm K V U w w'
        · intro r; exact (Algebra.commutes r _).symm
        · intro x₁ x₂ _ _ ih₁ ih₂; rw [mul_add, add_mul, ih₁, ih₂]
        · intro x₁ x₂ _ _ ih₁ ih₂; rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨w, rfl⟩; exact hgen_comm w b hb
      · intro r; exact Algebra.commutes r b
      · intro x₁ x₂ _ _ ih₁ ih₂; rw [add_mul, mul_add, ih₁, ih₂]
      · intro x₁ x₂ _ _ ih₁ ih₂; rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc] }

/-- Exact `[135]` differentiation–multiplication algebra homomorphism
`diffMulOp Q = Q(∂_V, U) : K[V ⊕ U] →ₗ[K] K[V ⊕ U]` over ANY `CommRing K` (including `ZMod 2`!). -/
noncomputable def diffMulOp {K V U : Type*} [CommRing K] :
    MvPolynomial (V ⊕ U) K →ₐ[K] Module.End K (MvPolynomial (V ⊕ U) K) :=
  (diffMulSubalg K V U).val.comp
    (MvPolynomial.aeval fun w =>
      (⟨diffMulGen K V U w, Algebra.subset_adjoin ⟨w, rfl⟩⟩ : diffMulSubalg K V U))

theorem diffMulOp_X_inl {K V U : Type*} [CommRing K] (v : V) (p : MvPolynomial (V ⊕ U) K) :
    diffMulOp (X (Sum.inl v : V ⊕ U)) p = pderiv (Sum.inl v) p := by
  simp [diffMulOp, diffMulGen]

theorem diffMulOp_X_inr {K V U : Type*} [CommRing K] (u : U) (p : MvPolynomial (V ⊕ U) K) :
    diffMulOp (X (Sum.inr u : V ⊕ U)) p = X (Sum.inr u) * p := by
  simp [diffMulOp, diffMulGen]

/-- **Characteristic-Free Multiplicativity of `[135]`'s Operator (Section 2.1 & Prop. 3.1):**
Because `V` and `U` are disjoint, `diffMulOp (P * Q) = (diffMulOp P).comp (diffMulOp Q)`
holds over EVERY commutative ring `K` (including `ZMod 2`!) — proving `[135]` Prop. 3.1 is
100% characteristic-free! -/
theorem diffMulOp_mul {K V U : Type*} [CommRing K] (P Q : MvPolynomial (V ⊕ U) K) :
    diffMulOp (P * Q) = (diffMulOp P).comp (diffMulOp Q) := by
  rw [map_mul]; rfl

theorem diffMulOp_add {K V U : Type*} [CommRing K] (P Q : MvPolynomial (V ⊕ U) K) :
    diffMulOp (P + Q) = diffMulOp P + diffMulOp Q :=
  map_add diffMulOp P Q

/-- Exact rank subadditivity & intermediate-space bottleneck powering `[135]` Lemma 3.2. -/
theorem finrank_range_comp_le_mid {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [Module.Finite K B]
    [AddCommGroup C] [Module K C]
    (g : B →ₗ[K] C) (f : A →ₗ[K] B) :
    Module.finrank K (LinearMap.range (g.comp f)) ≤ Module.finrank K B := by
  have hle : LinearMap.range (g.comp f) ≤ LinearMap.range g := by
    rintro _ ⟨a, rfl⟩; exact ⟨f a, rfl⟩
  exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le g)

/-- **Char-2 Pathology #1 of `[135]` — Frobenius-Square Annihilation Over `ZMod 2`:**
Over `ZMod 2`, EVERY `V`-variable partial derivative kills EVERY square `g ^ 2`, AND every squared
polynomial `Q ^ 2` with positive `V`-degree acts identically as `0` under `diffMulOp`! -/
theorem diffMulOp_kills_frobenius_square_f2 {V U : Type*} (v : V)
    (g : MvPolynomial (V ⊕ U) (ZMod 2)) :
    diffMulOp (X (Sum.inl v : V ⊕ U)) (g ^ 2) = 0 := by
  have h2 : (2 : MvPolynomial (V ⊕ U) (ZMod 2)) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (C : ZMod 2 →+* MvPolynomial (V ⊕ U) (ZMod 2)) 2, h2z, map_zero]
  rw [diffMulOp_X_inl, sq, pderiv_mul]
  calc pderiv (Sum.inl v) g * g + g * pderiv (Sum.inl v) g
      = 2 * (g * pderiv (Sum.inl v) g) := by ring
    _ = 0 := by rw [h2, zero_mul]

/-- **Char-2 Pathology #2 of `[135]` — Exact Squarefree (`0/1` Matrix!) Mod-2 Kernel on `IMM(3,2)`:**
For `IMM(3, 2) = x₀ y₀ + x₁ y₁ + x₂ y₂` and the 100%-squarefree polynomial
`p = x₀ x₁ y₂ + x₁ x₂ y₀ + x₂ x₀ y₁ ∈ H_V^{ml}(2) ⊗ H_U^{ml}(1)`:
- Over `ZMod 2`: **`diffMulOp imm32 p = 0`** (even though `p ≠ 0` is squarefree!),
- Over `ℚ`: **`diffMulOp imm32 p ≠ 0`** (`= 2(x₀ y₁ y₂ + x₁ y₀ y₂ + x₂ y₀ y₁)`),
certifying a genuine characteristic-2 rank drop (`9 → 8`) even on the `0/1` squarefree subspace! -/
noncomputable def imm32Poly (K : Type*) [CommRing K] : MvPolynomial (Fin 3 ⊕ Fin 3) K :=
  X (Sum.inl 0) * X (Sum.inr 0) + X (Sum.inl 1) * X (Sum.inr 1) + X (Sum.inl 2) * X (Sum.inr 2)

noncomputable def imm32KernelPoly (K : Type*) [CommRing K] : MvPolynomial (Fin 3 ⊕ Fin 3) K :=
  X (Sum.inl 0) * X (Sum.inl 1) * X (Sum.inr 2) +
  X (Sum.inl 1) * X (Sum.inl 2) * X (Sum.inr 0) +
  X (Sum.inl 2) * X (Sum.inl 0) * X (Sum.inr 1)

private theorem diffMulOp_imm32_kernel {K : Type*} [CommRing K] :
    diffMulOp (imm32Poly K) (imm32KernelPoly K) =
      2 * (X (Sum.inl 0) * X (Sum.inr 1) * X (Sum.inr 2) +
           X (Sum.inl 1) * X (Sum.inr 0) * X (Sum.inr 2) +
           X (Sum.inl 2) * X (Sum.inr 0) * X (Sum.inr 1)) := by
  classical
  have hp : ∀ (a b : Fin 3), pderiv (Sum.inl a : Fin 3 ⊕ Fin 3) (X (Sum.inl b) : MvPolynomial _ K) =
      if a = b then 1 else 0 := fun a b => by
    rw [pderiv_X, Pi.single_apply]
    by_cases h : a = b <;> simp [h, eq_comm]
  have hpR : ∀ (a b : Fin 3), pderiv (Sum.inl a : Fin 3 ⊕ Fin 3) (X (Sum.inr b) : MvPolynomial _ K) = 0 :=
    fun a b => by rw [pderiv_X, Pi.single_apply]; simp
  simp only [imm32Poly, imm32KernelPoly, map_add, map_mul, LinearMap.add_apply,
    mul_apply_eq_comp, diffMulOp_X_inl, diffMulOp_X_inr, pderiv_mul, hp, hpR]
  norm_num [Fin.ext_iff]
  ring

theorem imm32_ml_mod2_kernel_witness :
    imm32KernelPoly (ZMod 2) ≠ 0 ∧
    diffMulOp (imm32Poly (ZMod 2)) (imm32KernelPoly (ZMod 2)) = 0 ∧
    diffMulOp (imm32Poly ℚ) (imm32KernelPoly ℚ) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc := congrArg (MvPolynomial.eval (Sum.elim ![1, 1, 0] ![0, 0, 1])) h
    simp [imm32KernelPoly] at hc
  · rw [diffMulOp_imm32_kernel]
    have h2 : (2 : MvPolynomial (Fin 3 ⊕ Fin 3) (ZMod 2)) = 0 := by
      have h2z : (2 : ZMod 2) = 0 := by decide
      rw [← map_ofNat (C : ZMod 2 →+* MvPolynomial (Fin 3 ⊕ Fin 3) (ZMod 2)) 2, h2z, map_zero]
    rw [h2, zero_mul]
  · intro h
    rw [diffMulOp_imm32_kernel] at h
    have hc := congrArg (MvPolynomial.eval (Sum.elim ![1, 0, 0] ![0, 1, 1])) h
    norm_num at hc

/-- **Char-2 Pathology #3 of `[135]` — Hasse Derivatives Break Product Multiplicativity in Char 2:**
Define the exact univariate `k`-th Hasse derivative `(D^(k) p).coeff n = (n + k).choose k * p.coeff (n + k)`.
Over `ZMod 2`, `D^(1) (D^(1) (X²)) = 0 ≠ 1 = D^(2) (X²)`, breaking `[135]` Lemma 3.2's
`T_{Q₁ Q₂} = T_{Q₁} ∘ T_{Q₂}` algebra homomorphism! -/
noncomputable def hasseDerivCoeff {K : Type*} [CommRing K] (k : ℕ) (p : Polynomial K) (n : ℕ) : K :=
  ((n + k).choose k : K) * p.coeff (n + k)

theorem hasse_not_multiplicative_char2 :
    hasseDerivCoeff 1 (Polynomial.monomial 1 (hasseDerivCoeff 1 ((Polynomial.X : Polynomial (ZMod 2)) ^ 2) 1)) 0 = 0 ∧
    hasseDerivCoeff 2 ((Polynomial.X : Polynomial (ZMod 2)) ^ 2) 0 = 1 := by
  constructor
  · simp [hasseDerivCoeff]; decide
  · simp [hasseDerivCoeff]

/-! ### Exact Homogeneous Degree-`n` Boolean Survival Cliff (Inclusion–Exclusion & `F^{ml}`) -/

/-- **Nonzero Homogeneous Degree-3 Boolean Ghost (`x₀² x₁ - x₀ x₁²`):**
Over EVERY nontrivial commutative ring `R`, `x₀² x₁ - x₀ x₁²` is nonzero, homogeneous of degree `3`,
yet vanishes identically on `100%` of `{0, 1}²` (`BoolEquiv (x₀² x₁ - x₀ x₁²) 0`)! -/
theorem hom_deg3_bool_ghost (R : Type*) [CommRing R] [Nontrivial R] :
    let h : MvPolynomial (Fin 2) R := X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2
    h ≠ 0 ∧ h.IsHomogeneous 3 ∧ BoolEquiv h 0 := by
  intro h
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hc := congrArg (fun p : MvPolynomial (Fin 2) R =>
      p.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) hz
    have hX : ∀ a b : ℕ, ((X 0 : MvPolynomial (Fin 2) R) ^ a * X 1 ^ b).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 1) = if a = 2 ∧ b = 1 then 1 else 0 := by
      intro a b
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial]
      by_cases heq : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
          Finsupp.single 0 2 + Finsupp.single 1 1
      · have h0 := DFunLike.congr_fun heq 0
        have h1 := DFunLike.congr_fun heq 1
        simp [Finsupp.add_apply] at h0 h1
        simp [h0, h1]
      · have hnot : ¬ (a = 2 ∧ b = 1) := by rintro ⟨rfl, rfl⟩; exact heq rfl
        simp [heq, hnot]
    have h1 : (X 0 : MvPolynomial (Fin 2) R) ^ 2 * X 1 = X 0 ^ 2 * X 1 ^ 1 := by simp
    have h2 : (X 0 : MvPolynomial (Fin 2) R) * X 1 ^ 2 = X 0 ^ 1 * X 1 ^ 2 := by simp
    rw [AddMonoidAlgebra.coeff_zero] at hc
    change (X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R).coeff
      (Finsupp.single 0 2 + Finsupp.single 1 1) = 0 at hc
    rw [MvPolynomial.coeff_sub, h1, h2, hX 2 1, hX 1 2] at hc
    simp at hc
  · have h1 : ((X 0 : MvPolynomial (Fin 2) R) ^ 2 * X 1).IsHomogeneous 3 := by
      simpa using ((isHomogeneous_X R (0 : Fin 2)).pow 2).mul (isHomogeneous_X R (1 : Fin 2))
    have h2 : ((X 0 : MvPolynomial (Fin 2) R) * X 1 ^ 2).IsHomogeneous 3 := by
      simpa using (isHomogeneous_X R (0 : Fin 2)).mul ((isHomogeneous_X R (1 : Fin 2)).pow 2)
    exact h1.sub h2
  · intro x
    simp only [h, map_sub, map_mul, map_pow, eval_X, map_zero, boolToRing]
    cases x 0 <;> cases x 1 <;> simp

/-- **Exact Homogeneous Degree-`n` Inclusion–Exclusion Theorem (100% Characteristic-Free!):**
For EVERY commutative ring `R`, EVERY homogeneous degree-`n` polynomial `f : MvPolynomial V R`, and
EVERY subset `S : Finset V` of cardinality `S.card = n`:
`f.coeff (boolMonom (fun v => decide (v ∈ S))) = ∑ T ∈ S.powerset, (-1)^(n - T.card) * f(1_T)`! -/
theorem hom_deg_n_multilin_coeff_eq_inclusion_exclusion {R V : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] {n : ℕ} {f : MvPolynomial V R} (hhom : f.IsHomogeneous n)
    (S : Finset V) (hS : S.card = n) :
    f.coeff (boolMonom (fun v => decide (v ∈ S))) =
      ∑ T ∈ S.powerset, (-1 : R) ^ (n - T.card) *
        MvPolynomial.eval (fun v => boolToRing (R := R) (decide (v ∈ T))) f := by
  classical
  let sS : V → Bool := fun v => decide (v ∈ S)
  -- Expand `f = ∑ m ∈ f.support, monomial m (f.coeff m)` and swap sums!
  conv_rhs =>
    arg 2; ext T
    rw [f.as_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ f.support,
      (∑ T ∈ S.powerset, (-1 : R) ^ (n - T.card) *
        MvPolynomial.eval (fun v => boolToRing (R := R) (decide (v ∈ T))) (monomial m (f.coeff m))) =
      if m = boolMonom sS then f.coeff m else 0 := by
    intro m hm
    have hdm : m.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hhom (MvPolynomial.mem_support_iff.mp hm)
    have hev : ∀ T : Finset V,
        MvPolynomial.eval (fun v => boolToRing (R := R) (decide (v ∈ T))) (monomial m (f.coeff m)) =
          if m.support ⊆ T then f.coeff m else 0 := fun T => by
      rw [MvPolynomial.eval_monomial]
      by_cases hsub : m.support ⊆ T
      · simp only [hsub, ite_true]
        have hp : (m.prod fun v e => boolToRing (R := R) (decide (v ∈ T)) ^ e) = 1 := by
          rw [Finsupp.prod]
          refine Finset.prod_eq_one fun v hv => ?_
          simp [boolToRing, hsub hv]
        rw [hp, mul_one]
      · simp only [hsub, ite_false]
        rw [Finset.not_subset] at hsub
        obtain ⟨v, hv, hvT⟩ := hsub
        have hpos : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
        have hp : (m.prod fun v e => boolToRing (R := R) (decide (v ∈ T)) ^ e) = 0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero hv (by simp [boolToRing, hvT, zero_pow hpos])
        rw [hp, mul_zero]
    simp only [hev]
    by_cases hsubS : m.support ⊆ S
    · by_cases heqS : m.support = S
      · -- Since `m.support = S`, `|S| = n = m.degree`, EVERY `v ∈ S` must have `m v = 1`, so `m = boolMonom sS`!
        have hm_eq : m = boolMonom sS := by
          have hge1 : ∀ v ∈ S, 1 ≤ m v := fun v hv =>
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (heqS.symm ▸ hv))
          have hsum_eq : ∑ v ∈ S, (m v - 1) = 0 := by
            have h1 : ∑ v ∈ S, m v = n := by
              rw [← heqS]; exact hdm
            have h2 : ∑ v ∈ S, (m v - 1) + ∑ _v ∈ S, 1 = ∑ v ∈ S, m v := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hge1 v hv)
            simp only [Finset.sum_const, smul_eq_mul, mul_one, hS] at h2
            omega
          ext v
          rw [boolMonom_apply]
          by_cases hv : v ∈ S
          · simp only [sS, decide_eq_true_eq, hv, ite_true]
            have h0 : m v - 1 = 0 := (Finset.sum_eq_zero_iff.mp hsum_eq) v hv
            have h1 := hge1 v hv
            omega
          · simp only [sS, decide_eq_true_eq, hv, ite_false]
            exact Finsupp.notMem_support_iff.mp (heqS.symm ▸ hv)
        have hbm_supp : (boolMonom sS).support = S := by rw [← hm_eq, heqS]
        simp only [hm_eq, ite_true]
        rw [Finset.sum_eq_single S]
        · simp [hbm_supp, hS]
        · intro T hT hTS
          have hnot : ¬ (boolMonom sS).support ⊆ T := by
            rw [hbm_supp]; intro hST
            exact hTS (Finset.Subset.antisymm (Finset.mem_powerset.mp hT) hST)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_powerset_self S) h
      · -- Strict subset `m.support ⊂ S`: pick `v₀ ∈ S \ m.support`, pair `T` with `insert v₀ T` to cancel!
        have hm_ne : m ≠ boolMonom sS := fun heq => by
          apply heqS
          ext v
          rw [heq, Finsupp.mem_support_iff, boolMonom_apply]
          simp [sS]
        simp only [hm_ne, ite_false]
        have hex : ∃ v₀ ∈ S, v₀ ∉ m.support := by
          by_contra hall; push Not at hall
          exact heqS (Finset.Subset.antisymm hsubS hall)
        obtain ⟨v₀, hv0S, hv0m⟩ := hex
        let P0 := S.powerset.filter fun T => v₀ ∉ T
        let P1 := S.powerset.filter fun T => v₀ ∈ T
        have hunion : P0 ∪ P1 = S.powerset := by
          ext T; simp only [P0, P1, Finset.mem_union, Finset.mem_filter]; tauto
        have hdisj : Disjoint P0 P1 := by
          rw [Finset.disjoint_left]; intro T h0 h1
          simp only [P0, P1, Finset.mem_filter] at h0 h1; exact h0.2 h1.2
        rw [← hunion, Finset.sum_union hdisj]
        have hbij : ∑ T ∈ P1, (-1 : R) ^ (n - T.card) * (if m.support ⊆ T then f.coeff m else 0) =
            ∑ T ∈ P0, -((-1 : R) ^ (n - T.card) * (if m.support ⊆ T then f.coeff m else 0)) := by
          symm
          refine Finset.sum_bij (fun T _ => insert v₀ T) ?_ ?_ ?_ ?_
          · intro T hT
            simp only [P0, P1, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
            exact ⟨Finset.insert_subset_iff.mpr ⟨hv0S, hT.1⟩, Finset.mem_insert_self v₀ T⟩
          · intro T₁ hT₁ T₂ hT₂ heq
            simp only [P0, Finset.mem_filter] at hT₁ hT₂
            have := congrArg (fun A => A.erase v₀) heq
            simpa [Finset.erase_insert hT₁.2, Finset.erase_insert hT₂.2] using this
          · intro T hT
            simp only [P0, P1, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
            refine ⟨T.erase v₀, ⟨(Finset.erase_subset v₀ T).trans hT.1, Finset.notMem_erase v₀ T⟩,
              Finset.insert_erase hT.2⟩
          · intro T hT
            simp only [P0, Finset.mem_filter, Finset.mem_powerset] at hT
            have hsub_iff : m.support ⊆ insert v₀ T ↔ m.support ⊆ T := by
              constructor
              · intro h x hx
                rcases Finset.mem_insert.mp (h hx) with rfl | hxT
                · exact absurd hx hv0m
                · exact hxT
              · exact fun h => h.trans (Finset.subset_insert v₀ T)
            have hcard_lt : T.card < n := by
              rw [← hS]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hT.1, fun h => hT.2 (h ▸ hv0S)⟩)
            rw [Finset.card_insert_of_notMem hT.2]
            simp only [hsub_iff]
            have hexp : n - T.card = (n - (T.card + 1)) + 1 := by omega
            rw [hexp, pow_succ]
            ring
        rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
    · -- `m.support ⊈ S`: vanishes on EVERY `T ⊆ S`!
      have hm_ne : m ≠ boolMonom sS := fun heq => by
        apply hsubS
        intro v hv
        rw [heq, Finsupp.mem_support_iff, boolMonom_apply] at hv
        by_cases hvs : v ∈ S
        · exact hvs
        · simp [sS, hvs] at hv
      simp only [hm_ne, ite_false]
      refine Finset.sum_eq_zero fun T hT => ?_
      have hnot : ¬ m.support ⊆ T := fun h => hsubS (h.trans (Finset.mem_powerset.mp hT))
      simp [hnot]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : boolMonom sS ∈ f.support
  · rw [Finset.sum_eq_single (boolMonom sS)]
    · simp only [ite_true]; rfl
    · intro m _ hm; simp [hm]
    · intro h; exact absurd hmem h
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    refine (Finset.sum_eq_zero fun m hm => ?_).symm
    have hne : m ≠ boolMonom sS := fun h => hmem (h ▸ hm)
    simp [hne]

/-- **Exact Homogeneous Degree-`n` Boolean Survival Corollary:**
If `f` and `g` are BOTH homogeneous of degree `n` over ANY commutative ring `R` and `BoolEquiv f g`,
then `f` and `g` have **IDENTICAL multilinear degree-`n` coefficients** (even when `f - g ≠ 0`!). -/
theorem hom_boolEquiv_multilin_coeff_eq {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    {n : ℕ} {f g : MvPolynomial V R} (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (heq : BoolEquiv f g) (S : Finset V) (hS : S.card = n) :
    f.coeff (boolMonom (fun v => decide (v ∈ S))) =
      g.coeff (boolMonom (fun v => decide (v ∈ S))) := by
  rw [hom_deg_n_multilin_coeff_eq_inclusion_exclusion hf S hS,
      hom_deg_n_multilin_coeff_eq_inclusion_exclusion hg S hS]
  exact Finset.sum_congr rfl fun T _ => by rw [heq (fun v => decide (v ∈ T))]

open Classical in
/-- **Multilinear-Truncated `[135]` Operator Immunity:**
Projection to `U`-multilinear monomials (`truncU`) kills every monomial containing any `U`-variable
with exponent `≥ 2`, while restricting the domain to `V`-multilinear polynomials kills every
`V`-variable with exponent `≥ 2`. Hence ANY homogeneous degree-`n` Boolean ghost `h = g - f`
(`BoolEquiv g f`) acts identically as **`0`** under the multilinear-truncated `[135]` operator! -/
noncomputable def truncU {K V U : Type*} [CommRing K] (p : MvPolynomial (V ⊕ U) K) :
    MvPolynomial (V ⊕ U) K :=
  ∑ m ∈ p.support with (∀ u : U, m (Sum.inr u) ≤ 1), MvPolynomial.monomial m (p.coeff m)

open Classical in
private theorem truncU_coeff {K V U : Type*} [CommRing K]
    (r : MvPolynomial (V ⊕ U) K) (d : (V ⊕ U) →₀ ℕ) :
    (truncU r).coeff d = if ∀ u : U, d (Sum.inr u) ≤ 1 then r.coeff d else 0 := by
  unfold truncU
  rw [MvPolynomial.coeff_sum]
  split_ifs with hcond
  · by_cases hmem : d ∈ r.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro x _ hx; simp [coeff_monomial, hx]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hcond⟩) h
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : x ≠ d := fun h => hmem (h ▸ (Finset.mem_filter.mp hx).1)
      simp [coeff_monomial, hne]
  · refine Finset.sum_eq_zero fun x hx => ?_
    have hne : x ≠ d := fun h => hcond (h ▸ (Finset.mem_filter.mp hx).2)
    simp [coeff_monomial, hne]

theorem diffMulOp_monomial_kills_nonmultilinear {K V U : Type*} [CommRing K] [DecidableEq V]
    [DecidableEq U] (m : (V ⊕ U) →₀ ℕ) (c : K) (hnonml : ∃ w : V ⊕ U, 2 ≤ m w)
    (p : MvPolynomial (V ⊕ U) K) (hpV : ∀ d ∈ p.support, ∀ v : V, d (Sum.inl v) ≤ 1) :
    truncU (diffMulOp (MvPolynomial.monomial m c) p) = 0 := by
  classical
  obtain ⟨w, hw2⟩ := hnonml
  -- Factor `monomial m c = X w ^ 2 * monomial (m - Finsupp.single w 2) c`!
  have hfac : MvPolynomial.monomial m c =
      (X w : MvPolynomial (V ⊕ U) K) ^ 2 * MvPolynomial.monomial (m - Finsupp.single w 2) c := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine congrArg (fun d => MvPolynomial.monomial d c) (Finsupp.ext fun z => ?_)
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hz : w = z
    · subst hz; simp only [ite_true]; omega
    · simp [hz]
  rw [hfac, diffMulOp_mul, LinearMap.comp_apply]
  rcases w with v | u
  · -- `w = inl v`: `diffMulOp (X (inl v)^2) = pderiv (inl v) ∘ pderiv (inl v)` kills every `V`-multilinear poly!
    have hfac' : (X (Sum.inl v) : MvPolynomial (V ⊕ U) K) ^ 2 *
        MvPolynomial.monomial (m - Finsupp.single (Sum.inl v) 2) c =
        MvPolynomial.monomial (m - Finsupp.single (Sum.inl v) 2) c * (X (Sum.inl v)) ^ 2 := mul_comm _ _
    rw [← LinearMap.comp_apply, ← diffMulOp_mul, hfac', diffMulOp_mul, LinearMap.comp_apply]
    have hkill : diffMulOp ((X (Sum.inl v) : MvPolynomial (V ⊕ U) K) ^ 2) p = 0 := by
      rw [sq, diffMulOp_mul, LinearMap.comp_apply, diffMulOp_X_inl, diffMulOp_X_inl]
      ext d
      rw [AddMonoidAlgebra.coeff_zero, coeff_pderiv, coeff_pderiv]
      by_contra hnz
      have hmem : d + Finsupp.single (Sum.inl v) 1 + Finsupp.single (Sum.inl v) 1 ∈ p.support :=
        mem_support_iff.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hnz))
      have hle := hpV _ hmem v
      simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at hle
      omega
    rw [hkill, map_zero]
    ext d; simp [truncU_coeff]
  · -- `w = inr u`: output is divisible by `X (inr u)^2`, so EVERY monomial in its support has `d (inr u) ≥ 2`!
    set q := diffMulOp (MvPolynomial.monomial (m - Finsupp.single (Sum.inr u) 2) c) p
    have hmul : diffMulOp ((X (Sum.inr u) : MvPolynomial (V ⊕ U) K) ^ 2) q =
        (X (Sum.inr u) : MvPolynomial (V ⊕ U) K) ^ 2 * q := by
      rw [sq, diffMulOp_mul, LinearMap.comp_apply, diffMulOp_X_inr, diffMulOp_X_inr, mul_assoc]
    rw [hmul]
    ext d
    rw [truncU_coeff]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hcond
    · rw [X_pow_eq_monomial, coeff_monomial_mul']
      split_ifs with hle
      · exfalso
        have h2 : 2 ≤ d (Sum.inr u) := by simpa [Finsupp.single_apply] using hle (Sum.inr u)
        have h1 := hcond u
        omega
      · rfl
    · rfl

theorem diffMulOpML_immune_to_hom_bool_ghost {K V U : Type*} [CommRing K] [Fintype V] [Fintype U]
    [DecidableEq V] [DecidableEq U] {n : ℕ} {f g : MvPolynomial (V ⊕ U) K}
    (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n) (heq : BoolEquiv f g)
    (p : MvPolynomial (V ⊕ U) K) (hpV : ∀ d ∈ p.support, ∀ v : V, d (Sum.inl v) ≤ 1) :
    truncU (diffMulOp f p) = truncU (diffMulOp g p) := by
  classical
  have htrunc_sub : ∀ a b : MvPolynomial (V ⊕ U) K, truncU (a - b) = 0 → truncU a = truncU b := by
    intro a b h0
    ext d
    have hcd := congrArg (fun r => r.coeff d) h0
    rw [truncU_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sub] at hcd
    rw [truncU_coeff, truncU_coeff]
    split_ifs at hcd ⊢
    · exact sub_eq_zero.mp hcd
    · rfl
  apply htrunc_sub
  rw [← LinearMap.sub_apply, ← map_sub]
  set h := f - g
  have hhom : h.IsHomogeneous n := hf.sub hg
  have hzero_ml : ∀ m ∈ h.support, ∃ w : V ⊕ U, 2 ≤ m w := by
    intro m hm
    by_contra hall
    push Not at hall
    have hle1 : ∀ w, m w ≤ 1 := fun w => by have := hall w; omega
    let S : Finset (V ⊕ U) := m.support
    have hm_eq : m = boolMonom (fun w => decide (w ∈ S)) := by
      ext w
      rw [boolMonom_apply]
      by_cases hw : w ∈ S
      · simp only [decide_eq_true_eq, hw, ite_true]
        have hpos : 0 < m w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
        have := hle1 w; omega
      · simp only [decide_eq_true_eq, hw, ite_false]
        exact Finsupp.notMem_support_iff.mp hw
    have hcard : S.card = n := by
      have hdm : m.degree = n := by
        rw [Finsupp.degree_eq_weight_one]
        exact hhom (mem_support_iff.mp hm)
      rw [← hdm]
      change S.card = ∑ w ∈ S, m w
      trans ∑ _w ∈ S, 1
      · simp
      · refine Finset.sum_congr rfl fun w hw => ?_
        have hpos : 0 < m w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
        have := hle1 w; omega
    have hfg := hom_boolEquiv_multilin_coeff_eq hf hg heq S hcard
    have hc0 : h.coeff m = 0 := by
      rw [hm_eq]
      change (f - g).coeff (boolMonom fun w => decide (w ∈ S)) = 0
      rw [MvPolynomial.coeff_sub, hfg, sub_self]
    exact (mem_support_iff.mp hm) hc0
  have htrunc_add : ∀ a b : MvPolynomial (V ⊕ U) K, truncU (a + b) = truncU a + truncU b := by
    intro a b
    ext d
    change (truncU (a + b)).coeff d = (truncU a).coeff d + (truncU b).coeff d
    rw [truncU_coeff, truncU_coeff, truncU_coeff]
    have hadd : (a + b).coeff d = a.coeff d + b.coeff d := by
      simp [AddMonoidAlgebra.coeff_add]
    rw [hadd]
    split_ifs <;> simp
  have htrunc_sum : ∀ (s : Finset ((V ⊕ U) →₀ ℕ)) (q : ((V ⊕ U) →₀ ℕ) → MvPolynomial (V ⊕ U) K),
      truncU (∑ i ∈ s, q i) = ∑ i ∈ s, truncU (q i) := fun s q => by
    induction s using Finset.induction_on with
    | empty => ext d; simp [truncU_coeff]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, htrunc_add, ih]
  rw [h.as_sum, map_sum, LinearMap.sum_apply, htrunc_sum]
  exact Finset.sum_eq_zero fun m hm =>
    diffMulOp_monomial_kills_nonmultilinear m (h.coeff m) (hzero_ml m hm) p hpV

/-! ## Section 3: Sign-Flip `Det`/`Depth-5` `IPS_LIN` Transfer & Unconditional Exponential
    Any-Order `roABP-IPS_LIN` Lower Bound Over `𝔽₂` -/

/-- Single sign-flip polynomial axiom `F(X, y) = (1 - 2y) * M - P(X)` on `V ⊕ Unit`. -/
noncomputable def signFlipAxiom {K V : Type*} [CommRing K] (M : K) (P : MvPolynomial V K) :
    MvPolynomial (V ⊕ Unit) K :=
  (1 - C (2 : K) * X (Sum.inr ())) * C M - MvPolynomial.rename Sum.inl P

/-- Unsatisfiability of `signFlipAxiom M P` whenever `±M ≠ P(x)` on `{0, 1}^V`. -/
theorem signFlip_unsat {K V : Type*} [CommRing K] (M : K) (P : MvPolynomial V K)
    (havoid : ∀ x : V → Bool,
      M - MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) P ≠ 0 ∧
      -M - MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) P ≠ 0)
    (z : V ⊕ Unit → Bool) :
    MvPolynomial.eval (fun w => boolToRing (R := K) (z w)) (signFlipAxiom M P) ≠ 0 := by
  have hren : MvPolynomial.eval (fun w => boolToRing (R := K) (z w)) (MvPolynomial.rename Sum.inl P) =
      MvPolynomial.eval (fun v => boolToRing (R := K) (z (Sum.inl v))) P := by
    rw [MvPolynomial.eval_rename]; rfl
  simp only [signFlipAxiom, map_sub, map_mul, map_one, eval_C, eval_X, hren]
  have hF : boolToRing (R := K) false = 0 := rfl
  have hT : boolToRing (R := K) true = 1 := rfl
  cases hz : z (Sum.inr ())
  · rw [hF, mul_zero, sub_zero, one_mul]
    exact (havoid (z ∘ Sum.inl)).1
  · rw [hT, mul_one]
    have h : (1 - (2 : K)) * M - MvPolynomial.eval (fun v => boolToRing (R := K) (z (Sum.inl v))) P =
        -M - MvPolynomial.eval (fun v => boolToRing (R := K) (z (Sum.inl v))) P := by ring
    rw [h]
    exact (havoid (z ∘ Sum.inl)).2

/-- **Sign-Flip Single-Axiom `IPS_LIN` Initial-Form Extraction (ZERO Constant-Subtraction Loss!):**
Over ANY field `K` (`2 ≠ 0`), let `P ∈ K[V]` be a `0/1`-coefficient multilinear homogeneous
polynomial of degree `d ≥ 1` (e.g. `perm_m` or `IMM_{n,n}`!), and let `M : K` avoid `±P(x)` on
`{0, 1}^V` with `M ^ 2 - 1 ≠ 0`.
Then for EVERY semantically multilinear `IPSLinRefutation K (V ⊕ Unit) ![signFlipAxiom M P]`,
specializing its cofactor `g := pf.cofactors 0` to `y = 2⁻¹` yields `g_half ∈ K[V]` satisfying:
1. **`∀ j < d, homogeneousComponent j g_half = 0`** (including constant term `j = 0`!), AND
2. **`homogeneousComponent d g_half = C ((M ^ 2 - 1)⁻¹) * P`**!! -/
theorem signFlip_ipsLin_extracts_target_initial_form {K V : Type*} [Field K] [Fintype V]
    [DecidableEq V] {d : ℕ} (h2 : (2 : K) ≠ 0) (M : K)
    (P : MvPolynomial V K) (hmlP : IsMultilinear P) (hhomP : P.IsHomogeneous d)
    (h01P : ∀ s : V → Bool, P.coeff (boolMonom s) = 0 ∨ P.coeff (boolMonom s) = 1)
    (hM1 : M - 1 ≠ 0) (hMp1 : -M - 1 ≠ 0)
    (pf : IPSLinRefutation K (V ⊕ Unit) ![signFlipAxiom M P])
    (hmlg : IsMultilinear (pf.cofactors 0)) :
    let g_half : MvPolynomial V K :=
      MvPolynomial.aeval (Sum.elim X (fun _ => C (2⁻¹ : K))) (pf.cofactors 0)
    (∀ j < d, MvPolynomial.homogeneousComponent j g_half = 0) ∧
    MvPolynomial.homogeneousComponent d g_half = C ((M ^ 2 - 1)⁻¹) * P := by
  classical
  set g := pf.cofactors 0
  let φ_half : MvPolynomial (V ⊕ Unit) K →ₐ[K] MvPolynomial V K :=
    MvPolynomial.aeval (Sum.elim X (fun _ => C (2⁻¹ : K)))
  let g_half : MvPolynomial V K := φ_half g
  -- Step 1: `g_half` is multilinear in `V`!
  have hml_half : IsMultilinear g_half := by
    intro m hm v
    have hcoeff : ∀ p : MvPolynomial (V ⊕ Unit) K, IsMultilinear p →
        ∀ m', m' ∈ (φ_half p).support → m' v ≤ 1 := by
      intro p hmlp m' hm'
      rw [p.as_sum, map_sum] at hm'
      have hsum_nz : (∑ x ∈ p.support, φ_half (monomial x (p.coeff x))).coeff m' ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hm'
      rw [MvPolynomial.coeff_sum] at hsum_nz
      obtain ⟨d0, hd0, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_nz
      have hmon : φ_half (monomial d0 (p.coeff d0)) =
          monomial (d0.comapDomain Sum.inl Sum.inl_injective.injOn)
            (p.coeff d0 * (2⁻¹ : K) ^ (d0 (Sum.inr ()))) := by
        rw [MvPolynomial.aeval_monomial]
        have hprod : (d0.prod fun w e => (Sum.elim X (fun _ => C (2⁻¹ : K)) w : MvPolynomial V K) ^ e) =
            C ((2⁻¹ : K) ^ (d0 (Sum.inr ()))) *
              monomial (d0.comapDomain Sum.inl Sum.inl_injective.injOn) 1 := by
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
          simp only [Sum.elim_inl, Sum.elim_inr, ← map_pow]
          rw [mul_comm]; congr 1
          have hcomap : d0.comapDomain Sum.inl Sum.inl_injective.injOn =
              ∑ u : V, Finsupp.single u (d0 (Sum.inl u)) := by
            ext u
            rw [Finsupp.comapDomain_apply]
            have hsum_app : ∀ (s : Finset V) (f : V → V →₀ ℕ) (a : V),
                (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := fun s f a => by
              induction s using Finset.induction_on with
              | empty => simp
              | insert i s hi ih => simp [Finset.sum_insert hi]
            rw [hsum_app, Finset.sum_eq_single u]
            · simp
            · intro b _ hbu; simp [hbu]
            · intro h; exact absurd (Finset.mem_univ u) h
          rw [hcomap]
          trans ∏ u : V, monomial (Finsupp.single u (d0 (Sum.inl u))) (1 : K)
          · exact Finset.prod_congr rfl fun u _ => X_pow_eq_monomial
          · symm
            have hprod_mon : ∀ (s : Finset V) (f : V → V →₀ ℕ),
                monomial (∑ u ∈ s, f u) (1 : K) = ∏ u ∈ s, monomial (f u) (1 : K) := fun s f => by
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, monomial_mul_monomial, one_mul]
            exact hprod_mon Finset.univ _
        rw [MvPolynomial.algebraMap_eq, hprod, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]
      rw [hmon, coeff_monomial] at hnz
      split_ifs at hnz with heq
      · rw [← heq, Finsupp.comapDomain_apply]
        exact hmlp d0 hd0 (Sum.inl v)
      · exact absurd rfl hnz
    exact hcoeff g hmlg m hm
  -- Step 2: Evaluate `g_half` at any Boolean `x : V → Bool`:
  -- Because `g` is linear in `y = inr ()`, `g_half(x) = 2⁻¹ * (g(x, false) + g(x, true))`!
  have heval_half : ∀ x : V → Bool,
      MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) g_half =
        (2⁻¹ : K) * (MvPolynomial.eval (fun w => boolToRing (R := K) (Sum.elim x (fun _ => false) w)) g +
                     MvPolynomial.eval (fun w => boolToRing (R := K) (Sum.elim x (fun _ => true) w)) g) := by
    intro x
    have hlin : ∀ p : MvPolynomial (V ⊕ Unit) K, IsMultilinear p →
        MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) (φ_half p) =
          (2⁻¹ : K) * (MvPolynomial.eval (fun w => boolToRing (R := K) (Sum.elim x (fun _ => false) w)) p +
                       MvPolynomial.eval (fun w => boolToRing (R := K) (Sum.elim x (fun _ => true) w)) p) := by
      intro p hmlp
      rw [p.as_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d0 hd0 => ?_
      have hy : d0 (Sum.inr ()) ≤ 1 := hmlp d0 hd0 (Sum.inr ())
      have hterm : ∀ b : K,
          MvPolynomial.eval (Sum.elim (fun v => boolToRing (R := K) (x v)) (fun _ => b))
            (monomial d0 (p.coeff d0)) =
            p.coeff d0 * (∏ v : V, boolToRing (R := K) (x v) ^ d0 (Sum.inl v)) * b ^ d0 (Sum.inr ()) := by
        intro b
        rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
            (fun _ _ => pow_zero _), Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
        simp [mul_assoc]
      have hφ_ev : MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) (φ_half (monomial d0 (p.coeff d0))) =
          MvPolynomial.eval (Sum.elim (fun v => boolToRing (R := K) (x v)) (fun _ => 2⁻¹))
            (monomial d0 (p.coeff d0)) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
        have hcomp : (MvPolynomial.eval fun v => boolToRing (R := K) (x v)).comp
            (algebraMap K (MvPolynomial V K)) = RingHom.id K := by
          ext c; simp
        rw [hcomp]
        change MvPolynomial.eval₂ (RingHom.id K) _ _ = MvPolynomial.eval₂ (RingHom.id K) _ _
        congr 1; funext w; rcases w with v | u <;> simp
      have hF : (fun w : V ⊕ Unit => boolToRing (R := K) (Sum.elim x (fun _ : Unit => false) w)) =
          Sum.elim (fun v => boolToRing (R := K) (x v)) (fun _ : Unit => (0 : K)) := by
        funext w; rcases w with v | u <;> rfl
      have hT : (fun w : V ⊕ Unit => boolToRing (R := K) (Sum.elim x (fun _ : Unit => true) w)) =
          Sum.elim (fun v => boolToRing (R := K) (x v)) (fun _ : Unit => (1 : K)) := by
        funext w; rcases w with v | u <;> rfl
      rw [hφ_ev, hF, hT, hterm 2⁻¹, hterm 0, hterm 1]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy with h0 | h1
      · simp only [h0, pow_zero, mul_one]
        field_simp [h2]; ring
      · simp only [h1, pow_one, mul_zero, zero_add, mul_one]
        ring
    exact hlin g hmlg
  -- Step 3: On every `x : V → Bool`, `g(x, b) = (signFlipAxiom M P)(x, b)⁻¹` by `ipsLin_single_axiom_gives_functional_inverse`!
  have hgx : ∀ (x : V → Bool) (b : Bool),
      MvPolynomial.eval (fun w => boolToRing (R := K) (Sum.elim x (fun _ => b) w)) g =
        ((if b then -M else M) - MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) P)⁻¹ := by
    intro x b
    have hinv := ipsLin_single_axiom_gives_functional_inverse (signFlipAxiom M P) pf (Sum.elim x (fun _ => b))
    rw [hinv]
    congr 1
    have hren : MvPolynomial.eval (fun w : V ⊕ Unit => boolToRing (R := K) (Sum.elim x (fun _ : Unit => b) w))
        (MvPolynomial.rename (Sum.inl : V → V ⊕ Unit) P) =
        MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) P := by
      rw [MvPolynomial.eval_rename]; rfl
    simp only [signFlipAxiom, map_sub, map_mul, map_one, eval_C, eval_X, hren, Sum.elim_inr]
    have hF : boolToRing (R := K) false = 0 := rfl
    have hT : boolToRing (R := K) true = 1 := rfl
    cases b
    · simp only [Bool.false_eq_true, ite_false, hF, mul_zero, sub_zero, one_mul]
    · simp only [ite_true, hT, mul_one]; ring
  -- Step 4: Value of `P(x)` when `weight(x) < d` (equals `0`) and `weight(x) = d` (equals `P.coeff (boolMonom x)`)!
  let wt : (V → Bool) → ℕ := fun s => (Finset.univ.filter fun v : V => s v = true).card
  have hbm_deg : ∀ s : V → Bool, (boolMonom s).degree = wt s := fun s => by
    change ∑ v ∈ (boolMonom s).support, (boolMonom s) v = wt s
    have hsupp : (boolMonom s).support = Finset.univ.filter fun v : V => s v = true := by
      ext v; rw [Finsupp.mem_support_iff, boolMonom_apply, Finset.mem_filter]
      cases s v <;> simp
    rw [hsupp]
    trans ∑ _v ∈ Finset.univ.filter (fun v : V => s v = true), 1
    · refine Finset.sum_congr rfl fun v hv => by
        rw [boolMonom_apply, (Finset.mem_filter.mp hv).2]; rfl
    · simp [wt]
  have hP_lt : ∀ x : V → Bool, wt x < d →
      MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) P = 0 := by
    intro x hlt
    rw [eval_multilinear_eq_zeta_mul hmlP x]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hsx : s ≤ x
    · have hws : wt s ≤ wt x := Finset.card_le_card fun v hv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact Bool.eq_true_of_true_le (hv ▸ hsx v)
      have hc0 : P.coeff (boolMonom s) = 0 := by
        by_contra hnz
        have hdm : (boolMonom s).degree = d := by
          rw [Finsupp.degree_eq_weight_one]; exact hhomP hnz
        rw [hbm_deg] at hdm; omega
      rw [hc0, mul_zero]
    · simp [boolZetaMatrix, hsx]
  have hP_eq : ∀ x : V → Bool, wt x = d →
      MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) P = P.coeff (boolMonom x) := by
    intro x heq
    rw [eval_multilinear_eq_zeta_mul hmlP x, Finset.sum_eq_single x]
    · simp [boolZetaMatrix]
    · intro s _ hsx
      by_cases hle : s ≤ x
      · have hlt : wt s < wt x := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact Bool.eq_true_of_true_le (hv ▸ hle v)
          · intro hset
            apply hsx
            funext v
            have hv := Finset.ext_iff.mp hset v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            cases hs : s v <;> cases hx : x v <;> simp_all
        have hc0 : P.coeff (boolMonom s) = 0 := by
          by_contra hnz
          have hdm : (boolMonom s).degree = d := by
            rw [Finsupp.degree_eq_weight_one]; exact hhomP hnz
          rw [hbm_deg] at hdm; omega
        rw [hc0, mul_zero]
      · simp [boolZetaMatrix, hle]
    · intro h; exact absurd (Finset.mem_univ x) h
  -- Step 5: Compute `g_half(x)` on `wt x < d` (`= 0`) and `wt x = d` (`= (M^2 - 1)⁻¹ * P.coeff (boolMonom x)`)!
  have hgh_lt : ∀ x : V → Bool, wt x < d →
      MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) g_half = 0 := by
    intro x hlt
    rw [heval_half x, hgx x false, hgx x true, hP_lt x hlt]
    simp only [Bool.false_eq_true, ite_false, ite_true, sub_zero, inv_neg, add_neg_cancel, mul_zero]
  have hgh_eq : ∀ x : V → Bool, wt x = d →
      MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) g_half =
        (M ^ 2 - 1)⁻¹ * P.coeff (boolMonom x) := by
    intro x heq
    rw [heval_half x, hgx x false, hgx x true, hP_eq x heq]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rcases h01P x with h0 | h1
    · rw [h0]; simp
    · rw [h1, mul_one]
      have hM2 : M ^ 2 - 1 ≠ 0 := by
        have hfac : M ^ 2 - 1 = -(M - 1) * (-M - 1) := by ring
        rw [hfac]; exact mul_ne_zero (neg_ne_zero.mpr hM1) hMp1
      field_simp [h2, hM1, hMp1, hM2]
      ring
  -- Step 6: Recover `g_half.coeff (boolMonom s)` via `boolMobiusMatrix * boolZetaMatrix = 1`!
  have hcoeff_half : ∀ s : V → Bool,
      g_half.coeff (boolMonom s) =
        ∑ t : V → Bool, boolMobiusMatrix K V s t *
          MvPolynomial.eval (fun v => boolToRing (R := K) (t v)) g_half := by
    let cf : (V → Bool) → K := fun s => g_half.coeff (boolMonom s)
    let ev : (V → Bool) → K := fun x => MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) g_half
    have hmul : boolZetaMatrix K V *ᵥ cf = ev := by
      funext x; simp only [Matrix.mulVec, dotProduct, cf, ev]
      exact (eval_multilinear_eq_zeta_mul hml_half x).symm
    have hinv := congrArg (fun u => boolMobiusMatrix K V *ᵥ u) hmul
    rw [Matrix.mulVec_mulVec, boolMobius_mul_boolZeta, Matrix.one_mulVec] at hinv
    exact fun s => congrFun hinv s
  have hcf_lt : ∀ s : V → Bool, wt s < d → g_half.coeff (boolMonom s) = 0 := by
    intro s hlt
    rw [hcoeff_half s]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hts : t ≤ s
    · have hwt : wt t ≤ wt s := Finset.card_le_card fun v hv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact Bool.eq_true_of_true_le (hv ▸ hts v)
      rw [hgh_lt t (lt_of_le_of_lt hwt hlt), mul_zero]
    · simp [boolMobiusMatrix, hts]
  have hcf_eq : ∀ s : V → Bool, wt s = d →
      g_half.coeff (boolMonom s) = (M ^ 2 - 1)⁻¹ * P.coeff (boolMonom s) := by
    intro s heq
    rw [hcoeff_half s, Finset.sum_eq_single s]
    · simp [boolMobiusMatrix, hgh_eq s heq]
    · intro t _ hts
      by_cases hle : t ≤ s
      · have hlt : wt t < wt s := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact Bool.eq_true_of_true_le (hv ▸ hle v)
          · intro hset
            apply hts; funext v
            have hv := Finset.ext_iff.mp hset v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            cases ht : t v <;> cases hs : s v <;> simp_all
        rw [hgh_lt t (heq ▸ hlt), mul_zero]
      · simp [boolMobiusMatrix, hle]
    · intro h; exact absurd (Finset.mem_univ s) h
  -- Step 7: Conclude both `homogeneousComponent` identities!
  constructor
  · intro j hj
    ext m
    rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hdeg
    · by_cases hmem : m ∈ g_half.support
      · let s : V → Bool := fun v => decide (m v = 1)
        have hms : boolMonom s = m := by
          ext v; rw [boolMonom_apply]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hml_half m hmem v) with h | h <;> simp [s, h]
        have hws : wt s = j := by rw [← hbm_deg, hms, hdeg]
        rw [← hms]; exact hcf_lt s (hws.symm ▸ hj)
      · exact notMem_support_iff.mp hmem
    · rfl
  · ext m
    rw [coeff_homogeneousComponent, coeff_C_mul]
    split_ifs with hdeg
    · by_cases hml_m : ∀ v : V, m v ≤ 1
      · let s : V → Bool := fun v => decide (m v = 1)
        have hms : boolMonom s = m := by
          ext v; rw [boolMonom_apply]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hml_m v) with h | h <;> simp [s, h]
        have hws : wt s = d := by rw [← hbm_deg, hms, hdeg]
        rw [← hms]; exact hcf_eq s hws
      · push Not at hml_m
        obtain ⟨v, hv⟩ := hml_m
        have h1 : g_half.coeff m = 0 := by
          by_contra hnz; have := hml_half m (mem_support_iff.mpr hnz) v; omega
        have h2' : P.coeff m = 0 := by
          by_contra hnz; have := hmlP m (mem_support_iff.mpr hnz) v; omega
        rw [h1, h2', mul_zero]
    · symm
      have hP0 : P.coeff m = 0 := by
        by_contra hnz
        have hdm : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hhomP hnz
        exact hdeg hdm
      rw [hP0, mul_zero]

/-! ### UNCONDITIONAL Exponential Any-Order `roABP-IPS_LIN` Lower Bound Over `𝔽₂`! -/

/-- Exact `(J_{2^m} - I_{2^m})` matrix over `ZMod 2` (`0` on diagonal, `1` off-diagonal). -/
def allOnesSubOneF2 (m : ℕ) : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod 2) :=
  Matrix.of fun a b => if a = b then 0 else 1

/-- **Exact Involution Lemma Over `𝔽₂`:** For EVERY `m ≥ 1`, `(J_{2^m} - I_{2^m}) ^ 2 = 1` over `ZMod 2`! -/
theorem allOnesSubOne_sq_eq_one_f2 {m : ℕ} (hm : 1 ≤ m) :
    allOnesSubOneF2 m * allOnesSubOneF2 m = 1 := by
  classical
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hpow2 : ((2 ^ m : ℕ) : ZMod 2) = 0 := by
    have h1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [h1, Nat.cast_mul, Nat.cast_ofNat, h2z, zero_mul]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have hsum : (∑ c : Fin m → Bool, allOnesSubOneF2 m a c * allOnesSubOneF2 m c a) =
        ∑ c : Fin m → Bool, if c = a then (0 : ZMod 2) else 1 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hca : c = a
      · subst hca; simp [allOnesSubOneF2]
      · simp [allOnesSubOneF2, hca, Ne.symm hca]
    rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun c : Fin m → Bool => ¬ c = a).card = 2 ^ m - 1 := by
      have hf : (Finset.univ.filter fun c : Fin m → Bool => ¬ c = a) = Finset.univ.erase a := by
        ext c; simp [Finset.mem_erase]
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hcard]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.cast_sub hpos, hpow2, Nat.cast_one, zero_sub]
    decide
  · simp only [hab, ite_false]
    have hsum : (∑ c : Fin m → Bool, allOnesSubOneF2 m a c * allOnesSubOneF2 m c b) =
        ∑ c : Fin m → Bool, if c = a ∨ c = b then (0 : ZMod 2) else 1 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hca : c = a
      · subst hca; simp [allOnesSubOneF2]
      · by_cases hcb : c = b
        · subst hcb; simp [allOnesSubOneF2]
        · simp [allOnesSubOneF2, hca, Ne.symm hca, hcb]
    rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun c : Fin m → Bool => ¬ (c = a ∨ c = b)).card = 2 ^ m - 2 := by
      have hf : (Finset.univ.filter fun c : Fin m → Bool => ¬ (c = a ∨ c = b)) =
          (Finset.univ.erase a).erase b := by
        ext c; simp [Finset.mem_erase, not_or, and_comm]
      have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
      rw [hf, Finset.card_erase_of_mem hba, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega
    rw [hcard]
    have h2le : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    rw [Nat.cast_sub h2le, hpow2, Nat.cast_ofNat, h2z, sub_self]

/-- **Exact Full Rank `2 ^ m` Over `𝔽₂`:** `(allOnesSubOneF2 m).rank = 2 ^ m` for every `m ≥ 1`! -/
theorem allOnesSubOne_rank_f2 {m : ℕ} (hm : 1 ≤ m) :
    (allOnesSubOneF2 m).rank = 2 ^ m := by
  apply le_antisymm
  · exact (Matrix.rank_le_card_height (allOnesSubOneF2 m)).trans_eq
      (by simp [Fintype.card_bool, Fintype.card_fin])
  · have h := Matrix.rank_mul_le_left (allOnesSubOneF2 m) (allOnesSubOneF2 m)
    rw [allOnesSubOne_sq_eq_one_f2 hm, Matrix.rank_one] at h
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

/-- Exact rank-1 diagonal-scaling lemma: multiplying a polynomial `P` by a product `u(a) * v(b)`
cannot increase its `BoolEvalMatrix` rank across `A | B`! -/
theorem evalMatrix_mul_rank1_le {K A B : Type*} [Field K] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (P : MvPolynomial (A ⊕ B) K) (f : MvPolynomial (A ⊕ B) K)
    (u : (A → Bool) → K) (v : (B → Bool) → K)
    (hf : ∀ a b, MvPolynomial.eval (fun w => boolToRing (R := K) (Sum.elim a b w)) f = u a * v b) :
    (BoolEvalMatrix K A B (P * f)).rank ≤ (BoolEvalMatrix K A B P).rank := by
  have hfac : BoolEvalMatrix K A B (P * f) =
      Matrix.diagonal u * BoolEvalMatrix K A B P * Matrix.diagonal v := by
    ext a b
    simp only [BoolEvalMatrix, Matrix.of_apply, map_mul, hf a b, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    ring
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Exact subadditivity of `BoolEvalMatrix` rank under finite sums. -/
theorem evalMatrix_sum_rank_le {K A B ι : Type*} [Field K] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (s : Finset ι) (P : ι → MvPolynomial (A ⊕ B) K) :
    (BoolEvalMatrix K A B (∑ i ∈ s, P i)).rank ≤ ∑ i ∈ s, (BoolEvalMatrix K A B (P i)).rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : BoolEvalMatrix K A B (0 : MvPolynomial (A ⊕ B) K) = 0 := by
      ext a b; simp [BoolEvalMatrix]
    rw [Finset.sum_empty, Finset.sum_empty, hz, Matrix.rank_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hadd : BoolEvalMatrix K A B (P i + ∑ j ∈ s, P j) =
        BoolEvalMatrix K A B (P i) + BoolEvalMatrix K A B (∑ j ∈ s, P j) := by
      ext a b; simp [BoolEvalMatrix]
    rw [hadd]
    have hrank_add : ∀ X Y : Matrix (A → Bool) (B → Bool) K, (X + Y).rank ≤ X.rank + Y.rank := by
      intro X Y
      simp only [Matrix.rank]
      have hsub : LinearMap.range (X + Y).mulVecLin ≤
          LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
        rintro _ ⟨v, rfl⟩
        rw [Matrix.mulVecLin_add, LinearMap.add_apply]
        exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
      have hmono := Submodule.finrank_mono hsub
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range X.mulVecLin) (LinearMap.range Y.mulVecLin)
      omega
    exact (hrank_add _ _).trans (Nat.add_le_add_left ih _)

/-- Fixed-cut `(2m + 1)`-axiom split system over `ZMod 2` on `Fin m ⊕ Fin m`:
- `2m` rank-1 2-CNF axioms `F_{i,0} = X (inl i) * (1 + X (inr i))`, `F_{i,1} = (1 + X (inl i)) * X (inr i)`,
- `1` depth-2 product axiom `G₀ = ∏ i, (1 + X (inl i) + X (inr i))`. -/
noncomputable def splitEqFAxiomsF2 (m : ℕ) : Fin (2 * m) → MvPolynomial (Fin m ⊕ Fin m) (ZMod 2) :=
  fun k =>
    if h : k.val < m then X (Sum.inl ⟨k.val, h⟩) * (1 + X (Sum.inr ⟨k.val, h⟩))
    else (1 + X (Sum.inl ⟨k.val - m, by omega⟩)) * X (Sum.inr ⟨k.val - m, by omega⟩)

noncomputable def splitEqG0F2 (m : ℕ) : MvPolynomial (Fin m ⊕ Fin m) (ZMod 2) :=
  ∏ i : Fin m, (1 + X (Sum.inl i) + X (Sum.inr i))

noncomputable def splitEqAxiomsF2 (m : ℕ) : Fin (2 * m + 1) → MvPolynomial (Fin m ⊕ Fin m) (ZMod 2) :=
  Fin.snoc (splitEqFAxiomsF2 m) (splitEqG0F2 m)

theorem splitEqAxiomsF2_unsat (m : ℕ) (z : Fin m ⊕ Fin m → Bool) :
    ∃ k : Fin (2 * m + 1),
      MvPolynomial.eval (fun w => boolToRing (R := ZMod 2) (z w)) (splitEqAxiomsF2 m k) ≠ 0 := by
  by_cases heq : (∀ i : Fin m, z (Sum.inl i) = z (Sum.inr i))
  · refine ⟨Fin.last (2 * m), ?_⟩
    simp only [splitEqAxiomsF2, Fin.snoc_last, splitEqG0F2, map_prod, map_add, map_one, eval_X]
    have h1 : ∀ i : Fin m, (1 : ZMod 2) + boolToRing (z (Sum.inl i)) + boolToRing (z (Sum.inr i)) = 1 := by
      intro i; rw [heq i]; cases z (Sum.inr i) <;> decide
    rw [Finset.prod_eq_one (fun i _ => h1 i)]
    decide
  · push Not at heq
    obtain ⟨i, hi⟩ := heq
    cases hL : z (Sum.inl i) <;> cases hR : z (Sum.inr i)
    · exact absurd (hL.trans hR.symm) hi
    · refine ⟨⟨m + i.val, by omega⟩, ?_⟩
      have hcast : (⟨m + i.val, by omega⟩ : Fin (2 * m + 1)) =
          Fin.castSucc ⟨m + i.val, by omega⟩ := rfl
      rw [hcast, splitEqAxiomsF2, Fin.snoc_castSucc, splitEqFAxiomsF2]
      have hnot : ¬ m + i.val < m := by omega
      simp only [hnot, dite_false, show m + i.val - m = i.val by omega, Fin.eta,
        map_mul, map_add, map_one, eval_X, hL, hR, boolToRing]
      decide
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      have hcast : (⟨i.val, by omega⟩ : Fin (2 * m + 1)) = Fin.castSucc ⟨i.val, by omega⟩ := rfl
      rw [hcast, splitEqAxiomsF2, Fin.snoc_castSucc, splitEqFAxiomsF2]
      have hlt : i.val < m := i.isLt
      simp only [hlt, dite_true, Fin.eta, map_mul, map_add, map_one, eval_X, hL, hR, boolToRing]
      decide
    · exact absurd (hL.trans hR.symm) hi

/-- **UNCONDITIONAL Fixed-Cut Exponential `roABP-IPS_LIN` Lower Bound Over `𝔽₂`:**
For EVERY `m ≥ 1` and EVERY `IPSLinRefutation (ZMod 2) (Fin m ⊕ Fin m) (splitEqAxiomsF2 m)`
(arbitrary syntactic degree! arbitrary `x_i² - x_i` ghosts! completely unrestricted `G₀`-cofactor!)
whose `2m` `F`-cofactors are computed functionally on `{0, 1}^{2m}` by width-`w` `CutRoABP`s:
**`2 ^ m ≤ 2 * m * w`**!! -/
theorem splitEq_roabp_ipsLin_lb_f2 {m w : ℕ} (hm : 1 ≤ m)
    (pf : IPSLinRefutation (ZMod 2) (Fin m ⊕ Fin m) (splitEqAxiomsF2 m))
    (P : Fin (2 * m) → CutRoABP (ZMod 2) (Fin m) (Fin m) w)
    (hP : ∀ k a b, (P k).evalBool a b =
      MvPolynomial.eval (fun v => boolToRing (R := ZMod 2) (Sum.elim a b v))
        (pf.cofactors k.castSucc)) :
    2 ^ m ≤ 2 * m * w := by
  classical
  let I : MvPolynomial (Fin m ⊕ Fin m) (ZMod 2) :=
    ∑ k : Fin (2 * m), pf.cofactors k.castSucc * splitEqFAxiomsF2 m k
  -- Step 1: `BoolEvalMatrix (ZMod 2) (Fin m) (Fin m) I = allOnesSubOneF2 m`!
  have hI_mat : BoolEvalMatrix (ZMod 2) (Fin m) (Fin m) I = allOnesSubOneF2 m := by
    ext a b
    simp only [BoolEvalMatrix, Matrix.of_apply, allOnesSubOneF2]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, I, map_sum, map_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hFk : MvPolynomial.eval (fun v => boolToRing (R := ZMod 2) (Sum.elim a a v))
          (splitEqFAxiomsF2 m k) = 0 := by
        unfold splitEqFAxiomsF2
        split_ifs with hlt
        · simp only [map_mul, map_add, map_one, eval_X, Sum.elim_inl, Sum.elim_inr]
          cases a ⟨k.val, hlt⟩ <;> decide
        · simp only [map_mul, map_add, map_one, eval_X, Sum.elim_inl, Sum.elim_inr]
          cases a ⟨k.val - m, by omega⟩ <;> decide
      rw [hFk, mul_zero]
    · simp only [hab, ite_false]
      -- Evaluate `pf.refutes` at `Sum.elim a b`: `G₀(a, b) = 0` and all Boolean axioms vanish!
      have href := congrArg (MvPolynomial.eval (fun v => boolToRing (R := ZMod 2) (Sum.elim a b v))) pf.refutes
      rw [map_add, map_one, Fin.sum_univ_castSucc] at href
      have hB : MvPolynomial.eval (fun v => boolToRing (R := ZMod 2) (Sum.elim a b v))
          (∑ v : Fin m ⊕ Fin m, pf.boolCofactors v * (X v ^ 2 - X v)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun v _ => ?_
        simp only [map_mul, map_sub, map_pow, eval_X, boolToRing]
        cases Sum.elim a b v <;> simp
      have hG0 : MvPolynomial.eval (fun v => boolToRing (R := ZMod 2) (Sum.elim a b v))
          (splitEqG0F2 m) = 0 := by
        have hne : ∃ i : Fin m, a i ≠ b i := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        obtain ⟨i, hi⟩ := hne
        simp only [splitEqG0F2, map_prod, map_add, map_one, eval_X, Sum.elim_inl, Sum.elim_inr]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases ha : a i <;> cases hb : b i <;> simp_all <;> decide
      simp only [splitEqAxiomsF2, Fin.snoc_castSucc, Fin.snoc_last] at href
      rw [hB, add_zero, map_add, map_mul, hG0, mul_zero, add_zero] at href
      exact href
  -- Step 2: Each term `pf.cofactors k.castSucc * splitEqFAxiomsF2 m k` has rank `≤ w`!
  have hterm_rk : ∀ k : Fin (2 * m),
      (BoolEvalMatrix (ZMod 2) (Fin m) (Fin m) (pf.cofactors k.castSucc * splitEqFAxiomsF2 m k)).rank ≤ w := by
    intro k
    have hP_rk : (BoolEvalMatrix (ZMod 2) (Fin m) (Fin m) (pf.cofactors k.castSucc)).rank ≤ w :=
      roabp_width_ge_evalMatrix_rank (P k) (hP k)
    refine le_trans ?_ hP_rk
    unfold splitEqFAxiomsF2
    split_ifs with hlt
    · exact evalMatrix_mul_rank1_le _ _
        (fun a => boolToRing (a ⟨k.val, hlt⟩))
        (fun b => 1 + boolToRing (b ⟨k.val, hlt⟩))
        (fun a b => by simp [map_mul, map_add, map_one, eval_X])
    · exact evalMatrix_mul_rank1_le _ _
        (fun a => 1 + boolToRing (a ⟨k.val - m, by omega⟩))
        (fun b => boolToRing (b ⟨k.val - m, by omega⟩))
        (fun a b => by simp [map_mul, map_add, map_one, eval_X])
  -- Step 3: Combine via `allOnesSubOne_rank_f2` and `evalMatrix_sum_rank_le`!
  calc 2 ^ m = (allOnesSubOneF2 m).rank := (allOnesSubOne_rank_f2 hm).symm
    _ = (BoolEvalMatrix (ZMod 2) (Fin m) (Fin m) I).rank := by rw [hI_mat]
    _ ≤ ∑ k : Fin (2 * m), (BoolEvalMatrix (ZMod 2) (Fin m) (Fin m)
          (pf.cofactors k.castSucc * splitEqFAxiomsF2 m k)).rank := evalMatrix_sum_rank_le _ _
    _ ≤ ∑ _k : Fin (2 * m), w := Finset.sum_le_sum fun k _ => hterm_rk k
    _ = 2 * m * w := by simp

/-! ### ORDER-OBLIVIOUS Complete-Graph Selector System & Any-Order `roABP-IPS_LIN` Over `𝔽₂` -/

/-- Edge index type `{p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2}` for `K_{2m}`. -/
abbrev K2mEdge (m : ℕ) := {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2}

/-- Variable type for the order-oblivious split system: `2m` vertex bits + `C(2m, 2)` edge selectors. -/
abbrev ObliviousVar (m : ℕ) := Fin (2 * m) ⊕ K2mEdge m

/-- Arbitrary-order width-`w` functional `roABP` on `V`: given an arbitrary ordering
`ord : V ≃ Fin (Fintype.card V)`, every prefix/suffix cut `L = {v | ord v < c}`, `R = {v | c ≤ ord v}`
has a width-`w` `CutRoABP` computing the polynomial functionally on `{0, 1}^V`! -/
structure AnyOrderRoABP (K V : Type*) [CommSemiring K] [Fintype V]
    (ord : V ≃ Fin (Fintype.card V)) (w : ℕ) (f : MvPolynomial V K) where
  cutProg : ∀ c : ℕ, CutRoABP K {v : V // (ord v).val < c} {v : V // c ≤ (ord v).val} w
  computes : ∀ (c : ℕ) (a : {v : V // (ord v).val < c} → Bool) (b : {v : V // c ≤ (ord v).val} → Bool),
    (cutProg c).evalBool a b =
      MvPolynomial.eval (fun v => boolToRing (R := K)
        (if h : (ord v).val < c then a ⟨v, h⟩ else b ⟨v, Nat.le_of_not_lt h⟩)) f

/-- Order-oblivious `K_{2m}` selector split system over `ZMod 2`:
- `2 * C(2m, 2)` 3-CNF clauses `F_{e,0} = s_e x_u (1 + x_v)`, `F_{e,1} = s_e (1 + x_u) x_v`,
- `1` depth-3 product axiom `G₀ = ∏_e (1 + s_e (x_u + x_v))`. -/
noncomputable def obliviousFAxiomsF2 (m : ℕ) :
    K2mEdge m × Bool → MvPolynomial (ObliviousVar m) (ZMod 2)
  | (e, false) => X (Sum.inr e) * X (Sum.inl e.1.1) * (1 + X (Sum.inl e.1.2))
  | (e, true)  => X (Sum.inr e) * (1 + X (Sum.inl e.1.1)) * X (Sum.inl e.1.2)

noncomputable def obliviousG0F2 (m : ℕ) : MvPolynomial (ObliviousVar m) (ZMod 2) :=
  ∏ e : K2mEdge m, (1 + X (Sum.inr e) * (X (Sum.inl e.1.1) + X (Sum.inl e.1.2)))

noncomputable def obliviousAxiomsF2 (m : ℕ) :
    Fin (Fintype.card (K2mEdge m × Bool) + 1) → MvPolynomial (ObliviousVar m) (ZMod 2) :=
  Fin.snoc (fun i => obliviousFAxiomsF2 m ((Fintype.equivFin (K2mEdge m × Bool)).symm i))
    (obliviousG0F2 m)

theorem obliviousAxiomsF2_unsat (m : ℕ) (z : ObliviousVar m → Bool) :
    ∃ k : Fin (Fintype.card (K2mEdge m × Bool) + 1),
      MvPolynomial.eval (fun w => boolToRing (R := ZMod 2) (z w)) (obliviousAxiomsF2 m k) ≠ 0 := by
  by_cases hall : ∀ e : K2mEdge m,
      boolToRing (R := ZMod 2) (z (Sum.inr e)) *
        (boolToRing (z (Sum.inl e.1.1)) + boolToRing (z (Sum.inl e.1.2))) = 0
  · refine ⟨Fin.last _, ?_⟩
    simp only [obliviousAxiomsF2, Fin.snoc_last, obliviousG0F2, map_prod, map_add, map_mul,
      map_one, eval_X]
    rw [Finset.prod_eq_one (fun e _ => by rw [hall e, add_zero])]
    decide
  · push Not at hall
    obtain ⟨e, he⟩ := hall
    have hs : z (Sum.inr e) = true := by
      cases hs0 : z (Sum.inr e)
      · simp [hs0, boolToRing] at he
      · rfl
    have hxy : z (Sum.inl e.1.1) ≠ z (Sum.inl e.1.2) := by
      intro h; rw [h] at he
      cases h0 : z (Sum.inl e.1.2)
      · simp [h0, hs, boolToRing] at he
      · simp [h0, hs, boolToRing] at he; exact absurd he (by decide)
    cases hu : z (Sum.inl e.1.1) <;> cases hv : z (Sum.inl e.1.2)
    · exact absurd (hu.trans hv.symm) hxy
    · let idx := Fintype.equivFin (K2mEdge m × Bool) (e, true)
      refine ⟨idx.castSucc, ?_⟩
      simp only [idx, obliviousAxiomsF2, Fin.snoc_castSucc, Equiv.symm_apply_apply,
        obliviousFAxiomsF2, map_mul, map_add, map_one, eval_X, hs, hu, hv, boolToRing]
      decide
    · let idx := Fintype.equivFin (K2mEdge m × Bool) (e, false)
      refine ⟨idx.castSucc, ?_⟩
      simp only [idx, obliviousAxiomsF2, Fin.snoc_castSucc, Equiv.symm_apply_apply,
        obliviousFAxiomsF2, map_mul, map_add, map_one, eval_X, hs, hu, hv, boolToRing]
      decide
    · exact absurd (hu.trans hv.symm) hxy

/-- **UNCONDITIONAL Exponential ANY-ORDER `roABP-IPS_LIN` Lower Bound OVER `𝔽₂`!!**
For EVERY `m ≥ 1`, EVERY variable ordering `ord : ObliviousVar m ≃ Fin N`, and EVERY
`IPSLinRefutation (ZMod 2) (ObliviousVar m) (obliviousAxiomsF2 m)` (arbitrary degree!
arbitrary `x_i² - x_i` ghosts! completely arbitrary `G₀`-cofactor!) whose `F`-cofactors are
computed functionally on `{0, 1}^N` by width-`w` `AnyOrderRoABP`s in order `ord`:
**`2 ^ m ≤ 2 * m * w`** (exponential `2^{\Omega(\sqrt{N})}` in total variables `N = m(2m+1)`)! -/
theorem orderOblivious_roabp_ipsLin_exp_lb_f2 {m w : ℕ} (hm : 1 ≤ m)
    (ord : ObliviousVar m ≃ Fin (Fintype.card (ObliviousVar m)))
    (pf : IPSLinRefutation (ZMod 2) (ObliviousVar m) (obliviousAxiomsF2 m))
    (P : ∀ i : Fin (Fintype.card (K2mEdge m × Bool)),
      AnyOrderRoABP (ZMod 2) (ObliviousVar m) ord w (pf.cofactors i.castSucc)) :
    2 ^ m ≤ 2 * m * w := by
  classical
  -- Step 1: Order the `2m` vertex variables `Sum.inl u` by `ord (Sum.inl u)` and pick the median cut `c`
  -- splitting `Fin (2 * m)` into `L_X` (size `m`, `ord < c`) and `R_X` (size `m`, `c ≤ ord`)!
  let pos : Fin (2 * m) → ℕ := fun u => (ord (Sum.inl u)).val
  have hpos_inj : Function.Injective pos := fun u v h =>
    Sum.inl_injective (ord.injective (Fin.ext h))
  let S_pos : Finset ℕ := Finset.univ.image pos
  have hS_card : S_pos.card = 2 * m := by
    rw [Finset.card_image_of_injective _ hpos_inj, Finset.card_univ, Fintype.card_fin]
  -- Sort `S_pos` increasingly; let `c := S_pos.orderEmbOfFin hS_card ⟨m, by omega⟩`!
  let emb : Fin (2 * m) ↪o ℕ := S_pos.orderEmbOfFin hS_card
  let c : ℕ := emb ⟨m, by omega⟩
  let LX : Finset (Fin (2 * m)) := Finset.univ.filter fun u => pos u < c
  let RX : Finset (Fin (2 * m)) := Finset.univ.filter fun u => c ≤ pos u
  have hLX_card : LX.card = m := by
    have himg : LX.image pos = (Finset.univ.filter fun i : Fin (2 * m) => i.val < m).image emb := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, LX]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hy : pos u ∈ S_pos := Finset.mem_image_of_mem pos (Finset.mem_univ u)
        have hy' : pos u ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin S_pos hS_card]; exact Finset.mem_coe.mpr hy
        obtain ⟨i, hi⟩ := hy'
        refine ⟨i, ?_, hi⟩
        have hlt : emb i < emb ⟨m, by omega⟩ := hi.symm ▸ hu
        exact emb.lt_iff_lt.mp hlt
      · rintro ⟨i, hi, rfl⟩
        have hy : emb i ∈ S_pos := Finset.orderEmbOfFin_mem S_pos hS_card i
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hy
        refine ⟨u, ?_, hu⟩
        rw [hu]
        exact emb.lt_iff_lt.mpr hi
    have hc1 := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ hpos_inj,
        Finset.card_image_of_injective _ emb.injective] at hc1
    have hfilt : (Finset.univ.filter fun i : Fin (2 * m) => i.val < m).card = m := by
      let f_inc : Fin m → Fin (2 * m) := fun j => ⟨j.val, by omega⟩
      have hbij : (Finset.univ.filter fun i : Fin (2 * m) => i.val < m) =
          Finset.univ.image f_inc := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f_inc]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      have hf_inj : Function.Injective f_inc := fun a b h =>
        Fin.ext (by simpa [f_inc] using congrArg Fin.val h)
      rw [hbij, Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ, Fintype.card_fin]
    exact hc1.trans hfilt
  have hRX_card : RX.card = m := by
    have hdisj : Disjoint LX RX := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [LX, RX, Finset.mem_filter] at h1 h2; omega
    have hunion : LX ∪ RX = Finset.univ := by
      ext u
      simp only [LX, RX, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (lt_or_ge (pos u) c)
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin, hLX_card] at htot
    omega
  -- Step 2: Pick bijections `eL : Fin m ≃ LX` and `eR : Fin m ≃ RX`, defining `m` matched edges `matchEdge i`!
  let eL : Fin m ≃ {u : Fin (2 * m) // u ∈ LX} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hLX_card])).symm
  let eR : Fin m ≃ {u : Fin (2 * m) // u ∈ RX} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRX_card])).symm
  have hLR_ne : ∀ i : Fin m, (eL i).1 ≠ (eR i).1 := fun i heq => by
    have h1 := (Finset.mem_filter.mp (eL i).2).2
    have h2 := (Finset.mem_filter.mp (eR i).2).2
    rw [heq] at h1; omega
  let matchEdge : Fin m → K2mEdge m := fun i =>
    if h : (eL i).1 < (eR i).1 then ⟨((eL i).1, (eR i).1), h⟩
    else ⟨((eR i).1, (eL i).1), lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (hLR_ne i))⟩
  have hmatch_inj : Function.Injective matchEdge := by
    intro i j h
    have hset : ({(eL i).1, (eR i).1} : Finset (Fin (2 * m))) = {(eL j).1, (eR j).1} := by
      have hval := congrArg Subtype.val h
      dsimp only [matchEdge] at hval
      split_ifs at hval with h1 h2 h2
      · rcases Prod.mk.inj hval with ⟨ha, hb⟩; rw [ha, hb]
      · rcases Prod.mk.inj hval with ⟨ha, hb⟩; rw [ha, hb, Finset.pair_comm]
      · rcases Prod.mk.inj hval with ⟨ha, hb⟩; rw [ha, hb, Finset.pair_comm]
      · rcases Prod.mk.inj hval with ⟨ha, hb⟩; rw [ha, hb]
    have hmem : (eL i).1 ∈ ({(eL j).1, (eR j).1} : Finset (Fin (2 * m))) := by
      rw [← hset]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with hEq | hmem'
    · exact eL.injective (Subtype.ext hEq)
    · exfalso
      have hEq := Finset.mem_singleton.mp hmem'
      have h1 := (Finset.mem_filter.mp (eL i).2).2
      have h2 := (Finset.mem_filter.mp (eR j).2).2
      rw [hEq] at h1; omega
  -- Step 3: Define the Boolean-constant restriction `ρ : ObliviousVar m → MvPolynomial (Fin m ⊕ Fin m) (ZMod 2)`:
  -- - `u = eL i ↦ X (inl i)`, `u = eR i ↦ X (inr i)`,
  -- - `s_e ↦ 1` if `e ∈ range matchEdge`, else `0`!
  let vToSplit : Fin (2 * m) → Fin m ⊕ Fin m := fun u =>
    if h : u ∈ LX then Sum.inl (eL.symm ⟨u, h⟩)
    else Sum.inr (eR.symm ⟨u, by
      have : u ∈ LX ∨ u ∈ RX := by
        simp only [LX, RX, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      exact this.resolve_left h⟩)
  let isMatched : K2mEdge m → Bool := fun e => decide (∃ i : Fin m, matchEdge i = e)
  let subMap : ObliviousVar m → MvPolynomial (Fin m ⊕ Fin m) (ZMod 2) :=
    Sum.elim (fun u => X (vToSplit u)) (fun e => if isMatched e then 1 else 0)
  let ρ : MvPolynomial (ObliviousVar m) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin m ⊕ Fin m) (ZMod 2) :=
    MvPolynomial.aeval subMap
  -- Helper: Boolean evaluation of `ρ q` at `(a, b)` equals evaluation of `q` at the lifted Boolean assignment!
  let liftBool : (Fin m → Bool) → (Fin m → Bool) → ObliviousVar m → Bool := fun a b w =>
    match w with
    | Sum.inl u => Sum.elim a b (vToSplit u)
    | Sum.inr e => isMatched e
  have heval_ρ : ∀ (q : MvPolynomial (ObliviousVar m) (ZMod 2)) (a b : Fin m → Bool),
      MvPolynomial.eval (fun v => boolToRing (R := ZMod 2) (Sum.elim a b v)) (ρ q) =
        MvPolynomial.eval (fun w => boolToRing (R := ZMod 2) (liftBool a b w)) q := by
    intro q a b
    rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
    have hcomp : (MvPolynomial.eval fun v => boolToRing (R := ZMod 2) (Sum.elim a b v)).comp
        (algebraMap (ZMod 2) (MvPolynomial (Fin m ⊕ Fin m) (ZMod 2))) = RingHom.id (ZMod 2) := by
      ext c; simp
    rw [hcomp]
    change MvPolynomial.eval₂ (RingHom.id (ZMod 2)) _ q = MvPolynomial.eval₂ (RingHom.id (ZMod 2)) _ q
    congr 1; funext w
    rcases w with u | e
    · simp [subMap, liftBool]
    · simp only [subMap, Sum.elim_inr, liftBool]
      cases isMatched e <;> simp [boolToRing]
  -- Step 4: For EVERY `i`, `ρ (pf.cofactors i.castSucc)` has a width-`w` `CutRoABP` across `Fin m | Fin m`!
  -- Because `ord (inl (eL k)) < c` and `c ≤ ord (inl (eR k))`, `liftBool a b` restricted to `ord < c`
  -- depends ONLY on `a`, and restricted to `c ≤ ord` depends ONLY on `b`!!
  have hcut_prog : ∀ i : Fin (Fintype.card (K2mEdge m × Bool)),
      ∃ Q : CutRoABP (ZMod 2) (Fin m) (Fin m) w,
        ∀ a b, Q.evalBool a b =
          MvPolynomial.eval (fun v => boolToRing (R := ZMod 2) (Sum.elim a b v))
            (ρ (pf.cofactors i.castSucc)) := by
    intro i
    let prog := (P i).cutProg c
    let liftL : (Fin m → Bool) → {v : ObliviousVar m // (ord v).val < c} → Bool := fun a ⟨w, hw⟩ =>
      match w with
      | Sum.inl u => a (eL.symm ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hw⟩⟩)
      | Sum.inr e => isMatched e
    let liftR : (Fin m → Bool) → {v : ObliviousVar m // c ≤ (ord v).val} → Bool := fun b ⟨w, hw⟩ =>
      match w with
      | Sum.inl u => b (eR.symm ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hw⟩⟩)
      | Sum.inr e => isMatched e
    refine ⟨{ leftEval := fun a r => prog.leftEval (liftL a) r,
              rightEval := fun r b => prog.rightEval r (liftR b) }, fun a b => ?_⟩
    change prog.evalBool (liftL a) (liftR b) = _
    rw [(P i).computes c (liftL a) (liftR b), heval_ρ]
    refine congrArg (fun f => MvPolynomial.eval f (pf.cofactors i.castSucc)) (funext fun w => ?_)
    rcases w with u | e
    · by_cases hu : (ord (Sum.inl u)).val < c
      · have huL : u ∈ LX := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
        simp [hu, liftL, liftBool, vToSplit, huL]
      · have huL : u ∉ LX := fun h => hu (Finset.mem_filter.mp h).2
        simp [hu, liftR, liftBool, vToSplit, huL]
    · by_cases he : (ord (Sum.inr e)).val < c <;> simp [he, liftL, liftR, liftBool]
  -- Step 5: Compute the restricted partial sum `I = ∑ i, ρ (pf.cofactors i.castSucc) * ρ (F_i)`:
  -- ONLY the `2m` terms with `e = matchEdge j` survive (the rest vanish because `s_e ↦ 0`!),
  -- each surviving term has rank `≤ w` (rank-1 axiom!), and `BoolEvalMatrix I = allOnesSubOneF2 m`!
  let survIdx : Finset (Fin (Fintype.card (K2mEdge m × Bool))) :=
    Finset.univ.filter fun i => isMatched ((Fintype.equivFin (K2mEdge m × Bool)).symm i).1 = true
  have hsurv_card : survIdx.card = 2 * m := by
    let f_emb : Fin m × Bool → Fin (Fintype.card (K2mEdge m × Bool)) :=
      fun p => Fintype.equivFin (K2mEdge m × Bool) (matchEdge p.1, p.2)
    have hf_inj : Function.Injective f_emb := fun ⟨i1, b1⟩ ⟨i2, b2⟩ h => by
      have h1 := (Fintype.equivFin _).injective h
      rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
      exact Prod.ext (hmatch_inj h1a) h1b
    have hsurv_eq : survIdx = Finset.univ.image f_emb := by
      ext idx
      simp only [survIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f_emb]
      constructor
      · intro h
        obtain ⟨j, hj⟩ := decide_eq_true_eq.mp h
        refine ⟨(j, ((Fintype.equivFin _).symm idx).2), ?_⟩
        rw [hj, Prod.mk.eta, Equiv.apply_symm_apply]
      · rintro ⟨⟨j, b⟩, rfl⟩
        rw [Equiv.symm_apply_apply]
        exact decide_eq_true ⟨j, rfl⟩
    rw [hsurv_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  let I : MvPolynomial (Fin m ⊕ Fin m) (ZMod 2) :=
    ∑ i ∈ survIdx, ρ (pf.cofactors i.castSucc) * ρ (obliviousFAxiomsF2 m ((Fintype.equivFin _).symm i))
  -- Check `ρ (obliviousFAxiomsF2 m (e, b)) = 0` for `isMatched e = false`:
  have hkill_unmatched : ∀ i : Fin (Fintype.card (K2mEdge m × Bool)), i ∉ survIdx →
      ρ (obliviousFAxiomsF2 m ((Fintype.equivFin _).symm i)) = 0 := by
    intro i hi
    simp only [survIdx, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hi
    rcases hp : (Fintype.equivFin (K2mEdge m × Bool)).symm i with ⟨e, b⟩
    rw [hp] at hi
    cases b <;> simp [obliviousFAxiomsF2, ρ, subMap, hi]
  -- Check `BoolEvalMatrix (ZMod 2) (Fin m) (Fin m) I = allOnesSubOneF2 m`!
  have hI_mat : BoolEvalMatrix (ZMod 2) (Fin m) (Fin m) I = allOnesSubOneF2 m := by
    ext a b
    simp only [BoolEvalMatrix, Matrix.of_apply, allOnesSubOneF2]
    have hmatch_ends : ∀ j : Fin m,
        (vToSplit (matchEdge j).1.1 = Sum.inl j ∧ vToSplit (matchEdge j).1.2 = Sum.inr j) ∨
        (vToSplit (matchEdge j).1.1 = Sum.inr j ∧ vToSplit (matchEdge j).1.2 = Sum.inl j) := by
      intro j
      have hL : vToSplit (eL j).1 = Sum.inl j := by
        simp [vToSplit, (eL j).2]
      have hR : vToSplit (eR j).1 = Sum.inr j := by
        have hnot : (eR j).1 ∉ LX := fun h => by
          have h1 := (Finset.mem_filter.mp h).2
          have h2 := (Finset.mem_filter.mp (eR j).2).2
          omega
        simp [vToSplit, hnot]
      dsimp only [matchEdge]
      split_ifs with hlt
      · exact Or.inl ⟨hL, hR⟩
      · exact Or.inr ⟨hR, hL⟩
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, I, map_sum, map_mul]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [survIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hp : (Fintype.equivFin (K2mEdge m × Bool)).symm i with ⟨e, flag⟩
      rw [hp] at hi
      obtain ⟨j, rfl⟩ := decide_eq_true_eq.mp hi
      have hF0 : MvPolynomial.eval (fun v => boolToRing (R := ZMod 2) (Sum.elim a a v))
          (ρ (obliviousFAxiomsF2 m (matchEdge j, flag))) = 0 := by
        rcases hmatch_ends j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases flag <;>
          simp only [obliviousFAxiomsF2, ρ, map_mul, map_add, map_one, aeval_X, subMap,
            Sum.elim_inr, Sum.elim_inl, h1, h2, eval_X, hi, ite_true, one_mul] <;>
          cases a j <;> decide
      rw [hF0, mul_zero]
    · simp only [hab, ite_false]
      have href := congrArg (MvPolynomial.eval (fun v => boolToRing (R := ZMod 2) (Sum.elim a b v)))
        (congrArg ρ pf.refutes)
      rw [map_add, map_one, map_sum, map_sum, Fin.sum_univ_castSucc] at href
      have hB : MvPolynomial.eval (fun v => boolToRing (R := ZMod 2) (Sum.elim a b v))
          (∑ v : ObliviousVar m, ρ (pf.boolCofactors v * (X v ^ 2 - X v))) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [map_mul, map_mul, heval_ρ, heval_ρ]
        have hz : MvPolynomial.eval (fun w => boolToRing (R := ZMod 2) (liftBool a b w))
            ((X v : MvPolynomial (ObliviousVar m) (ZMod 2)) ^ 2 - X v) = 0 := by
          simp only [map_sub, map_pow, eval_X, boolToRing]
          cases liftBool a b v <;> simp
        rw [hz, mul_zero]
      have hG0 : MvPolynomial.eval (fun v => boolToRing (R := ZMod 2) (Sum.elim a b v))
          (ρ (obliviousG0F2 m)) = 0 := by
        have hne : ∃ j : Fin m, a j ≠ b j := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        obtain ⟨j, hj⟩ := hne
        simp only [obliviousG0F2, map_prod, map_add, map_mul, map_one, ρ, aeval_X, subMap,
          Sum.elim_inr, Sum.elim_inl]
        refine Finset.prod_eq_zero (Finset.mem_univ (matchEdge j)) ?_
        have hmj : isMatched (matchEdge j) = true := decide_eq_true ⟨j, rfl⟩
        rcases hmatch_ends j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp only [hmj, ite_true, h1, h2, eval_X, Sum.elim_inl, Sum.elim_inr] <;>
          (cases ha : a j <;> cases hb : b j <;> simp_all <;> decide)
      have hFsum : (∑ i : Fin (Fintype.card (K2mEdge m × Bool)),
          ρ (pf.cofactors i.castSucc * obliviousAxiomsF2 m i.castSucc)) = I := by
        rw [← Finset.sum_subset (Finset.subset_univ survIdx)]
        · refine Finset.sum_congr rfl fun i _ => by
            simp [obliviousAxiomsF2, map_mul]
        · intro i _ hi
          simp only [obliviousAxiomsF2, Fin.snoc_castSucc, map_mul, hkill_unmatched i hi, mul_zero]
      have hlast : obliviousAxiomsF2 m (Fin.last (Fintype.card (K2mEdge m × Bool))) =
          obliviousG0F2 m := Fin.snoc_last _ _
      rw [hlast, map_add, map_add, hB, add_zero, hFsum, map_mul, map_mul, hG0, mul_zero,
          add_zero, map_one] at href
      exact href
  -- Step 6: Each of the `2m` surviving terms has `BoolEvalMatrix` rank `≤ w`!
  have hterm_rk : ∀ i ∈ survIdx,
      (BoolEvalMatrix (ZMod 2) (Fin m) (Fin m)
        (ρ (pf.cofactors i.castSucc) * ρ (obliviousFAxiomsF2 m ((Fintype.equivFin _).symm i)))).rank ≤ w := by
    intro i hi
    obtain ⟨Q, hQ⟩ := hcut_prog i
    have hQ_rk : (BoolEvalMatrix (ZMod 2) (Fin m) (Fin m) (ρ (pf.cofactors i.castSucc))).rank ≤ w :=
      roabp_width_ge_evalMatrix_rank Q hQ
    refine le_trans ?_ hQ_rk
    simp only [survIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hp : (Fintype.equivFin (K2mEdge m × Bool)).symm i with ⟨e, flag⟩
    rw [hp] at hi
    obtain ⟨j, rfl⟩ := decide_eq_true_eq.mp hi
    have hmatch_ends :
        (vToSplit (matchEdge j).1.1 = Sum.inl j ∧ vToSplit (matchEdge j).1.2 = Sum.inr j) ∨
        (vToSplit (matchEdge j).1.1 = Sum.inr j ∧ vToSplit (matchEdge j).1.2 = Sum.inl j) := by
      have hL : vToSplit (eL j).1 = Sum.inl j := by simp [vToSplit, (eL j).2]
      have hR : vToSplit (eR j).1 = Sum.inr j := by
        have hnot : (eR j).1 ∉ LX := fun h => by
          have h1 := (Finset.mem_filter.mp h).2; have h2 := (Finset.mem_filter.mp (eR j).2).2; omega
        simp [vToSplit, hnot]
      dsimp only [matchEdge]
      split_ifs <;> [exact Or.inl ⟨hL, hR⟩; exact Or.inr ⟨hR, hL⟩]
    rcases hmatch_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases flag
    · exact evalMatrix_mul_rank1_le _ _ (fun a => boolToRing (a j)) (fun b => 1 + boolToRing (b j))
        (fun a b => by
          simp only [obliviousFAxiomsF2, ρ, map_mul, map_add, map_one, aeval_X, subMap,
            Sum.elim_inr, Sum.elim_inl, hi, ite_true, one_mul, h1, h2, eval_X])
    · exact evalMatrix_mul_rank1_le _ _ (fun a => 1 + boolToRing (a j)) (fun b => boolToRing (b j))
        (fun a b => by
          simp only [obliviousFAxiomsF2, ρ, map_mul, map_add, map_one, aeval_X, subMap,
            Sum.elim_inr, Sum.elim_inl, hi, ite_true, one_mul, h1, h2, eval_X])
    · exact evalMatrix_mul_rank1_le _ _ (fun a => 1 + boolToRing (a j)) (fun b => boolToRing (b j))
        (fun a b => by
          simp only [obliviousFAxiomsF2, ρ, map_mul, map_add, map_one, aeval_X, subMap,
            Sum.elim_inr, Sum.elim_inl, hi, ite_true, one_mul, h1, h2, eval_X]
          ring)
    · exact evalMatrix_mul_rank1_le _ _ (fun a => boolToRing (a j)) (fun b => 1 + boolToRing (b j))
        (fun a b => by
          simp only [obliviousFAxiomsF2, ρ, map_mul, map_add, map_one, aeval_X, subMap,
            Sum.elim_inr, Sum.elim_inl, hi, ite_true, one_mul, h1, h2, eval_X]
          ring)
  -- Step 7: Combine via `allOnesSubOne_rank_f2`, `evalMatrix_sum_rank_le`, and `hsurv_card = 2 * m`!
  calc 2 ^ m = (allOnesSubOneF2 m).rank := (allOnesSubOne_rank_f2 hm).symm
    _ = (BoolEvalMatrix (ZMod 2) (Fin m) (Fin m) I).rank := by rw [hI_mat]
    _ ≤ ∑ i ∈ survIdx, (BoolEvalMatrix (ZMod 2) (Fin m) (Fin m)
          (ρ (pf.cofactors i.castSucc) * ρ (obliviousFAxiomsF2 m ((Fintype.equivFin _).symm i)))).rank :=
        evalMatrix_sum_rank_le _ _
    _ ≤ ∑ _i ∈ survIdx, w := Finset.sum_le_sum hterm_rk
    _ = survIdx.card * w := by simp
    _ = 2 * m * w := by rw [hsurv_card]

/-! ### Honest Control: Naive One-Hot Tseitin Witness Collapses `IPS_LIN` to Width `≤ 2` Over `𝔽₂`! -/

/-- **Honest Control (Why Pure-CNF `roABP-IPS_LIN` Needs Monotone Span Programs `arXiv:2605.04544`):**
Adding one-hot witness variables `z_i` claiming "`i` is a differing index" (`1 + ∑ z_i = 0`,
`z_i (1 + x_i + y_i) = 0`) alongside `F_i = x_i + y_i` yields an **EXACT DEGREE-2, WIDTH-≤2
`IPS_LIN` REFUTATION** over `ZMod 2`:
`∑_i z_i (x_i + y_i) + 1 * (1 + ∑_i z_i) + ∑_i 1 * (z_i (1 + x_i + y_i)) = 1` identically! -/
theorem tseitinWitness_collapse_width_two (m : ℕ) :
    let x : Fin m → MvPolynomial (Fin m ⊕ Fin m ⊕ Fin m) (ZMod 2) := fun i => X (Sum.inl i)
    let y : Fin m → MvPolynomial (Fin m ⊕ Fin m ⊕ Fin m) (ZMod 2) := fun i => X (Sum.inr (Sum.inl i))
    let z : Fin m → MvPolynomial (Fin m ⊕ Fin m ⊕ Fin m) (ZMod 2) := fun i => X (Sum.inr (Sum.inr i))
    (∑ i : Fin m, z i * (x i + y i)) + (1 + ∑ i : Fin m, z i) +
      (∑ i : Fin m, z i * (1 + x i + y i)) = 1 := by
  intro x y z
  have h2 : ∀ p : MvPolynomial (Fin m ⊕ Fin m ⊕ Fin m) (ZMod 2), p + p = 0 := fun p => by
    have h2z : (2 : ZMod 2) = 0 := by decide
    have h2p : (2 : MvPolynomial (Fin m ⊕ Fin m ⊕ Fin m) (ZMod 2)) = 0 := by
      rw [← map_ofNat (C : ZMod 2 →+* _) 2, h2z, map_zero]
    calc p + p = 2 * p := (two_mul p).symm
      _ = 0 := by rw [h2p, zero_mul]
  have hpair : ∀ i : Fin m, z i * (x i + y i) + z i + z i * (1 + x i + y i) = 0 := fun i => by
    have h : z i * (x i + y i) + z i + z i * (1 + x i + y i) =
        (z i + z i) + (z i * x i + z i * x i) + (z i * y i + z i * y i) := by ring
    rw [h, h2 (z i), h2 (z i * x i), h2 (z i * y i), add_zero, add_zero]
  have hrearr :
      (∑ i : Fin m, z i * (x i + y i)) + (1 + ∑ i : Fin m, z i) +
        (∑ i : Fin m, z i * (1 + x i + y i)) =
      1 + ∑ i : Fin m, (z i * (x i + y i) + z i + z i * (1 + x i + y i)) := by
    simp only [Finset.sum_add_distrib]
    abel
  rw [hrearr, Finset.sum_eq_zero (fun i _ => hpair i), add_zero]

/-! ## Section 4: Master Wave 40B Capstone Theorem -/

/-- **Wave 40B Master Capstone (`BorderDetAndDepth5IpsFloor`):**
Unites all kernel-certified pillars of Sketch 63:
1. Universal char-free Mignon–Ressayre (`mignon_ressayre_hessian_lb_any_field`) + explicit char-2
   separation `dc_{𝔽₂}(hcPolyF2 4) ≥ 6 > 4 = dc_{𝔽₂}(permPolyF2 4 = detPolyF2 4)` (`hc4_exact_det_lb_f2`).
2. `openai/math` [108] gadget `H` exact 16-state table & char-2 collapse (`gadgetH108_table_int`,
   `gadgetH108_collapses_f2`), multihomogeneous Bézout bound beating Mignon–Ressayre at `d=5,r=4`
   (`bezout108_le_two_pow_mul_choose`, `bezout108_beats_mignon_ressayre_d5_r4`), char-2 Fermat
   power-of-2 & smooth-cubic polar collapses, multilinear smoothness obstruction, `{0,1}`-cube
   killer over every ring, and `det_n - 1` constant-subtraction obstruction (`dc ≥ n² / 2`).
3. `openai/math` [135] char-free multiplicative operator `diffMulOp`, char-2 Frobenius & exact
   squarefree `IMM(3, 2)` mod-2 kernel witness, Hasse non-multiplicativity in char `2`, and exact
   homogeneous degree-`n` Boolean inclusion–exclusion survival (`diffMulOpML_immune_to_hom_bool_ghost`).
4. Sign-flip single-axiom `IPS_LIN` initial-form extraction (`signFlip_ipsLin_extracts_target_initial_form`),
   **UNCONDITIONAL exponential any-order `roABP-IPS_LIN` lower bound `2^m ≤ 2*m*w` OVER `𝔽₂`**
   (`orderOblivious_roabp_ipsLin_exp_lb_f2`), and naive Tseitin-witness width-2 control! -/
theorem wave40b_border_det_depth5_and_ips_master :
    (∀ n, HasExactDet n (hcPolyF2 4) → 6 ≤ n) ∧
    (∀ w I O, gadgetH108Weight (R := ZMod 2) w I O = 0) ∧
    (bezout108 4 3 = 95 ∧ 95 < 4 * (4 - 1) ^ (5 - 2)) ∧
    (∀ d t, HasExactDet (2 ^ t) (∑ i : Fin d, (X i : MvPolynomial (Fin d) (ZMod 2)) ^ (2 ^ t))) ∧
    (diffMulOp (imm32Poly (ZMod 2)) (imm32KernelPoly (ZMod 2)) = 0 ∧
      diffMulOp (imm32Poly ℚ) (imm32KernelPoly ℚ) ≠ 0) ∧
    (hasseDerivCoeff 1 (Polynomial.monomial 1 (hasseDerivCoeff 1 ((Polynomial.X : Polynomial (ZMod 2)) ^ 2) 1)) 0 = 0 ∧
      hasseDerivCoeff 2 ((Polynomial.X : Polynomial (ZMod 2)) ^ 2) 0 = 1) ∧
    (∀ (m w : ℕ), 1 ≤ m →
      ∀ (ord : ObliviousVar m ≃ Fin (Fintype.card (ObliviousVar m)))
      (pf : IPSLinRefutation (ZMod 2) (ObliviousVar m) (obliviousAxiomsF2 m)),
      (∀ i : Fin (Fintype.card (K2mEdge m × Bool)),
        AnyOrderRoABP (ZMod 2) (ObliviousVar m) ord w (pf.cofactors i.castSucc)) →
      2 ^ m ≤ 2 * m * w) := by
  refine ⟨hc4_exact_det_lb_f2.2.2, gadgetH108_collapses_f2, bezout108_beats_mignon_ressayre_d5_r4,
    fun d t => (fermat_pow2_char2_det_collapse d t).2,
    ⟨imm32_ml_mod2_kernel_witness.2.1, imm32_ml_mod2_kernel_witness.2.2⟩,
    hasse_not_multiplicative_char2,
    fun m w hm ord pf P => orderOblivious_roabp_ipsLin_exp_lb_f2 hm ord pf P⟩

end RhoFloor.BorderDetAndDepth5IpsFloor
