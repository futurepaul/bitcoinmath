module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Tactic

/-!
# Seam 92N Loops 1–2 Core Formalization (`CampWishlist.Seam92N_RobustPSD`)

**ZERO `sorry`s, ZERO custom `axiom`s, ZERO `native_decide`.**

Formally certifies the four Camp 3 Robust PSD foundational engines underlying **Seam 92N Loops 1–2**
(`sketches/blueprints/seam_92n_sqrt_d_robust_psd_and_rkcp_star_sep/SEAM_REPORT.md`), shattering
`87N`'s `d^{1/4}` barrier to prove unconditional `2^{Ω_ε(√d)}` entrywise relative-error robust PSD
rank for **every** fixed `0 ≤ ε < 1`:

1. **Bounded-Variation Lagrange Slice Functional `D` (`92N` Loop 1):**
   Nodes `A = 1/4`, `B = 9/4`, `v_j = T²(2j-1)²/4` (`1 ≤ j ≤ s`) with exact Lagrange interpolation
   at `u = 0` through degree `s + 1`, inner weight bounds `0 < λ_A < 2`, `λ_B < 0`, `|λ_B| < 2`,
   exact odd-square outer product identity and bound `≤ 4` via `C(2s, s) 4^{-s} ≤ 1 / √(s + 1)`,
   outer decay `|λ_{v_j}| ≤ 4 B / v_j²`, total variation `∑ |λ_v| < 5`, positive-part bound
   `∑_{λ_v > 0} λ_v f(v) < 3`, and the all-`ε` relative-error detection theorem
   `D(g) ≤ (1 - C/4) / b + 6 < -8`.
2. **Harmonic / Slice-SOS Positivity of `D` (`92N` Loop 1):**
   Multilinear monomial slice-average falling-factorial identity `μ_w(z_I) = (w)_i / (m)_i`,
   symmetrization around `m / 2` collapsing degree `≤ 2s + 2` polynomials in `w` to midpoint
   evaluation `Q(m / 2)`, orthogonal decomposition `V_j = ker(Δ_j) ⊕ im(Δ_j*)` with `Δ_j*`
   multiplying degree `j - 1` forms by `w - j + 1`, iterative harmonic decomposition of all
   degree `≤ s` multilinear polynomials, kernel superset vanishing, binomial-inversion
   orthogonality, explicit witness `∏ (z_t - z_{t+j})` establishing the universal slice multiple
   `(w)_j (m - w)_j / (m)_{2j}` (and formal polynomial equality via `m + 1` samples), and midpoint
   SOS positivity `D(p²) ≥ 0` for all multilinear polynomials `p` of degree `≤ s`.
3. **Frobenius Powers–Størmer Square-Root Merge & Exponential Robust PSD Rank (`92N` Loop 2):**
   Spectral PSD square root `psdSqrt`, Frobenius Powers–Størmer inequality
   `‖(U - V)²‖_F ≤ ‖U² - V²‖_F` for real PSD `U, V`, block-stack merge `W' = R Rᵀ` with exact
   compression `((1, a/Λ) ⊗ I) W' ((1, a/Λ)ᵀ ⊗ I) = W_a` and Frobenius bound
   `‖R Rᵀ‖_F = ‖Rᵀ R‖_F ≤ ‖W_0‖_F + Λ² ‖W_1 - W_0‖_F`, one-step RMS growth
   `≤ √2 + 2 Λ² / √L < 2` for `L = 16 Λ⁴` via Jensen and singleton Walsh orthogonality, full
   `m`-step merge iteration and block-pairing SOS/tail split, max-determinant trace normalization
   from arbitrary PSD factorizations, and the final contradiction
   `8 < 5 · 8^m r H Λ^{-(s+1)}` yielding `r > 2^m`.
4. **Sharp Quadratic-Midpoint Ordinary Rank Obstruction (`92N` Loop 2):**
   Exact obstruction showing every nonnegative multilinear quadratic on `{-1, 1}^m` (odd `m ≥ 3`)
   with `c - P / (m - 1) < 0` has every pair coefficient nonzero (via the `(m - 1)`-balanced
   copying witness with pairwise moment `-1 / (m - 2)`), exact independent-index-lift ordinary
   rank `d = 1 + m(L - 1) + C(m, 2)(L - 1)²` for full pair support, and the combined Seam 92N
   master theorem certifying `r > 2^{√d / L}` (`2^{Ω_ε(√d)}`).
-/

@[expose] public section

namespace CampWishlist.Seam92N

open scoped BigOperators Matrix

/-! ## Section 1: Bounded-Variation Lagrange Slice Functional `D` (`92N` Loop 1) -/

section LagrangeSliceFunctional

/-- Node index set for Seam 92N Loop 1: two inner nodes `A = 1/4`, `B = 9/4` and `s` outer nodes
`v_j = T² (2j + 1)² / 4` (`j : Fin s`, corresponding to 1-based `1 ≤ j' ≤ s`). -/
inductive NodeIdx (s : ℕ) : Type
  | nodeA : NodeIdx s
  | nodeB : NodeIdx s
  | outer : Fin s → NodeIdx s
  deriving DecidableEq

/-- Equivalence between `NodeIdx s` and `Bool ⊕ Fin s` for `Fintype` and cardinality lemmas. -/
def nodeIdxEquiv (s : ℕ) : NodeIdx s ≃ Bool ⊕ Fin s where
  toFun
    | .nodeA => Sum.inl false
    | .nodeB => Sum.inl true
    | .outer j => Sum.inr j
  invFun
    | Sum.inl false => .nodeA
    | Sum.inl true => .nodeB
    | Sum.inr j => .outer j
  left_inv
    | .nodeA => rfl
    | .nodeB => rfl
    | .outer _ => rfl
  right_inv
    | Sum.inl false => rfl
    | Sum.inl true => rfl
    | Sum.inr _ => rfl

instance instFintypeNodeIdx (s : ℕ) : Fintype (NodeIdx s) :=
  Fintype.ofEquiv (Bool ⊕ Fin s) (nodeIdxEquiv s).symm

theorem card_nodeIdx (s : ℕ) : Fintype.card (NodeIdx s) = s + 2 := by
  rw [Fintype.card_congr (nodeIdxEquiv s), Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Split a sum over `NodeIdx s` into `nodeA`, `nodeB`, and the `s` outer nodes. -/
theorem sum_nodeIdx {α : Type*} [AddCommMonoid α] {s : ℕ} (g : NodeIdx s → α) :
    ∑ x : NodeIdx s, g x = g .nodeA + g .nodeB + ∑ j : Fin s, g (.outer j) := by
  rw [← (nodeIdxEquiv s).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, nodeIdxEquiv, Equiv.coe_fn_symm_mk]
  abel

/-- Split a product over `NodeIdx s` into `nodeA`, `nodeB`, and the `s` outer nodes. -/
theorem prod_nodeIdx {α : Type*} [CommMonoid α] {s : ℕ} (g : NodeIdx s → α) :
    ∏ x : NodeIdx s, g x = g .nodeA * g .nodeB * ∏ j : Fin s, g (.outer j) := by
  rw [← (nodeIdxEquiv s).symm.prod_comp]
  simp only [Fintype.prod_sum_type, Fintype.prod_bool, nodeIdxEquiv, Equiv.coe_fn_symm_mk]
  ac_rfl

/-- Parameter bundle for Seam 92N Loop 1:
- `0 ≤ ε < 1`,
- integer `b ≥ 1` with `1 ≤ b * (1 - ε)` (i.e. `b ≥ 1 / (1 - ε)`),
- `C = 64 * b`,
- odd integer `T` with `10000 * C ≤ T²` (i.e. `T ≥ 100 √C`),
- integer `s ≥ 1`. -/
structure Loop1Params where
  ε : ℝ
  b : ℕ
  T : ℕ
  s : ℕ
  hε_nonneg : 0 ≤ ε
  hε_lt_one : ε < 1
  hb_pos : 1 ≤ b
  hb_ge : 1 ≤ (b : ℝ) * (1 - ε)
  hT_odd : Odd T
  hT_ge : 10000 * (64 * b) ≤ T ^ 2
  hs_pos : 1 ≤ s

namespace Loop1Params

/-- Scaling constant `C = 64 b`. -/
def C (p : Loop1Params) : ℕ := 64 * p.b

/-- Ambient bit-length `m = 2 T s + 1`. -/
def m (p : Loop1Params) : ℕ := 2 * p.T * p.s + 1

theorem C_ge_64 (p : Loop1Params) : 64 ≤ p.C := by
  have := p.hb_pos; unfold C; omega

theorem T_sq_ge (p : Loop1Params) : 640000 ≤ p.T ^ 2 := by
  have h1 := p.hT_ge
  have h2 := p.hb_pos
  nlinarith

theorem T_ge_800 (p : Loop1Params) : 800 ≤ p.T := by
  have h := p.T_sq_ge
  nlinarith

theorem T_ge_four (p : Loop1Params) : 4 ≤ p.T := by
  have := p.T_ge_800; omega

theorem m_odd (p : Loop1Params) : Odd p.m :=
  ⟨p.T * p.s, by unfold m; ring⟩

theorem two_s_lt_m (p : Loop1Params) : 2 * p.s < p.m := by
  have hT := p.T_ge_800
  have hs := p.hs_pos
  unfold m
  nlinarith

end Loop1Params

/-- Inner node `A = 1/4`. -/
noncomputable def nodeAVal : ℝ := 1 / 4

/-- Inner node `B = 9/4`. -/
noncomputable def nodeBVal : ℝ := 9 / 4

/-- Outer node `v_{j+1} = T² (2j + 1)² / 4` (`j : Fin s`). -/
noncomputable def outerNodeVal (T : ℕ) {s : ℕ} (j : Fin s) : ℝ :=
  (T : ℝ) ^ 2 * (2 * (j.1 : ℝ) + 1) ^ 2 / 4

/-- Node values `u_x` for `x : NodeIdx s`. -/
noncomputable def nodeVal (T : ℕ) {s : ℕ} : NodeIdx s → ℝ
  | .nodeA => nodeAVal
  | .nodeB => nodeBVal
  | .outer j => outerNodeVal T j

/-- Target quadratic polynomial in `u = (w - m/2)²`: `f(u) = 1 + C (u - 1/4)`. -/
noncomputable def targetF (C : ℕ) (u : ℝ) : ℝ := 1 + (C : ℝ) * (u - 1 / 4)

/-- Odd half-deviation integer `r(x) ∈ {1, 3, T (2j + 1)}` satisfying `nodeVal T x = r(x)² / 4`. -/
def nodeRadius (T : ℕ) {s : ℕ} : NodeIdx s → ℕ
  | .nodeA => 1
  | .nodeB => 3
  | .outer j => T * (2 * j.1 + 1)

theorem nodeVal_eq_radius_sq_div_four (T : ℕ) {s : ℕ} (x : NodeIdx s) :
    nodeVal T x = ((nodeRadius T x : ℝ) ^ 2) / 4 := by
  cases x with
  | nodeA => unfold nodeVal nodeAVal nodeRadius; norm_num
  | nodeB => unfold nodeVal nodeBVal nodeRadius; norm_num
  | outer j => unfold nodeVal outerNodeVal nodeRadius; push_cast; ring

theorem nodeRadius_odd {T s : ℕ} (hT : Odd T) (x : NodeIdx s) : Odd (nodeRadius T x) := by
  cases x with
  | nodeA => exact ⟨0, by simp [nodeRadius]⟩
  | nodeB => exact ⟨1, by simp [nodeRadius]⟩
  | outer j =>
    unfold nodeRadius
    exact hT.mul ⟨j.1, by ring⟩

theorem nodeRadius_lt_m {T s : ℕ} (hT : 4 ≤ T) (hs : 1 ≤ s) (x : NodeIdx s) :
    nodeRadius T x < 2 * T * s + 1 := by
  cases x with
  | nodeA => unfold nodeRadius; nlinarith
  | nodeB => unfold nodeRadius; nlinarith
  | outer j =>
    unfold nodeRadius
    have hj : j.1 + 1 ≤ s := j.2
    nlinarith

theorem outerNodeVal_gt_B {T s : ℕ} (hT : 4 ≤ T) (j : Fin s) :
    nodeBVal < outerNodeVal T j := by
  unfold nodeBVal outerNodeVal
  have hTr : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := by positivity
  have hj : (1 : ℝ) ≤ 2 * (j.1 : ℝ) + 1 := by linarith
  have hsq : (1 : ℝ) ≤ (2 * (j.1 : ℝ) + 1) ^ 2 := by nlinarith
  have hTsq : (16 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
  nlinarith

theorem outerNodeVal_pos {T s : ℕ} (hT : 4 ≤ T) (j : Fin s) :
    0 < outerNodeVal T j := by
  linarith [outerNodeVal_gt_B hT j, show (0 : ℝ) < nodeBVal by unfold nodeBVal; norm_num]

theorem nodeVal_injective {T s : ℕ} (hT : 4 ≤ T) :
    Function.Injective (nodeVal T (s := s)) := by
  intro x y hxy
  cases x with
  | nodeA =>
    cases y with
    | nodeA => rfl
    | nodeB => exfalso; unfold nodeVal nodeAVal nodeBVal at hxy; norm_num at hxy
    | outer j =>
      exfalso
      have hgt := outerNodeVal_gt_B hT j
      unfold nodeVal nodeAVal at hxy
      unfold nodeBVal at hgt
      linarith
  | nodeB =>
    cases y with
    | nodeA => exfalso; unfold nodeVal nodeAVal nodeBVal at hxy; norm_num at hxy
    | nodeB => rfl
    | outer j =>
      exfalso
      have hgt := outerNodeVal_gt_B hT j
      unfold nodeVal at hxy
      linarith
  | outer j =>
    cases y with
    | nodeA =>
      exfalso
      have hgt := outerNodeVal_gt_B hT j
      unfold nodeVal nodeAVal at hxy
      unfold nodeBVal at hgt
      linarith
    | nodeB =>
      exfalso
      have hgt := outerNodeVal_gt_B hT j
      unfold nodeVal at hxy
      linarith
    | outer k =>
      congr 1
      unfold nodeVal outerNodeVal at hxy
      have hTpos : (0 : ℝ) < (T : ℝ) ^ 2 := by
        have : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
        positivity
      have hsq : (2 * (j.1 : ℝ) + 1) ^ 2 = (2 * (k.1 : ℝ) + 1) ^ 2 := by
        have h1 : (T : ℝ) ^ 2 * (2 * (j.1 : ℝ) + 1) ^ 2 =
            (T : ℝ) ^ 2 * (2 * (k.1 : ℝ) + 1) ^ 2 := by linarith
        exact mul_left_cancel₀ hTpos.ne' h1
      have hposj : (0 : ℝ) ≤ 2 * (j.1 : ℝ) + 1 := by positivity
      have hposk : (0 : ℝ) ≤ 2 * (k.1 : ℝ) + 1 := by positivity
      have heq : 2 * (j.1 : ℝ) + 1 = 2 * (k.1 : ℝ) + 1 := by nlinarith
      have hjk : (j.1 : ℝ) = (k.1 : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective hjk)

/-- Lagrange interpolation weight at `u = 0`:
`λ_x = ∏_{y ≠ x} v_y / (v_y - v_x)`. -/
noncomputable def lagrangeWeight (T : ℕ) {s : ℕ} (x : NodeIdx s) : ℝ :=
  ∏ y ∈ Finset.univ.erase x, nodeVal T y / (nodeVal T y - nodeVal T x)

/-- Equality between `lagrangeWeight` and evaluating Mathlib's `Lagrange.basis` at `0`. -/
theorem lagrangeWeight_eq_eval_basis_zero (T : ℕ) {s : ℕ} (x : NodeIdx s) :
    lagrangeWeight T x = (Lagrange.basis Finset.univ (nodeVal T) x).eval 0 := by
  unfold lagrangeWeight Lagrange.basis
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun y _ => ?_
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
  rw [div_eq_mul_inv, show nodeVal T x - nodeVal T y = -(nodeVal T y - nodeVal T x) by ring,
    inv_neg]
  ring

/-- **Lagrange Exactness at `u = 0` (`92N` Loop 1):**
For every polynomial `P ∈ ℝ[X]` of degree `≤ s + 1`,
`∑ x : NodeIdx s, λ_x * P(v_x) = P(0)`. -/
theorem sum_lagrangeWeight_eval_eq_eval_zero {T s : ℕ} (hT : 4 ≤ T)
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ s + 1) :
    ∑ x : NodeIdx s, lagrangeWeight T x * P.eval (nodeVal T x) = P.eval 0 := by
  have hinj : Set.InjOn (nodeVal T (s := s)) (Finset.univ : Finset (NodeIdx s)) :=
    (nodeVal_injective hT).injOn
  have hPdeg : P.degree < (Finset.univ : Finset (NodeIdx s)).card := by
    rw [Finset.card_univ, card_nodeIdx]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast (show P.natDegree < s + 2 by omega))
  have hinterp := Lagrange.eq_interpolate (v := nodeVal T) (s := Finset.univ) hinj hPdeg
  have heval := congrArg (Polynomial.eval 0) hinterp
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, lagrangeWeight_eq_eval_basis_zero, mul_comm]

/-- `D(1) = ∑_x λ_x = 1`. -/
theorem sum_lagrangeWeight_eq_one {T s : ℕ} (hT : 4 ≤ T) :
    ∑ x : NodeIdx s, lagrangeWeight T x = 1 := by
  have h := sum_lagrangeWeight_eval_eq_eval_zero (s := s) hT (1 : Polynomial ℝ) (by simp)
  simpa using h

/-- `D(u) = ∑_x λ_x v_x = 0`. -/
theorem sum_lagrangeWeight_mul_nodeVal_eq_zero {T s : ℕ} (hT : 4 ≤ T) :
    ∑ x : NodeIdx s, lagrangeWeight T x * nodeVal T x = 0 := by
  have h := sum_lagrangeWeight_eval_eq_eval_zero (s := s) hT Polynomial.X
    (by simp [Polynomial.natDegree_X])
  simpa using h

/-- `D(f) = ∑_x λ_x f(v_x) = 1 - C / 4` for `f(u) = 1 + C (u - 1/4)`. -/
theorem sum_lagrangeWeight_targetF {T s : ℕ} (hT : 4 ≤ T) (C : ℕ) :
    ∑ x : NodeIdx s, lagrangeWeight T x * targetF C (nodeVal T x) = 1 - (C : ℝ) / 4 := by
  have h1 := sum_lagrangeWeight_eq_one (T := T) (s := s) hT
  have h2 := sum_lagrangeWeight_mul_nodeVal_eq_zero (T := T) (s := s) hT
  have hsplit : ∑ x : NodeIdx s, lagrangeWeight T x * targetF C (nodeVal T x) =
      (1 - (C : ℝ) / 4) * (∑ x : NodeIdx s, lagrangeWeight T x) +
        (C : ℝ) * (∑ x : NodeIdx s, lagrangeWeight T x * nodeVal T x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold targetF; ring
  rw [hsplit, h1, h2]
  ring

/-! ### Exact Weight Bounds & All-`ε` Relative-Error Detection (`92N` Loop 1) -/

/-- Telescoping bound on the sum of reciprocals of odd squares:
`∑_{j=0}^{s-1} 1 / (2j + 1)² ≤ 3 / 2`. -/
theorem sum_inv_odd_sq_le (s : ℕ) :
    ∑ j : Fin s, (1 : ℝ) / (2 * (j.1 : ℝ) + 1) ^ 2 ≤ 3 / 2 := by
  induction s with
  | zero => norm_num
  | succ n _ =>
    cases n with
    | zero =>
      simp
      norm_num
    | succ k =>
      suffices hstrong : ∀ m : ℕ, 1 ≤ m →
          ∑ j : Fin m, (1 : ℝ) / (2 * (j.1 : ℝ) + 1) ^ 2 ≤
            3 / 2 - 1 / (2 * (2 * (m : ℝ) - 1)) by
        have h := hstrong (k + 2) (by omega)
        have hden : (0 : ℝ) < 2 * ((k + 2 : ℕ) : ℝ) - 1 := by
          have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
          linarith
        have hpos : (0 : ℝ) < 1 / (2 * (2 * ((k + 2 : ℕ) : ℝ) - 1)) := by positivity
        linarith
      intro m hm
      induction m with
      | zero => omega
      | succ r ihr =>
        cases r with
        | zero =>
          simp
          norm_num
        | succ r' =>
          rw [Fin.sum_univ_castSucc]
          have hprev := ihr (by omega)
          simp only [Fin.val_castSucc, Fin.val_last]
          have hstep :
              (1 : ℝ) / (2 * ((r' + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
                1 / (2 * (2 * ((r' + 1 : ℕ) : ℝ) - 1)) -
                  1 / (2 * (2 * ((r' + 2 : ℕ) : ℝ) - 1)) := by
            have hr : (1 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r' + 1 by omega)
            have hcast : ((r' + 2 : ℕ) : ℝ) = ((r' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            set x : ℝ := ((r' + 1 : ℕ) : ℝ)
            have hx1 : (0 : ℝ) < 2 * x - 1 := by linarith
            have hx2 : (0 : ℝ) < 2 * x + 1 := by linarith
            have hx3 : (0 : ℝ) < 2 * (x + 1) - 1 := by linarith
            have hdiff :
                1 / (2 * (2 * x - 1)) - 1 / (2 * (2 * (x + 1) - 1)) =
                  1 / ((2 * x - 1) * (2 * x + 1)) := by
              field_simp [hx1.ne', hx2.ne', hx3.ne']
              ring
            rw [hdiff]
            apply one_div_le_one_div_of_le (mul_pos hx1 hx2)
            nlinarith
          linarith

/-- Sum of reciprocals of outer nodes: `∑_j 1 / v_j ≤ 6 / T² ≤ 8 / T²`. -/
theorem sum_inv_outerNodeVal_le (T s : ℕ) :
    ∑ j : Fin s, (1 : ℝ) / outerNodeVal T j ≤ 8 / (T : ℝ) ^ 2 := by
  by_cases hT : T = 0
  · subst hT
    simp [outerNodeVal]
  · have hTpos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
    have hrewrite : ∑ j : Fin s, (1 : ℝ) / outerNodeVal T j =
        (4 / (T : ℝ) ^ 2) * ∑ j : Fin s, (1 : ℝ) / (2 * (j.1 : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold outerNodeVal
      field_simp
    rw [hrewrite]
    have hsum := sum_inv_odd_sq_le s
    have h4 : (0 : ℝ) ≤ 4 / (T : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum h4
    have h6 : (4 / (T : ℝ) ^ 2) * (3 / 2) = 6 / (T : ℝ) ^ 2 := by ring
    have h68 : 6 / (T : ℝ) ^ 2 ≤ 8 / (T : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith

/-- Elementary reciprocal exponential bound: for `0 ≤ x ≤ 1/2`, `(1 - x)⁻¹ ≤ exp (2 * x)`. -/
theorem inv_one_sub_le_exp_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hpos : 0 < 1 - x := by linarith
  have hrat : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
    linarith [Real.add_one_le_exp (2 * x)]
  exact hrat.trans hexp

/-- Outer product factor for an inner node `t ∈ [0, B]`:
`∏_j v_j / (v_j - t) ≤ exp (2 * t * ∑_j 1 / v_j)` (valid for `T ≥ 5`). -/
theorem prod_outer_div_sub_le_exp {T s : ℕ} (hT : 5 ≤ T) {t : ℝ}
    (ht0 : 0 ≤ t) (htB : t ≤ nodeBVal) :
    ∏ j : Fin s, outerNodeVal T j / (outerNodeVal T j - t) ≤
      Real.exp (2 * t * ∑ j : Fin s, (1 : ℝ) / outerNodeVal T j) := by
  rw [Finset.mul_sum, Real.exp_sum]
  have hT4 : 4 ≤ T := by omega
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · have hv := outerNodeVal_gt_B hT4 j
    have hv0 := outerNodeVal_pos hT4 j
    have hsub : 0 < outerNodeVal T j - t := by linarith
    positivity
  · have hv0 := outerNodeVal_pos hT4 j
    have hTr : (5 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hv_ge : (25 : ℝ) / 4 ≤ outerNodeVal T j := by
      unfold outerNodeVal
      have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := by positivity
      have hj : (1 : ℝ) ≤ (2 * (j.1 : ℝ) + 1) ^ 2 := by nlinarith
      have hTsq : (25 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hx0 : 0 ≤ t / outerNodeVal T j := div_nonneg ht0 hv0.le
    have hx1 : t / outerNodeVal T j ≤ 1 / 2 := by
      rw [div_le_iff₀ hv0]
      unfold nodeBVal at htB
      linarith
    have heq : outerNodeVal T j / (outerNodeVal T j - t) = (1 - t / outerNodeVal T j)⁻¹ := by
      have hsub : outerNodeVal T j - t ≠ 0 := by
        unfold nodeBVal at htB; linarith
      field_simp [hv0.ne', hsub]
    rw [heq]
    have hstep := inv_one_sub_le_exp_two_mul hx0 hx1
    rwa [show 2 * (t / outerNodeVal T j) = 2 * t * (1 / outerNodeVal T j) by ring] at hstep

/-- Elementary upper bound `exp y ≤ (1 - y)⁻¹` for `y < 1`. -/
theorem exp_le_inv_one_sub {y : ℝ} (hy : y < 1) : Real.exp y ≤ (1 - y)⁻¹ := by
  have hpos : 0 < 1 - y := by linarith
  have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have h2 : Real.exp y * (1 - y) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 hexp_pos.le
    rwa [mul_inv_cancel₀ hexp_pos.ne'] at this
  have h3 : Real.exp y ≤ 1 / (1 - y) := (le_div_iff₀ hpos).mpr h2
  simpa [one_div] using h3

/-- Exact product decomposition for `lagrangeWeight T .nodeA`:
`λ_A = (9 / 8) * ∏_j v_j / (v_j - A)`. -/
theorem lagrangeWeight_nodeA_eq (T s : ℕ) :
    lagrangeWeight T (s := s) .nodeA =
      (9 / 8 : ℝ) * ∏ j : Fin s, outerNodeVal T j / (outerNodeVal T j - nodeAVal) := by
  unfold lagrangeWeight
  have hAB : (nodeVal T (s := s) .nodeB) / (nodeVal T (s := s) .nodeB - nodeVal T (s := s) .nodeA) =
      (9 / 8 : ℝ) := by
    unfold nodeVal nodeAVal nodeBVal; norm_num
  have hprod :
      ∏ y ∈ (Finset.univ : Finset (NodeIdx s)).erase .nodeA,
          nodeVal T y / (nodeVal T y - nodeVal T (s := s) .nodeA) =
        (nodeVal T (s := s) .nodeB / (nodeVal T (s := s) .nodeB - nodeVal T (s := s) .nodeA)) *
          ∏ j : Fin s, outerNodeVal T j / (outerNodeVal T j - nodeAVal) := by
    have hmem : (NodeIdx.nodeA : NodeIdx s) ∈ (Finset.univ : Finset (NodeIdx s)) := Finset.mem_univ _
    have h1 :
        ∏ y : NodeIdx s,
            (if y = .nodeA then (1 : ℝ) else nodeVal T y / (nodeVal T y - nodeVal T (s := s) .nodeA)) =
          ∏ y ∈ (Finset.univ : Finset (NodeIdx s)).erase .nodeA,
            nodeVal T y / (nodeVal T y - nodeVal T (s := s) .nodeA) := by
      rw [← Finset.mul_prod_erase _ _ hmem]
      simp only [↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun y hy => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hy)]
    rw [← h1, prod_nodeIdx]
    simp [nodeVal]
  rw [hprod, hAB]

/-- Exact product decomposition for `lagrangeWeight T .nodeB`:
`λ_B = -(1 / 8) * ∏_j v_j / (v_j - B)`. -/
theorem lagrangeWeight_nodeB_eq (T s : ℕ) :
    lagrangeWeight T (s := s) .nodeB =
      -(1 / 8 : ℝ) * ∏ j : Fin s, outerNodeVal T j / (outerNodeVal T j - nodeBVal) := by
  unfold lagrangeWeight
  have hBA : (nodeVal T (s := s) .nodeA) / (nodeVal T (s := s) .nodeA - nodeVal T (s := s) .nodeB) =
      -(1 / 8 : ℝ) := by
    unfold nodeVal nodeAVal nodeBVal; norm_num
  have hprod :
      ∏ y ∈ (Finset.univ : Finset (NodeIdx s)).erase .nodeB,
          nodeVal T y / (nodeVal T y - nodeVal T (s := s) .nodeB) =
        (nodeVal T (s := s) .nodeA / (nodeVal T (s := s) .nodeA - nodeVal T (s := s) .nodeB)) *
          ∏ j : Fin s, outerNodeVal T j / (outerNodeVal T j - nodeBVal) := by
    have hmem : (NodeIdx.nodeB : NodeIdx s) ∈ (Finset.univ : Finset (NodeIdx s)) := Finset.mem_univ _
    have h1 :
        ∏ y : NodeIdx s,
            (if y = .nodeB then (1 : ℝ) else nodeVal T y / (nodeVal T y - nodeVal T (s := s) .nodeB)) =
          ∏ y ∈ (Finset.univ : Finset (NodeIdx s)).erase .nodeB,
            nodeVal T y / (nodeVal T y - nodeVal T (s := s) .nodeB) := by
      rw [← Finset.mul_prod_erase _ _ hmem]
      simp only [↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun y hy => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hy)]
    rw [← h1, prod_nodeIdx]
    simp [nodeVal]
  rw [hprod, hBA]

/-- Exact product decomposition for an outer node `lagrangeWeight T (.outer j)`. -/
theorem lagrangeWeight_outer_eq (T s : ℕ) (j : Fin s) :
    lagrangeWeight T (s := s) (.outer j) =
      (nodeAVal / (nodeAVal - outerNodeVal T j)) *
        (nodeBVal / (nodeBVal - outerNodeVal T j)) *
        ∏ k ∈ Finset.univ.erase j,
          outerNodeVal T k / (outerNodeVal T k - outerNodeVal T j) := by
  unfold lagrangeWeight
  have hmem : (NodeIdx.outer j : NodeIdx s) ∈ (Finset.univ : Finset (NodeIdx s)) := Finset.mem_univ _
  have h1 :
      ∏ y : NodeIdx s,
          (if y = .outer j then (1 : ℝ) else nodeVal T y / (nodeVal T y - nodeVal T (.outer j))) =
        ∏ y ∈ (Finset.univ : Finset (NodeIdx s)).erase (.outer j),
          nodeVal T y / (nodeVal T y - nodeVal T (.outer j)) := by
    rw [← Finset.mul_prod_erase _ _ hmem]
    simp only [↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun y hy => ?_
    exact ite_eq_right (Finset.ne_of_mem_erase hy)
  rw [← h1, prod_nodeIdx]
  have hneA : (NodeIdx.nodeA : NodeIdx s) ≠ .outer j := fun h => by cases h
  have hneB : (NodeIdx.nodeB : NodeIdx s) ≠ .outer j := fun h => by cases h
  rw [ite_eq_right hneA, ite_eq_right hneB]
  simp only [nodeVal]
  congr 1
  have hjmem : j ∈ (Finset.univ : Finset (Fin s)) := Finset.mem_univ j
  rw [← Finset.mul_prod_erase _ _ hjmem]
  simp only [↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hne : k ≠ j := Finset.ne_of_mem_erase hk
  simp [hne]

/-- Inner weight `λ_A` is strictly positive and `< 2` for `T ≥ 10`. -/
theorem lagrangeWeight_nodeA_bounds {T s : ℕ} (hT : 10 ≤ T) :
    0 < lagrangeWeight T (s := s) .nodeA ∧ lagrangeWeight T (s := s) .nodeA < 2 := by
  rw [lagrangeWeight_nodeA_eq]
  have hT4 : 4 ≤ T := by omega
  have hT5 : 5 ≤ T := by omega
  have hprod_pos :
      0 < ∏ j : Fin s, outerNodeVal T j / (outerNodeVal T j - nodeAVal) := by
    refine Finset.prod_pos fun j _ => ?_
    have hv := outerNodeVal_gt_B hT4 j
    have hv0 := outerNodeVal_pos hT4 j
    have hsub : 0 < outerNodeVal T j - nodeAVal := by unfold nodeAVal nodeBVal at *; linarith
    positivity
  constructor
  · positivity
  · have hprod_le :
        ∏ j : Fin s, outerNodeVal T j / (outerNodeVal T j - nodeAVal) ≤
          Real.exp (2 * nodeAVal * ∑ j : Fin s, (1 : ℝ) / outerNodeVal T j) :=
      prod_outer_div_sub_le_exp hT5 (by unfold nodeAVal; norm_num)
        (by unfold nodeAVal nodeBVal; norm_num)
    have hsum := sum_inv_outerNodeVal_le T s
    have hTsq : (100 : ℝ) ≤ (T : ℝ) ^ 2 := by
      have : (10 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      nlinarith
    have hexp_arg : 2 * nodeAVal * ∑ j : Fin s, (1 : ℝ) / outerNodeVal T j ≤ 1 / 25 := by
      unfold nodeAVal
      have hdiv : 8 / (T : ℝ) ^ 2 ≤ 8 / 100 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hTsq
      linarith
    have hexp_le : Real.exp (2 * nodeAVal * ∑ j : Fin s, (1 : ℝ) / outerNodeVal T j) ≤ 25 / 24 := by
      calc Real.exp (2 * nodeAVal * ∑ j : Fin s, (1 : ℝ) / outerNodeVal T j)
          ≤ Real.exp (1 / 25) := Real.exp_le_exp.mpr hexp_arg
        _ ≤ (1 - (1 / 25 : ℝ))⁻¹ := exp_le_inv_one_sub (by norm_num)
        _ = 25 / 24 := by norm_num
    nlinarith

/-- Inner weight `λ_B` is strictly negative and `|λ_B| < 2` for `T ≥ 10`. -/
theorem lagrangeWeight_nodeB_bounds {T s : ℕ} (hT : 10 ≤ T) :
    lagrangeWeight T (s := s) .nodeB < 0 ∧ |lagrangeWeight T (s := s) .nodeB| < 2 := by
  rw [lagrangeWeight_nodeB_eq]
  have hT4 : 4 ≤ T := by omega
  have hT5 : 5 ≤ T := by omega
  have hprod_pos :
      0 < ∏ j : Fin s, outerNodeVal T j / (outerNodeVal T j - nodeBVal) := by
    refine Finset.prod_pos fun j _ => ?_
    have hv := outerNodeVal_gt_B hT4 j
    have hv0 := outerNodeVal_pos hT4 j
    have hsub : 0 < outerNodeVal T j - nodeBVal := by linarith
    positivity
  have hneg : -(1 / 8 : ℝ) * ∏ j : Fin s, outerNodeVal T j / (outerNodeVal T j - nodeBVal) < 0 := by
    nlinarith
  refine ⟨hneg, ?_⟩
  rw [abs_of_neg hneg]
  have hprod_le :
      ∏ j : Fin s, outerNodeVal T j / (outerNodeVal T j - nodeBVal) ≤
        Real.exp (2 * nodeBVal * ∑ j : Fin s, (1 : ℝ) / outerNodeVal T j) :=
    prod_outer_div_sub_le_exp hT5 (by unfold nodeBVal; norm_num) le_rfl
  have hsum := sum_inv_outerNodeVal_le T s
  have hTsq : (100 : ℝ) ≤ (T : ℝ) ^ 2 := by
    have : (10 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    nlinarith
  have hexp_arg : 2 * nodeBVal * ∑ j : Fin s, (1 : ℝ) / outerNodeVal T j ≤ 36 / 100 := by
    unfold nodeBVal
    have hdiv : 8 / (T : ℝ) ^ 2 ≤ 8 / 100 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hTsq
    linarith
  have hexp_le : Real.exp (2 * nodeBVal * ∑ j : Fin s, (1 : ℝ) / outerNodeVal T j) ≤ 100 / 64 := by
    calc Real.exp (2 * nodeBVal * ∑ j : Fin s, (1 : ℝ) / outerNodeVal T j)
        ≤ Real.exp (36 / 100) := Real.exp_le_exp.mpr hexp_arg
      _ ≤ (1 - (36 / 100 : ℝ))⁻¹ := exp_le_inv_one_sub (by norm_num)
      _ = 100 / 64 := by norm_num
  nlinarith

/-- Double-factorial identity for the product of the first `s` odd integers:
`(∏_{k=0}^{s-1} (2k + 1)) * (2^s * s!) = (2s)!`. -/
theorem prod_odd_mul_two_pow_factorial (s : ℕ) :
    (∏ k : Fin s, (2 * k.1 + 1)) * (2 ^ s * s.factorial) = (2 * s).factorial := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hfact : (2 * (n + 1)).factorial = (2 * n + 2) * ((2 * n + 1) * (2 * n).factorial) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [hfact, ← ih, pow_succ, Nat.factorial_succ]
    ring

/-- Shifted consecutive product identity: `a! * ∏_{k=0}^{s-1} (k + a + 1) = (s + a)!`. -/
theorem factorial_mul_prod_add (a s : ℕ) :
    a.factorial * ∏ k : Fin s, (k.1 + a + 1) = (s + a).factorial := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [show n + 1 + a = (n + a) + 1 by omega, Nat.factorial_succ, ← ih]
    ring

/-- Product of `|k - j|` over `k ∈ Fin s \ {j}` equals `j! * (s - 1 - j)!`. -/
theorem prod_natAbs_sub_erase {s : ℕ} (j : Fin s) :
    ∏ k ∈ (Finset.univ : Finset (Fin s)).erase j, ((k.1 : ℤ) - (j.1 : ℤ)).natAbs =
      j.1.factorial * (s - 1 - j.1).factorial := by
  let Slt := (Finset.univ : Finset (Fin s)).filter (fun k => k.1 < j.1)
  let Sgt := (Finset.univ : Finset (Fin s)).filter (fun k => j.1 < k.1)
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2; omega
  have hunion : (Finset.univ : Finset (Fin s)).erase j = Slt ∪ Sgt := by
    ext k
    simp only [Slt, Sgt, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    constructor
    · intro hne
      have hne' : k.1 ≠ j.1 := fun h => hne (Fin.ext h)
      omega
    · intro h heq
      subst heq; omega
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  · -- Product over `k < j` equals `j!`
    have heq1 : ∏ k ∈ Slt, ((k.1 : ℤ) - (j.1 : ℤ)).natAbs = ∏ i : Fin j.1, (i.1 + 1) := by
      refine Finset.prod_bij (fun (k : Fin s) (hk : k ∈ Slt) =>
          (⟨j.1 - 1 - k.1, by simp only [Slt, Finset.mem_filter] at hk; omega⟩ : Fin j.1))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro k1 hk1 k2 hk2 h
        simp only [Slt, Finset.mem_filter] at hk1 hk2
        have hval := congrArg Fin.val h
        dsimp at hval
        exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨j.1 - 1 - i.1, by omega⟩, ?_, ?_⟩
        · simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext; dsimp; omega
      · intro k hk
        simp only [Slt, Finset.mem_filter] at hk
        dsimp
        omega
    rw [heq1]
    have h0 := factorial_mul_prod_add 0 j.1
    simpa using h0
  · -- Product over `k > j` equals `(s - 1 - j)!`
    have heq2 : ∏ k ∈ Sgt, ((k.1 : ℤ) - (j.1 : ℤ)).natAbs =
        ∏ i : Fin (s - 1 - j.1), (i.1 + 1) := by
      refine Finset.prod_bij (fun (k : Fin s) (hk : k ∈ Sgt) =>
          (⟨k.1 - j.1 - 1, by simp only [Sgt, Finset.mem_filter] at hk; omega⟩ : Fin (s - 1 - j.1)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro k1 hk1 k2 hk2 h
        simp only [Sgt, Finset.mem_filter] at hk1 hk2
        have hval := congrArg Fin.val h
        dsimp at hval
        exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨j.1 + 1 + i.1, by omega⟩, ?_, ?_⟩
        · simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext; dsimp; omega
      · intro k hk
        simp only [Sgt, Finset.mem_filter] at hk
        dsimp
        omega
    rw [heq2]
    have h0 := factorial_mul_prod_add 0 (s - 1 - j.1)
    simpa using h0

/-- **Exact Outer Odd-Square Product Formula (`92N` Loop 1):**
`|(∏_{k ≠ j} v_k / (v_k - v_j))| = 4 (s!)² / ((2j + 1) (s - 1 - j)! (s + j)!) * (C(2s, s) 4^{-s})²`. -/
theorem abs_prod_outer_eq {T s : ℕ} (hT : 1 ≤ T) (j : Fin s) :
    |∏ k ∈ (Finset.univ : Finset (Fin s)).erase j,
        outerNodeVal T k / (outerNodeVal T k - outerNodeVal T j)| =
      (4 * ((s.factorial : ℝ) ^ 2) /
        ((2 * (j.1 : ℝ) + 1) * ((s - 1 - j.1).factorial : ℝ) * ((s + j.1).factorial : ℝ))) *
        ((Nat.choose (2 * s) s : ℝ) / (4 : ℝ) ^ s) ^ 2 := by
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 j)
  have hTpos : (0 : ℝ) < (T : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    positivity
  -- Cancel `T² / 4` from each factor and move `abs` inside the product
  have hcancel :
      |∏ k ∈ (Finset.univ : Finset (Fin s)).erase j,
          outerNodeVal T k / (outerNodeVal T k - outerNodeVal T j)| =
        (∏ k ∈ (Finset.univ : Finset (Fin s)).erase j, (2 * (k.1 : ℝ) + 1) ^ 2) /
          ∏ k ∈ (Finset.univ : Finset (Fin s)).erase j,
            (4 * (((k.1 : ℤ) - (j.1 : ℤ)).natAbs : ℝ) * ((k.1 : ℝ) + (j.1 : ℝ) + 1)) := by
    rw [Finset.abs_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne : k ≠ j := Finset.ne_of_mem_erase hk
    have hfact_num : outerNodeVal T k = ((T : ℝ) ^ 2 / 4) * (2 * (k.1 : ℝ) + 1) ^ 2 := by
      unfold outerNodeVal; ring
    have hfact_den : outerNodeVal T k - outerNodeVal T j =
        ((T : ℝ) ^ 2 / 4) * (4 * ((k.1 : ℝ) - (j.1 : ℝ)) * ((k.1 : ℝ) + (j.1 : ℝ) + 1)) := by
      unfold outerNodeVal; ring
    rw [hfact_den, hfact_num, mul_div_mul_left _ _ (by positivity), abs_div]
    have hnum_abs : |(2 * (k.1 : ℝ) + 1) ^ 2| = (2 * (k.1 : ℝ) + 1) ^ 2 := abs_of_nonneg (sq_nonneg _)
    have hden_abs :
        |4 * ((k.1 : ℝ) - (j.1 : ℝ)) * ((k.1 : ℝ) + (j.1 : ℝ) + 1)| =
          4 * (((k.1 : ℤ) - (j.1 : ℤ)).natAbs : ℝ) * ((k.1 : ℝ) + (j.1 : ℝ) + 1) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by positivity : (0 : ℝ) < (k.1 : ℝ) + (j.1 : ℝ) + 1)]
      congr 2
      have hcast : ((k.1 : ℝ) - (j.1 : ℝ)) = (((k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    rw [hnum_abs, hden_abs]
  rw [hcancel]
  -- Evaluate numerator product via `prod_odd_mul_two_pow_factorial`
  have hodd_nat := prod_odd_mul_two_pow_factorial s
  have hchoose_nat := Nat.choose_mul_factorial_mul_factorial (show s ≤ 2 * s by omega)
  rw [show 2 * s - s = s by omega] at hchoose_nat
  have hodd_all :
      (∏ k : Fin s, (2 * (k.1 : ℝ) + 1)) =
        (Nat.choose (2 * s) s : ℝ) * (s.factorial : ℝ) / (2 : ℝ) ^ s := by
    have h1 : ((∏ k : Fin s, (2 * k.1 + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ s * (s.factorial : ℝ)) =
        ((Nat.choose (2 * s) s : ℝ) * (s.factorial : ℝ)) * (s.factorial : ℝ) := by
      exact_mod_cast hodd_nat.trans hchoose_nat.symm
    have hcast_prod : ((∏ k : Fin s, (2 * k.1 + 1) : ℕ) : ℝ) =
        ∏ k : Fin s, (2 * (k.1 : ℝ) + 1) := by
      push_cast; rfl
    rw [hcast_prod] at h1
    have hs_fact_ne : (s.factorial : ℝ) ≠ 0 := by positivity
    have h2_ne : (2 : ℝ) ^ s ≠ 0 := by positivity
    have h2 : (∏ k : Fin s, (2 * (k.1 : ℝ) + 1)) * (2 : ℝ) ^ s =
        (Nat.choose (2 * s) s : ℝ) * (s.factorial : ℝ) := by
      apply mul_right_cancel₀ hs_fact_ne
      linarith
    exact eq_div_of_mul_eq h2_ne h2
  have hnum_eval :
      ∏ k ∈ (Finset.univ : Finset (Fin s)).erase j, (2 * (k.1 : ℝ) + 1) ^ 2 =
        ((Nat.choose (2 * s) s : ℝ) * (s.factorial : ℝ) / (2 : ℝ) ^ s) ^ 2 /
          (2 * (j.1 : ℝ) + 1) ^ 2 := by
    rw [Finset.prod_pow, ← hodd_all]
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin s))
      (fun k => 2 * (k.1 : ℝ) + 1) (Finset.mem_univ j)
    have hj_ne : (2 * (j.1 : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hj_ne]
    rw [← mul_pow, mul_comm, hsplit]
  -- Evaluate denominator product
  have hden_split :
      ∏ k ∈ (Finset.univ : Finset (Fin s)).erase j,
          (4 * (((k.1 : ℤ) - (j.1 : ℤ)).natAbs : ℝ) * ((k.1 : ℝ) + (j.1 : ℝ) + 1)) =
        (4 : ℝ) ^ (s - 1) *
          (((j.1.factorial : ℝ) * ((s - 1 - j.1).factorial : ℝ))) *
          (((s + j.1).factorial : ℝ) / ((j.1.factorial : ℝ) * (2 * (j.1 : ℝ) + 1))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    · congr 1
      · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin]
      · have hdist := prod_natAbs_sub_erase j
        have hcast : ((∏ k ∈ (Finset.univ : Finset (Fin s)).erase j,
            ((k.1 : ℤ) - (j.1 : ℤ)).natAbs : ℕ) : ℝ) =
            (j.1.factorial : ℝ) * ((s - 1 - j.1).factorial : ℝ) := by
          exact_mod_cast hdist
        simpa [Nat.cast_prod] using hcast
    · have hadd := factorial_mul_prod_add j.1 s
      have hcast : (j.1.factorial : ℝ) * (∏ k : Fin s, ((k.1 : ℝ) + (j.1 : ℝ) + 1)) =
          ((s + j.1).factorial : ℝ) := by
        have h1 : ((j.1.factorial * ∏ k : Fin s, (k.1 + j.1 + 1) : ℕ) : ℝ) =
            ((s + j.1).factorial : ℝ) := by exact_mod_cast hadd
        simpa [Nat.cast_mul, Nat.cast_prod, add_assoc] using h1
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin s))
        (fun k => (k.1 : ℝ) + (j.1 : ℝ) + 1) (Finset.mem_univ j)
      have hjf_ne : (j.1.factorial : ℝ) ≠ 0 := by positivity
      have hj2_ne : (2 * (j.1 : ℝ) + 1) ≠ 0 := by positivity
      rw [eq_div_iff (mul_ne_zero hjf_ne hj2_ne)]
      have h2j : (j.1 : ℝ) + (j.1 : ℝ) + 1 = 2 * (j.1 : ℝ) + 1 := by ring
      rw [← h2j]
      calc (∏ k ∈ (Finset.univ : Finset (Fin s)).erase j, ((k.1 : ℝ) + (j.1 : ℝ) + 1)) *
            ((j.1.factorial : ℝ) * ((j.1 : ℝ) + (j.1 : ℝ) + 1))
          = (j.1.factorial : ℝ) * (((j.1 : ℝ) + (j.1 : ℝ) + 1) *
              ∏ k ∈ (Finset.univ : Finset (Fin s)).erase j, ((k.1 : ℝ) + (j.1 : ℝ) + 1)) := by ring
        _ = (j.1.factorial : ℝ) * (∏ k : Fin s, ((k.1 : ℝ) + (j.1 : ℝ) + 1)) := by rw [hsplit]
        _ = ((s + j.1).factorial : ℝ) := hcast
  rw [hnum_eval, hden_split]
  have h4pow : (4 : ℝ) ^ s = 4 * (4 : ℝ) ^ (s - 1) := by
    have : s = (s - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h2pow : ((2 : ℝ) ^ s) ^ 2 = (4 : ℝ) ^ s := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hne1 : (2 * (j.1 : ℝ) + 1) ≠ 0 := by positivity
  have hne2 : (j.1.factorial : ℝ) ≠ 0 := by positivity
  have hne3 : ((s - 1 - j.1).factorial : ℝ) ≠ 0 := by positivity
  have hne4 : ((s + j.1).factorial : ℝ) ≠ 0 := by positivity
  have hne5 : (4 : ℝ) ^ (s - 1) ≠ 0 := by positivity
  have hne6 : (2 : ℝ) ^ s ≠ 0 := by positivity
  have hne7 : (4 : ℝ) ^ s ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7]
  rw [h2pow, h4pow]
  ring

/-- Central binomial bound by induction (`92N` Loop 1):
`(s + 1) * C(2s, s)² ≤ 16^s`, equivalently `C(2s, s) * 4^{-s} ≤ 1 / √(s + 1)`. -/
theorem central_binom_sq_bound (s : ℕ) :
    (s + 1) * (Nat.choose (2 * s) s) ^ 2 ≤ 16 ^ s := by
  induction s with
  | zero => simp
  | succ n ih =>
    -- Use `(n + 1) * C(2n + 2, n + 1) = (4n + 2) * C(2n, n)`
    have hstep : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
        (4 * n + 2) * Nat.choose (2 * n) n := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [show 2 * (n + 1) - (n + 1) = n + 1 by omega] at h1
      rw [show 2 * n - n = n by omega] at h2
      have hfact : (2 * (n + 1)).factorial = (2 * n + 2) * ((2 * n + 1) * (2 * n).factorial) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      have hpos : 0 < n.factorial * n.factorial * (n + 1) := by positivity
      have hmul :
          ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) * (n.factorial * n.factorial * (n + 1)) =
            ((4 * n + 2) * Nat.choose (2 * n) n) * (n.factorial * n.factorial * (n + 1)) := by
        calc ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) * (n.factorial * n.factorial * (n + 1))
            = Nat.choose (2 * (n + 1)) (n + 1) * (n + 1).factorial * (n + 1).factorial := by
                rw [Nat.factorial_succ]; ring
          _ = (2 * (n + 1)).factorial := h1
          _ = (2 * n + 2) * ((2 * n + 1) * (2 * n).factorial) := hfact
          _ = (2 * n + 2) * ((2 * n + 1) * (Nat.choose (2 * n) n * n.factorial * n.factorial)) := by
                rw [h2]
          _ = ((4 * n + 2) * Nat.choose (2 * n) n) * (n.factorial * n.factorial * (n + 1)) := by
                ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    have hmul_sq :
        (n + 1) ^ 2 * ((n + 2) * (Nat.choose (2 * (n + 1)) (n + 1)) ^ 2) ≤
          (n + 1) ^ 2 * 16 ^ (n + 1) := by
      have h1 : (n + 1) ^ 2 * ((n + 2) * (Nat.choose (2 * (n + 1)) (n + 1)) ^ 2) =
          (n + 2) * ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) ^ 2 := by ring
      rw [h1, hstep]
      have h2 : (n + 2) * ((4 * n + 2) * Nat.choose (2 * n) n) ^ 2 =
          (n + 2) * (4 * n + 2) ^ 2 * (Nat.choose (2 * n) n) ^ 2 := by ring
      rw [h2]
      have hpoly : (n + 2) * (4 * n + 2) ^ 2 ≤ 16 * (n + 1) ^ 3 := by nlinarith
      calc (n + 2) * (4 * n + 2) ^ 2 * (Nat.choose (2 * n) n) ^ 2
          ≤ (16 * (n + 1) ^ 3) * (Nat.choose (2 * n) n) ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = 16 * (n + 1) ^ 2 * ((n + 1) * (Nat.choose (2 * n) n) ^ 2) := by ring
        _ ≤ 16 * (n + 1) ^ 2 * 16 ^ n := Nat.mul_le_mul_left _ ih
        _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul_sq (by positivity)

/-- Real form of the central binomial bound: `C(2s, s) * 4^{-s} ≤ 1 / √(s + 1)`. -/
theorem central_binom_div_four_pow_le_inv_sqrt (s : ℕ) :
    (Nat.choose (2 * s) s : ℝ) / (4 : ℝ) ^ s ≤ 1 / Real.sqrt ((s : ℝ) + 1) := by
  have hsq : ((Nat.choose (2 * s) s : ℝ) / (4 : ℝ) ^ s) ^ 2 ≤ 1 / ((s : ℝ) + 1) := by
    have hnat : ((s + 1 : ℕ) : ℝ) * ((Nat.choose (2 * s) s : ℝ) ^ 2) ≤ (16 : ℝ) ^ s := by
      exact_mod_cast central_binom_sq_bound s
    have h16 : ((4 : ℝ) ^ s) ^ 2 = (16 : ℝ) ^ s := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, h16, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at hnat
    linarith
  have hpos : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
  calc (Nat.choose (2 * s) s : ℝ) / (4 : ℝ) ^ s
      = Real.sqrt (((Nat.choose (2 * s) s : ℝ) / (4 : ℝ) ^ s) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (1 / ((s : ℝ) + 1)) := Real.sqrt_le_sqrt hsq
    _ = 1 / Real.sqrt ((s : ℝ) + 1) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]

/-- Factorial ratio bound (`92N` Loop 1): for `j : Fin s`,
`(s!)² ≤ s * (s - 1 - j)! * (s + j)!`. -/
theorem factorial_sq_le_mul_shift {s : ℕ} (j : Fin s) :
    s.factorial ^ 2 ≤ s * ((s - 1 - j.1).factorial * (s + j.1).factorial) := by
  suffices h : ∀ k : ℕ, k < s →
      (s - 1).factorial * s.factorial ≤ (s - 1 - k).factorial * (s + k).factorial by
    have hk := h j.1 j.2
    have hs : 1 ≤ s := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j)
    have hfact : s.factorial = s * (s - 1).factorial := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, Nat.factorial_succ]
      rw [show s - 1 + 1 = s by omega]
    calc s.factorial ^ 2 = s.factorial * s.factorial := sq _
      _ = (s * (s - 1).factorial) * s.factorial := by rw [← hfact]
      _ = s * ((s - 1).factorial * s.factorial) := by ring
      _ ≤ s * ((s - 1 - j.1).factorial * (s + j.1).factorial) := Nat.mul_le_mul_left s hk
  intro k hk
  induction k with
  | zero => simp
  | succ r ih =>
    have hr : r < s := by omega
    have hprev := ih hr
    have hpos : 0 < s - 1 - r := by omega
    have hstep :
        (s - 1 - r) * ((s - 1 - (r + 1)).factorial * (s + (r + 1)).factorial) =
          (s + r + 1) * ((s - 1 - r).factorial * (s + r).factorial) := by
      have h1 : (s - 1 - r).factorial = (s - 1 - r) * (s - 1 - (r + 1)).factorial := by
        conv_lhs => rw [show s - 1 - r = (s - 1 - (r + 1)) + 1 by omega, Nat.factorial_succ]
        rw [show s - 1 - (r + 1) + 1 = s - 1 - r by omega]
      have h2 : (s + (r + 1)).factorial = (s + r + 1) * (s + r).factorial := by
        rw [show s + (r + 1) = (s + r) + 1 by omega, Nat.factorial_succ]
      rw [h1, h2]; ring
    have hle : (s - 1 - r) * ((s - 1 - r).factorial * (s + r).factorial) ≤
        (s - 1 - r) * ((s - 1 - (r + 1)).factorial * (s + (r + 1)).factorial) := by
      rw [hstep]
      exact Nat.mul_le_mul_right _ (by omega)
    exact hprev.trans (Nat.le_of_mul_le_mul_left hle hpos)

/-- **Outer Odd-Square Product Bound (`92N` Loop 1):**
`|∏_{k ≠ j} v_k / (v_k - v_j)| ≤ 4`. -/
theorem abs_prod_outer_le_four {T s : ℕ} (hT : 1 ≤ T) (j : Fin s) :
    |∏ k ∈ (Finset.univ : Finset (Fin s)).erase j,
        outerNodeVal T k / (outerNodeVal T k - outerNodeVal T j)| ≤ 4 := by
  rw [abs_prod_outer_eq hT j]
  have hfac_nat := factorial_sq_le_mul_shift j
  have hfac : ((s.factorial : ℝ) ^ 2) /
      (((s - 1 - j.1).factorial : ℝ) * ((s + j.1).factorial : ℝ)) ≤ (s : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hcast : ((s.factorial : ℝ) ^ 2) ≤
        (s : ℝ) * (((s - 1 - j.1).factorial : ℝ) * ((s + j.1).factorial : ℝ)) := by
      exact_mod_cast hfac_nat
    exact hcast
  have hbin : ((Nat.choose (2 * s) s : ℝ) / (4 : ℝ) ^ s) ^ 2 ≤ 1 / ((s : ℝ) + 1) := by
    have hnat : ((s + 1 : ℕ) : ℝ) * ((Nat.choose (2 * s) s : ℝ) ^ 2) ≤ (16 : ℝ) ^ s := by
      exact_mod_cast central_binom_sq_bound s
    have h16 : ((4 : ℝ) ^ s) ^ 2 = (16 : ℝ) ^ s := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, h16, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at hnat
    linarith
  have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := by positivity
  have hj1 : (1 : ℝ) ≤ 2 * (j.1 : ℝ) + 1 := by linarith
  have hdiv_le :
      4 * (s.factorial : ℝ) ^ 2 /
          ((2 * (j.1 : ℝ) + 1) * ((s - 1 - j.1).factorial : ℝ) * ((s + j.1).factorial : ℝ)) ≤
        4 * (s : ℝ) := by
    have h1 :
        4 * (s.factorial : ℝ) ^ 2 /
            ((2 * (j.1 : ℝ) + 1) * ((s - 1 - j.1).factorial : ℝ) * ((s + j.1).factorial : ℝ)) =
          (4 / (2 * (j.1 : ℝ) + 1)) *
            ((s.factorial : ℝ) ^ 2 /
              (((s - 1 - j.1).factorial : ℝ) * ((s + j.1).factorial : ℝ))) := by
      have ha : (2 * (j.1 : ℝ) + 1) ≠ 0 := by positivity
      have hb : ((s - 1 - j.1).factorial : ℝ) ≠ 0 := by positivity
      have hc : ((s + j.1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [ha, hb, hc]
    rw [h1]
    have h4div : 4 / (2 * (j.1 : ℝ) + 1) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hnn : 0 ≤ (s.factorial : ℝ) ^ 2 /
        (((s - 1 - j.1).factorial : ℝ) * ((s + j.1).factorial : ℝ)) := by positivity
    calc (4 / (2 * (j.1 : ℝ) + 1)) *
          ((s.factorial : ℝ) ^ 2 / (((s - 1 - j.1).factorial : ℝ) * ((s + j.1).factorial : ℝ)))
        ≤ 4 * ((s.factorial : ℝ) ^ 2 /
            (((s - 1 - j.1).factorial : ℝ) * ((s + j.1).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_right h4div hnn
      _ ≤ 4 * (s : ℝ) := mul_le_mul_of_nonneg_left hfac (by norm_num)
  calc (4 * (s.factorial : ℝ) ^ 2 /
          ((2 * (j.1 : ℝ) + 1) * ((s - 1 - j.1).factorial : ℝ) * ((s + j.1).factorial : ℝ))) *
          ((Nat.choose (2 * s) s : ℝ) / (4 : ℝ) ^ s) ^ 2
      ≤ (4 * (s : ℝ)) * (1 / ((s : ℝ) + 1)) :=
        mul_le_mul hdiv_le hbin (sq_nonneg _) (by positivity)
    _ ≤ 4 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith

/-- **Outer Lagrange Weight Bound (`92N` Loop 1):**
`|λ_{v_j}| ≤ 4 * B / v_j²` for `T ≥ 5`. -/
theorem abs_lagrangeWeight_outer_le {T s : ℕ} (hT : 5 ≤ T) (j : Fin s) :
    |lagrangeWeight T (s := s) (.outer j)| ≤ 4 * nodeBVal / (outerNodeVal T j) ^ 2 := by
  rw [lagrangeWeight_outer_eq, abs_mul, abs_mul]
  have hT1 : 1 ≤ T := by omega
  have hT4 : 4 ≤ T := by omega
  have hv0 := outerNodeVal_pos hT4 j
  have hv_ge : (25 : ℝ) / 4 ≤ outerNodeVal T j := by
    unfold outerNodeVal
    have hTr : (5 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := by positivity
    have hj : (1 : ℝ) ≤ (2 * (j.1 : ℝ) + 1) ^ 2 := by nlinarith
    have hTsq : (25 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsubA : outerNodeVal T j / 2 ≤ outerNodeVal T j - nodeAVal := by
    unfold nodeAVal; linarith
  have hsubB : outerNodeVal T j / 2 ≤ outerNodeVal T j - nodeBVal := by
    unfold nodeBVal; linarith
  have hfacA : |nodeAVal / (nodeAVal - outerNodeVal T j)| ≤ 1 / (2 * outerNodeVal T j) := by
    have hneg : nodeAVal - outerNodeVal T j < 0 := by unfold nodeAVal; linarith
    rw [abs_div, abs_of_pos (by unfold nodeAVal; norm_num : (0 : ℝ) < nodeAVal), abs_of_neg hneg]
    have hneg_eq : -(nodeAVal - outerNodeVal T j) = outerNodeVal T j - nodeAVal := by ring
    rw [hneg_eq]
    unfold nodeAVal
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hfacB : |nodeBVal / (nodeBVal - outerNodeVal T j)| ≤ 2 * nodeBVal / outerNodeVal T j := by
    have hneg : nodeBVal - outerNodeVal T j < 0 := by unfold nodeBVal; linarith
    rw [abs_div, abs_of_pos (by unfold nodeBVal; norm_num : (0 : ℝ) < nodeBVal), abs_of_neg hneg]
    have hneg_eq : -(nodeBVal - outerNodeVal T j) = outerNodeVal T j - nodeBVal := by ring
    rw [hneg_eq]
    rw [div_le_div_iff₀ (by linarith) hv0]
    unfold nodeBVal at *
    linarith
  have hout := abs_prod_outer_le_four hT1 j
  have hAB : |nodeAVal / (nodeAVal - outerNodeVal T j)| *
      |nodeBVal / (nodeBVal - outerNodeVal T j)| ≤ nodeBVal / (outerNodeVal T j) ^ 2 := by
    calc |nodeAVal / (nodeAVal - outerNodeVal T j)| * |nodeBVal / (nodeBVal - outerNodeVal T j)|
        ≤ (1 / (2 * outerNodeVal T j)) * (2 * nodeBVal / outerNodeVal T j) :=
          mul_le_mul hfacA hfacB (abs_nonneg _) (by positivity)
      _ = nodeBVal / (outerNodeVal T j) ^ 2 := by field_simp [hv0.ne']
  calc |nodeAVal / (nodeAVal - outerNodeVal T j)| * |nodeBVal / (nodeBVal - outerNodeVal T j)| *
        |∏ k ∈ (Finset.univ : Finset (Fin s)).erase j,
          outerNodeVal T k / (outerNodeVal T k - outerNodeVal T j)|
      ≤ (nodeBVal / (outerNodeVal T j) ^ 2) * 4 :=
        mul_le_mul hAB hout (abs_nonneg _)
          (div_nonneg (by unfold nodeBVal; positivity) (sq_nonneg _))
    _ = 4 * nodeBVal / (outerNodeVal T j) ^ 2 := by ring

/-- **Total Variation Bound (`92N` Loop 1):**
`∑ x : NodeIdx s, |λ_x| < 5` for `T ≥ 10`. -/
theorem sum_abs_lagrangeWeight_lt_five {T s : ℕ} (hT : 10 ≤ T) :
    ∑ x : NodeIdx s, |lagrangeWeight T x| < 5 := by
  rw [sum_nodeIdx]
  have hT5 : 5 ≤ T := by omega
  have hA := lagrangeWeight_nodeA_bounds (s := s) hT
  have hB := lagrangeWeight_nodeB_bounds (s := s) hT
  have hAbsA : |lagrangeWeight T (s := s) .nodeA| < 2 := by
    rw [abs_of_pos hA.1]; exact hA.2
  have houter_sum : ∑ j : Fin s, |lagrangeWeight T (s := s) (.outer j)| ≤ 1 := by
    have hstep : ∑ j : Fin s, |lagrangeWeight T (s := s) (.outer j)| ≤
        ∑ j : Fin s, 4 * nodeBVal / (outerNodeVal T j) ^ 2 :=
      Finset.sum_le_sum fun j _ => abs_lagrangeWeight_outer_le hT5 j
    have hTr : (10 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
    have hquad : ∑ j : Fin s, 4 * nodeBVal / (outerNodeVal T j) ^ 2 ≤
        (64 * nodeBVal / (T : ℝ) ^ 4) * ∑ j : Fin s, (1 : ℝ) / (2 * (j.1 : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      unfold outerNodeVal
      have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := by positivity
      have hj1 : (1 : ℝ) ≤ (2 * (j.1 : ℝ) + 1) ^ 2 := by nlinarith
      have hden_eq : ((T : ℝ) ^ 2 * (2 * (j.1 : ℝ) + 1) ^ 2 / 4) ^ 2 =
          (T : ℝ) ^ 4 * (2 * (j.1 : ℝ) + 1) ^ 4 / 16 := by ring
      rw [hden_eq]
      have hlhs : 4 * nodeBVal / ((T : ℝ) ^ 4 * (2 * (j.1 : ℝ) + 1) ^ 4 / 16) =
          (64 * nodeBVal / (T : ℝ) ^ 4) * (1 / (2 * (j.1 : ℝ) + 1) ^ 4) := by
        field_simp [hTpos.ne']; ring
      rw [hlhs]
      refine mul_le_mul_of_nonneg_left ?_ (by unfold nodeBVal; positivity)
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hinv := sum_inv_odd_sq_le s
    have hT2 : (100 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    have hT4 : (10000 : ℝ) ≤ (T : ℝ) ^ 4 := by nlinarith
    have hcoeff : 64 * nodeBVal / (T : ℝ) ^ 4 ≤ 144 / 10000 := by
      unfold nodeBVal
      rw [show (64 : ℝ) * (9 / 4) = 144 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT4
    have hprod_bound :
        (64 * nodeBVal / (T : ℝ) ^ 4) * ∑ j : Fin s, (1 : ℝ) / (2 * (j.1 : ℝ) + 1) ^ 2 ≤ 1 := by
      calc (64 * nodeBVal / (T : ℝ) ^ 4) * ∑ j : Fin s, (1 : ℝ) / (2 * (j.1 : ℝ) + 1) ^ 2
          ≤ (144 / 10000) * (3 / 2) :=
            mul_le_mul hcoeff hinv (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    exact hstep.trans (hquad.trans hprod_bound)
  linarith

/-- **Positive-Part Bound on `f` (`92N` Loop 1):**
`∑ x : NodeIdx s, max (λ_x) 0 * f(v_x) < 2 + 64 * B * C / T² < 3`
under `Loop1Params`. -/
theorem sum_pos_lagrangeWeight_mul_targetF_lt_three (p : Loop1Params) :
    ∑ x : NodeIdx p.s, max (lagrangeWeight p.T x) 0 * targetF p.C (nodeVal p.T x) < 3 := by
  rw [sum_nodeIdx]
  have hT10 : 10 ≤ p.T := by have := p.T_ge_800; omega
  have hT5 : 5 ≤ p.T := by omega
  have hT4 : 4 ≤ p.T := by omega
  have hA := lagrangeWeight_nodeA_bounds (s := p.s) hT10
  have hB := lagrangeWeight_nodeB_bounds (s := p.s) hT10
  have htermA : max (lagrangeWeight p.T (s := p.s) .nodeA) 0 *
      targetF p.C (nodeVal p.T (s := p.s) .nodeA) < 2 := by
    have hfA : targetF p.C (nodeVal p.T (s := p.s) .nodeA) = 1 := by
      unfold targetF nodeVal nodeAVal; ring
    rw [hfA, mul_one, max_eq_left hA.1.le]
    exact hA.2
  have htermB : max (lagrangeWeight p.T (s := p.s) .nodeB) 0 *
      targetF p.C (nodeVal p.T (s := p.s) .nodeB) = 0 := by
    rw [max_eq_right hB.1.le, zero_mul]
  have houter :
      ∑ j : Fin p.s, max (lagrangeWeight p.T (s := p.s) (.outer j)) 0 *
          targetF p.C (nodeVal p.T (.outer j)) ≤
        64 * nodeBVal * (p.C : ℝ) / (p.T : ℝ) ^ 2 := by
    have hC4 : (4 : ℝ) ≤ (p.C : ℝ) := by exact_mod_cast (show 4 ≤ p.C by have := p.C_ge_64; omega)
    have hstep :
        ∑ j : Fin p.s, max (lagrangeWeight p.T (s := p.s) (.outer j)) 0 *
            targetF p.C (nodeVal p.T (.outer j)) ≤
          ∑ j : Fin p.s, (4 * nodeBVal * (p.C : ℝ)) * (1 / outerNodeVal p.T j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hv0 := outerNodeVal_pos hT4 j
      have hf_pos : 0 ≤ targetF p.C (nodeVal p.T (s := p.s) (.outer j)) := by
        unfold targetF nodeVal
        have hvB := outerNodeVal_gt_B hT4 j
        unfold nodeBVal at hvB
        nlinarith
      have hf_le : targetF p.C (nodeVal p.T (s := p.s) (.outer j)) ≤
          (p.C : ℝ) * outerNodeVal p.T j := by
        unfold targetF nodeVal; linarith
      have hmax_le : max (lagrangeWeight p.T (s := p.s) (.outer j)) 0 ≤
          |lagrangeWeight p.T (s := p.s) (.outer j)| := by
        exact max_le (le_abs_self _) (abs_nonneg _)
      have hlam_le := hmax_le.trans (abs_lagrangeWeight_outer_le hT5 j)
      calc max (lagrangeWeight p.T (s := p.s) (.outer j)) 0 *
              targetF p.C (nodeVal p.T (s := p.s) (.outer j))
          ≤ (4 * nodeBVal / (outerNodeVal p.T j) ^ 2) * ((p.C : ℝ) * outerNodeVal p.T j) :=
            mul_le_mul hlam_le hf_le hf_pos (by unfold nodeBVal; positivity)
        _ = (4 * nodeBVal * (p.C : ℝ)) * (1 / outerNodeVal p.T j) := by
            field_simp [hv0.ne']
    rw [← Finset.mul_sum] at hstep
    have hinv := sum_inv_outerNodeVal_le p.T p.s
    have hcoeff_nn : 0 ≤ 4 * nodeBVal * (p.C : ℝ) := by unfold nodeBVal; positivity
    calc ∑ j : Fin p.s, max (lagrangeWeight p.T (s := p.s) (.outer j)) 0 *
            targetF p.C (nodeVal p.T (.outer j))
        ≤ (4 * nodeBVal * (p.C : ℝ)) * (8 / (p.T : ℝ) ^ 2) :=
          hstep.trans (mul_le_mul_of_nonneg_left hinv hcoeff_nn)
      _ ≤ 64 * nodeBVal * (p.C : ℝ) / (p.T : ℝ) ^ 2 := by
          have hTpos : (0 : ℝ) < (p.T : ℝ) ^ 2 := by
            have : (10 : ℝ) ≤ (p.T : ℝ) := by exact_mod_cast hT10
            positivity
          have : (4 * nodeBVal * (p.C : ℝ)) * (8 / (p.T : ℝ) ^ 2) =
              32 * nodeBVal * (p.C : ℝ) / (p.T : ℝ) ^ 2 := by ring
          rw [this]
          have hnn : 0 ≤ 32 * nodeBVal * (p.C : ℝ) / (p.T : ℝ) ^ 2 := by unfold nodeBVal; positivity
          have h64 : 64 * nodeBVal * (p.C : ℝ) / (p.T : ℝ) ^ 2 =
              2 * (32 * nodeBVal * (p.C : ℝ) / (p.T : ℝ) ^ 2) := by ring
          linarith
  have htail_lt_one : 64 * nodeBVal * (p.C : ℝ) / (p.T : ℝ) ^ 2 < 1 := by
    have hTge : (10000 : ℝ) * (p.C : ℝ) ≤ (p.T : ℝ) ^ 2 := by
      unfold Loop1Params.C
      exact_mod_cast p.hT_ge
    have hTpos : (0 : ℝ) < (p.T : ℝ) ^ 2 := by
      have : (10 : ℝ) ≤ (p.T : ℝ) := by exact_mod_cast hT10
      positivity
    rw [div_lt_one hTpos]
    unfold nodeBVal
    have hCpos : (64 : ℝ) ≤ (p.C : ℝ) := by exact_mod_cast p.C_ge_64
    linarith
  linarith

/-- **All-`ε` Relative-Error Detection Theorem (`92N` Loop 1):**
For **every** fixed `0 ≤ ε < 1` (encoded in `p : Loop1Params`) and **every** node-averaged
function `g : NodeIdx p.s → ℝ` satisfying the pointwise relative-error interval
`(1 - ε) f(v_x) ≤ g(x) ≤ (1 + ε) f(v_x)` at every node `x`,
`∑ x, λ_x * g(x) ≤ (1 - C / 4) / b + 6 < -8`. -/
theorem lagrange_relative_error_detection (p : Loop1Params)
    (g : NodeIdx p.s → ℝ)
    (hg_lo : ∀ x : NodeIdx p.s, (1 - p.ε) * targetF p.C (nodeVal p.T x) ≤ g x)
    (hg_hi : ∀ x : NodeIdx p.s, g x ≤ (1 + p.ε) * targetF p.C (nodeVal p.T x)) :
    ∑ x : NodeIdx p.s, lagrangeWeight p.T x * g x ≤ (1 - (p.C : ℝ) / 4) / (p.b : ℝ) + 6 ∧
      (1 - (p.C : ℝ) / 4) / (p.b : ℝ) + 6 < -8 := by
  have hT4 := p.T_ge_four
  have hpointwise : ∀ x : NodeIdx p.s,
      lagrangeWeight p.T x * g x ≤
        (1 - p.ε) * (lagrangeWeight p.T x * targetF p.C (nodeVal p.T x)) +
          2 * p.ε * (max (lagrangeWeight p.T x) 0 * targetF p.C (nodeVal p.T x)) := by
    intro x
    by_cases hpos : 0 ≤ lagrangeWeight p.T x
    · rw [max_eq_left hpos]
      have h1 := mul_le_mul_of_nonneg_left (hg_hi x) hpos
      linarith
    · push Not at hpos
      rw [max_eq_right hpos.le, zero_mul, mul_zero, add_zero]
      have h1 := mul_le_mul_of_nonpos_left (hg_lo x) hpos.le
      linarith
  have hsum :
      ∑ x : NodeIdx p.s, lagrangeWeight p.T x * g x ≤
        (1 - p.ε) * (∑ x : NodeIdx p.s, lagrangeWeight p.T x * targetF p.C (nodeVal p.T x)) +
          2 * p.ε * (∑ x : NodeIdx p.s,
            max (lagrangeWeight p.T x) 0 * targetF p.C (nodeVal p.T x)) := by
    calc ∑ x : NodeIdx p.s, lagrangeWeight p.T x * g x
        ≤ ∑ x : NodeIdx p.s,
            ((1 - p.ε) * (lagrangeWeight p.T x * targetF p.C (nodeVal p.T x)) +
              2 * p.ε * (max (lagrangeWeight p.T x) 0 * targetF p.C (nodeVal p.T x))) :=
          Finset.sum_le_sum fun x _ => hpointwise x
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_lagrangeWeight_targetF hT4 p.C] at hsum
  have hDf_neg : 1 - (p.C : ℝ) / 4 < 0 := by
    have : (64 : ℝ) ≤ (p.C : ℝ) := by exact_mod_cast p.C_ge_64
    linarith
  have hb_pos : (0 : ℝ) < (p.b : ℝ) := by exact_mod_cast (show 0 < p.b by have := p.hb_pos; omega)
  have h1eps_ge : 1 / (p.b : ℝ) ≤ 1 - p.ε := by
    rw [div_le_iff₀ hb_pos]
    linarith [p.hb_ge]
  have hfirst : (1 - p.ε) * (1 - (p.C : ℝ) / 4) ≤ (1 - (p.C : ℝ) / 4) / (p.b : ℝ) := by
    have := mul_le_mul_of_nonpos_right h1eps_ge hDf_neg.le
    simpa [div_eq_mul_inv, mul_comm] using this
  have hpos_part := sum_pos_lagrangeWeight_mul_targetF_lt_three p
  have hpos_nn : 0 ≤ ∑ x : NodeIdx p.s,
      max (lagrangeWeight p.T x) 0 * targetF p.C (nodeVal p.T x) := by
    refine Finset.sum_nonneg fun x _ => mul_nonneg (le_max_right _ _) ?_
    unfold targetF
    cases x with
    | nodeA => unfold nodeVal nodeAVal; norm_num
    | nodeB => unfold nodeVal nodeBVal; positivity
    | outer j =>
      unfold nodeVal
      have hvB := outerNodeVal_gt_B hT4 j
      unfold nodeBVal at hvB
      have : (0 : ℝ) ≤ (p.C : ℝ) := by positivity
      nlinarith
  have hsecond :
      2 * p.ε * (∑ x : NodeIdx p.s,
          max (lagrangeWeight p.T x) 0 * targetF p.C (nodeVal p.T x)) ≤ 6 := by
    have hε1 : p.ε ≤ 1 := p.hε_lt_one.le
    have hε0 : 0 ≤ p.ε := p.hε_nonneg
    nlinarith
  have hbound : (1 - (p.C : ℝ) / 4) / (p.b : ℝ) + 6 < -8 := by
    have hCeq : (p.C : ℝ) = 64 * (p.b : ℝ) := by unfold Loop1Params.C; push_cast; ring
    rw [hCeq]
    have hsimp : (1 - 64 * (p.b : ℝ) / 4) / (p.b : ℝ) = 1 / (p.b : ℝ) - 16 := by
      field_simp [hb_pos.ne']
      ring
    rw [hsimp]
    have hbinv : 1 / (p.b : ℝ) ≤ 1 := by
      rw [div_le_one hb_pos]
      exact_mod_cast p.hb_pos
    linarith
  exact ⟨by linarith, hbound⟩

end LagrangeSliceFunctional

/-! ## Section 2: Harmonic / Slice-SOS Positivity of `D` (`92N` Loop 1) -/

section HarmonicSliceSOS

/-- The weight-`w` slice of the `m`-bit Boolean cube `{0, 1}^m`, represented as subsets
`z : Finset (Fin m)` of cardinality `w`. -/
def slice (m w : ℕ) : Finset (Finset (Fin m)) :=
  Finset.powersetCard w Finset.univ

theorem card_slice (m w : ℕ) : (slice m w).card = Nat.choose m w := by
  simp [slice]

/-- Uniform average of a function `F : Finset (Fin m) → ℝ` over the weight-`w` slice. -/
noncomputable def sliceAvg (m w : ℕ) (F : Finset (Fin m) → ℝ) : ℝ :=
  (∑ z ∈ slice m w, F z) / (Nat.choose m w : ℝ)

theorem sliceAvg_add (m w : ℕ) (F G : Finset (Fin m) → ℝ) :
    sliceAvg m w (fun z => F z + G z) = sliceAvg m w F + sliceAvg m w G := by
  unfold sliceAvg
  rw [Finset.sum_add_distrib, add_div]

theorem sliceAvg_smul (m w : ℕ) (c : ℝ) (F : Finset (Fin m) → ℝ) :
    sliceAvg m w (fun z => c * F z) = c * sliceAvg m w F := by
  unfold sliceAvg
  rw [← Finset.mul_sum, mul_div_assoc]

theorem sliceAvg_sum {ι : Type*} (m w : ℕ) (S : Finset ι) (F : ι → Finset (Fin m) → ℝ) :
    sliceAvg m w (fun z => ∑ i ∈ S, F i z) = ∑ i ∈ S, sliceAvg m w (F i) := by
  unfold sliceAvg
  rw [Finset.sum_comm, Finset.sum_div]

theorem sliceAvg_const {m w : ℕ} (hw : w ≤ m) (c : ℝ) :
    sliceAvg m w (fun _ => c) = c := by
  unfold sliceAvg
  rw [Finset.sum_const, card_slice, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Nat.choose m w : ℝ) := by exact_mod_cast Nat.choose_pos hw
  field_simp [hpos.ne']

theorem sliceAvg_le_sliceAvg {m w : ℕ} {F G : Finset (Fin m) → ℝ}
    (h : ∀ z ∈ slice m w, F z ≤ G z) : sliceAvg m w F ≤ sliceAvg m w G := by
  unfold sliceAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

theorem abs_sliceAvg_le {m w : ℕ} (hw : w ≤ m) {F : Finset (Fin m) → ℝ} {M : ℝ}
    (_hM : 0 ≤ M) (hF : ∀ z ∈ slice m w, |F z| ≤ M) :
    |sliceAvg m w F| ≤ M := by
  unfold sliceAvg
  have hpos : (0 : ℝ) < (Nat.choose m w : ℝ) := by exact_mod_cast Nat.choose_pos hw
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∑ z ∈ slice m w, F z|
      ≤ ∑ z ∈ slice m w, |F z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ slice m w, M := Finset.sum_le_sum hF
    _ = M * (Nat.choose m w : ℝ) := by rw [Finset.sum_const, card_slice, nsmul_eq_mul, mul_comm]

/-- Multilinear monomial `z_I = ∏_{i ∈ I} z_i` on `{0, 1}^m` (as indicator `1_{I ⊆ z}`). -/
def monomial {m : ℕ} (I z : Finset (Fin m)) : ℝ :=
  if I ⊆ z then 1 else 0

theorem monomial_mul {m : ℕ} (I J z : Finset (Fin m)) :
    monomial I z * monomial J z = monomial (I ∪ J) z := by
  unfold monomial
  by_cases hI : I ⊆ z <;> by_cases hJ : J ⊆ z
  · simp [hI, hJ, Finset.union_subset hI hJ]
  · have hU : ¬ (I ∪ J ⊆ z) := fun h => hJ (Finset.subset_union_right.trans h)
    simp [hI, hJ, hU]
  · have hU : ¬ (I ∪ J ⊆ z) := fun h => hI (Finset.subset_union_left.trans h)
    simp [hI, hJ, hU]
  · have hU : ¬ (I ∪ J ⊆ z) := fun h => hI (Finset.subset_union_left.trans h)
    simp [hI, hJ, hU]

theorem abs_monomial_le_one {m : ℕ} (I z : Finset (Fin m)) : |monomial I z| ≤ 1 := by
  unfold monomial
  split_ifs <;> norm_num

/-- Lower slice weight `w_-(x) = (m - r(x)) / 2` for node `x : NodeIdx s` (`m = 2 T s + 1`). -/
def loSliceWeight (T s : ℕ) (x : NodeIdx s) : ℕ :=
  (2 * T * s + 1 - nodeRadius T x) / 2

/-- Upper slice weight `w_+(x) = (m + r(x)) / 2` for node `x : NodeIdx s` (`m = 2 T s + 1`). -/
def hiSliceWeight (T s : ℕ) (x : NodeIdx s) : ℕ :=
  (2 * T * s + 1 + nodeRadius T x) / 2

theorem loSliceWeight_le {T s : ℕ} (x : NodeIdx s) :
    loSliceWeight T s x ≤ 2 * T * s + 1 := by
  unfold loSliceWeight; omega

theorem hiSliceWeight_le {T s : ℕ} (hT : 4 ≤ T) (hs : 1 ≤ s) (x : NodeIdx s) :
    hiSliceWeight T s x ≤ 2 * T * s + 1 := by
  have hlt := nodeRadius_lt_m hT hs x
  unfold hiSliceWeight; omega

theorem loSliceWeight_cast {T s : ℕ} (hT_odd : Odd T) (hT : 4 ≤ T) (hs : 1 ≤ s) (x : NodeIdx s) :
    (loSliceWeight T s x : ℝ) = ((2 * T * s + 1 : ℕ) : ℝ) / 2 - (nodeRadius T x : ℝ) / 2 := by
  have hodd := nodeRadius_odd hT_odd x
  have hlt := nodeRadius_lt_m hT hs x
  rcases hodd with ⟨k, hk⟩
  unfold loSliceWeight
  have hmul : 2 * T * s = 2 * (T * s) := by ring
  have hdiv : (2 * T * s + 1 - nodeRadius T x) / 2 = T * s - k := by omega
  rw [hdiv]
  have hkle : k ≤ T * s := by omega
  have hkcast : (nodeRadius T x : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
  rw [Nat.cast_sub hkle, hkcast]
  push_cast
  ring

theorem hiSliceWeight_cast {T s : ℕ} (hT_odd : Odd T) (x : NodeIdx s) :
    (hiSliceWeight T s x : ℝ) = ((2 * T * s + 1 : ℕ) : ℝ) / 2 + (nodeRadius T x : ℝ) / 2 := by
  have hodd := nodeRadius_odd hT_odd x
  rcases hodd with ⟨k, hk⟩
  unfold hiSliceWeight
  have hmul : 2 * T * s = 2 * (T * s) := by ring
  have hdiv : (2 * T * s + 1 + nodeRadius T x) / 2 = T * s + k + 1 := by omega
  rw [hdiv]
  have hkcast : (nodeRadius T x : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
  rw [hkcast]
  push_cast
  ring

/-- The **Seam 92N signed slice functional `D`** on Boolean functions `F : Finset (Fin m) → ℝ`
(`m = 2 T s + 1`): splits each Lagrange weight `λ_x` equally between the two symmetric slices
`w_-(x)` and `w_+(x)` having `(w - m/2)² = nodeVal T x`. -/
noncomputable def signedSliceExpect (T s : ℕ) (F : Finset (Fin (2 * T * s + 1)) → ℝ) : ℝ :=
  ∑ x : NodeIdx s, lagrangeWeight T x *
    ((sliceAvg (2 * T * s + 1) (loSliceWeight T s x) F +
      sliceAvg (2 * T * s + 1) (hiSliceWeight T s x) F) / 2)

theorem signedSliceExpect_add (T s : ℕ) (F G : Finset (Fin (2 * T * s + 1)) → ℝ) :
    signedSliceExpect T s (fun z => F z + G z) =
      signedSliceExpect T s F + signedSliceExpect T s G := by
  unfold signedSliceExpect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sliceAvg_add, sliceAvg_add]
  ring

theorem signedSliceExpect_smul (T s : ℕ) (c : ℝ) (F : Finset (Fin (2 * T * s + 1)) → ℝ) :
    signedSliceExpect T s (fun z => c * F z) = c * signedSliceExpect T s F := by
  unfold signedSliceExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sliceAvg_smul, sliceAvg_smul]
  ring

theorem signedSliceExpect_sum {ι : Type*} (T s : ℕ) (S : Finset ι)
    (F : ι → Finset (Fin (2 * T * s + 1)) → ℝ) :
    signedSliceExpect T s (fun z => ∑ i ∈ S, F i z) =
      ∑ i ∈ S, signedSliceExpect T s (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [signedSliceExpect, sliceAvg]
  | @insert a S' ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [signedSliceExpect_add, ih]

/-- Bounded-variation inequality for `D`: if `|F z| ≤ M` everywhere on `{0, 1}^m`, then
`|D(F)| ≤ 5 * M` (strictly `< 5 * M` when `M > 0`). -/
theorem abs_signedSliceExpect_le {T s : ℕ} (hT : 10 ≤ T) (hs : 1 ≤ s)
    {F : Finset (Fin (2 * T * s + 1)) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ z : Finset (Fin (2 * T * s + 1)), |F z| ≤ M) :
    |signedSliceExpect T s F| ≤ 5 * M := by
  have hT4 : 4 ≤ T := by omega
  unfold signedSliceExpect
  calc |∑ x : NodeIdx s, lagrangeWeight T x *
          ((sliceAvg (2 * T * s + 1) (loSliceWeight T s x) F +
            sliceAvg (2 * T * s + 1) (hiSliceWeight T s x) F) / 2)|
      ≤ ∑ x : NodeIdx s, |lagrangeWeight T x *
          ((sliceAvg (2 * T * s + 1) (loSliceWeight T s x) F +
            sliceAvg (2 * T * s + 1) (hiSliceWeight T s x) F) / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : NodeIdx s, |lagrangeWeight T x| * M := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hlo := abs_sliceAvg_le (loSliceWeight_le x) hM (fun z _ => hF z)
        have hhi := abs_sliceAvg_le (hiSliceWeight_le hT4 hs x) hM (fun z _ => hF z)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
        linarith [abs_add_le (sliceAvg (2 * T * s + 1) (loSliceWeight T s x) F)
          (sliceAvg (2 * T * s + 1) (hiSliceWeight T s x) F)]
    _ = (∑ x : NodeIdx s, |lagrangeWeight T x|) * M := by rw [← Finset.sum_mul]
    _ ≤ 5 * M := mul_le_mul_of_nonneg_right (sum_abs_lagrangeWeight_lt_five hT).le hM

/-- Target function `f(z) = 1 + C ((|z| - m / 2)² - 1 / 4)` on Boolean subsets `z : Finset (Fin m)`. -/
noncomputable def targetFOnBits (C m : ℕ) (z : Finset (Fin m)) : ℝ :=
  targetF C (((z.card : ℝ) - (m : ℝ) / 2) ^ 2)

/-- **All-`ε` Relative-Error Detection on the Boolean Cube (`92N` Loop 1):**
For **every** `p : Loop1Params` and **every** `g : Finset (Fin p.m) → ℝ` lying pointwise in
`[(1 - ε) f(z), (1 + ε) f(z)]`, `D(g) ≤ (1 - C / 4) / b + 6 < -8`. -/
theorem signedSliceExpect_relative_error_detection (p : Loop1Params)
    (g : Finset (Fin p.m) → ℝ)
    (hg_lo : ∀ z : Finset (Fin p.m), (1 - p.ε) * targetFOnBits p.C p.m z ≤ g z)
    (hg_hi : ∀ z : Finset (Fin p.m), g z ≤ (1 + p.ε) * targetFOnBits p.C p.m z) :
    signedSliceExpect p.T p.s g ≤ (1 - (p.C : ℝ) / 4) / (p.b : ℝ) + 6 ∧
      (1 - (p.C : ℝ) / 4) / (p.b : ℝ) + 6 < -8 := by
  have hT4 := p.T_ge_four
  let gbar : NodeIdx p.s → ℝ := fun x =>
    (sliceAvg p.m (loSliceWeight p.T p.s x) g + sliceAvg p.m (hiSliceWeight p.T p.s x) g) / 2
  have hlo_const : ∀ x : NodeIdx p.s, ∀ z ∈ slice p.m (loSliceWeight p.T p.s x),
      targetFOnBits p.C p.m z = targetF p.C (nodeVal p.T x) := by
    intro x z hz
    have hcard : z.card = loSliceWeight p.T p.s x := (Finset.mem_powersetCard.mp hz).2
    unfold targetFOnBits Loop1Params.m at *
    rw [hcard, loSliceWeight_cast p.hT_odd hT4 p.hs_pos x, nodeVal_eq_radius_sq_div_four]
    congr 1; ring
  have hhi_const : ∀ x : NodeIdx p.s, ∀ z ∈ slice p.m (hiSliceWeight p.T p.s x),
      targetFOnBits p.C p.m z = targetF p.C (nodeVal p.T x) := by
    intro x z hz
    have hcard : z.card = hiSliceWeight p.T p.s x := (Finset.mem_powersetCard.mp hz).2
    unfold targetFOnBits Loop1Params.m at *
    rw [hcard, hiSliceWeight_cast p.hT_odd x, nodeVal_eq_radius_sq_div_four]
    congr 1; ring
  have hgbar_lo : ∀ x : NodeIdx p.s, (1 - p.ε) * targetF p.C (nodeVal p.T x) ≤ gbar x := by
    intro x
    have h1 : (1 - p.ε) * targetF p.C (nodeVal p.T x) ≤
        sliceAvg p.m (loSliceWeight p.T p.s x) g := by
      rw [← sliceAvg_const (loSliceWeight_le x) ((1 - p.ε) * targetF p.C (nodeVal p.T x))]
      exact sliceAvg_le_sliceAvg fun z hz => by rw [← hlo_const x z hz]; exact hg_lo z
    have h2 : (1 - p.ε) * targetF p.C (nodeVal p.T x) ≤
        sliceAvg p.m (hiSliceWeight p.T p.s x) g := by
      rw [← sliceAvg_const (hiSliceWeight_le hT4 p.hs_pos x) ((1 - p.ε) * targetF p.C (nodeVal p.T x))]
      exact sliceAvg_le_sliceAvg fun z hz => by rw [← hhi_const x z hz]; exact hg_lo z
    dsimp [gbar]; linarith
  have hgbar_hi : ∀ x : NodeIdx p.s, gbar x ≤ (1 + p.ε) * targetF p.C (nodeVal p.T x) := by
    intro x
    have h1 : sliceAvg p.m (loSliceWeight p.T p.s x) g ≤
        (1 + p.ε) * targetF p.C (nodeVal p.T x) := by
      rw [← sliceAvg_const (loSliceWeight_le x) ((1 + p.ε) * targetF p.C (nodeVal p.T x))]
      exact sliceAvg_le_sliceAvg fun z hz => by rw [← hlo_const x z hz]; exact hg_hi z
    have h2 : sliceAvg p.m (hiSliceWeight p.T p.s x) g ≤
        (1 + p.ε) * targetF p.C (nodeVal p.T x) := by
      rw [← sliceAvg_const (hiSliceWeight_le hT4 p.hs_pos x) ((1 + p.ε) * targetF p.C (nodeVal p.T x))]
      exact sliceAvg_le_sliceAvg fun z hz => by rw [← hhi_const x z hz]; exact hg_hi z
    dsimp [gbar]; linarith
  exact lagrange_relative_error_detection p gbar hgbar_lo hgbar_hi

/-! ### Falling-Factorial Monomial Slice Average & Midpoint Symmetrization -/

/-- Formal falling-factorial polynomial `(X)_k = ∏_{r=0}^{k-1} (X - r)` in `ℝ[X]`. -/
noncomputable def descPoly (k : ℕ) : Polynomial ℝ :=
  ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (r : ℝ))

theorem natDegree_descPoly_le (k : ℕ) : (descPoly k).natDegree ≤ k := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    unfold descPoly at ih ⊢
    rw [Finset.prod_range_succ]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih (Polynomial.natDegree_X_sub_C_le _))

theorem eval_descPoly_nat (w k : ℕ) :
    (descPoly k).eval (w : ℝ) = (w.descFactorial k : ℝ) := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    unfold descPoly at ih ⊢
    rw [Finset.prod_range_succ, Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Nat.descFactorial_succ]
    by_cases hkw : k ≤ w
    · rw [Nat.cast_mul, Nat.cast_sub hkw]; ring
    · push Not at hkw
      have h0 : w.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have h0' : w - k = 0 := by omega
      simp [h0, h0']

/-- Counting identity: on `slice m w`, the number of subsets containing a fixed `I` is
`C(m - |I|, w - |I|)` if `|I| ≤ w`, else `0`. -/
theorem card_slice_filter_subset {m w : ℕ} (I : Finset (Fin m)) :
    ((slice m w).filter (fun z => I ⊆ z)).card =
      if I.card ≤ w then Nat.choose (m - I.card) (w - I.card) else 0 := by
  split_ifs with hIw
  · have hbij : ((slice m w).filter (fun z => I ⊆ z)).card =
        (Finset.powersetCard (w - I.card) (Finset.univ \ I)).card := by
      refine Finset.card_bij (fun z _ => z \ I) ?_ ?_ ?_
      · intro z hz
        simp only [slice, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and] at hz ⊢
        refine ⟨fun a ha => ?_, ?_⟩
        · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ha ⊢
          exact ha.2
        · rw [Finset.card_sdiff_of_subset hz.2, hz.1]
      · intro z1 hz1 z2 hz2 heq
        simp only [slice, Finset.mem_filter, Finset.mem_powersetCard] at hz1 hz2
        have h1 : z1 \ I ∪ I = z1 := Finset.sdiff_union_of_subset hz1.2
        have h2 : z2 \ I ∪ I = z2 := Finset.sdiff_union_of_subset hz2.2
        rw [← h1, ← h2, heq]
      · intro A hA
        simp only [Finset.mem_powersetCard] at hA
        refine ⟨A ∪ I, ?_, ?_⟩
        · simp only [slice, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and]
          refine ⟨?_, Finset.subset_union_right⟩
          have hdisj : Disjoint A I := by
            rw [Finset.disjoint_left]
            intro a ha
            exact (Finset.mem_sdiff.mp (hA.1 ha)).2
          rw [Finset.card_union_of_disjoint hdisj, hA.2]
          omega
        · have hdisj : Disjoint A I := by
            rw [Finset.disjoint_left]
            intro a ha
            exact (Finset.mem_sdiff.mp (hA.1 ha)).2
          exact Finset.union_sdiff_cancel_right hdisj
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ I),
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz hIz
    have hcard : z.card = w := (Finset.mem_powersetCard.mp hz).2
    have hle := Finset.card_le_card hIz
    omega

/-- Helper identity: `n.descFactorial k * (n - k)! = n!` for `k ≤ n`. -/
theorem descFactorial_mul_factorial_sub {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    have hfact : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
      conv_lhs => rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
      rw [show n - (k + 1) + 1 = n - k by omega]
    calc (n - k) * n.descFactorial k * (n - (k + 1)).factorial
        = n.descFactorial k * ((n - k) * (n - (k + 1)).factorial) := by ring
      _ = n.descFactorial k * (n - k).factorial := by rw [← hfact]
      _ = n.factorial := ih (by omega)

/-- Natural-number falling-factorial counting identity:
`((slice m w).filter (I ⊆ ·)).card * (m)_i = C(m, w) * (w)_i` for `i = |I|` and `w ≤ m`. -/
theorem card_slice_filter_subset_mul_descFactorial {m w : ℕ} (hw : w ≤ m) (I : Finset (Fin m)) :
    ((slice m w).filter (fun z => I ⊆ z)).card * m.descFactorial I.card =
      Nat.choose m w * w.descFactorial I.card := by
  rw [card_slice_filter_subset]
  have hIm : I.card ≤ m := by
    calc I.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ I
      _ = m := Fintype.card_fin m
  split_ifs with hIw
  · have hpos : 0 < (w - I.card).factorial * (m - w).factorial * (m - I.card).factorial := by
      positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have h1 := Nat.choose_mul_factorial_mul_factorial (show w - I.card ≤ m - I.card by omega)
    rw [show m - I.card - (w - I.card) = m - w by omega] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial hw
    have h3 := descFactorial_mul_factorial_sub hIm
    have h4 := descFactorial_mul_factorial_sub hIw
    calc Nat.choose (m - I.card) (w - I.card) * m.descFactorial I.card *
            ((w - I.card).factorial * (m - w).factorial * (m - I.card).factorial)
        = (Nat.choose (m - I.card) (w - I.card) * (w - I.card).factorial * (m - w).factorial) *
            (m.descFactorial I.card * (m - I.card).factorial) := by ring
      _ = (m - I.card).factorial * m.factorial := by rw [h1, h3]
      _ = (m - I.card).factorial * (Nat.choose m w * w.factorial * (m - w).factorial) := by rw [h2]
      _ = (m - I.card).factorial *
            (Nat.choose m w * (w.descFactorial I.card * (w - I.card).factorial) * (m - w).factorial) := by
          rw [h4]
      _ = Nat.choose m w * w.descFactorial I.card *
            ((w - I.card).factorial * (m - w).factorial * (m - I.card).factorial) := by ring
  · have h0 : w.descFactorial I.card = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [h0]

/-- **Multilinear Monomial Slice-Average Falling-Factorial Identity (`92N` Loop 1):**
On the weight-`w` slice (`w ≤ m`), `μ_w(z_I) = (w)_{|I|} / (m)_{|I|}`. -/
theorem sliceAvg_monomial {m w : ℕ} (hw : w ≤ m) (I : Finset (Fin m)) :
    sliceAvg m w (monomial I) =
      (w.descFactorial I.card : ℝ) / (m.descFactorial I.card : ℝ) := by
  have hIm : I.card ≤ m := by
    calc I.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ I
      _ = m := Fintype.card_fin m
  have hsum : ∑ z ∈ slice m w, monomial I z =
      (((slice m w).filter (fun z => I ⊆ z)).card : ℝ) := by
    unfold monomial
    rw [Finset.sum_boole]
  unfold sliceAvg
  rw [hsum]
  have hch_pos : (0 : ℝ) < (Nat.choose m w : ℝ) := by exact_mod_cast Nat.choose_pos hw
  have hdesc_pos : (0 : ℝ) < (m.descFactorial I.card : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hIm
  rw [div_eq_div_iff hch_pos.ne' hdesc_pos.ne', mul_comm (w.descFactorial I.card : ℝ)]
  exact_mod_cast card_slice_filter_subset_mul_descFactorial hw I

/-- Negating the indeterminate multiplies the `k`-th coefficient by `(-1)^k`. -/
theorem coeff_comp_neg_X (P : Polynomial ℝ) (k : ℕ) :
    (P.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    have hneg1 : (-1 : Polynomial ℝ) ^ n = Polynomial.C ((-1 : ℝ) ^ n) := by simp
    rw [Polynomial.monomial_comp, neg_pow, ← Polynomial.C_mul_X_pow_eq_monomial, hneg1,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

/-- **Symmetrization Around Center `c` (`92N` Loop 1):**
For any polynomial `Q ∈ ℝ[X]`, `(Q(c + t) + Q(c - t)) / 2 = R(t²)` for a polynomial `R` with
`natDegree R ≤ natDegree Q / 2` and `R(0) = Q(c)`. -/
theorem exists_symmetrized_poly (Q : Polynomial ℝ) (c : ℝ) :
    ∃ R : Polynomial ℝ,
      R.natDegree ≤ Q.natDegree / 2 ∧
      R.eval 0 = Q.eval c ∧
      ∀ t : ℝ, R.eval (t ^ 2) = (Q.eval (c + t) + Q.eval (c - t)) / 2 := by
  let S : Polynomial ℝ :=
    (Q.comp (Polynomial.C c + Polynomial.X) + Q.comp (Polynomial.C c - Polynomial.X)) *
      Polynomial.C (1 / 2 : ℝ)
  have hS_even : S.comp (-Polynomial.X) = S := by
    dsimp [S]
    rw [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.C_comp,
      Polynomial.comp_assoc, Polynomial.comp_assoc]
    have h1 : (Polynomial.C c + Polynomial.X).comp (-Polynomial.X) =
        Polynomial.C c - Polynomial.X := by
      simp [sub_eq_add_neg]
    have h2 : (Polynomial.C c - Polynomial.X).comp (-Polynomial.X) =
        Polynomial.C c + Polynomial.X := by
      simp [sub_eq_add_neg]
    rw [h1, h2, add_comm]
  have hS_odd : ∀ k : ℕ, k % 2 = 1 → S.coeff k = 0 := by
    intro k hk
    have h := congrArg (fun P : Polynomial ℝ => P.coeff k) hS_even
    rw [coeff_comp_neg_X] at h
    have hneg : (-1 : ℝ) ^ k = -1 := (Nat.odd_iff.mpr hk).neg_one_pow
    rw [hneg] at h
    linarith
  have hS_deg : S.natDegree ≤ Q.natDegree := by
    have hdeg1 : (Polynomial.C c + Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    have hdeg2 : (Polynomial.C c - Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    have hc1 : (Q.comp (Polynomial.C c + Polynomial.X)).natDegree ≤ Q.natDegree := by
      refine Polynomial.natDegree_comp_le.trans ?_
      exact (Nat.mul_le_mul_left Q.natDegree hdeg1).trans (by simp)
    have hc2 : (Q.comp (Polynomial.C c - Polynomial.X)).natDegree ≤ Q.natDegree := by
      refine Polynomial.natDegree_comp_le.trans ?_
      exact (Nat.mul_le_mul_left Q.natDegree hdeg2).trans (by simp)
    dsimp [S]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, add_zero]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hc1 hc2)
  let R : Polynomial ℝ :=
    ∑ k ∈ Finset.range (Q.natDegree / 2 + 1),
      Polynomial.C (S.coeff (2 * k)) * Polynomial.X ^ k
  have hR_deg : R.natDegree ≤ Q.natDegree / 2 := by
    dsimp [R]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    have hkle : k ≤ Q.natDegree / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact (Polynomial.natDegree_X_pow_le k).trans hkle
  have hR_eval : ∀ t : ℝ, R.eval (t ^ 2) = (Q.eval (c + t) + Q.eval (c - t)) / 2 := by
    intro t
    have hSeval : S.eval t = (Q.eval (c + t) + Q.eval (c - t)) / 2 := by
      dsimp [S]
      simp [Polynomial.eval_comp, div_eq_mul_inv]
    rw [← hSeval]
    have hSsum : S.eval t = ∑ i ∈ Finset.range (2 * (Q.natDegree / 2 + 1)), S.coeff i * t ^ i :=
      Polynomial.eval_eq_sum_range' (p := S) (n := 2 * (Q.natDegree / 2 + 1))
        (lt_of_le_of_lt hS_deg (by omega)) t
    rw [hSsum]
    dsimp [R]
    rw [Polynomial.eval_finsetSum]
    -- Split `range (2 * N)` into even and odd indices
    have hsplit : ∀ N : ℕ,
        ∑ i ∈ Finset.range (2 * N), S.coeff i * t ^ i =
          ∑ k ∈ Finset.range N, S.coeff (2 * k) * (t ^ 2) ^ k := by
      intro N
      induction N with
      | zero => simp
      | succ n ihn =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ihn]
        have hodd_n : S.coeff (2 * n + 1) = 0 := hS_odd (2 * n + 1) (by omega)
        rw [hodd_n, zero_mul, add_zero, ← pow_mul]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  refine ⟨R, hR_deg, ?_, hR_eval⟩
  have h0 := hR_eval 0
  simpa using h0

/-- **Midpoint Polynomial Evaluation Theorem (`92N` Loop 1):**
For every univariate polynomial `Q ∈ ℝ[X]` of degree `≤ 2 s + 2`, the signed slice functional
applied to `Q(w)` equals `Q(m / 2)`. -/
theorem signedSliceExpect_poly_eq_midpoint {T s : ℕ} (hT_odd : Odd T) (hT : 4 ≤ T) (hs : 1 ≤ s)
    (Q : Polynomial ℝ) (hdeg : Q.natDegree ≤ 2 * s + 2) :
    ∑ x : NodeIdx s, lagrangeWeight T x *
        ((Q.eval (loSliceWeight T s x : ℝ) + Q.eval (hiSliceWeight T s x : ℝ)) / 2) =
      Q.eval (((2 * T * s + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨R, hR_deg, hR0, hReval⟩ := exists_symmetrized_poly Q (((2 * T * s + 1 : ℕ) : ℝ) / 2)
  have hR_deg' : R.natDegree ≤ s + 1 := by omega
  have hcongr :
      ∑ x : NodeIdx s, lagrangeWeight T x *
          ((Q.eval (loSliceWeight T s x : ℝ) + Q.eval (hiSliceWeight T s x : ℝ)) / 2) =
        ∑ x : NodeIdx s, lagrangeWeight T x * R.eval (nodeVal T x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [loSliceWeight_cast hT_odd hT hs x, hiSliceWeight_cast hT_odd x,
      nodeVal_eq_radius_sq_div_four]
    have hsq : ((nodeRadius T x : ℝ) / 2) ^ 2 = (nodeRadius T x : ℝ) ^ 2 / 4 := by ring
    rw [← hsq, hReval ((nodeRadius T x : ℝ) / 2)]
    ring
  rw [hcongr, sum_lagrangeWeight_eval_eq_eval_zero hT R hR_deg', hR0]

/-- Corollary: if `F`'s slice averages agree with a polynomial `Q` of degree `≤ 2 s + 2`, then
`D(F) = Q(m / 2)`. -/
theorem signedSliceExpect_eq_eval_midpoint_of_sliceAvg {T s : ℕ}
    (hT_odd : Odd T) (hT : 4 ≤ T) (hs : 1 ≤ s)
    (F : Finset (Fin (2 * T * s + 1)) → ℝ) (Q : Polynomial ℝ)
    (hdeg : Q.natDegree ≤ 2 * s + 2)
    (havg : ∀ w ≤ 2 * T * s + 1, sliceAvg (2 * T * s + 1) w F = Q.eval (w : ℝ)) :
    signedSliceExpect T s F = Q.eval (((2 * T * s + 1 : ℕ) : ℝ) / 2) := by
  unfold signedSliceExpect
  have heq :
      ∑ x : NodeIdx s, lagrangeWeight T x *
          ((sliceAvg (2 * T * s + 1) (loSliceWeight T s x) F +
            sliceAvg (2 * T * s + 1) (hiSliceWeight T s x) F) / 2) =
        ∑ x : NodeIdx s, lagrangeWeight T x *
          ((Q.eval (loSliceWeight T s x : ℝ) + Q.eval (hiSliceWeight T s x : ℝ)) / 2) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [havg _ (loSliceWeight_le x), havg _ (hiSliceWeight_le hT hs x)]
  rw [heq]
  exact signedSliceExpect_poly_eq_midpoint hT_odd hT hs Q hdeg

/-- Exact signed expectation of a multilinear monomial of degree `≤ 2 s + 2`. -/
theorem signedSliceExpect_monomial {T s : ℕ} (hT_odd : Odd T) (hT : 4 ≤ T) (hs : 1 ≤ s)
    (I : Finset (Fin (2 * T * s + 1))) (hI : I.card ≤ 2 * s + 2) :
    signedSliceExpect T s (monomial I) =
      (descPoly I.card).eval (((2 * T * s + 1 : ℕ) : ℝ) / 2) /
        ((2 * T * s + 1).descFactorial I.card : ℝ) := by
  let Q : Polynomial ℝ :=
    Polynomial.C (1 / ((2 * T * s + 1).descFactorial I.card : ℝ)) * descPoly I.card
  have hQdeg : Q.natDegree ≤ 2 * s + 2 := by
    dsimp [Q]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact (natDegree_descPoly_le I.card).trans hI
  have hQavg : ∀ w ≤ 2 * T * s + 1,
      sliceAvg (2 * T * s + 1) w (monomial I) = Q.eval (w : ℝ) := by
    intro w hw
    rw [sliceAvg_monomial hw I]
    dsimp [Q]
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_descPoly_nat]
    ring
  rw [signedSliceExpect_eq_eval_midpoint_of_sliceAvg hT_odd hT hs (monomial I) Q hQdeg hQavg]
  dsimp [Q]
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-! ### Johnson-Scheme Harmonic / Kernel Decomposition & Midpoint SOS Positivity -/

/-- The finite set of subsets of `Fin m` of exact cardinality `j`. -/
abbrev Level (m j : ℕ) : Type := {I : Finset (Fin m) // I.card = j}

/-- Evaluate a homogeneous degree-`j` multilinear form `c : Level m j → ℝ` at `z : Finset (Fin m)`. -/
def evalForm {m j : ℕ} (c : Level m j → ℝ) (z : Finset (Fin m)) : ℝ :=
  ∑ I : Level m j, c I * monomial I.1 z

theorem evalForm_add {m j : ℕ} (c₁ c₂ : Level m j → ℝ) (z : Finset (Fin m)) :
    evalForm (c₁ + c₂) z = evalForm c₁ z + evalForm c₂ z := by
  unfold evalForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp [add_mul]

theorem evalForm_sub {m j : ℕ} (c₁ c₂ : Level m j → ℝ) (z : Finset (Fin m)) :
    evalForm (c₁ - c₂) z = evalForm c₁ z - evalForm c₂ z := by
  unfold evalForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp [sub_mul]

theorem evalForm_smul {m j : ℕ} (a : ℝ) (c : Level m j → ℝ) (z : Finset (Fin m)) :
    evalForm (a • c) z = a * evalForm c z := by
  unfold evalForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp [mul_assoc]

theorem evalForm_zero {m j : ℕ} (z : Finset (Fin m)) :
    evalForm (0 : Level m j → ℝ) z = 0 := by
  simp [evalForm]

/-- The one-element extension-sum operator `Δ : V_{j+1} → V_j`:
`(downMap m j h) K = ∑_{J ⊇ K, |J| = j + 1} h J`. -/
def downMap (m j : ℕ) : (Level m (j + 1) → ℝ) →ₗ[ℝ] (Level m j → ℝ) where
  toFun h K := ∑ J : Level m (j + 1), if K.1 ⊆ J.1 then h J else 0
  map_add' h₁ h₂ := by
    ext K
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs <;> ring
  map_smul' a h := by
    ext K
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs <;> ring

/-- Transpose / adjoint `Δ* : V_j → V_{j+1}`:
`(upMap m j c) J = ∑_{K ⊆ J, |K| = j} c K`. -/
def upMap (m j : ℕ) : (Level m j → ℝ) →ₗ[ℝ] (Level m (j + 1) → ℝ) where
  toFun c J := ∑ K : Level m j, if K.1 ⊆ J.1 then c K else 0
  map_add' c₁ c₂ := by
    ext J
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    split_ifs <;> ring
  map_smul' a c := by
    ext J
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    split_ifs <;> ring

/-- Exact inner-product adjointness `⟨Δ h, c⟩ = ⟨h, Δ* c⟩`. -/
theorem downMap_upMap_adjoint (m j : ℕ) (h : Level m (j + 1) → ℝ) (c : Level m j → ℝ) :
    ∑ K : Level m j, downMap m j h K * c K = ∑ J : Level m (j + 1), h J * upMap m j c J := by
  simp only [downMap, upMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => ?_
  split_ifs <;> ring

/-- **Up-Map Weight-Multiplier Identity (`92N` Loop 1):**
Evaluating `Δ* c` on bits multiplies `evalForm c` by `(|z| - j)`. -/
theorem evalForm_upMap {m j : ℕ} (c : Level m j → ℝ) (z : Finset (Fin m)) :
    evalForm (upMap m j c) z = ((z.card : ℝ) - (j : ℝ)) * evalForm c z := by
  unfold evalForm
  simp only [upMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases hKz : K.1 ⊆ z
  · have hcount :
        ∑ J : Level m (j + 1), (if K.1 ⊆ J.1 then c K else 0) * monomial J.1 z =
          c K * ((z \ K.1).card : ℝ) := by
      have hrewrite :
          ∑ J : Level m (j + 1), (if K.1 ⊆ J.1 then c K else 0) * monomial J.1 z =
            c K * ∑ J : Level m (j + 1), if K.1 ⊆ J.1 ∧ J.1 ⊆ z then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        unfold monomial
        split_ifs <;> simp_all
      rw [hrewrite]
      congr 1
      rw [Finset.sum_boole]
      norm_cast
      refine Finset.card_bij
        (fun (J : Level m (j + 1)) (hJ : J ∈ Finset.univ.filter (fun J : Level m (j + 1) =>
            K.1 ⊆ J.1 ∧ J.1 ⊆ z)) =>
          -- Pick the unique element of `J \ K`
          Classical.choose (Finset.card_pos.mp (by
            have h1 := (Finset.mem_filter.mp hJ).2.1
            rw [Finset.card_sdiff_of_subset h1, J.2, K.2]; omega)))
        ?_ ?_ ?_
      · intro J hJ
        have h1 := (Finset.mem_filter.mp hJ).2
        have hmem := Classical.choose_spec (Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset h1.1, J.2, K.2]; omega))
        rw [Finset.mem_sdiff] at hmem ⊢
        exact ⟨h1.2 hmem.1, hmem.2⟩
      · intro J1 hJ1 J2 hJ2 heq
        have h1 := (Finset.mem_filter.mp hJ1).2
        have h2 := (Finset.mem_filter.mp hJ2).2
        have hm1 := Classical.choose_spec (Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset h1.1, J1.2, K.2]; omega))
        have hm2 := Classical.choose_spec (Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset h2.1, J2.2, K.2]; omega))
        set a1 := Classical.choose (Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset h1.1, J1.2, K.2]; omega))
        set a2 := Classical.choose (Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset h2.1, J2.2, K.2]; omega))
        have hJ1eq : J1.1 = insert a1 K.1 := by
          have hsub : insert a1 K.1 ⊆ J1.1 :=
            Finset.insert_subset (Finset.mem_sdiff.mp hm1).1 h1.1
          have hcard : (insert a1 K.1).card = J1.1.card := by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hm1).2, K.2, J1.2]
          exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
        have hJ2eq : J2.1 = insert a2 K.1 := by
          have hsub : insert a2 K.1 ⊆ J2.1 :=
            Finset.insert_subset (Finset.mem_sdiff.mp hm2).1 h2.1
          have hcard : (insert a2 K.1).card = J2.1.card := by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hm2).2, K.2, J2.2]
          exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
        exact Subtype.ext (by rw [hJ1eq, hJ2eq, heq])
      · intro a ha
        rw [Finset.mem_sdiff] at ha
        let J : Level m (j + 1) :=
          ⟨insert a K.1, by rw [Finset.card_insert_of_notMem ha.2, K.2]⟩
        have hJmem : J ∈ Finset.univ.filter (fun J : Level m (j + 1) => K.1 ⊆ J.1 ∧ J.1 ⊆ z) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, J]
          exact ⟨Finset.subset_insert a K.1, Finset.insert_subset ha.1 hKz⟩
        refine ⟨J, hJmem, ?_⟩
        have hm := Classical.choose_spec (Finset.card_pos.mp (by
          have h1 := (Finset.mem_filter.mp hJmem).2.1
          rw [Finset.card_sdiff_of_subset h1, J.2, K.2]; omega))
        rw [Finset.mem_sdiff] at hm
        have hin := Finset.mem_insert.mp hm.1
        rcases hin with heq | hK
        · exact heq
        · exact absurd hK hm.2
    rw [hcount, Finset.card_sdiff_of_subset hKz, K.2]
    have hjz : j ≤ z.card := K.2 ▸ Finset.card_le_card hKz
    rw [Nat.cast_sub hjz]
    simp [monomial, hKz, mul_comm]
  · have hzero :
        ∑ J : Level m (j + 1), (if K.1 ⊆ J.1 then c K else 0) * monomial J.1 z = 0 := by
      refine Finset.sum_eq_zero fun J _ => ?_
      unfold monomial
      split_ifs with h1 h2
      · exact absurd (h1.trans h2) hKz
      · ring
      · ring
      · ring
    rw [hzero]
    simp [monomial, hKz]

/-- Predicate that a degree-`j` coefficient vector `h : Level m j → ℝ` is harmonic (lies in
`ker(Δ_j)` for `j ≥ 1`, and unrestricted for `j = 0`). -/
def IsKernel {m : ℕ} : {j : ℕ} → (Level m j → ℝ) → Prop
  | 0, _ => True
  | j' + 1, h => downMap m j' h = 0

theorem isKernel_zero {m j : ℕ} : IsKernel (0 : Level m j → ℝ) := by
  cases j with
  | zero => trivial
  | succ j' => simp [IsKernel]

theorem isKernel_add {m j : ℕ} {h₁ h₂ : Level m j → ℝ} (H₁ : IsKernel h₁) (H₂ : IsKernel h₂) :
    IsKernel (h₁ + h₂) := by
  cases j with
  | zero => trivial
  | succ j' => simp [IsKernel] at H₁ H₂ ⊢; rw [H₁, H₂, add_zero]

theorem isKernel_sub {m j : ℕ} {h₁ h₂ : Level m j → ℝ} (H₁ : IsKernel h₁) (H₂ : IsKernel h₂) :
    IsKernel (h₁ - h₂) := by
  cases j with
  | zero => trivial
  | succ j' => simp [IsKernel] at H₁ H₂ ⊢; rw [H₁, H₂, sub_zero]

theorem isKernel_smul {m j : ℕ} (a : ℝ) {h : Level m j → ℝ} (H : IsKernel h) :
    IsKernel (a • h) := by
  cases j with
  | zero => trivial
  | succ j' =>
    show downMap m j' (a • h) = 0
    rw [LinearMap.map_smul, H, smul_zero]

/-- **Orthogonal Decomposition `V_{j+1} = ker(Δ_j) ⊕ im(Δ_j*)` (`92N` Loop 1):**
Every degree-`(j + 1)` form decomposes as a kernel form plus `upMap m j u`. -/
theorem level_decomp_kernel_up (m j : ℕ) (c : Level m (j + 1) → ℝ) :
    ∃ (h : Level m (j + 1) → ℝ) (u : Level m j → ℝ),
      IsKernel h ∧ c = h + upMap m j u := by
  let e := (EuclideanSpace.equiv (Level m (j + 1)) ℝ).symm.toLinearMap
  let U : Submodule ℝ (EuclideanSpace ℝ (Level m (j + 1))) :=
    LinearMap.range (e.comp (upMap m j))
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  obtain ⟨y, hyU, hvec, hhOrth, hsum⟩ := U.exists_add_mem_mem_orthogonal (e c)
  rcases hyU with ⟨u, hu⟩
  refine ⟨fun J => hvec.ofLp J, u, ?_, ?_⟩
  · -- Show `downMap m j h = 0` via orthogonality to `U` and adjointness
    show downMap m j (fun J => hvec.ofLp J) = 0
    ext K
    let δK : Level m j → ℝ := fun K' => if K' = K then 1 else 0
    have hmem : e (upMap m j δK) ∈ U := ⟨δK, rfl⟩
    have hinner : @inner ℝ _ _ (e (upMap m j δK)) hvec = 0 := hhOrth _ hmem
    have hinner_eq : @inner ℝ _ _ (e (upMap m j δK)) hvec =
        ∑ J : Level m (j + 1), hvec.ofLp J * upMap m j δK J := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, e]
    rw [hinner_eq, ← downMap_upMap_adjoint] at hinner
    have hK : ∑ K' : Level m j, downMap m j (fun J => hvec.ofLp J) K' * δK K' =
        downMap m j (fun J => hvec.ofLp J) K := by
      simp [δK]
    rw [hK] at hinner
    exact hinner
  · ext J
    have hJ := congrArg (fun v : EuclideanSpace ℝ (Level m (j + 1)) => v.ofLp J) hsum
    have hyJ := congrArg (fun v : EuclideanSpace ℝ (Level m (j + 1)) => v.ofLp J) hu
    dsimp [e] at hJ hyJ
    rw [← hyJ] at hJ
    simpa [Pi.add_apply, add_comm] using hJ

/-- Multilinear polynomial of degree `≤ d` given by coefficients `coeff : Finset (Fin m) → ℝ`. -/
def evalMultilinear {m : ℕ} (d : ℕ) (coeff : Finset (Fin m) → ℝ) (z : Finset (Fin m)) : ℝ :=
  ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ d), coeff I * monomial I z

/-- **Iterative Harmonic Decomposition (`92N` Loop 1):**
Every multilinear polynomial `p` of degree `≤ d` decomposes as
`p(z) = ∑_{j=0}^d ∑_{r=0}^{d-j} |z|^r * evalForm (H j r) z`
where every `H j r` is a harmonic kernel form of degree `j`. -/
theorem harmonic_decomposition {m : ℕ} (d : ℕ) (coeff : Finset (Fin m) → ℝ) :
    ∃ H : (j : Fin (d + 1)) → Fin (d + 1 - j.1) → (Level m j.1 → ℝ),
      (∀ j r, IsKernel (H j r)) ∧
      ∀ z : Finset (Fin m),
        evalMultilinear d coeff z =
          ∑ j : Fin (d + 1), ∑ r : Fin (d + 1 - j.1),
            (z.card : ℝ) ^ r.1 * evalForm (H j r) z := by
  induction d generalizing coeff with
  | zero =>
    refine ⟨fun j r I => coeff I.1, fun j r => ?_, fun z => ?_⟩
    · have hj0 : j.1 = 0 := by omega
      cases j with
      | mk jv hjl =>
        dsimp only at hj0 ⊢
        subst hj0
        trivial
    · rw [Fin.sum_univ_one]
      have h1 : (∑ r : Fin (0 + 1 - (0 : Fin 1).1),
          (z.card : ℝ) ^ r.1 * evalForm (fun I : Level m (0 : Fin 1).1 => coeff I.1) z) =
          evalForm (fun I : Level m 0 => coeff I.1) z := by
        let e1 : Fin 1 ≃ Fin (0 + 1 - (0 : Fin 1).1) := finCongr (by simp)
        rw [← e1.sum_comp, Fin.sum_univ_one]
        simp [e1]
      rw [h1]
      unfold evalMultilinear evalForm
      refine Finset.sum_bij (fun (I : Finset (Fin m))
          (hI : I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 0)) =>
          (⟨I, by simp only [Finset.mem_filter] at hI; omega⟩ : Level m 0))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun I _ => ⟨I.1, by simp [Finset.card_eq_zero.mp I.2], Subtype.ext rfl⟩)
        (fun _ _ => rfl)
  | succ d ih =>
    -- Split `|I| ≤ d + 1` into `|I| ≤ d` and `|I| = d + 1`
    let cTop : Level m (d + 1) → ℝ := fun I => coeff I.1
    obtain ⟨hTop, u, hhTop, hcTop⟩ := level_decomp_kernel_up m d cTop
    -- Apply IH to `coeff` (truncated to degree `≤ d`) and to `u` (homogeneous of degree `d`)
    obtain ⟨H1, hH1K, hH1eval⟩ := ih coeff
    let uExt : Finset (Fin m) → ℝ := fun I => if h : I.card = d then u ⟨I, h⟩ else 0
    obtain ⟨H2, hH2K, hH2eval⟩ := ih uExt
    have huExt_eval : ∀ z : Finset (Fin m), evalMultilinear d uExt z = evalForm u z := by
      intro z
      unfold evalMultilinear evalForm
      have hfilt :
          ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ d),
              uExt I * monomial I z =
            ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card = d),
              uExt I * monomial I z := by
        symm
        refine Finset.sum_subset (fun I hI => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢; omega) ?_
        intro I hIle hIne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIle hIne
        simp [uExt, hIne]
      rw [hfilt]
      refine Finset.sum_bij
        (fun I hI => (⟨I, (Finset.mem_filter.mp hI).2⟩ : Level m d))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun I _ => ⟨I.1, by simp [I.2], Subtype.ext rfl⟩)
        (fun I hI => by
          have hd := (Finset.mem_filter.mp hI).2
          simp [uExt, hd])
    -- Assemble combined harmonic coefficients for degree `d + 1`
    let H : (j : Fin (d + 2)) → Fin (d + 2 - j.1) → (Level m j.1 → ℝ) := fun j r =>
      if hj : j.1 < d + 1 then
        let j' : Fin (d + 1) := ⟨j.1, hj⟩
        (if hr : r.1 < d + 1 - j.1 then
            H1 j' ⟨r.1, hr⟩ - (d : ℝ) • H2 j' ⟨r.1, hr⟩
          else 0) +
        (if hr0 : 0 < r.1 then
            H2 j' ⟨r.1 - 1, by have hr2 := r.2; change r.1 - 1 < d + 1 - j.1; omega⟩
          else 0)
      else
        have hjeq : j.1 = d + 1 := by omega
        hjeq ▸ hTop
    refine ⟨H, ?_, ?_⟩
    · intro j r
      dsimp only [H]
      split_ifs with hj hr hr0 hr0'
      · exact isKernel_add (isKernel_sub (hH1K _ _) (isKernel_smul _ (hH2K _ _))) (hH2K _ _)
      · exact isKernel_add (isKernel_sub (hH1K _ _) (isKernel_smul _ (hH2K _ _))) isKernel_zero
      · exact isKernel_add isKernel_zero (hH2K _ _)
      · exact isKernel_add isKernel_zero isKernel_zero
      · have hjeq : j.1 = d + 1 := by omega
        cases j with
        | mk jv hjl =>
          dsimp only at hjeq ⊢
          subst hjeq
          exact hhTop
    · intro z
      -- Split `evalMultilinear (d + 1) coeff z = evalMultilinear d coeff z + evalForm cTop z`
      have hsplit_p : evalMultilinear (d + 1) coeff z =
          evalMultilinear d coeff z + evalForm cTop z := by
        unfold evalMultilinear
        have hdisj : Disjoint
            (Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ d))
            (Finset.univ.filter (fun I : Finset (Fin m) => I.card = d + 1)) := by
          rw [Finset.disjoint_filter]; intro I _ h1 h2; omega
        have hunion :
            Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ d + 1) =
              Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ d) ∪
              Finset.univ.filter (fun I : Finset (Fin m) => I.card = d + 1) := by
          ext I; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        unfold evalForm
        refine Finset.sum_bij
          (fun I hI => (⟨I, (Finset.mem_filter.mp hI).2⟩ : Level m (d + 1)))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun I _ => ⟨I.1, by simp [I.2], Subtype.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hsplit_p, hcTop, evalForm_add, evalForm_upMap, hH1eval z, ← huExt_eval z, hH2eval z]
      -- Expand the RHS sum over `j : Fin (d + 2)` into `j < d + 1` and `j = d + 1`
      conv_rhs => rw [Fin.sum_univ_castSucc]
      have hlast :
          ∑ r : Fin (d + 2 - (Fin.last (d + 1)).1),
              (z.card : ℝ) ^ r.1 * evalForm (H (Fin.last (d + 1)) r) z =
            evalForm hTop z := by
        let e1 : Fin 1 ≃ Fin (d + 2 - (Fin.last (d + 1)).1) := finCongr (by simp)
        rw [← e1.sum_comp, Fin.sum_univ_one]
        simp [e1, H]
      rw [hlast]
      -- Match the `j < d + 1` sum with `H1` + `(|z| - d) * H2`
      suffices hmain :
          ∑ j : Fin (d + 1), ∑ r : Fin (d + 2 - j.castSucc.1),
              (z.card : ℝ) ^ r.1 * evalForm (H j.castSucc r) z =
            (∑ j : Fin (d + 1), ∑ r : Fin (d + 1 - j.1),
                (z.card : ℝ) ^ r.1 * evalForm (H1 j r) z) +
              ((z.card : ℝ) - (d : ℝ)) *
                ∑ j : Fin (d + 1), ∑ r : Fin (d + 1 - j.1),
                  (z.card : ℝ) ^ r.1 * evalForm (H2 j r) z by
        linarith
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.castSucc.1 < d + 1 := j.2
      have hlen : d + 2 - j.castSucc.1 = (d + 1 - j.1) + 1 := by simp; omega
      -- Reindex `r : Fin (d + 2 - j.1)` cleanly
      have hsum_split :
          ∑ r : Fin (d + 2 - j.castSucc.1), (z.card : ℝ) ^ r.1 * evalForm (H j.castSucc r) z =
            (∑ r : Fin (d + 2 - j.castSucc.1),
              (z.card : ℝ) ^ r.1 *
                if hr : r.1 < d + 1 - j.1 then
                  evalForm (H1 j ⟨r.1, hr⟩) z - (d : ℝ) * evalForm (H2 j ⟨r.1, hr⟩) z
                else 0) +
            (∑ r : Fin (d + 2 - j.castSucc.1),
              (z.card : ℝ) ^ r.1 *
                if hr0 : 0 < r.1 then
                  evalForm (H2 j ⟨r.1 - 1, by have := r.2; simp at this; omega⟩) z
                else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hHval : H j.castSucc r =
            (if hr : r.1 < d + 1 - j.1 then
                H1 j ⟨r.1, hr⟩ - (d : ℝ) • H2 j ⟨r.1, hr⟩
              else 0) +
            (if hr0 : 0 < r.1 then
                H2 j ⟨r.1 - 1, by have := r.2; simp at this; omega⟩
              else 0) := by
          dsimp only [H]
          rw [dite_eq_left hj]
          rfl
        rw [hHval, evalForm_add, mul_add]
        congr 1
        · split_ifs with hr
          · rw [evalForm_sub, evalForm_smul]
          · rw [evalForm_zero]
        · split_ifs with hr0
          · rfl
          · rw [evalForm_zero]
      rw [hsum_split]
      -- Simplify the first sum (drops the last term `r = d + 1 - j`)
      have hpart1 :
          ∑ r : Fin (d + 2 - j.castSucc.1),
              (z.card : ℝ) ^ r.1 *
                (if hr : r.1 < d + 1 - j.1 then
                  evalForm (H1 j ⟨r.1, hr⟩) z - (d : ℝ) * evalForm (H2 j ⟨r.1, hr⟩) z
                else 0) =
            ∑ r : Fin (d + 1 - j.1),
              (z.card : ℝ) ^ r.1 * (evalForm (H1 j r) z - (d : ℝ) * evalForm (H2 j r) z) := by
        let e : Fin ((d + 1 - j.1) + 1) ≃ Fin (d + 2 - j.castSucc.1) := finCongr hlen.symm
        rw [← e.sum_comp, Fin.sum_univ_castSucc]
        simp [e]
      -- Simplify the second sum (drops the `r = 0` term and shifts `r = r' + 1`)
      have hpart2 :
          ∑ r : Fin (d + 2 - j.castSucc.1),
              (z.card : ℝ) ^ r.1 *
                (if hr0 : 0 < r.1 then
                  evalForm (H2 j ⟨r.1 - 1, by have := r.2; simp at this; omega⟩) z
                else 0) =
            (z.card : ℝ) * ∑ r : Fin (d + 1 - j.1),
              (z.card : ℝ) ^ r.1 * evalForm (H2 j r) z := by
        let e : Fin ((d + 1 - j.1) + 1) ≃ Fin (d + 2 - j.castSucc.1) := finCongr hlen.symm
        rw [← e.sum_comp, Fin.sum_univ_succ]
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero, lt_self_iff_false,
          ↓reduceDIte, mul_zero, zero_add, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_succ']
        ring
      rw [hpart1, hpart2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring

/-- **Kernel Superset Vanishing (`92N` Loop 1):**
If `h : Level m j → ℝ` is a kernel form (`IsKernel h`), then for EVERY subset `L` with
`|L| < j`, the sum of `h J` over all `J ∈ Level m j` containing `L` is `0`. -/
theorem kernel_sum_supersets_eq_zero {m j : ℕ} {h : Level m j → ℝ} (hh : IsKernel h)
    (L : Finset (Fin m)) (hL : L.card < j) :
    ∑ J : Level m j, (if L ⊆ J.1 then h J else 0) = 0 := by
  cases j with
  | zero => omega
  | succ j' =>
    -- Reverse induction on `k = j' - L.card`
    suffices hgen : ∀ k : ℕ, ∀ L : Finset (Fin m), L.card + k = j' →
        ∑ J : Level m (j' + 1), (if L ⊆ J.1 then h J else 0) = 0 by
      exact hgen (j' - L.card) L (by omega)
    intro k
    induction k with
    | zero =>
      intro L hLk
      have hcard : L.card = j' := by omega
      have hdown : downMap m j' h ⟨L, hcard⟩ = 0 := by
        change downMap m j' h = 0 at hh
        rw [hh]; rfl
      simpa [downMap] using hdown
    | succ k ih =>
      intro L hLk
      -- Double-count `(a, J)` with `a ∈ J \ L`
      have hstep :
          ((k + 2 : ℕ) : ℝ) * ∑ J : Level m (j' + 1), (if L ⊆ J.1 then h J else 0) =
            ∑ a ∈ Finset.univ \ L,
              ∑ J : Level m (j' + 1), (if insert a L ⊆ J.1 then h J else 0) := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        by_cases hLJ : L ⊆ J.1
        · rw [ite_eq_left hLJ]
          have hinner :
              ∑ a ∈ Finset.univ \ L, (if insert a L ⊆ J.1 then h J else 0) =
                ((J.1 \ L).card : ℝ) * h J := by
            have hcond : ∀ a ∈ Finset.univ \ L,
                (if insert a L ⊆ J.1 then h J else 0) =
                  (if a ∈ J.1 then (1 : ℝ) else 0) * h J := by
              intro a _
              by_cases h1 : insert a L ⊆ J.1 <;> by_cases h2 : a ∈ J.1
              · simp [h1, h2]
              · exact absurd (h1 (Finset.mem_insert_self a L)) h2
              · exact absurd (Finset.insert_subset h2 hLJ) h1
              · simp [h1, h2]
            rw [Finset.sum_congr rfl hcond, ← Finset.sum_mul, Finset.sum_boole]
            congr 1
            norm_cast
            have hfilt : (Finset.univ \ L).filter (fun a => a ∈ J.1) = J.1 \ L := by
              ext a; simp [and_comm]
            rw [hfilt]
          rw [hinner, Finset.card_sdiff_of_subset hLJ, J.2]
          congr 1
          exact_mod_cast (show j' + 1 - L.card = k + 2 by omega).symm
        · rw [ite_eq_right hLJ, mul_zero]
          symm
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [ite_eq_right]
          intro hsub
          exact hLJ ((Finset.subset_insert a L).trans hsub)
      have hrhs :
          ∑ a ∈ Finset.univ \ L,
              ∑ J : Level m (j' + 1), (if insert a L ⊆ J.1 then h J else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hnotmem : a ∉ L := (Finset.mem_sdiff.mp ha).2
        exact ih (insert a L) (by rw [Finset.card_insert_of_notMem hnotmem]; omega)
      rw [hrhs] at hstep
      have hpos : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hstep).resolve_left hpos

/-- **Binomial Inversion Identity:**
`∑_{i=0}^k C(k, i) * (∑_{r=0}^i (-1)^{i-r} C(i, r) F(r)) = F(k)` for every `F : ℕ → ℝ`. -/
theorem binomial_inversion (F : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) *
          (∑ r ∈ Finset.range (i + 1), (-1 : ℝ) ^ (i - r) * (Nat.choose i r : ℝ) * F r) =
      F k := by
  -- Swap sums: `0 ≤ r ≤ i ≤ k`
  have hrewrite :
      ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) *
            (∑ r ∈ Finset.range (i + 1), (-1 : ℝ) ^ (i - r) * (Nat.choose i r : ℝ) * F r) =
        ∑ r ∈ Finset.range (k + 1),
          F r * ((Nat.choose k r : ℝ) *
            ∑ t ∈ Finset.range (k - r + 1), (-1 : ℝ) ^ t * (Nat.choose (k - r) t : ℝ)) := by
    have hpad :
        ∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) *
              (∑ r ∈ Finset.range (i + 1), (-1 : ℝ) ^ (i - r) * (Nat.choose i r : ℝ) * F r) =
          ∑ i ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k + 1),
            if r ≤ i then
              (Nat.choose k i : ℝ) * ((-1 : ℝ) ^ (i - r) * (Nat.choose i r : ℝ) * F r)
            else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (k + 1)).filter (fun r => r ≤ i) = Finset.range (i + 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    rw [hpad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.mul_sum, Finset.mul_sum]
    have hfilt :
        ∑ i ∈ Finset.range (k + 1),
            (if r ≤ i then
              (Nat.choose k i : ℝ) * ((-1 : ℝ) ^ (i - r) * (Nat.choose i r : ℝ) * F r)
            else 0) =
          ∑ i ∈ (Finset.range (k + 1)).filter (fun i => r ≤ i),
            (Nat.choose k i : ℝ) * ((-1 : ℝ) ^ (i - r) * (Nat.choose i r : ℝ) * F r) := by
      rw [Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_bij (fun i _ => i - r) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 h
      simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2; omega
    · intro t ht
      simp only [Finset.mem_range] at ht
      refine ⟨t + r, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have hbin : Nat.choose k i * Nat.choose i r = Nat.choose k r * Nat.choose (k - r) (i - r) :=
        Nat.choose_mul (by omega)
      have hbinR : (Nat.choose k i : ℝ) * (Nat.choose i r : ℝ) =
          (Nat.choose k r : ℝ) * (Nat.choose (k - r) (i - r) : ℝ) := by
        exact_mod_cast hbin
      calc (Nat.choose k i : ℝ) * ((-1 : ℝ) ^ (i - r) * (Nat.choose i r : ℝ) * F r)
          = ((Nat.choose k i : ℝ) * (Nat.choose i r : ℝ)) * (-1 : ℝ) ^ (i - r) * F r := by ring
        _ = ((Nat.choose k r : ℝ) * (Nat.choose (k - r) (i - r) : ℝ)) *
              (-1 : ℝ) ^ (i - r) * F r := by rw [hbinR]
        _ = F r * ((Nat.choose k r : ℝ) * ((-1 : ℝ) ^ (i - r) * (Nat.choose (k - r) (i - r) : ℝ))) := by
            ring
  rw [hrewrite]
  have halt : ∀ n : ℕ,
      ∑ t ∈ Finset.range (n + 1), (-1 : ℝ) ^ t * (Nat.choose n t : ℝ) =
        if n = 0 then 1 else 0 := by
    intro n
    cases n with
    | zero => simp
    | succ n' =>
      rw [ite_eq_right (Nat.succ_ne_zero n')]
      have hpow : ((-1 : ℝ) + 1) ^ (n' + 1) = 0 := by simp
      rw [add_pow] at hpow
      simpa using hpow
  have hcollapse :
      ∑ r ∈ Finset.range (k + 1),
          F r * ((Nat.choose k r : ℝ) *
            ∑ t ∈ Finset.range (k - r + 1), (-1 : ℝ) ^ t * (Nat.choose (k - r) t : ℝ)) =
        ∑ r ∈ Finset.range (k + 1), if r = k then F r else 0 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [halt (k - r)]
    split_ifs with h1 h2
    · subst h2; simp
    · omega
    · omega
    · ring
  rw [hcollapse]
  simp

/-- The universal slice-pairing coefficient of degree-`j` kernel forms on slice `w`:
`a_j(w) = ∑_{r=0}^j (-1)^{j - r} C(j, r) (w)_{2j - r} / (m)_{2j - r}`. -/
noncomputable def universalCoeff (m j w : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (j + 1),
    (-1 : ℝ) ^ (j - r) * (Nat.choose j r : ℝ) *
      ((w.descFactorial (2 * j - r) : ℝ) / (m.descFactorial (2 * j - r) : ℝ))

/-- **Kernel–Monomial Slice Orthogonality & Universal Multiple (`92N` Loop 1):**
For any kernel form `h : Level m j → ℝ` (`IsKernel h`), any monomial `I`, and any `w ≤ m`:
- if `|I| < j`, `μ_w((evalForm h) * z_I) = 0`;
- if `|I| = j` (`I : Level m j`), `μ_w((evalForm h) * z_I) = universalCoeff m j w * h I`. -/
theorem sliceAvg_evalForm_mul_monomial_lt {m j w : ℕ} (hw : w ≤ m)
    {h : Level m j → ℝ} (hh : IsKernel h) (I : Finset (Fin m)) (hI : I.card < j) :
    sliceAvg m w (fun z => evalForm h z * monomial I z) = 0 := by
  have hexpand :
      sliceAvg m w (fun z => evalForm h z * monomial I z) =
        ∑ J : Level m j, h J *
          ((w.descFactorial (I.card + j - (I ∩ J.1).card) : ℝ) /
            (m.descFactorial (I.card + j - (I ∩ J.1).card) : ℝ)) := by
    have hfn : (fun z => evalForm h z * monomial I z) =
        fun z => ∑ J : Level m j, h J * monomial (I ∪ J.1) z := by
      ext z
      unfold evalForm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_assoc, monomial_mul, Finset.union_comm]
    rw [hfn, sliceAvg_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [sliceAvg_smul, sliceAvg_monomial hw]
    have hcard : (I ∪ J.1).card = I.card + j - (I ∩ J.1).card := by
      have hu := Finset.card_union_add_card_inter I J.1
      rw [J.2] at hu; omega
    rw [hcard]
  rw [hexpand]
  let F : ℕ → ℝ := fun k =>
    (w.descFactorial (I.card + j - k) : ℝ) / (m.descFactorial (I.card + j - k) : ℝ)
  let a : ℕ → ℝ := fun i =>
    ∑ r ∈ Finset.range (i + 1), (-1 : ℝ) ^ (i - r) * (Nat.choose i r : ℝ) * F r
  have hF_expand : ∀ J : Level m j,
      F (I ∩ J.1).card = ∑ i ∈ Finset.range (I.card + 1), (Nat.choose (I ∩ J.1).card i : ℝ) * a i := by
    intro J
    have hle : (I ∩ J.1).card ≤ I.card := Finset.card_le_card Finset.inter_subset_left
    rw [← binomial_inversion F (I ∩ J.1).card]
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i _ hi
    have hgt : (I ∩ J.1).card < i := by simp only [Finset.mem_range] at hi; omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp
  calc ∑ J : Level m j, h J * F (I ∩ J.1).card
      = ∑ J : Level m j, h J *
          ∑ i ∈ Finset.range (I.card + 1), (Nat.choose (I ∩ J.1).card i : ℝ) * a i := by
        refine Finset.sum_congr rfl fun J _ => by rw [hF_expand J]
    _ = ∑ i ∈ Finset.range (I.card + 1), a i *
          ∑ J : Level m j, h J * (Nat.choose (I ∩ J.1).card i : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ => by ring
    _ = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : i < j := by
          have := Finset.mem_range.mp hi; omega
        suffices hzero : ∑ J : Level m j, h J * (Nat.choose (I ∩ J.1).card i : ℝ) = 0 by
          rw [hzero, mul_zero]
        have hchoose_eq : ∀ J : Level m j,
            (Nat.choose (I ∩ J.1).card i : ℝ) =
              ∑ L ∈ Finset.powersetCard i I, if L ⊆ J.1 then (1 : ℝ) else 0 := by
          intro J
          rw [Finset.sum_boole]
          norm_cast
          have hfilt : (Finset.powersetCard i I).filter (fun L => L ⊆ J.1) =
              Finset.powersetCard i (I ∩ J.1) := by
            ext L
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
            tauto
          rw [hfilt, Finset.card_powersetCard]
        simp_rw [hchoose_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun L hL => ?_
        have hLcard : L.card = i := (Finset.mem_powersetCard.mp hL).2
        have hsum_eq :
            ∑ J : Level m j, h J * (if L ⊆ J.1 then (1 : ℝ) else 0) =
              ∑ J : Level m j, if L ⊆ J.1 then h J else 0 := by
          refine Finset.sum_congr rfl fun J _ => ?_
          split_ifs <;> ring
        rw [hsum_eq]
        exact kernel_sum_supersets_eq_zero hh L (by omega)

theorem sliceAvg_evalForm_mul_monomial_eq {m j w : ℕ} (hw : w ≤ m)
    {h : Level m j → ℝ} (hh : IsKernel h) (I : Level m j) :
    sliceAvg m w (fun z => evalForm h z * monomial I.1 z) = universalCoeff m j w * h I := by
  have hexpand :
      sliceAvg m w (fun z => evalForm h z * monomial I.1 z) =
        ∑ J : Level m j, h J *
          ((w.descFactorial (2 * j - (I.1 ∩ J.1).card) : ℝ) /
            (m.descFactorial (2 * j - (I.1 ∩ J.1).card) : ℝ)) := by
    have hfn : (fun z => evalForm h z * monomial I.1 z) =
        fun z => ∑ J : Level m j, h J * monomial (I.1 ∪ J.1) z := by
      ext z
      unfold evalForm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_assoc, monomial_mul, Finset.union_comm]
    rw [hfn, sliceAvg_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [sliceAvg_smul, sliceAvg_monomial hw]
    have hcard : (I.1 ∪ J.1).card = 2 * j - (I.1 ∩ J.1).card := by
      have hu := Finset.card_union_add_card_inter I.1 J.1
      rw [I.2, J.2] at hu; omega
    rw [hcard]
  rw [hexpand]
  let F : ℕ → ℝ := fun k =>
    (w.descFactorial (2 * j - k) : ℝ) / (m.descFactorial (2 * j - k) : ℝ)
  let a : ℕ → ℝ := fun i =>
    ∑ r ∈ Finset.range (i + 1), (-1 : ℝ) ^ (i - r) * (Nat.choose i r : ℝ) * F r
  have ha_j : a j = universalCoeff m j w := rfl
  have hF_expand : ∀ J : Level m j,
      F (I.1 ∩ J.1).card = ∑ i ∈ Finset.range (j + 1), (Nat.choose (I.1 ∩ J.1).card i : ℝ) * a i := by
    intro J
    have hle : (I.1 ∩ J.1).card ≤ j :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq I.2
    rw [← binomial_inversion F (I.1 ∩ J.1).card]
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i _ hi
    have hgt : (I.1 ∩ J.1).card < i := by simp only [Finset.mem_range] at hi; omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp
  calc ∑ J : Level m j, h J * F (I.1 ∩ J.1).card
      = ∑ i ∈ Finset.range (j + 1), a i *
          ∑ J : Level m j, h J * (Nat.choose (I.1 ∩ J.1).card i : ℝ) := by
        trans (∑ J : Level m j, h J *
          ∑ i ∈ Finset.range (j + 1), (Nat.choose (I.1 ∩ J.1).card i : ℝ) * a i)
        · refine Finset.sum_congr rfl fun J _ => by rw [hF_expand J]
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ => by ring
    _ = a j * ∑ J : Level m j, h J * (Nat.choose (I.1 ∩ J.1).card j : ℝ) := by
        rw [Finset.sum_range_succ, add_eq_right]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : i < j := Finset.mem_range.mp hi
        suffices hzero : ∑ J : Level m j, h J * (Nat.choose (I.1 ∩ J.1).card i : ℝ) = 0 by
          rw [hzero, mul_zero]
        have hchoose_eq : ∀ J : Level m j,
            (Nat.choose (I.1 ∩ J.1).card i : ℝ) =
              ∑ L ∈ Finset.powersetCard i I.1, if L ⊆ J.1 then (1 : ℝ) else 0 := by
          intro J
          rw [Finset.sum_boole]
          norm_cast
          have hfilt : (Finset.powersetCard i I.1).filter (fun L => L ⊆ J.1) =
              Finset.powersetCard i (I.1 ∩ J.1) := by
            ext L
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
            tauto
          rw [hfilt, Finset.card_powersetCard]
        simp_rw [hchoose_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun L hL => ?_
        have hLcard : L.card = i := (Finset.mem_powersetCard.mp hL).2
        have hsum_eq :
            ∑ J : Level m j, h J * (if L ⊆ J.1 then (1 : ℝ) else 0) =
              ∑ J : Level m j, if L ⊆ J.1 then h J else 0 := by
          refine Finset.sum_congr rfl fun J _ => ?_
          split_ifs <;> ring
        rw [hsum_eq]
        exact kernel_sum_supersets_eq_zero hh L (by omega)
    _ = universalCoeff m j w * h I := by
        rw [ha_j]
        congr 1
        have hdelta : ∀ J : Level m j,
            h J * (Nat.choose (I.1 ∩ J.1).card j : ℝ) = if J = I then h I else 0 := by
          intro J
          by_cases hJI : J = I
          · subst hJI; simp [J.2]
          · rw [ite_eq_right hJI]
            have hlt : (I.1 ∩ J.1).card < j := by
              have hle : (I.1 ∩ J.1).card ≤ j :=
                (Finset.card_le_card Finset.inter_subset_left).trans_eq I.2
              refine lt_of_le_of_ne hle ?_
              intro heq
              have h1 : I.1 ∩ J.1 = I.1 :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heq, I.2])
              have hsub : I.1 ⊆ J.1 := by rw [← h1]; exact Finset.inter_subset_right
              have heqIJ : I.1 = J.1 :=
                Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2])
              exact hJI (Subtype.ext heqIJ.symm)
            rw [Nat.choose_eq_zero_of_lt hlt]; simp
        simp_rw [hdelta]
        simp

/-- **Kernel–Kernel Slice Inner Product Identity (`92N` Loop 1):**
- Distinct degrees `j ≠ j'` are orthogonal on every slice `w ≤ m`;
- Equal degree `j` pairs via `universalCoeff m j w * ∑_I h₁ I * h₂ I`. -/
theorem sliceAvg_evalForm_mul_evalForm_ne {m j j' w : ℕ} (hw : w ≤ m) (hne : j ≠ j')
    {h₁ : Level m j → ℝ} {h₂ : Level m j' → ℝ} (hh₁ : IsKernel h₁) (hh₂ : IsKernel h₂) :
    sliceAvg m w (fun z => evalForm h₁ z * evalForm h₂ z) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hfn : (fun z => evalForm h₁ z * evalForm h₂ z) =
        fun z => ∑ I : Level m j, h₁ I * (evalForm h₂ z * monomial I.1 z) := by
      ext z; unfold evalForm; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => by ring
    rw [hfn, sliceAvg_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [sliceAvg_smul, sliceAvg_evalForm_mul_monomial_lt hw hh₂ I.1 (I.2.symm ▸ hlt), mul_zero]
  · have hfn : (fun z => evalForm h₁ z * evalForm h₂ z) =
        fun z => ∑ I : Level m j', h₂ I * (evalForm h₁ z * monomial I.1 z) := by
      ext z; unfold evalForm; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => by ring
    rw [hfn, sliceAvg_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [sliceAvg_smul, sliceAvg_evalForm_mul_monomial_lt hw hh₁ I.1 (I.2.symm ▸ hgt), mul_zero]

theorem sliceAvg_evalForm_mul_evalForm_eq {m j w : ℕ} (hw : w ≤ m)
    {h₁ h₂ : Level m j → ℝ} (hh₁ : IsKernel h₁) :
    sliceAvg m w (fun z => evalForm h₁ z * evalForm h₂ z) =
      universalCoeff m j w * ∑ I : Level m j, h₁ I * h₂ I := by
  have hfn : (fun z => evalForm h₁ z * evalForm h₂ z) =
      fun z => ∑ I : Level m j, h₂ I * (evalForm h₁ z * monomial I.1 z) := by
    ext z; unfold evalForm; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => by ring
  rw [hfn, sliceAvg_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [sliceAvg_smul, sliceAvg_evalForm_mul_monomial_eq hw hh₁ I]
  ring

/-! ### Explicit Kernel Witness `∏_{t=0}^{j-1} (z_t - z_{t+j})` & Exact Universal Multiple -/

/-- Exact evaluation of `universalCoeff m j w = (w)_j (m - w)_j / (m)_{2j}` for `2 j ≤ m`
and `w ≤ m`, proved via the explicit kernel witness `∏_{t=0}^{j-1} (z_t - z_{t+j})` (`92N` Loop 1). -/
theorem universalCoeff_eq_falling_prod {m j w : ℕ} (h2j : 2 * j ≤ m) (hw : w ≤ m) :
    universalCoeff m j w =
      ((w.descFactorial j : ℝ) * ((m - w).descFactorial j : ℝ)) /
        (m.descFactorial (2 * j) : ℝ) := by
  -- Construct the explicit kernel form `h* = ∏_{t=0}^{j-1} (z_t - z_{t+j})`
  let pairA : Fin j → Fin m := fun t => ⟨t.1, by omega⟩
  let pairB : Fin j → Fin m := fun t => ⟨t.1 + j, by omega⟩
  let pickElem : (Fin j → Bool) → Fin j → Fin m := fun σ t => if σ t then pairB t else pairA t
  have hpickElem_inj : ∀ σ : Fin j → Bool, Function.Injective (pickElem σ) := by
    intro σ t1 t2 h
    have hval := congrArg Fin.val h
    dsimp [pickElem, pairA, pairB] at hval
    cases h1 : σ t1 <;> cases h2 : σ t2 <;> simp [h1, h2] at hval
    · exact Fin.ext hval
    · omega
    · omega
    · exact Fin.ext (by omega)
  let pickSet : (Fin j → Bool) → Finset (Fin m) := fun σ => Finset.univ.image (pickElem σ)
  have hpickSet_card : ∀ σ : Fin j → Bool, (pickSet σ).card = j := by
    intro σ
    dsimp [pickSet]
    rw [Finset.card_image_of_injective _ (hpickElem_inj σ), Finset.card_univ, Fintype.card_fin]
  have hpickSet_inj : Function.Injective pickSet := by
    intro σ₁ σ₂ h
    funext t
    have hmem : pickElem σ₁ t ∈ pickSet σ₂ := by
      rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
    rcases Finset.mem_image.mp hmem with ⟨t', _, ht'⟩
    have hval := congrArg Fin.val ht'
    dsimp [pickElem, pairA, pairB] at hval
    cases h1 : σ₁ t <;> cases h2 : σ₂ t' <;> simp [h1, h2] at hval
    · have ht : t' = t := Fin.ext hval
      subst ht; exact h2.symm
    · omega
    · omega
    · have ht : t' = t := Fin.ext (by omega)
      subst ht; exact h2.symm
  let sgn : (Fin j → Bool) → ℝ := fun σ => ∏ t : Fin j, if σ t then (-1 : ℝ) else 1
  let hStar : Level m j → ℝ := fun J =>
    ∑ σ : Fin j → Bool, if pickSet σ = J.1 then sgn σ else 0
  -- 1. Show `hStar` is a kernel form (`IsKernel hStar`)
  have hhStar : IsKernel hStar := by
    cases j with
    | zero => trivial
    | succ j' =>
      show downMap m j' hStar = 0
      ext K
      simp only [downMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      -- Swap sums over `J` and `σ`
      have hswap :
          ∑ J : Level m (j' + 1), (if K.1 ⊆ J.1 then hStar J else 0) =
            ∑ σ : Fin (j' + 1) → Bool, if K.1 ⊆ pickSet σ then sgn σ else 0 := by
        have h1 :
            ∑ J : Level m (j' + 1), (if K.1 ⊆ J.1 then hStar J else 0) =
              ∑ J : Level m (j' + 1), ∑ σ : Fin (j' + 1) → Bool,
                if K.1 ⊆ J.1 ∧ pickSet σ = J.1 then sgn σ else 0 := by
          refine Finset.sum_congr rfl fun J _ => ?_
          dsimp only [hStar]
          by_cases hKJ : K.1 ⊆ J.1
          · simp [hKJ]
          · simp [hKJ]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        let Jσ : Level m (j' + 1) := ⟨pickSet σ, hpickSet_card σ⟩
        rw [Finset.sum_eq_single Jσ]
        · simp [Jσ]
        · intro J _ hne
          rw [ite_eq_right]
          intro hcond
          exact hne (Subtype.ext hcond.2.symm)
        · intro h; exact absurd (Finset.mem_univ Jσ) h
      rw [hswap]
      -- If no `σ` satisfies `K.1 ⊆ pickSet σ`, the sum is trivially 0.
      -- Otherwise, there is a unique index `t₀` missed by `K.1`, and flipping `σ t₀` negates `sgn`.
      by_cases hex : ∃ σ : Fin (j' + 1) → Bool, K.1 ⊆ pickSet σ
      · -- Every `t` either has `pairA t ∈ K` or `pairB t ∈ K` or neither; since `|K| = j'`,
        -- there exists a `t₀` with `pairA t₀ ∉ K` and `pairB t₀ ∉ K`!
        obtain ⟨σ₀, hσ₀⟩ := hex
        have hdiff_pos : 0 < (pickSet σ₀ \ K.1).card := by
          rw [Finset.card_sdiff_of_subset hσ₀, hpickSet_card σ₀, K.2]; omega
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hdiff_pos
        rw [Finset.mem_sdiff] at hx₀
        rcases Finset.mem_image.mp hx₀.1 with ⟨t₀, _, rfl⟩
        -- For every `σ` with `K.1 ⊆ pickSet σ`, neither `pairA t₀` nor `pairB t₀` is in `K.1`!
        have hnotA : pairA t₀ ∉ K.1 := by
          intro hmem
          have hmem' : pairA t₀ ∈ pickSet σ₀ := hσ₀ hmem
          rcases Finset.mem_image.mp hmem' with ⟨t', _, ht'⟩
          have hval := congrArg Fin.val ht'
          dsimp [pickElem, pairA, pairB] at hval
          cases hb : σ₀ t' <;> simp [hb] at hval
          · have ht : t' = t₀ := Fin.ext hval
            subst ht
            have hA : pickElem σ₀ t' = pairA t' := by simp [pickElem, hb]
            exact hx₀.2 (hA ▸ hmem)
          · omega
        have hnotB : pairB t₀ ∉ K.1 := by
          intro hmem
          have hmem' : pairB t₀ ∈ pickSet σ₀ := hσ₀ hmem
          rcases Finset.mem_image.mp hmem' with ⟨t', _, ht'⟩
          have hval := congrArg Fin.val ht'
          dsimp [pickElem, pairA, pairB] at hval
          cases hb : σ₀ t' <;> simp [hb] at hval
          · omega
          · have ht : t' = t₀ := Fin.ext (by omega)
            subst ht
            have hB : pickElem σ₀ t' = pairB t' := by simp [pickElem, hb]
            exact hx₀.2 (hB ▸ hmem)
        -- Define the sign-flipping involution `flip σ := Function.update σ t₀ !(σ t₀)`
        let flip : (Fin (j' + 1) → Bool) → (Fin (j' + 1) → Bool) :=
          fun σ => Function.update σ t₀ (!(σ t₀))
        have hflip_invol : Function.Involutive flip := by
          intro σ; funext t
          by_cases ht : t = t₀
          · subst ht; simp [flip]
          · simp [flip, ht]
        have hflip_pres : ∀ σ, K.1 ⊆ pickSet σ ↔ K.1 ⊆ pickSet (flip σ) := by
          have himp : ∀ σ, K.1 ⊆ pickSet σ → K.1 ⊆ pickSet (flip σ) := by
            intro σ hsub a ha
            rcases Finset.mem_image.mp (hsub ha) with ⟨t, _, rfl⟩
            have hne : t ≠ t₀ := by
              intro ht; subst ht
              dsimp [pickElem] at ha
              cases hst : σ t <;> simp [hst] at ha
              · exact hnotA ha
              · exact hnotB ha
            have hpt : pickElem (flip σ) t = pickElem σ t := by simp [pickElem, flip, hne]
            rw [← hpt]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
          intro σ
          exact ⟨himp σ, fun h => hflip_invol σ ▸ himp (flip σ) h⟩
        have hflip_sgn : ∀ σ, sgn (flip σ) = -sgn σ := by
          intro σ
          dsimp only [sgn]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
          have hrest :
              ∏ t ∈ Finset.univ.erase t₀, (if flip σ t then (-1 : ℝ) else 1) =
                ∏ t ∈ Finset.univ.erase t₀, (if σ t then (-1 : ℝ) else 1) := by
            refine Finset.prod_congr rfl fun t ht => ?_
            simp [flip, Finset.ne_of_mem_erase ht]
          rw [hrest]
          cases hst : σ t₀ <;> simp [flip, hst]
        -- Reindex sum by `flip` to get `S = -S`, hence `S = 0`!
        let f : (Fin (j' + 1) → Bool) → ℝ := fun σ => if K.1 ⊆ pickSet σ then sgn σ else 0
        have hneg : ∑ σ, f (flip σ) = - ∑ σ, f σ := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun σ _ => ?_
          dsimp only [f]
          by_cases hK : K.1 ⊆ pickSet σ
          · have hK' : K.1 ⊆ pickSet (flip σ) := (hflip_pres σ).mp hK
            rw [ite_eq_left hK', ite_eq_left hK, hflip_sgn σ]
          · have hK' : ¬ K.1 ⊆ pickSet (flip σ) := mt (hflip_pres σ).mpr hK
            rw [ite_eq_right hK', ite_eq_right hK, neg_zero]
        have hsame : ∑ σ, f (flip σ) = ∑ σ, f σ :=
          Fintype.sum_equiv (hflip_invol.toPerm flip) _ _ (fun _ => rfl)
        linarith
      · push Not at hex
        refine Finset.sum_eq_zero fun σ _ => ?_
        rw [ite_eq_right (hex σ)]
  -- 2. Show `evalForm hStar z = ∏ t : Fin j, (monomial {pairA t} z - monomial {pairB t} z)`
  have heval_hStar : ∀ z : Finset (Fin m),
      evalForm hStar z = ∏ t : Fin j, (monomial {pairA t} z - monomial {pairB t} z) := by
    intro z
    have hlhs : evalForm hStar z = ∑ σ : Fin j → Bool, sgn σ * monomial (pickSet σ) z := by
      unfold evalForm
      have h1 :
          ∑ J : Level m j, hStar J * monomial J.1 z =
            ∑ J : Level m j, ∑ σ : Fin j → Bool,
              if pickSet σ = J.1 then sgn σ * monomial J.1 z else 0 := by
        refine Finset.sum_congr rfl fun J _ => ?_
        dsimp only [hStar]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      let Jσ : Level m j := ⟨pickSet σ, hpickSet_card σ⟩
      rw [Finset.sum_eq_single Jσ]
      · simp [Jσ]
      · intro J _ hne
        rw [ite_eq_right]
        intro hcond
        exact hne (Subtype.ext hcond.symm)
      · intro h; exact absurd (Finset.mem_univ Jσ) h
    rw [hlhs]
    -- Expand `∏ t, (a t + (- b t))` using `Fintype.prod_add`
    have hprod_expand :
        ∏ t : Fin j, (monomial {pairA t} z - monomial {pairB t} z) =
          ∑ σ : Fin j → Bool, ∏ t : Fin j,
            if σ t then -monomial {pairB t} z else monomial {pairA t} z := by
      have hsub : ∀ t : Fin j,
          monomial {pairA t} z - monomial {pairB t} z =
            ∑ b : Bool, if b then -monomial {pairB t} z else monomial {pairA t} z := by
        intro t; simp; ring
      simp_rw [hsub]
      rw [Fintype.prod_sum]
    rw [hprod_expand]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hfactor :
        ∏ t : Fin j, (if σ t then -monomial {pairB t} z else monomial {pairA t} z) =
          sgn σ * ∏ t : Fin j, monomial {pickElem σ t} z := by
      dsimp only [sgn, pickElem]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      cases σ t <;> simp
    rw [hfactor]
    congr 1
    -- `∏ t, monomial {pickElem σ t} z = monomial (pickSet σ) z`
    unfold monomial pickSet
    by_cases hsub : Finset.univ.image (pickElem σ) ⊆ z
    · rw [ite_eq_left hsub]
      symm
      refine Finset.prod_eq_one fun t _ => ?_
      rw [ite_eq_left]
      exact Finset.singleton_subset_iff.mpr (hsub (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
    · rw [ite_eq_right hsub]
      rw [Finset.image_subset_iff] at hsub
      push Not at hsub
      rcases hsub with ⟨t, _, ht⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      rw [ite_eq_right]
      intro hs
      exact ht (Finset.singleton_subset_iff.mp hs)
  -- 3. Evaluate at `I₀ = pickSet (fun _ => false)`
  let I₀ : Level m j := ⟨pickSet (fun _ => false), hpickSet_card _⟩
  let I₁ : Finset (Fin m) := pickSet (fun _ => true)
  have hhStar_I₀ : hStar I₀ = 1 := by
    dsimp only [hStar, I₀]
    rw [Finset.sum_eq_single (fun _ : Fin j => false)]
    · simp [sgn]
    · intro σ _ hne
      rw [ite_eq_right]
      intro heq
      exact hne (hpickSet_inj heq)
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Compute `(evalForm hStar z) * (monomial I₀.1 z)`
  have hprod_I₀ : ∀ z : Finset (Fin m),
      evalForm hStar z * monomial I₀.1 z =
        if I₀.1 ⊆ z ∧ Disjoint I₁ z then 1 else 0 := by
    intro z
    rw [heval_hStar z]
    by_cases h0 : I₀.1 ⊆ z
    · have hmon0 : monomial I₀.1 z = 1 := by simp [monomial, h0]
      rw [hmon0, mul_one]
      have hA_in : ∀ t : Fin j, monomial {pairA t} z = 1 := by
        intro t
        have hmem : pairA t ∈ I₀.1 := Finset.mem_image_of_mem _ (Finset.mem_univ t)
        simp [monomial, Finset.singleton_subset_iff, h0 hmem]
      by_cases h1 : Disjoint I₁ z
      · rw [ite_eq_left ⟨h0, h1⟩]
        refine Finset.prod_eq_one fun t _ => ?_
        rw [hA_in t]
        have hB_not : pairB t ∉ z := by
          have hmem : pairB t ∈ I₁ := Finset.mem_image_of_mem _ (Finset.mem_univ t)
          exact Finset.disjoint_left.mp h1 hmem
        simp [monomial, hB_not]
      · rw [ite_eq_right (fun h => h1 h.2)]
        rw [Finset.disjoint_left] at h1
        push Not at h1
        rcases h1 with ⟨x, hxI₁, hxz⟩
        rcases Finset.mem_image.mp hxI₁ with ⟨t, _, rfl⟩
        refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
        rw [hA_in t]
        have hB_mem : pairB t ∈ z := by simpa [pickElem] using hxz
        have hB_in : monomial {pairB t} z = 1 := by
          simp [monomial, Finset.singleton_subset_iff, hB_mem]
        rw [hB_in, sub_self]
    · have hmon0 : monomial I₀.1 z = 0 := by simp [monomial, h0]
      rw [hmon0, mul_zero, ite_eq_right (fun h => h0 h.1)]
  -- 4. Count `{z ∈ slice m w | I₀.1 ⊆ z ∧ Disjoint I₁ z}`
  have hdisj01 : Disjoint I₀.1 I₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rcases Finset.mem_image.mp hx0 with ⟨t1, _, rfl⟩
    rcases Finset.mem_image.mp hx1 with ⟨t2, _, h⟩
    have hval := congrArg Fin.val h
    dsimp [pickElem, pairA, pairB] at hval
    omega
  have hcard_I₀I₁ : (I₀.1 ∪ I₁).card = 2 * j := by
    rw [Finset.card_union_of_disjoint hdisj01, I₀.2, hpickSet_card]
    ring
  have hcount :
      ((slice m w).filter (fun z => I₀.1 ⊆ z ∧ Disjoint I₁ z)).card =
        if j ≤ w ∧ w + j ≤ m then Nat.choose (m - 2 * j) (w - j) else 0 := by
    split_ifs with hrange
    · have hbij :
          ((slice m w).filter (fun z => I₀.1 ⊆ z ∧ Disjoint I₁ z)).card =
            (Finset.powersetCard (w - j) (Finset.univ \ (I₀.1 ∪ I₁))).card := by
        refine Finset.card_bij (fun z _ => z \ I₀.1) ?_ ?_ ?_
        · intro z hz
          simp only [slice, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and] at hz ⊢
          refine ⟨fun a ha => ?_, ?_⟩
          · rw [Finset.mem_sdiff] at ha ⊢
            refine ⟨Finset.mem_univ a, ?_⟩
            rw [Finset.mem_union]
            push Not
            exact ⟨ha.2, Finset.disjoint_right.mp hz.2.2 ha.1⟩
          · rw [Finset.card_sdiff_of_subset hz.2.1, hz.1, I₀.2]
        · intro z1 hz1 z2 hz2 heq
          simp only [slice, Finset.mem_filter] at hz1 hz2
          rw [← Finset.sdiff_union_of_subset hz1.2.1, ← Finset.sdiff_union_of_subset hz2.2.1, heq]
        · intro A hA
          simp only [Finset.mem_powersetCard] at hA
          have hdisjA0 : Disjoint A I₀.1 := by
            rw [Finset.disjoint_left]
            intro a ha h0
            exact (Finset.mem_sdiff.mp (hA.1 ha)).2 (Finset.mem_union_left _ h0)
          have hdisjA1 : Disjoint I₁ A := by
            rw [Finset.disjoint_right]
            intro a ha h1
            exact (Finset.mem_sdiff.mp (hA.1 ha)).2 (Finset.mem_union_right _ h1)
          refine ⟨A ∪ I₀.1, ?_, Finset.union_sdiff_cancel_right hdisjA0⟩
          simp only [slice, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and]
          refine ⟨?_, Finset.subset_union_right, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisjA0, hA.2, I₀.2]; omega
          · rw [Finset.disjoint_union_right]
            exact ⟨hdisjA1, hdisj01.symm⟩
      rw [hbij, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hcard_I₀I₁]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz hcond
      have hcardz : z.card = w := (Finset.mem_powersetCard.mp hz).2
      have h1 : j ≤ w := by rw [← I₀.2, ← hcardz]; exact Finset.card_le_card hcond.1
      have h2 : w + j ≤ m := by
        have hdisj := hcond.2
        have hle : (z ∪ I₁).card ≤ m := by
          calc (z ∪ I₁).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
            _ = m := Fintype.card_fin m
        rw [Finset.card_union_of_disjoint hdisj.symm, hcardz, hpickSet_card] at hle
        exact hle
      exact hrange ⟨h1, h2⟩
  -- 5. Combine `sliceAvg_evalForm_mul_monomial_eq` with the explicit count
  have hlhs_val := sliceAvg_evalForm_mul_monomial_eq hw hhStar I₀
  rw [hhStar_I₀, mul_one] at hlhs_val
  rw [← hlhs_val]
  unfold sliceAvg
  have hsum_count :
      ∑ z ∈ slice m w, evalForm hStar z * monomial I₀.1 z =
        (((slice m w).filter (fun z => I₀.1 ⊆ z ∧ Disjoint I₁ z)).card : ℝ) := by
    simp_rw [hprod_I₀]
    rw [Finset.sum_boole]
  rw [hsum_count]
  have hch_pos : (0 : ℝ) < (Nat.choose m w : ℝ) := by exact_mod_cast Nat.choose_pos hw
  have hdesc_pos : (0 : ℝ) < (m.descFactorial (2 * j) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr h2j
  rw [div_eq_div_iff hch_pos.ne' hdesc_pos.ne']
  norm_cast
  rw [hcount]
  split_ifs with hrange
  · have hpos :
        0 < (w - j).factorial * (m - w - j).factorial * (m - 2 * j).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have h1 := Nat.choose_mul_factorial_mul_factorial (show w - j ≤ m - 2 * j by omega)
    rw [show m - 2 * j - (w - j) = m - w - j by omega] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial hw
    have h3 := descFactorial_mul_factorial_sub h2j
    have h4 := descFactorial_mul_factorial_sub hrange.1
    have h5 := descFactorial_mul_factorial_sub (show j ≤ m - w by omega)
    calc Nat.choose (m - 2 * j) (w - j) * m.descFactorial (2 * j) *
            ((w - j).factorial * (m - w - j).factorial * (m - 2 * j).factorial)
        = (Nat.choose (m - 2 * j) (w - j) * (w - j).factorial * (m - w - j).factorial) *
            (m.descFactorial (2 * j) * (m - 2 * j).factorial) := by ring
      _ = (m - 2 * j).factorial * m.factorial := by rw [h1, h3]
      _ = (m - 2 * j).factorial * (Nat.choose m w * w.factorial * (m - w).factorial) := by rw [h2]
      _ = (m - 2 * j).factorial *
            (Nat.choose m w * (w.descFactorial j * (w - j).factorial) *
              ((m - w).descFactorial j * (m - w - j).factorial)) := by rw [h4, h5]
      _ = w.descFactorial j * (m - w).descFactorial j * Nat.choose m w *
            ((w - j).factorial * (m - w - j).factorial * (m - 2 * j).factorial) := by ring
  · have hor : w < j ∨ m - w < j := by omega
    rcases hor with hlt | hlt
    · have h0 : w.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      simp [h0]
    · have h0 : (m - w).descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      simp [h0]

/-- Formal universal slice-multiple polynomial `Q_j(X) = (X)_j (m - X)_j / (m)_{2j}` in `ℝ[X]`. -/
noncomputable def midpointFactorPoly (m j : ℕ) : Polynomial ℝ :=
  Polynomial.C (1 / (m.descFactorial (2 * j) : ℝ)) *
    (descPoly j * (descPoly j).comp (Polynomial.C (m : ℝ) - Polynomial.X))

/-- Formal alternating-sum polynomial corresponding to `universalCoeff m j w`. -/
noncomputable def universalPoly (m j : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (j + 1),
    Polynomial.C ((-1 : ℝ) ^ (j - r) * (Nat.choose j r : ℝ) /
      (m.descFactorial (2 * j - r) : ℝ)) * descPoly (2 * j - r)

theorem natDegree_midpointFactorPoly_le (m j : ℕ) :
    (midpointFactorPoly m j).natDegree ≤ 2 * j := by
  unfold midpointFactorPoly
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 := natDegree_descPoly_le j
  have h2 : ((descPoly j).comp (Polynomial.C (m : ℝ) - Polynomial.X)).natDegree ≤ j := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have hlin : (Polynomial.C (m : ℝ) - Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    calc (descPoly j).natDegree * (Polynomial.C (m : ℝ) - Polynomial.X).natDegree
        ≤ j * 1 := Nat.mul_le_mul h1 hlin
      _ = j := mul_one j
  omega

theorem natDegree_universalPoly_le (m j : ℕ) :
    (universalPoly m j).natDegree ≤ 2 * j := by
  unfold universalPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun r _ => ?_⟩
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact (natDegree_descPoly_le (2 * j - r)).trans (by omega)

theorem eval_midpointFactorPoly_nat {m j w : ℕ} (hw : w ≤ m) :
    (midpointFactorPoly m j).eval (w : ℝ) =
      ((w.descFactorial j : ℝ) * ((m - w).descFactorial j : ℝ)) /
        (m.descFactorial (2 * j) : ℝ) := by
  unfold midpointFactorPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, eval_descPoly_nat,
    ← Nat.cast_sub hw, eval_descPoly_nat]
  ring

/-- **Formal Polynomial Identity via `m + 1` Samples (`92N` Loop 1):**
`universalPoly m j = midpointFactorPoly m j` in `ℝ[X]` whenever `2 j ≤ m`. -/
theorem universalPoly_eq_midpointFactorPoly {m j : ℕ} (h2j : 2 * j ≤ m) :
    universalPoly m j = midpointFactorPoly m j := by
  let S : Finset ℝ := (Finset.range (m + 1)).image (Nat.cast : ℕ → ℝ)
  have hcardS : S.card = m + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq S ?_ ?_ ?_
  · rw [hcardS]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast (show (universalPoly m j).natDegree < m + 1 by
        have := natDegree_universalPoly_le m j; omega))
  · rw [hcardS]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast (show (midpointFactorPoly m j).natDegree < m + 1 by
        have := natDegree_midpointFactorPoly_le m j; omega))
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    have hwm : w ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    rw [eval_midpointFactorPoly_nat hwm, ← universalCoeff_eq_falling_prod h2j hwm]
    unfold universalPoly universalCoeff
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_descPoly_nat]
    ring

/-- **Strict Midpoint Positivity of the Universal Factor (`92N` Loop 1):**
For `2 * j < m`, `Q_j(m / 2) > 0`. -/
theorem eval_midpointFactorPoly_midpoint_pos {m j : ℕ} (h2j : 2 * j < m) :
    0 < (midpointFactorPoly m j).eval ((m : ℝ) / 2) := by
  unfold midpointFactorPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have hhalf : (m : ℝ) - (m : ℝ) / 2 = (m : ℝ) / 2 := by ring
  rw [hhalf]
  have hdesc_pos : (0 : ℝ) < (m.descFactorial (2 * j) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hfac_pos : 0 < (descPoly j).eval ((m : ℝ) / 2) := by
    unfold descPoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_pos fun r hr => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hrlt : r < j := Finset.mem_range.mp hr
    have h2rm : 2 * r < m := by omega
    have hcast : (2 : ℝ) * (r : ℝ) < (m : ℝ) := by exact_mod_cast h2rm
    linarith
  positivity

/-- **Midpoint SOS Positivity Theorem (`92N` Loop 1):**
For every `T, s` with `Odd T`, `4 ≤ T`, `1 ≤ s` (`m = 2 T s + 1`), and EVERY multilinear
polynomial `p` on `{0, 1}^m` of degree `≤ s`, `D(p²) ≥ 0`! -/
theorem signedSliceExpect_sq_nonneg {T s : ℕ} (hT_odd : Odd T) (hT : 4 ≤ T) (hs : 1 ≤ s)
    (coeff : Finset (Fin (2 * T * s + 1)) → ℝ) :
    0 ≤ signedSliceExpect T s (fun z => (evalMultilinear s coeff z) ^ 2) := by
  let m := 2 * T * s + 1
  have h2sm : 2 * s < m := by dsimp [m]; nlinarith
  obtain ⟨H, hHK, hHeval⟩ := harmonic_decomposition (m := m) s coeff
  -- Construct the exact slice-average polynomial `M_p(X) = ∑_j Q_j(X) * ∑_I (R_{j,I}(X))²`
  let Rpoly : (j : Fin (s + 1)) → Level m j.1 → Polynomial ℝ := fun j I =>
    ∑ r : Fin (s + 1 - j.1), Polynomial.C (H j r I) * Polynomial.X ^ r.1
  let Mp : Polynomial ℝ :=
    ∑ j : Fin (s + 1), midpointFactorPoly m j.1 * ∑ I : Level m j.1, (Rpoly j I) ^ 2
  -- 1. Degree bound: `natDegree Mp ≤ 2 * s ≤ 2 * s + 2`
  have hMp_deg : Mp.natDegree ≤ 2 * s + 2 := by
    dsimp only [Mp]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    refine Polynomial.natDegree_mul_le.trans ?_
    have hQ := natDegree_midpointFactorPoly_le m j.1
    have hsumR : (∑ I : Level m j.1, (Rpoly j I) ^ 2).natDegree ≤ 2 * (s - j.1) := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun I _ => ?_⟩
      refine Polynomial.natDegree_pow_le.trans ?_
      have hRdeg : (Rpoly j I).natDegree ≤ s - j.1 := by
        dsimp only [Rpoly]
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun r _ => ?_⟩
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        have hrle : r.1 ≤ s - j.1 := by have := r.2; omega
        exact (Polynomial.natDegree_X_pow_le r.1).trans hrle
      omega
    have hjle : j.1 ≤ s := Nat.lt_succ_iff.mp j.2
    omega
  -- 2. Slice average identity: `sliceAvg m w (p²) = Mp.eval w` for every `w ≤ m`
  have hMp_avg : ∀ w ≤ m,
      sliceAvg m w (fun z => (evalMultilinear s coeff z) ^ 2) = Mp.eval (w : ℝ) := by
    intro w hw
    have hp_sq : ∀ z ∈ slice m w,
        (evalMultilinear s coeff z) ^ 2 =
          ∑ j : Fin (s + 1), ∑ j' : Fin (s + 1),
            ∑ r : Fin (s + 1 - j.1), ∑ r' : Fin (s + 1 - j'.1),
              ((w : ℝ) ^ r.1 * (w : ℝ) ^ r'.1) *
                (evalForm (H j r) z * evalForm (H j' r') z) := by
      intro z hz
      have hcard : z.card = w := (Finset.mem_powersetCard.mp hz).2
      rw [sq, hHeval z, hcard, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ => by ring
    have havg_eq :
        sliceAvg m w (fun z => (evalMultilinear s coeff z) ^ 2) =
          sliceAvg m w (fun z =>
            ∑ j : Fin (s + 1), ∑ j' : Fin (s + 1),
              ∑ r : Fin (s + 1 - j.1), ∑ r' : Fin (s + 1 - j'.1),
                ((w : ℝ) ^ r.1 * (w : ℝ) ^ r'.1) *
                  (evalForm (H j r) z * evalForm (H j' r') z)) := by
      unfold sliceAvg
      congr 1
      exact Finset.sum_congr rfl hp_sq
    rw [havg_eq]
    simp_rw [sliceAvg_sum, sliceAvg_smul]
    -- Collapse off-diagonal `j' ≠ j` terms using kernel orthogonality
    have hdiag :
        ∑ j : Fin (s + 1), ∑ j' : Fin (s + 1),
            ∑ r : Fin (s + 1 - j.1), ∑ r' : Fin (s + 1 - j'.1),
              ((w : ℝ) ^ r.1 * (w : ℝ) ^ r'.1) *
                sliceAvg m w (fun z => evalForm (H j r) z * evalForm (H j' r') z) =
          ∑ j : Fin (s + 1),
            (midpointFactorPoly m j.1).eval (w : ℝ) *
              ∑ I : Level m j.1, ((Rpoly j I).eval (w : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · have h2j : 2 * j.1 ≤ m := by have := j.2; omega
        have huc : universalCoeff m j.1 w = (midpointFactorPoly m j.1).eval (w : ℝ) := by
          rw [eval_midpointFactorPoly_nat hw, universalCoeff_eq_falling_prod h2j hw]
        simp_rw [sliceAvg_evalForm_mul_evalForm_eq hw (hHK j _), huc]
        have hevalR : ∀ I : Level m j.1,
            ((Rpoly j I).eval (w : ℝ)) ^ 2 =
              ∑ r : Fin (s + 1 - j.1), ∑ r' : Fin (s + 1 - j.1),
                ((w : ℝ) ^ r.1 * (w : ℝ) ^ r'.1) * (H j r I * H j r' I) := by
          intro I
          dsimp only [Rpoly]
          rw [sq, Polynomial.eval_finsetSum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ => ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          ring
        simp_rw [hevalR, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ => ?_
        refine Finset.sum_congr rfl fun I _ => by ring
      · intro j' _ hne
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun r' _ => ?_
        have hne' : j.1 ≠ j'.1 := fun h => hne (Fin.ext h.symm)
        rw [sliceAvg_evalForm_mul_evalForm_ne hw hne' (hHK j r) (hHK j' r'), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hdiag]
    dsimp only [Mp]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun I _ => by rw [Polynomial.eval_pow]
  -- 3. Evaluate at the midpoint `m / 2` where every factor `Q_j(m / 2) > 0`
  rw [signedSliceExpect_eq_eval_midpoint_of_sliceAvg hT_odd hT hs _ Mp hMp_deg hMp_avg]
  dsimp only [Mp]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_finsetSum]
  refine mul_nonneg (eval_midpointFactorPoly_midpoint_pos (by have := j.2; omega)).le ?_
  refine Finset.sum_nonneg fun I _ => ?_
  rw [Polynomial.eval_pow]
  exact sq_nonneg _

/-- **Weighted Sum-of-Squares Positivity of `D` (`92N` Loop 1):**
For any finite nonnegative weighted sum of squares of degree-`≤ s` multilinear polynomials,
`D(∑_α λ_α p_α²) ≥ 0`. -/
theorem signedSliceExpect_weighted_sos_nonneg {ι : Type*} {T s : ℕ}
    (hT_odd : Odd T) (hT : 4 ≤ T) (hs : 1 ≤ s)
    (A : Finset ι) (w : ι → ℝ) (hw : ∀ α ∈ A, 0 ≤ w α)
    (coeffs : ι → Finset (Fin (2 * T * s + 1)) → ℝ) :
    0 ≤ signedSliceExpect T s
      (fun z => ∑ α ∈ A, w α * (evalMultilinear s (coeffs α) z) ^ 2) := by
  rw [signedSliceExpect_sum]
  refine Finset.sum_nonneg fun α hα => ?_
  rw [signedSliceExpect_smul]
  exact mul_nonneg (hw α hα) (signedSliceExpect_sq_nonneg hT_odd hT hs (coeffs α))

end HarmonicSliceSOS

/-! ## Section 3: Frobenius Powers–Størmer Square-Root Merge & Robust PSD Rank (`92N` Loop 2) -/

section PowersStormerMerge

/-! ### Frobenius Norm, Spectral PSD Square Root, and Powers–Størmer Inequality -/

/-- Squared Frobenius norm `‖A‖_F² = ∑_{i,j} A_{ij}²` on real matrices. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (A i j) ^ 2

/-- Frobenius norm `‖A‖_F = √(∑_{i,j} A_{ij}²)` on real matrices. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (frobNormSq A)

theorem frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

theorem frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (frobNorm A) ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

theorem frobNormSq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobNormSq A = (Aᵀ * A).trace := by
  unfold frobNormSq
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem frobNormSq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobNormSq A = (A * Aᵀ).trace := by
  unfold frobNormSq
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem frobNormSq_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq Aᵀ = frobNormSq A := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  rfl

theorem frobNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm Aᵀ = frobNorm A := by
  unfold frobNorm; rw [frobNormSq_transpose]

theorem frobNormSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  unfold frobNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow]

theorem frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  unfold frobNorm
  rw [frobNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **Gram Frobenius Identity (`92N` Loop 2):** `‖R Rᵀ‖_F = ‖Rᵀ R‖_F`. -/
theorem frobNormSq_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n] (R : Matrix m n ℝ) :
    frobNormSq (R * Rᵀ) = frobNormSq (Rᵀ * R) := by
  rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc (R * Rᵀ * (R * Rᵀ)).trace
      = (Rᵀ * (R * Rᵀ) * R).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = (Rᵀ * R * (Rᵀ * R)).trace := by simp only [Matrix.mul_assoc]

theorem frobNorm_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n] (R : Matrix m n ℝ) :
    frobNorm (R * Rᵀ) = frobNorm (Rᵀ * R) := by
  unfold frobNorm; rw [frobNormSq_mul_transpose_self]

/-- Elementary finite Cauchy–Schwarz inequality. -/
theorem sum_mul_sq_le_sum_sq_mul_sum_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  by_cases hb : ∑ i ∈ s, (b i) ^ 2 = 0
  · have hb0 : ∀ i ∈ s, b i = 0 := by
      intro i hi
      have hsq0 : (b i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (b j)).mp hb i hi
      exact sq_eq_zero_iff.mp hsq0
    have hsum0 : ∑ i ∈ s, a i * b i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hb0 i hi, mul_zero]
    rw [hsum0, hb]; norm_num
  · have hbpos : 0 < ∑ i ∈ s, (b i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hb)
    let t : ℝ := -(∑ i ∈ s, a i * b i) / (∑ i ∈ s, (b i) ^ 2)
    have hnn : 0 ≤ ∑ i ∈ s, (a i + t * b i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ i ∈ s, (a i + t * b i) ^ 2 =
        (∑ i ∈ s, (a i) ^ 2) + 2 * t * (∑ i ∈ s, a i * b i) + t ^ 2 * (∑ i ∈ s, (b i) ^ 2) := by
      have h1 : ∀ i, (a i + t * b i) ^ 2 = (a i) ^ 2 + 2 * t * (a i * b i) + t ^ 2 * (b i) ^ 2 :=
        fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexpand] at hnn
    have hsimp : 2 * t * (∑ i ∈ s, a i * b i) + t ^ 2 * (∑ i ∈ s, (b i) ^ 2) =
        -((∑ i ∈ s, a i * b i) ^ 2) / (∑ i ∈ s, (b i) ^ 2) := by
      dsimp only [t]; field_simp [hbpos.ne']; ring
    rw [add_assoc, hsimp] at hnn
    have hmul := mul_nonneg hnn hbpos.le
    have hcancel :
        ((∑ i ∈ s, (a i) ^ 2) + -((∑ i ∈ s, a i * b i) ^ 2) / (∑ i ∈ s, (b i) ^ 2)) *
          (∑ i ∈ s, (b i) ^ 2) =
        (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) - (∑ i ∈ s, a i * b i) ^ 2 := by
      field_simp [hbpos.ne']; ring
    linarith

/-- Frobenius inner-product Cauchy–Schwarz inequality. -/
theorem abs_sum_mul_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    |∑ i : m, ∑ j : n, A i j * B i j| ≤ frobNorm A * frobNorm B := by
  have hcs := sum_mul_sq_le_sum_sq_mul_sum_sq (Finset.univ : Finset (m × n))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
  have hsq : |∑ i : m, ∑ j : n, A i j * B i j| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [sq_abs, mul_pow, frobNorm_sq, frobNorm_sq]
    exact hcs
  have hrhs_nn : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  nlinarith [sq_nonneg (|∑ i : m, ∑ j : n, A i j * B i j| - frobNorm A * frobNorm B),
    abs_nonneg (∑ i : m, ∑ j : n, A i j * B i j)]

/-- Triangle inequality for the Frobenius norm. -/
theorem frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hsq : frobNormSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hexpand : frobNormSq (A + B) =
        frobNormSq A + 2 * (∑ i : m, ∑ j : n, A i j * B i j) + frobNormSq B := by
      unfold frobNormSq
      have h1 : ∀ i j, ((A + B) i j) ^ 2 = (A i j) ^ 2 + 2 * (A i j * B i j) + (B i j) ^ 2 :=
        fun i j => by simp only [Matrix.add_apply]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs := (le_abs_self _).trans (abs_sum_mul_le_frobNorm A B)
    rw [hexpand, add_sq, frobNorm_sq, frobNorm_sq]
    linarith
  calc frobNorm (A + B)
      = Real.sqrt (frobNormSq (A + B)) := rfl
    _ ≤ Real.sqrt ((frobNorm A + frobNorm B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = frobNorm A + frobNorm B :=
        Real.sqrt_sq (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))

/-- Trace Cauchy–Schwarz inequality: `|tr(A B)| ≤ ‖A‖_F ‖B‖_F`. -/
theorem abs_trace_mul_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n m ℝ) :
    |(A * B).trace| ≤ frobNorm A * frobNorm B := by
  have htr : (A * B).trace = ∑ i : m, ∑ j : n, A i j * Bᵀ i j := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [htr, ← frobNorm_transpose B]
  exact abs_sum_mul_le_frobNorm A Bᵀ

/-- Orthogonal congruence preserves the Frobenius norm. -/
theorem frobNormSq_orthogonal_conj {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (_hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) (A : Matrix n n ℝ) :
    frobNormSq (Qᵀ * A * Q) = frobNormSq A := by
  rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul]
  have hT : (Qᵀ * A * Q)ᵀ = Qᵀ * Aᵀ * Q := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hT]
  calc (Qᵀ * Aᵀ * Q * (Qᵀ * A * Q)).trace
      = (Qᵀ * Aᵀ * (Q * Qᵀ) * A * Q).trace := by simp only [Matrix.mul_assoc]
    _ = (Qᵀ * Aᵀ * A * Q).trace := by rw [hQQt, Matrix.mul_one]
    _ = (Q * (Qᵀ * Aᵀ * A)).trace := Matrix.trace_mul_comm _ Q
    _ = ((Q * Qᵀ) * (Aᵀ * A)).trace := by simp only [Matrix.mul_assoc]
    _ = (Aᵀ * A).trace := by rw [hQQt, Matrix.one_mul]

/-- Frobenius norm squared of a diagonal matrix. -/
theorem frobNormSq_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    frobNormSq (Matrix.diagonal d) = ∑ i : n, (d i) ^ 2 := by
  unfold frobNormSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal]
  · intro j _ hne; simp [Matrix.diagonal, hne.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Equivalence reindexing preserves `frobNormSq`. -/
theorem frobNormSq_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] (e₁ : m' ≃ m) (e₂ : n' ≃ n) (A : Matrix m n ℝ) :
    frobNormSq (A.submatrix e₁ e₂) = frobNormSq A := by
  unfold frobNormSq
  rw [Fintype.sum_equiv e₁ _ (fun i => ∑ j : n, (A i j) ^ 2)]
  intro i'
  exact Fintype.sum_equiv e₂ _ _ (fun _ => rfl)

/-- Real `PosSemidef` matrices are closed under rectangular congruence `M * A * Mᵀ`. -/
theorem posSemidef_mul_transpose_conj {m n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (M : Matrix m n ℝ) :
    (M * A * Mᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.mul_mul_conjTranspose_same M

/-- Real `PosSemidef` matrices are symmetric (`Aᵀ = A`). -/
theorem posSemidef_transpose_eq {n : Type*} {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    Aᵀ = A := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

/-- Real unitary matrices satisfy `Qᵀ * Q = 1` and `Q * Qᵀ = 1`. -/
theorem unitary_transpose_mul_self_real {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 ∧
      (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ = 1 := by
  have h1 : star (U : Matrix n n ℝ) * (U : Matrix n n ℝ) = 1 := Unitary.coe_star_mul_self U
  have h2 : (U : Matrix n n ℝ) * star (U : Matrix n n ℝ) = 1 := Unitary.coe_mul_star_self U
  have hstar : star (U : Matrix n n ℝ) = (U : Matrix n n ℝ)ᵀ := by
    ext i j; rfl
  rw [hstar] at h1 h2
  exact ⟨h1, h2⟩

/-- Real spectral diagonalization helper: for Hermitian `A : Matrix n n ℝ`, letting `Q` be
`hA.eigenvectorUnitary`, we have `Qᵀ * A * Q = diagonal hA.eigenvalues` and
`A = Q * diagonal hA.eigenvalues * Qᵀ`. -/
theorem real_spectral_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    let Q : Matrix n n ℝ := hA.eigenvectorUnitary
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      Qᵀ * A * Q = Matrix.diagonal hA.eigenvalues ∧
      A = Q * Matrix.diagonal hA.eigenvalues * Qᵀ := by
  intro Q
  obtain ⟨hQtQ, hQQt⟩ := unitary_transpose_mul_self_real hA.eigenvectorUnitary
  have hspec := hA.spectral_theorem
  have hstar : star (hA.eigenvectorUnitary : Matrix n n ℝ) = Qᵀ := by ext i j; rfl
  have hAeq : A = Q * Matrix.diagonal hA.eigenvalues * Qᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, hstar, Matrix.mul_assoc] using hspec
  have hdiag : Qᵀ * A * Q = Matrix.diagonal hA.eigenvalues := by
    calc Qᵀ * A * Q
        = Qᵀ * (Q * Matrix.diagonal hA.eigenvalues * Qᵀ) * Q := by rw [← hAeq]
      _ = (Qᵀ * Q) * Matrix.diagonal hA.eigenvalues * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hA.eigenvalues := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
  exact ⟨hQtQ, hQQt, hdiag, hAeq⟩

/-- **Spectral PSD Square Root `A^{1/2}`** for any real PSD matrix `A : Matrix n n ℝ`. -/
noncomputable def psdSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) : Matrix n n ℝ :=
  let Q : Matrix n n ℝ := hA.isHermitian.eigenvectorUnitary
  Q * Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) * Qᵀ

theorem psdSqrt_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) : (psdSqrt hA).PosSemidef := by
  unfold psdSqrt
  have hdiag : (Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Real.sqrt_nonneg _)
  exact posSemidef_mul_transpose_conj hdiag _

theorem psdSqrt_transpose_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) : (psdSqrt hA)ᵀ = psdSqrt hA :=
  posSemidef_transpose_eq (psdSqrt_posSemidef hA)

theorem psdSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) : psdSqrt hA * psdSqrt hA = A := by
  obtain ⟨hQtQ, _, _, hAeq⟩ := real_spectral_diag hA.isHermitian
  unfold psdSqrt
  set Q : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  set D : Matrix n n ℝ := Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))
  calc Q * D * Qᵀ * (Q * D * Qᵀ)
      = Q * D * (Qᵀ * Q) * D * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (D * D) * Qᵀ := by rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Q * Matrix.diagonal hA.isHermitian.eigenvalues * Qᵀ := by
        congr 2
        dsimp only [D]
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    _ = A := hAeq.symm

/-- For every real PSD matrix `A`, `‖A‖_F ≤ tr(A)`. -/
theorem frobNorm_le_trace_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) : frobNorm A ≤ A.trace := by
  obtain ⟨hQtQ, hQQt, hdiag, hAeq⟩ := real_spectral_diag hA.isHermitian
  set Q : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  have htr : A.trace = ∑ i : n, hA.isHermitian.eigenvalues i := by
    calc A.trace
        = (Q * Matrix.diagonal hA.isHermitian.eigenvalues * Qᵀ).trace := by rw [← hAeq]
      _ = (Qᵀ * (Q * Matrix.diagonal hA.isHermitian.eigenvalues)).trace := Matrix.trace_mul_comm _ _
      _ = ((Qᵀ * Q) * Matrix.diagonal hA.isHermitian.eigenvalues).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal hA.isHermitian.eigenvalues).trace := by rw [hQtQ, Matrix.one_mul]
      _ = ∑ i : n, hA.isHermitian.eigenvalues i := Matrix.trace_diagonal _
  have hfrob : frobNormSq A = ∑ i : n, (hA.isHermitian.eigenvalues i) ^ 2 := by
    rw [← frobNormSq_orthogonal_conj hQtQ hQQt A, hdiag, frobNormSq_diagonal]
  have htr_nn : 0 ≤ A.trace := by
    rw [htr]; exact Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i
  have hsum_sq_le : ∑ i : n, (hA.isHermitian.eigenvalues i) ^ 2 ≤
      (∑ i : n, hA.isHermitian.eigenvalues i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ (hA.eigenvalues_nonneg i)
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  calc frobNorm A = Real.sqrt (frobNormSq A) := rfl
    _ ≤ Real.sqrt (A.trace ^ 2) := Real.sqrt_le_sqrt (by rw [hfrob, htr]; exact hsum_sq_le)
    _ = A.trace := Real.sqrt_sq htr_nn

/-- For real PSD matrices `A, B`, `tr(A * B) ≥ 0`. -/
theorem trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  let U := psdSqrt hA
  let V := psdSqrt hB
  have htr : (A * B).trace = frobNormSq (U * V) := by
    rw [frobNormSq_eq_trace_transpose_mul, Matrix.transpose_mul, psdSqrt_transpose_eq,
      psdSqrt_transpose_eq]
    calc (A * B).trace
        = ((U * U) * (V * V)).trace := by rw [psdSqrt_mul_self, psdSqrt_mul_self]
      _ = (V * (U * U * V)).trace := by
          rw [← Matrix.mul_assoc (U * U) V V, Matrix.trace_mul_comm]
      _ = (V * U * (U * V)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  exact frobNormSq_nonneg _

/-- **Frobenius Powers–Størmer Inequality (`92N` Loop 2 / `000154` Prop 7.1):**
For any two real symmetric PSD matrices `U, V`,
`‖(U - V)²‖_F² ≤ ‖U² - V²‖_F²` (equivalently `‖(U - V)²‖_F ≤ ‖U² - V²‖_F`). -/
theorem powers_stormer_frobenius_sq {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    frobNormSq ((U - V) * (U - V)) ≤ frobNormSq (U * U - V * V) := by
  have hDiff_herm : (U - V).IsHermitian := hU.isHermitian.sub hV.isHermitian
  obtain ⟨hQtQ, hQQt, hdiag, _⟩ := real_spectral_diag hDiff_herm
  set Q : Matrix n n ℝ := (hDiff_herm.eigenvectorUnitary : Matrix n n ℝ)
  set δ : n → ℝ := hDiff_herm.eigenvalues
  let U' : Matrix n n ℝ := Qᵀ * U * Q
  let V' : Matrix n n ℝ := Qᵀ * V * Q
  have hU' : U'.PosSemidef := by
    simpa [U'] using posSemidef_mul_transpose_conj hU Qᵀ
  have hV' : V'.PosSemidef := by
    simpa [V'] using posSemidef_mul_transpose_conj hV Qᵀ
  have hsub_eq : U' - V' = Matrix.diagonal δ := by
    have h1 : U' - V' = Qᵀ * (U - V) * Q := by
      dsimp only [U', V']
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [h1, hdiag]
  have hsq_conj : Qᵀ * ((U - V) * (U - V)) * Q = (U' - V') * (U' - V') := by
    calc Qᵀ * ((U - V) * (U - V)) * Q
        = (Qᵀ * (U - V) * Q) * (Qᵀ * (U - V) * Q) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Q Qᵀ, hQQt, Matrix.one_mul]
      _ = (U' - V') * (U' - V') := by
            have h1 : U' - V' = Qᵀ * (U - V) * Q := by
              dsimp only [U', V']; rw [Matrix.mul_sub, Matrix.sub_mul]
            rw [h1]
  have hdiffsq_conj : Qᵀ * (U * U - V * V) * Q = U' * U' - V' * V' := by
    have hU2 : Qᵀ * (U * U) * Q = U' * U' := by
      dsimp only [U']
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ, hQQt, Matrix.one_mul]
    have hV2 : Qᵀ * (V * V) * Q = V' * V' := by
      dsimp only [V']
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ, hQQt, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, hU2, hV2]
  rw [← frobNormSq_orthogonal_conj hQtQ hQQt ((U - V) * (U - V)), hsq_conj,
    ← frobNormSq_orthogonal_conj hQtQ hQQt (U * U - V * V), hdiffsq_conj]
  -- Evaluate LHS as `∑ i, δ_i ^ 4`
  have hlhs : frobNormSq ((U' - V') * (U' - V')) = ∑ i : n, (δ i) ^ 4 := by
    rw [hsub_eq, Matrix.diagonal_mul_diagonal, frobNormSq_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Evaluate the diagonal entries of `U'² - V'²` via `2 (U'² - V'²) = (U'-V')(U'+V') + (U'+V')(U'-V')`
  have hdiag_entry : ∀ i : n, (U' * U' - V' * V') i i = δ i * (U' + V') i i := by
    intro i
    have halg : (U' - V') * (U' + V') + (U' + V') * (U' - V') = (2 : ℝ) • (U' * U' - V' * V') := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
        Matrix.mul_sub]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hent := congrArg (fun M : Matrix n n ℝ => M i i) halg
    rw [hsub_eq] at hent
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      smul_eq_mul] at hent
    change (U' * U' - V' * V') i i = δ i * (U' i i + V' i i)
    linarith
  -- Compare each diagonal term: `|δ i| ≤ (U' + V') i i` since `U' i i ≥ 0, V' i i ≥ 0`
  have hterm : ∀ i : n, (δ i) ^ 4 ≤ ((U' * U' - V' * V') i i) ^ 2 := by
    intro i
    rw [hdiag_entry i]
    have hUi : 0 ≤ U' i i := hU'.diag_nonneg
    have hVi : 0 ≤ V' i i := hV'.diag_nonneg
    have hδi : δ i = U' i i - V' i i := by
      have h := congrArg (fun M : Matrix n n ℝ => M i i) hsub_eq
      simpa [Matrix.diagonal] using h.symm
    have hsum_eq : (U' + V') i i = U' i i + V' i i := rfl
    rw [hδi, hsum_eq]
    have hdiff_sq : (U' i i - V' i i) ^ 2 ≤ (U' i i + V' i i) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg (U' i i - V' i i))
    linarith
  rw [hlhs]
  calc ∑ i : n, (δ i) ^ 4
      ≤ ∑ i : n, ((U' * U' - V' * V') i i) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
    _ ≤ ∑ i : n, ∑ j : n, ((U' * U' - V' * V') i j) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    _ = frobNormSq (U' * U' - V' * V') := rfl

/-- Frobenius Powers–Størmer inequality in norm form: `‖(U - V)²‖_F ≤ ‖U² - V²‖_F`. -/
theorem powers_stormer_frobenius {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    frobNorm ((U - V) * (U - V)) ≤ frobNorm (U * U - V * V) :=
  Real.sqrt_le_sqrt (powers_stormer_frobenius_sq hU hV)

/-- Frobenius Powers–Størmer inequality for PSD square roots:
`‖(A^{1/2} - B^{1/2})²‖_F ≤ ‖A - B‖_F`. -/
theorem powers_stormer_psdSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    frobNorm ((psdSqrt hA - psdSqrt hB) * (psdSqrt hA - psdSqrt hB)) ≤ frobNorm (A - B) := by
  have h := powers_stormer_frobenius (psdSqrt_posSemidef hA) (psdSqrt_posSemidef hB)
  rwa [psdSqrt_mul_self, psdSqrt_mul_self] at h

/-- Rank-scaled Frobenius Powers–Størmer corollary:
`‖U - V‖_F² ≤ √(|n|) * ‖U² - V²‖_F`. -/
theorem powers_stormer_frobNormSq_le_sqrt_card {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    frobNormSq (U - V) ≤ Real.sqrt (Fintype.card n : ℝ) * frobNorm (U * U - V * V) := by
  have hDiff_herm : (U - V).IsHermitian := hU.isHermitian.sub hV.isHermitian
  obtain ⟨hQtQ, hQQt, hdiag, _⟩ := real_spectral_diag hDiff_herm
  set δ := hDiff_herm.eigenvalues
  have h1 : frobNormSq (U - V) = ∑ i : n, (δ i) ^ 2 := by
    rw [← frobNormSq_orthogonal_conj hQtQ hQQt (U - V), hdiag, frobNormSq_diagonal]
  have h2 : frobNormSq ((U - V) * (U - V)) = ∑ i : n, (δ i) ^ 4 := by
    have hconj : hDiff_herm.eigenvectorUnitary.1ᵀ * ((U - V) * (U - V)) *
        hDiff_herm.eigenvectorUnitary.1 = Matrix.diagonal (fun i => (δ i) ^ 2) := by
      calc hDiff_herm.eigenvectorUnitary.1ᵀ * ((U - V) * (U - V)) * hDiff_herm.eigenvectorUnitary.1
          = (hDiff_herm.eigenvectorUnitary.1ᵀ * (U - V) * hDiff_herm.eigenvectorUnitary.1) *
              (hDiff_herm.eigenvectorUnitary.1ᵀ * (U - V) * hDiff_herm.eigenvectorUnitary.1) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc hDiff_herm.eigenvectorUnitary.1, hQQt, Matrix.one_mul]
        _ = Matrix.diagonal δ * Matrix.diagonal δ := by rw [hdiag]
        _ = Matrix.diagonal (fun i => (δ i) ^ 2) := by
              rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring
    rw [← frobNormSq_orthogonal_conj hQtQ hQQt ((U - V) * (U - V)), hconj, frobNormSq_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcs := sum_mul_sq_le_sum_sq_mul_sum_sq (Finset.univ : Finset n)
    (fun _ => (1 : ℝ)) (fun i => (δ i) ^ 2)
  have hsq : (frobNormSq (U - V)) ^ 2 ≤ (Fintype.card n : ℝ) * frobNormSq ((U - V) * (U - V)) := by
    rw [h1, h2]
    have h4 : ∀ i : n, ((δ i) ^ 2) ^ 2 = (δ i) ^ 4 := fun i => by ring
    simpa [h4] using hcs
  have hstep : frobNormSq (U - V) ≤
      Real.sqrt (Fintype.card n : ℝ) * frobNorm ((U - V) * (U - V)) := by
    calc frobNormSq (U - V)
        = Real.sqrt ((frobNormSq (U - V)) ^ 2) := (Real.sqrt_sq (frobNormSq_nonneg _)).symm
      _ ≤ Real.sqrt ((Fintype.card n : ℝ) * frobNormSq ((U - V) * (U - V))) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (Fintype.card n : ℝ) * frobNorm ((U - V) * (U - V)) :=
          Real.sqrt_mul (by positivity) _
  exact hstep.trans (mul_le_mul_of_nonneg_left (powers_stormer_frobenius hU hV) (Real.sqrt_nonneg _))

/-! ### Block-Stack Merge Identity & Norm Bound (`92N` Loop 2) -/

/-- Stacked square-root matrix `R = [W_0^{1/2} ; Λ (W_1^{1/2} - W_0^{1/2})]` of size `(2r) × r`. -/
noncomputable def mergeStack {n : Type*} [Fintype n] [DecidableEq n]
    {W0 W1 : Matrix n n ℝ} (hW0 : W0.PosSemidef) (hW1 : W1.PosSemidef) (Λ : ℝ) :
    Matrix (Bool × n) n ℝ :=
  fun p j => if p.1 then Λ * (psdSqrt hW1 p.2 j - psdSqrt hW0 p.2 j) else psdSqrt hW0 p.2 j

/-- Merged PSD matrix `W' = R Rᵀ` of size `(2r) × (2r)`. -/
noncomputable def mergeMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {W0 W1 : Matrix n n ℝ} (hW0 : W0.PosSemidef) (hW1 : W1.PosSemidef) (Λ : ℝ) :
    Matrix (Bool × n) (Bool × n) ℝ :=
  mergeStack hW0 hW1 Λ * (mergeStack hW0 hW1 Λ)ᵀ

/-- Compression matrix `((1, a / Λ) ⊗ I_n)` recovering `W_a` from `mergeMatrix`. -/
noncomputable def compressMat (n : Type*) [DecidableEq n] (Λ : ℝ) (a : Bool) :
    Matrix n (Bool × n) ℝ :=
  fun i p => if i = p.2 then (if p.1 then (if a then 1 / Λ else 0) else 1) else 0

theorem mergeMatrix_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {W0 W1 : Matrix n n ℝ} (hW0 : W0.PosSemidef) (hW1 : W1.PosSemidef) (Λ : ℝ) :
    (mergeMatrix hW0 hW1 Λ).PosSemidef := by
  unfold mergeMatrix
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (mergeStack hW0 hW1 Λ)

/-- **Block-Stack Merge Compression Identity (`92N` Loop 2):**
For `Λ ≠ 0` and `a ∈ {false, true}`,
`((1, a / Λ) ⊗ I) * W' * ((1, a / Λ)ᵀ ⊗ I) = W_a`. -/
theorem compress_mergeMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {W0 W1 : Matrix n n ℝ} (hW0 : W0.PosSemidef) (hW1 : W1.PosSemidef)
    {Λ : ℝ} (hΛ : Λ ≠ 0) (a : Bool) :
    compressMat n Λ a * mergeMatrix hW0 hW1 Λ * (compressMat n Λ a)ᵀ =
      if a then W1 else W0 := by
  have hCR : compressMat n Λ a * mergeStack hW0 hW1 Λ = if a then psdSqrt hW1 else psdSqrt hW0 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [compressMat, mergeStack, Bool.false_eq_true, ↓reduceIte, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ]
    cases a <;> simp [hΛ]
  unfold mergeMatrix
  calc compressMat n Λ a * (mergeStack hW0 hW1 Λ * (mergeStack hW0 hW1 Λ)ᵀ) * (compressMat n Λ a)ᵀ
      = (compressMat n Λ a * mergeStack hW0 hW1 Λ) *
          (compressMat n Λ a * mergeStack hW0 hW1 Λ)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (if a then psdSqrt hW1 else psdSqrt hW0) * (if a then psdSqrt hW1 else psdSqrt hW0)ᵀ := by
          rw [hCR]
    _ = if a then W1 else W0 := by
          cases a <;> simp [psdSqrt_transpose_eq, psdSqrt_mul_self]

/-- **Block-Stack Merge Frobenius Norm Bound (`92N` Loop 2):**
`‖R Rᵀ‖_F = ‖Rᵀ R‖_F ≤ ‖W_0‖_F + Λ² ‖W_1 - W_0‖_F`. -/
theorem frobNorm_mergeMatrix_le {n : Type*} [Fintype n] [DecidableEq n]
    {W0 W1 : Matrix n n ℝ} (hW0 : W0.PosSemidef) (hW1 : W1.PosSemidef) (Λ : ℝ) :
    frobNorm (mergeMatrix hW0 hW1 Λ) ≤ frobNorm W0 + Λ ^ 2 * frobNorm (W1 - W0) := by
  have hRtR :
      (mergeStack hW0 hW1 Λ)ᵀ * mergeStack hW0 hW1 Λ =
        W0 + Λ ^ 2 • ((psdSqrt hW1 - psdSqrt hW0) * (psdSqrt hW1 - psdSqrt hW0)) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Matrix.transpose_apply, mergeStack, Bool.false_eq_true, ↓reduceIte,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h0 : ∑ k : n, psdSqrt hW0 k i * psdSqrt hW0 k j = W0 i j := by
      have hsq := congrArg (fun M : Matrix n n ℝ => M i j) (psdSqrt_mul_self hW0)
      rw [Matrix.mul_apply] at hsq
      rw [← hsq]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsym : psdSqrt hW0 k i = psdSqrt hW0 i k := by
        simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix n n ℝ => M i k)
          (psdSqrt_transpose_eq hW0)
      rw [hsym]
    have h1 :
        ∑ k : n, (Λ * (psdSqrt hW1 k i - psdSqrt hW0 k i)) *
            (Λ * (psdSqrt hW1 k j - psdSqrt hW0 k j)) =
          Λ ^ 2 * ((psdSqrt hW1 - psdSqrt hW0) * (psdSqrt hW1 - psdSqrt hW0)) i j := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hs1 : psdSqrt hW1 k i = psdSqrt hW1 i k := by
        simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix n n ℝ => M i k)
          (psdSqrt_transpose_eq hW1)
      have hs0 : psdSqrt hW0 k i = psdSqrt hW0 i k := by
        simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix n n ℝ => M i k)
          (psdSqrt_transpose_eq hW0)
      simp only [Matrix.sub_apply, hs1, hs0]
      ring
    rw [h0, h1, add_comm]
  calc frobNorm (mergeMatrix hW0 hW1 Λ)
      = frobNorm ((mergeStack hW0 hW1 Λ)ᵀ * mergeStack hW0 hW1 Λ) :=
        frobNorm_mul_transpose_self _
    _ = frobNorm (W0 + Λ ^ 2 • ((psdSqrt hW1 - psdSqrt hW0) * (psdSqrt hW1 - psdSqrt hW0))) := by
        rw [hRtR]
    _ ≤ frobNorm W0 +
          frobNorm (Λ ^ 2 • ((psdSqrt hW1 - psdSqrt hW0) * (psdSqrt hW1 - psdSqrt hW0))) :=
        frobNorm_add_le _ _
    _ = frobNorm W0 + Λ ^ 2 * frobNorm ((psdSqrt hW1 - psdSqrt hW0) * (psdSqrt hW1 - psdSqrt hW0)) := by
        rw [frobNorm_smul, abs_of_nonneg (sq_nonneg Λ)]
    _ ≤ frobNorm W0 + Λ ^ 2 * frobNorm (W1 - W0) := by
        gcongr
        exact powers_stormer_psdSqrt hW1 hW0

/-! ### One-Step RMS Growth Bound (`√2 + 2 Λ² / √L < 2`) & Full `m`-Step Merge Iteration -/

/-- Conditional average of a matrix family `W : (Fin L → Bool) → Matrix n n ℝ` given bit `x t = a`. -/
noncomputable def condAvgBit {L : ℕ} {n : Type*}
    (W : (Fin L → Bool) → Matrix n n ℝ) (t : Fin L) (a : Bool) : Matrix n n ℝ :=
  ((2 : ℝ) / (2 : ℝ) ^ L) • ∑ x : Fin L → Bool, if x t = a then W x else 0

theorem condAvgBit_posSemidef {L : ℕ} {n : Type*}
    {W : (Fin L → Bool) → Matrix n n ℝ} (hW : ∀ x, (W x).PosSemidef) (t : Fin L) (a : Bool) :
    (condAvgBit W t a).PosSemidef := by
  unfold condAvgBit
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  refine Matrix.posSemidef_sum Finset.univ fun x _ => ?_
  split_ifs
  · exact hW x
  · exact Matrix.PosSemidef.zero

/-- Number of `L`-bit strings with fixed coordinate `t` equal to `a` is `2^{L - 1}`
(written division-free as `2 * card = 2^L`). -/
theorem two_mul_card_bit_eq {L : ℕ} (t : Fin L) (a : Bool) :
    2 * ((Finset.univ : Finset (Fin L → Bool)).filter (fun x => x t = a)).card = 2 ^ L := by
  let flip : (Fin L → Bool) → (Fin L → Bool) := fun x => Function.update x t (!(x t))
  have hflip_invol : Function.Involutive flip := by
    intro x; funext i
    by_cases hi : i = t
    · subst hi; simp [flip]
    · simp [flip, hi]
  have hcompl :
      ((Finset.univ : Finset (Fin L → Bool)).filter (fun x => x t = a)).card =
        ((Finset.univ : Finset (Fin L → Bool)).filter (fun x => x t ≠ a)).card := by
    refine Finset.card_bij (fun x _ => flip x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [flip, hx]
    · intro x1 _ x2 _ h
      have := congrArg flip h
      rwa [hflip_invol x1, hflip_invol x2] at this
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨flip y, ?_, hflip_invol y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip, Function.update_self]
      cases hyt : y t <;> cases a <;> simp_all
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L → Bool)))
    (p := fun x => x t = a)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hadd
  have hcompl' :
      ((Finset.univ : Finset (Fin L → Bool)).filter (fun x => ¬ x t = a)).card =
        ((Finset.univ : Finset (Fin L → Bool)).filter (fun x => x t = a)).card :=
    hcompl.symm
  omega

/-- Conditioning Jensen cost 2 in mean square (`92N` Loop 2):
`‖W_a(t)‖_F² ≤ 2 * 𝔼_x[‖W(x)‖_F²]`. -/
theorem frobNormSq_condAvgBit_le {L : ℕ} {n : Type*} [Fintype n]
    (W : (Fin L → Bool) → Matrix n n ℝ) (t : Fin L) (a : Bool) :
    frobNormSq (condAvgBit W t a) ≤
      2 * ((∑ x : Fin L → Bool, frobNormSq (W x)) / (2 : ℝ) ^ L) := by
  let S := (Finset.univ : Finset (Fin L → Bool)).filter (fun x => x t = a)
  have hcard : (S.card : ℝ) = (2 : ℝ) ^ L / 2 := by
    have hnat : (2 : ℝ) * (S.card : ℝ) = (2 : ℝ) ^ L := by
      exact_mod_cast two_mul_card_bit_eq t a
    linarith
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  unfold frobNormSq condAvgBit
  have hrewrite :
      ∑ i : n, ∑ j : n,
          (((2 : ℝ) / (2 : ℝ) ^ L) • ∑ x : Fin L → Bool, if x t = a then W x else 0) i j ^ 2 ≤
        ((2 : ℝ) / (2 : ℝ) ^ L) * ∑ i : n, ∑ j : n, ∑ x ∈ S, (W x i j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hent :
        (((2 : ℝ) / (2 : ℝ) ^ L) • ∑ x : Fin L → Bool, if x t = a then W x else 0) i j =
          ((2 : ℝ) / (2 : ℝ) ^ L) * ∑ x ∈ S, W x i j := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, S]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> rfl
    rw [hent, mul_pow]
    have hcs := sum_mul_sq_le_sum_sq_mul_sum_sq S (fun _ => (1 : ℝ)) (fun x => W x i j)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hcs
    calc ((2 : ℝ) / (2 : ℝ) ^ L) ^ 2 * (∑ x ∈ S, W x i j) ^ 2
        ≤ ((2 : ℝ) / (2 : ℝ) ^ L) ^ 2 * ((2 : ℝ) ^ L / 2 * ∑ x ∈ S, (W x i j) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((2 : ℝ) / (2 : ℝ) ^ L) * ∑ x ∈ S, (W x i j) ^ 2 := by
          field_simp [h2pow.ne']
  calc ∑ i : n, ∑ j : n,
          (((2 : ℝ) / (2 : ℝ) ^ L) • ∑ x : Fin L → Bool, if x t = a then W x else 0) i j ^ 2
      ≤ ((2 : ℝ) / (2 : ℝ) ^ L) * ∑ i : n, ∑ j : n, ∑ x ∈ S, (W x i j) ^ 2 := hrewrite
    _ ≤ ((2 : ℝ) / (2 : ℝ) ^ L) * ∑ i : n, ∑ j : n, ∑ x : Fin L → Bool, (W x i j) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
    _ = 2 * ((∑ x : Fin L → Bool, ∑ i : n, ∑ j : n, (W x i j) ^ 2) / (2 : ℝ) ^ L) := by
        have hswap :
            ∑ i : n, ∑ j : n, ∑ x : Fin L → Bool, (W x i j) ^ 2 =
              ∑ x : Fin L → Bool, ∑ i : n, ∑ j : n, (W x i j) ^ 2 := by
          calc ∑ i : n, ∑ j : n, ∑ x : Fin L → Bool, (W x i j) ^ 2
              = ∑ i : n, ∑ x : Fin L → Bool, ∑ j : n, (W x i j) ^ 2 :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ x : Fin L → Bool, ∑ i : n, ∑ j : n, (W x i j) ^ 2 := Finset.sum_comm
        rw [hswap]; ring

/-- Singleton Walsh character `χ_t(x) = (-1)^{1 - x_t} ∈ {-1, 1}` on `L` bits. -/
def walshChar {L : ℕ} (t : Fin L) (x : Fin L → Bool) : ℝ :=
  if x t then 1 else -1

/-- Orthogonality of singleton Walsh characters on `{0, 1}^L`. -/
theorem sum_walshChar_mul {L : ℕ} (t t' : Fin L) :
    ∑ x : Fin L → Bool, walshChar t x * walshChar t' x =
      if t = t' then (2 : ℝ) ^ L else 0 := by
  by_cases h : t = t'
  · subst h
    rw [ite_eq_left rfl]
    have hone : ∀ x : Fin L → Bool, walshChar t x * walshChar t x = 1 := by
      intro x; unfold walshChar; cases x t <;> norm_num
    simp_rw [hone]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right h]
    let flip : (Fin L → Bool) → (Fin L → Bool) := fun x => Function.update x t (!(x t))
    have hflip_invol : Function.Involutive flip := by
      intro x; funext i
      by_cases hi : i = t
      · subst hi; simp [flip]
      · simp [flip, hi]
    have hneg :
        ∑ x : Fin L → Bool, walshChar t (flip x) * walshChar t' (flip x) =
          -∑ x : Fin L → Bool, walshChar t x * walshChar t' x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : walshChar t (flip x) = -walshChar t x := by
        unfold walshChar flip; cases x t <;> simp
      have h2 : walshChar t' (flip x) = walshChar t' x := by
        unfold walshChar flip; simp [Ne.symm h]
      rw [h1, h2]; ring
    have hsame :
        ∑ x : Fin L → Bool, walshChar t (flip x) * walshChar t' (flip x) =
          ∑ x : Fin L → Bool, walshChar t x * walshChar t' x :=
      Fintype.sum_equiv (hflip_invol.toPerm flip) _ _ (fun _ => rfl)
    linarith

/-- Bessel's inequality for singleton Walsh characters on `{0, 1}^L`:
`∑_t (𝔼_x[χ_t(x) f(x)])² ≤ 𝔼_x[f(x)²]`. -/
theorem walsh_singleton_bessel {L : ℕ} (f : (Fin L → Bool) → ℝ) :
    ∑ t : Fin L, ((∑ x : Fin L → Bool, walshChar t x * f x) / (2 : ℝ) ^ L) ^ 2 ≤
      (∑ x : Fin L → Bool, (f x) ^ 2) / (2 : ℝ) ^ L := by
  let c : Fin L → ℝ := fun t => (∑ x : Fin L → Bool, walshChar t x * f x) / (2 : ℝ) ^ L
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hnn : 0 ≤ (∑ x : Fin L → Bool, (f x - ∑ t : Fin L, c t * walshChar t x) ^ 2) / (2 : ℝ) ^ L :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) h2pow.le
  have hexpand :
      ∑ x : Fin L → Bool, (f x - ∑ t : Fin L, c t * walshChar t x) ^ 2 =
        (∑ x : Fin L → Bool, (f x) ^ 2) -
          2 * (∑ t : Fin L, c t * ∑ x : Fin L → Bool, walshChar t x * f x) +
          ∑ t : Fin L, ∑ t' : Fin L,
            c t * c t' * ∑ x : Fin L → Bool, walshChar t x * walshChar t' x := by
    have hterm : ∀ x : Fin L → Bool,
        (f x - ∑ t : Fin L, c t * walshChar t x) ^ 2 =
          (f x) ^ 2 - 2 * (∑ t : Fin L, c t * (walshChar t x * f x)) +
            ∑ t : Fin L, ∑ t' : Fin L, c t * c t' * (walshChar t x * walshChar t' x) := by
      intro x
      have hsq : (∑ t : Fin L, c t * walshChar t x) ^ 2 =
          ∑ t : Fin L, ∑ t' : Fin L, c t * c t' * (walshChar t x * walshChar t' x) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => by ring
      have hmid : (∑ t : Fin L, c t * walshChar t x) * f x =
          ∑ t : Fin L, c t * (walshChar t x * f x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => by ring
      calc (f x - ∑ t : Fin L, c t * walshChar t x) ^ 2
          = (f x) ^ 2 - 2 * ((∑ t : Fin L, c t * walshChar t x) * f x) +
              (∑ t : Fin L, c t * walshChar t x) ^ 2 := by ring
        _ = _ := by rw [hmid, hsq]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t' _ => by rw [← Finset.mul_sum]
  have hmid_val :
      ∑ t : Fin L, c t * ∑ x : Fin L → Bool, walshChar t x * f x =
        (2 : ℝ) ^ L * ∑ t : Fin L, (c t) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hc : ∑ x : Fin L → Bool, walshChar t x * f x = (2 : ℝ) ^ L * c t := by
      dsimp only [c]; field_simp [h2pow.ne']
    rw [hc]; ring
  have hquad_val :
      ∑ t : Fin L, ∑ t' : Fin L,
          c t * c t' * ∑ x : Fin L → Bool, walshChar t x * walshChar t' x =
        (2 : ℝ) ^ L * ∑ t : Fin L, (c t) ^ 2 := by
    simp_rw [sum_walshChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t]
    · simp; ring
    · intro t' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ t) h
  rw [hexpand, hmid_val, hquad_val] at hnn
  have hsimp :
      ((∑ x : Fin L → Bool, (f x) ^ 2) - 2 * ((2 : ℝ) ^ L * ∑ t : Fin L, (c t) ^ 2) +
          (2 : ℝ) ^ L * ∑ t : Fin L, (c t) ^ 2) / (2 : ℝ) ^ L =
        (∑ x : Fin L → Bool, (f x) ^ 2) / (2 : ℝ) ^ L - ∑ t : Fin L, (c t) ^ 2 := by
    field_simp [h2pow.ne']; ring
  rw [hsimp] at hnn
  linarith

/-- **Singleton Walsh Orthogonality Bound for `W_1(t) - W_0(t)` (`92N` Loop 2):**
`∑_t ‖W_1(t) - W_0(t)‖_F² ≤ 4 * 𝔼_x[‖W(x)‖_F²]`. -/
theorem sum_frobNormSq_condAvgBit_diff_le {L : ℕ} {n : Type*} [Fintype n]
    (W : (Fin L → Bool) → Matrix n n ℝ) :
    ∑ t : Fin L, frobNormSq (condAvgBit W t true - condAvgBit W t false) ≤
      4 * ((∑ x : Fin L → Bool, frobNormSq (W x)) / (2 : ℝ) ^ L) := by
  have hdiff_entry : ∀ (t : Fin L) (i j : n),
      (condAvgBit W t true - condAvgBit W t false) i j =
        2 * ((∑ x : Fin L → Bool, walshChar t x * W x i j) / (2 : ℝ) ^ L) := by
    intro t i j
    unfold condAvgBit walshChar
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    have hsub :
        (∑ x : Fin L → Bool, (if x t = true then W x else 0) i j) -
          (∑ x : Fin L → Bool, (if x t = false then W x else 0) i j) =
        ∑ x : Fin L → Bool, (if x t = true then (1 : ℝ) else -1) * W x i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases x t <;> simp
    calc (2 / (2 : ℝ) ^ L) * (∑ x : Fin L → Bool, (if x t = true then W x else 0) i j) -
          (2 / (2 : ℝ) ^ L) * (∑ x : Fin L → Bool, (if x t = false then W x else 0) i j)
        = (2 / (2 : ℝ) ^ L) *
            ((∑ x : Fin L → Bool, (if x t = true then W x else 0) i j) -
              (∑ x : Fin L → Bool, (if x t = false then W x else 0) i j)) := by ring
      _ = (2 / (2 : ℝ) ^ L) *
            ∑ x : Fin L → Bool, (if x t = true then (1 : ℝ) else -1) * W x i j := by rw [hsub]
      _ = 2 * ((∑ x : Fin L → Bool, (if x t = true then (1 : ℝ) else -1) * W x i j) /
            (2 : ℝ) ^ L) := by ring
  unfold frobNormSq
  simp_rw [hdiff_entry, mul_pow]
  have hswap1 :
      ∑ t : Fin L, ∑ i : n, ∑ j : n,
          (2 : ℝ) ^ 2 * ((∑ x : Fin L → Bool, walshChar t x * W x i j) / (2 : ℝ) ^ L) ^ 2 =
        4 * ∑ i : n, ∑ j : n, ∑ t : Fin L,
          ((∑ x : Fin L → Bool, walshChar t x * W x i j) / (2 : ℝ) ^ L) ^ 2 := by
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    simp_rw [h4, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap1]
  calc 4 * ∑ i : n, ∑ j : n, ∑ t : Fin L,
          ((∑ x : Fin L → Bool, walshChar t x * W x i j) / (2 : ℝ) ^ L) ^ 2
      ≤ 4 * ∑ i : n, ∑ j : n, (∑ x : Fin L → Bool, (W x i j) ^ 2) / (2 : ℝ) ^ L := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          walsh_singleton_bessel (fun x => W x i j)
    _ = 4 * ((∑ x : Fin L → Bool, ∑ i : n, ∑ j : n, (W x i j) ^ 2) / (2 : ℝ) ^ L) := by
        congr 1
        simp_rw [← Finset.sum_div]
        congr 1
        calc ∑ i : n, ∑ j : n, ∑ x : Fin L → Bool, (W x i j) ^ 2
            = ∑ i : n, ∑ x : Fin L → Bool, ∑ j : n, (W x i j) ^ 2 :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ x : Fin L → Bool, ∑ i : n, ∑ j : n, (W x i j) ^ 2 := Finset.sum_comm

/-- One-step merged PSD matrix at address `t : Fin L`. -/
noncomputable def oneStepMerge {L : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (W : (Fin L → Bool) → Matrix n n ℝ) (hW : ∀ x, (W x).PosSemidef) (Λ : ℝ) (t : Fin L) :
    Matrix (Bool × n) (Bool × n) ℝ :=
  mergeMatrix (condAvgBit_posSemidef hW t false) (condAvgBit_posSemidef hW t true) Λ

theorem oneStepMerge_posSemidef {L : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (W : (Fin L → Bool) → Matrix n n ℝ) (hW : ∀ x, (W x).PosSemidef) (Λ : ℝ) (t : Fin L) :
    (oneStepMerge W hW Λ t).PosSemidef :=
  mergeMatrix_posSemidef _ _ _

/-- **Per-Step RMS Growth Bound (`92N` Loop 2):**
`√(𝔼_t[‖M(t)‖_F²]) ≤ (√2 + 2 Λ² / √L) * √(𝔼_x[‖W(x)‖_F²])`. -/
theorem oneStepMerge_rms_le {L : ℕ} (hL : 1 ≤ L) {n : Type*} [Fintype n] [DecidableEq n]
    (W : (Fin L → Bool) → Matrix n n ℝ) (hW : ∀ x, (W x).PosSemidef) (Λ : ℝ) :
    Real.sqrt ((∑ t : Fin L, frobNormSq (oneStepMerge W hW Λ t)) / (L : ℝ)) ≤
      (Real.sqrt 2 + 2 * Λ ^ 2 / Real.sqrt (L : ℝ)) *
        Real.sqrt ((∑ x : Fin L → Bool, frobNormSq (W x)) / (2 : ℝ) ^ L) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let a : Fin L → ℝ := fun t => frobNorm (condAvgBit W t false)
  let b : Fin L → ℝ := fun t => Λ ^ 2 * frobNorm (condAvgBit W t true - condAvgBit W t false)
  let E : ℝ := (∑ x : Fin L → Bool, frobNormSq (W x)) / (2 : ℝ) ^ L
  have hE_nn : 0 ≤ E := div_nonneg (Finset.sum_nonneg fun x _ => frobNormSq_nonneg _) (by positivity)
  have ha_sq : (∑ t : Fin L, (a t) ^ 2) / (L : ℝ) ≤ 2 * E := by
    rw [div_le_iff₀ hLpos]
    calc ∑ t : Fin L, (a t) ^ 2
        = ∑ t : Fin L, frobNormSq (condAvgBit W t false) :=
          Finset.sum_congr rfl fun t _ => frobNorm_sq _
      _ ≤ ∑ _t : Fin L, 2 * E :=
          Finset.sum_le_sum fun t _ => frobNormSq_condAvgBit_le W t false
      _ = 2 * E * (L : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hb_sq : (∑ t : Fin L, (b t) ^ 2) / (L : ℝ) ≤ (4 * Λ ^ 4 / (L : ℝ)) * E := by
    have hsum : ∑ t : Fin L, (b t) ^ 2 ≤ Λ ^ 4 * (4 * E) := by
      have heq : ∑ t : Fin L, (b t) ^ 2 =
          Λ ^ 4 * ∑ t : Fin L, frobNormSq (condAvgBit W t true - condAvgBit W t false) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [b]; rw [mul_pow, frobNorm_sq]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (sum_frobNormSq_condAvgBit_diff_le W) (by positivity)
    calc (∑ t : Fin L, (b t) ^ 2) / (L : ℝ)
        ≤ (Λ ^ 4 * (4 * E)) / (L : ℝ) := div_le_div_of_nonneg_right hsum hLpos.le
      _ = (4 * Λ ^ 4 / (L : ℝ)) * E := by ring
  -- Minkowski's inequality on `Fin L`: `√(∑ (a+b)²) ≤ √(∑ a²) + √(∑ b²)`
  have hmink :
      Real.sqrt ((∑ t : Fin L, frobNormSq (oneStepMerge W hW Λ t)) / (L : ℝ)) ≤
        Real.sqrt ((∑ t : Fin L, (a t) ^ 2) / (L : ℝ)) +
          Real.sqrt ((∑ t : Fin L, (b t) ^ 2) / (L : ℝ)) := by
    have hpt : ∑ t : Fin L, frobNormSq (oneStepMerge W hW Λ t) ≤ ∑ t : Fin L, (a t + b t) ^ 2 := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← frobNorm_sq]
      have hle : frobNorm (oneStepMerge W hW Λ t) ≤ a t + b t :=
        frobNorm_mergeMatrix_le _ _ Λ
      exact pow_le_pow_left₀ (frobNorm_nonneg _) hle 2
    have hcs := sum_mul_sq_le_sum_sq_mul_sum_sq (Finset.univ : Finset (Fin L)) a b
    have hcs_sqrt : ∑ t : Fin L, a t * b t ≤
        Real.sqrt (∑ t : Fin L, (a t) ^ 2) * Real.sqrt (∑ t : Fin L, (b t) ^ 2) := by
      have ha_nn : 0 ≤ ∑ t : Fin L, (a t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hb_nn : 0 ≤ ∑ t : Fin L, (b t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ∑ t : Fin L, a t * b t
          ≤ |∑ t : Fin L, a t * b t| := le_abs_self _
        _ = Real.sqrt ((∑ t : Fin L, a t * b t) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((∑ t : Fin L, (a t) ^ 2) * (∑ t : Fin L, (b t) ^ 2)) :=
            Real.sqrt_le_sqrt hcs
        _ = Real.sqrt (∑ t : Fin L, (a t) ^ 2) * Real.sqrt (∑ t : Fin L, (b t) ^ 2) :=
            Real.sqrt_mul ha_nn _
    have hsum_ab : ∑ t : Fin L, (a t + b t) ^ 2 ≤
        (Real.sqrt (∑ t : Fin L, (a t) ^ 2) + Real.sqrt (∑ t : Fin L, (b t) ^ 2)) ^ 2 := by
      have hexp : ∑ t : Fin L, (a t + b t) ^ 2 =
          (∑ t : Fin L, (a t) ^ 2) + 2 * (∑ t : Fin L, a t * b t) + (∑ t : Fin L, (b t) ^ 2) := by
        have h1 : ∀ t, (a t + b t) ^ 2 = (a t) ^ 2 + 2 * (a t * b t) + (b t) ^ 2 := fun _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      linarith
    have hdiv_le :
        (∑ t : Fin L, frobNormSq (oneStepMerge W hW Λ t)) / (L : ℝ) ≤
          (Real.sqrt ((∑ t : Fin L, (a t) ^ 2) / (L : ℝ)) +
            Real.sqrt ((∑ t : Fin L, (b t) ^ 2) / (L : ℝ))) ^ 2 := by
      have hrhs_eq :
          (Real.sqrt ((∑ t : Fin L, (a t) ^ 2) / (L : ℝ)) +
            Real.sqrt ((∑ t : Fin L, (b t) ^ 2) / (L : ℝ))) ^ 2 =
          (Real.sqrt (∑ t : Fin L, (a t) ^ 2) + Real.sqrt (∑ t : Fin L, (b t) ^ 2)) ^ 2 / (L : ℝ) := by
        rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          ← add_div, div_pow, Real.sq_sqrt hLpos.le]
      rw [hrhs_eq]
      exact div_le_div_of_nonneg_right (hpt.trans hsum_ab) hLpos.le
    calc Real.sqrt ((∑ t : Fin L, frobNormSq (oneStepMerge W hW Λ t)) / (L : ℝ))
        ≤ Real.sqrt ((Real.sqrt ((∑ t : Fin L, (a t) ^ 2) / (L : ℝ)) +
            Real.sqrt ((∑ t : Fin L, (b t) ^ 2) / (L : ℝ))) ^ 2) := Real.sqrt_le_sqrt hdiv_le
      _ = Real.sqrt ((∑ t : Fin L, (a t) ^ 2) / (L : ℝ)) +
            Real.sqrt ((∑ t : Fin L, (b t) ^ 2) / (L : ℝ)) :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h1 : Real.sqrt ((∑ t : Fin L, (a t) ^ 2) / (L : ℝ)) ≤ Real.sqrt 2 * Real.sqrt E := by
    calc Real.sqrt ((∑ t : Fin L, (a t) ^ 2) / (L : ℝ))
        ≤ Real.sqrt (2 * E) := Real.sqrt_le_sqrt ha_sq
      _ = Real.sqrt 2 * Real.sqrt E := Real.sqrt_mul (by norm_num) E
  have h2 : Real.sqrt ((∑ t : Fin L, (b t) ^ 2) / (L : ℝ)) ≤
      (2 * Λ ^ 2 / Real.sqrt (L : ℝ)) * Real.sqrt E := by
    have hcoeff : Real.sqrt (4 * Λ ^ 4 / (L : ℝ)) = 2 * Λ ^ 2 / Real.sqrt (L : ℝ) := by
      rw [Real.sqrt_div (by positivity), show (4 : ℝ) * Λ ^ 4 = (2 * Λ ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    calc Real.sqrt ((∑ t : Fin L, (b t) ^ 2) / (L : ℝ))
        ≤ Real.sqrt ((4 * Λ ^ 4 / (L : ℝ)) * E) := Real.sqrt_le_sqrt hb_sq
      _ = Real.sqrt (4 * Λ ^ 4 / (L : ℝ)) * Real.sqrt E := Real.sqrt_mul (by positivity) E
      _ = (2 * Λ ^ 2 / Real.sqrt (L : ℝ)) * Real.sqrt E := by rw [hcoeff]
  linarith

/-- Numerical per-step RMS growth constant `< 2` when `L = 16 Λ⁴` (`92N` Loop 2). -/
theorem rms_growth_factor_lt_two {Λ : ℝ} (hΛ : 0 < Λ) :
    Real.sqrt 2 + 2 * Λ ^ 2 / Real.sqrt (16 * Λ ^ 4) < 2 := by
  have hsq : Real.sqrt (16 * Λ ^ 4) = 4 * Λ ^ 2 := by
    rw [show (16 : ℝ) * Λ ^ 4 = (4 * Λ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsq]
  have hhalf : 2 * Λ ^ 2 / (4 * Λ ^ 2) = 1 / 2 := by
    have hne : Λ ^ 2 ≠ 0 := by positivity
    field_simp [hne]; ring
  rw [hhalf]
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    have hlt : (2 : ℝ) < (3 / 2) ^ 2 := by norm_num
    calc Real.sqrt 2 < Real.sqrt ((3 / 2) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hlt
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  linarith

/-- Squared per-step RMS bound `< 4` when `L = 16 * Λ_nat ^ 4` (`1 ≤ Λ_nat`). -/
theorem oneStepMerge_mean_sq_le_four {Λ_nat : ℕ} (hΛ : 1 ≤ Λ_nat)
    {n : Type*} [Fintype n] [DecidableEq n]
    (W : (Fin (16 * Λ_nat ^ 4) → Bool) → Matrix n n ℝ) (hW : ∀ x, (W x).PosSemidef) :
    (∑ t : Fin (16 * Λ_nat ^ 4), frobNormSq (oneStepMerge W hW (Λ_nat : ℝ) t)) /
        ((16 * Λ_nat ^ 4 : ℕ) : ℝ) ≤
      4 * ((∑ x : Fin (16 * Λ_nat ^ 4) → Bool, frobNormSq (W x)) /
        (2 : ℝ) ^ (16 * Λ_nat ^ 4)) := by
  have hL : 1 ≤ 16 * Λ_nat ^ 4 := by
    have : 1 ≤ Λ_nat ^ 4 := Nat.one_le_pow 4 Λ_nat (by omega)
    omega
  have hrms := oneStepMerge_rms_le hL W hW (Λ_nat : ℝ)
  have hΛpos : (0 : ℝ) < (Λ_nat : ℝ) := by exact_mod_cast (show 0 < Λ_nat by omega)
  have hfac := rms_growth_factor_lt_two hΛpos
  have hcast : ((16 * Λ_nat ^ 4 : ℕ) : ℝ) = 16 * (Λ_nat : ℝ) ^ 4 := by push_cast; ring
  rw [hcast] at hrms ⊢
  have hE_nn : 0 ≤ (∑ x : Fin (16 * Λ_nat ^ 4) → Bool, frobNormSq (W x)) /
      (2 : ℝ) ^ (16 * Λ_nat ^ 4) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) (by positivity)
  have hbound :
      Real.sqrt ((∑ t : Fin (16 * Λ_nat ^ 4), frobNormSq (oneStepMerge W hW (Λ_nat : ℝ) t)) /
          (16 * (Λ_nat : ℝ) ^ 4)) ≤
        2 * Real.sqrt ((∑ x : Fin (16 * Λ_nat ^ 4) → Bool, frobNormSq (W x)) /
          (2 : ℝ) ^ (16 * Λ_nat ^ 4)) :=
    hrms.trans (mul_le_mul_of_nonneg_right hfac.le (Real.sqrt_nonneg _))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound 2
  rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) (by positivity)),
    mul_pow, Real.sq_sqrt hE_nn] at hsq
  norm_num at hsq
  exact hsq

/-- Equivalence `((Fin k → Bool) × (Bool × n)) ≃ ((Fin (k + 1) → Bool) × n)` via `Fin.cons`. -/
def mergeStepEquiv (k : ℕ) (n : Type*) :
    (Fin k → Bool) × (Bool × n) ≃ (Fin (k + 1) → Bool) × n where
  toFun p := (Fin.cons p.2.1 p.1, p.2.2)
  invFun q := (fun i => q.1 i.succ, (q.1 0, q.2))
  left_inv p := by
    rcases p with ⟨S, b, i⟩
    ext <;> simp
  right_inv q := by
    rcases q with ⟨S, i⟩
    apply Prod.ext
    · funext j
      refine Fin.cases ?_ ?_ j <;> simp
    · rfl

/-- Equivalence `α × (Fin k → α) ≃ (Fin (k + 1) → α)` via `Fin.cons`. -/
def finConsEquiv (α : Type*) (k : ℕ) : α × (Fin k → α) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by
    rcases p with ⟨a, f⟩
    apply Prod.ext
    · simp
    · funext i; simp
  right_inv f := by
    funext j
    refine Fin.cases ?_ ?_ j <;> simp

/-- Full `k`-step iterated square-root merge `iterMerge L Λ A hA t` of size `(2^k r) × (2^k r)`. -/
noncomputable def iterMerge :
    {k : ℕ} → {n : Type} → [Fintype n] → [DecidableEq n] →
    (L : ℕ) → (Λ : ℝ) →
    (A : (Fin k → Fin L → Bool) → Matrix n n ℝ) →
    (∀ x, (A x).PosSemidef) →
    (Fin k → Fin L) →
    Matrix ((Fin k → Bool) × n) ((Fin k → Bool) × n) ℝ
  | 0, _, _, _, _, _, A, _, _ =>
      (A Fin.elim0).submatrix Prod.snd Prod.snd
  | k + 1, n, _, _, L, Λ, A, hA, t =>
      let M₁ : (Fin k → Fin L → Bool) → Matrix (Bool × n) (Bool × n) ℝ :=
        fun x' => oneStepMerge (fun x₀ => A (Fin.cons x₀ x')) (fun _ => hA _) Λ (t 0)
      let hM₁ : ∀ x', (M₁ x').PosSemidef := fun _ => oneStepMerge_posSemidef _ _ _ _
      (iterMerge L Λ M₁ hM₁ (fun i => t i.succ)).submatrix
        (mergeStepEquiv k n).symm (mergeStepEquiv k n).symm

theorem iterMerge_posSemidef :
    ∀ {k : ℕ} {n : Type} [Fintype n] [DecidableEq n]
      (L : ℕ) (Λ : ℝ)
      (A : (Fin k → Fin L → Bool) → Matrix n n ℝ)
      (hA : ∀ x, (A x).PosSemidef)
      (t : Fin k → Fin L),
      (iterMerge L Λ A hA t).PosSemidef
  | 0, _, _, _, _, _, A, hA, _ =>
      (hA Fin.elim0).submatrix Prod.snd
  | k + 1, n, _, _, L, Λ, A, hA, t => by
      dsimp only [iterMerge]
      exact (iterMerge_posSemidef L Λ _ _ _).submatrix (mergeStepEquiv k n).symm

/-- **Full `k`-Step Mean-Square Frobenius Growth Bound (`92N` Loop 2):**
For `L = 16 Λ⁴`, `𝔼_t[‖W^{(k)}(t)‖_F²] ≤ 4^k * 𝔼_x[‖A(x)‖_F²]`. -/
theorem iterMerge_mean_sq_le :
    ∀ {k : ℕ} {n : Type} [Fintype n] [DecidableEq n]
      {Λ_nat : ℕ} (_hΛ : 1 ≤ Λ_nat)
      (A : (Fin k → Fin (16 * Λ_nat ^ 4) → Bool) → Matrix n n ℝ)
      (hA : ∀ x, (A x).PosSemidef),
      (∑ t : Fin k → Fin (16 * Λ_nat ^ 4),
          frobNormSq (iterMerge (16 * Λ_nat ^ 4) (Λ_nat : ℝ) A hA t)) /
          (((16 * Λ_nat ^ 4 : ℕ) : ℝ) ^ k) ≤
        (4 : ℝ) ^ k *
          ((∑ x : Fin k → Fin (16 * Λ_nat ^ 4) → Bool, frobNormSq (A x)) /
            ((2 : ℝ) ^ (k * (16 * Λ_nat ^ 4))))
  | 0, n, _, _, Λ_nat, _, A, hA => by
      simp only [pow_zero, div_one, zero_mul, one_mul]
      let e0 : (Fin 0 → Bool) × n ≃ n :=
        { toFun := Prod.snd
          invFun := fun i => (Fin.elim0, i)
          left_inv := fun p => by
            rcases p with ⟨S, i⟩
            exact Prod.ext (funext fun j => Fin.elim0 j) rfl
          right_inv := fun _ => rfl }
      have hsub : frobNormSq ((A Fin.elim0).submatrix e0 e0) = frobNormSq (A Fin.elim0) :=
        frobNormSq_submatrix_equiv e0 e0 (A Fin.elim0)
      have hsumt : ∑ t : Fin 0 → Fin (16 * Λ_nat ^ 4),
          frobNormSq (iterMerge (16 * Λ_nat ^ 4) (Λ_nat : ℝ) A hA t) =
          frobNormSq (A Fin.elim0) := by
        rw [Fintype.sum_unique]
        exact hsub
      have hsumx : ∑ x : Fin 0 → Fin (16 * Λ_nat ^ 4) → Bool, frobNormSq (A x) =
          frobNormSq (A Fin.elim0) := by
        rw [Fintype.sum_unique]
        congr 1
      rw [hsumt, hsumx]
  | k + 1, n, _, _, Λ_nat, hΛ, A, hA => by
      let L := 16 * Λ_nat ^ 4
      have hLpos : (0 : ℝ) < (L : ℝ) := by
        have : 1 ≤ Λ_nat ^ 4 := Nat.one_le_pow 4 Λ_nat (by omega)
        exact_mod_cast (show 0 < L by omega)
      let eT : Fin L × (Fin k → Fin L) ≃ (Fin (k + 1) → Fin L) := finConsEquiv (Fin L) k
      let eX : (Fin L → Bool) × (Fin k → Fin L → Bool) ≃ (Fin (k + 1) → Fin L → Bool) :=
        finConsEquiv (Fin L → Bool) k
      have hsplitT :
          ∑ t : Fin (k + 1) → Fin L, frobNormSq (iterMerge L (Λ_nat : ℝ) A hA t) =
            ∑ t₀ : Fin L, ∑ t' : Fin k → Fin L,
              frobNormSq (iterMerge L (Λ_nat : ℝ)
                (fun x' => oneStepMerge (fun x₀ => A (Fin.cons x₀ x')) (fun _ => hA _) (Λ_nat : ℝ) t₀)
                (fun _ => oneStepMerge_posSemidef _ _ _ _) t') := by
        rw [← eT.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t' _ => ?_
        dsimp only [iterMerge, eT, finConsEquiv, Equiv.coe_fn_mk]
        rw [frobNormSq_submatrix_equiv (mergeStepEquiv k n).symm (mergeStepEquiv k n).symm]
        simp only [Fin.cons_succ]
        congr 1
      have hsplitX :
          ∑ x : Fin (k + 1) → Fin L → Bool, frobNormSq (A x) =
            ∑ x' : Fin k → Fin L → Bool, ∑ x₀ : Fin L → Bool, frobNormSq (A (Fin.cons x₀ x')) := by
        rw [← eX.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        rfl
      change (∑ t : Fin (k + 1) → Fin L, frobNormSq (iterMerge L (Λ_nat : ℝ) A hA t)) / ((L : ℝ) ^ (k + 1)) ≤
        (4 : ℝ) ^ (k + 1) * ((∑ x : Fin (k + 1) → Fin L → Bool, frobNormSq (A x)) / ((2 : ℝ) ^ ((k + 1) * L)))
      rw [hsplitT, hsplitX]
      have hih : ∀ t₀ : Fin L,
          (∑ t' : Fin k → Fin L,
              frobNormSq (iterMerge L (Λ_nat : ℝ)
                (fun x' => oneStepMerge (fun x₀ => A (Fin.cons x₀ x')) (fun _ => hA _) (Λ_nat : ℝ) t₀)
                (fun _ => oneStepMerge_posSemidef _ _ _ _) t')) / ((L : ℝ) ^ k) ≤
            (4 : ℝ) ^ k *
              ((∑ x' : Fin k → Fin L → Bool,
                  frobNormSq (oneStepMerge (fun x₀ => A (Fin.cons x₀ x')) (fun _ => hA _) (Λ_nat : ℝ) t₀)) /
                ((2 : ℝ) ^ (k * L))) :=
        fun t₀ => iterMerge_mean_sq_le hΛ _ _
      calc (∑ t₀ : Fin L, ∑ t' : Fin k → Fin L,
              frobNormSq (iterMerge L (Λ_nat : ℝ)
                (fun x' => oneStepMerge (fun x₀ => A (Fin.cons x₀ x')) (fun _ => hA _) (Λ_nat : ℝ) t₀)
                (fun _ => oneStepMerge_posSemidef _ _ _ _) t')) / ((L : ℝ) ^ (k + 1))
          = (∑ t₀ : Fin L,
              (∑ t' : Fin k → Fin L,
                frobNormSq (iterMerge L (Λ_nat : ℝ)
                  (fun x' => oneStepMerge (fun x₀ => A (Fin.cons x₀ x')) (fun _ => hA _) (Λ_nat : ℝ) t₀)
                  (fun _ => oneStepMerge_posSemidef _ _ _ _) t')) / ((L : ℝ) ^ k)) / (L : ℝ) := by
              rw [pow_succ (L : ℝ) k, ← div_div, Finset.sum_div]
        _ ≤ (∑ t₀ : Fin L,
              (4 : ℝ) ^ k *
                ((∑ x' : Fin k → Fin L → Bool,
                    frobNormSq (oneStepMerge (fun x₀ => A (Fin.cons x₀ x')) (fun _ => hA _) (Λ_nat : ℝ) t₀)) /
                  ((2 : ℝ) ^ (k * L)))) / (L : ℝ) := by
              exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun t₀ _ => hih t₀) hLpos.le
        _ = (4 : ℝ) ^ k *
              ((∑ x' : Fin k → Fin L → Bool,
                  (∑ t₀ : Fin L,
                    frobNormSq (oneStepMerge (fun x₀ => A (Fin.cons x₀ x')) (fun _ => hA _) (Λ_nat : ℝ) t₀)) /
                  (L : ℝ)) / ((2 : ℝ) ^ (k * L))) := by
              rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
              conv_rhs => rw [← Finset.sum_div]
              ring
        _ ≤ (4 : ℝ) ^ k *
              ((∑ x' : Fin k → Fin L → Bool,
                  4 * ((∑ x₀ : Fin L → Bool, frobNormSq (A (Fin.cons x₀ x'))) / (2 : ℝ) ^ L)) /
                ((2 : ℝ) ^ (k * L))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              refine Finset.sum_le_sum fun x' _ => ?_
              exact oneStepMerge_mean_sq_le_four hΛ (fun x₀ => A (Fin.cons x₀ x')) (fun _ => hA _)
        _ = (4 : ℝ) ^ (k + 1) *
              ((∑ x' : Fin k → Fin L → Bool, ∑ x₀ : Fin L → Bool, frobNormSq (A (Fin.cons x₀ x'))) /
                ((2 : ℝ) ^ ((k + 1) * L))) := by
              rw [← Finset.mul_sum, ← Finset.sum_div, pow_succ (4 : ℝ) k,
                show (k + 1) * L = k * L + L by ring, pow_add]
              ring

/-- Kronecker compression vector `v(z)(S) = Λ^{-|S|} 1_{S ⊆ z}` on `S : Fin k → Bool`. -/
noncomputable def kronCompressVec (k : ℕ) (Λ : ℝ) (z : Fin k → Bool) (S : Fin k → Bool) : ℝ :=
  ∏ i : Fin k, if S i then (if z i then 1 / Λ else 0) else 1

/-- Kronecker compression matrix `(v(z) ⊗ I_n)` of size `n × ((Fin k → Bool) × n)`. -/
noncomputable def kronCompressMat (k : ℕ) (n : Type*) [DecidableEq n] (Λ : ℝ) (z : Fin k → Bool) :
    Matrix n ((Fin k → Bool) × n) ℝ :=
  fun i p => if i = p.2 then kronCompressVec k Λ z p.1 else 0

/-- Exact fiber conditional average of `A(x)` over uniform `x` conditioned on `∀ i, x i (t i) = z i`. -/
noncomputable def fiberAvg (k L : ℕ) {n : Type*}
    (A : (Fin k → Fin L → Bool) → Matrix n n ℝ)
    (t : Fin k → Fin L) (z : Fin k → Bool) : Matrix n n ℝ :=
  ((2 : ℝ) ^ k / (2 : ℝ) ^ (k * L)) •
    ∑ x : Fin k → Fin L → Bool, if (∀ i : Fin k, x i (t i) = z i) then A x else 0

/-- **Exact Iterated Compression Identity (`92N` Loop 2):**
Repeated compression of `iterMerge L Λ A hA t` by `v(z) ⊗ I_n` commutes with all remaining
averages and recovers `fiberAvg k L A t z` exactly! -/
theorem iterMerge_compress_eq_fiberAvg :
    ∀ {k : ℕ} {n : Type} [Fintype n] [DecidableEq n]
      (L : ℕ) {Λ : ℝ} (_ : Λ ≠ 0)
      (A : (Fin k → Fin L → Bool) → Matrix n n ℝ)
      (hA : ∀ x, (A x).PosSemidef)
      (t : Fin k → Fin L) (z : Fin k → Bool),
      kronCompressMat k n Λ z * iterMerge L Λ A hA t * (kronCompressMat k n Λ z)ᵀ =
        fiberAvg k L A t z
  | 0, n, _, _, L, Λ, _, A, _, t, z => by
      have hfib : fiberAvg 0 L A t z = A Fin.elim0 := by
        unfold fiberAvg
        rw [pow_zero, zero_mul, pow_zero, div_one, one_smul, Fintype.sum_unique]
        split_ifs with h
        · exact congrArg A (funext fun i => Fin.elim0 i)
        · exact absurd (fun i => Fin.elim0 i) h
      rw [hfib]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, kronCompressMat, kronCompressVec,
        iterMerge, Matrix.submatrix_apply, Fin.prod_univ_zero]
      rw [Fintype.sum_prod_type, Fintype.sum_unique]
      have hinner : ∀ x : n,
          (∑ p : (Fin 0 → Bool) × n,
            (if i = p.2 then (1 : ℝ) else 0) * A Fin.elim0 p.2 x) = A Fin.elim0 i x := by
        intro x
        rw [Fintype.sum_prod_type, Fintype.sum_unique]
        simp
      simp_rw [hinner]
      simp
  | k + 1, n, _, _, L, Λ, hΛ, A, hA, t, z => by
      let M₁ : (Fin k → Fin L → Bool) → Matrix (Bool × n) (Bool × n) ℝ :=
        fun x' => oneStepMerge (fun x₀ => A (Fin.cons x₀ x')) (fun _ => hA _) Λ (t 0)
      have hM₁ : ∀ x', (M₁ x').PosSemidef := fun _ => oneStepMerge_posSemidef _ _ _ _
      let Wk := iterMerge L Λ M₁ hM₁ (fun i => t i.succ)
      let e := mergeStepEquiv k n
      have hC_factor :
          kronCompressMat (k + 1) n Λ z *
              (Wk.submatrix e.symm e.symm) *
              (kronCompressMat (k + 1) n Λ z)ᵀ =
            compressMat n Λ (z 0) *
              (kronCompressMat k (Bool × n) Λ (fun i => z i.succ) * Wk *
                (kronCompressMat k (Bool × n) Λ (fun i => z i.succ))ᵀ) *
              (compressMat n Λ (z 0))ᵀ := by
        let C := compressMat n Λ (z 0) * kronCompressMat k (Bool × n) Λ (fun i => z i.succ)
        have hleft : ∀ (i : n) (q : (Fin k → Bool) × (Bool × n)),
            kronCompressMat (k + 1) n Λ z i (e q) = C i q := by
          intro i q
          rcases q with ⟨S', b, j⟩
          dsimp only [C]
          rw [Matrix.mul_apply]
          simp only [kronCompressMat, compressMat, e, mergeStepEquiv, Equiv.coe_fn_mk,
            kronCompressVec, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
          rw [Fintype.sum_prod_type]
          have hsum :
              ∑ c : Bool, ∑ r : n,
                  (if i = r then (if c then (if z 0 then 1 / Λ else 0) else 1) else 0) *
                    (if (c, r) = (b, j) then
                      ∏ x : Fin k, if S' x then (if z x.succ then 1 / Λ else 0) else 1 else 0) =
                (if i = j then (if b then (if z 0 then 1 / Λ else 0) else 1) else 0) *
                  (∏ x : Fin k, if S' x then (if z x.succ then 1 / Λ else 0) else 1) := by
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single j]
              · simp
              · intro r _ hr; simp [hr]
              · intro h; exact absurd (Finset.mem_univ j) h
            · intro c _ hc
              refine Finset.sum_eq_zero fun r _ => ?_
              have hne : (c, r) ≠ (b, j) := fun h => hc (congrArg Prod.fst h)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ b) h
          rw [hsum]
          split_ifs <;> ring
        have hsub :
            kronCompressMat (k + 1) n Λ z * (Wk.submatrix e.symm e.symm) *
                (kronCompressMat (k + 1) n Λ z)ᵀ = C * Wk * Cᵀ := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [e.symm_apply_apply, ← e.sum_comp, hleft j p]
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [e.symm_apply_apply, hleft i q]
        rw [hsub]
        dsimp only [C]
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      dsimp only [iterMerge]
      rw [hC_factor]
      rw [iterMerge_compress_eq_fiberAvg L hΛ M₁ hM₁ (fun i => t i.succ) (fun i => z i.succ)]
      unfold fiberAvg
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      have hcomm :
          ∑ x' : Fin k → Fin L → Bool,
              compressMat n Λ (z 0) *
                (if ∀ i : Fin k, x' i (t i.succ) = z i.succ then M₁ x' else 0) *
                (compressMat n Λ (z 0))ᵀ =
            ∑ x' : Fin k → Fin L → Bool,
              if ∀ i : Fin k, x' i (t i.succ) = z i.succ then
                condAvgBit (fun x₀ => A (Fin.cons x₀ x')) (t 0) (z 0)
              else 0 := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        split_ifs
        · have hc := compress_mergeMatrix
            (condAvgBit_posSemidef (W := fun x₀ => A (Fin.cons x₀ x')) (fun _ => hA _) (t 0) false)
            (condAvgBit_posSemidef (W := fun x₀ => A (Fin.cons x₀ x')) (fun _ => hA _) (t 0) true)
            hΛ (z 0)
          cases hz0 : z 0
          · simpa [M₁, oneStepMerge, hz0] using hc
          · simpa [M₁, oneStepMerge, hz0] using hc
        · simp
      rw [hcomm]
      let eX : (Fin L → Bool) × (Fin k → Fin L → Bool) ≃ (Fin (k + 1) → Fin L → Bool) :=
        finConsEquiv (Fin L → Bool) k
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
      rw [← eX.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      have hfactor_pow :
          ((2 : ℝ) ^ k / (2 : ℝ) ^ (k * L)) * ((2 : ℝ) / (2 : ℝ) ^ L) =
            (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ ((k + 1) * L) := by
        rw [pow_succ, add_mul, one_mul, pow_add]; ring
      rw [← hfactor_pow, mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x' _ => ?_
      by_cases hx' : ∀ i : Fin k, x' i (t i.succ) = z i.succ
      · rw [ite_eq_left hx']
        unfold condAvgBit
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun x₀ _ => ?_
        have hiff : (∀ a : Fin (k + 1), eX (x₀, x') a (t a) = z a) ↔ x₀ (t 0) = z 0 := by
          constructor
          · intro h; simpa [eX, finConsEquiv] using h 0
          · intro h0 a
            refine Fin.cases ?_ ?_ a
            · simpa [eX, finConsEquiv] using h0
            · intro b; simpa [eX, finConsEquiv] using hx' b
        by_cases hx0 : x₀ (t 0) = z 0
        · rw [ite_eq_left hx0, ite_eq_left (hiff.mpr hx0)]
          rfl
        · rw [ite_eq_right hx0, ite_eq_right (mt hiff.mp hx0), Matrix.zero_apply]
      · rw [ite_eq_right hx', Matrix.zero_apply]
        symm
        rw [mul_eq_zero]
        right
        refine Finset.sum_eq_zero fun x₀ _ => ?_
        have hnot : ¬ ∀ a : Fin (k + 1), eX (x₀, x') a (t a) = z a := by
          intro h
          apply hx'
          intro b
          simpa [eX, finConsEquiv] using h b.succ
        rw [ite_eq_right hnot, Matrix.zero_apply]

/-! ### Max-Determinant Trace Normalization (`92N` Loop 2) -/

/-- If a real PSD matrix `M` has a zero diagonal entry `M i i = 0`, its entire `i`-th row
and `i`-th column vanish. -/
theorem posSemidef_row_col_zero_of_diag_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) {i : n} (hi : M i i = 0) (j : n) :
    M i j = 0 ∧ M j i = 0 := by
  have hsym : M j i = M i j := by
    simpa [Matrix.transpose_apply] using congrArg (fun A : Matrix n n ℝ => A i j)
      (posSemidef_transpose_eq hM)
  suffices h : M i j = 0 by exact ⟨h, hsym.trans h⟩
  by_contra hne
  -- Test quadratic form on `v = e_j + t * e_i` for `t = -(M j j + 1) / (2 * M i j)`
  let t : ℝ := -(M j j + 1) / (2 * M i j)
  let v : n →₀ ℝ := Finsupp.single j 1 + Finsupp.single i t
  have hq : 0 ≤ v.sum fun a va => v.sum fun b vb => star va * M a b * vb := hM.2 v
  have hq_eq : (v.sum fun a va => v.sum fun b vb => star va * M a b * vb) =
      M j j + 2 * t * M i j + t ^ 2 * M i i := by
    have h1 : ∀ a : n, (v.sum fun b vb => star (v a) * M a b * vb) =
        v a * M a j + v a * M a i * t := by
      intro a
      rw [Finsupp.sum_fintype _ _ (by intro b; simp)]
      have hv : ∀ b : n, v b = (if b = j then 1 else 0) + (if b = i then t else 0) := by
        intro b; simp [v, Finsupp.single_apply, eq_comm]
      have hterm : ∀ b : n, star (v a) * M a b * v b =
          (if b = j then v a * M a j else 0) + (if b = i then v a * M a i * t else 0) := by
        intro b
        rw [star_trivial, hv b]
        by_cases hbj : b = j <;> by_cases hbi : b = i
        · subst hbj; subst hbi; simp; ring
        · subst hbj; simp [hbi]
        · subst hbi; simp [hbj]
        · simp [hbj, hbi]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    rw [Finsupp.sum_fintype _ _ (by intro a; simp)]
    simp_rw [h1]
    have hv : ∀ a : n, v a = (if a = j then 1 else 0) + (if a = i then t else 0) := by
      intro a; simp [v, Finsupp.single_apply, eq_comm]
    have hterm2 : ∀ a : n, v a * M a j + v a * M a i * t =
        (if a = j then M j j + M j i * t else 0) +
          (if a = i then t * M i j + t * M i i * t else 0) := by
      intro a
      rw [hv a]
      by_cases haj : a = j <;> by_cases hai : a = i
      · subst haj; subst hai; simp; ring
      · subst haj; simp [hai]
      · subst hai; simp [haj]
      · simp [haj, hai]
    simp_rw [hterm2, Finset.sum_add_distrib]
    simp [hsym]
    ring
  rw [hq_eq, hi] at hq
  have hcalc : M j j + 2 * t * M i j + t ^ 2 * 0 = -1 := by
    dsimp only [t]
    field_simp [hne]
    ring
  linarith

/-- Elementary lower bound `exp (x - 2 x²) ≤ 1 + x` for `x ≥ -1 / 2` (used in the
calculus-free max-determinant trace bound). -/
theorem exp_sub_two_sq_le_one_add {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ x) :
    Real.exp (x - 2 * x ^ 2) ≤ 1 + x := by
  have hq_pos : 0 < 1 - x + 2 * x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 4)]
  have h1 : 1 - x + 2 * x ^ 2 ≤ Real.exp (-(x - 2 * x ^ 2)) := by
    have := Real.add_one_le_exp (-x + 2 * x ^ 2)
    have heq : -(x - 2 * x ^ 2) = -x + 2 * x ^ 2 := by ring
    rw [heq]; linarith
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (x - 2 * x ^ 2) := Real.exp_pos _
  have hprod : Real.exp (x - 2 * x ^ 2) * (1 - x + 2 * x ^ 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 hexp_pos.le
    rwa [mul_inv_cancel₀ hexp_pos.ne'] at this
  have hdom : 1 ≤ (1 + x) * (1 - x + 2 * x ^ 2) := by
    have : (1 + x) * (1 - x + 2 * x ^ 2) = 1 + x ^ 2 * (1 + 2 * x) := by ring
    rw [this]
    have : 0 ≤ x ^ 2 * (1 + 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    linarith
  have hle : Real.exp (x - 2 * x ^ 2) * (1 - x + 2 * x ^ 2) ≤ (1 + x) * (1 - x + 2 * x ^ 2) :=
    hprod.trans hdom
  exact le_of_mul_le_mul_right hle hq_pos

/-- **Calculus-Free Log-Det Trace Bound:**
If `μ : K → ℝ` satisfies `∏ i, (1 + t * (μ i - 1)) ≤ 1` for all `t ∈ [0, 1]`, then
`∑ i, μ i ≤ Fintype.card K`. -/
theorem sum_le_card_of_prod_one_add_le_one {K : Type*} [Fintype K] (μ : K → ℝ)
    (hprod : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∏ i : K, (1 + t * (μ i - 1)) ≤ 1) :
    ∑ i : K, μ i ≤ (Fintype.card K : ℝ) := by
  by_contra hgt
  push Not at hgt
  let S : ℝ := ∑ i : K, (μ i - 1)
  have hS_pos : 0 < S := by
    dsimp only [S]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  let Q : ℝ := ∑ i : K, (μ i - 1) ^ 2
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let M : ℝ := ∑ i : K, |μ i - 1|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Choose `t > 0` small enough that `t ≤ 1`, `t * M ≤ 1/2`, and `2 * t * Q < S`
  let D : ℝ := 1 + 2 * M + 4 * Q / S
  have hD_pos : 0 < D := by
    have : 0 ≤ 4 * Q / S := div_nonneg (by linarith) hS_pos.le
    dsimp only [D]; linarith
  let t : ℝ := 1 / D
  have ht_pos : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := by
    dsimp only [t, D]
    rw [div_le_one hD_pos]
    have : 0 ≤ 4 * Q / S := div_nonneg (by linarith) hS_pos.le
    linarith
  have hterm_ge : ∀ i : K, -(1 / 2 : ℝ) ≤ t * (μ i - 1) := by
    intro i
    have hi : |μ i - 1| ≤ M :=
      Finset.single_le_sum (fun j _ => abs_nonneg (μ j - 1)) (Finset.mem_univ i)
    have hmul : t * |μ i - 1| ≤ 1 / 2 := by
      have h1 : t * |μ i - 1| ≤ t * M := mul_le_mul_of_nonneg_left hi ht_pos.le
      have h2 : t * M ≤ 1 / 2 := by
        dsimp only [t]
        rw [one_div_mul_eq_div, div_le_iff₀ hD_pos]
        dsimp only [D]
        have : 0 ≤ 4 * Q / S := div_nonneg (by linarith) hS_pos.le
        linarith
      exact h1.trans h2
    have habs : -(t * |μ i - 1|) ≤ t * (μ i - 1) := by
      have := neg_abs_le (μ i - 1)
      nlinarith
    linarith
  have hprod_lb : Real.exp (t * S - 2 * t ^ 2 * Q) ≤ ∏ i : K, (1 + t * (μ i - 1)) := by
    have hexp_eq :
        Real.exp (t * S - 2 * t ^ 2 * Q) =
          ∏ i : K, Real.exp (t * (μ i - 1) - 2 * (t * (μ i - 1)) ^ 2) := by
      rw [← Real.exp_sum]
      congr 1
      dsimp only [S, Q]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp_eq]
    refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) (fun i _ => ?_)
    exact exp_sub_two_sq_le_one_add (hterm_ge i)
  have harg_pos : 0 < t * S - 2 * t ^ 2 * Q := by
    have h2tQ : 2 * t * Q < S := by
      dsimp only [t]
      have hstep : 2 * (1 / D) * Q = 2 * Q / D := by ring
      rw [hstep, div_lt_iff₀ hD_pos]
      have hDS : 4 * Q < D * S := by
        dsimp only [D]
        have h1 : (1 + 2 * M + 4 * Q / S) * S = S + 2 * M * S + 4 * Q := by
          field_simp [hS_pos.ne']
        rw [h1]
        have : 0 ≤ 2 * M * S := by positivity
        linarith
      linarith
    have := mul_lt_mul_of_pos_left h2tQ ht_pos
    linarith
  have hgt1 : 1 < Real.exp (t * S - 2 * t ^ 2 * Q) := Real.one_lt_exp_iff.mpr harg_pos
  have hle1 := hprod t ht_pos.le ht_le1
  linarith

/-- **Max-Determinant Trace Normalization Theorem (`92N` Loop 2):**
Every PSD trace factorization `(A_x, B_y)` of order `r` with all entries `≤ H` (`0 ≤ H`)
reduces to a normalized PSD trace factorization `(A'_x, B'_y)` of order `r' ≤ r` with the
exact same inner products `tr(A'_x B'_y) = tr(A_x B_y)` and uniform trace bounds
`tr(A'_x) ≤ r'`, `tr(B'_y) ≤ H`. -/
theorem normalize_psd_factorization {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {r : ℕ} (A : X → Matrix (Fin r) (Fin r) ℝ) (B : Y → Matrix (Fin r) (Fin r) ℝ)
    (hA : ∀ x, (A x).PosSemidef) (hB : ∀ y, (B y).PosSemidef)
    {H : ℝ} (hH : 0 ≤ H) (hbound : ∀ x y, (A x * B y).trace ≤ H) :
    ∃ (r' : ℕ) (_hr' : r' ≤ r)
      (A' : X → Matrix (Fin r') (Fin r') ℝ) (B' : Y → Matrix (Fin r') (Fin r') ℝ),
      (∀ x, (A' x).PosSemidef) ∧ (∀ y, (B' y).PosSemidef) ∧
      (∀ x y, (A' x * B' y).trace = (A x * B y).trace) ∧
      (∀ x, (A' x).trace ≤ (r' : ℝ)) ∧
      (∀ y, (B' y).trace ≤ H) := by
  classical
  -- Step 1: Restrict to the strictly positive eigenspace of `S = ∑ x, A x`
  let S : Matrix (Fin r) (Fin r) ℝ := ∑ x : X, A x
  have hS : S.PosSemidef := Matrix.posSemidef_sum Finset.univ fun x _ => hA x
  obtain ⟨hQtQ, hQQt, hSdiag, _⟩ := real_spectral_diag hS.isHermitian
  set Q : Matrix (Fin r) (Fin r) ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  set ev : Fin r → ℝ := hS.isHermitian.eigenvalues
  let K : Type := {i : Fin r // 0 < ev i}
  let r' : ℕ := Fintype.card K
  have hr' : r' ≤ r := by
    calc r' = Fintype.card K := rfl
      _ ≤ Fintype.card (Fin r) := Fintype.card_subtype_le _
      _ = r := Fintype.card_fin r
  let eK : Fin r' ≃ K := (Fintype.equivFin K).symm
  -- Projection `P : Matrix K (Fin r) ℝ` keeping only rows of `Qᵀ` with `ev i > 0`
  let P : Matrix K (Fin r) ℝ := fun i j => Qᵀ i.1 j
  let A1 : X → Matrix K K ℝ := fun x => P * A x * Pᵀ
  let B1 : Y → Matrix K K ℝ := fun y => P * B y * Pᵀ
  have hA1_psd : ∀ x, (A1 x).PosSemidef := fun x => posSemidef_mul_transpose_conj (hA x) P
  have hB1_psd : ∀ y, (B1 y).PosSemidef := fun y => posSemidef_mul_transpose_conj (hB y) P
  -- Verify `tr(A1 x * B1 y) = tr(A x * B y)` since `Qᵀ * A x * Q` vanishes off `K × K`
  have hA1B1_tr : ∀ x y, (A1 x * B1 y).trace = (A x * B y).trace := by
    intro x y
    let Ax' : Matrix (Fin r) (Fin r) ℝ := Qᵀ * A x * Q
    let By' : Matrix (Fin r) (Fin r) ℝ := Qᵀ * B y * Q
    have hAx'_psd : Ax'.PosSemidef := by simpa [Ax'] using posSemidef_mul_transpose_conj (hA x) Qᵀ
    have hAx'_zero : ∀ i : Fin r, ¬ (0 < ev i) → ∀ j : Fin r, Ax' i j = 0 ∧ Ax' j i = 0 := by
      intro i hi j
      have hev0 : ev i = 0 := le_antisymm (not_lt.mp hi) (hS.eigenvalues_nonneg i)
      have hdiag_le : Ax' i i ≤ ev i := by
        have hsum_diag : ∑ x' : X, (Qᵀ * A x' * Q) i i = ev i := by
          have h1 : (∑ x' : X, Qᵀ * A x' * Q) = Qᵀ * S * Q := by
            simp only [S, Matrix.mul_sum, Matrix.sum_mul]
          have h2 := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M i i) (h1.trans hSdiag)
          simpa [Matrix.sum_apply, Matrix.diagonal] using h2
        rw [← hsum_diag]
        exact Finset.single_le_sum (f := fun x' : X => (Qᵀ * A x' * Q) i i)
          (fun x' _ => by
            have hpsd : (Qᵀ * A x' * Q).PosSemidef := by
              simpa using posSemidef_mul_transpose_conj (hA x') Qᵀ
            exact hpsd.diag_nonneg)
          (Finset.mem_univ x)
      have hdiag0 : Ax' i i = 0 := le_antisymm (hdiag_le.trans_eq hev0) hAx'_psd.diag_nonneg
      exact posSemidef_row_col_zero_of_diag_zero hAx'_psd hdiag0 j
    have htr_orig : (A x * B y).trace = (Ax' * By').trace := by
      dsimp only [Ax', By']
      calc (A x * B y).trace
          = ((Q * Qᵀ) * A x * (Q * Qᵀ) * B y).trace := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]
        _ = (Q * (Qᵀ * A x * Q * (Qᵀ * B y))).trace := by simp only [Matrix.mul_assoc]
        _ = (Qᵀ * A x * Q * (Qᵀ * B y) * Q).trace := Matrix.trace_mul_comm Q _
        _ = (Qᵀ * A x * Q * (Qᵀ * B y * Q)).trace := by simp only [Matrix.mul_assoc]
    rw [htr_orig]
    have hA1_eq : ∀ i j : K, A1 x i j = Ax' i.1 j.1 := by
      intro i j
      dsimp only [A1, Ax']
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rfl
    have hB1_eq : ∀ i j : K, B1 y i j = By' i.1 j.1 := by
      intro i j
      dsimp only [B1, By']
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rfl
    rw [Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, hA1_eq, hB1_eq]
    have hsumK :
        ∑ i : K, ∑ j : K, Ax' i.1 j.1 * By' j.1 i.1 =
          ∑ i : Fin r, ∑ j : Fin r, Ax' i j * By' j i := by
      have hinner : ∀ i : Fin r,
          ∑ j : K, Ax' i j.1 * By' j.1 i = ∑ j : Fin r, Ax' i j * By' j i := by
        intro i
        calc ∑ j : K, Ax' i j.1 * By' j.1 i
            = ∑ j ∈ Finset.univ.filter (fun j : Fin r => 0 < ev j), Ax' i j * By' j i := by
              refine Finset.sum_bij (fun j _ => j.1)
                (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
          _ = ∑ j : Fin r, Ax' i j * By' j i := by
              refine Finset.sum_subset (Finset.subset_univ _) ?_
              intro j _ hj
              have hnot : ¬ (0 < ev j) := by simpa using hj
              rw [(hAx'_zero j hnot i).2, zero_mul]
      simp_rw [hinner]
      calc ∑ i : K, ∑ j : Fin r, Ax' i.1 j * By' j i.1
          = ∑ i ∈ Finset.univ.filter (fun i : Fin r => 0 < ev i),
              ∑ j : Fin r, Ax' i j * By' j i := by
            refine Finset.sum_bij (fun i _ => i.1)
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
        _ = ∑ i : Fin r, ∑ j : Fin r, Ax' i j * By' j i := by
            refine Finset.sum_subset (Finset.subset_univ _) ?_
            intro i _ hi
            have hnot : ¬ (0 < ev i) := by simpa using hi
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [(hAx'_zero i hnot j).1, zero_mul]
    exact hsumK
  -- Step 2: Maximize `det (∑ x, w x • A1 x)` over the probability simplex `SimpX`
  by_cases hK_empty : IsEmpty K
  · have : IsEmpty (Fin r') := eK.isEmpty
    refine ⟨r', hr', fun x => (A1 x).submatrix eK eK, fun y => (B1 y).submatrix eK eK,
      fun x => (hA1_psd x).submatrix eK, fun y => (hB1_psd y).submatrix eK,
      fun x y => ?_, fun x => ?_, fun y => ?_⟩
    · have h0 : ((A1 x).submatrix eK eK * (B1 y).submatrix eK eK).trace = (A1 x * B1 y).trace := by
        simp [Matrix.trace]
      rw [h0, hA1B1_tr]
    · simp [Matrix.trace]
    · simp [Matrix.trace, hH]
  · push Not at hK_empty
    let SimpX : Set (X → ℝ) := {w | (∀ x, 0 ≤ w x) ∧ ∑ x : X, w x = 1}
    have hSimp_compact : IsCompact SimpX := by
      have hbox : IsCompact (Set.pi Set.univ fun _ : X => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hsub : SimpX ⊆ Set.pi Set.univ fun _ : X => Set.Icc (0 : ℝ) 1 := by
        intro w hw x _
        refine ⟨hw.1 x, ?_⟩
        calc w x ≤ ∑ y : X, w y := Finset.single_le_sum (fun y _ => hw.1 y) (Finset.mem_univ x)
          _ = 1 := hw.2
      have hclosed : IsClosed SimpX := by
        have h1 : IsClosed {w : X → ℝ | ∀ x, 0 ≤ w x} := by
          have : {w : X → ℝ | ∀ x, 0 ≤ w x} = ⋂ x : X, {w : X → ℝ | 0 ≤ w x} := by
            ext w; simp
          rw [this]
          exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
        have h2 : IsClosed {w : X → ℝ | ∑ x : X, w x = 1} :=
          isClosed_eq (by fun_prop) continuous_const
        exact h1.inter h2
      exact hbox.of_isClosed_subset hclosed hsub
    let Φ : (X → ℝ) → ℝ := fun w => (∑ x : X, w x • A1 x).det
    have hΦ_cont : Continuous Φ := by
      dsimp only [Φ]
      fun_prop
    have hne_simp : SimpX.Nonempty := by
      obtain ⟨x₀⟩ := ‹Nonempty X›
      refine ⟨Pi.single x₀ 1, fun x => ?_, ?_⟩
      · by_cases hx : x = x₀
        · subst hx; simp
        · simp [Pi.single_eq_of_ne hx]
      · simp
    obtain ⟨wStar, hwStar_mem, hwStar_max⟩ :=
      hSimp_compact.exists_isMaxOn hne_simp hΦ_cont.continuousOn
    -- Uniform weights give a strictly positive determinant since `∑ x, A1 x = diagonal ev|_K`
    let wUnif : X → ℝ := fun _ => 1 / (Fintype.card X : ℝ)
    have hcardX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
    have hwUnif_mem : wUnif ∈ SimpX := by
      refine ⟨fun _ => by positivity, ?_⟩
      simp only [wUnif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcardX_pos.ne']
    have hSumA1 : ∑ x : X, A1 x = Matrix.diagonal (fun i : K => ev i.1) := by
      ext i j
      have h1 : (∑ x : X, A1 x) i j = (Qᵀ * S * Q) i.1 j.1 := by
        have hsum_eq : ∑ x : X, A1 x = P * S * Pᵀ := by
          simp only [A1, S, Matrix.mul_sum, Matrix.sum_mul]
        rw [hsum_eq]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rfl
      rw [h1, hSdiag]
      simp only [Matrix.diagonal]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp [hij, hne]
    have hΦ_unif_pos : 0 < Φ wUnif := by
      dsimp only [Φ, wUnif]
      rw [← Finset.smul_sum, hSumA1, Matrix.det_smul, Matrix.det_diagonal]
      refine mul_pos (pow_pos (by positivity) _) ?_
      exact Finset.prod_pos fun i _ => i.2
    -- Therefore `M = ∑ x, wStar x • A1 x` is PSD with `M.det > 0`, hence all eigenvalues `> 0`
    let M : Matrix K K ℝ := ∑ x : X, wStar x • A1 x
    have hM_psd : M.PosSemidef :=
      Matrix.posSemidef_sum Finset.univ fun x _ => (hA1_psd x).smul (hwStar_mem.1 x)
    have hM_det_pos : 0 < M.det := lt_of_lt_of_le hΦ_unif_pos (hwStar_max hwUnif_mem)
    obtain ⟨hMQ_t, hMQ, hMdiag, hMeq⟩ := real_spectral_diag hM_psd.isHermitian
    set QM : Matrix K K ℝ := (hM_psd.isHermitian.eigenvectorUnitary : Matrix K K ℝ)
    set evM : K → ℝ := hM_psd.isHermitian.eigenvalues
    have hevM_pos : ∀ i : K, 0 < evM i := by
      intro i
      refine lt_of_le_of_ne (hM_psd.eigenvalues_nonneg i) ?_
      intro heq0
      have hdet0 : M.det = 0 := by
        rw [hM_psd.isHermitian.det_eq_prod_eigenvalues]
        exact Finset.prod_eq_zero (Finset.mem_univ i) heq0.symm
      linarith
    -- Step 3: Congruence by `G = M^{-1/2}` and `Ginv = M^{1/2}`
    let G : Matrix K K ℝ := QM * Matrix.diagonal (fun i => (Real.sqrt (evM i))⁻¹) * QMᵀ
    let Ginv : Matrix K K ℝ := QM * Matrix.diagonal (fun i => Real.sqrt (evM i)) * QMᵀ
    have hG_sym : Gᵀ = G := by
      dsimp only [G]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hGinv_sym : Ginvᵀ = Ginv := by
      dsimp only [Ginv]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hG_Ginv : G * Ginv = 1 := by
      dsimp only [G, Ginv]
      calc QM * Matrix.diagonal (fun i => (Real.sqrt (evM i))⁻¹) * QMᵀ *
            (QM * Matrix.diagonal (fun i => Real.sqrt (evM i)) * QMᵀ)
          = QM * (Matrix.diagonal (fun i => (Real.sqrt (evM i))⁻¹) *
              Matrix.diagonal (fun i => Real.sqrt (evM i))) * QMᵀ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc QMᵀ QM, hMQ_t, Matrix.one_mul]
        _ = QM * (1 : Matrix K K ℝ) * QMᵀ := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal]
              have h1 : (fun i : K => (Real.sqrt (evM i))⁻¹ * Real.sqrt (evM i)) = fun _ => 1 := by
                funext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hevM_pos i)).ne'
              rw [h1, Matrix.diagonal_one]
        _ = 1 := by rw [Matrix.mul_one, hMQ]
    have hGinv_G : Ginv * G = 1 := by
      have hT := congrArg Matrix.transpose hG_Ginv
      rwa [Matrix.transpose_mul, hG_sym, hGinv_sym, Matrix.transpose_one] at hT
    have hGMG : G * M * G = 1 := by
      calc G * M * G
          = (QM * Matrix.diagonal (fun i => (Real.sqrt (evM i))⁻¹) * QMᵀ) *
              (QM * Matrix.diagonal evM * QMᵀ) *
              (QM * Matrix.diagonal (fun i => (Real.sqrt (evM i))⁻¹) * QMᵀ) := by
              rw [← hMeq]
        _ = QM * (Matrix.diagonal (fun i => (Real.sqrt (evM i))⁻¹) *
              Matrix.diagonal evM *
              Matrix.diagonal (fun i => (Real.sqrt (evM i))⁻¹)) * QMᵀ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc QMᵀ QM, hMQ_t, Matrix.one_mul]
              rw [← Matrix.mul_assoc QMᵀ QM, hMQ_t, Matrix.one_mul]
        _ = QM * (1 : Matrix K K ℝ) * QMᵀ := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have h1 : (fun i : K => (Real.sqrt (evM i))⁻¹ * evM i * (Real.sqrt (evM i))⁻¹) =
                  fun _ => 1 := by
                funext i
                have hs := (Real.sqrt_pos.mpr (hevM_pos i)).ne'
                have hsq := Real.sq_sqrt (hevM_pos i).le
                field_simp [hs]; linarith
              rw [h1, Matrix.diagonal_one]
        _ = 1 := by rw [Matrix.mul_one, hMQ]
    let Atil : X → Matrix K K ℝ := fun x => G * A1 x * G
    let Btil : Y → Matrix K K ℝ := fun y => Ginv * B1 y * Ginv
    have hAtil_psd : ∀ x, (Atil x).PosSemidef := fun x => by
      have := posSemidef_mul_transpose_conj (hA1_psd x) G
      rwa [hG_sym] at this
    have hBtil_psd : ∀ y, (Btil y).PosSemidef := fun y => by
      have := posSemidef_mul_transpose_conj (hB1_psd y) Ginv
      rwa [hGinv_sym] at this
    have htr_eq : ∀ x y, (Atil x * Btil y).trace = (A x * B y).trace := by
      intro x y
      rw [← hA1B1_tr x y]
      dsimp only [Atil, Btil]
      calc (G * A1 x * G * (Ginv * B1 y * Ginv)).trace
          = (G * (A1 x * (G * Ginv) * B1 y * Ginv)).trace := by simp only [Matrix.mul_assoc]
        _ = (G * (A1 x * B1 y * Ginv)).trace := by rw [hG_Ginv, Matrix.mul_one]
        _ = (A1 x * B1 y * Ginv * G).trace := Matrix.trace_mul_comm G _
        _ = (A1 x * B1 y * (Ginv * G)).trace := by simp only [Matrix.mul_assoc]
        _ = (A1 x * B1 y).trace := by rw [hGinv_G, Matrix.mul_one]
    have hsum_Atil : ∑ x : X, wStar x • Atil x = 1 := by
      dsimp only [Atil]
      calc ∑ x : X, wStar x • (G * A1 x * G)
          = G * (∑ x : X, wStar x • A1 x) * G := by
              simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = 1 := hGMG
    -- Trace bound on `Btil y`: `tr(Btil y) = ∑ x, wStar x * tr(Atil x * Btil y) ≤ H`
    have hBtil_tr : ∀ y, (Btil y).trace ≤ H := by
      intro y
      calc (Btil y).trace
          = ((1 : Matrix K K ℝ) * Btil y).trace := by rw [Matrix.one_mul]
        _ = ((∑ x : X, wStar x • Atil x) * Btil y).trace := by rw [hsum_Atil]
        _ = ∑ x : X, wStar x * (Atil x * Btil y).trace := by
              rw [Matrix.sum_mul, Matrix.trace_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        _ ≤ ∑ x : X, wStar x * H := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [htr_eq]
              exact mul_le_mul_of_nonneg_left (hbound x y) (hwStar_mem.1 x)
        _ = H := by rw [← Finset.sum_mul, hwStar_mem.2, one_mul]
    -- Trace bound on `Atil x₀`: by max-determinant optimality + `sum_le_card_of_prod_one_add_le_one`
    have hAtil_tr : ∀ x₀ : X, (Atil x₀).trace ≤ (Fintype.card K : ℝ) := by
      intro x₀
      obtain ⟨hQA_t, _, hQAdiag, hQAeq⟩ := real_spectral_diag (hAtil_psd x₀).isHermitian
      set μ : K → ℝ := (hAtil_psd x₀).isHermitian.eigenvalues
      have htr_μ : (Atil x₀).trace = ∑ i : K, μ i := by
        calc (Atil x₀).trace
            = ((hAtil_psd x₀).isHermitian.eigenvectorUnitary.1 * Matrix.diagonal μ *
                (hAtil_psd x₀).isHermitian.eigenvectorUnitary.1ᵀ).trace := by rw [← hQAeq]
          _ = ((hAtil_psd x₀).isHermitian.eigenvectorUnitary.1ᵀ *
                ((hAtil_psd x₀).isHermitian.eigenvectorUnitary.1 * Matrix.diagonal μ)).trace :=
              Matrix.trace_mul_comm _ _
          _ = (((hAtil_psd x₀).isHermitian.eigenvectorUnitary.1ᵀ *
                (hAtil_psd x₀).isHermitian.eigenvectorUnitary.1) * Matrix.diagonal μ).trace := by
              simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal μ).trace := by rw [hQA_t, Matrix.one_mul]
          _ = ∑ i : K, μ i := Matrix.trace_diagonal _
      rw [htr_μ]
      refine sum_le_card_of_prod_one_add_le_one μ fun t ht0 ht1 => ?_
      -- Convex combination `w_t = (1 - t) • wStar + t • single x₀ 1 ∈ SimpX`
      let e₀ : X → ℝ := Pi.single x₀ (1 : ℝ)
      let wt : X → ℝ := (1 - t) • wStar + t • e₀
      have he₀_sum : ∑ x : X, e₀ x = 1 := by
        rw [Finset.sum_eq_single x₀]
        · simp [e₀]
        · intro x _ hne; simp [e₀, Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ x₀) h
      have hwt_mem : wt ∈ SimpX := by
        refine ⟨fun x => ?_, ?_⟩
        · dsimp only [wt]
          have h1 : 0 ≤ (1 - t) * wStar x := mul_nonneg (by linarith) (hwStar_mem.1 x)
          have h2 : 0 ≤ t * e₀ x := by
            by_cases hx : x = x₀
            · subst hx; simp [e₀, ht0]
            · simp [e₀, Pi.single_eq_of_ne hx]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        · dsimp only [wt]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hwStar_mem.2, he₀_sum]
          ring
      have hdet_le : Φ wt ≤ Φ wStar := hwStar_max hwt_mem
      have hMwt : ∑ x : X, wt x • A1 x = (1 - t) • M + t • A1 x₀ := by
        dsimp only [wt, M]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
          mul_smul, ← Finset.smul_sum]
        congr 2
        rw [Finset.sum_eq_single x₀]
        · simp [e₀]
        · intro x _ hne; simp [e₀, Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ x₀) h
      have hG_det_sq : (G * ((1 - t) • M + t • A1 x₀) * G).det ≤ 1 := by
        have hdetG : G.det * M.det * G.det = 1 := by
          have := congrArg Matrix.det hGMG
          simpa [Matrix.det_mul] using this
        have hdetG_sq_nn : 0 ≤ G.det * G.det := mul_self_nonneg G.det
        calc (G * ((1 - t) • M + t • A1 x₀) * G).det
            = G.det * Φ wt * G.det := by
                dsimp only [Φ]; rw [hMwt, Matrix.det_mul, Matrix.det_mul]
          _ ≤ G.det * Φ wStar * G.det := by
                have := mul_le_mul_of_nonneg_left hdet_le hdetG_sq_nn
                linarith
          _ = 1 := hdetG
      have hcomb : G * ((1 - t) • M + t • A1 x₀) * G = (1 - t) • (1 : Matrix K K ℝ) + t • Atil x₀ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, hGMG]
      rw [hcomb] at hG_det_sq
      -- Diagonalize `(1 - t) • 1 + t • Atil x₀`
      set QA : Matrix K K ℝ := (hAtil_psd x₀).isHermitian.eigenvectorUnitary.1
      have hQA_det : QA.det * QAᵀ.det = 1 := by
        have := congrArg Matrix.det (unitary_transpose_mul_self_real
          (hAtil_psd x₀).isHermitian.eigenvectorUnitary).2
        simpa [Matrix.det_mul] using this
      have hdiag_comb :
          (1 - t) • (1 : Matrix K K ℝ) + t • Atil x₀ =
            QA * Matrix.diagonal (fun i => 1 + t * (μ i - 1)) * QAᵀ := by
        have hQQtA := (unitary_transpose_mul_self_real
          (hAtil_psd x₀).isHermitian.eigenvectorUnitary).2
        have hdiag1 : (1 - t) • (1 : Matrix K K ℝ) + t • Matrix.diagonal μ =
            Matrix.diagonal (fun i => 1 + t * (μ i - 1)) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]
        calc (1 - t) • (1 : Matrix K K ℝ) + t • Atil x₀
            = (1 - t) • (QA * (1 : Matrix K K ℝ) * QAᵀ) + t • (QA * Matrix.diagonal μ * QAᵀ) := by
                rw [Matrix.mul_one, hQQtA, ← hQAeq]
          _ = QA * ((1 - t) • (1 : Matrix K K ℝ) + t • Matrix.diagonal μ) * QAᵀ := by
                rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_smul, Matrix.smul_mul]
          _ = QA * Matrix.diagonal (fun i => 1 + t * (μ i - 1)) * QAᵀ := by rw [hdiag1]
      rw [hdiag_comb, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hG_det_sq
      calc ∏ i : K, (1 + t * (μ i - 1))
          = (QA.det * QAᵀ.det) * ∏ i : K, (1 + t * (μ i - 1)) := by rw [hQA_det, one_mul]
        _ = QA.det * (∏ i : K, (1 + t * (μ i - 1))) * QAᵀ.det := by ring
        _ ≤ 1 := hG_det_sq
    -- Transfer from `K` to `Fin r'` via `eK : Fin r' ≃ K`
    refine ⟨r', hr', fun x => (Atil x).submatrix eK eK, fun y => (Btil y).submatrix eK eK,
      fun x => (hAtil_psd x).submatrix eK, fun y => (hBtil_psd y).submatrix eK,
      fun x y => ?_, fun x => ?_, fun y => ?_⟩
    · rw [← htr_eq x y]
      rw [Matrix.trace, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
      rw [Fintype.sum_equiv eK]
      intro i
      exact Fintype.sum_equiv eK _ _ (fun _ => rfl)
    · rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.submatrix_apply]
      rw [Fintype.sum_equiv eK _ (fun i => Atil x i i) (fun _ => rfl)]
      exact hAtil_tr x
    · rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.submatrix_apply]
      rw [Fintype.sum_equiv eK _ (fun i => Btil y i i) (fun _ => rfl)]
      exact hBtil_tr y

/-! ### Block-Pairing SOS/Tail Decomposition & Exponential Robust PSD Rank Lower Bound -/

/-- Equivalence between subsets `Finset (Fin m)` and Boolean vectors `Fin m → Bool`. -/
def finsetBoolEquiv (m : ℕ) : Finset (Fin m) ≃ (Fin m → Bool) where
  toFun S i := decide (i ∈ S)
  invFun b := Finset.univ.filter (fun i => b i = true)
  left_inv S := by
    ext i; simp
  right_inv b := by
    funext i; simp

/-- Selected bit-subset `selectedSet x t = {i | x i (t i) = true}` for table `x` and address `t`. -/
def selectedSet {m L : ℕ} (x : Fin m → Fin L → Bool) (t : Fin m → Fin L) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => x i (t i) = true)

/-- Exact fiber cardinality: `#{x | ∀ i, x i (t i) = z i} * 2^k = 2^{k * L}`. -/
theorem card_fiber_mul_two_pow :
    ∀ {k L : ℕ} (t : Fin k → Fin L) (z : Fin k → Bool),
      ((Finset.univ : Finset (Fin k → Fin L → Bool)).filter
        (fun x => ∀ i : Fin k, x i (t i) = z i)).card * 2 ^ k = 2 ^ (k * L)
  | 0, L, t, z => by
      have hfilt : (Finset.univ : Finset (Fin 0 → Fin L → Bool)).filter
          (fun x => ∀ i : Fin 0, x i (t i) = z i) = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ i => Fin.elim0 i
      rw [hfilt]
      simp
  | k + 1, L, t, z => by
      let eX := finConsEquiv (Fin L → Bool) k
      let S0 := (Finset.univ : Finset (Fin L → Bool)).filter (fun x₀ => x₀ (t 0) = z 0)
      let S' := (Finset.univ : Finset (Fin k → Fin L → Bool)).filter
        (fun x' => ∀ i : Fin k, x' i (t i.succ) = z i.succ)
      have hbij :
          ((Finset.univ : Finset (Fin (k + 1) → Fin L → Bool)).filter
            (fun x => ∀ i : Fin (k + 1), x i (t i) = z i)).card = (S0 ×ˢ S').card := by
        refine Finset.card_bij (fun x _ => eX.symm x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [Finset.mem_product, S0, S', Finset.mem_filter, Finset.mem_univ, true_and,
            eX, finConsEquiv, Equiv.coe_fn_symm_mk]
          exact ⟨hx 0, fun i => hx i.succ⟩
        · intro x1 _ x2 _ h; exact eX.symm.injective h
        · intro p hp
          rcases p with ⟨x₀, x'⟩
          simp only [Finset.mem_product, S0, S', Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨eX (x₀, x'), ?_, eX.symm_apply_apply _⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro i
          refine Fin.cases ?_ ?_ i
          · simpa [eX, finConsEquiv] using hp.1
          · intro j; simpa [eX, finConsEquiv] using hp.2 j
      rw [hbij, Finset.card_product]
      have h0 : 2 * S0.card = 2 ^ L := two_mul_card_bit_eq (t 0) (z 0)
      have hih : S'.card * 2 ^ k = 2 ^ (k * L) :=
        card_fiber_mul_two_pow (fun i => t i.succ) (fun i => z i.succ)
      calc (S0.card * S'.card) * 2 ^ (k + 1)
          = (2 * S0.card) * (S'.card * 2 ^ k) := by rw [pow_succ]; ring
        _ = 2 ^ L * 2 ^ (k * L) := by rw [h0, hih]
        _ = 2 ^ ((k + 1) * L) := by rw [← pow_add, add_mul, one_mul, add_comm]

/-- Compression vector equals `(1 / Λ)^{|S|} * monomial S z` under `finsetBoolEquiv`. -/
theorem kronCompressVec_eq_monomial (m : ℕ) (Λ : ℝ) (S z : Finset (Fin m)) :
    kronCompressVec m Λ (finsetBoolEquiv m z) (finsetBoolEquiv m S) =
      (1 / Λ) ^ S.card * monomial S z := by
  unfold kronCompressVec finsetBoolEquiv monomial
  simp only [Equiv.coe_fn_mk, decide_eq_true_eq]
  by_cases hSz : S ⊆ z
  · rw [ite_eq_left hSz, mul_one]
    have hsplit :
        ∏ i : Fin m, (if i ∈ S then (if i ∈ z then 1 / Λ else 0) else 1) =
          ∏ i ∈ S, (1 / Λ : ℝ) := by
      rw [← Finset.prod_filter]
      have hfilt : (Finset.univ : Finset (Fin m)).filter (fun i => i ∈ S) = S := by
        ext i; simp
      rw [hfilt]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [ite_eq_left (hSz hi)]
    rw [hsplit, Finset.prod_const]
  · rw [ite_eq_right hSz, mul_zero]
    rw [Finset.subset_iff] at hSz
    push Not at hSz
    rcases hSz with ⟨i₀, hi₀S, hi₀z⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀S, hi₀z]

/-- **Seam 92N Loop 2 Parameters:**
`Λ = 16^{2 T + 1}`, `L = 16 Λ⁴`, `H = 2 (1 + C m²)`. -/
def loop2Lambda (p : Loop1Params) : ℕ := 16 ^ (2 * p.T + 1)

def loop2TableLen (p : Loop1Params) : ℕ := 16 * (loop2Lambda p) ^ 4

noncomputable def loop2EntryBound (p : Loop1Params) : ℝ :=
  2 * (1 + (p.C : ℝ) * (p.m : ℝ) ^ 2)

theorem loop2Lambda_pos (p : Loop1Params) : 1 ≤ loop2Lambda p :=
  Nat.one_le_pow _ 16 (by omega)

theorem loop2TableLen_pos (p : Loop1Params) : 1 ≤ loop2TableLen p := by
  unfold loop2TableLen
  have := Nat.one_le_pow 4 (loop2Lambda p) (loop2Lambda_pos p)
  omega

theorem targetFOnBits_mul_one_add_eps_le_H (p : Loop1Params) (z : Finset (Fin p.m)) :
    (1 + p.ε) * targetFOnBits p.C p.m z ≤ loop2EntryBound p := by
  unfold targetFOnBits targetF loop2EntryBound
  have hcard : (z.card : ℝ) ≤ (p.m : ℝ) := by
    have : z.card ≤ p.m := (Finset.card_le_univ z).trans_eq (Fintype.card_fin p.m)
    exact_mod_cast this
  have hcard0 : (0 : ℝ) ≤ (z.card : ℝ) := by positivity
  have hsq : ((z.card : ℝ) - (p.m : ℝ) / 2) ^ 2 ≤ (p.m : ℝ) ^ 2 := by
    have h1 : -((p.m : ℝ)) ≤ (z.card : ℝ) - (p.m : ℝ) / 2 := by linarith
    have h2 : (z.card : ℝ) - (p.m : ℝ) / 2 ≤ (p.m : ℝ) := by linarith
    nlinarith
  have hf_le : 1 + (p.C : ℝ) * (((z.card : ℝ) - (p.m : ℝ) / 2) ^ 2 - 1 / 4) ≤
      1 + (p.C : ℝ) * (p.m : ℝ) ^ 2 := by
    have hC0 : (0 : ℝ) ≤ (p.C : ℝ) := by positivity
    nlinarith
  have hf_nn : 0 ≤ 1 + (p.C : ℝ) * (((z.card : ℝ) - (p.m : ℝ) / 2) ^ 2 - 1 / 4) := by
    have hodd := p.m_odd
    rcases hodd with ⟨k, hk⟩
    have hmk : (p.m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    have hdiff_ge : (1 / 4 : ℝ) ≤ ((z.card : ℝ) - (p.m : ℝ) / 2) ^ 2 := by
      have hint : (2 * (z.card : ℤ) - (2 * (k : ℤ) + 1)) ^ 2 ≥ 1 := by
        have hne : 2 * (z.card : ℤ) - (2 * (k : ℤ) + 1) ≠ 0 := by omega
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      have hreal : (1 : ℝ) ≤ (2 * (z.card : ℝ) - (2 * (k : ℝ) + 1)) ^ 2 := by exact_mod_cast hint
      rw [hmk]; nlinarith
    have hC0 : (0 : ℝ) ≤ (p.C : ℝ) := by positivity
    nlinarith
  have h1eps : 1 + p.ε ≤ 2 := by linarith [p.hε_lt_one]
  nlinarith

/-- Extract the `(S, U)` `r × r` block from a `(2^m r) × (2^m r)` matrix. -/
def blockOf {m r : ℕ}
    (W : Matrix ((Fin m → Bool) × Fin r) ((Fin m → Bool) × Fin r) ℝ)
    (S U : Finset (Fin m)) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => W (finsetBoolEquiv m S, i) (finsetBoolEquiv m U, j)

/-- Block-pairing matrix `Q_{S,U} = tr(W_{S,U} * B)`. -/
def blockPairing {m r : ℕ}
    (W : Matrix ((Fin m → Bool) × Fin r) ((Fin m → Bool) × Fin r) ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) : Matrix (Finset (Fin m)) (Finset (Fin m)) ℝ :=
  fun S U => (blockOf W S U * B).trace

/-- Compression matrix `(v ⊗ I_r)` for any vector `v : Finset (Fin m) → ℝ`. -/
def vecKronMat {m r : ℕ} (v : Finset (Fin m) → ℝ) : Matrix (Fin r) ((Fin m → Bool) × Fin r) ℝ :=
  fun i p => if i = p.2 then v ((finsetBoolEquiv m).symm p.1) else 0

/-- Exact block expansion of `(v ⊗ I_r) * W * (v ⊗ I_r)ᵀ`. -/
theorem vecKronMat_mul_mul_transpose {m r : ℕ}
    (W : Matrix ((Fin m → Bool) × Fin r) ((Fin m → Bool) × Fin r) ℝ)
    (v : Finset (Fin m) → ℝ) :
    vecKronMat v * W * (vecKronMat v)ᵀ =
      ∑ S : Finset (Fin m), ∑ U : Finset (Fin m), (v S * v U) • blockOf W S U := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
  have h1 : ∀ p : (Fin m → Bool) × Fin r,
      (vecKronMat (r := r) v * W) i p =
        ∑ S : Finset (Fin m), v S * W (finsetBoolEquiv m S, i) p := by
    intro p
    rw [Matrix.mul_apply, Fintype.sum_prod_type, ← (finsetBoolEquiv m).sum_comp]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [vecKronMat]
    · intro k _ hk; simp [vecKronMat, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [h1]
  rw [Fintype.sum_prod_type, ← (finsetBoolEquiv m).sum_comp]
  have h2 : ∀ U : Finset (Fin m),
      ∑ k : Fin r, (∑ S : Finset (Fin m), v S * W (finsetBoolEquiv m S, i) (finsetBoolEquiv m U, k)) *
          vecKronMat v j (finsetBoolEquiv m U, k) =
        ∑ S : Finset (Fin m), v S * v U * blockOf W S U i j := by
    intro U
    rw [Finset.sum_eq_single j]
    · simp only [vecKronMat, ↓reduceIte, Equiv.symm_apply_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => by unfold blockOf; ring
    · intro k _ hk; simp [vecKronMat, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [h2]
  exact Finset.sum_comm

/-- The block-pairing matrix `Q_{S,U} = tr(W_{S,U} * B)` is PSD whenever `W` and `B` are PSD. -/
theorem blockPairing_posSemidef {m r : ℕ}
    {W : Matrix ((Fin m → Bool) × Fin r) ((Fin m → Bool) × Fin r) ℝ}
    {B : Matrix (Fin r) (Fin r) ℝ}
    (hW : W.PosSemidef) (hB : B.PosSemidef) :
    (blockPairing W B).PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext S U
    show (blockOf W U S * B).trace = (blockOf W S U * B).trace
    have hWsym : (blockOf W U S)ᵀ = blockOf W S U := by
      ext i j
      have h := congrArg (fun M : Matrix _ _ ℝ =>
        M (finsetBoolEquiv m S, i) (finsetBoolEquiv m U, j)) (posSemidef_transpose_eq hW)
      exact h
    calc (blockOf W U S * B).trace
        = ((blockOf W U S * B)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Bᵀ * (blockOf W U S)ᵀ).trace := by rw [Matrix.transpose_mul]
      _ = (B * blockOf W S U).trace := by rw [posSemidef_transpose_eq hB, hWsym]
      _ = (blockOf W S U * B).trace := Matrix.trace_mul_comm _ _
  · intro c
    have hquad :
        (c.sum fun S cS => c.sum fun U cU => star cS * blockPairing W B S U * cU) =
          ((vecKronMat (fun S => c S) * W * (vecKronMat (fun S => c S))ᵀ) * B).trace := by
      rw [vecKronMat_mul_mul_transpose, Matrix.sum_mul, Matrix.trace_sum,
        Finsupp.sum_fintype _ _ (by intro S; simp)]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Matrix.sum_mul, Matrix.trace_sum, Finsupp.sum_fintype _ _ (by intro U; simp)]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, star_trivial]
      unfold blockPairing; ring
    rw [hquad]
    exact trace_mul_nonneg_of_posSemidef (posSemidef_mul_transpose_conj hW _) hB

/-- Entry bound `|Q_{S,U}| ≤ ‖W‖_F * tr(B)` for PSD `B`. -/
theorem blockPairing_entry_abs_le {m r : ℕ}
    (W : Matrix ((Fin m → Bool) × Fin r) ((Fin m → Bool) × Fin r) ℝ)
    {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.PosSemidef) (S U : Finset (Fin m)) :
    |blockPairing W B S U| ≤ frobNorm W * B.trace := by
  have hblock_le : frobNorm (blockOf W S U) ≤ frobNorm W := by
    refine Real.sqrt_le_sqrt ?_
    unfold frobNormSq blockOf
    calc ∑ i : Fin r, ∑ j : Fin r, (W (finsetBoolEquiv m S, i) (finsetBoolEquiv m U, j)) ^ 2
        ≤ ∑ i : Fin r, ∑ p : (Fin m → Bool) × Fin r, (W (finsetBoolEquiv m S, i) p) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Fintype.sum_prod_type]
          exact Finset.single_le_sum
            (f := fun b : Fin m → Bool => ∑ j : Fin r, (W (finsetBoolEquiv m S, i) (b, j)) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ (finsetBoolEquiv m U))
      _ ≤ ∑ q : (Fin m → Bool) × Fin r, ∑ p : (Fin m → Bool) × Fin r, (W q p) ^ 2 := by
          rw [Fintype.sum_prod_type]
          exact Finset.single_le_sum
            (f := fun b : Fin m → Bool =>
              ∑ i : Fin r, ∑ p : (Fin m → Bool) × Fin r, (W (b, i) p) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ (finsetBoolEquiv m S))
  calc |blockPairing W B S U|
      ≤ frobNorm (blockOf W S U) * frobNorm B := abs_trace_mul_le_frobNorm _ _
    _ ≤ frobNorm W * B.trace :=
        mul_le_mul hblock_le (frobNorm_le_trace_of_posSemidef hB) (frobNorm_nonneg _)
          (frobNorm_nonneg _)

/-- Exact Kronecker-compressed trace expansion in terms of `blockPairing W B`. -/
theorem kronCompress_trace_eq_blockPairing {m r : ℕ}
    (W : Matrix ((Fin m → Bool) × Fin r) ((Fin m → Bool) × Fin r) ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) (Λ : ℝ) (z : Finset (Fin m)) :
    ((kronCompressMat m (Fin r) Λ (finsetBoolEquiv m z) * W *
        (kronCompressMat m (Fin r) Λ (finsetBoolEquiv m z))ᵀ) * B).trace =
      ∑ S : Finset (Fin m), ∑ U : Finset (Fin m),
        (1 / Λ) ^ (S.card + U.card) * blockPairing W B S U * monomial S z * monomial U z := by
  let v : Finset (Fin m) → ℝ := fun S => (1 / Λ) ^ S.card * monomial S z
  have hCeq : kronCompressMat m (Fin r) Λ (finsetBoolEquiv m z) = vecKronMat v := by
    ext i p
    dsimp only [kronCompressMat, vecKronMat, v]
    have hvec : kronCompressVec m Λ (finsetBoolEquiv m z) p.1 =
        (1 / Λ) ^ ((finsetBoolEquiv m).symm p.1).card * monomial ((finsetBoolEquiv m).symm p.1) z := by
      simpa using kronCompressVec_eq_monomial m Λ ((finsetBoolEquiv m).symm p.1) z
    rw [hvec]
  rw [hCeq, vecKronMat_mul_mul_transpose, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  dsimp only [v, blockPairing]
  rw [pow_add]; ring

/-- Principal part (`|S| ≤ s ∧ |U| ≤ s`) of a PSD block-pairing form has nonnegative `D`-value. -/
theorem blockPairing_prin_signedSliceExpect_nonneg (p : Loop1Params)
    (Q : Matrix (Finset (Fin p.m)) (Finset (Fin p.m)) ℝ) (hQ : Q.PosSemidef) (Λ : ℝ) :
    0 ≤ signedSliceExpect p.T p.s (fun z =>
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p.m) => S.card ≤ p.s),
        ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin p.m) => U.card ≤ p.s),
          (1 / Λ) ^ (S.card + U.card) * Q S U * monomial S z * monomial U z) := by
  let Small := {S : Finset (Fin p.m) // S.card ≤ p.s}
  let Qs : Matrix Small Small ℝ := Q.submatrix Subtype.val Subtype.val
  have hQs_psd : Qs.PosSemidef := hQ.submatrix Subtype.val
  obtain ⟨_, _, _, hQseq⟩ := real_spectral_diag hQs_psd.isHermitian
  set V : Matrix Small Small ℝ := (hQs_psd.isHermitian.eigenvectorUnitary : Matrix Small Small ℝ)
  set evQ : Small → ℝ := hQs_psd.isHermitian.eigenvalues
  let coeffs : Small → Finset (Fin p.m) → ℝ := fun α S =>
    if h : S.card ≤ p.s then (1 / Λ) ^ S.card * V ⟨S, h⟩ α else 0
  have hfn_eq :
      (fun z =>
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p.m) => S.card ≤ p.s),
          ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin p.m) => U.card ≤ p.s),
            (1 / Λ) ^ (S.card + U.card) * Q S U * monomial S z * monomial U z) =
      fun z => ∑ α : Small, evQ α * (evalMultilinear p.s (coeffs α) z) ^ 2 := by
    ext z
    have hQ_ent : ∀ S U : Small, Q S.1 U.1 = ∑ α : Small, evQ α * V S α * V U α := by
      intro S U
      have h := congrArg (fun M : Matrix Small Small ℝ => M S U) hQseq
      simp only [Qs, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply] at h
      rw [h]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hSmall_sum : ∀ f : Finset (Fin p.m) → ℝ,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p.m) => S.card ≤ p.s), f S =
          ∑ S : Small, f S.1 := by
      intro f
      symm
      exact Finset.sum_bij (fun S _ => S.1)
        (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun S hS => ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hSmall_sum]
    simp_rw [hSmall_sum, hQ_ent]
    have hRHS :
        ∑ α : Small, evQ α * (evalMultilinear p.s (coeffs α) z) ^ 2 =
          ∑ α : Small, ∑ S : Small, ∑ U : Small,
            evQ α * ((1 / Λ) ^ (S.1.card + U.1.card) *
              V S α * V U α * monomial S.1 z * monomial U.1 z) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      unfold evalMultilinear
      rw [hSmall_sum, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      simp only [coeffs, S.2, U.2, ↓reduceDIte, pow_add]
      ring
    rw [hRHS]
    calc ∑ S : Small, ∑ U : Small,
            (1 / Λ) ^ (S.1.card + U.1.card) *
              (∑ α : Small, evQ α * V S α * V U α) * monomial S.1 z * monomial U.1 z
        = ∑ S : Small, ∑ U : Small, ∑ α : Small,
            evQ α * ((1 / Λ) ^ (S.1.card + U.1.card) *
              V S α * V U α * monomial S.1 z * monomial U.1 z) := by
          refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ S : Small, ∑ α : Small, ∑ U : Small,
            evQ α * ((1 / Λ) ^ (S.1.card + U.1.card) *
              V S α * V U α * monomial S.1 z * monomial U.1 z) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Small, ∑ S : Small, ∑ U : Small,
            evQ α * ((1 / Λ) ^ (S.1.card + U.1.card) *
              V S α * V U α * monomial S.1 z * monomial U.1 z) := Finset.sum_comm
  have hD_eq :
      signedSliceExpect p.T p.s (fun z =>
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p.m) => S.card ≤ p.s),
          ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin p.m) => U.card ≤ p.s),
            (1 / Λ) ^ (S.card + U.card) * Q S U * monomial S z * monomial U z) =
      signedSliceExpect p.T p.s (fun z => ∑ α : Small, evQ α * (evalMultilinear p.s (coeffs α) z) ^ 2) :=
    congrArg (signedSliceExpect p.T p.s) hfn_eq
  rw [hD_eq]
  exact signedSliceExpect_weighted_sos_nonneg p.hT_odd p.T_ge_four p.hs_pos Finset.univ evQ
    (fun α _ => hQs_psd.eigenvalues_nonneg α) coeffs

/-- **Final Contradiction Inequality for Normalized PSD Factorizations (`92N` Loop 2):**
If PSD matrices `A_x, B_t ∈ ℝ^{r × r}` with `tr(A_x) ≤ r`, `tr(B_t) ≤ H` approximate the
independent-index-lifted Seam 92N matrix entrywise within `(1 ± ε)`, then
`8 < 5 * 8^m * r * H / Λ^{s + 1}`. -/
theorem robust_psd_rank_normalized_contradiction (p : Loop1Params)
    {r : ℕ}
    (A : (Fin p.m → Fin (loop2TableLen p) → Bool) → Matrix (Fin r) (Fin r) ℝ)
    (B : (Fin p.m → Fin (loop2TableLen p)) → Matrix (Fin r) (Fin r) ℝ)
    (hA_psd : ∀ x, (A x).PosSemidef) (hB_psd : ∀ t, (B t).PosSemidef)
    (hA_tr : ∀ x, (A x).trace ≤ (r : ℝ)) (hB_tr : ∀ t, (B t).trace ≤ loop2EntryBound p)
    (happrox_lo : ∀ x t,
      (1 - p.ε) * targetFOnBits p.C p.m (selectedSet x t) ≤ (A x * B t).trace)
    (happrox_hi : ∀ x t,
      (A x * B t).trace ≤ (1 + p.ε) * targetFOnBits p.C p.m (selectedSet x t)) :
    (8 : ℝ) < 5 * (8 : ℝ) ^ p.m * (r : ℝ) * loop2EntryBound p /
      ((loop2Lambda p : ℝ) ^ (p.s + 1)) := by
  let m := p.m
  let Λ_nat := loop2Lambda p
  let L := loop2TableLen p
  let H := loop2EntryBound p
  have hΛ_pos : 1 ≤ Λ_nat := loop2Lambda_pos p
  have hΛ_real_pos : (0 : ℝ) < (Λ_nat : ℝ) := by exact_mod_cast (show 0 < Λ_nat by omega)
  have hL_pos : 1 ≤ L := loop2TableLen_pos p
  have hT10 : 10 ≤ p.T := by have := p.T_ge_800; omega
  -- Step 1: Pick `t*` with `‖iterMerge L Λ A hA_psd t*‖_F ≤ 2^m * r`
  have hmean := iterMerge_mean_sq_le hΛ_pos A hA_psd
  have hA_frob_sq : ∀ x, frobNormSq (A x) ≤ (r : ℝ) ^ 2 := by
    intro x
    rw [← frobNorm_sq]
    exact pow_le_pow_left₀ (frobNorm_nonneg _)
      ((frobNorm_le_trace_of_posSemidef (hA_psd x)).trans (hA_tr x)) 2
  have hmean_r :
      (∑ t : Fin m → Fin L, frobNormSq (iterMerge L (Λ_nat : ℝ) A hA_psd t)) / ((L : ℝ) ^ m) ≤
        ((2 : ℝ) ^ m * (r : ℝ)) ^ 2 := by
    have hEx :
        (∑ x : Fin m → Fin L → Bool, frobNormSq (A x)) / ((2 : ℝ) ^ (m * L)) ≤ (r : ℝ) ^ 2 := by
      have hcardX : (Fintype.card (Fin m → Fin L → Bool) : ℝ) = (2 : ℝ) ^ (m * L) := by
        simp [Fintype.card_bool, Fintype.card_fin, pow_mul, mul_comm]
      rw [div_le_iff₀ (by positivity)]
      calc ∑ x : Fin m → Fin L → Bool, frobNormSq (A x)
          ≤ ∑ _x : Fin m → Fin L → Bool, (r : ℝ) ^ 2 := Finset.sum_le_sum fun x _ => hA_frob_sq x
        _ = (r : ℝ) ^ 2 * (2 : ℝ) ^ (m * L) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardX, mul_comm]
    calc (∑ t : Fin m → Fin L, frobNormSq (iterMerge L (Λ_nat : ℝ) A hA_psd t)) / ((L : ℝ) ^ m)
        ≤ (4 : ℝ) ^ m * ((∑ x : Fin m → Fin L → Bool, frobNormSq (A x)) / ((2 : ℝ) ^ (m * L))) :=
          hmean
      _ ≤ (4 : ℝ) ^ m * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hEx (by positivity)
      _ = ((2 : ℝ) ^ m * (r : ℝ)) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
  have hex_t : ∃ tStar : Fin m → Fin L,
      frobNorm (iterMerge L (Λ_nat : ℝ) A hA_psd tStar) ≤ (2 : ℝ) ^ m * (r : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hL_pow_pos : (0 : ℝ) < (L : ℝ) ^ m := by
      have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      positivity
    have hcardT : (Fintype.card (Fin m → Fin L) : ℝ) = (L : ℝ) ^ m := by
      simp [Fintype.card_fin]
    have hstrict :
        ((2 : ℝ) ^ m * (r : ℝ)) ^ 2 * (L : ℝ) ^ m <
          ∑ t : Fin m → Fin L, frobNormSq (iterMerge L (Λ_nat : ℝ) A hA_psd t) := by
      have hne : (Finset.univ : Finset (Fin m → Fin L)).Nonempty :=
        ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
      calc ((2 : ℝ) ^ m * (r : ℝ)) ^ 2 * (L : ℝ) ^ m
          = ∑ _t : Fin m → Fin L, ((2 : ℝ) ^ m * (r : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardT, mul_comm]
        _ < ∑ t : Fin m → Fin L, frobNormSq (iterMerge L (Λ_nat : ℝ) A hA_psd t) := by
            refine Finset.sum_lt_sum_of_nonempty hne fun t _ => ?_
            rw [← frobNorm_sq]
            exact pow_lt_pow_left₀ (hnone t) (by positivity) (by norm_num)
    have hdiv_lt : ((2 : ℝ) ^ m * (r : ℝ)) ^ 2 <
        (∑ t : Fin m → Fin L, frobNormSq (iterMerge L (Λ_nat : ℝ) A hA_psd t)) / ((L : ℝ) ^ m) :=
      (lt_div_iff₀ hL_pow_pos).mpr hstrict
    linarith
  obtain ⟨tStar, htStar_norm⟩ := hex_t
  let W := iterMerge L (Λ_nat : ℝ) A hA_psd tStar
  have hW_psd : W.PosSemidef := iterMerge_posSemidef L (Λ_nat : ℝ) A hA_psd tStar
  let Q := blockPairing W (B tStar)
  have hQ_psd : Q.PosSemidef := blockPairing_posSemidef hW_psd (hB_psd tStar)
  have hQ_bound : ∀ S U : Finset (Fin m), |Q S U| ≤ (2 : ℝ) ^ m * (r : ℝ) * H := fun S U => by
    calc |Q S U| ≤ frobNorm W * (B tStar).trace := blockPairing_entry_abs_le W (hB_psd tStar) S U
      _ ≤ ((2 : ℝ) ^ m * (r : ℝ)) * H :=
          mul_le_mul htStar_norm (hB_tr tStar)
            ((frobNorm_nonneg _).trans (frobNorm_le_trace_of_posSemidef (hB_psd tStar)))
            (by positivity)
  -- Step 2: Fiber conditional mean `g(z)`
  let g : Finset (Fin m) → ℝ := fun z =>
    (fiberAvg m L A tStar (finsetBoolEquiv m z) * B tStar).trace
  have hg_expand : ∀ z : Finset (Fin m),
      g z = ∑ S : Finset (Fin m), ∑ U : Finset (Fin m),
        (1 / (Λ_nat : ℝ)) ^ (S.card + U.card) * Q S U * monomial S z * monomial U z := by
    intro z
    dsimp only [g, Q]
    rw [← iterMerge_compress_eq_fiberAvg L hΛ_real_pos.ne' A hA_psd tStar (finsetBoolEquiv m z)]
    exact kronCompress_trace_eq_blockPairing W (B tStar) (Λ_nat : ℝ) z
  have hg_interval : ∀ z : Finset (Fin m),
      (1 - p.ε) * targetFOnBits p.C m z ≤ g z ∧ g z ≤ (1 + p.ε) * targetFOnBits p.C m z := by
    intro z
    let Fz := (Finset.univ : Finset (Fin m → Fin L → Bool)).filter
      (fun x => ∀ i : Fin m, x i (tStar i) = finsetBoolEquiv m z i)
    have hcard_Fz : (Fz.card : ℝ) * ((2 : ℝ) ^ m / (2 : ℝ) ^ (m * L)) = 1 := by
      have hnat : (Fz.card : ℝ) * (2 : ℝ) ^ m = (2 : ℝ) ^ (m * L) := by
        exact_mod_cast card_fiber_mul_two_pow tStar (finsetBoolEquiv m z)
      have hne : (2 : ℝ) ^ (m * L) ≠ 0 := by positivity
      field_simp [hne]; linarith
    have hg_sum : g z = ((2 : ℝ) ^ m / (2 : ℝ) ^ (m * L)) * ∑ x ∈ Fz, (A x * B tStar).trace := by
      dsimp only [g, fiberAvg, Fz]
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum,
        Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    have hsel : ∀ x ∈ Fz, selectedSet x tStar = z := by
      intro x hx
      have hcond := (Finset.mem_filter.mp hx).2
      ext i
      simp only [selectedSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := hcond i
      simp only [finsetBoolEquiv, Equiv.coe_fn_mk] at hi
      rw [hi, decide_eq_true_eq]
    rw [hg_sum]
    constructor
    · calc (1 - p.ε) * targetFOnBits p.C m z
          = ((2 : ℝ) ^ m / (2 : ℝ) ^ (m * L)) *
              ∑ _x ∈ Fz, (1 - p.ε) * targetFOnBits p.C m z := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm ((2 : ℝ) ^ m / _),
              hcard_Fz, one_mul]
        _ ≤ ((2 : ℝ) ^ m / (2 : ℝ) ^ (m * L)) * ∑ x ∈ Fz, (A x * B tStar).trace := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum fun x hx => ?_
            rw [← hsel x hx]
            exact happrox_lo x tStar
    · calc ((2 : ℝ) ^ m / (2 : ℝ) ^ (m * L)) * ∑ x ∈ Fz, (A x * B tStar).trace
          ≤ ((2 : ℝ) ^ m / (2 : ℝ) ^ (m * L)) *
              ∑ _x ∈ Fz, (1 + p.ε) * targetFOnBits p.C m z := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum fun x hx => ?_
            rw [← hsel x hx]
            exact happrox_hi x tStar
        _ = (1 + p.ε) * targetFOnBits p.C m z := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm ((2 : ℝ) ^ m / _),
              hcard_Fz, one_mul]
  -- Step 3: Split `g = gPrin + gTail`
  let gPrin : Finset (Fin m) → ℝ := fun z =>
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ p.s),
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin m) => U.card ≤ p.s),
        (1 / (Λ_nat : ℝ)) ^ (S.card + U.card) * Q S U * monomial S z * monomial U z
  let gTail : Finset (Fin m) → ℝ := fun z =>
    ∑ pSU ∈ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
        (fun pSU => ¬ (pSU.1.card ≤ p.s ∧ pSU.2.card ≤ p.s)),
      (1 / (Λ_nat : ℝ)) ^ (pSU.1.card + pSU.2.card) * Q pSU.1 pSU.2 *
        monomial (pSU.1 ∪ pSU.2) z
  have hg_split : ∀ z : Finset (Fin m), g z = gPrin z + gTail z := by
    intro z
    rw [hg_expand z]
    have hprod_sum :
        (∑ S : Finset (Fin m), ∑ U : Finset (Fin m),
            (1 / (Λ_nat : ℝ)) ^ (S.card + U.card) * Q S U * monomial S z * monomial U z) =
          ∑ pSU : Finset (Fin m) × Finset (Fin m),
            (1 / (Λ_nat : ℝ)) ^ (pSU.1.card + pSU.2.card) * Q pSU.1 pSU.2 *
              monomial (pSU.1 ∪ pSU.2) z := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun U _ => ?_
      rw [mul_assoc _ (monomial S z), monomial_mul]
    rw [hprod_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun pSU : Finset (Fin m) × Finset (Fin m) => pSU.1.card ≤ p.s ∧ pSU.2.card ≤ p.s)]
    congr 1
    dsimp only [gPrin]
    have hfilt :
        (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
            (fun pSU => pSU.1.card ≤ p.s ∧ pSU.2.card ≤ p.s) =
          (Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ p.s)) ×ˢ
            (Finset.univ.filter (fun U : Finset (Fin m) => U.card ≤ p.s)) := by
      ext ⟨S, U⟩; simp
    rw [hfilt, Finset.sum_product]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun U _ => ?_
    rw [mul_assoc _ (monomial S z), monomial_mul]
  have hD_prin : 0 ≤ signedSliceExpect p.T p.s gPrin :=
    blockPairing_prin_signedSliceExpect_nonneg p Q hQ_psd (Λ_nat : ℝ)
  have hD_tail :
      |signedSliceExpect p.T p.s gTail| ≤
        5 * (8 : ℝ) ^ m * (r : ℝ) * H / ((Λ_nat : ℝ) ^ (p.s + 1)) := by
    let TailIdx := (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
      (fun pSU => ¬ (pSU.1.card ≤ p.s ∧ pSU.2.card ≤ p.s))
    have hcard_tail : (TailIdx.card : ℝ) ≤ (4 : ℝ) ^ m := by
      have hle : TailIdx.card ≤ Fintype.card (Finset (Fin m) × Finset (Fin m)) :=
        Finset.card_le_univ TailIdx
      have hcard_all : Fintype.card (Finset (Fin m) × Finset (Fin m)) = 4 ^ m := by
        rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]; norm_num
      exact_mod_cast hle.trans_eq hcard_all
    have hD_tail_eq :
        signedSliceExpect p.T p.s gTail =
          ∑ pSU ∈ TailIdx,
            (1 / (Λ_nat : ℝ)) ^ (pSU.1.card + pSU.2.card) * Q pSU.1 pSU.2 *
              signedSliceExpect p.T p.s (monomial (pSU.1 ∪ pSU.2)) := by
      refine (signedSliceExpect_sum p.T p.s TailIdx
        (fun pSU z => (1 / (Λ_nat : ℝ)) ^ (pSU.1.card + pSU.2.card) * Q pSU.1 pSU.2 *
          monomial (pSU.1 ∪ pSU.2) z)).trans ?_
      refine Finset.sum_congr rfl fun pSU _ => ?_
      exact signedSliceExpect_smul p.T p.s
        ((1 / (Λ_nat : ℝ)) ^ (pSU.1.card + pSU.2.card) * Q pSU.1 pSU.2)
        (monomial (pSU.1 ∪ pSU.2))
    rw [hD_tail_eq]
    calc |∑ pSU ∈ TailIdx,
            (1 / (Λ_nat : ℝ)) ^ (pSU.1.card + pSU.2.card) * Q pSU.1 pSU.2 *
              signedSliceExpect p.T p.s (monomial (pSU.1 ∪ pSU.2))|
        ≤ ∑ pSU ∈ TailIdx,
            |(1 / (Λ_nat : ℝ)) ^ (pSU.1.card + pSU.2.card) * Q pSU.1 pSU.2 *
              signedSliceExpect p.T p.s (monomial (pSU.1 ∪ pSU.2))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _pSU ∈ TailIdx,
            (1 / (Λ_nat : ℝ)) ^ (p.s + 1) * ((2 : ℝ) ^ m * (r : ℝ) * H) * 5 := by
          refine Finset.sum_le_sum fun pSU hpSU => ?_
          rw [abs_mul, abs_mul]
          have hdeg_ge : p.s + 1 ≤ pSU.1.card + pSU.2.card := by
            have hnot := (Finset.mem_filter.mp hpSU).2
            omega
          have hpow_le : (1 / (Λ_nat : ℝ)) ^ (pSU.1.card + pSU.2.card) ≤
              (1 / (Λ_nat : ℝ)) ^ (p.s + 1) := by
            have hle1 : 1 / (Λ_nat : ℝ) ≤ 1 := by
              rw [div_le_one hΛ_real_pos]; exact_mod_cast hΛ_pos
            exact pow_le_pow_of_le_one (by positivity) hle1 hdeg_ge
          have hDmon : |signedSliceExpect p.T p.s (monomial (pSU.1 ∪ pSU.2))| ≤ 5 := by
            have h := abs_signedSliceExpect_le hT10 p.hs_pos (by norm_num : (0 : ℝ) ≤ 1)
              (abs_monomial_le_one (m := 2 * p.T * p.s + 1) (pSU.1 ∪ pSU.2))
            exact h.trans_eq (mul_one 5)
          rw [abs_of_nonneg (by positivity : 0 ≤ (1 / (Λ_nat : ℝ)) ^ (pSU.1.card + pSU.2.card))]
          have h12 := mul_le_mul hpow_le (hQ_bound pSU.1 pSU.2) (abs_nonneg _) (by positivity)
          exact mul_le_mul h12 hDmon (abs_nonneg _)
            (mul_nonneg (by positivity) (by unfold H loop2EntryBound; positivity))
      _ = (TailIdx.card : ℝ) * ((1 / (Λ_nat : ℝ)) ^ (p.s + 1) * ((2 : ℝ) ^ m * (r : ℝ) * H) * 5) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 : ℝ) ^ m * ((1 / (Λ_nat : ℝ)) ^ (p.s + 1) * ((2 : ℝ) ^ m * (r : ℝ) * H) * 5) := by
          refine mul_le_mul_of_nonneg_right hcard_tail ?_
          unfold H loop2EntryBound; positivity
      _ = 5 * (8 : ℝ) ^ m * (r : ℝ) * H / ((Λ_nat : ℝ) ^ (p.s + 1)) := by
          have h42 : (4 : ℝ) ^ m * (2 : ℝ) ^ m = (8 : ℝ) ^ m := by rw [← mul_pow]; norm_num
          rw [one_div, inv_pow]
          calc (4 : ℝ) ^ m * (((Λ_nat : ℝ) ^ (p.s + 1))⁻¹ * ((2 : ℝ) ^ m * (r : ℝ) * H) * 5)
              = 5 * ((4 : ℝ) ^ m * (2 : ℝ) ^ m) * (r : ℝ) * H * ((Λ_nat : ℝ) ^ (p.s + 1))⁻¹ := by
                ring
            _ = 5 * (8 : ℝ) ^ m * (r : ℝ) * H / ((Λ_nat : ℝ) ^ (p.s + 1)) := by
                rw [h42, div_eq_mul_inv]
  have hdet := signedSliceExpect_relative_error_detection p g
    (fun z => (hg_interval z).1) (fun z => (hg_interval z).2)
  have hDg_lt : signedSliceExpect p.T p.s g < -8 := lt_of_le_of_lt hdet.1 hdet.2
  have hDg_eq : signedSliceExpect p.T p.s g =
      signedSliceExpect p.T p.s gPrin + signedSliceExpect p.T p.s gTail := by
    have hfun : g = fun z => gPrin z + gTail z := funext hg_split
    have h1 : signedSliceExpect p.T p.s g = signedSliceExpect p.T p.s (fun z => gPrin z + gTail z) :=
      congrArg (signedSliceExpect p.T p.s) hfun
    rw [h1]
    exact signedSliceExpect_add p.T p.s gPrin gTail
  have hneg_tail : -signedSliceExpect p.T p.s gTail ≤ |signedSliceExpect p.T p.s gTail| :=
    neg_le_abs _
  linarith

/-- **Explicit Exponential Robust PSD Rank Lower Bound (Normalized, `92N` Loop 2):**
Every normalized `(1 ± ε)` relative-error PSD factorization of the lifted Seam 92N matrix
satisfies `2 ^ p.m < r` for **every** `p : Loop1Params`. -/
theorem robust_psd_rank_normalized_exp_lb (p : Loop1Params)
    {r : ℕ}
    (A : (Fin p.m → Fin (loop2TableLen p) → Bool) → Matrix (Fin r) (Fin r) ℝ)
    (B : (Fin p.m → Fin (loop2TableLen p)) → Matrix (Fin r) (Fin r) ℝ)
    (hA_psd : ∀ x, (A x).PosSemidef) (hB_psd : ∀ t, (B t).PosSemidef)
    (hA_tr : ∀ x, (A x).trace ≤ (r : ℝ)) (hB_tr : ∀ t, (B t).trace ≤ loop2EntryBound p)
    (happrox_lo : ∀ x t,
      (1 - p.ε) * targetFOnBits p.C p.m (selectedSet x t) ≤ (A x * B t).trace)
    (happrox_hi : ∀ x t,
      (A x * B t).trace ≤ (1 + p.ε) * targetFOnBits p.C p.m (selectedSet x t)) :
    2 ^ p.m < r := by
  have hcontra := robust_psd_rank_normalized_contradiction p A B hA_psd hB_psd hA_tr hB_tr
    happrox_lo happrox_hi
  by_contra hle
  push Not at hle
  have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ p.m := by exact_mod_cast hle
  have hΛ_pow : ((loop2Lambda p : ℝ) ^ (p.s + 1)) =
      (2 : ℝ) ^ (4 * p.m) * (2 : ℝ) ^ (8 * p.T + 4 * p.s) := by
    unfold loop2Lambda Loop1Params.m
    have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [Nat.cast_pow, Nat.cast_ofNat, h16, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring
  have h82 : (8 : ℝ) ^ p.m * (2 : ℝ) ^ p.m = (2 : ℝ) ^ (4 * p.m) := by
    rw [← mul_pow, show (8 : ℝ) * 2 = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, mul_comm]
  -- Bound `5 * H ≤ 8 * 2^(8 * T + 4 * s)`
  have h5H_le : 5 * loop2EntryBound p ≤ 8 * (2 : ℝ) ^ (8 * p.T + 4 * p.s) := by
    unfold loop2EntryBound
    have hT800 := p.T_ge_800
    have hs1 := p.hs_pos
    have hC_le : p.C ≤ p.T ^ 2 := by
      unfold Loop1Params.C
      have := p.hT_ge
      omega
    have hm_le : p.m ≤ 3 * p.T * p.s := by
      unfold Loop1Params.m
      nlinarith
    have hnat_bound : 10 * (1 + p.C * p.m ^ 2) ≤ 8 * 2 ^ (8 * p.T + 4 * p.s) := by
      have h1 : p.C * p.m ^ 2 ≤ 9 * p.T ^ 4 * p.s ^ 2 := by
        calc p.C * p.m ^ 2
            ≤ p.T ^ 2 * (3 * p.T * p.s) ^ 2 :=
              Nat.mul_le_mul hC_le (Nat.pow_le_pow_left hm_le 2)
          _ = 9 * p.T ^ 4 * p.s ^ 2 := by ring
      have hTpow : p.T ≤ 2 ^ p.T := Nat.le_of_lt Nat.lt_two_pow_self
      have hspow : p.s ≤ 2 ^ p.s := Nat.le_of_lt Nat.lt_two_pow_self
      have hT4 : p.T ^ 4 ≤ 2 ^ (4 * p.T) := by
        calc p.T ^ 4 ≤ (2 ^ p.T) ^ 4 := Nat.pow_le_pow_left hTpow 4
          _ = 2 ^ (4 * p.T) := by rw [← pow_mul, mul_comm]
      have hs2 : p.s ^ 2 ≤ 2 ^ (2 * p.s) := by
        calc p.s ^ 2 ≤ (2 ^ p.s) ^ 2 := Nat.pow_le_pow_left hspow 2
          _ = 2 ^ (2 * p.s) := by rw [← pow_mul, mul_comm]
      have h100 : 100 ≤ 2 ^ (4 * p.T) := by
        have h7 : 7 ≤ 4 * p.T := by omega
        calc 100 ≤ 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (4 * p.T) := Nat.pow_le_pow_right (by norm_num) h7
      have h2s : 1 ≤ 2 ^ (2 * p.s) := Nat.one_le_pow _ 2 (by norm_num)
      calc 10 * (1 + p.C * p.m ^ 2)
          ≤ 10 * (1 + 9 * p.T ^ 4 * p.s ^ 2) := by omega
        _ ≤ 100 * p.T ^ 4 * p.s ^ 2 := by
            have h1pos : 1 ≤ p.T ^ 4 * p.s ^ 2 :=
              Nat.mul_pos (pow_pos (by omega) 4) (pow_pos (by omega) 2)
            have hL : 10 * (1 + 9 * p.T ^ 4 * p.s ^ 2) = 10 + 90 * (p.T ^ 4 * p.s ^ 2) := by ring
            have hR : 100 * p.T ^ 4 * p.s ^ 2 = 100 * (p.T ^ 4 * p.s ^ 2) := by ring
            omega
        _ ≤ 2 ^ (4 * p.T) * 2 ^ (4 * p.T) * 2 ^ (2 * p.s) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul h100 hT4) hs2
        _ = 2 ^ (8 * p.T + 2 * p.s) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
        _ ≤ 8 * 2 ^ (8 * p.T + 4 * p.s) := by
            have hmono : 2 ^ (8 * p.T + 2 * p.s) ≤ 2 ^ (8 * p.T + 4 * p.s) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
    have hreal : (10 : ℝ) * (1 + (p.C : ℝ) * (p.m : ℝ) ^ 2) ≤
        8 * (2 : ℝ) ^ (8 * p.T + 4 * p.s) := by exact_mod_cast hnat_bound
    linarith
  have hΛ_pos_pow : (0 : ℝ) < (loop2Lambda p : ℝ) ^ (p.s + 1) := by
    have : (0 : ℝ) < (loop2Lambda p : ℝ) := by
      exact_mod_cast (show 0 < loop2Lambda p by have := loop2Lambda_pos p; omega)
    positivity
  have hmul := (lt_div_iff₀ hΛ_pos_pow).mp hcontra
  have hstep :
      5 * (8 : ℝ) ^ p.m * (r : ℝ) * loop2EntryBound p ≤
        8 * ((loop2Lambda p : ℝ) ^ (p.s + 1)) := by
    calc 5 * (8 : ℝ) ^ p.m * (r : ℝ) * loop2EntryBound p
        ≤ 5 * (8 : ℝ) ^ p.m * (2 : ℝ) ^ p.m * loop2EntryBound p := by
          have hHnn : 0 ≤ loop2EntryBound p := by unfold loop2EntryBound; positivity
          have h58 : 0 ≤ 5 * (8 : ℝ) ^ p.m := by positivity
          have := mul_le_mul_of_nonneg_left hr_le h58
          exact mul_le_mul_of_nonneg_right this hHnn
      _ = (2 : ℝ) ^ (4 * p.m) * (5 * loop2EntryBound p) := by
          have : 5 * (8 : ℝ) ^ p.m * (2 : ℝ) ^ p.m * loop2EntryBound p =
              ((8 : ℝ) ^ p.m * (2 : ℝ) ^ p.m) * (5 * loop2EntryBound p) := by ring
          rw [this, h82]
      _ ≤ (2 : ℝ) ^ (4 * p.m) * (8 * (2 : ℝ) ^ (8 * p.T + 4 * p.s)) :=
          mul_le_mul_of_nonneg_left h5H_le (by positivity)
      _ = 8 * ((loop2Lambda p : ℝ) ^ (p.s + 1)) := by rw [hΛ_pow]; ring
  linarith

/-- **Unconditional All-`ε` Exponential Robust PSD Rank Lower Bound (`92N` Loops 1–2):**
For **EVERY** fixed `0 ≤ ε < 1` (encoded in `p : Loop1Params`), **ANY** order `r : ℕ`, and
**ANY** (unnormalized!) PSD matrices `A_x, B_t ∈ ℝ^{r × r}` satisfying the pointwise
relative-error approximation `(1 - ε) f(x_t) ≤ tr(A_x B_t) ≤ (1 + ε) f(x_t)` for all
tables `x` and addresses `t`, we have **`2 ^ p.m < r`**! -/
theorem robust_psd_rank_unconditional_exp_lb (p : Loop1Params)
    {r : ℕ}
    (A : (Fin p.m → Fin (loop2TableLen p) → Bool) → Matrix (Fin r) (Fin r) ℝ)
    (B : (Fin p.m → Fin (loop2TableLen p)) → Matrix (Fin r) (Fin r) ℝ)
    (hA_psd : ∀ x, (A x).PosSemidef) (hB_psd : ∀ t, (B t).PosSemidef)
    (happrox_lo : ∀ x t,
      (1 - p.ε) * targetFOnBits p.C p.m (selectedSet x t) ≤ (A x * B t).trace)
    (happrox_hi : ∀ x t,
      (A x * B t).trace ≤ (1 + p.ε) * targetFOnBits p.C p.m (selectedSet x t)) :
    2 ^ p.m < r := by
  have hH_nn : 0 ≤ loop2EntryBound p := by unfold loop2EntryBound; positivity
  have hbound : ∀ x t, (A x * B t).trace ≤ loop2EntryBound p := fun x t =>
    (happrox_hi x t).trans (targetFOnBits_mul_one_add_eps_le_H p (selectedSet x t))
  obtain ⟨r', hr', A', B', hA'_psd, hB'_psd, htr_eq, hA'_tr, hB'_tr⟩ :=
    normalize_psd_factorization A B hA_psd hB_psd hH_nn hbound
  have hr'_gt : 2 ^ p.m < r' :=
    robust_psd_rank_normalized_exp_lb p A' B' hA'_psd hB'_psd hA'_tr hB'_tr
      (fun x t => by rw [htr_eq]; exact happrox_lo x t)
      (fun x t => by rw [htr_eq]; exact happrox_hi x t)
  omega

end PowersStormerMerge

/-!
## Engine 4: Sharp Quadratic-Midpoint Ordinary Rank Obstruction & Exact Lift Rank (`92N` Loop 2)

Proves:
1. **Midpoint-Quadratic Full Pair Support Obstruction:** For any odd `m ≥ 3`, if a multilinear
   quadratic `q(y) = c + ∑_k ℓ_k y_k + ∑_{a < b} p_{ab} y_a y_b` is nonnegative on `{-1, 1}^m`
   and has negative midpoint evaluation `c - P / (m - 1) < 0` (where `P = ∑_{a < b} p_{ab}`),
   then **every** pair coefficient `p_{ab}` (`a < b`) is nonzero — certified via the
   `(m - 1)`-balanced coordinate-copying witness where all first moments vanish and every
   other pair has moment `-1 / (m - 2)`.
2. **Exact Independent-Index-Lift Ordinary Rank:** For `m ≥ 2`, `L ≥ 1`, and any multilinear
   quadratic with full pair support (`∀ i < j, c2 i j ≠ 0`), its independent-index-lifted
   matrix `M(x, t) = f(x_1(t_1), ..., x_m(t_m))` has exact real matrix rank
   `M.rank = 1 + m * (L - 1) + Nat.choose m 2 * (L - 1) ^ 2`.
3. **Seam 92N Loops 1–2 Master Theorem (`2^{Ω_ε(√d)}` Robust PSD Rank):** Connects the lifted
   Seam 92N target matrix `M_f` to Engines 1–4, proving simultaneously its exact ordinary rank
   `d = 1 + m(L - 1) + C(m, 2)(L - 1)^2` and the unconditional all-`ε` robust PSD rank lower
   bound `2 ^ m < r` and `(2 : ℝ) ^ (Real.sqrt d / L) < r` for every `p : Loop1Params`.
-/

section QuadraticMidpointObstruction

/-- Real sign `±1` of a boolean. -/
def signOfBool (b : Bool) : ℝ := if b then 1 else -1

/-- Real bit `0`/`1` of a boolean. -/
def bitReal (b : Bool) : ℝ := if b then 1 else 0

/-- Real sign `±1` of membership in a subset `z : Finset (Fin m)`. -/
def signOfSubset {m : ℕ} (z : Finset (Fin m)) (k : Fin m) : ℝ :=
  if k ∈ z then 1 else -1

/-- Finset of all strictly ordered pairs `(a, b)` in `Fin m × Fin m`. -/
def orderedPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)

/-- Multilinear quadratic polynomial on sign coordinates `y : Fin m → ℝ`:
`c + ∑_k ℓ_k y_k + ∑_{a < b} q_{ab} y_a y_b`. -/
def quadSign {m : ℕ} (c : ℝ) (ℓ : Fin m → ℝ) (q : Fin m → Fin m → ℝ) (y : Fin m → ℝ) : ℝ :=
  c + ∑ k : Fin m, ℓ k * y k + ∑ e ∈ orderedPairs m, q e.1 e.2 * y e.1 * y e.2

/-- Total pair-coefficient sum `P = ∑_{a < b} q_{ab}`. -/
def quadPairSum {m : ℕ} (q : Fin m → Fin m → ℝ) : ℝ :=
  ∑ e ∈ orderedPairs m, q e.1 e.2

theorem signOfBool_sq (b : Bool) : signOfBool b ^ 2 = 1 := by
  cases b <;> norm_num [signOfBool]

theorem signOfBool_not (b : Bool) : signOfBool (!b) = -signOfBool b := by
  cases b <;> norm_num [signOfBool]

theorem bitReal_sq (b : Bool) : bitReal b ^ 2 = bitReal b := by
  cases b <;> norm_num [bitReal]

theorem signOfSubset_eq_monomial {m : ℕ} (z : Finset (Fin m)) (k : Fin m) :
    signOfSubset z k = 2 * monomial ({k} : Finset (Fin m)) z - 1 := by
  unfold signOfSubset monomial
  by_cases hk : k ∈ z
  · have hsub : ({k} : Finset (Fin m)) ⊆ z := Finset.singleton_subset_iff.mpr hk
    rw [ite_eq_left hk, ite_eq_left hsub]; ring
  · have hsub : ¬ ({k} : Finset (Fin m)) ⊆ z := by simpa [Finset.singleton_subset_iff] using hk
    rw [ite_eq_right hk, ite_eq_right hsub]; ring

/-- Uniform sum of a single sign coordinate over `{0, 1}^m` vanishes. -/
theorem sum_signOfBool_eq_zero {m : ℕ} (k : Fin m) :
    ∑ b : Fin m → Bool, signOfBool (b k) = 0 := by
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun b => Function.update b k (!b k)
      invFun := fun b => Function.update b k (!b k)
      left_inv := fun b => by
        funext r
        by_cases hr : r = k
        · subst hr; simp
        · simp [Function.update_of_ne hr]
      right_inv := fun b => by
        funext r
        by_cases hr : r = k
        · subst hr; simp
        · simp [Function.update_of_ne hr] }
  have hneg :
      ∑ b : Fin m → Bool, signOfBool (b k) = - ∑ b : Fin m → Bool, signOfBool (b k) := by
    calc ∑ b : Fin m → Bool, signOfBool (b k)
        = ∑ b : Fin m → Bool, signOfBool (flip b k) := (flip.sum_comp _).symm
      _ = ∑ b : Fin m → Bool, -signOfBool (b k) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [flip, signOfBool_not]
      _ = - ∑ b : Fin m → Bool, signOfBool (b k) := by rw [Finset.sum_neg_distrib]
  linarith

/-- Uniform sum of a distinct pair product of sign coordinates over `{0, 1}^m` vanishes. -/
theorem sum_signOfBool_pair_eq_zero {m : ℕ} {a c : Fin m} (hne : a ≠ c) :
    ∑ b : Fin m → Bool, signOfBool (b a) * signOfBool (b c) = 0 := by
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun b => Function.update b a (!b a)
      invFun := fun b => Function.update b a (!b a)
      left_inv := fun b => by
        funext r
        by_cases hr : r = a
        · subst hr; simp
        · simp [Function.update_of_ne hr]
      right_inv := fun b => by
        funext r
        by_cases hr : r = a
        · subst hr; simp
        · simp [Function.update_of_ne hr] }
  have hneg :
      ∑ b : Fin m → Bool, signOfBool (b a) * signOfBool (b c) =
        - ∑ b : Fin m → Bool, signOfBool (b a) * signOfBool (b c) := by
    calc ∑ b : Fin m → Bool, signOfBool (b a) * signOfBool (b c)
        = ∑ b : Fin m → Bool, signOfBool (flip b a) * signOfBool (flip b c) :=
            (flip.sum_comp _).symm
      _ = ∑ b : Fin m → Bool, -(signOfBool (b a) * signOfBool (b c)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [flip, Function.update_of_ne hne.symm, signOfBool_not]
      _ = - ∑ b : Fin m → Bool, signOfBool (b a) * signOfBool (b c) := by
          rw [Finset.sum_neg_distrib]
  linarith

/-- Uniform sum of `quadSign c ℓ q` over `{-1, 1}^m` equals `2^m * c`. -/
theorem sum_quadSign_uniform {m : ℕ} (c : ℝ) (ℓ : Fin m → ℝ) (q : Fin m → Fin m → ℝ) :
    ∑ b : Fin m → Bool, quadSign c ℓ q (fun k => signOfBool (b k)) = (2 : ℝ) ^ m * c := by
  unfold quadSign
  simp only [Finset.sum_add_distrib]
  have hconst : ∑ _b : Fin m → Bool, c = (2 : ℝ) ^ m * c := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hlin : ∑ b : Fin m → Bool, ∑ k : Fin m, ℓ k * signOfBool (b k) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum, sum_signOfBool_eq_zero, mul_zero]
  have hquad :
      ∑ b : Fin m → Bool, ∑ e ∈ orderedPairs m,
          q e.1 e.2 * signOfBool (b e.1) * signOfBool (b e.2) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e he => ?_
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    have hmul :
        ∑ b : Fin m → Bool, q e.1 e.2 * signOfBool (b e.1) * signOfBool (b e.2) =
          q e.1 e.2 * ∑ b : Fin m → Bool, signOfBool (b e.1) * signOfBool (b e.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hmul, sum_signOfBool_pair_eq_zero hlt.ne, mul_zero]
  rw [hconst, hlin, hquad, add_zero, add_zero]

/-- Any multilinear quadratic nonnegative on `{-1, 1}^m` has nonnegative constant term `c ≥ 0`. -/
theorem quadSign_const_nonneg {m : ℕ} {c : ℝ} {ℓ : Fin m → ℝ} {q : Fin m → Fin m → ℝ}
    (hnn : ∀ b : Fin m → Bool, 0 ≤ quadSign c ℓ q (fun k => signOfBool (b k))) :
    0 ≤ c := by
  have hsum_nn : 0 ≤ ∑ b : Fin m → Bool, quadSign c ℓ q (fun k => signOfBool (b k)) :=
    Finset.sum_nonneg fun b _ => hnn b
  rw [sum_quadSign_uniform] at hsum_nn
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  nlinarith

/-- Exact slice-functional evaluation of any multilinear quadratic on signs:
`D(quadSign c ℓ q ∘ signOfSubset) = c - quadPairSum q / (p.m - 1)` for every `p : Loop1Params`. -/
theorem signedSliceExpect_quadSign (p : Loop1Params)
    (c : ℝ) (ℓ : Fin p.m → ℝ) (q : Fin p.m → Fin p.m → ℝ) :
    signedSliceExpect p.T p.s (fun z => quadSign c ℓ q (signOfSubset z)) =
      c - quadPairSum q / ((p.m : ℝ) - 1) := by
  have hT4 := p.T_ge_four
  have hs1 := p.hs_pos
  have hm_ge_3 : 3 ≤ p.m := by
    unfold Loop1Params.m; have := p.T_ge_800; nlinarith
  have hm_pos : (0 : ℝ) < (p.m : ℝ) := by exact_mod_cast (show 0 < p.m by omega)
  have hm1_pos : (0 : ℝ) < (p.m : ℝ) - 1 := by
    have : (1 : ℝ) < (p.m : ℝ) := by exact_mod_cast (show 1 < p.m by omega)
    linarith
  -- `D(1) = 1`
  have hD1 : signedSliceExpect p.T p.s (fun _ => (1 : ℝ)) = 1 := by
    have hmon := signedSliceExpect_monomial (T := p.T) (s := p.s) p.hT_odd hT4 hs1
      (∅ : Finset (Fin (2 * p.T * p.s + 1))) (by simp)
    have hfun : (fun _ : Finset (Fin (2 * p.T * p.s + 1)) => (1 : ℝ)) = monomial ∅ := by
      ext z; simp [monomial]
    rw [hfun, hmon]
    simp [descPoly]
  -- `D(signOfSubset · k) = 0`
  have hDlin : ∀ k : Fin (2 * p.T * p.s + 1),
      signedSliceExpect p.T p.s (fun z => signOfSubset z k) = 0 := by
    intro k
    have hfun : (fun z : Finset (Fin (2 * p.T * p.s + 1)) => signOfSubset z k) =
        fun z => 2 * monomial ({k} : Finset (Fin (2 * p.T * p.s + 1))) z + (-1) * 1 := by
      ext z; rw [signOfSubset_eq_monomial]; ring
    rw [hfun, signedSliceExpect_add, signedSliceExpect_smul, signedSliceExpect_smul, hD1]
    have hmon := signedSliceExpect_monomial (T := p.T) (s := p.s) p.hT_odd hT4 hs1
      ({k} : Finset (Fin (2 * p.T * p.s + 1))) (by simp)
    rw [hmon]
    simp only [Finset.card_singleton, descPoly, Finset.prod_range_one, Nat.cast_zero,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_zero, Nat.descFactorial_one]
    change 2 * (((p.m : ℝ) / 2) / (p.m : ℝ)) + -1 * 1 = 0
    field_simp [hm_pos.ne']; ring
  -- `D(signOfSubset · a * signOfSubset · b) = -1 / (m - 1)` for `a < b`
  have hDpair : ∀ a b : Fin (2 * p.T * p.s + 1), a < b →
      signedSliceExpect p.T p.s (fun z => signOfSubset z a * signOfSubset z b) =
        -1 / ((p.m : ℝ) - 1) := by
    intro a b hab
    have hne : a ≠ b := hab.ne
    have hcard2 : ({a, b} : Finset (Fin (2 * p.T * p.s + 1))).card = 2 :=
      Finset.card_pair hne
    have hfun :
        (fun z : Finset (Fin (2 * p.T * p.s + 1)) => signOfSubset z a * signOfSubset z b) =
        fun z =>
          (4 * monomial ({a, b} : Finset (Fin (2 * p.T * p.s + 1))) z +
            (-2) * monomial ({a} : Finset (Fin (2 * p.T * p.s + 1))) z) +
          ((-2) * monomial ({b} : Finset (Fin (2 * p.T * p.s + 1))) z + 1) := by
      ext z
      rw [signOfSubset_eq_monomial, signOfSubset_eq_monomial]
      have hprod :
          monomial ({a} : Finset (Fin (2 * p.T * p.s + 1))) z *
            monomial ({b} : Finset (Fin (2 * p.T * p.s + 1))) z =
          monomial ({a, b} : Finset (Fin (2 * p.T * p.s + 1))) z := by
        rw [monomial_mul]; congr 1
      linear_combination 4 * hprod
    rw [hfun, signedSliceExpect_add, signedSliceExpect_add, signedSliceExpect_add,
      signedSliceExpect_smul, signedSliceExpect_smul, signedSliceExpect_smul, hD1]
    have hm_ab := signedSliceExpect_monomial (T := p.T) (s := p.s) p.hT_odd hT4 hs1
      ({a, b} : Finset (Fin (2 * p.T * p.s + 1))) (by rw [hcard2]; omega)
    have hm_a := signedSliceExpect_monomial (T := p.T) (s := p.s) p.hT_odd hT4 hs1
      ({a} : Finset (Fin (2 * p.T * p.s + 1))) (by simp)
    have hm_b := signedSliceExpect_monomial (T := p.T) (s := p.s) p.hT_odd hT4 hs1
      ({b} : Finset (Fin (2 * p.T * p.s + 1))) (by simp)
    rw [hm_ab, hm_a, hm_b, hcard2, Finset.card_singleton, Finset.card_singleton]
    have hdesc1 : ∀ x : ℝ, Polynomial.eval x (descPoly 1) = x := by
      intro x; simp [descPoly]
    have hdesc2 : ∀ x : ℝ, Polynomial.eval x (descPoly 2) = x * (x - 1) := by
      intro x
      unfold descPoly
      rw [Finset.prod_range_succ, Finset.prod_range_one]
      simp
    have hdf2 : ((2 * p.T * p.s + 1).descFactorial 2 : ℝ) = (p.m : ℝ) * ((p.m : ℝ) - 1) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      have hpos : 1 ≤ p.m := by unfold Loop1Params.m; omega
      change (((p.m - 1) * p.m : ℕ) : ℝ) = (p.m : ℝ) * ((p.m : ℝ) - 1)
      rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]; ring
    rw [hdesc2, hdesc1, hdf2, Nat.descFactorial_one]
    change 4 * (((p.m : ℝ) / 2 * ((p.m : ℝ) / 2 - 1)) / ((p.m : ℝ) * ((p.m : ℝ) - 1))) +
        (-2) * (((p.m : ℝ) / 2) / (p.m : ℝ)) +
      ((-2) * (((p.m : ℝ) / 2) / (p.m : ℝ)) + 1) = -1 / ((p.m : ℝ) - 1)
    field_simp [hm_pos.ne', hm1_pos.ne']
    ring
  -- Assemble by linearity of `signedSliceExpect`
  have hsplit :
      (fun z : Finset (Fin (2 * p.T * p.s + 1)) => quadSign c ℓ q (signOfSubset z)) =
      fun z =>
        (c * (1 : ℝ) + ∑ k : Fin p.m, ℓ k * signOfSubset z k) +
          ∑ e ∈ orderedPairs p.m, q e.1 e.2 * (signOfSubset z e.1 * signOfSubset z e.2) := by
    ext z; unfold quadSign
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun e _ => by ring
  rw [show signedSliceExpect p.T p.s (fun z => quadSign c ℓ q (signOfSubset z)) =
        signedSliceExpect p.T p.s (fun z =>
          (c * (1 : ℝ) + ∑ k : Fin p.m, ℓ k * signOfSubset z k) +
            ∑ e ∈ orderedPairs p.m, q e.1 e.2 * (signOfSubset z e.1 * signOfSubset z e.2))
      from congrArg (signedSliceExpect p.T p.s) hsplit]
  rw [signedSliceExpect_add, signedSliceExpect_add, signedSliceExpect_smul, hD1, mul_one]
  rw [signedSliceExpect_sum p.T p.s Finset.univ (fun k z => ℓ k * signOfSubset z k)]
  rw [signedSliceExpect_sum p.T p.s (orderedPairs p.m)
    (fun e z => q e.1 e.2 * (signOfSubset z e.1 * signOfSubset z e.2))]
  have hlin0 :
      ∑ k : Fin p.m, signedSliceExpect p.T p.s (fun z => ℓ k * signOfSubset z k) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [signedSliceExpect_smul p.T p.s (ℓ k) (fun z => signOfSubset z k), hDlin k, mul_zero]
  have hquad_val :
      ∑ e ∈ orderedPairs p.m,
          signedSliceExpect p.T p.s (fun z => q e.1 e.2 * (signOfSubset z e.1 * signOfSubset z e.2)) =
        -(quadPairSum q / ((p.m : ℝ) - 1)) := by
    have hterm : ∀ e ∈ orderedPairs p.m,
        signedSliceExpect p.T p.s (fun z => q e.1 e.2 * (signOfSubset z e.1 * signOfSubset z e.2)) =
          q e.1 e.2 * (-1 / ((p.m : ℝ) - 1)) := by
      intro e he
      have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
      rw [signedSliceExpect_smul p.T p.s (q e.1 e.2) (fun z => signOfSubset z e.1 * signOfSubset z e.2),
        hDpair e.1 e.2 hlt]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    unfold quadPairSum
    ring
  rw [hlin0, hquad_val]
  ring

/-- The `(m - 1)`-balanced coordinate-copying boolean assignment built from a subset `B` of
`univ.erase i`: coordinate `i` copies coordinate `j`, and every `r ≠ i` indicates `r ∈ B`. -/
def balancedCopyWitness {m : ℕ} (i j : Fin m) (B : Finset (Fin m)) : Fin m → Bool :=
  fun r => if r = i then decide (j ∈ B) else decide (r ∈ B)

/-- **Sharp Quadratic-Midpoint Obstruction (`92N` Loop 2):**
Let `m = 2 k + 1` be any odd integer with `m ≥ 3` (`k ≥ 1`). If a multilinear quadratic
`quadSign c ℓ q` is nonnegative everywhere on `{-1, 1}^m` and has strictly negative midpoint
evaluation `c - quadPairSum q / (m - 1) < 0`, then **every** pair coefficient is nonzero:
`∀ i j, i < j → q i j ≠ 0`. -/
theorem midpoint_quadratic_full_pair_support {k : ℕ} (hk : 1 ≤ k)
    {c : ℝ} {ℓ : Fin (2 * k + 1) → ℝ} {q : Fin (2 * k + 1) → Fin (2 * k + 1) → ℝ}
    (hnn : ∀ b : Fin (2 * k + 1) → Bool, 0 ≤ quadSign c ℓ q (fun r => signOfBool (b r)))
    (hmid : c - quadPairSum q / (((2 * k + 1 : ℕ) : ℝ) - 1) < 0) :
    ∀ i j : Fin (2 * k + 1), i < j → q i j ≠ 0 := by
  intro i j hij hq0
  let m := 2 * k + 1
  let U : Finset (Fin m) := Finset.univ.erase i
  have hU_card : U.card = 2 * k := by
    simp [U, m]
  let Bal : Finset (Finset (Fin m)) := U.powersetCard k
  have hBal_card : Bal.card = Nat.choose (2 * k) k := by
    rw [Finset.card_powersetCard, hU_card]
  have hBal_pos : (0 : ℝ) < (Bal.card : ℝ) := by
    rw [hBal_card]
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k)
  let yB : Finset (Fin m) → Fin m → ℝ := fun B r => signOfBool (balancedCopyWitness i j B r)
  have hyB_of_ne : ∀ B : Finset (Fin m), ∀ r : Fin m, r ≠ i →
      yB B r = if r ∈ B then 1 else -1 := by
    intro B r hr
    unfold yB balancedCopyWitness signOfBool
    rw [ite_eq_right hr]
    by_cases hmem : r ∈ B <;> simp [hmem]
  have hyB_i : ∀ B : Finset (Fin m), yB B i = yB B j := by
    intro B
    unfold yB balancedCopyWitness signOfBool
    rw [ite_eq_left rfl, ite_eq_right hij.ne']
  have hjU : j ∈ U := Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩
  -- Step 1: Every first moment vanishes over `Bal` via complement involution `B ↦ U \ B`
  have hfirst_zero : ∀ r : Fin m, ∑ B ∈ Bal, yB B r = 0 := by
    have hU_first : ∀ r ∈ U, ∑ B ∈ Bal, yB B r = 0 := by
      intro r hr
      have hrne : r ≠ i := (Finset.mem_erase.mp hr).1
      have hneg : ∑ B ∈ Bal, yB B r = - ∑ B ∈ Bal, yB B r := by
        calc ∑ B ∈ Bal, yB B r
            = ∑ B ∈ Bal, yB (U \ B) r := by
                refine Finset.sum_bij (fun B _ => U \ B) ?_ ?_ ?_
                  (fun B hB => by rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hB).1])
                · intro B hB
                  obtain ⟨hBU, hBcard⟩ := Finset.mem_powersetCard.mp hB
                  refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
                  rw [Finset.card_sdiff_of_subset hBU, hU_card, hBcard]; omega
                · intro B₁ hB₁ B₂ hB₂ heq
                  have h1 := (Finset.mem_powersetCard.mp hB₁).1
                  have h2 := (Finset.mem_powersetCard.mp hB₂).1
                  calc B₁ = U \ (U \ B₁) := (Finset.sdiff_sdiff_eq_self h1).symm
                    _ = U \ (U \ B₂) := by rw [heq]
                    _ = B₂ := Finset.sdiff_sdiff_eq_self h2
                · intro B hB
                  obtain ⟨hBU, hBcard⟩ := Finset.mem_powersetCard.mp hB
                  refine ⟨U \ B, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩,
                    Finset.sdiff_sdiff_eq_self hBU⟩
                  rw [Finset.card_sdiff_of_subset hBU, hU_card, hBcard]; omega
          _ = ∑ B ∈ Bal, -yB B r := by
                refine Finset.sum_congr rfl fun B _ => ?_
                rw [hyB_of_ne (U \ B) r hrne, hyB_of_ne B r hrne]
                by_cases hmem : r ∈ B
                · have hnot : r ∉ U \ B := fun h => (Finset.mem_sdiff.mp h).2 hmem
                  rw [ite_eq_right hnot, ite_eq_left hmem]
                · have hin : r ∈ U \ B := Finset.mem_sdiff.mpr ⟨hr, hmem⟩
                  rw [ite_eq_left hin, ite_eq_right hmem]; norm_num
          _ = - ∑ B ∈ Bal, yB B r := by rw [Finset.sum_neg_distrib]
      linarith
    intro r
    by_cases hri : r = i
    · subst hri
      simp_rw [hyB_i]
      exact hU_first j hjU
    · exact hU_first r (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩)
  -- Step 2: Every distinct pair in `U` has the same second moment `-Bal.card / (2 * k - 1)`
  let sumPair : Fin m → Fin m → ℝ := fun u v => ∑ B ∈ Bal, yB B u * yB B v
  have hsumPair_perm : ∀ (σ : Equiv.Perm (Fin m)), σ i = i →
      ∀ u v : Fin m, u ∈ U → v ∈ U → sumPair (σ u) (σ v) = sumPair u v := by
    intro σ hσi u v hu hv
    have hU_inv : ∀ x : Fin m, σ x ∈ U ↔ x ∈ U := by
      intro x
      simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro h hx; exact h (hx ▸ hσi)
      · intro h hx; exact h (σ.injective (hx.trans hσi.symm))
    have hmap_Bal : ∀ B ∈ Bal, B.map σ.toEmbedding ∈ Bal := by
      intro B hB
      obtain ⟨hBU, hBcard⟩ := Finset.mem_powersetCard.mp hB
      refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_map, hBcard]⟩
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact (hU_inv a).mpr (hBU ha)
    have hσu : σ u ≠ i := (Finset.mem_erase.mp ((hU_inv u).mpr hu)).1
    have hσv : σ v ≠ i := (Finset.mem_erase.mp ((hU_inv v).mpr hv)).1
    have hu' : u ≠ i := (Finset.mem_erase.mp hu).1
    have hv' : v ≠ i := (Finset.mem_erase.mp hv).1
    dsimp only [sumPair]
    symm
    refine Finset.sum_bij (fun B _ => B.map σ.toEmbedding) hmap_Bal ?_ ?_ ?_
    · intro B₁ _ B₂ _ heq
      ext x
      have hx : σ x ∈ B₁.map σ.toEmbedding ↔ σ x ∈ B₂.map σ.toEmbedding := by rw [heq]
      simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply] using hx
    · intro B hB
      refine ⟨B.map σ.symm.toEmbedding, ?_, ?_⟩
      · obtain ⟨hBU, hBcard⟩ := Finset.mem_powersetCard.mp hB
        refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_map, hBcard]⟩
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        exact (hU_inv _).mp (by simpa using hBU ha)
      · ext x; simp
    · intro B _
      rw [hyB_of_ne B u hu', hyB_of_ne B v hv',
        hyB_of_ne (B.map σ.toEmbedding) (σ u) hσu, hyB_of_ne (B.map σ.toEmbedding) (σ v) hσv]
      simp
  have hsumPair_eq : ∀ u₁ v₁ u₂ v₂ : Fin m,
      u₁ ∈ U → v₁ ∈ U → u₁ ≠ v₁ → u₂ ∈ U → v₂ ∈ U → u₂ ≠ v₂ →
      sumPair u₁ v₁ = sumPair u₂ v₂ := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hne₁ hu₂ hv₂ hne₂
    have hstep1 : ∃ v' ∈ U, u₂ ≠ v' ∧ sumPair u₁ v₁ = sumPair u₂ v' := by
      let σ₁ := Equiv.swap u₁ u₂
      have hσ₁i : σ₁ i = i := Equiv.swap_apply_of_ne_of_ne
        (Finset.mem_erase.mp hu₁).1.symm (Finset.mem_erase.mp hu₂).1.symm
      have hv'U : σ₁ v₁ ∈ U := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h
        exact (Finset.mem_erase.mp hv₁).1 (σ₁.injective (h.trans hσ₁i.symm))
      have hne' : u₂ ≠ σ₁ v₁ := by
        intro h
        have : σ₁ u₁ = σ₁ v₁ := by simpa [σ₁] using h
        exact hne₁ (σ₁.injective this)
      refine ⟨σ₁ v₁, hv'U, hne', ?_⟩
      have hperm := hsumPair_perm σ₁ hσ₁i u₁ v₁ hu₁ hv₁
      simpa [σ₁] using hperm.symm
    rcases hstep1 with ⟨v', hv'U, hne', h1⟩
    rw [h1]
    let σ₂ := Equiv.swap v' v₂
    have hσ₂i : σ₂ i = i := Equiv.swap_apply_of_ne_of_ne
      (Finset.mem_erase.mp hv'U).1.symm (Finset.mem_erase.mp hv₂).1.symm
    have hσ₂u₂ : σ₂ u₂ = u₂ := Equiv.swap_apply_of_ne_of_ne hne' hne₂
    have hperm := hsumPair_perm σ₂ hσ₂i u₂ v' hu₂ hv'U
    simpa [σ₂, hσ₂u₂] using hperm.symm
  -- Compute the common value of `sumPair u v` via `0 = (∑_{r ∈ U} yB B r)^2`
  have hsumPair_val : ∀ u v : Fin m, u ∈ U → v ∈ U → u ≠ v →
      sumPair u v = -(Bal.card : ℝ) / (2 * (k : ℝ) - 1) := by
    intro u v hu hv huv
    have hrow_zero : ∀ B ∈ Bal, ∑ r ∈ U, yB B r = 0 := by
      intro B hB
      obtain ⟨hBU, hBcard⟩ := Finset.mem_powersetCard.mp hB
      have hsplit :
          ∑ r ∈ U, yB B r = ∑ r ∈ B, (1 : ℝ) + ∑ r ∈ U \ B, (-1 : ℝ) := by
        rw [← Finset.sum_sdiff hBU]
        rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun r hr => ?_
          rw [hyB_of_ne B r (Finset.mem_erase.mp (hBU hr)).1, ite_eq_left hr]
        · refine Finset.sum_congr rfl fun r hr => ?_
          rw [hyB_of_ne B r (Finset.mem_erase.mp (Finset.mem_sdiff.mp hr).1).1,
            ite_eq_right (Finset.mem_sdiff.mp hr).2]
      rw [hsplit, Finset.sum_const, Finset.sum_const, Finset.card_sdiff_of_subset hBU,
        hU_card, hBcard, nsmul_eq_mul, nsmul_eq_mul]
      have hsub : (2 * k - k : ℕ) = k := by omega
      rw [hsub]; ring
    have hsq_sum :
        ∑ B ∈ Bal, (∑ r ∈ U, yB B r) ^ 2 =
          (Bal.card : ℝ) * (2 * (k : ℝ)) +
            (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * sumPair u v := by
      have hexpand : ∀ B ∈ Bal,
          (∑ r ∈ U, yB B r) ^ 2 =
            (2 * (k : ℝ)) + ∑ r ∈ U, ∑ s ∈ U.erase r, yB B r * yB B s := by
        intro B _
        rw [sq, Finset.sum_mul]
        have hinner : ∀ r ∈ U,
            yB B r * ∑ s ∈ U, yB B s = 1 + ∑ s ∈ U.erase r, yB B r * yB B s := by
          intro r hr
          rw [Finset.mul_sum, ← Finset.add_sum_erase U (fun s => yB B r * yB B s) hr]
          have hsq1 : yB B r * yB B r = 1 := by
            rw [← sq]; exact signOfBool_sq _
          rw [hsq1]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, hU_card,
          nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
      rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Finset.sum_comm]
      have hinner2 : ∀ r ∈ U,
          ∑ B ∈ Bal, ∑ s ∈ U.erase r, yB B r * yB B s = (2 * (k : ℝ) - 1) * sumPair u v := by
        intro r hr
        rw [Finset.sum_comm]
        have hconst_s : ∀ s ∈ U.erase r, sumPair r s = sumPair u v := by
          intro s hs
          exact hsumPair_eq r s u v hr (Finset.mem_erase.mp hs).2
            (Finset.mem_erase.mp hs).1.symm hu hv huv
        change ∑ s ∈ U.erase r, sumPair r s = (2 * (k : ℝ) - 1) * sumPair u v
        rw [Finset.sum_congr rfl hconst_s, Finset.sum_const, Finset.card_erase_of_mem hr,
          hU_card, nsmul_eq_mul]
        have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [hcast]
      rw [Finset.sum_congr rfl hinner2, Finset.sum_const, hU_card, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hzero : ∑ B ∈ Bal, (∑ r ∈ U, yB B r) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun B hB => by rw [hrow_zero B hB, zero_pow (by norm_num)]
    rw [hzero] at hsq_sum
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    field_simp [h2k1_pos.ne']
    nlinarith
  -- Step 3: Average `0 ≤ quadSign c ℓ q (yB B)` over `B ∈ Bal`
  have havg_nn : 0 ≤ ∑ B ∈ Bal, quadSign c ℓ q (yB B) :=
    Finset.sum_nonneg fun B _ => hnn (balancedCopyWitness i j B)
  have havg_eq :
      ∑ B ∈ Bal, quadSign c ℓ q (yB B) =
        (Bal.card : ℝ) * (c - quadPairSum q / (2 * (k : ℝ) - 1)) := by
    unfold quadSign
    simp only [Finset.sum_add_distrib]
    have hC : ∑ _B ∈ Bal, c = (Bal.card : ℝ) * c := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hL : ∑ B ∈ Bal, ∑ r : Fin m, ℓ r * yB B r = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [← Finset.mul_sum, hfirst_zero r, mul_zero]
    have hQ :
        ∑ B ∈ Bal, ∑ e ∈ orderedPairs m, q e.1 e.2 * yB B e.1 * yB B e.2 =
          quadPairSum q * (-(Bal.card : ℝ) / (2 * (k : ℝ) - 1)) := by
      rw [Finset.sum_comm]
      have hterm : ∀ e ∈ orderedPairs m,
          ∑ B ∈ Bal, q e.1 e.2 * yB B e.1 * yB B e.2 =
            q e.1 e.2 * (-(Bal.card : ℝ) / (2 * (k : ℝ) - 1)) := by
        intro e he
        have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
        have hpull :
            ∑ B ∈ Bal, q e.1 e.2 * yB B e.1 * yB B e.2 =
              q e.1 e.2 * ∑ B ∈ Bal, yB B e.1 * yB B e.2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => by ring
        rw [hpull]
        by_cases heij : e = (i, j)
        · rw [heij, hq0, zero_mul, zero_mul]
        · congr 1
          by_cases ha : e.1 = i
          · have hbne_j : e.2 ≠ j := by
              intro hbj
              exact heij (Prod.ext ha hbj)
            have hbne_i : e.2 ≠ i := by rw [← ha]; exact hlt.ne'
            have he2U : e.2 ∈ U := Finset.mem_erase.mpr ⟨hbne_i, Finset.mem_univ _⟩
            have hconv : ∑ B ∈ Bal, yB B e.1 * yB B e.2 = sumPair j e.2 := by
              refine Finset.sum_congr rfl fun B _ => by rw [ha, hyB_i]
            rw [hconv]
            exact hsumPair_val j e.2 hjU he2U hbne_j.symm
          · by_cases hb : e.2 = i
            · have hane_j : e.1 ≠ j := by
                intro haj
                have : j < i := by rw [← haj, ← hb]; exact hlt
                exact lt_asymm hij this
              have he1U : e.1 ∈ U := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
              have hconv : ∑ B ∈ Bal, yB B e.1 * yB B e.2 = sumPair e.1 j := by
                refine Finset.sum_congr rfl fun B _ => by rw [hb, hyB_i]
              rw [hconv]
              exact hsumPair_val e.1 j he1U hjU hane_j
            · have he1U : e.1 ∈ U := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
              have he2U : e.2 ∈ U := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩
              exact hsumPair_val e.1 e.2 he1U he2U hlt.ne
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      rfl
    rw [hC, hL, hQ]
    ring
  rw [havg_eq] at havg_nn
  have hcop_nn : 0 ≤ c - quadPairSum q / (2 * (k : ℝ) - 1) := by nlinarith
  have hc_nn : 0 ≤ c := quadSign_const_nonneg hnn
  have hmid' : c - quadPairSum q / (2 * (k : ℝ)) < 0 := by
    have hm1 : (((2 * k + 1 : ℕ) : ℝ) - 1) = 2 * (k : ℝ) := by push_cast; ring
    rwa [hm1] at hmid
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hP_pos : 0 < quadPairSum q := by
    have hdiv : 0 < quadPairSum q / (2 * (k : ℝ)) := by linarith
    exact (div_pos_iff_of_pos_right h2k_pos).mp hdiv
  have hdiv_lt : quadPairSum q / (2 * (k : ℝ)) < quadPairSum q / (2 * (k : ℝ) - 1) := by
    rw [div_lt_div_iff₀ h2k_pos h2k1_pos]
    nlinarith
  linarith

/-! ### Exact Independent-Index-Lift Ordinary Rank `d = 1 + m(L - 1) + C(m, 2)(L - 1)^2` -/

/-- Independent-index-lifted multilinear quadratic matrix
`M(x, t) = c0 + ∑_i c1_i x_i(t_i) + ∑_{i < j} c2_{ij} x_i(t_i) x_j(t_j)`. -/
def liftedQuadMatrix (m L : ℕ) (c0 : ℝ) (c1 : Fin m → ℝ) (c2 : Fin m → Fin m → ℝ) :
    Matrix (Fin m → Fin L → Bool) (Fin m → Fin L) ℝ :=
  fun x t =>
    c0 + ∑ i : Fin m, c1 i * bitReal (x i (t i)) +
      ∑ e ∈ orderedPairs m, c2 e.1 e.2 * bitReal (x e.1 (t e.1)) * bitReal (x e.2 (t e.2))

/-- Index subtype of nonzero coordinates in `Fin L`. -/
abbrev NonZeroIdx (L : ℕ) := {a : Fin L // a.val ≠ 0}

/-- Index subtype of strictly ordered coordinate pairs `(i, j)` in `Fin m × Fin m`. -/
abbrev OrderedPairIdx (m : ℕ) := {e : Fin m × Fin m // e.1 < e.2}

/-- Canonical basis index type for the row space of an independent-index-lifted quadratic. -/
abbrev QuadLiftBasisIdx (m L : ℕ) :=
  Unit ⊕ (Fin m × NonZeroIdx L) ⊕ (OrderedPairIdx m × NonZeroIdx L × NonZeroIdx L)

/-- Canonical column-space basis vectors `1`, `1_{t_i = a}`, `1_{t_i = a ∧ t_j = b}` (`a, b ≠ 0`). -/
def quadLiftBasis (m L : ℕ) : QuadLiftBasisIdx m L → (Fin m → Fin L) → ℝ
  | Sum.inl () => fun _ => 1
  | Sum.inr (Sum.inl (i, a)) => fun t => if t i = a.1 then 1 else 0
  | Sum.inr (Sum.inr (e, a, b)) => fun t => if t e.1.1 = a.1 ∧ t e.1.2 = b.1 then 1 else 0

theorem card_nonZeroIdx (L : ℕ) (hL : 1 ≤ L) :
    Fintype.card (NonZeroIdx L) = L - 1 := by
  let e : NonZeroIdx L ≃ Fin (L - 1) :=
    { toFun := fun a => ⟨a.1.val - 1, by have := a.1.isLt; have := a.2; omega⟩
      invFun := fun k => ⟨⟨k.val + 1, by have := k.isLt; omega⟩, by dsimp; omega⟩
      left_inv := fun a => by
        apply Subtype.ext; apply Fin.ext; dsimp; have := a.2; omega
      right_inv := fun k => by
        apply Fin.ext; dsimp }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem card_orderedPairIdx (m : ℕ) :
    Fintype.card (OrderedPairIdx m) = Nat.choose m 2 := by
  have h2 : 2 * Fintype.card (OrderedPairIdx m) = m * (m - 1) := by
    have hlt : Fintype.card (OrderedPairIdx m) = (orderedPairs m).card := by
      unfold orderedPairs
      rw [Fintype.card_subtype]
    have hgt :
        ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)).card =
          (orderedPairs m).card := by
      unfold orderedPairs
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
          Prod.ext rfl rfl⟩
    have heq_card :
        ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)).card = m := by
      calc ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)).card
          = (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro p₁ hp₁ p₂ hp₂ h
              have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
              have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
              exact Prod.ext h (by rw [← h1, h, h2])
            · intro i _
              exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        _ = m := by simp
    have hpart :
        (Finset.univ : Finset (Fin m × Fin m)).card =
          (orderedPairs m).card +
            ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)).card +
            ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)).card := by
      have hdisj1 :
          Disjoint (orderedPairs m)
            ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
      have hdisj2 :
          Disjoint
            (orderedPairs m ∪ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1))
            ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have heq : p.1 = p.2 := (Finset.mem_filter.mp hp2).2
        rcases Finset.mem_union.mp hp1 with h1 | h2
        · exact (Finset.mem_filter.mp h1).2.ne heq
        · exact (Finset.mem_filter.mp h2).2.ne' heq
      have hunion :
          (orderedPairs m ∪ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)) ∪
            (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2) = Finset.univ := by
        ext p
        simp only [orderedPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      conv_lhs => rw [← hunion]
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
    have huniv : (Finset.univ : Finset (Fin m × Fin m)).card = m * m := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [huniv, hgt, heq_card] at hpart
    rw [hlt]
    cases m with
    | zero => omega
    | succ n =>
      have hmul : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]
      omega
  have hchoose : 2 * Nat.choose m 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · refine ⟨(2 * k + 1) * k, ?_⟩
        have hsub : 2 * k + 1 - 1 = 2 * k := by omega
        rw [hsub]; ring
    exact Nat.mul_div_cancel' heven
  omega

/-- Exact cardinality of the canonical basis index set:
`1 + m * (L - 1) + Nat.choose m 2 * (L - 1) ^ 2`. -/
theorem card_quadLiftBasisIdx (m L : ℕ) (hL : 1 ≤ L) :
    Fintype.card (QuadLiftBasisIdx m L) =
      1 + m * (L - 1) + Nat.choose m 2 * (L - 1) ^ 2 := by
  simp only [QuadLiftBasisIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_fin, card_nonZeroIdx L hL, card_orderedPairIdx m]
  ring

/-- The canonical basis vectors `quadLiftBasis m L` are linearly independent over `ℝ`. -/
theorem linearIndependent_quadLiftBasis (m L : ℕ) (hL : 1 ≤ L) :
    LinearIndependent ℝ (quadLiftBasis m L) := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  let z0 : Fin m → Fin L := fun _ => ⟨0, hL⟩
  have heval : ∀ t : Fin m → Fin L,
      ∑ idx : QuadLiftBasisIdx m L, g idx * quadLiftBasis m L idx t = 0 := by
    intro t
    have h := congrFun hsum t
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  -- Step 1: Evaluate at `z0` to kill the constant coefficient
  have hg0 : g (Sum.inl ()) = 0 := by
    have h := heval z0
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique] at h
    have h1 : ∑ p : Fin m × NonZeroIdx L,
        g (Sum.inr (Sum.inl p)) * quadLiftBasis m L (Sum.inr (Sum.inl p)) z0 = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have hne : z0 p.1 ≠ p.2.1 := fun heq => p.2.2 (congrArg Fin.val heq).symm
      simp [quadLiftBasis, hne]
    have h2 : ∑ p : OrderedPairIdx m × NonZeroIdx L × NonZeroIdx L,
        g (Sum.inr (Sum.inr p)) * quadLiftBasis m L (Sum.inr (Sum.inr p)) z0 = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have hne : z0 p.1.1.1 ≠ p.2.1.1 := fun heq => p.2.1.2 (congrArg Fin.val heq).symm
      simp [quadLiftBasis, hne]
    rw [h1, h2, add_zero, add_zero] at h
    simpa [quadLiftBasis] using h
  -- Step 2: Evaluate at `Function.update z0 i a.1` to kill every linear coefficient
  have hg1 : ∀ p : Fin m × NonZeroIdx L, g (Sum.inr (Sum.inl p)) = 0 := by
    intro ⟨i, a⟩
    let t1 := Function.update z0 i a.1
    have h := heval t1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, hg0, zero_mul, zero_add] at h
    have h2 : ∑ q : OrderedPairIdx m × NonZeroIdx L × NonZeroIdx L,
        g (Sum.inr (Sum.inr q)) * quadLiftBasis m L (Sum.inr (Sum.inr q)) t1 = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hnot : ¬ (t1 q.1.1.1 = q.2.1.1 ∧ t1 q.1.1.2 = q.2.2.1) := by
        rintro ⟨h1, h2⟩
        by_cases hi1 : q.1.1.1 = i
        · have hi2 : q.1.1.2 ≠ i := by rw [← hi1]; exact q.1.2.ne'
          have : z0 q.1.1.2 = q.2.2.1 := by simpa [t1, Function.update_of_ne hi2] using h2
          exact q.2.2.2 (congrArg Fin.val this).symm
        · have : z0 q.1.1.1 = q.2.1.1 := by simpa [t1, Function.update_of_ne hi1] using h1
          exact q.2.1.2 (congrArg Fin.val this).symm
      simp [quadLiftBasis, hnot]
    rw [h2, add_zero] at h
    rw [Finset.sum_eq_single (i, a)] at h
    · simpa [quadLiftBasis, t1] using h
    · intro p _ hpne
      have hnot : t1 p.1 ≠ p.2.1 := by
        intro heq
        by_cases hpi : p.1 = i
        · have ha : a.1 = p.2.1 := by simpa [t1, hpi] using heq
          exact hpne (Prod.ext hpi (Subtype.ext ha.symm))
        · have : z0 p.1 = p.2.1 := by simpa [t1, Function.update_of_ne hpi] using heq
          exact p.2.2 (congrArg Fin.val this).symm
      simp [quadLiftBasis, hnot]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  -- Step 3: Evaluate at `Function.update (Function.update z0 i a.1) j b.1` for every pair coefficient
  have hg2 : ∀ q : OrderedPairIdx m × NonZeroIdx L × NonZeroIdx L, g (Sum.inr (Sum.inr q)) = 0 := by
    intro ⟨e, a, b⟩
    let i := e.1.1
    let j := e.1.2
    have hij : i < j := e.2
    let t2 := Function.update (Function.update z0 i a.1) j b.1
    have ht2_i : t2 i = a.1 := by simp [t2, Function.update_of_ne hij.ne]
    have ht2_j : t2 j = b.1 := by simp [t2]
    have h := heval t2
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, hg0, zero_mul, zero_add] at h
    have h1 : ∑ p : Fin m × NonZeroIdx L,
        g (Sum.inr (Sum.inl p)) * quadLiftBasis m L (Sum.inr (Sum.inl p)) t2 = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [hg1 p, zero_mul]
    rw [h1, zero_add] at h
    rw [Finset.sum_eq_single (e, a, b)] at h
    · dsimp only [quadLiftBasis] at h
      rw [ite_eq_left ⟨ht2_i, ht2_j⟩, mul_one] at h
      exact h
    · intro q _ hqne
      have hnot : ¬ (t2 q.1.1.1 = q.2.1.1 ∧ t2 q.1.1.2 = q.2.2.1) := by
        rintro ⟨hq1, hq2⟩
        have hmem_ij : ∀ r : Fin m, ∀ c : NonZeroIdx L, t2 r = c.1 → r = i ∨ r = j := by
          intro r c hrc
          by_contra hneither
          push Not at hneither
          have : z0 r = c.1 := by
            simpa [t2, Function.update_of_ne hneither.2, Function.update_of_ne hneither.1] using hrc
          exact c.2 (congrArg Fin.val this).symm
        have hr1 := hmem_ij q.1.1.1 q.2.1 hq1
        have hr2 := hmem_ij q.1.1.2 q.2.2 hq2
        have hqlt : q.1.1.1 < q.1.1.2 := q.1.2
        have he_eq : q.1 = e := by
          apply Subtype.ext
          rcases hr1 with r1 | r1 <;> rcases hr2 with r2 | r2
          · exfalso; exact hqlt.ne (r1.trans r2.symm)
          · exact Prod.ext r1 r2
          · exfalso; rw [r1, r2] at hqlt; exact lt_asymm hij hqlt
          · exfalso; exact hqlt.ne (r1.trans r2.symm)
        have ha_eq : q.2.1 = a := by
          apply Subtype.ext
          have : q.1.1.1 = i := congrArg (fun x : OrderedPairIdx m => x.1.1) he_eq
          rw [this, ht2_i] at hq1; exact hq1.symm
        have hb_eq : q.2.2 = b := by
          apply Subtype.ext
          have : q.1.1.2 = j := congrArg (fun x : OrderedPairIdx m => x.1.2) he_eq
          rw [this, ht2_j] at hq2; exact hq2.symm
        exact hqne (Prod.ext he_eq (Prod.ext ha_eq hb_eq))
      simp [quadLiftBasis, hnot]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  intro idx
  rcases idx with ⟨⟩ | p | q
  · exact hg0
  · exact hg1 p
  · exact hg2 q

/-- **Exact Independent-Index-Lift Ordinary Rank Identity (`92N` Loop 2):**
For `2 ≤ m`, `1 ≤ L`, and any multilinear quadratic with full pair support
(`∀ i j, i < j → c2 i j ≠ 0`), the real matrix rank of `liftedQuadMatrix m L c0 c1 c2` is
**exact**: `1 + m * (L - 1) + Nat.choose m 2 * (L - 1) ^ 2`. -/
theorem liftedQuadMatrix_rank_eq (m L : ℕ) (hm : 2 ≤ m) (hL : 1 ≤ L)
    (c0 : ℝ) (c1 : Fin m → ℝ) (c2 : Fin m → Fin m → ℝ)
    (hc2 : ∀ i j : Fin m, i < j → c2 i j ≠ 0) :
    (liftedQuadMatrix m L c0 c1 c2).rank =
      1 + m * (L - 1) + Nat.choose m 2 * (L - 1) ^ 2 := by
  let M := liftedQuadMatrix m L c0 c1 c2
  let Bspan : Submodule ℝ ((Fin m → Fin L) → ℝ) :=
    Submodule.span ℝ (Set.range (quadLiftBasis m L))
  let Rspan : Submodule ℝ ((Fin m → Fin L) → ℝ) :=
    Submodule.span ℝ (Set.range M.row)
  let ind1 : Fin m → Fin L → (Fin m → Fin L) → ℝ :=
    fun i a t => if t i = a then 1 else 0
  let ind2 : OrderedPairIdx m → Fin L → Fin L → (Fin m → Fin L) → ℝ :=
    fun e a b t => if t e.1.1 = a ∧ t e.1.2 = b then 1 else 0
  have h1_mem_B : (fun _ : Fin m → Fin L => (1 : ℝ)) ∈ Bspan :=
    Submodule.subset_span ⟨Sum.inl (), rfl⟩
  have hind1_mem_B : ∀ (i : Fin m) (a : Fin L), ind1 i a ∈ Bspan := by
    intro i a
    by_cases ha : a.val = 0
    · have ha0 : a = ⟨0, hL⟩ := Fin.ext ha
      have heq : ind1 i a = (fun _ => (1 : ℝ)) -
          ∑ b : NonZeroIdx L, quadLiftBasis m L (Sum.inr (Sum.inl (i, b))) := by
        ext t
        simp only [ind1, Pi.sub_apply, Finset.sum_apply, quadLiftBasis]
        by_cases ht0 : (t i).val = 0
        · have hti : t i = a := (Fin.ext ht0).trans ha0.symm
          rw [ite_eq_left hti]
          have hzero : ∑ b : NonZeroIdx L, (if t i = b.1 then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun b _ => ?_
            have hne : t i ≠ b.1 := fun h => b.2 ((congrArg Fin.val h).symm.trans ht0)
            rw [ite_eq_right hne]
          rw [hzero, sub_zero]
        · have hti : t i ≠ a := fun h => ht0 ((congrArg Fin.val h).trans ha)
          rw [ite_eq_right hti]
          let b0 : NonZeroIdx L := ⟨t i, ht0⟩
          rw [Finset.sum_eq_single b0]
          · simp [b0]
          · intro b _ hne
            have : t i ≠ b.1 := fun h => hne (Subtype.ext h.symm)
            rw [ite_eq_right this]
          · intro hmem; exact absurd (Finset.mem_univ b0) hmem
      rw [heq]
      exact Bspan.sub_mem h1_mem_B
        (Bspan.sum_mem fun b _ => Submodule.subset_span ⟨Sum.inr (Sum.inl (i, b)), rfl⟩)
    · exact Submodule.subset_span ⟨Sum.inr (Sum.inl (i, ⟨a, ha⟩)), rfl⟩
  have hind2_mem_B : ∀ (e : OrderedPairIdx m) (a b : Fin L), ind2 e a b ∈ Bspan := by
    have hnz_b : ∀ (e : OrderedPairIdx m) (a : Fin L) (b : NonZeroIdx L), ind2 e a b.1 ∈ Bspan := by
      intro e a b
      by_cases ha : a.val = 0
      · have ha0 : a = ⟨0, hL⟩ := Fin.ext ha
        have heq : ind2 e a b.1 = ind1 e.1.2 b.1 -
            ∑ a' : NonZeroIdx L, quadLiftBasis m L (Sum.inr (Sum.inr (e, a', b))) := by
          ext t
          simp only [ind2, ind1, Pi.sub_apply, Finset.sum_apply, quadLiftBasis]
          by_cases htb : t e.1.2 = b.1
          · rw [ite_eq_left htb]
            by_cases hta0 : (t e.1.1).val = 0
            · have hta : t e.1.1 = a := (Fin.ext hta0).trans ha0.symm
              rw [ite_eq_left ⟨hta, htb⟩]
              have hzero : ∑ a' : NonZeroIdx L,
                  (if t e.1.1 = a'.1 ∧ t e.1.2 = b.1 then (1 : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun a' _ => ?_
                have hne : t e.1.1 ≠ a'.1 := fun h => a'.2 ((congrArg Fin.val h).symm.trans hta0)
                simp [hne]
              rw [hzero, sub_zero]
            · have hta : t e.1.1 ≠ a := fun h => hta0 ((congrArg Fin.val h).trans ha)
              rw [ite_eq_right (fun h => hta h.1)]
              let a0 : NonZeroIdx L := ⟨t e.1.1, hta0⟩
              rw [Finset.sum_eq_single a0]
              · simp [a0, htb]
              · intro a' _ hne
                have : t e.1.1 ≠ a'.1 := fun h => hne (Subtype.ext h.symm)
                simp [this]
              · intro hmem; exact absurd (Finset.mem_univ a0) hmem
          · rw [ite_eq_right htb, ite_eq_right (fun h => htb h.2)]
            have hzero : ∑ a' : NonZeroIdx L,
                (if t e.1.1 = a'.1 ∧ t e.1.2 = b.1 then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun a' _ => by simp [htb]
            rw [hzero, sub_zero]
        rw [heq]
        exact Bspan.sub_mem (hind1_mem_B e.1.2 b.1)
          (Bspan.sum_mem fun a' _ => Submodule.subset_span ⟨Sum.inr (Sum.inr (e, a', b)), rfl⟩)
      · exact Submodule.subset_span ⟨Sum.inr (Sum.inr (e, ⟨a, ha⟩, b)), rfl⟩
    intro e a b
    by_cases hb : b.val = 0
    · have hb0 : b = ⟨0, hL⟩ := Fin.ext hb
      have heq : ind2 e a b = ind1 e.1.1 a - ∑ b' : NonZeroIdx L, ind2 e a b'.1 := by
        ext t
        simp only [ind2, ind1, Pi.sub_apply, Finset.sum_apply]
        by_cases hta : t e.1.1 = a
        · rw [ite_eq_left hta]
          by_cases htb0 : (t e.1.2).val = 0
          · have htb : t e.1.2 = b := (Fin.ext htb0).trans hb0.symm
            rw [ite_eq_left ⟨hta, htb⟩]
            have hzero : ∑ b' : NonZeroIdx L,
                (if t e.1.1 = a ∧ t e.1.2 = b'.1 then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun b' _ => ?_
              have hne : t e.1.2 ≠ b'.1 := fun h => b'.2 ((congrArg Fin.val h).symm.trans htb0)
              simp [hne]
            rw [hzero, sub_zero]
          · have htb : t e.1.2 ≠ b := fun h => htb0 ((congrArg Fin.val h).trans hb)
            rw [ite_eq_right (fun h => htb h.2)]
            let b0 : NonZeroIdx L := ⟨t e.1.2, htb0⟩
            rw [Finset.sum_eq_single b0]
            · simp [b0, hta]
            · intro b' _ hne
              have : t e.1.2 ≠ b'.1 := fun h => hne (Subtype.ext h.symm)
              simp [this]
            · intro hmem; exact absurd (Finset.mem_univ b0) hmem
        · rw [ite_eq_right hta, ite_eq_right (fun h => hta h.1)]
          have hzero : ∑ b' : NonZeroIdx L,
              (if t e.1.1 = a ∧ t e.1.2 = b'.1 then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun b' _ => by simp [hta]
          rw [hzero, sub_zero]
      rw [heq]
      exact Bspan.sub_mem (hind1_mem_B e.1.1 a) (Bspan.sum_mem fun b' _ => hnz_b e a b')
    · exact hnz_b e a ⟨b, hb⟩
  -- Inclusion 1: `Rspan ≤ Bspan`
  have hR_le_B : Rspan ≤ Bspan := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hrow_eq :
        M.row x =
          c0 • (fun _ : Fin m → Fin L => (1 : ℝ)) +
            ∑ i : Fin m, ∑ a : Fin L, (c1 i * bitReal (x i a)) • ind1 i a +
            ∑ e : OrderedPairIdx m, ∑ a : Fin L, ∑ b : Fin L,
              (c2 e.1.1 e.1.2 * bitReal (x e.1.1 a) * bitReal (x e.1.2 b)) • ind2 e a b := by
      ext t
      simp only [M, Matrix.row_apply, liftedQuadMatrix, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, mul_one, ind1, ind2]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (t i)]
        · simp
        · intro a _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hpair_sum :
            ∑ e ∈ orderedPairs m,
                c2 e.1 e.2 * bitReal (x e.1 (t e.1)) * bitReal (x e.2 (t e.2)) =
              ∑ e : OrderedPairIdx m,
                c2 e.1.1 e.1.2 * bitReal (x e.1.1 (t e.1.1)) * bitReal (x e.1.2 (t e.1.2)) := by
          symm
          exact Finset.sum_bij (fun e _ => e.1)
            (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hpair_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_eq_single (t e.1.1)]
        · rw [Finset.sum_eq_single (t e.1.2)]
          · simp
          · intro b _ hne; simp [hne.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro a _ hne
          exact Finset.sum_eq_zero fun b _ => by simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hrow_eq]
    refine Bspan.add_mem (Bspan.add_mem (Bspan.smul_mem c0 h1_mem_B) ?_) ?_
    · exact Bspan.sum_mem fun i _ => Bspan.sum_mem fun a _ =>
        Bspan.smul_mem _ (hind1_mem_B i a)
    · exact Bspan.sum_mem fun e _ => Bspan.sum_mem fun a _ => Bspan.sum_mem fun b _ =>
        Bspan.smul_mem _ (hind2_mem_B e a b)
  -- Inclusion 2: `Bspan ≤ Rspan` via second finite differences at zero
  have hind2_mem_R : ∀ (e : OrderedPairIdx m) (a b : Fin L), ind2 e a b ∈ Rspan := by
    intro e a b
    let i := e.1.1
    let j := e.1.2
    have hij : i < j := e.2
    let x00 : Fin m → Fin L → Bool := fun _ _ => false
    let x10 : Fin m → Fin L → Bool := fun r c => decide (r = i ∧ c = a)
    let x01 : Fin m → Fin L → Bool := fun r c => decide (r = j ∧ c = b)
    let x11 : Fin m → Fin L → Bool := fun r c => decide ((r = i ∧ c = a) ∨ (r = j ∧ c = b))
    have hdiff :
        M.row x11 - M.row x10 - M.row x01 + M.row x00 = c2 i j • ind2 e a b := by
      ext t
      simp only [M, Matrix.row_apply, liftedQuadMatrix, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, ind2]
      have hlin_cancel :
          ∀ r : Fin m,
            bitReal (x11 r (t r)) - bitReal (x10 r (t r)) -
              bitReal (x01 r (t r)) + bitReal (x00 r (t r)) = 0 := by
        intro r
        by_cases hri : r = i
        · subst hri
          by_cases hta : t i = a <;> simp [x11, x10, x01, x00, hij.ne, hta, bitReal]
        · by_cases hrj : r = j
          · subst hrj
            by_cases htb : t j = b <;> simp [x11, x10, x01, x00, hij.ne', htb, bitReal]
          · simp [x11, x10, x01, x00, hri, hrj, bitReal]
      have hlin_sum :
          (∑ r : Fin m, c1 r * bitReal (x11 r (t r))) -
            (∑ r : Fin m, c1 r * bitReal (x10 r (t r))) -
            (∑ r : Fin m, c1 r * bitReal (x01 r (t r))) +
            (∑ r : Fin m, c1 r * bitReal (x00 r (t r))) = 0 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun r _ => ?_
        have := hlin_cancel r
        linear_combination c1 r * this
      have hq00 : ∀ p ∈ orderedPairs m,
          bitReal (x00 p.1 (t p.1)) * bitReal (x00 p.2 (t p.2)) = 0 := by
        intro p _; simp [x00, bitReal]
      have hq10 : ∀ p ∈ orderedPairs m,
          bitReal (x10 p.1 (t p.1)) * bitReal (x10 p.2 (t p.2)) = 0 := by
        intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        by_cases h1 : p.1 = i
        · have h2 : p.2 ≠ i := h1 ▸ hlt.ne'
          simp [x10, h2, bitReal]
        · simp [x10, h1, bitReal]
      have hq01 : ∀ p ∈ orderedPairs m,
          bitReal (x01 p.1 (t p.1)) * bitReal (x01 p.2 (t p.2)) = 0 := by
        intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        by_cases h1 : p.1 = j
        · have h2 : p.2 ≠ j := h1 ▸ hlt.ne'
          simp [x01, h2, bitReal]
        · simp [x01, h1, bitReal]
      have hq11_sum :
          ∑ p ∈ orderedPairs m,
              c2 p.1 p.2 * bitReal (x11 p.1 (t p.1)) * bitReal (x11 p.2 (t p.2)) =
            c2 i j * (if t i = a ∧ t j = b then 1 else 0) := by
        rw [Finset.sum_eq_single (i, j)]
        · by_cases hta : t i = a <;> by_cases htb : t j = b <;>
            simp [x11, hij.ne, hij.ne', hta, htb, bitReal]
        · intro p hp hpne
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hzero : bitReal (x11 p.1 (t p.1)) * bitReal (x11 p.2 (t p.2)) = 0 := by
            by_cases h1i : p.1 = i
            · have h2i : p.2 ≠ i := h1i ▸ hlt.ne'
              have h2j : p.2 ≠ j := fun h => hpne (Prod.ext h1i h)
              simp [x11, h2i, h2j, bitReal]
            · by_cases h1j : p.1 = j
              · have h2i : p.2 ≠ i := fun h => lt_asymm hij (by rw [← h1j, ← h]; exact hlt)
                have h2j : p.2 ≠ j := h1j ▸ hlt.ne'
                simp [x11, h2i, h2j, bitReal]
              · simp [x11, h1i, h1j, bitReal]
          rw [mul_assoc, hzero, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) hmem
      have hq10_s :
          ∑ p ∈ orderedPairs m,
              c2 p.1 p.2 * bitReal (x10 p.1 (t p.1)) * bitReal (x10 p.2 (t p.2)) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [mul_assoc, hq10 p hp, mul_zero]
      have hq01_s :
          ∑ p ∈ orderedPairs m,
              c2 p.1 p.2 * bitReal (x01 p.1 (t p.1)) * bitReal (x01 p.2 (t p.2)) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [mul_assoc, hq01 p hp, mul_zero]
      have hq00_s :
          ∑ p ∈ orderedPairs m,
              c2 p.1 p.2 * bitReal (x00 p.1 (t p.1)) * bitReal (x00 p.2 (t p.2)) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [mul_assoc, hq00 p hp, mul_zero]
      rw [hq11_sum, hq10_s, hq01_s, hq00_s]
      linear_combination hlin_sum
    have hmem_smul : c2 i j • ind2 e a b ∈ Rspan := by
      rw [← hdiff]
      exact Rspan.add_mem
        (Rspan.sub_mem (Rspan.sub_mem (Submodule.subset_span ⟨x11, rfl⟩)
          (Submodule.subset_span ⟨x10, rfl⟩)) (Submodule.subset_span ⟨x01, rfl⟩))
        (Submodule.subset_span ⟨x00, rfl⟩)
    have hinv := Rspan.smul_mem (c2 i j)⁻¹ hmem_smul
    rwa [smul_smul, inv_mul_cancel₀ (hc2 i j hij), one_smul] at hinv
  have hind1_mem_R : ∀ (i : Fin m) (a : Fin L), ind1 i a ∈ Rspan := by
    intro i a
    have hex_j : ∃ j : Fin m, j ≠ i := by
      by_cases hi0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    rcases hex_j with ⟨j, hji⟩
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have heq : ind1 i a = ∑ b : Fin L, ind2 ⟨(j, i), hlt⟩ b a := by
        ext t
        simp only [ind1, ind2, Finset.sum_apply]
        rw [Finset.sum_eq_single (t j)]
        · simp
        · intro b _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [heq]
      exact Rspan.sum_mem fun b _ => hind2_mem_R ⟨(j, i), hlt⟩ b a
    · have heq : ind1 i a = ∑ b : Fin L, ind2 ⟨(i, j), hgt⟩ a b := by
        ext t
        simp only [ind1, ind2, Finset.sum_apply]
        rw [Finset.sum_eq_single (t j)]
        · simp
        · intro b _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [heq]
      exact Rspan.sum_mem fun b _ => hind2_mem_R ⟨(i, j), hgt⟩ a b
  have h1_mem_R : (fun _ : Fin m → Fin L => (1 : ℝ)) ∈ Rspan := by
    let i0 : Fin m := ⟨0, by omega⟩
    have heq : (fun _ : Fin m → Fin L => (1 : ℝ)) = ∑ a : Fin L, ind1 i0 a := by
      ext t
      simp only [ind1, Finset.sum_apply]
      rw [Finset.sum_eq_single (t i0)]
      · simp
      · intro a _ hne; simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [heq]
    exact Rspan.sum_mem fun a _ => hind1_mem_R i0 a
  have hB_le_R : Bspan ≤ Rspan := by
    rw [Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    rcases idx with ⟨⟩ | ⟨i, a⟩ | ⟨e, a, b⟩
    · exact h1_mem_R
    · exact hind1_mem_R i a.1
    · exact hind2_mem_R e a.1 b.1
  have hspan_eq : Rspan = Bspan := le_antisymm hR_le_B hB_le_R
  rw [Matrix.rank_eq_finrank_span_row]
  change Module.finrank ℝ Rspan = 1 + m * (L - 1) + Nat.choose m 2 * (L - 1) ^ 2
  rw [hspan_eq, finrank_span_eq_card (linearIndependent_quadLiftBasis m L hL)]
  exact card_quadLiftBasisIdx m L hL

/-! ### End-to-End Seam 92N Loops 1–2 Master Theorem -/

/-- Exact sign-quadratic representation of `targetFOnBits C m`:
`targetFOnBits C m z = quadSign (1 + C * (m - 1) / 4) 0 (C / 2) (signOfSubset z)`. -/
theorem targetFOnBits_eq_quadSign (C m : ℕ) (z : Finset (Fin m)) :
    targetFOnBits C m z =
      quadSign (1 + (C : ℝ) * ((m : ℝ) - 1) / 4) (fun _ => 0) (fun _ _ => (C : ℝ) / 2)
        (signOfSubset z) := by
  have hsum_sign : ∑ k : Fin m, signOfSubset z k = 2 * (z.card : ℝ) - (m : ℝ) := by
    have hsplit :
        ∑ k : Fin m, signOfSubset z k =
          ∑ k ∈ z, (1 : ℝ) + ∑ k ∈ Finset.univ \ z, (-1 : ℝ) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ z), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => by simp [signOfSubset, hk]
      · refine Finset.sum_congr rfl fun k hk => by
          simp [signOfSubset, (Finset.mem_sdiff.mp hk).2]
    rw [hsplit, Finset.sum_const, Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ z),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    have hle : z.card ≤ m := (Finset.card_le_univ z).trans_eq (Fintype.card_fin m)
    rw [Nat.cast_sub hle]; ring
  have hsq_sign :
      (∑ k : Fin m, signOfSubset z k) ^ 2 =
        (m : ℝ) + 2 * ∑ e ∈ orderedPairs m, signOfSubset z e.1 * signOfSubset z e.2 := by
    rw [sq, Finset.sum_mul]
    have h1 :
        ∑ a : Fin m, signOfSubset z a * ∑ b : Fin m, signOfSubset z b =
          ∑ p : Fin m × Fin m, signOfSubset z p.1 * signOfSubset z p.2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    rw [h1]
    let Slt := orderedPairs m
    let Sgt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)
    let Seq := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)
    have hdisj1 : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hdisj2 : Disjoint (Slt ∪ Sgt) Seq := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp2).2
      rcases Finset.mem_union.mp hp1 with h | h
      · exact (Finset.mem_filter.mp h).2.ne heq
      · exact (Finset.mem_filter.mp h).2.ne' heq
    have hunion : (Slt ∪ Sgt) ∪ Seq = Finset.univ := by
      ext p
      simp only [Slt, Sgt, Seq, orderedPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hSgt :
        ∑ p ∈ Sgt, signOfSubset z p.1 * signOfSubset z p.2 =
          ∑ p ∈ Slt, signOfSubset z p.1 * signOfSubset z p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
          Prod.ext rfl rfl⟩
      · intro p _; exact mul_comm _ _
    have hSeq : ∑ p ∈ Seq, signOfSubset z p.1 * signOfSubset z p.2 = (m : ℝ) := by
      have hone : ∀ p ∈ Seq, signOfSubset z p.1 * signOfSubset z p.2 = 1 := by
        intro p hp
        have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        rw [heq]; unfold signOfSubset; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : Seq.card = m := by
        calc Seq.card = (Finset.univ : Finset (Fin m)).card := by
              refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
              · intro p₁ hp₁ p₂ hp₂ h
                exact Prod.ext h (by rw [← (Finset.mem_filter.mp hp₁).2, h, (Finset.mem_filter.mp hp₂).2])
              · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          _ = m := by simp
      exact_mod_cast hcard
    rw [hSgt, hSeq]; ring
  unfold targetFOnBits targetF quadSign
  have hlin0 : ∑ k : Fin m, (0 : ℝ) * signOfSubset z k = 0 := by simp
  have hqpull :
      ∑ e ∈ orderedPairs m, (C : ℝ) / 2 * signOfSubset z e.1 * signOfSubset z e.2 =
        ((C : ℝ) / 2) * ∑ e ∈ orderedPairs m, signOfSubset z e.1 * signOfSubset z e.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [hlin0, add_zero, hqpull]
  have hdiff : ((z.card : ℝ) - (m : ℝ) / 2) ^ 2 = (∑ k : Fin m, signOfSubset z k) ^ 2 / 4 := by
    rw [hsum_sign]; ring
  rw [hdiff, hsq_sign]
  ring

/-- The independent-index-lifted Seam 92N target matrix `M_f(x, t) = f(selectedSet x t)`. -/
noncomputable def seam92NTargetMatrix (p : Loop1Params) :
    Matrix (Fin p.m → Fin (loop2TableLen p) → Bool) (Fin p.m → Fin (loop2TableLen p)) ℝ :=
  fun x t => targetFOnBits p.C p.m (selectedSet x t)

/-- `seam92NTargetMatrix p` equals `liftedQuadMatrix` with constant pair coefficient `2 * p.C`. -/
theorem seam92NTargetMatrix_eq_liftedQuadMatrix (p : Loop1Params) :
    seam92NTargetMatrix p =
      liftedQuadMatrix p.m (loop2TableLen p)
        (1 + (p.C : ℝ) * ((p.m : ℝ) ^ 2 - 1) / 4)
        (fun _ => (p.C : ℝ) * (1 - (p.m : ℝ)))
        (fun _ _ => 2 * (p.C : ℝ)) := by
  ext x t
  unfold seam92NTargetMatrix liftedQuadMatrix
  rw [targetFOnBits_eq_quadSign]
  unfold quadSign
  have hsign_bit : ∀ k : Fin p.m,
      signOfSubset (selectedSet x t) k = 2 * bitReal (x k (t k)) - 1 := by
    intro k
    unfold signOfSubset selectedSet bitReal
    cases hx : x k (t k)
    · simp [hx]
    · simp [hx]; norm_num
  have hpair_expand :
      ∑ e ∈ orderedPairs p.m,
          (p.C : ℝ) / 2 * signOfSubset (selectedSet x t) e.1 *
            signOfSubset (selectedSet x t) e.2 =
        (∑ e ∈ orderedPairs p.m,
          2 * (p.C : ℝ) * bitReal (x e.1 (t e.1)) * bitReal (x e.2 (t e.2))) -
        (p.C : ℝ) * (((p.m : ℝ) - 1) * ∑ i : Fin p.m, bitReal (x i (t i))) +
        (p.C : ℝ) / 2 * ((orderedPairs p.m).card : ℝ) := by
    have hterm : ∀ e ∈ orderedPairs p.m,
        (p.C : ℝ) / 2 * signOfSubset (selectedSet x t) e.1 *
            signOfSubset (selectedSet x t) e.2 =
          2 * (p.C : ℝ) * bitReal (x e.1 (t e.1)) * bitReal (x e.2 (t e.2)) -
          (p.C : ℝ) * (bitReal (x e.1 (t e.1)) + bitReal (x e.2 (t e.2))) +
          (p.C : ℝ) / 2 := by
      intro e _
      rw [hsign_bit e.1, hsign_bit e.2]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_comm ((orderedPairs p.m).card : ℝ)]
    congr 1; congr 1
    rw [← Finset.mul_sum]
    congr 1
    have hdeg :
        ∑ e ∈ orderedPairs p.m, (bitReal (x e.1 (t e.1)) + bitReal (x e.2 (t e.2))) =
          ((p.m : ℝ) - 1) * ∑ i : Fin p.m, bitReal (x i (t i)) := by
      have h1 :
          ∑ e ∈ orderedPairs p.m, (bitReal (x e.1 (t e.1)) + bitReal (x e.2 (t e.2))) =
            ∑ i : Fin p.m, ∑ j ∈ Finset.univ.erase i, bitReal (x i (t i)) := by
        calc ∑ e ∈ orderedPairs p.m, (bitReal (x e.1 (t e.1)) + bitReal (x e.2 (t e.2)))
            = (∑ e ∈ orderedPairs p.m, bitReal (x e.1 (t e.1))) +
                (∑ e ∈ orderedPairs p.m, bitReal (x e.2 (t e.2))) := Finset.sum_add_distrib
          _ = (∑ e ∈ orderedPairs p.m, bitReal (x e.1 (t e.1))) +
                (∑ e ∈ (Finset.univ : Finset (Fin p.m × Fin p.m)).filter (fun e => e.2 < e.1),
                  bitReal (x e.1 (t e.1))) := by
                congr 1
                refine Finset.sum_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro e he
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
                · intro e₁ _ e₂ _ h
                  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
                · intro e he
                  exact ⟨(e.2, e.1),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩,
                    Prod.ext rfl rfl⟩
          _ = ∑ e ∈ (Finset.univ : Finset (Fin p.m × Fin p.m)).filter (fun e => e.1 ≠ e.2),
                bitReal (x e.1 (t e.1)) := by
                rw [← Finset.sum_union]
                · congr 1; ext e
                  simp only [orderedPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                    true_and]
                  exact ⟨fun h => h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
                · rw [Finset.disjoint_left]
                  intro e h1 h2
                  exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          _ = ∑ q ∈ (Finset.univ : Finset (Fin p.m)).sigma (fun i => Finset.univ.erase i),
                bitReal (x q.1 (t q.1)) := by
                refine Finset.sum_bij (fun e _ => ⟨e.1, e.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro e he
                  exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp he).2.symm, Finset.mem_univ _⟩⟩
                · intro e₁ _ e₂ _ h
                  rcases e₁ with ⟨a₁, b₁⟩
                  rcases e₂ with ⟨a₂, b₂⟩
                  simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
                  exact Prod.ext h.1 h.2
                · intro q hq
                  refine ⟨(q.1, q.2), ?_, rfl⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1.symm⟩
          _ = ∑ i : Fin p.m, ∑ j ∈ Finset.univ.erase i, bitReal (x i (t i)) :=
                (Finset.sum_sigma' (Finset.univ : Finset (Fin p.m))
                  (fun i => Finset.univ.erase i)
                  (fun i _ => bitReal (x i (t i)))).symm
      rw [h1]
      have hcard_er : ∀ i : Fin p.m, ((Finset.univ.erase i).card : ℝ) = (p.m : ℝ) - 1 := by
        intro i
        have hpos : 1 ≤ p.m := by unfold Loop1Params.m; omega
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub hpos, Nat.cast_one]
      have hconst : ∀ i : Fin p.m,
          ∑ _j ∈ Finset.univ.erase i, bitReal (x i (t i)) =
            ((p.m : ℝ) - 1) * bitReal (x i (t i)) := by
        intro i
        rw [Finset.sum_const, nsmul_eq_mul, hcard_er i]
      rw [Finset.sum_congr rfl (fun i _ => hconst i), ← Finset.mul_sum]
    exact hdeg
  have hcard_pairs : ((orderedPairs p.m).card : ℝ) = (p.m : ℝ) * ((p.m : ℝ) - 1) / 2 := by
    have hnat : (orderedPairs p.m).card = Nat.choose p.m 2 := by
      rw [← card_orderedPairIdx p.m]
      unfold orderedPairs
      exact (Fintype.card_subtype _).symm
    have h2 : 2 * Nat.choose p.m 2 = p.m * (p.m - 1) := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ p.m * (p.m - 1) := by
        rcases Nat.even_or_odd p.m with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (p.m - 1), by rw [hk]; ring⟩
        · refine ⟨p.m * k, ?_⟩
          have hsub : p.m - 1 = 2 * k := by omega
          rw [hsub]; ring
      exact Nat.mul_div_cancel' heven
    have hpos : 1 ≤ p.m := by unfold Loop1Params.m; omega
    have hreal : (2 : ℝ) * ((orderedPairs p.m).card : ℝ) = (p.m : ℝ) * ((p.m : ℝ) - 1) := by
      rw [hnat]
      have hcast : ((2 * Nat.choose p.m 2 : ℕ) : ℝ) = ((p.m * (p.m - 1) : ℕ) : ℝ) := by
        exact_mod_cast h2
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at hcast
      exact hcast
    linarith
  have hlin0 : ∑ k : Fin p.m, (0 : ℝ) * signOfSubset (selectedSet x t) k = 0 := by simp
  rw [hlin0, add_zero, hpair_expand, hcard_pairs, ← Finset.mul_sum]
  ring

/-- **Exact Ordinary Rank of the Seam 92N Lifted Target Matrix:**
`(seam92NTargetMatrix p).rank = 1 + p.m * (L - 1) + Nat.choose p.m 2 * (L - 1) ^ 2`. -/
theorem seam92NTargetMatrix_rank_eq (p : Loop1Params) :
    (seam92NTargetMatrix p).rank =
      1 + p.m * (loop2TableLen p - 1) + Nat.choose p.m 2 * (loop2TableLen p - 1) ^ 2 := by
  rw [seam92NTargetMatrix_eq_liftedQuadMatrix p]
  refine liftedQuadMatrix_rank_eq p.m (loop2TableLen p) ?_ (loop2TableLen_pos p) _ _ _ ?_
  · unfold Loop1Params.m; have := p.T_ge_800; have := p.hs_pos; nlinarith
  · intro _ _ _
    have hCpos : 0 < p.C := by unfold Loop1Params.C; have := p.hb_pos; omega
    positivity

/-- **Seam 92N Loops 1–2 Master Theorem (`2^{Ω_ε(√d)}` All-`ε` Robust PSD Rank):**
For **every** fixed `0 ≤ ε < 1` and scale `s ≥ 1` (encoded in `p : Loop1Params`), the
independent-index-lifted target matrix `M := seam92NTargetMatrix p` has:
1. Exact ordinary rank `d := M.rank = 1 + p.m * (L - 1) + Nat.choose p.m 2 * (L - 1) ^ 2`
   (where `L := loop2TableLen p` depends ONLY on `ε`, NOT on `s` or `m`),
2. `d ≤ (p.m * L) ^ 2` (so `Real.sqrt d / L ≤ p.m`),
3. For **every** `r : ℕ` and **every** PSD factorization `A_x, B_t ∈ ℝ^{r × r}` approximating
   `M` entrywise within relative error `(1 ± p.ε)`, BOTH
   `2 ^ p.m < r` AND `(2 : ℝ) ^ (Real.sqrt (M.rank : ℝ) / (loop2TableLen p : ℝ)) < (r : ℝ)`! -/
theorem seam92N_sqrt_d_robust_psd_master (p : Loop1Params)
    {r : ℕ}
    (A : (Fin p.m → Fin (loop2TableLen p) → Bool) → Matrix (Fin r) (Fin r) ℝ)
    (B : (Fin p.m → Fin (loop2TableLen p)) → Matrix (Fin r) (Fin r) ℝ)
    (hA_psd : ∀ x, (A x).PosSemidef) (hB_psd : ∀ t, (B t).PosSemidef)
    (happrox_lo : ∀ x t, (1 - p.ε) * seam92NTargetMatrix p x t ≤ (A x * B t).trace)
    (happrox_hi : ∀ x t, (A x * B t).trace ≤ (1 + p.ε) * seam92NTargetMatrix p x t) :
    (seam92NTargetMatrix p).rank =
        1 + p.m * (loop2TableLen p - 1) + Nat.choose p.m 2 * (loop2TableLen p - 1) ^ 2 ∧
      2 ^ p.m < r ∧
      (2 : ℝ) ^ (Real.sqrt ((seam92NTargetMatrix p).rank : ℝ) / (loop2TableLen p : ℝ)) <
        (r : ℝ) := by
  have hrank := seam92NTargetMatrix_rank_eq p
  have hr_gt : 2 ^ p.m < r :=
    robust_psd_rank_unconditional_exp_lb p A B hA_psd hB_psd happrox_lo happrox_hi
  refine ⟨hrank, hr_gt, ?_⟩
  let m := p.m
  let L := loop2TableLen p
  have hm2 : 2 ≤ m := by unfold m Loop1Params.m; have := p.T_ge_800; have := p.hs_pos; nlinarith
  have hL1 : 1 ≤ L := loop2TableLen_pos p
  have hrank_le : (seam92NTargetMatrix p).rank ≤ (m * L) ^ 2 := by
    rw [hrank]
    change 1 + m * (L - 1) + Nat.choose m 2 * (L - 1) ^ 2 ≤ (m * L) ^ 2
    have hch2 : 2 * Nat.choose m 2 ≤ m * (m - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_le (m * (m - 1)) 2
    have hLsub : L - 1 ≤ L := Nat.sub_le L 1
    have hpart1 : 1 + m * (L - 1) ≤ m * L := by
      have : m * (L - 1) + m = m * L := by
        calc m * (L - 1) + m = m * (L - 1 + 1) := by ring
          _ = m * L := by rw [Nat.sub_add_cancel hL1]
      omega
    have hpart2 : Nat.choose m 2 * (L - 1) ^ 2 ≤ m * (m - 1) * L ^ 2 := by
      calc Nat.choose m 2 * (L - 1) ^ 2
          ≤ (2 * Nat.choose m 2) * L ^ 2 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hLsub 2)
        _ ≤ m * (m - 1) * L ^ 2 := Nat.mul_le_mul_right (L ^ 2) hch2
    have hpart3 : m * L + m * (m - 1) * L ^ 2 ≤ (m * L) ^ 2 := by
      have h1 : m * L ≤ m * L ^ 2 := by
        have : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right L (by omega)
        exact Nat.mul_le_mul_left m this
      have h2 : m * L ^ 2 + m * (m - 1) * L ^ 2 = (m * L) ^ 2 := by
        have hm1 : 1 + (m - 1) = m := by omega
        calc m * L ^ 2 + m * (m - 1) * L ^ 2
            = m * (1 + (m - 1)) * L ^ 2 := by ring
          _ = m * m * L ^ 2 := by rw [hm1]
          _ = (m * L) ^ 2 := by ring
      omega
    omega
  have hrank_real : ((seam92NTargetMatrix p).rank : ℝ) ≤ ((m : ℝ) * (L : ℝ)) ^ 2 := by
    exact_mod_cast hrank_le
  have hsqrt_le : Real.sqrt ((seam92NTargetMatrix p).rank : ℝ) ≤ (m : ℝ) * (L : ℝ) := by
    calc Real.sqrt ((seam92NTargetMatrix p).rank : ℝ)
        ≤ Real.sqrt (((m : ℝ) * (L : ℝ)) ^ 2) := Real.sqrt_le_sqrt hrank_real
      _ = (m : ℝ) * (L : ℝ) := Real.sqrt_sq (by positivity)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hdiv_le : Real.sqrt ((seam92NTargetMatrix p).rank : ℝ) / (L : ℝ) ≤ (m : ℝ) := by
    rw [div_le_iff₀ hL_pos]
    exact hsqrt_le
  have hr_real : (2 : ℝ) ^ m < (r : ℝ) := by exact_mod_cast hr_gt
  calc (2 : ℝ) ^ (Real.sqrt ((seam92NTargetMatrix p).rank : ℝ) / (L : ℝ))
      ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv_le
    _ = (2 : ℝ) ^ m := Real.rpow_natCast 2 m
    _ < (r : ℝ) := hr_real

end QuadraticMidpointObstruction

end CampWishlist.Seam92N
