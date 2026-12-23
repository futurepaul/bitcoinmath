module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Seam 94W Core Formalization (`CampWishlist.Seam94W_TC03_TC04_IP`)

**ZERO incomplete proofs, ZERO custom postulates, ZERO compiler-trusted evaluation.**

Formally certifies the five Camp 3/4 mathematical engines spanning all six sections of
**Seam 94W** (`sketches/blueprints/seam_94w_tc03_n2_log14_depth4_tc04_and_h16_depth2/SEAM_REPORT.md`):

1. **Part I (`94W §1`) — Simultaneous Margin Lemma & Depth-3 `TC⁰₃` `Ω(n² / log¹⁴ n)` Wire Engine:**
   - Boolean-cube Walsh orthogonality, Parseval identity, and degree-`D` Dirichlet flip-energy bound
     `∑_v ∑_i ‖F(v) - F(v^{⊕ i})‖² ≤ 4 D ∑_v ‖F(v)‖²`.
   - Complex power-vector `Φ_u(z)_j = z^{u-j} z̄^j / √(u+1)`: norm `‖Φ_u(z)‖² = (a² + b'²)^u`,
     exact geometric-sum / trigonometric inner product `sin((u+1)t) / ((u+1) sin t)`,
     area/sine bound `1 / |sin t| = |z||z'| / (b'|d|) ≤ 5 b'/|d| + √5 ≤ (u+1)/2`,
     tensor-product cosine contraction, and perpendicular flip cost `≥ (3/4) P(v)`.
   - Finite purchase-allocation maximizer: buyer mass bound `≤ (5/8)^{u_a}`, feasible-addition
     mass bound `≤ (2/5)^{u_a}`, purchased-position count bound `≤ 6 D`, excluded-set bound
     `≤ 19 D ≤ 20 D`, and the full Simultaneous Margin Theorem (`|w_{ai}| < 40 |a(v)| / u_a`).
   - Two-sided restriction exponential moments (`E[2^H] ≤ e`, `E[T 2^H] ≤ 2 e d / b`,
     `E[2^Z] ≤ exp(2 d / b)`), margin restoration `40(T + Z)/u < 1`, and the exact fixed-`k`
     block-parity product identity underlying the `6 k b²`-wire depth-3 upper bound.

2. **Part II (`94W §2`) — Depth-4 `TC⁰₄` `Ω(n^{7/6} / log^{14/3} n)` Tilted-Restriction Engine:**
   - Exact product-bias derivative / covariance identity `d/dq E_q[f] = Cov_q(f, ∑ x_i) / (q(1-q))`,
     Cauchy–Schwarz bound `≤ √d / (2 √(q(1-q)))`, arcsin antiderivative integration giving the
     monotone and arbitrary real affine threshold survival bound `≤ 2 p √d`.
   - Exponentially tilted support moment `E[S · 1_nonconstant] ≤ 4 e (1 + p d) p √d`.
   - Two-regime deletion budget (large gates `d > B A²` + small-gate ordered-pair bound `S ≥ 2`)
     and exact `n^{7/6} / log^{14/3} n` exponent cancellation.

3. **Part III (`94W §3`) — Geometric Search Budget (`IP_h` `2^{Ω(h^{1/6})}`) & Cauchy Obstruction:**
   - Rank-one / strictly-lower-triangular inverse approximation `R(f, z) - L(f, z) → I_b / f`.
   - Rational sign approximant `Q(s') = ∏_{i=0}^K (s' + 2^i)^a` with `0 ≤ Q(-s')/Q(s') ≤ 3^{-a}`
     and uniform sign error `≤ 2 · 3^{-a}` on `1 ≤ |s'| ≤ 2^K`.
   - Exact geometric search series bounds (`∑ 2^{-j/8}`, `∑ 2^{-j/4}`, `∑ b_j D_j`) and exact
     Cauchy–Schwarz rank-accounting obstruction `∑ b_i ≥ l² / ρ`.

4. **Part IV (`94W §§4–5`) — `THR ∘ THR ∘ PARITY` Linear Elimination & Sign-Pattern Bound:**
   - `𝔽₂`-rank codimension & free-coordinate elimination (`≥ 3n/4` free right coordinates),
     left-position averaging, cyclic-shift double counting (`≥ 3k/4` paired coordinates),
     and the exact `2 n²`-wire parity obstruction identity.
   - Strict affine hyperplane sign-pattern spanning dimension bound `≤ ∑_{j=0}^r C(m, j)` via
     minimal linear dependence and impossible-orthant polynomial degree reduction.

5. **Part V (`94W §6`) — Projective-Collision Unrealizability & Adaptive-Mask Halfspace Obstruction:**
   - Finite arithmetic & telescoping Farey coprime-pair lower bound, Euler-operator multiplicity-4
     vanishing lemma (`(X - ζ)^4 ∣ P`), and the resulting `> (n + 1)²` degree lower bound.
   - Isotropic-frame / John-position transformation and halfspace obstruction
     `r² ≥ w(m - 1) / (m - w) ≥ w`.
   - Four-group majority-triple uniformity, single-halfspace band-address tie gate, pigeonhole
     existence of residue-annihilating `σ ∈ {-1, 0, 1}^D`, polynomial divisibility by `X^j - 1`,
     and nonzero 4th-power SYM gap `≥ 1 / (16 (B D)^4)`.
-/

@[expose] public section

namespace CampWishlist.Seam94W

open scoped BigOperators Matrix

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (le_trans hfa hga)

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ (∑ a ∈ t i, f a) + ∑ a ∈ s.biUnion t, f a := by
      rw [← Finset.sum_union_inter]
      have hnn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
      linarith
    linarith

/-! ============================================================================================
## Part I (`94W §1`): Simultaneous Margin Lemma & Depth-3 `TC⁰₃` Wire Engine
============================================================================================ -/

section Part1_MarginAndDepth3

/-! ### 1A. Boolean-Cube Walsh Orthogonality & Degree-`D` Dirichlet Flip-Energy Bound -/

/-- Sign encoding of a Boolean bit: `true ↦ 1`, `false ↦ -1`. -/
def bitSign (b : Bool) : ℝ := if b then 1 else -1

/-- Indicator encoding of a Boolean bit: `true ↦ 1`, `false ↦ 0`. -/
def bitInd (b : Bool) : ℝ := if b then 1 else 0

/-- Flip coordinate `i` of a Boolean cube vertex `v : Fin m → Bool`. -/
def flipBit {m : ℕ} (v : Fin m → Bool) (i : Fin m) : Fin m → Bool :=
  Function.update v i (!v i)

/-- Walsh–Fourier character `χ_S(v) = ∏_{j ∈ S} bitSign (v j)` on `{±1}^m`. -/
def walshChar {m : ℕ} (S : Finset (Fin m)) (v : Fin m → Bool) : ℝ :=
  ∏ j ∈ S, bitSign (v j)

@[simp] theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> simp [bitSign]

@[simp] theorem bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]

@[simp] theorem bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> norm_num [bitSign]

theorem bitInd_eq_half_add_bitSign (b : Bool) : bitInd b = (1 / 2 : ℝ) + (1 / 2) * bitSign b := by
  cases b <;> norm_num [bitInd, bitSign]

@[simp] theorem flipBit_self {m : ℕ} (v : Fin m → Bool) (i : Fin m) :
    flipBit (flipBit v i) i = v := by
  ext j
  by_cases h : j = i
  · subst h; simp [flipBit]
  · simp [flipBit, h]

theorem flipBit_apply_eq {m : ℕ} (v : Fin m → Bool) (i : Fin m) :
    flipBit v i i = !v i := by
  simp [flipBit]

theorem flipBit_apply_ne {m : ℕ} (v : Fin m → Bool) {i j : Fin m} (h : j ≠ i) :
    flipBit v i j = v j := by
  simp [flipBit, h]

/-- Bijection equivalence given by flipping coordinate `i` on the Boolean cube. -/
def flipBitEquiv {m : ℕ} (i : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun v := flipBit v i
  invFun v := flipBit v i
  left_inv v := flipBit_self v i
  right_inv v := flipBit_self v i

@[simp] theorem walshChar_empty {m : ℕ} (v : Fin m → Bool) :
    walshChar (∅ : Finset (Fin m)) v = 1 := by
  simp [walshChar]

@[simp] theorem walshChar_singleton {m : ℕ} (i : Fin m) (v : Fin m → Bool) :
    walshChar ({i} : Finset (Fin m)) v = bitSign (v i) := by
  simp [walshChar]

/-- Action of a coordinate flip on a Walsh character: negates iff `i ∈ S`. -/
theorem walshChar_flipBit {m : ℕ} (S : Finset (Fin m)) (v : Fin m → Bool) (i : Fin m) :
    walshChar S (flipBit v i) = if i ∈ S then -walshChar S v else walshChar S v := by
  unfold walshChar
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
    rw [flipBit_apply_eq, bitSign_not, neg_mul]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [flipBit_apply_ne v (Finset.ne_of_mem_erase hj)]
  · simp only [hi, ↓reduceIte]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [flipBit_apply_ne v hji]

/-- Product of two Walsh characters is the Walsh character of their symmetric difference. -/
theorem walshChar_mul {m : ℕ} (S T : Finset (Fin m)) (v : Fin m → Bool) :
    walshChar S v * walshChar T v = walshChar (symmDiff S T) v := by
  classical
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hD1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hD2 : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
  have hD3 : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  unfold walshChar
  have hL : ∏ j ∈ S, bitSign (v j) =
      (∏ j ∈ S \ T, bitSign (v j)) * (∏ j ∈ S ∩ T, bitSign (v j)) := by
    conv_lhs => rw [hS]
    exact Finset.prod_union hD1
  have hR : ∏ j ∈ T, bitSign (v j) =
      (∏ j ∈ T \ S, bitSign (v j)) * (∏ j ∈ S ∩ T, bitSign (v j)) := by
    conv_lhs => rw [hT]
    exact Finset.prod_union hD2
  rw [hL, hR]
  have hsq : (∏ j ∈ S ∩ T, bitSign (v j)) * (∏ j ∈ S ∩ T, bitSign (v j)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => bitSign_mul_self (v j)
  calc
    (∏ j ∈ S \ T, bitSign (v j)) * (∏ j ∈ S ∩ T, bitSign (v j)) *
        ((∏ j ∈ T \ S, bitSign (v j)) * (∏ j ∈ S ∩ T, bitSign (v j)))
      = (∏ j ∈ S \ T, bitSign (v j)) * (∏ j ∈ T \ S, bitSign (v j)) *
          ((∏ j ∈ S ∩ T, bitSign (v j)) * (∏ j ∈ S ∩ T, bitSign (v j))) := by ring
    _ = (∏ j ∈ S \ T, bitSign (v j)) * (∏ j ∈ T \ S, bitSign (v j)) := by rw [hsq, mul_one]
    _ = ∏ j ∈ (S \ T) ∪ (T \ S), bitSign (v j) := (Finset.prod_union hD3).symm
    _ = ∏ j ∈ symmDiff S T, bitSign (v j) := by rw [Finset.symmDiff_def]

/-- Sum of a Walsh character over the full Boolean cube vanishes unless `S = ∅`. -/
theorem sum_walshChar {m : ℕ} (S : Finset (Fin m)) :
    ∑ v : Fin m → Bool, walshChar S v = if S = ∅ then (2 : ℝ) ^ m else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp [walshChar]
  · simp only [hS, ↓reduceIte]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hinv : ∑ v : Fin m → Bool, walshChar S v =
        ∑ v : Fin m → Bool, walshChar S (flipBit v i) :=
      (Fintype.sum_equiv (flipBitEquiv i) _ _ (fun _ => rfl)).symm
    have hneg : ∑ v : Fin m → Bool, walshChar S (flipBit v i) =
        -(∑ v : Fin m → Bool, walshChar S v) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [walshChar_flipBit]
      simp [hi]
    linarith

/-- Walsh character orthogonality on the Boolean cube `{±1}^m`. -/
theorem sum_walshChar_mul {m : ℕ} (S T : Finset (Fin m)) :
    ∑ v : Fin m → Bool, walshChar S v * walshChar T v =
      if S = T then (2 : ℝ) ^ m else 0 := by
  have h1 : ∀ v : Fin m → Bool, walshChar S v * walshChar T v = walshChar (symmDiff S T) v :=
    walshChar_mul S T
  simp_rw [h1, sum_walshChar]
  by_cases hST : S = T
  · subst hST; simp
  · have hne : symmDiff S T ≠ ∅ := by
      intro h; exact hST (symmDiff_eq_bot.mp h)
    simp [hST, hne]

/-- Parseval identity for any Walsh expansion on `{±1}^m`. -/
theorem parseval_walsh {m : ℕ} (c : Finset (Fin m) → ℝ) :
    ∑ v : Fin m → Bool, (∑ S : Finset (Fin m), c S * walshChar S v) ^ 2 =
      (2 : ℝ) ^ m * ∑ S : Finset (Fin m), c S ^ 2 := by
  have hexp : ∀ v : Fin m → Bool,
      (∑ S : Finset (Fin m), c S * walshChar S v) ^ 2 =
        ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
          c S * c T * (walshChar S v * walshChar T v) := by
    intro v
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  calc
    ∑ S : Finset (Fin m), ∑ v : Fin m → Bool, ∑ T : Finset (Fin m),
        c S * c T * (walshChar S v * walshChar T v)
      = ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
          c S * c T * (∑ v : Fin m → Bool, walshChar S v * walshChar T v) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => by rw [← Finset.mul_sum]
    _ = ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
          if S = T then c S * c T * (2 : ℝ) ^ m else 0 := by
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
        rw [sum_walshChar_mul]; split_ifs <;> ring
    _ = ∑ S : Finset (Fin m), c S ^ 2 * (2 : ℝ) ^ m := by
        refine Finset.sum_congr rfl fun S _ => ?_
        simp [sq]
    _ = (2 : ℝ) ^ m * ∑ S : Finset (Fin m), c S ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring

/-- Exact Dirichlet flip-energy identity on `{±1}^m`:
`∑_v ∑_i (f(v) - f(v^{⊕ i}))² = 4 · 2^m · ∑_S |S| · c_S²`. -/
theorem dirichlet_energy_walsh {m : ℕ} (c : Finset (Fin m) → ℝ) :
    ∑ v : Fin m → Bool, ∑ i : Fin m,
        ((∑ S : Finset (Fin m), c S * walshChar S v) -
          (∑ S : Finset (Fin m), c S * walshChar S (flipBit v i))) ^ 2 =
      4 * (2 : ℝ) ^ m * ∑ S : Finset (Fin m), (S.card : ℝ) * c S ^ 2 := by
  rw [Finset.sum_comm]
  have hsingle : ∀ i : Fin m,
      ∑ v : Fin m → Bool,
        ((∑ S : Finset (Fin m), c S * walshChar S v) -
          (∑ S : Finset (Fin m), c S * walshChar S (flipBit v i))) ^ 2 =
        4 * (2 : ℝ) ^ m * ∑ S : Finset (Fin m), if i ∈ S then c S ^ 2 else 0 := by
    intro i
    have hdiff : ∀ v : Fin m → Bool,
        (∑ S : Finset (Fin m), c S * walshChar S v) -
          (∑ S : Finset (Fin m), c S * walshChar S (flipBit v i)) =
        ∑ S : Finset (Fin m), (if i ∈ S then 2 * c S else 0) * walshChar S v := by
      intro v
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [walshChar_flipBit]
      split_ifs <;> ring
    simp_rw [hdiff]
    rw [parseval_walsh]
    calc
      (2 : ℝ) ^ m * ∑ S : Finset (Fin m), (if i ∈ S then 2 * c S else 0) ^ 2
        = (2 : ℝ) ^ m * ∑ S : Finset (Fin m), 4 * (if i ∈ S then c S ^ 2 else 0) := by
          congr 1; refine Finset.sum_congr rfl fun S _ => ?_; split_ifs <;> ring
      _ = 4 * (2 : ℝ) ^ m * ∑ S : Finset (Fin m), if i ∈ S then c S ^ 2 else 0 := by
          rw [← Finset.mul_sum]; ring
  simp_rw [hsingle, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  have hcard : ∑ i : Fin m, (if i ∈ S then c S ^ 2 else (0 : ℝ)) = (S.card : ℝ) * c S ^ 2 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact hcard

/-- Predicate that a real function on the Boolean cube has Walsh degree at most `D`. -/
def HasWalshDegLe {m : ℕ} (D : ℕ) (f : (Fin m → Bool) → ℝ) : Prop :=
  ∃ c : Finset (Fin m) → ℝ, (∀ S, D < S.card → c S = 0) ∧
    ∀ v, f v = ∑ S : Finset (Fin m), c S * walshChar S v

/-- Scalar degree-`D` Dirichlet flip-energy bound:
`∑_v ∑_i (f(v) - f(v^{⊕ i}))² ≤ 4 D ∑_v f(v)²`. -/
theorem dirichlet_energy_le_of_hasWalshDegLe {m D : ℕ} {f : (Fin m → Bool) → ℝ}
    (hf : HasWalshDegLe D f) :
    ∑ v : Fin m → Bool, ∑ i : Fin m, (f v - f (flipBit v i)) ^ 2 ≤
      4 * (D : ℝ) * ∑ v : Fin m → Bool, f v ^ 2 := by
  rcases hf with ⟨c, hdeg, heq⟩
  simp_rw [heq]
  rw [dirichlet_energy_walsh, parseval_walsh]
  have hsum : ∑ S : Finset (Fin m), (S.card : ℝ) * c S ^ 2 ≤
      (D : ℝ) * ∑ S : Finset (Fin m), c S ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hle : S.card ≤ D
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (sq_nonneg _)
    · have h0 : c S = 0 := hdeg S (Nat.lt_of_not_le hle)
      simp [h0]
  have h4 : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ m := by positivity
  calc
    4 * (2 : ℝ) ^ m * ∑ S : Finset (Fin m), (S.card : ℝ) * c S ^ 2
      ≤ 4 * (2 : ℝ) ^ m * ((D : ℝ) * ∑ S : Finset (Fin m), c S ^ 2) :=
        mul_le_mul_of_nonneg_left hsum h4
    _ = 4 * (D : ℝ) * ((2 : ℝ) ^ m * ∑ S : Finset (Fin m), c S ^ 2) := by ring

/-- Vector-valued degree-`D` Dirichlet flip-energy bound (`94W §1`):
for any `F : (Fin m → Bool) → ι → ℝ` whose coordinates all have Walsh degree `≤ D`,
`∑_v ∑_i ‖F(v) - F(v^{⊕ i})‖² ≤ 4 D ∑_v ‖F(v)‖²`. -/
theorem vector_dirichlet_energy_le {m D : ℕ} {ι : Type*} [Fintype ι]
    (F : (Fin m → Bool) → ι → ℝ) (hF : ∀ j : ι, HasWalshDegLe D (fun v => F v j)) :
    ∑ v : Fin m → Bool, ∑ i : Fin m, ∑ j : ι, (F v j - F (flipBit v i) j) ^ 2 ≤
      4 * (D : ℝ) * ∑ v : Fin m → Bool, ∑ j : ι, F v j ^ 2 := by
  have hlhs :
      ∑ v : Fin m → Bool, ∑ i : Fin m, ∑ j : ι, (F v j - F (flipBit v i) j) ^ 2 =
        ∑ j : ι, ∑ v : Fin m → Bool, ∑ i : Fin m, (F v j - F (flipBit v i) j) ^ 2 := by
    calc
      ∑ v : Fin m → Bool, ∑ i : Fin m, ∑ j : ι, (F v j - F (flipBit v i) j) ^ 2
        = ∑ v : Fin m → Bool, ∑ j : ι, ∑ i : Fin m, (F v j - F (flipBit v i) j) ^ 2 := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ j : ι, ∑ v : Fin m → Bool, ∑ i : Fin m, (F v j - F (flipBit v i) j) ^ 2 :=
          Finset.sum_comm
  have hrhs :
      4 * (D : ℝ) * ∑ v : Fin m → Bool, ∑ j : ι, F v j ^ 2 =
        ∑ j : ι, 4 * (D : ℝ) * ∑ v : Fin m → Bool, F v j ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hlhs, hrhs]
  exact Finset.sum_le_sum fun j _ => dirichlet_energy_le_of_hasWalshDegLe (hF j)

theorem hasWalshDegLe_mono {m D₁ D₂ : ℕ} {f : (Fin m → Bool) → ℝ}
    (h : D₁ ≤ D₂) (hf : HasWalshDegLe D₁ f) : HasWalshDegLe D₂ f := by
  rcases hf with ⟨c, hc, heq⟩
  exact ⟨c, fun S hS => hc S (lt_of_le_of_lt h hS), heq⟩

theorem hasWalshDegLe_const {m : ℕ} (a : ℝ) : HasWalshDegLe (m := m) 0 (fun _ => a) := by
  classical
  refine ⟨fun S => if S = ∅ then a else 0, ?_, ?_⟩
  · intro S hS
    have hne : S ≠ ∅ := by
      intro h; subst h; simp at hS
    simp [hne]
  · intro v
    rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
    · simp
    · intro S _ hS; simp [hS]
    · simp

theorem hasWalshDegLe_bitInd {m : ℕ} (i : Fin m) :
    HasWalshDegLe 1 (fun v : Fin m → Bool => bitInd (v i)) := by
  classical
  refine ⟨fun S => if S = ∅ then (1 / 2 : ℝ) else if S = {i} then (1 / 2 : ℝ) else 0, ?_, ?_⟩
  · intro S hS
    have h1 : S ≠ ∅ := by intro h; subst h; simp at hS
    have h2 : S ≠ {i} := by intro h; subst h; simp at hS
    simp [h1, h2]
  · intro v
    have hne : (∅ : Finset (Fin m)) ≠ {i} := by simp
    calc
      bitInd (v i) = (1 / 2 : ℝ) * walshChar ∅ v + (1 / 2 : ℝ) * walshChar {i} v := by
        rw [bitInd_eq_half_add_bitSign, walshChar_empty, walshChar_singleton]; ring
      _ = ∑ S ∈ ({∅, {i}} : Finset (Finset (Fin m))),
            (if S = ∅ then (1 / 2 : ℝ) else if S = {i} then (1 / 2 : ℝ) else 0) * walshChar S v := by
        rw [Finset.sum_pair hne]; simp [hne.symm]
      _ = ∑ S : Finset (Fin m),
            (if S = ∅ then (1 / 2 : ℝ) else if S = {i} then (1 / 2 : ℝ) else 0) * walshChar S v := by
        have hsub : ({∅, {i}} : Finset (Finset (Fin m))) ⊆ Finset.univ := Finset.subset_univ _
        refine Finset.sum_subset (f := fun S : Finset (Fin m) =>
          (if S = ∅ then (1 / 2 : ℝ) else if S = {i} then (1 / 2 : ℝ) else 0) * walshChar S v)
          hsub ?_
        intro S _ hS
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
        simp [hS.1, hS.2]

theorem hasWalshDegLe_smul {m D : ℕ} {f : (Fin m → Bool) → ℝ} (r : ℝ)
    (hf : HasWalshDegLe D f) : HasWalshDegLe D (fun v => r * f v) := by
  rcases hf with ⟨c, hc, heq⟩
  refine ⟨fun S => r * c S, fun S hS => by simp [hc S hS], fun v => ?_⟩
  dsimp only
  rw [heq v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

theorem hasWalshDegLe_add {m D : ℕ} {f g : (Fin m → Bool) → ℝ}
    (hf : HasWalshDegLe D f) (hg : HasWalshDegLe D g) :
    HasWalshDegLe D (fun v => f v + g v) := by
  rcases hf with ⟨cf, hcf, heqf⟩
  rcases hg with ⟨cg, hcg, heqg⟩
  refine ⟨fun S => cf S + cg S, fun S hS => by simp [hcf S hS, hcg S hS], fun v => ?_⟩
  dsimp only
  rw [heqf v, heqg v, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

theorem hasWalshDegLe_sub {m D : ℕ} {f g : (Fin m → Bool) → ℝ}
    (hf : HasWalshDegLe D f) (hg : HasWalshDegLe D g) :
    HasWalshDegLe D (fun v => f v - g v) := by
  have : (fun v => f v - g v) = (fun v => f v + (-1) * g v) := by ext v; ring
  rw [this]
  exact hasWalshDegLe_add hf (hasWalshDegLe_smul (-1) hg)

theorem hasWalshDegLe_sum {m D : ℕ} {α : Type*} (s : Finset α)
    (f : α → (Fin m → Bool) → ℝ) (hf : ∀ a ∈ s, HasWalshDegLe D (f a)) :
    HasWalshDegLe D (fun v => ∑ a ∈ s, f a v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasWalshDegLe_mono (Nat.zero_le D) (hasWalshDegLe_const (m := m) 0)
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha] using hasWalshDegLe_add h1 h2

theorem hasWalshDegLe_mul {m D₁ D₂ : ℕ} {f g : (Fin m → Bool) → ℝ}
    (hf : HasWalshDegLe D₁ f) (hg : HasWalshDegLe D₂ g) :
    HasWalshDegLe (D₁ + D₂) (fun v => f v * g v) := by
  classical
  rcases hf with ⟨cf, hcf, heqf⟩
  rcases hg with ⟨cg, hcg, heqg⟩
  refine ⟨fun U => ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
      if symmDiff S T = U then cf S * cg T else 0, ?_, ?_⟩
  · intro U hU
    refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun T _ => ?_
    split_ifs with hST
    · have hcard : U.card ≤ S.card + T.card := by
        rw [← hST]
        calc
          (symmDiff S T).card ≤ (S ∪ T).card := Finset.card_le_card symmDiff_le_sup
          _ ≤ S.card + T.card := Finset.card_union_le S T
      by_cases h1 : D₁ < S.card
      · simp [hcf S h1]
      · have h2 : D₂ < T.card := by omega
        simp [hcg T h2]
    · rfl
  · intro v
    dsimp only
    rw [heqf v, heqg v, Finset.sum_mul]
    have h1 :
        ∑ S : Finset (Fin m), cf S * walshChar S v * (∑ T : Finset (Fin m), cg T * walshChar T v) =
          ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
            (cf S * cg T) * walshChar (symmDiff S T) v := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← walshChar_mul]; ring
    rw [h1]
    calc
      ∑ S : Finset (Fin m), ∑ T : Finset (Fin m), (cf S * cg T) * walshChar (symmDiff S T) v
        = ∑ S : Finset (Fin m), ∑ T : Finset (Fin m), ∑ U : Finset (Fin m),
            (if symmDiff S T = U then cf S * cg T else 0) * walshChar U v := by
          refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.sum_eq_single (symmDiff S T)]
          · simp
          · intro U _ hne; simp [hne.symm]
          · simp
      _ = ∑ U : Finset (Fin m), ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
            (if symmDiff S T = U then cf S * cg T else 0) * walshChar U v := by
          calc
            ∑ S : Finset (Fin m), ∑ T : Finset (Fin m), ∑ U : Finset (Fin m),
                (if symmDiff S T = U then cf S * cg T else 0) * walshChar U v
              = ∑ S : Finset (Fin m), ∑ U : Finset (Fin m), ∑ T : Finset (Fin m),
                  (if symmDiff S T = U then cf S * cg T else 0) * walshChar U v := by
                refine Finset.sum_congr rfl fun S _ => Finset.sum_comm
            _ = ∑ U : Finset (Fin m), ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
                  (if symmDiff S T = U then cf S * cg T else 0) * walshChar U v :=
                Finset.sum_comm
      _ = ∑ U : Finset (Fin m),
            (∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
              if symmDiff S T = U then cf S * cg T else 0) * walshChar U v := by
          refine Finset.sum_congr rfl fun U _ => ?_
          simp_rw [Finset.sum_mul]

theorem hasWalshDegLe_prod {m : ℕ} {α : Type*} (s : Finset α)
    (d : α → ℕ) (f : α → (Fin m → Bool) → ℝ)
    (hf : ∀ a ∈ s, HasWalshDegLe (d a) (f a)) :
    HasWalshDegLe (∑ a ∈ s, d a) (fun v => ∏ a ∈ s, f a v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasWalshDegLe_const (m := m) 1
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha, Finset.prod_insert ha] using hasWalshDegLe_mul h1 h2

/-! ### 1B. Complex Power-Vector Cosine & Perpendicular Projection Lemma -/

/-- Complex power vector `Φ_u(z)_j = z^{u-j} z̄^j / √(u + 1)` (`94W §1`). -/
noncomputable def powerVec (u : ℕ) (z : ℂ) : Fin (u + 1) → ℂ :=
  fun j => z ^ (u - j.1) * (starRingEnd ℂ z) ^ j.1 / (Real.sqrt (u + 1 : ℝ) : ℂ)

/-- Real/imaginary coordinate embedding of `Φ_u(z)` into `ℝ^{2(u+1)}`. -/
noncomputable def powerVecReal (u : ℕ) (z : ℂ) : Fin (u + 1) × Bool → ℝ :=
  fun p => if p.2 then (powerVec u z p.1).re else (powerVec u z p.1).im

/-- Hermitian inner product `⟨Φ_u(z), Φ_u(z')⟩ = ∑_j conj(Φ_u(z)_j) * Φ_u(z')_j`. -/
noncomputable def powerVecInner (u : ℕ) (z z' : ℂ) : ℂ :=
  ∑ j : Fin (u + 1), starRingEnd ℂ (powerVec u z j) * powerVec u z' j

/-- Squared Euclidean norm of `Φ_u(z)` equals `(a² + b'²)^u = (Complex.normSq z)^u`. -/
theorem powerVecReal_normSq (u : ℕ) (z : ℂ) :
    ∑ p : Fin (u + 1) × Bool, (powerVecReal u z p) ^ 2 = (Complex.normSq z) ^ u := by
  have hu : (0 : ℝ) < (u + 1 : ℝ) := by positivity
  have hpair : ∀ j : Fin (u + 1),
      (powerVecReal u z (j, true)) ^ 2 + (powerVecReal u z (j, false)) ^ 2 =
        (Complex.normSq z) ^ u / (u + 1 : ℝ) := by
    intro j
    have hj : u - j.1 + j.1 = u := Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)
    have hre_im : (powerVecReal u z (j, true)) ^ 2 + (powerVecReal u z (j, false)) ^ 2 =
        Complex.normSq (powerVec u z j) := by
      simp [powerVecReal, Complex.normSq_apply, sq]
    rw [hre_im]
    unfold powerVec
    rw [map_div₀, map_mul, map_pow, map_pow, Complex.normSq_conj, Complex.normSq_ofReal,
      Real.mul_self_sqrt hu.le, ← pow_add, hj]
  rw [Fintype.sum_prod_type]
  have hbool : ∀ j : Fin (u + 1),
      ∑ b : Bool, (powerVecReal u z (j, b)) ^ 2 = (Complex.normSq z) ^ u / (u + 1 : ℝ) := by
    intro j
    rw [Fintype.sum_bool]
    exact hpair j
  simp_rw [hbool, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hu.ne']

/-- The real Euclidean dot product of `powerVecReal u z` and `powerVecReal u z'` equals the real
part of the Hermitian inner product `powerVecInner u z z'`. -/
theorem powerVecReal_dot_eq_re (u : ℕ) (z z' : ℂ) :
    ∑ p : Fin (u + 1) × Bool, powerVecReal u z p * powerVecReal u z' p =
      (powerVecInner u z z').re := by
  rw [Fintype.sum_prod_type]
  unfold powerVecInner
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp [powerVecReal, Complex.mul_re, Complex.conj_re, Complex.conj_im]

/-- Exact geometric-sum telescoping identity for `powerVecInner`:
`(w - conj w) * (u + 1) * ⟨Φ_u(z), Φ_u(z')⟩ = w^{u+1} - (conj w)^{u+1}` for `w = conj(z) * z'`. -/
theorem powerVecInner_mul_sub_conj (u : ℕ) (z z' : ℂ) :
    (starRingEnd ℂ z * z' - z * starRingEnd ℂ z') * ((u + 1 : ℝ) : ℂ) * powerVecInner u z z' =
      (starRingEnd ℂ z * z') ^ (u + 1) - (z * starRingEnd ℂ z') ^ (u + 1) := by
  set w : ℂ := starRingEnd ℂ z * z'
  set wb : ℂ := z * starRingEnd ℂ z'
  have hu : (0 : ℝ) < (u + 1 : ℝ) := by positivity
  have hsqrt : ((Real.sqrt (u + 1 : ℝ) : ℂ)) * ((Real.sqrt (u + 1 : ℝ) : ℂ)) = ((u + 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hu.le]
  have hsqrt_ne : (Real.sqrt (u + 1 : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu).ne'
  have hinner : ((u + 1 : ℝ) : ℂ) * powerVecInner u z z' =
      ∑ j ∈ Finset.range (u + 1), w ^ (u - j) * wb ^ j := by
    unfold powerVecInner powerVec
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j =>
      ((u + 1 : ℝ) : ℂ) * (starRingEnd ℂ (z ^ (u - j) * (starRingEnd ℂ z) ^ j / (Real.sqrt (u + 1 : ℝ) : ℂ)) *
        (z' ^ (u - j) * (starRingEnd ℂ z') ^ j / (Real.sqrt (u + 1 : ℝ) : ℂ))))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_div₀, map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Complex.conj_ofReal]
    have hmul : (starRingEnd ℂ z) ^ (u - j) * z ^ j * (z' ^ (u - j) * (starRingEnd ℂ z') ^ j) =
        w ^ (u - j) * wb ^ j := by
      simp only [w, wb, mul_pow]; ring
    calc
      ((u + 1 : ℝ) : ℂ) *
          (((starRingEnd ℂ z) ^ (u - j) * z ^ j / (Real.sqrt (u + 1 : ℝ) : ℂ)) *
            (z' ^ (u - j) * (starRingEnd ℂ z') ^ j / (Real.sqrt (u + 1 : ℝ) : ℂ)))
        = (((u + 1 : ℝ) : ℂ) / ((Real.sqrt (u + 1 : ℝ) : ℂ) * (Real.sqrt (u + 1 : ℝ) : ℂ))) *
            ((starRingEnd ℂ z) ^ (u - j) * z ^ j * (z' ^ (u - j) * (starRingEnd ℂ z') ^ j)) := by
          ring
      _ = w ^ (u - j) * wb ^ j := by
          rw [hsqrt, div_self (Complex.ofReal_ne_zero.mpr hu.ne'), one_mul, hmul]
  rw [mul_assoc, hinner]
  have hgeom : (w - wb) * ∑ j ∈ Finset.range (u + 1), w ^ (u - j) * wb ^ j =
      w ^ (u + 1) - wb ^ (u + 1) := by
    rw [← geom_sum₂_mul w wb (u + 1)]
    have hcomm : ∑ j ∈ Finset.range (u + 1), w ^ (u - j) * wb ^ j =
        ∑ j ∈ Finset.range (u + 1), w ^ j * wb ^ (u - j) := by
      rw [← Finset.sum_range_reflect (fun j => w ^ j * wb ^ (u - j)) (u + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ u := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hsub : u - (u - j) = j := Nat.sub_sub_self hj'
      simp [hsub]
    rw [hcomm, mul_comm]
    congr 1
  exact hgeom

/-- Exact trigonometric Dirichlet-kernel formula for `powerVecInner`:
when `conj(z) * z' = r * exp(i t)` with `sin t ≠ 0`,
`⟨Φ_u(z), Φ_u(z')⟩ = r^u * (sin((u + 1) t) / ((u + 1) * sin t))`. -/
theorem powerVecInner_eq_trig (u : ℕ) (z z' : ℂ) (r t : ℝ)
    (hw : starRingEnd ℂ z * z' = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    (hsin : Real.sin t ≠ 0) (hr : r ≠ 0) :
    powerVecInner u z z' =
      ((r ^ u * (Real.sin ((u + 1 : ℝ) * t) / ((u + 1 : ℝ) * Real.sin t)) : ℝ) : ℂ) := by
  have hwb : z * starRingEnd ℂ z' = (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) := by
    have h1 := congrArg (starRingEnd ℂ) hw
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal,
      ← Complex.exp_conj, Complex.conj_I] at h1
    simpa [mul_comm, mul_neg] using h1
  have htele := powerVecInner_mul_sub_conj u z z'
  rw [hw, hwb] at htele
  have hexp_diff : ∀ θ : ℝ,
      Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sin θ : ℂ) := by
    intro θ
    rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  have hpow1 : ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (u + 1) =
      (r : ℂ) ^ (u + 1) * Complex.exp ((((u + 1 : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hpow2 : ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) ^ (u + 1) =
      (r : ℂ) ^ (u + 1) * Complex.exp (-(((u + 1 : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hlhs_fac : (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) -
      (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) =
      (r : ℂ) * (2 * Complex.I * (Real.sin t : ℂ)) := by
    rw [← mul_sub, hexp_diff t]
  have hrhs_fac : ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (u + 1) -
      ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) ^ (u + 1) =
      (r : ℂ) ^ (u + 1) * (2 * Complex.I * (Real.sin ((u + 1 : ℝ) * t) : ℂ)) := by
    rw [hpow1, hpow2, ← mul_sub, hexp_diff ((u + 1 : ℝ) * t)]
  rw [hlhs_fac, hrhs_fac] at htele
  have hden_ne : (r : ℂ) * (2 * Complex.I * (Real.sin t : ℂ)) * ((u + 1 : ℝ) : ℂ) ≠ 0 := by
    have hu : (u + 1 : ℝ) ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr)
      (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin)))
      (Complex.ofReal_ne_zero.mpr hu)
  apply mul_left_cancel₀ hden_ne
  rw [htele]
  have hsinC : Complex.sin (t : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hsin
  have huC : ((u : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < u + 1 by positivity).ne'
  push_cast
  field_simp [hsinC, huC]
  ring

/-- Universal norm bound on `⟨Φ_u(z), Φ_u(z')⟩` for horizontal shift `z = a + i b'`,
`z' = (a + d) + i b'` (`b' > 0`, `d ≠ 0`):
`‖⟨Φ_u(z), Φ_u(z')⟩‖ ≤ ‖z‖^u * ‖z'‖^u * (‖z‖ * ‖z'‖) / ((u + 1) * b' * |d|)`. -/
theorem norm_powerVecInner_le (u : ℕ) (a b' d : ℝ) (hb : 0 < b') (hd : d ≠ 0) :
    let z : ℂ := ⟨a, b'⟩
    let z' : ℂ := ⟨a + d, b'⟩
    ‖powerVecInner u z z'‖ ≤
      ‖z‖ ^ u * ‖z'‖ ^ u * (‖z‖ * ‖z'‖ / (((u + 1 : ℝ) * b' * |d|))) := by
  intro z z'
  set w : ℂ := starRingEnd ℂ z * z'
  set wb : ℂ := z * starRingEnd ℂ z'
  have hwb_conj : wb = starRingEnd ℂ w := by
    simp [w, wb, mul_comm]
  have hdiff : w - wb = ⟨0, -2 * b' * d⟩ := by
    apply Complex.ext
    · simp [w, wb, z, z']
    · simp [w, wb, z, z']; ring
  have hnorm_diff : ‖w - wb‖ = 2 * b' * |d| := by
    rw [hdiff, Complex.norm_def, Complex.normSq_apply]
    simp only [zero_mul, zero_add]
    have hnonneg : 0 ≤ 2 * b' * |d| := by positivity
    rw [show (-2 * b' * d) * (-2 * b' * d) = (2 * b' * |d|) ^ 2 by
      rw [mul_pow, mul_pow, sq_abs]; ring]
    exact Real.sqrt_sq hnonneg
  have htele := congrArg norm (powerVecInner_mul_sub_conj u z z')
  simp only [norm_mul] at htele
  have hnorm_u : ‖((u + 1 : ℝ) : ℂ)‖ = (u + 1 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_w : ‖w‖ = ‖z‖ * ‖z'‖ := by simp [w]
  have hnorm_wb : ‖wb‖ = ‖z‖ * ‖z'‖ := by simp [wb]
  have htri : ‖w ^ (u + 1) - wb ^ (u + 1)‖ ≤ 2 * (‖z‖ * ‖z'‖) ^ (u + 1) := by
    calc
      ‖w ^ (u + 1) - wb ^ (u + 1)‖
        ≤ ‖w ^ (u + 1)‖ + ‖wb ^ (u + 1)‖ := norm_sub_le _ _
      _ = ‖w‖ ^ (u + 1) + ‖wb‖ ^ (u + 1) := by simp
      _ = 2 * (‖z‖ * ‖z'‖) ^ (u + 1) := by rw [hnorm_w, hnorm_wb]; ring
  rw [hnorm_diff, hnorm_u] at htele
  have hden : 0 < 2 * b' * |d| * (u + 1 : ℝ) := by
    have hd_pos : 0 < |d| := abs_pos.mpr hd
    positivity
  have hmul_le : 2 * b' * |d| * (u + 1 : ℝ) * ‖powerVecInner u z z'‖ ≤
      2 * (‖z‖ * ‖z'‖) ^ (u + 1) := by
    linarith [htele, htri]
  have hdiv := (le_div_iff₀' hden).mpr hmul_le
  refine hdiv.trans_eq ?_
  have hb_ne : b' ≠ 0 := hb.ne'
  have hd_ne : |d| ≠ 0 := (abs_pos.mpr hd).ne'
  have hu_ne : (u + 1 : ℝ) ≠ 0 := by positivity
  rw [pow_succ, mul_pow]
  field_simp [hb_ne, hd_ne, hu_ne]

/-- Sine/area bound on buyer success (`94W §1`):
when `|a| ≤ 2 b'` and `|d| ≥ 20 b' / u` with `u ≥ 7`, `b' > 0`,
`‖z‖ * ‖z'‖ / (b' * |d|) ≤ 5 * b' / |d| + √5 ≤ (u + 1) / 2`,
hence `|cos(angle)| ≤ 1 / 2`. -/
theorem buyer_sine_area_bound {u : ℕ} {a b' d : ℝ}
    (hu : 7 ≤ u) (hb : 0 < b') (ha : |a| ≤ 2 * b') (hd : 20 * b' / (u : ℝ) ≤ |d|) :
    let z : ℂ := ⟨a, b'⟩
    let z' : ℂ := ⟨a + d, b'⟩
    ‖z‖ * ‖z'‖ / (b' * |d|) ≤ 5 * b' / |d| + Real.sqrt 5 ∧
      5 * b' / |d| + Real.sqrt 5 ≤ ((u : ℝ) + 1) / 2 := by
  intro z z'
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hd_pos : 0 < |d| := lt_of_lt_of_le (by positivity) hd
  have hz_le : ‖z‖ ≤ Real.sqrt 5 * b' := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have ha2 : a * a ≤ 4 * b' ^ 2 := by
      have h1 : a ^ 2 ≤ (2 * b') ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
      nlinarith
    have h5 : a * a + b' * b' ≤ 5 * b' ^ 2 := by nlinarith
    calc
      Real.sqrt (a * a + b' * b') ≤ Real.sqrt (5 * b' ^ 2) := Real.sqrt_le_sqrt h5
      _ = Real.sqrt 5 * Real.sqrt (b' ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 5 * b' := by rw [Real.sqrt_sq hb.le]
  have hz'_le : ‖z'‖ ≤ Real.sqrt 5 * b' + |d| := by
    have hsub : z' = z + (d : ℂ) := by apply Complex.ext <;> simp [z, z']
    rw [hsub]
    calc
      ‖z + (d : ℂ)‖ ≤ ‖z‖ + ‖(d : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ + |d| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ Real.sqrt 5 * b' + |d| := by linarith
  constructor
  · have hprod : ‖z‖ * ‖z'‖ ≤ (Real.sqrt 5 * b') * (Real.sqrt 5 * b' + |d|) :=
      mul_le_mul hz_le hz'_le (norm_nonneg _) (by positivity)
    have hsimp : (Real.sqrt 5 * b') * (Real.sqrt 5 * b' + |d|) / (b' * |d|) =
        5 * b' / |d| + Real.sqrt 5 := by
      have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      field_simp [hb.ne', hd_pos.ne']
      nlinarith [hsq5]
    rw [← hsimp]
    exact div_le_div_of_nonneg_right hprod (by positivity)
  · have h5d : 5 * b' / |d| ≤ (u : ℝ) / 4 := by
      rw [div_le_iff₀ hd_pos]
      have hmul := mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ (u : ℝ) / 4 by positivity)
      have hsimp : (u : ℝ) / 4 * (20 * b' / (u : ℝ)) = 5 * b' := by
        field_simp [hu_pos.ne']; ring
      linarith
    have hsqrt5 : Real.sqrt 5 ≤ 9 / 4 := by
      rw [Real.sqrt_le_iff]
      norm_num
    have hu7 : (7 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    linarith

/-- Cosine contraction for a single buyer-success slot:
`|⟨Φ_u(z), Φ_u(z')⟩| ≤ (1 / 2) * √(‖Φ_u(z)‖² * ‖Φ_u(z')‖²)`. -/
theorem buyer_powerVecReal_dot_le_half {u : ℕ} {a b' d : ℝ}
    (hu : 7 ≤ u) (hb : 0 < b') (ha : |a| ≤ 2 * b') (hd : 20 * b' / (u : ℝ) ≤ |d|) :
    let z : ℂ := ⟨a, b'⟩
    let z' : ℂ := ⟨a + d, b'⟩
    |∑ p : Fin (u + 1) × Bool, powerVecReal u z p * powerVecReal u z' p| ≤
      (1 / 2 : ℝ) * Real.sqrt ((Complex.normSq z) ^ u * (Complex.normSq z') ^ u) := by
  intro z z'
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hd_ne : d ≠ 0 := by
    have : 0 < |d| := lt_of_lt_of_le (by positivity) hd
    exact abs_pos.mp this
  have hre : |∑ p : Fin (u + 1) × Bool, powerVecReal u z p * powerVecReal u z' p| ≤
      ‖powerVecInner u z z'‖ := by
    rw [powerVecReal_dot_eq_re]
    exact Complex.abs_re_le_norm _
  have hinner := norm_powerVecInner_le u a b' d hb hd_ne
  obtain ⟨h1, h2⟩ := buyer_sine_area_bound hu hb ha hd
  have hfrac : ‖z‖ * ‖z'‖ / (((u + 1 : ℝ) * b' * |d|)) ≤ 1 / 2 := by
    have hu1 : (0 : ℝ) < (u : ℝ) + 1 := by positivity
    have hrew : ‖z‖ * ‖z'‖ / (((u + 1 : ℝ) * b' * |d|)) =
        (‖z‖ * ‖z'‖ / (b' * |d|)) / ((u : ℝ) + 1) := by
      field_simp [hu1.ne', hb.ne', (abs_pos.mpr hd_ne).ne']
    rw [hrew, div_le_iff₀ hu1]
    linarith
  have hsqrt : Real.sqrt ((Complex.normSq z) ^ u * (Complex.normSq z') ^ u) =
      ‖z‖ ^ u * ‖z'‖ ^ u := by
    rw [Complex.normSq_eq_norm_sq z, Complex.normSq_eq_norm_sq z']
    have h1 : (‖z‖ ^ 2) ^ u = (‖z‖ ^ u) ^ 2 := by ring
    have h2 : (‖z'‖ ^ 2) ^ u = (‖z'‖ ^ u) ^ 2 := by ring
    rw [h1, h2, ← mul_pow, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  calc
    |∑ p : Fin (u + 1) × Bool, powerVecReal u z p * powerVecReal u z' p|
      ≤ ‖powerVecInner u z z'‖ := hre
    _ ≤ ‖z‖ ^ u * ‖z'‖ ^ u * (‖z‖ * ‖z'‖ / (((u + 1 : ℝ) * b' * |d|))) := hinner
    _ ≤ ‖z‖ ^ u * ‖z'‖ ^ u * (1 / 2) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (1 / 2) * (‖z‖ ^ u * ‖z'‖ ^ u) := by ring

/-- Perpendicular-projection lower bound (`94W §1`):
if `|⟨X, Y⟩| ≤ (1 / 2) √(‖X‖² ‖Y‖²)`, then `‖X - Y‖² ≥ (3 / 4) ‖X‖²`. -/
theorem perp_projection_flip_cost {ι : Type*} [Fintype ι] (X Y : ι → ℝ)
    (hcos : |∑ j : ι, X j * Y j| ≤
      (1 / 2 : ℝ) * Real.sqrt ((∑ j : ι, X j ^ 2) * (∑ j : ι, Y j ^ 2))) :
    (3 / 4 : ℝ) * ∑ j : ι, X j ^ 2 ≤ ∑ j : ι, (X j - Y j) ^ 2 := by
  set A : ℝ := ∑ j : ι, X j ^ 2
  set B : ℝ := ∑ j : ι, Y j ^ 2
  set C : ℝ := ∑ j : ι, X j * Y j
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ j : ι, (X j - Y j) ^ 2 = A - 2 * C + B := by
    have h1 : ∀ j : ι, (X j - Y j) ^ 2 = X j ^ 2 - 2 * (X j * Y j) + Y j ^ 2 := fun j => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hexp]
  have hC : 2 * C ≤ Real.sqrt (A * B) := by
    have hle := le_abs_self C
    linarith
  have hsq : Real.sqrt (A * B) = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B
  have hnonneg : 0 ≤ ((1 / 2 : ℝ) * Real.sqrt A - Real.sqrt B) ^ 2 := sq_nonneg _
  have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
  have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
  nlinarith [hnonneg, hsqA, hsqB, hsq, hC]

/-- Tensor-product cosine contraction: if one coordinate slot `s₀` satisfies `|⟨x_{s₀}, y_{s₀}⟩| ≤
(1 / 2) √(‖x_{s₀}‖² ‖y_{s₀}‖²)`, then the full tensor product satisfies the same `1 / 2` bound. -/
theorem tensor_cosine_contraction {S : Type*} [Fintype S] [DecidableEq S]
    {ι : S → Type*} [∀ s, Fintype (ι s)]
    (x y : ∀ s : S, ι s → ℝ) (s₀ : S)
    (hs₀ : |∑ p : ι s₀, x s₀ p * y s₀ p| ≤
      (1 / 2 : ℝ) * Real.sqrt ((∑ p : ι s₀, x s₀ p ^ 2) * (∑ p : ι s₀, y s₀ p ^ 2))) :
    |∑ idx : ∀ s : S, ι s, (∏ s : S, x s (idx s)) * (∏ s : S, y s (idx s))| ≤
      (1 / 2 : ℝ) * Real.sqrt
        ((∑ idx : ∀ s : S, ι s, (∏ s : S, x s (idx s)) ^ 2) *
          (∑ idx : ∀ s : S, ι s, (∏ s : S, y s (idx s)) ^ 2)) := by
  have hdot : ∑ idx : ∀ s : S, ι s, (∏ s : S, x s (idx s)) * (∏ s : S, y s (idx s)) =
      ∏ s : S, ∑ p : ι s, x s p * y s p := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun s p => x s p * y s p)).symm
  have hnx : ∑ idx : ∀ s : S, ι s, (∏ s : S, x s (idx s)) ^ 2 =
      ∏ s : S, ∑ p : ι s, x s p ^ 2 := by
    have h1 : ∀ idx : ∀ s : S, ι s, (∏ s : S, x s (idx s)) ^ 2 = ∏ s : S, x s (idx s) ^ 2 :=
      fun idx => (Finset.prod_pow Finset.univ 2 (fun s => x s (idx s))).symm
    simp_rw [h1]
    exact (Fintype.prod_sum (fun s p => x s p ^ 2)).symm
  have hny : ∑ idx : ∀ s : S, ι s, (∏ s : S, y s (idx s)) ^ 2 =
      ∏ s : S, ∑ p : ι s, y s p ^ 2 := by
    have h1 : ∀ idx : ∀ s : S, ι s, (∏ s : S, y s (idx s)) ^ 2 = ∏ s : S, y s (idx s) ^ 2 :=
      fun idx => (Finset.prod_pow Finset.univ 2 (fun s => y s (idx s))).symm
    simp_rw [h1]
    exact (Fintype.prod_sum (fun s p => y s p ^ 2)).symm
  rw [hdot, hnx, hny, Finset.abs_prod, ← Finset.prod_mul_distrib]
  have hsqrt_prod :
      Real.sqrt (∏ s : S, (∑ p : ι s, x s p ^ 2) * (∑ p : ι s, y s p ^ 2)) =
        ∏ s : S, Real.sqrt ((∑ p : ι s, x s p ^ 2) * (∑ p : ι s, y s p ^ 2)) := by
    refine (Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg fun s _ =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Finset.prod_nonneg fun s _ => Real.sqrt_nonneg _)).mpr ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ =>
      (Real.mul_self_sqrt (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))).symm
  rw [hsqrt_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  have hrest :
      ∏ s ∈ Finset.univ.erase s₀, |∑ p : ι s, x s p * y s p| ≤
        ∏ s ∈ Finset.univ.erase s₀,
          Real.sqrt ((∑ p : ι s, x s p ^ 2) * (∑ p : ι s, y s p ^ 2)) := by
    refine prod_le_prod_of_nonneg _ _ _ (fun s _ => abs_nonneg _) (fun s _ => ?_)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι s)) (x s) (y s)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  calc
    |∑ p : ι s₀, x s₀ p * y s₀ p| * ∏ s ∈ Finset.univ.erase s₀, |∑ p : ι s, x s p * y s p|
      ≤ ((1 / 2 : ℝ) * Real.sqrt ((∑ p : ι s₀, x s₀ p ^ 2) * (∑ p : ι s₀, y s₀ p ^ 2))) *
          ∏ s ∈ Finset.univ.erase s₀,
            Real.sqrt ((∑ p : ι s, x s p ^ 2) * (∑ p : ι s, y s p ^ 2)) :=
        mul_le_mul hs₀ hrest (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = (1 / 2 : ℝ) * (Real.sqrt ((∑ p : ι s₀, x s₀ p ^ 2) * (∑ p : ι s₀, y s₀ p ^ 2)) *
          ∏ s ∈ Finset.univ.erase s₀,
            Real.sqrt ((∑ p : ι s, x s p ^ 2) * (∑ p : ι s, y s p ^ 2))) := by ring

/-! ### 1C. Finite Allocation Maximizer & Simultaneous Margin Theorem (`94W §1`) -/

/-- A real affine score on the `m`-dimensional Boolean cube `Fin m → Bool`. -/
structure AffineScore (m : ℕ) where
  bias : ℝ
  w : Fin m → ℝ

/-- Evaluation of an affine score on a Boolean vertex `v`. -/
def AffineScore.eval {m : ℕ} (a : AffineScore m) (v : Fin m → Bool) : ℝ :=
  a.bias + ∑ i : Fin m, a.w i * bitInd (v i)

/-- Strictness: the affine score never vanishes on `{0, 1}^m`. -/
def AffineScore.IsStrict {m : ℕ} (a : AffineScore m) : Prop :=
  ∀ v : Fin m → Bool, a.eval v ≠ 0

theorem AffineScore.hasWalshDegLe_eval {m : ℕ} (a : AffineScore m) :
    HasWalshDegLe 1 a.eval := by
  unfold AffineScore.eval
  refine hasWalshDegLe_add (hasWalshDegLe_mono (Nat.zero_le 1) (hasWalshDegLe_const a.bias)) ?_
  refine hasWalshDegLe_sum Finset.univ (fun i v => a.w i * bitInd (v i)) fun i _ => ?_
  exact hasWalshDegLe_smul (a.w i) (hasWalshDegLe_bitInd i)

theorem AffineScore.eval_flipBit {m : ℕ} (a : AffineScore m) (v : Fin m → Bool) (i : Fin m) :
    a.eval (flipBit v i) = a.eval v + (if v i then -a.w i else a.w i) := by
  unfold AffineScore.eval
  have hdiff : (∑ j : Fin m, a.w j * bitInd (flipBit v i j)) -
      (∑ j : Fin m, a.w j * bitInd (v j)) = if v i then -a.w i else a.w i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [flipBit_apply_eq]
      cases v i <;> simp [bitInd]
    · intro j _ hji
      rw [flipBit_apply_ne v hji, sub_self]
    · simp
  linarith

/-- Slot index `(score_index, log2_size_index)` for the margin allocation game (`94W §1`). -/
abbrev MarginSlot (K m : ℕ) : Type := Fin K × Fin (Nat.log 2 m + 1)

/-- Target purchase size `2^t` of slot `(k, t)`. -/
def slotSize {K m : ℕ} (s : MarginSlot K m) : ℕ := 2 ^ s.2.1

/-- Valid disjoint purchase allocation for `K` affine scores on `m` variables. -/
structure MarginAlloc {K m : ℕ} (a : Fin K → AffineScore m) where
  buy : MarginSlot K m → Finset (Fin m)
  card_or_empty : ∀ s, buy s = ∅ ∨ ((buy s).card = slotSize s ∧ ∀ i ∈ buy s, (a s.1).w i ≠ 0)
  disjoint : ∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (buy s₁) (buy s₂)

/-- Fintype instance on valid allocations via embedding into `MarginSlot K m → Finset (Fin m)`. -/
noncomputable instance marginAllocFintype {K m : ℕ} (a : Fin K → AffineScore m) :
    Fintype (MarginAlloc a) := by
  classical
  exact Fintype.ofEquiv
    { buy : MarginSlot K m → Finset (Fin m) //
      (∀ s, buy s = ∅ ∨ ((buy s).card = slotSize s ∧ ∀ i ∈ buy s, (a s.1).w i ≠ 0)) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (buy s₁) (buy s₂)) }
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun A => ⟨A.buy, A.card_or_empty, A.disjoint⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The all-empty allocation is always valid. -/
def MarginAlloc.empty {K m : ℕ} (a : Fin K → AffineScore m) : MarginAlloc a where
  buy := fun _ => ∅
  card_or_empty := fun _ => Or.inl rfl
  disjoint := fun _ _ _ => Finset.disjoint_empty_left _

instance marginAllocNonempty {K m : ℕ} (a : Fin K → AffineScore m) : Nonempty (MarginAlloc a) :=
  ⟨MarginAlloc.empty a⟩

/-- Imaginary margin parameter `b'` for a purchase `S` of score `a_k` with power `u_k`:
`u_k * min_{i ∈ S} |w_{ki}| / 20` if `S` is nonempty, else `0`. -/
noncomputable def purchaseBPrime {m : ℕ} (ak : AffineScore m) (uk : ℕ) (S : Finset (Fin m)) : ℝ :=
  if h : S.Nonempty then (uk : ℝ) * (S.inf' h (fun i => |ak.w i|)) / 20 else 0

theorem purchaseBPrime_empty {m : ℕ} (ak : AffineScore m) (uk : ℕ) :
    purchaseBPrime ak uk ∅ = 0 := by
  simp [purchaseBPrime]

theorem purchaseBPrime_pos {m : ℕ} {ak : AffineScore m} {uk : ℕ} {S : Finset (Fin m)}
    (hu : 0 < uk) (hS : S.Nonempty) (hnz : ∀ i ∈ S, ak.w i ≠ 0) :
    0 < purchaseBPrime ak uk S := by
  unfold purchaseBPrime
  simp only [hS, ↓reduceDIte]
  have hmin : 0 < S.inf' hS (fun i => |ak.w i|) := by
    rw [Finset.lt_inf'_iff]
    exact fun i hi => abs_pos.mpr (hnz i hi)
  have hu' : (0 : ℝ) < uk := by exact_mod_cast hu
  positivity

theorem purchaseBPrime_le_weight {m : ℕ} {ak : AffineScore m} {uk : ℕ} {S : Finset (Fin m)}
    (hu : 0 < uk) {i : Fin m} (hi : i ∈ S) :
    20 * purchaseBPrime ak uk S / (uk : ℝ) ≤ |ak.w i| := by
  have hS : S.Nonempty := ⟨i, hi⟩
  unfold purchaseBPrime
  simp only [hS, ↓reduceDIte]
  have hu' : (0 : ℝ) < uk := by exact_mod_cast hu
  have hsimp : 20 * ((uk : ℝ) * S.inf' hS (fun j => |ak.w j|) / 20) / (uk : ℝ) =
      S.inf' hS (fun j => |ak.w j|) := by
    field_simp [hu'.ne']
  rw [hsimp]
  exact Finset.inf'_le (fun j => |ak.w j|) hi

/-- Complex score `z_s(v) = a_{s.1}(v) + i b'_s` for slot `s` under allocation `A`. -/
noncomputable def slotZ {K m : ℕ} {a : Fin K → AffineScore m} (u : Fin K → ℕ)
    (A : MarginAlloc a) (s : MarginSlot K m) (v : Fin m → Bool) : ℂ :=
  ⟨(a s.1).eval v, purchaseBPrime (a s.1) (u s.1) (A.buy s)⟩

/-- Slot weight `(a(v)² + b'²)^{u_a}` at vertex `v`. -/
noncomputable def slotWeight {K m : ℕ} {a : Fin K → AffineScore m} (u : Fin K → ℕ)
    (A : MarginAlloc a) (s : MarginSlot K m) (v : Fin m → Bool) : ℝ :=
  ((a s.1).eval v ^ 2 + purchaseBPrime (a s.1) (u s.1) (A.buy s) ^ 2) ^ (u s.1)

/-- Full product weight `P(v) = ∏_s (a(v)² + b'²)^{u_a}` at vertex `v`. -/
noncomputable def allocWeight {K m : ℕ} {a : Fin K → AffineScore m} (u : Fin K → ℕ)
    (A : MarginAlloc a) (v : Fin m → Bool) : ℝ :=
  ∏ s : MarginSlot K m, slotWeight u A s v

/-- Total purchase exponent cost `∑_{buying s} u_{s.1}`. -/
noncomputable def allocCost {K m : ℕ} {a : Fin K → AffineScore m} (u : Fin K → ℕ)
    (A : MarginAlloc a) : ℕ :=
  ∑ s : MarginSlot K m, if (A.buy s).Nonempty then u s.1 else 0

/-- Exponential form of the finite allocation objective:
`(∑_v P(v)) / 2^{∑_{buying} u_a}`, whose binary log is `log₂(∑_v P(v)) - ∑_{buying} u_a`. -/
noncomputable def allocObjective {K m : ℕ} {a : Fin K → AffineScore m} (u : Fin K → ℕ)
    (A : MarginAlloc a) : ℝ :=
  (∑ v : Fin m → Bool, allocWeight u A v) / (2 : ℝ) ^ (allocCost u A)

theorem allocWeight_pos {K m : ℕ} {a : Fin K → AffineScore m} (ha : ∀ k, (a k).IsStrict)
    (u : Fin K → ℕ) (A : MarginAlloc a) (v : Fin m → Bool) :
    0 < allocWeight u A v := by
  unfold allocWeight slotWeight
  refine Finset.prod_pos fun s _ => pow_pos ?_ _
  have h1 : 0 < (a s.1).eval v ^ 2 := sq_pos_of_ne_zero (ha s.1 v)
  have h2 : 0 ≤ purchaseBPrime (a s.1) (u s.1) (A.buy s) ^ 2 := sq_nonneg _
  linarith

theorem sum_allocWeight_pos {K m : ℕ} {a : Fin K → AffineScore m} (ha : ∀ k, (a k).IsStrict)
    (u : Fin K → ℕ) (A : MarginAlloc a) :
    0 < ∑ v : Fin m → Bool, allocWeight u A v := by
  refine Finset.sum_pos (fun v _ => allocWeight_pos ha u A v) Finset.univ_nonempty

/-- Binary-log equivalence: maximizing `allocObjective` is equivalent to maximizing
`Real.logb 2 (∑_v P(v)) - ∑_{buying} u_a`. -/
theorem allocObjective_le_iff_logb {K m : ℕ} {a : Fin K → AffineScore m}
    (ha : ∀ k, (a k).IsStrict) (u : Fin K → ℕ) (A B : MarginAlloc a) :
    allocObjective u A ≤ allocObjective u B ↔
      Real.logb 2 (∑ v : Fin m → Bool, allocWeight u A v) - (allocCost u A : ℝ) ≤
        Real.logb 2 (∑ v : Fin m → Bool, allocWeight u B v) - (allocCost u B : ℝ) := by
  have hA : 0 < ∑ v : Fin m → Bool, allocWeight u A v := sum_allocWeight_pos ha u A
  have hB : 0 < ∑ v : Fin m → Bool, allocWeight u B v := sum_allocWeight_pos ha u B
  have h2A : (0 : ℝ) < (2 : ℝ) ^ allocCost u A := by positivity
  have h2B : (0 : ℝ) < (2 : ℝ) ^ allocCost u B := by positivity
  have hlog : ∀ (x : ℝ) (c : ℕ), 0 < x →
      Real.logb 2 (x / (2 : ℝ) ^ c) = Real.logb 2 x - (c : ℝ) := by
    intro x c hx
    rw [Real.logb_div hx.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one]
  unfold allocObjective
  rw [← hlog _ _ hA, ← hlog _ _ hB]
  constructor
  · intro h
    exact Real.logb_le_logb_of_le (by norm_num) (div_pos hA h2A) h
  · intro h
    by_contra hlt
    push Not at hlt
    have := Real.logb_lt_logb (b := 2) (by norm_num) (div_pos hB h2B) hlt
    linarith

/-- Removing a single buying slot `s₀` from an allocation `A`. -/
def MarginAlloc.removeSlot {K m : ℕ} {a : Fin K → AffineScore m}
    (A : MarginAlloc a) (s₀ : MarginSlot K m) : MarginAlloc a where
  buy := Function.update A.buy s₀ ∅
  card_or_empty := by
    intro s
    by_cases hs : s = s₀
    · subst hs; left; simp
    · simpa [Function.update_of_ne hs] using A.card_or_empty s
  disjoint := by
    intro s₁ s₂ hne
    by_cases h1 : s₁ = s₀
    · subst h1; simp
    · by_cases h2 : s₂ = s₀
      · subst h2; simp
      · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using A.disjoint s₁ s₂ hne

/-- Adding a feasible purchase `S` to an off slot `s₀` of allocation `A`. -/
def MarginAlloc.addSlot {K m : ℕ} {a : Fin K → AffineScore m}
    (A : MarginAlloc a) (s₀ : MarginSlot K m) (S : Finset (Fin m))
    (hcard : S.card = slotSize s₀) (hnz : ∀ i ∈ S, (a s₀.1).w i ≠ 0)
    (hdisj : ∀ s, s ≠ s₀ → Disjoint S (A.buy s)) : MarginAlloc a where
  buy := Function.update A.buy s₀ S
  card_or_empty := by
    intro s
    by_cases hs : s = s₀
    · subst hs; right; simpa using ⟨hcard, hnz⟩
    · simpa [Function.update_of_ne hs] using A.card_or_empty s
  disjoint := by
    intro s₁ s₂ hne
    by_cases h1 : s₁ = s₀
    · subst h1
      simpa [Function.update_of_ne (Ne.symm hne)] using hdisj s₂ (Ne.symm hne)
    · by_cases h2 : s₂ = s₀
      · subst h2
        simpa [Function.update_of_ne h1] using (hdisj s₁ h1).symm
      · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using A.disjoint s₁ s₂ hne

/-- Buyer mass bound (`94W §1`): for any maximizer `A` and any active buyer slot `s₀`,
the `P`-mass of vertices with `|a(v)| > 2 b'` is at most `(5 / 8)^{u_a} ∑_v P(v)`. -/
theorem maximizer_buyer_mass_bound {K m : ℕ} {a : Fin K → AffineScore m}
    (ha : ∀ k, (a k).IsStrict) (u : Fin K → ℕ)
    (A : MarginAlloc a) (hmax : ∀ B : MarginAlloc a, allocObjective u B ≤ allocObjective u A)
    (s₀ : MarginSlot K m) (hbuy : (A.buy s₀).Nonempty) :
    let b' := purchaseBPrime (a s₀.1) (u s₀.1) (A.buy s₀)
    ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => 2 * b' < |(a s₀.1).eval v|),
        allocWeight u A v ≤
      (5 / 8 : ℝ) ^ (u s₀.1) * ∑ v : Fin m → Bool, allocWeight u A v := by
  intro b'
  set A' := A.removeSlot s₀
  have hcost : allocCost u A = allocCost u A' + u s₀.1 := by
    unfold allocCost
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
    have h0 : (if (A'.buy s₀).Nonempty then u s₀.1 else 0) = 0 := by simp [A', MarginAlloc.removeSlot]
    have h1 : (if (A.buy s₀).Nonempty then u s₀.1 else 0) = u s₀.1 := by simp [hbuy]
    have hrest : ∑ s ∈ Finset.univ.erase s₀, (if (A.buy s).Nonempty then u s.1 else 0) =
        ∑ s ∈ Finset.univ.erase s₀, (if (A'.buy s).Nonempty then u s.1 else 0) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      simp [A', MarginAlloc.removeSlot, Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    omega
  have hobj := hmax A'
  unfold allocObjective at hobj
  rw [hcost, pow_add] at hobj
  have hsum_rem : ∑ v : Fin m → Bool, allocWeight u A' v ≤
      (1 / 2 : ℝ) ^ (u s₀.1) * ∑ v : Fin m → Bool, allocWeight u A v := by
    have h2c : (0 : ℝ) < (2 : ℝ) ^ allocCost u A' := by positivity
    have h2u : (0 : ℝ) < (2 : ℝ) ^ u s₀.1 := by positivity
    rw [div_le_div_iff₀ h2c (mul_pos h2c h2u)] at hobj
    have hle : (∑ v : Fin m → Bool, allocWeight u A' v) * (2 : ℝ) ^ u s₀.1 ≤
        ∑ v : Fin m → Bool, allocWeight u A v := by
      nlinarith
    rw [one_div, inv_pow, mul_comm]
    exact (le_mul_inv_iff₀ h2u).mpr hle
  have hpoint : ∀ v ∈ Finset.univ.filter (fun v : Fin m → Bool => 2 * b' < |(a s₀.1).eval v|),
      (4 / 5 : ℝ) ^ (u s₀.1) * allocWeight u A v ≤ allocWeight u A' v := by
    intro v hv
    have hgt : 2 * b' < |(a s₀.1).eval v| := (Finset.mem_filter.mp hv).2
    have hrest_eq : ∏ s ∈ Finset.univ.erase s₀, slotWeight u A' s v =
        ∏ s ∈ Finset.univ.erase s₀, slotWeight u A s v := by
      refine Finset.prod_congr rfl fun s hs => ?_
      simp [slotWeight, A', MarginAlloc.removeSlot,
        Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    have hrest_nn : 0 ≤ ∏ s ∈ Finset.univ.erase s₀, slotWeight u A s v :=
      Finset.prod_nonneg fun s _ => pow_nonneg (by positivity) _
    have hbase : (4 / 5 : ℝ) * ((a s₀.1).eval v ^ 2 + b' ^ 2) ≤ (a s₀.1).eval v ^ 2 := by
      have hb'nn : 0 ≤ b' := by
        unfold b' purchaseBPrime
        by_cases hne : (A.buy s₀).Nonempty
        · simp only [hne, ↓reduceDIte]
          have hmin : 0 ≤ (A.buy s₀).inf' hne (fun i => |(a s₀.1).w i|) := by
            rw [Finset.le_inf'_iff]; exact fun _ _ => abs_nonneg _
          positivity
        · simp [hne]
      have hsq : (2 * b') ^ 2 < ((a s₀.1).eval v) ^ 2 := by
        nlinarith [sq_abs ((a s₀.1).eval v), abs_nonneg ((a s₀.1).eval v)]
      nlinarith
    have hpow : (4 / 5 : ℝ) ^ (u s₀.1) * slotWeight u A s₀ v ≤ slotWeight u A' s₀ v := by
      unfold slotWeight
      have h0 : purchaseBPrime (a s₀.1) (u s₀.1) (A'.buy s₀) = 0 := by
        simp [A', MarginAlloc.removeSlot, purchaseBPrime_empty]
      rw [h0, show (0 : ℝ) ^ 2 = 0 by ring, add_zero, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase (u s₀.1)
    unfold allocWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀), hrest_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow hrest_nn
  have hchain : (4 / 5 : ℝ) ^ (u s₀.1) *
      ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => 2 * b' < |(a s₀.1).eval v|),
        allocWeight u A v ≤
      (1 / 2 : ℝ) ^ (u s₀.1) * ∑ v : Fin m → Bool, allocWeight u A v := by
    calc
      (4 / 5 : ℝ) ^ (u s₀.1) *
          ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => 2 * b' < |(a s₀.1).eval v|),
            allocWeight u A v
        = ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => 2 * b' < |(a s₀.1).eval v|),
            (4 / 5 : ℝ) ^ (u s₀.1) * allocWeight u A v := Finset.mul_sum _ _ _
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => 2 * b' < |(a s₀.1).eval v|),
            allocWeight u A' v := Finset.sum_le_sum hpoint
      _ ≤ ∑ v : Fin m → Bool, allocWeight u A' v :=
          Finset.sum_le_univ_sum_of_nonneg (fun v => (allocWeight_pos ha u A' v).le)
      _ ≤ (1 / 2 : ℝ) ^ (u s₀.1) * ∑ v : Fin m → Bool, allocWeight u A v := hsum_rem
  have h45 : (0 : ℝ) < (4 / 5 : ℝ) ^ (u s₀.1) := by positivity
  have hrat : (1 / 2 : ℝ) ^ (u s₀.1) / (4 / 5 : ℝ) ^ (u s₀.1) = (5 / 8 : ℝ) ^ (u s₀.1) := by
    rw [← div_pow]; norm_num
  rw [← hrat, div_mul_eq_mul_div]
  exact (le_div_iff₀' h45).mpr hchain

/-- Feasible-addition mass bound (`94W §1`): for any maximizer `A`, any off slot `s₀`, and any
feasible purchase `S`, the `P`-mass of vertices with `|a(v)| ≤ b'_add / 2` is at most
`(2 / 5)^{u_a} ∑_v P(v)`. -/
theorem maximizer_addition_mass_bound {K m : ℕ} {a : Fin K → AffineScore m}
    (ha : ∀ k, (a k).IsStrict) (u : Fin K → ℕ)
    (A : MarginAlloc a) (hmax : ∀ B : MarginAlloc a, allocObjective u B ≤ allocObjective u A)
    (s₀ : MarginSlot K m) (hoff : A.buy s₀ = ∅) (S : Finset (Fin m))
    (hcard : S.card = slotSize s₀) (hnz : ∀ i ∈ S, (a s₀.1).w i ≠ 0)
    (hdisj : ∀ s, s ≠ s₀ → Disjoint S (A.buy s)) :
    let b' := purchaseBPrime (a s₀.1) (u s₀.1) S
    ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => |(a s₀.1).eval v| ≤ b' / 2),
        allocWeight u A v ≤
      (2 / 5 : ℝ) ^ (u s₀.1) * ∑ v : Fin m → Bool, allocWeight u A v := by
  intro b'
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, hcard]
    unfold slotSize; positivity
  set A' := A.addSlot s₀ S hcard hnz hdisj
  have hcost : allocCost u A' = allocCost u A + u s₀.1 := by
    unfold allocCost
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
    have h0 : (if (A.buy s₀).Nonempty then u s₀.1 else 0) = 0 := by simp [hoff]
    have h1 : (if (A'.buy s₀).Nonempty then u s₀.1 else 0) = u s₀.1 := by
      simp [A', MarginAlloc.addSlot, hSne]
    have hrest : ∑ s ∈ Finset.univ.erase s₀, (if (A'.buy s).Nonempty then u s.1 else 0) =
        ∑ s ∈ Finset.univ.erase s₀, (if (A.buy s).Nonempty then u s.1 else 0) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      simp [A', MarginAlloc.addSlot, Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    omega
  have hobj := hmax A'
  unfold allocObjective at hobj
  rw [hcost, pow_add] at hobj
  have hsum_add : ∑ v : Fin m → Bool, allocWeight u A' v ≤
      (2 : ℝ) ^ (u s₀.1) * ∑ v : Fin m → Bool, allocWeight u A v := by
    have h2c : (0 : ℝ) < (2 : ℝ) ^ allocCost u A := by positivity
    have h2u : (0 : ℝ) < (2 : ℝ) ^ u s₀.1 := by positivity
    rw [div_le_div_iff₀ (mul_pos h2c h2u) h2c] at hobj
    nlinarith
  have hpoint : ∀ v ∈ Finset.univ.filter (fun v : Fin m → Bool => |(a s₀.1).eval v| ≤ b' / 2),
      (5 : ℝ) ^ (u s₀.1) * allocWeight u A v ≤ allocWeight u A' v := by
    intro v hv
    have hle : |(a s₀.1).eval v| ≤ b' / 2 := (Finset.mem_filter.mp hv).2
    have hrest_eq : ∏ s ∈ Finset.univ.erase s₀, slotWeight u A' s v =
        ∏ s ∈ Finset.univ.erase s₀, slotWeight u A s v := by
      refine Finset.prod_congr rfl fun s hs => ?_
      simp [slotWeight, A', MarginAlloc.addSlot,
        Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    have hrest_nn : 0 ≤ ∏ s ∈ Finset.univ.erase s₀, slotWeight u A s v :=
      Finset.prod_nonneg fun s _ => pow_nonneg (by positivity) _
    have hbase : 5 * (a s₀.1).eval v ^ 2 ≤ (a s₀.1).eval v ^ 2 + b' ^ 2 := by
      have hsq : ((a s₀.1).eval v) ^ 2 ≤ (b' / 2) ^ 2 := by
        nlinarith [sq_abs ((a s₀.1).eval v), abs_nonneg ((a s₀.1).eval v)]
      nlinarith
    have hpow : (5 : ℝ) ^ (u s₀.1) * slotWeight u A s₀ v ≤ slotWeight u A' s₀ v := by
      unfold slotWeight
      have h0 : purchaseBPrime (a s₀.1) (u s₀.1) (A.buy s₀) = 0 := by
        rw [hoff]; exact purchaseBPrime_empty _ _
      have h1 : purchaseBPrime (a s₀.1) (u s₀.1) (A'.buy s₀) = b' := by
        simp [A', MarginAlloc.addSlot, b']
      rw [h0, h1, show (0 : ℝ) ^ 2 = 0 by ring, add_zero, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase (u s₀.1)
    unfold allocWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀), hrest_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow hrest_nn
  have hchain : (5 : ℝ) ^ (u s₀.1) *
      ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => |(a s₀.1).eval v| ≤ b' / 2),
        allocWeight u A v ≤
      (2 : ℝ) ^ (u s₀.1) * ∑ v : Fin m → Bool, allocWeight u A v := by
    calc
      (5 : ℝ) ^ (u s₀.1) *
          ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => |(a s₀.1).eval v| ≤ b' / 2),
            allocWeight u A v
        = ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => |(a s₀.1).eval v| ≤ b' / 2),
            (5 : ℝ) ^ (u s₀.1) * allocWeight u A v := Finset.mul_sum _ _ _
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => |(a s₀.1).eval v| ≤ b' / 2),
            allocWeight u A' v := Finset.sum_le_sum hpoint
      _ ≤ ∑ v : Fin m → Bool, allocWeight u A' v :=
          Finset.sum_le_univ_sum_of_nonneg (fun v => (allocWeight_pos ha u A' v).le)
      _ ≤ (2 : ℝ) ^ (u s₀.1) * ∑ v : Fin m → Bool, allocWeight u A v := hsum_add
  have h5 : (0 : ℝ) < (5 : ℝ) ^ (u s₀.1) := by positivity
  have hrat : (2 : ℝ) ^ (u s₀.1) / (5 : ℝ) ^ (u s₀.1) = (2 / 5 : ℝ) ^ (u s₀.1) := by
    rw [← div_pow]
  rw [← hrat, div_mul_eq_mul_div]
  exact (le_div_iff₀' h5).mpr hchain

/-- Real and imaginary parts of `z(v)^n` have Walsh degree `≤ n` when `z(v).re` has degree `≤ 1`
and `z(v).im` is constant. -/
theorem hasWalshDegLe_complex_pow {m : ℕ} (z : (Fin m → Bool) → ℂ)
    (hre : HasWalshDegLe 1 (fun v => (z v).re)) (him : HasWalshDegLe 1 (fun v => (z v).im)) :
    ∀ n : ℕ, HasWalshDegLe n (fun v => (z v ^ n).re) ∧ HasWalshDegLe n (fun v => (z v ^ n).im) := by
  intro n
  induction n with
  | zero =>
    exact ⟨by simpa using hasWalshDegLe_const (m := m) 1,
           by simpa using hasWalshDegLe_const (m := m) 0⟩
  | succ n ih =>
    constructor
    · have h1 : (fun v => (z v ^ (n + 1)).re) =
          (fun v => (z v ^ n).re * (z v).re - (z v ^ n).im * (z v).im) := by
        ext v; simp [pow_succ, Complex.mul_re]
      rw [h1]
      exact hasWalshDegLe_sub (hasWalshDegLe_mul ih.1 hre) (hasWalshDegLe_mul ih.2 him)
    · have h2 : (fun v => (z v ^ (n + 1)).im) =
          (fun v => (z v ^ n).re * (z v).im + (z v ^ n).im * (z v).re) := by
        ext v; simp [pow_succ, Complex.mul_im]
      rw [h2]
      exact hasWalshDegLe_add (hasWalshDegLe_mul ih.1 him) (hasWalshDegLe_mul ih.2 hre)

/-- Every real/imaginary coordinate of `powerVecReal (u s.1) (slotZ u A s v)` has Walsh degree
at most `u s.1`. -/
theorem hasWalshDegLe_slotPowerVec {K m : ℕ} {a : Fin K → AffineScore m} (u : Fin K → ℕ)
    (A : MarginAlloc a) (s : MarginSlot K m) (p : Fin (u s.1 + 1) × Bool) :
    HasWalshDegLe (u s.1) (fun v => powerVecReal (u s.1) (slotZ u A s v) p) := by
  have hre : HasWalshDegLe 1 (fun v => (slotZ u A s v).re) := by
    simpa [slotZ] using (a s.1).hasWalshDegLe_eval
  have him : HasWalshDegLe 1 (fun v => (slotZ u A s v).im) := by
    simpa [slotZ] using hasWalshDegLe_mono (Nat.zero_le 1)
      (hasWalshDegLe_const (m := m) (purchaseBPrime (a s.1) (u s.1) (A.buy s)))
  have hcre : HasWalshDegLe 1 (fun v => (starRingEnd ℂ (slotZ u A s v)).re) := by
    simpa using hre
  have hcim : HasWalshDegLe 1 (fun v => (starRingEnd ℂ (slotZ u A s v)).im) := by
    have : (fun v => (starRingEnd ℂ (slotZ u A s v)).im) =
        (fun v => (-1 : ℝ) * (slotZ u A s v).im) := by ext v; simp
    rw [this]; exact hasWalshDegLe_smul (-1) him
  rcases p with ⟨j, b⟩
  have hp1 := hasWalshDegLe_complex_pow (fun v => slotZ u A s v) hre him (u s.1 - j.1)
  have hp2 := hasWalshDegLe_complex_pow (fun v => starRingEnd ℂ (slotZ u A s v)) hcre hcim j.1
  have hdeg : (u s.1 - j.1) + j.1 ≤ u s.1 := by omega
  set c : ℝ := (Real.sqrt ((u s.1 : ℝ) + 1))⁻¹
  cases b
  · have heq : (fun v => powerVecReal (u s.1) (slotZ u A s v) (j, false)) =
        (fun v => c * ((slotZ u A s v ^ (u s.1 - j.1)).re *
            ((starRingEnd ℂ (slotZ u A s v)) ^ j.1).im +
          (slotZ u A s v ^ (u s.1 - j.1)).im *
            ((starRingEnd ℂ (slotZ u A s v)) ^ j.1).re)) := by
      ext v
      simp only [powerVecReal, Bool.false_eq_true, ↓reduceIte, powerVec]
      rw [Complex.div_ofReal_im, Complex.mul_im, div_eq_inv_mul]
    rw [heq]
    exact hasWalshDegLe_mono hdeg (hasWalshDegLe_smul c (hasWalshDegLe_add
      (hasWalshDegLe_mul hp1.1 hp2.2) (hasWalshDegLe_mul hp1.2 hp2.1)))
  · have heq : (fun v => powerVecReal (u s.1) (slotZ u A s v) (j, true)) =
        (fun v => c * ((slotZ u A s v ^ (u s.1 - j.1)).re *
            ((starRingEnd ℂ (slotZ u A s v)) ^ j.1).re -
          (slotZ u A s v ^ (u s.1 - j.1)).im *
            ((starRingEnd ℂ (slotZ u A s v)) ^ j.1).im)) := by
      ext v
      simp only [powerVecReal, ↓reduceIte, powerVec]
      rw [Complex.div_ofReal_re, Complex.mul_re, div_eq_inv_mul]
    rw [heq]
    exact hasWalshDegLe_mono hdeg (hasWalshDegLe_smul c (hasWalshDegLe_sub
      (hasWalshDegLe_mul hp1.1 hp2.1) (hasWalshDegLe_mul hp1.2 hp2.2)))

/-- Total degree parameter `D = ∑_k u_k * (1 + ⌊log₂ m⌋)` for `K` scores on `m` variables. -/
def marginDegree {K : ℕ} (m : ℕ) (u : Fin K → ℕ) : ℕ :=
  ∑ k : Fin K, u k * (1 + Nat.log 2 m)

theorem sum_slot_powers_eq_marginDegree {K m : ℕ} (u : Fin K → ℕ) :
    ∑ s : MarginSlot K m, u s.1 = marginDegree m u := by
  unfold marginDegree MarginSlot
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [add_comm, mul_comm]

/-- Purchased-position count bound (`94W §1`): under a maximizing allocation `A` with all
powers `u_k ≥ 7`, the total number of purchased coordinates across all slots is at most `6 D`. -/
theorem maximizer_purchased_card_le {K m : ℕ} {a : Fin K → AffineScore m}
    (ha : ∀ k, (a k).IsStrict) (u : Fin K → ℕ) (hu : ∀ k, 7 ≤ u k)
    (A : MarginAlloc a) (hmax : ∀ B : MarginAlloc a, allocObjective u B ≤ allocObjective u A) :
    (Finset.univ.biUnion A.buy).card ≤ 6 * marginDegree m u := by
  classical
  set purchased : Finset (Fin m) := Finset.univ.biUnion A.buy
  set D : ℕ := marginDegree m u
  let F : (Fin m → Bool) → (∀ s : MarginSlot K m, Fin (u s.1 + 1) × Bool) → ℝ :=
    fun v idx => ∏ s : MarginSlot K m, powerVecReal (u s.1) (slotZ u A s v) (idx s)
  have hF_deg : ∀ idx, HasWalshDegLe D (fun v => F v idx) := by
    intro idx
    have hprod := hasWalshDegLe_prod (Finset.univ : Finset (MarginSlot K m))
      (fun s => u s.1) (fun s v => powerVecReal (u s.1) (slotZ u A s v) (idx s))
      (fun s _ => hasWalshDegLe_slotPowerVec u A s (idx s))
    rwa [sum_slot_powers_eq_marginDegree] at hprod
  have hF_norm : ∀ v : Fin m → Bool,
      ∑ idx : ∀ s : MarginSlot K m, Fin (u s.1 + 1) × Bool, (F v idx) ^ 2 = allocWeight u A v := by
    intro v
    dsimp only [F]
    have hpow : ∀ idx : ∀ s : MarginSlot K m, Fin (u s.1 + 1) × Bool,
        (∏ s : MarginSlot K m, powerVecReal (u s.1) (slotZ u A s v) (idx s)) ^ 2 =
          ∏ s : MarginSlot K m, powerVecReal (u s.1) (slotZ u A s v) (idx s) ^ 2 :=
      fun idx => (Finset.prod_pow Finset.univ 2 (fun s => powerVecReal (u s.1) (slotZ u A s v) (idx s))).symm
    simp_rw [hpow]
    rw [← Fintype.prod_sum (fun s p => powerVecReal (u s.1) (slotZ u A s v) p ^ 2)]
    unfold allocWeight
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [powerVecReal_normSq]
    unfold slotWeight slotZ
    simp [Complex.normSq_apply, sq]
  have hdir := vector_dirichlet_energy_le F hF_deg
  simp_rw [hF_norm] at hdir
  have hpos_cost : ∀ i ∈ purchased,
      (2 / 3 : ℝ) * ∑ v : Fin m → Bool, allocWeight u A v ≤
        ∑ v : Fin m → Bool, ∑ idx, (F v idx - F (flipBit v i) idx) ^ 2 := by
    intro i hi
    obtain ⟨s₀, _, his₀⟩ := Finset.mem_biUnion.mp hi
    have hbuy : (A.buy s₀).Nonempty := ⟨i, his₀⟩
    have hcard_nz : (A.buy s₀).card = slotSize s₀ ∧ ∀ j ∈ A.buy s₀, (a s₀.1).w j ≠ 0 :=
      (A.card_or_empty s₀).resolve_left hbuy.ne_empty
    set b' : ℝ := purchaseBPrime (a s₀.1) (u s₀.1) (A.buy s₀)
    have hb'_pos : 0 < b' := purchaseBPrime_pos (by have := hu s₀.1; omega) hbuy hcard_nz.2
    have hgood : ∀ v ∈ Finset.univ.filter (fun v : Fin m → Bool => |(a s₀.1).eval v| ≤ 2 * b'),
        (3 / 4 : ℝ) * allocWeight u A v ≤ ∑ idx, (F v idx - F (flipBit v i) idx) ^ 2 := by
      intro v hv
      have hva : |(a s₀.1).eval v| ≤ 2 * b' := (Finset.mem_filter.mp hv).2
      set d : ℝ := if v i then -(a s₀.1).w i else (a s₀.1).w i
      have hd_abs : |d| = |(a s₀.1).w i| := by
        dsimp only [d]; split_ifs <;> simp
      have hd_ge : 20 * b' / (u s₀.1 : ℝ) ≤ |d| := by
        rw [hd_abs]
        exact purchaseBPrime_le_weight (by have := hu s₀.1; omega) his₀
      have hz'_eq : slotZ u A s₀ (flipBit v i) = ⟨(a s₀.1).eval v + d, b'⟩ := by
        apply Complex.ext <;> simp [slotZ, AffineScore.eval_flipBit, d, b']
      have hdot_s₀ :
          |∑ p : Fin (u s₀.1 + 1) × Bool,
              powerVecReal (u s₀.1) (slotZ u A s₀ v) p *
                powerVecReal (u s₀.1) (slotZ u A s₀ (flipBit v i)) p| ≤
            (1 / 2 : ℝ) * Real.sqrt
              ((∑ p : Fin (u s₀.1 + 1) × Bool, powerVecReal (u s₀.1) (slotZ u A s₀ v) p ^ 2) *
                (∑ p : Fin (u s₀.1 + 1) × Bool,
                  powerVecReal (u s₀.1) (slotZ u A s₀ (flipBit v i)) p ^ 2)) := by
        rw [powerVecReal_normSq, powerVecReal_normSq, hz'_eq]
        exact buyer_powerVecReal_dot_le_half (hu s₀.1) hb'_pos hva hd_ge
      have htensor := tensor_cosine_contraction
        (fun s => powerVecReal (u s.1) (slotZ u A s v))
        (fun s => powerVecReal (u s.1) (slotZ u A s (flipBit v i))) s₀ hdot_s₀
      have hperp := perp_projection_flip_cost (F v) (F (flipBit v i)) htensor
      rwa [hF_norm v] at hperp
    have hfail := maximizer_buyer_mass_bound ha u A hmax s₀ hbuy
    have hpart :
        (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => |(a s₀.1).eval v| ≤ 2 * b'),
            allocWeight u A v) +
          (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => 2 * b' < |(a s₀.1).eval v|),
            allocWeight u A v) =
          ∑ v : Fin m → Bool, allocWeight u A v := by
      have hcompl :
          Finset.univ.filter (fun v : Fin m → Bool => 2 * b' < |(a s₀.1).eval v|) =
            Finset.univ.filter (fun v : Fin m → Bool => ¬(|(a s₀.1).eval v| ≤ 2 * b')) := by
        ext v; simp [not_le]
      rw [hcompl]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    have hpow58 : (5 / 8 : ℝ) ^ (u s₀.1) ≤ 1 / 9 := by
      have hle7 : (5 / 8 : ℝ) ^ (u s₀.1) ≤ (5 / 8 : ℝ) ^ 7 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (hu s₀.1)
      linarith [show (5 / 8 : ℝ) ^ 7 ≤ 1 / 9 by norm_num]
    have hsum_pos := sum_allocWeight_pos ha u A
    have hgood_mass : (8 / 9 : ℝ) * ∑ v : Fin m → Bool, allocWeight u A v ≤
        ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => |(a s₀.1).eval v| ≤ 2 * b'),
          allocWeight u A v := by
      have h1 : (5 / 8 : ℝ) ^ (u s₀.1) * ∑ v : Fin m → Bool, allocWeight u A v ≤
          (1 / 9 : ℝ) * ∑ v : Fin m → Bool, allocWeight u A v :=
        mul_le_mul_of_nonneg_right hpow58 hsum_pos.le
      linarith
    calc
      (2 / 3 : ℝ) * ∑ v : Fin m → Bool, allocWeight u A v
        = (3 / 4 : ℝ) * ((8 / 9 : ℝ) * ∑ v : Fin m → Bool, allocWeight u A v) := by ring
      _ ≤ (3 / 4 : ℝ) * ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => |(a s₀.1).eval v| ≤ 2 * b'),
            allocWeight u A v := mul_le_mul_of_nonneg_left hgood_mass (by norm_num)
      _ = ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => |(a s₀.1).eval v| ≤ 2 * b'),
            (3 / 4 : ℝ) * allocWeight u A v := Finset.mul_sum _ _ _
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => |(a s₀.1).eval v| ≤ 2 * b'),
            ∑ idx, (F v idx - F (flipBit v i) idx) ^ 2 := Finset.sum_le_sum hgood
      _ ≤ ∑ v : Fin m → Bool, ∑ idx, (F v idx - F (flipBit v i) idx) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun v => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_purch :
      (purchased.card : ℝ) * ((2 / 3 : ℝ) * ∑ v : Fin m → Bool, allocWeight u A v) ≤
        4 * (D : ℝ) * ∑ v : Fin m → Bool, allocWeight u A v := by
    calc
      (purchased.card : ℝ) * ((2 / 3 : ℝ) * ∑ v : Fin m → Bool, allocWeight u A v)
        = ∑ _i ∈ purchased, (2 / 3 : ℝ) * ∑ v : Fin m → Bool, allocWeight u A v := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ purchased, ∑ v : Fin m → Bool, ∑ idx, (F v idx - F (flipBit v i) idx) ^ 2 :=
          Finset.sum_le_sum hpos_cost
      _ ≤ ∑ i : Fin m, ∑ v : Fin m → Bool, ∑ idx, (F v idx - F (flipBit v i) idx) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun i =>
            Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = ∑ v : Fin m → Bool, ∑ i : Fin m, ∑ idx, (F v idx - F (flipBit v i) idx) ^ 2 :=
          Finset.sum_comm
      _ ≤ 4 * (D : ℝ) * ∑ v : Fin m → Bool, allocWeight u A v := hdir
  have hsum_pos := sum_allocWeight_pos ha u A
  have hreal : (purchased.card : ℝ) ≤ 6 * (D : ℝ) := by nlinarith
  exact_mod_cast hreal

/-- **Simultaneous Margin Theorem (`94W §1`):**
Given `K` strict affine scores `a_k` on `m ≥ 1` Boolean variables with powers `u_k ≥ 7` satisfying
`∑_{s} (2/5)^{u_{s.1}} < 1` (e.g. `u_k ≥ 100 L`, `D ≤ N`, `2^L ≥ 4 N`), there exist a vertex
`v : Fin m → Bool` and an exceptional coordinate set `E ⊆ Fin m` of cardinality at most `20 D`
(in fact `≤ 19 D`) such that for EVERY score `k` and EVERY coordinate `i ∉ E`,
`|(a k).w i| < 40 * |(a k).eval v| / u k`. -/
theorem simultaneous_margin_lemma {K m : ℕ} (a : Fin K → AffineScore m)
    (ha : ∀ k, (a k).IsStrict) (u : Fin K → ℕ) (hu : ∀ k, 7 ≤ u k)
    (hunion : ∑ s : MarginSlot K m, (2 / 5 : ℝ) ^ (u s.1) < 1) :
    ∃ (v : Fin m → Bool) (E : Finset (Fin m)),
      E.card ≤ 20 * marginDegree m u ∧
      ∀ (k : Fin K) (i : Fin m), i ∉ E →
        |(a k).w i| < 40 * |(a k).eval v| / (u k : ℝ) := by
  classical
  -- Step 1: Pick a maximizer over the finite nonempty set of allocations
  obtain ⟨A, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (MarginAlloc a))
    (allocObjective u) Finset.univ_nonempty
  have hmax' : ∀ B : MarginAlloc a, allocObjective u B ≤ allocObjective u A :=
    fun B => hmax B (Finset.mem_univ B)
  -- Step 2: Purchased positions have cardinality ≤ 6 D
  set purchased : Finset (Fin m) := Finset.univ.biUnion A.buy
  have hpurch_le : purchased.card ≤ 6 * marginDegree m u :=
    maximizer_purchased_card_le ha u hu A hmax'
  set unsold : Finset (Fin m) := Finset.univ \ purchased
  -- Step 3: For each score k, define largest buying size M_k, cap_k, and decreasing weight sort
  let unsoldNz : Fin K → Finset (Fin m) :=
    fun k => unsold.filter (fun i => (a k).w i ≠ 0)
  let decRel : Fin K → Fin m → Fin m → Prop :=
    fun k i j => |(a k).w j| < |(a k).w i| ∨ (|(a k).w j| = |(a k).w i| ∧ i.1 ≤ j.1)
  have htotal : ∀ k, Std.Total (decRel k) := fun k => ⟨fun i j => by
    rcases lt_trichotomy |(a k).w j| |(a k).w i| with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total i.1 j.1 with hij | hji
      · exact Or.inl (Or.inr ⟨h, hij⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hji⟩)
    · exact Or.inr (Or.inl h)⟩
  have htrans : ∀ k, IsTrans (Fin m) (decRel k) := fun k => ⟨fun x y z hxy hyz => by
    rcases hxy with h1 | ⟨h1, h1'⟩ <;> rcases hyz with h2 | ⟨h2, h2'⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h2.trans h1, le_trans h1' h2'⟩⟩
  have hantisymm : ∀ k, Std.Antisymm (decRel k) := fun k => ⟨fun x y hxy hyx => by
    rcases hxy with h1 | ⟨h1, h1'⟩ <;> rcases hyx with h2 | ⟨h2, h2'⟩
    · exact False.elim (lt_asymm h1 h2)
    · exact False.elim (ne_of_lt h1 h2.symm)
    · exact False.elim (ne_of_lt h2 h1.symm)
    · exact Fin.ext (le_antisymm h1' h2')⟩
  let sortedList : Fin K → List (Fin m) :=
    fun k => @Finset.sort (Fin m) (unsoldNz k) (decRel k) (Classical.decRel _)
      (htrans k) (hantisymm k) (htotal k)
  let maxBuy : Fin K → ℕ := fun k =>
    Finset.univ.sup (fun t : Fin (Nat.log 2 m + 1) => (A.buy (k, t)).card)
  let cap : Fin K → ℕ := fun k => if maxBuy k = 0 then 1 else 2 * maxBuy k
  let topExcl : Fin K → Finset (Fin m) := fun k => ((sortedList k).take (cap k)).toFinset
  set E : Finset (Fin m) := purchased ∪ Finset.univ.biUnion topExcl
  -- Step 4: Bound |E| ≤ 19 D ≤ 20 D
  have hE_card : E.card ≤ 20 * marginDegree m u := by
    have htop_le : ∀ k : Fin K, (topExcl k).card ≤ cap k := fun k =>
      (List.toFinset_card_le _).trans (List.length_take_le _ _)
    have hcap_le : ∀ k : Fin K, cap k ≤ 1 + 2 * ∑ t : Fin (Nat.log 2 m + 1), (A.buy (k, t)).card := by
      intro k
      dsimp only [cap]
      split_ifs with h0
      · omega
      · have hsup : maxBuy k ≤ ∑ t : Fin (Nat.log 2 m + 1), (A.buy (k, t)).card := by
          unfold maxBuy
          rw [Finset.sup_le_iff]
          intro t _
          exact Finset.single_le_sum (f := fun t : Fin (Nat.log 2 m + 1) => (A.buy (k, t)).card)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        omega
    have hpurch_eq : ∑ k : Fin K, ∑ t : Fin (Nat.log 2 m + 1), (A.buy (k, t)).card = purchased.card := by
      rw [← Fintype.sum_prod_type']
      have hdisj_all : Set.PairwiseDisjoint (Finset.univ : Finset (MarginSlot K m)) A.buy :=
        fun s₁ _ s₂ _ hne => A.disjoint s₁ s₂ hne
      exact (Finset.card_biUnion hdisj_all).symm
    have hK_le_D : K ≤ marginDegree m u := by
      unfold marginDegree
      calc
        K = ∑ _k : Fin K, 1 := by simp
        _ ≤ ∑ k : Fin K, u k * (1 + Nat.log 2 m) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk := hu k
          nlinarith
    have hsum_top : (Finset.univ.biUnion topExcl).card ≤ K + 2 * purchased.card := by
      calc
        (Finset.univ.biUnion topExcl).card
          ≤ ∑ k : Fin K, (topExcl k).card := Finset.card_biUnion_le
        _ ≤ ∑ k : Fin K, (1 + 2 * ∑ t : Fin (Nat.log 2 m + 1), (A.buy (k, t)).card) :=
            Finset.sum_le_sum fun k _ => (htop_le k).trans (hcap_le k)
        _ = (∑ _k : Fin K, 1) + 2 * ∑ k : Fin K, ∑ t : Fin (Nat.log 2 m + 1), (A.buy (k, t)).card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = K + 2 * purchased.card := by simp [hpurch_eq]
    calc
      E.card ≤ purchased.card + (Finset.univ.biUnion topExcl).card := Finset.card_union_le _ _
      _ ≤ purchased.card + (K + 2 * purchased.card) := by omega
      _ = K + 3 * purchased.card := by omega
      _ ≤ marginDegree m u + 3 * (6 * marginDegree m u) := by omega
      _ ≤ 20 * marginDegree m u := by omega
  -- Step 5: Define the candidate feasible purchase S_s for each slot s
  let candSet : MarginSlot K m → Finset (Fin m) :=
    fun s => ((sortedList s.1).take (slotSize s)).toFinset
  let isOffFeas : MarginSlot K m → Prop :=
    fun s => A.buy s = ∅ ∧ slotSize s ≤ (unsoldNz s.1).card
  let badVerts : MarginSlot K m → Finset (Fin m → Bool) := fun s =>
    if isOffFeas s then
      Finset.univ.filter (fun v : Fin m → Bool =>
        |(a s.1).eval v| ≤ purchaseBPrime (a s.1) (u s.1) (candSet s) / 2)
    else ∅
  have hbad_le : ∀ s : MarginSlot K m,
      ∑ v ∈ badVerts s, allocWeight u A v ≤
        (2 / 5 : ℝ) ^ (u s.1) * ∑ v : Fin m → Bool, allocWeight u A v := by
    intro s
    dsimp only [badVerts]
    split_ifs with hfeas
    · rcases hfeas with ⟨hoff, hlen⟩
      have hnodup : (sortedList s.1).Nodup :=
        @Finset.sort_nodup (Fin m) (unsoldNz s.1) (decRel s.1) (Classical.decRel _)
          (htrans s.1) (hantisymm s.1) (htotal s.1)
      have hlen_list : (sortedList s.1).length = (unsoldNz s.1).card :=
        @Finset.length_sort (Fin m) (unsoldNz s.1) (decRel s.1) (Classical.decRel _)
          (htrans s.1) (hantisymm s.1) (htotal s.1)
      have hcard_cand : (candSet s).card = slotSize s := by
        dsimp only [candSet]
        rw [List.toFinset_card_of_nodup (hnodup.take), List.length_take, hlen_list, min_eq_left hlen]
      have hsub_unsold : candSet s ⊆ unsoldNz s.1 := by
        intro i hi
        have hmem_take : i ∈ (sortedList s.1).take (slotSize s) := List.mem_toFinset.mp hi
        have hmem_sort : i ∈ sortedList s.1 := List.mem_of_mem_take hmem_take
        exact (@Finset.mem_sort (Fin m) (unsoldNz s.1) (decRel s.1) (Classical.decRel _)
          (htrans s.1) (hantisymm s.1) (htotal s.1) i).mp hmem_sort
      have hnz_cand : ∀ i ∈ candSet s, (a s.1).w i ≠ 0 :=
        fun i hi => (Finset.mem_filter.mp (hsub_unsold hi)).2
      have hdisj_cand : ∀ s', s' ≠ s → Disjoint (candSet s) (A.buy s') := by
        intro s' _
        rw [Finset.disjoint_left]
        intro i hi hi'
        have hmem_unsold : i ∈ unsold := (Finset.mem_filter.mp (hsub_unsold hi)).1
        have hmem_purch : i ∈ purchased := Finset.mem_biUnion.mpr ⟨s', Finset.mem_univ s', hi'⟩
        exact (Finset.mem_sdiff.mp hmem_unsold).2 hmem_purch
      exact maximizer_addition_mass_bound ha u A hmax' s hoff (candSet s) hcard_cand hnz_cand hdisj_cand
    · simp only [Finset.sum_empty]
      exact mul_nonneg (by positivity) (sum_allocWeight_pos ha u A).le
  -- Step 6: Union bound yields a good vertex v avoiding all badVerts s
  have hsum_pos := sum_allocWeight_pos ha u A
  have hexists_v : ∃ v : Fin m → Bool, ∀ s : MarginSlot K m, v ∉ badVerts s := by
    by_contra hall
    push Not at hall
    have hcov : Finset.univ ⊆ Finset.univ.biUnion badVerts := by
      intro v _
      obtain ⟨s, hs⟩ := hall v
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hs⟩
    have hle1 : ∑ v : Fin m → Bool, allocWeight u A v ≤
        ∑ v ∈ Finset.univ.biUnion badVerts, allocWeight u A v :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov (fun v _ _ => (allocWeight_pos ha u A v).le)
    have hle2 : ∑ v ∈ Finset.univ.biUnion badVerts, allocWeight u A v ≤
        ∑ s : MarginSlot K m, ∑ v ∈ badVerts s, allocWeight u A v :=
      sum_biUnion_le_of_nonneg Finset.univ badVerts (allocWeight u A)
        (fun v => (allocWeight_pos ha u A v).le)
    have hle3 : ∑ s : MarginSlot K m, ∑ v ∈ badVerts s, allocWeight u A v ≤
        (∑ s : MarginSlot K m, (2 / 5 : ℝ) ^ (u s.1)) * ∑ v : Fin m → Bool, allocWeight u A v := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ => hbad_le s
    nlinarith [hle1, hle2, hle3, hunion, hsum_pos]
  obtain ⟨v, hv⟩ := hexists_v
  refine ⟨v, E, hE_card, ?_⟩
  -- Step 7: Verify the margin bound for every score k and coordinate i ∉ E
  intro k i hiE
  have huk_pos : (0 : ℝ) < (u k : ℝ) := by have := hu k; positivity
  by_cases hw0 : (a k).w i = 0
  · rw [hw0, abs_zero]
    have hav : 0 < |(a k).eval v| := abs_pos.mpr (ha k v)
    positivity
  · have hi_not_purch : i ∉ purchased := fun h => hiE (Finset.mem_union_left _ h)
    have hi_not_top : i ∉ topExcl k := fun h =>
      hiE (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, h⟩))
    have hi_unsold : i ∈ unsoldNz k :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_not_purch⟩, hw0⟩
    have hi_list : i ∈ sortedList k :=
      (@Finset.mem_sort (Fin m) (unsoldNz k) (decRel k) (Classical.decRel _)
        (htrans k) (hantisymm k) (htotal k) i).mpr hi_unsold
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hi_list
    have hlen_eq : (sortedList k).length = (unsoldNz k).card :=
      @Finset.length_sort (Fin m) (unsoldNz k) (decRel k) (Classical.decRel _)
        (htrans k) (hantisymm k) (htotal k)
    have hcap_le_idx : cap k ≤ idx := by
      by_contra hlt
      push Not at hlt
      have hmem_take : i ∈ (sortedList k).take (cap k) := by
        rw [List.mem_iff_getElem]
        refine ⟨idx, by rw [List.length_take]; omega, ?_⟩
        rw [List.getElem_take]
        exact hidx_eq
      exact hi_not_top (List.mem_toFinset.mpr hmem_take)
    have hcap_pos : 1 ≤ cap k := by
      dsimp only [cap]
      split_ifs with h0
      · omega
      · omega
    have hidx_pos : 1 ≤ idx := le_trans hcap_pos hcap_le_idx
    set t_nat : ℕ := Nat.log 2 idx
    have hr_le_idx : 2 ^ t_nat ≤ idx := Nat.pow_log_le_self 2 (by omega)
    have hidx_lt_2r : idx < 2 ^ (t_nat + 1) := Nat.lt_pow_succ_log_self (by norm_num) idx
    have hr_lt_len : 2 ^ t_nat < (unsoldNz k).card := lt_of_le_of_lt hr_le_idx (hlen_eq ▸ hidx_lt)
    have hcard_le_m : (unsoldNz k).card ≤ m :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    have ht_lt : t_nat < Nat.log 2 m + 1 := by
      have hm_pos : 0 < m := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hr_lt_len) hcard_le_m
      have hlog : t_nat ≤ Nat.log 2 m :=
        Nat.le_log_of_pow_le (by norm_num) (le_trans hr_lt_len.le hcard_le_m)
      omega
    let s : MarginSlot K m := (k, ⟨t_nat, ht_lt⟩)
    have hs_size : slotSize s = 2 ^ t_nat := rfl
    have hs_off : A.buy s = ∅ := by
      by_contra hne
      have hne' : (A.buy s).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hcard_s : (A.buy s).card = 2 ^ t_nat :=
        ((A.card_or_empty s).resolve_left hne).1
      have hmax_ge : 2 ^ t_nat ≤ maxBuy k := by
        rw [← hcard_s]
        exact Finset.le_sup (f := fun t : Fin (Nat.log 2 m + 1) => (A.buy (k, t)).card)
          (Finset.mem_univ (⟨t_nat, ht_lt⟩ : Fin (Nat.log 2 m + 1)))
      have hmax_ne : maxBuy k ≠ 0 := by
        have : 0 < 2 ^ t_nat := by positivity
        omega
      have hcap_eq : cap k = 2 * maxBuy k := by dsimp only [cap]; simp [hmax_ne]
      rw [pow_succ'] at hidx_lt_2r
      omega
    have hs_feas : isOffFeas s := ⟨hs_off, hr_lt_len.le⟩
    have hv_good : purchaseBPrime (a k) (u k) (candSet s) / 2 < |(a k).eval v| := by
      have hnot := hv s
      dsimp only [badVerts] at hnot
      simp only [hs_feas, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot
    -- Compare |w_ki| against every element in candSet s (all appear at index < 2^t_nat ≤ idx)
    have hcand_ne : (candSet s).Nonempty := by
      have h0 : 0 < ((sortedList k).take (slotSize s)).length := by
        rw [List.length_take, hlen_eq, hs_size]
        have : 0 < 2 ^ t_nat := by positivity
        omega
      exact ⟨((sortedList k).take (slotSize s))[0]'h0,
        List.mem_toFinset.mpr (List.getElem_mem h0)⟩
    have hpw : (sortedList k).Pairwise (decRel k) :=
      @Finset.pairwise_sort (Fin m) (unsoldNz k) (decRel k) (Classical.decRel _)
        (htrans k) (hantisymm k) (htotal k)
    have hwi_le_all : ∀ x ∈ candSet s, |(a k).w i| ≤ |(a k).w x| := by
      intro x hx
      have hx_take : x ∈ (sortedList k).take (slotSize s) := List.mem_toFinset.mp hx
      obtain ⟨p, hp_lt, hp_eq⟩ := List.mem_iff_getElem.mp hx_take
      rw [List.length_take] at hp_lt
      have hp_lt_r : p < 2 ^ t_nat := lt_of_lt_of_le hp_lt (min_le_left _ _)
      have hp_lt_idx : p < idx := lt_of_lt_of_le hp_lt_r hr_le_idx
      have hp_lt_len : p < (sortedList k).length := lt_trans hp_lt_idx hidx_lt
      have hx_eq : (sortedList k)[p]'hp_lt_len = x := by
        simpa [List.getElem_take] using hp_eq
      have hrel := List.pairwise_iff_getElem.mp hpw p idx hp_lt_len hidx_lt hp_lt_idx
      rw [hx_eq, hidx_eq] at hrel
      rcases hrel with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    have hwi_le_inf : |(a k).w i| ≤ (candSet s).inf' hcand_ne (fun x => |(a k).w x|) :=
      (Finset.le_inf'_iff _ _).mpr hwi_le_all
    have hb'_eq : purchaseBPrime (a k) (u k) (candSet s) =
        (u k : ℝ) * ((candSet s).inf' hcand_ne (fun x => |(a k).w x|)) / 20 := by
      unfold purchaseBPrime; simp only [hcand_ne, ↓reduceDIte]
    rw [hb'_eq] at hv_good
    have hlt_inf : (candSet s).inf' hcand_ne (fun x => |(a k).w x|) <
        40 * |(a k).eval v| / (u k : ℝ) := by
      rw [lt_div_iff₀ huk_pos]
      linarith
    exact lt_of_le_of_lt hwi_le_inf hlt_inf

/-! ### 1D. Two-Sided Restriction Exponential Moments, Margin Restoration & `6 k b²` Identity -/

/-- Exact exponential moment over `k` independent uniform block choices `X : Fin k → Fin b`:
`E_X[2^{∑_j 1_{X_j ∈ H_j}}] = ∏_j (1 + |H_j| / b) ≤ exp((∑_j |H_j|) / b)`. -/
theorem head_hit_exp_moment_le {k b : ℕ} (hb : 0 < b) (H : Fin k → Finset (Fin b)) :
    (∑ X : Fin k → Fin b, (2 : ℝ) ^ (∑ j : Fin k, if X j ∈ H j then (1 : ℕ) else 0)) /
        ((b : ℝ) ^ k) ≤
      Real.exp ((∑ j : Fin k, ((H j).card : ℝ)) / (b : ℝ)) := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hpow_prod : ∀ X : Fin k → Fin b,
      (2 : ℝ) ^ (∑ j : Fin k, if X j ∈ H j then (1 : ℕ) else 0) =
        ∏ j : Fin k, if X j ∈ H j then (2 : ℝ) else 1 := by
    intro X
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [hpow_prod]
  rw [← Fintype.prod_sum (fun j x => if x ∈ H j then (2 : ℝ) else 1)]
  have hsingle : ∀ j : Fin k,
      (∑ x : Fin b, if x ∈ H j then (2 : ℝ) else 1) / (b : ℝ) =
        1 + ((H j).card : ℝ) / (b : ℝ) := by
    intro j
    have hsum : ∑ x : Fin b, (if x ∈ H j then (2 : ℝ) else 1) = (b : ℝ) + ((H j).card : ℝ) := by
      have hrew : ∀ x : Fin b, (if x ∈ H j then (2 : ℝ) else 1) =
          1 + if x ∈ H j then (1 : ℝ) else 0 := fun x => by split_ifs <;> norm_num
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [hsum]
    field_simp [hb_pos.ne']
  have hdiv : (∏ j : Fin k, ∑ x : Fin b, if x ∈ H j then (2 : ℝ) else 1) / (b : ℝ) ^ k =
      ∏ j : Fin k, (1 + ((H j).card : ℝ) / (b : ℝ)) := by
    rw [show (b : ℝ) ^ k = ∏ _j : Fin k, (b : ℝ) by simp, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => hsingle j
  rw [hdiv, Finset.sum_div, Real.exp_sum]
  exact prod_le_prod_of_nonneg _ _ _ (fun j _ => by positivity) (fun j _ => by
    rw [add_comm]; exact Real.add_one_le_exp _)

/-- Head-hit exponential moment bound `E[2^H] ≤ e` when `∑_j |H_j| ≤ b` (`94W §1`). -/
theorem head_hit_exp_moment_le_e {k b : ℕ} (hb : 0 < b) (H : Fin k → Finset (Fin b))
    (hH : ∑ j : Fin k, (H j).card ≤ b) :
    (∑ X : Fin k → Fin b, (2 : ℝ) ^ (∑ j : Fin k, if X j ∈ H j then (1 : ℕ) else 0)) /
        ((b : ℝ) ^ k) ≤ Real.exp 1 := by
  refine (head_hit_exp_moment_le hb H).trans (Real.exp_le_exp.mpr ?_)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_one hb_pos]
  exact_mod_cast hH

/-- Conditional head-hit bound (`94W §1`): conditioning on hitting a specific left coordinate
`(j₀, x₀)` inflates `E[2^H]` by at most a factor of `2`, hence
`E[T · 2^H] ≤ 2 e d / b` where `d = ∑_j |S_j|` is the left support size. -/
theorem touched_head_hit_moment_le {k b : ℕ} (hb : 0 < b)
    (H S : Fin k → Finset (Fin b)) (hH : ∑ j : Fin k, (H j).card ≤ b) :
    (∑ X : Fin k → Fin b,
        ((∑ j : Fin k, if X j ∈ S j then (1 : ℝ) else 0) *
          (2 : ℝ) ^ (∑ j : Fin k, if X j ∈ H j then (1 : ℕ) else 0))) / ((b : ℝ) ^ k) ≤
      2 * Real.exp 1 * ((∑ j : Fin k, ((S j).card : ℝ)) / (b : ℝ)) := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hpow_prod : ∀ X : Fin k → Fin b,
      (2 : ℝ) ^ (∑ j : Fin k, if X j ∈ H j then (1 : ℕ) else 0) =
        ∏ j : Fin k, if X j ∈ H j then (2 : ℝ) else 1 := by
    intro X
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
  simp_rw [hpow_prod, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun j₀ _ => ?_
  have hfact : ∀ X : Fin k → Fin b,
      (if X j₀ ∈ S j₀ then (1 : ℝ) else 0) * (∏ j : Fin k, if X j ∈ H j then (2 : ℝ) else 1) =
        ∏ j : Fin k,
          if j = j₀ then (if X j ∈ S j then (1 : ℝ) else 0) * (if X j ∈ H j then (2 : ℝ) else 1)
          else (if X j ∈ H j then (2 : ℝ) else 1) := by
    intro X
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [↓reduceIte, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  simp_rw [hfact]
  rw [← Fintype.prod_sum (fun j x =>
        if j = j₀ then (if x ∈ S j then (1 : ℝ) else 0) * (if x ∈ H j then (2 : ℝ) else 1)
        else (if x ∈ H j then (2 : ℝ) else 1)),
      show (b : ℝ) ^ k = ∏ _j : Fin k, (b : ℝ) by simp,
      ← Finset.prod_div_distrib,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hj₀_le :
      (∑ x : Fin b, (if x ∈ S j₀ then (1 : ℝ) else 0) * (if x ∈ H j₀ then (2 : ℝ) else 1)) / (b : ℝ) ≤
        2 * ((S j₀).card : ℝ) / (b : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hb_pos.le
    calc
      ∑ x : Fin b, (if x ∈ S j₀ then (1 : ℝ) else 0) * (if x ∈ H j₀ then (2 : ℝ) else 1)
        ≤ ∑ x : Fin b, (if x ∈ S j₀ then (2 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs <;> norm_num
      _ = 2 * ((S j₀).card : ℝ) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
  have hrest_le :
      ∏ j ∈ Finset.univ.erase j₀,
        (∑ x : Fin b,
          if j = j₀ then (if x ∈ S j then (1 : ℝ) else 0) * (if x ∈ H j then (2 : ℝ) else 1)
          else (if x ∈ H j then (2 : ℝ) else 1)) / (b : ℝ) ≤
        Real.exp 1 := by
    have hsimp_rest :
        ∏ j ∈ Finset.univ.erase j₀,
          (∑ x : Fin b,
            if j = j₀ then (if x ∈ S j then (1 : ℝ) else 0) * (if x ∈ H j then (2 : ℝ) else 1)
            else (if x ∈ H j then (2 : ℝ) else 1)) / (b : ℝ) =
          ∏ j ∈ Finset.univ.erase j₀, (1 + ((H j).card : ℝ) / (b : ℝ)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      simp only [hne, ↓reduceIte]
      have hsum : ∑ x : Fin b, (if x ∈ H j then (2 : ℝ) else 1) = (b : ℝ) + ((H j).card : ℝ) := by
        have hrew : ∀ x : Fin b, (if x ∈ H j then (2 : ℝ) else 1) =
            1 + if x ∈ H j then (1 : ℝ) else 0 := fun x => by split_ifs <;> norm_num
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      rw [hsum]; field_simp [hb_pos.ne']
    rw [hsimp_rest]
    calc
      ∏ j ∈ Finset.univ.erase j₀, (1 + ((H j).card : ℝ) / (b : ℝ))
        ≤ ∏ j ∈ Finset.univ.erase j₀, Real.exp (((H j).card : ℝ) / (b : ℝ)) :=
          prod_le_prod_of_nonneg _ _ _ (fun j _ => by positivity) (fun j _ => by
            rw [add_comm]; exact Real.add_one_le_exp _)
      _ = Real.exp (∑ j ∈ Finset.univ.erase j₀, ((H j).card : ℝ) / (b : ℝ)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.sum_div, div_le_one hb_pos]
          have hsub : ∑ j ∈ Finset.univ.erase j₀, (H j).card ≤ ∑ j : Fin k, (H j).card :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset j₀ _)
          exact_mod_cast hsub.trans hH
  simp only [↓reduceIte]
  calc
    ((∑ x : Fin b, (if x ∈ S j₀ then (1 : ℝ) else 0) * (if x ∈ H j₀ then (2 : ℝ) else 1)) / (b : ℝ)) *
        ∏ j ∈ Finset.univ.erase j₀,
          (∑ x : Fin b,
            if j = j₀ then (if x ∈ S j then (1 : ℝ) else 0) * (if x ∈ H j then (2 : ℝ) else 1)
            else (if x ∈ H j then (2 : ℝ) else 1)) / (b : ℝ)
      ≤ (2 * ((S j₀).card : ℝ) / (b : ℝ)) * Real.exp 1 :=
        mul_le_mul hj₀_le hrest_le (Finset.prod_nonneg fun j _ =>
          div_nonneg (Finset.sum_nonneg fun x _ => by split_ifs <;> positivity) hb_pos.le)
          (by positivity)
    _ = 2 * Real.exp 1 * (((S j₀).card : ℝ) / (b : ℝ)) := by ring

/-- Right-block hit exponential moment (`94W §1`):
if each right block `j` has `b_j ≥ b / 2` nonexceptional positions and `d_j` support hits,
then `E_Y[2^Z] ≤ exp(2 d / b)`. -/
theorem right_hit_exp_moment_le {k : ℕ} (b : ℝ) (hb : 0 < b)
    (m_j : Fin k → ℕ) (hm : ∀ j, b / 2 ≤ (m_j j : ℝ))
    (S : ∀ j : Fin k, Finset (Fin (m_j j))) :
    (∑ Y : ∀ j : Fin k, Fin (m_j j),
        (2 : ℝ) ^ (∑ j : Fin k, if Y j ∈ S j then (1 : ℕ) else 0)) /
        (∏ j : Fin k, (m_j j : ℝ)) ≤
      Real.exp (2 * (∑ j : Fin k, ((S j).card : ℝ)) / b) := by
  have hm_pos : ∀ j, (0 : ℝ) < (m_j j : ℝ) := fun j => lt_of_lt_of_le (by positivity) (hm j)
  have hpow_prod : ∀ Y : ∀ j : Fin k, Fin (m_j j),
      (2 : ℝ) ^ (∑ j : Fin k, if Y j ∈ S j then (1 : ℕ) else 0) =
        ∏ j : Fin k, if Y j ∈ S j then (2 : ℝ) else 1 := by
    intro Y
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
  simp_rw [hpow_prod]
  rw [← Fintype.prod_sum (fun j y => if y ∈ S j then (2 : ℝ) else 1), ← Finset.prod_div_distrib]
  have hsingle : ∀ j : Fin k,
      (∑ y : Fin (m_j j), if y ∈ S j then (2 : ℝ) else 1) / (m_j j : ℝ) ≤
        Real.exp (2 * ((S j).card : ℝ) / b) := by
    intro j
    have hsum : ∑ y : Fin (m_j j), (if y ∈ S j then (2 : ℝ) else 1) =
        (m_j j : ℝ) + ((S j).card : ℝ) := by
      have hrew : ∀ y : Fin (m_j j), (if y ∈ S j then (2 : ℝ) else 1) =
          1 + if y ∈ S j then (1 : ℝ) else 0 := fun y => by split_ifs <;> norm_num
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [hsum]
    have hdiv_eq : ((m_j j : ℝ) + ((S j).card : ℝ)) / (m_j j : ℝ) =
        1 + ((S j).card : ℝ) / (m_j j : ℝ) := by field_simp [(hm_pos j).ne']
    rw [hdiv_eq]
    have hfrac : ((S j).card : ℝ) / (m_j j : ℝ) ≤ 2 * ((S j).card : ℝ) / b := by
      rw [div_le_div_iff₀ (hm_pos j) hb]
      nlinarith [hm j]
    rw [add_comm 1 _]
    exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr hfrac)
  calc
    ∏ j : Fin k, (∑ y : Fin (m_j j), if y ∈ S j then (2 : ℝ) else 1) / (m_j j : ℝ)
      ≤ ∏ j : Fin k, Real.exp (2 * ((S j).card : ℝ) / b) :=
        prod_le_prod_of_nonneg _ _ _
          (fun j _ => div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (hm_pos j).le)
          (fun j _ => hsingle j)
    _ = Real.exp (∑ j : Fin k, 2 * ((S j).card : ℝ) / b) := (Real.exp_sum _ _).symm
    _ = Real.exp (2 * (∑ j : Fin k, ((S j).card : ℝ)) / b) := by
        congr 1; rw [← Finset.sum_div, ← Finset.mul_sum]

/-- Margin budget restoration (`94W §1`): if `v` and `v'` agree outside a set `P` of at most
`T + Z` coordinates, each having `|w_i| < 40 * |a(v)| / u`, and `40 * (T + Z) ≤ u` (`u > 0`,
`a(v) ≠ 0`), then `a(v')` has the EXACT SAME SIGN as `a(v)`! -/
theorem margin_restoration_sign_invariant {m u T Z : ℕ} (a : AffineScore m)
    (v v' : Fin m → Bool) (P : Finset (Fin m))
    (hav : a.eval v ≠ 0) (hu : 0 < u) (hbudget : 40 * (T + Z) ≤ u)
    (hP_card : P.card ≤ T + Z) (hagree : ∀ i ∉ P, v' i = v i)
    (hmargin : ∀ i ∈ P, |a.w i| < 40 * |a.eval v| / (u : ℝ)) :
    (0 < a.eval v ↔ 0 < a.eval v') ∧ (a.eval v < 0 ↔ a.eval v' < 0) := by
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu
  have hdiff_lt : |a.eval v' - a.eval v| < |a.eval v| := by
    have hdiff : a.eval v' - a.eval v = ∑ i ∈ P, a.w i * (bitInd (v' i) - bitInd (v i)) := by
      unfold AffineScore.eval
      have h1 : (a.bias + ∑ i : Fin m, a.w i * bitInd (v' i)) -
          (a.bias + ∑ i : Fin m, a.w i * bitInd (v i)) =
          ∑ i : Fin m, a.w i * (bitInd (v' i) - bitInd (v i)) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      symm
      refine Finset.sum_subset (Finset.subset_univ P) fun i _ hi => ?_
      rw [hagree i hi, sub_self, mul_zero]
    rw [hdiff]
    by_cases hP_empty : P = ∅
    · subst hP_empty; simp [abs_pos.mpr hav]
    · have hP_ne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP_empty
      have hterm : ∀ i ∈ P, |a.w i * (bitInd (v' i) - bitInd (v i))| < 40 * |a.eval v| / (u : ℝ) := by
        intro i hi
        rw [abs_mul]
        have hbit : |bitInd (v' i) - bitInd (v i)| ≤ 1 := by
          cases v' i <;> cases v i <;> norm_num [bitInd]
        calc
          |a.w i| * |bitInd (v' i) - bitInd (v i)| ≤ |a.w i| * 1 :=
            mul_le_mul_of_nonneg_left hbit (abs_nonneg _)
          _ = |a.w i| := mul_one _
          _ < 40 * |a.eval v| / (u : ℝ) := hmargin i hi
      calc
        |∑ i ∈ P, a.w i * (bitInd (v' i) - bitInd (v i))|
          ≤ ∑ i ∈ P, |a.w i * (bitInd (v' i) - bitInd (v i))| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _i ∈ P, (40 * |a.eval v| / (u : ℝ)) := Finset.sum_lt_sum_of_nonempty hP_ne hterm
        _ = (P.card : ℝ) * (40 * |a.eval v| / (u : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((T + Z : ℕ) : ℝ) * (40 * |a.eval v| / (u : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hP_card) (by positivity)
        _ = (40 * ((T + Z : ℕ) : ℝ) / (u : ℝ)) * |a.eval v| := by ring
        _ ≤ 1 * |a.eval v| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [div_le_one hu_pos]
            exact_mod_cast hbudget
        _ = |a.eval v| := one_mul _
  rw [abs_lt] at hdiff_lt
  constructor <;> constructor <;> intro h
  · rw [abs_of_pos h] at hdiff_lt; linarith
  · by_contra hle; push Not at hle
    have hlt : a.eval v < 0 := lt_of_le_of_ne hle hav
    rw [abs_of_neg hlt] at hdiff_lt; linarith
  · rw [abs_of_neg h] at hdiff_lt; linarith
  · by_contra hge; push Not at hge
    have hgt : 0 < a.eval v := lt_of_le_of_ne hge hav.symm
    rw [abs_of_pos hgt] at hdiff_lt; linarith

/-- Exact block-parity product identity (`94W §1` fixed-`k` `6 k b²`-wire depth-3 upper bound):
`((par(x) + par(y) - par(x, y)) / 2 : ℝ) = par(x) * par(y)`. -/
theorem block_parity_product_identity (sx sy : ℕ) :
    (((sx % 2 : ℕ) : ℝ) + ((sy % 2 : ℕ) : ℝ) - (((sx + sy) % 2 : ℕ) : ℝ)) / 2 =
      ((sx % 2 : ℕ) : ℝ) * ((sy % 2 : ℕ) : ℝ) := by
  have h1 : sx % 2 = 0 ∨ sx % 2 = 1 := Nat.mod_two_eq_zero_or_one sx
  have h2 : sy % 2 = 0 ∨ sy % 2 = 1 := Nat.mod_two_eq_zero_or_one sy
  have hadd : (sx + sy) % 2 = (sx % 2 + sy % 2) % 2 := Nat.add_mod sx sy 2
  rw [hadd]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

/-- Alternating-sum parity representation via positive count threshold cuts (`94W §1`):
for every `s ≤ m`, `(s % 2 : ℤ) = ∑_{t=1}^m (-1)^{t+1} · 1_{t ≤ s}`. -/
theorem parity_eq_alternating_count_cuts (m s : ℕ) (hs : s ≤ m) :
    ((s % 2 : ℕ) : ℤ) =
      ∑ t ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (t + 1) * (if t ≤ s then 1 else 0) := by
  have hsplit : ∑ t ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (t + 1) * (if t ≤ s then 1 else 0) =
      ∑ t ∈ Finset.Icc 1 s, (-1 : ℤ) ^ (t + 1) := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hs)]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have hts : t ≤ s := (Finset.mem_Icc.mp ht).2
      simp [hts]
    · intro t ht hnot
      have h1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hgt : ¬(t ≤ s) := fun hle => hnot (Finset.mem_Icc.mpr ⟨h1, hle⟩)
      simp [hgt]
  rw [hsplit]
  clear hs hsplit m
  induction s with
  | zero => simp
  | succ s ih =>
    have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : s + 1 ∉ Finset.Icc 1 s := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ← ih]
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · have h1 : (s + 1) % 2 = 1 := by omega
      have heven : Even (s + 1 + 1) := by
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
        exact ⟨q + 1, by omega⟩
      rw [h, h1, heven.neg_one_pow]; norm_num
    · have h1 : (s + 1) % 2 = 0 := by omega
      have hodd : Odd (s + 1 + 1) := by
        refine ⟨s / 2 + 1, by omega⟩
      rw [h, h1, hodd.neg_one_pow]; norm_num

/-- Exact wire accounting for the fixed-`k` depth-3 block-parity IP circuit (`94W §1`):
`b` cuts on each left block (`b²` wires), `b` cuts on each right block (`b²` wires),
and `2 b` cuts on each union (`4 b²` wires) sum to `6 k b²` bottom wires. -/
theorem fixed_k_depth3_wire_count (k b : ℕ) :
    k * (b * b + b * b + (2 * b) * (2 * b)) = 6 * k * b ^ 2 := by
  ring

/-- Odd-level `2 k b²` cut-crossing lemma (`94W §1`): for any base count `c ≤ 2b - 2`,
one of the odd thresholds `1, 3, ..., 2b - 1` lies strictly between `c` and `c + 2`, so every
two-bit face `(x_i, y_j)` induces AND or OR on some odd cut! -/
theorem odd_level_crosses_two_bit_face (b c : ℕ) (hc : c + 2 ≤ 2 * b) :
    ∃ r : ℕ, r < b ∧ (2 * r + 1 = c + 1 ∨ 2 * r + 1 = c + 2) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · refine ⟨c / 2, by omega, Or.inl (by omega)⟩
  · refine ⟨c / 2 + 1, by omega, Or.inr (by omega)⟩

end Part1_MarginAndDepth3

/-! ============================================================================================
## Part II (`94W §2`): Depth-4 `TC⁰₄` `Ω(n^{7/6} / log^{14/3} n)` Tilted-Restriction Engine
============================================================================================ -/

section Part2_Depth4TiltedRestriction

/-! ### 2A. Product-Bias Derivative, Covariance with Hamming Weight, & `≤ 2 p √d` Survival Bound -/

/-- Product Bernoulli measure weight `μ_q(x) = ∏_i (if x_i then q else 1 - q)` on `{0, 1}^d`. -/
def prodWeight {d : ℕ} (q : ℝ) (x : Fin d → Bool) : ℝ :=
  ∏ i : Fin d, if x i then q else 1 - q

/-- Hamming weight `∑_i 1_{x_i = true}` of `x : Fin d → Bool`. -/
def hammingWt {d : ℕ} (x : Fin d → Bool) : ℝ :=
  ∑ i : Fin d, bitInd (x i)

/-- Product-bias expectation `E_q[f] = ∑_x f(x) μ_q(x)`. -/
def expQ {d : ℕ} (f : (Fin d → Bool) → ℝ) (q : ℝ) : ℝ :=
  ∑ x : Fin d → Bool, f x * prodWeight q x

theorem prodWeight_nonneg {d : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : Fin d → Bool) :
    0 ≤ prodWeight q x :=
  Finset.prod_nonneg fun i _ => by cases x i <;> simp <;> linarith

theorem sum_prodWeight {d : ℕ} (q : ℝ) :
    ∑ x : Fin d → Bool, prodWeight q x = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum (fun (_ : Fin d) (b : Bool) => if b then q else 1 - q)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]; simp

theorem expQ_const {d : ℕ} (c q : ℝ) : expQ (d := d) (fun _ => c) q = c := by
  unfold expQ
  rw [← Finset.mul_sum, sum_prodWeight, mul_one]

/-- Expectation of a single coordinate `bitInd (x i)` under `μ_q` equals `q`. -/
theorem expQ_bitInd {d : ℕ} (i : Fin d) (q : ℝ) :
    expQ (fun x : Fin d → Bool => bitInd (x i)) q = q := by
  unfold expQ prodWeight
  have hfact : ∀ x : Fin d → Bool,
      bitInd (x i) * (∏ j : Fin d, if x j then q else 1 - q) =
        ∏ j : Fin d, if j = i then bitInd (x j) * (if x j then q else 1 - q)
          else (if x j then q else 1 - q) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  simp_rw [hfact]
  rw [← Fintype.prod_sum (fun j b =>
        if j = i then bitInd b * (if b then q else 1 - q) else (if b then q else 1 - q)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h1 : ∑ b : Bool, (if i = i then bitInd b * (if b then q else 1 - q)
      else (if b then q else 1 - q)) = q := by
    rw [Fintype.sum_bool]; simp [bitInd]
  have h2 : ∏ j ∈ Finset.univ.erase i, ∑ b : Bool,
      (if j = i then bitInd b * (if b then q else 1 - q) else (if b then q else 1 - q)) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
    rw [Fintype.sum_bool]; simp
  rw [h1, h2, mul_one]

/-- Expectation of Hamming weight under `μ_q` equals `d * q`. -/
theorem expQ_hammingWt {d : ℕ} (q : ℝ) : expQ (d := d) hammingWt q = (d : ℝ) * q := by
  unfold expQ hammingWt
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin d, ∑ x : Fin d → Bool, bitInd (x i) * prodWeight q x = q :=
    fun i => expQ_bitInd i q
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Variance of Hamming weight under `μ_q` equals `d * q * (1 - q)`. -/
theorem varQ_hammingWt {d : ℕ} (q : ℝ) :
    expQ (d := d) (fun x => (hammingWt x - (d : ℝ) * q) ^ 2) q = (d : ℝ) * q * (1 - q) := by
  have hcenter : ∀ x : Fin d → Bool,
      hammingWt x - (d : ℝ) * q = ∑ i : Fin d, (bitInd (x i) - q) := by
    intro x
    unfold hammingWt
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpair : ∀ (i j : Fin d),
      expQ (fun x : Fin d → Bool => (bitInd (x i) - q) * (bitInd (x j) - q)) q =
        if i = j then q * (1 - q) else 0 := by
    intro i j
    unfold expQ prodWeight
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hfact : ∀ x : Fin d → Bool,
          (bitInd (x i) - q) * (bitInd (x i) - q) * (∏ k : Fin d, if x k then q else 1 - q) =
            ∏ k : Fin d, if k = i then (bitInd (x k) - q) ^ 2 * (if x k then q else 1 - q)
              else (if x k then q else 1 - q) := by
        intro x
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, sq, ← mul_assoc]
        congr 1
        refine Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
      simp_rw [hfact]
      rw [← Fintype.prod_sum (fun k b =>
            if k = i then (bitInd b - q) ^ 2 * (if b then q else 1 - q)
            else (if b then q else 1 - q)),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have h1 : ∑ b : Bool, (if i = i then (bitInd b - q) ^ 2 * (if b then q else 1 - q)
          else (if b then q else 1 - q)) = q * (1 - q) := by
        rw [Fintype.sum_bool]; simp [bitInd]; ring
      have h2 : ∏ k ∈ Finset.univ.erase i, ∑ b : Bool,
          (if k = i then (bitInd b - q) ^ 2 * (if b then q else 1 - q)
            else (if b then q else 1 - q)) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        simp only [Finset.ne_of_mem_erase hk, ↓reduceIte]
        rw [Fintype.sum_bool]; simp
      rw [h1, h2, mul_one]
    · simp only [hij, ↓reduceIte]
      have hfact : ∀ x : Fin d → Bool,
          (bitInd (x i) - q) * (bitInd (x j) - q) * (∏ k : Fin d, if x k then q else 1 - q) =
            ∏ k : Fin d,
              if k = i then (bitInd (x k) - q) * (if x k then q else 1 - q)
              else if k = j then (bitInd (x k) - q) * (if x k then q else 1 - q)
              else (if x k then q else 1 - q) := by
        intro x
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ hj_mem, ← Finset.mul_prod_erase _ _ hj_mem]
        simp only [↓reduceIte, Ne.symm hij]
        have hrest :
            ∏ k ∈ (Finset.univ.erase i).erase j, (if x k then q else 1 - q) =
              ∏ k ∈ (Finset.univ.erase i).erase j,
                (if k = i then (bitInd (x k) - q) * (if x k then q else 1 - q)
                 else if k = j then (bitInd (x k) - q) * (if x k then q else 1 - q)
                 else (if x k then q else 1 - q)) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [hki, hkj]
        rw [hrest]; ring
      simp_rw [hfact]
      rw [← Fintype.prod_sum (fun k b =>
        if k = i then (bitInd b - q) * (if b then q else 1 - q)
        else if k = j then (bitInd b - q) * (if b then q else 1 - q)
        else (if b then q else 1 - q))]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Fintype.sum_bool]; simp [bitInd]; ring
  simp_rw [hcenter, sq, Finset.sum_mul, Finset.mul_sum]
  unfold expQ
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    ∑ i : Fin d, ∑ x : Fin d → Bool, ∑ j : Fin d,
        (bitInd (x i) - q) * (bitInd (x j) - q) * prodWeight q x
      = ∑ i : Fin d, ∑ j : Fin d,
          expQ (fun x : Fin d → Bool => (bitInd (x i) - q) * (bitInd (x j) - q)) q := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin d, ∑ j : Fin d, if i = j then q * (1 - q) else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpair i j
    _ = (d : ℝ) * q * (1 - q) := by
        simp [mul_assoc]

/-- Exact derivative of the product measure weight `μ_q(x)` with respect to `q ∈ (0, 1)`:
`d/dq μ_q(x) = ((hammingWt x - d * q) / (q * (1 - q))) * μ_q(x)`. -/
theorem hasDerivAt_prodWeight {d : ℕ} (x : Fin d → Bool) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun t => prodWeight t x)
      (((hammingWt x - (d : ℝ) * q) / (q * (1 - q))) * prodWeight q x) q := by
  have hq0' : q ≠ 0 := hq0.ne'
  have h1q : 1 - q ≠ 0 := by linarith
  have haux : ∀ S : Finset (Fin d),
      HasDerivAt (fun t => ∏ i ∈ S, if x i then t else 1 - t)
        (((∑ i ∈ S, bitInd (x i) - (S.card : ℝ) * q) / (q * (1 - q))) *
          ∏ i ∈ S, if x i then q else 1 - q) q := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa using hasDerivAt_const q (1 : ℝ)
    | @insert i S hi ih =>
      have hfactor : HasDerivAt (fun t => if x i then t else 1 - t)
          (((bitInd (x i) - q) / (q * (1 - q))) * (if x i then q else 1 - q)) q := by
        cases hxi : x i
        · simp only [Bool.false_eq_true, ↓reduceIte, bitInd]
          have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) q := by
            simpa using (hasDerivAt_const q (1 : ℝ)).fun_sub (hasDerivAt_id q)
          convert h1 using 1
          field_simp [hq0', h1q]; ring
        · simp only [↓reduceIte, bitInd]
          have h1 : HasDerivAt (fun t : ℝ => t) 1 q := hasDerivAt_id q
          convert h1 using 1
          field_simp [hq0', h1q]
      have hmul := hfactor.mul ih
      simp_rw [Finset.prod_insert hi]
      convert hmul using 1
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      ring
  simpa [prodWeight, hammingWt] using haux Finset.univ

/-- Exact discrete derivative / covariance-with-Hamming-weight identity (`94W §2`):
`d/dq E_q[f] = Cov_q(f, hammingWt) / (q * (1 - q))` for every `q ∈ (0, 1)`. -/
theorem hasDerivAt_expQ {d : ℕ} (f : (Fin d → Bool) → ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (expQ f)
      (expQ (fun x => (f x - expQ f q) * (hammingWt x - (d : ℝ) * q)) q / (q * (1 - q))) q := by
  have hsum : HasDerivAt (fun t => ∑ x : Fin d → Bool, f x * prodWeight t x)
      (∑ x : Fin d → Bool, f x * (((hammingWt x - (d : ℝ) * q) / (q * (1 - q))) * prodWeight q x)) q := by
    exact HasDerivAt.fun_sum fun x _ => (hasDerivAt_prodWeight x hq0 hq1).const_mul (f x)
  have hzero : expQ (fun x : Fin d → Bool => hammingWt x - (d : ℝ) * q) q = 0 := by
    unfold expQ
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    change expQ hammingWt q - expQ (fun _ => (d : ℝ) * q) q = 0
    rw [expQ_hammingWt, expQ_const, sub_self]
  have hcov : expQ (fun x => (f x - expQ f q) * (hammingWt x - (d : ℝ) * q)) q =
      ∑ x : Fin d → Bool, f x * (hammingWt x - (d : ℝ) * q) * prodWeight q x := by
    have hrew : ∀ x : Fin d → Bool,
        (f x - expQ f q) * (hammingWt x - (d : ℝ) * q) * prodWeight q x =
          f x * (hammingWt x - (d : ℝ) * q) * prodWeight q x -
            expQ f q * ((hammingWt x - (d : ℝ) * q) * prodWeight q x) := fun x => by ring
    change ∑ x : Fin d → Bool, (f x - expQ f q) * (hammingWt x - (d : ℝ) * q) * prodWeight q x = _
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change _ - expQ f q * expQ (fun x : Fin d → Bool => hammingWt x - (d : ℝ) * q) q = _
    rw [hzero, mul_zero, sub_zero]
  have heq_deriv :
      expQ (fun x => (f x - expQ f q) * (hammingWt x - (d : ℝ) * q)) q / (q * (1 - q)) =
        ∑ x : Fin d → Bool, f x * (((hammingWt x - (d : ℝ) * q) / (q * (1 - q))) * prodWeight q x) := by
    rw [hcov, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [heq_deriv]
  exact hsum

/-- Cauchy–Schwarz derivative bound (`94W §2`): for any `{0, 1}`-valued function `f` on `{0, 1}^d`
and any `q ∈ (0, 1)`, `|deriv (expQ f) q| ≤ √d / (2 √(q(1 - q)))`. -/
theorem abs_deriv_expQ_le {d : ℕ} (f : (Fin d → Bool) → ℝ)
    (hf01 : ∀ x, f x = 0 ∨ f x = 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    |deriv (expQ f) q| ≤ Real.sqrt (d : ℝ) / (2 * Real.sqrt (q * (1 - q))) := by
  have hderiv := hasDerivAt_expQ f hq0 hq1
  rw [hderiv.deriv]
  have hq1q : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  rw [abs_div, abs_of_pos hq1q]
  have hμ : ∀ x : Fin d → Bool, 0 ≤ prodWeight q x := fun x => prodWeight_nonneg hq0.le hq1.le x
  have hvar_f : expQ (fun x => (f x - expQ f q) ^ 2) q ≤ 1 / 4 := by
    have hsq : ∀ x, f x ^ 2 = f x := fun x => by rcases hf01 x with h | h <;> simp [h]
    have hrew : expQ (fun x => (f x - expQ f q) ^ 2) q = expQ f q * (1 - expQ f q) := by
      have h1 : ∀ x : Fin d → Bool, (f x - expQ f q) ^ 2 * prodWeight q x =
          f x ^ 2 * prodWeight q x - 2 * expQ f q * (f x * prodWeight q x) +
            expQ f q ^ 2 * prodWeight q x := fun x => by ring
      change ∑ x : Fin d → Bool, (f x - expQ f q) ^ 2 * prodWeight q x = _
      simp_rw [h1, hsq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_prodWeight]
      change expQ f q - 2 * expQ f q * expQ f q + expQ f q ^ 2 * 1 = _
      ring
    rw [hrew]
    nlinarith [sq_nonneg (expQ f q - 1 / 2)]
  have hcs :
      (expQ (fun x => (f x - expQ f q) * (hammingWt x - (d : ℝ) * q)) q) ^ 2 ≤
        expQ (fun x => (f x - expQ f q) ^ 2) q *
          expQ (fun x : Fin d → Bool => (hammingWt x - (d : ℝ) * q) ^ 2) q := by
    unfold expQ
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d → Bool))
      (fun x => (f x - expQ f q) * Real.sqrt (prodWeight q x))
      (fun x => (hammingWt x - (d : ℝ) * q) * Real.sqrt (prodWeight q x))
    have hlhs : ∑ x : Fin d → Bool,
        ((f x - expQ f q) * Real.sqrt (prodWeight q x)) *
          ((hammingWt x - (d : ℝ) * q) * Real.sqrt (prodWeight q x)) =
        ∑ x : Fin d → Bool, (f x - expQ f q) * (hammingWt x - (d : ℝ) * q) * prodWeight q x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsq := Real.mul_self_sqrt (hμ x)
      calc
        ((f x - expQ f q) * Real.sqrt (prodWeight q x)) *
            ((hammingWt x - (d : ℝ) * q) * Real.sqrt (prodWeight q x))
          = (f x - expQ f q) * (hammingWt x - (d : ℝ) * q) *
              (Real.sqrt (prodWeight q x) * Real.sqrt (prodWeight q x)) := by ring
        _ = (f x - expQ f q) * (hammingWt x - (d : ℝ) * q) * prodWeight q x := by rw [hsq]
    have hr1 : ∑ x : Fin d → Bool, ((f x - expQ f q) * Real.sqrt (prodWeight q x)) ^ 2 =
        ∑ x : Fin d → Bool, (f x - expQ f q) ^ 2 * prodWeight q x := by
      refine Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hμ x)]
    have hr2 : ∑ x : Fin d → Bool, ((hammingWt x - (d : ℝ) * q) * Real.sqrt (prodWeight q x)) ^ 2 =
        ∑ x : Fin d → Bool, (hammingWt x - (d : ℝ) * q) ^ 2 * prodWeight q x := by
      refine Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hμ x)]
    rwa [hlhs, hr1, hr2] at h1
  rw [varQ_hammingWt] at hcs
  have hcov_sq :
      (expQ (fun x => (f x - expQ f q) * (hammingWt x - (d : ℝ) * q)) q) ^ 2 ≤
        (Real.sqrt (d : ℝ) / 2 * Real.sqrt (q * (1 - q))) ^ 2 := by
    have hprod_le : expQ (fun x => (f x - expQ f q) ^ 2) q * ((d : ℝ) * q * (1 - q)) ≤
        (1 / 4 : ℝ) * ((d : ℝ) * q * (1 - q)) :=
      mul_le_mul_of_nonneg_right hvar_f (by positivity)
    refine hcs.trans (hprod_le.trans_eq ?_)
    rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hq1q.le]
    ring
  have hcov_abs :
      |expQ (fun x => (f x - expQ f q) * (hammingWt x - (d : ℝ) * q)) q| ≤
        Real.sqrt (d : ℝ) / 2 * Real.sqrt (q * (1 - q)) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (show 0 ≤ Real.sqrt (d : ℝ) / 2 * Real.sqrt (q * (1 - q)) by positivity)]
    exact Real.sqrt_le_sqrt hcov_sq
  calc
    |expQ (fun x => (f x - expQ f q) * (hammingWt x - (d : ℝ) * q)) q| / (q * (1 - q))
      ≤ (Real.sqrt (d : ℝ) / 2 * Real.sqrt (q * (1 - q))) / (q * (1 - q)) :=
        div_le_div_of_nonneg_right hcov_abs hq1q.le
    _ = Real.sqrt (d : ℝ) / (2 * Real.sqrt (q * (1 - q))) := by
        have hs : 0 < Real.sqrt (q * (1 - q)) := Real.sqrt_pos.mpr hq1q
        field_simp [hs.ne', hq1q.ne']
        rw [Real.sq_sqrt hq1q.le]
        ring

/-- Elementary Jordan-inequality upper bound `arcsin p ≤ (π / 2) * p ≤ 2 * p` for `0 ≤ p ≤ 1`. -/
theorem arcsin_le_two_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.arcsin p ≤ 2 * p := by
  have h0 : 0 ≤ Real.arcsin p := Real.arcsin_nonneg.mpr hp0
  have hpi : Real.arcsin p ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two p
  have hjordan := Real.mul_le_sin h0 hpi
  rw [Real.sin_arcsin (by linarith) hp1] at hjordan
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1 : Real.arcsin p ≤ (Real.pi / 2) * p := by
    have hmul := mul_le_mul_of_nonneg_left hjordan (show 0 ≤ Real.pi / 2 by positivity)
    have hsimp : Real.pi / 2 * (2 / Real.pi * Real.arcsin p) = Real.arcsin p := by
      field_simp [hpi_pos.ne']
    linarith
  have hpi4 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  nlinarith

/-- Integrating the Cauchy–Schwarz derivative bound over `q ∈ [(1 - p)/2, (1 + p)/2]` (`94W §2`):
for ANY `{0, 1}`-valued function `f` on `{0, 1}^d` and `0 ≤ p ≤ 1`,
`E_{(1+p)/2}[f] - E_{(1-p)/2}[f] ≤ √d · arcsin p ≤ 2 p √d`. -/
theorem expQ_sub_le_two_mul_p_sqrt_d {d : ℕ} (f : (Fin d → Bool) → ℝ)
    (hf01 : ∀ x, f x = 0 ∨ f x = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expQ f ((1 + p) / 2) - expQ f ((1 - p) / 2) ≤ 2 * p * Real.sqrt (d : ℝ) := by
  let g : ℝ → ℝ := fun q => (Real.sqrt (d : ℝ) / 2) * Real.arcsin (2 * q - 1) - expQ f q
  have hcont_exp : Continuous (expQ f) := by
    unfold expQ prodWeight
    have hsum_cont : ∀ (s : Finset (Fin d → Bool)),
        Continuous (fun q => ∑ x ∈ s, f x * ∏ i : Fin d, if x i then q else 1 - q) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert x s hx ih =>
        have hprod_cont : ∀ (t : Finset (Fin d)),
            Continuous (fun q : ℝ => ∏ i ∈ t, if x i then q else 1 - q) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert i t hi iht =>
            simp_rw [Finset.prod_insert hi]
            refine Continuous.mul ?_ iht
            cases x i
            · exact continuous_const.sub continuous_id
            · exact continuous_id
        have h1 : Continuous (fun q => f x * ∏ i : Fin d, if x i then q else 1 - q) :=
          continuous_const.mul (hprod_cont Finset.univ)
        have hstep : (fun q => ∑ y ∈ insert x s, f y * ∏ i : Fin d, if y i then q else 1 - q) =
            (fun q => f x * (∏ i : Fin d, if x i then q else 1 - q) +
              ∑ y ∈ s, f y * ∏ i : Fin d, if y i then q else 1 - q) := by
          ext q; exact Finset.sum_insert hx
        rw [hstep]
        exact h1.add ih
    exact hsum_cont Finset.univ
  have hcont_g : ContinuousOn g (Set.Icc ((1 - p) / 2) ((1 + p) / 2)) := by
    refine Continuous.continuousOn ?_
    refine Continuous.sub ?_ hcont_exp
    exact continuous_const.mul (Real.continuous_arcsin.comp
      ((continuous_const.mul continuous_id).sub continuous_const))
  have hdiff_g : DifferentiableOn ℝ g (interior (Set.Icc ((1 - p) / 2) ((1 + p) / 2))) := by
    rw [interior_Icc]
    intro q hq
    have hq0 : 0 < q := by linarith [hq.1, hp1]
    have hq1 : q < 1 := by linarith [hq.2, hp1]
    have h2q1 : 2 * q - 1 ≠ -1 := by linarith
    have h2q2 : 2 * q - 1 ≠ 1 := by linarith
    have hd1 : HasDerivAt (fun t => Real.arcsin (2 * t - 1))
        (1 / Real.sqrt (1 - (2 * q - 1) ^ 2) * 2) q := by
      have hin : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 q := by
        simpa using ((hasDerivAt_id q).const_mul 2).sub_const 1
      exact (Real.hasDerivAt_arcsin h2q1 h2q2).comp q hin
    have hd2 := hasDerivAt_expQ f hq0 hq1
    exact ((hd1.const_mul (Real.sqrt (d : ℝ) / 2)).fun_sub hd2).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ q ∈ interior (Set.Icc ((1 - p) / 2) ((1 + p) / 2)), 0 ≤ deriv g q := by
    rw [interior_Icc]
    intro q hq
    have hq0 : 0 < q := by linarith [hq.1, hp1]
    have hq1 : q < 1 := by linarith [hq.2, hp1]
    have hq1q : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
    have h2q1 : 2 * q - 1 ≠ -1 := by linarith
    have h2q2 : 2 * q - 1 ≠ 1 := by linarith
    have hd1 : HasDerivAt (fun t => (Real.sqrt (d : ℝ) / 2) * Real.arcsin (2 * t - 1))
        (Real.sqrt (d : ℝ) / (2 * Real.sqrt (q * (1 - q)))) q := by
      have hin : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 q := by
        simpa using ((hasDerivAt_id q).const_mul 2).sub_const 1
      have hcomp : HasDerivAt (fun t => (Real.sqrt (d : ℝ) / 2) * Real.arcsin (2 * t - 1))
          ((Real.sqrt (d : ℝ) / 2) * (1 / Real.sqrt (1 - (2 * q - 1) ^ 2) * 2)) q :=
        ((Real.hasDerivAt_arcsin h2q1 h2q2).comp q hin).const_mul (Real.sqrt (d : ℝ) / 2)
      have hsq : Real.sqrt (1 - (2 * q - 1) ^ 2) = 2 * Real.sqrt (q * (1 - q)) := by
        rw [show (1 : ℝ) - (2 * q - 1) ^ 2 = 4 * (q * (1 - q)) by ring,
          Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      have hs : Real.sqrt (q * (1 - q)) ≠ 0 := (Real.sqrt_pos.mpr hq1q).ne'
      have heq_d : (Real.sqrt (d : ℝ) / 2) * (1 / Real.sqrt (1 - (2 * q - 1) ^ 2) * 2) =
          Real.sqrt (d : ℝ) / (2 * Real.sqrt (q * (1 - q))) := by
        rw [hsq]; field_simp [hs]
      rwa [heq_d] at hcomp
    have hd2 := hasDerivAt_expQ f hq0 hq1
    have hdg : deriv g q = Real.sqrt (d : ℝ) / (2 * Real.sqrt (q * (1 - q))) - deriv (expQ f) q := by
      rw [(hd1.fun_sub hd2).deriv, hd2.deriv]
    rw [hdg]
    have habs := abs_deriv_expQ_le f hf01 hq0 hq1
    linarith [le_abs_self (deriv (expQ f) q)]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont_g hdiff_g hderiv_nonneg
  have hle : (1 - p) / 2 ≤ (1 + p) / 2 := by linarith
  have hgl := hmono (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
  have hsimp : g ((1 + p) / 2) - g ((1 - p) / 2) =
      Real.sqrt (d : ℝ) * Real.arcsin p - (expQ f ((1 + p) / 2) - expQ f ((1 - p) / 2)) := by
    dsimp only [g]
    rw [show 2 * ((1 + p) / 2) - 1 = p by ring, show 2 * ((1 - p) / 2) - 1 = -p by ring,
      Real.arcsin_neg]
    ring
  have harc : Real.sqrt (d : ℝ) * Real.arcsin p ≤ 2 * p * Real.sqrt (d : ℝ) := by
    have := arcsin_le_two_mul hp0 hp1
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  linarith

/-! ### 2B. Random Restrictions, Monotone/Affine Threshold Survival & Exponential Tilting (`94W §2`) -/

/-- Per-coordinate weight of a random restriction with keep probability `p`. -/
noncomputable def restrCoordWeight (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

/-- Random restriction probability weight on `ρ : Fin d → Option Bool`:
each bit stays live (`none`) with probability `p`, else fixed uniformly to `true`/`false`. -/
noncomputable def restrWeight {d : ℕ} (p : ℝ) (ρ : Fin d → Option Bool) : ℝ :=
  ∏ i : Fin d, restrCoordWeight p (ρ i)

/-- Number of live (unassigned) coordinates of restriction `ρ`. -/
def liveCount {d : ℕ} (ρ : Fin d → Option Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin d => ρ i = none)).card

/-- Apply restriction `ρ` with fill assignment `y : Fin d → Bool` on live coordinates. -/
def applyRestr {d : ℕ} (ρ : Fin d → Option Bool) (y : Fin d → Bool) : Fin d → Bool :=
  fun i => (ρ i).getD (y i)

/-- A Boolean function `f` stays nonconstant under restriction `ρ` iff two completions differ. -/
def IsNonconstantUnder {d : ℕ} (f : (Fin d → Bool) → Bool) (ρ : Fin d → Option Bool) : Prop :=
  ∃ y₁ y₂ : Fin d → Bool, f (applyRestr ρ y₁) ≠ f (applyRestr ρ y₂)

/-- Monotonicity of a Boolean function on `{0, 1}^d` (with `false ≤ true`). -/
def IsMonotoneBool {d : ℕ} (f : (Fin d → Bool) → Bool) : Prop :=
  ∀ x y : Fin d → Bool, (∀ i, x i ≤ y i) → f x ≤ f y

theorem restrWeight_nonneg {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Fin d → Option Bool) : 0 ≤ restrWeight p ρ :=
  Finset.prod_nonneg fun i _ => by cases ρ i <;> simp [restrCoordWeight] <;> linarith

/-- Pushforward of `restrWeight p` under filling all live bits with `true` is `prodWeight ((1+p)/2)`,
and filling all live bits with `false` is `prodWeight ((1-p)/2)`. -/
theorem sum_restrWeight_fill {d : ℕ} (p : ℝ) (b₀ : Bool) (g : (Fin d → Bool) → ℝ) :
    ∑ ρ : Fin d → Option Bool, g (applyRestr ρ (fun _ => b₀)) * restrWeight p ρ =
      expQ g (if b₀ then (1 + p) / 2 else (1 - p) / 2) := by
  have hsingle : ∀ x : Fin d → Bool,
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin d → Option Bool => applyRestr ρ (fun _ => b₀) = x),
        restrWeight p ρ =
      prodWeight (if b₀ then (1 + p) / 2 else (1 - p) / 2) x := by
    intro x
    let compat : Fin d → Finset (Option Bool) := fun i =>
      Finset.univ.filter (fun o : Option Bool => o.getD b₀ = x i)
    have hfilt :
        Finset.univ.filter (fun ρ : Fin d → Option Bool => applyRestr ρ (fun _ => b₀) = x) =
          Fintype.piFinset compat := by
      ext ρ
      simp [Fintype.mem_piFinset, compat, applyRestr, funext_iff]
    rw [hfilt]
    unfold restrWeight prodWeight
    rw [← Finset.prod_univ_sum compat (fun _ o => restrCoordWeight p o)]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hb₀ : b₀ <;> cases hxi : x i
    · have hset : compat i = {none, some false} := by
        ext o; cases o with | none => simp [compat, hb₀, hxi] | some b => cases b <;> simp [compat, hb₀, hxi]
      rw [hset, Finset.sum_pair (by simp)]; simp [restrCoordWeight]; ring
    · have hset : compat i = {some true} := by
        ext o; cases o with | none => simp [compat, hb₀, hxi] | some b => cases b <;> simp [compat, hb₀, hxi]
      rw [hset, Finset.sum_singleton]; simp [restrCoordWeight]
    · have hset : compat i = {some false} := by
        ext o; cases o with | none => simp [compat, hb₀, hxi] | some b => cases b <;> simp [compat, hb₀, hxi]
      rw [hset, Finset.sum_singleton]; simp [restrCoordWeight]; ring
    · have hset : compat i = {none, some true} := by
        ext o; cases o with | none => simp [compat, hb₀, hxi] | some b => cases b <;> simp [compat, hb₀, hxi]
      rw [hset, Finset.sum_pair (by simp)]; simp [restrCoordWeight]; ring
  unfold expQ
  calc
    ∑ ρ : Fin d → Option Bool, g (applyRestr ρ (fun _ => b₀)) * restrWeight p ρ
      = ∑ x : Fin d → Bool,
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin d → Option Bool => applyRestr ρ (fun _ => b₀) = x),
            g (applyRestr ρ (fun _ => b₀)) * restrWeight p ρ :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ = ∑ x : Fin d → Bool,
          g x * ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin d → Option Bool => applyRestr ρ (fun _ => b₀) = x),
            restrWeight p ρ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        rw [(Finset.mem_filter.mp hρ).2]
    _ = ∑ x : Fin d → Bool, g x * prodWeight (if b₀ then (1 + p) / 2 else (1 - p) / 2) x := by
        refine Finset.sum_congr rfl fun x _ => by rw [hsingle x]

/-- Monotone Boolean function survival probability under random restriction `p` (`94W §2`):
`P_p(f stays nonconstant) ≤ 2 p √d`. -/
theorem monotone_survival_prob_le {d : ℕ} (f : (Fin d → Bool) → Bool)
    (hmono : IsMonotoneBool f) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    letI := Classical.decPred (IsNonconstantUnder f)
    ∑ ρ : Fin d → Option Bool, (if IsNonconstantUnder f ρ then (1 : ℝ) else 0) * restrWeight p ρ ≤
      2 * p * Real.sqrt (d : ℝ) := by
  classical
  have hiff : ∀ ρ : Fin d → Option Bool,
      (if IsNonconstantUnder f ρ then (1 : ℝ) else 0) =
        bitInd (f (applyRestr ρ (fun _ => true))) - bitInd (f (applyRestr ρ (fun _ => false))) := by
    intro ρ
    have hle_all : ∀ y : Fin d → Bool,
        f (applyRestr ρ (fun _ => false)) ≤ f (applyRestr ρ y) ∧
          f (applyRestr ρ y) ≤ f (applyRestr ρ (fun _ => true)) := by
      intro y
      constructor
      · refine hmono _ _ fun i => ?_; cases h : ρ i <;> simp [applyRestr, h]
      · refine hmono _ _ fun i => ?_; cases h : ρ i <;> simp [applyRestr, h]
    have hnc : IsNonconstantUnder f ρ ↔
        f (applyRestr ρ (fun _ => false)) = false ∧ f (applyRestr ρ (fun _ => true)) = true := by
      constructor
      · rintro ⟨y₁, y₂, hne⟩
        have h1 := hle_all y₁
        have h2 := hle_all y₂
        cases hf0 : f (applyRestr ρ (fun _ => false)) <;>
          cases hf1 : f (applyRestr ρ (fun _ => true)) <;>
          cases hy1 : f (applyRestr ρ y₁) <;>
          cases hy2 : f (applyRestr ρ y₂) <;>
          simp_all <;>
          exact absurd (by assumption : true ≤ false) (by decide)
      · rintro ⟨h0, h1⟩
        exact ⟨fun _ => false, fun _ => true, by rw [h0, h1]; decide⟩
    have hle01 : f (applyRestr ρ (fun _ => false)) ≤ f (applyRestr ρ (fun _ => true)) :=
      (hle_all (fun _ => true)).1
    cases hf0 : f (applyRestr ρ (fun _ => false)) <;>
      cases hf1 : f (applyRestr ρ (fun _ => true))
    · simp [hnc, hf0, hf1, bitInd]
    · simp [hnc, hf0, hf1, bitInd]
    · rw [hf0, hf1] at hle01; exact absurd hle01 (by decide)
    · simp [hnc, hf0, hf1, bitInd]
  simp_rw [hiff, sub_mul, Finset.sum_sub_distrib]
  rw [sum_restrWeight_fill p true (fun x => bitInd (f x)),
      sum_restrWeight_fill p false (fun x => bitInd (f x))]
  simp only [↓reduceIte, Bool.false_eq_true]
  exact expQ_sub_le_two_mul_p_sqrt_d (fun x => bitInd (f x))
    (fun x => by cases f x <;> simp [bitInd]) hp0 hp1

/-- Real affine threshold gate `T(x) = decide (0 ≤ a.eval x)`. -/
noncomputable def affineThreshold {d : ℕ} (a : AffineScore d) : (Fin d → Bool) → Bool :=
  fun x => @decide (0 ≤ a.eval x) (Classical.dec _)

/-- Arbitrary real affine threshold survival probability (`94W §2`):
by negating negative-weight coordinates, ANY real affine threshold on `d` bits stays
nonconstant under random restriction `p` with probability at most `2 p √d`. -/
theorem affineThreshold_survival_prob_le {d : ℕ} (a : AffineScore d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    letI := Classical.decPred (IsNonconstantUnder (affineThreshold a))
    ∑ ρ : Fin d → Option Bool,
        (if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0) * restrWeight p ρ ≤
      2 * p * Real.sqrt (d : ℝ) := by
  classical
  -- Flip coordinate i iff a.w i < 0
  let sgnFlip : (Fin d → Bool) → (Fin d → Bool) :=
    fun x i => if a.w i < 0 then !x i else x i
  let restrFlip : (Fin d → Option Bool) → (Fin d → Option Bool) :=
    fun ρ i => match ρ i with
      | none => none
      | some b => some (if a.w i < 0 then !b else b)
  let f : (Fin d → Bool) → Bool := fun x => affineThreshold a (sgnFlip x)
  have hf_mono : IsMonotoneBool f := by
    intro x y hxy
    have heval : a.eval (sgnFlip x) ≤ a.eval (sgnFlip y) := by
      unfold AffineScore.eval
      refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) a.bias
      have hle := hxy i
      by_cases hw : a.w i < 0
      · simp only [sgnFlip, hw, ↓reduceIte]
        cases hx : x i <;> cases hy : y i
        · simp [bitInd]
        · simp [bitInd]; linarith
        · rw [hx, hy] at hle; exact absurd hle (by decide)
        · simp [bitInd]
      · simp only [sgnFlip, hw, ↓reduceIte]
        have hw' : 0 ≤ a.w i := not_lt.mp hw
        cases hx : x i <;> cases hy : y i
        · simp [bitInd]
        · simp [bitInd]; exact hw'
        · rw [hx, hy] at hle; exact absurd hle (by decide)
        · simp [bitInd]
    dsimp only [f, affineThreshold]
    by_cases h1 : 0 ≤ a.eval (sgnFlip x)
    · have h2 : 0 ≤ a.eval (sgnFlip y) := le_trans h1 heval
      simp [h1, h2]
    · simp [h1]
  have hrestrFlip_inv : ∀ ρ, restrFlip (restrFlip ρ) = ρ := by
    intro ρ; ext i
    cases h : ρ i with
    | none => simp [restrFlip, h]
    | some b =>
      simp only [restrFlip, h]
      split_ifs <;> simp
  let e : (Fin d → Option Bool) ≃ (Fin d → Option Bool) :=
    ⟨restrFlip, restrFlip, hrestrFlip_inv, hrestrFlip_inv⟩
  have hwt : ∀ ρ, restrWeight p (restrFlip ρ) = restrWeight p ρ := by
    intro ρ; unfold restrWeight
    refine Finset.prod_congr rfl fun i _ => by cases h : ρ i <;> simp [restrFlip, restrCoordWeight, h]
  have hsgn_inv : ∀ y, sgnFlip (sgnFlip y) = y := by
    intro y; ext i; dsimp only [sgnFlip]; split_ifs <;> simp
  have happ : ∀ ρ y, applyRestr (restrFlip ρ) (sgnFlip y) = sgnFlip (applyRestr ρ y) := by
    intro ρ y; ext i
    cases h : ρ i with
    | none => simp [applyRestr, restrFlip, h, sgnFlip]
    | some b => simp [applyRestr, restrFlip, h, sgnFlip]
  have hnc_iff : ∀ ρ, IsNonconstantUnder (affineThreshold a) (restrFlip ρ) ↔
      IsNonconstantUnder f ρ := by
    intro ρ
    constructor
    · rintro ⟨y₁, y₂, hne⟩
      refine ⟨sgnFlip y₁, sgnFlip y₂, ?_⟩
      dsimp only [f]
      rw [← happ ρ (sgnFlip y₁), ← happ ρ (sgnFlip y₂), hsgn_inv, hsgn_inv]
      exact hne
    · rintro ⟨y₁, y₂, hne⟩
      refine ⟨sgnFlip y₁, sgnFlip y₂, ?_⟩
      rw [happ ρ y₁, happ ρ y₂]
      exact hne
  have heq_sum :
      ∑ ρ : Fin d → Option Bool,
          (if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0) * restrWeight p ρ =
        ∑ ρ : Fin d → Option Bool,
          (if IsNonconstantUnder f ρ then (1 : ℝ) else 0) * restrWeight p ρ := by
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    change (if IsNonconstantUnder (affineThreshold a) (restrFlip ρ) then (1 : ℝ) else 0) *
        restrWeight p (restrFlip ρ) = _
    rw [hwt ρ, hnc_iff ρ]
  rw [heq_sum]
  exact monotone_survival_prob_le f hf_mono hp0 hp1

/-- Exact exponential-tilting identity (`94W §2`):
weighting `restrWeight p ρ` by `(1 + z)^{S(ρ)}` produces `(1 + p z)^d * restrWeight p' ρ`
with `p' = p (1 + z) / (1 + p z)`. -/
theorem restrWeight_mul_tilt {d : ℕ} {p z : ℝ} (hp0 : 0 ≤ p) (hz0 : 0 ≤ z)
    (ρ : Fin d → Option Bool) :
    restrWeight p ρ * (1 + z) ^ (liveCount ρ) =
      (1 + p * z) ^ d * restrWeight (p * (1 + z) / (1 + p * z)) ρ := by
  have hden : 0 < 1 + p * z := by nlinarith
  have hpow : (1 + z) ^ liveCount ρ = ∏ i : Fin d, match ρ i with | none => 1 + z | some _ => 1 := by
    unfold liveCount
    have h1 : ∏ i : Fin d, (match ρ i with | none => 1 + z | some _ => (1 : ℝ)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin d => ρ i = none), (1 + z) := by
      rw [← Finset.prod_subset (Finset.filter_subset (fun i : Fin d => ρ i = none) Finset.univ)]
      · refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      · intro i _ hnot
        have hne : ρ i ≠ none := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        cases h : ρ i with
        | none => exact False.elim (hne h)
        | some _ => rfl
    rw [h1, Finset.prod_const]
  rw [hpow]
  unfold restrWeight
  rw [← Finset.prod_mul_distrib,
      show (1 + p * z) ^ d = ∏ _i : Fin d, (1 + p * z) by simp,
      ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases ρ i with
  | none =>
    simp only [restrCoordWeight]
    field_simp [hden.ne']
  | some _ =>
    simp only [restrCoordWeight]
    field_simp [hden.ne']
    ring

/-- **Exponentially Tilted Support Moment Theorem (`94W §2`):**
For any real affine threshold `a` on `d` bits and keep probability `p ∈ [0, 1]`,
`E_p[S · 1_nonconstant] ≤ 4 e (1 + p d) p √d`. -/
theorem tilted_support_moment_le {d : ℕ} (a : AffineScore d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    letI := Classical.decPred (IsNonconstantUnder (affineThreshold a))
    ∑ ρ : Fin d → Option Bool,
        ((liveCount ρ : ℝ) * (if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0)) *
          restrWeight p ρ ≤
      4 * Real.exp 1 * (1 + p * (d : ℝ)) * p * Real.sqrt (d : ℝ) := by
  classical
  set z : ℝ := 1 / (1 + p * (d : ℝ))
  have h1pd : 0 < 1 + p * (d : ℝ) := by positivity
  have hz_pos : 0 < z := by positivity
  have hz_le1 : z ≤ 1 := by
    dsimp only [z]
    rw [div_le_one h1pd]
    linarith [mul_nonneg hp0 (Nat.cast_nonneg d)]
  set p' : ℝ := p * (1 + z) / (1 + p * z)
  have h1pz : 0 < 1 + p * z := by positivity
  have hp'0 : 0 ≤ p' := by positivity
  have hp'1 : p' ≤ 1 := by
    dsimp only [p']
    rw [div_le_one h1pz]
    nlinarith
  have hp'_le_2p : p' ≤ 2 * p := by
    dsimp only [p']
    rw [div_le_iff₀ h1pz]
    nlinarith [mul_nonneg hp0 hz_pos.le]
  have hbern : ∀ n : ℕ, z * (n : ℝ) ≤ (1 + z) ^ n := by
    intro n
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ z by linarith) n
    linarith
  have hexp_mean : (1 + p * z) ^ d ≤ Real.exp 1 := by
    calc
      (1 + p * z) ^ d ≤ (Real.exp (p * z)) ^ d :=
        pow_le_pow_left₀ h1pz.le (by linarith [Real.add_one_le_exp (p * z)]) d
      _ = Real.exp ((d : ℝ) * (p * z)) := (Real.exp_nat_mul (p * z) d).symm
      _ ≤ Real.exp 1 := by
        refine Real.exp_le_exp.mpr ?_
        dsimp only [z]
        rw [show (d : ℝ) * (p * (1 / (1 + p * (d : ℝ)))) = (p * (d : ℝ)) / (1 + p * (d : ℝ)) by ring]
        rw [div_le_one h1pd]; linarith
  have hstep : z * ∑ ρ : Fin d → Option Bool,
        ((liveCount ρ : ℝ) * (if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0)) *
          restrWeight p ρ ≤
      4 * Real.exp 1 * p * Real.sqrt (d : ℝ) := by
    calc
      z * ∑ ρ : Fin d → Option Bool,
          ((liveCount ρ : ℝ) * (if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0)) *
            restrWeight p ρ
        = ∑ ρ : Fin d → Option Bool,
            (z * (liveCount ρ : ℝ)) *
              ((if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0) * restrWeight p ρ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => by ring
      _ ≤ ∑ ρ : Fin d → Option Bool,
            (1 + z) ^ (liveCount ρ) *
              ((if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0) * restrWeight p ρ) := by
          refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_right (hbern (liveCount ρ)) ?_
          have := restrWeight_nonneg hp0 hp1 ρ
          split_ifs <;> positivity
      _ = (1 + p * z) ^ d * ∑ ρ : Fin d → Option Bool,
            (if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0) * restrWeight p' ρ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          have ht := restrWeight_mul_tilt hp0 hz_pos.le ρ
          dsimp only [p']
          calc
            (1 + z) ^ liveCount ρ *
                ((if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0) * restrWeight p ρ)
              = (if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0) *
                  (restrWeight p ρ * (1 + z) ^ liveCount ρ) := by ring
            _ = (if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0) *
                  ((1 + p * z) ^ d * restrWeight (p * (1 + z) / (1 + p * z)) ρ) := by rw [ht]
            _ = (1 + p * z) ^ d *
                  ((if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0) *
                    restrWeight (p * (1 + z) / (1 + p * z)) ρ) := by ring
      _ ≤ Real.exp 1 * (2 * p' * Real.sqrt (d : ℝ)) := by
          refine mul_le_mul hexp_mean (affineThreshold_survival_prob_le a hp'0 hp'1) ?_ (Real.exp_pos 1).le
          exact Finset.sum_nonneg fun ρ _ =>
            mul_nonneg (by split_ifs <;> norm_num) (restrWeight_nonneg hp'0 hp'1 ρ)
      _ ≤ Real.exp 1 * (2 * (2 * p) * Real.sqrt (d : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = 4 * Real.exp 1 * p * Real.sqrt (d : ℝ) := by ring
  have hmul := mul_le_mul_of_nonneg_left hstep h1pd.le
  have hcancel : (1 + p * (d : ℝ)) * z = 1 := by
    dsimp only [z]; field_simp [h1pd.ne']
  calc
    ∑ ρ : Fin d → Option Bool,
        ((liveCount ρ : ℝ) * (if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0)) *
          restrWeight p ρ
      = ((1 + p * (d : ℝ)) * z) * ∑ ρ : Fin d → Option Bool,
          ((liveCount ρ : ℝ) * (if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0)) *
            restrWeight p ρ := by rw [hcancel, one_mul]
    _ = (1 + p * (d : ℝ)) * (z * ∑ ρ : Fin d → Option Bool,
          ((liveCount ρ : ℝ) * (if IsNonconstantUnder (affineThreshold a) ρ then (1 : ℝ) else 0)) *
            restrWeight p ρ) := by ring
    _ ≤ (1 + p * (d : ℝ)) * (4 * Real.exp 1 * p * Real.sqrt (d : ℝ)) := hmul
    _ = 4 * Real.exp 1 * (1 + p * (d : ℝ)) * p * Real.sqrt (d : ℝ) := by ring

/-! ### 2C. Two-Regime Deletion Budget & Exact `n^{7/6} / log^{14/3} n` Exponent Accounting -/

/-- Exact ordered-pair second factorial moment `E_p[S(S - 1)] = p² d(d - 1)` for `S = liveCount ρ`,
yielding the small-gate (`S ≥ 2`) deletion bound `E_p[S · 1_{S ≥ 2}] ≤ p² d²` (`94W §2`). -/
theorem small_gate_deletion_moment_le {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ ρ : Fin d → Option Bool,
        ((if 2 ≤ liveCount ρ then (liveCount ρ : ℝ) else 0) * restrWeight p ρ) ≤
      p ^ 2 * (d : ℝ) ^ 2 := by
  have hpoint : ∀ ρ : Fin d → Option Bool,
      (if 2 ≤ liveCount ρ then (liveCount ρ : ℝ) else 0) ≤
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          (if ρ i = none then (1 : ℝ) else 0) * (if ρ j = none then (1 : ℝ) else 0) := by
    intro ρ
    have hcount :
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          (if ρ i = none then (1 : ℝ) else 0) * (if ρ j = none then (1 : ℝ) else 0) =
        (liveCount ρ : ℝ) * ((liveCount ρ : ℝ) - 1) := by
      have h1 : ∀ i : Fin d,
          ∑ j ∈ Finset.univ.erase i,
            (if ρ i = none then (1 : ℝ) else 0) * (if ρ j = none then (1 : ℝ) else 0) =
          (if ρ i = none then (1 : ℝ) else 0) * ((liveCount ρ : ℝ) - 1) := by
        intro i
        rw [← Finset.mul_sum]
        by_cases hi : ρ i = none
        · simp only [hi, ↓reduceIte, one_mul]
          have hsum_all : ∑ j : Fin d, (if ρ j = none then (1 : ℝ) else 0) = (liveCount ρ : ℝ) := by
            unfold liveCount
            rw [Finset.sum_boole]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum_all
          simp only [hi, ↓reduceIte] at hsum_all
          linarith
        · simp [hi]
      simp_rw [h1, ← Finset.sum_mul]
      have hsum_all : ∑ i : Fin d, (if ρ i = none then (1 : ℝ) else 0) = (liveCount ρ : ℝ) := by
        unfold liveCount; rw [Finset.sum_boole]
      rw [hsum_all]
    rw [hcount]
    split_ifs with h2
    · have h2' : (2 : ℝ) ≤ liveCount ρ := by exact_mod_cast h2
      nlinarith
    · have hlt : liveCount ρ = 0 ∨ liveCount ρ = 1 := by omega
      rcases hlt with h | h <;> simp [h]
  have hpair_prob : ∀ (i j : Fin d), i ≠ j →
      ∑ ρ : Fin d → Option Bool,
        ((if ρ i = none then (1 : ℝ) else 0) * (if ρ j = none then (1 : ℝ) else 0)) *
          restrWeight p ρ = p ^ 2 := by
    intro i j hij
    have hfact : ∀ ρ : Fin d → Option Bool,
        ((if ρ i = none then (1 : ℝ) else 0) * (if ρ j = none then (1 : ℝ) else 0)) *
          restrWeight p ρ =
        ∏ k : Fin d,
          if k = i then (if ρ k = none then p else 0)
          else if k = j then (if ρ k = none then p else 0)
          else restrCoordWeight p (ρ k) := by
      intro ρ
      unfold restrWeight
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ hj_mem, ← Finset.mul_prod_erase _ _ hj_mem]
      simp only [↓reduceIte, Ne.symm hij]
      have hrest :
          ∏ k ∈ (Finset.univ.erase i).erase j, restrCoordWeight p (ρ k) =
            ∏ k ∈ (Finset.univ.erase i).erase j,
              (if k = i then (if ρ k = none then p else 0)
               else if k = j then (if ρ k = none then p else 0)
               else restrCoordWeight p (ρ k)) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [hki, hkj]
      rw [hrest]
      cases ρ i <;> cases ρ j <;> simp [restrCoordWeight]
    simp_rw [hfact]
    rw [← Fintype.prod_sum (fun k o =>
          if k = i then (if o = none then p else 0)
          else if k = j then (if o = none then p else 0)
          else restrCoordWeight p o),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hj_mem]
    have hi_sum : ∑ o : Option Bool, (if i = i then (if o = none then p else 0)
        else if i = j then (if o = none then p else 0)
        else restrCoordWeight p o) = p := by
      simp
    have hj_sum : ∑ o : Option Bool, (if j = i then (if o = none then p else 0)
        else if j = j then (if o = none then p else 0)
        else restrCoordWeight p o) = p := by
      simp [Ne.symm hij]
    have hrest_sum : ∏ k ∈ (Finset.univ.erase i).erase j, ∑ o : Option Bool,
        (if k = i then (if o = none then p else 0)
         else if k = j then (if o = none then p else 0)
         else restrCoordWeight p o) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      simp only [hki, hkj, ↓reduceIte, Fintype.sum_option, Fintype.sum_bool, restrCoordWeight]
      ring
    rw [hi_sum, hj_sum, hrest_sum, mul_one, sq]
  calc
    ∑ ρ : Fin d → Option Bool,
        (if 2 ≤ liveCount ρ then (liveCount ρ : ℝ) else 0) * restrWeight p ρ
      ≤ ∑ ρ : Fin d → Option Bool,
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            (if ρ i = none then (1 : ℝ) else 0) * (if ρ j = none then (1 : ℝ) else 0)) *
            restrWeight p ρ :=
        Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_right (hpoint ρ) (restrWeight_nonneg hp0 hp1 ρ)
    _ = ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          ∑ ρ : Fin d → Option Bool,
            ((if ρ i = none then (1 : ℝ) else 0) * (if ρ j = none then (1 : ℝ) else 0)) *
              restrWeight p ρ := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin d, ∑ _j ∈ Finset.univ.erase i, p ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
          hpair_prob i j (Finset.ne_of_mem_erase hj).symm
    _ ≤ p ^ 2 * (d : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hle : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
        have hdp : (0 : ℝ) ≤ (d : ℝ) * p ^ 2 := mul_nonneg (Nat.cast_nonneg d) (sq_nonneg p)
        nlinarith

/-- Large-gate (`d_g > B A²`) deletion sum bound (`94W §2`):
`∑_{g} C₁ (1 + p d_g) p √d_g ≤ C₁ p A N (1 / (√B A) + p √(2 N))`. -/
theorem large_gate_deletion_sum_le {ι : Type*} (G : Finset ι) (deg : ι → ℝ)
    (C₁ p A B N : ℝ) (hC₁ : 0 ≤ C₁) (hp : 0 ≤ p) (hA : 0 < A) (hB : 0 < B) (_hN : 0 ≤ N)
    (hdeg_lo : ∀ g ∈ G, B * A ^ 2 ≤ deg g)
    (hdeg_hi : ∀ g ∈ G, deg g ≤ 2 * N)
    (hwires : ∑ g ∈ G, deg g ≤ A * N) :
    ∑ g ∈ G, C₁ * (1 + p * deg g) * p * Real.sqrt (deg g) ≤
      C₁ * p * A * N * (1 / (Real.sqrt B * A) + p * Real.sqrt (2 * N)) := by
  have hterm : ∀ g ∈ G,
      C₁ * (1 + p * deg g) * p * Real.sqrt (deg g) ≤
        C₁ * p * (1 / (Real.sqrt B * A) + p * Real.sqrt (2 * N)) * deg g := by
    intro g hg
    have hd_pos : 0 < deg g := lt_of_lt_of_le (by positivity) (hdeg_lo g hg)
    have hsqrt_lo : Real.sqrt B * A ≤ Real.sqrt (deg g) := by
      calc
        Real.sqrt B * A = Real.sqrt B * Real.sqrt (A ^ 2) := by rw [Real.sqrt_sq hA.le]
        _ = Real.sqrt (B * A ^ 2) := (Real.sqrt_mul hB.le _).symm
        _ ≤ Real.sqrt (deg g) := Real.sqrt_le_sqrt (hdeg_lo g hg)
    have hsqrt_hi : Real.sqrt (deg g) ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt (hdeg_hi g hg)
    have hinv : 1 / Real.sqrt (deg g) ≤ 1 / (Real.sqrt B * A) :=
      one_div_le_one_div_of_le (by positivity) hsqrt_lo
    have hsq : Real.sqrt (deg g) * Real.sqrt (deg g) = deg g := Real.mul_self_sqrt hd_pos.le
    have hrew : (1 + p * deg g) * Real.sqrt (deg g) =
        (1 / Real.sqrt (deg g) + p * Real.sqrt (deg g)) * deg g := by
      have hs : Real.sqrt (deg g) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      field_simp [hs]
      nlinarith [hsq]
    have hmid : (1 / Real.sqrt (deg g) + p * Real.sqrt (deg g)) * deg g ≤
        (1 / (Real.sqrt B * A) + p * Real.sqrt (2 * N)) * deg g := by
      refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
      nlinarith
    calc
      C₁ * (1 + p * deg g) * p * Real.sqrt (deg g)
        = C₁ * p * ((1 + p * deg g) * Real.sqrt (deg g)) := by ring
      _ = C₁ * p * ((1 / Real.sqrt (deg g) + p * Real.sqrt (deg g)) * deg g) := by rw [hrew]
      _ ≤ C₁ * p * ((1 / (Real.sqrt B * A) + p * Real.sqrt (2 * N)) * deg g) :=
          mul_le_mul_of_nonneg_left hmid (mul_nonneg hC₁ hp)
      _ = C₁ * p * (1 / (Real.sqrt B * A) + p * Real.sqrt (2 * N)) * deg g := by ring
  calc
    ∑ g ∈ G, C₁ * (1 + p * deg g) * p * Real.sqrt (deg g)
      ≤ ∑ g ∈ G, C₁ * p * (1 / (Real.sqrt B * A) + p * Real.sqrt (2 * N)) * deg g :=
        Finset.sum_le_sum hterm
    _ = C₁ * p * (1 / (Real.sqrt B * A) + p * Real.sqrt (2 * N)) * ∑ g ∈ G, deg g := by
        rw [← Finset.mul_sum]
    _ ≤ C₁ * p * (1 / (Real.sqrt B * A) + p * Real.sqrt (2 * N)) * (A * N) :=
        mul_le_mul_of_nonneg_left hwires (by positivity)
    _ = C₁ * p * A * N * (1 / (Real.sqrt B * A) + p * Real.sqrt (2 * N)) := by ring

/-- Small-gate (`d_g ≤ B A²`) deletion sum bound (`94W §2`):
`∑_{g} p² d_g² ≤ p² B A² · A N`. -/
theorem small_gate_deletion_sum_le {ι : Type*} (G : Finset ι) (deg : ι → ℝ)
    (p A B N : ℝ) (hB : 0 ≤ B) (hdeg_nn : ∀ g ∈ G, 0 ≤ deg g)
    (hdeg_hi : ∀ g ∈ G, deg g ≤ B * A ^ 2)
    (hwires : ∑ g ∈ G, deg g ≤ A * N) :
    ∑ g ∈ G, p ^ 2 * (deg g) ^ 2 ≤ p ^ 2 * (B * A ^ 2) * (A * N) := by
  have hBA : 0 ≤ B * A ^ 2 := mul_nonneg hB (sq_nonneg A)
  calc
    ∑ g ∈ G, p ^ 2 * (deg g) ^ 2
      ≤ ∑ g ∈ G, p ^ 2 * (B * A ^ 2) * deg g := by
        refine Finset.sum_le_sum fun g hg => ?_
        have h1 : (deg g) ^ 2 ≤ (B * A ^ 2) * deg g := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hdeg_hi g hg) (hdeg_nn g hg)
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg p)
        linarith
    _ = p ^ 2 * (B * A ^ 2) * ∑ g ∈ G, deg g := by rw [← Finset.mul_sum]
    _ ≤ p ^ 2 * (B * A ^ 2) * (A * N) :=
        mul_le_mul_of_nonneg_left hwires (mul_nonneg (sq_nonneg p) hBA)

/-- Exact depth-4 layer-2 wire-ratio identity and `n^{7/6} / log^{14/3} n` exponent cancellation
(`94W §2`): with `p = γ / (A √N)`, `b = N / k`, `k = C L^6`, and `A = c₀ N^{1/6} / L^{14/3}`,
1. `p N A² L² / (p b)² = A³ k² L² / (γ √N)`,
2. `A³ k² L² / √N = c₀³ C²` (exact cancellation of BOTH `N` and `L`!),
3. Total wire budget `A * N = c₀ * N^{7/6} / L^{14/3}`. -/
theorem depth4_exponent_accounting {N L A k b p γ C c₀ : ℝ}
    (hN : 0 < N) (hL : 0 < L) (hA_pos : 0 < A) (hk_pos : 0 < k) (hγ : 0 < γ)
    (hp : p = γ / (A * Real.sqrt N)) (hb : b = N / k)
    (hk : k = C * L ^ 6) (hA : A = c₀ * N ^ ((1 : ℝ) / 6) / L ^ ((14 : ℝ) / 3)) :
    (p * N * A ^ 2 * L ^ 2) / (p * b) ^ 2 = A ^ 3 * k ^ 2 * L ^ 2 / (γ * Real.sqrt N) ∧
    A ^ 3 * k ^ 2 * L ^ 2 / Real.sqrt N = c₀ ^ 3 * C ^ 2 ∧
    A * N = c₀ * N ^ ((7 : ℝ) / 6) / L ^ ((14 : ℝ) / 3) := by
  have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hp_pos : 0 < p := by rw [hp]; positivity
  have hb_pos : 0 < b := by rw [hb]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, hb]
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
    field_simp [hN.ne', hA_pos.ne', hk_pos.ne', hγ.ne', hsqrtN.ne']
    nlinarith [hsq]
  · rw [hA, hk, Real.sqrt_eq_rpow]
    have hN3 : (N ^ ((1 : ℝ) / 6)) ^ (3 : ℕ) = N ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (N ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul hN.le]
      congr 1; norm_num
    have hL3 : (L ^ ((14 : ℝ) / 3)) ^ (3 : ℕ) = L ^ (14 : ℕ) := by
      rw [← Real.rpow_natCast (L ^ ((14 : ℝ) / 3)) 3, ← Real.rpow_mul hL.le]
      rw [show ((14 : ℝ) / 3) * (3 : ℕ) = (14 : ℕ) by norm_num, Real.rpow_natCast]
    have hL14_ne : L ^ (14 : ℕ) ≠ 0 := pow_ne_zero 14 hL.ne'
    have hNhalf_ne : N ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
    rw [div_pow, mul_pow, mul_pow, hN3, hL3]
    field_simp [hL14_ne, hNhalf_ne]
  · rw [hA]
    have hN76 : N ^ ((1 : ℝ) / 6) * N = N ^ ((7 : ℝ) / 6) := by
      conv_lhs => rhs; rw [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      congr 1; norm_num
    rw [div_mul_eq_mul_div, mul_assoc, hN76]

end Part2_Depth4TiltedRestriction

/-! ============================================================================================
## Part III (`94W §3`): Geometric Search Budget (`IP_h` `2^{Ω(h^{1/6})}`) & Cauchy Obstruction
============================================================================================ -/

section Part3_GeometricSearchAndCauchy

/-! ### 3A. Rank-One / Strictly-Lower-Triangular Inverse Approximation -/

/-- Rank-one inverse approximation matrix `R(f, z)_{i, j} = (f / z)^{i - j} / f` (`94W §3`). -/
noncomputable def rankOneApprox (b : ℕ) (f z : ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  fun i j => (f / z) ^ ((i.1 : ℤ) - (j.1 : ℤ)) / f

/-- Strictly-lower-triangular polynomial matrix `L(f, z)_{i, j} = f^{i - j - 1} / z^{i - j}`
for `j < i` and `0` otherwise (`94W §3`). -/
noncomputable def strictLowerApprox (b : ℕ) (f z : ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  fun i j => if j.1 < i.1 then f ^ (i.1 - j.1 - 1) / z ^ (i.1 - j.1) else 0

/-- Formal univariate polynomial in `f` whose evaluation reproduces `strictLowerApprox b f z i j`,
with degree strictly less than `b`. -/
noncomputable def strictLowerPoly (b : ℕ) (z : ℝ) (i j : Fin b) : Polynomial ℝ :=
  if j.1 < i.1 then Polynomial.C (z⁻¹ ^ (i.1 - j.1)) * Polynomial.X ^ (i.1 - j.1 - 1) else 0

/-- `rankOneApprox b f z` factors as an outer product `u vᵀ` whenever `f ≠ 0` and `z ≠ 0`. -/
theorem rankOneApprox_eq_vecMulVec (b : ℕ) {f z : ℝ} (hf : f ≠ 0) (hz : z ≠ 0) :
    rankOneApprox b f z =
      Matrix.vecMulVec (fun i : Fin b => (f / z) ^ (i.1 : ℤ) / f)
        (fun j : Fin b => (f / z) ^ (-(j.1 : ℤ))) := by
  ext i j
  simp only [rankOneApprox, Matrix.vecMulVec, Matrix.of_apply]
  have hfz : f / z ≠ 0 := div_ne_zero hf hz
  rw [sub_eq_add_neg, zpow_add₀ hfz, div_mul_eq_mul_div]

/-- `rankOneApprox b f z` has matrix rank at most `1` (`94W §3`). -/
theorem rankOneApprox_rank_le_one (b : ℕ) {f z : ℝ} (hf : f ≠ 0) (hz : z ≠ 0) :
    (rankOneApprox b f z).rank ≤ 1 := by
  rw [rankOneApprox_eq_vecMulVec b hf hz]
  exact Matrix.rank_vecMulVec_le _ _

/-- Every entry polynomial of `strictLowerPoly b z` has degree strictly less than `b` (`b ≥ 1`). -/
theorem strictLowerPoly_natDegree_lt {b : ℕ} (hb : 0 < b) (z : ℝ) (i j : Fin b) :
    (strictLowerPoly b z i j).natDegree < b := by
  unfold strictLowerPoly
  split_ifs with hlt
  · calc
      (Polynomial.C (z⁻¹ ^ (i.1 - j.1)) * Polynomial.X ^ (i.1 - j.1 - 1)).natDegree
        ≤ (Polynomial.C (z⁻¹ ^ (i.1 - j.1))).natDegree +
            (Polynomial.X ^ (i.1 - j.1 - 1) : Polynomial ℝ).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (i.1 - j.1 - 1) := by
          gcongr
          · simp
          · exact Polynomial.natDegree_X_pow_le _
      _ < b := by omega
  · simpa using hb

/-- Evaluating `strictLowerPoly b z i j` at `f` recovers `strictLowerApprox b f z i j`. -/
theorem strictLowerPoly_eval (b : ℕ) (f z : ℝ) (i j : Fin b) :
    (strictLowerPoly b z i j).eval f = strictLowerApprox b f z i j := by
  unfold strictLowerPoly strictLowerApprox
  split_ifs with hlt
  · simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      inv_pow, div_eq_inv_mul]
  · simp

/-- Exact entrywise formula for `R(f, z) - L(f, z)` (`94W §3`):
exact match with `f⁻¹ • I_b` on and below the diagonal, and `(z / f)^{j - i} / f` strictly above. -/
theorem rankOne_sub_strictLower_entry (b : ℕ) {f z : ℝ} (hf : f ≠ 0) (hz : z ≠ 0) (i j : Fin b) :
    (rankOneApprox b f z - strictLowerApprox b f z) i j =
      if i = j then f⁻¹ else if i.1 < j.1 then (z / f) ^ (j.1 - i.1) / f else 0 := by
  simp only [Matrix.sub_apply, rankOneApprox, strictLowerApprox]
  have hfz : f / z ≠ 0 := div_ne_zero hf hz
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    have hnot : ¬(j.1 < i.1) := not_lt.mpr hij.le
    simp only [hne, hnot, hij, ↓reduceIte, sub_zero]
    have hexp : (i.1 : ℤ) - (j.1 : ℤ) = -((j.1 - i.1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, inv_div]
  · have heq : i = j := Fin.ext hij
    subst heq
    simp [sub_self, one_div]
  · have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hji
    have hnot : ¬(i.1 < j.1) := not_lt.mpr hji.le
    simp only [hne, hji, hnot, ↓reduceIte]
    have hexp : (i.1 : ℤ) - (j.1 : ℤ) = ((i.1 - j.1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast, div_pow]
    have hpow : f ^ (i.1 - j.1) = f ^ (i.1 - j.1 - 1) * f := by
      have hpos : 1 ≤ i.1 - j.1 := by omega
      conv_lhs => rw [show i.1 - j.1 = (i.1 - j.1 - 1) + 1 by omega]
      exact pow_succ _ _
    rw [hpow]
    have hz_pow : z ^ (i.1 - j.1) ≠ 0 := pow_ne_zero _ hz
    field_simp [hf, hz_pow]
    ring

/-- Explicit entrywise error bound for `R(f, z) - L(f, z)` approximating `f⁻¹ • I_b` (`94W §3`). -/
theorem rankOne_sub_strictLower_err_eq (b : ℕ) {f z : ℝ} (hf : f ≠ 0) (hz : 0 < z) (i j : Fin b) :
    |(rankOneApprox b f z - strictLowerApprox b f z -
        f⁻¹ • (1 : Matrix (Fin b) (Fin b) ℝ)) i j| =
      if i.1 < j.1 then (z / |f|) ^ (j.1 - i.1) / |f| else 0 := by
  have h1 := rankOne_sub_strictLower_entry b hf hz.ne' i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  change |(rankOneApprox b f z - strictLowerApprox b f z) i j - f⁻¹ * (1 : Matrix (Fin b) (Fin b) ℝ) i j| = _
  rw [h1]
  by_cases heq : i = j
  · subst heq; simp [Matrix.one_apply_eq]
  · simp only [heq, ↓reduceIte, Matrix.one_apply_ne heq, mul_zero, sub_zero]
    split_ifs with hlt
    · rw [abs_div, abs_pow, abs_div, abs_of_pos hz]
    · simp

/-- Convergence `(R(f, z) - L(f, z))_{i, j} → (I_b / f)_{i, j}` as `z → 0⁺` (`94W §3`). -/
theorem rankOne_sub_strictLower_tendsto (b : ℕ) {f : ℝ} (hf : f ≠ 0) (i j : Fin b) :
    Filter.Tendsto (fun z => (rankOneApprox b f z - strictLowerApprox b f z) i j)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((f⁻¹ • (1 : Matrix (Fin b) (Fin b) ℝ)) i j)) := by
  have hev : ∀ᶠ z in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (rankOneApprox b f z - strictLowerApprox b f z) i j =
        if i = j then f⁻¹ else if i.1 < j.1 then (z / f) ^ (j.1 - i.1) / f else 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact rankOne_sub_strictLower_entry b hf (ne_of_gt hz) i j
  refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  by_cases heq : i = j
  · subst heq
    simp [Matrix.one_apply_eq]
  · simp only [heq, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_ne heq, smul_eq_mul, mul_zero]
    split_ifs with hlt
    · have hpos : j.1 - i.1 ≠ 0 := by omega
      have hcont : Continuous (fun z : ℝ => (z / f) ^ (j.1 - i.1) / f) := by
        exact ((continuous_id.div_const f).pow (j.1 - i.1)).div_const f
      have h0 : ((0 : ℝ) / f) ^ (j.1 - i.1) / f = 0 := by
        rw [zero_div, zero_pow hpos, zero_div]
      have ht : Filter.Tendsto (fun z : ℝ => (z / f) ^ (j.1 - i.1) / f)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (((0 : ℝ) / f) ^ (j.1 - i.1) / f)) :=
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at ht
    · exact tendsto_const_nhds

/-- Explicit uniform error choice: for any `f ≠ 0` and `ε > 0`, choosing
`z = min (|f| / 2) (ε * |f|² / 2)` yields `0 < z` and `|(R(f,z) - L(f,z) - f⁻¹ I_b)_{i,j}| < ε`
for every `i, j : Fin b`. -/
theorem rankOne_sub_strictLower_uniform_eps (b : ℕ) {f ε : ℝ} (hf : f ≠ 0) (hε : 0 < ε) :
    let z : ℝ := min (|f| / 2) (ε * |f| ^ 2 / 2)
    0 < z ∧ ∀ i j : Fin b,
      |(rankOneApprox b f z - strictLowerApprox b f z -
          f⁻¹ • (1 : Matrix (Fin b) (Fin b) ℝ)) i j| < ε := by
  intro z
  have hf_pos : 0 < |f| := abs_pos.mpr hf
  have hz_pos : 0 < z := lt_min (by positivity) (by positivity)
  refine ⟨hz_pos, fun i j => ?_⟩
  rw [rankOne_sub_strictLower_err_eq b hf hz_pos i j]
  split_ifs with hlt
  · have hz_le1 : z ≤ |f| / 2 := min_le_left _ _
    have hz_le2 : z ≤ ε * |f| ^ 2 / 2 := min_le_right _ _
    have hratio_le1 : z / |f| ≤ 1 := by
      rw [div_le_one hf_pos]; linarith
    have hpow_le : (z / |f|) ^ (j.1 - i.1) ≤ z / |f| := by
      have hk : 1 ≤ j.1 - i.1 := by omega
      calc
        (z / |f|) ^ (j.1 - i.1) ≤ (z / |f|) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) hratio_le1 hk
        _ = z / |f| := pow_one _
    calc
      (z / |f|) ^ (j.1 - i.1) / |f| ≤ (z / |f|) / |f| :=
        div_le_div_of_nonneg_right hpow_le hf_pos.le
      _ = z / |f| ^ 2 := by ring
      _ ≤ (ε * |f| ^ 2 / 2) / |f| ^ 2 := div_le_div_of_nonneg_right hz_le2 (by positivity)
      _ = ε / 2 := by field_simp [hf_pos.ne']
      _ < ε := by linarith
  · exact hε

/-! ### 3B. Rational Sign Approximant `Q(s') = ∏_{i=0}^K (s' + 2^i)^a` (`94W §3`) -/

/-- Denominator-building polynomial `Q(s) = ∏_{i=0}^K (s + 2^i)^a` (`94W §3`). -/
def signApproxQ (K a : ℕ) (s : ℝ) : ℝ :=
  ∏ i ∈ Finset.range (K + 1), (s + (2 : ℝ) ^ i) ^ a

/-- Odd rational sign approximant `(Q(s) - Q(-s)) / (Q(s) + Q(-s))` (`94W §3`). -/
noncomputable def signApproxRat (K a : ℕ) (s : ℝ) : ℝ :=
  (signApproxQ K a s - signApproxQ K a (-s)) / (signApproxQ K a s + signApproxQ K a (-s))

theorem signApproxQ_pos (K a : ℕ) {s : ℝ} (hs : 0 < s) : 0 < signApproxQ K a s := by
  unfold signApproxQ
  exact Finset.prod_pos fun i _ => pow_pos (by positivity) a

theorem signApproxQ_nonneg_of_even (K : ℕ) {a : ℕ} (ha : Even a) (s : ℝ) :
    0 ≤ signApproxQ K a s := by
  unfold signApproxQ
  exact Finset.prod_nonneg fun i _ => ha.pow_nonneg _

theorem signApproxRat_odd (K a : ℕ) (s : ℝ) :
    signApproxRat K a (-s) = -signApproxRat K a s := by
  unfold signApproxRat
  simp only [neg_neg]
  rw [show signApproxQ K a (-s) + signApproxQ K a s = signApproxQ K a s + signApproxQ K a (-s) by ring,
      show signApproxQ K a (-s) - signApproxQ K a s = -(signApproxQ K a s - signApproxQ K a (-s)) by ring,
      neg_div]

/-- Core scale-matching ratio bound (`94W §3`): for `1 ≤ s ≤ 2^K` and even `a`,
`0 ≤ Q(-s) / Q(s) ≤ 3^{-a}`. -/
theorem signApproxQ_ratio_le (K : ℕ) {a : ℕ} (ha : Even a) {s : ℝ}
    (hs1 : 1 ≤ s) (hsK : s ≤ (2 : ℝ) ^ K) :
    0 ≤ signApproxQ K a (-s) / signApproxQ K a s ∧
      signApproxQ K a (-s) / signApproxQ K a s ≤ (1 / 3 : ℝ) ^ a := by
  have hs_pos : 0 < s := by linarith
  have hQpos : 0 < signApproxQ K a s := signApproxQ_pos K a hs_pos
  have hQneg_nn : 0 ≤ signApproxQ K a (-s) := signApproxQ_nonneg_of_even K ha (-s)
  refine ⟨div_nonneg hQneg_nn hQpos.le, ?_⟩
  -- Pick unique scale i₀ = Nat.log 2 ⌊s⌋₊ satisfying s / 2 ≤ 2^{i₀} ≤ s and i₀ ≤ K
  set n : ℕ := Nat.floor s
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hs1 : ((1 : ℕ) : ℝ) ≤ s)
  have hn_le_s : (n : ℝ) ≤ s := Nat.floor_le hs_pos.le
  have hs_lt_n1 : s < (n : ℝ) + 1 := Nat.lt_floor_add_one s
  have hn_le_2K : n ≤ 2 ^ K := by
    have : (n : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  set i₀ : ℕ := Nat.log 2 n
  have hi₀_le_n : 2 ^ i₀ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt_2i₀ : n < 2 ^ (i₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hi₀_le_K : i₀ ≤ K := by
    have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (le_trans hi₀_le_n hn_le_2K)
    rwa [Nat.log_pow (by norm_num : 1 < 2) K] at hlog
  have hi₀_mem : i₀ ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have h2i₀_le_s : (2 : ℝ) ^ i₀ ≤ s := le_trans (by exact_mod_cast hi₀_le_n) hn_le_s
  have hs_le_2mul : s ≤ 2 * (2 : ℝ) ^ i₀ := by
    have hn1_le : n + 1 ≤ 2 ^ (i₀ + 1) := hn_lt_2i₀
    have hn1_real : (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ i₀ := by
      have : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ (i₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hn1_le
      push_cast at this
      rw [pow_succ'] at this
      exact this
    linarith
  -- Express ratio as product over i ∈ range (K + 1)
  have hrat_eq : signApproxQ K a (-s) / signApproxQ K a s =
      ∏ i ∈ Finset.range (K + 1), ((-s + (2 : ℝ) ^ i) / (s + (2 : ℝ) ^ i)) ^ a := by
    unfold signApproxQ
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => (div_pow _ _ _).symm
  rw [hrat_eq, ← Finset.mul_prod_erase (Finset.range (K + 1)) _ hi₀_mem]
  have hi₀_factor : ((-s + (2 : ℝ) ^ i₀) / (s + (2 : ℝ) ^ i₀)) ^ a ≤ (1 / 3 : ℝ) ^ a := by
    have hden_pos : 0 < s + (2 : ℝ) ^ i₀ := by positivity
    have hneg_sq : ((-s + (2 : ℝ) ^ i₀) / (s + (2 : ℝ) ^ i₀)) ^ a =
        ((s - (2 : ℝ) ^ i₀) / (s + (2 : ℝ) ^ i₀)) ^ a := by
      have h1 : (-s + (2 : ℝ) ^ i₀) / (s + (2 : ℝ) ^ i₀) =
          -((s - (2 : ℝ) ^ i₀) / (s + (2 : ℝ) ^ i₀)) := by ring
      rw [h1, ha.neg_pow]
    rw [hneg_sq]
    have hfrac_nn : 0 ≤ (s - (2 : ℝ) ^ i₀) / (s + (2 : ℝ) ^ i₀) :=
      div_nonneg (by linarith) hden_pos.le
    have hfrac_le : (s - (2 : ℝ) ^ i₀) / (s + (2 : ℝ) ^ i₀) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      linarith
    exact pow_le_pow_left₀ hfrac_nn hfrac_le a
  have hrest_le1 : ∏ i ∈ (Finset.range (K + 1)).erase i₀,
      ((-s + (2 : ℝ) ^ i) / (s + (2 : ℝ) ^ i)) ^ a ≤ 1 := by
    calc
      ∏ i ∈ (Finset.range (K + 1)).erase i₀, ((-s + (2 : ℝ) ^ i) / (s + (2 : ℝ) ^ i)) ^ a
        ≤ ∏ _i ∈ (Finset.range (K + 1)).erase i₀, (1 : ℝ) := by
          refine prod_le_prod_of_nonneg _ _ _ (fun i _ => ha.pow_nonneg _) (fun i _ => ?_)
          have hden_pos : 0 < s + (2 : ℝ) ^ i := by positivity
          have habs_le : |(-s + (2 : ℝ) ^ i) / (s + (2 : ℝ) ^ i)| ≤ 1 := by
            rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos, abs_le]
            constructor <;> linarith [show (0 : ℝ) < (2 : ℝ) ^ i by positivity]
          have hpow_abs : ((-s + (2 : ℝ) ^ i) / (s + (2 : ℝ) ^ i)) ^ a =
              |(-s + (2 : ℝ) ^ i) / (s + (2 : ℝ) ^ i)| ^ a := (ha.pow_abs _).symm
          rw [hpow_abs]
          exact pow_le_one₀ (abs_nonneg _) habs_le
      _ = 1 := Finset.prod_const_one
  calc
    ((-s + (2 : ℝ) ^ i₀) / (s + (2 : ℝ) ^ i₀)) ^ a *
        ∏ i ∈ (Finset.range (K + 1)).erase i₀, ((-s + (2 : ℝ) ^ i) / (s + (2 : ℝ) ^ i)) ^ a
      ≤ (1 / 3 : ℝ) ^ a * 1 :=
        mul_le_mul hi₀_factor hrest_le1
          (Finset.prod_nonneg fun i _ => ha.pow_nonneg _) (by positivity)
    _ = (1 / 3 : ℝ) ^ a := mul_one _

/-- Uniform sign approximation error bound (`94W §3`):
for every `s` with `1 ≤ |s| ≤ 2^K` and even `a`,
`|(Q(s) - Q(-s)) / (Q(s) + Q(-s)) - sgn(s)| ≤ 2 * 3^{-a}`. -/
theorem signApproxRat_error_le (K : ℕ) {a : ℕ} (ha : Even a) {s : ℝ}
    (hs1 : 1 ≤ |s|) (hsK : |s| ≤ (2 : ℝ) ^ K) :
    |signApproxRat K a s - (if 0 < s then (1 : ℝ) else -1)| ≤ 2 * (1 / 3 : ℝ) ^ a := by
  have hpos_case : ∀ t : ℝ, 1 ≤ t → t ≤ (2 : ℝ) ^ K →
      |signApproxRat K a t - 1| ≤ 2 * (1 / 3 : ℝ) ^ a := by
    intro t ht1 htK
    have ht_pos : 0 < t := by linarith
    have hQpos : 0 < signApproxQ K a t := signApproxQ_pos K a ht_pos
    have hQneg_nn : 0 ≤ signApproxQ K a (-t) := signApproxQ_nonneg_of_even K ha (-t)
    obtain ⟨hr0, hr1⟩ := signApproxQ_ratio_le K ha ht1 htK
    set r : ℝ := signApproxQ K a (-t) / signApproxQ K a t
    have hden_pos : 0 < signApproxQ K a t + signApproxQ K a (-t) := by linarith
    have hdiff : signApproxRat K a t - 1 = -(2 * r / (1 + r)) := by
      unfold signApproxRat
      dsimp only [r]
      field_simp [hQpos.ne', hden_pos.ne']
      ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
    calc
      2 * r / (1 + r) ≤ 2 * r / 1 := by
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = 2 * r := div_one _
      _ ≤ 2 * (1 / 3 : ℝ) ^ a := by linarith
  by_cases hs : 0 < s
  · simp only [hs, ↓reduceIte]
    rw [abs_of_pos hs] at hs1 hsK
    exact hpos_case s hs1 hsK
  · simp only [hs, ↓reduceIte]
    have hs_neg : s < 0 := lt_of_le_of_ne (not_lt.mp hs) (fun h0 => by rw [h0, abs_zero] at hs1; linarith)
    have hns1 : 1 ≤ -s := by rwa [abs_of_neg hs_neg] at hs1
    have hnsK : -s ≤ (2 : ℝ) ^ K := by rwa [abs_of_neg hs_neg] at hsK
    have hrew : signApproxRat K a s - (-1) = -(signApproxRat K a (-s) - 1) := by
      rw [signApproxRat_odd]; ring
    rw [hrew, abs_neg]
    exact hpos_case (-s) hns1 hnsK

/-! ### 3C. Geometric Search Series Bounds & Cauchy Rank-Accounting Obstruction (`94W §3`) -/

/-- Finite geometric series upper bound `∑_{j=0}^{q-1} r^j ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
theorem geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (q : ℕ) :
    ∑ j ∈ Finset.range q, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hsum : (∑ j ∈ Finset.range q, r ^ j) * (1 - r) = 1 - r ^ q := by
    have h := geom_sum_mul r q
    linarith
  rw [le_div_iff₀ h1r]
  have hrq : 0 ≤ r ^ q := pow_nonneg hr0 q
  linarith

theorem two_rpow_neg_eighth_lt : (2 : ℝ) ^ (-(1 : ℝ) / 8) < 12 / 13 := by
  have h1 : ((2 : ℝ) ^ (-(1 : ℝ) / 8)) ^ (8 : ℕ) < (12 / 13 : ℝ) ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 8)) 8, ← Real.rpow_mul (by norm_num)]
    rw [show (-(1 : ℝ) / 8) * (8 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  by_contra hge
  push Not at hge
  have hle : (12 / 13 : ℝ) ^ (8 : ℕ) ≤ ((2 : ℝ) ^ (-(1 : ℝ) / 8)) ^ (8 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hge 8
  linarith

theorem two_rpow_neg_quarter_lt : (2 : ℝ) ^ (-(1 : ℝ) / 4) < 6 / 7 := by
  have h1 : ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ (4 : ℕ) < (6 / 7 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]
    rw [show (-(1 : ℝ) / 4) * (4 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  by_contra hge
  push Not at hge
  have hle : (6 / 7 : ℝ) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hge 4
  linarith

theorem two_rpow_neg_half_lt : (2 : ℝ) ^ (-(1 : ℝ) / 2) < 3 / 4 := by
  have h1 : ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ (2 : ℕ) < (3 / 4 : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
    rw [show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  by_contra hge
  push Not at hge
  have hle : (3 / 4 : ℝ) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hge 2
  linarith

/-- Explicit geometric series bound `∑_{j < q} 2^{-j/8} ≤ 13` (`94W §3`). -/
theorem sum_two_rpow_neg_eighth_le (q : ℕ) :
    ∑ j ∈ Finset.range q, (2 : ℝ) ^ (-(j : ℝ) / 8) ≤ 13 := by
  set r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 8)
  have hpow : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℝ) / 8) = r ^ j := by
    intro j
    dsimp only [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 8)) j, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  simp_rw [hpow]
  have hlt : r < 12 / 13 := two_rpow_neg_eighth_lt
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have h1 := geom_sum_le_inv_one_sub hr0 (by linarith) q
  have h2 : 1 / (1 - r) ≤ 13 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact h1.trans h2

/-- Explicit geometric series bound `∑_{j < q} 2^{-j/4} ≤ 7` (`94W §3`). -/
theorem sum_two_rpow_neg_quarter_le (q : ℕ) :
    ∑ j ∈ Finset.range q, (2 : ℝ) ^ (-(j : ℝ) / 4) ≤ 7 := by
  set r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 4)
  have hpow : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℝ) / 4) = r ^ j := by
    intro j
    dsimp only [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 4)) j, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  simp_rw [hpow]
  have hlt : r < 6 / 7 := two_rpow_neg_quarter_lt
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have h1 := geom_sum_le_inv_one_sub hr0 (by linarith) q
  have h2 : 1 / (1 - r) ≤ 7 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact h1.trans h2

/-- Explicit geometric series bound `∑_{j < q} 2^{-j/2} ≤ 4` (`94W §3`). -/
theorem sum_two_rpow_neg_half_le (q : ℕ) :
    ∑ j ∈ Finset.range q, (2 : ℝ) ^ (-(j : ℝ) / 2) ≤ 4 := by
  set r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 2)
  have hpow : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℝ) / 2) = r ^ j := by
    intro j
    dsimp only [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 2)) j, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  simp_rw [hpow]
  have hlt : r < 3 / 4 := two_rpow_neg_half_lt
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have h1 := geom_sum_le_inv_one_sub hr0 (by linarith) q
  have h2 : 1 / (1 - r) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact h1.trans h2

/-- Geometric search total-degree budget (`94W §3`):
summing `b_j * D_j` over scales `j < q` yields `≤ q * t + 7 * (C₁ / w) * (10 g / c₁ + g + 5)`. -/
theorem geometric_search_degree_budget (q : ℕ) (t C₁ g c₁ w : ℝ)
    (b_j D_j : ℕ → ℝ)
    (hC₁ : 0 ≤ C₁) (hg : 0 ≤ g) (hc₁ : 0 < c₁) (hw : 0 < w)
    (hb_nn : ∀ j, 0 ≤ b_j j)
    (hb_t : ∀ j, b_j j ≤ t)
    (hb_scale : ∀ j, b_j j ≤ 2 * C₁ * (2 : ℝ) ^ ((j : ℝ) / 8))
    (hD_bound : ∀ j, D_j j ≤
      (10 * g / (c₁ * (2 : ℝ) ^ (-(j : ℝ) / 8)) + g + 5) /
        (2 * w * (2 : ℝ) ^ ((j : ℝ) / 2)) + 1) :
    ∑ j ∈ Finset.range q, b_j j * D_j j ≤
      (q : ℝ) * t + 7 * (C₁ / w) * (10 * g / c₁ + g + 5) := by
  have hterm : ∀ j : ℕ, b_j j * D_j j ≤
      t + (C₁ / w) * (10 * g / c₁ + g + 5) * (2 : ℝ) ^ (-(j : ℝ) / 4) := by
    intro j
    have h2pos8 : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) / 8) := Real.rpow_pos_of_pos (by norm_num) _
    have h2posn8 : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ) / 8) := Real.rpow_pos_of_pos (by norm_num) _
    have h2pos2 : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hnum_nn : 0 ≤ (10 * g / (c₁ * (2 : ℝ) ^ (-(j : ℝ) / 8)) + g + 5) /
        (2 * w * (2 : ℝ) ^ ((j : ℝ) / 2)) := by positivity
    have h1 : b_j j * D_j j ≤
        b_j j * ((10 * g / (c₁ * (2 : ℝ) ^ (-(j : ℝ) / 8)) + g + 5) /
          (2 * w * (2 : ℝ) ^ ((j : ℝ) / 2))) + b_j j := by
      have h := mul_le_mul_of_nonneg_left (hD_bound j) (hb_nn j)
      linarith
    have h2 : b_j j * ((10 * g / (c₁ * (2 : ℝ) ^ (-(j : ℝ) / 8)) + g + 5) /
          (2 * w * (2 : ℝ) ^ ((j : ℝ) / 2))) ≤
        (2 * C₁ * (2 : ℝ) ^ ((j : ℝ) / 8)) *
          ((10 * g / (c₁ * (2 : ℝ) ^ (-(j : ℝ) / 8)) + g + 5) /
            (2 * w * (2 : ℝ) ^ ((j : ℝ) / 2))) :=
      mul_le_mul_of_nonneg_right (hb_scale j) hnum_nn
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 8) := by
      exact Real.one_le_rpow (by norm_num) (by positivity)
    have hinv8 : ((2 : ℝ) ^ (-(j : ℝ) / 8))⁻¹ = (2 : ℝ) ^ ((j : ℝ) / 8) := by
      rw [← Real.rpow_neg (by norm_num)]
      congr 1; ring
    have hnum_le : 10 * g / (c₁ * (2 : ℝ) ^ (-(j : ℝ) / 8)) + g + 5 ≤
        (10 * g / c₁ + g + 5) * (2 : ℝ) ^ ((j : ℝ) / 8) := by
      have hrew : 10 * g / (c₁ * (2 : ℝ) ^ (-(j : ℝ) / 8)) =
          (10 * g / c₁) * (2 : ℝ) ^ ((j : ℝ) / 8) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv, hinv8]
      rw [hrew]
      nlinarith
    have hcomb : (2 : ℝ) ^ ((j : ℝ) / 8) * (2 : ℝ) ^ ((j : ℝ) / 8) / (2 : ℝ) ^ ((j : ℝ) / 2) =
        (2 : ℝ) ^ (-(j : ℝ) / 4) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have h3 : (2 * C₁ * (2 : ℝ) ^ ((j : ℝ) / 8)) *
          ((10 * g / (c₁ * (2 : ℝ) ^ (-(j : ℝ) / 8)) + g + 5) /
            (2 * w * (2 : ℝ) ^ ((j : ℝ) / 2))) ≤
        (C₁ / w) * (10 * g / c₁ + g + 5) * (2 : ℝ) ^ (-(j : ℝ) / 4) := by
      calc
        (2 * C₁ * (2 : ℝ) ^ ((j : ℝ) / 8)) *
            ((10 * g / (c₁ * (2 : ℝ) ^ (-(j : ℝ) / 8)) + g + 5) /
              (2 * w * (2 : ℝ) ^ ((j : ℝ) / 2)))
          ≤ (2 * C₁ * (2 : ℝ) ^ ((j : ℝ) / 8)) *
              (((10 * g / c₁ + g + 5) * (2 : ℝ) ^ ((j : ℝ) / 8)) /
                (2 * w * (2 : ℝ) ^ ((j : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hnum_le (by positivity)) (by positivity)
        _ = (C₁ / w) * (10 * g / c₁ + g + 5) *
              ((2 : ℝ) ^ ((j : ℝ) / 8) * (2 : ℝ) ^ ((j : ℝ) / 8) / (2 : ℝ) ^ ((j : ℝ) / 2)) := by
            field_simp [hw.ne', h2pos2.ne']
        _ = (C₁ / w) * (10 * g / c₁ + g + 5) * (2 : ℝ) ^ (-(j : ℝ) / 4) := by rw [hcomb]
    linarith [hb_t j]
  calc
    ∑ j ∈ Finset.range q, b_j j * D_j j
      ≤ ∑ j ∈ Finset.range q, (t + (C₁ / w) * (10 * g / c₁ + g + 5) * (2 : ℝ) ^ (-(j : ℝ) / 4)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (q : ℝ) * t + (C₁ / w) * (10 * g / c₁ + g + 5) *
          ∑ j ∈ Finset.range q, (2 : ℝ) ^ (-(j : ℝ) / 4) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
    _ ≤ (q : ℝ) * t + (C₁ / w) * (10 * g / c₁ + g + 5) * 7 := by
        gcongr
        exact sum_two_rpow_neg_quarter_le q
    _ = (q : ℝ) * t + 7 * (C₁ / w) * (10 * g / c₁ + g + 5) := by ring

/-- Exact `L = O(h^{1/6})` threshold accounting (`94W §3`):
when `h ≥ 1` and `0 ≤ L ≤ c * h^{1/6}`, `L * (L² + h^{1/4}) ≤ (c³ + c) * h^{1/2}`. -/
theorem geometric_search_h16_threshold {h L c : ℝ}
    (hh : 1 ≤ h) (hL0 : 0 ≤ L) (hc0 : 0 ≤ c) (hL : L ≤ c * h ^ ((1 : ℝ) / 6)) :
    L * (L ^ 2 + h ^ ((1 : ℝ) / 4)) ≤ (c ^ 3 + c) * h ^ ((1 : ℝ) / 2) := by
  have hh_pos : 0 < h := by linarith
  have hL3 : L ^ 3 ≤ c ^ 3 * h ^ ((1 : ℝ) / 2) := by
    calc
      L ^ 3 ≤ (c * h ^ ((1 : ℝ) / 6)) ^ 3 := pow_le_pow_left₀ hL0 hL 3
      _ = c ^ 3 * (h ^ ((1 : ℝ) / 6)) ^ (3 : ℕ) := mul_pow _ _ 3
      _ = c ^ 3 * h ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast (h ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul hh_pos.le]
          congr 2; norm_num
  have hLh : L * h ^ ((1 : ℝ) / 4) ≤ c * h ^ ((1 : ℝ) / 2) := by
    calc
      L * h ^ ((1 : ℝ) / 4) ≤ (c * h ^ ((1 : ℝ) / 6)) * h ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hh_pos.le _)
      _ = c * h ^ ((5 : ℝ) / 12) := by
          rw [mul_assoc, ← Real.rpow_add hh_pos]
          congr 2; norm_num
      _ ≤ c * h ^ ((1 : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hc0
          exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
  nlinarith

/-- **Cauchy–Schwarz Rank-Accounting Obstruction (`94W §3`):**
For any positive subblock sizes `b_1, ..., b_l > 0` with total relative rank budget
`∑_{i=1}^l 1 / b_i ≤ ρ` (`ρ > 0`), the total polynomial degree satisfies `∑_{i=1}^l b_i ≥ l² / ρ`. -/
theorem cauchy_rank_accounting_obstruction {l : ℕ} (b : Fin l → ℝ) (ρ : ℝ)
    (hb : ∀ i, 0 < b i) (hρ : 0 < ρ) (hbudget : ∑ i : Fin l, (b i)⁻¹ ≤ ρ) :
    (l : ℝ) ^ 2 / ρ ≤ ∑ i : Fin l, b i := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin l))
    (fun i => Real.sqrt (b i)) (fun i => Real.sqrt (b i)⁻¹)
  have hlhs : ∑ i : Fin l, Real.sqrt (b i) * Real.sqrt (b i)⁻¹ = (l : ℝ) := by
    have h1 : ∀ i : Fin l, Real.sqrt (b i) * Real.sqrt (b i)⁻¹ = 1 := by
      intro i
      rw [← Real.sqrt_mul (hb i).le, mul_inv_cancel₀ (hb i).ne', Real.sqrt_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hr1 : ∑ i : Fin l, Real.sqrt (b i) ^ 2 = ∑ i : Fin l, b i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hb i).le
  have hr2 : ∑ i : Fin l, Real.sqrt (b i)⁻¹ ^ 2 = ∑ i : Fin l, (b i)⁻¹ :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (inv_pos.mpr (hb i)).le
  rw [hlhs, hr1, hr2] at hcs
  have hsum_nn : 0 ≤ ∑ i : Fin l, b i := Finset.sum_nonneg fun i _ => (hb i).le
  have hle : (l : ℝ) ^ 2 ≤ (∑ i : Fin l, b i) * ρ :=
    hcs.trans (mul_le_mul_of_nonneg_left hbudget hsum_nn)
  exact (div_le_iff₀ hρ).mpr hle

/-- Equality witness for `cauchy_rank_accounting_obstruction` at uniform subblock size `l / ρ`. -/
theorem cauchy_rank_accounting_equality {l : ℕ} (hl : 0 < l) {ρ : ℝ} (hρ : 0 < ρ) :
    let b : Fin l → ℝ := fun _ => (l : ℝ) / ρ
    (∑ i : Fin l, (b i)⁻¹ = ρ) ∧ (∑ i : Fin l, b i = (l : ℝ) ^ 2 / ρ) := by
  intro b
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  constructor
  · simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_div]
    field_simp [hl_pos.ne']
  · simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end Part3_GeometricSearchAndCauchy

/-! ============================================================================================
## Part IV (`94W §§4–5`): `THR ∘ THR ∘ PARITY` Linear Elimination & Sign-Pattern Bound
============================================================================================ -/

section Part4_ParityElimAndSignPatterns

/-! ### 4A. `𝔽₂` Free-Coordinate Elimination, Left Averaging, Cyclic Shift & `2 n²` Obstruction -/

/-- **`𝔽₂` Free-Coordinate Elimination Theorem (`94W §4`):**
For any `m` linear parity constraints `A : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)`,
there exists a subset `F ⊆ Fin n` of at least `n - m` freely assignable coordinates such that
EVERY assignment `y_F : F → ZMod 2` extends UNIQUELY to a solution `y ∈ LinearMap.ker A`. -/
theorem f2_free_coordinates_of_linear_constraints {n m : ℕ}
    (A : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) :
    ∃ F : Finset (Fin n),
      n - m ≤ F.card ∧
      ∀ yF : F → ZMod 2, ∃! y : Fin n → ZMod 2, y ∈ LinearMap.ker A ∧ ∀ j : F, y j.1 = yF j := by
  classical
  set K := LinearMap.ker A
  -- Step 1: finrank K ≥ n - m by rank-nullity
  have hrank : n - m ≤ Module.finrank (ZMod 2) K := by
    have hrn : Module.finrank (ZMod 2) (LinearMap.range A) + Module.finrank (ZMod 2) K =
        Module.finrank (ZMod 2) (Fin n → ZMod 2) := LinearMap.finrank_range_add_finrank_ker A
    have hdom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
    have hrange : Module.finrank (ZMod 2) (LinearMap.range A) ≤ m := by
      calc
        Module.finrank (ZMod 2) (LinearMap.range A)
          ≤ Module.finrank (ZMod 2) (Fin m → ZMod 2) := Submodule.finrank_le _
        _ = m := by simp
    omega
  -- Step 2: Coordinate evaluation functionals e_j : Dual (ZMod 2) K span Dual (ZMod 2) K
  let e : Fin n → Module.Dual (ZMod 2) K := fun j => (LinearMap.proj j).comp K.subtype
  have hspan_all : Submodule.span (ZMod 2) (Set.range e) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
    let g : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := f.comp L
    have hf_eq : f = ∑ j : Fin n, g (Pi.single j 1) • e j := by
      ext y
      have hdecomp : y.1 = ∑ j : Fin n, y.1 j • Pi.single j (1 : ZMod 2) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      have hLy : L (K.subtype y) = y := by
        have := congrFun (congrArg DFunLike.coe hL) y
        simpa using this
      calc
        f y = f (L (K.subtype y)) := by rw [hLy]
        _ = g y.1 := rfl
        _ = g (∑ j : Fin n, y.1 j • Pi.single j (1 : ZMod 2)) := by conv_lhs => rw [hdecomp]
        _ = ∑ j : Fin n, y.1 j * g (Pi.single j 1) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
        _ = (∑ j : Fin n, g (Pi.single j 1) • e j) y := by
            rw [LinearMap.sum_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [LinearMap.smul_apply, smul_eq_mul, e, LinearMap.comp_apply,
              LinearMap.proj_apply, Submodule.coe_subtype]
            exact mul_comm _ _
    rw [hf_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- Step 3: Pick a maximal linearly independent subset F ⊆ Finset.univ for e
  let IndepSets : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun F : Finset (Fin n) => LinearIndependent (ZMod 2) (fun j : F => e j.1))
  have hempty_mem : (∅ : Finset (Fin n)) ∈ IndepSets := by
    simp only [IndepSets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact linearIndependent_empty_type
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image IndepSets Finset.card ⟨∅, hempty_mem⟩
  have hF_indep : LinearIndependent (ZMod 2) (fun j : F => e j.1) :=
    (Finset.mem_filter.mp hF_mem).2
  have hF_span : Submodule.span (ZMod 2) (Set.range (fun j : F => e j.1)) = ⊤ := by
    rw [eq_top_iff, ← hspan_all, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_contra hnot
    have hi_not_F : i ∉ F := fun hi => hnot (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    -- Show insert i F is linearly independent, contradicting maximality of F.card
    set Fi : Finset (Fin n) := insert i F
    have hins_indep : LinearIndependent (ZMod 2) (fun j : Fi => e j.1) := by
      rw [linearIndependent_iff']
      intro s c hsum j hj
      let i_elt : Fi := ⟨i, Finset.mem_insert_self i F⟩
      by_cases hi_s : i_elt ∈ s
      · have hci_zero : c i_elt = 0 := by
          by_contra hne
          have h1 : e i = ∑ x ∈ s.erase i_elt,
              (-((c i_elt)⁻¹ * c x)) • e x.1 := by
            have hadd := Finset.add_sum_erase s (fun x : Fi => c x • e x.1) hi_s
            rw [← hadd] at hsum
            have hmove : c i_elt • e i =
                -(∑ x ∈ s.erase i_elt, c x • e x.1) :=
              eq_neg_of_add_eq_zero_left hsum
            have hmul := congrArg ((c i_elt)⁻¹ • ·) hmove
            rw [inv_smul_smul₀ hne, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at hmul
            refine hmul.trans (Finset.sum_congr rfl fun x _ => ?_)
            rw [smul_smul, ← neg_smul]
          have hmem_span : e i ∈ Submodule.span (ZMod 2) (Set.range (fun j : F => e j.1)) := by
            rw [h1]
            refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ ?_
            have hx_ne : x.1 ≠ i := fun h =>
              (Finset.ne_of_mem_erase hx) (Subtype.ext h)
            have hx_F : x.1 ∈ F := (Finset.mem_insert.mp x.2).resolve_left hx_ne
            exact Submodule.subset_span ⟨⟨x.1, hx_F⟩, rfl⟩
          exact hnot hmem_span
        by_cases hj_i : j = i_elt
        · subst hj_i; exact hci_zero
        · -- Project remaining sum onto F
          have hrest_zero : ∑ x ∈ s.erase i_elt, c x • e x.1 = 0 := by
            rw [← Finset.add_sum_erase s (fun x => c x • e x.1) hi_s, hci_zero, zero_smul, zero_add] at hsum
            exact hsum
          let sF : Finset F := (s.erase i_elt).attach.image
            (fun x => ⟨x.1.1, (Finset.mem_insert.mp x.1.2).resolve_left
              (fun h => (Finset.ne_of_mem_erase x.2) (Subtype.ext h))⟩)
          let cF : F → ZMod 2 := fun y => c ⟨y.1, Finset.mem_insert_of_mem y.2⟩
          have hsumF : ∑ y ∈ sF, cF y • e y.1 = 0 := by
            rw [← hrest_zero]
            have hbi : ∑ y ∈ sF, cF y • e y.1 =
                ∑ x ∈ (s.erase i_elt).attach, c x.1 • e x.1.1 := by
              dsimp only [sF]
              rw [Finset.sum_image]
              intro x₁ _ x₂ _ h
              have hv : x₁.1.1 = x₂.1.1 := congrArg (fun z : F => z.1) h
              exact Subtype.ext (Subtype.ext hv)
            rw [hbi]
            exact Finset.sum_attach (s.erase i_elt) (fun x => c x • e x.1)
          have hj_F : j.1 ∈ F := (Finset.mem_insert.mp j.2).resolve_left (fun h => hj_i (Subtype.ext h))
          have hj_mem : (⟨j.1, hj_F⟩ : F) ∈ sF := by
            dsimp only [sF]
            rw [Finset.mem_image]
            exact ⟨⟨j, Finset.mem_erase.mpr ⟨hj_i, hj⟩⟩, Finset.mem_attach _ _, rfl⟩
          exact (linearIndependent_iff'.mp hF_indep sF cF hsumF ⟨j.1, hj_F⟩ hj_mem)
      · -- i not in s at all: direct restriction to F
        let sF : Finset F := s.attach.image
          (fun x => ⟨x.1.1, (Finset.mem_insert.mp x.1.2).resolve_left
            (fun h => hi_s (by
              have heq : i_elt = x.1 := Subtype.ext h.symm
              exact heq ▸ x.2))⟩)
        let cF : F → ZMod 2 := fun y => c ⟨y.1, Finset.mem_insert_of_mem y.2⟩
        have hsumF : ∑ y ∈ sF, cF y • e y.1 = 0 := by
          rw [← hsum]
          dsimp only [sF]
          rw [Finset.sum_image]
          · exact Finset.sum_attach s (fun x => c x • e x.1)
          · intro x₁ _ x₂ _ h
            have hv : x₁.1.1 = x₂.1.1 := congrArg (fun z : F => z.1) h
            exact Subtype.ext (Subtype.ext hv)
        have hj_F : j.1 ∈ F := (Finset.mem_insert.mp j.2).resolve_left
          (fun h => hi_s (by
            have heq : i_elt = j := Subtype.ext h.symm
            exact heq ▸ hj))
        have hj_mem : (⟨j.1, hj_F⟩ : F) ∈ sF := by
          dsimp only [sF]
          rw [Finset.mem_image]
          exact ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
        exact (linearIndependent_iff'.mp hF_indep sF cF hsumF ⟨j.1, hj_F⟩ hj_mem)
    have hins_mem : Fi ∈ IndepSets := by
      simp only [IndepSets, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hins_indep
    have hcard_le := hF_max Fi hins_mem
    rw [Finset.card_insert_of_notMem hi_not_F] at hcard_le
    omega
  -- Step 4: Basis of Dual K indexed by F gives F.card = finrank K ≥ n - m and bijection K ≃ (F → ZMod 2)
  let B : Module.Basis F (ZMod 2) (Module.Dual (ZMod 2) K) :=
    Module.Basis.mk hF_indep (le_of_eq hF_span.symm)
  have hF_card : F.card = Module.finrank (ZMod 2) K := by
    let bK : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K :=
      Module.finBasis (ZMod 2) K
    have h1 : Fintype.card F = Module.finrank (ZMod 2) (Module.Dual (ZMod 2) K) :=
      (Module.finrank_eq_card_basis B).symm
    have h2 : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) K) = Module.finrank (ZMod 2) K := by
      rw [Module.finrank_eq_card_basis bK.dualBasis, Fintype.card_fin]
    rw [Fintype.card_coe] at h1
    exact h1.trans h2
  let π : K →ₗ[ZMod 2] (F → ZMod 2) :=
    { toFun := fun y j => y.1 j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    apply Subtype.ext
    ext i
    have hi_span : e i ∈ Submodule.span (ZMod 2) (Set.range (fun j : F => e j.1)) := by
      rw [hF_span]; trivial
    have hvan : ∀ f ∈ Submodule.span (ZMod 2) (Set.range (fun j : F => e j.1)), f y = 0 := by
      intro f hf
      refine Submodule.span_induction (p := fun f _ => f y = 0) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨j, rfl⟩
        exact congrFun hy j
      · rfl
      · intro f₁ f₂ _ _ h₁ h₂; show f₁ y + f₂ y = 0; rw [h₁, h₂, add_zero]
      · intro r f₁ _ h₁; show r * f₁ y = 0; rw [h₁, mul_zero]
    exact hvan (e i) hi_span
  have hπ_bij : Function.Bijective π := by
    refine ⟨hπ_inj, ?_⟩
    have hdim_eq : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (F → ZMod 2) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hF_card]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hπ_inj
  refine ⟨F, hF_card ▸ hrank, fun yF => ?_⟩
  obtain ⟨y, hy⟩ := hπ_bij.2 yF
  refine ⟨y.1, ⟨y.2, fun j => congrFun hy j⟩, ?_⟩
  rintro y' ⟨hy'ker, hy'eq⟩
  have hsub : (⟨y', hy'ker⟩ : K) = y := hπ_bij.1 (by ext j; exact (hy'eq j).trans (congrFun hy j).symm)
  exact congrArg Subtype.val hsub

/-- Quarter-constraint corollary (`94W §4`): at most `n / 4` parity constraints leave at least
`3 n / 4` free coordinates (`4 * F.card ≥ 3 * n`). -/
theorem f2_three_quarters_free {n m : ℕ}
    (A : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (hm : 4 * m ≤ n) :
    ∃ F : Finset (Fin n),
      3 * n ≤ 4 * F.card ∧
      ∀ yF : F → ZMod 2, ∃! y : Fin n → ZMod 2, y ∈ LinearMap.ker A ∧ ∀ j : F, y j.1 = yF j := by
  obtain ⟨F, hcard, huniq⟩ := f2_free_coordinates_of_linear_constraints A
  exact ⟨F, by omega, huniq⟩

/-- Left-position wire averaging (`94W §4`): for any degree function `deg : Fin n → ℕ` and
`k ≤ n`, there exists a `k`-subset `L ⊆ Fin n` meeting at most `k * W / n` wires
(`n * ∑_{i ∈ L} deg i ≤ k * ∑_i deg i`). -/
theorem left_positions_averaging {n k : ℕ} (hk : k ≤ n) (deg : Fin n → ℕ) :
    ∃ L : Finset (Fin n), L.card = k ∧ n * (∑ i ∈ L, deg i) ≤ k * (∑ i : Fin n, deg i) := by
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨∅, by simp, by simp⟩
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hn_pos : 0 < n := lt_of_lt_of_le hk_pos hk
    set S := (Finset.univ : Finset (Fin n)).powersetCard k
    have hS_card : S.card = Nat.choose n k := by
      simp [S, Finset.card_powersetCard]
    have hS_ne : S.Nonempty := by
      rw [← Finset.card_pos, hS_card]
      exact Nat.choose_pos hk
    have hdouble : ∑ L ∈ S, ∑ i ∈ L, deg i = Nat.choose (n - 1) (k - 1) * ∑ i : Fin n, deg i := by
      have h1 : ∑ L ∈ S, ∑ i ∈ L, deg i =
          ∑ L ∈ S, ∑ i : Fin n, if i ∈ L then deg i else 0 := by
        refine Finset.sum_congr rfl fun L _ => by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      congr 1
      -- Count k-subsets of Fin n containing i: bijection with (k-1)-subsets of Finset.univ.erase i
      let e : {L : Finset (Fin n) // L ∈ S.filter (fun L => i ∈ L)} ≃
          {M : Finset (Fin n) // M ∈ (Finset.univ.erase i).powersetCard (k - 1)} :=
        { toFun := fun L => ⟨L.1.erase i, by
            have hL := Finset.mem_filter.mp L.2
            have hcard := (Finset.mem_powersetCard.mp hL.1).2
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.erase_subset_erase i (Finset.subset_univ _), ?_⟩
            rw [Finset.card_erase_of_mem hL.2, hcard]⟩
          invFun := fun M => ⟨insert i M.1, by
            have hM := Finset.mem_powersetCard.mp M.2
            have hi_not : i ∉ M.1 := fun hi => (Finset.mem_erase.mp (hM.1 hi)).1 rfl
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hi_not, hM.2]; omega⟩,
              Finset.mem_insert_self i M.1⟩⟩
          left_inv := fun L =>
            Subtype.ext (Finset.insert_erase (Finset.mem_filter.mp L.2).2)
          right_inv := fun M => by
            have hM := Finset.mem_powersetCard.mp M.2
            have hi_not : i ∉ M.1 := fun hi => (Finset.mem_erase.mp (hM.1 hi)).1 rfl
            exact Subtype.ext (Finset.erase_insert hi_not) }
      have hcard_eq : (S.filter (fun L => i ∈ L)).card =
          ((Finset.univ.erase i).powersetCard (k - 1)).card := by
        rw [← Fintype.card_coe, ← Fintype.card_coe]
        exact Fintype.card_congr e
      rw [hcard_eq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    obtain ⟨L, hL_mem, hL_min⟩ := Finset.exists_min_image S (fun L => ∑ i ∈ L, deg i) hS_ne
    have hL_card : L.card = k := (Finset.mem_powersetCard.mp hL_mem).2
    have hsum_ge : S.card * ∑ i ∈ L, deg i ≤ ∑ L' ∈ S, ∑ i ∈ L', deg i := by
      calc
        S.card * ∑ i ∈ L, deg i = ∑ _L' ∈ S, ∑ i ∈ L, deg i := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ L' ∈ S, ∑ i ∈ L', deg i := Finset.sum_le_sum hL_min
    rw [hS_card, hdouble] at hsum_ge
    -- Multiply by n and use k * C(n, k) = n * C(n - 1, k - 1)
    have hbinom : k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hk1 : k - 1 + 1 = k := by omega
      rw [hn1, hk1] at h
      linarith
    have hpos_ch : 0 < Nat.choose n k := Nat.choose_pos hk
    have hmul : Nat.choose n k * (n * ∑ i ∈ L, deg i) ≤
        Nat.choose n k * (k * ∑ i : Fin n, deg i) := by
      calc
        Nat.choose n k * (n * ∑ i ∈ L, deg i)
          = n * (Nat.choose n k * ∑ i ∈ L, deg i) := by ring
        _ ≤ n * (Nat.choose (n - 1) (k - 1) * ∑ i : Fin n, deg i) := Nat.mul_le_mul_left n hsum_ge
        _ = (n * Nat.choose (n - 1) (k - 1)) * ∑ i : Fin n, deg i := by ring
        _ = (k * Nat.choose n k) * ∑ i : Fin n, deg i := by rw [← hbinom]
        _ = Nat.choose n k * (k * ∑ i : Fin n, deg i) := by ring
    exact ⟨L, hL_card, Nat.le_of_mul_le_mul_left hmul hpos_ch⟩

/-- Cyclic-shift double counting (`94W §4`): for any `L, F ⊆ Fin n` (`n ≥ 1`), there exists a
cyclic shift `s : Fin n` pairing at least `|L| * |F| / n` elements of `L` into `F`. -/
theorem cyclic_shift_pairing_exists {n : ℕ} [NeZero n] (L F : Finset (Fin n)) :
    ∃ s : Fin n, L.card * F.card ≤ n * (L.filter (fun i => i + s ∈ F)).card := by
  have hdouble : ∑ s : Fin n, (L.filter (fun i => i + s ∈ F)).card = L.card * F.card := by
    have h1 : ∀ s : Fin n, (L.filter (fun i => i + s ∈ F)).card =
        ∑ i ∈ L, if i + s ∈ F then (1 : ℕ) else 0 := by
      intro s; rw [Finset.sum_boole]; simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n, ∑ s : Fin n, (if i + s ∈ F then (1 : ℕ) else 0) = F.card := by
      intro i
      let e : Fin n ≃ Fin n := Equiv.addLeft i
      have hsum_eq : ∑ s : Fin n, (if i + s ∈ F then (1 : ℕ) else 0) =
          ∑ y : Fin n, (if y ∈ F then (1 : ℕ) else 0) :=
        Fintype.sum_equiv e (fun s => if i + s ∈ F then (1 : ℕ) else 0)
          (fun y => if y ∈ F then (1 : ℕ) else 0) (fun _ => rfl)
      rw [hsum_eq, Finset.sum_boole]; simp
    simp_rw [hinner, Finset.sum_const, smul_eq_mul]
  obtain ⟨s, _, hs_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun s => (L.filter (fun i => i + s ∈ F)).card) Finset.univ_nonempty
  refine ⟨s, ?_⟩
  calc
    L.card * F.card = ∑ s' : Fin n, (L.filter (fun i => i + s' ∈ F)).card := hdouble.symm
    _ ≤ ∑ _s' : Fin n, (L.filter (fun i => i + s ∈ F)).card :=
        Finset.sum_le_sum fun s' _ => hs_max s' (Finset.mem_univ s')
    _ = n * (L.filter (fun i => i + s ∈ F)).card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Three-quarters cyclic-shift corollary (`94W §4`): when `4 * |F| ≥ 3 * n`, some shift pairs
at least `3 k / 4` elements of `L` (`4 * |paired| ≥ 3 * |L|`). -/
theorem cyclic_shift_three_quarters {n : ℕ} [NeZero n] (L F : Finset (Fin n))
    (hF : 3 * n ≤ 4 * F.card) :
    ∃ s : Fin n, 3 * L.card ≤ 4 * (L.filter (fun i => i + s ∈ F)).card := by
  obtain ⟨s, hs⟩ := cyclic_shift_pairing_exists L F
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmul : n * (3 * L.card) ≤ n * (4 * (L.filter (fun i => i + s ∈ F)).card) := by
    calc
      n * (3 * L.card) = (3 * n) * L.card := by ring
      _ ≤ (4 * F.card) * L.card := Nat.mul_le_mul_right L.card hF
      _ = 4 * (L.card * F.card) := by ring
      _ ≤ 4 * (n * (L.filter (fun i => i + s ∈ F)).card) := Nat.mul_le_mul_left 4 hs
      _ = n * (4 * (L.filter (fun i => i + s ∈ F)).card) := by ring
  exact ⟨s, Nat.le_of_mul_le_mul_left hmul hn⟩

/-- Exact `2 n²`-wire parity obstruction identity (`94W §4`):
`x_i y_j = (x_i + y_j - (x_i ⊕ y_j)) / 2`, and its shifted inner-product sum. -/
theorem parity_obstruction_bit_identity (x y : Bool) :
    bitInd (x && y) = (bitInd x + bitInd y - bitInd (xor x y)) / 2 := by
  cases x <;> cases y <;> norm_num [bitInd]

theorem parity_obstruction_ip_sum {n : ℕ} [NeZero n] (x y : Fin n → Bool) (s : Fin n) :
    ∑ i : Fin n, bitInd (x i && y (i + s)) =
      ∑ i : Fin n, (bitInd (x i) + bitInd (y (i + s)) - bitInd (xor (x i) (y (i + s)))) / 2 :=
  Finset.sum_congr rfl fun i _ => parity_obstruction_bit_identity (x i) (y (i + s))

/-! ### 4B. Strict Sign-Pattern Spanning Dimension Bound `≤ ∑_{j=0}^r C(m, j)` (`94W §5`) -/

/-- A list of `m` real affine hyperplanes in `ℝ^r`: `L_i(z) = ⟨a_i, z⟩ + c_i`. -/
structure AffineHyperplanes (m r : ℕ) where
  a : Fin m → (Fin r → ℝ)
  c : Fin m → ℝ

/-- Evaluation of hyperplane `i` at point `z ∈ ℝ^r`. -/
def AffineHyperplanes.eval {m r : ℕ} (H : AffineHyperplanes m r) (i : Fin m) (z : Fin r → ℝ) : ℝ :=
  (∑ k : Fin r, H.a i k * z k) + H.c i

/-- A point `z ∈ ℝ^r` is strict for `H` iff it avoids every hyperplane `L_i(z) = 0`. -/
def AffineHyperplanes.IsStrictPt {m r : ℕ} (H : AffineHyperplanes m r) (z : Fin r → ℝ) : Prop :=
  ∀ i : Fin m, H.eval i z ≠ 0

/-- Strict sign pattern `i ↦ (0 < L_i(z))` of a point `z ∈ ℝ^r`. -/
noncomputable def AffineHyperplanes.signPattern {m r : ℕ} (H : AffineHyperplanes m r)
    (z : Fin r → ℝ) : Fin m → Bool :=
  fun i => @decide (0 < H.eval i z) (Classical.dec _)

/-- Finite set of all realizable strict sign patterns of `H` in `ℝ^r`. -/
noncomputable def AffineHyperplanes.realizablePatterns {m r : ℕ} (H : AffineHyperplanes m r) :
    Finset (Fin m → Bool) :=
  letI := Classical.decPred (fun σ : Fin m → Bool =>
    ∃ z : Fin r → ℝ, H.IsStrictPt z ∧ H.signPattern z = σ)
  Finset.univ.filter (fun σ : Fin m → Bool =>
    ∃ z : Fin r → ℝ, H.IsStrictPt z ∧ H.signPattern z = σ)

/-- Positive-test product indicator `∏_{i ∈ S} 1_{σ_i = true}` restricted to `realizablePatterns H`. -/
def AffineHyperplanes.posProd {m r : ℕ} (H : AffineHyperplanes m r) (S : Finset (Fin m)) :
    H.realizablePatterns → ℝ :=
  fun σ => ∏ i ∈ S, bitInd (σ.1 i)

theorem AffineHyperplanes.posProd_mul {m r : ℕ} (H : AffineHyperplanes m r)
    (S T : Finset (Fin m)) (σ : H.realizablePatterns) :
    H.posProd S σ * H.posProd T σ = H.posProd (S ∪ T) σ := by
  classical
  unfold AffineHyperplanes.posProd
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hL : ∏ i ∈ S, bitInd (σ.1 i) =
      (∏ i ∈ S \ T, bitInd (σ.1 i)) * (∏ i ∈ S ∩ T, bitInd (σ.1 i)) := by
    conv_lhs => rw [hS]; exact Finset.prod_union (Finset.disjoint_sdiff_inter S T)
  have hR : ∏ i ∈ T, bitInd (σ.1 i) =
      (∏ i ∈ T \ S, bitInd (σ.1 i)) * (∏ i ∈ S ∩ T, bitInd (σ.1 i)) := by
    conv_lhs => rw [hT]
    exact Finset.prod_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S)
  have hidem : (∏ i ∈ S ∩ T, bitInd (σ.1 i)) * (∏ i ∈ S ∩ T, bitInd (σ.1 i)) =
      ∏ i ∈ S ∩ T, bitInd (σ.1 i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by cases σ.1 i <;> simp [bitInd]
  have hU : S ∪ T = ((S \ T) ∪ (T \ S)) ∪ (S ∩ T) := by
    ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hD1 : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  have hD2 : Disjoint ((S \ T) ∪ (T \ S)) (S ∩ T) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_sdiff_inter S T,
      by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S⟩
  rw [hL, hR, hU, Finset.prod_union hD2, Finset.prod_union hD1]
  calc
    (∏ i ∈ S \ T, bitInd (σ.1 i)) * (∏ i ∈ S ∩ T, bitInd (σ.1 i)) *
        ((∏ i ∈ T \ S, bitInd (σ.1 i)) * (∏ i ∈ S ∩ T, bitInd (σ.1 i)))
      = (∏ i ∈ S \ T, bitInd (σ.1 i)) * (∏ i ∈ T \ S, bitInd (σ.1 i)) *
          ((∏ i ∈ S ∩ T, bitInd (σ.1 i)) * (∏ i ∈ S ∩ T, bitInd (σ.1 i))) := by ring
    _ = (∏ i ∈ S \ T, bitInd (σ.1 i)) * (∏ i ∈ T \ S, bitInd (σ.1 i)) *
          (∏ i ∈ S ∩ T, bitInd (σ.1 i)) := by rw [hidem]

/-- Expansion of any orthant indicator `∏_{i ∈ T} (if b i then x_i else 1 - x_i)` as a signed
sum of `posProd` monomials with leading coefficient `± 1` on `T`. -/
theorem orthant_prod_expansion {m r : ℕ} (H : AffineHyperplanes m r)
    (T : Finset (Fin m)) (b : Fin m → Bool) :
    (fun σ : H.realizablePatterns =>
        ∏ i ∈ T, if b i then bitInd (σ.1 i) else 1 - bitInd (σ.1 i)) =
      ∑ U ∈ T.powerset,
        ((∏ i ∈ U, if b i then (1 : ℝ) else -1) *
          (∏ i ∈ T \ U, if b i then (0 : ℝ) else 1)) • H.posProd U := by
  ext σ
  have hrew : ∀ i ∈ T,
      (if b i then bitInd (σ.1 i) else 1 - bitInd (σ.1 i)) =
        (if b i then (1 : ℝ) else -1) * bitInd (σ.1 i) + (if b i then (0 : ℝ) else 1) := by
    intro i _; cases b i
    · simp; ring
    · simp
  rw [Finset.prod_congr rfl hrew, Finset.prod_add]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AffineHyperplanes.posProd]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- All positive-test products span every real function on `H.realizablePatterns` (`94W §5`). -/
theorem AffineHyperplanes.posProd_all_span {m r : ℕ} (H : AffineHyperplanes m r) :
    Submodule.span ℝ (Set.range H.posProd) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro f _
  have hf_eq : f = ∑ τ : H.realizablePatterns,
      f τ • (fun σ : H.realizablePatterns =>
        ∏ i : Fin m, if τ.1 i then bitInd (σ.1 i) else 1 - bitInd (σ.1 i)) := by
    ext σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single σ]
    · have h1 : ∏ i : Fin m, (if σ.1 i then bitInd (σ.1 i) else 1 - bitInd (σ.1 i)) = 1 :=
        Finset.prod_eq_one fun i _ => by cases σ.1 i <;> simp [bitInd]
      rw [h1, mul_one]
    · intro τ _ hne
      have hex : ∃ i : Fin m, τ.1 i ≠ σ.1 i := by
        by_contra hall
        push Not at hall
        exact hne (Subtype.ext (funext hall))
      obtain ⟨i, hi⟩ := hex
      have h0 : ∏ j : Fin m, (if τ.1 j then bitInd (σ.1 j) else 1 - bitInd (σ.1 j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by
          cases h1 : τ.1 i <;> cases h2 : σ.1 i <;> simp_all [bitInd])
      rw [h0, mul_zero]
    · simp
  rw [hf_eq]
  refine Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ ?_
  rw [orthant_prod_expansion H Finset.univ τ.1]
  refine Submodule.sum_mem _ fun U _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨U, rfl⟩)

/-- Degree-reduction theorem via minimal linear dependence & impossible orthant (`94W §5`):
every positive-test product `posProd H S` lies in the span of products of degree at most `r`. -/
theorem AffineHyperplanes.posProd_mem_span_le {m r : ℕ} (H : AffineHyperplanes m r) :
    ∀ S : Finset (Fin m),
      H.posProd S ∈ Submodule.span ℝ (H.posProd '' {T : Finset (Fin m) | T.card ≤ r}) := by
  classical
  set target := Submodule.span ℝ (H.posProd '' {T : Finset (Fin m) | T.card ≤ r})
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hle : k ≤ r
    · exact Submodule.subset_span ⟨S, show S.card ≤ r by omega, rfl⟩
    · have hgt : r < S.card := by omega
      -- Step 1: The S.card normal vectors H.a i ∈ ℝ^r are linearly dependent
      have hnot_indep : ¬LinearIndependent ℝ (fun i : S => H.a i.1) := by
        intro hind
        have hle_fin := LinearIndependent.fintype_card_le_finrank hind
        rw [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle_fin
        omega
      rw [Fintype.linearIndependent_iff] at hnot_indep
      push Not at hnot_indep
      obtain ⟨g, hg_sum, ⟨i₀, hi₀_ne⟩⟩ := hnot_indep
      -- Extend g to Fin m → ℝ supported on S
      let coeffs : Fin m → ℝ := fun i => if h : i ∈ S then g ⟨i, h⟩ else 0
      set T : Finset (Fin m) := S.filter (fun i => coeffs i ≠ 0)
      have hT_sub : T ⊆ S := Finset.filter_subset _ _
      have hT_ne : T.Nonempty := ⟨i₀.1, Finset.mem_filter.mpr ⟨i₀.2, by
        dsimp only [coeffs]; simp only [i₀.2, ↓reduceDIte]; exact hi₀_ne⟩⟩
      have hsum_T_a : ∑ i ∈ T, coeffs i • H.a i = 0 := by
        have h1 : ∑ i ∈ T, coeffs i • H.a i = ∑ i ∈ S, coeffs i • H.a i := by
          refine Finset.sum_subset hT_sub fun i hi hnot => ?_
          have h0 : coeffs i = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hi, hne⟩)
          simp [h0]
        rw [h1, ← Finset.sum_coe_sort S (fun i => coeffs i • H.a i)]
        have h2 : ∑ i : S, coeffs i.1 • H.a i.1 = ∑ i : S, g i • H.a i.1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [coeffs]; simp only [i.2, ↓reduceDIte]
        rw [h2]; exact hg_sum
      set Cconst : ℝ := ∑ i ∈ T, coeffs i * H.c i
      -- Step 2: For every z ∈ ℝ^r, ∑_{i ∈ T} coeffs i * H.eval i z = Cconst
      have hconst_eval : ∀ z : Fin r → ℝ, ∑ i ∈ T, coeffs i * H.eval i z = Cconst := by
        intro z
        unfold AffineHyperplanes.eval
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hlin : ∑ i ∈ T, coeffs i * ∑ j : Fin r, H.a i j * z j = 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hj := congrFun hsum_T_a j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
          calc
            ∑ i ∈ T, coeffs i * (H.a i j * z j)
              = (∑ i ∈ T, coeffs i * H.a i j) * z j := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = 0 * z j := by rw [hj]
            _ = 0 := zero_mul _
        rw [hlin, zero_add]
      -- Step 3: Define the impossible strict sign assignment badSign on T
      let badSign : Fin m → Bool := fun i =>
        if 0 ≤ Cconst then @decide (coeffs i < 0) (Classical.dec _)
        else @decide (0 < coeffs i) (Classical.dec _)
      have himpossible : ∀ σ : H.realizablePatterns,
          (∏ i ∈ T, if badSign i then bitInd (σ.1 i) else 1 - bitInd (σ.1 i)) = 0 := by
        intro σ
        obtain ⟨z, hz_strict, hz_pat⟩ := (Finset.mem_filter.mp σ.2).2
        by_contra hprod_ne
        have hall_match : ∀ i ∈ T, σ.1 i = badSign i := by
          intro i hi
          have hfac_ne : (if badSign i then bitInd (σ.1 i) else 1 - bitInd (σ.1 i)) ≠ 0 := by
            intro h0
            exact hprod_ne (Finset.prod_eq_zero hi h0)
          cases hb : badSign i <;> cases hs : σ.1 i <;> simp_all [bitInd]
        by_cases hC : 0 ≤ Cconst
        · have hneg_term : ∀ i ∈ T, coeffs i * H.eval i z < 0 := by
            intro i hi
            have hc_ne : coeffs i ≠ 0 := (Finset.mem_filter.mp hi).2
            have hmatch := hall_match i hi
            rw [← hz_pat] at hmatch
            dsimp only [AffineHyperplanes.signPattern, badSign] at hmatch
            simp only [hC, ↓reduceIte] at hmatch
            by_cases hc_neg : coeffs i < 0
            · simp only [hc_neg, decide_true, decide_eq_true_iff] at hmatch
              exact mul_neg_of_neg_of_pos hc_neg hmatch
            · have hc_pos : 0 < coeffs i := lt_of_le_of_ne (not_lt.mp hc_neg) hc_ne.symm
              simp only [hc_neg, decide_false, decide_eq_false_iff_not, not_lt] at hmatch
              have hev_neg : H.eval i z < 0 := lt_of_le_of_ne hmatch (hz_strict i)
              exact mul_neg_of_pos_of_neg hc_pos hev_neg
          have hsum_neg : ∑ i ∈ T, coeffs i * H.eval i z < 0 := by
            have := Finset.sum_lt_sum_of_nonempty hT_ne hneg_term
            simpa using this
          linarith [hconst_eval z]
        · have hC_neg : Cconst < 0 := not_le.mp hC
          have hpos_term : ∀ i ∈ T, 0 < coeffs i * H.eval i z := by
            intro i hi
            have hc_ne : coeffs i ≠ 0 := (Finset.mem_filter.mp hi).2
            have hmatch := hall_match i hi
            rw [← hz_pat] at hmatch
            dsimp only [AffineHyperplanes.signPattern, badSign] at hmatch
            simp only [hC, ↓reduceIte] at hmatch
            by_cases hc_pos : 0 < coeffs i
            · simp only [hc_pos, decide_true, decide_eq_true_iff] at hmatch
              exact mul_pos hc_pos hmatch
            · have hc_neg : coeffs i < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc_ne
              simp only [hc_pos, decide_false, decide_eq_false_iff_not, not_lt] at hmatch
              have hev_neg : H.eval i z < 0 := lt_of_le_of_ne hmatch (hz_strict i)
              exact mul_pos_of_neg_of_neg hc_neg hev_neg
          have hsum_pos : 0 < ∑ i ∈ T, coeffs i * H.eval i z := by
            have := Finset.sum_lt_sum_of_nonempty hT_ne hpos_term
            simpa using this
          linarith [hconst_eval z]
      -- Step 4: Expand impossible orthant = 0, multiply by posProd (S \ T), isolate posProd S
      have hexp := orthant_prod_expansion H T badSign
      have hzero_fn : ∑ U ∈ T.powerset,
          ((∏ i ∈ U, if badSign i then (1 : ℝ) else -1) *
            (∏ i ∈ T \ U, if badSign i then (0 : ℝ) else 1)) • H.posProd U = 0 := by
        rw [← hexp]; ext σ; exact himpossible σ
      set leadCoeff : ℝ := ∏ i ∈ T, if badSign i then (1 : ℝ) else -1
      have hlead_ne : leadCoeff ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => by cases badSign i <;> norm_num
      have hT_mem_pow : T ∈ T.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl T)
      rw [← Finset.add_sum_erase T.powerset _ hT_mem_pow] at hzero_fn
      simp only [Finset.sdiff_self, Finset.prod_empty, mul_one] at hzero_fn
      have hposProd_S : H.posProd S =
          ∑ U ∈ T.powerset.erase T,
            (-(leadCoeff⁻¹ * ((∏ i ∈ U, if badSign i then (1 : ℝ) else -1) *
              (∏ i ∈ T \ U, if badSign i then (0 : ℝ) else 1)))) •
              H.posProd (U ∪ (S \ T)) := by
        ext σ
        have hval := congrFun hzero_fn σ
        simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply] at hval
        have hmul := congrArg (· * H.posProd (S \ T) σ) hval
        rw [zero_mul, add_mul, Finset.sum_mul] at hmul
        have hlead_eq : leadCoeff * H.posProd T σ * H.posProd (S \ T) σ =
            leadCoeff * H.posProd S σ := by
          rw [mul_assoc, H.posProd_mul, Finset.union_sdiff_of_subset hT_sub]
        rw [hlead_eq] at hmul
        have hsol : H.posProd S σ =
            -(leadCoeff⁻¹ * ∑ U ∈ T.powerset.erase T,
              ((∏ i ∈ U, if badSign i then (1 : ℝ) else -1) *
                (∏ i ∈ T \ U, if badSign i then (0 : ℝ) else 1)) *
                H.posProd (U ∪ (S \ T)) σ) := by
          have hsum_rw : ∑ U ∈ T.powerset.erase T,
              ((∏ i ∈ U, if badSign i then (1 : ℝ) else -1) *
                (∏ i ∈ T \ U, if badSign i then (0 : ℝ) else 1)) * H.posProd U σ * H.posProd (S \ T) σ =
              ∑ U ∈ T.powerset.erase T,
              ((∏ i ∈ U, if badSign i then (1 : ℝ) else -1) *
                (∏ i ∈ T \ U, if badSign i then (0 : ℝ) else 1)) * H.posProd (U ∪ (S \ T)) σ := by
            refine Finset.sum_congr rfl fun U _ => by rw [mul_assoc, H.posProd_mul]
          rw [hsum_rw] at hmul
          have hneg := eq_neg_of_add_eq_zero_left hmul
          have hdiv := congrArg (leadCoeff⁻¹ * ·) hneg
          rw [← mul_assoc, inv_mul_cancel₀ hlead_ne, one_mul, mul_neg] at hdiv
          exact hdiv
        rw [hsol, Finset.mul_sum, ← Finset.sum_neg_distrib]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun U _ => by ring
      rw [hposProd_S]
      refine Submodule.sum_mem _ fun U hU => Submodule.smul_mem _ _ ?_
      have hU_ne : U ≠ T := Finset.ne_of_mem_erase hU
      have hU_sub : U ⊆ T := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU)
      have hU_ssub : U ⊂ T := ssubset_iff_subset_ne.mpr ⟨hU_sub, hU_ne⟩
      have hcard_lt : (U ∪ (S \ T)).card < k := by
        have hdisj : Disjoint U (S \ T) := Disjoint.mono_left hU_sub disjoint_sdiff_self_right
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub]
        have h1 : U.card < T.card := Finset.card_lt_card hU_ssub
        have h2 : T.card ≤ S.card := Finset.card_le_card hT_sub
        omega
      exact ih (U ∪ (S \ T)).card hcard_lt (U ∪ (S \ T)) rfl

/-- **Strict Sign-Pattern Dimension Bound (`94W §5`):**
For any `m` affine hyperplanes in `ℝ^r`, the number of realizable strict sign patterns is at most
`∑_{j=0}^r C(m, j)`. -/
theorem strict_sign_patterns_card_le {m r : ℕ} (H : AffineHyperplanes m r) :
    H.realizablePatterns.card ≤ ∑ j ∈ Finset.range (r + 1), Nat.choose m j := by
  classical
  set smallSets : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun T : Finset (Fin m) => T.card ≤ r)
  have hspan_top : Submodule.span ℝ (Set.range (fun T : smallSets => H.posProd T.1)) = ⊤ := by
    rw [eq_top_iff, ← H.posProd_all_span, Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    have hmem := H.posProd_mem_span_le S
    have hset : H.posProd '' {T : Finset (Fin m) | T.card ≤ r} =
        Set.range (fun T : smallSets => H.posProd T.1) := by
      ext f; simp [smallSets]
    rwa [hset] at hmem
  have hfin_le : Module.finrank ℝ (H.realizablePatterns → ℝ) ≤ smallSets.card := by
    have h1 := finrank_span_le_card (R := ℝ) (M := H.realizablePatterns → ℝ)
      (Set.range (fun T : smallSets => H.posProd T.1))
    rw [hspan_top, finrank_top, Set.toFinset_card] at h1
    calc
      Module.finrank ℝ (H.realizablePatterns → ℝ)
        ≤ Fintype.card (Set.range (fun T : smallSets => H.posProd T.1)) := h1
      _ ≤ Fintype.card smallSets := Fintype.card_range_le _
      _ = smallSets.card := Fintype.card_coe _
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfin_le
  have hsmall_card : smallSets.card = ∑ j ∈ Finset.range (r + 1), Nat.choose m j := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := Finset.card) (s := smallSets) (t := Finset.range (r + 1))
      (fun T hT => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2))
    rw [hfib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hfilt : smallSets.filter (fun T => T.card = j) =
        (Finset.univ : Finset (Fin m)).powersetCard j := by
      ext T
      simp only [smallSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hj_le, h⟩⟩
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact hfin_le.trans_eq hsmall_card

end Part4_ParityElimAndSignPatterns

/-! ============================================================================================
## Part V (`94W §6`): Projective-Collision Unrealizability & Adaptive-Mask Halfspace Obstruction
============================================================================================ -/

section Part5_ProjectiveAndHalfspaceObstructions

/-! ### 5A. Coprime-Pair / Farey Root Bound & Euler-Operator Multiplicity-4 Degree Bound -/

/-- Exact finite arithmetic bound for the noncoprime pair fraction (`94W §6`):
`1/4 + 1/9 + 1/25 + 1/49 + 1/14 = 21739 / 44100 < 1/2`. -/
theorem noncoprime_fraction_exact_rat :
    (1 / 4 : ℚ) + 1 / 9 + 1 / 25 + 1 / 49 + 1 / 14 = 21739 / 44100 ∧
      (1 / 4 : ℚ) + 1 / 9 + 1 / 25 + 1 / 49 + 1 / 14 < 1 / 2 := by
  constructor <;> norm_num

theorem noncoprime_fraction_lt_half :
    (1 / 4 : ℝ) + 1 / 9 + 1 / 25 + 1 / 49 + 1 / 14 < 1 / 2 := by
  norm_num

/-- Telescoping odd-square tail bound (`94W §6`): for every `M`,
`∑_{k=4}^{M-1} 1 / (2k + 1)² < 1 / 14`. -/
theorem odd_square_tail_lt_one_fourteenth (M : ℕ) :
    ∑ k ∈ Finset.Ico 4 M, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 < 1 / 14 := by
  have htele : ∀ m : ℕ, 4 ≤ m →
      ∑ k ∈ Finset.Ico 4 m,
        ((1 : ℝ) / (2 * (k : ℝ) - 1) - (1 : ℝ) / (2 * (k : ℝ) + 1)) =
      (1 : ℝ) / 7 - (1 : ℝ) / (2 * (m : ℝ) - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp; norm_num
    | succ m hm ih =>
      have hIco : Finset.Ico 4 (m + 1) = insert m (Finset.Ico 4 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : m ∉ Finset.Ico 4 m := by simp
      rw [hIco, Finset.sum_insert hnot, ih]
      push_cast
      ring
  by_cases hM : M ≤ 4
  · have hemp : Finset.Ico 4 M = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; norm_num
  · have hM4 : 4 ≤ M := by omega
    have hstep : ∀ k ∈ Finset.Ico 4 M,
        (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤
          (1 / 2 : ℝ) * ((1 : ℝ) / (2 * (k : ℝ) - 1) - (1 : ℝ) / (2 * (k : ℝ) + 1)) := by
      intro k hk
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      have h1 : 0 < 2 * (k : ℝ) - 1 := by linarith
      have h2 : 0 < 2 * (k : ℝ) + 1 := by linarith
      push_cast
      have hrhs : (1 / 2 : ℝ) * (1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ) + 1)) =
          1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1)) := by
        field_simp [h1.ne', h2.ne']; ring
      rw [hrhs]
      exact one_div_le_one_div_of_le (mul_pos h1 h2) (by nlinarith)
    calc
      ∑ k ∈ Finset.Ico 4 M, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Ico 4 M,
            (1 / 2 : ℝ) * ((1 : ℝ) / (2 * (k : ℝ) - 1) - (1 : ℝ) / (2 * (k : ℝ) + 1)) :=
          Finset.sum_le_sum hstep
      _ = (1 / 2 : ℝ) * ((1 : ℝ) / 7 - (1 : ℝ) / (2 * (M : ℝ) - 1)) := by
          rw [← Finset.mul_sum, htele M hM4]
      _ < (1 / 2 : ℝ) * (1 / 7) := by
          have hMpos : 0 < 2 * (M : ℝ) - 1 := by
            have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
            linarith
          have hinv : 0 < (1 : ℝ) / (2 * (M : ℝ) - 1) := one_div_pos.mpr hMpos
          linarith
      _ = 1 / 14 := by norm_num

/-- Set of ordered coprime pairs `(a, b) ∈ [1, n]²`. -/
def coprimePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => Nat.Coprime p.1 p.2)

/-- Set of reduced Farey fraction pairs `(a, b)` with `1 ≤ a ≤ b ≤ n` and `gcd(a, b) = 1`. -/
def fareyPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2)

/-- Counting pairs in `[1, n]²` divisible by `q ≥ 1`: at most `(n / q)²`. -/
theorem card_divisible_pairs_le (n q : ℕ) (hq : 0 < q) :
    (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => q ∣ p.1 ∧ q ∣ p.2)).card ≤
      (n / q) ^ 2 := by
  have h1d : ((Finset.Icc 1 n).filter (fun x => q ∣ x)).card ≤ n / q := by
    have hinj : Set.InjOn (fun x : ℕ => x / q)
        (((Finset.Icc 1 n).filter (fun x => q ∣ x) : Finset ℕ) : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hxd : q ∣ x := (Finset.mem_filter.mp hx).2
      have hyd : q ∣ y := (Finset.mem_filter.mp hy).2
      rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, hxy]
    have hmap : (((Finset.Icc 1 n).filter (fun x => q ∣ x)).image (fun x => x / q)) ⊆
        Finset.Icc 1 (n / q) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      have hx_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      have hxd := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right hx_icc.2⟩
      have hq_le_x : q ≤ x := Nat.le_of_dvd (by omega) hxd
      exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    calc
      ((Finset.Icc 1 n).filter (fun x => q ∣ x)).card
        = (((Finset.Icc 1 n).filter (fun x => q ∣ x)).image (fun x => x / q)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (n / q)).card := Finset.card_le_card hmap
      _ = n / q := by simp
  have hprod : ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => q ∣ p.1 ∧ q ∣ p.2) =
      ((Finset.Icc 1 n).filter (fun x => q ∣ x)) ×ˢ ((Finset.Icc 1 n).filter (fun x => q ∣ x)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  rw [hprod, Finset.card_product, sq]
  exact Nat.mul_le_mul h1d h1d

/-- Noncoprime pair count upper bound (`94W §6`): for every `n ≥ 1`, strictly fewer than
`(21739 / 44100) * n²` pairs in `[1, n]²` fail to be coprime. -/
theorem noncoprime_pairs_card_lt (n : ℕ) (hn : 1 ≤ n) :
    ((((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => ¬Nat.Coprime p.1 p.2)).card : ℝ) <
      (21739 / 44100 : ℝ) * (n : ℝ) ^ 2 := by
  let divPairs : ℕ → Finset (ℕ × ℕ) := fun q =>
    ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => q ∣ p.1 ∧ q ∣ p.2)
  have hcov : ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => ¬Nat.Coprime p.1 p.2) ⊆
      divPairs 2 ∪ (Finset.Icc 1 n).biUnion (fun k => divPairs (2 * k + 1)) := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    have hnotcop := (Finset.mem_filter.mp hp).2
    have hgcd_ne1 : Nat.gcd p.1 p.2 ≠ 1 := hnotcop
    set g := Nat.gcd p.1 p.2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 (Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1).1
    set q := Nat.minFac g
    have hq_prime : Nat.Prime q := Nat.minFac_prime hgcd_ne1
    have hq_dvd_g : q ∣ g := Nat.minFac_dvd g
    have hq_dvd1 : q ∣ p.1 := dvd_trans hq_dvd_g (Nat.gcd_dvd_left p.1 p.2)
    have hq_dvd2 : q ∣ p.2 := dvd_trans hq_dvd_g (Nat.gcd_dvd_right p.1 p.2)
    have hq_le_n : q ≤ n :=
      le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1).1 hq_dvd1)
        (Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1).2
    rcases Nat.Prime.eq_two_or_odd hq_prime with hq2 | hq_odd
    · rw [hq2] at hq_dvd1 hq_dvd2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hq_dvd1, hq_dvd2⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q / 2, ?_, ?_⟩)
      · rw [Finset.mem_Icc]
        have hq3 : 3 ≤ q := by
          have := hq_prime.two_le; omega
        omega
      · have hq_eq : 2 * (q / 2) + 1 = q := by omega
        rw [hq_eq]
        exact Finset.mem_filter.mpr ⟨hmem, hq_dvd1, hq_dvd2⟩
  have hcard_nat :
      (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => ¬Nat.Coprime p.1 p.2)).card ≤
        (n / 2) ^ 2 + ∑ k ∈ Finset.Icc 1 n, (n / (2 * k + 1)) ^ 2 := by
    calc
      (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => ¬Nat.Coprime p.1 p.2)).card
        ≤ (divPairs 2 ∪ (Finset.Icc 1 n).biUnion (fun k => divPairs (2 * k + 1))).card :=
          Finset.card_le_card hcov
      _ ≤ (divPairs 2).card + ((Finset.Icc 1 n).biUnion (fun k => divPairs (2 * k + 1))).card :=
          Finset.card_union_le _ _
      _ ≤ (n / 2) ^ 2 + ∑ k ∈ Finset.Icc 1 n, (divPairs (2 * k + 1)).card :=
          Nat.add_le_add (card_divisible_pairs_le n 2 (by omega)) Finset.card_biUnion_le
      _ ≤ (n / 2) ^ 2 + ∑ k ∈ Finset.Icc 1 n, (n / (2 * k + 1)) ^ 2 :=
          Nat.add_le_add_left (Finset.sum_le_sum fun k _ => card_divisible_pairs_le n (2 * k + 1) (by omega)) _
  have hdiv_real : ∀ q : ℕ, 0 < q → ((n / q : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / (q : ℝ) ^ 2 := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h1 : ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      exact_mod_cast Nat.div_mul_le_self n q
    rw [← div_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum_odd : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 <
      1 / 9 + 1 / 25 + 1 / 49 + 1 / 14 := by
    have hsub : Finset.Icc 1 n ⊆ ({1, 2, 3} : Finset ℕ) ∪ Finset.Ico 4 (n + 1) := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      by_cases h4 : k < 4
      · refine Finset.mem_union_left _ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      · refine Finset.mem_union_right _ ?_
        rw [Finset.mem_Ico]; omega
    have hdisj : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Ico 4 (n + 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
      have := (Finset.mem_Ico.mp hk2).1
      omega
    calc
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2
        ≤ ∑ k ∈ ({1, 2, 3} : Finset ℕ) ∪ Finset.Ico 4 (n + 1),
            (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (∑ k ∈ ({1, 2, 3} : Finset ℕ), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) +
            ∑ k ∈ Finset.Ico 4 (n + 1), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 :=
          Finset.sum_union hdisj
      _ < (1 / 9 + 1 / 25 + 1 / 49) + 1 / 14 := by
          have h123 : ∑ k ∈ ({1, 2, 3} : Finset ℕ), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 =
              1 / 9 + 1 / 25 + 1 / 49 := by norm_num
          linarith [h123, odd_square_tail_lt_one_fourteenth (n + 1)]
      _ = 1 / 9 + 1 / 25 + 1 / 49 + 1 / 14 := by ring
  calc
    ((((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => ¬Nat.Coprime p.1 p.2)).card : ℝ)
      ≤ ((n / 2 : ℕ) : ℝ) ^ 2 + ∑ k ∈ Finset.Icc 1 n, ((n / (2 * k + 1) : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hcard_nat
    _ ≤ (n : ℝ) ^ 2 / (2 : ℝ) ^ 2 +
          ∑ k ∈ Finset.Icc 1 n, (n : ℝ) ^ 2 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
        refine add_le_add (hdiv_real 2 (by omega)) ?_
        exact Finset.sum_le_sum fun k _ => hdiv_real (2 * k + 1) (by omega)
    _ = (n : ℝ) ^ 2 * ((1 / 4 : ℝ) + ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun k _ => by ring
    _ < (n : ℝ) ^ 2 * ((1 / 4 : ℝ) + (1 / 9 + 1 / 25 + 1 / 49 + 1 / 14)) := by
        exact mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hn_pos)
    _ = (21739 / 44100 : ℝ) * (n : ℝ) ^ 2 := by ring

/-- Exact symmetry identity `2 * |fareyPairs n| = |coprimePairs n| + 1` for `n ≥ 1`. -/
theorem two_mul_fareyPairs_card (n : ℕ) (hn : 1 ≤ n) :
    2 * (fareyPairs n).card = (coprimePairs n).card + 1 := by
  set ltSet := (coprimePairs n).filter (fun p => p.1 < p.2)
  set gtSet := (coprimePairs n).filter (fun p => p.2 < p.1)
  set eqSet := (coprimePairs n).filter (fun p => p.1 = p.2)
  have heq_set : eqSet = {(1, 1)} := by
    ext ⟨a, b⟩
    simp only [eqSet, coprimePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨ha1, _⟩, _⟩, hcop⟩, hab⟩
      subst hab
      have h1 : a = 1 := by simpa [Nat.Coprime] using hcop
      exact ⟨h1, h1⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨⟨⟨le_rfl, hn⟩, ⟨le_rfl, hn⟩⟩, Nat.coprime_one_left 1⟩, rfl⟩
  have hswap_card : ltSet.card = gtSet.card := by
    have himg : ltSet.image Prod.swap = gtSet := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, ltSet, gtSet, coprimePairs, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨x, y, ⟨⟨⟨hx, hy⟩, hcop⟩, hlt⟩, rfl, rfl⟩
        exact ⟨⟨⟨hy, hx⟩, hcop.symm⟩, hlt⟩
      · rintro ⟨⟨⟨ha, hb⟩, hcop⟩, hlt⟩
        exact ⟨b, a, ⟨⟨⟨hb, ha⟩, hcop.symm⟩, hlt⟩, rfl, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Prod.swap_injective]
  have hfarey_eq : fareyPairs n = ltSet ∪ eqSet := by
    ext ⟨a, b⟩
    simp only [fareyPairs, ltSet, eqSet, coprimePairs, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨hmem, hle, hcop⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨⟨hmem, hcop⟩, hlt⟩
      · exact Or.inr ⟨⟨hmem, hcop⟩, heq⟩
    · rintro (⟨⟨hmem, hcop⟩, hlt⟩ | ⟨⟨hmem, hcop⟩, heq⟩)
      · exact ⟨hmem, hlt.le, hcop⟩
      · exact ⟨hmem, heq.le, hcop⟩
  have hcop_eq : coprimePairs n = (ltSet ∪ eqSet) ∪ gtSet := by
    ext ⟨a, b⟩
    simp only [ltSet, gtSet, eqSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inl (Or.inr ⟨h, heq⟩)
      · exact Or.inr ⟨h, hgt⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hD1 : Disjoint ltSet eqSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hD2 : Disjoint (ltSet ∪ eqSet) gtSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hgt := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hlt | heq
    · have := (Finset.mem_filter.mp hlt).2; omega
    · have := (Finset.mem_filter.mp heq).2; omega
  have hfarey_card : (fareyPairs n).card = ltSet.card + 1 := by
    rw [hfarey_eq, Finset.card_union_of_disjoint hD1, heq_set, Finset.card_singleton]
  have hcop_card : (coprimePairs n).card = ltSet.card + 1 + gtSet.card := by
    rw [hcop_eq, Finset.card_union_of_disjoint hD2, Finset.card_union_of_disjoint hD1,
      heq_set, Finset.card_singleton]
  omega

/-- Farey count degree threshold (`94W §6`): for every `n ≥ 1`,
`4 * |fareyPairs n| > (22361 / 22050) * n² + 2`, hence for `n ≥ 142`,
`4 * |fareyPairs n| > (n + 1)²`. -/
theorem four_mul_fareyPairs_gt_sq (n : ℕ) (hn : 142 ≤ n) :
    (n + 1) ^ 2 < 4 * (fareyPairs n).card := by
  have hn1 : 1 ≤ n := by omega
  have hpart : (coprimePairs n).card +
      (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => ¬Nat.Coprime p.1 p.2)).card =
      n ^ 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n))
      (p := fun p : ℕ × ℕ => Nat.Coprime p.1 p.2)
    simpa [coprimePairs, sq] using h
  have hnoncop := noncoprime_pairs_card_lt n hn1
  have hcop_gt : (22361 / 44100 : ℝ) * (n : ℝ) ^ 2 < ((coprimePairs n).card : ℝ) := by
    have hpartR : ((coprimePairs n).card : ℝ) +
        ((((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => ¬Nat.Coprime p.1 p.2)).card : ℝ) =
        (n : ℝ) ^ 2 := by exact_mod_cast hpart
    linarith
  have hfarey := two_mul_fareyPairs_card n hn1
  have hfareyR : (4 : ℝ) * ((fareyPairs n).card : ℝ) = 2 * ((coprimePairs n).card : ℝ) + 2 := by
    have : 4 * (fareyPairs n).card = 2 * (coprimePairs n).card + 2 := by omega
    exact_mod_cast this
  have hnR : (142 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hreal : ((n : ℝ) + 1) ^ 2 < 4 * ((fareyPairs n).card : ℝ) := by
    nlinarith
  exact_mod_cast hreal

/-- Euler differential operator `z d/dz` on `Polynomial ℂ` (`94W §6`). -/
noncomputable def eulerOp (P : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.X * Polynomial.derivative P

theorem eulerOp_iter_two (P : Polynomial ℂ) :
    eulerOp (eulerOp P) =
      Polynomial.X * Polynomial.derivative P +
        Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative P) := by
  unfold eulerOp
  rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, mul_add]
  ring

theorem eulerOp_iter_three (P : Polynomial ℂ) :
    eulerOp (eulerOp (eulerOp P)) =
      Polynomial.X * Polynomial.derivative P +
        3 * Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative P) +
        Polynomial.X ^ 3 * Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P)) := by
  conv_lhs => arg 1; rw [eulerOp_iter_two]
  unfold eulerOp
  rw [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
    Polynomial.derivative_mul, sq, Polynomial.derivative_mul, Polynomial.derivative_X]
  ring

/-- Exact multiplicity-4 vanishing lemma (`94W §6`): if `ζ ≠ 0` and `(z d/dz)^k P(ζ) = 0`
for `k = 0, 1, 2, 3`, then `(X - C ζ)^4 ∣ P`. -/
theorem pow_four_dvd_of_eulerOp_zero (P : Polynomial ℂ) {ζ : ℂ} (hζ : ζ ≠ 0)
    (h0 : P.eval ζ = 0)
    (h1 : (eulerOp P).eval ζ = 0)
    (h2 : (eulerOp (eulerOp P)).eval ζ = 0)
    (h3 : (eulerOp (eulerOp (eulerOp P))).eval ζ = 0) :
    (Polynomial.X - Polynomial.C ζ) ^ 4 ∣ P := by
  -- Extract ordinary derivatives P'(ζ) = P''(ζ) = P'''(ζ) = 0 using ζ ≠ 0
  have hd1 : (Polynomial.derivative P).eval ζ = 0 := by
    unfold eulerOp at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_X] at h1
    exact (mul_eq_zero.mp h1).resolve_left hζ
  have hd2 : (Polynomial.derivative (Polynomial.derivative P)).eval ζ = 0 := by
    rw [eulerOp_iter_two] at h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow,
      hd1, mul_zero, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hζ)
  have hd3 : (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P))).eval ζ = 0 := by
    rw [eulerOp_iter_three] at h3
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow,
      Polynomial.eval_ofNat, hd1, hd2, mul_zero, zero_add] at h3
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hζ)
  -- Peel four linear factors (X - C ζ) successively
  set L : Polynomial ℂ := Polynomial.X - Polynomial.C ζ
  have hL_eval : L.eval ζ = 0 := by simp [L]
  have hL_deriv : Polynomial.derivative L = 1 := by simp [L]
  obtain ⟨Q₁, hP1⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hQ1_root : Q₁.eval ζ = 0 := by
    have h := congrArg (fun p : Polynomial ℂ => (Polynomial.derivative p).eval ζ) hP1
    rw [hd1, Polynomial.derivative_mul, hL_deriv, one_mul, Polynomial.eval_add,
      Polynomial.eval_mul, hL_eval, zero_mul, add_zero] at h
    exact h.symm
  obtain ⟨Q₂, hQ1⟩ := Polynomial.dvd_iff_isRoot.mpr hQ1_root
  have hP2 : P = L ^ 2 * Q₂ := by rw [hP1, hQ1]; ring
  have hQ2_root : Q₂.eval ζ = 0 := by
    have hder1 : Polynomial.derivative P = 2 * L * Q₂ + L ^ 2 * Polynomial.derivative Q₂ := by
      rw [hP2, Polynomial.derivative_mul, Polynomial.derivative_pow, hL_deriv]
      simp only [Nat.cast_ofNat, map_ofNat]; ring
    have hder2 : Polynomial.derivative (Polynomial.derivative P) =
        2 * Q₂ + 4 * L * Polynomial.derivative Q₂ +
          L ^ 2 * Polynomial.derivative (Polynomial.derivative Q₂) := by
      rw [hder1, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_mul, Polynomial.derivative_ofNat, Polynomial.derivative_pow, hL_deriv]
      simp only [Nat.cast_ofNat, map_ofNat]; ring
    have hev := congrArg (Polynomial.eval ζ) hder2
    rw [hd2] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, hL_eval, zero_pow (by omega : 2 ≠ 0), mul_zero, zero_mul,
      add_zero] at hev
    have : (2 : ℂ) ≠ 0 := two_ne_zero
    exact (mul_eq_zero.mp hev.symm).resolve_left this
  obtain ⟨Q₃, hQ2⟩ := Polynomial.dvd_iff_isRoot.mpr hQ2_root
  have hP3 : P = L ^ 3 * Q₃ := by rw [hP2, hQ2]; ring
  have hQ3_root : Q₃.eval ζ = 0 := by
    have hder1 : Polynomial.derivative P = 3 * L ^ 2 * Q₃ + L ^ 3 * Polynomial.derivative Q₃ := by
      rw [hP3, Polynomial.derivative_mul, Polynomial.derivative_pow, hL_deriv]
      simp only [Nat.cast_ofNat, map_ofNat]; ring
    have hder2 : Polynomial.derivative (Polynomial.derivative P) =
        6 * L * Q₃ + 6 * L ^ 2 * Polynomial.derivative Q₃ +
          L ^ 3 * Polynomial.derivative (Polynomial.derivative Q₃) := by
      rw [hder1, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_mul, Polynomial.derivative_ofNat, Polynomial.derivative_pow,
        Polynomial.derivative_pow, hL_deriv]
      simp only [Nat.cast_ofNat, map_ofNat]; ring
    have hder3 : Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P)) =
        6 * Q₃ + 18 * L * Polynomial.derivative Q₃ +
          9 * L ^ 2 * Polynomial.derivative (Polynomial.derivative Q₃) +
          L ^ 3 * Polynomial.derivative (Polynomial.derivative (Polynomial.derivative Q₃)) := by
      rw [hder2, Polynomial.derivative_add, Polynomial.derivative_add,
        Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
        Polynomial.derivative_pow, Polynomial.derivative_pow, hL_deriv]
      simp only [Nat.cast_ofNat, map_ofNat]; ring
    have hev := congrArg (Polynomial.eval ζ) hder3
    rw [hd3] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, hL_eval, zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : 3 ≠ 0),
      mul_zero, zero_mul, add_zero] at hev
    have : (6 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hev.symm).resolve_left this
  obtain ⟨Q₄, hQ3⟩ := Polynomial.dvd_iff_isRoot.mpr hQ3_root
  exact ⟨Q₄, by rw [hP3, hQ3]; ring⟩

/-- Complex root of unity `exp(2πi a / b)` associated to a reduced Farey pair `(a, b)`. -/
noncomputable def fareyRoot (p : ℕ × ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) / (p.2 : ℂ))

theorem fareyRoot_ne_zero (p : ℕ × ℕ) : fareyRoot p ≠ 0 :=
  Complex.exp_ne_zero _

/-- Distinct Farey pairs in `fareyPairs n` give distinct complex roots of unity. -/
theorem fareyRoot_injOn (n : ℕ) : Set.InjOn fareyRoot (fareyPairs n : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  rcases p with ⟨a₁, b₁⟩
  rcases q with ⟨a₂, b₂⟩
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have ha1_pos : 1 ≤ a₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1).1
  have hb1_pos : 1 ≤ b₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).2).1
  have hab1_le : a₁ ≤ b₁ := hp'.2.1
  have hcop1 : Nat.Coprime a₁ b₁ := hp'.2.2
  have ha2_pos : 1 ≤ a₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp hq'.1).1).1
  have hb2_pos : 1 ≤ b₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp hq'.1).2).1
  have hab2_le : a₂ ≤ b₂ := hq'.2.1
  have hcop2 : Nat.Coprime a₂ b₂ := hq'.2.2
  unfold fareyRoot at heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hb1C : (b₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb2C : (b₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hratC : (a₁ : ℂ) / (b₁ : ℂ) - (a₂ : ℂ) / (b₂ : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    have : 2 * ↑Real.pi * Complex.I * ((a₁ : ℂ) / (b₁ : ℂ) - (a₂ : ℂ) / (b₂ : ℂ)) =
        2 * ↑Real.pi * Complex.I * (a₁ : ℂ) / (b₁ : ℂ) -
          2 * ↑Real.pi * Complex.I * (a₂ : ℂ) / (b₂ : ℂ) := by ring
    rw [this, hk]; ring
  have hratR : (a₁ : ℝ) / (b₁ : ℝ) - (a₂ : ℝ) / (b₂ : ℝ) = (k : ℝ) := by
    have := congrArg Complex.re hratC
    simpa [← Complex.ofReal_div, ← Complex.ofReal_sub, ← Complex.ofReal_intCast] using this
  have h1_lo : (0 : ℝ) < (a₁ : ℝ) / (b₁ : ℝ) := by
    have : (0 : ℝ) < a₁ := by exact_mod_cast ha1_pos
    have : (0 : ℝ) < b₁ := by exact_mod_cast hb1_pos
    positivity
  have h1_hi : (a₁ : ℝ) / (b₁ : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hb1_pos)]; exact_mod_cast hab1_le
  have h2_lo : (0 : ℝ) < (a₂ : ℝ) / (b₂ : ℝ) := by
    have : (0 : ℝ) < a₂ := by exact_mod_cast ha2_pos
    have : (0 : ℝ) < b₂ := by exact_mod_cast hb2_pos
    positivity
  have h2_hi : (a₂ : ℝ) / (b₂ : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hb2_pos)]; exact_mod_cast hab2_le
  have hk0 : k = 0 := by
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
    have hk_lt : (k : ℝ) < 1 := by linarith
    have hki1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hki2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  rw [hk0, Int.cast_zero, sub_eq_zero] at hratR
  have hcrossR : (a₁ : ℝ) * (b₂ : ℝ) = (a₂ : ℝ) * (b₁ : ℝ) := by
    have hb1R : (b₁ : ℝ) ≠ 0 := by exact_mod_cast (show b₁ ≠ 0 by omega)
    have hb2R : (b₂ : ℝ) ≠ 0 := by exact_mod_cast (show b₂ ≠ 0 by omega)
    exact (div_eq_div_iff hb1R hb2R).mp hratR
  have hcross : a₁ * b₂ = a₂ * b₁ := by exact_mod_cast hcrossR
  have hb1_dvd_b2 : b₁ ∣ b₂ := by
    have hdvd : b₁ ∣ a₁ * b₂ := ⟨a₂, by linarith⟩
    exact hcop1.symm.dvd_of_dvd_mul_left hdvd
  have hb2_dvd_b1 : b₂ ∣ b₁ := by
    have hdvd : b₂ ∣ a₂ * b₁ := ⟨a₁, by linarith⟩
    exact hcop2.symm.dvd_of_dvd_mul_left hdvd
  have hb_eq : b₁ = b₂ := Nat.dvd_antisymm hb1_dvd_b2 hb2_dvd_b1
  subst hb_eq
  have ha_eq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right (by omega) hcross
  subst ha_eq
  rfl

/-- **Farey Multiplicity-4 Degree Lower Bound (`94W §6`):**
Any nonzero polynomial `P : Polynomial ℂ` whose Euler derivatives of orders `0, 1, 2, 3` vanish
at every Farey root `fareyRoot p` (`p ∈ fareyPairs n`) satisfies `4 * |fareyPairs n| ≤ P.natDegree`,
and in particular `(n + 1)² < P.natDegree` for all `n ≥ 142`. -/
theorem farey_mult4_natDegree_ge {n : ℕ} (P : Polynomial ℂ) (hP : P ≠ 0)
    (hvan : ∀ p ∈ fareyPairs n,
      P.eval (fareyRoot p) = 0 ∧
      (eulerOp P).eval (fareyRoot p) = 0 ∧
      (eulerOp (eulerOp P)).eval (fareyRoot p) = 0 ∧
      (eulerOp (eulerOp (eulerOp P))).eval (fareyRoot p) = 0) :
    4 * (fareyPairs n).card ≤ P.natDegree := by
  have hdvd_single : ∀ p ∈ fareyPairs n, (Polynomial.X - Polynomial.C (fareyRoot p)) ^ 4 ∣ P := by
    intro p hp
    obtain ⟨h0, h1, h2, h3⟩ := hvan p hp
    exact pow_four_dvd_of_eulerOp_zero P (fareyRoot_ne_zero p) h0 h1 h2 h3
  have hprod_dvd : ∀ S : Finset (ℕ × ℕ), S ⊆ fareyPairs n →
      (∏ p ∈ S, (Polynomial.X - Polynomial.C (fareyRoot p)) ^ 4) ∣ P := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert p S hp_not ih =>
      intro hsub
      rw [Finset.prod_insert hp_not]
      have hp_mem : p ∈ fareyPairs n := hsub (Finset.mem_insert_self p S)
      have hS_sub : S ⊆ fareyPairs n := Finset.Subset.trans (Finset.subset_insert p S) hsub
      have h1 : (Polynomial.X - Polynomial.C (fareyRoot p)) ^ 4 ∣ P := hdvd_single p hp_mem
      have h2 : (∏ q ∈ S, (Polynomial.X - Polynomial.C (fareyRoot q)) ^ 4) ∣ P := ih hS_sub
      have hcop : IsCoprime ((Polynomial.X - Polynomial.C (fareyRoot p)) ^ 4)
          (∏ q ∈ S, (Polynomial.X - Polynomial.C (fareyRoot q)) ^ 4) := by
        refine IsCoprime.prod_right fun q hq => ?_
        have hne : fareyRoot p ≠ fareyRoot q := by
          intro heq
          have hpq := fareyRoot_injOn n hp_mem (hS_sub hq) heq
          exact hp_not (hpq ▸ hq)
        have hunit : IsUnit (fareyRoot p - fareyRoot q) :=
          isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
        exact ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub hunit).pow_left).pow_right
      exact hcop.mul_dvd h1 h2
  have hdvd := hprod_dvd (fareyPairs n) (Finset.Subset.refl _)
  have hmonic : (∏ p ∈ fareyPairs n, (Polynomial.X - Polynomial.C (fareyRoot p)) ^ 4).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun p _ => (Polynomial.monic_X_sub_C _).pow 4
  have hdeg_prod : (∏ p ∈ fareyPairs n, (Polynomial.X - Polynomial.C (fareyRoot p)) ^ 4).natDegree =
      4 * (fareyPairs n).card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun p _ => (Polynomial.monic_X_sub_C _).pow 4)]
    have hterm : ∀ p : ℕ × ℕ, ((Polynomial.X - Polynomial.C (fareyRoot p)) ^ 4).natDegree = 4 := by
      intro p
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    simp_rw [hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hdeg_prod]
  exact Polynomial.natDegree_le_of_dvd hdvd hP

theorem farey_mult4_natDegree_gt_sq {n : ℕ} (hn : 142 ≤ n) (P : Polynomial ℂ) (hP : P ≠ 0)
    (hvan : ∀ p ∈ fareyPairs n,
      P.eval (fareyRoot p) = 0 ∧
      (eulerOp P).eval (fareyRoot p) = 0 ∧
      (eulerOp (eulerOp P)).eval (fareyRoot p) = 0 ∧
      (eulerOp (eulerOp (eulerOp P))).eval (fareyRoot p) = 0) :
    (n + 1) ^ 2 < P.natDegree :=
  lt_of_lt_of_le (four_mul_fareyPairs_gt_sq n hn) (farey_mult4_natDegree_ge P hP hvan)

/-! ### 5B. Isotropic-Frame / John-Position Halfspace Obstruction (`94W §6`) -/

/-- **Isotropic-Frame Halfspace Obstruction (`94W §6`):**
Given unit vectors `u_1, ..., u_m ∈ ℝ^r` in isotropic position (`∑_i ⟨u_i, v⟩² = (m/r) ‖v‖²`)
and a finite ensemble of `C ≥ 1` columns realizing strict signs `χ_c ∈ {0, 1}^m` of weight `w`
(`1 ≤ w ≤ m / 2`) with uniform single-position and ordered distinct-pair incidences,
`r² ≥ w (m - 1) / (m - w) ≥ w`. -/
theorem isotropic_halfspace_obstruction {r m w C : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) (hwm : 2 * w ≤ m) (hC : 1 ≤ C)
    (u : Fin m → (Fin r → ℝ))
    (hunit : ∀ i : Fin m, ∑ k : Fin r, (u i k) ^ 2 = 1)
    (hiso : ∀ y : Fin r → ℝ,
      ∑ i : Fin m, (∑ k : Fin r, u i k * y k) ^ 2 = ((m : ℝ) / (r : ℝ)) * ∑ k : Fin r, (y k) ^ 2)
    (χ : Fin C → (Fin m → Bool)) (v : Fin C → (Fin r → ℝ))
    (hreal : ∀ (c : Fin C) (i : Fin m),
      (χ c i = true → 0 < ∑ k : Fin r, u i k * v c k) ∧
      (χ c i = false → ∑ k : Fin r, u i k * v c k < 0))
    (hsingle : ∀ i : Fin m,
      ((Finset.univ.filter (fun c : Fin C => χ c i = true)).card : ℝ) / (C : ℝ) =
        (w : ℝ) / (m : ℝ))
    (hpair : ∀ i j : Fin m, i ≠ j →
      ((Finset.univ.filter (fun c : Fin C => χ c i = true ∧ χ c j = true)).card : ℝ) / (C : ℝ) =
        ((w : ℝ) * ((w : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1))) :
    (w : ℝ) ≤ (w : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) - (w : ℝ)) ∧
      (w : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) - (w : ℝ)) ≤ (r : ℝ) ^ 2 := by
  have hm2 : 2 ≤ m := by omega
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast hw
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast hC
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hmw_pos : (0 : ℝ) < (m : ℝ) - (w : ℝ) := by
    have h2wm : 2 * (w : ℝ) ≤ (m : ℝ) := by exact_mod_cast hwm
    linarith
  set p : ℝ := (w : ℝ) / (m : ℝ)
  have hp_pos : 0 < p := by positivity
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    have : 2 * (w : ℝ) ≤ (m : ℝ) := by exact_mod_cast hwm
    linarith
  have h1p_pos : 0 < 1 - p := by linarith
  -- Centered sign entries a c i = 1_{χ c i} - p
  let a : Fin C → Fin m → ℝ := fun c i => bitInd (χ c i) - p
  -- Step 1: Pointwise lower bound ‖∑_i a c i • u i‖² ≥ (p * m / r)² for every column c
  have hcol_lb : ∀ c : Fin C,
      (p * (m : ℝ) / (r : ℝ)) ^ 2 ≤
        ∑ k : Fin r, (∑ i : Fin m, a c i * u i k) ^ 2 := by
    intro c
    -- Show v c ≠ 0 since m ≥ 2 and every ⟨u_i, v_c⟩ ≠ 0
    have hv_norm_pos : 0 < ∑ k : Fin r, (v c k) ^ 2 := by
      let i₀ : Fin m := ⟨0, by omega⟩
      have hdot_ne : ∑ k : Fin r, u i₀ k * v c k ≠ 0 := by
        cases hχ : χ c i₀
        · exact ((hreal c i₀).2 hχ).ne
        · exact ((hreal c i₀).1 hχ).ne'
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r)) (u i₀) (v c)
      rw [hunit i₀, one_mul] at hcs
      have hpos : 0 < (∑ k : Fin r, u i₀ k * v c k) ^ 2 := sq_pos_of_ne_zero hdot_ne
      linarith
    set nv : ℝ := Real.sqrt (∑ k : Fin r, (v c k) ^ 2)
    have hnv_pos : 0 < nv := Real.sqrt_pos.mpr hv_norm_pos
    let vh : Fin r → ℝ := fun k => v c k / nv
    have hvh_norm : ∑ k : Fin r, (vh k) ^ 2 = 1 := by
      dsimp only [vh]
      simp_rw [div_pow, ← Finset.sum_div]
      rw [Real.sq_sqrt hv_norm_pos.le, div_self hv_norm_pos.ne']
    have hterm_ge : ∀ i : Fin m,
        p * (∑ k : Fin r, u i k * vh k) ^ 2 ≤ a c i * (∑ k : Fin r, u i k * vh k) := by
      intro i
      set t : ℝ := ∑ k : Fin r, u i k * vh k
      have ht_abs : |t| ≤ 1 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r)) (u i) vh
        rw [hunit i, hvh_norm, mul_one] at hcs
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt hcs).trans_eq Real.sqrt_one
      have ht_eq : t = (∑ k : Fin r, u i k * v c k) / nv := by
        dsimp only [t, vh]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by ring
      cases hχ : χ c i
      · have ht_neg : t < 0 := by rw [ht_eq]; exact div_neg_of_neg_of_pos ((hreal c i).2 hχ) hnv_pos
        have ha_eq : a c i = -p := by simp [a, hχ, bitInd]
        rw [ha_eq]
        have hnt_le1 : -t ≤ 1 := by
          rw [abs_of_neg ht_neg] at ht_abs; exact ht_abs
        have hsq_le : t ^ 2 ≤ -t := by nlinarith
        nlinarith
      · have ht_pos : 0 < t := by rw [ht_eq]; exact div_pos ((hreal c i).1 hχ) hnv_pos
        have ha_eq : a c i = 1 - p := by simp [a, hχ, bitInd]
        rw [ha_eq]
        have ht_le1 : t ≤ 1 := by
          rw [abs_of_pos ht_pos] at ht_abs; exact ht_abs
        have hsq_le : t ^ 2 ≤ t := by nlinarith
        nlinarith
    have hdot_ge : p * (m : ℝ) / (r : ℝ) ≤ ∑ k : Fin r, (∑ i : Fin m, a c i * u i k) * vh k := by
      have hswap : ∑ k : Fin r, (∑ i : Fin m, a c i * u i k) * vh k =
          ∑ i : Fin m, a c i * (∑ k : Fin r, u i k * vh k) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      rw [hswap]
      calc
        p * (m : ℝ) / (r : ℝ)
          = p * (((m : ℝ) / (r : ℝ)) * ∑ k : Fin r, (vh k) ^ 2) := by rw [hvh_norm, mul_one]; ring
        _ = p * ∑ i : Fin m, (∑ k : Fin r, u i k * vh k) ^ 2 := by rw [← hiso vh]
        _ = ∑ i : Fin m, p * (∑ k : Fin r, u i k * vh k) ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin m, a c i * (∑ k : Fin r, u i k * vh k) := Finset.sum_le_sum fun i _ => hterm_ge i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
      (fun k => ∑ i : Fin m, a c i * u i k) vh
    rw [hvh_norm, mul_one] at hcs
    exact (pow_le_pow_left₀ (by positivity) hdot_ge 2).trans hcs
  -- Step 2: Average squared norm over c : Fin C
  have hcov_diag : ∀ i : Fin m,
      (∑ c : Fin C, (a c i) ^ 2) / (C : ℝ) = p * (1 - p) := by
    intro i
    have hsum1 : ∑ c : Fin C, bitInd (χ c i) =
        ((Finset.univ.filter (fun c : Fin C => χ c i = true)).card : ℝ) := by
      unfold bitInd; rw [Finset.sum_boole]
    have hsq : ∀ c : Fin C, (a c i) ^ 2 = (1 - 2 * p) * bitInd (χ c i) + p ^ 2 := by
      intro c; dsimp only [a]
      cases χ c i
      · simp [bitInd]
      · simp [bitInd]; ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_assoc, hsingle i]
    have hCp : (C : ℝ) * (p ^ 2 / (C : ℝ)) = p ^ 2 := mul_div_cancel₀ _ hC_pos.ne'
    rw [hCp]
    change (1 - 2 * p) * p + p ^ 2 = p * (1 - p)
    ring
  have hcov_off : ∀ i j : Fin m, i ≠ j →
      (∑ c : Fin C, a c i * a c j) / (C : ℝ) = -(p * (1 - p) / ((m : ℝ) - 1)) := by
    intro i j hij
    have hsum_i : ∑ c : Fin C, bitInd (χ c i) =
        ((Finset.univ.filter (fun c : Fin C => χ c i = true)).card : ℝ) := by
      unfold bitInd; rw [Finset.sum_boole]
    have hsum_j : ∑ c : Fin C, bitInd (χ c j) =
        ((Finset.univ.filter (fun c : Fin C => χ c j = true)).card : ℝ) := by
      unfold bitInd; rw [Finset.sum_boole]
    have hsum_ij : ∑ c : Fin C, bitInd (χ c i) * bitInd (χ c j) =
        ((Finset.univ.filter (fun c : Fin C => χ c i = true ∧ χ c j = true)).card : ℝ) := by
      have hprod : ∀ c : Fin C, bitInd (χ c i) * bitInd (χ c j) =
          if χ c i = true ∧ χ c j = true then (1 : ℝ) else 0 := by
        intro c; cases χ c i <;> cases χ c j <;> simp [bitInd]
      simp_rw [hprod, Finset.sum_boole]
    have hexp : ∀ c : Fin C, a c i * a c j =
        bitInd (χ c i) * bitInd (χ c j) - p * bitInd (χ c i) - p * bitInd (χ c j) + p ^ 2 := by
      intro c; dsimp only [a]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_ij, hsum_i, hsum_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [add_div, sub_div, sub_div, hpair i j hij,
      mul_div_assoc p _ _, hsingle i, mul_div_assoc p _ _, hsingle j,
      mul_div_cancel_left₀ _ hC_pos.ne']
    dsimp only [p]
    field_simp [hm_pos.ne', hm1_pos.ne']
    ring
  have havg_ub : (∑ c : Fin C, ∑ k : Fin r, (∑ i : Fin m, a c i * u i k) ^ 2) / (C : ℝ) ≤
      p * (1 - p) * (m : ℝ) ^ 2 / ((m : ℝ) - 1) := by
    have hexpand :
        (∑ c : Fin C, ∑ k : Fin r, (∑ i : Fin m, a c i * u i k) ^ 2) / (C : ℝ) =
          ∑ i : Fin m, ∑ j : Fin m,
            ((∑ c : Fin C, a c i * a c j) / (C : ℝ)) * (∑ k : Fin r, u i k * u j k) := by
      have hinner : ∀ c : Fin C,
          ∑ k : Fin r, (∑ i : Fin m, a c i * u i k) ^ 2 =
            ∑ i : Fin m, ∑ j : Fin m, (a c i * a c j) * (∑ k : Fin r, u i k * u j k) := by
        intro c
        have h1 : ∀ k : Fin r, (∑ i : Fin m, a c i * u i k) ^ 2 =
            ∑ i : Fin m, ∑ j : Fin m, (a c i * a c j) * (u i k * u j k) := by
          intro k
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
      simp_rw [hinner]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, div_mul_eq_mul_div]
    rw [hexpand]
    have hsplit : ∀ i j : Fin m,
        ((∑ c : Fin C, a c i * a c j) / (C : ℝ)) * (∑ k : Fin r, u i k * u j k) =
          (if i = j then (p * (1 - p) * (m : ℝ) / ((m : ℝ) - 1)) * (∑ k : Fin r, u i k * u j k)
           else 0) -
          (p * (1 - p) / ((m : ℝ) - 1)) * (∑ k : Fin r, u i k * u j k) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have hsq_eq : ∑ c : Fin C, a c i * a c i = ∑ c : Fin C, (a c i) ^ 2 :=
          Finset.sum_congr rfl fun c _ => (sq _).symm
        rw [hsq_eq, hcov_diag i]
        simp only [↓reduceIte]
        field_simp [hm1_pos.ne']
      · rw [hcov_off i j hij]
        simp only [hij, ↓reduceIte, zero_sub]
        ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hdiag_sum :
        ∑ i : Fin m, ∑ j : Fin m,
          (if i = j then (p * (1 - p) * (m : ℝ) / ((m : ℝ) - 1)) * (∑ k : Fin r, u i k * u j k)
           else 0) =
          p * (1 - p) * (m : ℝ) ^ 2 / ((m : ℝ) - 1) := by
      have h1 : ∀ i : Fin m,
          ∑ j : Fin m,
            (if i = j then (p * (1 - p) * (m : ℝ) / ((m : ℝ) - 1)) * (∑ k : Fin r, u i k * u j k)
             else 0) =
            p * (1 - p) * (m : ℝ) / ((m : ℝ) - 1) := by
        intro i
        rw [Finset.sum_ite_eq Finset.univ i]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hu : ∑ k : Fin r, u i k * u i k = 1 := by
          simpa [sq] using hunit i
        rw [hu, mul_one]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hoff_nonneg :
        0 ≤ ∑ i : Fin m, ∑ j : Fin m,
          (p * (1 - p) / ((m : ℝ) - 1)) * (∑ k : Fin r, u i k * u j k) := by
      have hnorm : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin r, u i k * u j k =
          ∑ k : Fin r, (∑ i : Fin m, u i k) ^ 2 := by
        calc
          ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin r, u i k * u j k
            = ∑ i : Fin m, ∑ k : Fin r, ∑ j : Fin m, u i k * u j k :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin r, ∑ i : Fin m, ∑ j : Fin m, u i k * u j k := Finset.sum_comm
          _ = ∑ k : Fin r, (∑ i : Fin m, u i k) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      simp_rw [← Finset.mul_sum, hnorm]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => sq_nonneg _)
    linarith
  -- Step 3: Combine lower and upper bounds and solve for r²
  have havg_lb : (p * (m : ℝ) / (r : ℝ)) ^ 2 ≤
      (∑ c : Fin C, ∑ k : Fin r, (∑ i : Fin m, a c i * u i k) ^ 2) / (C : ℝ) := by
    rw [le_div_iff₀ hC_pos]
    calc
      (p * (m : ℝ) / (r : ℝ)) ^ 2 * (C : ℝ)
        = ∑ _c : Fin C, (p * (m : ℝ) / (r : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ c : Fin C, ∑ k : Fin r, (∑ i : Fin m, a c i * u i k) ^ 2 :=
          Finset.sum_le_sum fun c _ => hcol_lb c
  have hcomb : (p * (m : ℝ) / (r : ℝ)) ^ 2 ≤ p * (1 - p) * (m : ℝ) ^ 2 / ((m : ℝ) - 1) :=
    havg_lb.trans havg_ub
  constructor
  · rw [le_div_iff₀ hmw_pos]
    have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    nlinarith
  · rw [div_le_iff₀ hmw_pos]
    have hclear : (p * (m : ℝ)) ^ 2 * ((m : ℝ) - 1) ≤ p * (1 - p) * (m : ℝ) ^ 2 * (r : ℝ) ^ 2 := by
      have h1 := (div_le_div_iff₀ (sq_pos_of_pos hr_pos) hm1_pos).mp (by
        rwa [div_pow] at hcomb)
      linarith
    have hpm : p * (m : ℝ) = (w : ℝ) := by dsimp only [p]; field_simp [hm_pos.ne']
    have h1pm : (1 - p) * (m : ℝ) = (m : ℝ) - (w : ℝ) := by
      dsimp only [p]; field_simp [hm_pos.ne']
    have hfact : p * (1 - p) * (m : ℝ) ^ 2 = (w : ℝ) * ((m : ℝ) - (w : ℝ)) := by
      calc
        p * (1 - p) * (m : ℝ) ^ 2 = (p * (m : ℝ)) * ((1 - p) * (m : ℝ)) := by ring
        _ = (w : ℝ) * ((m : ℝ) - (w : ℝ)) := by rw [hpm, h1pm]
    rw [hpm, hfact] at hclear
    nlinarith [hw_pos]

/-- Matrix Determinant Lemma (`94W §6`): `det(1 + vecMulVec u v) = 1 + dotProduct v u`,
proved directly from Mathlib's Weinstein–Aronszajn identity `Matrix.det_one_add_mul_comm`. -/
theorem det_one_add_vecMulVec {r : ℕ} (u v : Fin r → ℝ) :
    (1 + Matrix.vecMulVec u v).det = 1 + dotProduct v u := by
  let A : Matrix (Fin r) (Fin 1) ℝ := Matrix.of fun i _ => u i
  let B : Matrix (Fin 1) (Fin r) ℝ := Matrix.of fun _ j => v j
  have hAB : A * B = Matrix.vecMulVec u v := by
    ext i j
    simp [A, B, Matrix.mul_apply, Matrix.vecMulVec]
  have hBA : B * A = Matrix.of (fun (_ _ : Fin 1) => dotProduct v u) := by
    ext i j
    simp [A, B, Matrix.mul_apply, dotProduct]
  rw [← hAB, Matrix.det_one_add_mul_comm, hBA, Matrix.det_fin_one]
  simp

/-- Exact rank-one determinant derivative (`94W §6`): for any positive definite (hence invertible)
matrix `A` and vector `v`, `d/dt det(A + t v vᵀ)|_{t=0} = det(A) * (vᵀ A⁻¹ v)`. -/
theorem hasDerivAt_det_add_rankOne {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosDef) (v : Fin r → ℝ) :
    HasDerivAt (fun t : ℝ => (A + t • Matrix.vecMulVec v v).det)
      (A.det * dotProduct v (A⁻¹.mulVec v)) 0 := by
  have hdet_pos : 0 < A.det := hA.det_pos
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet_pos.ne')
  have hformula : ∀ t : ℝ, (A + t • Matrix.vecMulVec v v).det =
      A.det * (1 + t * dotProduct v (A⁻¹.mulVec v)) := by
    intro t
    have hfac : A + t • Matrix.vecMulVec v v =
        A * (1 + Matrix.vecMulVec (t • A⁻¹.mulVec v) v) := by
      rw [Matrix.mul_add, Matrix.mul_one]
      congr 1
      ext i j
      simp only [Matrix.smul_apply, Matrix.vecMulVec, Matrix.of_apply, smul_eq_mul,
        Matrix.mul_apply, Pi.smul_apply]
      have hmul_assoc : ∑ k : Fin r, A i k * (t * (A⁻¹.mulVec v) k * v j) =
          t * (A.mulVec (A⁻¹.mulVec v)) i * v j := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmul_assoc, Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]
      ring
    rw [hfac, Matrix.det_mul, det_one_add_vecMulVec]
    congr 1
    simp [dotProduct_smul, smul_eq_mul]
  have hlin : HasDerivAt (fun t : ℝ => A.det * (1 + t * dotProduct v (A⁻¹.mulVec v)))
      (A.det * dotProduct v (A⁻¹.mulVec v)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t * dotProduct v (A⁻¹.mulVec v))
        (dotProduct v (A⁻¹.mulVec v)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (dotProduct v (A⁻¹.mulVec v))
    simpa using (h1.const_add 1).const_mul A.det
  exact hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall hformula)

/-- **John-Position / Forster–Barthe Transformation from Stationarity (`94W §6`):**
Given `v_1, ..., v_m ∈ ℝ^r` (`1 ≤ r`, `1 ≤ m`) and positive weights `wt_i > 0` such that
`A = ∑_i wt_i v_i v_iᵀ` is positive definite and all stationary derivatives
`wt_i (v_iᵀ A⁻¹ v_i)` are equal, there exists an invertible symmetric matrix `T` with
`Tᵀ T = A⁻¹` such that the transformed rows `u_i = √(m wt_i / r) T v_i` are UNIT vectors in
ISOTROPIC position (`∑_i ⟨u_i, y⟩² = (m/r) ‖y‖²`) and preserve ALL strict inner-product signs
with transformed columns `T⁻¹ x`. -/
theorem john_position_from_stationarity {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (v : Fin m → (Fin r → ℝ)) (wt : Fin m → ℝ) (hwt : ∀ i, 0 < wt i)
    (hA : (∑ i : Fin m, wt i • Matrix.vecMulVec (v i) (v i)).PosDef)
    (hstat : ∃ c : ℝ, ∀ i : Fin m,
      wt i * dotProduct (v i)
        ((∑ j : Fin m, wt j • Matrix.vecMulVec (v j) (v j))⁻¹.mulVec (v i)) = c) :
    ∃ (T : Matrix (Fin r) (Fin r) ℝ) (u : Fin m → (Fin r → ℝ)),
      Tᵀ = T ∧
      T * T = (∑ i : Fin m, wt i • Matrix.vecMulVec (v i) (v i))⁻¹ ∧
      (∀ i : Fin m, ∑ k : Fin r, (u i k) ^ 2 = 1) ∧
      (∀ y : Fin r → ℝ,
        ∑ i : Fin m, (∑ k : Fin r, u i k * y k) ^ 2 = ((m : ℝ) / (r : ℝ)) * ∑ k : Fin r, (y k) ^ 2) ∧
      (∀ (i : Fin m) (x : Fin r → ℝ),
        dotProduct (u i) (T⁻¹.mulVec x) =
          Real.sqrt ((m : ℝ) * wt i / (r : ℝ)) * dotProduct (v i) x) := by
  set A : Matrix (Fin r) (Fin r) ℝ := ∑ i : Fin m, wt i • Matrix.vecMulVec (v i) (v i)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hdetA : 0 < A.det := hA.det_pos
  have hAinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdetA.ne')
  have hA_mul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdetA.ne')
  have hAinv_pd : A⁻¹.PosDef := hA.inv
  have hAinv_symm : A⁻¹ᵀ = A⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hAinv_pd.isHermitian
  -- Step 1: Trace sum identity ∑_i wt_i (v_iᵀ A⁻¹ v_i) = r
  have htrace_sum : ∑ i : Fin m, wt i * dotProduct (v i) (A⁻¹.mulVec (v i)) = (r : ℝ) := by
    have hterm : ∀ i : Fin m,
        wt i * dotProduct (v i) (A⁻¹.mulVec (v i)) =
          (A⁻¹ * (wt i • Matrix.vecMulVec (v i) (v i))).trace := by
      intro i
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.vecMulVec, Matrix.of_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have hsym : A⁻¹ l k = A⁻¹ k l := congrFun (congrFun hAinv_symm k) l
      rw [hsym]; ring
    simp_rw [hterm, ← Matrix.trace_sum, ← Finset.mul_sum]
    change (A⁻¹ * A).trace = (r : ℝ)
    rw [hAinv_mul, Matrix.trace_one, Fintype.card_fin]
  -- Hence the common stationary value is r / m
  obtain ⟨c, hc⟩ := hstat
  have hc_eq : c = (r : ℝ) / (m : ℝ) := by
    have hsum : ∑ i : Fin m, wt i * dotProduct (v i) (A⁻¹.mulVec (v i)) = (m : ℝ) * c := by
      simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum] at htrace_sum
    field_simp [hm_pos.ne']
    linarith
  have hquad_eq : ∀ i : Fin m, wt i * dotProduct (v i) (A⁻¹.mulVec (v i)) = (r : ℝ) / (m : ℝ) :=
    fun i => (hc i).trans hc_eq
  -- Step 2: Construct symmetric positive definite square root T of A⁻¹ via spectral theorem
  have hH : A⁻¹.IsHermitian := hAinv_pd.isHermitian
  set Q : Matrix (Fin r) (Fin r) ℝ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  have hQQt : Q * Qᵀ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hQtQ : Qᵀ * Q = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hspec : A⁻¹ = Q * Matrix.diagonal hH.eigenvalues * Qᵀ := by
    have := hH.spectral_theorem
    simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  have heig_pos : ∀ k : Fin r, 0 < hH.eigenvalues k := hAinv_pd.eigenvalues_pos
  set D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun k => Real.sqrt (hH.eigenvalues k))
  set T : Matrix (Fin r) (Fin r) ℝ := Q * D * Qᵀ
  have hT_symm : Tᵀ = T := by
    dsimp only [T, D]
    simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hT_sq : T * T = A⁻¹ := by
    calc
      T * T = Q * D * (Qᵀ * Q) * D * Qᵀ := by dsimp only [T]; simp only [Matrix.mul_assoc]
      _ = Q * (D * D) * Qᵀ := by rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal hH.eigenvalues * Qᵀ := by
          congr 2
          dsimp only [D]
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext k
          exact Real.mul_self_sqrt (heig_pos k).le
      _ = A⁻¹ := hspec.symm
  have hdetT_ne : T.det ≠ 0 := by
    intro h0
    have hsq0 : A⁻¹.det = 0 := by rw [← hT_sq, Matrix.det_mul, h0, zero_mul]
    exact hAinv_pd.det_pos.ne' hsq0
  have hT_mul_Tinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hdetT_ne)
  have hT_A_T : T * A * T = 1 := by
    have hAT : A * (T * T) = 1 := by rw [hT_sq]; exact hA_mul_inv
    have h1 : T * A * T * T = T := by
      calc
        T * A * T * T = T * (A * (T * T)) := by simp only [Matrix.mul_assoc]
        _ = T * 1 := by rw [hAT]
        _ = T := Matrix.mul_one T
    calc
      T * A * T = T * A * T * (T * T⁻¹) := by rw [hT_mul_Tinv, Matrix.mul_one]
      _ = (T * A * T * T) * T⁻¹ := by simp only [Matrix.mul_assoc]
      _ = T * T⁻¹ := by rw [h1]
      _ = 1 := hT_mul_Tinv
  -- Self-adjointness of symmetric T: (T *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (T *ᵥ y)
  have hT_adj : ∀ x y : Fin r → ℝ, dotProduct (T.mulVec x) y = dotProduct x (T.mulVec y) := by
    intro x y
    calc
      dotProduct (T.mulVec x) y = dotProduct y (T.mulVec x) := dotProduct_comm _ _
      _ = dotProduct (Matrix.vecMul y T) x := Matrix.dotProduct_mulVec y T x
      _ = dotProduct (Tᵀ.mulVec y) x := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (T.mulVec y) x := by rw [hT_symm]
      _ = dotProduct x (T.mulVec y) := dotProduct_comm _ _
  -- Step 3: Define u_i = √(m wt_i / r) • T v_i and check all three properties
  let u : Fin m → (Fin r → ℝ) := fun i => Real.sqrt ((m : ℝ) * wt i / (r : ℝ)) • T.mulVec (v i)
  refine ⟨T, u, hT_symm, hT_sq, ?_, ?_, ?_⟩
  · -- Unit norm
    intro i
    have hdot : ∑ k : Fin r, (u i k) ^ 2 = dotProduct (u i) (u i) := by
      unfold dotProduct; exact Finset.sum_congr rfl fun k _ => sq _
    rw [hdot]
    dsimp only [u]
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt (by have := hwt i; positivity)]
    have hTdot : dotProduct (T.mulVec (v i)) (T.mulVec (v i)) =
        dotProduct (v i) (A⁻¹.mulVec (v i)) := by
      rw [hT_adj, Matrix.mulVec_mulVec, hT_sq]
    rw [hTdot]
    have hq := hquad_eq i
    have hrew : (m : ℝ) * wt i / (r : ℝ) * dotProduct (v i) (A⁻¹.mulVec (v i)) =
        ((m : ℝ) / (r : ℝ)) * (wt i * dotProduct (v i) (A⁻¹.mulVec (v i))) := by ring
    rw [hrew, hq]
    field_simp [hm_pos.ne', hr_pos.ne']
  · -- Isotropic position
    intro y
    have hterm : ∀ i : Fin m,
        (∑ k : Fin r, u i k * y k) ^ 2 =
          ((m : ℝ) / (r : ℝ)) * (wt i * (dotProduct (v i) (T.mulVec y)) ^ 2) := by
      intro i
      have hdot : ∑ k : Fin r, u i k * y k =
          Real.sqrt ((m : ℝ) * wt i / (r : ℝ)) * dotProduct (v i) (T.mulVec y) := by
        change dotProduct (Real.sqrt ((m : ℝ) * wt i / (r : ℝ)) • T.mulVec (v i)) y = _
        rw [smul_dotProduct, smul_eq_mul, hT_adj]
      rw [hdot, mul_pow, Real.sq_sqrt (by have := hwt i; positivity)]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hquad : ∑ i : Fin m, wt i * (dotProduct (v i) (T.mulVec y)) ^ 2 =
        dotProduct (T.mulVec y) (A.mulVec (T.mulVec y)) := by
      dsimp only [A]
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      have hvec : (Matrix.vecMulVec (v i) (v i)).mulVec (T.mulVec y) =
          dotProduct (v i) (T.mulVec y) • v i := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hvec, dotProduct_smul, smul_eq_mul, dotProduct_comm (T.mulVec y) (v i), sq]
    rw [hquad, hT_adj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT_A_T, Matrix.one_mulVec]
    unfold dotProduct
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  · -- Strict sign preservation
    intro i x
    dsimp only [u]
    rw [smul_dotProduct, smul_eq_mul, hT_adj, Matrix.mulVec_mulVec, hT_mul_Tinv, Matrix.one_mulVec]

/-! ### 5C. Four-Group Majority-Triple Uniformity, Single-Halfspace Gate & Residue-Annihilating SYM Gap -/

/-- Signed majority of three `± 1` integer inputs (`94W §6`). -/
def maj3Sign (a b c : ℤ) : ℤ :=
  if 0 < a + b + c then 1 else -1

/-- Sign encoding of a `Bool` in `ℤ`: `true ↦ 1`, `false ↦ -1`. -/
def boolSignInt (b : Bool) : ℤ := if b then 1 else -1

/-- The four majority functions `t₀, t₁, t₂, t₃ : Bool × Bool × Bool → ℤ`
with 0 negations or any 2 negations (`94W §6`). -/
def fourGroupMaj (i : Fin 4) (u : Bool × Bool × Bool) : ℤ :=
  let s1 := boolSignInt u.1
  let s2 := boolSignInt u.2.1
  let s3 := boolSignInt u.2.2
  match i with
  | ⟨0, _⟩ => maj3Sign s1 s2 s3
  | ⟨1, _⟩ => maj3Sign s1 (-s2) (-s3)
  | ⟨2, _⟩ => maj3Sign (-s1) s2 (-s3)
  | ⟨3, _⟩ => maj3Sign (-s1) (-s2) s3

theorem fourGroupMaj_mem_pm1 (i : Fin 4) (u : Bool × Bool × Bool) :
    fourGroupMaj i u = 1 ∨ fourGroupMaj i u = -1 := by
  fin_cases i <;> rcases u with ⟨a, b, c⟩ <;> cases a <;> cases b <;> cases c <;> decide

/-- Product of the four majority functions is `-1` on ALL 8 Boolean inputs (`94W §6`). -/
theorem fourGroupMaj_prod_eq_neg_one (u : Bool × Bool × Bool) :
    ∏ i : Fin 4, fourGroupMaj i u = -1 := by
  rcases u with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- Uniformity on the 8 tuples of product `-1` (`94W §6`): every `y : Fin 4 → ℤ` with
`y_i ∈ {-1, 1}` and `∏_i y_i = -1` is hit by a UNIQUE `u : Bool × Bool × Bool`. -/
theorem fourGroupMaj_uniform_neg_one (y : Fin 4 → ℤ)
    (hpm : ∀ i : Fin 4, y i = 1 ∨ y i = -1) (hprod : ∏ i : Fin 4, y i = -1) :
    ∃! u : Bool × Bool × Bool, ∀ i : Fin 4, fourGroupMaj i u = y i := by
  have h0 := hpm 0
  have h1 := hpm 1
  have h2 := hpm 2
  have h3 := hpm 3
  have hpr : y 0 * y 1 * y 2 * y 3 = -1 := by
    simpa [Fin.prod_univ_four, mul_assoc] using hprod
  -- Reduce to finite card=1 check over the 8 sign tuples of product -1
  have hcheck : ∀ (y0 y1 y2 y3 : ℤ),
      (y0 = 1 ∨ y0 = -1) → (y1 = 1 ∨ y1 = -1) → (y2 = 1 ∨ y2 = -1) → (y3 = 1 ∨ y3 = -1) →
      y0 * y1 * y2 * y3 = -1 →
      (Finset.univ.filter (fun u : Bool × Bool × Bool =>
        fourGroupMaj 0 u = y0 ∧ fourGroupMaj 1 u = y1 ∧
        fourGroupMaj 2 u = y2 ∧ fourGroupMaj 3 u = y3)).card = 1 := by
    intro y0 y1 y2 y3 hy0 hy1 hy2 hy3 hmul
    rcases hy0 with rfl | rfl <;> rcases hy1 with rfl | rfl <;>
      rcases hy2 with rfl | rfl <;> rcases hy3 with rfl | rfl <;>
      first | (exfalso; exact absurd hmul (by decide)) | decide
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (hcheck (y 0) (y 1) (y 2) (y 3) h0 h1 h2 h3 hpr)
  have hu_mem : u ∈ Finset.univ.filter (fun u : Bool × Bool × Bool =>
      fourGroupMaj 0 u = y 0 ∧ fourGroupMaj 1 u = y 1 ∧
      fourGroupMaj 2 u = y 2 ∧ fourGroupMaj 3 u = y 3) := by
    rw [hu_eq]; exact Finset.mem_singleton_self u
  have hu := (Finset.mem_filter.mp hu_mem).2
  refine ⟨u, fun i => by fin_cases i <;> tauto, fun u' hu' => ?_⟩
  have hu'_mem : u' ∈ Finset.univ.filter (fun u : Bool × Bool × Bool =>
      fourGroupMaj 0 u = y 0 ∧ fourGroupMaj 1 u = y 1 ∧
      fourGroupMaj 2 u = y 2 ∧ fourGroupMaj 3 u = y 3) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u', ⟨hu' 0, hu' 1, hu' 2, hu' 3⟩⟩
  rw [hu_eq] at hu'_mem
  exact Finset.mem_singleton.mp hu'_mem

/-- Independent triple uniformity (`94W §6`): for EVERY triple of distinct indices `i, j, k : Fin 4`
and EVERY `(y₁, y₂, y₃) ∈ {-1, 1}³`, there is a UNIQUE `u : Bool × Bool × Bool` matching them. -/
theorem fourGroupMaj_triple_uniform {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (y1 y2 y3 : ℤ) (hy1 : y1 = 1 ∨ y1 = -1) (hy2 : y2 = 1 ∨ y2 = -1) (hy3 : y3 = 1 ∨ y3 = -1) :
    ∃! u : Bool × Bool × Bool,
      fourGroupMaj i u = y1 ∧ fourGroupMaj j u = y2 ∧ fourGroupMaj k u = y3 := by
  -- Extend (y1, y2, y3) uniquely to a 4-tuple y of product -1
  let y : Fin 4 → ℤ := fun t =>
    if t = i then y1 else if t = j then y2 else if t = k then y3 else -(y1 * y2 * y3)
  have hy_pm1 : ∀ t : Fin 4, y t = 1 ∨ y t = -1 := by
    intro t
    dsimp only [y]
    split_ifs
    · exact hy1
    · exact hy2
    · exact hy3
    · rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl <;> rcases hy3 with rfl | rfl <;> decide
  have hy_prod : ∏ t : Fin 4, y t = -1 := by
    have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
    have hsub : ({i, j, k} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
          Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]
    have hcompl_card : (Finset.univ \ ({i, j, k} : Finset (Fin 4))).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, h4, hsub]
    obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp hcompl_card
    have hl_mem : l ∈ Finset.univ \ ({i, j, k} : Finset (Fin 4)) := by rw [hl_eq]; simp
    have hli : l ≠ i := fun h => (Finset.mem_sdiff.mp hl_mem).2 (by simp [h])
    have hlj : l ≠ j := fun h => (Finset.mem_sdiff.mp hl_mem).2 (by simp [h])
    have hlk : l ≠ k := fun h => (Finset.mem_sdiff.mp hl_mem).2 (by simp [h])
    have huniv : (Finset.univ : Finset (Fin 4)) = insert l {i, j, k} := by
      ext t
      by_cases ht : t ∈ ({i, j, k} : Finset (Fin 4))
      · simp [ht]
      · have hts : t ∈ Finset.univ \ ({i, j, k} : Finset (Fin 4)) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩
        rw [hl_eq, Finset.mem_singleton] at hts
        simp [hts]
    rw [huniv, Finset.prod_insert (by simp [hli, hlj, hlk]),
      Finset.prod_insert (by simp [hij, hik]), Finset.prod_insert (by simp [hjk]),
      Finset.prod_singleton]
    dsimp only [y]
    simp only [hli, hlj, hlk, hij.symm, hik.symm, hjk.symm, ↓reduceIte]
    rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl <;> rcases hy3 with rfl | rfl <;> norm_num
  obtain ⟨u, hu, huniq⟩ := fourGroupMaj_uniform_neg_one y hy_pm1 hy_prod
  refine ⟨u, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa [y] using hu i
    · simpa [y, hij.symm] using hu j
    · simpa [y, hik.symm, hjk.symm] using hu k
  · rintro u' ⟨h1', h2', h3'⟩
    refine huniq u' fun t => ?_
    dsimp only [y]
    by_cases hti : t = i
    · subst hti; simpa using h1'
    · by_cases htj : t = j
      · subst htj; simp only [hti, ↓reduceIte]; exact h2'
      · by_cases htk : t = k
        · subst htk; simp only [hti, htj, ↓reduceIte]; exact h3'
        · simp only [hti, htj, htk, ↓reduceIte]
          -- Unique remaining index t: forced by ∏ fourGroupMaj = -1
          have huniv : (Finset.univ : Finset (Fin 4)) = insert t {i, j, k} := by
            ext x
            have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
            have hsub : ({t, i, j, k} : Finset (Fin 4)).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [hti, htj, htk]),
                  Finset.card_insert_of_notMem (by simp [hij, hik]),
                  Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]
            have hfull : ({t, i, j, k} : Finset (Fin 4)) = Finset.univ :=
              Finset.eq_univ_of_card _ (by simpa using hsub)
            rw [← hfull]
          have hprod' := fourGroupMaj_prod_eq_neg_one u'
          rw [huniv, Finset.prod_insert (by simp [hti, htj, htk]),
            Finset.prod_insert (by simp [hij, hik]), Finset.prod_insert (by simp [hjk]),
            Finset.prod_singleton, h1', h2', h3'] at hprod'
          rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl <;> rcases hy3 with rfl | rfl <;>
            rcases fourGroupMaj_mem_pm1 t u' with ht | ht <;> simp_all

/-- Exact 4-group tie-probability difference formula (`94W §6`):
for `σ : Fin 4 → ℤ` in `{-1, 1}` and any bit tuple `b : Fin 4 → Bool`,
`P_mod(b) - P_ref(b) = -2^{-4} ∏_i σ_i (-1)^{b_i}`. -/
theorem fourGroupMaj_parity_prob_diff (σ : Fin 4 → ℤ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (b : Fin 4 → Bool) :
    (((Finset.univ.filter (fun u : Bool × Bool × Bool =>
        ∀ i : Fin 4, (0 < σ i * fourGroupMaj i u) ↔ b i = true)).card : ℝ) / 8) - 1 / 16 =
      -(1 / 16 : ℝ) * ∏ i : Fin 4, (σ i : ℝ) * (if b i then -1 else 1) := by
  -- Required values of fourGroupMaj i u for matching b
  let req : Fin 4 → ℤ := fun i => σ i * (if b i then 1 else -1)
  have hreq_pm1 : ∀ i, req i = 1 ∨ req i = -1 := by
    intro i; dsimp only [req]; rcases hσ i with h | h <;> cases b i <;> simp [h]
  have hiff : ∀ u : Bool × Bool × Bool,
      (∀ i : Fin 4, (0 < σ i * fourGroupMaj i u) ↔ b i = true) ↔
        (∀ i : Fin 4, fourGroupMaj i u = req i) := by
    intro u
    refine forall_congr' fun i => ?_
    dsimp only [req]
    rcases hσ i with hsi | hsi <;> rcases fourGroupMaj_mem_pm1 i u with hti | hti <;>
      cases b i <;> simp [hsi, hti]
  have hfilt_eq :
      Finset.univ.filter (fun u : Bool × Bool × Bool =>
        ∀ i : Fin 4, (0 < σ i * fourGroupMaj i u) ↔ b i = true) =
      Finset.univ.filter (fun u : Bool × Bool × Bool =>
        ∀ i : Fin 4, fourGroupMaj i u = req i) := by
    ext u; simp [hiff]
  rw [hfilt_eq]
  have hprod_rel : ∏ i : Fin 4, req i = ∏ i : Fin 4, σ i * (if b i then -1 else 1) := by
    have hneg : ∀ i : Fin 4, req i = -(σ i * (if b i then -1 else 1)) := by
      intro i; dsimp only [req]; cases b i <;> simp
    simp_rw [hneg, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hprod_pm : (∏ i : Fin 4, req i) = 1 ∨ (∏ i : Fin 4, req i) = -1 := by
    have h0 := hreq_pm1 0; have h1 := hreq_pm1 1; have h2 := hreq_pm1 2; have h3 := hreq_pm1 3
    rw [Fin.prod_univ_four]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp [h0, h1, h2, h3]
  have hprod_cast :
      ∏ i : Fin 4, (σ i : ℝ) * (if b i then (-1 : ℝ) else 1) = ((∏ i : Fin 4, req i : ℤ) : ℝ) := by
    rw [hprod_rel, Int.cast_prod]
    refine Finset.prod_congr rfl fun i _ => by cases b i <;> simp
  rw [hprod_cast]
  rcases hprod_pm with hp1 | hpn1
  · -- Product is +1: impossible since ∏ fourGroupMaj = -1, so count = 0
    have hemp : Finset.univ.filter (fun u : Bool × Bool × Bool =>
        ∀ i : Fin 4, fourGroupMaj i u = req i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ hall
      have h1 : ∏ i : Fin 4, fourGroupMaj i u = ∏ i : Fin 4, req i :=
        Finset.prod_congr rfl fun i _ => hall i
      rw [fourGroupMaj_prod_eq_neg_one u, hp1] at h1
      norm_num at h1
    rw [hemp, hp1]; norm_num
  · -- Product is -1: unique solution, so count = 1
    obtain ⟨u₀, hu₀, huniq⟩ := fourGroupMaj_uniform_neg_one req hreq_pm1 hpn1
    have hsing : Finset.univ.filter (fun u : Bool × Bool × Bool =>
        ∀ i : Fin 4, fourGroupMaj i u = req i) = {u₀} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => huniq u h, fun h => h ▸ hu₀⟩
    rw [hsing, hpn1]; norm_num

/-- Single-halfspace affine score for the band-address tie gate (`94W §6`):
`4(a - u) + score - 8 D * mismatch`. -/
def bandTieGateScore (D mismatch a u : ℕ) (score : ℤ) : ℤ :=
  4 * ((a : ℤ) - (u : ℤ)) + score - 8 * (D : ℤ) * (mismatch : ℤ)

/-- Exact single-halfspace equivalence (`94W §6`): for `a, u < D` and `score ∈ {-3, ..., 3} \ {0}`,
`0 ≤ 4(a - u) + score - 8 D * mismatch ↔ mismatch = 0 ∧ (u < a ∨ (a = u ∧ 0 < score))`. -/
theorem bandTieGate_iff {D mismatch a u : ℕ} {score : ℤ}
    (ha : a < D) (hu : u < D) (hlo : -3 ≤ score) (hhi : score ≤ 3) (hne : score ≠ 0) :
    0 ≤ bandTieGateScore D mismatch a u score ↔
      mismatch = 0 ∧ (u < a ∨ (a = u ∧ 0 < score)) := by
  unfold bandTieGateScore
  constructor
  · intro hge
    have hm0 : mismatch = 0 := by
      by_contra hne0
      have hm1 : (1 : ℤ) ≤ (mismatch : ℤ) := by exact_mod_cast (show 1 ≤ mismatch by omega)
      have haD : (a : ℤ) ≤ (D : ℤ) - 1 := by omega
      have h8 : 8 * (D : ℤ) ≤ 8 * (D : ℤ) * (mismatch : ℤ) := by nlinarith
      omega
    refine ⟨hm0, ?_⟩
    subst hm0
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hge
    rcases lt_trichotomy u a with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, by omega⟩
    · exfalso; omega
  · rintro ⟨rfl, hlt | ⟨rfl, hpos⟩⟩
    · simp only [Nat.cast_zero, mul_zero, sub_zero]; omega
    · simp only [Nat.cast_zero, mul_zero, sub_zero, sub_self, mul_zero, zero_add]; omega

/-- Pigeonhole existence of a nonzero residue-annihilating vector `σ : Fin D → ℤ` in `{-1, 0, 1}`
vanishing in every residue bin modulo `j` for all `1 ≤ j ≤ n` (`94W §6`). -/
theorem exists_residue_annihilating_vec {n D : ℕ}
    (hbudget : ∏ j ∈ Finset.Icc 1 n, (D + 1) ^ j < 2 ^ D) :
    ∃ σ : Fin D → ℤ,
      (∀ a : Fin D, σ a = -1 ∨ σ a = 0 ∨ σ a = 1) ∧
      (∃ a : Fin D, σ a ≠ 0) ∧
      (∀ j ∈ Finset.Icc 1 n, ∀ r : ℕ, r < j →
        ∑ a ∈ Finset.univ.filter (fun a : Fin D => a.1 % j = r), σ a = 0) := by
  -- Map each subset S ⊆ Fin D to its tuple of residue-bin counts across all (j ∈ Icc 1 n, r : Fin j)
  let BinIdx := Σ j : Finset.Icc 1 n, Fin j.1
  let binCounts : Finset (Fin D) → (BinIdx → Fin (D + 1)) := fun S idx =>
    ⟨(S.filter (fun a : Fin D => a.1 % idx.1.1 = idx.2.1)).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans
        ((Finset.card_le_univ S).trans_eq (Fintype.card_fin D)))⟩
  have hcard_dom : Fintype.card (Finset (Fin D)) = 2 ^ D := by
    rw [Fintype.card_finset, Fintype.card_fin]
  have hcard_cod : Fintype.card (BinIdx → Fin (D + 1)) = ∏ j ∈ Finset.Icc 1 n, (D + 1) ^ j := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have hbin : Fintype.card BinIdx = ∑ j ∈ Finset.Icc 1 n, j := by
      dsimp only [BinIdx]
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, Finset.univ_eq_attach]
      exact Finset.sum_attach (Finset.Icc 1 n) (fun j : ℕ => j)
    rw [hbin, ← Finset.prod_pow_eq_pow_sum]
  have hlt : Fintype.card (BinIdx → Fin (D + 1)) < Fintype.card (Finset (Fin D)) := by
    rw [hcard_dom, hcard_cod]; exact hbudget
  obtain ⟨S₁, S₂, hne, hcoll⟩ := Fintype.exists_ne_map_eq_of_card_lt binCounts hlt
  let σ : Fin D → ℤ := fun a => (if a ∈ S₁ then (1 : ℤ) else 0) - (if a ∈ S₂ then 1 else 0)
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro a; dsimp only [σ]; split_ifs <;> omega
  · by_contra hall
    push Not at hall
    apply hne
    ext a
    have ha := hall a
    dsimp only [σ] at ha
    by_cases h1 : a ∈ S₁ <;> by_cases h2 : a ∈ S₂ <;> simp_all
  · intro j hj r hr
    have hcount_eq : (S₁.filter (fun a : Fin D => a.1 % j = r)).card =
        (S₂.filter (fun a : Fin D => a.1 % j = r)).card := by
      have h := congrFun hcoll ⟨⟨j, hj⟩, ⟨r, hr⟩⟩
      exact congrArg Fin.val h
    have hsum_ind : ∀ S : Finset (Fin D),
        ∑ a ∈ Finset.univ.filter (fun a : Fin D => a.1 % j = r), (if a ∈ S then (1 : ℤ) else 0) =
          ((S.filter (fun a : Fin D => a.1 % j = r)).card : ℤ) := by
      intro S
      rw [Finset.sum_boole]
      congr 1
      apply congrArg Finset.card
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    dsimp only [σ]
    rw [Finset.sum_sub_distrib, hsum_ind S₁, hsum_ind S₂, hcount_eq, sub_self]

/-- Generating polynomial `P_σ(X) = ∑_a σ_a X^a ∈ ℤ[X]` (`94W §6`). -/
noncomputable def resPoly {D : ℕ} (σ : Fin D → ℤ) : Polynomial ℤ :=
  ∑ a : Fin D, Polynomial.C (σ a) * Polynomial.X ^ a.1

/-- Weight-difference single-group factor `(1 - X) * P_σ(X) ∈ ℤ[X]` (`94W §6`). -/
noncomputable def bandFactorPoly {D : ℕ} (σ : Fin D → ℤ) : Polynomial ℤ :=
  (1 - Polynomial.X) * resPoly σ

/-- Exact polynomial divisibility (`94W §6`): if `σ` sums to `0` in every residue bin modulo
`j ≥ 1`, then `(X^j - 1) ∣ P_σ(X)` and `(X^j - 1) ∣ (1 - X) P_σ(X)` in `ℤ[X]`. -/
theorem X_pow_sub_one_dvd_resPoly {D j : ℕ} (hj : 1 ≤ j) (σ : Fin D → ℤ)
    (hres : ∀ r : ℕ, r < j →
      ∑ a ∈ Finset.univ.filter (fun a : Fin D => a.1 % j = r), σ a = 0) :
    (Polynomial.X ^ j - 1 : Polynomial ℤ) ∣ resPoly σ ∧
      (Polynomial.X ^ j - 1 : Polynomial ℤ) ∣ bandFactorPoly σ := by
  have hdvd : (Polynomial.X ^ j - 1 : Polynomial ℤ) ∣ resPoly σ := by
    unfold resPoly
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin D)))
      (t := Finset.range j) (g := fun a : Fin D => a.1 % j)
      (fun a _ => Finset.mem_range.mpr (Nat.mod_lt a.1 (by omega)))
      (fun a => Polynomial.C (σ a) * Polynomial.X ^ a.1)).symm
    rw [hfib]
    refine Finset.dvd_sum fun r hr => ?_
    have hr_lt : r < j := Finset.mem_range.mp hr
    have hzero : ∑ a ∈ Finset.univ.filter (fun a : Fin D => a.1 % j = r),
        Polynomial.C (σ a) * Polynomial.X ^ r = 0 := by
      rw [← Finset.sum_mul, ← map_sum, hres r hr_lt, map_zero, zero_mul]
    have hsub_eq :
        ∑ a ∈ Finset.univ.filter (fun a : Fin D => a.1 % j = r),
          Polynomial.C (σ a) * Polynomial.X ^ a.1 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin D => a.1 % j = r),
          Polynomial.C (σ a) * (Polynomial.X ^ a.1 - Polynomial.X ^ r) := by
      rw [← sub_zero (∑ a ∈ Finset.univ.filter (fun a : Fin D => a.1 % j = r),
            Polynomial.C (σ a) * Polynomial.X ^ a.1),
          ← hzero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsub_eq]
    refine Finset.dvd_sum fun a ha => ?_
    have hmod : a.1 % j = r := (Finset.mem_filter.mp ha).2
    have hdecomp : a.1 = j * (a.1 / j) + r := by
      have := Nat.div_add_mod a.1 j; omega
    have hfactor : (Polynomial.X : Polynomial ℤ) ^ a.1 - Polynomial.X ^ r =
        Polynomial.X ^ r * ((Polynomial.X ^ j) ^ (a.1 / j) - 1) := by
      conv_lhs => rw [hdecomp]
      rw [pow_add, pow_mul]; ring
    rw [hfactor]
    have hgeom : (Polynomial.X ^ j - 1 : Polynomial ℤ) ∣
        ((Polynomial.X ^ j : Polynomial ℤ) ^ (a.1 / j) - 1 ^ (a.1 / j)) :=
      sub_dvd_pow_sub_pow (Polynomial.X ^ j) 1 (a.1 / j)
    rw [one_pow] at hgeom
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hgeom _) _
  exact ⟨hdvd, dvd_mul_of_dvd_right hdvd (1 - Polynomial.X)⟩

/-- Nonzero 4th-power SYM gap theorem (`94W §6`):
whenever `σ : Fin D → ℤ` is nonzero, `((1 - X) P_σ(X))^4 ≠ 0` in `ℤ[X]`, and there exists a
weight `W ≤ 4 D` whose SYM acceptance-probability gap satisfies
`|(-(F_σ^4).coeff W) / (16 (B D)^4)| ≥ 1 / (16 (B D)^4)`. -/
theorem bandFactorPoly_pow_four_sym_gap {D B : ℕ} (hD : 1 ≤ D) (hB : 1 ≤ B)
    (σ : Fin D → ℤ) (hne : ∃ a : Fin D, σ a ≠ 0) :
    bandFactorPoly σ ^ 4 ≠ 0 ∧
    ∃ W : ℕ, W ≤ 4 * D ∧
      (1 : ℝ) / (16 * (((B * D : ℕ) : ℝ) ^ 4)) ≤
        |(-((bandFactorPoly σ ^ 4).coeff W : ℝ)) / (16 * (((B * D : ℕ) : ℝ) ^ 4))| := by
  have hP_ne : resPoly σ ≠ 0 := by
    obtain ⟨a₀, ha₀⟩ := hne
    intro h0
    have hcoeff : (resPoly σ).coeff a₀.1 = σ a₀ := by
      unfold resPoly
      have hsum_coeff :
          (∑ a : Fin D, Polynomial.C (σ a) * (Polynomial.X : Polynomial ℤ) ^ a.1).coeff a₀.1 =
          ∑ a : Fin D, (Polynomial.C (σ a) * (Polynomial.X : Polynomial ℤ) ^ a.1).coeff a₀.1 :=
        map_sum (Polynomial.lcoeff ℤ a₀.1) _ _
      rw [hsum_coeff, Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha_ne
        have hval : a.1 ≠ a₀.1 := fun h => ha_ne (Fin.ext h)
        simp [hval.symm]
      · simp
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact ha₀ hcoeff.symm
  have h1X_ne : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0
    simp at h1
  have hF_ne : bandFactorPoly σ ≠ 0 := mul_ne_zero h1X_ne hP_ne
  have hF4_ne : bandFactorPoly σ ^ 4 ≠ 0 := pow_ne_zero 4 hF_ne
  refine ⟨hF4_ne, ?_⟩
  -- Witness W = natDegree (bandFactorPoly σ ^ 4), whose leading coeff is nonzero!
  set W : ℕ := (bandFactorPoly σ ^ 4).natDegree
  have hdeg_P : (resPoly σ).natDegree ≤ D - 1 := by
    unfold resPoly
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun a _ => ?_⟩
    calc
      (Polynomial.C (σ a) * (Polynomial.X : Polynomial ℤ) ^ a.1).natDegree
        ≤ (Polynomial.C (σ a)).natDegree + ((Polynomial.X : Polynomial ℤ) ^ a.1).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + a.1 := by
          gcongr
          · simp
          · exact Polynomial.natDegree_X_pow_le a.1
      _ ≤ D - 1 := by omega
  have hdeg_1X : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
    calc
      (1 - Polynomial.X : Polynomial ℤ).natDegree
        = (Polynomial.C (1 : ℤ) - Polynomial.X).natDegree := by simp
      _ ≤ max (Polynomial.C (1 : ℤ)).natDegree (Polynomial.X : Polynomial ℤ).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ 1 := by simp
  have hdeg_F : (bandFactorPoly σ).natDegree ≤ D := by
    unfold bandFactorPoly
    calc
      ((1 - Polynomial.X) * resPoly σ).natDegree
        ≤ (1 - Polynomial.X : Polynomial ℤ).natDegree + (resPoly σ).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + (D - 1) := Nat.add_le_add hdeg_1X hdeg_P
      _ = D := by omega
  have hW_le : W ≤ 4 * D := by
    dsimp only [W]
    exact (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left 4 hdeg_F)
  have hcoeff_ne : (bandFactorPoly σ ^ 4).coeff W ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hF4_ne
  have hcoeff_ge1 : (1 : ℝ) ≤ |((bandFactorPoly σ ^ 4).coeff W : ℝ)| := by
    have hz : (1 : ℤ) ≤ |(bandFactorPoly σ ^ 4).coeff W| := Int.one_le_abs hcoeff_ne
    exact_mod_cast hz
  have hden_pos : (0 : ℝ) < 16 * (((B * D : ℕ) : ℝ) ^ 4) := by
    have hBD : 0 < B * D := Nat.mul_pos hB hD
    have : (0 : ℝ) < ((B * D : ℕ) : ℝ) := by exact_mod_cast hBD
    positivity
  refine ⟨W, hW_le, ?_⟩
  rw [abs_div, abs_neg, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_right hcoeff_ge1 hden_pos.le

end Part5_ProjectiveAndHalfspaceObstructions

end CampWishlist.Seam94W
