module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Secp384k1Fortress.Model
public import Secp384k1Fortress.SemaevIdentities

/-!
# Unconditional Dynamic Polynomial Calculus (Gröbner-Basis / F4 / F5 / XL) Degree & Exponential Size Lower Bounds for Prime-Field Semaev $S_3$ & $S_4$ Index Calculus

This self-contained, placeholder-free, kernel-verified Lean 4 module (foundations strictly within
`[propext, Classical.choice, Quot.sound]`) proves **100% unconditional** dynamic Polynomial
Calculus (and hence Buchberger / F4 / F5 / XL / Macaulay-matrix Gröbner-basis) degree AND
exponential monomial-size lower bounds against prime-field Semaev $S_3$ and $S_4$ index calculus
on Bitcoin's `secp256k1` and NIST `P-521` — with **zero Fröberg / semi-regularity conjectures**:

1. **Characteristic-$p$ Mixed-Radix Hard Lefschetz (`mixedRadix_hardLefschetz_injective`):**
   Elementary $\mathfrak{sl}_2$-commutator proof over any field $K$ ($\operatorname{char} K = 0$
   or $\operatorname{char} K > M = \sum_i (B_i - 1)$) that $\mu_{L^s} : (R_{\mathbf{B}})_r \to
   (R_{\mathbf{B}})_{r+s}$ is injective for all $2r + s \le M$, for arbitrary mixed radices
   $B_i \ge 1$ and arbitrary nonzero weights $w_i \in K^\times$.
2. **Multi-Block Tensor Hard Lefschetz (`mRaiseProd_injective`):**
   Pointwise slice composition proving injectivity of $\bigotimes_{a=1}^t \mu_{L_a^{s_a}}$ on
   every multidegree $r$ satisfying $2 r_a + s_a \le M_a$ for all $a$.
3. **No-Degree-Drop Dynamic PC / Gröbner-Basis Lockout (`totalDegPC_lockout`, `multidegPC_lockout`):**
   Proves that for any polynomial $P$ whose top part is $c \cdot \bigotimes_a L_a^{s_a}$ over any
   mixed-radix affine factor-base encoding $x_a = c_a + \sum_j w_{a,j} z_{a,j}$ (modulo arbitrary
   monic digit polynomials $z_{a,j}^{B_{a,j}} = \mathrm{rem}_{a,j}(z_{a,j})$), dynamic Polynomial
   Calculus has **zero degree drops** and **cannot derive $1$** in total degree
   $D \le d_0 + \min_a \lfloor (M_a - 1 - s_a)/2 \rfloor$ or per-block multidegree
   $D_a \le s_a + \lfloor (M_a - 1 - s_a)/2 \rfloor$.
4. **Exponential Unbounded-Degree Sparse PC Monomial-Size Lower Bounds (`pc_multideg_size_lb`, `pc_totalDeg_size_lb`):**
   Simultaneous `T`-subset `0`-restriction double counting + discrete Schur-concavity proving that
   EVERY unbounded-degree, arbitrarily sparse Polynomial Calculus refutation `L` satisfies BOTH
   `C(k, D+1) ≤ size(L) · C(k - T, D+1)` (multidegree lockout) AND
   `C(k, T)^t ≤ size(L) · C(k - q - 1, T)^r · C(k - q, T)^(t - r)` (total-degree lockout).
5. **Direct Instantiation to Literal `semaevS3` & `semaevS4` on Bitcoin's `secp256k1` and NIST `P-521`:**
   - `secp256k1` `S₃` (`k = 85`): `D_PC ≥ 46`, Macaulay width `C(170, 46) > 2^139 > 2^128`,
     sparse PC size `≥ 1.98 × 10^9` (`> 2^{30.8}`).
   - `secp256k1` `S₄` (`k = 64`): `D_PC ≥ 42`, Macaulay width `C(192, 42) > 2^141 > 2^128`,
     sparse PC size `≥ 1.23 × 10^{17}` (`> 2^{56.7}`).
   - `P-521` `S₃` (`k = 174`): `D_PC ≥ 90`, Macaulay width `C(348, 90) > 2^282 > 2^260`,
     sparse PC size `≥ 4.82 × 10^{17}` (`> 2^{58.7}`).
   - `P-521` `S₄` (`k = 130`): `D_PC ≥ 75`, Macaulay width `C(390, 75) > 2^271 > 2^260`,
     sparse PC size `≥ 1.47 × 10^{21}` (`> 2^{70.3}`).
6. **Free-Oracle Index-Calculus Work Floor (`m = 2, 3`) & Prime-Field Factor-Base Degree Barrier:**
   Even with an `O(1)` magical Gröbner oracle, `m = 2` forces `W₂³ ≥ 27 n²` (`Ω(n^{2/3})`) and
   `m = 3` forces `W₃² ≥ 24 n` (`≥ √24 · √n`, never beating Pollard rho); and over `𝔽_p`, any
   nonzero univariate polynomial vanishing on a factor base `F` has `deg ≥ |F|` (with the full
   multivariate Alon Combinatorial Nullstellensatz barrier on `A₁ × ⋯ × A_m`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace Secp384k1Fortress.SemaevPCRaising

open scoped BigOperators Classical

/-! ## Section 1: Characteristic-$p$ Mixed-Radix Hard Lefschetz via $\mathfrak{sl}_2$ Commutator -/

/-- Maximum possible degree `M(B) = ∑ i, (B i - 1)` in the mixed-radix box `B`. -/
def boxMaxDeg {n : ℕ} (B : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, (B i - 1)

/-- Homogeneity predicate of degree `r` on `BoxPoly K B`. -/
def IsHomogBox {K : Type*} [Zero K] {n : ℕ} {B : Fin n → ℕ} (r : ℕ) (f : BoxPoly K B) : Prop :=
  ∀ e : BoxIdx B, boxDeg e ≠ r → f e = 0

private lemma boxDeg_boxDec {n : ℕ} {B : Fin n → ℕ} (e : BoxIdx B) (i : Fin n) (h : 0 < (e i).val) :
    boxDeg (boxDec e i h) + 1 = boxDeg e := by
  unfold boxDeg boxDec
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => (e j).val) (Finset.mem_univ i)]
  have hsum : ∑ j ∈ Finset.univ.erase i, (Function.update e i ⟨(e i).val - 1, by
      have := (e i).isLt; omega⟩ j).val =
      ∑ j ∈ Finset.univ.erase i, (e j).val := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum, Function.update_self]
  dsimp only
  omega

private lemma boxDeg_boxInc {n : ℕ} {B : Fin n → ℕ} (e : BoxIdx B) (i : Fin n)
    (h : (e i).val + 1 < B i) :
    boxDeg (boxInc e i h) = boxDeg e + 1 := by
  unfold boxDeg boxInc
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => (e j).val) (Finset.mem_univ i)]
  have hsum : ∑ j ∈ Finset.univ.erase i, (Function.update e i ⟨(e i).val + 1, h⟩ j).val =
      ∑ j ∈ Finset.univ.erase i, (e j).val := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum, Function.update_self]
  dsimp only
  omega

/-- Unweighted raising operator `X = μ_{∑ yᵢ}` on `R_B = K[y₁, …, yₙ] / ⟨yᵢ^{B i}⟩`. -/
def raiseOp {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ} (f : BoxPoly K B) : BoxPoly K B :=
  fun e => ∑ i : Fin n, if h : 0 < (e i).val then f (boxDec e i h) else 0

/-- Weighted lowering operator `Y` on `R_B`: multiplies `yᵢ^{d} ↦ d (B i - d) yᵢ^{d - 1}`. -/
def lowerOp {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ} (f : BoxPoly K B) : BoxPoly K B :=
  fun e => ∑ i : Fin n,
    if h : (e i).val + 1 < B i then
      (((e i).val + 1 : ℕ) * (B i - ((e i).val + 1)) : ℕ) * f (boxInc e i h)
    else 0

/-- Iterated raising operator `X^s`. -/
def raisePow {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ} (s : ℕ)
    (f : BoxPoly K B) : BoxPoly K B :=
  raiseOp^[s] f

private lemma raiseOp_zero {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ} :
    raiseOp (0 : BoxPoly K B) = 0 := by
  funext e; simp [raiseOp]

private lemma raiseOp_add {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ}
    (f g : BoxPoly K B) : raiseOp (f + g) = raiseOp f + raiseOp g := by
  funext e
  simp only [raiseOp, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private lemma raiseOp_smul {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ}
    (c : K) (f : BoxPoly K B) : raiseOp (c • f) = c • raiseOp f := by
  funext e
  simp only [raiseOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private lemma raisePow_add {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ}
    (s : ℕ) (f g : BoxPoly K B) : raisePow s (f + g) = raisePow s f + raisePow s g := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [raisePow, Function.iterate_succ_apply'] at ih ⊢; rw [ih, raiseOp_add]

private lemma raisePow_smul {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ}
    (s : ℕ) (c : K) (f : BoxPoly K B) : raisePow s (c • f) = c • raisePow s f := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [raisePow, Function.iterate_succ_apply'] at ih ⊢; rw [ih, raiseOp_smul]

private lemma isHomogBox_raiseOp {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ} {r : ℕ}
    {f : BoxPoly K B} (hf : IsHomogBox r f) : IsHomogBox (r + 1) (raiseOp f) := by
  intro e hne
  simp only [raiseOp]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h
  · apply hf
    have hd := boxDeg_boxDec e i h
    omega
  · rfl

private lemma isHomogBox_raisePow {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ} {r : ℕ}
    (s : ℕ) {f : BoxPoly K B} (hf : IsHomogBox r f) : IsHomogBox (r + s) (raisePow s f) := by
  induction s with
  | zero => simpa [raisePow] using hf
  | succ s ih =>
    simp only [raisePow, Function.iterate_succ_apply']
    rw [show r + (s + 1) = (r + s) + 1 by omega]
    exact isHomogBox_raiseOp ih

private lemma isHomogBox_lowerOp {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ} {r : ℕ}
    {f : BoxPoly K B} (hf : IsHomogBox (r + 1) f) : IsHomogBox r (lowerOp f) := by
  intro e hne
  simp only [lowerOp]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h
  · have h0 : f (boxInc e i h) = 0 := hf _ (by rw [boxDeg_boxInc]; omega)
    rw [h0, mul_zero]
  · rfl

/-- **Exact Mixed-Radix $\mathfrak{sl}_2$ Commutator Identity (over EVERY commutative ring `K`):**
`(Y X - X Y)(f)(e) = (M(B) - 2 · deg(e)) · f(e)` where `M(B) = ∑ i, (B i - 1)`. -/
theorem lower_raise_comm {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ}
    (hB : ∀ i, 1 ≤ B i) (f : BoxPoly K B) (e : BoxIdx B) :
    lowerOp (raiseOp f) e - raiseOp (lowerOp f) e =
      (((boxMaxDeg B : ℤ) - 2 * (boxDeg e : ℤ) : ℤ) : K) * f e := by
  unfold lowerOp raiseOp
  simp_rw [Finset.mul_sum]
  -- Swap double sum in the second term to align `(i, j)` with `(j, i)`!
  have hswap :
      ∑ i : Fin n, (if h : 0 < (e i).val then
        ∑ j : Fin n, if h' : (boxDec e i h j).val + 1 < B j then
          (((boxDec e i h j).val + 1 : ℕ) * (B j - ((boxDec e i h j).val + 1)) : ℕ) *
            f (boxInc (boxDec e i h) j h') else 0 else 0) =
      ∑ j : Fin n, ∑ i : Fin n,
        if h : 0 < (e i).val then
          if h' : (boxDec e i h j).val + 1 < B j then
            (((boxDec e i h j).val + 1 : ℕ) * (B j - ((boxDec e i h j).val + 1)) : ℕ) *
              f (boxInc (boxDec e i h) j h') else 0 else 0 := by
    have hpush :
        ∑ i : Fin n, (if h : 0 < (e i).val then
          ∑ j : Fin n, if h' : (boxDec e i h j).val + 1 < B j then
            (((boxDec e i h j).val + 1 : ℕ) * (B j - ((boxDec e i h j).val + 1)) : ℕ) *
              f (boxInc (boxDec e i h) j h') else 0 else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          if h : 0 < (e i).val then
            if h' : (boxDec e i h j).val + 1 < B j then
              (((boxDec e i h j).val + 1 : ℕ) * (B j - ((boxDec e i h j).val + 1)) : ℕ) *
                f (boxInc (boxDec e i h) j h') else 0 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h <;> simp
    rw [hpush, Finset.sum_comm]
  rw [hswap]
  have h1 :
      ∑ j : Fin n, (if h' : (e j).val + 1 < B j then
        ∑ i : Fin n, (((e j).val + 1 : ℕ) * (B j - ((e j).val + 1)) : ℕ) *
          (if h : 0 < (boxInc e j h' i).val then f (boxDec (boxInc e j h') i h) else 0) else 0) =
      ∑ j : Fin n, ∑ i : Fin n,
        if h' : (e j).val + 1 < B j then
          if h : 0 < (boxInc e j h' i).val then
            (((e j).val + 1 : ℕ) * (B j - ((e j).val + 1)) : ℕ) *
              f (boxDec (boxInc e j h') i h) else 0 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h'
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · simp
  rw [h1, ← Finset.sum_sub_distrib]
  have hcoeff : (((boxMaxDeg B : ℤ) - 2 * (boxDeg e : ℤ) : ℤ) : K) * f e =
      ∑ j : Fin n, (((B j - 1 : ℤ) - 2 * ((e j).val : ℤ) : ℤ) : K) * f e := by
    unfold boxMaxDeg boxDeg
    rw [← Finset.sum_mul]
    congr 1
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hBj := hB j
    push_cast [Nat.cast_sub hBj]
    ring
  rw [hcoeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · -- Diagonal term `i = j`!
    have hlt := (e j).isLt
    have hBj := hB j
    have hdec_inc : ∀ h' : (e j).val + 1 < B j, ∀ h : 0 < (boxInc e j h' j).val,
        boxDec (boxInc e j h') j h = e := by
      intro h' h; funext k
      by_cases hk : k = j
      · subst hk; ext; simp [boxDec, boxInc]
      · simp [boxDec, boxInc, hk]
    have hinc_dec : ∀ h : 0 < (e j).val, ∀ h' : (boxDec e j h j).val + 1 < B j,
        boxInc (boxDec e j h) j h' = e := by
      intro h h'; funext k
      by_cases hk : k = j
      · subst hk; ext; simp [boxDec, boxInc]; omega
      · simp [boxDec, boxInc, hk]
    have ht1 : (if h' : (e j).val + 1 < B j then
          if h : 0 < (boxInc e j h' j).val then
            (((e j).val + 1 : ℕ) * (B j - ((e j).val + 1)) : ℕ) *
              f (boxDec (boxInc e j h') j h) else 0 else 0) =
        ((((e j).val + 1 : ℤ) * ((B j : ℤ) - ((e j).val + 1)) : ℤ) : K) * f e := by
      by_cases h' : (e j).val + 1 < B j
      · have hpos : 0 < (boxInc e j h' j).val := by simp [boxInc]
        rw [dite_eq_left h', dite_eq_left hpos, hdec_inc h' hpos]
        congr 1
        have hle : (e j).val + 1 ≤ B j := le_of_lt h'
        push_cast [Nat.cast_sub hle]
        ring
      · rw [dite_eq_right h']
        have heq : (e j).val + 1 = B j := by omega
        have hz : ((B j : ℤ) - ((e j).val + 1)) = 0 := by omega
        rw [hz, mul_zero, Int.cast_zero, zero_mul]
    have ht2 : (if h : 0 < (e j).val then
          if h' : (boxDec e j h j).val + 1 < B j then
            (((boxDec e j h j).val + 1 : ℕ) * (B j - ((boxDec e j h j).val + 1)) : ℕ) *
              f (boxInc (boxDec e j h) j h') else 0 else 0) =
        ((((e j).val : ℤ) * ((B j : ℤ) - (e j).val) : ℤ) : K) * f e := by
      by_cases h : 0 < (e j).val
      · have h' : (boxDec e j h j).val + 1 < B j := by simp [boxDec]; omega
        rw [dite_eq_left h, dite_eq_left h', hinc_dec h h']
        have hv : (boxDec e j h j).val + 1 = (e j).val := by simp [boxDec]; omega
        rw [hv]
        congr 1
        have hle : (e j).val ≤ B j := le_of_lt hlt
        push_cast [Nat.cast_sub hle]
        ring
      · rw [dite_eq_right h]
        have heq : (e j).val = 0 := by omega
        rw [heq]; simp
    rw [ht1, ht2]
    push_cast
    ring
  · -- Off-diagonal terms `i ≠ j` cancel identically!
    intro i _ hij
    have hne_ji : j ≠ i := hij.symm
    have hinc_i : ∀ h' : (e j).val + 1 < B j, (boxInc e j h' i).val = (e i).val := by
      intro h'; simp [boxInc, hij]
    have hdec_j : ∀ h : 0 < (e i).val, (boxDec e i h j).val = (e j).val := by
      intro h; simp [boxDec, hne_ji]
    by_cases h' : (e j).val + 1 < B j
    · by_cases h : 0 < (e i).val
      · have h1 : 0 < (boxInc e j h' i).val := by rw [hinc_i h']; exact h
        have h2 : (boxDec e i h j).val + 1 < B j := by rw [hdec_j h]; exact h'
        rw [dite_eq_left h', dite_eq_left h1, dite_eq_left h, dite_eq_left h2, hdec_j h]
        have hcomm : boxDec (boxInc e j h') i h1 = boxInc (boxDec e i h) j h2 := by
          funext k
          by_cases hki : k = i
          · subst hki; ext; simp [boxDec, boxInc, hij]
          · by_cases hkj : k = j
            · subst hkj; ext; simp [boxDec, boxInc, hne_ji]
            · simp [boxDec, boxInc, hki, hkj]
        rw [hcomm, sub_self]
      · have h1 : ¬(0 < (boxInc e j h' i).val) := by rw [hinc_i h']; exact h
        rw [dite_eq_left h', dite_eq_right h1, dite_eq_right h, sub_self]
    · by_cases h : 0 < (e i).val
      · have h2 : ¬((boxDec e i h j).val + 1 < B j) := by rw [hdec_j h]; exact h'
        rw [dite_eq_right h', dite_eq_left h, dite_eq_right h2, sub_self]
      · rw [dite_eq_right h', dite_eq_right h, sub_self]
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- Iterated $\mathfrak{sl}_2$ commutator on homogeneous degree-`r` polynomials:
`Y (X^s f) = X^s (Y f) + s · (M(B) - 2r - s + 1) · X^{s-1} f`. -/
theorem lower_raisePow_comm {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ}
    (hB : ∀ i, 1 ≤ B i) {r : ℕ} (s : ℕ) {f : BoxPoly K B} (hf : IsHomogBox r f) :
    lowerOp (raisePow (s + 1) f) =
      raisePow (s + 1) (lowerOp f) +
        ((((s + 1 : ℕ) : ℤ) * ((boxMaxDeg B : ℤ) - 2 * (r : ℤ) - (s : ℤ)) : ℤ) : K) •
          raisePow s f := by
  induction s with
  | zero =>
    funext e
    simp only [raisePow, Nat.zero_add, Function.iterate_one, Function.iterate_zero, id_eq,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc := lower_raise_comm hB f e
    by_cases hdeg : boxDeg e = r
    · rw [hdeg] at hc
      have hcast : ((((1 : ℕ) : ℤ) * ((boxMaxDeg B : ℤ) - 2 * (r : ℤ) - ((0 : ℕ) : ℤ)) : ℤ) : K) =
          (((boxMaxDeg B : ℤ) - 2 * (r : ℤ) : ℤ) : K) := by push_cast; ring
      rw [hcast]
      linear_combination hc
    · have hf0 : f e = 0 := hf e hdeg
      rw [hf0, mul_zero] at hc ⊢
      linear_combination hc
  | succ s ih =>
    funext e
    have hsucc : raisePow (s + 2) f = raiseOp (raisePow (s + 1) f) := by
      simp [raisePow, Function.iterate_succ_apply']
    have hsucc_low : raisePow (s + 2) (lowerOp f) = raiseOp (raisePow (s + 1) (lowerOp f)) := by
      simp [raisePow, Function.iterate_succ_apply']
    rw [hsucc, hsucc_low]
    have hc := lower_raise_comm hB (raisePow (s + 1) f) e
    have hhom : IsHomogBox (r + (s + 1)) (raisePow (s + 1) f) := isHomogBox_raisePow (s + 1) hf
    have hstep : lowerOp (raiseOp (raisePow (s + 1) f)) e =
        raiseOp (lowerOp (raisePow (s + 1) f)) e +
          (((boxMaxDeg B : ℤ) - 2 * ((r + (s + 1) : ℕ) : ℤ) : ℤ) : K) * raisePow (s + 1) f e := by
      by_cases hdeg : boxDeg e = r + (s + 1)
      · rw [hdeg] at hc; linear_combination hc
      · have h0 : raisePow (s + 1) f e = 0 := hhom e hdeg
        rw [h0, mul_zero] at hc ⊢
        linear_combination hc
    rw [hstep, ih, raiseOp_add, raiseOp_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hprev : raiseOp (raisePow s f) e = raisePow (s + 1) f e := by
      simp [raisePow, Function.iterate_succ_apply']
    rw [hprev]
    push_cast
    ring

/-- Unit delta polynomial `δ_{e₀}` in `BoxPoly K B`. -/
def boxDelta {K : Type*} [Zero K] [One K] {n : ℕ} {B : Fin n → ℕ} (e₀ : BoxIdx B) : BoxPoly K B :=
  fun e => if e = e₀ then 1 else 0

private lemma exists_boxIdx_of_deg_le {n : ℕ} (B : Fin n → ℕ) (hB : ∀ i, 1 ≤ B i) :
    ∀ s : ℕ, s ≤ boxMaxDeg B → ∃ e : BoxIdx B, boxDeg e = s := by
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨boxZero hB, ?_⟩
    simp [boxDeg, boxZero]
  | succ s ih =>
    intro hs
    obtain ⟨e, he⟩ := ih (by omega)
    have hex : ∃ i : Fin n, (e i).val + 1 < B i := by
      by_contra hall
      push Not at hall
      have hge : boxMaxDeg B ≤ boxDeg e := by
        unfold boxMaxDeg boxDeg
        refine Finset.sum_le_sum fun i _ => ?_
        have := hall i; omega
      omega
    rcases hex with ⟨i, hi⟩
    exact ⟨boxInc e i hi, by rw [boxDeg_boxInc, he]⟩

private lemma raisePow_delta_zero_mul_fact {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ}
    (hB : ∀ i, 1 ≤ B i) :
    ∀ (s : ℕ) (e : BoxIdx B), boxDeg e = s →
      (∏ i : Fin n, ((e i).val.factorial : K)) * raisePow s (boxDelta (K := K) (boxZero hB)) e =
        (s.factorial : K) := by
  intro s
  induction s with
  | zero =>
    intro e he
    have he0 : e = boxZero hB := by
      funext i; ext
      have h0 : (e i).val = 0 := by
        by_contra hne
        have hpos : 0 < (e i).val := Nat.pos_of_ne_zero hne
        have hle : (e i).val ≤ boxDeg e :=
          Finset.single_le_sum (f := fun j => (e j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      simpa [boxZero] using h0
    subst he0
    simp [raisePow, boxDelta, boxZero]
  | succ s ih =>
    intro e he
    simp only [raisePow, Function.iterate_succ_apply', raiseOp, Finset.mul_sum]
    have hterm : ∀ i : Fin n,
        (∏ j : Fin n, ((e j).val.factorial : K)) *
          (if h : 0 < (e i).val then
            raisePow s (boxDelta (K := K) (boxZero hB)) (boxDec e i h) else 0) =
        ((e i).val : K) * (s.factorial : K) := by
      intro i
      by_cases h : 0 < (e i).val
      · rw [dite_eq_left h]
        have hfact :
            (∏ j : Fin n, ((e j).val.factorial : K)) =
            ((e i).val : K) * (∏ j : Fin n, ((boxDec e i h j).val.factorial : K)) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase _ (fun j => ((boxDec e i h j).val.factorial : K)) (Finset.mem_univ i)]
          have hprod :
              ∏ j ∈ Finset.univ.erase i, ((boxDec e i h j).val.factorial : K) =
              ∏ j ∈ Finset.univ.erase i, ((e j).val.factorial : K) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            simp [boxDec, Finset.ne_of_mem_erase hj]
          rw [hprod]
          have hfi : ((e i).val.factorial : K) =
              ((e i).val : K) * (((boxDec e i h i).val.factorial : K)) := by
            have hdec : (boxDec e i h i).val = (e i).val - 1 := by simp [boxDec]
            rw [hdec]
            have hfac := congrArg (Nat.cast : ℕ → K) (Nat.mul_factorial_pred (Nat.ne_of_gt h)).symm
            simpa [Nat.cast_mul] using hfac
          rw [hfi, mul_assoc]
        rw [hfact, mul_assoc, ih (boxDec e i h) (by have := boxDeg_boxDec e i h; omega)]
      · rw [dite_eq_right h, mul_zero]
        have h0 : (e i).val = 0 := by omega
        rw [h0]; simp
    have hsum :
        (∑ i : Fin n, (∏ j : Fin n, ((e j).val.factorial : K)) *
          (if h : 0 < (e i).val then
            raiseOp^[s] (boxDelta (K := K) (boxZero hB)) (boxDec e i h) else 0)) =
        ∑ i : Fin n, ((e i).val : K) * (s.factorial : K) :=
      Finset.sum_congr rfl fun i _ => hterm i
    rw [hsum, ← Finset.sum_mul]
    have hdeg_cast : (∑ i : Fin n, ((e i).val : K)) = ((s + 1 : ℕ) : K) := by
      unfold boxDeg at he
      have hnat := congrArg (Nat.cast : ℕ → K) he
      simpa [Nat.cast_sum] using hnat
    rw [hdeg_cast]
    have hfac := congrArg (Nat.cast : ℕ → K) (Nat.factorial_succ s).symm
    simpa [Nat.cast_mul] using hfac

private lemma fact_ne_zero_of_char_gt {K : Type*} [Field K] {M : ℕ}
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ M → (m : K) ≠ 0) :
    ∀ s : ℕ, s ≤ M → (s.factorial : K) ≠ 0 := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (hchar (s + 1) (by omega) hs) (ih (by omega))

/-- **HEADLINE 1 — Characteristic-$p$ Mixed-Radix Hard Lefschetz Theorem (`mixedRadix_hardLefschetz_injective`):**
Over EVERY field `K` with `char K = 0` or `char K > M(B) = ∑ i, (B i - 1)`, for ALL `r, s : ℕ`
with `2 * r + s ≤ M(B)`, the raising operator `X^s : (R_B)_r → (R_B)_{r + s}` is **INJECTIVE**! -/
theorem mixedRadix_hardLefschetz_injective {K : Type*} [Field K] {n : ℕ} {B : Fin n → ℕ}
    (hB : ∀ i, 1 ≤ B i)
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ boxMaxDeg B → (m : K) ≠ 0) :
    ∀ (r s : ℕ), 2 * r + s ≤ boxMaxDeg B →
      ∀ f : BoxPoly K B, IsHomogBox r f → raisePow s f = 0 → f = 0 := by
  intro r
  induction r with
  | zero =>
    intro s hs f hf hzero
    have hf_eq : f = (f (boxZero hB)) • boxDelta (K := K) (boxZero hB) := by
      funext e
      by_cases he : e = boxZero hB
      · subst he; simp [boxDelta]
      · have hpos : boxDeg e ≠ 0 := by
          intro hdeg0; apply he; funext i; ext
          have hle : (e i).val ≤ boxDeg e :=
            Finset.single_le_sum (f := fun j => (e j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp [boxZero]; omega
        simp [boxDelta, he, hf e hpos]
    rw [hf_eq, raisePow_smul] at hzero
    obtain ⟨e, he⟩ := exists_boxIdx_of_deg_le B hB s (by omega)
    have hval := congrFun hzero e
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    have hne : raisePow s (boxDelta (K := K) (boxZero hB)) e ≠ 0 := by
      intro h0
      have hfac := raisePow_delta_zero_mul_fact (K := K) hB s e he
      rw [h0, mul_zero] at hfac
      exact fact_ne_zero_of_char_gt hchar s (by omega) hfac.symm
    have hc0 : f (boxZero hB) = 0 := (mul_eq_zero.mp hval).resolve_right hne
    rw [hf_eq, hc0, zero_smul]
  | succ r ihr =>
    intro s
    induction s with
    | zero => intro _ f _ hzero; simpa [raisePow] using hzero
    | succ s ihs =>
      intro hs f hf hzero
      have hcomm := lower_raisePow_comm hB s hf
      rw [hzero] at hcomm
      have hlow0 : lowerOp (0 : BoxPoly K B) = 0 := by funext e; simp [lowerOp]
      rw [hlow0] at hcomm
      -- Apply `raiseOp` to kill the `raisePow s f` term via `raiseOp (raisePow s f) = raisePow (s+1) f = 0`!
      have hXcomm := congrArg raiseOp hcomm
      rw [raiseOp_zero, raiseOp_add, raiseOp_smul] at hXcomm
      have hXs : raiseOp (raisePow s f) = 0 := by
        simpa [raisePow, Function.iterate_succ_apply'] using hzero
      rw [hXs, smul_zero, add_zero] at hXcomm
      have hXlow : raisePow (s + 2) (lowerOp f) = 0 := by
        simpa [raisePow, Function.iterate_succ_apply'] using hXcomm.symm
      -- Outer IH on `(r, s + 2)`: `2 * r + (s + 2) = 2 * (r + 1) + s < 2 * (r + 1) + (s + 1) ≤ M(B)`!
      have hYf0 : lowerOp f = 0 := ihr (s + 2) (by omega) (lowerOp f) (isHomogBox_lowerOp hf) hXlow
      -- Plug `lowerOp f = 0` back into `hcomm`!
      have hr0 : raisePow (s + 1) (lowerOp f) = 0 := by
        rw [hYf0]
        clear hYf0 hcomm hXcomm hXlow ihs
        induction (s + 1) with
        | zero => rfl
        | succ m ihm => simp only [raisePow, Function.iterate_succ_apply'] at ihm ⊢; rw [ihm, raiseOp_zero]
      rw [hr0, zero_add] at hcomm
      -- The scalar `(s + 1) * (M(B) - 2*(r+1) - s)` is nonzero mod `char K`!
      have hsc_ne : ((((s + 1 : ℕ) : ℤ) * ((boxMaxDeg B : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) - (s : ℤ)) : ℤ) : K) ≠ 0 := by
        have hpos_m : 1 ≤ boxMaxDeg B - 2 * (r + 1) - s := by omega
        have hle_m : boxMaxDeg B - 2 * (r + 1) - s ≤ boxMaxDeg B := by omega
        have hcast :
            ((((s + 1 : ℕ) : ℤ) * ((boxMaxDeg B : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) - (s : ℤ)) : ℤ) : K) =
            ((s + 1 : ℕ) : K) * ((boxMaxDeg B - 2 * (r + 1) - s : ℕ) : K) := by
          have hle2 : 2 * (r + 1) + s ≤ boxMaxDeg B := by omega
          push_cast [Nat.cast_sub (by omega : 2 * (r + 1) ≤ boxMaxDeg B),
                     Nat.cast_sub (by omega : s ≤ boxMaxDeg B - 2 * (r + 1))]
          ring
        rw [hcast]
        exact mul_ne_zero (hchar (s + 1) (by omega) (by omega))
          (hchar (boxMaxDeg B - 2 * (r + 1) - s) hpos_m hle_m)
      have hXs0 : raisePow s f = 0 := by
        funext e
        have he := congrFun hcomm e
        simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at he
        exact (mul_eq_zero.mp he.symm).resolve_left hsc_ne
      exact ihs (by omega) f hf hXs0

/-! ## Section 2: Weighted Raising & Multi-Block Tensor Hard Lefschetz -/

/-- Diagonal rescaling automorphism `yᵢ ↦ wᵢ yᵢ` on `BoxPoly K B`. -/
def scaleBox {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ}
    (w : Fin n → K) (f : BoxPoly K B) : BoxPoly K B :=
  fun e => (∏ i : Fin n, (w i) ^ (e i).val) * f e

private lemma wRaiseOp_scaleBox {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ}
    (w : Fin n → K) (f : BoxPoly K B) :
    wRaiseOp w (scaleBox w f) = scaleBox w (raiseOp f) := by
  funext e
  simp only [wRaiseOp, scaleBox, raiseOp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 < (e i).val
  · rw [dite_eq_left h, dite_eq_left h]
    have hprod : w i * (∏ j : Fin n, w j ^ (boxDec e i h j).val) =
        ∏ j : Fin n, w j ^ (e j).val := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun j => w j ^ (e j).val) (Finset.mem_univ i)]
      have hrest :
          ∏ j ∈ Finset.univ.erase i, w j ^ (boxDec e i h j).val =
          ∏ j ∈ Finset.univ.erase i, w j ^ (e j).val := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [boxDec, Finset.ne_of_mem_erase hj]
      rw [hrest, ← mul_assoc]
      congr 1
      have hdec : (boxDec e i h i).val = (e i).val - 1 := by simp [boxDec]
      rw [hdec, ← pow_succ', show (e i).val - 1 + 1 = (e i).val by omega]
    rw [← mul_assoc, hprod]
  · rw [dite_eq_right h, dite_eq_right h, mul_zero]

private lemma wRaisePow_scaleBox {K : Type*} [CommRing K] {n : ℕ} {B : Fin n → ℕ}
    (w : Fin n → K) (s : ℕ) (f : BoxPoly K B) :
    (wRaiseOp w)^[s] (scaleBox w f) = scaleBox w (raisePow s f) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [Function.iterate_succ_apply', raisePow] at ih ⊢
    rw [ih, wRaiseOp_scaleBox]

/-- **Weighted Mixed-Radix Hard Lefschetz:** For ANY nonzero weights `w : Fin n → K` (`∀ i, w i ≠ 0`),
`(X_w)^s` is injective on degree-`r` homogeneous polynomials whenever `2 * r + s ≤ M(B) < char K`. -/
theorem mixedRadix_weighted_injective {K : Type*} [Field K] {n : ℕ} {B : Fin n → ℕ}
    (hB : ∀ i, 1 ≤ B i)
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ boxMaxDeg B → (m : K) ≠ 0)
    (w : Fin n → K) (hw : ∀ i, w i ≠ 0)
    {r s : ℕ} (hrs : 2 * r + s ≤ boxMaxDeg B)
    (f : BoxPoly K B) (hf : IsHomogBox r f) (hzero : (wRaiseOp w)^[s] f = 0) :
    f = 0 := by
  let g : BoxPoly K B := scaleBox (fun i => (w i)⁻¹) f
  have hfg : scaleBox w g = f := by
    funext e
    simp only [scaleBox, g, ← mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∏ i : Fin n, w i ^ (e i).val * (w i)⁻¹ ^ (e i).val = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      rw [← mul_pow, mul_inv_cancel₀ (hw i), one_pow]
    rw [h1, one_mul]
  have hg_hom : IsHomogBox r g := by
    intro e hne; simp [g, scaleBox, hf e hne]
  have hrg : raisePow s g = 0 := by
    rw [← hfg, wRaisePow_scaleBox] at hzero
    funext e
    have he := congrFun hzero e
    simp only [scaleBox, Pi.zero_apply] at he
    have hprod_ne : (∏ i : Fin n, w i ^ (e i).val) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hw i)
    exact (mul_eq_zero.mp he).resolve_left hprod_ne
  have hg0 : g = 0 := mixedRadix_hardLefschetz_injective hB hchar r s hrs g hg_hom hrg
  rw [← hfg, hg0]; funext e; simp [scaleBox]

/-- Multidegree homogeneity predicate: `f` is supported only on multi-indices with
`∀ a, boxDeg (e a) = r a`. -/
def IsMultihomog {K : Type*} [Zero K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (r : Fin t → ℕ) (f : MBoxPoly K B) : Prop :=
  ∀ e : MBoxIdx B, (∃ a, boxDeg (e a) ≠ r a) → f e = 0

private lemma mRaiseOp_iter_eq_slice {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (w : ∀ a : Fin t, Fin (k a) → K) (a : Fin t) (s : ℕ) (f : MBoxPoly K B) (e : MBoxIdx B) :
    (mRaiseOp w a)^[s] f e =
      (wRaiseOp (w a))^[s] (fun x => f (Function.update e a x)) (e a) := by
  induction s generalizing e with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change wRaiseOp (w a) (fun x => (mRaiseOp w a)^[s] f (Function.update e a x)) (e a) = _
    congr 1
    funext x
    rw [ih (Function.update e a x)]
    simp only [Function.update_self, Function.update_idem]

private lemma isMultihomog_mRaiseOp_iter {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (w : ∀ a : Fin t, Fin (k a) → K) (a : Fin t) (s : ℕ) {r : Fin t → ℕ}
    {f : MBoxPoly K B} (hf : IsMultihomog r f) :
    IsMultihomog (Function.update r a (r a + s)) ((mRaiseOp w a)^[s] f) := by
  intro e ⟨a', ha'⟩
  rw [mRaiseOp_iter_eq_slice]
  by_cases ha : a' = a
  · subst ha
    simp only [Function.update_self] at ha'
    have hslice_hom : IsHomogBox (r a') (fun x => f (Function.update e a' x)) := by
      intro x hx
      apply hf
      exact ⟨a', by simpa using hx⟩
    have hw_hom : ∀ m (g : BoxPoly K (B a')), IsHomogBox (r a') g →
        IsHomogBox (r a' + m) ((wRaiseOp (w a'))^[m] g) := by
      intro m
      induction m with
      | zero => intro g hg; simpa using hg
      | succ m ihm =>
        intro g hg x hx
        rw [Function.iterate_succ_apply']
        simp only [wRaiseOp]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hpos
        · have h0 := ihm g hg (boxDec x i hpos) (by have := boxDeg_boxDec x i hpos; omega)
          rw [h0, mul_zero]
        · rfl
    exact hw_hom s _ hslice_hom (e a') ha'
  · simp only [Function.update_of_ne ha] at ha'
    have hslice0 : (fun x => f (Function.update e a x)) = 0 := by
      funext x
      apply hf
      exact ⟨a', by simpa [ha] using ha'⟩
    rw [hslice0]
    have h0 : ∀ m, (wRaiseOp (w a))^[m] (0 : BoxPoly K (B a)) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm]
        funext x; simp [wRaiseOp]
    rw [h0 s]; rfl

/-- Single-block injectivity of `(mRaiseOp w a)^[s]` on multihomogeneous polynomials! -/
theorem mRaiseOp_iter_injective {K : Type*} [Field K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (hB : ∀ a i, 1 ≤ B a i)
    (hchar : ∀ a (m : ℕ), 1 ≤ m → m ≤ boxMaxDeg (B a) → (m : K) ≠ 0)
    (w : ∀ a : Fin t, Fin (k a) → K) (hw : ∀ a i, w a i ≠ 0)
    (a : Fin t) {r : Fin t → ℕ} {s : ℕ} (hrs : 2 * r a + s ≤ boxMaxDeg (B a))
    (f : MBoxPoly K B) (hf : IsMultihomog r f) (hzero : (mRaiseOp w a)^[s] f = 0) :
    f = 0 := by
  funext e
  let g : BoxPoly K (B a) := fun x => f (Function.update e a x)
  have hg_hom : IsHomogBox (r a) g := by
    intro x hx
    exact hf (Function.update e a x) ⟨a, by simpa using hx⟩
  have hg_zero : (wRaiseOp (w a))^[s] g = 0 := by
    funext x
    have hx := congrFun hzero (Function.update e a x)
    rw [mRaiseOp_iter_eq_slice] at hx
    simpa [g, Function.update_self, Function.update_idem] using hx
  have hg0 : g = 0 := mixedRadix_weighted_injective (hB a) (hchar a) (w a) (hw a) hrs g hg_hom hg_zero
  have he := congrFun hg0 (e a)
  simpa [g, Function.update_eq_self] using he

/-- Tensor product of block-wise raising operators `∏_{a : Fin t} (mRaiseOp w a)^[s a]`. -/
def mRaiseProd {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (w : ∀ a : Fin t, Fin (k a) → K) (s : Fin t → ℕ) (f : MBoxPoly K B) : MBoxPoly K B :=
  (List.finRange t).foldr (fun a acc => (mRaiseOp w a)^[s a] acc) f

/-- **HEADLINE 2 — Multi-Block Tensor Hard Lefschetz (`mRaiseProd_injective`):**
For ANY `t` blocks with arbitrary mixed radices `B a i ≥ 1` and nonzero weights `w a i ≠ 0`,
`∏_{a=1}^t (X_{w_a})^{s_a}` is **INJECTIVE** on multidegree `r` whenever
`2 * r a + s a ≤ M(B a) < char K` for every block `a : Fin t`! -/
theorem mRaiseProd_injective {K : Type*} [Field K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (hB : ∀ a i, 1 ≤ B a i)
    (hchar : ∀ a (m : ℕ), 1 ≤ m → m ≤ boxMaxDeg (B a) → (m : K) ≠ 0)
    (w : ∀ a : Fin t, Fin (k a) → K) (hw : ∀ a i, w a i ≠ 0)
    {r s : Fin t → ℕ} (hrs : ∀ a, 2 * r a + s a ≤ boxMaxDeg (B a))
    (f : MBoxPoly K B) (hf : IsMultihomog r f) (hzero : mRaiseProd w s f = 0) :
    f = 0 := by
  unfold mRaiseProd at hzero
  have hfold : ∀ (l : List (Fin t)), l.Nodup →
      ∀ (r₀ : Fin t → ℕ) (g : MBoxPoly K B),
        (∀ a ∈ l, 2 * r₀ a + s a ≤ boxMaxDeg (B a)) →
        IsMultihomog r₀ g →
        l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) g = 0 →
        g = 0 := by
    intro l
    induction l with
    | nil => intro _ _ g _ _ hz; exact hz
    | cons a rest ih =>
      intro hnd r₀ g hhrs hg hz
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons] at hz
      -- `rest.foldr ... g` has multidegree `r₁` agreeing with `r₀` at `a` (since `a ∉ rest`)!
      have hdeg_fold : ∀ (l' : List (Fin t)), l'.Nodup → a ∉ l' →
          ∀ (r' : Fin t → ℕ) (g' : MBoxPoly K B), IsMultihomog r' g' →
            ∃ r₁ : Fin t → ℕ, r₁ a = r' a ∧
              IsMultihomog r₁ (l'.foldr (fun b acc => (mRaiseOp w b)^[s b] acc) g') := by
        intro l'
        induction l' with
        | nil => intro _ _ r' g' hg'; exact ⟨r', rfl, hg'⟩
        | cons b tl ihl =>
          intro hnd' ha' r' g' hg'
          rw [List.nodup_cons] at hnd'
          have hab : a ≠ b := fun h => ha' (h ▸ List.mem_cons_self)
          have hatl : a ∉ tl := fun h => ha' (List.mem_cons_of_mem b h)
          obtain ⟨r₁, hr₁a, hr₁⟩ := ihl hnd'.2 hatl r' g' hg'
          refine ⟨Function.update r₁ b (r₁ b + s b), ?_, isMultihomog_mRaiseOp_iter w b (s b) hr₁⟩
          rw [Function.update_of_ne hab, hr₁a]
      obtain ⟨r₁, hr₁a, hr₁⟩ := hdeg_fold rest hnd.2 hnd.1 r₀ g hg
      have hrest0 : rest.foldr (fun b acc => (mRaiseOp w b)^[s b] acc) g = 0 :=
        mRaiseOp_iter_injective hB hchar w hw a
          (by rw [hr₁a]; exact hhrs a List.mem_cons_self) _ hr₁ hz
      exact ih hnd.2 r₀ g (fun b hb => hhrs b (List.mem_cons_of_mem a hb)) hg hrest0
  exact hfold (List.finRange t) (List.nodup_finRange t) r f (fun a _ => hrs a) hf hzero

lemma varMul_smul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a)) (c : K) (f : MBoxPoly K B) :
    varMul hB rem a j (c • f) = c • varMul hB rem a j f := by
  funext e; simp only [varMul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma varMul_sum {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a))
    {ι : Type*} (s : Finset ι) (F : ι → MBoxPoly K B) :
    varMul hB rem a j (∑ x ∈ s, F x) = ∑ x ∈ s, varMul hB rem a j (F x) := by
  funext e
  simp only [varMul, Finset.sum_apply, Finset.mul_sum]
  split_ifs with h
  · rw [← Finset.sum_add_distrib]
  · simp

lemma polyMul_sum_right {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (A : MBoxPoly K B)
    {ι : Type*} (s : Finset ι) (F : ι → MBoxPoly K B) :
    polyMul hB rem A (∑ x ∈ s, F x) = ∑ x ∈ s, polyMul hB rem A (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyMul_zero_right]
  | insert x s hx ih => simp [Finset.sum_insert hx, polyMul_add_right, ih]

def multihomogPart {K : Type*} [Zero K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (r : Fin t → ℕ) (f : MBoxPoly K B) : MBoxPoly K B :=
  fun e => if ∀ a : Fin t, boxDeg (e a) = r a then f e else 0

/-- Extract the homogeneous part of total degree `d`. -/
def homogPart {K : Type*} [Zero K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (d : ℕ) (f : MBoxPoly K B) : MBoxPoly K B :=
  fun e => if mBoxTotalDeg e = d then f e else 0

lemma isMultihomog_multihomogPart {K : Type*} [Zero K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (r : Fin t → ℕ) (f : MBoxPoly K B) :
    IsMultihomog r (multihomogPart r f) := by
  intro e ⟨a, ha⟩
  unfold multihomogPart
  split_ifs with h
  · exact (ha (h a)).elim
  · rfl

lemma hasTotalDegLe_of_hasMultidegLe {K : Type*} [Zero K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} {D : Fin t → ℕ} {f : MBoxPoly K B}
    (hf : HasMultidegLe D f) : HasTotalDegLe (∑ a : Fin t, D a) f := by
  intro e he
  apply hf e
  by_contra hnot
  push Not at hnot
  have hle : mBoxTotalDeg e ≤ ∑ a : Fin t, D a := Finset.sum_le_sum fun a _ => hnot a
  omega

private lemma hasMultidegLe_of_hasTotalDegLe {K : Type*} [Zero K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} {D : ℕ} {f : MBoxPoly K B}
    (hf : HasTotalDegLe D f) : HasMultidegLe (fun _ => D) f := by
  intro e ⟨a, ha⟩
  dsimp only at ha
  apply hf e
  have hle : boxDeg (e a) ≤ mBoxTotalDeg e :=
    Finset.single_le_sum (f := fun b => boxDeg (e b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  omega

private lemma mBoxTotalDeg_mBoxDec {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (e : MBoxIdx B) (a : Fin t) (j : Fin (k a))
    (h : 0 < (e a j).val) :
    mBoxTotalDeg (mBoxDec e a j h) + 1 = mBoxTotalDeg e := by
  unfold mBoxTotalDeg
  have hsplit : ∀ f : Fin t → ℕ, ∑ b : Fin t, f b = f a + ∑ b ∈ Finset.univ.erase a, f b := by
    intro f; exact (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm
  rw [hsplit (fun b => boxDeg (mBoxDec e a j h b)), hsplit (fun b => boxDeg (e b))]
  have hrest : ∑ b ∈ Finset.univ.erase a, boxDeg (mBoxDec e a j h b) =
      ∑ b ∈ Finset.univ.erase a, boxDeg (e b) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : b ≠ a := (Finset.mem_erase.mp hb).1
    simp [mBoxDec, Function.update_of_ne hne]
  rw [hrest]
  have ha_dec : boxDeg (mBoxDec e a j h a) + 1 = boxDeg (e a) := by
    simp only [mBoxDec, Function.update_self]
    exact boxDeg_boxDec (e a) j h
  omega

private lemma boxDeg_le_boxDeg_mBoxTop {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (e : MBoxIdx B) (a : Fin t) (j : Fin (k a)) :
    boxDeg (e a) ≤ boxDeg (mBoxTop hB e a j a) := by
  unfold boxDeg mBoxTop
  simp only [Function.update_self]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i = j
  · subst hi; simp; have := (e a i).isLt; omega
  · simp [Function.update_of_ne hi]

private lemma mBoxTotalDeg_le_mBoxTop {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (e : MBoxIdx B) (a : Fin t) (j : Fin (k a)) :
    mBoxTotalDeg e ≤ mBoxTotalDeg (mBoxTop hB e a j) := by
  unfold mBoxTotalDeg
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : b = a
  · subst hb; exact boxDeg_le_boxDeg_mBoxTop hB e b j
  · simp [mBoxTop, Function.update_of_ne hb]

lemma hasMultidegLe_varMul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a))
    {D : Fin t → ℕ} {f : MBoxPoly K B} (hf : HasMultidegLe D f) :
    HasMultidegLe (Function.update D a (D a + 1)) (varMul hB rem a j f) := by
  intro e ⟨b, hb⟩
  unfold varMul
  have htop : f (mBoxTop hB e a j) = 0 := by
    apply hf; refine ⟨b, ?_⟩
    by_cases hba : b = a
    · subst hba
      simp only [Function.update_self] at hb
      have := boxDeg_le_boxDeg_mBoxTop hB e b j
      omega
    · simp only [Function.update_of_ne hba] at hb
      simpa [mBoxTop, Function.update_of_ne hba] using hb
  rw [htop, mul_zero, add_zero]
  split_ifs with hpos
  · apply hf; refine ⟨b, ?_⟩
    by_cases hba : b = a
    · subst hba
      simp only [Function.update_self] at hb
      have hdec : boxDeg (mBoxDec e b j hpos b) + 1 = boxDeg (e b) := by
        simp only [mBoxDec, Function.update_self]; exact boxDeg_boxDec (e b) j hpos
      omega
    · simp only [Function.update_of_ne hba] at hb
      simpa [mBoxDec, Function.update_of_ne hba] using hb
  · rfl

private lemma hasTotalDegLe_varMul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a))
    {d : ℕ} {f : MBoxPoly K B} (hf : HasTotalDegLe d f) :
    HasTotalDegLe (d + 1) (varMul hB rem a j f) := by
  intro e he
  unfold varMul
  have htop : f (mBoxTop hB e a j) = 0 := by
    apply hf; have := mBoxTotalDeg_le_mBoxTop hB e a j; omega
  rw [htop, mul_zero, add_zero]
  split_ifs with hpos
  · apply hf; have := mBoxTotalDeg_mBoxDec e a j hpos; omega
  · rfl

private lemma varMul_top_totalDeg_eq {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a))
    {d : ℕ} {f : MBoxPoly K B} (hf : HasTotalDegLe d f)
    (e : MBoxIdx B) (he : mBoxTotalDeg e = d + 1) :
    varMul hB rem a j f e = truncVarMul a j (homogPart d f) e := by
  unfold varMul truncVarMul
  have htop : f (mBoxTop hB e a j) = 0 := by
    apply hf; have := mBoxTotalDeg_le_mBoxTop hB e a j; omega
  rw [htop, mul_zero, add_zero]
  split_ifs with hpos
  · unfold homogPart
    have hdec := mBoxTotalDeg_mBoxDec e a j hpos
    have hd : mBoxTotalDeg (mBoxDec e a j hpos) = d := by omega
    simp [hd]
  · rfl

private lemma hasMultidegLe_monMul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (e₀ : MBoxIdx B)
    {s : Fin t → ℕ} {P : MBoxPoly K B} (hP : HasMultidegLe s P) :
    HasMultidegLe (fun a => boxDeg (e₀ a) + s a) (monMul hB rem e₀ P) := by
  unfold monMul
  have hiter : ∀ (a : Fin t) (j : Fin (k a)) (m : ℕ) (D : Fin t → ℕ) (g : MBoxPoly K B),
      HasMultidegLe D g →
      HasMultidegLe (Function.update D a (D a + m)) ((varMul hB rem a j)^[m] g) := by
    intro a j m
    induction m with
    | zero =>
      intro D g hg
      simpa [Function.update_eq_self] using hg
    | succ m ih =>
      intro D g hg
      rw [Function.iterate_succ_apply']
      have h1 := hasMultidegLe_varMul hB rem a j (ih D g hg)
      simpa [Function.update_idem, Nat.add_assoc] using h1
  have hfold : ∀ (l : List (Sigma fun a : Fin t => Fin (k a))),
      HasMultidegLe
        (fun a => (l.filter (fun p => p.1 = a)).foldr (fun p acc => (e₀ p.1 p.2).val + acc) (s a))
        (l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₀ p.1 p.2).val] acc) P) := by
    intro l
    induction l with
    | nil => simpa using hP
    | cons p tl ih =>
      simp only [List.foldr_cons]
      have hstep := hiter p.1 p.2 (e₀ p.1 p.2).val _ _ ih
      intro e ⟨b, hb⟩
      apply hstep e ⟨b, ?_⟩
      by_cases hbp : b = p.1
      · subst hbp
        dsimp only at hb ⊢
        simp only [Function.update_self]
        simp only [List.filter_cons, decide_true, ↓reduceIte, List.foldr_cons] at hb
        omega
      · dsimp only at hb ⊢
        simp only [Function.update_of_ne hbp]
        simp only [List.filter_cons, decide_eq_false_iff_not.mpr (Ne.symm hbp), Bool.false_eq_true, ↓reduceIte] at hb
        exact hb
  have hsum_all : ∀ a : Fin t,
      ((allCoords k).filter (fun p => p.1 = a)).foldr (fun p acc => (e₀ p.1 p.2).val + acc) (s a) =
      boxDeg (e₀ a) + s a := by
    intro a
    -- Use `List.foldr_add` via induction on `List.finRange`!
    have hfilt : ((allCoords k).filter (fun p => p.1 = a)) =
        (List.finRange (k a)).map (fun j => (⟨a, j⟩ : Sigma fun b => Fin (k b))) := by
      unfold allCoords
      rw [List.filter_flatMap]
      have hmap : ∀ (l : List (Fin t)), l.Nodup → a ∈ l →
          (l.flatMap fun b => ((List.finRange (k b)).map fun j => (⟨b, j⟩ : Sigma fun c => Fin (k c))).filter (fun p => p.1 = a)) =
          (List.finRange (k a)).map fun j => (⟨a, j⟩ : Sigma fun c => Fin (k c)) := by
        intro l
        induction l with
        | nil => intro _ hm; cases hm
        | cons b tl ih =>
          intro hnd hm
          rw [List.nodup_cons] at hnd
          simp only [List.flatMap_cons]
          by_cases hba : b = a
          · subst hba
            have hfilt_self : ((List.finRange (k b)).map fun j => (⟨b, j⟩ : Sigma fun c => Fin (k c))).filter (fun p => p.1 = b) =
                (List.finRange (k b)).map fun j => (⟨b, j⟩ : Sigma fun c => Fin (k c)) := by
              rw [List.filter_eq_self]; intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨j, _, rfl⟩; simp
            have hrest_nil : ∀ (l' : List (Fin t)), b ∉ l' →
                (l'.flatMap fun c => ((List.finRange (k c)).map fun j => (⟨c, j⟩ : Sigma fun d => Fin (k d))).filter (fun p => p.1 = b)) = [] := by
              intro l'; induction l' with
              | nil => intro _; rfl
              | cons c rs ihr =>
                intro hnot
                have hcb : c ≠ b := fun h => hnot (h ▸ List.mem_cons_self)
                have hnotr : b ∉ rs := fun h => hnot (List.mem_cons_of_mem c h)
                simp only [List.flatMap_cons, ihr hnotr, List.append_nil]
                rw [List.filter_eq_nil_iff]
                intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨j, _, rfl⟩; simp [hcb]
            rw [hfilt_self, hrest_nil tl hnd.1, List.append_nil]
          · have hnil : ((List.finRange (k b)).map fun j => (⟨b, j⟩ : Sigma fun c => Fin (k c))).filter (fun p => p.1 = a) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨j, _, rfl⟩; simp [hba]
            rw [hnil, List.nil_append]
            exact ih hnd.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm hba))
      exact hmap (List.finRange t) (List.nodup_finRange t) (List.mem_finRange a)
    rw [hfilt, List.foldr_map]
    have hfold_sum : ∀ (l : List (Fin (k a))),
        l.foldr (fun j acc => (e₀ a j).val + acc) (s a) = (l.map fun j => (e₀ a j).val).sum + s a := by
      intro l; induction l with
      | nil => simp
      | cons j tl ih => simp [ih, Nat.add_assoc]
    rw [hfold_sum]
    congr 1
  intro e ⟨b, hb⟩
  apply hfold (allCoords k) e ⟨b, ?_⟩
  dsimp only
  rw [hsum_all b]; exact hb

lemma hasMultidegLe_polyMul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) {R s : Fin t → ℕ} {A P : MBoxPoly K B}
    (hA : HasMultidegLe R A) (hP : HasMultidegLe s P) :
    HasMultidegLe (fun a => R a + s a) (polyMul hB rem A P) := by
  intro e ⟨b, hb⟩
  dsimp only at hb
  unfold polyMul
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun e₀ _ => ?_
  by_cases hle : boxDeg (e₀ b) ≤ R b
  · have hmon := hasMultidegLe_monMul hB rem e₀ hP e ⟨b, by dsimp only; omega⟩
    rw [hmon, mul_zero]
  · have hA0 : A e₀ = 0 := hA e₀ ⟨b, by omega⟩
    rw [hA0, zero_mul]

private lemma hasTotalDegLe_monMul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (e₀ : MBoxIdx B)
    {dP : ℕ} {P : MBoxPoly K B} (hP : HasTotalDegLe dP P) :
    HasTotalDegLe (mBoxTotalDeg e₀ + dP) (monMul hB rem e₀ P) := by
  unfold monMul
  have hiter : ∀ (a : Fin t) (j : Fin (k a)) (m d : ℕ) (g : MBoxPoly K B),
      HasTotalDegLe d g → HasTotalDegLe (d + m) ((varMul hB rem a j)^[m] g) := by
    intro a j m
    induction m with
    | zero => intro d g hg; simpa using hg
    | succ m ih =>
      intro d g hg
      rw [Function.iterate_succ_apply']
      have h1 := hasTotalDegLe_varMul hB rem a j (ih d g hg)
      simpa [Nat.add_assoc] using h1
  have hfold : ∀ (l : List (Sigma fun a : Fin t => Fin (k a))),
      HasTotalDegLe
        (l.foldr (fun p acc => (e₀ p.1 p.2).val + acc) dP)
        (l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₀ p.1 p.2).val] acc) P) := by
    intro l
    induction l with
    | nil => exact hP
    | cons p tl ih =>
      simp only [List.foldr_cons]
      have h1 := hiter p.1 p.2 (e₀ p.1 p.2).val _ _ ih
      simpa [Nat.add_comm] using h1
  have hsum_all : (allCoords k).foldr (fun p acc => (e₀ p.1 p.2).val + acc) dP = mBoxTotalDeg e₀ + dP := by
    have hfold_add : ∀ {α : Type} (l : List α) (f : α → ℕ) (init : ℕ),
        l.foldr (fun x acc => f x + acc) init = (l.map f).sum + init := by
      intro α l f init; induction l with
      | nil => simp
      | cons x tl ih => simp [ih, Nat.add_assoc]
    rw [hfold_add (allCoords k) (fun p => (e₀ p.1 p.2).val) dP]
    unfold allCoords mBoxTotalDeg
    congr 1
    have hsum_flat : ∀ {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ),
        ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
      intro α β l f g; induction l with
      | nil => simp
      | cons a tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    rw [hsum_flat]
    simp only [List.map_map, Function.comp_def]
    have hinner : ∀ a : Fin t, ((List.finRange (k a)).map fun j => (e₀ a j).val).sum = boxDeg (e₀ a) := by
      intro a; unfold boxDeg; rw [← Fin.sum_univ_def]
    simp only [hinner]
    rw [← Fin.sum_univ_def]
  rw [← hsum_all]
  exact hfold (allCoords k)

private lemma hasTotalDegLe_polyMul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) {dA dP : ℕ} {A P : MBoxPoly K B}
    (hA : HasTotalDegLe dA A) (hP : HasTotalDegLe dP P) :
    HasTotalDegLe (dA + dP) (polyMul hB rem A P) := by
  intro e he
  unfold polyMul
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun e₀ _ => ?_
  by_cases hle : mBoxTotalDeg e₀ ≤ dA
  · have hmon := hasTotalDegLe_monMul hB rem e₀ hP e (by omega)
    rw [hmon, mul_zero]
  · have hA0 : A e₀ = 0 := hA e₀ (by omega)
    rw [hA0, zero_mul]

private lemma monMul_top_totalDeg_eq {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (e₀ : MBoxIdx B)
    {dP : ℕ} {P : MBoxPoly K B} (hP : HasTotalDegLe dP P)
    (e : MBoxIdx B) (he : mBoxTotalDeg e = mBoxTotalDeg e₀ + dP) :
    monMul hB rem e₀ P e = monMul hB (fun _ _ _ => 0) e₀ (homogPart dP P) e := by
  -- Step-by-step equality on the top total-degree layer for `varMul`!
  have hstep : ∀ (a : Fin t) (j : Fin (k a)) (d : ℕ) (g₁ g₂ : MBoxPoly K B),
      HasTotalDegLe d g₁ → HasTotalDegLe d g₂ →
      (∀ e', mBoxTotalDeg e' = d → g₁ e' = g₂ e') →
      ∀ e', mBoxTotalDeg e' = d + 1 →
        varMul hB rem a j g₁ e' = varMul hB (fun _ _ _ => 0) a j g₂ e' := by
    intro a j d g₁ g₂ hg₁ hg₂ heq e' he'
    rw [varMul_top_totalDeg_eq hB rem a j hg₁ e' he',
        varMul_top_totalDeg_eq hB (fun _ _ _ => 0) a j hg₂ e' he']
    unfold truncVarMul
    split_ifs with hpos
    · unfold homogPart
      have hdec : mBoxTotalDeg (mBoxDec e' a j hpos) = d := by
        have := mBoxTotalDeg_mBoxDec e' a j hpos; omega
      simp [hdec, heq _ hdec]
    · rfl
  have hiter : ∀ (a : Fin t) (j : Fin (k a)) (m d : ℕ) (g₁ g₂ : MBoxPoly K B),
      HasTotalDegLe d g₁ → HasTotalDegLe d g₂ →
      (∀ e', mBoxTotalDeg e' = d → g₁ e' = g₂ e') →
      ∀ e', mBoxTotalDeg e' = d + m →
        (varMul hB rem a j)^[m] g₁ e' = (varMul hB (fun _ _ _ => 0) a j)^[m] g₂ e' := by
    intro a j m
    induction m with
    | zero => intro d g₁ g₂ _ _ heq e' he'; exact heq e' (by simpa using he')
    | succ m ih =>
      intro d g₁ g₂ hg₁ hg₂ heq e' he'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hdeg1 : HasTotalDegLe (d + m) ((varMul hB rem a j)^[m] g₁) := by
        clear ih heq he'
        induction m with
        | zero => simpa using hg₁
        | succ m ihm => rw [Function.iterate_succ_apply']; simpa [Nat.add_assoc] using hasTotalDegLe_varMul hB rem a j ihm
      have hdeg2 : HasTotalDegLe (d + m) ((varMul hB (fun _ _ _ => 0) a j)^[m] g₂) := by
        clear ih heq he' hdeg1
        induction m with
        | zero => simpa using hg₂
        | succ m ihm => rw [Function.iterate_succ_apply']; simpa [Nat.add_assoc] using hasTotalDegLe_varMul hB (fun _ _ _ => 0) a j ihm
      exact hstep a j (d + m) _ _ hdeg1 hdeg2 (ih d g₁ g₂ hg₁ hg₂ heq) e' (by omega)
  have hfold : ∀ (l : List (Sigma fun a : Fin t => Fin (k a))),
      let d_l := l.foldr (fun p acc => (e₀ p.1 p.2).val + acc) dP
      HasTotalDegLe d_l (l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₀ p.1 p.2).val] acc) P) ∧
      HasTotalDegLe d_l (l.foldr (fun p acc => (varMul hB (fun _ _ _ => 0) p.1 p.2)^[(e₀ p.1 p.2).val] acc) (homogPart dP P)) ∧
      (∀ e', mBoxTotalDeg e' = d_l →
        l.foldr (fun p acc => (varMul hB rem p.1 p.2)^[(e₀ p.1 p.2).val] acc) P e' =
        l.foldr (fun p acc => (varMul hB (fun _ _ _ => 0) p.1 p.2)^[(e₀ p.1 p.2).val] acc) (homogPart dP P) e') := by
    intro l
    induction l with
    | nil =>
      refine ⟨hP, ?_, ?_⟩
      · intro e' he'
        simp only [List.foldr_nil] at he' ⊢
        unfold homogPart; split_ifs with h
        · omega
        · rfl
      · intro e' he'
        simp only [List.foldr_nil] at he' ⊢
        unfold homogPart; simp [he']
    | cons p tl ih =>
      rcases ih with ⟨hdeg1, hdeg2, heq⟩
      have hiter_deg : ∀ (rem' : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a)) (m d : ℕ) (g : MBoxPoly K B),
          HasTotalDegLe d g → HasTotalDegLe (m + d) ((varMul hB rem' a j)^[m] g) := by
        intro rem' a j m d g hg
        induction m with
        | zero => simpa using hg
        | succ m ihm => rw [Function.iterate_succ_apply']; simpa [Nat.add_assoc, Nat.add_comm] using hasTotalDegLe_varMul hB rem' a j ihm
      refine ⟨hiter_deg rem p.1 p.2 _ _ _ hdeg1, hiter_deg (fun _ _ _ => 0) p.1 p.2 _ _ _ hdeg2, ?_⟩
      intro e' he'
      simp only [List.foldr_cons] at he' ⊢
      exact hiter p.1 p.2 (e₀ p.1 p.2).val _ _ _ hdeg1 hdeg2 heq e' (by omega)
  have hsum_all : (allCoords k).foldr (fun p acc => (e₀ p.1 p.2).val + acc) dP = mBoxTotalDeg e₀ + dP := by
    have hfold_add : ∀ {α : Type} (l : List α) (f : α → ℕ) (init : ℕ),
        l.foldr (fun x acc => f x + acc) init = (l.map f).sum + init := by
      intro α l f init; induction l with
      | nil => simp
      | cons x tl ih => simp [ih, Nat.add_assoc]
    rw [hfold_add (allCoords k) (fun p => (e₀ p.1 p.2).val) dP]
    unfold allCoords mBoxTotalDeg
    congr 1
    have hsum_flat : ∀ {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ),
        ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
      intro α β l f g; induction l with
      | nil => simp
      | cons a tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    rw [hsum_flat]
    simp only [List.map_map, Function.comp_def]
    have hinner : ∀ a : Fin t, ((List.finRange (k a)).map fun j => (e₀ a j).val).sum = boxDeg (e₀ a) := by
      intro a; unfold boxDeg; rw [← Fin.sum_univ_def]
    simp only [hinner]; rw [← Fin.sum_univ_def]
  exact (hfold (allCoords k)).2.2 e (by rw [hsum_all]; exact he)

lemma polyMul_top_totalDeg_eq {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) {dA dP : ℕ} {A P : MBoxPoly K B}
    (hA : HasTotalDegLe dA A) (hP : HasTotalDegLe dP P)
    (e : MBoxIdx B) (he : mBoxTotalDeg e = dA + dP) :
    polyMul hB rem A P e = polyMul hB (fun _ _ _ => 0) (homogPart dA A) (homogPart dP P) e := by
  unfold polyMul
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  by_cases hEq : mBoxTotalDeg e₀ = dA
  · have hL : homogPart dA A e₀ = A e₀ := by unfold homogPart; simp [hEq]
    rw [hL, monMul_top_totalDeg_eq hB rem e₀ hP e (by omega)]
  · have hR0 : homogPart dA A e₀ = 0 := by unfold homogPart; simp [hEq]
    rw [hR0, zero_mul]
    by_cases hlt : mBoxTotalDeg e₀ < dA
    · have hmon := hasTotalDegLe_monMul hB rem e₀ hP e (by omega)
      rw [hmon, mul_zero]
    · have hA0 : A e₀ = 0 := hA e₀ (by omega)
      rw [hA0, zero_mul]

lemma mRaiseOp_eq_sum_varMul_zero {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (w : ∀ a : Fin t, Fin (k a) → K) (a : Fin t) (f : MBoxPoly K B) :
    mRaiseOp w a f = ∑ j : Fin (k a), w a j • varMul hB (fun _ _ _ => 0) a j f := by
  funext e
  simp only [mRaiseOp, wRaiseOp, varMul, mBoxDec, zero_mul, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private lemma mRaiseOp_polyMul_zero_right {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (w : ∀ a : Fin t, Fin (k a) → K) (a : Fin t) (A Q : MBoxPoly K B) :
    mRaiseOp w a (polyMul hB (fun _ _ _ => 0) A Q) =
      polyMul hB (fun _ _ _ => 0) A (mRaiseOp w a Q) := by
  rw [mRaiseOp_eq_sum_varMul_zero hB, mRaiseOp_eq_sum_varMul_zero hB, polyMul_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polyMul_smul_right, varMul_polyMul_right]

private lemma mRaiseProd_polyMul_zero_right {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (w : ∀ a : Fin t, Fin (k a) → K) (s : Fin t → ℕ) (A Q : MBoxPoly K B) :
    mRaiseProd w s (polyMul hB (fun _ _ _ => 0) A Q) =
      polyMul hB (fun _ _ _ => 0) A (mRaiseProd w s Q) := by
  unfold mRaiseProd
  have hiter : ∀ (a : Fin t) (m : ℕ) (Q' : MBoxPoly K B),
      (mRaiseOp w a)^[m] (polyMul hB (fun _ _ _ => 0) A Q') =
      polyMul hB (fun _ _ _ => 0) A ((mRaiseOp w a)^[m] Q') := by
    intro a m
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro Q'; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mRaiseOp_polyMul_zero_right]
  have hfold : ∀ (l : List (Fin t)),
      l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) (polyMul hB (fun _ _ _ => 0) A Q) =
      polyMul hB (fun _ _ _ => 0) A (l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) Q) := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih => simp only [List.foldr_cons, ih, hiter]
  exact hfold _

theorem polyMul_zero_mRaiseProd {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (w : ∀ a : Fin t, Fin (k a) → K) (s : Fin t → ℕ) (A : MBoxPoly K B) :
    polyMul hB (fun _ _ _ => 0) A (mRaiseProd w s (mBoxOne hB)) = mRaiseProd w s A := by
  rw [← mRaiseProd_polyMul_zero_right, polyMul_one_right]

private lemma mRaiseOp_smul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (w : ∀ a : Fin t, Fin (k a) → K)
    (a : Fin t) (c : K) (f : MBoxPoly K B) :
    mRaiseOp w a (c • f) = c • mRaiseOp w a f := by
  funext e
  simp only [mRaiseOp, wRaiseOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private lemma mRaiseProd_smul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (w : ∀ a : Fin t, Fin (k a) → K)
    (s : Fin t → ℕ) (c : K) (f : MBoxPoly K B) :
    mRaiseProd w s (c • f) = c • mRaiseProd w s f := by
  unfold mRaiseProd
  have hiter : ∀ (a : Fin t) (m : ℕ) (g : MBoxPoly K B),
      (mRaiseOp w a)^[m] (c • g) = c • (mRaiseOp w a)^[m] g := by
    intro a m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro g; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mRaiseOp_smul]
  have hfold : ∀ (l : List (Fin t)),
      l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) (c • f) =
      c • l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) f := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih => simp only [List.foldr_cons, ih, hiter]
  exact hfold _

lemma mRaiseProd_multihomogPart_comm {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (w : ∀ a : Fin t, Fin (k a) → K)
    (s r : Fin t → ℕ) (f : MBoxPoly K B) :
    mRaiseProd w s (multihomogPart r f) = multihomogPart (fun a => r a + s a) (mRaiseProd w s f) := by
  have hstep : ∀ (a : Fin t) (r₀ : Fin t → ℕ) (g : MBoxPoly K B),
      mRaiseOp w a (multihomogPart r₀ g) =
        multihomogPart (Function.update r₀ a (r₀ a + 1)) (mRaiseOp w a g) := by
    intro a r₀ g
    funext e
    dsimp only [mRaiseOp, wRaiseOp, multihomogPart]
    by_cases hdeg : ∀ b : Fin t, boxDeg (e b) = Function.update r₀ a (r₀ a + 1) b
    · have hrhs : (if ∀ b : Fin t, boxDeg (e b) = Function.update r₀ a (r₀ a + 1) b then
          ∑ j : Fin (k a), if h : 0 < (e a j).val then w a j * g (Function.update e a (boxDec (e a) j h)) else 0
          else 0) =
          ∑ j : Fin (k a), if h : 0 < (e a j).val then w a j * g (Function.update e a (boxDec (e a) j h)) else 0 := by
        simp [hdeg]
      rw [hrhs]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hpos : 0 < (e a j).val
      · rw [dite_eq_left hpos, dite_eq_left hpos]
        have hdec : ∀ b : Fin t, boxDeg (Function.update e a (boxDec (e a) j hpos) b) = r₀ b := by
          intro b
          by_cases hba : b = a
          · subst hba
            have hb := hdeg b; simp only [Function.update_self] at hb ⊢
            have := boxDeg_boxDec (e b) j hpos; omega
          · have hb := hdeg b; simp only [Function.update_of_ne hba] at hb ⊢; exact hb
        simp [hdec]
      · rw [dite_eq_right hpos, dite_eq_right hpos]
    · have hrhs : (if ∀ b : Fin t, boxDeg (e b) = Function.update r₀ a (r₀ a + 1) b then
          ∑ j : Fin (k a), if h : 0 < (e a j).val then w a j * g (Function.update e a (boxDec (e a) j h)) else 0
          else 0) = 0 := by
        simp [hdeg]
      rw [hrhs]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hpos : 0 < (e a j).val
      · rw [dite_eq_left hpos]
        have hnot : ¬(∀ b : Fin t, boxDeg (Function.update e a (boxDec (e a) j hpos) b) = r₀ b) := by
          intro hall; apply hdeg; intro b
          by_cases hba : b = a
          · subst hba
            have hb := hall b; simp only [Function.update_self] at hb ⊢
            have := boxDeg_boxDec (e b) j hpos; omega
          · have hb := hall b; simp only [Function.update_of_ne hba] at hb ⊢; exact hb
        simp [hnot]
      · rw [dite_eq_right hpos]
  have hiter : ∀ (a : Fin t) (m : ℕ) (r₀ : Fin t → ℕ) (g : MBoxPoly K B),
      (mRaiseOp w a)^[m] (multihomogPart r₀ g) =
        multihomogPart (Function.update r₀ a (r₀ a + m)) ((mRaiseOp w a)^[m] g) := by
    intro a m
    induction m with
    | zero => intro r₀ g; simp [Function.update_eq_self]
    | succ m ih =>
      intro r₀ g
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
      simp [Function.update_idem, Nat.add_assoc]
  unfold mRaiseProd
  have hfold : ∀ (l : List (Fin t)), l.Nodup →
      l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) (multihomogPart r f) =
      multihomogPart (fun a => if a ∈ l then r a + s a else r a)
        (l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) f) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons, ih hnd.2, hiter]
      congr 1; funext b
      by_cases hba : b = a
      · subst hba; simp [hnd.1]
      · simp [hba]
  rw [hfold (List.finRange t) (List.nodup_finRange t)]
  congr 1; funext a; simp [List.mem_finRange]

/-- Multi-block Hard Lefschetz injectivity lifted from multihomogeneous to all `HasMultidegLe R` polynomials. -/
theorem mRaiseProd_injective_of_multidegLe {K : Type*} [Field K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (hB : ∀ a i, 1 ≤ B a i)
    (hchar : ∀ a (m : ℕ), 1 ≤ m → m ≤ boxMaxDeg (B a) → (m : K) ≠ 0)
    (w : ∀ a : Fin t, Fin (k a) → K) (hw : ∀ a i, w a i ≠ 0)
    {R s : Fin t → ℕ} (hRs : ∀ a, 2 * R a + s a ≤ boxMaxDeg (B a))
    (g : MBoxPoly K B) (hg : HasMultidegLe R g) (hzero : mRaiseProd w s g = 0) :
    g = 0 := by
  funext e₀
  by_cases hle : ∀ a : Fin t, boxDeg (e₀ a) ≤ R a
  · let r : Fin t → ℕ := fun a => boxDeg (e₀ a)
    have hmp0 : mRaiseProd w s (multihomogPart r g) = 0 := by
      rw [mRaiseProd_multihomogPart_comm, hzero]
      funext e; unfold multihomogPart; split_ifs <;> rfl
    have hgr0 : multihomogPart r g = 0 :=
      mRaiseProd_injective hB hchar w hw
        (fun a => by have := hle a; have := hRs a; dsimp [r]; omega)
        (multihomogPart r g) (isMultihomog_multihomogPart r g) hmp0
    have he := congrFun hgr0 e₀
    simpa [multihomogPart, r] using he
  · push Not at hle
    exact hg e₀ hle

private lemma truncVarMul_mRaiseOp_comm {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (w : ∀ a : Fin t, Fin (k a) → K) (a₀ : Fin t) (j₀ : Fin (k a₀)) (a : Fin t) (f : MBoxPoly K B) :
    truncVarMul a₀ j₀ (mRaiseOp w a f) = mRaiseOp w a (truncVarMul a₀ j₀ f) := by
  have htr : ∀ (a' : Fin t) (j' : Fin (k a')) (g : MBoxPoly K B),
      truncVarMul a' j' g = varMul hB (fun _ _ _ => 0) a' j' g := by
    intro a' j' g; funext e; simp [truncVarMul, varMul]
  rw [htr, htr, mRaiseOp_eq_sum_varMul_zero hB, mRaiseOp_eq_sum_varMul_zero hB, varMul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [varMul_smul, varMul_comm]

private lemma truncVarMul_mRaiseProd_comm {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (w : ∀ a : Fin t, Fin (k a) → K) (a₀ : Fin t) (j₀ : Fin (k a₀)) (s : Fin t → ℕ) (f : MBoxPoly K B) :
    truncVarMul a₀ j₀ (mRaiseProd w s f) = mRaiseProd w s (truncVarMul a₀ j₀ f) := by
  unfold mRaiseProd
  have hiter : ∀ (a : Fin t) (m : ℕ) (g : MBoxPoly K B),
      truncVarMul a₀ j₀ ((mRaiseOp w a)^[m] g) = (mRaiseOp w a)^[m] (truncVarMul a₀ j₀ g) := by
    intro a m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro g; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        truncVarMul_mRaiseOp_comm hB, ih]
  have hfold : ∀ (l : List (Fin t)),
      truncVarMul a₀ j₀ (l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) f) =
      l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) (truncVarMul a₀ j₀ f) := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih => simp only [List.foldr_cons, hiter, ih]
  exact hfold _

/-- **Shrunk-Box Hard Lefschetz Injectivity Lemma:**
If `g` vanishes whenever `(e a₀ j₀).val + 1 = B a₀ j₀` and has `HasMultidegLe R g`, and
`2 * R a + s a + 1 ≤ M(B a)` for all `a`, then `truncVarMul a₀ j₀ (mRaiseProd w s g) = 0 → g = 0`!
This recovers the exact `-1` in `⌊(M - 1 - s) / 2⌋` by projecting onto the shrunk box `B' a₀ j₀ = B a₀ j₀ - 1`. -/
theorem truncVarMul_mRaiseProd_injective_of_multidegLe {K : Type*} [Field K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (hB : ∀ a i, 1 ≤ B a i)
    (hchar : ∀ a (m : ℕ), 1 ≤ m → m ≤ boxMaxDeg (B a) → (m : K) ≠ 0)
    (w : ∀ a : Fin t, Fin (k a) → K) (hw : ∀ a i, w a i ≠ 0)
    (a₀ : Fin t) (j₀ : Fin (k a₀))
    {R s : Fin t → ℕ} (hRs : ∀ a, 2 * R a + s a + 1 ≤ boxMaxDeg (B a))
    (g : MBoxPoly K B) (hg_deg : HasMultidegLe R g)
    (hg_lt : ∀ e : MBoxIdx B, g e ≠ 0 → (e a₀ j₀).val + 1 < B a₀ j₀)
    (hzero : truncVarMul a₀ j₀ (mRaiseProd w s g) = 0) :
    g = 0 := by
  by_cases hB2 : B a₀ j₀ ≤ 1
  · funext e
    by_contra hne
    have := hg_lt e hne
    omega
  · -- Shrink coordinate `(a₀, j₀)` from `B a₀ j₀` to `B a₀ j₀ - 1 ≥ 1`!
    let B' : ∀ a : Fin t, Fin (k a) → ℕ :=
      Function.update B a₀ (Function.update (B a₀) j₀ (B a₀ j₀ - 1))
    have hB' : ∀ a i, 1 ≤ B' a i := by
      intro a i; dsimp [B']
      by_cases ha : a = a₀
      · subst ha; simp only [Function.update_self]
        by_cases hi : i = j₀
        · subst hi; simp only [Function.update_self]; omega
        · simp only [Function.update_of_ne hi]; exact hB a i
      · simp only [Function.update_of_ne ha]; exact hB a i
    have hB'_le : ∀ a i, B' a i ≤ B a i := by
      intro a i; dsimp [B']
      by_cases ha : a = a₀
      · subst ha; simp only [Function.update_self]
        by_cases hi : i = j₀
        · subst hi; simp only [Function.update_self]; omega
        · simp only [Function.update_of_ne hi]; exact le_rfl
      · simp only [Function.update_of_ne ha]; exact le_rfl
    have hmax_a0 : boxMaxDeg (B' a₀) + 1 = boxMaxDeg (B a₀) := by
      unfold boxMaxDeg
      have hsplit : ∀ f : Fin (k a₀) → ℕ, ∑ i : Fin (k a₀), f i =
          f j₀ + ∑ i ∈ Finset.univ.erase j₀, f i := fun f =>
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)).symm
      rw [hsplit (fun i => B' a₀ i - 1), hsplit (fun i => B a₀ i - 1)]
      have hrest : ∑ i ∈ Finset.univ.erase j₀, (B' a₀ i - 1) =
          ∑ i ∈ Finset.univ.erase j₀, (B a₀ i - 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
        simp [B', Function.update_of_ne hne]
      rw [hrest]
      have hself : B' a₀ j₀ - 1 + 1 = B a₀ j₀ - 1 := by simp [B']; omega
      omega
    have hmax_ne : ∀ a : Fin t, a ≠ a₀ → boxMaxDeg (B' a) = boxMaxDeg (B a) := by
      intro a ha; unfold boxMaxDeg; refine Finset.sum_congr rfl fun i _ => ?_; simp [B', Function.update_of_ne ha]
    have hmax_le : ∀ a : Fin t, boxMaxDeg (B' a) ≤ boxMaxDeg (B a) := by
      intro a; by_cases ha : a = a₀
      · subst ha; omega
      · rw [hmax_ne a ha]
    -- Embed `MBoxIdx B'` into `MBoxIdx B` preserving all coordinate values!
    let embed : MBoxIdx B' → MBoxIdx B :=
      fun e' a i => ⟨(e' a i).val, Nat.lt_of_lt_of_le (e' a i).isLt (hB'_le a i)⟩
    have hembed_deg : ∀ (e' : MBoxIdx B') (a : Fin t), boxDeg (embed e' a) = boxDeg (e' a) := by
      intro e' a; rfl
    have hembed_lt : ∀ e' : MBoxIdx B', (embed e' a₀ j₀).val + 1 < B a₀ j₀ := by
      intro e'
      have h1 := (e' a₀ j₀).isLt
      have h2 : B' a₀ j₀ = B a₀ j₀ - 1 := by simp [B']
      dsimp [embed]; omega
    -- Pullback `g' : MBoxPoly K B' := fun e' => g (embed e')`.
    let g' : MBoxPoly K B' := fun e' => g (embed e')
    have hg'_deg : HasMultidegLe R g' := by
      intro e' ⟨a, ha⟩
      exact hg_deg (embed e') ⟨a, by rw [hembed_deg]; exact ha⟩
    -- Key compatibility: `(mRaiseOp w a (fun e' => F (embed e'))) e' = (mRaiseOp w a F) (embed e')`!
    have hpull_step : ∀ (a : Fin t) (F : MBoxPoly K B) (e' : MBoxIdx B'),
        mRaiseOp w a (fun x : MBoxIdx B' => F (embed x)) e' = mRaiseOp w a F (embed e') := by
      intro a F e'
      unfold mRaiseOp wRaiseOp
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hpos : 0 < (e' a j).val
      · have hpos' : 0 < (embed e' a j).val := hpos
        rw [dite_eq_left hpos, dite_eq_left hpos']
        congr 1
        dsimp only
        congr 1
        funext b i
        by_cases hb : b = a
        · subst hb
          by_cases hi : i = j
          · subst hi; ext; simp [embed, boxDec]
          · ext; simp [embed, boxDec, Function.update_of_ne hi]
        · ext; simp [embed, Function.update_of_ne hb]
      · have hpos' : ¬(0 < (embed e' a j).val) := hpos
        rw [dite_eq_right hpos, dite_eq_right hpos']
    have hpull_iter : ∀ (a : Fin t) (m : ℕ) (F : MBoxPoly K B) (e' : MBoxIdx B'),
        ((mRaiseOp w a)^[m] (fun x : MBoxIdx B' => F (embed x))) e' = ((mRaiseOp w a)^[m] F) (embed e') := by
      intro a m
      induction m with
      | zero => intro F e'; rfl
      | succ m ih =>
        intro F e'
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hfun : (mRaiseOp w a)^[m] (fun x : MBoxIdx B' => F (embed x)) =
            fun x : MBoxIdx B' => ((mRaiseOp w a)^[m] F) (embed x) := funext (ih F)
        rw [hfun, hpull_step]
    have hpull_prod : ∀ e' : MBoxIdx B', mRaiseProd w s g' e' = mRaiseProd w s g (embed e') := by
      unfold mRaiseProd
      have hfold : ∀ (l : List (Fin t)) (e' : MBoxIdx B'),
          l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) g' e' =
          l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) g (embed e') := by
        intro l
        induction l with
        | nil => intro e'; rfl
        | cons a tl ih =>
          intro e'
          simp only [List.foldr_cons]
          have hfun : tl.foldr (fun b acc => (mRaiseOp w b)^[s b] acc) g' =
              fun x : MBoxIdx B' => tl.foldr (fun b acc => (mRaiseOp w b)^[s b] acc) g (embed x) :=
            funext ih
          rw [hfun, hpull_iter]
      exact hfold _
    -- From `truncVarMul a₀ j₀ (mRaiseProd w s g) = 0`, we get `mRaiseProd w s g (embed e') = 0`!
    have hg'_zero : mRaiseProd w s g' = 0 := by
      funext e'
      rw [hpull_prod]
      have hlt := hembed_lt e'
      have hz := congrFun hzero (mBoxInc (embed e') a₀ j₀ hlt)
      have hpos : 0 < (mBoxInc (embed e') a₀ j₀ hlt a₀ j₀).val := by simp [mBoxInc, boxInc]
      have hdec_inc : mBoxDec (mBoxInc (embed e') a₀ j₀ hlt) a₀ j₀ hpos = embed e' := by
        funext b i
        by_cases hb : b = a₀
        · subst hb
          by_cases hi : i = j₀
          · subst hi; ext; simp [mBoxDec, mBoxInc, boxDec, boxInc]
          · simp [mBoxDec, mBoxInc, boxDec, boxInc]
        · simp [mBoxDec, mBoxInc, Function.update_of_ne hb]
      simp only [truncVarMul, Pi.zero_apply] at hz
      rw [dite_eq_left hpos, hdec_inc] at hz
      exact hz
    have hRs' : ∀ a, 2 * R a + s a ≤ boxMaxDeg (B' a) := by
      intro a; have := hRs a
      by_cases ha : a = a₀
      · subst ha; omega
      · rw [hmax_ne a ha]; omega
    have hchar' : ∀ a (m : ℕ), 1 ≤ m → m ≤ boxMaxDeg (B' a) → (m : K) ≠ 0 :=
      fun a m hm1 hm2 => hchar a m hm1 (le_trans hm2 (hmax_le a))
    have hg'0 : g' = 0 := mRaiseProd_injective_of_multidegLe hB' hchar' w hw hRs' g' hg'_deg hg'_zero
    funext e
    by_cases hlt : (e a₀ j₀).val + 1 < B a₀ j₀
    · let e' : MBoxIdx B' := fun a i => ⟨(e a i).val, by
        dsimp [B']
        by_cases ha : a = a₀
        · subst ha; simp only [Function.update_self]
          by_cases hi : i = j₀
          · subst hi; simp only [Function.update_self]; omega
          · simp only [Function.update_of_ne hi]; exact (e a i).isLt
        · simp only [Function.update_of_ne ha]; exact (e a i).isLt⟩
      have he_eq : embed e' = e := by funext a i; rfl
      have h0 := congrFun hg'0 e'
      simpa [g', he_eq] using h0
    · by_contra hne
      exact hlt (hg_lt e hne)

/-! ### Dynamic Polynomial Calculus (Multidegree & Total-Degree) Lockout Theorems -/

/-- Helper: if `P` has `HasMultidegLe s P` and its multidegree-`s` part is `c • mRaiseProd w s 1`,
then its total-degree-`∑ s` part IS `c • mRaiseProd w s 1`. -/
private lemma homogPart_eq_top_of_multideg {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (w : ∀ a : Fin t, Fin (k a) → K) (s : Fin t → ℕ) (c : K) (P : MBoxPoly K B)
    (hP_deg : HasMultidegLe s P)
    (hP_top : ∀ e : MBoxIdx B, (∀ a : Fin t, boxDeg (e a) = s a) →
      P e = c * mRaiseProd w s (mBoxOne hB) e) :
    homogPart (∑ a : Fin t, s a) P = c • mRaiseProd w s (mBoxOne hB) := by
  have hm_hom : IsMultihomog s (mRaiseProd w s (mBoxOne hB : MBoxPoly K B)) := by
    have h1 : IsMultihomog (fun _ => 0) (mBoxOne hB : MBoxPoly K B) := by
      intro e ⟨a, ha⟩
      unfold mBoxOne mBoxDelta
      have hne : e ≠ mBoxZero hB := by
        intro heq; subst heq; apply ha
        unfold mBoxZero boxZero boxDeg; simp
      simp [hne]
    have h2 := mRaiseProd_multihomogPart_comm w s (fun _ => 0) (mBoxOne hB : MBoxPoly K B)
    have hmp : multihomogPart (fun _ => 0) (mBoxOne hB : MBoxPoly K B) = mBoxOne hB := by
      funext e; unfold multihomogPart
      by_cases h : ∀ a, boxDeg (e a) = 0
      · simp [h]
      · push Not at h; simp [h1 e h, show ¬(∀ a, boxDeg (e a) = 0) from by push Not; exact h]
    rw [hmp] at h2
    have hs : (fun a => 0 + s a) = s := funext fun a => Nat.zero_add (s a)
    rw [hs] at h2
    rw [h2]
    exact isMultihomog_multihomogPart s _
  funext e
  unfold homogPart
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hsum : mBoxTotalDeg e = ∑ a : Fin t, s a
  · simp only [hsum, ↓reduceIte]
    by_cases hall : ∀ a : Fin t, boxDeg (e a) = s a
    · exact hP_top e hall
    · have hex : ∃ a : Fin t, s a < boxDeg (e a) := by
        by_contra hnot; push Not at hnot
        apply hall; intro a
        have hlt_imp : ¬(boxDeg (e a) < s a) := by
          intro hlt
          have hstrict : mBoxTotalDeg e < ∑ b : Fin t, s b :=
            Finset.sum_lt_sum (fun b _ => hnot b) ⟨a, Finset.mem_univ a, hlt⟩
          omega
        have hle_a := hnot a
        omega
      rw [hP_deg e hex, hm_hom e (by push Not at hall; exact hall), mul_zero]
  · simp only [hsum, ↓reduceIte]
    have hne : ∃ a : Fin t, boxDeg (e a) ≠ s a := by
      by_contra hall; push Not at hall
      apply hsum; unfold mBoxTotalDeg
      exact Finset.sum_congr rfl fun a _ => hall a
    rw [hm_hom e hne, mul_zero]

private lemma mRaiseProd_support_a0 {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (w : ∀ a : Fin t, Fin (k a) → K)
    (s : Fin t → ℕ) (a₀ : Fin t) (f0 : MBoxPoly K B) (m0 : ℕ)
    (hf0 : ∀ x : MBoxIdx B, f0 x ≠ 0 → boxDeg (x a₀) = m0)
    (e : MBoxIdx B) (he : mRaiseProd w s f0 e ≠ 0) :
    boxDeg (e a₀) = m0 + s a₀ := by
  have hshift : ∀ (l : List (Fin t)), l.Nodup →
      ∀ (g : MBoxPoly K B) (m : ℕ),
        (∀ x, g x ≠ 0 → boxDeg (x a₀) = m) →
        ∀ x, (l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) g) x ≠ 0 →
          boxDeg (x a₀) = m + (if a₀ ∈ l then s a₀ else 0) := by
    intro l; induction l with
    | nil => intro _ g m hg x hx; simpa using hg x hx
    | cons a tl iht =>
      intro hnd g m hg x hx
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons] at hx
      have hstep_a : ∀ (r : ℕ) (g0 : MBoxPoly K B) (m1 : ℕ),
          (∀ y, g0 y ≠ 0 → boxDeg (y a₀) = m1) →
          ∀ y, ((mRaiseOp w a)^[r] g0) y ≠ 0 →
            boxDeg (y a₀) = m1 + (if a = a₀ then r else 0) := by
        intro r; induction r with
        | zero => intro g0 m1 hg0 y hy; simpa using hg0 y hy
        | succ r ihr =>
          intro g0 m1 hg0 y hy
          rw [Function.iterate_succ_apply'] at hy
          change (∑ j : Fin (k a), if h : 0 < (y a j).val then
              w a j * ((mRaiseOp w a)^[r] g0) (Function.update y a (boxDec (y a) j h)) else 0) ≠ 0 at hy
          obtain ⟨j, _, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
          split_ifs at hjne with hpos
          · have hne_dec : ((mRaiseOp w a)^[r] g0) (Function.update y a (boxDec (y a) j hpos)) ≠ 0 := by
              intro hz; apply hjne; rw [hz, mul_zero]
            have h1 := ihr g0 m1 hg0 _ hne_dec
            by_cases haa0 : a = a₀
            · subst haa0
              simp only [Function.update_self, ↓reduceIte] at h1 ⊢
              have := boxDeg_boxDec (y a) j hpos; omega
            · simp only [Function.update_of_ne (Ne.symm haa0), haa0, ↓reduceIte] at h1 ⊢
              exact h1
          · exact (hjne rfl).elim
      have h1 := hstep_a (s a) _ _ (iht hnd.2 g m hg) x hx
      by_cases haa0 : a = a₀
      · subst haa0; simp [hnd.1] at h1 ⊢; omega
      · simp [haa0, Ne.symm haa0] at h1 ⊢; exact h1
  have h1 := hshift (List.finRange t) (List.nodup_finRange t) f0 m0 hf0 e he
  simpa [List.mem_finRange] using h1

private lemma mRaiseProd_support_totalDeg {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (w : ∀ a : Fin t, Fin (k a) → K)
    (s : Fin t → ℕ) (f0 : MBoxPoly K B) (m0 : ℕ)
    (hf0 : ∀ x : MBoxIdx B, f0 x ≠ 0 → mBoxTotalDeg x = m0)
    (e : MBoxIdx B) (he : mRaiseProd w s f0 e ≠ 0) :
    mBoxTotalDeg e = m0 + ∑ a : Fin t, s a := by
  have hshift : ∀ (l : List (Fin t)),
      ∀ (g : MBoxPoly K B) (m : ℕ),
        (∀ x, g x ≠ 0 → mBoxTotalDeg x = m) →
        ∀ x, (l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) g) x ≠ 0 →
          mBoxTotalDeg x = m + (l.map s).sum := by
    intro l; induction l with
    | nil => intro g m hg x hx; simpa using hg x hx
    | cons a tl iht =>
      intro g m hg x hx
      simp only [List.foldr_cons] at hx
      have hstep_tot : ∀ (r : ℕ) (g0 : MBoxPoly K B) (m1 : ℕ),
          (∀ y, g0 y ≠ 0 → mBoxTotalDeg y = m1) →
          ∀ y, ((mRaiseOp w a)^[r] g0) y ≠ 0 → mBoxTotalDeg y = m1 + r := by
        intro r; induction r with
        | zero => intro g0 m1 hg0 y hy; simpa using hg0 y hy
        | succ r ihr =>
          intro g0 m1 hg0 y hy
          rw [Function.iterate_succ_apply'] at hy
          change (∑ j : Fin (k a), if h : 0 < (y a j).val then
              w a j * ((mRaiseOp w a)^[r] g0) (Function.update y a (boxDec (y a) j h)) else 0) ≠ 0 at hy
          obtain ⟨j, _, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
          split_ifs at hjne with hpos
          · have hne_dec : ((mRaiseOp w a)^[r] g0) (mBoxDec y a j hpos) ≠ 0 := by
              intro hz; apply hjne; dsimp [mBoxDec] at hz; rw [hz, mul_zero]
            have h1 := ihr g0 m1 hg0 _ hne_dec
            have := mBoxTotalDeg_mBoxDec y a j hpos; omega
          · exact (hjne rfl).elim
      have h1 := hstep_tot (s a) _ _ (iht g m hg) x hx
      simp only [List.map_cons, List.sum_cons]; omega
  have h1 := hshift (List.finRange t) f0 m0 hf0 e he
  have hS_eq : ((List.finRange t).map s).sum = ∑ a : Fin t, s a := by rw [← Fin.sum_univ_def]
  omega

/-- **HEADLINE 3A — Unconditional Multidegree Dynamic PC / Gröbner-Basis No-Degree-Drop Lockout:**
For ANY polynomial `P` in `K[z] / ⟨z_{a,j}^{B_{a,j}} - rem_{a,j}(z_{a,j})⟩` whose multidegree is
at most `s` (`0 < ∑ s`) and whose multidegree-`s` top part is `c • ∏_a (∑_j w_{a,j} z_{a,j})^{s_a}`
with `c ≠ 0` and all `w_{a,j} ≠ 0`:
Whenever `s a ≤ D a` and `2 * (D a - s a) + s a + 1 ≤ M(B a) < char K` for every block `a`,
1. **Zero degree drops:** EVERY multidegree-`D` PC derivation satisfies `f = A · P` with
   `HasMultidegLe (fun a => D a - s a) A`!
2. **Complete lockout:** `1` CANNOT be derived in multidegree-`D` dynamic Polynomial Calculus! -/
theorem multidegPC_lockout {K : Type*} [Field K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (hB : ∀ a i, 1 ≤ B a i)
    (hchar : ∀ a (m : ℕ), 1 ≤ m → m ≤ boxMaxDeg (B a) → (m : K) ≠ 0)
    (rem : ∀ a j, Fin (B a j) → K)
    (w : ∀ a : Fin t, Fin (k a) → K) (hw : ∀ a i, w a i ≠ 0)
    (s D : Fin t → ℕ) (hs_pos : 0 < ∑ a : Fin t, s a)
    (hsD : ∀ a, s a ≤ D a)
    (hD : ∀ a, 2 * (D a - s a) + s a + 1 ≤ boxMaxDeg (B a))
    (c : K) (hc : c ≠ 0) (P : MBoxPoly K B)
    (hP_deg : HasMultidegLe s P)
    (hP_top : ∀ e : MBoxIdx B, (∀ a : Fin t, boxDeg (e a) = s a) →
      P e = c * mRaiseProd w s (mBoxOne hB) e) :
    (∀ f : MBoxPoly K B, MultidegPC hB rem D P f →
      ∃ A : MBoxPoly K B, HasMultidegLe (fun a => D a - s a) A ∧ f = polyMul hB rem A P) ∧
    ¬ MultidegPC hB rem D P (mBoxOne hB) := by
  let R : Fin t → ℕ := fun a => D a - s a
  let S : ℕ := ∑ a : Fin t, s a
  have hP_tot : HasTotalDegLe S P := hasTotalDegLe_of_hasMultidegLe hP_deg
  have hP_hom : homogPart S P = c • mRaiseProd w s (mBoxOne hB) :=
    homogPart_eq_top_of_multideg hB w s c P hP_deg hP_top
  have hinv : ∀ f : MBoxPoly K B, MultidegPC hB rem D P f →
      ∃ A : MBoxPoly K B, HasMultidegLe R A ∧ f = polyMul hB rem A P := by
    intro f hf
    induction hf with
    | init_P _ =>
      refine ⟨mBoxOne hB, ?_, (polyMul_one_left hB rem P).symm⟩
      intro e ⟨a, ha⟩
      unfold mBoxOne mBoxDelta
      have hne : e ≠ mBoxZero hB := by
        intro heq; subst heq; unfold mBoxZero boxZero boxDeg at ha; simp at ha
      simp [hne]
    | zero =>
      exact ⟨0, fun _ _ => rfl, (polyMul_zero_left hB rem P).symm⟩
    | add _ _ ih1 ih2 =>
      rcases ih1 with ⟨A₁, hA₁, rfl⟩
      rcases ih2 with ⟨A₂, hA₂, rfl⟩
      refine ⟨A₁ + A₂, ?_, (polyMul_add_left hB rem A₁ A₂ P).symm⟩
      intro e he; simp [hA₁ e he, hA₂ e he]
    | smul α _ ih =>
      rcases ih with ⟨A, hA, rfl⟩
      refine ⟨α • A, ?_, (polyMul_smul_left hB rem α A P).symm⟩
      intro e he; simp [hA e he]
    | varMul a₀ j₀ _ hdeg ih =>
      rcases ih with ⟨A, hA, rfl⟩
      rw [varMul_polyMul] at hdeg ⊢
      let A' := varMul hB rem a₀ j₀ A
      refine ⟨A', ?_, rfl⟩
      -- Show `HasMultidegLe R A'`. We already know `HasMultidegLe (update R a₀ (R a₀ + 1)) A'`.
      have hA'_deg : HasMultidegLe (Function.update R a₀ (R a₀ + 1)) A' :=
        hasMultidegLe_varMul hB rem a₀ j₀ hA
      -- Split `A' = A'_hi + A'_lo` where `A'_hi` has `boxDeg (e a₀) = R a₀ + 1`.
      let A'_hi : MBoxPoly K B := fun e => if boxDeg (e a₀) = R a₀ + 1 then A' e else 0
      let A'_lo : MBoxPoly K B := fun e => if boxDeg (e a₀) = R a₀ + 1 then 0 else A' e
      have hA'_split : A' = A'_hi + A'_lo := by
        funext e; dsimp [A'_hi, A'_lo]; split_ifs <;> simp
      have hA'_lo_deg : HasMultidegLe R A'_lo := by
        intro e ⟨b, hb⟩
        dsimp [A'_lo]
        split_ifs with heq
        · rfl
        · apply hA'_deg e ⟨b, ?_⟩
          by_cases hba : b = a₀
          · subst hba; simp only [Function.update_self]; omega
          · simp only [Function.update_of_ne hba]; exact hb
      -- `polyMul A'_hi P` vanishes at EVERY `e` with `boxDeg (e a₀) = D a₀ + 1`!
      have hhi_vanish : ∀ e : MBoxIdx B, boxDeg (e a₀) = D a₀ + 1 → polyMul hB rem A'_hi P e = 0 := by
        intro e he
        have h1 : polyMul hB rem A' P e = 0 := hdeg e ⟨a₀, by omega⟩
        have h2 : polyMul hB rem A'_lo P e = 0 :=
          hasMultidegLe_polyMul hB rem hA'_lo_deg hP_deg e ⟨a₀, by
            have := hsD a₀; dsimp [R]; omega⟩
        rw [hA'_split, polyMul_add_left] at h1
        have h1' : polyMul hB rem A'_hi P e + polyMul hB rem A'_lo P e = 0 := h1
        rw [h2, add_zero] at h1'
        exact h1'
      -- Prove `A'_hi = 0` by contradiction, taking the maximum total degree `d` of `A'_hi`!
      have hhi_zero : A'_hi = 0 := by
        by_contra hne
        have hex : ∃ e : MBoxIdx B, A'_hi e ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        let supp := Finset.univ.filter (fun e : MBoxIdx B => A'_hi e ≠ 0)
        have hsupp_ne : supp.Nonempty := by
          rcases hex with ⟨e, he⟩; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
        obtain ⟨e_max, he_max_mem, he_max⟩ := supp.exists_max_image mBoxTotalDeg hsupp_ne
        let d := mBoxTotalDeg e_max
        have hhi_tot : HasTotalDegLe d A'_hi := by
          intro e he
          by_contra hne_e
          have hle := he_max e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne_e⟩)
          omega
        -- Express `homogPart d A'_hi = truncVarMul a₀ j₀ g_top`!
        let g_top : MBoxPoly K B := fun e =>
          if mBoxTotalDeg e + 1 = d ∧ boxDeg (e a₀) = R a₀ ∧ (e a₀ j₀).val + 1 < B a₀ j₀
          then A e else 0
        have hA'hi_eq : homogPart d A'_hi = truncVarMul a₀ j₀ g_top := by
          funext e
          unfold homogPart truncVarMul
          by_cases hde : mBoxTotalDeg e = d
          · simp only [hde, ↓reduceIte]
            dsimp [A'_hi]
            by_cases ha0 : boxDeg (e a₀) = R a₀ + 1
            · simp only [ha0, ↓reduceIte]
              dsimp [A', varMul]
              have htop0 : A (mBoxTop hB e a₀ j₀) = 0 := by
                apply hA; refine ⟨a₀, ?_⟩
                have := boxDeg_le_boxDeg_mBoxTop hB e a₀ j₀; omega
              rw [htop0, mul_zero, add_zero]
              split_ifs with hpos
              · dsimp [g_top]
                have hdec_tot := mBoxTotalDeg_mBoxDec e a₀ j₀ hpos
                have hdec_a0 : boxDeg (mBoxDec e a₀ j₀ hpos a₀) + 1 = boxDeg (e a₀) := by
                  simp only [mBoxDec, Function.update_self]; exact boxDeg_boxDec (e a₀) j₀ hpos
                have hdec_lt : (mBoxDec e a₀ j₀ hpos a₀ j₀).val + 1 < B a₀ j₀ := by
                  simp only [mBoxDec, boxDec, Function.update_self]
                  have := (e a₀ j₀).isLt; omega
                have hcond : mBoxTotalDeg (mBoxDec e a₀ j₀ hpos) + 1 = d ∧
                    boxDeg (mBoxDec e a₀ j₀ hpos a₀) = R a₀ ∧
                    (mBoxDec e a₀ j₀ hpos a₀ j₀).val + 1 < B a₀ j₀ :=
                  ⟨by omega, by omega, hdec_lt⟩
                simp [hcond]
              · rfl
            · simp only [ha0, ↓reduceIte]
              split_ifs with hpos
              · dsimp [g_top]
                have hdec_a0 : boxDeg (mBoxDec e a₀ j₀ hpos a₀) + 1 = boxDeg (e a₀) := by
                  simp only [mBoxDec, Function.update_self]; exact boxDeg_boxDec (e a₀) j₀ hpos
                have hne_a0 : boxDeg (mBoxDec e a₀ j₀ hpos a₀) ≠ R a₀ := by omega
                simp [hne_a0]
              · rfl
          · simp only [hde, ↓reduceIte]
            split_ifs with hpos
            · dsimp [g_top]
              have hdec_tot := mBoxTotalDeg_mBoxDec e a₀ j₀ hpos
              have hne_tot : mBoxTotalDeg (mBoxDec e a₀ j₀ hpos) + 1 ≠ d := by omega
              simp [hne_tot]
            · rfl
        -- Show `truncVarMul a₀ j₀ (mRaiseProd w s g_top) = 0`!
        have htr_zero : truncVarMul a₀ j₀ (mRaiseProd w s g_top) = 0 := by
          rw [truncVarMul_mRaiseProd_comm hB, ← hA'hi_eq]
          -- Show `c • mRaiseProd w s (homogPart d A'_hi) = 0`, then cancel `c ≠ 0`!
          have hc_zero : c • mRaiseProd w s (homogPart d A'_hi) = 0 := by
            funext e
            have hmul : (c • mRaiseProd w s (homogPart d A'_hi)) e =
                polyMul hB (fun _ _ _ => 0) (homogPart d A'_hi) (homogPart S P) e := by
              rw [hP_hom, polyMul_smul_right, polyMul_zero_mRaiseProd]
            rw [hmul]
            by_cases htot : mBoxTotalDeg e = d + S
            · rw [← polyMul_top_totalDeg_eq hB rem hhi_tot hP_tot e htot]
              by_cases ha0 : boxDeg (e a₀) = D a₀ + 1
              · exact hhi_vanish e ha0
              · rw [polyMul_top_totalDeg_eq hB rem hhi_tot hP_tot e htot, hP_hom,
                    polyMul_smul_right, polyMul_zero_mRaiseProd]
                simp only [Pi.smul_apply, smul_eq_mul]
                have hsupp_a0 : ∀ e' : MBoxIdx B, homogPart d A'_hi e' ≠ 0 → boxDeg (e' a₀) = R a₀ + 1 := by
                  intro e' he'; unfold homogPart at he'; dsimp [A'_hi] at he'; split_ifs at he' <;> first | assumption | contradiction
                have hm0 : mRaiseProd w s (homogPart d A'_hi) e = 0 := by
                  by_contra hne_m
                  have h1 := mRaiseProd_support_a0 w s a₀ (homogPart d A'_hi) (R a₀ + 1) hsupp_a0 e hne_m
                  have := hsD a₀; dsimp [R] at h1; omega
                rw [hm0, mul_zero]; rfl
            · rw [hP_hom, polyMul_smul_right, polyMul_zero_mRaiseProd]
              simp only [Pi.smul_apply, smul_eq_mul]
              have hm0 : mRaiseProd w s (homogPart d A'_hi) e = 0 := by
                by_contra hne_m
                have h1 := mRaiseProd_support_totalDeg w s (homogPart d A'_hi) d
                  (fun x hx => by unfold homogPart at hx; split_ifs at hx <;> first | assumption | contradiction)
                  e hne_m
                dsimp [S] at htot; omega
              rw [hm0, mul_zero]; rfl
          funext e
          have hce := congrFun hc_zero e
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hce
          exact (mul_eq_zero.mp hce).resolve_left hc
        -- Apply shrunk-box Hard Lefschetz injectivity to `g_top`!
        have hg_top_deg : HasMultidegLe R g_top := by
          intro e he; dsimp [g_top]; split_ifs with h
          · exact hA e he
          · rfl
        have hg_top_lt : ∀ e : MBoxIdx B, g_top e ≠ 0 → (e a₀ j₀).val + 1 < B a₀ j₀ := by
          intro e he; dsimp [g_top] at he; split_ifs at he with h
          · exact h.2.2
          · contradiction
        have hg_top0 : g_top = 0 :=
          truncVarMul_mRaiseProd_injective_of_multidegLe hB hchar w hw a₀ j₀ hD g_top
            hg_top_deg hg_top_lt htr_zero
        -- Contradiction: `homogPart d A'_hi e_max = A'_hi e_max ≠ 0`, yet `homogPart d A'_hi = truncVarMul a₀ j₀ 0 = 0`!
        have hmax_ne0 : A'_hi e_max ≠ 0 := (Finset.mem_filter.mp he_max_mem).2
        have hmax_eq0 : homogPart d A'_hi e_max = 0 := by
          rw [hA'hi_eq, hg_top0]; unfold truncVarMul; split_ifs <;> rfl
        have hmax_eq : homogPart d A'_hi e_max = A'_hi e_max := by unfold homogPart; simp [d]
        exact hmax_ne0 (hmax_eq.symm.trans hmax_eq0)
      rw [hA'_split, hhi_zero, zero_add]
      exact hA'_lo_deg
  -- Now prove `¬ MultidegPC hB rem D P (mBoxOne hB)`!
  refine ⟨hinv, ?_⟩
  intro h1
  obtain ⟨A, hA_deg, hA_eq⟩ := hinv (mBoxOne hB) h1
  have hA_zero : A = 0 := by
    by_contra hne
    have hex : ∃ e : MBoxIdx B, A e ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    let supp := Finset.univ.filter (fun e : MBoxIdx B => A e ≠ 0)
    have hsupp_ne : supp.Nonempty := by
      rcases hex with ⟨e, he⟩; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
    obtain ⟨e_max, he_max_mem, he_max⟩ := supp.exists_max_image mBoxTotalDeg hsupp_ne
    let d := mBoxTotalDeg e_max
    have hA_tot : HasTotalDegLe d A := by
      intro e he; by_contra hne_e
      have hle := he_max e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne_e⟩)
      omega
    have hm_zero : mRaiseProd w s (homogPart d A) = 0 := by
      have hc_zero : c • mRaiseProd w s (homogPart d A) = 0 := by
        funext e
        have hmul : (c • mRaiseProd w s (homogPart d A)) e =
            polyMul hB (fun _ _ _ => 0) (homogPart d A) (homogPart S P) e := by
          rw [hP_hom, polyMul_smul_right, polyMul_zero_mRaiseProd]
        rw [hmul]
        by_cases htot : mBoxTotalDeg e = d + S
        · rw [← polyMul_top_totalDeg_eq hB rem hA_tot hP_tot e htot, ← hA_eq]
          unfold mBoxOne mBoxDelta
          have hne0 : e ≠ mBoxZero hB := by
            intro heq; subst heq
            have hz : mBoxTotalDeg (mBoxZero hB) = 0 := by unfold mBoxTotalDeg mBoxZero boxZero boxDeg; simp
            omega
          simp [hne0]
        · rw [hP_hom, polyMul_smul_right, polyMul_zero_mRaiseProd]
          simp only [Pi.smul_apply, smul_eq_mul]
          have hm0 : mRaiseProd w s (homogPart d A) e = 0 := by
            by_contra hne_m
            have h1 := mRaiseProd_support_totalDeg w s (homogPart d A) d
              (fun x hx => by unfold homogPart at hx; split_ifs at hx <;> first | assumption | contradiction)
              e hne_m
            dsimp [S] at htot; omega
          rw [hm0, mul_zero]; rfl
      funext e
      have hce := congrFun hc_zero e
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hce
      exact (mul_eq_zero.mp hce).resolve_left hc
    have hhom_deg : HasMultidegLe R (homogPart d A) := by
      intro e he; unfold homogPart; split_ifs
      · exact hA_deg e he
      · rfl
    have hhom0 : homogPart d A = 0 :=
      mRaiseProd_injective_of_multidegLe hB hchar w hw
        (fun a => by have := hD a; dsimp [R]; omega) _ hhom_deg hm_zero
    have hmax_ne0 : A e_max ≠ 0 := (Finset.mem_filter.mp he_max_mem).2
    have hmax0 := congrFun hhom0 e_max
    simp only [homogPart, d, ↓reduceIte, Pi.zero_apply] at hmax0
    exact hmax_ne0 hmax0
  rw [hA_zero, polyMul_zero_left] at hA_eq
  have h10 := congrFun hA_eq (mBoxZero hB)
  simp [mBoxOne, mBoxDelta] at h10

/-- **HEADLINE 3B — Unconditional Total-Degree Dynamic PC / Gröbner-Basis No-Degree-Drop Lockout:**
For ANY polynomial `P` in `K[z] / ⟨z_{a,j}^{B_{a,j}} - rem_{a,j}(z_{a,j})⟩` whose multidegree is
at most `s` (`0 < ∑ s`) and whose multidegree-`s` top part is `c • ∏_a (∑_j w_{a,j} z_{a,j})^{s_a}`
with `c ≠ 0` and all `w_{a,j} ≠ 0`:
Whenever `∑ s ≤ D` and `2 * (D - ∑ s) + s a + 1 ≤ M(B a) < char K` for every block `a`
(i.e. `D ≤ (∑ s) + min_a ⌊(M(B a) - 1 - s a) / 2⌋`),
1. **Zero degree drops:** EVERY total-degree-`D` PC derivation satisfies `f = A · P` with
   `HasTotalDegLe (D - ∑ s) A`!
2. **Complete lockout:** `1` CANNOT be derived in total-degree-`D` dynamic Polynomial Calculus! -/
theorem totalDegPC_lockout {K : Type*} [Field K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ}
    (hB : ∀ a i, 1 ≤ B a i)
    (hchar : ∀ a (m : ℕ), 1 ≤ m → m ≤ boxMaxDeg (B a) → (m : K) ≠ 0)
    (rem : ∀ a j, Fin (B a j) → K)
    (w : ∀ a : Fin t, Fin (k a) → K) (hw : ∀ a i, w a i ≠ 0)
    (s : Fin t → ℕ) (D : ℕ) (hs_pos : 0 < ∑ a : Fin t, s a)
    (hsD : ∑ a : Fin t, s a ≤ D)
    (hD : ∀ a, 2 * (D - ∑ b : Fin t, s b) + s a + 1 ≤ boxMaxDeg (B a))
    (c : K) (hc : c ≠ 0) (P : MBoxPoly K B)
    (hP_deg : HasMultidegLe s P)
    (hP_top : ∀ e : MBoxIdx B, (∀ a : Fin t, boxDeg (e a) = s a) →
      P e = c * mRaiseProd w s (mBoxOne hB) e) :
    (∀ f : MBoxPoly K B, TotalDegPC hB rem D P f →
      ∃ A : MBoxPoly K B, HasTotalDegLe (D - ∑ a : Fin t, s a) A ∧ f = polyMul hB rem A P) ∧
    ¬ TotalDegPC hB rem D P (mBoxOne hB) := by
  let S : ℕ := ∑ a : Fin t, s a
  let R_tot : ℕ := D - S
  have hP_tot : HasTotalDegLe S P := hasTotalDegLe_of_hasMultidegLe hP_deg
  have hP_hom : homogPart S P = c • mRaiseProd w s (mBoxOne hB) :=
    homogPart_eq_top_of_multideg hB w s c P hP_deg hP_top
  have hinv : ∀ f : MBoxPoly K B, TotalDegPC hB rem D P f →
      ∃ A : MBoxPoly K B, HasTotalDegLe R_tot A ∧ f = polyMul hB rem A P := by
    intro f hf
    induction hf with
    | init_P _ =>
      refine ⟨mBoxOne hB, ?_, (polyMul_one_left hB rem P).symm⟩
      intro e he
      unfold mBoxOne mBoxDelta
      have hne : e ≠ mBoxZero hB := by
        intro heq; subst heq; unfold mBoxTotalDeg mBoxZero boxZero boxDeg at he; simp at he
      simp [hne]
    | zero =>
      exact ⟨0, fun _ _ => rfl, (polyMul_zero_left hB rem P).symm⟩
    | add _ _ ih1 ih2 =>
      rcases ih1 with ⟨A₁, hA₁, rfl⟩
      rcases ih2 with ⟨A₂, hA₂, rfl⟩
      refine ⟨A₁ + A₂, ?_, (polyMul_add_left hB rem A₁ A₂ P).symm⟩
      intro e he; simp [hA₁ e he, hA₂ e he]
    | smul α _ ih =>
      rcases ih with ⟨A, hA, rfl⟩
      refine ⟨α • A, ?_, (polyMul_smul_left hB rem α A P).symm⟩
      intro e he; simp [hA e he]
    | varMul a₀ j₀ _ hdeg ih =>
      rcases ih with ⟨A, hA, rfl⟩
      rw [varMul_polyMul] at hdeg ⊢
      let A' := varMul hB rem a₀ j₀ A
      refine ⟨A', ?_, rfl⟩
      have hA'_deg : HasTotalDegLe (R_tot + 1) A' := hasTotalDegLe_varMul hB rem a₀ j₀ hA
      -- Express `homogPart (R_tot + 1) A' = truncVarMul a₀ j₀ g_top`!
      let g_top : MBoxPoly K B := fun e =>
        if mBoxTotalDeg e = R_tot ∧ (e a₀ j₀).val + 1 < B a₀ j₀ then A e else 0
      have hA'_hom : homogPart (R_tot + 1) A' = truncVarMul a₀ j₀ g_top := by
        funext e
        unfold homogPart truncVarMul
        by_cases htot : mBoxTotalDeg e = R_tot + 1
        · simp only [htot, ↓reduceIte]
          dsimp [A', varMul]
          have htop0 : A (mBoxTop hB e a₀ j₀) = 0 := by
            apply hA; have := mBoxTotalDeg_le_mBoxTop hB e a₀ j₀; omega
          rw [htop0, mul_zero, add_zero]
          split_ifs with hpos
          · dsimp [g_top]
            have hdec_tot := mBoxTotalDeg_mBoxDec e a₀ j₀ hpos
            have hdec_lt : (mBoxDec e a₀ j₀ hpos a₀ j₀).val + 1 < B a₀ j₀ := by
              simp only [mBoxDec, boxDec, Function.update_self]
              have := (e a₀ j₀).isLt; omega
            have hcond : mBoxTotalDeg (mBoxDec e a₀ j₀ hpos) = R_tot ∧
                (mBoxDec e a₀ j₀ hpos a₀ j₀).val + 1 < B a₀ j₀ := ⟨by omega, hdec_lt⟩
            simp [hcond]
          · rfl
        · simp only [htot, ↓reduceIte]
          split_ifs with hpos
          · dsimp [g_top]
            have hdec_tot := mBoxTotalDeg_mBoxDec e a₀ j₀ hpos
            have hne_tot : mBoxTotalDeg (mBoxDec e a₀ j₀ hpos) ≠ R_tot := by omega
            simp [hne_tot]
          · rfl
      -- Show `truncVarMul a₀ j₀ (mRaiseProd w s g_top) = 0`!
      have htr_zero : truncVarMul a₀ j₀ (mRaiseProd w s g_top) = 0 := by
        rw [truncVarMul_mRaiseProd_comm hB, ← hA'_hom]
        have hc_zero : c • mRaiseProd w s (homogPart (R_tot + 1) A') = 0 := by
          funext e
          have hmul : (c • mRaiseProd w s (homogPart (R_tot + 1) A')) e =
              polyMul hB (fun _ _ _ => 0) (homogPart (R_tot + 1) A') (homogPart S P) e := by
            rw [hP_hom, polyMul_smul_right, polyMul_zero_mRaiseProd]
          rw [hmul]
          by_cases htot : mBoxTotalDeg e = (R_tot + 1) + S
          · rw [← polyMul_top_totalDeg_eq hB rem hA'_deg hP_tot e htot]
            exact hdeg e (by dsimp [R_tot, S] at htot ⊢; omega)
          · rw [hP_hom, polyMul_smul_right, polyMul_zero_mRaiseProd]
            simp only [Pi.smul_apply, smul_eq_mul]
            have hm0 : mRaiseProd w s (homogPart (R_tot + 1) A') e = 0 := by
              by_contra hne_m
              have h1 := mRaiseProd_support_totalDeg w s (homogPart (R_tot + 1) A') (R_tot + 1)
                (fun x hx => by unfold homogPart at hx; split_ifs at hx <;> first | assumption | contradiction)
                e hne_m
              dsimp [S] at htot; omega
            rw [hm0, mul_zero]; rfl
        funext e
        have hce := congrFun hc_zero e
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hce
        exact (mul_eq_zero.mp hce).resolve_left hc
      -- Apply shrunk-box Hard Lefschetz injectivity to `g_top`!
      have hg_top_deg : HasMultidegLe (fun _ => R_tot) g_top := by
        apply hasMultidegLe_of_hasTotalDegLe
        intro e he; dsimp [g_top]; split_ifs with h
        · omega
        · rfl
      have hg_top_lt : ∀ e : MBoxIdx B, g_top e ≠ 0 → (e a₀ j₀).val + 1 < B a₀ j₀ := by
        intro e he; dsimp [g_top] at he; split_ifs at he with h
        · exact h.2
        · contradiction
      have hg_top0 : g_top = 0 :=
        truncVarMul_mRaiseProd_injective_of_multidegLe hB hchar w hw a₀ j₀ hD g_top
          hg_top_deg hg_top_lt htr_zero
      intro e he
      by_cases hEq : mBoxTotalDeg e = R_tot + 1
      · have h0 := congrFun (by rw [hA'_hom, hg_top0] : homogPart (R_tot + 1) A' = truncVarMul a₀ j₀ 0) e
        have htr0 : truncVarMul a₀ j₀ (0 : MBoxPoly K B) e = 0 := by unfold truncVarMul; split_ifs <;> rfl
        rw [htr0] at h0
        simpa [homogPart, hEq] using h0
      · exact hA'_deg e (by omega)
  refine ⟨hinv, ?_⟩
  intro h1
  obtain ⟨A, hA_deg, hA_eq⟩ := hinv (mBoxOne hB) h1
  have hA_zero : A = 0 := by
    by_contra hne
    have hex : ∃ e : MBoxIdx B, A e ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    let supp := Finset.univ.filter (fun e : MBoxIdx B => A e ≠ 0)
    have hsupp_ne : supp.Nonempty := by
      rcases hex with ⟨e, he⟩; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
    obtain ⟨e_max, he_max_mem, he_max⟩ := supp.exists_max_image mBoxTotalDeg hsupp_ne
    let d := mBoxTotalDeg e_max
    have hA_tot : HasTotalDegLe d A := by
      intro e he; by_contra hne_e
      have hle := he_max e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne_e⟩)
      omega
    have hm_zero : mRaiseProd w s (homogPart d A) = 0 := by
      have hc_zero : c • mRaiseProd w s (homogPart d A) = 0 := by
        funext e
        have hmul : (c • mRaiseProd w s (homogPart d A)) e =
            polyMul hB (fun _ _ _ => 0) (homogPart d A) (homogPart S P) e := by
          rw [hP_hom, polyMul_smul_right, polyMul_zero_mRaiseProd]
        rw [hmul]
        by_cases htot : mBoxTotalDeg e = d + S
        · rw [← polyMul_top_totalDeg_eq hB rem hA_tot hP_tot e htot, ← hA_eq]
          unfold mBoxOne mBoxDelta
          have hne0 : e ≠ mBoxZero hB := by
            intro heq; subst heq
            have hz : mBoxTotalDeg (mBoxZero hB) = 0 := by unfold mBoxTotalDeg mBoxZero boxZero boxDeg; simp
            omega
          simp [hne0]
        · rw [hP_hom, polyMul_smul_right, polyMul_zero_mRaiseProd]
          simp only [Pi.smul_apply, smul_eq_mul]
          have hm0 : mRaiseProd w s (homogPart d A) e = 0 := by
            by_contra hne_m
            have h1 := mRaiseProd_support_totalDeg w s (homogPart d A) d
              (fun x hx => by unfold homogPart at hx; split_ifs at hx <;> first | assumption | contradiction)
              e hne_m
            dsimp [S] at htot; omega
          rw [hm0, mul_zero]; rfl
      funext e
      have hce := congrFun hc_zero e
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hce
      exact (mul_eq_zero.mp hce).resolve_left hc
    have hhom_deg : HasMultidegLe (fun _ => R_tot) (homogPart d A) := by
      apply hasMultidegLe_of_hasTotalDegLe
      intro e he; unfold homogPart; split_ifs
      · exact hA_deg e he
      · rfl
    have hhom0 : homogPart d A = 0 :=
      mRaiseProd_injective_of_multidegLe hB hchar w hw
        (fun a => by have := hD a; dsimp [R_tot, S]; omega) _ hhom_deg hm_zero
    have hmax_ne0 : A e_max ≠ 0 := (Finset.mem_filter.mp he_max_mem).2
    have hmax0 := congrFun hhom0 e_max
    simp only [homogPart, d, ↓reduceIte, Pi.zero_apply] at hmax0
    exact hmax_ne0 hmax0
  rw [hA_zero, polyMul_zero_left] at hA_eq
  have h10 := congrFun hA_eq (mBoxZero hB)
  simp [mBoxOne, mBoxDelta] at h10



end Secp384k1Fortress.SemaevPCRaising
