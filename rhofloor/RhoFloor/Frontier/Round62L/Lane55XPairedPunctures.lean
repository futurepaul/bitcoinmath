import Mathlib

/-!
# Round 62L-B, Lane 55X: all-prime, all-degree paired punctures and the phase inequality

Fix a prime `p`, a degree `d ≥ 0`, and block length `b = d + 1`. Blocks are `Fin b → Bool`,
`U_b = {v ≠ 0}`, `μ_b` is uniform on `U_b`, and `ν_b(v) = (-1)^{|v|}`.

* §1–§2 *Paired punctures.* For every `d`, `ν_b ⊗ μ_b = G_b + E_b` pointwise (real and
  cleared-denominator integer forms), with exact marginals (`G_b ↦ (ν_b, 0)`, `E_b ↦ (0, 0)`),
  exact `L¹` norms `‖G_b‖₁ = 2^b`, `‖E_b‖₁ = 2^{b+1}(1 - |U_b|⁻¹)`, and the residual
  `δ_0 - μ_b - ν_b` supported on `U_b`, of mass `0` and `L¹` norm `|U_b| - |U_b|⁻¹`.
* §3 *Unmarked-site mixture.* For `d ≥ 1`, `μ_b ⊗ μ_b ≥ γ (C₁ + C₂ + C₃)` with the disjoint
  components `(u0,u1), (u1,u0), (u1,u1)`, `u ∼ μ_d`, `γ = |U_d|/|U_b|²`, residual mass `1 - 3γ ≥ 0`.
* §4 *Simultaneous degree drop* over every commutative ring: shared live variables and frozen
  constants give `deg(P(x) - P(y)) ≤ d - 1`.
* §5–§6 *Characters and sharpness.* `e_p` is a unit character, and
  `P_sharp = ∑_i ∏_a (1 - x_{i,a})` (degree `b`) gives exactly `N ‖1 - e_p(1)‖`, so no
  `N`-uniform bound holds at degree `b`.
* §7–§9 *Analytic blocks.* Algebraic closure of `c M² ≤ A + B M^{3/2}`, Cauchy–Schwarz
  contractions, Bessel for orthogonal families, the all-`k` random-halving split (mean
  `2^{-k} L`, second moment `≤ (1 - 2^{-k})² K M`, a good split once `M > 2^{2k+5} K`), and the
  field-scalar derivative identity.
* §10–§13 *Induction skeleton.* Marked integrals `A_I`, base cases `k = 0` and `d = 0`, the
  block-fixing identity, character orthogonality, the box-product formula, the field derivative
  degree drop, the explicit recursions `CF` and `C_bound`, the exact inductive steps, and the
  growth bound `CF r k ≤ 2^{2^r (k+3)²}`.
-/

namespace RhoFloor.Round62L.Lane55X

open Finset

/-! ## §1 Blocks, weights, point masses and the three block measures -/

section Blocks

variable {n d : ℕ}

/-- The all-`false` block `0 ∈ {0,1}^n`. -/
def bzero (n : ℕ) : Fin n → Bool := fun _ => false

/-- Hamming weight `|v|`. -/
def wt (v : Fin n → Bool) : ℕ := ∑ i, (v i).toNat

/-- Point mass `δ_v`, evaluated at `x`. -/
def pt {R : Type*} [Zero R] [One R] (v x : Fin n → Bool) : R := if x = v then 1 else 0

/-- The unnormalized alternating contrast `ν_b(v) = (-1)^{|v|}`. -/
def nu {R : Type*} [CommRing R] (x : Fin n → Bool) : R := (-1) ^ wt x

/-- Indicator of the punctured cube `U_b = {v ≠ 0}` (the cleared-denominator `|U_b| μ_b`). -/
def ind {R : Type*} [Zero R] [One R] (x : Fin n → Bool) : R := if x = bzero n then 0 else 1

/-- The uniform probability measure `μ_b` on `U_b`, zero at `0`. -/
noncomputable def mu (x : Fin n → Bool) : ℝ := if x = bzero n then 0 else ((2 : ℝ) ^ n - 1)⁻¹

/-- Concatenation `uh` of `u ∈ {0,1}^d` with a last bit `h`. -/
def cat (u : Fin d → Bool) (h : Bool) : Fin (d + 1) → Bool := Fin.snoc u h

theorem cat_inj {u u' : Fin d → Bool} {h h' : Bool} : cat u h = cat u' h' ↔ u = u' ∧ h = h' :=
  Fin.snoc_injective2.eq_iff

theorem cat_init_last (x : Fin (d + 1) → Bool) : cat (Fin.init x) (x (Fin.last d)) = x :=
  Fin.snoc_init_self x

@[simp] theorem init_cat (u : Fin d → Bool) (h : Bool) : Fin.init (cat u h) = u :=
  Fin.init_snoc (α := fun _ => Bool) h u

@[simp] theorem cat_last (u : Fin d → Bool) (h : Bool) : cat u h (Fin.last d) = h :=
  Fin.snoc_last (α := fun _ => Bool) h u

theorem exists_cat (x : Fin (d + 1) → Bool) : ∃ u h, x = cat u h :=
  ⟨_, _, (cat_init_last x).symm⟩

theorem wt_cat (u : Fin d → Bool) (h : Bool) : wt (cat u h) = wt u + h.toNat := by
  simp [wt, cat, Fin.sum_univ_castSucc]

theorem bzero_succ : bzero (d + 1) = cat (bzero d) false := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [bzero]
  · simp [bzero, cat]

theorem cat_eq_bzero {u : Fin d → Bool} {h : Bool} :
    cat u h = bzero (d + 1) ↔ u = bzero d ∧ h = false := by
  rw [bzero_succ, cat_inj]

theorem cat_true_ne_bzero (u : Fin d → Bool) : cat u true ≠ bzero (d + 1) := by
  simp [cat_eq_bzero]

@[simp] theorem wt_bzero : wt (bzero n) = 0 := by simp [wt, bzero]

theorem card_block (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

theorem sum_pt {R : Type*} [AddCommMonoidWithOne R] (v : Fin n → Bool) :
    ∑ x, (pt v x : R) = 1 := by
  simp [pt]

theorem pt_nonneg (v x : Fin n → Bool) : (0 : ℝ) ≤ pt v x := by
  unfold pt; split_ifs <;> norm_num

theorem abs_pt (v x : Fin n → Bool) : |(pt v x : ℝ)| = pt v x := abs_of_nonneg (pt_nonneg v x)

@[simp] theorem cast_pt (v x : Fin n → Bool) : ((pt v x : ℤ) : ℝ) = pt v x := by
  unfold pt; split_ifs <;> simp

@[simp] theorem cast_ind (x : Fin n → Bool) : ((ind x : ℤ) : ℝ) = ind x := by
  unfold ind; split_ifs <;> simp

theorem ind_eq_one_sub_pt {R : Type*} [Ring R] (x : Fin n → Bool) :
    (ind x : R) = 1 - pt (bzero n) x := by
  unfold ind pt; split_ifs <;> simp

theorem sum_ind {R : Type*} [CommRing R] : ∑ x : Fin n → Bool, (ind x : R) = 2 ^ n - 1 := by
  simp only [ind_eq_one_sub_pt, sum_sub_distrib, sum_pt, sum_const, card_univ, card_block,
    nsmul_eq_mul, mul_one]
  push_cast; ring

theorem ind_nonneg (x : Fin n → Bool) : (0 : ℝ) ≤ ind x := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one (x : Fin n → Bool) : (ind x : ℝ) ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

/-- `|U_b| = 2^b - 1 ≥ 1` as a real, for `b ≥ 1`. -/
theorem uSize_pos (hn : 1 ≤ n) : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
  have : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  linarith

theorem uSize_ge_one (hn : 1 ≤ n) : (1 : ℝ) ≤ (2 : ℝ) ^ n - 1 := by
  have : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  linarith

theorem mu_eq_ind (x : Fin n → Bool) : mu x = ind x * ((2 : ℝ) ^ n - 1)⁻¹ := by
  unfold mu ind; split_ifs <;> simp

theorem mu_nonneg (hn : 1 ≤ n) (x : Fin n → Bool) : 0 ≤ mu x := by
  rw [mu_eq_ind]; exact mul_nonneg (ind_nonneg x) (inv_nonneg.2 (uSize_pos hn).le)

@[simp] theorem mu_bzero : mu (bzero n) = 0 := by simp [mu]

theorem mu_of_ne (x : Fin n → Bool) (hx : x ≠ bzero n) : mu x = ((2 : ℝ) ^ n - 1)⁻¹ := by
  simp [mu, hx]

/-- `μ_b` is a probability measure (for `b ≥ 1`). -/
theorem sum_mu (hn : 1 ≤ n) : ∑ x : Fin n → Bool, mu x = 1 := by
  simp only [mu_eq_ind, ← sum_mul, sum_ind]
  exact mul_inv_cancel₀ (uSize_pos hn).ne'

/-- Cleared-denominator form of `μ_b`: `|U_b| μ_b = 1_{U_b}`. -/
theorem uSize_mul_mu (hn : 1 ≤ n) (x : Fin n → Bool) :
    ((2 : ℝ) ^ n - 1) * mu x = ind x := by
  rw [mu_eq_ind, mul_comm, mul_assoc, inv_mul_cancel₀ (uSize_pos hn).ne', mul_one]

theorem nu_sq_eq_or {R : Type*} [CommRing R] (x : Fin n → Bool) :
    (nu x : R) = 1 ∨ (nu x : R) = -1 := neg_one_pow_eq_or R _

theorem abs_nu (x : Fin n → Bool) : |(nu x : ℝ)| = 1 := by
  rcases nu_sq_eq_or (R := ℝ) x with h | h <;> rw [h] <;> norm_num

@[simp] theorem cast_nu (x : Fin n → Bool) : ((nu x : ℤ) : ℝ) = nu x := by simp [nu]

@[simp] theorem cast_nu_complex (x : Fin n → Bool) : (((nu x : ℝ)) : ℂ) = nu x := by
  simp [nu]

@[simp] theorem nu_bzero {R : Type*} [CommRing R] : (nu (bzero n) : R) = 1 := by simp [nu]

theorem nu_cat {R : Type*} [CommRing R] (u : Fin d → Bool) (h : Bool) :
    (nu (cat u h) : R) = (-1) ^ wt u * (if h then -1 else 1) := by
  cases h <;> simp [nu, wt_cat, pow_succ]

/-- **The signed pair sum.** For every test function `φ` on `{0,1}^d`,
`∑_u (-1)^{|u|} (δ_{u0} - δ_{u1})(x) φ(u) = ν_b(x) φ(init x)`. -/
theorem sum_signed_pair {R : Type*} [CommRing R] (φ : (Fin d → Bool) → R)
    (x : Fin (d + 1) → Bool) :
    ∑ u, (-1 : R) ^ wt u * (pt (cat u false) x - pt (cat u true) x) * φ u
      = nu x * φ (Fin.init x) := by
  obtain ⟨a, h, rfl⟩ := exists_cat x
  rw [Finset.sum_eq_single a]
  · cases h <;> simp [pt, cat_inj, nu_cat]
  · intro u _ hu
    simp [pt, cat_inj, Ne.symm hu]
  · simp

/-- Single-bit-class sum: `∑_u φ(u) δ_{uh}(x) = [x_last = h] φ(init x)`. -/
theorem sum_mul_pt_cat {R : Type*} [CommRing R] (φ : (Fin d → Bool) → R) (h : Bool)
    (x : Fin (d + 1) → Bool) :
    ∑ u, φ u * pt (cat u h) x = if x (Fin.last d) = h then φ (Fin.init x) else 0 := by
  obtain ⟨a, h', rfl⟩ := exists_cat x
  rw [Finset.sum_eq_single a]
  · by_cases hh : h' = h <;> simp [pt, cat_inj, hh]
  · intro u _ hu
    simp [pt, cat_inj, Ne.symm hu]
  · simp

/-- `ν_b` has total mass zero for every `b = d + 1 ≥ 1`. -/
theorem sum_nu {R : Type*} [CommRing R] : ∑ x : Fin (d + 1) → Bool, (nu x : R) = 0 := by
  have key : ∀ x : Fin (d + 1) → Bool, (nu x : R)
      = ∑ u, (-1 : R) ^ wt u * (pt (cat u false) x - pt (cat u true) x) * 1 := by
    intro x; rw [sum_signed_pair]; ring
  simp only [key]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  simp [← mul_sum, sum_sub_distrib, sum_pt]

end Blocks

/-! ## §2 The all-`b` signed paired-puncture decomposition `ν_b ⊗ μ_b = G_b + E_b` -/

section PairedPuncture

variable {d : ℕ}

/-- `G_b = ∑_u (-1)^{|u|} (δ_{(u0,u1)} - δ_{(u1,u1)})` on `{0,1}^b × {0,1}^b`, `b = d + 1`. -/
def Gm {R : Type*} [CommRing R] (x y : Fin (d + 1) → Bool) : R :=
  ∑ u, (-1) ^ wt u *
    (pt (cat u false) x * pt (cat u true) y - pt (cat u true) x * pt (cat u true) y)

/-- `E_b[m] = ∑_u (-1)^{|u|} (δ_{u0} - δ_{u1}) ⊗ (m - δ_{u1})`, for an arbitrary second law `m`;
the round's `E_b` is `Em mu`. -/
def Em {R : Type*} [CommRing R] (m : (Fin (d + 1) → Bool) → R) (x y : Fin (d + 1) → Bool) : R :=
  ∑ u, (-1) ^ wt u * ((pt (cat u false) x - pt (cat u true) x) * (m y - pt (cat u true) y))

/-- Cleared-denominator integer error `|U_b| E_b`. -/
def EmInt (x y : Fin (d + 1) → Bool) : ℤ :=
  ∑ u, (-1) ^ wt u * ((pt (cat u false) x - pt (cat u true) x) *
    (ind y - (2 ^ (d + 1) - 1) * pt (cat u true) y))

/-- Closed form: `G_b(x, y) = ν_b(x) δ_{(init x) 1}(y)`. -/
theorem Gm_eq {R : Type*} [CommRing R] (x y : Fin (d + 1) → Bool) :
    (Gm x y : R) = nu x * pt (cat (Fin.init x) true) y := by
  rw [← sum_signed_pair (fun u => (pt (cat u true) y : R)) x]
  unfold Gm
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- Closed form: `E_b[m](x, y) = ν_b(x) (m(y) - δ_{(init x) 1}(y))`. -/
theorem Em_eq {R : Type*} [CommRing R] (m : (Fin (d + 1) → Bool) → R)
    (x y : Fin (d + 1) → Bool) :
    Em m x y = nu x * (m y - pt (cat (Fin.init x) true) y) := by
  rw [← sum_signed_pair (fun u => m y - (pt (cat u true) y : R)) x]
  unfold Em
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

theorem EmInt_eq (x y : Fin (d + 1) → Bool) :
    EmInt x y = nu x * (ind y - (2 ^ (d + 1) - 1) * pt (cat (Fin.init x) true) y) := by
  rw [← sum_signed_pair (fun u => ind y - (2 ^ (d + 1) - 1) * (pt (cat u true) y : ℤ)) x]
  unfold EmInt
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- **Exact pointwise paired-puncture identity, generic second law.** For every commutative ring
and every `m`, `ν_b(x) m(y) = G_b(x, y) + E_b[m](x, y)`. -/
theorem paired_puncture_generic {R : Type*} [CommRing R] (m : (Fin (d + 1) → Bool) → R)
    (x y : Fin (d + 1) → Bool) : nu x * m y = Gm x y + Em m x y := by
  rw [Gm_eq, Em_eq]; ring

/-- **Headline (1a).** For every `d : ℕ` (`b = d + 1`), and every `x, y ∈ {0,1}^b`:
`ν_b(x) μ_b(y) = G_b(x, y) + E_b(x, y)`. -/
theorem paired_puncture_identity (x y : Fin (d + 1) → Bool) :
    nu x * mu y = Gm x y + Em mu x y :=
  paired_puncture_generic mu x y

/-- **Headline (1a'), cleared denominators over `ℤ`:**
`ν_b(x) · (|U_b| μ_b)(y) = |U_b| G_b(x, y) + (|U_b| E_b)(x, y)`. -/
theorem paired_puncture_identity_int (x y : Fin (d + 1) → Bool) :
    nu x * ind y = (2 ^ (d + 1) - 1) * Gm x y + EmInt x y := by
  rw [Gm_eq, EmInt_eq]; ring

/-- The integer error is exactly `|U_b|` times the real error. -/
theorem EmInt_cast (x y : Fin (d + 1) → Bool) :
    ((EmInt x y : ℤ) : ℝ) = ((2 : ℝ) ^ (d + 1) - 1) * Em mu x y := by
  rw [EmInt_eq, Em_eq]
  push_cast [cast_nu, cast_ind, cast_pt]
  rw [← uSize_mul_mu (Nat.le_add_left 1 d) y]
  ring

/-- Marginal: `∑_y G_b(x, y) = ν_b(x)`. -/
theorem sum_Gm_right {R : Type*} [CommRing R] (x : Fin (d + 1) → Bool) :
    ∑ y, (Gm x y : R) = nu x := by
  simp only [Gm_eq, ← mul_sum, sum_pt, mul_one]

/-- Marginal: `∑_x G_b(x, y) = 0`. -/
theorem sum_Gm_left {R : Type*} [CommRing R] (y : Fin (d + 1) → Bool) :
    ∑ x, (Gm x y : R) = 0 := by
  unfold Gm
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, ← sum_mul, sum_pt, sum_pt, sub_self, mul_zero]

/-- Marginal: `∑_y E_b[m](x, y) = 0` whenever `m` has mass one. -/
theorem sum_Em_right {R : Type*} [CommRing R] (m : (Fin (d + 1) → Bool) → R)
    (hm : ∑ y, m y = 1) (x : Fin (d + 1) → Bool) : ∑ y, Em m x y = 0 := by
  simp only [Em_eq, ← mul_sum, sum_sub_distrib, hm, sum_pt, sub_self, mul_zero]

/-- Marginal: `∑_x E_b[m](x, y) = 0` for every `m`. -/
theorem sum_Em_left {R : Type*} [CommRing R] (m : (Fin (d + 1) → Bool) → R)
    (y : Fin (d + 1) → Bool) : ∑ x, Em m x y = 0 := by
  unfold Em
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← mul_sum, ← sum_mul, sum_sub_distrib, sum_pt, sum_pt, sub_self, zero_mul, mul_zero]

/-- **Headline (1b): exact marginals.** -/
theorem paired_puncture_marginals (x y : Fin (d + 1) → Bool) :
    (∑ y', (Gm x y' : ℝ)) = nu x ∧ (∑ x', (Gm x' y : ℝ)) = 0 ∧
      (∑ y', Em mu x y') = 0 ∧ (∑ x', Em mu x' y) = 0 :=
  ⟨sum_Gm_right x, sum_Gm_left y, sum_Em_right mu (sum_mu (Nat.le_add_left 1 d)) x,
    sum_Em_left mu y⟩

/-- **Exact `L¹` mass of `G_b`:** `‖G_b‖₁ = 2^b`. -/
theorem l1_Gm : ∑ x : Fin (d + 1) → Bool, ∑ y, |(Gm x y : ℝ)| = 2 ^ (d + 1) := by
  simp only [Gm_eq, abs_mul, abs_nu, abs_pt, one_mul, sum_pt, sum_const, card_univ,
    card_block, nsmul_eq_mul, mul_one]
  push_cast; ring

/-- `‖μ_b - δ_c‖₁ = 2 (1 - |U_b|⁻¹)` for `c ∈ U_b`. -/
theorem l1_mu_sub_pt {n : ℕ} (hn : 1 ≤ n) (c : Fin n → Bool) (hc : c ≠ bzero n) :
    ∑ y, |mu y - pt c y| = 2 * (1 - ((2 : ℝ) ^ n - 1)⁻¹) := by
  rw [← Finset.add_sum_erase _ _ (mem_univ c)]
  have hrest : ∑ y ∈ univ.erase c, |mu y - pt c y| = ∑ y ∈ univ.erase c, mu y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyc : y ≠ c := Finset.ne_of_mem_erase hy
    simp [pt, hyc, abs_of_nonneg (mu_nonneg hn y)]
  have hsum : ∑ y ∈ univ.erase c, mu y = 1 - mu c := by
    rw [← sum_mu hn, ← Finset.add_sum_erase _ _ (mem_univ c)]; ring
  have hle : mu c ≤ 1 := by
    rw [mu_of_ne c hc]; exact inv_le_one_of_one_le₀ (uSize_ge_one hn)
  rw [hrest, hsum, mu_of_ne c hc, show (pt c c : ℝ) = 1 by simp [pt]]
  rw [mu_of_ne c hc] at hle
  rw [abs_of_nonpos (by linarith)]
  ring

/-- **Exact `L¹` mass of `E_b`:** `‖E_b‖₁ = 2^b · 2 (1 - |U_b|⁻¹)` (zero at `b = 1`). -/
theorem l1_Em : ∑ x : Fin (d + 1) → Bool, ∑ y, |Em mu x y|
    = 2 ^ (d + 1) * (2 * (1 - ((2 : ℝ) ^ (d + 1) - 1)⁻¹)) := by
  simp only [Em_eq, abs_mul, abs_nu, one_mul]
  simp only [l1_mu_sub_pt (Nat.le_add_left 1 d) _ (cat_true_ne_bzero _), sum_const, card_univ,
    card_block, nsmul_eq_mul]
  push_cast; ring

/-- The `b = 1` degenerate case: `E_1 ≡ 0`, so `ν_1 ⊗ μ_1 = G_1`. -/
theorem Em_zero_of_b_one (x y : Fin (0 + 1) → Bool) : Em mu x y = 0 := by
  have h1 : ∀ z : Fin (0 + 1) → Bool, z ≠ bzero 1 → z = cat (Fin.init x) true := by
    intro z hz
    obtain ⟨a, h, rfl⟩ := exists_cat z
    have ha : a = Fin.init x := Subsingleton.elim _ _
    cases h
    · exact absurd (cat_eq_bzero.2 ⟨Subsingleton.elim _ _, rfl⟩) hz
    · rw [ha]
  rw [Em_eq]
  by_cases hy : y = bzero 1
  · subst hy
    have : bzero 1 ≠ cat (Fin.init x) true := (cat_true_ne_bzero _).symm
    simp [pt, this]
  · rw [mu_of_ne y hy, h1 y hy, show (pt (cat (Fin.init x) true) (cat (Fin.init x) true) : ℝ)
      = 1 by simp [pt]]
    norm_num

/-- The residual contrast `ρ_b = δ_0 - μ_b - ν_b`. -/
noncomputable def rho {n : ℕ} (y : Fin n → Bool) : ℝ := pt (bzero n) y - mu y - nu y

/-- **`ρ_b` is supported on `U_b`.** -/
theorem rho_bzero {n : ℕ} : rho (bzero n) = 0 := by simp [rho, pt]

/-- **`ρ_b` has total mass zero.** -/
theorem sum_rho : ∑ y : Fin (d + 1) → Bool, rho y = 0 := by
  simp only [rho, sum_sub_distrib, sum_pt, sum_mu (Nat.le_add_left 1 d), sum_nu, sub_self]

/-- **Exact `L¹` norm of the residual:** `‖δ_0 - μ_b - ν_b‖₁ = |U_b| - |U_b|⁻¹`. -/
theorem l1_rho : ∑ y : Fin (d + 1) → Bool, |rho y|
    = ((2 : ℝ) ^ (d + 1) - 1) - ((2 : ℝ) ^ (d + 1) - 1)⁻¹ := by
  set m : ℝ := (2 : ℝ) ^ (d + 1) - 1 with hm
  have hm1 : 1 ≤ m := uSize_ge_one (Nat.le_add_left 1 d)
  have hinv : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  have hinv0 : 0 ≤ m⁻¹ := inv_nonneg.2 (by linarith)
  have hpt : ∀ y : Fin (d + 1) → Bool, |rho y| = ind y * (1 + nu y * m⁻¹) := by
    intro y
    by_cases hy : y = bzero (d + 1)
    · subst hy; simp [rho_bzero, ind]
    · have hr : rho y = -m⁻¹ - nu y := by simp [rho, pt, hy, mu_of_ne y hy, hm]
      rw [hr]
      simp only [ind, hy, ite_false, one_mul]
      rcases nu_sq_eq_or (R := ℝ) y with h | h <;> rw [h]
      · rw [abs_of_neg (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith)]; ring
  simp only [hpt]
  have hsplit : ∀ y : Fin (d + 1) → Bool, (ind y : ℝ) * (1 + nu y * m⁻¹)
      = ind y + (nu y - pt (bzero (d + 1)) y) * m⁻¹ := by
    intro y
    by_cases hy : y = bzero (d + 1)
    · subst hy; simp [ind, pt]
    · simp [ind, pt, hy]
  simp only [hsplit, sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_nu, sum_pt, sum_ind]
  rw [hm]; ring

end PairedPuncture

/-! ## §3 The unmarked-site three-component mixture inside `μ_b ⊗ μ_b` -/

section Mixture

variable {d : ℕ}

/-- Component `(u0, u1)`, `u ∼ μ_d`. -/
noncomputable def C1 (x y : Fin (d + 1) → Bool) : ℝ :=
  ∑ u, mu u * (pt (cat u false) x * pt (cat u true) y)

/-- Component `(u1, u0)`, `u ∼ μ_d`. -/
noncomputable def C2 (x y : Fin (d + 1) → Bool) : ℝ :=
  ∑ u, mu u * (pt (cat u true) x * pt (cat u false) y)

/-- Component `(u1, u1)`, `u ∼ μ_d`. -/
noncomputable def C3 (x y : Fin (d + 1) → Bool) : ℝ :=
  ∑ u, mu u * (pt (cat u true) x * pt (cat u true) y)

/-- The common weight `γ = |U_d| / |U_b|²`. -/
noncomputable def gam (d : ℕ) : ℝ := ((2 : ℝ) ^ d - 1) / ((2 : ℝ) ^ (d + 1) - 1) ^ 2

theorem C1_eq (x y : Fin (d + 1) → Bool) :
    C1 x y = if x (Fin.last d) = false then mu (Fin.init x) * pt (cat (Fin.init x) true) y
      else 0 := by
  rw [← sum_mul_pt_cat (fun u => mu u * pt (cat u true) y) false x]
  unfold C1; refine Finset.sum_congr rfl fun u _ => ?_; ring

theorem C2_eq (x y : Fin (d + 1) → Bool) :
    C2 x y = if x (Fin.last d) = true then mu (Fin.init x) * pt (cat (Fin.init x) false) y
      else 0 := by
  rw [← sum_mul_pt_cat (fun u => mu u * pt (cat u false) y) true x]
  unfold C2; refine Finset.sum_congr rfl fun u _ => ?_; ring

theorem C3_eq (x y : Fin (d + 1) → Bool) :
    C3 x y = if x (Fin.last d) = true then mu (Fin.init x) * pt (cat (Fin.init x) true) y
      else 0 := by
  rw [← sum_mul_pt_cat (fun u => mu u * pt (cat u true) y) true x]
  unfold C3; refine Finset.sum_congr rfl fun u _ => ?_; ring

/-- A generic mixture component `∑_u μ_d(u) δ_{(f u, g u)}` has mass one when `d ≥ 1`. -/
theorem sum_mix_component (hd : 1 ≤ d) (f g : (Fin d → Bool) → (Fin (d + 1) → Bool)) :
    ∑ x, ∑ y, ∑ u, mu u * ((pt (f u) x : ℝ) * pt (g u) y) = 1 := by
  have hx : ∀ x, ∑ y, ∑ u, mu u * ((pt (f u) x : ℝ) * pt (g u) y)
      = ∑ u, mu u * pt (f u) x := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_pt, mul_one]
  simp only [hx]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_pt, mul_one]
  exact sum_mu hd

/-- Each component is a probability law on pairs when `d ≥ 1`. -/
theorem sum_C1 (hd : 1 ≤ d) : ∑ x, ∑ y, C1 (d := d) x y = 1 :=
  sum_mix_component hd _ _

theorem sum_C2 (hd : 1 ≤ d) : ∑ x, ∑ y, C2 (d := d) x y = 1 :=
  sum_mix_component hd _ _

theorem sum_C3 (hd : 1 ≤ d) : ∑ x, ∑ y, C3 (d := d) x y = 1 :=
  sum_mix_component hd _ _

/-- **Pairwise disjointness** of the three components. -/
theorem C_disjoint (x y : Fin (d + 1) → Bool) :
    C1 x y * C2 x y = 0 ∧ C1 x y * C3 x y = 0 ∧ C2 x y * C3 x y = 0 := by
  rw [C1_eq, C2_eq, C3_eq]
  refine ⟨?_, ?_, ?_⟩
  · cases x (Fin.last d) <;> simp
  · cases x (Fin.last d) <;> simp
  · cases x (Fin.last d)
    · simp
    · have : (pt (cat (Fin.init x) false) y : ℝ) * pt (cat (Fin.init x) true) y = 0 := by
        unfold pt; split_ifs with h1 h2 <;> simp_all [cat_inj]
      simp only [ite_true]
      calc mu (Fin.init x) * pt (cat (Fin.init x) false) y *
            (mu (Fin.init x) * pt (cat (Fin.init x) true) y)
          = mu (Fin.init x) * mu (Fin.init x) *
            ((pt (cat (Fin.init x) false) y : ℝ) * pt (cat (Fin.init x) true) y) := by ring
        _ = 0 := by rw [this, mul_zero]

theorem C1_nonneg (hd : 1 ≤ d) (x y : Fin (d + 1) → Bool) : 0 ≤ C1 x y :=
  Finset.sum_nonneg fun u _ => mul_nonneg (mu_nonneg hd u)
    (mul_nonneg (pt_nonneg _ _) (pt_nonneg _ _))

theorem C2_nonneg (hd : 1 ≤ d) (x y : Fin (d + 1) → Bool) : 0 ≤ C2 x y :=
  Finset.sum_nonneg fun u _ => mul_nonneg (mu_nonneg hd u)
    (mul_nonneg (pt_nonneg _ _) (pt_nonneg _ _))

theorem C3_nonneg (hd : 1 ≤ d) (x y : Fin (d + 1) → Bool) : 0 ≤ C3 x y :=
  Finset.sum_nonneg fun u _ => mul_nonneg (mu_nonneg hd u)
    (mul_nonneg (pt_nonneg _ _) (pt_nonneg _ _))

/-- Integer arithmetic of the weights: `3 |U_d| ≤ |U_b|²`. -/
theorem three_uSize_le_sq (d : ℕ) : 3 * (2 ^ d - 1) ≤ (2 ^ (d + 1) - 1) ^ 2 := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2 : 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 := by rw [pow_succ]; omega
  rw [h2]
  nlinarith

theorem three_gam_le_one (hd : 1 ≤ d) : 3 * gam d ≤ 1 := by
  have hb := uSize_pos (Nat.le_add_left 1 d)
  have hdpos := uSize_pos hd
  unfold gam
  rw [mul_div_assoc', div_le_one (by positivity)]
  have : (2 : ℝ) ^ (d + 1) = 2 * 2 ^ d := by ring
  rw [this]
  nlinarith

/-- Local inequality used in the domination proof. -/
theorem pt_pair_le_ind {n : ℕ} (c c' y : Fin n → Bool) (hcc : c ≠ c') (hc : c ≠ bzero n)
    (hc' : c' ≠ bzero n) : (pt c y : ℝ) + pt c' y ≤ ind y := by
  unfold pt ind; split_ifs <;> simp_all

theorem pt_le_ind {n : ℕ} (c y : Fin n → Bool) (hc : c ≠ bzero n) : (pt c y : ℝ) ≤ ind y := by
  unfold pt ind; split_ifs <;> simp_all

/-- **Headline (1e): the unmarked-site mixture.** For `d ≥ 1`, the three disjoint components
`(u0,u1), (u1,u0), (u1,u1)` with `u ∼ μ_d`, each of weight `γ = |U_d|/|U_b|²`, are dominated by
`μ_b ⊗ μ_b` pointwise; the residual is a nonnegative measure of mass `1 - 3γ ≥ 0`. -/
theorem mixture_dominated (hd : 1 ≤ d) (x y : Fin (d + 1) → Bool) :
    gam d * (C1 x y + C2 x y + C3 x y) ≤ mu x * mu y := by
  obtain ⟨a, h, rfl⟩ := exists_cat x
  have hb := uSize_pos (Nat.le_add_left 1 d)
  have hdpos := uSize_pos hd
  rw [C1_eq, C2_eq, C3_eq]
  simp only [cat_last, init_cat]
  by_cases ha : a = bzero d
  · subst ha
    simp only [mu_bzero, zero_mul, ite_self, add_zero, mul_zero]
    exact mul_nonneg (mu_nonneg (Nat.le_add_left 1 d) _) (mu_nonneg (Nat.le_add_left 1 d) _)
  · have hx : cat a h ≠ bzero (d + 1) := by rw [Ne, cat_eq_bzero]; tauto
    have hT : (if h = false then (pt (cat a true) y : ℝ) else 0) +
        (if h = true then (pt (cat a false) y : ℝ) else 0) +
        (if h = true then (pt (cat a true) y : ℝ) else 0) ≤ ind y := by
      cases h
      · simpa using pt_le_ind _ y (cat_true_ne_bzero a)
      · have hne : cat a false ≠ cat a true := by simp [cat_inj]
        have h0 : cat a false ≠ bzero (d + 1) := by rw [Ne, cat_eq_bzero]; tauto
        simpa [add_assoc] using pt_pair_le_ind _ _ y hne h0 (cat_true_ne_bzero a)
    have hLHS : gam d * ((if h = false then mu a * pt (cat a true) y else 0) +
        (if h = true then mu a * pt (cat a false) y else 0) +
        (if h = true then mu a * pt (cat a true) y else 0))
        = ((2 : ℝ) ^ (d + 1) - 1)⁻¹ * ((2 : ℝ) ^ (d + 1) - 1)⁻¹ *
          ((if h = false then (pt (cat a true) y : ℝ) else 0) +
          (if h = true then (pt (cat a false) y : ℝ) else 0) +
          (if h = true then (pt (cat a true) y : ℝ) else 0)) := by
      rw [mu_of_ne a ha]
      have hg : gam d * ((2 : ℝ) ^ d - 1)⁻¹
          = ((2 : ℝ) ^ (d + 1) - 1)⁻¹ * ((2 : ℝ) ^ (d + 1) - 1)⁻¹ := by
        unfold gam; field_simp
      cases h <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
        add_zero] <;> rw [← hg] <;> ring
    rw [hLHS, mu_of_ne _ hx, mu_eq_ind y, mul_comm (ind y : ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hT (by positivity)

/-- The residual `μ_b ⊗ μ_b - γ (C₁ + C₂ + C₃)` is a nonnegative measure of mass `1 - 3γ`. -/
theorem mixture_residual (hd : 1 ≤ d) :
    (∀ x y : Fin (d + 1) → Bool, 0 ≤ mu x * mu y - gam d * (C1 x y + C2 x y + C3 x y)) ∧
    ∑ x : Fin (d + 1) → Bool, ∑ y, (mu x * mu y - gam d * (C1 x y + C2 x y + C3 x y))
      = 1 - 3 * gam d ∧ 0 ≤ 1 - 3 * gam d := by
  refine ⟨fun x y => sub_nonneg.2 (mixture_dominated hd x y), ?_, by
    linarith [three_gam_le_one hd]⟩
  simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_C1 hd, sum_C2 hd, sum_C3 hd,
    ← sum_mul, sum_mu (Nat.le_add_left 1 d)]
  ring

end Mixture

/-! ## §4 The simultaneous degree-drop lemma (every commutative ring, every degree) -/

section DegreeDrop

open MvPolynomial

variable {R : Type*} [CommRing R] {σ τ : Type*}

/-- One copy of the two-copy substitution: a live variable `i` becomes the shared variable
`X (ℓ i)`, a frozen variable becomes the constant `C (a i)`. -/
noncomputable def subst (live : σ → Prop) [DecidablePred live] (ℓ : σ → τ) (a : σ → R) :
    σ → MvPolynomial τ R :=
  fun i => if live i then X (ℓ i) else C (a i)

theorem totalDegree_X_le_one (s : τ) : (X s : MvPolynomial τ R).totalDegree ≤ 1 := by
  simpa [X] using totalDegree_monomial_le (Finsupp.single s 1) (1 : R)

/-- Factorization of a substituted monomial into its live part times a frozen constant. -/
theorem subst_monomial_prod (live : σ → Prop) [DecidablePred live] (ℓ : σ → τ) (a : σ → R)
    (m : σ →₀ ℕ) :
    (m.prod fun i k => subst live ℓ a i ^ k)
      = (∏ i ∈ m.support with live i, (X (ℓ i) : MvPolynomial τ R) ^ m i) *
        C (∏ i ∈ m.support with ¬ live i, a i ^ m i) := by
  rw [Finsupp.prod, ← Finset.prod_filter_mul_prod_filter_not m.support live, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_filter] at hi
    simp [subst, hi.2]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_filter] at hi
    simp [subst, hi.2]

/-- The degree drop for a single monomial. -/
theorem monomial_drop (live : σ → Prop) [DecidablePred live] (ℓ : σ → τ) (a b : σ → R)
    (m : σ →₀ ℕ) (c : R) (d : ℕ) (hm : (m.sum fun _ e => e) ≤ d) :
    (aeval (subst live ℓ a) (monomial m c) - aeval (subst live ℓ b) (monomial m c)).totalDegree
      ≤ d - 1 := by
  rw [aeval_monomial, aeval_monomial, subst_monomial_prod, subst_monomial_prod]
  set Q : MvPolynomial τ R := ∏ i ∈ m.support with live i, (X (ℓ i) : MvPolynomial τ R) ^ m i
  have hdiff : algebraMap R (MvPolynomial τ R) c * (Q * C (∏ i ∈ m.support with ¬ live i,
      a i ^ m i)) - algebraMap R (MvPolynomial τ R) c * (Q * C (∏ i ∈ m.support with ¬ live i,
      b i ^ m i)) = Q * C (c * ((∏ i ∈ m.support with ¬ live i, a i ^ m i) -
        ∏ i ∈ m.support with ¬ live i, b i ^ m i)) := by
    rw [algebraMap_eq, map_mul, map_sub]; ring
  rw [hdiff]
  by_cases hF : (m.support.filter fun i => ¬ live i) = ∅
  · simp [hF]
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hF
    have hQ : Q.totalDegree ≤ ∑ i ∈ m.support with live i, m i := by
      refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (totalDegree_pow _ _).trans (by
        simpa using Nat.mul_le_mul_left (m i) (totalDegree_X_le_one (R := R) (ℓ i)))
    have hsplit := Finset.sum_filter_add_sum_filter_not m.support live (fun i => m i)
    have hj1 : 1 ≤ ∑ i ∈ m.support with ¬ live i, m i := by
      have hjm : m j ≠ 0 := Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hj).1
      calc 1 ≤ m j := Nat.one_le_iff_ne_zero.2 hjm
        _ ≤ ∑ i ∈ m.support with ¬ live i, m i :=
          Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hj
    have hmsum : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
    calc (Q * C _).totalDegree ≤ Q.totalDegree + (C _ : MvPolynomial τ R).totalDegree :=
          totalDegree_mul _ _
      _ = Q.totalDegree := by rw [totalDegree_C, add_zero]
      _ ≤ d - 1 := by omega

/-- **Headline (2): simultaneous degree drop, every commutative ring.** If `P` has total degree
at most `d`, and the two copies `x, y` agree on every live variable (both substituted by the same
shared variable `X (ℓ i)`) while every other variable is frozen to a constant (possibly different
in the two copies), then `P(x) - P(y)` has total degree at most `d - 1`: every top-degree
monomial in the live variables cancels identically. -/
theorem degree_drop (live : σ → Prop) [DecidablePred live] (ℓ : σ → τ) (a b : σ → R)
    (P : MvPolynomial σ R) (d : ℕ) (hP : P.totalDegree ≤ d) :
    (aeval (subst live ℓ a) P - aeval (subst live ℓ b) P).totalDegree ≤ d - 1 := by
  rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  exact totalDegree_finsetSum_le fun m hm =>
    monomial_drop live ℓ a b m _ d ((le_totalDegree hm).trans hP)

/-- **Headline (2'), block form over `ZMod p`:** `N` blocks of `b` bits, any prime `p`. -/
theorem degree_drop_blocks (p : ℕ) [Fact p.Prime] {N b : ℕ}
    (live : Fin N × Fin b → Prop) [DecidablePred live] (ℓ : Fin N × Fin b → τ)
    (a a' : Fin N × Fin b → ZMod p) (P : MvPolynomial (Fin N × Fin b) (ZMod p)) (d : ℕ)
    (hP : P.totalDegree ≤ d) :
    (aeval (subst live ℓ a) P - aeval (subst live ℓ a') P).totalDegree ≤ d - 1 :=
  degree_drop live ℓ a a' P d hP

end DegreeDrop

/-! ## §5 The additive character `e_p` -/

section Character

variable {p : ℕ}

/-- `e_p(z) = exp(2πi z/p)`. -/
noncomputable def ep (p : ℕ) (z : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℝ) : ℂ) / p)

theorem ep_eq_toCircle [NeZero p] (z : ZMod p) : ep p z = (ZMod.toCircle z : ℂ) := by
  rw [ZMod.toCircle_apply, ep, Complex.ofReal_natCast]

theorem norm_ep [NeZero p] (z : ZMod p) : ‖ep p z‖ = 1 := by
  rw [ep_eq_toCircle]; exact Circle.norm_coe _

theorem ep_add [NeZero p] (a b : ZMod p) : ep p (a + b) = ep p a * ep p b := by
  simp only [ep_eq_toCircle, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem ep_zero [NeZero p] : ep p 0 = 1 := by
  simp [ep_eq_toCircle, AddChar.map_zero_eq_one]

theorem star_ep [NeZero p] (z : ZMod p) : star (ep p z) = ep p (-z) := by
  rw [ep_eq_toCircle, ep_eq_toCircle, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

theorem ep_neg_mul_self [NeZero p] (z : ZMod p) : ep p (-z) * ep p z = 1 := by
  rw [← ep_add, neg_add_cancel, ep_zero]

/-- Nontriviality: `e_p(1) ≠ 1` for `p ≥ 2`. -/
theorem ep_one_ne_one (hp : 2 ≤ p) : ep p 1 ≠ 1 := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  intro h
  have h0 : ep p 1 = ep p 0 := by rw [h, ep_zero]
  rw [ep_eq_toCircle, ep_eq_toCircle] at h0
  have := ZMod.injective_toCircle (Subtype.ext h0)
  exact one_ne_zero this

theorem norm_one_sub_ep_pos (hp : 2 ≤ p) : 0 < ‖1 - ep p 1‖ := by
  rw [norm_pos_iff, sub_ne_zero]; exact (ep_one_ne_one hp).symm

end Character

/-! ## §6 Product measures, Boolean evaluation, and sharpness at degree `b` -/

section Sharpness

open MvPolynomial

variable {N b : ℕ}

/-- The product weight `μ_b^{⊗N}(x) = ∏_i μ_b(x_i)`. -/
noncomputable def muN (x : Fin N → Fin b → Bool) : ℝ := ∏ i, mu (x i)

/-- Expectation under `μ_b^{⊗N}`. -/
noncomputable def Emu (f : (Fin N → Fin b → Bool) → ℂ) : ℂ := ∑ x, (muN x : ℂ) * f x

theorem sum_muN (hb : 1 ≤ b) : ∑ x : Fin N → Fin b → Bool, muN x = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin N) (v : Fin b → Bool) => mu v)
  simp only [sum_mu hb, prod_const_one] at h
  exact h.symm

theorem muN_eq_zero_of (x : Fin N → Fin b → Bool) (i : Fin N) (hi : x i = bzero b) :
    muN x = 0 :=
  Finset.prod_eq_zero (mem_univ i) (by rw [hi, mu_bzero])

/-- An observable constant on the support of `μ_b^{⊗N}` has that constant as its mean. -/
theorem Emu_eq_of_support (hb : 1 ≤ b) (f : (Fin N → Fin b → Bool) → ℂ) (c : ℂ)
    (hf : ∀ x, (∀ i, x i ≠ bzero b) → f x = c) : Emu f = c := by
  have : ∀ x : Fin N → Fin b → Bool, (muN x : ℂ) * f x = (muN x : ℂ) * c := by
    intro x
    by_cases hx : ∀ i, x i ≠ bzero b
    · rw [hf x hx]
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      simp [muN_eq_zero_of x i hi]
  unfold Emu
  simp only [this, ← sum_mul]
  rw [← Complex.ofReal_sum, sum_muN hb, Complex.ofReal_one, one_mul]

/-- Boolean evaluation point over `ZMod p`. -/
def bits (p : ℕ) (x : Fin N → Fin b → Bool) : Fin N × Fin b → ZMod p :=
  fun ia => if x ia.1 ia.2 then 1 else 0

/-- The phase `e_p(P(x))` of a polynomial on `N` blocks of `b` bits. -/
noncomputable def phase (p : ℕ) (P : MvPolynomial (Fin N × Fin b) (ZMod p))
    (x : Fin N → Fin b → Bool) : ℂ :=
  ep p (eval (bits p x) P)

/-- The sharpness polynomial `P_sharp(x) = ∑_i ∏_a (1 - x_{i,a})`. -/
noncomputable def Psharp (p N b : ℕ) : MvPolynomial (Fin N × Fin b) (ZMod p) :=
  ∑ i : Fin N, ∏ a : Fin b, (1 - X (i, a))

/-- `P_sharp` has total degree at most `b`. -/
theorem Psharp_totalDegree (p N b : ℕ) : (Psharp p N b).totalDegree ≤ b := by
  refine totalDegree_finsetSum_le fun i _ => ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ a : Fin b, (1 - X (i, a) : MvPolynomial (Fin N × Fin b) (ZMod p)).totalDegree
      ≤ ∑ _a : Fin b, 1 := Finset.sum_le_sum fun a _ =>
        (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le_one _))
    _ = b := by simp

theorem prod_one_sub_bits (p : ℕ) (v : Fin b → Bool) :
    (∏ a : Fin b, (1 - (if v a then 1 else 0) : ZMod p)) = if v = bzero b then 1 else 0 := by
  by_cases hv : v = bzero b
  · subst hv; simp [bzero]
  · simp only [hv, ↓reduceIte]
    have : ∃ a, v a = true := by
      by_contra h
      push Not at h
      exact hv (funext fun a => by simpa [bzero] using h a)
    obtain ⟨a, ha⟩ := this
    exact Finset.prod_eq_zero (mem_univ a) (by simp [ha])

theorem eval_Psharp (p : ℕ) (x : Fin N → Fin b → Bool) :
    eval (bits p x) (Psharp p N b) = ∑ i, if x i = bzero b then 1 else 0 := by
  simp [Psharp, bits, prod_one_sub_bits]

/-- **Headline (4): exact sharpness at degree `b`.** For every `p > 0`, `b ≥ 1`, `N`:
`∑_i ‖E e_p(P_sharp(x_{i←0})) - E e_p(P_sharp(x))‖ = N ‖1 - e_p(1)‖`. -/
theorem sharpness (p : ℕ) [NeZero p] (N b : ℕ) (hb : 1 ≤ b) :
    ∑ i : Fin N, ‖Emu (fun x => phase p (Psharp p N b) (Function.update x i (bzero b)))
        - Emu (fun x => phase p (Psharp p N b) x)‖ = (N : ℝ) * ‖1 - ep p 1‖ := by
  have h1 : ∀ i : Fin N,
      Emu (fun x => phase p (Psharp p N b) (Function.update x i (bzero b))) = ep p 1 := by
    intro i
    refine Emu_eq_of_support hb _ _ fun x hx => ?_
    unfold phase
    rw [eval_Psharp]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj, hx j]
    · simp
  have h0 : Emu (fun x => phase p (Psharp p N b) x) = 1 := by
    refine Emu_eq_of_support hb _ _ fun x hx => ?_
    unfold phase
    rw [eval_Psharp]
    simp [hx, ep_zero]
  simp only [h1, h0, norm_sub_rev (ep p 1), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Headline (4'): degree `b` admits no `N`-uniform bound** for any `p ≥ 2`, `b ≥ 1`. -/
theorem sharpness_unbounded (p : ℕ) (hp : 2 ≤ p) (b : ℕ) (hb : 1 ≤ b) :
    haveI : NeZero p := ⟨by omega⟩
    ¬ ∃ C : ℝ, ∀ N : ℕ, ∑ i : Fin N,
      ‖Emu (fun x => phase p (Psharp p N b) (Function.update x i (bzero b)))
        - Emu (fun x => phase p (Psharp p N b) x)‖ ≤ C := by
  have : NeZero p := ⟨by omega⟩
  rintro ⟨C, hC⟩
  have hδ := norm_one_sub_ep_pos hp
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ‖1 - ep p 1‖)
  have := hC N
  rw [sharpness p N b hb] at this
  rw [div_lt_iff₀ hδ] at hN
  linarith

end Sharpness

/-! ## §7 Analytic building blocks -/

section Analytic

open scoped InnerProductSpace

/-- `M^{3/2} = M √M` for `M ≥ 0`. -/
theorem rpow_three_halves {M : ℝ} (hM : 0 ≤ M) : M ^ (3 / 2 : ℝ) = M * Real.sqrt M := by
  rcases hM.eq_or_lt with h | h
  · subst h; simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h,
      Real.rpow_one]

/-- **Algebraic closure.** `c M² ≤ A + B M^{3/2}` forces `M ≤ max 1 ((A + B)/c)²`. -/
theorem closure_bound {c A B M : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : c * M ^ 2 ≤ A + B * (M * Real.sqrt M)) : M ≤ max 1 (((A + B) / c) ^ 2) := by
  rcases le_or_gt M 1 with h1 | h1
  · exact le_max_of_le_left h1
  · refine le_max_of_le_right ?_
    set t := Real.sqrt M with ht
    have htM : t ^ 2 = M := Real.sq_sqrt hM
    have ht1 : 1 < t := by
      rw [ht, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) h1
    have ht0 : 0 < t := by linarith
    have e1 : M ^ 2 = t ^ 4 := by rw [← htM]; ring
    have e2 : M * t = t ^ 3 := by rw [← htM]; ring
    rw [e1, e2] at h
    have hA3 : A ≤ A * t ^ 3 := le_mul_of_one_le_right hA (one_le_pow₀ ht1.le)
    have h' : c * t * t ^ 3 ≤ (A + B) * t ^ 3 := by nlinarith
    have h'' : c * t ≤ A + B := le_of_mul_le_mul_right h' (by positivity)
    have h3 : t ≤ (A + B) / c := by rw [le_div_iff₀ hc]; linarith
    rw [← htM]
    exact pow_le_pow_left₀ ht0.le h3 2

/-- **Algebraic closure, two-regime form.** `c M² ≤ A + B M^{3/2}` forces
`M ≤ max (√(2A/c)) ((2B/c)²)`. -/
theorem closure_bound_sharp {c A B M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (h : c * M ^ 2 ≤ A + B * (M * Real.sqrt M)) :
    M ≤ max (Real.sqrt (2 * A / c)) ((2 * B / c) ^ 2) := by
  have hs := Real.sqrt_nonneg M
  have hMs : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM
  rcases le_total (B * (M * Real.sqrt M)) A with hAB | hAB
  · refine le_max_of_le_left ?_
    have : M ^ 2 ≤ 2 * A / c := by rw [le_div_iff₀ hc]; nlinarith
    calc M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM).symm
      _ ≤ Real.sqrt (2 * A / c) := Real.sqrt_le_sqrt this
  · refine le_max_of_le_right ?_
    rcases hM.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 h0
      have hc2 : c * M ^ 2 ≤ 2 * B * (M * Real.sqrt M) := by linarith
      have : c * Real.sqrt M ≤ 2 * B := by
        have e : c * M ^ 2 = (c * Real.sqrt M) * (M * Real.sqrt M) := by
          rw [show M ^ 2 = M * (Real.sqrt M) ^ 2 by rw [hMs]; ring]; ring
        rw [e] at hc2
        exact le_of_mul_le_mul_right hc2 (by positivity)
      have h3 : Real.sqrt M ≤ 2 * B / c := by rw [le_div_iff₀ hc]; linarith
      calc M = Real.sqrt M ^ 2 := hMs.symm
        _ ≤ (2 * B / c) ^ 2 := pow_le_pow_left₀ hs h3 2

/-- The same closure with a genuine real power `M^{3/2}`. -/
theorem closure_bound_rpow {c A B M : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : c * M ^ 2 ≤ A + B * M ^ (3 / 2 : ℝ)) : M ≤ max 1 (((A + B) / c) ^ 2) :=
  closure_bound hc hA hM (by rwa [rpow_three_halves hM] at h)

/-- **Cauchy–Schwarz contraction** `|∑ X conj Y| ≤ ‖X‖₂ ‖Y‖₂`. -/
theorem norm_sum_mul_star_le {ι : Type*} (s : Finset ι) (X Y : ι → ℂ) :
    ‖∑ i ∈ s, X i * star (Y i)‖
      ≤ Real.sqrt (∑ i ∈ s, ‖X i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖Y i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt s _ _

/-- **Disjoint-box contraction, one-sided errors (`r = 0` against `r > 0`):**
`‖X‖₂² ≤ C₁ M²` and `‖Y‖₂² ≤ C₂ M` give `|∑ X conj Y| ≤ √(C₁ C₂) M^{3/2}`. -/
theorem contraction_three_halves {ι : Type*} (s : Finset ι) (X Y : ι → ℂ) {C₁ C₂ M : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M)
    (hX : ∑ i ∈ s, ‖X i‖ ^ 2 ≤ C₁ * M ^ 2) (hY : ∑ i ∈ s, ‖Y i‖ ^ 2 ≤ C₂ * M) :
    ‖∑ i ∈ s, X i * star (Y i)‖ ≤ Real.sqrt (C₁ * C₂) * (M * Real.sqrt M) := by
  refine (norm_sum_mul_star_le s X Y).trans ?_
  calc Real.sqrt (∑ i ∈ s, ‖X i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖Y i‖ ^ 2)
      ≤ Real.sqrt (C₁ * M ^ 2) * Real.sqrt (C₂ * M) :=
        mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (C₁ * C₂) * (M * Real.sqrt M) := by
        rw [Real.sqrt_mul hC₁, Real.sqrt_mul hC₂, Real.sqrt_mul hC₁, Real.sqrt_sq hM]
        ring

/-- **Disjoint-box contraction, two-sided errors:** `‖X‖₂² ≤ C₁ M`, `‖Y‖₂² ≤ C₂ M` give
`|∑ X conj Y| ≤ √(C₁ C₂) M`. -/
theorem contraction_linear {ι : Type*} (s : Finset ι) (X Y : ι → ℂ) {C₁ C₂ M : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M)
    (hX : ∑ i ∈ s, ‖X i‖ ^ 2 ≤ C₁ * M) (hY : ∑ i ∈ s, ‖Y i‖ ^ 2 ≤ C₂ * M) :
    ‖∑ i ∈ s, X i * star (Y i)‖ ≤ Real.sqrt (C₁ * C₂) * M := by
  refine (norm_sum_mul_star_le s X Y).trans ?_
  calc Real.sqrt (∑ i ∈ s, ‖X i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖Y i‖ ^ 2)
      ≤ Real.sqrt (C₁ * M) * Real.sqrt (C₂ * M) :=
        mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (C₁ * C₂) * M := by
        rw [Real.sqrt_mul hC₁, Real.sqrt_mul hC₂, Real.sqrt_mul hC₁]
        have := Real.mul_self_sqrt hM
        linear_combination (Real.sqrt C₁ * Real.sqrt C₂) * this

/-- **Sup-times-mass bound:** `max |v| ≤ K`, `∑ |v| ≤ M` give `∑ |v|² ≤ K M`. -/
theorem sum_sq_le_max_mul_sum {ι : Type*} (s : Finset ι) (v : ι → ℂ) {K M : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ i ∈ s, ‖v i‖ ≤ K) (hM : ∑ i ∈ s, ‖v i‖ ≤ M) : ∑ i ∈ s, ‖v i‖ ^ 2 ≤ K * M := by
  calc ∑ i ∈ s, ‖v i‖ ^ 2 ≤ ∑ i ∈ s, K * ‖v i‖ := Finset.sum_le_sum fun i hi => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hK i hi) (norm_nonneg _)
    _ = K * ∑ i ∈ s, ‖v i‖ := by rw [Finset.mul_sum]
    _ ≤ K * M := mul_le_mul_of_nonneg_left hM hK0

/-- **Bessel's inequality for orthogonal (unnormalized) families.** If `φ_i` are pairwise
orthogonal with `‖φ_i‖² ≤ C`, then `∑_i |⟨φ_i, f⟩|² ≤ C ‖f‖²`. -/
theorem bessel_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (s : Finset ι) (φ : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0) {C : ℝ} (hC : 0 < C)
    (hnorm : ∀ i ∈ s, ‖φ i‖ ^ 2 ≤ C) (f : E) :
    ∑ i ∈ s, ‖⟪φ i, f⟫_ℂ‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
  set S := ∑ i ∈ s, ‖⟪φ i, f⟫_ℂ‖ ^ 2 with hS
  set g : E := ∑ i ∈ s, (⟪φ i, f⟫_ℂ / (C : ℂ)) • φ i with hg
  have hCne : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have hgf : ⟪g, f⟫_ℂ = ((S / C : ℝ) : ℂ) := by
    rw [hg, sum_inner]
    simp only [inner_smul_left]
    rw [hS, Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
      Complex.ofReal_pow]
  have hgg : ⟪g, g⟫_ℂ = ∑ i ∈ s, ((‖⟪φ i, f⟫_ℂ‖ ^ 2 / C ^ 2 * ‖φ i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hg, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have h1 := Complex.conj_mul' (⟪φ i, f⟫_ℂ)
      push_cast
      rw [map_div₀, Complex.conj_ofReal]
      field_simp
      linear_combination ((‖φ i‖ : ℂ) ^ 2) * h1
    · intro j hj hji
      rw [inner_smul_right, inner_smul_left, horth i hi j hj (Ne.symm hji), mul_zero, mul_zero]
    · intro h; exact absurd hi h
  have hnormg : ‖g‖ ^ 2 ≤ S / C := by
    have h2 : ‖g‖ ^ 2 = ∑ i ∈ s, ‖⟪φ i, f⟫_ℂ‖ ^ 2 / C ^ 2 * ‖φ i‖ ^ 2 := by
      have := congrArg Complex.re hgg
      rw [inner_self_eq_norm_sq_to_K] at this
      rw [← Complex.ofReal_sum] at this
      exact_mod_cast this
    rw [h2]
    calc ∑ i ∈ s, ‖⟪φ i, f⟫_ℂ‖ ^ 2 / C ^ 2 * ‖φ i‖ ^ 2
        ≤ ∑ i ∈ s, ‖⟪φ i, f⟫_ℂ‖ ^ 2 / C ^ 2 * C := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hnorm i hi) (by positivity)
      _ = S / C := by
          rw [← Finset.sum_mul, ← Finset.sum_div, ← hS]
          field_simp
  have hre : RCLike.re ⟪f, g⟫_ℂ = S / C := by
    rw [← inner_conj_symm, hgf]; simp
  have h0 := norm_sub_sq (𝕜 := ℂ) f g
  rw [hre] at h0
  have hfg : 0 ≤ ‖f - g‖ ^ 2 := sq_nonneg _
  have hSC : S / C ≤ ‖f‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ hC] at hSC
  linarith

end Analytic

/-! ## §8 The random-halving second-moment split lemma (all `k`) -/

section Split

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product-weighted `k`-group sum `∑_i (∏_j c_j(i_j)) A(i)`. -/
def wsum (A : (Fin k → ι) → ℂ) (c : Fin k → ι → ℂ) : ℂ :=
  ∑ i : Fin k → ι, (∏ j, c j (i j)) * A i

/-- Unit-bounded product weights `|c_{j,t}| ≤ 1`. -/
def Bdd (c : Fin k → ι → ℂ) : Prop := ∀ j t, ‖c j t‖ ≤ 1

/-- Indicator weight `δ_{t₀}` used to fix one index. -/
def dlt (t₀ : ι) : ι → ℂ := fun t => if t = t₀ then 1 else 0

/-- Phase alignment `conj z / |z|` (and `0` at `0`). -/
noncomputable def align (z : ℂ) : ℂ := if z = 0 then 0 else star z / (‖z‖ : ℂ)

theorem norm_align_le (z : ℂ) : ‖align z‖ ≤ 1 := by
  unfold align; split_ifs with h
  · simp
  · simp [h]

theorem align_mul (z : ℂ) : align z * z = (‖z‖ : ℂ) := by
  unfold align; split_ifs with h
  · simp [h]
  · have hz : (‖z‖ : ℂ) ≠ 0 := by simpa using h
    rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', div_eq_iff hz]
    ring

omit [Fintype ι] [DecidableEq ι] in
theorem prod_update (c : Fin k → ι → ℂ) (j₀ : Fin k) (w : ι → ℂ) (i : Fin k → ι) :
    ∏ j, Function.update c j₀ w j (i j) = w (i j₀) * ∏ j ∈ {j₀}ᶜ, c j (i j) := by
  rw [Fintype.prod_eq_mul_prod_compl j₀, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (by simpa using hj)]

/-- **Multilinearity in one group.** -/
theorem wsum_update_linear (A : (Fin k → ι) → ℂ) (c : Fin k → ι → ℂ) (j₀ : Fin k)
    (w : ι → ℂ) :
    ∑ t, w t * wsum A (Function.update c j₀ (dlt t)) = wsum A (Function.update c j₀ w) := by
  unfold wsum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [prod_update]
  simp [dlt, ← mul_assoc]

omit [DecidableEq ι] in
theorem wsum_zero_weights (A : (Fin k → ι) → ℂ) (hk : 0 < k) : wsum A 0 = 0 := by
  unfold wsum
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.prod_eq_zero (mem_univ ⟨0, hk⟩) (by simp), zero_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem bdd_zero : Bdd (0 : Fin k → ι → ℂ) := fun _ _ => by simp

omit [Fintype ι] [DecidableEq ι] in
theorem bdd_one : Bdd (1 : Fin k → ι → ℂ) := fun _ _ => by simp

/-! ### Signs, selectors and coordinate flips on `Ω = Fin k → ι → Bool` -/

/-- Selector of side `s` (`true` = left, `false` = right). -/
def sel (σ : Fin k → ι → Bool) (s : Bool) : Fin k → ι → ℂ :=
  fun j t => if σ j t = s then 1 else 0

/-- Sign relative to side `s`: `+1` on side `s`, `-1` otherwise. -/
def sgn (σ : Fin k → ι → Bool) (s : Bool) : Fin k → ι → ℂ :=
  fun j t => if σ j t = s then 1 else -1

omit [Fintype ι] [DecidableEq ι] in
theorem sel_eq (σ : Fin k → ι → Bool) (s : Bool) (j : Fin k) (t : ι) :
    sel σ s j t = (sgn σ s j t + 1) * 2⁻¹ := by
  unfold sel sgn; split_ifs <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem sgn_mul_star_self (σ : Fin k → ι → Bool) (s : Bool) (j : Fin k) (t : ι) :
    sgn σ s j t * star (sgn σ s j t) = 1 := by
  unfold sgn; split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem norm_sgn (σ : Fin k → ι → Bool) (s : Bool) (j : Fin k) (t : ι) :
    ‖sgn σ s j t‖ = 1 := by
  unfold sgn; split_ifs <;> simp

/-- Flip one coordinate `(j₀, t₀)` of the split. -/
def flipAt (j₀ : Fin k) (t₀ : ι) (σ : Fin k → ι → Bool) : Fin k → ι → Bool :=
  Function.update σ j₀ (Function.update (σ j₀) t₀ (!σ j₀ t₀))

omit [Fintype ι] in
theorem flipAt_flipAt (j₀ : Fin k) (t₀ : ι) (σ : Fin k → ι → Bool) :
    flipAt j₀ t₀ (flipAt j₀ t₀ σ) = σ := by
  unfold flipAt
  simp only [Function.update_self, Bool.not_not, Function.update_idem]
  simp [Function.update_eq_self]

omit [Fintype ι] in
theorem flipAt_of_ne_j {j₀ j : Fin k} (hj : j ≠ j₀) (t₀ : ι) (σ : Fin k → ι → Bool) :
    flipAt j₀ t₀ σ j = σ j := by
  unfold flipAt; rw [Function.update_of_ne hj]

omit [Fintype ι] in
theorem flipAt_self (j₀ : Fin k) (t₀ : ι) (σ : Fin k → ι → Bool) :
    flipAt j₀ t₀ σ j₀ t₀ = !σ j₀ t₀ := by
  simp [flipAt]

omit [Fintype ι] in
theorem flipAt_of_ne_t (j₀ : Fin k) {t₀ t : ι} (ht : t ≠ t₀) (σ : Fin k → ι → Bool) :
    flipAt j₀ t₀ σ j₀ t = σ j₀ t := by
  simp [flipAt, Function.update_of_ne ht]

omit [Fintype ι] in
theorem sgn_flipAt_self (j₀ : Fin k) (t₀ : ι) (σ : Fin k → ι → Bool) (s : Bool) :
    sgn (flipAt j₀ t₀ σ) s j₀ t₀ = - sgn σ s j₀ t₀ := by
  unfold sgn; rw [flipAt_self]
  cases σ j₀ t₀ <;> cases s <;> simp

omit [Fintype ι] in
theorem sgn_flipAt_of_ne_t (j₀ : Fin k) {t₀ t : ι} (ht : t ≠ t₀) (σ : Fin k → ι → Bool)
    (s : Bool) : sgn (flipAt j₀ t₀ σ) s j₀ t = sgn σ s j₀ t := by
  unfold sgn; rw [flipAt_of_ne_t j₀ ht]

/-- **Rademacher vanishing.** A function odd under one coordinate flip has sum zero. -/
theorem sum_eq_zero_of_flip_odd (j₀ : Fin k) (t₀ : ι) (h : (Fin k → ι → Bool) → ℂ)
    (hh : ∀ σ, h (flipAt j₀ t₀ σ) = - h σ) : ∑ σ, h σ = 0 := by
  have hinv : Function.Involutive (flipAt j₀ t₀) := flipAt_flipAt j₀ t₀
  have h1 := Equiv.sum_comp hinv.toPerm h
  simp only [Function.Involutive.coe_toPerm, hh, sum_neg_distrib] at h1
  linear_combination (-1 / 2 : ℂ) * h1

/-! ### The subset expansion of the selector -/

/-- Group-`T` sign weights: `sgn` on the groups in `T`, `1` elsewhere. -/
def cT (T : Finset (Fin k)) (σ : Fin k → ι → Bool) (s : Bool) : Fin k → ι → ℂ :=
  fun j t => if j ∈ T then sgn σ s j t else 1

omit [Fintype ι] [DecidableEq ι] in
theorem bdd_cT (T : Finset (Fin k)) (σ : Fin k → ι → Bool) (s : Bool) : Bdd (cT T σ s) := by
  intro j t; unfold cT; split_ifs
  · rw [norm_sgn]
  · simp

omit [Fintype ι] [DecidableEq ι] in
theorem cT_empty (σ : Fin k → ι → Bool) (s : Bool) : cT ∅ σ s = 1 := by
  funext j t; simp [cT]

omit [Fintype ι] [DecidableEq ι] in
theorem prod_sel_expand (σ : Fin k → ι → Bool) (s : Bool) (i : Fin k → ι) :
    ∏ j, sel σ s j (i j) = (2 ^ k)⁻¹ * ∑ T ∈ (univ : Finset (Fin k)).powerset,
      ∏ j, cT T σ s j (i j) := by
  simp_rw [sel_eq, add_mul, one_mul]
  rw [Finset.prod_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTsub : T ⊆ univ := Finset.mem_powerset.1 hT
  have hcT : ∏ j, cT T σ s j (i j) = ∏ j ∈ T, sgn σ s j (i j) := by
    unfold cT; rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hcT, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  have hcard := Finset.card_sdiff_add_card_eq_card hTsub
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have : ((2 : ℂ) ^ k)⁻¹ = (2⁻¹) ^ T.card * (2⁻¹) ^ (univ \ T).card := by
    rw [← pow_add, add_comm, hcard, inv_pow]
  rw [this]; ring

omit [DecidableEq ι] in
theorem wsum_sel_expand (A : (Fin k → ι) → ℂ) (σ : Fin k → ι → Bool) (s : Bool) :
    wsum A (sel σ s) = (2 ^ k)⁻¹ * ∑ T ∈ (univ : Finset (Fin k)).powerset,
      wsum A (cT T σ s) := by
  unfold wsum
  simp_rw [prod_sel_expand, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq ι] in
/-- The centered split sum is `2^{-k}` times the nonempty-subset terms. -/
theorem wsum_sel_sub (A : (Fin k → ι) → ℂ) (σ : Fin k → ι → Bool) (s : Bool) :
    wsum A (sel σ s) - (2 ^ k)⁻¹ * wsum A 1 = (2 ^ k)⁻¹ *
      ∑ T ∈ ((univ : Finset (Fin k)).powerset).erase ∅, wsum A (cT T σ s) := by
  rw [wsum_sel_expand, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), cT_empty]
  ring

/-! ### One nonempty subset: the conditional Rademacher estimate -/

omit [Fintype ι] in
theorem cT_flip_update (T : Finset (Fin k)) (j₀ : Fin k) (t₀ : ι) (σ : Fin k → ι → Bool)
    (s : Bool) (w : ι → ℂ) :
    Function.update (cT T (flipAt j₀ t₀ σ) s) j₀ w = Function.update (cT T σ s) j₀ w := by
  funext j t
  by_cases hj : j = j₀
  · subst hj; simp
  · simp only [Function.update_of_ne hj, cT, sgn, flipAt_of_ne_j hj]

/-- **The single-subset second moment.** If `T ≠ ∅`, fixed-index sums are at most `K` and all
unit-weighted sums are at most `M`, then `∑_σ |Z_T(σ)|² ≤ |Ω| K M`. -/
theorem sum_norm_sq_cT_le (A : (Fin k → ι) → ℂ) {K M : ℝ} (hK0 : 0 ≤ K)
    (hM : ∀ c, Bdd c → ‖wsum A c‖ ≤ M)
    (hK : ∀ j₀ t₀ c, Bdd c → ‖wsum A (Function.update c j₀ (dlt t₀))‖ ≤ K)
    (T : Finset (Fin k)) (hT : T.Nonempty) (s : Bool) :
    ∑ σ : Fin k → ι → Bool, ‖wsum A (cT T σ s)‖ ^ 2
      ≤ Fintype.card (Fin k → ι → Bool) * (K * M) := by
  obtain ⟨j₀, hj₀⟩ := hT
  obtain ⟨v, hv⟩ : ∃ v : ι → (Fin k → ι → Bool) → ℂ,
      ∀ t σ, v t σ = wsum A (Function.update (cT T σ s) j₀ (dlt t)) := ⟨_, fun _ _ => rfl⟩
  -- (i) the decomposition along group `j₀`
  have hZ : ∀ σ, wsum A (cT T σ s) = ∑ t, sgn σ s j₀ t * v t σ := by
    intro σ
    have hw : cT T σ s j₀ = sgn σ s j₀ := by funext t; simp [cT, hj₀]
    simp only [hv]
    rw [wsum_update_linear, ← hw, Function.update_eq_self]
  -- (ii) the `v`'s do not see group `j₀`
  have hvflip : ∀ t t₀ σ, v t (flipAt j₀ t₀ σ) = v t σ := by
    intro t t₀ σ; simp only [hv, cT_flip_update]
  -- (iii) orthogonality
  have horth : ∑ σ : Fin k → ι → Bool, ((‖wsum A (cT T σ s)‖ ^ 2 : ℝ) : ℂ)
      = ∑ t, ∑ σ : Fin k → ι → Bool, ((‖v t σ‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ σ, ((‖wsum A (cT T σ s)‖ ^ 2 : ℝ) : ℂ)
        = ∑ t, ∑ t', sgn σ s j₀ t * v t σ * star (sgn σ s j₀ t' * v t' σ) := by
      intro σ
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, hZ σ, star_sum,
        Finset.sum_mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      have h1 := sgn_mul_star_self σ s j₀ t
      rw [star_mul', Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
      linear_combination (v t σ * star (v t σ)) * h1
    · intro t' _ ht'
      refine sum_eq_zero_of_flip_odd j₀ t _ fun σ => ?_
      rw [sgn_flipAt_self, sgn_flipAt_of_ne_t j₀ ht', hvflip, hvflip]
      ring
    · simp
  have horth' : ∑ σ : Fin k → ι → Bool, ‖wsum A (cT T σ s)‖ ^ 2
      = ∑ t, ∑ σ : Fin k → ι → Bool, ‖v t σ‖ ^ 2 := by
    exact_mod_cast horth
  rw [horth', Finset.sum_comm]
  -- (iv) the per-split estimate `∑_t |v_t|² ≤ K M`
  have hper : ∀ σ, ∑ t, ‖v t σ‖ ^ 2 ≤ K * M := by
    intro σ
    have hmax : ∀ t, ‖v t σ‖ ≤ K := fun t => by rw [hv]; exact hK j₀ t _ (bdd_cT T σ s)
    have hsum : ∑ t, ‖v t σ‖ ≤ M := by
      have hal : (∑ t, ‖v t σ‖ : ℝ) = ‖wsum A (Function.update (cT T σ s) j₀
          (fun t => align (v t σ)))‖ := by
        rw [← wsum_update_linear]
        simp only [← hv, align_mul]
        rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      rw [hal]
      refine hM _ fun j t => ?_
      by_cases hj : j = j₀
      · subst hj; rw [Function.update_self]; exact norm_align_le _
      · rw [Function.update_of_ne hj]; exact bdd_cT T σ s j t
    calc ∑ t, ‖v t σ‖ ^ 2 ≤ ∑ t, K * ‖v t σ‖ := Finset.sum_le_sum fun t _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hmax t) (norm_nonneg _)
      _ = K * ∑ t, ‖v t σ‖ := by rw [Finset.mul_sum]
      _ ≤ K * M := mul_le_mul_of_nonneg_left hsum hK0
  calc ∑ σ, ∑ t, ‖v t σ‖ ^ 2 ≤ ∑ _σ : Fin k → ι → Bool, K * M := Finset.sum_le_sum fun σ _ => hper σ
    _ = Fintype.card (Fin k → ι → Bool) * (K * M) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Mean, second moment, and the existence of a good disjoint split -/

theorem sum_sgn (j₀ : Fin k) (t₀ : ι) (s : Bool) :
    ∑ σ : Fin k → ι → Bool, sgn σ s j₀ t₀ = 0 :=
  sum_eq_zero_of_flip_odd j₀ t₀ _ fun σ => sgn_flipAt_self j₀ t₀ σ s

/-- **Mean of the split sum:** `E_σ S_s(σ) = 2^{-k} L`. -/
theorem split_mean (A : (Fin k → ι) → ℂ) (s : Bool) :
    ∑ σ : Fin k → ι → Bool, wsum A (sel σ s)
      = Fintype.card (Fin k → ι → Bool) * ((2 ^ k)⁻¹ * wsum A 1) := by
  have hT : ∀ T ∈ ((univ : Finset (Fin k)).powerset).erase ∅,
      ∑ σ : Fin k → ι → Bool, wsum A (cT T σ s) = 0 := by
    intro T hT
    obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hT)
    have : ∀ σ : Fin k → ι → Bool, wsum A (cT T σ s)
        = ∑ t, sgn σ s j₀ t * wsum A (Function.update (cT T σ s) j₀ (dlt t)) := by
      intro σ
      have hw : cT T σ s j₀ = sgn σ s j₀ := by funext t; simp [cT, hj₀]
      rw [wsum_update_linear, ← hw, Function.update_eq_self]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    refine sum_eq_zero_of_flip_odd j₀ t _ fun σ => ?_
    rw [sgn_flipAt_self, cT_flip_update]; ring
  have h := fun σ => wsum_sel_sub A σ s
  have hsum : ∑ σ : Fin k → ι → Bool, (wsum A (sel σ s) - (2 ^ k)⁻¹ * wsum A 1) = 0 := by
    simp_rw [h]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_eq_zero hT, mul_zero]
  rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  exact hsum

/-- **Second moment of the split sum:** `E_σ |S_s(σ) - 2^{-k} L|² ≤ (1 - 2^{-k})² K M`. -/
theorem split_second_moment (A : (Fin k → ι) → ℂ) {K M : ℝ} (hK0 : 0 ≤ K)
    (hM : ∀ c, Bdd c → ‖wsum A c‖ ≤ M)
    (hK : ∀ j₀ t₀ c, Bdd c → ‖wsum A (Function.update c j₀ (dlt t₀))‖ ≤ K) (s : Bool) :
    ∑ σ : Fin k → ι → Bool, ‖wsum A (sel σ s) - (2 ^ k)⁻¹ * wsum A 1‖ ^ 2
      ≤ Fintype.card (Fin k → ι → Bool) * ((1 - (2 ^ k)⁻¹) ^ 2 * (K * M)) := by
  set P := ((univ : Finset (Fin k)).powerset).erase ∅ with hP
  have hcardP : (P.card : ℝ) = 2 ^ k - 1 := by
    rw [hP, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
      Finset.card_univ, Fintype.card_fin]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    push_cast [Nat.cast_sub this]
    ring
  have hpt : ∀ σ : Fin k → ι → Bool, ‖wsum A (sel σ s) - (2 ^ k)⁻¹ * wsum A 1‖ ^ 2
      ≤ ((2 ^ k)⁻¹) ^ 2 * (P.card * ∑ T ∈ P, ‖wsum A (cT T σ s)‖ ^ 2) := by
    intro σ
    rw [wsum_sel_sub, norm_mul, mul_pow]
    have h2 : ‖((2 : ℂ) ^ k)⁻¹‖ = (2 ^ k)⁻¹ := by simp
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ T ∈ P, wsum A (cT T σ s)‖ ^ 2 ≤ (∑ T ∈ P, ‖wsum A (cT T σ s)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ P.card * ∑ T ∈ P, ‖wsum A (cT T σ s)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 bdd_one)
  calc ∑ σ : Fin k → ι → Bool, ‖wsum A (sel σ s) - (2 ^ k)⁻¹ * wsum A 1‖ ^ 2
      ≤ ∑ σ : Fin k → ι → Bool, ((2 ^ k)⁻¹) ^ 2 * (P.card * ∑ T ∈ P, ‖wsum A (cT T σ s)‖ ^ 2) :=
        Finset.sum_le_sum fun σ _ => hpt σ
    _ = ((2 ^ k)⁻¹) ^ 2 * (P.card * ∑ T ∈ P, ∑ σ : Fin k → ι → Bool,
          ‖wsum A (cT T σ s)‖ ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((2 ^ k)⁻¹) ^ 2 * (P.card * ∑ _T ∈ P,
          (Fintype.card (Fin k → ι → Bool) * (K * M))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun T hT => ?_) (Nat.cast_nonneg _)) (by positivity)
        exact sum_norm_sq_cT_le A hK0 hM hK T
          (Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hT)) s
    _ = Fintype.card (Fin k → ι → Bool) * ((1 - (2 ^ k)⁻¹) ^ 2 * (K * M)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardP]
        have : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp

/-- **Headline (3b): existence of a good disjoint split.** If `|L| ≥ M/2` and
`M > 2^{2k+5} K`, some left/right split of every group has both split sums of size at least
`2^{-k-2} M`. -/
theorem split_exists (A : (Fin k → ι) → ℂ) {K M : ℝ} (hK0 : 0 ≤ K)
    (hM : ∀ c, Bdd c → ‖wsum A c‖ ≤ M)
    (hK : ∀ j₀ t₀ c, Bdd c → ‖wsum A (Function.update c j₀ (dlt t₀))‖ ≤ K)
    (hL : M / 2 ≤ ‖wsum A 1‖) (hbig : 2 ^ (2 * k + 5) * K < M) :
    ∃ σ : Fin k → ι → Bool, (2 ^ (k + 2))⁻¹ * M ≤ ‖wsum A (sel σ true)‖ ∧
      (2 ^ (k + 2))⁻¹ * M ≤ ‖wsum A (sel σ false)‖ := by
  by_contra hcon
  push Not at hcon
  set c : ℝ := (2 ^ (k + 2))⁻¹ with hc
  have hMpos : 0 < M := lt_of_le_of_lt (by positivity) hbig
  have hc0 : 0 < c := by positivity
  set Ω := Fintype.card (Fin k → ι → Bool)
  have hΩ : (0 : ℝ) < Ω := by
    have : 0 < Ω := Fintype.card_pos
    exact_mod_cast this
  have hdev : ∀ s : Bool, ∀ σ : Fin k → ι → Bool, ‖wsum A (sel σ s)‖ < c * M →
      c * M ≤ ‖wsum A (sel σ s) - (2 ^ k)⁻¹ * wsum A 1‖ := by
    intro s σ hlt
    have h1 : ‖(2 ^ k : ℂ)⁻¹ * wsum A 1‖ = (2 ^ k)⁻¹ * ‖wsum A 1‖ := by simp
    have h2 : ‖(2 ^ k : ℂ)⁻¹ * wsum A 1‖ ≤ ‖wsum A (sel σ s) - (2 ^ k)⁻¹ * wsum A 1‖
        + ‖wsum A (sel σ s)‖ := by
      have := norm_sub_le (wsum A (sel σ s)) (wsum A (sel σ s) - (2 ^ k)⁻¹ * wsum A 1)
      simp only [sub_sub_cancel] at this
      linarith [norm_sub_rev (wsum A (sel σ s)) ((2 ^ k)⁻¹ * wsum A 1)]
    have h3 : 2 * c * M ≤ (2 ^ k)⁻¹ * ‖wsum A 1‖ := by
      have : 2 * c = (2 ^ k)⁻¹ * 2⁻¹ := by rw [hc, pow_add]; field_simp
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hpt : ∀ σ : Fin k → ι → Bool, (c * M) ^ 2 ≤
      ‖wsum A (sel σ true) - (2 ^ k)⁻¹ * wsum A 1‖ ^ 2 +
      ‖wsum A (sel σ false) - (2 ^ k)⁻¹ * wsum A 1‖ ^ 2 := by
    intro σ
    rcases lt_or_ge ‖wsum A (sel σ true)‖ (c * M) with h | h
    · have := pow_le_pow_left₀ (by positivity) (hdev true σ h) 2
      nlinarith [sq_nonneg ‖wsum A (sel σ false) - (2 ^ k)⁻¹ * wsum A 1‖]
    · have := pow_le_pow_left₀ (by positivity) (hdev false σ (hcon σ h)) 2
      nlinarith [sq_nonneg ‖wsum A (sel σ true) - (2 ^ k)⁻¹ * wsum A 1‖]
  have hsum := Finset.sum_le_sum fun σ (_ : σ ∈ (univ : Finset (Fin k → ι → Bool))) => hpt σ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at hsum
  have hT := split_second_moment A hK0 hM hK true
  have hF := split_second_moment A hK0 hM hK false
  have hq : (1 - ((2 : ℝ) ^ k)⁻¹) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 1 - ((2 : ℝ) ^ k)⁻¹ := by
      rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h1 : 1 - ((2 : ℝ) ^ k)⁻¹ ≤ 1 := by
      rw [sub_le_self_iff]; positivity
    nlinarith
  have hKM : 0 ≤ K * M := mul_nonneg hK0 hMpos.le
  have hineq : (c * M) ^ 2 ≤ 2 * (K * M) := by
    have : Ω * (c * M) ^ 2 ≤ Ω * (2 * (K * M)) := by
      have e1 : (Ω : ℝ) * ((1 - (2 ^ k)⁻¹) ^ 2 * (K * M)) ≤ Ω * (K * M) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hΩ.le
      linarith
    exact le_of_mul_le_mul_left this hΩ
  have hfinal : M ≤ 2 ^ (2 * k + 5) * K := by
    have e : (c * M) ^ 2 = c ^ 2 * M * M := by ring
    rw [e] at hineq
    have h' : c ^ 2 * M ≤ 2 * K := by
      have := le_of_mul_le_mul_right (by linarith : c ^ 2 * M * M ≤ 2 * K * M) hMpos
      exact this
    have hc2 : c ^ 2 * 2 ^ (2 * k + 4) = 1 := by
      rw [hc, inv_pow, ← pow_mul, show (k + 2) * 2 = 2 * k + 4 by ring]
      exact inv_mul_cancel₀ (by positivity)
    calc M = c ^ 2 * 2 ^ (2 * k + 4) * M := by rw [hc2, one_mul]
      _ = 2 ^ (2 * k + 4) * (c ^ 2 * M) := by ring
      _ ≤ 2 ^ (2 * k + 4) * (2 * K) := mul_le_mul_of_nonneg_left h' (by positivity)
      _ = 2 ^ (2 * k + 5) * K := by ring
  linarith

end Split

/-! ## §9 The field-scalar derivative identity -/

section Derivative

variable {p n : ℕ} [NeZero p]

/-- Uniform average over `(ZMod p)^n`. -/
noncomputable def avg (f : (Fin n → ZMod p) → ℂ) : ℂ := ((p : ℂ) ^ n)⁻¹ * ∑ z, f z

/-- Normalized Fourier transform `F̂(α) = E_z F(z) e_p(-α·z)`. -/
noncomputable def Fhat (F : (Fin n → ZMod p) → ℂ) (α : Fin n → ZMod p) : ℂ :=
  avg (fun z => F z * ep p (-(α ⬝ᵥ z)))

/-- **Headline (3c): the field-scalar derivative identity.**
`F̂(α) conj F̂(β) = E_h [e_p(-α·h) (F(·+h) conj F(·))^(α - β)]`. -/
theorem derivative_identity (F : (Fin n → ZMod p) → ℂ) (α β : Fin n → ZMod p) :
    Fhat F α * star (Fhat F β)
      = avg (fun h => ep p (-(α ⬝ᵥ h)) * Fhat (fun z => F (z + h) * star (F z)) (α - β)) := by
  have key : ∀ w h : Fin n → ZMod p,
      ep p (-(α ⬝ᵥ h)) * (F (w + h) * star (F w) * ep p (-((α - β) ⬝ᵥ w)))
        = F (w + h) * ep p (-(α ⬝ᵥ (w + h))) * (star (F w) * ep p (β ⬝ᵥ w)) := by
    intro w h
    have : ep p (-(α ⬝ᵥ h)) * ep p (-((α - β) ⬝ᵥ w))
        = ep p (-(α ⬝ᵥ (w + h))) * ep p (β ⬝ᵥ w) := by
      rw [← ep_add, ← ep_add, dotProduct_add, sub_dotProduct]
      congr 1; ring
    linear_combination (F (w + h) * star (F w)) * this
  unfold Fhat avg
  set c : ℂ := ((p : ℂ) ^ n)⁻¹ with hc
  have hcs : star c = c := by simp [hc]
  rw [star_mul', hcs, star_sum]
  simp only [star_mul', star_ep, neg_neg]
  have hR : ∀ h, ep p (-(α ⬝ᵥ h)) * (c * ∑ w, F (w + h) * star (F w) *
      ep p (-((α - β) ⬝ᵥ w))) = c * ∑ w, F (w + h) * ep p (-(α ⬝ᵥ (w + h))) *
        (star (F w) * ep p (β ⬝ᵥ w)) := by
    intro h
    rw [mul_left_comm]
    refine congrArg (c * ·) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => key w h
  simp_rw [hR]
  rw [mul_mul_mul_comm, Finset.sum_mul_sum, ← Finset.mul_sum, ← mul_assoc]
  refine congrArg (c * c * ·) ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact (Fintype.sum_equiv (Equiv.addLeft w) _ _ fun h => rfl).symm

end Derivative

/-! ## §10 Marked integrals `A_I`, the group sums (2), base cases, and block fixing -/

section Marked

open MvPolynomial

variable {N b : ℕ}

theorem muN_nonneg (hb : 1 ≤ b) (x : Fin N → Fin b → Bool) : 0 ≤ muN x :=
  Finset.prod_nonneg fun i _ => mu_nonneg hb (x i)

/-- Weight of `x` when the blocks in `I` carry `ν_b` and all others carry `μ_b`. -/
noncomputable def wI (I : Finset (Fin N)) (x : Fin N → Fin b → Bool) : ℝ :=
  ∏ i, if i ∈ I then (nu (x i) : ℝ) else mu (x i)

/-- `A_I(F)`: the integral of `F` when the blocks in `I` carry `ν_b` in place of `μ_b`. -/
noncomputable def AI (I : Finset (Fin N)) (f : (Fin N → Fin b → Bool) → ℂ) : ℂ :=
  ∑ x, (wI I x : ℂ) * f x

theorem AI_empty (f : (Fin N → Fin b → Bool) → ℂ) : AI ∅ f = Emu f := by
  simp [AI, wI, Emu, muN]

/-- The `k`-group marked sum (2):
`L(F) = ∑_{i_1 ∈ G_1, …, i_k ∈ G_k} (∏_j c_{j,i_j}) A_{{i_1,…,i_k}}(F)`. -/
noncomputable def Lgrp {k : ℕ} (G : Fin k → Finset (Fin N)) (c : Fin k → Fin N → ℂ)
    (f : (Fin N → Fin b → Bool) → ℂ) : ℂ :=
  ∑ i ∈ Fintype.piFinset G, (∏ j, c j (i j)) * AI (univ.image i) f

theorem norm_Emu_le (hb : 1 ≤ b) (f : (Fin N → Fin b → Bool) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖Emu f‖ ≤ 1 := by
  unfold Emu
  calc ‖∑ x, (muN x : ℂ) * f x‖ ≤ ∑ x, ‖(muN x : ℂ) * f x‖ := norm_sum_le _ _
    _ ≤ ∑ x, muN x := Finset.sum_le_sum fun x _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (muN_nonneg hb x)]
        exact mul_le_of_le_one_right (muN_nonneg hb x) (hf x)
    _ = 1 := sum_muN hb

/-- **Base case `k = 0`:** with no groups, `L(F) = E F`. -/
theorem Lgrp_zero_groups (G : Fin 0 → Finset (Fin N)) (c : Fin 0 → Fin N → ℂ)
    (f : (Fin N → Fin b → Bool) → ℂ) : Lgrp G c f = Emu f := by
  unfold Lgrp
  have hpi : Fintype.piFinset G = univ := by
    ext x; simp
  rw [hpi, Fintype.sum_unique]
  simp [AI_empty]

/-- **Headline (3e), base case `k = 0`:** `|L(e_p(P))| ≤ 1` for every polynomial. -/
theorem base_case_k_zero (p : ℕ) [NeZero p] (hb : 1 ≤ b)
    (P : MvPolynomial (Fin N × Fin b) (ZMod p)) (G : Fin 0 → Finset (Fin N))
    (c : Fin 0 → Fin N → ℂ) : ‖Lgrp G c (phase p P)‖ ≤ 1 := by
  rw [Lgrp_zero_groups]
  exact norm_Emu_le hb _ fun x => (norm_ep _).le

/-- A constant observable has `A_I = 0` as soon as one block is marked. -/
theorem AI_const {e : ℕ} (I : Finset (Fin N)) (hI : I.Nonempty) (z : ℂ) :
    AI (b := e + 1) I (fun _ => z) = 0 := by
  unfold AI
  rw [← Finset.sum_mul]
  have h := Fintype.prod_sum
    (fun (i : Fin N) (v : Fin (e + 1) → Bool) => if i ∈ I then (nu v : ℝ) else mu v)
  have hsum : ∑ x : Fin N → Fin (e + 1) → Bool, (wI I x : ℂ) = 0 := by
    rw [← Complex.ofReal_sum]
    unfold wI
    rw [← h]
    obtain ⟨i₀, hi₀⟩ := hI
    rw [Finset.prod_eq_zero (mem_univ i₀) (by simp only [hi₀, ite_true]; exact sum_nu)]
    simp
  rw [hsum, zero_mul]

theorem Lgrp_const {e k : ℕ} (hk : 1 ≤ k) (G : Fin k → Finset (Fin N))
    (c : Fin k → Fin N → ℂ) (z : ℂ) : Lgrp (b := e + 1) G c (fun _ => z) = 0 := by
  unfold Lgrp
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [AI_const _ ⟨i ⟨0, hk⟩, Finset.mem_image_of_mem _ (mem_univ _)⟩, mul_zero]

/-- **Headline (3e), base case `d = 0`:** a degree-zero phase has `L = 0` for every `k ≥ 1`. -/
theorem base_case_degree_zero {e k : ℕ} (hk : 1 ≤ k) (p : ℕ) [NeZero p]
    (P : MvPolynomial (Fin N × Fin (e + 1)) (ZMod p)) (hP : P.totalDegree = 0)
    (G : Fin k → Finset (Fin N)) (c : Fin k → Fin N → ℂ) : Lgrp G c (phase p P) = 0 := by
  have hconst : phase p P = fun _ => ep p (P.coeff 0) := by
    funext x
    unfold phase
    conv_lhs => rw [totalDegree_eq_zero_iff_eq_C.1 hP]
    rw [eval_C]
  rw [hconst]
  exact Lgrp_const hk G c _

/-- **The block-fixing identity.** For `t ∉ I`,
`A_{I ∪ {t}}(F) = ∑_v ν_b(v) A_I(F(x_{t←v}))`. -/
theorem AI_insert (hb : 1 ≤ b) (I : Finset (Fin N)) (t : Fin N) (ht : t ∉ I)
    (f : (Fin N → Fin b → Bool) → ℂ) :
    AI (insert t I) f = ∑ v, (nu v : ℂ) * AI I (fun x => f (Function.update x t v)) := by
  set R : (Fin N → Fin b → Bool) → ℝ :=
    fun x => ∏ i ∈ univ.erase t, if i ∈ I then (nu (x i) : ℝ) else mu (x i) with hR
  have hRupd : ∀ x v, R (Function.update x t v) = R x := by
    intro x v
    simp only [hR]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hins : ∀ x, wI (insert t I) x = nu (x t) * R x := by
    intro x
    unfold wI
    rw [← Finset.mul_prod_erase univ _ (mem_univ t)]
    simp only [Finset.mem_insert, true_or, ite_true]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]
  have hI : ∀ x, wI I x = mu (x t) * R x := by
    intro x
    unfold wI
    rw [← Finset.mul_prod_erase univ _ (mem_univ t)]
    simp only [ht, ite_false]
    rfl
  let e : (Fin N → Fin b → Bool) × (Fin b → Bool) ≃ (Fin N → Fin b → Bool) × (Fin b → Bool) :=
    { toFun := fun q => (Function.update q.1 t q.2, q.1 t)
      invFun := fun q => (Function.update q.1 t q.2, q.1 t)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hRHS : ∑ v, (nu v : ℂ) * AI I (fun x => f (Function.update x t v))
      = ∑ q : (Fin N → Fin b → Bool) × (Fin b → Bool),
        (nu q.2 : ℂ) * (((mu (q.1 t) * R q.1 : ℝ)) : ℂ) * f (Function.update q.1 t q.2) := by
    unfold AI
    simp_rw [Finset.mul_sum, hI]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hLHS : AI (insert t I) f = ∑ q : (Fin N → Fin b → Bool) × (Fin b → Bool),
      (nu (q.1 t) : ℂ) * (((mu q.2 * R q.1 : ℝ)) : ℂ) * f q.1 := by
    unfold AI
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hm : ∑ u : Fin b → Bool, (mu u : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, sum_mu hb, Complex.ofReal_one]
    calc (wI (insert t I) x : ℂ) * f x
        = (nu (x t) : ℂ) * (R x : ℂ) * f x * ∑ u : Fin b → Bool, (mu u : ℂ) := by
          rw [hm, hins]; push_cast [cast_nu_complex]; ring
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          push_cast; ring
  rw [hRHS, hLHS]
  refine Fintype.sum_equiv e _ _ fun q => ?_
  simp only [e, Equiv.coe_fn_mk, Function.update_self, hRupd, Function.update_idem,
    Function.update_eq_self]

/-- **Fixing one index costs at most `2^b` times the reduced supremum.** -/
theorem norm_fix_index_le {α : Type*} (hb : 1 ≤ b) (S : Finset α) (a : α → ℂ)
    (J : α → Finset (Fin N)) (t : Fin N) (ht : ∀ s ∈ S, t ∉ J s)
    (f : (Fin N → Fin b → Bool) → ℂ) {K' : ℝ}
    (hK : ∀ v : Fin b → Bool,
      ‖∑ s ∈ S, a s * AI (J s) (fun x => f (Function.update x t v))‖ ≤ K') :
    ‖∑ s ∈ S, a s * AI (insert t (J s)) f‖ ≤ 2 ^ b * K' := by
  have hrw : ∑ s ∈ S, a s * AI (insert t (J s)) f
      = ∑ v : Fin b → Bool, (nu v : ℂ) *
          ∑ s ∈ S, a s * AI (J s) (fun x => f (Function.update x t v)) := by
    rw [Finset.sum_congr rfl fun s hs => by rw [AI_insert hb (J s) t (ht s hs)]]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hrw]
  calc ‖∑ v : Fin b → Bool, (nu v : ℂ) *
        ∑ s ∈ S, a s * AI (J s) (fun x => f (Function.update x t v))‖
      ≤ ∑ v : Fin b → Bool, ‖(nu v : ℂ) *
        ∑ s ∈ S, a s * AI (J s) (fun x => f (Function.update x t v))‖ := norm_sum_le _ _
    _ ≤ ∑ _v : Fin b → Bool, K' := Finset.sum_le_sum fun v _ => by
        rw [norm_mul]
        have : ‖(nu v : ℂ)‖ = 1 := by
          rcases nu_sq_eq_or (R := ℂ) v with h | h <;> rw [h] <;> simp
        rw [this, one_mul]; exact hK v
    _ = 2 ^ b * K' := by simp

/-- Substitutions of total degree at most one never raise the total degree. -/
theorem totalDegree_aeval_le {R σ τ : Type*} [CommRing R] (g : σ → MvPolynomial τ R)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval g P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hg i)

/-- Freeze block `t` at the Boolean value `v`. -/
noncomputable def freezeBlock (p : ℕ) (t : Fin N) (v : Fin b → Bool)
    (P : MvPolynomial (Fin N × Fin b) (ZMod p)) : MvPolynomial (Fin N × Fin b) (ZMod p) :=
  aeval (fun ia => if ia.1 = t then C (if v ia.2 then 1 else 0) else X ia) P

/-- Freezing one block keeps the polynomial class (total degree `≤ d`). -/
theorem freezeBlock_totalDegree (p : ℕ) (t : Fin N) (v : Fin b → Bool)
    (P : MvPolynomial (Fin N × Fin b) (ZMod p)) :
    (freezeBlock p t v P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_aeval_le _ (fun ia => ?_) P
  rcases eq_or_ne ia.1 t with h | h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), totalDegree_C]
    exact zero_le_one
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact totalDegree_X_le_one (R := ZMod p) ia

/-- Freezing commutes with the phase: `e_p(P(x_{t←v})) = e_p((P|_{t=v})(x))`. -/
theorem phase_update (p : ℕ) (t : Fin N) (v : Fin b → Bool)
    (P : MvPolynomial (Fin N × Fin b) (ZMod p)) (x : Fin N → Fin b → Bool) :
    phase p P (Function.update x t v) = phase p (freezeBlock p t v P) x := by
  unfold phase freezeBlock
  congr 1
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q ia hq =>
    simp only [map_mul, hq, aeval_X, eval_X]
    congr 1
    rcases eq_or_ne ia.1 t with h | h
    · simp [h, bits]
    · simp [h, bits]

end Marked

/-! ## §11 The field-scalar box product, character orthogonality, and the explicit recursion -/

section FieldScalar

variable {p n : ℕ} [NeZero p]

theorem card_vec : Fintype.card (Fin n → ZMod p) = p ^ n := by simp [ZMod.card]

theorem avg_sum {α : Type*} (s : Finset α) (f : α → (Fin n → ZMod p) → ℂ) :
    avg (fun z => ∑ a ∈ s, f a z) = ∑ a ∈ s, avg (f a) := by
  unfold avg; rw [Finset.sum_comm, Finset.mul_sum]

theorem avg_const_mul (a : ℂ) (f : (Fin n → ZMod p) → ℂ) :
    avg (fun z => a * f z) = a * avg f := by
  unfold avg; rw [← Finset.mul_sum]; ring

/-- An average of values of modulus at most `B` has modulus at most `B`. -/
theorem norm_avg_le (f : (Fin n → ZMod p) → ℂ) {B : ℝ} (hf : ∀ z, ‖f z‖ ≤ B) :
    ‖avg f‖ ≤ B := by
  unfold avg
  have hp : (0 : ℝ) < (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    positivity
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((p : ℝ) ^ n)⁻¹ * ‖∑ z, f z‖ ≤ ((p : ℝ) ^ n)⁻¹ * ∑ _z : Fin n → ZMod p, B :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => hf z))
          (inv_nonneg.2 hp.le)
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul]; push_cast
        field_simp

/-- **The disjoint-box product formula.** For any two finite boxes of frequencies,
`S_L conj(S_R) = E_h ∑∑ (a_i e_p(-α_i·h)) conj(b_{i'}) (Δ_h F)^(α_i - β_{i'})`. -/
theorem box_product_formula {ιL ιR : Type*} (SL : Finset ιL) (SR : Finset ιR)
    (a : ιL → ℂ) (b : ιR → ℂ) (α : ιL → Fin n → ZMod p) (β : ιR → Fin n → ZMod p)
    (F : (Fin n → ZMod p) → ℂ) :
    (∑ i ∈ SL, a i * Fhat F (α i)) * star (∑ i' ∈ SR, b i' * Fhat F (β i'))
      = avg (fun h => ∑ i ∈ SL, ∑ i' ∈ SR, (a i * ep p (-(α i ⬝ᵥ h))) * star (b i') *
          Fhat (fun z => F (z + h) * star (F z)) (α i - β i')) := by
  rw [avg_sum]
  rw [star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [avg_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  have h1 := derivative_identity F (α i) (β i')
  have h2 : avg (fun h => a i * ep p (-(α i ⬝ᵥ h)) * star (b i') *
      Fhat (fun z => F (z + h) * star (F z)) (α i - β i'))
      = a i * star (b i') * avg (fun h => ep p (-(α i ⬝ᵥ h)) *
          Fhat (fun z => F (z + h) * star (F z)) (α i - β i')) := by
    rw [← avg_const_mul]; congr 1; funext h; ring
  rw [h2, ← h1, star_mul']
  ring

/-- **Box-product bound.** If every shifted contraction is at most `B`, then
`|S_L| |S_R| ≤ B`. -/
theorem norm_box_product_le {ιL ιR : Type*} (SL : Finset ιL) (SR : Finset ιR)
    (a : ιL → ℂ) (b : ιR → ℂ) (α : ιL → Fin n → ZMod p) (β : ιR → Fin n → ZMod p)
    (F : (Fin n → ZMod p) → ℂ) {B : ℝ}
    (hB : ∀ h, ‖∑ i ∈ SL, ∑ i' ∈ SR, (a i * ep p (-(α i ⬝ᵥ h))) * star (b i') *
          Fhat (fun z => F (z + h) * star (F z)) (α i - β i')‖ ≤ B) :
    ‖∑ i ∈ SL, a i * Fhat F (α i)‖ * ‖∑ i' ∈ SR, b i' * Fhat F (β i')‖ ≤ B := by
  rw [← norm_star (∑ i' ∈ SR, b i' * Fhat F (β i')), ← norm_mul, box_product_formula]
  exact norm_avg_le _ hB

theorem ep_sum {α : Type*} (s : Finset α) (f : α → ZMod p) :
    ep p (∑ a ∈ s, f a) = ∏ a ∈ s, ep p (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ep_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ep_add, ih]

/-- **The shifted weights still factor.** For a group frequency
`α(i) = ∑_j h_j e_{i_j}`, `e_p(-α(i)·z) = ∏_j e_p(-h_j z_{i_j})`. -/
theorem weights_factor {k : ℕ} (hg : Fin k → ZMod p) (i : Fin k → Fin n)
    (z : Fin n → ZMod p) :
    ep p (-((∑ j, Pi.single (i j) (hg j)) ⬝ᵥ z)) = ∏ j, ep p (-(hg j * z (i j))) := by
  rw [sum_dotProduct, ← Finset.sum_neg_distrib, ep_sum]
  simp only [single_dotProduct]

theorem ep_eq_one_iff (z : ZMod p) : ep p z = 1 ↔ z = 0 := by
  constructor
  · intro h
    have h0 : ep p z = ep p 0 := by rw [h, ep_zero]
    rw [ep_eq_toCircle, ep_eq_toCircle] at h0
    exact ZMod.injective_toCircle (Subtype.ext h0)
  · rintro rfl; exact ep_zero

/-- **Character orthogonality:** `E_z e_p(-α·z) = 0` for `α ≠ 0`. -/
theorem sum_ep_dot_eq_zero (α : Fin n → ZMod p) (hα : α ≠ 0) :
    ∑ z : Fin n → ZMod p, ep p (-(α ⬝ᵥ z)) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
    by_contra h; push Not at h; exact hα (funext h)
  set S := ∑ z : Fin n → ZMod p, ep p (-(α ⬝ᵥ z))
  have hshift : ep p (-(α j)) * S = S := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft (Pi.single j 1)) _ _ fun z => ?_
    simp only [Equiv.coe_addLeft, dotProduct_add, dotProduct_single, mul_one, neg_add, ep_add]
  have hne : ep p (-(α j)) ≠ 1 := by
    rw [Ne, ep_eq_one_iff, neg_eq_zero]; exact hj
  have : (1 - ep p (-(α j))) * S = 0 := by linear_combination -hshift
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact h

/-- The Fourier transform of a constant vanishes at every nonzero frequency. -/
theorem Fhat_const (w : ℂ) (α : Fin n → ZMod p) (hα : α ≠ 0) :
    Fhat (fun _ => w) α = 0 := by
  unfold Fhat avg
  rw [← Finset.mul_sum, sum_ep_dot_eq_zero α hα, mul_zero, mul_zero]

/-- The field-scalar `k`-group Fourier sum: frequencies `∑_j h_j e_{i_j}`, `h_j ≠ 0` fixed per
group, product weights `c_{j,i_j}`. -/
noncomputable def LF {k : ℕ} (F : (Fin n → ZMod p) → ℂ) (G : Fin k → Finset (Fin n))
    (hg : Fin k → ZMod p) (c : Fin k → Fin n → ℂ) : ℂ :=
  ∑ i ∈ Fintype.piFinset G, (∏ j, c j (i j)) * Fhat F (∑ j, Pi.single (i j) (hg j))

theorem norm_Fhat_le (F : (Fin n → ZMod p) → ℂ) (hF : ∀ z, ‖F z‖ ≤ 1)
    (α : Fin n → ZMod p) : ‖Fhat F α‖ ≤ 1 :=
  norm_avg_le _ fun z => by rw [norm_mul, norm_ep, mul_one]; exact hF z

/-- **Field-scalar base case `k = 0`:** `|L| = |F̂(0)| ≤ 1`. -/
theorem LF_zero_groups (F : (Fin n → ZMod p) → ℂ) (hF : ∀ z, ‖F z‖ ≤ 1)
    (G : Fin 0 → Finset (Fin n)) (hg : Fin 0 → ZMod p) (c : Fin 0 → Fin n → ℂ) :
    ‖LF F G hg c‖ ≤ 1 := by
  unfold LF
  have hpi : Fintype.piFinset G = univ := by ext x; simp
  rw [hpi, Fintype.sum_unique]
  simpa using norm_Fhat_le F hF _

/-- **Field-scalar base case `r = 0`:** for a constant phase, pairwise disjoint groups and
nonzero group scalars, `L = 0` for every `k ≥ 1`. -/
theorem LF_const {k : ℕ} (hk : 1 ≤ k) (w : ℂ) (G : Fin k → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (G j) (G j')) (hg : Fin k → ZMod p)
    (hg0 : ∀ j, hg j ≠ 0) (c : Fin k → Fin n → ℂ) : LF (fun _ => w) G hg c = 0 := by
  unfold LF
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Fintype.mem_piFinset] at hi
  have hne : (∑ j, Pi.single (i j) (hg j) : Fin n → ZMod p) ≠ 0 := by
    intro h
    have h0 := congrFun h (i ⟨0, hk⟩)
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨0, hk⟩ : Fin k)] at h0
    · simp only [Pi.single_eq_same, Pi.zero_apply] at h0
      exact hg0 _ h0
    · intro j _ hj
      have hij : i j ≠ i ⟨0, hk⟩ := by
        intro heq
        exact Finset.disjoint_left.1 (hdisj j _ hj) (hi j) (heq ▸ hi ⟨0, hk⟩)
      exact Pi.single_eq_of_ne' hij _
    · simp
  rw [Fhat_const w _ hne, mul_zero]

end FieldScalar

/-! ## §12 Closing the step: explicit recursions `CF`, `C_bound`, and the inductive step -/

section Closing

/-- **The explicit field-scalar recursion** (Loop 1, induction on `r`, then on `k`):
`CF r 0 = CF 0 (k+1) = 1` and
`CF (r+1) (k+1) = max (2^{2(k+1)+5} CF (r+1) k) (⌊√(4^{k+3} CF r (2k+2))⌋ + 1)`. -/
def CF : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 1
  | r + 1, k + 1 =>
      max (2 ^ (2 * (k + 1) + 5) * CF (r + 1) k) (Nat.sqrt (4 ^ (k + 3) * CF r (2 * (k + 1))) + 1)
termination_by r k => (r, k)

theorem CF_zero_right (r : ℕ) : CF r 0 = 1 := by
  cases r <;> simp [CF]

theorem CF_zero_left (k : ℕ) : CF 0 (k + 1) = 1 := by simp [CF]

theorem CF_succ (r k : ℕ) : CF (r + 1) (k + 1) =
    max (2 ^ (2 * (k + 1) + 5) * CF (r + 1) k)
      (Nat.sqrt (4 ^ (k + 3) * CF r (2 * (k + 1))) + 1) := by
  rw [CF]

/-- **The explicit all-prime constant** `C_bound p d k`: the Loop-1 transfer recipe
(`|U_b|` per marked block, `2` per nonzero frequency, `p - 1` frequencies) applied to the field
recursion at the interpolated degree `r = d(p-1)`. -/
def C_bound (p d k : ℕ) : ℝ := (2 * (p - 1) * (2 ^ (d + 1) - 1) : ℕ) ^ k * (CF (d * (p - 1)) k : ℝ)

theorem C_bound_zero_groups (p d : ℕ) : C_bound p d 0 = 1 := by
  simp [C_bound, CF_zero_right]

/-- The constant `C_bound p d k` is nonnegative. -/
theorem C_bound_nonneg (p d k : ℕ) : 0 ≤ C_bound p d k := by
  unfold C_bound; positivity

theorem lt_sqrt_succ {M : ℝ} {X : ℕ} (h : M ^ 2 ≤ X) :
    M < (Nat.sqrt X + 1 : ℕ) := by
  have h1 : (X : ℝ) < ((Nat.sqrt X + 1 : ℕ) : ℝ) ^ 2 := by
    have := Nat.lt_succ_sqrt X
    have h2 : X < (Nat.sqrt X + 1) ^ 2 := by rw [sq]; exact this
    exact_mod_cast h2
  have h3 : M ^ 2 < ((Nat.sqrt X + 1 : ℕ) : ℝ) ^ 2 := lt_of_le_of_lt h h1
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h3

/-- **The exact field-scalar inductive step.** Let `A` be a `(k+1)`-group array whose
unit-weighted sums are at most `M`, whose fixed-index sums are at most `K ≤ CF (r+1) k`, with
`|L| ≥ M/2`, and whose disjoint-box products are bounded by the `(r, 2k+2)` constant (the content of
`box_product_formula` plus the degree drop). Then `M ≤ CF (r+1) (k+1)`. -/
theorem field_scalar_step {r k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin (k + 1) → ι) → ℂ) {K M : ℝ} (hK0 : 0 ≤ K)
    (hM : ∀ c, Bdd c → ‖wsum A c‖ ≤ M)
    (hK : ∀ j₀ t₀ c, Bdd c → ‖wsum A (Function.update c j₀ (dlt t₀))‖ ≤ K)
    (hKle : K ≤ CF (r + 1) k) (hL : M / 2 ≤ ‖wsum A 1‖)
    (hbox : ∀ σ, ‖wsum A (sel σ true)‖ * ‖wsum A (sel σ false)‖ ≤ CF r (2 * (k + 1))) :
    M ≤ CF (r + 1) (k + 1) := by
  rw [CF_succ]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 bdd_one)
  by_cases hbig : 2 ^ (2 * (k + 1) + 5) * K < M
  · obtain ⟨σ, hσ1, hσ2⟩ := split_exists A hK0 hM hK hL hbig
    have hc : (0 : ℝ) ≤ (2 ^ (k + 1 + 2))⁻¹ * M := by positivity
    have hprod : ((2 ^ (k + 1 + 2))⁻¹ * M) ^ 2 ≤ CF r (2 * (k + 1)) := by
      calc ((2 ^ (k + 1 + 2))⁻¹ * M) ^ 2
          = ((2 ^ (k + 1 + 2))⁻¹ * M) * ((2 ^ (k + 1 + 2))⁻¹ * M) := sq _
        _ ≤ ‖wsum A (sel σ true)‖ * ‖wsum A (sel σ false)‖ :=
            mul_le_mul hσ1 hσ2 hc (norm_nonneg _)
        _ ≤ _ := hbox σ
    have hX : M ^ 2 ≤ ((4 ^ (k + 3) * CF r (2 * (k + 1)) : ℕ) : ℝ) := by
      have e : ((2 : ℝ) ^ (k + 1 + 2))⁻¹ ^ 2 * (4 : ℝ) ^ (k + 3) = 1 := by
        rw [inv_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
          show (k + 1 + 2) * 2 = 2 * (k + 3) by ring]
        exact inv_mul_cancel₀ (by positivity)
      push_cast
      calc M ^ 2 = ((2 : ℝ) ^ (k + 1 + 2))⁻¹ ^ 2 * (4 : ℝ) ^ (k + 3) * M ^ 2 := by
            rw [e, one_mul]
        _ = 4 ^ (k + 3) * (((2 : ℝ) ^ (k + 1 + 2))⁻¹ * M) ^ 2 := by ring
        _ ≤ 4 ^ (k + 3) * CF r (2 * (k + 1)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
    have := lt_sqrt_succ hX
    push_cast at this ⊢
    exact le_trans this.le (le_max_right _ _)
  · push Not at hbig
    push_cast
    refine le_trans hbig (le_trans ?_ (le_max_left _ _))
    exact mul_le_mul_of_nonneg_left hKle (by positivity)

/-- **The exact Boolean (Loop 2) inductive step** with general box constants: if every
disjoint-box product is at most `a + B M^{3/2}`, then
`M ≤ max (2^{2k+5} K) (max 1 (((a + B) 4^{k+2})²))`. -/
theorem loop2_step {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin k → ι) → ℂ) {K M a B : ℝ} (hK0 : 0 ≤ K) (ha : 0 ≤ a)
    (hM : ∀ c, Bdd c → ‖wsum A c‖ ≤ M)
    (hK : ∀ j₀ t₀ c, Bdd c → ‖wsum A (Function.update c j₀ (dlt t₀))‖ ≤ K)
    (hL : M / 2 ≤ ‖wsum A 1‖)
    (hbox : ∀ σ, ‖wsum A (sel σ true)‖ * ‖wsum A (sel σ false)‖ ≤ a + B * (M * Real.sqrt M)) :
    M ≤ max (2 ^ (2 * k + 5) * K) (max 1 (((a + B) * 4 ^ (k + 2)) ^ 2)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 bdd_one)
  by_cases hbig : 2 ^ (2 * k + 5) * K < M
  · obtain ⟨σ, hσ1, hσ2⟩ := split_exists A hK0 hM hK hL hbig
    have hc : (0 : ℝ) ≤ (2 ^ (k + 2))⁻¹ * M := by positivity
    have hcl : ((4 : ℝ) ^ (k + 2))⁻¹ * M ^ 2 ≤ a + B * (M * Real.sqrt M) := by
      calc ((4 : ℝ) ^ (k + 2))⁻¹ * M ^ 2 = ((2 ^ (k + 2))⁻¹ * M) * ((2 ^ (k + 2))⁻¹ * M) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (k + 2) = (k + 2) * 2 by ring,
              pow_mul]
            ring
        _ ≤ ‖wsum A (sel σ true)‖ * ‖wsum A (sel σ false)‖ :=
            mul_le_mul hσ1 hσ2 hc (norm_nonneg _)
        _ ≤ _ := hbox σ
    have := closure_bound (by positivity) ha hM0 hcl
    rw [div_inv_eq_mul] at this
    exact le_trans this (le_max_right _ _)
  · push Not at hbig
    exact le_trans hbig (le_max_left _ _)

end Closing

/-! ## §13 The field derivative lowers the degree, and the growth of `CF` -/

section ShiftDrop

open MvPolynomial

variable {R : Type*} [CommRing R] {σ : Type*}

/-- `deg((X_a + c)^e - X_a^e) ≤ e - 1`. -/
theorem totalDegree_shift_pow_sub (a : σ) (c : R) (e : ℕ) :
    ((X a + C c : MvPolynomial σ R) ^ e - X a ^ e).totalDegree ≤ e - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hXC : (X a + C c : MvPolynomial σ R).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (totalDegree_X_le_one a) (by simp))
    have hXe : (X a ^ e : MvPolynomial σ R).totalDegree ≤ e :=
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left e (totalDegree_X_le_one (R := R) a))
    have hsplit : (X a + C c : MvPolynomial σ R) ^ (e + 1) - X a ^ (e + 1)
        = ((X a + C c) ^ e - X a ^ e) * (X a + C c) + X a ^ e * C c := by ring
    rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rcases Nat.eq_zero_or_pos e with he | he
      · subst he; simp
      · exact (totalDegree_mul _ _).trans (by omega)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)

/-- Finite-product form of the shift drop. -/
theorem totalDegree_shift_prod_sub [DecidableEq σ] (c : σ → R) (e : σ → ℕ) (s : Finset σ) :
    (∏ i ∈ s, (X i + C (c i) : MvPolynomial σ R) ^ e i - ∏ i ∈ s, X i ^ e i).totalDegree
      ≤ (∑ i ∈ s, e i) - 1 := by
  have hdegX : ∀ i k, ((X i : MvPolynomial σ R) ^ k).totalDegree ≤ k := fun i k =>
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left k (totalDegree_X_le_one (R := R) i))
  have hdegXC : ∀ i k, ((X i + C (c i) : MvPolynomial σ R) ^ k).totalDegree ≤ k := fun i k =>
    (totalDegree_pow _ _).trans (by
      simpa using Nat.mul_le_mul_left k ((totalDegree_add _ _).trans
        (max_le (totalDegree_X_le_one (R := R) i) (by simp))))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    set U := (X a + C (c a) : MvPolynomial σ R) ^ e a
    set V := ∏ i ∈ s, (X i + C (c i) : MvPolynomial σ R) ^ e i
    set W := ∏ i ∈ s, (X i : MvPolynomial σ R) ^ e i
    have hV : V.totalDegree ≤ ∑ i ∈ s, e i :=
      (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => hdegXC i (e i))
    rcases Nat.eq_zero_or_pos (e a) with hea | hea
    · have hU : U = 1 := by simp [U, hea]
      rw [hU, hea, pow_zero, one_mul, one_mul, zero_add]
      exact ih
    · rcases Nat.eq_zero_or_pos (∑ i ∈ s, e i) with hes | hes
      · have he0 : ∀ i ∈ s, e i = 0 := (Finset.sum_eq_zero_iff).1 hes
        have hVW : V = 1 ∧ W = 1 := ⟨Finset.prod_eq_one fun i hi => by simp [he0 i hi],
          Finset.prod_eq_one fun i hi => by simp [he0 i hi]⟩
        rw [hVW.1, hVW.2, mul_one, mul_one, hes, add_zero]
        exact totalDegree_shift_pow_sub a (c a) (e a)
      · have hsplit : U * V - X a ^ e a * W = (U - X a ^ e a) * V + X a ^ e a * (V - W) := by
          ring
        rw [hsplit]
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (totalDegree_mul _ _).trans ?_
          have h1 : (U - X a ^ e a).totalDegree ≤ e a - 1 :=
            totalDegree_shift_pow_sub (R := R) a (c a) (e a)
          omega
        · refine (totalDegree_mul _ _).trans ?_
          have := hdegX a (e a)
          omega

/-- **Field derivative degree drop.** For every commutative ring, `P(z + h) - P(z)` has total
degree at most `deg P - 1`. -/
theorem shift_degree_drop [DecidableEq σ] (P : MvPolynomial σ R) (h : σ → R) (d : ℕ)
    (hP : P.totalDegree ≤ d) :
    (aeval (fun i => X i + C (h i)) P - P).totalDegree ≤ d - 1 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial, monomial_eq, algebraMap_eq, Finsupp.prod, Finsupp.prod, ← mul_sub]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_shift_prod_sub h m m.support).trans ?_
  have := (le_totalDegree hm).trans hP
  have hsum : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  omega

theorem eval_shift {p n : ℕ} (P : MvPolynomial (Fin n) (ZMod p)) (h z : Fin n → ZMod p) :
    eval z (aeval (fun i => X i + C (h i)) P) = eval (z + h) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q i hq => simp only [map_mul, hq, aeval_X, eval_X, map_add, eval_C, Pi.add_apply]

/-- **The derivative of a phase is a phase of lower degree:**
`e_p(P(z+h)) conj e_p(P(z)) = e_p((P(·+h) - P)(z))`. -/
theorem deriv_phase {p n : ℕ} [NeZero p] (P : MvPolynomial (Fin n) (ZMod p))
    (h z : Fin n → ZMod p) :
    ep p (eval (z + h) P) * star (ep p (eval z P))
      = ep p (eval z (aeval (fun i => X i + C (h i)) P - P)) := by
  rw [star_ep, ← ep_add, map_sub, eval_shift, sub_eq_add_neg]

end ShiftDrop

section Growth

/-- **Explicit doubly-exponential growth of the field recursion:**
`CF r k ≤ 2^{2^r (k+3)²}`. -/
theorem CF_le (r k : ℕ) : CF r k ≤ 2 ^ (2 ^ r * (k + 3) ^ 2) := by
  induction r, k using CF.induct with
  | case1 r => rw [CF_zero_right]; exact Nat.one_le_two_pow
  | case2 k => rw [CF_zero_left]; exact Nat.one_le_two_pow
  | case3 r k ih1 ih2 =>
    show CF (r + 1) (k + 1) ≤ 2 ^ (2 ^ (r + 1) * (k + 1 + 3) ^ 2)
    rw [CF_succ]
    have hX : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hXk : k ≤ 2 ^ r * k := Nat.le_mul_of_pos_left k (by positivity)
    refine max_le ?_ ?_
    · calc 2 ^ (2 * (k + 1) + 5) * CF (r + 1) k
          ≤ 2 ^ (2 * (k + 1) + 5) * 2 ^ (2 ^ (r + 1) * (k + 3) ^ 2) :=
            Nat.mul_le_mul_left _ ih1
        _ = 2 ^ (2 * (k + 1) + 5 + 2 ^ (r + 1) * (k + 3) ^ 2) := by rw [← pow_add]
        _ ≤ 2 ^ (2 ^ (r + 1) * (k + 1 + 3) ^ 2) := by
            refine Nat.pow_le_pow_right (by norm_num) ?_
            rw [pow_succ (2 : ℕ) r]
            nlinarith
    · have hlt : 4 ^ (k + 3) * CF r (2 * (k + 1)) < (2 ^ (2 ^ (r + 1) * (k + 1 + 3) ^ 2)) ^ 2 := by
        calc 4 ^ (k + 3) * CF r (2 * (k + 1))
            ≤ 4 ^ (k + 3) * 2 ^ (2 ^ r * (2 * (k + 1) + 3) ^ 2) := Nat.mul_le_mul_left _ ih2
          _ = 2 ^ (2 * (k + 3)) * 2 ^ (2 ^ r * (2 * (k + 1) + 3) ^ 2) := by
              rw [show (4 : ℕ) ^ (k + 3) = 2 ^ (2 * (k + 3)) by rw [pow_mul]; norm_num]
          _ = 2 ^ (2 * (k + 3) + 2 ^ r * (2 * (k + 1) + 3) ^ 2) := by rw [← pow_add]
          _ < 2 ^ (2 * (2 ^ (r + 1) * (k + 1 + 3) ^ 2)) := by
              refine Nat.pow_lt_pow_right (by norm_num) ?_
              rw [pow_succ (2 : ℕ) r]
              nlinarith
          _ = (2 ^ (2 ^ (r + 1) * (k + 1 + 3) ^ 2)) ^ 2 := by rw [← pow_mul, mul_comm]
      have := Nat.sqrt_lt'.2 hlt
      omega

/-- **Explicit growth of the all-prime constant:**
`C_bound p d k ≤ (2(p-1)(2^{d+1}-1))^k · 2^{2^{d(p-1)} (k+3)²}`. -/
theorem C_bound_le (p d k : ℕ) :
    C_bound p d k ≤ ((2 * (p - 1) * (2 ^ (d + 1) - 1) : ℕ) : ℝ) ^ k *
      (2 : ℝ) ^ (2 ^ (d * (p - 1)) * (k + 3) ^ 2) := by
  unfold C_bound
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast CF_le (d * (p - 1)) k

end Growth

end RhoFloor.Round62L.Lane55X
