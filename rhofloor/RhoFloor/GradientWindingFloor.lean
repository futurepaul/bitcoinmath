module

public import RhoFloor.Secp256k1
public import RhoFloor.Secp384k1CurveFloor
public import RhoFloor.EquivariantCutFloor
public import RhoFloor.GoldreichLevin
public import RhoFloor.NoAlgebraicShortcutFloor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The Wrong Radio Station Trap: Spectral Equivariance Barrier & Unconditional `CSQ` Floor

This module formalizes **Sketch 10** ("The Wrong Radio Station Trap" from
`sketches/colab-attack-results.md`, Model 3) across four layers:

1. **Section 1 — Exact Fourier Character Orthonormality on `ZMod n → ℂ`:**
   * Defines the `n` additive group characters ("radio stations")
     `charStation n r k := exp(2π i · (r * k).val / n)` and normalized finite `L²` geometry
     (`innerL2`, `normSqL2`).
   * Proves additivity, unit modulus, conjugation symmetry (`star (χ_r k) = χ_{-r} k`),
     exact character orthogonality (`charStation_ortho`), Fourier inversion (`fourier_inversion`),
     exact Plancherel and Parseval identities (`fourier_plancherel`, `fourier_parseval`), and
     exact pairwise station separation `(1 / n) * ∑ k, ‖χ_r k - χ_s k‖² = 2` for `r ≠ s`.

2. **Section 2 — Exact Spectral Equivariance Energy-Barrier & Continuous Mountain-Pass Theorem:**
   * Defines the group-equivariance self-supervision loss
     `equivLoss n f := (1 / n²) * ∑ x, ∑ y, ‖f (x + y) - f x * f y‖²`.
   * Proves all `n` stations (`r = 0` flat shortcut, all wrong windings, and `r = 1` true discrete
     log) are exact global minima (`equivLoss_charStation_eq_zero`).
   * Proves the exact spectral identity for every unit-circle predictor `f : ZMod n → S¹`:
     `equivLoss n f = 2 - 2 * (∑ r, star (f̂(r)) * (f̂(r))²).re` (`equivLoss_unit_eq_spectral`).
   * Derives the master spectral energy-barrier inequality `2 * (1 - M) ≤ equivLoss n f`
     (`equivLoss_ge_two_sub_two_max_fourier`), character-basin isolation
     (`fourier_max_ge_of_equivLoss_le`, `equivLoss_lt_barrier_unique_station`), the sharp
     inter-station barrier `2 - √2 > 585 / 1000 > 58 / 100` (`inter_station_mountain_pass_barrier`),
     and the Intermediate Value Theorem continuous mountain-pass theorem
     (`continuous_path_hits_energy_barrier`): EVERY continuous unit-circle path between any two
     distinct stations must climb above `equivLoss ≥ 2 - √2 > 0.585`.

3. **Section 3 — Unconditional Exponential Correlational Statistical Query (`CSQ`) Floor:**
   * Proves exact finite Bessel's inequality (`bessel_sum_sq_le`) and the single-query hit
     ceiling `τ² * |hits| ≤ 1` (`csq_single_query_hits_le`) for arbitrary orthonormal families.
   * Formalizes arbitrary adaptive `q`-query `CSQ` learners (`CSQTree X Out q`, plus real-valued
     `RealCSQTree X Out q`) and valid `τ`-tolerance adversarial oracles (`IsValidCSQOracle`),
     proving `adaptive_csq_query_lower_bound`, `adaptive_csq_identification_failure`, and the sharp
     average `L²` error floor `1 - 1 / |Surv|` (`adaptive_csq_L2_error_lower_bound`).
   * Proves `group_law_oracle_gives_zero_csq_distinction` and formalizes an augmented learner
     `CSQWithGroupLawTree` with **unlimited** exact group-addition consistency queries: all `n`
     stations have identically zero group-law defect, so unlimited unlabeled group-law supervision
     eliminates zero stations out of `n`.

4. **Section 4 — Concrete Bitcoin `secp256k1`, NIST `P-256`, `secp384k1`, & Anomalous Scope:**
   * Wires Pillars 1–3 directly into `Secp256k1.Subgroup` (`secp256k1_equiv_mountain_pass_barrier`,
     `secp256k1_csq_exponential_floor`: `q > 2^127` at `τ ≥ 2^{-64}`, `q > 2^191` at FP32
     `τ ≥ 2^{-32}` even with unlimited unlabeled group-law consistency queries).
   * Instantiates the exact real `±1` Walsh–Hadamard hard-core inner-product `CSQ` floor
     (`secp256k1_bool_gl_csq_floor`, using `RhoFloor.GoldreichLevin.walshChar`) over both
     `Fin 256 → Bool` (`2^256` keys) and valid `Secp256k1` keys (`Secp256k1.n` keys).
   * Instantiates NIST `P-256` (`p256_csq_exponential_floor`) and all 5 `secp384k1` candidates
     (`secp384k1_csq_exponential_floor`: `q > 2^255` at `τ ≥ 2^{-64}`, `q > 2^191` at `τ ≥ 2^{-96}`,
     `q > 2^319` at FP32 `τ ≥ 2^{-32}`).
   * Proves `anomalous_same_csq_barrier` (honest scope note): the exact same `2 - √2` barrier and
     exponential `CSQ` query floor hold on an anomalous prime-order group `(ZMod p, +)` (`n = p`)
     where a single field division solves discrete log — confirming this is an unconditional
     barrier against `CSQ` / noisy gradient descent, not a general-circuit or algebraic-attack
     bound.
-/

@[expose] public section

set_option exponentiation.threshold 512

namespace RhoFloor.GradientWindingFloor

open Finset
open scoped BigOperators
open RhoFloor.Secp256k1
open RhoFloor.Secp384k1CurveFloor
open RhoFloor.EquivariantCutFloor
open RhoFloor.GoldreichLevin
open RhoFloor.NoAlgebraicShortcutFloor

/-! ## Section 1 — Finite `L²` Geometry & Fourier Character Orthonormality on `ZMod n → ℂ` -/

section FiniteL2

/-- Normalized complex `L²` inner product `⟨f, g⟩ = (1 / |X|) ∑_{x ∈ X} f(x) · star(g(x))`. -/
noncomputable def innerL2 {X : Type*} [Fintype X] (f g : X → ℂ) : ℂ :=
  (1 / (Fintype.card X : ℂ)) * ∑ x : X, f x * star (g x)

/-- Normalized squared `L²` norm `‖f‖²_{L²} = (1 / |X|) ∑_{x ∈ X} ‖f(x)‖²`. -/
noncomputable def normSqL2 {X : Type*} [Fintype X] (f : X → ℂ) : ℝ :=
  (1 / (Fintype.card X : ℝ)) * ∑ x : X, ‖f x‖ ^ 2

private theorem complex_mul_star_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem complex_star_re (z : ℂ) : (star z).re = z.re :=
  Complex.conj_re z

private theorem complex_norm_sub_sq (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star a * b).re := by
  have h : ((‖a - b‖ ^ 2 : ℝ) : ℂ) = (a - b) * star (a - b) :=
    (complex_mul_star_eq_norm_sq (a - b)).symm
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, star_sub, sub_mul, mul_sub, Complex.sub_re,
    complex_mul_star_eq_norm_sq] at hre
  have h1 : (a * star b).re = (star a * b).re := by
    have hs : star (a * star b) = star a * b := by
      simp [mul_comm]
    rw [← complex_star_re (a * star b), hs]
  have h2 : (b * star a).re = (star a * b).re := by
    rw [mul_comm]
  linarith

theorem normSqL2_nonneg {X : Type*} [Fintype X] (f : X → ℂ) : 0 ≤ normSqL2 f := by
  unfold normSqL2
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg ‖f x‖)

theorem innerL2_self {X : Type*} [Fintype X] (f : X → ℂ) :
    innerL2 f f = ((normSqL2 f : ℝ) : ℂ) := by
  unfold innerL2 normSqL2
  simp_rw [complex_mul_star_eq_norm_sq]
  push_cast
  rfl

theorem innerL2_self_re {X : Type*} [Fintype X] (f : X → ℂ) :
    (innerL2 f f).re = normSqL2 f := by
  rw [innerL2_self, Complex.ofReal_re]

theorem innerL2_conj_symm {X : Type*} [Fintype X] (f g : X → ℂ) :
    innerL2 g f = star (innerL2 f g) := by
  unfold innerL2
  simp only [star_mul, star_div₀, star_one, star_natCast, star_sum, star_star]
  rw [mul_comm]

theorem innerL2_sub_left {X : Type*} [Fintype X] (f₁ f₂ g : X → ℂ) :
    innerL2 (fun x => f₁ x - f₂ x) g = innerL2 f₁ g - innerL2 f₂ g := by
  unfold innerL2
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem innerL2_sub_right {X : Type*} [Fintype X] (f g₁ g₂ : X → ℂ) :
    innerL2 f (fun x => g₁ x - g₂ x) = innerL2 f g₁ - innerL2 f g₂ := by
  unfold innerL2
  simp_rw [star_sub, mul_sub, Finset.sum_sub_distrib, mul_sub]

theorem innerL2_sum_left {X I : Type*} [Fintype X] (S : Finset I)
    (c : I → ℂ) (ψ : I → X → ℂ) (g : X → ℂ) :
    innerL2 (fun x => ∑ i ∈ S, c i * ψ i x) g = ∑ i ∈ S, c i * innerL2 (ψ i) g := by
  unfold innerL2
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  have : (1 / (Fintype.card X : ℂ)) * ∑ x : X, c i * ψ i x * star (g x) =
      c i * ((1 / (Fintype.card X : ℂ)) * ∑ x : X, ψ i x * star (g x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  simpa [Finset.mul_sum] using this

theorem innerL2_sum_right {X I : Type*} [Fintype X] (S : Finset I)
    (c : I → ℂ) (ψ : I → X → ℂ) (f : X → ℂ) :
    innerL2 f (fun x => ∑ i ∈ S, c i * ψ i x) = ∑ i ∈ S, star (c i) * innerL2 f (ψ i) := by
  rw [innerL2_conj_symm, innerL2_sum_left, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul, ← innerL2_conj_symm, mul_comm]

theorem normSqL2_sub_eq {X : Type*} [Fintype X] (f g : X → ℂ) :
    normSqL2 (fun x => f x - g x) = normSqL2 f + normSqL2 g - 2 * (innerL2 f g).re := by
  have h : innerL2 (fun x => f x - g x) (fun x => f x - g x) =
      innerL2 f f + innerL2 g g - innerL2 f g - innerL2 g f := by
    rw [innerL2_sub_left, innerL2_sub_right, innerL2_sub_right]
    ring
  have hre := congrArg Complex.re h
  rw [innerL2_self_re, Complex.sub_re, Complex.sub_re, Complex.add_re,
    innerL2_self_re, innerL2_self_re, innerL2_conj_symm f g, complex_star_re] at hre
  linarith

theorem normSqL2_le_one_of_bounded {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    normSqL2 f ≤ 1 := by
  unfold normSqL2
  have hpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ x : X, ‖f x‖ ^ 2 ≤ (Fintype.card X : ℝ) := by
    calc ∑ x : X, ‖f x‖ ^ 2
        ≤ ∑ _x : X, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          have h0 : 0 ≤ ‖f x‖ := norm_nonneg _
          have h1 : ‖f x‖ ≤ 1 := hf x
          nlinarith
      _ = (Fintype.card X : ℝ) := by simp
  rw [one_div, inv_mul_le_iff₀ hpos, mul_one]
  exact hsum

theorem normSqL2_unit {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℂ} (hf : ∀ x, ‖f x‖ = 1) :
    normSqL2 f = 1 := by
  unfold normSqL2
  have hne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [hf, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp [hne]

theorem innerL2_comp_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f g : Y → ℂ) :
    innerL2 (fun x => f (e x)) (fun x => g (e x)) = innerL2 f g := by
  unfold innerL2
  rw [Fintype.card_congr e, Equiv.sum_comp e (fun y => f y * star (g y))]

theorem normSqL2_comp_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → ℂ) :
    normSqL2 (fun x => f (e x)) = normSqL2 f := by
  unfold normSqL2
  rw [Fintype.card_congr e, Equiv.sum_comp e (fun y => ‖f y‖ ^ 2)]

end FiniteL2

/-! ### Group Characters ("The `n` Radio Stations") and Discrete Fourier Analysis on `ZMod n` -/

/-- The `r`-th additive group character ("radio station `r`") on `ZMod n`:
`χ_r(k) = exp(2π i · (r * k).val / n)`. -/
noncomputable def charStation (n : ℕ) (r k : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((r * k).val : ℂ) / (n : ℂ))

private theorem exp_two_pi_I_div_nat_mod (n a : ℕ) [NeZero n] :
    Complex.exp (2 * Real.pi * Complex.I * ((a % n : ℕ) : ℂ) / (n : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdiv : (a : ℂ) = ((a % n : ℕ) : ℂ) + (n : ℂ) * ((a / n : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div a n).symm
  have hexp_arg :
      2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ) =
      2 * Real.pi * Complex.I * ((a % n : ℕ) : ℂ) / (n : ℂ) +
        ((a / n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv]
    field_simp [hn]
  rw [hexp_arg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

theorem charStation_comm (n : ℕ) (r k : ZMod n) :
    charStation n r k = charStation n k r := by
  unfold charStation
  rw [mul_comm r k]

theorem charStation_zero (n : ℕ) [NeZero n] (k : ZMod n) :
    charStation n 0 k = 1 := by
  unfold charStation
  simp

theorem charStation_zero_right (n : ℕ) [NeZero n] (r : ZMod n) :
    charStation n r 0 = 1 := by
  rw [charStation_comm, charStation_zero]

theorem charStation_add (n : ℕ) [NeZero n] (r x y : ZMod n) :
    charStation n r (x + y) = charStation n r x * charStation n r y := by
  unfold charStation
  rw [mul_add, ZMod.val_add, exp_two_pi_I_div_nat_mod]
  push_cast
  have harg :
      2 * Real.pi * Complex.I * (((r * x).val : ℂ) + ((r * y).val : ℂ)) / (n : ℂ) =
      2 * Real.pi * Complex.I * ((r * x).val : ℂ) / (n : ℂ) +
        2 * Real.pi * Complex.I * ((r * y).val : ℂ) / (n : ℂ) := by
    ring
  rw [harg, Complex.exp_add]

theorem charStation_add_left (n : ℕ) [NeZero n] (r s k : ZMod n) :
    charStation n (r + s) k = charStation n r k * charStation n s k := by
  rw [charStation_comm n (r + s) k, charStation_add, charStation_comm n k r, charStation_comm n k s]

theorem norm_charStation (n : ℕ) (r k : ZMod n) :
    ‖charStation n r k‖ = 1 := by
  unfold charStation
  have harg :
      2 * Real.pi * Complex.I * ((r * k).val : ℂ) / (n : ℂ) =
      (((2 * Real.pi * ((r * k).val : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem charStation_ne_zero (n : ℕ) (r k : ZMod n) :
    charStation n r k ≠ 0 := by
  intro h
  have hnorm := norm_charStation n r k
  rw [h, norm_zero] at hnorm
  norm_num at hnorm

theorem charStation_conj (n : ℕ) [NeZero n] (r k : ZMod n) :
    star (charStation n r k) = charStation n (-r) k := by
  have h1 : charStation n r k * star (charStation n r k) = 1 := by
    rw [complex_mul_star_eq_norm_sq, norm_charStation]
    norm_num
  have h2 : charStation n r k * charStation n (-r) k = 1 := by
    rw [← charStation_add_left, add_neg_cancel, charStation_zero]
  exact mul_left_cancel₀ (charStation_ne_zero n r k) (h1.trans h2.symm)

theorem charStation_conj_right (n : ℕ) [NeZero n] (r k : ZMod n) :
    star (charStation n r k) = charStation n r (-k) := by
  rw [charStation_comm, charStation_conj, charStation_comm]

private theorem charStation_one_ne_one {n : ℕ} [NeZero n] {r : ZMod n} (hr : r ≠ 0) :
    charStation n r 1 ≠ 1 := by
  intro heq
  unfold charStation at heq
  rw [mul_one] at heq
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp heq
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul : (2 * Real.pi * Complex.I) * (r.val : ℂ) =
      (2 * Real.pi * Complex.I) * ((m : ℂ) * (n : ℂ)) := by
    have h1 := congrArg (fun z : ℂ => z * (n : ℂ)) hm
    rw [div_mul_cancel₀ _ hn_ne] at h1
    linear_combination h1
  have hcancel : (r.val : ℂ) = (m : ℂ) * (n : ℂ) := mul_left_cancel₀ h2piI hmul
  have hint : (r.val : ℤ) = m * (n : ℤ) := by
    have hcast : ((r.val : ℤ) : ℂ) = ((m * (n : ℤ) : ℤ) : ℂ) := by
      push_cast
      exact hcancel
    exact_mod_cast hcast
  have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h0 => hr ((ZMod.val_eq_zero r).mp h0)
  have hr_lt : r.val < n := ZMod.val_lt r
  have hm_pos : 0 < m := by
    by_contra hm_le
    push Not at hm_le
    have : m * (n : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm_le (Int.natCast_nonneg n)
    omega
  have hm_ge_one : 1 ≤ m := by omega
  have : (n : ℤ) ≤ m * (n : ℤ) := by nlinarith
  omega

/-- Exact character sum over `ZMod n`: equals `n` at `r = 0` and `0` for every `r ≠ 0`. -/
theorem charStation_sum (n : ℕ) [NeZero n] (r : ZMod n) :
    ∑ k : ZMod n, charStation n r k = if r = 0 then (n : ℂ) else 0 := by
  split_ifs with hr
  · subst hr
    simp [charStation_zero, ZMod.card]
  · set S : ℂ := ∑ k : ZMod n, charStation n r k
    have hshift : S = ∑ k : ZMod n, charStation n r (k + 1) :=
      (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun k => charStation n r k)).symm
    have hmul : S = S * charStation n r 1 := by
      calc S = ∑ k : ZMod n, charStation n r (k + 1) := hshift
        _ = ∑ k : ZMod n, charStation n r k * charStation n r 1 :=
            Finset.sum_congr rfl fun k _ => charStation_add n r k 1
        _ = S * charStation n r 1 := (Finset.sum_mul _ _ _).symm
    have hzero : S * (1 - charStation n r 1) = 0 := by
      linear_combination hmul
    rcases mul_eq_zero.mp hzero with hS0 | h10
    · exact hS0
    · exact absurd (sub_eq_zero.mp h10).symm (charStation_one_ne_one hr)

/-- **Exact Character Orthonormality (`charStation_ortho`):**
The `n` radio stations `{χ_r}_{r ∈ ZMod n}` form an exact orthonormal basis of `L²(ZMod n)`. -/
theorem charStation_ortho (n : ℕ) [NeZero n] (r s : ZMod n) :
    (1 / (n : ℂ)) * ∑ k : ZMod n, charStation n r k * star (charStation n s k) =
      if r = s then 1 else 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum :
      (∑ k : ZMod n, charStation n r k * star (charStation n s k)) =
      ∑ k : ZMod n, charStation n (r - s) k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [charStation_conj, ← charStation_add_left, sub_eq_add_neg]
  rw [hsum, charStation_sum]
  by_cases hrs : r = s
  · subst hrs
    simp [hn]
  · have hsub : r - s ≠ 0 := sub_ne_zero.mpr hrs
    simp [hrs, hsub]

/-- Discrete Fourier coefficient `f̂(r) = (1 / n) ∑_{k ∈ ZMod n} f(k) · star(χ_r(k))`. -/
noncomputable def fourierCoeff (n : ℕ) [NeZero n] (f : ZMod n → ℂ) (r : ZMod n) : ℂ :=
  (1 / (n : ℂ)) * ∑ k : ZMod n, f k * star (charStation n r k)

theorem fourierCoeff_eq_innerL2 (n : ℕ) [NeZero n] (f : ZMod n → ℂ) (r : ZMod n) :
    fourierCoeff n f r = innerL2 f (charStation n r) := by
  unfold fourierCoeff innerL2
  rw [ZMod.card]

theorem fourierCoeff_charStation (n : ℕ) [NeZero n] (s r : ZMod n) :
    fourierCoeff n (charStation n s) r = if s = r then 1 else 0 :=
  charStation_ortho n s r

/-- **Exact Fourier Inversion (`fourier_inversion`):**
Every function `f : ZMod n → ℂ` expands uniquely in the `n` radio stations `{χ_r}`. -/
theorem fourier_inversion (n : ℕ) [NeZero n] (f : ZMod n → ℂ) (k : ZMod n) :
    ∑ r : ZMod n, fourierCoeff n f r * charStation n r k = f k := by
  unfold fourierCoeff
  have h1 :
      (∑ r : ZMod n, ((1 / (n : ℂ)) * ∑ j : ZMod n, f j * star (charStation n r j)) *
        charStation n r k) =
      ∑ r : ZMod n, ∑ j : ZMod n,
        f j * ((1 / (n : ℂ)) * (charStation n k r * star (charStation n j r))) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [charStation_comm n r k, charStation_comm n r j]
    ring
  rw [h1, Finset.sum_comm]
  have h2 :
      (∑ j : ZMod n, ∑ r : ZMod n,
        f j * ((1 / (n : ℂ)) * (charStation n k r * star (charStation n j r)))) =
      ∑ j : ZMod n, f j * (if k = j then 1 else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, charStation_ortho n k j]
  rw [h2]
  simp

/-- **Exact Plancherel Identity (`fourier_plancherel`):**
`∑ r, f̂(r) · star(ĝ(r)) = (1 / n) ∑ k, f(k) · star(g(k))`. -/
theorem fourier_plancherel (n : ℕ) [NeZero n] (f g : ZMod n → ℂ) :
    ∑ r : ZMod n, fourierCoeff n f r * star (fourierCoeff n g r) =
      (1 / (n : ℂ)) * ∑ k : ZMod n, f k * star (g k) := by
  have h1 :
      (∑ r : ZMod n, fourierCoeff n f r * star (fourierCoeff n g r)) =
      (1 / (n : ℂ)) * ∑ r : ZMod n, ∑ k : ZMod n,
        (fourierCoeff n f r * charStation n r k) * star (g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hstar_g : star (fourierCoeff n g r) =
        (1 / (n : ℂ)) * ∑ k : ZMod n, charStation n r k * star (g k) := by
      unfold fourierCoeff
      simp only [star_mul, star_div₀, star_one, star_natCast, star_sum, star_star]
      rw [mul_comm]
    rw [hstar_g, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, fourier_inversion]

/-- **Exact Parseval Identity (`fourier_parseval`):**
`∑ r, ‖f̂(r)‖² = (1 / n) ∑ k, ‖f(k)‖²`. -/
theorem fourier_parseval (n : ℕ) [NeZero n] (f : ZMod n → ℂ) :
    ∑ r : ZMod n, ‖fourierCoeff n f r‖ ^ 2 = (1 / (n : ℝ)) * ∑ k : ZMod n, ‖f k‖ ^ 2 := by
  have hp := congrArg Complex.re (fourier_plancherel n f f)
  simp_rw [complex_mul_star_eq_norm_sq] at hp
  have hlhs : (∑ r : ZMod n, ((‖fourierCoeff n f r‖ ^ 2 : ℝ) : ℂ)).re =
      ∑ r : ZMod n, ‖fourierCoeff n f r‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => Complex.ofReal_re _
  have hrhs : ((1 / (n : ℂ)) * ∑ k : ZMod n, ((‖f k‖ ^ 2 : ℝ) : ℂ)).re =
      (1 / (n : ℝ)) * ∑ k : ZMod n, ‖f k‖ ^ 2 := by
    have hcast : (1 / (n : ℂ)) * ∑ k : ZMod n, ((‖f k‖ ^ 2 : ℝ) : ℂ) =
        (((1 / (n : ℝ)) * ∑ k : ZMod n, ‖f k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  rw [hlhs, hrhs] at hp
  exact hp

/-- Parseval specialization for unit-circle predictors `∀ k, ‖f k‖ = 1`: `∑ r, ‖f̂(r)‖² = 1`. -/
theorem fourier_parseval_unit (n : ℕ) [NeZero n] {f : ZMod n → ℂ} (hf : ∀ k, ‖f k‖ = 1) :
    ∑ r : ZMod n, ‖fourierCoeff n f r‖ ^ 2 = 1 := by
  rw [fourier_parseval]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp_rw [hf, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  field_simp [hn]

/-- **Exact Pairwise Radio-Station Distance (`charStation_L2_dist`):**
Any two distinct stations `r ≠ s` have exact squared `L²` distance `2` (distance `√2`). -/
theorem charStation_L2_dist (n : ℕ) [NeZero n] {r s : ZMod n} (hrs : r ≠ s) :
    (1 / (n : ℝ)) * ∑ k : ZMod n, ‖charStation n r k - charStation n s k‖ ^ 2 = 2 := by
  have h1 : (1 / (n : ℝ)) * ∑ k : ZMod n, ‖charStation n r k - charStation n s k‖ ^ 2 =
      normSqL2 (fun k => charStation n r k - charStation n s k) := by
    unfold normSqL2
    rw [ZMod.card]
  rw [h1, normSqL2_sub_eq, normSqL2_unit (norm_charStation n r),
    normSqL2_unit (norm_charStation n s)]
  have hortho : innerL2 (charStation n r) (charStation n s) = 0 := by
    unfold innerL2
    rw [ZMod.card, charStation_ortho n r s]
    simp [hrs]
  rw [hortho, Complex.zero_re]
  norm_num

/-! ## Section 2 — The Exact Spectral Equivariance Energy-Barrier & Mountain-Pass Theorem -/

/-- Exact group-equivariance self-supervision loss on `ZMod n`:
`L_eq(f) = (1 / n²) ∑_{x, y ∈ ZMod n} ‖f(x + y) - f(x) · f(y)‖²`. -/
noncomputable def equivLoss (n : ℕ) [NeZero n] (f : ZMod n → ℂ) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) * ∑ x : ZMod n, ∑ y : ZMod n, ‖f (x + y) - f x * f y‖ ^ 2

theorem equivLoss_nonneg (n : ℕ) [NeZero n] (f : ZMod n → ℂ) : 0 ≤ equivLoss n f := by
  unfold equivLoss
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Theorem 2.1 — All `n` Radio Stations Are Exact Global Minima (`equivLoss_charStation_eq_zero`):**
The trivial constant shortcut `r = 0`, all `n - 2` wrong-winding harmonics, and the one true
discrete-log station `r = 1` ALL achieve exact zero equivariance loss `L_eq(χ_r) = 0`. -/
theorem equivLoss_charStation_eq_zero (n : ℕ) [NeZero n] (r : ZMod n) :
    equivLoss n (charStation n r) = 0 := by
  unfold equivLoss
  have hzero : ∀ x y : ZMod n, ‖charStation n r (x + y) - charStation n r x * charStation n r y‖ ^ 2 = 0 := by
    intro x y
    rw [charStation_add, sub_self, norm_zero, zero_pow two_ne_zero]
  simp [hzero]

private theorem triple_sum_eq_spectral (n : ℕ) [NeZero n] (f : ZMod n → ℂ) :
    (1 / ((n : ℂ) ^ 2)) * ∑ x : ZMod n, ∑ y : ZMod n, star (f (x + y)) * f x * f y =
      ∑ r : ZMod n, star (fourierCoeff n f r) * (fourierCoeff n f r) ^ 2 := by
  have hstar : ∀ x y : ZMod n,
      star (f (x + y)) =
      ∑ r : ZMod n, star (fourierCoeff n f r) * star (charStation n r x) * star (charStation n r y) := by
    intro x y
    have hinv := congrArg star (fourier_inversion n f (x + y))
    rw [star_sum] at hinv
    rw [← hinv]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [charStation_add, star_mul, star_mul]
    ring
  have h1 :
      (1 / ((n : ℂ) ^ 2)) * ∑ x : ZMod n, ∑ y : ZMod n, star (f (x + y)) * f x * f y =
      ∑ x : ZMod n, ∑ y : ZMod n, ∑ r : ZMod n,
        star (fourierCoeff n f r) *
          ((1 / (n : ℂ)) * (f x * star (charStation n r x))) *
          ((1 / (n : ℂ)) * (f y * star (charStation n r y))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hstar x y, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h1]
  have hswap1 :
      (∑ x : ZMod n, ∑ y : ZMod n, ∑ r : ZMod n,
        star (fourierCoeff n f r) *
          ((1 / (n : ℂ)) * (f x * star (charStation n r x))) *
          ((1 / (n : ℂ)) * (f y * star (charStation n r y)))) =
      ∑ r : ZMod n, ∑ x : ZMod n, ∑ y : ZMod n,
        star (fourierCoeff n f r) *
          ((1 / (n : ℂ)) * (f x * star (charStation n r x))) *
          ((1 / (n : ℂ)) * (f y * star (charStation n r y))) := by
    calc _ = ∑ x : ZMod n, ∑ r : ZMod n, ∑ y : ZMod n, _ :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ r : ZMod n, ∑ x : ZMod n, ∑ y : ZMod n, _ := Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hy : ∀ x : ZMod n,
      (∑ y : ZMod n,
        star (fourierCoeff n f r) *
          ((1 / (n : ℂ)) * (f x * star (charStation n r x))) *
          ((1 / (n : ℂ)) * (f y * star (charStation n r y)))) =
      star (fourierCoeff n f r) *
        ((1 / (n : ℂ)) * (f x * star (charStation n r x))) * fourierCoeff n f r := by
    intro x
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  simp_rw [hy]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  change star (fourierCoeff n f r) * fourierCoeff n f r * fourierCoeff n f r =
    star (fourierCoeff n f r) * (fourierCoeff n f r) ^ 2
  ring

/-- **Theorem 2.2 — Exact Spectral Identity for Unit-Circle Predictors (`equivLoss_unit_eq_spectral`):**
For ANY unit-circle function `f : ZMod n → ℂ` (`∀ k, ‖f k‖ = 1`),
`equivLoss n f = 2 - 2 * (∑ r : ZMod n, star (f̂(r)) * (f̂(r))²).re`. -/
theorem equivLoss_unit_eq_spectral (n : ℕ) [NeZero n] {f : ZMod n → ℂ} (hf : ∀ k, ‖f k‖ = 1) :
    equivLoss n f = 2 - 2 * (∑ r : ZMod n, star (fourierCoeff n f r) * (fourierCoeff n f r) ^ 2).re := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hterm : ∀ x y : ZMod n,
      ‖f (x + y) - f x * f y‖ ^ 2 = 2 - 2 * (star (f (x + y)) * f x * f y).re := by
    intro x y
    rw [complex_norm_sub_sq, hf (x + y), norm_mul, hf x, hf y, mul_assoc]
    norm_num
  unfold equivLoss
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hconst : (1 / ((n : ℝ) ^ 2)) * ((n : ℝ) * ((n : ℝ) * 2)) = 2 := by
    field_simp [hn]
  have hre :
      (1 / ((n : ℝ) ^ 2)) * (2 * ∑ x : ZMod n, ∑ y : ZMod n, (star (f (x + y)) * f x * f y).re) =
      2 * ((1 / ((n : ℂ) ^ 2)) * ∑ x : ZMod n, ∑ y : ZMod n, star (f (x + y)) * f x * f y).re := by
    have hfactor :
        ((1 / ((n : ℂ) ^ 2)) * ∑ x : ZMod n, ∑ y : ZMod n, star (f (x + y)) * f x * f y).re =
        (1 / ((n : ℝ) ^ 2)) * ∑ x : ZMod n, ∑ y : ZMod n, (star (f (x + y)) * f x * f y).re := by
      have hc : (1 / ((n : ℂ) ^ 2)) = (((1 / ((n : ℝ) ^ 2) : ℝ) : ℂ)) := by push_cast; rfl
      rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => Complex.re_sum _ _
    rw [hfactor]
    ring
  rw [mul_sub, hconst, hre, triple_sum_eq_spectral]

/-- **Theorem 2.3 — Master Spectral Energy-Barrier Inequality (`equivLoss_ge_two_sub_two_max_fourier`):**
For ANY unit-circle function `f : ZMod n → ℂ` and ANY upper bound `M` on its Fourier spectrum
(`∀ r, ‖f̂(r)‖ ≤ M`), `2 * (1 - M) ≤ equivLoss n f`. -/
theorem equivLoss_ge_two_sub_two_max_fourier (n : ℕ) [NeZero n]
    {f : ZMod n → ℂ} (hf : ∀ k, ‖f k‖ = 1) {M : ℝ} (hM : ∀ r : ZMod n, ‖fourierCoeff n f r‖ ≤ M) :
    2 * (1 - M) ≤ equivLoss n f := by
  rw [equivLoss_unit_eq_spectral n hf]
  have hre_le :
      (∑ r : ZMod n, star (fourierCoeff n f r) * (fourierCoeff n f r) ^ 2).re ≤ M := by
    calc (∑ r : ZMod n, star (fourierCoeff n f r) * (fourierCoeff n f r) ^ 2).re
        ≤ ‖∑ r : ZMod n, star (fourierCoeff n f r) * (fourierCoeff n f r) ^ 2‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ r : ZMod n, ‖star (fourierCoeff n f r) * (fourierCoeff n f r) ^ 2‖ :=
          norm_sum_le _ _
      _ = ∑ r : ZMod n, ‖fourierCoeff n f r‖ * ‖fourierCoeff n f r‖ ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [norm_mul, norm_star, norm_pow]
      _ ≤ ∑ r : ZMod n, M * ‖fourierCoeff n f r‖ ^ 2 :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_right (hM r) (sq_nonneg _)
      _ = M * ∑ r : ZMod n, ‖fourierCoeff n f r‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = M * 1 := by rw [fourier_parseval_unit n hf]
      _ = M := mul_one M
  linarith

/-- **Character-Basin Isolation (`fourier_max_ge_of_equivLoss_le`):**
Any unit-circle predictor with `equivLoss n f ≤ ε` must concentrate Fourier weight
`≥ 1 - ε / 2` on at least one single radio station `r : ZMod n`. -/
theorem fourier_max_ge_of_equivLoss_le (n : ℕ) [NeZero n]
    {f : ZMod n → ℂ} (hf : ∀ k, ‖f k‖ = 1) {ε : ℝ} (hε : equivLoss n f ≤ ε) :
    ∃ r : ZMod n, 1 - ε / 2 ≤ ‖fourierCoeff n f r‖ := by
  have hne : (Finset.univ : Finset (ZMod n)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod n))
    (fun r => ‖fourierCoeff n f r‖) hne
  refine ⟨r₀, ?_⟩
  have hbar : 2 * (1 - ‖fourierCoeff n f r₀‖) ≤ equivLoss n f :=
    equivLoss_ge_two_sub_two_max_fourier n hf fun r => hr₀ r (Finset.mem_univ r)
  linarith

/-- Concrete rational lower bound on the mountain-pass constant:
`58 / 100 < 585 / 1000 < 2 - √2`. -/
theorem two_sub_sqrt_two_gt :
    (585 : ℝ) / 1000 < 2 - Real.sqrt 2 ∧ (58 : ℝ) / 100 < 2 - Real.sqrt 2 := by
  have hsq : Real.sqrt 2 < (1415 : ℝ) / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- **Strict Basin Uniqueness Below `2 - √2` (`equivLoss_lt_barrier_unique_station`):**
Whenever `equivLoss n f < 2 - √2`, there is a **unique** dominant radio station `r₀` with
`1 / √2 < ‖f̂(r₀)‖`, and EVERY other station `s ≠ r₀` satisfies `‖f̂(s)‖ < 1 / √2 < ‖f̂(r₀)‖`. -/
theorem equivLoss_lt_barrier_unique_station (n : ℕ) [NeZero n]
    {f : ZMod n → ℂ} (hf : ∀ k, ‖f k‖ = 1) (hloss : equivLoss n f < 2 - Real.sqrt 2) :
    ∃ r₀ : ZMod n,
      1 / Real.sqrt 2 < ‖fourierCoeff n f r₀‖ ∧
      ∀ s : ZMod n, s ≠ r₀ → ‖fourierCoeff n f s‖ < 1 / Real.sqrt 2 := by
  have hne : (Finset.univ : Finset (ZMod n)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod n))
    (fun r => ‖fourierCoeff n f r‖) hne
  have hbar : 2 * (1 - ‖fourierCoeff n f r₀‖) ≤ equivLoss n f :=
    equivLoss_ge_two_sub_two_max_fourier n hf fun r => hr₀ r (Finset.mem_univ r)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_eq : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp [hsqrt2_pos.ne']
    rw [Real.sq_sqrt (by norm_num)]
  have hr₀_gt : 1 / Real.sqrt 2 < ‖fourierCoeff n f r₀‖ := by
    rw [hinv_eq]
    linarith
  refine ⟨r₀, hr₀_gt, ?_⟩
  intro s hs
  have hpair : ‖fourierCoeff n f r₀‖ ^ 2 + ‖fourierCoeff n f s‖ ^ 2 ≤ 1 := by
    have hsub : ({r₀, s} : Finset (ZMod n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun r _ _ => sq_nonneg ‖fourierCoeff n f r‖)
    rw [Finset.sum_pair hs.symm, fourier_parseval_unit n hf] at hle
    exact hle
  have hr₀_sq : (1 / 2 : ℝ) < ‖fourierCoeff n f r₀‖ ^ 2 := by
    have h1 : (1 / Real.sqrt 2) ^ 2 < ‖fourierCoeff n f r₀‖ ^ 2 := by
      nlinarith [div_pos one_pos hsqrt2_pos]
    have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hs_sq : ‖fourierCoeff n f s‖ ^ 2 < 1 / 2 := by linarith
  have hsq_half : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [norm_nonneg (fourierCoeff n f s), div_pos one_pos hsqrt2_pos]

/-- **Sharp Hyers–Ulam `L²` Basin Concentration (`equivLoss_controls_station_L2_dist`):**
For ANY unit-circle function `f : ZMod n → S¹`, there exist a radio station `r : ZMod n` and a
unit phase `u : ℂ` (`‖u‖ = 1`) whose squared `L²` distance from `f` is bounded sharply by
`equivLoss n f` (`normSqL2 (f - u • χ_r) ≤ equivLoss n f`). -/
theorem equivLoss_controls_station_L2_dist (n : ℕ) [NeZero n]
    {f : ZMod n → ℂ} (hf : ∀ k, ‖f k‖ = 1) :
    ∃ (r : ZMod n) (u : ℂ),
      ‖u‖ = 1 ∧ normSqL2 (fun k => f k - u * charStation n r k) ≤ equivLoss n f := by
  have hne : (Finset.univ : Finset (ZMod n)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod n))
    (fun r => ‖fourierCoeff n f r‖) hne
  have hbar : 2 * (1 - ‖fourierCoeff n f r₀‖) ≤ equivLoss n f :=
    equivLoss_ge_two_sub_two_max_fourier n hf fun r => hr₀ r (Finset.mem_univ r)
  set c : ℂ := fourierCoeff n f r₀
  let u : ℂ := if c = 0 then 1 else c / ((‖c‖ : ℝ) : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    split_ifs with hc0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c),
        div_self (norm_ne_zero_iff.mpr hc0)]
  have hinner_u : innerL2 f (fun k => u * charStation n r₀ k) = star u * c := by
    have h1 := innerL2_sum_right ({r₀} : Finset (ZMod n)) (fun _ => u) (charStation n) f
    simp only [Finset.sum_singleton] at h1
    rw [h1, ← fourierCoeff_eq_innerL2]
  have hre_u : (star u * c).re = ‖c‖ := by
    dsimp only [u]
    split_ifs with hc0
    · simp [hc0]
    · have hnorm_ne : (‖c‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hc0
      have hnorm_neC : ((‖c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_ne
      have hcalc : star (c / ((‖c‖ : ℝ) : ℂ)) * c = ((‖c‖ : ℝ) : ℂ) := by
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
        have hmul : (starRingEnd ℂ c) * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm]; exact complex_mul_star_eq_norm_sq c
        rw [div_mul_eq_mul_div, hmul]
        push_cast
        field_simp [hnorm_neC]
      rw [hcalc, Complex.ofReal_re]
  refine ⟨r₀, u, hu_norm, ?_⟩
  rw [normSqL2_sub_eq, normSqL2_unit hf,
    normSqL2_unit (fun k => by rw [norm_mul, hu_norm, norm_charStation, mul_one]),
    hinner_u, hre_u]
  linarith

/-- **Theorem 2.4 — Exact `2 - √2 > 0.585` Inter-Station Mountain-Pass Barrier
(`inter_station_mountain_pass_barrier`):**
For ANY unit-circle predictor `f : ZMod n → S¹` whose dominant Fourier station `r₁` is tied with
any distinct station `r₂ ≠ r₁` (`‖f̂(r₁)‖ = ‖f̂(r₂)‖` and `∀ r, ‖f̂(r)‖ ≤ ‖f̂(r₁)‖`):
1. `‖f̂(r₁)‖ ≤ 1 / √2`,
2. `2 - √2 ≤ equivLoss n f`,
3. `(58 : ℝ) / 100 < equivLoss n f` (and `(585 : ℝ) / 1000 < equivLoss n f`). -/
theorem inter_station_mountain_pass_barrier (n : ℕ) [NeZero n]
    {f : ZMod n → ℂ} (hf : ∀ k, ‖f k‖ = 1)
    {r₁ r₂ : ZMod n} (hne : r₁ ≠ r₂)
    (htie : ‖fourierCoeff n f r₁‖ = ‖fourierCoeff n f r₂‖)
    (hmax : ∀ r : ZMod n, ‖fourierCoeff n f r‖ ≤ ‖fourierCoeff n f r₁‖) :
    ‖fourierCoeff n f r₁‖ ≤ 1 / Real.sqrt 2 ∧
    2 - Real.sqrt 2 ≤ equivLoss n f ∧
    (585 : ℝ) / 1000 < equivLoss n f ∧
    (58 : ℝ) / 100 < equivLoss n f := by
  have hpair : ‖fourierCoeff n f r₁‖ ^ 2 + ‖fourierCoeff n f r₂‖ ^ 2 ≤ 1 := by
    have hsub : ({r₁, r₂} : Finset (ZMod n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun r _ _ => sq_nonneg ‖fourierCoeff n f r‖)
    rw [Finset.sum_pair hne, fourier_parseval_unit n hf] at hle
    exact hle
  have hsq_le : ‖fourierCoeff n f r₁‖ ^ 2 ≤ 1 / 2 := by
    rw [← htie] at hpair
    linarith
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_inv : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hbound : ‖fourierCoeff n f r₁‖ ≤ 1 / Real.sqrt 2 := by
    nlinarith [norm_nonneg (fourierCoeff n f r₁), div_pos one_pos hsqrt2_pos]
  have hloss : 2 - Real.sqrt 2 ≤ equivLoss n f := by
    have h1 := equivLoss_ge_two_sub_two_max_fourier n hf
      (fun r => le_trans (hmax r) hbound)
    have hmul_self : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2 : 2 * (1 - 1 / Real.sqrt 2) = 2 - Real.sqrt 2 := by
      field_simp [hsqrt2_pos.ne']
      nlinarith
    linarith
  exact ⟨hbound, hloss, lt_of_lt_of_le two_sub_sqrt_two_gt.1 hloss,
    lt_of_lt_of_le two_sub_sqrt_two_gt.2 hloss⟩

private theorem continuousOn_finset_sum_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (t : Set α)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hEq]
    exact ContinuousOn.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem real_max_eq_add_norm_sub (a b : ℝ) :
    max a b = (a + b + ‖a - b‖) / 2 := by
  rw [Real.norm_eq_abs]
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

private theorem continuousOn_max_aux {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} {t : Set α} (hf : ContinuousOn f t) (hg : ContinuousOn g t) :
    ContinuousOn (fun x => max (f x) (g x)) t := by
  have hEq : (fun x => max (f x) (g x)) = fun x => (f x + g x + ‖f x - g x‖) / 2 := by
    funext x
    exact real_max_eq_add_norm_sub (f x) (g x)
  rw [hEq]
  exact ((hf.add hg).add (continuous_norm.comp_continuousOn (hf.sub hg))).div_const 2

private theorem continuousOn_finset_sup' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (t : Set α)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => s.sup' hs (fun i => f i x)) t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases hsne : s.Nonempty
    · have hEq : (fun x => (insert a s).sup' hs (fun i => f i x)) =
          (fun x => max (f a x) (s.sup' hsne (fun i => f i x))) := by
        funext x
        exact Finset.sup'_insert hsne (fun i => f i x)
      rw [hEq]
      exact continuousOn_max_aux (hf a (Finset.mem_insert_self a s))
        (ih hsne fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsne
      subst hs0
      simpa using hf a (Finset.mem_singleton_self a)

/-- **Theorem 2.5 — Continuous-Path Mountain-Pass Theorem (`continuous_path_hits_energy_barrier`):**
For ANY continuous unit-circle homotopy `γ : ℝ → (ZMod n → ℂ)` on `[0, 1]` starting at ANY wrong
radio station `γ 0 = χ_{r₀}` (e.g. the flat shortcut `r₀ = 0` or wrong harmonic `r₀ = a`) and
ending at target station `γ 1 = χ_{r₁}` (`r₀ ≠ r₁`), there exists a mountain-pass time
`t* ∈ [0, 1]` where:
`2 - √2 ≤ equivLoss n (γ t*)` (and `585 / 1000 < equivLoss n (γ t*)`, `58 / 100 < equivLoss n (γ t*)`)! -/
theorem continuous_path_hits_energy_barrier (n : ℕ) [NeZero n]
    (γ : ℝ → (ZMod n → ℂ))
    (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : ZMod n, ‖γ t k‖ = 1)
    {r₀ r₁ : ZMod n} (hne : r₀ ≠ r₁)
    (h0 : γ 0 = charStation n r₀) (h1 : γ 1 = charStation n r₁) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      2 - Real.sqrt 2 ≤ equivLoss n (γ t) ∧
      (585 : ℝ) / 1000 < equivLoss n (γ t) ∧
      (58 : ℝ) / 100 < equivLoss n (γ t) := by
  let S : Finset (ZMod n) := Finset.univ.erase r₁
  have hSne : S.Nonempty := ⟨r₀, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₀⟩⟩
  let fNorm : ZMod n → ℝ → ℝ := fun r t => ‖fourierCoeff n (γ t) r‖
  let g : ℝ → ℝ := fun t => fNorm r₁ t - S.sup' hSne (fun r => fNorm r t)
  have hfNorm_cont : ∀ r : ZMod n, ContinuousOn (fNorm r) (Set.Icc (0 : ℝ) 1) := by
    intro r
    have hcoeff : ContinuousOn (fun t => fourierCoeff n (γ t) r) (Set.Icc (0 : ℝ) 1) := by
      unfold fourierCoeff
      refine continuousOn_const.mul (continuousOn_finset_sum_aux Finset.univ _ _ fun k _ => ?_)
      exact ((continuous_apply k).comp_continuousOn hcont).mul continuousOn_const
    exact continuous_norm.comp_continuousOn hcoeff
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (hfNorm_cont r₁).sub (continuousOn_finset_sup' S hSne fNorm _ fun r _ => hfNorm_cont r)
  have hg0 : g 0 = -1 := by
    have hr1 : fNorm r₁ 0 = 0 := by
      simp [fNorm, h0, fourierCoeff_charStation, hne]
    have hsup : S.sup' hSne (fun r => fNorm r 0) = 1 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hSne _ fun r _ => ?_
        simp only [fNorm, h0, fourierCoeff_charStation]
        split_ifs <;> norm_num
      · have hr0_mem : r₀ ∈ S := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₀⟩
        have hle := Finset.le_sup' (fun r => fNorm r 0) hr0_mem
        have hr0_val : fNorm r₀ 0 = 1 := by simp [fNorm, h0, fourierCoeff_charStation]
        linarith
    simp [g, hr1, hsup]
  have hg1 : g 1 = 1 := by
    have hr1 : fNorm r₁ 1 = 1 := by
      simp [fNorm, h1, fourierCoeff_charStation]
    have hsup : S.sup' hSne (fun r => fNorm r 1) = 0 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hSne _ fun r hr => ?_
        have hne_r : r₁ ≠ r := (Finset.mem_erase.mp hr).1.symm
        simp [fNorm, h1, fourierCoeff_charStation, hne_r]
      · have hr0_mem : r₀ ∈ S := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₀⟩
        have hle := Finset.le_sup' (fun r => fNorm r 1) hr0_mem
        have hnonneg : 0 ≤ fNorm r₀ 1 := norm_nonneg _
        linarith
    simp [g, hr1, hsup]
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := by
    rw [hg0, hg1]
    constructor <;> norm_num
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont hmem0
  have hsup_eq : S.sup' hSne (fun r => fNorm r t) = fNorm r₁ t := by
    have : fNorm r₁ t - S.sup' hSne (fun r => fNorm r t) = 0 := hgt
    linarith
  obtain ⟨r₂, hr₂S, hr₂_eq⟩ := Finset.exists_mem_eq_sup' hSne (fun r => fNorm r t)
  have hr1_ne_r2 : r₁ ≠ r₂ := (Finset.mem_erase.mp hr₂S).1.symm
  have htie : ‖fourierCoeff n (γ t) r₁‖ = ‖fourierCoeff n (γ t) r₂‖ := by
    change fNorm r₁ t = fNorm r₂ t
    rw [← hsup_eq, ← hr₂_eq]
  have hmax : ∀ r : ZMod n, ‖fourierCoeff n (γ t) r‖ ≤ ‖fourierCoeff n (γ t) r₁‖ := by
    intro r
    by_cases hrr1 : r = r₁
    · subst hrr1; exact le_rfl
    · have hrS : r ∈ S := Finset.mem_erase.mpr ⟨hrr1, Finset.mem_univ r⟩
      change fNorm r t ≤ fNorm r₁ t
      rw [← hsup_eq]
      exact Finset.le_sup' (fun s => fNorm s t) hrS
  have hbar := inter_station_mountain_pass_barrier n (hunit t ht) hr1_ne_r2 htie hmax
  exact ⟨t, ht, hbar.2.1, hbar.2.2.1, hbar.2.2.2⟩

/-! ### Group-Isomorphism Transport for Arbitrary Cyclic Groups `ZMod n ≃+ G` -/

/-- Group-equivariance loss on any finite additive group `(G, +)`. -/
noncomputable def groupEquivLoss {G : Type*} [Fintype G] [Add G] (f : G → ℂ) : ℝ :=
  (1 / ((Fintype.card G : ℝ) ^ 2)) * ∑ P : G, ∑ Q : G, ‖f (P + Q) - f P * f Q‖ ^ 2

/-- Radio station `r` transported to a cyclic group `G` via an additive isomorphism `e : ZMod n ≃+ G`:
`P = e(k) ↦ exp(2π i · (r * k).val / n)`. -/
noncomputable def groupCharStation {n : ℕ} {G : Type*} [Add G] (e : ZMod n ≃+ G)
    (r : ZMod n) (P : G) : ℂ :=
  charStation n r (e.symm P)

theorem groupCharStation_apply_equiv {n : ℕ} {G : Type*} [Add G] (e : ZMod n ≃+ G)
    (r k : ZMod n) :
    groupCharStation e r (e k) = charStation n r k := by
  simp [groupCharStation]

theorem groupCharStation_add {n : ℕ} [NeZero n] {G : Type*} [AddGroup G] (e : ZMod n ≃+ G)
    (r : ZMod n) (P Q : G) :
    groupCharStation e r (P + Q) = groupCharStation e r P * groupCharStation e r Q := by
  unfold groupCharStation
  rw [map_add, charStation_add]

theorem norm_groupCharStation {n : ℕ} {G : Type*} [Add G] (e : ZMod n ≃+ G)
    (r : ZMod n) (P : G) :
    ‖groupCharStation e r P‖ = 1 :=
  norm_charStation n r (e.symm P)

theorem groupEquivLoss_eq_equivLoss {n : ℕ} [NeZero n] {G : Type*} [Fintype G] [AddGroup G]
    (e : ZMod n ≃+ G) (f : G → ℂ) :
    groupEquivLoss f = equivLoss n (fun k => f (e k)) := by
  unfold groupEquivLoss equivLoss
  have hcard : Fintype.card G = n := by
    rw [← Fintype.card_congr e.toEquiv, ZMod.card]
  rw [hcard]
  congr 1
  rw [← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun y _ => ?_
  change ‖f (e x + e y) - f (e x) * f (e y)‖ ^ 2 = ‖f (e (x + y)) - f (e x) * f (e y)‖ ^ 2
  rw [map_add]

theorem groupEquivLoss_station_eq_zero {n : ℕ} [NeZero n] {G : Type*} [Fintype G] [AddGroup G]
    (e : ZMod n ≃+ G) (r : ZMod n) :
    groupEquivLoss (groupCharStation e r) = 0 := by
  rw [groupEquivLoss_eq_equivLoss e]
  have hfun : (fun k : ZMod n => groupCharStation e r (e k)) = charStation n r := by
    funext k; exact groupCharStation_apply_equiv e r k
  rw [hfun]
  exact equivLoss_charStation_eq_zero n r

/-- Transported continuous mountain-pass barrier on any cyclic group `G` (`e : ZMod n ≃+ G`). -/
theorem group_continuous_path_hits_energy_barrier {n : ℕ} [NeZero n]
    {G : Type*} [Fintype G] [AddGroup G] (e : ZMod n ≃+ G)
    (γ : ℝ → (G → ℂ))
    (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P : G, ‖γ t P‖ = 1)
    {r₀ r₁ : ZMod n} (hne : r₀ ≠ r₁)
    (h0 : γ 0 = groupCharStation e r₀) (h1 : γ 1 = groupCharStation e r₁) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      2 - Real.sqrt 2 ≤ groupEquivLoss (γ t) ∧
      (585 : ℝ) / 1000 < groupEquivLoss (γ t) ∧
      (58 : ℝ) / 100 < groupEquivLoss (γ t) := by
  let γ' : ℝ → (ZMod n → ℂ) := fun t k => γ t (e k)
  have hcont' : ContinuousOn γ' (Set.Icc (0 : ℝ) 1) :=
    continuousOn_pi.mpr fun k => (continuous_apply (e k)).comp_continuousOn hcont
  have hunit' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : ZMod n, ‖γ' t k‖ = 1 :=
    fun t ht k => hunit t ht (e k)
  have h0' : γ' 0 = charStation n r₀ := by
    funext k; simp [γ', h0, groupCharStation_apply_equiv]
  have h1' : γ' 1 = charStation n r₁ := by
    funext k; simp [γ', h1, groupCharStation_apply_equiv]
  obtain ⟨t, ht, hbar1, hbar2, hbar3⟩ :=
    continuous_path_hits_energy_barrier n γ' hcont' hunit' hne h0' h1'
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · rwa [groupEquivLoss_eq_equivLoss e]
  · rwa [groupEquivLoss_eq_equivLoss e]
  · rwa [groupEquivLoss_eq_equivLoss e]

/-! ## Section 3 — Unconditional Exponential `CSQ` & Noisy-Gradient-Descent Lower Bounds -/

section ComplexCSQ

/-- An orthonormal family `{ψ_i}_{i ∈ I}` in normalized `L²(X, ℂ)`. -/
def IsOrthonormalFamily {X I : Type*} [Fintype X] [DecidableEq I] (ψ : I → X → ℂ) : Prop :=
  ∀ i j : I, innerL2 (ψ i) (ψ j) = if i = j then 1 else 0

theorem charStation_isOrthonormal (n : ℕ) [NeZero n] :
    IsOrthonormalFamily (charStation n) := by
  intro r s
  unfold innerL2
  rw [ZMod.card]
  exact charStation_ortho n r s

theorem groupCharStation_isOrthonormal {n : ℕ} [NeZero n] {G : Type*} [Fintype G] [Add G]
    (e : ZMod n ≃+ G) :
    IsOrthonormalFamily (groupCharStation e) := by
  intro r s
  rw [← innerL2_comp_equiv e.toEquiv]
  change innerL2 (fun k : ZMod n => groupCharStation e r (e k))
    (fun k : ZMod n => groupCharStation e s (e k)) = _
  have hf : (fun k : ZMod n => groupCharStation e r (e k)) = charStation n r :=
    funext fun k => groupCharStation_apply_equiv e r k
  have hg : (fun k : ZMod n => groupCharStation e s (e k)) = charStation n s :=
    funext fun k => groupCharStation_apply_equiv e s k
  rw [hf, hg]
  exact charStation_isOrthonormal n r s

/-- **Theorem 3.1 — Exact Finite Bessel's Inequality (`bessel_sum_sq_le`):**
For ANY finite orthonormal family `{ψ_i}_{i ∈ I}` on `X`, ANY finite index subset `S : Finset I`,
and ANY probe `φ : X → ℂ`:
`∑ i ∈ S, ‖innerL2 φ (ψ i)‖² ≤ normSqL2 φ`. -/
theorem bessel_sum_sq_le {X I : Type*} [Fintype X] [DecidableEq I]
    (S : Finset I) (ψ : I → X → ℂ) (hψ : IsOrthonormalFamily ψ) (φ : X → ℂ) :
    ∑ i ∈ S, ‖innerL2 φ (ψ i)‖ ^ 2 ≤ normSqL2 φ := by
  let c : I → ℂ := fun i => innerL2 φ (ψ i)
  let r : X → ℂ := fun x => φ x - ∑ i ∈ S, c i * ψ i x
  have hr_nonneg : 0 ≤ normSqL2 r := normSqL2_nonneg r
  have hdiag :
      innerL2 (fun x => ∑ i ∈ S, c i * ψ i x) (fun x => ∑ j ∈ S, c j * ψ j x) =
      ∑ i ∈ S, c i * star (c i) := by
    rw [innerL2_sum_left]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [innerL2_sum_right]
    have hinner : ∑ j ∈ S, star (c j) * innerL2 (ψ i) (ψ j) = star (c i) := by
      have hsub : ∀ j ∈ S, star (c j) * innerL2 (ψ i) (ψ j) =
          if i = j then star (c j) else 0 := by
        intro j _
        rw [hψ i j]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hsub]
      simp [hi]
    rw [hinner]
  have hcross1 :
      innerL2 φ (fun x => ∑ j ∈ S, c j * ψ j x) = ∑ j ∈ S, star (c j) * c j := by
    rw [innerL2_sum_right]
  have hcross2 :
      innerL2 (fun x => ∑ i ∈ S, c i * ψ i x) φ = ∑ i ∈ S, c i * star (c i) := by
    rw [innerL2_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [innerL2_conj_symm]
  have hrr : innerL2 r r = innerL2 φ φ - ∑ i ∈ S, c i * star (c i) := by
    change innerL2 (fun x => φ x - ∑ i ∈ S, c i * ψ i x)
      (fun x => φ x - ∑ j ∈ S, c j * ψ j x) = _
    rw [innerL2_sub_left, innerL2_sub_right, innerL2_sub_right, hcross1, hcross2, hdiag]
    have hcomm : (∑ j ∈ S, star (c j) * c j) = ∑ i ∈ S, c i * star (c i) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    ring
  have hre := congrArg Complex.re hrr
  rw [innerL2_self_re, Complex.sub_re, innerL2_self_re] at hre
  have hsum_re : (∑ i ∈ S, c i * star (c i)).re = ∑ i ∈ S, ‖c i‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [complex_mul_star_eq_norm_sq, Complex.ofReal_re]
  rw [hsum_re] at hre
  linarith

/-- A Correlational Statistical Query (`CSQ`) probe `φ : X → ℂ` with normalized `L²` norm `≤ 1`. -/
structure CSQQuery (X : Type*) [Fintype X] where
  probe : X → ℂ
  normSq_le_one : normSqL2 probe ≤ 1

/-- Construct a `CSQQuery` from any pointwise bounded probe `∀ x, ‖φ x‖ ≤ 1` (covering every
unit-circle `S¹` neural predictor and every `±1` Boolean predicate). -/
def CSQQuery.ofBounded {X : Type*} [Fintype X] [Nonempty X]
    (φ : X → ℂ) (hφ : ∀ x, ‖φ x‖ ≤ 1) : CSQQuery X :=
  ⟨φ, normSqL2_le_one_of_bounded hφ⟩

/-- The concepts in `S` whose correlation with probe `φ` meets or exceeds threshold `τ`. -/
noncomputable def csqHits {X I : Type*} [Fintype X]
    (S : Finset I) (ψ : I → X → ℂ) (φ : CSQQuery X) (τ : ℝ) : Finset I := by
  classical
  exact S.filter fun i => τ ≤ ‖innerL2 φ.probe (ψ i)‖

/-- **Theorem 3.2 — Exact Single-Query Elimination Ceiling (`csq_single_query_hits_le`):**
For ANY orthonormal family `{ψ_i}`, ANY `CSQ` probe `φ`, and ANY tolerance `τ > 0`:
1. `τ² * |(csqHits S ψ φ τ)| ≤ 1`,
2. `|(csqHits S ψ φ τ)| ≤ 1 / τ²`. -/
theorem csq_single_query_hits_le {X I : Type*} [Fintype X] [DecidableEq I]
    (S : Finset I) (ψ : I → X → ℂ) (hψ : IsOrthonormalFamily ψ)
    (φ : CSQQuery X) {τ : ℝ} (hτ : 0 < τ) :
    τ ^ 2 * ((csqHits S ψ φ τ).card : ℝ) ≤ 1 ∧
      ((csqHits S ψ φ τ).card : ℝ) ≤ 1 / τ ^ 2 := by
  classical
  have hmem_hit : ∀ i, i ∈ csqHits S ψ φ τ ↔ i ∈ S ∧ τ ≤ ‖innerL2 φ.probe (ψ i)‖ := by
    intro i; unfold csqHits; simp
  have hsub_hit : csqHits S ψ φ τ ⊆ S := fun i hi => (hmem_hit i).mp hi |>.1
  have h1 : τ ^ 2 * ((csqHits S ψ φ τ).card : ℝ) ≤ 1 := by
    calc τ ^ 2 * ((csqHits S ψ φ τ).card : ℝ)
        = ∑ _i ∈ csqHits S ψ φ τ, τ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ csqHits S ψ φ τ, ‖innerL2 φ.probe (ψ i)‖ ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hge : τ ≤ ‖innerL2 φ.probe (ψ i)‖ := ((hmem_hit i).mp hi).2
          nlinarith
      _ ≤ ∑ i ∈ S, ‖innerL2 φ.probe (ψ i)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_hit (fun _ _ _ => sq_nonneg _)
      _ ≤ normSqL2 φ.probe := bessel_sum_sq_le S ψ hψ φ.probe
      _ ≤ 1 := φ.normSq_le_one
  refine ⟨h1, ?_⟩
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  rw [le_div_iff₀ hτ2]
  linarith

/-- Validity of a `τ`-tolerance Correlational Statistical Query oracle for target concept `c`. -/
def IsValidCSQOracle {X : Type*} [Fintype X] (c : X → ℂ) (τ : ℝ) (O : CSQQuery X → ℂ) : Prop :=
  ∀ φ : CSQQuery X, ‖O φ - innerL2 φ.probe c‖ ≤ τ

/-- The exact adversarial `τ`-tolerance `CSQ` oracle for concept `c`: returns `0` whenever
`‖⟨φ, c⟩‖ < τ`, and the exact correlation `⟨φ, c⟩` otherwise. -/
noncomputable def adversarialOracle {X : Type*} [Fintype X] (c : X → ℂ) (τ : ℝ) :
    CSQQuery X → ℂ := by
  classical
  exact fun φ => if ‖innerL2 φ.probe c‖ < τ then 0 else innerL2 φ.probe c

theorem adversarialOracle_isValid {X : Type*} [Fintype X] (c : X → ℂ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsValidCSQOracle c τ (adversarialOracle c τ) := by
  classical
  intro φ
  unfold adversarialOracle
  split_ifs with h
  · simp only [zero_sub, norm_neg]
    exact le_of_lt h
  · simpa using hτ

/-- Constant-zero oracle transcript (`O φ = 0` for every query). -/
def zeroOracle {X : Type*} [Fintype X] : CSQQuery X → ℂ := fun _ => 0

/-- An arbitrary adaptive `q`-query Correlational Statistical Query (`CSQ`) learner
(modeling any adaptive noisy gradient-descent / SGD / Adam / neural learner making at most `q`
correlational probes and outputting a result in `Out`). -/
inductive CSQTree (X Out : Type*) [Fintype X] : ℕ → Type _
  | leaf (out : Out) : CSQTree X Out 0
  | query {q : ℕ} (φ : CSQQuery X) (next : ℂ → CSQTree X Out q) : CSQTree X Out (q + 1)

/-- Evaluate an adaptive `CSQ` learner against an oracle `O`. -/
def CSQTree.eval {X Out : Type*} [Fintype X] (O : CSQQuery X → ℂ) :
    ∀ {q : ℕ}, CSQTree X Out q → Out
  | _, .leaf out => out
  | _, .query φ next => (next (O φ)).eval O

/-- The exact sequence of `q` queries made by `T` along the all-zero adversarial transcript. -/
def CSQTree.zeroPathQueries {X Out : Type*} [Fintype X] :
    ∀ {q : ℕ}, CSQTree X Out q → List (CSQQuery X)
  | _, .leaf _ => []
  | _, .query φ next => φ :: (next 0).zeroPathQueries

theorem CSQTree.zeroPathQueries_length {X Out : Type*} [Fintype X] :
    ∀ {q : ℕ} (T : CSQTree X Out q), T.zeroPathQueries.length = q
  | _, .leaf _ => rfl
  | _, .query _ next => by
      simp [CSQTree.zeroPathQueries, CSQTree.zeroPathQueries_length (next 0)]

/-- Concepts in `S` whose correlation stays strictly below `τ` on every query in list `L`. -/
noncomputable def csqSurvivorsList {X I : Type*} [Fintype X]
    (S : Finset I) (ψ : I → X → ℂ) (τ : ℝ) (L : List (CSQQuery X)) : Finset I := by
  classical
  exact S.filter fun s => ∀ φ ∈ L, ‖innerL2 φ.probe (ψ s)‖ < τ

/-- Concepts in `S` whose correlation stays strictly below `τ` on EVERY query along the
all-zero transcript of `T` (hence receiving the exact all-zero transcript!). -/
noncomputable def csqSurvivors {X I Out : Type*} [Fintype X] {q : ℕ}
    (S : Finset I) (ψ : I → X → ℂ) (τ : ℝ) (T : CSQTree X Out q) : Finset I :=
  csqSurvivorsList S ψ τ T.zeroPathQueries

theorem eval_adversarialOracle_eq_zero_of_all_lt {X Out : Type*} [Fintype X]
    (c : X → ℂ) (τ : ℝ) :
    ∀ {q : ℕ} (T : CSQTree X Out q),
      (∀ φ ∈ T.zeroPathQueries, ‖innerL2 φ.probe c‖ < τ) →
      T.eval (adversarialOracle c τ) = T.eval zeroOracle
  | _, .leaf _, _ => rfl
  | _, .query φ next, hall => by
      have hφ : ‖innerL2 φ.probe c‖ < τ := hall φ (List.mem_cons_self ..)
      have hO : adversarialOracle c τ φ = 0 := by
        classical
        unfold adversarialOracle
        simp [hφ]
      change (next (adversarialOracle c τ φ)).eval (adversarialOracle c τ) =
        (next 0).eval zeroOracle
      rw [hO]
      exact eval_adversarialOracle_eq_zero_of_all_lt c τ (next 0)
        fun ψ' hψ' => hall ψ' (List.mem_cons_of_mem φ hψ')

theorem eval_adversarialOracle_eq_zero_of_mem_survivors {X I Out : Type*} [Fintype X] {q : ℕ}
    (S : Finset I) (ψ : I → X → ℂ) (τ : ℝ) (T : CSQTree X Out q)
    {s : I} (hs : s ∈ csqSurvivors S ψ τ T) :
    T.eval (adversarialOracle (ψ s) τ) = T.eval zeroOracle := by
  classical
  unfold csqSurvivors csqSurvivorsList at hs
  exact eval_adversarialOracle_eq_zero_of_all_lt (ψ s) τ T (Finset.mem_filter.mp hs).2

private theorem card_sdiff_survivors_le_sum_hits {X I : Type*} [Fintype X] [DecidableEq I]
    (S : Finset I) (ψ : I → X → ℂ) (τ : ℝ) (L : List (CSQQuery X)) :
    (S \ csqSurvivorsList S ψ τ L).card ≤
      (L.map fun φ => (csqHits S ψ φ τ).card).sum := by
  classical
  induction L with
  | nil =>
    have hnil : csqSurvivorsList S ψ τ [] = S := by
      ext s; unfold csqSurvivorsList; simp
    rw [hnil, Finset.sdiff_self]
    simp
  | cons φ rest ih =>
    have hsub :
        (S \ csqSurvivorsList S ψ τ (φ :: rest)) ⊆
        csqHits S ψ φ τ ∪ (S \ csqSurvivorsList S ψ τ rest) := by
      intro s hs
      rw [Finset.mem_sdiff] at hs
      rcases hs with ⟨hsS, hnot⟩
      unfold csqSurvivorsList at hnot
      rw [Finset.mem_filter] at hnot
      rw [Finset.mem_union]
      by_cases hφ : τ ≤ ‖innerL2 φ.probe (ψ s)‖
      · left
        unfold csqHits
        simp [hsS, hφ]
      · right
        rw [Finset.mem_sdiff]
        refine ⟨hsS, fun hrest => hnot ⟨hsS, ?_⟩⟩
        unfold csqSurvivorsList at hrest
        rw [Finset.mem_filter] at hrest
        intro φ' hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact lt_of_not_ge hφ
        · exact hrest.2 φ' hmem'
    calc (S \ csqSurvivorsList S ψ τ (φ :: rest)).card
        ≤ (csqHits S ψ φ τ ∪ (S \ csqSurvivorsList S ψ τ rest)).card :=
          Finset.card_le_card hsub
      _ ≤ (csqHits S ψ φ τ).card + (S \ csqSurvivorsList S ψ τ rest).card :=
          Finset.card_union_le _ _
      _ ≤ (csqHits S ψ φ τ).card + (rest.map fun φ' => (csqHits S ψ φ' τ).card).sum :=
          Nat.add_le_add_left ih _
      _ = ((φ :: rest).map fun φ' => (csqHits S ψ φ' τ).card).sum := rfl

/-- Exact survivor count floor after `q` adaptive `CSQ` queries:
`τ² * |S| - q ≤ τ² * |csqSurvivors S ψ τ T|` (equivalently `|S| - q / τ² ≤ |Surv|`). -/
theorem csqSurvivors_card_ge {X I Out : Type*} [Fintype X] [DecidableEq I] {q : ℕ}
    (S : Finset I) (ψ : I → X → ℂ) (hψ : IsOrthonormalFamily ψ)
    {τ : ℝ} (hτ : 0 < τ) (T : CSQTree X Out q) :
    τ ^ 2 * (S.card : ℝ) - (q : ℝ) ≤ τ ^ 2 * ((csqSurvivors S ψ τ T).card : ℝ) := by
  classical
  have hsub_surv : csqSurvivors S ψ τ T ⊆ S := by
    intro s hs; unfold csqSurvivors csqSurvivorsList at hs; exact (Finset.mem_filter.mp hs).1
  have hcard_sdiff : (S \ csqSurvivors S ψ τ T).card = S.card - (csqSurvivors S ψ τ T).card :=
    Finset.card_sdiff_of_subset hsub_surv
  have hle_sum : (S \ csqSurvivors S ψ τ T).card ≤
      (T.zeroPathQueries.map fun φ => (csqHits S ψ φ τ).card).sum :=
    card_sdiff_survivors_le_sum_hits S ψ τ T.zeroPathQueries
  have hsum_bound : ∀ L : List (CSQQuery X),
      τ ^ 2 * ((L.map fun φ => (csqHits S ψ φ τ).card).sum : ℝ) ≤ (L.length : ℝ) := by
    intro L
    induction L with
    | nil => simp
    | cons φ rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hsingle := (csq_single_query_hits_le S ψ hψ φ hτ).1
      linarith
  have h1 : τ ^ 2 * ((S \ csqSurvivors S ψ τ T).card : ℝ) ≤ (q : ℝ) := by
    calc τ ^ 2 * ((S \ csqSurvivors S ψ τ T).card : ℝ)
        ≤ τ ^ 2 * ((T.zeroPathQueries.map fun φ => (csqHits S ψ φ τ).card).sum : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hle_sum) (sq_nonneg τ)
      _ ≤ (T.zeroPathQueries.length : ℝ) := hsum_bound T.zeroPathQueries
      _ = (q : ℝ) := by rw [T.zeroPathQueries_length]
  have hcard_le : (csqSurvivors S ψ τ T).card ≤ S.card := Finset.card_le_card hsub_surv
  have hcast : ((S \ csqSurvivors S ψ τ T).card : ℝ) =
      (S.card : ℝ) - ((csqSurvivors S ψ τ T).card : ℝ) := by
    rw [hcard_sdiff, Nat.cast_sub hcard_le]
  rw [hcast] at h1
  linarith

/-- **Theorem 3.3 — Master Adaptive `CSQ` Adversarial-Oracle Lower Bound
(`adaptive_csq_query_lower_bound`):**
For ANY orthonormal concept family `{ψ_i}_{i ∈ I}` on `X`, ANY finite concept class `S` with
`|S| ≥ 2`, ANY tolerance `τ > 0`, and ANY adaptive `q`-query `CSQ` learner `T : CSQTree X Out q`
satisfying `(q : ℝ) + 1 < (S.card : ℝ) * τ ^ 2`:
1. At least `2` (in fact `≥ |S| - q / τ²`) distinct concepts survive the all-zero transcript,
2. There exist distinct `s₁, s₂ ∈ S` (`s₁ ≠ s₂`) whose valid `τ`-tolerance `CSQ` oracles produce
   the **exact same output** `T.eval (adversarialOracle (ψ s₁) τ) = T.eval (adversarialOracle (ψ s₂) τ)`. -/
theorem adaptive_csq_query_lower_bound {X I Out : Type*} [Fintype X] [DecidableEq I] {q : ℕ}
    (S : Finset I) (hS2 : 2 ≤ S.card)
    (ψ : I → X → ℂ) (hψ : IsOrthonormalFamily ψ)
    {τ : ℝ} (hτ : 0 < τ) (T : CSQTree X Out q)
    (hq : (q : ℝ) + 1 < (S.card : ℝ) * τ ^ 2) :
    2 ≤ (csqSurvivors S ψ τ T).card ∧
    ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
      IsValidCSQOracle (ψ s₁) τ (adversarialOracle (ψ s₁) τ) ∧
      IsValidCSQOracle (ψ s₂) τ (adversarialOracle (ψ s₂) τ) ∧
      T.eval (adversarialOracle (ψ s₁) τ) = T.eval (adversarialOracle (ψ s₂) τ) := by
  classical
  have hsurv_ge2 : 2 ≤ (csqSurvivors S ψ τ T).card := by
    by_cases hτ1 : τ ≤ 1
    · have hτ2_le : τ ^ 2 ≤ 1 := by nlinarith
      have hge := csqSurvivors_card_ge S ψ hψ hτ T
      have hgt : τ ^ 2 < τ ^ 2 * ((csqSurvivors S ψ τ T).card : ℝ) := by linarith
      have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ
      have h1lt : (1 : ℝ) < ((csqSurvivors S ψ τ T).card : ℝ) := by
        nlinarith
      have h1lt_nat : 1 < (csqSurvivors S ψ τ T).card := by exact_mod_cast h1lt
      omega
    · push Not at hτ1
      have hall : csqSurvivors S ψ τ T = S := by
        ext s
        unfold csqSurvivors csqSurvivorsList
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _ φ _
        have hbes := bessel_sum_sq_le ({s} : Finset I) ψ hψ φ.probe
        rw [Finset.sum_singleton] at hbes
        have hle1 : ‖innerL2 φ.probe (ψ s)‖ ^ 2 ≤ 1 := le_trans hbes φ.normSq_le_one
        have hnorm_le1 : ‖innerL2 φ.probe (ψ s)‖ ≤ 1 := by
          nlinarith [norm_nonneg (innerL2 φ.probe (ψ s))]
        linarith
      rw [hall]
      exact hS2
  have hgt1 : 1 < (csqSurvivors S ψ τ T).card := by omega
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp hgt1
  have hs₁S : s₁ ∈ S := by
    unfold csqSurvivors csqSurvivorsList at hs₁; exact (Finset.mem_filter.mp hs₁).1
  have hs₂S : s₂ ∈ S := by
    unfold csqSurvivors csqSurvivorsList at hs₂; exact (Finset.mem_filter.mp hs₂).1
  refine ⟨hsurv_ge2, s₁, hs₁S, s₂, hs₂S, hne,
    adversarialOracle_isValid (ψ s₁) hτ.le,
    adversarialOracle_isValid (ψ s₂) hτ.le, ?_⟩
  rw [eval_adversarialOracle_eq_zero_of_mem_survivors S ψ τ T hs₁,
    eval_adversarialOracle_eq_zero_of_mem_survivors S ψ τ T hs₂]

/-- **Corollary 3.3A — Adaptive `CSQ` Exact Identification Impossibility
(`adaptive_csq_identification_failure`):**
If `(q : ℝ) + 1 < (S.card : ℝ) * τ ^ 2` (`2 ≤ S.card`), NO adaptive `q`-query `CSQ` learner can
correctly identify the target concept index across `S` against valid `τ`-tolerance oracles. -/
theorem adaptive_csq_identification_failure {X I : Type*} [Fintype X] [DecidableEq I] {q : ℕ}
    (S : Finset I) (hS2 : 2 ≤ S.card)
    (ψ : I → X → ℂ) (hψ : IsOrthonormalFamily ψ)
    {τ : ℝ} (hτ : 0 < τ) (T : CSQTree X I q)
    (hq : (q : ℝ) + 1 < (S.card : ℝ) * τ ^ 2) :
    ∃ s ∈ S,
      IsValidCSQOracle (ψ s) τ (adversarialOracle (ψ s) τ) ∧
      T.eval (adversarialOracle (ψ s) τ) ≠ s := by
  obtain ⟨_, s₁, hs₁, s₂, hs₂, hne, hv₁, hv₂, heq⟩ :=
    adaptive_csq_query_lower_bound S hS2 ψ hψ hτ T hq
  by_cases h1 : T.eval (adversarialOracle (ψ s₁) τ) = s₁
  · refine ⟨s₂, hs₂, hv₂, ?_⟩
    rw [← heq, h1]
    exact hne
  · exact ⟨s₁, hs₁, hv₁, h1⟩

private theorem sq_sum_le_card_mul_sum_sq_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcross : ∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, 2 * f i * f j = 2 * f i * ∑ j ∈ s, f j :=
      fun i _ => (Finset.mul_sum s f (2 * f i)).symm
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hcross, ← Finset.mul_sum]
    ring
  linarith

/-- **Theorem 3.4 — Sharp Adaptive `CSQ` Squared-`L²` Error Floor
(`adaptive_csq_L2_error_lower_bound`):**
For ANY adaptive `q`-query `CSQ` learner `T : CSQTree X (X → ℂ) q` outputting an arbitrary
hypothesis `h : X → ℂ`:
1. The sum of squared `L²` errors across the surviving concepts `K := csqSurvivors S ψ τ T` is
   at least `|K| - 1` (average squared `L²` error `≥ 1 - 1 / |K|`),
2. Whenever `2 ≤ S.card` and `(q : ℝ) + 1 < (S.card : ℝ) * τ ^ 2`, there exists a target concept
   `s ∈ S` with a valid `τ`-tolerance oracle on which `T` incurs macroscopic squared `L²` error
   `1 / 2 ≤ normSqL2 (fun x => h x - ψ s x)` (in fact `1 - 1 / |K| ≤ ...`)! -/
theorem adaptive_csq_L2_error_lower_bound {X I : Type*} [Fintype X] [DecidableEq I] {q : ℕ}
    (S : Finset I) (hS2 : 2 ≤ S.card)
    (ψ : I → X → ℂ) (hψ : IsOrthonormalFamily ψ)
    {τ : ℝ} (hτ : 0 < τ) (T : CSQTree X (X → ℂ) q)
    (hq : (q : ℝ) + 1 < (S.card : ℝ) * τ ^ 2) :
    let K := csqSurvivors S ψ τ T
    ((K.card : ℝ) - 1 ≤
      ∑ s ∈ K, normSqL2 (fun x => T.eval (adversarialOracle (ψ s) τ) x - ψ s x)) ∧
    ∃ s ∈ S,
      IsValidCSQOracle (ψ s) τ (adversarialOracle (ψ s) τ) ∧
      (1 : ℝ) / 2 ≤ normSqL2 (fun x => T.eval (adversarialOracle (ψ s) τ) x - ψ s x) := by
  classical
  dsimp only
  set K := csqSurvivors S ψ τ T
  set h : X → ℂ := T.eval zeroOracle
  have hK2 : 2 ≤ K.card := (adaptive_csq_query_lower_bound S hS2 ψ hψ hτ T hq).1
  have hunit_ψ : ∀ s : I, normSqL2 (ψ s) = 1 := by
    intro s
    have hs := hψ s s
    simp only [↓reduceIte, innerL2_self] at hs
    exact_mod_cast hs
  have hsum_eq :
      (∑ s ∈ K, normSqL2 (fun x => T.eval (adversarialOracle (ψ s) τ) x - ψ s x)) =
      (K.card : ℝ) * normSqL2 h + (K.card : ℝ) -
        2 * ∑ s ∈ K, (innerL2 h (ψ s)).re := by
    have h1 : ∀ s ∈ K,
        normSqL2 (fun x => T.eval (adversarialOracle (ψ s) τ) x - ψ s x) =
        normSqL2 h + 1 - 2 * (innerL2 h (ψ s)).re := by
      intro s hs
      rw [eval_adversarialOracle_eq_zero_of_mem_survivors S ψ τ T hs,
        normSqL2_sub_eq, hunit_ψ s]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum]
  have hcs :
      (∑ s ∈ K, (innerL2 h (ψ s)).re) ^ 2 ≤
        (K.card : ℝ) * ∑ s ∈ K, ‖innerL2 h (ψ s)‖ ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq_aux K (fun s => (innerL2 h (ψ s)).re)
    have h2 : ∑ s ∈ K, ((innerL2 h (ψ s)).re) ^ 2 ≤ ∑ s ∈ K, ‖innerL2 h (ψ s)‖ ^ 2 :=
      Finset.sum_le_sum fun s _ => by
        have habs : |(innerL2 h (ψ s)).re| ≤ ‖innerL2 h (ψ s)‖ := Complex.abs_re_le_norm _
        have hsq : |(innerL2 h (ψ s)).re| ^ 2 = ((innerL2 h (ψ s)).re) ^ 2 := sq_abs _
        nlinarith [norm_nonneg (innerL2 h (ψ s)), abs_nonneg (innerL2 h (ψ s)).re]
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hbes : ∑ s ∈ K, ‖innerL2 h (ψ s)‖ ^ 2 ≤ normSqL2 h :=
    bessel_sum_sq_le K ψ hψ h
  have hB2 : (∑ s ∈ K, (innerL2 h (ψ s)).re) ^ 2 ≤ (K.card : ℝ) * normSqL2 h :=
    le_trans hcs (mul_le_mul_of_nonneg_left hbes (Nat.cast_nonneg _))
  have h2B : 2 * ∑ s ∈ K, (innerL2 h (ψ s)).re ≤ (K.card : ℝ) * normSqL2 h + 1 := by
    nlinarith [sq_nonneg ((K.card : ℝ) * normSqL2 h - 1),
      sq_nonneg (2 * ∑ s ∈ K, (innerL2 h (ψ s)).re - ((K.card : ℝ) * normSqL2 h + 1))]
  have hsum_ge : (K.card : ℝ) - 1 ≤
      ∑ s ∈ K, normSqL2 (fun x => T.eval (adversarialOracle (ψ s) τ) x - ψ s x) := by
    rw [hsum_eq]
    linarith
  refine ⟨hsum_ge, ?_⟩
  by_contra hnone
  push Not at hnone
  have hlt_all : ∀ s ∈ K,
      normSqL2 (fun x => T.eval (adversarialOracle (ψ s) τ) x - ψ s x) < (1 : ℝ) / 2 := by
    intro s hs
    have hsS : s ∈ S := by
      dsimp only [K] at hs
      unfold csqSurvivors csqSurvivorsList at hs
      exact (Finset.mem_filter.mp hs).1
    exact hnone s hsS (adversarialOracle_isValid (ψ s) hτ.le)
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_lt :
      (∑ s ∈ K, normSqL2 (fun x => T.eval (adversarialOracle (ψ s) τ) x - ψ s x)) <
      ∑ _s ∈ K, ((1 : ℝ) / 2) :=
    Finset.sum_lt_sum_of_nonempty hKne hlt_all
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum_lt
  have hK2r : (2 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hK2
  linarith

/-! ### Group-Equivariance Oracle Invariance (Unlimited Unlabeled Group-Law Checks Give Zero Bits) -/

/-- Exact pointwise group-addition consistency defect `ψ(P + Q) - ψ(P) · ψ(Q)` on `G × G`. -/
def groupLawDefect {G : Type*} [Add G] (f : G → ℂ) (PQ : G × G) : ℂ :=
  f (PQ.1 + PQ.2) - f PQ.1 * f PQ.2

/-- **Theorem 3.5 — Group-Equivariance Oracle Invariance (`group_law_oracle_gives_zero_csq_distinction`):**
Across ALL `n` radio stations `groupCharStation e r` (`r : ZMod n`) on ANY cyclic group `G`
(`e : ZMod n ≃+ G`), EVERY group-addition consistency check — pointwise pair defect, weighted
pair defect `∑ W(P, Q) · (ψ(P+Q) - ψ(P)ψ(Q))`, and full `groupEquivLoss` — evaluates identically
to **`0`**, independent of `r`! Unlimited unlabeled group-law supervision therefore eliminates
**zero** stations out of `n`. -/
theorem group_law_oracle_gives_zero_csq_distinction {n : ℕ} [NeZero n]
    {G : Type*} [Fintype G] [AddGroup G] (e : ZMod n ≃+ G) (r : ZMod n) :
    (∀ P Q : G, groupCharStation e r (P + Q) = groupCharStation e r P * groupCharStation e r Q) ∧
    (groupLawDefect (groupCharStation e r) = fun _ => 0) ∧
    (∀ W : G × G → ℂ,
      ∑ P : G, ∑ Q : G, W (P, Q) * groupLawDefect (groupCharStation e r) (P, Q) = 0) ∧
    groupEquivLoss (groupCharStation e r) = 0 := by
  have hadd : ∀ P Q : G,
      groupCharStation e r (P + Q) = groupCharStation e r P * groupCharStation e r Q :=
    groupCharStation_add e r
  have hdef : groupLawDefect (groupCharStation e r) = fun _ => 0 := by
    funext PQ
    unfold groupLawDefect
    rw [hadd PQ.1 PQ.2, sub_self]
  refine ⟨hadd, hdef, ?_, groupEquivLoss_station_eq_zero e r⟩
  intro W
  simp [hdef]

/-- An augmented adaptive learner that may interleave `q` adaptive `CSQ` queries with
**unlimited** arbitrary exact queries to the group-law defect functional
`PQ ↦ ψ(P + Q) - ψ(P) · ψ(Q)`. -/
inductive CSQWithGroupLawTree (G Out : Type*) [Fintype G] : ℕ → Type _
  | leaf (out : Out) : CSQWithGroupLawTree G Out 0
  | csqQuery {q : ℕ} (φ : CSQQuery G) (next : ℂ → CSQWithGroupLawTree G Out q) :
      CSQWithGroupLawTree G Out (q + 1)
  | groupLawQuery {q : ℕ} {Ans : Type} (functional : (G × G → ℂ) → Ans)
      (next : Ans → CSQWithGroupLawTree G Out q) :
      CSQWithGroupLawTree G Out q

/-- Evaluate an augmented `CSQ + Unlimited Group-Law` learner against `(O, defectFn)`. -/
def CSQWithGroupLawTree.eval {G Out : Type*} [Fintype G]
    (O : CSQQuery G → ℂ) (defectFn : G × G → ℂ) :
    ∀ {q : ℕ}, CSQWithGroupLawTree G Out q → Out
  | _, .leaf out => out
  | _, .csqQuery φ next => (next (O φ)).eval O defectFn
  | _, .groupLawQuery functional next => (next (functional defectFn)).eval O defectFn

/-- Collapse an augmented `CSQ + Unlimited Group-Law` learner to a pure `q`-query `CSQTree`
by answering every group-law query with the zero defect function `fun _ => 0`. -/
def CSQWithGroupLawTree.eraseGroupLaw {G Out : Type*} [Fintype G] :
    ∀ {q : ℕ}, CSQWithGroupLawTree G Out q → CSQTree G Out q
  | _, .leaf out => .leaf out
  | _, .csqQuery φ next => .query φ (fun a => (next a).eraseGroupLaw)
  | _, .groupLawQuery functional next => (next (functional (fun _ => 0))).eraseGroupLaw

/-- Exact reduction: on EVERY radio station `groupCharStation e r`, evaluating ANY
`CSQWithGroupLawTree` with unlimited group-law consistency queries gives the exact same output
as its pure `q`-query `CSQTree` erasure `T.eraseGroupLaw`! -/
theorem CSQWithGroupLawTree.eval_eq_eraseGroupLaw_on_station {n : ℕ} [NeZero n]
    {G Out : Type*} [Fintype G] [AddGroup G] (e : ZMod n ≃+ G)
    (r : ZMod n) (O : CSQQuery G → ℂ) :
    ∀ {q : ℕ} (T : CSQWithGroupLawTree G Out q),
      T.eval O (groupLawDefect (groupCharStation e r)) = T.eraseGroupLaw.eval O
  | _, .leaf _ => rfl
  | _, .csqQuery _ next =>
      CSQWithGroupLawTree.eval_eq_eraseGroupLaw_on_station e r O (next _)
  | _, .groupLawQuery functional next => by
      have hdef : groupLawDefect (groupCharStation e r) = fun _ => 0 :=
        (group_law_oracle_gives_zero_csq_distinction e r).2.1
      change (next (functional (groupLawDefect (groupCharStation e r)))).eval O
          (groupLawDefect (groupCharStation e r)) =
        (next (functional (fun _ => 0))).eraseGroupLaw.eval O
      rw [hdef]
      simpa [hdef] using
        CSQWithGroupLawTree.eval_eq_eraseGroupLaw_on_station e r O
          (next (functional (fun _ => 0)))

/-- **Master `CSQ + Unlimited Group-Law` Lower Bound on Any Cyclic Group `G` (`e : ZMod n ≃+ G`):**
If `2 ≤ n` and `(q : ℝ) + 1 < (n : ℝ) * τ ^ 2`, then even with UNLIMITED exact group-addition
consistency queries:
1. No `CSQWithGroupLawTree G (ZMod n) q` can identify all `n` stations against valid `τ`-tolerance
   `CSQ` oracles, and
2. No `CSQWithGroupLawTree G (G → ℂ) q` can approximate all `n` stations to squared `L²` error
   `< 1 / 2`. -/
theorem group_csqWithGroupLaw_lower_bound {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {G : Type*} [Fintype G] [AddGroup G] (e : ZMod n ≃+ G)
    {q : ℕ} {τ : ℝ} (hτ : 0 < τ) (hq : (q : ℝ) + 1 < (n : ℝ) * τ ^ 2) :
    (∀ T : CSQWithGroupLawTree G (ZMod n) q,
      ∃ r : ZMod n,
        IsValidCSQOracle (groupCharStation e r) τ (adversarialOracle (groupCharStation e r) τ) ∧
        T.eval (adversarialOracle (groupCharStation e r) τ)
          (groupLawDefect (groupCharStation e r)) ≠ r) ∧
    (∀ T : CSQWithGroupLawTree G (G → ℂ) q,
      ∃ r : ZMod n,
        IsValidCSQOracle (groupCharStation e r) τ (adversarialOracle (groupCharStation e r) τ) ∧
        (1 : ℝ) / 2 ≤ normSqL2 (fun P =>
          T.eval (adversarialOracle (groupCharStation e r) τ)
            (groupLawDefect (groupCharStation e r)) P - groupCharStation e r P)) := by
  have hS2 : 2 ≤ (Finset.univ : Finset (ZMod n)).card := by
    simpa [ZMod.card] using hn2
  have hq' : (q : ℝ) + 1 < ((Finset.univ : Finset (ZMod n)).card : ℝ) * τ ^ 2 := by
    simpa [ZMod.card] using hq
  have hortho := groupCharStation_isOrthonormal e
  constructor
  · intro T
    obtain ⟨r, _, hv, hne⟩ :=
      adaptive_csq_identification_failure Finset.univ hS2 (groupCharStation e) hortho hτ
        T.eraseGroupLaw hq'
    refine ⟨r, hv, ?_⟩
    rwa [CSQWithGroupLawTree.eval_eq_eraseGroupLaw_on_station]
  · intro T
    obtain ⟨r, _, hv, herr⟩ :=
      (adaptive_csq_L2_error_lower_bound Finset.univ hS2 (groupCharStation e) hortho hτ
        T.eraseGroupLaw hq').2
    refine ⟨r, hv, ?_⟩
    simpa only [CSQWithGroupLawTree.eval_eq_eraseGroupLaw_on_station] using herr

end ComplexCSQ

/-! ### Real-Valued `CSQ` Framework (for Real `±1` Boolean / Walsh–Hadamard Learners) -/

section RealCSQ

/-- Normalized real `L²` inner product `(1 / |X|) ∑_{x ∈ X} f(x) · g(x)`. -/
noncomputable def realInnerL2 {X : Type*} [Fintype X] (f g : X → ℝ) : ℝ :=
  (1 / (Fintype.card X : ℝ)) * ∑ x : X, f x * g x

/-- Normalized real squared `L²` norm `(1 / |X|) ∑_{x ∈ X} f(x)²`. -/
noncomputable def realNormSqL2 {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (1 / (Fintype.card X : ℝ)) * ∑ x : X, (f x) ^ 2

/-- Real orthonormal family `{ψ_i}_{i ∈ I}` in `L²(X, ℝ)`. -/
def IsRealOrthonormalFamily {X I : Type*} [Fintype X] [DecidableEq I] (ψ : I → X → ℝ) : Prop :=
  ∀ i j : I, realInnerL2 (ψ i) (ψ j) = if i = j then 1 else 0

private theorem innerL2_ofReal {X : Type*} [Fintype X] (f g : X → ℝ) :
    innerL2 (fun x => (f x : ℂ)) (fun x => (g x : ℂ)) = ((realInnerL2 f g : ℝ) : ℂ) := by
  unfold innerL2 realInnerL2
  simp only [Complex.star_def, Complex.conj_ofReal]
  push_cast
  rfl

private theorem normSqL2_ofReal {X : Type*} [Fintype X] (f : X → ℝ) :
    normSqL2 (fun x => (f x : ℂ)) = realNormSqL2 f := by
  unfold normSqL2 realNormSqL2
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem isRealOrthonormalFamily_toComplex {X I : Type*} [Fintype X] [DecidableEq I]
    {ψ : I → X → ℝ} (hψ : IsRealOrthonormalFamily ψ) :
    IsOrthonormalFamily (fun i x => (ψ i x : ℂ)) := by
  intro i j
  rw [innerL2_ofReal, hψ i j]
  split_ifs <;> simp

/-- Exact finite real Bessel's inequality: `∑ i ∈ S, (realInnerL2 φ (ψ i))² ≤ realNormSqL2 φ`. -/
theorem real_bessel_sum_sq_le {X I : Type*} [Fintype X] [DecidableEq I]
    (S : Finset I) (ψ : I → X → ℝ) (hψ : IsRealOrthonormalFamily ψ) (φ : X → ℝ) :
    ∑ i ∈ S, (realInnerL2 φ (ψ i)) ^ 2 ≤ realNormSqL2 φ := by
  have hb := bessel_sum_sq_le S (fun i x => (ψ i x : ℂ))
    (isRealOrthonormalFamily_toComplex hψ) (fun x => (φ x : ℂ))
  rw [normSqL2_ofReal] at hb
  have hsum : (∑ i ∈ S, ‖innerL2 (fun x => (φ x : ℂ)) (fun x => (ψ i x : ℂ))‖ ^ 2) =
      ∑ i ∈ S, (realInnerL2 φ (ψ i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [innerL2_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rwa [hsum] at hb

/-- A real-valued `CSQ` probe `φ : X → ℝ` with normalized `L²` norm `≤ 1` (covering all `±1`
Boolean predicates and all real-valued bounded loss gradients). -/
structure RealCSQQuery (X : Type*) [Fintype X] where
  probe : X → ℝ
  normSq_le_one : realNormSqL2 probe ≤ 1

/-- Construct a `RealCSQQuery` from any bounded real probe `∀ x, |φ x| ≤ 1` (e.g. `±1` Boolean). -/
def RealCSQQuery.ofBounded {X : Type*} [Fintype X] [Nonempty X]
    (φ : X → ℝ) (hφ : ∀ x, |φ x| ≤ 1) : RealCSQQuery X where
  probe := φ
  normSq_le_one := by
    rw [← normSqL2_ofReal]
    refine normSqL2_le_one_of_bounded fun x => ?_
    simpa [Complex.norm_real, Real.norm_eq_abs] using hφ x

/-- Lift a real `CSQ` probe into a complex `CSQ` probe without changing its `L²` norm. -/
def RealCSQQuery.toComplex {X : Type*} [Fintype X] (φ : RealCSQQuery X) : CSQQuery X where
  probe := fun x => (φ.probe x : ℂ)
  normSq_le_one := by rw [normSqL2_ofReal]; exact φ.normSq_le_one

/-- Validity of a real-valued `τ`-tolerance `CSQ` oracle for target concept `c : X → ℝ`. -/
def IsValidRealCSQOracle {X : Type*} [Fintype X] (c : X → ℝ) (τ : ℝ)
    (O : RealCSQQuery X → ℝ) : Prop :=
  ∀ φ : RealCSQQuery X, |O φ - realInnerL2 φ.probe c| ≤ τ

/-- Exact real adversarial `τ`-tolerance `CSQ` oracle for concept `c : X → ℝ`. -/
noncomputable def realAdversarialOracle {X : Type*} [Fintype X] (c : X → ℝ) (τ : ℝ) :
    RealCSQQuery X → ℝ := by
  classical
  exact fun φ => if |realInnerL2 φ.probe c| < τ then 0 else realInnerL2 φ.probe c

theorem realAdversarialOracle_isValid {X : Type*} [Fintype X] (c : X → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsValidRealCSQOracle c τ (realAdversarialOracle c τ) := by
  classical
  intro φ
  unfold realAdversarialOracle
  split_ifs with h
  · simp only [zero_sub, abs_neg]
    exact le_of_lt h
  · simpa using hτ

/-- An arbitrary adaptive `q`-query real-valued `CSQ` learner (`±1` / real SGD probes). -/
inductive RealCSQTree (X Out : Type*) [Fintype X] : ℕ → Type _
  | leaf (out : Out) : RealCSQTree X Out 0
  | query {q : ℕ} (φ : RealCSQQuery X) (next : ℝ → RealCSQTree X Out q) : RealCSQTree X Out (q + 1)

def RealCSQTree.eval {X Out : Type*} [Fintype X] (O : RealCSQQuery X → ℝ) :
    ∀ {q : ℕ}, RealCSQTree X Out q → Out
  | _, .leaf out => out
  | _, .query φ next => (next (O φ)).eval O

/-- Lift a real adaptive `CSQ` learner to a complex `CSQTree` preserving exact evaluation. -/
def RealCSQTree.toComplex {X Out : Type*} [Fintype X] :
    ∀ {q : ℕ}, RealCSQTree X Out q → CSQTree X Out q
  | _, .leaf out => .leaf out
  | _, .query φ next => .query φ.toComplex (fun z => (next z.re).toComplex)

/-- Lift a real-function-outputting `RealCSQTree` into a complex-function-outputting `CSQTree`. -/
private def RealCSQTree.liftComplexOut {X : Type*} [Fintype X] :
    ∀ {q : ℕ}, RealCSQTree X (X → ℝ) q → CSQTree X (X → ℂ) q
  | _, .leaf h => .leaf (fun x => (h x : ℂ))
  | _, .query φ next => .query φ.toComplex (fun z => (next z.re).liftComplexOut)

private theorem realCSQTree_eval_eq_toComplex {X Out : Type*} [Fintype X]
    (c : X → ℝ) (τ : ℝ) :
    ∀ {q : ℕ} (T : RealCSQTree X Out q),
      T.eval (realAdversarialOracle c τ) =
        T.toComplex.eval (adversarialOracle (fun x => (c x : ℂ)) τ)
  | _, .leaf _ => rfl
  | _, .query φ next => by
      classical
      have hre : (adversarialOracle (fun x => (c x : ℂ)) τ φ.toComplex).re =
          realAdversarialOracle c τ φ := by
        unfold adversarialOracle realAdversarialOracle RealCSQQuery.toComplex
        dsimp only
        rw [innerL2_ofReal, Complex.norm_real, Real.norm_eq_abs]
        split_ifs <;> simp
      change (next (realAdversarialOracle c τ φ)).eval (realAdversarialOracle c τ) =
        (next (adversarialOracle (fun x => (c x : ℂ)) τ φ.toComplex).re).toComplex.eval
          (adversarialOracle (fun x => (c x : ℂ)) τ)
      rw [hre]
      exact realCSQTree_eval_eq_toComplex c τ (next _)

private theorem realCSQTree_liftComplexOut_eval {X : Type*} [Fintype X]
    (c : X → ℝ) (τ : ℝ) :
    ∀ {q : ℕ} (T : RealCSQTree X (X → ℝ) q),
      T.liftComplexOut.eval (adversarialOracle (fun x => (c x : ℂ)) τ) =
        fun x => (T.eval (realAdversarialOracle c τ) x : ℂ)
  | _, .leaf _ => rfl
  | _, .query φ next => by
      classical
      have hre : (adversarialOracle (fun x => (c x : ℂ)) τ φ.toComplex).re =
          realAdversarialOracle c τ φ := by
        unfold adversarialOracle realAdversarialOracle RealCSQQuery.toComplex
        dsimp only
        rw [innerL2_ofReal, Complex.norm_real, Real.norm_eq_abs]
        split_ifs <;> simp
      change (next (adversarialOracle (fun x => (c x : ℂ)) τ φ.toComplex).re).liftComplexOut.eval
          (adversarialOracle (fun x => (c x : ℂ)) τ) =
        fun x => ((next (realAdversarialOracle c τ φ)).eval (realAdversarialOracle c τ) x : ℂ)
      rw [hre]
      exact realCSQTree_liftComplexOut_eval c τ (next _)

/-- **Real Adaptive `CSQ` Identification & `L²` Approximation Lower Bound
(`real_adaptive_csq_lower_bound`):**
For ANY real orthonormal family `{ψ_i : X → ℝ}`, ANY `S` with `2 ≤ S.card`, ANY `τ > 0`, and
`(q : ℝ) + 1 < (S.card : ℝ) * τ ^ 2`:
1. No `RealCSQTree X I q` can identify all `s ∈ S`,
2. No `RealCSQTree X (X → ℝ) q` can approximate all `s ∈ S` to real squared `L²` error `< 1 / 2`. -/
theorem real_adaptive_csq_lower_bound {X I : Type*} [Fintype X] [DecidableEq I] {q : ℕ}
    (S : Finset I) (hS2 : 2 ≤ S.card)
    (ψ : I → X → ℝ) (hψ : IsRealOrthonormalFamily ψ)
    {τ : ℝ} (hτ : 0 < τ) (hq : (q : ℝ) + 1 < (S.card : ℝ) * τ ^ 2) :
    (∀ T : RealCSQTree X I q,
      ∃ s ∈ S,
        IsValidRealCSQOracle (ψ s) τ (realAdversarialOracle (ψ s) τ) ∧
        T.eval (realAdversarialOracle (ψ s) τ) ≠ s) ∧
    (∀ T : RealCSQTree X (X → ℝ) q,
      ∃ s ∈ S,
        IsValidRealCSQOracle (ψ s) τ (realAdversarialOracle (ψ s) τ) ∧
        (1 : ℝ) / 2 ≤ realNormSqL2 (fun x => T.eval (realAdversarialOracle (ψ s) τ) x - ψ s x)) := by
  have hortho := isRealOrthonormalFamily_toComplex hψ
  constructor
  · intro T
    obtain ⟨s, hsS, _, hne⟩ :=
      adaptive_csq_identification_failure S hS2 (fun i x => (ψ i x : ℂ)) hortho hτ
        T.toComplex hq
    refine ⟨s, hsS, realAdversarialOracle_isValid (ψ s) hτ.le, ?_⟩
    rwa [realCSQTree_eval_eq_toComplex]
  · intro T
    obtain ⟨s, hsS, _, herr⟩ :=
      (adaptive_csq_L2_error_lower_bound S hS2 (fun i x => (ψ i x : ℂ)) hortho hτ
        T.liftComplexOut hq).2
    refine ⟨s, hsS, realAdversarialOracle_isValid (ψ s) hτ.le, ?_⟩
    rw [realCSQTree_liftComplexOut_eval (ψ s) τ T] at herr
    have hrew : (fun x => ((T.eval (realAdversarialOracle (ψ s) τ) x : ℂ) - (ψ s x : ℂ))) =
        (fun x => ((T.eval (realAdversarialOracle (ψ s) τ) x - ψ s x : ℝ) : ℂ)) := by
      funext x; push_cast; rfl
    rw [hrew, normSqL2_ofReal] at herr
    exact herr

end RealCSQ

/-! ## Section 4 — Concrete Bitcoin `secp256k1`, NIST `P-256`, `secp384k1`, & Anomalous Floors -/

/-- Reusable power-of-two `CSQ` arithmetic helper: if `(2^k + 1) * 2^(2*b) < M` and
`τ ≥ 2^{-b}`, then any query budget failing `(q : ℝ) + 1 < (M : ℝ) * τ ^ 2` satisfies `2^k < q`. -/
theorem csq_pow2_query_gt {M q k b : ℕ} {τ : ℝ}
    (hbound : (2 ^ k + 1) * 2 ^ (2 * b) < M)
    (hτ : (1 : ℝ) / (2 : ℝ) ^ b ≤ τ)
    (hnot : ¬ ((q : ℝ) + 1 < (M : ℝ) * τ ^ 2)) :
    2 ^ k < q := by
  by_contra hle
  push Not at hle
  apply hnot
  have hcast : ((2 ^ k + 1 : ℕ) : ℝ) * ((2 ^ (2 * b) : ℕ) : ℝ) < (M : ℝ) := by
    exact_mod_cast hbound
  have hpow : (2 : ℝ) ^ (2 * b) = ((2 : ℝ) ^ b) ^ 2 := by
    rw [pow_mul', sq]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ b) ^ 2 := by positivity
  have hτ2 : (1 : ℝ) / ((2 : ℝ) ^ b) ^ 2 ≤ τ ^ 2 := by
    have h1 : ((1 : ℝ) / (2 : ℝ) ^ b) ^ 2 ≤ τ ^ 2 := by
      nlinarith [div_pos (one_pos (α := ℝ)) (pow_pos (by norm_num : (0 : ℝ) < 2) b)]
    rwa [div_pow, one_pow] at h1
  have hq_le : (q : ℝ) + 1 ≤ ((2 ^ k + 1 : ℕ) : ℝ) := by
    have : q + 1 ≤ 2 ^ k + 1 := by omega
    exact_mod_cast this
  have hdiv : ((2 ^ k + 1 : ℕ) : ℝ) < (M : ℝ) / ((2 : ℝ) ^ b) ^ 2 := by
    rw [lt_div_iff₀ hpos]
    simpa [Nat.cast_pow, Nat.cast_ofNat, hpow] using hcast
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hmul : (M : ℝ) / ((2 : ℝ) ^ b) ^ 2 ≤ (M : ℝ) * τ ^ 2 := by
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hτ2 hM_nonneg
  linarith

/-! ### 4A. Bitcoin `secp256k1` Concrete Radio-Station Barrier & Exponential `CSQ` Floor -/

/-- The `r`-th Fourier radio station on Bitcoin's `Secp256k1.Subgroup`:
`P = k • gen ↦ exp(2π i · (r * k).val / Secp256k1.n)`.
In particular, `r = 0` is the flat constant shortcut `P ↦ 1` and `r = 1` is Bitcoin's true
discrete-log character `P = k • gen ↦ exp(2π i · k.val / Secp256k1.n)`. -/
noncomputable def secp256k1Station (r : ZMod Secp256k1.n) (P : Secp256k1.Subgroup) : ℂ :=
  groupCharStation EquivariantCutFloor.secpScalarAddEquiv r P

theorem secp256k1Station_eval (r k : ZMod Secp256k1.n) :
    secp256k1Station r (k • Secp256k1.gen) = charStation Secp256k1.n r k :=
  groupCharStation_apply_equiv EquivariantCutFloor.secpScalarAddEquiv r k

theorem secp256k1Station_zero (P : Secp256k1.Subgroup) :
    secp256k1Station 0 P = 1 := by
  unfold secp256k1Station groupCharStation
  exact charStation_zero Secp256k1.n _

theorem secp256k1_equivLoss_station_zero (r : ZMod Secp256k1.n) :
    groupEquivLoss (secp256k1Station r) = 0 :=
  groupEquivLoss_station_eq_zero EquivariantCutFloor.secpScalarAddEquiv r

/-- **Headline Theorem 4.1 — Bitcoin `secp256k1` Equivariance Mountain-Pass Barrier
(`secp256k1_equiv_mountain_pass_barrier`):**
On Bitcoin's exact prime-order subgroup `Secp256k1.Subgroup`, EVERY continuous unit-circle path
`γ : ℝ → (Secp256k1.Subgroup → ℂ)` on `[0, 1]` from ANY wrong station `r₀` (such as the flat
constant shortcut `r₀ = 0`) to ANY distinct target station `r₁` (such as Bitcoin's true
discrete-log character `r₁ = 1`) MUST climb an inescapable `2 - √2 > 0.585` loss mountain pass! -/
theorem secp256k1_equiv_mountain_pass_barrier
    (γ : ℝ → (Secp256k1.Subgroup → ℂ))
    (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P : Secp256k1.Subgroup, ‖γ t P‖ = 1)
    {r₀ r₁ : ZMod Secp256k1.n} (hne : r₀ ≠ r₁)
    (h0 : γ 0 = secp256k1Station r₀) (h1 : γ 1 = secp256k1Station r₁) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      2 - Real.sqrt 2 ≤ groupEquivLoss (γ t) ∧
      (585 : ℝ) / 1000 < groupEquivLoss (γ t) ∧
      (58 : ℝ) / 100 < groupEquivLoss (γ t) :=
  group_continuous_path_hits_energy_barrier EquivariantCutFloor.secpScalarAddEquiv
    γ hcont hunit hne h0 h1

/-- Concrete specialization from the flat constant shortcut `r = 0` (`P ↦ 1`) to Bitcoin's true
discrete-log character `r = 1` (`k • G ↦ exp(2π i k / n)`). -/
theorem secp256k1_flat_to_dlog_mountain_pass
    (γ : ℝ → (Secp256k1.Subgroup → ℂ))
    (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P : Secp256k1.Subgroup, ‖γ t P‖ = 1)
    (h0 : γ 0 = secp256k1Station 0) (h1 : γ 1 = secp256k1Station 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      2 - Real.sqrt 2 ≤ groupEquivLoss (γ t) ∧
      (585 : ℝ) / 1000 < groupEquivLoss (γ t) ∧
      (58 : ℝ) / 100 < groupEquivLoss (γ t) :=
  secp256k1_equiv_mountain_pass_barrier γ hcont hunit zero_ne_one h0 h1

private theorem secp256k1_n_ge_2 : 2 ≤ Secp256k1.n := by decide
private theorem secp256k1_csq_bound_64 : (2 ^ 127 + 1) * 2 ^ (2 * 64) < Secp256k1.n := by decide
private theorem secp256k1_csq_bound_32 : (2 ^ 191 + 1) * 2 ^ (2 * 32) < Secp256k1.n := by decide

/-- **Headline Theorem 4.2 — Bitcoin `secp256k1` Unconditional Exponential `CSQ` Floor
(`secp256k1_csq_exponential_floor`):**
Even given **UNLIMITED** exact unlabeled `secp256k1` group-addition consistency checks
(`CSQWithGroupLawTree`), ANY adaptive `q`-query `CSQ` / noisy-gradient-descent learner that
identifies an unknown target station `r : ZMod Secp256k1.n` (equivalently, unknown generator
scaling / key shift across the `n`-station family `{secp256k1Station r}`) — or even approximates
every station to squared `L²` error `< 1 / 2` — against valid `τ`-tolerance oracles MUST satisfy:
1. At `τ ≥ 2^{-64}`: **`2 ^ 127 < q`**,
2. At FP32 gradient precision `τ ≥ 2^{-32}`: **`2 ^ 191 < q`**! -/
theorem secp256k1_csq_exponential_floor {q : ℕ} {τ : ℝ}
    (hsolve :
      (∃ T : CSQWithGroupLawTree Secp256k1.Subgroup (ZMod Secp256k1.n) q,
        ∀ r : ZMod Secp256k1.n, ∀ O : CSQQuery Secp256k1.Subgroup → ℂ,
          IsValidCSQOracle (secp256k1Station r) τ O →
          T.eval O (groupLawDefect (secp256k1Station r)) = r) ∨
      (∃ T : CSQWithGroupLawTree Secp256k1.Subgroup (Secp256k1.Subgroup → ℂ) q,
        ∀ r : ZMod Secp256k1.n, ∀ O : CSQQuery Secp256k1.Subgroup → ℂ,
          IsValidCSQOracle (secp256k1Station r) τ O →
          normSqL2 (fun P =>
            T.eval O (groupLawDefect (secp256k1Station r)) P - secp256k1Station r P) <
            (1 : ℝ) / 2)) :
    ((1 : ℝ) / (2 : ℝ) ^ 64 ≤ τ → 2 ^ 127 < q) ∧
    ((1 : ℝ) / (2 : ℝ) ^ 32 ≤ τ → 2 ^ 191 < q) := by
  have hnot_lt : 0 < τ → ¬ ((q : ℝ) + 1 < (Secp256k1.n : ℝ) * τ ^ 2) := by
    intro hτ hlt
    have hlb := group_csqWithGroupLaw_lower_bound secp256k1_n_ge_2
      EquivariantCutFloor.secpScalarAddEquiv hτ hlt
    rcases hsolve with ⟨T, hT⟩ | ⟨T, hT⟩
    · obtain ⟨r, hv, hne⟩ := hlb.1 T
      exact hne (hT r _ hv)
    · obtain ⟨r, hv, herr⟩ := hlb.2 T
      have hlt' := hT r _ hv
      change normSqL2 (fun P =>
        T.eval (adversarialOracle (groupCharStation EquivariantCutFloor.secpScalarAddEquiv r) τ)
          (groupLawDefect (groupCharStation EquivariantCutFloor.secpScalarAddEquiv r)) P -
          groupCharStation EquivariantCutFloor.secpScalarAddEquiv r P) < (1 : ℝ) / 2 at hlt'
      linarith
  constructor
  · intro hτ64
    have hτpos : 0 < τ := lt_of_lt_of_le (by positivity) hτ64
    exact csq_pow2_query_gt secp256k1_csq_bound_64 hτ64 (hnot_lt hτpos)
  · intro hτ32
    have hτpos : 0 < τ := lt_of_lt_of_le (by positivity) hτ32
    exact csq_pow2_query_gt secp256k1_csq_bound_32 hτ32 (hnot_lt hτpos)

/-! ### 4B. Real Boolean `±1` Hard-Core Inner-Product `CSQ` Floor (Goldreich–Levin Walsh Family) -/

/-- Real-valued `±1` Walsh–Hadamard character `r ↦ (-1)^{⟨x, r⟩}` on `Fin m → Bool`. -/
def realWalshChar {m : ℕ} (x r : Fin m → Bool) : ℝ :=
  (GoldreichLevin.walshChar x r : ℝ)

theorem realWalshChar_isOrthonormal (m : ℕ) :
    IsRealOrthonormalFamily (realWalshChar (m := m)) := by
  intro x y
  unfold realInnerL2 realWalshChar
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hortho : (∑ r : Fin m → Bool,
      (GoldreichLevin.walshChar x r : ℝ) * (GoldreichLevin.walshChar y r : ℝ)) =
      if x = y then (2 : ℝ) ^ m else 0 := by
    have hZ := GoldreichLevin.walshChar_orthogonality x y
    have hcast : ((∑ r : Fin m → Bool,
        GoldreichLevin.walshChar x r * GoldreichLevin.walshChar y r : ℤ) : ℝ) =
        ((if x = y then (2 : ℤ) ^ m else 0 : ℤ) : ℝ) := congrArg Int.cast hZ
    simpa [Int.cast_sum, Int.cast_mul, apply_ite] using hcast
  rw [hcard, hortho]
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  split_ifs
  · push_cast; field_simp [h2m]
  · simp

/-- Real `±1` Goldreich–Levin hard-core character indexed specifically by valid `Secp256k1`
private keys `x : ZMod Secp256k1.n`: `r ↦ (-1)^{⟨encodeNat 256 x.val, r⟩}`. -/
def secp256k1WalshChar (x : ZMod Secp256k1.n) (r : Fin 256 → Bool) : ℝ :=
  realWalshChar (CircuitDefs.encodeNat 256 x.val) r

theorem secp256k1WalshChar_isOrthonormal :
    IsRealOrthonormalFamily secp256k1WalshChar := by
  intro x y
  have h := realWalshChar_isOrthonormal 256
    (CircuitDefs.encodeNat 256 x.val) (CircuitDefs.encodeNat 256 y.val)
  change realInnerL2 (realWalshChar (CircuitDefs.encodeNat 256 x.val))
    (realWalshChar (CircuitDefs.encodeNat 256 y.val)) = _
  rw [h]
  have hinj : CircuitDefs.encodeNat 256 x.val = CircuitDefs.encodeNat 256 y.val ↔ x = y := by
    constructor
    · intro heq
      have hlt_n : Secp256k1.n < 2 ^ 256 := Secp256k1.n_bit_bounds.2
      have hval : x.val = y.val := CircuitDefs.encodeNat_injective_on
        (lt_trans x.val_lt hlt_n) (lt_trans y.val_lt hlt_n) heq
      exact ZMod.val_injective Secp256k1.n hval
    · rintro rfl; rfl
  simp [hinj]

private theorem two_pow_256_bound_64 : (2 ^ 127 + 1) * 2 ^ (2 * 64) < 2 ^ 256 := by decide
private theorem two_pow_256_bound_32 : (2 ^ 191 + 1) * 2 ^ (2 * 32) < 2 ^ 256 := by decide

/-- **Headline Theorem 4.3 — Real Boolean `±1` Hard-Core Inner-Product `CSQ` Floor
(`secp256k1_bool_gl_csq_floor`):**
For the exact REAL `±1` Walsh–Hadamard hard-core inner-product family `{r ↦ (-1)^{⟨x, r⟩}}`:
1. Over all `2^256` 256-bit private keys `Fin 256 → Bool`, AND
2. Even restricted strictly to valid `Secp256k1` private keys `x : ZMod Secp256k1.n` via
   `encodeNat 256 x.val`:
ANY real-valued adaptive `q`-query `CSQ` / SGD learner recovering the target inner-product parity
(or approximating it to real squared `L²` error `< 1 / 2`) MUST make:
* **`2 ^ 191 < q`** queries at FP32 tolerance `τ ≥ 2^{-32}`, and
* **`2 ^ 127 < q`** queries at tolerance `τ ≥ 2^{-64}`! -/
theorem secp256k1_bool_gl_csq_floor {q : ℕ} {τ : ℝ} :
    ((∃ T : RealCSQTree (Fin 256 → Bool) (Fin 256 → Bool) q,
        ∀ x : Fin 256 → Bool, ∀ O : RealCSQQuery (Fin 256 → Bool) → ℝ,
          IsValidRealCSQOracle (realWalshChar x) τ O → T.eval O = x) ∨
      (∃ T : RealCSQTree (Fin 256 → Bool) ((Fin 256 → Bool) → ℝ) q,
        ∀ x : Fin 256 → Bool, ∀ O : RealCSQQuery (Fin 256 → Bool) → ℝ,
          IsValidRealCSQOracle (realWalshChar x) τ O →
          realNormSqL2 (fun r => T.eval O r - realWalshChar x r) < (1 : ℝ) / 2) →
      ((1 : ℝ) / (2 : ℝ) ^ 32 ≤ τ → 2 ^ 191 < q) ∧
      ((1 : ℝ) / (2 : ℝ) ^ 64 ≤ τ → 2 ^ 127 < q)) ∧
    ((∃ T : RealCSQTree (Fin 256 → Bool) (ZMod Secp256k1.n) q,
        ∀ x : ZMod Secp256k1.n, ∀ O : RealCSQQuery (Fin 256 → Bool) → ℝ,
          IsValidRealCSQOracle (secp256k1WalshChar x) τ O → T.eval O = x) ∨
      (∃ T : RealCSQTree (Fin 256 → Bool) ((Fin 256 → Bool) → ℝ) q,
        ∀ x : ZMod Secp256k1.n, ∀ O : RealCSQQuery (Fin 256 → Bool) → ℝ,
          IsValidRealCSQOracle (secp256k1WalshChar x) τ O →
          realNormSqL2 (fun r => T.eval O r - secp256k1WalshChar x r) < (1 : ℝ) / 2) →
      ((1 : ℝ) / (2 : ℝ) ^ 32 ≤ τ → 2 ^ 191 < q) ∧
      ((1 : ℝ) / (2 : ℝ) ^ 64 ≤ τ → 2 ^ 127 < q)) := by
  constructor
  · intro hsolve
    have hcard : (Finset.univ : Finset (Fin 256 → Bool)).card = 2 ^ 256 := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hS2 : 2 ≤ (Finset.univ : Finset (Fin 256 → Bool)).card := by
      rw [hcard]; decide
    have hnot : 0 < τ → ¬ ((q : ℝ) + 1 < ((2 ^ 256 : ℕ) : ℝ) * τ ^ 2) := by
      intro hτ hlt
      have hlt' : (q : ℝ) + 1 < ((Finset.univ : Finset (Fin 256 → Bool)).card : ℝ) * τ ^ 2 := by
        simpa [hcard] using hlt
      have hlb := real_adaptive_csq_lower_bound Finset.univ hS2
        (realWalshChar (m := 256)) (realWalshChar_isOrthonormal 256) hτ hlt'
      rcases hsolve with ⟨T, hT⟩ | ⟨T, hT⟩
      · obtain ⟨x, _, hv, hne⟩ := hlb.1 T
        exact hne (hT x _ hv)
      · obtain ⟨x, _, hv, herr⟩ := hlb.2 T
        have hlt2 := hT x _ hv
        linarith
    exact ⟨fun hτ32 => csq_pow2_query_gt two_pow_256_bound_32 hτ32
        (hnot (lt_of_lt_of_le (by positivity) hτ32)),
      fun hτ64 => csq_pow2_query_gt two_pow_256_bound_64 hτ64
        (hnot (lt_of_lt_of_le (by positivity) hτ64))⟩
  · intro hsolve
    have hcard : (Finset.univ : Finset (ZMod Secp256k1.n)).card = Secp256k1.n := by
      simp [ZMod.card]
    have hS2 : 2 ≤ (Finset.univ : Finset (ZMod Secp256k1.n)).card := by
      rw [hcard]; exact secp256k1_n_ge_2
    have hnot : 0 < τ → ¬ ((q : ℝ) + 1 < (Secp256k1.n : ℝ) * τ ^ 2) := by
      intro hτ hlt
      have hlt' : (q : ℝ) + 1 < ((Finset.univ : Finset (ZMod Secp256k1.n)).card : ℝ) * τ ^ 2 := by
        simpa [hcard] using hlt
      have hlb := real_adaptive_csq_lower_bound Finset.univ hS2
        secp256k1WalshChar secp256k1WalshChar_isOrthonormal hτ hlt'
      rcases hsolve with ⟨T, hT⟩ | ⟨T, hT⟩
      · obtain ⟨x, _, hv, hne⟩ := hlb.1 T
        exact hne (hT x _ hv)
      · obtain ⟨x, _, hv, herr⟩ := hlb.2 T
        have hlt2 := hT x _ hv
        linarith
    exact ⟨fun hτ32 => csq_pow2_query_gt secp256k1_csq_bound_32 hτ32
        (hnot (lt_of_lt_of_le (by positivity) hτ32)),
      fun hτ64 => csq_pow2_query_gt secp256k1_csq_bound_64 hτ64
        (hnot (lt_of_lt_of_le (by positivity) hτ64))⟩

/-! ### 4C. NIST `P-256` & All Five 384-Bit `secp384k1` Candidates -/

private theorem p256_n_ge_2 : 2 ≤ specP256.n := by decide
private theorem p256_csq_bound_64 : (2 ^ 127 + 1) * 2 ^ (2 * 64) < specP256.n := by decide
private theorem p256_csq_bound_32 : (2 ^ 191 + 1) * 2 ^ (2 * 32) < specP256.n := by decide

/-- **NIST `P-256` Exponential `CSQ` Floor (`p256_csq_exponential_floor`):**
On any cyclic group `G` realizing NIST `P-256`'s prime order `specP256.n`, even with unlimited
unlabeled group-law consistency queries, any `CSQ` learner needs:
1. **`2 ^ 127 < q`** at `τ ≥ 2^{-64}`,
2. **`2 ^ 191 < q`** at FP32 `τ ≥ 2^{-32}`! -/
theorem p256_csq_exponential_floor
    {G : Type*} [Fintype G] [AddGroup G] (e : ZMod specP256.n ≃+ G)
    {q : ℕ} {τ : ℝ}
    (hsolve :
      (∃ T : CSQWithGroupLawTree G (ZMod specP256.n) q,
        ∀ r : ZMod specP256.n, ∀ O : CSQQuery G → ℂ,
          IsValidCSQOracle (groupCharStation e r) τ O →
          T.eval O (groupLawDefect (groupCharStation e r)) = r) ∨
      (∃ T : CSQWithGroupLawTree G (G → ℂ) q,
        ∀ r : ZMod specP256.n, ∀ O : CSQQuery G → ℂ,
          IsValidCSQOracle (groupCharStation e r) τ O →
          normSqL2 (fun P =>
            T.eval O (groupLawDefect (groupCharStation e r)) P - groupCharStation e r P) <
            (1 : ℝ) / 2)) :
    ((1 : ℝ) / (2 : ℝ) ^ 64 ≤ τ → 2 ^ 127 < q) ∧
    ((1 : ℝ) / (2 : ℝ) ^ 32 ≤ τ → 2 ^ 191 < q) := by
  have : NeZero specP256.n := ⟨by decide⟩
  have hnot_lt : 0 < τ → ¬ ((q : ℝ) + 1 < (specP256.n : ℝ) * τ ^ 2) := by
    intro hτ hlt
    have hlb := group_csqWithGroupLaw_lower_bound p256_n_ge_2 e hτ hlt
    rcases hsolve with ⟨T, hT⟩ | ⟨T, hT⟩
    · obtain ⟨r, hv, hne⟩ := hlb.1 T
      exact hne (hT r _ hv)
    · obtain ⟨r, hv, herr⟩ := hlb.2 T
      have hlt' := hT r _ hv
      linarith
  exact ⟨fun hτ64 => csq_pow2_query_gt p256_csq_bound_64 hτ64
      (hnot_lt (lt_of_lt_of_le (by positivity) hτ64)),
    fun hτ32 => csq_pow2_query_gt p256_csq_bound_32 hτ32
      (hnot_lt (lt_of_lt_of_le (by positivity) hτ32))⟩

/-- Companion mountain-pass barrier on NIST `P-256`. -/
theorem p256_equiv_mountain_pass_barrier
    {G : Type*} [Fintype G] [AddGroup G] (e : ZMod specP256.n ≃+ G)
    (γ : ℝ → (G → ℂ))
    (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P : G, ‖γ t P‖ = 1)
    {r₀ r₁ : ZMod specP256.n} (hne : r₀ ≠ r₁)
    (h0 : γ 0 = groupCharStation e r₀) (h1 : γ 1 = groupCharStation e r₁) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      2 - Real.sqrt 2 ≤ groupEquivLoss (γ t) ∧
      (585 : ℝ) / 1000 < groupEquivLoss (γ t) ∧
      (58 : ℝ) / 100 < groupEquivLoss (γ t) := by
  have : NeZero specP256.n := ⟨by decide⟩
  exact group_continuous_path_hits_energy_barrier e γ hcont hunit hne h0 h1

private theorem all_secp384k1_csq_bounds :
    ∀ c384 ∈ allSecp384k1Candidates,
      2 ≤ c384.n ∧
      (2 ^ 255 + 1) * 2 ^ (2 * 64) < c384.n ∧
      (2 ^ 191 + 1) * 2 ^ (2 * 96) < c384.n ∧
      (2 ^ 319 + 1) * 2 ^ (2 * 32) < c384.n := by
  intro c384 hc
  simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩

/-- **Headline Theorem 4.4 — All Five 384-Bit `secp384k1` Candidates Exponential `CSQ` Floor
(`secp384k1_csq_exponential_floor`):**
Across ALL FIVE audited `secp384k1` candidates (`callebtc384k1`, `roasbeefMain384k1`,
`roasbeefSmallC384k1`, `roasbeefTwistOptB11`, `roasbeefLeanCert384k1`), for any cyclic group `G`
realizing `ZMod c384.n ≃+ G`, even given **UNLIMITED** unlabeled group-addition consistency checks:
1. At `τ ≥ 2^{-64}`: **`2 ^ 255 < q`** (`+128`-bit jump over `secp256k1`'s `2^127`!),
2. At `τ ≥ 2^{-96}`: **`2 ^ 191 < q`**,
3. At FP32 precision `τ ≥ 2^{-32}`: **`2 ^ 319 < q`**! -/
theorem secp384k1_csq_exponential_floor
    (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates)
    {G : Type*} [Fintype G] [AddGroup G] (e : ZMod c384.n ≃+ G)
    {q : ℕ} {τ : ℝ}
    (hsolve :
      (∃ T : CSQWithGroupLawTree G (ZMod c384.n) q,
        ∀ r : ZMod c384.n, ∀ O : CSQQuery G → ℂ,
          IsValidCSQOracle (groupCharStation e r) τ O →
          T.eval O (groupLawDefect (groupCharStation e r)) = r) ∨
      (∃ T : CSQWithGroupLawTree G (G → ℂ) q,
        ∀ r : ZMod c384.n, ∀ O : CSQQuery G → ℂ,
          IsValidCSQOracle (groupCharStation e r) τ O →
          normSqL2 (fun P =>
            T.eval O (groupLawDefect (groupCharStation e r)) P - groupCharStation e r P) <
            (1 : ℝ) / 2)) :
    ((1 : ℝ) / (2 : ℝ) ^ 64 ≤ τ → 2 ^ 255 < q) ∧
    ((1 : ℝ) / (2 : ℝ) ^ 96 ≤ τ → 2 ^ 191 < q) ∧
    ((1 : ℝ) / (2 : ℝ) ^ 32 ≤ τ → 2 ^ 319 < q) := by
  have hb := all_secp384k1_csq_bounds c384 hc
  have : NeZero c384.n := ⟨by omega⟩
  have hnot_lt : 0 < τ → ¬ ((q : ℝ) + 1 < (c384.n : ℝ) * τ ^ 2) := by
    intro hτ hlt
    have hlb := group_csqWithGroupLaw_lower_bound hb.1 e hτ hlt
    rcases hsolve with ⟨T, hT⟩ | ⟨T, hT⟩
    · obtain ⟨r, hv, hne⟩ := hlb.1 T
      exact hne (hT r _ hv)
    · obtain ⟨r, hv, herr⟩ := hlb.2 T
      have hlt' := hT r _ hv
      linarith
  exact ⟨fun hτ64 => csq_pow2_query_gt hb.2.1 hτ64
      (hnot_lt (lt_of_lt_of_le (by positivity) hτ64)),
    fun hτ96 => csq_pow2_query_gt hb.2.2.1 hτ96
      (hnot_lt (lt_of_lt_of_le (by positivity) hτ96)),
    fun hτ32 => csq_pow2_query_gt hb.2.2.2 hτ32
      (hnot_lt (lt_of_lt_of_le (by positivity) hτ32))⟩

/-- Companion mountain-pass barrier on every one of the 5 audited `secp384k1` candidates. -/
theorem secp384k1_equiv_mountain_pass_barrier
    (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates)
    {G : Type*} [Fintype G] [AddGroup G] (e : ZMod c384.n ≃+ G)
    (γ : ℝ → (G → ℂ))
    (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P : G, ‖γ t P‖ = 1)
    {r₀ r₁ : ZMod c384.n} (hne : r₀ ≠ r₁)
    (h0 : γ 0 = groupCharStation e r₀) (h1 : γ 1 = groupCharStation e r₁) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      2 - Real.sqrt 2 ≤ groupEquivLoss (γ t) ∧
      (585 : ℝ) / 1000 < groupEquivLoss (γ t) ∧
      (58 : ℝ) / 100 < groupEquivLoss (γ t) := by
  have hb := all_secp384k1_csq_bounds c384 hc
  have : NeZero c384.n := ⟨by omega⟩
  exact group_continuous_path_hits_energy_barrier e γ hcont hunit hne h0 h1

/-! ### 4D. Honest Scope Transparency (Anomalous `n = p` Curves Have the Exact Same `CSQ` Barrier!) -/

/-- **Honest Scope Theorem (`anomalous_same_csq_barrier`):**
Because Pillars 1–3 depend ONLY on the cyclic group order `n`, the **EXACT SAME**
`2 - √2 > 0.585` mountain-pass energy barrier AND exponential `CSQ` query floor hold identically
on an **anomalous** prime-order additive group `(ZMod p, +)` (`n = p`, e.g. Smart's `p`-adic
target of order `p`!), EVEN THOUGH discrete log in `(ZMod p, +)` collapses to a single algebraic
field division `Q * g⁻¹ = x` (`∀ g ≠ 0, ∀ x, (x • g) * g⁻¹ = x`)!

This formally confirms the Compass-Test verdict from `sketches/colab-attack-results.md`:
`CSQ` / noisy-gradient-descent hardness is a genuine unconditional barrier against AI/SGD
learners, NOT a substitute for non-generic algebraic or general-circuit hardness. -/
theorem anomalous_same_csq_barrier
    {p : ℕ} [Fact p.Prime]
    (hp64 : (2 ^ 127 + 1) * 2 ^ (2 * 64) < p)
    (hp32 : (2 ^ 191 + 1) * 2 ^ (2 * 32) < p) :
    -- 1. Single-division algebraic collapse on `(ZMod p, +)` (Smart's anomalous target):
    (∀ g : ZMod p, g ≠ 0 → ∀ x : ZMod p, (x.val • g) * g⁻¹ = x) ∧
    -- 2. Yet the EXACT SAME `2 - √2 > 58/100` equivariance mountain-pass barrier holds:
    (∀ (γ : ℝ → (ZMod p → ℂ)),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : ZMod p, ‖γ t k‖ = 1) →
      ∀ {r₀ r₁ : ZMod p}, r₀ ≠ r₁ →
      γ 0 = charStation p r₀ → γ 1 = charStation p r₁ →
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        2 - Real.sqrt 2 ≤ equivLoss p (γ t) ∧ (58 : ℝ) / 100 < equivLoss p (γ t)) ∧
    -- 3. And the EXACT SAME `CSQ` (+ unlimited group-law) exponential query floor holds:
    (∀ {q : ℕ} {τ : ℝ},
      ((∃ T : CSQWithGroupLawTree (ZMod p) (ZMod p) q,
          ∀ r : ZMod p, ∀ O : CSQQuery (ZMod p) → ℂ,
            IsValidCSQOracle (groupCharStation (AddEquiv.refl (ZMod p)) r) τ O →
            T.eval O (groupLawDefect (groupCharStation (AddEquiv.refl (ZMod p)) r)) = r) ∨
        (∃ T : CSQWithGroupLawTree (ZMod p) (ZMod p → ℂ) q,
          ∀ r : ZMod p, ∀ O : CSQQuery (ZMod p) → ℂ,
            IsValidCSQOracle (groupCharStation (AddEquiv.refl (ZMod p)) r) τ O →
            normSqL2 (fun k =>
              T.eval O (groupLawDefect (groupCharStation (AddEquiv.refl (ZMod p)) r)) k -
                groupCharStation (AddEquiv.refl (ZMod p)) r k) < (1 : ℝ) / 2)) →
      ((1 : ℝ) / (2 : ℝ) ^ 64 ≤ τ → 2 ^ 127 < q) ∧
      ((1 : ℝ) / (2 : ℝ) ^ 32 ≤ τ → 2 ^ 191 < q)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨?_, ?_, ?_⟩
  · intro g hg x
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, mul_inv_cancel₀ hg, mul_one]
  · intro γ hcont hunit r₀ r₁ hne h0 h1
    obtain ⟨t, ht, hbar1, _, hbar3⟩ :=
      continuous_path_hits_energy_barrier p γ hcont hunit hne h0 h1
    exact ⟨t, ht, hbar1, hbar3⟩
  · intro q τ hsolve
    have hnot_lt : 0 < τ → ¬ ((q : ℝ) + 1 < (p : ℝ) * τ ^ 2) := by
      intro hτ hlt
      have hlb := group_csqWithGroupLaw_lower_bound hp2 (AddEquiv.refl (ZMod p)) hτ hlt
      rcases hsolve with ⟨T, hT⟩ | ⟨T, hT⟩
      · obtain ⟨r, hv, hne⟩ := hlb.1 T
        exact hne (hT r _ hv)
      · obtain ⟨r, hv, herr⟩ := hlb.2 T
        have hlt' := hT r _ hv
        linarith
    exact ⟨fun hτ64 => csq_pow2_query_gt hp64 hτ64
        (hnot_lt (lt_of_lt_of_le (by positivity) hτ64)),
      fun hτ32 => csq_pow2_query_gt hp32 hτ32
        (hnot_lt (lt_of_lt_of_le (by positivity) hτ32))⟩

/-- Concrete 256-bit anomalous instantiation at `p = Secp256k1.p` (`2^256 - 2^32 - 977`):
the additive anomalous target `(ZMod Secp256k1.p, +)` collapses in 1 field division yet still
exhibits the exact same `2 - √2 > 58/100` mountain-pass barrier and `q > 2^127` / `q > 2^191`
`CSQ` floors! -/
theorem anomalous_secp256k1_field_same_csq_barrier :
    (∀ g : ZMod Secp256k1.p, g ≠ 0 → ∀ x : ZMod Secp256k1.p, (x.val • g) * g⁻¹ = x) ∧
    (∀ (γ : ℝ → (ZMod Secp256k1.p → ℂ)),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : ZMod Secp256k1.p, ‖γ t k‖ = 1) →
      ∀ {r₀ r₁ : ZMod Secp256k1.p}, r₀ ≠ r₁ →
      γ 0 = charStation Secp256k1.p r₀ → γ 1 = charStation Secp256k1.p r₁ →
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        2 - Real.sqrt 2 ≤ equivLoss Secp256k1.p (γ t) ∧
        (58 : ℝ) / 100 < equivLoss Secp256k1.p (γ t)) ∧
    (∀ {q : ℕ} {τ : ℝ},
      ((∃ T : CSQWithGroupLawTree (ZMod Secp256k1.p) (ZMod Secp256k1.p) q,
          ∀ r : ZMod Secp256k1.p, ∀ O : CSQQuery (ZMod Secp256k1.p) → ℂ,
            IsValidCSQOracle (groupCharStation (AddEquiv.refl (ZMod Secp256k1.p)) r) τ O →
            T.eval O (groupLawDefect (groupCharStation (AddEquiv.refl (ZMod Secp256k1.p)) r)) = r) ∨
        (∃ T : CSQWithGroupLawTree (ZMod Secp256k1.p) (ZMod Secp256k1.p → ℂ) q,
          ∀ r : ZMod Secp256k1.p, ∀ O : CSQQuery (ZMod Secp256k1.p) → ℂ,
            IsValidCSQOracle (groupCharStation (AddEquiv.refl (ZMod Secp256k1.p)) r) τ O →
            normSqL2 (fun k =>
              T.eval O (groupLawDefect (groupCharStation (AddEquiv.refl (ZMod Secp256k1.p)) r)) k -
                groupCharStation (AddEquiv.refl (ZMod Secp256k1.p)) r k) < (1 : ℝ) / 2)) →
      ((1 : ℝ) / (2 : ℝ) ^ 64 ≤ τ → 2 ^ 127 < q) ∧
      ((1 : ℝ) / (2 : ℝ) ^ 32 ≤ τ → 2 ^ 191 < q)) :=
  anomalous_same_csq_barrier (p := Secp256k1.p) (by decide) (by decide)

end RhoFloor.GradientWindingFloor
