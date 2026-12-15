module
public import RhoFloor.Frontier.Track78Euler

/-! Termwise positivity of the Taylor coefficients of the Euler logarithm at 2,
in the variable z = 2 - s. We use two locally uniform limits. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78
open NumberField Ideal Complex Filter Metric
open scoped Topology

abbrev U := ball (0 : ℂ) (1/2)
theorem zero_U : 0 ∈ U := mem_ball_self (by norm_num)

def PositiveSeries (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ ∀ n, 0 ≤ (iteratedDeriv n f 0).re

theorem positive_tsum {ι : Type} {u : ι → ℝ} {f : ι → ℂ → ℂ}
    (hu : Summable u) (hb : ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ u i)
    (hf : ∀ i, PositiveSeries (f i)) : PositiveSeries (fun z ↦ ∑' i, f i z) := by
  let F (s : Finset ι) (z : ℂ) := ∑ i ∈ s, f i z
  have ht := (tendstoUniformlyOn_tsum hu hb).tendstoLocallyUniformlyOn
  have hd (s : Finset ι) : DifferentiableOn ℂ (F s) U :=
    DifferentiableOn.fun_sum fun i _ ↦ (hf i).1
  refine ⟨ht.differentiableOn (Eventually.of_forall hd) isOpen_ball, fun n ↦ ?_⟩
  have hn : TendstoLocallyUniformlyOn (fun s ↦ iteratedDeriv n (F s))
      (iteratedDeriv n (fun z ↦ ∑' i, f i z)) atTop U ∧
      ∀ s, DifferentiableOn ℂ (iteratedDeriv n (F s)) U := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using And.intro ht hd
    | succ n ih =>
      simp only [iteratedDeriv_succ]
      exact ⟨ih.1.deriv (Eventually.of_forall ih.2) isOpen_ball,
        fun s ↦ (ih.2 s).deriv isOpen_ball⟩
  apply ge_of_tendsto' (continuous_re.continuousAt.tendsto.comp (hn.1.tendsto_at zero_U))
  intro s
  change 0 ≤ (iteratedDeriv n (fun z ↦ ∑ i ∈ s, f i z) 0).re
  rw [iteratedDeriv_fun_sum (fun i _ ↦
    (((hf i).1.analyticOnNhd isOpen_ball) 0 zero_U).contDiffAt), re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (hf i).2 n

variable {D : ℕ}

theorem norm_prime (P : Pr D) : 2 ≤ absNorm P.val := by
  have hn := absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr P.property.ne_zero)
  have ho : absNorm P.val ≠ 1 := fun h ↦
    P.property.not_isUnit (Ideal.isUnit_iff.mpr (absNorm_eq_one_iff.mp h))
  omega

theorem wt_le (P : Pr D) (z : ℂ) (hz : z ∈ U) :
    ‖wt (2-z) P.val‖ ≤ ‖wt (3/2) P.val‖ ∧ ‖wt (3/2) P.val‖ ≤ 1/2 := by
  have hp : (2 : ℝ) ≤ absNorm P.val := by exact_mod_cast norm_prime P
  have hp' : (0 : ℝ) < absNorm P.val := by linarith
  have hb := z.re_le_norm.trans_lt (mem_ball_zero_iff.mp hz)
  simp only [wt_eq _ P.property.ne_zero, ← ofReal_natCast,
    norm_cpow_eq_rpow_re_of_pos hp', neg_re, sub_re]
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    norm_num
    linarith
  · apply le_trans (b := (absNorm P.val : ℝ)^(-(1:ℝ)))
    · apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      norm_num
    rw [Real.rpow_neg hp'.le, Real.rpow_one, ← one_div]
    gcongr

def part (P : Pr D) (n : ℕ) (z : ℂ) := wt (2-z) P.val ^ (n+1) / ((n:ℂ)+1)

theorem positive_part (P : Pr D) (n : ℕ) : PositiveSeries (part P n) := by
  let a : ℝ := (n+1) * Real.log (absNorm P.val)
  have hp : (2 : ℝ) ≤ absNorm P.val := by exact_mod_cast norm_prime P
  have ha : 0 ≤ a := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hn : (absNorm P.val : ℂ) ≠ 0 := by exact_mod_cast (show (absNorm P.val : ℝ) ≠ 0 by linarith)
  have he : part P n = fun z ↦ cexp (a*(z-2)) / ((n:ℂ)+1) := by
    ext z : 1
    rw [part, wt_eq _ P.property.ne_zero, cpow_def_of_ne_zero hn, ← Complex.exp_nat_mul]
    simp only [a, ofReal_mul, ofReal_add, ofReal_one, ofReal_natCast, natCast_log,
      Nat.cast_add, Nat.cast_one]
    ring_nf
  rw [he]
  refine ⟨by fun_prop, fun k ↦ ?_⟩
  have hd : iteratedDeriv k (fun z : ℂ ↦ cexp (a*(z-2)) / ((n:ℂ)+1)) =
      fun z ↦ (a:ℂ)^k * cexp (a*(z-2)) / ((n:ℂ)+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext z
      rw [(((((hasDerivAt_id' z).sub_const 2).const_mul (a:ℂ)).cexp.const_mul
        ((a:ℂ)^k)).div_const ((n:ℂ)+1)).deriv]
      ring
  rw [hd]
  have hh : 0 ≤ a^k * Real.exp (a*(0-2)) / ((n:ℝ)+1) := by positivity
  simpa using (show 0 ≤ ((a^k * Real.exp (a*(0-2)) / ((n:ℝ)+1) : ℝ) : ℂ).re from hh)

def major (P : Pr D) (n : ℕ) := (1/2 : ℝ)^n * ‖wt (3/2) P.val‖

theorem major_sum (P : Pr D) : HasSum (major P) (2 * ‖wt (3/2) P.val‖) := by
  unfold major
  simpa only [show (1-(1:ℝ)/2)⁻¹ = 2 by norm_num] using (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right ‖wt (3/2) P.val‖

theorem part_le (P : Pr D) (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖part P n z‖ ≤ major P n := by
  obtain ⟨h,h'⟩ := wt_le P z hz
  have hn : (1:ℝ) ≤ ‖(n:ℂ)+1‖ := by
    apply le_trans _ (re_le_norm _)
    simp
  rw [part, norm_div, norm_pow, pow_succ, major]
  apply le_trans (div_le_self (by positivity) hn)
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h.trans h') _) h (by positivity)
    (by positivity)

def primeLog (P : Pr D) (z : ℂ) := ∑' n, part P n z
def eLog (D : ℕ) (z : ℂ) := ∑' P : Pr D, primeLog P z

theorem primeLog_le (P : Pr D) (z : ℂ) (hz : z ∈ U) :
    ‖primeLog P z‖ ≤ 2 * ‖wt (3/2) P.val‖ :=
  ((major_sum P).summable.of_norm_bounded (fun n ↦ part_le P n z hz)).hasSum.norm_le_of_bounded
    (major_sum P) (fun n ↦ part_le P n z hz)

theorem major_summable (D : ℕ) : Summable (fun P : Pr D ↦ 2 * ‖wt (3/2) P.val‖) :=
  ((wt_sum D (s := 3/2) (by norm_num)).summable.norm.subtype Prime).mul_left 2

theorem positive_eLog (D : ℕ) : PositiveSeries (eLog D) :=
  positive_tsum (major_summable D) primeLog_le (fun P ↦
    positive_tsum (major_sum P).summable (part_le P) (positive_part P))

theorem exp_eLog (D : ℕ) (z : ℂ) (hz : z ∈ U) :
    cexp (eLog D z) = dedekindZeta (K D) (2-z) := by
  have ht := ((major_summable D).of_norm_bounded (fun P ↦ primeLog_le P z hz)).hasSum
  have he (P : Pr D) : cexp (-primeLog P z) = 1 - wt (2-z) P.val := by
    obtain ⟨h,h'⟩ := wt_le P z hz
    have hw : ‖wt (2-z) P.val‖ < 1 := by linarith
    have hl : primeLog P z = -log (1-wt (2-z) P.val) :=
      (hasSum_taylorSeries_neg_log' hw).tsum_eq
    rw [hl, neg_neg, exp_log (sub_ne_zero.mpr (by
      intro hc
      rw [← hc, norm_one] at hw
      exact lt_irrefl _ hw))]
  have hu := (continuous_exp.continuousAt.tendsto.comp ht.neg).mul_const
    (dedekindZeta (K D) (2-z))
  have hs : 1 < (2-z).re := by
    norm_num
    linarith [z.re_le_norm.trans_lt (mem_ball_zero_iff.mp hz)]
  have hh : cexp (-eLog D z) * dedekindZeta (K D) (2-z) = 1 := by
    apply tendsto_nhds_unique hu
    change Tendsto (fun S : Finset (Pr D) ↦
      cexp (∑ P ∈ S, -primeLog P z) * dedekindZeta (K D) (2-z)) atTop (𝓝 1)
    simp_rw [exp_sum, he]
    exact euler_limit D hs
  rw [exp_neg, inv_mul_eq_one₀ (exp_ne_zero _)] at hh
  exact hh

end RhoFloor.Frontier.Track78
