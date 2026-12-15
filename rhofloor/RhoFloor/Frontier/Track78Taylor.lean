module

public import RhoFloor.Frontier.Track78Positive
public import RhoFloor.Frontier.Track78Caratheodory

/-! The pole costs exactly 1/n in degree n. Summing this estimate for
the first k terms and using Carathéodory for the tail gives a free cutoff. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78
open Complex Metric Filter NumberField
open scoped Topology

private theorem pole (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (he : ∀ z ∈ U, cexp (g z) = 1-z) (n : ℕ) :
    iteratedDeriv (n+1) g 0 = -(n.factorial : ℂ) := by
  have eq (k : ℕ) : iteratedDeriv (k+1) g =ᶠ[𝓝 0]
      fun z ↦ -(k.factorial : ℂ) / (1-z)^(k+1) := by
    induction k with
    | zero =>
      filter_upwards [isOpen_ball.mem_nhds zero_U] with z hz
      have hd := (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp
      have hl := hd.unique (((hasDerivAt_id' z).const_sub 1).congr_of_eventuallyEq
        (show (fun z ↦ cexp (g z)) =ᶠ[𝓝 z] fun z ↦ 1-z from
          by filter_upwards [isOpen_ball.mem_nhds hz] with x hx using he x hx))
      have hn := exp_ne_zero (g z)
      rw [he z hz] at hl hn
      simp only [zero_add, iteratedDeriv_one, Nat.factorial_zero, Nat.cast_one, pow_one]
      exact (eq_div_iff hn).mpr (by rw [mul_comm, hl])
    | succ k ih =>
      filter_upwards [ih.eventuallyEq_nhds, isOpen_ball.mem_nhds zero_U] with z hz hu
      have hn : 1-z ≠ 0 := he z hu ▸ exp_ne_zero (g z)
      rw [iteratedDeriv_succ, hz.deriv_eq]
      have hd := (hasDerivAt_const z (-(k.factorial:ℂ))).div
        (((hasDerivAt_id' z).const_sub 1).pow (k+1)) (pow_ne_zero _ hn)
      rw [show (fun z : ℂ ↦ -(k.factorial:ℂ)/(1-z)^(k+1)) =
        (fun _ ↦ -(k.factorial:ℂ)) / ((fun z : ℂ ↦ 1-z)^(k+1)) from rfl, hd.deriv]
      simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp
      ring
  simpa using (eq n).eq_of_nhds

theorem initial_bound (D : ℕ) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (he : ∀ z ∈ U, cexp (g z) = (1-z)*dedekindZeta (K D) (2-z)) (n : ℕ) :
    -((n:ℝ)+1)⁻¹ ≤ taylorRe g (n+1) := by
  obtain ⟨hd,hp⟩ := positive_eLog D
  have hh := pole (fun z ↦ g z - eLog D z) (hg.sub hd) (fun z hz ↦ by
    rw [exp_sub, he z hz, ← exp_eLog D z hz, mul_div_cancel_right₀ _ (exp_ne_zero _)]) n
  rw [iteratedDeriv_fun_sub ((hg.analyticOnNhd isOpen_ball) 0 zero_U).contDiffAt
    ((hd.analyticOnNhd isOpen_ball) 0 zero_U).contDiffAt] at hh
  have h := hp (n+1)
  rw [sub_eq_iff_eq_add] at hh
  rw [taylorRe, hh, ← ofReal_natCast, ← ofReal_inv, re_ofReal_mul, add_re, neg_re, natCast_re,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : 0 < (n.factorial:ℝ) := by positivity
  field_simp
  linarith

def tailCost (M : ℝ) (k : ℕ) := 2*M*(100/149)^(k+1)/(1-100/149)

theorem taylor_lower (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 (3/2)))
    (h0 : 0 ≤ (g 0).re) (M : ℝ)
    (hu : ∀ z ∈ sphere 0 (149/100), (g z).re ≤ M)
    (hl : ∀ n : ℕ, -((n:ℝ)+1)⁻¹ ≤ taylorRe g (n+1)) (k : ℕ) :
    -(harmonic k:ℝ) - tailCost M k ≤ (g 1).re := by
  have ht : HasSum (taylorRe g) (g 1).re := by
    unfold taylorRe
    simpa only [sub_zero, one_pow, one_mul, smul_eq_mul] using
      hasSum_re (hasSum_taylorSeries_on_ball hg (z := 1) (by simp; norm_num))
  have hs := (hasSum_nat_add_iff' (k+1)).mpr ht
  have hc : HasSum (fun i : ℕ ↦ -(2*M*(100/149)^(i+(k+1)))) (-tailCost M k) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 100/149)
      (by norm_num)).mul_left (-(2*M*(100/149)^(k+1)))
    unfold tailCost
    convert h using 1
    · ext i
      rw [pow_add]
      ring
    · ring
  have hb := hasSum_le (fun i ↦ by
    simpa only [show (1:ℝ)/(149/100) = 100/149 by norm_num] using
      coefficient_lower (by norm_num : (0:ℝ) < 149/100)
        (hg.mono (closedBall_subset_ball (by norm_num))) hu h0 (i+(k+1)) (by omega)) hc hs
  have hi : -(harmonic k:ℝ) ≤ ∑ i ∈ Finset.range (k+1), taylorRe g i := by
    rw [Finset.sum_range_succ']
    have h1 : taylorRe g 0 = (g 0).re := by simp [taylorRe]
    rw [h1]
    apply le_add_of_le_of_nonneg _ h0
    have hh : -(harmonic k:ℝ) = ∑ i ∈ Finset.range k, -((i:ℝ)+1)⁻¹ := by
      simp [harmonic]
    rw [hh]
    exact Finset.sum_le_sum fun i _ ↦ hl i
  linarith

end RhoFloor.Frontier.Track78
