module
-- Shared finite lemmas adapted from Track 109. See the Track 113 proof draft.
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace RhoFloor.Track113

open Finset Real
open scoped Classical

variable {T S : Type} [Fintype T] [Fintype S]

def coin (p : ℝ) (x : Bool) := if x then p else 1-p
def mass (p : T → ℝ) (x : T → Bool) := ∏ i, coin (p i) (x i)
def dev (p : T → ℝ) (x : T → Bool) := ∑ i, ((x i).toNat - p i : ℝ)

theorem tilted_coin {p u : ℝ} (hp : 0 ≤ p) (hu : |u| ≤ 1) :
    (∑ b, coin p b * exp (u*(b.toNat-p))) ≤ exp (p*u^2) := by
  have h := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (abs_exp_sub_one_sub_id_le hu)) hp
  have e : 1-p + p*exp u ≤ exp (p*u+p*u^2) := by
    linarith [add_one_le_exp (p*u+p*u^2)]
  rw [exp_add,← div_le_iff₀' (exp_pos _)] at e
  simp only [Fintype.sum_bool,coin,ite_true,Bool.toNat_true,Bool.false_eq_true,ite_false,
    Bool.toNat_false,Nat.cast_one,Nat.cast_zero]
  rw [mul_sub,mul_one,exp_sub,zero_sub,mul_neg,exp_neg]
  rw [mul_comm u p]
  convert e using 1
  field_simp
  ring

theorem product_mgf (p : T → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (u : ℝ) (hu : |u| ≤ 1) :
    ∑ x, mass p x * exp (u*dev p x) ≤ exp ((∑ i, p i)*u^2) := by
  simp only [mass,dev,mul_sum,sum_mul,exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => coin (p i) b * exp (u*(b.toNat-p i)))]
  apply prod_le_prod₀ _ (fun i _ => tilted_coin (hp i).1 hu)
  intro i _
  apply sum_nonneg
  intro b _
  exact mul_nonneg (by cases b; exact sub_nonneg.mpr (hp i).2; exact (hp i).1) (exp_pos _).le

def Matches (k : ℕ) (p : T → ℝ) (q : S → ℝ) (pick : S → T → Bool) :=
  ∀ (idx : Fin k → T) (g : (Fin k → Bool) → ℝ),
    ∑ s, q s * g (pick s ∘ idx) = ∑ x, mass p x * g (x ∘ idx)

theorem moment_match (k : ℕ) {p : T → ℝ} {q : S → ℝ} {pick : S → T → Bool}
    (h : Matches k p q pick) :
    ∑ s, q s * dev p (pick s)^k = ∑ x, mass p x * dev p x^k := by
  simp only [dev,Fintype.sum_pow,mul_sum]
  rw [sum_comm,sum_comm (s := univ) (t := univ (α := Fin k → T)) (f := fun x idx =>
    mass p x * ∏ i, ((x (idx i)).toNat - p (idx i) : ℝ))]
  exact sum_congr rfl fun idx _ => h idx (fun b => ∏ i, ((b i).toNat - p (idx i) : ℝ))

private theorem scaled_moment (p : T → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (m : ℕ) (u : ℝ) (hu : |u| ≤ 1) :
    u^(2*m) * ∑ x, mass p x * dev p x^(2*m) ≤
    ((2*m : ℕ) : ℝ)^(2*m) * exp ((∑ i, p i)*u^2) := by
  have cos (z : ℝ) : z^(2*m) ≤ ((2*m : ℕ) : ℝ)^(2*m) * cosh z := by
    have t := (hasSum_cosh z).summable.le_tsum m (fun j _ =>
      div_nonneg ((even_two_mul j).pow_nonneg _) (by positivity))
    rw [(hasSum_cosh z).tsum_eq] at t
    have fac : ((2*m).factorial : ℝ) ≤ ((2*m : ℕ) : ℝ)^(2*m) := by
      exact_mod_cast Nat.factorial_le_pow (2*m)
    exact ((div_le_iff₀' (by positivity : 0 < ((2*m).factorial : ℝ))).mp t).trans
      (mul_le_mul_of_nonneg_right fac (cosh_pos _).le)
  have bound : ∑ x, mass p x * cosh (u*dev p x) ≤ exp ((∑ i, p i)*u^2) := by
    have l := product_mgf p hp u hu
    have r := product_mgf p hp (-u) (by rwa [abs_neg])
    simp only [neg_mul,neg_sq] at r
    simp only [cosh_eq,← mul_div_assoc,mul_add]
    simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (by positivity :
    0 ≤ ((2*m : ℕ) : ℝ)^(2*m)))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro x _
  have hx : 0 ≤ mass p x := prod_nonneg (fun i _ => by
    unfold coin; split; exact (hp i).1; exact sub_nonneg.mpr (hp i).2)
  have h := mul_le_mul_of_nonneg_left (cos (u*dev p x)) hx
  rw [mul_pow] at h
  simpa only [mul_left_comm,mul_comm,mul_assoc] using h

theorem even_moment {p : T → ℝ} {q : S → ℝ} {pick : S → T → Bool}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {m : ℕ} (hm : 0 < m)
    (mean : (m : ℝ) ≤ ∑ i, p i) (h : Matches (2*m) p q pick) :
    ∑ s, q s * dev p (pick s)^(2*m) ≤ (2*exp 1*(∑ i, p i)*(2*m))^m := by
  rw [moment_match _ h]
  let μ := ∑ i, p i
  have pm : 0 < (m : ℝ) := by positivity
  have pmu : 0 < μ := pm.trans_le mean
  let u := √((m : ℝ)/μ)
  have u2 : u^2 = m/μ := sq_sqrt (by positivity)
  have hu : |u| ≤ 1 := by
    rw [abs_of_nonneg (sqrt_nonneg _),sqrt_le_one,div_le_iff₀ pmu,one_mul]
    exact mean
  apply le_of_mul_le_mul_left _ (show 0 < u^(2*m) by unfold u; positivity)
  apply (scaled_moment p hp m u hu).trans
  change _ * exp (μ*u^2) ≤ _ * (2*exp 1*μ*(2*m))^m
  rw [u2,mul_div_cancel₀ _ pmu.ne',show exp (m : ℝ) = exp 1 ^ m by rw [← exp_nat_mul,mul_one],
    pow_mul,pow_mul,u2,← mul_pow,← mul_pow]
  push_cast
  exact le_of_eq (congrArg (fun x : ℝ => x^m) (by field_simp))

def tail {U : Type} [Fintype U] (q : U → ℝ) (z : U → ℝ) (a : ℝ) :=
  ∑ i, if a ≤ |z i| then q i else 0

theorem thinning_tail {p : T → ℝ} {q : S → ℝ} {pick : S → T → Bool}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i)
    {m : ℕ} (hm : 0 < m) (mean : (m : ℝ) ≤ ∑ i, p i) (h : Matches (2*m) p q pick)
    {η D : ℝ} (he : 0 < η) (hd : 0 < D)
    (upper : (∑ i, p i) ≤ 2*D) (scale : 1024*(2*m : ℝ) ≤ η^2*D) :
    tail q (fun s => dev p (pick s)) (η*D/2) ≤ (8*exp 1*(∑ i, p i)*(2*m)/(η^2*D^2))^m ∧
    (8*exp 1*(∑ i, p i)*(2*m)/(η^2*D^2))^m < (1/2:ℝ)^(2*m) := by
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < (η*D/2)^(2*m) by positivity)
    apply le_trans _ ((even_moment hp hm mean h).trans_eq (show
        (2*exp 1*(∑ i, p i)*(2*m))^m =
        (η*D/2)^(2*m)*(8*exp 1*(∑ i, p i)*(2*m)/(η^2*D^2))^m by
      rw [pow_mul,← mul_pow]; congr 1; field_simp; ring))
    unfold tail
    rw [mul_sum]
    apply sum_le_sum
    intro s _
    split
    next le =>
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (hq s)
      exact (pow_le_pow_left₀ (by positivity) le _).trans_eq ((even_two_mul m).pow_abs _)
    · rw [mul_zero]; exact mul_nonneg (hq s) ((even_two_mul m).pow_nonneg _)
  · rw [pow_mul]
    have mu : 0 ≤ ∑ i, p i := le_trans (by positivity) mean
    apply pow_lt_pow_left₀ _ (by positivity) hm.ne'
    rw [div_lt_iff₀ (by positivity)]
    have L : 8*exp 1*(∑ i, p i)*(2*m) ≤ 8*3*(2*D)*(2*m : ℝ) := by
      gcongr
      exact exp_one_lt_three.le
    have := mul_le_mul_of_nonneg_right scale hd.le
    nlinarith [show (0:ℝ) < m*D by positivity]

end RhoFloor.Track113
