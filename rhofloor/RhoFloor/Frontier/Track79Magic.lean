module

public import RhoFloor.Frontier.Track70Sharp

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V]

def phaseState (f : BoolFn V) (x : V) : ℝ :=
  phase (f x) / Real.sqrt (Fintype.card V)

def weyl (f : BoolFn V) (a : V) (b : D V) :=
  ∑ x, phaseState f (x+a) * phaseState f x * (phase (b x) : ℝ)

theorem weyl_eq (f : BoolFn V) (a : V) (b : D V) :
    weyl f a b = (Xi f (a,b) : ℝ) := by
  unfold weyl phaseState Xi corr avg test
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  rw [diff_val,phase_add,phase_add,div_mul_div_comm,Real.mul_self_sqrt (by positivity)]
  push_cast
  ring

def u3pow (f : BoolFn V) : ℚ :=
  avg fun a => avg fun b => avg fun c => corr (diff c (diff b (diff a f)))

def fourth (f : BoolFn V) : ℚ := avg fun a => ∑ b : D V, Xi f (a,b)^4

def u3 (f : BoolFn V) := (u3pow f : ℝ) ^ (1/8 : ℝ)
def magic (f : BoolFn V) := -Real.logb 2 (fourth f : ℝ)

theorem row_fourth (f : BoolFn V) (a : V) :
    ∑ b : D V, Xi f (a,b)^4 = avg fun y => corr (diff y (diff a f))^2 := by
  let g := diff a f
  have h (y : V) : corr (diff y g) = ∑ b : D V, mass f (a,b) * phase (b y) := by
    simp only [mass,xi_walsh,correlation,corr,diff_val,phase_add,g]
    simp only [mul_comm]
  have hh (b : D V) : avg (fun y => corr (diff y g) * phase (b y)) = mass f (a,b) := by
    rw [mass,Xi,gowersSum_step_sq_le]
    apply congrArg avg
    funext y
    simp only [corr,← avg_mul]
    apply congrArg avg
    funext x
    have e : diff y (test f (a,b)) x = diff y g x + b y := by
      simp only [diff_val,test,map_add,g]
      abel_nf
      simp [two_smul]
    rw [e,phase_add]
  change _ = avg fun y => corr (diff y g)^2
  conv_rhs =>
    arg 1
    ext y
    rw [sq]; rhs; rw [h y]
  simp only [mul_sum]
  simp only [mean_sum,mul_left_comm (corr _) (mass _ _),mean_left,hh]
  unfold mass
  apply sum_congr rfl
  intro b _
  ring

theorem magic_gowers (f : BoolFn V) : fourth f = u3pow f := by
  simp only [fourth,u3pow,row_fourth,gowersSum_step_sq_le]

theorem pauli_normalization {n : ℕ} (f : BoolFn (Fin n → Bit)) :
    (∑ a, ∑ b, weyl f a b ^ 4) / (2:ℝ)^n = (u3pow f : ℝ) ∧
    (∑ a, ∑ b, weyl f a b ^ 4) / (2:ℝ)^(2*n) = (u3pow f : ℝ) / 2^n := by
  rw [← magic_gowers, fourth, avg, two_mul, pow_add, ← div_div]
  simp [weyl_eq,Bit,ZMod.card]

def pauliL1 (f : BoolFn V) := (∑ a, ∑ b, |weyl f a b|) / Fintype.card V

theorem pauli_derivative (f : BoolFn V) :
    pauliL1 f = (avg fun a => ∑ b, |walsh (fun x => phase (diff a f x)) b| : ℚ) := by
  simp [pauliL1,weyl_eq,xi_walsh,avg]

theorem fourth_nonneg (f : BoolFn V) : 0 ≤ fourth f := by
  unfold fourth avg
  positivity

theorem u3_eighth (f : BoolFn V) : u3 f ^ 8 = (u3pow f : ℝ) := by
  have h : 0 ≤ (u3pow f : ℝ) := by rw [← magic_gowers]; exact_mod_cast fourth_nonneg f
  rw [u3,← Real.rpow_mul_natCast h]
  norm_num

theorem magic_log (f : BoolFn V) : magic f = -8 * Real.logb 2 (u3 f) := by
  rw [magic,magic_gowers,← u3_eighth,Real.logb_pow]
  ring

omit [Module Bit V] in
theorem mean_bound (f : BoolFn V) : corr f ^ 8 ≤ u3pow f := by
  rw [show 8 = 2*4 by decide,pow_mul,gowersSum_step_sq_le]
  refine le_trans (jensen 2 _ (by rw [← gowersSum_step_sq_le]; positivity)) ?_
  apply avg_mono
  intro a
  simp only [show 2^2 = 2*2 by decide,pow_mul,gowersSum_step_sq_le]
  simpa only [gowersSum_step_sq_le] using avg_sq (fun b => corr (diff b (diff a f)))

def density (f : BoolFn V) : ℝ := ((univ.filter fun x => f x = 1).card : ℝ) / Fintype.card V

omit [Module Bit V] in
theorem mean_density (f : BoolFn V) : (corr f : ℝ) = 1 - 2*density f := by
  have h (x : V) : phase (f x) = 1 - 2*(if f x = 1 then (1:ℚ) else 0) := by
    rcases bit_cases (f x) with h|h <;> norm_num [h,phase]
  simp only [corr,avg,h,sum_sub_distrib,← mul_sum,← sum_filter,sum_const,card_univ,
    nsmul_eq_mul,mul_one,density]
  push_cast
  field_simp

theorem sparse (f : BoolFn V) (hp : density f < 1/2) :
    1 - 2*density f ≤ u3 f ∧ magic f ≤ -8 * Real.logb 2 (1 - 2*density f) := by
  have hv : 0 ≤ (u3pow f : ℝ) := by rw [← magic_gowers]; exact_mod_cast fourth_nonneg f
  have hu : 1 - 2*density f ≤ u3 f := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by unfold u3; positivity)
    rw [u3_eighth,← mean_density]
    exact_mod_cast mean_bound f
  rw [magic_log]
  exact ⟨hu,mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le (by norm_num) (by linarith) hu)
    (by norm_num)⟩

end
end RhoFloor.Track79
