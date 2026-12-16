module
public import RhoFloor.Frontier.Track110Mass

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

def lam : ℝ := 459/100000
def delta : ℝ := 111/1250

theorem moment_powers :
    (2:ℕ)^1377 * 1000000^100000 < 1009591^100000 ∧
    (1000000:ℕ)^100000 < 943301^100000 * 2^8421 := by decide +kernel

theorem moment_rates :
    (2:ℝ)^(3*lam) < 1009591/1000000 ∧
    (2:ℝ)^(-(delta-lam)) < 943301/1000000 := by
  constructor
  · apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 100000 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num),show 3*lam*(↑(100000:ℕ)) = 1377 by unfold lam; norm_num,
      Real.rpow_ofNat,div_pow,lt_div_iff₀ (by positivity)]
    simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using (Nat.cast_lt (α := ℝ)).mpr moment_powers.1
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 100000 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),
    show -(delta-lam)*(↑(100000:ℕ)) = -8421 by unfold delta lam; norm_num,
    Real.rpow_neg (by norm_num),Real.rpow_ofNat,div_pow,← one_div,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using (Nat.cast_lt (α := ℝ)).mpr moment_powers.2

theorem strict_slack :
    let B := (2:ℝ)^(3*lam)
    let Z := (2:ℝ)^(-(delta-lam))
    B*(1+Z)/2 < 1 ∧ B/2+B^2*(1+Z)/4 < 1 ∧ Z < 1 ∧ 6*lam < 1 := by
  intro B Z
  have b : B < 1009591/1000000 := moment_rates.1
  have z : Z < 943301/1000000 := moment_rates.2
  have hb : 0 < B := by unfold B; positivity
  have hz : 0 < Z := by unfold Z; positivity
  refine ⟨?_,?_,by linarith,by unfold lam; norm_num⟩
  · calc
      _ ≤ (1009591/1000000:ℝ)*(1+943301/1000000)/2 := by gcongr
      _ < 1 := by norm_num
  calc
    _ ≤ (1009591/1000000:ℝ)/2+(1009591/1000000)^2*(1+943301/1000000)/4 := by gcongr
    _ < 1 := by norm_num

/-- The rank-two fork may stop after one fresh test. At rank one
a known first answer of one needs no fresh test at all. -/
inductive Exposure : ℕ → ℝ → Prop where
  | stop : Exposure 0 1
  | known {i x} (child : Exposure i x) : Exposure (i+1) x
  | idle {i x} (child : Exposure i x) : Exposure (i+1) (2^(-(delta-lam))*x)
  | one {i x y} (active : Exposure i x) (inactive : Exposure i y) :
      Exposure (i+1) (2^(3*lam)*(x+2^(-(delta-lam))*y)/2)
  | two {i x y z} (early : Exposure i x) (late : Exposure i y) (inactive : Exposure i z) :
      Exposure (i+1) (2^(3*lam)*x/2+((2:ℝ)^(3*lam))^2*(y+2^(-(delta-lam))*z)/4)

theorem moment_induction {i : ℕ} {x : ℝ} (tree : Exposure i x) : x ≤ 1 := by
  obtain ⟨one,two,idle,_⟩ := strict_slack
  induction tree with
  | stop => exact le_rfl
  | known _ ih => exact ih
  | idle _ ih => exact (mul_le_of_le_one_right (by positivity) ih).trans idle.le
  | one _ _ hx hy =>
    calc
      _ ≤ (2:ℝ)^(3*lam)*(1+2^(-(delta-lam))*1)/2 := by gcongr
      _ ≤ 1 := by simpa using one.le
  | two _ _ _ hx hy hz =>
    calc
      _ ≤ (2:ℝ)^(3*lam)*1/2+((2:ℝ)^(3*lam))^2*(1+2^(-(delta-lam))*1)/4 := by gcongr
      _ ≤ 1 := by simpa using two.le

theorem valid_moment {X : Type} (S : Finset X) (p f b u : X → ℝ) (i : ℕ)
    (positive : ∀ x ∈ S, 0 ≤ p x) (rank : ∀ x ∈ S, b x ≤ u x)
    (tree : Exposure i (∑ x ∈ S, p x*2^(3*lam*f x-(delta-lam)*u x))) :
    ∑ x ∈ S, p x*(2:ℝ)^(lam*(3*f x+b x)-delta*u x) ≤ 1 := by
  refine le_trans (sum_le_sum ?_) (moment_induction tree)
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (positive x hx)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold lam
  linarith [rank x hx]

end
end RhoFloor.Track110
