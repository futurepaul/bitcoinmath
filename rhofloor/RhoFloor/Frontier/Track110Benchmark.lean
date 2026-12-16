module
public import RhoFloor.Frontier.Track110Holder
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

/-- Multiplicative form of D₂(q ∥ 1/d) = q. -/
def divergence (d q : ℝ) := (d*q/2)^q * (d*(1-q)/(d-1))^(1-q)

def ratioTest (d j : ℕ) :=
  ((d*j)^j * (d*(10000-j))^(10000-j),20000^j * (10000*(d-1))^(10000-j))

theorem benchmark_powers :
    (ratioTest 4 1017).2 < (ratioTest 4 1017).1 ∧
    (ratioTest 4 1018).1 < (ratioTest 4 1018).2 ∧
    (ratioTest 2 2270).2 < (ratioTest 2 2270).1 ∧
    (ratioTest 2 2271).1 < (ratioTest 2 2271).2 := by decide +kernel

theorem clear_divergence (d j : ℕ) (hd : 1 < d) (hj : j < 10000) :
    divergence d (j/10000)^10000 = ((ratioTest d j).1:ℝ)/(ratioTest d j).2 := by
  have hh : (1:ℝ) < d := by exact_mod_cast hd
  have hj' : (j:ℝ) < 10000 := by exact_mod_cast hj
  unfold divergence ratioTest
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast (by exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)),
    Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    show (1-(j:ℝ)/10000)*10000 = ↑(10000-j : ℕ) by
      rw [Nat.cast_sub hj.le,Nat.cast_ofNat]; ring,
    Real.rpow_natCast,Real.rpow_natCast]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hd.le,Nat.cast_sub hj.le,Nat.cast_one,Nat.cast_ofNat]
  rw [show (d:ℝ)*(j/10000)/2 = (d*j)/20000 by ring,
    show (d:ℝ)*(1-j/10000)/(d-1) = d*(10000-j)/(10000*(d-1)) by field_simp,
    div_pow,div_pow,div_mul_div_comm]

theorem bracket_root (d j k : ℕ) (hd : 1 < d) (hj : 0 < j) (ord : j < k)
    (hk : k < 10000) (lo : (ratioTest d j).2 < (ratioTest d j).1)
    (hi : (ratioTest d k).1 < (ratioTest d k).2) :
    ∃ q : ℝ, j/10000 < q ∧ q < k/10000 ∧ divergence d q = 1 := by
  have hp (i : ℕ) : (0:ℝ) < (ratioTest d i).2 := by
    have : 0 < d-1 := by omega
    simp only [ratioTest]
    positivity
  have low : 1 < divergence d (j/10000) := by
    apply lt_of_pow_lt_pow_left₀ 10000 (by
      unfold divergence
      have : (j:ℝ) < 10000 := by exact_mod_cast ord.trans hk
      have : (1:ℝ) < d := by exact_mod_cast hd
      have : 0 < 1 - (j:ℝ)/10000 := by linarith
      positivity)
    rw [one_pow,clear_divergence d j hd (ord.trans hk),lt_div_iff₀ (hp _),one_mul]
    exact_mod_cast lo
  have high : divergence d (k/10000) < 1 := by
    apply lt_of_pow_lt_pow_left₀ 10000 (by norm_num)
    rw [one_pow,clear_divergence d k hd hk,div_lt_iff₀ (hp _),one_mul]
    exact_mod_cast hi
  have ord' : (j:ℝ)/10000 ≤ k/10000 := by gcongr
  have cont : ContinuousOn (divergence d) (Set.Icc ((j:ℝ)/10000) (k/10000)) := by
    intro x hx
    have : (1:ℝ) < d := by exact_mod_cast hd
    have ax : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have bx : 0 < 1-x := by linarith [hx.2,show (k:ℝ) < 10000 by exact_mod_cast hk]
    apply ContinuousAt.continuousWithinAt
    unfold divergence
    apply ContinuousAt.mul <;> apply ContinuousAt.rpow <;> first | fun_prop | right; positivity
  obtain ⟨q,hq,eq⟩ := intermediate_value_Ioo' ord' cont ⟨high,low⟩
  exact ⟨q,hq.1,hq.2,eq⟩

theorem optimal_brackets :
    (∃ q : ℝ, 1017/10000 < q ∧ q < 1018/10000 ∧ divergence 4 q = 1) ∧
    (∃ q : ℝ, 2270/10000 < q ∧ q < 2271/10000 ∧ divergence 2 q = 1) := by
  obtain ⟨a,b,c,d⟩ := benchmark_powers
  constructor
  · simpa only [Nat.cast_ofNat] using bracket_root _ _ _ (by decide) (by decide)
      (by decide) (by decide) a b
  simpa only [Nat.cast_ofNat] using bracket_root _ _ _ (by decide) (by decide)
    (by decide) (by decide) c d

/-- With r = 2^(-a), the inequality is G ≤ q and equality is attained
at the displayed odds ratio. -/
theorem optimal_holder (d q : ℝ) (hd : 1 < d) (hq : 0 < q) (small : q < 1/d)
    (root : divergence d q = 1) :
    let r := q*(d-1)/(1-q)
    0 < r ∧ r < 1 ∧ (r/2)^q = (r+d-1)/d ∧
    ∀ t : ℝ, 0 < t → (t/2)^q ≤ (t+d-1)/d := by
  intro r
  have dp : 0 < d := by linarith
  have h := (lt_div_iff₀ dp).mp small
  have v : 0 < 1-q := by nlinarith
  have rp : 0 < r := by unfold r; positivity
  have e (t : ℝ) (ht : 0 < t) :
      (t/2)^q = (t/(d*q))^q * ((d-1)/(d*(1-q)))^(1-q) := by
    conv_rhs => rw [← one_mul (_ * _)]; lhs; rw [← root]
    unfold divergence
    rw [mul_mul_mul_comm,← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      show d*q/2*(t/(d*q)) = t/2 by field_simp,
      show d*(1-q)/(d-1)*((d-1)/(d*(1-q))) = 1 by field_simp,Real.one_rpow,mul_one]
  refine ⟨rp,(div_lt_iff₀ v).mpr (by linarith),?_,fun t ht => ?_⟩
  · rw [e r rp,show r/(d*q) = (d-1)/(d*(1-q)) by unfold r; field_simp,
      ← Real.rpow_add (by positivity),add_sub_cancel,Real.rpow_one]
    unfold r
    field_simp
    ring
  rw [e t ht]
  refine (Real.geom_mean_le_arith_mean2_weighted hq.le v.le
    (by positivity) (by positivity) (by ring)).trans (le_of_eq ?_)
  field_simp
  ring

end
end RhoFloor.Track110
