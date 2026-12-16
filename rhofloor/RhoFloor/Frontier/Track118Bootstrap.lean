module
public import RhoFloor.Frontier.Track116Tails

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

open Real

def essential (c : Bool → Bool → Bool) :=
  (decide (∃ b, c false b ≠ c true b)).toNat +
  (decide (∃ b, c b false ≠ c b true)).toNat

theorem essential_law :
    #{c : Bool → Bool → Bool | essential c = 0} = 2 ∧
    #{c : Bool → Bool → Bool | essential c = 1} = 4 ∧
    #{c : Bool → Bool → Bool | essential c = 2} = 10 := by decide +kernel

def progeny (u y : ℝ) := (1+u)*(1+3/2*y+5/8*y^2)

theorem independent_unfolding (u y : ℝ) :
    (1+u)*(2+4*(1+y)+10*(1+y)^2)/16 = progeny u y := by
  unfold progeny; ring

theorem downward_quantile (D m r i : ℕ) (pos : 0 < m) (fit : r ≤ m)
    (uniform : i < r*D) : i < m*(r*(D/m)+min r (D%m)) :=
  uniform.trans_le (modular_cdf _ _ _ pos fit)

theorem independent_product {X Y : Type} [Fintype X] [Fintype Y] (w : ℝ)
    (a : X → ℕ) (b : Y → ℕ) :
    (∑ x, ∑ y, w^(a x+b y)) = (∑ x, w^a x)*(∑ y, w^b y) := by
  simp only [pow_add,sum_mul_sum]

-- A quadratic barrier absorbs all nonlinear errors locally.
def barrier (u x : ℝ) := 4*x-2*u+128*x^2

theorem drift (u x y : ℝ) (hu : 0 ≤ u) (base : u ≤ x) (small : 1024*x ≤ 1)
    (lo : 0 ≤ y) (hi : y ≤ barrier u x) :
    0 ≤ progeny u y - 1 - y ∧ progeny u y - 1 - y ≤ 2*x+128*x^2 := by
  unfold barrier at hi
  unfold progeny
  have px := hu.trans base
  have yx : y ≤ 5*x := by nlinarith
  have cross : u*y ≤ 5*x^2 := by nlinarith [mul_le_mul base yx lo px]
  have yy : y^2 ≤ 25*x^2 := by nlinarith
  have rem := mul_le_mul_of_nonneg_right (show u ≤ 1/2 by linarith) (sq_nonneg y)
  constructor
  · nlinarith [mul_nonneg hu (sq_nonneg y)]
  nlinarith

def perturb (S t : ℝ) := √(t/S)/1024

theorem perturb_square (S t : ℝ) (pos : 0 < S) (lo : 0 ≤ t) :
    1024^2 * S * perturb S t ^ 2 = t := by
  unfold perturb
  rw [div_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem barrier_step (S m u : ℝ) (pos : 0 < S) (lo : 0 ≤ m) :
    barrier u (perturb S m) + (2*perturb S m+128*perturb S m^2)/(m+1) ≤
      barrier u (perturb S (m+1)) := by
  let x := perturb S m
  let z := perturb S (m+1)
  have non : 0 ≤ x := by unfold x perturb; positivity
  have zn : 0 ≤ z := by unfold z perturb; positivity
  have id : z^2*m = x^2*(m+1) := by
    apply mul_left_cancel₀ (show (1024:ℝ)^2 * S ≠ 0 by positivity)
    rw [← mul_assoc,← mul_assoc _ (x^2),perturb_square S _ pos (by positivity),
      perturb_square S m pos lo,mul_comm]
  have xz : x^2 ≤ z^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (1024:ℝ)^2*S by positivity)
    rw [perturb_square S m pos lo,perturb_square S (m+1) pos (by positivity)]
    linarith
  have sq : (z^2-x^2)*(m+1) ≥ x^2 := by nlinarith
  have linear : 2*x ≤ 4*(z-x)*(m+1) := by
    by_cases zero : z+x = 0
    · have : x = 0 := by linarith
      have : z = 0 := by linarith
      nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < z+x from lt_of_le_of_ne (add_nonneg zn non) (Ne.symm zero))
    nlinarith [sq_nonneg (z-x)]
  change barrier u x + (2*x+128*x^2)/(m+1) ≤ barrier u z
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  unfold barrier
  nlinarith

theorem modular_bootstrap (S h : ℕ) (pos : 0 < h) (room : h ≤ S) (y : ℕ → ℝ)
    (init : y h = 0)
    (step : ∀ m, h ≤ m → m < S → y (m+1) = y m +
      (progeny (perturb S h) (y m)-1-y m)/(m+1:ℝ)) :
    (∀ m, h ≤ m → m ≤ S → 0 ≤ y m ∧ y m ≤ barrier (perturb S h) (perturb S m)) ∧
    progeny (perturb S h) (y S) < 2 := by
  have sp : 0 < (S:ℝ) := by exact_mod_cast pos.trans_le room
  have up : 0 ≤ perturb S h := by unfold perturb; positivity
  have mono (m : ℕ) (hm : h ≤ m) : perturb S h ≤ perturb S m := by
    unfold perturb; gcongr
  have small (m : ℕ) (hm : m ≤ S) : 1024*perturb S m ≤ 1 := by
    have b : (m:ℝ)/S ≤ 1 := (div_le_one sp).mpr (by exact_mod_cast hm)
    unfold perturb
    linarith [Real.sqrt_le_sqrt b,Real.sqrt_one]
  have main (m : ℕ) (hm : h ≤ m) (le : m ≤ S) :
      0 ≤ y m ∧ y m ≤ barrier (perturb S h) (perturb S m) := by
    induction m,hm using Nat.le_induction with
    | base => rw [init]; unfold barrier; constructor <;> nlinarith
    | succ m hm ih =>
      obtain ⟨lo,hi⟩ := ih (by omega)
      obtain ⟨a,b⟩ := drift _ _ _ up (mono m hm) (small m (by omega)) lo hi
      rw [step _ hm le]
      push_cast
      exact ⟨add_nonneg lo (div_nonneg a (by positivity)),
        (add_le_add hi (div_le_div_of_nonneg_right b (by positivity))).trans
          (barrier_step _ _ _ sp (by positivity))⟩
  obtain ⟨lo,hi⟩ := main S room le_rfl
  have d := (drift _ _ _ up (mono S room) (small S le_rfl) lo hi).2
  have t : perturb S S = 1/1024 := by simp [perturb,sp.ne']
  refine ⟨main,?_⟩
  unfold barrier at hi
  rw [t] at hi d
  linarith

theorem modular_markov {X : Type} [Fintype X] (cone tree : X → ℕ) (H h : ℕ)
    (coupled : ∀ i, cone i ≤ h+tree i) (u : ℝ) (pos : 0 ≤ u)
    (gf : (∑ i, (1+u)^tree i) ≤ 2*Fintype.card X) :
    (#{i | H < cone i} : ℝ)*(1+u)^(H-h) ≤ 2*Fintype.card X := by
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ gf
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => H < cone i) univ) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro i hi
  exact pow_le_pow_right₀ (by linarith) (by have := (mem_filter.mp hi).2; have := coupled i; omega)

end RhoFloor.Track118
