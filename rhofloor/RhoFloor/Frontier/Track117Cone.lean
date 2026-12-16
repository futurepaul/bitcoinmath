module
public import RhoFloor.Frontier.Track113Rational
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace RhoFloor.Track117
open Real Finset Filter Topology
open scoped Classical

-- Coordinates in the basis consisting of 1 and the family b.
variable {I J : Type} [Fintype I] [Fintype J]

def value (b : I → ℝ) (x : ℚ × (I → ℚ)) : ℝ :=
  x.1 + ∑ i, (x.2 i : ℝ)*b i

def shear (r : ℚ) (q : I → ℚ) (x : ℚ × (I → ℚ)) :=
  let s := x.1 + ∑ i, x.2 i*q i
  (s, fun i => x.2 i + r*s)

def basisValue (a : ℝ) (b : I → ℝ) (x : ℚ × (I → ℚ)) : ℝ :=
  x.1*a + ∑ i, (x.2 i : ℝ)*b i

theorem positive_shear (b : I → ℝ) (q : I → ℚ) (r : ℚ) (x : ℚ × (I → ℚ)) :
    let d := fun i => b i - q i
    basisValue (1-r*∑ i, d i) d (shear r q x) = value b x := by
  simp only [basisValue,shear,value]
  push_cast
  simp only [add_mul,sum_add_distrib,← mul_sum,mul_sub,sum_sub_distrib,mul_assoc]
  ring

theorem shear_injective (q : I → ℚ) (r : ℚ) : Function.Injective (shear r q) := by
  intro x y h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  simp only [shear] at a b
  rw [a] at b
  have c : x.2 = y.2 := funext fun i => add_right_cancel (congrFun b i)
  rw [c] at a
  exact Prod.ext (add_right_cancel a) c

theorem below_rational (x : ℝ) :
    ∃ q : ℕ → ℚ, (∀ n, (q n : ℝ) < x) ∧ Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
  choose q h using fun n : ℕ => exists_rat_btwn (show x-((n:ℝ)+1)⁻¹ < x by
    exact sub_lt_self _ (by positivity))
  refine ⟨q,fun n => (h n).2,?_⟩
  have a : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := x)).sub a) tendsto_const_nhds
    (fun n => (h n).1.le) (fun n => (h n).2.le)

theorem positive_basis (b : I → ℝ) (x : J → ℚ × (I → ℚ)) (pos : ∀ j, 0 < value b (x j)) :
    ∃ r : ℚ, ∃ q : I → ℚ, let d := fun i => b i - q i
      0 < 1-r*∑ i, d i ∧ (∀ i, 0 < d i) ∧
      ∀ j, 0 < (shear r q (x j)).1 ∧ (∀ i, 0 < (shear r q (x j)).2 i) ∧
        basisValue (1-r*∑ i, d i) d (shear r q (x j)) = value b (x j) := by
  have large : ∀ᶠ n : ℕ in atTop, ∀ j i, 0 < ((x j).2 i:ℝ) + n*value b (x j) := by
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro i
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (-((x j).2 i:ℝ)/value b (x j)))] with n hn
    have h := (div_lt_iff₀ (pos j)).mp hn
    linarith
  obtain ⟨r,hr⟩ := large.exists
  choose f lower tend using fun i => below_rational (b i)
  let q := fun n i => f i n
  have lim (j) : Tendsto (fun n => ((shear r (q n) (x j)).1:ℝ)) atTop (𝓝 (value b (x j))) := by
    simp only [shear,value,q]
    push_cast
    exact tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (tend i))
  have lim0 : Tendsto (fun n => 1-(r:ℝ)*∑ i, (b i - q n i)) atTop (𝓝 1) := by
    have a := tendsto_finsetSum univ fun i _ =>
      (tendsto_const_nhds (x := b i)).sub (tend i)
    simpa [q] using (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (r:ℝ))).mul a)
  have coeff : ∀ᶠ n in atTop, ∀ j i, 0 < (shear r (q n) (x j)).2 i := by
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro i
    have h := (tendsto_const_nhds (x := ((x j).2 i:ℝ))).add
      ((tendsto_const_nhds (x := (r:ℝ))).mul (lim j))
    filter_upwards [h.eventually (lt_mem_nhds (hr j i))] with n hn
    change 0 < (x j).2 i + (r:ℚ) * (shear r (q n) (x j)).1
    exact_mod_cast hn
  have lead : ∀ᶠ n in atTop, ∀ j, 0 < (shear r (q n) (x j)).1 := by
    rw [eventually_all]
    intro j
    filter_upwards [(lim j).eventually (lt_mem_nhds (pos j))] with n hn
    exact_mod_cast hn
  obtain ⟨n,h,a,c⟩ := ((lim0.eventually (lt_mem_nhds zero_lt_one)).and (lead.and coeff)).exists
  refine ⟨r,q n,?_,fun i => sub_pos.mpr (lower i n),fun j => ⟨a j,c j,positive_shear ..⟩⟩
  simpa using h

def terminal (oneCoord x : ℚ × (I → ℚ)) : ℚ :=
  (x.1 + ∑ i, x.2 i)/(oneCoord.1 + ∑ i, oneCoord.2 i)

theorem final_cone (u x : ℚ × (I → ℚ)) (unit : 0 < u.1 ∧ ∀ i, 0 < u.2 i)
    (pos : 0 < x.1 ∧ ∀ i, 0 < x.2 i) : terminal u u = 1 ∧ 0 < terminal u x := by
  have a := add_pos_of_pos_of_nonneg unit.1 (sum_nonneg (s := univ) fun i _ => (unit.2 i).le)
  have b := add_pos_of_pos_of_nonneg pos.1 (sum_nonneg (s := univ) fun i _ => (pos.2 i).le)
  exact ⟨div_self a.ne',div_pos b a⟩

def quadratic (x : ℚ × ℚ) := (x.1:ℝ)*(√2-1) + x.2*(2-√2)
def average (x : ℚ × ℚ) := (x.1+x.2)/2

theorem quadratic_basis : Function.Injective quadratic := by
  intro x y h
  unfold quadratic at h
  by_cases e : x.1-x.2 = y.1-y.2
  · have a : (x.1:ℝ)-x.2 = y.1-y.2 := by exact_mod_cast e
    have b : (x.2:ℝ) = y.2 := by nlinarith [congrArg (fun z => z * √2) a]
    exact Prod.ext (by exact_mod_cast (show (x.1:ℝ) = y.1 by linarith)) (by exact_mod_cast b)
  exfalso
  apply irrational_sqrt_two.ne_rat ((x.1-2*x.2-y.1+2*y.2)/(x.1-x.2-(y.1-y.2)))
  rw [Rat.cast_div,eq_div_iff (by exact_mod_cast sub_ne_zero.mpr e : ((x.1-x.2-(y.1-y.2) : ℚ):ℝ) ≠ 0)]
  push_cast
  linarith

theorem cone_counterexample : 0 < √2-1 ∧ 0 < 2-√2 ∧
    quadratic (1,1) = 1 ∧ average (1,1) = 1 ∧
    (∀ x : ℚ × ℚ, 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ average x) ∧
    quadratic (-4/7,3/7) = 10/7-√2 ∧ 0 < 10/7-√2 ∧ average (-4/7,3/7) = -1/14 := by
  have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have a := sqrt_nonneg (2:ℝ)
  refine ⟨by nlinarith,by nlinarith,?_,?_,?_,?_,by nlinarith,?_⟩
  · norm_num [quadratic]
  · norm_num [average]
  · intro x l r; unfold average; positivity
  · norm_num [quadratic]; ring
  norm_num [average]

end RhoFloor.Track117
