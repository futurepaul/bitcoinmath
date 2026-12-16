module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track101
open Real Filter Topology Finset

-- r = 2^(-2ν). The potential pays for all future rounding at once.
theorem decay {r κ C P B : ℝ} (hr : 0 < r) (gap : 1 < r*κ^2)
    (hc : 0 ≤ C) (hb : 1 ≤ B) (L : ℕ → ℝ)
    (init : L 0 ≤ C*P^2*B^2)
    (step : ∀ i, L (i+1) ≤ r*L i + C*(P/κ^i)^2) (l : ℕ) :
    L l ≤ (C+C*κ^2/(r*κ^2-1))*P^2*B^2*r^l := by
  have hk : κ ≠ 0 := by intro h; norm_num [h] at gap
  let F := C*κ^2/(r*κ^2-1)
  have hf : 0 ≤ F := div_nonneg (by positivity) (by linarith)
  have eq : C+F/κ^2 = r*F := by
    unfold F
    have h : r*κ^2-1 ≠ 0 := by linarith
    apply mul_right_cancel₀ h
    rw [add_mul,div_mul_eq_mul_div,mul_assoc,div_mul_cancel₀ _ h]
    field_simp
    ring
  suffices L l + F*(P/κ^l)^2 ≤ (C+F)*P^2*B^2*r^l from
    (le_add_of_nonneg_right (by positivity)).trans this
  induction l with
  | zero =>
    simp only [pow_zero,div_one,mul_one]
    nlinarith only [init,mul_le_mul_of_nonneg_left (by nlinarith : (1:ℝ) ≤ B^2)
      (show 0 ≤ F*P^2 by positivity)]
  | succ i ih =>
    have e : F*(P/κ^(i+1))^2 = F/κ^2*(P/κ^i)^2 := by rw [pow_succ]; ring
    rw [e,pow_succ r]
    linarith only [step i, mul_le_mul_of_nonneg_left ih hr.le,
      congrArg (fun t => t*(P/κ^i)^2) eq]

theorem node_load {r κ C P B L : ℝ} (hr : 1 ≤ κ*r) (hk : 1 ≤ κ)
    (hp : 0 < P) (hc : 0 ≤ C) (hb : 1 ≤ B) (i : ℕ)
    (energy : L ≤ C*P^2*B^2*r^i) {I : Type} [Fintype I] (f : I → ℝ)
    (localBound : ∑ v, f v^2 ≤ C*(P/κ^i+L/(P/κ^i))) :
    ∑ v, f v^2 ≤ C*(1+C)*P*B^2*(κ*r)^i := by
  have hk' : 0 < κ := by linarith
  have h : P/κ^i ≤ P*B^2*(κ*r)^i := by
    apply (div_le_self hp.le (one_le_pow₀ hk)).trans
    exact (le_mul_of_one_le_right hp.le (one_le_pow₀ hb)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr))
  have e : L/(P/κ^i) ≤ C*P*B^2*(κ*r)^i := by
    rw [div_le_iff₀ (by positivity),mul_pow]
    apply energy.trans
    apply le_of_eq
    field_simp
  linarith only [localBound,mul_le_mul_of_nonneg_left h hc,mul_le_mul_of_nonneg_left e hc]

theorem heavy_tail {I : Type} [Fintype I] (f : I → ℝ) (G : ℝ) (hg : 0 ≤ G) :
    (∑ v with G < f v, f v)*G ≤ ∑ v, f v^2 := by
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun v => G < f v) univ) (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro v hv
  have h := (mem_filter.mp hv).2
  nlinarith

theorem layers {M R : ℝ} (hm : 0 ≤ M) (hr : 1 < R) (l : ℕ) (S : ℕ → ℝ)
    (h : ∀ i ≤ l, S i ≤ M*R^i) :
    (∑ i ∈ range (l+1), S i) ≤ M*R^l*(R/(R-1)) := by
  calc
    _ ≤ ∑ i ∈ range (l+1), M*R^i := sum_le_sum fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = M*∑ i ∈ range (l+1), R^i := (mul_sum ..).symm
    _ ≤ _ := by
      rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < R-1),mul_assoc,geom_sum_mul,pow_succ]
      linarith

theorem exposure_cost {P B q G K C X : ℝ} (hp : 0 ≤ P) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hq : 0 < q) (hg : 0 < G) (budget : B*K ≤ G*q)
    (tail : X*G ≤ C*P*B^2*K/q^2) : X ≤ C*P*B/q := by
  apply le_of_mul_le_mul_right _ hg
  apply tail.trans
  rw [div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left budget (show 0 ≤ C*P*B by positivity)
  field_simp
  linarith only [h]

theorem root_cauchy {I : Type} [Fintype I] (d : ℕ) (f : I → Fin d → ℝ) :
    ∑ h, (∑ v, f h v)^2 ≤ d*∑ h, ∑ v, f h v^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d => (1:ℝ)) (f h)

theorem root_triangle {I : Type} [Fintype I] (f : ℕ → I → ℝ) (l : ℕ) :
    √(∑ h, (∑ i ∈ range l, f i h)^2) ≤ ∑ i ∈ range l, √(∑ h, f i h^2) := by
  induction l with
  | zero => simp
  | succ i ih =>
    let g h := ∑ j ∈ range i, f j h
    have hg : 0 ≤ ∑ x, g x^2 := sum_nonneg fun _ _ => sq_nonneg _
    have hf : 0 ≤ ∑ x, f i x^2 := sum_nonneg fun _ _ => sq_nonneg _
    have e := sum_mul_sq_le_sq_mul_sq univ g (f i)
    have e' := sqrt_le_sqrt e
    rw [sqrt_sq_eq_abs,sqrt_mul (by positivity)] at e'
    have h := (le_abs_self _).trans e'
    have t : √(∑ x, (g x+f i x)^2) ≤ √(∑ x, g x^2)+√(∑ x, f i x^2) := by
      apply sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      simp_rw [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
      nlinarith only [h, sq_sqrt hg, sq_sqrt hf]
    simp_rw [sum_range_succ]
    exact t.trans (add_le_add_left ih _)

theorem ordinary_root {I : Type} [Fintype I] (f : ℕ → I → ℝ) {M r : ℝ}
    (hm : 0 ≤ M) (hr : 0 < r) (hr' : r < 1) (l : ℕ)
    (h : ∀ i < l, ∑ x, f i x^2 ≤ M*r^(2*i)) :
    √(∑ x, (∑ i ∈ range l, f i x)^2) ≤ √M/(1-r) := by
  apply (root_triangle f l).trans
  calc
    _ ≤ ∑ i ∈ range l, √M*r^i := by
      apply sum_le_sum
      intro i hi
      apply (sqrt_le_sqrt (h i (mem_range.mp hi))).trans
      rw [mul_comm 2 i,pow_mul,sqrt_mul hm,sqrt_sq (by positivity)]
    _ ≤ _ := by
      rw [← mul_sum,le_div_iff₀ (by linarith : 0 < 1-r),mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (by linarith [geom_sum_mul r l, pow_pos hr l])

theorem clock_powers {k ν : ℝ} (hν : 0 < ν) (hk : 2*ν < k) (ε : ℝ) :
    (1/2)*(k/ν)+ε = k/(2*ν)+ε ∧ (1/2)*(k/ν+2)+ε = 1+k/(2*ν)+ε ∧ ν/k < 1/2 := by
  have : 0 < k := by linarith
  refine ⟨by ring,by ring,?_⟩
  rw [div_lt_iff₀ this]
  linarith

-- Sum the actual heavy sets over all heights. Heights may have different
-- populations (zero padding is harmless). G denotes the exposure threshold.
theorem tree_exposure {I : Type} [Fintype I] (f : ℕ → I → ℝ)
    {P B q G κ r C : ℝ} (l : ℕ) (hp : 0 ≤ P) (hb : 0 ≤ B) (hq : 0 < q)
    (hg : 0 < G) (hk : 0 < κ) (hc : 0 ≤ C) (gap : 1 < κ*r)
    (shrink : r^l ≤ 1/q^2) (budget : B*κ^l ≤ G*q)
    (load : ∀ i ≤ l, (∑ v, f i v^2) ≤ C*P*B^2*(κ*r)^i) :
    let D := C*(κ*r/(κ*r-1))
    let X := ∑ i ∈ range (l+1), ∑ v with G < f i v, f i v
    X*G ≤ D*P*B^2*κ^l/q^2 ∧ X ≤ D*P*B/q := by
  intro D X
  have pos : 0 < κ*r := by linarith
  have d : 0 ≤ D := mul_nonneg hc (div_nonneg pos.le (by linarith))
  have tail : X*G ≤ D*P*B^2*κ^l/q^2 := by
    unfold X
    rw [sum_mul]
    calc
      _ ≤ ∑ i ∈ range (l+1), ∑ v, f i v^2 := sum_le_sum fun i _ => heavy_tail (f i) G hg.le
      _ ≤ C*P*B^2*(κ*r)^l*(κ*r/(κ*r-1)) := layers (by positivity) gap l _ load
      _ = D*P*B^2*κ^l*r^l := by unfold D; rw [mul_pow]; ring
      _ ≤ _ := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left shrink (by positivity)
  exact ⟨tail,exposure_cost hp hb d hq hg budget tail⟩

theorem ordinary_exposure {I : Type} [Fintype I] (f : I → ℝ)
    {P B K q G C : ℝ} (hp : 0 ≤ P) (hb : 0 ≤ B) (hq : 0 < q)
    (hg : 0 < G) (hc : 0 ≤ C) (budget : B*K*q ≤ G)
    (load : (∑ v, f v^2) ≤ C*P*K*B^2) :
    (∑ v with G < f v, f v) ≤ C*P*B/q := by
  have h := (heavy_tail f G hg.le).trans load
  apply le_of_mul_le_mul_right _ hg
  rw [div_mul_eq_mul_div,le_div_iff₀ hq]
  linarith only [mul_le_mul_of_nonneg_right h hq.le,
    mul_le_mul_of_nonneg_left budget (show 0 ≤ C*P*B by positivity)]

theorem boundary_budget {w q p B K u : ℝ} (hq : 0 < q) (hu : 0 < u)
    (scale : q^p ≤ w/u) (level : K ≤ q^p) (hk : 0 ≤ K)
    (blockSize : B ≤ q*u) : B*K ≤ w*q := by
  have h := (le_div_iff₀ hu).mp (level.trans scale)
  linarith only [mul_le_mul_of_nonneg_right blockSize hk, mul_le_mul_of_nonneg_left h hq.le]

theorem load_model :
    (∀ i ≤ 1, ∑ _v : Fin 2, (3:ℝ)^2 ≤ 1*8*2^2*(8*(1/4))^i) ∧
    ((1:ℝ)/4)^1 ≤ 1/2^2 ∧ (2:ℝ)*8^1 ≤ 8*2 ∧ (2:ℝ)*8^1*2 ≤ 32 := by
  refine ⟨?_,by norm_num,by norm_num,by norm_num⟩
  intro i h
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl <;> norm_num

end RhoFloor.Track101
