module
public import RhoFloor.Frontier.Track116Graph
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

open Real

theorem weight_convex : ConvexOn ℝ (Set.Ici (2:ℝ)) (fun z => z*log (z-1)) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := fun z => log (z-1)+z/(z-1)) (f'' := fun z => (z-2)/(z-1)^2)
  · apply continuousOn_id.mul
    exact (continuousOn_id.sub continuousOn_const).log (fun x hx =>
      by change (2:ℝ) ≤ x at hx; change x-1 ≠ 0; linarith)
  · intro x hx
    have h : 2 ≤ x := interior_subset hx
    have ne : x-1 ≠ 0 := by linarith
    have d := (hasDerivAt_id' x).mul (((hasDerivAt_id' x).sub_const 1).log ne)
    convert d.hasDerivWithinAt using 1
    ring
  · intro x hx
    have h : 2 ≤ x := interior_subset hx
    have ne : x-1 ≠ 0 := by linarith
    have d := (hasDerivAt_id' x).sub_const 1
    have e := (d.log ne).add ((hasDerivAt_id' x).div d ne)
    convert e.hasDerivWithinAt using 1
    field_simp
    ring
  intro x hx
  exact div_nonneg (sub_nonneg.mpr (interior_subset hx)) (sq_nonneg _)

theorem jensen_degree {V : Type} [Fintype V] (deg w : V → ℝ) (min : ∀ v, 2 ≤ deg v)
    (pos : ∀ v, 0 ≤ w v) (one : ∑ v, w v = 1) :
    let D := ∑ v, w v*deg v
    D*log (D-1) ≤ ∑ v, w v*(deg v*log (deg v-1)) := by
  exact weight_convex.map_sum_le (fun v _ => pos v) one (fun v _ => min v)

-- Each oriented edge has one reverse, including the two flags of a loop.
theorem stationary {E : Type} [DecidableEq E] (incoming : Finset E) (rev : E)
    (member : rev ∈ incoming) (many : 2 ≤ #incoming) :
    (∑ _ ∈ incoming.erase rev, ((#incoming:ℝ)-1)⁻¹) = 1 := by
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem member,Nat.cast_sub (by omega),Nat.cast_one]
  have h : (2:ℝ) ≤ #incoming := by exact_mod_cast many
  field_simp [show (#incoming:ℝ)-1 ≠ 0 by linarith]

theorem support_entropy {W : Type} [Fintype W] [Nonempty W] (p : W → ℝ)
    (pos : ∀ w, 0 < p w) (total : ∑ w, p w = 1) :
    (∑ w, p w * log (p w)⁻¹) ≤ log (Fintype.card W) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun w _ => (pos w).le) total
    (p := fun w => (p w)⁻¹) (fun w _ => inv_pos.mpr (pos w))
  simpa [smul_eq_mul,show ∀ i, p i ≠ 0 from fun i => (pos i).ne'] using h

theorem entropy_chain {W : Type} [Fintype W] [Nonempty W] (p : W → ℝ) (m : ℝ)
    (r : ℕ) (branch : Fin r → W → ℝ) (pos : ∀ w, 0 < p w) (total : ∑ w, p w = 1)
    (start : 0 < m) (valid : ∀ i w, 0 < branch i w)
    (law : ∀ w, (p w)⁻¹ = m * ∏ i, branch i w)
    (step : ℝ) (mean : ∀ i, step ≤ ∑ w, p w*log (branch i w)) :
    log m + r*step ≤ log (Fintype.card W) := by
  apply le_trans _ (support_entropy p pos total)
  have e (w) : log (p w)⁻¹ = log m + ∑ i, log (branch i w) := by
    rw [law,log_mul start.ne' (prod_pos fun i _ => valid i w).ne',
      log_prod (fun i _ => (valid i w).ne')]
  simp_rw [e,mul_add,mul_sum]
  rw [sum_add_distrib,← sum_mul,total,one_mul,sum_comm]
  exact add_le_add_right (by simpa using sum_le_sum (s := univ) fun i _ => mean i) _

end RhoFloor.Track116
