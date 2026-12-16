module

public import Mathlib.Tactic
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section
noncomputable section
open Finset Module
namespace RhoFloor.Track100

open ProbabilityTheory MeasureTheory
open scoped NNReal

/-- Centered checks in the direction of the deviation. Each has range
of width one. Use the negative check for the atypical uniform tail. -/
theorem check_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : ℕ) (τ : ℝ) (pos : 0 < J) (nonneg : 0 ≤ τ)
    (X : Fin J → Ω → ℝ) (indep : iIndepFun X μ)
    (meas : ∀ i, AEMeasurable (X i) μ) (mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (a : ℝ) (width : ∀ i ω, X i ω ∈ Set.Icc a (a+1)) :
    μ.real {ω | J*τ/4 ≤ ∑ i, X i ω} ≤ Real.exp (-(J*τ^2)/8) := by
  have sub (i : Fin J) (_ : i ∈ univ) : HasSubgaussianMGF (X i) ((1/2 : ℝ≥0)^2) μ := by
    simpa using hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (meas i)
      (Filter.Eventually.of_forall (width i)) (mean i)
  have tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun indep
    (c := fun _ => (1/2 : ℝ≥0)^2) sub (show 0 ≤ (J:ℝ)*τ/4 by positivity)
  apply tail.trans
  rw [Real.exp_le_exp]
  simp
  field_simp
  linarith

theorem light_count {Ω : Type} (S : Finset Ω) (mass : Ω → ℝ) (entropy tail : ℝ)
    (_e : 0 < entropy) (light : ∀ x ∈ S, 1/entropy ≤ mass x)
    (small : ∑ x ∈ S, mass x ≤ tail) : (S.card:ℝ)/entropy ≤ tail := by
  simpa [div_eq_mul_inv] using (sum_le_sum light).trans small

theorem check_examples :
    (∀ _ω : Unit, (0:ℝ) ∈ Set.Icc (0:ℝ) (0+1)) ∧
    (∃ S : Finset Bool, S.Nonempty ∧ (∀ _x ∈ S, (1:ℝ)/2 ≤ 1/2) ∧ ∑ _x ∈ S, (1:ℝ)/2 ≤ 1/2) ∧
    (1:ℝ) ≤ Real.exp 1 ∧ (16:ℝ)*1 ≤ 16*1^2 := by
  exact ⟨by simp,⟨{true},by simp⟩,Real.one_le_exp (by norm_num),by norm_num⟩


theorem tail_instance :
    let μ := Measure.dirac ()
    let X := fun (_ : Fin 1) (_ : Unit) => (0 : ℝ)
    iIndepFun X μ ∧ (∀ i, AEMeasurable (X i) μ) ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      μ.real {ω | (1:ℝ)/4 ≤ ∑ i, X i ω} ≤ Real.exp (-(1:ℝ)/8) := by
  intro μ X
  have ind : iIndepFun X μ := iIndepFun.of_subsingleton
  have meas (i) : AEMeasurable (X i) μ := aemeasurable_const
  have mean (i) : ∫ ω, X i ω ∂μ = 0 := by simp [X]
  refine ⟨ind,meas,mean,?_⟩
  simpa only [Nat.cast_one,one_mul,one_pow] using
    check_tail μ 1 1 (by decide) (by norm_num) X ind meas mean 0 (by simp [X])

end RhoFloor.Track100
