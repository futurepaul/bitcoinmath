module

public import RhoFloor.Frontier.Track78Field
public import RhoFloor.Frontier.Track78ERH
public import RhoFloor.XedniLiftingAndERHRigidity

/-! Specialization to the audited Frobenius discriminant and evaluation at the pole. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78

open NumberField NumberField.InfinitePlace NumberField.Units Filter
open RhoFloor.BitcoinPQShrincsVsP521Floor RhoFloor.XedniLiftingAndERHRigidity
open scoped Topology

theorem value_at_one (F : Type) [Field F] [NumberField F] (Z : ℂ → ℂ)
    (hd : Differentiable ℂ Z)
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta F s) :
    Z 1 = (dedekindZeta_residue F : ℂ) := by
  have ht : Tendsto (fun t : ℝ ↦ Z t) (𝓝[>] 1) (𝓝 (Z 1)) := by
    simpa [Function.comp_def] using (hd.continuous.comp Complex.continuous_ofReal).continuousWithinAt
      (x := (1 : ℝ)) (s := Set.Ioi 1) |>.tendsto
  apply tendsto_nhds_unique ht
  refine (tendsto_sub_one_mul_dedekindZeta_nhdsGT F).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [he _ (by simpa using ht)]

theorem erh_continuation {D : ℕ} (h : Fundamental D) (erh : ExtendedRiemannHypothesis.Statement) :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta (K D) s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) ∧
      Z 1 = (Real.pi * classNumber (K D) / Real.sqrt D : ℂ) := by
  obtain ⟨Z, hd, he, hz⟩ := erh (K D)
  refine ⟨Z, hd, he, hz, ?_⟩
  rw [value_at_one (K D) Z hd he, residue_formula h]
  push_cast
  rfl

theorem p521_fundamental : Fundamental p521_cm_disc := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro f hf
  obtain ⟨d, hd⟩ := hf
  have e := p521_exact_conductor_one (D_K := d) (f := f)
    (by rw [hd, sq, mul_comm d])
  rw [e.1]; exact isUnit_one

abbrev K521 := K p521_cm_disc

theorem p521_invariants :
    NumberField K521 ∧ nrRealPlaces K521 = 0 ∧ nrComplexPlaces K521 = 1 ∧
    regulator K521 = 1 ∧ torsionOrder K521 = 2 ∧
    |discr K521| = (p521_cm_disc : ℤ) ∧ 2 ^ 522 < p521_cm_disc ∧
    dedekindZeta_residue K521 = Real.pi * classNumber K521 / Real.sqrt p521_cm_disc := by
  exact ⟨inferInstance, real_places p521_fundamental, complex_places p521_fundamental,
    regulator_one p521_fundamental, torsion_two p521_fundamental, by
      rw [field_discr p521_fundamental, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)],
    p521_cm_disc_audit.2.2.2.2.2.2.2.2, residue_formula p521_fundamental⟩

theorem p521_continuation (erh : ExtendedRiemannHypothesis.Statement) :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K521 s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) ∧
      Z 1 = (Real.pi * classNumber K521 / Real.sqrt p521_cm_disc : ℂ) :=
  erh_continuation p521_fundamental erh

end RhoFloor.Frontier.Track78
