import RhoFloor.Frontier.Track75Chart
import Mathlib.RingTheory.Localization.FractionRing

/-! Reduction of the integral six-summand identity to one polynomial in 16 variables.
The fraction field is used only at the generic point. -/
noncomputable section
namespace RhoFloor.Track75.Hyper
open Matrix MvPolynomial

abbrev Inputs := Fin 3 × Six × V
abbrev Coeffs := MvPolynomial Inputs ℤ

def generic (m : Fin 3) : Family Six Coeffs := fun s i => X (m,s,i)

def restriction : Coeffs := p20 (assemble (generic 0) (generic 1) (generic 2))

theorem parameter_counts : Fintype.card Inputs = 72 ∧ Fintype.card Parameters = 16 := by
  simp [Inputs,Six,Parameters,V]

variable {R S : Type} [CommRing R] [CommRing S]

private theorem frame_map (φ : R →+* S) (U : Family Six R) :
    φ.mapMatrix (frame U) = frame (push φ U) := rfl

private theorem coords_map (φ : R →+* S) (U : Family Six R) (i : V) :
    φ (coords U i) = coords (push φ U) i := by
  unfold coords
  rw [RingHom.map_mulVec,← RingHom.mapMatrix_apply, RingHom.map_adjugate,frame_map]
  rfl

theorem generic_regular (m : Fin 3) : regular (generic m) := by
  let U := columns (1 : V → ℤ) 1
  let φ : Coeffs →+* ℤ := eval₂Hom (Int.castRingHom ℤ) (fun p => U p.2.1 p.2.2)
  have hu : push φ (generic m) = U := by
    funext s i
    simp only [push,Function.comp_apply,generic,φ,eval₂Hom_X']
  have he : frame U = 1 := by
    ext i j
    simp [frame,U,columns,Matrix.one_apply,Pi.single_apply]
  constructor
  · intro z
    have e := congrArg φ z
    rw [RingHom.map_det,frame_map,hu,he,det_one,map_zero] at e
    exact one_ne_zero e
  · intro i z
    have e := congrArg φ z
    rw [coords_map,hu,map_zero] at e
    simp [coords,he,U,columns] at e

theorem regular_push (φ : R →+* S) (inj : Function.Injective φ) (U : Family Six R)
    (hu : regular U) : regular (push φ U) := by
  constructor
  · rw [← frame_map,← RingHom.map_det]
    exact fun h => hu.1 (inj (h.trans (map_zero φ).symm))
  · intro i
    rw [← coords_map]
    exact fun h => hu.2 i (inj (h.trans (map_zero φ).symm))

theorem restriction_eval (U W Z : Family Six R) :
    eval₂Hom (Int.castRingHom R) (fun p : Inputs => ![U,W,Z] p.1 p.2.1 p.2.2)
      restriction = p20 (assemble U W Z) := by
  unfold restriction
  rw [p20_assemble_map]
  congr 2 <;> funext s i <;> simp [push,generic,Matrix.cons_val]

theorem restriction_iff : restriction = 0 ↔ chartPolynomial = 0 := by
  constructor
  · intro h
    unfold chartPolynomial chart
    rw [← restriction_eval,h,map_zero]
  · intro h
    let φ := algebraMap Coeffs (FractionRing Coeffs)
    have inj : Function.Injective φ := IsFractionRing.injective _ _
    have reg (i) := regular_push φ inj _ (generic_regular i)
    apply inj
    unfold restriction
    rw [p20_assemble_map,map_zero]
    exact chart_for_regular _ _ _ (reg 0) (reg 1) (reg 2) h

/-- The integral coefficient test is necessary and sufficient, even for substitutions
with singular frames or nilpotent entries. -/
theorem universal_criterion : chartPolynomial = 0 ↔
    ∀ (A : Type) [CommRing A] (U W Z : Family Six A), p20 (assemble U W Z) = 0 := by
  rw [← restriction_iff]
  constructor
  · intro h A inst U W Z
    rw [← restriction_eval,h,map_zero]
  · exact fun h => h Coeffs (generic 0) (generic 1) (generic 2)

end RhoFloor.Track75.Hyper
