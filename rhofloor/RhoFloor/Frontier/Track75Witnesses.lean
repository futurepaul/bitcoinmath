import RhoFloor.Frontier.Track75Invariant
import RhoFloor.Frontier.Track75Equality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-! An integral seven-summand decomposition and the exceptional IPS characteristic. -/
namespace RhoFloor.Track75

theorem exceptional_three : (inverseTable 1 (ZMod 3)).rank < 2 := by
  have e := inverse_det (K := ZMod 3) (by decide) 1
  have z : (inverseTable 1 (ZMod 3)).det = 0 := by rw [e]; decide
  have ne : (inverseTable 1 (ZMod 3)).rank ≠ Fintype.card (Bits 1) := by
    intro h
    have u := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr h)
    rw [Matrix.isUnit_iff_isUnit_det,z] at u
    exact not_isUnit_zero u
  have h := (inverseTable 1 (ZMod 3)).rank_le_card_width
  simp [Bits] at ne h
  omega

namespace Hyper
variable {R : Type} [CommRing R]

def mm2 : Tensor R := fun x =>
  if x.1.val%2 = x.2.1.val/2 ∧ x.1.val/2 = x.2.2.val/2 ∧ x.2.1.val%2 = x.2.2.val%2
  then 1 else 0

def strassenU : Family (Fin 7) R :=
  ![![1,0,0,1],![0,0,1,1],![1,0,0,0],![0,0,0,1],![1,1,0,0],![-1,0,1,0],![0,1,0,-1]]

def strassenV : Family (Fin 7) R :=
  ![![1,0,0,1],![1,0,0,0],![0,1,0,-1],![-1,0,1,0],![0,0,0,1],![1,1,0,0],![0,0,1,1]]

def strassenW : Family (Fin 7) R :=
  ![![1,0,0,1],![0,0,1,-1],![0,1,0,1],![1,0,1,0],![-1,1,0,0],![0,0,0,1],![1,0,0,0]]

theorem strassen : assemble strassenU strassenV strassenW = (mm2 : Tensor R) := by
  funext ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [assemble,mm2,Fin.sum_univ_succ,strassenU,strassenV,strassenW,Matrix.cons_val]

end Hyper
end RhoFloor.Track75
