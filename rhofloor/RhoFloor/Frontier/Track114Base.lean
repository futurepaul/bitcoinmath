module
public import RhoFloor.Frontier.Track105Enumeration
public import RhoFloor.Frontier.Track105Fourier
public import RhoFloor.Frontier.Track105Tail
public import RhoFloor.Frontier.Track105Spanning

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/- The finite Fourier and trace primitives here and in the companion modules
are adapted from Track 110 at 27a5a1a. This branch starts before its merge. -/
@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

theorem bit_cancel : ∀ b : Bit, b + b = 0 := by unfold Bit; decide

theorem bit_square : ∀ b : Bit, b*b = b := by unfold Bit; decide

theorem sum_bits {K : Type} [AddCommMonoid K] (f : Bit → K) :
    ∑ x, f x = f 0 + f 1 := by
  rw [show (univ : Finset Bit) = {0,1} by unfold Bit; decide]
  simp

theorem cross_term : ∀ u v w : Bit, (∑ x : Bit, ∑ y : Bit,
    signBit (x*y + x*u + y*v + w)) = 2*signBit (w+u*v) := by
  unfold signBit Bit
  decide +kernel

end
end RhoFloor.Track114
