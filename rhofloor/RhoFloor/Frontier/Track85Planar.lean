module

public import RhoFloor.Frontier.Track85Rows

@[expose] public section
noncomputable section
namespace RhoFloor.Track85
open Track76 Board

def planar : Board where
  edges := Finite.miss
  pairs := Finite.triple

variable {B M : ℕ} {h : ℕ → ℕ}

private theorem side0 (R : planar.Rows B M h) :
    h 255 + 2 * B ≤
      h 82 + h 164 + h 9 := by
  have r0 := common R 82 164 246 36893488147419103232 1 [] [2,2,2,2,4,2] [2,2,2,2,2,5] (by decide +kernel)
  have r1 := common R 246 9 255 73786976294838206464 1 [] [1,1,2,1,4,5] [2,2,2,3,2,2] (by decide +kernel)
  linarith only [r0, r1]

private theorem side1 (R : planar.Rows B M h) :
    h 255 + 2 * B ≤
      h 7 + h 56 + h 192 := by
  have r0 := common R 7 56 63 18446744073709551616 1 [] [0,2,2,2,2,2] [2,1,2,2,2,2] (by decide +kernel)
  have r1 := common R 63 192 255 73786976294838206464 1 [] [0,1,2,3,2,2] [1,1,2,1,1,1] (by decide +kernel)
  linarith only [r0, r1]

private theorem planar_dual (R : planar.Rows B M h) :
    7 * B ≤ 8 * M := by
  have r0 : 0 + h 7 + h 56 + h 192 + h 82 + h 164 + h 9 ≤ h 255 + 8 * M :=
    R.glue [0,1,2,5,3,4] 5 [7,56,192,82,164,9] 255 8 (by decide +kernel)
  have r1 := R.drop 255 129127208515966861312 [0,1,2,3,4,5] (by decide +kernel)
  have r2 := R.count 129127208515966861312 3 (by decide +kernel)
  linarith only [r0, r1, r2, side0 R, side1 R]

theorem planar_bound {A : ℕ → Type} {F : Type} [Field F]
    [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]
    (C : (planar.ports B M).LinearND A F) : 7 * B ≤ 8 * M :=
  planar_dual (rows C)

end RhoFloor.Track85
