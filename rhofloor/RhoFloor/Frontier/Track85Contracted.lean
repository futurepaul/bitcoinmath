module

public import RhoFloor.Frontier.Track85Rows

@[expose] public section
noncomputable section
namespace RhoFloor.Track85
open Track76 Board

def contracted : Board where
  edges := [(0,1),(0,1),(0,3),(0,4),(0,5),(1,2),(1,6),(2,3),(2,5),(3,6),(4,5),(4,6)]
  pairs := [(2,4),(1,3),(5,6)]
  tag i := [0,0,1,2,3,4,5,6,7,8,9,10][i]?.getD 63
  offset := 11

variable {B M : ℕ} {h : ℕ → ℕ}

private theorem contracted_dual (R : contracted.Rows B M h) :
    8 * B ≤ 13 * M := by
  have r0 : 0 + h 15 + h 49 + h 208 + h 322 + h 1540 + h 648 + h 1312 ≤ h 16383 + 12 * M :=
    R.glue [0,1,2,3,4,5,6] 6 [15,49,208,322,1540,648,1312] 16383 12 (by decide +kernel)
  have r1 := R.drop 49 4145 [2,1,2,2,2,2,2] (by decide +kernel)
  have r2 := R.drop 208 2256 [0,0,2,0,0,0,0] (by decide +kernel)
  have r3 := R.drop 322 4418 [0,0,0,3,0,0,0] (by decide +kernel)
  have r4 := R.drop 1540 3588 [0,0,0,0,4,0,0] (by decide +kernel)
  have r5 := R.drop 648 8840 [0,0,0,0,0,5,0] (by decide +kernel)
  have r6 := R.drop 1312 9504 [0,0,0,0,0,0,6] (by decide +kernel)
  have r7 := R.cap 512 1 (by decide +kernel)
  have r8 := R.count 2048 1 (by decide +kernel)
  have r9 := R.count 4096 1 (by decide +kernel)
  have r10 := R.count 8192 1 (by decide +kernel)
  have r11 := R.count 10240 2 (by decide +kernel)
  have r12 := R.count 14336 3 (by decide +kernel)
  have r13 := R.combine 4 512 516 0 [] [] [] (by decide +kernel)
  have r14 := R.combine 15 3796 11999 4 [0,3,2,3,4,5,3] [] [] (by decide +kernel)
  have r15 := R.combine 288 516 11044 0 [0,0,0,0,4,0,4] [] [] (by decide +kernel)
  have r16 := R.combine 2256 3588 3796 2048 [] [] [] (by decide +kernel)
  have r17 := R.combine 4145 4418 4467 4096 [] [] [] (by decide +kernel)
  have r18 := R.combine 4467 9504 13683 288 [] [] [] (by decide +kernel)
  have r19 := R.combine 8320 13683 15859 8192 [0,1,2,3,0,0,6] [] [] (by decide +kernel)
  have r20 := R.combine 8840 15857 16377 8320 [] [] [] (by decide +kernel)
  have r21 := R.combine 11044 11999 16383 10240 [0,1,2,3,4,5,6] [] [] (by decide +kernel)
  have r22 := R.drop 16377 14336 [] (by decide +kernel)
  have r23 := R.drop 15859 15857 [] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23]

theorem contracted_bound {A : ℕ → Type} {F : Type} [Field F]
    [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]
    (C : (contracted.ports B M).LinearND A F) : 8 * B ≤ 13 * M :=
  contracted_dual (rows C)

end RhoFloor.Track85
