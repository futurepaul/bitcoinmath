import RhoFloor.Frontier.Track75Invariant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

/-! The bracket rewrite used by the exact six-color certificate. -/
noncomputable section
namespace RhoFloor.Track75.Hyper
open Matrix

variable {R : Type}

def rows4 (u v a b : V → R) : Matrix V V R := Matrix.of ![u,v,a,b]

private theorem update2 (u v a b z : V → R) :
    (rows4 u v a b).updateRow 2 z = rows4 u v z b := by
  ext i j
  fin_cases i <;> rfl

private theorem update3 (u v a b z : V → R) :
    (rows4 u v a b).updateRow 3 z = rows4 u v a z := by
  ext i j
  fin_cases i <;> rfl

variable [CommRing R]

theorem crossing (u v a b c d : V → R) :
    (rows4 u v a c).det * (rows4 u v b d).det =
    (rows4 u v a b).det * (rows4 u v c d).det +
    (rows4 u v a d).det * (rows4 u v b c).det := by
  let A := rows4 u v a c
  let w := Aᵀ.cramer b
  have e : A.det • b = w 0 • u + w 1 • v + w 2 • a + w 3 • c := by
    rw [← det_transpose A,← mulVec_cramer]
    funext i
    simp only [mulVec,dotProduct,Fin.sum_univ_succ,transpose_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change u i*w 0 + (v i*w 1 + (a i*w 2 + (c i*w 3 + 0))) =
      w 0*u i + w 1*v i + w 2*a i + w 3*c i
    ring
  have e2 : w 2 = (rows4 u v b c).det := by
    unfold w A
    rw [cramer_transpose_apply,update2]
  have e3 : w 3 = (rows4 u v a b).det := by
    unfold w A
    rw [cramer_transpose_apply,update3]
  let B := rows4 u v b d
  have s := congrArg (fun y => (B.updateRow 2 y).det) e
  simp only [det_updateRow_smul,det_updateRow_add,e2,e3] at s
  simp only [B,update2] at s
  have zu : (rows4 u v u d).det = 0 :=
    det_zero_of_row_eq (show (0 : Fin 4) ≠ 2 by decide) rfl
  have zv : (rows4 u v v d).det = 0 :=
    det_zero_of_row_eq (show (1 : Fin 4) ≠ 2 by decide) rfl
  rw [zu,zv,mul_zero,mul_zero,zero_add,zero_add] at s
  rw [show (rows4 u v a c).det = A.det by rfl,s, add_comm, mul_comm (rows4 u v b c).det]

theorem repeated_color {S : Type} (B : Blocks) (U : Family S R) (c : E → S) (b : Fin 5)
    (i j : V) (ne : i ≠ j) (e : c (B (b,i)) = c (B (b,j))) : brackets B U c = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ b)
  exact det_zero_of_column_eq ne (fun k => by simp only [blockMatrix,of_apply,e])

end RhoFloor.Track75.Hyper
