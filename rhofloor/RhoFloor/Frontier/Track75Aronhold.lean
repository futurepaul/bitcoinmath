import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Ternary cubic coefficients use the order 000,001,002,011,012,022,111,112,122,222. -/
noncomputable section
namespace RhoFloor.Track75
open Matrix
structure Ternary (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R
  h : R
  i : R
  j : R

variable {R : Type} [CommRing R]

def ottaviani (t : Ternary R) : Matrix (Fin 8) (Fin 8) R :=
  !![0,0,-t.e,-t.i,t.d,t.g,t.h,-2*t.h;
     0,0,-t.f,-t.j,t.e,t.h,t.i,-2*t.i;
     t.e,t.f,0,0,-t.a,-t.b,t.c,t.c;
     t.i,t.j,0,0,-t.c,-t.e,t.f,t.f;
     -t.d,-t.e,t.a,t.c,0,0,-2*t.b,t.b;
     -t.g,-t.h,t.b,t.e,0,0,-2*t.d,t.d;
     -t.h,-t.i,-t.c,-t.f,2*t.b,2*t.d,0,-3*t.e;
     2*t.h,2*t.i,-t.c,-t.f,-t.b,-t.d,3*t.e,0]

/-- Collected tetrahedral contraction. -/
def aronhold (t : Ternary R) : R :=
  24 * (
    t.a*t.d*t.h*t.j
    - t.a*t.d*t.i*t.i
    - t.a*t.e*t.g*t.j
    + t.a*t.f*t.g*t.i
    + t.a*t.e*t.h*t.i
    - t.a*t.f*t.h*t.h
    + t.b*t.d*t.e*t.j
    - t.b*t.d*t.f*t.i
    + t.b*t.c*t.g*t.j
    - t.b*t.f*t.f*t.g
    - t.b*t.c*t.h*t.i
    + 3*t.b*t.e*t.f*t.h
    + 3*t.c*t.d*t.e*t.i
    - t.c*t.d*t.f*t.h
    - t.c*t.c*t.g*t.i
    + t.c*t.e*t.f*t.g
    + t.c*t.c*t.h*t.h
    - 2*t.c*t.e*t.e*t.h
    - 2*t.b*t.e*t.e*t.i
    - t.b*t.b*t.h*t.j
    + t.b*t.b*t.i*t.i
    - t.c*t.d*t.d*t.j
    + t.d*t.d*t.f*t.f
    - 2*t.d*t.e*t.e*t.f
    + t.e*t.e*t.e*t.e)

def pf4 (M : Matrix (Fin 8) (Fin 8) R) (a b c d : Fin 8) :=
  M a b*M c d - M a c*M b d + M a d*M b c

def pf6 (M : Matrix (Fin 8) (Fin 8) R) (a b c d e f : Fin 8) :=
  M a b*pf4 M c d e f - M a c*pf4 M b d e f + M a d*pf4 M b c e f -
  M a e*pf4 M b c d f + M a f*pf4 M b c d e

def pf8 (M : Matrix (Fin 8) (Fin 8) R) :=
  M 0 1*pf6 M 2 3 4 5 6 7 - M 0 2*pf6 M 1 3 4 5 6 7 +
  M 0 3*pf6 M 1 2 4 5 6 7 - M 0 4*pf6 M 1 2 3 5 6 7 +
  M 0 5*pf6 M 1 2 3 4 6 7 - M 0 6*pf6 M 1 2 3 4 5 7 +
  M 0 7*pf6 M 1 2 3 4 5 6

theorem aronhold_pfaffian (t : Ternary R) : 8*pf8 (ottaviani t) = -aronhold t := by
  simp [pf8,pf6,pf4,ottaviani,aronhold,Matrix.cons_val]
  ring

def cube3 (x y z : R) : Ternary R :=
  ⟨x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3⟩

def action3 (x y z : R) : Matrix (Fin 3) (Fin 8) R :=
  !![y,z,0,0,0,0,x,0; 0,0,x,z,0,0,-y,y; 0,0,0,0,x,y,0,-z]

def skew3 (x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0,-z,y; z,0,-x; -y,x,0]

theorem action_factor (x y z : R) :
    ottaviani (cube3 x y z) = (action3 x y z)ᵀ * skew3 x y z * action3 x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ottaviani,cube3,action3,skew3,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.cons_val] <;> ring

theorem cube_rank {K : Type} [Field K] (x y z : K) :
    (ottaviani (cube3 x y z)).rank ≤ 2 := by
  rw [action_factor]
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  have h : (skew3 x y z).det = 0 := by
    simp [det_fin_three,skew3]
    ring
  have ne : (skew3 x y z).rank ≠ Fintype.card (Fin 3) := by
    intro e
    have u := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr e)
    rw [Matrix.isUnit_iff_isUnit_det,h] at u
    exact not_isUnit_zero u
  have b := (skew3 x y z).rank_le_width
  rw [Fintype.card_fin] at ne
  omega

end RhoFloor.Track75
