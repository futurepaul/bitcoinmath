import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! The twelve clow sequences in increasing head order. -/
namespace RhoFloor.Track75

abbrev Entries (R : Type) := Fin 3 → Fin 3 → R

def clows {R : Type} [Semiring R] (neg : R → R) (x : Entries R) :=
  x 0 1*x 1 1*x 1 0 + x 0 1*x 1 2*x 2 0 + x 0 2*x 2 1*x 1 0 +
  x 0 2*x 2 2*x 2 0 + x 1 2*x 2 2*x 2 1 +
  neg (x 0 0*x 1 2*x 2 1 + x 0 1*x 1 0*x 1 1 + x 0 1*x 1 0*x 2 2 +
       x 0 2*x 2 0*x 1 1 + x 0 2*x 2 0*x 2 2 + x 1 2*x 2 1*x 2 2) +
  x 0 0*x 1 1*x 2 2

def covers {R : Type} [Semiring R] (neg : R → R) (x : Entries R) :=
  x 0 1*x 1 2*x 2 0 + x 0 2*x 2 1*x 1 0 +
  neg (x 0 0*x 1 2*x 2 1 + x 0 1*x 1 0*x 2 2 + x 0 2*x 2 0*x 1 1) +
  x 0 0*x 1 1*x 2 2

def comm {R : Type} [Ring R] (u v : R) := u*v - v*u

theorem clow_commutators {R : Type} [Ring R] (x : Entries R) :
    clows Neg.neg x - covers Neg.neg x =
      x 0 1 * comm (x 1 1) (x 1 0) + x 0 2 * comm (x 2 2) (x 2 0) +
      x 1 2 * comm (x 2 2) (x 2 1) := by
  unfold clows covers comm
  noncomm_ring

theorem clow_commutative {R : Type} [CommRing R] (x : Entries R) :
    clows Neg.neg x = covers Neg.neg x := by
  rw [← sub_eq_zero, clow_commutators]
  unfold comm
  ring

theorem clow_monotone {R : Type} [CommSemiring R] (x : Entries R) :
    clows id x = covers id x +
      2*(x 0 1*x 1 0*x 1 1 + x 0 2*x 2 0*x 2 2 + x 1 2*x 2 1*x 2 2) := by
  simp only [clows,covers,id]
  ring

def surplusWords : List (List (Fin 3 × Fin 3)) :=
  [[(0,1),(1,1),(1,0)], [(0,1),(1,0),(1,1)], [(0,2),(2,2),(2,0)],
   [(0,2),(2,0),(2,2)], [(1,2),(2,2),(2,1)], [(1,2),(2,1),(2,2)]]

theorem surplus_six : surplusWords.Nodup ∧ surplusWords.length = 6 := by decide

end RhoFloor.Track75
