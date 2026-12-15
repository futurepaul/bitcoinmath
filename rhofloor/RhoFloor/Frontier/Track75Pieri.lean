import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Arithmetic of the GL₄ to GL₃ branching bounds. -/
namespace RhoFloor.Track75
open Finset

/-- Twelve times the source dimension. The arguments are adjacent row gaps. -/
def source12 (x y z : ℤ) :=
  (x+1)*(y+1)*(z+1)*(x+y+2)*(x+y+z+3)*(y+z+2)

/-- Twelve times the target dimension for adding to row two. -/
def target12 (x y z : ℤ) :=
  x*(y+2)*(z+1)*(x+y+2)*(x+y+z+3)*(y+z+3)

/-- Twelve times the common branching dimension. -/
def common12 (x y z : ℤ) :=
  x*(y+1)*(z+1)*(22+17*z+3*z^2+25*y+12*y*z+y*z^2+9*y^2+2*y^2*z+
    y^3+12*x+8*x*z+x*z^2+10*x*y+3*x*y*z+2*x*y^2+2*x^2+x^2*z+x^2*y)

/-- Twelve times the Weyl dimension of the common GL₃ piece, with i starting at zero. -/
def piece12 (y i j k : ℤ) :=
  6*(i+y+2-j)*(i+3+y+k)*(j+k+1)

private def inner (y i j n : ℤ) :=
  (i+y+2-j)*(6*n*(i+3+y)*(j+1) + 3*n*(n-1)*(i+4+y+j) + n*(n-1)*(2*n-1))

private theorem k_sum (y i j : ℤ) (n : ℕ) :
    (∑ k ∈ range n, piece12 y i j k) = inner y i j n := by
  induction n with
  | zero => simp [inner]
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold piece12 inner
    push_cast
    ring

private def middle (y i m n : ℤ) :=
  let a := i+y+2
  let b := 6*n*(i+3+y)+3*n*(n-1)*(i+4+y)+n*(n-1)*(2*n-1)
  let c := 6*n*(i+3+y)+3*n*(n-1)
  6*m*a*b + 3*m*(m-1)*(a*c-b) - m*(m-1)*(2*m-1)*c

private theorem j_sum (y i : ℤ) (m n : ℕ) :
    6 * (∑ j ∈ range m, ∑ k ∈ range n, piece12 y i j k) = middle y i m n := by
  induction m with
  | zero => simp [middle]
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih,k_sum]
    unfold middle inner
    push_cast
    ring

theorem branching_sum (x y z : ℕ) :
    (∑ i ∈ range x, ∑ j ∈ range (y+1), ∑ k ∈ range (z+1), piece12 y i j k) =
      common12 x y z := by
  apply mul_left_cancel₀ (show (6 : ℤ) ≠ 0 by decide)
  induction x with
  | zero => simp [common12]
  | succ x ih =>
    rw [sum_range_succ,mul_add,ih,j_sum]
    unfold middle common12
    push_cast
    ring

theorem pieri_ceiling (x y z : ℕ) (hx : 0 < x) :
    4 * min (source12 x y z) (target12 x y z) < 6 * common12 x y z := by
  suffices 2 * min (source12 x y z) (target12 x y z) < 3 * common12 x y z by omega
  match x,y with
  | 0,_ => omega
  | 1,0 =>
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by decide)) ?_
    rw [← sub_pos]
    unfold common12 source12
    push_cast
    ring_nf
    positivity
  | 1,y+1 =>
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (by decide)) ?_
    rw [← sub_pos]
    unfold common12 target12
    push_cast
    ring_nf
    positivity
  | x+2,y =>
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by decide)) ?_
    rw [← sub_pos]
    unfold common12 source12
    push_cast
    ring_nf
    positivity

theorem hook_branching (k : ℕ) :
    6 * (∑ i ∈ range k, ((i:ℤ)+1)*(i+3)) = (k:ℤ)*(k+1)*(2*k+7) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

theorem pieri_asymptote (k : ℕ) (hk : 1 ≤ k) :
    4 * ((k:ℚ)*(k+1)*(k+3)/2) / (k*(k+1)*(2*k+7)/6) =
    6 - 6/(2*k+7) ∧ 6 - 6/(2*(k:ℚ)+7) < 6 := by
  have hp : (0 : ℚ) < k := by positivity
  constructor
  · field_simp
    ring
  · exact sub_lt_self _ (by positivity)

theorem koszul_four (p r : ℕ) (hp : 2*p+1 ≤ 4) (hr : r*(p+1) < 4*(2*p+1)) :
    r ≤ 5 := by
  have : p = 0 ∨ p = 1 := by omega
  rcases this with rfl|rfl <;> omega

end RhoFloor.Track75
