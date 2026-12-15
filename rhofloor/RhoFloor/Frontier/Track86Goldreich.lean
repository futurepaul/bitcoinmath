module

public import RhoFloor.Frontier.Track86Gram

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

namespace Gold

abbrev Index (I J : Type) := Option (I ⊕ J ⊕ J)
variable {I J : Type} [DecidableEq I] [DecidableEq J]
  (edge : J → Fin 5 ↪ I) (y : J → Bool) (s : J → Bool)

def base (k : I) : Index I J := some (.inl k)
def left (j : J) : Index I J := some (.inr (.inl j))
def right (j : J) : Index I J := some (.inr (.inr j))

def row : Index I J → Vec (Index I J)
  | none => Pi.single none 1
  | some (.inl k) => Pi.single (base k) 1
  | some (.inr (.inl j)) =>
    Pi.single (left j) 1 + Pi.single none (sign (y j)/2) +
    Pi.single (base (edge j 3)) (sign (y j)/2) + Pi.single (base (edge j 4)) (sign (y j)/2)
  | some (.inr (.inr j)) =>
    Pi.single (right j) 1 + Pi.single (base (edge j 0)) (sign (s j)*sign (y j)/2)

def stage : Index I J → ℕ
  | some (.inr _) => 1
  | _ => 0

def pivot : Index I J → ℚ
  | some (.inr (.inl _)) => 1/4
  | some (.inr (.inr _)) => 3/4
  | _ => 1

private theorem triangular : UnitLower (row edge y s) stage := by
  constructor
  · rintro (_|k|j|j) <;> simp [row,base,left,right]
  rintro (_|k|j|j) (_|l|h|h) <;> simp [stage,row,base,left,right,Pi.single_apply]

variable [Fintype I] [Fintype J]

private theorem diagonal_one (i : Index I J) :
    ldl (row edge y s) pivot i i = 1 := by
  rcases i with _|k|j|j
  · simp [ldl_entry,row,pivot]
  · simp [ldl_entry,row,pivot,base]
  · cases h : y j <;> norm_num [ldl_entry,row,mulVec_diagonal,add_dotProduct,pivot,base,left,
      Pi.single_apply,(edge j).injective.eq_iff,h,sign]
  cases h : y j <;> cases k : s j <;>
    norm_num [ldl_entry,row,mulVec_diagonal,add_dotProduct,pivot,base,right,Pi.single_apply,h,k,sign]

private theorem equations (t : J → Bool) (j : J) :
    let X := ldl (row edge y s) pivot
    quadEq X none (base (edge j 3)) (base (edge j 4)) (left j) (y j) ∧
    xorEq X none (base (edge j 0)) (left j) (right j) (s j) ∧
    xorEq X none (base (edge j 1)) (base (edge j 2)) (right j) (t j) := by
  simp [quadEq,xorEq,ldl_entry,row,add_dotProduct,mulVec_diagonal,pivot,base,left,right,
    (edge j).injective.eq_iff]
  cases y j <;> cases s j <;> norm_num [sign]

theorem goldreich_pd (t : J → Bool) :
    let X := ldl (row edge y s) pivot
    UnitLower (row edge y s) stage ∧ X.PosDef ∧
    (∀ i : Index I J, 1/4 ≤ pivot i ∧ X i i = 1) ∧
    ∀ j, pivot (left j : Index I J) = 1/4 ∧
      quadEq X none (base (edge j 3)) (base (edge j 4)) (left j) (y j) ∧
      xorEq X none (base (edge j 0)) (left j) (right j) (s j) ∧
      xorEq X none (base (edge j 1)) (base (edge j 2)) (right j) (t j) := by
  have hp (i : Index I J) : 1/4 ≤ pivot i := by
    rcases i with _|k|j|j <;> norm_num [pivot]
  exact ⟨triangular edge y s,ldl_pd _ _ _ (triangular edge y s)
    (fun i => lt_of_lt_of_le (by norm_num) (hp i)), fun i => ⟨hp i,diagonal_one edge y s i⟩,
    fun j => ⟨rfl,equations edge y s t j⟩⟩

end Gold
