module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace RhoFloor.Track76.Subdivision
open Finset

variable {V E : Type} (touch : V → E → Prop)

def Leaf (e : E) := ∃ v, touch v e ∧ ∀ f, touch v f → f = e

/-- The two incident cycle edges at a visited vertex are distinct. -/
def Closed (S : Finset E) :=
  ∀ e ∈ S, ∀ v, touch v e → ∃ f ∈ S, f ≠ e ∧ touch v f

theorem avoids_leaves (S : Finset E) (cycle : Closed touch S) (e : E) (he : e ∈ S) :
    ¬ Leaf touch e := by
  rintro ⟨v,hv,uniq⟩
  obtain ⟨f,_,ne,hf⟩ := cycle e he v hv
  exact ne (uniq f hf)

theorem padding [Fintype E] (S : Finset E) (cycle : Closed touch S)
    (len pad : E → ℕ) (only : ∀ e, 0 < pad e → Leaf touch e)
    (b : ℕ) (strict : ∑ e, len e < b) :
    ∑ e ∈ S, 2*(len e + pad e) < 2*b := by
  have eq : ∀ e ∈ S, len e + pad e = len e := by
    intro e he
    have h := avoids_leaves touch S cycle e he
    have : pad e = 0 := Nat.eq_zero_of_not_pos fun hp => h (only e hp)
    simp [this]
  rw [← mul_sum,sum_congr rfl eq]
  have := sum_le_sum_of_subset (subset_univ S) (f := len)
  exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt this strict) (by decide)

/-- In the private path for an edge, equal incidence at every
internal degree-two vertex forces all link bits to coincide. -/
theorem whole_path (take : ℕ → Bool) (n : ℕ)
    (chain : ∀ i, i+1 < n → take i = take (i+1)) :
    ∀ i, i < n → take i = take 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih => exact (chain i hi).symm.trans (ih (by omega))

theorem scale_minimum {P : Type} (cost : P → ℕ) (n m : ℕ)
    (least : IsLeast (Set.range cost) m) :
    IsLeast (Set.range (fun p => n * cost p)) (n*m) := by
  obtain ⟨⟨p,hp⟩,h⟩ := least
  refine ⟨⟨p,congrArg (n * ·) hp⟩,?_⟩
  rintro _ ⟨q,rfl⟩
  exact Nat.mul_le_mul_left _ (h ⟨q,rfl⟩)

theorem ratio (g b n : ℕ) (hn : 0 < n) (hb : 0 < b) :
    ((n:ℚ)*g)/(n*b) = (g:ℚ)/b := by field_simp

end RhoFloor.Track76.Subdivision
