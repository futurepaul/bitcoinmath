module
-- Shared finite lemmas adapted from Track 109. See the Track 113 proof draft.
public import RhoFloor.Frontier.Track113Thinning
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
noncomputable section
namespace RhoFloor.Track113

open Finset fwdDiff

theorem choose_gap (g : ℕ → ℤ) (b c : ℕ) (h : c ≤ b) :
    g c = ∑ j ∈ range (b+1), (c.choose j : ℤ) *
      ∑ i ∈ range (j+1), (-1:ℤ)^(j-i)*j.choose i*g i := by
  have u := shift_eq_sum_fwdDiff_iter 1 g c 0
  simp only [fwdDiff_iter_eq_sum_shift,zero_add,smul_eq_mul,mul_one,nsmul_eq_mul] at u
  apply u.trans
  exact sum_subset (range_mono (Nat.succ_le_succ h)) (fun j _ hj => by
    rw [Nat.choose_eq_zero_of_lt (show c < j by simp at hj; omega)]
    simp)

theorem gap_bits (g : ℕ → ℤ) (bounded : ∀ i, |g i| ≤ 1) (j : ℕ) :
    |∑ i ∈ range (j+1), (-1:ℤ)^(j-i)*j.choose i*g i| ≤ 2^j := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i ∈ range (j+1), (j.choose i : ℤ) := by
      apply sum_le_sum
      intro i _
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast]
      exact mul_le_of_le_one_right (by positivity) (bounded i)
    _ = _ := by exact_mod_cast Nat.sum_range_choose j

def census (query : ℕ → Bool) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun j r => if query (j+1) then j+1 else r

private theorem census_step (q : ℕ → Bool) (j : ℕ) :
    census q (j+1) = if q (j+1) then j+1 else census q j := rfl

theorem smart_promise (query : ℕ → Bool) (c b : ℕ) (le : c ≤ b)
    (smart : ∀ j, c.choose j ≤ 1 → (query j = true ↔ c.choose j = 1)) :
    census query b = c := by
  induction b with
  | zero => simp [census,show c = 0 by omega]
  | succ b ih =>
    rw [census_step]
    rcases le.eq_or_lt with e|e
    · subst c
      rw [ite_eq_left ((smart _ (Nat.choose_self _).le).mpr (Nat.choose_self _))]
    · have z := Nat.choose_eq_zero_of_lt e
      rw [ite_eq_right (fun h => by have := (smart _ (by omega : c.choose (b+1) ≤ 1)).mp h; omega)]
      exact ih (by omega)

theorem few_to_gap (c b : ℕ) (h : c ≤ b) (g : ℕ → Bool) :
    ∃ a : ℕ → ℤ, (∀ j, |a j| ≤ 2^j) ∧
      ((g c).toNat : ℤ) = ∑ j ∈ range (b+1), (c.choose j : ℤ) * a j := by
  let f := fun i => ((g i).toNat : ℤ)
  exact ⟨_,gap_bits f (by intro i; unfold f; cases g i <;> decide),choose_gap f b c h⟩

theorem rational_row (D c : ℕ) (pos : 0 < D) (promise : c = 0 ∨ c = D) :
    (c:ℚ)/D = if c = 0 then 0 else 1 := by
  rcases promise with rfl|rfl
  · simp
  simp [pos.ne']

end RhoFloor.Track113
