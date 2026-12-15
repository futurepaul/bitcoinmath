module

public import RhoFloor.Frontier.Track76Reversal
public import Mathlib.Data.Fintype.Card

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Reversal
open Finset Fintype
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Partners for symmetric reversal at a fixed terminal. -/
def partners (i : I) := univ.erase i

/-- Admissible third indices with the first two indices fixed. -/
def thirdIndices (i j : I) := (partners i).erase j

theorem partners_size (i : I) : (partners i).card + 1 = card I := by
  simpa [partners] using card_erase_add_one (mem_univ i)

theorem third_size (i j : I) (h : i ≠ j) :
    (thirdIndices i j).card + 2 = card I := by
  have hm : j ∈ partners i := by simp [partners,h.symm]
  have he := card_erase_add_one hm
  unfold thirdIndices
  have := partners_size i
  omega

def doubleSum (i : I) (w : ℝ) :=
  ∑ j ∈ partners i, ∑ _l ∈ thirdIndices i j, w

theorem double_count (i : I) (w : ℝ) :
    doubleSum i w = ((card I:ℝ)-1)*((card I:ℝ)-2)*w := by
  have hc : ((partners i).card : ℝ) + 1 = card I := by exact_mod_cast partners_size i
  unfold doubleSum
  calc
    _ = ∑ _j ∈ partners i, ((card I:ℝ)-2)*w := by
      apply Finset.sum_congr rfl
      intro j hj
      have h : i ≠ j := (mem_erase.mp hj).1.symm
      have ht : ((thirdIndices i j).card:ℝ) + 2 = card I := by exact_mod_cast third_size i j h
      simp only [sum_const,nsmul_eq_mul]
      rw [show ((thirdIndices i j).card:ℝ) = card I - 2 by linarith]
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul]
      rw [show ((partners i).card:ℝ) = card I - 1 by linarith,mul_assoc]

/-- With the bypass (s_i,c_j) fixed, the additional route can use
it as its first, second or third bypass. In each case only the
remaining label varies. -/
theorem bypass_load (i j : I) (h : i ≠ j) (n : 3 ≤ card I) :
    let k : ℝ := card I
    2 * detour k + (∑ _l ∈ thirdIndices i j, 3 * bonus k) ≤ 1 := by
  have hn : (3:ℝ) ≤ card I := by exact_mod_cast n
  have ht : ((thirdIndices i j).card:ℝ) + 2 = card I := by exact_mod_cast third_size i j h
  simp only [sum_const,nsmul_eq_mul]
  rw [show ((thirdIndices i j).card:ℝ) = card I - 2 by linarith]
  have he := (isolated (by linarith : (2:ℝ) ≤ card I)).2.2.2.1
  linarith [(mixer_improvement hn).2.2.1]

theorem terminal_load (i : I) (n : 3 ≤ card I) :
    let k : ℝ := card I
    direct k + (∑ _j ∈ partners i, 2 * detour k) + doubleSum i (bonus k) = 1 + 1/k ∧
    (∑ _j ∈ partners i, 2 * detour k) + doubleSum i (bonus k) = 1 := by
  have hn : (3:ℝ) ≤ card I := by exact_mod_cast n
  have hc : ((partners i).card:ℝ) + 1 = card I := by exact_mod_cast partners_size i
  simp only [sum_const,nsmul_eq_mul,double_count]
  rw [show ((partners i).card:ℝ) = card I - 1 by linarith]
  obtain ⟨h,_,_,_,hh,_⟩ := isolated (by linarith : (2:ℝ) ≤ card I)
  obtain ⟨a,b,_⟩ := mixer_improvement hn
  exact ⟨by linarith,by linarith⟩

/-- The two-way mixer has the cut {s₀,c₁,t₁}. -/
def pairSide : Node (Fin 2) → Bool
  | .s i => i == 0
  | .c i | .t i => i == 1
  | _ => false

theorem pair_cut :
    (∀ i : Fin 2, pairSide (.s i) ≠ pairSide (.t i)) ∧
    (∀ i j : Fin 2, i ≠ j → pairSide (.s i) = pairSide (.c j)) ∧
    (∀ i : Fin 2, pairSide (.c i) = pairSide (.t i)) ∧
    (∀ i : Fin 2, (pairSide (.s i) ≠ pairSide .a ↔ i = 0) ∧
      (pairSide .b ≠ pairSide (.t i) ↔ i = 1)) ∧ pairSide .a = pairSide .b := by decide

end RhoFloor.Track76.Reversal
