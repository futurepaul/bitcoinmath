module

public import RhoFloor.Frontier.Track80Fibers

@[expose] public section
namespace RhoFloor.Track80.Walsh
open Finset

abbrev Bits (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def weight (f : Bits n → Bool) := (univ.filter fun x => f x).card
def factor (a b : Bool) : ℤ := if a && b then -1 else 1
def chi (a x : Bits n) := ∏ i, factor (a i) (x i)
def coefficient (f : Bits n → Bool) (a : Bits n) :=
  ∑ x, if f x then -chi a x else chi a x

theorem baseline (a : Bits n) : ∑ x, chi a x = 0 ∨ ∑ x, chi a x = (2 : ℤ)^n := by
  have e : ∑ x, chi a x = ∏ i, ∑ b : Bool, factor (a i) b :=
    (Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i b => factor (a i) b)).symm
  rw [e]
  by_cases ha : ∃ i, a i = true
  · obtain ⟨i,hi⟩ := ha
    left
    exact prod_eq_zero (mem_univ i) (by simp [hi,factor])
  push Not at ha
  right
  simp [ha,factor]

private theorem sign (a x : Bits n) : chi a x = 1 ∨ chi a x = -1 := by
  unfold chi
  induction (univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    rcases ih with h|h <;> rw [h] <;> unfold factor <;> split <;> simp

theorem correction (f : Bits n → Bool) (a : Bits n) :
    ∃ t : ℤ, coefficient f a = (∑ x, chi a x) - 2*(weight f : ℤ) + 4*t := by
  let adjust (x : Bits n) : ℤ := if f x ∧ chi a x = -1 then 1 else 0
  refine ⟨∑ x, adjust x,?_⟩
  have hw : (weight f : ℤ) = ∑ x, if f x then (1 : ℤ) else 0 := by
    rw [sum_boole]; rfl
  rw [coefficient,hw,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases sign a x with e|e <;> cases h : f x <;> norm_num [adjust,e,h]

theorem parity_lock (hn : 2 ≤ n) (f : Bits n → Bool) (hf : Odd (weight f)) (a : Bits n) :
    coefficient f a % 4 = 2 ∧ 2 ∣ coefficient f a ∧ ¬ 4 ∣ coefficient f a := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨t,ht⟩ := correction f a
  have hp : 4 ∣ (2 : ℤ)^n := by
    exact pow_dvd_pow (2 : ℤ) hn
  rcases baseline a with h|h <;> omega

theorem one_bit_failure :
    weight (fun x : Bits 1 => x 0) = 1 ∧
    coefficient (fun x : Bits 1 => x 0) (fun _ => false) = 0 := by
  decide +kernel

end RhoFloor.Track80.Walsh
