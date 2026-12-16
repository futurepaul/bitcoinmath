module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
open Finset Module
namespace RhoFloor.Track100

/-- Distribute the excess degree over the last r coordinates. -/
def exponent (R t i : ℕ) := i + (R-1)/t + if t - (R-1)%t ≤ i then 1 else 0

theorem exponent_choice (R t H : ℕ) (ht : 0 < t) (htH : t ≤ H)
    (room : R-1 ≤ t*(H-t)) :
    StrictMono (exponent R t) ∧ (∀ i < t, exponent R t i < H) ∧
    (∑ i ∈ range t, exponent R t i) = t*(t-1)/2 + (R-1) := by
  have rem := Nat.mod_lt (R-1) ht
  have eq := Nat.div_add_mod (R-1) t
  have low : (R-1)/t ≤ H-t := by
    apply Nat.le_of_mul_le_mul_left _ ht
    omega
  refine ⟨?_,?_,?_⟩
  · intro i j h
    unfold exponent
    split_ifs <;> omega
  · intro i hi
    unfold exponent
    split
    · have : (R-1)/t < H-t := by
        by_contra! hn
        rw [le_antisymm low hn] at eq
        omega
      omega
    · omega
  · have fil : (range t).filter (fun i => t-(R-1)%t ≤ i) = Ico (t-(R-1)%t) t := by
      ext; simp [and_comm]
    unfold exponent
    rw [sum_add_distrib,sum_add_distrib,sum_range_id,sum_const,card_range,smul_eq_mul,
      ← card_filter,fil,Nat.card_Ico]
    omega

/-- Vandermonde numerator and factorial denominators in the prime field. -/
theorem vandermonde_nonzero (R t H : ℕ) [Fact (Nat.Prime R)] (ht : 0 < t) (htH : t ≤ H)
    (hH : H < R) (room : R-1 ≤ t*(H-t)) :
    let e := exponent R t
    (Nat.factorial (R-1) : ZMod R) *
      (∏ j ∈ range t, ∏ i ∈ range j, ((e j : ZMod R) - e i)) /
        (∏ i ∈ range t, (Nat.factorial (e i) : ZMod R)) ≠ 0 := by
  intro e
  obtain ⟨inc,top,_⟩ := exponent_choice R t H ht htH room
  have hp : R.Prime := Fact.out
  have fac (i : ℕ) (hi : i < R) : (Nat.factorial i : ZMod R) ≠ 0 :=
    fun hz => hi.not_ge (hp.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff ..).mp hz))
  refine div_ne_zero (mul_ne_zero (fac _ (by omega)) (prod_ne_zero_iff.mpr ?_))
    (prod_ne_zero_iff.mpr fun i hi => fac _ ((top i (mem_range.mp hi)).trans hH))
  intro j hj
  refine prod_ne_zero_iff.mpr fun i hi => ?_
  have lt : e i < e j := inc (mem_range.mp hi)
  have bound : e j < R := (top j (mem_range.mp hj)).trans hH
  rw [← Nat.cast_sub lt.le, ne_eq, ZMod.natCast_eq_zero_iff]
  exact fun h => (show e j - e i < R by omega).not_ge (Nat.le_of_dvd (by omega) h)

theorem spare_waste (D R : ℝ) (lo : 2 < D) (hi : D < 4*R) :
    1/(2*R) < 2/D ∧ 2/D < (D-1)*(1/(D-2)-1/D) := by
  have hp : 0 < R := by linarith
  have hd : 0 < D := by linarith
  have hs : 0 < D-2 := by linarith
  constructor <;> field_simp <;> nlinarith

theorem isolation (D R demand used : ℝ) (lo : 2 < D) (hi : D < 4*R)
    (capacity : used ≤ demand + 1/(2*R))
    (supply : demand ≤ used) :
    used - demand < (D-1)*(1/(D-2)-1/D) ∧ 0 ≤ used-demand := by
  obtain ⟨a,b⟩ := spare_waste D R lo hi
  constructor <;> linarith

theorem restricted_example :
    (2 : ℕ) ≤ 4 ∧ 4 < 5 ∧ 5-1 ≤ 2*(4-2) ∧
    (∀ a : ZMod 5, ∃ I ∈ ({0,1,2,3} : Finset (ZMod 5)).powersetCard 2, ∑ i ∈ I, i = a) ∧
    (2 : ℝ) < 18 ∧ (18 : ℝ) < 4*5 ∧ (2 : ℝ) ≤ 2 + 1/(2*5) := by
  refine ⟨by decide,by decide,by decide,?_,by norm_num,by norm_num,by norm_num⟩
  decide

end RhoFloor.Track100
