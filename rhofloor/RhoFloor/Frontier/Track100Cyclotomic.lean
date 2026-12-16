module

public import RhoFloor.Frontier.Track100Tower
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

@[expose] public section
noncomputable section
open Finset Module
namespace RhoFloor.Track100

open Polynomial

theorem binary_order (j : ℕ) : orderOf (2 : ZMod (3^(j+1))) = 2*3^j := by
  have cast (s n : ℕ) : (2 : ZMod n)^(2*3^s) = 1 ↔ n ∣ (4^(3^s)-1:ℕ) := by
    rw [pow_mul,show (2:ZMod n)^2 = ↑(4:ℕ) by norm_num,← Nat.cast_pow,
      ← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide)),Nat.cast_one,
      sub_eq_zero]
  apply orderOf_eq_of_pow_and_pow_div_prime
  · obtain ⟨a,e,_⟩ := cubic_lift j
    rw [cast,e,Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  intro p prime divides
  rcases prime.dvd_mul.mp divides with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    intro eq
    let f := ZMod.castHom (dvd_pow_self 3 (show j+1 ≠ 0 by omega)) (ZMod 3)
    have e := congrArg f eq
    rw [map_pow,map_ofNat,map_one,show (2:ZMod 3) = -1 by decide,
      (Odd.pow (by decide : Odd 3) (n := j)).neg_one_pow] at e
    exact (by decide : (-1 : ZMod 3) ≠ 1) e
  obtain rfl := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp (prime.dvd_of_dvd_pow h)
  cases j with
  | zero => norm_num at h
  | succ j =>
    obtain ⟨a,e,r⟩ := cubic_lift j
    rw [pow_succ 3 j,← mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 3),ne_eq,cast,e,
      Nat.add_sub_cancel_left,pow_succ 3 (j+1)]
    intro div
    exact (show ¬ 3 ∣ a by omega) (Nat.dvd_of_mul_dvd_mul_left (by positivity) div)

theorem tower_irreducible (j : ℕ) :
    Irreducible (cyclotomic (3^(j+1)) (ZMod 2)) ∧
      (cyclotomic (3^(j+1)) (ZMod 2)).natDegree = 2*3^j := by
  have deg : (cyclotomic (3^(j+1)) (ZMod 2)).natDegree = 2*3^j := by
    rw [natDegree_cyclotomic,Nat.totient_prime_pow Nat.prime_three (by omega),Nat.add_sub_cancel,mul_comm]
  refine ⟨ZMod.irreducible_of_dvd_cyclotomic_of_natDegree
    (fun h => (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)) (dvd_refl _) ?_,deg⟩
  rw [deg,← binary_order,← orderOf_units]
  rfl

end RhoFloor.Track100
