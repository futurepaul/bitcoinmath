module
public import RhoFloor.Frontier.Track114Streams

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

def typeWeight (n k : ℕ) := n.choose k * 3^k * 7^(n-k)

theorem adjacent (n j : ℕ) (h : j < n) :
    typeWeight n (j+1)*((j+1)*7) = typeWeight n j*((n-j)*3) := by
  unfold typeWeight
  rw [show n-j = n-(j+1)+1 by omega,pow_succ 7,pow_succ 3]
  have e := Nat.choose_succ_right_eq n j
  rw [show n-j = n-(j+1)+1 by omega] at e
  convert congrArg (fun z => z*3^j*7^(n-(j+1))*3*7) e using 1 <;> ring

theorem modal (t j : ℕ) (h : j ≤ 10*t) : typeWeight (10*t) j ≤ typeWeight (10*t) (3*t) := by
  rcases le_total j (3*t) with left|right
  · clear h
    induction left using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      apply le_trans _ ih
      apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+1)*7 by omega)
      rw [adjacent _ _ (by omega)]
      exact Nat.mul_le_mul_left _ (by omega)
  induction j, right using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply le_trans _ (ih (by omega))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+1)*7 by omega)
    rw [adjacent _ _ (by omega)]
    exact Nat.mul_le_mul_left _ (by omega)

theorem mask_relaxation (t : ℕ) :
    let C := (10*t).choose (3*t)
    C*200000^(3*t) ≤ 2^(10*t)*161804^(3*t) ∧
    2^(1881*t) ≤ ((10*t+1)*(2^(10*t)*C))^100 := by
  intro C
  have total : ∑ j ∈ range (10*t+1), typeWeight (10*t) j = 10^(10*t) := by
    rw [show (10:ℕ)^(10*t) = (3+7)^(10*t) by rfl,add_pow]
    apply sum_congr rfl
    intro j _
    unfold typeWeight
    simp only [Nat.cast_id]; ring
  have lo : 10^(10*t) ≤ (10*t+1)*typeWeight (10*t) (3*t) := by
    rw [← total]
    simpa using sum_le_sum (s := range (10*t+1))
      (fun j hj => modal t j (Nat.le_of_lt_succ (mem_range.mp hj)))
  have hi : typeWeight (10*t) (3*t) ≤ 10^(10*t) := by
    rw [← total]
    exact single_le_sum (f := typeWeight (10*t)) (by intros; omega) (mem_range.mpr (by omega))
  have eq : typeWeight (10*t) (3*t) = C*(3^3*7^7)^t := by
    unfold typeWeight C
    rw [show 10*t-3*t = 7*t by omega,mul_pow,pow_mul,pow_mul,mul_assoc]
  rw [eq] at lo hi
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < (3^3*7^7)^t by positivity)
    calc
      _ = C*(3^3*7^7)^t*200000^(3*t) := by ring
      _ ≤ 10^(10*t)*200000^(3*t) := Nat.mul_le_mul_right _ hi
      _ ≤ _ := by
        simp only [pow_mul,← mul_pow]
        exact Nat.pow_le_pow_left (by decide) _
  have h : (2^881*(3^3*7^7)^100)^t ≤ ((10^10)^100)^t :=
    Nat.pow_le_pow_left (by decide +kernel) _
  have m : (2^881*(3^3*7^7)^100)^t ≤ ((10*t+1)*(C*(3^3*7^7)^t))^100 := h.trans (by
    rw [← pow_mul,mul_comm 100 t,pow_mul,← pow_mul 10]
    exact Nat.pow_le_pow_left lo 100)
  have small : 2^(881*t) ≤ ((10*t+1)*C)^100 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < ((3^3*7^7)^t)^100 by positivity)
    rw [← mul_assoc] at m
    rw [mul_pow,← pow_mul (3^3*7^7),mul_comm 100 t,pow_mul (3^3*7^7)] at m
    rw [pow_mul 2]
    exact m.trans_eq (mul_pow _ _ _)
  rw [show 1881*t = 10*t*100+881*t by omega,pow_add,pow_mul,
    mul_left_comm (10*t+1) (2^(10*t)),mul_pow]
  exact Nat.mul_le_mul_left _ small

end
end RhoFloor.Track114
