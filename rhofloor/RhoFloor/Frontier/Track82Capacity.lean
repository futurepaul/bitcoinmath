module

public import RhoFloor.Frontier.Track67
public import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

variable {n q m w : ℕ}

private theorem volume (a t i j d : ℕ) (ha : 1 ≤ a) (hw : 0 < w)
    (hi : m*t+i*w ≤ w*t) (hj : d*t+j*w ≤ w*t)
    (h : (1+a)^t < 2^i * a^j) :
    2^m * (ball w d).card < 2^w := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (a^w))
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ (ball_bound _ _ a ha)).trans_lt
  by_contra! hc
  have e := Nat.pow_le_pow_left hc t
  rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    ← pow_mul,mul_comm w t, pow_mul (1+a)] at e
  have l := Nat.pow_lt_pow_left h hw.ne'
  rw [mul_pow,← pow_mul 2,← pow_mul a] at l
  have v := Nat.mul_lt_mul_of_pos_left l (show 0 < 2^(m*t)*a^(d*t) by positivity)
  rw [mul_assoc,mul_mul_mul_comm,← pow_add,← pow_add] at v
  exact (e.trans_lt v).not_ge (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (hi.trans_eq (mul_comm _ _))) (Nat.pow_le_pow_right ha (hj.trans_eq (mul_comm _ _))))

theorem gv_seven (hm : 1 ≤ m) (hw : 5*m ≤ 2*w) :
    2^m * (ball w (w/7)).card < 2^w :=
  volume 6 35 21 30 _ (by decide) (by omega) (by omega) (by omega) (by decide)

theorem gv_eight (hm : 1 ≤ m) (hw : 11*m ≤ 5*w) :
    2^m * (ball w (w/8)).card < 2^w :=
  volume 7 88 48 77 _ (by decide) (by omega) (by omega) (by omega) (by decide)

theorem message_ball (hn : n ≤ 512*(q+1)) {k : ℕ} (hk : k ≤ 12*q) :
    (ball n (k+1)).card ≤ 2^(83*q+28) := by
  have h (j) (hj : n ≤ j) :
      (ball n (k+1)).card * 32^j ≤ 32^(k+1)*33^j := by
    induction hj with
    | refl => exact ball_bound _ _ 32 (by decide)
    | step _ ih =>
      rw [pow_succ,pow_succ 33,← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul ih (by decide)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (32:ℕ)^(512*(q+1)))
  apply (h _ hn).trans
  rw [pow_mul 33]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show 33^512 ≤ 2^23*32^512 by rw [show (512:ℕ) = 128*4 by decide,pow_mul,pow_mul 32]; decide) (q+1))).trans
  rw [mul_pow,← pow_mul,← pow_mul,← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [show (32:ℕ) = 2^5 by decide,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem chooseBlock : 22000000 ≤ (512:ℕ).choose 3 := by
  have h := Nat.add_one_mul_choose_eq 511 2
  rw [Nat.choose_two_right] at h
  rw [show (511:ℕ)+1 = 512 by decide,show (2:ℕ)+1 = 3 by decide] at h
  omega

private theorem blocks (q : ℕ) : 22000000^q ≤ (512*q).choose (3*q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ,Nat.mul_succ 512,Nat.mul_succ 3,Nat.add_choose_eq]
    exact (Nat.mul_le_mul ih chooseBlock).trans
      (single_le_sum (s := antidiagonal (3*q+3)) (a := (3*q,3)) (f := fun ij : ℕ × ℕ => (512*q).choose ij.1 * (512:ℕ).choose ij.2)
        (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr (show (3*q,3).1+(3*q,3).2 = _ from rfl)))

theorem row_budget (hn : 512*q ≤ n) (hl : 4*Nat.clog 2 n ≤ q) :
    2^(2*(12*q))*width n ≤ n.choose (3*q) := by
  refine le_trans ?_ ((blocks q).trans (Nat.choose_le_choose _ hn))
  unfold width
  rw [← pow_add]
  by_contra! h
  have h' := Nat.pow_lt_pow_left h (by decide : (4:ℕ) ≠ 0)
  rw [← pow_mul,← pow_mul,mul_comm q 4,pow_mul] at h'
  apply h'.not_ge
  apply le_trans _ (Nat.pow_le_pow_left (show 2^97 ≤ 22000000^4 by decide) q)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem row_budget_first (hn : 512*q ≤ n) (hl : 5*Nat.clog 2 n ≤ q) :
    2^(2*(11*q))*width n ≤ n.choose (3*q) := by
  refine le_trans ?_ ((many_rows 170 (3*q) (by decide)).trans (Nat.choose_le_choose _ (by omega)))
  unfold width
  rw [← pow_add]
  by_contra! h
  have h' := Nat.pow_lt_pow_left h (by decide : (5:ℕ) ≠ 0)
  rw [← pow_mul,← pow_mul,show 3*q*5 = 15*q by ring,pow_mul] at h'
  apply h'.not_ge
  apply le_trans _ (Nat.pow_le_pow_left (show 2^111 ≤ 170^15 by decide) q)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end RhoFloor.Track82
