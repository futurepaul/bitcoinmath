module
public import RhoFloor.Frontier.Track116Static

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

theorem packet_slack (A B d l low J : ℕ) (large : 16 ≤ d)
    (scale : d^4 ≤ B) (small : B ≤ 2*d^4)
    (width : l ≤ d) (bits : low ≤ d) (many : J ≤ B)
    (saving : d^8*2^l ≤ A*B) :
    (A*d+B*low+A+J*(l+3)*2^l)*l^2 ≤ A*B := by
  have h : 4*(A*d*l^2) ≤ A*B := by
    calc
      _ ≤ A*d^4 := by
        have t : 4*d*l^2 ≤ d^4 := by
          calc
            _ ≤ d*d*d^2 := by gcongr; omega
            _ = _ := by ring
        nlinarith [Nat.mul_le_mul_left A t]
      _ ≤ _ := Nat.mul_le_mul_left _ scale
  have g : 4*(B*low*l^2) ≤ A*B := by
    calc
      _ ≤ 4*(2*d^4*d*d^2) := by gcongr
      _ = 8*d^7 := by ring
      _ ≤ d*d^7 := by gcongr; omega
      _ = d^8 := by ring
      _ ≤ _ := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^l)).trans saving
  have head : 4*(A*l^2) ≤ A*B := by
    apply le_trans _ h
    nlinarith [Nat.mul_le_mul_left (A*l^2) large]
  have tail : 4*(J*(l+3)*2^l*l^2) ≤ A*B := by
    calc
      _ ≤ 4*((2*d^4)*(2*d)*2^l*d^2) := by gcongr <;> omega
      _ = 16*d^7*2^l := by ring
      _ ≤ d*d^7*2^l := by gcongr
      _ = d^8*2^l := by ring
      _ ≤ _ := saving
  linarith

theorem packet_parameters (d r : ℕ) (large : 128 ≤ d) (round : r = Nat.clog 2 d)
    (wide : 8*r+1 ≤ d) :
    let low := Nat.clog 2 (d^4)
    let l := d-Nat.clog 2 (d^8)
    let B := 2^low
    let A := 2^(d-low)
    let J := (B+l-1)/l
    A*B = 2^d ∧ staticCost A B d low J l * (d-8*r-1) ≤ 2^d := by
  intro low l B A J
  have pw : d ≤ 2^r := by rw [round]; exact Nat.le_pow_clog (by decide) _
  have l₈ : Nat.clog 2 (d^8) ≤ 8*r := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm 8,pow_mul]
    exact Nat.pow_le_pow_left pw _
  have l₄ : low ≤ d := (Nat.clog_mono_right 2
    (Nat.pow_le_pow_right (by omega : 0 < d) (by decide : 4 ≤ 8))).trans (by omega)
  have base : d^4 ≤ B := Nat.le_pow_clog (by decide) _
  have small : B ≤ 2*d^4 := by
    have p : d^4 ≠ 0 := by positivity
    have h : low ≤ Nat.log 2 (d^4)+1 := Nat.clog_le_of_le_pow
      (Nat.lt_pow_succ_log_self (by decide) _).le
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ p))
  have pos : 1 ≤ l := by unfold l; omega
  have size : l ≤ d := Nat.sub_le ..
  have eq : A*B = 2^d := Nat.pow_sub_mul_pow _ l₄
  have save : d^8*2^l ≤ A*B := by
    rw [eq]
    apply (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) (d^8))).trans
    rw [← pow_add,show Nat.clog 2 (d^8)+l = d by unfold l; omega]
  have pack : J*l ≤ B+l := (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
  have many : J ≤ B := by
    have p : 1 ≤ B := by unfold B; exact Nat.one_le_pow _ _ (by decide)
    apply Nat.le_of_mul_le_mul_right _ pos
    have le : J*l ≤ B+l-1 := Nat.div_mul_le_self _ _
    have k : J*l+1 ≤ B+l := by omega
    nlinarith [Nat.mul_le_mul_left (l-1) p,Nat.sub_add_cancel pos,congrArg (B * ·) (Nat.sub_add_cancel pos)]
  refine ⟨eq,?_⟩
  apply le_trans (Nat.mul_le_mul_left _ (show d-8*r-1 ≤ l-1 by unfold l; omega))
  exact (depth_four_price A B d low J l pos pack
    (packet_slack A B d l low J (by omega) base small size l₄ many save)).trans eq.le

theorem fixed_slack (a b B q M T P h c : ℕ)
    (num : 0 < a) (den : a < b) (price : b*B*q ≤ (b-a)*M) (menu : 2*b*c ≤ a*q)
    (index : 2*b*(T+P*h) < a*M) :
    T+B*(q+c)+P*h < M := by
  have le : b*B*q + a*M ≤ b*M := by
    have t := Nat.mul_le_mul_right M den.le
    rw [Nat.sub_mul] at price; omega
  have Bq : B*q ≤ M := Nat.le_of_mul_le_mul_left (by nlinarith) (by omega : 0 < b)
  apply Nat.lt_of_mul_lt_mul_left (a := 2*b)
  nlinarith [Nat.mul_le_mul_left B menu,Nat.mul_le_mul_left a Bq]

end RhoFloor.Track116
