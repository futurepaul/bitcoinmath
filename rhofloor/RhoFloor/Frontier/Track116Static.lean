module
public import RhoFloor.Frontier.Track116Orders
public import RhoFloor.Frontier.Track112Depth

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

open Track105

-- Gates are numbered on first encounter. The pin set counts physical
-- occurrences, so repeated references keep their own positions.
theorem discovery {I V : Type} [DecidableEq V] [Fintype V] (root : V)
    (pin : Finset I) (discovered : Finset I) (dst : I → V)
    (sub : discovered ⊆ pin) (unique : Set.InjOn dst discovered)
    (new : discovered.image dst = univ.erase root) :
    #(pin \ discovered)+Fintype.card V = #pin+1 := by
  have h := card_sdiff_add_card_eq_card sub
  have e := congrArg card new
  rw [card_image_of_injOn unique,card_erase_of_mem (mem_univ _),card_univ] at e
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
  omega

abbrev Names (g d W : ℕ) := Fin (W-g+1) → Fin (g+d+2)
abbrev Flags (d W : ℕ) := Row (16*W+8*d)

theorem local_description (W g d q : ℕ) (names : g+d+2 ≤ 2^(q+3)) :
    Fintype.card (Flags d W × Names g d W) ≤ 2^(W*(q+19)+q+3+8*d) := by
  simp only [Flags,Names,Row,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left names _)).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.mul_le_mul_left (q+3) (Nat.sub_le W g)]

theorem long_block (u Q q : ℕ) (pos : 0 < q) (high : 2*Q/q < u) :
    Fintype.card (Row Q) < 2^(u*q) := by
  simp only [Row,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact Nat.pow_lt_pow_right (by decide) (by have := (Nat.div_lt_iff_lt_mul pos).mp high; omega)

-- Optimizing the number of discovery pointers entirely in integers.
theorem pointer_bound (W g d B : ℕ) (positive : 1 ≤ g) (fit : g ≤ W)
    (space : 2*(d+3) ≤ 2^B) (scale : 4*W ≤ B*2^B) :
    (W-g+1)*Nat.clog 2 (g+d+2) ≤ W*B := by
  let r := Nat.clog 2 (g+d+2)
  by_cases lo : r ≤ B
  · exact Nat.mul_le_mul (by omega) lo
  let t := r-(B+1)
  have lt : 2^(B+t) < g+d+2 := by
    by_contra! h
    have : r ≤ B+t := Nat.clog_le_of_le_pow h
    unfold t at this
    omega
  rw [pow_add] at lt
  have step : t+1 ≤ 2^t := Nat.lt_two_pow_self
  have units : 2^B*(t+1) ≤ 2*(g-1) := by
    have := Nat.mul_le_mul_left (2^B) step
    have := Nat.le_mul_of_pos_right (2^B) (by positivity : 0 < 2^t)
    omega
  have saving : W*(t+1) ≤ (g-1)*B := by
    nlinarith [Nat.mul_le_mul_right (t+1) scale,Nat.mul_le_mul_left B units]
  have e : r = B+(t+1) := by unfold t; omega
  change _ * r ≤ _
  rw [e]
  nlinarith [Nat.mul_le_mul_right B (show W-g+1+(g-1) = W by omega).le,
    Nat.mul_le_mul_right (t+1) (by omega : W-g+1 ≤ W)]

theorem discovery_ceiling (W g d B : ℕ) (positive : 1 ≤ g) (fit : g ≤ W)
    (space : 2*(d+3) ≤ 2^B) (scale : 4*W ≤ B*2^B) :
    Fintype.card (Names g d W) ≤ 2^(W*B) := by
  simp only [Names,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  apply (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (g+d+2)) _).trans
  rw [← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) (pointer_bound _ _ _ _ positive fit space scale)

theorem static_gap {D : Type} [Fintype D] (d W B : ℕ) (decode : D → Row (2^d))
    (bound : Fintype.card D ≤ Fintype.card (Flags d W) * 2^(W*B))
    (size : 8*d ≤ W) (price : W*(B+17) < 2^d) : ¬Function.Surjective decode := by
  intro onto
  have h := (Fintype.card_le_of_surjective _ onto).trans bound
  simp only [Flags,Row,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_add] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  nlinarith

theorem pointer_scale (d B l W : ℕ) (big : 4 ≤ d) (rounding : 2^l ≤ 2*d)
    (bits : B+2*l = d+6) (lower : d ≤ 2*B) (rate : W*d ≤ 2*2^d) :
    4*W ≤ B*2^B := by
  have t : 2^(2*l) ≤ 4*d*d := by
    rw [mul_comm 2,pow_mul]
    nlinarith [Nat.pow_le_pow_left rounding 2]
  have power : 64*2^d ≤ 2^B*(4*d*d) := by
    rw [show 64*2^d = 2^(d+6) by rw [pow_add]; ring,← bits,pow_add]
    exact Nat.mul_le_mul_left _ t
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < d)
  nlinarith [Nat.mul_le_mul_right (d*2^B) lower]

def staticCost (A B d low J l : ℕ) := A*d+B*low+A*J+J*(l+3)*2^l

theorem grouped_lookup {A J : Type} [Fintype A] [Fintype J] {B : Type} [Fintype B]
    (table : A → J → B → Bit) (x : A) (j : J) (y : B) :
    (∑ k, ∑ mask : B → Bit,
      (∑ i, if table i k = mask ∧ i = x then (1:Bit) else 0) *
      (∑ z, if k = j ∧ z = y then mask z else 0)) = table x j y :=
  depth_four table x j y

theorem depth_four_price (A B d low J l : ℕ) (positive : 1 ≤ l) (packets : J*l ≤ B+l)
    (slack : (A*d+B*low+A+J*(l+3)*2^l)*l^2 ≤ A*B) :
    staticCost A B d low J l * (l-1) ≤ A*B := by
  let C := A*d+B*low+A+J*(l+3)*2^l
  have c : C*l^2 ≤ A*B := slack
  have b : staticCost A B d low J l * l ≤ A*B+C*l := by
    unfold staticCost C
    nlinarith [Nat.mul_le_mul_left A packets]
  apply Nat.le_of_mul_le_mul_right _ positive
  have m := Nat.mul_le_mul_right (l-1) b
  rw [Nat.mul_sub, Nat.mul_sub,mul_one,mul_one] at m
  nlinarith [show (l-1)+1 = l by omega,
    congrArg (staticCost A B d low J l * l * ·) (show l-1+1 = l by omega)]

end RhoFloor.Track116
