module
public import RhoFloor.Frontier.Track118Fallback
public import RhoFloor.Frontier.Track118Support
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

variable {I V X : Type}

theorem recover_placement (root : V) (child : V → V → Prop)
    (reachable : ∀ v, Relation.ReflTransGen child root v)
    (left right : V → ℕ) (output : left root = right root)
    (wires : ∀ u v, child u v → left u = right u → left v = right v) :
    left = right := by
  funext v
  induction reachable v with
  | refl => exact output
  | tail _ edge ih => exact wires _ _ edge ih

theorem placement_count [Fintype I] (w : I → ℕ) (rows : Finset X) (free : ℕ)
    (place : (∀ i, Equiv.Perm (Fin (w i))) × Fin (2^free) → X)
    (decode : Function.Injective place) (ok : ∀ i, place i ∈ rows) :
    (∏ i, (w i).factorial)*2^free ≤ #rows := by
  have h := card_le_card_of_injOn place (s := univ) (t := rows) (fun i _ => ok i) decode.injOn
  simpa [Fintype.card_prod,Fintype.card_pi,Fintype.card_perm] using h

-- Use a common argument x for the exponential series on every layer.
theorem layer_gain [Fintype I] (w : I → ℕ) (s r : ℕ)
    (fit : Fintype.card I*2^r ≤ s) :
    2^(r*∑ i, w i) ≤ 2^(2*s)*∏ i, (w i).factorial := by
  have h := Finset.prod_le_prod (s := univ) fun i _ => factorial_budget (2^r) (w i)
  rw [prod_pow_eq_pow_sum,prod_mul_distrib,prod_const,card_univ,← pow_mul,← pow_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by nlinarith)))

theorem background_mass [Fintype I] (w : I → ℕ) (s r a t loss free C : ℕ)
    (fit : Fintype.card I*2^r ≤ s)
    (impl : (∏ i, (w i).factorial)*2^free ≤ C)
    (bill : a+(2*a+4)*(∑ i, w i)+2*s ≤ t+loss+r*(∑ i, w i)) :
    2^(free+(a+(2*a+4)*(∑ i, w i))) ≤ 2^(t+loss)*C := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(2*s) by positivity)
  rw [← pow_add]
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show
    2*s+(free+(a+(2*a+4)*(∑ i, w i))) ≤ (t+loss)+(r*(∑ i, w i)+free) by omega)
  apply b.trans
  rw [pow_add,pow_add _ (r*_)]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (layer_gain w s r fit))).trans
  exact le_trans (by ring_nf; exact le_rfl :
    _ ≤ 2^(2*s)*(2^(t+loss)*((∏ i, (w i).factorial)*2^free)))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ impl))

theorem routing_obstruction (C deleted total l loss gap : ℕ)
    (background : total ≤ C*2^(l+loss))
    (signal : deleted*2^(l+loss+gap) ≤ total) (small : 3 ≤ gap) :
    deleted*2^gap ≤ C ∧ C-deleted ≤ C ∧ 7*C ≤ 8*(C-deleted) := by
  have h : deleted*2^gap ≤ C := by
    rw [add_comm _ gap,pow_add,mul_comm (2^gap),← mul_assoc] at signal
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(l+loss) by positivity)
    convert signal.trans background using 1
    ring
  have t := (Nat.mul_le_mul_left deleted (Nat.pow_le_pow_right (by decide : 0 < 2) small)).trans h
  omega

-- A symmetric estimate may lose the factor once at each end of the comparison.
theorem minimum_step [Fintype I] (truth approx : I → ℝ) (pick : I) (F G : ℝ)
    (pos : 0 ≤ G) (choice : ∀ i, approx pick ≤ approx i)
    (upper : ∀ i, approx i ≤ F*truth i) (lower : truth pick ≤ G*approx pick) :
    (Fintype.card I:ℝ)*truth pick ≤ G*F*(∑ i, truth i) := by
  rw [mul_sum,← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  exact lower.trans (mul_le_mul_of_nonneg_left ((choice i).trans (upper i)) pos)

theorem accuracy_bits (q : ℕ) :
    (2:ℕ)^(49*q) * 2^(51*q) = (2^q)^100 ∧
    (2:ℕ)^(49*q) * 2^(49*q) * 2^(2*q) = (2^q)^100 := by
  simp only [← pow_add,← pow_mul]
  constructor <;> congr 1 <;> omega

theorem walk_decay (mass len : ℕ → ℕ) (rate steps : ℕ)
    (start : len 0 = 0) (grow : ∀ i < steps, len i ≤ len (i+1))
    (step : ∀ i < steps,
      mass (i+1)^100*2^(rate*(len (i+1)-len i)) ≤ mass i^100) :
    mass steps^100*2^(rate*len steps) ≤ mass 0^100 := by
  induction steps with
  | zero => simp [start]
  | succ n ih =>
    have h := step n (by omega)
    have e : rate*len (n+1) = rate*(len (n+1)-len n)+rate*len n := by
      rw [← mul_add,Nat.sub_add_cancel (grow n (by omega))]
    rw [e,pow_add,← mul_assoc]
    exact (Nat.mul_le_mul_right _ h).trans
      (ih (fun i hi => grow i (by omega)) (fun i hi => step i (by omega)))

theorem witness_price (C total a g l rate : ℕ) (pos : 0 < C)
    (walk : C^100*2^(rate*l) ≤ total^100) (witness : total ≤ C*2^(a+(2*a+4)*g)) :
    rate*l ≤ 100*(a+(2*a+4)*g) := by
  have h := walk.trans (Nat.pow_le_pow_left witness 100)
  rw [mul_pow,← pow_mul,mul_comm _ 100] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_left h (by positivity))

theorem rare_parent (base : Bank X) (d a s H l C total rate : ℕ) (t : X → Bool)
    (length : base.length = d+2) (names : s+d+2 ≤ 2^a) (one : 1 ≤ H) (room : H ≤ s)
    (pos : 0 < C) (walk : C^100*2^(rate*l) ≤ total^100)
    (witness : ∀ g, Easy base g t → total ≤ C*2^(a+(2*a+4)*g))
    (cut : 100*(a+(2*a+4)*H) < 2*l) (accuracy : rate = 51 ∨ rate = 2)
    (estimate : Bool → ℕ)
    (retained : ∀ mode, 0 < estimate mode ↔ Positive mode a s H base t) :
    estimate false = 0 ∧ estimate true = 0 := by
  have z (mode : Bool) : estimate mode = 0 := by
    by_contra! nz
    have easy := (exact_support d length names one room _).mp ((retained mode).mp (Nat.pos_of_ne_zero nz))
    have := witness_price _ _ _ _ _ _ pos walk (witness H easy)
    rcases accuracy with rfl|rfl <;> omega
  exact ⟨z false,z true⟩

theorem linear_floor (s a l g : ℕ) (pos : 1 ≤ a) (region : 4*a*s ≤ 128*l)
    (bound : 2*l ≤ 100*(a+(2*a+4)*g)) : s ≤ 1600 + 9600*g := by
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith [Nat.mul_le_mul_right g pos]

end RhoFloor.Track118
