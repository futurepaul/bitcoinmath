module

public import RhoFloor.Frontier.Track67Tower
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Equiv Polynomial

def slot (b : B) : Perm Bool := if b = 0 then 1 else swap false true

variable {I X : Type} [Fintype I]

private theorem slot_sign (p : I → B) :
    Perm.sign (slot (∑ i, p i)) = ∏ i, Perm.sign (slot (p i)) := by
  suffices ∀ s : Finset I, Perm.sign (slot (∑ i ∈ s, p i)) =
      ∏ i ∈ s, Perm.sign (slot (p i)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [slot]
  | @insert i s h ih =>
    rw [sum_insert h,prod_insert h,← ih]
    rcases bit (p i) with a|a <;> rcases bit (∑ j ∈ s, p j) with b|b <;>
      simp [slot,a,b]

theorem even_matching [Fintype X] [DecidableEq X] [DecidableEq I]
    (Q : Option I × Bool ≃ X) (p : I → B) :
    let b : Option I → B := fun i => i.elim (∑ j, p j) p
    let P := Q.permCongr (Equiv.prodCongrRight fun i => slot (b i))
    Perm.sign P = 1 ∧ Function.Involutive P := by
  intro b P
  constructor
  · unfold P
    rw [Perm.sign_permCongr,Perm.sign_prodCongrRight,Fintype.prod_option]
    change Perm.sign (slot (∑ j, p j)) * (∏ i, Perm.sign (slot (p i))) = 1
    rw [← slot_sign]
    rcases Int.units_eq_one_or (Perm.sign (slot (∑ j, p j))) with h|h <;> simp [h]
  intro x
  obtain ⟨⟨i,y⟩,rfl⟩ := Q.surjective x
  by_cases h : b i = 0 <;> simp [P,slot,h]

theorem active_pair (a b u v t : B) :
    a*(u+t*(u+v))+b*(v+t*(u+v)) = a*u+b*v+t*((a+b)*(u+v)) := by ring

def paritySign (x : B) : ℚ := if x = 0 then 1 else -1

theorem parity_add (a b : B) : paritySign (a+b) = paritySign a*paritySign b := by
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> simp [paritySign]

variable {K : Type} [Field K] [Fintype K] [Algebra B K]

theorem cancel_seed (lin : K →ₗ[B] B) (onto : ∃ x, lin x = 1) {a : K} (ha : a ≠ 0) :
    ∑ v, paritySign (lin (v*a)) = 0 := by
  obtain ⟨x,hx⟩ := onto
  have eq := Equiv.sum_comp (Equiv.addLeft (x/a)) (fun v => paritySign (lin (v*a)))
  simp only [Equiv.coe_addLeft,add_mul,div_mul_cancel₀ _ ha,map_add,hx,parity_add,← mul_sum] at eq
  rw [show paritySign 1 = -1 by simp [paritySign]] at eq
  linarith

theorem orientation_bias (lin : K →ₗ[B] B) (onto : ∃ x, lin x = 1)
    (s : Finset ℕ) (hs : s.Nonempty) {m : ℕ} (width : ∀ i ∈ s, i ≤ m-2) :
    let p := ∑ i ∈ s, (Polynomial.X:K[X])^i
    |(∑ z, ∑ v, paritySign (lin (v * p.eval z))) / ((Fintype.card K:ℚ)^2)| ≤
      ((m-2:ℕ):ℚ)/Fintype.card K := by
  intro p
  obtain ⟨j,hj⟩ := hs
  have nz : p ≠ 0 := by
    intro h
    have e := congrArg (fun q : K[X] => q.coeff j) h
    simp [p,coeff_X_pow,hj] at e
  have deg : p.natDegree ≤ m-2 := natDegree_sum_le_of_forall_le _ _
    (fun i hi => by rw [natDegree_X_pow]; exact width i hi)
  let Z := univ.filter fun z => p.eval z = 0
  have count : Z.card ≤ m-2 := by
    apply le_trans _ deg
    exact card_le_degree_of_subset_roots fun _ h => (mem_roots nz).mpr (mem_filter.mp h).2
  have e (z : K) : ∑ v, paritySign (lin (v*p.eval z)) =
      if p.eval z = 0 then (Fintype.card K : ℚ) else 0 := by
    split
    · next h => simp [h,paritySign]
    next h => exact cancel_seed lin onto h
  simp_rw [e]
  rw [← sum_filter,sum_const,nsmul_eq_mul,abs_of_nonneg (by positivity)]
  have le : (Z.card:ℚ) ≤ (m-2:ℕ) := by exact_mod_cast count
  rw [sq,mul_div_mul_right _ _ (by positivity : (Fintype.card K:ℚ) ≠ 0)]
  exact div_le_div_of_nonneg_right le (by positivity)

theorem bias_width {m n b : ℕ} (size : m ≤ 2^n) :
    ((m-2:ℕ):ℚ)/2^(n+b+1) < 1/2^b := by
  rw [pow_succ,pow_add,div_lt_div_iff₀ (by positivity) (by positivity)]
  have lt : ((m-2:ℕ):ℚ) < 2^n*2 := by
    exact_mod_cast (show m-2 < 2^n*2 by have := Nat.two_pow_pos n; omega)
  linarith [mul_lt_mul_of_pos_right lt (by positivity : (0:ℚ) < 2^b)]

end RhoFloor.Track94
