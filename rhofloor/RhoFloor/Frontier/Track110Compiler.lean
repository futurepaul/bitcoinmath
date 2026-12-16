module
public import RhoFloor.Frontier.Track110Base

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

theorem separate_bill {I : Type} [Fintype I] [Nonempty I] (w : I → ℕ) (h : ∀ i, 1 ≤ w i) :
    (∑ i, (w i-1))+(Fintype.card I-1) = (∑ i, w i)-1 := by
  have e := sum_congr (s₁ := univ) rfl (fun i _ => Nat.sub_add_cancel (h i))
  rw [sum_add_distrib] at e
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at e
  have := Fintype.card_pos (α := I)
  change (∑ i, (w i-1))+Fintype.card I = (∑ i, w i) at e
  rw [← e]
  omega

theorem grouped_bill {I : Type} [Fintype I] (w : I → ℕ) (g b : ℕ)
    (h : ∀ i, 2 ≤ w i) (pos : 0 < g) (groups : g+b ≤ Fintype.card I) :
    (∑ i, (w i-2))+(Fintype.card I-g-b)+g+(g-1) = (∑ i, (w i-1))+g-b-1 := by
  have e := sum_congr (s₁ := univ) rfl (fun i _ => show w i-2+1 = w i-1 by have := h i; omega)
  rw [sum_add_distrib] at e
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at e
  omega

theorem selector : ∀ x u v : Bit, u+x*(u+v) = if x = 0 then u else v := by unfold Bit; decide

variable {V I : Type} [Fintype V] [Fintype I]

def draw (p : ℚ) (x : V → Bool) := ∏ i, if x i then 1-p else p

theorem avoid_mass (p : ℚ) (C : Finset V) :
    (∑ x : V → Bool, if ∀ i ∈ C, x i = false then draw p x else 0) = p^C.card := by
  let f (i : V) (b : Bool) := if i ∈ C → b = false then (if b then 1-p else p) else 0
  have localSum (i : V) : (∑ b, f i b) = if i ∈ C then p else 1 := by
    by_cases hi : i ∈ C <;> simp [f,hi]
  have e := Fintype.prod_sum f
  simp_rw [localSum] at e
  rw [← prod_filter (fun i => i ∈ C) (fun _ => p),show univ.filter (· ∈ C) = C by ext; simp,
    prod_const] at e
  rw [e]
  apply sum_congr rfl
  intro x _
  simp [f,prod_ite_zero,draw]

theorem hitting_set (C : I → Finset V) (k : ℕ) (width : ∀ i, (C i).card = k)
    (nonempty : 0 < k) (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ H : Finset V, (∀ i, ∃ v ∈ H, v ∈ C i) ∧
      (H.card:ℚ) ≤ (1-p)*Fintype.card V + Fintype.card I*p^k := by
  let pick (x : V → Bool) := univ.filter (fun v => x v)
  let miss (x : V → Bool) := univ.filter (fun i => ∀ v ∈ C i, x v = false)
  let cost (x : V → Bool) := (pick x).card + (miss x).card
  have total : ∑ x : V → Bool, draw p x = 1 := by simpa using avoid_mass p (∅ : Finset V)
  have avg : ∑ x, draw p x * (cost x:ℚ) =
      (1-p)*Fintype.card V + Fintype.card I*p^k := by
    simp only [cost,pick,miss,Nat.cast_add,mul_add,sum_add_distrib,← sum_boole (R := ℚ),mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm,sum_comm (s := (univ : Finset (V → Bool))) (t := (univ : Finset I))]
    have pos (i : V) : (∑ x : V → Bool, if x i then draw p x else 0) = 1-p := by
      have a := avoid_mass p ({i} : Finset V)
      simp only [mem_singleton,forall_eq,card_singleton,pow_one] at a
      conv_rhs => lhs; rw [← total]
      conv_rhs => rhs; rw [← a]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      cases x i <;> simp
    simp only [pos,avoid_mass,width,sum_const,card_univ,nsmul_eq_mul]
    ring
  obtain ⟨x,_,opt⟩ := exists_min_image univ cost univ_nonempty
  have bound : (cost x:ℚ) ≤ (1-p)*Fintype.card V + Fintype.card I*p^k := by
    rw [← avg]
    calc
      _ = ∑ y : V → Bool, draw p y * (cost x:ℚ) := by rw [← sum_mul,total,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro y hy
        apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (opt y hy))
        apply prod_nonneg
        intros
        split <;> linarith
  choose head hh using fun i => card_pos.mp (show 0 < (C i).card by rw [width]; exact nonempty)
  refine ⟨pick x ∪ (miss x).image head,fun i => ?_,?_⟩
  · by_cases h : ∃ v ∈ C i, x v = true
    · obtain ⟨v,hv,hx⟩ := h
      exact ⟨v,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx⟩),hv⟩
    push Not at h
    exact ⟨head i,mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
      ⟨mem_univ _,by simpa using h⟩)),hh i⟩
  exact le_trans (Nat.cast_le.mpr ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))) bound

theorem product_test : ∀ z a b : Bit, (1+z+a*b = 1 ↔ z = a*b) := by unfold Bit; decide

theorem xor_bill (r t : ℕ) (pos : 0 < r+t) :
    t+(r+t-1) = 2*t+r-1 ∧ (t = 0 → t+(r+t-1) = r-1) := by omega

theorem tseitin : ∀ a b z : Bool,
    (((!z || a) && (!z || b) && (!a || !b || z)) = true ↔ z = (a && b)) := by decide

theorem lift_pair : ∀ a t : Bit, t*a+(t+1)*a = a := by unfold Bit; decide

theorem full_adder : ∀ a b c : Bit,
    a.val + b.val + c.val = (a+b+c).val + 2*(c+(a+c)*(b+c)).val ∧
    a.val + b.val = (a+b).val + 2*(a*b).val := by unfold Bit; decide

theorem column_bill (v d : ℕ → ℕ) (m L : ℕ) (start : v 0 = m)
    (bit : ∀ i, d i ≤ 1) (step : ∀ i, v (i+1) = (v i+d i)/2) :
    m + (∑ i ∈ range L, v (i+1)) + v L ≤ 2*m + L := by
  induction L with
  | zero => simp; omega
  | succ i ih => rw [sum_range_succ]; have := bit i; have := step i; omega

theorem threshold (m L h a : ℕ) (fits : m < 2^L) (target : h ≤ m) (count : a ≤ m) :
    (h ≤ a ↔ 2^L ≤ a+(2^L-h)) ∧ a+(2^L-h) < 2^(L+1) := by rw [pow_succ]; omega

theorem conditional_clock (β ε a c : ℝ) (hc : 0 < c) (he : ε < 1) :
    β+(1-ε)*max 1 (a/c) < 1 ↔ β < ε ∧ a*(1-ε)/(1-β) < c := by
  rw [mul_max_of_nonneg _ _ (by linarith : 0 ≤ 1-ε),add_max,max_lt_iff,mul_one]
  constructor
  · rintro ⟨l,r⟩
    rw [← mul_div_assoc] at r
    have h := (div_lt_iff₀ hc).mp (show (1-ε)*a/c < 1-β by linarith)
    exact ⟨by linarith,(div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  rintro ⟨l,r⟩
  have h := (div_lt_iff₀ (by linarith : 0 < 1-β)).mp r
  rw [← mul_div_assoc]
  exact ⟨by linarith,by linarith [(div_lt_iff₀ hc).mpr (show (1-ε)*a < (1-β)*c by linarith)]⟩

end
end RhoFloor.Track110
