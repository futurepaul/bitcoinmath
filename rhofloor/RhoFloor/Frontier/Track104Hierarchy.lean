module
public import RhoFloor.Frontier.Track104Tensor

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

def ind (P : Prop) : ℤ := if P then 1 else 0

theorem ring_support {I R : Type} [Fintype I] [CommRing R] (P : Prop) (c : I → R)
    (yes : P → ∃ i, c i = 1) (no : ¬P → ∀ i, c i = 0) :
    (if P then (1 : R) else 0) = 1 - ∏ i, (1 - c i) := by
  by_cases e : P
  · obtain ⟨i,hi⟩ := yes e
    rw [prod_eq_zero (mem_univ i) (by rw [hi,sub_self])]
    simp [e]
  · simp [no e,e]

theorem large_counts (d : ℕ) :
    (1 : ℂ) - (1-(d+2 : ℕ))*(1-1) = 1 ∧
    (1 : Bit) - (1-(d+2 : ℕ))*(1-1) = 1 ∧ (2 : Bit) = 0 := by
  simp; decide

variable {X : Type} {p : Ports X} {n m s : ℕ}

def bill (n m s : ℕ) :=
  8*((m+1)*(8*(n+1))*(8*(s + ((m+1)*(3*m+1)+1) + (m+1))+3)+1)+3

theorem existential_net [Fintype X] (size : Fintype.card X ≤ 2^n)
    (z : p (fun _ => 0)) (V : X × Bits m → Prop)
    (matrix : Net (fresh p m) s (fun x => ind (V x))) :
    Net p (bill n m s) (fun x => ind (∃ w, V (x,w))) := by
  let S (x : X) := univ.filter (fun w => V (x,w))
  obtain ⟨L,hL⟩ := simultaneous size S
  let I := Fin (m+1) × Fin (8*(n+1))
  let f (j : I) (x : X) : ℤ := hits (S x) (L j.1 j.2)
  have each (j : I) : Net p (s+((m+1)*(3*m+1)+1)+(m+1)) (f j) := by
    have a := hash_test z (L j.1 j.2)
    have u := rules_net.1 a (Nat.add_le_add_right
      (Nat.mul_le_mul_right (3*m+1) j.1.isLt) 1)
    convert rules_net.2.2.2 (rules_net.2.2.1 matrix u) using 1
    funext x
    simp only [f,hits,S,filter_filter,← sum_boole,ind]
    apply sum_congr rfl
    intro w _
    split_ifs <;> simp_all only [mul_one,mul_zero, one_ne_zero]; tauto
  have a := complement_net (multiply_all univ _ ⟨_,z⟩ (fun i _ => complement_net (each i)))
  convert a using 1
  · simp [I,bill]
  funext x
  apply ring_support (c := fun j => f j x)
  · rintro ⟨w,hw⟩
    obtain ⟨k,i,e⟩ := hL x ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
    exact ⟨(k,i),by simp [f,e]⟩
  · intro h j
    push Not at h
    simp [f,hits,S,h]

def flipP (b : Bool) (P : Prop) := if b then ¬P else P

theorem negate_net (V : X → Prop) (b : Bool) (h : Net p s (fun x => ind (V x))) :
    Net p (8*s+3) (fun x => ind (flipP b (V x))) := by
  cases b
  · exact rules_net.1 h (by omega)
  convert complement_net h using 1
  funext x
  by_cases e : V x <;> simp [ind,flipP,e]

-- b = true selects a universal block. The matrix and all longer
-- exterior spaces use the same variable convention.
def level (k B : ℕ) : Bool → (X : Type) → Ports X → (X → Prop) → Prop :=
  Nat.rec (motive := fun _ => Bool → (X : Type) → Ports X → (X → Prop) → Prop)
    (fun _ _ p V => Net p B (fun x => ind (V x)))
    (fun _ prev b X p V => ∃ m ≤ B, ∃ W : X × Bits m → Prop,
      prev (!b) _ (fresh p m) W ∧ ∀ x, V x ↔ flipP b (∃ w, flipP b (W (x,w)))) k

def polyCost (k B n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => B)
    (fun _ prev a => 8*bill a B (8*prev (a+B)+3)+3) k n

theorem cost_polynomial (k : ℕ) (B : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ n, Q.eval n = polyCost k (B.eval n) n := by
  suffices ∀ U : Polynomial ℕ, ∃ Q : Polynomial ℕ, ∀ n,
      Q.eval n = polyCost k (B.eval n) (U.eval n) by simpa using this Polynomial.X
  induction k with
  | zero => exact fun _ => ⟨B,fun _ => rfl⟩
  | succ k ih =>
    intro U
    obtain ⟨Q,hQ⟩ := ih (U+B)
    refine ⟨8*(8*((B+1)*(8*(U+1))*(8*((8*Q+3) + ((B+1)*(3*B+1)+1) + (B+1))+3)+1)+3)+3,?_⟩
    intro n
    change _ = 8*bill _ _ (8*polyCost k _ _ + 3)+3
    simp [bill,hQ]

theorem hierarchy [Fintype X] (k B : ℕ) (b : Bool) (V : X → Prop) (h : level k B b X p V)
    (size : Fintype.card X ≤ 2^n) (z : p (fun _ => 0)) :
    Net p (polyCost k B n) (fun x => ind (V x)) := by
  induction k generalizing b X n with
  | zero => exact h
  | succ k ih =>
    obtain ⟨m,hm,W,hw,e⟩ := h
    have sz : Fintype.card (X × Bits m) ≤ 2^(n+B) := by
      rw [Fintype.card_prod, bits_card,pow_add]
      exact Nat.mul_le_mul size (Nat.pow_le_pow_right (by decide) hm)
    have mat := ih _ W hw sz (.inl ⟨_,z,rfl⟩)
    have a := existential_net size z _ (negate_net W b mat)
    have u := negate_net _ b a
    have eq : V = fun x => flipP b (∃ w, flipP b (W (x,w))) := funext fun x => propext (e x)
    rw [eq]
    apply rules_net.1 u
    change 8*bill n m _ + 3 ≤ 8*bill n B (8*polyCost k B (n+B)+3)+3
    unfold bill
    gcongr

theorem universal_semantics (V : X → Prop) :
    flipP true (∃ x, flipP true (V x)) ↔ ∀ x, V x := by simp [flipP]

theorem alternating_example :
    (∀ x : Bit, ∃ y : Bit, x+y = 0) ∧ ¬ (∃ y : Bit, ∀ x : Bit, x+y = 0) ∧
    (∑ b : Bit, (if b = 0 then 1 else -1 : ℤ) * guardVal b 2) = -1 := by
  unfold guardVal; decide

end RhoFloor.Track104
