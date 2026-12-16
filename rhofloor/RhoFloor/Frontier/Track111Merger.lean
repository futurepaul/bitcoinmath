module
public import RhoFloor.Frontier.Track111Spectrum
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- The truth-code index lists the four input pairs in binary order. -/
def unary (a : Fin 4) (x : ℕ) := (a.val / 2^x)%2

def orbitCode (op : Fin 16) (a b c : Fin 4) : ℕ :=
  let eval := fun x y => unary c ((op.val / 2^(2*unary a x+unary b y))%2)
  eval 0 0 + 2*eval 0 1 + 4*eval 1 0 + 8*eval 1 1

def realizes (op : Fin 16) (z : ℕ) : Prop :=
  ∃ a b c : Fin 4, orbitCode op a b c = z

theorem binary_orbit (op : Fin 16) : ¬(realizes op 8 ∧ realizes op 6) := by
  unfold realizes
  fin_cases op <;> decide +kernel

def signedMenu (n k : ℕ) := 4*(2*n+1)*2^(2*n)*(1+4*n*k)^(k+1)

theorem missing_menu {X : Type} [Fintype X] (menu : Finset X) {n k : ℕ}
    (count : menu.card ≤ signedMenu n k) (tables : Fintype.card X = 2^(2^k))
    (room : signedMenu n k < 2^(2^k)) :
    ∃ y : X, y ∉ menu := by
  by_contra! h
  have e := card_le_card (show univ ⊆ menu from fun i _ => h i)
  rw [card_univ,tables] at e
  omega

theorem arity_cap {X : Type} {menu : Set X} {y : X} {j k : ℕ}
    (excluded : y ∉ menu) (project : k ≤ j → y ∈ menu) : j < k :=
  lt_of_not_ge fun h => excluded (project h)

theorem side_information {j b : ℕ} (two : 2 ≤ j)
    (info : 2^(2^j) ≤ 2^(b+1)+2) : 2^j ≤ b+1 := by
  by_contra! bad
  have p : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) two
  have q := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1+1 ≤ 2^j from bad)
  rw [pow_succ] at q
  have r : 16 ≤ 2^(2^j) := Nat.pow_le_pow_right (by decide : 0 < 2) p
  omega

theorem side_linear (j : ℕ) (two : 2 ≤ j) : 4*j ≤ 4+2^j := by
  induction j, two using Nat.le_induction with
  | base => decide
  | succ j h ih =>
    have p : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_succ]
    omega

theorem price_marks {h k j b : ℕ} (low : 2 ≤ h) (large : 5*k ≤ 2^h)
    (two : 2 ≤ j) (cap : j < k)
    (info : 2^(2^(min j h)) ≤ 2^(b+(j-h)+1)+2) :
    (j ≤ h → 2^j-1 ≤ b) ∧ (h < j → 2^h-1-(j-h) ≤ b) ∧ 4*j ≤ 5+b := by
  have cost := side_information (le_min two low) info
  have := side_linear j two
  rcases le_or_gt j h with he | he
  · rw [min_eq_left he] at cost
    omega
  rw [min_eq_right he.le] at cost
  omega

/-- Each remaining free mark or side signal can be fixed to a bit.
The nonconstant postprocessings are identity and complement. -/
theorem information_count {X : Type} [Fintype X] {j h b : ℕ}
    (all : Fintype.card X = 2^(2^(min j h)))
    (realize : Option ((Fin (b+(j-h)) → Bool) × Bool) ⊕ Unit → X)
    (onto : Function.Surjective realize) :
    2^(2^(min j h)) ≤ 2^(b+(j-h)+1)+2 := by
  have c := Fintype.card_le_of_surjective realize onto
  rw [all] at c
  rw [pow_succ]
  simpa [Fintype.card_fun,add_assoc] using c

end RhoFloor.Track111
