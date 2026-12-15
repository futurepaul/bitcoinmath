module

public import RhoFloor.Frontier.Track89Calculus

@[expose] public section
namespace RhoFloor.Track89
open Finset
noncomputable section

abbrev Label (m n : ℕ) := Fin m × Fin n
abbrev Mono (m n r : ℕ) := Finset (Slots m n r)
abbrev Marks (m n : ℕ) := Label m n → ℕ
abbrev Chain (m n r : ℕ) := Marks m n → Mono m n r → Bit

variable {m n r : ℕ}

def mark (i : Label m n) : Marks m n := Pi.single i 1

def color : Slots m n r → Fin r := Sum.elim Prod.snd Prod.fst

def atomPair (i : Label m n) (k : Fin r) : Mono m n r :=
  {.inl (i.1,k),.inr (k,i.2)}

def low (s : ℤ) (p : Chain m n r) : Prop := ∀ e S, s < S.card → p e S = 0

def fits (C : Finset (Fin r)) (S : Mono m n r) := ∀ x ∈ S, color x ∈ C

def localZero (C : Finset (Fin r)) (p : Chain m n r) := ∀ e S, fits C S → p e S = 0

def shift (i : Label m n) (p : Chain m n r) : Chain m n r := fun e => p (e+mark i)

/-- Coefficient of a product in the square-zero algebra. -/
def squareStep (a : Label m n × Fin r) (p : Chain m n r) : Chain m n r :=
  fun e S => if atomPair a.1 a.2 ⊆ S then p (e+mark a.1) (S \ atomPair a.1 a.2) else 0

def diff (J : Finset (Label m n)) (p : Chain m n r) : Chain m n r :=
  ∑ a ∈ J ×ˢ univ, squareStep a p

variable {C : Finset (Fin r)} {J : Finset (Label m n)} {p q : Chain m n r} {s : ℤ}

theorem atom_card (i : Label m n) (k : Fin r) : (atomPair i k).card = 2 := by
  simp [atomPair]

theorem low_add (h : low s p) (g : low s q) : low s (p+q) := by
  intro e S hs
  simp [h e S hs,g e S hs]

theorem local_add (h : localZero C p) (g : localZero C q) : localZero C (p+q) := by
  intro e S hs
  simp [h e S hs,g e S hs]

theorem local_mono {B : Finset (Fin r)} (h : localZero C p) (g : B ⊆ C) :
    localZero B p := fun e S hs => h e S (fun x hx => g (hs x hx))

theorem d_apply (J : Finset (Label m n)) (p : Chain m n r) (e S) :
    diff J p e S = ∑ i ∈ J, ∑ k : Fin r,
      if atomPair i k ⊆ S then p (e+mark i) (S \ atomPair i k) else 0 := by
  simp only [diff,Finset.sum_apply,sum_product,squareStep]

theorem d_add (J : Finset (Label m n)) (p q : Chain m n r) :
    diff J (p+q) = diff J p + diff J q := by
  funext e S
  simp only [Pi.add_apply,d_apply,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by split <;> simp

theorem d_z (J : Finset (Label m n)) : diff J (0 : Chain m n r) = 0 := by
  funext e S
  simp [d_apply]

theorem d_low (J : Finset (Label m n)) (h : low s p) : low (s+2) (diff J p) := by
  intro e S hs
  rw [d_apply]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro k _
  split
  · rename_i he
    have ht := card_sdiff_add_card_eq_card he
    rw [atom_card] at ht
    exact h _ _ (by omega)
  rfl

theorem d_local (J : Finset (Label m n)) (h : localZero C p) : localZero C (diff J p) := by
  intro e S hs
  rw [d_apply]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro k _
  split
  · exact h _ _ (fun x hx => hs x (sdiff_subset hx))
  rfl

theorem d_shift (J : Finset (Label m n)) (i : Label m n) (p : Chain m n r) :
    diff J (shift i p) = shift i (diff J p) := by
  funext e S
  simp only [shift,d_apply,add_right_comm e _ (mark i)]

private theorem step_comm (a b : Label m n × Fin r) (p : Chain m n r) :
    squareStep a (squareStep b p) = squareStep b (squareStep a p) := by
  funext e S
  let A := atomPair a.1 a.2
  let B := atomPair b.1 b.2
  have he : (S \ A) \ B = (S \ B) \ A := by
    ext x
    simp only [mem_sdiff]
    tauto
  simp only [squareStep,subset_sdiff,add_right_comm e (mark a.1) (mark b.1)]
  rw [show (S \ atomPair a.1 a.2) \ atomPair b.1 b.2 = _ from he]
  split_ifs <;> first | rfl | solve_by_elim [Disjoint.symm] | grind [Disjoint.symm]

private theorem step_square (a : Label m n × Fin r) (p : Chain m n r) :
    squareStep a (squareStep a p) = 0 := by
  funext e S
  have hn : ¬ Disjoint (atomPair a.1 a.2) (atomPair a.1 a.2) := by simp [atomPair]
  simp only [squareStep,subset_sdiff,hn,and_false,ite_false,ite_self,Pi.zero_apply]

theorem d_square (J : Finset (Label m n)) (p : Chain m n r) :
    diff J (diff J p) = 0 := by
  let T : Finset (Label m n × Fin r) := J ×ˢ univ
  have he (a) : squareStep a (diff J p) = ∑ b ∈ T, squareStep a (squareStep b p) := by
    funext e S
    simp only [diff,Finset.sum_apply,squareStep,T]
    split <;> simp
  change (∑ a ∈ T, squareStep a (diff J p)) = 0
  simp only [he]
  rw [← sum_product']
  apply sum_involution (fun a _ => a.swap)
  · rintro ⟨a,b⟩ _
    change squareStep a (squareStep b p) + squareStep b (squareStep a p) = 0
    rw [step_comm]
    funext e S
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨a,b⟩ _ h e
    have ht : a = b := (Prod.mk.inj e).1.symm
    exact h (ht ▸ step_square b p)
  · intro a _
    exact Prod.swap_swap _
  intro a ha
  exact mem_product.mpr (mem_product.mp ha).symm
