module
public import RhoFloor.Frontier.Track113Suppression

@[expose] public section
noncomputable section
namespace RhoFloor.Track117
open Finset
open scoped Classical

variable {K I T Ω : Type} [CommRing K] [Fintype I] [Fintype T]

-- A transcript summand inspecting a proper subset of the changed blocks
-- cancels with its partner on one untouched block. This works in characteristic two.
theorem toggle_cancel (g : Finset I → K) (i : I) (free : ∀ s, g (insert i s) = g s) :
    ∑ s ∈ (univ : Finset I).powerset, (-1:K)^s.card * g s = 0 := by
  conv_lhs => arg 1; arg 1; rw [← insert_erase (mem_univ i)]
  rw [sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
  apply sum_eq_zero
  intro s hs
  have no : i ∉ s := fun m => notMem_erase i univ ((mem_powerset.mp hs) m)
  rw [free,card_insert_of_notMem no,pow_succ]
  ring

theorem missing_block (s : ℕ) (size : s < Fintype.card I)
    (term : T → Ω → K) (edit : Finset I → Ω)
    (read : T → Finset I) (few : ∀ t, (read t).card ≤ s)
    (stable : ∀ t i, i ∉ read t → ∀ a, term t (edit (insert i a)) = term t (edit a))
    (zero : ∀ a, a.Nonempty → ∑ t, term t (edit a) = 0) :
    ∑ t, term t (edit ∅) = 0 := by
  have vanish : ∑ a ∈ (univ : Finset I).powerset, (-1:K)^a.card * ∑ t, term t (edit a) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro t _
    obtain ⟨i,_,no⟩ := exists_mem_notMem_of_card_lt_card
      (show (read t).card < (univ : Finset I).card by rw [card_univ]; exact (few t).trans_lt size)
    exact toggle_cancel (fun a => term t (edit a)) i (stable t i no)
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _)) (fun a _ ha => by
    rw [zero a (nonempty_iff_ne_empty.mpr ha),mul_zero])] at vanish
  simpa using vanish

abbrev Books {h : ℕ} (B : Fin h → ℕ) (E : Type) := ∀ j, Fin (B j) → E

variable {h n s : ℕ} {E : Type} {B : Fin h → ℕ}

def Valid (correct : Fin h → Finset (Fin n) → Books B E → E) (k : ℕ)
    (x : Finset (Fin n)) (a : Books B E) :=
  ∀ j : Fin h, j.val < k → ∃ i, a j i = correct j x a

def replaceBooks (a : Books B E) (j : Fin h) (e : E) (S : Finset (Fin (B j))) : Books B E :=
  Function.update a j (fun i => if i ∈ S then e else a j i)

theorem extend_books (correct : Fin h → Finset (Fin n) → Books B E → E)
    (causal : ∀ j x a b, (∀ l : Fin h, l < j → a l = b l) → correct j x a = correct j x b)
    (many : ∀ j, s < B j) (x : Finset (Fin n)) (a : Books B E) :
    ∀ k ≤ h, ∃ b, Valid correct k x b := by
  intro k hk
  induction k with
  | zero => exact ⟨a,fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih (by omega)
    let j : Fin h := ⟨k,hk⟩
    let c := replaceBooks b j (correct j x b) univ
    have same (i : Fin h) (hi : i < j) : c i = b i := Function.update_of_ne hi.ne ..
    refine ⟨c,fun i hi => ?_⟩
    have lt : i ≤ j := Nat.le_of_lt_succ hi
    rw [causal i x c b (fun l hl => same l (hl.trans_le lt))]
    rcases lt.eq_or_lt with rfl|less
    · refine ⟨⟨0,by have := many j; omega⟩,?_⟩
      simp [c,replaceBooks]
    rw [same i less]
    exact hb i less

theorem advice_barrier (correct : Fin h → Finset (Fin n) → Books B E → E)
    (causal : ∀ j x a b, (∀ l : Fin h, l < j → a l = b l) → correct j x a = correct j x b)
    (many : ∀ j, s < B j) (wide : s < n)
    (term : T → Finset (Fin n) → Books B E → K)
    (books : ∀ j : Fin h, ∀ t : T, ∃ read : Finset (Fin (B j)), read.card ≤ s ∧
      ∀ x a b, (∀ l, l ≠ j → a l = b l) → (∀ i ∈ read, a j i = b j i) →
        term t x a = term t x b)
    (cells : ∀ t, ∃ read : Finset (Fin n), read.card ≤ s ∧ ∀ x y a,
      (∀ i ∈ read, i ∈ x ↔ i ∈ y) → term t x a = term t y a)
    (init : Books B E) :
    ∃ x a, Valid correct h x a ∧ ¬((∑ t, term t x a) = 0 ↔ x.Nonempty) := by
  by_contra! ok
  have remove (x : Finset (Fin n)) (hx : x.Nonempty) :
      ∀ k ≤ h, ∀ a, Valid correct k x a → ∑ t, term t x a = 0 := by
    suffices ∀ d k, d+k = h → ∀ a, Valid correct k x a → ∑ t, term t x a = 0 from
      fun k hk => this (h-k) k (by omega)
    intro d
    induction d with
    | zero =>
      intro k e a ha
      have : k = h := by omega
      subst k
      exact (ok x a ha).mpr hx
    | succ d ih =>
      intro k e a ha
      let j : Fin h := ⟨k,by omega⟩
      let edit := replaceBooks a j (correct j x a)
      choose read size localEq using books j
      have stay (S) (l : Fin h) (hl : l ≠ j) : edit S l = a l := Function.update_of_ne hl ..
      have empty : edit ∅ = a := by simp [edit,replaceBooks]
      rw [← empty]
      apply missing_block s (by simpa using many j : s < Fintype.card (Fin (B j)))
        (fun t b => term t x b) edit read size
      · intro t i no S
        apply localEq t
        · intro l hl; rw [stay _ _ hl,stay _ _ hl]
        intro u hu
        have neq : u ≠ i := by rintro rfl; contradiction
        simp [edit,replaceBooks,neq]
      intro S ne
      apply ih (k+1) (by omega)
      intro l hl
      have le : l ≤ j := Nat.le_of_lt_succ hl
      rw [causal l x (edit S) a (fun u hu => stay _ _ (hu.trans_le le).ne)]
      rcases le.eq_or_lt with rfl|lt
      · obtain ⟨u,hu⟩ := ne
        exact ⟨u,by simp [edit,replaceBooks,hu]⟩
      rw [stay _ _ lt.ne]
      exact ha l lt
  obtain ⟨a,ha⟩ := extend_books correct causal many ∅ init h le_rfl
  choose read size localEq using cells
  have e : ∑ t, term t ∅ a = 0 := by
    apply missing_block s (by simpa using wide : s < Fintype.card (Fin n))
      (fun t x => term t x a) id read size
    · intro t i no S
      apply localEq t
      intro j hj
      have neq : j ≠ i := by rintro rfl; contradiction
      simp [neq]
    exact fun S ne => remove S ne 0 (Nat.zero_le _) a (fun i hi => by omega)
  exact not_nonempty_empty ((ok ∅ a ha).mp e)

theorem gap_and_parity : (-1:ℚ) ≠ 0 ∧ (-1:ZMod 2) ≠ 0 := by decide +kernel

end RhoFloor.Track117
