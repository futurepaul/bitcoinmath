module

public import RhoFloor.Frontier.Track84Breaker
public import RhoFloor.Frontier.Track84Garbage

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {X I J : Type} {k b : ℕ} {S : Space X}

theorem repeated (s : Finset I) {f : I → J → Word X}
    (h : ∀ i ∈ s, ∃ P, Program S k P ∧ ∀ j, f i j ∈ P) :
    ∃ Q, Program S (s.card*k) Q ∧ ∀ i ∈ s, ∀ j, f i j ∈ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [card_empty,zero_mul]; exact ⟨_,.start,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨P,hp,hf⟩ := ih (fun j hj => h _ (mem_insert_of_mem hj))
    obtain ⟨R,hr,hg⟩ := h i (mem_insert_self ..)
    rw [card_insert_of_notMem hi,Nat.succ_mul]
    refine ⟨_,chain hp hr hp.le,?_⟩
    rw [forall_mem_insert]
    exact ⟨fun _ => mem_sup_right (hg _),fun _ hj _ => mem_sup_left (hf _ hj _)⟩

def copies (b : ℕ) (F : Word I → Word J) (x : Word (Fin b × I)) (p : Fin b × J) :=
  F (fun i => x (p.1,i)) p.2

theorem copies_cost {F : Word I → Word J} (h : Computes F k) :
    Computes (copies b F) (b*k) := by
  let z (l : Fin b) (x : Word (Fin b × I)) (i : I) := x (l,i)
  have hc (l : Fin b) (_ : l ∈ univ) :
      ∃ P, Program (vars (Fin b × I)) k P ∧ ∀ j, coords (F ∘ z l) j ∈ P := by
    obtain ⟨P,hp,hf⟩ := cost_subst (v := coords id) h (z l)
    have ht : aff (fun i => coords id i ∘ z l) ≤ vars (Fin b × I) :=
      aff_le (aff_one _) (fun i => aff_mem (coords id) (l,i))
    have q := chain .start hp ht
    rw [zero_add] at q
    exact ⟨_,q,fun j => mem_sup_right (hf (aff_mem _ j))⟩
  obtain ⟨Q,hq,hf⟩ := repeated univ hc
  rw [card_univ,Fintype.card_fin] at hq
  exact ⟨_,hq,aff_le ((aff_one _).trans hq.le) (fun j => hf _ (mem_univ j.1) j.2)⟩

theorem copies_section {F : Word I → Word J} {G : Word J → Word I} (h : SectionOf F G) :
    SectionOf (copies b F) (copies b G) := by
  intro x
  funext j
  exact congrFun (h (fun i => x (j.1,i))) j.2

/-- Dispatch a parity discrepancy to the first failed check. The last slot gets
the remaining signal for free. This works in either priority order. -/
theorem route [LinearOrder I] (s : Finset I) (hs : s.Nonempty) (g : I → Word X)
    (hg : ∀ i, g i ∈ S) {a : Word X} (ha : a ∈ S) :
    ∃ P, Program S (s.card-1) P ∧ ∃ f : I → Word X, (∀ i, f i ∈ P) ∧
      (∑ i ∈ s, f i) = a ∧ ∀ i ∈ s, ∀ x, f i x ≠ 0 →
        a x ≠ 0 ∧ ∀ j ∈ s, g j x = 0 → g i x = 0 ∧ i ≤ j := by
  classical
  induction s using Finset.strongInductionOn generalizing S a with
  | _ s ih =>
    let i := s.min' hs
    have hi := s.min'_mem hs
    change i ∈ s at hi
    by_cases he : (s.erase i).Nonempty
    · have p := Program.gate .start ha (hg i)
      obtain ⟨Q,hq,f,hf,hsum,hf'⟩ := ih (s.erase i) (erase_ssubset hi) he
        (fun j => p.le (hg j)) (new_mem _ _)
      have q := chain p hq le_rfl
      have card := card_pos.mpr he
      rw [card_erase_of_mem hi] at card q
      rw [show 0+1+(s.card-1-1) = s.card-1 by omega] at q
      let u := Function.update f i (a + a * g i)
      refine ⟨_,q,u,?_,?_,?_⟩
      · intro j
        by_cases hj : j = i
        · subst j; rw [show u i = _ from Function.update_self ..]
          exact add_mem (q.le ha) (mem_sup_left (new_mem _ _))
        rw [show u j = _ from Function.update_of_ne hj _ _]
        exact mem_sup_right (hf _)
      · rw [← add_sum_erase _ _ hi,show u i = _ from Function.update_self ..,
          sum_congr (s₁ := s.erase i) (s₂ := s.erase i) (f := u) (g := f) rfl
            (fun _ hj => Function.update_of_ne (mem_erase.mp hj).1 _ _),hsum,add_assoc,double,add_zero]
      intro j hj x hn
      by_cases hji : j = i
      · subst j
        rw [show u i = _ from Function.update_self ..,Pi.add_apply,Pi.mul_apply] at hn
        exact ⟨fun e => hn (by rw [e,zero_mul,zero_add]),fun l hl _ =>
          ⟨(bit _).resolve_right (fun e => hn (by rw [e,mul_one,twice])),s.min'_le l hl⟩⟩
      rw [show u j = _ from Function.update_of_ne hji _ _] at hn
      obtain ⟨ej,ep⟩ := hf' j (mem_erase.mpr ⟨hji,hj⟩) x hn
      rw [Pi.mul_apply] at ej
      refine ⟨left_ne_zero_of_mul ej,fun l hl hlj => ep _ (mem_erase.mpr ⟨?_,hl⟩) hlj⟩
      exact fun e => right_ne_zero_of_mul ej (e ▸ hlj)
    have h : s = {i} := by
      rw [← insert_erase hi,not_nonempty_iff_eq_empty.mp he]; rfl
    rw [h]
    refine ⟨_,.start,fun _ => a,fun _ => ha,by simp,?_⟩
    simp

end RhoFloor.Track84
