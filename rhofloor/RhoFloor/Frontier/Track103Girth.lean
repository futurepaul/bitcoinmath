module
public import Mathlib.Data.Set.Finite.List
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

-- Free reduced words on involutions. Nonreduced words and boundary
-- points left over by the partial swaps can stay in the finite carrier.
def room {D : Type} (K : ℕ) (i : D) (w : List D) : Prop :=
  w.length < K ∧ w.head? ≠ some i

def flipWord {D : Type} (K : ℕ) (i : D) (w : List D) : List D := by
  classical
  exact if room K i w then i :: w else
    if w.head? = some i ∧ room K i w.tail then w.tail else w

theorem cancel_letter {D : Type} {K : ℕ} {i : D} {w : List D} (h : room K i w) :
    flipWord K i (i::w) = w := by
  have n : ¬room K i (i::w) := fun e => e.2 rfl
  simp [flipWord,n,h]

theorem word_swap {D : Type} (K : ℕ) (i : D) (w : List D) :
    flipWord K i (flipWord K i w) = w ∧ (w.length ≤ K → (flipWord K i w).length ≤ K) := by
  classical
  by_cases h : room K i w
  · rw [show flipWord K i w = i::w by simp [flipWord,h]]
    exact ⟨cancel_letter h,fun _ => h.1⟩
  by_cases g : w.head? = some i ∧ room K i w.tail
  · cases w with
    | nil => simp at g
    | cons j w =>
      have e : j = i := Option.some.inj g.1
      subst j
      have t : room K i w := g.2
      rw [cancel_letter t]
      exact ⟨by simp [flipWord,t],by simp; omega⟩
  have e : flipWord K i w = w := by simp [flipWord,h,g]
  simp [e]

def wordPerm {D : Type} (K : ℕ) (i : D) :
    Equiv.Perm {w : List D // w.length ≤ K} :=
  let op := fun w : {w : List D // w.length ≤ K} =>
    (⟨flipWord K i w.val,(word_swap K i w.val).2 w.property⟩ : {w : List D // w.length ≤ K})
  let inv : Function.Involutive op := fun w => Subtype.ext (word_swap K i w.val).1
  ⟨op,op,inv,inv⟩

-- Orient the two parity sheets with d incoming and d outgoing colors.
def stepPerm {D W : Type} (gen : D × Bool → Equiv.Perm W) (i : D) :
    Equiv.Perm (Equiv.Perm W × Bool) where
  toFun x := (gen (i,x.2) * x.1,!x.2)
  invFun x := ((gen (i,!x.2))⁻¹ * x.1,!x.2)
  left_inv x := by simp
  right_inv x := by simp

def Thin {D V : Type} (σ : D → Equiv.Perm V) (K : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → s.card ≤ K →
    ∃ v ∈ s, ∃ c : D × Bool, (∀ i, σ i v ∈ s → (i,true) = c) ∧
      ∀ i, (σ i).symm v ∈ s → (i,false) = c

theorem free_ball (D : Type) [Nonempty D] (K : ℕ) :
    Thin (stepPerm (D := D) (wordPerm K)) K := by
  classical
  intro s hs hk
  obtain ⟨u,hu⟩ := hs
  let W := {w : List (D × Bool) // w.length ≤ K}
  let root := u.1.symm (⟨[],by simp⟩ : W)
  let word (x : Equiv.Perm W × Bool) := (x.1 root).val
  let level := fun x => (word x).length
  have zero : level u = 0 := by simp [level,word,root]
  have gap : ∃ m ∈ range (K+1), m ∉ s.image level := by
    by_contra! h
    have e := (card_le_card (show range (K+1) ⊆ s.image level from fun i hi => h i hi)).trans
      (card_image_le.trans hk)
    simp at e
  obtain ⟨m,hm,miss⟩ := gap
  have small : m ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have ne (x) (hx : x ∈ s) : level x ≠ m := fun e => miss (mem_image.mpr ⟨x,hx,e⟩)
  have pos : 0 < m := by have := ne u hu; omega
  obtain ⟨v,hv,top⟩ := exists_max_image (s.filter fun x => level x < m) level
    ⟨u,mem_filter.mpr ⟨hu,zero ▸ pos⟩⟩
  obtain ⟨mem,lt⟩ := mem_filter.mp hv
  have key (x) (hx : x ∈ s) (i : D × Bool) (e : word x = flipWord K i (word v)) :
      (word v).head? = some i := by
    by_contra h
    have allowed : room K i (word v) := ⟨lt.trans_le small,h⟩
    have up : level x = level v + 1 := by simp [level,e,flipWord,allowed]
    have := ne x hx
    have := top x (mem_filter.mpr ⟨hx,by omega⟩)
    omega
  let c := (word v).head?.getD (Classical.arbitrary (D × Bool))
  refine ⟨v,mem,(c.1,decide (c.2 = v.2)),?_,?_⟩
  · intro i hi
    have h : c = (i,v.2) := by
      unfold c
      rw [key _ hi (i,v.2) rfl]
      rfl
    simp [h]
  · intro i hi
    have h : c = (i,!v.2) := by
      unfold c
      rw [key _ hi (i,!v.2) rfl]
      rfl
    cases e : v.2 <;> simp [h,e]

theorem regular_inputs (D : Type) [Fintype D] [Nonempty D] (K : ℕ) :
    ∃ V : Type, Nonempty V ∧ Finite V ∧ ∃ σ : D → Equiv.Perm V, Thin σ K := by
  let W := {w : List (D × Bool) // w.length ≤ K}
  let : Fintype W := (List.finite_length_le (D × Bool) K).fintype
  exact ⟨Equiv.Perm W × Bool,inferInstance,inferInstance,_,free_ball D K⟩

theorem forest_count {D V : Type} [Fintype D] [DecidableEq V] {σ : D → Equiv.Perm V}
    {K : ℕ} (thin : Thin σ K) (s : Finset V) (size : s.card ≤ K) :
    (∑ i, ∑ v ∈ s, if σ i v ∈ s then (1:ℝ) else 0) ≤ s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain h|h := s.eq_empty_or_nonempty
    · simp [h]
    obtain ⟨v,hv,c,f,g⟩ := thin s h size
    let t := s.erase v
    have ts : t ⊂ s := erase_ssubset hv
    have sub := ih t ts ((card_le_card ts.1).trans size)
    have bound (i : D) : (∑ x ∈ s, if σ i x ∈ s then (1:ℝ) else 0) ≤
        (∑ x ∈ t, if σ i x ∈ t then (1:ℝ) else 0) + if i = c.1 then 1 else 0 := by
      have one (x : V) : (if σ i x ∈ s then (1:ℝ) else 0) ≤
          (if σ i x ∈ t then 1 else 0) + if x = (σ i).symm v then 1 else 0 := by
        simp only [t,mem_erase,Equiv.eq_symm_apply]
        split_ifs <;> grind
      have a := sum_le_sum (s := t) fun x _ => one x
      rw [sum_add_distrib,sum_ite_eq'] at a
      rw [← add_sum_erase _ _ hv]
      change (if σ i v ∈ s then (1:ℝ) else 0) +
        (∑ x ∈ t, if σ i x ∈ s then 1 else 0) ≤ _
      have b : (σ i).symm v ∈ t → (i,false) = c := fun e => g i (ts.1 e)
      have d := f i
      split_ifs at a ⊢ <;> grind
    have e := sum_le_sum (s := univ) fun i _ => bound i
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)] at e
    have card : t.card + 1 = s.card := card_erase_add_one hv
    have eq : (t.card:ℝ) + 1 = (s.card:ℝ) := by exact_mod_cast card
    linarith

end RhoFloor.Track103
