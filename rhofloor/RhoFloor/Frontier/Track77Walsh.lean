module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace RhoFloor.Track77
open Finset

abbrev Mask (c : ℕ) := Finset (Fin c)

variable {c : ℕ}

/-- Supports of weight at least two are the gate addresses. The empty
support is the zero wire and singleton supports are input wires. -/
def xorGates (c : ℕ) : Finset (Mask c) :=
  (univ : Mask c).powerset.filter (fun s => 2 ≤ s.card)

theorem gate_address (s : Mask c) : s ∈ xorGates c ↔ 2 ≤ s.card := by
  simp [xorGates]

theorem xor_gate_count (c : ℕ) : #(xorGates c) = 2^c - c - 1 := by
  let u : Mask c := univ
  have eq : xorGates c = u.powerset \ (u.powersetCard 0 ∪ u.powersetCard 1) := by
    ext s
    simp [gate_address,u]
    rw [← card_eq_zero]
    omega
  have hs : u.powersetCard 0 ∪ u.powersetCard 1 ⊆ u.powerset := by
    intro s h
    simp [u]
  have hd : Disjoint (u.powersetCard 0) (u.powersetCard 1) := by
    rw [disjoint_left]
    intro s h h'
    have := (mem_powersetCard.mp h).2
    have := (mem_powersetCard.mp h').2
    omega
  rw [eq,card_sdiff_of_subset hs,card_union_of_disjoint hd,card_powerset,
    card_powersetCard,card_powersetCard]
  simp [u,Nat.sub_sub,add_comm]

def pivot (s : Mask c) (h : s.Nonempty) := s.min' h

theorem pivot_mem (s : Mask c) (h : s.Nonempty) : pivot s h ∈ s := min'_mem _ _

theorem xor_earlier (s : Mask c) (h : s.Nonempty) :
    #(s.erase (pivot s h)) < #s := card_erase_lt_of_mem (pivot_mem s h)

/-- Evaluate by support weight. The recursive call at a singleton is
elided so that only nontrivial supports perform an addition. -/
def xorEval (a : Fin c → ZMod 2) (s : Mask c) : ZMod 2 :=
  if h : s.Nonempty then
    if 2 ≤ s.card then a (pivot s h) + xorEval a (s.erase (pivot s h))
    else a (pivot s h)
  else 0
termination_by s.card
decreasing_by exact xor_earlier _ _

theorem xor_gate_rule (a : Fin c → ZMod 2) (s : Mask c) (h : s.Nonempty)
    (hg : s ∈ xorGates c) :
    xorEval a s = a (pivot s h) + xorEval a (s.erase (pivot s h)) := by
  rw [xorEval,dite_eq_left h,ite_eq_left ((gate_address s).mp hg)]

theorem walsh_character (a : Fin c → ZMod 2) (s : Mask c) : xorEval a s = ∑ i ∈ s, a i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · have hp := pivot_mem s h
      rw [← add_sum_erase _ _ hp,xorEval,dite_eq_left h]
      split
      · rw [ih _ (erase_ssubset hp)]
      · have hz : s.erase (pivot s h) = ∅ := card_eq_zero.mp (by
          rw [card_erase_of_mem hp]; omega)
        simp [hz]
    · have hz := not_nonempty_iff_eq_empty.mp h
      rw [xorEval,dite_eq_right h,hz,sum_empty]

theorem walsh_dot (a : Fin c → ZMod 2) (s : Mask c) :
    xorEval a s = ∑ i, a i * (if i ∈ s then 1 else 0) := by
  rw [walsh_character]
  simp

theorem walsh_generator (c : ℕ) :
    #((univ : Mask c).powerset) = 2^c ∧ #(xorGates c) = 2^c - c - 1 ∧
    ∀ (a : Fin c → ZMod 2) (s : Mask c), xorEval a s = ∑ i ∈ s, a i :=
  ⟨by simp,xor_gate_count c,walsh_character⟩

end RhoFloor.Track77
