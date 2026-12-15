module

public import RhoFloor.Frontier.Track79Readings

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Jump
open Submodule

theorem double_essential : Essential doubleCCZ := by
  unfold Essential
  decide +kernel

theorem double_zero (u v : Six) :
    ∃ x, diff v (diff u doubleCCZ) x = 0 := by
  have h : ∀ a b : Triple, ∃ x, diff b (diff a ccz) x = 0 := by decide +kernel
  obtain ⟨x,hx⟩ := h (shuffle u).1 (shuffle v).1
  obtain ⟨y,hy⟩ := h (shuffle u).2 (shuffle v).2
  have he (p : Six) : doubleCCZ p = ccz (shuffle p).1 + ccz (shuffle p).2 := by
    simp [doubleCCZ,Games.pairing,liftPair,prod,ccz,shuffle,firstBit,secondBit,thirdBit]
    ring
  refine ⟨shuffle.symm (x,y),?_⟩
  refine Eq.trans ?_ ((congrArg₂ (· + ·) hx hy).trans (add_zero _))
  simp only [diff_apply,he,map_add,LinearEquiv.apply_symm_apply,Prod.fst_add,Prod.snd_add]
  ring

def wires4 : List (Gate Six) :=
  [((fun x => prod x.1.2),fun x => x.2.2),
   ((fun x => x.1.2.1),fun x => x.1.2.2),
   ((fun x => prod x.1.1),fun x => x.2.1),
   ((fun x => x.1.1.1),fun x => x.1.1.2)]

theorem double_exact :
    (Legal wires4 ∧ doubleCCZ ∈ wires wires4 ∧ wires4.length = 4) ∧
    ∀ C : Circuit Six, doubleCCZ ∈ wires C.gates → 4 ≤ C.mcSize := by
  constructor
  · refine ⟨?_,?_,rfl⟩
    · simp only [wires4,Legal,wires]
      refine ⟨⟨⟨⟨trivial,?_,?_⟩,mem_sup_right (mem_span_singleton_self _),mem_sup_left ?_⟩,
        mem_sup_left (mem_sup_left ?_),mem_sup_left (mem_sup_left ?_)⟩,
        mem_sup_right (mem_span_singleton_self _),mem_sup_left (mem_sup_left (mem_sup_left ?_))⟩
      all_goals intro y x; simp [cube]
    · simp only [wires4,wires]
      exact add_mem (mem_sup_left (mem_sup_left (mem_sup_right (mem_span_singleton_self _))))
        (mem_sup_right (mem_span_singleton_self _))
  · rintro ⟨l,hl⟩ hw
    change doubleCCZ ∈ wires l at hw
    change 4 ≤ l.length
    have hc : Fintype.card Six = 64 := by decide
    have hn : l ≠ [] := by
      rintro rfl
      have h := Fintype.card_le_of_injective _ (reads_injective double_essential [] hl hw)
      rw [hc] at h
      simp at h
    have h := strict_input_bound double_essential double_zero l hl hw hn
    rw [hc] at h
    by_contra! hlt
    exact h.not_ge (Nat.pow_le_pow_right (by decide : 0 < 4) (show l.length ≤ 3 by omega))

theorem clifford_gap :
    czHH (phaseState f3) = phaseState doubleCCZ ∧
    (type_of% @f3_exact) ∧ (type_of% @double_exact) :=
  ⟨clifford_jump,f3_exact,double_exact⟩

end Jump

end
end RhoFloor.Track79
