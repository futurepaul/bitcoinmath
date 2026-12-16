module
public import RhoFloor.Frontier.Track120Test0
public import RhoFloor.Frontier.Track120Test1

@[expose] public section
namespace RhoFloor.Track120
open Track117

theorem symmetric_chain : chains true (0,1,2,3,4) = 0 := by decide +kernel

theorem no_chain (s : Bool) (p : Layout) (hp : p ∈ layouts5) : ¬Chain s p := by
  intro h
  simp only [layouts5,List.mem_cons,List.not_mem_nil,or_false] at hp
  cases s
  · rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact chain_sound (reorder (q := (0, 1, 2, 3, 4)) (by unfold equivalent; decide +kernel) h) chain0
    · exact chain_sound (reorder (q := (0, 1, 2, 3, 4)) (by unfold equivalent; decide +kernel) h) chain0
    · exact chain_sound (reorder (q := (0, 1, 4, 2, 3)) (by unfold equivalent; decide +kernel) h) chain2
    · exact chain_sound (reorder (q := (0, 2, 1, 3, 4)) (by unfold equivalent; decide +kernel) h) chain3
    · exact chain_sound (reorder (q := (0, 2, 3, 1, 4)) (by unfold equivalent; decide +kernel) h) chain4
    · exact chain_sound (reorder (q := (0, 2, 4, 1, 3)) (by unfold equivalent; decide +kernel) h) chain5
    · exact chain_sound (reorder (q := (0, 2, 1, 3, 4)) (by unfold equivalent; decide +kernel) h) chain3
    · exact chain_sound (reorder (q := (0, 2, 3, 1, 4)) (by unfold equivalent; decide +kernel) h) chain4
    · exact chain_sound (reorder (q := (0, 2, 4, 1, 3)) (by unfold equivalent; decide +kernel) h) chain5
    · exact chain_sound (reorder (q := (0, 1, 4, 2, 3)) (by unfold equivalent; decide +kernel) h) chain2
    · exact chain_sound (reorder (q := (0, 4, 2, 1, 3)) (by unfold equivalent; decide +kernel) h) chain10
    · exact chain_sound (reorder (q := (0, 4, 2, 1, 3)) (by unfold equivalent; decide +kernel) h) chain10
    · exact chain_sound (reorder (q := (0, 1, 2, 3, 4)) (by unfold equivalent; decide +kernel) h) chain0
    · exact chain_sound (reorder (q := (0, 1, 2, 3, 4)) (by unfold equivalent; decide +kernel) h) chain0
    · exact chain_sound (reorder (q := (0, 1, 4, 2, 3)) (by unfold equivalent; decide +kernel) h) chain2
    · exact chain_sound (reorder (q := (0, 2, 3, 1, 4)) (by unfold equivalent; decide +kernel) h) chain4
    · exact chain_sound (reorder (q := (0, 2, 4, 1, 3)) (by unfold equivalent; decide +kernel) h) chain5
    · exact chain_sound (reorder (q := (0, 2, 3, 1, 4)) (by unfold equivalent; decide +kernel) h) chain4
    · exact chain_sound (reorder (q := (0, 2, 4, 1, 3)) (by unfold equivalent; decide +kernel) h) chain5
    · exact chain_sound (reorder (q := (0, 4, 2, 1, 3)) (by unfold equivalent; decide +kernel) h) chain10
    · exact chain_sound (reorder (q := (0, 4, 2, 1, 3)) (by unfold equivalent; decide +kernel) h) chain10
    · exact chain_sound (reorder (q := (2, 0, 3, 1, 4)) (by unfold equivalent; decide +kernel) h) chain21
    · exact chain_sound (reorder (q := (2, 0, 4, 1, 3)) (by unfold equivalent; decide +kernel) h) chain22
    · exact chain_sound (reorder (q := (2, 0, 3, 1, 4)) (by unfold equivalent; decide +kernel) h) chain21
    · exact chain_sound (reorder (q := (2, 0, 4, 1, 3)) (by unfold equivalent; decide +kernel) h) chain22
    · exact chain_sound (reorder (q := (2, 3, 4, 0, 1)) (by unfold equivalent; decide +kernel) h) chain25
    · exact chain_sound (reorder (q := (2, 0, 3, 1, 4)) (by unfold equivalent; decide +kernel) h) chain21
    · exact chain_sound (reorder (q := (2, 0, 4, 1, 3)) (by unfold equivalent; decide +kernel) h) chain22
    · exact chain_sound (reorder (q := (2, 0, 4, 1, 3)) (by unfold equivalent; decide +kernel) h) chain22
    · exact chain_sound (reorder (q := (2, 3, 4, 0, 1)) (by unfold equivalent; decide +kernel) h) chain25
  · have eq : equivalent true p (0,1,2,3,4) := by
      unfold equivalent
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    exact chain_sound (reorder eq h) symmetric_chain

end RhoFloor.Track120
