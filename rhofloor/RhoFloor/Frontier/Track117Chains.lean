module
public import RhoFloor.Frontier.Track117ArmA
public import RhoFloor.Frontier.Track117ArmB
public import RhoFloor.Frontier.Track117ArmC
public import RhoFloor.Frontier.Track117ArmD
public import RhoFloor.Frontier.Track117ArmE
public import RhoFloor.Frontier.Track117ArmF
public import RhoFloor.Frontier.Track117SquaresA
public import RhoFloor.Frontier.Track117SquaresB
public import RhoFloor.Frontier.Track117SquaresC
public import RhoFloor.Frontier.Track117SquaresD

@[expose] public section
namespace RhoFloor.Track117
open Track113

theorem three_search : ∀ p ∈ layouts5, if p.1+p.2.1+p.2.2.1 = 9 then
    candidates5 p &&& (full 24 ^^^ classified p) = 0 else candidates5 p = 0 := by
  intro p hp
  simp only [layouts5,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact arm0
  · exact arm1
  · exact arm2
  · exact arm3
  · exact arm4
  · exact arm5
  · exact arm6
  · exact arm7
  · exact arm8
  · exact arm9
  · exact arm10
  · exact arm11
  · exact arm12
  · exact arm13
  · exact arm14
  · exact arm15
  · exact arm16
  · exact arm17
  · exact arm18
  · exact arm19
  · exact arm20
  · exact arm21
  · exact arm22
  · exact arm23
  · exact arm24
  · exact arm25
  · exact arm26
  · exact arm27
  · exact arm28
  · exact arm29

theorem arm_classified {p : Layout} (hp : p ∈ layouts5) {D : Four} (arm : Arm p D) :
    p.1+p.2.1+p.2.2.1 = 9 ∧ ∃ m ∈ masks, D = outsideMask m := by
  obtain ⟨r,hr,ok,h⟩ := arm_support _ _ arm
  have t := three_search p hp
  split at t
  next e =>
    have v := congrArg (fun n : ℕ => n.testBit r) t
    simp only [Nat.testBit_and,Nat.testBit_xor,full_bit,decide_eq_true hr,ok] at v
    have pos : (classified p).testBit r := by
      cases j : (classified p).testBit r <;> simp [j] at v ⊢
    obtain ⟨m,s,b⟩ := mask_member p r pos
    exact ⟨e,m,s,h _ b⟩
  simp [t] at ok

theorem four_consecutive {p q : Layout} (hp : p ∈ layouts5) (hq : q ∈ layouts5)
    (different : p.1+p.2.1+p.2.2.1 ≠ q.1+q.2.1+q.2.2.1)
    (D E : Four) (a : Arm p D) (b : Arm q E) : False :=
  different ((arm_classified hp a).1.trans (arm_classified hq b).1.symm)

private theorem no_around {f g : Four} (h : ¬ HasCycle f) (hg : g ∈ around f) :
    ¬ HasCycle g := by
  intro H
  simp only [around,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h H
  · exact h (cycle_rotation _ (cycle_rotation _ (cycle_rotation _ H)))
  · exact h (cycle_rotation _ (cycle_rotation _ H))
  · exact h (cycle_rotation _ H)
  · exact h (cycle_reversal _ H)
  · exact h (cycle_rotation _ (cycle_reversal _ H))
  · exact h (cycle_rotation _ (cycle_rotation _ (cycle_reversal _ H)))
  · exact h (cycle_rotation _ (cycle_rotation _ (cycle_rotation _ (cycle_reversal _ H))))


theorem no_outside_cycle {p : Layout} (hp : p ∈ layouts5) {D : Four} (arm : Arm p D)
    (F : Four) (order : F ∈ allViews D) : ¬ HasCycle F := by
  obtain ⟨_,m,mem,rfl⟩ := arm_classified hp arm
  have no : ¬ HasCycle (outsideMask m) ∧ ¬ HasCycle (fun a b d c => outsideMask m a b c d) ∧
      ¬ HasCycle (fun a c b d => outsideMask m a b c d) := by
    simp only [masks,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact outside0
    · exact outside1
    · exact outside2
    · exact outside3
    · exact outside4
    · exact outside5
    · exact outside6
    · exact outside7
  simp only [allViews,List.mem_append] at order
  rcases order with (x|y)|z
  · exact no_around no.1 x
  · exact no_around no.2.1 y
  exact no_around no.2.2 z

end RhoFloor.Track117
