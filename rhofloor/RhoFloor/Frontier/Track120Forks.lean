module
public import RhoFloor.Frontier.Track120Cuts

@[expose] public section
namespace RhoFloor.Track120
open Track113

def fork (m : ℕ) : Four := fun a b c d => m.testBit (word4 a b c d)

theorem fork_generators : ∀ x y : Fin 16, x < y →
    (1 ∈ [0,x.val,y.val,x.val ||| y.val]) → (6 ∈ [0,x.val,y.val,x.val ||| y.val]) →
    x = 1 ∧ y = 6 := by decide +kernel

def forkCol (s : Bool) (c d e : Bool) :=
  let v : ℕ := if s then cell 41 2 2 20 d e else cell 22 40 40 1 d e
  readCell v c.toNat + 2*readCell v (2+c.toNat) + 4*readCell v (4+c.toNat) +
    8*readCell v (6+c.toNat)

theorem fork_labels : ∀ s a b c d,
    (forkCol s b c d ∈ [0,1,6]) ∧
    (fork (if s then 0x1861 else 0x6118) a b c d = true ↔
      forkCol s b c d = if a then 6 else 1) := by decide +kernel

private theorem orbit {f g : Four} (h : ¬HasCycle f) (hg : g ∈ around f) : ¬HasCycle g := by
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

theorem no_fork (m : ℕ) (hm : m = 0x6118 ∨ m = 0x1861) (F : Four)
    (order : F ∈ allViews (fork m)) : ¬HasCycle F := by
  have h : ¬HasCycle (fork m) ∧ ¬HasCycle (fun a b d c => fork m a b c d) ∧
      ¬HasCycle (fun a c b d => fork m a b c d) := by
    rcases hm with rfl|rfl <;>
      exact ⟨cycle_check _ (by decide +kernel),cycle_check _ (by decide +kernel),
        cycle_check _ (by decide +kernel)⟩
  simp only [allViews,List.mem_append] at order
  rcases order with (x|x)|x
  · exact orbit h.1 x
  · exact orbit h.2.1 x
  exact orbit h.2.2 x

end RhoFloor.Track120
