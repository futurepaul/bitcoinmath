module

public import RhoFloor.Frontier.Track79Partial

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Buddy
variable {J : Type} [DecidableEq J] [Fintype J]

abbrev Guess (J : Type) := Word J × Bit

def affine (c : Guess J) (x : Word J) := dot c.1 x + c.2

theorem guess_iff (a : BoolFn (Word J)) : a ∈ RM _ 1 ↔ ∃ c : Guess J, a = affine c := by
  constructor
  · intro ha
    refine ⟨(fun i => slope a ha (unitBit i),a 0),funext fun p => ?_⟩
    have hp : ∑ i, p i • unitBit i = p := by funext j; simp [unitBit,Pi.single_apply]
    have hx := slope_step ha 0 p
    conv_rhs at hx => rhs; rw [← hp,map_sum]
    simpa [affine,dot,mul_comm,add_comm] using hx
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact add_mem (dot_affine a) (show (fun _ => b) ∈ RM (Word J) 1 by intro y x; simp [cube])

theorem certificate (f : BoolFn (Word J)) :
    Budget 1 f ↔ ∃ a b c : Guess J, f = affine a * affine b + affine c := by
  rw [one_iff]
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,rfl⟩
    obtain ⟨a,rfl⟩ := (guess_iff x).mp hx
    obtain ⟨b,rfl⟩ := (guess_iff y).mp hy
    obtain ⟨c,rfl⟩ := (guess_iff z).mp hz
    exact ⟨a,b,c,rfl⟩
  · rintro ⟨a,b,c,rfl⟩
    exact ⟨_,_,_,(guess_iff _).mpr ⟨a,rfl⟩,(guess_iff _).mpr ⟨b,rfl⟩,(guess_iff _).mpr ⟨c,rfl⟩,rfl⟩

variable (G : SimpleGraph J)

def support : queries G → Finset (Index J)
  | .inl _ => ∅
  | .inr (.inl i) => {i}
  | .inr (.inr (.inl i)) => {Sum.inl i,Sum.inr i}
  | .inr (.inr (.inr e)) => e.val.toFinset.map (Function.Embedding.inl)

omit [Fintype J] in
theorem support_inj : Function.Injective (support G) := by
  have len (e : G.edgeSet) : e.val.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)
  rintro (⟨⟩|i|i|e) (⟨⟩|j|j|d) he
  all_goals try solve | rfl
  all_goals try solve | have hc := congrArg Finset.card he; simp [support,len] at hc
  · have hij : i = j := by simpa [support] using he
    rw [hij]
  · have h := (congrArg (fun s => Sum.inr i ∈ s) he)
    have hij : i = j := by simpa [support] using h
    rw [hij]
  · have h := (congrArg (fun s => Sum.inr i ∈ s) he)
    simp [support] at h
  · have h := (congrArg (fun s => Sum.inr j ∈ s) he)
    simp [support] at h
  · have hed : e = d := by
      apply Subtype.ext
      apply Sym2.ext
      intro x
      have h := (congrArg (fun s => Sum.inl x ∈ s) he)
      simpa [support] using h
    rw [hed]

def sample (q : queries G) (j : Index J) : Bit := if j ∈ support G q then 1 else 0
def label : queries G → Bit
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr _) => 1

omit [Fintype J] in
theorem distinct : Function.Injective (sample G) := by
  intro a b he
  apply support_inj G
  ext i
  have hx := congrFun he i
  by_cases ha : i ∈ support G a <;> by_cases hb : i ∈ support G b <;> simp_all [sample]

omit [Fintype J] in
theorem sample_pair (q : queries G) (i j : Index J) (hn : i ≠ j) (hs : support G q = {i,j}) :
    sample G q = unitBit i + unitBit j := by
  funext k
  by_cases hi : k = i
  · subst k; simp [sample,hs,unitBit,hn]
  by_cases hj : k = j
  · subst k; simp [sample,hs,unitBit,hi]
  simp [sample,hs,unitBit,hi,hj]

omit [Fintype J] in
theorem sample_edge (i j : J) (h : G.Adj i j) :
    sample G (.inr (.inr (.inr ⟨s(i,j),h⟩))) = unitBit (.inl i)+unitBit (.inl j) := by
  apply sample_pair _ _ _ _ (by simpa using h.ne)
  ext x
  cases x <;> simp [support,Sym2.mem_iff]

omit [Fintype J] in
theorem sample_correct (f : BoolFn (Word (Index J))) :
    (∀ q, f (sample G q) = label G q) ↔ matchesGraph G f := by
  have hz : sample G (.inl ()) = 0 := by funext i; simp [sample,support]
  have hu (i) : sample G (.inr (.inl i)) = unitBit i := by
    funext j; simp [sample,support,unitBit,Pi.single_apply]
  have hb (i) : sample G (.inr (.inr (.inl i))) = unitBit (.inl i)+unitBit (.inr i) :=
    sample_pair _ _ _ _ (by simp) rfl
  constructor
  · intro h
    exact ⟨hz ▸ h (.inl ()),fun i => hu i ▸ h (.inr (.inl i)),
      fun i => hb i ▸ h (.inr (.inr (.inl i))),
      fun i j e => sample_edge G i j e ▸ h (.inr (.inr (.inr ⟨s(i,j),e⟩)))⟩
  · rintro ⟨h0,h1,h2,h3⟩ (⟨⟩|i|i|⟨e,he⟩)
    · rw [hz]; exact h0
    · rw [hu]; exact h1 i
    · rw [hb]; exact h2 i
    induction e using Sym2.inductionOn with
    | _ i j => rw [sample_edge G i j he]; exact h3 i j he

theorem table_reduction :
    G.Colorable 3 ↔ ∃ f, Budget 1 f ∧ ∀ q, f (sample G q) = label G q := by
  simp only [reduction,sample_correct]

end Buddy

end
end RhoFloor.Track79
