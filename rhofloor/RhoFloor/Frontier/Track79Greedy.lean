module

public import RhoFloor.Frontier.Track79Gr3

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

open Compile
variable {I : Type} [DecidableEq I]

def Extends (P : Word I → Prop) (S : Finset I) (w : Word I) (i : I) (b : Bit) :=
  ∃ x, P x ∧ (∀ j ∈ S, x j = w j) ∧ x i = b

/- Try a rejected child first. In a tie follow the zero branch. -/
open Classical in
def greedy (P : Word I → Prop) : List I → Finset I → Word I → Word I
  | [], _, w => w
  | i::l, S, w =>
    let b : Bit := if Extends P S w i 0 ∧ ¬Extends P S w i 1 then 1 else 0
    greedy P l (insert i S) (Function.update w i b)

theorem both_children {P : Word I → Prop} (h0 : P 0) (h1 : ∀ i, P (unitBit i))
    {S : Finset I} {i : I} (hi : i ∉ S) : Extends P S 0 i 0 ∧ Extends P S 0 i 1 := by
  refine ⟨⟨0,h0,fun _ _ => rfl,rfl⟩,unitBit i,h1 i,fun j hj => ?_,by simp [unitBit]⟩
  have h : j ≠ i := fun e => hi (e ▸ hj)
  simp [unitBit,h]

theorem trapped {P : Word I → Prop} (h0 : P 0) (h1 : ∀ i, P (unitBit i))
    {l : List I} (hl : l.Nodup) (S : Finset I) (hs : ∀ i ∈ l, i ∉ S) : greedy P l S 0 = 0 := by
  induction l generalizing S with
  | nil => rfl
  | cons i l ih =>
    have hb := both_children h0 h1 (hs i (by simp))
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hu : Function.update (0 : Word I) i 0 = 0 := Function.update_eq_self i 0
    rw [greedy]
    simp only [hb.2,not_true_eq_false,and_false,↓reduceIte,hu]
    apply ih hl
    intro j hj
    simp [hs j (List.mem_cons_of_mem _ hj),show j ≠ i from fun e => hi (e ▸ hj)]

theorem grassmannian_trap {J : Type} [LinearOrder J] {k : ℕ} (hk : 0 < k)
    {l : List (Grass.Edge J k)} (hl : l.Nodup) :
    greedy Grass.Cone l ∅ 0 = 0 ∧ Grass.Cone (0 : Grass.Form J k) :=
  ⟨trapped (Grass.origin hk) (fun i => ⟨_,Grass.basis_form i⟩) hl _ (by simp),Grass.origin hk⟩

omit [DecidableEq I] in
theorem delta_budget [Fintype I] (x : Word I) :
    Budget (Fintype.card I-1) (unitBit x) := by
  let g (i : I) (y : Word I) := y i
  let f (i : I) (_ : Word I) := x i
  have h := check_budget (start (Word I)) univ f g (by
    intro i
    constructor <;> intro u v <;> simp [cube,f,g])
  have he : Checks f g univ = unitBit x := by
    funext y
    have hh : Checks f g univ y = 1 ↔ x = y := by
      simp [checks_exact,f,g,funext_iff]
    by_cases e : x = y
    · rw [hh.mpr e,e]; simp [unitBit]
    rw [(bit_cases _).resolve_right (mt hh.mp e),unitBit,Pi.single_eq_of_ne (Ne.symm e)]
  rw [he,card_univ] at h
  simpa [start,Circuit.mcSize] using h

omit [DecidableEq I] in
theorem mcsp_trap [Fintype I] {s : ℕ} (hs : Fintype.card I - 1 ≤ s)
    {l : List (Word I)} (hl : l.Nodup) :
    greedy (Budget s) l ∅ 0 = 0 ∧ Budget s (0 : BoolFn (Word I)) := by
  have hz : Budget s (0 : BoolFn (Word I)) := ⟨start _,Nat.zero_le _,Submodule.zero_mem _⟩
  exact ⟨trapped hz (fun x => (delta_budget x).mono hs) hl ∅ (by simp),hz⟩

end
end RhoFloor.Track79
