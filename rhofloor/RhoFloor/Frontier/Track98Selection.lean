module

public import RhoFloor.Frontier.Track98Example
public import RhoFloor.Frontier.Track98Tree

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Track67 Equiv Finset

variable {L n s d a : ℕ}

/-- Apply the very same minimum to all N-bit inputs and in both directions.
Comparison against this witness wins on either side of the symmetric game. -/
theorem canonical {A : Type} [LinearOrder A] (hn : 2 ≤ n) (ha : 0 < a)
    (family : Bits L → Perm (Cube n)) (read : ℕ → Bits L)
    (recover : Replay family read a s d) (free : ∀ k x, family k x ≠ x)
    (inv : ∀ k, Function.Involutive (family k)) (key : A → Bits L)
    (m : A) (least : ∀ y, m ≤ y) (hole : key m ∉ Set.range (decoder read)) :
    ∃ z, z = key m ∧ Perm.sign (family z) = 1 ∧ Function.Involutive (family z) ∧
      s+2*n-1-d ≤ Tclean (family z) ∧ s+n ≤ MC (family z) ∧ LocalHard (family z) s d ∧
      ∀ x y, family (key (min m y)) x = family z x ∧
        (family (key (min y m))).symm x = family z x := by
  obtain ⟨clean,mc,localH⟩ := exact_coverage (by omega) ha _ _ recover _ hole
  refine ⟨_,rfl,(all_swap hn _ (inv _) (free _)).1,inv _,clean,mc,localH,fun x y => ?_⟩
  rw [min_eq_left (least y),min_eq_right (least y)]
  exact ⟨rfl,(family _).injective (by rw [apply_symm_apply,inv _ _])⟩

theorem toy_canonical :
    (∀ z x, toyKeys z x ≠ x) ∧ (∀ z, Function.Involutive (toyKeys z)) ∧
    3 ≤ Tclean (toyKeys 1) ∧ 4 ≤ MC (toyKeys 1) ∧ LocalHard (toyKeys 1) 0 4 := by
  have free (z) (x : Cube 4) : toyKeys z x ≠ x := by
    unfold toyKeys
    split
    · simp
    exact toy_free.2 x
  have inv (z) : Function.Involutive (toyKeys z) := by
    unfold toyKeys
    split
    · intro x; simp [add_assoc]
    exact toy_free.1
  obtain ⟨_,rfl,_,_,t,u,h,_⟩ := canonical (by decide : 2 ≤ 4) (by decide : 0 < 1) _ _
    toy_replay.1 free inv (fun _ : Bool => 1) false (by decide) toy_replay.2.2.1
  exact ⟨free,inv,t,u,h⟩

theorem toy_zero_local : ¬ LocalHard (toyKeys 0) 0 4 := by
  intro h
  let f := coords (toyKeys 0) (0 : Fin 4)
  have e : f = coords id 0 + 1 := by funext x; simp [f,toyKeys,coords]
  have nc : f ∉ (1 : Space (Cube 4)) := by
    intro hf
    obtain ⟨v,hv⟩ := Submodule.mem_one.mp hf
    have a : v = f 0 := congrFun hv 0
    have b : v = f 1 := congrFun hv 1
    have t := a.symm.trans b
    simp [e,coords] at t
  have cheap : Cheap (inputs 4) 0 f := by
    rw [e]
    exact ⟨0,le_rfl,_,.start,Submodule.add_mem _ (aff_mem _ _) (Submodule.one_le.mp (aff_one _))⟩
  obtain ⟨_,_,ne⟩ := h f (aff_mem _ _) nc 0 ⊤ (by simp [Cube,Word]) _ cheap
  exact ne rfl

/-- A model with an actual failed preimage query and a nonconstant selector relation.
The cost is a finite test cost, independent of the asymptotic machine interfaces. -/
theorem reduction_model :
    let C := fun (_ : Unit) (_ : Bool) => (false,false)
    let pack := fun p : Bool × Bool => if p = (false,false) then (0 : Bits 8) else 1
    let table := fun (z : Bits 8) (_ : List Bool) => decide (z ≠ 0)
    let cost := fun T : List Bool → Bool => if T [false,false,false,false] then 1 else 0
    let query := fun p : Bool × Bool => if p = (false,false) then some false else none
    (∀ z, pack z ∈ Set.range (decoder (fun _ => 0)) → z ∈ Set.range (C ())) ∧
    Oracle (C ()) query ∧
    (∀ z, LocalHard (toyKeys z) 0 4 → 0 < cost (table z)) ∧
    (∀ z x, (∀ p : List Bool, p.length = 4 → path (C ()) x p = table z p) →
      cost (table z) ≤ 0) ∧
    ((∃ f : Unit → Bool × Bool, True ∧ ∀ i, f i ∉ Set.range (C i)) ↔
    (∃ g : Unit → Bits 8, True ∧ ∀ i, ¬ Bad (toyKeys (g i)) 0 4)) := by
  intro C pack table cost query
  have compile (z) : pack z ∈ Set.range (decoder (fun _ => 0)) → z ∈ Set.range (C ()) := by
    by_cases h : z = (false,false) <;> simp [C,pack,decoder,h]
  have ok : Oracle (C ()) query := by
    constructor
    · intro p x; simp [query,C]; exact fun h _ => h.symm
    intro p; simp [query,C,eq_comm]
  have hard (z) (hz : LocalHard (toyKeys z) 0 4) : 0 < cost (table z) := by
    have nz : z ≠ 0 := by rintro rfl; exact toy_zero_local hz
    simp [cost,table,nz]
  have wire (z x) (h : ∀ p : List Bool, p.length = 4 → path (C ()) x p = table z p) :
      cost (table z) ≤ 0 := by
    have t := h [false,false,false,false] rfl
    simp [cost,← t,path,C]
  refine ⟨compile,ok,hard,wire,?_⟩
  exact selector_equivalence (by decide : 0 < 1) C C (fun _ => query) (fun _ => id)
    (fun _ => toyKeys) (fun _ _ => 0) id pack (fun _ => table) (fun _ => cost)
    (fun _ => True) (fun _ => True) (fun _ => toy_replay.1) (fun _ => compile)
    (fun _ => ok) (fun _ _ h => h) (fun _ => hard) (fun _ => wire)
    (fun _ h => h) (fun _ h => h)

end RhoFloor.Track98
