module
public import RhoFloor.Frontier.Track117Arms

@[expose] public section
namespace RhoFloor.Track120
open Track113 Track117

def target5 (sym : Bool) : ℕ := if sym then 0x177E7EE8 else 0x1EE7788E
def allowed5 (sym : Bool) : ℕ := if sym then 0x977E7EE9 else 0x9EE7799E

-- A packed truth table has one bit per assignment to the 24 entries of the chain.
def legalEnd (sym : Bool) (p : Layout) (i j d e : Bool) :=
  both fun a => both fun b => both fun c =>
    if (allowed5 sym).testBit (index5 p a b c d e) then full 24
    else full 24 ^^^ triple a b c i j

def chains (sym : Bool) (p : Layout) :=
  both fun a => both fun b => both fun c => both fun d => both fun e =>
    if (target5 sym).testBit (index5 p a b c d e) then
      eitherBit fun i => eitherBit fun j =>
        triple a b c i j &&& legalEnd sym p i j d e
    else full 24

def Chain (sym : Bool) (p : Layout) :=
  ∃ (A B C : Site) (D : Four), ∀ a b c d e,
    let path := ∃ i j u v, A a i u ∧ B b u v ∧ C c v j ∧ D i j d e
    ((target5 sym).testBit (index5 p a b c d e) → path) ∧
      (path → (allowed5 sym).testBit (index5 p a b c d e))

-- Strengthen the private encoding lemma of Track 117 to expose the exact support.
theorem encode_sites (A B C : Site) :
    ∃ r < 2^24, ∀ a b c i j, (triple a b c i j).testBit r = true ↔
      ∃ u v, A a i u ∧ B b u v ∧ C c v j := by
  let g := fun k : ℕ =>
    (if k < 8 then A else if k < 16 then B else C) (k.testBit 2) (k.testBit 1) (k.testBit 0)
  obtain ⟨r,hr,e⟩ := pack 24 g
  have h (k) (hk : k < 24) : (stripe 24 k).testBit r = g k := by
    rw [stripe_bit _ _ _ hk,e k hk,decide_eq_true hr,Bool.true_and]
  have t (x i j) : (entry 0 x i j).testBit r = A x i j ∧
      (entry 8 x i j).testBit r = B x i j ∧ (entry 16 x i j).testBit r = C x i j := by
    cases x <;> cases i <;> cases j <;>
      exact ⟨h _ (by decide),h _ (by decide),h _ (by decide)⟩
  have someBit (f : Bool → ℕ) : (eitherBit f).testBit r = true ↔ ∃ i, (f i).testBit r := by
    simp [eitherBit,Bool.exists_bool]
  refine ⟨r,hr,fun a b c i j => ?_⟩
  simp only [triple,someBit,Nat.testBit_and,Bool.and_eq_true, and_assoc,
    fun x i j => (t x i j).1,fun x i j => (t x i j).2.1,fun x i j => (t x i j).2.2]

theorem chain_sound {s p} (h : Chain s p) : chains s p ≠ 0 := by
  obtain ⟨A,B,C,D,H⟩ := h
  obtain ⟨r,hr,t⟩ := encode_sites A B C
  have allBit (f : Bool → ℕ) : (both f).testBit r = true ↔ ∀ i, (f i).testBit r := by
    simp [both,Bool.forall_bool]
  have someBit (f : Bool → ℕ) : (eitherBit f).testBit r = true ↔ ∃ i, (f i).testBit r := by
    simp [eitherBit,Bool.exists_bool]
  have hf : (full 24).testBit r := by rw [full_bit,decide_eq_true hr]
  intro z
  suffices (chains s p).testBit r by simp [z] at this
  simp only [chains,allBit]
  intro a b c d e
  split
  next yes =>
    obtain ⟨i,j,u,v,l,m,n,o⟩ := (H ..).1 yes
    simp only [someBit,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨i,j,(t ..).mpr ⟨u,v,l,m,n⟩,?_⟩
    simp only [legalEnd,allBit]
    intro x y z
    split
    · exact hf
    next no =>
      have zero : (triple x y z i j).testBit r = false := by
        apply Bool.eq_false_iff.mpr
        intro eg
        obtain ⟨u,v,l,m,n⟩ := (t ..).mp eg
        exact no ((H x y z d e).2 ⟨i,j,u,v,l,m,n,o⟩)
      rw [Nat.testBit_xor,hf,zero]
      rfl
  exact hf

def equivalent (s : Bool) (p q : Layout) : Prop :=
  ∀ a b c d e, let x := index5 p a b c d e
               let y := index5 q a b c d e
               (target5 s).testBit x = (target5 s).testBit y ∧
                 (allowed5 s).testBit x = (allowed5 s).testBit y

theorem reorder {s : Bool} {p q : Layout} (eq : equivalent s p q) (h : Chain s p) : Chain s q := by
  obtain ⟨A,B,C,D,f⟩ := h
  refine ⟨A,B,C,D,fun a b c d e => ?_⟩
  dsimp only
  rw [← (eq a b c d e).1,← (eq a b c d e).2]
  exact f ..

end RhoFloor.Track120
