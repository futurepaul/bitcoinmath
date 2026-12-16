module

public import RhoFloor.Frontier.Track98Coverage
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Finset Track67 Equiv
open scoped Classical

variable {X A I : Type} {u : ℕ}

def emit (C : X → X × Bool) (p : X × List Bool) :=
  ((C p.1).1,(C p.1).2 :: p.2)

def doubled (C : X → X × Bool) (u : ℕ) (x : X) := (emit C)^[u] (x,[])

def Valid (C : X → X × Bool) (y : X × List Bool) (k : ℕ) (x : X) :=
  (emit C)^[k] (x,y.2.drop k) = y

theorem longest_hole (C : X → X × Bool) (y : X × List Bool)
    (len : y.2.length = u) (miss : y ∉ Set.range (doubled C u))
    (k : Fin (u+1)) (x : X) (ok : Valid C y k x)
    (longest : ∀ j : Fin (u+1), ∀ w, Valid C y j w → j ≤ k) :
    ∃ b, y.2.drop k.val = b :: y.2.drop (k.val+1) ∧ (x,b) ∉ Set.range C := by
  have lt : k.val < u := by
    by_contra! h
    have e : k.val = u := by omega
    apply miss
    refine ⟨x,?_⟩
    unfold Valid at ok
    rw [List.drop_eq_nil_of_le (by omega),e] at ok
    exact ok
  have tail := List.drop_eq_getElem_cons (show k.val < y.2.length by omega)
  refine ⟨_,tail,?_⟩
  rintro ⟨w,hw⟩
  have ex : Valid C y (k.val+1) w := by
    unfold Valid at *
    rw [Function.iterate_succ_apply]
    rw [tail] at ok
    simpa only [emit,hw] using ok
  have := longest ⟨k.val+1,by omega⟩ w ex
  exact Nat.not_succ_le_self _ this

abbrev Candidate (A X : Type) (u : ℕ) := A ×ₗ Fin (u+1) ×ₗ X

def chain (a : A) (k : Fin (u+1)) (x : X) : Candidate A X u :=
  toLex (a,toLex (k.rev,x))

theorem order_wf [LinearOrder A] [LinearOrder X] [WellFoundedLT A] [WellFoundedLT X] (u : ℕ) :
    WellFounded ((· < ·) : Candidate A X u → _ → Prop) := wellFounded_lt

theorem primary_minimum [LinearOrder A] [LinearOrder X] [Fintype A] [Fintype X]
    (C : X → X × Bool) (out : A → X × List Bool)
    (a₀ : A) (first : ∀ a, a₀ ≤ a) (len : (out a₀).2.length = u)
    (missing : out a₀ ∉ Set.range (doubled C u)) :
    ∃ (k : Fin (u+1)) (x : X) (b : Bool), Valid C (out a₀) k x ∧
      (∀ a (j : Fin (u+1)) z, Valid C (out a) j z → chain a₀ k x ≤ chain a j z) ∧
      (out a₀).2.drop k.val = b :: (out a₀).2.drop (k.val+1) ∧ (x,b) ∉ Set.range C := by
  let S := univ.filter fun p : Fin (u+1) × X => Valid C (out a₀) p.1 p.2
  have ne : S.Nonempty := ⟨(0,(out a₀).1),mem_filter.mpr ⟨mem_univ _,by simp [Valid]⟩⟩
  obtain ⟨⟨k,x⟩,hx,hmin⟩ := exists_min_image S (fun p => toLex (p.1.rev,p.2)) ne
  have ok : Valid C (out a₀) k x := (mem_filter.mp hx).2
  have best (j : Fin (u+1)) (z : X) (h : Valid C (out a₀) j z) :
      toLex (k.rev,x) ≤ toLex (j.rev,z) := hmin (j,z) (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨b,t,m⟩ := longest_hole C _ len missing k x ok (fun j z h =>
    Fin.rev_le_rev.mp (Prod.Lex.monotone_fst _ _ (best j z h)))
  refine ⟨k,x,b,ok,?_,t,m⟩
  intro a j z h
  apply Prod.Lex.toLex_le_toLex.mpr
  rcases (first a).eq_or_lt with rfl|lt
  · exact Or.inr ⟨rfl,best j z h⟩
  exact Or.inl lt

theorem shared_minimum [LinearOrder A] (key : A → X) (eval : X → I → Bool) (a : A)
    (first : ∀ b, a ≤ b) :
    ∃ z, z = key a ∧ ∀ i b,
      eval (key (min a b)) i = eval z i ∧ eval (key (min b a)) i = eval z i := by
  exact ⟨key a,rfl,fun _ b => by rw [min_eq_left (first b),min_eq_right (first b)]; exact ⟨rfl,rfl⟩⟩

/-- Class interfaces on a fixed family of queries. Complexity-theoretic results
and uniformity of the order and bit procedures are parameters. -/
theorem placement [LinearOrder A] (avoid OMIN OL₂ S₂ ZPPNP : (I → Bool) → Prop)
    (li : ∀ f, avoid f → S₂ f) (hvw : OMIN = OL₂) (symmetric : ∀ f, OL₂ f → S₂ f)
    (cai : ∀ f, S₂ f → ZPPNP f)
    (bit : A → I → Bool) (a : A) (least : ∀ b, a ≤ b)
    (uniformOrder : ∀ b, (∀ c, b ≤ c) → OMIN (bit b))
    (other : I → Bool) (liOutput : avoid other) :
    OMIN (bit a) ∧ OL₂ (bit a) ∧ S₂ (bit a) ∧ ZPPNP (bit a) ∧ ZPPNP other ∧
    ∀ i b, bit (min a b) i = bit a i ∧ bit (min b a) i = bit a i := by
  have h := uniformOrder a least
  have o := hvw ▸ h
  have s := symmetric _ o
  exact ⟨h,o,s,cai _ s,cai _ (li _ liOutput),fun _ b => by
    rw [min_eq_left (least b),min_eq_right (least b)]; exact ⟨rfl,rfl⟩⟩

theorem constant_generator :
    let C : Bool → Bool × Bool := fun _ => (false,false)
    let y := (false,[false,true])
    y ∉ Set.range (doubled C 2) ∧ Valid C y 1 true ∧
      (true,true) ∉ Set.range C := by
  simp [doubled,Valid,Function.iterate_succ_apply,emit]

end RhoFloor.Track98
