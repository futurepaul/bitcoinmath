module
public import RhoFloor.Frontier.Track104Majority

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

variable {X : Type}
abbrev Wire (X : Type) := X → Bool

def Gates (C : ℕ → Set (Wire X) → Prop) :=
  ∀ {s P}, C s P → ∀ a ∈ P, ∀ b ∈ P, ∀ op : Bool → Bool → Bool,
    C (s+1) (insert (fun x => op (a x) (b x)) P)

variable {C : ℕ → Set (Wire X) → Prop} {P : Set (Wire X)} {s : ℕ}

theorem add_three (rules : Gates C) (init : C s P)
    (a b c : Wire X) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) :
    ∃ Q u v, C (s+5) Q ∧ P ⊆ Q ∧ u ∈ Q ∧ v ∈ Q ∧
      ∀ x, (a x).toNat + (b x).toNat + (c x).toNat = (u x).toNat + 2*(v x).toNat := by
  let r := fun x => xor (a x) (b x)
  let d := fun x => a x && b x
  let e := fun x => r x && c x
  let u := fun x => xor (r x) (c x)
  let v := fun x => d x || e x
  have g1 : C (s+1) (insert r P) := rules init a ha b hb xor
  have g2 : C (s+2) (insert d (insert r P)) := rules g1 a (by simp [ha]) b (by simp [hb]) (· && ·)
  have g3 : C (s+3) (insert e (insert d (insert r P))) :=
    rules g2 r (by simp) c (by simp [hc]) (· && ·)
  have g4 := rules g3 r (by simp) c (by simp [hc]) xor
  have g5 := rules g4 d (by simp) e (by simp) (· || ·)
  exact ⟨_,u,v,g5,by intro i hi; simp [hi],by simp [u],by simp [v],fun x => full_adder ..⟩

def ones (L : List (Wire X)) (x : X) := (L.map fun f => (f x).toNat).sum

theorem pair_scan (rules : Gates C) (init : C s P)
    (L : List (Wire X)) (avail : ∀ a ∈ L, a ∈ P)
    (zero : (fun _ => false) ∈ P) (c : Wire X) (hc : c ∈ P) :
    ∃ Q M, C (s+5*M.length) Q ∧ P ⊆ Q ∧ (∀ a ∈ M, a ∈ Q) ∧ M.length = (L.length+1)/2 ∧
      ∀ x, ones M x = (ones L x + (c x).toNat)/2 := by
  induction L using List.twoStepInduction generalizing s P c with
  | nil =>
    exact ⟨P,[],init,Set.Subset.rfl,by simp,by simp,fun x => by cases c x <;> simp [ones]⟩
  | singleton a =>
    obtain ⟨Q,u,v,h,sub,_,hv,e⟩ := add_three rules init a _ c (avail _ (by simp)) zero hc
    refine ⟨Q,[v],h,sub,by simpa,by simp,fun x => ?_⟩
    have q := e x
    simp [ones] at q ⊢
    cases w : u x <;> simp [w] at q <;> omega
  | cons_cons a b L ih _ =>
    obtain ⟨Q,u,v,h,sub,hu,hv,e⟩ := add_three rules init a b c (avail _ (by simp))
      (avail _ (by simp)) hc
    obtain ⟨T,M,g,i,f,len,w⟩ := ih h (fun a ha => sub (avail _ (by simp [ha]))) (sub zero) u hu
    refine ⟨T,v::M,?_,sub.trans i,?_,?_,?_⟩
    · rwa [List.length_cons,show s+5*(M.length+1) = s+5+5*M.length by omega]
    · simpa using And.intro (i hv) f
    · simp only [List.length_cons]; omega
    intro x
    have z := w x
    have q := e x
    simp only [ones,List.map_cons,List.sum_cons] at z ⊢
    omega

-- A threshold needs at most ten binary gates per address bit.
theorem threshold_circuit (rules : Gates C) (init : C s P)
    (L : List (Wire X)) (avail : ∀ a ∈ L, a ∈ P)
    (consts : ∀ b : Bool, (fun _ => b) ∈ P) (t : ℕ) :
    ∃ r Q, C (s+r) Q ∧ r ≤ 10*(L.length-1) ∧ P ⊆ Q ∧
      (fun x => decide (t ≤ ones L x)) ∈ Q := by
  induction L using WellFounded.induction (measure List.length).wf generalizing s P t with
  | h L ih =>
    by_cases size : L.length ≤ 1
    · refine ⟨0,P,init,by omega,Set.Subset.rfl,?_⟩
      cases L with
      | nil => simpa [ones] using consts (decide (t ≤ 0))
      | cons a L =>
        have e : L = [] := by simpa using size
        subst L
        by_cases z : t = 0
        · simpa [z,ones] using consts true
        by_cases one : t = 1
        · convert avail a (by simp) using 1
          funext x; cases c : a x <;> simp [c,one,ones]
        convert consts false using 1
        funext x; cases c : a x <;> simp [c,ones] <;> omega
    obtain ⟨Q,M,h,sub,a,e,w⟩ := pair_scan rules init L avail (consts false) _
      (consts (decide (t%2 = 1)))
    obtain ⟨r,T,g,cost,i,out⟩ := ih M (by change M.length < L.length; omega)
      h a (fun b => sub (consts b)) ((t+1)/2)
    refine ⟨5*M.length+r,T,by rwa [← add_assoc],by omega,sub.trans i,?_⟩
    convert out using 1
    funext x
    rw [w]
    by_cases b : t%2 = 1 <;> simp [b] <;> omega

def majority (L : List (Wire X)) (x : X) := decide (L.length/2+1 ≤ ones L x)

def explicitBit (L R : List (Wire X)) (i j k : Wire X) (x : X) :=
  if j x || k x then false else if i x then majority R x else majority L x

theorem hole_circuit (rules : Gates C) (init : C s P) (consts : ∀ b : Bool, (fun _ => b) ∈ P)
    (m : ℕ) (L R : List (Wire X)) (bound : L.length+R.length ≤ m)
    (left : ∀ a ∈ L, a ∈ P) (right : ∀ a ∈ R, a ∈ P)
    (i j k : Wire X) (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P) :
    ∃ r Q, C (s+r) Q ∧ r ≤ 10*m+5 ∧ explicitBit L R i j k ∈ Q := by
  obtain ⟨u,Q,a,hu,hQ,ma⟩ := threshold_circuit rules init L left consts (L.length/2+1)
  obtain ⟨v,T,b,hv,hT,mb⟩ := threshold_circuit rules a R (fun x h => hQ (right x h))
    (fun x => hQ (consts x)) (R.length/2+1)
  let l := fun x => !i x && majority L x
  let r := fun x => i x && majority R x
  let z := fun x => !(j x || k x)
  have h := hQ.trans hT
  have g1 := rules b i (h hi) (majority L) (hT ma) (fun u v => !u && v)
  have g2 := rules g1 i (by exact Set.mem_insert_of_mem _ (h hi)) (majority R)
    (Set.mem_insert_of_mem _ mb) (· && ·)
  have g3 := rules g2 l (by simp [l]) r (by simp [r]) (· || ·)
  have g4 := rules g3 j (by simp [h hj]) k (by simp [h hk]) (fun x y => !(x || y))
  have g5 := rules g4 z (by simp [z]) (fun x => l x || r x) (by simp) (· && ·)
  refine ⟨u+v+5,_,by convert g5 using 1; omega,by omega,?_⟩
  apply Set.mem_insert_iff.mpr
  left
  funext x
  cases a : i x <;> cases b : j x <;> cases c : k x <;> simp [explicitBit,z,l,r,a,b,c]

end RhoFloor.Track104
