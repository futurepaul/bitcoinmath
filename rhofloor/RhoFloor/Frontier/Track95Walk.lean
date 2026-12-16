module

public import RhoFloor.Frontier.Track88Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88 Finset
open scoped BigOperators

variable {X : Type}

def Walk (e : X → X → Prop) (x y : X) (l : List (X × X)) : Prop :=
  List.rec (motive := fun _ : List (X × X) => X → Prop) (fun a => a = y)
    (fun p _ tail a => a = p.1 ∧ e p.1 p.2 ∧ tail p.2) l x

theorem walk_append {e : X → X → Prop} {x y z : X} {l r : List (X × X)}
    (a : Walk e x y l) (b : Walk e y z r) : Walk e x z (l ++ r) := by
  induction l generalizing x with
  | nil => cases (show x = y from a); exact b
  | cons p l ih => exact ⟨a.1,a.2.1,ih a.2.2⟩

private theorem weaken {e e' : X → X → Prop} {x y : X} {l : List (X × X)}
    (h : Walk e x y l) (he : ∀ a b, e a b → e' a b) : Walk e' x y l := by
  induction l generalizing x with
  | nil => exact h
  | cons p l ih => exact ⟨h.1,he _ _ h.2.1,ih h.2.2⟩

def Neighbor {I : Type} (x y : I → F) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

theorem cube_walk {I : Type} [Fintype I] (e : X → X → Prop) (g : (I → F) → X)
    (hg : ∀ a b, Neighbor a b → e (g a) (g b)) (x y : I → F) :
    ∃ l, Walk e (g x) (g y) l ∧ l.length ≤ Fintype.card I := by
  classical
  suffices aux : ∀ s : Finset I, ∀ u : I → F, (∀ i, i ∉ s → u i = y i) →
      ∃ l, Walk e (g u) (g y) l ∧ l.length ≤ s.card by
    simpa using aux univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u h
    have : u = y := funext fun i => h i (by simp)
    subst u; exact ⟨[],rfl,by simp⟩
  | @insert i s hi ih =>
    intro u h
    let v := Function.update u i (y i)
    obtain ⟨l,hl,hn⟩ := ih v (by
      intro j hj
      by_cases he : j = i
      · simp [he,v]
      simp [v,he,h j (by simp [he,hj])])
    rw [card_insert_of_notMem hi]
    by_cases he : u i = y i
    · exact ⟨l,by simpa [v,← he] using hl,by omega⟩
    exact ⟨(g u,g v)::l,⟨rfl,hg _ _ ⟨i,by simpa [v] using he,
      fun j hj => by simp [v,hj]⟩,hl⟩,by simp [hn]⟩

abbrev Site (m n v : ℕ) := Cube m × F × Cube n × Cube v

def adjacent {m n v : ℕ} (x y : Site m n v) :=
  (Neighbor x.1 y.1 ∧ x.2 = y.2) ∨
  (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 = y.2.2) ∨
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Neighbor x.2.2.1 y.2.2.1 ∧ x.2.2.2 = y.2.2.2) ∨
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ Neighbor x.2.2.2 y.2.2.2)

def walkBound (M V : ℕ) := 2*Nat.clog 2 (M+1)+3+Nat.clog 2 V

theorem tagged_walk {M V n : ℕ} (id : Cube (Nat.clog 2 (M+1))) (x y : Cube n)
    (s t : Cube (Nat.clog 2 V)) (hst : s ≠ t) (h : x = y ∨ Neighbor x y) :
    ∃ l a b r, Walk adjacent (0,0,x,s) (id,1,x,s) l ∧
      a = (id,1,x,s) ∧ adjacent a b ∧ b.1 = id ∧ b.2.1 = 1 ∧
      Walk adjacent b (0,0,y,t) r ∧ l.length+1+r.length ≤ walkBound M V := by
  obtain ⟨u,hu,nu⟩ := cube_walk adjacent (fun i => (i,0,x,s))
    (fun _ _ e => .inl ⟨e,rfl⟩) 0 id
  obtain ⟨w,hw,nw⟩ := cube_walk adjacent (fun i => (i,0,y,t))
    (fun _ _ e => .inl ⟨e,rfl⟩) id 0
  obtain ⟨v,hv,nv⟩ := cube_walk (fun a b => adjacent a b ∧ b.1 = id ∧ b.2.1 = 1) (fun j => (id,1,y,j))
    (fun _ _ e => ⟨.inr (.inr (.inr ⟨rfl,rfl,rfl,e⟩)),rfl,rfl⟩) s t
  let l := u ++ [((id,0,x,s),(id,1,x,s))]
  have hl : Walk adjacent (0,0,x,s) (id,1,x,s) l :=
    walk_append hu ⟨rfl,.inr (.inl ⟨rfl,by exact zero_ne_one,rfl⟩),rfl⟩
  have hr : Walk adjacent (id,1,y,t) (0,0,y,t) (((id,1,y,t),(id,0,y,t))::w) :=
    ⟨rfl,.inr (.inl ⟨rfl,by exact one_ne_zero,rfl⟩),hw⟩
  simp only [Fintype.card_fin] at nu nw nv
  rcases h with rfl|h
  · cases v with
    | nil => exact (hst (congrArg (fun a => a.2.2.2) (show (id,(1:F),x,s) = (id,1,x,t) from hv))).elim
    | cons p ps =>
      obtain ⟨e,ha,hb⟩ := hv
      change Walk (fun a b => adjacent a b ∧ b.1 = id ∧ b.2.1 = 1) p.2 (id,1,x,t) ps at hb
      refine ⟨l,_,p.2,_,hl,rfl,?_,ha.2.1,ha.2.2,
        walk_append (weaken hb (fun _ _ hh => hh.1)) hr,?_⟩
      · rw [e]; exact ha.1
      · simp [l,walkBound]; simp only [List.length_cons] at nv; omega
  · refine ⟨l,_,(id,1,y,s),_,hl,rfl,.inr (.inr (.inl ⟨rfl,rfl,h,rfl⟩)),rfl,rfl,
      walk_append (weaken hv (fun _ _ hh => hh.1)) hr,?_⟩
    simp [walkBound,l]; omega

end RhoFloor.Track95
