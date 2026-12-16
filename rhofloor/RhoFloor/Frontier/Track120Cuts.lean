module
public import RhoFloor.Frontier.Track120Tables

@[expose] public section
namespace RhoFloor.Track120
open Track117

def incompatible (s : Bool) (m a b : ℕ) :=
  (target5 s).testBit a && (target5 s).testBit b &&
    (! (allowed5 s).testBit (cross m a b) || ! (allowed5 s).testBit (cross m b a))

def fiveWitness (s : Bool) (m : ℕ) : ℕ × ℕ × ℕ :=
  if s then
    (3, if m = 1 ∨ m = 6 ∨ m = 9 ∨ m = 17 then 6 else
        if m = 8 ∨ m = 24 then 9 else if m = 16 then 17 else 5,
     if m = 3 ∨ m = 12 then 12 else if m = 5 ∨ m = 10 then 10 else
        if m = 6 then 9 else m)
  else
    (1, if m = 3 ∨ m = 4 ∨ m = 12 ∨ m = 20 then 7 else if m = 8 ∨ m = 24 then 11
       else if m = 16 then 16 else 2,
     if m = 17 then 21 else if m = 18 then 22 else if m = 20 ∨ m = 24 then 16 else 12)

theorem cuts5 : ∀ s, (∀ m ∈ singleCuts, let w := fiveWitness s m
      incompatible s m w.1 w.2.1) ∧
    (∀ m ∈ pairCuts, let (a,b,c) := fiveWitness s m
      incompatible s m a b && incompatible s m a c && incompatible s m b c) := by decide +kernel

def Cover (s : Bool) (m : ℕ) (I : Type) : Prop :=
  ∃ R : I → ℕ → Prop, (∀ a, (target5 s).testBit a → ∃ i, R i a) ∧
    ∀ i a b, R i a → R i b → (allowed5 s).testBit (cross m a b)

theorem cover_conflict {s : Bool} {m a b : ℕ} (bad : incompatible s m a b)
    {R : ℕ → Prop} (ok : ∀ x y, R x → R y → (allowed5 s).testBit (cross m x y))
    (x : R a) (y : R b) : False := by
  simp [incompatible,ok a b x y,ok b a y x] at bad

theorem no_product5 (s : Bool) {m : ℕ} (hm : m ∈ singleCuts ∨ m ∈ pairCuts) :
    ¬Cover s m Unit := by
  rintro ⟨R,yes,ok⟩
  have h : incompatible s m (fiveWitness s m).1 (fiveWitness s m).2.1 := by
    rcases hm with h|h
    · exact (cuts5 s).1 m h
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ((cuts5 s).2 m h)).1).1
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  obtain ⟨i,x⟩ := yes _ a
  obtain ⟨j,y⟩ := yes _ b
  exact cover_conflict h (ok i) x y

theorem no_bridge5 (s : Bool) {m : ℕ} (hm : m ∈ pairCuts) : ¬Cover s m Bool := by
  rintro ⟨R,yes,ok⟩
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp ((cuts5 s).2 m hm)
  obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1
  obtain ⟨_,c⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp f).1
  obtain ⟨i,x⟩ := yes _ a
  obtain ⟨j,y⟩ := yes _ b
  obtain ⟨k,z⟩ := yes _ c
  cases i <;> cases j <;> cases k <;>
    first | exact cover_conflict e (ok _) x y | exact cover_conflict f (ok _) x z
          | exact cover_conflict g (ok _) y z

-- Both crosses must be specified, including the cross that is not a zero.
def fullPair (m a b : ℕ) :=
  let l := cross m a b
  let r := cross m b a
  g a = 1 ∧ g b = 1 ∧ l ≠ 11 ∧ r ≠ 11 ∧ (g l = 0 ∨ g r = 0)

def gWitness (m : ℕ) :=
  if m = 5 ∨ m = 10 then (2,13) else (4,15)

theorem cuts4 :
    (∀ m ∈ [1,2,4,8], fullPair m 1 (if m = 1 then 2 else m)) ∧
    (∀ m ∈ [3,5,6,9,10,12], fullPair m 1 (gWitness m).1 ∧ fullPair m 1 (gWitness m).2 ∧
      fullPair m (gWitness m).1 (gWitness m).2) := by
  unfold fullPair
  decide +kernel

def Fool {X I : Type} (f : X → ℕ) (spec : X → Prop) (splice : X → X → X)
    (w : I → X) :=
  (∀ i, spec (w i) ∧ f (w i) = 1) ∧
  (∀ i j, spec (splice (w i) (w j))) ∧
  ∀ i j, i ≠ j → f (splice (w i) (w j)) = 0 ∨ f (splice (w j) (w i)) = 0

theorem fool_product {X Y I J : Type} {f : X → ℕ} {g : Y → ℕ}
    {s : X → Prop} {t : Y → Prop} {l : X → X → X} {r : Y → Y → Y}
    {a : I → X} {b : J → Y} (h : Fool f s l a) (k : Fool g t r b) :
    Fool (fun x : X × Y => f x.1*g x.2) (fun x => s x.1 ∧ t x.2)
      (fun x y => (l x.1 y.1,r x.2 y.2)) (fun i : I × J => (a i.1,b i.2)) := by
  refine ⟨fun i => ⟨⟨(h.1 _).1,(k.1 _).1⟩,by simp [(h.1 _).2,(k.1 _).2]⟩,
    fun i j => ⟨h.2.1 _ _,k.2.1 _ _⟩,fun i j e => ?_⟩
  by_cases d : i.1 = j.1
  · rcases k.2.2 i.2 j.2 (fun v => e (Prod.ext d v)) with v|v
    · exact .inl (mul_eq_zero_of_right _ v)
    · exact .inr (mul_eq_zero_of_right _ v)
  rcases h.2.2 i.1 j.1 d with v|v
  · exact .inl (mul_eq_zero_of_left v _)
  exact .inr (mul_eq_zero_of_left v _)

theorem fool_count {X I J : Type} [Fintype I] [Fintype J] {f : X → ℕ}
    {s : X → Prop} {l : X → X → X} {a : I → X} (h : Fool f s l a) (R : J → X → Prop)
    (cover : ∀ x, s x → f x = 1 → ∃ j, R j x)
    (rect : ∀ j x y, R j x → R j y → s (l x y) → f (l x y) ≠ 0) :
    Fintype.card I ≤ Fintype.card J := by
  choose c hc using fun i => cover _ (h.1 i).1 (h.1 i).2
  apply Fintype.card_le_of_injective c
  intro i j e
  by_contra ne
  have z : R (c i) (a j) := e.symm ▸ hc j
  rcases h.2.2 i j ne with t|t
  · exact rect _ _ _ (hc i) z (h.2.1 ..) t
  exact rect _ _ _ z (hc i) (h.2.1 ..) t

end RhoFloor.Track120
