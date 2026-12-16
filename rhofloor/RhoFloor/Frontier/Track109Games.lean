module
public import RhoFloor.Frontier.Track109Counting

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset
open scoped Classical

variable {X U V W Z D : Type}

def sigmaThree (R : U → V → W → Prop) := ∃ u, ∀ v, ∃ w, R u v w

def designated (R : U → V → W → Prop) (A : D → U → V → Z → Prop) (d : D) :=
  ∀ u v, (∃ z, A d u v z) ↔ ¬∃ w, R u v w

def firstQuery (R : U → V → W → Prop) (A : D → U → V → Z → Prop) (d : D) :=
  ∃ u v z w, A d u v z ∧ R u v w

def secondQuery (A : D → U → V → Z → Prop) (u : U) (d : D) :=
  ∃ v z, A d u v z

def winner (R : U → V → W → Prop) (A : D → U → V → Z → Prop) (u : U) (d : D) :=
  firstQuery R A d ∨ ¬secondQuery A u d

def Game (p : Prop) (test : U → D → Prop) :=
  (p → ∃ u, ∀ d, test u d) ∧ (¬p → ∃ d, ∀ u, ¬test u d)

theorem competing_provers (R : U → V → W → Prop) (A : D → U → V → Z → Prop)
    (correct : ∃ d, designated R A d) : Game (sigmaThree R) (winner R A) := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u,fun d => or_iff_not_imp_left.mpr ?_⟩
    rintro no ⟨v,z,hz⟩
    obtain ⟨w,hw⟩ := h v
    exact no ⟨u,v,z,w,hz,hw⟩
  · intro no
    obtain ⟨d,ok⟩ := correct
    refine ⟨d,fun u => ?_⟩
    rintro (⟨x,v,z,w,hz,hw⟩|neg)
    · exact (ok x v).mp ⟨z,hz⟩ ⟨w,hw⟩
    apply no
    refine ⟨u,fun v => by_contradiction fun m => ?_⟩
    obtain ⟨z,hz⟩ := (ok u v).mpr m
    exact neg ⟨v,z,hz⟩

theorem game_flip {p : Prop} {test : U → D → Prop} (h : Game p test) :
    Game (¬p) (fun d u => ¬test u d) :=
  ⟨h.2,fun hn => by
    obtain ⟨u,w⟩ := h.1 (not_not.mp hn)
    exact ⟨u,fun d => not_not.mpr (w d)⟩⟩

theorem game_quantifiers {p : Prop} {test : U → D → Prop} (h : Game p test) :
    (p ↔ ∃ u, ∀ d, test u d) ∧ (¬p ↔ ∃ d, ∀ u, ¬test u d) := by
  refine ⟨⟨h.1,?_⟩,⟨h.2,?_⟩⟩
  · rintro ⟨u,a⟩
    by_contra no
    obtain ⟨d,b⟩ := h.2 no
    exact b u (a d)
  · rintro ⟨d,b⟩ yes
    obtain ⟨u,a⟩ := h.1 yes
    exact b u (a d)

def finiteR (x u v w : Bool) := (u = v ∨ x = true) ∧ w = v
def finiteA (x d u v z : Bool) := z = false ∧ (d = true ∨ (u ≠ v ∧ x = false))

theorem finite_competition :
    (∀ x, designated (finiteR x) (finiteA x) false ∧
      Game (x = true) (winner (finiteR x) (finiteA x))) ∧
    firstQuery (finiteR true) (finiteA true) true ∧
    secondQuery (finiteA true) false true ∧
    ¬firstQuery (finiteR false) (finiteA false) false ∧
    (∀ u, secondQuery (finiteA false) u false) := by
  have e (x) : designated (finiteR x) (finiteA x) false := by
    unfold designated finiteR finiteA; cases x <;> decide
  refine ⟨fun x => ⟨e x,?_⟩,?_,?_,?_,?_⟩
  · rw [show x = true ↔ sigmaThree (finiteR x) by unfold sigmaThree finiteR; cases x <;> decide]
    exact competing_provers _ _ ⟨false,e x⟩
  all_goals simp only [firstQuery,secondQuery,finiteR,finiteA] ; decide

abbrev ClassOf (X : Type) := (X → Prop) → Prop
def complement (L : X → Prop) : X → Prop := fun x => ¬L x
def bothSides (N : ClassOf X) : ClassOf X := fun L => N L ∧ N (complement L)

theorem oracle_classes (N NP P : ClassOf X) (mark left right label : X → Prop)
    (inc : ∀ L, N L → NP L) (easy : ∀ L, P L → bothSides N L)
    (unit : N (fun _ => True)) (up : N mark)
    (negative : ¬NP (complement mark)) (a : N left) (b : N right)
    (pair : ¬N (fun x => left x ∨ right x))
    (hidden : bothSides N label) (hard : ¬P label) :
    N ≠ (fun L => N (complement L)) ∧
    ¬(∀ A B, N A → N B → N (fun x => A x ∨ B x)) ∧
    ¬(∀ A B, N A → N B → N (fun x => ((A x ∧ ¬B x) ∨ (¬A x ∧ B x)))) ∧
    (∀ L, P L → bothSides N L) ∧ (∃ L, bothSides N L ∧ ¬P L) := by
  have neg : ¬N (complement mark) := fun u => negative (inc _ u)
  refine ⟨fun eq => neg (congrFun eq mark ▸ up), fun h => pair (h _ _ a b),?_,easy,
    ⟨label,hidden,hard⟩⟩
  intro xorClosed
  have x := xorClosed _ _ up unit
  apply neg
  change N (fun x => ¬mark x)
  simpa using x

theorem one_sided_sat (N FewP NP : ClassOf X) (SAT : X → Prop)
    (sat : N SAT) (near : ∀ L, N L → FewP L) (witness : ∀ L, FewP L → NP L)
    (complete : ∀ L, NP L → ∃ f : X → X, L = SAT ∘ f ∧ (N SAT → N (SAT ∘ f))) :
    N = NP ∧ N = FewP := by
  have all (L) (h : NP L) : N L := by
    obtain ⟨_,rfl,a⟩ := complete L h
    exact a sat
  exact ⟨funext fun L => propext ⟨fun h => witness L (near L h),all L⟩,
    funext fun L => propext ⟨near L,fun h => all L (witness L h)⟩⟩

-- One step of the uniform hierarchy above the third level. The existential
-- prefix is merged with the first existential block of the symmetric game.
def alternates (base : ClassOf X) (merge : ClassOf X → ClassOf X) : ℕ → ClassOf X :=
  Nat.rec (motive := fun _ => ClassOf X) base fun _ r => merge (fun L => r (complement L))

theorem uniform_hierarchy (sigma game : ClassOf X) (merge : ClassOf X → ClassOf X)
    (simulate : ∀ L, sigma L → game L) (inside : ∀ L, game L → sigma L)
    (flip : ∀ L, game (complement L) → game L)
    (monotone : ∀ A B, (∀ L, A L → B L) → ∀ L, merge A L → merge B L)
    (absorb : ∀ L, merge sigma L → sigma L)
    (n) (L) (h : alternates sigma merge n L) : game L := by
  induction n generalizing L with
  | zero => exact simulate _ h
  | succ n ih =>
    exact simulate _ (absorb _ (monotone (fun A => alternates sigma merge n (complement A))
      _ (fun A t => inside _ (flip _ (ih _ t))) _ h))

theorem transcript_product {I : Type} [Fintype I] (a : I → Bool) (q : I → Bool → ℝ)
    (yes : ∀ i, q i (a i) = 1) (no : ∀ i b, b ≠ a i → q i b = 0) :
    (∑ g : I → Bool, ∏ i, q i (g i)) = 1 := by
  rw [sum_eq_single a]
  · simp [yes]
  · intro g _ ne
    obtain ⟨i,diff⟩ := Function.ne_iff.mp ne
    exact prod_eq_zero (mem_univ i) (no _ _ diff)
  · simp

end RhoFloor.Track109
