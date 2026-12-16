module
public import RhoFloor.Frontier.Track114

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

theorem filtered_splice {C Aux State : Type} [Fintype C] (N b q p h K : ℕ)
    (init : Cube b → State)
    (step : State → (Fin p × Bool × Cube h → ℕ) → State)
    (other : C → Aux → State → Fin p × Bool × Cube h → ℕ) (part : C → State → Fin p × Bool × Cube h → ℕ)
    (bounded : ∀ x a s i, other x a s i + part x s i ≤ 2^N)
    (accept : State → Prop) (admissible : Cube b → C × Aux → C → Prop)
    (left : Cube b → Fin K → Set (C × Aux)) (right : Cube b → Fin K → Set C)
    (cover : ∀ g z y, admissible g z y ↔ ∃ k, z ∈ left g k ∧ y ∈ right g k)
    (complete : ∀ x, ∃ a g, admissible g (x,a) x ∧ accept (walk init step other part x x a g q))
    (sound : ∀ x y a g, admissible g (x,a) y → accept (walk init step other part x y a g q) → x = y) :
    Fintype.card C ≤ 2^b*K*(2^N+1)^(4*q*p*2^h) := by
  choose a g ok pass using complete
  choose k l r using fun x => (cover ..).mp (ok x)
  let diag (x) := walk init step other part x x (a x) (g x)
  let logEntry (x : C) (j : Fin q) (i : Fin p × Bool × Cube h) : Fin (2^N+1) × Fin (2^N+1) :=
    let s := diag x j
    (⟨other x (a x) s i + part x s i,Nat.lt_succ_of_le (bounded ..)⟩,
     ⟨part x s i,Nat.lt_succ_of_le (le_trans (Nat.le_add_left ..) (bounded x (a x) s i))⟩)
  let record (x : C) := ((g x,k x),logEntry x)
  have inj : Function.Injective record := by
    intro x y he
    obtain ⟨sameRec,logEq⟩ := Prod.mk.inj he
    obtain ⟨guess,rect⟩ := Prod.mk.inj sameRec
    let splice := walk init step other part x y (a x) (g x)
    have agree (j : ℕ) (hj : j ≤ q) : diag x j = diag y j ∧ splice j = diag x j := by
      induction j with
      | zero => exact ⟨congrArg init guess,rfl⟩
      | succ j ih =>
        obtain ⟨e,r⟩ := ih (by omega)
        have full (i : Fin p × Bool × Cube h) :
            other x (a x) (diag x j) i + part x (diag x j) i =
            other y (a y) (diag y j) i + part y (diag y j) i :=
          congrArg (fun p => p.1.val) (congrFun (congrFun logEq ⟨j,hj⟩) i)
        have same (i : Fin p × Bool × Cube h) : part x (diag x j) i = part y (diag y j) i :=
          congrArg (fun p => p.2.val) (congrFun (congrFun logEq ⟨j,hj⟩) i)
        constructor
        · exact congr (f₁ := step (diag x j)) (f₂ := step (diag y j)) (congrArg step e) (funext full)
        change step (splice j) (fun i => other x (a x) (splice j) i + part y (splice j) i) =
          step (diag x j) (fun i => other x (a x) (diag x j) i + part x (diag x j) i)
        rw [r]
        congr 1
        funext i
        rw [same,e]
    apply sound x y (a x) (g x)
    · exact (cover ..).mpr ⟨k x,l x,by rw [guess,rect]; exact r y⟩
    change accept (splice q)
    rw [(agree q le_rfl).2]
    exact pass x
  apply (Fintype.card_le_of_injective record inj).trans
  simp only [Cube,Bit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    Fintype.card_bool,← pow_two,← pow_mul]
  exact le_of_eq (by congr 2; ring)


def coverBy {X Y : Type} (R : X → Y → Prop) (K : Type) :=
  ∃ L : K → Set X, ∃ U : K → Set Y, ∀ x y, R x y ↔ ∃ k, x ∈ L k ∧ y ∈ U k

theorem interface_iff {X Y K : Type} (R : X → Y → Prop) :
    coverBy R K ↔ ∃ a : X → K → Prop, ∃ b : Y → K → Prop, ∀ x y,
      R x y ↔ ∃ k, a x k ∧ b y k := by
  constructor
  · rintro ⟨L,U,h⟩
    exact ⟨fun x k => x ∈ L k,fun y k => y ∈ U k,h⟩
  rintro ⟨a,b,h⟩
  exact ⟨fun k => {x | a x k},fun k => {y | b y k},h⟩

theorem syndrome_cover {X Y : Type} (t : ℕ) (A : X → Cube t) (B : Y → Cube t) (d : Cube t) :
    coverBy (fun x y => A x+B y = d) (Cube t) := by
  exact ⟨fun c => {x | A x = c},fun c => {y | c+B y = d},by simp⟩

theorem equality_cover {X K : Type} [Fintype X] [Fintype K] :
    coverBy (@Eq X) K ↔ Fintype.card X ≤ Fintype.card K := by
  constructor
  · rintro ⟨L,R,e⟩
    choose k a b using fun x => (e x x).mp rfl
    apply Fintype.card_le_of_injective k
    intro x y h
    exact (e x y).mpr ⟨k x,a x,by rw [h]; exact b y⟩
  intro size
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  exact ⟨fun i => {x | f x = i},fun i => {x | f x = i},by simp [eq_comm]⟩

inductive Tagged (X : Type) where
  | raw : (X → Bit) → Bit → Tagged X
  | add : Tagged X → Tagged X → Tagged X
  | mul : Tagged X → Tagged X → Tagged X

namespace Tagged
variable {X : Type}

def run : Tagged X → X → Bit → Bit
  | .raw f a,x,t => f x+a*t
  | .add p q,x,t => p.run x t+q.run x t
  | .mul p q,x,t => p.run x t*q.run x t

def ignores : Tagged X → Prop
  | .raw _ a => a = 0
  | .add p q | .mul p q => p.ignores ∧ q.ignores

theorem equal_slices (p : Tagged X) (h : p.ignores) (x : X) : p.run x 0 = p.run x 1 := by
  induction p with
  | raw f a => simp [run,show a = 0 from h]
  | add _ _ l r => simp only [run,l h.1,r h.2]
  | mul _ _ l r => simp only [run,l h.1,r h.2]

def allowed (x y : X → Bit) :=
  ∃ p : Tagged X, p.ignores ∧ (∀ i, p.run i 0 = x i) ∧ ∀ i, p.run i 1 = y i

theorem tag_filter (x y : X → Bit) : allowed x y ↔ x = y := by
  constructor
  · rintro ⟨p,h,l,r⟩
    exact funext fun i => (l i).symm.trans ((equal_slices p h i).trans (r i))
  rintro rfl
  exact ⟨.raw x 0,rfl,by simp [run],by simp [run]⟩

theorem splice_evasion :
    allowed (fun _ : Unit => 0) (fun _ => 0) ∧ allowed (fun _ : Unit => 1) (fun _ => 1) ∧
    ¬ allowed (fun _ : Unit => 0) (fun _ => 1) ∧
    ¬ (Tagged.raw (fun _ : Unit => 0) 1).ignores := by
  simp [tag_filter,ignores,funext_iff]

end Tagged

end
end RhoFloor.Track115
