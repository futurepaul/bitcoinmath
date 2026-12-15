module

public import RhoFloor.Frontier.Track67Program

/-!
# Typed NOT, CNOT and Toffoli traces with exact common span

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

variable {X Y I : Type} {n t u : ℕ}
abbrev Reg (I X : Type) := I → Word X

/-- A physical gate with target i, toggle signal a and exact Toffoli debit. -/
inductive Gate (x : Reg I X) (i : I) : Word X → ℕ → Type
  | neg : Gate x i 1 0
  | cx (j : I) : j ≠ i → Gate x i (x j) 0
  | ccx (j l : I) : j ≠ i → l ≠ i → j ≠ l → Gate x i (x j * x l) 1

/-- A circuit is a tree of sequential compositions. X indexes simultaneous
evaluations, so one gate acts identically on every test input. The last
index is the span of 1 and all wires ever visited, including both endpoints. -/
inductive Path : Reg I X → Reg I X → ℕ → Space X → Type
  | skip (x) : Path x x 0 (aff x)
  | step {x y i a t} : Gate x i a t → (∀ j, j ≠ i → y j = x j) →
      y i = x i + a → Path x y t (aff x ⊔ aff y)
  | seq {x y z t u S T} : Path x y t S → Path y z u T → Path x z (t+u) (S ⊔ T)

variable {x y z : Reg I X} {S T P : Space X} {i : I} {a : Word X}

def Reach (x y : Reg I X) (t : ℕ) : Prop := ∃ j ≤ t, ∃ W, Nonempty (Path x y j W)

theorem Path.reach (p : Path x y t S) : Reach x y t := ⟨_,le_rfl,_,⟨p⟩⟩
theorem Reach.refl (x : Reg I X) : Reach x x 0 := (Path.skip x).reach
theorem Reach.mono (h : Reach x y t) (he : t ≤ u) : Reach x y u := by
  obtain ⟨j,hj,w,h⟩ := h; exact ⟨j,hj.trans he,w,h⟩
theorem Reach.seq (h : Reach x y t) (g : Reach y z u) : Reach x z (t+u) := by
  obtain ⟨j,hj,w,⟨p⟩⟩ := h
  obtain ⟨l,hl,v,⟨q⟩⟩ := g
  exact ⟨_,Nat.add_le_add hj hl,_,⟨p.seq q⟩⟩
theorem Reach.thenFree (h : Reach x y t) (g : Reach y z 0) : Reach x z t := h.seq g
theorem Reach.freeThen (h : Reach x y 0) (g : Reach y z u) : Reach x z u := by
  simpa using h.seq g

def Gate.back (g : Gate x i a t) (h : ∀ j, j ≠ i → y j = x j) : Gate y i a t := by
  cases g with
  | neg => exact .neg
  | cx j hj => rw [← h j hj]; exact .cx j hj
  | ccx j l hj hl hn => rw [← h j hj,← h l hl]; exact .ccx j l hj hl hn

def Path.reverse (p : Path x y t S) : Path y x t S := by
  induction p with
  | skip => exact .skip _
  | step g h he =>
    rw [sup_comm]
    exact .step (g.back h) (fun j hj => (h j hj).symm) (by rw [he,add_assoc,double,add_zero])
  | seq _ _ ih jh => rw [sup_comm,Nat.add_comm]; exact jh.seq ih

theorem Reach.rev (h : Reach x y t) : Reach y x t := by
  obtain ⟨j,hj,w,⟨p⟩⟩ := h; exact ⟨_,hj,_,⟨p.reverse⟩⟩

theorem Path.left (p : Path x y t S) : aff x ≤ S := by
  induction p with
  | skip => exact le_rfl
  | step => exact le_sup_left
  | seq _ _ ih _ => exact ih.trans le_sup_left

theorem Path.right (p : Path x y t S) : aff y ≤ S := p.reverse.left

def restrictReg (e : Y → X) (x : Reg I X) : Reg I Y := fun i => x i ∘ e

theorem Path.restrict (p : Path x y t S) (e : Y → X) :
    ∃ W, Nonempty (Path (restrictReg e x) (restrictReg e y) t W) := by
  induction p with
  | skip => exact ⟨_,⟨.skip _⟩⟩
  | @step x y i a t g h he =>
    have hg : Nonempty (Gate (restrictReg e x) i (a ∘ e) t) := by
      cases g with
      | neg => exact ⟨.neg⟩
      | cx j hn => exact ⟨.cx j hn⟩
      | ccx j l hj hl hn => exact ⟨.ccx j l hj hl hn⟩
    obtain ⟨g'⟩ := hg
    exact ⟨_,⟨.step g' (fun j hj => by rw [restrictReg,h j hj]; rfl)
      (by rw [restrictReg,he]; rfl)⟩⟩
  | seq _ _ ih jh =>
    obtain ⟨_,⟨p⟩⟩ := ih; obtain ⟨_,⟨q⟩⟩ := jh
    exact ⟨_,⟨p.seq q⟩⟩

/-- The toggle belongs to the span even in reverse, by reading the target twice. -/
theorem span_step (h : ∀ j, j ≠ i → y j = x j) (he : y i = x i + a)
    (hx : aff x ≤ P) : P ⊔ (aff x ⊔ aff y) = plus P a := by
  have hy : aff y ≤ plus P a := by
    apply aff_le ((aff_one x).trans (hx.trans le_sup_left))
    intro j
    by_cases hj : j = i
    · subst j; rw [he]; exact add_mem (mem_sup_left (hx (aff_mem x _))) (new_mem P a)
    rw [h j hj]; exact mem_sup_left (hx (aff_mem x _))
  refine le_antisymm (sup_le le_sup_left (sup_le (hx.trans le_sup_left) hy))
    (plus_le le_sup_left ?_)
  have hh : a = x i + y i := by rw [he,← add_assoc,double,zero_add]
  rw [hh]
  exact mem_sup_right (add_mem (mem_sup_left (aff_mem x _)) (mem_sup_right (aff_mem y _)))

theorem Program.append {j : ℕ} (hp : Program S j P) (p : Path x y t T) (hx : aff x ≤ P) :
    ∃ l ≤ j+t, Program S l (P ⊔ T) := by
  induction p generalizing j P with
  | skip => rw [sup_eq_left.mpr hx]; exact ⟨_,le_rfl,hp⟩
  | step g h he =>
    rw [span_step h he hx]
    have unchanged (a) (ha : a ∈ P) : plus P a = P :=
      le_antisymm (plus_le le_rfl ha) le_sup_left
    cases g with
    | neg => rw [unchanged _ (one_le.mp ((aff_one _).trans hx))]; exact ⟨_,le_rfl,hp⟩
    | cx j _ => rw [unchanged _ (hx (aff_mem _ j))]; exact ⟨_,le_rfl,hp⟩
    | ccx j l _ _ _ => exact ⟨_,le_rfl,.gate hp (hx (aff_mem _ j)) (hx (aff_mem _ l))⟩
  | seq p _ ih jh =>
    obtain ⟨l,hl,pl⟩ := ih hp hx
    obtain ⟨b,hb,pb⟩ := jh pl (p.right.trans le_sup_right)
    rw [← sup_assoc]
    exact ⟨_,by omega,pb⟩

theorem Path.program (p : Path x y t S) : ∃ j ≤ t, Program (aff x) j S := by
  simpa [sup_eq_right.mpr p.left] using Program.append .start p (le_refl (aff x))

theorem Program.cost [Fintype X] (h : Program S t P) : dim P ≤ dim S + t := by
  induction h with
  | start => exact le_rfl
  | gate _ _ _ ih => exact (dim_plus ..).trans (by omega)

theorem Path.bound [Fintype X] (p : Path x y t S) : dim S ≤ dim (aff x) + t := by
  obtain ⟨j,hj,h⟩ := p.program
  exact h.cost.trans (by omega)

abbrev Wires (n s : ℕ) := Fin n ⊕ Fin s
def clean {s : ℕ} (F : Cube n → Cube n) : Reg (Wires n s) (Cube n) :=
  Sum.elim (coords F) (fun _ => 0)

theorem clean_span {s : ℕ} (F : Cube n → Cube n) :
    aff (clean (s := s) F) = aff (coords F) := by
  apply le_antisymm (aff_le (aff_one _) _) (aff_le (aff_one _) _)
  · rintro (i|i)
    · exact aff_mem _ i
    · exact zero_mem _
  · exact fun i => aff_mem (clean F) (.inl i)

structure CleanToffoliCircuit (n : ℕ) where
  scratch : ℕ
  toffolis : ℕ
  result : Reg (Wires n scratch) (Cube n)
  W : Space (Cube n)
  trace : Path (clean id) result toffolis W

def CleanToffoliCircuit.computes (C : CleanToffoliCircuit n) (F : Cube n → Cube n) :=
  C.result = clean F

/-- Any mixture of borrowed and zero-initialized wires. Each scratch
wire is specified by its initial value function, with a common clean
setting. The endpoint requires that very same function on every wire. -/
theorem borrowed_mixed {s : ℕ} {F : Cube n → Cube n} {R : Space (Cube n × Y)}
    (a : Fin s → Y → B) (y₀ : Y) (h : ∀ j, a j y₀ = 0)
    (p : Path (I := Wires n s)
      (Sum.elim (fun i x => x.1 i) (fun j x => a j x.2))
      (Sum.elim (fun i x => F x.1 i) (fun j x => a j x.2)) t R) :
    ∃ C : CleanToffoliCircuit n, C.computes F ∧ C.toffolis = t ∧ C.scratch = s := by
  obtain ⟨S,⟨q⟩⟩ := p.restrict (fun x => (x,y₀))
  have he (G : Cube n → Cube n) :
      restrictReg (fun x => (x,y₀)) (I := Wires n s)
        (Sum.elim (fun i x => G x.1 i) (fun j x => a j x.2)) = clean G := by
    funext i x
    cases i with
    | inl => rfl
    | inr j => exact h j
  rw [he F] at q
  have hi := he id
  simp only [id_eq] at hi
  rw [hi] at q
  exact ⟨⟨s,t,_,S,q⟩,rfl,rfl,rfl⟩

theorem borrowed_zero {s : ℕ} {F : Cube n → Cube n} {R : Space (Cube n × Cube s)}
    (p : Path (I := Wires n s)
      (Sum.elim (fun i x => x.1 i) (fun j x => x.2 j))
      (Sum.elim (fun i x => F x.1 i) (fun j x => x.2 j)) t R) :
    ∃ C : CleanToffoliCircuit n, C.computes F ∧ C.toffolis = t := by
  obtain ⟨C,hc,ht,_⟩ := borrowed_mixed (fun j (y : Cube s) => y j) 0 (fun _ => rfl) p
  exact ⟨C,hc,ht⟩

end RhoFloor.Track67
