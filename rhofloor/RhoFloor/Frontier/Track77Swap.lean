module

public import Mathlib.Tactic.Linarith

@[expose] public section
namespace RhoFloor.Track77

inductive Shear where
  | upper (c : ℤ)
  | lower (c : ℤ)

def Shear.act : Shear → ℤ × ℤ → ℤ × ℤ
  | .upper c, (x,y) => (x+c*y,y)
  | .lower c, (x,y) => (x,y+c*x)

def shearRun (l : List Shear) (p : ℤ × ℤ) := l.foldl (fun q g => g.act q) p

theorem two_shear_diagonal (g h : Shear) :
    (h.act (g.act (1,0))).1 = 1 ∨ (h.act (g.act (0,1))).2 = 1 := by
  cases g <;> cases h <;> simp [Shear.act]

theorem signed_swap_minimum (l : List Shear)
    (h : ∀ x y, shearRun l (x,y) = (-y,x)) : 3 ≤ l.length := by
  have ha := congrArg Prod.fst (h 1 0)
  have hb := congrArg Prod.snd (h 0 1)
  match l with
  | [] => simp [shearRun] at ha
  | [g] => cases g <;> simp [shearRun,Shear.act] at ha
  | [g,f] =>
    have hd := two_shear_diagonal g f
    change (f.act (g.act (1,0))).1 = -0 at ha
    change (f.act (g.act (0,1))).2 = 0 at hb
    simp [ha,hb] at hd
  | _ :: _ :: _ :: _ => simp

theorem three_shears (x y : ℤ) :
    shearRun [.lower 1,.upper (-1),.lower 1] (x,y) = (-y,x) := by
  simp [shearRun,Shear.act]

variable {V : Type}

/-- A layer of shears, even allowing a fixed control to feed several targets.
The control is itself unchanged in that layer. -/
structure Layer (V : Type) where
  run : (V → ℤ) → V → ℤ
  row : ∀ i, (∀ x, run x i = x i) ∨
    ∃ j c, j ≠ i ∧ (∀ x, run x j = x j) ∧ ∀ x, run x i = x i + c * x j

def idle (V : Type) : Layer V := ⟨id,fun _ => .inl fun _ => rfl⟩

def layersRun (l : List (Layer V)) (x : V → ℤ) := l.foldl (fun y g => g.run y) x

section
variable [DecidableEq V]
private def impulse (i v : V) : ℤ := if i = v then 1 else 0

private theorem layer_diag (a : Layer V) (i : V) : a.run (impulse i) i = 1 := by
  rcases a.row i with h|⟨j,c,hj,_,h⟩
  · simp [h,impulse]
  rw [h]
  simp [impulse,hj.symm]

private theorem fixed_of_influence (a : Layer V) (i j : V) (hne : j ≠ i)
    (h : a.run (impulse i) j ≠ 0) :
    (∀ x, a.run x i = x i) ∧ ∃ c, ∀ x, a.run x j = x j + c * x i := by
  rcases a.row j with he|⟨p,c,_,hp,he⟩
  · simp [he,impulse,hne.symm] at h
  by_cases e : i = p
  · subst p
    exact ⟨hp,c,he⟩
  simp [he,impulse,hne.symm,e] at h

private theorem diagonal_loss (a b : Layer V) (i : V)
    (hi : b.run (a.run (impulse i)) i = 0) :
    (∀ x, a.run x i = x i) ∧ ∃ j c d, j ≠ i ∧
      (∀ x, a.run x j = x j + c * x i) ∧
      (∀ x, b.run x i = x i + d * x j) ∧ a.run (impulse i) j ≠ 0 := by
  rcases b.row i with he|⟨j,d,hj,_,he⟩
  · simp [he,layer_diag] at hi
  rw [he,layer_diag] at hi
  have hn : a.run (impulse i) j ≠ 0 := by
    intro h
    simp [h] at hi
  obtain ⟨hf,c,hc⟩ := fixed_of_influence a i j hj hn
  exact ⟨hf,j,c,d,hj,hc,he,hn⟩

theorem two_layers_impossible (a b : Layer V) {i j : V} (hne : i ≠ j)
    (h : ∀ x, b.run (a.run x) i = -x j ∧ b.run (a.run x) j = x i) : False := by
  obtain ⟨fi,p,c,d,_,hp,hb,hn⟩ := diagonal_loss a b i (by
    simpa [impulse,hne] using (h (impulse i)).1)
  have fj := (diagonal_loss a b j (by
    simpa [impulse,hne.symm] using (h (impulse j)).2)).1
  have hj : j ≠ p := by
    rintro rfl
    simp [fj,impulse,hne] at hn
  have ht := (h (impulse j)).1
  rw [hb,fi,hp] at ht
  simp [impulse,hj,hne.symm] at ht
end

/-- Extra registers do not allow a two-layer signed swap. -/
theorem signed_swap_depth (l : List (Layer V)) {i j : V} (hne : i ≠ j)
    (h : ∀ x, layersRun l x i = -x j ∧ layersRun l x j = x i) : 3 ≤ l.length := by
  classical
  match l with
  | [] => exact (two_layers_impossible (idle V) (idle V) hne h).elim
  | [a] => exact (two_layers_impossible a (idle V) hne h).elim
  | [a,b] => exact (two_layers_impossible a b hne h).elim
  | _ :: _ :: _ :: _ => simp

end RhoFloor.Track77
