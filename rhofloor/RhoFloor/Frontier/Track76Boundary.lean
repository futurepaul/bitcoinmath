module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace RhoFloor.Track76

abbrev Arc := ℕ × ℕ

def crosses (m : ℕ) (e : Arc) : Bool := m.testBit e.1 != m.testBit e.2
def leaves (m : ℕ) (e : Arc) : Bool := m.testBit e.1 && !m.testBit e.2
def crossCount (es : List Arc) (m : ℕ) := es.countP (crosses m)

namespace Obstruction

def dag : List Arc := [(0,1),(0,3),(1,2),(1,4),(2,3),(3,4)]
def demands : List Arc := [(1,3),(0,2),(2,4),(0,4)]

theorem all_directed :
    dag.all (fun e => decide (e.1 < e.2)) = true ∧
    ∀ m : Fin 32, demands.countP (leaves m) ≤ dag.countP (leaves m) := by
  decide +kernel

/-- Edge sequences 2→3, 0→1→2, 1→4, 0→3→4 in output order. -/
theorem twisted :
    let wires : List Arc := [(2,3),(0,1),(1,2),(1,4),(0,3),(3,4)]
    wires.Nodup ∧ wires.length = dag.length ∧ wires.all dag.contains = true := by decide

theorem determinant (F : Type) [Field F] :
    ((Equiv.swap (0 : Fin 4) 2).permMatrix F).det = -1 := by
  rw [Matrix.det_permutation,Equiv.Perm.sign_swap (by decide)]
  simp

/-- The only path from 1 to 3 goes through 1→2. Vertex 2 has one
incoming wire. These are the three required transfer entries. -/
theorem no_identity {F : Type} [Field F] (a b f c d g : F)
    (t00 : a * f * b = 1) (t11 : c * g * d = 1) : c * b ≠ 0 := by
  intro hn
  rcases mul_eq_zero.mp hn with h | h
  · simp [h] at t11
  simp [h] at t00
/-- A scalar gate with two incoming symbols. -/
structure Gate (F : Type) where
  a : F
  b : F

variable {F : Type} [Field F]

def Gate.run (g : Gate F) (x y : F) := g.a*x + g.b*y

/-- Wire coefficients and all four output gates. At vertex 2 the
decoder can use its own local source as side information. -/
structure Wiring (F : Type) where
  e01 : Gate F
  e03 : Gate F
  e12 : Gate F
  e14 : Gate F
  e23 : Gate F
  e34 : Gate F
  y0 : Gate F
  y1 : Gate F
  y2 : Gate F
  y3 : Gate F

def Wiring.run (W : Wiring F) (x₀ x₁ x₂ x₃ : F) : F × F × F × F :=
  let a := W.e01.run x₁ x₃
  let b := W.e03.run x₁ x₃
  let c := W.e12.run x₀ a
  let d := W.e14.run x₀ a
  let e := W.e23.run x₂ c
  let f := W.e34.run b e
  (W.y0.run b e, W.y1.run c x₂, W.y2.run d f, W.y3.run d f)

def exchange (F : Type) [Field F] : Wiring F :=
  let l : Gate F := ⟨1,0⟩
  let r : Gate F := ⟨0,1⟩
  ⟨l,r,r,l,l,l,r,l,l,r⟩

theorem twisted_transfer (a b c d : F) : (exchange F).run a b c d = (c,b,a,d) := by
  simp [exchange,Wiring.run,Gate.run]

theorem obstruction (W : Wiring F) :
    ¬ ∀ a b c d, W.run a b c d = (a,b,c,d) := by
  intro h
  have h0 := h 1 0 0 0
  have h1 := h 0 1 0 0
  simp [Wiring.run,Gate.run] at h0 h1
  exact no_identity W.y0.b W.e12.a W.e23.b W.y1.a W.e01.a W.e12.b
    (by rw [mul_assoc]; exact h0.1) (by rw [mul_assoc]; exact h1.2.1) (mul_eq_zero.mpr h0.2.1)


end Obstruction

namespace Butterfly

/-- A={0,1,2}, B={3,4,5}. Source-sink pairs (0,1) and (3,4). -/
def rounds : List (List Arc) :=
  [[(3,0),(3,1),(0,5)],[(0,4),(5,2)],[(4,1),(2,4)]]

theorem geometry :
    rounds.flatten.length = 7 ∧ rounds.flatten.Nodup ∧
    rounds.flatten.all (fun e => decide ((e.1 < 3) ≠ (e.2 < 3))) = true ∧
    [(3,0),(0,4),(4,1),(3,1)].all (fun e => rounds.flatten.contains e) = true ∧
    (0,1) ∉ rounds.flatten ∧ (3,4) ∉ rounds.flatten := by decide

def bridge (x y : ZMod 2) := x + y

theorem phase_collision :
    (∀ x y : ZMod 2, (bridge x y + y, bridge x y + x) = (x,y)) ∧
    bridge 1 0 = 1 ∧ bridge 0 1 = 1 ∧
    (rounds[1]!).count (0,4) = 1 := by decide

def table (m : ℕ) (x y : Bool) := m.testBit (2*x.toNat + y.toNat)
def mux (a x y : Bool) := if a then x else y

/-- No one-bit summary of (x,y) works for both selector values. -/
theorem mux_zero :
    ∀ m : Fin 16, ∃ x y u v a : Bool, table m x y = table m u v ∧ mux a x y ≠ mux a u v := by
  decide +kernel

def linear (p q r a x y : Bool) := (p && a) ^^ ((q && x) ^^ (r && y))

theorem linear_eight :
    ∀ p q r : Bool, ∃ m : Fin 16, ∀ a x y : Bool,
      linear p q r a x y = ((p && a) ^^ table m x y) := by decide +kernel

end Butterfly
end RhoFloor.Track76
