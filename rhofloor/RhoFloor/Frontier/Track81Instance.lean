module

public import RhoFloor.Frontier.Track81Cycles

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

/-- The pure rational 60-gate sample from 11B, seed 20261108. -/
def gates : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) := [
  (5, 3, 1, 2),
  (6, 4, 0, 7),
  (6, 0, 3, 7),
  (0, 2, 6, 3),
  (7, 0, 2, 5),
  (6, 0, 3, 4),
  (5, 1, 3, 7),
  (7, 5, 1, 0),
  (6, 5, 3, 0),
  (7, 3, 5, 6),
  (1, 6, 4, 3),
  (1, 6, 0, 2),
  (0, 2, 3, 1),
  (0, 2, 4, 3),
  (1, 2, 3, 7),
  (0, 7, 4, 5),
  (5, 6, 0, 1),
  (4, 3, 2, 1),
  (7, 2, 0, 3),
  (6, 0, 4, 1),
  (3, 1, 5, 7),
  (5, 3, 2, 0),
  (3, 0, 2, 7),
  (5, 7, 3, 4),
  (4, 0, 1, 7),
  (3, 5, 0, 1),
  (3, 7, 0, 6),
  (1, 3, 0, 4),
  (0, 1, 2, 5),
  (3, 2, 7, 1),
  (3, 7, 1, 0),
  (1, 4, 5, 2),
  (0, 7, 4, 1),
  (5, 2, 7, 0),
  (1, 4, 3, 2),
  (7, 0, 4, 2),
  (0, 4, 2, 3),
  (2, 0, 6, 4),
  (0, 2, 3, 4),
  (7, 5, 6, 4),
  (1, 6, 4, 2),
  (0, 3, 1, 7),
  (5, 2, 4, 7),
  (7, 5, 2, 1),
  (0, 5, 6, 1),
  (5, 7, 3, 2),
  (1, 3, 5, 0),
  (5, 7, 2, 1),
  (7, 4, 3, 5),
  (5, 1, 6, 3),
  (0, 4, 1, 7),
  (1, 0, 7, 6),
  (0, 3, 7, 5),
  (3, 5, 4, 7),
  (1, 3, 0, 7),
  (6, 0, 4, 2),
  (6, 7, 4, 0),
  (6, 1, 5, 3),
  (7, 4, 2, 3),
  (1, 7, 6, 4)]

def outside : List Bool := [
  false, false, true, true, false, false, false, true, false, false,
  true, false, true, false, false, true, false, true, true, true,
  false, true, true, true, true, false, true, true, true, true,
  false, false, true, false, true, true, false, false, false, false,
  true, true, false, false, true, true, true, false, true, false,
  false, false, false, true, true, true, false, true, true, true]

def liveMux (x : Cube (Fin 8)) :=
  gates.map fun (a,b,c,d) => table 0x1be4 ![x a,x b,x c,x d]

theorem sub_square_sample :
    gates.length = 60 ∧ outside.length = 60 ∧ gates.length < 8^2 ∧
    ∀ x, liveMux x ≠ outside := by decide +kernel

theorem live_avoid : Avoid liveMux := ⟨outside,sub_square_sample.2.2.2⟩
