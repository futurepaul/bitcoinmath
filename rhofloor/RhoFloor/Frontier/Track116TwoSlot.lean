module
public import RhoFloor.Frontier.Track116Sampler

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

-- Group the eight names by their actual target. The truth function runs
-- bitwise over the four rows, with low bit first.
def foldID (modular : Bool) (m i : ℕ) :=
  if modular then i%m else if i < m then i else 0

def truthWord (x y c : ℕ) :=
  let flip := fun v : ℕ => 15 ^^^ v
  (if c.testBit 0 then flip x &&& flip y else 0) |||
  (if c.testBit 1 then x &&& flip y else 0) |||
  (if c.testBit 2 then flip x &&& y else 0) |||
  (if c.testBit 3 then x &&& y else 0)

def rawWord (i : ℕ) := [0,15,10,12][i]?.getD 0

def mult (m : ℕ) (modular : Bool) (i : ℕ) :=
  (List.range 8).countP fun j => decide (foldID modular m j = i)

def pairs (modular : Bool) (m : ℕ) (f : ℕ → ℕ → ℕ) :=
  ((List.range m).map fun i => mult m modular i *
    ((List.range m).map fun j => mult m modular j * f i j).sum).sum

def truthHits (x y v : ℕ) :=
  (List.range 16).countP fun c => decide (truthWord x y c = v)

def firstCount (modular : Bool) (v : ℕ) :=
  pairs modular 4 (fun i j => truthHits (rawWord i) (rawWord j) v)

def independent (modular : Bool) :=
  pairs modular 5 fun i j =>
    if i = 4 ∨ j = 4 then 0 else truthHits (rawWord i) (rawWord j) 0

def throughFirst (modular : Bool) (v : ℕ) :=
  let val := fun i => if i = 4 then v else rawWord i
  pairs modular 5 fun i j =>
    if i = 4 ∨ j = 4 then truthHits (val i) (val j) 0 else 0

def retained (m : Bool) :=
  mult 6 m 0 * 1024^2 + mult 6 m 4 * firstCount m 0 * 1024 +
  mult 6 m 5 * independent m * 1024

def dropped (m : Bool) :=
  mult 6 m 5 * 1024 * 16 * pairs m 5 (fun i j => if i = 4 ∨ j = 4 then 1 else 0)

def fullCount (m : Bool) :=
  retained m + mult 6 m 5 *
    ((List.range 16).map fun v => firstCount m v * throughFirst m v).sum

theorem toy_retained :
    retained false = 3846144 ∧ retained true = 2654208 ∧
    dropped false = 245760 ∧ dropped true = 245760 := by decide +kernel

theorem toy_fallback : fullCount false = 3940784 := by decide +kernel
theorem toy_modular : fullCount true = 2732736 := by decide +kernel

theorem histogram_collision :
    (List.range 128).countP (fun i => decide (foldID true 94 i = 33)) = 2 ∧
    (List.range 128).countP (fun i => decide (foldID true 94 i = 34)) = 1 ∧
    ([true,false] : List Bool).Perm [false,true] := by
  exact ⟨by decide +kernel,by decide +kernel,List.Perm.swap ..⟩

end RhoFloor.Track116
