module

public import RhoFloor.Frontier.Track76Rates

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Routing
open Ports Fintype

/-- One scalar demand coordinate per row, with two private certificate
slots numbered by that coordinate and a side bit. -/
structure Hop where
  s : ℕ
  via : ℕ
  t : ℕ

variable {I : Type} (r : I → Hop)

def graph : Ports ℕ I (I × Bool) where
  s i := (r i).s
  t i := (r i).t
  l e := if e.2 then (r e.1).via else (r e.1).s
  r e := if e.2 then (r e.1).t else (r e.1).via

/-- The local view at a vertex is an assignment of values. Unused
entries are free. Matching the two private slots implies equality
of the two terminal entries through the middle vertex. -/
def forwarding (F : Type) [Field F] :
    (graph r).LinearND (fun _ => I → F) F where
  src i := LinearMap.proj i
  dst i := LinearMap.proj i
  lval e := LinearMap.proj e.1
  rval e := LinearMap.proj e.1
  sound _a h i := (h (i,false)).trans (h (i,true))
  lift := LinearMap.pi fun _ => LinearMap.id
  matchEdge _ _ := rfl
  read _ _ := rfl

def plan23 : List Hop :=
  [⟨0,2,1⟩,⟨0,2,1⟩,⟨0,3,1⟩,⟨0,3,1⟩,⟨0,4,1⟩,⟨0,4,1⟩] ++
  [(2,3),(3,4),(2,4)].flatMap fun (a,b) => [0,1].flatMap fun v => List.replicate 3 ⟨a,v,b⟩

def planMinus : List Hop :=
  [⟨0,3,1⟩,⟨0,3,1⟩,⟨0,4,1⟩,⟨0,5,1⟩,⟨4,0,5⟩,⟨4,1,5⟩,⟨4,2,5⟩,⟨4,2,5⟩] ++
  [⟨0,4,2⟩,⟨1,5,2⟩,⟨3,1,4⟩,⟨3,0,5⟩].flatMap fun h => List.replicate 4 h

def plan33 : List Hop :=
  [(0,1),(0,2),(1,2)].flatMap fun (a,b) =>
    [0,1,2].flatMap fun v => [⟨a,v+3,b⟩,⟨a+3,v,b+3⟩]

def realization (plan : List Hop) (E D : List Arc) (B M : ℕ) :=
  let P := plan.map fun h => (1,[h.s,h.via,h.t])
  Finite.packed E D P B M &&
    E.all (fun e => Finite.load P e == M) && plan.length == D.length * B

theorem private_slots :
    realization plan23 Finite.k23 Finite.four 6 8 = true ∧
    realization planMinus Finite.miss Finite.six 4 6 = true ∧
    realization plan33 Finite.full Finite.six 3 4 = true := by decide +kernel

theorem attainable (F : Type) [Field F] (plan : List Hop) :
    Nonempty ((graph (fun i : Fin plan.length => plan[i.val])).LinearND
      (fun _ => Fin plan.length → F) F) := ⟨forwarding _ _⟩

end RhoFloor.Track76.Routing
