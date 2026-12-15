module
public import RhoFloor.Frontier.Track92Quartets

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85 Fintype

def duads : List ℕ := [3, 5, 9, 17, 33, 6, 10, 18, 34, 12, 20, 36, 24, 40, 48]
def matchings : List ℕ := [16897, 9217, 6145, 16450, 8322, 4354, 16420, 2180, 1284, 8232, 2120, 776, 4144, 1104, 656]

def pairLabels (l : List ℕ) (offset : ℕ) (disjoint : Bool) :=
  (List.range 15).flatMap fun i => ((List.range 15).filter fun j =>
    i < j && (((l[i]?.getD 0 &&& l[j]?.getD 0) == 0) == disjoint)).map fun j => (offset+i,offset+j)

def membersOf (n mask : ℕ) := (List.range n).filter mask.testBit

def totalMask (l : List ℕ) := l.foldl (· ||| ·) 0

def incidence := (List.range 15).flatMap fun i =>
  (membersOf 15 (matchings[i]?.getD 0)).map fun j => (j,15+i)

theorem incidence_geometry :
    duads.length = 15 ∧ matchings.length = 15 ∧ duads.Nodup ∧ matchings.Nodup ∧
    (duads.all fun m => (membersOf 6 m).length == 2) ∧
    (matchings.all fun m => (membersOf 15 m).length == 3 &&
      totalMask ((membersOf 15 m).map fun j => duads[j]?.getD 0) == 63) ∧
    incidence = tutte.edges ∧ tutte.edges.length = 45 ∧
    pairLabels duads 0 false ++ pairLabels matchings 15 true = tutte.pairs ∧
    tutte.pairs.length = 120 := by decide +kernel

def fourLists := (List.range 10).flatMap fun a => ((List.range 10).filter (a < ·)).flatMap fun b =>
  ((List.range 10).filter (b < ·)).flatMap fun c =>
    ((List.range 10).filter (c < ·)).map fun d => [getCut a,getCut b,getCut c,getCut d]

def whole : ℕ := (2^120-1) <<< 45

def missing (q : Quartet) := whole ^^^ q.z

theorem special_quartets : charts.length = 10 ∧ charts.Nodup ∧
    ((List.range 45).all fun e => charts.countP (fun c => c.y.testBit e) == 2) ∧
    (charts.all fun a => charts.all fun b => a == b ||
      (membersOf 45 (shared a b)).length == 1) ∧
    fourLists.length = 210 ∧ quartets.length = 30 ∧
    (fourLists.filter fun l => totalMask (l.map Chart.f) != whole) = quartets.map Quartet.members ∧
    (quartets.all fun q => (membersOf 165 (missing q)).length == 4 &&
      (membersOf 45 q.core).length == 6) ∧
    totalMask (quartets.map missing) = whole ∧ (quartets.map missing).sum = whole := by
  decide +kernel

def freePairs (q : Quartet) :=
  (membersOf 120 (missing q >>> 45)).map fun j => tutte.pairs[j]?.getD (0,0)

def choices : List (ℕ × ℕ) → List ℕ
  | [] => [0]
  | p :: ps => (choices ps).flatMap fun m => [m ||| 2^p.1,m ||| 2^p.2]

def edgeStar (u : ℕ) :=
  totalMask (((List.range 45).filter fun e =>
    near u.testBit (tutte.edges[e]?.getD (0,0))).map fun i => 2^i)

def supports (q : Quartet) (u : ℕ) :=
  (triples q (edgeStar u)).all fun p => (quartets.flatMap inner).contains p

def endpointCheck (q : Quartet) :=
  let l := choices (freePairs q)
  l.length == 16 && l.all (fun u =>
    let w := edgeStar u
    (membersOf 45 w).length == 12 && sub w q.allY && (w &&& q.core) == 0) &&
  ((l.filter (supports q)) == [q.u,q.v] || (l.filter (supports q)) == [q.v,q.u]) && q.u != q.v &&
  edgeStar q.u == q.left && edgeStar q.v == q.right

theorem endpoint_choices : (quartets.all endpointCheck) = true ∧
    (quartets.flatMap inner).length = 120 ∧
    ((quartets.flatMap inner).all fun p => (membersOf 45 p.2).length == 3) ∧
    (quartets.flatMap inner).Nodup := by decide +kernel

end RhoFloor.Track92
