module

public import RhoFloor.Frontier.Track73Classification

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas

/-- The four Möbius butterfly steps compute coefficients indexed by subsets. -/
def mobius (t : ℕ) :=
  let a := t ^^^ ((t &&& 0x5555) <<< 1)
  let b := a ^^^ ((a &&& 0x3333) <<< 2)
  let c := b ^^^ ((b &&& 0x0f0f) <<< 4)
  c ^^^ ((c &&& 0x00ff) <<< 8)

def degree (t : ℕ) :=
  let a := mobius t
  if a &&& 0x8000 != 0 then 4 else if a &&& 0x6880 != 0 then 3
  else if a &&& 0x1668 != 0 then 2 else if a > 1 then 1 else 0

def aiOne (t : ℕ) := planes.any fun h => (h &&& t == 0 || h &&& t == h)

/-- Test every nonzero affine denominator, including the constant. -/
def shortFraction (t : ℕ) := (65535 :: planes).any fun b => degree (t &&& b) ≤ 2

def parityFace (t h : ℕ) :=
  quadratic.all fun c => weight ((t ^^^ c) &&& h) == 4

def parityCut (t : ℕ) := planes.any (parityFace t)

def strength (t : ℕ) :=
  if weight t != 8 then 0 else if !resilient t then 1 else
  if !quadratic.all (fun c => weight (t ^^^ c) == 8) then 2
  else if !cubic.all (fun c => weight (t ^^^ c) == 8) then 3 else 4

def threeExceptional : List ℕ := [0x1681,0x168b,0x19e1]

def survivors := rows.filter Row.hard

/-- b witnesses the upper bound for immunity and d for rational degree. -/
def exactDegrees (t b d : ℕ) :=
  !aiOne t && degree t ≥ 2 && b != 0 && degree b ≤ 2 &&
  ((b &&& t == 0) || (b &&& t == b)) &&
  d != 0 && degree d ≤ 2 && degree (d &&& t) ≤ 3 &&
  (shortFraction t == !threeExceptional.contains t) &&
  (parityCut t == shortFraction t)

def witnesses : List (ℕ × ℕ × ℕ) := [
  (0x0369,0x0069,0x0069),
  (0x0679,0x0069,0x0069),
  (0x0693,0x0690,0x0690),
  (0x0697,0x0096,0x0096),
  (0x069f,0x000f,0x000f),
  (0x06b9,0x0099,0x0099),
  (0x06f9,0x0069,0x0069),
  (0x166b,0x0069,0x0069),
  (0x1681,0x003c,0x003c),
  (0x1683,0x003c,0x003c),
  (0x1687,0x0606,0x0606),
  (0x1689,0x0066,0x0066),
  (0x168b,0x0609,0x0609),
  (0x1697,0x0096,0x0096),
  (0x1698,0x0066,0x0066),
  (0x1699,0x0066,0x0066),
  (0x169a,0x0690,0x0690),
  (0x169b,0x0099,0x0099),
  (0x169e,0x0096,0x0096),
  (0x16a9,0x0609,0x0609),
  (0x16ad,0x00a5,0x00a5),
  (0x16e9,0x0069,0x0069),
  (0x1796,0x0069,0x0069),
  (0x18e7,0x0066,0x0066),
  (0x19e1,0x0606,0x0606),
  (0x19e3,0x00c3,0x00c3),
  (0x19e6,0x0066,0x0066),
  (0x1be4,0x03c0,0x03c0),
  (0x1ee1,0x0660,0x0660)]

theorem atlas_partition :
    (∀ t < 65536, (rows.filter fun r => (orbit r.rep).testBit t).length = 1) ∧
    (∀ t < 65536, ∃ r ∈ rows, NPN (table r.rep) (table t)) ∧
    sizes rows = true ∧ tally rows (fun _ => true) = (222,65536) ∧
    tally rows Row.covered = (193,58944) ∧ tally rows Row.hard = (29,6592) :=
  ⟨unique_hit, all_tables, checks.2, census.1, census.2.2.2.1, census.2.2.2.2.1⟩

theorem ai_census :
    tally rows (fun r => aiOne r.rep) = (65,10584) ∧
    rows.all (fun r => !aiOne r.rep || r.covered) = true := by decide +kernel

theorem immunity_and_fractions :
    witnesses.map Prod.fst = survivors.map Row.rep ∧
    witnesses.all (fun w => exactDegrees w.1 w.2.1 w.2.2) = true ∧
    tally survivors (fun r => threeExceptional.contains r.rep) = (3,512) ∧
    tally survivors (fun r => shortFraction r.rep) = (26,6080) ∧
    parityFace 0x1683 (character 9) = true ∧
    parityFace 0x16ad (character 2 ^^^ 65535) = true := by decide +kernel

theorem cubic_cost :
    survivors.all (fun r => primal r && r.coeff.length == 15 &&
      ((r.coeff.drop 11).map Int.natAbs).sum ≤ 3 * r.den) = true := by decide +kernel

theorem siegenthaler :
    rows.all (fun r => degree r.rep ≤ 1 || degree r.rep + strength r.rep ≤ 4) = true ∧
    tally rows (fun r => resilient r.rep) = (7,222) ∧
    tally rows (fun r => resilient r.rep && degree r.rep > 1 && r.quad) = (2,56) ∧
    tally rows (fun r => resilient r.rep && r.hard) = (2,144) ∧
    ((rows.filter fun r => resilient r.rep && degree r.rep > 1).map Row.rep) =
      [0x17e8,0x1bd8,0x1be4,0x1ee1] := by decide +kernel

theorem aik_membership :
    ((rows.filter fun r => [0x01fe,0x03fc,0x3cc3].contains r.rep).map
      fun r => (r.rep,r.quad,uac r.rep,r.hard)) =
        [(0x01fe,true,false,false),(0x03fc,true,false,false),(0x3cc3,false,true,false)] ∧
    (orbit 0x01fe).testBit 0x7f80 = true ∧
    (orbit 0x03fc).testBit 0x7788 = true ∧
    (orbit 0x3cc3).testBit 0x9696 = true := by decide +kernel
