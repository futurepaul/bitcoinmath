module

public import RhoFloor.Frontier.Track94Hybrid

@[expose] public section
namespace RhoFloor.Track94

/-- Unnormalized prefix masses, then the size of the uniform suffix subgroup.
For these maps the subgroup is precisely the initial interval of that size. -/
def steps : List (List ℕ × ℕ) :=
  [([1, 0, 0, 0, 0, 0, 0, 0], 8),
   ([2, 1, 1, 1, 1, 1, 1, 1], 8),
   ([9, 14, 9, 9, 9, 13, 9, 9], 8),
   ([99, 81, 117, 81, 108, 81, 81, 81], 8),
   ([729, 729, 729, 1134, 729, 729, 729, 1053], 8),
   ([8019, 6561, 6561, 6561, 8019, 6561, 10206, 6561], 8),
   ([59049, 88938, 59049, 59049, 59049, 88209, 59049, 59049], 8),
   ([708588, 531441, 531441, 531441, 649539, 531441, 767637, 531441], 8),
   ([4782969, 4782969, 4782969, 6908733, 4782969, 4782969, 4782969, 7440174], 8),
   ([52612659, 43046721, 66961566, 43046721, 52612659, 43046721, 43046721, 43046721], 8),
   ([387420489, 578739249, 387420489, 387420489, 387420489, 583522218, 387420489, 387420489], 8),
   ([4261625379, 3486784401, 5036466357, 3486784401, 4649045868, 3486784401, 3486784401, 3486784401], 4),
   ([36030105477, 36030105477, 36804946455, 37579787433, 34867844010, 33705582543, 33705582543, 33705582543], 4),
   ([366499782594, 292889889684, 292889889684, 365724941616, 340542609831, 271969183278, 271969183278, 339380348364], 2),
   ([2637558689112, 3296948361390, 2634459325200, 3293074156500, 2450047172436, 3062558965545, 2445398126568, 3056747658210], 2),
   ([29672535252510, 23738028202008, 29637667408500, 23710133926800, 27563030689905, 22050424551924, 27510728923890, 22008583139112], 1)]

def toyMap (i v : ℕ) : ℕ :=
  let x := if i = 12 then 3 else 1
  let y := if i < 11 then 2 else if i = 11 then 3 else if i = 12 then 1 else 0
  let z := if i < 11 then 4 else if i = 11 then 2 else 0
  (if v &&& 1 = 0 then 0 else x) ^^^ (if v &&& 2 = 0 then 0 else y) ^^^
    (if v &&& 4 = 0 then 0 else z)

def toyMass (i j : ℕ) : ℕ :=
  let s := steps[i]!.2
  ((List.range s).map fun a => steps[i]!.1[j ^^^ a]!).sum

def toyStep (i : ℕ) : Bool :=
  let s := steps[i+1]!.2
  let v := (List.range 8).map (toyMap i)
  let span := (v.flatMap fun x => (List.range s).map (fun y => x ^^^ y)).eraseDups
  (span.length == steps[i]!.2) && span.all (· < steps[i]!.2) &&
  (List.range 8).all fun j =>
    let terms := (List.range 8).map fun a =>
      let q := j ^^^ toyMap i a
      steps[i]!.1[q]! * (if a = (3*q+i)%8 then 2 else 1)
    terms.sum == steps[i+1]!.1[j]!

def changed (i : ℕ) : Bool :=
  (List.range 8).any fun j =>
    toyMass i j * 9 * steps[i+1]!.2 != toyMass (i+1) j * steps[i]!.2

theorem toy_steps : (List.range 15).all toyStep = true := by decide +kernel

theorem toy_charges :
    (List.range 15).filter changed = [10,12,14] ∧
    (List.range 15).filter (fun i => steps[i+1]!.2 < steps[i]!.2) = [10,12,14] := by
  decide +kernel

end RhoFloor.Track94
