module
public import RhoFloor.Frontier.Track117Four

@[expose] public section
namespace RhoFloor.Track117
open Track113

-- Exchange truth-table positions i and j in all 65536 lanes at once.
def exchange (x : ℕ) (p : ℕ × ℕ) :=
  let l := stripe 16 p.1
  let h := stripe 16 p.2
  let shift := 2^p.2 - 2^p.1
  (x &&& neg16 (l ^^^ h)) ||| ((x &&& l &&& neg16 h) <<< shift) |||
    ((x &&& h &&& neg16 l) >>> shift)

def representatives : List ℕ := [
  0x1668,0x1669,0x166a,0x166b,0x166e,0x166f,0x167e,0x167f,0x1681,0x1683,
  0x1687,0x1689,0x168b,0x168f,0x1697,0x169f,0x16a9,0x16ab,0x16ac,0x16ae,
  0x16bc,0x16bd,0x16bf,0x16e9,0x16ea,0x16eb,0x16ef,0x16fe,0x177e,0x177f,
  0x1781,0x1789,0x178b,0x178f,0x1796,0x1798,0x179a,0x179e,0x17a9,0x17ab,
  0x17ac,0x17bc,0x17bd,0x17be,0x17e8,0x17e9,0x17ea,0x17eb,0x17ef,0x17fe,
  0x18ef,0x19e1,0x19e3,0x19e7,0x19e9,0x19eb,0x19ef,0x19f1,0x19f6,0x19f8,
  0x19fe,0x1bd6,0x1bd9,0x1bde,0x1ee6,0x1ee7,0x1ee9,0x1ef6,0x1ef7,0x1ef9,
  0x1ff6,0x1ff7,0x1ff9,0x3dd6,0x3dd7,0x3dda,0x3ddb,0x6997,0x69bf,0x6bbd,
  0x6bbf,0x6bd6,0x6bd7,0x6bfd,0x6ff7,0x6ffb,0x7ffe]

def baseSet := representatives.foldr (fun i x => (1 <<< i) ||| x) 0
def saturate (x : ℕ) (p : List (ℕ × ℕ)) := x ||| p.foldl exchange x

def transformations : List (List (ℕ × ℕ)) := [
  [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15)],
  [(0,2),(1,3),(4,6),(5,7),(8,10),(9,11),(12,14),(13,15)],
  [(0,4),(1,5),(2,6),(3,7),(8,12),(9,13),(10,14),(11,15)],
  [(0,8),(1,9),(2,10),(3,11),(4,12),(5,13),(6,14),(7,15)],
  [(1,2),(5,6),(9,10),(13,14)],
  [(2,4),(3,5),(10,12),(11,13)],
  [(1,2),(5,6),(9,10),(13,14)],
  [(4,8),(5,9),(6,10),(7,11)],
  [(2,4),(3,5),(10,12),(11,13)],
  [(1,2),(5,6),(9,10),(13,14)]]

def exceptional := transformations.foldl saturate baseSet
def predicted (t : ℕ) :=
  if splitMask.testBit t then 6 else if treeMask.testBit t then 7
  else if exceptional.testBit t then 17 else 12

theorem orbit_inventory : representatives.length = 87 ∧ count16 baseSet = 87 ∧
    count16 exceptional = 10920 ∧ exceptional &&& (splitMask ||| treeMask) = 0 := by decide +kernel

theorem census : count16 splitMask = 2602 ∧ count16 (treeMask &&& neg16 splitMask) = 11910 ∧
    count16 (neg16 (splitMask ||| treeMask ||| exceptional)) = 40104 ∧ count16 exceptional = 10920 ∧
    predicted 0x17A9 = 17 ∧ predicted 0x6BBD = 17 := by decide +kernel

theorem orbit_count : (65536 + 0 : ℕ) = 2602 + 11910 + 40104 + 10920 ∧
    315 + representatives.length = 402 := by decide +kernel

theorem coincidence {T : Type} (unit rat real : T → ℕ)
    (nest : ∀ t, real t ≤ rat t ∧ rat t ≤ unit t) (encode : T → ℕ)
    (upper : ∀ t, unit t ≤ predicted (encode t)) (low : ∀ t, 6 ≤ real t)
    (split : ∀ t, real t < 7 → splitMask.testBit (encode t))
    (tree : ∀ t, real t < 12 → splitMask.testBit (encode t) ∨ treeMask.testBit (encode t))
    (cycle : ∀ t, real t < 17 → exceptional.testBit (encode t) = false) :
    ∀ t, unit t = predicted (encode t) ∧ rat t = unit t ∧ real t = unit t := by
  intro t
  have a := nest t
  have b := upper t
  have c := low t
  have d := split t
  have e := tree t
  have g := cycle t
  unfold predicted at *
  split at b <;> rename_i h <;> simp [h] at * <;>
    first | omega | (split at b <;> rename_i k <;> simp [k] at * <;>
      first | omega | (split at b <;> rename_i j <;> simp [j] at * <;> omega))

end RhoFloor.Track117
