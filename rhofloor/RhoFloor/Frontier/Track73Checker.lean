module

public import RhoFloor.Frontier.Track73Orbit

@[expose] public section
namespace RhoFloor.Track73.Atlas

def points := List.range 16

def weight (t : Nat) :=
  let a := (t &&& 0x5555) + ((t >>> 1) &&& 0x5555)
  let b := (a &&& 0x3333) + ((a >>> 2) &&& 0x3333)
  let c := (b &&& 0x0f0f) + ((b >>> 4) &&& 0x0f0f)
  (c &&& 255) + (c >>> 8)

def character (m : Nat) :=
  points.foldl (fun a x => a ||| ((weight (x &&& m) % 2) <<< x)) 0

def planes := points.tail.flatMap fun m => [character m, character m ^^^ 65535]

/-- One fiber on A lies in a proper affine cut, possibly empty. -/
def cut (t a : Nat) : Bool :=
  planes.any fun h =>
    let outside := a &&& (h ^^^ 65535)
    outside != 0 && ((t &&& outside) == 0 || (t &&& outside) == outside)

def uac (t : Nat) := cut t 65535 && planes.all (cut t)

def linear := [0,1,2,4,8].map character
def quadratic := linear ++ [3,5,9,6,10,12].map character
def cubic := quadratic ++ [7,11,13,14].map character

def bent (t : Nat) := points.all fun m =>
  let w := weight (t ^^^ character m)
  w == 6 || w == 10

def mono (t : Nat) := points.any fun m =>
  let w := weight (t ^^^ character m)
  w == 1 || w == 15

def resilient (t : Nat) := linear.all fun c => weight (t ^^^ c) == 8

structure Row where
  rep : Nat
  size : Nat
  den : Nat
  coeff : List Int
  dual : List Nat

def Row.quad (r : Row) := r.dual.isEmpty
def Row.covered (r : Row) := r.quad || uac r.rep
def Row.hard (r : Row) := !r.covered

def signed (t x : Nat) (a : Int) : Int := if t.testBit x then -a else a

def primal (r : Row) : Bool :=
  let basis := if r.quad then quadratic else cubic
  let L := if r.hard then 7 else if bent r.rep then 9 else 19
  r.den > 0 && r.coeff.length == basis.length &&
  (r.coeff.map Int.natAbs).sum ≤ L * r.den &&
  points.all fun x =>
    let v := (basis.zipWith (fun c a => signed (r.rep ^^^ c) x a) r.coeff).sum
    decide ((r.den : Int) ≤ v)

/-- Nonnegative, nonzero weights annihilating every signed basis column. -/
def obstruction (t : Nat) (basis mu : List Nat) : Bool :=
  mu.length == 16 && mu.sum > 0 &&
  basis.all fun c =>
    (points.zipWith (fun x (a : Nat) => signed (t ^^^ c) x a) mu).sum == 0

def valid (r : Row) :=
  (r.quad || obstruction r.rep quadratic r.dual) &&
  (if r.rep == 0x6996 then obstruction r.rep cubic (List.replicate 16 1)
   else primal r) &&
  (!bent r.rep || r.quad) && (!mono r.rep || uac r.rep) &&
  (!r.hard || (resilient r.rep == (r.rep == 0x1ee1 || r.rep == 0x1be4)))

def tally (rs : List Row) (p : Row → Bool) :=
  let rows := rs.filter p
  (rows.length, (rows.map Row.size).sum)

def unionMask (rs : List Row) := rs.foldl (fun a r => a ||| orbit r.rep) 0

def sizes (rs : List Row) :=
  rs.all fun r => population (orbit r.rep) == r.size
