import RhoFloor.Frontier.Track75Transfer

/-! Explicit reciprocal tensors for the prime 10007. -/
namespace RhoFloor.Track75.Transfer

def powMod (x : Nat) : Nat → Nat
  | 0 => 1
  | n+1 =>
    let y := powMod x ((n+1)/2)
    (y*y*(if (n+1)%2 = 0 then 1 else x))%p
termination_by n => n
decreasing_by omega

def subsetDen (i j k : Nat) := minus (2^i + 16*2^j + 256*2^k) 5000

def quadratic (x y : Nat) : Nat × Nat × Nat :=
  ((minus x y)^2 % p, minus 0 (2*((x+y)*x*y+14)), minus ((x*y)^2) (28*(x+y)))

def resultant (u v : Nat × Nat × Nat) :=
  let a := minus (u.1*v.2.2) (u.2.2*v.1)
  let b := minus (u.1*v.2.1) (u.2.1*v.1)
  let c := minus (u.2.1*v.2.2) (u.2.2*v.2.1)
  minus (a*a) (b*c)

def semaevDen (i j k : Nat) :=
  resultant (quadratic (i+1) (j+10)) (quadratic (k+20) 77)

def reciprocal (T : Tensor) (i j k : Nat) := powMod (T i j k) 10005

def allFour (f : Nat → Bool) := f 0 && f 1 && f 2 && f 3

def checkInverse (T : Tensor) := allFour fun i => allFour fun j => allFour fun k =>
  T i j k * reciprocal T i j k % p == 1

theorem valid_reciprocals :
    checkInverse subsetDen = true ∧ checkInverse semaevDen = true := by decide +kernel

theorem matrix_residue : evaluate mm = 2923 := by decide +kernel

theorem subset_residue : evaluate (reciprocal subsetDen) = 7203 := by decide +kernel

theorem semaev_residue : evaluate (reciprocal semaevDen) = 7985 := by decide +kernel

end RhoFloor.Track75.Transfer
