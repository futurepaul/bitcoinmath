import Mathlib.Data.Nat.Basic

/-! A 36-state evaluator. Each index is a pair of basis vectors of the second exterior power.
The last two slots of a block use the complementary pair and its orientation. -/
namespace RhoFloor.Track75.Transfer
abbrev Tensor := Nat → Nat → Nat → Nat
abbrev Mat := Nat → Nat → Nat
def p : Nat := 10007

def minus (x y : Nat) := (x + p - y % p) % p

def det2 (T : Tensor) (a b i j k l : Nat) :=
  minus (T a i j * T b k l) (T b i j * T a k l)

def det4 (T : Tensor) (a b c d e f g h : Nat) :=
  let x := fun i j => det2 T i j a b c d
  let y := fun i j => det2 T i j e f g h
  minus (x 0 1*y 2 3 + x 0 3*y 1 2 + x 1 2*y 0 3 + x 2 3*y 0 1)
    (x 0 2*y 1 3 + x 1 3*y 0 2)

def alt (f : Nat → Nat → Nat) (a b : Nat) := minus (f a b) (f b a)

def lo (i : Nat) := if i < 3 then 0 else if i < 5 then 1 else 2
def hi (i : Nat) := if i < 3 then i+1 else if i = 3 then 2 else 3

def wedge (i : Nat) (f : Nat → Nat → Nat) := alt f (lo i) (hi i)

def star (i : Nat) (f : Nat → Nat → Nat) :=
  if i = 1 ∨ i = 4 then alt f (hi (5-i)) (lo (5-i)) else wedge (5-i) f

def transfer (T : Tensor) (s t : Nat) :=
  wedge (s/6) fun b₀ b₁ => wedge (s%6) fun c₀ c₂ =>
  star (t/6) fun b₂ b₃ => star (t%6) fun c₁ c₃ =>
    det4 T b₀ c₀ b₁ c₁ b₂ c₂ b₃ c₃

def sum6 (f : Nat → Nat) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5
def sum36 (f : Nat → Nat) := sum6 fun i => sum6 fun j => f (6*i+j)
def mul (A B : Mat) (i j : Nat) := (sum36 fun k => A i k * B k j) % p
def trace (A : Mat) := (sum36 fun i => A i i) % p
def left (A : Mat) (i j : Nat) := (sum6 fun k => A (6*k+i) (6*k+j)) % p
def right (A : Mat) (i j : Nat) := (sum6 fun k => A (6*i+k) (6*j+k)) % p
def pair (A B : Mat) := (sum36 fun i => sum36 fun j => A i j * B j i) % p
def smallPair (A B : Mat) := (sum6 fun i => sum6 fun j => A i j * B j i) % p
def kron (A B : Mat) (i j : Nat) := (A (i/6) (j/6) * B (i%6) (j%6)) % p

def pack (A : Mat) : Nat :=
  sum36 fun i => sum36 fun j => (A i j) <<< (14*(36*i+j))

def unpack (N i j : Nat) := (N >>> (14*(36*i+j))) % 16384

def packedEval (N : Nat) :=
  let A := unpack N
  let B := unpack (pack (mul A A))
  let C := unpack (pack (mul B A))
  let L := left B
  let h1 := trace B * trace C
  let h2 := pair B C
  let h3 := smallPair L (left C)
  let h4 := pair A (kron (right B) L)
  minus (3540*h3 + 228*h4) (175*h1 + 1440*h2)

/-- The 64-entry input and 36-by-36 intermediate matrices use 14 bits per residue.
Packing shares reductions of identical entries in the kernel. -/
def sum4 (f : Nat → Nat) := f 0 + f 1 + f 2 + f 3
def encode (T : Tensor) := sum4 fun i => sum4 fun j => sum4 fun k =>
  T i j k <<< (14*(16*i+4*j+k))
def decode (n i j k : Nat) := (n >>> (14*(16*i+4*j+k))) % 16384
def normalizeT (T : Tensor) := decode (encode T)

def evaluate (T : Tensor) := packedEval (pack (transfer (normalizeT T)))

def mm (i j k : Nat) :=
  if i%2 = j/2 ∧ i/2 = k/2 ∧ j%2 = k%2 then 1 else 0

end RhoFloor.Track75.Transfer
