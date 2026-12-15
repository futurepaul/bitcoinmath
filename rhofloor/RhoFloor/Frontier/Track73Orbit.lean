module

public import Std

@[expose] public section
namespace RhoFloor.Track73.Atlas

/-- Swap disjoint pairs of bits at a fixed distance. -/
def exchange (t lo d : Nat) :=
  let delta := (t ^^^ (t >>> d)) &&& lo
  t ^^^ delta ^^^ (delta <<< d)

def full := ((1 : Nat) <<< 65536) - 1

def both (t : Nat) := (1 <<< t : Nat) ||| (1 <<< (t ^^^ 65535))

def flip0 (t : Nat) :=
  both t |||
  both (exchange t 0x5555 1)

def flip1 (t : Nat) :=
  flip0 t |||
  flip0 (exchange t 0x3333 2)

def flip2 (t : Nat) :=
  flip1 t |||
  flip1 (exchange t 0xf0f 4)

def flip3 (t : Nat) :=
  flip2 t |||
  flip2 (exchange t 0xff 8)

def perm1 (t : Nat) :=
  flip3 t |||
  flip3 (exchange t 0x2222 1)

def perm2 (t : Nat) :=
  perm1 t |||
  perm1 (exchange t 0xa0a 3) |||
  perm1 (exchange t 0xc0c 2)

def orbit (t : Nat) :=
  perm2 t |||
  perm2 (exchange t 0xaa 7) |||
  perm2 (exchange t 0xcc 6) |||
  perm2 (exchange t 0xf0 4)

/-- Population count by summing adjacent blocks of equal width. -/
def combine (width x : Nat) :=
  let lo := full / ((1 <<< width) + 1)
  (x &&& lo) + ((x >>> width) &&& lo)

def population (x : Nat) :=
  [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768].foldl
    (fun v d => combine d v) x
