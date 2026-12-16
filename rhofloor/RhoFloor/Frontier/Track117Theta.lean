module
public import RhoFloor.Frontier.Track117Arms

@[expose] public section
namespace RhoFloor.Track117
open Track113

def port (s : ℕ) (x i j : Bool) := stripe 16 (s+4*x.toNat+2*i.toNat+j.toNat)
def wing (a b i j : Bool) := eitherBit fun k => port 0 a i k &&& port 8 b k j
def flipSide (p : Layout) : Layout := (p.2.2.1,p.2.2.2.1,p.1,p.2.1,p.2.2.2.2)

def sideOK (p : Layout) (c d e i j : Bool) :=
  both fun a => both fun b =>
    if blocked (index5 p a b c d e) then full 16 ^^^ wing a b i j else full 16

def sideTest (p : Layout) :=
  both fun a => both fun b => both fun c => both fun d => both fun e =>
    if ones (index5 p a b c d e) then eitherBit fun i => eitherBit fun j =>
      wing a b i j &&& sideOK p c d e i j
    else full 16

def swapBit (s i : Bool) := s ^^ i
def encoded (h : ℕ) (a b i j : Bool) := h.testBit (word4 a b i j)
def identifies (h : ℕ) :=
  eitherBit fun s => eitherBit fun t =>
    both fun a => both fun b => both fun i => both fun j =>
      if encoded h a b (swapBit s i) (swapBit t j) then wing a b i j else full 16 ^^^ wing a b i j

def armsFor : ℕ → ℕ → List ℕ
  | 0, 1 => [0x8421,0x8621,0x4821,0x8461,0x2481,0x9c63,0x96a5,0xc936,0xa596,0xed97,0xe9b7]
  | 0, 2 => [0x8421,0x9421,0x4821,0x2481,0x9c63,0x96a5,0xc936,0xa596]
  | 0, 3 => [0x8421,0x9421,0x4821,0x2481,0x9c63,0x96a5,0xc936,0xa596]
  | 0, 4 => [0x8421,0x8621,0x4821,0x2481,0x9c63,0xc936]
  | 1, 0 => [0x8421,0x8621,0x4821,0x8461,0x2481,0x9c63,0x96a5,0xc936,0xa596,0xed97,0xe9b7]
  | 1, 2 => [0x8421,0x9421,0x4821,0x2481,0x9c63,0x96a5,0xc936,0xa596]
  | 1, 3 => [0x8421,0x9421,0x4821,0x2481,0x9c63,0x96a5,0xc936,0xa596]
  | 1, 4 => [0x8421,0x8621,0x4821,0x2481,0x9c63,0xc936]
  | 2, 0 => [0x8421,0x9421,0x4821,0x2481,0x9c63,0x96a5,0xc936,0xa596]
  | 2, 1 => [0x8421,0x9421,0x4821,0x2481,0x9c63,0x96a5,0xc936,0xa596]
  | 2, 3 => [0x8421,0x9421,0x8621,0x9621,0x4821,0x5a21,0xde21,0x8461,0x9461,0x2481,0x34c1,0xb4e1,0x9c63,0x7cd3,0x96a5,0x7ba5,0xc936,0xa596,0x7b96,0xe9b6,0xed97,0xe9b7]
  | 2, 4 => [0x8421,0x9421,0x8621,0x9621,0x4821,0x5a21,0xde21,0x2481,0x9c63,0xc936]
  | 3, 0 => [0x8421,0x9421,0x4821,0x2481,0x9c63,0x96a5,0xc936,0xa596]
  | 3, 1 => [0x8421,0x9421,0x4821,0x2481,0x9c63,0x96a5,0xc936,0xa596]
  | 3, 2 => [0x8421,0x9421,0x8621,0x9621,0x4821,0x5a21,0xde21,0x8461,0x9461,0x2481,0x34c1,0xb4e1,0x9c63,0x7cd3,0x96a5,0x7ba5,0xc936,0xa596,0x7b96,0xe9b6,0xed97,0xe9b7]
  | 3, 4 => [0x8421,0x9421,0x8621,0x9621,0x4821,0x5a21,0xde21,0x2481,0x9c63,0xc936]
  | 4, 0 => [0x8421,0x4821,0x8461,0x2481,0x96a5,0xa596]
  | 4, 1 => [0x8421,0x4821,0x8461,0x2481,0x96a5,0xa596]
  | 4, 2 => [0x8421,0x9421,0x4821,0x8461,0x9461,0x2481,0x34c1,0xb4e1,0x96a5,0xa596]
  | 4, 3 => [0x8421,0x9421,0x4821,0x8461,0x9461,0x2481,0x34c1,0xb4e1,0x96a5,0xa596]
  | _, _ => []

def thetaOrders : List Layout := [
  (1, 2, 3, 4, 0),
  (1, 2, 4, 3, 0),
  (1, 3, 2, 4, 0),
  (1, 3, 4, 2, 0),
  (1, 4, 2, 3, 0),
  (1, 4, 3, 2, 0),
  (0, 2, 3, 4, 1),
  (0, 2, 4, 3, 1),
  (0, 3, 2, 4, 1),
  (0, 3, 4, 2, 1),
  (0, 4, 2, 3, 1),
  (0, 4, 3, 2, 1),
  (0, 1, 3, 4, 2),
  (0, 1, 4, 3, 2),
  (0, 3, 1, 4, 2),
  (0, 3, 4, 1, 2),
  (0, 4, 1, 3, 2),
  (0, 4, 3, 1, 2),
  (0, 1, 2, 4, 3),
  (0, 1, 4, 2, 3),
  (0, 2, 1, 4, 3),
  (0, 2, 4, 1, 3),
  (0, 4, 1, 2, 3),
  (0, 4, 2, 1, 3),
  (0, 1, 2, 3, 4),
  (0, 1, 3, 2, 4),
  (0, 2, 1, 3, 4),
  (0, 2, 3, 1, 4),
  (0, 3, 1, 2, 4),
  (0, 3, 2, 1, 4)]

def sideList (p : Layout) := armsFor p.1 p.2.1
def sideCheck (p : Layout) :=
  sideTest p &&& (full 16 ^^^ (sideList p).foldr (fun h z => identifies h ||| z) 0)

-- Here a lane gives all sixteen entries at the two centers. The last site
-- can use any subset of its four positions on either slice.
def bridge (h k : ℕ) (a b c d u v : Bool) :=
  eitherBit fun i => eitherBit fun j => eitherBit fun l => eitherBit fun r =>
    if encoded h a b i j && encoded k c d l r then port 0 i l u &&& port 8 j r v else 0

def tipOK (p : Layout) (h k : ℕ) (e u v : Bool) :=
  both fun a => both fun b => both fun c => both fun d =>
    if blocked (index5 p a b c d e) then full 16 ^^^ bridge h k a b c d u v else full 16

def centerTest (p : Layout) (h k : ℕ) :=
  both fun a => both fun b => both fun c => both fun d => both fun e =>
    if ones (index5 p a b c d e) then eitherBit fun u => eitherBit fun v =>
      bridge h k a b c d u v &&& tipOK p h k e u v
    else full 16

def excluded (p : Layout) := sideCheck p = 0 ∧ sideCheck (flipSide p) = 0 ∧
  ∀ h ∈ sideList p, ∀ k ∈ sideList (flipSide p), centerTest p h k = 0

end RhoFloor.Track117
