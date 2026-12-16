module
public import RhoFloor.Frontier.Track120Arms

@[expose] public section
namespace RhoFloor.Track120
open Track113 Track117

def tree (w : ℕ) : ℤ :=
  let x := w.testBit
  let l := fun i => if i then cell (0:ℤ) 1 1 (-1) (x 3) (x 2)
                    else cell (1:ℤ) 0 0 1 (x 3) (x 2)
  let r := fun j => if j then cell (0:ℤ) 1 1 1 (x 1) (x 0)
                    else cell (1:ℤ) 0 0 (-1) (x 1) (x 0)
  let c := if x 4 then cell (1:ℤ) 1 0 1 else cell 0 1 (-1) 0
  overBit fun i => overBit fun j => l i * c i j * r j

theorem signed_cells : volume 3 2 5 = 10 ∧ ∀ w : Fin 32,
    tree w = if w.val = 4 ∨ w.val = 8 ∨ w.val = 31 then -1
      else (((target5 false).testBit w).toNat : ℤ) := by decide +kernel

-- Each value of the middle wire selects two separate binary support masks.
def arm (a b c d : ℕ) (x y i j : Bool) :=
  overBit fun t => switch a c t x i * switch b d t y j

def core (s : Bool) (w : ℕ) :=
  let x := w.testBit
  let h := if s then arm 1 9 8 6 (x 1) (x 2) else arm 13 1 11 8 (x 1) (x 4)
  let k := if s then arm 5 6 6 9 (x 3) (x 4) else arm 4 4 9 9 (x 2) (x 3)
  let a := if s then switch 5 6 else switch 4 6
  let b := if s then switch 2 4 else switch 3 9
  let d := if s then switch 6 9 else switch 8 1
  overBit fun i => overBit fun l => overBit fun m => overBit fun t =>
    overBit fun u => overBit fun v =>
      h i l * k m t * a u i m * b v l t * d (x 0) u v

def coreMask (s : Bool) : ℕ := if s then 0xDE1DDEE2 else 0x1500C85C
def middleMask (s : Bool) : ℕ := if s then 0x7E177EE8 else 0x3D006BC2
def readCell (m w : ℕ) := (m.testBit w).toNat

def graft (s first : Bool) (f : ℕ → ℕ) (w : ℕ) :=
  let x := w.testBit
  let flip := first && !s
  let a := if s then arm 1 9 8 6 else arm 4 2 9 9
  overBit fun i => overBit fun j =>
    a (x (if flip then 1 else 0)) (x (if flip then 2 else 1)) i j *
      f (16*i.toNat + 8*j.toNat + 4*(x (if flip then 0 else 2)).toNat +
        2*(x 3).toNat + (x 4).toNat)

theorem core_cells : ∀ s, ∀ w : Fin 32, core s w = readCell (coreMask s) w := by decide +kernel

theorem graft_cells : ∀ s, ∀ w : Fin 32,
    graft s true (readCell (coreMask s)) w = readCell (middleMask s) w ∧
    graft s false (readCell (middleMask s)) w = readCell (target5 s) w := by decide +kernel

theorem graft_congr (s b : Bool) {f g : ℕ → ℕ} (eq : ∀ i : Fin 32, f i = g i) (w : ℕ) :
    graft s b f w = graft s b g w := by
  have e (i j k l m : Bool) :
      f (16*i.toNat+8*j.toNat+4*k.toNat+2*l.toNat+m.toNat) =
      g (16*i.toNat+8*j.toNat+4*k.toNat+2*l.toNat+m.toNat) :=
    eq ⟨_,by have := Bool.toNat_le i; have := Bool.toNat_le j; have := Bool.toNat_le k
             have := Bool.toNat_le l; have := Bool.toNat_le m; omega⟩
  simp only [graft,overBit,e]

theorem unit_cells (s : Bool) : volume 11 14 5 = 30 ∧ ∀ w : Fin 32,
    graft s false (graft s true (core s)) w = readCell (target5 s) w := by
  refine ⟨rfl,fun w => ?_⟩
  have mid (i : Fin 32) : graft s true (core s) i = readCell (middleMask s) i :=
    (graft_congr s true (core_cells s) i).trans (graft_cells s i).1
  exact (graft_congr s false mid w).trans (graft_cells s w).2

def outside (a b c d e : Bool) :=
  overBit fun i => overBit fun j => overBit fun k =>
    arm 2 1 9 6 b e i j * arm 1 1 6 6 a d i k * switch 1 6 c j k

-- Twice the first site's entry. The factor of two is removed only once.
def doubled (i a x : Bool) :=
  let n := 8*i.toNat + 4*a.toNat + x.toNat
  switch 6 1 i a x * (if n = 1 ∨ n = 4 ∨ n = 8 then 1 else 2)

def star (a b c x y z : Bool) :=
  overBit fun i => overBit fun j => overBit fun k =>
    doubled i a x * switch 6 1 j b y * switch 13 11 k c z *
      (if !k && !c && !z then 2 else 1) * switch 9 2 i j k

def dyadicNumerator (w : ℕ) :=
  let x := w.testBit
  overBit fun a => overBit fun b => overBit fun c =>
    star a b c (x 2) (x 1) (x 0) * outside a b c (x 4) (x 3)

theorem rational_cells : volume 9 11 5 = 25 ∧ ∀ w : Fin 32,
    (dyadicNumerator w : ℚ)/2 = (readCell (target5 true) w : ℚ) := by
  have t : ∀ w : Fin 32, dyadicNumerator w = 2 * readCell (target5 true) w := by decide +kernel
  refine ⟨rfl,fun w => ?_⟩
  rw [t]
  push_cast
  ring

def g (w : ℕ) := readCell 0xB716 w

def unitG (w : ℕ) :=
  let x := w.testBit
  overBit fun i => overBit fun j => overBit fun k => overBit fun l =>
    arm 4 2 9 9 (x 0) (x 1) i j * arm 4 10 9 13 (x 2) (x 3) k l * arm 1 6 8 10 i j k l

theorem unit_g : volume 6 7 4 = 17 ∧ ∀ w : Fin 16, unitG w = g w := by decide +kernel

end RhoFloor.Track120
