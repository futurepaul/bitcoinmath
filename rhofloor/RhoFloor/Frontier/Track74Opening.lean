module

public import RhoFloor.Frontier.Track74Degree

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

abbrev Word := Fin 64
abbrev Trace := Bool × Bool × Bool × Bool

def shift (x c : Word) : Word := ((BitVec.ofFin (w := 6) x) ^^^ BitVec.ofFin c).toFin

theorem shift_cancel (x c : Word) : shift (shift x c) c = x := by
  simp only [shift, BitVec.ofFin_toFin, BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

def gates4 (x : Word) : Trace :=
  let b := x.val.testBit
  let g₁ := (true ^^ b 0 ^^ b 2 ^^ b 3 ^^ b 5) && (true ^^ b 0 ^^ b 1 ^^ b 4)
  let g₂ := (b 0 ^^ b 1) && b 3
  let g₃ := (true ^^ b 0 ^^ b 2 ^^ b 5) && (b 4 ^^ b 5 ^^ g₁ ^^ g₂)
  let g₄ := (b 3 ^^ b 5 ^^ g₁ ^^ g₂) && (b 2 ^^ b 4 ^^ b 5 ^^ g₂ ^^ g₃)
  (g₁,g₂,g₃,g₄)

def mask (g : Trace) : Word :=
  let (a,b,c,d) := g
  (BitVec.ofNat 6 (d.toNat + 2*c.toNat + 4*b.toNat + 8*a.toNat +
    16*(d ^^ a).toNat + 32*(c ^^ b).toNat)).toFin

def student (g : Trace) (y : Word) := shift y (mask g)
def MC4_KILLER_6 (x : Word) := student (gates4 x) x

def active := univ.image gates4
def targets := univ.image MC4_KILLER_6

theorem student_affine (g : Trace) (x y : Word) :
    student g (shift x y) = shift (student g x) y := by
  simp only [student,shift,BitVec.ofFin_toFin,BitVec.xor_assoc]
  rw [BitVec.xor_comm (BitVec.ofFin (w := 6) y)]

theorem branches : Fintype.card Trace = 16 ∧ active.card = 14 ∧ targets.card = 46 := by
  decide +kernel

theorem recover (w : Word) : student (gates4 w) (MC4_KILLER_6 w) = w := shift_cancel ..

theorem open_exact (y : Word) :
    y ∈ targets ↔ ∃ g ∈ active, MC4_KILLER_6 (student g y) = y := by
  constructor
  · intro h
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    exact ⟨gates4 w, mem_image_of_mem _ (mem_univ _), by rw [recover]⟩
  · rintro ⟨g,_,hg⟩
    exact mem_image.mpr ⟨_,mem_univ _,hg⟩

def openErrors := targets.filter fun y => ∀ g ∈ active, MC4_KILLER_6 (student g y) ≠ y

theorem zero_errors : openErrors.card = 0 := by
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨h,hg⟩ := mem_filter.mp hy
  obtain ⟨g,ha,he⟩ := (open_exact _).mp h
  exact hg g ha he

def wire (w : Word) (i : Fin 4) : Bool :=
  let (a,b,c,d) := gates4 w
  ![a,b,c,d] i

/-- The teacher fixes a valid witness and answers four one-bit queries.
The student's partial XOR correction is updated after each reply. -/
def rounds (y : Word) (reply : Fin 4 → Bool) : Word :=
  let r₁ := student (reply 0,false,false,false) y
  let r₂ := student (false,reply 1,false,false) r₁
  let r₃ := student (false,false,reply 2,false) r₂
  student (false,false,false,reply 3) r₃

theorem four_rounds : ∀ w, rounds (MC4_KILLER_6 w) (wire w) = w := by decide +kernel

end RhoFloor.Track74
