module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination

/-! Two-copy witnesses and the bordered Schur identity. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68

open Matrix
abbrev Bit := ZMod 2
abbrev Input (n : ℕ) := Fin n → Bit
abbrev Kernel (n : ℕ) := Fin n → Input n → Input n → Bit

variable {n t : ℕ}

def MKW (f : Input n → Bit) : Set (Kernel n) :=
  {P | ∀ x y, ∑ k, (x k + y k) * P k x y = f x + f y}

def stack (P : Kernel n) : Matrix (Input n) (Fin n × Input n) Bit :=
  of fun x j => P j.1 x j.2

def flip (x : Input n) (k : Fin n) : Input n := fun i => x i + if i = k then 1 else 0

theorem pinned {f : Input n → Bit} {P : Kernel n} (h : P ∈ MKW f)
    (x : Input n) (k : Fin n) : P k x (flip x k) = f x + f (flip x k) := by
  have e := h x (flip x k)
  rw [Finset.sum_eq_single k] at e
  · simpa only [flip, ite_true, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, one_mul] using e
  · intro j _ hj
    simp [flip, hj, CharTwo.add_self_eq_zero]
  · simp

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem bit_diff {a b : Bit} (h : a ≠ b) : a + b = 1 := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp_all

variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def border (d : R) (g v : ι → R) (L : Matrix ι ι R) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) R :=
  fromBlocks (of fun _ _ => d) (of fun _ j => g j) (of fun i _ => -v i) L

theorem schur (d : R) (g v : ι → R) {L : Matrix ι ι R} (h : L.det = 1) :
    (border d g v L).det = d + (g ᵥ* L⁻¹) ⬝ᵥ v := by
  let _ := L.invertibleOfIsUnitDet (h ▸ isUnit_one : IsUnit L.det)
  rw [border, det_fromBlocks₂₂, h, one_mul, det_unique, invOf_eq_nonsing_inv]
  simp [Matrix.mul_apply, vecMul, dotProduct, mul_comm]

theorem schur_forward (d : R) (g v z : ι → R) {L : Matrix ι ι R} (h : L.det = 1)
    (hz : L *ᵥ z = v) : (border d g v L).det = d + g ⬝ᵥ z := by
  rw [schur _ _ _ h, ← dotProduct_mulVec, ← hz, mulVec_mulVec,
    nonsing_inv_mul _ (by rw [h]; exact isUnit_one), one_mulVec]

theorem schur_backward (d : R) (g v u : ι → R) {L : Matrix ι ι R} (h : L.det = 1)
    (hu : u ᵥ* L = g) : (border d g v L).det = d + u ⬝ᵥ v := by
  rw [schur _ _ _ h, ← hu, vecMul_vecMul, mul_nonsing_inv _ (by rw [h]; exact isUnit_one),
    vecMul_one]

def Strict (K : Matrix (Fin t) (Fin t) R) : Prop := ∀ i j, i ≤ j → K i j = 0

theorem Strict.det {K : Matrix (Fin t) (Fin t) R} (h : Strict K) : (1 - K).det = 1 := by
  rw [det_of_isLowerTriangular]
  · exact Finset.prod_eq_one fun i _ => by simp [h i i le_rfl]
  · intro i j hij
    have hlt : i < j := hij
    simp [hlt.ne, h i j hlt.le]

/-- A row of XOR coefficients on inputs and AND wires. -/
structure Port (n t : ℕ) (R : Type) where
  bias : R
  inp : Fin n → R
  wire : Fin t → R

def Port.eval (p : Port n t R) (x : Fin n → R) (w : Fin t → R) :=
  p.bias + p.inp ⬝ᵥ x + p.wire ⬝ᵥ w

structure Net (n t : ℕ) (R : Type) where
  a : Fin t → Port n t R
  b : Fin t → Port n t R
  out : Port n t R

namespace Net

variable (C : Net n t R)

def Legal : Prop := ∀ i j, i ≤ j → (C.a i).wire j = 0 ∧ (C.b i).wire j = 0

def Fixed (x : Fin n → R) (w : Fin t → R) : Prop :=
  ∀ i, w i = (C.a i).eval x w * (C.b i).eval x w

/-- Forward evaluation ignores all future wires. -/
def run (x : Fin n → R) (i : Fin t) : R :=
  let w := fun j => if _ : j < i then run x j else 0
  (C.a i).eval x w * (C.b i).eval x w
termination_by i.val

theorem port_congr (p : Port n t R) (x : Fin n → R) {w v : Fin t → R}
    (h : ∀ j, p.wire j ≠ 0 → w j = v j) : p.eval x w = p.eval x v := by
  unfold Port.eval
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    by_cases e : p.wire j = 0
    · rw [e, zero_mul, zero_mul]
    · rw [h j e]

theorem run_fixed (h : C.Legal) (x : Fin n → R) : C.Fixed x (C.run x) := by
  intro i
  conv => lhs; rw [run]
  congr 1
  · apply port_congr
    intro j hj
    exact dite_eq_left (lt_of_not_ge fun he => hj (h i j he).1)
  · apply port_congr
    intro j hj
    exact dite_eq_left (lt_of_not_ge fun he => hj (h i j he).2)

theorem unique (h : C.Legal) (x : Fin n → R) (w : Fin t → R) (hw : C.Fixed x w) :
    w = C.run x := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [hw i, C.run_fixed h x i]
    congr 1
    · exact port_congr _ _ fun j hj => ih j (lt_of_not_ge fun he => hj (h i j he).1)
    · exact port_congr _ _ fun j hj => ih j (lt_of_not_ge fun he => hj (h i j he).2)

def eval (x : Fin n → R) := C.out.eval x (C.run x)

def K (A B : Fin t → R) : Matrix (Fin t) (Fin t) R :=
  of fun i j => A i * (C.b i).wire j + B i * (C.a i).wire j

def v (A B : Fin t → R) (k : Fin n) : Fin t → R :=
  fun i => A i * (C.b i).inp k + B i * (C.a i).inp k

def mat (A B : Fin t → R) (k : Fin n) :=
  border (C.out.inp k) C.out.wire (C.v A B k) (1 - C.K A B)

def left (x : Fin n → R) := fun i => (C.a i).eval x (C.run x)
def right (x : Fin n → R) := fun i => (C.b i).eval x (C.run x)

def psi (k : Fin n) (x y : Fin n → R) :=
  (C.mat (C.left x) (C.right y) k).det

theorem strictK (h : C.Legal) (A B : Fin t → R) : Strict (C.K A B) := by
  intro i j hij
  simp [K, (h i j hij).1, (h i j hij).2]

/-- Every edge respects the original depth labelling. -/
theorem depth (d : Fin t → ℕ)
    (hd : ∀ i j, (C.a i).wire j ≠ 0 ∨ (C.b i).wire j ≠ 0 → d j < d i)
    (A B : Fin t → R) (i j : Fin t) (he : C.K A B i j ≠ 0) : d j < d i := by
  apply hd
  by_contra! h
  exact he (by simp [K, h])

end Net
end RhoFloor.Track68
