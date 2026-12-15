module

public import RhoFloor.Frontier.Track73Annihilator
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

/- Move the last column to the front. The prescribed subdiagonal is now
the diagonal of the lower right block. In characteristic two this column
permutation preserves the determinant. -/
def Upper {n : ℕ} (U : Matrix (Fin n) (Fin n) F) : Prop :=
  U.IsUpperTriangular ∧ ∀ i, U i i = 1

abbrev Tri (n : ℕ) := {U : Matrix (Fin n) (Fin n) F // Upper U}
abbrev RBits (n : ℕ) := Tri n × Matrix Unit (Fin n) F × Matrix (Fin n) Unit F
abbrev Border (n : ℕ) := Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) F
variable {n : ℕ}

theorem upper_det (U : Tri n) : U.val.det = 1 := by
  rw [det_of_isUpperTriangular U.property.1]
  simp [U.property.2]

private theorem upper_unit (U : Tri n) : IsUnit U.val.det := by
  rw [upper_det]; exact isUnit_one

theorem upper_mul (U V : Tri n) : Upper (U.val * V.val) := by
  refine ⟨U.property.1.mul V.property.1,fun i => ?_⟩
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · rw [U.property.2,V.property.2,one_mul]
  · intro j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · rw [U.property.1 h,zero_mul]
    rw [V.property.1 h,mul_zero]
  simp

def board (t : RBits n) (a : Matrix Unit Unit F) : Border n :=
  fromBlocks a t.2.1 t.2.2 t.1.val

def leftMask (t : RBits n) : Border n := fromBlocks 1 t.2.1 0 t.1.val
def rightMask (t : RBits n) : Border n := fromBlocks 1 0 t.2.2 1

def randomized (L : Border n) (r : RBits n) := leftMask r * L * rightMask r

def freePart (t r : RBits n) : RBits n :=
  (⟨r.1.val*t.1.val,upper_mul _ _⟩, t.2.1 + r.2.1*t.1.val,
    r.1.val*t.2.2 + (r.1.val*t.1.val)*r.2.2)

theorem random_expansion (t r : RBits n) (a : Matrix Unit Unit F) :
    randomized (board t a) r = board (freePart t r)
      (a+r.2.1*t.2.2 + (t.2.1+r.2.1*t.1.val)*r.2.2) := by
  simp [randomized,board,leftMask,rightMask,fromBlocks_multiply,freePart]

theorem free_bijective (t : RBits n) : Function.Bijective (freePart t) := by
  classical
  have : Finite (RBits n) := by unfold RBits Tri; infer_instance
  apply Finite.injective_iff_bijective.mp
  rintro ⟨U,b,c⟩ ⟨V,d,e⟩ h
  have e₁ : U.val*t.1.val = V.val*t.1.val := congrArg (fun r : RBits n => r.1.val) h
  have eq : U = V := by
    apply Subtype.ext
    simpa only [Matrix.mul_assoc,mul_nonsing_inv _ (upper_unit t.1),Matrix.mul_one] using
      congrArg (fun W => W*t.1.val⁻¹) e₁
  subst V
  have e₂ : t.2.1+b*t.1.val = t.2.1+d*t.1.val := congrArg (fun r => r.2.1) h
  have e₃ : U.val*t.2.2+(U.val*t.1.val)*c = U.val*t.2.2+(U.val*t.1.val)*e :=
    congrArg (fun r => r.2.2) h
  have eb : b = d := by
    simpa only [Matrix.mul_assoc,mul_nonsing_inv _ (upper_unit t.1),Matrix.mul_one] using
      congrArg (fun W => W*t.1.val⁻¹) (add_left_cancel e₂)
  have ec : c = e := by
    have hu : IsUnit (U.val*t.1.val).det := by rw [det_mul]; exact (upper_unit U).mul (upper_unit t.1)
    simpa only [← Matrix.mul_assoc,nonsing_inv_mul _ hu,Matrix.one_mul] using
      congrArg (fun W => (U.val*t.1.val)⁻¹*W) (add_left_cancel e₃)
  rw [eb,ec]

private theorem determine (t : RBits n) {a b : Matrix Unit Unit F}
    (h : (board t a).det = (board t b).det) : a = b := by
  let _ := invertibleOfIsUnitDet t.1.val (upper_unit t.1)
  simp only [board,det_fromBlocks₂₂,upper_det,one_mul,det_unique,Matrix.sub_apply,
    sub_left_inj] at h
  ext i j
  exact h

theorem ik02 (t : RBits n) (a : Matrix Unit Unit F) :
    Function.Injective (randomized (board t a)) ∧
    ∀ M : Border n, (∃ r, randomized (board t a) r = M) ↔
      (∃ s b, M = board s b) ∧ M.det = (board t a).det := by
  have he (r : RBits n) : (randomized (board t a) r).det = (board t a).det := by
    rw [randomized,det_mul,det_mul,leftMask,rightMask,det_fromBlocks_zero₂₁,
      det_fromBlocks_zero₁₂,upper_det,det_one,det_one,one_mul,one_mul,mul_one]
  constructor
  · intro r s h
    apply (free_bijective t).1
    rw [random_expansion,random_expansion,board,board,fromBlocks_inj] at h
    exact Prod.ext (Subtype.ext h.2.2.2) (Prod.ext h.2.1 h.2.2.1)
  intro M
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨⟨_,_,random_expansion ..⟩,he r⟩
  rintro ⟨⟨s,b,rfl⟩,hd⟩
  obtain ⟨r,rfl⟩ := (free_bijective t).2 s
  refine ⟨r,?_⟩
  have h := (he r).trans hd.symm
  rw [random_expansion] at h ⊢
  rw [determine _ h]
