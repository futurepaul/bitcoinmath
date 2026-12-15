module

public import RhoFloor.Frontier.Track86Gates
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

variable {I : Type}

def quadEq (X : Mat I) (o a b c : I) (y : Bool) : Prop :=
  1 + X o a - sign y * X o c - sign y * X a c = 0 ∧
  1 + X o b - sign y * X o c - sign y * X b c = 0 ∧
  1 + X o a + X o b - X a b - 2*sign y * X o c = 0

def xorEq (X : Mat I) (o a b c : I) (y : Bool) : Prop :=
  X a b = sign y * X o c ∧ X b c = sign y * X o a ∧ X c a = sign y * X o b

def UnitLower (l : I → Vec I) (level : I → ℕ) :=
  (∀ i, l i i = 1) ∧ ∀ i j, j ≠ i → level i ≤ level j → l i j = 0

variable [Fintype I] [DecidableEq I]

def ldl (l : I → Vec I) (d : Vec I) : Mat I :=
  Matrix.of l * diagonal d * (Matrix.of l)ᵀ

theorem ldl_pd (l : I → Vec I) (d : Vec I) (level : I → ℕ)
    (hl : UnitLower l level) (hd : ∀ i, 0 < d i) : (ldl l d).PosDef := by
  have hD : (diagonal d).PosDef := posDef_diagonal_iff.mpr hd
  unfold ldl
  rw [← conjTranspose_eq_transpose_of_trivial]
  apply hD.mul_mul_conjTranspose_same
  intro x y h
  by_contra hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  obtain ⟨i,hi,hm⟩ := exists_max_image (univ.filter fun i => x i ≠ y i) level
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have ht := congrFun h i
  change (∑ k, x k * l k i) = ∑ k, y k * l k i at ht
  have he : ∑ k, (x k - y k) * l k i = 0 := by
    simp only [sub_mul,sum_sub_distrib,ht,sub_self]
  rw [sum_eq_single i,hl.1,mul_one,sub_eq_zero] at he
  · exact (mem_filter.mp hi).2 he
  · intro k _ hk
    by_cases e : x k = y k
    · rw [e,sub_self,zero_mul]
    rw [hl.2 k i hk.symm (hm k (mem_filter.mpr ⟨mem_univ _,e⟩)),mul_zero]
  simp

theorem ldl_entry (l : I → Vec I) (d : Vec I) (i j : I) :
    ldl l d i j = l i ⬝ᵥ diagonal d *ᵥ l j := by
  rw [ldl,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,transpose_apply,of_apply,dotProduct,mulVec_diagonal,
    mul_assoc]

theorem ldl_single (d v : Vec I) (i : I) (c : ℚ) :
    Pi.single i c ⬝ᵥ diagonal d *ᵥ v = c*(d i * v i) := by
  rw [single_dotProduct,mulVec_diagonal]
