module

public import RhoFloor.Frontier.Track81Dual

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Matrix Finset
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

def Dominant (R : Mat I) := ∀ i, ∑ j ∈ univ.erase i, |R i j| < R i i

private theorem entry_bound (u v x y : ℚ) (he : |u| = |v|) :
    0 ≤ |u| *x^2 + |v| *y^2 + 2*x*(u*y) := by
  rw [← he]
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu]; linarith only [mul_nonneg hu (sq_nonneg (x+y))]
  rw [abs_of_nonpos hu]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hu (sq_nonneg (x-y))]

theorem dominant_pd (R : Mat I) (hs : R.IsHermitian) (h : Dominant R) : R.PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hs,fun x hx => ?_⟩
  rw [star_trivial]
  let t (i j : I) := if i = j then 0 else |R i j|
  have he (i) : ∑ j, t i j < R i i := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [t,↓reduceIte,zero_add]
    apply lt_of_eq_of_lt _ (h i)
    exact sum_congr rfl fun j hj => ite_eq_right (Ne.symm (mem_erase.mp hj).1)
  let r (i j : I) := if i = j then R i i * (x i)^2 else 0
  have pos : 0 < ∑ i, (R i i - ∑ j, t i j) * (x i)^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact sum_pos' (fun j _ => mul_nonneg (sub_pos.mpr (he j)).le (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos (sub_pos.mpr (he i)) (sq_pos_of_ne_zero hi)⟩
  have hb (i j) : 2*r i j ≤ t i j * x i^2 + t j i * x j^2 + 2*x i*(R i j*x j) := by
    by_cases hij : i = j
    · subst j; simp [t,r]; exact le_of_eq (by ring)
    simp only [r,t,ite_eq_right hij,ite_eq_right (Ne.symm hij),mul_zero]
    apply entry_bound
    rw [hs.isSymm.apply]
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hb i j
  simp only [r, mul_ite,mul_zero,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte] at hh
  rw [sum_comm (f := fun i j => t j i * x j^2)] at hh
  simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,mul_assoc] at pos hh
  simp only [dotProduct,mulVec]
  linarith only [hh,pos]

theorem congruence_gershgorin (U R : Mat I) (hu : U.det = 1) (hr : R.IsHermitian)
    (h : Dominant (U * R * Uᵀ)) : (U * R * Uᵀ).PosDef ∧ R.PosDef := by
  have hs : (U * R * Uᵀ).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_mul_mul_conjTranspose U hr
  have hp := dominant_pd _ hs h
  have hi : IsUnit U.det := by rw [hu]; exact isUnit_one
  have hu' := (isUnit_iff_isUnit_det U).mpr hi
  refine ⟨hp,(Matrix.IsUnit.posDef_star_right_conjugate_iff hu').mp ?_⟩
  simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using hp
