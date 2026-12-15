module

public import RhoFloor.Frontier.Track86Ideals

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def squareLift (v : I → ℝ) : Mat I →ₗ[ℚ] ℝ where
  toFun X := ∑ i, ∑ j, v i * v j * (X i j : ℝ)
  map_add' X Y := by simp [mul_add,sum_add_distrib]
  map_smul' q X := by
    simp only [Matrix.smul_apply,smul_eq_mul,Rat.cast_mul,RingHom.id_apply,Rat.smul_def,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

omit [DecidableEq I] in
theorem squareLift_eval (v : I → ℝ) (x : Cube I) :
    squareLift v (vecMulVec (spin x) (spin x)) = (∑ i, v i * (sign (x i):ℝ))^2 := by
  simp only [squareLift,LinearMap.coe_mk,AddHom.coe_mk,vecMulVec_apply,spin,
    Function.comp_apply,Rat.cast_mul,sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem squareLift_ldl (v : I → ℝ) (l : I → Vec I) (d : Vec I) (hd : ∀ k, 0 ≤ d k) :
    0 ≤ squareLift v (ldl l d) := by
  have he : squareLift v (ldl l d) =
      ∑ k, (d k:ℝ)*(∑ i, v i*(l i k:ℝ))^2 := by
    simp only [squareLift,LinearMap.coe_mk,AddHom.coe_mk,ldl_entry,
      dotProduct,mulVec_diagonal,Rat.cast_sum,Rat.cast_mul,sq,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring
  rw [he]
  exact sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast hd k) (sq_nonneg _)

omit [Fintype I] [DecidableEq I] in
private theorem projective (x : Cube I) (o : I) :
    let y := fun i => x i ^^ x o
    y o = false ∧ vecMulVec (spin y) (spin y) = vecMulVec (spin x) (spin x) := by
  intro y
  refine ⟨by simp [y],?_⟩
  ext i j
  simp only [vecMulVec_apply,y,spin,Function.comp_apply,spin_xor]
  linear_combination sign (x i)*sign (x j)*sign_square (x o)

/-- Affine identities on spin matrices extend to every symmetric unit-diagonal matrix. -/
theorem extend_spins (o : I) (F : Mat I →ₗ[ℚ] ℝ) (r : ℝ)
    (hf : ∀ x : Cube I, x o = false → F (vecMulVec (spin x) (spin x)) = r)
    (X : Mat I) (hs : X.IsHermitian) (hd : ∀ i, X i i = 1) : F X = r := by
  let P (x : Cube I) := vecMulVec (spin x) (spin x)
  let z : Cube I := fun _ => false
  let e (i : I) : Cube I := fun k => decide (i = k)
  let T (i j : I) := if i = j then 0 else P z - P (e i) - P (e j) + P (fun k => e i k ^^ e j k)
  have hp (x) : F (P x) = r := by
    obtain ⟨ha,hb⟩ := projective x o
    exact (congrArg F hb.symm).trans (hf _ ha)
  have ht (i j) : F (T i j) = 0 := by unfold T; split <;> simp [hp]
  have hx : X = P z + ∑ i, ∑ j, ((X i j-1)/8) • T i j := by
    ext a b
    by_cases h : a = b
    · subst b
      have hh (w : Cube I) : P w a a = 1 := by
        simp only [P,vecMulVec_apply,spin,Function.comp_apply,← sq,sign_square]
      have h0 (i j) : T i j a a = 0 := by unfold T; split <;> simp [hh]
      simp [hd,Matrix.sum_apply,h0,hh]
    have hT (i j) : T i j a b =
        (if i = a then if j = b then 4 else 0 else 0) +
        (if i = b then if j = a then 4 else 0 else 0) := by
      by_cases hij : i = j
      · subst j; simp [T]; split_ifs <;> grind
      simp only [T,ite_eq_right hij,Matrix.add_apply,Matrix.sub_apply,P,vecMulVec_apply,spin,Function.comp_apply,z,e]
      by_cases u : i = a <;> by_cases v : i = b <;> by_cases w : j = a <;> by_cases t : j = b <;>
        norm_num [u,v,w,t,h,Ne.symm h,sign] <;> grind
    simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,hT,smul_eq_mul,
      mul_add,mul_ite,mul_zero,sum_add_distrib,← ite_sum_zero,sum_ite_eq',mem_univ,↓reduceIte]
    rw [show X b a = X a b from hs.isSymm.apply _ _]
    simp [P,z,spin,sign,vecMulVec]
    ring
  rw [hx,map_add,hp,map_sum]
  simp [map_sum,ht]

/-- Any finite sum of real affine squares and arbitrary local vanishing quadratics. -/
theorem sos_barrier {J K : Type} [Fintype J] [Fintype K]
    (o : I) (l : I → Vec I) (d : Vec I)
    (hd : ∀ k, 0 ≤ d k) (hs : (ldl l d).IsHermitian) (hu : ∀ i, ldl l d i i = 1)
    (a b c : J → I) (y : J → Bool) (p : J → Fin 7 → ℝ)
    (hg : ∀ j,
      (quadEq (ldl l d) o (a j) (b j) (c j) (y j) ∧
       Vanishes (p j) (fun u v => (u && v) ^^ y j)) ∨
      (xorEq (ldl l d) o (a j) (b j) (c j) (y j) ∧
       Vanishes (p j) (fun u v => (u ^^ v) ^^ y j)))
    (v : K → I → ℝ) :
    ¬∀ x : Cube I, x o = false →
      (∑ k, (∑ i, v k i * (sign (x i):ℝ))^2) +
      (∑ j, localLift o (a j) (b j) (c j) (p j) (vecMulVec (spin x) (spin x))) = -1 := by
  intro h
  let F := (∑ k, squareLift (v k)) + ∑ j, localLift o (a j) (b j) (c j) (p j)
  have he : F (ldl l d) = -1 := by
    apply extend_spins o _ _ _ _ hs hu
    intro x hx
    simpa only [F,LinearMap.add_apply,LinearMap.sum_apply,squareLift_eval] using h x hx
  have hz (j) : localLift o (a j) (b j) (c j) (p j) (ldl l d) = 0 := by
    rcases hg j with hq|hx
    · exact full_quad _ _ _ _ _ hq.1 (hu o) hq.2
    exact full_xor _ _ _ _ _ hx.1 (hu o) hs hx.2
  simp only [F,LinearMap.add_apply,LinearMap.sum_apply,hz,sum_const_zero,add_zero] at he
  have nn := sum_nonneg (s := univ) fun k _ => squareLift_ldl (v k) l d hd
  linarith
