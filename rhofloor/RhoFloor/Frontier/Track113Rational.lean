module
public import RhoFloor.Frontier.Track113Width
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section
noncomputable section
namespace RhoFloor.Track113
open Finset Real Matrix Filter Topology
open scoped Classical

-- Closed halfspaces, active constraints and the projection argument
-- from Track 106, specialized below to the common path functional.
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

omit [Fintype I] in
theorem disable_zeros (s : Finset I) (a : I → ℝ) :
    (∏ i ∈ s, a i) = if ∃ i ∈ s, a i = 0 then 0 else ∏ i ∈ s, a i := by
  split
  · exact prod_eq_zero_iff.mpr ‹_›
  rfl

theorem minimum_point (S : Set (I → ℝ)) (closed : IsClosed S) (ne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, x ⬝ᵥ x ≤ y ⬝ᵥ y := by
  obtain ⟨z,hz⟩ := ne
  let b : I → ℝ := fun _ => √(z ⬝ᵥ z)
  have inside (v : I → ℝ) (h : v ⬝ᵥ v ≤ z ⬝ᵥ z) : v ∈ Set.Icc (-b) b := by
    have r (i : I) : |v i| ≤ √(z ⬝ᵥ z) := by
      rw [le_sqrt (abs_nonneg _) (le_trans (sum_nonneg fun i _ => mul_self_nonneg (v i)) h),sq_abs,pow_two]
      exact (single_le_sum (f := fun j => v j*v j) (fun j _ => mul_self_nonneg _) (mem_univ i)).trans h
    exact ⟨fun i => (abs_le.mp (r i)).1, fun i => (abs_le.mp (r i)).2⟩
  obtain ⟨x,hx,hmin⟩ := (isCompact_Icc.inter_right closed).exists_isMinOn
    ⟨z,inside z le_rfl,hz⟩ (f := fun v => v ⬝ᵥ v) (by unfold dotProduct; fun_prop)
  refine ⟨x,hx.2,fun y hy => ?_⟩
  rcases le_total (y ⬝ᵥ y) (z ⬝ᵥ z) with a|a
  · exact hmin ⟨inside _ a,hy⟩
  exact (hmin ⟨inside z le_rfl,hz⟩).trans a

-- For inactive rows a sufficiently small common step preserves feasibility.
theorem active_step (B : K → I → ℝ) (d : K → ℝ) (x v : I → ℝ)
    (feasible : ∀ i, B i ⬝ᵥ x ≤ d i) (active : ∀ i, B i ⬝ᵥ x = d i → B i ⬝ᵥ v = 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i, B i ⬝ᵥ (x - t • v) ≤ d i := by
  have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, B i ⬝ᵥ (x - t • v) ≤ d i := by
    rw [eventually_all]
    intro i
    rcases (feasible i).eq_or_lt with h|h
    · exact Eventually.of_forall fun t => by rw [dotProduct_sub,dotProduct_smul,active i h,smul_zero,sub_zero,h]
    have cont : Continuous (fun t : ℝ => B i ⬝ᵥ (x - t • v)) := by unfold dotProduct; fun_prop
    exact (cont.continuousAt.eventually (gt_mem_nhds (show (fun t : ℝ => B i ⬝ᵥ (x-t • v)) 0 < d i
      by simpa using h))).mono fun _ ht => le_of_lt ht
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have lt : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := gt_mem_nhds (by norm_num)
  exact (pos.and ((lt.and small).filter_mono nhdsWithin_le_nhds)).exists

-- A spans the active rows. The Gram solution has the same active evaluations.
theorem gram_projection (A : Matrix J I ℝ) (x : I → ℝ) (y : J → ℝ)
    (solve : (A*Aᵀ) *ᵥ y = A *ᵥ x)
    (minimal : ∀ v, A *ᵥ v = 0 → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      x ⬝ᵥ x ≤ (x - t • v) ⬝ᵥ (x - t • v)) :
    x = Aᵀ *ᵥ y := by
  let v := x - Aᵀ *ᵥ y
  have h : A *ᵥ v = 0 := by rw [show v = _ from rfl,mulVec_sub,mulVec_mulVec,solve,sub_self]
  have orth : v ⬝ᵥ Aᵀ *ᵥ y = 0 := by rw [dotProduct_transpose_mulVec,h,dotProduct_zero]
  have u : v ⬝ᵥ x = v ⬝ᵥ v := by
    conv => rhs; rhs; unfold v
    rw [dotProduct_sub,orth,sub_zero]
  obtain ⟨t,ht,ht',e⟩ := minimal v h
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    dotProduct_smul,smul_dotProduct,dotProduct_comm x v,u] at e
  simp only [smul_eq_mul] at e
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  change v ⬝ᵥ v = 0
  have nn : 0 ≤ v ⬝ᵥ v := sum_nonneg fun i _ => mul_self_nonneg _
  by_contra ne
  have q := mul_pos (mul_pos ht (show 0 < 2-t by linarith)) (lt_of_le_of_ne nn (Ne.symm ne))
  linarith

theorem gram_functional [DecidableEq J] (B : K → I → ℝ) (d : K → ℝ)
    (A : Matrix J I ℝ) (x : I → ℝ)
    (feas : ∀ i, B i ⬝ᵥ x ≤ d i)
    (m : ∀ z : I → ℝ, (∀ i, B i ⬝ᵥ z ≤ d i) → x ⬝ᵥ x ≤ z ⬝ᵥ z)
    (span : ∀ v, A *ᵥ v = 0 → ∀ i, B i ⬝ᵥ x = d i → B i ⬝ᵥ v = 0)
    (inv : IsUnit (A*Aᵀ).det) :
    x = Aᵀ *ᵥ ((A*Aᵀ)⁻¹ *ᵥ (A *ᵥ x)) := by
  apply gram_projection
  · rw [mulVec_mulVec,mul_nonsing_inv _ inv,one_mulVec]
  intro v ker
  obtain ⟨t,a,b,h⟩ := active_step B d x v feas (span v ker)
  exact ⟨t,a,b,m _ h⟩

theorem solve_types [DecidableEq I] (A : Matrix I I ℤ) (b : I → ℤ)
    (x : I → ℝ) (d : A.det ≠ 0)
    (inj : Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVec)
    (sol : (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = fun i => (b i : ℝ)) :
    ∀ i, x i = (((cramer A b i : ℚ) / (A.det : ℚ)) : ℝ) := by
  let M := A.map (Int.cast : ℤ → ℝ)
  have e : M *ᵥ (fun i => (cramer A b i : ℝ)) = M *ᵥ ((A.det : ℝ) • x) := by
    rw [mulVec_smul,show M *ᵥ x = _ from sol]
    funext i
    have u := congrFun (mulVec_cramer A b) i
    simp only [M,mulVec,dotProduct,map_apply,Pi.smul_apply,smul_eq_mul] at u ⊢
    exact_mod_cast u
  intro i
  have h := congrFun (inj e) i
  simp only [Pi.smul_apply,smul_eq_mul] at h
  rw [Rat.cast_intCast,Rat.cast_intCast]
  rw [h,mul_div_cancel_left₀ _ (by exact_mod_cast d)]

theorem functional_sum (v : J → I → ℚ) (u : I → ℚ) (i : I)
    (norm : u i = 1) (sum : ∑ j, v j = Pi.single i 1) (pos : ∀ j, 0 ≤ v j ⬝ᵥ u) :
    (∀ j, 0 ≤ v j ⬝ᵥ u) ∧ (∑ j, v j ⬝ᵥ u) = 1 := by
  refine ⟨pos,?_⟩
  rw [← sum_dotProduct,sum,single_dotProduct,one_mul,norm]

theorem polynomial_bits (n H bits : ℕ) (hb : H ≤ 2^bits) :
    n.factorial * H^n ≤ 2^(n*n+bits*n) := by
  rw [pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    (Nat.pow_le_pow_left hb _)

theorem lattice_index [DecidableEq I] (A : Matrix I I ℤ) (bit : ∀ i j, |A i j| ≤ 1)
    (ne : A.det ≠ 0) :
    1 ≤ |A.det| ∧ |A.det| ≤ (Fintype.card I).factorial ∧
    ∀ b, ∃ z, A *ᵥ z = A.det • b := by
  have h := integer_cramer A 0 1 bit (by simp)
  exact ⟨by have := abs_pos.mpr ne; omega,by simpa using h.2.1,fun b => ⟨_,mulVec_cramer _ _⟩⟩

-- Recursively apply this division lemma on the kernel of the first coordinate.
theorem triangular_pivot (L : AddSubgroup ℤ) (d : ℤ) (pos : 0 < d) (hd : d ∈ L) :
    ∃ p ∈ L, 0 < p ∧ p ≤ d ∧ ∀ x ∈ L, ∃ a : ℤ, x = a*p := by
  have ne : ∃ n : ℕ, 0 < n ∧ (n:ℤ) ∈ L :=
    ⟨d.toNat,by omega,by rwa [Int.toNat_of_nonneg pos.le]⟩
  let p : ℤ := Nat.find ne
  have hp : 0 < p := by unfold p; exact_mod_cast (Nat.find_spec ne).1
  have hm : p ∈ L := (Nat.find_spec ne).2
  have least (x : ℤ) (hx : x ∈ L) (h : 0 < x) : p ≤ x := by
    have u := Nat.find_min' ne (m := x.toNat) ⟨by omega,by rwa [Int.toNat_of_nonneg h.le]⟩
    unfold p; omega
  refine ⟨p,hm,hp,least d hd pos,fun x hx => ?_⟩
  have r : x%p ∈ L := by
    rw [Int.emod_def]
    exact L.sub_mem hx (by rw [mul_comm]; exact L.zsmul_mem hm _)
  have small := Int.emod_lt_of_pos x hp
  have z := Int.emod_nonneg x hp.ne'
  have eq : x%p = 0 := by
    by_contra bad
    exact small.not_ge (least _ r (by omega))
  exact ⟨x/p,by rw [mul_comm]; have := Int.emod_add_mul_ediv x p; omega⟩

theorem triangular_coordinates [DecidableEq I] (A : Matrix I I ℤ) (d : ℤ)
    (hd : 1 ≤ d) (bound : ∀ i j, |A i j| ≤ d) (ne : A.det ≠ 0)
    (z b : I → ℤ) (solve : A *ᵥ z = b) (bits : ∀ i, |b i| ≤ 1) :
    ∀ i, |z i| ≤ (Fintype.card I).factorial * d^(Fintype.card I) := by
  have h := integer_cramer A b d bound (fun i => (bits i).trans hd)
  have eq : cramer A b = A.det • z := by
    apply mulVec_injective_of_det_ne_zero ne
    rw [mulVec_cramer,mulVec_smul,solve]
  intro i
  have e := h.2.2 i
  rw [eq,Pi.smul_apply,smul_eq_mul,abs_mul] at e
  exact (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ |A.det| by have := abs_pos.mpr ne; omega)).trans e

omit [Fintype I] in
theorem character_lift {G : Type} [CommGroup G] (χ : (I → ℤ) →+ Additive G)
    (basis : J → I → ℤ) (c : J → ℤ) (b : I → ℤ)
    (repr : b = ∑ j, c j • basis j) :
    (χ b).toMul = ∏ j, (χ (basis j)).toMul ^ (c j) := by
  rw [repr,map_sum]
  simp_rw [map_zsmul]
  simp

def coinFactor (p : ℝ) (b : Bool) := if b then p else 1-p

open MvPolynomial in
theorem independent_products (p : I → ℝ) (ind : AlgebraicIndependent ℚ p)
    (c : (I → Bool) → ℚ)
    (zero : ∑ x : I → Bool, (c x : ℝ)*∏ i, coinFactor (p i) (x i) = 0) :
    ∀ y, c y = 0 := by
  let W (x : I → Bool) : MvPolynomial I ℚ := ∏ i, if x i then X i else 1-X i
  let F := ∑ x : I → Bool, C (c x)*W x
  have e : aeval p F = 0 := by
    simpa [F,W,map_prod,coinFactor,apply_ite] using zero
  have z : F = 0 := (algebraicIndependent_iff_injective_aeval.mp ind) (e.trans (map_zero _).symm)
  intro y
  let a (i : I) : ℚ := if y i then 1 else 0
  have corner (x : I → Bool) : eval a (W x) = if x = y then 1 else 0 := by
    rw [show W x = _ from rfl,map_prod]
    split
    next h =>
      subst x
      exact prod_eq_one fun i _ => by cases t : y i <;> simp [a,t]
    next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      apply prod_eq_zero (mem_univ i)
      cases t : x i <;> cases s : y i <;> simp_all [a]
  have u := congrArg (eval a) z
  simpa [F,corner] using u

end RhoFloor.Track113
