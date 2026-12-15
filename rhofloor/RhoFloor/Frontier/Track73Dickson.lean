module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination
public import RhoFloor.Frontier.Track73Annihilator
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section
namespace RhoFloor.Track73
open Module Finset
noncomputable section

variable {m r : ℕ}
abbrev Polar (m : ℕ) := Bits m →ₗ[F] Bits m →ₗ[F] F

def Polarizes (q : Bits m → F) (A : Polar m) :=
  ∀ x y, q (x+y) = q x + q y + A x y

def chi (z : F) : ℚ := if z = 0 then 1 else -1

theorem chi_add (a b : F) : chi (a+b) = chi a * chi b := by
  rcases bit01 a with rfl|rfl <;> rcases bit01 b with rfl|rfl <;> norm_num [chi,show (2 : F) = 0 by decide]
  decide

theorem cancel_character (g : Bits m → ℚ) (k : Bits m) (h : ∀ x, g (k+x) = -g x) :
    ∑ x, g x = 0 := by
  have he := Equiv.sum_comp (Equiv.addLeft k) g
  simp only [Equiv.coe_addLeft,h,sum_neg_distrib] at he
  linarith

theorem orthogonal (a : Bits m →ₗ[F] F) (h : a ≠ 0) : ∑ x, chi (a x) = 0 := by
  obtain ⟨k,hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra! hn; exact h (LinearMap.ext hn)
  apply cancel_character (fun x => chi (a x)) k
  intro x
  rw [map_add,chi_add,show chi (a k) = -1 by simp [chi,hk],neg_one_mul]

def bias (q : Bits m → F) : ℚ := (∑ x, chi (q x)) / 2^m

theorem ker_dim (A : Polar m) (h : finrank F (LinearMap.range A) = 2*r) :
    finrank F (LinearMap.ker A) = m-2*r := by
  have hr := A.finrank_range_add_finrank_ker
  rw [h,finrank_pi,Fintype.card_fin] at hr
  omega

theorem dickson_square {q : Bits m → F} {A : Polar m} (h : Polarizes q A)
    (hr : finrank F (LinearMap.range A) = 2*r) (hz : ∀ k ∈ LinearMap.ker A, q k = 0) :
    (∑ x, chi (q x))^2 = (2 : ℚ)^m * 2^(m-2*r) := by
  classical
  have inner (k : Bits m) : (∑ x, chi (q (k+x)) * chi (q x)) =
      if k ∈ LinearMap.ker A then (2:ℚ)^m else 0 := by
    have e (x) : chi (q (k+x)) * chi (q x) = chi (q k) * chi (A k x) := by
      rw [h,chi_add,chi_add]
      have hh : chi (q x)^2 = 1 := by unfold chi; split <;> norm_num
      linear_combination chi (q k) * chi (A k x) * hh
    simp_rw [e,← Finset.mul_sum]
    split
    · next hk =>
        rw [hz k hk, LinearMap.mem_ker.mp hk]
        simp [chi,Bits,F,ZMod.card]
    next hk =>
      rw [orthogonal _ (fun he => hk (LinearMap.mem_ker.mpr he)),mul_zero]
  have eq : (∑ x, chi (q x))^2 = ∑ k, ∑ x, chi (q (k+x)) * chi (q x) := by
    rw [sum_comm,sq,Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← Finset.sum_mul]
    exact congrArg (· * chi (q x)) (Equiv.sum_comp (Equiv.addRight x) (fun y => chi (q y))).symm
  rw [eq]
  simp_rw [inner]
  rw [← sum_filter]
  let K := LinearMap.ker A
  have ec : (univ.filter fun x => x ∈ K).card = Fintype.card K := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
  rw [sum_const,nsmul_eq_mul,ec,Module.card_eq_pow_finrank (K := F),ker_dim A hr]
  simp [F,ZMod.card,mul_comm]

theorem dickson {q : Bits m → F} {A : Polar m} (h : Polarizes q A)
    (hr : finrank F (LinearMap.range A) = 2*r) :
    (∀ k ∈ LinearMap.ker A, q k = 0) ∧ |bias q| * 2^r = 1 ∨
    (∃ k ∈ LinearMap.ker A, q k ≠ 0) ∧ bias q = 0 := by
  by_cases hz : ∀ k ∈ LinearMap.ker A, q k = 0
  · refine Or.inl ⟨hz,?_⟩
    have he := A.finrank_range_add_finrank_ker
    rw [hr,finrank_pi,Fintype.card_fin] at he
    have hs := dickson_square h hr hz
    apply (sq_eq_sq₀ (by positivity) (by norm_num)).mp
    rw [mul_pow,sq_abs,bias,div_pow,hs,div_mul_eq_mul_div,← pow_mul,← pow_mul,
      ← pow_add,← pow_add,show m + (m-2*r)+r*2 = m*2 by omega,div_self (by positivity),one_pow]
  push Not at hz
  refine Or.inr ⟨hz,?_⟩
  obtain ⟨k,hk,hq⟩ := hz
  have e : ∑ x, chi (q x) = 0 := by
    apply cancel_character (fun x => chi (q x)) k
    intro x
    rw [h,LinearMap.mem_ker.mp hk,LinearMap.zero_apply,add_zero,chi_add,
      show chi (q k) = -1 by simp [chi,hq],neg_one_mul]
  rw [bias,e,zero_div]

/-- Changing the linear tail can prescribe every radical restriction independently. -/
def restrict (A : Polar m) : (Bits m →ₗ[F] F) →ₗ[F] (LinearMap.ker A →ₗ[F] F) where
  toFun f := f.comp (LinearMap.ker A).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tail_codimension (A : Polar m) (hr : finrank F (LinearMap.range A) = 2*r) :
    Function.Surjective (restrict A) ∧
    finrank F (LinearMap.range (restrict A)) = m-2*r := by
  have hs : Function.Surjective (restrict A) := fun f => f.exists_extend
  refine ⟨hs,?_⟩
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_linearMap_self,ker_dim A hr]
