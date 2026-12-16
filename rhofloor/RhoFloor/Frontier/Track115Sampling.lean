module
public import RhoFloor.Frontier.Track114
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]

theorem avg_mono (f g : X → ℝ) (le : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => le x) (by positivity)

theorem avg_square [Nonempty X] (f : X → ℝ) : (avg f)^2 ≤ avg (fun i => f i^2) := by
  have h := sum_nonneg (s := univ) (f := fun i => (f i-avg f)^2) (fun i _ => sq_nonneg _)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,
    card_univ,nsmul_eq_mul] at h
  have e : (∑ i, f i) = avg f * Fintype.card X := by
    unfold avg
    rw [div_mul_cancel₀ _ (by positivity)]
  rw [e] at h
  apply (le_div_iff₀ (by positivity : 0 < (Fintype.card X:ℝ))).mpr
  nlinarith

theorem dyadic_jensen [Nonempty X] (f : X → ℝ) (k : ℕ) :
    avg f ^ (2^k) ≤ avg (fun i => f i ^ (2^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simpa using avg_square f
    | succ k =>
      have pos : 0 ≤ avg f ^ (2^(k+1)) := by rw [pow_succ,pow_mul]; positivity
      simp only [pow_succ 2 (k+1),pow_mul]
      exact (pow_le_pow_left₀ pos ih 2).trans (avg_square _)

variable {V : Type} [AddCommGroup V] [Module Bit V]

def signMean [Fintype V] (p : V → Bit) := avg fun x => (signBit (p x) : ℝ)

omit [Module Bit V] in
theorem square_difference [Fintype V] (p : V → Bit) :
    signMean p ^ 2 = avg fun h => signMean (derivBit p h) := by
  have eq (x : V) : (∑ h, (signBit (derivBit p h x):ℝ)) =
      (∑ y, (signBit (p y):ℝ))*signBit (p x) := by
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun y => (signBit (p y):ℝ)),sum_mul]
    simp [derivBit,sub_eq_add_neg,CharTwo.neg_eq,sign_sum]
  unfold signMean avg
  rw [← sum_div,sum_comm]
  simp_rw [eq,← mul_sum]
  ring

def cubeSum {k : ℕ} (p : V → Bit) (h : Fin k → V) (x : V) : Bit :=
  ∑ y : Cube k, p (x+∑ i, y i • h i)

theorem cube_step {k : ℕ} (p : V → Bit) (v : V) (h : Fin k → V) :
    cubeSum p (Fin.cons v h) = cubeSum (derivBit p v) h := by
  funext x
  let C := Fin.consEquiv (n := k) (fun _ => Bit)
  unfold cubeSum
  rw [← Equiv.sum_comp C,Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro y _
  rw [sum_bits]
  simp only [C,Fin.consEquiv,Equiv.coe_fn_mk,Fin.sum_univ_succ,Fin.cons_zero,
    Fin.cons_succ,zero_smul,one_smul,zero_add,derivBit,sub_eq_add_neg,CharTwo.neg_eq]
  rw [add_comm (p _),add_comm v,add_assoc]

theorem differences [Fintype V] (p : V → Bit) (k : ℕ) :
    signMean p ^ (2^k) ≤ avg (fun h : Fin k → V => signMean (cubeSum p h)) := by
  induction k generalizing p with
  | zero => simp [avg,cubeSum,signMean]
  | succ k ih =>
    rw [pow_succ',pow_mul,square_difference]
    refine (dyadic_jensen _ k).trans ((avg_mono _ _ (fun v => ih (derivBit p v))).trans ?_)
    let C := Fin.consEquiv (n := k) (fun _ => V)
    unfold avg
    rw [← Equiv.sum_comp C (fun h => signMean (cubeSum p h)),Fintype.sum_prod_type,
      ← Fintype.card_congr C,Fintype.card_prod,Nat.cast_mul]
    simp only [C,Fin.consEquiv,Equiv.coe_fn_mk,cube_step,← sum_div]
    exact le_of_eq (by ring)

theorem disappears {k d : ℕ} (q : V → Bit) (deg : Degree d q) (lt : d < k)
    (h : Fin k → V) (x : V) : cubeSum q h x = 0 := by
  simp only [cubeSum,add_comm x]
  exact cube_parity k d (fun y => ∑ i, y i • h i)
    (by intros; simp [add_smul,sum_add_distrib]) _ (degree_shift _ q deg x) lt

theorem lower_degree {k d : ℕ} [Fintype V] (p q : V → Bit)
    (deg : Degree d q) (lt : d < k) :
    signMean (p+q) ^ (2^k) ≤ avg (fun h : Fin k → V => signMean (cubeSum p h)) := by
  have e (h : Fin k → V) : cubeSum (p+q) h = cubeSum p h := by
    funext x
    have z := disappears q deg lt h x
    simp only [cubeSum,Pi.add_apply,sum_add_distrib] at z ⊢
    rw [z,add_zero]
  simpa only [e] using differences (p+q) k

def monomial {k : ℕ} (y : Cube k) := ∏ i, y i

theorem determinant_test {k : ℕ} (A : Cube k →ₗ[Bit] Cube k) (x : Cube k) :
    (∑ y, monomial (x+A y)) = if Function.Injective A then 1 else 0 := by
  split
  · rename_i inj
    let e := Equiv.ofBijective A (Finite.injective_iff_bijective.mp inj)
    rw [show (∑ y, monomial (x+A y)) = ∑ y : Cube k, monomial y from
      Equiv.sum_comp (e.trans (Equiv.addLeft x)) monomial]
    rw [sum_eq_single 1]
    · simp [monomial]
    · intro y _ ne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      exact prod_eq_zero (mem_univ i)
        ((show ∀ b : Bit, b ≠ 1 → b = 0 by unfold Bit; decide) _ hi)
    simp
  rename_i fail
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨a,b,e,ne⟩ := fail
  let v := a-b
  have null : A v = 0 := by rw [show v = a-b from rfl,map_sub,e,sub_self]
  refine sum_involution (fun y _ => y+v) ?_ ?_ (by simp) ?_
  · intro y _
    simp [map_add,null,bit_cancel]
  · intro y _ _
    exact fun h => ne (sub_eq_zero.mp (add_eq_left.mp h))
  intro y _
  simp [add_assoc,show v+v = 0 by ext; simp [bit_cancel]]

theorem determinant_count (k : ℕ) :
    Nat.card {h : Fin k → Cube k // LinearIndependent Bit h} =
      ∏ i : Fin k, (2^k-2^i.val : ℕ) := by
  simpa [Cube,Bit,ZMod.card] using card_linearIndependent (K := Bit) (V := Cube k)
    (show k ≤ finrank Bit (Cube k) by simp [Cube])

end
end RhoFloor.Track115
