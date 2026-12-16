module
public import RhoFloor.Frontier.Track114Base

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

variable {X : Type} [AddCommGroup X] [Module Bit X] {s : ℕ}

def coeff (t : Port) := weight t * signBit (t.2.1*t.2.2)

theorem gate_expansion : ∀ z a b : Bit,
    (∑ t : Port, coeff t * signBit (t.1*z+t.2.1*a+t.2.2*b)) =
      if z = a*b then 4 else 0 := by
  unfold coeff weight signBit Port Bit
  decide +kernel

variable (Z A B : Fin s → Dual Bit X) (z a b : Cube s) (L : Dual Bit X) (c : Bit)

def systemRows (t : Fin s → Port) : Dual Bit X :=
  L + ∑ i, ((t i).1 • Z i + (t i).2.1 • A i + (t i).2.2 • B i)

def amplitude (t : Fin s → Port) : ℤ :=
  (∏ i, coeff (t i)) * signBit (c + ∑ i,
    ((t i).1*z i + (t i).2.1*a i + (t i).2.2*b i))

theorem affine_expansion (x : X) :
    (∑ t : Fin s → Port, amplitude z a b c t * signBit (systemRows Z A B L t x)) =
    if ∀ i, Z i x+z i = (A i x+a i)*(B i x+b i) then signBit (L x+c)*4^s else 0 := by
  let term (i : Fin s) (t : Port) := coeff t *
    signBit (t.1*(Z i x+z i)+t.2.1*(A i x+a i)+t.2.2*(B i x+b i))
  have eq (t : Fin s → Port) : amplitude z a b c t * signBit (systemRows Z A B L t x) =
      signBit (L x+c) * ∏ i, term i (t i) := by
    unfold amplitude term
    rw [prod_mul_distrib,← phase_product,mul_assoc,← sign_sum,mul_left_comm (signBit _),
      ← sign_sum]
    congr 2
    simp only [systemRows,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,mul_add,sum_add_distrib]
    abel
  simp_rw [eq,← mul_sum]
  rw [← Fintype.prod_sum term]
  unfold term
  simp_rw [gate_expansion]
  rw [Fintype.prod_ite_zero]
  simp [mul_ite]

/-- Multiplication by 4^s clears the normalization even when v < 2s. -/
theorem system_walsh [Fintype X] (v : ℕ) (size : Fintype.card X = 2^v) :
    (∑ x, if ∀ i, Z i x+z i = (A i x+a i)*(B i x+b i) then signBit (L x+c) else 0)*4^s =
      2^v * ∑ t : Fin s → Port, if systemRows Z A B L t = 0 then amplitude z a b c t else 0 := by
  have eq := sum_congr (s₁ := univ) rfl (fun x _ => affine_expansion Z A B z a b L c x)
  rw [sum_comm] at eq
  simp_rw [← mul_sum,orthogonal,size] at eq
  rw [sum_mul]
  simp only [ite_mul,zero_mul,← eq,mul_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp [mul_comm]

variable {Y : Type} [AddCommGroup Y] [Module Bit Y]

/-- Trace rows expose the second coordinate. Its kernel contributes only raw nullity. -/
theorem joint_rank [FiniteDimensional Bit X] (R : X →ₗ[Bit] Y) (E : Cube s →ₗ[Bit] Y) :
    let J := (LinearMap.snd Bit X (Cube s)).prod (R.coprod E)
    finrank Bit J.range = s + finrank Bit R.range := by
  intro J
  have ker : J.ker = R.ker.prod (⊥ : Submodule Bit (Cube s)) := by
    ext ⟨x,y⟩
    simp [J]
    constructor <;> rintro ⟨h,e⟩ <;> simp_all
  let iso : R.ker ≃ₗ[Bit] J.ker := {
    toFun := fun u => ⟨(u.val,0), by rw [ker]; exact ⟨u.property,by simp⟩⟩
    invFun := fun v => ⟨v.val.1, (ker.le v.property).1⟩
    left_inv := by intro u; rfl
    right_inv := by
      intro v
      have h := ker.le v.property
      exact Subtype.ext (Prod.ext rfl (show v.val.2 = 0 from h.2).symm)
    map_add' := by intros; ext <;> simp
    map_smul' := by intros; ext <;> simp }
  have h := J.finrank_range_add_finrank_ker
  rw [← iso.finrank_eq,finrank_prod] at h
  simp only [Cube,finrank_pi,Fintype.card_fin] at h
  unfold J Cube
  unfold J Cube at h
  have := R.finrank_range_add_finrank_ker
  omega

theorem fiber_cancellation [Fintype X] (R : X →ₗ[Bit] Y) (f : Y → Bit)
    (x y : X) (same : R x = R y) (diff : L x ≠ L y) :
    ∑ u, signBit (f (R u) + L u) = 0 := by
  have e : L (x-y) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr diff
  have h := Fintype.sum_equiv (Equiv.addRight (x-y))
    (fun u => -signBit (f (R u)+L u)) (fun u => signBit (f (R u)+L u))
    (by intro u; simp only [Equiv.coe_addRight,map_add,show R (x-y) = 0 by
          rw [map_sub,same,sub_self],add_zero,← add_assoc,sign_sum,
          show signBit (L (x-y)) = -1 by simp only [signBit,ite_eq_right e],mul_neg_one])
  rw [sum_neg_distrib] at h
  omega

end
end RhoFloor.Track114
