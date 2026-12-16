module
public import RhoFloor.Frontier.Track108Base

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

def binaryWeight (l c : Bit) : ℤ := if l = 0 then if c = 0 then 2 else 0 else 1

def unaryWeight (j : ℤ) (l : Bit) : ℤ := if l = 0 then j else 1

theorem absorb : ∀ l c a b d e : Bit, binaryWeight l c ≠ 0 →
    l*c = c ∧ (a*l+b*c)*(d*l+e*c) = a*d*l+(a*e+b*d+b*e)*c := by
  unfold binaryWeight Bit
  decide +kernel

theorem return_binary : ∀ u v : Bit,
    (∑ l : Bit, ∑ c : Bit, binaryWeight l c * signBit (u*l+v*c)) =
      2*binaryWeight v u := by
  unfold binaryWeight signBit Bit
  decide +kernel

theorem return_unary : ∀ u : Bit, (∑ l : Bit, unaryWeight 2 l * signBit (u*l)) =
    unaryWeight 3 u := by unfold unaryWeight signBit Bit; decide +kernel

theorem restore (j : ℤ) (x : Bit) : unaryWeight j x * unaryWeight j (1+x) = j := by
  have h : ∀ y : Bit, y = 0 ∨ y = 1 := by unfold Bit; decide
  rcases h x with rfl|rfl <;> simp [unaryWeight,bit_cancel]

def block (j : ℤ) (h : ℕ) : ℤ :=
  (j^4+j^2)/2 + (j^2-j^4)/2 * (-1)^(h.choose 2) +
    (if h = 0 then j^6-j^2 else 0) + (if h = 6 then 1-j^4 else 0)

theorem even_six (j : ℤ) (h : ℕ) (kind : j = 2 ∨ j = 3) (small : h ≤ 6)
    (even : h%2 = 0) : j^(6-h) = block j h := by
  rcases kind with rfl|rfl <;> interval_cases h <;> first | decide +kernel | omega

theorem five_unary (j : ℤ) (k : ℕ) (kind : j = 2 ∨ j = 3) (small : k ≤ 5) :
    j*j^(5-k) = block j (k+k%2) * j^(k%2) := by
  rw [← even_six j _ kind (by omega) (by omega),← pow_add,← pow_succ']
  congr 1
  omega

variable {X : Type} [AddCommGroup X] [Module Bit X] {f d : ℕ}

/-- The simultaneous nullspace lies in the polar radical, even for affine operands. -/
def quad (P Q : X →ₗ[Bit] Cube f) (a b : Cube f) (L : Dual Bit X) (x : X) :=
  L x + ∑ i, (P x i+a i)*(Q x i+b i)

theorem radical_shift (P Q : X →ₗ[Bit] Cube f) (a b : Cube f) (L : Dual Bit X)
    (u : (P.prod Q).ker) (x : X) :
    quad P Q a b L (x+u.val) = quad P Q a b L x + L u.val := by
  have e : (P u.val,Q u.val) = (0,0) := u.property
  obtain ⟨h,k⟩ := Prod.mk.inj e
  simp only [quad,map_add,h,k,add_zero]
  abel

theorem radical_rank [FiniteDimensional Bit X] (P Q : X →ₗ[Bit] Cube f) :
    finrank Bit X ≤ finrank Bit (P.prod Q).ker + 2*f := by
  have eq := (P.prod Q).finrank_range_add_finrank_ker
  have le := (P.prod Q).range.finrank_le
  rw [finrank_prod] at le
  rw [← eq,add_comm]
  apply Nat.add_le_add_left
  exact le.trans (by simp [Cube,two_mul])

theorem frequency_test [Fintype X] (P Q : X →ₗ[Bit] Cube f) (a b : Cube f)
    (L : Dual Bit X) (Y : X →ₗ[Bit] Cube d) (w : Dual Bit (Cube d))
    (live : (∑ x, signBit (quad P Q a b L x + w (Y x))) ≠ 0) :
    (Y.comp (P.prod Q).ker.subtype).dualMap w = -(L.comp (P.prod Q).ker.subtype) := by
  apply LinearMap.ext
  intro u
  change w (Y u.val) = -L u.val
  by_contra bad
  have ne : L u.val + w (Y u.val) ≠ 0 := fun h => bad (eq_neg_of_add_eq_zero_right h)
  have eq := Fintype.sum_equiv (Equiv.addRight u.val)
    (fun x => -signBit (quad P Q a b L x + w (Y x)))
    (fun x => signBit (quad P Q a b L x + w (Y x))) (by
      intro x
      rw [Equiv.coe_addRight,radical_shift P Q a b L u,map_add,map_add,add_add_add_comm,
        sign_sum _ (L u.val+w (Y u.val)),show signBit (L u.val+w (Y u.val)) = -1 by simp only [signBit,ite_eq_right ne],
        mul_neg_one])
  rw [sum_neg_distrib] at eq
  omega

theorem frequency_dimension [FiniteDimensional Bit X] (P Q : X →ₗ[Bit] Cube f)
    (Y : X →ₗ[Bit] Cube d) :
    finrank Bit (Y.comp (P.prod Q).ker.subtype).dualMap.ker ≤
      d - finrank Bit Y.range + 2*f := by
  let R := (P.prod Q).ker
  let T := Y.comp R.subtype
  have inj : Function.Injective (R.subtype.comp T.ker.subtype) :=
    R.subtype_injective.comp T.ker.subtype_injective
  have le : finrank Bit T.ker ≤ finrank Bit Y.ker := by
    let U : T.ker →ₗ[Bit] Y.ker := (R.subtype.comp T.ker.subtype).codRestrict _
      (fun v => v.property)
    exact LinearMap.finrank_le_finrank_of_injective (f := U) (fun _ _ h => inj (congrArg (fun z : Y.ker => z.val) h))
  have h := T.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,Subspace.dual_finrank_eq] at h
  have dim : finrank Bit (Cube d) = d := by simp [Cube]
  rw [dim] at h
  have r : finrank Bit X ≤ finrank Bit R + 2*f := radical_rank P Q
  change finrank Bit T.dualMap.ker ≤ _
  have := T.finrank_range_add_finrank_ker
  have := Y.finrank_range_add_finrank_ker
  omega

end
end RhoFloor.Track108
