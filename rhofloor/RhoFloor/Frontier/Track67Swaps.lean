module

public import RhoFloor.Frontier.Track67Encoding
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Two involutions, the inverse decoder and parity

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

open Equiv
variable {n r k : ℕ}
abbrev Table (n k : ℕ) := Key n k → B

namespace Layout
variable (L : Layout n r k) (T : Table n k)

def leg (u v : Fin 3) : Perm L.Address where
  toFun x := ⟨x.1,x.2.1,x.2.2.1,if T x.1 = 1 then swap u v x.2.2.2 else x.2.2.2⟩
  invFun x := ⟨x.1,x.2.1,x.2.2.1,if T x.1 = 1 then swap u v x.2.2.2 else x.2.2.2⟩
  left_inv := by rintro ⟨a,p,z,i⟩; by_cases h : T a = 1 <;> simp [h]
  right_inv := by rintro ⟨a,p,z,i⟩; by_cases h : T a = 1 <;> simp [h]

open scoped Classical in
def exchange (u v : Fin 3) : Perm (Cube n) :=
  (L.leg T u v).extendDomain (Equiv.ofInjective L.encode L.disjoint)

theorem exchange_on (u v) (x : L.Address) :
    L.exchange T u v (L.encode x) = L.encode (L.leg T u v x) := by
  classical
  exact Perm.extendDomain_apply_image _ (Equiv.ofInjective L.encode L.disjoint) x

theorem exchange_off (u v) {x} (hx : x ∉ Set.range L.encode) : L.exchange T u v x = x := by
  classical
  exact Perm.extendDomain_apply_not_subtype _ (Equiv.ofInjective L.encode L.disjoint) hx

theorem exchange_twice (u v) : L.exchange T u v * L.exchange T u v = 1 := by
  ext x j
  by_cases hx : x ∈ Set.range L.encode
  · obtain ⟨a,rfl⟩ := hx
    rw [Perm.mul_apply,exchange_on,exchange_on,Perm.one_apply]
    exact congrFun (congrArg L.encode ((L.leg T u v).left_inv a)) _
  · rw [Perm.mul_apply,exchange_off _ _ _ _ hx,exchange_off _ _ _ _ hx,Perm.one_apply]

def perm := L.exchange T 0 1 * L.exchange T 1 2
def inverse := L.exchange T 1 2 * L.exchange T 0 1

theorem inverse_eq : L.inverse T = (L.perm T)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [inverse,perm,← mul_assoc,mul_assoc (L.exchange T 1 2),exchange_twice,mul_one,exchange_twice]

def rot (b : B) (i : Fin 3) : Fin 3 := if b = 1 then swap 0 1 (swap 1 2 i) else i

theorem perm_on (a : Key n k) (p : L.Data a) (z : Salt r k) (i) :
    L.perm T (L.point a p z.val i) = L.point a p z.val (rot (T a) i) := by
  change L.perm T (L.encode ⟨a,p,z,i⟩) = _
  rw [perm,Perm.mul_apply,exchange_on,exchange_on]
  by_cases h : T a = 1 <;> simp [leg,rot,encode,h]

theorem perm_off {x} (hx : x ∉ Set.range L.encode) : L.perm T x = x := by
  rw [perm,Perm.mul_apply,exchange_off _ _ _ _ hx,exchange_off _ _ _ _ hx]

theorem even : Perm.sign (L.perm T) = 1 := by
  have hh : L.perm T ^ 3 = 1 := by
    ext x j
    rw [pow_succ,sq,Perm.mul_apply,Perm.mul_apply,Perm.one_apply]
    by_cases hx : x ∈ Set.range L.encode
    · obtain ⟨⟨a,p,z,i⟩,rfl⟩ := hx
      change L.perm T (L.perm T (L.perm T (L.point a p z.val i))) j = L.point a p z.val i j
      have h : ∀ b i, rot b (rot b (rot b i)) = i := by decide
      rw [perm_on,perm_on,perm_on,h]
    · rw [perm_off _ _ hx,perm_off _ _ hx,perm_off _ _ hx]
  have h := congrArg Perm.sign hh
  rw [map_pow,map_one] at h
  rcases Int.units_eq_one_or (Perm.sign (L.perm T)) with he|he
  · exact he
  · rw [he] at h; contradiction

def changeAt (f g : Word (Cube n)) (a : Key n k) (p : L.Data a) (z : Cube (U r k)) (i) :=
  f (L.point a p z i) * (g (L.point a p z (rot (T a) i)) + g (L.point a p z i))

theorem change_sum (f g : Word (Cube n)) :
    ∑ a, ∑ p, ∑ z : Salt r k, ∑ i, L.changeAt T f g a p z.val i =
      moment f (g ∘ L.perm T) + moment f g := by
  let h (x : Cube n) := f x * (g (L.perm T x) + g x)
  let h' (x : L.Address) := L.changeAt T f g x.1 x.2.1 x.2.2.1.val x.2.2.2
  have hs := Fintype.sum_of_injective L.encode L.disjoint h' h
    (fun x hx => by simp [h,perm_off _ _ hx]) (by
      rintro ⟨a,p,z,i⟩; simp [h',changeAt,h,encode,perm_on])
  rw [Fintype.sum_sigma] at hs
  apply Eq.trans _ (hs.trans (show ∑ j, h j = moment f (g ∘ L.perm T) + moment f g by
    simp [h,mul_add,sum_add_distrib,moment]))
  simp only [Fintype.sum_prod_type,h']
end Layout

end RhoFloor.Track67
