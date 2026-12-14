module

public import RhoFloor.Frontier.Track68Core

/-! Exact compilation, including the cyclic fixed-point case. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix

variable {n t : ℕ} {R : Type} [CommRing R]

theorem Port.difference (p : Port n t R) (x y : Fin n → R) (w z : Fin t → R) :
    p.eval x w - p.eval y z = p.inp ⬝ᵥ (x - y) + p.wire ⬝ᵥ (w - z) := by
  rw [dotProduct_sub, dotProduct_sub]
  unfold Port.eval
  ring

namespace Net

variable (C : Net n t R)

theorem mix {m : ℕ} (a b : R) (p q d : Fin m → R) :
    (fun i => a * p i + b * q i) ⬝ᵥ d = a * (p ⬝ᵥ d) + b * (q ⬝ᵥ d) := by
  simp only [dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem difference_system {x y : Fin n → R} {w z : Fin t → R}
    (hw : C.Fixed x w) (hz : C.Fixed y z)
    (A B : Fin t → R) (ha : ∀ i, A i = (C.a i).eval x w)
    (hb : ∀ i, B i = (C.b i).eval y z) :
    (1 - C.K A B) *ᵥ (w - z) = ∑ k, (x k - y k) • C.v A B k := by
  rw [sub_mulVec, one_mulVec]
  funext i
  rw [Pi.sub_apply, Pi.sub_apply, hw, hz, Finset.sum_apply]
  change _ - ((fun j => A i * (C.b i).wire j + B i * (C.a i).wire j) ⬝ᵥ (w - z)) =
    (x - y) ⬝ᵥ (fun k => A i * (C.b i).inp k + B i * (C.a i).inp k)
  rw [dotProduct_comm (x - y), mix, mix, ha, hb]
  linear_combination (C.a i).eval x w * (C.b i).difference x y w z +
    (C.b i).eval y z * (C.a i).difference x y w z

/-- No order condition is needed once the coupled core has determinant one. -/
theorem cyclic {x y : Fin n → R} {w z : Fin t → R}
    (hw : C.Fixed x w) (hz : C.Fixed y z)
    (A B : Fin t → R) (ha : ∀ i, A i = (C.a i).eval x w)
    (hb : ∀ i, B i = (C.b i).eval y z) (hd : (1 - C.K A B).det = 1) :
    ∑ k, (x k - y k) * (C.mat A B k).det = C.out.eval x w - C.out.eval y z := by
  let L := 1 - C.K A B
  let u := C.out.wire ᵥ* L⁻¹
  have hu : u ᵥ* L = C.out.wire := by
    have hL : L.det = 1 := hd
    unfold u
    rw [vecMul_vecMul, nonsing_inv_mul _ (by rw [hL]; exact isUnit_one), vecMul_one]
  have e := congrArg (fun q => u ⬝ᵥ q) (C.difference_system hw hz A B ha hb)
  rw [dotProduct_mulVec, hu, dotProduct_sum] at e
  simp only [dotProduct_smul, smul_eq_mul] at e
  simp only [mat, schur _ _ _ hd, mul_add, Finset.sum_add_distrib]
  rw [C.out.difference, dotProduct_comm C.out.inp, e]
  rfl

theorem compiled (h : C.Legal) (x y : Fin n → R) :
    ∑ k, (x k - y k) * C.psi k x y = C.eval x - C.eval y :=
  C.cyclic (C.run_fixed h x) (C.run_fixed h y) _ _ (fun _ => rfl) (fun _ => rfl)
    (C.strictK h _ _).det

theorem member (D : Net n t Bit) (h : D.Legal) : D.psi ∈ MKW D.eval := by
  intro x y
  simpa only [CharTwo.sub_eq_add] using D.compiled h x y

theorem separated (A B : Fin t → R) (k : Fin n) :
    C.mat A B k = C.mat A 0 k + (C.mat 0 B k - C.mat 0 0 k) := by
  ext (i | i) (j | j) <;> simp [mat, border, K, v] <;> ring

theorem size : Fintype.card (Unit ⊕ Fin t) = t + 1 := by simp [add_comm]

end Net
end RhoFloor.Track68
