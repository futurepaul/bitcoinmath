module

public import RhoFloor.Frontier.Track88Joins
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.NoncommRing

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

variable {b n k : ℕ}

theorem enforce_dense {X : Type} [Fintype X] (D : X → Cube b) (G : Cube b → X → ℝ) :
    (2:ℝ)^b * ∑ x, G (D x) x =
      ∑ z, ∑ a, chi a z * ∑ x, chi a (D x) * G z x := by
  simp_rw [mul_sum,← mul_assoc]
  have step (z : Cube b) : (∑ a, ∑ x, chi a z * chi a (D x) * G z x) =
      ∑ x, (if z = D x then (2:ℝ)^b else 0) * G z x := by
    rw [sum_comm]
    simp [← sum_mul,chi_kernel]
  simp_rw [step]
  rw [sum_comm]
  simp [ite_mul]

theorem split_walsh {S Y : Type} [AddCommMonoid S] [DecidableEq S] [Fintype Y]
    (L : Cube k → S) (R : Y → S) (P : Cube k → F) (Q : Y → F)
    (B : Y → Cube k) (G : S → ℝ) :
    (∑ y, ∑ u, sign (P u + dot (B y) u + Q y) * G (L u + R y)) =
    ∑ y, sign (Q y) * ∑ t ∈ univ.image L,
      (∑ u, (if L u = t then sign (P u) else 0) * chi (B y) u) * G (t + R y) := by
  apply sum_congr rfl
  intro y _
  simp_rw [sum_mul]
  rw [sum_comm (s := univ.image L),mul_sum]
  apply sum_congr rfl
  intro u _
  simp [ite_mul,chi,sign_add]
  ring

theorem cyclic_trace {I : Type} [Fintype I] [DecidableEq I] (H : ℤ)
    (a b c : I → I → ℤ) (u v w : I → I → ℕ) :
    let A : Matrix I I ℤ := Matrix.of fun i j => a i j * H ^ u i j
    let B : Matrix I I ℤ := Matrix.of fun j k => b j k * H ^ v j k
    let C : Matrix I I ℤ := Matrix.of fun k i => c k i * H ^ w k i
    (A * B * C).trace = ∑ i, ∑ k, ∑ j, a i j * b j k * c k i * H^(u i j + v j k + w k i) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply,sum_mul,pow_add]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem centered_digit (a q H : ℤ) (ha : -H ≤ 2*a) (hb : 2*a < H) :
    (a + H*q + H/2) % H - H/2 = a := by
  rw [add_right_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem strassen {R : Type} [Ring R] (a b c d e f g h : R) :
    let p := (a+d)*(e+h)
    let q := (c+d)*e
    let r := a*(f-h)
    let s := d*(g-e)
    let t := (a+b)*h
    let u := (c-a)*(e+f)
    let v := (b-d)*(g+h)
    p+s-t+v = a*e+b*g ∧ r+t = a*f+b*h ∧ q+s = c*e+d*g ∧ p-q+r+u = c*f+d*h := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> noncomm_ring

theorem exponent_certificate :
    (7:ℕ)^125 < 2^351 ∧ (351/125:ℚ)/3 + 6/100 = 996/1000 := by
  constructor
  · rw [show 351 = 175+176 by rfl,pow_add]; decide
  · norm_num

theorem projection_degree {Q : Cube n → F} (hq : Deg 2 Q) {r : Cube k → Cube n}
    (hr : Aff r) : Deg 2 (Q ∘ r) := hq.comp hr

theorem identity_witness (n : ℕ) (r s : Cube n → Cube n) :
    ∃ f : Cube n → F, ∀ d, Deg d (fun x => Prod.fst (f x, f (r x), f (s x))) → n ≤ d := by
  refine ⟨fun x => if x = 0 then 1 else 0,?_⟩
  intro d hd
  by_contra! lt
  have hz := parity_zero hd lt
  simp at hz

end RhoFloor.Track88
