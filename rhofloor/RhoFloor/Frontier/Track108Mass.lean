module
public import RhoFloor.Frontier.Track108Base
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

variable {s : ℕ} (idle : Fin s → Cube s → Bool)

def localMass (i : Fin s) (d : Cube s) : ℝ :=
  if idle i d → d i = 0 then if idle i d then 2 else 1 else 0

theorem triangular_mass (tri : ∀ i d e, (∀ j < i, d j = e j) → idle i d = idle i e)
    (I : Finset (Fin s)) : (∑ d, ∏ i ∈ I, localMass idle i d) = 2^s := by
  induction I using Finset.induction_on_max with
  | empty => simp [Cube,Bit,ZMod.card]
  | insert i I lt ih =>
    have ne : i ∉ I := fun h => (lt i h).false
    let U : Cube s := Pi.single i 1
    let g := fun d => ∏ k ∈ I, localMass idle k d
    let f := fun d => localMass idle i d * g d
    have stable (d : Cube s) (j : Fin s) (h : j < i) : (d+U) j = d j := by
      simp [U,h.ne]
    have pair (d : Cube s) : f d + f (d+U) = 2*g d := by
      have h : g (d+U) = g d := by
        apply prod_congr rfl
        intro j hj
        rw [localMass,localMass,tri j _ d (fun k hk => stable d k (hk.trans (lt j hj))),
          stable d j (lt j hj)]
      unfold f
      rw [h,← add_mul]
      congr 1
      rw [localMass,localMass,tri i (d+U) d (stable d),
        show (d+U) i = d i+1 by simp [U]]
      have bits : ∀ a : Bit, a = 0 ∨ a = 1 := by unfold Bit; decide
      cases idle i d <;> rcases bits (d i) with e|e <;> simp [e,bit_cancel] <;> norm_num
    have eq := sum_congr (s₁ := univ) rfl (fun d _ => pair d)
    rw [sum_add_distrib,← mul_sum,show (∑ d, f (d+U)) = ∑ d, f d from
      Equiv.sum_comp (Equiv.addRight U) f,show (∑ d, g d) = 2^s from ih] at eq
    simp_rw [prod_insert ne]
    change (∑ d, f d) = _
    linarith

theorem prefix_mass (tri : ∀ i d e, (∀ j < i, d j = e j) → idle i d = idle i e)
    (I : Finset (Fin s)) :
    (∑ d : Cube s with ∀ i ∈ I, idle i d → d i = 0,
      (2:ℝ)^#{i ∈ I | idle i d}) = 2^s := by
  rw [← triangular_mass idle tri I,sum_filter]
  apply sum_congr rfl
  intro d _
  unfold localMass
  rw [prod_ite_zero,← prod_filter (fun i => idle i d = true) (fun _ => (2:ℝ)),prod_const]
  split <;> simp_all

theorem full_mass (tri : ∀ i d e, (∀ j < i, d j = e j) → idle i d = idle i e) :
    (∑ d : Cube s with ∀ i, idle i d → d i = 0,
      (2:ℝ)^#{i | idle i d}) = 2^s := by simpa using prefix_mass idle tri univ

theorem prefix_cauchy {X : Type} (D : Finset X) (u : X → ℝ) :
    (D.card : ℝ)^2 ≤ (∑ d ∈ D, (2:ℝ)^u d)*(∑ d ∈ D, (2:ℝ)^(-u d)) := by
  have eq (x : ℝ) : ((2:ℝ)^(x/2))^2 = (2:ℝ)^x := by
    rw [sq,← Real.rpow_add (by norm_num),show x/2+x/2 = x by ring]
  have h := sum_mul_sq_le_sq_mul_sq D (fun d => (2:ℝ)^(u d/2))
    (fun d => (2:ℝ)^(-u d/2))
  have one (x : ℝ) : (2:ℝ)^(x/2)*2^(-x/2) = 1 := by
    rw [← Real.rpow_add (by norm_num),show x/2+ -x/2 = 0 by ring,Real.rpow_zero]
  simpa only [eq,one,sum_const,nsmul_eq_mul,mul_one] using h

theorem holder_cost {X : Type} (D : Finset X) (u : X → ℝ) (width : ℝ)
    (mass : ∑ d ∈ D, (2:ℝ)^u d ≤ 2^width) :
    ∑ d ∈ D, (2:ℝ)^(23*u d/24) ≤ ((2:ℝ)^width)^((47:ℝ)/48) *
      (∑ d ∈ D, (2:ℝ)^(-u d))^((1:ℝ)/48) := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg D
    (f := fun d => (2:ℝ)^(47*u d/48)) (g := fun d => (2:ℝ)^(-u d/48))
    (p := 48/47) (q := 48) (by rw [Real.holderConjugate_iff]; norm_num)
    (by intros; positivity) (by intros; positivity)
  have a (x : ℝ) : 47*x/48 + -x/48 = 23*x/24 := by ring
  have b (x : ℝ) : 47*x/48*(48/47) = x := by ring
  have c (x : ℝ) : -x/48*48 = -x := by ring
  simp only [← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    a,b,c,show (1:ℝ)/(48/47) = 47/48 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) mass
    (by norm_num)) (by positivity))

end
end RhoFloor.Track108
