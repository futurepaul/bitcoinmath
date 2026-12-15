module

public import RhoFloor.Frontier.Track70Sharp

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace BinaryField
variable {F : Type} [Field F] [Fintype F] [Algebra Bit F]

def psi (x : F) := phase (Algebra.trace Bit F x)

omit [Fintype F] in
theorem psi_add (x y : F) : psi (x+y) = psi x * psi y := by
  rw [psi,map_add,phase_add]; rfl

theorem psi_square (x : F) : psi (x^2) = psi x := by
  have h := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic Bit F) x
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,show Fintype.card Bit = 2 from ZMod.card 2] at h
  rw [psi,h]; rfl

theorem psi_sum : (∑ x : F, psi x) = 0 := by
  obtain ⟨a,ha⟩ := Algebra.trace_surjective Bit F 1
  have h := Equiv.sum_comp (Equiv.addRight a) psi
  simp only [Equiv.coe_addRight,psi_add,← sum_mul,show psi a = -1 by rw [psi,ha,phase_one]] at h
  linarith

def artin (x : F) := x^2+x

omit [Fintype F] in
theorem add_square (x y : F) : (x+y)^2 = x^2 + y^2 := by
  rw [show (x+y)^2 = x^2 + y^2 + (x*y+x*y) by ring,ZModModule.add_self,add_zero]

omit [Fintype F] in
theorem roots (x y : F) : artin x = artin y ↔ x = y ∨ x = y+1 := by
  have h : ∀ u v : F, u+v = 0 ↔ u = v := fun u v => by
    constructor
    · intro e; rw [← cancel₂ u v,e,zero_add]
    · rintro rfl; exact ZModModule.add_self _
  rw [← h,show artin x + artin y = (x+y)*(x+(y+1)) by
    rw [← add_assoc,show (x+y)*(x+y+1) = (x+y)^2+(x+y) by ring,add_square]; unfold artin; ring,mul_eq_zero,h,h]

theorem artin_weight (g : F → ℚ) :
    ∑ x, g (artin x) = ∑ u, (1 + psi u) * g u := by
  classical
  let w (u : F) := ∑ x : F, if artin x = u then (1:ℚ) else 0
  have h (u : F) : w u ≤ 1 + psi u := by
    by_cases he : ∃ y, artin y = u
    · obtain ⟨y,rfl⟩ := he
      have hp : psi (artin y) = 1 := by rw [artin,psi_add,psi_square,psi,sign_mul]
      have hw : univ.filter (fun x => artin x = artin y) = {y,y+1} := by ext; simp [roots]
      simp only [w,← sum_filter,hw,hp]
      rw [sum_insert (by simp),sum_singleton]
    · push Not at he
      simp only [w,he,↓reduceIte,sum_const_zero]
      unfold psi phase
      split <;> norm_num
  have hw (u : F) : w u = 1 + psi u := by
    by_contra hn
    have ht := sum_lt_sum (s := univ) (fun x _ => h x) ⟨u,mem_univ _,lt_of_le_of_ne (h u) hn⟩
    unfold w at ht
    rw [sum_comm,sum_add_distrib,psi_sum,add_zero] at ht
    simp at ht
  simp only [← hw,w,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun u x => if artin x = u then g u else 0)]
  simp

open Classical in
def kloosterman (u : F) := ∑ x : F, if x = 0 then 0 else psi (u*x + x⁻¹)

def spectrum (a b : F) := ∑ x : F, psi ((x+a)⁻¹ + x⁻¹ + b*x)

theorem rephase {a b c : F} (hc : c^2+c = a*b) (t : F) :
    psi (b*(a*t)) = psi (c^2 * artin t) := by
  rw [show b*(a*t) = c^2*t+c*t by rw [← add_mul,hc]; ring,
    show c^2 * artin t = c^2*t+(c*t)^2 by unfold artin; ring,
    psi_add,psi_add,psi_square]

theorem kloosterman_split {a b c : F} (ha : a ≠ 0) (hc : c^2+c = a*b) :
    spectrum a b = 2 * psi a⁻¹ + kloosterman (c^2/a) + kloosterman ((c+1)^2/a) := by
  classical
  let g (u : F) := if u = 0 then psi a⁻¹ else psi ((a*u)⁻¹ + c^2*u)
  have hs (t : F) : psi ((a*t+a)⁻¹+(a*t)⁻¹+b*(a*t)) = g (artin t) := by
    rw [psi_add,rephase hc]
    by_cases hz : artin t = 0
    · have h0 : artin (0:F) = 0 := by simp [artin]
      rcases (roots t 0).mp (hz.trans h0.symm) with rfl|rfl <;>
        simp [artin,g,ZModModule.add_self,show psi (0:F) = 1 by simp [psi,phase_zero]]
    have ht : t ≠ 0 ∧ t+1 ≠ 0 := by
      rw [show artin t = t*(t+1) by unfold artin; ring] at hz
      exact mul_ne_zero_iff.mp hz
    have he : (a*t+a)⁻¹ + (a*t)⁻¹ = (a*artin t)⁻¹ := by
      rw [show a*t+a = a*(t+1) by ring,show artin t = t*(t+1) by unfold artin; ring]
      have := ht.1
      have := ht.2
      field_simp
      rw [← add_assoc,ZModModule.add_self,zero_add]
    simp only [g,hz,↓reduceIte,he,psi_add]
  rw [spectrum,← Equiv.sum_comp (Equiv.mulLeft₀ a ha)]
  simp only [show ∀ x, Equiv.mulLeft₀ a ha x = a*x from fun _ => rfl,hs]
  rw [artin_weight,kloosterman,kloosterman,
    ← Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun x => if x = 0 then 0 else psi (c^2/a*x+x⁻¹)),
    ← Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun x => if x = 0 then 0 else psi ((c+1)^2/a*x+x⁻¹))]
  conv_rhs =>
    lhs; lhs; rw [← Fintype.sum_ite_eq' (0:F) (fun _ => 2 * psi a⁻¹)]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  by_cases hu : u = 0
  · simp [hu,g,show psi (0:F) = 1 by simp [psi,phase_zero]]; norm_num
  simp only [show ∀ x, Equiv.mulLeft₀ a ha x = a*x from fun _ => rfl,mul_ne_zero ha hu,hu,g,↓reduceIte,
    show c^2/a*(a*u) = c^2*u by field_simp,
    show (c+1)^2/a*(a*u) = u + c^2*u by rw [add_square]; field_simp; ring]
  rw [add_comm (c^2*u),add_assoc u,add_comm (c^2*u),psi_add u]
  ring

end BinaryField

end
end RhoFloor.Track79
