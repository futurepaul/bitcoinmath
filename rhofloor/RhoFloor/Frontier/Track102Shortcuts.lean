module
public import RhoFloor.Frontier.Track102Means

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Finset
open scoped BigOperators

abbrev Pair := Bit × Bit
abbrev Triple := Bit × Bit × Bit

def pairChar (a x : Pair) := χ (a.1*x.1 + a.2*x.2)
def bentSign (x : Pair) := χ (x.1*x.2)

theorem bent_cell (a : Pair) :
    (∑ x : Pair, bentSign x * pairChar a x) = 2 * χ (a.1*a.2) := by
  have h : ∀ a b : Bit, (∑ x : Pair, phase (x.1*x.2) * phase (a*x.1+b*x.2)) =
      2 * phase (a*b) := by decide
  simpa [bentSign,pairChar,χ,Int.cast_sum] using congrArg (fun z : ℤ => (z:ℝ)) (h a.1 a.2)

theorem bent_spectrum (m : ℕ) (a : Fin m → Pair) :
    |∑ x : Fin m → Pair, (∏ i, bentSign (x i)) * ∏ i, pairChar (a i) (x i)| = (2:ℝ)^m ∧
    (Fintype.card (Fin m → Pair):ℝ) = (2^m:ℝ)^2 := by
  constructor
  · simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => bentSign x * pairChar (a i) x)]
    simp [bent_cell,abs_prod,abs_mul,(sign_unit _).1]
  have e : Fintype.card Pair = 4 := by decide
  rw [Fintype.card_fun,Fintype.card_fin,e,← pow_mul,mul_comm,pow_mul]
  norm_num

theorem bent_conditioned {A : Type} [Fintype A] (s c : A → ℝ) (m : ℕ)
    (unit : ∀ x, s x ^ 2 = 1) (size : (Fintype.card A:ℝ) = (2^m:ℝ)^2)
    (mass : ∑ x, s x = 2^m) (nontrivial : ∑ x, c x = 0)
    (flat : |∑ x, s x*c x| = 2^m) :
    let w := fun x => (1+s x)/2
    |(∑ x, w x*c x)/(∑ x, w x)| = 1/(2^m+1) ∧
      (∑ x, w x*s x)/(∑ x, w x) = 1 := by
  intro w
  have total : ∑ x, w x = (2^m*(2^m+1):ℝ)/2 := by
    unfold w
    rw [← sum_div,sum_add_distrib,mass,sum_const,card_univ,nsmul_eq_mul,size]
    ring
  constructor
  · have e : ∑ x, w x*c x = (∑ x, s x*c x)/2 := by
      simp only [w,div_mul_eq_mul_div,add_mul,one_mul,← sum_div,sum_add_distrib,nontrivial,zero_add]
    rw [e,total,abs_div,abs_div,flat,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by positivity)]
    field_simp
  have e (x : A) : w x*s x = w x := by unfold w; nlinarith [unit x]
  simp only [e,total]
  exact div_self (by positivity)

def cubic (x : Triple) : Bit := x.1*x.2.1*x.2.2

def det3 (u v w : Triple) : Bit :=
  u.1*(v.2.1*w.2.2-v.2.2*w.2.1) - u.2.1*(v.1*w.2.2-v.2.2*w.1) +
    u.2.2*(v.1*w.2.1-v.2.1*w.1)

theorem third_difference (x u v w : Triple) :
    derivBit (derivBit (derivBit cubic u) v) w x = det3 u v w := by
  simp only [derivBit,cubic,Prod.fst_add,Prod.snd_add]
  have e : u.1*(v.2.1*w.2.2+v.2.2*w.2.1) + u.2.1*(v.1*w.2.2+v.2.2*w.1) +
      u.2.2*(v.1*w.2.1+v.2.1*w.1) = det3 u v w := by
    simp only [det3,sub_eq_add_neg,CharTwo.neg_eq]
  rw [← e]
  ring

theorem cubic_average :
    ∑ z : Triple × Triple × Triple, phase (det3 z.1 z.2.1 z.2.2) = 176 := by
  decide +kernel

theorem gowers_eighth (m : ℕ) (x : Fin m → Triple) :
    (𝔼 z : Fin m → Triple × Triple × Triple, ∏ i,
      χ (derivBit (derivBit (derivBit cubic (z i).1) (z i).2.1) (z i).2.2 (x i))) =
      (11/32:ℝ)^m := by
  have size : Fintype.card (Triple × Triple × Triple) = 512 := by norm_num [Triple,Bit,ZMod.card]
  simp only [third_difference]
  rw [Fintype.expect_eq_sum_div_card,
    tensor_mean m (fun _ (z : Triple × Triple × Triple) => χ (det3 z.1 z.2.1 z.2.2))]
  simp only [χ,← Int.cast_sum,cubic_average,size,prod_const,card_univ,Fintype.card_fin]
  norm_num

def modPhase (a x : Bit) : ℂ :=
  (if x = 0 then 1 else Complex.I) * χ (a*x)

theorem modular_spectrum (m : ℕ) (a : Fin m → Bit) :
    Complex.normSq ((∑ x : Cube m, ∏ i, modPhase (a i) (x i)) / Fintype.card (Cube m)) =
      (1/2:ℝ)^m := by
  have step (b : Bit) : Complex.normSq ((∑ x, modPhase b x) / (Fintype.card Bit:ℂ)) = 1/2 := by
    have bits : (univ : Finset Bit) = {0,1} := by decide
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) b with rfl | rfl <;>
      norm_num [bits,modPhase,χ,phase,show Fintype.card Bit = 2 by decide,
        Complex.normSq_apply,Complex.div_re,Complex.div_im]
  rw [tensor_mean m (fun i => modPhase (a i)),map_prod]
  simp only [step,prod_const,card_univ,Fintype.card_fin]

end RhoFloor.Track102
