module
public import RhoFloor.Frontier.Track114Holder

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

def phi : ℝ := 161804/100000
def sigma : ℝ := 1223/4000
def eps : ℝ := 73/1500
def nu : ℝ := 589/1000

theorem small_zero_rate :
    (2:ℝ)^(-(7/2)*sigma) < 47628/100000 ∧
    1+(2:ℝ)^(-(7/2)*sigma) < 2^((281:ℝ)/500) ∧
    phi < (2:ℝ)^((2777:ℝ)/4000) := by
  have e : (2:ℝ)^(-(7/2)*sigma) < 47628/100000 := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8000 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num),show -(7/2)*sigma*(↑(8000:ℕ)) = -8561 by
      norm_num [sigma],Real.rpow_neg (by norm_num),Real.rpow_ofNat,div_pow,← one_div,
      div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
      (Nat.cast_lt (α := ℝ)).mpr small_zero_powers.1
  refine ⟨e,lt_trans (b := (147628:ℝ)/100000) (by linarith) ?_,?_⟩
  · apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 500 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
      Real.rpow_ofNat,div_pow,div_lt_iff₀ (by positivity)]
    simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
      (Nat.cast_lt (α := ℝ)).mpr small_zero_powers.2.1
  unfold phi
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4000 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_ofNat,div_pow,div_lt_iff₀ (by positivity)]
  simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
    (Nat.cast_lt (α := ℝ)).mpr small_zero_powers.2.2.1

theorem common_fibers {X : Type} [DecidableEq X] (m f u size : X → ℕ) (s g : ℕ)
    (P : Finset X) (tree : MaskTree m f u size s (2^(s+g)) 0 0 0 P)
    (free : ∀ x ∈ P, 2^(u x) ≤ size x) :
    (∀ x ∈ P, u x ≤ f x + g) ∧
    (∑ x ∈ P, (rho⁻¹)^(m x)) ≤ (2:ℝ)^((s:ℝ)+2777*g/4000) ∧
    (∑ x ∈ P, (2:ℝ)^(sigma*m x)) ≤ 2^((s:ℝ)+2777*g/4000) := by
  have dim (x) (hx : x ∈ P) : u x ≤ f x + g := by
    have h := free x hx
    rw [scan_dimension m f u size tree g (by simp) x hx] at h
    exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp h
  have hp : 1 ≤ phi := by norm_num [phi]
  have pos : 0 < phi := by linarith
  have mass := scan_weight m f u size phi hp (by norm_num [phi]) tree
  simp only [weightAt,pow_zero,mul_one,div_one] at mass
  have h : (∑ x ∈ P, (rho⁻¹)^(m x)) ≤ (2:ℝ)^((s:ℝ)+2777*g/4000) := by
    rw [show 2777*(g:ℝ)/4000 = 2777/4000*g by ring,Real.rpow_add (by norm_num),
      Real.rpow_natCast,Real.rpow_mul_natCast (by norm_num)]
    refine le_trans ?_ (mul_le_mul mass (pow_le_pow_left₀ pos.le small_zero_rate.2.2.le g)
      (by positivity) (by positivity))
    rw [sum_mul]
    apply sum_le_sum
    intro x hx
    rw [show rho⁻¹ = 2/phi by norm_num [phi,rho],div_mul_eq_mul_div,le_div_iff₀ (by positivity),
      mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (dim _ hx)) (by positivity)
  refine ⟨dim,h,le_trans (sum_le_sum ?_) h⟩
  intro x _
  rw [Real.rpow_mul_natCast (by norm_num),show sigma = 1-2777/4000 by norm_num [sigma],
    Real.rpow_sub (by norm_num),Real.rpow_one,show rho⁻¹ = 2/phi by norm_num [phi,rho]]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) pos small_zero_rate.2.2.le) _

theorem rare_patterns (r M : ℕ) :
    (∑ j ∈ range (r+1), if j < M then (r.choose j:ℝ) else 0) ≤
      2^((7/2)*sigma*M+281*(r:ℝ)/500) := by
  let v := (2:ℝ)^(-(7/2)*sigma)
  have pos : 0 < v := by unfold v; positivity
  rw [Real.rpow_add (by norm_num),show 281*(r:ℝ)/500 = 281/500*r by ring,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) (281/500) r]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ 1+v by positivity) small_zero_rate.2.1.le r) (by positivity))
  rw [add_comm (1:ℝ),add_pow,mul_sum]
  apply sum_le_sum
  intro j _
  rw [one_pow,mul_one,← mul_assoc]
  split
  · rename_i hj
    apply le_mul_of_one_le_left (by positivity)
    unfold v
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
    apply Real.one_le_rpow (by norm_num)
    unfold sigma
    linarith [show (j:ℝ) ≤ M by exact_mod_cast hj.le]
  positivity

theorem prune_level {X : Type} (P : Finset X) (z : X → ℕ) (s j M g : ℕ) (depth : j ≤ s)
    (live : ∀ x ∈ P, M+j ≤ z x+s)
    (mass : ∑ x ∈ P, (2:ℝ)^(sigma*z x) ≤ 2^((j:ℝ)+2777*g/4000)) :
    (P.card : ℝ) ≤ (2:ℝ)^((s:ℝ)+2777*g/4000-sigma*M) := by
  rw [show (s:ℝ)+2777*g/4000-sigma*M =
      (j:ℝ)+2777*g/4000-((j:ℝ)-s+sigma*M) by ring,
    Real.rpow_sub (by norm_num),le_div_iff₀ (by positivity),← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum ?_) mass
  intro x hx
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold sigma
  linarith [show (M:ℝ)+j ≤ z x+s by exact_mod_cast live x hx,
    show (j:ℝ) ≤ s by exact_mod_cast depth]

def rawBill (m g : ℝ) := (1-eps)*m+nu*g

theorem two_streams (m r g : ℝ) (hg : 0 ≤ g) (low : 2*r+g ≤ m) (hr : 0 ≤ r) :
    let X := m+2777*g/4000
    let Y := r+g+r*281/500
    let t := (X-Y)/((1+7/2)*sigma)
    Y ≤ X ∧ 0 ≤ t ∧ Y+7/2*sigma*t = X-sigma*t ∧
    X-sigma*t ≤ rawBill m g ∧
    ∀ M : ℝ, t ≤ M → M ≤ t+1 →
      max (X-sigma*M) (Y+7/2*sigma*M) ≤ rawBill m g + 7/2*sigma := by
  intro X Y t
  unfold t X Y rawBill eps nu sigma
  ring_nf
  refine ⟨by linarith,by linarith,by trivial,by linarith,?_⟩
  intro M h l
  rw [max_le_iff]
  constructor <;> linarith

theorem meeting (m r g : ℝ) (hg : 0 ≤ g) :
    (m ≤ 2*r+g → m+7/9*(2777*g/4000)-73*r/750 ≤ rawBill m g) ∧
    (2*r+g = m → m+7/9*(2777*g/4000)-73*r/750 =
      (1427/1500)*m+21191/36000*g) ∧
    eps+7/9*(2777/4000) = 21191/36000 ∧ 21191/36000 < nu ∧
    (m < g → 0 ≤ r → m+7/9*(2777*g/4000)-73*r/750 ≤ rawBill m g) := by
  unfold rawBill eps nu
  refine ⟨?_,?_,by norm_num,by norm_num,?_⟩ <;> intros <;> linarith

theorem direct_bill (m r : ℝ) (cap : r ≤ 2*m) :
    14839*m/10000 ≤ (31581*(2*m)-8371*(2*m+r))/20000 := by linarith

end
end RhoFloor.Track114
