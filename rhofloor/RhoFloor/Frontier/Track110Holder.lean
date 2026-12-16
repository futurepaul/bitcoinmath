module
public import RhoFloor.Frontier.Track110Mass

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

theorem interpolate_sums {X : Type} (D : Finset X) (f g : X → ℝ) (θ : ℝ)
    (hp : 0 < θ) (hl : θ < 1) (hf : ∀ x ∈ D, 0 ≤ f x) (hg : ∀ x ∈ D, 0 ≤ g x) :
    ∑ x ∈ D, (f x)^(1-θ)*(g x)^θ ≤ (∑ x ∈ D, f x)^(1-θ)*(∑ x ∈ D, g x)^θ := by
  have hh : 0 < 1-θ := by linarith
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg D
    (f := fun x => (f x)^(1-θ)) (g := fun x => (g x)^θ)
    (p := 1/(1-θ)) (q := 1/θ) (by
      rw [Real.holderConjugate_iff]
      constructor
      · exact (lt_div_iff₀ hh).mpr (by linarith)
      simp [div_eq_mul_inv])
    (fun x hx => Real.rpow_nonneg (hf x hx) _) (fun x hx => Real.rpow_nonneg (hg x hx) _)
  have e (r a : ℝ) (hr : 0 ≤ r) (ha : 0 < a) : (r^a)^(1/a) = r := by
    rw [← Real.rpow_mul hr,mul_one_div,div_self ha.ne',Real.rpow_one]
  simpa only [one_div_div,div_one,show (∑ x ∈ D, (f x ^ (1-θ)) ^ (1/(1-θ))) = ∑ x ∈ D, f x by
      exact sum_congr rfl fun x hx => e _ _ (hf x hx) hh,
    show (∑ x ∈ D, (g x ^ θ) ^ (1/θ)) = ∑ x ∈ D, g x by
      exact sum_congr rfl fun x hx => e _ _ (hg x hx) hp] using h

theorem holder_cost {X : Type} (D : Finset X) (u : X → ℝ) (s a : ℝ) (ha : 0 < a)
    (mass : ∑ d ∈ D, (2:ℝ)^u d ≤ 2^s) :
    let θ := (111/1250)/(1+a)
    ∑ d ∈ D, (2:ℝ)^(1139*u d/1250) ≤ (2:ℝ)^(s*(1-θ)) *
      (∑ d ∈ D, (2:ℝ)^(-a*u d))^θ := by
  intro θ
  have h : θ < 1 := (div_lt_iff₀ (by positivity : 0 < 1+a)).mpr (by linarith)
  have e := interpolate_sums D (fun d => (2:ℝ)^u d) (fun d => (2:ℝ)^(-a*u d)) θ
    (by unfold θ; positivity) h (by intros; positivity) (by intros; positivity)
  have eq (x : ℝ) : ((2:ℝ)^x)^(1-θ)*((2:ℝ)^(-a*x))^θ = (2:ℝ)^(1139*x/1250) := by
    rw [← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num),← Real.rpow_add (by norm_num)]
    congr 1
    unfold θ
    field_simp
    ring
  simp only [eq] at e
  rw [Real.rpow_mul (by norm_num)]
  exact e.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) mass
    (by linarith)) (by positivity))

theorem golden_powers :
    (161804:ℕ)^7 * 100000^2 < 47628^2 * 200000^7 ∧
    (147628:ℕ)^20000 * 2^8757 < 200000^20000 ∧
    100000^2 + 100000*161804 < (161804:ℕ)^2 := by decide +kernel

def rho : ℝ := 161804/200000

theorem golden_rate : (1+rho^((7:ℝ)/2))/2 ≤ (2:ℝ)^(-(8757:ℝ)/20000) := by
  have hp : 0 < rho := by unfold rho; norm_num
  have h : rho^((7:ℝ)/2) ≤ 47628/100000 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast hp.le,show (7:ℝ)/2*(↑(2:ℕ)) = 7 by norm_num,Real.rpow_ofNat]
    unfold rho
    norm_num
  refine le_trans (b := (147628:ℝ)/200000) (by linarith) ?_
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 20000 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_neg (by norm_num),Real.rpow_ofNat,div_pow,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using
    (Nat.cast_le (α := ℝ)).mpr golden_powers.2.1.le

/-- The coordinate bijection includes all unused bits. The estimate is under
uniform strings before imposing validity. -/
theorem independent_moment {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K]
    [Nonempty Y] (g : ℕ) (e : X ≃ (Fin g → Y) × K) (w : Y → ℝ) (q : ℝ)
    (one : ∑ y, w y = Fintype.card Y*q) :
    (∑ x, ∏ i, w ((e x).1 i)) = Fintype.card X*q^g := by
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  have eq := Equiv.sum_comp e (fun p => ∏ i, w (p.1 i))
  rw [eq,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin g) y => w y)]
  simp only [one,prod_const,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,mul_pow]
  ring

theorem rank_moment {s r : ℕ} {K : Type} [Fintype K] (P : Finset (Cube s))
    (e : Cube s ≃ (Fin r → Bit) × K) (m : Cube s → ℕ)
    (pivot : ∀ x ∈ P, #{i | (e x).1 i = 0} ≤ m x) :
    (∑ x ∈ P, (rho^((7:ℝ)/2))^(m x)) ≤ 2^s*((1+rho^((7:ℝ)/2))/2)^r := by
  let v := rho^((7:ℝ)/2)
  have hp : 0 < rho := by unfold rho; norm_num
  have hv : v ≤ 1 := Real.rpow_le_one hp.le (by unfold rho; norm_num) (by norm_num)
  have h := independent_moment r e (fun y => if y = 0 then v else 1) ((1+v)/2)
    (by rw [sum_bits]; norm_num [Bit,ZMod.card]; ring)
  rw [show Fintype.card (Cube s) = 2^s by simp [Cube,Bit,ZMod.card],
    Nat.cast_pow,Nat.cast_ofNat] at h
  refine le_trans ?_ h.le
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ P) ?_)
  · apply sum_le_sum
    intro x hx
    rw [← prod_filter (fun i => (e x).1 i = 0) (fun _ => v),prod_const]
    exact pow_le_pow_of_le_one (by unfold v; positivity) hv (pivot x hx)
  intros
  apply prod_nonneg
  intros
  unfold v
  split <;> positivity

theorem feasible_count {X : Type} (P : Finset X) (m : X → ℕ) (s r : ℕ)
    (mass : (∑ x ∈ P, (rho⁻¹)^(m x)) ≤ 2^s)
    (moment : (∑ x ∈ P, (rho^((7:ℝ)/2))^(m x)) ≤ 2^s*((1+rho^((7:ℝ)/2))/2)^r) :
    (P.card : ℝ) ≤ (2:ℝ)^((s:ℝ)-973*r/10000) := by
  have hp : 0 < rho := by unfold rho; norm_num
  have h := interpolate_sums P (fun x => (rho⁻¹)^(m x))
    (fun x => (rho^((7:ℝ)/2))^(m x)) (2/9) (by norm_num) (by norm_num)
    (by intros; positivity) (by intros; positivity)
  have e (n : ℕ) : ((rho⁻¹)^n)^((1:ℝ)-2/9)*((rho^((7:ℝ)/2))^n)^((2:ℝ)/9) = 1 := by
    rw [inv_pow,Real.inv_rpow (by positivity),← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_natCast_mul hp.le,← Real.rpow_neg hp.le,← Real.rpow_mul hp.le,
      ← Real.rpow_add hp,show -((n:ℝ)*(1-2/9))+7/2*n*(2/9) = 0 by ring,Real.rpow_zero]
  simp only [e,sum_const,nsmul_eq_mul,mul_one] at h
  refine h.trans ((mul_le_mul (Real.rpow_le_rpow (by positivity) mass (by norm_num))
    (Real.rpow_le_rpow (by positivity) (moment.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) golden_rate r) (by positivity))) (by norm_num))
    (by positivity) (by positivity)).trans ?_)
  rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_natCast (2:ℝ),
    ← Real.rpow_add (by norm_num),← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num)]
  apply le_of_eq
  congr 1
  ring

end
end RhoFloor.Track110
