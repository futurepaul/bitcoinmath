module
public import RhoFloor.Frontier.Track101Certificate

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

def roundingLoss : ℝ := 1/100

theorem retention_cost :
    (135/71 : ℝ) < 193/100 ∧ (193/100)/(2*(1-roundingLoss)) = 193/198 ∧
    (193/198 : ℝ) < 1 := by norm_num [roundingLoss]

theorem public_clock {w k ν : ℝ} (hw : 1 ≤ w) (hν : 0 < ν) (hk : 2*ν < k) :
    let l := ⌊logb 2 w/k⌋₊
    let q := ((2:ℝ)^ν)^l
    ((2:ℝ)^k)^l ≤ w ∧ 1 ≤ q ∧ q ≤ w^(ν/k) ∧ w^(ν/k) ≤ 2^ν*q ∧
      ((2:ℝ)^(-2*ν))^l = 1/q^2 ∧ 1 < (2:ℝ)^k * 2^(-2*ν) ∧
      q ≤ ⌈q⌉₊ ∧ (⌈q⌉₊:ℝ) ≤ 2*q := by
  intro l q
  have kp : 0 < k := by linarith
  have wp : 0 < w := by linarith
  have b : 0 < (2:ℝ) := by norm_num
  have t : (1:ℝ) < 2 := by norm_num
  have low : (l:ℝ) ≤ logb 2 w/k := Nat.floor_le (div_nonneg (logb_nonneg t hw) kp.le)
  have high : logb 2 w/k < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have scale : w^(ν/k) = 2^(ν*(logb 2 w/k)) := by
    rw [show ν*(logb 2 w/k) = logb 2 w*(ν/k) by ring,rpow_mul b.le,rpow_logb b t.ne' wp]
  have qe : q = 2^(ν*(l:ℝ)) := (rpow_mul_natCast b.le _ _).symm
  have one : 1 ≤ q := one_le_pow₀ (one_le_rpow t.le hν.le)
  refine ⟨?_,one,?_,?_,?_,?_,Nat.le_ceil _,?_⟩
  · have a := rpow_le_rpow_of_exponent_le t.le ((le_div_iff₀ kp).mp low)
    rwa [rpow_logb b t.ne' wp,mul_comm,rpow_mul_natCast b.le] at a
  · rw [scale,qe]
    exact rpow_le_rpow_of_exponent_le t.le (mul_le_mul_of_nonneg_left low hν.le)
  · rw [scale,qe,← rpow_add b]
    exact rpow_le_rpow_of_exponent_le t.le (by nlinarith)
  · rw [qe,← rpow_mul_natCast b.le,← rpow_mul_natCast b.le,one_div,← rpow_neg b.le]
    push_cast
    ring_nf
  · rw [← rpow_add b]
    exact one_lt_rpow t (by linarith)
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ q by linarith)]

theorem unit_decay {r κ C P B : ℝ} (hr : 0 < r) (gap : 1 < r*κ^2)
    (hc : 0 ≤ C) (L : ℕ → ℝ) (init : L 0 ≤ C*P^2*B^2)
    (step : ∀ i, L (i+1) ≤ r*L i + C*B^2*(P/κ^i)^2) (l : ℕ) :
    L l ≤ (C+C*κ^2/(r*κ^2-1))*P^2*B^2*r^l := by
  have t := Track101.decay hr gap (mul_nonneg hc (sq_nonneg B)) (P := P)
    (B := 1) le_rfl L (by linarith only [init]) step l
  apply t.trans_eq
  ring

theorem metadata (P : ℕ → ℝ) (half : ∀ i, 2*P (i+1) ≤ P i)
    (hp : ∀ i, 0 ≤ P i) (l : ℕ) :
    (∑ i ∈ range (l+1), ((i:ℝ)+1)*P i) ≤ 4 * P 0 := by
  have bound (j : ℕ) :
      (∑ i ∈ range j, ((i:ℝ)+1)*P i) + (2*j+4)*P j ≤ 4*P 0 := by
    induction j with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ]
      push_cast
      linarith only [ih,mul_le_mul_of_nonneg_left (half i) (show 0 ≤ (i:ℝ)+3 by positivity)]
  exact (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (hp (l+1)))).trans (bound (l+1))

theorem coarse_exposure {I : Type} [Fintype I] (f : ℕ → I → ℝ)
    {P B q w κ r C : ℝ} (l : ℕ) (hp : 0 ≤ P) (hb : 0 ≤ B) (hq : 0 < q)
    (hw : 0 < w) (hk : 0 < κ) (hc : 0 ≤ C) (gap : 1 < κ*r)
    (shrink : r^l ≤ 1/q^2) (cap : κ^l ≤ w) (rounded : B ≤ 2*q)
    (load : ∀ i ≤ l, (∑ v, f i v^2) ≤ C*P*B^2*(κ*r)^i) :
    (∑ i ∈ range (l+1), ∑ v with w < f i v, f i v) ≤ 4*(C*(κ*r/(κ*r-1)))*P := by
  have pos : 0 < κ*r := by linarith
  have den : 0 < κ*r-1 := by linarith
  let D := C*(κ*r/(κ*r-1))
  have hd : 0 ≤ D := by unfold D; positivity
  let X := ∑ i ∈ range (l+1), ∑ v with w < f i v, f i v
  have tail : X*w ≤ D*P*B^2*(κ*r)^l := by
    unfold X D
    rw [sum_mul]
    apply (sum_le_sum (s := range (l+1)) fun i _ => Track101.heavy_tail (f i) w hw.le).trans
    exact (Track101.layers (by positivity) gap l _ load).trans_eq (by ring)
  apply le_of_mul_le_mul_right _ hw
  rw [mul_pow] at tail
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right pos.le hk
  have t := mul_le_mul cap shrink (pow_nonneg hr _) hw.le
  have z := mul_le_mul (pow_le_pow_left₀ hb rounded 2) t
    (by positivity) (by positivity)
  have aux : B^2*(κ^l*r^l) ≤ 4*w := z.trans_eq (by field_simp; ring)
  have t := mul_le_mul_of_nonneg_left aux (show 0 ≤ D*P by positivity)
  exact tail.trans (by change _ ≤ 4*D*P*w; linarith only [t])

theorem replica_amortization {P R w C fixed links words : ℝ} (hp : 0 ≤ P)
    (hr : 0 < R) (hw : 0 ≤ w) (cap : C+w ≤ R)
    (rigid : fixed ≤ P/R*C) (h : links ≤ P/R) (padding : words ≤ w*links) :
    fixed+words ≤ P := by
  calc
    _ ≤ P/R*(C+w) := by linarith [mul_le_mul_of_nonneg_left h hw]
    _ ≤ P/R*R := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = _ := div_mul_cancel₀ _ hr.ne'

theorem transport_cost {C q d M e P B records heavy rigid roots sort : ℝ}
    (hc : 1 ≤ C) (hq : 0 < q) (hp : 0 ≤ P) (hd : 0 ≤ d) (he : 0 ≤ e)
    (stack : P*B = d*M) (unit : q ≤ B)
    (publicCost : records ≤ 4*C*P) (exposed : heavy ≤ C*P)
    (amortized : rigid ≤ P) (finalBits : roots ≤ C*P*B/q)
    (shortSort : sort ≤ C*(d*(M/q+e))) :
    records+heavy+rigid+roots+d*e+sort ≤ 8*C*(d*(M/q+e)) := by
  have c : 0 ≤ C := by linarith
  have pay : P ≤ d*(M/q) := by
    rw [← mul_div_assoc,← stack,le_div_iff₀ hq]
    exact mul_le_mul_of_nonneg_left unit hp
  have endCost : roots ≤ C*(d*(M/q)) := by
    rw [← mul_div_assoc,← stack,← mul_div_assoc,← mul_assoc]
    exact finalBits
  linarith only [publicCost,exposed,amortized,endCost,shortSort,
    mul_le_mul_of_nonneg_right hc hp,mul_le_mul_of_nonneg_left pay c,
    mul_le_mul_of_nonneg_right hc (mul_nonneg hd he),mul_nonneg hd he]

-- Abstract recurrence with k = 3, ν = 1, two blocks. This is outside the
-- six-party range k ≥ 6s, ν ≤ s β_*. Only L is consumed, leaving R intact.
theorem clock_example :
    let n : ℕ := 2^64
    let R : ℕ := 64^4
    let L : ℕ := 64
    let B : ℕ := 2^2
    let P := n*L*R
    let d := B*L*R
    -- Three incident widths of B bits at the leaves. Later marked loads
    -- are an independent tail calculation, with no layout assumed.
    let load := fun (i : ℕ) (v : Fin 2) => if i = 0 then (3:ℝ)*B else
      if v.val = 0 then 68 else 12
    2^64 ≤ 2*n ∧ 8^2 ≤ (64:ℕ) ∧ 64 < (8:ℕ)^3 ∧
    8^2 ∣ L ∧ B*P = d*n ∧ 8^2 ∣ P ∧ P/(8^2) = n*R ∧ 2 ≤ P/(8^2) ∧ R*L*64 < n/2 ∧
    (∑ i ∈ range 3, ((i:ℝ)+1)*((P:ℝ)/8^i)) ≤ 4*P ∧
    (∑ i ∈ range 3, ∑ v with (64:ℝ) < load i v, load i v) = 136 := by
  norm_num [sum_range_succ,Fin.sum_univ_succ,sum_filter]

end RhoFloor.Track103
