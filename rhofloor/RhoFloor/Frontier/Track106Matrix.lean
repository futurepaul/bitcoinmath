module
public import RhoFloor.Frontier.Track106Split
public import RhoFloor.Frontier.Track103Threshold

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open Track103
open scoped Classical

theorem mixed_fiber (R D E : ℕ → ℝ) (i j : ℕ) (hi : i < j)
    (pos : ∀ k, 0 < D k) :
    ((∏ h ∈ range i, R h) * E i * ∏ h ∈ Ico (i+1) j, D h) /
      (∏ h ∈ range j, D h) =
      (∏ h ∈ range i, R h / D h) * (E i / D i) := by
  have p (s : Finset ℕ) : 0 < ∏ h ∈ s, D h := prod_pos (fun h _ => pos h)
  rw [← prod_range_mul_prod_Ico D hi,prod_range_succ,prod_div_distrib,div_mul_div_comm]
  exact mul_div_mul_right _ _ (p _).ne'

theorem geometric_bill (ρ e : ℝ) (n : ℕ) :
    (ρ^n + ∑ i ∈ range n, e*ρ^i) * (ρ-1) =
      ρ^n * (ρ-1) + e*(ρ^n-1) := by
  rw [← mul_sum,add_mul,mul_assoc e,geom_sum_mul]

theorem swap_cost {ρ σ e f : ℝ} (hr : 1 < ρ) (hs : 1 < σ) :
    e + ρ*f ≤ f + σ*e ↔ f/(σ-1) ≤ e/(ρ-1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro <;> linarith

theorem rank_premium {R D b : ℕ} (hb : 2 ≤ b)
    (rankSum : (2^b-1)*D ≤ R*2^(b-1)) : 3*D ≤ 2*R := by
  have a : 2 ≤ 2^(b-1) := by exact Nat.le_self_pow (by omega) _
  have e : 2^b = 2^(b-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [e] at rankSum
  apply le_of_mul_le_mul_right _ (by omega : 0 < 2^(b-1))
  have m : 3*2^(b-1) ≤ 2*(2^(b-1)*2-1) := by omega
  nlinarith [Nat.mul_le_mul_right D m]

-- The varying column (or dot-product functional) must factor through its incident bits.
theorem occurrence {b : ℕ} {I : Type} [Fintype I] (encode : (Fin b → Bool) → I → Bool)
    (decode : (I → Bool) → Fin b → Bool) (correct : Function.LeftInverse decode encode) :
    b ≤ Fintype.card I := by
  have c := Fintype.card_le_of_injective _ correct.injective
  simpa [Nat.pow_le_pow_iff_right] using c

theorem list_charge {I : Type} [Fintype I] (deg : I → ℕ) (b : ℕ)
    (unit : ∀ i, b ≤ deg i) : b * Fintype.card I ≤ ∑ i, deg i := by
  simpa [mul_comm] using sum_le_sum (s := univ) fun i _ => unit i

theorem sparse_layer {i : ℕ} {b F : ℝ} (pos : 0 < b)
    (billed : b * (3/2:ℝ)^i ≤ F) :
    logb 2 b + i * logb 2 (3/2) ≤ logb 2 F := by
  have h := (logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity)
    (lt_of_lt_of_le (by positivity) billed)).mpr billed
  rwa [logb_mul pos.ne' (by positivity),logb_pow] at h

theorem staircase (b : ℕ → ℝ) (L c : ℝ) (j : ℕ)
    (charge : ∀ i < j, b i + i*c ≤ L) :
    (∑ i ∈ range j, b i) ≤ j*L-c*j*(j-1)/2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]; push_cast
    linarith [ih (fun i h => charge i (by omega)),charge j (by omega)]

theorem sparse_floor (b : ℕ → ℝ) (j : ℕ) {L W c : ℝ} (hc : 0 < c) (hl : 0 ≤ L)
    (pad : W ≤ ∑ i ∈ range j, b i) (charge : ∀ i < j, b i + i*c ≤ L) :
    √(2*c*W)-c/2 ≤ L := by
  rw [sub_le_iff_le_add,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have e := mul_le_mul_of_nonneg_left (pad.trans (staircase b L c j charge)) hc.le
  linarith only [e,sq_nonneg (L+c/2-c*j)]

theorem occurrence_floor (b : ℕ → ℝ) (j : ℕ) {F q : ℝ} (hf : 1 ≤ F)
    (pad : logb 2 q ≤ ∑ i ∈ range j, logb 2 (b i))
    (pos : ∀ i < j, 0 < b i) (billed : ∀ i < j, b i * (3/2:ℝ)^i ≤ F) :
    (2:ℝ)^(√(2*logb 2 (3/2)*logb 2 q)-logb 2 (3/2)/2) ≤ F := by
  apply (le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by linarith : 0 < F)).mp
  exact sparse_floor _ j (logb_pos (by norm_num) (by norm_num))
    (logb_nonneg (by norm_num) hf) pad fun i h => sparse_layer (pos i h) (billed i h)

theorem shared_frontier {P ρ e : ℝ} (p : 0 < P) (r : 0 < ρ) (h : 0 ≤ e) (j : ℕ) :
    logb 2 (P*ρ^j*(1+e)) = logb 2 P + j*logb 2 ρ + logb 2 (1+e) := by
  rw [logb_mul (by positivity) (by positivity),logb_mul p.ne' (by positivity),logb_pow]

theorem mixed_aspects {I : Type} [Fintype I] (b k : I → ℝ)
    (pos : ∀ i, 0 < k i) (nn : ∀ i, 0 ≤ b i) :
    (∑ i, b i)^2 ≤ (∑ i, b i/k i) * ∑ i, b i*k i := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => √(b i)/√(k i)) (fun i => √(b i)*√(k i))
  have e (i : I) : √(b i)/√(k i)*(√(b i)*√(k i)) = b i := by
    have := sqrt_pos.mpr (pos i)
    field_simp
    rw [sq_sqrt (nn i)]
  simpa only [e,div_pow,mul_pow,sq_sqrt (nn _),sq_sqrt (pos _).le] using h

theorem window_transfer (v : MatrixCost) (q T : ℕ) (ht : 1 ≤ T) (hq : 0 < q)
    (cost : (Fin q → Fin q → Bool) → ℕ → ℝ) (C : ℝ)
    (recover : ∀ B t, t ∈ Icc 1 T → v q B t ≤ C*cost B t) :
    ∃ B, ∀ t ∈ Icc 1 T, worst v q T * (t*q) ≤ C*cost B t := by
  obtain ⟨B,h⟩ := maximizing (v := v) (q := q) ht
  refine ⟨B,fun t h' => ?_⟩
  have a := (mem_Icc.mp h').1
  exact ((le_div_iff₀ (by positivity)).mp (h t h')).trans (recover B t h')

end RhoFloor.Track106
