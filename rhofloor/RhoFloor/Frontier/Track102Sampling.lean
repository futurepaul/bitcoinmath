module
public import RhoFloor.Frontier.Track102Capacity
public import RhoFloor.Frontier.Track102Means

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Finset Real
open scoped BigOperators Classical

variable {A S : Type} [Fintype A] [Nonempty A]

theorem finite_mgf (f : A → ℝ) (range1 : ∀ i j, |f i-f j| ≤ 1) (t : ℝ) :
    (𝔼 i, exp (t*(f i - 𝔼 j, f j))) ≤ exp (t^2/2) := by
  let μ := 𝔼 j, f j
  let g := fun i j => exp (t*(f i-f j))
  have lower (i : A) : exp (t*(f i-μ)) ≤ 𝔼 j, g i j := by
    have one : (1:ℝ) ≤ 𝔼 j, exp (t*(μ-f j)) := by
      have h := expect_le_expect (s := univ) fun j _ => Real.add_one_le_exp (t*(μ-f j))
      simp only [expect_add_distrib,← mul_expect,expect_sub_distrib,Fintype.expect_const] at h
      simpa [μ] using h
    apply le_trans (le_mul_of_one_le_right (exp_pos _).le one)
    rw [mul_expect]
    exact expect_le_expect (fun j _ => by unfold g; rw [← exp_add]; apply le_of_eq; congr 1; ring)
  apply (expect_le_expect (s := univ) (fun i _ => lower i)).trans
  have step (i j : A) : g i j + g j i ≤ 2 * exp (t^2/2) := by
    have z : (t*(f i-f j))^2 ≤ t^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [abs_le.mp (range1 i j)])
    have h := (cosh_le_exp_half_sq (t*(f i-f j))).trans (exp_le_exp.mpr (by linarith : (t*(f i-f j))^2/2 ≤ t^2/2))
    rw [cosh_eq,show -(t*(f i-f j)) = t*(f j-f i) by ring] at h
    unfold g
    linarith
  have u := expect_le (univ_nonempty (α := A)) fun i _ =>
    expect_le univ_nonempty fun j _ => step i j
  simp only [expect_add_distrib] at u
  rw [expect_comm univ univ (fun i j => g j i)] at u
  linarith

def sampleGap (m : ℕ) (f : A → ℝ) (z : Fin m → A) := ∑ i, (f (z i) - 𝔼 a, f a)

theorem repeated_mgf (m : ℕ) (f : A → ℝ) (range1 : ∀ i j, |f i-f j| ≤ 1) (t : ℝ) :
    (𝔼 z, exp (t*sampleGap m f z)) ≤ exp (m*(t^2/2)) := by
  have h := finite_mgf f range1 t
  rw [Fintype.expect_eq_sum_div_card] at h
  simp only [sampleGap,mul_sum,exp_sum,Fintype.expect_eq_sum_div_card (ι := Fin m → A)]
  rw [tensor_mean m (fun _ a => exp (t*(f a-𝔼 i, f i))),prod_const,card_univ,Fintype.card_fin,
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) h _

def miss (f : A → ℝ) (m : ℕ) (ε : ℝ) (z : Fin m → A) :=
  if ε*m < |sampleGap m f z| then (1:ℝ) else 0

theorem hoeffding (m : ℕ) (f : A → ℝ) (range1 : ∀ i j, |f i-f j| ≤ 1)
    (ε : ℝ) (pos : 0 ≤ ε) :
    (𝔼 z, miss f m ε z) ≤ 2*exp (-(m:ℝ)*ε^2/2) := by
  apply le_of_mul_le_mul_right _ (exp_pos (ε*(ε*m)))
  rw [expect_mul,mul_assoc 2,← exp_add,show -(m:ℝ)*ε^2/2+ε*(ε*m) = m*(ε^2/2) by ring,
    two_mul]
  have h := repeated_mgf m f range1 (-ε)
  rw [neg_sq] at h
  apply le_trans _ (add_le_add (repeated_mgf m f range1 ε) h)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro z _
  unfold miss
  split_ifs with bad
  · rw [one_mul]
    rcases lt_abs.mp bad with hi|lo
    · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le
    exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by nlinarith))
  rw [zero_mul]; positivity

theorem simultaneous (m : ℕ) (tests : Finset S) (f : S → A → ℝ)
    (range1 : ∀ s i j, |f s i-f s j| ≤ 1) (ε : ℝ) (pos : 0 ≤ ε)
    (slack : tests.card * (2*exp (-(m:ℝ)*ε^2/2)) < 1) :
    ∃ z, ∀ s ∈ tests, |sampleGap m (f s) z| ≤ ε*m := by
  by_contra! bad
  have hit (z : Fin m → A) : (1:ℝ) ≤ ∑ s ∈ tests, miss (f s) m ε z := by
    obtain ⟨s,hs,h⟩ := bad z
    exact le_trans (by simp [miss,h]) (single_le_sum (f := fun s => miss (f s) m ε z)
      (by intros; unfold miss; split <;> norm_num) hs)
  have low := le_expect univ_nonempty (fun z _ => hit z)
  rw [expect_sum_comm] at low
  have up := sum_le_card_nsmul tests _ _ (fun s _ => hoeffding m (f s) (range1 s) ε pos)
  rw [nsmul_eq_mul] at up
  exact slack.not_ge (low.trans up)

/-- The state includes the full transcript and the reduction's random tape.
Each batch is fresh. Failure stops at the first inaccurate response. -/
def risk (m : ℕ) (ε : ℝ) (f : S → A → ℝ) (next : S → ℝ → S) : ℕ → S → ℝ :=
  Nat.rec (motive := fun _ => S → ℝ) (fun _ => 0) (fun _ prev s =>
    𝔼 z : Fin m → A, if ε*m < |sampleGap m (f s) z| then (1:ℝ)
      else prev (next s (𝔼 i, f s (z i))))

omit [Nonempty A] in
theorem risk_step (m q : ℕ) (ε : ℝ) (f : S → A → ℝ) (next : S → ℝ → S) (s : S) :
    risk m ε f next (q+1) s = 𝔼 z : Fin m → A, if ε*m < |sampleGap m (f s) z| then (1:ℝ)
      else risk m ε f next q (next s (𝔼 i, f s (z i))) := rfl

theorem adaptive_simulation (m q : ℕ) (f : S → A → ℝ) (next : S → ℝ → S)
    (range1 : ∀ s i j, |f s i-f s j| ≤ 1) (ε : ℝ) (pos : 0 ≤ ε) (s : S) :
    risk m ε f next q s ≤ q * (2 * exp (-(m:ℝ)*ε^2/2)) := by
  induction q generalizing s with
  | zero => simp [risk]
  | succ q ih =>
    rw [risk_step,Nat.cast_succ,add_mul,one_mul,add_comm]
    apply le_trans _ (add_le_add (hoeffding m (f s) (range1 s) ε pos) le_rfl)
    rw [← Fintype.expect_const (ι := Fin m → A) (q * (2 * exp (-(m:ℝ)*ε^2/2)) : ℝ),
      ← expect_add_distrib]
    apply expect_le_expect
    intro z _
    unfold miss
    split_ifs
    · exact le_add_of_nonneg_right (by positivity)
    rw [zero_add]
    exact ih _

theorem barrier (m q : ℕ) (f : S → A → ℝ) (next : S → ℝ → S)
    (range1 : ∀ s i j, |f s i-f s j| ≤ 1) (ε gap : ℝ) (pos : 0 < ε) (hm : 0 < m)
    (slack : q * (2 * exp (-(m:ℝ)*ε^2/2)) < gap/2) (s : S) :
    risk m ε f next q s < gap/2 ∧
      ∀ z : Fin m → A, |sampleGap m (f s) z| ≤ ε*m →
        |(𝔼 i, f s (z i)) - 𝔼 x, f s x| ≤ ε := by
  refine ⟨(adaptive_simulation m q f next range1 ε pos.le s).trans_lt slack,fun z h => ?_⟩
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hm)
  rw [← abs_of_pos (Nat.cast_pos (α := ℝ) |>.mpr hm),← abs_mul,abs_of_pos (by positivity : (0:ℝ)<m),
    sub_mul,mul_comm (𝔼 i, f s (z i)) ]
  have e := Fintype.card_mul_expect (fun i => f s (z i))
  rw [Fintype.card_fin] at e
  rw [e]
  simpa [sampleGap,sum_sub_distrib,nsmul_eq_mul,mul_comm] using h

end RhoFloor.Track102
