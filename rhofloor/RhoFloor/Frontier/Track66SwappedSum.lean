module

public import RhoFloor.Frontier.Track66Moments
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

open Track57 Track60 Real
variable {N m k : ℕ}

abbrev Samples (N k : ℕ) := Fin k → Fin N
def sampleWord (x : Samples N k) : Dial N := ∑ i, Pi.single (x i) 1
def sampleRow (A : Square N) (x : Samples N k) (i : Fin N) :=
  sign ((A *ᵥ sampleWord x) i)

def swappedSumDenom (A : Square N) (m k : ℕ) : ℝ :=
  (∑ x : Samples N k, ∑ y, corr (sampleRow A) x y ^ (2*m)) /
    (Fintype.card (Samples N k) : ℝ)^2

def sampleCP (N k : ℕ) : ℝ :=
  (∑ x : Samples N k, ∑ y : Samples N k,
    if sampleWord x = sampleWord y then (1 : ℝ) else 0) /
      (Fintype.card (Samples N k) : ℝ)^2

theorem swappedSum_universal_floor (A : Square N) (hn : 0 < N) (m k : ℕ) :
    max (((N : ℝ)^m)⁻¹) (sampleCP N k) ≤ swappedSumDenom A m k ∧
    max (((N : ℝ)+1)^k)⁻¹ ((2:ℝ)^N)⁻¹ ≤ sampleCP N k := by
  have : NeZero N := ⟨hn.ne'⟩
  let v := sampleRow (k := k) A
  have hv (i : Samples N k) j : v i j ^ 2 = 1 := sign_sq _
  have hc : (0:ℝ) < (Fintype.card (Samples N k) : ℝ)^2 := by positivity
  have hh := moment_floor (t := m) hn v hv id (by rintro x _ rfl i; rfl)
  have hs : ∀ x y : Samples N k, (if sampleWord x = sampleWord y then (1:ℝ) else 0) ≤
      corr v x y ^ (2*m) := by
    intro x y
    split
    · next he =>
      have hu : v x = v y := by funext i; simp [v,sampleRow,he]
      simp [hu, corr, ← sq, hv, (show (N : ℝ) ≠ 0 by positivity)]
    rw [Nat.mul_comm, pow_mul]; exact sq_nonneg _
  constructor
  · apply max_le
    · rw [swappedSumDenom, inv_le_iff_one_le_mul₀ (by positivity), mul_comm, ← mul_div_assoc,
        le_div_iff₀ hc, one_mul]
      simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Samples] using hh
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ => hs i j) hc.le
  rw [sampleCP, max_le_iff]
  constructor
  · apply le_trans (show (((N : ℝ)+1)^k)⁻¹ ≤ ((N:ℝ)^k)⁻¹ from
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) k)))
    have he : (Fintype.card (Samples N k) : ℝ) = (N : ℝ)^k := by simp [Samples]
    rw [← he, inv_le_iff_one_le_mul₀ (by positivity), mul_comm, ← mul_div_assoc, le_div_iff₀ hc,
      one_mul, sq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ = ∑ _x : Samples N k, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => by
        apply le_trans _ (single_le_sum (f := fun y : Samples N k =>
          if sampleWord i = sampleWord y then (1:ℝ) else 0)
          (fun _ _ => by split <;> norm_num) (mem_univ i))
        simp
  rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm, ← mul_div_assoc, le_div_iff₀ hc, one_mul]
  have ht := collision_floor (sampleWord (N := N) (k := k)) (fun _ => 1)
  simpa [Dial,Word,Bit,ZMod.card] using ht

private theorem logged {D r δ X : ℝ} (hx : 0 < X) (hs : 0 < 1-2*δ) (hl : X⁻¹ ≤ D)
    (h : (2:ℝ)^r ≤ (1-2*δ)^(4*m*k)/D) :
    r * log 2 + 8 * δ * m * k ≤ log X := by
  have hd := (inv_pos.mpr hx).trans_le hl
  have ht := log_le_log (by positivity) (show (2:ℝ)^r * X⁻¹ ≤ (1-2*δ)^(4*m*k) from
    (mul_le_mul_of_nonneg_left hl (by positivity)).trans ((le_div_iff₀ hd).mp h))
  rw [log_mul (by positivity) (by positivity), log_rpow (by norm_num), log_inv, log_pow] at ht
  push_cast at ht
  have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hs)
    (show (0:ℝ) ≤ 4*m*k by positivity)
  linarith only [ht,hu]

theorem swappedSum_universal_logSq_ceiling (A : Square N) (hn : 2 ≤ N)
    (hm : 0 < m) (hk : 0 < k) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hs : δ < 1/2)
    (h : (2:ℝ)^r ≤ (1-2*δ)^(4*m*k) / swappedSumDenom A m k) :
    r * (δ * N^2) ≤ (log 2 / 8) * N^2 * logb 2 N * logb 2 ((N : ℝ)+1) := by
  obtain ⟨h₁,h₂⟩ := swappedSum_universal_floor A (by omega) m k
  have hn' : 0 < (N : ℝ) := by positivity
  have hpos : 0 < 1-2*δ := by linarith
  have hl := logged (by positivity) hpos ((max_le_iff.mp h₁).1) h
  have hu := logged (by positivity) hpos (((max_le_iff.mp h₂).1).trans (max_le_iff.mp h₁).2) h
  rw [log_pow] at hl hu
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have ha : r * log 2 ≤ m * log N := by
    linarith only [hl, show 0 ≤ (8:ℝ) * δ * m * k by positivity]
  have hb : 8 * δ * m ≤ log ((N:ℝ)+1) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < k by positivity)
    linarith only [hu, mul_nonneg hr h2.le]
  have hp := mul_le_mul ha hb (by positivity) ((mul_nonneg hr h2.le).trans ha)
  have hc : 8*r*δ*log 2 ≤ log N * log ((N:ℝ)+1) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
    linarith only [hp]
  unfold logb
  field_simp
  linarith only [hc]
