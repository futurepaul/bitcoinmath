module
public import RhoFloor.Frontier.Track116Consequences

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

open Real Filter Topology

-- Exact comparison before the ceiling, using the natural logarithm
-- coordinates L = log₂ n and u = log₂ L.
theorem storage_capacity (n k : ℕ) (c L u : ℝ)
    (pick : storagePrice c n = n+k+2) (logN : L = logb 2 n) (logL : u = logb 2 L)
    (big : 0 < n) (large : 0 < L) (pos : 0 < u) :
    (2:ℝ)^((1+c)*n)/n * u^2/4 ≤ ((2^k * Nat.clog 2 (n+2) : ℕ) : ℝ) := by
  have hi : L ≤ (Nat.clog 2 (n+2) : ℝ) := by
    rw [logN, logb_le_iff_le_rpow (by norm_num) (by positivity),rpow_natCast]
    exact_mod_cast (show n ≤ 2^Nat.clog 2 (n+2) from
      (Nat.le_add_right ..).trans (Nat.le_pow_clog (by decide) _))
  have price : (2+c)*n-L-u+2*logb 2 u ≤ n+(k:ℝ)+2 := by
    have h := Nat.le_ceil ((2+c)*n-L-u+2*logb 2 u)
    have e : ⌈(2+c)*n-L-u+2*logb 2 u⌉₊ = n+k+2 := by rw [logL,logN]; exact pick
    rw [e] at h
    push_cast at h
    exact h
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show (1+c)*n-L-u+(logb 2 u+logb 2 u) ≤ (k:ℝ)+2 by linarith)
  have nz : (0:ℝ) < 2 := by norm_num
  rw [rpow_add nz,rpow_sub nz,rpow_sub nz,rpow_add nz,rpow_add nz,
    rpow_logb nz (by norm_num) pos] at h
  have hL : (2:ℝ)^L = n := by rw [logN,rpow_logb nz (by norm_num) (by positivity)]
  have hu : (2:ℝ)^u = L := by rw [logL,rpow_logb nz (by norm_num) large]
  rw [hL,hu,rpow_natCast,show (2:ℝ)^(2:ℝ) = 4 by norm_num] at h
  rw [div_mul_eq_mul_div,div_le_iff₀ large] at h
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2:ℝ)^k)]

theorem capacity_beats_clocks (u C A R m : ℝ) (cost : R ≤ C*u*A)
    (margin : 4*C < u) (positive : 0 < u) (big : 0 < A)
    (capacity : A*u^2/4 ≤ m) : R < m := by
  nlinarith [mul_lt_mul_of_pos_right margin (mul_pos positive big)]

theorem fallback_exponential (H e : ℕ) (fit : 256*(e+3) ≤ H) :
    (2:ℝ)^e * (5*(256/257:ℝ)^H) ≤ 1 := by
  have h : (2:ℝ) ≤ (257/256:ℝ)^256 := by norm_num
  have k := (pow_le_pow_left₀ (by norm_num) h (e+3)).trans
    (show ((257/256:ℝ)^256)^(e+3) ≤ (257/256:ℝ)^H by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) fit)
  rw [show (256/257:ℝ) = (257/256:ℝ)⁻¹ by norm_num,inv_pow,← mul_assoc,← div_eq_mul_inv,
      div_le_iff₀ (by positivity),one_mul]
  rw [pow_add] at k
  linarith [show 0 < (2:ℝ)^e by positivity]

theorem modular_exponential (p : ℝ) (k e : ℕ) (hi : p ≤ 1) (fit : e+1 ≤ k*p) :
    (2:ℝ)^e * (2*(1-p)^k) ≤ 1 := by
  apply (mul_le_mul_of_nonneg_left (geometric_decay p hi k) (by positivity : 0 ≤ (2:ℝ)^e)).trans
  rw [← mul_assoc,← pow_succ,exp_neg,← div_eq_mul_inv,div_le_one (by positivity)]
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow,Nat.cast_succ]
  nlinarith [log_two_lt_d9,show (0:ℝ) ≤ e by positivity]

theorem adaptive_failure (M q d : ℕ → ℕ) (S : ℕ → ℕ) (print : ∀ N, Row (M N))
    (leading : Tendsto (fun n => (S n:ℝ)*d n/M n) atTop (𝓝 1))
    (scale : Tendsto (fun n => (q n:ℝ)/d n) atTop (𝓝 (10/11)))
    (pos : ∀ᶠ n in atTop, 0 < M n ∧ 0 < d n) :
    ∃ order : ∀ N, List (Fin (M N)), (∀ n, (order n).Perm (List.finRange (M n))) ∧
      (∀ n, ∀ Q i j, mixedBlock (print n) Q i → mixedBlock (print n) Q j → i = j) ∧
      ∀ᶠ n in atTop, 20*S n*q n < 19*M n := by
  refine ⟨fun n => bitOrder (print n),fun n => (sorted_order _).1,fun n => only_mixed _,?_⟩
  filter_upwards [(power_ratio _ _ leading scale).2,pos] with n h hp
  have hm : 0 < (M n:ℝ) := by exact_mod_cast hp.1
  have hd : 0 < (d n:ℝ) := by exact_mod_cast hp.2
  have eq : (S n:ℝ)*d n/M n*(q n/d n) = S n*(q n:ℝ)/M n := by field_simp
  rw [eq,div_lt_iff₀ hm] at h
  exact_mod_cast (show 20*(S n:ℝ)*q n < 19*M n by linarith)

-- This bound counts the index, the longest local menu and all polynomial
-- scans. It never multiplies together the local enumeration times.
theorem singleton_clock (N P Q q r T A c : ℕ) (size : Q ≤ N) (orders : T ≤ c*N)
    (poly : A ≤ 2^(c*N)) (overhead : (q+1)*P ≤ N) (localTime : r ≤ 2^(c*Q)) :
    A*2^T*Fintype.card (Fin P → Fin (2^q+1))*r ≤ 2^((3*c+1)*N) := by
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ poly)
    (vector_count P q)) localTime).trans
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left c size])

theorem description_clock (n : ℕ) (pos : 1 ≤ n) (T : ℕ)
    (bitWork : T ≤ 2^(10*n)) :
    let L := Nat.clog 2 n
    let codes := Fintype.card (Menu n (cutSize n L))
    128 ≤ L → 2^n*codes*2^(32*n+1)*2^n*T ≤ 2^(1000045*n) := by
  intro L codes large
  have cost : codes ≤ _ := menu_count n L pos large (Nat.le_pow_clog (by decide) _)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ cost)))).trans ((clock_product n T 10 bitWork).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

end RhoFloor.Track116
