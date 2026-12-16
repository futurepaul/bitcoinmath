module
public import RhoFloor.Frontier.Track107Reuse

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

open Filter

theorem address_grows (s : ℕ → ℕ) (k : ℕ) : ∀ᶠ n in atTop, k ≤ addr n (s n) := by
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (hn.trans (by omega : n ≤ s n+n+2)).trans (Nat.le_pow_clog (by decide) _)

def negligible (u v : ℕ → ℕ) := ∀ k : ℕ, ∀ᶠ n in atTop, k*u n ≤ v n

theorem scale_separation (s Q : ℕ → ℕ) (c C : ℕ)
    (linear : ∀ᶠ n in atTop, n ≤ c*s n) (block : ∀ᶠ n in atTop, Q n ≤ C*n) :
    negligible Q (fun n => 2^width n (s n)) := by
  intro k
  filter_upwards [linear,block,address_grows s (k*C*c),eventually_ge_atTop 1] with n hn hq ha h
  have pos : 0 < s n := Nat.pos_of_ne_zero (fun e => by simp [e] at hn; omega)
  calc
    _ ≤ k*(C*(c*s n)) := Nat.mul_le_mul_left _ (hq.trans (Nat.mul_le_mul_left _ hn))
    _ = k*C*c*s n := by ring
    _ ≤ 4*addr n (s n)*s n := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := (exact_scale _ _ pos).2.2.2.le

theorem boundary_exists {Q M q : ℕ → ℕ} (sep : negligible Q M)
    (C : ℕ) (scale : ∀ᶠ n in atTop, M n ≤ C*q n)
    (dyadic : ∀ n, ∃ a b : ℕ, Q n = 2^a ∧ q n = 2^b) :
    ∀ᶠ n in atTop, Q n ∣ q n := by
  filter_upwards [sep (C+1),scale] with n h e
  obtain ⟨a,b,ha,hb⟩ := dyadic n
  rw [ha, hb]
  apply pow_dvd_pow
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [ha,add_mul,one_mul] at h
  rw [hb] at e
  by_contra! bad
  have := Nat.mul_le_mul_left C bad.le
  have : 0 < 2^a := by positivity
  omega

-- Only available boundaries may be used. Both conclusions explicitly
-- require Q=o(M), supplied above for a linear lower envelope on s.
theorem fractional_width {Q M q W logs : ℕ → ℕ}
    (sep : negligible Q M) (C : ℕ) (scale : ∀ᶠ n in atTop, M n ≤ C*q n)
    (dyadic : ∀ n, ∃ a b : ℕ, Q n = 2^a ∧ q n = 2^b)
    (low : negligible logs q)
    (forced : ∀ᶠ n in atTop, Q n ∣ q n → q n ≤ 2*W n + logs n) :
    ∀ᶠ n in atTop, M n ≤ 4*C*W n := by
  filter_upwards [scale,boundary_exists sep C scale dyadic,low 2,forced] with n h cut e f
  have := f cut
  exact h.trans ((Nat.mul_le_mul_left C (show q n ≤ 4*W n by omega)).trans_eq (by ring))

theorem additive_saving {Q M q W poly T Δ : ℕ → ℕ}
    (sep : negligible Q M) (C : ℕ) (scale : ∀ᶠ n in atTop, M n ≤ C*q n)
    (dyadic : ∀ n, ∃ a b : ℕ, Q n = 2^a ∧ q n = 2^b)
    (bounded : ∀ᶠ n in atTop, T n ≤ C)
    (forced : ∀ᶠ n in atTop, Q n ∣ q n → Δ n ≤ T n*(2*W n + poly n)) :
    ∀ᶠ n in atTop, Δ n ≤ 2*C*(W n+poly n) := by
  filter_upwards [boundary_exists sep C scale dyadic,bounded,forced] with n cut h f
  apply (f cut).trans
  exact (Nat.mul_le_mul_right _ h).trans (by nlinarith)

theorem ratio_bound (a s Q w P H M k : ℕ) (lower : 4*a*s ≤ M)
    (shape : Q*P = M) (large : 40*k ≤ a) (cut : 96*k*w ≤ Q)
    (header : 16*k*(2*a+1) ≤ Q) (orders : 16*k*Nat.clog 2 H ≤ M) :
    4*k*bill a s w P H ≤ (3*k+1)*M := by
  have g := Nat.mul_le_mul_right s large
  have c := Nat.mul_le_mul cut (Nat.sub_le P 1)
  have b := Nat.mul_le_mul_right P header
  have l := Nat.mul_le_mul_left (3*k) lower
  unfold bill
  nlinarith

theorem limited_ratio (s Q w P H : ℕ → ℕ) (C : ℕ)
    (positive : ∀ᶠ n in atTop, 0 < s n)
    (shape : ∀ᶠ n in atTop, Q n*P n = 2^width n (s n))
    (reuse : ∀ᶠ n in atTop, addr n (s n)*w n ≤ C*Q n)
    (headers : negligible (fun n => 2*addr n (s n)+1) Q)
    (orders : negligible (fun n => Nat.clog 2 (H n)) (fun n => 2^width n (s n))) (k : ℕ) :
    ∀ᶠ n in atTop, 4*k*bill (addr n (s n)) (s n) (w n) (P n) (H n) ≤
      (3*k+1)*2^width n (s n) := by
  filter_upwards [positive,shape,reuse,headers (16*k),orders (16*k),
    address_grows s (40*k),address_grows s ((C+1)*(96*k))] with n p e u h o a b
  apply ratio_bound _ _ _ _ _ _ _ _ (exact_scale n _ p).2.2.2.le e a _ h o
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos C)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ b).trans (u.trans (Nat.mul_le_mul_right _ (by omega)))

theorem ladder (n : ℕ) : n ≤ 5*n ∧ n ≤ budget n ∧ n ≤ n^4 := by
  refine ⟨by omega,?_,Nat.le_self_pow (by decide) _⟩
  by_cases e : n = 0
  · omega
  have p : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
  have h : (n:ℝ) ≤ (budget n : ℝ) :=
    (Real.self_le_rpow_of_one_le p (by norm_num : (1:ℝ) ≤ 11/10)).trans (Nat.le_ceil _)
  exact_mod_cast h

theorem power_room (j : ℕ) :
    ∀ᶠ n in atTop, 2^(n+2*j*n) + n < 2^(budget n-n) := by
  obtain ⟨m,hm⟩ := power_slack 0 (4+2*(j:ℝ)) (by norm_num)
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 1] with n h pos
  have e := hm n h
  rw [add_zero,Real.rpow_one] at e
  have size : (4+2*j)*n ≤ budget n := by exact_mod_cast e
  rw [add_mul] at size
  have small : n < 2^(n+2*j*n) := (Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have exp := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show n+2*j*n+1 ≤ budget n-n by omega)
  rw [pow_succ] at exp
  omega

end RhoFloor.Track107
