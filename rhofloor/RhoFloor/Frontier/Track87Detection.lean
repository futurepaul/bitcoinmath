module

public import RhoFloor.Frontier.Track87Fourier

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track72 Equiv Finset
open scoped Classical
variable {n k j b : ℕ}

private theorem exp_compare (h : 3*j ≤ 4*b) : (2:ℝ)^j ≤ Real.exp b := by
  have hl : (2:ℝ)^4 ≤ Real.exp 1 ^ 3 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3)
    norm_num
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [← pow_mul,mul_comm j]
  apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans
  rw [pow_mul,show Real.exp (b:ℝ) = Real.exp 1 ^ b by rw [← Real.exp_nat_mul,mul_one],
    ← pow_mul (Real.exp 1),mul_comm b,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hl _

private theorem sieve {D M C N X P : ℝ} (h : D*M ≤ C+M*(N*C*X))
    (hm : 4*P ≤ M) (hx : 4*P*N*X ≤ 1) (hp : 0 < P) (hc : 0 < C) :
    P*D < C := by
  have hM : 0 < M := by linarith
  apply lt_of_mul_lt_mul_right _ hM.le
  nlinarith only [mul_le_mul_of_nonneg_left h hp.le,mul_le_mul_of_nonneg_right hm hc.le,
    mul_le_mul_of_nonneg_right hx (mul_pos hc hM).le,mul_pos hc hM]

theorem detects_three (hn : k+5 ≤ n) (hm : bits n 1 k + 2 ≤ n.choose 3)
    (he : 3*(bits n 1 k + n + 3) ≤ 4*2^(n-k-4)) :
    ∃ F : Perm (Cube n), Layout.Detects F 3 k ∧ 2*n+k-5 ≤ Tclean F := by
  let b := 2^(n-k-4)
  have ht : 8*b = 2^(n-(k+1)) := by
    unfold b; rw [show (8:ℕ) = 2^3 by decide,← pow_add,show 3+(n-k-4) = n-(k+1) by omega]
  have h₁ : (4:ℝ)*2^bits n 1 k ≤ 2^(n.choose 3) := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : (4:ℝ)*2^bits n 1 k*(2^n+1)*Real.exp (-(b:ℝ)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    apply le_trans _ (exp_compare he)
    have hn' : (2:ℝ)^n+1 ≤ 2^(n+1) := by
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
    apply (mul_le_mul_of_nonneg_left hn' (by positivity)).trans
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add,← pow_add,
      show 2+bits n 1 k+(n+1) = bits n 1 k+n+3 by omega]
  obtain ⟨F,hF⟩ := avoid (n := n) (k := k) blind (by
    intro g hg
    obtain ⟨h₃,h₄⟩ := pool_weight (by omega : k+1 ≤ n) hg
    rw [← ht] at h₃ h₄
    have h₅ := fourier_count (by omega : 3 ≤ n) h₃ h₄ (by unfold b; positivity)
    have hc : 0 < (((2:ℕ)^n).choose (ones g).card : ℝ) :=
      by exact_mod_cast Nat.choose_pos (show (ones g).card ≤ 2^n by omega)
    exact_mod_cast sieve h₅ h₁ h₂ (by positivity) hc)
  have hd : Layout.Detects F 3 k := hF
  obtain ⟨C,hc,ht'⟩ := Tclean_spec F
  exact ⟨F,hd,by have := (moment_bound (by omega) hd C hc).2; omega⟩

theorem detection_endpoints :
    (∃ F : Perm (Cube 28), Layout.Detects F 3 14 ∧ 65 ≤ Tclean F) ∧
    (∃ F : Perm (Cube 128), Layout.Detects F 3 109 ∧ 360 ≤ Tclean F) :=
  ⟨detects_three (by decide) (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide) (by decide),
   detects_three (by decide) (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide) (by decide)⟩

private theorem cubic_room (hn : 32 ≤ n) (hk : k ≤ n) :
    bits n 1 k + 2 ≤ n.choose 3 ∧ 3*(bits n 1 k + n + 3) ≤ 16*n^2 := by
  have h : bits n 1 k ≤ 3*n^2+3*n+1 := by
    unfold bits
    nlinarith [Nat.mul_le_mul hk (by omega : 2*n+k+1 ≤ 2*n+n+1)]
  have hh := Nat.choose_succ_right_eq n 2
  have hg := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right] at hg
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 32+x-2 = 30+x by omega] at hh
  rw [show 32+x-1 = 31+x by omega] at hg
  constructor
  · nlinarith [congrArg (· * (30+x)) hg,Nat.zero_le (x^3)]
  nlinarith

theorem near_three (hn : 32 ≤ n) :
    ∃ F : Perm (Cube n), Layout.Detects F 3 (n-(2*Nat.clog 2 n+6)) ∧
      3*n-(2*Nat.clog 2 n+11) ≤ Tclean F := by
  let l := Nat.clog 2 n
  let k := n-(2*l+6)
  have hu : l*4 ≤ n := log_bound (t := 5) (by decide) (by decide) (by omega) (by decide)
  obtain ⟨hm,he⟩ := cubic_room hn (show k ≤ n by unfold k; omega)
  have hp := Nat.pow_le_pow_left (width_ge n) 2
  have hx : 3*(bits n 1 k+n+3) ≤ 4*2^(n-k-4) := by
    apply he.trans
    rw [show n-k-4 = 2*l+2 by unfold k; omega,pow_add,mul_comm 2 l,pow_mul]
    change n^2 ≤ (2^l)^2 at hp
    omega
  obtain ⟨F,hF,ht⟩ := detects_three (by unfold k; omega) hm hx
  refine ⟨F,hF,?_⟩
  change 3*n-(2*l+11) ≤ _
  unfold k at ht
  omega

end RhoFloor.Track87
