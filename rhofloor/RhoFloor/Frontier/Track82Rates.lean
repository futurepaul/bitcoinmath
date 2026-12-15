module

public import RhoFloor.Frontier.Track82Savings

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72
variable {n d : ℕ}

def heightBound : ℕ → ℕ
  | 0 => 1
  | h+1 => 2^heightBound h

theorem height_growth (h : ℕ) : h+1 ≤ heightBound h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [heightBound]
    exact Nat.lt_of_le_of_lt ih (Nat.lt_two_pow_self)

def logStar (n : ℕ) := Nat.find (show ∃ h, n ≤ heightBound h from
  ⟨n,(Nat.le_succ _).trans (height_growth _)⟩)

theorem logStar_spec (n : ℕ) : n ≤ heightBound (logStar n) ∧
    ∀ h, n ≤ heightBound h → logStar n ≤ h :=
  by
    have e : ∃ h, n ≤ heightBound h := ⟨n,(Nat.le_succ _).trans (height_growth _)⟩
    exact ⟨Nat.find_spec e,fun _ he => Nat.find_min' e he⟩

private theorem log_square (hn : 256 < n) : (Nat.clog 2 n + 2)^2 ≤ n := by
  have h (j : ℕ) (hj : 9 ≤ j) : 2*(j+2)^2 ≤ 2^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ 2]; nlinarith
  have hl : 9 ≤ Nat.clog 2 n := by
    by_contra! h'
    have := (width_ge n).trans (Nat.pow_le_pow_right (by decide)
      (show Nat.clog 2 n ≤ 8 by omega))
    omega
  have hh := width_lt (by omega : 1 < n)
  unfold width at hh
  have := h _ hl
  omega

theorem kw_step (hn : 256 < n) :
    ∃ k, 0 < k ∧ k ≤ Nat.clog 2 n+1 ∧ ∃ c, mu n ≤ c*mu k ∧ c*k ≤ 4*n := by
  let l := Nat.clog 2 n
  let s := l/2+1
  let k := 2*s-1
  let r := blocks n s
  have hh := log_square hn
  have hs : 2 ≤ s := by
    have hp : n ≤ 2^l := width_ge _
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show l ≤ 1 by unfold s at h; omega)
    omega
  have hl : l ≤ k ∧ k ≤ l+1 ∧ 0 < k := by unfold k s; omega
  have hr : 1 ≤ r := Nat.succ_pos _
  have hv : n ≤ s*r ∧ s*r < n+s := blocks_spec (by omega) (by omega)
  have he : s*s ≤ n := (Nat.mul_le_mul (show s ≤ l+2 by unfold s; omega)
    (show s ≤ l+2 by unfold s; omega)).trans (by rw [← sq]; exact hh)
  have hsr : s ≤ r := Nat.le_of_mul_le_mul_left (he.trans hv.1) (by omega)
  have hcard : 2*r-1 ≤ 2^k := by
    have a : 2*(r-1) ≤ s*(r-1) := Nat.mul_le_mul_right _ hs
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one] at a
    exact (show 2*r-1 ≤ n by omega).trans ((width_ge n).trans
      (Nat.pow_le_pow_right (by decide) hl.1))
  refine ⟨k,hl.2.2,hl.2.1,2*r-1,kronecker_winograd (by omega) (by omega : 0 < s)
    le_rfl hcard,?_⟩
  have h1 : k+1 = 2*s := by unfold k; omega
  have h2 : 2*r-1+1 = 2*r := by omega
  have eq : (2*r-1)*k + k + (2*r-1)+1 = 4*(s*r) := by
    calc
      _ = (2*r-1+1)*(k+1) := by ring
      _ = _ := by rw [h1,h2]; ring
  omega

theorem elementary_mu (h : ℕ) (hn : 0 < n) (hb : n ≤ 2*heightBound h) :
    mu n ≤ 24*n*4^h := by
  by_cases hu : n ≤ 256
  · obtain ⟨c,hc,r⟩ := raw_range hn hu
    exact (raw_bound hn r).trans (hc.trans ((show 12*n+12 ≤ 24*n by omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity))))
  induction h generalizing n with
  | zero => rw [heightBound] at hb; omega
  | succ h ih =>
    obtain ⟨k,hk,hl,c,hc,hm⟩ := kw_step (by omega : 256 < n)
    have hl' : Nat.clog 2 n ≤ heightBound h+1 := by
      apply (Nat.clog_le_iff_le_pow (by decide)).mpr
      rw [pow_succ']; exact hb
    have hl'' : k ≤ 2*heightBound h := by
      have a := height_growth h
      by_cases hh : h = 0
      · subst h; simp [heightBound] at hb; omega
      omega
    have he : mu k ≤ 24*k*4^h := by
      by_cases hp : k ≤ 256
      · obtain ⟨a,ha,r⟩ := raw_range hk hp
        exact (raw_bound hk r).trans (ha.trans ((show 12*k+12 ≤ 24*k by omega).trans
          (Nat.le_mul_of_pos_right _ (by positivity))))
      exact ih hk hl'' hp
    exact hc.trans ((Nat.mul_le_mul_left _ he).trans (by
      rw [pow_succ]; nlinarith [Nat.mul_le_mul_right (24*4^h) hm]))

theorem mc_rate (F : Cube n → Cube d) (hn : 1 ≤ n) (hd : d ≤ n+1) :
    4 * amort (fun j => mc (copies j F)) ≤ (debit n : ℝ) := by
  have h := rate_le (fun j => mc (copies j F)) (k := 2^n) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left h (by norm_num)) ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hc := Nat.mul_le_mul_left 4 (mc_le (batch F hn hd))
  have he := Nat.mul_le_mul_right (2*mu (n+1)) (count_exact hn).le
  exact_mod_cast hc.trans (show 4*(count n*mu (n+1)) ≤ debit n*2^n by
    unfold debit; nlinarith)

theorem clean_rate (F : Equiv.Perm (Cube n)) (hn : 1 ≤ n) :
    amort (cleanAt F) ≤ (debit n : ℝ) := by
  have h (G : Equiv.Perm (Cube n)) : MC (permCopies (2^n) G) ≤ count n*mu (n+1) :=
    (square_mc _).symm.le.trans (mc_le (batch G hn (by omega)))
  have hc := (bennett (permCopies (2^n) F)).2.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add (h F) (h F.symm)))
  refine (rate_le _ (k := 2^n) (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have he := Nat.mul_le_mul_right (2*mu (n+1)) (count_exact hn).le
  exact_mod_cast hc.trans (show 2*(count n*mu (n+1)+count n*mu (n+1)) ≤ debit n*2^n by
    unfold debit; nlinarith)

theorem scalar_improvement (f : Cube n → B) (hn : 70 ≤ n) :
    amort (costAt f) < poly n := by
  rw [poly,lt_div_iff₀ (by norm_num),mul_comm]
  exact (mc_rate (scalar f) (by omega) (by omega)).trans_lt (by exact_mod_cast beats_mc hn)

theorem reversible_improvement (F : Equiv.Perm (Cube n)) (hn : 29 ≤ n) :
    amort (cleanAt F) < (reversible n : ℝ) :=
  (clean_rate F (by omega)).trans_lt (by exact_mod_cast beats_clean hn)

theorem elementary_rate (hn : 1 ≤ n) : debit n ≤ 1056*n^2*4^logStar n := by
  have h := (logStar_spec n).1
  have hm := elementary_mu (n := n+1) (logStar n) (by omega) (by omega)
  unfold debit
  apply (Nat.mul_le_mul_left _ hm).trans
  have he := Nat.mul_le_mul (show 12*n+10 ≤ 22*n by omega) (show n+1 ≤ 2*n by omega)
  nlinarith [Nat.mul_le_mul_right (24*4^logStar n) he]

theorem linear_rate (C : ℕ) (h : ∀ m, 0 < m → mu m ≤ C*m) (hn : 1 ≤ n) :
    debit n ≤ 44*C*n^2 := by
  unfold debit
  apply (Nat.mul_le_mul_left _ (h _ (by omega))).trans
  have he := Nat.mul_le_mul (show 12*n+10 ≤ 22*n by omega) (show n+1 ≤ 2*n by omega)
  nlinarith [Nat.mul_le_mul_left C he]

end RhoFloor.Track82
