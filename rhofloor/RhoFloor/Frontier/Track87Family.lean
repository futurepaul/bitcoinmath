module

public import RhoFloor.Frontier.Track82Family

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track82 Finset

variable {n q m b L w : ℕ}

private theorem join_rows (u v : ℕ) :
    (512*u).choose (3*u) * (512*v).choose (3*v) ≤ (512*(u+v)).choose (3*(u+v)) := by
  rw [Nat.mul_add,Nat.mul_add 3,Nat.add_choose_eq]
  exact single_le_sum (s := antidiagonal (3*u+3*v)) (a := (3*u,3*v))
    (f := fun ij : ℕ × ℕ => (512*u).choose ij.1 * (512*v).choose ij.2)
    (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr rfl)

private theorem chunks (a e : ℕ) (h : 2^e ≤ ((512*a).choose (3*a))^10) (t : ℕ) :
    2^(e*t) ≤ ((512*(a*t)).choose (3*(a*t)))^10 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ a,Nat.mul_succ e,pow_add]
    exact (Nat.mul_le_mul ih h).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left (join_rows ..) _)

theorem rows (hn : 512*q ≤ n) (hl : 10*Nat.clog 2 n+119 ≤ q) :
    2^(2*(13*q))*width n ≤ n.choose (3*q) := by
  have h₁ := chunks 8 2088 (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel) (q/8)
  have h₂ := chunks 1 244 (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel) (q%8)
  have h := Nat.mul_le_mul h₁ h₂
  rw [← pow_add,← mul_pow] at h
  replace h := h.trans (Nat.pow_le_pow_left (join_rows ..) 10)
  rw [show 8*(q/8)+1*(q%8) = q by omega] at h
  apply le_trans _ (Nat.choose_le_choose _ hn)
  unfold width
  rw [← pow_add]
  by_contra! he
  have ht := Nat.pow_lt_pow_left he (by decide : (10:ℕ) ≠ 0)
  rw [← pow_mul] at ht
  exact ht.not_ge ((Nat.pow_le_pow_right (by decide) (by omega)).trans h)

set_option exponentiation.threshold 11000 in
theorem tags (hn : n ≤ 512*(q+1)) :
    (ball n (13*q+1)).card ≤ 2^(1749*q/20+26) := by
  have h (j) (hj : n ≤ j) :
      (ball n (13*q+1)).card * 38^j ≤ 38^(13*q+1)*39^j := by
    induction hj with
    | refl => exact ball_bound _ _ 38 (by decide)
    | step _ ih =>
      rw [pow_succ,pow_succ 39,← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul ih (by decide)
  have auxiliary (A C D E : ℕ) (u : (A*C)^20 ≤ 2^1749 * D^20) (v : E*C ≤ 2^25 * D)
      (he : (ball n (13*q+1)).card^20 * D^((q+1)*20) ≤ ((A*C)^20)^q * (E*C)^20) :
      (ball n (13*q+1)).card^20 * D^((q+1)*20) ≤ 2^(1749*q+25*20)*D^((q+1)*20) := by
    have hb := he.trans (Nat.mul_le_mul (Nat.pow_le_pow_left u q) (Nat.pow_le_pow_left v 20))
    rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add, show 20*q+20 = (q+1)*20 by ring] at hb
    exact hb
  have he := Nat.pow_le_pow_left (h _ hn) 20
  rw [pow_mul 38 512, mul_pow,← pow_mul (38^512), pow_succ 38  (13*q), pow_mul 39,
    pow_succ (39^512), pow_mul 38 13, mul_mul_mul_comm, ← mul_pow, mul_pow _ _ 20,
    ← pow_mul (38^13*39^512), mul_comm q 20, pow_mul (38^13*39^512)] at he
  have hb := auxiliary (38^13) (39^512) (38^512) 38 (by decide +kernel) (by decide +kernel) he
  by_contra! hc
  have ht := Nat.pow_lt_pow_left hc (by decide : (20:ℕ) ≠ 0)
  rw [← pow_mul] at ht
  exact ht.not_ge ((Nat.le_of_mul_le_mul_right hb (by positivity)).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem room (hm : 28 ≤ m) (hl : 6*m+43 ≤ q)
    (hb : 2269*q/20 + m + 18 < m*b) (hu : m*b ≤ 2269*q/20 + 2*m + 18)
    (hL : L = (35*b+18)/19) (hw : w = (11*m+4)/5) :
    2*(13*q+1) < (L-b)*(w/8+1) ∧ L*w + 45*q + 5 ≤ 512*q := by
  have ha := Nat.mul_le_mul (show 16*b ≤ 19*(L-b) by omega) (show 11*m ≤ 40*(w/8+1) by omega)
  have hc : 176*(m*b) ≤ 760*((L-b)*(w/8+1)) := by convert ha using 1 <;> ring
  have hw' : 31*w ≤ 69*m := by
    by_cases he : 31 ≤ m
    · omega
    interval_cases m <;> omega
  have hd := Nat.mul_le_mul (show 19*L ≤ 35*b+18 by omega) hw'
  have hf : 589*(L*w) ≤ 2415*(m*b)+1242*m := by convert hd using 1 <;> ring
  omega

def tenPlan (hn : 262144 ≤ n) : Plan n (3*(n/512)) (13*(n/512)) := by
  let q := n/512
  let l := Nat.clog 2 n
  let m := l+10
  let b := (2269*q/20+m+18)/m + 1
  have hq : 512 ≤ q := by unfold q; omega
  have hqn : 512*q ≤ n ∧ n ≤ 512*(q+1) := by unfold q; omega
  have hl : 10*l+119 ≤ q := by
    have h : l*8192 ≤ n := log_bound (t := 20) (by decide) (by decide) (by omega) (by decide)
    omega
  have hp : n ≤ 2^l := width_ge _
  have hm : 28 ≤ m := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show l ≤ 17 by unfold m at h; omega)
    omega
  have hm' : 0 < m := by omega
  have hb : 2269*q/20+m+18 < m*b := Nat.lt_mul_div_succ _ hm'
  have hu : m*b ≤ 2269*q/20+2*m+18 := by
    unfold b; rw [Nat.mul_succ]; have := Nat.mul_div_le (2269*q/20+m+18) m; omega
  have hb' : b ≤ m*b := Nat.le_mul_of_pos_left _ hm'
  have hs : 1024*n ≤ 2^m := by unfold m; rw [pow_add,mul_comm]; exact Nat.mul_le_mul_right _ hp
  have htag : 2^(2*(13*q))*width n*((ball n (13*q+1)).card*3) ≤ 2^(m*b) := by
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (tags hqn.2) (show 3 ≤ 2^2 by decide))).trans
    change 2^(2*(13*q))*2^l*(2^(1749*q/20+26)*2^2) ≤ _
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have : m = l+10 := rfl; omega)
  obtain ⟨hd,hr⟩ := room hm (by unfold m; omega : 6*m+43 ≤ q) hb hu rfl rfl
  exact allocate hm' (by omega) (gv_eight hm' (by omega)) hd
    (rows hqn.1 hl) htag (by omega) (by omega) (by omega)

theorem ten_family (hn : 262144 ≤ n) :
    let L := tenPlan hn
    L.backward = L.family⁻¹ ∧ Equiv.Perm.sign L.family = 1 ∧
    2*n + 10*(n/512) - 2 ≤ Tclean L.family ∧
    ∀ C : CleanToffoliCircuit n, C.computes L.family →
      2*n + 10*(n/512) - 2 ≤ C.toffolis := by
  let L := tenPlan hn
  have h (C : CleanToffoliCircuit n) (hc : C.computes L.family) :=
    (moment_bound L.window (L.detects (by omega)) C hc).2
  obtain ⟨C,hc,ht⟩ := Tclean_spec L.family
  refine ⟨Plan.inverse_eq ..,Plan.even ..,?_,?_⟩
  · exact le_trans (by have := h C hc; omega) ht.le
  · intro D hd
    have := h D hd
    omega

theorem endpoints :
    2*262144+10*(262144/512)-2 = 529406 ∧ 2*262144+9*(262144/512)-2 = 528894 := by decide

end RhoFloor.Track87
