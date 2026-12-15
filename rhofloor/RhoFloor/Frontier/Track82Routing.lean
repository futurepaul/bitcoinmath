module

public import RhoFloor.Frontier.Track82Shift
public import RhoFloor.Frontier.Track82Rates

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72
variable {n k : ℕ}

/-- Single-chunk specialization, with no wraparound. -/
theorem cyclic_raw (hn : 0 < n) : Raw n (mu (2*n)) := by
  simpa using kw_raw hn (show 0 < 1 by decide) (Nat.sub_le (2*n) 1)
    (show 2*1-1 ≤ 2^(2*n) by exact Nat.one_le_two_pow)
    (mu_model (by omega))

theorem linear_shift [NeZero n] (g : Cube k → Fin n) (hk : 2^k = n)
    (C : ℕ) (h : ∀ m, 0 < m → mu m ≤ C*m) :
    MC (shiftBy g) ≤ (1+2*C)*n ∧ Tclean (cyclic g) ≤ 4*((1+2*C)*n) := by
  have hn := NeZero.pos n
  have e : 2^k-k-1+mu (2*n) ≤ (1+2*C)*n := by
    rw [hk]
    nlinarith [h (2*n) (by omega),show n-k-1 ≤ n by omega]
  exact ⟨(rotate_cost g (cyclic_raw hn)).trans e,
    (cyclic_cost g (cyclic_raw hn)).trans (Nat.mul_le_mul_left _ e)⟩

def rankBefore (a : ℕ → Bool) (d : Bool) (x : ℕ) :=
  ((range x).filter fun i => a i = d).card

def destination (a : ℕ → Bool) (m x : ℕ) :=
  (if a x then rankBefore a false m else 0) + rankBefore a (a x) x

theorem rank_step (a : ℕ → Bool) (d : Bool) (x : ℕ) :
    rankBefore a d (x+1) = rankBefore a d x + if a x = d then 1 else 0 := by
  simp [rankBefore,range_add_one,filter_insert]
  split <;> simp

theorem rank_growth (a : ℕ → Bool) (d : Bool) {x y : ℕ} (h : x ≤ y) :
    rankBefore a d x ≤ rankBefore a d y ∧ rankBefore a d y + x ≤ rankBefore a d x + y := by
  induction h with
  | refl => omega
  | step _ ih => rw [rank_step]; split <;> omega

theorem stable (a : ℕ → Bool) {x y : ℕ} (m : ℕ) (h : x < y) (he : a x = a y) :
    destination a m x < destination a m y ∧
    destination a m y - destination a m x ≤ y-x := by
  have p := rank_growth a (a x) (Nat.succ_le_of_lt h)
  rw [rank_step,ite_eq_left rfl] at p
  unfold destination
  rw [← he]
  omega

theorem split_range (a : ℕ → Bool) {x m : ℕ} (h : x < m) :
    destination a m x < m ∧ (destination a m x < rankBefore a false m ↔ a x = false) := by
  have he : rankBefore a false m + rankBefore a true m = m := by
    clear h
    induction m with
    | zero => rfl
    | succ m ih => rw [rank_step,rank_step]; cases a m <;> simp <;> omega
  have p := (rank_growth a (a x) (Nat.succ_le_of_lt h)).1
  rw [rank_step,ite_eq_left rfl] at p
  unfold destination
  cases g : a x <;> simp [g] at * <;> omega

theorem butterfly (a : ℕ → Bool) (m t : ℕ) {x y : ℕ} (h : x < y) (he : a x = a y)
    (hs : y-x < 2^(t+1)) (hd : 2^t ∣ destination a m y - destination a m x) :
    destination a m y = destination a m x + 2^t ∧
    destination a m y / 2^t % 2 ≠ destination a m x / 2^t % 2 := by
  obtain ⟨hu,hv⟩ := stable a m h he
  have ht : 0 < 2^t := by positivity
  rw [pow_succ] at hs
  obtain ⟨d,hd⟩ := hd
  have hd' : d = 1 := by
    have : d < 2 := Nat.lt_of_mul_lt_mul_left (by omega : 2^t*d < 2^t*2)
    rcases Nat.eq_zero_or_pos d with h|h
    · simp [h] at hd; omega
    omega
  rw [hd',mul_one] at hd
  have e : destination a m y = destination a m x + 2^t := by omega
  refine ⟨e,?_⟩
  rw [e,Nat.add_div_right _ ht]
  omega

theorem radix_work (n M : ℕ) :
    2*(∑ i ∈ range n, M*(n+1)*(i+1)) = M*n*(n+1)^2 := by
  have e (k : ℕ) : 2*(∑ i ∈ range k, (i+1)) = k*(k+1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,mul_add,ih]; ring
  rw [← mul_sum,← mul_assoc,mul_comm 2, mul_assoc,e]
  ring

theorem stations (j n : ℕ) (cap : Fin n → ℕ) (h : ∀ i, j ≤ cap i) :
    j*n^2 ≤ ∑ i, cap i * n := by
  apply le_trans _ (sum_le_sum (s := univ) (fun i _ => Nat.mul_le_mul_right n (h i)))
  simp; exact le_of_eq (by ring)

end RhoFloor.Track82
