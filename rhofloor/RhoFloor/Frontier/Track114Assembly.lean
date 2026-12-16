module
public import RhoFloor.Frontier.Track114Sharp
public import RhoFloor.Frontier.Track114Codes
public import RhoFloor.Frontier.Track114Prefix

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

theorem pascal_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (n+1+1), ((n+1).choose i:ℝ)*f i) =
    ∑ i ∈ range (n+1), (n.choose i:ℝ)*(f i+f (i+1)) := by
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,Nat.choose_zero_right,Nat.cast_one,
    add_mul,one_mul,mul_add,sum_add_distrib]
  rw [sum_range_succ (fun i => (n.choose (i+1):ℝ)*f (i+1)) n,
    Nat.choose_eq_zero_of_lt (by omega : n < n+1),Nat.cast_zero,zero_mul,
    sum_range_succ' (fun i => (n.choose i:ℝ)*f i) n,Nat.choose_zero_right,Nat.cast_one]
  ring

def checkpoints : ℕ → HistoryTree
  | 0 => .leaf
  | n+1 => .two (checkpoints n) (checkpoints n) (checkpoints n)

theorem checkpoint_sum (q : ℕ) (bill : ℕ → ℕ → ℝ) (f u : ℕ) :
    historySum bill (checkpoints q) f u =
    typeSum q (fun i j => bill (f+i) (u+j)) := by
  induction q generalizing f u with
  | zero => simp [historySum,checkpoints,typeSum]
  | succ q ih =>
    rw [checkpoints,historySum,ih,ih,ih]
    unfold typeSum
    simp only [mul_assoc,← mul_sum]
    rw [pascal_sum q (fun i => ∑ j ∈ range (i+1),
      (i.choose j:ℝ)*bill (f+(q+1+i)) (u+j))]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [pascal_sum i (fun j => bill (f+(q+1+(i+1))) (u+j))]
    simp only [mul_add,sum_add_distrib]
    rw [show f+1+(q+i) = f+(q+1+i) by omega,
      show f+2+(q+i) = f+(q+1+(i+1)) by omega]
    simp_rw [show ∀ j, u+1+j = u+(j+1) by intros; omega]
    ring

theorem sharp_history_clock :
    ∃ t : ℝ, mu < t ∧ t < 558/100000 ∧ forkMean t = 1 ∧
    (∀ (s : ℝ) (tree : HistoryTree), historySum (billAt s) tree 0 0 ≤ 2^(gamma t*s)) ∧
    ∀ q : ℕ, ∃ s : ℕ, 3*q ≤ s ∧ (2:ℝ)^(gamma t*s) ≤
      2*((q:ℝ)+1)^2*historySum (billAt s) (checkpoints q) 0 0 := by
  obtain ⟨t,a,b,root,one,_⟩ := root_exists
  have pos : 0 ≤ t := by unfold mu at a; linarith
  have le : t ≤ 1 := by linarith
  have z : Z t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by unfold delta eps; linarith)
  refine ⟨t,a,b,root,fun s tree => schedule s t tree pos le z one.le root.le,?_⟩
  intro q
  simpa only [checkpoint_sum,zero_add] using sharp_sequence t root pos le q

theorem quarter_rate : 1/8 ≤ 1-entropyQuarter := by
  have le : (2:ℝ)^3 ≤ 3^2 := by norm_num
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) le
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  unfold entropyQuarter
  linarith

theorem packed_rank (r N b q h p : ℕ)
    (capacity : ∀ C : Finset (Word (2^r)), separated (2^r/4) C →
      C.card ≤ 2^b*(2^N+1)^(4*q*2^h))
    (poly : 8*((b:ℝ)+4*q*Real.logb 2 (2^N+1)) ≤ 2^p) : r ≤ h+p := by
  obtain ⟨C,sep,lb⟩ := gilbert_varshamov r
  have size : 0 < C.card := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,Real.logb_zero] at lb
    exact (not_lt.mpr lb) (mul_pos (by linarith [quarter_rate]) (by positivity))
  have cap := transcript_bits _ _ _ _ _ size (capacity C sep)
  apply rank_pressure r h p (8*b) (8*4*q*Real.logb 2 (2^N+1)) (8*Real.logb 2 C.card)
  · linarith [mul_le_mul_of_nonneg_right quarter_rate (show 0 ≤ (2:ℝ)^r by positivity)]
  · linarith
  · linarith
  positivity

theorem binary_projection (N j d k t : ℕ) (ht : t+k = N)
    (Y : Type) [Fintype Y] (T : Cube N → Y) (inj : Function.Injective T)
    (size : Fintype.card Y ≤ 2^(2*j-d)) (hd : d ≤ 2*j) :
    3*N+d ≤ 2*(t+j)+2*k := by
  have := rank_deficit T inj size hd
  omega

theorem prefix_asymptotic (N k t L : ℕ) (big : 16*L+7 ≤ k)
    (thin : 2*L*k ≤ N)
    (bound : (k-7)*t ≤ (k-7)*k+(k+1)*N+2*k) :
    L*(2*(t+(N+1)/2)) ≤ L*(3*N)+3*N+L := by
  have e : (k-7)*(L*t) ≤ (k-7)*(L*k+L*N)+8*L*N+2*L*k := by
    have h := Nat.mul_le_mul_left L bound
    have v : k+1 = k-7+8 := by omega
    rw [v] at h
    nlinarith
  have d : L*t ≤ L*k+L*N+N := by
    by_cases hz : L = 0
    · simp [hz]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k-7 by omega)
    nlinarith [Nat.mul_le_mul_right N (show 8*L+1 ≤ k-7 by omega)]
  nlinarith [Nat.mul_le_mul_left L (show 2*((N+1)/2) ≤ N+1 by omega)]

end
end RhoFloor.Track114
