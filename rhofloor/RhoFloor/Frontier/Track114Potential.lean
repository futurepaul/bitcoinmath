module
public import RhoFloor.Frontier.Track114Root
public import RhoFloor.Frontier.Track114History

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

def high (s f u : ℝ) := s-f-delta*u
def low (s f u : ℝ) := u+rawBill (s-u) f+f
def gamma (t : ℝ) := 1-t*eps

theorem leaf_prices (s f u : ℝ) :
    high s f u = (s-u-f)+18221*u/20000 ∧
    low s f u = u+1427*(s-u)/1500+(1+nu)*f ∧
    low s f u-high s f u = -eps*s+(2+nu)*f+(eps+delta)*u := by
  unfold high low rawBill eps delta
  exact ⟨by ring,by ring,by ring⟩

theorem saving :
    gamma mu = 149959339/150000000 ∧
    (1278/1000)*(446607/2106926607) < 1-gamma mu ∧
    1-gamma mu < (1280/1000)*(446607/2106926607) := by norm_num [gamma,eps,mu]

inductive HistoryTree where
  | leaf
  | idle (rest : HistoryTree)
  | known (rest : HistoryTree)
  | one (active inactive : HistoryTree)
  | two (early late inactive : HistoryTree)

def historySum (bill : ℕ → ℕ → ℝ) : HistoryTree → ℕ → ℕ → ℝ
  | .leaf, f, u => bill f u
  | .idle x, f, u => historySum bill x f (u+1)
  | .known x, f, u => historySum bill x f u
  | .one x y, f, u => historySum bill x (f+1) u + historySum bill y (f+1) (u+1)
  | .two x y z, f, u => historySum bill x (f+1) u + historySum bill y (f+2) u +
      historySum bill z (f+2) (u+1)

theorem probability_mass (tree : HistoryTree) (f u : ℕ) :
    historySum (fun i _ => (1/2)^i) tree f u = (1/2)^f := by
  induction tree generalizing f u <;> simp_all [historySum,pow_succ] <;> ring

theorem moment_induction (b z c : ℝ) (hb : 0 ≤ b) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (idle : z ≤ 1) (one : b*(1+z)/2 ≤ 1) (two : b/2+b^2*(1+z)/4 ≤ 1)
    (bill : ℕ → ℕ → ℝ) (leaf : ∀ f u, bill f u ≤ c*(b/2)^f*z^u)
    (tree : HistoryTree) (f u : ℕ) :
    historySum bill tree f u ≤ c*(b/2)^f*z^u := by
  induction tree generalizing f u with
  | leaf => exact leaf _ _
  | known _ ih => exact ih _ _
  | idle _ ih =>
    apply (ih f (u+1)).trans
    rw [pow_succ,← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) idle
  | one _ _ ix iy =>
    apply (add_le_add (ix (f+1) u) (iy (f+1) (u+1))).trans
    simp only [pow_succ]
    convert mul_le_of_le_one_right (show 0 ≤ c*(b/2)^f*z^u by positivity) one using 1
    ring
  | two _ _ _ ix iy iz =>
    apply (add_le_add (add_le_add (ix (f+1) u) (iy (f+2) u)) (iz (f+2) (u+1))).trans
    simp only [pow_succ]
    convert mul_le_of_le_one_right (show 0 ≤ c*(b/2)^f*z^u by positivity) two using 1
    ring

def billAt (s : ℝ) (f u : ℕ) := (2:ℝ)^min (high s f u) (low s f u)

theorem change_law (t s : ℝ) (f u : ℕ) :
    (2:ℝ)^((1-t)*high s f u+t*low s f u) =
      (2:ℝ)^(gamma t*s)*(B t/2)^f*(Z t)^u := by
  unfold B Z
  rw [show (2:ℝ)^((2+nu)*t)/2 = 2^((2+nu)*t-1) by rw [Real.rpow_sub (by norm_num),Real.rpow_one],
    ← Real.rpow_mul_natCast (by norm_num),← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
  congr 1
  unfold gamma high low rawBill
  ring

theorem schedule (s t : ℝ) (tree : HistoryTree) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (idle : Z t ≤ 1) (one : B t*(1+Z t)/2 ≤ 1) (two : forkMean t ≤ 1) :
    historySum (billAt s) tree 0 0 ≤ 2^(gamma t*s) := by
  have h (f u : ℕ) : billAt s f u ≤ (2:ℝ)^(gamma t*s)*(B t/2)^f*Z t^u := by
    rw [← change_law]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have a := min_le_left (high s f u) (low s f u)
    have b := min_le_right (high s f u) (low s f u)
    linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht'),mul_le_mul_of_nonneg_left b ht]
  simpa using moment_induction (B t) (Z t) _ (by unfold B; positivity)
    (by unfold Z; positivity) (by positivity) idle one two _ h tree 0 0

theorem count_pairs (s : ℝ) (tree : HistoryTree) :
    historySum (billAt s) tree 0 0 ≤ 2^(149959339/150000000*s) := by
  rw [← saving.1]
  exact schedule s mu tree (by norm_num [mu]) (by norm_num [mu]) strict_slack.2.2.le
    strict_slack.1.le (by linarith [strict_slack.2.1])

theorem checkpoint : ∀ a b c : Bit, a*b+(a+1)*b = b ∧ a*c+(a+1)*c = c := by
  unfold Bit
  decide

def exposure (b c : Bit) : ℕ × ℕ :=
  if b = 1 then (1,0) else if c = 1 then (2,0) else (2,1)

theorem checkpoint_law :
    #{p : Bit × Bit | exposure p.1 p.2 = (1,0)} = 2 ∧
    #{p : Bit × Bit | exposure p.1 p.2 = (2,0)} = 1 ∧
    #{p : Bit × Bit | exposure p.1 p.2 = (2,1)} = 1 := by
  unfold Bit
  decide +kernel

theorem translated_sources (q : ℕ) (a : Bit) (want : Fin q → ℕ × ℕ)
    (ok : ∀ i, want i = (1,0) ∨ want i = (2,0) ∨ want i = (2,1)) :
    ∃ b c : Cube q, ∀ i,
      exposure (a*b i+(a+1)*b i) (a*c i+(a+1)*c i) = want i := by
  refine ⟨fun i => if want i = (1,0) then 1 else 0,
    fun i => if want i = (2,0) then 1 else 0,fun i => ?_⟩
  have eq (x : Bit) : a*x+(a+1)*x = x := (checkpoint a x x).1
  simp only [eq]
  rcases ok i with h|h|h <;> rw [h] <;> unfold Bit <;> decide

end
end RhoFloor.Track114
