module

public import RhoFloor.Frontier.Track77LogBounds
public import RhoFloor.Frontier.Track77Swap

@[expose] public section
noncomputable section
namespace RhoFloor.Track77
open Real Filter Topology Finset

/-- Signed time increments, in traversal order. -/
def backward (l : List ℤ) := (l.map fun z => max (-z) 0).sum
def spans (l : List ℤ) := (l.map fun z => |z|).sum

theorem temporal_identity (l : List ℤ) : spans l = l.sum + 2 * backward l := by
  induction l with
  | nil => simp [spans,backward]
  | cons z l ih =>
    change |z| + spans l = z + l.sum + 2 * (max (-z) 0 + backward l)
    rw [ih,abs_eq_max_neg]
    omega

/-- A feasible unmarked bypass of backward span one caps a shortest distance. -/
theorem unit_bypass (l : List ℤ) (D dist : ℤ) (h : l.sum = D+1)
    (hb : backward l = 1) (hu : dist ≤ spans l) : spans l = D+3 ∧ dist ≤ D+3 := by
  rw [temporal_identity,h,hb] at *
  omega

def wireGap (N k D g : ℝ) := (N*(D+1)+2*k)/(N*(D+1)+4*g)

theorem wire_base {N k D g : ℝ} (hk : 0 < k) (hn : 2*k ≤ N)
    (hd : 0 ≤ D) (hg : 0 ≤ g) : wireGap N k D g ≤ 1 + 1/(D+1) := by
  have hp : 0 < N := by linarith
  unfold wireGap
  calc
    _ ≤ (N*(D+1)+2*k)/(N*(D+1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ ≤ 1 + 1/(D+1) := by field_simp; linarith

theorem tier_one {N k D g : ℝ} (hk : 0 < k) (hn : 2*k ≤ N)
    (hd : 1 ≤ D) (hg : 0 ≤ g) : wireGap N k D g ≤ 3/2 := by
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ D+1 by linarith)
  linarith [wire_base hk hn (by linarith : 0 ≤ D) hg]

/-- Sequential count for a bank of pair-local implementations. -/
theorem tier_two {k : ℕ} (l : Fin k → List Shear)
    (h : ∀ i x y, shearRun (l i) (x,y) = (-y,x))
    {N g : ℝ} (hk : 0 < k) (hn : 2*k ≤ N) (hg : 0 ≤ g) :
    let M := ∑ i, (l i).length
    3*k ≤ M ∧ wireGap N k M g ≤ 1 + 1/(3*k+1) := by
  intro M
  have hM : 3*k ≤ M := by
    simpa [M,mul_comm] using sum_le_sum (s := univ) fun i _ => signed_swap_minimum _ (h i)
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨hM,(wire_base hp hn (Nat.cast_nonneg M) hg).trans ?_⟩
  have hc : 3*(k:ℝ) ≤ M := by exact_mod_cast hM
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem wire_exponent {γ b D : ℝ} (hd : 3 ≤ D) (hb : D+1 ≤ b)
    (hp : 0 < γ) (h : γ ≤ 1 + 1/(D+1)) :
    4 ≤ b ∧ γ ≤ 5/4 ∧ binary γ b ≤ binary (5/4) 4 ∧ binary (5/4) 4 < 0.0805 := by
  have b4 : 4 ≤ b := by linarith
  have g : γ ≤ 5/4 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4)
      (show 4 ≤ D+1 by linarith)]
  refine ⟨b4,g,?_,wire_numeric⟩
  have l := log_pos (show (1:ℝ) < 4 by norm_num)
  have lb := log_le_log (by norm_num) b4
  exact (div_le_div_of_nonneg_right (log_le_log hp g)
    (show 0 ≤ 2*log b by linarith)).trans (div_le_div_of_nonneg_left
      (log_nonneg (by norm_num)) (by positivity) (by linarith))

theorem tier_three {V : Type} (l : List (Layer V)) {i j : V} (hne : i ≠ j)
    (h : ∀ x, layersRun l x i = -x j ∧ layersRun l x j = x i)
    {N k g b : ℝ} (hk : 0 < k) (hn : 2*k ≤ N) (hg : 0 ≤ g) (hb : l.length+1 ≤ b) :
    3 ≤ l.length ∧ 4 ≤ b ∧ wireGap N k l.length g ≤ 5/4 ∧
    binary (wireGap N k l.length g) b ≤ binary (5/4) 4 ∧ binary (5/4) 4 < 0.0805 := by
  have hd := signed_swap_depth l hne h
  have hp : 0 < N := by linarith
  exact ⟨hd,wire_exponent (by exact_mod_cast hd : (3:ℝ) ≤ l.length) hb
    (by unfold wireGap; positivity) (wire_base hk hn (by positivity) hg)⟩

theorem tier_four (D : ℕ → ℝ) (h : Tendsto D atTop atTop) :
    Tendsto (fun j => binary (1+1/(D j+1)) (D j+1)) atTop (𝓝 0) := by
  have t : Tendsto (fun j => D j + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) h
  have u := (tendsto_const_nhds.div_atTop (a := (1:ℝ)) t).const_add 1
  rw [add_zero] at u
  exact (u.log one_ne_zero).div_atTop
    ((tendsto_log_atTop.comp t).const_mul_atTop (by norm_num : (0:ℝ) < 2))

def duration (h : ℕ) := 2 * 3 ^ (2^h)
def separation (h : ℕ) := 5 ^ (2^h)

theorem hwz_threshold :
    (∀ h : Fin 3, separation h ≤ 24 * duration h) ∧
    24 * duration 3 = 314928 ∧ separation 3 = 390625 ∧ 24 * duration 3 < separation 3 := by
  decide +kernel

theorem hwz_depth_limit (D : ℕ → ℝ) (h : ∀ j, 12*(duration j : ℝ) ≤ D j) :
    Tendsto (fun j => binary (1+1/(D j+1)) (D j+1)) atTop (𝓝 0) := by
  apply tier_four
  apply tendsto_atTop_mono h
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
  simpa [duration,Function.comp_def] using
    (ht.const_mul_atTop (by norm_num : (0:ℝ) < 2)).const_mul_atTop
      (by norm_num : (0:ℝ) < 12)

theorem product_wire_collapse {N k M g : ℝ} (hk : 0 ≤ k) (hn : 3*k < N) (hg : 1 ≤ g) :
    N*(M+1) + 2*k/N < N*(M+1) + 2/3 ∧ N*(M+1) + 2/3 < N*(M+1) + 4*g := by
  constructor
  · apply add_lt_add_right
    rw [div_lt_iff₀ (by linarith : 0 < N)]
    linarith
  · linarith

end RhoFloor.Track77
