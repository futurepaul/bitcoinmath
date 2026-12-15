module

public import RhoFloor.Frontier.Track77LogBounds
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section
noncomputable section
namespace RhoFloor.Track77
open Real Filter Topology

def pgEdges (q : ℝ) := (q+1)*(q^2+q+1)
def tri (d : ℝ) := (d+1)*(d+2)/2

theorem tri_choose (d : ℕ) : tri d = ((d+2).choose 2 : ℝ) := by
  rw [Nat.cast_choose_two,tri]
  push_cast
  ring

/-- Bidegree inclusion-exclusion for the two disjoint leading monomials. -/
def retained (r s d : ℝ) :=
  tri d ^ 2 - tri (d-1) * tri (d-r) - tri (d-1) * tri (d-s) +
    tri (d-r-1) * tri (d-s-1)

theorem koszul_identity (r s : ℝ) :
    retained r s ((r*s-1)/2) =
      pgEdges (r*s)/4 - (r+s)*((r*s)^2+1)/8 := by
  unfold retained tri pgEdges
  ring

theorem koszul_odd {r s d : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) (hd : 2*d+1 = r*s) :
    r+1 ≤ d ∧ s+1 ≤ d ∧
    retained r s d = pgEdges (r*s : ℝ)/4 - (r+s : ℝ)*((r*s : ℝ)^2+1)/8 ∧
    retained r s d < pgEdges (r*s : ℝ)/4 := by
  have e : 2*(d:ℝ)+1 = (r:ℝ)*s := by exact_mod_cast hd
  have h : retained r s d = pgEdges (r*s : ℝ)/4 - (r+s : ℝ)*((r*s : ℝ)^2+1)/8 := by
    rw [show (d:ℝ) = (r*s-1 : ℝ)/2 by linarith,koszul_identity]
  refine ⟨by nlinarith,by nlinarith,h,?_⟩
  rw [h]
  exact sub_lt_self _ (by positivity)

theorem untwisted_count (d : ℝ) : tri d ^ 2 - tri (d-1)^2 = (d+1)^3 := by
  unfold tri
  ring

theorem untwisted_failure {q : ℝ} (hq : 3 ≤ q) : ((q+1)/2)^3 < pgEdges q / 6 := by
  have h : 0 < (q+1)*(q-1)^2 := by
    have : 0 < q-1 := by linarith
    have : 0 < q := by linarith
    positivity
  unfold pgEdges
  linarith

/-- The even-field dimensions here are input numbers from the small tables. -/
theorem small_thresholds :
    6*1 < pgEdges 2 ∧ 6*9 < pgEdges 4 ∧ 6*82 < pgEdges 8 ∧
    retained 3 3 4 = 166 ∧ pgEdges 9 = 910 ∧ pgEdges 9 < 6 * retained 3 3 4 ∧
    (∀ r s : ℕ, 3 ≤ r → 3 ≤ s → r*s ≤ 9 → r = 3 ∧ s = 3) := by
  norm_num [pgEdges,retained,tri]
  intro r s hr hs h
  constructor <;> nlinarith

def rawGap (a E : ℝ) := 5*a/(E-a)
def paddedGap (a E : ℝ) := 7*a/(E+a)

theorem bh_ceilings {a E : ℝ} (ha : 0 < a) (h : a < E/4) :
    rawGap a E < 5/3 ∧ paddedGap a E < 7/5 ∧
    binary (rawGap a E) 5 < binary (5/3) 5 ∧ binary (5/3) 5 < 0.1587 ∧
    binary (paddedGap a E) 7 < binary (7/5) 7 ∧ binary (7/5) 7 < 0.0865 := by
  have m : 0 < E-a := by linarith
  have p : 0 < E+a := by linarith
  have h₁ : rawGap a E < 5/3 := (div_lt_iff₀ m).mpr (by linarith)
  have h₂ : paddedGap a E < 7/5 := (div_lt_iff₀ p).mpr (by linarith)
  refine ⟨h₁,h₂,?_,bh_raw_numeric,?_,bh_pad_numeric⟩
  · exact div_lt_div_of_pos_right (log_lt_log (div_pos (by positivity) m) h₁)
      (mul_pos (by norm_num) (log_pos (by norm_num)))
  · exact div_lt_div_of_pos_right (log_lt_log (div_pos (by positivity) p) h₂)
      (mul_pos (by norm_num) (log_pos (by norm_num)))

theorem retained_positive {r s : ℝ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    0 < retained r s ((r*s-1)/2) := by
  have hq : 0 < r*s := mul_pos (by linarith) (by linarith)
  have hu : r+s ≤ r*s := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hu (show 0 ≤ (r*s)^2 + 1 by positivity)
  rw [koszul_identity,pgEdges]
  linarith [show 0 < (r*s)^3 + 4*(r*s)^2 + 3*(r*s) + 2 by positivity]

theorem bh_odd_seed {r s d : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) (hd : 2*d+1 = r*s) :
    let a := retained r s d
    let E := pgEdges (r*s : ℝ)
    rawGap a E < 5/3 ∧ paddedGap a E < 7/5 ∧
    binary (rawGap a E) 5 < 0.1587 ∧ binary (paddedGap a E) 7 < 0.0865 := by
  have hp := retained_positive (r := (r:ℝ)) (s := (s:ℝ))
    (by exact_mod_cast hr) (by exact_mod_cast hs)
  have he : 2*(d:ℝ) + 1 = r*(s:ℝ) := by exact_mod_cast hd
  rw [show (r*s-1 : ℝ)/2 = d by linarith] at hp
  obtain ⟨a,b,c,e,f,g⟩ := bh_ceilings hp (koszul_odd hr hs hd).2.2.2
  exact ⟨a,b,c.trans e,f.trans g⟩

theorem pg9_causal :
    seedGap 1 157 5 (pgEdges 9 - 175) = 157/147 ∧
    seedGap 1 157 7 (pgEdges 9 - 175 + 2*157) = 1099/1049 ∧
    binary (157/147) 5 < 0.0205 ∧ binary (1099/1049) 7 < 0.0120 := by
  exact ⟨by norm_num [seedGap,pgEdges],by norm_num [seedGap,pgEdges],
    pg9_raw_numeric,pg9_pad_numeric⟩

def squareShare (x : ℝ) := retained x x ((x*x-1)/2) / pgEdges (x*x)

theorem square_share_limit : Tendsto squareShare atTop (𝓝 (1/4)) := by
  have z : Tendsto (fun x : ℝ => 1/4 - 1/x) atTop (𝓝 (1/4)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)/4)).sub
      (tendsto_const_nhds.div_atTop (a := (1:ℝ)) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' z tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    unfold squareShare
    rw [koszul_identity,le_div_iff₀ (by unfold pgEdges; positivity)]
    unfold pgEdges
    field_simp
    linarith [show 0 < 3*x^6 + 8*x^4 + 7*x^2 + 4 by positivity]
  · filter_upwards [eventually_gt_atTop 0] with x hx
    unfold squareShare
    rw [koszul_identity,div_le_iff₀ (by unfold pgEdges; positivity)]
    linarith [show 0 < (x+x)*((x*x)^2+1)/8 by positivity]

theorem square_gap_limits :
    Tendsto (fun x => rawGap (squareShare x) 1) atTop (𝓝 (5/3)) ∧
    Tendsto (fun x => paddedGap (squareShare x) 1) atTop (𝓝 (7/5)) := by
  have h := square_share_limit
  constructor
  · have t := (h.const_mul 5).div (h.const_sub 1) (by norm_num)
    norm_num at t
    exact t
  · have t := (h.const_mul 7).div (h.const_add 1) (by norm_num)
    norm_num at t
    exact t

end RhoFloor.Track77
