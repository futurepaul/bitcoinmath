module

public import RhoFloor.Frontier.Track71Flow
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

namespace RhoFloor.Track71
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
local notation "N" => (Fintype.card V : ℝ)

def crossing (S : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (u ∈ S) ^^ decide (v ∈ S),fun _ _ => Bool.xor_comm _ _⟩

def cutCard (G : UGraph V) (S : Finset V) :=
  #((edgeSet G).filter (fun e => crossing S e))

def edgeEnergy (x : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => (x u - x v)^2,fun _ _ => by ring⟩

def laplacianQuad (G : UGraph V) (x : V → ℝ) :=
  ∑ e ∈ edgeSet G, edgeEnergy x e

def HasLaplacianGap (G : UGraph V) (gap : ℝ) :=
  ∀ x : V → ℝ, ∑ v, x v = 0 → gap * (∑ v, (x v)^2) ≤ laplacianQuad G x

def centeredInd (S : Finset V) (v : V) : ℝ :=
  (if v ∈ S then 1 else 0) - #S / N

theorem ind_sum (S : Finset V) : (∑ v : V, if v ∈ S then (1 : ℝ) else 0) = #S := by
  rw [sum_boole]
  simp

theorem centeredInd_sum_zero (S : Finset V) : ∑ v, centeredInd S v = 0 := by
  by_cases h : N = 0
  · have hs : (#S : ℝ) = 0 := le_antisymm
      (h ▸ (show (#S : ℝ) ≤ N by exact_mod_cast card_le_univ S)) (by positivity)
    simp only [centeredInd,ind_sum,hs,zero_div,sub_zero]
  · simp only [centeredInd,sum_sub_distrib,ind_sum,sum_const,card_univ,nsmul_eq_mul]
    field_simp
    ring

theorem centeredInd_norm_sq (S : Finset V) :
    ∑ v, (centeredInd S v)^2 = #S * (N - #S) / N := by
  have h (v : V) : (centeredInd S v)^2 =
      (if v ∈ S then (1 : ℝ) else 0) * (1 - 2 * #S / N) + (#S / N)^2 := by
    unfold centeredInd
    split <;> ring
  simp only [h,sum_add_distrib,← sum_mul,ind_sum,sum_const,card_univ,nsmul_eq_mul]
  by_cases hn : N = 0
  · have hs : (#S : ℝ) = 0 := le_antisymm
      (hn ▸ (show (#S : ℝ) ≤ N by exact_mod_cast card_le_univ S)) (by positivity)
    simp [hs]
  · field_simp
    ring

theorem laplacianQuad_centeredInd (G : UGraph V) (S : Finset V) :
    laplacianQuad G (centeredInd S) = cutCard G S := by
  unfold laplacianQuad cutCard
  rw [← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  induction e using Sym2.inductionOn with
  | _ u v =>
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp [crossing,edgeEnergy,centeredInd,hu,hv]

theorem fiedler_cut_lower_bound {G : UGraph V} {gap : ℝ} (hg : HasLaplacianGap G gap)
    (S : Finset V) : gap * #S * (N - #S) ≤ N * cutCard G S := by
  have h := hg _ (centeredInd_sum_zero S)
  rw [centeredInd_norm_sq,laplacianQuad_centeredInd,← mul_div_assoc,← mul_assoc] at h
  rcases (show 0 ≤ N by positivity).eq_or_lt with he|hp
  · have hs : (#S : ℝ) = 0 := le_antisymm
      (he.symm ▸ (show (#S : ℝ) ≤ N by exact_mod_cast card_le_univ S)) (by positivity)
    simp [hs,← he]
  · rw [mul_comm N]
    exact (div_le_iff₀ hp).mp h

variable [LinearOrder V]

abbrev VertexPair (V : Type) [LinearOrder V] := {p : V × V // p.1 < p.2}

def allPairs (p : VertexPair V) := p.val

def distanceSum (G : UGraph V) : ℕ :=
  ∑ p : VertexPair V, G.simple.dist p.val.1 p.val.2

def avgDistance (G : UGraph V) : ℝ := 2 * distanceSum G / (N * (N - 1))

/-- Every nontrivial cut and every positive feasible all-pairs flow.
Taking the minimum cut ratio and maximum flow preserves this estimate. -/
theorem fiedler_flow_cut_ratio_ge {G : UGraph V} {d : ℕ} {lam2 : ℝ}
    (hd : 0 < d) (reg : ∀ v, deg G v = d) (hl : lam2 ≤ d)
    (hg : HasLaplacianGap G (d - lam2)) {rate : ℚ} (hr : 0 < rate)
    (F : MCFlow G allPairs rate) (S : Finset V) (hs : 0 < #S) (ht : #S < Fintype.card V) :
    (N - 1) / N * (1 - lam2 / d) * avgDistance G ≤
      ((cutCard G S : ℝ) / (#S * (N - #S))) / rate := by
  have hS : (0 : ℝ) < #S := by exact_mod_cast hs
  have hT : (#S : ℝ) < N := by exact_mod_cast ht
  have hn : 0 < N := hS.trans hT
  have hn' : 0 < N - 1 := by
    have : (1 : ℝ) ≤ #S := by exact_mod_cast hs
    linarith
  have hd' : (0 : ℝ) < d := by positivity
  have hr' : (0 : ℝ) < rate := by exact_mod_cast hr
  have hm : rate * (distanceSum G : ℚ) ≤ #(edgeSet G) :=
    flow_metric_bound F _ fun _ w => SimpleGraph.dist_le w
  have hm' : (rate : ℝ) * distanceSum G ≤ #(edgeSet G) := by exact_mod_cast hm
  have he := handshaking G
  simp only [reg,sum_const,card_univ,smul_eq_mul] at he
  have he' : 2 * (#(edgeSet G) : ℝ) = N * d := by exact_mod_cast he
  have hflow : (rate : ℝ) * (2 * distanceSum G) ≤ N * d := by linarith
  calc
    _ ≤ (d - lam2) / N / rate := by
      have hw := mul_le_mul_of_nonneg_left hflow (sub_nonneg.mpr hl)
      unfold avgDistance
      field_simp
      linarith
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hr'.le
      rw [div_le_div_iff₀ hn (mul_pos hS (sub_pos.mpr hT)),← mul_assoc,mul_comm _ N]
      exact fiedler_cut_lower_bound hg S

end
end RhoFloor.Track71
