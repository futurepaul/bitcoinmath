module
public import RhoFloor.Frontier.Track101Forest
public import RhoFloor.Frontier.Track101Transport
public import RhoFloor.Frontier.Track101Energy
public import RhoFloor.Frontier.Track101Metric
public import RhoFloor.Frontier.Track101Retention
public import RhoFloor.Frontier.Track101Packing
public import RhoFloor.Frontier.Track101Fourier
public import RhoFloor.Frontier.Track101Schedule

@[expose] public section
noncomputable section
namespace RhoFloor.Track101
open Finset Real Filter Topology

abbrev Record := List (ℕ × ℕ × ℕ) × List (List Bool) × List ℕ

def Valid (cap : ℕ) (charges : List ℕ) (stream : List (List Bool)) (rows : List ℕ)
    (c : Record) : Prop :=
  NextFit cap 0 0 0 charges c.1 ∧ c.2.1.map List.length = stream.map List.length ∧
  c.2.1.flatten = stream.flatten ∧ c.2.2.Perm rows ∧ c.2.2.Pairwise (· ≤ ·)

theorem unique_certificate (cap : ℕ) (charges : List ℕ) (stream : List (List Bool))
    (rows : List ℕ) : ∃! c, Valid cap charges stream rows c := by
  obtain ⟨bins,hb,ub⟩ := next_fit cap charges 0 0 0
  obtain ⟨sorted,hs,us⟩ := stable_sort rows
  refine ⟨(bins,stream,sorted),⟨hb,rfl,rfl,hs⟩,?_⟩
  rintro ⟨b,s,r⟩ ⟨h1,h2,h3,h4⟩
  exact Prod.ext (ub b h1) (Prod.ext (replica_stream h2 h3) (us r h4))

-- An injective representation in a finite pool, with enough space for valid rows.
-- The same fixed pool works for every history, independent of heavy bits.
theorem checked_contraction {I H X Code : Type} [Fintype I] [DecidableEq I]
    [Fintype H] [Fintype X] [Fintype Code] {P : I → Type} [∀ i, Fintype (P i)]
    (split : X ≃ H × ((i : I) → P i)) (heavy : H → ZMod 2)
    (light : (i : I) → H → P i → ZMod 2)
    (limit : ℕ) (charges rows : H → List ℕ) (stream : H → List (List Bool))
    (decode : Code → Record) (inj : Function.Injective decode)
    (fits : ∀ h c, Valid limit (charges h) (stream h) (rows h) c → c ∈ Set.range decode)
    [∀ h, DecidablePred (fun a => Valid limit (charges h) (stream h) (rows h) (decode a))] :
    (∑ h, ∑ a, if Valid limit (charges h) (stream h) (rows h) (decode a)
      then heavy h * ∏ i, ∑ p, light i h p else 0) =
    ∑ x, heavy (split x).1 * ∏ i, light i (split x).1 ((split x).2 i) := by
  rw [heavy_exposure split heavy light]
  apply exact_extension (fun h a => Valid limit (charges h) (stream h) (rows h) (decode a))
  intro h
  obtain ⟨c,hc,uc⟩ := unique_certificate limit (charges h) (stream h) (rows h)
  obtain ⟨a,rfl⟩ := fits h c hc
  exact ⟨a,hc,fun b hb => inj (uc _ hb)⟩

theorem certificate_model :
    ∃ (decode : Unit → Record), Function.Injective decode ∧
      (∀ c, Valid 8 [4,4,1,3] [[true],[],[false]] [2,1,1] c → c ∈ Set.range decode) := by
  obtain ⟨c,_,u⟩ := unique_certificate 8 [4,4,1,3] [[true],[],[false]] [2,1,1]
  exact ⟨fun _ => c,fun _ _ _ => Subsingleton.elim _ _,fun x h => ⟨(),(u x h).symm⟩⟩

theorem exponent (k : ℝ) (ν ε : ℝ) (hν : 0 < ν) (hk : 2*ν < k) (hε : 0 < ε) :
    ∀ᶠ w : ℝ in atTop, (w^((1:ℝ)/2))^(k/ν)*log (2*w) ≤ w^(k/(2*ν)+ε) ∧
      (w^((1:ℝ)/2))^(k/ν+2)*log (2*w) ≤ w^(1+k/(2*ν)+ε) := by
  have h := ((isLittleO_log_rpow_atTop hε).const_mul_left 2).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (2:ℝ), h.eventually (gt_mem_nhds zero_lt_one)] with w hw hl
  have hp : 0 < w := by linarith
  rw [div_lt_iff₀ (by positivity),one_mul] at hl
  have hlog : log (2*w) ≤ w^ε := by
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_log (by norm_num) hw]
  obtain ⟨a,b,_⟩ := clock_powers hν hk ε
  rw [← a,← b,rpow_add hp,rpow_add hp,rpow_mul hp.le,rpow_mul hp.le]
  exact ⟨mul_le_mul_of_nonneg_left hlog (by positivity),mul_le_mul_of_nonneg_left hlog (by positivity)⟩

theorem rank_model :
    ∃ (U V : Fin 1 → Matrix (Fin (2^2)) (Fin (2^2)) (ZMod 2)),
      ∑ j, U j * V j = 1 ∧ (∀ i, (U i).rank ≤ 2^2) := by
  refine ⟨fun _ => 1,fun _ => 1,by simp,?_⟩
  intro i
  simp

theorem decay_model :
    ∃ L : ℕ → ℝ, L 0 ≤ 1*(8:ℝ)^2*2^2 ∧
      (∀ i, L (i+1) ≤ (1/4)*L i+1*(8/(8:ℝ)^i)^2) ∧
      (1:ℝ) < (1/4)*8 ∧ 0 < L 2 := by
  refine ⟨fun i => 256*((1:ℝ)/4)^i,by norm_num,?_,by norm_num,by norm_num⟩
  intro i
  simp only [pow_succ _ i]
  linarith only [sq_nonneg (8/(8:ℝ)^i)]

theorem price_model :
    ∃ v q d : Fin 1 → ℝ, (∀ i, 0 < q i) ∧ (∑ i, q i) = 4/3 ∧
      2*(∑ i, q i*d i^2) = 8/3 ∧ (∑ i, v i^2/q i) ≤ 2*(8/3) ∧
      (8:ℝ)/3 ≤ ∑ i, v i*d i := by
  exact ⟨fun _ => 8/3,fun _ => 4/3,fun _ => 1,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩

theorem metric_model :
    ∃ u x y : ℝ, 0 < u ∧ u < 1 ∧ 0 < x ∧ 0 < y ∧
      x^2+u*(1-u)*y^2 ≤ (1-u)*(x+u*y)^2+u*(x-(1-u)*y)^2 ∧
      (2*y)^2+0^2 ≤ y^2+y^2+y^2+y^2 ∧ 2*x ≤ x+x+u*0 := by
  exact ⟨2/5,1,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem single_choice_model :
    (1:ℝ) ≤ 1 ∧ 1/2 < (0.6:ℝ) ∧ (0.6:ℝ) < 1 ∧ (2:ℝ)*1 < 3 ∧
    (2:ℝ)*1+1*3 < 6 ∧ (6:ℝ)+2*1*3 < 13 ∧ (2:ℝ)*13 ≤ 26 := by norm_num

end RhoFloor.Track101
