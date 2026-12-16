module
public import RhoFloor.Frontier.Track103Exterior
public import RhoFloor.Frontier.Track103Moments
public import RhoFloor.Frontier.Track103Backward
public import RhoFloor.Frontier.Track103Threshold

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

-- The fixed topology, including its charge for every placement, comes
-- from the Fourier upper bound. All tests below share that topology.
theorem universal_proxy {I T Z G F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (σ : I → Equiv.Perm I) (x y : F → I → Z) (d : Z → Z → ℝ)
    (hn : ∀ a b, 0 ≤ d a b) (cost : G → F → ℝ) (volume : G → ℝ)
    (n C τ : ℝ)
    (fft : ∃ g, volume g ≤ C*n*(1+logb 2 n)^(1/2+τ) ∧
      ∀ f a, (∑ i, d (x f i) (y f (σ i a))) ≤ cost g f) :
    ∃ g, volume g ≤ C*n*(1+logb 2 n)^(1/2+τ) ∧
      ∀ f, ∃ j, ∀ (s : Finset I) (price : T → (I → Z) → ℝ) (t : T),
        price t (fun _ => y f j) ≤ 0 →
        (∀ (u : I → Z) i, price t (Function.update u i (x f i)) ≤ price t u + d (x f i) (u i)) →
        price t (fun i => if i ∈ s then x f i else y f j) ≤ cost g f := by
  obtain ⟨g,s,h⟩ := fft
  exact ⟨g,s,fun f => exterior_ceiling σ (x f) (y f) d hn (h f)⟩

theorem layout_energy {E L : Type} [Fintype E] [Fintype L]
    (q : E → ℝ) (r x : L → E → ℝ) (p : L → ℝ) (child : L → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hr : ∀ i e, 0 ≤ r i e) (hp : p ∈ laws L)
    (kill : ∀ i e, r i e = 0 → x i e = 0)
    {b H old : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ H)
    (dual : ∀ e, (∑ i, p i*(q e/r i e)) ≤ b)
    (compare : old ≤ H*∑ e, q e*(∑ i, p i*x i e)^2)
    (disjoint : ∀ i, (∑ e, r i e*x i e^2) ≤ child i) :
    old ≤ H*b*∑ i, p i*child i := by
  rw [mul_assoc]
  apply compare.trans
  apply mul_le_mul_of_nonneg_left _ hh
  apply (sum_le_sum (s := univ) fun e _ => weighted_pullback p
    (fun i => r i e) (fun i => x i e) hp.1 (fun i => hr i e) (fun i => kill i e)
    (hq e) (dual e)).trans
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ hb
  apply sum_le_sum
  intro i _
  simpa only [mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left (disjoint i) (hp.1 i)

def pairInput (n : ℕ) (tests : Set Stats) (C : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ μ ∈ laws (Fin n × Fin n),
    (∀ a, μ a ≤ 1/((n:ℝ)*n)) ∧
    ∃ K : Set ((Fin m → ℝ) × (Fin n × Fin n → ℝ)),
      (K.Nonempty ∧ Convex ℝ K ∧ IsCompact K) ∧
      (∀ t ∈ K, ∀ i, 0 ≤ t.1 i) ∧
      (∀ t ∈ K, (∀ i, t.1 i = 0) → ∀ j, t.2 j = 0) ∧
      (∀ t ∈ K, ∀ s : ℝ, 0 < s → (∀ i, √(t.1 i/s) ≤ 1) →
        ∃ a ∈ tests, a.2.2.2 ≤ 1 ∧ a.1 = ∑ j, μ j * √(t.2 j/s)) ∧
      ∀ b : ℝ, 0 ≤ b → ∀ α ∈ laws (Fin m), ∀ η ∈ capped μ,
        (∀ t ∈ K, payoff b (α,η) t ≤ 0) →
          (entropy η - entropy (marginal η))/log 2 ≤ C*(1+b)

theorem weak_from_entropy {G : Type} (valid : ℕ → G → Prop) (regular : G → Prop)
    (order : G → ℕ) (tests : G → Set Stats)
    (means : ∀ g s, s ∈ tests g → s.1 ≤ s.2.1 ∧ s.2.2.1 ≤ s.2.2.2)
    (paper : ¬fullPorts valid regular order tests → ∀ d, ∃ C : ℝ, 0 < C ∧
      ∀ g, valid d g → 1 < order g → pairInput (order g) (tests g) C) :
    weakPorts valid order tests ↔ fullPorts valid regular order tests := by
  symm
  apply weak_equivalence valid regular order tests means
  intro no d
  obtain ⟨C,hc,h⟩ := paper no d
  refine ⟨1/(2*√(2*C)),by positivity,?_⟩
  have top := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 1,top.eventually (eventually_gt_atTop (2*C+2))] with n hn big
  intro g hg orderEq
  have e := h g hg (by omega)
  rw [orderEq] at e
  obtain ⟨m,hm,μ,hμ,cap,K,hk,nn,con,validScale,pair⟩ := e
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  change 2*C+2 < logb 2 n at big
  let b := logb 2 n/(2*C)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have small : C*(1+b) < logb 2 ((n:ℝ)/2) := by
    rw [logb_div (by positivity) (by norm_num),show logb 2 2 = 1 from
      div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne']
    exact separation_scale hc big
  obtain ⟨t,ht,s,hs,edge,moment⟩ := no_ports_separation hμ (by positivity : (0:ℝ) < n)
    hb small (by simpa using cap) hk nn con (pair b hb)
  obtain ⟨a,ha,u,eval⟩ := validScale t ht s hs edge
  refine ⟨a,ha,u,?_⟩
  rw [eval]
  have r := moment 1 le_rfl
  simp only [rpow_one] at r
  apply le_trans _ r
  unfold b
  rw [sqrt_div (by linarith)]
  exact le_of_eq (by ring)

theorem growing_aspect (α M : ℝ) (ha : 0 < α) :
    ∀ᶠ q : ℕ in atTop, 16 ≤ q ∧ ∀ k : ℝ, 0 < k →
      (2:ℝ)^(logb 2 q/(4*k)) < (logb 2 q)^α → M < k := by
  have top := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have t := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).const_mul_left
    (4*α*M/log 2)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop 16,top.eventually (eventually_gt_atTop 1),
    top.eventually (t.eventually (gt_mem_nhds zero_lt_one))] with q hq hw small
  refine ⟨hq,fun k hk h => lt_trans ?_ ((aspect_threshold hq hk ha).mp h)⟩
  change 1 < logb 2 q at hw
  have hl := logb_pos (by norm_num : (1:ℝ) < 2) hw
  change (4*α*M/log 2 * log (logb 2 q))/(logb 2 q)^(1:ℝ) < 1 at small
  rw [rpow_one,div_lt_iff₀ (by linarith),one_mul] at small
  rw [lt_div_iff₀ (by positivity)]
  exact lt_of_eq_of_lt (by rw [logb]; ring) small

theorem two_group_masses :
    let q := fun _ : Bool => (1:ℝ)
    let r := fun i e : Bool => if i = e then (if i then (1:ℝ) else 1/2) else 0
    let mix := fun i : Bool => if i then (2/3:ℝ) else 1/3
    mix ∈ laws Bool ∧ (∀ e, (∑ i, mix i*(q e/r i e)) = 2/3) ∧
    (∀ u ∈ laws Bool, ∃ i, (∑ e, u e*(q e/r i e)) ≤ 2/3) ∧
    ((∑ i, (1/2:ℝ)*(q false/r i false)) = 1) ∧
    ¬(∀ e, (∑ i, (1/2:ℝ)*(q e/r i e)) ≤ 2/3) := by
  intro q r mix
  have m : mix ∈ laws Bool := by
    exact ⟨fun i => by cases i <;> norm_num [mix],by norm_num [mix,Fintype.sum_bool]⟩
  have tight (e) : (∑ i, mix i*(q e/r i e)) = 2/3 := by
    cases e <;> norm_num [mix,q,r,Fintype.sum_bool]
  have bad : (∑ i, (1/2:ℝ)*(q false/r i false)) = 1 := by norm_num [q,r,Fintype.sum_bool]
  exact ⟨m,tight,(layout_minimax q r _).mpr ⟨mix,m,fun e => (tight e).le⟩,bad,
    fun h => by linarith [h false]⟩

theorem repeat_instance (D : Type) (l : ℕ) (V : Type) [Fintype D] [Fintype V] [DecidableEq V]
    (σ : D → Equiv.Perm V) :
    let p := fun _ : Unit => (1:ℝ)
    let map := fun _ : Unit => (id : V → V)
    p ∈ laws Unit ∧ (∀ h z, #{x | map h x = z} ≤ 1^l) ∧ Back σ p map (1^l) := by
  intro p map
  refine ⟨⟨fun _ => zero_le_one,by simp [p]⟩,by simp [map,card_le_one],?_⟩
  rw [one_pow]
  exact identity_history σ

theorem ball_bill {V : Type} [Fintype V] (d : V → ℝ) (radius : ℝ)
    (nn : ∀ v, 0 ≤ d v)
    (ball : 2*#{v | d v < radius} ≤ Fintype.card V) :
    radius * Fintype.card V / 2 ≤ ∑ v, d v := by
  classical
  have cut := card_filter_add_card_filter_not (s := univ) (fun v => d v < radius)
  simp only [not_lt,card_univ] at cut
  have count : Fintype.card V ≤ 2*#{v | radius ≤ d v} := by omega
  linarith [median_estimate d nn radius count]

end RhoFloor.Track103
