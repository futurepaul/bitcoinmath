module
public import RhoFloor.Frontier.Track101Endpoint

@[expose] public section
noncomputable section
namespace RhoFloor.Track101
open Real Filter Topology

-- Raw wire and call totals before grouping. H is the charge n times the
-- number of calls. A full product may be wired back even across groups.
def Raw (C q V N E x y : ℝ) : Prop :=
  ∃ W H : ℝ, 0 ≤ W ∧ 0 ≤ H ∧ W+H ≤ C*E*(x/q+1) ∧
    ∀ b : ℕ, H ≤ b*N → E*y ≤ W+b*V

theorem last_batch {C q V N E x y : ℝ} (hn : 0 < N) (raw : Raw C q V N E x y) :
    Stack C q V N E x y := by
  obtain ⟨W,H,hw,hh,pay,wire⟩ := raw
  refine ⟨W,H,⌈H/N⌉₊,hw,hh,by positivity,pay,?_,wire _ ((div_le_iff₀ hn).mp (Nat.le_ceil _))⟩
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hh hn.le)) hn
  rw [add_mul,div_mul_cancel₀ _ hn.ne',one_mul] at h
  exact h.le

def rounds (U : ℝ) (n : ℕ) := ⌈logb 2 ((logb 2 n)^U)⌉₊

theorem seed_cost {n : ℕ} {U : ℝ} (hn : 1 < n) :
    (logb 2 n)^U ≤ (2:ℝ)^rounds U n := by
  have h : 0 < logb 2 n := logb_pos (by norm_num) (by exact_mod_cast hn)
  have he := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_ceil (logb 2 ((logb 2 n)^U)))
  rwa [rpow_logb (by norm_num) (by norm_num) (by positivity),rpow_natCast] at he

theorem source_window {b ξ : ℝ} (hξ : 0 < ξ) (gap : 1 < b*ξ) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (logb 2 n)^b ≤ a → (n:ℝ)^A ≤ (2:ℝ)^(a^ξ) := by
  have top := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 1,top.eventually (eventually_gt_atTop 0),
    top.eventually ((tendsto_rpow_atTop (sub_pos.mpr gap)).eventually
      (eventually_ge_atTop (A:ℝ)))] with n hn hx hu
  change 0 < logb 2 n at hx
  change (A:ℝ) ≤ (logb 2 n)^(b*ξ-1) at hu
  rw [rpow_sub hx,rpow_one,le_div_iff₀ hx,rpow_mul hx.le] at hu
  intro a ha
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (hu.trans (rpow_le_rpow (by positivity) ha hξ.le))
  rw [mul_comm (A:ℝ),rpow_mul_natCast (by norm_num),
    rpow_logb (by norm_num) (by norm_num) (by positivity)] at h
  exact h

theorem hard_gap {e b δ : ℝ} (he : 0 < e) (hδ : 0 < δ) (gap : e < b*δ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (logb 2 n)^b ≤ a → 3*gain e n < a^δ := by
  have top := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [top.eventually (eventually_ge_atTop 1),
    top.eventually ((tendsto_rpow_atTop (sub_pos.mpr gap)).eventually
      (eventually_gt_atTop 3))] with n hn hg
  change 1 ≤ logb 2 n at hn
  have h : 0 < logb 2 n := by linarith
  change 3 < (logb 2 n)^(b*δ-e) at hg
  rw [rpow_sub h,lt_div_iff₀ (by positivity),rpow_mul h.le] at hg
  have hd : 1 ≤ logb 2 (2*logb 2 n) := by
    rw [logb,le_div_iff₀ (log_pos (by norm_num)),one_mul]
    exact log_le_log (by norm_num) (by linarith)
  intro a ha
  have v : gain e n ≤ (logb 2 n)^e :=
    rpow_le_rpow (div_nonneg h.le (by linarith)) (div_le_self h.le hd) he.le
  exact ((mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 3)).trans_lt hg).trans_le
    (rpow_le_rpow (by positivity) ha hδ.le)

-- X n i is normalized optimal volume for the old batch of j n i processors.
-- C can depend on A. j, E and the size bounds are supplied with the stack.
def ExactInputs (S : ℕ → ℕ → ℝ) (e A B : ℝ) : Prop :=
  ∃ C U b ξ δ : ℝ, ∃ (a : ℕ → ℝ) (j X E : ℕ → ℕ → ℝ),
    1 ≤ C ∧ 0 < ξ ∧ 0 < δ ∧ 1 < b*ξ ∧ e < b*δ ∧
    (∀ᶠ n : ℕ in atTop, (logb 2 n)^b ≤ a n ∧ X n 0 ≤ (logb 2 n)^U ∧
      j n (rounds U n) ≤ (n:ℝ)^(⌈A⌉₊+4) ∧
      ∀ i, j n i ≤ (2:ℝ)^((a n)^ξ) → (a n)^δ < X n i) ∧
    ∀ᶠ n : ℕ in atTop, ∀ i < rounds U n,
      0 ≤ X n i ∧ (n:ℝ)^(⌈A⌉₊+2) ≤ E n i ∧
      ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)^A →
        Raw C (gain e n) (B*(S n t+t*(n:ℝ))) (t*(n:ℝ)) (E n i) (X n i) (X n (i+1))

theorem from_original {S : ℕ → ℕ → ℝ} {e A B : ℝ} (he : 0 < e) (inputs : ExactInputs S e A B) :
    ∃ C L X E, Batches S e A C B L X E := by
  obtain ⟨C,U,b,ξ,δ,a,j,X,E,hc,hξ,hδ,g1,g2,source,compress⟩ := inputs
  refine ⟨C,rounds U,X,E,hc,?_,?_⟩
  · filter_upwards [source,source_window hξ g1 (⌈A⌉₊+4),hard_gap he hδ g2,
      eventually_gt_atTop 1,(gain_top he).eventually (eventually_ge_atTop 1)] with n s w g hn h
    obtain ⟨ha,hx,hj,hard⟩ := s
    exact ⟨(hx.trans (seed_cost hn)).trans (le_mul_of_one_le_right (by positivity) h),
      (g _ ha).trans (hard _ (hj.trans (w _ ha)))⟩
  filter_upwards [compress,eventually_gt_atTop 0] with n c hn
  intro i hi
  obtain ⟨x,y,z⟩ := c i hi
  exact ⟨x,y,fun t ht h => last_batch (by positivity) (z t ht h)⟩

theorem explicit_lower_bound
    (cost : ((n : ℕ) → (Fin n → Bool) → Bool) → ℕ → ℕ → ℝ)
    {B k ν : ℝ} (hb : 0 < B) (hν : 0 < ν) (hk : 2*ν < k)
    (inputs : (∀ A : ℝ, 0 ≤ A → ExactInputs (cost joined) (ν/k) A B) ∨ Uniform (cost joined) B) :
    Charged (cost joined) (ν/k) := by
  have hp : 0 < k := by linarith
  exact (polynomial_endpoint cost hb hν hk
    (inputs.imp_left fun h A ha => from_original (by positivity) (h A ha))).2


theorem original_model (A : ℝ) :
    ExactInputs (fun n t => 2*(logb 2 n)^2*(t*(n:ℝ))) (1/3) A 1 := by
  let a (n : ℕ) := (logb 2 n)^2
  let E (n : ℕ) (_ : ℕ) := (n:ℝ)^(⌈A⌉₊+2)
  have top := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨1,3,2,1,1,a,E,fun n _ => 2*a n,E,le_rfl,one_pos,one_pos,by norm_num,by norm_num,?_,?_⟩
  · filter_upwards [top.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1] with n hn hp
    change 2 ≤ logb 2 n at hn
    have h : 0 < logb 2 n := by linarith
    have v : 1 ≤ (n:ℝ) := by exact_mod_cast hp
    simp only [a,E,rpow_one,rpow_two,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast]
    exact ⟨le_rfl,by nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (logb 2 n))],
      pow_le_pow_right₀ v (by omega),fun _ _ => by nlinarith⟩
  filter_upwards [eventually_gt_atTop 1,
    (gain_top (show (0:ℝ) < 1/3 by norm_num)).eventually (eventually_gt_atTop 0)] with n hn hq
  intro i _
  have ha : 0 ≤ a n := sq_nonneg _
  have hE : 0 < E n i := by unfold E; positivity
  refine ⟨by positivity,le_rfl,?_⟩
  intro t ht _
  refine ⟨0,E n i,le_rfl,hE.le,?_,?_⟩
  · simp only [zero_add,one_mul]
    exact le_mul_of_one_le_right hE.le (le_add_of_nonneg_left (by positivity))
  intro b h
  have v := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*a n by positivity)
  change E n i*(2*a n) ≤ 0+b*(1*(2*a n*(t*(n:ℝ))+t*(n:ℝ)))
  linarith only [v,h,hE]

theorem endpoint_models :
    Charged (fun n t => 2*(logb 2 n)^2*(t*(n:ℝ))) (1/3) ∧
    Charged (fun n t => (t:ℝ)*((n:ℝ)*√(logb 2 n))) (1/3) := by
  exact ⟨explicit_lower_bound (fun _ n t => 2*(logb 2 n)^2*(t*(n:ℝ))) (B := 1)
    one_pos one_pos (by norm_num) (Or.inl fun A _ => original_model A),
    explicit_lower_bound (fun _ n t => (t:ℝ)*((n:ℝ)*√(logb 2 n))) (B := 1)
      one_pos one_pos (by norm_num) (Or.inr uniform_model)⟩

end RhoFloor.Track101
