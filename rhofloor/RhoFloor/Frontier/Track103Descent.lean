module
public import RhoFloor.Frontier.Track103Clock
public import RhoFloor.Frontier.Track103Residues
public import RhoFloor.Frontier.Track101Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

-- Supply pre-grouping wire and interpreter charges by audited category.
-- An implementation must furnish the substitution inequality even when
-- grouping wires connect different calls. This is a cost interface.
theorem one_round {C q d M e P B records heavy rigid roots sort W H V N x : ℝ}
    (hc : 1 ≤ C) (hq : 0 < q) (hp : 0 ≤ P) (hd : 0 < d) (he : 0 < e)
    (stack : P*B = d*M) (unit : q ≤ B) (norm : M = e*x)
    (pub : records ≤ 4*C*P) (exposed : heavy ≤ C*P)
    (amortized : rigid ≤ P) (finalBits : roots ≤ C*P*B/q)
    (shortSort : sort ≤ C*(d*(M/q+e)))
    (hw : 0 ≤ W) (hh : 0 ≤ H) (pay : W+H ≤ records+heavy+rigid+roots+d*e+sort)
    {y : ℝ} (wire : ∀ k : ℕ, H ≤ k*N → d*e*y ≤ W+k*V) :
    Track101.Raw (8*C) q V N (d*e) x y := by
  refine ⟨W,H,hw,hh,?_,wire⟩
  apply (pay.trans (transport_cost hc hq hp hd.le he.le stack unit pub exposed amortized
    finalBits shortSort)).trans_eq
  rw [norm]
  ring

def fullRate (e : ℝ) (n : ℕ) := (logb 2 n)^e

theorem gain_top {e : ℝ} (he : 0 < e) : Tendsto (fullRate e) atTop atTop :=
  (tendsto_rpow_atTop he).comp ((tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem gain_ceiling {e : ℝ} (hl : e ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, fullRate e n ≤ √(logb 2 n) := by
  have h := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with n hn
  rw [sqrt_eq_rpow]
  exact rpow_le_rpow_of_exponent_le hn hl

theorem hard_gap {e b δhard : ℝ} (hδ : 0 < δhard) (gap : e < b*δhard) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (logb 2 n)^b ≤ a → 3*fullRate e n < a^δhard := by
  have top := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [top.eventually (eventually_gt_atTop 0),
    top.eventually ((tendsto_rpow_atTop (sub_pos.mpr gap)).eventually
      (eventually_gt_atTop 3))] with n hn hg
  change 0 < logb 2 n at hn
  change 3 < (logb 2 n)^(b*δhard-e) at hg
  rw [rpow_sub hn,lt_div_iff₀ (by positivity),rpow_mul hn.le] at hg
  exact fun _ ha => hg.trans_le (rpow_le_rpow (by positivity) ha hδ.le)

def CoarseInputs (S : ℕ → ℕ → ℝ) (e A B : ℝ) : Prop :=
  ∃ C U b ξhard δhard : ℝ, ∃ (a : ℕ → ℝ) (j X E : ℕ → ℕ → ℝ),
    1 ≤ C ∧ 0 < ξhard ∧ 0 < δhard ∧ 1 < b*ξhard ∧ e < b*δhard ∧
    (∀ᶠ n : ℕ in atTop, (logb 2 n)^b ≤ a n ∧ X n 0 ≤ (logb 2 n)^U ∧
      j n (Track101.rounds U n) ≤ (n:ℝ)^(⌈A⌉₊+4) ∧
      ∀ i, j n i ≤ (2:ℝ)^((a n)^ξhard) → (a n)^δhard < X n i) ∧
    ∀ᶠ n : ℕ in atTop, ∀ i < Track101.rounds U n,
      0 ≤ X n i ∧ (n:ℝ)^(⌈A⌉₊+2) ≤ E n i ∧
      ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)^A →
        Track101.Raw C (fullRate e n) (B*(S n t+t*(n:ℝ))) (t*(n:ℝ)) (E n i) (X n i) (X n (i+1))

def PolyLower (S : ℕ → ℕ → ℝ) (e : ℝ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)^A → c*(t*(n:ℝ))*fullRate e n ≤ S n t

theorem descent {S : ℕ → ℕ → ℝ} {e A B : ℝ} (he : 0 < e) (hb : 0 < B)
    (inputs : CoarseInputs S e A B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)^A →
      c*(t*(n:ℝ))*fullRate e n ≤ S n t := by
  obtain ⟨C,U,b,ξ,δ,a,j,X,E,hc,hξ,hδ,g1,g2,source,compress⟩ := inputs
  have cp : 0 < C := by linarith
  refine ⟨1/(16*C*B),by positivity,?_⟩
  filter_upwards [source,compress,Track101.source_window hξ g1 (⌈A⌉₊+4),
    hard_gap hδ g2,eventually_gt_atTop 1,
    (gain_top he).eventually (eventually_ge_atTop (max (8*C) (16*C*B)))]
    with n init step window gap hn hq
  intro t ht hp
  obtain ⟨ha,hx,hj,hard⟩ := init
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn.le
  have nn : 0 < t*(n:ℝ) := by positivity
  rw [max_le_iff] at hq
  have h : 1 ≤ fullRate e n := by linarith [hq.1]
  have data : Track101.DescentData C (fullRate e n) (t*(n:ℝ)) (B*(S n t+t*(n:ℝ)))
      (Track101.rounds U n) (X n) (E n) := by
    refine ⟨hc,hq.1,nn,(hx.trans (Track101.seed_cost hn)).trans
      (le_mul_of_one_le_right (by positivity) h),?_⟩
    intro i hi
    obtain ⟨x,y,z⟩ := step i hi
    exact ⟨x,(Track101.polynomial_padding hn' hp).trans y,Track101.last_batch nn (z t ht hp)⟩
  have d := Track101.exact_descent data ((gap _ ha).trans (hard _ (hj.trans (window _ ha))))
  field_simp at d ⊢
  linarith only [d,mul_le_mul_of_nonneg_right hq.2 nn.le,mul_pos cp nn]

theorem joined_lower
    (cost : ((n : ℕ) → (Fin n → Bool) → Bool) → ℕ → ℕ → ℝ)
    {B k ν : ℝ} (hb : 0 < B) (hν : 0 < ν) (hk : 2*ν < k)
    (inputs : (∀ A : ℝ, 0 ≤ A → CoarseInputs (cost Track101.joined) (ν/k) A B) ∨
      Track101.Uniform (cost Track101.joined) B) :
    (∀ n (x : Fin n → Bool),
      let data := (List.ofFn x).drop 2
      let m := data.length
      let M := 9^Nat.log 9 (m/4)
      Track101.work n (data.take (m/2)) (data.drop (m/2))+(if m < 4 then 0 else M*M+M) ≤
        Track101.polyBudget n) ∧ PolyLower (cost Track101.joined) (ν/k) := by
  have k0 : 0 < k := by linarith
  have he : 0 < ν/k := by positivity
  refine ⟨Track101.joined_budget,?_⟩
  intro A ha
  rcases inputs with left|⟨d,hd,right⟩
  · exact descent he hb (left A ha)
  refine ⟨d/(144*B),by positivity,?_⟩
  filter_upwards [right,eventually_ge_atTop 1296,
    gain_ceiling ((div_le_iff₀ k0).mpr (show ν ≤ 1/2*k by linarith)),
    (gain_top he).eventually (eventually_ge_atTop (144*B/d))] with n u hn hq hg
  obtain ⟨h,_,pad,charge⟩ := u
  intro t ht _
  have p := Track101.pad_fourier (by exact_mod_cast hn : 1296 ≤ (n:ℝ)) pad
  have v := mul_le_mul_of_nonneg_left p (show 0 ≤ d*t by positivity)
  have a := mul_le_mul_of_nonneg_left hq (show 0 ≤ d*t*n by positivity)
  rw [div_le_iff₀ hd] at hg
  have b := mul_le_mul_of_nonneg_right hg (show 0 ≤ t*(n:ℝ) by positivity)
  field_simp
  linarith only [a,b,v,charge t ht]

theorem replica_window {U D : ℝ} (hu : 0 ≤ U) (hd : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, 1 ≤ d → d ≤ (logb 2 n)^D →
      d^(Track101.rounds U n) ≤ (n:ℝ)^2 := by
  let C := (U+1)*D+1
  have cp : 1 ≤ C := by unfold C; nlinarith
  have top := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul_left
    (C/log 2)).tendsto_div_nhds_zero
  filter_upwards [top.eventually (lim.eventually (gt_mem_nhds zero_lt_one)),
    top.eventually ((tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop 1)),top.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1]
    with n bound h w hn
  intro d pd cap
  let W := logb 2 n
  let L := logb 2 W
  change 1 ≤ L at h
  change 1 ≤ W at w
  have pos : 0 < W := by linarith
  have dp : 0 < d := by linarith
  have two : (1:ℝ) < 2 := by norm_num
  have lp : 0 ≤ L := by linarith
  change (C/log 2 * log W)/W^((1:ℝ)/2) < 1 at bound
  rw [div_lt_iff₀ (by positivity),one_mul,← sqrt_eq_rpow] at bound
  have bound' : C*L ≤ √W := by
    unfold L logb
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact bound.le
  have cost := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ C) lp) bound' 2
  rw [sq_sqrt pos.le,mul_pow] at cost
  have rpowLog (z : ℝ) : logb 2 (W^z) = z*L := by unfold L logb; rw [log_rpow pos]; ring
  have e : (Track101.rounds U n:ℝ) ≤ (U+1)*L := by
    have t := Nat.ceil_lt_add_one (show 0 ≤ logb 2 (W^U) by rw [rpowLog]; positivity)
    apply t.le.trans
    rw [rpowLog]; linarith
  have b := (logb_le_logb two dp (by positivity)).mpr cap
  change logb 2 d ≤ logb 2 (W^D) at b
  rw [rpowLog] at b
  apply (logb_le_logb two (by positivity) (by positivity)).mp
  rw [logb_pow,logb_pow]
  push_cast
  apply (mul_le_mul e b (logb_nonneg two pd) (by positivity)).trans
  have hC : (U+1)*D ≤ C^2 := by unfold C at *; nlinarith
  change _ ≤ 2*W
  linarith only [cost,pos,mul_le_mul_of_nonneg_right hC (sq_nonneg L)]

-- A normalized numerical instance with growing copy counts and
-- E_i = j_{i+1} a, where d = a is an integer of polylogarithmic size.
theorem descent_model (A : ℝ) :
    let a := fun n : ℕ => (⌈(logb 2 n)^2⌉₊:ℝ)
    CoarseInputs (fun n t => 2*a n*(t*(n:ℝ))) (1/3) A 1 := by
  intro a
  let j (n i : ℕ) := (n:ℝ)^(⌈A⌉₊+2)*(a n)^i
  let E (n i : ℕ) := j n (i+1)*a n
  have top := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have base : ∀ᶠ n : ℕ in atTop, 1 ≤ a n ∧ (logb 2 n)^(2:ℝ) ≤ a n ∧
      2*a n ≤ (logb 2 n)^(3:ℝ) := by
    filter_upwards [top.eventually (eventually_ge_atTop 4)] with n hn
    change 4 ≤ logb 2 n at hn
    have e : (logb 2 n)^2 ≤ a n := Nat.le_ceil _
    have u : a n < (logb 2 n)^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
    rw [rpow_two,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast]
    exact ⟨by nlinarith,e,by nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (logb 2 n))]⟩
  refine ⟨1,3,2,1,1,a,j,fun n _ => 2*a n,E,le_rfl,one_pos,one_pos,by norm_num,by norm_num,?_,?_⟩
  · filter_upwards [base,replica_window (by norm_num : (0:ℝ) ≤ 3)
      (by norm_num : (0:ℝ) ≤ 3)] with n h w
    obtain ⟨ha,low,high⟩ := h
    refine ⟨low,high,?_,fun _ _ => by rw [rpow_one]; linarith⟩
    exact (mul_le_mul_of_nonneg_left (w _ ha (by linarith)) (by positivity :
      0 ≤ (n:ℝ)^(⌈A⌉₊+2))).trans_eq (by rw [← pow_add])
  filter_upwards [base,eventually_gt_atTop 1,
    (gain_top (show (0:ℝ) < 1/3 by norm_num)).eventually (eventually_gt_atTop 0)] with n hn hpos hq
  intro i _
  have ha : 1 ≤ a n := hn.1
  have he : (n:ℝ)^(⌈A⌉₊+2) ≤ E n i :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha (n := i+1))).trans
      (le_mul_of_one_le_right (by positivity) ha)
  have hE := (by positivity : 0 < (n:ℝ)^(⌈A⌉₊+2)).trans_le he
  refine ⟨by positivity,he,?_⟩
  intro t ht _
  refine ⟨0,E n i,le_rfl,hE.le,?_,?_⟩
  · simp only [zero_add,one_mul]
    exact le_mul_of_one_le_right hE.le (le_add_of_nonneg_left (by positivity))
  intro b h
  have v := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*a n by positivity)
  change E n i*(2*a n) ≤ 0+b*(1*(2*a n*(t*(n:ℝ))+t*(n:ℝ)))
  linarith only [v,h,hE]

end RhoFloor.Track103
