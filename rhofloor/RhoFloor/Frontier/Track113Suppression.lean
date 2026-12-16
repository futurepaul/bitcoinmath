module
public import RhoFloor.Frontier.Track113Oracle
public import RhoFloor.Frontier.Track113Paths

@[expose] public section
noncomputable section
namespace RhoFloor.Track113

open Real Finset Filter MeasureTheory
open scoped Classical ENNReal

-- The fixed path on empty can be destroyed only by a queried cell.
theorem row_risk {Z : Type} [Fintype Z] (read error : Finset Z) (q : ℕ)
    (few : #read ≤ q) (big : 3*q ≤ Fintype.card Z)
    (survive : ∀ z, z ∉ read → z ∈ error) :
    2*Fintype.card Z ≤ 3*#error := by
  have cover : univ ⊆ read ∪ error := fun z _ =>
    mem_union.mpr (or_iff_not_imp_left.mpr (survive z))
  have u := (card_le_card cover).trans (card_union_le ..)
  rw [card_univ] at u
  omega

theorem suppression_chance (q k M : ℝ) (small : 1000*q*k ≤ M) (hq : 0 ≤ q) (big : 2 ≤ M) :
    q*(k-1)/(M-1) ≤ 1/16 := by
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem half_selections {S : Type} [Fintype S] (w F : S → ℝ) (k : ℝ) (pos : 0 < k)
    (nn : ∀ s, 0 ≤ w s ∧ 0 ≤ F s) (unit : ∑ s, w s = 1)
    (loss : ∑ s, w s*F s ≤ k/16) :
    1/2 ≤ ∑ s, if F s ≤ k/8 then w s else 0 := by
  have point (s) : (w s - if F s ≤ k/8 then w s else 0)*(k/8) ≤ w s*F s := by
    split
    · simp only [sub_self,zero_mul]; exact mul_nonneg (nn s).1 (nn s).2
    next h => rw [sub_zero]; exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (nn s).1
  have u := (sum_le_sum (s := univ) fun i _ => point i).trans loss
  rw [← sum_mul,sum_sub_distrib,unit] at u
  apply le_of_mul_le_mul_left _ pos
  linarith

def rowBase : ℝ := exp (log 2/8)*(5/6)

theorem row_decay : rowBase = (2:ℝ)^(1/8:ℝ)*(5/6) ∧ rowBase ≤ exp (-1/24) ∧
    exp (-1/24) < 1 := by
  unfold rowBase
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2), show log 2*(1/8) = log 2/8 by ring]
  refine ⟨rfl,?_,exp_lt_one_iff.mpr (by norm_num)⟩
  calc
    _ ≤ exp (1/8)*exp (-1/6) := by
      apply mul_le_mul (exp_le_exp.mpr (by linarith [log_two_lt_d9])) _ (by norm_num) (exp_pos _).le
      linarith [add_one_le_exp (-1/6)]
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem row_moment {I : Type} [Fintype I] (p : I → ℝ) (rate : ∀ i, 1/3 ≤ p i ∧ p i ≤ 1) :
    ∑ x : I → Bool, mass p x*(1/2:ℝ)^(tickets x) ≤ (5/6:ℝ)^Fintype.card I := by
  have fact (x : I → Bool) : mass p x*(1/2:ℝ)^(tickets x) =
      ∏ i, coin (p i) (x i)*(1/2:ℝ)^(x i).toNat := by
    rw [prod_mul_distrib,prod_pow_eq_pow_sum]; rfl
  simp_rw [fact]
  rw [← Fintype.prod_sum (fun i b => coin (p i) b*(1/2:ℝ)^b.toNat)]
  have range (i) : 0 ≤ (∑ b, coin (p i) b*(1/2:ℝ)^b.toNat) ∧
      (∑ b, coin (p i) b*(1/2:ℝ)^b.toNat) ≤ 5/6 := by
    simp [coin]; constructor <;> linarith [(rate i).1,(rate i).2]
  simpa only [prod_const,card_univ] using prod_le_prod₀ (s := univ) (fun i _ => (range i).1) (fun i _ => (range i).2)

theorem restricted_tail {I : Type} [Fintype I] (p : I → ℝ)
    (rate : ∀ i, 1/3 ≤ p i ∧ p i ≤ 1) :
    (∑ x : I → Bool, if 8*tickets x ≤ Fintype.card I then mass p x else 0) ≤
      rowBase^Fintype.card I := by
  have nn (x : I → Bool) : 0 ≤ mass p x := prod_nonneg fun i _ => by
    unfold coin; split <;> linarith [(rate i).1,(rate i).2]
  have step (x : I → Bool) : (if 8*tickets x ≤ Fintype.card I then mass p x else 0) ≤
      (exp (log 2/8))^Fintype.card I*(mass p x*(1/2:ℝ)^tickets x) := by
    rw [mul_left_comm]
    split
    next h =>
      apply le_mul_of_one_le_right (nn x)
      rw [one_div,inv_pow,← div_eq_mul_inv,one_le_div (by positivity),← exp_nat_mul]
      conv => lhs; rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_nat_mul]
      rw [exp_le_exp]
      have u : 8*(tickets x:ℝ) ≤ Fintype.card I := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_right u (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    · exact mul_nonneg (nn x) (by positivity)
  apply (sum_le_sum fun i _ => step i).trans
  rw [← mul_sum,rowBase,mul_pow]
  exact mul_le_mul_of_nonneg_left (row_moment _ rate) (by positivity)

theorem global_suppression {I : Type} [Fintype I] (p : I → ℝ)
    (rate : ∀ i, 1/3 ≤ p i ∧ p i ≤ 1) (success : ℝ)
    (keep : success/2 ≤ ∑ x : I → Bool, if 8*tickets x ≤ Fintype.card I then mass p x else 0) :
    success ≤ 2*exp (-(Fintype.card I:ℝ)/24) := by
  have u := (keep.trans (restricted_tail p rate)).trans
    (pow_le_pow_left₀ (by unfold rowBase; positivity) row_decay.2.1 _)
  rw [← exp_nat_mul] at u
  rw [show -(Fintype.card I:ℝ)/24 = Fintype.card I*(-1/24:ℝ) by ring]
  linarith

theorem enumeration_tail (n bits k : ℕ) (large : 24*(bits+1+n) ≤ k) :
    (2:ℝ)^bits*(2*exp (-(k:ℝ)/24)) ≤ (1/2:ℝ)^n := by
  rw [one_div,inv_pow,← one_div,le_div_iff₀ (by positivity)]
  have u : (2:ℝ)^(bits+1+n) ≤ exp 1^(bits+1+n) :=
    pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
  rw [pow_add,pow_succ,← exp_nat_mul] at u
  rw [show (2:ℝ)^bits*(2*exp (-(k:ℝ)/24))*2^n = (2^bits*2*2^n)*exp (-(k:ℝ)/24) by ring]
  apply (mul_le_mul_of_nonneg_right u (exp_pos _).le).trans
  rw [← exp_add,exp_le_one_iff]
  have h : 24*((bits:ℝ)+1+n) ≤ k := by exact_mod_cast large
  push_cast
  linarith

-- This union is unconditional. In particular it does not replace the
-- second law by a law conditioned on avoiding the first exceptional set.
theorem two_exposures (n s bits k : ℕ) (hn : 1 ≤ n) (hs : 2*n+1 ≤ s) (cap : s ≤ 2^n)
    (large : 24*(bits+1+n) ≤ k) (risk first second : ℝ)
    (union : risk ≤ first+second) (a : first ≤ coincidence n s (2^n) (s^2))
    (b : second ≤ (2:ℝ)^bits*(2*exp (-(k:ℝ)/24))) :
    risk ≤ 2*(1/2:ℝ)^n := by
  linarith [coincidence_decay n s hn hs cap,enumeration_tail n bits k large]

-- Averaging over fixed-size selections containing the tested row. Each
-- different row has marginal (k-1)/(M-1) under sampling without replacement.
theorem avoid_other_rows {S J : Type} [Fintype S] (w : S → ℝ) (hit : J → S → Prop)
    (bad : S → Prop) (read : Finset J) (p : ℝ) (hw : ∀ s, 0 ≤ w s)
    (marg : ∀ i ∈ read, (∑ s, if hit i s then w s else 0) = p)
    (sup : ∀ s, bad s → ∃ i ∈ read, hit i s) :
    (∑ s, if bad s then w s else 0) ≤ #read*p := by
  have step (s) : (if bad s then w s else 0) ≤ ∑ i ∈ read, if hit i s then w s else 0 := by
    have nn (i) (_ : i ∈ read) : 0 ≤ if hit i s then w s else 0 := by split; exact hw s; exact le_rfl
    split
    next h =>
      obtain ⟨i,hi,e⟩ := sup s h
      simpa [e] using single_le_sum nn hi
    exact sum_nonneg nn
  apply (sum_le_sum fun s _ => step s).trans_eq
  rw [sum_comm,sum_congr rfl marg,sum_const,nsmul_eq_mul]

theorem exponential_room (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, 200000*(n^d*n^d) ≤ 2^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (d+d) (by norm_num : (1:ℝ) < 2)).eventually (gt_mem_nhds (show (0:ℝ) < 1/200000 by norm_num))
  filter_upwards [h] with n hn
  rw [pow_add,div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm _ (200000:ℝ)] at hn
  exact_mod_cast hn.le

theorem selection_room (n s bits d : ℕ) (hs : 2*n+1 ≤ s) (poly : s+bits ≤ n^d)
    (room : 200000*(n^d*n^d) ≤ 2^n) :
    s ≤ 2^n ∧ 24*(bits+1+n) ≤ 2^n/(1000*(2*s)) := by
  have h := Nat.mul_le_mul (show bits+1+n ≤ n^d by omega) (show s ≤ n^d by omega)
  have a := Nat.mul_le_mul (show 1 ≤ n^d by omega) (show s ≤ n^d by omega)
  refine ⟨by omega,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  nlinarith

-- The same restricted failure count is viewed in two orders. X is the
-- random block, S the selection, H the selection with its outside data.
-- The last identity is for every predicate of the count.
def RestrictedExperiment (k : ℕ) (success : ℝ) :=
  ∃ X S H : ℕ, ∃ u : Fin X → ℝ, ∃ v : Fin S → ℝ, ∃ w : Fin H → ℝ,
    ∃ wins : Fin X → Prop, ∃ F : Fin X → Fin S → ℕ, ∃ p : Fin H → Fin k → ℝ,
    0 < k ∧ (∀ x, 0 ≤ u x) ∧ (∀ y, 0 ≤ v y) ∧ ∑ y, v y = 1 ∧
    (∀ h, 0 ≤ w h) ∧ ∑ h, w h = 1 ∧
    success = (∑ x, if wins x then u x else 0) ∧
    (∀ x, wins x → (∑ y, v y * F x y) ≤ (k:ℝ)/16) ∧
    (∀ h i, 1/3 ≤ p h i ∧ p h i ≤ 1) ∧
    ∀ (test : ℕ → Prop) [DecidablePred test],
     (∑ x, u x * ∑ y, if test (F x y) then v y else 0) =
      ∑ h, w h * ∑ z : Fin k → Bool, if test (tickets z) then mass (p h) z else 0

theorem suppression_transfer (k : ℕ) (success : ℝ)
    (law : RestrictedExperiment k success) : success ≤ 2*exp (-(k:ℝ)/24) := by
  obtain ⟨X,S,H,u,v,w,wins,F,p,hk,hu,hv,vs,hw,ws,eq,loss,rate,dis⟩ := law
  have sam (x) : (if wins x then u x else 0)/2 ≤
      u x * ∑ y, if 8*F x y ≤ k then v y else 0 := by
    split
    next good =>
      have half := half_selections v (fun y => F x y) k (by positivity)
        (fun i => ⟨hv i,by positivity⟩) vs (loss x good)
      have e (y) : ((F x y:ℝ) ≤ (k:ℝ)/8) ↔ 8*F x y ≤ k := by
        rw [le_div_iff₀ (by norm_num),mul_comm]
        exact_mod_cast Iff.rfl
      simp_rw [e] at half
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left half (hu x)
    rw [zero_div]
    exact mul_nonneg (hu x) (sum_nonneg fun i _ => by split; exact hv i; exact le_rfl)
  have l := sum_le_sum (s := univ) fun x _ => sam x
  rw [← sum_div,← eq] at l
  have joined := l.trans_eq (dis (fun j => 8*j ≤ k))
  have bound (h) : (∑ z : Fin k → Bool, if 8*tickets z ≤ k then mass (p h) z else 0)
      ≤ exp (-(k:ℝ)/24) := by
    have a := (restricted_tail (p h) (rate h)).trans
      (pow_le_pow_left₀ (by unfold rowBase; positivity) row_decay.2.1 _)
    rw [Fintype.card_fin,← exp_nat_mul,show (k:ℝ)*(-1/24) = -k/24 by ring] at a
    convert a using 1
    congr 2; exact Subsingleton.elim _ _
  have r := joined.trans (sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (bound h) (hw h))
  rw [← sum_mul,ws,one_mul] at r
  linarith

def FirstExposure (n s : ℕ) (risk : ℝ) :=
  ∃ D A : ℕ, ∃ length : Fin D → Fin A → Fin (s^2) → ℕ,
    ∃ target : ∀ d a, Addresses (length d a),
    D ≤ 2^(s+1) ∧ A ≤ (2*s*2^n)^(s^2) ∧
    (∀ d a i, 2*n+1 ≤ length d a i) ∧
    risk ≤ ∑ d, ∑ a, matchMass (length d a) (target d a)

def SecondExposure (bits k : ℕ) (risk : ℝ) :=
  ∃ D ≤ 2^bits, ∃ success : Fin D → ℝ, risk ≤ ∑ i, success i ∧
    ∀ i, RestrictedExperiment k (success i)

theorem exposure_bounds (n s bits k : ℕ) (r t : ℝ)
    (a : FirstExposure n s r) (b : SecondExposure bits k t) :
    r ≤ coincidence n s (2^n) (s^2) ∧ t ≤ (2:ℝ)^bits*(2*exp (-(k:ℝ)/24)) := by
  obtain ⟨D,A,length,target,hd,ha,long,cover⟩ := a
  refine ⟨first_exposure n s (2^n) (by simpa using hd) (by simpa using ha)
    length long target r cover,?_⟩
  obtain ⟨P,hp,succ,le,law⟩ := b
  have e := le.trans (sum_le_sum fun i _ => suppression_transfer k _ (law i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  exact e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity))

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem simultaneous_failure (success : ℕ → ℕ → Set Ω)
    (bound : ∀ d, ∀ᶠ n in atTop, μ (success d n) ≤ ENNReal.ofReal (2*(1/2:ℝ)^n)) :
    ∃ o, ∀ d, ∀ᶠ n in atTop, o ∉ success d n := by
  have ae : ∀ᵐ o ∂μ, ∀ d, ∀ᶠ n in atTop, o ∉ success d n := by
    rw [ae_all_iff]
    intro d
    apply ae_eventually_notMem
    have summ : Summable (fun n : ℕ => 2*(1/2:ℝ)^n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).mul_left _
    have realSum : Summable (fun n => (μ (success d n)).toReal) := by
      apply summ.of_norm_bounded_eventually_nat
      filter_upwards [bound d] with n h
      rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      simpa [ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2*(1/2:ℝ)^n)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    have e := ENNReal.ofReal_tsum_of_nonneg (fun n => ENNReal.toReal_nonneg) realSum
    simp only [ENNReal.ofReal_toReal (measure_ne_top _ _)] at e
    rw [← e]; exact ENNReal.ofReal_ne_top
  exact ae.exists

-- In a machine model the designated simulation codes existential computations
-- by row descriptors. The negative language is emptiness of free rows.
theorem oracle_separation (addr : Ω → Row → ℕ) (sat : Ω → Rule)
    (NP UP advised : Ω → Set Language) (empty : Ω → Language)
    (codes : ∀ o, ∀ L ∈ NP o, ∃ c : Input → Row,
      (∀ x, addr o (c x) < 2^(4*(c x).1)) ∧
      (∀ x, L x = true ↔ sat o (c x) (trim (c x).1 (oracle (addr o) (sat o)))) ∧
      (∀ U : Language, (∀ x, U x = true ↔
        ∃! a : Fin (2^(4*(c x).1)), oracle (addr o) (sat o) (c x) a = true) → U ∈ UP o))
    (forget : ∀ o, UP o ⊆ NP o)
    (rowTest : ∀ o, (fun x => !(empty o x)) ∈ NP o)
    (success : ℕ → ℕ → Set Ω)
    (encode : ∀ o, empty o ∈ advised o → ∃ d, ∀ᶠ n in atTop, o ∈ success d n)
    (estimate : ∀ d, ∃ D : ℕ, ∀ᶠ n in atTop, ∃ s bits : ℕ,
      2*n+1 ≤ s ∧ s+bits ≤ n^D ∧ ∃ risk first second : ℝ,
      μ (success d n) ≤ ENNReal.ofReal risk ∧ risk ≤ first+second ∧
      FirstExposure n s first ∧
      SecondExposure bits (2^n/(1000*(2*s))) second) :
    ∃ o, NP o = UP o ∧ ¬{L : Language | (fun x => !(L x)) ∈ NP o} ⊆ advised o := by
  have tails (d) : ∀ᶠ n in atTop, μ (success d n) ≤ ENNReal.ofReal (2*(1/2:ℝ)^n) := by
    obtain ⟨D,h⟩ := estimate d
    filter_upwards [h,exponential_room D,eventually_ge_atTop 1] with n e room hn
    obtain ⟨s,bits,hs,hp,r,f,t,prob,u,a,b⟩ := e
    obtain ⟨cap,k⟩ := selection_room n s bits D hs hp room
    obtain ⟨co,tail⟩ := exposure_bounds _ _ _ _ _ _ a b
    exact prob.trans (ENNReal.ofReal_le_ofReal (two_exposures _ _ _ _ hn hs cap k r f t u co tail))
  obtain ⟨o,ho⟩ := simultaneous_failure μ success tails
  refine ⟨o,Set.Subset.antisymm ?_ (forget o),?_⟩
  · intro L h
    obtain ⟨c,hc,rep,compile⟩ := codes o L h
    exact compile L fun x => (rep x).trans (unique_address _ _ _ (hc x)).symm
  intro h
  obtain ⟨d,hd⟩ := encode o (h (show empty o ∈ {L : Language | (fun x => !(L x)) ∈ NP o}
    from rowTest o))
  obtain ⟨n,hn,bad⟩ := (hd.and (ho d)).exists
  exact bad hn

end RhoFloor.Track113
