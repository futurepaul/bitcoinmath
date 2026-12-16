module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track101
open Real Filter Topology Finset

-- V is the charge of the alleged t-batch implementation, including mode pins.
-- E = d j a. W pays all regular wiring. H counts calls before padding.
def Stack (C q V N E x y : ℝ) : Prop :=
  ∃ W H groups : ℝ, 0 ≤ W ∧ 0 ≤ H ∧ 0 ≤ groups ∧
    W+H ≤ C*E*(x/q+1) ∧ groups*N ≤ H+N ∧ E*y ≤ W+groups*V

theorem batch_substitution {C q V N E x y ε : ℝ} (p : 0 < E) (c : 1 ≤ C)
    (e : 0 ≤ ε) (u : 0 < q) (n : 0 ≤ N)
    (implementation : V ≤ (1+ε*q)*N) (stack : Stack C q V N E x y) :
    y ≤ C*((q⁻¹+ε)*x+1+ε*q+(1+ε*q)*N/E) := by
  obtain ⟨W,H,g,hW,_,hg,pay,pad,eval⟩ := stack
  have w : W ≤ (1+ε*q)*W := by nlinarith [mul_nonneg (mul_nonneg e u.le) hW]
  have b := mul_le_mul_of_nonneg_left implementation hg
  have d := mul_le_mul_of_nonneg_left pad (show 0 ≤ 1+ε*q by positivity)
  have a := mul_le_mul_of_nonneg_left pay (show 0 ≤ 1+ε*q by positivity)
  have extra := mul_le_mul_of_nonneg_right c (show 0 ≤ (1+ε*q)*N by positivity)
  apply le_of_mul_le_mul_left _ p
  calc
    _ ≤ (1+ε*q)*(C*E*(x/q+1)) + C*((1+ε*q)*N) := by
      linarith only [w,b,d,a,eval,extra]
    _ = _ := by field_simp; ring

theorem half_step {C q V N E x y : ℝ} (p : 0 < E) (c : 1 ≤ C)
    (large : 8*C ≤ q) (n : 0 ≤ N) (pad : N ≤ E) (hx : 0 ≤ x)
    (implementation : V ≤ (1+q/(8*C))*N) (stack : Stack C q V N E x y) :
    y ≤ x/2+q := by
  have hc : 0 < C := by linarith
  have hq : 0 < q := by linarith
  have h := batch_substitution p c (ε := 1/(8*C)) (by positivity) hq n
    (by rwa [one_div,inv_mul_eq_div]) stack
  have u : C*q⁻¹ ≤ 1/8 := by rw [← div_eq_mul_inv,div_le_iff₀ hq]; linarith
  have v : (1+1/(8*C)*q)*N/E ≤ 1+1/(8*C)*q :=
    (div_le_iff₀ p).mpr (mul_le_mul_of_nonneg_left pad (by positivity))
  have e : C*(1/(8*C)) = 1/8 := by field_simp
  linarith only [h,mul_le_mul_of_nonneg_left v hc.le,mul_le_mul_of_nonneg_right u hx,
    congrArg (· * x) e,congrArg (· * q) e,large,hx,hq]

-- Each small-processor volume is normalized by its own exterior count.
-- The inequalities are forward simulation bounds, unconditional on a cheap batch.
def DescentData (C q N V : ℝ) (L : ℕ) (x E : ℕ → ℝ) : Prop :=
  1 ≤ C ∧ 8*C ≤ q ∧ 0 < N ∧ x 0 ≤ 2^L*q ∧
  ∀ i < L, 0 ≤ x i ∧ N ≤ E i ∧ Stack C q V N (E i) (x i) (x (i+1))

theorem exact_descent {C q N V : ℝ} {L : ℕ} {x E : ℕ → ℝ}
    (data : DescentData C q N V L x E) (original : 3*q < x L) :
    (1+q/(8*C))*N < V := by
  obtain ⟨c,hq,n,init,step⟩ := data
  by_contra! cheap
  have bound (i : ℕ) (hi : i ≤ L) : x i ≤ 2^(L-i)*q+2*q := by
    induction i with
    | zero => simp only [Nat.sub_zero]; linarith
    | succ i ih =>
      obtain ⟨hx,p,s⟩ := step i hi
      have h := half_step (n.trans_le p) c hq n.le p hx cheap s
      have v := ih (by omega)
      rw [show L-i = L-(i+1)+1 by omega,pow_succ] at v
      linarith
  have h := bound L le_rfl
  rw [Nat.sub_self,pow_zero] at h
  linarith

theorem descent_instance :
    DescentData 1 8 1 100 2 (fun i => if i = 0 then 32 else 30) (fun _ => 4) ∧
    (3:ℝ)*8 < 30 := by
  refine ⟨⟨by norm_num,by norm_num,by norm_num,by norm_num,?_⟩,by norm_num⟩
  intro i _
  refine ⟨?_,by norm_num,0,2,2,by norm_num,by norm_num,by norm_num,?_,by norm_num,?_⟩ <;>
    by_cases e : i = 0 <;> norm_num [e]

theorem polynomial_padding {A n t : ℝ} (hn : 1 ≤ n) (ht : t ≤ n^A) :
    t*n ≤ n^(⌈A⌉₊+2) := by
  have p : 0 ≤ n := by linarith
  have h := Real.rpow_le_rpow_of_exponent_le hn (Nat.le_ceil A)
  rw [rpow_natCast] at h
  rw [pow_add]
  exact mul_le_mul (ht.trans h) (by nlinarith) p (by positivity)

def gain (e : ℝ) (n : ℕ) := (logb 2 n/logb 2 (2*logb 2 n))^e

theorem gain_top {e : ℝ} (he : 0 < e) : Tendsto (gain e) atTop atTop := by
  have h := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have low : Tendsto (fun n : ℕ => √(logb 2 n)) atTop atTop := tendsto_sqrt_atTop.comp h
  suffices H : Tendsto (fun n : ℕ => logb 2 n/logb 2 (2*logb 2 n)) atTop atTop from
    (tendsto_rpow_atTop he).comp H
  refine tendsto_atTop_mono' _ ?_ low
  have aux := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).const_mul_left
    (2/log 2)).tendsto_div_nhds_zero
  filter_upwards [h.eventually (eventually_ge_atTop 2),
    h.eventually (aux.eventually (gt_mem_nhds zero_lt_one))] with n hn hb
  change 2 ≤ logb 2 n at hn
  let x := logb 2 n
  change (2/log 2 * log x)/x^((1:ℝ)/2) < 1 at hb
  have hx : 0 < x := by unfold x; linarith
  rw [div_lt_iff₀ (by positivity),one_mul,← sqrt_eq_rpow] at hb
  have hd : 0 < logb 2 (2*x) := logb_pos (by norm_num) (by unfold x; linarith)
  have hh : logb 2 (2*x) ≤ √x := by
    have hl := log_le_log (by norm_num : (0:ℝ) < 2) hn
    rw [logb,log_mul (by norm_num) hx.ne']
    apply le_trans _ hb.le
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right (log_pos (by norm_num))]
    linarith
  exact (le_div_iff₀ hd).mpr ((mul_le_mul_of_nonneg_left hh (sqrt_nonneg x)).trans_eq
    (mul_self_sqrt hx.le))

theorem gain_ceiling {e : ℝ} (he : 0 < e) (hl : e ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, gain e n ≤ √(logb 2 n) := by
  have h := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with n hn
  change 1 ≤ logb 2 n at hn
  have hd : 1 ≤ logb 2 (2*logb 2 n) := by
    have h2 := (logb_le_logb (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2)
      (show 0 < 2*logb 2 n by linarith)).mpr (by linarith)
    have one : logb 2 2 = 1 := div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne'
    rwa [one] at h2
  rw [sqrt_eq_rpow]
  exact (rpow_le_rpow (div_nonneg (by linarith) (by linarith))
    (div_le_self (by linarith) hd) he.le).trans (rpow_le_rpow_of_exponent_le hn hl)

-- Costs are for the single joined checker. Original volumes X n i are per
-- exterior bit. The stacked implementation has all padding and wire costs.
def Charged (S : ℕ → ℕ → ℝ) (e : ℝ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)^A → c*(t*(n:ℝ))*gain e n ≤ S n t

def Batches (S : ℕ → ℕ → ℝ) (e A C B : ℝ) (L : ℕ → ℕ)
    (X E : ℕ → ℕ → ℝ) : Prop :=
  1 ≤ C ∧ (∀ᶠ n : ℕ in atTop, X n 0 ≤ 2^(L n)*gain e n ∧ 3*gain e n < X n (L n)) ∧
  ∀ᶠ n : ℕ in atTop, ∀ i < L n, 0 ≤ X n i ∧ (n:ℝ)^(⌈A⌉₊+2) ≤ E n i ∧
    ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)^A →
      Stack C (gain e n) (B*(S n t+t*(n:ℝ))) (t*(n:ℝ)) (E n i) (X n i) (X n (i+1))

theorem descent_batches {S : ℕ → ℕ → ℝ} {e A C B : ℝ} {L : ℕ → ℕ} {X E : ℕ → ℕ → ℝ}
    (he : 0 < e) (hb : 0 < B) (batch : Batches S e A C B L X E) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)^A →
      c*(t*(n:ℝ))*gain e n ≤ S n t := by
  obtain ⟨hc,initial,stack⟩ := batch
  have cp : 0 < C := by linarith
  refine ⟨1/(16*C*B),by positivity,?_⟩
  filter_upwards [initial,stack,eventually_ge_atTop 1,
    (gain_top he).eventually (eventually_ge_atTop (max (8*C) (16*C*B)))] with n hi h hn hq
  intro t ht hp
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have nn : 0 < t*(n:ℝ) := by positivity
  rw [max_le_iff] at hq
  have data : DescentData C (gain e n) (t*(n:ℝ)) (B*(S n t+t*(n:ℝ))) (L n) (X n) (E n) := by
    refine ⟨hc,hq.1,nn,hi.1,?_⟩
    intro i hL
    obtain ⟨x,y,z⟩ := h i hL
    exact ⟨x,(polynomial_padding hn' hp).trans y,z t ht hp⟩
  have d := exact_descent data hi.2
  field_simp at d ⊢
  linarith only [d,mul_le_mul_of_nonneg_right hq.2 nn.le,mul_pos cp nn]

theorem pad_fourier {n M : ℝ} (hn : 1296 ≤ n) (h : n ≤ 36*M) :
    n*√(logb 2 n) ≤ 72*(M*√(logb 2 M)) := by
  have hp : 0 < M := by linarith
  have l := (logb_le_logb (by norm_num : (1:ℝ) < 2)
    (show 0 < n by linarith) (show 0 < M^2 by positivity)).mpr
    (show n ≤ M^2 by nlinarith [show 36 ≤ M by linarith])
  have e : logb 2 (M^2) = 2*logb 2 M := by unfold logb; rw [log_pow]; push_cast; ring
  rw [e] at l
  have h0 : 0 ≤ logb 2 M := div_nonneg (log_nonneg (by linarith)) (log_nonneg (by norm_num))
  have h1 := sqrt_le_sqrt (show logb 2 n ≤ 2^2*logb 2 M by linarith)
  rw [sqrt_mul (by norm_num),sqrt_sq (by norm_num)] at h1
  calc
    _ ≤ (36*M)*(2*√(logb 2 M)) := mul_le_mul h h1 (by positivity) (by positivity)
    _ = _ := by ring

def Uniform (S : ℕ → ℕ → ℝ) (B : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∃ h : ℕ,
    let M := (9:ℝ)^h
    4*M ≤ n ∧ (n:ℝ) ≤ 36*M ∧ ∀ t : ℕ, 1 ≤ t →
      d*t*(M*√(logb 2 M)) ≤ B*(S n t+t*(n:ℝ))

theorem charged_dichotomy {S : ℕ → ℕ → ℝ} {B k ν : ℝ}
    (hb : 0 < B) (hν : 0 < ν) (hk : 2*ν < k)
    (inputs : (∀ A : ℝ, 0 ≤ A → ∃ C L X E, Batches S (ν/k) A C B L X E) ∨ Uniform S B) :
    Charged S (ν/k) := by
  have k0 : 0 < k := by linarith
  have he : 0 < ν/k := by positivity
  intro A ha
  rcases inputs with left|⟨d,hd,right⟩
  · obtain ⟨C,L,X,E,b⟩ := left A ha
    exact descent_batches he hb b
  refine ⟨d/(144*B),by positivity,?_⟩
  filter_upwards [right,eventually_ge_atTop 1296,
    gain_ceiling he ((div_le_iff₀ k0).mpr (by linarith)),
    (gain_top he).eventually (eventually_ge_atTop (144*B/d))] with n u hn hq hg
  obtain ⟨h,_,pad,cost⟩ := u
  intro t ht _
  have p := pad_fourier (by exact_mod_cast hn : 1296 ≤ (n:ℝ)) pad
  have v := mul_le_mul_of_nonneg_left p (show 0 ≤ d*t by positivity)
  have a := mul_le_mul_of_nonneg_left hq (show 0 ≤ d*t*n by positivity)
  rw [div_le_iff₀ hd] at hg
  have b := mul_le_mul_of_nonneg_right hg (show 0 ≤ t*(n:ℝ) by positivity)
  field_simp
  linarith only [a,b,v,cost t ht]

theorem entropy_ceiling {D r q t n A C : ℝ} (hd : 0 < D) (hr : 0 < q)
    (ht : 0 ≤ t) (hn : 1 ≤ n) (hc : 0 ≤ C) (dest : q ≤ r)
    (poly : r ≤ n^A) (paid : r ≤ C*D*t*n) :
    r*√(logb 2 q)/D ≤ C*t*n*√(A*logb 2 n) := by
  have h := (logb_le_logb (by norm_num : (1:ℝ) < 2) hr (hr.trans_le (dest.trans poly))).mpr
    (dest.trans poly)
  unfold logb at h
  rw [log_rpow (by linarith : 0 < n),mul_div_assoc] at h
  rw [div_le_iff₀ hd]
  have hn' : 0 ≤ n := by linarith
  apply le_trans (mul_le_mul paid (sqrt_le_sqrt h) (sqrt_nonneg _) (by positivity))
  exact le_of_eq (by unfold logb; ring)

-- The finite Fourier *upper* theorem supplies the linear circuit size L.
theorem fourier_upper {L M n C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hn : 2 ≤ n) (hm : 1 ≤ M) (fit : 4*M ≤ n)
    (linear : L ≤ C*M*(logb 2 M)^((1:ℝ)/2+τ)) (t : ℕ) :
    t*(16*L+16*M) ≤ 16*(C+1)*t*n*(logb 2 n)^((1:ℝ)/2+τ) := by
  have m : 0 < M := by linarith
  have h : M ≤ n := by linarith
  have p : 0 ≤ logb 2 M := div_nonneg (log_nonneg hm) (log_nonneg (by norm_num))
  have r := (logb_le_logb (by norm_num : (1:ℝ) < 2) m (m.trans_le h)).mpr h
  have u : 1 ≤ logb 2 n := by
    rw [logb,le_div_iff₀ (log_pos (by norm_num)),one_mul]
    exact log_le_log (by norm_num) hn
  have v : M ≤ n*(logb 2 n)^((1:ℝ)/2+τ) :=
    h.trans (le_mul_of_one_le_right (by linarith) (one_le_rpow u (by positivity)))
  have a : L ≤ C*n*(logb 2 n)^((1:ℝ)/2+τ) := linear.trans (by gcongr)
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_left a (Nat.cast_nonneg t)]


theorem batch_model (A : ℝ) :
    Batches (fun n t => 4*gain (1/3) n*(t*(n:ℝ))) (1/3) A 1 1
      (fun _ => 2) (fun n _ => 4*gain (1/3) n) (fun n _ => (n:ℝ)^(⌈A⌉₊+2)) := by
  have ev := (gain_top (by norm_num : (0:ℝ) < 1/3)).eventually (eventually_gt_atTop 8)
  refine ⟨le_rfl,?_,?_⟩
  · filter_upwards [ev] with n hn
    constructor <;> linarith
  filter_upwards [ev,eventually_ge_atTop 1] with n hn hp
  intro i _
  let E := (n:ℝ)^(⌈A⌉₊+2)
  have hE : 0 < E := by unfold E; positivity
  have hq : 0 < gain (1/3) n := by linarith
  refine ⟨by positivity,le_rfl,?_⟩
  intro t ht _
  let N := t*(n:ℝ)
  have hN : 0 < N := by unfold N; positivity
  refine ⟨0,E,E/N,le_rfl,hE.le,by positivity,?_,?_,?_⟩
  · change 0+E ≤ 1*E*(4*gain (1/3) n/gain (1/3) n+1)
    field_simp
    linarith
  · change E/N*N ≤ E+N
    rw [div_mul_cancel₀ _ hN.ne']
    linarith
  · change E*(4*gain (1/3) n) ≤ 0+E/N*(1*(4*gain (1/3) n*N+N))
    field_simp
    linarith

theorem maximal_board {n : ℕ} (hn : 4 ≤ n) :
    let M := 9^Nat.log 9 (n/4)
    4*M ≤ n ∧ n < 36*M := by
  have h := Nat.pow_log_le_self 9 (show n/4 ≠ 0 by omega)
  have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 9) (n/4)
  rw [pow_succ] at h'
  dsimp
  omega

theorem uniform_model :
    Uniform (fun n t => (t:ℝ)*((n:ℝ)*√(logb 2 n))) 1 := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  let h := Nat.log 9 (n/4)
  let M := (9:ℝ)^h
  have hM : 0 < M := by unfold M; positivity
  have lo : 4*M ≤ (n:ℝ) := by unfold M h; exact_mod_cast (maximal_board hn).1
  have hi : (n:ℝ) < 36*M := by unfold M h; exact_mod_cast (maximal_board hn).2
  refine ⟨h,lo,hi.le,?_⟩
  intro t _
  have le : M ≤ (n:ℝ) := by linarith
  have v := (logb_le_logb (by norm_num : (1:ℝ) < 2) hM (hM.trans_le le)).mpr le
  rw [one_mul,one_mul]
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  exact mul_le_mul_of_nonneg_left (mul_le_mul le (sqrt_le_sqrt v) (sqrt_nonneg _)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end RhoFloor.Track101
