module
public import RhoFloor.Frontier.Track97Scale
public import RhoFloor.Frontier.Track97Feedback

@[expose] public section
noncomputable section
namespace RhoFloor.Track97
open Real Filter

def Schedule (K : ℕ) (a c z b ρ σ δ pW pE pD pG pT : ℝ) : Prop :=
  1 ≤ K ∧ 0 < σ ∧ σ < ρ ∧ 0 < δ ∧ 1 < K*σ ∧ 1 < K*ρ ∧ 1/2 < K*δ ∧
  pW*ρ < b ∧ δ+pE*ρ < b ∧ 2*b+pD*ρ < min (a-c*z) (min z (1+b)) ∧
  a+2*c*z+pG*ρ < 1/4 ∧ 2*a+5*c*z+pT*ρ < 2 ∧
  0 < a ∧ 0 < z ∧ 1 ≤ c ∧ 0 ≤ pW ∧ 0 ≤ pE ∧ 0 ≤ pD ∧ 0 ≤ pG ∧ 0 ≤ pT

theorem schedule_exists {c pW pE pD pG pT : ℝ} (hc : 1 ≤ c)
    (hw : 0 ≤ pW) (he : 0 ≤ pE) (hd : 0 ≤ pD) (hg : 0 ≤ pG) (ht : 0 ≤ pT) :
    ∃ K : ℕ, ∃ a z b ρ σ δ : ℝ, Schedule K a c z b ρ σ δ pW pE pD pG pT := by
  let z := 1/(160*c)
  let M := pW+pE+pD+pG+pT+1
  let ρ := z/(64*M)
  have hc0 : 0 < c := by linarith
  have hM : 0 < M := by unfold M; linarith
  have hz : 0 < z := by unfold z; positivity
  have hr : 0 < ρ := by unfold ρ; positivity
  have e : c*z = 1/160 := by unfold z; field_simp
  have u : z ≤ 1/160 := by nlinarith [mul_le_mul_of_nonneg_right hc hz.le]
  have m : M*ρ = z/64 := by unfold ρ; field_simp
  have h (p : ℝ) (hp : p ≤ M) : p*ρ ≤ z/64 :=
    (mul_le_mul_of_nonneg_right hp hr.le).trans m.le
  have w := h pW (by unfold M; linarith)
  have v := h pE (by unfold M; linarith)
  have d := h pD (by unfold M; linarith)
  have g := h pG (by unfold M; linarith)
  have t := h pT (by unfold M; linarith)
  obtain ⟨K,hk,hs,hρ,hδ⟩ := choose_scale (show 0 < ρ/2 by positivity)
    (show ρ/2 < ρ by linarith) (show 0 < z/32 by positivity)
  refine ⟨K,1/20,z,z/8,ρ,ρ/2,z/32,hk,by positivity,by linarith,by positivity,hs,hρ,hδ,
    ?_,?_,?_,?_,?_,by norm_num,hz,hc,hw,he,hd,hg,ht⟩
  · linarith
  · linarith
  · simp only [lt_min_iff]
    exact ⟨by linarith,by linarith,by linarith⟩
  · linarith
  · linarith

def batchFunction (F : (n : ℕ) → (Fin n → Bool) → Bool) (n t : ℕ)
    (x : Fin t → Fin n → Bool) : Bool := decide (∀ i, F n (x i) = true)

def ChargedOmega (S : Cost) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)^A → c*t*n*√(logb 2 n) ≤ S n t

def ModifiedClock (V : Cost) (K : ℕ) (σ δ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (2:ℝ)^(scale K n ^ σ) →
    t*(n:ℝ)*scale K n ^ δ < V n t

def Destinations (D : Cost) (N : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
    c*t*N n*√(logb 2 (N n)) ≤ D n t

theorem mode_overhead {S : Cost} {C c : ℝ} (hc : 0 < c) (hC : 0 < C)
    (pay : ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
      1 ≤ t → (t:ℝ) ≤ (n:ℝ)^A →
      c*t*n*√(logb 2 n) ≤ C*(S n t + t*(n:ℝ))) : ChargedOmega S := by
  refine ⟨c/(2*C),by positivity,?_⟩
  intro A ha
  have top := (Real.tendsto_sqrt_atTop.comp
    ((tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))))
  filter_upwards [pay A ha, top.eventually (eventually_ge_atTop (2*C/c))] with n hn h
  intro t ht hT
  change 2*C/c ≤ √(logb 2 n) at h
  rw [div_le_iff₀ hc] at h
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ (t:ℝ)*n by positivity)
  have h2 := hn t ht hT
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [h1,h2]

theorem pad_fourier {n N : ℝ} (hn : 1296 ≤ n) (h : n ≤ 36*N) :
    n*√(logb 2 n) ≤ 72*(N*√(logb 2 N)) := by
  have hp : 0 < N := by linarith
  have he : n ≤ N^2 := by nlinarith [show 36 ≤ N by linarith]
  have l := (logb_le_logb (by norm_num : (1:ℝ) < 2)
    (show 0 < n by linarith) (by positivity)).mpr he
  have e : logb 2 (N^2) = 2*logb 2 N := by unfold logb; rw [log_pow]; push_cast; ring
  rw [e] at l
  have h0 : 0 ≤ logb 2 N := div_nonneg (log_nonneg (by linarith)) (log_nonneg (by norm_num))
  have h1 := Real.sqrt_le_sqrt (show logb 2 n ≤ 2^2*logb 2 N by linarith)
  rw [sqrt_mul (by norm_num), sqrt_sq (by norm_num)] at h1
  calc
    _ ≤ (36*N)*(2*√(logb 2 N)) := mul_le_mul h h1 (by positivity) (by positivity)
    _ = _ := by ring

theorem phase_shift {X Y : Type} [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (L : X → Y) (shift : X → X) (phase : Y → Y)
    (inj : Function.Injective L) (comm : ∀ x, L (shift x) = phase (L x)) (x z : X) :
    (∑ y : Y, ∑ w : Y,
      if y = L x ∧ w = phase y ∧ w = L z then (1:ZMod 2) else 0) =
    if z = shift x then 1 else 0 := by
  rw [Fintype.sum_eq_single (L x)]
  · rw [Fintype.sum_eq_single (phase (L x))]
    · simp [← comm, inj.eq_iff, eq_comm]
    intro w hw
    simp [hw]
  intro y hy
  simp [hy]

-- S is for the joined language. The first pin selects the capped processor.
-- The second pin is used twice and followed by diagonal phase wiring.
theorem charged_split {ports : Prop} {K : ℕ} {a c z b ρ σ δ pW pE pD pG pT : ℝ}
    (ready : Schedule K a c z b ρ σ δ pW pE pD pG pT)
    {V D S : Cost} {N : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (clock : Schedule K a c z b ρ σ δ pW pE pD pG pT → ports → ModifiedClock V K σ δ)
    (uniform : ¬ports → Destinations D N)
    (compile : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ 36*N n ∧ ∀ t : ℕ, 1 ≤ t →
      max (V n t) (D n t) ≤ C*(S n t + t*(n:ℝ))) : ChargedOmega S := by
  by_cases yes : ports
  · have gap := clock ready yes
    obtain ⟨_,_,_,_,hσ,_,hδ,_⟩ := ready
    apply mode_overhead (show (0:ℝ) < 1 by norm_num) hC
    intro A hA
    filter_upwards [compile, gap, absorb_batches hσ A hA,
      bits_top.eventually (eventually_ge_atTop 1)] with n hc hv hb hn
    intro t ht hT
    have hN : √(logb 2 n) ≤ scale K n ^ δ := by
      unfold scale
      rw [← rpow_natCast_mul (by linarith)]
      apply le_trans (sqrt_le_sqrt (show logb 2 n ≤ bits n from Nat.le_ceil _))
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le hn hδ.le
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left hN (by positivity)).trans
      ((hv t ht (hT.trans hb)).le.trans ((le_max_left _ _).trans (hc.2 t ht)))
  obtain ⟨d,hd,hD⟩ := uniform yes
  apply mode_overhead (show 0 < d/72 by positivity) hC
  intro A _
  filter_upwards [compile,hD,eventually_ge_atTop 1296] with n hn hl hn0
  intro t ht _
  have he := mul_le_mul_of_nonneg_left (pad_fourier (by exact_mod_cast hn0 : (1296:ℝ) ≤ n) hn.1)
    (show 0 ≤ d*t by positivity)
  have h2 := (hl t ht).trans ((le_max_right _ _).trans (hn.2 t ht))
  linarith only [he,h2]

theorem qp_dichotomy {ports : Prop} {K : ℕ} {a c z b ρ σ δ pW pE pD pG pT : ℝ}
    (ready : Schedule K a c z b ρ σ δ pW pE pD pG pT)
    (F : (n : ℕ) → (Fin n → Bool) → Bool)
    (size : (n t : ℕ) → ((Fin t → Fin n → Bool) → Bool) → ℝ)
    (time : ℕ → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (run : ∀ᶠ n : ℕ in atTop, time n ≤ (n:ℝ)^p*(2:ℝ)^√(scale K n))
    {V D : Cost} {N : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (clock : Schedule K a c z b ρ σ δ pW pE pD pG pT → ports → ModifiedClock V K σ δ)
    (uniform : ¬ports → Destinations D N)
    (compile : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ 36*N n ∧ ∀ t : ℕ, 1 ≤ t →
      max (V n t) (D n t) ≤ C*(size n t (batchFunction F n t) + t*(n:ℝ))) :
    (∀ᶠ n : ℕ in atTop, time n ≤ (2:ℝ)^(bits n ^ (K+1))) ∧
    ChargedOmega (fun n t => size n t (batchFunction F n t)) := by
  refine ⟨?_,charged_split ready hC clock uniform compile⟩
  filter_upwards [run,qp_clock ready.1 hp] with n hr ht
  exact hr.trans ht

end RhoFloor.Track97
