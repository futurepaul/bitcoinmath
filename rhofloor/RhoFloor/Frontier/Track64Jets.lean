module

public import RhoFloor.Frontier.Track64Vandermonde

@[expose] public section

namespace RhoFloor.Track64
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58 RhoFloor.Track61

open Polynomial

variable {n d k : ℕ} {a b : ℂ} {f g : Vec n → ℂ}

/-- Positive-weight power-sum expressions, indexed by weight and by the
coefficient of the one-part partition. Products have at least two parts. -/
inductive Power (n : ℕ) : ℕ → ℂ → (Vec n → ℂ) → Prop
  | atom (k : ℕ) (h : 0 < k) : Power n k 1 (fermat k)
  | zero (k : ℕ) (h : 0 < k) : Power n k 0 0
  | add {i a b f g} : Power n i a f → Power n i b g → Power n i (a+b) (f+g)
  | scale (c : ℂ) {i a f} : Power n i a f → Power n i (c*a) (c • f)
  | mul {i j a b f g} : Power n i a f → Power n j b g → Power n (i+j) 0 (f*g)

theorem Power.pos (h : Power n d a f) : 0 < d := by induction h <;> omega

theorem Power.cont (h : Power n d a f) : Continuous f := by
  induction h with
  | atom => unfold fermat; fun_prop
  | zero => exact continuous_zero
  | add _ _ h k => exact h.add k
  | scale _ _ h => exact continuous_const.smul h
  | mul _ _ h k => exact h.mul k

theorem Power.hom (h : Power n d a f) (t : ℂ) (x : Vec n) : f (t • x) = t^d * f x := by
  induction h with
  | atom => simp [fermat,mul_pow,Finset.mul_sum]
  | zero => simp
  | add _ _ h k => simp [h,k,mul_add]
  | scale _ _ h => simp [h,mul_left_comm]
  | mul _ _ h k => simp [h,k,pow_add]; ring

def powerJet (p u : Vec n) (d : ℕ) : ℂ[X] :=
  ∑ i ∈ range (d+1), C ((d.choose i:ℂ) * weighted (p^d) (u^i)) * X^i

theorem jet_eval (p u : Vec n) (d : ℕ) (t : ℂ) :
    (powerJet p u d).eval t = fermat d (p + t • (p*u)) := by
  simp only [powerJet,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,weighted,
    LinearMap.coe_mk,AddHom.coe_mk,Pi.pow_apply,Finset.mul_sum,Finset.sum_mul,fermat,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [show p j + t * (p j * u j) = p j * (t*u j + 1) by ring,mul_pow,add_pow,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,one_pow]; ring

theorem jet_coeff (p u : Vec n) (d k : ℕ) :
    (powerJet p u d).coeff k = (d.choose k:ℂ) * weighted (p^d) (u^k) := by
  simp only [powerJet,Polynomial.finsetSum_coeff,coeff_C_mul_X_pow]
  by_cases hk : k < d+1
  · simp [hk]
  · have h0 := Nat.choose_eq_zero_of_lt (by omega : d < k)
    simp [hk,h0]

def Tangent (p u : Vec n) (d : ℕ) :=
  ∀ i, 1 ≤ i → i ≤ d-2 → weighted (p^i) u = 0

private theorem jet_zero (p u : Vec n) (d : ℕ) (h : fermat d p = 0) :
    (powerJet p u d).coeff 0 = 0 := by
  simpa [coeff_zero_eq_eval_zero,jet_eval] using h

private theorem jet_one (p u : Vec n) (d : ℕ) :
    (powerJet p u d).coeff 1 = d * weighted (p^d) u := by simp [jet_coeff]

private theorem power_line (h : Power n k a f) (hd : 3 ≤ d) (hk : k ≤ d)
    (p u : Vec n) (hp : BasePoint d p) :
    ∃ P : ℂ[X], (∀ t, P.eval t = f (p + t • (p*u))) ∧ P.coeff 0 = 0 ∧
      P.coeff 1 = a * (powerJet p u k).coeff 1 ∧
      (Tangent p u d → (k = 1 → P = 0) ∧ P.coeff 3 = a * (powerJet p u k).coeff 3) := by
  induction h with
  | atom k h =>
    have hz := jet_zero p u k (hp.2.2 k h hk)
    refine ⟨_,jet_eval p u k,hz,by simp,fun ht => ⟨?_,by simp⟩⟩
    rintro rfl
    have h₁ := jet_one p u 1
    rw [ht 1 le_rfl (by omega),mul_zero] at h₁
    simp [powerJet,range_add_one] at hz h₁ ⊢
    simp [hz,h₁]
  | zero => exact ⟨0,by simp⟩
  | add _ _ ih ig =>
    obtain ⟨P,hP,p0,p1,p3⟩ := ih hk
    obtain ⟨Q,hQ,q0,q1,q3⟩ := ig hk
    refine ⟨P+Q,by simp [hP,hQ],by simp [p0,q0],by simp [p1,q1,add_mul],fun ht => ?_⟩
    exact ⟨fun he => by simp [(p3 ht).1 he,(q3 ht).1 he],
      by simp [(p3 ht).2,(q3 ht).2,add_mul]⟩
  | scale c _ ih =>
    obtain ⟨P,hP,p0,p1,p3⟩ := ih hk
    refine ⟨C c*P,by simp [hP],by simp [p0],by simp [p1,mul_assoc],fun ht => ?_⟩
    exact ⟨fun he => by simp [(p3 ht).1 he],by simp [(p3 ht).2,mul_assoc]⟩
  | @mul i j a b f g hf hg ih ig =>
    obtain ⟨P,hP,p0,p1,p3⟩ := ih (by omega)
    obtain ⟨Q,hQ,q0,q1,q3⟩ := ig (by omega)
    have hi := hf.pos
    have hj := hg.pos
    refine ⟨P*Q,by simp [hP,hQ],by simp [p0,q0],?_,fun ht => ⟨by omega,?_⟩⟩
    · rw [zero_mul]
      have hmul := mul_dvd_mul (X_pow_dvd_iff.mpr (show ∀ i < 1, P.coeff i = 0 by intro i hi; interval_cases i; exact p0)) (X_pow_dvd_iff.mpr (show ∀ i < 1, Q.coeff i = 0 by intro i hi; interval_cases i; exact q0))
      rw [← pow_add] at hmul
      exact X_pow_dvd_iff.mp hmul 1 (by decide)
    by_cases h : i = 1
    · simp [(p3 ht).1 h]
    by_cases e : j = 1
    · simp [(q3 ht).1 e]
    rw [jet_one,ht i hi (by omega)] at p1
    rw [jet_one,ht j hj (by omega)] at q1
    have ha : X^2 ∣ P := X_pow_dvd_iff.mpr (by intro i hi; interval_cases i <;> simp [p0,p1])
    have hb : X^2 ∣ Q := X_pow_dvd_iff.mpr (by intro i hi; interval_cases i <;> simp [q0,q1])
    rw [zero_mul]
    exact X_pow_dvd_iff.mp (show X^(2+2) ∣ P*Q by rw [pow_add]; exact mul_dvd_mul ha hb) 3 (by decide)

theorem newton_tangentJet_s3_weightedFermat (h : Power n d a f) (hd : 3 ≤ d)
    (ha : a ≠ 0) (p u : Vec n) (hp : BasePoint d p) (ht : Tangent p u d)
    (hz : ∀ t : ℂ, f (p + t • (p*u)) = 0) :
    weighted (p^d) (u^3) = 0 := by
  obtain ⟨P,hP,_,_,hc⟩ := power_line h hd le_rfl p u hp
  have he : P = 0 := Polynomial.funext fun t => by simp [hP,hz]
  have h₃ := (hc ht).2
  have hn : (d.choose 3 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne'
  simpa [he,jet_coeff,ha,hn] using h₃.symm

theorem Power.smooth (h : Power n d a f) (hd : 3 ≤ d) (ha : a ≠ 0)
    (p : Vec n) (hp : BasePoint d p) (hn : 0 < n) : SmoothZero f p := by
  let i : Fin n := ⟨0,hn⟩
  let u : Vec n := Pi.single i 1
  obtain ⟨P,hP,h0,h1,_⟩ := power_line h hd le_rfl p u hp
  refine ⟨?_,p*u,P.coeff 1,?_,?_⟩
  · simpa [coeff_zero_eq_eval_zero,hP] using h0
  · simp [h1,jet_one,ha,weighted,u,Pi.single_apply,hp.2.1,show d ≠ 0 by omega]
  simp_rw [← hP]
  simpa [← coeff_zero_eq_eval_zero,coeff_derivative] using P.hasDerivAt (0:ℂ)

def coupled (n d : ℕ) (c : ℂ) (x : Vec n) := fermat d x + c * (fermat 2 x)^(d/2)

theorem coupled_jet (hd : 4 ≤ d) (he : Even d) (c : ℂ) (p u : Vec n)
    (hp : BasePoint d p) (ht : weighted (p^2) u = 0)
    (hz : ∀ t : ℂ, coupled n d c (p + t • (p*u)) = 0) :
    weighted (p^d) (u^(d-1)) = 0 := by
  have h0 := jet_zero p u 2 (hp.2.2 2 (by decide) (by omega))
  have h1 := jet_one p u 2
  rw [ht,mul_zero] at h1
  have hq : X^2 ∣ powerJet p u 2 := X_pow_dvd_iff.mpr (by
    intro i hi; interval_cases i <;> assumption)
  have hg : X^d ∣ powerJet p u d := by
    have hh : powerJet p u d = -C c * (powerJet p u 2)^(d/2) := by
      apply Polynomial.funext
      intro t
      simp only [eval_mul,eval_neg,eval_C,eval_pow,jet_eval,neg_mul]
      exact eq_neg_of_add_eq_zero_left (hz t)
    rw [hh]
    apply dvd_mul_of_dvd_right
    have h := pow_dvd_pow_of_dvd hq (d/2)
    rwa [← pow_mul,Nat.mul_div_cancel' he.two_dvd] at h
  have h := X_pow_dvd_iff.mp hg (d-1) (by omega)
  exact (mul_eq_zero.mp (by rw [← jet_coeff]; exact h :
    (d.choose (d-1):ℂ) * weighted (p^d) (u^(d-1)) = 0)).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

end
end RhoFloor.Track64
