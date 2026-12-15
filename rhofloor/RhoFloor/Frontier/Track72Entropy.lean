module

public import RhoFloor.Frontier.Track72Marginals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Entropy saturation, in natural units. This includes optimizations over
any family of probability spectra containing the actual mixed marginals. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Finset Real
variable {m : ℕ}

def probability {I : Type} [Fintype I] (p : I → ℝ) :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def uniform (m : ℕ) (_ : Fin m) : ℝ := (m : ℝ)⁻¹

def entropy (p : Fin m → ℝ) := ∑ i, -(p i * log (p i))

theorem entropy_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    -(x * log x) ≤ y - x - x * log y := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simpa using hy.le
  have q := log_le_sub_one_of_pos (div_pos hy h)
  rw [log_div hy.ne' h.ne'] at q
  have p := mul_le_mul_of_nonneg_left q h.le
  rw [mul_sub x (y/x),mul_div_cancel₀ _ h.ne'] at p
  linarith

theorem entropy_upper (hm : 0 < m) {p : Fin m → ℝ} (hp : probability p) :
    entropy p ≤ log m := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  have le := sum_le_sum (s := univ) (fun i _ => entropy_term (hp.1 i) (inv_pos.mpr h))
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,hp.2,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_inv_cancel₀ h.ne',log_inv] at le
  simpa [entropy] using le

theorem entropy_uniform (hm : 0 < m) : entropy (uniform m) = log m := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  simp [entropy,uniform,log_inv,← mul_assoc,mul_inv_cancel₀ h.ne']

def weighted (θ : Fin m → ℝ) (p : Fin m → Fin m → ℝ) := ∑ a, θ a * entropy (p a)

theorem saturation (hm : 0 < m) (θ : Fin m → ℝ) (hθ : probability θ)
    (D : Set (Fin m → Fin m → ℝ)) (valid : ∀ p ∈ D, ∀ a, probability (p a))
    (attained : (fun _ => uniform m) ∈ D) :
    IsGreatest (weighted θ '' D) (log m) := by
  constructor
  · refine ⟨_,attained,?_⟩
    simp only [weighted,entropy_uniform hm,← sum_mul,hθ.2,one_mul]
  rintro _ ⟨p,hp,rfl⟩
  have le := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (entropy_upper hm (valid p hp i)) (hθ.1 i))
  rw [← sum_mul,hθ.2,one_mul] at le
  exact le

def supportMarg (d : Sym m → ℝ) (a i : Fin m) :=
  ∑ p : Sym m, if p a = i then d p else 0

theorem support_prob {d : Sym m → ℝ} (h : probability d) (a : Fin m) :
    probability (supportMarg d a) := by
  constructor
  · intro i
    exact sum_nonneg (fun p _ => by split; exact h.1 p; exact le_rfl)
  unfold supportMarg
  rw [sum_comm]
  simpa using h.2

theorem support_entropy (hm : 0 < m) (θ : Fin m → ℝ) (hθ : probability θ) :
    IsGreatest {z | ∃ d : Sym m → ℝ, probability d ∧ weighted θ (supportMarg d) = z}
      (log m) := by
  let D := {p | ∃ d : Sym m → ℝ, probability d ∧ supportMarg d = p}
  have att : (fun _ => uniform m) ∈ D := by
    have h : (0 : ℝ) < m.factorial := by positivity
    refine ⟨fun _ => (m.factorial : ℝ)⁻¹,⟨fun _ => by positivity,?_⟩,?_⟩
    · simp [Sym,Fintype.card_perm,mul_inv_cancel₀ h.ne']
    funext a i
    have hp : (0 : ℝ) < m := by exact_mod_cast hm
    have g : (m : ℝ) * ∑ p : Sym m, (if p a = i then (1 : ℝ) else 0) = m.factorial := by
      exact_mod_cast (show (m : ℚ) * ∑ p : Sym m, (if p a = i then (1 : ℚ) else 0) =
        m.factorial from flat_mass a i)
    change (∑ p : Sym m, if p a = i then (m.factorial : ℝ)⁻¹ else 0) = (m : ℝ)⁻¹
    apply mul_left_cancel₀ hp.ne'
    rw [mul_inv_cancel₀ hp.ne']
    have eq := congrArg (· * (m.factorial : ℝ)⁻¹) g
    simpa only [mul_assoc,sum_mul,ite_mul,zero_mul,one_mul,mul_inv_cancel₀ h.ne'] using eq
  have hs := saturation hm θ hθ D (by
    rintro _ ⟨d,h,rfl⟩
    exact support_prob h) att
  have he : weighted θ '' D = {z | ∃ d : Sym m → ℝ, probability d ∧ weighted θ (supportMarg d) = z} := by
    ext z
    constructor
    · rintro ⟨_,⟨d,h,rfl⟩,rfl⟩
      exact ⟨_,h,rfl⟩
    rintro ⟨d,h,rfl⟩
    exact ⟨_,⟨_,h,rfl⟩,rfl⟩
  rwa [← he]

theorem marginal_entropy (χ : Character m) (hm : 0 < m) (θ : Fin m → ℝ)
    (hθ : probability θ) (D : Set (Fin m → Fin m → ℝ))
    (valid : ∀ p ∈ D, ∀ a, probability (p a))
    (state : (fun a i => ((rho χ a i i : ℚ) : ℝ)) ∈ D) :
    IsGreatest (weighted θ '' D) (log m) := by
  apply saturation hm θ hθ D valid
  change (fun _ : Fin m => fun _ : Fin m => (m : ℝ)⁻¹) ∈ D
  simpa [maximally_mixed,Matrix.one_apply] using state

end RhoFloor.Track72
