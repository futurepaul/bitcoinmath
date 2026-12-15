module

public import RhoFloor.Frontier.Track82Plane

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open scoped Classical
variable {n k r : ℕ}

theorem middle (k : ℕ) : 4^k ≤ (2*k+1)*(2*k).choose k := by
  calc
    4^k = ∑ i ∈ range (2*k+1), (2*k).choose i := by
      rw [Nat.sum_range_choose, pow_mul]; rfl
    _ ≤ ∑ _i ∈ range (2*k+1), (2*k).choose k := sum_le_sum fun i _ => by
      simpa using Nat.choose_le_middle i (2*k)
    _ = _ := by simp

/-- Restriction of a linear detector to all middle-layer coefficients
on a fixed block of 2k independent coordinates. -/
theorem moore_ceiling
    (D : Word (Layer (Fin (2*k)) k) →ₗ[B] Word ↥(ball n r))
    (h : ∀ v, D v = 0 → v = 0) :
    (2*k).choose k ≤ (ball n r).card ∧
    4^(2*n+k) ≤ (2*k+1)*4^r*20^n := by
  have he := LinearMap.finrank_le_finrank_of_injective
    (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h))
  simp only [Word,finrank_pi,Fintype.card_coe] at he
  rw [← Nat.card_eq_fintype_card (α := Layer _ _),Set.powersetCard.card,Nat.card_fin] at he
  refine ⟨he,?_⟩
  have q := (middle k).trans (Nat.mul_le_mul_left _ he)
  have u : 4^k*4^n ≤ (2*k+1)*(4^r*5^n) := (Nat.mul_le_mul_right (4^n) q).trans (by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (ball_bound n r 4 (by decide)))
  rw [show 2*n+k = k+n+n by omega,pow_add,pow_add,show 20 = 5*4 by decide,mul_pow]
  apply (Nat.mul_le_mul_right _ u).trans
  exact le_of_eq (by ring)

def supported (V : Cube n → Cube n) (k : ℕ) (f : Word (Cube n)) :=
  ∃ U : Space (Cube n), U ≤ lin (coords V) ∧ dim U ≤ max 1 (2*k) ∧
    ∀ x y, (∀ u ∈ U, u x = u y) → f x = f y

theorem support_ceiling (hn : 0 < n) (F G : Equiv.Perm (Cube n)) {j : ℕ}
    (h : ∀ f, supported F j f → supported G k f → f ∈ (1 : Space (Cube n))) :
    j+k < n := by
  have bound (F G : Equiv.Perm (Cube n)) (a b : ℕ)
      (g : ∀ f, supported F a f → supported G b f → f ∈ (1 : Space (Cube n))) :
      2*a < n := by
    by_contra! ha
    let i : Fin n := ⟨0,hn⟩
    let f := coords G i
    have hu : supported F a f := by
      refine ⟨_,le_rfl,(lin_dim _).trans (by simpa using ha.trans (le_max_right 1 _)),fun x y he => ?_⟩
      rw [F.injective (funext fun i => he _ (lin_mem (coords F) i))]
    have hv : supported G b f := by
      refine ⟨B ∙ f,(span_singleton_le_iff_mem _ _).mpr (lin_mem _ _),?_,
        fun x y he => he f (mem_span_singleton_self _)⟩
      by_cases hf : f = 0
      · have hx := congrFun hf (G.symm 1)
        simp [f,coords] at hx
      exact (finrank_span_singleton hf).le.trans (le_max_left _ _)
    obtain ⟨c,hc⟩ := mem_one.mp (g f hu hv)
    have eq (x : Cube n) : c = x i := by simpa [f,coords] using congrFun hc (G.symm x)
    exact zero_ne_one ((eq 0).symm.trans (eq 1))
  have h1 := bound F G j k h
  have h2 := bound G F k j (fun f a b => h f b a)
  omega

theorem moore_log
    (D : Word (Layer (Fin (2*k)) k) →ₗ[B] Word ↥(ball n r))
    (h : ∀ v, D v = 0 → v = 0) :
    2*(n : ℝ)+k-r ≤ (1 + Real.log 5 / (2*Real.log 2))*n +
      Real.log (2*(k : ℝ)+1) / (2*Real.log 2) := by
  have he : (4 : ℝ)^(2*n+k) ≤ (2*(k : ℝ)+1)*4^r*20^n := by
    exact_mod_cast (moore_ceiling D h).2
  have t := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    show (20 : ℝ) = 4*5 by norm_num,Real.log_mul (by norm_num) (by norm_num),
    show (4 : ℝ) = 2^2 by norm_num,Real.log_pow] at t
  push_cast at t
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply le_of_mul_le_mul_right _ (show 0 < 2*Real.log 2 by positivity)
  rw [add_mul,div_mul_cancel₀ _ (by positivity),mul_right_comm (1+_),
    add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

end RhoFloor.Track82
