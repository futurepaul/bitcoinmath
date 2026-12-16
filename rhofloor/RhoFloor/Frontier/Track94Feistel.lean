module

public import RhoFloor.Frontier.Track67Program
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

variable {L R Ω : Type}

def shear [AddCommGroup L] (f : R → L) : Equiv.Perm (L × R) where
  toFun p := (p.1+f p.2,p.2)
  invFun p := (p.1-f p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp

def triple [AddCommGroup L] [AddCommGroup R] (f h : R → L) (g : L → R) :
    Equiv.Perm (L × R) :=
  (shear f).trans ((Equiv.prodComm L R).trans ((shear g).trans
    ((Equiv.prodComm R L).trans (shear h))))

theorem three_shears [AddCommGroup L] [AddCommGroup R] (f h : R → L) (g : L → R)
    (x y a b : L × R) (first : a = (x.1+f x.2,x.2))
    (second : b = (a.1,a.2+g a.1)) :
    triple f h g x = y ↔ g a.1 = y.2-x.2 ∧ h y.2 = y.1-a.1 := by
  subst a b
  simp only [triple,Equiv.trans_apply,shear,Equiv.coe_fn_mk,Equiv.prodComm_apply]
  rw [Prod.ext_iff]
  dsimp
  constructor
  · rintro ⟨u,v⟩
    rw [v] at u
    exact ⟨eq_sub_iff_add_eq.mpr ((add_comm ..).trans v),
      eq_sub_iff_add_eq.mpr ((add_comm ..).trans u)⟩
  rintro ⟨u,v⟩
  simp [u,v]

variable [Fintype Ω]

/-- First-round coins index rows. Good rows have distinct intermediate lefts,
and the target has distinct rights. The two fresh function tables are independent. -/
theorem shear_kernel (law right left : Ω → ℚ) (good : Finset Ω) {ξ l r : ℚ}
    (nn : ∀ i, 0 ≤ law i ∧ 0 ≤ right i ∧ 0 ≤ left i)
    (collision : 1-ξ ≤ ∑ i ∈ good, law i)
    (second : ∀ i ∈ good, right i = r) (third : ∀ i ∈ good, left i = l)
    (hr : 0 ≤ r) (hl : 0 ≤ l) :
    (1-ξ)*(r*l) ≤ ∑ i, law i * (right i * left i) := by
  apply (mul_le_mul_of_nonneg_right collision (mul_nonneg hr hl)).trans
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ good)
    (fun i _ _ => mul_nonneg (nn i).1 (mul_nonneg (nn i).2.1 (nn i).2.2)))
  exact sum_le_sum fun i hi => by rw [second i hi,third i hi]

theorem inverse_kernel (K : Ω → Ω → ℚ) (x y : Ω) (good : Finset Ω) {ξ u : ℚ}
    (hu : 0 ≤ u) (hξ : ξ ≤ 1) (nn : ∀ i j, 0 ≤ K i j)
    (step : ∀ i, ∀ z ∈ good, (1-ξ)*u ≤ K i z)
    (volume : 1-ξ ≤ good.card*u) :
    (1-ξ)^3*u ≤ ∑ z, K x z * K y z := by
  have hn := mul_nonneg (sub_nonneg.mpr hξ) hu
  calc
    _ ≤ (good.card:ℚ)*((1-ξ)*u*((1-ξ)*u)) := by
      linarith [mul_le_mul_of_nonneg_right volume (mul_nonneg (sq_nonneg (1-ξ)) hu)]
    _ = ∑ _z ∈ good, (1-ξ)*u*((1-ξ)*u) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ z ∈ good, K x z * K y z := sum_le_sum fun z hz =>
      mul_le_mul (step _ z hz) (step _ z hz) hn (nn _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => mul_nonneg (nn _ _) (nn _ _)

def advance (K : Ω → Ω → ℚ) (v : Ω → ℚ) (x : Ω) := ∑ y, K x y * v y

def evolve (K : Ω → Ω → ℚ) (v : Ω → ℚ) : ℕ → Ω → ℚ :=
  Nat.rec v (fun _ w => advance K w)

private theorem evolve_step (K : Ω → Ω → ℚ) (v : Ω → ℚ) (t : ℕ) :
    evolve K v (t+1) = advance K (evolve K v t) := rfl

theorem half_remainder (M : Ω → Ω → ℚ) (u : ℚ) (norm : ∑ _i : Ω, u = 1)
    (row : ∀ i, ∑ j, M i j = 1) (col : ∀ j, ∑ i, M i j = 1)
    (half : ∀ i j, u/2 ≤ M i j) :
    ∃ D : Ω → Ω → ℚ, (∀ i j, 0 ≤ D i j ∧ M i j = (u+D i j)/2) ∧
      (∀ i, ∑ j, D i j = 1) ∧ ∀ j, ∑ i, D i j = 1 := by
  refine ⟨fun i j => 2*M i j-u,fun i j => ⟨by linarith [half i j],by ring⟩,?_,?_⟩
  · intro i; rw [sum_sub_distrib,← mul_sum,row,norm]; norm_num
  intro j; rw [sum_sub_distrib,← mul_sum,col,norm]; norm_num

private theorem preserve (D : Ω → Ω → ℚ) (v : Ω → ℚ)
    (col : ∀ j, ∑ i, D i j = 1) (t : ℕ) :
    ∑ i, evolve D v t i = ∑ i, v i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [evolve_step,advance]
    rw [sum_comm]
    simp_rw [← sum_mul,col,one_mul]
    exact ih

theorem repeated_mixing (M D : Ω → Ω → ℚ) (v : Ω → ℚ) (u : ℚ)
    (row : ∀ i, ∑ j, M i j = 1) (col : ∀ j, ∑ i, D i j = 1)
    (split : ∀ i j, M i j = (u+D i j)/2) (t : ℕ) (x : Ω) :
    evolve M v t x = (1-(1/2)^t)*(u*∑ i, v i) + (1/2)^t*evolve D v t x := by
  induction t generalizing x with
  | zero => simp [evolve]
  | succ t ih =>
    have step : ∑ j, M x j * evolve D v t j =
        (u*(∑ i, v i)+evolve D v (t+1) x)/2 := by
      simp_rw [split,div_mul_eq_mul_div,add_mul]
      rw [← sum_div,sum_add_distrib,← mul_sum,preserve D v col]
      rfl
    rw [evolve_step,advance,pow_succ]
    simp_rw [ih,mul_add,sum_add_distrib]
    rw [← sum_mul,row]
    simp_rw [mul_left_comm (M x _) ((1/2:ℚ)^t),← mul_sum,step]
    ring

/-- Sum the multiplicative transcript bound on the complement of an adaptive test. -/
theorem adaptive_transfer (key ref bad : Ω → ℚ) (δ : ℚ)
    (kn : ∑ i, key i = 1) (rn : ∑ i, ref i = 1)
    (pos : ∀ i, 0 ≤ ref i) (err : 0 ≤ δ)
    (range : ∀ i, 0 ≤ bad i ∧ bad i ≤ 1)
    (leaf : ∀ i, (1-δ)*ref i ≤ key i) :
    ∑ i, key i*bad i ≤ (∑ i, ref i*bad i) + δ := by
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (leaf i) (sub_nonneg.mpr (range i).2)
  simp only [mul_assoc,← mul_sum,mul_sub,mul_one,sum_sub_distrib,kn,rn] at h
  have lo := sum_nonneg (s := univ) fun i _ => mul_nonneg (pos i) (range i).1
  nlinarith

end RhoFloor.Track94
