module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Spectral
open RealInnerProductSpace

theorem projective (q : ℝ) (hq : 2 ≤ q) :
    (q+1)/(3*q^2) < 1/(q+Real.sqrt q) ∧
    (q+1-Real.sqrt q)/(q^2+Real.sqrt q) = 1/(q+Real.sqrt q) := by
  have hp : 0 < q := by linarith
  have sq := Real.sq_sqrt hp.le
  have hs : Real.sqrt q < q := by nlinarith
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hs (show 0 < q+1 by linarith)]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  nlinarith

theorem order_nine :
    (9+1 : ℝ)/(3*9^2) = 10/243 ∧ 1/(9 + Real.sqrt 9) = 1/12 ∧
    (2:ℝ)*(10/243) < 1/12 := by
  have h : Real.sqrt 9 = 3 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 9 by norm_num)
    nlinarith [Real.sqrt_nonneg 9]
  norm_num [h]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (A : H →ₗ[ℝ] H)

/-- On the two-side centered subspace of the duad-syntheme graph,
the incidence adjacency satisfies A³ = 4 A and the opposite-pair
Laplacian is 6 I + A². -/
def supply (y : H) := 3 * ‖y‖^2 - ⟪A y,y⟫
def demand (y : H) := 6 * ‖y‖^2 + ‖A y‖^2

theorem centered (symm : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (cube : ∀ x, A (A (A x)) = (4:ℝ) • A x) (y : H) :
    ‖y‖^2 ≤ supply A y ∧ demand A y ≤ 10 * ‖y‖^2 := by
  have eq : ‖A (A y)‖^2 = 4 * ‖A y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← symm,cube,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have sq (x : H) (r : ℝ) : 0 ≤ ‖x‖^2 - 2 * (r * ⟪x,y⟫) + r^2 * ‖y‖^2 := by
    have h := sq_nonneg ‖x - r • y‖
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
    exact h
  have bound := sq (A (A y)) 4
  rw [symm, real_inner_self_eq_norm_sq] at bound
  unfold supply demand
  constructor <;> linarith [sq (A y) 2]

theorem exact_spectrum (symm : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (cube : ∀ x, A (A (A x)) = (4:ℝ) • A x)
    (z : H) (hz : ‖z‖ = 1) (eig : A z = (2:ℝ) • z) :
    IsLeast {r | ∃ y, ‖y‖ = 1 ∧ supply A y = r} 1 ∧
    IsGreatest {r | ∃ y, ‖y‖ = 1 ∧ demand A y = r} 10 := by
  constructor
  · refine ⟨⟨z,hz,?_⟩,?_⟩
    · norm_num [supply,eig,real_inner_smul_left,real_inner_self_eq_norm_sq,hz]
    rintro _ ⟨y,hy,rfl⟩
    simpa [hy] using (centered A symm cube y).1
  refine ⟨⟨z,hz,?_⟩,?_⟩
  · norm_num [demand,eig,norm_smul,hz]
  rintro _ ⟨y,hy,rfl⟩
  simpa [hy] using (centered A symm cube y).2

theorem tutte_cut (symm : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (cube : ∀ x, A (A (A x)) = (4:ℝ) • A x)
    (α β : ℝ) (y : H) :
    (1/10:ℝ) * demand A y ≤ 45*(α-β)^2 + supply A y := by
  obtain ⟨h1,h2⟩ := centered A symm cube y
  linarith [sq_nonneg (α-β)]

end RhoFloor.Track76.Spectral
