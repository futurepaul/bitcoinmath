module

public import RhoFloor.Frontier.Track67Program

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Module Submodule

variable {n b : ℕ}

/-- A translated basis leaves at least the current deficit many columns outside P. -/
theorem rank_deficit (col : Cube n → Cube b) (basis : Fin b → Cube n)
    (ind : ∀ z, LinearIndependent B (fun i => col (z + basis i)))
    (P : Submodule B (Cube b)) (hb : 0 < b) :
    let I : ℚ := b - (finrank B P : ℚ)
    (∑ z, (I - if col z ∉ P then 1 else 0)) / Fintype.card (Cube n) ≤ (1-1/(b:ℚ))*I := by
  intro I
  let f (z : Cube n) : ℚ := if col z ∉ P then 1 else 0
  have point (z : Cube n) : I ≤ ∑ i, f (z+basis i) := by
    let p (i) := col (z+basis i) ∈ P
    let v : {i // p i} → P := fun i => ⟨_,i.property⟩
    have he : LinearIndependent B v :=
      LinearIndependent.of_comp P.subtype ((ind z).comp _ Subtype.val_injective)
    have le := he.fintype_card_le_finrank
    have hh : b - finrank B P ≤ Fintype.card {i // ¬p i} := by
      rw [Fintype.card_subtype_compl,Fintype.card_fin]; omega
    have h' : b ≤ Fintype.card {i // ¬p i} + finrank B P := by omega
    unfold I
    rw [sub_le_iff_le_add]
    simpa only [Fintype.card_subtype,Nat.cast_add,f,p,sum_boole] using
      (show (b:ℚ) ≤ ↑(Fintype.card {i // ¬p i} + finrank B P) by exact_mod_cast h')
  have h := sum_le_sum (s := univ) (fun z _ => point z)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at h
  have trans (i) : ∑ z, f (z+basis i) = ∑ z, f z := Equiv.sum_comp (Equiv.addRight (basis i)) f
  simp_rw [trans] at h
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change (∑ z, (I - f z)) / _ ≤ _
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,div_le_iff₀ (by positivity)]
  have hb' : 0 < (b:ℚ) := by exact_mod_cast hb
  field_simp
  linarith

theorem coupon_iteration (E : ℕ → ℚ) (hb : 0 < b) (start : E 0 = b)
    (step : ∀ t, E (t+1) ≤ (1-1/(b:ℚ))*E t) (t : ℕ) :
    E t ≤ (1-1/(b:ℚ))^t*b := by
  induction t with
  | zero => simp [start]
  | succ t ih =>
    have h : 1 ≤ (b:ℚ) := by exact_mod_cast hb
    apply (step t).trans
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (one_div_le_one_div_of_le
      (by norm_num) h |>.trans (by norm_num)))

theorem normalization {ε μ p Z V : ℚ} (small : 6*ε < 1) (pos : 0 < μ)
    (lo : 0 ≤ p) (hi : p ≤ 1) (z : |Z-μ*p| ≤ 6*ε*μ) (v : |V-μ| ≤ 6*ε*μ) :
    |Z/V-p| ≤ 12*ε/(1-6*ε) := by
  have h := (abs_le.mp v).1
  have he : 0 ≤ ε := by nlinarith [abs_nonneg (V-μ)]
  have den : 0 < 1-6*ε := by linarith
  have lower : (1-6*ε)*μ ≤ V := by linarith
  have hv := lt_of_lt_of_le (mul_pos den pos) lower
  have bound : |Z-p*V| ≤ 12*ε*μ := by
    rw [show Z-p*V = (Z-μ*p)-p*(V-μ) by ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg lo]
    nlinarith [mul_le_mul_of_nonneg_right hi (abs_nonneg (V-μ))]
  rw [div_sub' hv.ne',mul_comm V p,abs_div,abs_of_pos hv,div_le_div_iff₀ hv den]
  nlinarith only [mul_le_mul_of_nonneg_right bound den.le,
    mul_le_mul_of_nonneg_left lower (show 0 ≤ 12*ε by positivity)]

theorem thin_marginals {D : ℕ → ℕ} (f a : ℕ)
    (drop : ∀ i < f, D i ≤ D (i+1)+a) : D 0 ≤ D f+f*a := by
  induction f with
  | zero => simp
  | succ f ih =>
    have := ih (fun i h => drop i (by omega))
    rw [Nat.succ_mul]
    have := drop f (by omega)
    omega

theorem grade_budget {G e n L D a m f k p δ N : ℚ}
    (parts : n = f+m) (center : G ≤ e+f*L/2+(m*L-D)/2+3*a*m+m)
    (rank : n*L-k-1-f*a ≤ D) (budget : k ≤ p*N)
    (scale : a*n ≤ δ*N) (fa : 0 ≤ f*a) (slack : e+m+1/2 < 2*δ*N) :
    G ≤ e+(n*L-D)/2+3*a*m+m ∧ G < (p/2+5*δ)*N := by
  subst n
  constructor <;> linarith

theorem uniform_rate {p δ N k r T : ℚ} (hp : p = 2/3-12*δ) (hk : p*N-1 ≤ k)
    (hr : r ≤ N/3) (bound : 2*N+k-r-2 ≤ T) :
    p/2+5*δ = 1/3-δ ∧ (7/3-12*δ)*N-3 ≤ T := by
  subst p
  constructor <;> linarith

end RhoFloor.Track94
