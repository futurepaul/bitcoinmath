module

public import RhoFloor.Frontier.Track67Program

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Module Submodule

variable {P V : Type} [Fintype P] [Fintype V] {L : ℕ}

theorem weighted_error (p f : P → ℚ) (hp : ∀ i, 0 ≤ p i)
    (h : ∑ i, p i = 1) {ε : ℚ} (hf : ∀ i, |f i| ≤ ε) :
    |∑ i, p i * f i| ≤ ε := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, p i * ε := sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (hf i) (hp i)
    _ = ε := by rw [← sum_mul,h,one_mul]

variable [AddCommGroup V] [Module B V]

/-- The signed change of law may depend arbitrarily on the past. -/
def shiftError (W : Submodule B (Cube L)) (A : V →ₗ[B] Cube L)
    (c : P → Cube L) (p : P → ℚ) (δ : P → V → ℚ) (test : Cube L → ℚ) :=
  ∑ x, p x * (∑ w : W, (Fintype.card W : ℚ)⁻¹ *
    ∑ v, δ x v * test (c x + A v + w.val))

theorem invisible (W : Submodule B (Cube L)) (A : V →ₗ[B] Cube L)
    (c : P → Cube L) (p : P → ℚ) (δ : P → V → ℚ) (test : Cube L → ℚ)
    (mass : ∀ x, ∑ v, δ x v = 0) (sub : A.range ≤ W) :
    shiftError W A c p δ test = 0 := by
  apply sum_eq_zero
  intro x _
  rw [← mul_sum,sum_comm]
  have translate (v : V) :
      ∑ w : W, test (c x + A v + w.val) = ∑ w : W, test (c x + w.val) := by
    let a : W := ⟨A v,sub ⟨v,rfl⟩⟩
    simpa only [Equiv.coe_addLeft,Submodule.coe_add,a,add_assoc] using
      Equiv.sum_comp (Equiv.addLeft a) (fun w : W => test (c x + w.val))
  simp_rw [← mul_sum, translate]
  rw [← sum_mul,mass,zero_mul,mul_zero,mul_zero]

theorem adaptive_step (W : Submodule B (Cube L)) (A : V →ₗ[B] Cube L)
    (c : P → Cube L) (p : P → ℚ) (δ : P → V → ℚ) (test : Cube L → ℚ)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) (mass : ∀ x, ∑ v, δ x v = 0)
    {ε : ℚ} (he : 0 ≤ ε)
    (chart : ∀ x, ∀ w : W, |∑ v, δ x v * test (c x + A v + w.val)| ≤ ε) :
    |shiftError W A c p δ test| + finrank B W * ε ≤ finrank B (W ⊔ A.range : Submodule B (Cube L)) * ε := by
  by_cases h : A.range ≤ W
  · rw [invisible W A c p δ test mass h,sup_eq_left.mpr h,abs_zero,zero_add]
  have dimlt : finrank B W < finrank B (W ⊔ A.range : Submodule B (Cube L)) := by
    by_contra! hh
    exact h (sup_eq_left.mp (eq_of_le_of_finrank_le le_sup_left hh).symm)
  have dd : (finrank B W : ℚ) + 1 ≤ finrank B (W ⊔ A.range : Submodule B (Cube L)) := by exact_mod_cast dimlt
  have b : |shiftError W A c p δ test| ≤ ε := by
    apply weighted_error p _ hp total
    intro x
    apply weighted_error _ _ (fun _ => by positivity) _ (chart x)
    simp [Fintype.card_ne_zero]
  linarith [mul_le_mul_of_nonneg_right dd he]

/-- W i contains precisely the contributions after cut i. -/
theorem suffix_hybrid (m : ℕ) (W : ℕ → Submodule B (Cube L))
    (A : ℕ → V →ₗ[B] Cube L) (c : ℕ → P → Cube L) (p : ℕ → P → ℚ)
    (δ : ℕ → P → V → ℚ) (test : Cube L → ℚ) (H : ℕ → ℚ)
    (suffix : ∀ i < m, W i = W (i+1) ⊔ (A i).range)
    (hybrid : ∀ i < m, H (i+1) - H i = shiftError (W (i+1)) (A i) (c i) (p i) (δ i) test)
    (hp : ∀ i x, 0 ≤ p i x) (total : ∀ i, ∑ x, p i x = 1)
    (mass : ∀ i x, ∑ v, δ i x v = 0) {ε : ℚ} (he : 0 ≤ ε)
    (chart : ∀ i < m, ∀ x, ∀ w : W (i+1), |∑ v, δ i x v * test (c i x + A i v + w.val)| ≤ ε) :
    |H m - H 0| ≤ L * ε := by
  have bound (t : ℕ) (ht : t ≤ m) :
      |H t - H 0| + finrank B (W t) * ε ≤ finrank B (W 0) * ε := by
    induction t with
    | zero => simp
    | succ t ih =>
      have step := adaptive_step _ _ _ _ _ _ (hp t) (total t) (mass t) he (chart t ht)
      rw [← suffix t ht,← hybrid t ht] at step
      linarith [ih (by omega),abs_sub_le (H (t+1)) (H t) (H 0)]
  have dim : finrank B (W 0) ≤ L := by simpa [Cube,Word] using finrank_le (W 0)
  have cast : (finrank B (W 0) : ℚ) ≤ L := by exact_mod_cast dim
  linarith [bound m le_rfl,mul_le_mul_of_nonneg_right cast he,
    show 0 ≤ (finrank B (W m) : ℚ)*ε by positivity]

end RhoFloor.Track94
