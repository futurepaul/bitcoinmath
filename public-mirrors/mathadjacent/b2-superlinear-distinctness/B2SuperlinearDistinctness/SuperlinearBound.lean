import B2SuperlinearDistinctness.B2ToNet
import B2SuperlinearDistinctness.UpperBound
import OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard

/-!
# Unconditional Superlinear Full-`B_2` Circuit Lower Bounds (`B2SuperlinearDistinctness.SuperlinearBound`)

Combines:
1. OpenAI's Apache-2.0 Lean-verified `OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full`
   instantiated over `F = ZMod 2`, and
2. Our linear-size full-`B_2` circuit to trivalent tensor-network compiler
   (`realizes_of_b2Circuit_batchAnd`)

to establish unconditional superlinear lower bounds `Ω(n (log n)^σ)` against unrestricted
full-16-gate `B_2` Boolean circuits for:
- Single-output `elementDistinctness w` (`N = 2 * w * 2^w`),
- All-input-lengths explicit computable `paddedDistinctness n` (`∀ n ≥ N₀`),
- Beating every linear constant `c * n`,
- Single-output batch conjunction `batchElementDistinctnessAnd w t`, and
- Multi-output batch `batchElementDistinctness w t`.
-/

namespace B2SuperlinearDistinctness

open Filter OAI.LinearAlgebra.MatrixExponent

/-! ## Asymptotic Helper Lemmas -/

private theorem eventually_rpow_ge {α : ℝ} (hα : 0 < α) (B : ℝ) :
    ∃ W₀ : ℕ, ∀ w ≥ W₀, B ≤ (w : ℝ) ^ α := by
  have htend : Tendsto (fun w : ℕ => (w : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨W₀, hW₀⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop B)
  exact ⟨W₀, hW₀⟩

private theorem rpow_mono_exp_of_one_le {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

/-! ## Batch Superlinear Full-`B_2` Lower Bounds (Theorems 4 & 5) -/

/-- **Theorem 4 (Single-output batch conjunction superlinear full-`B_2` lower bound).**
There exist `σ > 0` and `W₀` such that for all `w ≥ W₀` and all batch sizes
`1 ≤ t ≤ 2 ^ (w ^ (1 + σ))`, every single-output full-`B_2` circuit computing the conjunction of
`t` independent instances of `elementDistinctness w` has size at least `t * listBits w * w ^ σ`. -/
theorem batchElementDistinctnessAnd_b2_size_superlinear :
    ∃ σ : ℝ, 0 < σ ∧ ∃ W₀ : ℕ, ∀ w ≥ W₀, ∀ t : ℕ,
      1 ≤ t → (t : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + σ)) →
      ∀ C : B2Circuit (t * listBits w) 1,
        (∀ x, C.eval x 0 = batchElementDistinctnessAnd w t x) →
        (t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ σ ≤ (C.size : ℝ) := by
  obtain ⟨η, hη, hmany⟩ := BatchDescent.manyList_full (ZMod 2)
  obtain ⟨W₁, hW₁⟩ := Filter.eventually_atTop.mp hmany
  let σ : ℝ := η / 2
  have hσ : 0 < σ := half_pos hη
  obtain ⟨W₂, hW₂⟩ := eventually_rpow_ge hη 12
  obtain ⟨W₃, hW₃⟩ := eventually_rpow_ge hσ 8
  refine ⟨σ, hσ, max 1 (max W₁ (max W₂ W₃)), ?_⟩
  intro w hw t ht1 ht_hi C hC
  have hw1 : 1 ≤ w := le_trans (le_max_left _ _) hw
  have hwW1 : W₁ ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
  have hwW2 : W₂ ≤ w :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hw
  have hwW3 : W₃ ≤ w :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hw
  have hreal := realizes_of_b2Circuit_batchAnd (ZMod 2) w t C hC
  have hw_r1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have ht_hi' : (t : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + η)) := by
    refine le_trans ht_hi ?_
    exact rpow_mono_exp_of_one_le (by norm_num) (rpow_mono_exp_of_one_le hw_r1 (by dsimp only [σ]; linarith))
  have hlt := hW₁ w hwW1 t (4 * C.size + 3 * t * listBits w + 6) ht1 ht_hi' hreal
  have hlb_ge4 : 4 ≤ listBits w := by
    have : listBits 1 ≤ listBits w := by
      unfold listBits
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw1) (Nat.pow_le_pow_right (by decide) hw1)
    simpa [listBits] using this
  have htlb_ge4 : 4 ≤ t * listBits w := by nlinarith
  have htlb_pos : (0 : ℝ) < (t : ℝ) * (listBits w : ℝ) := by
    have : (4 : ℝ) ≤ (t : ℝ) * (listBits w : ℝ) := by exact_mod_cast htlb_ge4
    linarith
  have hcast : ((4 * C.size + 3 * t * listBits w + 6 : ℕ) : ℝ) ≤
      4 * (C.size : ℝ) + 5 * ((t : ℝ) * (listBits w : ℝ)) := by
    have h6 : (6 : ℝ) ≤ 2 * ((t : ℝ) * (listBits w : ℝ)) := by
      have : (4 : ℝ) ≤ (t : ℝ) * (listBits w : ℝ) := by exact_mod_cast htlb_ge4
      linarith
    push_cast
    linarith
  have hstep1 : (t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ η <
      4 * (C.size : ℝ) + 5 * ((t : ℝ) * (listBits w : ℝ)) :=
    lt_of_lt_of_le hlt hcast
  have hwη12 : (12 : ℝ) ≤ (w : ℝ) ^ η := hW₂ w hwW2
  have h5_le : 5 * ((t : ℝ) * (listBits w : ℝ)) ≤
      (1 / 2 : ℝ) * ((t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ η) := by
    nlinarith
  have h4C : (1 / 2 : ℝ) * ((t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ η) ≤ 4 * (C.size : ℝ) := by
    linarith
  have hw_split : (w : ℝ) ^ η = (w : ℝ) ^ σ * (w : ℝ) ^ σ := by
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < (w : ℝ))]
    congr 1
    ring
  have hwσ8 : (8 : ℝ) ≤ (w : ℝ) ^ σ := hW₃ w hwW3
  have hwσ_nonneg : 0 ≤ (w : ℝ) ^ σ := by positivity
  have hfinal : (t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ σ ≤
      (1 / 8 : ℝ) * ((t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ η) := by
    rw [hw_split]
    nlinarith [mul_nonneg (le_of_lt htlb_pos) hwσ_nonneg]
  linarith

/-- **Theorem 5 (Multi-output batch superlinear full-`B_2` lower bound).**
There exist `σ > 0` and `W₀` such that for all `w ≥ W₀` and all batch sizes
`1 ≤ t ≤ 2 ^ (w ^ (1 + σ))`, every `t`-output full-`B_2` circuit computing `t` independent
instances of `elementDistinctness w` simultaneously has size at least `t * listBits w * w ^ σ`. -/
theorem batchElementDistinctness_b2_size_superlinear :
    ∃ σ : ℝ, 0 < σ ∧ ∃ W₀ : ℕ, ∀ w ≥ W₀, ∀ t : ℕ,
      1 ≤ t → (t : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + σ)) →
      ∀ C : B2Circuit (t * listBits w) t,
        (∀ x j, C.eval x j = batchElementDistinctness w t x j) →
        (t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ σ ≤ (C.size : ℝ) := by
  obtain ⟨η, hη, hmany⟩ := BatchDescent.manyList_full (ZMod 2)
  obtain ⟨W₁, hW₁⟩ := Filter.eventually_atTop.mp hmany
  let σ : ℝ := η / 2
  have hσ : 0 < σ := half_pos hη
  obtain ⟨W₂, hW₂⟩ := eventually_rpow_ge hη 14
  obtain ⟨W₃, hW₃⟩ := eventually_rpow_ge hσ 8
  refine ⟨σ, hσ, max 1 (max W₁ (max W₂ W₃)), ?_⟩
  intro w hw t ht1 ht_hi C hC
  have hw1 : 1 ≤ w := le_trans (le_max_left _ _) hw
  have hwW1 : W₁ ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
  have hwW2 : W₂ ≤ w :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hw
  have hwW3 : W₃ ≤ w :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hw
  let C' := C.conjOutputs
  have hC' : ∀ x, C'.eval x 0 = batchElementDistinctnessAnd w t x := by
    intro x
    rw [B2Circuit.eval_conjOutputs]
    unfold batchElementDistinctnessAnd
    simp [hC]
  have hreal := realizes_of_b2Circuit_batchAnd (ZMod 2) w t C' hC'
  have hw_r1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have ht_hi' : (t : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + η)) := by
    refine le_trans ht_hi ?_
    exact rpow_mono_exp_of_one_le (by norm_num) (rpow_mono_exp_of_one_le hw_r1 (by dsimp only [σ]; linarith))
  have hlt := hW₁ w hwW1 t (4 * C'.size + 3 * t * listBits w + 6) ht1 ht_hi' hreal
  rw [B2Circuit.conjOutputs_size] at hlt
  have hlb_ge4 : 4 ≤ listBits w := by
    have : listBits 1 ≤ listBits w := by
      unfold listBits
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw1) (Nat.pow_le_pow_right (by decide) hw1)
    simpa [listBits] using this
  have htlb_ge4 : 4 ≤ t * listBits w := by nlinarith
  have h4t_le : (4 * t : ℝ) ≤ (t : ℝ) * (listBits w : ℝ) := by
    have : 4 * t ≤ t * listBits w := by nlinarith
    exact_mod_cast this
  have htlb_pos : (0 : ℝ) < (t : ℝ) * (listBits w : ℝ) := by
    have : (4 : ℝ) ≤ (t : ℝ) * (listBits w : ℝ) := by exact_mod_cast htlb_ge4
    linarith
  have hcast : ((4 * (C.size + t) + 3 * t * listBits w + 6 : ℕ) : ℝ) ≤
      4 * (C.size : ℝ) + 6 * ((t : ℝ) * (listBits w : ℝ)) := by
    have h6 : (6 : ℝ) ≤ 2 * ((t : ℝ) * (listBits w : ℝ)) := by
      have : (4 : ℝ) ≤ (t : ℝ) * (listBits w : ℝ) := by exact_mod_cast htlb_ge4
      linarith
    push_cast
    linarith
  have hstep1 : (t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ η <
      4 * (C.size : ℝ) + 6 * ((t : ℝ) * (listBits w : ℝ)) :=
    lt_of_lt_of_le hlt hcast
  have hwη14 : (14 : ℝ) ≤ (w : ℝ) ^ η := hW₂ w hwW2
  have h6_le : 6 * ((t : ℝ) * (listBits w : ℝ)) ≤
      (1 / 2 : ℝ) * ((t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ η) := by
    nlinarith
  have h4C : (1 / 2 : ℝ) * ((t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ η) ≤ 4 * (C.size : ℝ) := by
    linarith
  have hw_split : (w : ℝ) ^ η = (w : ℝ) ^ σ * (w : ℝ) ^ σ := by
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < (w : ℝ))]
    congr 1
    ring
  have hwσ8 : (8 : ℝ) ≤ (w : ℝ) ^ σ := hW₃ w hwW3
  have hwσ_nonneg : 0 ≤ (w : ℝ) ^ σ := by positivity
  have hfinal : (t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ σ ≤
      (1 / 8 : ℝ) * ((t : ℝ) * (listBits w : ℝ) * (w : ℝ) ^ η) := by
    rw [hw_split]
    nlinarith [mul_nonneg (le_of_lt htlb_pos) hwσ_nonneg]
  linarith

/-! ## Single-Output Element Distinctness Superlinear Bound (Theorem 1) -/

/-- **Theorem 1 (Superlinear full-`B_2` lower bound for Element Distinctness).**
There exist `σ > 0` and `W₀` such that for every `w ≥ W₀`, every unrestricted full-16-gate `B_2`
Boolean circuit computing `elementDistinctness w` on `N = listBits w = 2 * w * 2^w` bits has
size at least `N * w ^ σ`. -/
theorem elementDistinctness_b2_size_superlinear :
    ∃ σ : ℝ, 0 < σ ∧ ∃ W₀ : ℕ, ∀ w ≥ W₀,
      ∀ C : B2Circuit (listBits w) 1,
        (∀ x, C.eval x 0 = elementDistinctness w x) →
        (listBits w : ℝ) * (w : ℝ) ^ σ ≤ (C.size : ℝ) := by
  obtain ⟨σ, hσ, W₀, hbound⟩ := batchElementDistinctnessAnd_b2_size_superlinear
  refine ⟨σ, hσ, max 1 W₀, ?_⟩
  intro w hw C hC
  have hw1 : 1 ≤ w := le_trans (le_max_left _ _) hw
  have hw0 : W₀ ≤ w := le_trans (le_max_right _ _) hw
  have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + σ)) := by
    exact Real.one_le_rpow (by norm_num) (by positivity)
  let e : Fin (1 * listBits w) ≃ Fin (listBits w) := finCongr (Nat.one_mul (listBits w))
  let C1 : B2Circuit (1 * listBits w) 1 :=
    { size := C.size
      program := C.program.mapInput (fun i => .input (e.symm i))
      outputs := fun j => (C.outputs j).mapInput (fun i => .input (e.symm i)) }
  have hC1 : ∀ x, C1.eval x 0 = batchElementDistinctnessAnd w 1 x := by
    intro x
    change (C.program.mapInput _).trace x ((C.outputs 0).mapInput _) = _
    rw [B2Program.trace_mapInput]
    have h1 := hC (fun i => x (e.symm i))
    unfold B2Circuit.eval at h1
    change C.program.trace (fun i => x (e.symm i)) (C.outputs 0) = _
    rw [h1]
    unfold batchElementDistinctnessAnd batchElementDistinctness batchSlice
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Fin.forall_fin_one]
    have hvec : (fun i : Fin (listBits w) => x (e.symm i)) =
        (fun i : Fin (listBits w) => x ⟨0 * listBits w + i.val, by
          have := i.isLt; omega⟩) := by
      funext i
      congr 1
      ext
      simp [e]
    rw [hvec]
    rfl
  have hres := hbound w hw0 1 le_rfl (by simpa using h1_le_pow) C1 hC1
  simpa [C1] using hres

/-! ## All-Input-Lengths Padded Element Distinctness Bounds (Theorems 2 & 3) -/

private theorem n_lt_listBits_succ_maxW (n : ℕ) : n < listBits (maxDistinctnessW n + 1) := by
  by_contra h
  have hle : listBits (maxDistinctnessW n + 1) ≤ n := Nat.le_of_not_lt h
  have hge := maxDistinctnessW_ge hle
  omega

private theorem listBits_succ_le_four_mul {w : ℕ} (hw : 1 ≤ w) :
    listBits (w + 1) ≤ 4 * listBits w := by
  unfold listBits
  rw [pow_succ]
  have hp : 0 ≤ 2 ^ w := Nat.zero_le _
  nlinarith

private theorem listBits_succ_le_two_pow {w : ℕ} (hw : 1 ≤ w) :
    listBits (w + 1) ≤ 2 ^ (2 * w + 2) := by
  unfold listBits
  have h1 : w + 1 ≤ 2 ^ w := by
    induction w with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; decide
      · have := ih (Nat.one_le_iff_ne_zero.mpr hk)
        rw [pow_succ]
        omega
  calc
    2 * (w + 1) * 2 ^ (w + 1) ≤ 2 * 2 ^ w * 2 ^ (w + 1) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1)
    _ = 2 ^ (2 * w + 2) := by
      rw [show 2 * 2 ^ w = 2 ^ (w + 1) by rw [pow_succ, mul_comm]]
      rw [← pow_add]
      congr 1
      omega

private theorem real_log_lt_four_mul_w {n : ℕ} (hn : 16 ≤ n) :
    Real.log (n : ℝ) < 4 * (maxDistinctnessW n : ℝ) := by
  let w := maxDistinctnessW n
  have hw2 : 2 ≤ w := maxDistinctnessW_ge (by simpa [listBits] using hn)
  have hw1 : 1 ≤ w := by omega
  have hlt : n < 2 ^ (2 * w + 2) :=
    lt_of_lt_of_le (n_lt_listBits_succ_maxW n) (listBits_succ_le_two_pow hw1)
  have hlt_r : (n : ℝ) < (2 : ℝ) ^ (2 * w + 2) := by exact_mod_cast hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ (2 * w + 2)) :=
    Real.log_lt_log hn_pos hlt_r
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc
      Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) this
      _ = 1 := Real.log_exp 1
  have h2w2 : ((2 * w + 2 : ℕ) : ℝ) * Real.log 2 < 4 * (w : ℝ) := by
    have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
    have hpos : (0 : ℝ) < ((2 * w + 2 : ℕ) : ℝ) := by positivity
    have h1 : ((2 * w + 2 : ℕ) : ℝ) * Real.log 2 < ((2 * w + 2 : ℕ) : ℝ) * 1 :=
      mul_lt_mul_of_pos_left hlog2 hpos
    push_cast at h1 ⊢
    linarith
  exact lt_trans hlog h2w2

/-- **Theorem 2 (All-input-lengths superlinear full-`B_2` lower bound).**
There exist `σ > 0` and `N₀` such that for **every** input length `n ≥ N₀`, every unrestricted
full-16-gate `B_2` Boolean circuit computing the explicit computable single-output function
`paddedDistinctness n` has size at least `n * (Real.log n) ^ σ`. -/
theorem paddedDistinctness_b2_size_superlinear_all_n :
    ∃ σ : ℝ, 0 < σ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ C : B2Circuit n 1,
        (∀ x, C.eval x 0 = paddedDistinctness n x) →
        (n : ℝ) * (Real.log (n : ℝ)) ^ σ ≤ (C.size : ℝ) := by
  obtain ⟨σ₁, hσ₁, W₀, hbound⟩ := elementDistinctness_b2_size_superlinear
  let σ : ℝ := σ₁ / 2
  have hσ : 0 < σ := half_pos hσ₁
  -- Choose W₁ large enough that w ≥ max 2 W₀ and (1/4) * (1/4)^σ₁ * (Real.log n)^σ ≥ 1.
  -- In terms of n: we need maxDistinctnessW n ≥ max 2 W₀ and (Real.log n)^σ ≥ 4 * 4^σ₁.
  let c : ℝ := 4 * (4 : ℝ) ^ σ₁
  have htend : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ σ) atTop atTop :=
    (tendsto_rpow_atTop hσ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop c)
  let N₀ : ℕ := max 16 (max N₁ (listBits (max 2 W₀)))
  refine ⟨σ, hσ, N₀, ?_⟩
  intro n hn C hC
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnLB : listBits (max 2 W₀) ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  let w := maxDistinctnessW n
  have hw_ge : max 2 W₀ ≤ w := maxDistinctnessW_ge hnLB
  have hwW0 : W₀ ≤ w := le_trans (le_max_right 2 W₀) hw_ge
  have hw1 : 1 ≤ w := le_trans (by decide : 1 ≤ 2) (le_trans (le_max_left 2 W₀) hw_ge)
  have hle : listBits w ≤ n := listBits_maxDistinctnessW_le n
  let C' := C.restrictPrefix hle
  have hC' : ∀ x, C'.eval x 0 = elementDistinctness w x := by
    intro x
    rw [B2Circuit.eval_restrictPrefix, hC]
    unfold paddedDistinctness
    congr 1
    funext i
    simp [w, i.isLt]
  have hsz_w : (listBits w : ℝ) * (w : ℝ) ^ σ₁ ≤ (C.size : ℝ) := by
    simpa [C', B2Circuit.restrictPrefix] using hbound w hwW0 C' hC'
  -- Lower-bound listBits w ≥ n / 4
  have hlb_ge : (n : ℝ) / 4 ≤ (listBits w : ℝ) := by
    have hn_lt : n < 4 * listBits w :=
      lt_of_lt_of_le (n_lt_listBits_succ_maxW n) (listBits_succ_le_four_mul hw1)
    have hn_lt_r : (n : ℝ) < 4 * (listBits w : ℝ) := by exact_mod_cast hn_lt
    linarith
  -- Lower-bound w ≥ Real.log n / 4
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    linarith
  have hw_ge_log : Real.log (n : ℝ) / 4 ≤ (w : ℝ) := by
    have := real_log_lt_four_mul_w hn16
    linarith
  have hrpow_w : (Real.log (n : ℝ)) ^ σ₁ / (4 : ℝ) ^ σ₁ ≤ (w : ℝ) ^ σ₁ := by
    rw [← Real.div_rpow (le_of_lt hlog_pos) (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hw_ge_log (le_of_lt hσ₁)
  have hprod : ((n : ℝ) / 4) * ((Real.log (n : ℝ)) ^ σ₁ / (4 : ℝ) ^ σ₁) ≤
      (listBits w : ℝ) * (w : ℝ) ^ σ₁ := by
    exact mul_le_mul hlb_ge hrpow_w (by positivity) (by positivity)
  have hsplit : (Real.log (n : ℝ)) ^ σ₁ = (Real.log (n : ℝ)) ^ σ * (Real.log (n : ℝ)) ^ σ := by
    rw [← Real.rpow_add hlog_pos]
    congr 1
    ring
  have hlog_big : 4 * (4 : ℝ) ^ σ₁ ≤ (Real.log (n : ℝ)) ^ σ := hN₁ n hnN1
  have h4pos : (0 : ℝ) < 4 * (4 : ℝ) ^ σ₁ := by positivity
  have hdiv_ge : (Real.log (n : ℝ)) ^ σ ≤
      (Real.log (n : ℝ)) ^ σ₁ / (4 * (4 : ℝ) ^ σ₁) := by
    rw [le_div_iff₀ h4pos, hsplit]
    have hnonneg : 0 ≤ (Real.log (n : ℝ)) ^ σ := by positivity
    nlinarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hfinal : (n : ℝ) * (Real.log (n : ℝ)) ^ σ ≤
      ((n : ℝ) / 4) * ((Real.log (n : ℝ)) ^ σ₁ / (4 : ℝ) ^ σ₁) := by
    calc
      (n : ℝ) * (Real.log (n : ℝ)) ^ σ
          ≤ (n : ℝ) * ((Real.log (n : ℝ)) ^ σ₁ / (4 * (4 : ℝ) ^ σ₁)) :=
            mul_le_mul_of_nonneg_left hdiv_ge hn_nonneg
      _ = ((n : ℝ) / 4) * ((Real.log (n : ℝ)) ^ σ₁ / (4 : ℝ) ^ σ₁) := by ring
  exact le_trans hfinal (le_trans hprod hsz_w)

/-- **Theorem 3 (Beating every linear constant `c * n`).**
For every constant `c : ℝ`, there exists `N₀` such that for every `n ≥ N₀`, every unrestricted
full-16-gate `B_2` Boolean circuit computing `paddedDistinctness n` has size strictly greater
than `c * n`. -/
theorem paddedDistinctness_b2_size_beats_every_linear_constant :
    ∀ c : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ C : B2Circuit n 1,
        (∀ x, C.eval x 0 = paddedDistinctness n x) →
        c * (n : ℝ) < (C.size : ℝ) := by
  intro c
  obtain ⟨σ, hσ, N₁, hbound⟩ := paddedDistinctness_b2_size_superlinear_all_n
  have htend : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ σ) atTop atTop :=
    (tendsto_rpow_atTop hσ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop c)
  refine ⟨max 1 (max N₁ N₂), ?_⟩
  intro n hn C hC
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn1' : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2' : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hlt : c * (n : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ σ := by
    rw [mul_comm (n : ℝ)]
    exact mul_lt_mul_of_pos_right (hN₂ n hn2') hn_pos
  exact lt_of_lt_of_le hlt (hbound n hn1' C hC)

end B2SuperlinearDistinctness
