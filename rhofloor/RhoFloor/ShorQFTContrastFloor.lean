module

public import RhoFloor.GradientWindingFloor
public import RhoFloor.ShadowDimensionFloor
public import RhoFloor.GenericFloor
public import RhoFloor.QuantumQueryFloor

/-!
# Bitcoin's Quantum Radio Tuner vs. Classical Wall (`ShorQFTContrastFloor`)

This module formalizes **Wave 19 Fork 3B** — an apples-to-apples formal contrast on Bitcoin's
exact prime-order subgroup `RhoFloor.Secp256k1.Subgroup` between:
* **Shor's exact Quantum Fourier Transform (`QFT_n`)** and negative-amplitude wave-cancellation
  interference,
* **Realistic static / phase-noise decoherence knobs** (both depolarizing gate-by-gate decay and
  bounded coherent phase jitter vs. adversarial `π`-flip collapse),
* **Classical AI / gradient-descent (`GradientWindingFloor`), classical generic (`GenericFloor`),
  and unstructured quantum search (`QuantumQueryFloor`) floors**, and
* **Why classical compressed wave-simulation hits a negative-amplitude sign-problem wall**, bridged
  directly into `ShadowDimensionFloor`'s exponential classical LP shadow wall vs. linear quantum
  interference PSD shadow separation.

The development is organized into four pillars:

1. **Pillar 1 — Exact Shor Quantum Fourier Transform (`QFT_n`) & 2D ECDLP Interference:**
   * Defines `qftMatrix n` directly from `GradientWindingFloor.charStation` and proves exact
     unitarity (`qftMatrix_unitary`: `U * Uᴴ = 1` and `Uᴴ * U = 1`), 1D `L²`-norm preservation
     (`qft_preserves_l2_norm`), and 2D tensor `QFT_n ⊗ QFT_n` norm preservation
     (`qft2D_preserves_l2_norm`).
   * Models Shor's exact post-measurement hidden-subgroup coset superposition `shorCosetState` on
     `L_{k, c} = {(a, b) | a + b * k = c}`, proves `qft2DApply n (shorCosetState n k c) = shorAmp`,
     and derives exact destructive wave cancellation on all `n² - n` wrong frequencies alongside
     exact `1 / n` constructive concentration on every secret-line frequency `v = k * u`
     (`shor_ecdlp_amplitude`, `shor_ecdlp_prob`, `shor_ecdlp_exact_interference`).
   * Proves exact single-shot private-key recovery probability `(n - 1) / n = 1 - 1 / n` for prime
     `n` (`shor_single_shot_recovery_prob`, strictly `> 1 - 2^{-255}` on `Secp256k1.n`) and an
     explicit cubic quantum circuit gate-count upper bound (`shor_gate_count_cubic`:
     `shorGateBudget b ≤ C_shor * b ^ 3`, with `shorGateBudget 256 < 2 ^ 30`). Note:
     `shorGateBudgetWith` (`536M` gates at `b = 256`) is a parametric textbook `ℕ` arithmetic
     budget formula using dyadic `QFT_{2^b}` (`b(b+1)/2`) rather than a synthesized prime-modulus
     `QFT_n` circuit.

2. **Pillar 2 — Static & Phase-Noise Decoherence Knobs:**
   * **Depolarizing / visibility knob `η ∈ [0, 1]` (`shor_depolarizing_recovery_prob`,
     `shor_gate_noise_exponential_decay`):** proves exact mixed recovery probability
     `η * (n - 1) / n + (1 - η) * (n - 1) / n²`, exponential fidelity collapse
     `(1 - ε)^G ≤ exp(-ε * G)` across `G` noisy gates, and exponential failure `< 2^{-m} + 1 / n`
     whenever `m ≤ ε * G` — showing quantitatively why fault-tolerant error correction
     (`ε ≪ 1 / G ≈ 1 / b³`) is physically mandatory.
   * **Coherent phase-jitter knob `δ` (`shor_noisy_phase_interference`,
     `shor_phase_jitter_signal_floor`, `shor_phase_pi_kills_signal`):** proves that arbitrary
     bounded phase errors `|θ_b| ≤ δ ≤ π / 2` still preserve constructive peak probability
     `≥ (cos δ)² / n` (and total recovery `≥ (cos δ)² * (n - 1) / n`, e.g. `≥ (1/2) * (n - 1) / n`
     at `δ = π / 4`), whereas at `δ = π`, half-`+1`/half-`-1` phase flips (for even `n`) or
     wrapped `[-π, π]` phases (for EVERY `n ≥ 2`, including odd prime `Secp256k1.n`) annihilate
     the secret peak to exact `0` (`0%` recovery!), and binary `{0, π}` flips on odd `n` crush
     recovery to `(n - 1) / n³ < 2^{-510}` on `Secp256k1.n`.

3. **Pillar 3 — Bitcoin `Secp256k1.Subgroup` Apples-to-Apples Classical vs. Quantum Contrast:**
   * Wires Shor's coset superposition directly onto Bitcoin's curve points `a • G + b • Q = R`
     (`secp256k1_shor_coset_iff`, `secp256k1_qft2D_on_curve_coset`).
   * Certifies the four-way contrast `secp256k1_shor_vs_classical_ai_contrast` on
     `Secp256k1.Subgroup`: Shor (`> 1 - 2^{-255}` single-shot in `< 2^{30}` gates) vs. classical
     AI / `CSQ` (`2 - √2 > 0.585` mountain pass and `> 2^{191}` FP32 / `> 2^{127}` `2^{-64}`
     queries) vs. classical generic (`> 2^{127}` group ops) vs. unstructured quantum search
     (`> 2^{122}` queries at error `1/3`, `≥ 2^{127}` exact).

4. **Pillar 4 — Classical Compressed Wave-Simulation Sign-Problem Wall & Honest `P vs BQP` Scope:**
   * Proves `positive_mixture_cannot_cancel`: nonnegative probability mixtures never cancel to `0`
     (and always have `1`-to-`1` L1-to-magnitude ratio), whereas Shor's QFT destructive cancellation
     strictly requires negative real amplitudes (`∃ b, (χ_{v - ku}(b)).re < 0`) with `n`-to-`0`
     cancellation.
   * Proves `shor_qft_l1_norm_blowup`: every classical stochastic matrix has row `L¹`-norm `= 1`,
     whereas `qftMatrix n` has row `L¹`-norm `= √n` (`> 2^{127}` on `Secp256k1.n`, squared
     negativity `n > 2^{255}`, and `2D` row `L¹`-norm `n > 2^{255}`).
   * Proves the exact finite-sample Pashayan–Wallman–Bartlett quasiprobability Monte-Carlo variance
     identity and sample-complexity wall (`quasiprob_monte_carlo_variance_floor`): estimating a
     signed expectation of `L¹`-norm `L` via `N` i.i.d. importance samples has exact
     `MSE = (L² - μ²) / N`, forcing `(L² - μ²) / ε² ≤ N` (`> 2^{254}` samples for even one
     `Secp256k1` `QFT_n` layer at `ε ≤ 1`!).
   * Compounds directly with `ShadowDimensionFloor` (`secp256k1_classical_vs_quantum_shadow_bridge`)
     and certifies the honest complexity boundary (`shor_sign_problem_honest_scope_witness`): the
     anomalous target `(ZMod Secp256k1.p, +)` has the exact same `QFT` `L¹`-negativity `> 2^{127}`
     yet collapses to a single classical field division — showing cleanly that `L¹`-negativity and
     LP shadow walls rule out classical positive/quasiprobability wave-simulators and LP extended
     formulations, while unconditional `P ≠ BQP` against arbitrary non-quasiprobability classical
     algorithms remains open.
-/

@[expose] public section

set_option exponentiation.threshold 512

namespace RhoFloor.ShorQFTContrastFloor

open Finset
open scoped BigOperators Matrix ENNReal
open OracleComp OracleSpec GroupModel DiffieHellman
open RhoFloor.Secp256k1
open RhoFloor.GradientWindingFloor
open RhoFloor.ShadowDimensionFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.CommunicationFloor
open RhoFloor.GenericFloor
open RhoFloor.QuantumQueryFloor

private theorem card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hx => by
      by_cases hp : p x
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, hp⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-! ## Pillar 1 — Exact Shor Quantum Fourier Transform (`QFT_n`) & 2D ECDLP Interference -/

section Pillar1QFT

/-- Exact `n × n` Quantum Fourier Transform matrix `QFT_n`, reusing `GradientWindingFloor.charStation`:
`(QFT_n)_{u, v} = (1 / √n) · exp(2π i · (u * v).val / n)`. -/
noncomputable def qftMatrix (n : ℕ) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun u v => (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * charStation n u v

/-- Applying the 1D Quantum Fourier Transform `QFT_n` to a state vector `ψ : ZMod n → ℂ`. -/
noncomputable def qftApply (n : ℕ) [NeZero n] (ψ : ZMod n → ℂ) : ZMod n → ℂ :=
  (qftMatrix n).mulVec ψ

/-- Applying the 2D tensor Quantum Fourier Transform `QFT_n ⊗ QFT_n` to a 2D state
`ψ : ZMod n × ZMod n → ℂ`. -/
noncomputable def qft2DApply (n : ℕ) [NeZero n] (ψ : ZMod n × ZMod n → ℂ)
    (uv : ZMod n × ZMod n) : ℂ :=
  ∑ a : ZMod n, ∑ b : ZMod n, qftMatrix n uv.1 a * qftMatrix n uv.2 b * ψ (a, b)

private theorem sqrt_nat_pos (n : ℕ) [NeZero n] : 0 < Real.sqrt (n : ℝ) :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))

private theorem inv_sqrt_mul_inv_sqrt_complex (n : ℕ) [NeZero n] :
    (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) =
      1 / (n : ℂ) := by
  have hsq : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [one_div_mul_one_div, hsq]

private theorem star_inv_sqrt_complex (n : ℕ) :
    star (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) = 1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
  simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]

private theorem norm_inv_sqrt_complex (n : ℕ) [NeZero n] :
    ‖(1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ))‖ = 1 / Real.sqrt (n : ℝ) := by
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sqrt_nat_pos n)]

theorem qftMatrix_transpose (n : ℕ) : (qftMatrix n)ᵀ = qftMatrix n := by
  ext u v
  simp only [Matrix.transpose_apply, qftMatrix, Matrix.of_apply, charStation_comm]

/-- **Theorem 1.1 — Exact Unitarity of `QFT_n` (`qftMatrix_unitary`):**
For every cyclic group order `n` (`[NeZero n]`), `QFT_n` is an exact unitary matrix:
`qftMatrix n * (qftMatrix n)ᴴ = 1` AND `(qftMatrix n)ᴴ * qftMatrix n = 1`. -/
theorem qftMatrix_unitary (n : ℕ) [NeZero n] :
    qftMatrix n * (qftMatrix n)ᴴ = 1 ∧ (qftMatrix n)ᴴ * qftMatrix n = 1 := by
  have hmul : qftMatrix n * (qftMatrix n)ᴴ = 1 := by
    ext u w
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ v : ZMod n,
        qftMatrix n u v * (qftMatrix n)ᴴ v w =
          (1 / (n : ℂ)) * (charStation n u v * star (charStation n w v)) := by
      intro v
      simp only [Matrix.conjTranspose_apply, qftMatrix, Matrix.of_apply, star_mul,
        star_inv_sqrt_complex]
      have hfactor :
          (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * charStation n u v *
            (star (charStation n w v) * (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ))) =
          ((1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ))) *
            (charStation n u v * star (charStation n w v)) := by ring
      rw [hfactor, inv_sqrt_mul_inv_sqrt_complex]
    simp_rw [hterm, ← Finset.mul_sum]
    exact charStation_ortho n u w
  refine ⟨hmul, ?_⟩
  ext u w
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcomm :
      (∑ v : ZMod n, (qftMatrix n)ᴴ u v * qftMatrix n v w) =
      (qftMatrix n * (qftMatrix n)ᴴ) w u := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Matrix.conjTranspose_apply, qftMatrix, Matrix.of_apply, charStation_comm n v u,
      charStation_comm n v w]
    ring
  rw [hcomm, hmul, Matrix.one_apply]
  by_cases h : u = w <;> simp [h, eq_comm]

private theorem complex_star_mul_self_eq_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ)
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Theorem 1.2 — Exact `L²`-Norm Preservation of `QFT_n` (`qft_preserves_l2_norm`):**
For every state vector `ψ : ZMod n → ℂ`, `QFT_n` preserves total quantum probability:
`∑ u, ‖qftApply n ψ u‖² = ∑ v, ‖ψ v‖²`. -/
theorem qft_preserves_l2_norm (n : ℕ) [NeZero n] (ψ : ZMod n → ℂ) :
    ∑ u : ZMod n, ‖qftApply n ψ u‖ ^ 2 = ∑ v : ZMod n, ‖ψ v‖ ^ 2 := by
  have hunit : (qftMatrix n)ᴴ * qftMatrix n = 1 := (qftMatrix_unitary n).2
  have hdot : dotProduct (star (qftApply n ψ)) (qftApply n ψ) = dotProduct (star ψ) ψ := by
    unfold qftApply
    rw [Matrix.star_mulVec (qftMatrix n) ψ, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hunit,
      Matrix.one_mulVec]
  have hcast : ∀ f : ZMod n → ℂ, dotProduct (star f) f = ((∑ x : ZMod n, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    intro f
    unfold dotProduct
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact complex_star_mul_self_eq_norm_sq (f x)
  rw [hcast, hcast] at hdot
  exact Complex.ofReal_injective hdot

/-- **Exact 2D `QFT_n ⊗ QFT_n` Norm Preservation (`qft2D_preserves_l2_norm`):**
Applying the 2D Quantum Fourier Transform preserves total quantum probability over `ZMod n × ZMod n`. -/
theorem qft2D_preserves_l2_norm (n : ℕ) [NeZero n] (ψ : ZMod n × ZMod n → ℂ) :
    ∑ p : ZMod n × ZMod n, ‖qft2DApply n ψ p‖ ^ 2 = ∑ p : ZMod n × ZMod n, ‖ψ p‖ ^ 2 := by
  let mid : ZMod n → ZMod n → ℂ := fun a v => qftApply n (fun b => ψ (a, b)) v
  have hfactor : ∀ u v : ZMod n, qft2DApply n ψ (u, v) = qftApply n (fun a => mid a v) u := by
    intro u v
    simp only [qft2DApply, qftApply, mid, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [hfactor]
  rw [Finset.sum_comm]
  have h1 : ∀ v : ZMod n,
      (∑ u : ZMod n, ‖qftApply n (fun a => mid a v) u‖ ^ 2) =
      ∑ a : ZMod n, ‖mid a v‖ ^ 2 := fun v => qft_preserves_l2_norm n (fun a => mid a v)
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => qft_preserves_l2_norm n (fun b => ψ (a, b))

/-! ### Shor's Exact 2D ECDLP Hidden-Subgroup Coset State & Wave-Cancellation Theorem -/

/-- Shor's post-measurement hidden-subgroup coset state on `ZMod n × ZMod n` after computing
`(a, b) ↦ a • G + b • Q = (a + b * k) • G` and measuring `R = c • G`: uniform amplitude `1 / √n`
on the `n`-element secret line `L_{k, c} = {(a, b) | a + b * k = c}`. -/
noncomputable def shorCosetState (n : ℕ) (k c : ZMod n) (ab : ZMod n × ZMod n) : ℂ :=
  if ab.1 + ab.2 * k = c then 1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) else 0

/-- Exact `L²` normalization of Shor's post-measurement coset state:
`∑ ab, ‖shorCosetState n k c ab‖² = 1`. -/
theorem shorCosetState_normalized (n : ℕ) [NeZero n] (k c : ZMod n) :
    ∑ ab : ZMod n × ZMod n, ‖shorCosetState n k c ab‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ b : ZMod n,
      (∑ a : ZMod n, ‖shorCosetState n k c (a, b)‖ ^ 2) = 1 / (n : ℝ) := by
    intro b
    have huniq : ∀ a : ZMod n, a + b * k = c ↔ a = c - b * k := by
      intro a
      constructor
      · intro h; linear_combination h
      · intro h; linear_combination h
    have hrew : ∀ a : ZMod n,
        ‖shorCosetState n k c (a, b)‖ ^ 2 =
          if a = c - b * k then 1 / (n : ℝ) else 0 := by
      intro a
      unfold shorCosetState
      by_cases h : a = c - b * k
      · have hab : a + b * k = c := (huniq a).mpr h
        rw [hab]
        simp only [h, ↓reduceIte, norm_inv_sqrt_complex, div_pow, one_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)]
      · have hab : a + b * k ≠ c := fun h1 => h ((huniq a).mp h1)
        simp only [hab, h, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    simp only [hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn]

/-- Shor's exact 2D ECDLP post-QFT amplitude at frequency pair `(u, v)`:
`shorAmp n k c (u, v) = (1 / (n * √n)) * ∑ b : ZMod n, χ_u(c - b * k) · χ_v(b)`. -/
noncomputable def shorAmp (n : ℕ) [NeZero n] (k c : ZMod n) (uv : ZMod n × ZMod n) : ℂ :=
  (1 / ((n : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ))) *
    ∑ b : ZMod n, charStation n uv.1 (c - b * k) * charStation n uv.2 b

/-- Exact output measurement probability `‖shorAmp n k c (u, v)‖²` of Shor's 2D QFT circuit. -/
noncomputable def shorProb (n : ℕ) [NeZero n] (k c : ZMod n) (uv : ZMod n × ZMod n) : ℝ :=
  ‖shorAmp n k c uv‖ ^ 2

/-- **Exact Circuit-to-Amplitude Identity (`shor_qft2D_eq_shorAmp`):**
Applying `QFT_n ⊗ QFT_n` directly to the normalized coset state `shorCosetState n k c` yields
exactly `shorAmp n k c`. -/
theorem shor_qft2D_eq_shorAmp (n : ℕ) [NeZero n] (k c : ZMod n) (uv : ZMod n × ZMod n) :
    qft2DApply n (shorCosetState n k c) uv = shorAmp n k c uv := by
  unfold qft2DApply shorAmp
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have huniq : ∀ a : ZMod n, a + b * k = c ↔ a = c - b * k := by
    intro a
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  have hrew : ∀ a : ZMod n,
      qftMatrix n uv.1 a * qftMatrix n uv.2 b * shorCosetState n k c (a, b) =
      if a = c - b * k then
        (1 / ((n : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ))) *
          (charStation n uv.1 (c - b * k) * charStation n uv.2 b)
      else 0 := by
    intro a
    unfold shorCosetState
    by_cases h : a = c - b * k
    · have hab : a + b * k = c := (huniq a).mpr h
      subst h
      simp only [hab, ↓reduceIte, qftMatrix, Matrix.of_apply]
      have hfactor :
          (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * charStation n uv.1 (c - b * k) *
            ((1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * charStation n uv.2 b) *
            (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) =
          ((1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ))) *
            (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
            (charStation n uv.1 (c - b * k) * charStation n uv.2 b) := by ring
      rw [hfactor, inv_sqrt_mul_inv_sqrt_complex, one_div_mul_one_div]
    · have hab : a + b * k ≠ c := fun h1 => h ((huniq a).mp h1)
      simp only [hab, h, ↓reduceIte, mul_zero]
  simp only [hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem charStation_phase_factor (n : ℕ) [NeZero n] (k c u v b : ZMod n) :
    charStation n u (c - b * k) * charStation n v b =
      charStation n u c * charStation n (v - k * u) b := by
  have h1 : charStation n u (c - b * k) = charStation n u c * charStation n (-(k * u)) b := by
    rw [sub_eq_add_neg, charStation_add]
    congr 1
    unfold charStation
    have hmul : u * -(b * k) = -(k * u) * b := by ring
    rw [hmul]
  rw [h1, mul_assoc, ← charStation_add_left]
  have hsub : -(k * u) + v = v - k * u := by ring
  rw [hsub]

/-- **Theorem 1.3 — Exact Shor ECDLP Amplitude Formula (`shor_ecdlp_amplitude`):**
After `QFT_n ⊗ QFT_n`, every off-line frequency `v ≠ k * u` cancels to exact `0`, while every
secret-line frequency `v = k * u` concentrates exact amplitude `(1 / √n) · χ_u(c)`. -/
theorem shor_ecdlp_amplitude (n : ℕ) [NeZero n] (k c u v : ZMod n) :
    shorAmp n k c (u, v) =
      if v = k * u then (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * charStation n u c else 0 := by
  unfold shorAmp
  simp_rw [charStation_phase_factor, ← Finset.mul_sum, charStation_sum]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsq : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_nat_pos n).ne'
  by_cases hvk : v = k * u
  · have hsub : v - k * u = 0 := sub_eq_zero.mpr hvk
    rw [hsub]
    simp only [hvk, ↓reduceIte]
    field_simp [hn, hsq]
  · have hsub : v - k * u ≠ 0 := sub_ne_zero.mpr hvk
    simp only [hvk, hsub, ↓reduceIte, mul_zero]

/-- **Theorem 1.4 — Exact Shor ECDLP Measurement Probability (`shor_ecdlp_prob`):**
`shorProb n k c (u, v)` equals `1 / n` on the secret line `v = k * u` (completely independent of
the random measured point `c`) and exact `0` everywhere off the line! -/
theorem shor_ecdlp_prob (n : ℕ) [NeZero n] (k c u v : ZMod n) :
    shorProb n k c (u, v) = if v = k * u then 1 / (n : ℝ) else 0 := by
  unfold shorProb
  rw [shor_ecdlp_amplitude]
  split_ifs with h
  · rw [norm_mul, norm_inv_sqrt_complex, norm_charStation, mul_one, div_pow, one_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  · simp

/-- **Theorem 1.5 — Exact Noise-Canceling Wave-Interference Theorem (`shor_ecdlp_exact_interference`):**
For ANY cyclic group order `n` (`[NeZero n]`), ANY secret key `k : ZMod n`, and ANY measured coset
offset `c : ZMod n`:
1. **Destructive cancellation:** EVERY off-line frequency `v ≠ k * u` has exact `0` amplitude and
   exact `0` probability,
2. **Exact dead-station count:** exactly `n² - n` wrong frequencies are annihilated to `0`,
3. **Constructive secret-line peak:** EVERY frequency `(u, k * u)` has exact probability `1 / n`,
4. **100% probability concentration:** summing over the `n` secret-line points gives exact `1`,
5. **Total probability conservation:** summing over all `n²` pairs `(u, v)` gives exact `1`. -/
theorem shor_ecdlp_exact_interference (n : ℕ) [NeZero n] (k c : ZMod n) :
    (∀ u v : ZMod n, v ≠ k * u → shorAmp n k c (u, v) = 0 ∧ shorProb n k c (u, v) = 0) ∧
    (Finset.univ.filter fun uv : ZMod n × ZMod n => uv.2 ≠ k * uv.1).card = n ^ 2 - n ∧
    (∀ u : ZMod n, shorProb n k c (u, k * u) = 1 / (n : ℝ)) ∧
    (∑ u : ZMod n, shorProb n k c (u, k * u) = 1) ∧
    (∑ p : ZMod n × ZMod n, shorProb n k c p = 1) := by
  have hhn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdestr : ∀ u v : ZMod n, v ≠ k * u →
      shorAmp n k c (u, v) = 0 ∧ shorProb n k c (u, v) = 0 := by
    intro u v hne
    rw [shor_ecdlp_amplitude, shor_ecdlp_prob]
    simp [hne]
  have hline : ∀ u : ZMod n, shorProb n k c (u, k * u) = 1 / (n : ℝ) := by
    intro u
    rw [shor_ecdlp_prob]
    simp
  have hline_sum : ∑ u : ZMod n, shorProb n k c (u, k * u) = 1 := by
    simp_rw [hline, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hhn]
  have htotal : ∑ p : ZMod n × ZMod n, shorProb n k c p = 1 := by
    have hq : ∀ p : ZMod n × ZMod n, shorProb n k c p =
        ‖qft2DApply n (shorCosetState n k c) p‖ ^ 2 := fun p => by
      rw [shor_qft2D_eq_shorAmp]; rfl
    simp_rw [hq]
    rw [qft2D_preserves_l2_norm, shorCosetState_normalized]
  have hcard_line :
      (Finset.univ.filter fun uv : ZMod n × ZMod n => uv.2 = k * uv.1).card = n := by
    have hbij := Finset.card_bij (s := (Finset.univ : Finset (ZMod n)))
      (t := Finset.univ.filter fun uv : ZMod n × ZMod n => uv.2 = k * uv.1)
      (fun u _ => (u, k * u))
      (fun u _ => by simp)
      (fun u₁ _ u₂ _ heq => congrArg Prod.fst heq)
      (fun p hp => by
        have hp' : p.2 = k * p.1 := (Finset.mem_filter.mp hp).2
        exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp'.symm⟩)
    rw [← hbij, Finset.card_univ, ZMod.card]
  have hcard_off :
      (Finset.univ.filter fun uv : ZMod n × ZMod n => uv.2 ≠ k * uv.1).card = n ^ 2 - n := by
    have hadd := card_filter_add_not
      (s := (Finset.univ : Finset (ZMod n × ZMod n)))
      (p := fun uv : ZMod n × ZMod n => uv.2 = k * uv.1)
    have huniv : (Finset.univ : Finset (ZMod n × ZMod n)).card = n ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
    rw [hcard_line, huniv] at hadd
    change n + (Finset.univ.filter fun uv : ZMod n × ZMod n => uv.2 ≠ k * uv.1).card = n ^ 2 at hadd
    omega
  exact ⟨hdestr, hcard_off, hline, hline_sum, htotal⟩

/-- Single-shot classical post-processing extractor for Shor's 2D ECDLP output `(u, v)`:
computes `v * u⁻¹` in `ZMod n` (one modular division). -/
def shorExtractKey (n : ℕ) (uv : ZMod n × ZMod n) : ZMod n :=
  uv.2 * uv.1⁻¹

/-- The good measurement outcomes on the secret line with nonzero `u`:
`{(u, v) : ZMod n × ZMod n | u ≠ 0 ∧ v = k * u}`. -/
def shorGoodOutcomes (n : ℕ) [NeZero n] (k : ZMod n) : Finset (ZMod n × ZMod n) :=
  Finset.univ.filter fun uv => uv.1 ≠ 0 ∧ uv.2 = k * uv.1

theorem card_shorGoodOutcomes (n : ℕ) [NeZero n] (k : ZMod n) :
    (shorGoodOutcomes n k).card = n - 1 := by
  have hbij := Finset.card_bij
    (s := (Finset.univ : Finset (ZMod n)).erase 0)
    (t := shorGoodOutcomes n k)
    (fun u _ => (u, k * u))
    (fun u hu => by
      simp only [shorGoodOutcomes, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(Finset.mem_erase.mp hu).1, trivial⟩)
    (fun u₁ _ u₂ _ heq => congrArg Prod.fst heq)
    (fun p hp => by
      simp only [shorGoodOutcomes, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.1, Finset.mem_erase.mpr ⟨hp.1, Finset.mem_univ _⟩, Prod.ext rfl hp.2.symm⟩)
  rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]

/-- **Theorem 1.6 — Single-Shot Secret-Key Recovery Probability (`shor_single_shot_recovery_prob`):**
For ANY prime order `n` (`[Fact n.Prime]`), EVERY good measurement outcome `(u, v)` (`u ≠ 0` on the
secret line) uniquely recovers the exact private key `k = v * u⁻¹` in ONE classical modular
division, and occurs with exact probability `(n - 1) / n = 1 - 1 / n`! -/
theorem shor_single_shot_recovery_prob (n : ℕ) [Fact n.Prime] (k c : ZMod n) :
    (∀ uv ∈ shorGoodOutcomes n k, shorExtractKey n uv = k) ∧
    (∀ u v : ZMod n, u ≠ 0 → 0 < shorProb n k c (u, v) → shorExtractKey n (u, v) = k) ∧
    (∑ uv ∈ shorGoodOutcomes n k, shorProb n k c uv = ((n : ℝ) - 1) / (n : ℝ)) ∧
    (((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ)) := by
  have hn_pos : 1 ≤ n := (Fact.out : n.Prime).one_le
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : n.Prime).ne_zero
  have hextract : ∀ uv ∈ shorGoodOutcomes n k, shorExtractKey n uv = k := by
    intro uv huv
    simp only [shorGoodOutcomes, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    unfold shorExtractKey
    rw [huv.2, mul_assoc, mul_inv_cancel₀ huv.1, mul_one]
  have hpos_extract : ∀ u v : ZMod n, u ≠ 0 → 0 < shorProb n k c (u, v) →
      shorExtractKey n (u, v) = k := by
    intro u v hu hpos
    rw [shor_ecdlp_prob] at hpos
    have hvk : v = k * u := by
      by_contra hne
      simp [hne] at hpos
    unfold shorExtractKey
    rw [hvk, mul_assoc, mul_inv_cancel₀ hu, mul_one]
  have hsum : ∑ uv ∈ shorGoodOutcomes n k, shorProb n k c uv = ((n : ℝ) - 1) / (n : ℝ) := by
    have hterm : ∀ uv ∈ shorGoodOutcomes n k, shorProb n k c uv = 1 / (n : ℝ) := by
      intro uv huv
      simp only [shorGoodOutcomes, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      rw [shor_ecdlp_prob]
      simp [huv.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_shorGoodOutcomes, nsmul_eq_mul,
      Nat.cast_sub hn_pos, Nat.cast_one]
    field_simp [hn_ne]
  have hrew : ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
    field_simp [hn_ne]
  exact ⟨hextract, hpos_extract, hsum, hrew⟩

/-! ### Explicit Cubic Quantum Gate-Count Accounting (`shor_gate_count_cubic`) -/

/-- Exact textbook elementary gate count for a `b`-qubit Quantum Fourier Transform:
`b` Hadamard gates plus `b * (b - 1) / 2` controlled-phase gates equals `b * (b + 1) / 2`. -/
def qftGateCount (b : ℕ) : ℕ :=
  b * (b + 1) / 2

theorem qftGateCount_eq_hadamard_plus_cphase (b : ℕ) :
    b + b * (b - 1) / 2 = qftGateCount b := by
  unfold qftGateCount
  have heven1 : 2 ∣ b * (b - 1) := Nat.even_mul_pred_self b |>.two_dvd
  have heven2 : 2 ∣ b * (b + 1) := by
    rw [mul_comm]
    simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (b + 1)).two_dvd
  rcases heven1 with ⟨q1, hq1⟩
  rcases heven2 with ⟨q2, hq2⟩
  cases b with
  | zero => simp
  | succ m =>
    have h1 : (m + 1) * m = 2 * q1 := by simpa using hq1
    have h2 : (m + 1) * (m + 2) = 2 * q2 := by simpa using hq2
    have hrel : 2 * ((m + 1) + q1) = 2 * q2 := by linarith
    have hd1 : (m + 1) * m / 2 = q1 := by omega
    have hd2 : (m + 1) * (m + 2) / 2 = q2 := by omega
    simpa [hd1, hd2] using (show m + 1 + q1 = q2 by omega)

/-- Parametric textbook gate budget for 2D Shor ECDLP on a `b`-bit elliptic curve:
* `2 * b` initial Hadamard gates preparing uniform `2b`-qubit superposition,
* `2 * b` controlled elliptic-curve group-addition / modular-arithmetic steps, each costing
  `stepConst * b²` elementary quantum gates,
* Two `b`-qubit QFTs (`2 * qftGateCount b`).

Scope note: `shorGateBudgetWith` (`536M` gates at `b = 256`, `stepConst = 16`) is a parametric
textbook `ℕ` arithmetic budget formula using dyadic `QFT_{2^b}` (`b(b+1)/2`) rather than a
synthesized prime-modulus `QFT_n` circuit. -/
def shorGateBudgetWith (stepConst b : ℕ) : ℕ :=
  2 * b + 2 * b * (stepConst * b ^ 2) + 2 * qftGateCount b

/-- Elementary modular-arithmetic constant (`16` `b²`-gate operations per controlled step). -/
def shorStepConst : ℕ := 16

/-- Explicit cubic polynomial constant `C_shor = 36` for `shorGateBudget b ≤ C_shor * b ^ 3`. -/
def C_shor : ℕ := 2 * shorStepConst + 4

/-- Concrete textbook quantum gate budget for `b`-bit Shor ECDLP. -/
def shorGateBudget (b : ℕ) : ℕ :=
  shorGateBudgetWith shorStepConst b

/-- **Theorem 1.7 — Explicit Cubic Quantum Gate-Count Upper Bound (`shor_gate_count_cubic`):**
1. For EVERY `stepConst` and EVERY bit-length `b ≥ 1`,
   `shorGateBudgetWith stepConst b ≤ (2 * stepConst + 4) * b ^ 3`,
2. In particular, `shorGateBudget b ≤ C_shor * b ^ 3` (`C_shor = 36`),
3. At Bitcoin's `b = 256` (`Secp256k1`), `shorGateBudget 256 = 536937216 < 2 ^ 30` (and even with
   conservative Roetteler-style `stepConst = 224` giving `448 * b³` Toffoli-scale overhead,
   `shorGateBudgetWith 224 256 < 2 ^ 33`) — polynomial `O(b³)` vs. exponential `> 2^{127}` and
   `> 2^{191}` classical walls! -/
theorem shor_gate_count_cubic :
    (∀ stepConst b : ℕ, 1 ≤ b → shorGateBudgetWith stepConst b ≤ (2 * stepConst + 4) * b ^ 3) ∧
    (∀ b : ℕ, 1 ≤ b → shorGateBudget b ≤ C_shor * b ^ 3) ∧
    shorGateBudget 256 = 536937216 ∧
    shorGateBudget 256 < 2 ^ 30 ∧
    shorGateBudgetWith 224 256 < 2 ^ 33 := by
  have hgen : ∀ stepConst b : ℕ, 1 ≤ b →
      shorGateBudgetWith stepConst b ≤ (2 * stepConst + 4) * b ^ 3 := by
    intro stepConst b hb
    unfold shorGateBudgetWith qftGateCount
    have hqft : 2 * (b * (b + 1) / 2) ≤ b * (b + 1) := Nat.mul_div_le (b * (b + 1)) 2
    have hb2 : b ≤ b ^ 2 := by nlinarith
    have hb3 : b ^ 2 ≤ b ^ 3 := by nlinarith
    have hqft3 : b * (b + 1) ≤ 2 * b ^ 3 := by nlinarith
    have hstep : 2 * b * (stepConst * b ^ 2) = 2 * stepConst * b ^ 3 := by ring
    nlinarith
  refine ⟨hgen, fun b hb => hgen shorStepConst b hb, by decide, by decide, by decide⟩

end Pillar1QFT

/-! ## Pillar 2 — Static / Phase-Noise Decoherence Knobs -/

section Pillar2NoiseKnobs

/-! ### 2A. Depolarizing / Visibility Channel (`η ∈ [0, 1]` Coherence Knob) -/

/-- Depolarizing-noise output probability distribution with coherence visibility `η ∈ [0, 1]`:
mixes Shor's exact interference distribution (weight `η`) with uniform random static `1 / n²`
(weight `1 - η`). -/
noncomputable def shorDepolProb (n : ℕ) [NeZero n] (η : ℝ) (k c : ZMod n)
    (uv : ZMod n × ZMod n) : ℝ :=
  η * shorProb n k c uv + (1 - η) * (1 / ((n : ℝ) ^ 2))

theorem shorDepolProb_nonneg (n : ℕ) [NeZero n] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (k c : ZMod n) (uv : ZMod n × ZMod n) :
    0 ≤ shorDepolProb n η k c uv := by
  unfold shorDepolProb shorProb
  have h1 : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  positivity

theorem shorDepolProb_sum_eq_one (n : ℕ) [NeZero n] (η : ℝ) (k c : ZMod n) :
    ∑ uv : ZMod n × ZMod n, shorDepolProb n η k c uv = 1 := by
  unfold shorDepolProb
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    (shor_ecdlp_exact_interference n k c).2.2.2.2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  push_cast
  field_simp [hn]
  ring

/-- **Theorem 2.1 — Exact Depolarizing / Visibility Recovery Probability
(`shor_depolarizing_recovery_prob`):**
For prime `n` (`[Fact n.Prime]`) and visibility knob `η`, the exact single-shot key-recovery
probability under depolarizing noise is:
`η * (n - 1) / n + (1 - η) * (n - 1) / n²`.
At `η = 1` (zero static) this equals `(n - 1) / n`; at `η = 0` (pure static) it collapses to
`(n - 1) / n² < 1 / n`. -/
theorem shor_depolarizing_recovery_prob (n : ℕ) [Fact n.Prime] (η : ℝ) (k c : ZMod n) :
    ∑ uv ∈ shorGoodOutcomes n k, shorDepolProb n η k c uv =
      η * ((n : ℝ) - 1) / (n : ℝ) + (1 - η) * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
  unfold shorDepolProb
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    (shor_single_shot_recovery_prob n k c).2.2.1,
    Finset.sum_const, card_shorGoodOutcomes, nsmul_eq_mul,
    Nat.cast_sub (Fact.out : n.Prime).one_le, Nat.cast_one]
  ring

/-- **Theorem 2.2 — Exponential Gate-by-Gate Coherence Collapse (`shor_gate_noise_exponential_decay`):**
When a `G`-gate quantum circuit experiences per-gate depolarizing error rate `ε ∈ [0, 1]`, total
coherence `η = (1 - ε)^G` decays exponentially:
1. `(1 - ε)^G ≤ exp(-ε * G)`,
2. Single-shot recovery probability is bounded above by `exp(-ε * G) + 1 / n`,
3. Whenever `m ≤ ε * G` (`m : ℕ`), `(1 - ε)^G ≤ (1 / 2)^m` and recovery probability is at most
   `(1 / 2)^m + 1 / n` — proving quantitatively why fault-tolerant error correction
   (`ε ≪ 1 / G ≈ 1 / b³`) is physically mandatory to prevent static from erasing Shor's signal! -/
theorem shor_gate_noise_exponential_decay (n : ℕ) [Fact n.Prime] (G : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k c : ZMod n) :
    (1 - ε) ^ G ≤ Real.exp (-(ε * (G : ℝ))) ∧
    ∑ uv ∈ shorGoodOutcomes n k, shorDepolProb n ((1 - ε) ^ G) k c uv ≤
      Real.exp (-(ε * (G : ℝ))) + 1 / (n : ℝ) ∧
    (∀ m : ℕ, (m : ℝ) ≤ ε * (G : ℝ) →
      (1 - ε) ^ G ≤ (1 / 2 : ℝ) ^ m ∧
      ∑ uv ∈ shorGoodOutcomes n k, shorDepolProb n ((1 - ε) ^ G) k c uv ≤
        (1 / 2 : ℝ) ^ m + 1 / (n : ℝ)) := by
  have h1m_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have h1m_le_exp : 1 - ε ≤ Real.exp (-ε) := by
    have h := Real.add_one_le_exp (-ε)
    linarith
  have hpow_exp : (1 - ε) ^ G ≤ Real.exp (-(ε * (G : ℝ))) := by
    calc (1 - ε) ^ G
        ≤ (Real.exp (-ε)) ^ G := pow_le_pow_left₀ h1m_nn h1m_le_exp G
      _ = Real.exp ((G : ℝ) * (-ε)) := (Real.exp_nat_mul (-ε) G).symm
      _ = Real.exp (-(ε * (G : ℝ))) := by ring_nf
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fact.out : n.Prime).pos
  have hη_le_one : (1 - ε) ^ G ≤ 1 := pow_le_one₀ h1m_nn (by linarith)
  have hη_nn : 0 ≤ (1 - ε) ^ G := pow_nonneg h1m_nn G
  have hrec_le :
      ∑ uv ∈ shorGoodOutcomes n k, shorDepolProb n ((1 - ε) ^ G) k c uv ≤
        Real.exp (-(ε * (G : ℝ))) + 1 / (n : ℝ) := by
    rw [shor_depolarizing_recovery_prob]
    have ht1 : (1 - ε) ^ G * ((n : ℝ) - 1) / (n : ℝ) ≤ (1 - ε) ^ G := by
      rw [div_le_iff₀ hn_pos]
      nlinarith
    have ht2 : (1 - (1 - ε) ^ G) * ((n : ℝ) - 1) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
      have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      rw [div_le_div_iff₀ hsq_pos hn_pos]
      have hsub1 : 1 - (1 - ε) ^ G ≤ 1 := by linarith
      have hmul_le : (1 - (1 - ε) ^ G) * ((n : ℝ) - 1) ≤ (n : ℝ) - 1 := by
        have hn1 : 0 ≤ (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Fact.out : n.Prime).one_le
          linarith
        nlinarith
      nlinarith
    linarith
  have htwo_lt_e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hexp_neg1_le_half : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) htwo_lt_e.le
  refine ⟨hpow_exp, hrec_le, fun m hm => ?_⟩
  have hexp_le_half : Real.exp (-(ε * (G : ℝ))) ≤ (1 / 2 : ℝ) ^ m := by
    calc Real.exp (-(ε * (G : ℝ)))
        ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ((m : ℝ) * (-1)) := by ring_nf
      _ = (Real.exp (-1)) ^ m := Real.exp_nat_mul (-1) m
      _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos (-1)).le hexp_neg1_le_half m
  exact ⟨le_trans hpow_exp hexp_le_half, le_trans hrec_le (by linarith)⟩

/-! ### 2B. Coherent Phase-Jitter Knob (`δ`-Bounded Phase Errors vs. `π`-Flip Collapse) -/

/-- Phase-noisy post-measurement coset state where each coset term `b : ZMod n` acquires an
arbitrary coherent phase error `exp(i · θ b)`. -/
noncomputable def shorNoisyCosetState (n : ℕ) (k c : ZMod n) (θ : ZMod n → ℝ)
    (ab : ZMod n × ZMod n) : ℂ :=
  if ab.1 + ab.2 * k = c then
    (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * Complex.exp (((θ ab.2 : ℝ) : ℂ) * Complex.I)
  else 0

/-- Exact post-QFT amplitude under arbitrary coherent phase noise `θ : ZMod n → ℝ`. -/
noncomputable def shorNoisyPhaseAmp (n : ℕ) [NeZero n] (k c : ZMod n) (θ : ZMod n → ℝ)
    (uv : ZMod n × ZMod n) : ℂ :=
  (1 / ((n : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ))) *
    ∑ b : ZMod n,
      charStation n uv.1 (c - b * k) * charStation n uv.2 b *
        Complex.exp (((θ b : ℝ) : ℂ) * Complex.I)

/-- Exact post-QFT measurement probability under coherent phase noise `θ : ZMod n → ℝ`. -/
noncomputable def shorNoisyPhaseProb (n : ℕ) [NeZero n] (k c : ZMod n) (θ : ZMod n → ℝ)
    (uv : ZMod n × ZMod n) : ℝ :=
  ‖shorNoisyPhaseAmp n k c θ uv‖ ^ 2

/-- **Theorem 2.3 — Exact Coherent Phase-Noise Interference Identity
(`shor_noisy_phase_interference`):**
For arbitrary phase-error profile `θ : ZMod n → ℝ`:
1. `qft2DApply n (shorNoisyCosetState n k c θ) = shorNoisyPhaseAmp n k c θ`,
2. Exact factored amplitude formula:
   `shorNoisyPhaseAmp n k c θ (u, v) = (1 / (n * √n)) * χ_u(c) * ∑ b, χ_{v - k*u}(b) * exp(i θ_b)`,
3. On the true secret line `v = k * u`,
   `shorNoisyPhaseAmp n k c θ (u, k * u) = (1 / (n * √n)) * χ_u(c) * ∑ b, exp(i θ_b)`,
4. At zero phase noise (`θ = 0`), `shorNoisyPhaseAmp` and `shorNoisyPhaseProb` recover ideal
   `shorAmp` and `shorProb`,
5. Total probability across all `(u, v)` remains identically `1`. -/
theorem shor_noisy_phase_interference (n : ℕ) [NeZero n] (k c : ZMod n) (θ : ZMod n → ℝ) :
    (∀ uv, qft2DApply n (shorNoisyCosetState n k c θ) uv = shorNoisyPhaseAmp n k c θ uv) ∧
    (∀ u v : ZMod n, shorNoisyPhaseAmp n k c θ (u, v) =
      (1 / ((n : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ))) * charStation n u c *
        ∑ b : ZMod n, charStation n (v - k * u) b * Complex.exp (((θ b : ℝ) : ℂ) * Complex.I)) ∧
    (∀ u : ZMod n, shorNoisyPhaseAmp n k c θ (u, k * u) =
      (1 / ((n : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ))) * charStation n u c *
        ∑ b : ZMod n, Complex.exp (((θ b : ℝ) : ℂ) * Complex.I)) ∧
    (shorNoisyPhaseAmp n k c (fun _ => 0) = shorAmp n k c) ∧
    (∑ uv : ZMod n × ZMod n, shorNoisyPhaseProb n k c θ uv = 1) := by
  have hqft : ∀ uv, qft2DApply n (shorNoisyCosetState n k c θ) uv = shorNoisyPhaseAmp n k c θ uv := by
    intro uv
    unfold qft2DApply shorNoisyPhaseAmp
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have huniq : ∀ a : ZMod n, a + b * k = c ↔ a = c - b * k := fun a =>
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have hrew : ∀ a : ZMod n,
        qftMatrix n uv.1 a * qftMatrix n uv.2 b * shorNoisyCosetState n k c θ (a, b) =
        if a = c - b * k then
          (1 / ((n : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ))) *
            (charStation n uv.1 (c - b * k) * charStation n uv.2 b *
              Complex.exp (((θ b : ℝ) : ℂ) * Complex.I))
        else 0 := by
      intro a
      unfold shorNoisyCosetState
      by_cases h : a = c - b * k
      · have hab : a + b * k = c := (huniq a).mpr h
        subst h
        simp only [hab, ↓reduceIte, qftMatrix, Matrix.of_apply]
        have hfactor :
            (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * charStation n uv.1 (c - b * k) *
              ((1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * charStation n uv.2 b) *
              ((1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * Complex.exp (((θ b : ℝ) : ℂ) * Complex.I)) =
            ((1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ))) *
              (1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
              (charStation n uv.1 (c - b * k) * charStation n uv.2 b *
                Complex.exp (((θ b : ℝ) : ℂ) * Complex.I)) := by ring
        rw [hfactor, inv_sqrt_mul_inv_sqrt_complex, one_div_mul_one_div]
      · have hab : a + b * k ≠ c := fun h1 => h ((huniq a).mp h1)
        simp only [hab, h, ↓reduceIte, mul_zero]
    simp only [hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hfac : ∀ u v : ZMod n, shorNoisyPhaseAmp n k c θ (u, v) =
      (1 / ((n : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ))) * charStation n u c *
        ∑ b : ZMod n, charStation n (v - k * u) b * Complex.exp (((θ b : ℝ) : ℂ) * Complex.I) := by
    intro u v
    unfold shorNoisyPhaseAmp
    have hsum :
        (∑ b : ZMod n, charStation n u (c - b * k) * charStation n v b *
          Complex.exp (((θ b : ℝ) : ℂ) * Complex.I)) =
        charStation n u c *
          ∑ b : ZMod n, charStation n (v - k * u) b * Complex.exp (((θ b : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [charStation_phase_factor, mul_assoc]
    rw [hsum, mul_assoc]
  have hline : ∀ u : ZMod n, shorNoisyPhaseAmp n k c θ (u, k * u) =
      (1 / ((n : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ))) * charStation n u c *
        ∑ b : ZMod n, Complex.exp (((θ b : ℝ) : ℂ) * Complex.I) := by
    intro u
    rw [hfac u (k * u), sub_self]
    simp_rw [charStation_zero, one_mul]
  have hzero : shorNoisyPhaseAmp n k c (fun _ => 0) = shorAmp n k c := by
    funext uv
    unfold shorNoisyPhaseAmp shorAmp
    simp
  have hnorm : ∑ uv : ZMod n × ZMod n, shorNoisyPhaseProb n k c θ uv = 1 := by
    have hrew : ∀ uv, shorNoisyPhaseProb n k c θ uv =
        ‖qft2DApply n (shorNoisyCosetState n k c θ) uv‖ ^ 2 := fun uv => by
      rw [hqft uv]; rfl
    simp_rw [hrew, qft2D_preserves_l2_norm]
    have hpt : ∀ ab : ZMod n × ZMod n,
        ‖shorNoisyCosetState n k c θ ab‖ ^ 2 = ‖shorCosetState n k c ab‖ ^ 2 := by
      intro ab
      unfold shorNoisyCosetState shorCosetState
      split_ifs with h
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      · rfl
    simp_rw [hpt]
    exact shorCosetState_normalized n k c
  exact ⟨hqft, hfac, hline, hzero, hnorm⟩

/-- **Theorem 2.4 — Bounded Coherent Phase-Jitter Signal Floor (`shor_phase_jitter_signal_floor`):**
Suppose every coset term `b : ZMod n` suffers an arbitrary unknown static phase error `exp(i θ_b)`
with `|θ_b| ≤ δ` where `0 ≤ δ ≤ π / 2`:
1. Every secret-line peak `(u, k * u)` retains probability `≥ (cos δ)² / n`,
2. For prime `n`, total single-shot secret-key recovery probability retains
   `≥ (cos δ)² * (n - 1) / n` (in particular, at `δ = π / 4`, still `≥ (1 / 2) * (n - 1) / n`!). -/
theorem shor_phase_jitter_signal_floor (n : ℕ) [NeZero n] (k c : ZMod n)
    (θ : ZMod n → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2)
    (hθ : ∀ b : ZMod n, |θ b| ≤ δ) :
    (∀ u : ZMod n, (Real.cos δ) ^ 2 / (n : ℝ) ≤ shorNoisyPhaseProb n k c θ (u, k * u)) ∧
    (∑ uv ∈ shorGoodOutcomes n k, shorNoisyPhaseProb n k c θ uv ≥
      (Real.cos δ) ^ 2 * ((n : ℝ) - 1) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := sqrt_nat_pos n
  have hcos_nn : 0 ≤ Real.cos δ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδpi⟩
  have hcos_le : ∀ b : ZMod n, Real.cos δ ≤ Real.cos (θ b) := by
    intro b
    rw [← Real.cos_abs (θ b)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (hθ b)
  have hre_ge : (n : ℝ) * Real.cos δ ≤
      ‖∑ b : ZMod n, Complex.exp (((θ b : ℝ) : ℂ) * Complex.I)‖ := by
    have h1 : (n : ℝ) * Real.cos δ ≤
        (∑ b : ZMod n, Complex.exp (((θ b : ℝ) : ℂ) * Complex.I)).re := by
      rw [Complex.re_sum]
      calc (n : ℝ) * Real.cos δ
          = ∑ _b : ZMod n, Real.cos δ := by simp [ZMod.card]
        _ ≤ ∑ b : ZMod n, Real.cos (θ b) := Finset.sum_le_sum fun b _ => hcos_le b
        _ = ∑ b : ZMod n, (Complex.exp (((θ b : ℝ) : ℂ) * Complex.I)).re := by
            refine Finset.sum_congr rfl fun b _ => (Complex.exp_ofReal_mul_I_re (θ b)).symm
    exact le_trans h1 (Complex.re_le_norm _)
  have hpeak : ∀ u : ZMod n, (Real.cos δ) ^ 2 / (n : ℝ) ≤ shorNoisyPhaseProb n k c θ (u, k * u) := by
    intro u
    unfold shorNoisyPhaseProb
    rw [(shor_noisy_phase_interference n k c θ).2.2.1 u]
    have hnorm_eq :
        ‖(1 / ((n : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ))) * charStation n u c *
          ∑ b : ZMod n, Complex.exp (((θ b : ℝ) : ℂ) * Complex.I)‖ =
        (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) *
          ‖∑ b : ZMod n, Complex.exp (((θ b : ℝ) : ℂ) * Complex.I)‖ := by
      rw [norm_mul, norm_mul, norm_charStation, mul_one, norm_div, norm_one, norm_mul,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos]
    rw [hnorm_eq]
    have hamp_ge : Real.cos δ / Real.sqrt (n : ℝ) ≤
        (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) *
          ‖∑ b : ZMod n, Complex.exp (((θ b : ℝ) : ℂ) * Complex.I)‖ := by
      have hmul := mul_le_mul_of_nonneg_left hre_ge (by positivity : 0 ≤ 1 / ((n : ℝ) * Real.sqrt (n : ℝ)))
      have hlhs : 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) * ((n : ℝ) * Real.cos δ) =
          Real.cos δ / Real.sqrt (n : ℝ) := by
        field_simp [hn_pos.ne', hsq_pos.ne']
      rwa [hlhs] at hmul
    have hsq_ge := pow_le_pow_left₀ (div_nonneg hcos_nn hsq_pos.le) hamp_ge 2
    rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq_ge
  refine ⟨hpeak, ?_⟩
  have hsum_ge :
      ∑ uv ∈ shorGoodOutcomes n k, ((Real.cos δ) ^ 2 / (n : ℝ)) ≤
      ∑ uv ∈ shorGoodOutcomes n k, shorNoisyPhaseProb n k c θ uv := by
    refine Finset.sum_le_sum fun uv huv => ?_
    simp only [shorGoodOutcomes, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    rcases uv with ⟨u, v⟩
    dsimp only at huv
    rw [huv.2]
    exact hpeak u
  rw [Finset.sum_const, card_shorGoodOutcomes, nsmul_eq_mul,
    Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne n)), Nat.cast_one] at hsum_ge
  have hrew : ((n : ℝ) - 1) * ((Real.cos δ) ^ 2 / (n : ℝ)) =
      (Real.cos δ) ^ 2 * ((n : ℝ) - 1) / (n : ℝ) := by ring
  linarith

/-- Corollary at `δ = π / 4`: even `45°` worst-case coherent phase jitter still preserves at least
half of ideal Shor's single-shot recovery probability (`≥ (1 / 2) * (n - 1) / n`). -/
theorem shor_phase_jitter_pi_div_four (n : ℕ) [NeZero n] (k c : ZMod n)
    (θ : ZMod n → ℝ) (hθ : ∀ b : ZMod n, |θ b| ≤ Real.pi / 4) :
    (1 / 2 : ℝ) * ((n : ℝ) - 1) / (n : ℝ) ≤
      ∑ uv ∈ shorGoodOutcomes n k, shorNoisyPhaseProb n k c θ uv := by
  have h := (shor_phase_jitter_signal_floor n k c θ (by positivity)
    (by linarith [Real.pi_pos]) hθ).2
  have hcos : (Real.cos (Real.pi / 4)) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hcos] at h
  exact h

/-- Binary `{0, π}` phase-flip profile: first `n / 2` terms get phase `0` (`+1`), remaining terms
get phase `π` (`-1`). -/
noncomputable def halfPiPhase (n : ℕ) (b : ZMod n) : ℝ :=
  if b.val < n / 2 then 0 else Real.pi

private theorem card_zmod_val_lt (n m : ℕ) [NeZero n] (hm : m ≤ n) :
    (Finset.univ.filter fun b : ZMod n => b.val < m).card = m := by
  have hbij := Finset.card_bij
    (s := (Finset.univ : Finset (Fin m)))
    (t := Finset.univ.filter fun b : ZMod n => b.val < m)
    (fun i _ => (i.val : ZMod n))
    (fun i _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hm)]
      exact i.isLt)
    (fun i _ j _ heq => by
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hm),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hm)] at hv
      exact Fin.ext hv)
    (fun b hb => by
      have hblt : b.val < m := (Finset.mem_filter.mp hb).2
      exact ⟨⟨b.val, hblt⟩, Finset.mem_univ _, ZMod.natCast_zmod_val b⟩)
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

private theorem sum_exp_halfPiPhase (n : ℕ) [NeZero n] :
    ∑ b : ZMod n, Complex.exp (((halfPiPhase n b : ℝ) : ℂ) * Complex.I) =
      ((n / 2 : ℕ) : ℂ) - ((n - n / 2 : ℕ) : ℂ) := by
  have hterm : ∀ b : ZMod n,
      Complex.exp (((halfPiPhase n b : ℝ) : ℂ) * Complex.I) =
        if b.val < n / 2 then (1 : ℂ) else -1 := by
    intro b
    unfold halfPiPhase
    split_ifs with h
    · simp
    · simp
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg_one]
  have hlt_card : (Finset.univ.filter fun b : ZMod n => b.val < n / 2).card = n / 2 :=
    card_zmod_val_lt n (n / 2) (Nat.div_le_self n 2)
  have hge_card : (Finset.univ.filter fun b : ZMod n => ¬ b.val < n / 2).card = n - n / 2 := by
    have hadd := card_filter_add_not
      (s := (Finset.univ : Finset (ZMod n))) (p := fun b : ZMod n => b.val < n / 2)
    rw [hlt_card, Finset.card_univ, ZMod.card] at hadd
    omega
  rw [hlt_card, hge_card]
  ring

/-- **Theorem 2.5A — Exact Binary `{0, π}` Half-Flip Collapse (Even Order):**
When `n` is even (`2 ∣ n`), flipping exactly half the coset terms by `π` (half `+1`, half `-1`)
collapses EVERY secret-line amplitude and probability to exact **`0` (`0%` recovery!)**. -/
theorem shor_phase_pi_kills_signal_even (n : ℕ) [NeZero n] (heven : Even n) (k c : ZMod n) :
    (∀ b : ZMod n, halfPiPhase n b = 0 ∨ halfPiPhase n b = Real.pi) ∧
    (∀ b : ZMod n, |halfPiPhase n b| ≤ Real.pi) ∧
    (∀ u : ZMod n, shorNoisyPhaseAmp n k c (halfPiPhase n) (u, k * u) = 0 ∧
      shorNoisyPhaseProb n k c (halfPiPhase n) (u, k * u) = 0) ∧
    (∑ uv ∈ shorGoodOutcomes n k, shorNoisyPhaseProb n k c (halfPiPhase n) uv = 0) := by
  rcases heven with ⟨m, rfl⟩
  have hdiv : (m + m) / 2 = m := by omega
  have hsub : m + m - m = m := by omega
  have hsum0 : ∑ b : ZMod (m + m), Complex.exp (((halfPiPhase (m + m) b : ℝ) : ℂ) * Complex.I) = 0 := by
    rw [sum_exp_halfPiPhase, hdiv, hsub, sub_self]
  have hvals : ∀ b : ZMod (m + m), halfPiPhase (m + m) b = 0 ∨ halfPiPhase (m + m) b = Real.pi := by
    intro b; unfold halfPiPhase; split_ifs <;> simp
  have habs : ∀ b : ZMod (m + m), |halfPiPhase (m + m) b| ≤ Real.pi := by
    intro b
    rcases hvals b with h | h <;> rw [h]
    · simpa using Real.pi_pos.le
    · rw [abs_of_pos Real.pi_pos]
  have hkill : ∀ u : ZMod (m + m),
      shorNoisyPhaseAmp (m + m) k c (halfPiPhase (m + m)) (u, k * u) = 0 ∧
      shorNoisyPhaseProb (m + m) k c (halfPiPhase (m + m)) (u, k * u) = 0 := by
    intro u
    have hamp : shorNoisyPhaseAmp (m + m) k c (halfPiPhase (m + m)) (u, k * u) = 0 := by
      rw [(shor_noisy_phase_interference (m + m) k c (halfPiPhase (m + m))).2.2.1 u, hsum0,
        mul_zero]
    exact ⟨hamp, by simp [shorNoisyPhaseProb, hamp]⟩
  have htot : ∑ uv ∈ shorGoodOutcomes (m + m) k,
      shorNoisyPhaseProb (m + m) k c (halfPiPhase (m + m)) uv = 0 := by
    refine Finset.sum_eq_zero fun uv huv => ?_
    simp only [shorGoodOutcomes, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    rcases uv with ⟨u, v⟩
    dsimp only at huv
    rw [huv.2]
    exact (hkill u).2
  exact ⟨hvals, habs, hkill, htot⟩

/-- Wrapped `[-π, π]` adversarial phase profile `θ(b) ≡ 2π · b.val / n (mod 2π)` killing the
secret-line peak to exact `0` for EVERY `n ≥ 2` (both even AND odd prime orders like `Secp256k1.n`!). -/
noncomputable def wrappedKillPhase (n : ℕ) (b : ZMod n) : ℝ :=
  if 2 * b.val ≤ n then
    2 * Real.pi * (b.val : ℝ) / (n : ℝ)
  else
    2 * Real.pi * (b.val : ℝ) / (n : ℝ) - 2 * Real.pi

/-- **Theorem 2.5B — Sharp Adversarial `δ = π` Phase-Collapse Theorem (`shor_phase_pi_kills_signal`):**
For EVERY cyclic group order `n ≥ 2` (including Bitcoin's odd prime `Secp256k1.n`!), there exists
a `π`-bounded phase-error profile `θ` (`∀ b, |θ b| ≤ π`) that annihilates EVERY secret-line peak
to exact **`0`** (`0%` recovery!) — proving the exact sharpness of the `δ`-knob!
Moreover, for binary `{0, π}` half-flips (`halfPiPhase`):
* If `Even n`, recovery collapses to exact `0`,
* If `Odd n` (such as `Secp256k1.n`), every secret-line peak collapses to `1 / n³` and total
  recovery collapses to `(n - 1) / n³` (`< 2^{-510}` on `Secp256k1.n`!). -/
theorem shor_phase_pi_kills_signal (n : ℕ) [NeZero n] (hn2 : 2 ≤ n) (k c : ZMod n) :
    (∃ θ : ZMod n → ℝ,
      (∀ b : ZMod n, |θ b| ≤ Real.pi) ∧
      (∀ u : ZMod n, shorNoisyPhaseAmp n k c θ (u, k * u) = 0 ∧
        shorNoisyPhaseProb n k c θ (u, k * u) = 0) ∧
      (∑ uv ∈ shorGoodOutcomes n k, shorNoisyPhaseProb n k c θ uv = 0)) ∧
    (Odd n →
      (∀ u : ZMod n, shorNoisyPhaseProb n k c (halfPiPhase n) (u, k * u) = 1 / (n : ℝ) ^ 3) ∧
      (∑ uv ∈ shorGoodOutcomes n k, shorNoisyPhaseProb n k c (halfPiPhase n) uv =
        ((n : ℝ) - 1) / (n : ℝ) ^ 3)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · refine ⟨wrappedKillPhase n, ?_, ?_, ?_⟩
    · intro b
      unfold wrappedKillPhase
      have hb_lt : (b.val : ℝ) < (n : ℝ) := by exact_mod_cast ZMod.val_lt b
      have hb_nn : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
      split_ifs with h
      · have hle : (2 : ℝ) * (b.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
        have hnn : 0 ≤ 2 * Real.pi * (b.val : ℝ) / (n : ℝ) := by positivity
        rw [abs_of_nonneg hnn, div_le_iff₀ hn_pos]
        nlinarith [Real.pi_pos]
      · have hgt : (n : ℝ) < (2 : ℝ) * (b.val : ℝ) := by
          have : n < 2 * b.val := by omega
          exact_mod_cast this
        have hneg : 2 * Real.pi * (b.val : ℝ) / (n : ℝ) - 2 * Real.pi ≤ 0 := by
          have hlt2 : 2 * Real.pi * (b.val : ℝ) / (n : ℝ) < 2 * Real.pi := by
            rw [div_lt_iff₀ hn_pos]
            nlinarith [Real.pi_pos]
          linarith
        rw [abs_of_nonpos hneg]
        have hgt_pi : Real.pi < 2 * Real.pi * (b.val : ℝ) / (n : ℝ) := by
          rw [lt_div_iff₀ hn_pos]
          nlinarith [Real.pi_pos]
        linarith
    · have hexp_eq : ∀ b : ZMod n,
          Complex.exp (((wrappedKillPhase n b : ℝ) : ℂ) * Complex.I) = charStation n 1 b := by
        intro b
        unfold wrappedKillPhase charStation
        rw [one_mul]
        split_ifs with h
        · congr 1
          push_cast
          ring
        · have harg :
              (((2 * Real.pi * (b.val : ℝ) / (n : ℝ) - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
              2 * Real.pi * Complex.I * (b.val : ℂ) / (n : ℂ) + (-(2 * Real.pi * Complex.I)) := by
            push_cast
            ring
          rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
      have h1ne0 : (1 : ZMod n) ≠ 0 := by
        intro h10
        have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h10)
        have := Nat.le_of_dvd one_pos hdvd
        omega
      have hsum0 : ∑ b : ZMod n, Complex.exp (((wrappedKillPhase n b : ℝ) : ℂ) * Complex.I) = 0 := by
        simp_rw [hexp_eq]
        rw [charStation_sum]
        simp [h1ne0]
      intro u
      have hamp : shorNoisyPhaseAmp n k c (wrappedKillPhase n) (u, k * u) = 0 := by
        rw [(shor_noisy_phase_interference n k c (wrappedKillPhase n)).2.2.1 u, hsum0, mul_zero]
      exact ⟨hamp, by simp [shorNoisyPhaseProb, hamp]⟩
    · have hexp_eq : ∀ b : ZMod n,
          Complex.exp (((wrappedKillPhase n b : ℝ) : ℂ) * Complex.I) = charStation n 1 b := by
        intro b
        unfold wrappedKillPhase charStation
        rw [one_mul]
        split_ifs with h
        · congr 1; push_cast; ring
        · have harg :
              (((2 * Real.pi * (b.val : ℝ) / (n : ℝ) - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
              2 * Real.pi * Complex.I * (b.val : ℂ) / (n : ℂ) + (-(2 * Real.pi * Complex.I)) := by
            push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
      have h1ne0 : (1 : ZMod n) ≠ 0 := by
        intro h10
        have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h10)
        have := Nat.le_of_dvd one_pos hdvd
        omega
      have hsum0 : ∑ b : ZMod n, Complex.exp (((wrappedKillPhase n b : ℝ) : ℂ) * Complex.I) = 0 := by
        simp_rw [hexp_eq, charStation_sum]
        simp [h1ne0]
      refine Finset.sum_eq_zero fun uv huv => ?_
      simp only [shorGoodOutcomes, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      rcases uv with ⟨u, v⟩
      dsimp only at huv
      rw [huv.2]
      unfold shorNoisyPhaseProb
      rw [(shor_noisy_phase_interference n k c (wrappedKillPhase n)).2.2.1 u, hsum0, mul_zero,
        norm_zero, zero_pow two_ne_zero]
  · intro hodd
    rcases hodd with ⟨m, hm⟩
    have hdiv : n / 2 = m := by omega
    have hsub : n - m = m + 1 := by omega
    have hsum_neg1 : ∑ b : ZMod n, Complex.exp (((halfPiPhase n b : ℝ) : ℂ) * Complex.I) = -1 := by
      rw [sum_exp_halfPiPhase, hdiv, hsub]
      push_cast
      ring
    have hpeak : ∀ u : ZMod n,
        shorNoisyPhaseProb n k c (halfPiPhase n) (u, k * u) = 1 / (n : ℝ) ^ 3 := by
      intro u
      unfold shorNoisyPhaseProb
      rw [(shor_noisy_phase_interference n k c (halfPiPhase n)).2.2.1 u, hsum_neg1, mul_neg_one,
        norm_neg, norm_mul, norm_charStation, mul_one, norm_div, norm_one, norm_mul,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sqrt_nat_pos n),
        div_pow, one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    refine ⟨hpeak, ?_⟩
    have hterm : ∀ uv ∈ shorGoodOutcomes n k,
        shorNoisyPhaseProb n k c (halfPiPhase n) uv = 1 / (n : ℝ) ^ 3 := by
      intro uv huv
      simp only [shorGoodOutcomes, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      rcases uv with ⟨u, v⟩
      dsimp only at huv
      rw [huv.2]
      exact hpeak u
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_shorGoodOutcomes, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring

/-- **Concrete Bitcoin `Secp256k1` Static & Phase-Noise Threshold Contrast
(`secp256k1_shor_noise_threshold_contrast`):**
Instantiates both decoherence knobs directly on Bitcoin's `Secp256k1.n` (`G = shorGateBudget 256
= 536,937,216` gates):
1. **Bounded `45°` phase jitter survives:** any coherent phase jitter `|θ_b| ≤ π / 4` still
   achieves single-shot recovery `> (1 / 2) * (1 - 2^{-255})`,
2. **Uncorrected `10^{-6}` gate static destroys Shor:** at raw gate error `10^{-6} ≤ ε ≤ 1` across
   `shorGateBudget 256` gates, circuit coherence collapses below `(1 / 2) ^ 500` and total recovery
   collapses below `(1 / 2) ^ 254` (proving quantitatively why fault-tolerant error correction
   `ε ≪ 1 / G` is mandatory!),
3. **Adversarial `π` phase noise collapses Shor:** wrapped `|θ_b| ≤ π` noise yields exact `0`
   recovery, and binary `{0, π}` half-flips crush recovery below `1 / 2 ^ 510`! -/
theorem secp256k1_shor_noise_threshold_contrast (k c : ZMod Secp256k1.n) :
    (∀ θ : ZMod Secp256k1.n → ℝ, (∀ b, |θ b| ≤ Real.pi / 4) →
      (1 / 2 : ℝ) * (1 - 1 / (2 : ℝ) ^ 255) <
        ∑ uv ∈ shorGoodOutcomes Secp256k1.n k, shorNoisyPhaseProb Secp256k1.n k c θ uv) ∧
    (∀ ε : ℝ, (1 : ℝ) / 10 ^ 6 ≤ ε → ε ≤ 1 →
      (1 - ε) ^ shorGateBudget 256 ≤ (1 / 2 : ℝ) ^ 500 ∧
      ∑ uv ∈ shorGoodOutcomes Secp256k1.n k,
        shorDepolProb Secp256k1.n ((1 - ε) ^ shorGateBudget 256) k c uv < (1 / 2 : ℝ) ^ 254) ∧
    ((∃ θ : ZMod Secp256k1.n → ℝ,
        (∀ b, |θ b| ≤ Real.pi) ∧
        ∑ uv ∈ shorGoodOutcomes Secp256k1.n k, shorNoisyPhaseProb Secp256k1.n k c θ uv = 0) ∧
      ∑ uv ∈ shorGoodOutcomes Secp256k1.n k,
        shorNoisyPhaseProb Secp256k1.n k c (halfPiPhase Secp256k1.n) uv < 1 / (2 : ℝ) ^ 510) := by
  have hgt255 : 2 ^ 255 < Secp256k1.n := by decide
  have hgt255r : (2 : ℝ) ^ 255 < (Secp256k1.n : ℝ) := by exact_mod_cast hgt255
  have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    have h1 := shor_phase_jitter_pi_div_four Secp256k1.n k c θ hθ
    have hinv : 1 / (Secp256k1.n : ℝ) < 1 / (2 : ℝ) ^ 255 :=
      one_div_lt_one_div_of_lt (by positivity) hgt255r
    have hrew : (1 / 2 : ℝ) * ((Secp256k1.n : ℝ) - 1) / (Secp256k1.n : ℝ) =
        (1 / 2 : ℝ) * (1 - 1 / (Secp256k1.n : ℝ)) := by
      field_simp [hn_pos.ne']
    linarith
  · intro ε hεlo hεhi
    have hε0 : 0 ≤ ε := le_trans (by positivity) hεlo
    have h500 : (500 : ℝ) ≤ ε * (shorGateBudget 256 : ℝ) := by
      have hG : (shorGateBudget 256 : ℝ) = 536937216 := by
        exact_mod_cast shor_gate_count_cubic.2.2.1
      rw [hG]
      nlinarith
    have hdec := (shor_gate_noise_exponential_decay Secp256k1.n (shorGateBudget 256) hε0 hεhi k c).2.2 500 h500
    have hinv : 1 / (Secp256k1.n : ℝ) < (1 / 2 : ℝ) ^ 255 := by
      rw [one_div_pow]
      exact one_div_lt_one_div_of_lt (by positivity) hgt255r
    have hsmall : (1 / 2 : ℝ) ^ 500 < (1 / 2 : ℝ) ^ 255 :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by decide : 255 < 500)
    have hhalf : (1 / 2 : ℝ) ^ 255 + (1 / 2 : ℝ) ^ 255 = (1 / 2 : ℝ) ^ 254 := by
      rw [show (255 : ℕ) = 254 + 1 by rfl, pow_succ]
      ring
    exact ⟨hdec.1, by linarith [hdec.2]⟩
  · have hkill := shor_phase_pi_kills_signal Secp256k1.n (by decide : 2 ≤ Secp256k1.n) k c
    obtain ⟨θ, hθpi, _, hθ0⟩ := hkill.1
    have hodd : Odd Secp256k1.n := by
      refine ⟨Secp256k1.n / 2, by decide⟩
    have hbin := (hkill.2 hodd).2
    refine ⟨⟨θ, hθpi, hθ0⟩, ?_⟩
    rw [hbin]
    have hlt1 : ((Secp256k1.n : ℝ) - 1) / (Secp256k1.n : ℝ) ^ 3 < 1 / (Secp256k1.n : ℝ) ^ 2 := by
      have hsq_pos : (0 : ℝ) < (Secp256k1.n : ℝ) ^ 2 := by positivity
      have hcu_pos : (0 : ℝ) < (Secp256k1.n : ℝ) ^ 3 := by positivity
      rw [div_lt_div_iff₀ hcu_pos hsq_pos]
      nlinarith
    have hlt2 : 1 / (Secp256k1.n : ℝ) ^ 2 < 1 / (2 : ℝ) ^ 510 := by
      have hsq : (2 : ℝ) ^ 510 < (Secp256k1.n : ℝ) ^ 2 := by
        rw [show (510 : ℕ) = 255 * 2 by rfl, pow_mul]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) 255]
      exact one_div_lt_one_div_of_lt (by positivity) hsq
    linarith

end Pillar2NoiseKnobs

/-! ## Pillar 3 — Bitcoin `Secp256k1.Subgroup` Apples-to-Apples Classical vs. Quantum Contrast -/

section Pillar3BitcoinContrast

/-- **Exact Curve-Point Coset Bridge on `Secp256k1.Subgroup` (`secp256k1_shor_coset_iff`):**
For any Bitcoin private key `k : ZMod Secp256k1.n` (public key `Q = k • gen`) and measured point
`R = c • gen`, a pair `(a, b)` maps to `R` under Shor's elliptic-curve oracle
`(a, b) ↦ a • gen + b • Q` iff `(a, b)` lies on the secret affine line `a + b * k = c`. -/
theorem secp256k1_shor_coset_iff (k c a b : ZMod Secp256k1.n) :
    a • Secp256k1.gen + b • (k • Secp256k1.gen) = c • Secp256k1.gen ↔ a + b * k = c := by
  rw [smul_smul, ← add_smul]
  exact Secp256k1.smul_gen_bijective.injective.eq_iff

/-- Shor's post-measurement quantum superposition defined directly on Bitcoin's curve points
`Q, R : Secp256k1.Subgroup`: uniform amplitude `1 / √n` over `{(a, b) | a • gen + b • Q = R}`. -/
noncomputable def secp256k1ShorCosetState (Q R : Secp256k1.Subgroup)
    (ab : ZMod Secp256k1.n × ZMod Secp256k1.n) : ℂ :=
  if ab.1 • Secp256k1.gen + ab.2 • Q = R then
    1 / ((Real.sqrt (Secp256k1.n : ℝ) : ℝ) : ℂ)
  else 0

/-- **Direct Curve-Point `QFT_n ⊗ QFT_n` Bridge on Bitcoin's `Secp256k1.Subgroup`
(`secp256k1_qft2D_on_curve_coset`):**
For EVERY Bitcoin public key `Q : Secp256k1.Subgroup` (with exact secret key
`k = Secp256k1.scalarEquiv.symm Q`) and EVERY measured curve point `R : Secp256k1.Subgroup`
(`c = Secp256k1.scalarEquiv.symm R`):
1. `secp256k1ShorCosetState Q R = shorCosetState Secp256k1.n k c`,
2. Applying `QFT_n ⊗ QFT_n` directly to `secp256k1ShorCosetState Q R` yields `shorAmp Secp256k1.n k c`,
3. Every good measurement outcome `uv ∈ shorGoodOutcomes Secp256k1.n k` recovers `Q` directly:
   `(shorExtractKey Secp256k1.n uv) • Secp256k1.gen = Q`,
4. Exact single-shot recovery probability is `(n - 1) / n = 1 - 1 / n > 1 - 2^{-255}`! -/
theorem secp256k1_qft2D_on_curve_coset (Q R : Secp256k1.Subgroup) :
    let k := Secp256k1.scalarEquiv.symm Q
    let c := Secp256k1.scalarEquiv.symm R
    secp256k1ShorCosetState Q R = shorCosetState Secp256k1.n k c ∧
    qft2DApply Secp256k1.n (secp256k1ShorCosetState Q R) = shorAmp Secp256k1.n k c ∧
    (∀ u v : ZMod Secp256k1.n, u ≠ 0 → v = k * u →
      (shorExtractKey Secp256k1.n (u, v)) • Secp256k1.gen = Q) ∧
    (∑ uv ∈ shorGoodOutcomes Secp256k1.n k,
      ‖qft2DApply Secp256k1.n (secp256k1ShorCosetState Q R) uv‖ ^ 2 =
        ((Secp256k1.n : ℝ) - 1) / (Secp256k1.n : ℝ)) ∧
    1 - 1 / (2 : ℝ) ^ 255 < ((Secp256k1.n : ℝ) - 1) / (Secp256k1.n : ℝ) := by
  intro k c
  have hQ : k • Secp256k1.gen = Q := Secp256k1.scalarEquiv.apply_symm_apply Q
  have hR : c • Secp256k1.gen = R := Secp256k1.scalarEquiv.apply_symm_apply R
  have hstate : secp256k1ShorCosetState Q R = shorCosetState Secp256k1.n k c := by
    funext ab
    unfold secp256k1ShorCosetState shorCosetState
    rw [← hQ, ← hR]
    simp only [secp256k1_shor_coset_iff]
  have hqft : qft2DApply Secp256k1.n (secp256k1ShorCosetState Q R) = shorAmp Secp256k1.n k c := by
    funext uv
    rw [hstate, shor_qft2D_eq_shorAmp]
  have hrec := shor_single_shot_recovery_prob Secp256k1.n k c
  have hgt255 : 2 ^ 255 < Secp256k1.n := by decide
  have hgt_real : (2 : ℝ) ^ 255 < (Secp256k1.n : ℝ) := by exact_mod_cast hgt255
  have hprob_gt : 1 - 1 / (2 : ℝ) ^ 255 < ((Secp256k1.n : ℝ) - 1) / (Secp256k1.n : ℝ) := by
    rw [hrec.2.2.2]
    have hinv : 1 / (Secp256k1.n : ℝ) < 1 / (2 : ℝ) ^ 255 :=
      one_div_lt_one_div_of_lt (by positivity) hgt_real
    linarith
  refine ⟨hstate, hqft, ?_, ?_, hprob_gt⟩
  · intro u v hu hvk
    unfold shorExtractKey
    rw [hvk, mul_assoc, mul_inv_cancel₀ hu, mul_one, hQ]
  · simp_rw [hqft]
    exact hrec.2.2.1

/-- **Headline Master Theorem — Bitcoin `Secp256k1.Subgroup` Four-Way Classical vs. Quantum Contrast
(`secp256k1_shor_vs_classical_ai_contrast`):**
Side-by-side certification on Bitcoin's exact prime-order elliptic-curve subgroup `Secp256k1.Subgroup`:
1. **Shor Quantum Radio Tuner (QFT + Wave Cancellation):** for every public key `Q` and measured
   point `R`, all `n² - n` wrong frequencies cancel to exact `0`, single-shot recovery probability
   exceeds `1 - 2^{-255}` (extracting `k` with `k • G = Q`), and total circuit gate count is cubic
   polynomial `shorGateBudget 256 ≤ C_shor * 256 ^ 3` (`< 2 ^ 30` gates)!
2. **Classical AI / Gradient-Descent Radio (`GradientWindingFloor`):** every continuous unit-circle
   path from the flat constant shortcut to Bitcoin's true discrete-log station must climb the
   `2 - √2 > 0.585` loss mountain pass, AND even with **unlimited** unlabeled `secp256k1`
   group-addition checks, any adaptive `CSQ` learner needs `> 2 ^ 191` FP32 queries (`> 2 ^ 127`
   at `τ ≥ 2^{-64}`)!
3. **Classical Blindfolded Generic Attacker (`GenericFloor`):** every generic group algorithm
   solving `Secp256k1` ECDLP with probability `≥ 1 / 2` needs `> 2 ^ 127` group operations!
4. **Quantum Unstructured Search Without QFT Group Periodicity (`QuantumQueryFloor`):** every
   black-box quantum query algorithm solving 256-bit unstructured search (`queryOR (2 ^ 256)`)
   needs `> 2 ^ 122` queries at error `1 / 3` (and `≥ 2 ^ 127` exact)! -/
theorem secp256k1_shor_vs_classical_ai_contrast :
    -- 1. Shor Quantum Radio Tuner on `Secp256k1.Subgroup` (`< 2^30` gates, `> 1 - 2^{-255}` single-shot)
    ((∀ (Q R : Secp256k1.Subgroup),
        let k := Secp256k1.scalarEquiv.symm Q
        (∀ u v : ZMod Secp256k1.n, v ≠ k * u →
          qft2DApply Secp256k1.n (secp256k1ShorCosetState Q R) (u, v) = 0) ∧
        (∀ u v : ZMod Secp256k1.n, u ≠ 0 → v = k * u →
          (shorExtractKey Secp256k1.n (u, v)) • Secp256k1.gen = Q) ∧
        1 - 1 / (2 : ℝ) ^ 255 <
          ∑ uv ∈ shorGoodOutcomes Secp256k1.n k,
            ‖qft2DApply Secp256k1.n (secp256k1ShorCosetState Q R) uv‖ ^ 2) ∧
      shorGateBudget 256 ≤ C_shor * 256 ^ 3 ∧
      shorGateBudget 256 < 2 ^ 30) ∧
    -- 2. Classical AI / Gradient-Descent Radio (`2 - √2 > 0.585` mountain pass & `> 2^191` FP32 `CSQ` wall)
    ((∀ (γ : ℝ → (Secp256k1.Subgroup → ℂ)),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P : Secp256k1.Subgroup, ‖γ t P‖ = 1) →
        γ 0 = secp256k1Station 0 → γ 1 = secp256k1Station 1 →
        ∃ t ∈ Set.Icc (0 : ℝ) 1,
          2 - Real.sqrt 2 ≤ groupEquivLoss (γ t) ∧ (585 : ℝ) / 1000 < groupEquivLoss (γ t)) ∧
      (∀ {q : ℕ} {τ : ℝ},
        ((∃ T : CSQWithGroupLawTree Secp256k1.Subgroup (ZMod Secp256k1.n) q,
            ∀ r : ZMod Secp256k1.n, ∀ O : CSQQuery Secp256k1.Subgroup → ℂ,
              IsValidCSQOracle (secp256k1Station r) τ O →
              T.eval O (groupLawDefect (secp256k1Station r)) = r) ∨
          (∃ T : CSQWithGroupLawTree Secp256k1.Subgroup (Secp256k1.Subgroup → ℂ) q,
            ∀ r : ZMod Secp256k1.n, ∀ O : CSQQuery Secp256k1.Subgroup → ℂ,
              IsValidCSQOracle (secp256k1Station r) τ O →
              normSqL2 (fun P =>
                T.eval O (groupLawDefect (secp256k1Station r)) P - secp256k1Station r P) <
                (1 : ℝ) / 2)) →
        ((1 : ℝ) / (2 : ℝ) ^ 64 ≤ τ → 2 ^ 127 < q) ∧
        ((1 : ℝ) / (2 : ℝ) ^ 32 ≤ τ → 2 ^ 191 < q))) ∧
    -- 3. Classical Blindfolded Generic Attacker (`> 2^127` group operations)
    (∀ (A : OracleComp (genSpec (ZMod Secp256k1.n) groupSig) (ZMod Secp256k1.n))
        (q : ℕ),
      IsQueryBoundP A (fun i => isGroupOp i = true) q →
      (1 : ℝ≥0∞) / 2 ≤
        Pr{let b ← dlogExperiment Secp256k1.gen
            (DLogAdversary.ofGeneric (F := ZMod Secp256k1.n)
              (G := Secp256k1.Subgroup) A)}[b = true] →
      2 ^ 127 < q) ∧
    -- 4. Quantum Unstructured Search Without QFT Periodicity (`> 2^122` at error `1/3`, `≥ 2^127` exact)
    ((∀ {T : ℕ} (A : QuantumQueryAlgo (2 ^ 256) T),
        Computes A (1 / 3) (queryOR (2 ^ 256)) → 2 ^ 122 < T) ∧
      (∀ {T : ℕ} (A : QuantumQueryAlgo (2 ^ 256) T),
        Computes A 0 (queryOR (2 ^ 256)) → 2 ^ 127 ≤ T)) := by
  refine ⟨⟨?_, shor_gate_count_cubic.2.1 256 (by decide), shor_gate_count_cubic.2.2.2.1⟩,
    ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro Q R
    have hbridge := secp256k1_qft2D_on_curve_coset Q R
    dsimp only at hbridge ⊢
    refine ⟨?_, hbridge.2.2.1, ?_⟩
    · intro u v hne
      rw [hbridge.2.1]
      exact ((shor_ecdlp_exact_interference Secp256k1.n (Secp256k1.scalarEquiv.symm Q)
        (Secp256k1.scalarEquiv.symm R)).1 u v hne).1
    · rw [hbridge.2.2.2.1]
      exact hbridge.2.2.2.2
  · intro γ hcont hunit h0 h1
    obtain ⟨t, ht, h1, h2, _⟩ := secp256k1_flat_to_dlog_mountain_pass γ hcont hunit h0 h1
    exact ⟨t, ht, h1, h2⟩
  · intro q τ hsolve
    exact secp256k1_csq_exponential_floor hsolve
  · intro A q hq hprob
    exact secp256k1_generic_half_requires_2pow127 A q hq hprob
  · intro T A hA
    exact secp256k1_unstructured_search_quantum_lower A hA
  · intro T A hA
    exact secp256k1_unstructured_search_exact_quantum_lower A hA

end Pillar3BitcoinContrast

/-! ## Pillar 4 — Classical Compressed Wave-Simulation Sign-Problem Wall & Honest `P vs BQP` Scope -/

section Pillar4SignProblem

/-! ### 4A. Positive Classical Mixtures Cannot Cancel vs. Quantum Negative-Amplitude Cancellation -/

/-- **Theorem 4.1 — No-Destructive-Interference Lemma for Classical Probability Mixtures
(`positive_mixture_cannot_cancel`):**
1. **Classical nonnegative mixtures never cancel:** for any nonnegative weights `w : ι → ℝ`,
   `∑ b, w b = 0 ↔ ∀ b, w b = 0`, and `‖∑ b, (w b : ℂ)‖ = ∑ b, ‖(w b : ℂ)‖` (exact `1`-to-`1`
   ratio, zero cancellation). In particular, any probability distribution (`∑ b, p b = 1`) is
   strictly positive (`0 < ∑ b, p b`).
2. **Shor's QFT destructive cancellation strictly requires negative amplitudes:** for EVERY
   `n ≥ 2` and EVERY off-line frequency `v ≠ k * u`, each term has unit modulus (`∑ b, ‖χ‖ = n > 0`),
   the coherent sum vanishes identically (`‖∑ b, χ‖ = 0`), AND at least one term MUST have strictly
   negative real part (`∃ b : ZMod n, (charStation n (v - k * u) b).re < 0`)! -/
theorem positive_mixture_cannot_cancel :
    (∀ {ι : Type*} [Fintype ι] (w : ι → ℝ), (∀ b, 0 ≤ w b) →
      ((∑ b : ι, w b = 0 ↔ ∀ b : ι, w b = 0) ∧
       ‖∑ b : ι, (w b : ℂ)‖ = ∑ b : ι, ‖(w b : ℂ)‖)) ∧
    (∀ {ι : Type*} [Fintype ι] (p : ι → ℝ), (∀ b, 0 ≤ p b) → ∑ b : ι, p b = 1 →
      0 < ∑ b : ι, p b) ∧
    (∀ (n : ℕ) [NeZero n] (k u v : ZMod n), v ≠ k * u →
      ∑ b : ZMod n, ‖charStation n (v - k * u) b‖ = (n : ℝ) ∧
      ‖∑ b : ZMod n, charStation n (v - k * u) b‖ = 0 ∧
      ∃ b : ZMod n, (charStation n (v - k * u) b).re < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ w hw
    constructor
    · exact ⟨fun h0 b => (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hw x).mp h0 b (Finset.mem_univ b),
        fun hall => Finset.sum_eq_zero fun x _ => hall x⟩
    · rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun b _ => hw b)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw b)]
  · intro ι _ p _ h1
    linarith
  · intro n _ k u v hne
    have hsub : v - k * u ≠ 0 := sub_ne_zero.mpr hne
    have hsumL1 : ∑ b : ZMod n, ‖charStation n (v - k * u) b‖ = (n : ℝ) := by
      simp_rw [norm_charStation, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one]
    have hsum0 : ∑ b : ZMod n, charStation n (v - k * u) b = 0 := by
      rw [charStation_sum]
      simp [hsub]
    refine ⟨hsumL1, by rw [hsum0, norm_zero], ?_⟩
    by_contra hnone
    push Not at hnone
    have hre0 : ∑ b : ZMod n, (charStation n (v - k * u) b).re = 0 := by
      have h := congrArg Complex.re hsum0
      simpa [Complex.re_sum] using h
    have hall0 : ∀ b : ZMod n, (charStation n (v - k * u) b).re = 0 := fun b =>
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hnone x).mp hre0 b (Finset.mem_univ b)
    have h0 := hall0 0
    rw [charStation_zero_right, Complex.one_re] at h0
    norm_num at h0

/-! ### 4B. Row `L¹`-Negativity Blowup (`shor_qft_l1_norm_blowup`) -/

/-- Row `L¹`-norm `∑ v, ‖M u v‖` of a complex transition matrix `M`. -/
noncomputable def rowL1Norm {X Y : Type*} [Fintype Y] (M : Matrix X Y ℂ) (u : X) : ℝ :=
  ∑ v : Y, ‖M u v‖

/-- A real matrix `P` is classical stochastic (Markov) iff all entries are nonnegative and every
row sums to `1`. -/
def IsClassicalStochastic {X Y : Type*} [Fintype Y] (P : Matrix X Y ℝ) : Prop :=
  (∀ u v, 0 ≤ P u v) ∧ (∀ u, ∑ v : Y, P u v = 1)

theorem classical_stochastic_rowL1_eq_one {X Y : Type*} [Fintype Y]
    {P : Matrix X Y ℝ} (hP : IsClassicalStochastic P) (u : X) :
    rowL1Norm (P.map Complex.ofReal) u = 1 := by
  unfold rowL1Norm
  have hterm : ∀ v : Y, ‖(P.map Complex.ofReal) u v‖ = P u v := fun v => by
    simp only [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.1 u v)]
  simp_rw [hterm]
  exact hP.2 u

theorem shor_qft_rowL1_eq_sqrt (n : ℕ) [NeZero n] (u : ZMod n) :
    rowL1Norm (qftMatrix n) u = Real.sqrt (n : ℝ) := by
  unfold rowL1Norm qftMatrix
  have hterm : ∀ v : ZMod n,
      ‖(1 / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) * charStation n u v‖ = 1 / Real.sqrt (n : ℝ) := by
    intro v
    rw [norm_mul, norm_inv_sqrt_complex, norm_charStation, mul_one]
  simp_rw [Matrix.of_apply, hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hsq : Real.sqrt (n : ℝ) ≠ 0 := (sqrt_nat_pos n).ne'
  field_simp [hsq]
  exact (Real.sq_sqrt (Nat.cast_nonneg n)).symm

/-- **Theorem 4.2 — Exponential `QFT_n` `L¹`-Negativity Blowup (`shor_qft_l1_norm_blowup`):**
1. Every classical stochastic / Markov transition matrix has row `L¹`-norm identically **`= 1`**,
2. Every row of `qftMatrix n` has exact `L¹`-norm **`= √n`** (and the 2D `QFT_n ⊗ QFT_n` row
   `L¹`-norm equals **`n`**!),
3. On Bitcoin's `Secp256k1.n`, even ONE 1D `QFT_n` layer has row `L¹`-norm
   `√Secp256k1.n > 2 ^ 127` and squared negativity `(rowL1Norm)² = Secp256k1.n > 2 ^ 255`! -/
theorem shor_qft_l1_norm_blowup :
    (∀ {X Y : Type*} [Fintype Y] {P : Matrix X Y ℝ},
      IsClassicalStochastic P → ∀ u : X, rowL1Norm (P.map Complex.ofReal) u = 1) ∧
    (∀ (n : ℕ) [NeZero n] (u : ZMod n),
      rowL1Norm (qftMatrix n) u = Real.sqrt (n : ℝ) ∧
      (∑ a : ZMod n, ∑ b : ZMod n, ‖qftMatrix n u a * qftMatrix n u b‖) = (n : ℝ)) ∧
    (∀ u : ZMod Secp256k1.n,
      (2 : ℝ) ^ 127 < rowL1Norm (qftMatrix Secp256k1.n) u ∧
      (2 : ℝ) ^ 255 < (rowL1Norm (qftMatrix Secp256k1.n) u) ^ 2) := by
  refine ⟨fun hP u => classical_stochastic_rowL1_eq_one hP u, ?_, ?_⟩
  · intro n _ u
    refine ⟨shor_qft_rowL1_eq_sqrt n u, ?_⟩
    have hprod :
        (∑ a : ZMod n, ∑ b : ZMod n, ‖qftMatrix n u a * qftMatrix n u b‖) =
        (rowL1Norm (qftMatrix n) u) * (rowL1Norm (qftMatrix n) u) := by
      unfold rowL1Norm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => norm_mul _ _
    rw [hprod, shor_qft_rowL1_eq_sqrt, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  · intro u
    rw [shor_qft_rowL1_eq_sqrt, Real.sq_sqrt (Nat.cast_nonneg Secp256k1.n)]
    have h254 : (2 ^ 127) ^ 2 < Secp256k1.n := by decide
    have h255 : 2 ^ 255 < Secp256k1.n := by decide
    have h254r : ((2 : ℝ) ^ 127) ^ 2 < (Secp256k1.n : ℝ) := by exact_mod_cast h254
    have h255r : (2 : ℝ) ^ 255 < (Secp256k1.n : ℝ) := by exact_mod_cast h255
    exact ⟨(Real.lt_sqrt (by positivity)).mpr h254r, h255r⟩

/-! ### 4C. Exact Pashayan–Wallman–Bartlett Quasiprobability Sampling Variance Floor -/

/-- Exact sign function `±1` for Pashayan–Wallman–Bartlett importance sampling (`0 ≤ r ↦ +1`,
`r < 0 ↦ -1`). -/
noncomputable def pwbSign (r : ℝ) : ℝ :=
  if 0 ≤ r then 1 else -1

private theorem pwbSign_mul_abs (r : ℝ) : pwbSign r * |r| = r := by
  unfold pwbSign
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h)]; ring

private theorem pwbSign_sq (r : ℝ) : (pwbSign r) ^ 2 = 1 := by
  unfold pwbSign
  split_ifs <;> norm_num

/-- Total `L¹`-negativity `L = ∑ x, |q x|` of a real quasiprobability weight vector `q : X → ℝ`. -/
def quasiprobL1 {X : Type*} [Fintype X] (q : X → ℝ) : ℝ :=
  ∑ x : X, |q x|

/-- Importance-sampling probability distribution `p(x) = |q(x)| / L` induced by `q`. -/
noncomputable def pwbSampleProb {X : Type*} [Fintype X] (q : X → ℝ) (x : X) : ℝ :=
  |q x| / quasiprobL1 q

/-- Pashayan–Wallman–Bartlett single-sample unbiased estimator `Y(x) = L · sign(q x) · f(x)`. -/
noncomputable def pwbEstimator {X : Type*} [Fintype X] (q f : X → ℝ) (x : X) : ℝ :=
  quasiprobL1 q * pwbSign (q x) * f x

/-- Exact finite-product `N`-sample mean squared error of the PWB Monte-Carlo estimator
`Ȳ_N(ω) = (1 / N) ∑_{t : Fin N} Y(ω t)` against true signed expectation `μ = ∑ x, q x * f x`. -/
noncomputable def pwbSampleMSE {X : Type*} [Fintype X] (q f : X → ℝ) (N : ℕ) : ℝ :=
  let μ : ℝ := ∑ x : X, q x * f x
  ∑ ω : Fin N → X,
    (∏ t : Fin N, pwbSampleProb q (ω t)) *
      (((1 / (N : ℝ)) * ∑ t : Fin N, pwbEstimator q f (ω t)) - μ) ^ 2

private theorem iid_sum_sq_expectation {X : Type*} [Fintype X] (N : ℕ)
    (p Z : X → ℝ) (hp1 : ∑ x : X, p x = 1) (hmean : ∑ x : X, p x * Z x = 0) :
    ∑ ω : Fin N → X, (∏ t : Fin N, p (ω t)) * (∑ t : Fin N, Z (ω t)) ^ 2 =
      (N : ℝ) * ∑ x : X, p x * (Z x) ^ 2 := by
  have hexpand : ∀ ω : Fin N → X,
      (∏ t : Fin N, p (ω t)) * (∑ t : Fin N, Z (ω t)) ^ 2 =
      ∑ r : Fin N, ∑ s : Fin N, (∏ t : Fin N, p (ω t)) * (Z (ω r) * Z (ω s)) := by
    intro ω
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap :
      (∑ r : Fin N, ∑ ω : Fin N → X, ∑ s : Fin N,
        (∏ t : Fin N, p (ω t)) * (Z (ω r) * Z (ω s))) =
      ∑ r : Fin N, ∑ s : Fin N, ∑ ω : Fin N → X,
        (∏ t : Fin N, p (ω t)) * (Z (ω r) * Z (ω s)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have hpair : ∀ r s : Fin N,
      (∑ ω : Fin N → X, (∏ t : Fin N, p (ω t)) * (Z (ω r) * Z (ω s))) =
      if r = s then ∑ x : X, p x * (Z x) ^ 2 else 0 := by
    intro r s
    by_cases hrs : r = s
    · subst hrs
      have hprod_eq : ∀ ω : Fin N → X,
          (∏ t : Fin N, p (ω t)) * (Z (ω r) * Z (ω r)) =
          ∏ t : Fin N, (if t = r then p (ω t) * (Z (ω t)) ^ 2 else p (ω t)) := by
        intro ω
        rw [← Finset.mul_prod_erase Finset.univ (fun t => p (ω t)) (Finset.mem_univ r),
          ← Finset.mul_prod_erase Finset.univ
            (fun t => if t = r then p (ω t) * (Z (ω t)) ^ 2 else p (ω t)) (Finset.mem_univ r)]
        simp only [↓reduceIte]
        have herase :
            ∏ t ∈ Finset.univ.erase r, (if t = r then p (ω t) * (Z (ω t)) ^ 2 else p (ω t)) =
            ∏ t ∈ Finset.univ.erase r, p (ω t) :=
          Finset.prod_congr rfl fun t ht => by simp [(Finset.mem_erase.mp ht).1]
        rw [herase]
        ring
      simp only [hprod_eq, ↓reduceIte]
      rw [← Fintype.prod_sum (fun t x => if t = r then p x * (Z x) ^ 2 else p x)]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun t => ∑ x : X, if t = r then p x * (Z x) ^ 2 else p x) (Finset.mem_univ r)]
      simp only [↓reduceIte]
      have hrest :
          ∏ t ∈ Finset.univ.erase r, (∑ x : X, if t = r then p x * (Z x) ^ 2 else p x) = 1 :=
        Finset.prod_eq_one fun t ht => by
          have hne : t ≠ r := (Finset.mem_erase.mp ht).1
          simp [hne, hp1]
      rw [hrest, mul_one]
    · simp only [hrs, ↓reduceIte]
      have hprod_eq : ∀ ω : Fin N → X,
          (∏ t : Fin N, p (ω t)) * (Z (ω r) * Z (ω s)) =
          ∏ t : Fin N,
            (if t = r then p (ω t) * Z (ω t) else if t = s then p (ω t) * Z (ω t) else p (ω t)) := by
        intro ω
        have hs_mem : s ∈ Finset.univ.erase r :=
          Finset.mem_erase.mpr ⟨Ne.symm hrs, Finset.mem_univ s⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun t => p (ω t)) (Finset.mem_univ r),
          ← Finset.mul_prod_erase (Finset.univ.erase r) (fun t => p (ω t)) hs_mem,
          ← Finset.mul_prod_erase Finset.univ
            (fun t => if t = r then p (ω t) * Z (ω t)
              else if t = s then p (ω t) * Z (ω t) else p (ω t)) (Finset.mem_univ r),
          ← Finset.mul_prod_erase (Finset.univ.erase r)
            (fun t => if t = r then p (ω t) * Z (ω t)
              else if t = s then p (ω t) * Z (ω t) else p (ω t)) hs_mem]
        simp only [↓reduceIte, Ne.symm hrs]
        have herase :
            ∏ t ∈ (Finset.univ.erase r).erase s,
              (if t = r then p (ω t) * Z (ω t)
               else if t = s then p (ω t) * Z (ω t) else p (ω t)) =
            ∏ t ∈ (Finset.univ.erase r).erase s, p (ω t) :=
          Finset.prod_congr rfl fun t ht => by
            have hts : t ≠ s := (Finset.mem_erase.mp ht).1
            have htr : t ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            simp [htr, hts]
        rw [herase]
        ring
      simp_rw [hprod_eq]
      rw [← Fintype.prod_sum (fun t x =>
        if t = r then p x * Z x else if t = s then p x * Z x else p x)]
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      simp [hmean]
  simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Theorem 4.3 — Pashayan–Wallman–Bartlett Quasiprobability Sampling Variance Floor
(`quasiprob_monte_carlo_variance_floor`):**
For ANY finite quasiprobability vector `q : X → ℝ` with `L = quasiprobL1 q > 0`, ANY unit-modulus
observable `f : X → ℝ` (`∀ x, (f x)² = 1`), and ANY `N ≥ 1` i.i.d. importance samples:
1. **Unbiasedness:** `∑ x, pwbSampleProb q x * pwbEstimator q f x = ∑ x, q x * f x`,
2. **Exact single-sample variance:** `Var(Y) = L² - μ²`,
3. **Exact `N`-sample MSE scaling:** `pwbSampleMSE q f N = (L² - μ²) / N`,
4. **Exact sample-complexity floor:** achieving `pwbSampleMSE q f N ≤ ε²` (`ε > 0`) unconditionally
   requires `(L² - μ²) / ε² ≤ N` (so at `L = √Secp256k1.n`, `|μ| ≤ 1`, and `ε ≤ 1`,
   `2 ^ 254 < N` classical Monte-Carlo samples for EVEN ONE `QFT_n` layer!). -/
theorem quasiprob_monte_carlo_variance_floor {X : Type*} [Fintype X]
    (q f : X → ℝ) (hL : 0 < quasiprobL1 q) (hf : ∀ x : X, (f x) ^ 2 = 1)
    {N : ℕ} (hN : 1 ≤ N) :
    let L := quasiprobL1 q
    let μ := ∑ x : X, q x * f x
    (∑ x : X, pwbSampleProb q x = 1) ∧
    (∑ x : X, pwbSampleProb q x * pwbEstimator q f x = μ) ∧
    (∑ x : X, pwbSampleProb q x * (pwbEstimator q f x - μ) ^ 2 = L ^ 2 - μ ^ 2) ∧
    pwbSampleMSE q f N = (L ^ 2 - μ ^ 2) / (N : ℝ) ∧
    (∀ {ε : ℝ}, 0 < ε → pwbSampleMSE q f N ≤ ε ^ 2 →
      (L ^ 2 - μ ^ 2) / ε ^ 2 ≤ (N : ℝ)) := by
  intro L μ
  have hLne : L ≠ 0 := hL.ne'
  have hp1 : ∑ x : X, pwbSampleProb q x = 1 := by
    unfold pwbSampleProb
    rw [← Finset.sum_div]
    exact div_self hLne
  have hunb : ∑ x : X, pwbSampleProb q x * pwbEstimator q f x = μ := by
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold pwbSampleProb pwbEstimator
    have hmul : |q x| / L * (L * pwbSign (q x) * f x) = (pwbSign (q x) * |q x|) * f x := by
      field_simp [hLne]
    rw [hmul, pwbSign_mul_abs]
  have hvar : ∑ x : X, pwbSampleProb q x * (pwbEstimator q f x - μ) ^ 2 = L ^ 2 - μ ^ 2 := by
    have hexp : ∀ x : X,
        pwbSampleProb q x * (pwbEstimator q f x - μ) ^ 2 =
        pwbSampleProb q x * (pwbEstimator q f x) ^ 2 -
          2 * μ * (pwbSampleProb q x * pwbEstimator q f x) +
          μ ^ 2 * pwbSampleProb q x := fun x => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hunb, hp1]
    have hsecond : ∑ x : X, pwbSampleProb q x * (pwbEstimator q f x) ^ 2 = L ^ 2 := by
      have hterm : ∀ x : X, pwbSampleProb q x * (pwbEstimator q f x) ^ 2 = L ^ 2 * pwbSampleProb q x := by
        intro x
        unfold pwbEstimator
        have hsq : (L * pwbSign (q x) * f x) ^ 2 = L ^ 2 * (pwbSign (q x)) ^ 2 * (f x) ^ 2 := by ring
        rw [hsq, pwbSign_sq, hf x]
        ring
      simp_rw [hterm, ← Finset.mul_sum, hp1, mul_one]
    rw [hsecond]
    ring
  have hmean0 : ∑ x : X, pwbSampleProb q x * (pwbEstimator q f x - μ) = 0 := by
    have hrew : ∀ x : X,
        pwbSampleProb q x * (pwbEstimator q f x - μ) =
        pwbSampleProb q x * pwbEstimator q f x - μ * pwbSampleProb q x := fun x => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hunb, hp1, mul_one, sub_self]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmse : pwbSampleMSE q f N = (L ^ 2 - μ ^ 2) / (N : ℝ) := by
    unfold pwbSampleMSE
    dsimp only
    have hdiff : ∀ ω : Fin N → X,
        ((1 / (N : ℝ)) * ∑ t : Fin N, pwbEstimator q f (ω t) - μ) ^ 2 =
        (1 / (N : ℝ) ^ 2) * (∑ t : Fin N, (pwbEstimator q f (ω t) - μ)) ^ 2 := by
      intro ω
      have hsum_sub :
          (∑ t : Fin N, (pwbEstimator q f (ω t) - μ)) =
          (∑ t : Fin N, pwbEstimator q f (ω t)) - (N : ℝ) * μ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hsum_sub]
      field_simp [hNpos.ne']
    have hrew : ∀ ω : Fin N → X,
        (∏ t : Fin N, pwbSampleProb q (ω t)) *
          ((1 / (N : ℝ)) * ∑ t : Fin N, pwbEstimator q f (ω t) - μ) ^ 2 =
        (1 / (N : ℝ) ^ 2) *
          ((∏ t : Fin N, pwbSampleProb q (ω t)) *
            (∑ t : Fin N, (pwbEstimator q f (ω t) - μ)) ^ 2) := fun ω => by
      rw [hdiff ω]; ring
    change ∑ ω : Fin N → X,
        (∏ t : Fin N, pwbSampleProb q (ω t)) *
          ((1 / (N : ℝ)) * ∑ t : Fin N, pwbEstimator q f (ω t) - μ) ^ 2 = _
    simp_rw [hrew, ← Finset.mul_sum]
    rw [iid_sum_sq_expectation N (pwbSampleProb q) (fun x => pwbEstimator q f x - μ) hp1 hmean0,
      hvar]
    field_simp [hNpos.ne']
  refine ⟨hp1, hunb, hvar, hmse, ?_⟩
  intro ε hε hle
  rw [hmse, div_le_iff₀ hNpos] at hle
  rw [div_le_iff₀ (pow_pos hε 2)]
  linarith

/-! ### 4D. Compound Shadow-Dimension Bridge & Honest `P vs BQP` Complexity Scope -/

/-- **Theorem 4.4 — Bitcoin Classical-vs.-Quantum Shadow & Sign-Problem Bridge
(`secp256k1_classical_vs_quantum_shadow_bridge`):**
Compounds Pillar 4's sign-problem wall directly with `ShadowDimensionFloor`:
1. **Exponential classical LP vs. linear quantum interference shadow separation:** on `udisjSlack b`,
   quantum PSD shadow rank is linear (`psdRank ≤ b + 1`) while classical nonnegative LP shadow rank
   is exponential (`(3 / 2)^b ≤ nonnegRank`), instantiated at `b = 256` (`psdRank ≤ 257` vs.
   `2 ^ 149 < nonnegRank`),
2. **Bitcoin `secp256k1` unconditional classical LP shadow wall (`ShadowDimensionFloor`):**
   `2 ^ 127 ≤ nonnegRank secpSplitInnerProdZeroOne` AND `2 ^ 254 ≤ nonnegRank secpSplitInnerProdZeroOne`
   (and for ANY nonnegative slack matrix matching `secpSplitInnerProd` support,
   `2 ^ 127 ≤ r ∧ 2 ^ 254 ≤ r`),
3. **Bitcoin `secp256k1` `QFT_n` `L¹`-negativity & PWB sign-problem sample wall:**
   every row of `qftMatrix Secp256k1.n` has `L¹`-norm `√Secp256k1.n > 2 ^ 127` (vs. `1` for every
   classical stochastic matrix), and any PWB quasiprobability Monte-Carlo simulator with negativity
   `L = √Secp256k1.n` and target `|μ| ≤ 1` achieving MSE `≤ 1` requires **`2 ^ 254 < N`** classical
   samples! -/
theorem secp256k1_classical_vs_quantum_shadow_bridge :
    -- 1. Exponential classical `nonnegRank` vs. linear quantum `psdRank` separation (`ShadowDimensionFloor`)
    ((∀ b : ℕ, psdRank (udisjSlack b) ≤ b + 1 ∧
        ((3 : ℝ) / 2) ^ b ≤ (nonnegRank (udisjSlack b) : ℝ)) ∧
      psdRank (udisjSlack 256) ≤ 257 ∧
      2 ^ 149 < nonnegRank (udisjSlack 256)) ∧
    -- 2. Bitcoin `secp256k1` classical LP shadow dimension wall (`≥ 2^127` & `≥ 2^254`)
    (2 ^ 127 ≤ nonnegRank secpSplitInnerProdZeroOne ∧
      2 ^ 254 ≤ nonnegRank secpSplitInnerProdZeroOne ∧
      (∀ (r : ℕ) (M : Matrix ShortKeys ShortKeys ℝ),
        (∀ P Q, secpSplitInnerProd P Q = true ↔ 0 < M P Q) →
        HasNonnegFact r M → 2 ^ 127 ≤ r ∧ 2 ^ 254 ≤ r)) ∧
    -- 3. Bitcoin `secp256k1` `QFT_n` `L¹`-negativity (`> 2^127`) & PWB sign-problem wall (`> 2^254` samples)
    ((∀ u : ZMod Secp256k1.n,
        (2 : ℝ) ^ 127 < rowL1Norm (qftMatrix Secp256k1.n) u ∧
        (2 : ℝ) ^ 255 < (rowL1Norm (qftMatrix Secp256k1.n) u) ^ 2) ∧
      (∀ {X : Type*} [Fintype X] (q f : X → ℝ) {N : ℕ},
        1 ≤ N →
        quasiprobL1 q = Real.sqrt (Secp256k1.n : ℝ) →
        (∀ x : X, (f x) ^ 2 = 1) →
        |∑ x : X, q x * f x| ≤ 1 →
        pwbSampleMSE q f N ≤ 1 →
        2 ^ 254 < N)) := by
  have hudisj256 : 2 ^ 149 < nonnegRank (udisjSlack 256) := by
    have h := (udisj_exponential_nonneg_vs_linear_psd_separation 256).2.2.1
    have hpow : 2 ^ 149 * 2 ^ 256 < 3 ^ 256 := by decide
    by_contra hle
    push Not at hle
    have hmul : nonnegRank (udisjSlack 256) * 2 ^ 256 ≤ 2 ^ 149 * 2 ^ 256 :=
      Nat.mul_le_mul_right (2 ^ 256) hle
    omega
  refine ⟨⟨fun b => ⟨(udisj_exponential_nonneg_vs_linear_psd_separation b).1,
        (udisj_exponential_nonneg_vs_linear_psd_separation b).2.2.2⟩,
      (udisj_exponential_nonneg_vs_linear_psd_separation 256).1, hudisj256⟩,
    ⟨secp256k1_lp_shadow_dimension_ge_2_pow_126.2.2.1,
      secp256k1_lp_shadow_dimension_ge_2_pow_126.2.2.2,
      fun r M hsupp hN => secp256k1_lp_shadow_dimension_ge_2_pow_127 hsupp hN⟩,
    ⟨shor_qft_l1_norm_blowup.{0, 0}.2.2, ?_⟩⟩
  intro X _ q f N hN hL hf hμ hmse
  have hLpos : 0 < quasiprobL1 q := by
    rw [hL]
    exact sqrt_nat_pos Secp256k1.n
  have hfl := (quasiprob_monte_carlo_variance_floor q f hLpos hf hN).2.2.2.2
    (ε := 1) one_pos (by simpa using hmse)
  rw [hL, one_pow, div_one, Real.sq_sqrt (Nat.cast_nonneg Secp256k1.n)] at hfl
  have hμsq : (∑ x : X, q x * f x) ^ 2 ≤ 1 := by
    have h1 := abs_le.mp hμ
    nlinarith
  have h254 : 2 ^ 254 + 1 < Secp256k1.n := by decide
  have h254r : ((2 ^ 254 : ℕ) : ℝ) + 1 < (Secp256k1.n : ℝ) := by
    exact_mod_cast h254
  have hNreal : ((2 ^ 254 : ℕ) : ℝ) < (N : ℝ) := by linarith
  exact_mod_cast hNreal

/-- **Theorem 4.5 — Honest `P vs BQP` Complexity-Boundary Witness
(`shor_sign_problem_honest_scope_witness`):**
Transparency check matching `GradientWindingFloor.anomalous_secp256k1_field_same_csq_barrier`:
on the anomalous additive group `(ZMod Secp256k1.p, +)` (`p = 2^256 - 2^32 - 977`):
1. `qftMatrix Secp256k1.p` STILL exhibits the EXACT SAME exponential `L¹`-negativity
   `√Secp256k1.p > 2 ^ 127` (`L² = Secp256k1.p > 2 ^ 255`) and exact `> 2 ^ 254` PWB
   quasiprobability sample wall,
2. YET a classical non-quasiprobability algebraic algorithm solves discrete log on
   `(ZMod Secp256k1.p, +)` in ONE division (`∀ g ≠ 0, ∀ k, (k.val • g) * g⁻¹ = k`)!

This formally delineates the exact scientific boundary: `L¹`-negativity and nonnegative LP shadow
walls unconditionally obstruct classical positive-mixture / quasiprobability wave-simulators and
LP extended formulations, while ruling out ALL arbitrary non-quasiprobability classical algorithms
for `Secp256k1` ECDLP (and resolving `P vs BQP`) remains an open frontier. -/
theorem shor_sign_problem_honest_scope_witness :
    (∀ u : ZMod Secp256k1.p,
      (2 : ℝ) ^ 127 < rowL1Norm (qftMatrix Secp256k1.p) u ∧
      (2 : ℝ) ^ 255 < (rowL1Norm (qftMatrix Secp256k1.p) u) ^ 2) ∧
    (∀ {X : Type*} [Fintype X] (q f : X → ℝ) {N : ℕ},
      1 ≤ N →
      quasiprobL1 q = Real.sqrt (Secp256k1.p : ℝ) →
      (∀ x : X, (f x) ^ 2 = 1) →
      |∑ x : X, q x * f x| ≤ 1 →
      pwbSampleMSE q f N ≤ 1 →
      2 ^ 254 < N) ∧
    (∀ g : ZMod Secp256k1.p, g ≠ 0 → ∀ k : ZMod Secp256k1.p, (k.val • g) * g⁻¹ = k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    rw [shor_qft_rowL1_eq_sqrt, Real.sq_sqrt (Nat.cast_nonneg Secp256k1.p)]
    have h254 : (2 ^ 127) ^ 2 < Secp256k1.p := by decide
    have h255 : 2 ^ 255 < Secp256k1.p := by decide
    have h254r : ((2 : ℝ) ^ 127) ^ 2 < (Secp256k1.p : ℝ) := by exact_mod_cast h254
    have h255r : (2 : ℝ) ^ 255 < (Secp256k1.p : ℝ) := by exact_mod_cast h255
    exact ⟨(Real.lt_sqrt (by positivity)).mpr h254r, h255r⟩
  · intro X _ q f N hN hL hf hμ hmse
    have hLpos : 0 < quasiprobL1 q := by
      rw [hL]
      exact sqrt_nat_pos Secp256k1.p
    have hfl := (quasiprob_monte_carlo_variance_floor q f hLpos hf hN).2.2.2.2
      (ε := 1) one_pos (by simpa using hmse)
    rw [hL, one_pow, div_one, Real.sq_sqrt (Nat.cast_nonneg Secp256k1.p)] at hfl
    have hμsq : (∑ x : X, q x * f x) ^ 2 ≤ 1 := by
      have h1 := abs_le.mp hμ
      nlinarith
    have h254 : 2 ^ 254 + 1 < Secp256k1.p := by decide
    have h254r : ((2 ^ 254 : ℕ) : ℝ) + 1 < (Secp256k1.p : ℝ) := by
      exact_mod_cast h254
    have hNreal : ((2 ^ 254 : ℕ) : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast hNreal
  · exact anomalous_secp256k1_field_same_csq_barrier.1

end Pillar4SignProblem

end RhoFloor.ShorQFTContrastFloor
