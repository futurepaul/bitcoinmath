import Mathlib

/-!
# Round 67L-W · Seam 66W: Deterministic Digit Decoding & Walsh-Free Nuclear-Norm Degree Induction

Formalization of Seam 66W (Target A and Target B):
* Section 1 (`Resampling`): Exact two-slot resampling second-moment expansion `(1)` for arbitrary
  unequal list lengths and draw counts `(b₁, b₂)`, unequal-draw asymmetry witness, and the
  rectangular-thinning collision obstruction.
* Section 2 (`ObstructionBank`): The `65F` STOP obstruction bank `(2)` (`x_i`, `k_i = (1-x_i)(1-z)`,
  `b`) for all `m ≥ 1, l ≥ 1` — LTF realization, pairwise distinctness and nonconstancy, full affine
  independence over `ℝ`, exact tie and strict-reject masses `(1 - 2^{-l}) / 2`, rectangular
  collision retention, and exact `z`-conditioned affinity for arbitrary top weights.
* Section 3 (`DigitDecoder`): Signed-digit downward-broken residue-class decoder with two-sided
  saturation, variational optimality, pointwise error certificate `(6)` with midpoint sharpness,
  global union and `L²` certificate `(5)`, Opus-5.5 `P3-1` `1 / Q²` divisibility tightening with
  digit-cancellation witness, adaptive-cutoff and pair-CAPP transfer, exact carry/packing bounds
  at `±M` extremes, and the Loop 3 pair alternating-sum gap lemma.
* Section 4 (`NuclearNorm`): Actual spectral nuclear norm via Hermitian eigenvalues of `M Mᵀ`,
  Von Neumann trace duality, dual-witness attainment, triangle inequality, homogeneity, rank-1 and
  complex rank-1 real-part bounds, scaled-projection norm, and general pinched-block inequality.
* Section 5 (`CoupledLetters`): Coupled-letter block algebra (`AAᵀ = s I_r`), exact pinched-block
  nuclear norm `|p_S| t_d^{|S|}`, and Equation `(10)`: `∑_S |p_S| t_d^{|S|} ≤ ‖M‖_*` for `d ≥ 2`.
* Section 6 (`DegreeInduction`): Exact degree induction `(11)` for all `d ≥ 2` with `AND_k`
  sharpness, dyadic denominator integrality, Fourier support bound, and exact integer-power decay
  certificate (`((1 + t_d)/2)^242 ≥ 2^(13d)`, `log₂((1 + t_d)/2)/d ≥ 13/242 > 0.0537`).
* Section 7 (`TagRecoveryAndMargin`): Physical `HasAtomCost` and `HasAtomCost.nuclearNorm_rect_le`,
  Equation `(12)` tag projection and translation recovery, Equation `(13b)` real-weight tag
  autocorrelation, and Equation `(13a)` one-sided margin truncation and low-energy pruning.
* Section 8 (`BiasedCouplingAndRank`): Biased orthonormal basis `ψ_S`, freeze-and-`a`-color noise
  coupling, spectral disagreement identity, explicit `AvgSensitivityPTFBound` Prop reduction to
  Equation `(13)` degree tail, and simultaneous all-splits rank-`2J` Maurey sampling approximant.
-/

noncomputable section

namespace RhoFloor.Round67L.Lane66W

open Finset BigOperators

/-! ## Section 1 · Exact Two-Slot Resampling Expansion `(1)` & Thinning Obstruction -/

section Resampling

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Uniform slot expectation over a finite type. -/
def uavg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x : α, f x) / (Fintype.card α : ℝ)

lemma uavg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uavg (fun _ : α => c) = c := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [uavg, hc]

lemma uavg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    uavg (fun x => f x + g x) = uavg f + uavg g := by
  simp [uavg, Finset.sum_add_distrib, add_div]

lemma uavg_smul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uavg (fun x => c * f x) = c * uavg f := by
  simp [uavg, ← Finset.mul_sum, mul_div_assoc]

lemma uavg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    uavg f ≤ uavg g := by
  unfold uavg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma uavg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ uavg f := by
  unfold uavg
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

lemma uavg_sum {α γ : Type*} [Fintype α] [Fintype γ] (F : γ → α → ℝ) :
    uavg (fun x : α => ∑ i : γ, F i x) = ∑ i : γ, uavg (fun x : α => F i x) := by
  unfold uavg
  rw [Finset.sum_comm, Finset.sum_div]

lemma uavg_finset_sum {α γ : Type*} [Fintype α] (s : Finset γ) (F : γ → α → ℝ) :
    uavg (fun x : α => ∑ i ∈ s, F i x) = ∑ i ∈ s, uavg (fun x : α => F i x) := by
  unfold uavg
  rw [Finset.sum_comm, Finset.sum_div]

lemma uavg_swap {α β : Type*} [Fintype α] [Fintype β] (G : α → β → ℝ) :
    uavg (fun x : α => uavg (fun y : β => G x y)) =
      uavg (fun y : β => uavg (fun x : α => G x y)) := by
  unfold uavg
  simp_rw [← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

/-- Row average `E₂ K` at fixed left element `x`. -/
def slotE2 (K : ι → κ → ℝ) (x : ι) : ℝ := uavg (fun y : κ => K x y)

/-- Column average `E₁ K` at fixed right element `y`. -/
def slotE1 (K : ι → κ → ℝ) (y : κ) : ℝ := uavg (fun x : ι => K x y)

/-- Full rectangular mean `E₁ E₂ K`. -/
def slotE12 (K : ι → κ → ℝ) : ℝ := uavg (fun x : ι => slotE2 K x)

/-- Empirical Cartesian average `A(u, v)` of `b₁` draws from `ι` and `b₂` draws from `κ`. -/
def resampleAvg (b₁ b₂ : ℕ) (K : ι → κ → ℝ) (u : Fin b₁ → ι) (v : Fin b₂ → κ) : ℝ :=
  (∑ r : Fin b₁, ∑ s : Fin b₂, K (u r) (v s)) / ((b₁ : ℝ) * (b₂ : ℝ))

/-- Averaging a function of a single draw `u r` over all `u : Fin b → α` equals `uavg f`. -/
lemma sum_eval_pi_eq {α : Type*} [Fintype α] [Nonempty α] (b : ℕ) (r : Fin b) (f : α → ℝ) :
    (∑ u : Fin b → α, f (u r)) = ((Fintype.card α : ℝ) ^ (b - 1)) * (∑ x : α, f x) := by
  classical
  have h1 : ∀ x : α,
      (∑ u : Fin b → α, if u r = x then f (u r) else 0) =
        ((Fintype.card α : ℝ) ^ (b - 1)) * f x := by
    intro x
    have hrewrite :
        (∑ u : Fin b → α, if u r = x then f (u r) else 0) =
          (∑ u ∈ Finset.univ.filter (fun u : Fin b → α => u r = x), f x) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ => by by_cases hu : u r = x <;> simp [hu]
    rw [hrewrite, Finset.sum_const, nsmul_eq_mul]
    congr 1
    let e : {u : Fin b → α // u r = x} ≃ ({j : Fin b // j ≠ r} → α) :=
      { toFun := fun u j => u.1 j.1
        invFun := fun g => ⟨fun j => if h : j = r then x else g ⟨j, h⟩, by simp⟩
        left_inv := fun u => by
          ext j
          by_cases h : j = r
          · subst h; simp [u.2]
          · simp [h]
        right_inv := fun g => by
          ext j
          simp [j.2] }
    have hcard_sub : Fintype.card {j : Fin b // j ≠ r} = b - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hcard : (Finset.univ.filter (fun u : Fin b → α => u r = x)).card =
        Fintype.card α ^ (b - 1) := by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, hcard_sub]
    exact_mod_cast hcard
  calc
    (∑ u : Fin b → α, f (u r))
        = ∑ u : Fin b → α, ∑ x : α, if u r = x then f (u r) else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp
    _ = ∑ x : α, ∑ u : Fin b → α, if u r = x then f (u r) else 0 := Finset.sum_comm
    _ = ∑ x : α, ((Fintype.card α : ℝ) ^ (b - 1)) * f x := Finset.sum_congr rfl fun x _ => h1 x
    _ = ((Fintype.card α : ℝ) ^ (b - 1)) * ∑ x : α, f x := by rw [← Finset.mul_sum]

/-- Averaging a two-coordinate function `g (u r₁) (u r₂)` at distinct draw indices `r₁ ≠ r₂`. -/
lemma sum_eval_pi_pair_ne {α : Type*} [Fintype α] [Nonempty α] (b : ℕ)
    {r₁ r₂ : Fin b} (hne : r₁ ≠ r₂) (g : α → α → ℝ) :
    (∑ u : Fin b → α, g (u r₁) (u r₂)) =
      ((Fintype.card α : ℝ) ^ (b - 2)) * (∑ x : α, ∑ y : α, g x y) := by
  classical
  have h1 : ∀ x y : α,
      (∑ u : Fin b → α, if u r₁ = x ∧ u r₂ = y then g (u r₁) (u r₂) else 0) =
        ((Fintype.card α : ℝ) ^ (b - 2)) * g x y := by
    intro x y
    have hrewrite :
        (∑ u : Fin b → α, if u r₁ = x ∧ u r₂ = y then g (u r₁) (u r₂) else 0) =
          (∑ u ∈ Finset.univ.filter (fun u : Fin b → α => u r₁ = x ∧ u r₂ = y), g x y) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u r₁ = x ∧ u r₂ = y
      · simp [hu.1, hu.2]
      · simp [hu]
    rw [hrewrite, Finset.sum_const, nsmul_eq_mul]
    congr 1
    let e : {u : Fin b → α // u r₁ = x ∧ u r₂ = y} ≃ ({j : Fin b // j ≠ r₁ ∧ j ≠ r₂} → α) :=
      { toFun := fun u j => u.1 j.1
        invFun := fun h =>
          ⟨fun j => if h1 : j = r₁ then x else if h2 : j = r₂ then y else h ⟨j, h1, h2⟩,
            by simp [hne.symm]⟩
        left_inv := fun u => by
          ext j
          by_cases h1 : j = r₁
          · subst h1; simp [u.2.1]
          · by_cases h2 : j = r₂
            · subst h2; simp [h1, u.2.2]
            · simp [h1, h2]
        right_inv := fun h => by
          ext j
          simp [j.2.1, j.2.2] }
    have hcard_sub : Fintype.card {j : Fin b // j ≠ r₁ ∧ j ≠ r₂} = b - 2 := by
      have hset : (Finset.univ.filter (fun j : Fin b => j ≠ r₁ ∧ j ≠ r₂)) =
          Finset.univ \ ({r₁, r₂} : Finset (Fin b)) := by
        ext j
        simp
      rw [Fintype.card_subtype, hset, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, Finset.card_pair hne]
    have hcard : (Finset.univ.filter (fun u : Fin b → α => u r₁ = x ∧ u r₂ = y)).card =
        Fintype.card α ^ (b - 2) := by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, hcard_sub]
    exact_mod_cast hcard
  calc
    (∑ u : Fin b → α, g (u r₁) (u r₂))
        = ∑ u : Fin b → α, ∑ x : α, ∑ y : α,
            if u r₁ = x ∧ u r₂ = y then g (u r₁) (u r₂) else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [ite_and]
    _ = ∑ x : α, ∑ u : Fin b → α, ∑ y : α,
          if u r₁ = x ∧ u r₂ = y then g (u r₁) (u r₂) else 0 := Finset.sum_comm
    _ = ∑ x : α, ∑ y : α, ∑ u : Fin b → α,
          if u r₁ = x ∧ u r₂ = y then g (u r₁) (u r₂) else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : α, ∑ y : α, ((Fintype.card α : ℝ) ^ (b - 2)) * g x y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h1 x y
    _ = ((Fintype.card α : ℝ) ^ (b - 2)) * ∑ x : α, ∑ y : α, g x y := by
          simp_rw [← Finset.mul_sum]

/-- Uniform average of `f (u r)` over `u : Fin b → α` equals `uavg f`. -/
lemma uavg_eval_pi {α : Type*} [Fintype α] [Nonempty α] {b : ℕ} (r : Fin b) (f : α → ℝ) :
    uavg (fun u : Fin b → α => f (u r)) = uavg f := by
  have hb : 1 ≤ b := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos r).ne')
  have ha : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold uavg
  rw [sum_eval_pi_eq b r f, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hpow : (Fintype.card α : ℝ) ^ b = (Fintype.card α : ℝ) ^ (b - 1) * (Fintype.card α : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  rw [hpow]
  field_simp

/-- Uniform average of `g (u r₁) (u r₂)` at distinct `r₁ ≠ r₂` equals the product average. -/
lemma uavg_eval_pi_pair_ne {α : Type*} [Fintype α] [Nonempty α] {b : ℕ}
    {r₁ r₂ : Fin b} (hne : r₁ ≠ r₂) (g : α → α → ℝ) :
    uavg (fun u : Fin b → α => g (u r₁) (u r₂)) =
      uavg (fun x : α => uavg (fun y : α => g x y)) := by
  have hb : 2 ≤ b := by
    by_contra hlt
    have hb1 : b ≤ 1 := by omega
    have : r₁ = r₂ := Fin.ext (by omega)
    exact hne this
  have ha : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold uavg
  rw [sum_eval_pi_pair_ne b hne g, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hpow : (Fintype.card α : ℝ) ^ b =
      (Fintype.card α : ℝ) ^ (b - 2) * (Fintype.card α : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  rw [hpow]
  simp only [← Finset.sum_div]
  field_simp

/-- First moment of the two-slot Cartesian resample average equals `E₁ E₂ K`. -/
theorem resampleAvg_first_moment [Nonempty ι] [Nonempty κ]
    {b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (K : ι → κ → ℝ) :
    uavg (fun p : (Fin b₁ → ι) × (Fin b₂ → κ) => resampleAvg b₁ b₂ K p.1 p.2) =
      slotE12 K := by
  have hb₁' : (b₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.ne'
  have hb₂' : (b₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
  have hcard : (Fintype.card ((Fin b₁ → ι) × (Fin b₂ → κ)) : ℝ) =
      (Fintype.card (Fin b₁ → ι) : ℝ) * (Fintype.card (Fin b₂ → κ) : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  have hsum :
      (∑ p : (Fin b₁ → ι) × (Fin b₂ → κ), resampleAvg b₁ b₂ K p.1 p.2) =
        ((Fintype.card (Fin b₁ → ι) : ℝ) * (Fintype.card (Fin b₂ → κ) : ℝ)) * slotE12 K := by
    rw [Fintype.sum_prod_type]
    simp only [resampleAvg, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner :
        (∑ r : Fin b₁, ∑ u : Fin b₁ → ι, ∑ v : Fin b₂ → κ, ∑ s : Fin b₂, K (u r) (v s)) =
          ((b₁ : ℝ) * (b₂ : ℝ)) *
            ((Fintype.card (Fin b₁ → ι) : ℝ) * (Fintype.card (Fin b₂ → κ) : ℝ)) * slotE12 K := by
      have hterm : ∀ (r : Fin b₁) (s : Fin b₂),
          (∑ u : Fin b₁ → ι, ∑ v : Fin b₂ → κ, K (u r) (v s)) =
            (Fintype.card (Fin b₁ → ι) : ℝ) * (Fintype.card (Fin b₂ → κ) : ℝ) * slotE12 K := by
        intro r s
        have h2 : ∀ x : ι, (∑ v : Fin b₂ → κ, K x (v s)) =
            (Fintype.card (Fin b₂ → κ) : ℝ) * slotE2 K x := by
          intro x
          have h := uavg_eval_pi s (fun y : κ => K x y)
          have hc : (Fintype.card (Fin b₂ → κ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          rw [slotE2, ← h, uavg, mul_div_cancel₀ _ hc]
        simp_rw [h2]
        rw [← Finset.mul_sum]
        have h1 := uavg_eval_pi r (fun x : ι => slotE2 K x)
        have hc1 : (Fintype.card (Fin b₁ → ι) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hsum1 : (∑ u : Fin b₁ → ι, slotE2 K (u r)) =
            (Fintype.card (Fin b₁ → ι) : ℝ) * slotE12 K := by
          rw [slotE12, ← h1, uavg, mul_div_cancel₀ _ hc1]
        rw [hsum1]
        ring
      have hswap : ∀ r : Fin b₁,
          (∑ u : Fin b₁ → ι, ∑ v : Fin b₂ → κ, ∑ s : Fin b₂, K (u r) (v s)) =
            ∑ s : Fin b₂, ∑ u : Fin b₁ → ι, ∑ v : Fin b₂ → κ, K (u r) (v s) := by
        intro r
        calc
          _ = ∑ u : Fin b₁ → ι, ∑ s : Fin b₂, ∑ v : Fin b₂ → κ, K (u r) (v s) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ s : Fin b₂, ∑ u : Fin b₁ → ι, ∑ v : Fin b₂ → κ, K (u r) (v s) :=
                Finset.sum_comm
      simp_rw [hswap, hterm]
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    have hsplit :
        (∑ v : Fin b₂ → κ, ∑ u : Fin b₁ → ι, ∑ r : Fin b₁, ∑ s : Fin b₂, K (u r) (v s)) =
          ∑ r : Fin b₁, ∑ u : Fin b₁ → ι, ∑ v : Fin b₂ → κ, ∑ s : Fin b₂, K (u r) (v s) := by
      rw [Finset.sum_comm]
      calc
        (∑ u : Fin b₁ → ι, ∑ v : Fin b₂ → κ, ∑ r : Fin b₁, ∑ s : Fin b₂, K (u r) (v s))
            = ∑ u : Fin b₁ → ι, ∑ r : Fin b₁, ∑ v : Fin b₂ → κ, ∑ s : Fin b₂, K (u r) (v s) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : Fin b₁, ∑ u : Fin b₁ → ι, ∑ v : Fin b₂ → κ, ∑ s : Fin b₂, K (u r) (v s) :=
              Finset.sum_comm
    rw [hsplit, hinner]
    field_simp
  unfold uavg
  rw [hsum, hcard]
  have hc1 : (Fintype.card (Fin b₁ → ι) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc2 : (Fintype.card (Fin b₂ → κ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- **Seam 66W, Equation `(1)`**: exact second-moment expansion of the two-slot Cartesian resample
average for arbitrary unequal list lengths `|ι|, |κ|` and arbitrary unequal draw counts `b₁, b₂`.
With `p₁ = 1 / b₁` and `p₂ = 1 / b₂`:
```
  𝔼[A²] = p₁ p₂ E₁ E₂ K² + p₁ (1 - p₂) E₁ (E₂ K)²
        + (1 - p₁) p₂ E₂ (E₁ K)² + (1 - p₁)(1 - p₂) (E₁ E₂ K)².
```
-/
theorem resampleAvg_second_moment [Nonempty ι] [Nonempty κ]
    {b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (K : ι → κ → ℝ) :
    let p₁ : ℝ := 1 / (b₁ : ℝ)
    let p₂ : ℝ := 1 / (b₂ : ℝ)
    uavg (fun p : (Fin b₁ → ι) × (Fin b₂ → κ) => (resampleAvg b₁ b₂ K p.1 p.2) ^ 2) =
      p₁ * p₂ * slotE12 (fun x y => K x y ^ 2) +
      p₁ * (1 - p₂) * uavg (fun x : ι => slotE2 K x ^ 2) +
      (1 - p₁) * p₂ * uavg (fun y : κ => slotE1 K y ^ 2) +
      (1 - p₁) * (1 - p₂) * (slotE12 K) ^ 2 := by
  classical
  intro p₁ p₂
  have hb₁' : (b₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.ne'
  have hb₂' : (b₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
  have hI : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hK : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hU : (Fintype.card (Fin b₁ → ι) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV : (Fintype.card (Fin b₂ → κ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Evaluate the expectation of a single 4-index product `K(u r₁, v s₁) * K(u r₂, v s₂)`.
  have hquad : ∀ (r₁ r₂ : Fin b₁) (s₁ s₂ : Fin b₂),
      uavg (fun p : (Fin b₁ → ι) × (Fin b₂ → κ) => K (p.1 r₁) (p.2 s₁) * K (p.1 r₂) (p.2 s₂)) =
        if r₁ = r₂ then
          if s₁ = s₂ then slotE12 (fun x y => K x y ^ 2)
          else uavg (fun x : ι => slotE2 K x ^ 2)
        else
          if s₁ = s₂ then uavg (fun y : κ => slotE1 K y ^ 2)
          else (slotE12 K) ^ 2 := by
    intro r₁ r₂ s₁ s₂
    have hprod_avg :
        uavg (fun p : (Fin b₁ → ι) × (Fin b₂ → κ) => K (p.1 r₁) (p.2 s₁) * K (p.1 r₂) (p.2 s₂)) =
          uavg (fun u : Fin b₁ → ι =>
            uavg (fun v : Fin b₂ → κ => K (u r₁) (v s₁) * K (u r₂) (v s₂))) := by
      unfold uavg
      rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
        mul_comm (Fintype.card (Fin b₂ → κ) : ℝ)]
    rw [hprod_avg]
    by_cases hr : r₁ = r₂
    · subst hr
      by_cases hs : s₁ = s₂
      · subst hs
        simp only [↓reduceIte]
        have hinner : ∀ u : Fin b₁ → ι,
            uavg (fun v : Fin b₂ → κ => K (u r₁) (v s₁) * K (u r₁) (v s₁)) =
              slotE2 (fun x y => K x y ^ 2) (u r₁) := by
          intro u
          have h := uavg_eval_pi s₁ (fun y : κ => K (u r₁) y ^ 2)
          simpa only [sq, slotE2] using h
        simp_rw [hinner]
        exact uavg_eval_pi r₁ (fun x : ι => slotE2 (fun x y => K x y ^ 2) x)
      · simp only [↓reduceIte, hs]
        have hinner : ∀ u : Fin b₁ → ι,
            uavg (fun v : Fin b₂ → κ => K (u r₁) (v s₁) * K (u r₁) (v s₂)) =
              slotE2 K (u r₁) ^ 2 := by
          intro u
          rw [uavg_eval_pi_pair_ne hs (fun y₁ y₂ => K (u r₁) y₁ * K (u r₁) y₂)]
          simp only [uavg, slotE2, ← Finset.mul_sum, mul_div_assoc, ← Finset.sum_mul,
            div_mul_eq_mul_div, sq]
        simp_rw [hinner]
        exact uavg_eval_pi r₁ (fun x : ι => slotE2 K x ^ 2)
    · by_cases hs : s₁ = s₂
      · subst hs
        simp only [hr, ↓reduceIte]
        have hinner : ∀ u : Fin b₁ → ι,
            uavg (fun v : Fin b₂ → κ => K (u r₁) (v s₁) * K (u r₂) (v s₁)) =
              uavg (fun y : κ => K (u r₁) y * K (u r₂) y) := by
          intro u
          exact uavg_eval_pi s₁ (fun y : κ => K (u r₁) y * K (u r₂) y)
        simp_rw [hinner]
        rw [uavg_eval_pi_pair_ne hr (fun x₁ x₂ => uavg (fun y : κ => K x₁ y * K x₂ y))]
        unfold uavg slotE1
        simp only [← Finset.sum_div, div_div]
        have hcomm :
            (∑ x₁ : ι, ∑ x₂ : ι, ∑ y : κ, K x₁ y * K x₂ y) =
              ∑ y : κ, (∑ x : ι, K x y) ^ 2 := by
          calc
            (∑ x₁ : ι, ∑ x₂ : ι, ∑ y : κ, K x₁ y * K x₂ y)
                = ∑ x₁ : ι, ∑ y : κ, ∑ x₂ : ι, K x₁ y * K x₂ y :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ y : κ, ∑ x₁ : ι, ∑ x₂ : ι, K x₁ y * K x₂ y := Finset.sum_comm
            _ = ∑ y : κ, (∑ x : ι, K x y) ^ 2 := by
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [sq, Finset.sum_mul_sum]
        rw [hcomm]
        unfold uavg
        have hrhs :
            (∑ y : κ, ((∑ x : ι, K x y) / (Fintype.card ι : ℝ)) ^ 2) / (Fintype.card κ : ℝ) =
              (∑ y : κ, (∑ x : ι, K x y) ^ 2) / ((Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ)) := by
          simp_rw [div_pow]
          rw [← Finset.sum_div, div_div]
        rw [hrhs]
        ring
      · simp only [hr, hs, ↓reduceIte]
        have hinner : ∀ u : Fin b₁ → ι,
            uavg (fun v : Fin b₂ → κ => K (u r₁) (v s₁) * K (u r₂) (v s₂)) =
              slotE2 K (u r₁) * slotE2 K (u r₂) := by
          intro u
          rw [uavg_eval_pi_pair_ne hs (fun y₁ y₂ => K (u r₁) y₁ * K (u r₂) y₂)]
          simp only [uavg, slotE2, ← Finset.mul_sum, mul_div_assoc, ← Finset.sum_mul]
          ring
        simp_rw [hinner]
        rw [uavg_eval_pi_pair_ne hr (fun x₁ x₂ => slotE2 K x₁ * slotE2 K x₂)]
        simp only [uavg, slotE12, ← Finset.mul_sum, mul_div_assoc, ← Finset.sum_mul, sq]
        ring
  -- Expand `(resampleAvg b₁ b₂ K p.1 p.2) ^ 2` into the 4-fold sum over `(r₁, r₂, s₁, s₂)`.
  have hexpand : ∀ p : (Fin b₁ → ι) × (Fin b₂ → κ),
      (resampleAvg b₁ b₂ K p.1 p.2) ^ 2 =
        (∑ r₁ : Fin b₁, ∑ r₂ : Fin b₁, ∑ s₁ : Fin b₂, ∑ s₂ : Fin b₂,
          K (p.1 r₁) (p.2 s₁) * K (p.1 r₂) (p.2 s₂)) / ((b₁ : ℝ) * (b₂ : ℝ)) ^ 2 := by
    intro p
    rw [resampleAvg, div_pow, sq, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.sum_mul_sum]
  simp_rw [hexpand]
  have huavg_div : ∀ (g : (Fin b₁ → ι) × (Fin b₂ → κ) → ℝ) (c : ℝ),
      uavg (fun p => g p / c) = uavg g / c := by
    intro g c
    unfold uavg
    rw [← Finset.sum_div, div_right_comm]
  rw [huavg_div]
  have h4sum :
      uavg (fun p : (Fin b₁ → ι) × (Fin b₂ → κ) =>
        ∑ r₁ : Fin b₁, ∑ r₂ : Fin b₁, ∑ s₁ : Fin b₂, ∑ s₂ : Fin b₂,
          K (p.1 r₁) (p.2 s₁) * K (p.1 r₂) (p.2 s₂)) =
      ∑ r₁ : Fin b₁, ∑ r₂ : Fin b₁, ∑ s₁ : Fin b₂, ∑ s₂ : Fin b₂,
        uavg (fun p : (Fin b₁ → ι) × (Fin b₂ → κ) => K (p.1 r₁) (p.2 s₁) * K (p.1 r₂) (p.2 s₂)) := by
    rw [uavg_sum]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [uavg_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [uavg_sum]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    exact uavg_sum _
  rw [h4sum]
  simp_rw [hquad]
  -- Count diagonal vs off-diagonal pairs in `Fin b₁` and `Fin b₂`.
  have hcount_fin : ∀ (b : ℕ) (a d : ℝ),
      (∑ r₁ : Fin b, ∑ r₂ : Fin b, if r₁ = r₂ then a else d) =
        (b : ℝ) * a + (b : ℝ) * ((b : ℝ) - 1) * d := by
    intro b a d
    have hrow : ∀ r₁ : Fin b,
        (∑ r₂ : Fin b, if r₁ = r₂ then a else d) = a + ((b : ℝ) - 1) * d := by
      intro r₁
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have h1 : (Finset.univ.filter (fun r₂ : Fin b => r₁ = r₂)).card = 1 := by
        have : Finset.univ.filter (fun r₂ : Fin b => r₁ = r₂) = {r₁} := by
          ext r₂; simp [eq_comm]
        rw [this, Finset.card_singleton]
      have h2 : (Finset.univ.filter (fun r₂ : Fin b => ¬r₁ = r₂)).card = b - 1 := by
        have : Finset.univ.filter (fun r₂ : Fin b => ¬r₁ = r₂) = Finset.univ.erase r₁ := by
          ext r₂; simp [ne_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ r₁),
          Finset.card_univ, Fintype.card_fin]
      rw [h1, h2]
      have hb_pos : 1 ≤ b := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos r₁).ne')
      rw [Nat.cast_sub hb_pos]
      simp
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hinner_s : ∀ (a d : ℝ),
      (∑ s₁ : Fin b₂, ∑ s₂ : Fin b₂, if s₁ = s₂ then a else d) =
        (b₂ : ℝ) * a + (b₂ : ℝ) * ((b₂ : ℝ) - 1) * d :=
    hcount_fin b₂
  have hsplit_r :
      (∑ r₁ : Fin b₁, ∑ r₂ : Fin b₁, ∑ s₁ : Fin b₂, ∑ s₂ : Fin b₂,
        if r₁ = r₂ then
          if s₁ = s₂ then slotE12 (fun x y => K x y ^ 2)
          else uavg (fun x : ι => slotE2 K x ^ 2)
        else
          if s₁ = s₂ then uavg (fun y : κ => slotE1 K y ^ 2)
          else slotE12 K ^ 2) =
      (b₁ : ℝ) * ((b₂ : ℝ) * slotE12 (fun x y => K x y ^ 2) +
          (b₂ : ℝ) * ((b₂ : ℝ) - 1) * uavg (fun x : ι => slotE2 K x ^ 2)) +
      (b₁ : ℝ) * ((b₁ : ℝ) - 1) * ((b₂ : ℝ) * uavg (fun y : κ => slotE1 K y ^ 2) +
          (b₂ : ℝ) * ((b₂ : ℝ) - 1) * slotE12 K ^ 2) := by
    have hstep : ∀ r₁ r₂ : Fin b₁,
        (∑ s₁ : Fin b₂, ∑ s₂ : Fin b₂,
          if r₁ = r₂ then
            if s₁ = s₂ then slotE12 (fun x y => K x y ^ 2)
            else uavg (fun x : ι => slotE2 K x ^ 2)
          else
            if s₁ = s₂ then uavg (fun y : κ => slotE1 K y ^ 2)
            else slotE12 K ^ 2) =
        if r₁ = r₂ then
          (b₂ : ℝ) * slotE12 (fun x y => K x y ^ 2) +
            (b₂ : ℝ) * ((b₂ : ℝ) - 1) * uavg (fun x : ι => slotE2 K x ^ 2)
        else
          (b₂ : ℝ) * uavg (fun y : κ => slotE1 K y ^ 2) +
            (b₂ : ℝ) * ((b₂ : ℝ) - 1) * slotE12 K ^ 2 := by
      intro r₁ r₂
      by_cases hr : r₁ = r₂
      · simp only [hr, ↓reduceIte, hinner_s]
      · simp only [hr, ↓reduceIte, hinner_s]
    simp_rw [hstep]
    exact hcount_fin b₁ _ _
  rw [hsplit_r]
  simp only [p₁, p₂]
  field_simp
  ring

/-- **Opus-5.5 P3-2 unequal-draw asymmetry**: swapping `p₁ ↔ p₂` in the cross terms of `(1)`
changes the value by `(p₁ - p₂) * (E₁(E₂ K)² - E₂(E₁ K)²)`, which is strictly nonzero for
unequal draw counts `b₁ = 2, b₂ = 3` on an asymmetric `2 × 3` kernel. -/
theorem resampleAvg_unequal_draw_asymmetry :
    let K : Fin 2 → Fin 3 → ℝ := fun i _ => if i.val = 0 then 1 else -1
    let p₁ : ℝ := 1 / (2 : ℝ)
    let p₂ : ℝ := 1 / (3 : ℝ)
    uavg (fun p : (Fin 2 → Fin 2) × (Fin 3 → Fin 3) => (resampleAvg 2 3 K p.1 p.2) ^ 2) = 1 / 2 ∧
    (p₁ * p₂ * slotE12 (fun x y => K x y ^ 2) +
     p₂ * (1 - p₁) * uavg (fun x : Fin 2 => slotE2 K x ^ 2) +
     (1 - p₂) * p₁ * uavg (fun y : Fin 3 => slotE1 K y ^ 2) +
     (1 - p₁) * (1 - p₂) * (slotE12 K) ^ 2) = 1 / 3 := by
  intro K p₁ p₂
  have h1 := resampleAvg_second_moment (b₁ := 2) (b₂ := 3) (by norm_num) (by norm_num) K
  have hE12sq : slotE12 (fun x y => K x y ^ 2) = 1 := by
    simp [slotE12, slotE2, uavg, K]
  have hE2sq : uavg (fun x : Fin 2 => slotE2 K x ^ 2) = 1 := by
    simp [slotE2, uavg, K, Fin.sum_univ_two]
  have hE1sq : uavg (fun y : Fin 3 => slotE1 K y ^ 2) = 0 := by
    simp [slotE1, uavg, K, Fin.sum_univ_two]
  have hE12 : slotE12 K = 0 := by
    simp [slotE12, slotE2, uavg, K, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · dsimp only at h1
    rw [h1, hE12sq, hE2sq, hE1sq, hE12]
    norm_num
  · rw [hE12sq, hE2sq, hE1sq, hE12]
    norm_num [p₁, p₂]

/-- **Rectangular thinning collision retention**: if a kernel equals `1` on nonempty thinned subsets
`L₁, L₂`, then every Cartesian resample draw has `A(u, v) = 1` identically and `𝔼[A²] = 1`, for
arbitrary draw counts `b₁, b₂ ≥ 1`. -/
theorem thinning_all_ones {α : Type*} (L₁ L₂ : Finset α)
    (hL₁ : L₁.Nonempty) (hL₂ : L₂.Nonempty)
    {b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (K : α → α → ℝ) (hK : ∀ x ∈ L₁, ∀ y ∈ L₂, K x y = 1) :
    let Ksub : L₁ → L₂ → ℝ := fun x y => K x.1 y.1
    haveI : Nonempty L₁ := hL₁.to_subtype
    haveI : Nonempty L₂ := hL₂.to_subtype
    (∀ u : Fin b₁ → L₁, ∀ v : Fin b₂ → L₂, resampleAvg b₁ b₂ Ksub u v = 1) ∧
    uavg (fun p : (Fin b₁ → L₁) × (Fin b₂ → L₂) => (resampleAvg b₁ b₂ Ksub p.1 p.2) ^ 2) = 1 := by
  intro Ksub
  have : Nonempty L₁ := hL₁.to_subtype
  have : Nonempty L₂ := hL₂.to_subtype
  have hb₁' : (b₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.ne'
  have hb₂' : (b₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
  have hpt : ∀ u : Fin b₁ → L₁, ∀ v : Fin b₂ → L₂, resampleAvg b₁ b₂ Ksub u v = 1 := by
    intro u v
    unfold resampleAvg Ksub
    have hsum : (∑ r : Fin b₁, ∑ s : Fin b₂, K (u r).1 (v s).1) = (b₁ : ℝ) * (b₂ : ℝ) := by
      calc
        _ = ∑ _r : Fin b₁, ∑ _s : Fin b₂, (1 : ℝ) :=
              Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
                hK (u r).1 (u r).2 (v s).1 (v s).2
        _ = (b₁ : ℝ) * (b₂ : ℝ) := by simp
    rw [hsum]
    field_simp
  refine ⟨hpt, ?_⟩
  have hsq : (fun p : (Fin b₁ → L₁) × (Fin b₂ → L₂) => (resampleAvg b₁ b₂ Ksub p.1 p.2) ^ 2) =
      fun _ => (1 : ℝ) := by
    ext p
    rw [hpt p.1 p.2]
    norm_num
  rw [hsq]
  exact uavg_const 1

end Resampling

/-! ## Section 2 · Affinely Independent `65F` STOP Bank `(2)` -/

section ObstructionBank

/-- Real indicator of a Boolean value (`true ↦ 1`, `false ↦ 0`). -/
def b01 (b : Bool) : ℝ := if b then 1 else 0

/-- Natural indicator of a Boolean value (`true ↦ 1`, `false ↦ 0`). -/
def bNat (b : Bool) : ℕ := if b then 1 else 0

/-- Input space `(x, c, b)` of the Loop 1 obstruction bank `(2)`: `m` data bits `x`,
`l` control bits `c`, and one tie-breaker bit `b`. -/
abbrev BankInput (m l : ℕ) := (Fin m → Bool) × (Fin l → Bool) × Bool

/-- Control conjunction `z(c) = ⋀_j c_j`. -/
def bankZ {l : ℕ} (c : Fin l → Bool) : Bool := decide (∀ j : Fin l, c j = true)

/-- The gated row `k_i = (1 - x_i)(1 - z)` of equation `(2)`. -/
def bankK {m l : ℕ} (i : Fin m) (inp : BankInput m l) : Bool :=
  (!inp.1 i) && (!bankZ inp.2.1)

/-- Row index type `Fin m ⊕ Fin m ⊕ Unit` of cardinality `M = 2m + 1`. -/
abbrev BankRow (m : ℕ) := Fin m ⊕ Fin m ⊕ Unit

lemma card_bankRow (m : ℕ) : Fintype.card (BankRow m) = 2 * m + 1 := by
  simp [BankRow]; omega

/-- Evaluation of row `r` of bank `(2)` on input `inp = (x, c, b)`. -/
def bankEval {m l : ℕ} (r : BankRow m) (inp : BankInput m l) : Bool :=
  match r with
  | Sum.inl i => inp.1 i
  | Sum.inr (Sum.inl i) => bankK i inp
  | Sum.inr (Sum.inr ()) => inp.2.2

/-- Real-valued `0/1` evaluation of bank row `r`. -/
def bankRowVal {m l : ℕ} (r : BankRow m) (inp : BankInput m l) : ℝ :=
  b01 (bankEval r inp)

/-- Pointwise algebra: `b01 (bankK i inp) = (1 - b01 (x_i)) * (1 - b01 (z))`. -/
lemma bankK_real_eq {m l : ℕ} (i : Fin m) (inp : BankInput m l) :
    b01 (bankK i inp) = (1 - b01 (inp.1 i)) * (1 - b01 (bankZ inp.2.1)) := by
  unfold bankK b01
  cases inp.1 i <;> cases bankZ inp.2.1 <;> norm_num

/-- **LTF realization of `k_i`**: `k_i = 1 ↔ (l + 1) x_i + ∑ c_j < l`. -/
theorem bankK_ltf_iff {m l : ℕ} (i : Fin m) (inp : BankInput m l) :
    bankK i inp = true ↔ (l + 1) * bNat (inp.1 i) + ∑ j : Fin l, bNat (inp.2.1 j) < l := by
  have hsum_le : ∑ j : Fin l, bNat (inp.2.1 j) ≤ l := by
    calc
      ∑ j : Fin l, bNat (inp.2.1 j) ≤ ∑ _j : Fin l, 1 :=
        Finset.sum_le_sum fun j _ => by cases inp.2.1 j <;> simp [bNat]
      _ = l := by simp
  have hsum_eq_iff : (∑ j : Fin l, bNat (inp.2.1 j) = l) ↔ (∀ j : Fin l, inp.2.1 j = true) := by
    constructor
    · intro heq j
      by_contra hfalse
      have hj : bNat (inp.2.1 j) = 0 := by cases h : inp.2.1 j <;> simp_all [bNat]
      have hlt : ∑ k : Fin l, bNat (inp.2.1 k) < ∑ _k : Fin l, 1 := by
        apply Finset.sum_lt_sum
        · intro k _; cases inp.2.1 k <;> simp [bNat]
        · exact ⟨j, Finset.mem_univ j, by simp [hj]⟩
      simp at hlt
      omega
    · intro hall
      calc
        ∑ j : Fin l, bNat (inp.2.1 j) = ∑ _j : Fin l, 1 :=
          Finset.sum_congr rfl fun j _ => by simp [hall j, bNat]
        _ = l := by simp
  unfold bankK bankZ
  cases hx : inp.1 i
  · simp only [Bool.not_false, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
    have h0 : (l + 1) * bNat false = 0 := by simp [bNat]
    rw [h0, zero_add]
    constructor
    · intro hnot
      have hne : ∑ j : Fin l, bNat (inp.2.1 j) ≠ l := fun heq => hnot (hsum_eq_iff.mp heq)
      omega
    · intro hlt hall
      have heq := hsum_eq_iff.mpr hall
      omega
  · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, false_iff]
    have h1 : (l + 1) * bNat true = l + 1 := by simp [bNat]
    rw [h1]
    omega

/-- **Full affine independence of bank `(2)`** over `ℝ` for ALL `m ≥ 1, l ≥ 1`:
the `2m + 1` rows and the constant `1` have zero nontrivial affine relation. -/
theorem bank_affinely_independent {m l : ℕ} (hl : 0 < l)
    (α₀ : ℝ) (α β : Fin m → ℝ) (γ : ℝ)
    (hrel : ∀ inp : BankInput m l,
      α₀ + (∑ i : Fin m, α i * b01 (inp.1 i)) +
           (∑ i : Fin m, β i * b01 (bankK i inp)) +
           γ * b01 inp.2.2 = 0) :
    α₀ = 0 ∧ γ = 0 ∧ (∀ i, α i = 0) ∧ (∀ i, β i = 0) := by
  classical
  have hz_allTrue : bankZ (fun _ : Fin l => true) = true := by
    simp [bankZ]
  have hz_allFalse : bankZ (fun _ : Fin l => false) = false := by
    unfold bankZ
    rw [decide_eq_false_iff_not]
    intro hall
    have h0 := hall ⟨0, hl⟩
    simp at h0
  -- Step 1: Set `c ≡ true`, so `z = 1` and every `k_i = 0`.
  have hk_zero : ∀ (x : Fin m → Bool) (b : Bool) (i : Fin m),
      b01 (bankK (l := l) i (x, fun _ : Fin l => true, b)) = 0 := by
    intro x b i
    rw [bankK_real_eq, hz_allTrue]
    simp [b01]
  have h1 : ∀ (x : Fin m → Bool) (b : Bool),
      α₀ + (∑ i : Fin m, α i * b01 (x i)) + γ * b01 b = 0 := by
    intro x b
    have h := hrel (x, fun _ : Fin l => true, b)
    simp_rw [hk_zero, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact h
  have hα₀ : α₀ = 0 := by
    have h := h1 (fun _ => false) false
    simp [b01] at h
    exact h
  have hγ : γ = 0 := by
    have h := h1 (fun _ => false) true
    simp [b01, hα₀] at h
    exact h
  have hα : ∀ i : Fin m, α i = 0 := by
    intro i
    have h := h1 (fun j => decide (j = i)) false
    rw [hα₀, hγ, zero_add, zero_mul, add_zero] at h
    have hsum : (∑ j : Fin m, α j * b01 (decide (j = i))) = α i := by
      calc
        _ = ∑ j : Fin m, if j = i then α j else 0 :=
              Finset.sum_congr rfl fun j _ => by by_cases hj : j = i <;> simp [hj, b01]
        _ = α i := by simp
    rw [hsum] at h
    exact h
  -- Step 2: Set `c ≡ false`, so `z = 0` and `k_i = 1 - x_i`; test `x = 1 - e_i`.
  have hβ : ∀ i : Fin m, β i = 0 := by
    intro i
    have h := hrel (fun j => decide (j ≠ i), fun _ : Fin l => false, false)
    simp_rw [hα₀, hγ, hα, zero_mul, Finset.sum_const_zero, zero_add, add_zero] at h
    have hsum :
        (∑ j : Fin m, β j * b01 (bankK (l := l) j (fun j => decide (j ≠ i), fun _ : Fin l => false, false))) =
        β i := by
      calc
        _ = ∑ j : Fin m, if j = i then β j else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [bankK_real_eq, hz_allFalse]
              by_cases hj : j = i <;> simp [hj, b01]
        _ = β i := by simp
    rw [hsum] at h
    exact h
  exact ⟨hα₀, hγ, hα, hβ⟩

/-- All `2m + 1` rows of bank `(2)` are nonconstant and pairwise distinct for `l ≥ 1`. -/
theorem bank_distinct_and_nonconstant {m l : ℕ} (hl : 0 < l) :
    (∀ r : BankRow m, (∃ inp : BankInput m l, bankEval r inp = true) ∧
      (∃ inp : BankInput m l, bankEval r inp = false)) ∧
    Function.Injective (fun r : BankRow m => fun inp : BankInput m l => bankEval r inp) := by
  classical
  have hnonconst : ∀ r : BankRow m,
      (∃ inp : BankInput m l, bankEval r inp = true) ∧
      (∃ inp : BankInput m l, bankEval r inp = false) := by
    intro r
    have hallF : bankZ (fun _ : Fin l => false) = false := by
      rw [bankZ, decide_eq_false_iff_not]
      intro h; exact Bool.false_ne_true (h ⟨0, hl⟩)
    cases r with
    | inl i =>
      exact ⟨⟨(fun _ => true, fun _ => false, false), rfl⟩,
             ⟨(fun _ => false, fun _ => false, false), rfl⟩⟩
    | inr r' =>
      cases r' with
      | inl i =>
        exact ⟨⟨(fun _ => false, fun _ => false, false), by simp [bankEval, bankK, hallF]⟩,
               ⟨(fun _ => true, fun _ => false, false), by simp [bankEval, bankK]⟩⟩
      | inr u =>
        cases u
        exact ⟨⟨(fun _ => false, fun _ => false, true), rfl⟩,
               ⟨(fun _ => false, fun _ => false, false), rfl⟩⟩
  have hinj : Function.Injective (fun r : BankRow m => fun inp : BankInput m l => bankEval r inp) := by
    intro r₁ r₂ heq
    by_contra hne
    -- Use full affine independence with `e_{r₁} - e_{r₂} = 0`!
    let α : Fin m → ℝ := fun i =>
      (if r₁ = Sum.inl i then (1 : ℝ) else 0) - (if r₂ = Sum.inl i then 1 else 0)
    let β : Fin m → ℝ := fun i =>
      (if r₁ = Sum.inr (Sum.inl i) then (1 : ℝ) else 0) -
      (if r₂ = Sum.inr (Sum.inl i) then 1 else 0)
    let γ : ℝ :=
      (if r₁ = Sum.inr (Sum.inr ()) then (1 : ℝ) else 0) -
      (if r₂ = Sum.inr (Sum.inr ()) then 1 else 0)
    have hrel : ∀ inp : BankInput m l,
        (0 : ℝ) + (∑ i : Fin m, α i * b01 (inp.1 i)) +
        (∑ i : Fin m, β i * b01 (bankK i inp)) + γ * b01 inp.2.2 = 0 := by
      intro inp
      have hrow : ∀ r : BankRow m,
          (∑ i : Fin m, (if r = Sum.inl i then (1 : ℝ) else 0) * b01 (inp.1 i)) +
          (∑ i : Fin m, (if r = Sum.inr (Sum.inl i) then (1 : ℝ) else 0) * b01 (bankK i inp)) +
          (if r = Sum.inr (Sum.inr ()) then (1 : ℝ) else 0) * b01 inp.2.2 =
            bankRowVal r inp := by
        intro r
        cases r with
        | inl i => simp [bankRowVal, bankEval]
        | inr r' =>
          cases r' with
          | inl i => simp [bankRowVal, bankEval]
          | inr u => cases u; simp [bankRowVal, bankEval]
      have hdiff :
          (0 : ℝ) + (∑ i : Fin m, α i * b01 (inp.1 i)) +
          (∑ i : Fin m, β i * b01 (bankK i inp)) + γ * b01 inp.2.2 =
            bankRowVal r₁ inp - bankRowVal r₂ inp := by
        rw [← hrow r₁, ← hrow r₂]
        simp only [α, β, γ, sub_mul, Finset.sum_sub_distrib]
        ring
      rw [hdiff]
      have heval : bankEval r₁ inp = bankEval r₂ inp := congr_fun heq inp
      simp [bankRowVal, heval]
    obtain ⟨_, hγ0, hα0, hβ0⟩ := bank_affinely_independent hl 0 α β γ hrel
    cases r₁ with
    | inl i =>
      have hi := hα0 i
      simp only [α, ↓reduceIte] at hi
      have : r₂ ≠ Sum.inl i := fun h => hne h.symm
      simp [this] at hi
    | inr r₁' =>
      cases r₁' with
      | inl i =>
        have hi := hβ0 i
        simp only [β, ↓reduceIte] at hi
        have : r₂ ≠ Sum.inr (Sum.inl i) := fun h => hne h.symm
        simp [this] at hi
      | inr u =>
        cases u
        simp only [γ, ↓reduceIte] at hγ0
        have : r₂ ≠ Sum.inr (Sum.inr ()) := fun h => hne h.symm
        simp [this] at hγ0
  exact ⟨hnonconst, hinj⟩

/-- Unit-weight top score `S(x, c, b) = ∑ x_i + ∑ k_i + b` of bank `(2)`. -/
def bankScore {m l : ℕ} (inp : BankInput m l) : ℕ :=
  (∑ i : Fin m, bNat (inp.1 i)) + (∑ i : Fin m, bNat (bankK i inp)) + bNat inp.2.2

/-- Exact score formula on `z = 0`: `S(x, c, b) = m + b`. -/
theorem bankScore_z_false {m l : ℕ} {inp : BankInput m l} (hz : bankZ inp.2.1 = false) :
    bankScore inp = m + bNat inp.2.2 := by
  unfold bankScore
  have hpair : (∑ i : Fin m, bNat (inp.1 i)) + (∑ i : Fin m, bNat (bankK i inp)) = m := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ i : Fin m, (bNat (inp.1 i) + bNat (bankK i inp))
          = ∑ _i : Fin m, 1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            unfold bankK bNat
            rw [hz]
            cases inp.1 i <;> rfl
      _ = m := by simp
  omega

/-- Exact score formula on `z = 1`: `S(x, c, b) = |x| + b`. -/
theorem bankScore_z_true {m l : ℕ} {inp : BankInput m l} (hz : bankZ inp.2.1 = true) :
    bankScore inp = (∑ i : Fin m, bNat (inp.1 i)) + bNat inp.2.2 := by
  unfold bankScore
  have hzero : ∑ i : Fin m, bNat (bankK i inp) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    unfold bankK bNat
    rw [hz]
    simp
  omega

/-- On the event `z = 0`, every pair of inputs has score difference at most `1`
(both scores lie in `{m, m + 1}`), so every nonempty rectangular thinning retains
unit box-collision average `A ≡ 1` and `𝔼[A²] = 1`. -/
theorem bank_z_false_thinning_obstruction {m l : ℕ}
    (L₁ L₂ : Finset (BankInput m l))
    (hL₁ : L₁.Nonempty) (hL₂ : L₂.Nonempty)
    (hz₁ : ∀ u ∈ L₁, bankZ u.2.1 = false)
    (hz₂ : ∀ v ∈ L₂, bankZ v.2.1 = false)
    {b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    let K : BankInput m l → BankInput m l → ℝ :=
      fun u v => if |(bankScore u : ℝ) - (bankScore v : ℝ)| ≤ 1 then 1 else 0
    let Ksub : L₁ → L₂ → ℝ := fun u v => K u.1 v.1
    haveI : Nonempty L₁ := hL₁.to_subtype
    haveI : Nonempty L₂ := hL₂.to_subtype
    (∀ u : Fin b₁ → L₁, ∀ v : Fin b₂ → L₂, resampleAvg b₁ b₂ Ksub u v = 1) ∧
    uavg (fun p : (Fin b₁ → L₁) × (Fin b₂ → L₂) => (resampleAvg b₁ b₂ Ksub p.1 p.2) ^ 2) = 1 := by
  intro K Ksub
  apply thinning_all_ones L₁ L₂ hL₁ hL₂ hb₁ hb₂ K
  intro u hu v hv
  have hsu := bankScore_z_false (hz₁ u hu)
  have hsv := bankScore_z_false (hz₂ v hv)
  simp only [K, hsu, hsv]
  have habs : |((m + bNat u.2.2 : ℕ) : ℝ) - ((m + bNat v.2.2 : ℕ) : ℝ)| ≤ 1 := by
    cases u.2.2 <;> cases v.2.2 <;> simp [bNat]
  simp only [habs, ↓reduceIte]

/-- **Exact tie and strict-reject masses on `z = 0`** (Loop 1):
with cutoff `m + 1`, the events `(z = 0 ∧ S = m + 1)` (exact ties) and `(z = 0 ∧ S = m)`
(strictly rejected points at gap 1) each have exact uniform probability `(1 - 2^{-l}) / 2`,
and the total exact tie mass is `(1 - 2^{-l}) / 2 + 2^{-(m + l + 1)}`. -/
theorem bank_exact_tie_and_reject_masses (m l : ℕ) :
    let Ω := BankInput m l
    let prob (P : Ω → Prop) [DecidablePred P] : ℝ :=
      uavg (fun inp : Ω => if P inp then (1 : ℝ) else 0)
    prob (fun inp => bankZ inp.2.1 = false ∧ bankScore inp = m + 1) =
      (1 - (2 : ℝ)⁻¹ ^ l) / 2 ∧
    prob (fun inp => bankZ inp.2.1 = false ∧ bankScore inp = m) =
      (1 - (2 : ℝ)⁻¹ ^ l) / 2 ∧
    prob (fun inp => bankScore inp = m + 1) =
      (1 - (2 : ℝ)⁻¹ ^ l) / 2 + (2 : ℝ)⁻¹ ^ (m + l + 1) := by
  classical
  intro Ω prob
  have hcardΩ : (Fintype.card Ω : ℝ) = (2 : ℝ) ^ m * (2 : ℝ) ^ l * 2 := by
    simp [Ω, BankInput, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hcnt_zF : ((Finset.univ.filter (fun c : Fin l → Bool => bankZ c = false)).card : ℝ) =
      (2 : ℝ) ^ l - 1 := by
    have htrue : (Finset.univ.filter (fun c : Fin l → Bool => bankZ c = true)) =
        {fun _ : Fin l => true} := by
      ext c
      simp [bankZ, funext_iff]
    have hcompl :
        (Finset.univ.filter (fun c : Fin l → Bool => bankZ c = false)).card +
        (Finset.univ.filter (fun c : Fin l → Bool => bankZ c = true)).card = 2 ^ l := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin l → Bool))) (p := fun c => bankZ c = true)
      have hneg : (Finset.univ.filter (fun c : Fin l → Bool => ¬bankZ c = true)) =
          Finset.univ.filter (fun c : Fin l → Bool => bankZ c = false) := by
        ext c; simp
      rw [hneg, add_comm] at hsum
      simpa [Fintype.card_fin, Fintype.card_bool] using hsum
    rw [htrue, Finset.card_singleton] at hcompl
    have h1 : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by norm_num)
    have hsub : (Finset.univ.filter (fun c : Fin l → Bool => bankZ c = false)).card = 2 ^ l - 1 := by
      omega
    rw [hsub, Nat.cast_sub h1]
    norm_cast
  have hprob_zFb : ∀ b0 : Bool,
      prob (fun inp => bankZ inp.2.1 = false ∧ inp.2.2 = b0) = (1 - (2 : ℝ)⁻¹ ^ l) / 2 := by
    intro b0
    unfold prob uavg
    have hsum : (∑ inp : Ω, if bankZ inp.2.1 = false ∧ inp.2.2 = b0 then (1 : ℝ) else 0) =
        (2 : ℝ) ^ m * ((2 : ℝ) ^ l - 1) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hinner : ∀ (c : Fin l → Bool),
          (∑ b : Bool, if bankZ c = false ∧ b = b0 then (1 : ℝ) else 0) =
            if bankZ c = false then 1 else 0 := by
        intro c
        rw [Fintype.sum_bool]
        cases b0 <;> cases bankZ c <;> simp
      simp_rw [hinner]
      have hc_sum : (∑ c : Fin l → Bool, if bankZ c = false then (1 : ℝ) else 0) =
          (2 : ℝ) ^ l - 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcnt_zF]
      simp_rw [hc_sum]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
      norm_cast
    rw [hsum, hcardΩ]
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
    rw [inv_pow]
    field_simp
  have htie_eq : (fun inp : Ω => bankZ inp.2.1 = false ∧ bankScore inp = m + 1) =
      (fun inp : Ω => bankZ inp.2.1 = false ∧ inp.2.2 = true) := by
    ext inp
    constructor
    · rintro ⟨hz, hs⟩
      rw [bankScore_z_false hz] at hs
      refine ⟨hz, ?_⟩
      cases hb : inp.2.2 <;> simp [hb, bNat] at hs ⊢
    · rintro ⟨hz, hb⟩
      refine ⟨hz, ?_⟩
      rw [bankScore_z_false hz, hb]; rfl
  have hrej_eq : (fun inp : Ω => bankZ inp.2.1 = false ∧ bankScore inp = m) =
      (fun inp : Ω => bankZ inp.2.1 = false ∧ inp.2.2 = false) := by
    ext inp
    constructor
    · rintro ⟨hz, hs⟩
      rw [bankScore_z_false hz] at hs
      refine ⟨hz, ?_⟩
      cases hb : inp.2.2 <;> simp [hb, bNat] at hs ⊢
    · rintro ⟨hz, hb⟩
      refine ⟨hz, ?_⟩
      rw [bankScore_z_false hz, hb]; rfl
  have htie_true :
      prob (fun inp => bankZ inp.2.1 = true ∧ bankScore inp = m + 1) =
        (2 : ℝ)⁻¹ ^ (m + l + 1) := by
    unfold prob uavg
    have huniq : ∀ inp : Ω,
        (bankZ inp.2.1 = true ∧ bankScore inp = m + 1) ↔
          inp = (fun _ => true, fun _ => true, true) := by
      intro inp
      constructor
      · rintro ⟨hz, hs⟩
        rw [bankScore_z_true hz] at hs
        have hsum_le : ∑ i : Fin m, bNat (inp.1 i) ≤ m := by
          calc
            ∑ i : Fin m, bNat (inp.1 i) ≤ ∑ _i : Fin m, 1 :=
              Finset.sum_le_sum fun i _ => by cases inp.1 i <;> simp [bNat]
            _ = m := by simp
        have hb_le : bNat inp.2.2 ≤ 1 := by cases inp.2.2 <;> simp [bNat]
        have hx_eq : ∑ i : Fin m, bNat (inp.1 i) = m := by omega
        have hb_eq : inp.2.2 = true := by
          cases h : inp.2.2
          · rw [h] at hs
            have h0 : bNat false = 0 := rfl
            rw [h0, add_zero] at hs
            omega
          · rfl
        have hx_all : ∀ i : Fin m, inp.1 i = true := by
          intro i
          by_contra hf
          have hi : bNat (inp.1 i) = 0 := by cases h : inp.1 i <;> simp_all [bNat]
          have hlt : ∑ j : Fin m, bNat (inp.1 j) < ∑ _j : Fin m, 1 := by
            apply Finset.sum_lt_sum
            · intro j _; cases inp.1 j <;> simp [bNat]
            · exact ⟨i, Finset.mem_univ i, by simp [hi]⟩
          simp at hlt; omega
        have hc_all : ∀ j : Fin l, inp.2.1 j = true := by
          simpa [bankZ] using hz
        rcases inp with ⟨x, c, b⟩
        exact Prod.ext (funext hx_all) (Prod.ext (funext hc_all) hb_eq)
      · intro heq
        subst heq
        have hz : bankZ (fun _ : Fin l => true) = true := by simp [bankZ]
        refine ⟨hz, ?_⟩
        rw [bankScore_z_true hz]
        simp [bNat]
    have hsum : (∑ inp : Ω, if bankZ inp.2.1 = true ∧ bankScore inp = m + 1 then (1 : ℝ) else 0) = 1 := by
      calc
        _ = ∑ inp : Ω, if inp = (fun _ => true, fun _ => true, true) then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun inp _ => by simp [huniq inp]
        _ = 1 := by simp
    rw [hsum, hcardΩ, inv_pow, pow_add, pow_add, pow_one]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hprob_zFb true
    simp only [prob] at h1 ⊢
    convert h1 using 2
    ext inp
    by_cases hp : bankZ inp.2.1 = false ∧ bankScore inp = m + 1
    · have hp' : bankZ inp.2.1 = false ∧ inp.2.2 = true := by
        have := congr_fun htie_eq inp; simpa [hp] using this.mp hp
      simp [hp, hp']
    · have hp' : ¬(bankZ inp.2.1 = false ∧ inp.2.2 = true) := by
        intro h; exact hp ((congr_fun htie_eq inp).mpr h)
      simp [hp, hp']
  · have h1 := hprob_zFb false
    simp only [prob] at h1 ⊢
    convert h1 using 2
    ext inp
    by_cases hp : bankZ inp.2.1 = false ∧ bankScore inp = m
    · have hp' : bankZ inp.2.1 = false ∧ inp.2.2 = false := by
        have := congr_fun hrej_eq inp; simpa [hp] using this.mp hp
      simp [hp, hp']
    · have hp' : ¬(bankZ inp.2.1 = false ∧ inp.2.2 = false) := by
        intro h; exact hp ((congr_fun hrej_eq inp).mpr h)
      simp [hp, hp']
  · have hsplit :
        prob (fun inp => bankScore inp = m + 1) =
          prob (fun inp => bankZ inp.2.1 = false ∧ bankScore inp = m + 1) +
          prob (fun inp => bankZ inp.2.1 = true ∧ bankScore inp = m + 1) := by
      unfold prob
      rw [← uavg_add]
      congr 1; ext inp
      cases hz : bankZ inp.2.1 <;> by_cases hs : bankScore inp = m + 1 <;> simp [hz, hs]
    rw [hsplit, htie_true]
    congr 1
    have h1 := hprob_zFb true
    simp only [prob] at h1 ⊢
    convert h1 using 2
    ext inp
    by_cases hp : bankZ inp.2.1 = false ∧ bankScore inp = m + 1
    · have hp' : bankZ inp.2.1 = false ∧ inp.2.2 = true := (congr_fun htie_eq inp).mp hp
      simp [hp, hp']
    · have hp' : ¬(bankZ inp.2.1 = false ∧ inp.2.2 = true) :=
        fun h => hp ((congr_fun htie_eq inp).mpr h)
      simp [hp, hp']

/-- **Loop 3 exact affinity on bank `(2)`**: conditioning on the single bit `z(c)` makes
EVERY signed weighted column `∑ w_r · row_r` an exact affine function of `(x, b)` for ALL
weight vectors `w : BankRow m → ℝ` (zero regression error `𝓡 = 0`). -/
theorem bank_affine_given_z {m l : ℕ} (w : BankRow m → ℝ) :
    ∃ (c₀ c₁ : ℝ) (a₀ a₁ : Fin m → ℝ) (g₀ g₁ : ℝ),
      ∀ inp : BankInput m l,
        (∑ r : BankRow m, w r * bankRowVal r inp) =
          if bankZ inp.2.1 = false then
            c₀ + (∑ i : Fin m, a₀ i * b01 (inp.1 i)) + g₀ * b01 inp.2.2
          else
            c₁ + (∑ i : Fin m, a₁ i * b01 (inp.1 i)) + g₁ * b01 inp.2.2 := by
  refine ⟨∑ i : Fin m, w (Sum.inr (Sum.inl i)), 0,
    fun i => w (Sum.inl i) - w (Sum.inr (Sum.inl i)),
    fun i => w (Sum.inl i),
    w (Sum.inr (Sum.inr ())), w (Sum.inr (Sum.inr ())), ?_⟩
  intro inp
  have hsum : (∑ r : BankRow m, w r * bankRowVal r inp) =
      (∑ i : Fin m, w (Sum.inl i) * b01 (inp.1 i)) +
      (∑ i : Fin m, w (Sum.inr (Sum.inl i)) * b01 (bankK i inp)) +
      w (Sum.inr (Sum.inr ())) * b01 inp.2.2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [bankRowVal, bankEval, add_assoc]
  rw [hsum]
  cases hz : bankZ inp.2.1
  · simp only [↓reduceIte]
    have hk : ∀ i : Fin m, b01 (bankK i inp) = 1 - b01 (inp.1 i) := by
      intro i; rw [bankK_real_eq, hz]; simp [b01]
    simp_rw [hk, mul_sub, mul_one, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
    ring
  · simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
    have hk : ∀ i : Fin m, b01 (bankK i inp) = 0 := by
      intro i; rw [bankK_real_eq, hz]; simp [b01]
    simp_rw [hk, mul_zero, Finset.sum_const_zero, add_zero]

end ObstructionBank

/-! ## Section 3 · Signed-Digit Residue-Class Decoder `(5)`–`(6)`, `P3-1` & Packing -/

section DigitDecoder

/-- Lower coset index `⌈(-M - r) / Q⌉` for candidates `r + Q * k ∈ [-M, M]`. -/
def cosetLow (M Q : ℕ) (r : ℤ) : ℤ :=
  (-(M : ℤ) - r + (Q : ℤ) - 1) / (Q : ℤ)

/-- Upper coset index `⌊(M - r) / Q⌋` for candidates `r + Q * k ∈ [-M, M]`. -/
def cosetHigh (M Q : ℕ) (r : ℤ) : ℤ :=
  ((M : ℤ) - r) / (Q : ℤ)

/-- Closed-form downward-broken nearest-coset decoder on `[-M, M] ∩ (r + Qℤ)` with
two-sided saturation. Using `⌈(a - r) / Q - 1/2⌉` breaks half-integer ties downward. -/
def decodeCoset (M Q : ℕ) (r : ℤ) (a : ℝ) : ℤ :=
  let low := cosetLow M Q r
  let high := cosetHigh M Q r
  let idx := Int.ceil ((a - (r : ℝ)) / (Q : ℝ) - 1 / 2)
  r + (Q : ℤ) * max low (min high idx)

lemma coset_bounds_iff {M Q : ℕ} (hQ : 0 < Q) (r k : ℤ) :
    (-(M : ℤ) ≤ r + (Q : ℤ) * k ∧ r + (Q : ℤ) * k ≤ (M : ℤ)) ↔
      (cosetLow M Q r ≤ k ∧ k ≤ cosetHigh M Q r) := by
  have hQ' : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ
  unfold cosetLow cosetHigh
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · rw [Int.ediv_le_iff_le_mul hQ']
      linarith
    · rw [Int.le_ediv_iff_mul_le hQ']
      linarith
  · rintro ⟨hlo, hhi⟩
    rw [Int.ediv_le_iff_le_mul hQ'] at hlo
    rw [Int.le_ediv_iff_mul_le hQ'] at hhi
    -- Note: `Int.ediv_le_iff_le_mul` needs exact care; verify via `Int.ediv_mul_le`!
    constructor <;> linarith

/-- Helper: `r + Q * k` lies in `[-M, M]` iff `cosetLow M Q r ≤ k ≤ cosetHigh M Q r`
(using floor division `Int.fdiv` / `Int.ediv`, which coincide for positive divisor `Q > 0`). -/
lemma mem_coset_iff {M Q : ℕ} (hQ : 0 < Q) (r d : ℤ) :
    (-(M : ℤ) ≤ d ∧ d ≤ (M : ℤ) ∧ (Q : ℤ) ∣ (d - r)) ↔
      ∃ k : ℤ, d = r + (Q : ℤ) * k ∧ cosetLow M Q r ≤ k ∧ k ≤ cosetHigh M Q r := by
  constructor
  · rintro ⟨hlo, hhi, ⟨k, hk⟩⟩
    have hd : d = r + (Q : ℤ) * k := by linarith
    refine ⟨k, hd, (coset_bounds_iff hQ r k).mp ⟨by linarith, by linarith⟩⟩
  · rintro ⟨k, rfl, hlo, hhi⟩
    obtain ⟨h1, h2⟩ := (coset_bounds_iff hQ r k).mpr ⟨hlo, hhi⟩
    exact ⟨h1, h2, ⟨k, by ring⟩⟩

/-- Every valid candidate `d` guarantees the coset is nonempty (`cosetLow ≤ cosetHigh`),
so `decodeCoset` returns a valid candidate in `[-M, M] ∩ (r + Qℤ)`. -/
theorem decodeCoset_mem {M Q : ℕ} (hQ : 0 < Q) (r : ℤ) (a : ℝ)
    (hne : cosetLow M Q r ≤ cosetHigh M Q r) :
    -(M : ℤ) ≤ decodeCoset M Q r a ∧
    decodeCoset M Q r a ≤ (M : ℤ) ∧
    (Q : ℤ) ∣ (decodeCoset M Q r a - r) := by
  unfold decodeCoset
  set k := max (cosetLow M Q r) (min (cosetHigh M Q r) (Int.ceil ((a - (r : ℝ)) / (Q : ℝ) - 1 / 2)))
  have hlo : cosetLow M Q r ≤ k := le_max_left _ _
  have hhi : k ≤ cosetHigh M Q r := max_le hne (min_le_left _ _)
  exact (mem_coset_iff hQ r _).mpr ⟨k, rfl, hlo, hhi⟩

/-- **Variational optimality and downward tie-breaking of `decodeCoset`**:
for every candidate `d ∈ [-M, M] ∩ (r + Qℤ)`:
1. `|decodeCoset - a| ≤ |d - a|` (nearest candidate in the coset), and
2. if `|decodeCoset - a| = |d - a|`, then `decodeCoset ≤ d` (midpoint ties break downward). -/
theorem decodeCoset_optimal {M Q : ℕ} (hQ : 0 < Q) (r d : ℤ) (a : ℝ)
    (hd : -(M : ℤ) ≤ d ∧ d ≤ (M : ℤ) ∧ (Q : ℤ) ∣ (d - r)) :
    |(decodeCoset M Q r a : ℝ) - a| ≤ |(d : ℝ) - a| ∧
    (|(decodeCoset M Q r a : ℝ) - a| = |(d : ℝ) - a| → decodeCoset M Q r a ≤ d) := by
  obtain ⟨k, rfl, hklo, hkhi⟩ := (mem_coset_iff hQ r d).mp hd
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  set t : ℝ := (a - (r : ℝ)) / (Q : ℝ)
  set idx : ℤ := Int.ceil (t - 1 / 2)
  set khat : ℤ := max (cosetLow M Q r) (min (cosetHigh M Q r) idx)
  have hne : cosetLow M Q r ≤ cosetHigh M Q r := hklo.trans hkhi
  -- Key properties of downward-breaking rounding `idx = ⌈t - 1/2⌉`:
  have hidx_lo : t - 1 / 2 ≤ (idx : ℝ) := Int.le_ceil _
  have hidx_hi : (idx : ℝ) < t + 1 / 2 := by
    have hlt := Int.ceil_lt_add_one (t - 1 / 2)
    linarith
  -- Compare `|khat - t|` with `|k - t|` by splitting on clamping.
  have hdist : |(khat : ℝ) - t| ≤ |(k : ℝ) - t| ∧
      (|(khat : ℝ) - t| = |(k : ℝ) - t| → khat ≤ k) := by
    by_cases h1 : idx < cosetLow M Q r
    · have hkhat : khat = cosetLow M Q r := by
        have hmin : min (cosetHigh M Q r) idx = idx := min_eq_right (h1.le.trans hne)
        simp [khat, hmin, h1.le]
      rw [hkhat]
      have hidx_le : (idx : ℝ) + 1 ≤ (cosetLow M Q r : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h1
      have ht_lt : t < (cosetLow M Q r : ℝ) := by linarith
      have hk_ge : (cosetLow M Q r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hklo
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact ⟨by linarith, fun _ => hklo⟩
    · push Not at h1
      by_cases h2 : cosetHigh M Q r < idx
      · have hkhat : khat = cosetHigh M Q r := by
          have hmin : min (cosetHigh M Q r) idx = cosetHigh M Q r := min_eq_left h2.le
          simp [khat, hmin, hne]
        rw [hkhat]
        have hidx_ge : (cosetHigh M Q r : ℝ) + 1 ≤ (idx : ℝ) := by
          exact_mod_cast Int.add_one_le_of_lt h2
        have ht_gt : (cosetHigh M Q r : ℝ) < t := by linarith
        have hk_le : (k : ℝ) ≤ (cosetHigh M Q r : ℝ) := by exact_mod_cast hkhi
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        refine ⟨by linarith, fun heq => ?_⟩
        have : (cosetHigh M Q r : ℝ) = (k : ℝ) := by linarith
        exact_mod_cast this.le
      · push Not at h2
        have hkhat : khat = idx := by
          simp [khat, min_eq_right h2, max_eq_right h1]
        rw [hkhat]
        by_cases heq : k = idx
        · subst heq; exact ⟨le_rfl, fun _ => le_rfl⟩
        · rcases lt_or_gt_of_ne heq with hlt | hgt
          · have hk1 : (k : ℝ) + 1 ≤ (idx : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
            have hstrict : |(idx : ℝ) - t| < |(k : ℝ) - t| := by
              rw [abs_lt]
              have hkt : (k : ℝ) - t < 0 := by linarith
              rw [abs_of_neg hkt]
              constructor <;> linarith
            exact ⟨hstrict.le, fun h => absurd h hstrict.ne⟩
          · have hk1 : (idx : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
            have hkt : 0 < (k : ℝ) - t := by linarith
            have hle : |(idx : ℝ) - t| ≤ |(k : ℝ) - t| := by
              rw [abs_of_pos hkt, abs_le]
              constructor <;> linarith
            exact ⟨hle, fun _ => hgt.le⟩
  have hscale : ∀ z : ℤ, |((r + (Q : ℤ) * z : ℤ) : ℝ) - a| = (Q : ℝ) * |(z : ℝ) - t| := by
    intro z
    have heq : ((r + (Q : ℤ) * z : ℤ) : ℝ) - a = (Q : ℝ) * ((z : ℝ) - t) := by
      push_cast; simp only [t]; field_simp; ring
    rw [heq, abs_mul, abs_of_pos hQpos]
  change |(r + (Q : ℤ) * khat : ℤ) - a| ≤ |(r + (Q : ℤ) * k : ℤ) - a| ∧
    (|(r + (Q : ℤ) * khat : ℤ) - a| = |(r + (Q : ℤ) * k : ℤ) - a| →
      r + (Q : ℤ) * khat ≤ r + (Q : ℤ) * k)
  rw [hscale khat, hscale k]
  refine ⟨mul_le_mul_of_nonneg_left hdist.1 hQpos.le, fun heq => ?_⟩
  have hEQ : |(khat : ℝ) - t| = |(k : ℝ) - t| := mul_left_cancel₀ hQpos.ne' heq
  have hle := hdist.2 hEQ
  have hQnn : (0 : ℤ) ≤ (Q : ℤ) := Nat.cast_nonneg Q
  nlinarith

/-- Two-sided saturation of `decodeCoset` at the minimum and maximum coset candidates. -/
theorem decodeCoset_saturation {M Q : ℕ} (hQ : 0 < Q) (r : ℤ)
    (hne : cosetLow M Q r ≤ cosetHigh M Q r) :
    (∀ a : ℝ, a ≤ (r : ℝ) + (Q : ℝ) * (cosetLow M Q r : ℝ) →
      decodeCoset M Q r a = r + (Q : ℤ) * cosetLow M Q r) ∧
    (∀ a : ℝ, (r : ℝ) + (Q : ℝ) * (cosetHigh M Q r : ℝ) ≤ a →
      decodeCoset M Q r a = r + (Q : ℤ) * cosetHigh M Q r) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · dsimp only [decodeCoset]
    have hceil : Int.ceil ((a - (r : ℝ)) / (Q : ℝ) - 1 / 2) ≤ cosetLow M Q r := by
      rw [Int.ceil_le]
      have : (a - (r : ℝ)) / (Q : ℝ) ≤ (cosetLow M Q r : ℝ) := by
        rw [div_le_iff₀ hQpos]; linarith
      linarith
    have hmin : min (cosetHigh M Q r) (Int.ceil ((a - (r : ℝ)) / (Q : ℝ) - 1 / 2)) ≤
        cosetLow M Q r := (min_le_right _ _).trans hceil
    rw [max_eq_left hmin]
  · dsimp only [decodeCoset]
    have hceil : cosetHigh M Q r ≤ Int.ceil ((a - (r : ℝ)) / (Q : ℝ) - 1 / 2) := by
      have hle : (cosetHigh M Q r : ℝ) ≤ (a - (r : ℝ)) / (Q : ℝ) := by
        rw [le_div_iff₀ hQpos]; linarith
      have hlt : ((cosetHigh M Q r - 1 : ℤ) : ℝ) < (a - (r : ℝ)) / (Q : ℝ) - 1 / 2 := by
        push_cast; linarith
      have hlt' : cosetHigh M Q r - 1 < Int.ceil ((a - (r : ℝ)) / (Q : ℝ) - 1 / 2) :=
        Int.lt_ceil.mpr hlt
      omega
    rw [min_eq_left hceil, max_eq_right hne]

/-- **Seam 66W, Equation `(6)` (Pointwise Rounding/Decoding Error Bound)**:
for any true digit `D ∈ [-M, M]` with `D ≡ r (mod Q)` and any real prediction `a`,
letting `Dhat = decodeCoset M Q r a`:
```
  [D ≠ Dhat] ≤ (D - Dhat)² / Q² ≤ 4 * (D - a)² / Q².
```
-/
theorem pointwise_digit_error_bound {M Q : ℕ} (hQ : 0 < Q) (r D : ℤ) (a : ℝ)
    (hD : -(M : ℤ) ≤ D ∧ D ≤ (M : ℤ) ∧ (Q : ℤ) ∣ (D - r)) :
    let Dhat := decodeCoset M Q r a
    (if D ≠ Dhat then (1 : ℝ) else 0) ≤ ((D : ℝ) - (Dhat : ℝ)) ^ 2 / (Q : ℝ) ^ 2 ∧
    ((D : ℝ) - (Dhat : ℝ)) ^ 2 / (Q : ℝ) ^ 2 ≤ 4 * ((D : ℝ) - a) ^ 2 / (Q : ℝ) ^ 2 := by
  intro Dhat
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  obtain ⟨k, _, hklo, hkhi⟩ := (mem_coset_iff hQ r D).mp hD
  have hne : cosetLow M Q r ≤ cosetHigh M Q r := hklo.trans hkhi
  obtain ⟨_, _, hdiv_hat⟩ := decodeCoset_mem hQ r a hne
  have hdiv_diff : (Q : ℤ) ∣ (D - Dhat) := by
    have : D - Dhat = (D - r) - (Dhat - r) := by ring
    rw [this]
    exact dvd_sub hD.2.2 hdiv_hat
  refine ⟨?_, ?_⟩
  · by_cases heq : D = Dhat
    · simp [heq]
    · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]
      obtain ⟨m, hm⟩ := hdiv_diff
      have hm_ne : m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hm; exact heq (sub_eq_zero.mp hm)
      have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
        exact_mod_cast h1
      have hdiff : ((D : ℝ) - (Dhat : ℝ)) ^ 2 = (Q : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
        have : (D : ℝ) - (Dhat : ℝ) = (Q : ℝ) * (m : ℝ) := by exact_mod_cast hm
        rw [this]; ring
      rw [hdiff, mul_div_cancel_left₀ _ (by positivity)]
      have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        nlinarith [sq_abs (m : ℝ)]
      exact hsq
  · have hopt := (decodeCoset_optimal hQ r D a hD).1
    have htri : |(D : ℝ) - (Dhat : ℝ)| ≤ 2 * |(D : ℝ) - a| := by
      calc
        |(D : ℝ) - (Dhat : ℝ)| = |((D : ℝ) - a) - ((Dhat : ℝ) - a)| := by ring_nf
        _ ≤ |(D : ℝ) - a| + |(Dhat : ℝ) - a| := abs_sub _ _
        _ ≤ |(D : ℝ) - a| + |(D : ℝ) - a| := add_le_add_right hopt _
        _ = 2 * |(D : ℝ) - a| := by ring
    have hsq : ((D : ℝ) - (Dhat : ℝ)) ^ 2 ≤ 4 * ((D : ℝ) - a) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) htri 2
      rw [sq_abs, mul_pow, sq_abs] at this
      linarith
    exact div_le_div_of_nonneg_right hsq (by positivity)

/-- **Exact sharpness of `(6)` at the downward-broken midpoint**:
when `d₀, d₀ + Q ∈ [-M, M]` lie in the coset `r + Qℤ`, at the midpoint `a = d₀ + Q / 2`:
`decodeCoset` returns `d₀` (breaking downward), and when the truth is the upper candidate
`D = d₀ + Q`, BOTH inequalities in `(6)` hold with exact equality (`1 = 1 = 1`).
Consequently the constant `4` in `(6)` cannot be replaced by any `c < 4`. -/
theorem pointwise_digit_error_sharp_at_midpoint {M Q : ℕ} (hQ : 0 < Q) (r d₀ : ℤ)
    (h0 : -(M : ℤ) ≤ d₀ ∧ d₀ ≤ (M : ℤ) ∧ (Q : ℤ) ∣ (d₀ - r))
    (h1 : d₀ + (Q : ℤ) ≤ (M : ℤ)) :
    let D : ℤ := d₀ + (Q : ℤ)
    let a : ℝ := (d₀ : ℝ) + (Q : ℝ) / 2
    let Dhat := decodeCoset M Q r a
    Dhat = d₀ ∧
    (if D ≠ Dhat then (1 : ℝ) else 0) = 1 ∧
    ((D : ℝ) - (Dhat : ℝ)) ^ 2 / (Q : ℝ) ^ 2 = 1 ∧
    4 * ((D : ℝ) - a) ^ 2 / (Q : ℝ) ^ 2 = 1 := by
  intro D a Dhat
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  obtain ⟨k₀, rfl, hk₀lo, hk₀hi⟩ := (mem_coset_iff hQ r d₀).mp h0
  have hDhat : Dhat = r + (Q : ℤ) * k₀ := by
    dsimp only [Dhat, decodeCoset]
    have ht : (a - (r : ℝ)) / (Q : ℝ) - 1 / 2 = (k₀ : ℝ) := by
      simp only [a]; push_cast; field_simp; ring
    rw [ht, Int.ceil_intCast, min_eq_right hk₀hi, max_eq_right hk₀lo]
  have hne : D ≠ Dhat := by
    rw [hDhat]; simp only [D]; omega
  refine ⟨hDhat, by simp [hne], ?_, ?_⟩
  · rw [hDhat]; simp only [D]; push_cast; field_simp; ring
  · simp only [D, a]; push_cast; field_simp; ring

/-- Residue-cell decomposition of regression loss `(4)` over `r ∈ Fin Q`. -/
theorem regression_residue_decomp {Ω : Type*} [Fintype Ω] {Q : ℕ} (hQ : 0 < Q)
    (D : Ω → ℤ) (a : Ω → ℝ) :
    uavg (fun x : Ω => ((D x : ℝ) - a x) ^ 2) =
      ∑ r : Fin Q,
        uavg (fun x : Ω => if D x % (Q : ℤ) = (r.val : ℤ) then ((D x : ℝ) - a x) ^ 2 else 0) := by
  have hQ' : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ
  have hpt : ∀ x : Ω,
      ((D x : ℝ) - a x) ^ 2 =
        ∑ r : Fin Q, if D x % (Q : ℤ) = (r.val : ℤ) then ((D x : ℝ) - a x) ^ 2 else 0 := by
    intro x
    have hnn : 0 ≤ D x % (Q : ℤ) := Int.emod_nonneg _ hQ'.ne'
    have hlt : D x % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos _ hQ'
    let r₀ : Fin Q := ⟨(D x % (Q : ℤ)).toNat, by omega⟩
    have hr₀ : (r₀.val : ℤ) = D x % (Q : ℤ) := by
      simp only [r₀, Int.toNat_of_nonneg hnn]
    rw [Finset.sum_eq_single r₀]
    · simp only [hr₀, ↓reduceIte]
    · intro r _ hne
      have hne' : D x % (Q : ℤ) ≠ (r.val : ℤ) := by
        rw [← hr₀]
        intro h; exact hne (Fin.ext (by omega)).symm
      simp only [hne', ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  unfold uavg
  have hsum : (∑ x : Ω, ((D x : ℝ) - a x) ^ 2) =
      ∑ x : Ω, ∑ r : Fin Q, if D x % (Q : ℤ) = (r.val : ℤ) then ((D x : ℝ) - a x) ^ 2 else 0 :=
    Finset.sum_congr rfl fun x _ => hpt x
  rw [hsum, Finset.sum_comm, Finset.sum_div]

/-- Score reconstructed from signed digits `D : Fin L → ℤ`: `S = ∑_{j < L} 2^j D_j`. -/
def digitScore {L : ℕ} (D : Fin L → ℤ) : ℤ :=
  ∑ j : Fin L, (2 : ℤ) ^ j.val * D j

/-- **Seam 66W, Equation `(5)` + Opus-5.5 `P3-1` (`1 / Q²` divisibility tightening)**:
given signed digits `D_j(x) ∈ [-M, M]` and arbitrary predictors `a_j(x)` decoded in the
observed residue class `r = D_j(x) mod Q`:
1. Union & `L²` certificate `(5)`: `Pr[Ŝ ≠ S] ≤ C ≤ 4 * 𝓡 / Q²`;
2. **Opus-5.5 P3-1 sharpening**: `Q ∣ (S(x) - Ŝ(x))` pointwise, hence
   `Pr[Ŝ ≠ S] ≤ 𝔼[(S - Ŝ)²] / Q²` (saving a factor `Q²` over integer units!);
3. Combined certificate: `Pr[Ŝ ≠ S] ≤ min C (𝔼[(S - Ŝ)²] / Q²)`. -/
theorem global_digit_decoder_certificates {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {L M Q : ℕ} (hQ : 0 < Q)
    (D : Fin L → Ω → ℤ) (a : Fin L → Ω → ℝ)
    (hbound : ∀ j x, -(M : ℤ) ≤ D j x ∧ D j x ≤ (M : ℤ)) :
    let Dhat : Fin L → Ω → ℤ := fun j x => decodeCoset M Q (D j x % (Q : ℤ)) (a j x)
    let S : Ω → ℤ := fun x => digitScore (fun j => D j x)
    let Shat : Ω → ℤ := fun x => digitScore (fun j => Dhat j x)
    let C : ℝ := ∑ j : Fin L, uavg (fun x => ((D j x : ℝ) - (Dhat j x : ℝ)) ^ 2 / (Q : ℝ) ^ 2)
    let R : ℝ := ∑ j : Fin L, uavg (fun x => ((D j x : ℝ) - a j x) ^ 2)
    let prErr : ℝ := uavg (fun x => if Shat x ≠ S x then (1 : ℝ) else 0)
    (∀ x, (Q : ℤ) ∣ (S x - Shat x)) ∧
    prErr ≤ C ∧
    C ≤ 4 * R / (Q : ℝ) ^ 2 ∧
    prErr ≤ uavg (fun x => ((S x : ℝ) - (Shat x : ℝ)) ^ 2 / (Q : ℝ) ^ 2) ∧
    prErr ≤ min C (uavg (fun x => ((S x : ℝ) - (Shat x : ℝ)) ^ 2 / (Q : ℝ) ^ 2)) := by
  intro Dhat S Shat C R prErr
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hDvalid : ∀ j x,
      -(M : ℤ) ≤ D j x ∧ D j x ≤ (M : ℤ) ∧ (Q : ℤ) ∣ (D j x - D j x % (Q : ℤ)) := by
    intro j x
    refine ⟨(hbound j x).1, (hbound j x).2, ?_⟩
    refine ⟨D j x / (Q : ℤ), ?_⟩
    have hdiv := Int.mul_ediv_add_emod (D j x) (Q : ℤ)
    linarith
  -- Pointwise divisibility `Q ∣ (D_j(x) - Dhat_j(x))` and hence `Q ∣ (S(x) - Shat(x))`.
  have hdiv_digit : ∀ j x, (Q : ℤ) ∣ (D j x - Dhat j x) := by
    intro j x
    obtain ⟨_, _, hlo, hhi⟩ := (mem_coset_iff hQ (D j x % (Q : ℤ)) (D j x)).mp (hDvalid j x)
    obtain ⟨_, _, hdiv_hat⟩ := decodeCoset_mem hQ _ (a j x) (hlo.trans hhi)
    have : D j x - Dhat j x = (D j x - D j x % (Q : ℤ)) - (Dhat j x - D j x % (Q : ℤ)) := by ring
    rw [this]
    exact dvd_sub (hDvalid j x).2.2 hdiv_hat
  have hdiv_S : ∀ x, (Q : ℤ) ∣ (S x - Shat x) := by
    intro x
    have hsub : S x - Shat x = ∑ j : Fin L, (2 : ℤ) ^ j.val * (D j x - Dhat j x) := by
      simp only [S, Shat, digitScore, ← Finset.sum_sub_distrib, mul_sub]
    rw [hsub]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hdiv_digit j x) _
  -- Bound 1: `prErr ≤ C` via union bound + `(6)`.
  have hpr_le_C : prErr ≤ C := by
    have hsum_uavg :
        C = uavg (fun x => ∑ j : Fin L, ((D j x : ℝ) - (Dhat j x : ℝ)) ^ 2 / (Q : ℝ) ^ 2) := by
      unfold C uavg
      rw [Finset.sum_comm, Finset.sum_div]
    rw [hsum_uavg]
    apply uavg_mono
    intro x
    by_cases heq : Shat x = S x
    · simp only [ne_eq, heq, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun j _ => by positivity
    · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]
      have hex : ∃ j : Fin L, D j x ≠ Dhat j x := by
        by_contra hall
        push Not at hall
        apply heq
        simp only [S, Shat, digitScore]
        exact Finset.sum_congr rfl fun j _ => by rw [hall j]
      obtain ⟨j₀, hj₀⟩ := hex
      calc
        (1 : ℝ) = (if D j₀ x ≠ Dhat j₀ x then (1 : ℝ) else 0) := by simp [hj₀]
        _ ≤ ((D j₀ x : ℝ) - (Dhat j₀ x : ℝ)) ^ 2 / (Q : ℝ) ^ 2 :=
              (pointwise_digit_error_bound hQ _ _ (a j₀ x) (hDvalid j₀ x)).1
        _ ≤ ∑ j : Fin L, ((D j x : ℝ) - (Dhat j x : ℝ)) ^ 2 / (Q : ℝ) ^ 2 :=
              Finset.single_le_sum (f := fun j : Fin L =>
                ((D j x : ℝ) - (Dhat j x : ℝ)) ^ 2 / (Q : ℝ) ^ 2)
                (fun j _ => by positivity) (Finset.mem_univ j₀)
  -- Bound 2: `C ≤ 4 * R / Q²` from `(6)`.
  have hC_le_R : C ≤ 4 * R / (Q : ℝ) ^ 2 := by
    have hrewrite :
        4 * R / (Q : ℝ) ^ 2 =
          ∑ j : Fin L, uavg (fun x => 4 * ((D j x : ℝ) - a j x) ^ 2 / (Q : ℝ) ^ 2) := by
      unfold R uavg
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc', Finset.mul_sum, div_right_comm, ← Finset.sum_div]
    rw [hrewrite]
    exact Finset.sum_le_sum fun j _ => uavg_mono fun x =>
      (pointwise_digit_error_bound hQ _ _ (a j x) (hDvalid j x)).2
  -- Bound 3 (Opus-5.5 P3-1): `prErr ≤ 𝔼[(S - Ŝ)² / Q²]`.
  have hpr_le_P31 : prErr ≤ uavg (fun x => ((S x : ℝ) - (Shat x : ℝ)) ^ 2 / (Q : ℝ) ^ 2) := by
    apply uavg_mono
    intro x
    by_cases heq : Shat x = S x
    · simp only [ne_eq, heq, not_true_eq_false, ↓reduceIte]; positivity
    · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]
      obtain ⟨m, hm⟩ := hdiv_S x
      have hm_ne : m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hm; exact heq (sub_eq_zero.mp hm).symm
      have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      have hdiff : ((S x : ℝ) - (Shat x : ℝ)) ^ 2 = (Q : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
        have : (S x : ℝ) - (Shat x : ℝ) = (Q : ℝ) * (m : ℝ) := by exact_mod_cast hm
        rw [this]; ring
      rw [hdiff, mul_div_cancel_left₀ _ (by positivity)]
      nlinarith [sq_abs (m : ℝ)]
  exact ⟨hdiv_S, hpr_le_C, hC_le_R, hpr_le_P31, le_min hpr_le_C hpr_le_P31⟩

/-- **Digit-error cancellation witness**: Opus-5.5's `P3-1` certificate `𝔼[(S - Ŝ)²]/Q²` can be
strictly smaller than the per-digit charge `C` — even `0 < 5` — when opposite-sign errors in
adjacent radix-2 positions cancel (`ΔD₀ = 2Q`, `ΔD₁ = -Q`). -/
theorem digit_cancellation_beats_per_digit_charge (Q : ℕ) (hQ : 0 < Q) :
    let D : Fin 2 → ℤ := ![2 * (Q : ℤ), -(Q : ℤ)]
    let Dhat : Fin 2 → ℤ := ![0, 0]
    digitScore D = digitScore Dhat ∧
    ((digitScore D : ℝ) - (digitScore Dhat : ℝ)) ^ 2 / (Q : ℝ) ^ 2 = 0 ∧
    (∑ j : Fin 2, ((D j : ℝ) - (Dhat j : ℝ)) ^ 2 / (Q : ℝ) ^ 2) = 5 := by
  intro D Dhat
  have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hS : digitScore D = digitScore Dhat := by
    simp [digitScore, D, Dhat, Fin.sum_univ_two]
  refine ⟨hS, by simp [hS], ?_⟩
  simp only [Fin.sum_univ_two, D, Dhat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_neg, Int.cast_zero, sub_zero]
  field_simp
  norm_num

/-- **Adaptive-cutoff and pair-CAPP transfer** (Loop 2):
a single score certificate transfers simultaneously to ANY adaptive cutoff function `T(x)` and to
ANY Boolean predicate `P` of a pair of correlated surrogate comparisons with additive error `C₁ + C₂`. -/
theorem adaptive_cutoff_and_pair_transfer {Ω : Type*} [Fintype Ω]
    (S₁ Shat₁ T₁ S₂ Shat₂ T₂ : Ω → ℤ) (P : Bool → Bool → Bool) :
    uavg (fun x => if decide (S₁ x ≥ T₁ x) ≠ decide (Shat₁ x ≥ T₁ x) then (1 : ℝ) else 0) ≤
      uavg (fun x => if Shat₁ x ≠ S₁ x then (1 : ℝ) else 0) ∧
    uavg (fun x =>
      if P (decide (S₁ x ≥ T₁ x)) (decide (S₂ x ≥ T₂ x)) ≠
         P (decide (Shat₁ x ≥ T₁ x)) (decide (Shat₂ x ≥ T₂ x))
      then (1 : ℝ) else 0) ≤
      uavg (fun x => if Shat₁ x ≠ S₁ x then (1 : ℝ) else 0) +
      uavg (fun x => if Shat₂ x ≠ S₂ x then (1 : ℝ) else 0) := by
  refine ⟨uavg_mono fun x => ?_, ?_⟩
  · by_cases h : Shat₁ x = S₁ x
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  · rw [← uavg_add]
    apply uavg_mono
    intro x
    by_cases h1 : Shat₁ x = S₁ x <;> by_cases h2 : Shat₂ x = S₂ x
    · simp [h1, h2]
    · simp only [ne_eq, h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_add]
      split_ifs <;> norm_num
    · simp only [ne_eq, h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]
      split_ifs <;> norm_num
    · simp only [ne_eq, h1, h2, not_false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num

/-! ### Carry and two-word packing bounds at `±M` extremes (Loop 2) -/

lemma sum_two_pow_int (n : ℕ) : (∑ r : Fin n, (2 : ℤ) ^ r.val) = (2 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    rw [ih]
    ring

/-- Shifted non-negative digit `u_j = d_j + M ∈ [0, 2M]` for `d_j ∈ [-M, M]`. -/
def shiftedDigit (M : ℕ) (d : ℤ) : ℤ := d + (M : ℤ)

/-- Shifted block subtotal of width `b` starting at block index `k` (covering digits `k*b .. k*b+b-1`
intersected with `Fin L`). -/
def packedBlock {L : ℕ} (M b : ℕ) (ds : Fin L → ℤ) (k : ℕ) : ℤ :=
  ∑ r : Fin b,
    if h : k * b + r.val < L then
      (2 : ℤ) ^ r.val * shiftedDigit M (ds ⟨k * b + r.val, h⟩)
    else 0

/-- Low packed word: collects `block_k mod 2^b` at bit offset `k * b`. -/
def packedLow {L : ℕ} (M b K : ℕ) (ds : Fin L → ℤ) : ℤ :=
  ∑ k : Fin K, (packedBlock M b ds k.val % (2 : ℤ) ^ b) * (2 : ℤ) ^ (k.val * b)

/-- High packed word: collects `block_k / 2^b` at bit offset `(k + 1) * b`. -/
def packedHigh {L : ℕ} (M b K : ℕ) (ds : Fin L → ℤ) : ℤ :=
  ∑ k : Fin K, (packedBlock M b ds k.val / (2 : ℤ) ^ b) * (2 : ℤ) ^ ((k.val + 1) * b)

/-- **Exact carry/packing block bounds at `±M` extremes**:
when `2M < 2^b` (i.e. `b ≥ ⌈log₂(2M + 1)⌉`), every shifted block subtotal satisfies:
1. `0 ≤ block_k ≤ 2M (2^b - 1) < 2^(2b)` (with `0` attained at `ds ≡ -M` and `2M(2^b - 1)` attained
   on any full block at `ds ≡ +M`),
2. Both halves fit strictly in disjoint `b`-bit lanes: `0 ≤ block_k % 2^b < 2^b` and
   `0 ≤ block_k / 2^b < 2^b` (in fact `block_k / 2^b ≤ 2^b - 2`!). -/
theorem packedBlock_bounds {L M b : ℕ} (hfit : 2 * M < 2 ^ b)
    (ds : Fin L → ℤ) (hds : ∀ j, -(M : ℤ) ≤ ds j ∧ ds j ≤ (M : ℤ)) (k : ℕ) :
    0 ≤ packedBlock M b ds k ∧
    packedBlock M b ds k ≤ 2 * (M : ℤ) * ((2 : ℤ) ^ b - 1) ∧
    packedBlock M b ds k < (2 : ℤ) ^ (2 * b) ∧
    0 ≤ packedBlock M b ds k % (2 : ℤ) ^ b ∧
    packedBlock M b ds k % (2 : ℤ) ^ b < (2 : ℤ) ^ b ∧
    0 ≤ packedBlock M b ds k / (2 : ℤ) ^ b ∧
    packedBlock M b ds k / (2 : ℤ) ^ b < (2 : ℤ) ^ b := by
  have h2b_pos : (0 : ℤ) < (2 : ℤ) ^ b := by positivity
  have hgeom : (∑ r : Fin b, (2 : ℤ) ^ r.val) = (2 : ℤ) ^ b - 1 := sum_two_pow_int b
  have hlo : 0 ≤ packedBlock M b ds k := by
    apply Finset.sum_nonneg
    intro r _
    split_ifs with h
    · have hu : 0 ≤ shiftedDigit M (ds ⟨k * b + r.val, h⟩) := by
        unfold shiftedDigit; linarith [(hds ⟨k * b + r.val, h⟩).1]
      exact mul_nonneg (by positivity) hu
    · exact le_rfl
  have hhi : packedBlock M b ds k ≤ 2 * (M : ℤ) * ((2 : ℤ) ^ b - 1) := by
    calc
      packedBlock M b ds k
          ≤ ∑ r : Fin b, (2 : ℤ) ^ r.val * (2 * (M : ℤ)) := by
            apply Finset.sum_le_sum
            intro r _
            split_ifs with h
            · have hu : shiftedDigit M (ds ⟨k * b + r.val, h⟩) ≤ 2 * (M : ℤ) := by
                unfold shiftedDigit; linarith [(hds ⟨k * b + r.val, h⟩).2]
              exact mul_le_mul_of_nonneg_left hu (by positivity)
            · positivity
      _ = (∑ r : Fin b, (2 : ℤ) ^ r.val) * (2 * (M : ℤ)) := by rw [← Finset.sum_mul]
      _ = 2 * (M : ℤ) * ((2 : ℤ) ^ b - 1) := by rw [hgeom]; ring
  have h2M : 2 * (M : ℤ) ≤ (2 : ℤ) ^ b - 1 := by
    have : (2 * M : ℤ) < (2 : ℤ) ^ b := by exact_mod_cast hfit
    omega
  have hlt2b : packedBlock M b ds k < (2 : ℤ) ^ (2 * b) := by
    have hpow : (2 : ℤ) ^ (2 * b) = (2 : ℤ) ^ b * (2 : ℤ) ^ b := by
      rw [two_mul, pow_add]
    rw [hpow]
    nlinarith
  have hmod_lo : 0 ≤ packedBlock M b ds k % (2 : ℤ) ^ b := Int.emod_nonneg _ h2b_pos.ne'
  have hmod_hi : packedBlock M b ds k % (2 : ℤ) ^ b < (2 : ℤ) ^ b := Int.emod_lt_of_pos _ h2b_pos
  have hdiv_lo : 0 ≤ packedBlock M b ds k / (2 : ℤ) ^ b := Int.ediv_nonneg hlo h2b_pos.le
  have hdiv_hi : packedBlock M b ds k / (2 : ℤ) ^ b < (2 : ℤ) ^ b := by
    rw [Int.ediv_lt_iff_lt_mul h2b_pos]
    have hpow : (2 : ℤ) ^ b * (2 : ℤ) ^ b = (2 : ℤ) ^ (2 * b) := by rw [two_mul, pow_add]
    rw [hpow]
    exact hlt2b
  exact ⟨hlo, hhi, hlt2b, hmod_lo, hmod_hi, hdiv_lo, hdiv_hi⟩

/-- Sharpness of the block packing bounds at the all-`(-M)` and all-`(+M)` extremes. -/
theorem packedBlock_extremes_attained {L M b k : ℕ} (hfull : (k + 1) * b ≤ L) :
    packedBlock M b (fun _ : Fin L => -(M : ℤ)) k = 0 ∧
    packedBlock M b (fun _ : Fin L => (M : ℤ)) k = 2 * (M : ℤ) * ((2 : ℤ) ^ b - 1) := by
  have hgeom : (∑ r : Fin b, (2 : ℤ) ^ r.val) = (2 : ℤ) ^ b - 1 := sum_two_pow_int b
  refine ⟨?_, ?_⟩
  · unfold packedBlock shiftedDigit
    apply Finset.sum_eq_zero
    intro r _
    split_ifs <;> ring
  · unfold packedBlock shiftedDigit
    calc
      (∑ r : Fin b, if h : k * b + r.val < L then (2 : ℤ) ^ r.val * ((M : ℤ) + (M : ℤ)) else 0)
          = ∑ r : Fin b, (2 : ℤ) ^ r.val * (2 * (M : ℤ)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hr : k * b + r.val < L := by
              have := r.isLt; nlinarith
            simp only [hr, ↓reduceDIte]; ring
      _ = (∑ r : Fin b, (2 : ℤ) ^ r.val) * (2 * (M : ℤ)) := by rw [← Finset.sum_mul]
      _ = 2 * (M : ℤ) * ((2 : ℤ) ^ b - 1) := by rw [hgeom]; ring

/-- **Exact two-word reconstruction identity**: for any `L` signed digits, block width `b ≥ 1`,
and block count `K` covering `L ≤ K * b`,
```
  packedLow + packedHigh - M * (2^L - 1) = ∑_{j < L} 2^j ds_j.
```
-/
theorem packed_two_word_reconstruction {L M b K : ℕ} (hb : 0 < b) (hcov : L ≤ K * b)
    (ds : Fin L → ℤ) :
    packedLow M b K ds + packedHigh M b K ds - (M : ℤ) * ((2 : ℤ) ^ L - 1) =
      digitScore ds := by
  -- Step 1: `packedLow + packedHigh = ∑ k : Fin K, packedBlock k * 2^(k*b)`.
  have hLH : packedLow M b K ds + packedHigh M b K ds =
      ∑ k : Fin K, packedBlock M b ds k.val * (2 : ℤ) ^ (k.val * b) := by
    unfold packedLow packedHigh
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : (2 : ℤ) ^ ((k.val + 1) * b) = (2 : ℤ) ^ b * (2 : ℤ) ^ (k.val * b) := by
      rw [← pow_add]; congr 1; ring
    have hdiv := Int.mul_ediv_add_emod (packedBlock M b ds k.val) ((2 : ℤ) ^ b)
    rw [hpow]
    linear_combination (2 : ℤ) ^ (k.val * b) * hdiv
  -- Step 2: Extend by zero past `L` and collapse `(k, r) ↦ k * b + r` onto `range (K * b)`.
  let g : ℕ → ℤ := fun j =>
    if h : j < L then (2 : ℤ) ^ j * shiftedDigit M (ds ⟨j, h⟩) else 0
  have hblocks :
      (∑ k : Fin K, packedBlock M b ds k.val * (2 : ℤ) ^ (k.val * b)) =
        ∑ j : Fin L, (2 : ℤ) ^ j.val * shiftedDigit M (ds j) := by
    have h1 : (∑ k : Fin K, packedBlock M b ds k.val * (2 : ℤ) ^ (k.val * b)) =
        ∑ p : Fin K × Fin b, g (p.1.val * b + p.2.val) := by
      unfold packedBlock
      simp_rw [Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [g]
      split_ifs with h
      · rw [pow_add]; ring
      · ring
    have h2 : (∑ p : Fin K × Fin b, g (p.1.val * b + p.2.val)) =
        ∑ n ∈ Finset.range (K * b), g n := by
      refine Finset.sum_nbij (fun p : Fin K × Fin b => p.1.val * b + p.2.val) ?_ ?_ ?_ ?_
      · intro p _
        rw [Finset.mem_range]
        have hk : p.1.val + 1 ≤ K := p.1.isLt
        have hr : p.2.val < b := p.2.isLt
        nlinarith
      · intro p₁ _ p₂ _ heq
        dsimp only at heq
        have h1d : (p₁.1.val * b + p₁.2.val) / b = p₁.1.val := by
          rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt p₁.2.isLt, add_zero]
        have h2d : (p₂.1.val * b + p₂.2.val) / b = p₂.1.val := by
          rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt p₂.2.isLt, add_zero]
        have h1m : (p₁.1.val * b + p₁.2.val) % b = p₁.2.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p₁.2.isLt]
        have h2m : (p₂.1.val * b + p₂.2.val) % b = p₂.2.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p₂.2.isLt]
        exact Prod.ext (Fin.ext (by rw [← h1d, ← h2d, heq])) (Fin.ext (by rw [← h1m, ← h2m, heq]))
      · intro n hn
        rw [Finset.mem_coe, Finset.mem_range] at hn
        have hdiv : n / b < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hn)
        have hmod : n % b < b := Nat.mod_lt n hb
        refine ⟨(⟨n / b, hdiv⟩, ⟨n % b, hmod⟩), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        dsimp only
        rw [mul_comm, Nat.div_add_mod]
      · intro _ _; rfl
    have h3 : (∑ n ∈ Finset.range (K * b), g n) = ∑ n ∈ Finset.range L, g n := by
      refine (Finset.sum_subset (Finset.range_mono hcov) ?_).symm
      intro n _ hnL
      rw [Finset.mem_range] at hnL
      simp [g, hnL]
    have h4 : (∑ n ∈ Finset.range L, g n) = ∑ j : Fin L, (2 : ℤ) ^ j.val * shiftedDigit M (ds j) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [g, j.isLt]
    rw [h1, h2, h3, h4]
  -- Step 3: Subtract `M * (2^L - 1) = ∑_{j < L} 2^j * M`.
  have hgeom : (∑ j : Fin L, (2 : ℤ) ^ j.val) = (2 : ℤ) ^ L - 1 := sum_two_pow_int L
  rw [hLH, hblocks]
  unfold digitScore shiftedDigit
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hgeom]
  ring

/-- **Loop 3 alternating-sum gap lemma (`(7)`)**: for any affine predictor `α x + β y + γ`
on a single pair `(x, y) ∈ {0, 1}²`, the residual `r(x, y) = x*y - α*x - β*y - γ` has
alternating sum `r(0,0) - r(1,0) - r(0,1) + r(1,1) = 1`, hence range `max r - min r ≥ 1 / 2`,
attained with equality at `α = β = 1 / 2`. -/
theorem pair_alternating_sum_range (α β γ : ℝ) :
    let r : Bool → Bool → ℝ := fun x y => b01 x * b01 y - α * b01 x - β * b01 y - γ
    let rmax := max (max (r false false) (r true false)) (max (r false true) (r true true))
    let rmin := min (min (r false false) (r true false)) (min (r false true) (r true true))
    r false false - r true false - r false true + r true true = 1 ∧
    1 / 2 ≤ rmax - rmin := by
  intro r rmax rmin
  have halt : r false false - r true false - r false true + r true true = 1 := by
    simp [r, b01]; ring
  refine ⟨halt, ?_⟩
  have h00_le : r false false ≤ rmax := (le_max_left _ _).trans (le_max_left _ _)
  have h11_le : r true true ≤ rmax := (le_max_right _ _).trans (le_max_right _ _)
  have h10_ge : rmin ≤ r true false := (min_le_left _ _).trans (min_le_right _ _)
  have h01_ge : rmin ≤ r false true := (min_le_right _ _).trans (min_le_left _ _)
  linarith

/-- Sharpness witness for `pair_alternating_sum_range`: `α = β = 1/2, γ = 0` achieves range `1/2`. -/
theorem pair_alternating_sum_range_sharp :
    let r : Bool → Bool → ℝ := fun x y => b01 x * b01 y - (1 / 2) * b01 x - (1 / 2) * b01 y
    let rmax := max (max (r false false) (r true false)) (max (r false true) (r true true))
    let rmin := min (min (r false false) (r true false)) (min (r false true) (r true true))
    rmax - rmin = 1 / 2 := by
  intro r rmax rmin
  have h00 : r false false = 0 := by simp [r, b01]
  have h10 : r true false = -1 / 2 := by simp [r, b01]; norm_num
  have h01 : r false true = -1 / 2 := by simp [r, b01]; norm_num
  have h11 : r true true = 0 := by simp [r, b01]; norm_num
  simp only [rmax, rmin, h00, h10, h01, h11]
  norm_num

end DigitDecoder

/-! ## Section 4 · Real Rectangular Spectral Nuclear Norm & Pinched-Block Inequality -/

section NuclearNorm

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Exact spectral nuclear norm `‖M‖_* = ∑_i √(λ_i(M Mᵀ))` of a real rectangular matrix,
defined via Mathlib's Hermitian spectral theorem on `M * Mᴴ`. -/
def nuclearNorm [DecidableEq ι] (M : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues i)

lemma nuclearNorm_nonneg [DecidableEq ι] (M : Matrix ι κ ℝ) : 0 ≤ nuclearNorm M :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma norm_sq_eq_dotProduct {α : Type*} [Fintype α] (v : α → ℝ) :
    ‖(EuclideanSpace.equiv α ℝ).symm v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

lemma dotProduct_mulVec_transpose (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    (Mᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma sum_dotProduct_fn {α τ : Type*} [Fintype α] (s : Finset τ) (f : τ → α → ℝ) (y : α → ℝ) :
    (∑ t ∈ s, f t) ⬝ᵥ y = ∑ t ∈ s, (f t ⬝ᵥ y) := by
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma dotProduct_sum_fn {α τ : Type*} [Fintype α] (x : α → ℝ) (s : Finset τ) (g : τ → α → ℝ) :
    x ⬝ᵥ (∑ t ∈ s, g t) = ∑ t ∈ s, (x ⬝ᵥ g t) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Trace of any square real matrix expressed in an orthonormal eigenbasis of a Hermitian matrix. -/
lemma trace_eq_sum_eigenvectorBasis [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (A : Matrix ι ι ℝ) :
    Matrix.trace A =
      ∑ i : ι, (⇑(hH.eigenvectorBasis i)) ⬝ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis i)) := by
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  calc
    Matrix.trace A = Matrix.trace (U * Uᵀ * A) := by rw [hUUt, Matrix.one_mul]
    _ = Matrix.trace (Uᵀ * A * U) := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = ∑ i : ι, (Uᵀ * A * U) i i := rfl
    _ = ∑ i : ι, (⇑(hH.eigenvectorBasis i)) ⬝ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          simp only [dotProduct, Matrix.transpose_apply, Matrix.mul_apply, Matrix.mulVec]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [U, Matrix.IsHermitian.eigenvectorUnitary_apply]

/-- For the orthonormal eigenbasis `{u_i}` of `M Mᵀ`, `⟪Mᵀ u_i, Mᵀ u_j⟫ = λ_j δ_{ij}`. -/
lemma dotProduct_transpose_mulVec_eigenvector [DecidableEq ι] (M : Matrix ι κ ℝ) (i j : ι) :
    let hMM := Matrix.isHermitian_mul_conjTranspose_self M
    let u := hMM.eigenvectorBasis
    (Mᵀ *ᵥ ⇑(u i)) ⬝ᵥ (Mᵀ *ᵥ ⇑(u j)) = if i = j then hMM.eigenvalues i else 0 := by
  intro hMM u
  have heig := hMM.mulVec_eigenvectorBasis j
  have hMM_eq : M * Mᴴ = M * Mᵀ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  calc
    (Mᵀ *ᵥ ⇑(u i)) ⬝ᵥ (Mᵀ *ᵥ ⇑(u j))
        = (⇑(u i)) ⬝ᵥ (M *ᵥ (Mᵀ *ᵥ ⇑(u j))) := dotProduct_mulVec_transpose M _ _
    _ = (⇑(u i)) ⬝ᵥ ((M * Mᴴ) *ᵥ ⇑(u j)) := by
          rw [hMM_eq, Matrix.mulVec_mulVec]
    _ = (⇑(u i)) ⬝ᵥ ((hMM.eigenvalues j) • ⇑(u j)) := by rw [heig]
    _ = hMM.eigenvalues j * ((⇑(u i)) ⬝ᵥ (⇑(u j))) := by rw [dotProduct_smul, smul_eq_mul]
    _ = hMM.eigenvalues j * ⟪u j, u i⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    _ = if i = j then hMM.eigenvalues i else 0 := by
          rw [orthonormal_iff_ite.mp u.orthonormal j i]
          by_cases h : i = j
          · subst h; simp
          · have h' : j ≠ i := Ne.symm h
            simp [h, h']

/-- Euclidean norm of `Mᵀ *ᵥ u_i` equals `√(λ_i(M Mᵀ))`. -/
lemma norm_transpose_mulVec_eigenvector [DecidableEq ι] (M : Matrix ι κ ℝ) (i : ι) :
    let hMM := Matrix.isHermitian_mul_conjTranspose_self M
    ‖(EuclideanSpace.equiv κ ℝ).symm (Mᵀ *ᵥ ⇑(hMM.eigenvectorBasis i))‖ =
      Real.sqrt (hMM.eigenvalues i) := by
  intro hMM
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_dotProduct,
    dotProduct_transpose_mulVec_eigenvector]
  simp

/-- **Von Neumann trace duality (upper bound)**: for EVERY real matrix `Q` with Euclidean
operator norm `‖Q‖ ≤ 1`, `tr(Qᵀ M) ≤ ‖M‖_*`. -/
theorem trace_le_nuclearNorm [DecidableEq ι] [DecidableEq κ]
    (M Q : Matrix ι κ ℝ) (hQ : ‖Q‖ ≤ 1) :
    Matrix.trace (Qᵀ * M) ≤ nuclearNorm M := by
  let hMM := Matrix.isHermitian_mul_conjTranspose_self M
  let u := hMM.eigenvectorBasis
  rw [Matrix.trace_mul_comm, trace_eq_sum_eigenvectorBasis hMM (M * Qᵀ)]
  unfold nuclearNorm
  apply Finset.sum_le_sum
  intro i _
  let vM : EuclideanSpace ℝ κ := (EuclideanSpace.equiv κ ℝ).symm (Mᵀ *ᵥ ⇑(u i))
  let vQ : EuclideanSpace ℝ κ := (EuclideanSpace.equiv κ ℝ).symm (Qᵀ *ᵥ ⇑(u i))
  have hterm : (⇑(u i)) ⬝ᵥ ((M * Qᵀ) *ᵥ ⇑(u i)) = ⟪vM, vQ⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (⇑(u i)) ⬝ᵥ ((M * Qᵀ) *ᵥ ⇑(u i)) = (Qᵀ *ᵥ ⇑(u i)) ⬝ᵥ (Mᵀ *ᵥ ⇑(u i))
    rw [dotProduct_comm (Qᵀ *ᵥ ⇑(u i)), dotProduct_mulVec_transpose, Matrix.mulVec_mulVec]
  have hvM : ‖vM‖ = Real.sqrt (hMM.eigenvalues i) := norm_transpose_mulVec_eigenvector M i
  have hvQ : ‖vQ‖ ≤ 1 := by
    have h1 := Matrix.l2_opNorm_mulVec Qᵀ (u i)
    rw [u.orthonormal.1 i, mul_one, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose] at h1
    exact h1.trans hQ
  calc
    (⇑(u i)) ⬝ᵥ ((M * Qᵀ) *ᵥ ⇑(u i)) = ⟪vM, vQ⟫ := hterm
    _ ≤ ‖vM‖ * ‖vQ‖ := real_inner_le_norm vM vQ
    _ ≤ ‖vM‖ * 1 := mul_le_mul_of_nonneg_left hvQ (norm_nonneg _)
    _ = Real.sqrt (hMM.eigenvalues i) := by rw [mul_one, hvM]

/-- **Exact dual witness attainment**: for EVERY real matrix `M`, there exists `Q` with `‖Q‖ ≤ 1`
and `tr(Qᵀ M) = ‖M‖_*`. -/
theorem exists_dual_nuclearNorm [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ) :
    ∃ Q : Matrix ι κ ℝ, ‖Q‖ ≤ 1 ∧ Matrix.trace (Qᵀ * M) = nuclearNorm M := by
  let hMM := Matrix.isHermitian_mul_conjTranspose_self M
  let u := hMM.eigenvectorBasis
  let ev : ι → ℝ := hMM.eigenvalues
  let v : ι → EuclideanSpace ℝ κ := fun i =>
    if ev i = 0 then 0
    else (Real.sqrt (ev i))⁻¹ • (EuclideanSpace.equiv κ ℝ).symm (Mᵀ *ᵥ ⇑(u i))
  have hv_inner : ∀ i j : ι, ⟪v i, v j⟫ = if i = j ∧ ev i ≠ 0 then 1 else 0 := by
    intro i j
    by_cases hi : ev i = 0
    · simp [v, hi]
    · by_cases hj : ev j = 0
      · have hne : ¬(i = j ∧ ev i ≠ 0) := by rintro ⟨rfl, _⟩; exact hi hj
        simp [v, hj, hne]
      · simp only [v, hi, hj, ↓reduceIte, inner_smul_left, inner_smul_right, conj_trivial]
        have hdot :
            ⟪(EuclideanSpace.equiv κ ℝ).symm (Mᵀ *ᵥ ⇑(u i)),
             (EuclideanSpace.equiv κ ℝ).symm (Mᵀ *ᵥ ⇑(u j))⟫ =
              if i = j then ev i else 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
          exact dotProduct_transpose_mulVec_eigenvector M i j
        rw [hdot]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, hi, ne_eq, not_false_eq_true, and_self]
          have hnn : 0 ≤ ev i := Matrix.eigenvalues_self_mul_conjTranspose_nonneg M i
          have hpos : 0 < Real.sqrt (ev i) := Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hi))
          rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hnn, inv_mul_cancel₀ hi]
        · simp [hij]
  let Q : Matrix ι κ ℝ := Matrix.of fun a b => ∑ i : ι, (u i).ofLp a * (v i).ofLp b
  refine ⟨Q, ?_, ?_⟩
  · -- Operator norm bound `‖Q‖ ≤ 1` via Parseval on `u` + Bessel on `v`.
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    have hQx : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Q x) =
        ∑ i : ι, ⟪v i, x⟫ • u i := by
      ext a
      change (Q *ᵥ x.ofLp) a = (∑ i : ι, ⟪v i, x⟫ • u i).ofLp a
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply, Finset.sum_mul,
        WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hQx]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    -- `‖∑ i, ⟪v i, x⟫ • u i‖² = ∑ i, ⟪v i, x⟫²`.
    have hlhs : ‖∑ i : ι, ⟪v i, x⟫ • u i‖ ^ 2 = ∑ i : ι, ⟪v i, x⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      calc
        ∑ j : ι, ⟪⟪v i, x⟫ • u i, ⟪v j, x⟫ • u j⟫
            = ∑ j : ι, if i = j then ⟪v i, x⟫ ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [inner_smul_left, inner_smul_right, conj_trivial,
                orthonormal_iff_ite.mp u.orthonormal i j]
              split_ifs with h
              · subst h; ring
              · ring
        _ = ⟪v i, x⟫ ^ 2 := by simp
    -- Bessel inequality: `∑ i, ⟪v i, x⟫² ≤ ‖x‖²` from `0 ≤ ‖x - ∑ i, ⟪v i, x⟫ • v i‖²`.
    have hbessel : ∑ i : ι, ⟪v i, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
      let y : EuclideanSpace ℝ κ := ∑ i : ι, ⟪v i, x⟫ • v i
      have h0 : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
      have hexp : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm y x, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
      have hxy : ⟪x, y⟫ = ∑ i : ι, ⟪v i, x⟫ ^ 2 := by
        simp only [y, inner_sum, inner_smul_right, real_inner_comm x]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hyy : ‖y‖ ^ 2 ≤ ∑ i : ι, ⟪v i, x⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [y, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial,
          hv_inner]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        calc
          (∑ j : ι, ⟪v i, x⟫ * (⟪v j, x⟫ * if j = i ∧ ev j ≠ 0 then 1 else 0))
              = ⟪v i, x⟫ * (⟪v i, x⟫ * if ev i ≠ 0 then 1 else 0) := by
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ i) h
          _ ≤ ⟪v i, x⟫ ^ 2 := by
                split_ifs <;> nlinarith [sq_nonneg ⟪v i, x⟫]
      linarith
    rw [hlhs]
    exact hbessel
  · -- Trace equality `tr(Qᵀ M) = ∑ √(ev i) = nuclearNorm M`.
    have htr : Matrix.trace (Qᵀ * M) = ∑ i : ι, (v i).ofLp ⬝ᵥ (Mᵀ *ᵥ ⇑(u i)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Q,
        Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc
        ∑ a : ι, ∑ b : κ, ∑ i : ι, (u i).ofLp a * (v i).ofLp b * M a b
            = ∑ a : ι, ∑ i : ι, ∑ b : κ, (u i).ofLp a * (v i).ofLp b * M a b :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : ι, ∑ a : ι, ∑ b : κ, (u i).ofLp a * (v i).ofLp b * M a b := Finset.sum_comm
        _ = ∑ i : ι, (v i).ofLp ⬝ᵥ (Mᵀ *ᵥ ⇑(u i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    rw [htr]
    unfold nuclearNorm
    refine Finset.sum_congr rfl fun i _ => ?_
    change (v i).ofLp ⬝ᵥ (Mᵀ *ᵥ ⇑(u i)) = Real.sqrt (ev i)
    by_cases hi : ev i = 0
    · simp only [v, hi, ↓reduceIte, WithLp.ofLp_zero, zero_dotProduct, Real.sqrt_zero]
    · simp only [v, hi, ↓reduceIte, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
      have hdot : (Mᵀ *ᵥ ⇑(u i)) ⬝ᵥ (Mᵀ *ᵥ ⇑(u i)) = ev i := by
        simpa [u, ev, hMM] using dotProduct_transpose_mulVec_eigenvector M i i
      have hnn : 0 ≤ ev i := Matrix.eigenvalues_self_mul_conjTranspose_nonneg M i
      have hpos : 0 < Real.sqrt (ev i) := Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hi))
      change (Real.sqrt (ev i))⁻¹ * ((Mᵀ *ᵥ ⇑(u i)) ⬝ᵥ (Mᵀ *ᵥ ⇑(u i))) = Real.sqrt (ev i)
      rw [hdot]
      have hsq : Real.sqrt (ev i) ^ 2 = ev i := Real.sq_sqrt hnn
      field_simp
      linarith

/-- Triangle inequality for the spectral nuclear norm. -/
theorem nuclearNorm_add_le [DecidableEq ι] [DecidableEq κ] (A B : Matrix ι κ ℝ) :
    nuclearNorm (A + B) ≤ nuclearNorm A + nuclearNorm B := by
  obtain ⟨Q, hQ, htr⟩ := exists_dual_nuclearNorm (A + B)
  rw [← htr, Matrix.mul_add, Matrix.trace_add]
  exact add_le_add (trace_le_nuclearNorm A Q hQ) (trace_le_nuclearNorm B Q hQ)

/-- Homogeneity of the spectral nuclear norm: `‖c • M‖_* = |c| * ‖M‖_*`. -/
theorem nuclearNorm_smul [DecidableEq ι] [DecidableEq κ] (c : ℝ) (M : Matrix ι κ ℝ) :
    nuclearNorm (c • M) = |c| * nuclearNorm M := by
  apply le_antisymm
  · obtain ⟨Q, hQ, htr⟩ := exists_dual_nuclearNorm (c • M)
    rw [← htr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (trace_le_nuclearNorm M Q hQ) hc
    · push Not at hc
      rw [abs_of_neg hc]
      have hQn : ‖-Q‖ ≤ 1 := by simpa using hQ
      have hle := trace_le_nuclearNorm M (-Q) hQn
      rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg] at hle
      nlinarith
  · obtain ⟨Q, hQ, htr⟩ := exists_dual_nuclearNorm M
    by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc, ← htr]
      have h := trace_le_nuclearNorm (c • M) Q hQ
      simpa [Matrix.mul_smul, Matrix.trace_smul] using h
    · push Not at hc
      rw [abs_of_neg hc, ← htr]
      have hQn : ‖-Q‖ ≤ 1 := by simpa using hQ
      have h := trace_le_nuclearNorm (c • M) (-Q) hQn
      simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.trace_neg,
        Matrix.trace_smul, smul_eq_mul] at h
      linarith

/-- Finite subadditivity of the spectral nuclear norm. -/
theorem nuclearNorm_sum_le {τ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset τ) (F : τ → Matrix ι κ ℝ) :
    nuclearNorm (∑ t ∈ s, F t) ≤ ∑ t ∈ s, nuclearNorm (F t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : nuclearNorm (0 : Matrix ι κ ℝ) = 0 := by
      have h := nuclearNorm_smul (0 : ℝ) (0 : Matrix ι κ ℝ)
      rw [zero_smul, abs_zero, zero_mul] at h
      exact h
    rw [Finset.sum_empty, Finset.sum_empty, h0]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nuclearNorm_add_le (F a) (∑ x ∈ s, F x)).trans (add_le_add le_rfl ih)

/-- Rank-1 nuclear norm bound: `‖x yᵀ‖_* ≤ ‖x‖₂ ‖y‖₂`. -/
theorem nuclearNorm_rankOne_le [DecidableEq ι] [DecidableEq κ] (x : ι → ℝ) (y : κ → ℝ) :
    nuclearNorm (Matrix.of fun i j => x i * y j) ≤
      Real.sqrt (∑ i : ι, x i ^ 2) * Real.sqrt (∑ j : κ, y j ^ 2) := by
  let M : Matrix ι κ ℝ := Matrix.of fun i j => x i * y j
  obtain ⟨Q, hQ, htr⟩ := exists_dual_nuclearNorm M
  rw [← htr]
  let ex : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm x
  let ey : EuclideanSpace ℝ κ := (EuclideanSpace.equiv κ ℝ).symm y
  have htr_eq : Matrix.trace (Qᵀ * M) = ⟪ex, (EuclideanSpace.equiv ι ℝ).symm (Q *ᵥ y)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change Matrix.trace (Qᵀ * M) = (Q *ᵥ y) ⬝ᵥ x
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, M,
      Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hnorm_ex : ‖ex‖ = Real.sqrt (∑ i : ι, x i ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_dotProduct]
    congr 1; simp [dotProduct, sq]
  have hnorm_ey : ‖ey‖ = Real.sqrt (∑ j : κ, y j ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_dotProduct]
    congr 1; simp [dotProduct, sq]
  calc
    Matrix.trace (Qᵀ * M) = ⟪ex, (EuclideanSpace.equiv ι ℝ).symm (Q *ᵥ y)⟫ := htr_eq
    _ ≤ ‖ex‖ * ‖(EuclideanSpace.equiv ι ℝ).symm (Q *ᵥ y)‖ := real_inner_le_norm _ _
    _ ≤ ‖ex‖ * (‖Q‖ * ‖ey‖) := mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec Q ey) (norm_nonneg _)
    _ ≤ ‖ex‖ * (1 * ‖ey‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)) (norm_nonneg _)
    _ = Real.sqrt (∑ i : ι, x i ^ 2) * Real.sqrt (∑ j : κ, y j ^ 2) := by
          rw [one_mul, hnorm_ex, hnorm_ey]

/-- **Complex rank-1 atom bound (Loop 4)**: the real part `Re(a_i b_j)` of any complex rank-1
product with `‖a_i‖ ≤ 1, ‖b_j‖ ≤ 1` has real nuclear norm at most `√(|ι| |κ|)`, hence normalized
nuclear norm at most `1`. -/
theorem nuclearNorm_complex_rankOne_re_le [DecidableEq ι] [DecidableEq κ]
    (a : ι → ℂ) (b : κ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    nuclearNorm (Matrix.of fun i j => (a i * b j).re) ≤
      Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by
  let R₁ : Matrix ι κ ℝ := Matrix.of fun i j => (a i).re * (b j).re
  let R₂ : Matrix ι κ ℝ := Matrix.of fun i j => (-(a i).im) * (b j).im
  have hsplit : (Matrix.of fun i j => (a i * b j).re) = R₁ + R₂ := by
    ext i j; simp [R₁, R₂, Complex.mul_re]; ring
  rw [hsplit]
  have h1 := nuclearNorm_rankOne_le (fun i => (a i).re) (fun j => (b j).re)
  have h2 := nuclearNorm_rankOne_le (fun i => -(a i).im) (fun j => (b j).im)
  have hcs :
      Real.sqrt (∑ i : ι, (a i).re ^ 2) * Real.sqrt (∑ j : κ, (b j).re ^ 2) +
      Real.sqrt (∑ i : ι, (-(a i).im) ^ 2) * Real.sqrt (∑ j : κ, (b j).im ^ 2) ≤
      Real.sqrt ((∑ i : ι, ((a i).re ^ 2 + (a i).im ^ 2)) *
                 (∑ j : κ, ((b j).re ^ 2 + (b j).im ^ 2))) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity))]
    set A1 := Real.sqrt (∑ i : ι, (a i).re ^ 2)
    set A2 := Real.sqrt (∑ i : ι, (a i).im ^ 2)
    set B1 := Real.sqrt (∑ j : κ, (b j).re ^ 2)
    set B2 := Real.sqrt (∑ j : κ, (b j).im ^ 2)
    have hneg : ∑ i : ι, (-(a i).im) ^ 2 = ∑ i : ι, (a i).im ^ 2 := by
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hneg]
    have hA1 : A1 ^ 2 = ∑ i : ι, (a i).re ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hA2 : A2 ^ 2 = ∑ i : ι, (a i).im ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hB1 : B1 ^ 2 = ∑ j : κ, (b j).re ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hB2 : B2 ^ 2 = ∑ j : κ, (b j).im ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    change (A1 * B1 + A2 * B2) ^ 2 ≤
      (∑ i : ι, ((a i).re ^ 2 + (a i).im ^ 2)) * (∑ j : κ, ((b j).re ^ 2 + (b j).im ^ 2))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hA1, ← hA2, ← hB1, ← hB2]
    nlinarith [sq_nonneg (A1 * B2 - A2 * B1)]
  have hnormA : ∑ i : ι, ((a i).re ^ 2 + (a i).im ^ 2) ≤ (Fintype.card ι : ℝ) := by
    calc
      ∑ i : ι, ((a i).re ^ 2 + (a i).im ^ 2)
          = ∑ i : ι, ‖a i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by
              rw [Complex.sq_norm, Complex.normSq_apply]; ring
      _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            nlinarith [ha i, norm_nonneg (a i)]
      _ = (Fintype.card ι : ℝ) := by simp
  have hnormB : ∑ j : κ, ((b j).re ^ 2 + (b j).im ^ 2) ≤ (Fintype.card κ : ℝ) := by
    calc
      ∑ j : κ, ((b j).re ^ 2 + (b j).im ^ 2)
          = ∑ j : κ, ‖b j‖ ^ 2 := Finset.sum_congr rfl fun j _ => by
              rw [Complex.sq_norm, Complex.normSq_apply]; ring
      _ ≤ ∑ _j : κ, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            nlinarith [hb j, norm_nonneg (b j)]
      _ = (Fintype.card κ : ℝ) := by simp
  calc
    nuclearNorm (R₁ + R₂) ≤ nuclearNorm R₁ + nuclearNorm R₂ := nuclearNorm_add_le R₁ R₂
    _ ≤ _ := add_le_add h1 h2
    _ ≤ Real.sqrt ((∑ i : ι, ((a i).re ^ 2 + (a i).im ^ 2)) *
                   (∑ j : κ, ((b j).re ^ 2 + (b j).im ^ 2))) := hcs
    _ ≤ Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul hnormA hnormB
            (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _))

/-- Exact nuclear norm of a scaled isometric block: if `M * Mᵀ = c² • P` for a symmetric
idempotent `P` (`Pᵀ = P`, `P * P = P`), then `‖M‖_* = |c| * tr(P)`. -/
theorem nuclearNorm_of_mul_transpose_eq_sq_smul_proj [DecidableEq ι]
    (M : Matrix ι κ ℝ) (c : ℝ) (P : Matrix ι ι ℝ)
    (hPidem : P * P = P) (hMM : M * Mᵀ = (c ^ 2) • P) :
    nuclearNorm M = |c| * Matrix.trace P := by
  let hH := Matrix.isHermitian_mul_conjTranspose_self M
  have hH_eq : M * Mᴴ = (c ^ 2) • P := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hMM
  -- Every eigenvalue `λ_i` satisfies `λ_i² = c² * λ_i`, hence `|c| * √(λ_i) = λ_i`.
  have heig_eq : ∀ i : ι, |c| * Real.sqrt (hH.eigenvalues i) = hH.eigenvalues i := by
    intro i
    have h1 := hH.mulVec_eigenvectorBasis i
    have hsq : (M * Mᴴ) * (M * Mᴴ) = (c ^ 2) • (M * Mᴴ) := by
      rw [hH_eq, Matrix.smul_mul, Matrix.mul_smul, hPidem, smul_smul]
    have hvec1 : ((M * Mᴴ) * (M * Mᴴ)) *ᵥ ⇑(hH.eigenvectorBasis i) =
        (hH.eigenvalues i ^ 2) • ⇑(hH.eigenvectorBasis i) := by
      rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul, sq]
    have hvec2 : ((M * Mᴴ) * (M * Mᴴ)) *ᵥ ⇑(hH.eigenvectorBasis i) =
        (c ^ 2 * hH.eigenvalues i) • ⇑(hH.eigenvectorBasis i) := by
      rw [hsq, Matrix.smul_mulVec, h1, smul_smul]
    have hne : (⇑(hH.eigenvectorBasis i) : ι → ℝ) ≠ 0 := by
      intro hz
      have hnorm := hH.eigenvectorBasis.orthonormal.1 i
      have hzero : hH.eigenvectorBasis i = 0 := by
        ext a; exact congr_fun hz a
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hquad : hH.eigenvalues i ^ 2 = c ^ 2 * hH.eigenvalues i := by
      have hcomb : (hH.eigenvalues i ^ 2 - c ^ 2 * hH.eigenvalues i) • ⇑(hH.eigenvectorBasis i) = 0 := by
        rw [sub_smul, ← hvec1, ← hvec2, sub_self]
      rcases smul_eq_zero.mp hcomb with h0 | h0
      · linarith
      · exact absurd h0 hne
    have hcases : hH.eigenvalues i = 0 ∨ hH.eigenvalues i = c ^ 2 := by
      have : hH.eigenvalues i * (hH.eigenvalues i - c ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    rcases hcases with h0 | hc2
    · change |c| * Real.sqrt (hH.eigenvalues i) = hH.eigenvalues i
      rw [h0, Real.sqrt_zero, mul_zero]
    · change |c| * Real.sqrt (hH.eigenvalues i) = hH.eigenvalues i
      rw [hc2, Real.sqrt_sq_eq_abs, ← sq, sq_abs]
  have hsum_ev : ∑ i : ι, hH.eigenvalues i = Matrix.trace (M * Mᴴ) := by
    rw [trace_eq_sum_eigenvectorBasis hH (M * Mᴴ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]
    have h1 : (⇑(hH.eigenvectorBasis i)) ⬝ᵥ (⇑(hH.eigenvectorBasis i)) = 1 := by
      have := hH.eigenvectorBasis.orthonormal.1 i
      have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by rw [this]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, sq] using hsq
    rw [h1, mul_one]
  by_cases hc : c = 0
  · subst hc
    have hall0 : ∀ i : ι, hH.eigenvalues i = 0 := by
      intro i
      have h := heig_eq i
      simpa using h.symm
    change ∑ i : ι, Real.sqrt (hH.eigenvalues i) = |0| * Matrix.trace P
    simp_rw [hall0]
    simp
  · have habs_ne : |c| ≠ 0 := abs_ne_zero.mpr hc
    have hmul : |c| * nuclearNorm M = |c| * (|c| * Matrix.trace P) := by
      unfold nuclearNorm
      rw [Finset.mul_sum]
      calc
        ∑ i : ι, |c| * Real.sqrt (hH.eigenvalues i)
            = ∑ i : ι, hH.eigenvalues i := Finset.sum_congr rfl fun i _ => heig_eq i
        _ = Matrix.trace (M * Mᴴ) := hsum_ev
        _ = Matrix.trace ((c ^ 2) • P) := by rw [hH_eq]
        _ = c ^ 2 * Matrix.trace P := by rw [Matrix.trace_smul, smul_eq_mul]
        _ = |c| * (|c| * Matrix.trace P) := by rw [← mul_assoc, ← sq, sq_abs]
    exact mul_left_cancel₀ habs_ne hmul

/-- **General Pinched-Block Nuclear-Norm Inequality (Loop 4)**:
for ANY pairwise orthogonal families of symmetric projections `P_s` on the left and `R_s` on the
right (`P_sᵀ = P_s`, `P_s P_t = δ_{st} P_s`, `R_sᵀ = R_s`, `R_s R_t = δ_{st} R_s`) and ANY real
matrix `M`:
```
  ∑_s ‖P_s M R_s‖_* ≤ ‖M‖_*.
```
-/
theorem nuclearNorm_pinched_block_le {τ : Type*} [Fintype τ] [DecidableEq τ]
    [DecidableEq ι] [DecidableEq κ]
    (P : τ → Matrix ι ι ℝ) (R : τ → Matrix κ κ ℝ)
    (hPsymm : ∀ s, (P s)ᵀ = P s) (hPorth : ∀ s t, P s * P t = if s = t then P s else 0)
    (hRsymm : ∀ s, (R s)ᵀ = R s) (hRorth : ∀ s t, R s * R t = if s = t then R s else 0)
    (M : Matrix ι κ ℝ) :
    ∑ s : τ, nuclearNorm (P s * M * R s) ≤ nuclearNorm M := by
  -- Choose an optimal dual contraction `Q_s` for each pinched block `P_s M R_s`.
  choose Q hQnorm hQtr using fun s : τ => exists_dual_nuclearNorm (P s * M * R s)
  let Qt : Matrix ι κ ℝ := ∑ s : τ, P s * Q s * R s
  -- Step 1: `‖Qt‖ ≤ 1` by Pythagorean orthogonality of `P_s` and Bessel on `R_s`.
  have hQtnorm : ‖Qt‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    -- Left orthogonality: `(∑ s, P s * Q s * R s) *ᵥ x` has mutually orthogonal summands.
    have hQtx : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Qt x).ofLp =
        ∑ s : τ, P s *ᵥ (Q s *ᵥ (R s *ᵥ x.ofLp)) := by
      ext a
      change (Qt *ᵥ x.ofLp) a = (∑ s : τ, P s *ᵥ (Q s *ᵥ (R s *ᵥ x.ofLp))) a
      simp only [Qt, Matrix.sum_mulVec, Finset.sum_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hPyth :
        ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Qt x‖ ^ 2 =
          ∑ s : τ, ‖(EuclideanSpace.equiv ι ℝ).symm (P s *ᵥ (Q s *ᵥ (R s *ᵥ x.ofLp)))‖ ^ 2 := by
      have hlhs : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Qt x‖ ^ 2 =
          (∑ s : τ, P s *ᵥ (Q s *ᵥ (R s *ᵥ x.ofLp))) ⬝ᵥ
            (∑ t : τ, P t *ᵥ (Q t *ᵥ (R t *ᵥ x.ofLp))) := by
        rw [EuclideanSpace.norm_sq_eq, hQtx]
        simp [dotProduct, sq]
      rw [hlhs, sum_dotProduct_fn]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [dotProduct_sum_fn, norm_sq_eq_dotProduct]
      rw [Finset.sum_eq_single s]
      · intro t _ hne
        have hzero : P s * P t = 0 := by rw [hPorth s t]; simp [hne.symm]
        calc
          (P s *ᵥ (Q s *ᵥ (R s *ᵥ x.ofLp))) ⬝ᵥ (P t *ᵥ (Q t *ᵥ (R t *ᵥ x.ofLp)))
              = ((P s)ᵀ *ᵥ (Q s *ᵥ (R s *ᵥ x.ofLp))) ⬝ᵥ (P t *ᵥ (Q t *ᵥ (R t *ᵥ x.ofLp))) := by
                rw [hPsymm s]
          _ = (Q s *ᵥ (R s *ᵥ x.ofLp)) ⬝ᵥ (P s *ᵥ (P t *ᵥ (Q t *ᵥ (R t *ᵥ x.ofLp)))) :=
                dotProduct_mulVec_transpose (P s) _ _
          _ = (Q s *ᵥ (R s *ᵥ x.ofLp)) ⬝ᵥ ((P s * P t) *ᵥ (Q t *ᵥ (R t *ᵥ x.ofLp))) := by
                congr 1; exact Matrix.mulVec_mulVec _ _ _
          _ = 0 := by rw [hzero, Matrix.zero_mulVec, dotProduct_zero]
      · intro h; exact absurd (Finset.mem_univ s) h
    -- Each symmetric projection `P s` is a contraction: `‖P s v‖² ≤ ‖v‖²`.
    have hPcontr : ∀ (s : τ) (v : ι → ℝ),
        ‖(EuclideanSpace.equiv ι ℝ).symm (P s *ᵥ v)‖ ^ 2 ≤
          ‖(EuclideanSpace.equiv ι ℝ).symm v‖ ^ 2 := by
      intro s v
      rw [norm_sq_eq_dotProduct, norm_sq_eq_dotProduct]
      have h0 : 0 ≤ (v - P s *ᵥ v) ⬝ᵥ (v - P s *ᵥ v) := by
        simp only [dotProduct]
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hcross : (P s *ᵥ v) ⬝ᵥ (P s *ᵥ v) = v ⬝ᵥ (P s *ᵥ v) := by
        calc
          (P s *ᵥ v) ⬝ᵥ (P s *ᵥ v) = ((P s)ᵀ *ᵥ v) ⬝ᵥ (P s *ᵥ v) := by rw [hPsymm s]
          _ = v ⬝ᵥ (P s *ᵥ (P s *ᵥ v)) := dotProduct_mulVec_transpose (P s) _ _
          _ = v ⬝ᵥ ((P s * P s) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
          _ = v ⬝ᵥ (P s *ᵥ v) := by rw [hPorth s s]; simp
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (P s *ᵥ v) v,
        hcross] at h0
      linarith
    -- Right orthogonality Bessel bound: `∑ s, ‖R s x‖² ≤ ‖x‖²`.
    have hRbessel :
        ∑ s : τ, ‖(EuclideanSpace.equiv κ ℝ).symm (R s *ᵥ x.ofLp)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      let y : κ → ℝ := ∑ s : τ, R s *ᵥ x.ofLp
      have h0 : 0 ≤ (x.ofLp - y) ⬝ᵥ (x.ofLp - y) := by
        simp only [dotProduct]
        exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
      have hxy : x.ofLp ⬝ᵥ y = ∑ s : τ, (R s *ᵥ x.ofLp) ⬝ᵥ (R s *ᵥ x.ofLp) := by
        simp only [y]
        rw [dotProduct_sum_fn]
        refine Finset.sum_congr rfl fun s _ => ?_
        calc
          x.ofLp ⬝ᵥ (R s *ᵥ x.ofLp) = x.ofLp ⬝ᵥ ((R s * R s) *ᵥ x.ofLp) := by
            rw [hRorth s s]; simp
          _ = x.ofLp ⬝ᵥ (R s *ᵥ (R s *ᵥ x.ofLp)) := by rw [Matrix.mulVec_mulVec]
          _ = ((R s)ᵀ *ᵥ x.ofLp) ⬝ᵥ (R s *ᵥ x.ofLp) := (dotProduct_mulVec_transpose (R s) _ _).symm
          _ = (R s *ᵥ x.ofLp) ⬝ᵥ (R s *ᵥ x.ofLp) := by rw [hRsymm s]
      have hyy : y ⬝ᵥ y = ∑ s : τ, (R s *ᵥ x.ofLp) ⬝ᵥ (R s *ᵥ x.ofLp) := by
        simp only [y]
        rw [sum_dotProduct_fn]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [dotProduct_sum_fn, Finset.sum_eq_single s]
        · intro t _ hne
          have hzero : R s * R t = 0 := by rw [hRorth s t]; simp [hne.symm]
          calc
            (R s *ᵥ x.ofLp) ⬝ᵥ (R t *ᵥ x.ofLp)
                = ((R s)ᵀ *ᵥ x.ofLp) ⬝ᵥ (R t *ᵥ x.ofLp) := by rw [hRsymm s]
            _ = x.ofLp ⬝ᵥ (R s *ᵥ (R t *ᵥ x.ofLp)) := dotProduct_mulVec_transpose (R s) _ _
            _ = x.ofLp ⬝ᵥ ((R s * R t) *ᵥ x.ofLp) := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [hzero, Matrix.zero_mulVec, dotProduct_zero]
        · intro h; exact absurd (Finset.mem_univ s) h
      have hxx : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x.ofLp, hxy, hyy] at h0
      simp_rw [norm_sq_eq_dotProduct]
      linarith
    -- Chain: `‖Qt x‖² = ∑ ‖P_s Q_s R_s x‖² ≤ ∑ ‖Q_s R_s x‖² ≤ ∑ ‖R_s x‖² ≤ ‖x‖²`.
    rw [hPyth]
    calc
      ∑ s : τ, ‖(EuclideanSpace.equiv ι ℝ).symm (P s *ᵥ (Q s *ᵥ (R s *ᵥ x.ofLp)))‖ ^ 2
          ≤ ∑ s : τ, ‖(EuclideanSpace.equiv ι ℝ).symm (Q s *ᵥ (R s *ᵥ x.ofLp))‖ ^ 2 :=
            Finset.sum_le_sum fun s _ => hPcontr s _
      _ ≤ ∑ s : τ, ‖(EuclideanSpace.equiv κ ℝ).symm (R s *ᵥ x.ofLp)‖ ^ 2 := by
            refine Finset.sum_le_sum fun s _ => ?_
            have hq := Matrix.l2_opNorm_mulVec (Q s) ((EuclideanSpace.equiv κ ℝ).symm (R s *ᵥ x.ofLp))
            have hq1 : ‖(EuclideanSpace.equiv ι ℝ).symm (Q s *ᵥ (R s *ᵥ x.ofLp))‖ ≤
                ‖(EuclideanSpace.equiv κ ℝ).symm (R s *ᵥ x.ofLp)‖ := by
              calc
                _ ≤ ‖Q s‖ * ‖(EuclideanSpace.equiv κ ℝ).symm (R s *ᵥ x.ofLp)‖ := hq
                _ ≤ 1 * ‖(EuclideanSpace.equiv κ ℝ).symm (R s *ᵥ x.ofLp)‖ :=
                      mul_le_mul_of_nonneg_right (hQnorm s) (norm_nonneg _)
                _ = _ := one_mul _
            exact pow_le_pow_left₀ (norm_nonneg _) hq1 2
      _ ≤ ‖x‖ ^ 2 := hRbessel
  -- Step 2: `tr(Qtᵀ M) = ∑ s, nuclearNorm (P_s M R_s)`.
  have htr : Matrix.trace (Qtᵀ * M) = ∑ s : τ, nuclearNorm (P s * M * R s) := by
    have hmul_sum : Qtᵀ * M = ∑ s : τ, (P s * Q s * R s)ᵀ * M := by
      simp only [Qt, Matrix.transpose_sum, Matrix.sum_mul]
    rw [hmul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hQtr s, Matrix.transpose_mul, Matrix.transpose_mul, hRsymm s, hPsymm s]
    calc
      Matrix.trace (R s * ((Q s)ᵀ * P s) * M)
          = Matrix.trace (R s * ((Q s)ᵀ * (P s * M))) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace ((Q s)ᵀ * (P s * M) * R s) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Q s)ᵀ * (P s * M * R s)) := by simp [Matrix.mul_assoc]
  rw [← htr]
  exact trace_le_nuclearNorm M Qt hQtnorm

end NuclearNorm

/-! ## Section 5 · Coupled-Letter Pinched-Block Bound `(10)` -/

section CoupledLetters

open Matrix

/-- `d`-bit vector `𝔽₂^d`. -/
abbrev Vec (d : ℕ) := Fin d → Bool

/-- Nonzero `d`-bit labels `𝔽₂^d \ {0}` (cardinality `r = 2^d - 1`). -/
abbrev NZVec (d : ℕ) := {u : Vec d // u ≠ fun _ => false}

lemma card_vec (d : ℕ) : Fintype.card (Vec d) = 2 ^ d := by
  simp [Vec]

lemma card_nzVec (d : ℕ) : Fintype.card (NZVec d) = 2 ^ d - 1 := by
  classical
  have h := Fintype.card_subtype_compl (fun u : Vec d => u = fun _ => false)
  have h1 : Fintype.card {u : Vec d // u = fun _ => false} = 1 := Fintype.card_unique
  rw [card_vec, h1] at h
  exact h

/-- Binary inner product character `(-1)^{u · v}` on `𝔽₂^d`. -/
def f2Chi {d : ℕ} (u v : Vec d) : ℝ :=
  ∏ j : Fin d, if u j && v j then (-1 : ℝ) else 1

lemma f2Chi_sq {d : ℕ} (u v : Vec d) : f2Chi u v ^ 2 = 1 := by
  unfold f2Chi
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun j _ => ?_
  cases u j <;> cases v j <;> norm_num

lemma f2Chi_mul_self {d : ℕ} (u v : Vec d) : f2Chi u v * f2Chi u v = 1 := by
  rw [← sq]; exact f2Chi_sq u v

lemma f2Chi_xor_left {d : ℕ} (u₁ u₂ v : Vec d) :
    f2Chi (fun j => xor (u₁ j) (u₂ j)) v = f2Chi u₁ v * f2Chi u₂ v := by
  unfold f2Chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases h1 : u₁ j <;> cases h2 : u₂ j <;> cases h3 : v j <;> simp [h1, h2]

lemma f2Chi_xor_right {d : ℕ} (u v₁ v₂ : Vec d) :
    f2Chi u (fun j => xor (v₁ j) (v₂ j)) = f2Chi u v₁ * f2Chi u v₂ := by
  unfold f2Chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases h1 : u j <;> cases h2 : v₁ j <;> cases h3 : v₂ j <;> simp [h2, h3]

/-- Exact Walsh orthogonality on `𝔽₂^d`: `∑_v (-1)^{u·v} = 2^d · [u = 0]`. -/
theorem sum_f2Chi_right {d : ℕ} (u : Vec d) :
    ∑ v : Vec d, f2Chi u v = if u = fun _ => false then (2 : ℝ) ^ d else 0 := by
  unfold f2Chi
  rw [← Fintype.prod_sum (fun j b => if u j && b then (-1 : ℝ) else 1)]
  have hbit : ∀ j : Fin d,
      (∑ b : Bool, if u j && b then (-1 : ℝ) else 1) = if u j = false then 2 else 0 := by
    intro j
    rw [Fintype.sum_bool]
    cases u j <;> norm_num
  simp_rw [hbit]
  by_cases hu : u = fun _ => false
  · subst hu; simp
  · simp only [hu, ↓reduceIte]
    have hex : ∃ j : Fin d, u j = true := by
      by_contra hall
      push Not at hall
      apply hu
      ext j
      cases h : u j
      · rfl
      · exact absurd h (hall j)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Exact Gram identity `A Aᵀ = s I_r` for the coupled-letter matrix on `𝔽₂^d \ {0} × 𝔽₂^d`. -/
theorem f2Chi_gram {d : ℕ} (u₁ u₂ : Vec d) :
    ∑ v : Vec d, f2Chi u₁ v * f2Chi u₂ v = if u₁ = u₂ then (2 : ℝ) ^ d else 0 := by
  have hmul : ∀ v : Vec d, f2Chi u₁ v * f2Chi u₂ v = f2Chi (fun j => xor (u₁ j) (u₂ j)) v :=
    fun v => (f2Chi_xor_left u₁ u₂ v).symm
  simp_rw [hmul, sum_f2Chi_right]
  have hiff : ((fun j : Fin d => xor (u₁ j) (u₂ j)) = fun _ => false) ↔ u₁ = u₂ := by
    constructor
    · intro h; ext j
      have hj := congr_fun h j
      cases hu1 : u₁ j <;> cases hu2 : u₂ j <;> simp_all
    · intro h; subst h; ext j; simp
  by_cases heq : u₁ = u₂
  · simp [heq]
  · have hne : (fun j : Fin d => xor (u₁ j) (u₂ j)) ≠ fun _ => false := fun h => heq (hiff.mp h)
    simp [heq, hne]

/-- The coupled-letter nuclear weight `t_d = (s - 2) / √(s - 1)` where `s = 2^d`. -/
def letterWeight (d : ℕ) : ℝ :=
  ((2 : ℝ) ^ d - 2) / Real.sqrt ((2 : ℝ) ^ d - 1)

/-- Single-block left centering projection onto constants: `(1/r) J_r`. -/
def leftProj0 (d : ℕ) : Matrix (NZVec d) (NZVec d) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ) / ((2 : ℝ) ^ d - 1)

/-- Single-block left centering projection onto `1^⊥`: `I_r - (1/r) J_r`. -/
def leftProj1 (d : ℕ) : Matrix (NZVec d) (NZVec d) ℝ :=
  1 - leftProj0 d

/-- Single-block right projection onto constants: `(1/s) J_s`. -/
def rightProj0 (d : ℕ) : Matrix (Vec d) (Vec d) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ) / ((2 : ℝ) ^ d)

/-- Single-block right projection onto `1^⊥`: `I_s - (1/s) J_s`. -/
def rightProj1 (d : ℕ) : Matrix (Vec d) (Vec d) ℝ :=
  1 - rightProj0 d

/-- Single-block normalized inactive isometric factor `U₀ = J / √(rs)`. -/
def blockU0 (d : ℕ) : Matrix (NZVec d) (Vec d) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ) / Real.sqrt (((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ d)

/-- Single-block normalized active centered isometric factor `U₁ = (I_r - J_r/r) A / √s`. -/
def blockU1 (d : ℕ) : Matrix (NZVec d) (Vec d) ℝ :=
  (1 / Real.sqrt ((2 : ℝ) ^ d)) • (leftProj1 d * Matrix.of (fun (u : NZVec d) (v : Vec d) => f2Chi u.1 v))

lemma r_cast_eq (d : ℕ) : (Fintype.card (NZVec d) : ℝ) = (2 : ℝ) ^ d - 1 := by
  rw [card_nzVec]
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  rw [Nat.cast_sub h1]
  norm_cast

lemma r_pos {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < (2 : ℝ) ^ d - 1 := by
  have hnat : (2 : ℕ) ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have : (4 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hnat
  linarith

lemma s_pos (d : ℕ) : (0 : ℝ) < (2 : ℝ) ^ d := by positivity

/-- Single-block projection identities for `leftProj0, leftProj1, rightProj0, rightProj1`. -/
lemma single_block_proj_props {d : ℕ} (hd : 2 ≤ d) :
    (leftProj0 d)ᵀ = leftProj0 d ∧
    (leftProj1 d)ᵀ = leftProj1 d ∧
    leftProj0 d * leftProj0 d = leftProj0 d ∧
    leftProj1 d * leftProj1 d = leftProj1 d ∧
    leftProj0 d * leftProj1 d = 0 ∧
    leftProj1 d * leftProj0 d = 0 ∧
    (rightProj0 d)ᵀ = rightProj0 d ∧
    (rightProj1 d)ᵀ = rightProj1 d ∧
    rightProj0 d * rightProj0 d = rightProj0 d ∧
    rightProj1 d * rightProj1 d = rightProj1 d ∧
    rightProj0 d * rightProj1 d = 0 ∧
    rightProj1 d * rightProj0 d = 0 := by
  have hr : (2 : ℝ) ^ d - 1 ≠ 0 := (r_pos hd).ne'
  have hs : (2 : ℝ) ^ d ≠ 0 := (s_pos d).ne'
  have hcr : (Fintype.card (NZVec d) : ℝ) = (2 : ℝ) ^ d - 1 := r_cast_eq d
  have hcs : (Fintype.card (Vec d) : ℝ) = (2 : ℝ) ^ d := by rw [card_vec]; norm_cast
  have hL0s : (leftProj0 d)ᵀ = leftProj0 d := by ext u v; rfl
  have hL1s : (leftProj1 d)ᵀ = leftProj1 d := by simp [leftProj1, hL0s]
  have hL00 : leftProj0 d * leftProj0 d = leftProj0 d := by
    ext u v
    simp only [Matrix.mul_apply, leftProj0, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcr]
    field_simp
  have hL01 : leftProj0 d * leftProj1 d = 0 := by
    simp [leftProj1, Matrix.mul_sub, hL00]
  have hL10 : leftProj1 d * leftProj0 d = 0 := by
    simp [leftProj1, Matrix.sub_mul, hL00]
  have hL11 : leftProj1 d * leftProj1 d = leftProj1 d := by
    simp [leftProj1, Matrix.mul_sub, Matrix.sub_mul, hL00]
  have hR0s : (rightProj0 d)ᵀ = rightProj0 d := by ext u v; rfl
  have hR1s : (rightProj1 d)ᵀ = rightProj1 d := by simp [rightProj1, hR0s]
  have hR00 : rightProj0 d * rightProj0 d = rightProj0 d := by
    ext u v
    simp only [Matrix.mul_apply, rightProj0, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcs]
    field_simp
  have hR01 : rightProj0 d * rightProj1 d = 0 := by
    simp [rightProj1, Matrix.mul_sub, hR00]
  have hR10 : rightProj1 d * rightProj0 d = 0 := by
    simp [rightProj1, Matrix.sub_mul, hR00]
  have hR11 : rightProj1 d * rightProj1 d = rightProj1 d := by
    simp [rightProj1, Matrix.mul_sub, Matrix.sub_mul, hR00]
  exact ⟨hL0s, hL1s, hL00, hL11, hL01, hL10, hR0s, hR1s, hR00, hR11, hR01, hR10⟩

/-- Single-block Gram and pinching identities for the coupled-letter block `A_{uv} = (-1)^{u·v}`. -/
lemma single_block_gram_and_pinch {d : ℕ} (hd : 2 ≤ d) :
    let A : Matrix (NZVec d) (Vec d) ℝ := Matrix.of fun u v => f2Chi u.1 v
    let J : Matrix (NZVec d) (Vec d) ℝ := Matrix.of fun _ _ => 1
    let r : ℝ := (2 : ℝ) ^ d - 1
    let s : ℝ := (2 : ℝ) ^ d
    A * Aᵀ = s • (1 : Matrix (NZVec d) (NZVec d) ℝ) ∧
    blockU0 d * (blockU0 d)ᵀ = leftProj0 d ∧
    blockU1 d * (blockU1 d)ᵀ = leftProj1 d ∧
    leftProj0 d * ((1 / Real.sqrt (r * s)) • J) * rightProj0 d = blockU0 d ∧
    leftProj0 d * ((1 / Real.sqrt (r * s)) • A) * rightProj0 d = 0 ∧
    leftProj1 d * ((1 / Real.sqrt (r * s)) • J) * rightProj1 d = 0 ∧
    leftProj1 d * ((1 / Real.sqrt (r * s)) • A) * rightProj1 d = (1 / Real.sqrt r) • blockU1 d ∧
    Matrix.trace (leftProj0 d) = 1 ∧
    Matrix.trace (leftProj1 d) = r - 1 := by
  intro A J r s
  have hrpos : 0 < r := r_pos hd
  have hspos : 0 < s := s_pos d
  have hrne : r ≠ 0 := hrpos.ne'
  have hsne : s ≠ 0 := hspos.ne'
  have hcr : (Fintype.card (NZVec d) : ℝ) = r := r_cast_eq d
  have hcs : (Fintype.card (Vec d) : ℝ) = s := by simp [s]
  obtain ⟨_, hL1s, _, hL11, _, _, _, _, _, _, _, _⟩ := single_block_proj_props hd
  -- 1. `A * Aᵀ = s • 1`
  have hAA : A * Aᵀ = s • (1 : Matrix (NZVec d) (NZVec d) ℝ) := by
    ext u₁ u₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [f2Chi_gram u₁.1 u₂.1]
    by_cases h : u₁ = u₂
    · subst h; simp [s]
    · have h1 : u₁.1 ≠ u₂.1 := fun heq => h (Subtype.ext heq)
      simp [h, h1]
  -- 2. `U₀ * U₀ᵀ = leftProj0`
  have hU0U0 : blockU0 d * (blockU0 d)ᵀ = leftProj0 d := by
    ext u₁ u₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, blockU0, leftProj0, Matrix.of_apply,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcs]
    have hsq : Real.sqrt (r * s) ^ 2 = r * s :=
      Real.sq_sqrt (mul_nonneg hrpos.le hspos.le)
    have hne : Real.sqrt (r * s) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hrpos hspos)).ne'
    change s * (1 / Real.sqrt (r * s) * (1 / Real.sqrt (r * s))) = 1 / r
    rw [show 1 / Real.sqrt (r * s) * (1 / Real.sqrt (r * s)) = 1 / (Real.sqrt (r * s) ^ 2) by ring,
      hsq]
    field_simp
  -- 3. `U₁ * U₁ᵀ = leftProj1`
  have hU1U1 : blockU1 d * (blockU1 d)ᵀ = leftProj1 d := by
    unfold blockU1
    rw [Matrix.transpose_smul, Matrix.transpose_mul, hL1s, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc A, hAA, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hL11, smul_smul]
    have hsq : (1 / Real.sqrt s) * (1 / Real.sqrt s) * s = 1 := by
      have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hspos.le
      have hne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hspos).ne'
      field_simp
      linarith
    change ((1 / Real.sqrt s) * (1 / Real.sqrt s) * s) • leftProj1 d = leftProj1 d
    rw [hsq, one_smul]
  -- Helper: `A * rightProj0 = 0` (every row of `A` is balanced) and `leftProj0 * J = J`, `J * rightProj0 = J`.
  have hAR0 : A * rightProj0 d = 0 := by
    ext u v
    simp only [Matrix.mul_apply, A, rightProj0, Matrix.of_apply, Matrix.zero_apply,
      ← Finset.sum_mul]
    rw [sum_f2Chi_right u.1]
    simp [u.2]
  have hL0J : leftProj0 d * J = J := by
    ext u v
    simp only [Matrix.mul_apply, leftProj0, J, Matrix.of_apply, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcr]
    change r * (1 / r) = 1
    field_simp
  have hJR0 : J * rightProj0 d = J := by
    ext u v
    simp only [Matrix.mul_apply, rightProj0, J, Matrix.of_apply, one_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcs]
    change s * (1 / s) = 1
    field_simp
  -- 4–7. The four single-block pinch identities:
  have hp00J : leftProj0 d * ((1 / Real.sqrt (r * s)) • J) * rightProj0 d = blockU0 d := by
    rw [Matrix.mul_smul, hL0J, Matrix.smul_mul, hJR0]
    ext u v; simp [blockU0, J, r, s]
  have hp00A : leftProj0 d * ((1 / Real.sqrt (r * s)) • A) * rightProj0 d = 0 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hAR0, Matrix.mul_zero, smul_zero]
  have hp11J : leftProj1 d * ((1 / Real.sqrt (r * s)) • J) * rightProj1 d = 0 := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    have hL1J : leftProj1 d * J = 0 := by
      simp [leftProj1, Matrix.sub_mul, hL0J]
    rw [hL1J, Matrix.zero_mul, smul_zero]
  have hp11A : leftProj1 d * ((1 / Real.sqrt (r * s)) • A) * rightProj1 d =
      (1 / Real.sqrt r) • blockU1 d := by
    have hAR1 : A * rightProj1 d = A := by
      simp [rightProj1, Matrix.mul_sub, hAR0]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hAR1]
    unfold blockU1
    rw [smul_smul]
    congr 1
    change 1 / Real.sqrt (r * s) = 1 / Real.sqrt r * (1 / Real.sqrt s)
    rw [Real.sqrt_mul hrpos.le]
    field_simp
  -- 8–9. Traces of `leftProj0` and `leftProj1`.
  have htr0 : Matrix.trace (leftProj0 d) = 1 := by
    simp only [Matrix.trace, Matrix.diag, leftProj0, Matrix.of_apply, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcr]
    change r * (1 / r) = 1
    field_simp
  have htr1 : Matrix.trace (leftProj1 d) = r - 1 := by
    simp only [leftProj1, Matrix.trace_sub, Matrix.trace_one, htr0, hcr]
  exact ⟨hAA, hU0U0, hU1U1, hp00J, hp00A, hp11J, hp11A, htr0, htr1⟩

/-- Left and right rectangle index types for `m` blocks of `d`-bit coupled letters. -/
abbrev RectL (d m : ℕ) := Fin m → NZVec d
abbrev RectR (d m : ℕ) := Fin m → Vec d

/-- Kronecker-product left projection `P_S = ⨂_{i ∈ S} P_1 ⊗ ⨂_{i ∉ S} P_0`. -/
def kronLeftProj (d m : ℕ) (S : Finset (Fin m)) : Matrix (RectL d m) (RectL d m) ℝ :=
  Matrix.of fun u u' => ∏ i : Fin m, (if i ∈ S then leftProj1 d else leftProj0 d) (u i) (u' i)

/-- Kronecker-product right projection `R_S = ⨂_{i ∈ S} R_1 ⊗ ⨂_{i ∉ S} R_0`. -/
def kronRightProj (d m : ℕ) (S : Finset (Fin m)) : Matrix (RectR d m) (RectR d m) ℝ :=
  Matrix.of fun v v' => ∏ i : Fin m, (if i ∈ S then rightProj1 d else rightProj0 d) (v i) (v' i)

/-- Kronecker-product isometric factor `U_S = ⨂_{i ∈ S} U_1 ⊗ ⨂_{i ∉ S} U_0`. -/
def kronU (d m : ℕ) (S : Finset (Fin m)) : Matrix (RectL d m) (RectR d m) ℝ :=
  Matrix.of fun u v => ∏ i : Fin m, (if i ∈ S then blockU1 d else blockU0 d) (u i) (v i)

/-- Normalized coupled-letter score matrix on the rectangle `(𝔽₂^d \ {0})^m × (𝔽₂^d)^m`:
```
  M(u, v) = (r^m s^m)^{-1/2} ∑_S p_S ∏_{i ∈ S} (-1)^{u_i · v_i}.
```
-/
def coupledMatrix (d m : ℕ) (p : Finset (Fin m) → ℝ) : Matrix (RectL d m) (RectR d m) ℝ :=
  let r : ℝ := (2 : ℝ) ^ d - 1
  let s : ℝ := (2 : ℝ) ^ d
  Matrix.of fun u v =>
    ∑ T : Finset (Fin m), p T *
      ∏ i : Fin m,
        (1 / Real.sqrt (r * s)) * (if i ∈ T then f2Chi (u i).1 (v i) else 1)

/-- Generic Kronecker-product matrix multiplication lemma: `(⨂ A_i) * (⨂ B_i) = ⨂ (A_i * B_i)`. -/
lemma kron_mul {m : ℕ} {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Fin m → Matrix α β ℝ) (B : Fin m → Matrix β γ ℝ) :
    (Matrix.of fun (u : Fin m → α) (v : Fin m → β) => ∏ i : Fin m, A i (u i) (v i)) *
    (Matrix.of fun (v : Fin m → β) (w : Fin m → γ) => ∏ i : Fin m, B i (v i) (w i)) =
    Matrix.of fun (u : Fin m → α) (w : Fin m → γ) => ∏ i : Fin m, (A i * B i) (u i) (w i) := by
  ext u w
  simp only [Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i b => A i (u i) b * B i b (w i)).symm

/-- Generic Kronecker-product trace lemma: `tr(⨂ A_i) = ∏ tr(A_i)`. -/
lemma kron_trace {m : ℕ} {α : Type*} [Fintype α] (A : Fin m → Matrix α α ℝ) :
    Matrix.trace (Matrix.of fun (u : Fin m → α) (v : Fin m → α) => ∏ i : Fin m, A i (u i) (v i)) =
      ∏ i : Fin m, Matrix.trace (A i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  exact (Fintype.prod_sum fun i a => A i a a).symm

/-- **Seam 66W, Equation `(10)` (Exact Pinched-Block Coupled-Letter Nuclear-Norm Bound)**:
for ALL `d ≥ 2`, ALL `m : ℕ`, and ANY letter polynomial `p : Finset (Fin m) → ℝ`:
1. Every pinched block `P_S M R_S` has exact nuclear norm `|p_S| * t_d^{|S|}` with
   `t_d = (2^d - 2) / √(2^d - 1)`;
2. By the general pinched-block nuclear-norm inequality:
```
  ∑_S |p_S| t_d^{|S|} = ∑_S ‖P_S M R_S‖_* ≤ ‖M‖_*.
```
-/
theorem coupled_nuclear_pinched_bound {d m : ℕ} (hd : 2 ≤ d) (p : Finset (Fin m) → ℝ) :
    (∀ S : Finset (Fin m),
      nuclearNorm (kronLeftProj d m S * coupledMatrix d m p * kronRightProj d m S) =
        |p S| * (letterWeight d) ^ S.card) ∧
    ∑ S : Finset (Fin m), |p S| * (letterWeight d) ^ S.card ≤
      nuclearNorm (coupledMatrix d m p) := by
  classical
  set r : ℝ := (2 : ℝ) ^ d - 1
  set s : ℝ := (2 : ℝ) ^ d
  have hrpos : 0 < r := r_pos hd
  obtain ⟨hL0s, hL1s, hL00, hL11, hL01, hL10, hR0s, hR1s, hR00, hR11, hR01, hR10⟩ :=
    single_block_proj_props hd
  obtain ⟨_, hU0U0, hU1U1, hp00J, hp00A, hp11J, hp11A, htr0, htr1⟩ :=
    single_block_gram_and_pinch hd
  -- 1. Symmetry and orthogonality of `kronLeftProj` and `kronRightProj`.
  have hPsymm : ∀ S : Finset (Fin m), (kronLeftProj d m S)ᵀ = kronLeftProj d m S := by
    intro S; ext u u'
    simp only [Matrix.transpose_apply, kronLeftProj, Matrix.of_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · exact congr_fun (congr_fun hL1s (u i)) (u' i)
    · exact congr_fun (congr_fun hL0s (u i)) (u' i)
  have hRsymm : ∀ S : Finset (Fin m), (kronRightProj d m S)ᵀ = kronRightProj d m S := by
    intro S; ext v v'
    simp only [Matrix.transpose_apply, kronRightProj, Matrix.of_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · exact congr_fun (congr_fun hR1s (v i)) (v' i)
    · exact congr_fun (congr_fun hR0s (v i)) (v' i)
  have hPorth : ∀ S T : Finset (Fin m),
      kronLeftProj d m S * kronLeftProj d m T = if S = T then kronLeftProj d m S else 0 := by
    intro S T
    unfold kronLeftProj
    rw [kron_mul]
    by_cases hST : S = T
    · subst hST
      simp only [↓reduceIte]
      ext u u'; simp only [Matrix.of_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp [hL11, hL00]
    · simp only [hST, ↓reduceIte]
      have hex : ∃ i : Fin m, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
        by_contra hall
        push Not at hall
        apply hST; ext i
        exact ⟨fun hi => (hall i).1 hi, fun hi => by by_contra hni; exact (hall i).2 hni hi⟩
      obtain ⟨i₀, hi₀⟩ := hex
      ext u u'; simp only [Matrix.of_apply, Matrix.zero_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2, hL10]
      · simp [h1, h2, hL01]
  have hRorth : ∀ S T : Finset (Fin m),
      kronRightProj d m S * kronRightProj d m T = if S = T then kronRightProj d m S else 0 := by
    intro S T
    unfold kronRightProj
    rw [kron_mul]
    by_cases hST : S = T
    · subst hST
      simp only [↓reduceIte]
      ext v v'; simp only [Matrix.of_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp [hR11, hR00]
    · simp only [hST, ↓reduceIte]
      have hex : ∃ i : Fin m, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
        by_contra hall
        push Not at hall
        apply hST; ext i
        exact ⟨fun hi => (hall i).1 hi, fun hi => by by_contra hni; exact (hall i).2 hni hi⟩
      obtain ⟨i₀, hi₀⟩ := hex
      ext v v'; simp only [Matrix.of_apply, Matrix.zero_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2, hR10]
      · simp [h1, h2, hR01]
  -- 2. Exact pinched-block identity: `P_S M R_S = (p S * (1 / √r)^|S|) • U_S`.
  have hpinch : ∀ S : Finset (Fin m),
      kronLeftProj d m S * coupledMatrix d m p * kronRightProj d m S =
        (p S * (1 / Real.sqrt r) ^ S.card) • kronU d m S := by
    intro S
    -- Rewrite `coupledMatrix d m p = ∑ T, p T • W_T`.
    let W : Finset (Fin m) → Matrix (RectL d m) (RectR d m) ℝ := fun T =>
      Matrix.of fun u v => ∏ i : Fin m,
        (if i ∈ T then ((1 / Real.sqrt (r * s)) • Matrix.of fun (a : NZVec d) (b : Vec d) => f2Chi a.1 b)
         else ((1 / Real.sqrt (r * s)) • Matrix.of fun (_ : NZVec d) (_ : Vec d) => (1 : ℝ))) (u i) (v i)
    have hMsum : coupledMatrix d m p = ∑ T : Finset (Fin m), p T • W T := by
      ext u v
      simp only [coupledMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, W, smul_eq_mul]
      refine Finset.sum_congr rfl fun T _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp [r, s]
    rw [hMsum, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ T : Finset (Fin m),
        kronLeftProj d m S * (p T • W T) * kronRightProj d m S =
          if T = S then (p S * (1 / Real.sqrt r) ^ S.card) • kronU d m S else 0 := by
      intro T
      rw [Matrix.mul_smul, Matrix.smul_mul]
      unfold kronLeftProj kronRightProj
      dsimp only [W]
      rw [kron_mul, kron_mul]
      by_cases hTS : T = S
      · subst hTS
        simp only [↓reduceIte]
        ext u v
        simp only [Matrix.smul_apply, Matrix.of_apply, kronU, smul_eq_mul]
        have hprod :
            (∏ i : Fin m,
              ((if i ∈ T then leftProj1 d else leftProj0 d) *
               (if i ∈ T then (1 / Real.sqrt (r * s)) • Matrix.of fun (a : NZVec d) (b : Vec d) => f2Chi a.1 b
                else (1 / Real.sqrt (r * s)) • Matrix.of fun (_ : NZVec d) (_ : Vec d) => (1 : ℝ)) *
               (if i ∈ T then rightProj1 d else rightProj0 d)) (u i) (v i)) =
            (1 / Real.sqrt r) ^ T.card *
              ∏ i : Fin m, (if i ∈ T then blockU1 d else blockU0 d) (u i) (v i) := by
          have hfac : ∀ i : Fin m,
              ((if i ∈ T then leftProj1 d else leftProj0 d) *
               (if i ∈ T then (1 / Real.sqrt (r * s)) • Matrix.of fun (a : NZVec d) (b : Vec d) => f2Chi a.1 b
                else (1 / Real.sqrt (r * s)) • Matrix.of fun (_ : NZVec d) (_ : Vec d) => (1 : ℝ)) *
               (if i ∈ T then rightProj1 d else rightProj0 d)) (u i) (v i) =
              (if i ∈ T then 1 / Real.sqrt r else 1) *
                (if i ∈ T then blockU1 d else blockU0 d) (u i) (v i) := by
            intro i
            by_cases hi : i ∈ T
            · simp only [hi, ↓reduceIte, r, s]
              rw [hp11A]
              simp
            · simp only [hi, ↓reduceIte, r, s, one_mul]
              rw [hp00J]
          simp_rw [hfac, Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          have hfilt : Finset.univ.filter (fun i : Fin m => i ∈ T) = T := by ext i; simp
          rw [hfilt]
        rw [hprod]; ring
      · simp only [hTS, ↓reduceIte]
        have hex : ∃ i : Fin m, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
          by_contra hall
          push Not at hall
          apply hTS; ext i
          exact ⟨fun hi => by by_contra hni; exact (hall i).2 hni hi, fun hi => (hall i).1 hi⟩
        obtain ⟨i₀, hi₀⟩ := hex
        ext u v
        simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul]
        have hz :
            (∏ i : Fin m,
              ((if i ∈ S then leftProj1 d else leftProj0 d) *
               (if i ∈ T then (1 / Real.sqrt (r * s)) • Matrix.of fun (a : NZVec d) (b : Vec d) => f2Chi a.1 b
                else (1 / Real.sqrt (r * s)) • Matrix.of fun (_ : NZVec d) (_ : Vec d) => (1 : ℝ)) *
               (if i ∈ S then rightProj1 d else rightProj0 d)) (u i) (v i)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp only [h1, h2, ↓reduceIte, r, s]
            rw [hp11J]; rfl
          · simp only [h1, h2, ↓reduceIte, r, s]
            rw [hp00A]; rfl
        rw [hz, mul_zero]
    simp_rw [hterm]
    simp
  -- 3. `kronU d m S * (kronU d m S)ᵀ = kronLeftProj d m S` and `trace (kronLeftProj d m S) = (r - 1)^|S|`.
  have hUU : ∀ S : Finset (Fin m),
      kronU d m S * (kronU d m S)ᵀ = kronLeftProj d m S := by
    intro S
    have hUt : (kronU d m S)ᵀ =
        Matrix.of fun (v : RectR d m) (u : RectL d m) =>
          ∏ i : Fin m, (if i ∈ S then (blockU1 d)ᵀ else (blockU0 d)ᵀ) (v i) (u i) := by
      ext v u
      simp only [Matrix.transpose_apply, kronU, Matrix.of_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> rfl
    rw [hUt]
    unfold kronU kronLeftProj
    rw [kron_mul]
    ext u u'; simp only [Matrix.of_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [hU1U1, hU0U0]
  have htrP : ∀ S : Finset (Fin m),
      Matrix.trace (kronLeftProj d m S) = (r - 1) ^ S.card := by
    intro S
    unfold kronLeftProj
    rw [kron_trace]
    have hfac : ∀ i : Fin m,
        Matrix.trace (if i ∈ S then leftProj1 d else leftProj0 d) = if i ∈ S then r - 1 else 1 := by
      intro i; by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, r]; exact htr1
      · simp only [hi, ↓reduceIte]; exact htr0
    simp_rw [hfac]
    rw [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, mul_one]
    have hfilt : Finset.univ.filter (fun i : Fin m => i ∈ S) = S := by ext i; simp
    rw [hfilt]
  -- 4. Exact nuclear norm of each pinched block via `nuclearNorm_of_mul_transpose_eq_sq_smul_proj`.
  have hblock_norm : ∀ S : Finset (Fin m),
      nuclearNorm (kronLeftProj d m S * coupledMatrix d m p * kronRightProj d m S) =
        |p S| * (letterWeight d) ^ S.card := by
    intro S
    rw [hpinch S]
    set c : ℝ := p S * (1 / Real.sqrt r) ^ S.card
    have hMM : (c • kronU d m S) * (c • kronU d m S)ᵀ = (c ^ 2) • kronLeftProj d m S := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hUU S, smul_smul, sq]
    rw [nuclearNorm_of_mul_transpose_eq_sq_smul_proj (c • kronU d m S) c (kronLeftProj d m S)
      (by simpa using hPorth S S) hMM, htrP S]
    have hc_abs : |c| = |p S| * (1 / Real.sqrt r) ^ S.card := by
      simp only [c, abs_mul, abs_pow, abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))]
    rw [hc_abs, mul_assoc, ← mul_pow]
    congr 2
    unfold letterWeight
    have hr1 : r - 1 = (2 : ℝ) ^ d - 2 := by ring
    rw [hr1]
    ring
  refine ⟨hblock_norm, ?_⟩
  have hpinched := nuclearNorm_pinched_block_le (kronLeftProj d m) (kronRightProj d m)
    hPsymm hPorth hRsymm hRorth (coupledMatrix d m p)
  simp_rw [← hblock_norm]
  exact hpinched

end CoupledLetters

/-! ## Section 6 · Exact Degree Induction `(11)`, `AND_k` Sharpness & Decay Certificate -/

section DegreeInduction

/-- Sign convention for Boolean cube letters: `false ↦ +1`, `true ↦ -1`. -/
def signBool (b : Bool) : ℝ := if b then -1 else 1

lemma signBool_sq (b : Bool) : signBool b ^ 2 = 1 := by cases b <;> norm_num [signBool]
lemma signBool_mul_self (b : Bool) : signBool b * signBool b = 1 := by cases b <;> norm_num [signBool]

/-- Walsh character `χ_S(y) = ∏_{i ∈ S} signBool(y_i)` on `Fin m → Bool`. -/
def chi {m : ℕ} (S : Finset (Fin m)) (y : Fin m → Bool) : ℝ :=
  ∏ i ∈ S, signBool (y i)

lemma chi_sq {m : ℕ} (S : Finset (Fin m)) (y : Fin m → Bool) : chi S y ^ 2 = 1 := by
  unfold chi
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => signBool_sq (y i)

lemma chi_mul {m : ℕ} (S T : Finset (Fin m)) (y : Fin m → Bool) :
    chi S y * chi T y = chi (symmDiff S T) y := by
  classical
  unfold chi
  have h1 : (∏ i ∈ S, signBool (y i)) = ∏ i : Fin m, if i ∈ S then signBool (y i) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext i; simp
  have h2 : (∏ i ∈ T, signBool (y i)) = ∏ i : Fin m, if i ∈ T then signBool (y i) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext i; simp
  have h3 : (∏ i ∈ symmDiff S T, signBool (y i)) =
      ∏ i : Fin m, if i ∈ symmDiff S T then signBool (y i) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext i; simp
  rw [h1, h2, h3, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [hS, hT, symmDiff_def, signBool_mul_self]

/-- Exact Walsh orthogonality on `(Fin m → Bool)`. -/
theorem walsh_orthogonality {m : ℕ} (S T : Finset (Fin m)) :
    uavg (fun y : Fin m → Bool => chi S y * chi T y) = if S = T then 1 else 0 := by
  classical
  simp_rw [chi_mul]
  unfold uavg chi
  have hsum : (∑ y : Fin m → Bool, ∏ i ∈ symmDiff S T, signBool (y i)) =
      if symmDiff S T = ∅ then (2 : ℝ) ^ m else 0 := by
    have hrew : ∀ y : Fin m → Bool,
        (∏ i ∈ symmDiff S T, signBool (y i)) =
          ∏ i : Fin m, if i ∈ symmDiff S T then signBool (y i) else 1 := by
      intro y
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1; ext i; simp
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun i b => if i ∈ symmDiff S T then signBool b else 1)]
    have hbit : ∀ i : Fin m,
        (∑ b : Bool, if i ∈ symmDiff S T then signBool b else 1) =
          if i ∈ symmDiff S T then 0 else 2 := by
      intro i; rw [Fintype.sum_bool]; split_ifs <;> norm_num [signBool]
    simp_rw [hbit]
    by_cases he : symmDiff S T = ∅
    · simp [he]
    · simp only [he, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rw [hsum]
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
    simp [Fintype.card_fin, Fintype.card_bool]
  rw [hcard]
  by_cases hST : S = T
  · subst hST; simp
  · have hne : symmDiff S T ≠ ∅ := fun h => hST (symmDiff_eq_bot.mp h)
    simp [hST, hne]

/-- Walsh coefficient `p̂(S) = 𝔼_y[p(y) χ_S(y)]`. -/
def walshCoeff {m : ℕ} (p : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  uavg (fun y : Fin m → Bool => p y * chi S y)

/-- Exact Walsh inversion on `(Fin m → Bool)`: `p(y) = ∑_S p̂(S) χ_S(y)`. -/
theorem walsh_inversion {m : ℕ} (p : (Fin m → Bool) → ℝ) (y : Fin m → Bool) :
    ∑ S : Finset (Fin m), walshCoeff p S * chi S y = p y := by
  classical
  unfold walshCoeff uavg
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
    simp [Fintype.card_fin, Fintype.card_bool]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm, hcard]
  have hinner : ∀ x : Fin m → Bool,
      (∑ S : Finset (Fin m), p x * chi S x * chi S y) = if x = y then (2 : ℝ) ^ m * p y else 0 := by
    intro x
    have hfac : (∑ S : Finset (Fin m), p x * chi S x * chi S y) =
        p x * ∑ S : Finset (Fin m), ∏ i ∈ S, (signBool (x i) * signBool (y i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [mul_assoc, chi, chi, ← Finset.prod_mul_distrib]
    rw [hfac]
    have hprod : (∑ S : Finset (Fin m), ∏ i ∈ S, (signBool (x i) * signBool (y i))) =
        ∏ i : Fin m, (signBool (x i) * signBool (y i) + 1) := by
      rw [Fintype.prod_add (f := fun i : Fin m => signBool (x i) * signBool (y i))
        (g := fun _ : Fin m => (1 : ℝ))]
      refine Finset.sum_congr rfl fun S _ => by simp
    rw [hprod]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, signBool_mul_self]
      have : (∏ _i : Fin m, ((1 : ℝ) + 1)) = (2 : ℝ) ^ m := by norm_num
      rw [this]; ring
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ i : Fin m, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hzero : signBool (x i₀) * signBool (y i₀) + 1 = 0 := by
        cases hx : x i₀ <;> cases hy : y i₀ <;> simp_all [signBool]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero]
  simp_rw [hinner]
  simp

/-- Weighted letter-spectrum norm `‖p‖_t = ∑_S |p̂(S)| t^{|S|}`. -/
def weightedNorm {m : ℕ} (t : ℝ) (p : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ S : Finset (Fin m), |walshCoeff p S| * t ^ S.card

/-- Walsh degree of `p`: maximum `|S|` over nonzero `p̂(S)` (`0` if `p ≡ 0`). -/
def polyDeg {m : ℕ} (p : (Fin m → Bool) → ℝ) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin m) => walshCoeff p S ≠ 0)).sup Finset.card

lemma walshCoeff_eq_zero_of_gt_polyDeg {m : ℕ} (p : (Fin m → Bool) → ℝ)
    {S : Finset (Fin m)} (hS : polyDeg p < S.card) : walshCoeff p S = 0 := by
  by_contra hne
  have hmem : S ∈ Finset.univ.filter (fun T : Finset (Fin m) => walshCoeff p T ≠ 0) := by
    simp [hne]
  have hle : S.card ≤ polyDeg p := Finset.le_sup (f := Finset.card) hmem
  omega

lemma exists_walshCoeff_ne_zero_of_ne_zero {m : ℕ} {p : (Fin m → Bool) → ℝ}
    (hp : ∃ y, p y ≠ 0) :
    ∃ S : Finset (Fin m), S.card = polyDeg p ∧ walshCoeff p S ≠ 0 := by
  obtain ⟨y, hy⟩ := hp
  have hne_set : (Finset.univ.filter (fun S : Finset (Fin m) => walshCoeff p S ≠ 0)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall0 : ∀ S : Finset (Fin m), walshCoeff p S = 0 := by
      intro S
      by_contra hne
      have : S ∈ Finset.univ.filter (fun T : Finset (Fin m) => walshCoeff p T ≠ 0) := by simp [hne]
      rw [hempty] at this
      exact Finset.notMem_empty S this
    have hpy := walsh_inversion p y
    simp [hall0] at hpy
    exact hy hpy.symm
  obtain ⟨S, hSmem, hScard⟩ := Finset.exists_mem_eq_sup _ hne_set Finset.card
  exact ⟨S, hScard.symm, (Finset.mem_filter.mp hSmem).2⟩

/-- Coordinate restriction of `p : (Fin (m+1) → Bool) → ℝ` at index `i` to value `b`. -/
def restrictCoord {m : ℕ} (p : (Fin (m + 1) → Bool) → ℝ) (i : Fin (m + 1)) (b : Bool) :
    (Fin m → Bool) → ℝ :=
  fun y => p (Fin.insertNth i b y)

/-- Embedding a subset `T ⊆ Fin m` into `Fin (m + 1)` skipping `i`. -/
def liftSet {m : ℕ} (i : Fin (m + 1)) (T : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  T.map ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩

lemma not_mem_liftSet {m : ℕ} (i : Fin (m + 1)) (T : Finset (Fin m)) : i ∉ liftSet i T := by
  simp only [liftSet, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  intro j _ h
  exact Fin.succAbove_ne i j h

lemma card_liftSet {m : ℕ} (i : Fin (m + 1)) (T : Finset (Fin m)) :
    (liftSet i T).card = T.card := Finset.card_map _

/-- Exact Walsh coefficients of coordinate restrictions `p_+` (`b = false`) and `p_-` (`b = true`):
`p̂_+(T) = p̂(lift T) + p̂(insert i (lift T))` and `p̂_-(T) = p̂(lift T) - p̂(insert i (lift T))`. -/
lemma walshCoeff_restrictCoord {m : ℕ} (p : (Fin (m + 1) → Bool) → ℝ)
    (i : Fin (m + 1)) (T : Finset (Fin m)) :
    walshCoeff (restrictCoord p i false) T =
      walshCoeff p (liftSet i T) + walshCoeff p (insert i (liftSet i T)) ∧
    walshCoeff (restrictCoord p i true) T =
      walshCoeff p (liftSet i T) - walshCoeff p (insert i (liftSet i T)) := by
  -- Bijection `(Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool)` via `Fin.insertNth i`.
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun q => Fin.insertNth i q.1 q.2
      invFun := fun x => (x i, Fin.removeNth i x)
      left_inv := fun ⟨b, y⟩ => by
        ext
        · simp
        · simp [Fin.removeNth]
      right_inv := fun x => Fin.insertNth_self_removeNth i x }
  have hchi_lift : ∀ (b : Bool) (y : Fin m → Bool),
      chi (liftSet i T) (Fin.insertNth i b y) = chi T y := by
    intro b y
    simp only [chi, liftSet, Finset.prod_map, Function.Embedding.coeFn_mk,
      Fin.insertNth_apply_succAbove]
  have hchi_ins : ∀ (b : Bool) (y : Fin m → Bool),
      chi (insert i (liftSet i T)) (Fin.insertNth i b y) = signBool b * chi T y := by
    intro b y
    rw [chi, Finset.prod_insert (not_mem_liftSet i T), Fin.insertNth_apply_same]
    congr 1
    exact hchi_lift b y
  have hdecomp : ∀ (S : Finset (Fin (m + 1))),
      walshCoeff p S =
        (uavg (fun y : Fin m → Bool => p (Fin.insertNth i false y) * chi S (Fin.insertNth i false y)) +
         uavg (fun y : Fin m → Bool => p (Fin.insertNth i true y) * chi S (Fin.insertNth i true y))) / 2 := by
    intro S
    unfold walshCoeff uavg
    have hsum := Fintype.sum_equiv e (fun q => p (e q) * chi S (e q))
      (fun x => p x * chi S x) (fun _ => rfl)
    rw [← hsum, Fintype.sum_prod_type, Fintype.sum_bool]
    have hcard1 : (Fintype.card (Fin (m + 1) → Bool) : ℝ) = 2 * (Fintype.card (Fin m → Bool) : ℝ) := by
      simp [Fintype.card_fin, Fintype.card_bool, pow_succ]
      ring
    rw [hcard1]
    simp only [e, Equiv.coe_fn_mk]
    ring
  have hL : walshCoeff p (liftSet i T) =
      (walshCoeff (restrictCoord p i false) T + walshCoeff (restrictCoord p i true) T) / 2 := by
    rw [hdecomp (liftSet i T)]
    simp_rw [hchi_lift]
    rfl
  have hI : walshCoeff p (insert i (liftSet i T)) =
      (walshCoeff (restrictCoord p i false) T - walshCoeff (restrictCoord p i true) T) / 2 := by
    rw [hdecomp (insert i (liftSet i T))]
    simp_rw [hchi_ins]
    simp only [signBool, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, mul_neg]
    have hneg : uavg (fun y : Fin m → Bool => -(p (Fin.insertNth i true y) * chi T y)) =
        -uavg (fun y : Fin m → Bool => p (Fin.insertNth i true y) * chi T y) := by
      unfold uavg; rw [Finset.sum_neg_distrib, neg_div]
    rw [hneg]
    rfl
  constructor <;> linarith

lemma walshCoeff_sub {m : ℕ} (f g : (Fin m → Bool) → ℝ) (T : Finset (Fin m)) :
    walshCoeff (fun y => f y - g y) T = walshCoeff f T - walshCoeff g T := by
  unfold walshCoeff uavg
  simp_rw [sub_mul, Finset.sum_sub_distrib, sub_div]

/-- **Restriction splitting inequality (Seam 66W, Loop 4)**:
for ANY `p` on `m + 1` variables, any coordinate `i`, and any `t ≥ 1`:
```
  max(‖p_+‖_t, ‖p_-‖_t) + ((t - 1) / 2) * ‖p_+ - p_-‖_t ≤ ‖p‖_t.
```
-/
theorem weightedNorm_restrict_split {m : ℕ} {t : ℝ} (ht : 1 ≤ t)
    (p : (Fin (m + 1) → Bool) → ℝ) (i : Fin (m + 1)) :
    let pPlus := restrictCoord p i false
    let pMinus := restrictCoord p i true
    max (weightedNorm t pPlus) (weightedNorm t pMinus) +
      ((t - 1) / 2) * weightedNorm t (fun y => pPlus y - pMinus y) ≤
        weightedNorm t p := by
  classical
  intro pPlus pMinus
  -- Split `Finset (Fin (m + 1))` into subsets not containing `i` and subsets containing `i`.
  have hsplit : weightedNorm t p =
      ∑ T : Finset (Fin m),
        (|walshCoeff p (liftSet i T)| + t * |walshCoeff p (insert i (liftSet i T))|) * t ^ T.card := by
    unfold weightedNorm
    let e : Bool × Finset (Fin m) ≃ Finset (Fin (m + 1)) :=
      { toFun := fun q => if q.1 then insert i (liftSet i q.2) else liftSet i q.2
        invFun := fun S => (decide (i ∈ S), (S.erase i).preimage (Fin.succAbove i)
          (Fin.succAbove_right_injective.injOn))
        left_inv := fun ⟨b, T⟩ => by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, not_mem_liftSet, decide_false, Prod.mk.injEq,
              true_and]
            ext j
            simp [liftSet, Fin.succAbove_ne]
          · simp only [↓reduceIte, Finset.mem_insert_self, decide_true, Prod.mk.injEq, true_and]
            ext j
            simp [liftSet, Fin.succAbove_ne]
        right_inv := fun S => by
          by_cases hi : i ∈ S
          · simp only [hi, decide_true, ↓reduceIte]
            ext x
            by_cases hx : x = i
            · subst hx; simp [hi]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
              simp [liftSet, hx]
          · simp only [hi, decide_false]
            ext x
            by_cases hx : x = i
            · subst hx; simp [hi, not_mem_liftSet]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
              simp [liftSet, hx] }
    rw [← Fintype.sum_equiv e (fun q => |walshCoeff p (e q)| * t ^ (e q).card)
      (fun S => |walshCoeff p S| * t ^ S.card) (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [e, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true,
      Finset.card_insert_of_notMem (not_mem_liftSet i T), card_liftSet, pow_succ']
    ring
  have hA : weightedNorm t pPlus ≤
      ∑ T : Finset (Fin m),
        (|walshCoeff p (liftSet i T)| + |walshCoeff p (insert i (liftSet i T))|) * t ^ T.card := by
    unfold weightedNorm
    refine Finset.sum_le_sum fun T _ => ?_
    rw [(walshCoeff_restrictCoord p i T).1]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
  have hB : weightedNorm t pMinus ≤
      ∑ T : Finset (Fin m),
        (|walshCoeff p (liftSet i T)| + |walshCoeff p (insert i (liftSet i T))|) * t ^ T.card := by
    unfold weightedNorm
    refine Finset.sum_le_sum fun T _ => ?_
    rw [(walshCoeff_restrictCoord p i T).2]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
  have hDiff : ((t - 1) / 2) * weightedNorm t (fun y => pPlus y - pMinus y) =
      ∑ T : Finset (Fin m), (t - 1) * |walshCoeff p (insert i (liftSet i T))| * t ^ T.card := by
    unfold weightedNorm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [walshCoeff_sub, (walshCoeff_restrictCoord p i T).1, (walshCoeff_restrictCoord p i T).2]
    have hsub : walshCoeff p (liftSet i T) + walshCoeff p (insert i (liftSet i T)) -
        (walshCoeff p (liftSet i T) - walshCoeff p (insert i (liftSet i T))) =
        2 * walshCoeff p (insert i (liftSet i T)) := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [hsplit, hDiff]
  have hmax : max (weightedNorm t pPlus) (weightedNorm t pMinus) ≤
      ∑ T : Finset (Fin m),
        (|walshCoeff p (liftSet i T)| + |walshCoeff p (insert i (liftSet i T))|) * t ^ T.card :=
    max_le hA hB
  have hsum_eq :
      (∑ T : Finset (Fin m),
        (|walshCoeff p (liftSet i T)| + |walshCoeff p (insert i (liftSet i T))|) * t ^ T.card) +
      (∑ T : Finset (Fin m), (t - 1) * |walshCoeff p (insert i (liftSet i T))| * t ^ T.card) =
      ∑ T : Finset (Fin m),
        (|walshCoeff p (liftSet i T)| + t * |walshCoeff p (insert i (liftSet i T))|) * t ^ T.card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => by ring
  linarith

/-- **Seam 66W, Equation `(11)` Core Induction**:
for EVERY `m : ℕ`, EVERY `t ≥ 1`, and ANY nonzero integer-valued polynomial `p` on `m` sign
variables:
```
  ((1 + t) / 2) ^ deg(p) ≤ ‖p‖_t.
```
-/
theorem degree_induction_weightedNorm :
    ∀ (m : ℕ) {t : ℝ}, 1 ≤ t →
      ∀ (p : (Fin m → Bool) → ℝ),
        (∀ y, ∃ z : ℤ, p y = (z : ℝ)) →
        (∃ y, p y ≠ 0) →
        ((1 + t) / 2) ^ polyDeg p ≤ weightedNorm t p := by
  intro m
  induction m with
  | zero =>
    intro t _ p hint ⟨y₀, hy₀⟩
    have hdeg0 : polyDeg p = 0 := by
      unfold polyDeg
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro S _
      simp [Finset.eq_empty_of_isEmpty S]
    rw [hdeg0, pow_zero]
    obtain ⟨z, hz⟩ := hint y₀
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, Int.cast_zero] at hz; exact hy₀ hz
    have hz_ge : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
    have hcoeff : walshCoeff p ∅ = p y₀ := by
      unfold walshCoeff uavg chi
      have huniq : ∀ y : Fin 0 → Bool, y = y₀ := fun y => funext fun i => Fin.elim0 i
      have hcard : Fintype.card (Fin 0 → Bool) = 1 := by simp
      have hsum : (∑ y : Fin 0 → Bool, p y * ∏ i ∈ (∅ : Finset (Fin 0)), signBool (y i)) = p y₀ := by
        rw [Finset.sum_eq_single y₀]
        · simp
        · intro y _ hne; exact absurd (huniq y) hne
        · intro h; exact absurd (Finset.mem_univ y₀) h
      rw [hsum, hcard]
      norm_num
    calc
      (1 : ℝ) ≤ |(z : ℝ)| := hz_ge
      _ = |walshCoeff p ∅| * t ^ (∅ : Finset (Fin 0)).card := by rw [hcoeff, hz]; simp
      _ ≤ weightedNorm t p :=
            Finset.single_le_sum (f := fun S : Finset (Fin 0) => |walshCoeff p S| * t ^ S.card)
              (fun _ _ => by positivity) (Finset.mem_univ ∅)
  | succ m ih =>
    intro t ht p hint hne
    by_cases hdeg : polyDeg p = 0
    · rw [hdeg, pow_zero]
      -- Constant nonzero integer function: `p y = walshCoeff p ∅` for all `y`.
      obtain ⟨y₀, hy₀⟩ := hne
      have hconst : p y₀ = walshCoeff p ∅ := by
        rw [← walsh_inversion p y₀, Finset.sum_eq_single ∅]
        · simp [chi]
        · intro S _ hSne
          have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
          rw [walshCoeff_eq_zero_of_gt_polyDeg p (by omega), zero_mul]
        · intro h; exact absurd (Finset.mem_univ ∅) h
      obtain ⟨z, hz⟩ := hint y₀
      have hz_ne : z ≠ 0 := by intro h0; rw [h0, Int.cast_zero] at hz; exact hy₀ hz
      have hz_ge : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
      calc
        (1 : ℝ) ≤ |(z : ℝ)| := hz_ge
        _ = |walshCoeff p ∅| * t ^ (∅ : Finset (Fin (m + 1))).card := by
              rw [← hconst, hz]; simp
        _ ≤ weightedNorm t p :=
              Finset.single_le_sum
                (f := fun S : Finset (Fin (m + 1)) => |walshCoeff p S| * t ^ S.card)
                (fun _ _ => by positivity) (Finset.mem_univ ∅)
    · -- `polyDeg p = k ≥ 1`: pick `S₀` with `|S₀| = k` and `p̂(S₀) ≠ 0`, and `i ∈ S₀`.
      obtain ⟨S₀, hS₀card, hS₀ne⟩ := exists_walshCoeff_ne_zero_of_ne_zero hne
      have hS₀pos : 0 < S₀.card := by omega
      obtain ⟨i, hiS₀⟩ := Finset.card_pos.mp hS₀pos
      let T₀ : Finset (Fin m) :=
        (S₀.erase i).preimage (Fin.succAbove i) Fin.succAbove_right_injective.injOn
      have hS₀_eq : S₀ = insert i (liftSet i T₀) := by
        ext x
        by_cases hx : x = i
        · subst hx; simp [hiS₀]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
          simp [T₀, liftSet, hx]
      have hT₀card : T₀.card = polyDeg p - 1 := by
        have h1 : S₀.card = T₀.card + 1 := by
          rw [hS₀_eq, Finset.card_insert_of_notMem (not_mem_liftSet i T₀), card_liftSet]
        omega
      let pPlus := restrictCoord p i false
      let pMinus := restrictCoord p i true
      let pDiff : (Fin m → Bool) → ℝ := fun y => pPlus y - pMinus y
      have hintPlus : ∀ y, ∃ z : ℤ, pPlus y = (z : ℝ) := fun y => hint _
      have hintMinus : ∀ y, ∃ z : ℤ, pMinus y = (z : ℝ) := fun y => hint _
      have hintDiff : ∀ y, ∃ z : ℤ, pDiff y = (z : ℝ) := fun y => by
        obtain ⟨z₁, hz₁⟩ := hintPlus y
        obtain ⟨z₂, hz₂⟩ := hintMinus y
        exact ⟨z₁ - z₂, by simp [pDiff, hz₁, hz₂]⟩
      -- `walshCoeff pDiff T₀ = 2 * walshCoeff p S₀ ≠ 0`.
      have hDiffT₀ : walshCoeff pDiff T₀ ≠ 0 := by
        rw [walshCoeff_sub, (walshCoeff_restrictCoord p i T₀).1, (walshCoeff_restrictCoord p i T₀).2]
        have h2 : walshCoeff p (liftSet i T₀) + walshCoeff p (insert i (liftSet i T₀)) -
            (walshCoeff p (liftSet i T₀) - walshCoeff p (insert i (liftSet i T₀))) =
            2 * walshCoeff p S₀ := by rw [← hS₀_eq]; ring
        rw [h2]
        exact mul_ne_zero (by norm_num) hS₀ne
      have hDiff_ne : ∃ y, pDiff y ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hDiffT₀
        unfold walshCoeff uavg
        simp [hall]
      have hDiff_deg : polyDeg p - 1 ≤ polyDeg pDiff := by
        rw [← hT₀card]
        exact Finset.le_sup (f := Finset.card) (by simp [hDiffT₀])
      have hbase_ge1 : (1 : ℝ) ≤ (1 + t) / 2 := by linarith
      have hIH_diff : ((1 + t) / 2) ^ (polyDeg p - 1) ≤ weightedNorm t pDiff := by
        calc
          ((1 + t) / 2) ^ (polyDeg p - 1) ≤ ((1 + t) / 2) ^ polyDeg pDiff :=
            pow_le_pow_right₀ hbase_ge1 hDiff_deg
          _ ≤ weightedNorm t pDiff := ih ht pDiff hintDiff hDiff_ne
      -- At least one of `pPlus`, `pMinus` has nonzero coefficient at `T₀`, hence degree `≥ k - 1`.
      have hmax_ge : ((1 + t) / 2) ^ (polyDeg p - 1) ≤
          max (weightedNorm t pPlus) (weightedNorm t pMinus) := by
        have hor : walshCoeff pPlus T₀ ≠ 0 ∨ walshCoeff pMinus T₀ ≠ 0 := by
          by_contra hboth
          push Not at hboth
          apply hDiffT₀
          rw [walshCoeff_sub, hboth.1, hboth.2, sub_self]
        rcases hor with hp1 | hp2
        · have hne1 : ∃ y, pPlus y ≠ 0 := by
            by_contra hall; push Not at hall
            apply hp1; unfold walshCoeff uavg; simp [hall]
          have hdeg1 : polyDeg p - 1 ≤ polyDeg pPlus := by
            rw [← hT₀card]; exact Finset.le_sup (f := Finset.card) (by simp [hp1])
          calc
            ((1 + t) / 2) ^ (polyDeg p - 1) ≤ ((1 + t) / 2) ^ polyDeg pPlus :=
              pow_le_pow_right₀ hbase_ge1 hdeg1
            _ ≤ weightedNorm t pPlus := ih ht pPlus hintPlus hne1
            _ ≤ max (weightedNorm t pPlus) (weightedNorm t pMinus) := le_max_left _ _
        · have hne2 : ∃ y, pMinus y ≠ 0 := by
            by_contra hall; push Not at hall
            apply hp2; unfold walshCoeff uavg; simp [hall]
          have hdeg2 : polyDeg p - 1 ≤ polyDeg pMinus := by
            rw [← hT₀card]; exact Finset.le_sup (f := Finset.card) (by simp [hp2])
          calc
            ((1 + t) / 2) ^ (polyDeg p - 1) ≤ ((1 + t) / 2) ^ polyDeg pMinus :=
              pow_le_pow_right₀ hbase_ge1 hdeg2
            _ ≤ weightedNorm t pMinus := ih ht pMinus hintMinus hne2
            _ ≤ max (weightedNorm t pPlus) (weightedNorm t pMinus) := le_max_right _ _
      -- Combine via `weightedNorm_restrict_split`.
      have hsplit := weightedNorm_restrict_split ht p i
      have hpow_step : ((1 + t) / 2) ^ polyDeg p =
          ((1 + t) / 2) ^ (polyDeg p - 1) + ((t - 1) / 2) * ((1 + t) / 2) ^ (polyDeg p - 1) := by
        have hk1 : polyDeg p = (polyDeg p - 1) + 1 := by omega
        conv_lhs => rw [hk1, pow_succ]
        ring
      rw [hpow_step]
      have ht1 : 0 ≤ (t - 1) / 2 := by linarith
      calc
        ((1 + t) / 2) ^ (polyDeg p - 1) + ((t - 1) / 2) * ((1 + t) / 2) ^ (polyDeg p - 1)
            ≤ max (weightedNorm t pPlus) (weightedNorm t pMinus) +
              ((t - 1) / 2) * weightedNorm t pDiff :=
                add_le_add hmax_ge (mul_le_mul_of_nonneg_left hIH_diff ht1)
        _ ≤ weightedNorm t p := hsplit

/-- The `k`-variable conjunction `AND_k(y) = ∏_{i < k} (1 + Y_i)/2 = [y ≡ false]`. -/
def andPoly (k : ℕ) (y : Fin k → Bool) : ℝ :=
  if y = fun _ => false then 1 else 0

/-- Exact Walsh coefficients of `AND_k`: `2^{-k}` on every subset `S ⊆ Fin k`. -/
lemma andPoly_walshCoeff (k : ℕ) (S : Finset (Fin k)) :
    walshCoeff (andPoly k) S = (2 : ℝ)⁻¹ ^ k := by
  unfold walshCoeff uavg andPoly
  have hsum : (∑ y : Fin k → Bool, (if y = fun _ => false then (1 : ℝ) else 0) * chi S y) = 1 := by
    rw [Finset.sum_eq_single (fun _ : Fin k => false)]
    · simp [chi, signBool]
    · intro y _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcard : (Fintype.card (Fin k → Bool) : ℝ) = (2 : ℝ) ^ k := by
    simp [Fintype.card_fin, Fintype.card_bool]
  rw [hsum, hcard, inv_pow, one_div]

/-- **Exact sharpness of `(11)` via `AND_k`** (Opus-5.5 `P2-4` tightness control):
for ALL `k : ℕ` and ALL `t ≥ 0`, `AND_k` is integer-valued, has `polyDeg (andPoly k) = k`, and
attains exact ratio `1`: `‖AND_k‖_t = ((1 + t) / 2) ^ k`. -/
theorem andPoly_sharpness (k : ℕ) (t : ℝ) :
    (∀ y, ∃ z : ℤ, andPoly k y = (z : ℝ)) ∧
    polyDeg (andPoly k) = k ∧
    weightedNorm t (andPoly k) = ((1 + t) / 2) ^ k := by
  have hint : ∀ y : Fin k → Bool, ∃ z : ℤ, andPoly k y = (z : ℝ) := by
    intro y; unfold andPoly; split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have hne : ∀ S : Finset (Fin k), walshCoeff (andPoly k) S ≠ 0 := by
    intro S; rw [andPoly_walshCoeff]; positivity
  have hdeg : polyDeg (andPoly k) = k := by
    unfold polyDeg
    apply le_antisymm
    · apply Finset.sup_le
      intro S _
      simpa using Finset.card_le_univ S
    · have hmem : (Finset.univ : Finset (Fin k)) ∈
          Finset.univ.filter (fun S : Finset (Fin k) => walshCoeff (andPoly k) S ≠ 0) := by
        simp [hne]
      have hle := Finset.le_sup (f := Finset.card) hmem
      simpa using hle
  have hnorm : weightedNorm t (andPoly k) = ((1 + t) / 2) ^ k := by
    unfold weightedNorm
    simp_rw [andPoly_walshCoeff, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k),
      ← Finset.mul_sum]
    have hbinom : (∑ S : Finset (Fin k), t ^ S.card) = (1 + t) ^ k := by
      have h := Fintype.prod_add (f := fun _ : Fin k => t) (g := fun _ : Fin k => (1 : ℝ))
      have h1 : (∏ _i : Fin k, (t + 1)) = (1 + t) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_comm]
      rw [h1] at h
      rw [h]
      refine Finset.sum_congr rfl fun S _ => by simp
    rw [hbinom, inv_pow, ← div_eq_inv_mul, ← div_pow]
  exact ⟨hint, hdeg, hnorm⟩

/-- **Dyadic integrality of degree-`k` Walsh coefficients (Loop 4)**:
for EVERY `k : ℕ`, EVERY `m : ℕ`, and ANY integer-valued `p` of degree at most `k`,
every Walsh coefficient satisfies `2^k p̂(S) ∈ ℤ`. -/
theorem walshCoeff_dyadic_int :
    ∀ (k m : ℕ) (p : (Fin m → Bool) → ℝ),
      (∀ y, ∃ z : ℤ, p y = (z : ℝ)) →
      (∀ S : Finset (Fin m), k < S.card → walshCoeff p S = 0) →
      ∀ S : Finset (Fin m), ∃ z : ℤ, (2 : ℝ) ^ k * walshCoeff p S = (z : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro m p hint hdeg S
    by_cases hS : S = ∅
    · subst hS
      obtain ⟨z, hz⟩ := hint (fun _ => false)
      have hinv := walsh_inversion p (fun _ => false)
      rw [Finset.sum_eq_single ∅] at hinv
      · simp only [chi, Finset.prod_empty, mul_one] at hinv
        exact ⟨z, by rw [pow_zero, one_mul, hinv, hz]⟩
      · intro T _ hTne
        have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTne)
        rw [hdeg T hpos, zero_mul]
      · intro h; exact absurd (Finset.mem_univ ∅) h
    · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      exact ⟨0, by rw [hdeg S hpos, mul_zero]; norm_cast⟩
  | succ k ih =>
    intro m p hint hdeg
    -- Step 1: Every nonempty `S` picks `i ∈ S` and reduces via `p_+ - p_-` of degree `≤ k`.
    have hnonempty : ∀ S : Finset (Fin m), S ≠ ∅ →
        ∃ z : ℤ, (2 : ℝ) ^ (k + 1) * walshCoeff p S = (z : ℝ) := by
      intro S hSne
      cases m with
      | zero => exact absurd (Finset.eq_empty_of_isEmpty S) hSne
      | succ m' =>
        obtain ⟨i, hiS⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
        let T : Finset (Fin m') :=
          (S.erase i).preimage (Fin.succAbove i) Fin.succAbove_right_injective.injOn
        have hSeq : S = insert i (liftSet i T) := by
          ext x
          by_cases hx : x = i
          · subst hx; simp [hiS]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
            simp [T, liftSet, hx]
        let q : (Fin m' → Bool) → ℝ := fun y =>
          restrictCoord p i false y - restrictCoord p i true y
        have hqint : ∀ y, ∃ z : ℤ, q y = (z : ℝ) := fun y => by
          obtain ⟨z₁, hz₁⟩ := hint (Fin.insertNth i false y)
          obtain ⟨z₂, hz₂⟩ := hint (Fin.insertNth i true y)
          exact ⟨z₁ - z₂, by simp [q, restrictCoord, hz₁, hz₂]⟩
        have hqcoeff : ∀ U : Finset (Fin m'),
            walshCoeff q U = 2 * walshCoeff p (insert i (liftSet i U)) := by
          intro U
          rw [walshCoeff_sub, (walshCoeff_restrictCoord p i U).1, (walshCoeff_restrictCoord p i U).2]
          ring
        have hqdeg : ∀ U : Finset (Fin m'), k < U.card → walshCoeff q U = 0 := by
          intro U hU
          rw [hqcoeff]
          have hcard : k + 1 < (insert i (liftSet i U)).card := by
            rw [Finset.card_insert_of_notMem (not_mem_liftSet i U), card_liftSet]; omega
          rw [hdeg _ hcard, mul_zero]
        obtain ⟨z, hz⟩ := ih m' q hqint hqdeg T
        refine ⟨z, ?_⟩
        rw [hSeq, pow_succ, mul_assoc, ← hqcoeff T]
        exact hz
    -- Step 2: Handle `S = ∅` via `p(false, ..., false) = p̂(∅) + ∑_{T ≠ ∅} p̂(T)`.
    intro S
    by_cases hS : S = ∅
    · subst hS
      obtain ⟨z₀, hz₀⟩ := hint (fun _ => false)
      choose zf hzf using fun T : {T : Finset (Fin m) // T ≠ ∅} => hnonempty T.1 T.2
      let rest : Finset (Finset (Fin m)) := Finset.univ.erase ∅
      have hinv := walsh_inversion p (fun _ => false)
      have hchi1 : ∀ T : Finset (Fin m), chi T (fun _ => false) = 1 := by
        intro T; simp [chi, signBool]
      simp_rw [hchi1, mul_one] at hinv
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at hinv
      have hsum_int : ∃ zsum : ℤ,
          (2 : ℝ) ^ (k + 1) * (∑ T ∈ rest, walshCoeff p T) = (zsum : ℝ) := by
        have hterm : ∀ T ∈ rest, ∃ z : ℤ, (2 : ℝ) ^ (k + 1) * walshCoeff p T = (z : ℝ) :=
          fun T hT => hnonempty T (Finset.ne_of_mem_erase hT)
        rw [Finset.mul_sum]
        refine ⟨∑ T ∈ rest.attach, zf ⟨T.1, Finset.ne_of_mem_erase T.2⟩, ?_⟩
        rw [Int.cast_sum, ← Finset.sum_attach (s := rest) (f := fun T => (2 : ℝ) ^ (k + 1) * walshCoeff p T)]
        refine Finset.sum_congr rfl fun T _ => hzf ⟨T.1, Finset.ne_of_mem_erase T.2⟩
      obtain ⟨zsum, hzsum⟩ := hsum_int
      refine ⟨(2 : ℤ) ^ (k + 1) * z₀ - zsum, ?_⟩
      push_cast
      have : (2 : ℝ) ^ (k + 1) * walshCoeff p ∅ =
          (2 : ℝ) ^ (k + 1) * p (fun _ => false) - (2 : ℝ) ^ (k + 1) * ∑ T ∈ rest, walshCoeff p T := by
        dsimp only [rest]
        linear_combination (2 : ℝ) ^ (k + 1) * hinv
      rw [this, hz₀, hzsum]
    · exact hnonempty S hS

/-- Tightness of the dyadic denominator `2^k`: for `k ≥ 1`, `2^{k-1} * p̂(∅) = 1/2 ∉ ℤ` for `AND_k`. -/
theorem andPoly_denominator_tight {k : ℕ} (hk : 1 ≤ k) :
    ¬∃ z : ℤ, (2 : ℝ) ^ (k - 1) * walshCoeff (andPoly k) ∅ = (z : ℝ) := by
  rintro ⟨z, hz⟩
  rw [andPoly_walshCoeff] at hz
  have hhalf : (2 : ℝ) ^ (k - 1) * (2 : ℝ)⁻¹ ^ k = (1 / 2 : ℝ) := by
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have h2 : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    rw [inv_pow, hpow]
    field_simp
  rw [hhalf] at hz
  have h2z : (2 : ℤ) * z = 1 := by
    have : (2 : ℝ) * (z : ℝ) = 1 := by linarith
    exact_mod_cast this
  omega

/-- **Support-size bound (Loop 4)**: for any integer-valued `p` and `t ≥ 1`,
`|supp(p̂)| ≤ 2^{deg(p)} * ‖p‖_t`. -/
theorem support_card_le_weightedNorm {m : ℕ} {t : ℝ} (ht : 1 ≤ t)
    (p : (Fin m → Bool) → ℝ) (hint : ∀ y, ∃ z : ℤ, p y = (z : ℝ)) :
    ((Finset.univ.filter (fun S : Finset (Fin m) => walshCoeff p S ≠ 0)).card : ℝ) ≤
      (2 : ℝ) ^ polyDeg p * weightedNorm t p := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ polyDeg p := by positivity
  rw [show ((Finset.univ.filter (fun S : Finset (Fin m) => walshCoeff p S ≠ 0)).card : ℝ) =
      ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin m) => walshCoeff p S ≠ 0), (1 : ℝ) by simp]
  calc
    ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin m) => walshCoeff p S ≠ 0), (1 : ℝ)
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => walshCoeff p S ≠ 0),
            (2 : ℝ) ^ polyDeg p * (|walshCoeff p S| * t ^ S.card) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hne : walshCoeff p S ≠ 0 := (Finset.mem_filter.mp hS).2
          obtain ⟨z, hz⟩ := walshCoeff_dyadic_int (polyDeg p) m p hint
            (fun T hT => walshCoeff_eq_zero_of_gt_polyDeg p hT) S
          have hzne : z ≠ 0 := by
            intro h0; rw [h0, Int.cast_zero] at hz
            exact hne ((mul_eq_zero.mp hz).resolve_left h2pos.ne')
          have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hzne
          have h2abs : (1 : ℝ) ≤ (2 : ℝ) ^ polyDeg p * |walshCoeff p S| := by
            rw [← abs_of_pos h2pos, ← abs_mul, hz]; exact hz1
          have htpow : (1 : ℝ) ≤ t ^ S.card := one_le_pow₀ ht
          nlinarith [abs_nonneg (walshCoeff p S)]
    _ ≤ ∑ S : Finset (Fin m), (2 : ℝ) ^ polyDeg p * (|walshCoeff p S| * t ^ S.card) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = (2 : ℝ) ^ polyDeg p * weightedNorm t p := by rw [← Finset.mul_sum]; rfl

/-! ### Exact Integer-Power & `log₂` Decay Certificate for All `d ≥ 2` (Zero Floats!) -/

/-- `letterWeight d > 1` for all `d ≥ 2`. -/
lemma letterWeight_gt_one {d : ℕ} (hd : 2 ≤ d) : 1 < letterWeight d := by
  unfold letterWeight
  have hnat : (2 : ℕ) ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hs : (4 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hnat
  have hrpos : 0 < (2 : ℝ) ^ d - 1 := by linarith
  rw [one_lt_div (Real.sqrt_pos.mpr hrpos)]
  have hsq : Real.sqrt ((2 : ℝ) ^ d - 1) ^ 2 < ((2 : ℝ) ^ d - 2) ^ 2 := by
    rw [Real.sq_sqrt hrpos.le]; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq

/-- Sharp rational certificate at `d = 2`: `195 / 181 < (1 + t₂) / 2` (from the Pell identity
`4 * 181² - 3 * 209² = 1`) and `(195 / 181)^121 ≥ 2^13`. -/
lemma decay_base_d2 :
    (195 / 181 : ℝ) < (1 + letterWeight 2) / 2 ∧
    (2 : ℝ) ^ 13 ≤ ((1 + letterWeight 2) / 2) ^ 121 := by
  have ht2 : letterWeight 2 = 2 / Real.sqrt 3 := by
    unfold letterWeight; norm_num
  have hrat : (195 / 181 : ℝ) < (1 + letterWeight 2) / 2 := by
    rw [ht2]
    have hsqrt : Real.sqrt 3 < 362 / 209 := by
      have hsq : Real.sqrt 3 ^ 2 < (362 / 209 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hdiv : (209 / 181 : ℝ) < 2 / Real.sqrt 3 := by
      rw [lt_div_iff₀ hsqrt_pos]
      linarith
    linarith
  have hpow_rat : (2 : ℝ) ^ 13 ≤ (195 / 181 : ℝ) ^ 121 := by norm_num
  exact ⟨hrat, hpow_rat.trans (pow_le_pow_left₀ (by norm_num) hrat.le 121)⟩

/-- Uniform sixth-power bound for all `d ≥ 3`: `((1 + t_d) / 2)^6 ≥ 2^d`. -/
lemma decay_base_ge3 {d : ℕ} (hd : 3 ≤ d) :
    (2 : ℝ) ^ d ≤ ((1 + letterWeight d) / 2) ^ 6 := by
  by_cases hd3 : d = 3
  · subst hd3
    have ht3 : (2 : ℝ) < letterWeight 3 := by
      unfold letterWeight
      have h7 : Real.sqrt 7 < 3 := by
        have hsq : Real.sqrt 7 ^ 2 < (3 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]; norm_num
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
      have h7pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
      have hnum : (2 : ℝ) ^ 3 - 2 = 6 := by norm_num
      have hden : (2 : ℝ) ^ 3 - 1 = 7 := by norm_num
      rw [hnum, hden, lt_div_iff₀ h7pos]
      linarith
    have h32 : (3 / 2 : ℝ) < (1 + letterWeight 3) / 2 := by linarith
    have hnum : (2 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ 6 := by norm_num
    exact hnum.trans (pow_le_pow_left₀ (by norm_num) h32.le 6)
  · have hd4 : 4 ≤ d := by omega
    set s : ℝ := (2 : ℝ) ^ d
    have hnat : (2 : ℕ) ^ 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd4
    have hs16 : (16 : ℝ) ≤ s := by
      have hcast : ((2 : ℕ) ^ 4 : ℝ) ≤ ((2 : ℕ) ^ d : ℝ) := by exact_mod_cast hnat
      norm_num at hcast
      exact hcast
    have hspos : 0 < s := by linarith
    have hrpos : 0 < s - 1 := by linarith
    -- `(1 + t_d) / 2 ≥ t_d / 2 ≥ (s - 2) / (2 √s)`, and `(s - 2)^3 ≥ 8 s^2` for `s ≥ 16`.
    have hlow : (s - 2) / (2 * Real.sqrt s) ≤ (1 + letterWeight d) / 2 := by
      have hlw : letterWeight d = (s - 2) / Real.sqrt (s - 1) := rfl
      rw [hlw]
      have hsqrt_le : Real.sqrt (s - 1) ≤ Real.sqrt s := Real.sqrt_le_sqrt (by linarith)
      have hsqrt_pos : 0 < Real.sqrt (s - 1) := Real.sqrt_pos.mpr hrpos
      have ht_ge : (s - 2) / Real.sqrt s ≤ (s - 2) / Real.sqrt (s - 1) :=
        div_le_div_of_nonneg_left (by linarith) hsqrt_pos hsqrt_le
      have hdiv2 : (s - 2) / (2 * Real.sqrt s) = ((s - 2) / Real.sqrt s) / 2 := by ring
      rw [hdiv2]
      linarith
    have hcub : 8 * s ^ 2 ≤ (s - 2) ^ 3 := by
      have h1 : 0 ≤ s ^ 2 * (s - 16) := by nlinarith
      nlinarith
    have hpow6 : s ≤ ((s - 2) / (2 * Real.sqrt s)) ^ 6 := by
      rw [div_pow, mul_pow, show (Real.sqrt s) ^ 6 = ((Real.sqrt s) ^ 2) ^ 3 by ring,
        Real.sq_sqrt hspos.le]
      have hden_pos : 0 < (2 : ℝ) ^ 6 * s ^ 3 := by positivity
      rw [le_div_iff₀ hden_pos]
      have hsq : (8 * s ^ 2) ^ 2 ≤ ((s - 2) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcub 2
      linarith
    have hnn_low : 0 ≤ (s - 2) / (2 * Real.sqrt s) :=
      div_nonneg (by linarith) (by positivity)
    exact hpow6.trans (pow_le_pow_left₀ hnn_low hlow 6)

/-- **Universal exact integer-power decay certificate (ALL `d ≥ 2`, purely algebraic)**:
```
  ((1 + t_d) / 2)^242 ≥ 2^(13 * d)    for ALL d ≥ 2.
```
Equivalently, `log₂((1 + t_d) / 2) / d ≥ 13 / 242 > 537 / 10000 = 0.0537` uniformly for all `d ≥ 2`. -/
theorem letterWeight_decay_certificate {d : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) ^ (13 * d) ≤ ((1 + letterWeight d) / 2) ^ 242 ∧
    (13 / 242 : ℝ) ≤ Real.logb 2 ((1 + letterWeight d) / 2) / (d : ℝ) ∧
    (537 / 10000 : ℝ) < Real.logb 2 ((1 + letterWeight d) / 2) / (d : ℝ) := by
  have hgt1 : 1 < letterWeight d := letterWeight_gt_one hd
  have hbase_gt1 : (1 : ℝ) < (1 + letterWeight d) / 2 := by linarith
  have hpow : (2 : ℝ) ^ (13 * d) ≤ ((1 + letterWeight d) / 2) ^ 242 := by
    by_cases hd2 : d = 2
    · subst hd2
      have h2 := decay_base_d2.2
      calc
        (2 : ℝ) ^ (13 * 2) = ((2 : ℝ) ^ 13) ^ 2 := by rw [pow_mul]
        _ ≤ (((1 + letterWeight 2) / 2) ^ 121) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = ((1 + letterWeight 2) / 2) ^ 242 := by rw [← pow_mul]
    · have hd3 : 3 ≤ d := by omega
      have h6 := decay_base_ge3 hd3
      calc
        (2 : ℝ) ^ (13 * d) = ((2 : ℝ) ^ d) ^ 13 := by rw [mul_comm, pow_mul]
        _ ≤ (((1 + letterWeight d) / 2) ^ 6) ^ 13 := pow_le_pow_left₀ (by positivity) h6 13
        _ = ((1 + letterWeight d) / 2) ^ 78 := by rw [← pow_mul]
        _ ≤ ((1 + letterWeight d) / 2) ^ 242 := pow_le_pow_right₀ hbase_gt1.le (by norm_num)
  have hlog : (13 / 242 : ℝ) ≤ Real.logb 2 ((1 + letterWeight d) / 2) / (d : ℝ) := by
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hln : Real.log ((2 : ℝ) ^ (13 * d)) ≤ Real.log (((1 + letterWeight d) / 2) ^ 242) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hln
    have hlogb : Real.logb 2 ((1 + letterWeight d) / 2) =
        Real.log ((1 + letterWeight d) / 2) / Real.log 2 := rfl
    rw [hlogb, div_div, le_div_iff₀ (mul_pos hlog2 hdpos)]
    push_cast at hln
    linarith
  exact ⟨hpow, hlog, lt_of_lt_of_le (by norm_num) hlog⟩

/-- **Seam 66W, Equation `(11)` (Explicit Degree-Times-Block-Width Bound for ALL `d ≥ 2`)**:
for ALL `d ≥ 2`, ALL `m : ℕ`, and ANY nonzero integer-valued letter polynomial `p` whose coupled
nuclear weight satisfies `‖p‖_{t_d} ≤ H` (e.g. from `‖M‖_* ≤ H` via `(10)`):
```
  deg(p) * d ≤ (242 / 13) * log₂(H).
```
-/
theorem degree_times_d_le_log_H {d m : ℕ} (hd : 2 ≤ d) {H : ℝ}
    (p : (Fin m → Bool) → ℝ)
    (hint : ∀ y, ∃ z : ℤ, p y = (z : ℝ))
    (hne : ∃ y, p y ≠ 0)
    (hH : weightedNorm (letterWeight d) p ≤ H) :
    (polyDeg p : ℝ) * (d : ℝ) ≤ (242 / 13 : ℝ) * Real.logb 2 H := by
  have hgt1 : 1 < letterWeight d := letterWeight_gt_one hd
  have hind := degree_induction_weightedNorm m hgt1.le p hint hne
  have hcert := (letterWeight_decay_certificate hd).1
  have hbase_pos : 0 < (1 + letterWeight d) / 2 := by linarith
  have hHpos : 0 < H := lt_of_lt_of_le (pow_pos hbase_pos _) (hind.trans hH)
  have hpow : (2 : ℝ) ^ (13 * (polyDeg p * d)) ≤ H ^ 242 := by
    calc
      (2 : ℝ) ^ (13 * (polyDeg p * d))
          = ((2 : ℝ) ^ (13 * d)) ^ polyDeg p := by rw [← pow_mul]; congr 1; ring
      _ ≤ (((1 + letterWeight d) / 2) ^ 242) ^ polyDeg p :=
            pow_le_pow_left₀ (by positivity) hcert _
      _ = (((1 + letterWeight d) / 2) ^ polyDeg p) ^ 242 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (weightedNorm (letterWeight d) p) ^ 242 :=
            pow_le_pow_left₀ (by positivity) hind 242
      _ ≤ H ^ 242 := pow_le_pow_left₀ (by linarith [pow_pos hbase_pos (polyDeg p)]) hH 242
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hln
  have hlogb : Real.logb 2 H = Real.log H / Real.log 2 := rfl
  rw [hlogb]
  push_cast at hln
  rw [mul_div_assoc', le_div_iff₀ hlog2]
  linarith

end DegreeInduction

/-! ## Section 7 · Physical `AtomCost`, Tag Projection `(12)`, Autocorrelation `(13b)` & Margin `(13a)` -/

section TagRecoveryAndMargin

/-- Explicit physical product-atom cost (Loop 4): `f : (Fin n → Bool) → ℝ` is represented as
a finite linear combination `∑_t c_t ∏_j a_{t,j}(x_j)` of complex unit-modulus physical-bit atoms
with `∑_t ‖c_t‖ ≤ H`. -/
def HasAtomCost {n : ℕ} (f : (Fin n → Bool) → ℝ) (H : ℝ) : Prop :=
  ∃ (N : ℕ) (c : Fin N → ℂ) (a : Fin N → Fin n → Bool → ℂ),
    (∀ t j b, ‖a t j b‖ ≤ 1) ∧
    (∑ t : Fin N, ‖c t‖) ≤ H ∧
    (∀ x : Fin n → Bool, (f x : ℂ) = ∑ t : Fin N, c t * ∏ j : Fin n, a t j (x j))

lemma HasAtomCost.mono {n : ℕ} {f : (Fin n → Bool) → ℝ} {H₁ H₂ : ℝ}
    (hf : HasAtomCost f H₁) (hle : H₁ ≤ H₂) : HasAtomCost f H₂ := by
  rcases hf with ⟨N, c, a, ha, hc, hrepr⟩
  exact ⟨N, c, a, ha, hc.trans hle, hrepr⟩

lemma HasAtomCost.zero {n : ℕ} : HasAtomCost (fun _ : Fin n → Bool => (0 : ℝ)) 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun t => Fin.elim0 t, by simp, fun _ => by simp⟩

lemma HasAtomCost.add {n : ℕ} {f g : (Fin n → Bool) → ℝ} {H₁ H₂ : ℝ}
    (hf : HasAtomCost f H₁) (hg : HasAtomCost g H₂) :
    HasAtomCost (fun x => f x + g x) (H₁ + H₂) := by
  rcases hf with ⟨N₁, c₁, a₁, ha₁, hc₁, hr₁⟩
  rcases hg with ⟨N₂, c₂, a₂, ha₂, hc₂, hr₂⟩
  let c : Fin (N₁ + N₂) → ℂ := Fin.addCases (motive := fun _ => ℂ) c₁ c₂
  let a : Fin (N₁ + N₂) → Fin n → Bool → ℂ :=
    Fin.addCases (motive := fun _ => Fin n → Bool → ℂ) a₁ a₂
  refine ⟨N₁ + N₂, c, a, ?_, ?_, ?_⟩
  · intro t j b
    refine Fin.addCases (motive := fun t => ‖a t j b‖ ≤ 1) (fun i => ?_) (fun i => ?_) t
    · simpa [a] using ha₁ i j b
    · simpa [a] using ha₂ i j b
  · rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin N₁, ‖c (Fin.castAdd N₂ i)‖) = ∑ i : Fin N₁, ‖c₁ i‖ :=
      Finset.sum_congr rfl fun i _ => by simp [c]
    have h2 : (∑ i : Fin N₂, ‖c (Fin.natAdd N₁ i)‖) = ∑ i : Fin N₂, ‖c₂ i‖ :=
      Finset.sum_congr rfl fun i _ => by simp [c]
    rw [h1, h2]
    exact add_le_add hc₁ hc₂
  · intro x
    rw [Complex.ofReal_add, hr₁ x, hr₂ x, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp [c, a]
    · refine Finset.sum_congr rfl fun i _ => by simp [c, a]

lemma HasAtomCost.smul {n : ℕ} {f : (Fin n → Bool) → ℝ} {H : ℝ} (α : ℝ)
    (hf : HasAtomCost f H) : HasAtomCost (fun x => α * f x) (|α| * H) := by
  rcases hf with ⟨N, c, a, ha, hc, hrepr⟩
  refine ⟨N, fun t => (α : ℂ) * c t, a, ha, ?_, ?_⟩
  · simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg α)
  · intro x
    rw [Complex.ofReal_mul, hrepr x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring

lemma HasAtomCost.mul {n : ℕ} {f g : (Fin n → Bool) → ℝ} {H₁ H₂ : ℝ}
    (hH₁ : 0 ≤ H₁)
    (hf : HasAtomCost f H₁) (hg : HasAtomCost g H₂) :
    HasAtomCost (fun x => f x * g x) (H₁ * H₂) := by
  rcases hf with ⟨N₁, c₁, a₁, ha₁, hc₁, hr₁⟩
  rcases hg with ⟨N₂, c₂, a₂, ha₂, hc₂, hr₂⟩
  let e := (finProdFinEquiv : Fin N₁ × Fin N₂ ≃ Fin (N₁ * N₂))
  refine ⟨N₁ * N₂,
    fun t => c₁ (e.symm t).1 * c₂ (e.symm t).2,
    fun t j b => a₁ (e.symm t).1 j b * a₂ (e.symm t).2 j b, ?_, ?_, ?_⟩
  · intro t j b
    rw [norm_mul]
    calc
      ‖a₁ (e.symm t).1 j b‖ * ‖a₂ (e.symm t).2 j b‖ ≤ 1 * 1 :=
        mul_le_mul (ha₁ _ j b) (ha₂ _ j b) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have hsum := Fintype.sum_equiv e
      (fun p : Fin N₁ × Fin N₂ => ‖c₁ p.1 * c₂ p.2‖)
      (fun t : Fin (N₁ * N₂) => ‖c₁ (e.symm t).1 * c₂ (e.symm t).2‖)
      (fun p => by simp)
    rw [← hsum, Fintype.sum_prod_type]
    simp_rw [norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul hc₁ hc₂ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hH₁
  · intro x
    rw [Complex.ofReal_mul, hr₁ x, hr₂ x, Finset.sum_mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ (fun p => ?_)
    simp only [Equiv.symm_apply_apply, Finset.prod_mul_distrib]
    ring

lemma HasAtomCost.xor_shift {n : ℕ} {f : (Fin n → Bool) → ℝ} {H : ℝ}
    (Δ : Fin n → Bool) (hf : HasAtomCost f H) :
    HasAtomCost (fun x => f (fun j => xor (x j) (Δ j))) H := by
  rcases hf with ⟨N, c, a, ha, hc, hrepr⟩
  exact ⟨N, c, fun t j b => a t j (xor b (Δ j)), fun t j b => ha t j _, hc, fun x => hrepr _⟩

lemma HasAtomCost.finset_sum {n : ℕ} {τ : Type*} (s : Finset τ)
    (F : τ → (Fin n → Bool) → ℝ) (B : τ → ℝ)
    (hF : ∀ t ∈ s, HasAtomCost (F t) (B t)) :
    HasAtomCost (fun x => ∑ t ∈ s, F t x) (∑ t ∈ s, B t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasAtomCost.zero
  | @insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun t ht => hF t (Finset.mem_insert_of_mem ht))
    have hadd := HasAtomCost.add h1 h2
    convert hadd using 1
    · ext x; rw [Finset.sum_insert ha]
    · rw [Finset.sum_insert ha]

lemma HasAtomCost.uavg_family {n : ℕ} {τ : Type*} [Fintype τ] [Nonempty τ]
    (F : τ → (Fin n → Bool) → ℝ) (H : ℝ) (hF : ∀ t : τ, HasAtomCost (F t) H) :
    HasAtomCost (fun x => uavg (fun t : τ => F t x)) H := by
  have hcard : (0 : ℝ) < (Fintype.card τ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := HasAtomCost.finset_sum Finset.univ F (fun _ => H) (fun t _ => hF t)
  have hsmul := HasAtomCost.smul ((Fintype.card τ : ℝ)⁻¹) hsum
  have hcost : |(Fintype.card τ : ℝ)⁻¹| * (∑ _t : τ, H) = H := by
    rw [abs_of_pos (inv_pos.mpr hcard), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
  rw [hcost] at hsmul
  convert hsmul using 1
  ext x
  unfold uavg
  rw [div_eq_inv_mul]

lemma HasAtomCost.walsh_char {n : ℕ} (S : Finset (Fin n)) :
    HasAtomCost (fun x : Fin n → Bool => chi S x) 1 := by
  refine ⟨1, fun _ => 1, fun _ j b => if j ∈ S then (signBool b : ℂ) else 1, ?_, ?_, ?_⟩
  · intro _ j b
    dsimp only
    split_ifs
    · cases b <;> simp [signBool]
    · simp
  · simp
  · intro x
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, chi]
    rw [Complex.ofReal_prod, Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext j; simp

/-- Any binary linear equality indicator `[v(x) = c]` (`v_j(x) = parity on mask M_j`) has
`HasAtomCost ≤ 1`, via Walsh expansion `2^{-d} ∑_α (-1)^{α·c} (-1)^{α·v(x)}`. -/
theorem HasAtomCost.linear_eq_indicator {n d : ℕ}
    (M : Fin d → Finset (Fin n)) (c : Vec d) :
    let v : (Fin n → Bool) → Vec d := fun x k =>
      decide (((M k).filter (fun j => x j = true)).card % 2 = 1)
    HasAtomCost (fun x => if v x = c then (1 : ℝ) else 0) 1 := by
  classical
  intro v
  have hchar : ∀ (x : Fin n → Bool) (k : Fin d),
      signBool (v x k) = chi (M k) x := by
    intro x k
    unfold chi
    have hprod : (∏ j ∈ M k, signBool (x j)) = (-1 : ℝ) ^ ((M k).filter (fun j => x j = true)).card := by
      rw [← Finset.prod_filter_mul_prod_filter_not (M k) (fun j => x j = true)]
      have h1 : (∏ j ∈ (M k).filter (fun j => x j = true), signBool (x j)) =
          (-1 : ℝ) ^ ((M k).filter (fun j => x j = true)).card := by
        calc
          _ = ∏ _j ∈ (M k).filter (fun j => x j = true), (-1 : ℝ) :=
                Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2, signBool]
          _ = (-1 : ℝ) ^ ((M k).filter (fun j => x j = true)).card := by simp
      have h2 : (∏ j ∈ (M k).filter (fun j => ¬x j = true), signBool (x j)) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hf : x j = false := by cases h : x j <;> simp_all
        simp [hf, signBool]
      rw [h1, h2, mul_one]
    rw [hprod]
    unfold v signBool
    rcases Nat.mod_two_eq_zero_or_one ((M k).filter (fun j => x j = true)).card with h0 | h1
    · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hev : Even ((M k).filter (fun j => x j = true)).card := Nat.even_iff.mpr h0
      rw [hev.neg_one_pow]
    · simp only [h1, decide_true, ↓reduceIte]
      have hodd : Odd ((M k).filter (fun j => x j = true)).card := Nat.odd_iff.mpr h1
      rw [hodd.neg_one_pow]
  have hf2_eq : ∀ (α : Vec d) (x : Fin n → Bool),
      f2Chi α (v x) = ∏ k ∈ Finset.univ.filter (fun k : Fin d => α k = true), chi (M k) x := by
    intro α x
    unfold f2Chi
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← hchar x k]
    cases α k <;> cases v x k <;> simp [signBool]
  have hind : ∀ x : Fin n → Bool,
      (if v x = c then (1 : ℝ) else 0) =
        uavg (fun α : Vec d => f2Chi α c * f2Chi α (v x)) := by
    intro x
    unfold uavg
    have hmul : ∀ α : Vec d, f2Chi α c * f2Chi α (v x) = f2Chi α (fun k => xor (c k) (v x k)) :=
      fun α => (f2Chi_xor_right α c (v x)).symm
    simp_rw [hmul]
    have hsymm : ∀ α : Vec d, f2Chi α (fun k => xor (c k) (v x k)) =
        f2Chi (fun k => xor (c k) (v x k)) α := by
      intro α; unfold f2Chi
      refine Finset.prod_congr rfl fun k _ => by rw [Bool.and_comm]
    simp_rw [hsymm, sum_f2Chi_right]
    have hcard : (Fintype.card (Vec d) : ℝ) = (2 : ℝ) ^ d := by simp
    rw [hcard]
    have hiff : ((fun k : Fin d => xor (c k) (v x k)) = fun _ => false) ↔ v x = c := by
      constructor
      · intro h; ext k; have hk := congr_fun h k
        cases hc : c k <;> cases hv : v x k <;> simp_all
      · intro h; rw [h]; ext k; simp
    by_cases hvc : v x = c
    · simp [hvc]
    · have hne : (fun k : Fin d => xor (c k) (v x k)) ≠ fun _ => false := fun h => hvc (hiff.mp h)
      simp [hvc, hne]
  have hterm_cost : ∀ α : Vec d, HasAtomCost (fun x => f2Chi α c * f2Chi α (v x)) 1 := by
    intro α
    -- Product of `chi (M k)` is itself a Walsh character `chi S_α`!
    have hprod_chi : ∀ (s : Finset (Fin d)),
        ∃ S : Finset (Fin n), ∀ x : Fin n → Bool,
          (∏ k ∈ s, chi (M k) x) = chi S x := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨∅, fun x => by simp [chi]⟩
      | @insert a s ha ih =>
        obtain ⟨S, hS⟩ := ih
        refine ⟨symmDiff (M a) S, fun x => ?_⟩
        rw [Finset.prod_insert ha, hS x, chi_mul]
    obtain ⟨S, hS⟩ := hprod_chi (Finset.univ.filter (fun k : Fin d => α k = true))
    have heq : (fun x => f2Chi α c * f2Chi α (v x)) = fun x => f2Chi α c * chi S x := by
      ext x; rw [hf2_eq α x, hS x]
    rw [heq]
    have habs : |f2Chi α c| = 1 := by
      have hsq : f2Chi α c ^ 2 = 1 := f2Chi_sq α c
      have h2 : |f2Chi α c| ^ 2 = 1 := by rw [sq_abs, hsq]
      nlinarith [abs_nonneg (f2Chi α c)]
    simpa [habs] using HasAtomCost.smul (f2Chi α c) (HasAtomCost.walsh_char S)
  have havg := HasAtomCost.uavg_family (fun α x => f2Chi α c * f2Chi α (v x)) 1 hterm_cost
  convert havg using 1
  ext x; exact hind x

/-- **Atom cost upper-bounds normalized rectangular nuclear norm (Loop 4)**:
for ANY disjoint split of physical inputs into two pools (`poolL : Fin n → Bool`), ANY left/right
preimage selections `φL : ι → (Fin n → Bool)`, `φR : κ → (Fin n → Bool)`, and ANY real function
`f` with `HasAtomCost f H`, the normalized rectangle matrix has spectral nuclear norm at most `H`! -/
theorem HasAtomCost.nuclearNorm_rect_le {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (poolL : Fin n → Bool) (φL : ι → Fin n → Bool) (φR : κ → Fin n → Bool)
    {f : (Fin n → Bool) → ℝ} {H : ℝ} (hf : HasAtomCost f H) :
    let combine : ι → κ → Fin n → Bool := fun i j k => if poolL k then φL i k else φR j k
    let M : Matrix ι κ ℝ := Matrix.of fun i j =>
      (1 / Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) * f (combine i j)
    nuclearNorm M ≤ H := by
  intro combine M
  rcases hf with ⟨N, c, a, ha, hc, hrepr⟩
  have hscale_pos : 0 < Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos))
  -- Split each atom `c_t ∏_k a_{t,k}(combine i j k)` into left-pool and right-pool complex factors.
  let αL : Fin N → ι → ℂ := fun t i =>
    (if ‖c t‖ = 0 then 0 else c t / (‖c t‖ : ℂ)) *
      ∏ k ∈ Finset.univ.filter (fun k : Fin n => poolL k = true), a t k (φL i k)
  let βR : Fin N → κ → ℂ := fun t j =>
    ∏ k ∈ Finset.univ.filter (fun k : Fin n => poolL k = false), a t k (φR j k)
  have hMdecomp : M =
      ∑ t : Fin N, (‖c t‖ / Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) •
        Matrix.of (fun i j => (αL t i * βR t j).re) := by
    ext i j
    simp only [M, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hre : f (combine i j) = ((f (combine i j) : ℂ)).re := rfl
    rw [hre, hrepr (combine i j), Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hprod_split :
        (∏ k : Fin n, a t k (combine i j k)) =
          (∏ k ∈ Finset.univ.filter (fun k : Fin n => poolL k = true), a t k (φL i k)) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin n => poolL k = false), a t k (φR j k)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n => poolL k = true)]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        simp [combine, (Finset.mem_filter.mp hk).2]
      · have hfilt : Finset.univ.filter (fun k : Fin n => ¬poolL k = true) =
            Finset.univ.filter (fun k : Fin n => poolL k = false) := by ext k; simp
        rw [hfilt]
        refine Finset.prod_congr rfl fun k hk => ?_
        simp [combine, (Finset.mem_filter.mp hk).2]
    by_cases hct : ‖c t‖ = 0
    · have hc0 : c t = 0 := norm_eq_zero.mp hct
      simp [hc0, αL]
    · have hctC : (‖c t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hct
      have hmulC : c t * (∏ k : Fin n, a t k (combine i j k)) =
          ((‖c t‖ : ℂ) * (αL t i * βR t j)) := by
        rw [hprod_split]
        simp only [αL, βR, hct, ↓reduceIte]
        field_simp
      rw [hmulC, Complex.re_ofReal_mul]
      ring
  rw [hMdecomp]
  calc
    nuclearNorm (∑ t : Fin N, (‖c t‖ / Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) •
        Matrix.of (fun i j => (αL t i * βR t j).re))
        ≤ ∑ t : Fin N, nuclearNorm ((‖c t‖ / Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) •
            Matrix.of (fun i j => (αL t i * βR t j).re)) := nuclearNorm_sum_le _ _
    _ ≤ ∑ t : Fin N, ‖c t‖ := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [nuclearNorm_smul, abs_of_nonneg (div_nonneg (norm_nonneg _) hscale_pos.le)]
          have hα : ∀ i : ι, ‖αL t i‖ ≤ 1 := by
            intro i
            simp only [αL, norm_mul, norm_prod]
            have h1 : ‖if ‖c t‖ = 0 then (0 : ℂ) else c t / (‖c t‖ : ℂ)‖ ≤ 1 := by
              split_ifs with h0
              · simp
              · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
                  div_self h0]
            have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin n => poolL k = true), ‖a t k (φL i k)‖) ≤ 1 :=
              Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => ha t k _)
            calc
              _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have hβ : ∀ j : κ, ‖βR t j‖ ≤ 1 := by
            intro j
            simp only [βR, norm_prod]
            exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => ha t k _)
          have hre_le := nuclearNorm_complex_rankOne_re_le (αL t) (βR t) hα hβ
          calc
            (‖c t‖ / Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) *
                nuclearNorm (Matrix.of fun i j => (αL t i * βR t j).re)
                ≤ (‖c t‖ / Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) *
                    Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) :=
                  mul_le_mul_of_nonneg_left hre_le (div_nonneg (norm_nonneg _) hscale_pos.le)
            _ = ‖c t‖ := div_mul_cancel₀ _ hscale_pos.ne'
    _ ≤ H := hc

/-! ### Coupled-letter tag projection, `(12)` translation recovery, and `(13b)` autocorrelation -/

/-- Bitwise XOR on `Fin m → Bool`. -/
def xorBits {m : ℕ} (a ω : Fin m → Bool) : Fin m → Bool := fun i => xor (a i) (ω i)

/-- Single-bit mask `e_i : Fin m → Bool`. -/
def singleBit {m : ℕ} (i : Fin m) : Fin m → Bool := fun j => decide (j = i)

/-- Block-`i` XOR translation `Δ_{i, c}` on right feature vectors `v : Fin m → Vec d`. -/
def blockShift {d m : ℕ} (v : Fin m → Vec d) (i : Fin m) (c : Vec d) : Fin m → Vec d :=
  fun j => if j = i then (fun k => xor (v i k) (c k)) else v j

/-- Coupled tagged letter `Y_i = (-1)^{U_{z,i}(u) · v_i} * sign(a_i) * sign(b_i)`. -/
def letterY {d m : ℕ} {Z : Type*} (U : Z → (Fin m → Vec d) → (Fin m → Vec d))
    (u : Fin m → Vec d) (z : Z) (a : Fin m → Bool) (v : Fin m → Vec d) (b : Fin m → Bool)
    (i : Fin m) : ℝ :=
  f2Chi (U z u i) (v i) * signBool (a i) * signBool (b i)

/-- Coupled letter monomial `Y_S = ∏_{i ∈ S} Y_i`. -/
def letterYS {d m : ℕ} {Z : Type*} (U : Z → (Fin m → Vec d) → (Fin m → Vec d))
    (u : Fin m → Vec d) (z : Z) (a : Fin m → Bool) (v : Fin m → Vec d) (b : Fin m → Bool)
    (S : Finset (Fin m)) : ℝ :=
  ∏ i ∈ S, letterY U u z a v b i

/-- Letter polynomial score `p(Y) = ∑_S p_S Y_S`. -/
def letterPoly {d m : ℕ} {Z : Type*} (p : Finset (Fin m) → ℝ)
    (U : Z → (Fin m → Vec d) → (Fin m → Vec d))
    (u : Fin m → Vec d) (z : Z) (a : Fin m → Bool) (v : Fin m → Vec d) (b : Fin m → Bool) : ℝ :=
  ∑ S : Finset (Fin m), p S * letterYS U u z a v b S

lemma signBool_xor (x y : Bool) : signBool (xor x y) = signBool x * signBool y := by
  cases x <;> cases y <;> norm_num [signBool]

lemma letterYS_tag_shift {d m : ℕ} {Z : Type*}
    (U : Z → (Fin m → Vec d) → (Fin m → Vec d))
    (u : Fin m → Vec d) (z : Z) (a ω : Fin m → Bool) (v : Fin m → Vec d) (b : Fin m → Bool)
    (S : Finset (Fin m)) :
    letterYS U u z (xorBits a ω) v b S = chi S ω * letterYS U u z a v b S := by
  unfold letterYS chi letterY xorBits
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [signBool_xor]; ring

/-- **Loop 5 Tag Projection Identity**: averaging tag translations `T_ω p` against `χ_S(ω)`
isolates the exact monomial `p_S Y_S`. -/
theorem tag_projection_identity {d m : ℕ} {Z : Type*}
    (p : Finset (Fin m) → ℝ) (U : Z → (Fin m → Vec d) → (Fin m → Vec d))
    (u : Fin m → Vec d) (z : Z) (a : Fin m → Bool) (v : Fin m → Vec d) (b : Fin m → Bool)
    (S : Finset (Fin m)) :
    uavg (fun ω : Fin m → Bool => chi S ω * letterPoly p U u z (xorBits a ω) v b) =
      p S * letterYS U u z a v b S := by
  have hexp : ∀ ω : Fin m → Bool,
      chi S ω * letterPoly p U u z (xorBits a ω) v b =
        ∑ T : Finset (Fin m), (p T * letterYS U u z a v b T) * (chi S ω * chi T ω) := by
    intro ω
    unfold letterPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [letterYS_tag_shift]; ring
  simp_rw [hexp, uavg_sum, uavg_smul, walsh_orthogonality]
  simp

/-- **Seam 66W, Equation `(12)`**: for ANY `S` containing `i`, translating `v_i` by `c` cancels
all other letters and all tags, leaving `Y_S(x) * Y_S(x ⊕ Δ_{i, c}) = (-1)^{U_{z,i}(u) · c}`. -/
theorem eq12_translation_identity {d m : ℕ} {Z : Type*}
    (U : Z → (Fin m → Vec d) → (Fin m → Vec d))
    (u : Fin m → Vec d) (z : Z) (a : Fin m → Bool) (v : Fin m → Vec d) (b : Fin m → Bool)
    {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S) (c : Vec d) :
    letterYS U u z a v b S * letterYS U u z a (blockShift v i c) b S =
      f2Chi (U z u i) c := by
  unfold letterYS
  rw [← Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single i]
  · unfold letterY blockShift
    simp only [↓reduceIte, f2Chi_xor_right]
    have hf1 : f2Chi (U z u i) (v i) * f2Chi (U z u i) (v i) = 1 := f2Chi_mul_self _ _
    have ha1 : signBool (a i) * signBool (a i) = 1 := signBool_mul_self _
    have hb1 : signBool (b i) * signBool (b i) = 1 := signBool_mul_self _
    calc
      f2Chi (U z u i) (v i) * signBool (a i) * signBool (b i) *
          (f2Chi (U z u i) (v i) * f2Chi (U z u i) c * signBool (a i) * signBool (b i))
          = (f2Chi (U z u i) (v i) * f2Chi (U z u i) (v i)) *
            (signBool (a i) * signBool (a i)) *
            (signBool (b i) * signBool (b i)) * f2Chi (U z u i) c := by ring
      _ = f2Chi (U z u i) c := by rw [hf1, ha1, hb1]; ring
  · intro j _ hne
    unfold letterY blockShift
    simp only [hne, ↓reduceIte]
    have hf1 : f2Chi (U z u j) (v j) * f2Chi (U z u j) (v j) = 1 := f2Chi_mul_self _ _
    have ha1 : signBool (a j) * signBool (a j) = 1 := signBool_mul_self _
    have hb1 : signBool (b j) * signBool (b j) = 1 := signBool_mul_self _
    calc
      f2Chi (U z u j) (v j) * signBool (a j) * signBool (b j) *
          (f2Chi (U z u j) (v j) * signBool (a j) * signBool (b j))
          = (f2Chi (U z u j) (v j) * f2Chi (U z u j) (v j)) *
            (signBool (a j) * signBool (a j)) *
            (signBool (b j) * signBool (b j)) := by ring
      _ = 1 := by rw [hf1, ha1, hb1]; ring
  · intro h; exact absurd hi h

/-- **Single-letter exact reconstruction from `(12)`**: summing `[v_i = c] * Y_S(x) Y_S(x ⊕ Δ_{i, c})`
over all `c ∈ 𝔽₂^d` and restoring the tags recovers `Y_i(x)` identically. -/
theorem eq12_single_letter_recovery {d m : ℕ} {Z : Type*}
    (U : Z → (Fin m → Vec d) → (Fin m → Vec d))
    (u : Fin m → Vec d) (z : Z) (a : Fin m → Bool) (v : Fin m → Vec d) (b : Fin m → Bool)
    {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S) :
    letterY U u z a v b i =
      signBool (a i) * signBool (b i) *
        ∑ c : Vec d, (if v i = c then (1 : ℝ) else 0) *
          (letterYS U u z a v b S * letterYS U u z a (blockShift v i c) b S) := by
  simp_rw [eq12_translation_identity U u z a v b hi]
  rw [Finset.sum_eq_single (v i)]
  · simp [letterY]; ring
  · intro c _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ (v i)) h

/-- Single-tag antisymmetrizer `g_i = (p - T_{e_i} p) / 2` (Loop 5, `(13b)`). -/
def tagAntisym {d m : ℕ} {Z : Type*} (p : Finset (Fin m) → ℝ)
    (U : Z → (Fin m → Vec d) → (Fin m → Vec d)) (i : Fin m)
    (u : Fin m → Vec d) (z : Z) (a : Fin m → Bool) (v : Fin m → Vec d) (b : Fin m → Bool) : ℝ :=
  (letterPoly p U u z a v b - letterPoly p U u z (xorBits a (singleBit i)) v b) / 2

/-- Coordinate spectral energy `E_i = ∑_{S ∋ i} p_S²`. -/
def coordEnergy {m : ℕ} (p : Finset (Fin m) → ℝ) (i : Fin m) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => i ∈ S), p S ^ 2

lemma tagAntisym_eq_sum {d m : ℕ} {Z : Type*} (p : Finset (Fin m) → ℝ)
    (U : Z → (Fin m → Vec d) → (Fin m → Vec d)) (i : Fin m)
    (u : Fin m → Vec d) (z : Z) (a : Fin m → Bool) (v : Fin m → Vec d) (b : Fin m → Bool) :
    tagAntisym p U i u z a v b =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => i ∈ S), p S * letterYS U u z a v b S := by
  unfold tagAntisym letterPoly
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [letterYS_tag_shift]
  have hchi : chi S (singleBit i) = if i ∈ S then -1 else 1 := by
    unfold chi singleBit
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      rw [Finset.prod_eq_single i]
      · simp [signBool]
      · intro j _ hne; simp [hne, signBool]
      · intro h; exact absurd hi h
    · simp only [hi, ↓reduceIte]
      refine Finset.prod_eq_one fun j hj => ?_
      have hne : j ≠ i := fun heq => hi (heq ▸ hj)
      simp [hne, signBool]
  rw [hchi]
  split_ifs <;> ring

/-- **Seam 66W, Equation `(13b)` (Real-Weight Tag Autocorrelation Identity)**:
for ANY real score `p` (no integrality assumption!), averaging `(T_ω g_i)(x) * (T_ω g_i)(x ⊕ Δ_{i, c})`
over uniform tag displacements `ω` yields `E_i * (-1)^{U_{z,i}(u) · c}` identically! -/
theorem eq13b_tag_autocorrelation {d m : ℕ} {Z : Type*}
    (p : Finset (Fin m) → ℝ) (U : Z → (Fin m → Vec d) → (Fin m → Vec d)) (i : Fin m)
    (u : Fin m → Vec d) (z : Z) (a : Fin m → Bool) (v : Fin m → Vec d) (b : Fin m → Bool)
    (c : Vec d) :
    uavg (fun ω : Fin m → Bool =>
      tagAntisym p U i u z (xorBits a ω) v b *
      tagAntisym p U i u z (xorBits a ω) (blockShift v i c) b) =
        coordEnergy p i * f2Chi (U z u i) c := by
  let active := Finset.univ.filter (fun S : Finset (Fin m) => i ∈ S)
  have hexp : ∀ ω : Fin m → Bool,
      tagAntisym p U i u z (xorBits a ω) v b *
      tagAntisym p U i u z (xorBits a ω) (blockShift v i c) b =
        ∑ S ∈ active, ∑ T ∈ active,
          (p S * p T * (letterYS U u z a v b S * letterYS U u z a (blockShift v i c) b T)) *
          (chi S ω * chi T ω) := by
    intro ω
    rw [tagAntisym_eq_sum, tagAntisym_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    rw [letterYS_tag_shift, letterYS_tag_shift]
    ring
  simp_rw [hexp]
  rw [uavg_finset_sum]
  have hinner : ∀ S ∈ active,
      uavg (fun ω : Fin m → Bool => ∑ T ∈ active,
        (p S * p T * (letterYS U u z a v b S * letterYS U u z a (blockShift v i c) b T)) *
        (chi S ω * chi T ω)) =
      p S ^ 2 * f2Chi (U z u i) c := by
    intro S hS
    rw [uavg_finset_sum]
    have hterm : ∀ T ∈ active,
        uavg (fun ω : Fin m → Bool =>
          (p S * p T * (letterYS U u z a v b S * letterYS U u z a (blockShift v i c) b T)) *
          (chi S ω * chi T ω)) =
        if S = T then p S ^ 2 * f2Chi (U z u i) c else 0 := by
      intro T _
      rw [uavg_smul, walsh_orthogonality]
      by_cases hST : S = T
      · subst hST
        simp only [↓reduceIte, mul_one]
        have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
        rw [eq12_translation_identity U u z a v b hiS c]
        ring
      · simp [hST]
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single S]
    · simp
    · intro T _ hne; simp [hne.symm]
    · intro h; exact absurd hS h
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  rfl

/-- **Physical `AtomCost` consequences of `(12)` and `(13b)`**:
assuming physical realizations of tag shifts `δ_ω` and right-block shifts `Δ_c`, if the physical
score has `HasAtomCost physScore H` (`0 ≤ H`), then:
1. By `(12)`, if `i ∈ S` and `p S ≠ 0`: `physY_i` has `HasAtomCost ≤ 2^d * (H / |p S|)²`;
2. By `(13b)`, if `0 < coordEnergy p i`: `physY_i` has `HasAtomCost ≤ 2^d * (H² / coordEnergy p i)`. -/
theorem eq12_and_eq13b_atomCost {n d m : ℕ} {Z : Type*}
    (p : Finset (Fin m) → ℝ) (U : Z → (Fin m → Vec d) → (Fin m → Vec d))
    (uOf : (Fin n → Bool) → Fin m → Vec d) (zOf : (Fin n → Bool) → Z)
    (aOf : (Fin n → Bool) → Fin m → Bool) (vOf : (Fin n → Bool) → Fin m → Vec d)
    (bOf : (Fin n → Bool) → Fin m → Bool)
    (tagLift : (Fin m → Bool) → Fin n → Bool)
    (hTagLift : ∀ ω x,
      uOf (fun j => xor (x j) (tagLift ω j)) = uOf x ∧
      zOf (fun j => xor (x j) (tagLift ω j)) = zOf x ∧
      aOf (fun j => xor (x j) (tagLift ω j)) = xorBits (aOf x) ω ∧
      vOf (fun j => xor (x j) (tagLift ω j)) = vOf x ∧
      bOf (fun j => xor (x j) (tagLift ω j)) = bOf x)
    (i : Fin m)
    (vLift : Vec d → Fin n → Bool)
    (hVLift : ∀ c x,
      uOf (fun j => xor (x j) (vLift c j)) = uOf x ∧
      zOf (fun j => xor (x j) (vLift c j)) = zOf x ∧
      aOf (fun j => xor (x j) (vLift c j)) = aOf x ∧
      vOf (fun j => xor (x j) (vLift c j)) = blockShift (vOf x) i c ∧
      bOf (fun j => xor (x j) (vLift c j)) = bOf x)
    (hEqCost : ∀ c : Vec d, HasAtomCost (fun x => if vOf x i = c then (1 : ℝ) else 0) 1)
    (hTagCost : HasAtomCost (fun x => signBool (aOf x i) * signBool (bOf x i)) 1)
    {H : ℝ} (hH : 0 ≤ H)
    (hScore : HasAtomCost (fun x => letterPoly p U (uOf x) (zOf x) (aOf x) (vOf x) (bOf x)) H) :
    (∀ S : Finset (Fin m), i ∈ S → p S ≠ 0 →
      HasAtomCost (fun x => letterY U (uOf x) (zOf x) (aOf x) (vOf x) (bOf x) i)
        ((2 : ℝ) ^ d * (H / |p S|) ^ 2)) ∧
    (0 < coordEnergy p i →
      HasAtomCost (fun x => letterY U (uOf x) (zOf x) (aOf x) (vOf x) (bOf x) i)
        ((2 : ℝ) ^ d * (H ^ 2 / coordEnergy p i))) := by
  -- Helper: from cost `C ≥ 0` on every `(-1)^{U_{z,i}(u)·c}`, reconstruct `Y_i` at cost `2^d * C`.
  have hbuild : ∀ {C : ℝ}, 0 ≤ C →
      (∀ c : Vec d, HasAtomCost (fun x => f2Chi (U (zOf x) (uOf x) i) c) C) →
      HasAtomCost (fun x => letterY U (uOf x) (zOf x) (aOf x) (vOf x) (bOf x) i)
        ((2 : ℝ) ^ d * C) := by
    intro C hC hphase
    have hsum : HasAtomCost
        (fun x => ∑ c : Vec d, (if vOf x i = c then (1 : ℝ) else 0) * f2Chi (U (zOf x) (uOf x) i) c)
        ((2 : ℝ) ^ d * C) := by
      have h1 := HasAtomCost.finset_sum Finset.univ
        (fun c x => (if vOf x i = c then (1 : ℝ) else 0) * f2Chi (U (zOf x) (uOf x) i) c)
        (fun _ => 1 * C)
        (fun c _ => HasAtomCost.mul zero_le_one (hEqCost c) (hphase c))
      have hcard : (∑ _c : Vec d, (1 : ℝ) * C) = (2 : ℝ) ^ d * C := by simp
      rwa [hcard] at h1
    have hmul := HasAtomCost.mul zero_le_one hTagCost hsum
    rw [one_mul] at hmul
    convert hmul using 1
    ext x
    rw [Finset.sum_eq_single (vOf x i)]
    · simp [letterY]; ring
    · intro c _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨fun S hiS hpS => ?_, fun hEi => ?_⟩
  · -- Case 1: Equation `(12)` via tag projection onto `p_S Y_S`.
    have hproj_cost :
        HasAtomCost (fun x => p S * letterYS U (uOf x) (zOf x) (aOf x) (vOf x) (bOf x) S) H := by
      have hfam : ∀ ω : Fin m → Bool,
          HasAtomCost (fun x => chi S ω *
            letterPoly p U (uOf x) (zOf x) (xorBits (aOf x) ω) (vOf x) (bOf x)) H := by
        intro ω
        have hsh := HasAtomCost.xor_shift (tagLift ω) hScore
        have hsh' : HasAtomCost
            (fun x => letterPoly p U (uOf x) (zOf x) (xorBits (aOf x) ω) (vOf x) (bOf x)) H := by
          convert hsh using 1
          ext x
          obtain ⟨hu, hz, ha, hv, hb⟩ := hTagLift ω x
          rw [hu, hz, ha, hv, hb]
        have hsm := HasAtomCost.smul (chi S ω) hsh'
        have habs : |chi S ω| = 1 := by
          have hsq : |chi S ω| ^ 2 = 1 := by rw [sq_abs, chi_sq]
          nlinarith [abs_nonneg (chi S ω)]
        rwa [habs, one_mul] at hsm
      have havg := HasAtomCost.uavg_family _ H hfam
      convert havg using 1
      ext x
      exact (tag_projection_identity p U (uOf x) (zOf x) (aOf x) (vOf x) (bOf x) S).symm
    have hYS_cost :
        HasAtomCost (fun x => letterYS U (uOf x) (zOf x) (aOf x) (vOf x) (bOf x) S) (H / |p S|) := by
      have hsm := HasAtomCost.smul (p S)⁻¹ hproj_cost
      have hcost : |(p S)⁻¹| * H = H / |p S| := by rw [abs_inv, div_eq_inv_mul]
      rw [hcost] at hsm
      convert hsm using 1
      ext x; field_simp
    apply hbuild (sq_nonneg _)
    intro c
    have hYS_shift :
        HasAtomCost (fun x => letterYS U (uOf x) (zOf x) (aOf x) (blockShift (vOf x) i c) (bOf x) S)
          (H / |p S|) := by
      have hsh := HasAtomCost.xor_shift (vLift c) hYS_cost
      convert hsh using 1
      ext x
      obtain ⟨hu, hz, ha, hv, hb⟩ := hVLift c x
      rw [hu, hz, ha, hv, hb]
    have hnn : 0 ≤ H / |p S| := div_nonneg hH (abs_nonneg _)
    have hmul := HasAtomCost.mul hnn hYS_cost hYS_shift
    rw [← sq] at hmul
    convert hmul using 1
    ext x
    exact (eq12_translation_identity U (uOf x) (zOf x) (aOf x) (vOf x) (bOf x) hiS c).symm
  · -- Case 2: Equation `(13b)` via tag autocorrelation of `g_i`.
    have hg_cost : HasAtomCost
        (fun x => tagAntisym p U i (uOf x) (zOf x) (aOf x) (vOf x) (bOf x)) H := by
      have hsh := HasAtomCost.xor_shift (tagLift (singleBit i)) hScore
      have hsh' : HasAtomCost
          (fun x => letterPoly p U (uOf x) (zOf x) (xorBits (aOf x) (singleBit i)) (vOf x) (bOf x)) H := by
        convert hsh using 1
        ext x
        obtain ⟨hu, hz, ha, hv, hb⟩ := hTagLift (singleBit i) x
        rw [hu, hz, ha, hv, hb]
      have hneg := HasAtomCost.smul (-1 : ℝ) hsh'
      rw [abs_neg, abs_one, one_mul] at hneg
      have hadd := HasAtomCost.add hScore hneg
      have hhalf := HasAtomCost.smul (1 / 2 : ℝ) hadd
      have hcost : |(1 / 2 : ℝ)| * (H + H) = H := by norm_num; ring
      rw [hcost] at hhalf
      convert hhalf using 1
      ext x; unfold tagAntisym; ring
    apply hbuild (div_nonneg (sq_nonneg H) hEi.le)
    intro c
    have hfam : ∀ ω : Fin m → Bool,
        HasAtomCost (fun x =>
          tagAntisym p U i (uOf x) (zOf x) (xorBits (aOf x) ω) (vOf x) (bOf x) *
          tagAntisym p U i (uOf x) (zOf x) (xorBits (aOf x) ω) (blockShift (vOf x) i c) (bOf x))
          (H ^ 2) := by
      intro ω
      have hg1 : HasAtomCost
          (fun x => tagAntisym p U i (uOf x) (zOf x) (xorBits (aOf x) ω) (vOf x) (bOf x)) H := by
        have hsh := HasAtomCost.xor_shift (tagLift ω) hg_cost
        convert hsh using 1
        ext x
        obtain ⟨hu, hz, ha, hv, hb⟩ := hTagLift ω x
        rw [hu, hz, ha, hv, hb]
      have hg2 : HasAtomCost
          (fun x => tagAntisym p U i (uOf x) (zOf x) (xorBits (aOf x) ω) (blockShift (vOf x) i c) (bOf x)) H := by
        have hsh := HasAtomCost.xor_shift (vLift c) hg1
        convert hsh using 1
        ext x
        obtain ⟨hu, hz, ha, hv, hb⟩ := hVLift c x
        rw [hu, hz, ha, hv, hb]
      simpa [sq] using HasAtomCost.mul hH hg1 hg2
    have havg := HasAtomCost.uavg_family _ (H ^ 2) hfam
    have hsm := HasAtomCost.smul (coordEnergy p i)⁻¹ havg
    have hcost : |(coordEnergy p i)⁻¹| * H ^ 2 = H ^ 2 / coordEnergy p i := by
      rw [abs_inv, abs_of_pos hEi, div_eq_inv_mul]
    rw [hcost] at hsm
    convert hsm using 1
    ext x
    rw [eq13b_tag_autocorrelation p U i (uOf x) (zOf x) (aOf x) (vOf x) (bOf x) c]
    field_simp

/-! ### One-sided margin truncation and low-energy pruning `(13a)` -/

/-- Weak sign function: `+1` at ties (`x ≥ 0`), `-1` for `x < 0`. -/
def weakSgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- Parseval identity on `(Fin m → Bool)`: `𝔼_y[(∑_S c_S χ_S(y))²] = ∑_S c_S²`. -/
lemma walsh_parseval {m : ℕ} (c : Finset (Fin m) → ℝ) :
    uavg (fun y : Fin m → Bool => (∑ S : Finset (Fin m), c S * chi S y) ^ 2) =
      ∑ S : Finset (Fin m), c S ^ 2 := by
  have hexp : ∀ y : Fin m → Bool,
      (∑ S : Finset (Fin m), c S * chi S y) ^ 2 =
        ∑ S : Finset (Fin m), ∑ T : Finset (Fin m), (c S * c T) * (chi S y * chi T y) := by
    intro y
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hexp, uavg_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp_rw [uavg_smul, walsh_orthogonality]
  rw [Finset.sum_eq_single S]
  · simp [sq]
  · intro T _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ S) h

/-- **Seam 66W, Equation `(13a)` (One-Sided Margin Degree Truncation & Low-Energy Pruning)**:
under real weights with `‖p‖_t ≤ H` (`1 < t`), margin `Δ > 0`, cutoff `k'` with
`8 * H / Δ ≤ t^(k'+1)`, `m ≥ 1`, `ζ > 0`, and one-sided gap `Pr[-Δ < p(y) < 0] ≤ ζ / 128`:
pruning all degrees `> k'` and all monomials meeting a low-energy index `E_i < Δ² ζ / (8192 m)`
and adding `+Δ / 2` preserves all exact ties and gives:
1. High-degree tail `|p_{> k'}(y)| ≤ Δ / 8` everywhere;
2. Low-energy deleted `L²` mass `≤ Δ² ζ / 8192`, hence Chebyshev exceedance `≤ ζ / 512`;
3. Weak-sign disagreement `≤ 5 ζ / 512` and squared `L²` error `≤ 20 ζ / 512 < ζ / 16`. -/
theorem eq13a_margin_truncation_pruning {m k' : ℕ} (hm : 0 < m) {t H Δ ζ : ℝ}
    (ht : 1 < t) (hΔ : 0 < Δ) (hζ : 0 < ζ)
    (p : (Fin m → Bool) → ℝ)
    (hH : weightedNorm t p ≤ H)
    (hk' : 8 * H / Δ ≤ t ^ (k' + 1))
    (hgap : uavg (fun y : Fin m → Bool => if -Δ < p y ∧ p y < 0 then (1 : ℝ) else 0) ≤ ζ / 128) :
    let coeff : Finset (Fin m) → ℝ := walshCoeff p
    let η : ℝ := Δ ^ 2 * ζ / (8192 * (m : ℝ))
    let keep (S : Finset (Fin m)) : Prop := S.card ≤ k' ∧ ∀ i ∈ S, η ≤ coordEnergy coeff i
    let pHigh : (Fin m → Bool) → ℝ := fun y =>
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => k' < S.card), coeff S * chi S y
    let qDel : (Fin m → Bool) → ℝ := fun y =>
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ k' ∧ ∃ i ∈ S, coordEnergy coeff i < η),
        coeff S * chi S y
    let pTilde : (Fin m → Bool) → ℝ := fun y =>
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => keep S), coeff S * chi S y) + Δ / 2
    (∀ y, |pHigh y| ≤ Δ / 8) ∧
    uavg (fun y => qDel y ^ 2) ≤ Δ ^ 2 * ζ / 8192 ∧
    uavg (fun y => if Δ / 4 < |qDel y| then (1 : ℝ) else 0) ≤ ζ / 512 ∧
    uavg (fun y => if weakSgn (pTilde y) ≠ weakSgn (p y) then (1 : ℝ) else 0) ≤ 5 * ζ / 512 ∧
    uavg (fun y => (weakSgn (pTilde y) - weakSgn (p y)) ^ 2) ≤ 20 * ζ / 512 := by
  classical
  intro coeff η keep pHigh qDel pTilde
  have htpos : 0 < t := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  -- 1. Uniform high-degree tail `|pHigh y| ≤ Δ / 8`.
  have hHigh : ∀ y : Fin m → Bool, |pHigh y| ≤ Δ / 8 := by
    intro y
    have hpow_pos : 0 < t ^ (k' + 1) := pow_pos htpos _
    have hstep : |pHigh y| * t ^ (k' + 1) ≤ H := by
      calc
        |pHigh y| * t ^ (k' + 1)
            ≤ (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => k' < S.card),
                |coeff S * chi S y|) * t ^ (k' + 1) :=
              mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hpow_pos.le
        _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => k' < S.card),
              |coeff S| * t ^ (k' + 1) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun S _ => ?_
              have hchi1 : |chi S y| = 1 := by
                have : |chi S y| ^ 2 = 1 := by rw [sq_abs, chi_sq]
                nlinarith [abs_nonneg (chi S y)]
              rw [abs_mul, hchi1, mul_one]
        _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => k' < S.card),
              |coeff S| * t ^ S.card := by
              refine Finset.sum_le_sum fun S hS => ?_
              have hlt : k' + 1 ≤ S.card := (Finset.mem_filter.mp hS).2
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht.le hlt) (abs_nonneg _)
        _ ≤ weightedNorm t p :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ ≤ H := hH
    have hHnn : 0 ≤ H := (Finset.sum_nonneg fun _ _ => by positivity : 0 ≤ weightedNorm t p).trans hH
    have hmul : 8 * H ≤ Δ * t ^ (k' + 1) := by
      have := (div_le_iff₀ hΔ).mp hk'
      linarith
    have h1 : |pHigh y| * (8 * H) ≤ |pHigh y| * (Δ * t ^ (k' + 1)) :=
      mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
    nlinarith [abs_nonneg (pHigh y)]
  -- 2. Deleted low-energy `L²` norm `≤ Δ² ζ / 8192`.
  have hDelL2 : uavg (fun y => qDel y ^ 2) ≤ Δ ^ 2 * ζ / 8192 := by
    let delSet := Finset.univ.filter (fun S : Finset (Fin m) =>
      S.card ≤ k' ∧ ∃ i ∈ S, coordEnergy coeff i < η)
    let cDel : Finset (Fin m) → ℝ := fun S => if S ∈ delSet then coeff S else 0
    have hqeq : ∀ y : Fin m → Bool, qDel y = ∑ S : Finset (Fin m), cDel S * chi S y := by
      intro y
      simp only [qDel, cDel, ite_mul, zero_mul, ← Finset.sum_filter]
      congr 1; ext S; simp [delSet]
    simp_rw [hqeq, walsh_parseval]
    have hsum_del : (∑ S : Finset (Fin m), cDel S ^ 2) = ∑ S ∈ delSet, coeff S ^ 2 := by
      simp only [cDel, ite_pow, zero_pow (by norm_num : 2 ≠ 0), ← Finset.sum_filter]
      congr 1; ext S; simp
    rw [hsum_del]
    let badIdx := Finset.univ.filter (fun i : Fin m => coordEnergy coeff i < η)
    calc
      ∑ S ∈ delSet, coeff S ^ 2
          ≤ ∑ S ∈ delSet, ∑ i ∈ badIdx, if i ∈ S then coeff S ^ 2 else 0 := by
            refine Finset.sum_le_sum fun S hS => ?_
            obtain ⟨_, i₀, hi₀S, hi₀bad⟩ := (Finset.mem_filter.mp hS).2
            have hi₀mem : i₀ ∈ badIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀bad⟩
            calc
              coeff S ^ 2 = (if i₀ ∈ S then coeff S ^ 2 else 0) := by simp [hi₀S]
              _ ≤ ∑ i ∈ badIdx, if i ∈ S then coeff S ^ 2 else 0 :=
                    Finset.single_le_sum (f := fun i => if i ∈ S then coeff S ^ 2 else 0)
                      (fun _ _ => by split_ifs <;> positivity) hi₀mem
      _ = ∑ i ∈ badIdx, ∑ S ∈ delSet, if i ∈ S then coeff S ^ 2 else 0 := Finset.sum_comm
      _ ≤ ∑ i ∈ badIdx, coordEnergy coeff i := by
            refine Finset.sum_le_sum fun i _ => ?_
            unfold coordEnergy
            calc
              ∑ S ∈ delSet, (if i ∈ S then coeff S ^ 2 else 0)
                  ≤ ∑ S : Finset (Fin m), (if i ∈ S then coeff S ^ 2 else 0) :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> positivity
              _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => i ∈ S), coeff S ^ 2 := by
                    rw [Finset.sum_filter]
      _ ≤ ∑ _i ∈ badIdx, η :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ = (badIdx.card : ℝ) * η := by simp
      _ ≤ (m : ℝ) * η := by
            have hle : (badIdx.card : ℝ) ≤ (m : ℝ) := by
              have : badIdx.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
              simpa using (Nat.cast_le (α := ℝ)).mpr this
            exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = Δ ^ 2 * ζ / 8192 := by simp only [η]; field_simp
  -- 3. Chebyshev tail `Pr[|qDel| > Δ / 4] ≤ ζ / 512`.
  have hCheb : uavg (fun y => if Δ / 4 < |qDel y| then (1 : ℝ) else 0) ≤ ζ / 512 := by
    have hpt : ∀ y : Fin m → Bool,
        (if Δ / 4 < |qDel y| then (1 : ℝ) else 0) ≤ (16 / Δ ^ 2) * qDel y ^ 2 := by
      intro y
      split_ifs with hgt
      · have hsq : (Δ / 4) ^ 2 < |qDel y| ^ 2 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
        rw [sq_abs] at hsq
        have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
        rw [div_mul_eq_mul_div, one_le_div hΔ2]
        linarith
      · positivity
    calc
      uavg (fun y => if Δ / 4 < |qDel y| then (1 : ℝ) else 0)
          ≤ uavg (fun y => (16 / Δ ^ 2) * qDel y ^ 2) := uavg_mono hpt
      _ = (16 / Δ ^ 2) * uavg (fun y => qDel y ^ 2) := uavg_smul _ _
      _ ≤ (16 / Δ ^ 2) * (Δ ^ 2 * ζ / 8192) := mul_le_mul_of_nonneg_left hDelL2 (by positivity)
      _ = ζ / 512 := by field_simp; ring
  -- 4. Exact decomposition `p y = (pTilde y - Δ / 2) + qDel y + pHigh y`.
  have hdecomp : ∀ y : Fin m → Bool, p y = (pTilde y - Δ / 2) + qDel y + pHigh y := by
    intro y
    rw [← walsh_inversion p y]
    simp only [pTilde, qDel, pHigh, add_sub_cancel_right]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hdeg : S.card ≤ k'
    · have hnotlt : ¬k' < S.card := by omega
      by_cases hall : ∀ i ∈ S, η ≤ coordEnergy coeff i
      · have hnotex : ¬∃ i ∈ S, coordEnergy coeff i < η := by
          rintro ⟨i, hi, hlt⟩; exact not_lt_of_ge (hall i hi) hlt
        simp [keep, hdeg, hnotex, hnotlt, coeff]
      · have hex : ∃ i ∈ S, coordEnergy coeff i < η := by
          push Not at hall; exact hall
        simp [keep, hdeg, hall, hex, hnotlt, coeff]
    · have hlt : k' < S.card := by omega
      simp [keep, hdeg, hlt, coeff]
  -- 5. Pointwise weak-sign agreement outside `(-Δ, 0)` and `{|qDel| > Δ / 4}`.
  have hagree : uavg (fun y => if weakSgn (pTilde y) ≠ weakSgn (p y) then (1 : ℝ) else 0) ≤
      5 * ζ / 512 := by
    have hpt : ∀ y : Fin m → Bool,
        (if weakSgn (pTilde y) ≠ weakSgn (p y) then (1 : ℝ) else 0) ≤
          (if -Δ < p y ∧ p y < 0 then (1 : ℝ) else 0) +
          (if Δ / 4 < |qDel y| then (1 : ℝ) else 0) := by
      intro y
      by_cases h1 : -Δ < p y ∧ p y < 0
      · simp [h1]
        split_ifs <;> norm_num
      · by_cases h2 : Δ / 4 < |qDel y|
        · simp [h1, h2]
          split_ifs <;> norm_num
        · push Not at h2
          have hhi := hHigh y
          have hdec := hdecomp y
          have hq_lo : -(Δ / 4) ≤ qDel y := (abs_le.mp h2).1
          have hq_hi : qDel y ≤ Δ / 4 := (abs_le.mp h2).2
          have hh_lo : -(Δ / 8) ≤ pHigh y := (abs_le.mp hhi).1
          have hh_hi : pHigh y ≤ Δ / 8 := (abs_le.mp hhi).2
          have hsgn : weakSgn (pTilde y) = weakSgn (p y) := by
            by_cases hp0 : 0 ≤ p y
            · have hpT : 0 ≤ pTilde y := by linarith
              simp [weakSgn, hp0, hpT]
            · push Not at hp0
              have hp_le : p y ≤ -Δ := by
                by_contra hgt; push Not at hgt; exact h1 ⟨hgt, hp0⟩
              have hpT : pTilde y < 0 := by linarith
              simp [weakSgn, not_le.mpr hp0, not_le.mpr hpT]
          simp [hsgn, h1, not_lt.mpr h2]
    calc
      uavg (fun y => if weakSgn (pTilde y) ≠ weakSgn (p y) then (1 : ℝ) else 0)
          ≤ uavg (fun y => (if -Δ < p y ∧ p y < 0 then (1 : ℝ) else 0) +
                           (if Δ / 4 < |qDel y| then (1 : ℝ) else 0)) := uavg_mono hpt
      _ = uavg (fun y => if -Δ < p y ∧ p y < 0 then (1 : ℝ) else 0) +
          uavg (fun y => if Δ / 4 < |qDel y| then (1 : ℝ) else 0) := uavg_add _ _
      _ ≤ ζ / 128 + ζ / 512 := add_le_add hgap hCheb
      _ = 5 * ζ / 512 := by ring
  -- 6. Squared `L²` error `≤ 4 * disagreement ≤ 20 * ζ / 512`.
  have hL2 : uavg (fun y => (weakSgn (pTilde y) - weakSgn (p y)) ^ 2) ≤ 20 * ζ / 512 := by
    have hpt : ∀ y : Fin m → Bool,
        (weakSgn (pTilde y) - weakSgn (p y)) ^ 2 =
          4 * (if weakSgn (pTilde y) ≠ weakSgn (p y) then (1 : ℝ) else 0) := by
      intro y
      unfold weakSgn
      by_cases h1 : 0 ≤ pTilde y <;> by_cases h2 : 0 ≤ p y <;> simp [h1, h2] <;> norm_num
    simp_rw [hpt, uavg_smul]
    linarith
  exact ⟨hHigh, hDelL2, hCheb, hagree, hL2⟩

end TagRecoveryAndMargin

/-! ## Section 8 · Biased Noise Coupling, Explicit 2026 AS Hypothesis & Simultaneous Rank `(13)` -/

section BiasedCouplingAndRank

/-- Flip coordinate `j` of a Boolean vector `x : Fin a → Bool`. -/
def flipCoord {a : ℕ} (x : Fin a → Bool) (j : Fin a) : Fin a → Bool :=
  fun k => if k = j then !x j else x k

/-- Average sensitivity `I(f) = ∑_{j < a} Pr_x[f(x) ≠ f(x^{⊕ j})]` on the uniform Boolean cube. -/
def avgSensitivity {a : ℕ} (f : (Fin a → Bool) → ℝ) : ℝ :=
  ∑ j : Fin a, uavg (fun x : Fin a → Bool => if f x ≠ f (flipCoord x j) then (1 : ℝ) else 0)

/-- **Explicit named `Prop` hypothesis** for the 2026 Average Sensitivity of Polynomial Threshold
Functions theorem (Theorem 1, weak sign `weakSgn 0 = 1`): for every degree-`≤ k` real polynomial
`q` on `a` uniform `±1` inputs, `I(weakSgn ∘ q) ≤ 8 * k * √a`.
This is passed strictly as an explicit `Prop` hypothesis — NEVER postulated globally. -/
def AvgSensitivityPTFBound (k a : ℕ) : Prop :=
  ∀ q : (Fin a → Bool) → ℝ,
    (∀ S : Finset (Fin a), k < S.card → walshCoeff q S = 0) →
    avgSensitivity (fun x => weakSgn (q x)) ≤ 8 * (k : ℝ) * Real.sqrt (a : ℝ)

/-! ### Biased product measure and orthonormal basis `ψ_S` -/

/-- Single-bit biased probability (`false ↦ (1 + μ)/2`, `true ↦ (1 - μ)/2`), with mean `μ`. -/
def bitProb (μ : ℝ) (b : Bool) : ℝ := if b then (1 - μ) / 2 else (1 + μ) / 2

/-- Product measure on `(Fin m → Bool)` with coordinate means `μ : Fin m → ℝ`. -/
def biasedProb {m : ℕ} (μ : Fin m → ℝ) (y : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, bitProb (μ i) (y i)

/-- Biased expectation `𝔼_μ[f] = ∑_y biasedProb μ y * f y`. -/
def biasedExp {m : ℕ} (μ : Fin m → ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ y : Fin m → Bool, biasedProb μ y * f y

/-- Single-bit centered normalized basis function `ψ_i(b) = (sign(b) - μ_i) / √(1 - μ_i²)`. -/
def psiBit (μ : ℝ) (b : Bool) : ℝ := (signBool b - μ) / Real.sqrt (1 - μ ^ 2)

/-- Product orthonormal basis `ψ_S(y) = ∏_{i ∈ S} ψ_i(y_i)` under `biasedProb μ`. -/
def psi {m : ℕ} (μ : Fin m → ℝ) (S : Finset (Fin m)) (y : Fin m → Bool) : ℝ :=
  ∏ i ∈ S, psiBit (μ i) (y i)

lemma bitProb_sum_one (μ : ℝ) : ∑ b : Bool, bitProb μ b = 1 := by
  rw [Fintype.sum_bool]; unfold bitProb; simp; ring

lemma bitProb_psiBit_moments {μ : ℝ} (hμ : μ ^ 2 < 1) :
    (∑ b : Bool, bitProb μ b * psiBit μ b) = 0 ∧
    (∑ b : Bool, bitProb μ b * (psiBit μ b * psiBit μ b)) = 1 := by
  have h1m : 0 < 1 - μ ^ 2 := by linarith
  have hsq : Real.sqrt (1 - μ ^ 2) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt h1m.le
  have hne : Real.sqrt (1 - μ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1m).ne'
  refine ⟨?_, ?_⟩
  · rw [Fintype.sum_bool]; unfold bitProb psiBit signBool; simp; ring
  · rw [Fintype.sum_bool]; unfold bitProb psiBit signBool
    simp only [↓reduceIte, Bool.false_eq_true]
    field_simp
    nlinarith [hsq]

/-- Exact orthonormality of `{ψ_S}` under the biased product law `biasedProb μ`. -/
theorem psi_orthonormal {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ i, μ i ^ 2 < 1)
    (S T : Finset (Fin m)) :
    biasedExp μ (fun y => psi μ S y * psi μ T y) = if S = T then 1 else 0 := by
  unfold biasedExp biasedProb psi
  have hrew : ∀ y : Fin m → Bool,
      (∏ i : Fin m, bitProb (μ i) (y i)) * ((∏ i ∈ S, psiBit (μ i) (y i)) * (∏ i ∈ T, psiBit (μ i) (y i))) =
        ∏ i : Fin m, bitProb (μ i) (y i) *
          ((if i ∈ S then psiBit (μ i) (y i) else 1) * (if i ∈ T then psiBit (μ i) (y i) else 1)) := by
    intro y
    have hS : (∏ i ∈ S, psiBit (μ i) (y i)) = ∏ i : Fin m, if i ∈ S then psiBit (μ i) (y i) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext i; simp
    have hT : (∏ i ∈ T, psiBit (μ i) (y i)) = ∏ i : Fin m, if i ∈ T then psiBit (μ i) (y i) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext i; simp
    rw [hS, hT, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun i b =>
    bitProb (μ i) b * ((if i ∈ S then psiBit (μ i) b else 1) * (if i ∈ T then psiBit (μ i) b else 1)))]
  have hbit : ∀ i : Fin m,
      (∑ b : Bool, bitProb (μ i) b *
        ((if i ∈ S then psiBit (μ i) b else 1) * (if i ∈ T then psiBit (μ i) b else 1))) =
      if (i ∈ S ↔ i ∈ T) then 1 else 0 := by
    intro i
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
    · simp only [hS, hT, ↓reduceIte]
      exact (bitProb_psiBit_moments (hμ i)).2
    · simp only [hS, hT, ↓reduceIte, mul_one, iff_false, not_true_eq_false]
      exact (bitProb_psiBit_moments (hμ i)).1
    · simp only [hS, hT, ↓reduceIte, one_mul, false_iff, not_true_eq_false]
      exact (bitProb_psiBit_moments (hμ i)).1
    · simp only [hS, hT, ↓reduceIte, mul_one, iff_self]
      exact bitProb_sum_one (μ i)
  simp_rw [hbit]
  by_cases hST : S = T
  · subst hST; simp
  · simp only [hST, ↓reduceIte]
    have hex : ∃ i : Fin m, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra hall; push Not at hall; exact hST (Finset.ext fun i => hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Biased Fourier inversion: `F y = ∑_S c_S ψ_S(y)` where `c_S = 𝔼_μ[F ψ_S]`. -/
theorem biased_inversion {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ i, μ i ^ 2 < 1)
    (F : (Fin m → Bool) → ℝ) (y : Fin m → Bool) :
    ∑ S : Finset (Fin m), biasedExp μ (fun x => F x * psi μ S x) * psi μ S y = F y := by
  unfold biasedExp
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin m → Bool,
      (∑ S : Finset (Fin m), biasedProb μ x * (F x * psi μ S x) * psi μ S y) =
        if x = y then F y else 0 := by
    intro x
    have hfac : (∑ S : Finset (Fin m), biasedProb μ x * (F x * psi μ S x) * psi μ S y) =
        F x * (biasedProb μ x * ∑ S : Finset (Fin m), ∏ i ∈ S, (psiBit (μ i) (x i) * psiBit (μ i) (y i))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      unfold psi
      rw [Finset.prod_mul_distrib]
      ring
    rw [hfac]
    have hprod : (∑ S : Finset (Fin m), ∏ i ∈ S, (psiBit (μ i) (x i) * psiBit (μ i) (y i))) =
        ∏ i : Fin m, (psiBit (μ i) (x i) * psiBit (μ i) (y i) + 1) := by
      rw [Fintype.prod_add (f := fun i => psiBit (μ i) (x i) * psiBit (μ i) (y i))
        (g := fun _ => (1 : ℝ))]
      refine Finset.sum_congr rfl fun S _ => by simp
    rw [hprod, biasedProb, ← Finset.prod_mul_distrib]
    have hbit : ∀ i : Fin m,
        bitProb (μ i) (x i) * (psiBit (μ i) (x i) * psiBit (μ i) (y i) + 1) =
          if x i = y i then 1 else 0 := by
      intro i
      have h1m : 0 < 1 - μ i ^ 2 := by linarith [hμ i]
      have hsq : Real.sqrt (1 - μ i ^ 2) ^ 2 = 1 - μ i ^ 2 := Real.sq_sqrt h1m.le
      have hne : Real.sqrt (1 - μ i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1m).ne'
      cases hx : x i <;> cases hy : y i <;>
        simp only [bitProb, psiBit, signBool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
        (field_simp; rw [hsq]; ring)
    simp_rw [hbit]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ i : Fin m, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]
  simp_rw [hinner]
  simp

/-! ### Freeze-and-`a`-color noise coupling and degree-tail bound `(13)` -/

/-- Single-bit joint law of the freeze-and-`a`-color coupling: freeze at `+1` with prob `μ`,
else uniform bit flipped with prob `1/a`. -/
def coupleProb (μ : ℝ) (a : ℕ) (b b' : Bool) : ℝ :=
  match b, b' with
  | false, false => μ + ((1 - μ) / 2) * (1 - 1 / (a : ℝ))
  | true, true   => ((1 - μ) / 2) * (1 - 1 / (a : ℝ))
  | false, true  => ((1 - μ) / 2) * (1 / (a : ℝ))
  | true, false  => ((1 - μ) / 2) * (1 / (a : ℝ))

/-- Product joint law `(Y, Y')` across `m` independent coupled letters. -/
def coupleJoint {m : ℕ} (μ : Fin m → ℝ) (a : ℕ) (y y' : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, coupleProb (μ i) a (y i) (y' i)

/-- Exact centered correlation `ρ_i = 1 - 2 / (a * (1 + μ_i))` of Loop 5. -/
def freezeCorr (μ : ℝ) (a : ℕ) : ℝ := 1 - 2 / ((a : ℝ) * (1 + μ))

/-- Exact single-bit marginals and centered correlation `ρ = 1 - 2 / (a (1 + μ))`. -/
lemma coupleProb_props {μ : ℝ} (hμ : μ ^ 2 < 1) {a : ℕ} (ha : 0 < a) :
    (∀ b : Bool, ∑ b' : Bool, coupleProb μ a b b' = bitProb μ b) ∧
    (∀ b' : Bool, ∑ b : Bool, coupleProb μ a b b' = bitProb μ b') ∧
    (∑ b : Bool, ∑ b' : Bool, coupleProb μ a b b' * psiBit μ b = 0) ∧
    (∑ b : Bool, ∑ b' : Bool, coupleProb μ a b b' * psiBit μ b' = 0) ∧
    (∑ b : Bool, ∑ b' : Bool, coupleProb μ a b b' = 1) ∧
    (∑ b : Bool, ∑ b' : Bool, coupleProb μ a b b' * (psiBit μ b * psiBit μ b') = freezeCorr μ a) := by
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have h1m : 0 < 1 - μ ^ 2 := by linarith
  have h1p : 1 + μ ≠ 0 := by nlinarith
  have hsq : Real.sqrt (1 - μ ^ 2) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt h1m.le
  have hne : Real.sqrt (1 - μ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1m).ne'
  have hmargL : ∀ b : Bool, ∑ b' : Bool, coupleProb μ a b b' = bitProb μ b := by
    intro b; rw [Fintype.sum_bool]; cases b <;> simp [coupleProb, bitProb] <;> field_simp <;> ring
  have hmargR : ∀ b' : Bool, ∑ b : Bool, coupleProb μ a b b' = bitProb μ b' := by
    intro b'; rw [Fintype.sum_bool]; cases b' <;> simp [coupleProb, bitProb] <;> field_simp <;> ring
  refine ⟨hmargL, hmargR, ?_, ?_, ?_, ?_⟩
  · calc
      ∑ b : Bool, ∑ b' : Bool, coupleProb μ a b b' * psiBit μ b
          = ∑ b : Bool, (∑ b' : Bool, coupleProb μ a b b') * psiBit μ b :=
            Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ b : Bool, bitProb μ b * psiBit μ b := Finset.sum_congr rfl fun b _ => by rw [hmargL b]
      _ = 0 := (bitProb_psiBit_moments hμ).1
  · rw [Finset.sum_comm]
    calc
      ∑ b' : Bool, ∑ b : Bool, coupleProb μ a b b' * psiBit μ b'
          = ∑ b' : Bool, (∑ b : Bool, coupleProb μ a b b') * psiBit μ b' :=
            Finset.sum_congr rfl fun b' _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ b' : Bool, bitProb μ b' * psiBit μ b' := Finset.sum_congr rfl fun b' _ => by rw [hmargR b']
      _ = 0 := (bitProb_psiBit_moments hμ).1
  · simp_rw [hmargL]; exact bitProb_sum_one μ
  · rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    unfold coupleProb psiBit signBool freezeCorr
    simp only [↓reduceIte, Bool.false_eq_true]
    field_simp
    rw [hsq]
    ring

/-- **Biased Noise-Operator Diagonalization (Loop 5)**:
`𝔼_J[ψ_S(Y) ψ_T(Y')] = δ_{S,T} ∏_{i ∈ S} ρ_i`. -/
theorem coupleJoint_noise_diagonal {m a : ℕ} (ha : 0 < a) {μ : Fin m → ℝ}
    (hμ : ∀ i, μ i ^ 2 < 1) (S T : Finset (Fin m)) :
    (∑ y : Fin m → Bool, ∑ y' : Fin m → Bool,
      coupleJoint μ a y y' * (psi μ S y * psi μ T y')) =
      if S = T then ∏ i ∈ S, freezeCorr (μ i) a else 0 := by
  -- Repack `(y, y') : (Fin m → Bool) × (Fin m → Bool)` as `p : Fin m → Bool × Bool`.
  let e : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × (Fin m → Bool) :=
    { toFun := fun p => (fun i => (p i).1, fun i => (p i).2)
      invFun := fun q i => (q.1 i, q.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_equiv e (fun p => coupleJoint μ a (e p).1 (e p).2 * (psi μ S (e p).1 * psi μ T (e p).2))
    (fun q => coupleJoint μ a q.1 q.2 * (psi μ S q.1 * psi μ T q.2)) (fun _ => rfl)]
  have hfac : ∀ p : Fin m → Bool × Bool,
      coupleJoint μ a (e p).1 (e p).2 * (psi μ S (e p).1 * psi μ T (e p).2) =
        ∏ i : Fin m, coupleProb (μ i) a (p i).1 (p i).2 *
          ((if i ∈ S then psiBit (μ i) (p i).1 else 1) *
           (if i ∈ T then psiBit (μ i) (p i).2 else 1)) := by
    intro p
    unfold coupleJoint psi
    have hS : (∏ i ∈ S, psiBit (μ i) ((e p).1 i)) =
        ∏ i : Fin m, if i ∈ S then psiBit (μ i) (p i).1 else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext i; simp
    have hT : (∏ i ∈ T, psiBit (μ i) ((e p).2 i)) =
        ∏ i : Fin m, if i ∈ T then psiBit (μ i) (p i).2 else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext i; simp
    rw [hS, hT, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun i (q : Bool × Bool) =>
    coupleProb (μ i) a q.1 q.2 *
      ((if i ∈ S then psiBit (μ i) q.1 else 1) * (if i ∈ T then psiBit (μ i) q.2 else 1)))]
  have hbit : ∀ i : Fin m,
      (∑ q : Bool × Bool, coupleProb (μ i) a q.1 q.2 *
        ((if i ∈ S then psiBit (μ i) q.1 else 1) * (if i ∈ T then psiBit (μ i) q.2 else 1))) =
      if i ∈ S then (if i ∈ T then freezeCorr (μ i) a else 0)
      else (if i ∈ T then 0 else 1) := by
    intro i
    rw [Fintype.sum_prod_type]
    obtain ⟨_, _, hL0, hR0, h1, hcorr⟩ := coupleProb_props (hμ i) ha
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
    · simp only [hS, hT, ↓reduceIte]; exact hcorr
    · simp only [hS, hT, ↓reduceIte, mul_one]; exact hL0
    · simp only [hS, hT, ↓reduceIte, one_mul]; exact hR0
    · simp only [hS, hT, ↓reduceIte, mul_one]; exact h1
  simp_rw [hbit]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    have hsimp : ∀ i : Fin m,
        (if i ∈ S then (if i ∈ S then freezeCorr (μ i) a else 0) else (if i ∈ S then 0 else 1)) =
        if i ∈ S then freezeCorr (μ i) a else 1 := by
      intro i; by_cases hi : i ∈ S <;> simp [hi]
    simp_rw [hsimp, Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext i; simp
  · simp only [hST, ↓reduceIte]
    have hex : ∃ i : Fin m, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hall; push Not at hall; apply hST; ext i
      exact ⟨fun hi => (hall i).1 hi, fun hi => by by_contra hni; exact (hall i).2 hni hi⟩
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- **Spectral Disagreement Formula (Loop 5)**:
for any `±1`-valued `F`, `Pr_J[F(Y) ≠ F(Y')] = (1/2) ∑_S c_S² (1 - ∏_{i ∈ S} ρ_i)`. -/
theorem coupleJoint_disagreement_spectral {m a : ℕ} (ha : 0 < a) {μ : Fin m → ℝ}
    (hμ : ∀ i, μ i ^ 2 < 1) (F : (Fin m → Bool) → ℝ) (hF : ∀ y, F y = 1 ∨ F y = -1) :
    let c : Finset (Fin m) → ℝ := fun S => biasedExp μ (fun y => F y * psi μ S y)
    (∑ y : Fin m → Bool, ∑ y' : Fin m → Bool,
      coupleJoint μ a y y' * (if F y ≠ F y' then (1 : ℝ) else 0)) =
      (1 / 2) * ∑ S : Finset (Fin m), c S ^ 2 * (1 - ∏ i ∈ S, freezeCorr (μ i) a) := by
  intro c
  -- Step 1: `[F y ≠ F y'] = (1 - F y * F y') / 2`.
  have hpt : ∀ y y' : Fin m → Bool,
      (if F y ≠ F y' then (1 : ℝ) else 0) = (1 - F y * F y') / 2 := by
    intro y y'
    rcases hF y with h1 | h1 <;> rcases hF y' with h2 | h2 <;> simp [h1, h2] <;> norm_num
  have hsum1 : (∑ y : Fin m → Bool, ∑ y' : Fin m → Bool, coupleJoint μ a y y') = 1 := by
    have h := coupleJoint_noise_diagonal ha hμ ∅ ∅
    simpa [psi] using h
  -- Step 2: `∑ c_S² = 1` (Parseval for `F ∈ {-1, 1}`).
  have hparseval : (∑ S : Finset (Fin m), c S ^ 2) = 1 := by
    have hFF : ∀ y : Fin m → Bool, F y * F y = 1 := fun y => by
      rcases hF y with h | h <;> simp [h]
    have h1 : biasedExp μ (fun y => F y * F y) = 1 := by
      simp_rw [hFF, biasedExp, mul_one, biasedProb]
      rw [← Fintype.prod_sum (fun i b => bitProb (μ i) b)]
      refine Finset.prod_eq_one fun i _ => bitProb_sum_one (μ i)
    have h2 : biasedExp μ (fun y => F y * F y) = ∑ S : Finset (Fin m), c S ^ 2 := by
      have hexp : ∀ y : Fin m → Bool, F y * F y =
          ∑ S : Finset (Fin m), ∑ T : Finset (Fin m), (c S * c T) * (psi μ S y * psi μ T y) := by
        intro y
        conv_lhs => rw [← biased_inversion hμ F y]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring
      unfold biasedExp
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ T : Finset (Fin m),
          (∑ y : Fin m → Bool, biasedProb μ y * (c S * c T * (psi μ S y * psi μ T y))) =
            if S = T then c S ^ 2 else 0 := by
        intro T
        have hpull : (∑ y : Fin m → Bool, biasedProb μ y * (c S * c T * (psi μ S y * psi μ T y))) =
            (c S * c T) * biasedExp μ (fun y => psi μ S y * psi μ T y) := by
          unfold biasedExp; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hpull, psi_orthonormal hμ S T]
        by_cases hST : S = T
        · subst hST; simp [sq]
        · simp [hST]
      simp_rw [hinner]
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ S) h
    linarith
  -- Step 3: `𝔼_J[F(Y) F(Y')] = ∑_S c_S² ∏_{i ∈ S} ρ_i`.
  have hcorr_F : (∑ y : Fin m → Bool, ∑ y' : Fin m → Bool, coupleJoint μ a y y' * (F y * F y')) =
      ∑ S : Finset (Fin m), c S ^ 2 * ∏ i ∈ S, freezeCorr (μ i) a := by
    have hexp : ∀ y y' : Fin m → Bool,
        coupleJoint μ a y y' * (F y * F y') =
          ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
            (c S * c T) * (coupleJoint μ a y y' * (psi μ S y * psi μ T y')) := by
      intro y y'
      conv_lhs => rw [← biased_inversion hμ F y, ← biased_inversion hμ F y']
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap1 : ∀ S : Finset (Fin m),
        (∑ y : Fin m → Bool, ∑ y' : Fin m → Bool, ∑ T : Finset (Fin m),
          c S * c T * (coupleJoint μ a y y' * (psi μ S y * psi μ T y'))) =
        ∑ T : Finset (Fin m), c S * c T *
          (∑ y : Fin m → Bool, ∑ y' : Fin m → Bool,
            coupleJoint μ a y y' * (psi μ S y * psi μ T y')) := by
      intro S
      calc
        _ = ∑ y : Fin m → Bool, ∑ T : Finset (Fin m), ∑ y' : Fin m → Bool,
              c S * c T * (coupleJoint μ a y y' * (psi μ S y * psi μ T y')) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ T : Finset (Fin m), ∑ y : Fin m → Bool, ∑ y' : Fin m → Bool,
              c S * c T * (coupleJoint μ a y y' * (psi μ S y * psi μ T y')) := Finset.sum_comm
        _ = ∑ T : Finset (Fin m), c S * c T *
              (∑ y : Fin m → Bool, ∑ y' : Fin m → Bool,
                coupleJoint μ a y y' * (psi μ S y * psi μ T y')) := by
              refine Finset.sum_congr rfl fun T _ => ?_
              simp_rw [← Finset.mul_sum]
    have hcomm0 :
        (∑ y' : Fin m → Bool, ∑ y : Fin m → Bool, ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
          c S * c T * (coupleJoint μ a y y' * (psi μ S y * psi μ T y'))) =
        ∑ S : Finset (Fin m), ∑ y : Fin m → Bool, ∑ y' : Fin m → Bool, ∑ T : Finset (Fin m),
          c S * c T * (coupleJoint μ a y y' * (psi μ S y * psi μ T y')) := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ y : Fin m → Bool, ∑ S : Finset (Fin m), ∑ y' : Fin m → Bool, ∑ T : Finset (Fin m),
              c S * c T * (coupleJoint μ a y y' * (psi μ S y * psi μ T y')) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hcomm0]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hswap1 S]
    simp_rw [coupleJoint_noise_diagonal ha hμ S]
    rw [Finset.sum_eq_single S]
    · simp [sq]
    · intro T _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ S) h
  simp_rw [hpt]
  have hsplit :
      (∑ y : Fin m → Bool, ∑ y' : Fin m → Bool, coupleJoint μ a y y' * ((1 - F y * F y') / 2)) =
        (1 / 2) * ((∑ y : Fin m → Bool, ∑ y' : Fin m → Bool, coupleJoint μ a y y') -
                   (∑ y : Fin m → Bool, ∑ y' : Fin m → Bool, coupleJoint μ a y y' * (F y * F y'))) := by
    simp_rw [mul_div_assoc', mul_sub, mul_one, ← Finset.sum_div, Finset.sum_sub_distrib]
    ring
  rw [hsplit, hsum1, hcorr_F]
  have hsub : (1 : ℝ) - ∑ S : Finset (Fin m), c S ^ 2 * ∏ i ∈ S, freezeCorr (μ i) a =
      ∑ S : Finset (Fin m), c S ^ 2 * (1 - ∏ i ∈ S, freezeCorr (μ i) a) := by
    conv_lhs => rw [← hparseval]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hsub]

/-- Coupled assignment `Y_i(fr, κ, u, σ)`: frozen at `false` (`+1`) if `fr i`, else `u_i ⊕ σ_{κ(i)}`. -/
def colorCoupledY {m a : ℕ} (fr : Fin m → Bool) (κ : Fin m → Fin a)
    (u : Fin m → Bool) (σ : Fin a → Bool) : Fin m → Bool :=
  fun i => if fr i then false else xor (u i) (σ (κ i))

/-- Degree preservation under freeze-and-color substitution: for fixed `(fr, κ, u)`,
`σ ↦ p (colorCoupledY fr κ u σ)` has Walsh degree at most `k` whenever `p` has degree at most `k`. -/
lemma walshCoeff_colorCoupledY_eq_zero {m a k : ℕ}
    (p : (Fin m → Bool) → ℝ)
    (hdeg : ∀ S : Finset (Fin m), k < S.card → walshCoeff p S = 0)
    (fr : Fin m → Bool) (κ : Fin m → Fin a) (u : Fin m → Bool)
    (R : Finset (Fin a)) (hR : k < R.card) :
    walshCoeff (fun σ : Fin a → Bool => p (colorCoupledY fr κ u σ)) R = 0 := by
  classical
  -- Expand `p (colorCoupledY fr κ u σ) = ∑_{S, |S| ≤ k} p̂(S) χ_S(colorCoupledY fr κ u σ)`.
  have hexp : ∀ σ : Fin a → Bool,
      p (colorCoupledY fr κ u σ) =
        ∑ S : Finset (Fin m), walshCoeff p S * chi S (colorCoupledY fr κ u σ) :=
    fun σ => (walsh_inversion p _).symm
  -- Each monomial `χ_S(colorCoupledY fr κ u σ)` is `const * χ_{T(S)}(σ)` with `|T(S)| ≤ |S|`.
  have hmono : ∀ (S : Finset (Fin m)),
      ∃ (cS : ℝ) (TS : Finset (Fin a)), TS.card ≤ S.card ∧
        ∀ σ : Fin a → Bool, chi S (colorCoupledY fr κ u σ) = cS * chi TS σ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, ∅, le_rfl, fun _ => by simp [chi]⟩
    | @insert i S hi ih =>
      obtain ⟨cS, TS, hcard, hrep⟩ := ih
      by_cases hfr : fr i = true
      · refine ⟨cS, TS, hcard.trans (by simp [Finset.card_insert_of_notMem hi]), fun σ => ?_⟩
        rw [chi, Finset.prod_insert hi]
        change signBool (colorCoupledY fr κ u σ i) * chi S (colorCoupledY fr κ u σ) = cS * chi TS σ
        simp only [colorCoupledY, hfr, ↓reduceIte, signBool, Bool.false_eq_true, one_mul]
        exact hrep σ
      · have hfrF : fr i = false := by cases h : fr i <;> simp_all
        refine ⟨cS * signBool (u i), symmDiff {κ i} TS, ?_, fun σ => ?_⟩
        · have hle : (symmDiff ({κ i} : Finset (Fin a)) TS).card ≤ TS.card + 1 := by
            have hsub : symmDiff ({κ i} : Finset (Fin a)) TS ⊆ insert (κ i) TS := by
              intro x hx
              rw [Finset.mem_symmDiff] at hx
              rcases hx with ⟨h1, _⟩ | ⟨h2, _⟩
              · rw [Finset.mem_singleton] at h1; subst h1; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem h2
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          rw [Finset.card_insert_of_notMem hi]; omega
        · rw [chi, Finset.prod_insert hi]
          change signBool (colorCoupledY fr κ u σ i) * chi S (colorCoupledY fr κ u σ) =
            cS * signBool (u i) * chi (symmDiff {κ i} TS) σ
          simp only [colorCoupledY, hfrF, Bool.false_eq_true, ↓reduceIte, signBool_xor]
          rw [hrep σ, ← chi_mul]
          simp [chi]; ring
  unfold walshCoeff
  simp_rw [hexp, Finset.sum_mul, uavg_sum]
  apply Finset.sum_eq_zero
  intro S _
  by_cases hSk : k < S.card
  · rw [hdeg S hSk]
    simp [uavg]
  · push Not at hSk
    obtain ⟨cS, TS, hTSle, hTSrep⟩ := hmono S
    have hTSne : TS ≠ R := by intro heq; subst heq; omega
    have hrew : ∀ σ : Fin a → Bool,
        walshCoeff p S * chi S (colorCoupledY fr κ u σ) * chi R σ =
          (walshCoeff p S * cS) * (chi TS σ * chi R σ) := by
      intro σ; rw [hTSrep σ]; ring
    simp_rw [hrew, uavg_smul, walsh_orthogonality]
    simp [hTSne]

/-- Freeze-mask product weight `∏_i (if fr_i then μ_i else 1 - μ_i)`. -/
def frWeight {m : ℕ} (μ : Fin m → ℝ) (fr : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if fr i = true then μ i else 1 - μ i

lemma frWeight_sum_one {m : ℕ} (μ : Fin m → ℝ) :
    ∑ fr : Fin m → Bool, frWeight μ fr = 1 := by
  unfold frWeight
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b = true then μ i else 1 - μ i)]
  refine Finset.prod_eq_one fun i _ => by rw [Fintype.sum_bool]; simp

/-- Exact single-pair law of the freeze-and-`a`-color experiment for any fixed `(σ, j)`. -/
lemma colorCoupledY_pair_law {m a : ℕ} (ha : 1 ≤ a) (μ : Fin m → ℝ)
    (σ : Fin a → Bool) (j : Fin a) (y y' : Fin m → Bool) :
    (∑ fr : Fin m → Bool, frWeight μ fr *
      uavg (fun κ : Fin m → Fin a =>
        uavg (fun u : Fin m → Bool =>
          if colorCoupledY fr κ u σ = y ∧ colorCoupledY fr κ u (flipCoord σ j) = y'
          then (1 : ℝ) else 0))) =
    coupleJoint μ a y y' := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e : (Fin m → Bool × Fin a × Bool) ≃ (Fin m → Bool) × (Fin m → Fin a) × (Fin m → Bool) :=
    { toFun := fun q => (fun i => (q i).1, fun i => (q i).2.1, fun i => (q i).2.2)
      invFun := fun t i => (t.1 i, t.2.1 i, t.2.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcardK : (Fintype.card (Fin m → Fin a) : ℝ) = (a : ℝ) ^ m := by simp
  have hcardU : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by simp
  have hLHS :
      (∑ fr : Fin m → Bool, frWeight μ fr *
        uavg (fun κ : Fin m → Fin a =>
          uavg (fun u : Fin m → Bool =>
            if colorCoupledY fr κ u σ = y ∧ colorCoupledY fr κ u (flipCoord σ j) = y'
            then (1 : ℝ) else 0))) =
      ∑ q : Fin m → Bool × Fin a × Bool,
        ∏ i : Fin m,
          (if (q i).1 = true then μ i else 1 - μ i) * ((a : ℝ)⁻¹ * (2 : ℝ)⁻¹) *
            (if (if (q i).1 = true then false else xor (q i).2.2 (σ (q i).2.1)) = y i ∧
                (if (q i).1 = true then false else xor (q i).2.2 (flipCoord σ j (q i).2.1)) = y' i
             then (1 : ℝ) else 0) := by
    have h1 :
        (∑ fr : Fin m → Bool, frWeight μ fr *
          uavg (fun κ : Fin m → Fin a =>
            uavg (fun u : Fin m → Bool =>
              if colorCoupledY fr κ u σ = y ∧ colorCoupledY fr κ u (flipCoord σ j) = y'
              then (1 : ℝ) else 0))) =
        ∑ t : (Fin m → Bool) × (Fin m → Fin a) × (Fin m → Bool),
          frWeight μ t.1 * (((a : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹) *
            (if colorCoupledY t.1 t.2.1 t.2.2 σ = y ∧
                colorCoupledY t.1 t.2.1 t.2.2 (flipCoord σ j) = y'
             then (1 : ℝ) else 0) := by
      unfold uavg
      rw [hcardK, hcardU, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun fr _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun u _ => by ring
    rw [h1, ← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hpow : (((a : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹) = ∏ _i : Fin m, ((a : ℝ)⁻¹ * (2 : ℝ)⁻¹) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, inv_pow, inv_pow]
    have hfr_e : frWeight μ (e q).1 = ∏ i : Fin m, if (q i).1 = true then μ i else 1 - μ i := rfl
    have hind_prod :
        (if colorCoupledY (e q).1 (e q).2.1 (e q).2.2 σ = y ∧
            colorCoupledY (e q).1 (e q).2.1 (e q).2.2 (flipCoord σ j) = y'
         then (1 : ℝ) else 0) =
        ∏ i : Fin m,
          if (if (q i).1 = true then false else xor (q i).2.2 (σ (q i).2.1)) = y i ∧
             (if (q i).1 = true then false else xor (q i).2.2 (flipCoord σ j (q i).2.1)) = y' i
          then (1 : ℝ) else 0 := by
      by_cases hall : colorCoupledY (e q).1 (e q).2.1 (e q).2.2 σ = y ∧
          colorCoupledY (e q).1 (e q).2.1 (e q).2.2 (flipCoord σ j) = y'
      · simp only [hall]
        symm
        refine Finset.prod_eq_one fun i _ => ?_
        have h1' : (if (q i).1 = true then false else xor (q i).2.2 (σ (q i).2.1)) = y i :=
          congr_fun hall.1 i
        have h2' : (if (q i).1 = true then false else xor (q i).2.2 (flipCoord σ j (q i).2.1)) = y' i :=
          congr_fun hall.2 i
        simp only [h1', h2', and_self, ↓reduceIte]
      · simp only [hall, ↓reduceIte]
        symm
        have hex : ∃ i : Fin m,
            ¬((if (q i).1 = true then false else xor (q i).2.2 (σ (q i).2.1)) = y i ∧
              (if (q i).1 = true then false else xor (q i).2.2 (flipCoord σ j (q i).2.1)) = y' i) := by
          by_contra hno; push Not at hno
          exact hall ⟨funext fun i => (hno i).1, funext fun i => (hno i).2⟩
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])
    rw [hfr_e, hpow, hind_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [hLHS, ← Fintype.prod_sum (fun (i : Fin m) (t : Bool × Fin a × Bool) =>
    (if t.1 = true then μ i else 1 - μ i) * ((a : ℝ)⁻¹ * (2 : ℝ)⁻¹) *
      (if (if t.1 = true then false else xor t.2.2 (σ t.2.1)) = y i ∧
          (if t.1 = true then false else xor t.2.2 (flipCoord σ j t.2.1)) = y' i
       then (1 : ℝ) else 0))]
  unfold coupleJoint
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  have hfrozen :
      (∑ k : Fin a, ∑ _u : Bool,
        μ i * ((a : ℝ)⁻¹ * (2 : ℝ)⁻¹) *
          if false = y i ∧ false = y' i then (1 : ℝ) else 0) =
      if y i = false ∧ y' i = false then μ i else 0 := by
    by_cases h00 : y i = false ∧ y' i = false
    · simp only [h00.1, h00.2, and_self, ↓reduceIte, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp
    · simp [h00]
  have hfree :
      (∑ k : Fin a, ∑ u : Bool,
        (1 - μ i) * ((a : ℝ)⁻¹ * (2 : ℝ)⁻¹) *
          if xor u (σ k) = y i ∧ xor u (flipCoord σ j k) = y' i then (1 : ℝ) else 0) =
      ((1 - μ i) / 2) * (if y i = y' i then 1 - 1 / (a : ℝ) else 1 / (a : ℝ)) := by
    have hinner_k : ∀ k : Fin a,
        (∑ u : Bool, if xor u (σ k) = y i ∧ xor u (flipCoord σ j k) = y' i then (1 : ℝ) else 0) =
          if (k = j ↔ y i ≠ y' i) then 1 else 0 := by
      intro k
      rw [Fintype.sum_bool]
      unfold flipCoord
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, true_iff]
        cases σ k <;> cases y i <;> cases y' i <;> simp
      · simp only [hkj, ↓reduceIte, false_iff, ne_eq, not_not]
        cases σ k <;> cases y i <;> cases y' i <;> simp
    simp_rw [← Finset.mul_sum, hinner_k]
    by_cases hy : y i = y' i
    · simp only [hy, ne_eq, not_true_eq_false, iff_false, ↓reduceIte]
      have hcnt : (∑ k : Fin a, if k ≠ j then (1 : ℝ) else 0) = (a : ℝ) - 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hf : Finset.univ.filter (fun k : Fin a => k ≠ j) = Finset.univ.erase j := by
          ext k; simp
        rw [hf, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_sub ha]; simp
      rw [hcnt]; field_simp
    · simp only [hy, ne_eq, not_false_eq_true, iff_true, ↓reduceIte]
      have hcnt : (∑ k : Fin a, if k = j then (1 : ℝ) else 0) = 1 := by simp
      rw [hcnt]; field_simp
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [hfrozen, hfree]
  cases y i <;> cases y' i <;> simp [coupleProb]

/-- Swap two pairs of nested uniform averages `(α₁, α₂)` and `(β₁, β₂)`. -/
lemma uavg_swap_2x2 {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (G : α₁ → α₂ → β₁ → β₂ → ℝ) :
    uavg (fun a₁ => uavg (fun a₂ => uavg (fun b₁ => uavg (fun b₂ => G a₁ a₂ b₁ b₂)))) =
      uavg (fun b₁ => uavg (fun b₂ => uavg (fun a₁ => uavg (fun a₂ => G a₁ a₂ b₁ b₂)))) := by
  calc
    _ = uavg (fun a₁ => uavg (fun b₁ => uavg (fun a₂ => uavg (fun b₂ => G a₁ a₂ b₁ b₂)))) := by
          congr 1; ext a₁; exact uavg_swap (fun a₂ b₁ => uavg (fun b₂ => G a₁ a₂ b₁ b₂))
    _ = uavg (fun b₁ => uavg (fun a₁ => uavg (fun a₂ => uavg (fun b₂ => G a₁ a₂ b₁ b₂)))) :=
          uavg_swap (fun a₁ b₁ => uavg (fun a₂ => uavg (fun b₂ => G a₁ a₂ b₁ b₂)))
    _ = uavg (fun b₁ => uavg (fun a₁ => uavg (fun b₂ => uavg (fun a₂ => G a₁ a₂ b₁ b₂)))) := by
          congr 1; ext b₁; congr 1; ext a₁; exact uavg_swap (fun a₂ b₂ => G a₁ a₂ b₁ b₂)
    _ = _ := by
          congr 1; ext b₁; exact uavg_swap (fun a₁ b₂ => uavg (fun a₂ => G a₁ a₂ b₁ b₂))

/-- Pull a finite weighted sum inside two nested uniform averages. -/
lemma sum_mul_uavg_2 {γ β₁ β₂ : Type*} [Fintype γ] [Fintype β₁] [Fintype β₂]
    (w : γ → ℝ) (G : γ → β₁ → β₂ → ℝ) :
    (∑ i : γ, w i * uavg (fun b₁ => uavg (fun b₂ => G i b₁ b₂))) =
      uavg (fun b₁ => uavg (fun b₂ => ∑ i : γ, w i * G i b₁ b₂)) := by
  symm
  calc
    uavg (fun b₁ => uavg (fun b₂ => ∑ i : γ, w i * G i b₁ b₂))
        = uavg (fun b₁ => ∑ i : γ, uavg (fun b₂ => w i * G i b₁ b₂)) := by
          congr 1; ext b₁; exact uavg_sum (fun i b₂ => w i * G i b₁ b₂)
    _ = ∑ i : γ, uavg (fun b₁ => uavg (fun b₂ => w i * G i b₁ b₂)) :=
          uavg_sum (fun i b₁ => uavg (fun b₂ => w i * G i b₁ b₂))
    _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [uavg_smul]

/-- Exact identity equating the averaged freeze-and-color disagreement to `coupleJoint`. -/
lemma colorCoupledY_disagreement_eq {m a : ℕ} (ha : 1 ≤ a) (μ : Fin m → ℝ)
    (F : (Fin m → Bool) → ℝ) :
    (∑ fr : Fin m → Bool, frWeight μ fr *
      uavg (fun κ : Fin m → Fin a =>
        uavg (fun u : Fin m → Bool =>
          uavg (fun j : Fin a =>
            uavg (fun σ : Fin a → Bool =>
              if F (colorCoupledY fr κ u σ) ≠ F (colorCoupledY fr κ u (flipCoord σ j))
              then (1 : ℝ) else 0))))) =
    ∑ y : Fin m → Bool, ∑ y' : Fin m → Bool,
      coupleJoint μ a y y' * (if F y ≠ F y' then (1 : ℝ) else 0) := by
  let D : (Fin m → Bool) → (Fin m → Fin a) → (Fin m → Bool) → Fin a → (Fin a → Bool) → ℝ :=
    fun fr κ u j σ =>
      if F (colorCoupledY fr κ u σ) ≠ F (colorCoupledY fr κ u (flipCoord σ j)) then 1 else 0
  let I : (Fin m → Bool) → (Fin m → Fin a) → (Fin m → Bool) → Fin a → (Fin a → Bool) →
      (Fin m → Bool) → (Fin m → Bool) → ℝ :=
    fun fr κ u j σ y y' =>
      if colorCoupledY fr κ u σ = y ∧ colorCoupledY fr κ u (flipCoord σ j) = y' then 1 else 0
  let C : (Fin m → Bool) → (Fin m → Bool) → ℝ :=
    fun y y' => if F y ≠ F y' then 1 else 0
  change (∑ fr : Fin m → Bool, frWeight μ fr *
      uavg (fun κ => uavg (fun u => uavg (fun j => uavg (fun σ => D fr κ u j σ))))) =
    ∑ y : Fin m → Bool, ∑ y' : Fin m → Bool, coupleJoint μ a y y' * C y y'
  have hpt : ∀ fr κ u j σ, D fr κ u j σ = ∑ y, ∑ y', I fr κ u j σ y y' * C y y' := by
    intro fr κ u j σ
    rw [Finset.sum_eq_single (colorCoupledY fr κ u σ)]
    · rw [Finset.sum_eq_single (colorCoupledY fr κ u (flipCoord σ j))]
      · simp [D, I, C]
      · intro y' _ hne; simp [I, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hne
      apply Finset.sum_eq_zero; intro y' _; simp [I, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpt_uavg : ∀ fr j σ,
      uavg (fun κ => uavg (fun u => D fr κ u j σ)) =
      ∑ y, ∑ y', uavg (fun κ => uavg (fun u => I fr κ u j σ y y')) * C y y' := by
    intro fr j σ
    symm
    calc
      ∑ y, ∑ y', uavg (fun κ => uavg (fun u => I fr κ u j σ y y')) * C y y'
          = ∑ y, ∑ y', uavg (fun κ => uavg (fun u => I fr κ u j σ y y' * C y y')) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
            simp_rw [mul_comm _ (C y y'), uavg_smul]
      _ = ∑ y, uavg (fun κ => ∑ y', uavg (fun u => I fr κ u j σ y y' * C y y')) := by
            refine Finset.sum_congr rfl fun y _ =>
              (uavg_sum (fun y' κ => uavg (fun u => I fr κ u j σ y y' * C y y'))).symm
      _ = uavg (fun κ => ∑ y, ∑ y', uavg (fun u => I fr κ u j σ y y' * C y y')) :=
            (uavg_sum (fun y κ => ∑ y', uavg (fun u => I fr κ u j σ y y' * C y y'))).symm
      _ = uavg (fun κ => uavg (fun u => ∑ y, ∑ y', I fr κ u j σ y y' * C y y')) := by
            congr 1; ext κ
            rw [uavg_sum (fun y u => ∑ y', I fr κ u j σ y y' * C y y')]
            refine Finset.sum_congr rfl fun y _ =>
              (uavg_sum (fun y' u => I fr κ u j σ y y' * C y y')).symm
      _ = uavg (fun κ => uavg (fun u => D fr κ u j σ)) := by
            congr 1; ext κ; congr 1; ext u; exact (hpt fr κ u j σ).symm
  have hinner : ∀ j σ,
      (∑ fr : Fin m → Bool, frWeight μ fr * uavg (fun κ => uavg (fun u => D fr κ u j σ))) =
      ∑ y, ∑ y', coupleJoint μ a y y' * C y y' := by
    intro j σ
    simp_rw [hpt_uavg]
    calc
      ∑ fr, frWeight μ fr * (∑ y, ∑ y', uavg (fun κ => uavg (fun u => I fr κ u j σ y y')) * C y y')
          = ∑ fr, ∑ y, ∑ y',
              (frWeight μ fr * uavg (fun κ => uavg (fun u => I fr κ u j σ y y'))) * C y y' := by
            refine Finset.sum_congr rfl fun fr _ => ?_
            simp_rw [Finset.mul_sum, mul_assoc]
      _ = ∑ y, ∑ fr, ∑ y',
              (frWeight μ fr * uavg (fun κ => uavg (fun u => I fr κ u j σ y y'))) * C y y' :=
            Finset.sum_comm
      _ = ∑ y, ∑ y', ∑ fr,
              (frWeight μ fr * uavg (fun κ => uavg (fun u => I fr κ u j σ y y'))) * C y y' := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ y, ∑ y',
            (∑ fr, frWeight μ fr * uavg (fun κ => uavg (fun u => I fr κ u j σ y y'))) * C y y' := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by
              rw [Finset.sum_mul]
      _ = ∑ y, ∑ y', coupleJoint μ a y y' * C y y' := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
            rw [colorCoupledY_pair_law ha μ σ j y y']
  have hswap :
      (∑ fr : Fin m → Bool, frWeight μ fr *
        uavg (fun κ => uavg (fun u => uavg (fun j => uavg (fun σ => D fr κ u j σ))))) =
      ∑ fr : Fin m → Bool, frWeight μ fr *
        uavg (fun j => uavg (fun σ => uavg (fun κ => uavg (fun u => D fr κ u j σ)))) := by
    refine Finset.sum_congr rfl fun fr _ => ?_
    rw [uavg_swap_2x2 (D fr)]
  rw [hswap, sum_mul_uavg_2 (frWeight μ) (fun fr j σ => uavg (fun κ => uavg (fun u => D fr κ u j σ)))]
  simp_rw [hinner]
  have : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
  rw [uavg_const, uavg_const]

/-- **Exact Biased Freeze-and-Color Coupling Bound (Loop 5)**:
given the explicit `Prop` hypothesis `hAS : AvgSensitivityPTFBound k a` (`a ≥ 2`), for ANY
degree-`≤ k` polynomial `p` and ANY biases `0 ≤ μ_i < 1`, letting `F = weakSgn ∘ p` and
`c_S = 𝔼_μ[F ψ_S]`:
```
  (1 / 2) ∑_S c_S² (1 - ∏_{i ∈ S} ρ_i) ≤ 8 * k / √a,
```
and consequently the high-degree `L²` tail satisfies:
```
  ∑_{|S| ≥ a} c_S² ≤ 16 * k / ((1 - e^{-1}) √a).
```
-/
theorem biased_ptf_degree_tail {m k a : ℕ} (ha : 2 ≤ a) {μ : Fin m → ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∀ i, μ i < 1)
    (p : (Fin m → Bool) → ℝ)
    (hdeg : ∀ S : Finset (Fin m), k < S.card → walshCoeff p S = 0)
    (hAS : AvgSensitivityPTFBound k a) :
    let F : (Fin m → Bool) → ℝ := fun y => weakSgn (p y)
    let c : Finset (Fin m) → ℝ := fun S => biasedExp μ (fun y => F y * psi μ S y)
    (1 / 2) * ∑ S : Finset (Fin m), c S ^ 2 * (1 - ∏ i ∈ S, freezeCorr (μ i) a) ≤
      8 * (k : ℝ) / Real.sqrt (a : ℝ) ∧
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => a ≤ S.card), c S ^ 2 ≤
      16 * (k : ℝ) / ((1 - Real.exp (-1)) * Real.sqrt (a : ℝ)) := by
  intro F c
  have hapos : 0 < a := by omega
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr hapos
  have hμsq : ∀ i, μ i ^ 2 < 1 := fun i => by nlinarith [hμ0 i, hμ1 i]
  have hFpm : ∀ y, F y = 1 ∨ F y = -1 := fun y => by
    unfold F weakSgn; split_ifs <;> simp
  have hfr_nn : ∀ fr : Fin m → Bool, 0 ≤ frWeight μ fr := fun fr =>
    Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [hμ0 i, hμ1 i]
  -- Step 1: Apply `hAS : AvgSensitivityPTFBound k a` pointwise on every `(fr, κ, u)`.
  have hbound_spec :
      (1 / 2) * ∑ S : Finset (Fin m), c S ^ 2 * (1 - ∏ i ∈ S, freezeCorr (μ i) a) ≤
        8 * (k : ℝ) / Real.sqrt (a : ℝ) := by
    rw [← coupleJoint_disagreement_spectral hapos hμsq F hFpm,
      ← colorCoupledY_disagreement_eq (by omega) μ F]
    have hinner_AS : ∀ (fr : Fin m → Bool) (κ : Fin m → Fin a) (u : Fin m → Bool),
        uavg (fun j : Fin a => uavg (fun σ : Fin a → Bool =>
          if F (colorCoupledY fr κ u σ) ≠ F (colorCoupledY fr κ u (flipCoord σ j))
          then (1 : ℝ) else 0)) ≤
        8 * (k : ℝ) / Real.sqrt (a : ℝ) := by
      intro fr κ u
      have hq := hAS (fun σ => p (colorCoupledY fr κ u σ))
        (fun R hR => walshCoeff_colorCoupledY_eq_zero p hdeg fr κ u R hR)
      have hcard : (Fintype.card (Fin a) : ℝ) = (a : ℝ) := by simp
      have havg_eq : uavg (fun j : Fin a => uavg (fun σ : Fin a → Bool =>
          if F (colorCoupledY fr κ u σ) ≠ F (colorCoupledY fr κ u (flipCoord σ j))
          then (1 : ℝ) else 0)) =
          avgSensitivity (fun σ => weakSgn (p (colorCoupledY fr κ u σ))) / (a : ℝ) := by
        simp only [avgSensitivity, F, uavg, hcard]
      rw [havg_eq]
      have hsqrt_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr haR
      have hsq : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) := Real.mul_self_sqrt haR.le
      calc
        avgSensitivity (fun σ => weakSgn (p (colorCoupledY fr κ u σ))) / (a : ℝ)
            ≤ (8 * (k : ℝ) * Real.sqrt (a : ℝ)) / (a : ℝ) :=
              div_le_div_of_nonneg_right hq haR.le
        _ = 8 * (k : ℝ) / Real.sqrt (a : ℝ) := by
              rw [div_eq_div_iff haR.ne' hsqrt_pos.ne']
              have hmul : 8 * (k : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) =
                  8 * (k : ℝ) * (a : ℝ) := by rw [mul_assoc, hsq]
              linarith
    have : Nonempty (Fin a) := ⟨⟨0, hapos⟩⟩
    calc
      ∑ fr : Fin m → Bool, frWeight μ fr *
          uavg (fun κ : Fin m → Fin a => uavg (fun u : Fin m → Bool =>
            uavg (fun j : Fin a => uavg (fun σ : Fin a → Bool =>
              if F (colorCoupledY fr κ u σ) ≠ F (colorCoupledY fr κ u (flipCoord σ j))
              then (1 : ℝ) else 0))))
          ≤ ∑ fr : Fin m → Bool, frWeight μ fr * (8 * (k : ℝ) / Real.sqrt (a : ℝ)) := by
            refine Finset.sum_le_sum fun fr _ => mul_le_mul_of_nonneg_left ?_ (hfr_nn fr)
            calc
              _ ≤ uavg (fun _ : Fin m → Fin a => uavg (fun _ : Fin m → Bool =>
                    8 * (k : ℝ) / Real.sqrt (a : ℝ))) :=
                    uavg_mono fun κ => uavg_mono fun u => hinner_AS fr κ u
              _ = 8 * (k : ℝ) / Real.sqrt (a : ℝ) := by rw [uavg_const, uavg_const]
      _ = (∑ fr : Fin m → Bool, frWeight μ fr) * (8 * (k : ℝ) / Real.sqrt (a : ℝ)) := by
            rw [← Finset.sum_mul]
      _ = 8 * (k : ℝ) / Real.sqrt (a : ℝ) := by rw [frWeight_sum_one, one_mul]
  -- Step 2: Degree tail bound from `0 ≤ ρ_i ≤ 1 - 1/a` and `(1 - 1/a)^a ≤ exp(-1)`.
  have hrho_bounds : ∀ i : Fin m, 0 ≤ freezeCorr (μ i) a ∧ freezeCorr (μ i) a ≤ 1 - 1 / (a : ℝ) := by
    intro i
    unfold freezeCorr
    have h1p_ge1 : (1 : ℝ) ≤ 1 + μ i := by linarith [hμ0 i]
    have h1p_le2 : 1 + μ i ≤ 2 := by linarith [hμ1 i]
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    constructor
    · have : 2 / ((a : ℝ) * (1 + μ i)) ≤ 1 := by
        rw [div_le_one (mul_pos haR (by linarith))]; nlinarith
      linarith
    · have : 1 / (a : ℝ) ≤ 2 / ((a : ℝ) * (1 + μ i)) := by
        rw [div_le_div_iff₀ haR (mul_pos haR (by linarith))]
        nlinarith
      linarith
  have hexp_bound : (1 - 1 / (a : ℝ)) ^ a ≤ Real.exp (-1) := by
    have h1 : 1 - 1 / (a : ℝ) ≤ Real.exp (-(1 / (a : ℝ))) := by
      have h := Real.add_one_le_exp (-(1 / (a : ℝ)))
      linarith
    have hnn : 0 ≤ 1 - 1 / (a : ℝ) := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      rw [sub_nonneg, div_le_one haR]; exact ha1
    calc
      (1 - 1 / (a : ℝ)) ^ a ≤ (Real.exp (-(1 / (a : ℝ)))) ^ a := pow_le_pow_left₀ hnn h1 a
      _ = Real.exp ((a : ℝ) * (-(1 / (a : ℝ)))) := (Real.exp_nat_mul _ a).symm
      _ = Real.exp (-1) := by congr 1; field_simp
  have h1me_pos : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at this
    linarith
  have htail :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => a ≤ S.card), c S ^ 2 ≤
        16 * (k : ℝ) / ((1 - Real.exp (-1)) * Real.sqrt (a : ℝ)) := by
    have hmul :
        (1 - Real.exp (-1)) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => a ≤ S.card), c S ^ 2 ≤
        16 * (k : ℝ) / Real.sqrt (a : ℝ) := by
      rw [Finset.mul_sum]
      calc
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => a ≤ S.card),
            (1 - Real.exp (-1)) * c S ^ 2
            ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => a ≤ S.card),
                c S ^ 2 * (1 - ∏ i ∈ S, freezeCorr (μ i) a) := by
              refine Finset.sum_le_sum fun S hS => ?_
              have hSa : a ≤ S.card := (Finset.mem_filter.mp hS).2
              have hprod_le : ∏ i ∈ S, freezeCorr (μ i) a ≤ Real.exp (-1) := by
                have hle1 : (1 - 1 / (a : ℝ)) ≤ 1 := by
                  have : 0 ≤ 1 / (a : ℝ) := by positivity
                  linarith
                have hnn : 0 ≤ 1 - 1 / (a : ℝ) := by
                  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
                  rw [sub_nonneg, div_le_one haR]; exact ha1
                have hprod_step : ∀ (T : Finset (Fin m)),
                    ∏ i ∈ T, freezeCorr (μ i) a ≤ (1 - 1 / (a : ℝ)) ^ T.card := by
                  intro T
                  induction T using Finset.induction_on with
                  | empty => simp
                  | @insert i T hi ih =>
                    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
                    exact mul_le_mul (hrho_bounds i).2 ih
                      (Finset.prod_nonneg fun j _ => (hrho_bounds j).1) hnn
                calc
                  ∏ i ∈ S, freezeCorr (μ i) a
                      ≤ (1 - 1 / (a : ℝ)) ^ S.card := hprod_step S
                  _ ≤ (1 - 1 / (a : ℝ)) ^ a := pow_le_pow_of_le_one hnn hle1 hSa
                  _ ≤ Real.exp (-1) := hexp_bound
              nlinarith [sq_nonneg (c S)]
        _ ≤ ∑ S : Finset (Fin m), c S ^ 2 * (1 - ∏ i ∈ S, freezeCorr (μ i) a) := by
              refine Finset.sum_le_univ_sum_of_nonneg fun S => ?_
              have hprod1 : ∏ i ∈ S, freezeCorr (μ i) a ≤ 1 :=
                Finset.prod_le_one₀ (fun i _ => (hrho_bounds i).1)
                  (fun i _ => (hrho_bounds i).2.trans (by linarith [div_nonneg zero_le_one haR.le]))
              exact mul_nonneg (sq_nonneg _) (by linarith)
        _ ≤ 16 * (k : ℝ) / Real.sqrt (a : ℝ) := by
              have h16 : 2 * (8 * (k : ℝ) / Real.sqrt (a : ℝ)) =
                  16 * (k : ℝ) / Real.sqrt (a : ℝ) := by ring
              linarith
    rw [le_div_iff₀ (mul_pos h1me_pos (Real.sqrt_pos.mpr haR))]
    have hsqrt_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr haR
    have hmul' := (le_div_iff₀ hsqrt_pos).mp hmul
    linarith
  exact ⟨hbound_spec, htail⟩

/-! ### Simultaneous Rank-2 Real-Part Maurey Sampling (Loop 5, "One common approximant") -/

/-- Any rank-1 real matrix `x yᵀ` has `Matrix.rank ≤ 1`. -/
lemma rank_rankOne_le_one {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → ℝ) (y : κ → ℝ) :
    (Matrix.of fun i j => x i * y j).rank ≤ 1 := by
  classical
  let M : Matrix ι κ ℝ := Matrix.of fun i j => x i * y j
  have hrange : LinearMap.range M.mulVecLin ≤ Submodule.span ℝ {x} := by
    rintro _ ⟨v, rfl⟩
    have hmul : M.mulVecLin v = (∑ j : κ, y j * v j) • x := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
  calc
    M.rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (Submodule.span ℝ ({x} : Set (ι → ℝ))) := Submodule.finrank_mono hrange
    _ ≤ 1 := by
          have h := finrank_span_le_card (R := ℝ) ({x} : Set (ι → ℝ))
          simpa using h

/-- Matrix rank of the zero matrix is `0`. -/
lemma matrix_rank_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    (0 : Matrix ι κ ℝ).rank = 0 := by
  unfold Matrix.rank
  have h0 : Matrix.mulVecLin (0 : Matrix ι κ ℝ) = 0 := by ext v i; simp
  rw [h0, LinearMap.range_zero, finrank_bot]

/-- Matrix rank subadditivity: `rank (A + B) ≤ rank A + rank B`. -/
lemma matrix_rank_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  classical
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans ?_
  exact (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq _ _)

/-- **Real part of any complex rank-1 matrix has real matrix rank at most `2` (Loop 5)**. -/
theorem rank_re_complex_rankOne_le_two {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℂ) (b : κ → ℂ) :
    (Matrix.of fun i j => (a i * b j).re).rank ≤ 2 := by
  have hsplit : (Matrix.of fun i j => (a i * b j).re) =
      (Matrix.of fun i j => (a i).re * (b j).re) +
      (Matrix.of fun i j => (-(a i).im) * (b j).im) := by
    ext i j; simp [Complex.mul_re]; ring
  rw [hsplit]
  exact (matrix_rank_add_le _ _).trans
    (Nat.add_le_add (rank_rankOne_le_one _ _) (rank_rankOne_le_one _ _))

/-- **Maurey empirical sampling lemma (Loop 5)**: for any probability mixture `g(x) = ∑ w_t f_t(x)`
with `|f_t(x)| ≤ K` and any `J ≥ 1`, there exists a `J`-tuple of indices whose empirical average
has `L²` squared error at most `K² / J`. -/
theorem maurey_empirical_sampling {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {N J : ℕ} (hJ : 0 < J) (w : Fin N → ℝ) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t : Fin N, w t = 1)
    (f : Fin N → Ω → ℝ) {K : ℝ} (hK : ∀ t x, |f t x| ≤ K) :
    let g : Ω → ℝ := fun x => ∑ t : Fin N, w t * f t x
    ∃ idx : Fin J → Fin N,
      uavg (fun x : Ω => ((∑ r : Fin J, f (idx r) x) / (J : ℝ) - g x) ^ 2) ≤ K ^ 2 / (J : ℝ) := by
  intro g
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  let W : (Fin J → Fin N) → ℝ := fun idx => ∏ r : Fin J, w (idx r)
  have hW_nn : ∀ idx, 0 ≤ W idx := fun idx => Finset.prod_nonneg fun r _ => hw0 (idx r)
  have hW_sum : ∑ idx : Fin J → Fin N, W idx = 1 := by
    unfold W
    rw [← Fintype.prod_sum (fun _ t => w t)]
    exact Finset.prod_eq_one fun _ _ => hw1
  -- Pointwise variance identity: `∑_idx W idx * ((avg_r f(idx r) x) - g x)² ≤ K² / J`.
  have hvar : ∀ x : Ω,
      ∑ idx : Fin J → Fin N, W idx * ((∑ r : Fin J, f (idx r) x) / (J : ℝ) - g x) ^ 2 ≤
        K ^ 2 / (J : ℝ) := by
    intro x
    let d : Fin N → ℝ := fun t => f t x - g x
    have hd_mean : ∑ t : Fin N, w t * d t = 0 := by
      simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, g, sub_self]
    have hrew : ∀ idx : Fin J → Fin N,
        ((∑ r : Fin J, f (idx r) x) / (J : ℝ) - g x) ^ 2 =
          (∑ r₁ : Fin J, ∑ r₂ : Fin J, d (idx r₁) * d (idx r₂)) / (J : ℝ) ^ 2 := by
      intro idx
      have h1 : (∑ r : Fin J, f (idx r) x) / (J : ℝ) - g x =
          (∑ r : Fin J, d (idx r)) / (J : ℝ) := by
        simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sub_div]
        rw [mul_div_cancel_left₀ _ hJpos.ne']
      rw [h1, div_pow, sq, Finset.sum_mul_sum]
    simp_rw [hrew, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpair : ∀ r₁ r₂ : Fin J,
        (∑ idx : Fin J → Fin N, W idx * (d (idx r₁) * d (idx r₂))) =
          if r₁ = r₂ then ∑ t : Fin N, w t * d t ^ 2 else 0 := by
      intro r₁ r₂
      by_cases h12 : r₁ = r₂
      · subst h12
        simp only [↓reduceIte]
        have hfac : ∀ idx : Fin J → Fin N,
            W idx * (d (idx r₁) * d (idx r₁)) =
              ∏ r : Fin J, if r = r₁ then w (idx r) * d (idx r) ^ 2 else w (idx r) := by
          intro idx
          unfold W
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₁),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₁)]
          have hrest : (∏ r ∈ Finset.univ.erase r₁,
              if r = r₁ then w (idx r) * d (idx r) ^ 2 else w (idx r)) =
              ∏ r ∈ Finset.univ.erase r₁, w (idx r) :=
            Finset.prod_congr rfl fun r hr => by simp [Finset.ne_of_mem_erase hr]
          rw [hrest]; simp [sq]; ring
        simp_rw [hfac]
        rw [← Fintype.prod_sum (fun r t => if r = r₁ then w t * d t ^ 2 else w t)]
        rw [Finset.prod_eq_single r₁]
        · simp
        · intro r _ hne; simp [hne, hw1]
        · intro h; exact absurd (Finset.mem_univ r₁) h
      · simp only [h12, ↓reduceIte]
        have hfac : ∀ idx : Fin J → Fin N,
            W idx * (d (idx r₁) * d (idx r₂)) =
              ∏ r : Fin J,
                if r = r₁ then w (idx r) * d (idx r)
                else if r = r₂ then w (idx r) * d (idx r)
                else w (idx r) := by
          intro idx
          unfold W
          have h1 : r₂ ∈ Finset.univ.erase r₁ := Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ r₂⟩
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₁),
            ← Finset.mul_prod_erase _ _ h1]
          conv_rhs =>
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₁),
              ← Finset.mul_prod_erase _ _ h1]
          have hrest : (∏ r ∈ (Finset.univ.erase r₁).erase r₂,
              if r = r₁ then w (idx r) * d (idx r)
              else if r = r₂ then w (idx r) * d (idx r)
              else w (idx r)) =
              ∏ r ∈ (Finset.univ.erase r₁).erase r₂, w (idx r) :=
            Finset.prod_congr rfl fun r hr => by
              have hne2 : r ≠ r₂ := Finset.ne_of_mem_erase hr
              have hne1 : r ≠ r₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
              simp [hne1, hne2]
          rw [hrest]; simp [Ne.symm h12]; ring
        simp_rw [hfac]
        rw [← Fintype.prod_sum (fun r t => if r = r₁ then w t * d t else if r = r₂ then w t * d t else w t)]
        exact Finset.prod_eq_zero (Finset.mem_univ r₁) (by simp [hd_mean])
    have hsum2 :
        (∑ r₁ : Fin J, ∑ idx : Fin J → Fin N, ∑ r₂ : Fin J, W idx * (d (idx r₁) * d (idx r₂))) =
          (J : ℝ) * ∑ t : Fin N, w t * d t ^ 2 := by
      have hcomm : ∀ r₁ : Fin J,
          (∑ idx : Fin J → Fin N, ∑ r₂ : Fin J, W idx * (d (idx r₁) * d (idx r₂))) =
            ∑ r₂ : Fin J, ∑ idx : Fin J → Fin N, W idx * (d (idx r₁) * d (idx r₂)) :=
        fun _ => Finset.sum_comm
      simp_rw [hcomm, hpair]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum2]
    have hvar_le : ∑ t : Fin N, w t * d t ^ 2 ≤ K ^ 2 := by
      have hexp : ∑ t : Fin N, w t * d t ^ 2 = (∑ t : Fin N, w t * f t x ^ 2) - g x ^ 2 := by
        simp only [d]
        have h1 : ∀ t : Fin N, w t * (f t x - g x) ^ 2 =
            w t * f t x ^ 2 - 2 * g x * (w t * f t x) + w t * g x ^ 2 := fun t => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hw1]
        change (∑ t : Fin N, w t * f t x ^ 2) - 2 * g x * g x + 1 * g x ^ 2 = _
        ring
      rw [hexp]
      have hsq_le : ∑ t : Fin N, w t * f t x ^ 2 ≤ K ^ 2 := by
        calc
          ∑ t : Fin N, w t * f t x ^ 2
              ≤ ∑ t : Fin N, w t * K ^ 2 := by
                refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hw0 t)
                have h := pow_le_pow_left₀ (abs_nonneg _) (hK t x) 2
                rwa [sq_abs] at h
          _ = (∑ t : Fin N, w t) * K ^ 2 := by rw [← Finset.sum_mul]
          _ = K ^ 2 := by rw [hw1, one_mul]
      linarith [sq_nonneg (g x)]
    calc
      ((J : ℝ) * ∑ t : Fin N, w t * d t ^ 2) / (J : ℝ) ^ 2
          = (∑ t : Fin N, w t * d t ^ 2) / (J : ℝ) := by field_simp
      _ ≤ K ^ 2 / (J : ℝ) := div_le_div_of_nonneg_right hvar_le hJpos.le
  -- Average `hvar x` over `x : Ω` and extract a witnessing `idx : Fin J → Fin N`.
  have havg_le :
      ∑ idx : Fin J → Fin N,
        W idx * uavg (fun x : Ω => ((∑ r : Fin J, f (idx r) x) / (J : ℝ) - g x) ^ 2) ≤
      K ^ 2 / (J : ℝ) := by
    have hcomm :
        (∑ idx : Fin J → Fin N,
          W idx * uavg (fun x : Ω => ((∑ r : Fin J, f (idx r) x) / (J : ℝ) - g x) ^ 2)) =
        uavg (fun x : Ω => ∑ idx : Fin J → Fin N,
          W idx * ((∑ r : Fin J, f (idx r) x) / (J : ℝ) - g x) ^ 2) := by
      rw [uavg_sum]
      refine Finset.sum_congr rfl fun idx _ => (uavg_smul _ _).symm
    rw [hcomm]
    calc
      _ ≤ uavg (fun _ : Ω => K ^ 2 / (J : ℝ)) := uavg_mono hvar
      _ = K ^ 2 / (J : ℝ) := uavg_const _
  -- Weighted pigeonhole: since `∑ W idx = 1`, `W ≥ 0`, some `idx` meets the expectation bound.
  by_contra hnone
  push Not at hnone
  have hstrict :
      K ^ 2 / (J : ℝ) <
        ∑ idx : Fin J → Fin N,
          W idx * uavg (fun x : Ω => ((∑ r : Fin J, f (idx r) x) / (J : ℝ) - g x) ^ 2) := by
    have hex_pos : ∃ idx : Fin J → Fin N, 0 < W idx := by
      by_contra hall0; push Not at hall0
      have hz : ∑ idx : Fin J → Fin N, W idx = 0 :=
        Finset.sum_eq_zero fun idx _ => le_antisymm (hall0 idx) (hW_nn idx)
      linarith
    obtain ⟨idx₀, hidx₀⟩ := hex_pos
    calc
      K ^ 2 / (J : ℝ) = ∑ idx : Fin J → Fin N, W idx * (K ^ 2 / (J : ℝ)) := by
            rw [← Finset.sum_mul, hW_sum, one_mul]
      _ < ∑ idx : Fin J → Fin N,
            W idx * uavg (fun x : Ω => ((∑ r : Fin J, f (idx r) x) / (J : ℝ) - g x) ^ 2) :=
            Finset.sum_lt_sum (fun idx _ => mul_le_mul_of_nonneg_left (hnone idx).le (hW_nn idx))
              ⟨idx₀, Finset.mem_univ idx₀, mul_lt_mul_of_pos_left (hnone idx₀) hidx₀⟩
  linarith

/-- **Loop 5 Simultaneous All-Splits Approximant Theorem ("One common approximant")**:
given ANY real function `g : (Fin n → Bool) → ℝ` with `HasAtomCost g K` (`0 < K`) and ANY sample
size `J ≥ 1`, there exists ONE SINGLE real function `B : (Fin n → Bool) → ℝ` such that:
1. `𝔼_x[(B(x) - g(x))²] ≤ K² / J`, AND
2. On **EVERY** bipartition `split : Fin n ≃ α ⊕ β` of the physical coordinates, the matrix of `B`
   has real matrix rank at most `2 * J`! -/
theorem simultaneous_all_splits_rank_approximant {n J : ℕ} (hJ : 0 < J)
    {g : (Fin n → Bool) → ℝ} {K : ℝ} (hK : 0 < K) (hg : HasAtomCost g K) :
    ∃ B : (Fin n → Bool) → ℝ,
      uavg (fun x : Fin n → Bool => (B x - g x) ^ 2) ≤ K ^ 2 / (J : ℝ) ∧
      ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
        (split : Fin n ≃ α ⊕ β),
        (Matrix.of fun (xL : α → Bool) (xR : β → Bool) =>
          B (fun j => Sum.elim xL xR (split j))).rank ≤ 2 * J := by
  rcases hg with ⟨N, c, a, ha, hc, hrepr⟩
  by_cases hsum0 : (∑ t : Fin N, ‖c t‖) = 0
  · -- Degenerate case: every `c t = 0`, so `g ≡ 0` and `B ≡ 0` has rank `0 ≤ 2 * J`.
    have hc0 : ∀ t : Fin N, c t = 0 := fun t => by
      have hle : ‖c t‖ ≤ ∑ s : Fin N, ‖c s‖ :=
        Finset.single_le_sum (f := fun s => ‖c s‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ t)
      exact norm_eq_zero.mp (le_antisymm (hsum0 ▸ hle) (norm_nonneg _))
    have hg0 : ∀ x, g x = 0 := fun x => by
      have h := hrepr x
      simp [hc0] at h
      exact h
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp only [hg0, sub_zero, zero_pow (by norm_num : 2 ≠ 0), uavg_const]
      positivity
    · intro α β _ _ _ _ split
      have hM0 : (Matrix.of fun (_ : α → Bool) (_ : β → Bool) => (0 : ℝ)) = 0 := by ext i j; rfl
      rw [hM0, matrix_rank_zero]
      omega
  · set S : ℝ := ∑ t : Fin N, ‖c t‖
    have hSpos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Ne.symm hsum0)
    -- Define probability weights `w t = ‖c t‖ / S` and scaled real-part atoms `f t x`.
    let w : Fin N → ℝ := fun t => ‖c t‖ / S
    let f : Fin N → (Fin n → Bool) → ℝ := fun t x =>
      if ‖c t‖ = 0 then 0
      else S * ((c t / (‖c t‖ : ℂ)) * ∏ j : Fin n, a t j (x j)).re
    have hw0 : ∀ t, 0 ≤ w t := fun t => div_nonneg (norm_nonneg _) hSpos.le
    have hw1 : ∑ t : Fin N, w t = 1 := by
      simp only [w, ← Finset.sum_div]; exact div_self hSpos.ne'
    have hf_bound : ∀ t x, |f t x| ≤ K := by
      intro t x
      unfold f
      split_ifs with h0
      · simp [hK.le]
      · have hnorm_unit : ‖c t / (‖c t‖ : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
            div_self h0]
        have hnorm_prod : ‖∏ j : Fin n, a t j (x j)‖ ≤ 1 := by
          rw [norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => ha t j _)
        have hre_le : |((c t / (‖c t‖ : ℂ)) * ∏ j : Fin n, a t j (x j)).re| ≤ 1 := by
          calc
            |((c t / (‖c t‖ : ℂ)) * ∏ j : Fin n, a t j (x j)).re|
                ≤ ‖(c t / (‖c t‖ : ℂ)) * ∏ j : Fin n, a t j (x j)‖ := Complex.abs_re_le_norm _
            _ = ‖c t / (‖c t‖ : ℂ)‖ * ‖∏ j : Fin n, a t j (x j)‖ := norm_mul _ _
            _ ≤ 1 * 1 := by rw [hnorm_unit]; linarith
            _ = 1 := one_mul 1
        rw [abs_mul, abs_of_pos hSpos]
        calc
          S * |((c t / (‖c t‖ : ℂ)) * ∏ j : Fin n, a t j (x j)).re|
              ≤ S * 1 := mul_le_mul_of_nonneg_left hre_le hSpos.le
          _ = S := mul_one S
          _ ≤ K := hc
    have hg_mix : ∀ x : Fin n → Bool, g x = ∑ t : Fin N, w t * f t x := by
      intro x
      have hre : g x = ((g x : ℂ)).re := rfl
      rw [hre, hrepr x, Complex.re_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h0 : ‖c t‖ = 0
      · have hc0 : c t = 0 := norm_eq_zero.mp h0
        simp [hc0, w, f]
      · simp only [w, f, h0, ↓reduceIte]
        have hctC : (‖c t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
        have heq : c t * ∏ j : Fin n, a t j (x j) =
            (‖c t‖ : ℂ) * ((c t / (‖c t‖ : ℂ)) * ∏ j : Fin n, a t j (x j)) := by
          field_simp
        rw [heq, Complex.re_ofReal_mul]
        field_simp
    obtain ⟨idx, hidx⟩ := maurey_empirical_sampling hJ w hw0 hw1 f hf_bound
    refine ⟨fun x => (∑ r : Fin J, f (idx r) x) / (J : ℝ), ?_, ?_⟩
    · convert hidx using 1
      congr 1; ext x; rw [hg_mix x]
    · -- On ANY split, each sampled atom has real rank `≤ 2`, so the average of `J` has rank `≤ 2 * J`.
      intro α β _ _ _ _ split
      let piece : Fin J → Matrix (α → Bool) (β → Bool) ℝ := fun r =>
        Matrix.of fun xL xR => f (idx r) (fun j => Sum.elim xL xR (split j)) / (J : ℝ)
      have hMsum :
          (Matrix.of fun (xL : α → Bool) (xR : β → Bool) =>
            (∑ r : Fin J, f (idx r) (fun j => Sum.elim xL xR (split j))) / (J : ℝ)) =
          ∑ r : Fin J, piece r := by
        ext xL xR; simp [piece, Finset.sum_div]
      rw [hMsum]
      -- Each `piece r` has rank `≤ 2` by `rank_re_complex_rankOne_le_two`.
      have hpiece_rank : ∀ r : Fin J, (piece r).rank ≤ 2 := by
        intro r
        let t := idx r
        by_cases h0 : ‖c t‖ = 0
        · have hz : piece r = 0 := by ext xL xR; simp [piece, f, t, h0]
          rw [hz, matrix_rank_zero]; omega
        · let aL : (α → Bool) → ℂ := fun xL =>
            ((S / (J : ℝ) : ℝ) : ℂ) * (c t / (‖c t‖ : ℂ)) *
              ∏ i : α, a t (split.symm (Sum.inl i)) (xL i)
          let bR : (β → Bool) → ℂ := fun xR =>
            ∏ j : β, a t (split.symm (Sum.inr j)) (xR j)
          have heq : piece r = Matrix.of fun xL xR => (aL xL * bR xR).re := by
            ext xL xR
            simp only [piece, Matrix.of_apply, f, t, h0, ↓reduceIte]
            have hprod :
                (∏ j : Fin n, a t j (Sum.elim xL xR (split j))) =
                  (∏ i : α, a t (split.symm (Sum.inl i)) (xL i)) *
                  (∏ j : β, a t (split.symm (Sum.inr j)) (xR j)) := by
              rw [Fintype.prod_equiv split
                (fun j => a t j (Sum.elim xL xR (split j)))
                (fun q => a t (split.symm q) (Sum.elim xL xR q))
                (fun j => by simp)]
              rw [Fintype.prod_sum_type]
              rfl
            rw [hprod]
            have hC : aL xL * bR xR =
                ((S / (J : ℝ) : ℝ) : ℂ) *
                  ((c t / (‖c t‖ : ℂ)) *
                    ((∏ i : α, a t (split.symm (Sum.inl i)) (xL i)) *
                     (∏ j : β, a t (split.symm (Sum.inr j)) (xR j)))) := by
              simp only [aL, bR]; ring
            rw [hC, Complex.re_ofReal_mul]
            ring
          rw [heq]
          exact rank_re_complex_rankOne_le_two aL bR
      -- Sum of `J` matrices of rank `≤ 2` has rank `≤ 2 * J`.
      have hsum_rank : ∀ (s : Finset (Fin J)),
          (∑ r ∈ s, piece r).rank ≤ ∑ _r ∈ s, 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert r s hr ih =>
          rw [Finset.sum_insert hr, Finset.sum_insert hr]
          exact (matrix_rank_add_le _ _).trans (Nat.add_le_add (hpiece_rank r) ih)
      simpa [mul_comm] using hsum_rank Finset.univ

end BiasedCouplingAndRank

end RhoFloor.Round67L.Lane66W
