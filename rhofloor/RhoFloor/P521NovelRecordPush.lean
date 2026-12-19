module

public import RhoFloor.P521SharpMCAndB2GateElimFloor

/-!
# Shield 41 — Novel Record Push on Literal `NIST P-521` (`1,054 ≤ MC, B₂ NL` Strictly Beyond Boyar–Find, `1,065 / 1,050 / 535 ≤ BoolCircuit.size` via Vector-Drop Markov, & Degree-2 Lyapunov Riesz–Weil Curve `MC` Records `48 / 46 / 44 / 46 / 37 / 87`)

This module establishes brand-new, strictly-record-beating, zero-hypothesis, unconditional
arbitrary-depth circuit lower bounds on literal `NIST P-521` (`p = 2^521 - 1`,
`y² = x³ - 3x + b₅₂₁`) across all three complexity frontiers:

1. **Section 1 — Strictly Beyond Boyar–Find (`1,053 → 1,054 ≤ MC, B₂ NL, BoolCircuit binaryGateCount`)
   on Literal `NIST P-521` Modular Multiplication (`ValidP521Pair`, `p521MulBits`):**
   * Proves elementary Gauss's Lemma on the `520`-bit half-interval `x < 2^520` mod `2^521 - 1`,
     showing `∑_{x < 2^520} bit_b((x · y) mod p) = [¬ IsSquare (y : ZMod p)]` identically for EVERY
     output bit `b ∈ Fin 521`.
   * Certifies `¬ IsSquare ((32767! : ℕ) : ZMod p)` via a single 521-bit squaring witness
     `w₁₅² ≡ -(32767!) (mod p)` (using `p ≡ 3 (mod 4)`), proving that the `535`-dim face
     `G = (x < 2^520, y < 2^15) ⊆ ValidP521Pair` has exact parity row `allOnes`.
   * Combines `G` with a 521-fold bi-rotated Plücker 6-tuple family `a_s ∪ {x_s, x_{s+519}, y_0, y_15}`
     reusing Track 38's `D = 534` full-span witness `p521_k15_faces_full_span`: any nonzero `c`
     orthogonal to `G` forces `val(0, 1) = 0` and `u_{s+1} = u_s · u_{s+2}` across the 521-cycle,
     yielding a contradiction via `mc_ge_add_sub_one_of_plucker_obstruction` and lifting literal
     `NIST P-521` modular multiplication from `1,053` to **`1,054`** (`MC`, full-`B₂ NL`, and
     De Morgan `BoolCircuit` binary gates)!
2. **Section 2 — Multi-Output Vector-Drop Markov Theorem & Universal-Max De Morgan `BoolCircuit` Sizes:**
   * Proves Markov's 1957 inversion-complexity theorem for multi-output `Cslib` De Morgan circuits:
     `countVecDrops (evalBool C) xs + 1 ≤ 2 ^ (notGateCount C)`.
   * **Canonical `MulMod` (`ValidP521Pair`, `p521MulBits`):** Closed-form `1,038`-step interleaved
     monotone chain `(2^((t+1)/2 + 1) - 1, 2^(t/2 + 1) - 1)` achieves **`1,037` vector drops**
     (`> 2^10`) ⇒ **`11 ≤ notGateCount C`** (the universal maximum for `1,042`-bit functions!) and
     **`1,054 + 11 = 1,065 ≤ C.size`** (beating Shield 36's `1,062` by `+3`).
   * **Modular Addition (`p521AddModPBool`):** Closed-form `520`-step chain `(2^t - 1, 1)` drops bit
     `t` at EVERY step (`520` vector drops `> 2^9`) ⇒ **`10 ≤ notGateCount C`** and
     **`1,040 + 10 = 1,050 ≤ C.size`** (beating Shield 33's `1,040` by `+10`).
   * **Unary `521 → 521` Modular Squaring (`p521SquareModPBool`):** Closed-form `521`-step chain
     `x_t = 2^t - 1` achieves **`519` vector drops** (`> 2^9`) ⇒ **`10 ≤ notGateCount C`** (the
     universal maximum for `521`-bit functions!) and **`525 + 10 = 535 ≤ C.size`** (beating Shield
     36's `533` by `+2`).
3. **Section 3 — Degree-2 Lyapunov Riesz–Weil Transfer (`w₂(θ) = 1 + (7/20)|sin(πθ)| - (7/200)sin²(πθ)`,
   `λ = 66141/50000 = 1.32282`, `q = 3` Base Grid) Smashing Every `Track 33` `NIST P-521` Record:**
   * Tightens the `walshRieszSum` `L¹` constant on `520` bits by `2.33×` (`p521C: 23.97 → 10.285`),
     upgrading EVERY zero-hypothesis `Track 33` `NIST P-521` elliptic-curve & protocol record:
     - `isValidP521X`: **`48 ≤ MC`** (was `46`, `+2`!) and **`MAJ ∘ XOR > 1.459 × 10^{14} > 2^{47.05}`** (was `2^{45.83}`);
     - Taproot symmetric ECDLP: **`46 ≤ MC`** (was `44`, `+2`!);
     - BIP-340 even-`y` `lift_x`: **`44 ≤ MC`** (was `43`, `+1`!);
     - Scalar multiplication `k ↦ x_0(kG)` & `x_{520}(kG)`: **`46 ≤ MC`** (was `45`, `+1`!);
     - Scalar multiplication EVERY bit `j < 521`: **`37 ≤ MC`** (was `36`, `+1`!);
     - Truncated 84-bit scalar multiplication `p521SmulLow84`: **`87 ≤ MC` & `87 ≤ B₂ NL`** (was `84` on `p521SmulLow81`, `+3`!).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 522
set_option maxRecDepth 2000

namespace RhoFloor.P521NovelRecordPush

open scoped BigOperators
open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521Beyond521MCFloor
open RhoFloor.P521SharpMCAndB2GateElimFloor
open RhoFloor.Frontier
open RhoFloor.Frontier.Track21 (affPointX affPointY)
open RhoFloor.Frontier.Track38
open RhoFloor.Frontier.Track33

/-! ## Section 1: Strictly Beyond Boyar–Find (`1,054 ≤ MC, B₂ NL, BoolCircuit binaryGateCount`) on Literal `NIST P-521` `MulMod` -/

section Section1BeyondBF1054

private lemma two_pow_pos_521 (n : ℕ) : 0 < (2 : ℕ) ^ n := pow_pos (by norm_num) n

private lemma p521Mod_eq_p521_p' : p521Mod = p521_p := by
  rw [p521Mod_eq]; unfold p521_p; rfl

private lemma p521_p_mod_4 : p521_p % 4 = 3 := by unfold p521_p; decide +kernel

private lemma two_lt_p521_p : 2 < p521_p := by unfold p521_p; decide +kernel

private lemma two_ne_zero_p521 : (2 : ZMod p521_p) ≠ 0 := by
  intro h0
  have h1 : ((2 : ℕ) : ZMod p521_p) = 0 := by simpa using h0
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt two_lt_p521_p, ZMod.val_zero] at hv; omega

private lemma p521_neg_one_not_isSquare' : ¬ IsSquare (-1 : ZMod p521_p) := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  exact ZMod.exists_sq_eq_neg_one_iff.not.mpr (by rw [p521_p_mod_4]; omega)

private lemma two_isSquare_p521 : IsSquare (2 : ZMod p521_p) := by
  refine ⟨((2 : ZMod p521_p) ^ 261), ?_⟩
  have h521 : (2 : ZMod p521_p) ^ 521 = 1 := by
    have h0 : ((2 ^ 521 - 1 : ℕ) : ZMod p521_p) = 0 := by
      change (p521_p : ZMod p521_p) = 0; exact ZMod.natCast_self p521_p
    have h1 : 1 ≤ (2 : ℕ) ^ 521 := two_pow_pos_521 521
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    linear_combination h0
  calc (2 : ZMod p521_p) = 2 * (2 : ZMod p521_p) ^ 521 := by rw [h521, mul_one]
    _ = (2 : ZMod p521_p) ^ (521 + 1) := (pow_succ' _ 521).symm
    _ = (2 : ZMod p521_p) ^ (261 + 261) := rfl
    _ = (2 : ZMod p521_p) ^ 261 * (2 : ZMod p521_p) ^ 261 := pow_add _ 261 261

private lemma isSquare_mul_two_pow_iff (a : ZMod p521_p) (e : ℕ) :
    IsSquare (a * (2 : ZMod p521_p) ^ e) ↔ IsSquare a := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  have h2e : IsSquare ((2 : ZMod p521_p) ^ e) := two_isSquare_p521.pow e
  have h2e_ne : (2 : ZMod p521_p) ^ e ≠ 0 := pow_ne_zero e two_ne_zero_p521
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu⟩ := h2e
    have hu_ne : u ≠ 0 := fun h => h2e_ne (by rw [hu, h, mul_zero])
    refine ⟨w / u, ?_⟩
    field_simp [hu_ne]
    rw [sq, sq, ← hu, hw]
  · exact fun ha => ha.mul h2e

private lemma isSquare_iff_pow_half_p521 {a : ZMod p521_p} (ha : a ≠ 0) :
    IsSquare a ↔ a ^ (2 ^ 520 - 1) = 1 := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  have hhalf : p521_p / 2 = 2 ^ 520 - 1 := by unfold p521_p; decide +kernel
  rw [← hhalf]
  exact ZMod.euler_criterion (p := p521_p) ha

private lemma pow_half_eq_one_or_neg_one {a : ZMod p521_p} (ha : a ≠ 0) :
    a ^ (2 ^ 520 - 1) = 1 ∨ a ^ (2 ^ 520 - 1) = -1 := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  have hsq : (a ^ (2 ^ 520 - 1)) ^ 2 = 1 := by
    rw [← pow_mul, show (2 ^ 520 - 1) * 2 = p521_p - 1 by unfold p521_p; decide +kernel]
    exact ZMod.pow_card_sub_one_eq_one ha
  have hfac : (a ^ (2 ^ 520 - 1) - 1) * (a ^ (2 ^ 520 - 1) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; linear_combination h1
  · right; linear_combination h2

private lemma neg_one_ne_one_p521 : (-1 : ZMod p521_p) ≠ 1 := by
  intro h; apply two_ne_zero_p521; linear_combination -h

private lemma two_pow_521_eq_2_mul' : (2 : ℕ) ^ 521 = 2 * 2 ^ 520 := by
  rw [show (521 : ℕ) = 520 + 1 by rfl, pow_succ, mul_comm]

private lemma two_pow_520_lt_p521Mod : (2 : ℕ) ^ 520 < p521Mod := by
  rw [p521Mod_eq]
  have h1 := two_pow_521_eq_2_mul'
  have h2 : 2 ≤ (2 : ℕ) ^ 520 := by
    have := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (by norm_num : 1 ≤ 520)
    rwa [pow_one] at this
  omega

/-- **Elementary Gauss's Lemma on the Half-Interval `x < 2^520` for `NIST P-521` (`b = 520`):**
For every `1 ≤ y < 2^521 - 1`, the parity of bit `520` of `(x * y) mod (2^521 - 1)` summed over
`x ∈ [0, 2^520)` equals `0` iff `y` is a quadratic residue mod `p521_p`, and `1` otherwise. -/
theorem p521_gauss_lemma_bit520 {y : ℕ} (hy0 : 1 ≤ y) (hylt : y < p521Mod) :
    (∑ x ∈ Finset.range (2 ^ 520), bitZ2 ((x * y) % p521Mod) 520) =
      if IsSquare (y : ZMod p521_p) then 0 else 1 := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  have hp_eq : p521Mod = p521_p := p521Mod_eq_p521_p'
  have hp_def : p521_p = 2 ^ 521 - 1 := rfl
  have h2_521 : 2 ^ 521 = 2 * 2 ^ 520 := two_pow_521_eq_2_mul'
  have h2_520_pos : 1 ≤ (2 : ℕ) ^ 520 := two_pow_pos_521 520
  have hy_lt_p : y < p521_p := by omega
  have hy_ne0 : (y : ZMod p521_p) ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hy_lt_p, ZMod.val_zero] at this; omega
  set H : Finset ℕ := Finset.Icc 1 (2 ^ 520 - 1)
  have hcardH : H.card = 2 ^ 520 - 1 := by simp [H]
  have hdrop0 : (∑ x ∈ Finset.range (2 ^ 520), bitZ2 ((x * y) % p521Mod) 520) =
      ∑ x ∈ H, bitZ2 ((x * y) % p521_p) 520 := by
    have hsp : Finset.range (2 ^ 520) = insert 0 H := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, H, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp [H]), zero_mul, Nat.zero_mod, bitZ2_zero, zero_add, hp_eq]
  rw [hdrop0]
  let r : ℕ → ℕ := fun x => (x * y) % p521_p
  let absR : ℕ → ℕ := fun x => if r x < 2 ^ 520 then r x else p521_p - r x
  let sgn : ℕ → ZMod p521_p := fun x => if r x < 2 ^ 520 then 1 else -1
  have hr_pos : ∀ x ∈ H, 1 ≤ r x ∧ r x < p521_p := by
    intro x hx
    simp only [H, Finset.mem_Icc] at hx
    have hlt : r x < p521_p := Nat.mod_lt _ p521_p_prime.pos
    have hne : r x ≠ 0 := by
      intro h0
      have hdvd : p521_p ∣ x * y := Nat.dvd_of_mod_eq_zero h0
      rcases p521_p_prime.dvd_mul.mp hdvd with hdx | hdy
      · have hle := Nat.le_of_dvd (by omega) hdx; omega
      · have hle := Nat.le_of_dvd (by omega) hdy; omega
    exact ⟨by omega, hlt⟩
  have habsR_mem : ∀ x ∈ H, absR x ∈ H := by
    intro x hx
    obtain ⟨h1, h2⟩ := hr_pos x hx
    simp only [H, Finset.mem_Icc, absR]
    split_ifs with hlt <;> omega
  have hr_eq : ∀ x ∈ H, ((x : ZMod p521_p) * (y : ZMod p521_p)) = sgn x * (absR x : ZMod p521_p) := by
    intro x hx
    obtain ⟨_, h2⟩ := hr_pos x hx
    have hmod : ((x : ZMod p521_p) * (y : ZMod p521_p)) = (r x : ZMod p521_p) := by
      dsimp only [r]; rw [ZMod.natCast_mod, Nat.cast_mul]
    rw [hmod]
    dsimp only [sgn, absR]
    split_ifs with hlt
    · ring
    · rw [Nat.cast_sub (le_of_lt h2), ZMod.natCast_self]; ring
  have habsR_inj : Set.InjOn absR H := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 := hr_eq x₁ hx₁
    have h2 := hr_eq x₂ hx₂
    rw [heq] at h1
    have hx1_mem : 1 ≤ x₁ ∧ x₁ ≤ 2 ^ 520 - 1 := Finset.mem_Icc.mp hx₁
    have hx2_mem : 1 ≤ x₂ ∧ x₂ ≤ 2 ^ 520 - 1 := Finset.mem_Icc.mp hx₂
    have hx1_b : 1 ≤ x₁ ∧ x₁ < 2 ^ 520 := ⟨hx1_mem.1, by omega⟩
    have hx2_b : 1 ≤ x₂ ∧ x₂ < 2 ^ 520 := ⟨hx2_mem.1, by omega⟩
    have hpm : (x₁ : ZMod p521_p) = (x₂ : ZMod p521_p) ∨ (x₁ : ZMod p521_p) = -(x₂ : ZMod p521_p) := by
      dsimp only [sgn] at h1 h2
      split_ifs at h1 h2
      · left; exact mul_right_cancel₀ hy_ne0 (by linear_combination h1 - h2)
      · right; exact mul_right_cancel₀ hy_ne0 (by linear_combination h1 + h2)
      · right; exact mul_right_cancel₀ hy_ne0 (by linear_combination h1 + h2)
      · left; exact mul_right_cancel₀ hy_ne0 (by linear_combination h1 - h2)
    rcases hpm with hEq | hNeg
    · have hv := congrArg ZMod.val hEq
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    · exfalso
      have hsum0 : ((x₁ + x₂ : ℕ) : ZMod p521_p) = 0 := by rw [Nat.cast_add]; linear_combination hNeg
      have hlt_sum : x₁ + x₂ < p521_p := by omega
      have hv := congrArg ZMod.val hsum0
      rw [ZMod.val_natCast_of_lt hlt_sum, ZMod.val_zero] at hv; omega
  have habsR_bij : Finset.image absR H = H :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr habsR_mem)
      (by rw [Finset.card_image_of_injOn habsR_inj])
  have hprod_eq : (∏ x ∈ H, (x : ZMod p521_p)) * (y : ZMod p521_p) ^ (2 ^ 520 - 1) =
      (∏ x ∈ H, sgn x) * (∏ x ∈ H, (x : ZMod p521_p)) := by
    have hL : (∏ x ∈ H, ((x : ZMod p521_p) * (y : ZMod p521_p))) =
        (∏ x ∈ H, (x : ZMod p521_p)) * (y : ZMod p521_p) ^ (2 ^ 520 - 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcardH]
    have hR : (∏ x ∈ H, (sgn x * (absR x : ZMod p521_p))) =
        (∏ x ∈ H, sgn x) * (∏ x ∈ H, (x : ZMod p521_p)) := by
      rw [Finset.prod_mul_distrib]
      refine congrArg ((∏ x ∈ H, sgn x) * ·) ?_
      have himg := Finset.prod_image (f := fun n : ℕ => (n : ZMod p521_p)) (s := H) (g := absR)
        (fun a ha b hb h => habsR_inj ha hb h)
      rw [habsR_bij] at himg
      exact himg.symm
    rw [← hL, ← hR]
    exact Finset.prod_congr rfl fun x hx => hr_eq x hx
  have hprod_ne0 : (∏ x ∈ H, (x : ZMod p521_p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro x hx
    have hx_mem : 1 ≤ x ∧ x ≤ 2 ^ 520 - 1 := Finset.mem_Icc.mp hx
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  have heuler : (y : ZMod p521_p) ^ (2 ^ 520 - 1) = ∏ x ∈ H, sgn x :=
    mul_left_cancel₀ hprod_ne0 (by linear_combination hprod_eq)
  set μ : ℕ := (H.filter fun x => ¬ r x < 2 ^ 520).card
  have hsgn_prod : (∏ x ∈ H, sgn x) = (-1 : ZMod p521_p) ^ μ := by
    rw [← Finset.prod_filter_mul_prod_filter_not H (fun x => r x < 2 ^ 520)]
    have h1 : ∏ x ∈ H.filter (fun x => r x < 2 ^ 520), sgn x = 1 :=
      Finset.prod_eq_one fun x hx => by
        have hlt : r x < 2 ^ 520 := (Finset.mem_filter.mp hx).2
        simp only [sgn, hlt, ↓reduceIte]
    have h2 : ∏ x ∈ H.filter (fun x => ¬ r x < 2 ^ 520), sgn x = (-1 : ZMod p521_p) ^ μ := by
      have : ∀ x ∈ H.filter (fun x => ¬ r x < 2 ^ 520), sgn x = -1 := fun x hx => by
        have hnlt : ¬ r x < 2 ^ 520 := (Finset.mem_filter.mp hx).2
        simp only [sgn, hnlt, ↓reduceIte]
      rw [Finset.prod_congr rfl this, Finset.prod_const]
    rw [h1, one_mul, h2]
  have hbit_eq : ∀ x ∈ H, bitZ2 (r x) 520 = if r x < 2 ^ 520 then 0 else 1 := by
    intro x hx
    obtain ⟨_, h2⟩ := hr_pos x hx
    rw [bitZ2_eq_div]
    split_ifs with hlt
    · rw [Nat.div_eq_of_lt hlt]; rfl
    · have hq : r x / 2 ^ 520 = 1 := by
        have h1 : 1 ≤ r x / 2 ^ 520 := (Nat.le_div_iff_mul_le (two_pow_pos_521 520)).mpr (by omega)
        have hlt2 : r x / 2 ^ 520 < 2 := (Nat.div_lt_iff_lt_mul (two_pow_pos_521 520)).mpr (by omega)
        omega
      rw [hq]; rfl
  have hsum_mu : (∑ x ∈ H, bitZ2 (r x) 520) = (μ : ZMod 2) := by
    rw [Finset.sum_congr rfl hbit_eq]
    have h1 : (∑ x ∈ H, if r x < 2 ^ 520 then (0 : ZMod 2) else 1) =
        ∑ x ∈ H.filter (fun x => ¬ r x < 2 ^ 520), (1 : ZMod 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not H (fun x => r x < 2 ^ 520)]
      have hz : ∑ x ∈ H.filter (fun x => r x < 2 ^ 520), (if r x < 2 ^ 520 then (0 : ZMod 2) else 1) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hlt : r x < 2 ^ 520 := (Finset.mem_filter.mp hx).2
          simp only [hlt, ↓reduceIte]
      rw [hz, zero_add]
      exact Finset.sum_congr rfl fun x hx => by
        have hnlt : ¬ r x < 2 ^ 520 := (Finset.mem_filter.mp hx).2
        simp only [hnlt, ↓reduceIte]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_mu]
  rw [hsgn_prod] at heuler
  simp only [isSquare_iff_pow_half_p521 hy_ne0, heuler]
  rcases Nat.even_or_odd μ with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hpow : (-1 : ZMod p521_p) ^ μ = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
    have hmu0 : (μ : ZMod 2) = 0 := by
      rw [hk, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    simp [hpow, hmu0]
  · have hpow : (-1 : ZMod p521_p) ^ μ = -1 := by rw [hk, pow_succ, pow_mul]; norm_num
    have hmu1 : (μ : ZMod 2) = 1 := by
      rw [hk, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, zero_add]; rfl
    simp [hpow, neg_one_ne_one_p521, hmu1]

/-- **All-Bit Gauss's Lemma on `x < 2^520` for `NIST P-521`:**
For EVERY `1 ≤ y < p521Mod` and EVERY bit `b : Fin 521`, the `520`-bit sum is IDENTICAL
across all `521` output bits and equals `[¬ IsSquare (y : ZMod p521_p)]`! -/
theorem p521_gauss_lemma_all_bits {y : ℕ} (hy0 : 1 ≤ y) (hylt : y < p521Mod) (b : Fin 521) :
    (∑ x ∈ Finset.range (2 ^ 520), bitZ2 ((x * y) % p521Mod) b.1) =
      if IsSquare (y : ZMod p521_p) then 0 else 1 := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  have hp_eq : p521Mod = p521_p := p521Mod_eq_p521_p'
  set e : ℕ := (520 + 521 - b.1) % 521
  have he : e < 521 := Nat.mod_lt _ (by omega)
  have hrot_idx : (520 + 521 - e) % 521 = b.1 := by
    have hb := b.isLt
    dsimp only [e]
    by_cases h0 : b.1 = 520
    · rw [h0]
    · have h1 : (520 + 521 - b.1) % 521 = 520 - b.1 := by
        rw [show 520 + 521 - b.1 = (520 - b.1) + 521 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show 520 + 521 - (520 - b.1) = b.1 + 521 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hb]
  set y' : ℕ := (y * 2 ^ e) % p521Mod
  have hy'_lt : y' < p521Mod := Nat.mod_lt _ p521Mod_pos
  have hy'_pos : 1 ≤ y' := by
    by_contra h0
    have hz : y' = 0 := by omega
    have hmod0 : (y * 2 ^ e) % p521_p = 0 := by rw [← hp_eq]; exact hz
    have hcast : ((y * 2 ^ e : ℕ) : ZMod p521_p) = 0 := by
      rw [← ZMod.natCast_mod, hmod0]; rfl
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    have hy_ne : (y : ZMod p521_p) ≠ 0 := by
      intro h; have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
    exact mul_ne_zero hy_ne (pow_ne_zero e two_ne_zero_p521) hcast
  have hsum_eq : (∑ x ∈ Finset.range (2 ^ 520), bitZ2 ((x * y) % p521Mod) b.1) =
      ∑ x ∈ Finset.range (2 ^ 520), bitZ2 ((x * y') % p521Mod) 520 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := bitZ2_mul_two_pow_mod_p521 (a := x * y) (e := e) (b := 520) he (by omega)
    rw [hrot_idx] at h1
    rw [← h1]
    congr 1
    dsimp only [y']
    rw [Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
  rw [hsum_eq, p521_gauss_lemma_bit520 hy'_pos hy'_lt]
  have hsq_iff : IsSquare (y' : ZMod p521_p) ↔ IsSquare (y : ZMod p521_p) := by
    have hy'_cast : (y' : ZMod p521_p) = (y : ZMod p521_p) * (2 : ZMod p521_p) ^ e := by
      dsimp only [y']; rw [hp_eq, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hy'_cast]
    exact isSquare_mul_two_pow_iff _ e
  simp only [hsq_iff]

/-- Additive QNR parity indicator `0` (square) / `1` (non-square) on nonzero elements of `ZMod p521_p`. -/
private noncomputable def qnrBit521 (a : ZMod p521_p) : ZMod 2 :=
  if IsSquare a then 0 else 1

private lemma qnrBit521_mul {a b : ZMod p521_p} (ha : a ≠ 0) (hb : b ≠ 0) :
    qnrBit521 (a * b) = qnrBit521 a + qnrBit521 b := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  unfold qnrBit521
  rcases pow_half_eq_one_or_neg_one ha with ha1 | ha2 <;>
    rcases pow_half_eq_one_or_neg_one hb with hb1 | hb2
  · have h1 : IsSquare a := (isSquare_iff_pow_half_p521 ha).mpr ha1
    have h2 : IsSquare b := (isSquare_iff_pow_half_p521 hb).mpr hb1
    have h3 : IsSquare (a * b) := (isSquare_iff_pow_half_p521 hab).mpr (by rw [mul_pow, ha1, hb1, mul_one])
    simp only [h1, h2, h3, ↓reduceIte, add_zero]
  · have h1 : IsSquare a := (isSquare_iff_pow_half_p521 ha).mpr ha1
    have h2 : ¬ IsSquare b := by rw [isSquare_iff_pow_half_p521 hb, hb2]; exact neg_one_ne_one_p521
    have h3 : ¬ IsSquare (a * b) := by
      rw [isSquare_iff_pow_half_p521 hab, mul_pow, ha1, hb2, one_mul]; exact neg_one_ne_one_p521
    simp only [h1, h2, h3, ↓reduceIte, zero_add]
  · have h1 : ¬ IsSquare a := by rw [isSquare_iff_pow_half_p521 ha, ha2]; exact neg_one_ne_one_p521
    have h2 : IsSquare b := (isSquare_iff_pow_half_p521 hb).mpr hb1
    have h3 : ¬ IsSquare (a * b) := by
      rw [isSquare_iff_pow_half_p521 hab, mul_pow, ha2, hb1, mul_one]; exact neg_one_ne_one_p521
    simp only [h1, h2, h3, ↓reduceIte, add_zero]
  · have h1 : ¬ IsSquare a := by rw [isSquare_iff_pow_half_p521 ha, ha2]; exact neg_one_ne_one_p521
    have h2 : ¬ IsSquare b := by rw [isSquare_iff_pow_half_p521 hb, hb2]; exact neg_one_ne_one_p521
    have h3 : IsSquare (a * b) := (isSquare_iff_pow_half_p521 hab).mpr (by rw [mul_pow, ha2, hb2]; ring)
    simp only [h1, h2, h3, ↓reduceIte]; decide

private lemma qnrBit521_prod {ι : Type*} (s : Finset ι) (f : ι → ZMod p521_p)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    qnrBit521 (∏ i ∈ s, f i) = ∑ i ∈ s, qnrBit521 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, qnrBit521, IsSquare.one, ↓reduceIte]
  | @insert a t hat ih =>
      have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
      have ht : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hpt : (∏ i ∈ t, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr ht
      rw [Finset.prod_insert hat, Finset.sum_insert hat, qnrBit521_mul ha hpt, ih ht]

/-- Fast binary-splitting product tree computing `(∏_{j < 2^d} max 1 (lo + j)) % p521Mod`. -/
def prodTreeMod521 : ℕ → ℕ → ℕ
  | 0, lo => (if lo == 0 then 1 else lo) % p521Mod
  | d + 1, lo => (prodTreeMod521 d lo * prodTreeMod521 d (lo + 2 ^ d)) % p521Mod

private lemma prodTreeMod521_cast : ∀ (d lo : ℕ),
    (prodTreeMod521 d lo : ZMod p521_p) =
      ∏ j ∈ Finset.range (2 ^ d), ((if lo + j = 0 then 1 else lo + j : ℕ) : ZMod p521_p)
  | 0, lo => by
      simp only [prodTreeMod521, pow_zero, Finset.range_one, Finset.prod_singleton, add_zero,
        p521Mod_eq_p521_p', ZMod.natCast_mod]
      cases lo <;> rfl
  | d + 1, lo => by
      simp only [prodTreeMod521, p521Mod_eq_p521_p', ZMod.natCast_mod, Nat.cast_mul]
      rw [prodTreeMod521_cast d lo, prodTreeMod521_cast d (lo + 2 ^ d),
        show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ]; ring, Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by rw [add_assoc]

/-- Exact `32767! mod (2^521 - 1)` and its `-1`-QNR square-root witness `w15² ≡ -32767! (mod p)`. -/
def p521Fact15Mod : ℕ :=
  0x1596f9e6be45c9ed350f8103446f8293c47f49ff7bffc5a821615d67f41bf3124848435154e8693b86f99b47aa94938a76b44ca226144aec91ee7e54364ad7f6721

def p521Fact15NegSqrt : ℕ :=
  0x17937bbd2f03031622abfc20040cf7aea0d052395f244ff7666c2b1b25dc28dec77b00b0bab8c2826d0e5e1d91eb022c57200050820651d5917163902ac5c2e46d6

private theorem p521_fact15_cert :
    prodTreeMod521 15 0 = p521Fact15Mod ∧
    0 < p521Fact15Mod ∧ p521Fact15Mod < p521Mod ∧
    (p521Fact15NegSqrt * p521Fact15NegSqrt) % p521Mod = p521Mod - p521Fact15Mod := by
  unfold p521Fact15Mod p521Fact15NegSqrt p521Mod P521Cert15.p521Mod
  decide +kernel

private theorem p521_fact15_not_isSquare :
    ¬ IsSquare (∏ y ∈ Finset.Icc (1 : ℕ) 32767, (y : ZMod p521_p)) := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  obtain ⟨hprod, hpos, hlt, hsq⟩ := p521_fact15_cert
  have hp_eq : p521Mod = p521_p := p521Mod_eq_p521_p'
  have hcast : (∏ y ∈ Finset.Icc (1 : ℕ) 32767, (y : ZMod p521_p)) = (p521Fact15Mod : ZMod p521_p) := by
    rw [← hprod, prodTreeMod521_cast 15 0]
    have hsp : Finset.range (2 ^ 15) = insert 0 (Finset.Icc (1 : ℕ) 32767) := by
      ext y; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      have : (2 : ℕ) ^ 15 = 32768 := by norm_num
      omega
    rw [hsp, Finset.prod_insert (by simp)]
    simp only [zero_add, ↓reduceIte, Nat.cast_one, one_mul]
    refine Finset.prod_congr rfl fun y hy => ?_
    simp only [Finset.mem_Icc] at hy
    simp [show y ≠ 0 by omega]
  rw [hcast]
  rintro ⟨u, hu⟩
  have hFne : (p521Fact15Mod : ZMod p521_p) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
  have hu_ne : u ≠ 0 := fun h => hFne (by rw [hu, h, mul_zero])
  have hw2 : (p521Fact15NegSqrt : ZMod p521_p) ^ 2 = -(p521Fact15Mod : ZMod p521_p) := by
    have hc := congrArg (fun n : ℕ => (n : ZMod p521_p)) hsq
    rw [hp_eq, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (by omega), ZMod.natCast_self] at hc
    linear_combination hc
  apply p521_neg_one_not_isSquare'
  refine ⟨(p521Fact15NegSqrt : ZMod p521_p) / u, ?_⟩
  field_simp [hu_ne]
  linear_combination hu - hw2

/-- **Certified `535`-Dim Half-Interval Face `G = (x < 2^520, y < 2^15)` Inside `ValidP521Pair`:**
Its `faceRow` on `p521MulBits` is identically `allOnes` (`fun _ => 1`)! -/
theorem p521_half_k15_faceRow_eq_one :
    let G := rectFace 521 520 0 (2 ^ 15 - 1)
    G.dim = 535 ∧
    (∀ z ∈ facePoints G, ValidP521Pair z) ∧
    (∀ b : Fin 521, faceRow G p521MulBits b = 1) := by
  intro G
  have h15_lt : (2 : ℕ) ^ 15 - 1 < 2 ^ 521 := by
    have : (2 : ℕ) ^ 15 < 2 ^ 521 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
    omega
  have hdim : G.dim = 535 := by
    dsimp only [G]
    rw [rectFace_dim (by omega)]
    have hcard : (Finset.univ.filter fun j : Fin 521 => (2 ^ 15 - 1 : ℕ).testBit j.1 = true).card = 15 := by
      have hbij : (Finset.univ.filter fun j : Fin 521 => (2 ^ 15 - 1 : ℕ).testBit j.1 = true).card =
          (Finset.range 15).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_two_pow_sub_one,
            decide_eq_true_eq] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk; simp only [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_two_pow_sub_one,
            decide_eq_true_eq]
          exact hk
      rw [hbij, Finset.card_range]
    omega
  have hvalid : ∀ z ∈ facePoints G, ValidP521Pair z := by
    intro z hz
    rw [rectFace_mem_iff (by omega) (two_pow_pos_521 521) h15_lt (by simp)] at hz
    rcases hz with ⟨hx_lt, y', _, hy'_sub, hy_eq⟩
    rw [zero_add] at hy_eq
    have hy_lt15 : y' < 2 ^ 15 := by
      rw [land_two_pow_sub_one_eq_mod] at hy'_sub
      rw [← hy'_sub]; exact Nat.mod_lt _ (two_pow_pos_521 15)
    have h520_lt := two_pow_520_lt_p521Mod
    have h15_lt_p : 2 ^ 15 < p521Mod := lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 15 < 520)) h520_lt
    exact ⟨lt_trans hx_lt h520_lt, by change yVal z < p521Mod; rw [hy_eq]; exact lt_trans hy_lt15 h15_lt_p⟩
  refine ⟨hdim, hvalid, fun b => ?_⟩
  unfold p521MulBits
  dsimp only [G]
  rw [faceRow_rectFace_modMulBits (by omega) (two_pow_pos_521 521) h15_lt (by simp)]
  have hfilt : (Finset.range (2 ^ 521)).filter (fun y' => Nat.land y' (2 ^ 15 - 1) = y') =
      Finset.range 32768 := by
    ext y'
    simp only [Finset.mem_filter, Finset.mem_range, land_two_pow_sub_one_eq_mod]
    have h15 : (2 ^ 15 : ℕ) = 32768 := by norm_num
    have h15_lt2 : 32768 < 2 ^ 521 := by rw [← h15]; exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
    rw [h15]
    exact ⟨fun ⟨_, hm⟩ => hm ▸ Nat.mod_lt _ (by omega), fun hy => ⟨lt_trans hy h15_lt2, Nat.mod_eq_of_lt hy⟩⟩
  rw [hfilt]
  have hsp : Finset.range 32768 = insert 0 (Finset.Icc 1 32767) := by
    ext y; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsp, Finset.sum_insert (by simp)]
  simp only [add_zero, mul_zero, Nat.zero_mod, bitZ2_zero, Finset.sum_const_zero, zero_add]
  have h15_lt_p : 32768 < p521Mod := by
    have : (32768 : ℕ) = 2 ^ 15 := by norm_num
    rw [this]; exact lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 15 < 520)) two_pow_520_lt_p521Mod
  have hterm : ∀ y ∈ Finset.Icc 1 32767,
      (∑ x ∈ Finset.range (2 ^ 520), bitZ2 ((x * y) % p521Mod) b.1) =
        qnrBit521 (y : ZMod p521_p) := by
    intro y hy
    simp only [Finset.mem_Icc] at hy
    exact p521_gauss_lemma_all_bits hy.1 (by omega) b
  rw [Finset.sum_congr rfl hterm]
  have hne : ∀ y ∈ Finset.Icc (1 : ℕ) 32767, (y : ZMod p521_p) ≠ 0 := by
    intro y hy h0
    simp only [Finset.mem_Icc] at hy
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by rw [← p521Mod_eq_p521_p']; omega), ZMod.val_zero] at hv; omega
  rw [← qnrBit521_prod _ _ hne]
  simp [qnrBit521, p521_fact15_not_isSquare]

/-! ### 1.2 Modular Rotation Arithmetic & Bi-Rotated `534`-Dim Face Evaluation -/

private lemma rotMod521_lr {a s : ℕ} (ha : a < 521) (hs : s < 521) :
    ((a + s) % 521 + 521 - s) % 521 = a := by
  by_cases h : a + s < 521
  · rw [Nat.mod_eq_of_lt h, show a + s + 521 - s = a + 521 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have h1 : (a + s) % 521 = a + s - 521 := by
      have hrew : a + s = (a + s - 521) + 521 := by omega
      conv_lhs => rw [hrew]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show a + s - 521 + 521 - s = a by omega, Nat.mod_eq_of_lt ha]

private lemma rotMod521_ir {a s : ℕ} (ha : a < 521) (hs : s < 521) :
    ((a + 521 - (521 - s) % 521) % 521 + 521 - s) % 521 = a := by
  by_cases hs0 : s = 0
  · subst hs0; simp [Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_of_lt (by omega : 521 - s < 521), show a + 521 - (521 - s) = a + s by omega]
    exact rotMod521_lr ha hs

private lemma rotMod521_il {a s : ℕ} (ha : a < 521) (hs : s < 521) :
    ((a + 521 - s) % 521 + 521 - (521 - s) % 521) % 521 = a := by
  by_cases hs0 : s = 0
  · subst hs0; simp [Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_of_lt (by omega : 521 - s < 521)]
    by_cases hsi : s ≤ a
    · have h1 : (a + 521 - s) % 521 = a - s := by
        have hrew : a + 521 - s = (a - s) + 521 := by omega
        conv_lhs => rw [hrew]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show a - s + 521 - (521 - s) = a by omega, Nat.mod_eq_of_lt ha]
    · rw [Nat.mod_eq_of_lt (by omega : a + 521 - s < 521),
          show a + 521 - s + 521 - (521 - s) = a + 521 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma bitsVal_rotBits521' (s : Fin 521) (v : Fin 521 → Bool) :
    bitsVal 521 (rotBits521 s v) = P521Cert15.rotL521 (bitsVal 521 v) s.1 := by
  apply nat_eq_of_bitZ2_eq
  intro k
  by_cases hk : k < 521
  · rw [bitZ2_rotL521 (bitsVal_lt 521 v) s.isLt hk,
        bitZ2_eq_boolToZ2_testBit, bitZ2_eq_boolToZ2_testBit,
        testBit_bitsVal, testBit_bitsVal]
    simp only [hk, ↓reduceDIte, Nat.mod_lt _ (by omega : 0 < 521), rotBits521]
  · rw [bitZ2_eq_zero_of_lt (lt_of_lt_of_le (bitsVal_lt 521 _) (pow_le_pow_right₀ (by norm_num) (by omega))),
        bitZ2_eq_zero_of_lt (lt_of_lt_of_le (rotL521_lt (bitsVal_lt 521 v) s.isLt) (pow_le_pow_right₀ (by norm_num) (by omega)))]

/-- Shifting any coordinate face by `(sx, sy)` cyclic bit-rotations inside `ValidP521Pair`
rotates its `p521MulBits` parity row left by `(sx + sy) % 521`! -/
private def rotCoordFace521 (sx sy : Fin 521) (F : CoordFace (521 + 521)) : CoordFace (521 + 521) where
  base := fun _ => false
  free :=
    (Finset.univ.filter fun i : Fin 521 =>
      Fin.castAdd 521 ⟨(i.1 + 521 - sx.1) % 521, Nat.mod_lt _ (by omega)⟩ ∈ F.free).image (Fin.castAdd 521) ∪
    (Finset.univ.filter fun j : Fin 521 =>
      Fin.natAdd 521 ⟨(j.1 + 521 - sy.1) % 521, Nat.mod_lt _ (by omega)⟩ ∈ F.free).image (Fin.natAdd 521)

private lemma faceRow_rotCoordFace521 (sx sy : Fin 521) (F : CoordFace (521 + 521))
    (hFbase : F.base = fun _ => false)
    (hFvalid : ∀ z ∈ facePoints F, ValidP521Pair z)
    (b : Fin 521) :
    faceRow (rotCoordFace521 sx sy F) p521MulBits b =
      faceRow F p521MulBits ⟨(b.1 + 521 - (sx.1 + sy.1) % 521) % 521, Nat.mod_lt _ (by omega)⟩ := by
  set sxInv : Fin 521 := ⟨(521 - sx.1) % 521, Nat.mod_lt _ (by omega)⟩
  set syInv : Fin 521 := ⟨(521 - sy.1) % 521, Nat.mod_lt _ (by omega)⟩
  unfold faceRow faceSum
  refine Finset.sum_bij
    (fun z _ => pairBits (rotBits521 sxInv (fstBits z)) (rotBits521 syInv (sndBits z)))
    ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_facePoints_iff, rotCoordFace521, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and] at hz ⊢
    intro k hk
    rw [hFbase]
    revert hk
    refine Fin.addCases ?_ ?_ k
    · intro i hi
      simp only [pairBits, Fin.append_left, rotBits521, fstBits]
      set idx : Fin 521 := ⟨(i.1 + 521 - sxInv.1) % 521, Nat.mod_lt _ (by omega)⟩
      have hidx_inv : (idx.1 + 521 - sx.1) % 521 = i.1 := rotMod521_ir i.isLt sx.isLt
      apply hz (Fin.castAdd 521 idx)
      refine ⟨fun i' hi' heq => ?_, fun j _ heq => by have := congrArg Fin.val heq; simp at this; omega⟩
      have : i' = idx := Fin.castAdd_injective 521 521 heq
      subst this
      have hfin : (⟨(idx.1 + 521 - sx.1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = i := Fin.ext hidx_inv
      rw [hfin] at hi'; exact hi hi'
    · intro j hj
      simp only [pairBits, Fin.append_right, rotBits521, sndBits]
      set idx : Fin 521 := ⟨(j.1 + 521 - syInv.1) % 521, Nat.mod_lt _ (by omega)⟩
      have hidx_inv : (idx.1 + 521 - sy.1) % 521 = j.1 := rotMod521_ir j.isLt sy.isLt
      apply hz (Fin.natAdd 521 idx)
      refine ⟨fun i _ heq => by have := congrArg Fin.val heq; simp at this; omega, fun j' hj' heq => ?_⟩
      have : j' = idx := Fin.natAdd_injective 521 521 heq
      subst this
      have hfin : (⟨(idx.1 + 521 - sy.1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = j := Fin.ext hidx_inv
      rw [hfin] at hj'; exact hj hj'
  · intro z₁ _ z₂ _ heq
    have hL : rotBits521 sxInv (fstBits z₁) = rotBits521 sxInv (fstBits z₂) := by
      simpa using congrArg fstBits heq
    have hR : rotBits521 syInv (sndBits z₁) = rotBits521 syInv (sndBits z₂) := by
      simpa using congrArg sndBits heq
    have hL' : fstBits z₁ = fstBits z₂ := by
      funext i
      set j : Fin 521 := ⟨(i.1 + 521 - sx.1) % 521, Nat.mod_lt _ (by omega)⟩
      have hfin : (⟨(j.1 + 521 - sxInv.1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = i :=
        Fin.ext (rotMod521_il i.isLt sx.isLt)
      have := congrFun hL j; simp only [rotBits521] at this; rwa [hfin] at this
    have hR' : sndBits z₁ = sndBits z₂ := by
      funext i
      set j : Fin 521 := ⟨(i.1 + 521 - sy.1) % 521, Nat.mod_lt _ (by omega)⟩
      have hfin : (⟨(j.1 + 521 - syInv.1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = i :=
        Fin.ext (rotMod521_il i.isLt sy.isLt)
      have := congrFun hR j; simp only [rotBits521] at this; rwa [hfin] at this
    rw [← pairBits_fstBits_sndBits z₁, ← pairBits_fstBits_sndBits z₂, hL', hR']
  · intro z hz
    refine ⟨pairBits (rotBits521 sx (fstBits z)) (rotBits521 sy (sndBits z)), ?_, ?_⟩
    · simp only [mem_facePoints_iff, rotCoordFace521, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and] at hz ⊢
      intro k ⟨hk1, hk2⟩
      revert hk1 hk2
      refine Fin.addCases ?_ ?_ k
      · intro i hk1 _
        have hi_not : Fin.castAdd 521 ⟨(i.1 + 521 - sx.1) % 521, Nat.mod_lt _ (by omega)⟩ ∉ F.free :=
          fun h => hk1 i h rfl
        have h := hz _ hi_not
        rw [hFbase] at h
        simpa [pairBits, Fin.append_left, rotBits521, fstBits] using h
      · intro j _ hk2
        have hj_not : Fin.natAdd 521 ⟨(j.1 + 521 - sy.1) % 521, Nat.mod_lt _ (by omega)⟩ ∉ F.free :=
          fun h => hk2 j h rfl
        have h := hz _ hj_not
        rw [hFbase] at h
        simp only [pairBits, Fin.append_right, rotBits521, sndBits] at h ⊢
        exact h
    · rw [← pairBits_fstBits_sndBits z]
      refine congrArg₂ pairBits ?_ ?_
      · funext i; simp only [fstBits_pairBits, rotBits521]
        exact congrArg (fstBits z) (Fin.ext (rotMod521_ir i.isLt sx.isLt))
      · funext j; simp only [sndBits_pairBits, rotBits521]
        exact congrArg (sndBits z) (Fin.ext (rotMod521_ir j.isLt sy.isLt))
  · intro z hz
    set wx := rotBits521 sxInv (fstBits z)
    set wy := rotBits521 syInv (sndBits z)
    have hmemF : pairBits wx wy ∈ facePoints F := by
      simp only [mem_facePoints_iff, rotCoordFace521, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and] at hz ⊢
      intro k hk; rw [hFbase]; revert hk
      refine Fin.addCases ?_ ?_ k
      · intro i hi
        simp only [pairBits, Fin.append_left, wx, rotBits521, fstBits]
        set idx : Fin 521 := ⟨(i.1 + 521 - sxInv.1) % 521, Nat.mod_lt _ (by omega)⟩
        have hidx_inv : (idx.1 + 521 - sx.1) % 521 = i.1 := rotMod521_ir i.isLt sx.isLt
        apply hz (Fin.castAdd 521 idx)
        refine ⟨fun i' hi' heq => ?_, fun j _ heq => by have := congrArg Fin.val heq; simp at this; omega⟩
        have : i' = idx := Fin.castAdd_injective 521 521 heq
        subst this
        have hfin : (⟨(idx.1 + 521 - sx.1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = i := Fin.ext hidx_inv
        rw [hfin] at hi'; exact hi hi'
      · intro j hj
        simp only [pairBits, Fin.append_right, wy, rotBits521, sndBits]
        set idx : Fin 521 := ⟨(j.1 + 521 - syInv.1) % 521, Nat.mod_lt _ (by omega)⟩
        have hidx_inv : (idx.1 + 521 - sy.1) % 521 = j.1 := rotMod521_ir j.isLt sy.isLt
        apply hz (Fin.natAdd 521 idx)
        refine ⟨fun i _ heq => by have := congrArg Fin.val heq; simp at this; omega, fun j' hj' heq => ?_⟩
        have : j' = idx := Fin.natAdd_injective 521 521 heq
        subst this
        have hfin : (⟨(idx.1 + 521 - sy.1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = j := Fin.ext hidx_inv
        rw [hfin] at hj'; exact hj hj'
    have hval := hFvalid (pairBits wx wy) hmemF
    have hwx_lt : bitsVal 521 wx < p521Mod := by simpa [ValidP521Pair, ValidModMulPair] using hval.1
    have hwy_lt : bitsVal 521 wy < p521Mod := by simpa [ValidP521Pair, ValidModMulPair] using hval.2
    have hrot_x : rotBits521 sx wx = fstBits z := by
      funext i; simp only [rotBits521, wx]; exact congrArg (fstBits z) (Fin.ext (rotMod521_il i.isLt sx.isLt))
    have hrot_y : rotBits521 sy wy = sndBits z := by
      funext j; simp only [rotBits521, wy]; exact congrArg (sndBits z) (Fin.ext (rotMod521_il j.isLt sy.isLt))
    have hx_eq : bitsVal 521 (fstBits z) = (bitsVal 521 wx * 2 ^ sx.1) % p521Mod := by
      rw [rotL521_eq_mul_two_pow_mod hwx_lt sx.isLt, ← bitsVal_rotBits521', hrot_x]
    have hy_eq : bitsVal 521 (sndBits z) = (bitsVal 521 wy * 2 ^ sy.1) % p521Mod := by
      rw [rotL521_eq_mul_two_pow_mod hwy_lt sy.isLt, ← bitsVal_rotBits521', hrot_y]
    have h2_521_mod : 2 ^ 521 % p521Mod = 1 := by
      rw [p521Mod_eq]
      have h1 : 2 ^ 521 = 1 + (2 ^ 521 - 1) := by have := two_pow_pos_521 521; omega
      have h1lt : 1 < 2 ^ 521 - 1 := by
        have := two_lt_p521_p; unfold p521_p at this; omega
      conv_lhs => arg 1; rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1lt]
    have hpow_mod : 2 ^ (sx.1 + sy.1) % p521Mod = 2 ^ ((sx.1 + sy.1) % 521) % p521Mod := by
      by_cases hlt : sx.1 + sy.1 < 521
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : sx.1 + sy.1 = (sx.1 + sy.1 - 521) + 521 := by omega
        have hmod : (sx.1 + sy.1) % 521 = sx.1 + sy.1 - 521 := by
          conv_lhs => rw [heq]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        conv_lhs => rw [heq, pow_add]
        rw [Nat.mul_mod, h2_521_mod, mul_one, Nat.mod_mod]
    have hprod : (bitsVal 521 (fstBits z) * bitsVal 521 (sndBits z)) % p521Mod =
        ((bitsVal 521 wx * bitsVal 521 wy) * 2 ^ ((sx.1 + sy.1) % 521)) % p521Mod := by
      rw [hx_eq, hy_eq, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod,
        show bitsVal 521 wx * 2 ^ sx.1 * (bitsVal 521 wy * 2 ^ sy.1) =
          (bitsVal 521 wx * bitsVal 521 wy) * 2 ^ (sx.1 + sy.1) by rw [pow_add]; ring,
        Nat.mul_mod, hpow_mod, ← Nat.mul_mod]
    simp only [p521MulBits, modMulBits, boolToZ2_natToBits, fstBits_pairBits, sndBits_pairBits]
    rw [hprod]
    exact bitZ2_mul_two_pow_mod_p521 (Nat.mod_lt _ (by omega)) b.isLt

private lemma p521QuarterVal15_odd_weight :
    (∑ j : Fin 521, bitZ2 P521Cert15.p521QuarterVal15 j.1) = 1 := by
  have hpop : ((List.range 521).filter (fun k => P521Cert15.p521QuarterVal15.testBit k)).length % 2 = 1 := by
    unfold P521Cert15.p521QuarterVal15; decide +kernel
  have hsum_eq : (∑ j : Fin 521, bitZ2 P521Cert15.p521QuarterVal15 j.1) =
      (((List.range 521).filter (fun k => P521Cert15.p521QuarterVal15.testBit k)).length : ZMod 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => bitZ2 P521Cert15.p521QuarterVal15 k) 521]
    have h1 : ∀ k, bitZ2 P521Cert15.p521QuarterVal15 k =
        if P521Cert15.p521QuarterVal15.testBit k = true then 1 else 0 := fun k => by
      rw [bitZ2_eq_boolToZ2_testBit]; cases P521Cert15.p521QuarterVal15.testBit k <;> rfl
    simp_rw [h1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
  rw [hsum_eq, ← ZMod.natCast_mod, hpop]; rfl

private lemma p521QuarterVal15_lt' : P521Cert15.p521QuarterVal15 < 2 ^ 521 := by
  unfold P521Cert15.p521QuarterVal15; decide +kernel

private lemma rectFace_base_zero (w maskY : ℕ) : (rectFace 521 w 0 maskY).base = fun _ => false := by
  unfold rectFace pairBits
  funext k
  dsimp only
  refine Fin.addCases (fun _ => by simp [Fin.append_left]) (fun j => ?_) k
  rw [Fin.append_right, natToBits_eq_testBit, Nat.zero_testBit]

private lemma p521RotFace15_eq_rotCoordFace (s : Fin 521) :
    p521RotFace15 s = rotCoordFace521 s ⟨0, by omega⟩ (rectFace 521 519 0 (2 ^ 15 - 1)) := by
  unfold p521RotFace15 rotCoordFace521 rectFace
  refine congrArg (CoordFace.mk (fun _ => false)) ?_
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.sub_zero]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · left; exact ⟨i, Or.inl ⟨⟨(i.1 + 521 - s.1) % 521, Nat.mod_lt _ (by omega)⟩, hi, rfl⟩, rfl⟩
    · right; refine ⟨j, Or.inr ⟨j, ?_, ?_⟩, rfl⟩
      · rw [Nat.testBit_two_pow_sub_one]; simp [hj]
      · exact congrArg (Fin.natAdd 521) (Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]))
  · rintro (⟨i, (⟨i', hi', heq⟩ | ⟨j', _, heq⟩), rfl⟩ | ⟨j, (⟨i', _, heq⟩ | ⟨j', hj', heq⟩), rfl⟩)
    · have hv := congrArg Fin.val heq; simp at hv; left; exact ⟨i, by omega, rfl⟩
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] at hv
      rw [Nat.testBit_two_pow_sub_one] at hj'; simp only [decide_eq_true_eq] at hj'
      right; exact ⟨j, by omega, rfl⟩

private lemma p521_rect15_valid :
    ∀ z ∈ facePoints (rectFace 521 519 0 (2 ^ 15 - 1)), ValidP521Pair z := by
  intro z hz
  have h15_lt : (2 : ℕ) ^ 15 - 1 < 2 ^ 521 := by
    have : (2 : ℕ) ^ 15 < 2 ^ 521 := pow_lt_pow_right₀ (by norm_num) (by norm_num); omega
  rw [rectFace_mem_iff (by omega) (two_pow_pos_521 521) h15_lt (by simp)] at hz
  rcases hz with ⟨hx_lt, y', _, hy'_sub, hy_eq⟩
  rw [zero_add] at hy_eq
  have hy_lt15 : y' < 2 ^ 15 := by
    rw [land_two_pow_sub_one_eq_mod] at hy'_sub; rw [← hy'_sub]; exact Nat.mod_lt _ (two_pow_pos_521 15)
  have h519_lt : 2 ^ 519 < p521Mod :=
    lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 519 < 520)) two_pow_520_lt_p521Mod
  have h15_lt_p : 2 ^ 15 < p521Mod :=
    lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 15 < 520)) two_pow_520_lt_p521Mod
  exact ⟨lt_trans hx_lt h519_lt, by change yVal z < p521Mod; rw [hy_eq]; exact lt_trans hy_lt15 h15_lt_p⟩

private lemma p521RotFace15_faceRow' (s : Fin 521) (b : Fin 521) :
    faceRow (p521RotFace15 s) p521MulBits b =
      bitZ2 (P521Cert15.rotL521 P521Cert15.p521QuarterVal15 s.1) b.1 := by
  rw [p521RotFace15_eq_rotCoordFace s,
      faceRow_rotCoordFace521 s ⟨0, by omega⟩ _ (rectFace_base_zero 519 (2 ^ 15 - 1)) p521_rect15_valid b,
      p521_k15_quarter_faceRow_eq, bitZ2_rotL521 p521QuarterVal15_lt' s.isLt b.isLt]
  simp [Nat.mod_eq_of_lt s.isLt]

private lemma p521RotFace15_dim' (s : Fin 521) : 534 ≤ (p521RotFace15 s).dim := by
  unfold CoordFace.dim p521RotFace15
  have hdisj : Disjoint
      ((Finset.univ.filter fun i : Fin 521 => (i.1 + 521 - s.1) % 521 < 519).image (Fin.castAdd 521))
      ((Finset.univ.filter fun j : Fin 521 => j.1 < 15).image (Fin.natAdd 521)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    rcases hk1 with ⟨i, _, rfl⟩; rcases hk2 with ⟨j, _, h⟩
    have := congrArg Fin.val h; simp at this; omega
  rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Fin.castAdd_injective 521 521),
      Finset.card_image_of_injective _ (Fin.natAdd_injective 521 521)]
  have hc1 : (Finset.univ.filter fun i : Fin 521 => (i.1 + 521 - s.1) % 521 < 519).card = 519 := by
    have hbij : (Finset.univ.filter fun i : Fin 521 => (i.1 + 521 - s.1) % 521 < 519).card = (Finset.range 519).card := by
      refine Finset.card_bij (fun i _ => (i.1 + 521 - s.1) % 521)
        (fun i hi => by simp at hi ⊢; exact hi) ?_ ?_
      · intro i₁ _ i₂ _ h; ext
        have hinv1 := rotMod521_il i₁.isLt s.isLt
        have hinv2 := rotMod521_il i₂.isLt s.isLt
        rw [h] at hinv1; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        have hinv := rotMod521_lr (by omega : k < 521) s.isLt
        exact ⟨⟨(k + s.1) % 521, Nat.mod_lt _ (by omega)⟩, by simp [hinv, hk], hinv⟩
    rw [hbij, Finset.card_range]
  have hc2 : (Finset.univ.filter fun j : Fin 521 => j.1 < 15).card = 15 := by
    have hbij : (Finset.univ.filter fun j : Fin 521 => j.1 < 15).card = (Finset.range 15).card := by
      refine Finset.card_bij (fun j _ => j.1) (fun j hj => by simp at hj ⊢; exact hj)
        (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, by simp at hk; omega⟩, by simp at hk ⊢; exact hk, rfl⟩)
    rw [hbij, Finset.card_range]
  omega

private lemma p521RotFace15_valid' (s : Fin 521) (z : Fin (521 + 521) → Bool)
    (hz : z ∈ facePoints (p521RotFace15 s)) : ValidP521Pair z := by
  simp only [mem_facePoints_iff, p521RotFace15, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hz
  constructor
  · set i0 : Fin 521 := ⟨(519 + s.1) % 521, Nat.mod_lt _ (by omega)⟩
    have hi0_inv : (i0.1 + 521 - s.1) % 521 = 519 := rotMod521_lr (by omega) s.isLt
    have hfalse : z (Fin.castAdd 521 i0) = false := by
      apply hz (Fin.castAdd 521 i0)
      refine ⟨fun i hi heq => ?_, fun j _ heq => by have := congrArg Fin.val heq; simp at this; omega⟩
      have : i = i0 := Fin.castAdd_injective 521 521 heq; subst this; omega
    have hx_lt : bitsVal 521 (fstBits z) < 2 ^ 521 := bitsVal_lt 521 _
    have hx_ne : bitsVal 521 (fstBits z) ≠ 2 ^ 521 - 1 := by
      intro heq
      have htb := congrArg (fun n => n.testBit i0.1) heq
      rw [testBit_bitsVal, Nat.testBit_two_pow_sub_one] at htb
      simp only [i0.isLt, ↓reduceDIte, decide_true] at htb
      exact absurd (htb.symm.trans hfalse) (by decide)
    rw [p521Mod_eq]; omega
  · have hy_lt : bitsVal 521 (sndBits z) < 2 ^ 15 := by
      refine nat_lt_two_pow_of_testBit fun k hk => ?_
      rw [testBit_bitsVal]
      by_cases hk521 : k < 521
      · simp only [hk521, ↓reduceDIte]
        apply hz (Fin.natAdd 521 ⟨k, hk521⟩)
        exact ⟨fun i _ heq => by have := congrArg Fin.val heq; simp at this; omega,
               fun j hj heq => by have := congrArg Fin.val heq; simp at this; omega⟩
      · simp [hk521]
    have h15_lt : 2 ^ 15 < p521Mod :=
      lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 15 < 520)) two_pow_520_lt_p521Mod
    exact lt_trans hy_lt h15_lt

/-! ### 1.3 Modular Plücker 6-Tuple Helpers & Beyond-Boyar–Find Lift (`1,053 → 1,054`) -/

private def pluckerA (s : Fin 521) (t : Fin 532) : Fin (521 + 521) :=
  if t.1 < 518 then Fin.castAdd 521 ⟨(t.1 + 1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩
  else Fin.natAdd 521 ⟨(t.1 - 517) % 521, Nat.mod_lt _ (by omega)⟩

private def pluckerV (s : Fin 521) (p : Fin 4) : Fin (521 + 521) :=
  match p.1 with
  | 0 => Fin.castAdd 521 ⟨(0 + s.1) % 521, Nat.mod_lt _ (by omega)⟩
  | 1 => Fin.castAdd 521 ⟨(519 + s.1) % 521, Nat.mod_lt _ (by omega)⟩
  | 2 => Fin.natAdd 521 ⟨0, by omega⟩
  | _ => Fin.natAdd 521 ⟨15, by omega⟩

private def pluckerFace (s : Fin 521) (p q : Fin 4) : CoordFace (521 + 521) :=
  ⟨fun _ => false, (Finset.univ.image (pluckerA s)) ∪ {pluckerV s p, pluckerV s q}⟩

private lemma mod521_shift_inj {s k₁ k₂ : ℕ} (hs : s < 521) (h1 : k₁ < 521) (h2 : k₂ < 521)
    (heq : (k₁ + s) % 521 = (k₂ + s) % 521) : k₁ = k₂ := by
  have r1 := rotMod521_lr h1 hs
  have r2 := rotMod521_lr h2 hs
  rw [heq] at r1; omega

private lemma mod521_shift_eq_of_sub {s i k : ℕ} (hs : s < 521) (hi : i < 521) (hk : k < 521)
    (h : (i + 521 - s) % 521 = k) : i = (k + s) % 521 := by
  have h2 := rotMod521_il hi hs
  rw [h] at h2
  have h3 := rotMod521_il (Nat.mod_lt (k + s) (by omega)) hs
  rw [rotMod521_lr hk hs] at h3
  omega

private lemma pluckerFace_valid_and_equiv (s : Fin 521) (p q : Fin 4) (hpq : p < q) :
    (∀ z ∈ facePoints (pluckerFace s p q), ValidP521Pair z) ∧
    ∃ e : Fin 534 ≃ (pluckerFace s p q).free,
      ∀ idx : Fin 534, (e idx).1 =
        if h : idx.1 < 532 then pluckerA s ⟨idx.1, h⟩
        else if idx.1 = 532 then pluckerV s p else pluckerV s q := by
  have hcast_ne_nat : ∀ (i j : Fin 521), Fin.castAdd 521 i ≠ Fin.natAdd 521 j := by
    intro i j heq; have hv := congrArg Fin.val heq; simp at hv; omega
  have hvp_not_a : ∀ t : Fin 532, pluckerA s t ≠ pluckerV s p := by
    intro t; fin_cases p <;> unfold pluckerA pluckerV <;> split_ifs with ht
    · intro h; have hv := congrArg Fin.val h; simp at hv
      have hv' : (t.1 + 1 + s.1) % 521 = (0 + s.1) % 521 := by simpa using hv
      have := mod521_shift_inj s.isLt (by omega) (by omega) hv'; omega
    · exact (hcast_ne_nat _ _).symm
    · intro h; have hv := congrArg Fin.val h; simp at hv
      have := mod521_shift_inj s.isLt (by omega) (by omega) hv; omega
    · exact (hcast_ne_nat _ _).symm
    · exact hcast_ne_nat _ _
    · intro h; have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)] at hv; omega
    · exact hcast_ne_nat _ _
    · intro h; have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)] at hv; omega
  have hvq_not_a : ∀ t : Fin 532, pluckerA s t ≠ pluckerV s q := by
    intro t; fin_cases q <;> unfold pluckerA pluckerV <;> split_ifs with ht
    · intro h; have hv := congrArg Fin.val h; simp at hv
      have hv' : (t.1 + 1 + s.1) % 521 = (0 + s.1) % 521 := by simpa using hv
      have := mod521_shift_inj s.isLt (by omega) (by omega) hv'; omega
    · exact (hcast_ne_nat _ _).symm
    · intro h; have hv := congrArg Fin.val h; simp at hv
      have := mod521_shift_inj s.isLt (by omega) (by omega) hv; omega
    · exact (hcast_ne_nat _ _).symm
    · exact hcast_ne_nat _ _
    · intro h; have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)] at hv; omega
    · exact hcast_ne_nat _ _
    · intro h; have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)] at hv; omega
  have hvpq_ne : pluckerV s p ≠ pluckerV s q := by
    fin_cases p <;> fin_cases q <;> simp_all only [Fin.lt_def] <;> try omega
    · intro h; have hv := congrArg Fin.val h; simp [pluckerV] at hv
      have hv' : (0 + s.1) % 521 = (519 + s.1) % 521 := by simpa using hv
      have := mod521_shift_inj s.isLt (by omega) (by omega) hv'; omega
    · exact hcast_ne_nat _ _
    · exact hcast_ne_nat _ _
    · exact hcast_ne_nat _ _
    · exact hcast_ne_nat _ _
    · intro h; have hv := congrArg Fin.val h; simp [pluckerV] at hv
  have ha_inj : Function.Injective (pluckerA s) := by
    intro t₁ t₂ heq; unfold pluckerA at heq; split_ifs at heq with h1 h2 h2
    · have hv := congrArg Fin.val heq; simp at hv
      exact Fin.ext (by have := mod521_shift_inj s.isLt (by omega) (by omega) hv; omega)
    · exact absurd heq (hcast_ne_nat _ _)
    · exact absurd heq.symm (hcast_ne_nat _ _)
    · have hv := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Nat.mod_eq_of_lt (by omega : t₁.1 - 517 < 521),
            Nat.mod_eq_of_lt (by omega : t₂.1 - 517 < 521)] at hv
      exact Fin.ext (by omega)
  constructor
  · intro z hz
    simp only [mem_facePoints_iff, pluckerFace, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, not_or, not_exists] at hz
    constructor
    · set i0 : Fin 521 := ⟨(520 + s.1) % 521, Nat.mod_lt _ (by omega)⟩
      have hfalse : z (Fin.castAdd 521 i0) = false := by
        apply hz (Fin.castAdd 521 i0)
        refine ⟨fun t heq => ?_, ?_, ?_⟩
        · unfold pluckerA at heq; split_ifs at heq with ht
          · have hv := congrArg Fin.val heq; simp [i0] at hv
            have := mod521_shift_inj s.isLt (by omega) (by omega) hv; omega
          · exact hcast_ne_nat _ _ heq.symm
        · fin_cases p <;> unfold pluckerV
          · intro h; have hv := congrArg Fin.val h; simp [i0] at hv
            have hv' : (520 + s.1) % 521 = (0 + s.1) % 521 := by simpa using hv
            have := mod521_shift_inj s.isLt (by omega) (by omega) hv'; omega
          · intro h; have hv := congrArg Fin.val h; simp [i0] at hv
            have := mod521_shift_inj s.isLt (by omega) (by omega) hv; omega
          · exact hcast_ne_nat _ _
          · exact hcast_ne_nat _ _
        · fin_cases q <;> unfold pluckerV
          · intro h; have hv := congrArg Fin.val h; simp [i0] at hv
            have hv' : (520 + s.1) % 521 = (0 + s.1) % 521 := by simpa using hv
            have := mod521_shift_inj s.isLt (by omega) (by omega) hv'; omega
          · intro h; have hv := congrArg Fin.val h; simp [i0] at hv
            have := mod521_shift_inj s.isLt (by omega) (by omega) hv; omega
          · exact hcast_ne_nat _ _
          · exact hcast_ne_nat _ _
      have hx_lt : bitsVal 521 (fstBits z) < 2 ^ 521 := bitsVal_lt 521 _
      have hx_ne : bitsVal 521 (fstBits z) ≠ 2 ^ 521 - 1 := by
        intro heq
        have htb := congrArg (fun n => n.testBit i0.1) heq
        rw [testBit_bitsVal, Nat.testBit_two_pow_sub_one] at htb
        simp only [i0.isLt, ↓reduceDIte, decide_true] at htb
        exact absurd (htb.symm.trans hfalse) (by decide)
      rw [p521Mod_eq]; omega
    · have hy_lt : bitsVal 521 (sndBits z) < 2 ^ 16 := by
        refine nat_lt_two_pow_of_testBit fun k hk => ?_
        rw [testBit_bitsVal]
        by_cases hk521 : k < 521
        · simp only [hk521, ↓reduceDIte]
          apply hz (Fin.natAdd 521 ⟨k, hk521⟩)
          refine ⟨fun t heq => ?_, ?_, ?_⟩
          · unfold pluckerA at heq; split_ifs at heq with ht
            · exact hcast_ne_nat _ _ heq
            · have hv := congrArg Fin.val heq
              simp only [Fin.val_natAdd, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)] at hv; omega
          · fin_cases p <;> unfold pluckerV
            · exact (hcast_ne_nat _ _).symm
            · exact (hcast_ne_nat _ _).symm
            · intro h; have hv := congrArg Fin.val h; simp at hv; omega
            · intro h; have hv := congrArg Fin.val h; simp at hv; omega
          · fin_cases q <;> unfold pluckerV
            · exact (hcast_ne_nat _ _).symm
            · exact (hcast_ne_nat _ _).symm
            · intro h; have hv := congrArg Fin.val h; simp at hv; omega
            · intro h; have hv := congrArg Fin.val h; simp at hv; omega
        · simp [hk521]
      have h16_lt : 2 ^ 16 < p521Mod :=
        lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 16 < 520)) two_pow_520_lt_p521Mod
      exact lt_trans hy_lt h16_lt
  · let f : Fin 534 → (pluckerFace s p q).free := fun idx =>
      if h : idx.1 < 532 then ⟨pluckerA s ⟨idx.1, h⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      else if idx.1 = 532 then ⟨pluckerV s p, Finset.mem_union_right _ (by simp)⟩
      else ⟨pluckerV s q, Finset.mem_union_right _ (by simp)⟩
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq; have hv := congrArg Subtype.val heq; dsimp only [f] at hv
      split_ifs at hv with h1 h2 h3 h4 h5 h6
      · exact Fin.ext (congrArg (Fin.val : Fin 532 → ℕ) (ha_inj hv))
      · exact absurd hv (hvp_not_a _)
      · exact absurd hv (hvq_not_a _)
      · exact absurd hv.symm (hvp_not_a _)
      · exact Fin.ext (by omega)
      · exact absurd hv hvpq_ne
      · exact absurd hv.symm (hvq_not_a _)
      · exact absurd hv.symm hvpq_ne
      · exact Fin.ext (by omega)
    have hf_surj : Function.Surjective f := by
      rintro ⟨k, hk⟩
      simp only [pluckerFace, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with ⟨t, rfl⟩ | rfl | rfl
      · refine ⟨⟨t.1, by omega⟩, Subtype.ext ?_⟩; simp [f, t.isLt]
      · refine ⟨⟨532, by omega⟩, Subtype.ext ?_⟩; simp [f]
      · refine ⟨⟨533, by omega⟩, Subtype.ext ?_⟩; simp [f]
    refine ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun idx => ?_⟩
    change (f idx).1 = _
    dsimp only [f]; split_ifs <;> rfl

private lemma pluckerF01_eq (s : Fin 521) :
    pluckerFace s 0 1 = rotCoordFace521 s ⟨1, by omega⟩ (rectFace 521 520 0 (2 ^ 14 - 1)) := by
  unfold pluckerFace rotCoordFace521 rectFace
  refine congrArg (CoordFace.mk (fun _ => false)) ?_
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_filter]
  constructor
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · unfold pluckerA; split_ifs with ht
      · left; refine ⟨⟨(t.1 + 1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
          Or.inl ⟨⟨t.1 + 1, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
        exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
      · right; refine ⟨⟨(t.1 - 517) % 521, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨⟨t.1 - 518, by omega⟩, ?_, ?_⟩, rfl⟩
        · rw [Nat.testBit_two_pow_sub_one]; simp; omega
        · exact congrArg (Fin.natAdd 521) (Fin.ext (by
            dsimp
            rw [Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521),
              show t.1 - 517 + 520 = (t.1 - 518) + 521 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
    · left; refine ⟨⟨(0 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
        Or.inl ⟨⟨0, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
      exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
    · left; refine ⟨⟨(519 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
        Or.inl ⟨⟨519, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
      exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
  · rintro (⟨i, (⟨i', hi', heq⟩ | ⟨j', _, heq⟩), rfl⟩ | ⟨j, (⟨i', _, heq⟩ | ⟨j', hj', heq⟩), rfl⟩)
    · have hv : (i.1 + 521 - s.1) % 521 = i'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      have hi_eq := mod521_shift_eq_of_sub s.isLt i.isLt i'.isLt hv
      by_cases h0 : i'.1 = 0
      · right; left; unfold pluckerV; exact congrArg (Fin.castAdd 521) (Fin.ext (by simp [h0, hi_eq]))
      · by_cases h519 : i'.1 = 519
        · right; right; unfold pluckerV; exact congrArg (Fin.castAdd 521) (Fin.ext (by simp [h519, hi_eq]))
        · left; refine ⟨⟨i'.1 - 1, by omega⟩, ?_⟩
          unfold pluckerA; simp only [show i'.1 - 1 < 518 by omega, ↓reduceIte]
          exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; rw [show i'.1 - 1 + 1 = i'.1 by omega, hi_eq]))
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv : (j.1 + 521 - 1) % 521 = j'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj'
      have hj_eq : j.1 = j'.1 + 1 := by
        have := mod521_shift_eq_of_sub (by omega : 1 < 521) j.isLt j'.isLt hv
        rwa [Nat.mod_eq_of_lt (by omega : j'.1 + 1 < 521)] at this
      left; refine ⟨⟨518 + j'.1, by omega⟩, ?_⟩
      unfold pluckerA; simp only [show ¬ (518 + j'.1 < 518) by omega, ↓reduceIte]
      exact congrArg (Fin.natAdd 521) (Fin.ext (by
        dsimp; rw [show 518 + j'.1 - 517 = j'.1 + 1 by omega, Nat.mod_eq_of_lt (by omega), hj_eq]))

private lemma pluckerF02_eq (s : Fin 521) :
    pluckerFace s 0 2 = rotCoordFace521 s ⟨0, by omega⟩ (rectFace 521 519 0 (2 ^ 15 - 1)) := by
  unfold pluckerFace rotCoordFace521 rectFace
  refine congrArg (CoordFace.mk (fun _ => false)) ?_
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_filter, Nat.sub_zero]
  constructor
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · unfold pluckerA; split_ifs with ht
      · left; refine ⟨⟨(t.1 + 1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
          Or.inl ⟨⟨t.1 + 1, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
        exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
      · right; refine ⟨⟨(t.1 - 517) % 521, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨⟨t.1 - 517, by omega⟩, ?_, ?_⟩, rfl⟩
        · rw [Nat.testBit_two_pow_sub_one]; simp; omega
        · exact congrArg (Fin.natAdd 521) (Fin.ext (by
            dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521),
              Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)]))
    · left; refine ⟨⟨(0 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
        Or.inl ⟨⟨0, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
      exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
    · right; refine ⟨⟨0, by omega⟩, Or.inr ⟨⟨0, by omega⟩, by rw [Nat.testBit_two_pow_sub_one]; simp,
        congrArg (Fin.natAdd 521) (Fin.ext (by dsimp))⟩, rfl⟩
  · rintro (⟨i, (⟨i', hi', heq⟩ | ⟨j', _, heq⟩), rfl⟩ | ⟨j, (⟨i', _, heq⟩ | ⟨j', hj', heq⟩), rfl⟩)
    · have hv : (i.1 + 521 - s.1) % 521 = i'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      have hi_eq := mod521_shift_eq_of_sub s.isLt i.isLt i'.isLt hv
      by_cases h0 : i'.1 = 0
      · right; left; unfold pluckerV; exact congrArg (Fin.castAdd 521) (Fin.ext (by simp [h0, hi_eq]))
      · left; refine ⟨⟨i'.1 - 1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show i'.1 - 1 < 518 by omega, ↓reduceIte]
        exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; rw [show i'.1 - 1 + 1 = i'.1 by omega, hi_eq]))
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv : j.1 = j'.1 := by
        have := congrArg Fin.val heq; simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] at this; omega
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj'
      by_cases h0 : j'.1 = 0
      · right; right; unfold pluckerV; exact congrArg (Fin.natAdd 521) (Fin.ext (by dsimp; omega))
      · left; refine ⟨⟨517 + j'.1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show ¬ (517 + j'.1 < 518) by omega, ↓reduceIte]
        exact congrArg (Fin.natAdd 521) (Fin.ext (by
          dsimp; rw [show 517 + j'.1 - 517 = j'.1 by omega, Nat.mod_eq_of_lt (by omega), hv]))

private lemma pluckerF12_eq (s : Fin 521) :
    pluckerFace s 1 2 = rotCoordFace521 ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ ⟨0, by omega⟩
      (rectFace 521 519 0 (2 ^ 15 - 1)) := by
  unfold pluckerFace rotCoordFace521 rectFace
  refine congrArg (CoordFace.mk (fun _ => false)) ?_
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_filter, Nat.sub_zero]
  set s1 : ℕ := (s.1 + 1) % 521
  have hs1 : s1 < 521 := Nat.mod_lt _ (by omega)
  constructor
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · unfold pluckerA; split_ifs with ht
      · left; refine ⟨⟨(t.1 + 1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
          Or.inl ⟨⟨t.1, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
        exact congrArg (Fin.castAdd 521) (Fin.ext (by
          dsimp
          have hmod : (t.1 + 1 + s.1) % 521 = (t.1 + s1) % 521 := by
            dsimp only [s1]; rw [Nat.add_mod_mod]; congr 1; omega
          rw [hmod, rotMod521_lr (by omega) hs1]))
      · right; refine ⟨⟨(t.1 - 517) % 521, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨⟨t.1 - 517, by omega⟩, ?_, ?_⟩, rfl⟩
        · rw [Nat.testBit_two_pow_sub_one]; simp; omega
        · exact congrArg (Fin.natAdd 521) (Fin.ext (by
            dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521),
              Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)]))
    · left; refine ⟨⟨(519 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
        Or.inl ⟨⟨518, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
      exact congrArg (Fin.castAdd 521) (Fin.ext (by
        dsimp
        have hmod : (519 + s.1) % 521 = (518 + s1) % 521 := by
          dsimp only [s1]; rw [Nat.add_mod_mod]; congr 1; omega
        rw [hmod, rotMod521_lr (by omega) hs1]))
    · right; refine ⟨⟨0, by omega⟩, Or.inr ⟨⟨0, by omega⟩, by rw [Nat.testBit_two_pow_sub_one]; simp,
        congrArg (Fin.natAdd 521) (Fin.ext (by dsimp))⟩, rfl⟩
  · rintro (⟨i, (⟨i', hi', heq⟩ | ⟨j', _, heq⟩), rfl⟩ | ⟨j, (⟨i', _, heq⟩ | ⟨j', hj', heq⟩), rfl⟩)
    · have hv : (i.1 + 521 - s1) % 521 = i'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      have hi_eq : i.1 = (i'.1 + 1 + s.1) % 521 := by
        have h := mod521_shift_eq_of_sub hs1 i.isLt i'.isLt hv
        have hmod : (i'.1 + s1) % 521 = (i'.1 + 1 + s.1) % 521 := by
          dsimp only [s1]; rw [Nat.add_mod_mod]; congr 1; omega
        omega
      by_cases h518 : i'.1 = 518
      · right; left; unfold pluckerV; exact congrArg (Fin.castAdd 521) (Fin.ext (by simp [h518, hi_eq]))
      · left; refine ⟨⟨i'.1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show i'.1 < 518 by omega, ↓reduceIte]
        exact congrArg (Fin.castAdd 521) (Fin.ext hi_eq.symm)
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv : j.1 = j'.1 := by
        have := congrArg Fin.val heq; simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] at this; omega
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj'
      by_cases h0 : j'.1 = 0
      · right; right; unfold pluckerV; exact congrArg (Fin.natAdd 521) (Fin.ext (by dsimp; omega))
      · left; refine ⟨⟨517 + j'.1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show ¬ (517 + j'.1 < 518) by omega, ↓reduceIte]
        exact congrArg (Fin.natAdd 521) (Fin.ext (by
          dsimp; rw [show 517 + j'.1 - 517 = j'.1 by omega, Nat.mod_eq_of_lt (by omega), hv]))

private lemma pluckerF03_eq (s : Fin 521) :
    pluckerFace s 0 3 = rotCoordFace521 s ⟨1, by omega⟩ (rectFace 521 519 0 (2 ^ 15 - 1)) := by
  unfold pluckerFace rotCoordFace521 rectFace
  refine congrArg (CoordFace.mk (fun _ => false)) ?_
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_filter]
  constructor
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · unfold pluckerA; split_ifs with ht
      · left; refine ⟨⟨(t.1 + 1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
          Or.inl ⟨⟨t.1 + 1, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
        exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
      · right; refine ⟨⟨(t.1 - 517) % 521, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨⟨t.1 - 518, by omega⟩, ?_, ?_⟩, rfl⟩
        · rw [Nat.testBit_two_pow_sub_one]; simp; omega
        · exact congrArg (Fin.natAdd 521) (Fin.ext (by
            dsimp
            rw [Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521),
              show t.1 - 517 + 520 = (t.1 - 518) + 521 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
    · left; refine ⟨⟨(0 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
        Or.inl ⟨⟨0, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
      exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
    · right; refine ⟨⟨15, by omega⟩, Or.inr ⟨⟨14, by omega⟩, by rw [Nat.testBit_two_pow_sub_one]; simp,
        congrArg (Fin.natAdd 521) (Fin.ext (by dsimp))⟩, rfl⟩
  · rintro (⟨i, (⟨i', hi', heq⟩ | ⟨j', _, heq⟩), rfl⟩ | ⟨j, (⟨i', _, heq⟩ | ⟨j', hj', heq⟩), rfl⟩)
    · have hv : (i.1 + 521 - s.1) % 521 = i'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      have hi_eq := mod521_shift_eq_of_sub s.isLt i.isLt i'.isLt hv
      by_cases h0 : i'.1 = 0
      · right; left; unfold pluckerV; exact congrArg (Fin.castAdd 521) (Fin.ext (by simp [h0, hi_eq]))
      · left; refine ⟨⟨i'.1 - 1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show i'.1 - 1 < 518 by omega, ↓reduceIte]
        exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; rw [show i'.1 - 1 + 1 = i'.1 by omega, hi_eq]))
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv : (j.1 + 521 - 1) % 521 = j'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj'
      have hj_eq : j.1 = j'.1 + 1 := by
        have := mod521_shift_eq_of_sub (by omega : 1 < 521) j.isLt j'.isLt hv
        rwa [Nat.mod_eq_of_lt (by omega : j'.1 + 1 < 521)] at this
      by_cases h14 : j'.1 = 14
      · right; right; unfold pluckerV; exact congrArg (Fin.natAdd 521) (Fin.ext (by dsimp; omega))
      · left; refine ⟨⟨518 + j'.1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show ¬ (518 + j'.1 < 518) by omega, ↓reduceIte]
        exact congrArg (Fin.natAdd 521) (Fin.ext (by
          dsimp; rw [show 518 + j'.1 - 517 = j'.1 + 1 by omega, Nat.mod_eq_of_lt (by omega), hj_eq]))

private lemma pluckerF13_eq (s : Fin 521) :
    pluckerFace s 1 3 = rotCoordFace521 ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ ⟨1, by omega⟩
      (rectFace 521 519 0 (2 ^ 15 - 1)) := by
  unfold pluckerFace rotCoordFace521 rectFace
  refine congrArg (CoordFace.mk (fun _ => false)) ?_
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_filter]
  set s1 : ℕ := (s.1 + 1) % 521
  have hs1 : s1 < 521 := Nat.mod_lt _ (by omega)
  constructor
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · unfold pluckerA; split_ifs with ht
      · left; refine ⟨⟨(t.1 + 1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
          Or.inl ⟨⟨t.1, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
        exact congrArg (Fin.castAdd 521) (Fin.ext (by
          dsimp
          have hmod : (t.1 + 1 + s.1) % 521 = (t.1 + s1) % 521 := by
            dsimp only [s1]; rw [Nat.add_mod_mod]; congr 1; omega
          rw [hmod, rotMod521_lr (by omega) hs1]))
      · right; refine ⟨⟨(t.1 - 517) % 521, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨⟨t.1 - 518, by omega⟩, ?_, ?_⟩, rfl⟩
        · rw [Nat.testBit_two_pow_sub_one]; simp; omega
        · exact congrArg (Fin.natAdd 521) (Fin.ext (by
            dsimp
            rw [Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521),
              show t.1 - 517 + 520 = (t.1 - 518) + 521 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
    · left; refine ⟨⟨(519 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
        Or.inl ⟨⟨518, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
      exact congrArg (Fin.castAdd 521) (Fin.ext (by
        dsimp
        have hmod : (519 + s.1) % 521 = (518 + s1) % 521 := by
          dsimp only [s1]; rw [Nat.add_mod_mod]; congr 1; omega
        rw [hmod, rotMod521_lr (by omega) hs1]))
    · right; refine ⟨⟨15, by omega⟩, Or.inr ⟨⟨14, by omega⟩, by rw [Nat.testBit_two_pow_sub_one]; simp,
        congrArg (Fin.natAdd 521) (Fin.ext (by dsimp))⟩, rfl⟩
  · rintro (⟨i, (⟨i', hi', heq⟩ | ⟨j', _, heq⟩), rfl⟩ | ⟨j, (⟨i', _, heq⟩ | ⟨j', hj', heq⟩), rfl⟩)
    · have hv : (i.1 + 521 - s1) % 521 = i'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      have hi_eq : i.1 = (i'.1 + 1 + s.1) % 521 := by
        have h := mod521_shift_eq_of_sub hs1 i.isLt i'.isLt hv
        have hmod : (i'.1 + s1) % 521 = (i'.1 + 1 + s.1) % 521 := by
          dsimp only [s1]; rw [Nat.add_mod_mod]; congr 1; omega
        omega
      by_cases h518 : i'.1 = 518
      · right; left; unfold pluckerV; exact congrArg (Fin.castAdd 521) (Fin.ext (by simp [h518, hi_eq]))
      · left; refine ⟨⟨i'.1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show i'.1 < 518 by omega, ↓reduceIte]
        exact congrArg (Fin.castAdd 521) (Fin.ext hi_eq.symm)
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv : (j.1 + 521 - 1) % 521 = j'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj'
      have hj_eq : j.1 = j'.1 + 1 := by
        have := mod521_shift_eq_of_sub (by omega : 1 < 521) j.isLt j'.isLt hv
        rwa [Nat.mod_eq_of_lt (by omega : j'.1 + 1 < 521)] at this
      by_cases h14 : j'.1 = 14
      · right; right; unfold pluckerV; exact congrArg (Fin.natAdd 521) (Fin.ext (by dsimp; omega))
      · left; refine ⟨⟨518 + j'.1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show ¬ (518 + j'.1 < 518) by omega, ↓reduceIte]
        exact congrArg (Fin.natAdd 521) (Fin.ext (by
          dsimp; rw [show 518 + j'.1 - 517 = j'.1 + 1 by omega, Nat.mod_eq_of_lt (by omega), hj_eq]))

private lemma pluckerF01_dot_zero (s : Fin 521) (c : Fin 521 → ZMod 2)
    (hcsum0 : ∑ j : Fin 521, c j = 0) :
    ∑ j : Fin 521, c j * faceRow (pluckerFace s 0 1) p521MulBits j = 0 := by
  have h14_lt : (2 : ℕ) ^ 14 - 1 < 2 ^ 521 := by
    have : (2 : ℕ) ^ 14 < 2 ^ 521 := pow_lt_pow_right₀ (by norm_num) (by norm_num); omega
  have h14_val : ∀ z ∈ facePoints (rectFace 521 520 0 (2 ^ 14 - 1)), ValidP521Pair z := by
    intro z hz
    rw [rectFace_mem_iff (by omega) (two_pow_pos_521 521) h14_lt (by simp)] at hz
    rcases hz with ⟨hx_lt, y', _, hy'_sub, hy_eq⟩; rw [zero_add] at hy_eq
    have hy_lt14 : y' < 2 ^ 14 := by
      rw [land_two_pow_sub_one_eq_mod] at hy'_sub; rw [← hy'_sub]; exact Nat.mod_lt _ (two_pow_pos_521 14)
    have h14_lt_p : 2 ^ 14 < p521Mod :=
      lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 14 < 520)) two_pow_520_lt_p521Mod
    exact ⟨lt_trans hx_lt two_pow_520_lt_p521Mod, by change yVal z < p521Mod; rw [hy_eq]; exact lt_trans hy_lt14 h14_lt_p⟩
  have hconst : ∀ b : Fin 521,
      faceRow (rectFace 521 520 0 (2 ^ 14 - 1)) p521MulBits b =
        ∑ y ∈ Finset.Icc (1 : ℕ) (2 ^ 14 - 1), qnrBit521 (y : ZMod p521_p) := by
    intro b; unfold p521MulBits
    rw [faceRow_rectFace_modMulBits (by omega) (two_pow_pos_521 521) h14_lt (by simp)]
    have hfilt : (Finset.range (2 ^ 521)).filter (fun y' => Nat.land y' (2 ^ 14 - 1) = y') =
        Finset.range (2 ^ 14) := by
      ext y'; simp only [Finset.mem_filter, Finset.mem_range, land_two_pow_sub_one_eq_mod]
      have h14_lt2 : (2 : ℕ) ^ 14 < 2 ^ 521 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
      exact ⟨fun ⟨_, hm⟩ => hm ▸ Nat.mod_lt _ (two_pow_pos_521 14), fun hy => ⟨lt_trans hy h14_lt2, Nat.mod_eq_of_lt hy⟩⟩
    rw [hfilt]
    have hsp : Finset.range (2 ^ 14) = insert 0 (Finset.Icc 1 (2 ^ 14 - 1)) := by
      ext y; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      have : 1 ≤ (2 : ℕ) ^ 14 := two_pow_pos_521 14; omega
    rw [hsp, Finset.sum_insert (by simp)]
    simp only [add_zero, mul_zero, Nat.zero_mod, bitZ2_zero, Finset.sum_const_zero, zero_add]
    have h14_lt_p : 2 ^ 14 < p521Mod :=
      lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 14 < 520)) two_pow_520_lt_p521Mod
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [Finset.mem_Icc] at hy
    exact p521_gauss_lemma_all_bits hy.1 (by omega) b
  rw [pluckerF01_eq]
  simp_rw [faceRow_rotCoordFace521 s ⟨1, by omega⟩ _ (rectFace_base_zero 520 (2 ^ 14 - 1)) h14_val, hconst]
  rw [← Finset.sum_mul, hcsum0, zero_mul]

private lemma orth_of_span_range {ι : Type*} {n : ℕ} (f : ι → Fin n → ZMod 2)
    (c : Fin n → ZMod 2) (hgen : ∀ i, ∑ k : Fin n, c k * f i k = 0)
    (hspan : Submodule.span (ZMod 2) (Set.range f) = ⊤) :
    ∀ j : Fin n, c j = 0 := by
  intro j
  have hmem : Pi.single j (1 : ZMod 2) ∈ Submodule.span (ZMod 2) (Set.range f) := by
    rw [hspan]; trivial
  have horth : ∀ v ∈ Submodule.span (ZMod 2) (Set.range f), ∑ k : Fin n, c k * v k = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => ∑ k : Fin n, c k * v k = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩; exact hgen i
    · simp
    · intro x y _ _ hx hy; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro a x _ hx; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, hx, mul_zero]
  have hj := horth _ hmem
  rw [Finset.sum_eq_single j] at hj
  · simpa using hj
  · intro k _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **RECORD 1A — Strictly Beyond Boyar–Find on Literal `NIST P-521` Modular Multiplication (`1,054 ≤ MC`, Valid Pairs):**
Every unrestricted arbitrary-depth AND/XOR/1 circuit computing `(x * y) mod (2^521 - 1)` on
canonical valid pairs `0 ≤ x, y < 2^521 - 1` requires at least **`1,054`** AND gates
(`D + r - 1 = 534 + 521 - 1 = 1,054`, strictly surpassing Track 38's `1,053`!). -/
theorem p521_modMul_mc_ge_1054_on_valid (C : Track38.MCCircuit (521 + 521) 521)
    (hC : C.computesOn ValidP521Pair p521MulBits) :
    1054 ≤ C.mcSize := by
  have hpl : 534 + 521 - 1 ≤ C.mcSize := by
    refine mc_ge_add_sub_one_of_plucker_obstruction (D := 534) (by omega) (by omega)
      ValidP521Pair p521MulBits p521RotFace15 p521RotFace15_dim' p521RotFace15_valid'
      p521_k15_faces_full_span ?_ C hC
    intro c hc_ne hG0
    obtain ⟨hGdim, hGval, hGrow⟩ := p521_half_k15_faceRow_eq_one
    have hcsum0 : ∑ j : Fin 521, c j = 0 := by
      have h0 := hG0 (rectFace 521 520 0 (2 ^ 15 - 1)) (by omega) hGval
      simp only [hGrow, mul_one] at h0; exact h0
    let u : Fin 521 → ZMod 2 := fun s =>
      ∑ j : Fin 521, c j * bitZ2 (P521Cert15.rotL521 P521Cert15.p521QuarterVal15 s.1) j.1
    have hu_eq : ∀ s : Fin 521, u s = ∑ j : Fin 521, c j * faceRow (p521RotFace15 s) p521MulBits j :=
      fun s => Finset.sum_congr rfl fun j _ => by rw [p521RotFace15_faceRow']
    have hex_s : ∃ s : Fin 521,
        u s * u ⟨(s.1 + 2) % 521, Nat.mod_lt _ (by omega)⟩ +
          u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ = 1 := by
      by_contra hall
      push Not at hall
      have hrel : ∀ s : Fin 521,
          u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ =
            u s * u ⟨(s.1 + 2) % 521, Nat.mod_lt _ (by omega)⟩ := by
        intro s
        have h0 : u s * u ⟨(s.1 + 2) % 521, Nat.mod_lt _ (by omega)⟩ +
            u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ = 0 := by
          rcases Track38.z2_eq_zero_or_one (u s * u ⟨(s.1 + 2) % 521, Nat.mod_lt _ (by omega)⟩ +
              u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩) with h | h
          · exact h
          · exact absurd h (hall s)
        have hadd := congrArg (· + u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩) h0
        simpa [add_assoc] using hadd.symm
      by_cases hex0 : ∃ s₀ : Fin 521, u s₀ = 0
      · obtain ⟨s₀, hs₀⟩ := hex0
        have hall0_step : ∀ k : ℕ, u ⟨(s₀.1 + k) % 521, Nat.mod_lt _ (by omega)⟩ = 0 := by
          intro k
          induction k with
          | zero => simpa [Nat.mod_eq_of_lt s₀.isLt] using hs₀
          | succ k ih =>
              have h1 := hrel ⟨(s₀.1 + k) % 521, Nat.mod_lt _ (by omega)⟩
              have hfin : (⟨((s₀.1 + k) % 521 + 1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) =
                  ⟨(s₀.1 + (k + 1)) % 521, Nat.mod_lt _ (by omega)⟩ := by
                ext; dsimp; rw [Nat.mod_add_mod, add_assoc]
              rw [hfin, ih, zero_mul] at h1; exact h1
        have hall0 : ∀ s : Fin 521, ∑ j : Fin 521, c j * faceRow (p521RotFace15 s) p521MulBits j = 0 := by
          intro s; rw [← hu_eq s]
          have hfin : s = ⟨(s₀.1 + (s.1 + 521 - s₀.1)) % 521, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp; have hs0 := s₀.isLt; have hsi := s.isLt
            rw [show s₀.1 + (s.1 + 521 - s₀.1) = s.1 + 521 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hsi]
          rw [hfin]; exact hall0_step _
        apply hc_ne; funext j
        exact orth_of_span_range (fun s => faceRow (p521RotFace15 s) p521MulBits) c hall0 p521_k15_faces_full_span j
      · push Not at hex0
        have hall1 : ∀ s : Fin 521, u s = 1 := fun s => by
          rcases Track38.z2_eq_zero_or_one (u s) with h | h
          · exact absurd h (hex0 s)
          · exact h
        let c' : Fin 521 → ZMod 2 := fun j => c j + 1
        have hrot_wt : ∀ s : Fin 521,
            ∑ j : Fin 521, faceRow (p521RotFace15 s) p521MulBits j = 1 := by
          intro s
          simp_rw [p521RotFace15_faceRow' s, bitZ2_rotL521 p521QuarterVal15_lt' s.isLt (Fin.isLt _)]
          rw [← p521QuarterVal15_odd_weight]
          refine Finset.sum_bij (fun j _ => ⟨(j.1 + 521 - s.1) % 521, Nat.mod_lt _ (by omega)⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ _ j₂ _ h => by
              ext; have h1 := rotMod521_il j₁.isLt s.isLt; have h2 := rotMod521_il j₂.isLt s.isLt
              have hv : (j₁.1 + 521 - s.1) % 521 = (j₂.1 + 521 - s.1) % 521 := congrArg Fin.val h
              rw [hv] at h1; omega)
            (fun k _ => ⟨⟨(k.1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _,
              Fin.ext (rotMod521_lr k.isLt s.isLt)⟩)
            (fun _ _ => rfl)
        have hc'_orth_gen : ∀ s : Fin 521,
            ∑ j : Fin 521, c' j * faceRow (p521RotFace15 s) p521MulBits j = 0 := by
          intro s
          simp only [c', add_mul, one_mul, Finset.sum_add_distrib, ← hu_eq s, hall1 s, hrot_wt s]
          decide
        have hc'_zero : ∀ j : Fin 521, c' j = 0 :=
          orth_of_span_range (fun s => faceRow (p521RotFace15 s) p521MulBits) c' hc'_orth_gen p521_k15_faces_full_span
        have hc_all1 : ∀ j : Fin 521, c j = 1 := fun j => by
          have h := hc'_zero j; dsimp only [c'] at h
          rcases Track38.z2_eq_zero_or_one (c j) with h0 | h1
          · rw [h0] at h; exact absurd h (by decide)
          · exact h1
        have h521 : (∑ j : Fin 521, c j) = 1 := by simp_rw [hc_all1]; simp; decide
        rw [h521] at hcsum0; exact absurd hcsum0 (by decide)
    obtain ⟨s, hs⟩ := hex_s
    refine ⟨pluckerA s, pluckerV s, pluckerFace s, pluckerFace_valid_and_equiv s, ?_⟩
    dsimp only
    have hbi_face : ∀ (sx sy : Fin 521) (b : Fin 521),
        faceRow (rotCoordFace521 sx sy (rectFace 521 519 0 (2 ^ 15 - 1))) p521MulBits b =
          bitZ2 (P521Cert15.rotL521 P521Cert15.p521QuarterVal15 ((sx.1 + sy.1) % 521)) b.1 := by
      intro sx sy b
      rw [faceRow_rotCoordFace521 sx sy _ (rectFace_base_zero 519 (2 ^ 15 - 1)) p521_rect15_valid b,
          p521_k15_quarter_faceRow_eq, bitZ2_rotL521 p521QuarterVal15_lt' (Nat.mod_lt _ (by omega)) b.isLt]
    have hval01 := pluckerF01_dot_zero s c hcsum0
    have hval02 : ∑ j : Fin 521, c j * faceRow (pluckerFace s 0 2) p521MulBits j = u s := by
      rw [pluckerF02_eq]; simp_rw [hbi_face]; simp [u, Nat.mod_eq_of_lt s.isLt]
    have hval12 : ∑ j : Fin 521, c j * faceRow (pluckerFace s 1 2) p521MulBits j =
        u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ := by
      rw [pluckerF12_eq]; simp_rw [hbi_face]
      simp [u, Nat.mod_eq_of_lt (Nat.mod_lt (s.1 + 1) (by norm_num : 0 < 521))]
    have hval03 : ∑ j : Fin 521, c j * faceRow (pluckerFace s 0 3) p521MulBits j =
        u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ := by
      rw [pluckerF03_eq]; simp_rw [hbi_face]; rfl
    have hval13 : ∑ j : Fin 521, c j * faceRow (pluckerFace s 1 3) p521MulBits j =
        u ⟨(s.1 + 2) % 521, Nat.mod_lt _ (by omega)⟩ := by
      rw [pluckerF13_eq]; simp_rw [hbi_face]
      have hmod : ((s.1 + 1) % 521 + 1) % 521 = (s.1 + 2) % 521 := by rw [Nat.mod_add_mod, add_assoc]
      simp [u, hmod]
    rw [hval01, hval02, hval13, hval03, hval12, zero_mul, zero_add, Track38.z2_mul_self]
    exact hs
  omega

/-- **RECORD 1B — Strictly Beyond Boyar–Find on Literal `NIST P-521` Modular Multiplication (`1,054 ≤ B₂ NL`, Valid Pairs):** -/
theorem p521_modMul_b2_nl_ge_1054_on_valid (B : Track38.B2Circuit (521 + 521) 521)
    (hB : B.computesOn ValidP521Pair p521MulBits) :
    1054 ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  exact p521_modMul_mc_ge_1054_on_valid (b2Circuit_to_mcCircuit B) (b2Circuit_to_mcCircuit_computesOn B hB)

/-- **RECORD 1C — Unconditional `1,054 ≤ binaryGateCount C` on Canonical `NIST P-521` `MulMod` (`Cslib` De Morgan `BoolCircuit`):** -/
theorem p521_modMul_bool_binary_ge_1054_on_valid (C : BoolCircuit (521 + 521) 521)
    (hC : ∀ z, ValidP521Pair z → evalBool C z = p521MulBits z) :
    1054 ≤ binaryGateCount C := by
  have hn : 0 < 521 + 521 := by decide
  let B := boolCircuitToT38B2 hn C
  have hB : B.computesOn ValidP521Pair p521MulBits := fun z hz => by
    rw [boolCircuitToT38B2_eval hn C z]; exact hC z hz
  have hnl := p521_modMul_b2_nl_ge_1054_on_valid B hB
  rwa [boolCircuitToT38B2_nl_eq_binaryGateCount hn C] at hnl

end Section1BeyondBF1054

/-! ## Section 2: Multi-Output Vector-Drop Markov Theorem & Universal-Max De Morgan `BoolCircuit` Sizes (`1,065` MulMod, `1,050` AddMod, `535` SquareMod) -/

section Section2VectorMarkov

/-- Vector drop predicate: `true` iff some output bit `j : Fin r` drops `true → false` from `x` to `y`. -/
def hasVecDrop {m r : ℕ} (F : (Fin m → Bool) → Fin r → Bool) (x y : Fin m → Bool) : Bool :=
  (List.finRange r).any fun j => F x j && !(F y j)

private lemma hasVecDrop_eq_true_iff {m r : ℕ} (F : (Fin m → Bool) → Fin r → Bool) (x y : Fin m → Bool) :
    hasVecDrop F x y = true ↔ ∃ j : Fin r, F x j = true ∧ F y j = false := by
  unfold hasVecDrop
  simp [List.any_eq_true]

/-- Count vector decreases along a list of inputs `xs`. -/
def countVecDrops {m r : ℕ} (F : (Fin m → Bool) → Fin r → Bool) : List (Fin m → Bool) → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if hasVecDrop F x y then 1 else 0) + countVecDrops F (y :: rest)

/-- Fast pure-`ℕ` vector-drop counter using bitwise `Nat.lor a b != b` (`a` is not a submask of `b`). -/
def countVecDropsNat (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if Nat.lor (f x) (f y) != f y then 1 else 0) + countVecDropsNat f (y :: rest)

private lemma lor_ne_right_iff_exists_drop (a b : ℕ) :
    (Nat.lor a b != b) = true ↔ ∃ k : ℕ, a.testBit k = true ∧ b.testBit k = false := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    by_contra hall; push Not at hall
    apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_lor]
    cases ha : a.testBit k
    · simp
    · have hb : b.testBit k = true := by
        cases hb' : b.testBit k
        · exact absurd hb' (hall k ha)
        · rfl
      simp [hb]
  · rintro ⟨k, ha, hb⟩ heq
    have hk := congrArg (fun n => n.testBit k) heq
    rw [testBit_lor, ha, hb] at hk; exact Bool.noConfusion hk

private theorem countVecDrops_congr {m r : ℕ} {F G : (Fin m → Bool) → Fin r → Bool}
    (xs : List (Fin m → Bool)) (h : ∀ x ∈ xs, F x = G x) :
    countVecDrops F xs = countVecDrops G xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
          simp only [countVecDrops]
          have hd : hasVecDrop F a b = hasVecDrop G a b := by
            unfold hasVecDrop; simp [h a (by simp), h b (by simp)]
          rw [hd, ih (fun z hz => h z (by simp [hz]))]

private theorem countVecDrops_eq_zero_of_monotone {m r : ℕ} {F : (Fin m → Bool) → Fin r → Bool}
    (hmono : ∀ j : Fin r, ∀ x y : Fin m → Bool, (∀ i, x i ≤ y i) → F x j ≤ F y j) :
    ∀ xs : List (Fin m → Bool), isMonoChain xs → countVecDrops F xs = 0
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, hch => by
      have h0 : hasVecDrop F x y = false := by
        cases h : hasVecDrop F x y
        · rfl
        · obtain ⟨j, hx, hy⟩ := (hasVecDrop_eq_true_iff F x y).mp h
          have hle := hmono j x y hch.1
          rw [hx, hy] at hle; exact absurd (hle rfl) (by decide)
      simp only [countVecDrops, h0, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact countVecDrops_eq_zero_of_monotone hmono (y :: rest) hch.2

private theorem countVecDrops_append_le {m r : ℕ} (F : (Fin m → Bool) → Fin r → Bool) :
    ∀ (l₁ l₂ : List (Fin m → Bool)),
      countVecDrops F (l₁ ++ l₂) ≤ countVecDrops F l₁ + countVecDrops F l₂ + 1
  | [], l₂ => by simp [countVecDrops]
  | [x], l₂ => by
      cases l₂ with
      | nil => simp [countVecDrops]
      | cons y rest => simp only [List.singleton_append, countVecDrops]; split_ifs <;> omega
  | x :: y :: rest, l₂ => by
      have ih := countVecDrops_append_le F (y :: rest) l₂
      simp only [List.cons_append, countVecDrops] at ih ⊢; omega

private theorem trace_gate_last_eq' {m g : ℕ} (P : Program Boolean.signature m g)
    (line : Line Boolean.signature m g) (x : Fin m → Bool) :
    (P.gate line).trace Boolean.interpretation x (.gate (Fin.last g)) =
      Boolean.interpretation line.op (fun idx => P.trace Boolean.interpretation x (line.wires idx)) := by
  simp [Line.eval, Program.trace]; rfl

private theorem replaceLineWithConst_eval_at' {m : ℕ} :
    ∀ {g : ℕ} (p : Program Boolean.signature m g) (u : Fin g) (b : Bool) (x : Fin m → Bool),
      p.eval Boolean.interpretation x u = b →
      (replaceLineWithConst p u b).eval Boolean.interpretation x =
        p.eval Boolean.interpretation x
  | 0, .empty, u, _, _, _ => Fin.elim0 u
  | _ + 1, .gate p line, u, b, x, hev => by
      cases u using Fin.lastCases with
      | last =>
          funext v; cases v using Fin.lastCases with
          | last =>
              rw [Program.eval_gate_last] at hev
              simp only [replaceLineWithConst, Fin.lastCases_last, Program.eval_gate_last]
              exact hev.symm
          | cast _ => simp [replaceLineWithConst]
      | cast u' =>
          rw [Program.eval_gate_castSucc] at hev
          have ih := replaceLineWithConst_eval_at' p u' b x hev
          funext v; cases v using Fin.lastCases with
          | last => simp only [replaceLineWithConst, Fin.lastCases_castSucc, Program.eval_gate_last, ih]
          | cast v' =>
              simp only [replaceLineWithConst, Fin.lastCases_castSucc, Program.eval_gate_castSucc]
              exact congrFun ih v'

private theorem replaceLineWithConst_lines_op_ne' {m : ℕ} :
    ∀ {g : ℕ} (p : Program Boolean.signature m g) (u v : Fin g) (b : Bool),
      v ≠ u → ((replaceLineWithConst p u b).lines v).op = (p.lines v).op
  | 0, .empty, u, _, _, _ => Fin.elim0 u
  | _ + 1, .gate p line, u, v, b, hne => by
      cases u using Fin.lastCases with
      | last =>
          cases v using Fin.lastCases with
          | last => exact absurd rfl hne
          | cast _ => simp [replaceLineWithConst]
      | cast u' =>
          cases v using Fin.lastCases with
          | last => simp [replaceLineWithConst]
          | cast v' =>
              have hne' : v' ≠ u' := fun h => hne (by rw [h])
              simp only [replaceLineWithConst, Fin.lastCases_castSucc, Program.lines_gate_castSucc,
                Line.mapWires_op]
              exact replaceLineWithConst_lines_op_ne' p u' v' b hne'

private theorem programNotGateCount_replaceLineWithConst' {m g : ℕ}
    (P : Program Boolean.signature m g) (u : Fin g) (b : Bool)
    (hnot : (P.lines u).op = .not) :
    programNotGateCount (replaceLineWithConst P u b) + 1 = programNotGateCount P := by
  unfold programNotGateCount
  have hu_mem : u ∈ programNotGates P := by
    simp only [programNotGates, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hnot]; rfl
  have heq : programNotGates (replaceLineWithConst P u b) = (programNotGates P).erase u := by
    ext v
    by_cases hvu : v = u
    · subst hvu
      simp only [programNotGates, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
      rw [replaceLineWithConst_lines_op]; simp [isNotOp]
    · simp only [programNotGates, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq, hvu, not_false_eq_true, true_and,
        replaceLineWithConst_lines_op_ne' P u v b hvu]
  rw [heq, Finset.card_erase_of_mem hu_mem]
  have hpos : 0 < (programNotGates P).card := Finset.card_pos.mpr ⟨u, hu_mem⟩
  omega

private theorem eval_monotone_of_no_not_lt' {m : ℕ} :
    ∀ {g : ℕ} (P : Program Boolean.signature m g) (k : ℕ),
      (∀ v : Fin g, v.val < k → (P.lines v).op ≠ .not) →
      ∀ (x y : Fin m → Bool), (∀ i, x i ≤ y i) →
        ∀ (w : Wire m g), (match w with | .input _ => True | .gate v => v.val < k) →
          P.trace Boolean.interpretation x w ≤ P.trace Boolean.interpretation y w
  | 0, .empty, _, _, x, y, hxy, w, _ => by
      cases w with | input a => exact hxy a | gate u => exact Fin.elim0 u
  | g + 1, .gate P line, k, hno, x, y, hxy, w, hwlt => by
      have hno' : ∀ v : Fin g, v.val < k → (P.lines v).op ≠ .not := fun v hv => by
        simpa [Program.lines_gate_castSucc] using hno v.castSucc hv
      refine Wire.lastCases ?_ (fun u => ?_) w hwlt
      · intro hglt
        have hnot_last : line.op ≠ .not := by simpa [Program.lines_gate_last] using hno (Fin.last g) hglt
        have hwire_lt : ∀ idx : Fin (Boolean.signature.Arity line.op),
            match line.wires idx with | .input _ => True | .gate v => v.val < k := fun idx => by
          cases hw : line.wires idx with | input _ => trivial | gate v => exact lt_trans v.isLt hglt
        rcases line with ⟨op, wires⟩
        cases op with
        | const _ => rw [trace_gate_last_eq', trace_gate_last_eq']; exact le_refl _
        | not => exact absurd rfl hnot_last
        | and =>
            have h0 := eval_monotone_of_no_not_lt' P k hno' x y hxy (wires 0) (hwire_lt 0)
            have h1 := eval_monotone_of_no_not_lt' P k hno' x y hxy (wires 1) (hwire_lt 1)
            simp only [trace_gate_last_eq', Boolean.interpretation]; revert h0 h1
            cases P.trace Boolean.interpretation x (wires 0) <;>
              cases P.trace Boolean.interpretation x (wires 1) <;>
              cases P.trace Boolean.interpretation y (wires 0) <;>
              cases P.trace Boolean.interpretation y (wires 1) <;> decide
        | or =>
            have h0 := eval_monotone_of_no_not_lt' P k hno' x y hxy (wires 0) (hwire_lt 0)
            have h1 := eval_monotone_of_no_not_lt' P k hno' x y hxy (wires 1) (hwire_lt 1)
            simp only [trace_gate_last_eq', Boolean.interpretation]; revert h0 h1
            cases P.trace Boolean.interpretation x (wires 0) <;>
              cases P.trace Boolean.interpretation x (wires 1) <;>
              cases P.trace Boolean.interpretation y (wires 0) <;>
              cases P.trace Boolean.interpretation y (wires 1) <;> decide
      · intro hult
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        exact eval_monotone_of_no_not_lt' P k hno' x y hxy u (by cases u <;> exact hult)

private theorem list_split_monotone_bool' {m : ℕ}
    (h : (Fin m → Bool) → Bool)
    (hmono : ∀ a b : Fin m → Bool, (∀ i, a i ≤ b i) → h a ≤ h b) :
    ∀ xs : List (Fin m → Bool), isMonoChain xs →
      ∃ l₁ l₂ : List (Fin m → Bool),
        xs = l₁ ++ l₂ ∧ isMonoChain l₁ ∧ isMonoChain l₂ ∧
        (∀ x ∈ l₁, h x = false) ∧ (∀ x ∈ l₂, h x = true)
  | [], _ => ⟨[], [], rfl, trivial, trivial, by simp, by simp⟩
  | [x], _ => by
      cases hx : h x
      · exact ⟨[x], [], by simp, trivial, trivial, by simp [hx], by simp⟩
      · exact ⟨[], [x], by simp, trivial, trivial, by simp, by simp [hx]⟩
  | x :: y :: rest, hch => by
      obtain ⟨l₁, l₂, hcat, hc1, hc2, hf, ht⟩ := list_split_monotone_bool' h hmono (y :: rest) hch.2
      cases hx : h x
      · cases l₁ with
        | nil =>
            refine ⟨[x], y :: rest, rfl, trivial, hch.2, by simp [hx], ?_⟩
            rw [hcat]; simpa using ht
        | cons z zs =>
            have hzy : z = y := by have := congrArg List.head? hcat; simpa using this.symm
            subst hzy
            refine ⟨x :: z :: zs, l₂, by simp [hcat], ⟨hch.1, hc1⟩, hc2, ?_, ht⟩
            intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
            · exact hx
            · exact hf a ha'
      · have hy : h y = true := by
          have hle := hmono x y hch.1; rw [hx] at hle
          cases h' : h y
          · rw [h'] at hle; exact absurd (hle rfl) (by decide)
          · rfl
        have hl1_nil : l₁ = [] := by
          cases l₁ with
          | nil => rfl
          | cons z zs =>
              have hzy : z = y := by have := congrArg List.head? hcat; simpa using this.symm
              subst hzy; have hzf := hf z (by simp); rw [hy] at hzf; exact Bool.noConfusion hzf
        subst hl1_nil; simp only [List.nil_append] at hcat
        refine ⟨[], x :: y :: rest, rfl, trivial, hch, by simp, ?_⟩
        intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
        · exact hx
        · rw [← hcat] at ht; exact ht a ha'

/-- **Multi-Output Markov Inversion-Complexity Theorem (`Program` Form):**
For EVERY Boolean `Program` `P` with `r` `.not` gates, ANY family of output wires `outs : Fin k → Wire m g`,
and ANY monotone chain `xs`, **`countVecDrops (fun x j => P.trace _ x (outs j)) xs + 1 ≤ 2 ^ r`**! -/
theorem program_countVecDrops_le_two_pow_notGateCount {m k : ℕ} :
    ∀ (r : ℕ) {g : ℕ} (P : Program Boolean.signature m g) (outs : Fin k → Wire m g)
      (xs : List (Fin m → Bool)),
      programNotGateCount P = r →
      isMonoChain xs →
      countVecDrops (fun x j => P.trace Boolean.interpretation x (outs j)) xs + 1 ≤ 2 ^ r
  | 0, g, P, outs, xs, hr, hch => by
      have hno : ∀ v : Fin g, v.val < g → (P.lines v).op ≠ .not := fun v _ hvnot => by
        have hvmem : v ∈ programNotGates P := by
          simp only [programNotGates, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hvnot]; rfl
        have hpos : 0 < (programNotGates P).card := Finset.card_pos.mpr ⟨v, hvmem⟩
        change (programNotGates P).card = 0 at hr; omega
      have hmono : ∀ j : Fin k, ∀ x y : Fin m → Bool, (∀ i, x i ≤ y i) →
          P.trace Boolean.interpretation x (outs j) ≤ P.trace Boolean.interpretation y (outs j) :=
        fun j x y hxy => eval_monotone_of_no_not_lt' P g hno x y hxy (outs j)
          (by cases outs j with | input _ => trivial | gate v => exact v.isLt)
      rw [countVecDrops_eq_zero_of_monotone hmono xs hch]; decide
  | r + 1, g, P, outs, xs, hr, hch => by
      have hne : (programNotGates P).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hempty
        change (programNotGates P).card = r + 1 at hr; rw [hempty, Finset.card_empty] at hr; omega
      let u₀ : Fin g := (programNotGates P).min' hne
      have hu₀_mem : u₀ ∈ programNotGates P := Finset.min'_mem _ hne
      have hu₀_not : (P.lines u₀).op = .not := by
        have h := (Finset.mem_filter.mp hu₀_mem).2
        cases hop : (P.lines u₀).op <;> simp [hop, isNotOp] at h ⊢
      have hno_lt : ∀ v : Fin g, v.val < u₀.val → (P.lines v).op ≠ .not := fun v hv hvnot => by
        have hvmem : v ∈ programNotGates P := by
          simp only [programNotGates, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hvnot]; rfl
        have hle : u₀ ≤ v := Finset.min'_le _ v hvmem; change u₀.val ≤ v.val at hle; omega
      have hex_arg : ∃ w₀ : Wire m g,
          (match w₀ with | .input _ => True | .gate v => v.val < u₀.val) ∧
          ∀ x : Fin m → Bool, P.eval Boolean.interpretation x u₀ =
            !(P.trace Boolean.interpretation x w₀) := by
        rcases hlu : P.lines u₀ with ⟨op, wires⟩
        rw [hlu] at hu₀_not; dsimp only at hu₀_not; subst hu₀_not
        refine ⟨wires 0, ?_, fun x => by rw [← Program.lines_eval, hlu]; rfl⟩
        cases hw : wires 0 with
        | input _ => trivial
        | gate v =>
            have hlt := program_lines_gate_lt P u₀
            rw [hlu] at hlt
            exact hlt ⟨0, Nat.zero_lt_one⟩ v hw
      rcases hex_arg with ⟨w₀, hw₀_lt, hu₀_ev⟩
      let hfn : (Fin m → Bool) → Bool := fun x => P.trace Boolean.interpretation x w₀
      have hh_mono : ∀ x y : Fin m → Bool, (∀ i, x i ≤ y i) → hfn x ≤ hfn y :=
        fun x y hxy => eval_monotone_of_no_not_lt' P u₀.val hno_lt x y hxy w₀ hw₀_lt
      obtain ⟨l₁, l₂, hcat, hc1, hc2, hf, ht⟩ := list_split_monotone_bool' hfn hh_mono xs hch
      let P_f := replaceLineWithConst P u₀ true
      let P_t := replaceLineWithConst P u₀ false
      have hr_f : programNotGateCount P_f = r := by
        have := programNotGateCount_replaceLineWithConst' P u₀ true hu₀_not
        dsimp only [P_f]; omega
      have hr_t : programNotGateCount P_t = r := by
        have := programNotGateCount_replaceLineWithConst' P u₀ false hu₀_not
        dsimp only [P_t]; omega
      have heq1 : countVecDrops (fun x j => P.trace Boolean.interpretation x (outs j)) l₁ =
          countVecDrops (fun x j => P_f.trace Boolean.interpretation x (outs j)) l₁ := by
        refine countVecDrops_congr l₁ fun x hx => funext fun j => ?_
        have hu1 : P.eval Boolean.interpretation x u₀ = true := by
          rw [hu₀_ev x]; change (!hfn x) = true; rw [hf x hx]; rfl
        have hev := replaceLineWithConst_eval_at' P u₀ true x hu1
        cases outs j with
        | input _ => rfl
        | gate v => simp only [Program.trace_gateWire, Program.gateFunction_apply, P_f, hev]
      have heq2 : countVecDrops (fun x j => P.trace Boolean.interpretation x (outs j)) l₂ =
          countVecDrops (fun x j => P_t.trace Boolean.interpretation x (outs j)) l₂ := by
        refine countVecDrops_congr l₂ fun x hx => funext fun j => ?_
        have hu1 : P.eval Boolean.interpretation x u₀ = false := by
          rw [hu₀_ev x]; change (!hfn x) = false; rw [ht x hx]; rfl
        have hev := replaceLineWithConst_eval_at' P u₀ false x hu1
        cases outs j with
        | input _ => rfl
        | gate v => simp only [Program.trace_gateWire, Program.gateFunction_apply, P_t, hev]
      have ih1 := program_countVecDrops_le_two_pow_notGateCount r P_f outs l₁ hr_f hc1
      have ih2 := program_countVecDrops_le_two_pow_notGateCount r P_t outs l₂ hr_t hc2
      have hsplit := countVecDrops_append_le (fun x j => P.trace Boolean.interpretation x (outs j)) l₁ l₂
      rw [← hcat, heq1, heq2] at hsplit
      rw [pow_succ']
      omega

/-- **Multi-Output Markov Inversion-Complexity Theorem (`BoolCircuit` Form):** -/
theorem markov_vecDrops_le_two_pow_notGateCount {m k : ℕ} (C : BoolCircuit m k)
    (F : (Fin m → Bool) → Fin k → Bool) (xs : List (Fin m → Bool))
    (hch : isMonoChain xs) (hagree : ∀ x ∈ xs, evalBool C x = F x) :
    countVecDrops F xs + 1 ≤ 2 ^ (notGateCount C) := by
  have h := program_countVecDrops_le_two_pow_notGateCount (notGateCount C) C.program C.outputs xs rfl hch
  have heq : countVecDrops (fun x j => C.program.trace Boolean.interpretation x (C.outputs j)) xs =
      countVecDrops F xs := countVecDrops_congr xs fun x hx => hagree x hx
  rwa [heq] at h

private theorem countVecDrops_map_nat_eq {m r : ℕ} (F : (Fin m → Bool) → Fin r → Bool)
    (g : ℕ → ℕ) (emb : ℕ → (Fin m → Bool)) (ns : List ℕ)
    (hbound : ∀ x ∈ ns, g x < 2 ^ r)
    (hagree : ∀ x ∈ ns, ∀ j : Fin r, F (emb x) j = (g x).testBit j.1) :
    countVecDrops F (ns.map emb) = countVecDropsNat g ns := by
  induction ns with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
          simp only [List.map_cons, countVecDrops, countVecDropsNat] at ih ⊢
          have hbit : hasVecDrop F (emb a) (emb b) = (Nat.lor (g a) (g b) != g b) := by
            apply Bool.eq_iff_iff.mpr
            rw [hasVecDrop_eq_true_iff, lor_ne_right_iff_exists_drop]
            constructor
            · rintro ⟨j, hja, hjb⟩
              exact ⟨j.1, by rwa [← hagree a (by simp) j], by rwa [← hagree b (by simp) j]⟩
            · rintro ⟨k, hka, hkb⟩
              have hkr : k < r := by
                by_contra hge
                have hpow : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_of_not_lt hge)
                have hlt := lt_of_lt_of_le (hbound a (by simp)) hpow
                rw [Nat.testBit_lt_two_pow hlt] at hka; exact Bool.noConfusion hka
              exact ⟨⟨k, hkr⟩, by rw [hagree a (by simp)]; exact hka, by rw [hagree b (by simp)]; exact hkb⟩
          rw [hbit, ih (fun z hz => hbound z (by simp [hz])) (fun z hz => hagree z (by simp [hz]))]

private theorem isMonoChain_of_map' {m : ℕ} (emb : ℕ → (Fin m → Bool))
    (hmono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i) :
    ∀ ns : List ℕ, ns.Pairwise (· ≤ ·) → isMonoChain (ns.map emb)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, hp => by
      simp only [List.map_cons, isMonoChain]
      exact ⟨hmono a b ((List.pairwise_cons.mp hp).1 b (by simp)),
        isMonoChain_of_map' emb hmono (b :: rest) (List.pairwise_cons.mp hp).2⟩

private theorem isMonoChain_of_map_range' {m : ℕ} (N : ℕ) (emb : ℕ → (Fin m → Bool))
    (hmono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i) :
    isMonoChain ((List.range N).map emb) :=
  isMonoChain_of_map' emb hmono (List.range N) (List.pairwise_lt_range.imp fun h => le_of_lt h)

/-! ### 2A. Canonical `NIST P-521` `MulMod` (`ValidP521Pair`): `1,037` Vector Drops ⇒ `11 ≤ notGateCount` & `1,065 ≤ C.size` -/

private theorem mulInterleave_vec_drops :
    countVecDropsNat (fun t => (((2 ^ ((t + 1) / 2 + 1) - 1) * (2 ^ (t / 2 + 1) - 1)) % p521Mod))
      (List.range 1039) = 1037 := by
  unfold p521Mod P521Cert15.p521Mod
  decide +kernel

/-- **RECORD 2A — Unconditional `1,054 ≤ binaryGateCount C ∧ 11 ≤ notGateCount C ∧ 1,065 ≤ C.size`
on Canonical `NIST P-521` Modular Multiplication (`ValidP521Pair`, `Cslib` De Morgan `BoolCircuit`):**
Hits the universal information-theoretic maximum `11` `.not` gates for `1,042`-bit functions and
combines with Record 1C (`1,054`) to beat Shield 36's `1,062` by `+3` gates! -/
theorem p521_modMul_bool_size_ge_1065_on_valid (C : BoolCircuit (521 + 521) 521)
    (hC : ∀ z, ValidP521Pair z → evalBool C z = p521MulBits z) :
    1054 ≤ binaryGateCount C ∧ 11 ≤ notGateCount C ∧ 1065 ≤ C.size := by
  have hbin : 1054 ≤ binaryGateCount C := p521_modMul_bool_binary_ge_1054_on_valid C hC
  let emb : ℕ → (Fin (521 + 521) → Bool) := fun t =>
    Fin.append (natToBits 521 (2 ^ ((t + 1) / 2 + 1) - 1)) (natToBits 521 (2 ^ (t / 2 + 1) - 1))
  have hemb_mono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i := by
    intro a b hab i
    dsimp only [emb]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simp only [Fin.append_left, natToBits_eq_testBit, Nat.testBit_two_pow_sub_one]
      by_cases hi : i₁.1 < (a + 1) / 2 + 1
      · have hi2 : i₁.1 < (b + 1) / 2 + 1 := by omega
        simp [hi, hi2]
      · simp [hi]
    · simp only [Fin.append_right, natToBits_eq_testBit, Nat.testBit_two_pow_sub_one]
      by_cases hi : i₂.1 < a / 2 + 1
      · have hi2 : i₂.1 < b / 2 + 1 := by omega
        simp [hi, hi2]
      · simp [hi]
  have hch : isMonoChain ((List.range 1039).map emb) := isMonoChain_of_map_range' 1039 emb hemb_mono
  have h520_lt := two_pow_520_lt_p521Mod
  have hvalid_t : ∀ t ∈ List.range 1039, ValidP521Pair (emb t) := by
    intro t ht; rw [List.mem_range] at ht
    have hx_lt : 2 ^ ((t + 1) / 2 + 1) - 1 < p521Mod := by
      have : 2 ^ ((t + 1) / 2 + 1) ≤ 2 ^ 520 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hy_lt : 2 ^ (t / 2 + 1) - 1 < p521Mod := by
      have : 2 ^ (t / 2 + 1) ≤ 2 ^ 520 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    unfold ValidP521Pair ValidModMulPair
    have hfst : fstBits (emb t) = natToBits 521 (2 ^ ((t + 1) / 2 + 1) - 1) := by funext i; simp [fstBits, emb]
    have hsnd : sndBits (emb t) = natToBits 521 (2 ^ (t / 2 + 1) - 1) := by
      funext i; dsimp only [sndBits, emb]; exact Fin.append_right _ _ i
    rw [hfst, hsnd, bitsVal_natToBits (lt_trans hx_lt p521Mod_lt), bitsVal_natToBits (lt_trans hy_lt p521Mod_lt)]
    exact ⟨hx_lt, hy_lt⟩
  let g : ℕ → ℕ := fun t => (((2 ^ ((t + 1) / 2 + 1) - 1) * (2 ^ (t / 2 + 1) - 1)) % p521Mod)
  have hbound : ∀ t ∈ List.range 1039, g t < 2 ^ 521 := fun t _ =>
    lt_trans (Nat.mod_lt _ p521Mod_pos) p521Mod_lt
  have hagree_g : ∀ t ∈ List.range 1039, ∀ j : Fin 521, p521MulBits (emb t) j = (g t).testBit j.1 := by
    intro t ht j; rw [List.mem_range] at ht
    have hx_lt : 2 ^ ((t + 1) / 2 + 1) - 1 < 2 ^ 521 := by
      have : 2 ^ ((t + 1) / 2 + 1) ≤ 2 ^ 520 := Nat.pow_le_pow_right (by decide) (by omega)
      have := p521Mod_lt; omega
    have hy_lt : 2 ^ (t / 2 + 1) - 1 < 2 ^ 521 := by
      have : 2 ^ (t / 2 + 1) ≤ 2 ^ 520 := Nat.pow_le_pow_right (by decide) (by omega)
      have := p521Mod_lt; omega
    unfold p521MulBits modMulBits
    have hfst : fstBits (emb t) = natToBits 521 (2 ^ ((t + 1) / 2 + 1) - 1) := by funext i; simp [fstBits, emb]
    have hsnd : sndBits (emb t) = natToBits 521 (2 ^ (t / 2 + 1) - 1) := by
      funext i; dsimp only [sndBits, emb]; exact Fin.append_right _ _ i
    rw [hfst, hsnd, bitsVal_natToBits hx_lt, bitsVal_natToBits hy_lt, natToBits_eq_testBit]
  have hdrops : countVecDrops p521MulBits ((List.range 1039).map emb) = 1037 := by
    rw [countVecDrops_map_nat_eq p521MulBits g emb (List.range 1039) hbound hagree_g]
    exact mulInterleave_vec_drops
  have hmarkov := markov_vecDrops_le_two_pow_notGateCount C p521MulBits ((List.range 1039).map emb) hch
    (fun z hz => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz; exact hC (emb t) (hvalid_t t ht))
  rw [hdrops] at hmarkov
  have hnot : 11 ≤ notGateCount C := by
    by_contra hlt
    have hle : notGateCount C ≤ 10 := by omega
    have hpow : 2 ^ notGateCount C ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hle
    omega
  have hsz := binaryGateCount_add_notGateCount_le_size C
  exact ⟨hbin, hnot, by omega⟩

/-! ### 2B. Modular Field Addition (`p521AddModPBool`): Pure Algebraic `520`-Drop Chain ⇒ `10 ≤ notGateCount` & `1,050 ≤ C.size` -/

private theorem addChain_vec_drops :
    countVecDropsNat (fun t => ((2 ^ t - 1) + 1) % p521_p) (List.range 521) = 520 := by
  have h520 : 2 ^ 520 < p521_p := by rw [← p521Mod_eq_p521_p']; exact two_pow_520_lt_p521Mod
  have hstep : ∀ (n : ℕ), n ≤ 520 →
      countVecDropsNat (fun t => ((2 ^ t - 1) + 1) % p521_p) (List.range (n + 1)) = n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        rw [List.range_succ]
        have hrec : ∀ (l : List ℕ) (a b : ℕ),
            countVecDropsNat (fun t => ((2 ^ t - 1) + 1) % p521_p) (l ++ [a, b]) =
              countVecDropsNat (fun t => ((2 ^ t - 1) + 1) % p521_p) (l ++ [a]) +
                if Nat.lor (((2 ^ a - 1) + 1) % p521_p) (((2 ^ b - 1) + 1) % p521_p) !=
                    (((2 ^ b - 1) + 1) % p521_p) then 1 else 0 := by
          intro l a b
          induction l with
          | nil => simp [countVecDropsNat]
          | cons x tl ihl =>
              cases tl with
              | nil => simp only [List.nil_append, List.cons_append, countVecDropsNat]; omega
              | cons y rest => simp only [List.cons_append, countVecDropsNat] at ihl ⊢; omega
        have hcat : List.range (k + 1) ++ [k + 1] = List.range k ++ [k, k + 1] := by
          rw [List.range_succ, List.append_assoc]; rfl
        rw [hcat, hrec (List.range k) k (k + 1), ← List.range_succ, ih (by omega)]
        have hdrop : (Nat.lor (((2 ^ k - 1) + 1) % p521_p) (((2 ^ (k + 1) - 1) + 1) % p521_p) !=
            (((2 ^ (k + 1) - 1) + 1) % p521_p)) = true := by
          have hk1 : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel (two_pow_pos_521 k)
          have hk2 : (2 ^ (k + 1) - 1) + 1 = 2 ^ (k + 1) := Nat.sub_add_cancel (two_pow_pos_521 (k + 1))
          have hlt1 : 2 ^ k < p521_p := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h520
          have hlt2 : 2 ^ (k + 1) < p521_p := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h520
          rw [hk1, hk2, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, lor_ne_right_iff_exists_drop]
          refine ⟨k, Nat.testBit_two_pow_self, ?_⟩
          rw [Nat.testBit_two_pow]; simp
        rw [hdrop]; rfl
  exact hstep 520 (le_refl 520)

/-- **RECORD 2B — Unconditional `1,040 ≤ binaryGateCount C ∧ 10 ≤ notGateCount C ∧ 1,050 ≤ C.size`
on Literal `NIST P-521` Modular Addition (`p521AddModPBool`, `Cslib` De Morgan `BoolCircuit`):**
Upgrades Shield 33's `1,040` by `+10` via a 100% pure closed-form `520`-drop Markov chain! -/
theorem p521_addModP_bool_size_ge_1050 (C : BoolCircuit 1042 521)
    (hC : ∀ xy : Fin 1042 → Bool, evalBool C xy = p521AddModPBool xy) :
    1040 ≤ binaryGateCount C ∧ 10 ≤ notGateCount C ∧ 1050 ≤ C.size := by
  have hbin : 1040 ≤ binaryGateCount C := (p521_addModP_b2_and_bool_ge_1040.2 C hC).1
  let emb : ℕ → (Fin 1042 → Bool) := fun t i =>
    if i.1 < 521 then (2 ^ t - 1).testBit i.1 else (1 : ℕ).testBit (i.1 - 521)
  have hemb_mono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i := by
    intro a b hab i; dsimp only [emb]
    split_ifs with hi
    · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
      by_cases h : i.1 < a
      · simp [h, lt_of_lt_of_le h hab]
      · simp [h]
    · exact le_refl _
  have hch : isMonoChain ((List.range 521).map emb) := isMonoChain_of_map_range' 521 emb hemb_mono
  let g : ℕ → ℕ := fun t => ((2 ^ t - 1) + 1) % p521_p
  have hbound : ∀ t ∈ List.range 521, g t < 2 ^ 521 := fun t _ =>
    lt_trans (Nat.mod_lt _ p521_p_prime.pos) (by unfold p521_p; have := two_pow_pos_521 521; omega)
  have hagree_g : ∀ t ∈ List.range 521, ∀ j : Fin 521, p521AddModPBool (emb t) j = (g t).testBit j.1 := by
    intro t ht j; rw [List.mem_range] at ht
    have hx_lt : 2 ^ t - 1 < 2 ^ 521 := by
      have : 2 ^ t ≤ 2 ^ 520 := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ 520 < 2 ^ 521 := Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    have h1_lt : 1 < 2 ^ 521 := by
      have := two_lt_p521_p; unfold p521_p at this; omega
    unfold p521AddModPBool encodeNat
    have hdx : decodeNat (fun i : Fin 521 => emb t ⟨i.1, by omega⟩) = 2 ^ t - 1 := by
      have heq : (fun i : Fin 521 => emb t ⟨i.1, by omega⟩) = encodeNat 521 (2 ^ t - 1) := by
        funext i; simp [emb, encodeNat, i.isLt]
      rw [heq, decodeNat_encodeNat 521 _ hx_lt]
    have hdy : decodeNat (fun i : Fin 521 => emb t ⟨521 + i.1, by omega⟩) = 1 := by
      have heq : (fun i : Fin 521 => emb t ⟨521 + i.1, by omega⟩) = encodeNat 521 1 := by
        funext i; simp [emb, encodeNat, show ¬ (521 + i.1 < 521) by omega]
      rw [heq, decodeNat_encodeNat 521 1 h1_lt]
    rw [hdx, hdy]
  have hdrops : countVecDrops p521AddModPBool ((List.range 521).map emb) = 520 := by
    rw [countVecDrops_map_nat_eq p521AddModPBool g emb (List.range 521) hbound hagree_g]
    exact addChain_vec_drops
  have hmarkov := markov_vecDrops_le_two_pow_notGateCount C p521AddModPBool ((List.range 521).map emb) hch
    (fun xy _ => hC xy)
  rw [hdrops] at hmarkov
  have hnot : 10 ≤ notGateCount C := by
    by_contra hlt
    have hle : notGateCount C ≤ 9 := by omega
    have hpow : 2 ^ notGateCount C ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hle
    omega
  have hsz := binaryGateCount_add_notGateCount_le_size C
  exact ⟨hbin, hnot, by omega⟩

/-! ### 2C. Unary `521 → 521` Modular Squaring (`p521SquareModPBool`): `519` Vector Drops ⇒ `10 ≤ notGateCount` & `535 ≤ C.size` -/

private theorem sqChain_vec_drops :
    countVecDropsNat (fun t => ((2 ^ t - 1) * (2 ^ t - 1)) % p521_p) (List.range 522) = 519 := by
  unfold p521_p
  decide +kernel

/-- **RECORD 2C — Unconditional `525 ≤ binaryGateCount C ∧ 10 ≤ notGateCount C ∧ 535 ≤ C.size`
on Unary `521 → 521` Literal `NIST P-521` Modular Squaring (`p521SquareModPBool`):**
Hits the universal maximum `10` `.not` gates for `521`-bit functions, beating Shield 36's `533` by `+2`! -/
theorem p521_squareModP_bool_size_ge_535 (C : BoolCircuit 521 521)
    (hC : ∀ x : Fin 521 → Bool, evalBool C x = p521SquareModPBool x) :
    525 ≤ binaryGateCount C ∧ 10 ≤ notGateCount C ∧ 535 ≤ C.size := by
  have hbin : 525 ≤ binaryGateCount C := (p521_squareModP_b2_and_bool_ge_525.2 C hC).1
  let emb : ℕ → (Fin 521 → Bool) := fun t => encodeNat 521 (2 ^ t - 1)
  have hemb_mono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i := by
    intro a b hab i; dsimp only [emb, encodeNat]
    rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    by_cases h : i.1 < a
    · simp [h, lt_of_lt_of_le h hab]
    · simp [h]
  have hch : isMonoChain ((List.range 522).map emb) := isMonoChain_of_map_range' 522 emb hemb_mono
  let g : ℕ → ℕ := fun t => ((2 ^ t - 1) * (2 ^ t - 1)) % p521_p
  have hbound : ∀ t ∈ List.range 522, g t < 2 ^ 521 := fun t _ =>
    lt_trans (Nat.mod_lt _ p521_p_prime.pos) (by unfold p521_p; have := two_pow_pos_521 521; omega)
  have hagree_g : ∀ t ∈ List.range 522, ∀ j : Fin 521, p521SquareModPBool (emb t) j = (g t).testBit j.1 := by
    intro t ht j; rw [List.mem_range] at ht
    have ht_lt : 2 ^ t - 1 < 2 ^ 521 := by
      have : 2 ^ t ≤ 2 ^ 521 := Nat.pow_le_pow_right (by decide) (by omega)
      have := two_pow_pos_521 521; omega
    unfold p521SquareModPBool encodeNat
    dsimp only [emb]
    rw [decodeNat_encodeNat 521 (2 ^ t - 1) ht_lt]
  have hdrops : countVecDrops p521SquareModPBool ((List.range 522).map emb) = 519 := by
    rw [countVecDrops_map_nat_eq p521SquareModPBool g emb (List.range 522) hbound hagree_g]
    exact sqChain_vec_drops
  have hmarkov := markov_vecDrops_le_two_pow_notGateCount C p521SquareModPBool ((List.range 522).map emb) hch
    (fun x _ => hC x)
  rw [hdrops] at hmarkov
  have hnot : 10 ≤ notGateCount C := by
    by_contra hlt
    have hle : notGateCount C ≤ 9 := by omega
    have hpow : 2 ^ notGateCount C ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hle
    omega
  have hsz := binaryGateCount_add_notGateCount_le_size C
  exact ⟨hbin, hnot, by omega⟩

end Section2VectorMarkov

/-! ## Section 3: Degree-2 Lyapunov Riesz–Weil Transfer (`q = 3`, `λ = 66141/50000`) Smashing Every `Track 33` `NIST P-521` Record -/

section Section3Deg2LyapunovTrack33

/-- Degree-2 Lyapunov weight `w₂(θ) = 1 + (7/20)|sin(πθ)| - (7/200)sin²(πθ)`. -/
noncomputable def lyapunovW2 (θ : ℝ) : ℝ :=
  1 + (7 / 20 : ℝ) * |Real.sin (Real.pi * θ)| - (7 / 200 : ℝ) * (Real.sin (Real.pi * θ)) ^ 2

private lemma lyapunovW2_ge_one (θ : ℝ) : 1 ≤ lyapunovW2 θ := by
  unfold lyapunovW2
  have hs0 : 0 ≤ |Real.sin (Real.pi * θ)| := abs_nonneg _
  have hs1 : |Real.sin (Real.pi * θ)| ≤ 1 := Real.abs_sin_le_one _
  have hsq : (Real.sin (Real.pi * θ)) ^ 2 = |Real.sin (Real.pi * θ)| ^ 2 := (sq_abs _).symm
  rw [hsq]; nlinarith

private lemma deg2_poly_P0_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 + s) * (1 - (7 / 400 : ℝ) * s) ^ 2 ≤
      ((66141 / 50000 : ℝ) * (1 + (7 / 20 : ℝ) * s - (7 / 200 : ℝ) * s ^ 2) - (7 / 20 : ℝ) * s) ^ 2 := by
  have hident :
      ((66141 / 50000 : ℝ) * (1 + (7 / 20 : ℝ) * s - (7 / 200 : ℝ) * s ^ 2) - (7 / 20 : ℝ) * s) ^ 2 -
        (1 + s) * (1 - (7 / 400 : ℝ) * s) ^ 2 =
      (1874631881 / 2500000000 : ℝ) * (1 - s) ^ 4 +
      4 * (58333348407 / 100000000000 : ℝ) * s * (1 - s) ^ 3 +
      6 * (2425855413941 / 6000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 2 +
      4 * (4201757381041 / 20000000000000 : ℝ) * s ^ 3 * (1 - s) +
      (12081576889 / 100000000000000 : ℝ) * s ^ 4 := by ring
  have hnn : 0 ≤ (1874631881 / 2500000000 : ℝ) * (1 - s) ^ 4 +
      4 * (58333348407 / 100000000000 : ℝ) * s * (1 - s) ^ 3 +
      6 * (2425855413941 / 6000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 2 +
      4 * (4201757381041 / 20000000000000 : ℝ) * s ^ 3 * (1 - s) +
      (12081576889 / 100000000000000 : ℝ) * s ^ 4 := by
    have h1ms : 0 ≤ 1 - s := by linarith
    positivity
  linarith

private lemma deg2_poly_P1_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 + s) * (1 - (7 / 200 : ℝ) * (1 - s / 2)) ^ 2 ≤
      ((66141 / 50000 : ℝ) * (1 + (7 / 20 : ℝ) * s - (7 / 200 : ℝ) * s ^ 2) - (7 / 20 : ℝ)) ^ 2 := by
  have hident :
      ((66141 / 50000 : ℝ) * (1 + (7 / 20 : ℝ) * s - (7 / 200 : ℝ) * s ^ 2) - (7 / 20 : ℝ)) ^ 2 -
        (1 + s) * (1 - (7 / 200 : ℝ) * (1 - s / 2)) ^ 2 =
      (14989832917 / 655360000000000 : ℝ) * (1 - s) +
      (220581749321 / 3276800000000000 : ℝ) * s +
      (s - 5 / 8) ^ 2 * (
        (9916173339947 / 256000000000000 : ℝ) * (1 - s) ^ 2 +
        2 * (4732406247891 / 256000000000000 : ℝ) * s * (1 - s) +
        (2434824474691 / 6400000000000000 : ℝ) * s ^ 2) := by ring
  have hnn : 0 ≤ (14989832917 / 655360000000000 : ℝ) * (1 - s) +
      (220581749321 / 3276800000000000 : ℝ) * s +
      (s - 5 / 8) ^ 2 * (
        (9916173339947 / 256000000000000 : ℝ) * (1 - s) ^ 2 +
        2 * (4732406247891 / 256000000000000 : ℝ) * s * (1 - s) +
        (2434824474691 / 6400000000000000 : ℝ) * s ^ 2) := by
    have h1ms : 0 ≤ 1 - s := by linarith
    positivity
  linarith

/-- **Pointwise Degree-2 Lyapunov Transfer Step (`λ = 66141 / 50000 = 1.32282`):** -/
private lemma lyapunovW2_transfer_step (θ : ℝ) (b : Bool) :
    (if b then
        |Real.sin (Real.pi * (θ / 2))| * lyapunovW2 (θ / 2) +
        |Real.cos (Real.pi * (θ / 2))| * lyapunovW2 (θ / 2 + 1 / 2)
      else
        |Real.cos (Real.pi * (θ / 2))| * lyapunovW2 (θ / 2) +
        |Real.sin (Real.pi * (θ / 2))| * lyapunovW2 (θ / 2 + 1 / 2)) ≤
      (66141 / 50000 : ℝ) * lyapunovW2 θ := by
  set x : ℝ := |Real.sin (Real.pi * (θ / 2))|
  set y : ℝ := |Real.cos (Real.pi * (θ / 2))|
  have hx0 : 0 ≤ x := abs_nonneg _
  have hy0 : 0 ≤ y := abs_nonneg _
  have hpyth : x ^ 2 + y ^ 2 = 1 := by
    dsimp only [x, y]; rw [sq_abs, sq_abs]; exact Real.sin_sq_add_cos_sq _
  set s : ℝ := |Real.sin (Real.pi * θ)|
  have hs_eq : s = 2 * x * y := by
    dsimp only [s, x, y]
    rw [show Real.pi * θ = 2 * (Real.pi * (θ / 2)) by ring, Real.sin_two_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hs0 : 0 ≤ s := abs_nonneg _
  have hs1 : s ≤ 1 := Real.abs_sin_le_one _
  have hxy_sq : (x + y) ^ 2 = 1 + s := by nlinarith
  have hw_half : lyapunovW2 (θ / 2) = 1 + (7 / 20 : ℝ) * x - (7 / 200 : ℝ) * x ^ 2 := by
    unfold lyapunovW2; dsimp only [x]; rw [sq_abs]
  have hw_shift : lyapunovW2 (θ / 2 + 1 / 2) = 1 + (7 / 20 : ℝ) * y - (7 / 200 : ℝ) * y ^ 2 := by
    unfold lyapunovW2; dsimp only [y]
    rw [show Real.pi * (θ / 2 + 1 / 2) = Real.pi * (θ / 2) + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, sq_abs]
  have hw_full : lyapunovW2 θ = 1 + (7 / 20 : ℝ) * s - (7 / 200 : ℝ) * s ^ 2 := by
    unfold lyapunovW2; dsimp only [s]; rw [sq_abs]
  rw [hw_half, hw_shift, hw_full]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlhs : y * (1 + (7 / 20 : ℝ) * x - (7 / 200 : ℝ) * x ^ 2) +
        x * (1 + (7 / 20 : ℝ) * y - (7 / 200 : ℝ) * y ^ 2) =
        (x + y) * (1 - (7 / 400 : ℝ) * s) + (7 / 20 : ℝ) * s := by
      have h3 : x * y ^ 2 + y * x ^ 2 = (x + y) * (x * y) := by ring
      nlinarith
    rw [hlhs]
    have hrhs_nn : 0 ≤ (66141 / 50000 : ℝ) * (1 + (7 / 20 : ℝ) * s - (7 / 200 : ℝ) * s ^ 2) - (7 / 20 : ℝ) * s := by
      nlinarith
    have hsq : ((x + y) * (1 - (7 / 400 : ℝ) * s)) ^ 2 ≤
        ((66141 / 50000 : ℝ) * (1 + (7 / 20 : ℝ) * s - (7 / 200 : ℝ) * s ^ 2) - (7 / 20 : ℝ) * s) ^ 2 := by
      rw [mul_pow, hxy_sq]; exact deg2_poly_P0_nonneg hs0 hs1
    have hle := le_of_sq_le_sq hsq hrhs_nn
    linarith
  · simp only [↓reduceIte]
    have hlhs : x * (1 + (7 / 20 : ℝ) * x - (7 / 200 : ℝ) * x ^ 2) +
        y * (1 + (7 / 20 : ℝ) * y - (7 / 200 : ℝ) * y ^ 2) =
        (x + y) * (1 - (7 / 200 : ℝ) * (1 - s / 2)) + (7 / 20 : ℝ) := by
      have h3 : x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 + y ^ 2 - x * y) := by ring
      nlinarith
    rw [hlhs]
    have hrhs_nn : 0 ≤ (66141 / 50000 : ℝ) * (1 + (7 / 20 : ℝ) * s - (7 / 200 : ℝ) * s ^ 2) - (7 / 20 : ℝ) := by
      nlinarith
    have hsq : ((x + y) * (1 - (7 / 200 : ℝ) * (1 - s / 2))) ^ 2 ≤
        ((66141 / 50000 : ℝ) * (1 + (7 / 20 : ℝ) * s - (7 / 200 : ℝ) * s ^ 2) - (7 / 20 : ℝ)) ^ 2 := by
      rw [mul_pow, hxy_sq]; exact deg2_poly_P1_nonneg hs0 hs1
    have hle := le_of_sq_le_sq hsq hrhs_nn
    linarith

private theorem walsh_riesz_weighted_dyadic_avg_le_deg2
    {m q : ℕ} (hq : 1 ≤ q) (a : Fin m → Bool) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m),
        ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
          lyapunovW2 ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ)) ≤
      ((q : ℝ)⁻¹ * ∑ r : Fin q, lyapunovW2 ((r.val : ℝ) / (q : ℝ))) * (66141 / 50000 : ℝ) ^ m := by
  simp_rw [walshRieszSum_eq_subsetRieszProd_univ]
  induction m with
  | zero =>
      simp only [subsetRieszProd, Finset.univ_eq_empty, Finset.prod_empty, norm_one, one_mul,
        pow_zero, mul_one]
      have hsum : (∑ t : Fin (q * 2 ^ 0), lyapunovW2 ((t.val : ℝ) / (q : ℝ))) =
          ∑ r : Fin q, lyapunovW2 ((r.val : ℝ) / (q : ℝ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => lyapunovW2 ((t : ℝ) / (q : ℝ))),
          Fin.sum_univ_eq_sum_range (fun r : ℕ => lyapunovW2 ((r : ℝ) / (q : ℝ)))]
        simp
      rw [hsum]
  | succ m ih =>
      set N : ℕ := q * 2 ^ m
      have hNpos : 0 < N := by positivity
      have h2N : q * 2 ^ (m + 1) = 2 * N := by dsimp [N]; ring
      let a' : Fin m → Bool := fun j => a j.succ
      have hdecomp : ∀ φ : ℝ,
          ‖subsetRieszProd Finset.univ a φ‖ =
            2 * (if a 0 then |Real.sin (Real.pi * φ)| else |Real.cos (Real.pi * φ)|) *
              ‖subsetRieszProd Finset.univ a' (2 * φ)‖ := by
        intro φ
        unfold subsetRieszProd
        rw [Fin.prod_univ_succ, norm_mul, Fin.val_zero, pow_zero, Nat.cast_one, one_mul,
          norm_one_add_sign_eCircle (a 0) φ]
        congr 1
        refine congrArg norm (Finset.prod_congr rfl fun j _ => ?_)
        simp only [a', Fin.val_succ, pow_succ]
        congr 3; push_cast; ring
      have hreidx :
          ((q * 2 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
            ∑ t : Fin (q * 2 ^ (m + 1)),
              ‖subsetRieszProd Finset.univ a ((t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖ *
                lyapunovW2 ((t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ)) =
          (N : ℝ)⁻¹ * ∑ t : Fin N,
            ‖subsetRieszProd Finset.univ a' ((t.val : ℝ) / (N : ℝ))‖ *
              ((if a 0 then
                  |Real.sin (Real.pi * (((t.val : ℝ) / (N : ℝ)) / 2))| *
                    lyapunovW2 (((t.val : ℝ) / (N : ℝ)) / 2) +
                  |Real.cos (Real.pi * (((t.val : ℝ) / (N : ℝ)) / 2))| *
                    lyapunovW2 (((t.val : ℝ) / (N : ℝ)) / 2 + 1 / 2)
                else
                  |Real.cos (Real.pi * (((t.val : ℝ) / (N : ℝ)) / 2))| *
                    lyapunovW2 (((t.val : ℝ) / (N : ℝ)) / 2) +
                  |Real.sin (Real.pi * (((t.val : ℝ) / (N : ℝ)) / 2))| *
                    lyapunovW2 (((t.val : ℝ) / (N : ℝ)) / 2 + 1 / 2))) := by
        have hcast_eq : (∑ t : Fin (q * 2 ^ (m + 1)),
            ‖subsetRieszProd Finset.univ a ((t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖ *
              lyapunovW2 ((t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))) =
            ∑ t : Fin (2 * N),
            ‖subsetRieszProd Finset.univ a ((t.val : ℝ) / ((2 * N : ℕ) : ℝ))‖ *
              lyapunovW2 ((t.val : ℝ) / ((2 * N : ℕ) : ℝ)) := by
          rw [Fin.sum_univ_eq_sum_range (fun t : ℕ =>
              ‖subsetRieszProd Finset.univ a ((t : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖ *
                lyapunovW2 ((t : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))),
            Fin.sum_univ_eq_sum_range (fun t : ℕ =>
              ‖subsetRieszProd Finset.univ a ((t : ℝ) / ((2 * N : ℕ) : ℝ))‖ *
                lyapunovW2 ((t : ℝ) / ((2 * N : ℕ) : ℝ))), h2N]
        rw [hcast_eq, h2N,
          sum_fin_two_mul N (fun t : ℕ =>
            ‖subsetRieszProd Finset.univ a ((t : ℝ) / ((2 * N : ℕ) : ℝ))‖ *
              lyapunovW2 ((t : ℝ) / ((2 * N : ℕ) : ℝ)))]
        have h2N_R : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
        rw [h2N_R, mul_inv, mul_comm (2 : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        set θ : ℝ := (t.val : ℝ) / (N : ℝ)
        have hφ1 : (t.val : ℝ) / (2 * (N : ℝ)) = θ / 2 := by dsimp [θ]; ring
        have hφ2 : ((t.val + N : ℕ) : ℝ) / (2 * (N : ℝ)) = θ / 2 + 1 / 2 := by
          dsimp [θ]; push_cast
          have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
          field_simp
        rw [hφ1, hφ2, hdecomp (θ / 2), hdecomp (θ / 2 + 1 / 2),
          show 2 * (θ / 2) = θ by ring, show 2 * (θ / 2 + 1 / 2) = θ + 1 by ring,
          subsetRieszProd_periodic]
        have hsin_shift : |Real.sin (Real.pi * (θ / 2 + 1 / 2))| = |Real.cos (Real.pi * (θ / 2))| := by
          rw [show Real.pi * (θ / 2 + 1 / 2) = Real.pi * (θ / 2) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
        have hcos_shift : |Real.cos (Real.pi * (θ / 2 + 1 / 2))| = |Real.sin (Real.pi * (θ / 2))| := by
          rw [show Real.pi * (θ / 2 + 1 / 2) = Real.pi * (θ / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two, abs_neg]
        rw [hsin_shift, hcos_shift]
        cases a 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
      rw [hreidx]
      calc (N : ℝ)⁻¹ * ∑ t : Fin N, ‖subsetRieszProd Finset.univ a' _‖ * _
          ≤ (N : ℝ)⁻¹ * ∑ t : Fin N, ‖subsetRieszProd Finset.univ a' ((t.val : ℝ) / (N : ℝ))‖ *
              ((66141 / 50000 : ℝ) * lyapunovW2 ((t.val : ℝ) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun t _ =>
                mul_le_mul_of_nonneg_left (lyapunovW2_transfer_step _ (a 0)) (norm_nonneg _))
              (by positivity)
        _ = (66141 / 50000 : ℝ) * (((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
              ∑ t : Fin (q * 2 ^ m), ‖subsetRieszProd Finset.univ a' ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
                lyapunovW2 ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))) := by
            simp only [N]
            have hpull : (∑ t : Fin (q * 2 ^ m),
                ‖subsetRieszProd Finset.univ a' ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
                  ((66141 / 50000 : ℝ) * lyapunovW2 ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ)))) =
                (66141 / 50000 : ℝ) * ∑ t : Fin (q * 2 ^ m),
                  ‖subsetRieszProd Finset.univ a' ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
                    lyapunovW2 ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
            rw [hpull]; ring
        _ ≤ (66141 / 50000 : ℝ) * (((q : ℝ)⁻¹ * ∑ r : Fin q, lyapunovW2 ((r.val : ℝ) / (q : ℝ))) *
              (66141 / 50000 : ℝ) ^ m) := mul_le_mul_of_nonneg_left (ih a') (by norm_num)
        _ = ((q : ℝ)⁻¹ * ∑ r : Fin q, lyapunovW2 ((r.val : ℝ) / (q : ℝ))) * (66141 / 50000 : ℝ) ^ (m + 1) := by
            rw [pow_succ]; ring

private lemma lyapunovW2_avg_q3_le :
    (3 : ℝ)⁻¹ * ∑ r : Fin 3, lyapunovW2 ((r.val : ℝ) / 3) ≤ 710747 / 600000 := by
  have hsum : (∑ r : Fin 3, lyapunovW2 ((r.val : ℝ) / 3)) =
      lyapunovW2 0 + lyapunovW2 (1 / 3) + lyapunovW2 (2 / 3) := by
    rw [Fin.sum_univ_three]; norm_num
  have h0 : lyapunovW2 0 = 1 := by simp [lyapunovW2]
  have hs1 : Real.sin (Real.pi * (1 / 3 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have hs2 : Real.sin (Real.pi * (2 / 3 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * (2 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1 : lyapunovW2 (1 / 3) = 1 + (7 / 20 : ℝ) * (Real.sqrt 3 / 2) - (7 / 200 : ℝ) * (3 / 4) := by
    unfold lyapunovW2; rw [hs1, abs_of_nonneg (by positivity), hsq3]
  have h2 : lyapunovW2 (2 / 3) = 1 + (7 / 20 : ℝ) * (Real.sqrt 3 / 2) - (7 / 200 : ℝ) * (3 / 4) := by
    unfold lyapunovW2; rw [hs2, abs_of_nonneg (by positivity), hsq3]
  have hsqrt3 : Real.sqrt 3 ≤ 17321 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [hsum, h0, h1, h2]
  linarith

/-- **Tight `q = 3` Degree-2 Lyapunov Modulus `L¹` Bound (`λ = 66141 / 50000`):** -/
theorem modulus_walsh_riesz_L1_le_deg2
    {m p : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1)) (a : Fin m → Bool) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        (710747 / 600000 : ℝ) * (66141 / 50000 : ℝ) ^ m := by
  let e := Equiv.ofBijective _ (@bitDecode_bijective_fin m)
  let coeff : Fin (2 ^ m) → ℂ := fun n => (z2SignR (bitInner a (e.symm n)) : ℂ)
  have hpoly : ∀ φ : ℝ, walshRieszSum a φ =
      ∑ n : Fin (2 ^ m), coeff n * eCircle ((n.val : ℝ) * φ) := by
    intro φ; unfold walshRieszSum
    refine Fintype.sum_equiv e _ _ fun x => by
      have hev : (e x).val = bitDecode x := rfl
      simp [coeff, hev]
  have h2m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    omega
  have h2mp1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  set B : ℕ := 2 ^ (m - 1)
  set A : ℕ := 2 ^ (m + 1)
  set M : ℕ := 3 * 2 ^ m
  have hp_pos : 0 < p := by omega
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have htr := trigPoly_modulus_L1_le_grid_L1 hp_pos hB_pos (by omega : B ≤ p) (by omega : B < A)
    (by omega : A < 2 * p) hM_pos (c := B) (N := 2 ^ m) (by omega) (by omega) (by omega) (by omega) coeff
  dsimp only at htr
  simp_rw [← hpoly] at htr
  have hAB : (A - B : ℕ) = 3 * B := by omega
  have hA4B : A = 4 * B := by omega
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hK_eq :
      ((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ)) =
      (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have hmax : max (0 : ℝ) (1 - (p : ℝ) / (A : ℝ)) = 1 - (p : ℝ) / (A : ℝ) := by
      apply max_eq_right
      have : (p : ℝ) / (A : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hhi.le)
      linarith
    have hA_eq : (A : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) := rfl
    rw [hmax, ← hA_eq, hAB, hA4B]; push_cast; field_simp; ring
  rw [hK_eq] at htr
  have hKnn : 0 ≤ (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have : (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by positivity))).mpr (by exact_mod_cast hhi.le)
    linarith
  have hq3 : ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖) ≤
      (710747 / 600000 : ℝ) * (66141 / 50000 : ℝ) ^ m := by
    have h1 : ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖ ≤
        ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖ * lyapunovW2 ((t.val : ℝ) / (M : ℝ)) :=
      Finset.sum_le_sum fun t _ => le_mul_of_one_le_right (norm_nonneg _) (lyapunovW2_ge_one _)
    calc _ ≤ (M : ℝ)⁻¹ * ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖ *
              lyapunovW2 ((t.val : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((3 : ℝ)⁻¹ * ∑ r : Fin 3, lyapunovW2 ((r.val : ℝ) / 3)) * (66141 / 50000 : ℝ) ^ m :=
          walsh_riesz_weighted_dyadic_avg_le_deg2 (q := 3) (by omega) a
      _ ≤ (710747 / 600000 : ℝ) * (66141 / 50000 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right lyapunovW2_avg_q3_le (by positivity)
  calc _ ≤ _ * ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖) := htr
    _ ≤ _ * ((710747 / 600000 : ℝ) * (66141 / 50000 : ℝ) ^ m) := mul_le_mul_of_nonneg_left hq3 hKnn
    _ = _ := by ring

private lemma pow_lam2_16_le : (66141 / 50000 : ℝ) ^ 16 ≤ (17169 / 12500 : ℝ) * 2 ^ 6 := by norm_num

private lemma pow_lam2_128_le : (66141 / 50000 : ℝ) ^ 128 ≤ (7917 / 10000 : ℝ) * 2 ^ 52 := by
  have h1 : (66141 / 50000 : ℝ) ^ 128 = ((66141 / 50000 : ℝ) ^ 16) ^ 8 := by rw [← pow_mul]
  rw [h1]
  calc ((66141 / 50000 : ℝ) ^ 16) ^ 8
      ≤ ((17169 / 12500 : ℝ) * 2 ^ 6) ^ 8 := pow_le_pow_left₀ (by positivity) pow_lam2_16_le 8
    _ = (17169 / 12500 : ℝ) ^ 8 * 2 ^ 48 := by rw [mul_pow, ← pow_mul]
    _ ≤ (7917 / 10000 : ℝ) * 2 ^ 4 * 2 ^ 48 := by
        refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (7917 / 10000 : ℝ) * 2 ^ 52 := by rw [mul_assoc, ← pow_add]

private lemma pow_lam2_520_le :
    (66141 / 50000 : ℝ) ^ 520 ≤ (66141 / 50000 : ℝ) ^ 8 * (7917 / 10000 : ℝ) ^ 4 * (2 : ℝ) ^ 208 := by
  have h1 : (66141 / 50000 : ℝ) ^ 520 = (66141 / 50000 : ℝ) ^ 8 * ((66141 / 50000 : ℝ) ^ 128) ^ 4 := by
    rw [← pow_mul, ← pow_add]
  rw [h1]
  calc (66141 / 50000 : ℝ) ^ 8 * ((66141 / 50000 : ℝ) ^ 128) ^ 4
      ≤ (66141 / 50000 : ℝ) ^ 8 * ((7917 / 10000 : ℝ) * 2 ^ 52) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) pow_lam2_128_le 4) (by positivity)
    _ = (66141 / 50000 : ℝ) ^ 8 * (7917 / 10000 : ℝ) ^ 4 * (2 : ℝ) ^ 208 := by rw [mul_pow, ← pow_mul]; ring

/-- Sharpened `NIST P-521` `L¹` ceiling (`2.33×` tighter than `Track33.p521L1Bound`!). -/
noncomputable def p521L1Bound2 : ℝ :=
  (500001 / 300000 : ℝ) * (710747 / 600000 : ℝ) * (66141 / 50000 : ℝ) ^ 8 *
    (7917 / 10000 : ℝ) ^ 4 * (2 : ℝ) ^ 208

/-- Sharpened `NIST P-521` constant `C₂ ≈ 10.285` (`√p · p521L1Bound2 ≤ p521C2 · 2^468`). -/
noncomputable def p521C2 : ℝ :=
  (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (710747 / 600000 : ℝ) *
    (66141 / 50000 : ℝ) ^ 8 * (7917 / 10000 : ℝ) ^ 4

private lemma p521_p_walsh_L1_le_deg2 (a : Fin 520 → Bool) :
    (p521_p : ℝ)⁻¹ * ∑ ξ : Fin p521_p, ‖walshRieszSum a ((ξ.val : ℝ) / (p521_p : ℝ))‖ ≤
      p521L1Bound2 := by
  have h1 := modulus_walsh_riesz_L1_le_deg2 (m := 520) (p := p521_p) (by omega)
    p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1 a
  have hK := K_half_le_of_gap p521_p_nat_bounds.2.2.1 p521_p_nat_bounds.2.2.2.1
  have hp := pow_lam2_520_le
  unfold p521L1Bound2
  calc _ ≤ _ := h1
    _ ≤ (500001 / 300000 : ℝ) * (710747 / 600000 : ℝ) * (66141 / 50000 : ℝ) ^ 520 := by gcongr
    _ ≤ (500001 / 300000 : ℝ) * (710747 / 600000 : ℝ) *
          ((66141 / 50000 : ℝ) ^ 8 * (7917 / 10000 : ℝ) ^ 4 * (2 : ℝ) ^ 208) := by gcongr
    _ = _ := by ring

private lemma p521_n_walsh_L1_le_deg2 (a : Fin 520 → Bool) :
    (p521_n : ℝ)⁻¹ * ∑ ξ : Fin p521_n, ‖walshRieszSum a ((ξ.val : ℝ) / (p521_n : ℝ))‖ ≤
      p521L1Bound2 := by
  have h1 := modulus_walsh_riesz_L1_le_deg2 (m := 520) (p := p521_n) (by omega)
    p521_n_nat_bounds.2.1 p521_n_nat_bounds.2.2.1 a
  have hK := K_half_le_of_gap p521_n_nat_bounds.2.2.1 p521_n_nat_bounds.2.2.2.1
  have hp := pow_lam2_520_le
  unfold p521L1Bound2
  calc _ ≤ _ := h1
    _ ≤ (500001 / 300000 : ℝ) * (710747 / 600000 : ℝ) * (66141 / 50000 : ℝ) ^ 520 := by gcongr
    _ ≤ (500001 / 300000 : ℝ) * (710747 / 600000 : ℝ) *
          ((66141 / 50000 : ℝ) ^ 8 * (7917 / 10000 : ℝ) ^ 4 * (2 : ℝ) ^ 208) := by gcongr
    _ = _ := by ring

private lemma sqrt_p521_mul_L1_le_deg2 :
    Real.sqrt (p521_p : ℝ) * p521L1Bound2 ≤ p521C2 * (2 : ℝ) ^ 468 := by
  have h1 := sqrt_p521_p_le
  unfold p521L1Bound2 p521C2
  have hnn : 0 ≤ (500001 / 300000 : ℝ) * (710747 / 600000 : ℝ) * (66141 / 50000 : ℝ) ^ 8 *
      (7917 / 10000 : ℝ) ^ 4 * (2 : ℝ) ^ 208 := by positivity
  calc Real.sqrt (p521_p : ℝ) * _ ≤ ((14143 / 10000 : ℝ) * (2 : ℝ) ^ 260) * _ :=
        mul_le_mul_of_nonneg_right h1 hnn
    _ = ((14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (710747 / 600000 : ℝ) *
          (66141 / 50000 : ℝ) ^ 8 * (7917 / 10000 : ℝ) ^ 4) * ((2 : ℝ) ^ 260 * (2 : ℝ) ^ 208) := by
        set P1 := (2 : ℝ) ^ 260; set P2 := (2 : ℝ) ^ 208; ring
    _ = _ := by rw [← pow_add]

/-- Sharpened uniform Walsh flatness of `isValidP521X`: `≤ 3 * p521C2 * 2^468` (`2.33×` tighter!). -/
theorem p521_isValidX_walsh_flat_deg2 (u : Fin 520 → Bool) :
    |∑ x : Fin 520 → Bool, p521ValidSign x * z2SignR (bitInner u x)| ≤ 3 * p521C2 * (2 : ℝ) ^ 468 := by
  have h := cofactor_one_validX_walsh_flat (p := p521_p) (m := 520)
    (by have := p521_p_nat_bounds.1; omega) (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_p_nat_bounds.2.1.le p521_p_walsh_L1_le_deg2 u
  have hmul := sqrt_p521_mul_L1_le_deg2
  unfold p521ValidSign; linarith

/-- **RECORD 3A — Literal `NIST P-521` `isValidP521X` `MC ≥ 48` (beats Track 33's `46` by `+2`!):** -/
theorem p521_isValidX_mc_ge_48 (C : Track25.MCCircuit 520 1)
    (hC : ∀ x : Fin 520 → Bool, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidP521X x) :
    48 ≤ C.mcSize := by
  have hbase := mc_lower_of_walsh_flat (target := fun x => -p521ValidSign x) (B := 3 * p521C2 * (2 : ℝ) ^ 468)
    (fun x => by
      rw [p521ValidSign_eq_z2SignR, neg_neg]
      rcases Track25.z2_eq_zero_or_one (Track25.boolToZ2 (isValidP521X x)) with h0 | h1
      · left; rw [h0, z2SignR_zero]
      · right; rw [h1, z2SignR_one])
    (fun u => by
      have h := p521_isValidX_walsh_flat_deg2 u
      have hneg : ∑ x : Fin 520 → Bool, -p521ValidSign x * z2SignR (bitInner u x) =
          -(∑ x : Fin 520 → Bool, p521ValidSign x * z2SignR (bitInner u x)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hneg, abs_neg]; exact h)
    C (fun x => by rw [hC x, p521ValidSign_eq_z2SignR, neg_neg])
  have hB : 3 * p521C2 * (2 : ℝ) ^ 468 < (2 : ℝ) ^ (520 - 47) := by
    rw [show (520 - 47 : ℕ) = 473 by rfl, show (2 : ℝ) ^ 473 = (2 : ℝ) ^ 5 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : 3 * p521C2 < (2 : ℝ) ^ 5 := by unfold p521C2; norm_num
    exact mul_lt_mul_of_pos_right hc (by positivity)
  exact mcSize_ge_of_pow_mul_lt (k := 47) (e := 520) hB hbase (by omega)

/-- **RECORD 3B — Literal `NIST P-521` `isValidP521X` `MAJ ∘ XOR > 1.459 × 10^{14} > 2^{47.05}` (beats Track 33's `2^{45.83}`!):** -/
theorem p521_isValidX_maj_xor_gt_145T {s : ℕ}
    (hmaj : ComputedByMajOfPolyDeg 1 s p521ValidSign) :
    145960376768763 < s ∧ 2 ^ 47 < s ∧ 2 ^ 4705 < s ^ 100 := by
  have hpm : ∀ x, p521ValidSign x = 1 ∨ p521ValidSign x = -1 := fun x => by
    rw [p521ValidSign_eq_z2SignR]
    rcases Track25.z2_eq_zero_or_one (Track25.boolToZ2 (isValidP521X x)) with h0 | h1
    · right; rw [h0, z2SignR_zero]
    · left; rw [h1, z2SignR_one]; norm_num
  have hbase := maj_poly1_lower_of_walsh_flat hpm p521_isValidX_walsh_flat_deg2 hmaj
  have hlt_num : (145960376768763 : ℝ) * (3 * p521C2) < (2 : ℝ) ^ 52 := by unfold p521C2; norm_num
  have hgt : 145960376768763 < s := by
    have hR : (145960376768763 : ℝ) < (s : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ 468 := by positivity
      have h1 : (145960376768763 : ℝ) * (3 * p521C2 * (2 : ℝ) ^ 468) < (2 : ℝ) ^ 520 := by
        rw [show (2 : ℝ) ^ 520 = (2 : ℝ) ^ 52 * (2 : ℝ) ^ 468 by rw [← pow_add], ← mul_assoc]
        exact mul_lt_mul_of_pos_right hlt_num hpos
      have hBpos : 0 < 3 * p521C2 * (2 : ℝ) ^ 468 := by unfold p521C2; positivity
      by_contra hle; push Not at hle
      have h2 := mul_le_mul_of_nonneg_right hle hBpos.le
      linarith
    exact_mod_cast hR
  have hpow100 : 2 ^ 4705 < s ^ 100 := by
    have h1 : (103711 : ℕ) * 2 ^ 47 ≤ 145960376768763 * 100000 := by norm_num
    have h2 : (103711 : ℕ) * 2 ^ 47 ≤ s * 100000 := le_trans h1 (Nat.mul_le_mul_right _ hgt.le)
    have hR : (2 : ℝ) ^ 4705 < (s : ℝ) ^ 100 := by
      have hs1 : (103711 / 100000 : ℝ) * (2 : ℝ) ^ 47 ≤ (s : ℝ) := by
        have : ((103711 * 2 ^ 47 : ℕ) : ℝ) ≤ ((s * 100000 : ℕ) : ℝ) := Nat.cast_le.mpr h2
        push_cast at this; linarith
      have hs5 : (11997 / 10000 : ℝ) ≤ (103711 / 100000 : ℝ) ^ 5 := by norm_num
      have hs20 : (2071 / 1000 : ℝ) ≤ (11997 / 10000 : ℝ) ^ 4 := by norm_num
      have hs100 : (2 : ℝ) ^ 5 < (2071 / 1000 : ℝ) ^ 5 := by norm_num
      have hchain : (2 : ℝ) ^ 5 < (103711 / 100000 : ℝ) ^ 100 := by
        calc (2 : ℝ) ^ 5 < (2071 / 1000 : ℝ) ^ 5 := hs100
          _ ≤ ((11997 / 10000 : ℝ) ^ 4) ^ 5 := pow_le_pow_left₀ (by positivity) hs20 5
          _ = ((11997 / 10000 : ℝ) ^ 5) ^ 4 := by rw [← pow_mul, ← pow_mul]
          _ ≤ (((103711 / 100000 : ℝ) ^ 5) ^ 5) ^ 4 := by
              have := pow_le_pow_left₀ (by positivity) hs5 5
              exact pow_le_pow_left₀ (by positivity) this 4
          _ = (103711 / 100000 : ℝ) ^ 100 := by rw [← pow_mul, ← pow_mul]
      calc (2 : ℝ) ^ 4705 = (2 : ℝ) ^ 5 * ((2 : ℝ) ^ 47) ^ 100 := by rw [← pow_mul, ← pow_add]
        _ < (103711 / 100000 : ℝ) ^ 100 * ((2 : ℝ) ^ 47) ^ 100 :=
            mul_lt_mul_of_pos_right hchain (by positivity)
        _ = ((103711 / 100000 : ℝ) * (2 : ℝ) ^ 47) ^ 100 := by rw [← mul_pow]
        _ ≤ (s : ℝ) ^ 100 := pow_le_pow_left₀ (by positivity) hs1 100
    exact_mod_cast hR
  exact ⟨hgt, by omega, hpow100⟩

/-- **RECORD 3C — Literal `NIST P-521` Taproot Symmetric ECDLP `MC ≥ 46` (beats Track 33's `44` by `+2`!):** -/
theorem p521_taproot_sym_ecdlp_mc_ge_46 (C : Track25.MCCircuit 520 1)
    (hC : ∀ (k : ZMod p521_n), k ≠ 0 →
      ∀ (hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520),
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          taprootMidScalarBit p521_n k) :
    46 ≤ C.mcSize := by
  have hbase := cofactor_one_taproot_sym_mc_bound p521_p_nat_bounds.1
    (by have := p521_n_nat_bounds.1; omega) (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2 p521_p_nat_bounds.2.1
    (by unfold p521L1Bound2; positivity) p521_p_walsh_L1_le_deg2 C hC
  have hB : 12 * Real.sqrt (p521_p : ℝ) * p521L1Bound2 + 3 < (2 : ℝ) ^ (520 - 45) := by
    have hmul := sqrt_p521_mul_L1_le_deg2
    have h3 : (3 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by
      have h12 : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (3 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 12 by norm_num]
    rw [show (520 - 45 : ℕ) = 475 by rfl, show (2 : ℝ) ^ 475 = (2 : ℝ) ^ 7 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : 12 * p521C2 + (1 / 1000 : ℝ) < (2 : ℝ) ^ 7 := by unfold p521C2; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 468 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 45) (e := 520) hB hbase (by omega)

/-- **RECORD 3D — Literal `NIST P-521` BIP-340 Even-`y` `lift_x` `MC ≥ 44` (beats Track 33's `43` by `+1`!):** -/
theorem p521_bip340_lift_x_mc_ge_44 (C : Track25.MCCircuit 520 1)
    (hC : ∀ (k : ZMod p521_n), k ≠ 0 →
      (affPointY (k.val • p521_G)).val % 2 = 0 →
      ∀ (hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520),
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) :
    44 ≤ C.mcSize := by
  have hbase := cofactor_one_bip340_lift_x_mc_bound p521_p_nat_bounds.1
    (by have := p521_n_nat_bounds.1; omega) (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2 p521_p_nat_bounds.2.1
    (by unfold p521L1Bound2; positivity) p521_p_walsh_L1_le_deg2 C hC
  have hB : 30 * Real.sqrt (p521_p : ℝ) * p521L1Bound2 + 1 < (2 : ℝ) ^ (520 - 43) := by
    have hmul := sqrt_p521_mul_L1_le_deg2
    have h1 : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by
      have h10 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 10 by norm_num]
    rw [show (520 - 43 : ℕ) = 477 by rfl, show (2 : ℝ) ^ 477 = (2 : ℝ) ^ 9 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : 30 * p521C2 + (1 / 1000 : ℝ) < (2 : ℝ) ^ 9 := by unfold p521C2; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 468 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 43) (e := 520) hB hbase (by omega)

/-- **RECORD 3E — Literal `NIST P-521` Scalar Mult LSB `k ↦ x_0(kG)` `MC ≥ 46` (beats Track 33's `45` by `+1`!):** -/
theorem p521_smul_x_lsb_mc_ge_46 (C : Track25.MCCircuit 520 1)
    (hC : ∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • p521_G)).val % 2 = 1)) :
    46 ≤ C.mcSize := by
  have hbase := cofactor_one_smul_x_lsb_mc_bound p521_p_nat_bounds.1 (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2 p521_n_nat_bounds.2.1
    (by unfold p521L1Bound2; positivity) p521_n_walsh_L1_le_deg2 C hC
  have hB : 9 * Real.sqrt (p521_p : ℝ) * p521L1Bound2 + 1 < (2 : ℝ) ^ (520 - 45) := by
    have hmul := sqrt_p521_mul_L1_le_deg2
    have h1 : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by
      have h10 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 10 by norm_num]
    rw [show (520 - 45 : ℕ) = 475 by rfl, show (2 : ℝ) ^ 475 = (2 : ℝ) ^ 7 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : 9 * p521C2 + (1 / 1000 : ℝ) < (2 : ℝ) ^ 7 := by unfold p521C2; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 468 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 45) (e := 520) hB hbase (by omega)

/-- **RECORD 3F — Literal `NIST P-521` Scalar Mult MSB `k ↦ x_{520}(kG)` `MC ≥ 46` (beats Track 33's `45` by `+1`!):** -/
theorem p521_smul_x_msb_mc_ge_46 (C : Track25.MCCircuit 520 1)
    (hC : ∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ 520) % 2 = 1)) :
    46 ≤ C.mcSize := by
  have hbase := cofactor_one_smul_x_msb_mc_bound p521_p_nat_bounds.1
    (by have := p521_n_nat_bounds.1; omega) (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2
    p521_p_nat_bounds.2.2.1 p521_n_nat_bounds.2.1
    (by unfold p521L1Bound2; positivity) p521_n_walsh_L1_le_deg2 C hC
  have hgap : 2 ^ 521 - p521_p = 1 := by unfold p521_p; decide +kernel
  have hB : 9 * Real.sqrt (p521_p : ℝ) * p521L1Bound2 + 1 +
      8 * ((2 ^ 521 - p521_p : ℕ) : ℝ) < (2 : ℝ) ^ (520 - 45) := by
    have hmul := sqrt_p521_mul_L1_le_deg2
    rw [hgap]
    have htail : (1 : ℝ) + 8 * ((1 : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by
      have h14 : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 : ℝ) + 8 * ((1 : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 14 by norm_num]
    rw [show (520 - 45 : ℕ) = 475 by rfl, show (2 : ℝ) ^ 475 = (2 : ℝ) ^ 7 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : 9 * p521C2 + (1 / 1000 : ℝ) < (2 : ℝ) ^ 7 := by unfold p521C2; norm_num
    have hpos468 : (0 : ℝ) < (2 : ℝ) ^ 468 := by positivity
    calc 9 * Real.sqrt (p521_p : ℝ) * p521L1Bound2 + 1 + 8 * ((1 : ℕ) : ℝ)
        ≤ 9 * (p521C2 * (2 : ℝ) ^ 468) + (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by linarith
      _ = (9 * p521C2 + 1 / 1000) * (2 : ℝ) ^ 468 := by ring
      _ < (2 : ℝ) ^ 7 * (2 : ℝ) ^ 468 := mul_lt_mul_of_pos_right hc hpos468
  exact mcSize_ge_of_pow_mul_lt (k := 45) (e := 520) hB hbase (by omega)

/-- **RECORD 3G — Literal `NIST P-521` Scalar Mult EVERY Output Bit `j < 521`, `k ↦ x_j(kG)` `MC ≥ 37` (beats Track 33's `36` by `+1`!):** -/
theorem p521_smul_x_any_bit_mc_ge_37 (j : ℕ) (hj : j < 521) (C : Track25.MCCircuit 520 1)
    (hC : ∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ j) % 2 = 1)) :
    37 ≤ C.mcSize := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp only [pow_zero, Nat.div_one] at hC
    exact (by omega : 37 ≤ 46).trans (p521_smul_x_lsb_mc_ge_46 C hC)
  · have hbase := cofactor_one_smul_x_any_bit_mc_bound (j := j) p521_p_nat_bounds.1
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero
      p521_n_nsmul_G p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2
      p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1 p521_n_nat_bounds.2.1
      hjpos (by omega) (by unfold p521L1Bound2; positivity) p521_n_walsh_L1_le_deg2 C hC
    have hdc_ge : (99 / 200 : ℝ) ≤ 1 / 2 - (1 / 2) * (((2 ^ 521 - p521_p : ℕ) : ℝ) / (p521_p : ℝ)) := by
      have hppos : (0 : ℝ) < p521_p := Nat.cast_pos.mpr (by have := p521_p_nat_bounds.1; omega)
      have h100 : 100 * ((2 ^ 521 - p521_p : ℕ) : ℝ) ≤ (p521_p : ℝ) := by
        exact_mod_cast p521_p_nat_bounds.2.2.2.2
      have hdiv : ((2 ^ 521 - p521_p : ℕ) : ℝ) / (p521_p : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hppos (by norm_num)]; linarith
      linarith
    have hgap : 2 ^ 521 - p521_p = 1 := by unfold p521_p; decide +kernel
    have hlog := log_p521_p_le
    have hmul := sqrt_p521_mul_L1_le_deg2
    have htail : ((2 ^ 521 - p521_p : ℕ) : ℝ) + 1 / 2 ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by
      rw [hgap]
      have h12 : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show ((1 : ℕ) : ℝ) + 1 / 2 ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 12 by norm_num]
    have hRHS_le : (9 / 2 : ℝ) * Real.sqrt (p521_p : ℝ) * p521L1Bound2 *
          (Real.log (p521_p : ℝ) + 3) + ((2 ^ 521 - p521_p : ℕ) : ℝ) + 1 / 2 ≤
        ((9 / 2 : ℝ) * 365 * p521C2 + 1 / 1000) * (2 : ℝ) ^ 468 := by
      have h1 : Real.sqrt (p521_p : ℝ) * p521L1Bound2 * (Real.log (p521_p : ℝ) + 3) ≤
          (p521C2 * (2 : ℝ) ^ 468) * 365 := by
        have hnn2 : 0 ≤ Real.log (p521_p : ℝ) + 3 := by
          have : 0 ≤ Real.log (p521_p : ℝ) := Real.log_nonneg (by exact_mod_cast (by have := p521_p_nat_bounds.1; omega : 1 ≤ p521_p))
          linarith
        exact mul_le_mul hmul (by linarith) hnn2 (by unfold p521C2; positivity)
      linarith
    have hcomb : (2 : ℝ) ^ 520 ≤ (2 : ℝ) ^ C.mcSize *
        (((200 / 99 : ℝ) * ((9 / 2 : ℝ) * 365 * p521C2 + 1 / 1000)) * (2 : ℝ) ^ 468) := by
      have h1 : (99 / 200 : ℝ) * (2 : ℝ) ^ 520 ≤ (2 : ℝ) ^ C.mcSize *
          (((9 / 2 : ℝ) * 365 * p521C2 + 1 / 1000) * (2 : ℝ) ^ 468) := by
        calc (99 / 200 : ℝ) * (2 : ℝ) ^ 520
            ≤ (1 / 2 - (1 / 2) * (((2 ^ 521 - p521_p : ℕ) : ℝ) / (p521_p : ℝ))) * (2 : ℝ) ^ 520 :=
              mul_le_mul_of_nonneg_right hdc_ge (by positivity)
          _ ≤ (2 : ℝ) ^ C.mcSize * _ := hbase
          _ ≤ (2 : ℝ) ^ C.mcSize * (((9 / 2 : ℝ) * 365 * p521C2 + 1 / 1000) * (2 : ℝ) ^ 468) :=
              mul_le_mul_of_nonneg_left hRHS_le (by positivity)
      linarith
    have hB : (((200 / 99 : ℝ) * ((9 / 2 : ℝ) * 365 * p521C2 + 1 / 1000)) * (2 : ℝ) ^ 468) <
        (2 : ℝ) ^ (520 - 36) := by
      rw [show (520 - 36 : ℕ) = 484 by rfl, show (2 : ℝ) ^ 484 = (2 : ℝ) ^ 16 * (2 : ℝ) ^ 468 by rw [← pow_add]]
      have hc : (200 / 99 : ℝ) * ((9 / 2 : ℝ) * 365 * p521C2 + 1 / 1000) < (2 : ℝ) ^ 16 := by
        unfold p521C2; norm_num
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 468 by positivity]
    exact mcSize_ge_of_pow_mul_lt (k := 36) (e := 520) hB hcomb (by omega)

/-- Truncated 84-bit scalar multiplication output `k ↦ x_{0..83}(kG)` on literal `NIST P-521`. -/
def p521SmulLow84 (k : Fin 520 → Bool) (i : Fin 84) : Bool :=
  decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ i.val) % 2 = 1)

private lemma pow_53_40_84_le :
    (53 / 40 : ℝ) ^ 84 ≤ (5577 / 1000 : ℝ) * (53 / 40 : ℝ) ^ 4 * (2 : ℝ) ^ 30 := by
  have h5 : (141018 / 100000 : ℝ) ^ 5 ≤ 5577 / 1000 := by norm_num
  rw [show (53 / 40 : ℝ) ^ 84 = ((53 / 40 : ℝ) ^ 16) ^ 5 * (53 / 40 : ℝ) ^ 4 by
    rw [← pow_mul, ← pow_add]]
  calc ((53 / 40 : ℝ) ^ 16) ^ 5 * (53 / 40 : ℝ) ^ 4
      ≤ ((141018 / 100000 : ℝ) * 2 ^ 6) ^ 5 * (53 / 40 : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) pow_53_40_16_le 5) (by positivity)
    _ = (141018 / 100000 : ℝ) ^ 5 * (53 / 40 : ℝ) ^ 4 * (2 : ℝ) ^ 30 := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (5577 / 1000 : ℝ) * (53 / 40 : ℝ) ^ 4 * (2 : ℝ) ^ 30 := by gcongr

private lemma p521_smul_low84_indep_and_bias :
    (∀ c : Fin 84 → ZMod 2,
      Track25.linComb c (fun i x => Track25.boolToZ2 (p521SmulLow84 x i)) ∈ Track25.affSubspace 520 → c = 0) ∧
    Track25.HasBiasBound (Track25.affSubspace 520)
      (Track25.affSubspace 520 ⊔
        Submodule.span (ZMod 2) (Set.range fun i : Fin 84 => fun x => Track25.boolToZ2 (p521SmulLow84 x i))) 3 := by
  refine track25_indep_and_bias_of_walsh_le (by omega) p521SmulLow84 fun c hc w_aff hw_aff => ?_
  set Q : ℕ := 2 ^ 437
  have hQ_eq : Q * 2 ^ 84 = p521_p + 1 := by unfold p521_p; decide +kernel
  have hQ_le : Q * 2 ^ 84 ≤ 2 ^ 521 := by decide +kernel
  have hlog : (2 / Real.pi) * Real.log ((2 ^ (520 + 2 - 84) : ℕ) : ℝ) + 2 ≤ 196 := by
    have hlog2 : Real.log ((2 ^ 438 : ℕ) : ℝ) = 438 * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hinv : 2 / Real.pi ≤ 2 / 3.14 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    rw [show 520 + 2 - 84 = 438 by rfl, hlog2]
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hl2_nn : 0 ≤ 438 * Real.log 2 := by positivity
    calc (2 / Real.pi) * (438 * Real.log 2) + 2
        ≤ (2 / 3.14) * (438 * Real.log 2) + 2 := by linarith [mul_le_mul_of_nonneg_right hinv hl2_nn]
      _ ≤ (2 / 3.14) * (438 * 0.6931471808) + 2 := by linarith
      _ ≤ 196 := by norm_num
  set gL1_val : ℝ := (3000005 / 1000000 : ℝ) * ((9 / 7 : ℝ) * ((5577 / 1000 : ℝ) * (53 / 40 : ℝ) ^ 4 * (2 : ℝ) ^ 30) * 196)
  have hgL1 : (3 + 4 * (1 - (p521_p : ℝ) / ((2 ^ 521 : ℕ) : ℝ))) *
      ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 84 *
        ((2 / Real.pi) * Real.log ((2 ^ (520 + 2 - 84) : ℕ) : ℝ) + 2)) ≤ gL1_val := by
    have hK := K_full_le_of_gap p521_p_nat_bounds.2.2.1 p521_p_nat_bounds.2.2.2.1
    have hp84 := pow_53_40_84_le
    dsimp only [gL1_val]; gcongr
  have hw := cofactor_one_low_d_block_walsh_le (p := p521_p) (n := p521_n) (m := 520)
    (d := 84) (Q := Q) p521_p_nat_bounds.1 (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2
    (by omega) p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1 p521_n_nat_bounds.2.1
    (by omega) hQ_le (by unfold p521L1Bound2; positivity) p521_n_walsh_L1_le_deg2 hgL1 c hc w_aff hw_aff
  have hsub : Q * 2 ^ 84 - p521_p = 1 := by omega
  dsimp only at hw; rw [hsub] at hw
  have hmul := sqrt_p521_mul_L1_le_deg2
  have htail : (1 : ℝ) + ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 468 := by
    have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (1 : ℝ) + ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num]
  have hnum : 3 * p521C2 * (gL1_val + 1) + 1 ≤ (2 : ℝ) ^ 49 := by
    dsimp only [gL1_val]; unfold p521C2; norm_num
  calc _ ≤ 1 + ((1 : ℕ) : ℝ) + 3 * Real.sqrt (p521_p : ℝ) * p521L1Bound2 * (gL1_val + ((1 : ℕ) : ℝ)) := hw
    _ ≤ (2 : ℝ) ^ 468 + 3 * (p521C2 * (2 : ℝ) ^ 468) * (gL1_val + 1) := by
        have hg_nn : 0 ≤ gL1_val + 1 := by dsimp [gL1_val]; positivity
        have hmul2 : 3 * Real.sqrt (p521_p : ℝ) * p521L1Bound2 * (gL1_val + ((1 : ℕ) : ℝ)) ≤
            3 * (p521C2 * (2 : ℝ) ^ 468) * (gL1_val + 1) := by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 3)) hg_nn
          simpa only [mul_assoc, Nat.cast_one] using h1
        exact add_le_add htail hmul2
    _ = (3 * p521C2 * (gL1_val + 1) + 1) * (2 : ℝ) ^ 468 := by set P := (2 : ℝ) ^ 468; ring
    _ ≤ (2 : ℝ) ^ 49 * (2 : ℝ) ^ 468 := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = ((2 ^ 520 : ℕ) : ℝ) * (((2 : ℝ) ^ 3)⁻¹) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
          show (2 : ℝ) ^ 520 = (2 : ℝ) ^ 517 * (2 : ℝ) ^ 3 by rw [← pow_add],
          mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- **RECORD 3H — Literal `NIST P-521` Truncated 84-Bit Scalar Multiplication `MC ≥ 87` (beats Track 33's `84` by `+3`!):** -/
theorem p521_smul_low84_mc_ge_87 (C : Track25.MCCircuit 520 84)
    (hC : C.computes p521SmulLow84) :
    87 ≤ C.mcSize :=
  Track25.sharing_mcCircuit_ge_d_add_m (by omega) (by omega)
    p521_smul_low84_indep_and_bias.1 p521_smul_low84_indep_and_bias.2 C hC

/-- **RECORD 3I — Literal `NIST P-521` Truncated 84-Bit Scalar Multiplication Full-`B₂` `C_{B₂}^{nl} ≥ 87` (beats Track 33's `84` by `+3`!):** -/
theorem p521_smul_low84_b2_nl_ge_87 (C : Track25.B2Circuit 520 84)
    (hC : C.computes p521SmulLow84) :
    87 ≤ C.nonlinearGateCount :=
  Track25.sharing_b2Circuit_nl_ge_d_add_m (by omega) (by omega)
    p521_smul_low84_indep_and_bias.1 p521_smul_low84_indep_and_bias.2 C hC

end Section3Deg2LyapunovTrack33

/-! ## Section 4: Master Shield 41 Novel Record Suite (`P521NovelRecordSuite`) -/

/-- Unified `Prop` bundle for **Shield 41 — Novel Record Push on Literal `NIST P-521`**:
1. **Strictly Beyond Boyar–Find on Canonical `MulMod` (`ValidP521Pair`, `p521MulBits`):**
   - `1,054 ≤ C.mcSize` (`MCCircuit`, beats `1,053`),
   - `1,054 ≤ B.nonlinearGateCount` (Full-16-gate `B2Circuit`, beats `1,053`),
   - `1,054 ≤ binaryGateCount C ∧ 11 ≤ notGateCount C ∧ 1,065 ≤ C.size` (`Cslib` De Morgan `BoolCircuit`, beats `1,062`).
2. **Vector-Drop Markov De Morgan `BoolCircuit` Records:**
   - `p521AddModPBool`: `1,040 ≤ binaryGateCount C ∧ 10 ≤ notGateCount C ∧ 1,050 ≤ C.size` (beats `1,040`),
   - `p521SquareModPBool`: `525 ≤ binaryGateCount C ∧ 10 ≤ notGateCount C ∧ 535 ≤ C.size` (beats `533`).
3. **Degree-2 Lyapunov Riesz–Weil Curve & Protocol `MC` / `B₂` / `MAJ ∘ XOR` Records:**
   - `isValidP521X`: `48 ≤ MC` (beats `46`) & `MAJ ∘ XOR > 145,960,376,768,763 > 2^{47.05}` (beats `2^{45.83}`),
   - Taproot symmetric ECDLP: `46 ≤ MC` (beats `44`),
   - BIP-340 even-`y` `lift_x`: `44 ≤ MC` (beats `43`),
   - Scalar multiplication `k ↦ x_j(kG)`: `46 ≤ MC` on LSB & MSB (beats `45`), `37 ≤ MC` on EVERY bit `j < 521` (beats `36`),
   - Truncated 84-bit scalar multiplication `p521SmulLow84`: `87 ≤ MC` & `87 ≤ B₂ NL` (beats `84`). -/
def P521NovelRecordSuite : Prop :=
  (∀ C : Track38.MCCircuit (521 + 521) 521, C.computesOn ValidP521Pair p521MulBits → 1054 ≤ C.mcSize) ∧
  (∀ B : Track38.B2Circuit (521 + 521) 521, B.computesOn ValidP521Pair p521MulBits → 1054 ≤ B.nonlinearGateCount) ∧
  (∀ C : BoolCircuit (521 + 521) 521, (∀ z, ValidP521Pair z → evalBool C z = p521MulBits z) →
    1054 ≤ binaryGateCount C ∧ 11 ≤ notGateCount C ∧ 1065 ≤ C.size) ∧
  (∀ C : BoolCircuit 1042 521, (∀ xy, evalBool C xy = p521AddModPBool xy) →
    1040 ≤ binaryGateCount C ∧ 10 ≤ notGateCount C ∧ 1050 ≤ C.size) ∧
  (∀ C : BoolCircuit 521 521, (∀ x, evalBool C x = p521SquareModPBool x) →
    525 ≤ binaryGateCount C ∧ 10 ≤ notGateCount C ∧ 535 ≤ C.size) ∧
  (∀ C : Track25.MCCircuit 520 1,
    (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidP521X x) → 48 ≤ C.mcSize) ∧
  (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s p521ValidSign →
    145960376768763 < s ∧ 2 ^ 47 < s ∧ 2 ^ 4705 < s ^ 100) ∧
  (∀ C : Track25.MCCircuit 520 1,
    (∀ k : ZMod p521_n, k ≠ 0 →
      ∀ hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520,
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          taprootMidScalarBit p521_n k) → 46 ≤ C.mcSize) ∧
  (∀ C : Track25.MCCircuit 520 1,
    (∀ k : ZMod p521_n, k ≠ 0 → (affPointY (k.val • p521_G)).val % 2 = 0 →
      ∀ hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520,
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) → 44 ≤ C.mcSize) ∧
  (∀ C : Track25.MCCircuit 520 1,
    (∀ k, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • p521_G)).val % 2 = 1)) →
    46 ≤ C.mcSize) ∧
  (∀ C : Track25.MCCircuit 520 1,
    (∀ k, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ 520) % 2 = 1)) →
    46 ≤ C.mcSize) ∧
  (∀ j < 521, ∀ C : Track25.MCCircuit 520 1,
    (∀ k, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ j) % 2 = 1)) →
    37 ≤ C.mcSize) ∧
  (∀ C : Track25.MCCircuit 520 84, C.computes p521SmulLow84 → 87 ≤ C.mcSize) ∧
  (∀ C : Track25.B2Circuit 520 84, C.computes p521SmulLow84 → 87 ≤ C.nonlinearGateCount)

/-- **Master Theorem for Shield 41 (`0 sorry`, `0 native_decide`, standard 3 axioms):** -/
theorem p521_novel_record_suite : P521NovelRecordSuite :=
  ⟨p521_modMul_mc_ge_1054_on_valid,
   p521_modMul_b2_nl_ge_1054_on_valid,
   p521_modMul_bool_size_ge_1065_on_valid,
   p521_addModP_bool_size_ge_1050,
   p521_squareModP_bool_size_ge_535,
   p521_isValidX_mc_ge_48,
   fun _ h => p521_isValidX_maj_xor_gt_145T h,
   p521_taproot_sym_ecdlp_mc_ge_46,
   p521_bip340_lift_x_mc_ge_44,
   p521_smul_x_lsb_mc_ge_46,
   p521_smul_x_msb_mc_ge_46,
   fun j hj C hC => p521_smul_x_any_bit_mc_ge_37 j hj C hC,
   p521_smul_low84_mc_ge_87,
   p521_smul_low84_b2_nl_ge_87⟩

end RhoFloor.P521NovelRecordPush
