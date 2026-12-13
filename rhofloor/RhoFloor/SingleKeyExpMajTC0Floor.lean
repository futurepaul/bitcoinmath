module

public import RhoFloor.WeilCharSumEngine
public import RhoFloor.SingleKeyForsterTC0Floor
public import RhoFloor.MurogaThrThrFloor
public import RhoFloor.Secp384k1CurveFloor
public import RhoFloor.LSBStripAlgebraBridgeFloor
public import RhoFloor.HasseProof

/-!
# Unconditional Exponential Single-Key `signRank`, `UPP`, & Unbounded-Weight `MAJ_s / THR_W ∘ LTF` Floors + Uniform `LSB` Strip Equidistribution

This module wires the 0-axiom, 0-`sorry`, elementary Stepanov–Weil + Bombieri–Perel'muter +
Pólya–Vinogradov character-sum engine (`RhoFloor.WeilCharSumEngine`) directly into:
- Wave 22B's single-key Forster spectral / trigonometric staircase framework
  (`RhoFloor.SingleKeyForsterTC0Floor`),
- the five 384-bit `secp384k1` candidates (`RhoFloor.Secp384k1CurveFloor`), and
- Wave 20/21's single-strip `LSB` algebraic–Boolean suspension bridge
  (`RhoFloor.LSBStripAlgebraBridgeFloor`), and
- Wave 24A's Hadamard–Muroga integer-weight rounding (`RhoFloor.MurogaThrThrFloor`),

delivering five unconditional (standard 3 axioms: `propext`, `Classical.choice`, `Quot.sound`)
breakthroughs on **ONE SINGLE KEY** with **ZERO weight restriction** (arbitrary real weights on
every bottom `RealLTF` gate — and in Pillar 5, arbitrary real weights on BOTH layers!):

1. **Section 1 (Pillar 1) — Unconditional Bitcoin `secp256k1` Exponential Single-Key Floors:**
   * Proves the exact incomplete hyperelliptic Legendre pair-correlation bound
     `|∑_{u < 2^a} ((u + 2^a v₁)³ + 7)((u + 2^a v₂)³ + 7) / p| ≤ 2^139` (`≤ 2^144`) from
     `WeilCharSumEngine.j0_pair_fin_legendreSym_le`.
   * Wires directly into Wave 22B's `SingleKeyForsterTC0Floor.secp256k1_unbalanced_200_55_weil_pv_floors`
     (on the `(2^200, 2^55)` split) AND upgrades to the sharper `(2^197, 2^58)` split via
     `secp256k1_unbalanced_gram_master`:
     - **`150,000,000 < signRank (secpSplitSignMatrix 200 55)`** (`> 2^27`) and
       **`379,000,000 < signRank (secpSplitSignMatrix 197 58)`** (`> 2^28`),
     - **`28 ≤ UPP`** on `(200, 55)` and **`29 ≤ UPP`** on `(197, 58)`,
     - **`5,000,000 < ∑ j, (wTop j).natAbs`** (`> 2^21`) and **`13,500,000 < ∑ j, (wTop j).natAbs`**
       (`> 2^23`) for EVERY unbounded-weight `THR_W ∘ RealLTF` computing `isValidSecpXBool`,
     - **`5,000,000 < s`** and **`13,500,000 < s`** for EVERY unbounded-weight `Depth2MajCircuit 256 s`,
       `TH_t^s ∘ RealLTF`, and `MAJ_s ∘ RealLTF` computing `isValidSecpXBool`!

2. **Section 2 (Pillar 2) — Unconditional 384-Bit `secp384k1` Jump Across ALL FIVE Candidates:**
   * Proves a universal 384-bit `j = 0` curve theorem (`j0_384bit_unconditional_singleKey_exp_floors`)
     on the unbalanced `(2^293, 2^90)` split for ANY prime `2^383 < p < 2^384` and `(b : ZMod p) ≠ 0`
     (accounting explicitly for the `≤ 3 + 3 = 6` possible cubic roots where `x³ + b ≡ 0 (mod p)`
     and proving nonconstancy automatically from `abs_sum_fin_quadraticChar_eval_le`):
     - **`2^44 < signRank`** (`> 17.5 × 10^12`, smashing `2^40` by `16×`),
     - **`45 ≤ UPP`** (smashing `41`),
     - **`2^39 < ∑ j, (wTop j).natAbs`** and **`2^39 < s`** (`> 549 × 10^9` unbounded-weight voters
       on ONE single 384-bit key, smashing `2^33` by `64×`)!
   * Instantiates cleanly across ALL FIVE `secp384k1` candidates (`callebtc384k1`, `roasbeefMain384k1`,
     `roasbeefSmallC384k1`, `roasbeefTwistOptB11`, `roasbeefLeanCert384k1`).

3. **Section 3 (Pillar 3) — Single-Clock Linear Control vs. Bitcoin `secp256k1` Unconditional
   Exponential Separation:**
   * Side-by-side separation on ONE single 256-bit key: single-clock `modAffineLSB` collapses to
     `signRank ≤ 2`, `UPP = 3`, `MajOfLTF 3` (`s = 3`, `weightSum = 3`), and `TC0Circuit 256 2`
     of size `257`, while `isValidSecpXBool` unconditionally requires `signRank > 379,000,000`,
     `UPP ≥ 29`, and `> 13,500,000` arbitrary-real-weight majority voters!

4. **Section 4 (Pillar 4) — `ProgressionFourier` 1D & 2D `LSB` Progression Equidistribution Upgrade
   for Smuggler #1 (`LSBStripAlgebraBridgeFloor`):**
   * Proves that every `mod 2^k` `LSB` pasta strip `lsbStripXSet p k r₀` is an arithmetic
     progression (`IsArithProgression`) and derives the uniform point-count equidistribution law
     `|#(curve points in strip) - #(x in strip)| ≤ (2 + 3 log p) √p` for every `j = 0` curve.
   * On Bitcoin `secp256k1` (wired through `HasseProof.secp256k1_every_point_in_subgroup` for exact
     cofactor-1 point bijection), proves that for EVERY `k ≤ 114` and EVERY residue `r₀ < 2^k`,
     the strip holds `> 3 · 2^(254 - k)` affine `secp256k1` points (`> 2^(255 - k)`) and — via
     `LSBStripAlgebraBridgeFloor.secp256k1_single_lsb_strip_rat_bound_sharp` — EVERY SINGLE
     `mod 2^k` strip individually forces **`2^(251 - 2k) < max P_q.totalDegree Q_q.totalDegree`**
     (e.g. `> 2^23 = 8,388,608` on EVERY strip at `k = 114`)!
   * Exports the 2D `LSB`-box `ProgressionFourier` discrepancy theorem
     (`lsb_2d_box_fourier_discrepancy`) via `WeilCharSumEngine.abs_card_mem_prod_sub_le_nine_mul_sq_log`.

5. **Section 6 (Pillar 5) — Unconditional Completely Unrestricted `THR_s ∘ THR` (Arbitrary Real
   Weights on BOTH Layers!):**
   * Wires `13,500,000 < ∑ |wTop_j|` and `2^39 < ∑ |wTop_j|` straight into `MurogaThrThrFloor`
     (`murogaWeightBound 16 = 7,021,920 ≤ 13,500,000` and `murogaWeightBound 24 ≤ 2^39`), proving
     unconditional **`17 ≤ s` (`18 ≤ TC0Circuit.size`)** on ONE single 256-bit Bitcoin `secp256k1`
     key (`secp256k1_isValidSecpX_unconditional_unrestricted_thrOfThr_ge_17`) and **`25 ≤ s`
     (`26 ≤ TC0Circuit.size`)** across ALL FIVE 384-bit `secp384k1` candidates
     (`all_five_secp384k1_unconditional_unrestricted_thrOfThr_ge_25`)!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace RhoFloor.SingleKeyExpMajTC0Floor

open scoped Matrix BigOperators Polynomial
open RhoFloor.WeilCharSumEngine
open RhoFloor.SingleKeyForsterTC0Floor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.SingleKeyMajTC0Floor
open RhoFloor.KaneWilliamsTC0Floor
open RhoFloor.CommunicationFloor
open RhoFloor.MAJ3SpectralPush
open RhoFloor.PTFFloor
open RhoFloor.GoldreichLevin
open RhoFloor.FormulaHittingFloor
open RhoFloor.RangeAvoidance
open RhoFloor.CircuitDefs
open RhoFloor.AC0Floor
open RhoFloor.TC0FunnelFloor
open RhoFloor.Secp384k1CurveFloor
open RhoFloor.LSBStripAlgebraBridgeFloor

/-! ## Shared Analytic Helpers -/

private theorem real_log_lt_of_lt_two_pow {p k : ℕ} (hp : 0 < p) (hlt : p < 2 ^ k) :
    Real.log (p : ℝ) < (k : ℝ) * 0.6931471808 := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hltR : (p : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hlt
  calc Real.log (p : ℝ)
      < Real.log ((2 : ℝ) ^ k) := Real.log_lt_log hpR hltR
    _ = (k : ℝ) * Real.log 2 := Real.log_pow 2 k
    _ ≤ (k : ℝ) * 0.6931471808 := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hlog2 := Real.log_two_lt_d9
        nlinarith

private theorem real_sqrt_le_two_pow_of_le {p m : ℕ} (hle : p ≤ 2 ^ (2 * m)) :
    Real.sqrt (p : ℝ) ≤ (2 : ℝ) ^ m := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcast : (p : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by exact_mod_cast hle
  calc (p : ℝ) ≤ (2 : ℝ) ^ (2 * m) := hcast
    _ = ((2 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm]

private theorem sin_odd_angle_pos_aux {m r : ℕ} (hr : r < m) :
    0 < Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity
  · have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hr' : (2 * (r : ℝ) + 1) < 2 * (m : ℝ) := by
      exact_mod_cast (show 2 * r + 1 < 2 * m by omega)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * m)]
    nlinarith [Real.pi_pos]

private theorem stairConst_nonneg (m : ℕ) : 0 ≤ stairConst m := by
  unfold stairConst
  have hsum : 0 ≤ ∑ r ∈ Finset.range m,
      1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) :=
    Finset.sum_nonneg fun r hr => (one_div_pos.mpr (sin_odd_angle_pos_aux (Finset.mem_range.mp hr))).le
  positivity

private theorem stairConst_2pow58_le : stairConst (2 ^ 58) ≤ 27 := by
  have h := stairConst_two_pow_le 58 (by decide)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4pi : 4 / Real.pi ≤ 4 / 3.1415 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
  have hnn : 0 ≤ (1 : ℝ) + (1 / 2 : ℝ) * ((58 - 1 : ℕ) : ℝ) * Real.log 2 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hle : (1 : ℝ) + (1 / 2 : ℝ) * ((58 - 1 : ℕ) : ℝ) * Real.log 2 ≤ 1 + 28.5 * 0.6931471808 := by
    have : ((58 - 1 : ℕ) : ℝ) = 57 := by norm_num
    rw [this]; linarith
  have hprod := mul_le_mul h4pi hle hnn (by norm_num)
  calc stairConst (2 ^ 58)
      ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((58 - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14 := h
    _ ≤ (4 / 3.1415 : ℝ) * (1 + 28.5 * 0.6931471808) + 3.1416 / 14 := by linarith
    _ ≤ 27 := by norm_num

private theorem stairConst_2pow90_le : stairConst (2 ^ 90) ≤ 41 := by
  have h := stairConst_two_pow_le 90 (by decide)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4pi : 4 / Real.pi ≤ 4 / 3.1415 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
  have hnn : 0 ≤ (1 : ℝ) + (1 / 2 : ℝ) * ((90 - 1 : ℕ) : ℝ) * Real.log 2 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hle : (1 : ℝ) + (1 / 2 : ℝ) * ((90 - 1 : ℕ) : ℝ) * Real.log 2 ≤ 1 + 44.5 * 0.6931471808 := by
    have : ((90 - 1 : ℕ) : ℝ) = 89 := by norm_num
    rw [this]; linarith
  have hprod := mul_le_mul h4pi hle hnn (by norm_num)
  calc stairConst (2 ^ 90)
      ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((90 - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14 := h
    _ ≤ (4 / 3.1415 : ℝ) * (1 + 44.5 * 0.6931471808) + 3.1416 / 14 := by linarith
    _ ≤ 41 := by norm_num

/-! ## Section 1 (Pillar 1): Unconditional Bitcoin `secp256k1` Exponential Single-Key Floors -/

section Secp256k1UnconditionalFloors

private theorem zmod_natCast_ne_of_lt {p a b : ℕ} (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    ((a : ℤ) : ZMod p) ≠ ((b : ℤ) : ZMod p) := by
  intro heq
  have heqN : (a : ZMod p) = (b : ZMod p) := by simpa only [Int.cast_natCast] using heq
  have hval := congrArg ZMod.val heqN
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hne hval

/-- **Unconditional Hyperelliptic Legendre Pair-Correlation Bound on Bitcoin `secp256k1`:**
For ANY split `(a, b)` with `a + b ≤ 255` and ANY distinct `v₁ ≠ v₂ : Fin (2^b)`, the incomplete
degree-6 hyperelliptic character sum satisfies `≤ 2^139` (with `< 1073 · 2^128`), proved directly
from our 0-axiom Stepanov–Weil + Bombieri–Perel'muter + Pólya–Vinogradov engine! -/
theorem secp256k1_hyperelliptic_pair_sum_le_2pow139 (a b : ℕ) (hab : a + b ≤ 255)
    (v₁ v₂ : Fin (2 ^ b)) (hne : v₁ ≠ v₂) :
    |∑ u : Fin (2 ^ a),
      (legendreSym Secp256k1.p
        ((((u.val + 2 ^ a * v₁.val : ℕ) : ℤ) ^ 3 + 7) *
         (((u.val + 2 ^ a * v₂.val : ℕ) : ℤ) ^ 3 + 7)) : ℝ)| ≤ (2 : ℝ) ^ 139 := by
  have hp5 : 5 ≤ Secp256k1.p := by decide
  have hb7 : ((7 : ℤ) : ZMod Secp256k1.p) ≠ 0 := by
    intro h0
    have hdvd : Secp256k1.p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 Secp256k1.p).mp (by simpa using h0)
    have hle : Secp256k1.p ≤ 7 := Nat.le_of_dvd (by decide) hdvd
    have hgt : 7 < Secp256k1.p := by decide
    omega
  have hpow_lt_p : 2 ^ (a + b) < Secp256k1.p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hab) (by decide : 2 ^ 255 < Secp256k1.p)
  have hHa : 2 ^ a ≤ Secp256k1.p :=
    (Nat.pow_le_pow_right (by decide) (by omega : a ≤ a + b)).trans hpow_lt_p.le
  have hs_lt : ∀ v : Fin (2 ^ b), 2 ^ a * v.val < Secp256k1.p := fun v => by
    have h1 : 2 ^ a * v.val < 2 ^ a * 2 ^ b := Nat.mul_lt_mul_of_pos_left v.isLt (Nat.two_pow_pos a)
    rw [← pow_add] at h1
    exact h1.trans hpow_lt_p
  have hs_ne : (((2 ^ a * v₁.val : ℕ) : ℤ) : ZMod Secp256k1.p) ≠
      (((2 ^ a * v₂.val : ℕ) : ℤ) : ZMod Secp256k1.p) :=
    zmod_natCast_ne_of_lt (hs_lt v₁) (hs_lt v₂) fun heq =>
      hne (Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) heq))
  have hweil := WeilCharSumEngine.j0_pair_fin_legendreSym_le (p := Secp256k1.p) hp5 hb7 hs_ne hHa
  have hsum_eq :
      (∑ u : Fin (2 ^ a),
        (legendreSym Secp256k1.p
          ((((u.val + 2 ^ a * v₁.val : ℕ) : ℤ) ^ 3 + 7) *
           (((u.val + 2 ^ a * v₂.val : ℕ) : ℤ) ^ 3 + 7)) : ℝ)) =
      ∑ u : Fin (2 ^ a),
        (legendreSym Secp256k1.p
          ((((u.val : ℤ) + ((2 ^ a * v₁.val : ℕ) : ℤ)) ^ 3 + 7) *
           (((u.val : ℤ) + ((2 ^ a * v₂.val : ℕ) : ℤ)) ^ 3 + 7)) : ℝ) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    push_cast; rfl
  rw [hsum_eq]
  have hlog : Real.log (Secp256k1.p : ℝ) < 178 := by
    have h := real_log_lt_of_lt_two_pow (p := Secp256k1.p) (k := 256) (by decide) (by decide)
    linarith
  have hsqrt : Real.sqrt (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ 128 :=
    real_sqrt_le_two_pow_of_le (m := 128) (by decide)
  have hsqrt_nn : 0 ≤ Real.sqrt (Secp256k1.p : ℝ) := Real.sqrt_nonneg _
  have hcoef_nn : 0 ≤ 5 + 6 * Real.log (Secp256k1.p : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (Secp256k1.p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by decide : 1 ≤ Secp256k1.p))
    linarith
  calc |∑ u : Fin (2 ^ a),
          (legendreSym Secp256k1.p
            ((((u.val : ℤ) + ((2 ^ a * v₁.val : ℕ) : ℤ)) ^ 3 + 7) *
             (((u.val : ℤ) + ((2 ^ a * v₂.val : ℕ) : ℤ)) ^ 3 + 7)) : ℝ)|
      ≤ (5 + 6 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ) := hweil
    _ ≤ (5 + 6 * 178) * (2 : ℝ) ^ 128 :=
        mul_le_mul (by linarith) hsqrt hsqrt_nn (by norm_num)
    _ ≤ (2 : ℝ) ^ 139 := by norm_num

/-- Direct `≤ 2^144` specialization on the `(2^200, 2^55)` split matching Wave 22B's hypothesis. -/
theorem secp256k1_hyperelliptic_pair_sum_le_2pow144
    (v₁ v₂ : Fin (2 ^ 55)) (hne : v₁ ≠ v₂) :
    |∑ u : Fin (2 ^ 200),
      (legendreSym Secp256k1.p
        ((((u.val + 2 ^ 200 * v₁.val : ℕ) : ℤ) ^ 3 + 7) *
         (((u.val + 2 ^ 200 * v₂.val : ℕ) : ℤ) ^ 3 + 7)) : ℝ)| ≤ (2 : ℝ) ^ 144 :=
  (secp256k1_hyperelliptic_pair_sum_le_2pow139 200 55 (by decide) v₁ v₂ hne).trans (by norm_num)

/-- **Unconditional Bitcoin `secp256k1` Single-Key Exponential Floors on `(2^200, 2^55)`
(Direct Wiring into Wave 22B `secp256k1_unbalanced_200_55_weil_pv_floors`):**
Unconditionally (`0 sorry`, standard 3 axioms, ZERO weight restriction on bottom `RealLTF` gates):
1. **`150,000,000 < signRank (secpSplitSignMatrix 200 55)`** (`> 2^27`),
2. **`28 ≤ P.depth`** for EVERY `UPP` communication protocol on `(2^200, 2^55)`,
3. **`5,000,000 < ∑ j, (wTop j).natAbs`** (`> 2^21`) for EVERY unbounded-weight `THR_W ∘ RealLTF`,
4. **`5,000,000 < s`** (`> 2^21`) for EVERY unbounded-weight `Depth2MajCircuit 256 s`! -/
theorem secp256k1_unconditional_singleKey_exp_floors_200_55 :
    150000000 < signRank (secpSplitSignMatrix 200 55) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 200)) (Fin (2 ^ 55)),
      P.Computes (fun u v => isValidSecpXBool (splitLowBits 200 55 256 0 u v)) → 28 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 256) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < Secp256k1.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 256 x)) = isValidSecpXBool (encodeNat 256 x)) →
      5000000 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      5000000 < s) :=
  secp256k1_unbalanced_200_55_weil_pv_floors secp256k1_hyperelliptic_pair_sum_le_2pow144

/-- **Sharpened Unconditional Bitcoin `secp256k1` Single-Key Exponential Floors on `(2^197, 2^58)`:**
Using our exact `≤ 2^139` pair-correlation bound directly in `secp256k1_unbalanced_gram_master` on
the `(2^197, 2^58)` split (`2^197 + (2^58 - 1) · 2^139 ≤ 2^198`, so `‖M‖_op ≤ 2^99` and
`√(2^255) / 2^99 = √(2^57) > 379,000,000 > 2^28`), we obtain unconditionally on ONE SINGLE
256-bit Bitcoin key with ZERO weight restriction:
1. **`379,000,000 < signRank (secpSplitSignMatrix 197 58)`** (`> 2^28`),
2. **`29 ≤ P.depth`** for EVERY `UPP` communication protocol on `(2^197, 2^58)`,
3. **`13,500,000 < ∑ j, (wTop j).natAbs`** (`> 2^23`) for EVERY unbounded-weight `THR_W ∘ RealLTF`,
4. **`13,500,000 < s`** (`> 2^23` — **OVER 13.5 MILLION ARBITRARY-REAL-WEIGHT MAJORITY VOTERS!**)
   for EVERY `Depth2MajCircuit 256 s`, `TH_t^s ∘ RealLTF`, and `MAJ_s ∘ RealLTF`! -/
theorem secp256k1_unconditional_singleKey_exp_floors_197_58 :
    379000000 < signRank (secpSplitSignMatrix 197 58) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 197)) (Fin (2 ^ 58)),
      P.Computes (fun u v => isValidSecpXBool (splitLowBits 197 58 256 0 u v)) → 29 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 256) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < Secp256k1.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 256 x)) = isValidSecpXBool (encodeNat 256 x)) →
      13500000 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      13500000 < s) := by
  obtain ⟨_, hSR, hThr, hMaj⟩ := secp256k1_unbalanced_gram_master 197 58 (by decide) (by decide)
    ((2 : ℝ) ^ 139) (by positivity)
    (secp256k1_hyperelliptic_pair_sum_le_2pow139 197 58 (by decide))
  set B : ℝ := Real.sqrt ((2 : ℝ) ^ 197 + ((2 ^ 58 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ 139)
  have hB_le : B ≤ (2 : ℝ) ^ 99 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : ((2 ^ 58 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 58 := by exact_mod_cast Nat.sub_le (2 ^ 58) 1
    have h2 : ((2 ^ 58 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ 139 ≤ (2 : ℝ) ^ 58 * (2 : ℝ) ^ 139 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hpow : (2 : ℝ) ^ 197 + (2 : ℝ) ^ 58 * (2 : ℝ) ^ 139 = ((2 : ℝ) ^ 99) ^ 2 := by norm_num
    linarith
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hSR_gt : 379000000 < signRank (secpSplitSignMatrix 197 58) := by
    by_contra hle
    have hd : (signRank (secpSplitSignMatrix 197 58) : ℝ) ≤ 379000000 := by
      exact_mod_cast (not_lt.mp hle)
    have h1 : Real.sqrt ((2 : ℝ) ^ 255) ≤ (379000000 : ℝ) * (2 : ℝ) ^ 99 := by
      calc Real.sqrt ((2 : ℝ) ^ 255)
          ≤ (signRank (secpSplitSignMatrix 197 58) : ℝ) * B := hSR
        _ ≤ 379000000 * (2 : ℝ) ^ 99 := mul_le_mul hd hB_le hB_nn (by norm_num)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity), mul_pow] at hsq
    have hcontra : (379000000 : ℝ) ^ 2 * ((2 : ℝ) ^ 99) ^ 2 < (2 : ℝ) ^ 255 := by
      have hpow : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 57 * ((2 : ℝ) ^ 99) ^ 2 := by norm_num
      rw [hpow]
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ 99) ^ 2 := by positivity
      have hnum : (379000000 : ℝ) ^ 2 < (2 : ℝ) ^ 57 := by norm_num
      nlinarith
    linarith
  have hW_gt : ∀ W : ℕ, Real.sqrt ((2 : ℝ) ^ 255) ≤ (W : ℝ) * (stairConst (2 ^ 58) + 1) * B →
      13500000 < W := by
    intro W hW
    have hsc : stairConst (2 ^ 58) + 1 ≤ 28 := by linarith [stairConst_2pow58_le]
    have hsc_nn : 0 ≤ stairConst (2 ^ 58) + 1 := by linarith [stairConst_nonneg (2 ^ 58)]
    by_contra hle
    have hWR : (W : ℝ) ≤ 13500000 := by exact_mod_cast (not_lt.mp hle)
    have h1 : Real.sqrt ((2 : ℝ) ^ 255) ≤ (13500000 : ℝ) * 28 * (2 : ℝ) ^ 99 := by
      calc Real.sqrt ((2 : ℝ) ^ 255)
          ≤ (W : ℝ) * (stairConst (2 ^ 58) + 1) * B := hW
        _ ≤ (13500000 * 28) * (2 : ℝ) ^ 99 :=
            mul_le_mul (mul_le_mul hWR hsc hsc_nn (by norm_num)) hB_le hB_nn (by norm_num)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity), mul_pow] at hsq
    have hcontra : ((13500000 : ℝ) * 28) ^ 2 * ((2 : ℝ) ^ 99) ^ 2 < (2 : ℝ) ^ 255 := by
      have hpow : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 57 * ((2 : ℝ) ^ 99) ^ 2 := by norm_num
      rw [hpow]
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ 99) ^ 2 := by positivity
      have hnum : ((13500000 : ℝ) * 28) ^ 2 < (2 : ℝ) ^ 57 := by norm_num
      nlinarith
    linarith
  refine ⟨hSR_gt, ?_, fun s g wTop θTop hC => hW_gt _ (hThr s g wTop θTop hC),
    fun s C hC => hW_gt _ (hMaj s C hC)⟩
  intro P hP
  have hle := (upp_signRank_le P _ hP).1.trans (upp_signRank_le P _ hP).2
  have hgt : 2 ^ 28 < 2 ^ P.depth := lt_of_lt_of_le (by decide : 2 ^ 28 < 379000000) (hSR_gt.le.trans hle)
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
  omega

/-- Standalone flagship: `2^27 < signRank` (`> 150,000,000`) on `(200, 55)` and `2^28 < signRank`
(`> 379,000,000`) on `(197, 58)` for single-key Bitcoin `secp256k1`. -/
theorem secp256k1_isValidSecpX_unbounded_signRank_gt_2pow27 :
    2 ^ 27 < signRank (secpSplitSignMatrix 200 55) ∧
    150000000 < signRank (secpSplitSignMatrix 200 55) ∧
    2 ^ 28 < signRank (secpSplitSignMatrix 197 58) ∧
    379000000 < signRank (secpSplitSignMatrix 197 58) :=
  ⟨lt_trans (by decide) secp256k1_unconditional_singleKey_exp_floors_200_55.1,
   secp256k1_unconditional_singleKey_exp_floors_200_55.1,
   lt_trans (by decide) secp256k1_unconditional_singleKey_exp_floors_197_58.1,
   secp256k1_unconditional_singleKey_exp_floors_197_58.1⟩

/-- Standalone flagship: single-key Bitcoin `secp256k1` `UPP` communication complexity is `≥ 28`
on `(200, 55)` and `≥ 29` on `(197, 58)`. -/
theorem secp256k1_isValidSecpX_unbounded_upp_ge_28 :
    (∀ P : UPPProtocol (Fin (2 ^ 200)) (Fin (2 ^ 55)),
      P.Computes (fun u v => isValidSecpXBool (splitLowBits 200 55 256 0 u v)) → 28 ≤ P.depth) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 197)) (Fin (2 ^ 58)),
      P.Computes (fun u v => isValidSecpXBool (splitLowBits 197 58 256 0 u v)) → 29 ≤ P.depth) :=
  ⟨secp256k1_unconditional_singleKey_exp_floors_200_55.2.1,
   secp256k1_unconditional_singleKey_exp_floors_197_58.2.1⟩

/-- Standalone flagship: EVERY unbounded-weight `THR_W ∘ RealLTF` computing `isValidSecpXBool` on
one single 256-bit Bitcoin key requires top-gate `ℓ₁` weight sum **`> 13,500,000`** (`> 2^23`,
smashing Smuggler #2's 100-voter wall by `> 135,000×` with ZERO weight restriction!). -/
theorem secp256k1_isValidSecpX_unbounded_thrOfLTF_weightSum_gt_13M
    {s : ℕ} (g : Fin s → RealLTF 256) (wTop : Fin s → ℤ) (θTop : ℤ)
    (hC : ∀ x < Secp256k1.p,
      evalLTF wTop θTop (fun j => (g j).eval (encodeNat 256 x)) = isValidSecpXBool (encodeNat 256 x)) :
    2 ^ 21 < ∑ j : Fin s, (wTop j).natAbs ∧
    5000000 < ∑ j : Fin s, (wTop j).natAbs ∧
    2 ^ 23 < ∑ j : Fin s, (wTop j).natAbs ∧
    13500000 < ∑ j : Fin s, (wTop j).natAbs := by
  have h13 := secp256k1_unconditional_singleKey_exp_floors_197_58.2.2.1 s g wTop θTop hC
  exact ⟨by omega, by omega, by omega, h13⟩

/-- Standalone flagship: EVERY unbounded-weight `Depth2MajCircuit 256 s`, `TH_t^s ∘ RealLTF`, and
balanced `MAJ_s ∘ RealLTF` computing `isValidSecpXBool` on one single 256-bit Bitcoin key requires
**`> 13,500,000`** (`> 2^23`) Layer-1 halfspaces (ZERO weight restriction!). -/
theorem secp256k1_isValidSecpX_unbounded_majOfLTF_gt_13M :
    (∀ (s : ℕ) (C : Depth2MajCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      2 ^ 21 < s ∧ 5000000 < s ∧ 2 ^ 23 < s ∧ 13500000 < s) ∧
    (∀ (s t : ℕ) (g : Fin s → RealLTF 256),
      (∀ x < Secp256k1.p, evalThSRealLTF t g (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      13500000 < s) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 256),
      (∀ x < Secp256k1.p, evalMajSRealLTF g (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      13500000 < s) := by
  refine ⟨fun s C hC => ?_, fun s t g hC => ?_, fun s g hC => ?_⟩
  · have h13 := secp256k1_unconditional_singleKey_exp_floors_197_58.2.2.2 s C hC
    exact ⟨by omega, by omega, by omega, h13⟩
  · exact secp256k1_unconditional_singleKey_exp_floors_197_58.2.2.2 s ⟨g, (t : ℤ)⟩ fun x hx => by
      rw [← evalThSRealLTF_eq_depth2Maj]; exact hC x hx
  · exact secp256k1_unconditional_singleKey_exp_floors_197_58.2.2.2 s ⟨g, ((s / 2 + 1 : ℕ) : ℤ)⟩ fun x hx => by
      rw [← evalThSRealLTF_eq_depth2Maj]; exact hC x hx

end Secp256k1UnconditionalFloors

/-! ## Section 2 (Pillar 2): Unconditional 384-Bit `secp384k1` Jump Across All Five Candidates -/

section Secp384k1Jump

/-- Valid affine `x`-coordinate predicate for any `j = 0` curve `y² = x³ + b (mod p)` on `ℕ`. -/
noncomputable def isValidJ0XNat (p b x : ℕ) : Bool :=
  @decide (x < p ∧ ∃ y : ZMod p, y ^ 2 = (x : ZMod p) ^ 3 + (b : ZMod p))
    (Classical.propDecidable _)

/-- `w`-bit Boolean predicate `isValidJ0XBool p b w` for `y² = x³ + b (mod p)`. -/
noncomputable def isValidJ0XBool (p b w : ℕ) (xb : Cube w) : Bool :=
  isValidJ0XNat p b (decodeNat xb)

/-- Sign matrix of `isValidJ0XBool p b w` across the low-bits split `(u : Fin (2^a), v : Fin (2^bSplit))`. -/
noncomputable def j0SplitSignMatrix (p b w a bSplit : ℕ) :
    Matrix (Fin (2 ^ a)) (Fin (2 ^ bSplit)) ℝ :=
  boolSignMatrix (fun u v => isValidJ0XBool p b w (splitLowBits a bSplit w 0 u v))

private theorem isValidJ0XNat_eq_true_iff (p b x : ℕ) :
    isValidJ0XNat p b x = true ↔
      x < p ∧ ∃ y : ZMod p, y ^ 2 = (x : ZMod p) ^ 3 + (b : ZMod p) := by
  unfold isValidJ0XNat
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private theorem j0_boolSign_eq_neg_legendreSym_of_ne_zero {p : ℕ} [Fact p.Prime] {b x : ℕ}
    (hx : x < p) (hz : (x : ZMod p) ^ 3 + (b : ZMod p) ≠ 0) :
    (boolSign (isValidJ0XNat p b x) : ℝ) = -(legendreSym p ((x : ℤ) ^ 3 + (b : ℤ)) : ℝ) := by
  have hzZ : ((((x : ℤ) ^ 3 + (b : ℤ) : ℤ) : ZMod p)) ≠ 0 := by
    simpa [Int.cast_add, Int.cast_pow, Int.cast_natCast] using hz
  cases h : isValidJ0XNat p b x
  · have hnot : ¬ IsSquare ((((x : ℤ) ^ 3 + (b : ℤ) : ℤ) : ZMod p)) := by
      rintro ⟨y, hy⟩
      have hy' : y ^ 2 = (x : ZMod p) ^ 3 + (b : ZMod p) := by
        rw [sq, ← hy]; push_cast; rfl
      have ht := (isValidJ0XNat_eq_true_iff p b x).mpr ⟨hx, y, hy'⟩
      rw [h] at ht; exact Bool.noConfusion ht
    have hleg : legendreSym p ((x : ℤ) ^ 3 + (b : ℤ)) = -1 :=
      (legendreSym.eq_neg_one_iff p).mpr hnot
    simp [boolSign, hleg]
  · obtain ⟨_, y, hy⟩ := (isValidJ0XNat_eq_true_iff p b x).mp h
    have hsq : IsSquare ((((x : ℤ) ^ 3 + (b : ℤ) : ℤ) : ZMod p)) :=
      ⟨y, by rw [← sq, hy]; push_cast; rfl⟩
    have hleg : legendreSym p ((x : ℤ) ^ 3 + (b : ℤ)) = 1 :=
      (legendreSym.eq_one_iff p hzZ).mpr hsq
    simp [boolSign, hleg]

private theorem cubic_shift_zeros_card_le_three {p : ℕ} [Fact p.Prime] {H : ℕ} (hH : H ≤ p)
    (s b : ZMod p) :
    (Finset.univ.filter fun u : Fin H => ((u.val : ZMod p) + s) ^ 3 + b = 0).card ≤ 3 := by
  classical
  let g : (ZMod p)[X] := (Polynomial.X + Polynomial.C s) ^ 3 + Polynomial.C b
  have hpow : ((Polynomial.X + Polynomial.C s : (ZMod p)[X]) ^ 3).Monic :=
    (Polynomial.monic_X_add_C s).pow 3
  have hpow_deg : ((Polynomial.X + Polynomial.C s : (ZMod p)[X]) ^ 3).degree =
      (((Polynomial.X + Polynomial.C s : (ZMod p)[X]) ^ 3).natDegree : WithBot ℕ) :=
    Polynomial.degree_eq_natDegree hpow.ne_zero
  have hdegC : (Polynomial.C b : (ZMod p)[X]).degree <
      ((Polynomial.X + Polynomial.C s : (ZMod p)[X]) ^ 3).degree := by
    rw [hpow_deg, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hg_mon : g.Monic :=
    Polynomial.monic_of_degree_le ((Polynomial.X + Polynomial.C s) ^ 3).natDegree
      (Polynomial.degree_add_le_of_degree_le hpow_deg.le (hdegC.le.trans hpow_deg.le))
      (by
        rw [Polynomial.coeff_add,
          Polynomial.coeff_eq_zero_of_degree_lt (p := Polynomial.C b) (by rwa [← hpow_deg]),
          add_zero]
        exact hpow)
  have hg_deg : g.natDegree = 3 := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdegC, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_add_C, mul_one]
  have hcard_le :
      (Finset.univ.filter fun u : Fin H => ((u.val : ZMod p) + s) ^ 3 + b = 0).card ≤
        g.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun u : Fin H => (u.val : ZMod p)) ?_ ?_
    · intro u hu
      have hzero : ((u.val : ZMod p) + s) ^ 3 + b = 0 :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      exact Finset.mem_coe.mpr
        (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hg_mon.ne_zero).mpr (by simpa [Polynomial.IsRoot, g] using hzero)))
    · intro u₁ _ u₂ _ heq
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (u₁.isLt.trans_le hH),
        ZMod.val_natCast_of_lt (u₂.isLt.trans_le hH)] at hval
      exact Fin.ext hval
  exact hcard_le.trans ((Multiset.toFinset_card_le g.roots).trans ((Polynomial.card_roots' g).trans hg_deg.le))

private theorem j0_gram_offdiag_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b w a bSplit : ℕ} (hb : (b : ZMod p) ≠ 0) (habw : a + bSplit ≤ w)
    (hpow_lt : 2 ^ (a + bSplit) < p) (v₁ v₂ : Fin (2 ^ bSplit)) (hne : v₁ ≠ v₂) :
    |∑ u : Fin (2 ^ a),
      j0SplitSignMatrix p b w a bSplit u v₁ * j0SplitSignMatrix p b w a bSplit u v₂| ≤
      (5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) + 6 := by
  classical
  have hHa : 2 ^ a ≤ p :=
    (Nat.pow_le_pow_right (by decide) (by omega : a ≤ a + bSplit)).trans hpow_lt.le
  have hlt_w : ∀ (u : Fin (2 ^ a)) (v : Fin (2 ^ bSplit)), u.val + 2 ^ a * v.val < 2 ^ w := fun u v => by
    have h1 : u.val + 2 ^ a * v.val < 2 ^ (a + bSplit) := by
      rw [pow_add]; have hu := u.isLt; have hv := v.isLt; have hp := Nat.two_pow_pos a; nlinarith
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) habw)
  have hlt_p : ∀ (u : Fin (2 ^ a)) (v : Fin (2 ^ bSplit)), u.val + 2 ^ a * v.val < p := fun u v => by
    have h1 : u.val + 2 ^ a * v.val < 2 ^ (a + bSplit) := by
      rw [pow_add]; have hu := u.isLt; have hv := v.isLt; have hp := Nat.two_pow_pos a; nlinarith
    exact h1.trans hpow_lt
  let s₁ : ℤ := (2 ^ a * v₁.val : ℕ)
  let s₂ : ℤ := (2 ^ a * v₂.val : ℕ)
  let L : Fin (2 ^ a) → ℝ := fun u =>
    (legendreSym p ((((u.val : ℤ) + s₁) ^ 3 + (b : ℤ)) * (((u.val : ℤ) + s₂) ^ 3 + (b : ℤ))) : ℝ)
  let M : Fin (2 ^ a) → ℝ := fun u =>
    j0SplitSignMatrix p b w a bSplit u v₁ * j0SplitSignMatrix p b w a bSplit u v₂
  let bad₁ : Finset (Fin (2 ^ a)) :=
    Finset.univ.filter fun u => ((u.val : ZMod p) + (s₁ : ZMod p)) ^ 3 + (b : ZMod p) = 0
  let bad₂ : Finset (Fin (2 ^ a)) :=
    Finset.univ.filter fun u => ((u.val : ZMod p) + (s₂ : ZMod p)) ^ 3 + (b : ZMod p) = 0
  have hbad1 : bad₁.card ≤ 3 := cubic_shift_zeros_card_le_three hHa (s₁ : ZMod p) (b : ZMod p)
  have hbad2 : bad₂.card ≤ 3 := cubic_shift_zeros_card_le_three hHa (s₂ : ZMod p) (b : ZMod p)
  have hdiff_pt : ∀ u : Fin (2 ^ a),
      |M u - L u| ≤ if u ∈ bad₁ ∪ bad₂ then (1 : ℝ) else 0 := fun u => by
    have hdecode : ∀ v : Fin (2 ^ bSplit),
        j0SplitSignMatrix p b w a bSplit u v =
          (boolSign (isValidJ0XNat p b (u.val + 2 ^ a * v.val)) : ℝ) := fun v => by
      unfold j0SplitSignMatrix boolSignMatrix isValidJ0XBool splitLowBits
      simp only [Matrix.of_apply, mul_zero, add_zero]
      rw [decodeNat_encodeNat w _ (hlt_w u v)]
    by_cases hmem : u ∈ bad₁ ∪ bad₂
    · simp only [hmem, ↓reduceIte]
      have hL0 : L u = 0 := by
        have hzero_prod :
            ((((((u.val : ℤ) + s₁) ^ 3 + (b : ℤ)) * (((u.val : ℤ) + s₂) ^ 3 + (b : ℤ)) : ℤ) : ZMod p)) = 0 := by
          rcases Finset.mem_union.mp hmem with h1 | h2
          · have hz := (Finset.mem_filter.mp h1).2
            rw [Int.cast_mul]; convert zero_mul _; push_cast; exact hz
          · have hz := (Finset.mem_filter.mp h2).2
            rw [Int.cast_mul]; convert mul_zero _; push_cast; exact hz
        dsimp only [L]
        rw [(legendreSym.eq_zero_iff p _).mpr hzero_prod]; simp
      rw [hL0, sub_zero]
      have hM1 : |M u| = 1 := by
        dsimp only [M, j0SplitSignMatrix]
        rw [abs_mul, (isSignMatrix_boolSignMatrix _).abs_eq_one,
          (isSignMatrix_boolSignMatrix _).abs_eq_one, mul_one]
      exact hM1.le
    · simp only [hmem, ↓reduceIte]
      have hz1 : ((u.val + 2 ^ a * v₁.val : ℕ) : ZMod p) ^ 3 + (b : ZMod p) ≠ 0 := by
        intro h0
        apply hmem; apply Finset.mem_union_left; apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [s₁, Nat.cast_add, Nat.cast_mul] using h0
      have hz2 : ((u.val + 2 ^ a * v₂.val : ℕ) : ZMod p) ^ 3 + (b : ZMod p) ≠ 0 := by
        intro h0
        apply hmem; apply Finset.mem_union_right; apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [s₂, Nat.cast_add, Nat.cast_mul] using h0
      have hEq : M u = L u := by
        dsimp only [M, L]
        rw [hdecode v₁, hdecode v₂,
          j0_boolSign_eq_neg_legendreSym_of_ne_zero (hlt_p u v₁) hz1,
          j0_boolSign_eq_neg_legendreSym_of_ne_zero (hlt_p u v₂) hz2,
          neg_mul_neg, ← Int.cast_mul, ← legendreSym.mul]
        congr 2
      rw [hEq, sub_self, abs_zero]
  have hdiff_sum : |∑ u : Fin (2 ^ a), M u - ∑ u : Fin (2 ^ a), L u| ≤ 6 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ u : Fin (2 ^ a), (M u - L u)|
        ≤ ∑ u : Fin (2 ^ a), |M u - L u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : Fin (2 ^ a), (if u ∈ bad₁ ∪ bad₂ then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun u _ => hdiff_pt u
      _ = ((bad₁ ∪ bad₂).card : ℝ) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((bad₁.card + bad₂.card : ℕ) : ℝ) := by exact_mod_cast Finset.card_union_le bad₁ bad₂
      _ ≤ 6 := by
          have : bad₁.card + bad₂.card ≤ 6 := by omega
          exact_mod_cast this
  have hs_lt : ∀ v : Fin (2 ^ bSplit), 2 ^ a * v.val < p := fun v => by
    have h1 : 2 ^ a * v.val < 2 ^ a * 2 ^ bSplit := Nat.mul_lt_mul_of_pos_left v.isLt (Nat.two_pow_pos a)
    rw [← pow_add] at h1
    exact h1.trans hpow_lt
  have hs_ne : (s₁ : ZMod p) ≠ (s₂ : ZMod p) :=
    zmod_natCast_ne_of_lt (hs_lt v₁) (hs_lt v₂) fun heq =>
      hne (Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) heq))
  have hbZ : ((b : ℤ) : ZMod p) ≠ 0 := by simpa using hb
  have hweil : |∑ u : Fin (2 ^ a), L u| ≤ (5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) :=
    WeilCharSumEngine.j0_pair_fin_legendreSym_le hp5 hbZ hs_ne hHa
  have htri : |∑ u : Fin (2 ^ a), M u| ≤ |∑ u : Fin (2 ^ a), M u - ∑ u : Fin (2 ^ a), L u| +
      |∑ u : Fin (2 ^ a), L u| := by
    calc |∑ u : Fin (2 ^ a), M u|
        = |(∑ u : Fin (2 ^ a), M u - ∑ u : Fin (2 ^ a), L u) + ∑ u : Fin (2 ^ a), L u| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith

private theorem j0_384bit_nonconstant {p : ℕ} [Fact p.Prime] {b : ℕ}
    (hp_lo : 2 ^ 383 < p) (hp_hi : p < 2 ^ 384) :
    (∃ (u : Fin (2 ^ 293)) (v : Fin (2 ^ 90)),
      isValidJ0XBool p b 384 (splitLowBits 293 90 384 0 u v) = true) ∧
    (∃ (u : Fin (2 ^ 293)) (v : Fin (2 ^ 90)),
      isValidJ0XBool p b 384 (splitLowBits 293 90 384 0 u v) = false) := by
  classical
  have hp3 : 3 ≤ p := by omega
  have hH : 2 ^ 293 ≤ p := le_trans (by decide : 2 ^ 293 ≤ 2 ^ 383) hp_lo.le
  let f : (ZMod p)[X] := Polynomial.X ^ 3 + Polynomial.C (b : ZMod p)
  obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := WeilCharSumEngine.cubic_add_const_not_isSquare (p := p) (b : ZMod p)
  have hsum_le : |∑ u : Fin (2 ^ 293), (quadraticChar (ZMod p) ((u.val : ZMod p) ^ 3 + (b : ZMod p)) : ℝ)| ≤
      (2 : ℝ) ^ 202 := by
    have hbnd := WeilCharSumEngine.abs_sum_fin_quadraticChar_eval_le hp3 hf_mon hf_nsq hH
    rw [hf_deg] at hbnd
    have heq : (∑ u : Fin (2 ^ 293), (quadraticChar (ZMod p) (f.eval (u.val : ZMod p)) : ℝ)) =
        ∑ u : Fin (2 ^ 293), (quadraticChar (ZMod p) ((u.val : ZMod p) ^ 3 + (b : ZMod p)) : ℝ) := by
      refine Finset.sum_congr rfl fun u _ => ?_; simp [f]
    change |∑ u : Fin (2 ^ 293), (quadraticChar (ZMod p) (f.eval (u.val : ZMod p)) : ℝ)| ≤ _ at hbnd
    rw [heq] at hbnd
    have hlog : Real.log (p : ℝ) < 267 := by
      have h := real_log_lt_of_lt_two_pow (p := p) (k := 384) (by omega) hp_hi
      linarith
    have hsqrt : Real.sqrt (p : ℝ) ≤ (2 : ℝ) ^ 192 :=
      real_sqrt_le_two_pow_of_le (m := 192) hp_hi.le
    have hsqrt_nn : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hrew : ((3 - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) + ((3 : ℕ) : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) =
        (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) := by norm_num; ring
    rw [hrew] at hbnd
    calc |∑ u : Fin (2 ^ 293), (quadraticChar (ZMod p) ((u.val : ZMod p) ^ 3 + (b : ZMod p)) : ℝ)|
        ≤ (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) := hbnd
      _ ≤ (2 + 3 * 267) * (2 : ℝ) ^ 192 := mul_le_mul (by linarith) hsqrt hsqrt_nn (by norm_num)
      _ ≤ (2 : ℝ) ^ 202 := by norm_num
  have hdecode0 : ∀ u : Fin (2 ^ 293),
      isValidJ0XBool p b 384 (splitLowBits 293 90 384 0 u ⟨0, Nat.two_pow_pos 90⟩) =
        isValidJ0XNat p b u.val := fun u => by
    unfold isValidJ0XBool splitLowBits
    simp only [mul_zero, add_zero]
    rw [decodeNat_encodeNat 384 u.val (u.isLt.trans (by decide : 2 ^ 293 < 2 ^ 384))]
  constructor
  · by_contra hno
    push Not at hno
    have hall : ∀ u : Fin (2 ^ 293),
        (quadraticChar (ZMod p) ((u.val : ZMod p) ^ 3 + (b : ZMod p)) : ℝ) = -1 := fun u => by
      have hf : isValidJ0XNat p b u.val = false := by
        have h1 := hno u ⟨0, Nat.two_pow_pos 90⟩
        rw [hdecode0 u] at h1
        exact Bool.eq_false_iff.mpr h1
      have hnot : ¬ IsSquare ((u.val : ZMod p) ^ 3 + (b : ZMod p)) := by
        rintro ⟨y, hy⟩
        have ht := (isValidJ0XNat_eq_true_iff p b u.val).mpr
          ⟨u.isLt.trans_le hH, y, by rw [sq, ← hy]⟩
        rw [hf] at ht; exact Bool.noConfusion ht
      have hq : quadraticChar (ZMod p) ((u.val : ZMod p) ^ 3 + (b : ZMod p)) = -1 :=
        (quadraticChar_neg_one_iff_not_isSquare).mpr hnot
      simp [hq]
    have hval : ∑ u : Fin (2 ^ 293),
        (quadraticChar (ZMod p) ((u.val : ZMod p) ^ 3 + (b : ZMod p)) : ℝ) = -((2 : ℝ) ^ 293) := by
      rw [Finset.sum_congr rfl fun u _ => hall u, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hval, abs_neg, abs_of_nonneg (by positivity)] at hsum_le
    have : (2 : ℝ) ^ 202 < (2 : ℝ) ^ 293 := by norm_num
    linarith
  · by_contra hno
    push Not at hno
    let Z : Finset (Fin (2 ^ 293)) :=
      Finset.univ.filter fun u => ((u.val : ZMod p) + 0) ^ 3 + (b : ZMod p) = 0
    have hZ : Z.card ≤ 3 := cubic_shift_zeros_card_le_three hH 0 (b : ZMod p)
    have hge : ∀ u : Fin (2 ^ 293),
        (if u ∈ Z then (0 : ℝ) else 1) ≤
          (quadraticChar (ZMod p) ((u.val : ZMod p) ^ 3 + (b : ZMod p)) : ℝ) := fun u => by
      by_cases hmem : u ∈ Z
      · have hz : (u.val : ZMod p) ^ 3 + (b : ZMod p) = 0 := by
          simpa [Z] using (Finset.mem_filter.mp hmem).2
        simp [hmem, hz]
      · simp only [hmem, ↓reduceIte]
        have hz : (u.val : ZMod p) ^ 3 + (b : ZMod p) ≠ 0 := by
          intro h0; apply hmem; apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, by simpa using h0⟩
        have ht : isValidJ0XNat p b u.val = true := by
          have h1 := hno u ⟨0, Nat.two_pow_pos 90⟩
          rw [hdecode0 u] at h1
          cases hx : isValidJ0XNat p b u.val <;> simp_all
        obtain ⟨_, y, hy⟩ := (isValidJ0XNat_eq_true_iff p b u.val).mp ht
        have hsq : IsSquare ((u.val : ZMod p) ^ 3 + (b : ZMod p)) := ⟨y, by rw [← sq, hy]⟩
        have hq : quadraticChar (ZMod p) ((u.val : ZMod p) ^ 3 + (b : ZMod p)) = 1 := by
          rw [quadraticChar_apply, quadraticCharFun, ite_eq_right hz, ite_eq_left hsq]
        simp [hq]
    have hsum_ge : (2 : ℝ) ^ 293 - 3 ≤
        ∑ u : Fin (2 ^ 293), (quadraticChar (ZMod p) ((u.val : ZMod p) ^ 3 + (b : ZMod p)) : ℝ) := by
      have h1 : (∑ u : Fin (2 ^ 293), if u ∈ Z then (0 : ℝ) else 1) =
          (2 : ℝ) ^ 293 - (Z.card : ℝ) := by
        have hadd : (∑ u : Fin (2 ^ 293), if u ∈ Z then (0 : ℝ) else 1) +
            (∑ u : Fin (2 ^ 293), if u ∈ Z then (1 : ℝ) else 0) = (2 : ℝ) ^ 293 := by
          rw [← Finset.sum_add_distrib]
          have hpt : ∀ u : Fin (2 ^ 293),
              (if u ∈ Z then (0 : ℝ) else 1) + (if u ∈ Z then (1 : ℝ) else 0) = 1 := fun u => by
            split_ifs <;> norm_num
          rw [Finset.sum_congr rfl fun u _ => hpt u, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
        have hZsum : (∑ u : Fin (2 ^ 293), if u ∈ Z then (1 : ℝ) else 0) = (Z.card : ℝ) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        linarith
      have hZle : (Z.card : ℝ) ≤ 3 := by exact_mod_cast hZ
      calc (2 : ℝ) ^ 293 - 3
          ≤ (2 : ℝ) ^ 293 - (Z.card : ℝ) := by linarith
        _ = ∑ u : Fin (2 ^ 293), if u ∈ Z then (0 : ℝ) else 1 := h1.symm
        _ ≤ _ := Finset.sum_le_sum fun u _ => hge u
    have habs : (2 : ℝ) ^ 293 - 3 ≤
        |∑ u : Fin (2 ^ 293), (quadraticChar (ZMod p) ((u.val : ZMod p) ^ 3 + (b : ZMod p)) : ℝ)| :=
      hsum_ge.trans (le_abs_self _)
    have : (2 : ℝ) ^ 202 < (2 : ℝ) ^ 293 - 3 := by norm_num
    linarith

/-- **Universal 384-Bit `j = 0` Elliptic Curve Unconditional Single-Key Nuclear Breakthrough:**
For ANY 384-bit prime `2^383 < p < 2^384` and ANY `b : ℕ` with `(b : ZMod p) ≠ 0`, on the single-key
unbalanced `(2^293, 2^90)` split of `isValidJ0XBool p b 384` (ZERO weight restriction on bottom
`RealLTF` gates!):
1. **`2^44 < signRank (j0SplitSignMatrix p b 384 293 90)`** (`> 17.5 × 10^12`, smashing `2^40` by `16×`),
2. **`45 ≤ P.depth`** for EVERY `UPP` communication protocol on `(2^293, 2^90)` (smashing `41`),
3. **`2^39 < ∑ j, (wTop j).natAbs`** (`> 549 × 10^9`, smashing `2^33` by `64×`) for EVERY
   unbounded-weight `THR_W ∘ RealLTF`,
4. **`2^39 < s`** (`> 549 × 10^9` unbounded-weight voters!) for EVERY `Depth2MajCircuit 384 s`,
   `TH_t^s ∘ RealLTF`, and `MAJ_s ∘ RealLTF`! -/
theorem j0_384bit_unconditional_singleKey_exp_floors (p b : ℕ) [Fact p.Prime]
    (hp_lo : 2 ^ 383 < p) (hp_hi : p < 2 ^ 384) (hb : (b : ZMod p) ≠ 0) :
    2 ^ 44 < signRank (j0SplitSignMatrix p b 384 293 90) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 293)) (Fin (2 ^ 90)),
      P.Computes (fun u v => isValidJ0XBool p b 384 (splitLowBits 293 90 384 0 u v)) → 45 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 384) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 384 x)) =
        isValidJ0XBool p b 384 (encodeNat 384 x)) →
      2 ^ 39 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 384 s),
      (∀ x < p, C.eval (encodeNat 384 x) = isValidJ0XBool p b 384 (encodeNat 384 x)) →
      2 ^ 39 < s) := by
  have hp5 : 5 ≤ p := by omega
  have hlt_p : ∀ (u : Fin (2 ^ 293)) (v : Fin (2 ^ 90)), u.val + 2 ^ 293 * v.val < p := fun u v => by
    have h1 : u.val + 2 ^ 293 * v.val < 2 ^ (293 + 90) := by
      rw [pow_add]; have hu := u.isLt; have hv := v.isLt; have hp := Nat.two_pow_pos 293; nlinarith
    exact h1.trans hp_lo
  have hoff_le : ∀ v₁ v₂ : Fin (2 ^ 90), v₁ ≠ v₂ →
      |∑ u : Fin (2 ^ 293),
        j0SplitSignMatrix p b 384 293 90 u v₁ * j0SplitSignMatrix p b 384 293 90 u v₂| ≤
        (2 : ℝ) ^ 203 := fun v₁ v₂ hne => by
    have h1 := j0_gram_offdiag_le (p := p) (b := b) (w := 384) (a := 293) (bSplit := 90)
      hp5 hb (by decide) hp_lo v₁ v₂ hne
    have hlog : Real.log (p : ℝ) < 267 := by
      have h := real_log_lt_of_lt_two_pow (p := p) (k := 384) (by omega) hp_hi
      linarith
    have hsqrt : Real.sqrt (p : ℝ) ≤ (2 : ℝ) ^ 192 :=
      real_sqrt_le_two_pow_of_le (m := 192) hp_hi.le
    have hsqrt_nn : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    calc |∑ u : Fin (2 ^ 293),
            j0SplitSignMatrix p b 384 293 90 u v₁ * j0SplitSignMatrix p b 384 293 90 u v₂|
        ≤ (5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) + 6 := h1
      _ ≤ (5 + 6 * 267) * (2 : ℝ) ^ 192 + 6 := by
          have := mul_le_mul (show 5 + 6 * Real.log (p : ℝ) ≤ 5 + 6 * 267 by linarith)
            hsqrt hsqrt_nn (by norm_num)
          linarith
      _ ≤ (2 : ℝ) ^ 203 := by norm_num
  set B : ℝ := Real.sqrt ((2 : ℝ) ^ 293 + ((2 ^ 90 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ 203)
  have hB : HasOpNormLe (j0SplitSignMatrix p b 384 293 90) B := by
    refine hasOpNormLe_of_gram_gershgorin (j0SplitSignMatrix p b 384 293 90)
      ((2 : ℝ) ^ 293) (((2 ^ 90 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ 203) (by positivity) ?_ ?_
    · intro v
      have hsq : ∀ u : Fin (2 ^ 293),
          j0SplitSignMatrix p b 384 293 90 u v * j0SplitSignMatrix p b 384 293 90 u v = 1 := fun u => by
        rw [← sq]; exact (isSignMatrix_boolSignMatrix _).sq_eq_one u v
      rw [Finset.sum_congr rfl fun u _ => hsq u, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    · intro v₁
      have hcard : (Finset.univ.erase v₁).card = 2 ^ 90 - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_fin]
      calc (∑ v₂ ∈ Finset.univ.erase v₁,
              |∑ u : Fin (2 ^ 293),
                j0SplitSignMatrix p b 384 293 90 u v₁ * j0SplitSignMatrix p b 384 293 90 u v₂|)
          ≤ ∑ _v₂ ∈ Finset.univ.erase v₁, (2 : ℝ) ^ 203 :=
            Finset.sum_le_sum fun v₂ hv₂ => hoff_le v₁ v₂ (Finset.mem_erase.mp hv₂).1.symm
        _ = ((2 ^ 90 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ 203 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hB_le : B ≤ (2 : ℝ) ^ 147 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : ((2 ^ 90 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 90 := by exact_mod_cast Nat.sub_le (2 ^ 90) 1
    have h2 : ((2 ^ 90 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ 203 ≤ (2 : ℝ) ^ 90 * (2 : ℝ) ^ 203 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hpow : (2 : ℝ) ^ 293 + (2 : ℝ) ^ 90 * (2 : ℝ) ^ 203 = ((2 : ℝ) ^ 147) ^ 2 := by norm_num
    linarith
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hcard_eq : (Fintype.card (Fin (2 ^ 293)) : ℝ) * (Fintype.card (Fin (2 ^ 90)) : ℝ) =
      (2 : ℝ) ^ 383 := by
    rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have hSR : Real.sqrt ((2 : ℝ) ^ 383) ≤ (signRank (j0SplitSignMatrix p b 384 293 90) : ℝ) * B := by
    have h := forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix _) hB
    rwa [hcard_eq] at h
  have hSR_gt : 2 ^ 44 < signRank (j0SplitSignMatrix p b 384 293 90) := by
    by_contra hle
    have hd : (signRank (j0SplitSignMatrix p b 384 293 90) : ℝ) ≤ (2 : ℝ) ^ 44 := by
      exact_mod_cast (not_lt.mp hle)
    have h1 : Real.sqrt ((2 : ℝ) ^ 383) ≤ (2 : ℝ) ^ 44 * (2 : ℝ) ^ 147 := by
      calc Real.sqrt ((2 : ℝ) ^ 383)
          ≤ (signRank (j0SplitSignMatrix p b 384 293 90) : ℝ) * B := hSR
        _ ≤ (2 : ℝ) ^ 44 * (2 : ℝ) ^ 147 := mul_le_mul hd hB_le hB_nn (by positivity)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity), mul_pow] at hsq
    have hcontra : ((2 : ℝ) ^ 44) ^ 2 * ((2 : ℝ) ^ 147) ^ 2 < (2 : ℝ) ^ 383 := by norm_num
    linarith
  obtain ⟨htrue, hfalse⟩ := j0_384bit_nonconstant (p := p) (b := b) hp_lo hp_hi
  have : Nonempty (Fin (2 ^ 90)) := ⟨⟨0, Nat.two_pow_pos 90⟩⟩
  have hW_gt : ∀ W : ℕ, Real.sqrt ((2 : ℝ) ^ 383) ≤ (W : ℝ) * (stairConst (2 ^ 90) + 1) * B →
      2 ^ 39 < W := by
    intro W hW
    have hsc : stairConst (2 ^ 90) + 1 ≤ 42 := by linarith [stairConst_2pow90_le]
    have hsc_nn : 0 ≤ stairConst (2 ^ 90) + 1 := by linarith [stairConst_nonneg (2 ^ 90)]
    by_contra hle
    have hWR : (W : ℝ) ≤ (2 : ℝ) ^ 39 := by exact_mod_cast (not_lt.mp hle)
    have h1 : Real.sqrt ((2 : ℝ) ^ 383) ≤ (2 : ℝ) ^ 39 * 42 * (2 : ℝ) ^ 147 := by
      calc Real.sqrt ((2 : ℝ) ^ 383)
          ≤ (W : ℝ) * (stairConst (2 ^ 90) + 1) * B := hW
        _ ≤ ((2 : ℝ) ^ 39 * 42) * (2 : ℝ) ^ 147 :=
            mul_le_mul (mul_le_mul hWR hsc hsc_nn (by positivity)) hB_le hB_nn (by positivity)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity), mul_pow] at hsq
    have hcontra : ((2 : ℝ) ^ 39 * 42) ^ 2 * ((2 : ℝ) ^ 147) ^ 2 < (2 : ℝ) ^ 383 := by
      have hpow : (2 : ℝ) ^ 383 = (2 : ℝ) ^ 11 * (((2 : ℝ) ^ 39) ^ 2 * ((2 : ℝ) ^ 147) ^ 2) := by norm_num
      rw [hpow]
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ 39) ^ 2 * ((2 : ℝ) ^ 147) ^ 2 := by positivity
      have hnum : (42 : ℝ) ^ 2 < (2 : ℝ) ^ 11 := by norm_num
      nlinarith
    linarith
  refine ⟨hSR_gt, ?_, ?_, ?_⟩
  · intro P hP
    have hle := (upp_signRank_le P _ hP).1.trans (upp_signRank_le P _ hP).2
    have hgt : 2 ^ 44 < 2 ^ P.depth := lt_of_lt_of_le hSR_gt hle
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
    omega
  · intro s g wTop θTop hC
    let T := intTopThrToSeparableLowBits 293 90 0 g wTop θTop
    have hT : ∀ u v, T.eval u v = isValidJ0XBool p b 384 (splitLowBits 293 90 384 0 u v) := fun u v => by
      rw [intTopThrToSeparableLowBits_eval]
      unfold splitLowBits
      simpa only [mul_zero, add_zero] using hC (u.val + 2 ^ 293 * v.val) (hlt_p u v)
    have h := thrOfLTF_weightSum_lower_trig_opNorm_right T _ B hB hT htrue hfalse
    rw [hcard_eq, Fintype.card_fin] at h
    exact hW_gt _ h
  · intro s C hC
    let M := depth2MajToSeparableLowBits 293 90 0 C
    have hM : ∀ u v, M.toThrOfLTF.eval u v = isValidJ0XBool p b 384 (splitLowBits 293 90 384 0 u v) := fun u v => by
      rw [MajOfLTF.eval_toThrOfLTF, depth2MajToSeparableLowBits_eval]
      unfold splitLowBits
      simpa only [mul_zero, add_zero] using hC (u.val + 2 ^ 293 * v.val) (hlt_p u v)
    have h := thrOfLTF_weightSum_lower_trig_opNorm_right M.toThrOfLTF _ B hB hM htrue hfalse
    rw [hcard_eq, Fintype.card_fin, MajOfLTF.weightSum_toThrOfLTF] at h
    exact hW_gt _ h

private theorem j0_b_ne_zero_of_pos_lt {p b : ℕ} (hb0 : 0 < b) (hbp : b < p) :
    (b : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h0
  have hle : p ≤ b := Nat.le_of_dvd hb0 hdvd
  omega

/-- **Unified 384-Bit `secp384k1` Nuclear Single-Key Theorem Across ALL FIVE Candidates:**
For EVERY `c ∈ [callebtc384k1, roasbeefMain384k1, roasbeefSmallC384k1, roasbeefTwistOptB11,
roasbeefLeanCert384k1]` (assuming only `[Fact c.p.Prime]`):
- **`2^44 < signRank`** (hence `2^40 < signRank`),
- **`45 ≤ UPP`** (hence `41 ≤ UPP`),
- **`2^39 < ∑ j, (wTop j).natAbs`** (hence `2^33 < ...`) for EVERY unbounded-weight `THR_W ∘ RealLTF`,
- **`2^39 < s`** (hence `2^33 < s`) for EVERY unbounded-weight `Depth2MajCircuit 384 s`! -/
theorem all_five_secp384k1_unconditional_singleKey_exp_floors
    (c : J0CurveParams) (hc : c ∈ allSecp384k1Candidates) [Fact c.p.Prime] :
    2 ^ 44 < signRank (j0SplitSignMatrix c.p c.b 384 293 90) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 293)) (Fin (2 ^ 90)),
      P.Computes (fun u v => isValidJ0XBool c.p c.b 384 (splitLowBits 293 90 384 0 u v)) → 45 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 384) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < c.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 384 x)) =
        isValidJ0XBool c.p c.b 384 (encodeNat 384 x)) →
      2 ^ 39 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 384 s),
      (∀ x < c.p, C.eval (encodeNat 384 x) = isValidJ0XBool c.p c.b 384 (encodeNat 384 x)) →
      2 ^ 39 < s) := by
  unfold allSecp384k1Candidates at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact j0_384bit_unconditional_singleKey_exp_floors callebtc384k1.p callebtc384k1.b
      (by decide) (by decide) (j0_b_ne_zero_of_pos_lt (by decide) (by decide))
  · exact j0_384bit_unconditional_singleKey_exp_floors roasbeefMain384k1.p roasbeefMain384k1.b
      (by decide) (by decide) (j0_b_ne_zero_of_pos_lt (by decide) (by decide))
  · exact j0_384bit_unconditional_singleKey_exp_floors roasbeefSmallC384k1.p roasbeefSmallC384k1.b
      (by decide) (by decide) (j0_b_ne_zero_of_pos_lt (by decide) (by decide))
  · exact j0_384bit_unconditional_singleKey_exp_floors roasbeefTwistOptB11.p roasbeefTwistOptB11.b
      (by decide) (by decide) (j0_b_ne_zero_of_pos_lt (by decide) (by decide))
  · exact j0_384bit_unconditional_singleKey_exp_floors roasbeefLeanCert384k1.p roasbeefLeanCert384k1.b
      (by decide) (by decide) (j0_b_ne_zero_of_pos_lt (by decide) (by decide))

theorem callebtc384k1_unconditional_singleKey_exp_floors (hp : Nat.Prime callebtc384k1.p) :
    2 ^ 44 < signRank (j0SplitSignMatrix callebtc384k1.p callebtc384k1.b 384 293 90) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 293)) (Fin (2 ^ 90)),
      P.Computes (fun u v => isValidJ0XBool callebtc384k1.p callebtc384k1.b 384
        (splitLowBits 293 90 384 0 u v)) → 45 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 384) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < callebtc384k1.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 384 x)) =
        isValidJ0XBool callebtc384k1.p callebtc384k1.b 384 (encodeNat 384 x)) →
      2 ^ 39 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 384 s),
      (∀ x < callebtc384k1.p, C.eval (encodeNat 384 x) =
        isValidJ0XBool callebtc384k1.p callebtc384k1.b 384 (encodeNat 384 x)) →
      2 ^ 39 < s) := by
  have : Fact callebtc384k1.p.Prime := ⟨hp⟩
  exact all_five_secp384k1_unconditional_singleKey_exp_floors callebtc384k1
    (by simp [allSecp384k1Candidates])

theorem roasbeefMain384k1_unconditional_singleKey_exp_floors (hp : Nat.Prime roasbeefMain384k1.p) :
    2 ^ 44 < signRank (j0SplitSignMatrix roasbeefMain384k1.p roasbeefMain384k1.b 384 293 90) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 293)) (Fin (2 ^ 90)),
      P.Computes (fun u v => isValidJ0XBool roasbeefMain384k1.p roasbeefMain384k1.b 384
        (splitLowBits 293 90 384 0 u v)) → 45 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 384) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < roasbeefMain384k1.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 384 x)) =
        isValidJ0XBool roasbeefMain384k1.p roasbeefMain384k1.b 384 (encodeNat 384 x)) →
      2 ^ 39 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 384 s),
      (∀ x < roasbeefMain384k1.p, C.eval (encodeNat 384 x) =
        isValidJ0XBool roasbeefMain384k1.p roasbeefMain384k1.b 384 (encodeNat 384 x)) →
      2 ^ 39 < s) := by
  have : Fact roasbeefMain384k1.p.Prime := ⟨hp⟩
  exact all_five_secp384k1_unconditional_singleKey_exp_floors roasbeefMain384k1
    (by simp [allSecp384k1Candidates])

theorem roasbeefSmallC384k1_unconditional_singleKey_exp_floors (hp : Nat.Prime roasbeefSmallC384k1.p) :
    2 ^ 44 < signRank (j0SplitSignMatrix roasbeefSmallC384k1.p roasbeefSmallC384k1.b 384 293 90) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 293)) (Fin (2 ^ 90)),
      P.Computes (fun u v => isValidJ0XBool roasbeefSmallC384k1.p roasbeefSmallC384k1.b 384
        (splitLowBits 293 90 384 0 u v)) → 45 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 384) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < roasbeefSmallC384k1.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 384 x)) =
        isValidJ0XBool roasbeefSmallC384k1.p roasbeefSmallC384k1.b 384 (encodeNat 384 x)) →
      2 ^ 39 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 384 s),
      (∀ x < roasbeefSmallC384k1.p, C.eval (encodeNat 384 x) =
        isValidJ0XBool roasbeefSmallC384k1.p roasbeefSmallC384k1.b 384 (encodeNat 384 x)) →
      2 ^ 39 < s) := by
  have : Fact roasbeefSmallC384k1.p.Prime := ⟨hp⟩
  exact all_five_secp384k1_unconditional_singleKey_exp_floors roasbeefSmallC384k1
    (by simp [allSecp384k1Candidates])

theorem roasbeefTwistOptB11_unconditional_singleKey_exp_floors (hp : Nat.Prime roasbeefTwistOptB11.p) :
    2 ^ 44 < signRank (j0SplitSignMatrix roasbeefTwistOptB11.p roasbeefTwistOptB11.b 384 293 90) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 293)) (Fin (2 ^ 90)),
      P.Computes (fun u v => isValidJ0XBool roasbeefTwistOptB11.p roasbeefTwistOptB11.b 384
        (splitLowBits 293 90 384 0 u v)) → 45 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 384) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < roasbeefTwistOptB11.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 384 x)) =
        isValidJ0XBool roasbeefTwistOptB11.p roasbeefTwistOptB11.b 384 (encodeNat 384 x)) →
      2 ^ 39 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 384 s),
      (∀ x < roasbeefTwistOptB11.p, C.eval (encodeNat 384 x) =
        isValidJ0XBool roasbeefTwistOptB11.p roasbeefTwistOptB11.b 384 (encodeNat 384 x)) →
      2 ^ 39 < s) := by
  have : Fact roasbeefTwistOptB11.p.Prime := ⟨hp⟩
  exact all_five_secp384k1_unconditional_singleKey_exp_floors roasbeefTwistOptB11
    (by simp [allSecp384k1Candidates])

theorem roasbeefLeanCert384k1_unconditional_singleKey_exp_floors (hp : Nat.Prime roasbeefLeanCert384k1.p) :
    2 ^ 44 < signRank (j0SplitSignMatrix roasbeefLeanCert384k1.p roasbeefLeanCert384k1.b 384 293 90) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 293)) (Fin (2 ^ 90)),
      P.Computes (fun u v => isValidJ0XBool roasbeefLeanCert384k1.p roasbeefLeanCert384k1.b 384
        (splitLowBits 293 90 384 0 u v)) → 45 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 384) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < roasbeefLeanCert384k1.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 384 x)) =
        isValidJ0XBool roasbeefLeanCert384k1.p roasbeefLeanCert384k1.b 384 (encodeNat 384 x)) →
      2 ^ 39 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 384 s),
      (∀ x < roasbeefLeanCert384k1.p, C.eval (encodeNat 384 x) =
        isValidJ0XBool roasbeefLeanCert384k1.p roasbeefLeanCert384k1.b 384 (encodeNat 384 x)) →
      2 ^ 39 < s) := by
  have : Fact roasbeefLeanCert384k1.p.Prime := ⟨hp⟩
  exact all_five_secp384k1_unconditional_singleKey_exp_floors roasbeefLeanCert384k1
    (by simp [allSecp384k1Candidates])

end Secp384k1Jump

/-! ## Section 3 (Pillar 3): Single-Clock Linear Control vs. Bitcoin `secp256k1` Unconditional Exponential Separation -/

section SingleClockExponentialSeparation

/-- **Unconditional Single-Clock vs. Bitcoin `secp256k1` Exponential Single-Key Separation:**
Direct side-by-side separation on ONE SINGLE 256-bit key with ZERO weight restriction:
- **Single-Clock Control (`modAffineLSB Secp256k1.p mul off`):** for EVERY `(mul, off, a, b)`,
  `TC0Circuit 256 2` size `257`, **`signRank ≤ 2`**, **`UPP = 3`**, exact balanced **`MajOfLTF 3`**
  (`s = 3, weightSum = 3`).
- **Bitcoin `secp256k1` (`isValidSecpXBool`):** unconditionally
  **`signRank > 379,000,000`** (`> 189,000,000×` above single-clock `≤ 2`!),
  **`UPP ≥ 29`** (vs `= 3`),
  **`weightSum > 13,500,000`** for EVERY unbounded-weight `THR_W ∘ RealLTF` (vs `= 3`),
  **`s > 13,500,000`** for EVERY unbounded-weight `Depth2MajCircuit 256 s` / `MAJ_s ∘ RealLTF` (vs `= 3`)! -/
theorem singleClock_vs_secp256k1_unconditional_exp_separation :
    (∀ mul off : ℕ,
      ∃ C : TC0Circuit 256 2,
        C.size = 257 ∧
        C.WeightsBoundedBy Secp256k1.p ∧
        ∀ y : Cube 256, C.eval y = modAffineLSB Secp256k1.p mul off y) ∧
    (∀ mul off a b : ℕ,
      signRank (boolSignMatrix (splitModAffineLSB Secp256k1.p mul off a b)) ≤ 2 ∧
      (∃ P : UPPProtocol (Fin (2 ^ a)) (Fin (2 ^ b)),
        P.depth = 3 ∧ P.Computes (splitModAffineLSB Secp256k1.p mul off a b)) ∧
      (∃ C : MajOfLTF 3 (Fin (2 ^ a)) (Fin (2 ^ b)),
        C.threshold = 2 ∧ ∀ u v, C.eval u v = splitModAffineLSB Secp256k1.p mul off a b u v)) ∧
    150000000 < signRank (secpSplitSignMatrix 200 55) ∧
    379000000 < signRank (secpSplitSignMatrix 197 58) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 197)) (Fin (2 ^ 58)),
      P.Computes (fun u v => isValidSecpXBool (splitLowBits 197 58 256 0 u v)) → 29 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 256) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < Secp256k1.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 256 x)) = isValidSecpXBool (encodeNat 256 x)) →
      13500000 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      13500000 < s) :=
  ⟨singleClock_vs_secp256k1_singleKey_forster_separation.1,
   singleClock_vs_secp256k1_singleKey_forster_separation.2.1,
   secp256k1_unconditional_singleKey_exp_floors_200_55.1,
   secp256k1_unconditional_singleKey_exp_floors_197_58.1,
   secp256k1_unconditional_singleKey_exp_floors_197_58.2.1,
   secp256k1_unconditional_singleKey_exp_floors_197_58.2.2.1,
   secp256k1_unconditional_singleKey_exp_floors_197_58.2.2.2⟩

end SingleClockExponentialSeparation

/-! ## Section 4 (Pillar 4): `ProgressionFourier` 1D & 2D `LSB` Progression Equidistribution Upgrade for Smuggler #1 -/

section LSBProgressionEquidistribution

/-- All `x ∈ 𝔽_p` lying in the single `mod 2^k` `LSB` pasta strip `x.val % 2^k = r₀`. -/
def lsbStripXSet (p : ℕ) [NeZero p] (k r₀ : ℕ) : Finset (ZMod p) :=
  Finset.univ.filter fun x : ZMod p => x.val % 2 ^ k = r₀

/-- All affine curve points `(x, y) ∈ 𝔽_p × 𝔽_p` on `y² = x³ + b` inside the single `LSB` strip
`x.val % 2^k = r₀`. -/
def j0LSBStripAffinePts (p : ℕ) [NeZero p] (b : ZMod p) (k r₀ : ℕ) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun P : ZMod p × ZMod p => P.2 ^ 2 = P.1 ^ 3 + b ∧ P.1.val % 2 ^ k = r₀

/-- Every `mod 2^k` `LSB` strip `lsbStripXSet p k r₀` (with `r₀ < 2^k`, `r₀ < p`) is an exact
arithmetic progression in `ZMod p`! -/
theorem lsbStripXSet_isArithProgression {p : ℕ} [NeZero p] {k r₀ : ℕ}
    (hr_mod : r₀ < 2 ^ k) (hr_p : r₀ < p) :
    IsArithProgression (lsbStripXSet p k r₀) := by
  refine ⟨(r₀ : ZMod p), ((2 ^ k : ℕ) : ZMod p), (p - 1 - r₀) / 2 ^ k + 1, fun x => ?_⟩
  rw [lsbStripXSet, Finset.mem_filter]
  constructor
  · rintro ⟨_, hmod⟩
    refine ⟨x.val / 2 ^ k, ?_, ?_⟩
    · have hxlt : x.val < p := x.val_lt
      have hmul : 2 ^ k * (x.val / 2 ^ k) + r₀ = x.val := by
        rw [← hmod]; exact Nat.div_add_mod x.val (2 ^ k)
      have hle : x.val / 2 ^ k * 2 ^ k ≤ p - 1 - r₀ := by
        rw [mul_comm]; omega
      have hdiv : x.val / 2 ^ k ≤ (p - 1 - r₀) / 2 ^ k :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr hle
      omega
    · have hmul : r₀ + x.val / 2 ^ k * 2 ^ k = x.val := by
        rw [mul_comm, add_comm, ← hmod]; exact Nat.div_add_mod x.val (2 ^ k)
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, hmul, ZMod.natCast_zmod_val]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    have hj_le : j ≤ (p - 1 - r₀) / 2 ^ k := by omega
    have hmul_le : j * 2 ^ k ≤ p - 1 - r₀ :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp hj_le
    have hlt_p : r₀ + j * 2 ^ k < p := by omega
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast_of_lt hlt_p,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_mod]

/-- Exact cardinality of `lsbStripXSet p k r₀`: `(p - 1 - r₀) / 2^k + 1`. -/
theorem lsbStripXSet_card_eq {p : ℕ} [NeZero p] {k r₀ : ℕ}
    (hr_mod : r₀ < 2 ^ k) (hr_p : r₀ < p) :
    (lsbStripXSet p k r₀).card = (p - 1 - r₀) / 2 ^ k + 1 := by
  symm
  rw [← Finset.card_range ((p - 1 - r₀) / 2 ^ k + 1)]
  refine Finset.card_bij (fun j _ => ((r₀ + j * 2 ^ k : ℕ) : ZMod p)) ?_ ?_ ?_
  · intro j hj
    have hj_le : j ≤ (p - 1 - r₀) / 2 ^ k := by
      have := Finset.mem_range.mp hj; omega
    have hmul_le : j * 2 ^ k ≤ p - 1 - r₀ :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp hj_le
    have hlt_p : r₀ + j * 2 ^ k < p := by omega
    rw [lsbStripXSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast_of_lt hlt_p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_mod]
  · intro j₁ hj₁ j₂ hj₂ heq
    have hlt : ∀ j ∈ Finset.range ((p - 1 - r₀) / 2 ^ k + 1), r₀ + j * 2 ^ k < p := fun j hj => by
      have hj_le : j ≤ (p - 1 - r₀) / 2 ^ k := by have := Finset.mem_range.mp hj; omega
      have hmul_le : j * 2 ^ k ≤ p - 1 - r₀ :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp hj_le
      omega
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt j₁ hj₁), ZMod.val_natCast_of_lt (hlt j₂ hj₂)] at hval
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k) (by omega)
  · intro x hx
    have hmod : x.val % 2 ^ k = r₀ := (Finset.mem_filter.mp hx).2
    have hmul : r₀ + x.val / 2 ^ k * 2 ^ k = x.val := by
      rw [mul_comm, add_comm, ← hmod]; exact Nat.div_add_mod x.val (2 ^ k)
    have hxlt : x.val < p := x.val_lt
    have hle : x.val / 2 ^ k * 2 ^ k ≤ p - 1 - r₀ := by omega
    have hdiv : x.val / 2 ^ k ≤ (p - 1 - r₀) / 2 ^ k :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr hle
    exact ⟨x.val / 2 ^ k, Finset.mem_range.mpr (by omega), by rw [hmul, ZMod.natCast_zmod_val]⟩

/-- Every `mod 2^k` `LSB` strip has at least `p / 2^k` field `x`-coordinates whenever `2^k ≤ p`. -/
theorem lsbStripXSet_card_ge_div {p : ℕ} [NeZero p] {k r₀ : ℕ}
    (hr_mod : r₀ < 2 ^ k) (hpow_le : 2 ^ k ≤ p) :
    p / 2 ^ k ≤ (lsbStripXSet p k r₀).card := by
  rw [lsbStripXSet_card_eq hr_mod (hr_mod.trans_le hpow_le)]
  have hM : 0 < 2 ^ k := Nat.two_pow_pos k
  have hle : 2 ^ k * (p / 2 ^ k) ≤ p - 1 - r₀ + 2 ^ k := by
    have h1 : 2 ^ k * (p / 2 ^ k) ≤ p := Nat.mul_div_le p (2 ^ k)
    omega
  have hdiv : p / 2 ^ k ≤ (p - 1 - r₀ + 2 ^ k) / 2 ^ k := by
    have h := Nat.div_le_div_right (c := 2 ^ k) hle
    rwa [Nat.mul_div_right _ hM] at h
  rwa [Nat.add_div_right _ hM] at hdiv

private theorem card_sq_eq_eq_one_add_quadraticChar {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = a).card : ℝ) =
      1 + (quadraticChar (ZMod p) a : ℝ) := by
  classical
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  by_cases ha0 : a = 0
  · subst ha0
    have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hset]; simp
  · by_cases hsq : IsSquare a
    · obtain ⟨y₀, hy₀⟩ := hsq
      have hy₀_sq : y₀ ^ 2 = a := by rw [sq, ← hy₀]
      have hy₀_ne : y₀ ≠ 0 := fun h0 => ha0 (by rw [← hy₀_sq, h0, zero_pow (by decide)])
      have hneg_ne : y₀ ≠ -y₀ := fun h => by
        have h2y : (2 : ZMod p) * y₀ = 0 := by linear_combination h
        rcases mul_eq_zero.mp h2y with h2 | hy
        · exact h2ne h2
        · exact hy₀_ne hy
      have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = a) = {y₀, -y₀} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hy₀_sq, sq_eq_sq_iff_eq_or_eq_neg]
      have hq1 : quadraticChar (ZMod p) a = 1 := by
        rw [quadraticChar_apply, quadraticCharFun, ite_eq_right ha0, ite_eq_left ⟨y₀, hy₀⟩]
      rw [hset, Finset.card_pair hneg_ne, hq1]
      norm_num
    · have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = a) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy; exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [hset, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      norm_num

private theorem j0LSBStripAffinePts_card_sub_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (b : ZMod p) (k r₀ : ℕ) :
    ((j0LSBStripAffinePts p b k r₀).card : ℝ) - ((lsbStripXSet p k r₀).card : ℝ) =
      ∑ x ∈ lsbStripXSet p k r₀, (quadraticChar (ZMod p) (x ^ 3 + b) : ℝ) := by
  classical
  have hcard_nat : (j0LSBStripAffinePts p b k r₀).card =
      ∑ x ∈ lsbStripXSet p k r₀, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + b).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun P _ => ⟨P.1, P.2⟩) ?_ ?_ ?_
    · intro P hP
      have h := (Finset.mem_filter.mp hP).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩⟩
    · intro P₁ _ P₂ _ heq
      cases P₁; cases P₂
      have h1 : _ = _ := congrArg Sigma.fst heq
      have h2 : _ = _ := congrArg Sigma.snd heq
      exact Prod.ext h1 h2
    · intro s hs
      obtain ⟨hx, hy⟩ := Finset.mem_sigma.mp hs
      refine ⟨(s.1, s.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  have hcast : ((j0LSBStripAffinePts p b k r₀).card : ℝ) =
      ∑ x ∈ lsbStripXSet p k r₀, (1 + (quadraticChar (ZMod p) (x ^ 3 + b) : ℝ)) := by
    rw [hcard_nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => card_sq_eq_eq_one_add_quadraticChar hp3 (x ^ 3 + b)
  rw [hcast, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- **Uniform 1D `LSB` Strip Equidistribution Law for Every `j = 0` Elliptic Curve:**
For EVERY prime `p ≥ 3`, EVERY `b : ZMod p`, and EVERY `mod 2^k` strip (`r₀ < 2^k`, `r₀ < p`),
the number of affine curve points `(x, y)` on `y² = x³ + b` in the strip deviates from the strip
size `#(lsbStripXSet p k r₀)` by at most `(2 + 3 log p) √p`! -/
theorem j0_lsb_strip_equidistribution {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (b : ZMod p) {k r₀ : ℕ} (hr_mod : r₀ < 2 ^ k) (hr_p : r₀ < p) :
    |((j0LSBStripAffinePts p b k r₀).card : ℝ) - ((lsbStripXSet p k r₀).card : ℝ)| ≤
      (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) := by
  rw [j0LSBStripAffinePts_card_sub_eq hp3 b k r₀]
  let f : (ZMod p)[X] := Polynomial.X ^ 3 + Polynomial.C b
  obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := WeilCharSumEngine.cubic_add_const_not_isSquare (p := p) b
  have hbnd := WeilCharSumEngine.abs_sum_arithProgression_quadraticChar_eval_le hp3 hf_mon hf_nsq
    (lsbStripXSet_isArithProgression hr_mod hr_p)
  rw [hf_deg] at hbnd
  have heq : (∑ x ∈ lsbStripXSet p k r₀, (quadraticChar (ZMod p) (f.eval x) : ℝ)) =
      ∑ x ∈ lsbStripXSet p k r₀, (quadraticChar (ZMod p) (x ^ 3 + b) : ℝ) := by
    refine Finset.sum_congr rfl fun x _ => ?_; simp [f]
  change |∑ x ∈ lsbStripXSet p k r₀, (quadraticChar (ZMod p) (f.eval x) : ℝ)| ≤ _ at hbnd
  rw [heq] at hbnd
  have hrew : ((3 - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) + ((3 : ℕ) : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) =
      (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) := by norm_num; ring
  exact hbnd.trans_eq hrew

private theorem secp256k1_lsbStrip_card_eq_affinePts_aux (k r₀ : ℕ)
    (S : Finset ℕ) (T : Finset (ZMod Secp256k1.p × ZMod Secp256k1.p))
    (hS : ∀ m, m ∈ S ↔ (1 ≤ m ∧ m ≤ Secp256k1.n - 1) ∧ (AlgebraicFloor.ptX m).val % 2 ^ k = r₀)
    (hT : ∀ P, P ∈ T ↔ P.2 ^ 2 = P.1 ^ 3 + 7 ∧ P.1.val % 2 ^ k = r₀) :
    S.card = T.card := by
  have hn1 : 1 ≤ Secp256k1.n := by decide
  refine Finset.card_bij (fun m _ => (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m)) ?_ ?_ ?_
  · intro m hm
    obtain ⟨hi, hmod⟩ := (hS m).mp hm
    have hmlt : m < Secp256k1.n := by omega
    have hspec := AlgebraicFloor.pt_spec hi.1 hmlt
    exact (hT _).mpr ⟨hspec.choose_spec.2.2, hmod⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    have hi₁ := ((hS m₁).mp hm₁).1
    have hi₂ := ((hS m₂).mp hm₂).1
    have hm₁_lt : m₁ < Secp256k1.n := by omega
    have hm₂_lt : m₂ < Secp256k1.n := by omega
    have hP₁ := (AlgebraicFloor.pt_spec hi₁.1 hm₁_lt).choose_spec.1
    have hP₂ := (AlgebraicFloor.pt_spec hi₂.1 hm₂_lt).choose_spec.1
    have hxy := Prod.mk.inj heq
    have hG_eq : m₁ • Secp256k1.G = m₂ • Secp256k1.G := by
      rw [hP₁, hP₂]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact hxy
    have hsub : ((m₁ : ZMod Secp256k1.n) • Secp256k1.gen) = ((m₂ : ZMod Secp256k1.n) • Secp256k1.gen) := by
      ext
      rw [Secp256k1.zmod_smul_gen_val, Secp256k1.zmod_smul_gen_val,
        ZMod.val_natCast_of_lt hm₁_lt, ZMod.val_natCast_of_lt hm₂_lt]
      exact hG_eq
    have hzmod := Secp256k1.smul_gen_bijective.1 hsub
    have hval := congrArg ZMod.val hzmod
    rwa [ZMod.val_natCast_of_lt hm₁_lt, ZMod.val_natCast_of_lt hm₂_lt] at hval
  · intro P hP
    obtain ⟨hcurv, hmod⟩ := (hT P).mp hP
    have heq_aff : Secp256k1.affCurve.Equation P.1 P.2 := by
      rw [WeierstrassCurve.Affine.equation_iff]
      change P.2 ^ 2 + 0 * P.1 * P.2 + 0 * P.2 = P.1 ^ 3 + 0 * P.1 ^ 2 + 0 * P.1 + 7
      simp only [zero_mul, add_zero]
      exact hcurv
    have hns : Secp256k1.affCurve.Nonsingular P.1 P.2 :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Secp256k1.curve_Δ_ne_zero).mp heq_aff
    have hm_ex := HasseProof.secp256k1_every_point_in_subgroup (.some P.1 P.2 hns)
    have hm : hm_ex.choose.val • Secp256k1.G = .some P.1 P.2 hns := hm_ex.choose_spec
    have hm_ne0 : hm_ex.choose.val ≠ 0 := fun h0 => by
      rw [h0, zero_nsmul] at hm
      exact WeierstrassCurve.Affine.Point.some_ne_zero hns hm.symm
    have hm_lt : hm_ex.choose.val < Secp256k1.n := hm_ex.choose.val_lt
    have hptX : AlgebraicFloor.ptX hm_ex.choose.val = P.1 := by
      unfold AlgebraicFloor.ptX; rw [hm]
    have hptY : AlgebraicFloor.ptY hm_ex.choose.val = P.2 := by
      unfold AlgebraicFloor.ptY; rw [hm]
    refine ⟨hm_ex.choose.val, (hS _).mpr ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · rw [hptX]; exact hmod
    · exact Prod.ext hptX hptY

/-- Exact cofactor-1 bijection on Bitcoin `secp256k1` (via `HasseProof.secp256k1_every_point_in_subgroup`):
the scalar strip `{m ∈ [1, n - 1] | (ptX m).val % 2^k = r₀}` has the EXACT same cardinality as the
affine point strip `j0LSBStripAffinePts Secp256k1.p 7 k r₀`! -/
theorem secp256k1_lsbStrip_card_eq_affinePts (k r₀ : ℕ) :
    ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun m =>
      (AlgebraicFloor.ptX m).val % 2 ^ k = r₀).card =
    (j0LSBStripAffinePts Secp256k1.p 7 k r₀).card :=
  secp256k1_lsbStrip_card_eq_affinePts_aux k r₀ _ _
    (fun m => by simp [Finset.mem_Icc])
    (fun P => by simp [j0LSBStripAffinePts])

/-- **Uniform Bitcoin `secp256k1` `LSB` Strip Equidistribution for ALL `k ≤ 114`:**
For EVERY `k ≤ 114` and EVERY residue `r₀ < 2^k` (simultaneously across ALL `2^k` pasta strips!):
1. The point-count discrepancy is `< 2^138` (`≤ 536 · 2^128`), AND
2. EVERY SINGLE strip holds **`> 3 · 2^(254 - k)`** (in particular `> 2^(255 - k)`) affine
   `secp256k1` points! -/
theorem secp256k1_lsb_strip_equidistribution_of_le_114 {k r₀ : ℕ} (hk : k ≤ 114) (hr : r₀ < 2 ^ k) :
    let S := (Finset.Icc 1 (Secp256k1.n - 1)).filter fun m =>
      (AlgebraicFloor.ptX m).val % 2 ^ k = r₀
    |((S.card : ℕ) : ℝ) - ((lsbStripXSet Secp256k1.p k r₀).card : ℝ)| < (2 : ℝ) ^ 138 ∧
    3 * 2 ^ (254 - k) < S.card ∧
    2 ^ (255 - k) < S.card := by
  intro S
  have hpow_le : 2 ^ k ≤ Secp256k1.p :=
    (Nat.pow_le_pow_right (by decide) hk).trans (by decide : 2 ^ 114 ≤ Secp256k1.p)
  have hcard_eq : S.card = (j0LSBStripAffinePts Secp256k1.p 7 k r₀).card :=
    secp256k1_lsbStrip_card_eq_affinePts k r₀
  have hequi := j0_lsb_strip_equidistribution (p := Secp256k1.p) (by decide) 7 hr
    (hr.trans_le hpow_le)
  rw [← hcard_eq] at hequi
  have hlog : Real.log (Secp256k1.p : ℝ) < 178 := by
    have h := real_log_lt_of_lt_two_pow (p := Secp256k1.p) (k := 256) (by decide) (by decide)
    linarith
  have hsqrt : Real.sqrt (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ 128 :=
    real_sqrt_le_two_pow_of_le (m := 128) (by decide)
  have hsqrt_nn : 0 ≤ Real.sqrt (Secp256k1.p : ℝ) := Real.sqrt_nonneg _
  have hlog_nn : 0 ≤ Real.log (Secp256k1.p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by decide : 1 ≤ Secp256k1.p))
  have hdisc : |((S.card : ℕ) : ℝ) - ((lsbStripXSet Secp256k1.p k r₀).card : ℝ)| < (2 : ℝ) ^ 138 := by
    calc |((S.card : ℕ) : ℝ) - ((lsbStripXSet Secp256k1.p k r₀).card : ℝ)|
        ≤ (2 + 3 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ) := hequi
      _ ≤ (2 + 3 * 178) * (2 : ℝ) ^ 128 := mul_le_mul (by linarith) hsqrt hsqrt_nn (by norm_num)
      _ < (2 : ℝ) ^ 138 := by norm_num
  have hX_ge : 3 * 2 ^ (254 - k) + 2 ^ (253 - k) ≤ (lsbStripXSet Secp256k1.p k r₀).card := by
    have hdiv_ge := lsbStripXSet_card_ge_div (p := Secp256k1.p) hr hpow_le
    have hmul : 2 ^ k * (3 * 2 ^ (254 - k) + 2 ^ (253 - k)) ≤ Secp256k1.p := by
      have h1 : 2 ^ k * 2 ^ (254 - k) = 2 ^ 254 := by
        rw [← pow_add, show k + (254 - k) = 254 by omega]
      have h2 : 2 ^ k * 2 ^ (253 - k) = 2 ^ 253 := by
        rw [← pow_add, show k + (253 - k) = 253 by omega]
      have hcalc : 2 ^ k * (3 * 2 ^ (254 - k) + 2 ^ (253 - k)) = 3 * 2 ^ 254 + 2 ^ 253 := by
        calc 2 ^ k * (3 * 2 ^ (254 - k) + 2 ^ (253 - k))
            = 3 * (2 ^ k * 2 ^ (254 - k)) + 2 ^ k * 2 ^ (253 - k) := by ring
          _ = 3 * 2 ^ 254 + 2 ^ 253 := by rw [h1, h2]
      rw [hcalc]
      decide
    have hle : 3 * 2 ^ (254 - k) + 2 ^ (253 - k) ≤ Secp256k1.p / 2 ^ k :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by rw [mul_comm]; exact hmul)
    exact hle.trans hdiv_ge
  have h138_lt : (2 : ℝ) ^ 138 < (2 : ℝ) ^ (253 - k) := by
    have hpow : 2 ^ 139 ≤ 2 ^ (253 - k) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpowR : (2 : ℝ) ^ 139 ≤ (2 : ℝ) ^ (253 - k) := by exact_mod_cast hpow
    have hnum : (2 : ℝ) ^ 138 < (2 : ℝ) ^ 139 := by norm_num
    linarith
  have h3gt : 3 * 2 ^ (254 - k) < S.card := by
    have hsub_ge : ((lsbStripXSet Secp256k1.p k r₀).card : ℝ) - (2 : ℝ) ^ 138 < (S.card : ℝ) := by
      have := (abs_lt.mp hdisc).1
      linarith
    have hX_R : (3 : ℝ) * (2 : ℝ) ^ (254 - k) + (2 : ℝ) ^ (253 - k) ≤
        ((lsbStripXSet Secp256k1.p k r₀).card : ℝ) := by
      exact_mod_cast hX_ge
    have hgtR : ((3 * 2 ^ (254 - k) : ℕ) : ℝ) < (S.card : ℝ) := by
      push_cast; linarith
    exact_mod_cast hgtR
  have h2gt : 2 ^ (255 - k) < S.card := by
    have hpow : 2 ^ (255 - k) = 2 * 2 ^ (254 - k) := by
      rw [show 255 - k = (254 - k) + 1 by omega, pow_succ']
    omega
  exact ⟨hdisc, h3gt, h2gt⟩

/-- **Smuggler #1 Uniform Single-Strip Degree Wall Upgrade (`k ≤ 114`):**
Previously, `LSBStripAlgebraBridgeFloor` proved degree floors for low-`r`-bit routers via pigeonhole
over all `2^k` strips (showing only that SOME heavy strip is hard). With `ProgressionFourier` +
Stepanov–Weil equidistribution, EVERY SINGLE `mod 2^k` strip (`k ≤ 114`, EVERY `r₀ < 2^k`)
individually forces **`2^(251 - 2k) < max P_q.totalDegree Q_q.totalDegree`** (and `2^(250 - 2k) < ...`)
for ANY rational function `(P_q, Q_q)` in the stripped quotient coordinate `(stripQuot (2^k) x, y)`
matching `secp256k1` discrete log on that single strip! (At `k = 114`, EVERY single one of the
`2^114` strips independently forces `maxDeg > 2^23 = 8,388,608`!) -/
theorem secp256k1_single_lsb_strip_deg_floor_of_le_114 {k r₀ : ℕ} (hk : k ≤ 114) (hr : r₀ < 2 ^ k)
    (P_q Q_q : MvPolynomial (Fin 2) (ZMod Secp256k1.p))
    (hmatch : ∀ m ∈ (Finset.Icc 1 (Secp256k1.n - 1)).filter
        (fun m => (AlgebraicFloor.ptX m).val % 2 ^ k = r₀),
      MvPolynomial.eval ![stripQuot (2 ^ k) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] Q_q ≠ 0 ∧
      MvPolynomial.eval ![stripQuot (2 ^ k) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] P_q /
        MvPolynomial.eval ![stripQuot (2 ^ k) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] Q_q =
        (m : ZMod Secp256k1.p)) :
    2 ^ (251 - 2 * k) < max P_q.totalDegree Q_q.totalDegree ∧
    2 ^ (250 - 2 * k) < max P_q.totalDegree Q_q.totalDegree := by
  set S := (Finset.Icc 1 (Secp256k1.n - 1)).filter fun m =>
    (AlgebraicFloor.ptX m).val % 2 ^ k = r₀
  set D := max P_q.totalDegree Q_q.totalDegree
  have hlw := secp256k1_single_lsb_strip_rat_bound_sharp k r₀ P_q Q_q S (Finset.Subset.refl S) hmatch
  have hS_gt : 3 * 2 ^ (254 - k) < S.card :=
    (secp256k1_lsb_strip_equidistribution_of_le_114 hk hr).2.1
  have hM0 : 3 * 2 ^ (254 - k) + 1 ≤ S.card := hS_gt
  have hLHS : 9 * 2 ^ (508 - 2 * k) < S.card * (S.card - 1) := by
    have hmul : (3 * 2 ^ (254 - k) + 1) * (3 * 2 ^ (254 - k)) ≤ S.card * (S.card - 1) :=
      Nat.mul_le_mul hM0 (by omega)
    have hpow : (2 ^ (254 - k)) * (2 ^ (254 - k)) = 2 ^ (508 - 2 * k) := by
      rw [← pow_add, show (254 - k) + (254 - k) = 508 - 2 * k by omega]
    have hpos : 0 < 3 * 2 ^ (254 - k) := by have := Nat.two_pow_pos (254 - k); omega
    have hexp : (3 * 2 ^ (254 - k) + 1) * (3 * 2 ^ (254 - k)) =
        9 * 2 ^ (508 - 2 * k) + 3 * 2 ^ (254 - k) := by
      calc (3 * 2 ^ (254 - k) + 1) * (3 * 2 ^ (254 - k))
          = 9 * (2 ^ (254 - k) * 2 ^ (254 - k)) + 3 * 2 ^ (254 - k) := by ring
        _ = 9 * 2 ^ (508 - 2 * k) + 3 * 2 ^ (254 - k) := by rw [hpow]
    omega
  have h251 : 2 ^ (251 - 2 * k) < D := by
    by_contra hle
    have hD : D ≤ 2 ^ (251 - 2 * k) := not_lt.mp hle
    have hn_le : Secp256k1.n - 1 ≤ 2 ^ 256 := by decide
    have hRHS : 2 * (Secp256k1.n - 1) * (6 * D + 2) ≤ 9 * 2 ^ (508 - 2 * k) := by
      have hstep1 : 2 * (Secp256k1.n - 1) * (6 * D + 2) ≤ 2 ^ 257 * (6 * 2 ^ (251 - 2 * k) + 2) := by
        have h1 : 2 * (Secp256k1.n - 1) ≤ 2 ^ 257 := by
          have : 2 ^ 257 = 2 * 2 ^ 256 := by decide
          omega
        exact Nat.mul_le_mul h1 (by omega)
      have hpow1 : 2 ^ 257 * 2 ^ (251 - 2 * k) = 2 ^ (508 - 2 * k) := by
        rw [← pow_add, show 257 + (251 - 2 * k) = 508 - 2 * k by omega]
      have hpow2 : 2 ^ 258 ≤ 2 ^ (508 - 2 * k) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hexp : 2 ^ 257 * (6 * 2 ^ (251 - 2 * k) + 2) = 6 * 2 ^ (508 - 2 * k) + 2 ^ 258 := by
        have h258 : 2 ^ 257 * 2 = 2 ^ 258 := by rw [← pow_succ]
        calc 2 ^ 257 * (6 * 2 ^ (251 - 2 * k) + 2)
            = 6 * (2 ^ 257 * 2 ^ (251 - 2 * k)) + 2 ^ 257 * 2 := by ring
          _ = 6 * 2 ^ (508 - 2 * k) + 2 ^ 258 := by rw [hpow1, h258]
      omega
    have hlw' : S.card * (S.card - 1) ≤ 2 * (Secp256k1.n - 1) * (6 * D + 2) := hlw
    omega
  have h250 : 2 ^ (250 - 2 * k) < D :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h251
  exact ⟨h251, h250⟩

/-- **2D `LSB`-Box `ProgressionFourier` Discrepancy Bound (`lsb_2d_box_fourier_discrepancy`):**
For ANY prime `p`, ANY 2D `LSB` box `x.val % 2^k_x = r_x ∧ y.val % 2^k_y = r_y`
(`r_x < 2^k_x`, `r_x < p`, `r_y < 2^k_y`, `r_y < p`), and ANY point set
`S : Finset (ZMod p × ZMod p)` with nontrivial additive-Fourier bound `B`, the 2D `LSB`-box count
deviates from `(#I_x · #I_y / p²) · #S` by at most `9 · B · (log p)²`! -/
theorem lsb_2d_box_fourier_discrepancy {p : ℕ} [Fact p.Prime]
    {k_x k_y r_x r_y : ℕ}
    (hrx_mod : r_x < 2 ^ k_x) (hrx_p : r_x < p)
    (hry_mod : r_y < 2 ^ k_y) (hry_p : r_y < p)
    (S : Finset (ZMod p × ZMod p)) {B : ℝ}
    (hB : ∀ r : ZMod p × ZMod p, r ≠ (0, 0) →
      ‖∑ z ∈ S, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2)‖ ≤ B) :
    |((S.filter fun z => z.1.val % 2 ^ k_x = r_x ∧ z.2.val % 2 ^ k_y = r_y).card : ℝ) -
      (((lsbStripXSet p k_x r_x).card : ℝ) * ((lsbStripXSet p k_y r_y).card : ℝ) / (p : ℝ) ^ 2) *
        (S.card : ℝ)| ≤
      9 * B * (Real.log (p : ℝ)) ^ 2 := by
  have hfilt : (S.filter fun z => z.1.val % 2 ^ k_x = r_x ∧ z.2.val % 2 ^ k_y = r_y) =
      S.filter (fun z => z.1 ∈ lsbStripXSet p k_x r_x ∧ z.2 ∈ lsbStripXSet p k_y r_y) := by
    ext z; simp [lsbStripXSet]
  rw [hfilt]
  exact WeilCharSumEngine.abs_card_mem_prod_sub_le_nine_mul_sq_log S
    (lsbStripXSet_isArithProgression hrx_mod hrx_p)
    (lsbStripXSet_isArithProgression hry_mod hry_p) hB

end LSBProgressionEquidistribution

/-! ## Section 5: Unified Wave 23 Lane A Master Capstone -/

/-- **Wave 23 Lane A Master Nuclear Single-Key Capstone (`wave23_nuclear_singleKey_exp_maj_tc0_master`):**
Unifies all four unconditional pillars in one theorem (`0 sorry`, standard 3 axioms
`[propext, Classical.choice, Quot.sound]`):
1. **Bitcoin `secp256k1` Single-Key Exponential Floors (ZERO weight restriction):**
   - `150,000,000 < signRank (secpSplitSignMatrix 200 55)` (`> 2^27`) &
     `379,000,000 < signRank (secpSplitSignMatrix 197 58)` (`> 2^28`),
   - `28 ≤ UPP` on `(200, 55)` & `29 ≤ UPP` on `(197, 58)`,
   - `13,500,000 < ∑ j, (wTop j).natAbs` (`> 2^23`) for EVERY unbounded-weight `THR_W ∘ RealLTF`,
   - `13,500,000 < s` (`> 2^23`) for EVERY unbounded-weight `Depth2MajCircuit 256 s` / `MAJ_s ∘ RealLTF`.
2. **384-Bit `secp384k1` Jump Across All Five Candidates:**
   - `2^44 < signRank` (`> 2^40`), `45 ≤ UPP` (`≥ 41`), `2^39 < weightSum` & `2^39 < s` (`> 2^33`).
3. **Single-Clock Exponential Separation:**
   - `modAffineLSB` collapses to `signRank ≤ 2`, `UPP = 3`, `MajOfLTF 3` (`s = 3`), `TC0Circuit 256 2` size `257`.
4. **Uniform `LSB` Strip Equidistribution & Single-Strip Degree Wall (`k ≤ 114`):**
   - EVERY `mod 2^k` strip (`k ≤ 114`, `r₀ < 2^k`) holds `> 3 · 2^(254 - k)` `secp256k1` points and
     individually forces `2^(251 - 2k) < maxDeg`! -/
theorem wave23_nuclear_singleKey_exp_maj_tc0_master :
    (150000000 < signRank (secpSplitSignMatrix 200 55) ∧
      379000000 < signRank (secpSplitSignMatrix 197 58) ∧
      (∀ P : UPPProtocol (Fin (2 ^ 200)) (Fin (2 ^ 55)),
        P.Computes (fun u v => isValidSecpXBool (splitLowBits 200 55 256 0 u v)) → 28 ≤ P.depth) ∧
      (∀ P : UPPProtocol (Fin (2 ^ 197)) (Fin (2 ^ 58)),
        P.Computes (fun u v => isValidSecpXBool (splitLowBits 197 58 256 0 u v)) → 29 ≤ P.depth) ∧
      (∀ (s : ℕ) (g : Fin s → RealLTF 256) (wTop : Fin s → ℤ) (θTop : ℤ),
        (∀ x < Secp256k1.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 256 x)) =
          isValidSecpXBool (encodeNat 256 x)) →
        13500000 < ∑ j : Fin s, (wTop j).natAbs) ∧
      (∀ (s : ℕ) (C : Depth2MajCircuit 256 s),
        (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
        13500000 < s)) ∧
    (∀ (c : J0CurveParams), c ∈ allSecp384k1Candidates → [Fact c.p.Prime] →
      2 ^ 44 < signRank (j0SplitSignMatrix c.p c.b 384 293 90) ∧
      (∀ P : UPPProtocol (Fin (2 ^ 293)) (Fin (2 ^ 90)),
        P.Computes (fun u v => isValidJ0XBool c.p c.b 384 (splitLowBits 293 90 384 0 u v)) → 45 ≤ P.depth) ∧
      (∀ (s : ℕ) (g : Fin s → RealLTF 384) (wTop : Fin s → ℤ) (θTop : ℤ),
        (∀ x < c.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 384 x)) =
          isValidJ0XBool c.p c.b 384 (encodeNat 384 x)) →
        2 ^ 39 < ∑ j : Fin s, (wTop j).natAbs) ∧
      (∀ (s : ℕ) (C : Depth2MajCircuit 384 s),
        (∀ x < c.p, C.eval (encodeNat 384 x) = isValidJ0XBool c.p c.b 384 (encodeNat 384 x)) →
        2 ^ 39 < s)) ∧
    (∀ mul off a b : ℕ,
      signRank (boolSignMatrix (splitModAffineLSB Secp256k1.p mul off a b)) ≤ 2 ∧
      (∃ P : UPPProtocol (Fin (2 ^ a)) (Fin (2 ^ b)),
        P.depth = 3 ∧ P.Computes (splitModAffineLSB Secp256k1.p mul off a b)) ∧
      (∃ C : MajOfLTF 3 (Fin (2 ^ a)) (Fin (2 ^ b)),
        C.threshold = 2 ∧ ∀ u v, C.eval u v = splitModAffineLSB Secp256k1.p mul off a b u v)) ∧
    (∀ (k r₀ : ℕ), k ≤ 114 → r₀ < 2 ^ k →
      ∀ (P_q Q_q : MvPolynomial (Fin 2) (ZMod Secp256k1.p)),
        (∀ m ∈ (Finset.Icc 1 (Secp256k1.n - 1)).filter
            (fun m => (AlgebraicFloor.ptX m).val % 2 ^ k = r₀),
          MvPolynomial.eval ![stripQuot (2 ^ k) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] Q_q ≠ 0 ∧
          MvPolynomial.eval ![stripQuot (2 ^ k) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] P_q /
            MvPolynomial.eval ![stripQuot (2 ^ k) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] Q_q =
            (m : ZMod Secp256k1.p)) →
        2 ^ (251 - 2 * k) < max P_q.totalDegree Q_q.totalDegree) :=
  ⟨⟨secp256k1_unconditional_singleKey_exp_floors_200_55.1,
    secp256k1_unconditional_singleKey_exp_floors_197_58.1,
    secp256k1_unconditional_singleKey_exp_floors_200_55.2.1,
    secp256k1_unconditional_singleKey_exp_floors_197_58.2.1,
    secp256k1_unconditional_singleKey_exp_floors_197_58.2.2.1,
    secp256k1_unconditional_singleKey_exp_floors_197_58.2.2.2⟩,
   fun c hc _ => all_five_secp384k1_unconditional_singleKey_exp_floors c hc,
   singleClock_vs_secp256k1_singleKey_forster_separation.2.1,
   fun _ _ hk hr P_q Q_q hm => (secp256k1_single_lsb_strip_deg_floor_of_le_114 hk hr P_q Q_q hm).1⟩

/-! ## Section 6: Pillar 5 — Unconditional Completely Unrestricted `THR_s ∘ THR` (`17 ≤ s` on `secp256k1`, `25 ≤ s` on ALL FIVE `secp384k1` Candidates!) -/

section UnrestrictedThrOfThrBridge

open RhoFloor.MurogaThrThrFloor

/-- Machine-checked sharp Muroga ceiling at `s = 16`: `murogaWeightBound 16 ≤ 13,500,000`
(exact value `7,021,920`). -/
theorem murogaWeightBound_16_le_13500000 : murogaWeightBound 16 ≤ 13500000 :=
  murogaWeightBound_le_of_pow_lt (K := 843750) (by decide) (by decide)

/-- Machine-checked sharp Muroga ceiling at `s = 24`: `murogaWeightBound 24 ≤ 2 ^ 39`
(exact value `426,325,641,456 ≤ 549,755,813,888`). -/
theorem murogaWeightBound_24_le_2pow39 : murogaWeightBound 24 ≤ 2 ^ 39 :=
  murogaWeightBound_le_of_pow_lt (K := 22906492245) (by decide) (by decide)

/-- **UNCONDITIONAL Single-Key Bitcoin `secp256k1` Completely Unrestricted `THR_s ∘ THR` Floor
(`17 ≤ s`, `18 ≤ TC0Circuit.size`, ZERO Weight Restrictions on EITHER Layer!):**
Wires our unconditional `(2^197, 2^58)` Stepanov–Weil + Pólya–Vinogradov weight-sum floor
(`13,500,000 < ∑ |wTop_j|`) straight into Hadamard–Muroga integer-weight rounding
(`murogaWeightBound 16 = 7,021,920 ≤ 13,500,000`), upgrading Wave 24A's single-key unrestricted
`THR ∘ THR` floor from `3 ≤ s` all the way to **`17 ≤ s`** (`18 ≤ C.size`) unconditionally on
ONE single 256-bit Bitcoin key! -/
theorem secp256k1_isValidSecpX_unconditional_unrestricted_thrOfThr_ge_17 :
    (∀ (s : ℕ) (C : Depth2ThrCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      17 ≤ s) ∧
    (∀ (C : TC0Circuit 256 2),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      18 ≤ C.size) := by
  have hDepth2 : ∀ (s : ℕ) (C : Depth2ThrCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      17 ≤ s := by
    intro s C hC
    obtain ⟨wTop, θTop, hsum, hev⟩ := depth2Thr_to_intTop_muroga C
    have hgt : 13500000 < murogaWeightBound s :=
      lt_of_lt_of_le
        (secp256k1_unconditional_singleKey_exp_floors_197_58.2.2.1 s C.bottom wTop θTop
          fun x hx => (hev (encodeNat 256 x)).trans (hC x hx))
        hsum
    exact succ_le_of_murogaWeightBound_gt hgt murogaWeightBound_16_le_13500000
  refine ⟨hDepth2, fun C hC => ?_⟩
  obtain ⟨D, _, hDev⟩ := tc0Circuit_depth2_to_depth2Thr C
  have h17 : 17 ≤ C.size - 1 := hDepth2 (C.size - 1) D fun x hx => (hDev _).trans (hC x hx)
  omega

/-- **UNCONDITIONAL Single-Key 384-Bit `secp384k1` Completely Unrestricted `THR_s ∘ THR` Floor
Across ALL FIVE Candidates (`25 ≤ s`, `26 ≤ TC0Circuit.size`, ZERO Weight Restrictions on EITHER
Layer!):**
Wires `all_five_secp384k1_unconditional_singleKey_exp_floors` (`2^39 < ∑ |wTop_j|`) straight into
`murogaWeightBound 24 = 426,325,641,456 ≤ 2^39`. -/
theorem all_five_secp384k1_unconditional_unrestricted_thrOfThr_ge_25
    (c : J0CurveParams) (hc : c ∈ allSecp384k1Candidates) [Fact c.p.Prime] :
    (∀ (s : ℕ) (C : Depth2ThrCircuit 384 s),
      (∀ x < c.p, C.eval (encodeNat 384 x) = isValidJ0XBool c.p c.b 384 (encodeNat 384 x)) →
      25 ≤ s) ∧
    (∀ (C : TC0Circuit 384 2),
      (∀ x < c.p, C.eval (encodeNat 384 x) = isValidJ0XBool c.p c.b 384 (encodeNat 384 x)) →
      26 ≤ C.size) := by
  have hDepth2 : ∀ (s : ℕ) (C : Depth2ThrCircuit 384 s),
      (∀ x < c.p, C.eval (encodeNat 384 x) = isValidJ0XBool c.p c.b 384 (encodeNat 384 x)) →
      25 ≤ s := by
    intro s C hC
    obtain ⟨wTop, θTop, hsum, hev⟩ := depth2Thr_to_intTop_muroga C
    have hgt : 2 ^ 39 < murogaWeightBound s :=
      lt_of_lt_of_le
        ((all_five_secp384k1_unconditional_singleKey_exp_floors c hc).2.2.1 s C.bottom wTop θTop
          fun x hx => (hev (encodeNat 384 x)).trans (hC x hx))
        hsum
    exact succ_le_of_murogaWeightBound_gt hgt murogaWeightBound_24_le_2pow39
  refine ⟨hDepth2, fun C hC => ?_⟩
  obtain ⟨D, _, hDev⟩ := tc0Circuit_depth2_to_depth2Thr C
  have h25 : 25 ≤ C.size - 1 := hDepth2 (C.size - 1) D fun x hx => (hDev _).trans (hC x hx)
  omega

end UnrestrictedThrOfThrBridge

end RhoFloor.SingleKeyExpMajTC0Floor
