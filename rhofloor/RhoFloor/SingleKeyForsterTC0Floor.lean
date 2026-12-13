module

public import RhoFloor.ForsterSignRankFloor
public import RhoFloor.KaneWilliamsTC0Floor
public import RhoFloor.SingleKeyMajTC0Floor
public import RhoFloor.Low16Cert
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Zero-Weight-Restriction Single-Key `MAJ_s / THR_W ∘ LTF`, Sign-Rank, Margin Complexity & `UPP` Floors on Bitcoin `secp256k1`

Wave 21 (`RhoFloor.SingleKeyMajTC0Floor`) broke single-key depth-2 `MAJ_s / THR_s ∘ LTF` on
Bitcoin's `secp256k1` (`isValidSecpXBool`) via the Beigel–Reingold–Spielman rational-sign `PTF`
method, whose lower bounds necessarily depend on the bottom-gate margin ratio `W`. This module
eliminates **every weight, margin, and slack restriction** — allowing arbitrary real weights
(`W = 2^{n^2}` or arbitrary `ℝ`) on every bottom `LTF` — by lifting Forster's spectral sign-rank
and `THR_W ∘ LTF` machinery (`RhoFloor.ForsterSignRankFloor`) onto **one single 256-bit key**
across four sections:

1. **Section 1 — Universal Single-Key Bit-Partition Separability Bridge & Exact Odd-Harmonic
   Trigonometric Staircase Bound:**
   * Proves that every single-key `RealLTF n`, `Depth2MajCircuit n s`, `evalThSRealLTF t g`, and
     integer-top `THR_W ∘ RealLTF` is automatically separable across **any** coordinate partition
     `(S, Sᶜ)` (`realLTFToSeparablePartition`) and **any** low-bits split
     `u + 2^a · v + 2^(a+b) · hi` (`splitLowBits`, `realLTFToSeparableLowBits`,
     `depth2MajToSeparableLowBits`, `intTopThrToSeparableLowBits`).
   * Proves transpose invariance of spectral operator norm (`hasOpNormLe_transpose_iff`) and a
     sharp **exact discrete odd-harmonic Fourier nuclear-norm staircase bound** (`stairConst m :=
     (1/m) ∑_{r<m} 1/sin((2r+1)π/(2m))`) improving Forster–Krause–Lokam–Mubarakzjanov–Schmitt–
     Simon's `log₂ m + 2` constant by over `2×` (`stairConst 512 ≤ 5.007`,
     `stairConst (2^55) ≤ 26`, `stairConst (2^128) ≤ 58`), yielding both left-side and right-side
     `THR_W ∘ LTF` lower bounds (`thrOfLTF_weightSum_lower_trig`,
     `thrOfLTF_weightSum_lower_trig_opNorm`, `thrOfLTF_weightSum_lower_trig_opNorm_right`).

2. **Section 2 — Kernel-Certified `Low20` (`512 × 2048`, `1,048,576` Points) Spectral Norm &
   Unconditional Zero-Weight-Restriction Single-Key `secp256k1` Floors:**
   * Proves the elementary Cholesky + symmetric diagonal dominance spectral operator norm bound
     (`symmetric_diagDom_quadForm_nonneg`, `hasOpNormLe_of_cholesky_diagDom`) and full soundness
     of a packed-`Nat` SWAR outer-product / Cholesky / branchless `|R|` / tree-folded diagonal
     dominance kernel checker (`checkCert_sound`).
   * Verifies the concrete `512 × 2048` single-key `secp256k1` matrix `secpSplitSignMatrix 9 11`
     entirely inside the Lean kernel (`low20Cert_ok : checkCert ... = true := by decide +kernel`),
     establishing `HasOpNormLe (secpSplitSignMatrix 9 11) 68` (`secp256k1_low20_hasOpNormLe_68`)
     and exact bias `752` (`secp256k1_low20_bias_eq`), and deducing unconditional,
     **zero-weight-restriction** single-key `secp256k1` lower bounds:
     - `16 ≤ signRank (secpSplitSignMatrix 9 11)` (`secp256k1_isValidSecpX_singleKey_signRank_ge_16`),
     - `4 ≤ P.depth` for every `UPP` protocol (`secp256k1_isValidSecpX_singleKey_upp_ge_4`),
     - `γ ≤ 17 / 256` margin ceiling (`secp256k1_isValidSecpX_singleKey_margin_le`),
     - `4 ≤ ∑ j, (wTop j).natAbs` for EVERY unbounded-weight `THR_W ∘ RealLTF`
       (`secp256k1_isValidSecpX_singleKey_unbounded_thrOfLTF_ge_4`),
     - `4 ≤ s` for EVERY `Depth2MajCircuit 256 s` / `TH_t^s ∘ RealLTF`, and `5 ≤ s` for EVERY
       odd balanced `MAJ_s ∘ RealLTF` (`secp256k1_isValidSecpX_singleKey_unbounded_majOfLTF_ge_4`).

3. **Section 3 — Full-256-Bit Single-Key Character-Sum → Unbounded-Weight `MAJ_s / THR_W ∘ LTF`,
   `signRank` & `UPP` Bridges:**
   * Proves the zero-free Legendre identity `boolSign (isValidSecpXBool x) = -(x³ + 7 / p)` on
     all `x < Secp256k1.p` (`secp256k1_cubic_add_seven_ne_zero`,
     `secp256k1_boolSign_isValidSecpX_eq_neg_legendreSym`).
   * **Unbalanced `(2^200, 2^55)` Gershgorin-Gram + Weil/Pólya–Vinogradov Bridge (No Burgess
     Needed!):** Proves `hasOpNormLe_of_gram_gershgorin`, `secp256k1_unbalanced_gram_master`, and
     `secp256k1_unbalanced_200_55_weil_pv_floors`: a plain Weil + Pólya–Vinogradov pair-sum bound
     `≤ 2^144` yields **`150,000,000 < signRank`**, **`28 ≤ UPP`**, **`5,000,000 < weightSum`** for
     unbounded-weight `THR_W ∘ RealLTF`, and **`5,000,000 < s`** for `Depth2MajCircuit 256 s` on
     one single 256-bit Bitcoin key.
   * **Balanced `(2^128, 2^128)` Schatten-4 Fourth-Moment Bridge:** Proves
     `hasOpNormLe_of_fourthMoment`, `hasOpNormLe_of_pair_corr_fourthMoment`,
     `secp256k1_balanced_128_master`, `secp256k1_balanced_128_burgess_r2_floors`, and
     `secp256k1_balanced_128_quarter_saving_floors`.

4. **Section 4 — Honest Scope & Single-Clock / Anomalous `n = p` Contrast:**
   * Proves that for EVERY odd modulus `p` (including `Secp256k1.p`), EVERY multiplier `mul`,
     EVERY offset `off`, and EVERY single-key bit-split `(a, b)`, single-clock `modAffineLSB`
     collapses to `signRank ≤ 2` (`modAffineLSB_split_signRank_le_2`), `UPP` depth `= 3`
     (`modAffineLSB_split_upp_le_3`), and an exact 3-gate balanced `MajOfLTF 3`
     (`modAffineLSB_split_majOfLTF_3`).
   * Wires these single-clock upper bounds directly against Section 2's unconditional `Low20`
     `secp256k1` floors in `singleClock_vs_secp256k1_singleKey_forster_separation`.
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.SingleKeyForsterTC0Floor

open scoped Matrix BigOperators
open RhoFloor.Secp256k1
open RhoFloor.Primality
open RhoFloor.CircuitDefs
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.RangeAvoidance
open RhoFloor.FormulaHittingFloor
open RhoFloor.GoldreichLevin
open RhoFloor.PTFFloor
open RhoFloor.MAJ3SpectralPush
open RhoFloor.CommunicationFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.KaneWilliamsTC0Floor
open RhoFloor.SingleKeyMajTC0Floor
open RhoFloor.TC0FunnelFloor
open RhoFloor.Low16Cert

/-! ## Section 1: Universal Single-Key Bit-Partition Separability Bridge & Exact Trigonometric Staircase Correlation Bound -/

theorem hasOpNormLe_transpose {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) :
    HasOpNormLe Mᵀ B := by
  refine ⟨hB.1, fun u => ?_⟩
  let w : Y → ℝ := fun y => ∑ x : X, Mᵀ y x * u x
  change ∑ y : Y, w y ^ 2 ≤ B ^ 2 * ∑ x : X, u x ^ 2
  have hsum : (∑ y : Y, w y ^ 2) = ∑ x : X, ∑ y : Y, M x y * u x * w y := by
    calc (∑ y : Y, w y ^ 2)
        = ∑ y : Y, w y * (∑ x : X, M x y * u x) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [w, sq, Matrix.transpose_apply]
      _ = ∑ y : Y, ∑ x : X, M x y * u x * w y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : X, ∑ y : Y, M x y * u x * w y := Finset.sum_comm
  have hbil := bilinear_abs_le_of_hasOpNormLe hB u w
  have hw_nn : 0 ≤ ∑ y : Y, w y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu_nn : 0 ≤ ∑ x : X, u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : ∑ y : Y, w y ^ 2 ≤
      B * Real.sqrt (∑ x : X, u x ^ 2) * Real.sqrt (∑ y : Y, w y ^ 2) :=
    calc ∑ y : Y, w y ^ 2
        = ∑ x : X, ∑ y : Y, M x y * u x * w y := hsum
      _ ≤ |∑ x : X, ∑ y : Y, M x y * u x * w y| := le_abs_self _
      _ ≤ B * Real.sqrt (∑ x : X, u x ^ 2) * Real.sqrt (∑ y : Y, w y ^ 2) := hbil
  by_cases hw0 : ∑ y : Y, w y ^ 2 = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < ∑ y : Y, w y ^ 2 := lt_of_le_of_ne hw_nn (Ne.symm hw0)
    have hsqrt_pos : 0 < Real.sqrt (∑ y : Y, w y ^ 2) := Real.sqrt_pos.mpr hw_pos
    have h1 : Real.sqrt (∑ y : Y, w y ^ 2) * Real.sqrt (∑ y : Y, w y ^ 2) ≤
        (B * Real.sqrt (∑ x : X, u x ^ 2)) * Real.sqrt (∑ y : Y, w y ^ 2) := by
      rwa [Real.mul_self_sqrt hw_nn]
    have h2 : Real.sqrt (∑ y : Y, w y ^ 2) ≤ B * Real.sqrt (∑ x : X, u x ^ 2) :=
      le_of_mul_le_mul_right h1 hsqrt_pos
    have hsq : (Real.sqrt (∑ y : Y, w y ^ 2)) ^ 2 ≤ (B * Real.sqrt (∑ x : X, u x ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt hw_nn, mul_pow, Real.sq_sqrt hu_nn] at hsq
    exact hsq

theorem hasOpNormLe_transpose_iff {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (B : ℝ) :
    HasOpNormLe Mᵀ B ↔ HasOpNormLe M B :=
  ⟨fun h => by simpa using hasOpNormLe_transpose h, hasOpNormLe_transpose⟩

def combinePartition {n : ℕ} (S : Finset (Fin n))
    (u : {i : Fin n // i ∈ S} → Bool) (v : {i : Fin n // i ∉ S} → Bool) : Cube n :=
  fun i => if h : i ∈ S then u ⟨i, h⟩ else v ⟨i, h⟩

def realLTFToSeparablePartition {n : ℕ} (S : Finset (Fin n)) (g : RealLTF n) :
    SeparableLTF ({i : Fin n // i ∈ S} → Bool) ({i : Fin n // i ∉ S} → Bool) where
  a u := ∑ i : {i : Fin n // i ∈ S}, if u i then g.w i.1 else 0
  b v := ∑ i : {i : Fin n // i ∉ S}, if v i then g.w i.1 else 0
  θ := g.θ

theorem realLTFToSeparablePartition_eval {n : ℕ} (S : Finset (Fin n)) (g : RealLTF n)
    (u : {i : Fin n // i ∈ S} → Bool) (v : {i : Fin n // i ∉ S} → Bool) :
    (realLTFToSeparablePartition S g).eval u v = g.eval (combinePartition S u v) := by
  classical
  unfold SeparableLTF.eval realLTFToSeparablePartition RealLTF.eval linSum combinePartition
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (g.θ ≤ ·) ?_))
  rw [← Finset.sum_add_sum_compl S]
  congr 1
  · rw [← Finset.sum_coe_sort S (fun i => if (if h : i ∈ S then u ⟨i, h⟩ else v ⟨i, h⟩) then g.w i else 0)]
    refine Finset.sum_congr rfl fun i _ => by simp [i.2]
  · rw [← Finset.sum_coe_sort Sᶜ (fun i => if (if h : i ∈ S then u ⟨i, h⟩ else v ⟨i, h⟩) then g.w i else 0)]
    refine Finset.sum_bij (fun (i : {x : Fin n // x ∉ S}) _ => ⟨i.1, Finset.mem_compl.mpr i.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
      (fun j _ => ⟨⟨j.1, Finset.mem_compl.mp j.2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => by simp [i.2])

def splitLowBits (a b n : ℕ) (hi : ℕ) (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) : Cube n :=
  encodeNat n (u.val + 2 ^ a * v.val + 2 ^ (a + b) * hi)

private theorem testBit_add_mul_two_pow {x y k i : ℕ} (hx : x < 2 ^ k) :
    (x + 2 ^ k * y).testBit i = if i < k then x.testBit i else y.testBit (i - k) := by
  by_cases hi : i < k
  · rw [ite_eq_left hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
    have hdiv : (x + 2 ^ k * y) / 2 ^ i = x / 2 ^ i + 2 ^ (k - i) * y := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have heven : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨q, hq⟩
    rw [hdiv, hq, mul_assoc, Nat.add_mul_mod_self_left]
  · rw [ite_eq_right hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hki : k ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add, Nat.add_sub_of_le hki]
    have hdiv1 : (x + 2 ^ k * y) / 2 ^ k = y := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hx, zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1]

theorem splitLowBits_apply (a b n hi : ℕ) (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) (i : Fin n) :
    splitLowBits a b n hi u v i =
      if i.val < a then u.val.testBit i.val
      else if i.val < a + b then v.val.testBit (i.val - a)
      else hi.testBit (i.val - (a + b)) := by
  unfold splitLowBits encodeNat
  have hlt1 : u.val + 2 ^ a * v.val < 2 ^ (a + b) := by
    rw [pow_add]
    have hu := u.isLt; have hv := v.isLt; have hpos := Nat.two_pow_pos a
    nlinarith
  rw [testBit_add_mul_two_pow hlt1]
  by_cases hab : i.val < a + b
  · rw [ite_eq_left hab, testBit_add_mul_two_pow u.isLt]
    by_cases ha : i.val < a
    · simp [ha]
    · simp [ha, hab]
  · have hna : ¬ i.val < a := by omega
    simp [hab, hna]

def realLTFToSeparableLowBits {n : ℕ} (a b hi : ℕ) (g : RealLTF n) :
    SeparableLTF (Fin (2 ^ a)) (Fin (2 ^ b)) where
  a u := ∑ i : Fin n, if i.val < a then (if u.val.testBit i.val then g.w i else 0) else 0
  b v := (∑ i : Fin n, if ¬ i.val < a ∧ i.val < a + b then
            (if v.val.testBit (i.val - a) then g.w i else 0) else 0) +
         (∑ i : Fin n, if ¬ i.val < a + b then
            (if hi.testBit (i.val - (a + b)) then g.w i else 0) else 0)
  θ := g.θ

theorem realLTFToSeparableLowBits_eval {n : ℕ} (a b hi : ℕ) (g : RealLTF n)
    (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) :
    (realLTFToSeparableLowBits a b hi g).eval u v = g.eval (splitLowBits a b n hi u v) := by
  classical
  unfold SeparableLTF.eval realLTFToSeparableLowBits RealLTF.eval linSum
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (g.θ ≤ ·) ?_))
  rw [← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [splitLowBits_apply]
  by_cases ha : i.val < a
  · have hab : i.val < a + b := by omega
    simp [ha, hab]
  · by_cases hab : i.val < a + b
    · simp [ha, hab]
    · simp [ha, hab]

def depth2MajToSeparableLowBits {n s : ℕ} (a b hi : ℕ) (C : Depth2MajCircuit n s) :
    MajOfLTF s (Fin (2 ^ a)) (Fin (2 ^ b)) where
  gates j := realLTFToSeparableLowBits a b hi (C.bottom j)
  threshold := C.threshold

theorem depth2MajToSeparableLowBits_eval {n s : ℕ} (a b hi : ℕ) (C : Depth2MajCircuit n s)
    (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) :
    (depth2MajToSeparableLowBits a b hi C).eval u v = C.eval (splitLowBits a b n hi u v) := by
  classical
  unfold MajOfLTF.eval depth2MajToSeparableLowBits Depth2MajCircuit.eval
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (C.threshold ≤ ·) ?_))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [realLTFToSeparableLowBits_eval]

def intTopThrToSeparableLowBits {n s : ℕ} (a b hi : ℕ)
    (g : Fin s → RealLTF n) (wTop : Fin s → ℤ) (θTop : ℤ) :
    ThrOfLTF s (Fin (2 ^ a)) (Fin (2 ^ b)) where
  gates j := realLTFToSeparableLowBits a b hi (g j)
  weights := wTop
  threshold := θTop

theorem intTopThrToSeparableLowBits_eval {n s : ℕ} (a b hi : ℕ)
    (g : Fin s → RealLTF n) (wTop : Fin s → ℤ) (θTop : ℤ)
    (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) :
    (intTopThrToSeparableLowBits a b hi g wTop θTop).eval u v =
      evalLTF wTop θTop (fun j => (g j).eval (splitLowBits a b n hi u v)) := by
  classical
  unfold ThrOfLTF.eval intTopThrToSeparableLowBits evalLTF
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (θTop ≤ ·) ?_))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [realLTFToSeparableLowBits_eval]

@[simp] theorem intTopThrToSeparableLowBits_weightSum {n s : ℕ} (a b hi : ℕ)
    (g : Fin s → RealLTF n) (wTop : Fin s → ℤ) (θTop : ℤ) :
    (intTopThrToSeparableLowBits a b hi g wTop θTop).weightSum = ∑ j : Fin s, (wTop j).natAbs :=
  rfl

def thSRealLTFToSeparableLowBits {n s : ℕ} (a b hi t : ℕ) (g : Fin s → RealLTF n) :
    MajOfLTF s (Fin (2 ^ a)) (Fin (2 ^ b)) :=
  depth2MajToSeparableLowBits a b hi ⟨g, (t : ℤ)⟩

theorem thSRealLTFToSeparableLowBits_eval {n s : ℕ} (a b hi t : ℕ) (g : Fin s → RealLTF n)
    (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) :
    (thSRealLTFToSeparableLowBits a b hi t g).eval u v =
      evalThSRealLTF t g (splitLowBits a b n hi u v) := by
  unfold thSRealLTFToSeparableLowBits
  rw [depth2MajToSeparableLowBits_eval, ← evalThSRealLTF_eq_depth2Maj]


/-- Single-key `±1` sign matrix obtained by splitting a 256-bit `secp256k1` x-coordinate
`x = u + 2^a · v` across `u : Fin (2^a)` and `v : Fin (2^b)` (with high bits `0`). -/
def secpSplitSignMatrix (a b : ℕ) : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ :=
  boolSignMatrix (fun u v => isValidSecpXBool (splitLowBits a b 256 0 u v))

private theorem isValidSecpXBool_zero : isValidSecpXBool (encodeNat 256 0) = false := by
  rw [← tt16LowVal_testBit_eq 0 (by decide)]; decide

private theorem isValidSecpXBool_one : isValidSecpXBool (encodeNat 256 1) = true := by
  rw [← tt16LowVal_testBit_eq 1 (by decide)]; decide

/-! ### 1.3 Exact Discrete Odd-Harmonic Trigonometric Nuclear-Norm Staircase Bound (`stairConst`) -/

noncomputable def stairConst (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))

private theorem sin_odd_angle_pos {m r : ℕ} (hr : r < m) :
    0 < Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity
  · have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hr' : (2 * (r : ℝ) + 1) < 2 * (m : ℝ) := by exact_mod_cast (show 2 * r + 1 < 2 * m by omega)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * m)]
    nlinarith [Real.pi_pos]

private theorem two_mul_cos_mul_sin (x y : ℝ) :
    2 * Real.cos x * Real.sin y = Real.sin (x + y) - Real.sin (x - y) := by
  rw [Real.sin_add, Real.sin_sub]; ring

private theorem sum_sin_odd_harmonic {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) :
    (∑ k ∈ Finset.range m,
      Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ))) =
    1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsin_pos := sin_odd_angle_pos hr
  set α : ℝ := (2 * (r : ℝ) + 1) * Real.pi / (m : ℝ)
  have hα2 : α / 2 = (2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) := by dsimp [α]; ring
  have htel : (∑ k ∈ Finset.range m,
      Real.sin (α * ((k : ℝ) + 1 / 2))) * (2 * Real.sin (α / 2)) = 2 := by
    rw [Finset.sum_mul]
    have hterm : ∀ k : ℕ,
        Real.sin (α * ((k : ℝ) + 1 / 2)) * (2 * Real.sin (α / 2)) =
        Real.cos (α * (k : ℝ)) - Real.cos (α * ((k + 1 : ℕ) : ℝ)) := fun k => by
      have h := Real.two_mul_sin_mul_sin (α * ((k : ℝ) + 1 / 2)) (α / 2)
      have h1 : α * ((k : ℝ) + 1 / 2) - α / 2 = α * (k : ℝ) := by ring
      have h2 : α * ((k : ℝ) + 1 / 2) + α / 2 = α * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h1, h2] at h; linarith
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun k : ℕ => Real.cos (α * (k : ℝ))) m]
    have hαm : α * (m : ℝ) = ((2 * r + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [α]; push_cast; field_simp [hm_pos.ne']
    rw [Nat.cast_zero, mul_zero, Real.cos_zero, hαm, Real.cos_nat_mul_pi]
    have hpow : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow]; norm_num
  have hsum_eq : (∑ k ∈ Finset.range m,
      Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ))) =
      ∑ k ∈ Finset.range m, Real.sin (α * ((k : ℝ) + 1 / 2)) := by
    refine Finset.sum_congr rfl fun k _ => by dsimp [α]; ring_nf
  rw [hsum_eq, ← hα2]
  have hne : Real.sin (α / 2) ≠ 0 := by rw [hα2]; exact hsin_pos.ne'
  rw [eq_div_iff hne]
  linarith

private theorem sum_cos_odd_harmonic {m : ℕ} (hm : 1 ≤ m) (q : ℤ) :
    (∑ r ∈ Finset.range m, Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (q : ℝ) / (m : ℝ))) =
      if (2 * (m : ℤ)) ∣ q then (m : ℝ)
      else if (2 * (m : ℤ)) ∣ (q - (m : ℤ)) then -(m : ℝ)
      else 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  split_ifs with h2m hm_odd
  · rcases h2m with ⟨t, rfl⟩
    have hterm : ∀ r : ℕ,
        Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (2 * (m : ℝ) * (t : ℝ)) / (m : ℝ)) = 1 := fun r => by
      have hang : (2 * (r : ℝ) + 1) * Real.pi * (2 * (m : ℝ) * (t : ℝ)) / (m : ℝ) =
          (((2 * (r : ℤ) + 1) * t : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hm_pos.ne']
      rw [hang]
      simpa using Real.cos_int_mul_two_pi ((2 * (r : ℤ) + 1) * t)
    push_cast
    simp [hterm]
  · rcases hm_odd with ⟨t, ht⟩
    have hq : q = (m : ℤ) + 2 * (m : ℤ) * t := by omega
    rw [hq]
    have hterm : ∀ r : ℕ,
        Real.cos ((2 * (r : ℝ) + 1) * Real.pi * ((m : ℝ) + 2 * (m : ℝ) * (t : ℝ)) / (m : ℝ)) = -1 := fun r => by
      have hang : (2 * (r : ℝ) + 1) * Real.pi * ((m : ℝ) + 2 * (m : ℝ) * (t : ℝ)) / (m : ℝ) =
          Real.pi + (((r : ℤ) + (2 * (r : ℤ) + 1) * t : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hm_pos.ne']; ring
      rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    push_cast
    simp [hterm]
  · have hndvd : ¬ ((m : ℤ) ∣ q) := by
      rintro ⟨k, rfl⟩
      rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact h2m ⟨t, by ring⟩
      · exact hm_odd ⟨t, by ring⟩
    set θ : ℝ := Real.pi * (q : ℝ) / (m : ℝ)
    have hsin_ne : Real.sin θ ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      have hq_eq : (q : ℝ) = ((m : ℤ) * k : ℤ) := by
        push_cast
        have h1 : (q : ℝ) * Real.pi = (k : ℝ) * (m : ℝ) * Real.pi := by
          dsimp [θ] at hk
          have := (div_eq_iff hm_pos.ne').mp hk.symm
          linarith
        have h2 := mul_right_cancel₀ Real.pi_pos.ne' h1
        linarith
      have hq_int : q = (m : ℤ) * k := by exact_mod_cast hq_eq
      exact hndvd ⟨k, hq_int⟩
    have h2sin_ne : 2 * Real.sin θ ≠ 0 := mul_ne_zero (by norm_num) hsin_ne
    have hmul : (∑ r ∈ Finset.range m, Real.cos ((2 * (r : ℝ) + 1) * θ)) * (2 * Real.sin θ) = 0 := by
      rw [Finset.sum_mul]
      have hterm : ∀ r : ℕ,
          Real.cos ((2 * (r : ℝ) + 1) * θ) * (2 * Real.sin θ) =
          Real.sin (2 * ((r + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (r : ℝ) * θ) := fun r => by
        have h := two_mul_cos_mul_sin ((2 * (r : ℝ) + 1) * θ) θ
        have h1 : (2 * (r : ℝ) + 1) * θ + θ = 2 * ((r + 1 : ℕ) : ℝ) * θ := by push_cast; ring
        have h2 : (2 * (r : ℝ) + 1) * θ - θ = 2 * (r : ℝ) * θ := by ring
        rw [h1, h2] at h; linarith
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun r : ℕ => Real.sin (2 * (r : ℝ) * θ)) m]
      have h2mθ : 2 * (m : ℝ) * θ = ((2 * q : ℤ) : ℝ) * Real.pi := by
        dsimp [θ]; push_cast; field_simp [hm_pos.ne']
      rw [h2mθ, Real.sin_int_mul_pi]; simp
    have hsum_eq : (∑ r ∈ Finset.range m,
        Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (q : ℝ) / (m : ℝ))) =
        ∑ r ∈ Finset.range m, Real.cos ((2 * (r : ℝ) + 1) * θ) := by
      refine Finset.sum_congr rfl fun r _ => by dsimp [θ]; ring_nf
    rw [hsum_eq]
    exact (mul_eq_zero.mp hmul).resolve_right h2sin_ne

private theorem int_mul_eq_zero_of_abs_lt {m a t : ℤ} (hm : 0 < m)
    (hlo : -m < a) (hhi : a < m) (h : a = m * t) : t = 0 := by
  by_contra ht
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have : t ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ t := by omega
    nlinarith

theorem oddHarmonic_step_eq {m : ℕ} (hm : 1 ≤ m) {d : ℤ}
    (hd_lo : -(m : ℤ) ≤ d) (hd_hi : d < (m : ℤ)) :
    (1 / (m : ℝ)) * ∑ r ∈ Finset.range m,
      Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d : ℝ) + 1 / 2) / (m : ℝ)) /
      Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) =
    if 0 ≤ d then 1 else -1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℤ) < 2 * (m : ℤ) := by omega
  have hnonneg : ∀ d₀ : ℕ, d₀ < m →
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m,
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ)) /
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) = 1 := by
    intro d₀ hd₀
    have hrew : (∑ r ∈ Finset.range m,
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ)) /
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) =
        ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range m,
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ)) *
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← Finset.sum_mul, sum_sin_odd_harmonic hm (Finset.mem_range.mp hr)]; ring
    rw [hrew]
    have hdouble : 2 * (∑ k ∈ Finset.range m, ∑ r ∈ Finset.range m,
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ)) *
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ))) =
        2 * (m : ℝ) := by
      rw [Finset.mul_sum]
      have hinner : ∀ k ∈ Finset.range m,
          2 * (∑ r ∈ Finset.range m,
            Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ)) *
            Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ))) =
          (if k = d₀ then (m : ℝ) else 0) + (if k = m - 1 - d₀ then (m : ℝ) else 0) := by
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        rw [Finset.mul_sum]
        have hp : ∀ r : ℕ,
            2 * (Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ)) *
              Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ))) =
            Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (((k : ℤ) - (d₀ : ℤ) : ℤ) : ℝ) / (m : ℝ)) -
            Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (((k : ℤ) + (d₀ : ℤ) + 1 : ℤ) : ℝ) / (m : ℝ)) := by
          intro r
          have h := Real.two_mul_sin_mul_sin
            ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ))
            ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ))
          have hsub : (2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ) -
              (2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ) =
              (2 * (r : ℝ) + 1) * Real.pi * (((k : ℤ) - (d₀ : ℤ) : ℤ) : ℝ) / (m : ℝ) := by
            push_cast; ring
          have hadd : (2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ) +
              (2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ) =
              (2 * (r : ℝ) + 1) * Real.pi * (((k : ℤ) + (d₀ : ℤ) + 1 : ℤ) : ℝ) / (m : ℝ) := by
            push_cast; ring
          rw [hsub, hadd] at h; linarith
        simp_rw [hp]
        rw [Finset.sum_sub_distrib, sum_cos_odd_harmonic hm, sum_cos_odd_harmonic hm]
        have h1_iff : (2 * (m : ℤ)) ∣ ((k : ℤ) - (d₀ : ℤ)) ↔ k = d₀ := by
          constructor
          · rintro ⟨t, ht⟩
            have ht0 := int_mul_eq_zero_of_abs_lt h2m_pos (by omega) (by omega) ht
            rw [ht0, mul_zero] at ht; omega
          · rintro rfl; simp
        have h1_no : ¬ ((2 * (m : ℤ)) ∣ ((k : ℤ) - (d₀ : ℤ) - (m : ℤ))) := by
          rintro ⟨t, ht⟩
          have ht0 := int_mul_eq_zero_of_abs_lt h2m_pos (by omega) (by omega) ht
          rw [ht0, mul_zero] at ht; omega
        have h2_no : ¬ ((2 * (m : ℤ)) ∣ ((k : ℤ) + (d₀ : ℤ) + 1)) := by
          rintro ⟨t, ht⟩
          have ht0 := int_mul_eq_zero_of_abs_lt h2m_pos (by omega) (by omega) ht
          rw [ht0, mul_zero] at ht; omega
        have h2_iff : (2 * (m : ℤ)) ∣ ((k : ℤ) + (d₀ : ℤ) + 1 - (m : ℤ)) ↔ k = m - 1 - d₀ := by
          constructor
          · rintro ⟨t, ht⟩
            have ht0 := int_mul_eq_zero_of_abs_lt h2m_pos (by omega) (by omega) ht
            rw [ht0, mul_zero] at ht; omega
          · intro hkeq
            have : (k : ℤ) + (d₀ : ℤ) + 1 - (m : ℤ) = 0 := by omega
            rw [this]; exact dvd_zero _
        simp only [h1_iff, h1_no, h2_no, h2_iff, ↓reduceIte]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have hs1 : (∑ k ∈ Finset.range m, if k = d₀ then (m : ℝ) else 0) = (m : ℝ) := by
        simp [Finset.mem_range.mpr hd₀]
      have hs2 : (∑ k ∈ Finset.range m, if k = m - 1 - d₀ then (m : ℝ) else 0) = (m : ℝ) := by
        have hlt : m - 1 - d₀ < m := by omega
        simp [Finset.mem_range.mpr hlt]
      rw [hs1, hs2]; ring
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hm_pos.ne', mul_one]
    linarith
  by_cases hd0 : 0 ≤ d
  · rw [ite_eq_left hd0]
    lift d to ℕ using hd0
    exact hnonneg d (by exact_mod_cast hd_hi)
  · rw [ite_eq_right hd0]
    have hd_neg : d < 0 := lt_of_not_ge hd0
    have hshift_nn : 0 ≤ d + (m : ℤ) := by omega
    lift (d + (m : ℤ)) to ℕ using hshift_nn with d' hd'
    have hd'_lt : d' < m := by omega
    have hd_eq : (d : ℝ) = (d' : ℝ) - (m : ℝ) := by
      have : d = (d' : ℤ) - (m : ℤ) := by omega
      exact_mod_cast this
    have hneg : (∑ r ∈ Finset.range m,
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d : ℝ) + 1 / 2) / (m : ℝ)) /
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) =
        -(∑ r ∈ Finset.range m,
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d' : ℝ) + 1 / 2) / (m : ℝ)) /
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hd_eq, ← neg_div]
      congr 1
      have hang : (2 * (r : ℝ) + 1) * Real.pi * ((d' : ℝ) - (m : ℝ) + 1 / 2) / (m : ℝ) =
          (2 * (r : ℝ) + 1) * Real.pi * ((d' : ℝ) + 1 / 2) / (m : ℝ) -
          ((2 * r + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; field_simp [hm_pos.ne']; ring
      rw [hang, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      have hpow : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hpow]; ring
    rw [hneg, mul_neg, hnonneg d' hd'_lt]

private theorem downward_closed_fin_iff' {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (hdown : ∀ i₁ i₂ : Fin N, i₁ ≤ i₂ → P i₂ → P i₁) (i : Fin N) :
    P i ↔ i.val < (Finset.univ.filter P).card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter P := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown j i (Finset.mem_Iic.mp hj) hi⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard; omega
  · intro hlt
    by_contra hnot
    have hsub : Finset.univ.filter P ⊆ Finset.Iio i := fun j hj => by
      rw [Finset.mem_Iio]
      by_contra hge
      exact hnot (hdown i j (not_lt.mp hge) (Finset.mem_filter.mp hj).2)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard; omega

private theorem sqrt_mul_add_sqrt_mul_le' {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    Real.sqrt (a₁ * b₁) + Real.sqrt (a₂ * b₂) ≤ Real.sqrt ((a₁ + a₂) * (b₁ + b₂)) := by
  have h1 : 0 ≤ a₁ * b₁ := mul_nonneg ha₁ hb₁
  have h2 : 0 ≤ a₂ * b₂ := mul_nonneg ha₂ hb₂
  have h3 : 0 ≤ (a₁ + a₂) * (b₁ + b₂) := mul_nonneg (add_nonneg ha₁ ha₂) (add_nonneg hb₁ hb₂)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt h3, add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
  have hcross : 2 * Real.sqrt (a₁ * b₁) * Real.sqrt (a₂ * b₂) ≤ a₁ * b₂ + a₂ * b₁ := by
    have hsq : 0 ≤ (Real.sqrt (a₁ * b₂) - Real.sqrt (a₂ * b₁)) ^ 2 := sq_nonneg _
    have hmul_eq : Real.sqrt (a₁ * b₁) * Real.sqrt (a₂ * b₂) =
        Real.sqrt (a₁ * b₂) * Real.sqrt (a₂ * b₁) := by
      rw [← Real.sqrt_mul h1, ← Real.sqrt_mul (mul_nonneg ha₁ hb₂)]
      congr 1; ring
    rw [sub_sq, Real.sq_sqrt (mul_nonneg ha₁ hb₂), Real.sq_sqrt (mul_nonneg ha₂ hb₁)] at hsq
    linarith
  linarith

theorem separableLTF_corr_le_trig {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) (g : SeparableLTF X Y) :
    |∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)| ≤
      stairConst (Fintype.card X) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  classical
  let N := Fintype.card X
  have hN_pos : 1 ≤ N := Fintype.card_pos
  let eX₀ : Fin N ≃ X := (Fintype.equivFin X).symm
  let eX : Fin N ≃ X := (Tuple.sort (g.a ∘ eX₀)).trans eX₀
  have ha_mono : Monotone (g.a ∘ eX) := Tuple.monotone_sort (g.a ∘ eX₀)
  let s : Y → ℕ := fun y =>
    (Finset.univ.filter fun i : Fin N => ¬ (g.θ ≤ g.a (eX i) + g.b y)).card
  have hs_le : ∀ y : Y, s y ≤ N := fun y =>
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hbool_eq : ∀ (i : Fin N) (y : Y),
      (boolSign (g.eval (eX i) y) : ℝ) =
        -(if 0 ≤ (i.val : ℤ) - (s y : ℤ) then (1 : ℝ) else -1) := by
    intro i y
    have hdown : ∀ i₁ i₂ : Fin N, i₁ ≤ i₂ →
        ¬ (g.θ ≤ g.a (eX i₂) + g.b y) → ¬ (g.θ ≤ g.a (eX i₁) + g.b y) := by
      intro i₁ i₂ h12 h2 h1
      have ha : g.a (eX i₁) ≤ g.a (eX i₂) := ha_mono h12
      exact h2 (by linarith)
    have hiff := downward_closed_fin_iff' (fun j : Fin N => ¬ (g.θ ≤ g.a (eX j) + g.b y)) hdown i
    unfold SeparableLTF.eval boolSign
    by_cases hcond : g.θ ≤ g.a (eX i) + g.b y
    · have hge : ¬ i.val < s y := fun hlt => hiff.mpr hlt hcond
      have hnn : 0 ≤ (i.val : ℤ) - (s y : ℤ) := by omega
      simp only [decide_eq_true hcond, hnn, ↓reduceIte]; norm_num
    · have hlt : i.val < s y := hiff.mp hcond
      have hneg : ¬ (0 ≤ (i.val : ℤ) - (s y : ℤ)) := by omega
      simp only [decide_eq_false hcond, hneg, Bool.false_eq_true, ↓reduceIte]; norm_num
  let A : Matrix (Fin N) Y ℝ := M.submatrix eX (Equiv.refl Y)
  have hAB : HasOpNormLe A B := hasOpNormLe_submatrix_equiv hB eX (Equiv.refl Y)
  have hsum_trig :
      (∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)) =
      -(1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
        (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))) *
        (∑ i : Fin N, ∑ y : Y,
          A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) := by
    rw [← eX.sum_comp]
    have hstep : ∀ i : Fin N, ∀ y : Y,
        M (eX i) y * (boolSign (g.eval (eX i) y) : ℝ) =
        -(1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
          (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))) *
          (A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) := by
      intro i y
      rw [hbool_eq i y]
      have hd_lo : -(N : ℤ) ≤ (i.val : ℤ) - (s y : ℤ) := by have := hs_le y; omega
      have hd_hi : (i.val : ℤ) - (s y : ℤ) < (N : ℤ) := by have := i.isLt; omega
      rw [← oddHarmonic_step_eq hN_pos hd_lo hd_hi]
      simp only [A, Matrix.submatrix_apply, Equiv.refl_apply]
      rw [mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    have hswap : ∀ i : Fin N,
        (∑ y : Y, ∑ r ∈ Finset.range N,
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
          (A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ)))) =
        ∑ r ∈ Finset.range N,
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
          (∑ y : Y, A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) := fun i => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    calc (∑ i : Fin N, ∑ y : Y, ∑ r ∈ Finset.range N,
            1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
            (A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
              ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))))
        = ∑ i : Fin N, ∑ r ∈ Finset.range N,
            1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
            (∑ y : Y, A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
              ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) :=
            Finset.sum_congr rfl fun i _ => hswap i
      _ = ∑ r ∈ Finset.range N, ∑ i : Fin N,
            1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
            (∑ y : Y, A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
              ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
  have hharm_le : ∀ r ∈ Finset.range N,
      |∑ i : Fin N, ∑ y : Y,
        A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
          ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))| ≤
      B * Real.sqrt ((N : ℝ) * (Fintype.card Y : ℝ)) := by
    intro r _
    set θ : ℝ := (2 * (r : ℝ) + 1) * Real.pi / (N : ℝ)
    let u₁ : Fin N → ℝ := fun i => Real.sin (θ * ((i.val : ℝ) + 1 / 2))
    let u₂ : Fin N → ℝ := fun i => Real.cos (θ * ((i.val : ℝ) + 1 / 2))
    let v₁ : Y → ℝ := fun y => Real.cos (θ * (s y : ℝ))
    let v₂ : Y → ℝ := fun y => Real.sin (θ * (s y : ℝ))
    have hsplit : (∑ i : Fin N, ∑ y : Y,
        A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
          ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) =
        (∑ i : Fin N, ∑ y : Y, A i y * u₁ i * v₁ y) -
        (∑ i : Fin N, ∑ y : Y, A i y * u₂ i * v₂ y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hang : (2 * (r : ℝ) + 1) * Real.pi *
          ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ) =
          θ * ((i.val : ℝ) + 1 / 2) - θ * (s y : ℝ) := by
        dsimp [θ]; push_cast; ring
      rw [hang, Real.sin_sub]
      dsimp [u₁, u₂, v₁, v₂]; ring
    rw [hsplit]
    have hb1 := bilinear_abs_le_of_hasOpNormLe hAB u₁ v₁
    have hb2 := bilinear_abs_le_of_hasOpNormLe hAB u₂ v₂
    have hu_sum : (∑ i : Fin N, u₁ i ^ 2) + (∑ i : Fin N, u₂ i ^ 2) = (N : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i : Fin N, u₁ i ^ 2 + u₂ i ^ 2 = 1 := fun i => Real.sin_sq_add_cos_sq _
      simp [this]
    have hv_sum : (∑ y : Y, v₁ y ^ 2) + (∑ y : Y, v₂ y ^ 2) = (Fintype.card Y : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ y : Y, v₁ y ^ 2 + v₂ y ^ 2 = 1 := fun y => Real.cos_sq_add_sin_sq _
      simp [this]
    have hcs := @sqrt_mul_add_sqrt_mul_le'
      (∑ i : Fin N, u₁ i ^ 2) (∑ i : Fin N, u₂ i ^ 2)
      (∑ y : Y, v₁ y ^ 2) (∑ y : Y, v₂ y ^ 2)
      (Finset.sum_nonneg fun i _ => sq_nonneg (u₁ i))
      (Finset.sum_nonneg fun i _ => sq_nonneg (u₂ i))
      (Finset.sum_nonneg fun y _ => sq_nonneg (v₁ y))
      (Finset.sum_nonneg fun y _ => sq_nonneg (v₂ y))
    rw [hu_sum, hv_sum] at hcs
    have hsq1 : Real.sqrt (∑ i : Fin N, u₁ i ^ 2) * Real.sqrt (∑ y : Y, v₁ y ^ 2) =
        Real.sqrt ((∑ i : Fin N, u₁ i ^ 2) * (∑ y : Y, v₁ y ^ 2)) :=
      (Real.sqrt_mul (Finset.sum_nonneg fun (i : Fin N) _ => sq_nonneg (u₁ i)) _).symm
    have hsq2 : Real.sqrt (∑ i : Fin N, u₂ i ^ 2) * Real.sqrt (∑ y : Y, v₂ y ^ 2) =
        Real.sqrt ((∑ i : Fin N, u₂ i ^ 2) * (∑ y : Y, v₂ y ^ 2)) :=
      (Real.sqrt_mul (Finset.sum_nonneg fun (i : Fin N) _ => sq_nonneg (u₂ i)) _).symm
    calc |(∑ i : Fin N, ∑ y : Y, A i y * u₁ i * v₁ y) - (∑ i : Fin N, ∑ y : Y, A i y * u₂ i * v₂ y)|
        ≤ |∑ i : Fin N, ∑ y : Y, A i y * u₁ i * v₁ y| + |∑ i : Fin N, ∑ y : Y, A i y * u₂ i * v₂ y| :=
          abs_sub _ _
      _ ≤ B * (Real.sqrt (∑ i : Fin N, u₁ i ^ 2) * Real.sqrt (∑ y : Y, v₁ y ^ 2) +
              Real.sqrt (∑ i : Fin N, u₂ i ^ 2) * Real.sqrt (∑ y : Y, v₂ y ^ 2)) := by
          linarith
      _ = B * (Real.sqrt ((∑ i : Fin N, u₁ i ^ 2) * (∑ y : Y, v₁ y ^ 2)) +
              Real.sqrt ((∑ i : Fin N, u₂ i ^ 2) * (∑ y : Y, v₂ y ^ 2))) := by
          rw [hsq1, hsq2]
      _ ≤ B * Real.sqrt ((N : ℝ) * (Fintype.card Y : ℝ)) :=
          mul_le_mul_of_nonneg_left hcs hB.1
  rw [hsum_trig, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
  calc (1 / (N : ℝ)) * |∑ r ∈ Finset.range N,
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
          (∑ i : Fin N, ∑ y : Y, A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ)))|
      ≤ (1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
          |1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
          (∑ i : Fin N, ∑ y : Y, A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ)))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
          (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))) *
          (B * Real.sqrt ((N : ℝ) * (Fintype.card Y : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (by positivity)
        have hsp : 0 < 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) :=
          one_div_pos.mpr (sin_odd_angle_pos (Finset.mem_range.mp hr))
        rw [abs_mul, abs_of_pos hsp]
        exact mul_le_mul_of_nonneg_left (hharm_le r hr) hsp.le
    _ = stairConst N * B * Real.sqrt ((N : ℝ) * (Fintype.card Y : ℝ)) := by
        rw [← Finset.sum_mul]; unfold stairConst; ring

theorem separableLTF_corr_le_trig_right {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) (g : SeparableLTF X Y) :
    |∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)| ≤
      stairConst (Fintype.card Y) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  let gT : SeparableLTF Y X := ⟨g.b, g.a, g.θ⟩
  have hge : ∀ x y, gT.eval y x = g.eval x y := fun x y => by
    classical
    unfold SeparableLTF.eval gT
    simp [add_comm]
  have hswap : (∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)) =
      ∑ y : Y, ∑ x : X, Mᵀ y x * (boolSign (gT.eval y x) : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
      simp [Matrix.transpose_apply, hge]
  rw [hswap]
  have h := separableLTF_corr_le_trig (hasOpNormLe_transpose hB) gT
  simpa [mul_comm (Fintype.card Y : ℝ) (Fintype.card X : ℝ)] using h

theorem thrOfLTF_weightSum_lower_trig {s : ℕ} {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (C : ThrOfLTF s X Y) (f : X → Y → Bool) (B : ℝ)
    (hB : HasOpNormLe (boolSignMatrix f) B)
    (hC : ∀ x y, C.eval x y = f x y)
    (htrue : ∃ x₁ y₁, f x₁ y₁ = true)
    (hfalse : ∃ x₀ y₀, f x₀ y₀ = false) :
    (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤
      ((C.weightSum : ℝ) - 1) * |∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)| +
      (C.weightSum : ℝ) * stairConst (Fintype.card X) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  let c₀ : ℤ := (∑ i : Fin s, C.weights i) - 2 * C.threshold + 1
  have hlin : ∀ x y,
      (c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ) =
      ((2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
        (2 * C.threshold - 1) : ℤ) : ℝ) := by
    intro x y
    have hint : c₀ - ∑ i : Fin s, C.weights i * boolSign ((C.gates i).eval x y) =
        2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1) := by
      have hterm : (∑ i : Fin s, C.weights i) -
          ∑ i : Fin s, C.weights i * boolSign ((C.gates i).eval x y) =
          2 * ∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0 := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases (C.gates i).eval x y
        · simp [boolSign]
        · simp [boolSign]; ring
      dsimp only [c₀]; omega
    exact_mod_cast hint
  have hsign_ge : ∀ x y,
      (1 : ℝ) ≤ -(boolSign (f x y) : ℝ) *
        ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) := by
    intro x y
    rw [hlin x y]
    have hev := hC x y
    unfold ThrOfLTF.eval at hev
    cases hf : f x y with
    | true =>
      rw [hf] at hev
      have hge := of_decide_eq_true hev
      have h1 : (1 : ℤ) ≤ 2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1) := by omega
      simp only [boolSign, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_neg, one_mul]
      exact_mod_cast h1
    | false =>
      rw [hf] at hev
      have hlt := of_decide_eq_false hev
      have h1 : (1 : ℤ) ≤ -(2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1)) := by omega
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Int.cast_one, neg_mul, one_mul]
      exact_mod_cast h1
  have hW_abs : (∑ i : Fin s, |(C.weights i : ℝ)|) = (C.weightSum : ℝ) := by
    unfold ThrOfLTF.weightSum; push_cast
    refine Finset.sum_congr rfl fun i _ => by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hc0_le : |(c₀ : ℝ)| ≤ (C.weightSum : ℝ) - 1 := by
    have hsum_le : ∀ x y,
        |∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)| ≤
          (C.weightSum : ℝ) := fun x y => by
      calc |∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)|
          ≤ ∑ i : Fin s, |(C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin s, |(C.weights i : ℝ)| := Finset.sum_congr rfl fun i _ => by
            rw [abs_mul]; cases (C.gates i).eval x y <;> simp [boolSign]
        _ = (C.weightSum : ℝ) := hW_abs
    rcases htrue with ⟨x₁, y₁, hf₁⟩
    rcases hfalse with ⟨x₀, y₀, hf₀⟩
    have h1 := hsign_ge x₁ y₁; rw [hf₁] at h1
    have h0 := hsign_ge x₀ y₀; rw [hf₀] at h0
    have hbs1 : (boolSign true : ℝ) = -1 := by simp [boolSign]
    have hbs0 : (boolSign false : ℝ) = 1 := by simp [boolSign]
    rw [hbs1] at h1; rw [hbs0] at h0
    have hb1 := abs_le.mp (hsum_le x₁ y₁)
    have hb0 := abs_le.mp (hsum_le x₀ y₀)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)
      = ∑ _x : X, ∑ _y : Y, (1 : ℝ) := by simp [Finset.sum_const]
    _ ≤ ∑ x : X, ∑ y : Y, -(boolSign (f x y) : ℝ) *
          ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hsign_ge x y
    _ = -(c₀ : ℝ) * (∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)) +
        ∑ i : Fin s, (C.weights i : ℝ) *
          (∑ x : X, ∑ y : Y, boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ)) := by
        have hstep : ∀ x : X,
            (∑ y : Y, -(boolSign (f x y) : ℝ) *
              ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ))) =
            (-(c₀ : ℝ) * ∑ y : Y, (boolSign (f x y) : ℝ)) +
              ∑ i : Fin s, (C.weights i : ℝ) *
                ∑ y : Y, boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ) := fun x => by
          have hexp : ∀ y : Y,
              -(boolSign (f x y) : ℝ) *
                ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) =
              (-(c₀ : ℝ) * (boolSign (f x y) : ℝ)) +
                ∑ i : Fin s, (C.weights i : ℝ) *
                  (boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ)) := fun y => by
            rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun i _ => by simp [boolSignMatrix]; ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    _ ≤ |(c₀ : ℝ)| * |∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)| +
        ∑ i : Fin s, |(C.weights i : ℝ)| *
          |∑ x : X, ∑ y : Y, boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ)| := by
        refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
        · exact (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg])
        · exact (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ ((C.weightSum : ℝ) - 1) * |∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)| +
        (C.weightSum : ℝ) * stairConst (Fintype.card X) * B *
          Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hc0_le (abs_nonneg _)) ?_
        calc (∑ i : Fin s, |(C.weights i : ℝ)| *
                |∑ x : X, ∑ y : Y, boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ)|)
            ≤ ∑ i : Fin s, |(C.weights i : ℝ)| *
                (stairConst (Fintype.card X) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (separableLTF_corr_le_trig hB (C.gates i)) (abs_nonneg _)
          _ = (C.weightSum : ℝ) * stairConst (Fintype.card X) * B *
                Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
              rw [← Finset.sum_mul, hW_abs]; ring

theorem thrOfLTF_weightSum_lower_trig_opNorm {s : ℕ} {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (C : ThrOfLTF s X Y) (f : X → Y → Bool) (B : ℝ)
    (hB : HasOpNormLe (boolSignMatrix f) B)
    (hC : ∀ x y, C.eval x y = f x y)
    (htrue : ∃ x₁ y₁, f x₁ y₁ = true)
    (hfalse : ∃ x₀ y₀, f x₀ y₀ = false) :
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      (C.weightSum : ℝ) * (stairConst (Fintype.card X) + 1) * B := by
  have h1 := thrOfLTF_weightSum_lower_trig C f B hB hC htrue hfalse
  have hfull : |∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)| ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    simpa [boolSignMatrix] using rect_sum_abs_le_of_hasOpNormLe hB Finset.univ Finset.univ
  have hW_ge : (1 : ℝ) ≤ (C.weightSum : ℝ) := by
    by_contra hlt
    have hW0 : C.weightSum = 0 := by
      have : (C.weightSum : ℝ) < 1 := not_le.mp hlt
      have : C.weightSum < 1 := by exact_mod_cast this
      omega
    have hzero : ∀ i : Fin s, C.weights i = 0 := fun i => by
      have hle : (C.weights i).natAbs ≤ C.weightSum :=
        Finset.single_le_sum (f := fun j => (C.weights j).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    rcases htrue with ⟨x₁, y₁, hf₁⟩
    rcases hfalse with ⟨x₀, y₀, hf₀⟩
    have e1 := hC x₁ y₁; have e0 := hC x₀ y₀
    simp only [ThrOfLTF.eval, hzero, ite_self, Finset.sum_const_zero] at e1 e0
    rw [hf₁] at e1; rw [hf₀] at e0
    exact absurd (e1.symm.trans e0) (by decide)
  have hterm1 : ((C.weightSum : ℝ) - 1) * |∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)| ≤
      (C.weightSum : ℝ) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
    calc ((C.weightSum : ℝ) - 1) * |∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)|
        ≤ ((C.weightSum : ℝ) - 1) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
          mul_le_mul_of_nonneg_left hfull (by linarith)
      _ ≤ (C.weightSum : ℝ) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hB.1 (Real.sqrt_nonneg _))
  rcases htrue with ⟨x₁, y₁, _⟩
  have hXYpos : 0 < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x₁⟩))
            (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨y₁⟩))
  have hsqrt_pos : 0 < Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
    Real.sqrt_pos.mpr hXYpos
  have hmul : Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      ((C.weightSum : ℝ) * (stairConst (Fintype.card X) + 1) * B) *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    rw [Real.mul_self_sqrt hXYpos.le]; linarith
  exact le_of_mul_le_mul_right hmul hsqrt_pos

theorem thrOfLTF_weightSum_lower_trig_opNorm_right {s : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty Y]
    (C : ThrOfLTF s X Y) (f : X → Y → Bool) (B : ℝ)
    (hB : HasOpNormLe (boolSignMatrix f) B)
    (hC : ∀ x y, C.eval x y = f x y)
    (htrue : ∃ x₁ y₁, f x₁ y₁ = true)
    (hfalse : ∃ x₀ y₀, f x₀ y₀ = false) :
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      (C.weightSum : ℝ) * (stairConst (Fintype.card Y) + 1) * B := by
  let CT : ThrOfLTF s Y X :=
    { gates := fun j => ⟨(C.gates j).b, (C.gates j).a, (C.gates j).θ⟩
      weights := C.weights
      threshold := C.threshold }
  have hCT : ∀ y x, CT.eval y x = f x y := fun y x => by
    classical
    rw [← hC x y]
    unfold ThrOfLTF.eval SeparableLTF.eval CT
    refine decide_eq_decide.mpr (iff_of_eq (congrArg (C.threshold ≤ ·) ?_))
    refine Finset.sum_congr rfl fun j _ => by simp [add_comm]
  have hBT : HasOpNormLe (boolSignMatrix fun y x => f x y) B := by
    have heq : boolSignMatrix (fun y x => f x y) = (boolSignMatrix f)ᵀ := by
      ext y x; simp [boolSignMatrix]
    rw [heq]; exact hasOpNormLe_transpose hB
  rcases htrue with ⟨x₁, y₁, hf₁⟩
  rcases hfalse with ⟨x₀, y₀, hf₀⟩
  have h := thrOfLTF_weightSum_lower_trig_opNorm CT (fun y x => f x y) B hBT hCT
    ⟨y₁, x₁, hf₁⟩ ⟨y₀, x₀, hf₀⟩
  simpa [CT, ThrOfLTF.weightSum, mul_comm (Fintype.card Y : ℝ) (Fintype.card X : ℝ)] using h

/-! ### 1.4 Elementary Closed-Form & Concrete Upper Bounds on `stairConst` -/

private theorem inv_sin_le_inv_add_two_sevenths {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ Real.pi / 2) :
    1 / Real.sin x ≤ 1 / x + (2 / 7 : ℝ) * x := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_lt : x < 1.58 := by linarith
  have hx2 : x ^ 2 < 2.5 := by nlinarith
  have hsub_pos : 0 < x - x ^ 3 / 6 := by
    have : x - x ^ 3 / 6 = x * (1 - x ^ 2 / 6) := by ring
    rw [this]; nlinarith
  have hsin_gt : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hx0
  have h1 : 1 / Real.sin x ≤ 1 / (x - x ^ 3 / 6) :=
    one_div_le_one_div_of_le hsub_pos hsin_gt.le
  refine h1.trans ?_
  have h6x : (7 / 2 : ℝ) ≤ 6 - x ^ 2 := by linarith
  have h6x_pos : 0 < 6 - x ^ 2 := by linarith
  have hrew : 1 / (x - x ^ 3 / 6) = 1 / x + x / (6 - x ^ 2) := by
    field_simp [hx0.ne', hsub_pos.ne', h6x_pos.ne']; ring
  rw [hrew]
  have h2 : x / (6 - x ^ 2) ≤ (2 / 7 : ℝ) * x := by
    rw [div_le_iff₀ h6x_pos]; nlinarith
  linarith

private theorem two_div_odd_le_log_ratio (r : ℕ) (hr : 1 ≤ r) :
    2 / (2 * (r : ℝ) + 1) ≤ Real.log ((r : ℝ) + 1) - Real.log (r : ℝ) := by
  have hmono : MonotoneOn (fun t : ℝ => Real.log (1 + t) - Real.log (1 - t) - 2 * t) (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t ht
      have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
      have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
      exact (((continuousAt_const.add continuousAt_id).log ht1).sub
        ((continuousAt_const.sub continuousAt_id).log ht2)).sub
        (continuousAt_const.mul continuousAt_id) |>.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
      have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
      exact ((((differentiableAt_const 1).add differentiableAt_id).log ht1).sub
        (((differentiableAt_const 1).sub differentiableAt_id).log ht2)).sub
        ((differentiableAt_const 2).mul differentiableAt_id) |>.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have ht1 : 0 < 1 + t := by linarith [ht.1]
      have ht2 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log ht1.ne'
      have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa [neg_div] using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log ht2.ne'
      have hd3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have htot : HasDerivAt (fun s : ℝ => Real.log (1 + s) - Real.log (1 - s) - 2 * s)
          (1 / (1 + t) - -1 / (1 - t) - 2) t := (hd1.sub hd2).sub hd3
      rw [htot.deriv]
      have hval : 1 / (1 + t) - -1 / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
        field_simp [ht1.ne', ht2.ne']; ring
      rw [hval]
      positivity
  set t : ℝ := 1 / (2 * (r : ℝ) + 1)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    dsimp [t]; rw [div_lt_one (by linarith)]; linarith
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ht_mem ht_mem.1
  simp only [add_zero, sub_zero, Real.log_one, mul_zero] at hge
  have hrat : (1 + t) / (1 - t) = ((r : ℝ) + 1) / (r : ℝ) := by
    dsimp [t]; field_simp [show (2 * (r : ℝ) + 1) ≠ 0 by linarith, hr_pos.ne']; ring
  have h1pt : 0 < 1 + t := by linarith [ht_mem.1]
  have h1mt : 0 < 1 - t := by linarith [ht_mem.2]
  have hlog_eq : Real.log (1 + t) - Real.log (1 - t) = Real.log ((r : ℝ) + 1) - Real.log (r : ℝ) := by
    rw [← Real.log_div h1pt.ne' h1mt.ne', hrat, Real.log_div (by linarith) hr_pos.ne']
  rw [hlog_eq] at hge
  have h2t : 2 * t = 2 / (2 * (r : ℝ) + 1) := by dsimp [t]; ring
  linarith

private theorem sum_inv_odd_le_log (a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) :
    (∑ r ∈ Finset.Ico a k, 1 / (2 * (r : ℝ) + 1)) ≤
      (1 / 2 : ℝ) * (Real.log (k : ℝ) - Real.log (a : ℝ)) := by
  have h1 : 2 * ∑ r ∈ Finset.Ico a k, 1 / (2 * (r : ℝ) + 1) ≤
      ∑ r ∈ Finset.Ico a k, (Real.log (((r + 1 : ℕ) : ℝ)) - Real.log (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hra : a ≤ r := (Finset.mem_Ico.mp hr).1
    have h := two_div_odd_le_log_ratio r (ha.trans hra)
    have hrew : 2 * (1 / (2 * (r : ℝ) + 1)) = 2 / (2 * (r : ℝ) + 1) := by ring
    push_cast; linarith
  have htel : (∑ r ∈ Finset.Ico a k, (Real.log (((r + 1 : ℕ) : ℝ)) - Real.log (r : ℝ))) =
      Real.log (k : ℝ) - Real.log (a : ℝ) := by
    simpa using Finset.sum_Ico_sub (fun r : ℕ => Real.log (r : ℝ)) hak
  linarith

private theorem sum_odd_eq_sq (k : ℕ) :
    (∑ r ∈ Finset.range k, (2 * (r : ℝ) + 1)) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem stairConst_two_mul_le (a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) :
    stairConst (2 * k) ≤
      (4 / Real.pi) * ((∑ r ∈ Finset.range a, 1 / (2 * (r : ℝ) + 1)) +
        (1 / 2 : ℝ) * (Real.log (k : ℝ) - Real.log (a : ℝ))) + Real.pi / 14 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsym : (∑ r ∈ Finset.range (2 * k),
      1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 * k : ℕ) : ℝ)))) =
      2 * ∑ r ∈ Finset.range k,
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))) := by
    have h2kR : 2 * ((2 * k : ℕ) : ℝ) = 4 * (k : ℝ) := by push_cast; ring
    simp_rw [h2kR]
    rw [show 2 * k = k + k by omega, Finset.sum_range_add,
        two_mul (∑ r ∈ Finset.range k, 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))))]
    congr 1
    rw [← Finset.sum_range_reflect (fun r : ℕ => 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) k]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r < k := Finset.mem_range.mp hr
    congr 1
    have hsub : ((k - 1 - r : ℕ) : ℝ) = (k : ℝ) - 1 - (r : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hang : (2 * ((k + r : ℕ) : ℝ) + 1) * Real.pi / (4 * (k : ℝ)) =
        Real.pi - (2 * ((k - 1 - r : ℕ) : ℝ) + 1) * Real.pi / (4 * (k : ℝ)) := by
      rw [hsub]; push_cast; field_simp [hk_pos.ne']; ring
    rw [hang, Real.sin_pi_sub]
  unfold stairConst
  rw [hsym]
  have hpref : (1 / ((2 * k : ℕ) : ℝ)) * (2 * ∑ r ∈ Finset.range k,
      1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) =
      (1 / (k : ℝ)) * ∑ r ∈ Finset.range k,
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))) := by
    set S := ∑ r ∈ Finset.range k, 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))
    push_cast; field_simp [hk_pos.ne']
  rw [hpref]
  have hpoint : ∑ r ∈ Finset.range k,
      1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))) ≤
      ∑ r ∈ Finset.range k,
        (4 * (k : ℝ) / ((2 * (r : ℝ) + 1) * Real.pi) +
          (2 / 7 : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hrk : r < k := Finset.mem_range.mp hr
    have hx0 : 0 < (2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)) := by positivity
    have hxpi : (2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2r : (2 * (r : ℝ) + 1) ≤ 2 * (k : ℝ) := by exact_mod_cast (show 2 * r + 1 ≤ 2 * k by omega)
      nlinarith [Real.pi_pos]
    have h := inv_sin_le_inv_add_two_sevenths hx0 hxpi
    have hinv : 1 / ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))) =
        4 * (k : ℝ) / ((2 * (r : ℝ) + 1) * Real.pi) := by
      field_simp [hk_pos.ne', Real.pi_pos.ne']
    rwa [hinv] at h
  have hsplit_sum : (∑ r ∈ Finset.range k, 1 / (2 * (r : ℝ) + 1)) =
      (∑ r ∈ Finset.range a, 1 / (2 * (r : ℝ) + 1)) +
      (∑ r ∈ Finset.Ico a k, 1 / (2 * (r : ℝ) + 1)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hak]
  have hcalc : (1 / (k : ℝ)) * ∑ r ∈ Finset.range k,
        (4 * (k : ℝ) / ((2 * (r : ℝ) + 1) * Real.pi) +
          (2 / 7 : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) =
      (4 / Real.pi) * (∑ r ∈ Finset.range k, 1 / (2 * (r : ℝ) + 1)) + Real.pi / 14 := by
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by field_simp [hk_pos.ne', Real.pi_pos.ne']
    · have h2 : (∑ r ∈ Finset.range k,
          (2 / 7 : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) =
          ((2 / 7 : ℝ) * (Real.pi / (4 * (k : ℝ)))) * ∑ r ∈ Finset.range k, (2 * (r : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [h2, sum_odd_eq_sq k]; field_simp [hk_pos.ne']; ring
  have hle1 : (1 / (k : ℝ)) * ∑ r ∈ Finset.range k,
      1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))) ≤
      (4 / Real.pi) * (∑ r ∈ Finset.range k, 1 / (2 * (r : ℝ) + 1)) + Real.pi / 14 := by
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left hpoint (by positivity)
  refine hle1.trans ?_
  rw [hsplit_sum]
  have hlog := sum_inv_odd_le_log a k ha hak
  have h4pi : 0 ≤ 4 / Real.pi := by positivity
  nlinarith

theorem stairConst_512_le : stairConst 512 ≤ 5007 / 1000 := by
  have h := stairConst_two_mul_le 4 256 (by decide) (by decide)
  have hsum4 : (∑ r ∈ Finset.range 4, 1 / (2 * (r : ℝ) + 1)) = 176 / 105 := by
    simp [Finset.sum_range_succ]; norm_num
  have hlog : Real.log ((256 : ℕ) : ℝ) - Real.log ((4 : ℕ) : ℝ) = 6 * Real.log 2 := by
    have h256 : ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h256, h4, Real.log_pow, Real.log_pow]; ring
  rw [show 2 * 256 = 512 by decide, hsum4, hlog] at h
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4pi : 4 / Real.pi ≤ 4 / 3.1415 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
  have hinner_nn : 0 ≤ (176 / 105 : ℝ) + (1 / 2 : ℝ) * (6 * Real.log 2) := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hinner_le : (176 / 105 : ℝ) + (1 / 2 : ℝ) * (6 * Real.log 2) ≤
      (176 / 105 : ℝ) + 3 * 0.6931471808 := by linarith
  have hprod := mul_le_mul h4pi hinner_le hinner_nn (by norm_num)
  calc stairConst 512
      ≤ (4 / Real.pi) * ((176 / 105 : ℝ) + (1 / 2 : ℝ) * (6 * Real.log 2)) + Real.pi / 14 := h
    _ ≤ (4 / 3.1415 : ℝ) * ((176 / 105 : ℝ) + 3 * 0.6931471808) + 3.1416 / 14 := by linarith
    _ ≤ 5007 / 1000 := by norm_num

theorem stairConst_two_pow_le (k : ℕ) (hk : 1 ≤ k) :
    stairConst (2 ^ k) ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((k - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14 := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [hpow]
  have h := stairConst_two_mul_le 1 (2 ^ (k - 1)) le_rfl (Nat.one_le_two_pow)
  have hsum1 : (∑ r ∈ Finset.range 1, 1 / (2 * (r : ℝ) + 1)) = 1 := by simp
  have hlog : Real.log ((2 ^ (k - 1) : ℕ) : ℝ) - Real.log ((1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_pow, Real.log_one, sub_zero]
  rw [hsum1, hlog] at h
  linarith

theorem stairConst_2pow55_le : stairConst (2 ^ 55) ≤ 26 := by
  have h := stairConst_two_pow_le 55 (by decide)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4pi : 4 / Real.pi ≤ 4 / 3.1415 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
  have hnn : 0 ≤ (1 : ℝ) + (1 / 2 : ℝ) * ((55 - 1 : ℕ) : ℝ) * Real.log 2 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hle : (1 : ℝ) + (1 / 2 : ℝ) * ((55 - 1 : ℕ) : ℝ) * Real.log 2 ≤ 1 + 27 * 0.6931471808 := by
    have : ((55 - 1 : ℕ) : ℝ) = 54 := by norm_num
    rw [this]; linarith
  have hprod := mul_le_mul h4pi hle hnn (by norm_num)
  calc stairConst (2 ^ 55)
      ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((55 - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14 := h
    _ ≤ (4 / 3.1415 : ℝ) * (1 + 27 * 0.6931471808) + 3.1416 / 14 := by linarith
    _ ≤ 26 := by norm_num

theorem stairConst_2pow128_le : stairConst (2 ^ 128) ≤ 58 := by
  have h := stairConst_two_pow_le 128 (by decide)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4pi : 4 / Real.pi ≤ 4 / 3.1415 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
  have hnn : 0 ≤ (1 : ℝ) + (1 / 2 : ℝ) * ((128 - 1 : ℕ) : ℝ) * Real.log 2 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hle : (1 : ℝ) + (1 / 2 : ℝ) * ((128 - 1 : ℕ) : ℝ) * Real.log 2 ≤ 1 + 63.5 * 0.6931471808 := by
    have : ((128 - 1 : ℕ) : ℝ) = 127 := by norm_num
    rw [this]; linarith
  have hprod := mul_le_mul h4pi hle hnn (by norm_num)
  calc stairConst (2 ^ 128)
      ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((128 - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14 := h
    _ ≤ (4 / 3.1415 : ℝ) * (1 + 63.5 * 0.6931471808) + 3.1416 / 14 := by linarith
    _ ≤ 58 := by norm_num


/-! ## Section 2: Kernel-Certified `Low20` (`512 × 2048`) Spectral Operator Norm & Unconditional Zero-Weight-Restriction Single-Key `secp256k1` Floors -/

/-! ### Part 2A: Elementary Symmetric Diagonal Dominance & Cholesky Spectral Bound -/

theorem symmetric_diagDom_quadForm_nonneg {N : ℕ} (R : Fin N → Fin N → ℝ)
    (hSym : ∀ i j, R i j = R j i)
    (hDom : ∀ i, ∑ j : Fin N, |R i j| ≤ 2 * R i i)
    (x : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, R i j * x i * x j := by
  have hdiag_nn : ∀ i, 0 ≤ R i i := fun i => by
    have h0 : 0 ≤ ∑ j : Fin N, |R i j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [hDom i]
  have hoff_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      (if i = j then (0 : ℝ) else R i j * x i * x j + |R i j| * (x i ^ 2 + x j ^ 2) / 2) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact le_rfl
    · have h1 : -(|R i j| * |x i| * |x j|) ≤ R i j * x i * x j := by
        have := neg_abs_le (R i j * x i * x j)
        rwa [abs_mul, abs_mul] at this
      have h2 : 2 * (|x i| * |x j|) ≤ x i ^ 2 + x j ^ 2 := by
        have : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (x i), sq_abs (x j)]
      nlinarith [abs_nonneg (R i j)]
  have hsym_abs : (∑ i : Fin N, ∑ j : Fin N, |R i j| * (x i ^ 2 + x j ^ 2) / 2) =
      ∑ i : Fin N, (∑ j : Fin N, |R i j|) * x i ^ 2 := by
    have hsplit : (∑ i : Fin N, ∑ j : Fin N, |R i j| * (x i ^ 2 + x j ^ 2) / 2) =
        (∑ i : Fin N, ∑ j : Fin N, |R i j| * x i ^ 2 / 2) +
        (∑ i : Fin N, ∑ j : Fin N, |R i j| * x j ^ 2 / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ i : Fin N, ∑ j : Fin N, |R i j| * x j ^ 2 / 2) =
        ∑ i : Fin N, ∑ j : Fin N, |R i j| * x i ^ 2 / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hSym j i]
    rw [hsplit, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hdiag_split1 : (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else R i j * x i * x j) =
      (∑ i : Fin N, ∑ j : Fin N, R i j * x i * x j) - ∑ i : Fin N, R i i * x i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (∑ j : Fin N, R i j * x i * x j) =
        (∑ j : Fin N, if i = j then (0 : ℝ) else R i j * x i * x j) + R i i * x i ^ 2 := by
      have hite : ∀ j : Fin N, R i j * x i * x j =
          (if i = j then (0 : ℝ) else R i j * x i * x j) + (if j = i then R i i * x i ^ 2 else 0) := by
        intro j; by_cases hij : i = j
        · subst hij; simp [sq]; ring
        · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
      rw [Finset.sum_congr rfl fun j _ => hite j, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hdiag_split2 : (∑ i : Fin N, ∑ j : Fin N,
      if i = j then (0 : ℝ) else |R i j| * (x i ^ 2 + x j ^ 2) / 2) =
      (∑ i : Fin N, (∑ j : Fin N, |R i j|) * x i ^ 2) - ∑ i : Fin N, R i i * x i ^ 2 := by
    rw [← hsym_abs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (∑ j : Fin N, |R i j| * (x i ^ 2 + x j ^ 2) / 2) =
        (∑ j : Fin N, if i = j then (0 : ℝ) else |R i j| * (x i ^ 2 + x j ^ 2) / 2) +
          R i i * x i ^ 2 := by
      have hite : ∀ j : Fin N, |R i j| * (x i ^ 2 + x j ^ 2) / 2 =
          (if i = j then (0 : ℝ) else |R i j| * (x i ^ 2 + x j ^ 2) / 2) +
          (if j = i then R i i * x i ^ 2 else 0) := by
        intro j; by_cases hij : i = j
        · subst hij; simp [abs_of_nonneg (hdiag_nn i)]; ring
        · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
      rw [Finset.sum_congr rfl fun j _ => hite j, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hcomb : (∑ i : Fin N, ∑ j : Fin N,
      if i = j then (0 : ℝ) else R i j * x i * x j + |R i j| * (x i ^ 2 + x j ^ 2) / 2) =
      (∑ i : Fin N, ∑ j : Fin N, R i j * x i * x j) -
      ∑ i : Fin N, (2 * R i i - ∑ j : Fin N, |R i j|) * x i ^ 2 := by
    have hadd : (∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ) else R i j * x i * x j + |R i j| * (x i ^ 2 + x j ^ 2) / 2) =
        (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else R i j * x i * x j) +
        (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else |R i j| * (x i ^ 2 + x j ^ 2) / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hadd, hdiag_split1, hdiag_split2]
    have hrearr : (∑ i : Fin N, (2 * R i i - ∑ j : Fin N, |R i j|) * x i ^ 2) =
        2 * (∑ i : Fin N, R i i * x i ^ 2) - ∑ i : Fin N, (∑ j : Fin N, |R i j|) * x i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hmargin_nn : 0 ≤ ∑ i : Fin N, (2 * R i i - ∑ j : Fin N, |R i j|) * x i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hDom i]) (sq_nonneg _)
  linarith

theorem hasOpNormLe_of_cholesky_diagDom {N Mcol : ℕ}
    (M : Matrix (Fin N) (Fin Mcol) ℝ) (L : Fin N → Fin N → ℝ)
    (B K : ℝ) (hB0 : 0 ≤ B) (hK0 : 0 < K)
    (hDom : ∀ i : Fin N,
      let R : Fin N → Fin N → ℝ := fun a b =>
        (if a = b then (K * B) ^ 2 else 0) -
        K ^ 2 * (∑ c : Fin Mcol, M a c * M b c) -
        (∑ k : Fin N, L a k * L b k)
      ∑ j : Fin N, |R i j| ≤ 2 * R i i) :
    HasOpNormLe M B := by
  let R : Fin N → Fin N → ℝ := fun a b =>
    (if a = b then (K * B) ^ 2 else 0) -
    K ^ 2 * (∑ c : Fin Mcol, M a c * M b c) -
    (∑ k : Fin N, L a k * L b k)
  have hSym : ∀ i j, R i j = R j i := fun i j => by
    dsimp [R]
    have h1 : (if i = j then (K * B) ^ 2 else (0 : ℝ)) = if j = i then (K * B) ^ 2 else 0 := by
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
    have h2 : (∑ c : Fin Mcol, M i c * M j c) = ∑ c : Fin Mcol, M j c * M i c :=
      Finset.sum_congr rfl fun c _ => mul_comm _ _
    have h3 : (∑ k : Fin N, L i k * L j k) = ∑ k : Fin N, L j k * L i k :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1, h2, h3]
  have hMT : HasOpNormLe Mᵀ B := by
    refine ⟨hB0, fun x => ?_⟩
    have hqf := symmetric_diagDom_quadForm_nonneg R hSym hDom x
    have hexp : (∑ i : Fin N, ∑ j : Fin N, R i j * x i * x j) =
        (K * B) ^ 2 * (∑ i : Fin N, x i ^ 2) -
        K ^ 2 * (∑ c : Fin Mcol, (∑ i : Fin N, Mᵀ c i * x i) ^ 2) -
        (∑ k : Fin N, (∑ i : Fin N, L i k * x i) ^ 2) := by
      have hterm1 : (∑ i : Fin N, ∑ j : Fin N, (if i = j then (K * B) ^ 2 else (0 : ℝ)) * x i * x j) =
          (K * B) ^ 2 * (∑ i : Fin N, x i ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ∀ j : Fin N, (if i = j then (K * B) ^ 2 else (0 : ℝ)) * x i * x j =
            if j = i then (K * B) ^ 2 * x i ^ 2 else 0 := fun j => by
          by_cases hij : i = j
          · subst hij; simp [sq]; ring
          · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
        simp_rw [this]; simp
      have hterm2 : (∑ i : Fin N, ∑ j : Fin N,
          K ^ 2 * (∑ c : Fin Mcol, M i c * M j c) * x i * x j) =
          K ^ 2 * (∑ c : Fin Mcol, (∑ i : Fin N, Mᵀ c i * x i) ^ 2) := by
        calc (∑ i : Fin N, ∑ j : Fin N, K ^ 2 * (∑ c : Fin Mcol, M i c * M j c) * x i * x j)
            = K ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ c : Fin Mcol, (M i c * x i) * (M j c * x j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring
          _ = K ^ 2 * ∑ c : Fin Mcol, ∑ i : Fin N, ∑ j : Fin N, (M i c * x i) * (M j c * x j) := by
              congr 1
              calc (∑ i : Fin N, ∑ j : Fin N, ∑ c : Fin Mcol, (M i c * x i) * (M j c * x j))
                  = ∑ i : Fin N, ∑ c : Fin Mcol, ∑ j : Fin N, (M i c * x i) * (M j c * x j) :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ c : Fin Mcol, ∑ i : Fin N, ∑ j : Fin N, (M i c * x i) * (M j c * x j) :=
                    Finset.sum_comm
          _ = K ^ 2 * ∑ c : Fin Mcol, (∑ i : Fin N, Mᵀ c i * x i) ^ 2 := by
              congr 1
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by simp [Matrix.transpose_apply]
      have hterm3 : (∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin N, L i k * L j k) * x i * x j) =
          ∑ k : Fin N, (∑ i : Fin N, L i k * x i) ^ 2 := by
        calc (∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin N, L i k * L j k) * x i * x j)
            = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (L i k * x i) * (L j k * x j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, (L i k * x i) * (L j k * x j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin N, ∑ i : Fin N, ∑ j : Fin N, (L i k * x i) * (L j k * x j) :=
              Finset.sum_comm
          _ = ∑ k : Fin N, (∑ i : Fin N, L i k * x i) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      calc (∑ i : Fin N, ∑ j : Fin N, R i j * x i * x j)
          = (∑ i : Fin N, ∑ j : Fin N, (if i = j then (K * B) ^ 2 else (0 : ℝ)) * x i * x j) -
            (∑ i : Fin N, ∑ j : Fin N, K ^ 2 * (∑ c : Fin Mcol, M i c * M j c) * x i * x j) -
            (∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin N, L i k * L j k) * x i * x j) := by
              simp only [R, sub_mul, Finset.sum_sub_distrib]
        _ = _ := by rw [hterm1, hterm2, hterm3]
    have hL_nn : 0 ≤ ∑ k : Fin N, (∑ i : Fin N, L i k * x i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK0
    have hmul : K ^ 2 * (∑ c : Fin Mcol, (∑ i : Fin N, Mᵀ c i * x i) ^ 2) ≤
        K ^ 2 * (B ^ 2 * ∑ i : Fin N, x i ^ 2) := by
      have : (K * B) ^ 2 * (∑ i : Fin N, x i ^ 2) = K ^ 2 * (B ^ 2 * ∑ i : Fin N, x i ^ 2) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hK2
  simpa using hasOpNormLe_transpose hMT

/-! ### Part 2B: Packed-`Nat` SWAR Linear Algebra Engine & Soundness Proofs -/

private def packVec (W n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f i * 2 ^ (W * i)

private def repunit (W n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, 2 ^ (W * i)

private def repunitPow2 (W : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let r := repunitPow2 W k
    r + (r <<< (W * 2 ^ k))

private def getLane (W x i : ℕ) : ℕ :=
  (x >>> (W * i)) &&& ((1 <<< W) - 1)

private theorem repunitPow2_eq (W k : ℕ) : repunitPow2 W k = repunit W (2 ^ k) := by
  induction k with
  | zero => simp [repunitPow2, repunit]
  | succ k ih =>
    simp only [repunitPow2, ih, repunit, Nat.shiftLeft_eq]
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by omega, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_add]; congr 1; ring

private theorem packVec_congr {W n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    packVec W n f = packVec W n g :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

private theorem packVec_lt {W n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ W) :
    packVec W n f < 2 ^ (W * n) := by
  induction n with
  | zero => simp [packVec]
  | succ n ih =>
    unfold packVec at ih ⊢
    rw [Finset.sum_range_succ]
    have hlt := ih fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have hfn : f n + 1 ≤ 2 ^ W := hf n (Nat.lt_succ_self n)
    have hpow : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow]
    have hmul : (f n + 1) * 2 ^ (W * n) ≤ 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_right _ hfn
    linarith

private theorem packVec_add (W n : ℕ) (f g : ℕ → ℕ) :
    packVec W n f + packVec W n g = packVec W n (fun i => f i + g i) := by
  unfold packVec; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem packVec_sub {W n : ℕ} {f g : ℕ → ℕ} (hle : ∀ i < n, g i ≤ f i) :
    packVec W n f - packVec W n g = packVec W n (fun i => f i - g i) := by
  symm
  refine Nat.eq_sub_of_add_eq ?_
  rw [packVec_add]
  exact packVec_congr fun i hi => Nat.sub_add_cancel (hle i hi)

private theorem packVec_const_mul (W n c : ℕ) (f : ℕ → ℕ) :
    c * packVec W n f = packVec W n (fun i => c * f i) := by
  unfold packVec; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem packVec_mul_const (W n c : ℕ) (f : ℕ → ℕ) :
    packVec W n f * c = packVec W n (fun i => f i * c) := by
  rw [mul_comm, packVec_const_mul]
  exact packVec_congr fun _ _ => mul_comm _ _

private theorem packVec_const (W n c : ℕ) :
    c * repunit W n = packVec W n (fun _ => c) := by
  unfold repunit packVec; rw [Finset.mul_sum]

private theorem repunit_eq_packVec_one (W n : ℕ) :
    repunit W n = packVec W n (fun _ => 1) := by
  rw [← packVec_const, one_mul]

private theorem one_shiftLeft_eq_two_pow (n : ℕ) : 1 <<< n = 2 ^ n :=
  (Nat.shiftLeft_eq 1 n).trans (one_mul (2 ^ n))

private theorem lt_two_pow_of_le_of_lt_two_pow {x y a b : ℕ}
    (hxy : x ≤ y) (hy : y < 2 ^ a) (hab : a ≤ b) : x < 2 ^ b :=
  lt_of_le_of_lt hxy (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hab))

private theorem packVec_sum {α : Type*} (s : Finset α) (W n : ℕ) (f : α → ℕ → ℕ) :
    (∑ a ∈ s, packVec W n (f a)) = packVec W n (fun i => ∑ a ∈ s, f a i) := by
  unfold packVec
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]

private theorem packVec_mul_two_pow_shiftRight (W n s : ℕ) (f : ℕ → ℕ) :
    packVec W n (fun i => f i * 2 ^ s) >>> s = packVec W n f := by
  rw [Nat.shiftRight_eq_div_pow]
  have h : packVec W n (fun i => f i * 2 ^ s) = packVec W n f * 2 ^ s := (packVec_mul_const W n (2 ^ s) f).symm
  rw [h, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]

private theorem packVec_split (W n m : ℕ) (f : ℕ → ℕ) :
    packVec W (n + m) f = packVec W n f + packVec W m (fun i => f (n + i)) * 2 ^ (W * n) := by
  unfold packVec
  rw [Finset.sum_range_add, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← pow_add]; congr 2; ring

private theorem packVec_land_prefix {W n m : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ W) :
    packVec W (n + m) f &&& ((1 <<< (W * n)) - 1) = packVec W n f := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, packVec_split,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (packVec_lt hf)]

private theorem packVec_shiftRight_prefix {W n m : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ W) :
    packVec W (n + m) f >>> (W * n) = packVec W m (fun i => f (n + i)) := by
  rw [Nat.shiftRight_eq_div_pow, packVec_split,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (packVec_lt hf), zero_add]

private theorem packVec_getLane {W n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ W)
    {i : ℕ} (hi : i < n) :
    getLane W (packVec W n f) i = f i := by
  unfold getLane
  have hn : n = i + (n - i) := by omega
  rw [hn, packVec_shiftRight_prefix (fun j hj => hf j (by omega))]
  have h1 : n - i = 1 + (n - i - 1) := by omega
  rw [h1, packVec_split, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
      show W * 1 = W by ring, Nat.add_mul_mod_self_right]
  simp only [packVec, Finset.sum_range_one, mul_zero, pow_zero, mul_one, add_zero]
  exact Nat.mod_eq_of_lt (hf i hi)

private theorem getLane_lt (W x i : ℕ) : getLane W x i < 2 ^ W := by
  unfold getLane
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos W)

private theorem eq_packVec_getLane {W n x : ℕ} (hx : x < 2 ^ (W * n)) :
    x = packVec W n (fun i => getLane W x i) := by
  induction n generalizing x with
  | zero =>
    simp only [mul_zero, pow_zero, Nat.lt_one_iff] at hx
    simp [hx, packVec]
  | succ n ih =>
    have hlo : x % 2 ^ W < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos W)
    have hhi : x / 2 ^ W < 2 ^ (W * n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W)]
      calc x < 2 ^ (W * (n + 1)) := hx
        _ = 2 ^ (W * n) * 2 ^ W := by rw [← pow_add, ← Nat.mul_succ]
    have hdecomp : x = x % 2 ^ W + (x / 2 ^ W) * 2 ^ W := by
      have := Nat.div_add_mod x (2 ^ W); linarith
    have h0 : getLane W x 0 = x % 2 ^ W := by
      simp [getLane, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod]
    have hsucc : ∀ i, getLane W (x / 2 ^ W) i = getLane W x (1 + i) := fun i => by
      unfold getLane
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2; ring
    have h1 : n + 1 = 1 + n := by omega
    calc x = x % 2 ^ W + (x / 2 ^ W) * 2 ^ W := hdecomp
      _ = getLane W x 0 + packVec W n (fun i => getLane W (x / 2 ^ W) i) * 2 ^ W := by
          rw [h0, ← ih hhi]
      _ = getLane W x 0 + packVec W n (fun i => getLane W x (1 + i)) * 2 ^ W := by
          congr 2; exact packVec_congr fun i _ => hsucc i
      _ = packVec W (1 + n) (fun i => getLane W x i) := by
          rw [packVec_split]
          simp [packVec, show W * 1 = W by ring]
      _ = packVec W (n + 1) (fun i => getLane W x i) := by rw [← h1]

private theorem getLane_one_eq (x i : ℕ) :
    getLane 1 x i = if x.testBit i then 1 else 0 := by
  unfold getLane
  rw [one_mul, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul,
      Nat.and_two_pow_sub_one_eq_mod, pow_one, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]

private theorem testBit_add_mul_two_pow_local {a b k j : ℕ} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit j = if j < k then a.testBit j else b.testBit (j - k) := by
  by_cases hj : j < k
  · rw [ite_eq_left hj, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hj.le]
    have hdiv : (a + b * 2 ^ k) / 2 ^ j = a / 2 ^ j + b * 2 ^ (k - j) := by
      rw [hpow, show b * (2 ^ j * 2 ^ (k - j)) = b * 2 ^ (k - j) * 2 ^ j by ring,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
    have heven : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨q, hq⟩
    rw [hdiv, hq, show b * (2 * q) = b * q * 2 by ring, Nat.add_mul_mod_self_right]
  · rw [ite_eq_right hj, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hkj : k ≤ j := Nat.le_of_not_lt hj
    have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add, Nat.add_sub_of_le hkj]
    have hdiv1 : (a + b * 2 ^ k) / 2 ^ k = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1]

private theorem land_add_mul_two_pow {a b c d k : ℕ} (ha : a < 2 ^ k) (hc : c < 2 ^ k) :
    (a + b * 2 ^ k) &&& (c + d * 2 ^ k) = (a &&& c) + (b &&& d) * 2 ^ k := by
  have hac : (a &&& c) < 2 ^ k := lt_of_le_of_lt Nat.and_le_left ha
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, testBit_add_mul_two_pow_local ha, testBit_add_mul_two_pow_local hc,
      testBit_add_mul_two_pow_local hac]
  split_ifs <;> simp [Nat.testBit_and]

private theorem packVec_succ (W n : ℕ) (f : ℕ → ℕ) :
    packVec W (n + 1) f = packVec W n f + f n * 2 ^ (W * n) :=
  Finset.sum_range_succ _ _

private theorem packVec_land {W n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i < 2 ^ W) (hg : ∀ i < n, g i < 2 ^ W) :
    packVec W n f &&& packVec W n g = packVec W n (fun i => f i &&& g i) := by
  induction n with
  | zero => simp [packVec]
  | succ n ih =>
    have hf' : ∀ i < n, f i < 2 ^ W := fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have hg' : ∀ i < n, g i < 2 ^ W := fun i hi => hg i (Nat.lt_succ_of_lt hi)
    rw [packVec_succ, packVec_succ, packVec_succ,
        land_add_mul_two_pow (packVec_lt hf') (packVec_lt hg'), ih hf' hg']

private theorem packVec_eq_zero_iff {W n : ℕ} {f : ℕ → ℕ} :
    packVec W n f = 0 ↔ ∀ i < n, f i = 0 := by
  unfold packVec
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h i hi
    have hmul := h i (Finset.mem_range.mpr hi)
    rcases mul_eq_zero.mp hmul with h0 | hp
    · exact h0
    · exact absurd hp (Nat.two_pow_pos _).ne'
  · intro h i hi; rw [h i (Finset.mem_range.mp hi), zero_mul]

private theorem lt_two_pow_of_land_hiMask_eq_zero {A B x : ℕ}
    (hx : x < 2 ^ (A + B)) (hmask : x &&& (((1 <<< B) - 1) <<< A) = 0) :
    x < 2 ^ A := by
  have hdecomp : x = x % 2 ^ A + (x / 2 ^ A) * 2 ^ A := by
    have := Nat.div_add_mod x (2 ^ A); linarith
  have hmask_eq : ((1 <<< B) - 1) <<< A = 0 + (2 ^ B - 1) * 2 ^ A := by
    simp [Nat.shiftLeft_eq]
  rw [hdecomp, hmask_eq, land_add_mul_two_pow (Nat.mod_lt _ (Nat.two_pow_pos A)) (Nat.two_pow_pos A)] at hmask
  simp only [Nat.and_zero, zero_add, Nat.and_two_pow_sub_one_eq_mod] at hmask
  have hdiv_lt : x / 2 ^ A < 2 ^ B := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos A)]
    calc x < 2 ^ (A + B) := hx
      _ = 2 ^ B * 2 ^ A := by rw [pow_add, mul_comm]
  rw [Nat.mod_eq_of_lt hdiv_lt] at hmask
  have hdiv0 : x / 2 ^ A = 0 := by
    rcases mul_eq_zero.mp hmask with h0 | hp
    · exact h0
    · exact absurd hp (Nat.two_pow_pos A).ne'
  rw [Nat.div_eq_zero_iff] at hdiv0
  rcases hdiv0 with h0 | hlt
  · exact absurd h0 (Nat.two_pow_pos A).ne'
  · exact hlt

private theorem packVec_2d (W M N : ℕ) (a : ℕ → ℕ → ℕ) :
    packVec (W * N) M (fun i => packVec W N (fun j => a i j)) =
      packVec W (M * N) (fun idx => a (idx / N) (idx % N)) := by
  unfold packVec
  by_cases hN : N = 0
  · subst hN; simp
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  calc (∑ i ∈ Finset.range M, (∑ j ∈ Finset.range N, a i j * 2 ^ (W * j)) * 2 ^ (W * N * i))
      = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, a i j * 2 ^ (W * (N * i + j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← pow_add]; congr 2; ring
    _ = ∑ idx ∈ Finset.range (M * N), a (idx / N) (idx % N) * 2 ^ (W * idx) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => N * p.1 + p.2)
          (fun p hp => by
            rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
            rw [Finset.mem_range] at h1 h2 ⊢
            nlinarith)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            rcases Finset.mem_product.mp hp₁ with ⟨_, h1b⟩
            rcases Finset.mem_product.mp hp₂ with ⟨_, h2b⟩
            rw [Finset.mem_range] at h1b h2b
            have hdiv : (N * p₁.1 + p₁.2) / N = (N * p₂.1 + p₂.2) / N := congrArg (· / N) heq
            have hmod : (N * p₁.1 + p₁.2) % N = (N * p₂.1 + p₂.2) % N := congrArg (· % N) heq
            rw [Nat.mul_add_div hNpos, Nat.mul_add_div hNpos,
                Nat.div_eq_of_lt h1b, Nat.div_eq_of_lt h2b, add_zero, add_zero] at hdiv
            rw [Nat.mul_add_mod, Nat.mul_add_mod,
                Nat.mod_eq_of_lt h1b, Nat.mod_eq_of_lt h2b] at hmod
            exact Prod.ext hdiv hmod)
          (fun idx hidx => by
            rw [Finset.mem_range] at hidx
            refine ⟨(idx / N, idx % N), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
              Finset.mem_range.mpr (Nat.mod_lt idx hNpos)⟩, Nat.div_add_mod idx N⟩
            exact (Nat.div_lt_iff_lt_mul hNpos).mpr (by linarith))
          (fun p hp => by
            rcases Finset.mem_product.mp hp with ⟨_, h2⟩
            rw [Finset.mem_range] at h2
            rw [Nat.mul_add_div hNpos, Nat.div_eq_of_lt h2, add_zero,
                Nat.mul_add_mod, Nat.mod_eq_of_lt h2])

private theorem packVec_outerProd (W M N : ℕ) (f g : ℕ → ℕ) :
    packVec (W * N) M f * packVec W N g =
      packVec W (M * N) (fun idx => f (idx / N) * g (idx % N)) := by
  rw [← packVec_2d W M N (fun i j => f i * g j)]
  unfold packVec
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_right_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem packVec_diag (W N c : ℕ) :
    c * repunit (W * (N + 1)) N =
      packVec W (N * N) (fun idx => if idx / N = idx % N then c else 0) := by
  rw [← packVec_2d W N N (fun i j => if i = j then c else 0)]
  unfold repunit packVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiN : i < N := Finset.mem_range.mp hi
  have hinner : (∑ j ∈ Finset.range N, (if i = j then c else 0) * 2 ^ (W * j)) = c * 2 ^ (W * i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_range.mpr hiN) h
  dsimp only
  rw [hinner, mul_assoc c, ← pow_add]
  congr 2; ring

/-! ### Scatter Plan & Exact Soundness -/

private def mkScatterPlanAux (w S m : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | t' + 1 =>
    let A := w * 2 ^ t'
    let B := S * 2 ^ (t' + 1)
    let D := (S - w) * 2 ^ t'
    let loMask := ((1 <<< A) - 1) * repunitPow2 B (m - 1 - t')
    (loMask, D) :: mkScatterPlanAux w S m t'

private def mkScatterPlan (w S m : ℕ) : List (ℕ × ℕ) :=
  mkScatterPlanAux w S m m

private def applyPlan (plan : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  plan.foldl (fun cur p =>
    let lo := cur &&& p.1
    lo + ((cur - lo) <<< p.2)) x

private def packSplit (w S m t : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 ^ m), f i * 2 ^ (S * ((i / 2 ^ t) * 2 ^ t) + w * (i % 2 ^ t))

private theorem packSplit_top (w S m : ℕ) (f : ℕ → ℕ) :
    packSplit w S m m f = packVec w (2 ^ m) f := by
  unfold packSplit packVec
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < 2 ^ m := Finset.mem_range.mp hi
  rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; simp

private theorem packSplit_zero (w S m : ℕ) (f : ℕ → ℕ) :
    packSplit w S m 0 f = packVec S (2 ^ m) f := by
  unfold packSplit packVec
  refine Finset.sum_congr rfl fun i _ => by simp [Nat.mod_one]

private theorem packSplit_step (w S m t : ℕ) (hwS : w ≤ S) (htm : t + 1 ≤ m) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ m, f i < 2 ^ w) :
    let A := w * 2 ^ t
    let B := S * 2 ^ (t + 1)
    let D := (S - w) * 2 ^ t
    let loMask := ((1 <<< A) - 1) * repunitPow2 B (m - 1 - t)
    let cur := packSplit w S m (t + 1) f
    let lo := cur &&& loMask
    lo + ((cur - lo) <<< D) = packSplit w S m t f := by
  intro A B D loMask cur lo
  set k := m - 1 - t
  have hmk : k + (t + 1) = m := by omega
  have h2m : 2 ^ m = 2 ^ k * 2 ^ (t + 1) := by rw [← pow_add, hmk]
  let loChunk : ℕ → ℕ := fun q => packVec w (2 ^ t) (fun r => f (q * 2 ^ (t + 1) + r))
  let hiChunk : ℕ → ℕ := fun q => packVec w (2 ^ t) (fun r => f (q * 2 ^ (t + 1) + 2 ^ t + r))
  have hlo_lt : ∀ q < 2 ^ k, loChunk q < 2 ^ A := fun q hq => by
    refine packVec_lt fun r hr => hf _ ?_
    have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
    rw [h2m]; nlinarith
  have hhi_lt : ∀ q < 2 ^ k, hiChunk q < 2 ^ A := fun q hq => by
    refine packVec_lt fun r hr => hf _ ?_
    have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
    rw [h2m]; nlinarith
  have h2A_le_B : 2 * A ≤ B := by
    dsimp [A, B]; rw [pow_succ, show 2 * (w * 2 ^ t) = w * (2 ^ t * 2) by ring]
    exact Nat.mul_le_mul_right _ hwS
  have hchunk_lt : ∀ q < 2 ^ k, loChunk q + hiChunk q * 2 ^ A < 2 ^ B := fun q hq => by
    have h1 : loChunk q + hiChunk q * 2 ^ A < 2 ^ A * 2 ^ A := by
      have hlo1 := hlo_lt q hq
      have hhi1 : hiChunk q + 1 ≤ 2 ^ A := hhi_lt q hq
      have hmul : (hiChunk q + 1) * 2 ^ A ≤ 2 ^ A * 2 ^ A := Nat.mul_le_mul_right _ hhi1
      linarith
    have h2 : 2 ^ A * 2 ^ A = 2 ^ (2 * A) := by rw [← pow_add, two_mul]
    rw [h2] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2A_le_B)
  have hcur_eq : cur = packVec B (2 ^ k) (fun q => loChunk q + hiChunk q * 2 ^ A) := by
    dsimp [cur, packSplit]
    rw [h2m]
    have h2t1_pos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos _
    have hbij : (∑ i ∈ Finset.range (2 ^ k * 2 ^ (t + 1)),
        f i * 2 ^ (S * ((i / 2 ^ (t + 1)) * 2 ^ (t + 1)) + w * (i % 2 ^ (t + 1)))) =
        ∑ q ∈ Finset.range (2 ^ k), ∑ r ∈ Finset.range (2 ^ (t + 1)),
          f (q * 2 ^ (t + 1) + r) * 2 ^ (B * q + w * r) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => p.1 * 2 ^ (t + 1) + p.2)
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          rw [Finset.mem_range] at h1 h2 ⊢; nlinarith)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          rcases Finset.mem_product.mp hp₁ with ⟨_, h1b⟩
          rcases Finset.mem_product.mp hp₂ with ⟨_, h2b⟩
          rw [Finset.mem_range] at h1b h2b
          have hd := congrArg (· / 2 ^ (t + 1)) heq
          have hm := congrArg (· % 2 ^ (t + 1)) heq
          rw [mul_comm p₁.1, mul_comm p₂.1, Nat.mul_add_div h2t1_pos, Nat.mul_add_div h2t1_pos,
              Nat.div_eq_of_lt h1b, Nat.div_eq_of_lt h2b, add_zero, add_zero] at hd
          rw [mul_comm p₁.1, mul_comm p₂.1, Nat.mul_add_mod, Nat.mul_add_mod,
              Nat.mod_eq_of_lt h1b, Nat.mod_eq_of_lt h2b] at hm
          exact Prod.ext hd hm)
        (fun idx hidx => by
          rw [Finset.mem_range] at hidx
          refine ⟨(idx / 2 ^ (t + 1), idx % 2 ^ (t + 1)),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul h2t1_pos).mpr hidx),
              Finset.mem_range.mpr (Nat.mod_lt _ h2t1_pos)⟩, by rw [mul_comm]; exact Nat.div_add_mod _ _⟩)
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨_, h2⟩
          rw [Finset.mem_range] at h2
          rw [mul_comm p.1, Nat.mul_add_div h2t1_pos, Nat.div_eq_of_lt h2, add_zero,
              Nat.mul_add_mod, Nat.mod_eq_of_lt h2, mul_comm (2 ^ (t + 1))]
          congr 2; dsimp [B]; ring)
    rw [hbij]
    unfold packVec
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [loChunk, hiChunk, packVec]
    rw [show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by rw [pow_succ]; ring, Finset.sum_range_add,
        add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc (f _), ← pow_add]
      congr 1; congr 1; ring
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc (f _) (2 ^ (w * r)), ← pow_add, mul_assoc (f _), ← pow_add]
      congr 1
      · congr 1; ring
      · congr 1; dsimp [A]; ring
  have htgt_eq : packSplit w S m t f =
      packVec B (2 ^ k) (fun q => loChunk q + hiChunk q * 2 ^ (S * 2 ^ t)) := by
    unfold packSplit
    rw [h2m]
    have h2t1_pos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos _
    have h2t_pos : 0 < 2 ^ t := Nat.two_pow_pos _
    have hbij : (∑ i ∈ Finset.range (2 ^ k * 2 ^ (t + 1)),
        f i * 2 ^ (S * ((i / 2 ^ t) * 2 ^ t) + w * (i % 2 ^ t))) =
        ∑ q ∈ Finset.range (2 ^ k), ∑ r ∈ Finset.range (2 ^ (t + 1)),
          f (q * 2 ^ (t + 1) + r) *
            2 ^ (S * (((q * 2 ^ (t + 1) + r) / 2 ^ t) * 2 ^ t) + w * ((q * 2 ^ (t + 1) + r) % 2 ^ t)) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => p.1 * 2 ^ (t + 1) + p.2)
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          rw [Finset.mem_range] at h1 h2 ⊢; nlinarith)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          rcases Finset.mem_product.mp hp₁ with ⟨_, h1b⟩
          rcases Finset.mem_product.mp hp₂ with ⟨_, h2b⟩
          rw [Finset.mem_range] at h1b h2b
          have hd := congrArg (· / 2 ^ (t + 1)) heq
          have hm := congrArg (· % 2 ^ (t + 1)) heq
          rw [mul_comm p₁.1, mul_comm p₂.1, Nat.mul_add_div h2t1_pos, Nat.mul_add_div h2t1_pos,
              Nat.div_eq_of_lt h1b, Nat.div_eq_of_lt h2b, add_zero, add_zero] at hd
          rw [mul_comm p₁.1, mul_comm p₂.1, Nat.mul_add_mod, Nat.mul_add_mod,
              Nat.mod_eq_of_lt h1b, Nat.mod_eq_of_lt h2b] at hm
          exact Prod.ext hd hm)
        (fun idx hidx => by
          rw [Finset.mem_range] at hidx
          refine ⟨(idx / 2 ^ (t + 1), idx % 2 ^ (t + 1)),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul h2t1_pos).mpr hidx),
              Finset.mem_range.mpr (Nat.mod_lt _ h2t1_pos)⟩, by rw [mul_comm]; exact Nat.div_add_mod _ _⟩)
        (fun _ _ => rfl)
    rw [hbij]
    unfold packVec
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [loChunk, hiChunk, packVec]
    rw [show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by rw [pow_succ]; ring, Finset.sum_range_add,
        add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hrt : r < 2 ^ t := Finset.mem_range.mp hr
      have hq2 : q * (2 ^ t + 2 ^ t) + r = 2 ^ t * (2 * q) + r := by ring
      rw [hq2, Nat.mul_add_div h2t_pos, Nat.div_eq_of_lt hrt, add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hrt, mul_assoc (f _), ← pow_add]
      congr 1; congr 1; dsimp [B]; rw [pow_succ]; ring
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hrt : r < 2 ^ t := Finset.mem_range.mp hr
      have hq2 : q * (2 ^ t + 2 ^ t) + (2 ^ t + r) = 2 ^ t * (2 * q + 1) + r := by ring
      rw [hq2, Nat.mul_add_div h2t_pos, Nat.div_eq_of_lt hrt, add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hrt,
          mul_assoc (f _) (2 ^ (w * r)), ← pow_add, mul_assoc (f _), ← pow_add]
      congr 1
      · congr 1; ring
      · congr 1; dsimp [B]; rw [pow_succ]; ring
  have hloMask_eq : loMask = packVec B (2 ^ k) (fun _ => 2 ^ A - 1) := by
    dsimp [loMask]
    rw [Nat.shiftLeft_eq, one_mul, repunitPow2_eq, packVec_const]
  have hA_lt_B : 2 ^ A - 1 < 2 ^ B := by
    have : 2 ^ A ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
    have : 0 < 2 ^ A := Nat.two_pow_pos A
    omega
  have hlo_eq : lo = packVec B (2 ^ k) loChunk := by
    dsimp [lo]
    rw [hcur_eq, hloMask_eq, packVec_land hchunk_lt (fun _ _ => hA_lt_B)]
    refine packVec_congr fun q hq => ?_
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlo_lt q hq)]
  have hsub_eq : cur - lo = packVec B (2 ^ k) (fun q => hiChunk q * 2 ^ A) := by
    rw [hcur_eq, hlo_eq, packVec_sub (fun q _ => Nat.le_add_right _ _)]
    exact packVec_congr fun q _ => Nat.add_sub_cancel_left _ _
  have hshift_eq : (cur - lo) <<< D = packVec B (2 ^ k) (fun q => hiChunk q * 2 ^ (S * 2 ^ t)) := by
    rw [hsub_eq, Nat.shiftLeft_eq, packVec_mul_const]
    refine packVec_congr fun q _ => ?_
    rw [mul_assoc, ← pow_add]
    congr 2
    dsimp [A, D]
    rw [← Nat.add_mul, Nat.add_sub_of_le hwS]
  rw [hshift_eq, hlo_eq, packVec_add, htgt_eq]

private theorem applyPlan_mkScatterPlanAux (w S m t : ℕ) (hwS : w ≤ S) (htm : t ≤ m)
    (f : ℕ → ℕ) (hf : ∀ i < 2 ^ m, f i < 2 ^ w) :
    applyPlan (mkScatterPlanAux w S m t) (packSplit w S m t f) = packVec S (2 ^ m) f := by
  induction t with
  | zero => simp [mkScatterPlanAux, applyPlan, packSplit_zero]
  | succ t ih =>
    simp only [mkScatterPlanAux, applyPlan, List.foldl_cons]
    have hstep := packSplit_step w S m t hwS htm f hf
    dsimp only at hstep ⊢
    rw [hstep]
    exact ih (Nat.le_of_succ_le htm)

private theorem applyPlan_mkScatterPlan (w S m : ℕ) (hwS : w ≤ S)
    (f : ℕ → ℕ) (hf : ∀ i < 2 ^ m, f i < 2 ^ w) :
    applyPlan (mkScatterPlan w S m) (packVec w (2 ^ m) f) = packVec S (2 ^ m) f := by
  unfold mkScatterPlan
  rw [← packSplit_top w S m f]
  exact applyPlan_mkScatterPlanAux w S m m hwS le_rfl f hf

private theorem applyPlan_scatter_512 (w S : ℕ) (hwS : w ≤ S)
    (f : ℕ → ℕ) (hf : ∀ i < 512, f i < 2 ^ w) :
    applyPlan (mkScatterPlan w S 9) (packVec w 512 f) = packVec S 512 f := by
  have h512 : (512 : ℕ) = 2 ^ 9 := by decide
  rw [h512]
  exact applyPlan_mkScatterPlan w S 9 hwS f (fun i hi => hf i (by omega))

private theorem applyPlan_scatter_512sq (w S : ℕ) (hwS : w ≤ S)
    (f : ℕ → ℕ) (hf : ∀ i < 512 * 512, f i < 2 ^ w) :
    applyPlan (mkScatterPlan w S 18) (packVec w (512 * 512) f) = packVec S (512 * 512) f := by
  have hsq : (512 * 512 : ℕ) = 2 ^ 18 := by decide
  rw [hsq]
  exact applyPlan_mkScatterPlan w S 18 hwS f (fun i hi => hf i (by omega))

private theorem packVec_one (W : ℕ) (f : ℕ → ℕ) : packVec W 1 f = f 0 := by
  simp [packVec]

private theorem repunit_one (W : ℕ) : repunit W 1 = 1 := by
  simp [repunit]

attribute [local irreducible] packVec

/-! ### SWAR Row-Sum Folding (`foldRowSum`) & Soundness -/

private def foldRowSum (W repCol : ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | t' + 1, cur =>
    let shift := W * 2 ^ t'
    let mask := ((1 <<< shift) - 1) * repCol
    let lo := cur &&& mask
    let hi := (cur - lo) >>> shift
    foldRowSum W repCol t' (lo + hi)

private theorem foldRowSum_sound (W m R t : ℕ) (htm : t ≤ m) (a : ℕ → ℕ → ℕ)
    (hsum_lt : ∀ r < R, ∑ j ∈ Finset.range (2 ^ t), a r j < 2 ^ W) :
    foldRowSum W (repunit (W * 2 ^ m) R) t
      (packVec (W * 2 ^ m) R (fun r => packVec W (2 ^ t) (fun j => a r j))) =
    packVec (W * 2 ^ m) R (fun r => ∑ j ∈ Finset.range (2 ^ t), a r j) := by
  induction t generalizing a with
  | zero =>
    simp only [foldRowSum, pow_zero, Finset.sum_range_one, packVec_one]
  | succ t ih =>
    simp only [foldRowSum]
    set S := W * 2 ^ t
    set B := W * 2 ^ m
    have ha_lt : ∀ r < R, ∀ j < 2 ^ (t + 1), a r j < 2 ^ W := fun r hr j hj =>
      lt_of_le_of_lt (Finset.single_le_sum (f := a r) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hj)) (hsum_lt r hr)
    let loVec : ℕ → ℕ := fun r => packVec W (2 ^ t) (fun j => a r j)
    let hiVec : ℕ → ℕ := fun r => packVec W (2 ^ t) (fun j => a r (2 ^ t + j))
    have hlo_lt : ∀ r < R, loVec r < 2 ^ S := fun r hr =>
      packVec_lt fun j hj => ha_lt r hr j (by rw [pow_succ]; omega)
    have hhi_lt : ∀ r < R, hiVec r < 2 ^ S := fun r hr =>
      packVec_lt fun j hj => ha_lt r hr (2 ^ t + j) (by rw [pow_succ]; omega)
    have hS_le_B : 2 * S ≤ B := by
      dsimp [S, B]
      have hpow : 2 ^ (t + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) htm
      rw [pow_succ] at hpow; nlinarith
    have hrow_lt : ∀ r < R, packVec W (2 ^ (t + 1)) (a r) < 2 ^ B := fun r hr => by
      have h1 := packVec_lt (W := W) (n := 2 ^ (t + 1)) (fun j hj => ha_lt r hr j hj)
      have h2 : W * 2 ^ (t + 1) ≤ B := by dsimp [B]; exact Nat.mul_le_mul_left W (Nat.pow_le_pow_right (by decide) htm)
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
    have hsplit : ∀ r, packVec W (2 ^ (t + 1)) (a r) = loVec r + hiVec r * 2 ^ S := fun r => by
      rw [show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by rw [pow_succ]; ring, packVec_split]
    have hmask_eq : ((1 <<< S) - 1) * repunit B R = packVec B R (fun _ => 2 ^ S - 1) := by
      rw [Nat.shiftLeft_eq, one_mul, packVec_const]
    have hS_lt_B : 2 ^ S - 1 < 2 ^ B := by
      have : 2 ^ S ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
      have : 0 < 2 ^ S := Nat.two_pow_pos S
      omega
    have hlo_eq : packVec B R (fun r => packVec W (2 ^ (t + 1)) (a r)) &&&
        (((1 <<< S) - 1) * repunit B R) = packVec B R loVec := by
      rw [hmask_eq, packVec_land hrow_lt (fun _ _ => hS_lt_B)]
      refine packVec_congr fun r hr => ?_
      rw [hsplit r, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (hlo_lt r hr)]
    have hsub_eq : packVec B R (fun r => packVec W (2 ^ (t + 1)) (a r)) -
        packVec B R loVec = packVec B R (fun r => hiVec r * 2 ^ S) := by
      rw [packVec_sub (fun r _ => by rw [hsplit r]; exact Nat.le_add_right _ _)]
      exact packVec_congr fun r _ => by rw [hsplit r]; exact Nat.add_sub_cancel_left _ _
    have hhi_eq : (packVec B R (fun r => hiVec r * 2 ^ S)) >>> S = packVec B R hiVec :=
      packVec_mul_two_pow_shiftRight B R S hiVec
    have hstep_eq : packVec B R loVec + packVec B R hiVec =
        packVec B R (fun r => packVec W (2 ^ t) (fun j => a r j + a r (2 ^ t + j))) := by
      rw [packVec_add]
      exact packVec_congr fun r _ => packVec_add W (2 ^ t) _ _
    change foldRowSum W (repunit B R) t _ = _
    rw [hlo_eq, hsub_eq, hhi_eq, hstep_eq]
    have hsum' : ∀ r < R, ∑ j ∈ Finset.range (2 ^ t), (a r j + a r (2 ^ t + j)) < 2 ^ W := fun r hr => by
      rw [Finset.sum_add_distrib, ← Finset.sum_range_add]
      have : 2 ^ t + 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ]; ring
      rw [this]; exact hsum_lt r hr
    rw [ih (Nat.le_of_succ_le htm) (fun r j => a r j + a r (2 ^ t + j)) hsum']
    refine packVec_congr fun r _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_range_add,
        show 2 ^ t + 2 ^ t = 2 ^ (t + 1) by rw [pow_succ]; ring]

/-! ### Binary-Tree Slice Accumulator, Cholesky Unpacker, and Diag-Dominance Tree -/

private def accSliceTree (planH planV : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, chunk, accP, accR =>
    let H := applyPlan planH chunk
    let V := applyPlan planV chunk
    (accP + V * H, accR + H)
  | d' + 1, chunk, accP, accR =>
    let half := 512 * 2 ^ d'
    let lo := chunk &&& ((1 <<< half) - 1)
    let hi := chunk >>> half
    let res1 := accSliceTree planH planV d' lo accP accR
    accSliceTree planH planV d' hi res1.1 res1.2

private theorem accSliceTree_sound (planH planV : List (ℕ × ℕ))
    (hplanH : ∀ x < 2 ^ 512, applyPlan planH x = packVec 12 512 (fun i => if x.testBit i then 1 else 0))
    (hplanV : ∀ x < 2 ^ 512, applyPlan planV x = packVec (12 * 512) 512 (fun i => if x.testBit i then 1 else 0))
    (d chunk accP accR : ℕ) (hchunk : chunk < 2 ^ (512 * 2 ^ d)) :
    accSliceTree planH planV d chunk accP accR =
      (accP + ∑ q ∈ Finset.range (2 ^ d),
          packVec 12 (512 * 512) (fun idx =>
            (if chunk.testBit (512 * q + idx / 512) then 1 else 0) *
            (if chunk.testBit (512 * q + idx % 512) then 1 else 0)),
       accR + ∑ q ∈ Finset.range (2 ^ d),
          packVec 12 512 (fun i => if chunk.testBit (512 * q + i) then 1 else 0)) := by
  induction d generalizing chunk accP accR with
  | zero =>
    simp only [accSliceTree, pow_zero, mul_one, Finset.sum_range_one, mul_zero, zero_add] at hchunk ⊢
    rw [hplanH chunk hchunk, hplanV chunk hchunk, packVec_outerProd]
  | succ d ih =>
    simp only [accSliceTree]
    set half := 512 * 2 ^ d
    have hlo_lt : (chunk &&& ((1 <<< half) - 1)) < 2 ^ half := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos half)
    have hhi_lt : (chunk >>> half) < 2 ^ half := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos half), ← pow_add]
      have : half + half = 512 * 2 ^ (d + 1) := by dsimp [half]; rw [pow_succ]; ring
      rwa [this]
    have h1 := ih (chunk &&& ((1 <<< half) - 1)) accP accR hlo_lt
    rw [h1]
    dsimp only
    rw [ih (chunk >>> half) _ _ hhi_lt]
    have htb_lo : ∀ j < half, (chunk &&& ((1 <<< half) - 1)).testBit j = chunk.testBit j := fun j hj => by
      rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
          decide_eq_true hj, Bool.true_and]
    have htb_hi : ∀ j, (chunk >>> half).testBit j = chunk.testBit (half + j) := fun j => by
      rw [Nat.testBit_shiftRight]
    have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    ext
    · simp only [add_assoc, h2d, Finset.sum_range_add]
      refine congrArg (accP + ·) (congrArg₂ (· + ·) ?_ ?_)
      · refine Finset.sum_congr rfl fun q hq => packVec_congr fun idx hidx => ?_
        have hq' : q < 2 ^ d := Finset.mem_range.mp hq
        have hd_lt : idx / 512 < 512 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hidx
        have hm_lt : idx % 512 < 512 := Nat.mod_lt _ (by decide)
        rw [htb_lo _ (by dsimp [half]; nlinarith), htb_lo _ (by dsimp [half]; nlinarith)]
      · refine Finset.sum_congr rfl fun q _ => packVec_congr fun idx _ => ?_
        rw [htb_hi, htb_hi]
        have heq1 : half + (512 * q + idx / 512) = 512 * (2 ^ d + q) + idx / 512 := by dsimp [half]; ring
        have heq2 : half + (512 * q + idx % 512) = 512 * (2 ^ d + q) + idx % 512 := by dsimp [half]; ring
        rw [heq1, heq2]
    · simp only [add_assoc, h2d, Finset.sum_range_add]
      refine congrArg (accR + ·) (congrArg₂ (· + ·) ?_ ?_)
      · refine Finset.sum_congr rfl fun q hq => packVec_congr fun i hi => ?_
        have hq' : q < 2 ^ d := Finset.mem_range.mp hq
        rw [htb_lo _ (by dsimp [half]; nlinarith)]
      · refine Finset.sum_congr rfl fun q _ => packVec_congr fun i _ => ?_
        rw [htb_hi]
        have heq : half + (512 * q + i) = 512 * (2 ^ d + q) + i := by dsimp [half]; ring
        rw [heq]

private def accSlicesLoop (slices : Fin 16 → ℕ) (planH planV : List (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, accP, accR => (accP, accR)
  | i + 1, accP, accR =>
    let s : Fin 16 := ⟨i % 16, Nat.mod_lt _ (by decide)⟩
    let res := accSliceTree planH planV 7 (slices s) accP accR
    accSlicesLoop slices planH planV i res.1 res.2

private theorem accSlicesLoop_sound (slices : Fin 16 → ℕ)
    (planH planV : List (ℕ × ℕ))
    (hplanH : ∀ x < 2 ^ 512, applyPlan planH x = packVec 12 512 (fun i => if x.testBit i then 1 else 0))
    (hplanV : ∀ x < 2 ^ 512, applyPlan planV x = packVec (12 * 512) 512 (fun i => if x.testBit i then 1 else 0))
    (hsl : ∀ s : Fin 16, slices s < 2 ^ 65536) (n : ℕ) (hn : n ≤ 16) (accP accR : ℕ) :
    accSlicesLoop slices planH planV n accP accR =
      (accP + ∑ s ∈ Finset.range n, ∑ q ∈ Finset.range 128,
          packVec 12 (512 * 512) (fun idx =>
            (if (slices ⟨s % 16, Nat.mod_lt _ (by decide)⟩).testBit (512 * q + idx / 512) then 1 else 0) *
            (if (slices ⟨s % 16, Nat.mod_lt _ (by decide)⟩).testBit (512 * q + idx % 512) then 1 else 0)),
       accR + ∑ s ∈ Finset.range n, ∑ q ∈ Finset.range 128,
          packVec 12 512 (fun i =>
            if (slices ⟨s % 16, Nat.mod_lt _ (by decide)⟩).testBit (512 * q + i) then 1 else 0)) := by
  induction n generalizing accP accR with
  | zero => simp [accSlicesLoop]
  | succ n ih =>
    simp only [accSlicesLoop]
    have hlt : slices ⟨n % 16, Nat.mod_lt _ (by decide)⟩ < 2 ^ (512 * 2 ^ 7) := by
      rw [show 512 * 2 ^ 7 = 65536 by decide]; exact hsl _
    rw [accSliceTree_sound planH planV hplanH hplanV 7 _ accP accR hlt]
    dsimp only
    rw [ih (Nat.le_of_succ_le hn)]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [show (2 ^ 7 : ℕ) = 128 by decide, Finset.sum_range_succ (n := n), add_assoc]
      exact congrArg (accP + ·) (add_comm _ _)
    · dsimp only
      rw [show (2 ^ 7 : ℕ) = 128 by decide, Finset.sum_range_succ (n := n), add_assoc]
      exact congrArg (accR + ·) (add_comm _ _)

private def accChol (planH planV : List (ℕ × ℕ)) (hiMask16 lim16 : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | [], _, _, accLLT, accSL => (true, accLLT, accSL)
  | raw :: rest, k, pre, accLLT, accSL =>
    let full := pre + (raw <<< (16 * k))
    if full < lim16 && (full &&& hiMask16) == 0 then
      let H := applyPlan planH full
      let V := applyPlan planV full
      accChol planH planV hiMask16 lim16 rest (k + 1) (pre + (2048 <<< (16 * k)))
        (accLLT + V * H) (accSL + H)
    else
      (false, 0, 0)

private def unpackChol : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | raw :: rest, k, pre =>
    (pre + (raw <<< (16 * k))) :: unpackChol rest (k + 1) (pre + (2048 <<< (16 * k)))

private theorem unpackChol_length (l : List ℕ) (k pre : ℕ) :
    (unpackChol l k pre).length = l.length := by
  induction l generalizing k pre with
  | nil => rfl
  | cons _ rest ih => simp [unpackChol, ih]

private theorem accChol_sound (planH planV : List (ℕ × ℕ)) (hiMask16 lim16 : ℕ)
    (hplanH : ∀ x < 2 ^ (16 * 512), applyPlan planH x = packVec 39 512 (fun i => getLane 16 x i))
    (hplanV : ∀ x < 2 ^ (16 * 512), applyPlan planV x = packVec (39 * 512) 512 (fun i => getLane 16 x i))
    (hmask_eq : hiMask16 = packVec 16 512 (fun _ => ((1 <<< 2) - 1) <<< 14))
    (hlim_eq : lim16 = 2 ^ (16 * 512))
    (l : List ℕ) (k pre accLLT accSL : ℕ)
    (hok : (accChol planH planV hiMask16 lim16 l k pre accLLT accSL).1 = true) :
    (∀ idx < (unpackChol l k pre).length, ∀ i < 512,
      getLane 16 ((unpackChol l k pre).getD idx 0) i < 2 ^ 14) ∧
    (accChol planH planV hiMask16 lim16 l k pre accLLT accSL).2.1 =
      accLLT + ∑ idx ∈ Finset.range (unpackChol l k pre).length,
        packVec 39 (512 * 512) (fun m =>
          getLane 16 ((unpackChol l k pre).getD idx 0) (m / 512) *
          getLane 16 ((unpackChol l k pre).getD idx 0) (m % 512)) ∧
    (accChol planH planV hiMask16 lim16 l k pre accLLT accSL).2.2 =
      accSL + ∑ idx ∈ Finset.range (unpackChol l k pre).length,
        packVec 39 512 (fun i => getLane 16 ((unpackChol l k pre).getD idx 0) i) := by
  induction l generalizing k pre accLLT accSL with
  | nil =>
    simp only [accChol, unpackChol, List.length_nil, Finset.range_zero, Finset.sum_empty,
      add_zero, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_self]
  | cons raw rest ih =>
    set full := pre + (raw <<< (16 * k))
    have hcond : (full < lim16 && (full &&& hiMask16) == 0) = true := by
      dsimp only [accChol] at hok
      split at hok
      · assumption
      · simp at hok
    have hcond' := Bool.and_eq_true_iff.mp hcond
    have hlt16 : full < 2 ^ (16 * 512) := by
      rw [← hlim_eq]; exact of_decide_eq_true hcond'.1
    have hmask0 : full &&& hiMask16 = 0 := beq_iff_eq.mp hcond'.2
    have hfull_eq : full = packVec 16 512 (fun i => getLane 16 full i) := eq_packVec_getLane hlt16
    have hlanes14 : ∀ i < 512, getLane 16 full i < 2 ^ 14 := fun i hi => by
      have hland : packVec 16 512 (fun j => getLane 16 full j &&& (((1 <<< 2) - 1) <<< 14)) = 0 :=
        (packVec_land (fun j _ => getLane_lt 16 full j) (fun _ _ => by decide)).symm.trans
          ((congrArg₂ (· &&& ·) hfull_eq.symm hmask_eq.symm).trans hmask0)
      have hj0 := packVec_eq_zero_iff.mp hland i hi
      exact lt_two_pow_of_land_hiMask_eq_zero (A := 14) (B := 2) (getLane_lt 16 full i) hj0
    have hH : applyPlan planH full = packVec 39 512 (fun i => getLane 16 full i) := hplanH full hlt16
    have hV : applyPlan planV full = packVec (39 * 512) 512 (fun i => getLane 16 full i) := hplanV full hlt16
    have hres_eq : accChol planH planV hiMask16 lim16 (raw :: rest) k pre accLLT accSL =
        accChol planH planV hiMask16 lim16 rest (k + 1)
          (pre + (2048 <<< (16 * k))) (accLLT + applyPlan planV full * applyPlan planH full)
          (accSL + applyPlan planH full) := by
      dsimp only [accChol]
      split_ifs with hc
      · rfl
      · exact absurd hcond hc
    have hok_rest : (accChol planH planV hiMask16 lim16 rest (k + 1)
        (pre + (2048 <<< (16 * k))) (accLLT + applyPlan planV full * applyPlan planH full)
        (accSL + applyPlan planH full)).1 = true := by
      rw [← hres_eq]; exact hok
    obtain ⟨hrest_lt, hrest_llt, hrest_sl⟩ := ih (k + 1) (pre + (2048 <<< (16 * k)))
      (accLLT + applyPlan planV full * applyPlan planH full) (accSL + applyPlan planH full) hok_rest
    refine ⟨?_, ?_, ?_⟩
    · intro idx hidx i hi
      cases idx with
      | zero => simpa [unpackChol] using hlanes14 i hi
      | succ idx' =>
        simp only [unpackChol, List.length_cons, Nat.succ_lt_succ_iff] at hidx
        simpa [unpackChol] using hrest_lt idx' hidx i hi
    · rw [hres_eq, hrest_llt, hV, hH, packVec_outerProd]
      simp only [unpackChol, List.length_cons]
      rw [Finset.sum_range_succ', add_assoc]
      simp only [List.getD_cons_zero, List.getD_cons_succ, full]
      exact congrArg (accLLT + ·) (add_comm _ _)
    · rw [hres_eq, hrest_sl, hH]
      simp only [unpackChol, List.length_cons]
      rw [Finset.sum_range_succ', add_assoc]
      simp only [List.getD_cons_zero, List.getD_cons_succ, full]
      exact congrArg (accSL + ·) (add_comm _ _)

private def checkDiagDomTree (W bias : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, base, rs, df =>
    let diag := (df >>> (W * base)) &&& ((1 <<< W) - 1)
    bias ≤ diag && rs ≤ 2 * (diag - bias)
  | d' + 1, base, rs, df =>
    let half := W * 512 * 2 ^ d'
    let mask := (1 <<< half) - 1
    checkDiagDomTree W bias d' base (rs &&& mask) (df &&& mask) &&
    checkDiagDomTree W bias d' (base + 2 ^ d') (rs >>> half) (df >>> half)

private theorem checkDiagDomTree_sound (W bias d base : ℕ)
    (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ)
    (hf : ∀ k < 2 ^ d, f (base + k) < 2 ^ (W * 512))
    (hg : ∀ k < 2 ^ d, ∀ j < 512, g (base + k) j < 2 ^ W)
    (hbase : base + 2 ^ d ≤ 512) :
    checkDiagDomTree W bias d base
      (packVec (W * 512) (2 ^ d) (fun k => f (base + k)))
      (packVec (W * 512) (2 ^ d) (fun k => packVec W 512 (fun j => g (base + k) j))) = true →
    ∀ k < 2 ^ d,
      bias ≤ g (base + k) (base + k) ∧
      f (base + k) ≤ 2 * (g (base + k) (base + k) - bias) := by
  induction d generalizing base with
  | zero =>
    intro hok k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [checkDiagDomTree, pow_zero, packVec_one, add_zero] at hok ⊢
    have hdiag : (packVec W 512 (fun j => g base j) >>> (W * base)) &&&
        ((1 <<< W) - 1) = g base base :=
      packVec_getLane (W := W) (n := 512) (f := fun j => g base j)
        (fun j hj => by simpa using hg 0 (by decide) j hj) (by omega)
    rw [hdiag] at hok
    have hb := Bool.and_eq_true_iff.mp hok
    exact ⟨of_decide_eq_true hb.1, of_decide_eq_true hb.2⟩
  | succ d ih =>
    intro hok k hk
    simp only [checkDiagDomTree] at hok
    have hb := Bool.and_eq_true_iff.mp hok
    have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hf_lo : ∀ m < 2 ^ d, f (base + m) < 2 ^ (W * 512) := fun m hm =>
      hf m (by omega)
    have hf_hi : ∀ m < 2 ^ d, f (base + 2 ^ d + m) < 2 ^ (W * 512) := fun m hm => by
      have := hf (2 ^ d + m) (by omega); rwa [← add_assoc] at this
    have hg_lo : ∀ m < 2 ^ d, ∀ j < 512, g (base + m) j < 2 ^ W := fun m hm =>
      hg m (by omega)
    have hg_hi : ∀ m < 2 ^ d, ∀ j < 512, g (base + 2 ^ d + m) j < 2 ^ W := fun m hm j hj => by
      have := hg (2 ^ d + m) (by omega) j hj; rwa [← add_assoc] at this
    have hdf_lo_lt : ∀ m < 2 ^ d, packVec W 512 (fun j => g (base + m) j) < 2 ^ (W * 512) :=
      fun m hm => packVec_lt (hg_lo m hm)
    have hrs_lo : packVec (W * 512) (2 ^ (d + 1)) (fun m => f (base + m)) &&&
        ((1 <<< (W * 512 * 2 ^ d)) - 1) = packVec (W * 512) (2 ^ d) (fun m => f (base + m)) := by
      rw [h2d]; exact packVec_land_prefix hf_lo
    have hrs_hi : packVec (W * 512) (2 ^ (d + 1)) (fun m => f (base + m)) >>>
        (W * 512 * 2 ^ d) = packVec (W * 512) (2 ^ d) (fun m => f (base + 2 ^ d + m)) := by
      rw [h2d, packVec_shiftRight_prefix hf_lo]
      exact packVec_congr fun m _ => by congr 1; omega
    have hdf_lo : packVec (W * 512) (2 ^ (d + 1)) (fun m => packVec W 512 (fun j => g (base + m) j)) &&&
        ((1 <<< (W * 512 * 2 ^ d)) - 1) =
        packVec (W * 512) (2 ^ d) (fun m => packVec W 512 (fun j => g (base + m) j)) := by
      rw [h2d]; exact packVec_land_prefix hdf_lo_lt
    have hdf_hi : packVec (W * 512) (2 ^ (d + 1)) (fun m => packVec W 512 (fun j => g (base + m) j)) >>>
        (W * 512 * 2 ^ d) =
        packVec (W * 512) (2 ^ d) (fun m => packVec W 512 (fun j => g (base + 2 ^ d + m) j)) := by
      rw [h2d, packVec_shiftRight_prefix hdf_lo_lt]
      exact packVec_congr fun m _ => packVec_congr fun j _ => by rw [add_assoc]
    rw [hrs_lo, hdf_lo] at hb
    rw [hrs_hi, hdf_hi] at hb
    by_cases hkd : k < 2 ^ d
    · exact ih base hf_lo hg_lo (by omega) hb.1 k hkd
    · have hk' : k - 2 ^ d < 2 ^ d := by omega
      have hres := ih (base + 2 ^ d) hf_hi hg_hi (by omega) hb.2 (k - 2 ^ d) hk'
      have heq : base + 2 ^ d + (k - 2 ^ d) = base + k := by omega
      rwa [heq] at hres

/-! ### Complete Packed-`Nat` SWAR Checker & End-to-End Soundness Theorem -/

private def checkDiagDomFromPosNeg (repAll repCol bias pos neg : ℕ) : Bool :=
  let diff := bias * repAll + pos - neg
  let signBits := diff &&& (bias * repAll)
  let mask := signBits - (signBits >>> 38)
  let low := diff &&& ((bias - 1) * repAll)
  let posPart := low &&& mask
  let negPart := (bias * repAll - signBits) - (low - posPart)
  let absR := posPart + negPart
  let hiMaskAbs := (((1 <<< 15) - 1) <<< 24) * repAll
  if (absR &&& hiMaskAbs) != 0 then false else
  let rowSums := foldRowSum 39 repCol 9 absR
  checkDiagDomTree 39 bias 9 0 rowSums diff

private theorem checkDiagDomFromPosNeg_sound (posN negN : ℕ → ℕ → ℕ)
    (repAll repCol bias pos neg : ℕ)
    (hpos_lt : ∀ i < 512, ∀ j < 512, posN i j < 2 ^ 38)
    (hneg_lt : ∀ i < 512, ∀ j < 512, negN i j < 2 ^ 38)
    (hpos : pos = packVec 39 (512 * 512) (fun idx => posN (idx / 512) (idx % 512)))
    (hneg : neg = packVec 39 (512 * 512) (fun idx => negN (idx / 512) (idx % 512)))
    (hrepAll : repAll = repunit 39 (512 * 512))
    (hrepCol : repCol = repunit (39 * 512) 512)
    (hbias : bias = 2 ^ 38)
    (hok : checkDiagDomFromPosNeg repAll repCol bias pos neg = true) :
    ∀ i < 512,
      2 ^ 38 ≤ 2 ^ 38 + posN i i - negN i i ∧
      (∑ j ∈ Finset.range 512, Int.natAbs ((posN i j : ℤ) - (negN i j : ℤ))) ≤
        2 * ((2 ^ 38 + posN i i - negN i i) - 2 ^ 38) := by
  unfold checkDiagDomFromPosNeg at hok
  dsimp only at hok
  let diffN : ℕ → ℕ → ℕ := fun i j => 2 ^ 38 + posN i j - negN i j
  have hdiffN_lt : ∀ i < 512, ∀ j < 512, diffN i j < 2 ^ 39 := fun i hi j hj => by
    have h1 := hpos_lt i hi j hj; have h2 := hneg_lt i hi j hj; dsimp [diffN]; omega
  let absRN : ℕ → ℕ → ℕ := fun i j => Int.natAbs ((posN i j : ℤ) - (negN i j : ℤ))
  have hdiff_eq :
      bias * repAll + pos - neg =
      packVec 39 (512 * 512) (fun idx => diffN (idx / 512) (idx % 512)) := by
    rw [hrepAll, hbias, hpos, hneg, packVec_const, packVec_add]
    exact (packVec_sub fun idx hidx => by
      have hi : idx / 512 < 512 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hidx
      have hj : idx % 512 < 512 := Nat.mod_lt _ (by decide)
      have := hneg_lt _ hi _ hj; omega).trans (packVec_congr fun _ _ => rfl)
  have habsR_eq :
      let diff := packVec 39 (512 * 512) (fun idx => diffN (idx / 512) (idx % 512))
      let signBits := diff &&& (bias * repAll)
      let mask := signBits - (signBits >>> 38)
      let low := diff &&& ((bias - 1) * repAll)
      let posPart := low &&& mask
      let negPart := (bias * repAll - signBits) - (low - posPart)
      posPart + negPart = packVec 39 (512 * 512) (fun idx => absRN (idx / 512) (idx % 512)) := by
    intro diff signBits mask low posPart negPart
    have hdiff_lt : ∀ idx < 512 * 512, diffN (idx / 512) (idx % 512) < 2 ^ 39 := fun idx hidx =>
      hdiffN_lt _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr hidx) _ (Nat.mod_lt _ (by decide))
    have hsb_eq : signBits = packVec 39 (512 * 512)
        (fun idx => (if negN (idx / 512) (idx % 512) ≤ posN (idx / 512) (idx % 512) then 1 else 0) * 2 ^ 38) := by
      dsimp [signBits, diff]
      rw [hrepAll, hbias, packVec_const, packVec_land hdiff_lt (fun _ _ => by decide)]
      refine packVec_congr fun idx hidx => ?_
      set i := idx / 512; set j := idx % 512
      have hi : i < 512 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hidx
      have hj : j < 512 := Nat.mod_lt _ (by decide)
      have hp := hpos_lt i hi j hj; have hn := hneg_lt i hi j hj
      have hand_ge : ∀ x < 2 ^ 38, (x + 2 ^ 38) &&& 2 ^ 38 = 2 ^ 38 := fun x hx => by
        have h := land_add_mul_two_pow (a := x) (b := 1) (c := 0) (d := 1) (k := 38) hx (by decide)
        simpa using h
      have hand_lt : ∀ x < 2 ^ 38, x &&& 2 ^ 38 = 0 := fun x hx => by
        have h := land_add_mul_two_pow (a := x) (b := 0) (c := 0) (d := 1) (k := 38) hx (by decide)
        simpa using h
      by_cases hge : negN i j ≤ posN i j
      · simp only [hge, ↓reduceIte, one_mul]
        have hdecomp : diffN i j = (posN i j - negN i j) + 2 ^ 38 := by dsimp [diffN]; omega
        rw [hdecomp]
        exact hand_ge (posN i j - negN i j) (by omega)
      · simp only [hge, ↓reduceIte, zero_mul]
        exact hand_lt (diffN i j) (by dsimp [diffN]; omega)
    have hmask_eq : mask = packVec 39 (512 * 512)
        (fun idx => if negN (idx / 512) (idx % 512) ≤ posN (idx / 512) (idx % 512) then 2 ^ 38 - 1 else 0) := by
      dsimp [mask]
      rw [hsb_eq, packVec_mul_two_pow_shiftRight,
          packVec_sub (fun idx _ => by split_ifs <;> decide)]
      refine packVec_congr fun idx _ => by split_ifs <;> decide
    have hlow_eq : low = packVec 39 (512 * 512)
        (fun idx => if negN (idx / 512) (idx % 512) ≤ posN (idx / 512) (idx % 512)
          then posN (idx / 512) (idx % 512) - negN (idx / 512) (idx % 512)
          else 2 ^ 38 - (negN (idx / 512) (idx % 512) - posN (idx / 512) (idx % 512))) := by
      dsimp [low, diff]
      rw [hrepAll, hbias, packVec_const, packVec_land hdiff_lt (fun _ _ => by decide)]
      refine packVec_congr fun idx hidx => ?_
      set i := idx / 512; set j := idx % 512
      have hi : i < 512 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hidx
      have hj : j < 512 := Nat.mod_lt _ (by decide)
      have hp := hpos_lt i hi j hj; have hn := hneg_lt i hi j hj
      rw [Nat.and_two_pow_sub_one_eq_mod]
      by_cases hge : negN i j ≤ posN i j
      · simp only [hge, ↓reduceIte]
        have hdecomp : diffN i j = (posN i j - negN i j) + 1 * 2 ^ 38 := by dsimp [diffN]; omega
        rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [hge, ↓reduceIte]
        have hlt38 : diffN i j < 2 ^ 38 := by dsimp [diffN]; omega
        rw [Nat.mod_eq_of_lt hlt38]; dsimp [diffN]; omega
    have hposPart_eq : posPart = packVec 39 (512 * 512)
        (fun idx => if negN (idx / 512) (idx % 512) ≤ posN (idx / 512) (idx % 512)
          then posN (idx / 512) (idx % 512) - negN (idx / 512) (idx % 512) else 0) := by
      dsimp [posPart]
      rw [hlow_eq, hmask_eq, packVec_land
        (fun idx hidx => by
          have hi : idx / 512 < 512 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hidx
          have hj : idx % 512 < 512 := Nat.mod_lt _ (by decide)
          have := hpos_lt _ hi _ hj; split_ifs <;> omega)
        (fun _ _ => by split_ifs <;> decide)]
      refine packVec_congr fun idx hidx => ?_
      have hi : idx / 512 < 512 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hidx
      have hj : idx % 512 < 512 := Nat.mod_lt _ (by decide)
      have hp := hpos_lt _ hi _ hj
      by_cases hge : negN (idx / 512) (idx % 512) ≤ posN (idx / 512) (idx % 512)
      · simp only [hge, ↓reduceIte, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt (by omega)
      · simp [hge]
    have hnegPart_eq : negPart = packVec 39 (512 * 512)
        (fun idx => if negN (idx / 512) (idx % 512) ≤ posN (idx / 512) (idx % 512)
          then 0 else negN (idx / 512) (idx % 512) - posN (idx / 512) (idx % 512)) := by
      dsimp [negPart]
      rw [hrepAll, hbias, packVec_const, hsb_eq, hlow_eq, hposPart_eq,
          packVec_sub (fun _ _ => by split_ifs <;> omega),
          packVec_sub (fun _ _ => by split_ifs <;> omega),
          packVec_sub (fun idx hidx => by
            have hi : idx / 512 < 512 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hidx
            have hj : idx % 512 < 512 := Nat.mod_lt _ (by decide)
            have := hneg_lt _ hi _ hj
            split_ifs <;> omega)]
      refine packVec_congr fun idx hidx => ?_
      have hi : idx / 512 < 512 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hidx
      have hj : idx % 512 < 512 := Nat.mod_lt _ (by decide)
      have := hneg_lt _ hi _ hj
      split_ifs <;> omega
    rw [hposPart_eq, hnegPart_eq, packVec_add]
    refine packVec_congr fun idx _ => ?_
    dsimp [absRN]
    by_cases hge : negN (idx / 512) (idx % 512) ≤ posN (idx / 512) (idx % 512)
    · simp only [hge, ↓reduceIte, add_zero]; omega
    · simp only [hge, ↓reduceIte, zero_add]; omega
  rw [hdiff_eq] at hok
  dsimp only at habsR_eq
  rw [habsR_eq] at hok
  have habsR_hi0 : (packVec 39 (512 * 512) (fun idx => absRN (idx / 512) (idx % 512)) &&&
      (((1 <<< 15) - 1) <<< 24) * repAll) = 0 := by
    by_contra hne
    have : (packVec 39 (512 * 512) (fun idx => absRN (idx / 512) (idx % 512)) &&&
        (((1 <<< 15) - 1) <<< 24) * repAll != 0) = true :=
      bne_iff_ne.mpr hne
    rw [this] at hok; simp only [↓reduceIte, Bool.false_eq_true] at hok
  have habsR_bne : (packVec 39 (512 * 512) (fun idx => absRN (idx / 512) (idx % 512)) &&&
      (((1 <<< 15) - 1) <<< 24) * repAll != 0) = false := by
    rw [habsR_hi0]; simp
  rw [habsR_bne] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have habsR_lt24 : ∀ i < 512, ∀ j < 512, absRN i j < 2 ^ 24 := fun i hi j hj => by
    have hidx : 512 * i + j < 512 * 512 := by omega
    have habs_lt39 : ∀ idx < 512 * 512, absRN (idx / 512) (idx % 512) < 2 ^ 39 := fun idx h => by
      have hi' : idx / 512 < 512 := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
      have hj' : idx % 512 < 512 := Nat.mod_lt _ (by decide)
      have := hpos_lt _ hi' _ hj'; have := hneg_lt _ hi' _ hj'; dsimp [absRN]; omega
    have hmask39 : (((1 <<< 15) - 1) <<< 24) * repAll =
        packVec 39 (512 * 512) (fun _ => ((1 <<< 15) - 1) <<< 24) := by
      rw [hrepAll, packVec_const]
    rw [hmask39, packVec_land habs_lt39 (fun _ _ => by decide)] at habsR_hi0
    have hzero := packVec_eq_zero_iff.mp habsR_hi0 (512 * i + j) hidx
    have hd : (512 * i + j) / 512 = i := by omega
    have hm : (512 * i + j) % 512 = j := by omega
    rw [hd, hm] at hzero
    exact lt_two_pow_of_land_hiMask_eq_zero (A := 24) (B := 15) (by
      have := hpos_lt i hi j hj; have := hneg_lt i hi j hj; dsimp [absRN]; omega) hzero
  have hrowSums_eq : foldRowSum 39 repCol 9
      (packVec 39 (512 * 512) (fun idx => absRN (idx / 512) (idx % 512))) =
      packVec (39 * 512) 512 (fun i => ∑ j ∈ Finset.range 512, absRN i j) := by
    rw [hrepCol, ← packVec_2d 39 512 512 absRN]
    have h := foldRowSum_sound 39 9 512 9 le_rfl absRN (fun i hi => by
      have hle : (∑ j ∈ Finset.range (2 ^ 9), absRN i j) ≤ ∑ _j ∈ Finset.range (2 ^ 9), (2 ^ 24 - 1) :=
        Finset.sum_le_sum fun j hj => by have := habsR_lt24 i hi j (by have := Finset.mem_range.mp hj; omega); omega
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
      omega)
    rw [show (2 ^ 9 : ℕ) = 512 by decide] at h
    exact h
  rw [hrowSums_eq, ← packVec_2d 39 512 512 diffN] at hok
  have hok' : checkDiagDomTree 39 bias 9 0
      (packVec (39 * 512) (2 ^ 9) (fun k => ∑ j ∈ Finset.range 512, absRN (0 + k) j))
      (packVec (39 * 512) (2 ^ 9) (fun k => packVec 39 512 (fun j => diffN (0 + k) j))) = true := by
    simp only [zero_add]
    rw [show (2 ^ 9 : ℕ) = 512 by decide]
    exact hok
  have hdd := checkDiagDomTree_sound 39 bias 9 0
    (fun i => ∑ j ∈ Finset.range 512, absRN i j) diffN
    (fun i hi => by
      simp only [zero_add]
      have hle : (∑ j ∈ Finset.range 512, absRN i j) ≤ ∑ _j ∈ Finset.range 512, (2 ^ 24 - 1) :=
        Finset.sum_le_sum fun j hj => by have := habsR_lt24 i (by omega) j (Finset.mem_range.mp hj); omega
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
      exact lt_two_pow_of_le_of_lt_two_pow hle (by decide : 512 * (2 ^ 24 - 1) < 2 ^ 33) (by decide))
    (fun i hi j hj => by simp only [zero_add]; exact hdiffN_lt i (by omega) j hj)
    (by decide) hok'
  intro i hi
  have hi' := hdd i (by omega)
  simp only [zero_add, hbias] at hi'
  exact hi'

private theorem posN_bound (eq : Bool) (r1 r2 s1 s2 : ℕ)
    (hr1 : r1 ≤ 2048) (hr2 : r2 ≤ 2048) (hs1 : s1 ≤ 512 * 16383) (hs2 : s2 ≤ 512 * 16383) :
    (if eq then (192 * 68) ^ 2 else 0) + (2 * 192 ^ 2) * (r1 + r2) + 2048 * (s1 + s2) < 2 ^ 38 := by
  cases eq <;> simp <;> omega

private theorem negN_bound (p l : ℕ) (hp : p ≤ 2048) (hl : l ≤ 512 * (16383 * 16383)) :
    (2048 * 192 ^ 2 + 512 * 2048 ^ 2) + (4 * 192 ^ 2) * p + l < 2 ^ 38 := by
  omega

private def checkCertCore (slices : Fin 16 → ℕ) (rawCols : List ℕ) (targetOnes : ℕ)
    (planPH planPV planP39 planRH planRV planLH planLV planSLV : List (ℕ × ℕ))
    (hiMask16 lim16 repRow repCol repDiag bias : ℕ) : Bool :=
  let pr := accSlicesLoop slices planPH planPV 16 0 0
  let P12 := pr.1
  let rVec12 := pr.2
  let P39 := applyPlan planP39 P12
  let rVecH := applyPlan planRH rVec12
  if foldRowSum 39 1 9 rVecH != targetOnes then false else
  let rVecV := applyPlan planRV rVec12
  let cholRes := accChol planLH planLV hiMask16 lim16 rawCols 0 0 0 0
  if !cholRes.1 then false else
  let LLT := cholRes.2.1
  let sLH := cholRes.2.2
  let sLV := applyPlan planSLV sLH
  let repAll := repCol * repRow
  let K := 192
  let B := 68
  let OFF := 2048
  let pos := (K * B) ^ 2 * repDiag +
             (2 * K ^ 2) * (rVecV * repRow + repCol * rVecH) +
             OFF * (sLV * repRow + repCol * sLH)
  let neg := (2048 * K ^ 2 + 512 * OFF ^ 2) * repAll +
             (4 * K ^ 2) * P39 + LLT
  checkDiagDomFromPosNeg repAll repCol bias pos neg

private def checkCert (slices : Fin 16 → ℕ) (rawCols : List ℕ) (targetOnes : ℕ) : Bool :=
  checkCertCore slices rawCols targetOnes
    (mkScatterPlan 1 12 9) (mkScatterPlan 1 (12 * 512) 9)
    (mkScatterPlan 12 39 18) (mkScatterPlan 12 39 9) (mkScatterPlan 12 (39 * 512) 9)
    (mkScatterPlan 16 39 9) (mkScatterPlan 16 (39 * 512) 9) (mkScatterPlan 39 (39 * 512) 9)
    ((((1 <<< 2) - 1) <<< 14) * repunitPow2 16 9) (1 <<< (16 * 512))
    (repunitPow2 39 9) (repunitPow2 (39 * 512) 9) (repunitPow2 (39 * 513) 9) (1 <<< 38)

private theorem checkCertCore_sound (slices : Fin 16 → ℕ)
    (hsl : ∀ s : Fin 16, slices s < 2 ^ 65536)
    (rawCols : List ℕ) (hlen : rawCols.length = 512) (targetOnes : ℕ)
    (planPH planPV planP39 planRH planRV planLH planLV planSLV : List (ℕ × ℕ))
    (hiMask16 lim16 repRow repCol repDiag bias : ℕ)
    (hplanPH : ∀ x < 2 ^ 512, applyPlan planPH x = packVec 12 512 (fun i => if x.testBit i then 1 else 0))
    (hplanPV : ∀ x < 2 ^ 512, applyPlan planPV x = packVec (12 * 512) 512 (fun i => if x.testBit i then 1 else 0))
    (hplanP39 : ∀ f, (∀ idx < 512 * 512, f idx < 2 ^ 12) →
      applyPlan planP39 (packVec 12 (512 * 512) f) = packVec 39 (512 * 512) f)
    (hplanRH : ∀ f, (∀ i < 512, f i < 2 ^ 12) →
      applyPlan planRH (packVec 12 512 f) = packVec 39 512 f)
    (hplanRV : ∀ f, (∀ i < 512, f i < 2 ^ 12) →
      applyPlan planRV (packVec 12 512 f) = packVec (39 * 512) 512 f)
    (hplanLH : ∀ x < 2 ^ (16 * 512), applyPlan planLH x = packVec 39 512 (fun i => getLane 16 x i))
    (hplanLV : ∀ x < 2 ^ (16 * 512), applyPlan planLV x = packVec (39 * 512) 512 (fun i => getLane 16 x i))
    (hplanSLV : ∀ f, (∀ i < 512, f i < 2 ^ 39) →
      applyPlan planSLV (packVec 39 512 f) = packVec (39 * 512) 512 f)
    (hhiMask16 : hiMask16 = packVec 16 512 (fun _ => ((1 <<< 2) - 1) <<< 14))
    (hlim16 : lim16 = 2 ^ (16 * 512))
    (hrepRow : repRow = repunit 39 512)
    (hrepCol : repCol = repunit (39 * 512) 512)
    (hrepDiag : repDiag = repunit (39 * (512 + 1)) 512)
    (hbias : bias = 2 ^ 38)
    (hok : checkCertCore slices rawCols targetOnes planPH planPV planP39 planRH planRV
      planLH planLV planSLV hiMask16 lim16 repRow repCol repDiag bias = true) :
    let bit : Fin 512 → Fin 2048 → ℕ := fun u v =>
      if (slices ⟨v.val / 128, by have := v.isLt; omega⟩).testBit (512 * (v.val % 128) + u.val)
      then 1 else 0
    let M : Matrix (Fin 512) (Fin 2048) ℝ := Matrix.of fun u v => (1 : ℝ) - 2 * (bit u v : ℝ)
    (∑ u : Fin 512, ∑ v : Fin 2048, bit u v) = targetOnes ∧
    HasOpNormLe M 68 := by
  intro bit M
  unfold checkCertCore at hok
  dsimp only at hok
  -- Step 1: P12 and rVec12
  let bitN : ℕ → ℕ → ℕ := fun u v =>
    if h : v < 2048 then
      if (slices ⟨v / 128, by omega⟩).testBit (512 * (v % 128) + u) then 1 else 0
    else 0
  let rN : ℕ → ℕ := fun u => ∑ v ∈ Finset.range 2048, bitN u v
  let PN : ℕ → ℕ → ℕ := fun u w => ∑ v ∈ Finset.range 2048, bitN u v * bitN w v
  have hbitN_le : ∀ u v, bitN u v ≤ 1 := fun u v => by
    dsimp [bitN]; split_ifs <;> omega
  have hrN_le : ∀ u, rN u ≤ 2048 := fun u => by
    calc rN u ≤ ∑ _v ∈ Finset.range 2048, 1 := Finset.sum_le_sum fun v _ => hbitN_le u v
      _ = 2048 := by simp
  have hPN_le : ∀ u w, PN u w ≤ 2048 := fun u w => by
    calc PN u w ≤ ∑ _v ∈ Finset.range 2048, 1 := Finset.sum_le_sum fun v _ => by
          have h1 := hbitN_le u v; have h2 := hbitN_le w v; nlinarith
      _ = 2048 := by simp
  have hpr := accSlicesLoop_sound slices planPH planPV hplanPH hplanPV hsl 16 le_rfl 0 0
  have hpr1 := congrArg Prod.fst hpr
  have hpr2 := congrArg Prod.snd hpr
  dsimp only at hpr1 hpr2
  have hP12_eq : (accSlicesLoop slices planPH planPV 16 0 0).1 =
      packVec 12 (512 * 512) (fun idx => PN (idx / 512) (idx % 512)) := by
    rw [hpr1, zero_add]
    simp_rw [packVec_sum]
    refine packVec_congr fun idx _ => ?_
    dsimp [PN]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => 128 * p.1 + p.2)
      (fun p hp => by rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rw [Finset.mem_range] at h1 h2 ⊢; omega)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        rcases Finset.mem_product.mp hp₁ with ⟨_, h1b⟩
        rcases Finset.mem_product.mp hp₂ with ⟨_, h2b⟩
        rw [Finset.mem_range] at h1b h2b; exact Prod.ext (by omega) (by omega))
      (fun v hv => by
        rw [Finset.mem_range] at hv
        exact ⟨(v / 128, v % 128), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, by omega⟩)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rw [Finset.mem_range] at h1 h2
        have hv : 128 * p.1 + p.2 < 2048 := by omega
        have hdiv : (128 * p.1 + p.2) / 128 = p.1 := by omega
        have hmod : (128 * p.1 + p.2) % 128 = p.2 := by omega
        have hsmod : p.1 % 16 = p.1 := Nat.mod_eq_of_lt h1
        simp only [bitN, hv, ↓reduceDIte, hdiv, hmod, hsmod])
  have hrVec12_eq : (accSlicesLoop slices planPH planPV 16 0 0).2 =
      packVec 12 512 rN := by
    rw [hpr2, zero_add]
    simp_rw [packVec_sum]
    refine packVec_congr fun i _ => ?_
    dsimp [rN]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => 128 * p.1 + p.2)
      (fun p hp => by rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rw [Finset.mem_range] at h1 h2 ⊢; omega)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        rcases Finset.mem_product.mp hp₁ with ⟨_, h1b⟩
        rcases Finset.mem_product.mp hp₂ with ⟨_, h2b⟩
        rw [Finset.mem_range] at h1b h2b; exact Prod.ext (by omega) (by omega))
      (fun v hv => by
        rw [Finset.mem_range] at hv
        exact ⟨(v / 128, v % 128), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, by omega⟩)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rw [Finset.mem_range] at h1 h2
        have hv : 128 * p.1 + p.2 < 2048 := by omega
        have hdiv : (128 * p.1 + p.2) / 128 = p.1 := by omega
        have hmod : (128 * p.1 + p.2) % 128 = p.2 := by omega
        have hsmod : p.1 % 16 = p.1 := Nat.mod_eq_of_lt h1
        simp only [bitN, hv, ↓reduceDIte, hdiv, hmod, hsmod])
  -- Step 2: Scattered P39, rVecH, rVecV
  have hP39_eq : applyPlan planP39 (accSlicesLoop slices planPH planPV 16 0 0).1 =
      packVec 39 (512 * 512) (fun idx => PN (idx / 512) (idx % 512)) := by
    rw [hP12_eq]
    exact hplanP39 _ (fun idx _ => by have := hPN_le (idx / 512) (idx % 512); omega)
  have hrVecH_eq : applyPlan planRH (accSlicesLoop slices planPH planPV 16 0 0).2 =
      packVec 39 512 rN := by
    rw [hrVec12_eq]
    exact hplanRH _ (fun i _ => by have := hrN_le i; omega)
  have hrVecV_eq : applyPlan planRV (accSlicesLoop slices planPH planPV 16 0 0).2 =
      packVec (39 * 512) 512 rN := by
    rw [hrVec12_eq]
    exact hplanRV _ (fun i _ => by have := hrN_le i; omega)
  -- Step 3: Total ones check
  have hfold_ones : foldRowSum 39 1 9 (packVec 39 512 rN) = ∑ u ∈ Finset.range 512, rN u := by
    have h1 := foldRowSum_sound 39 9 1 9 le_rfl (fun _ j => rN j) (fun _ _ => by
      have hle : (∑ j ∈ Finset.range (2 ^ 9), rN j) ≤ ∑ _j ∈ Finset.range (2 ^ 9), 2048 :=
        Finset.sum_le_sum fun j _ => hrN_le j
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
      omega)
    rw [repunit_one, packVec_one, packVec_one, show (2 ^ 9 : ℕ) = 512 by decide] at h1
    exact h1
  rw [hrVecH_eq, hfold_ones] at hok
  have hones_eq : (∑ u ∈ Finset.range 512, rN u) = targetOnes := by
    by_contra hne
    have : ((∑ u ∈ Finset.range 512, rN u) != targetOnes) = true := bne_iff_ne.mpr hne
    rw [this] at hok; simp only [↓reduceIte, Bool.false_eq_true] at hok
  have hones_fin : (∑ u : Fin 512, ∑ v : Fin 2048, bit u v) = targetOnes := by
    rw [← hones_eq]
    have hbit_eq : ∀ (u : Fin 512) (v : Fin 2048), bit u v = bitN u.val v.val := fun u v => by
      simp [bit, bitN, v.isLt]
    simp_rw [hbit_eq]
    calc (∑ u : Fin 512, ∑ v : Fin 2048, bitN u.val v.val)
        = ∑ u : Fin 512, rN u.val := Finset.sum_congr rfl fun u _ =>
            Fin.sum_univ_eq_sum_range (fun v => bitN u.val v) 2048
      _ = ∑ u ∈ Finset.range 512, rN u := Fin.sum_univ_eq_sum_range rN 512
  have hones_bne : ((∑ u ∈ Finset.range 512, rN u) != targetOnes) = false := by
    rw [hones_eq]; simp
  rw [hones_bne] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  -- Step 4: Cholesky check
  set cholRes := accChol planLH planLV hiMask16 lim16 rawCols 0 0 0 0
  have hchol_ok : cholRes.1 = true := by
    by_contra hne
    have hf : cholRes.1 = false := Bool.eq_false_iff.mpr hne
    rw [hf] at hok; simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hok
  rw [hchol_ok] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  obtain ⟨hL_lt14, hLLT_sum, hsLH_sum⟩ :=
    accChol_sound planLH planLV hiMask16 lim16 hplanLH hplanLV hhiMask16 hlim16 rawCols 0 0 0 0 hchol_ok
  set cols := unpackChol rawCols 0 0
  have hcols_len : cols.length = 512 := by rw [unpackChol_length, hlen]
  let LN : ℕ → ℕ → ℕ := fun i k => getLane 16 (cols.getD k 0) i
  have hLN_lt : ∀ i < 512, ∀ k < 512, LN i k < 2 ^ 14 := fun i hi k hk =>
    hL_lt14 k (by omega) i hi
  let sLN : ℕ → ℕ := fun i => ∑ k ∈ Finset.range 512, LN i k
  let LLTN : ℕ → ℕ → ℕ := fun i j => ∑ k ∈ Finset.range 512, LN i k * LN j k
  have hsLN_le : ∀ i < 512, sLN i ≤ 512 * 16383 := fun i hi => by
    calc sLN i ≤ ∑ _k ∈ Finset.range 512, 16383 :=
          Finset.sum_le_sum fun k hk => by have := hLN_lt i hi k (Finset.mem_range.mp hk); omega
      _ = 512 * 16383 := by simp
  have hLLTN_le : ∀ i < 512, ∀ j < 512, LLTN i j ≤ 512 * (16383 * 16383) := fun i hi j hj => by
    calc LLTN i j ≤ ∑ _k ∈ Finset.range 512, (16383 * 16383) :=
          Finset.sum_le_sum fun k hk => by
            have h1 := hLN_lt i hi k (Finset.mem_range.mp hk)
            have h2 := hLN_lt j hj k (Finset.mem_range.mp hk)
            exact Nat.mul_le_mul (by omega) (by omega)
      _ = 512 * (16383 * 16383) := by simp
  have hLLT_eq : cholRes.2.1 = packVec 39 (512 * 512) (fun idx => LLTN (idx / 512) (idx % 512)) := by
    rw [hLLT_sum, zero_add, hcols_len]
    exact (packVec_sum _ _ _ _).trans (packVec_congr fun _ _ => rfl)
  have hsLH_eq : cholRes.2.2 = packVec 39 512 sLN := by
    rw [hsLH_sum, zero_add, hcols_len]
    exact (packVec_sum _ _ _ _).trans (packVec_congr fun _ _ => rfl)
  have hsLV_eq : applyPlan planSLV cholRes.2.2 = packVec (39 * 512) 512 sLN := by
    rw [hsLH_eq]
    exact hplanSLV _ (fun i hi => by have := hsLN_le i hi; omega)
  -- Step 5: pos, neg, and diagonal dominance
  have hrepAll : repCol * repRow = repunit 39 (512 * 512) := by
    rw [hrepCol, hrepRow, repunit_eq_packVec_one, repunit_eq_packVec_one, repunit_eq_packVec_one]
    exact (packVec_outerProd 39 512 512 (fun _ => 1) (fun _ => 1)).trans
      (packVec_congr fun _ _ => one_mul 1)
  let posN : ℕ → ℕ → ℕ := fun i j =>
    (if i = j then (192 * 68) ^ 2 else 0) +
    (2 * 192 ^ 2) * (rN i + rN j) +
    2048 * (sLN i + sLN j)
  let negN : ℕ → ℕ → ℕ := fun i j =>
    (2048 * 192 ^ 2 + 512 * 2048 ^ 2) +
    (4 * 192 ^ 2) * PN i j + LLTN i j
  have hpos_lt : ∀ i < 512, ∀ j < 512, posN i j < 2 ^ 38 := fun i hi j hj => by
    have h := posN_bound (decide (i = j)) (rN i) (rN j) (sLN i) (sLN j)
      (hrN_le i) (hrN_le j) (hsLN_le i hi) (hsLN_le j hj)
    by_cases hij : i = j
    · simp only [hij, decide_true, ↓reduceIte] at h
      simpa only [posN, hij, ↓reduceIte] using h
    · simp only [hij, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      simpa only [posN, hij, ↓reduceIte] using h
  have hneg_lt : ∀ i < 512, ∀ j < 512, negN i j < 2 ^ 38 := fun i hi j hj =>
    negN_bound (PN i j) (LLTN i j) (hPN_le i j) (hLLTN_le i hi j hj)
  have hpos_eq :
      (192 * 68) ^ 2 * repDiag +
      2 * 192 ^ 2 * (applyPlan planRV (accSlicesLoop slices planPH planPV 16 0 0).2 * repRow +
        repCol * packVec 39 512 rN) +
      2048 * (applyPlan planSLV cholRes.2.2 * repRow + repCol * cholRes.2.2) =
      packVec 39 (512 * 512) (fun idx => posN (idx / 512) (idx % 512)) := by
    rw [hrepDiag, hrVecV_eq, hrepRow, hrepCol, hsLV_eq, hsLH_eq, packVec_diag]
    have hr1 : packVec (39 * 512) 512 rN * repunit 39 512 =
        packVec 39 (512 * 512) (fun idx => rN (idx / 512)) := by
      rw [repunit_eq_packVec_one]
      exact (packVec_outerProd 39 512 512 rN (fun _ => 1)).trans (packVec_congr fun _ _ => mul_one _)
    have hr2 : repunit (39 * 512) 512 * packVec 39 512 rN =
        packVec 39 (512 * 512) (fun idx => rN (idx % 512)) := by
      rw [repunit_eq_packVec_one]
      exact (packVec_outerProd 39 512 512 (fun _ => 1) rN).trans (packVec_congr fun _ _ => one_mul _)
    have hs1 : packVec (39 * 512) 512 sLN * repunit 39 512 =
        packVec 39 (512 * 512) (fun idx => sLN (idx / 512)) := by
      rw [repunit_eq_packVec_one]
      exact (packVec_outerProd 39 512 512 sLN (fun _ => 1)).trans (packVec_congr fun _ _ => mul_one _)
    have hs2 : repunit (39 * 512) 512 * packVec 39 512 sLN =
        packVec 39 (512 * 512) (fun idx => sLN (idx % 512)) := by
      rw [repunit_eq_packVec_one]
      exact (packVec_outerProd 39 512 512 (fun _ => 1) sLN).trans (packVec_congr fun _ _ => one_mul _)
    rw [hr1, hr2, hs1, hs2, packVec_add, packVec_add, packVec_const_mul, packVec_const_mul,
        packVec_add]
    exact (packVec_add _ _ _ _).trans (packVec_congr fun _ _ => rfl)
  have hneg_eq :
      (2048 * 192 ^ 2 + 512 * 2048 ^ 2) * (repCol * repRow) +
      4 * 192 ^ 2 * applyPlan planP39 (accSlicesLoop slices planPH planPV 16 0 0).1 +
      cholRes.2.1 =
      packVec 39 (512 * 512) (fun idx => negN (idx / 512) (idx % 512)) := by
    rw [hrepAll, packVec_const, hP39_eq, hLLT_eq, packVec_const_mul, packVec_add]
    exact (packVec_add _ _ _ _).trans (packVec_congr fun _ _ => rfl)
  have hdd := checkDiagDomFromPosNeg_sound posN negN (repCol * repRow) repCol bias _ _
    hpos_lt hneg_lt hpos_eq hneg_eq hrepAll hrepCol hbias hok
  -- Step 6: Connect to real quadratic form and apply hasOpNormLe_of_cholesky_diagDom
  refine ⟨hones_fin, ?_⟩
  let L : Fin 512 → Fin 512 → ℝ := fun i k => (LN i.val k.val : ℝ) - (2048 : ℝ)
  refine hasOpNormLe_of_cholesky_diagDom M L 68 192 (by norm_num) (by norm_num) fun i => ?_
  intro R
  have hR_eq : ∀ a b : Fin 512, R a b = (((posN a.val b.val : ℤ) - (negN a.val b.val : ℤ) : ℤ) : ℝ) := by
    intro a b
    have hMM : (∑ c : Fin 2048, M a c * M b c) =
        (2048 : ℝ) - 2 * (rN a.val : ℝ) - 2 * (rN b.val : ℝ) + 4 * (PN a.val b.val : ℝ) := by
      have hterm : ∀ c : Fin 2048, M a c * M b c =
          (1 : ℝ) - 2 * (bit a c : ℝ) - 2 * (bit b c : ℝ) + 4 * ((bit a c * bit b c : ℕ) : ℝ) := fun c => by
        simp only [M, Matrix.of_apply, Nat.cast_mul]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hr : ∀ x : Fin 512, (∑ c : Fin 2048, (bit x c : ℝ)) = (rN x.val : ℝ) := fun x => by
        dsimp [rN]; rw [Nat.cast_sum]
        calc (∑ c : Fin 2048, (bit x c : ℝ))
            = ∑ c : Fin 2048, (bitN x.val c.val : ℝ) :=
              Finset.sum_congr rfl fun c _ => by simp [bit, bitN, c.isLt]
          _ = ∑ v ∈ Finset.range 2048, (bitN x.val v : ℝ) :=
              Fin.sum_univ_eq_sum_range (fun v => (bitN x.val v : ℝ)) 2048
      have hP : (∑ c : Fin 2048, ((bit a c * bit b c : ℕ) : ℝ)) = (PN a.val b.val : ℝ) := by
        dsimp [PN]; rw [Nat.cast_sum]
        calc (∑ c : Fin 2048, ((bit a c * bit b c : ℕ) : ℝ))
            = ∑ c : Fin 2048, ((bitN a.val c.val * bitN b.val c.val : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun c _ => by simp [bit, bitN, c.isLt]
          _ = ∑ v ∈ Finset.range 2048, ((bitN a.val v * bitN b.val v : ℕ) : ℝ) :=
              Fin.sum_univ_eq_sum_range (fun v => ((bitN a.val v * bitN b.val v : ℕ) : ℝ)) 2048
      rw [hr a, hr b, hP, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    have hLL : (∑ k : Fin 512, L a k * L b k) =
        (LLTN a.val b.val : ℝ) - 2048 * (sLN a.val : ℝ) - 2048 * (sLN b.val : ℝ) + 512 * (2048 : ℝ) ^ 2 := by
      have hterm : ∀ k : Fin 512, L a k * L b k =
          ((LN a.val k.val * LN b.val k.val : ℕ) : ℝ) - 2048 * (LN a.val k.val : ℝ) -
          2048 * (LN b.val k.val : ℝ) + (2048 : ℝ) ^ 2 := fun k => by
        dsimp [L]; push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs : ∀ x : Fin 512, (∑ k : Fin 512, (LN x.val k.val : ℝ)) = (sLN x.val : ℝ) := fun x => by
        dsimp [sLN]; rw [Nat.cast_sum]
        rw [Fin.sum_univ_eq_sum_range (fun k => (LN x.val k : ℝ))]
      have hL2 : (∑ k : Fin 512, ((LN a.val k.val * LN b.val k.val : ℕ) : ℝ)) = (LLTN a.val b.val : ℝ) := by
        dsimp [LLTN]; rw [Nat.cast_sum]
        rw [Fin.sum_univ_eq_sum_range (fun k => ((LN a.val k * LN b.val k : ℕ) : ℝ))]
      rw [hs a, hs b, hL2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hite : (if a = b then ((192 : ℝ) * 68) ^ 2 else 0) =
        ((if a.val = b.val then (192 * 68) ^ 2 else 0 : ℕ) : ℝ) := by
      by_cases hab : a = b
      · subst hab; norm_num
      · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        simp [hab, hne]
    dsimp only [R]
    rw [hMM, hLL, hite, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    dsimp only [posN, negN]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  obtain ⟨hdiag_ge, hdom_nat⟩ := hdd i.val i.isLt
  have hdiag_int : (((2 ^ 38 + posN i.val i.val - negN i.val i.val) - 2 ^ 38 : ℕ) : ℝ) = R i i := by
    rw [hR_eq i i]
    have haux : ∀ p n : ℕ, p < 2 ^ 38 → n < 2 ^ 38 → 2 ^ 38 ≤ 2 ^ 38 + p - n →
        n ≤ p ∧ (2 ^ 38 + p - n) - 2 ^ 38 = p - n := fun p n _ _ _ => by omega
    obtain ⟨hge, hsub⟩ := haux (posN i.val i.val) (negN i.val i.val)
      (hpos_lt i.val i.isLt i.val i.isLt) (hneg_lt i.val i.isLt i.val i.isLt) hdiag_ge
    rw [hsub, Nat.cast_sub hge, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hsum_abs : (∑ j : Fin 512, |R i j|) =
      ((∑ j ∈ Finset.range 512, Int.natAbs ((posN i.val j : ℤ) - (negN i.val j : ℤ)) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc (∑ j : Fin 512, |R i j|)
        = ∑ j : Fin 512, (Int.natAbs ((posN i.val j.val : ℤ) - (negN i.val j.val : ℤ)) : ℝ) :=
          Finset.sum_congr rfl fun j _ => by
            rw [hR_eq i j, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      _ = ∑ j ∈ Finset.range 512, (Int.natAbs ((posN i.val j : ℤ) - (negN i.val j : ℤ)) : ℝ) :=
          Fin.sum_univ_eq_sum_range (fun j => (Int.natAbs ((posN i.val j : ℤ) - (negN i.val j : ℤ)) : ℝ)) 512
  rw [hsum_abs, ← hdiag_int]
  exact_mod_cast hdom_nat

private theorem checkCert_sound (slices : Fin 16 → ℕ)
    (hsl : ∀ s : Fin 16, slices s < 2 ^ 65536)
    (rawCols : List ℕ) (hlen : rawCols.length = 512) (targetOnes : ℕ)
    (hok : checkCert slices rawCols targetOnes = true) :
    let bit : Fin 512 → Fin 2048 → ℕ := fun u v =>
      if (slices ⟨v.val / 128, by have := v.isLt; omega⟩).testBit (512 * (v.val % 128) + u.val)
      then 1 else 0
    let M : Matrix (Fin 512) (Fin 2048) ℝ := Matrix.of fun u v => (1 : ℝ) - 2 * (bit u v : ℝ)
    (∑ u : Fin 512, ∑ v : Fin 2048, bit u v) = targetOnes ∧
    HasOpNormLe M 68 := by
  refine checkCertCore_sound slices hsl rawCols hlen targetOnes
    (mkScatterPlan 1 12 9) (mkScatterPlan 1 (12 * 512) 9)
    (mkScatterPlan 12 39 18) (mkScatterPlan 12 39 9) (mkScatterPlan 12 (39 * 512) 9)
    (mkScatterPlan 16 39 9) (mkScatterPlan 16 (39 * 512) 9) (mkScatterPlan 39 (39 * 512) 9)
    ((((1 <<< 2) - 1) <<< 14) * repunitPow2 16 9) (1 <<< (16 * 512))
    (repunitPow2 39 9) (repunitPow2 (39 * 512) 9) (repunitPow2 (39 * 513) 9) (1 <<< 38)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hok
  · intro x hx
    have hch : x = packVec 1 512 (fun i => if x.testBit i then 1 else 0) :=
      (eq_packVec_getLane (W := 1) (n := 512) (by rw [one_mul]; exact hx)).trans
        (packVec_congr fun i _ => getLane_one_eq x i)
    exact (congrArg (applyPlan (mkScatterPlan 1 12 9)) hch).trans
      (applyPlan_scatter_512 1 12 (by decide) _ (fun i _ => by split_ifs <;> omega))
  · intro x hx
    have hch : x = packVec 1 512 (fun i => if x.testBit i then 1 else 0) :=
      (eq_packVec_getLane (W := 1) (n := 512) (by rw [one_mul]; exact hx)).trans
        (packVec_congr fun i _ => getLane_one_eq x i)
    exact (congrArg (applyPlan (mkScatterPlan 1 (12 * 512) 9)) hch).trans
      (applyPlan_scatter_512 1 (12 * 512) (by decide) _ (fun i _ => by split_ifs <;> omega))
  · exact fun f hf => applyPlan_scatter_512sq 12 39 (by decide) f hf
  · exact fun f hf => applyPlan_scatter_512 12 39 (by decide) f hf
  · exact fun f hf => applyPlan_scatter_512 12 (39 * 512) (by decide) f hf
  · intro x hx
    exact (congrArg (applyPlan (mkScatterPlan 16 39 9)) (eq_packVec_getLane hx)).trans
      (applyPlan_scatter_512 16 39 (by decide) _ (fun i _ => getLane_lt 16 x i))
  · intro x hx
    exact (congrArg (applyPlan (mkScatterPlan 16 (39 * 512) 9)) (eq_packVec_getLane hx)).trans
      (applyPlan_scatter_512 16 (39 * 512) (by decide) _ (fun i _ => getLane_lt 16 x i))
  · exact fun f hf => applyPlan_scatter_512 39 (39 * 512) (by decide) f hf
  · rw [repunitPow2_eq, packVec_const, show (2 ^ 9 : ℕ) = 512 by decide]
  · exact one_shiftLeft_eq_two_pow (16 * 512)
  · rw [repunitPow2_eq, show (2 ^ 9 : ℕ) = 512 by decide]
  · rw [repunitPow2_eq, show (2 ^ 9 : ℕ) = 512 by decide]
  · rw [repunitPow2_eq, show (2 ^ 9 : ℕ) = 512 by decide]
  · exact one_shiftLeft_eq_two_pow 38


/-! ### Part 2C: Concrete `Low20` (`512 × 2048`, `1,048,576` Points) Kernel Certificate & Unconditional Single-Key `secp256k1` Floors -/

private theorem lt_two_pow_of_shiftRight_eq_zero {x k : ℕ} (h : x >>> k = 0) : x < 2 ^ k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at h
  rcases h with h0 | hlt
  · exact absurd h0 (Nat.two_pow_pos k).ne'
  · exact hlt

private theorem low20SliceVal_lt (s : Fin 16) : low20SliceVal s < 2 ^ 65536 :=
  lt_two_pow_of_shiftRight_eq_zero (by fin_cases s <;> decide +kernel)

private def low20RawCholCols : List ℕ := [
  0x83d07ac07da083d077708af0891084c083507b4081707ac07f1087a0845081e0800079508a0077708a0088906a907950723087a07e90786076f07ac08af094808ec081709390723077e06f509c2082608e507c3078607e2083d093107d2071b08dd07f107c30854073a08820751078607da07da07cb070c08630723080007f8068a0889081e082e086307f108080795090307ac08080768085b078e083d0786072307770732083d083d080807ac088909030714082607e2076f099407f807f10795078e08000889080007b40683071b0912086308a80898082e077708af08d508a008c606ee08ce082608c607a506e6073a080808a008350732090b083d081708980826084c083507da08ce0768073208bf090307f107bb0854089806d707a5083d07c308ec079d07d207da0882087207f1080006a907ac07680760089108b7087208000a0e0786077707f806920898091a06f508a8085b086b079d06e6089806fd073a07e2091a0692085b07680768076007c30845083d0912076f0835080f07cb07e9086307d207cb089807bb0760085b082e07ac07c30795083508ec076f0741067b083d07580808075807e907d2065507f108af076f077e07c307b407c3079d07b40768085407b408bf085b0882085b0863084c079d08720751082e0760088908dd081708c6080f07e206b80808073207f8081707c307cb080f068308bf08e50768086b080f070c0741084507860863068a0704085408e507c30922085b07cb06a908910800086b0872080f073a089806e6079508170760078e082607680800080f089108980751087a081e086b080f075807cb077e096e081e07cb083d08fc07ac079d080f08af0826078607e20808089808170872094808820751092207e2083507b4085b088908630760083507c3083507f808a8071407e20723079508b708a008ce07d2082606e608af085b07e2093907e206fd076f08af07ac080f078608080751072b076807770723069a094008a0088907a507bb081707b4081e07d20800071b08c60872071b07e2091a07e206d7087a07cb075107950854079d085b08fc069a07b408820845084507c308170808089107580903092207600618079d0800083d080009030912085b07bb07f1076f0808079507f1085b08d5095706d7085408bf088209220835087a07e90903086b07c3081e082e07f109c207bb078608ec08890854080f0817070c081e078e08bf08a806cf078e085409390751085b073a0800071b07e9074107a5096e091207d2080f06f5077e07bb072b06b807f1090b086b095707d2079508820854081e0786079d08a808c608b707d20898072309d90891088207c3078e07f10637075808c607da081e0704080f080f07e207ac07b408a8075107f80863082e07f808af084c080007a5080f07d207e22dc6,
  0x749079d0938083d0903083608bf081f081707a407e9077e087a082e0873086b081e08000836072a0873084d079c074907ca086b06c707d207ac07e90808090c074207bb0855071306f50835085507ac0609079506820758086b086c085b08a708270767085b0845083c08a1083507e10872078e090b07d1081707ab082e08af08bd07a5084c07a507e9080f0835077607a508dd07bb088907e207ac077707d2079c078608be084c085c09570807084d086c08250723086b089007db06f5087a0795079d089807860898073a081d07ff07c4074207a5082e0a53080f070508d60817080107e107cb078e06fd083d08eb07f006a907ad0714077e07f9084c08080800074206c008360835068b076707e8077007870889076f0714083d076e082d070c087a085506a9080f07ac07cb08820786094f073108fb07e1070408bf088a08a0081e0865076706b0074107f0069307ea075f07b40913076806e6089007c307b309ba085b0892085a084d084c088906c7074906a9072b06ee07d9077f07e206f5085407f9080f07da08d607bb080707e207a507e9071b080f0817077f07ca08160834072b07e108a007f007cb070c081d086b08ce07bb079c07a407c3094f07ca07a4085b07bc07d20808081f07f907b40705096e0929080807bb07a507d908d6099507bb06d00777079508160854089f07f8078e06fd082606ee08880827087b08a7082e088907ff06a808080749089107d9079c07da08010800087b072b088107f7074207b408e509570795084c081f07bb07b3079d0957079d07da079509e8082e06d706fd07d907d3081f08f407f1083c08630807084d07d20994074907ad07f8090b077707bc068b081e06ed0760087a07f807e90809088207f80778081e08ed084c07f1084d075107e90863082e078e085407e20862081e0816080f08100873071408f408350862074207c3070c078f095f07f00938078e066c07b407950835076f08b60903087a086207f706d00948074907e107e907f808e40899083d081e0767073a08a0081e080f077f07670703073a07f808be08d507ac078d084d07ad07ba083d08910a0e0723084c082608450770084c078706a2081609110872085b084c07c308100810071c078d082e07ac078e085b07c30759088a06e7081606f507ad0742080107f9073a083507f206fd071b086b07b40889076108ce0786088206a20817086b08bf0795082e08070891089907f006e607ac07ad082607a507b3073a083c083507f8075808a90899080f08e5079c08a00863068208620664078e07a507700767082d0827070507b40758076f08f5082e08b8082e0899082507870854078e085b0835061807a308f307e20891089908cd097d080f07b407da07a407770816082607f908c6078e0836072b08000749082e087a2dc6,
  0x92407bc080408f40848078e07ba071b078e082f08ce093a07ef06cf08eb084b07490879086306ff08cd07e1091a070e06f5099b08b3074908b008a0064e0730088507bc0864081908b2088f07f908a1075007f207f50933086a071b075707ee0760084e07e0071307ef091907ba08c608dc07330823085b07e90882071b075e085f0830077607e3081808b708af092307f306c408de07df07680a8908b906830732082f073e07b307f00799073209ba074906c6073507e008db076207a00869077808cf083b07f3077508aa06fb094e07880866097007c308ed08880782084b079d07a50663074307eb07a9088807000795057c07fa07a006e70864087908ec07e20753075d08ec0835080d076906c7081a088c07d007240a6d08c60705059d07f4084a07ac07fc091207ad0827079c07d407730809083207b306ab0806083c0815084c07bd08b808bb07ae096c09fd07fa07ad072c07fd07c5085707f50787078608de07d1081608c3086a0747085907dd070e09990803087f0835076207c307dd079c096707e107bc094e068b078d086c07690741086d087907ac07af0826077d079a085e091206a707e10958099f07c108d4074f0882077007d3076807af0732075907c1082706c00882072b092a08f5089508b308f707da0817095108810728090707bc089d07f307f2066a07e8081408ce0855084f089f0831081b086408e40886095f0729092107ed08fc087c07ba08bd08bf06f6071c095e086b07f4089e07f707ec08010784088d07b507b207d307bb0810085506ff086407f90801079e07c20886071007f8074a08000793082e07d107d807ca077808f5070e08ba08650863089c083f07cc085907ff0907077106dd071409b30780078d07f808ab070b0833085a07b4079509970929079c07d107bd0853087b079b06ce07ab06ce073a0890088607360835079a0829083e07b708c207ec0776064907fb08f108200801078d07ad0792084807b2071107ab07f607e6074c080f073208ce08e208d408f307f00796075c0815071a07f007be070e07cc08d907ca08ac087706d8068b0785069c0872074808dc07970829082d09e0078d093b08c4079807f708fb075208ad080e07ff07e2074a073b08ba08cf08890891074308e307d309ae083c070a07e7080b080a090e082f091a074c07bb07e308410803083c07690878092e082307e20853075d084506fb07210758082d089f07ba07a3092107dd07ae07fb0890070e096e08f70719084408070788073907f007c30896078e078b08ae088d081408f90857078806da0778089707bb0876087b094207bd0774087a07d1092107f007ab082208ce072507570731089f08790895081107d8078409630848078607b507cb07f2085e08eb075f086407840968082607a8084c07f3085b2dc5,
  0x72908640946081c07ef08b0082607a60818080f0852085208f4086d0805082c0778079407ab08ab0805081e07f708e80875078107600a2707ba07d9078207bc093806aa07f707bd078d08eb0816078c073d08e50811086908d4084d072c0800085509ab086b0856081f08bb0742072906d4084708060767075108fb079708de0853081e07d308d60760075608cc07a3077706ba0861095f0820080207660907097807d307cc06c00a43089f090d076307f20735076307f1087f081807eb07fe08c80740068107490801082d084f0774088a08ce067f082e07dc079407ae092f08fc07b407d707fa086406c1098b07ae08c8073a090b07dc07dd07ab07d1093607a5089308e8075d077e078f07f308c205f208970922085707d5084a08d1074f083e08d4072307bd0896093a083506a908f5085b078005f0075907ee075f082c0703074807ab098c079508830746090f083508d008aa0748083e089207ac07e30905068e07f1070307e0074707c506be0706087d0833083e08890817093b084d06c90770089d075908ed074509d507ea086a0820083708d6074808730827085408df07db088908a608ef084d060d06cc0820089608de080707dc0904077909f7087506ff07f108350840085207c5070107fe08ce07cf09440957089108c3079c086c0840085508d507c407c4083a08070872078c082607b40834085c07b3081507de089706ea098e08d30819073f08f40891076e084409e307e307090910081f06e40818086407f1085b07d707d3074a07d2089207e207f807db0741086307d30869073a07da08f7077f079707c3079507d2087a078e0818086b05f708bf07a40807084409de07a508730855084c08970847087c08930799090c08dd07cb06a007a707f7082d08b8078606690711073307b40949089f077507ad072d092a081208d708cc0844071c076e08c007ac06cf088b0852094e09cb07a0079d082607b4073a0827083707d308b5084d0838093a07b5079b0906087a09a60852080c058c083a07e208b9082106f40906074907f9074c07dc090208080909084a07be087708e5075407da085d07d70806076007e10971083607f607c1080106ef076d086c08bd07e10767076808c7085d064506c608a608530856080d084d0783079407ce0939078f070408340879088e079807ea0800088a0810086a06ef0901081408dc08100712079808cd068506e7086d08e407ab0985077707b20893077007da084307c60774076609430750072307a7086b0739078706bd0771086407d8087b0854091207ab092307ec080207e00967094807e106fb0874098c07ef086a0728086a0846077607b90725078707520768079507fe085b082607c3079907df073b08e60827074a07d2077c08b10703080f07e606c6087c079505eb2dc5,
  0x801094b096f0799085e07e60794080b074307ef077308190749076007ce07d70742077f0815080408f10804078808bf07fb08c30836099a06740945085e07de07db06c2097a0792092d078a081e08d6071809e40882090607ff079e083206fd0889079a080708b609ad08fc06f9084e06c808ee079206a407b308f7080a082607180811082d08d1087a07d8084207d9085507bc082b0824078808cd07c8079208830761080606ed083207bb0871077107a807cd07cd08e6074a080c07c4083f079d077107fd0700070e07e0082f0937085507c407fa087f06c908cf072a083506e6082b0874078e07ce07fb09d1086006d706e2075009240777076d090307cd07bf08d3075007a5082007bf093c081f082708830803077006ef095707a2079a078508b607660717085508dd07af070407fc080b079e081c06b407f1087e081608f2076d088407c6072c06bb074a08380746082c081907dd07f207ae086e08c50781087c076807ff0849067a06bc06fb07f206f0089e095008bc0703067a0700077706c0086d087107a807ec08f5079a0871077707fa08630832078507eb08a307e508310701086307ad08120884081808a60848080a07aa0802091007f6086e080c07ef07e1067d077807f009110829081e08990852090407c0073707cd07e107fc0721072608bf07eb079f08170884082e0820076f089e08e108d607ae089508ab06d9086d09590856086c07e008a208f8083906b708ca082e081107b906cd0780088008570756079f080d073508ea084c076408f0076d093c080a07fd08df07f0083308e7077107d006c907df07f0091007ba086e08820857088b07340760072407cd079d073207b308150907079807ea06d9096f082208ef076f080307ce09c5091f080307dd087607a308730869082a0809087d077f07b6077a075007b307ef0722076107ca0810080206fd0728086e07df088407e9090a0802088b076207f2095b0740087907a308bc0829089008730884080c0852081e082b07f5077608e9085b086106ed07cf086808fa08ce08300878083a0713090d08720779066e087a083c090508cc086506e10735084c097d083a08ae07de080f083907ef07d808e9082e07240679089707cb07b6080307ec0780088407f2081207ba085a087d090b07ee07fa070508090759084407f808210804069d07bc077608e7083807e90859087a072e0824080b084808a907e00802086e087706a906b908c50750090e07a0072f081308e607ff077f080607c008a308ed06ef0857080f07bb082c07bf07ac077a086b07f707550775070a084408a506ad086607fd081108b30917093c0734089307e8080a076107c10774071e074c090a082b07e107100806072f0829086407d508f1098d09340790077b087f06f5069507dc2db5,
  0x80b07a00793082c080f092c07ea0768086408b7080608520685085f078c08d507e10709088f0916075007d3072f084208e1084808ac07ae07a8071308930864074407e507ad07d906e408360864079b07e008da085c07d2081108c908980888083806e207b5066006c2078e086107b007780708088106f90870083806830895083507f1087b07b7091906f908cf0736082d08eb06d607d70787075c07ed088f076607e008090895088107ae088707dc0768088206c70787079c078007da07d207d50971095a0728084c084b079808e2071e06b9072307d40886076607bb08310716084c087d093a086407df0861078f08aa06f707cd081807060870084c08740902067007000841092807ba080207090769073b082207fb074a0810097a074b08c7084f086108cc089808b4079d074d08ab08110965073b069f0838084307a508bd07ee07e9068507ed08cf07bd085b078e085708ca085907f2075107ca071d0700081906b007d7083b07ce06fc07cd0824083f085208b9077807ba088507c308e907b90750081d07cd07a007f2087307c408b808fe07d4081c07fa0883078f07dd079d08c607f107b1086c08e508ed070d0768086708340892071f085b0871086608b5080f079c0840077e06f0080306ec078f0775081907bf072407d208bc07b707110864082007f00794093d078e0827077c080708e407cb085d07d108170869072a0762090b09040770085f089b066f0711080608e5077808560905071b07a7077f0818081e084e0806085b087907e207eb070c08cd080a07c809a5086b0830080e07ca092606d50748084b07c3082e071d085307ad080307bc081a07ee07ab073207ed08a508830948078807e109b40798082b0798092e06f80844091c08aa078e07950798082e0749093407f707d20783080908b408810786075408d808d9081708be085a07c90829093607ec08aa0862077b0871079106e5079c0897080d091d07ea072b07c408b906e908a5086a081607f507c507c2078d07e0078c086a0768089c0683078a071109120827082e075107870722074406b108830735085007bc080707a8088f090b07f6072a079f08c00861081c083e07ee07a80830078f081e08870886084108b908c007f3084d075008290738073b07be08b60780087707ab0982087f07d30806078707f90796074a07850800072807f408150762084d078b080f0977092f076e07c6078808ad095c07d2079106b908170731079d0796069c07fc07f7078b073e06b007d5073807e2082808a0081907c906650808080108bd076c070608100756086707540776088307ae07d808e40811084908300845086a0688061f09d80816094c08a507d00820092a086b06f00739077507b7080907d0083d08520886085f07a507c8087d07962dc5,
  0x820081008820903068e07ab07b9075607c307b408210715085f067906e607e50827070807c00790091506ed07b8086a07ba08e50846085206c8077b06aa0893073507b107f707c4095e0833092a080f081908a8084a07e9083d08570872086807cd07a507580826082d07d5088d0872072d079e097a09810863098d08b408ff08eb0783077a082f074a087a094d0897088b085b07e7084d087108f707a20946087e077f082b0867080d07db077006fd07bd08d007df0997071007e208e408db07b908a207df07b508fd06f9087b07c808840744081206f0075d07340731075a07d708e607d608ba085e080b074a086c073d0719074306eb07bf0953094e06b5086b076b0818094b088a06f9077f085d05e4076507d208f108480785084f07320919076106e30716079b073607f2079707fc092808ce072f0801078608ba083e08a20756078207c60841088108d608470858093707fc06f508a207de086d06ef080407e9081707b0080a071f077909020805077507eb07ea081b07470683087d0822071908a3089107d20750074f0861077808bf073207fd07ca07c4087c07bf081309f506840908084d06ef0855084308cd0799086308610741081208a80880078b09050811078b076e078a07aa08f3077508ac097a08a0087907dd075407fc089807f60755080d090008c0081a080d084b088506de075d073c085e0831080d08850815078f07a10836087e083a075b075507d00791089106f907db082c08ff07fb084a083208b0077608d70825086b0797092208dc08ab081b07cc08650724078e083307cd084d0851073907d3087e06cb07af06fe08580922081b089e083507ec086f087108b007c4070f087407b9084307a5084f085807ee07a207dd073c07f4078d0590066d082506b7079c07b3083107850765077508750865080c082b08d2081e07b107b9091e0780080c08b10738085f0731081909b2084e079a0838079607f907090891073b07dd0938078307c0083207aa07f2075907ea089008af0878089b08c7079d0848087807f107ec07b308630752080b077b06c6072a07ff088c07b807e707c9075b080a083a06a4073f08b407c207e606da07ec077308fa076a086f0867078807f1096a07b506cb086b07e207cb086d08ff0765091b083d087c08a906ad079107a1080207bf078e08d3080607fc083c0714076207aa07ac0769075906dd0839071407c207d509b6083b077308be06c6091207d107af0813085307cb0913088007be093606d80744079d084707e2072808b30883077c07240811097007ae078206e3080c086508a7076c08080806084a0813091b07a7073708b9075a08150749072c0826077d08e2072b081607a40685079c090b079d087607dd07d1084407c206940835083a0869088d2dbb,
  0x7e0088a072e06fb082e082d074508b108470836076408070897078107d4098207fe08c00724084d076807fb073007e8075f0795079f07dc0894097c087a07c508760774086007b50880086306b308ba076206f7081d0710083907fe080f079608030752087a08b4081b089407a608da075907e208420772074b0859082607b607df0818091a075d08a3084e087a091807a3082e08540834073e06c4074a0781079b08a006ee087a08fd098108a708e3092507bb06ce08df07a907c007c00702081f081e08bd084907ce0765082206bc0763087607ad07c2076107c406f608a8075907e008e5088c08a7084808bc0814079107de075d096b091806db07b906ca082909810766088907f7070906b7089807d9068307d4083b078b06ef079a079d081e07f60802085707e008ca0888082c07b30870082707d7082f084307f706d408cc078608a108f107a6080807e107a207bb06e60884078607ab07f9077a079708dc0794078d08ab088707da089e08da07a0081807a90769087a08d608e90779077707c907b9086f083606ce08b5077307c3087a078a07e6078b082e06b907cf0988085d076f09210806079607b20706077d06df084d080e083107ee07a607bc0826080a08c00845081908f608f607b507fd087408e60879089006f3082d074507ca060007560811087c07b608cc08420834074506ee07b0094c08c6080908d6086d0958088b08a50768078f074d08ed085d08530776088a07dc08a708230785076b083907980795082507e8098c07140807077906cf089e0855088707a0085e07bd07a6076c07ba074908f408ac083d079708200962083507d507ad08d3082d08ae086e085706ab081d07a808320755086707a80869078f07400833087b06c3085d08de078b097206c306f10753080c077e080e07dc066f08a407b209a7092809df07af080907f00834087708a7071e088c07f907cd08940820069e07a0068008420929085108a6076807e208340928078a07900830091408230832079a0753076407cc072c0815084f082908cc071c085207ae07c708e3094708350744071a0879093c0859082308b507c30789081107db072807d3074f07ac06bd078607ff07f20824075f06c7088807c007f5081a08df08230817078f08ef087c073507e0078a07cd070008b008cf07df07ad07b507b6084b070e07400759087308190771081e07800812095f0790077207ac08c008b30856085c0880085b0810088207df07a7072f08c607c007b007aa097f0806081308f008c9077b07a707630875079e07e207b0077e07d20818075e07a407ed0729084207af085c07d2077e07bc07e50746083d084a089a0728079f07f007e2077e071909ca087307cf081207a30942094708da08cf07f907c6084c081308012db9,
  0x93a0877079307ef07fb07db08720797078e08be0883070108b10727078207f9083e07c9084a07b6088b07c0070107bf07ed08f807f5077f07a5087f06e20772090e08bd078d06cd07ce08a50879086007be06b10801073107d706e208d4091107d8078b07ed06f207a5088d08bc07640728087d0800079707d4070e07a1086207c208710795084207f1084b075f08ed08140898080408a207ee07ff0800085207a806f5093a07ef079108460828076407f208b2075c08300878079a079407c5083b077f084608ee07e2086e072a084508cf072607ba07550868077808ae08650713085506e50891083d079c06df090c086e07610860081f069b077206bd06fa07bd082008c207e6087807930883077f07a5084d07ee0843068907290716086d0851084408560803080e07d507480845084706dd08c4087a080c08950879098309b706e6086e07a4080e06b50891085b089a083b07e2085b06d507ae081d074408b407c5085708f5071b08c307f5090906ea08bc08c1074b082a074b07770876087a065f07e0074e092607a30680088f086e07470839083d07c60871082f080b076d084a07a007ea076708c308f308bb07b807960771080a09290841067e0794070607fb0848076b0863088607a1086b0896089b083c0805083f0768073607ce084e0896078d08860841082408b806fc07e207b806ee08e707f9083d08820894074607ca07700768083a0751072107a6086c07b9082b0882086d07dc08a108430736080c08e20853091606f907a1084407ae07b4071a087708cf07dc08200721081308a107c709610746083106e708b5075e085708ac08e407dc08c0081f0758088707fb07a3072008da0858084f069e07aa08460944091f08050836087b07c6080c073708a4086b07ec06b1088e07a808b007e407c1081606f2072e07d708eb086b07ff07fd092608ef0872084e080508ee07e9083b07a3080b09000768079d08ce076a080608c007ed07dd078a087e07a907a707c107c90828079c07d207b307ec08ea0872081d072a07840928081d094f0772081d07b70846078c080f0802089507cf09a307fe069c090407b106d70838085f07e208e7083b089b07ab07e20751097507ce084c091107fe077608b0085f078108420653084206f4078a0803082b07bd08320742073108a007ce071f0824070d084606b70785077b07f4077907ea08b507c30903089f085507dd07f3078007bb066d084108c40739083e07aa07f108650817081c082b0763085708610891085208730832080407cc06ad07b708d107800866079f0693087d08720711083e084a083c075907e608810865077008cb079b078c09270816079d07f1074c07fa076b07e70841070308bc07850854086b0713081d086d08b007df08d62dbd,
  0x85c081909e007d20889082608f307fe08710932087108630675072b06e9071b0827076807da07f706a507c3082106f20865083c08d9087007eb082907a108c7085107770859078a0a450860088b08a3098307d508b2087b086a0608077f07f508440831071a07d907f507f707b307e808c10843089907ed078d088d0865088907d607580914071d0930066108c408a606fe09c707fa077f090e071e085107ac0715094807dd06ca081007dd075f082407040912083809b6085007c9089507c307df0665079506f4072208710769090f0741085a06e407e606ef07f908700716084206f9089e089b08be077c083d0865093d07d70860082e08ff086408a2086e067508ec081908350722080209180945081f0831086807b708ce07b0073a084008200759071e08c60731080e0838082b0778081a07dc07780741077d07d40803058d08240820081207d90888074807cf06ce07dc090408df08be085a079b082406f507d107aa05ba07700937075e07890698076207a8092107f6089407da07cb082a07be092d07c7075808e7074a0925085c07d408b00871072006b20817094c086308aa08a1084106fd080f080c0847083e06a4088d08c107f508010a0f075409300759091e078d094a0822083d08a1082d088407d8084406ef0706086607ff078a07db07dc07ab0776080d072c0900073107910915080708e2075007160909088f0808073107b80807077a07e2097a095108a60761081407620807080a08fe08ef0743079c07de0821073107b407b50675079c079d0871079308c307be06fa09a0073508da0761084708630702086e08c2078f0805091508d1070e08900825075b0862088d094707d5084106cf08b8074807e408f60815080a07c00890078f08ca08b3072a07bf07c2083606b0079d08a3077007a007b608d1083a087d0843074207f408e308d807b407f5079e07e007e407ce0760082f0727072c092b07b8088807b4079e07c8081b072d08f608b1085607a8074b073c079a0792078407ef07f708a109db07420807091107850839081907e30974081208be081f08bd06350752089e072208970789085f0726075008f607e6088c07ee075907a80887078f07ff0852075608b4079d079f0867085807fe085806d708180857089707a6082707b007180729089a073d08ad075b092d088606d807fe0842069208ea0912072107ba075b0851075d07a1079508da095a085a08370822081f071b073a0802080e07de090308bc070a08eb076f085a073f06b906ed0984088706e1079d091307fa076d08940878079b081807fc082d083f077b07c60828076208f7083608ae072f08d508a0085307b006ed07ba07c20872073607ac0863085808ef08e606eb07fd093807f70852088a0873077f2dbf,
  0x6ee0818083406a508680820073e0732093008d1071c07d309870846081a06ce08420822075408f208950770069408a706c8077808950759082808c9082c083b07da08ca094109010807089f0644084c08db085e075407e00755073706c10741079908ae0770076e08120832077f06a10741081b06eb08d808fb0836081a07bc08e507f6080908f308c307fd07b5077b088807e0073d072d08c40877089c06ed08880883085208600935062907ca084807b507b607f306fb07f6081e08e608a0074807a108620793073b07bf082d07dd0867076e079b07910719086507870706096607f107fe0660084e07be08fa077e074b0810088208d8087007f808900818090d078307e3072e080607b107e8089906e30950078806d0075f08570840075707d60766076b088708dc07dc07c2063c082a079e07eb07b80a18085e074307ec074808c80763083108c807a30784072208d0077f08b50881089308db08aa07d0085b082d0865084a081406c3077c07cc07c807eb082b072a0761081e088c083608060724077d07e40880074e0777082307fe07f406d507d3068407c108a8087607d9087007dc083708f9085a07c208d209250856083307e2087c0824069d088e07ea07df07ce07eb088b07d20783078c075207aa07d407ad07e407a8069c07ed086607e207f10790081107d8090608db088b08480851087207d708be0871086c07b6091a0790085008860925071107a7081f07c6088707ef080908950826081908fe07b706d109b0078107ac08d507ac08010804094c06ab08430910080d075e075b07b5085f08ee077908040748081608a608e306bd07f90894076e081406270816086e07fc07e70767084d07cd07450875082a06eb07ae07ab06890801075006cd07a80736082a079c083109be08480717092a09360899077607aa07ad06d70841087a075608ec07db07ad072d085807cf07bd07c708bd07f3087907d9081206b607e108e607260768090d095a08f308bc077307ee08bf06ce083c07b907d607db08580872080707210893075a07f3070408510832081d07d00913081206d007dd083b075a07a7074107df07d70714074808f6088808af0852071b08c508c507ad08fd0680085f07b007e608be09b4071406c308a906e60781078608b70759082b07bc06f1078f085006ef07e707c8086408cc08dd0716084c07d6080c08bd06c9066d09080876086a093e09df07b3076207ca08aa075c080f06f80876086207ca07bd089908ea082e07cb086608af06de07a707d0087e082007a109340806072507e80703083e07f80854072107f907ae06c7087308890824083908240969075e075a086908e50795082b086808ac08db074407d007510903080a093107280688081107e6083f07a22dbf,
  0x827070e06dc076b07300927090a0830083207d1081f077308080876075a07ac07c2077507ae091007cd082b07f907c6082c07af07100800079f0a00088a0798077a07640781094e089208f508780719072c082b08ba08ac07f6081e07d606f6076a07bb0933082f07a5093807ae07a806ca09410782072908b307130812073408d9088d0756082107a808960939085007a50846076a0739082b071e07c0077d084a085a067a073706bf07ac055d0788083908b607d80761079007f1081c071d078708cb096b099007e80631098a090d081706ed080d072408d108310873091c08e0085c08b608580800088c07d5074007cc092408720921075107d6070f084008f907a6073108ad083107ed07560774075d0795082a07c908d4082c081e07610787089f07fb07a2071008730843078b07b408d808240830083f07f7086c084e07c207e30710089608ef083b07f008730774086c07370708072c073f073d07dc075308e206d0075e06dd08af0768086b082c0821071906e30813076d07dc08d809640837080408f5081907ab06f80877073608ca07bc077708550673078607c80690082e0783073c0860087f080507d307d1085507540696084d07450790062708da08da080407660781073607280859078b08790855062f080308190918082007ea0834080d06a00861085f0928086c0812082c07ec074207b60750072a07bc08b4091d0788068107d508480790074e07fd08cb080a0858062107a7076908ff07b308a90816082607f908990862082f08450898075c077b0748074e08a409300730078e08fe074a08a4078207ff094a089e08cf084a08ce07be082f079706e1080a0847083e07a9076e06640880081c07f00844076b08cd079e08470866080708690870080d08a0075b07920812086a0820090e0883081808dc074b0821080c08930689074606ce096a08300721081c083108cd073e086c087f09a307ce0758085b06c10785067908690800084906220927074708100838092d08ad0906088e076c074108680802074607a8071508600856071207fc0746082d08d7085f07f9097008850840076f082e095b086c082f07ca092107cf076f081a081506c3091306f2095508ba07fc079b082f086f08d4068a07d7073207bb075808400832082a080308a7080f086407260795086208ef082d0814096507fd089906d508c4082f07dd0938096606f606f70950087908ad090807f907c9097b078d06ea08dd07170792073d07dc083c0795091e07e30748078907ba0787085d07d708860a07089106e508ac070106ae070308f5089607e807b40828083807ca0649064b06af078108d608a6082c081e06fa075d0754082c083906fb077c06b3086e0898077d073e084e087c07d608c92db3,
  0x88508910918080f082c06b0084c0776083507b10786068b0817079e09650775086e07c00663081407ae08f0081d078308b906e3074f08120894073807210839078c094d08410839079a07c807b907d60891074108d20789075208ca08260906065a0916085207ad07ea089407cb077907520953087108440785083708a8077d0859089f064d079a084f07e9087f07de08a507ea083e089908c6086a07b70793069607c8078a0893087f092e08c80842093a07db07250899087a086a084108cf08140737073007ef08a4086507b806af07e2086a08ac07ef07540863068a0882082f0887087e07cc081f095b09ed08960739080708ce083a081d08560693093e079007f106eb07540705079b0836078d0774085108660811068f0714080907dc075a07fd08d1073c08ca08ed0731072a07c1081b06e5086007a80814070507f507ad0894076f091c07c6073c071c07470804068f0800083307f308bd0715088207d907ff07da0865071e074406a007cb08120761075c085b089f07ae077008e708620840089e08790815089909050734078b084e0777077b0821088008b0087d085906f4087c085d075b076507aa06fe0737075d097b0972071408cc0707086307fd08cd07e40809072a076c079007c507f60853083006ca072a08c5083007ac08310679084907ec07cc07dd05e4070308b50781083f079f07d20799076006f308290857083e07b00854082a079508680881091e074e079707fb086509ac085d08c208db077809000793086c0810084507a1079b075c086208260817089506aa076108ee0718087409ba07640759071c071d077d07e7086b070b07ba084d0937080d08b509070869071608a907ff078f09a208b6085307840788089a07f6079b089d0796076b07bd07ce072508b1071606750811084307040763082807bd0911083f076a084507f808cc0755081f09aa08c80810083a0715070b06e8086d085d083c086708a207fc063c08f408c60745082d077a07e7075e0851093b08d50904092d088e083707e307ea08650792086607b707f006a10933074607fa07c908db094507c7084508700735084d07fa0854085307ca08c7080e085907bc083706b208a307c906fe089a077507ca066f0760071b085108530781082d075807e6076f0813081308a7086006d5088c090007eb085606e0089706bf07f30797078c08bc089e064a0885072d0723086207db0863062908e70900081e0722080608820658060107c7083b07d70837087b06d5082a07cf081206e4075807c90793080607cc07f2087e083f082806d8081108a806c507f2081808b2098707ce07c107e40906094f06b207d2078908bc077f07420971077e088507df07290826074807f90942081608dc082c2db4,
  0x7aa07ce07c607d50840077f078506de0900070807a0074f06f708f307dd06d70805085f0837072c0813075907e4095007850842071a0857080106da07f9075e084d07e207d907d308da082c087d077e076206d80814080b0902090708a70762086e098407e6089e075307df07a7077e075b086108250877092008d308d7075206e507b10828088a07710657081e0983090c0808085e07d508510813082e08a1085e088a07b8071e07cd07aa06f108fd087707df099d07e007c508e9089e072d0823079f082b076c0827086907cf0878082d089c0790086a088e07390903082b0825086708c607c20810071207f30782081c0834088707ac07fa0854076e095f085d072408ea087c094808b007ef0856077a085b083108a207f9096c089c080d0744081f07eb0808085908f308cc07a2079707d50724070907e2091d087e084107ee0834077006dd0851076507bb087e07ce085c091a089c0886084407f106dc08720722077107c7076a08720903077a0876083808b3084d08780858071c086507db089f082c08570849081107a9097d07dd0903081b0838089b0867078d088e072e07dc06d30813071108ec07c0086608b008d207e5090707eb0875081d0834080907f0086907a5079a075708ea07ff0848082708c007d30892081807b1091f0832074507c509130894072d070d081507a1083807f008450819081108670856077908be08be079d084d08cf08dd07d407c4081707ea07e207d208530817084107ee099708120823076c078107de07d4089a0833091607d207ac07c508eb089808ae0776084b085b07a3073c07b406ef080c07fb091307b708b007dc093106a907200816072708da081507ff0719079707b60728093a07e40899085a0890070a07c4085b08290859083f097907bc07ea07a708860734078f094b08be08a2067e076c08e20776087d0822082d0759072e07e8080f08a008cd0709074908d40836090007ca0898083c07f107f307ce0831076d0760070b081c08b5079a075d085f08b1088508980881073f0812088c082e07450827078008b106cf0740080f080008b306bd06e1083a085d07c9088608050725085908d0090907c2095a078107e40687087907cc083b088107b2079008cd079e0884078c075d0872081708e3070a07eb079a084507b5073408eb087807ed0828078508a707bb083b08fc076008ea07d0088207b5081b084108990840086308140797066d08390776084d0851088f07d807ca07d30844083508f507ed075a0857079c081e077407c4075809ab07e808ef0801070907b907f708b20a8f087d07d2073b078d0802075f06e8087f073506c1081f079b088107be075908750872087c0846081c07d30823075a090f07f6067f07082dbd,
  0x7d10881087b066d09fa0736075205bd07e90766071c0740077207e708c507e807fd079e083a08c90852071007e207c108220833089008ef0723076d08f3087107f808e508ae084107f708c3080e0842086f094107020831082d088a0872083007dc084708fb0832076209750838068608f7080107af098b088b0765081a082408570847071f08a707a207f0060b07e70890082507eb0845072b0683072e08ca07ab08040876086b077b090208dc093c070106c707c7089608290774076d07c2087e07d2079f089d08a808ff07c606b007fe078b079607200922082f060408ab074e07d5070c088407d9070007b5076007cf071106a008cc095306ec07d7081e083c077208ed07fa08a2082a07eb077f081a08b708bd089607000850078008aa085f0880072b07d7087f08160856074f079c07ac0835067b07b907de092707f607a507a9070907eb0876086b07a608990898080c08ff0819082107a808a9087c07e708500799081508b207ab0873087206e9072208c108ad07f108a905ca085c08590763082a0798093307e3081b081a07a00773083f08290767089907b10829091d08b3078c08b508ea07c2082707df07ad06a0075c0762071a080607b2070e069107d50768075807e607fa070e07fb0702093c082307b108eb07e607aa081107db083e07a9086f08200828097806b6084e06ea08d9083808ac087d0836073d0843081507150741086507f50898071508a0070007bf0870076f07e8081508f307bf090b086208e30837069f0785082007b7079107df0825079208d407f108c4086f07fc0755083e0821086208240766084d08f50865076d084f0901079807fc07c4087b072c08cb0845082b078107cd078f072507540810083d088408cf082a090c073e08740896088608660850077c0756083807c407eb088f07fe074e090205f1083b0721080c08ba0888083007ff080d066c072b0838089f08f407f7079b080207e308ca08af0795072607ed086008fa080d077108a507c10770076e071d08be07eb090f07b408c2075607fc07ee06ad0946081907750803074c089308510749087d072d07a6089c093008ad081208d308f7080a08c707f0088a087d07a8077407db0926074b07f4073006d60817072508320740092a08f607e707ce0823088a084b06e7077007c1074d0864088a085f0781080e0815076e0738088008590845078d08d3073106e8078b077708f5061008ed0850088c08290880087b063e078207b60721072407f9076709e207f40872081807a706e307fe081607c606f2085e08ca0740080607360852084e08e8087f08e7089c086708250652080a0835087907a807e106e7082f07f508f708b708fb071407b708060a2206b6086c06e708172db7,
  0x7b9088d07e70809073107da073a08b7088d081608bd090b0965086d0747080b0781080e08af07d20836070908ee07e4073407f90894079f07f3078a08b708b507420802077d088808b6074506cb08d8081608dc08bd0865075f06cf08e807ee06ed07b7084c07ed06db08ae07df085d0762071507a70811081107c7076507f4073908fb0819083e0788073b0823070d08250745079007b1087d07de075f08550795089d08c0085b06e8068d082008ca08660800097b07d607ef087d079308040758075f0893074a084b07fc082407700808083c0796089707f808f9094d07560891088f07fe070d070307c2070f07550809088d082b0671074c088c09990750086f08080964080a089e087908f60827086e089e078706c808d7080806ee07b308a6089c0840086807550724087d083a084808f5075a080907f4077206710778086d07be06ee07c5088108150818078e077d081408780803073f091d0728070706dc08ae08e60801075d078f0796086908da0867071906bc08c8075408a209820897095909c206f40730077108e908c108cc07b507f1085007af080d084b06db073e082507de07570827080207de0849094b082a07a10815099a0828084e0735089b090d0808087f08760795074b085706a407c308b20872082707a508c9084e08ad073a07d8091408a7079507c9088b0927062907aa088707eb07fd0826076f08a2085c074c07f307b6072507df08c308c306d1088a07f2081e07c10857075f076407dd07e907a407f9075d072008a1081b08b10933076f086607e00774075106cd07da074b07eb078f072207e5089f08ef08a807cf08e007c6080a06ff0838073407fe0617075e08c2088d0950085c089c08dc080d08780704079907ac079f0730072d088307ef094708ba096d07e70882095207c9083b078209bd06ec07bc08180874073907b3083a073e070e076707cb08d9092508d3081607cf0776083d072405dd073807a007aa07ba0923081607ea07c2079507af079a091309d108170779075408ba089007f407f20758092808d2077d06c8094508ff074f06fc07be07f909720853092f07b20761087c07a908da06df07af07b3080006e8076d082c07ff0849079908cd095607260765091609c1081507db06dd07ed082f07f8092107b4084f06d6082107600868085e09920718084309400825084e081606d0089708720793081807f0074f08ed091707aa07a709430922072606de081007e60839082a07d7072b081707c3076807c908aa091e08c50742073408ff076707d7075807d007b5083007fa0900079c07e4075d0878073e08b408aa086d08cc07fc076c08800652073908c0093508ab077b070c087d092407bf07cc08d007fb084e06d02daa,
  0x8eb078006c9077707af0942072c08aa086d08b807fb08550800087d0787081f08190792077b07ac08ab06d7080f07cd07e907bf07ed081d07b10844088e08e9074d06a207bd095f08a307cb087c07ae089007a207e307e5088306de08ab084d085208130814084a07eb088d08c2072a07eb089e07b60879087106be0830097008d0089f0923085a08bb0725088b084807c907330831075b082d08c606e207dc0854081a08fb08bb08fe07bf0858080308af06c207f5073007aa07e8085d07c0082d084d08a308040746081e07e5088d09220788083c06f907b2081007ec085e08140800095107ba072007e0087807fc08aa0709072807d0084d091007fb06d508a00714087b07a00913060308a208b20772075f089207a307e107ec08b307d20822073007c6084007ad07a2087c07c90901084e07ed08b1093f08a606db094408f607db08e7064808bf083e0688096107cc075b0779081b08c208e9085e0781084e099d07e4066707c4091a07c5083407c207ed07fa0749092507e507fa092008b6075d083b08e907c5089f080d0878089d06e2079f09c90762080a07dd06ab0762080007450809085207ed08df066207880893071407d00836091f081407d107a807aa078a084f073107ae09650917074f083c07740792083507f2096f080909ad07aa07ad083808ba084c081307a607cf08b7072506cb082007fb07d8082e079d08f4086d0733075a081508a008650806067108a20894087007b307c007880738072d074e0863084c07fb07ff0877087109300780087a067108c608da081f08c3081708200947073606e60683085a07f4072f075506ff07d9086207ce08ed0828072b0878065e0888078a077707da0846079207bc087308ca07a908470863073c08c2085e0726080808cb09a7079a065f07ac080c088e092f07ee08ba07ba068b07f0079606b2066e06fe0710082b0793073e080807f70682090f08d608fe087c068207c5079f0869084207fa066e08250755080f08c708c9071f07ce07fa076f084c094f07b307be077208aa081508dd08650810079c0842082e082008560732071009670864074a073f082907cf0864076e089f0773076b07e806fb07f0089e091f07d7081e086a07f20a3c0795091a07b0075f090607ef08a3077608d707a7081d078607c207cc0817085d07e607be07f7086407a4070d07a5076407e3076e068b08ac0983077c075a080107c40872093b0825075b08600832078007f80858071e07de08910780088d080b085f07cc085607e407730899071a091a07a8087809ba0882090508e108580858081907c006ed07a1085d05ec06b109df084907b908d607c808df082c08fb071a069a08e7087507e6074707e3077308512da9,
  0x86d093107c2083e07410917081d07be076a096e085507a507460850073308c90861080e07f9080408770754077306fd080b080f06f90860079109020814079a07a6082b079b086f0978071b082b07a407c807fe076c08b40844097e07ee074e0895087908980942082b087d08ab07d5072a081b087405ac0897079b07c6082407eb08a508ca087c08c806d107e709b2083708320999093f082807e807ce089a0796090d07cc068b077b094c077e06bb07b706c80874080e07cc06d7088907e006e006c6095b085708df078007940853070107a9089108f107d807d008d708770946068a07380798089e073b081d087e07ae07f20845095107cc07a8086f072008ee089807fe07d5092a08e2097507f6078608d607ad07ed08a9083207e208e7077007eb08b607e407f8083106a10761075a08070843084006e506c5074907b508bc073707d50789075908d3074d096f075c06c108cf07e4074f0743072607f507f407ed072a07f50728088f090a076407c708a1079d0799085308f308350787085207990807089a0655089c0864087c08bb0775080507990812073e07d7085d07a6096d087607ec0808082907e0072907e308b7086c078c0721074707c4080f090a0745075407fb086e09cd07ec086c076207ad084007fc07b4077208040922084f0881080406fa077e07f6077c092d0953072e081207a408cb077407b108cc085f084d06e407cf07bb082508b7080a08a9089107ea06f807b308b3076f073a08b5074607f7075408fe07f00819072c07c0071d075c0848085905c8069a07d008360878084f081208ff0877070c092007d1079808b808e3078508ec074e075807ea08b107e5078407cc0854077008b4079c06ac06cd06e0088a080c07cc083e083a07a907ab07b207b8089d07d10915079807ae076f080308fa07ad07c307dc080507ab080c0937070b07b508020845071807f6079006fa088707b2084a077707e9086405fa06c0089f07cd083f0756076807b008a008dc088d07fd076e070d072f080008370873075e089008dc080906910828082307ca076b089906e108210895077407fd075c07710810072e0829087407c9079d085d08920815082f07df07bb07f107e3077906a20827077f0779089507df074a0805073c075b0701080e07a8078907cd0814082b07c6072a07a0086d071f080a082607c507ea082c081f0753085e08a907920674087b0731079907b0081208a607e5081108b808d4093a07f8073c0726074407e8086607c7084d079a08000824085d075608e508ba07ed0810085607a807b607b3084307d407be08770735081907e907a107d306eb08250747083b09480785071b084707f507dd075b06d0076b087d086e087f2daf,
  0x8770763089f06f4074d083908a407fa078807c407f408b2085c06f507690773087807f3076b07c70747081c075709470813084708cb08a308990808084f084f08d007c907dc07830767088e078e074c0834096d0843087a083a0823071207680831089d07fa074a07d107ba086f06e7092107fd081f083f0888079708290793069d0829084008480845084f07c00899084008f5091707eb0908081c07ea07ac080908110712075a093b07f40884079d06d1087607c206e507e708a906f506f3095408230684086a08a808ab0847074108bb071f07a307b3069808cb08070852079007f7084908070776072207780738076908b8079508da082c07e106ea08110865076006ee082406b007ca074b08e4085407da08b008aa080308460820072007f60841074407fa08520887073c0806078306c9072f06cd097f0870075608ac072d07ae06e908b1076807e108f10737090506a508b708a807ff07fc0741089307ab07a50919079e0856073908d7081e08f1075a07c207d907840915094607f9088d0787074607b108a307ca0750081f083909fc071b085b08e7082107fd08e707990725082b06fe081a072d080508f1087b08ce092107f10815085b07ab08f008d008cc07a4090208620855087908a107e607a607870777087c08ec072f085a072507880647081d0805085406db07da07d7073707ad071a0892092707b307e107c507e90843077a0816094a07f50927084606d1081d07d2081b07a40892084a077008b2083908a7082007fe072c08ab0849082607e406f707f1088507ee09670810074a07e207ed07d4079e06d507d6088e074607900770080407d5077e086c073e088907f30829079508ef089d07e608bb08ec09fc07ae09090723074707ff0833076007890819086408d507d30742080007f407da089c0780084307d3083306b407180761080d0838077d0870066307d706b70866086407d906c1080c088a07ba0931093f088806e807b8075b0940078a086507a907da07d2086e073707e207ff07c906f4078a081607e007d7083b0819084e06b6088506b20894079e085c08420908086c08d80666083107e10773070207ba080807b7084a086107db07aa07f807b2090707d507f707e308a907dc0814084b086e07e707d7079c08c3064008d4082208290849085c08ca0839070408be092b073207f70854088407a507b507a8072707bd080c0840077d0878078607b0087a07cc073b07c80785078c083b08fa07f007d5080e076607c20970093408410813077908870751074c06e6089706f907a5080d078208300846089f06a308bf07fa06fb09b608370866081a078409300747076707ef07e30837075d08d20a610a7f0865081f096a2da8,
  0x8e307c80730081b0852071f084108a9075007ec099508e7093108710797073908ea07720742087307d907e008660996088c08dc06f908250764086608660874078b08a6081706390819082308eb0774077509ad080b06fa08900754082e085e0883078f076d072c07a9082007ec0814081c076f087107f7090f087607d1076b074a08da0803088d0811072307ec07ab0894079c083b07f10790085f087607a10758086e0855090607c308d8082b079f07ee08fb073e0794077e0782080e08a7084307c2088f07c407de08ea06440873077d077c07310872082606e20790080c0736072b075f08e707740793080e078009cb086409050731081a07c10815093f0938075b07cd07bd07ec07dd0800072e0837088a08670897084c077107320814087007e40859080c082b0895083c07fe086106fa08db0860067407ba083b086908810760096c07930814086207a7080f091f08a607cb070f09c40812083b070c07d907ac079b0844074a06a60934084507f70817090b08a10723088008d7075f090907a807fb084107db06f0087307780827077b085308cf07c007fb080007fa08090748091b07a7085207c5085c0881080a0890088e08f708020897078f095c0785082a0756079806b107c109be085e0716095e06f90875090306bd0804081d081806dc089e0845084a08ad089705a4079208b1080e08c107d808b20904099e07b0088a072807b708a407760776088f087e079307a107a708ae094a07fe0642085007b90872076407fe0776076107ab0880085b074f0771072b07a7074107bd0737095e075208560741086207fa088607fd07c1085607f407f107dd083c08c208bd06ea083507d20890087b081e073f08e90764080b06f7073208e00713086e0850080d088d084e0841066807ef081b06f10830079207ff0766090f07eb088f08a907ef081f080207b906f0083307d3075a08350878078207bc07b707b7088308ae0883086407cb08770859094b0769073006f1096a0756085407b40786081c082f091308f107190749073e086707bb08ed0949076707750765076308c206e7083e0870092b085308dc07cd078d07d4078408a807ae0a2a07c607db084c079707a706e6078d0812079e08cc082b070b07ab07b1081f081808bc05de080707e808d207d508b607bb0656084907ed0998082e069407f407fe074e08b007a307da07d608e3075c07eb07a407db078c08d007ee08d0072e07dc079008990805076208bb07af07f407a60816083a07f8082608980957089907800877079007ca07dd07d20901089108ed088307910767089c079c06e607360786086107fb0700085b06d607ee081d07c208b007fc08280781062b098c082a09042d8e,
  0x98c08d707ac089a08800724080e08b708ad07e808660813066d0789077e07b306d408ad078008e709f7072e0754091207a0084408f308f808aa07b108500805092d07c008270860083b088d096708bd07dc08a707c4083108b0081c081b07320772088c07e807cf080307da0851079b07b007d2087c082d083b06ed06fb08380826088b06ff0865073307c60824077b08fb079b0729070f09bd08ac084407d207fa08ef0781082c0787084507a0079407ac0655087a07f2089a07c507730872088208c0082a07330923081508e7073b0864096207c5072c078807ed08d506bd0878096b084b08be074f070e07be07f007f20802074c06e4084c081107d3087c07c907ad08b907d507bf090b07220859082f081e0888078807e408ad07da081007c506ba0823079007b1080f08d3080c078a08910767082d0915073707ef0977087c07e907f7099b08c4077b08f8097d088e0788075a095008f3092c0938086607b406ec08d507d8079d06f7078007d906c307f5084d07a2089007d2081b088d075b074a076206af086a08100838080e0840085907440840098b086807a6079507f508de076907ce081b0761079e06f9099a08ae071707d507c405d4073107260805071f09200a77083c0756078d082208a5073b077a087a087f08d607df074e093f08630672078407a7084408000880083f07f607b20782073106dc071d082c0892085e078d07e9072d079a090d07d30764080f07d2077907a5073d0822088f0909089407ff08f408d008fe075007d00903089d08fd06f4068a088b081207a1071306d406d5080608680728085f09200705093908650894074c0811074807be06ff08de084e083106d407f208a407f7097e0833080d069409170894087a06a20786090707e5066e0828089707e2077208ea08a2076c083b08a8077c08720775083908b70741097d09ac080e0796075e088c085f07e30857076f0862075c0835065907c9074d0821078207bb0807091d0977095d06ef084507dc07bd066f077b083607550800078c0778083507d90831083407d708d1094e067807d60725083306ec077007da0761075b07e307de079b081906e007120736072008f60862085c074d07fe093f07e407a2071e08bd072b075b088208ab07e5093107f30796093f0884082d081008180873084107f207b4078d076c073a08dd081308520882088f07fa07a1081e077706d207f5076b091407e9084e071b094f078a07f508e207a307c1085908f607d808f5088007440795081d0852085c0773089a08580854088c07d5078508aa082907cc085f08c007c20651092407bd08a80800090608dc07a307f1089d089107640839084006fe0917080f08ed06832daa,
  0x8b6078007fa0884074707c3085f079907e207f4087607f607ef08360774081e070708e107680885082b0854091c07cc07bb07b0078d069206ad07fa08080875083407ce078206f70951080b069d086d082309ce081207cf077c08ff079c079007e2080f0848079c07dd08ad07cb0893085707dd076007ab07d108630842084b08a3089f084f090106e10709073f0797091f07bc0755070807c9080d07b507ed077f077508cb087a07e507ef06e008ec0719074b088d07fe06c707b30817084806a2077608130800081807c7073007e806ab083c07920793086307e0091f085e07e107f908ac078a084d086e07d5083a07370736080207db077e085a08a308330818082407e907ad0797087b083007cd07c40977080708cd076a079008440811070d08630830071c08c6077208ca0876085d082a07f40753087808780771077d084c07fb088a080808f707dc084108d108c30825084f07ee081e0972083d087e09050945080908f0091506ef07c106ef08e0064e081507ec07e80796090d080108ad075308af07fa089708a1079b07f6086907ed0800084707710727097a082707b8083107380753076d07b7084907c307f50801075c07a707a8075a077f07fc0892075606df07ac088c077a07b507eb08f50754081f06c009050754080b081008f409470713081d07e7073f076907bb07f90979086407f1072e08a6094c079607eb0863094b082707a007fb076c073406db072107ad07700739072206ba08e809d0078c085207fc07160828075907900789080008e00790076c08ec07ab074307280841082f08b108c606e5081e08280718089907a20791080e07a106ec082e07f6081e073f089b07fe083406fd078c072808e006c4085b0806086607f007f5073d0837074407e707c8082b098708b6088d088a06c907eb087908ae088807070691081607ff087a07ca0860073208570768092c07c2077208b7081008ab0833070c07bb076008370958086908190814090908b207fe079c08e5076a06f108f406e607c70648091b07b9086707b60933070a07cb0a0f08ce07e3080a06b507be07ae0772086607ab08180873093f0976099507b0072f072007c808bf07ac073407c607830857082007e707ef077108e107e307e7080f090507b007e7086f0739085d081107af086208d808680821072b0707087107e2081607dd096307230908073b06e406d607f9079b085f0813085b068e0811073c08fc093b0898085207ce090c06e8074107f707ef08c007c7072b07fd07e3089206e408e10927077707b50729083308c8090d07b0080e07410845073108f6093e071207bb085a077e06c1082507e907b807a7087b071208e108c808b307722da9,
  0x83507a1086008900786093108ac07b207f2077e0888083b07b60859073809f70737081c07a4085e07a4085a07e6069d0840077f06920879082e08f007c007830885072008a807cb08a8074c0790089807a507d7078e0894070c07e107f0082306d007c507d907a507a808df07730885078e09660735078a0849087d0809087807d8071908ee0813079107dc0866076306d508a2079f07fc083c0717072408d10894082406eb084505dc079d0805080a088e0738081107cc088607a507c608b2078d079707bf07d4072f08660747088707a0070a079f07e207dc07a8080f086809bc069608fe07b308ac059808d407f507f8080b086e0927082408970766064a084607d5078b06eb0817078d074d06ea075707dc080a0816088c074207b4072806d00768080b0810073406e50832084f08dd085107cf078808f6091b07f0082b06d4088109da08a30801080709b6077107fa099207b406de075107d10800076407d1073007dc0787080c08ca07f4087707fe084a088507ce0720077207bd0837085307c707d4081507e908fe084c08320792072a07d9081e080d07a30a25078107fb082b085f0902092f065f07bb0775075e07d9082707fb093f08cb077506cd08ab089308050840079c06d90852091907c9078a07ad07f20806084108b8077107fd083a07b807b9095a06d4084a090b06d207e2089107c7084c07da07ee07f1072808cd08620710087707570756074907b2088008d7076c082a081607ce082f08a707a207fb088907c7079209fb07a7090506fd089408d1089207c0082e088f084e073b096d085808d6088f094107cd088c0921088408a107830869081607b9091407ea0886081108cd074b08b2085f07e3074007490752068907c009bb0877072808350723096907ba07d006b4069608ec085d089708d507460784089608450885075e085d082e0824077908350846081f08c3072b07f9097607fc0847082406e907a8085f09cd07f30780084707e907ce075007640782084a07ab07c707bf078b074307880910064d07a207f3068008a20752085a07f4099b082f07cf0856074908420810082207dd08c4078307b3089d0906080e07fd0907075a07d0085706e3085a08ed08b3076d078108f206e7082c096f08480807089a08a007f407db080b075707a007cb076307e608290747090e08ad086606d107a307ef0829080807d708ab08d807d3077e088707ad084408a507f0068507970953091108d9073c079d08c7082b0798083c075a0849068d0733071d089707790901083c081707d508be08a20846080206fe088a087007a0074d0921076008880828066407d7088306c207a2084f089308a6087508c906ad07782d87,
  0x88608020862096707c9087b08ba07cc08b0076207a706af0674071c079f07d207cc07fb07e4077e088d075407ca0843082e0721096a081b06b2073007cc08ab0727073508bc082508a0071507b8082207e3084208bb080f07480718084d07bf083f086207cc07c608c40719099607340615086b086a07e908390783080f075106cb06e807e5080f082407b4073f074708b10722080607f3096307b506e808780846078b080d07e607870851078d07fd074508f80751098e08e2081807f706da067f07aa08060800085008b1083c0975074107c70728082909d907c908bc07f7076c07b2073007d1091708240985081d07de07f3077e090a079b07ed08ac08eb07eb082c07b408af083a0860076a07670657084706de082f0830073c070109530756086b07c107cc07dc08d8073e08580854078e09480718069d06d4080c084d06d2075a096607b2077507d906c707ab0710082908080844076c0806076608200815077c06c8072407be0859072e079f068506d4076d0890089f071108d407a7081607d60831088c0974079607cc079b069a077a08ba0857088008f2088d08340857084e081c08a10756076f0909075a0836089f07dd08d8073a0929088108c907db084d08a4088708b5087907ce07ea07a208660714082e075107e007cd083707c00861075807e107f4079b0738069c07320830084608c307e7070e08600777087407e0070107b5089c06d506f506f406ef0769091c082b07de07af0906086007a506ca0730079207e208fa08fd08180780078a082608d208b8075708b208870907084d070e083d085c080e088408970729072b09ad07ec084207bf0732085c0882076c0770071c088f078a0671091807f406700694078407f00944079b084507ef0815080e07b5087f072f096506bf07a507bc07d3086106e907b4081b085a0950076808f808bc0834092d07df082e08730943075508da0872082008e00934076b08c608fa0827083d072a07aa07a00808071a0844075507c107f407f20855081507d907f007dc0760083507d507b007fc0849095d0919079b07e5071307c1082009330745090f08cd08ad08e3085508770928079b07f4083107dc07fb07c40841078205f70895079a083008110724077508a0079007c507c806570650092b088a079708670846072b07b4086408810764089c0819087507d806fb097008770746084e088807a5087e076b06b407e0094f082f06de08d9072e084f08330811087e07d3091d07f0084406c407bc0799076f089907960815077c069c072206c407ab088909760818089008510870094607a0085e07f9072507c907b206dd07c206c1089508c4082f088306fc096c076a2d8b,
  0x896084207c607cd080d06ad0762098a08e5074a08290884094a0794078b07f80849074d0799077d082f081f081d07da06fa087f075308ae06db089f0800090b092d0632085607cd0892079e091d081f083e085b089e089a0829081108eb088509b1075b07f00913087e0894079507ae07fb07b80757070a081607380780081b080006ed090607a9089c083707ad0792084406eb08b808340605079b0825077e0770078307d6073908470800088008170882074708d507ca074e08de0746073f09310794080207120713085906bf083a08c1078007c107df0964093a08160763090b0732067807c5097307d0086f07b807d408ef075b075a091208c9085e0806086908c50668079d08ba074e07f107c9089d07f1073c085f0854085a075b078f08b60835095c079209ea07e708890788087c0804081208c606c60875083408020840080d083b076d07f708ad07d0082f084b096a07a9077e076307890843077906b6087d073108ce077906f605dd08c80855075107bc072d0919072507f708b507e308b406d1080607e807b807c0076908c9081906c608ed07910736079d073806e2086d09c30877067f0772082c075b0785088b078406d007a2094008f807fb0918075208dd0897075c08290924080b07c606fe076007b507550734092608650842088108df08a007d807c4069408690930096408720880087308b50892076a0874070506bc07e706ae0781074e07ce08ba073c083108d509050839086b06c207fa0778079506970815085906e0098a085708dc074a077108580863083d085607ad07eb086e06f80820087f09e5090d07cd084407bd07ac0898084a0936090608e5068c080a080e083e098207bf078a07d007e108eb089108cb07d6089f079607d60837085e07f4073907af0791085407b708580845084407ab08790805084e098e090a077c0720084d076c085d0840082a087c07d606b9092808360803088a0779077407e507aa08d4087c079208c6082d07010879080e0809074508300722082107b2083f08cf07500827083207c6080f083f0876076407a708eb084d07a40791085207ed07cb07bf078107f908a907a4082a079007cd08e3081e078d07e7074a082d06e8081d0827098c07dd075c07fe08cb05eb072e0760082107fa099e085d080d079d07da0749082d08bc093a075d0820088c0872085508480730076f0790088a0753095a07fd0734082f075d08a6073606d407b608e2081107af07ab07e90823093007f4092f083c0828081809310898080f085b0835083d075c070807d608db073a09a8074e088e07e00844097107d6089f0837087107aa08030740072808e907d3082e091a084408d02d8b,
  0x838084d08a6087f08d10715077a07a7081d0855088607c9067d084a076f06fe0860082b0743085208750804076407ab07cc08bc085d08d107a308de0892084f084108120879082d081a082507d207a10702084d071f08cf07ba07fa081c084c07fa06f4069b07f0085907e7087b085c06f607f507a7075807160725083c075609b70910075908c308b80886082f078e086b084307c107fa088b06120790075c088908a1069906790902080e0780087b081d07e8087008a7083b08f606ea074a08ec080006d5080e07f5062d09890758088007a907050734081d08480829079d075b07b407660855081906c00872080f075507da095c0687073b07eb07a707ac078708f1088c0854081d07020814084f074f0742088c079707e908470987073308190862086d06b9081f08900806092e082a07ea0666083a093606c408a1073807d208c2075807bc070708e607fb070c07e907a20849082208a108f0072407dc064108420999072406d807c207ce07d907ec08c40756086d080407b00a38087f082d08df074d07cd06fc08ed0839084a08b9065e082006f208b4088f078d0841087e07050762090d08ac06de079c0883075407e00904092408fe07d30822083c07df07850884079a06a608ae080f081b07b50840080308290889089a0927079607f308dc07f508af0854088007c408610889077907f106d4089f072f08e707e407ae080708810873085408b60815082806b208ad085807730785083a082307bf082c081f08cb08ef08f008130779076d08c2076707e00902094a067207bc07db07ac07ea07b507bf07af076e0833091e0802084f071c086907da07c5081c070307f9080308f6083108180801081f07fb077c09120823089c07e508f308c00873077f085e081f06f4086207840709081f09720716081f0760082a07c706ee085b08080739075a0771073d078c0799082c075a07ee095108430830077d07d706aa088a07210891081f085007c1076f08e107f0081b088f0790083507b407f90832076708a308d006d907c0083306f008140811070f06de07a709af08a008e60968079b08e60810085a075c07e906f109730916084f083e07eb06e0077d082807320803076c08040744079307ab087f08ce078406f507d90832093f088908d20802073d081907c607bc098707d3081708be08b40857083d07f60889083707c3091508070724086b09b9083207c1087d075b07cf07df07e208a507fe075508ab07b608700848071809b6096f07d507560925082d08fc08140801084007eb077607ea0811083f07da0699091f0879088d0777077c07d607fc08340881073106d2086b084307fd0764073b07e2084a2d91,
  0x7380887081c0815077007db089d085b083d085807fd07fa07bb0734074507c1080c07ef086708cc07a207f6075d07a20759085206bf082107870897093c08cb07c007d2070407a008590848074608b907ef078e07e906f5084708c908850857084c083c07b40761094d07dc07ac07d80783082a07c7083c078007c5090107cd07f207e506d307a107f5080408d508fa077e06d307c607bd08570a1d07bf07f20882075407b50752090007f007e8067c08e2091c08c5080f07b707e308bd0782088c08250779081107cb07e0086809b3089d088907f5080b06db07540694084c088b08e207be087f086108d1073a0763083b07ff08e309580776086009310896074609e4087a0794088c07d707eb094108f107ef08bc0756087a0939085d079b0807078207eb07d7074f08d206820882064607ed08cc0799079c076f085907e706ed082d077f098c080907f1095d08650738082d08c708eb0759082f079607d307cc076107c00837078e076c07bf086e076707a2092f087707c608b2097d083707ce07a6088d080e069f094708f80816075f078a07cb07b8067c081e081408a208600806081407940695090607e607f0061508af085e087607e907ed07fd071c081a096f08070811091007ab07eb075d08d9091a086b074207f6093a0805073b080907ca0865089807380774079f079e083007ff07ec07da08b7091c092a08210804083a08c90837092c082908c7072a0760076408a008cc07b607e808610759070307c90880086d07700817084a070406e3087a081308ad083a07fe068c075f07db090e082107da07be085007a008c3079e093608b107d408e60762081a085f083507ea071e0a1906f908a6081e0888076b097c088407820803092c0809083e09800805088f0818083a0820091a075207b8081807db07db064a07f806f908b9085f084a07b908e306ff091d085c09780712072708d707ef07c807910936077908780833090d07b7081c06e2079a08a6085008370762083c082b08ff0917079608050859074007cf07ea079307890780071d08a3080e07b00884074f07d40764074b0838089b080508a008f60810087008cf07c206c607bf0716087207b407b7084c08d807e40851068908df08de07ea07d30948093f0852082407d0081207960762084906f807b507f5067008fe0809078907ac076d0882087b095207750858089d07af087a08e706fd081a07fa076407a10728070c08c007ea076207d007ae081d07a706c3089807850a6e08ca078b07b4081f07b9089f069d0786080e082708b2084908ca07400840070807f0077007c40882090005ff0770092907d607090772088d08750730089f2daf,
  0x703086a08ed07c3066d08370791070909950972086707cf0688084b077b0944077708cf084e06c3081e090f07b00856081c083707df08b9084007e80642088207f808aa083509a6076c08c5081e0701087907710742099708610815075f073f08f3074008bc085a0740075b08e1066a082508690768075607e308d508b207b6083207b5074c07b9080b07f107fd083a08110895077c081607d207630869077808a608460704081108c608f607f1079d075a07f30832077f065b07f1079308b206e40819071507ad08fe0900082c0800077c0731073c08930752081c08260817078507e707aa083f07ce078506c207d20858081d07eb0846080407790713091c077607d5085807a6089e079108c8077e088d07d208cb08b008500885084f07bb07c9079e07a407a70838083b0829085607e908db087108a80854080707d608a807ad08a008bf092d084906a4080808330793080e07f307b807ec08f4071d094408ec072006b10867087a08d20772086f07d9072e088f08210847085c07920998087e07e108a10786075a089a08c607780945079e09000806082f0898081708b30796070f079f0933075c07ca079d0918077d07ec0819084a087c06e2086d07ab089107e6071d0779093307cd075d0801077d08d9086b07e5069c07f807cd089e084e08310804068a07f0089f082a072d07940827082c0656091106b5081f093b079f086408b408cd081809d907f006fa0806085408ba086d07e2088e070e087407ee07ac08b207e707b4077f08d3084007990772069407b807a20774074e089108780835071406c60850092b07c0080207520885082e08590763085d076f08d1083d084f07e70841081107a0073807de081107dd086708370742083e08330814077b07180711088e083408cd075e093d08de075a081b07d7092f076708cc071f0749073e08be08be06f907fd08f808b50862083a073908480797077e078b07d7099f07c10793072f079207c50712071707b208570801080b0910076607a60849078007d207ea087907a906ea075f07e90808095808250899081907e208e607eb090908790864084f0878065808320825085a08cd082b07ad08b60a0a083c0753076507940767079c07d809fc076507ea08810847087908130867078008a7074206cb0884079d08f30877078e07d80813086e092f085607f0090908e40906087b06be08f607ac0776078708d308c408f8089e07650772088108af076808b308b408c607f0087a073907f506ee088007240712074507ac07d00743086408820872068d07ed084c07ec0802095007f9074b082c073507c306fd07df067a082b07b6070b08aa093108262d95,
  0x7ae075f08aa0775079408d8065c086109ec07900873071d072c090b071f086206cf090b08a9074d083c074f0805076e08b107df076007c7083e0874074b0809072f07c50872087c083507b9087f077d07f508a3099e08f708d2084207e707ab08aa083507e408a2081a07a5076c0828088507b8076807b907d708f80853070207e307c106f10721073a07b30802075a080f07f407420826082306c7080607aa079a080a081d08be08bb0795089007f00843080d07c9073806ff07cb08ec090508900892076207e608a1077c07f4078406da070c08b208b60975070707590801078f0877076c08bc07ab07cf078c083507a107f2095107a6072f082e089409110719077c07d909ac084e082208110827082d0802081507ea0984073408220779075c07b7081507ed07ec07dd07f0071e0890083e0921083a0706099207bc07f706fa0808088607cd075407d3076f086008920832068908b9079d0978082f081b0744078c08570800078d079d078f06e4064307a8070806c2092a07c308ae0874088708180936086006ec075407c40791072808a707f00678075a07d2080b07b708880871094708a00855083007fd086c086e08e6097909050780073e08fc084b084c075d075d0856081f07f0085d076e0860086807cd08e608b307d207d1085307ad0763088e089107a2082c06eb070a07d7075f08cb08e708da095707cf077c088b06c50709087a07e107d2088c08a7081d073e093807e7081e07ce079f077c0859090f087b0769081b0803069107d0079806fc079107b80893089807c50852077207b1074408980829071d0924084306b706e208870829084607520889091806d9081a07360982076f08bd085b076507ef07f907ac06eb080d089b089807e507bf084a0782079a0783083d08e40750083908e1075d075607550884077f0794088709750710082b076707b50851083107350871085607eb09320757089e08e7087e084f07250901095008db06cd096908ac0752075c0769081006d2076f076207f50841082109460877077d07b208d6077f07ba087407ee07a8074b078408a70665067b08030852094808c9071207e7081007ea06b6080c079f072209af086e07de07cd0809087407c408b9093707980854077c07d1078408aa06a3085407010995080008450848081308970893079b078c0771082808c307d3079f079c08760959066a07ba08a907be07fd0662079f07d0073e081d072a08280784088d09bb07d9079208ae083507a6073907bb067b06290890075d084b075e0959086407ad08a5082f073007d8079607900866073008750884078e07a907e507e90844078a0857077d08912d96,
  0x79e085f087e074407cd085e07db07ad0921083507cd07d207d2081007d70802086107b3076507e107f8077b0855079609c906f408d60814092e07a808f2078506de08c5080a06b90841096607f5071706c208a6071208f707b1076c094108340821072607fd06a3086e075708850739089a078807b4077d0900076006b5082d07d60890087d07a707d407c50766074807fc07be08ba074d08740737084b095c07e107fa07e9070a082f06e207f80814096807b709bd0792071f080208a7082308a607e00805086b081c0702086a07ab07de07da084e06c4088d083007a80862090a08b008f908dc073d08e108b00930088b071f07bf08780874077d074608310657092e083908c0063206a1081a077c07fc078d07d0080706d1086f089b082f085f07e207b7096a077a086108c207d307ff082a076907ee075908e307470828090c087f076206640838074a06d70737094a089907ea065906cc06f807e6063406e6087606820819071606d106f3079f0894087908650942074408b90848080b082a08d507ae070a080607c307b5087f080a086607c90804087808ce084e07490849089608d9083d079e07c30840072d0782070f08d507c307b406ec07bb07c9081b09ab07d308f90825079e097608570750071a07ee06f3077c0820086607770814081508f707b308be079708ce078f093c090607b508c2070508200789073c0836073f075d07c40878081b0816080507d30843075b086107ee06d407fb0931076d08410854083f088307b2097e08bc0842083908bb093507fb084b09a4082a081b09370787089f07e3071208320655080d06b007cb079608180569077307380739083a07bd06c308da087506e8074e07ca08af088307d4084007db07c3080b0767088d08b1084008340847099a07aa090c075b07d20819085b084c0923083e07e008b7084f076107bc07820857083b07cb0810085e083708660881080307a2074008b0087607c7082b0771074907ec070008c707a0074707a4063607f4084207770881079f07a5096208c208da08e509840719073807d60769085108e8081207ef074f07e0077b07120891078e087d07ff079007a107bc06fe06b807b80793088b090f073407d208c7074d08e5064807e0077407b70872082107a608b407de0796086d08b9064506b007f106080985074506ff080b0762081f08ae07a608a0087a070207df08b90800099f084108ab06cd08c6081807d406c2074a075406f2075f076107560977087407ff07fe078a09a107990772084007d107fa084e07e3082307fa08990725092906b6086a087e085807e8076e084107f30796080f07c8089407432da3,
  0x809086908340907072e06c00730082307b7083207f80934081907d2078b080608a007e90881079a06f80841091808500923079c078f07f8085506dc0816080107ae08510854099c0818074207cf08bc07fd0694070f07ea0872086d08bb084e054b072b08130782077907be07bc08eb07a6081d08e408f2078d06d30888081408270943090a07d70855085207de082b08480801086407ab085d0814083407fe071209250834088e07cf088f06f407be07b709e20876074208b208870875098e094e068c08b0082c08ee07b109170783074b07a3087807e9078106e807b2093d083b07ab0758076407fd075a07e5082e0733076906f3087608530829079b0899088e076e076308de07cb07bb082407c10723075d08ba08bf08d3086b07e3089407e2083e07aa07d107e3073207080694075108020900080908a5097e0797080b088007d506970771079608c5083607af07e106ba079507c4084a09c707fe087d0751080c079006fa085806f407d508bf073b085d07390763086d081f08740795083b0818097c07ec089e07c6072e07e608610747065e097d067f07be088208fd084d084608e507b6080b0829078a08b20950088d066a08240742080a087f081b0a470947077b08e109400619081a07a206b6080b076906a0087507d107410873097a07ee090c0808085d086708f80774089706540972093308060822089007b2084c07a1071908e307cf08a9077c08fa084f077908e8071108ef079d0763080a07d008340788081b07db07c607f90756068a08ac08cd07b507fb08ac07bd080906870846082407d80817087e07f3080a06810833088a0730085507e507cf091a0846078b08cd092006f3089b089f082b072507b207eb08d4080c07ac07970a1a0838078906d8082207dc085207bb082c08cc0869070506eb081307d407e407e0086c075708c408a9083707e207fa06b70847073e074b07dc0821081e079a08ac08d0086d08a6086207c0086f086d082a08d007d608b7073a090d091e0794074208ef08d007c807c607f407fa091608c5082206ff081208a108d9068a08ca08740807081c089108310946077f07c30963091607fd086a07e807e2080007bd09b80853080f081e07fe0839088107a8098a07560776099a083107fc0824086706e2093a080607d50776080308d0087e07f708650799091a071107a2081707cd07aa085707fc0625081907320973096907d407390857087b07cd0823076307d9086d0828092d079b0879079208ba07ec07c707b6087f0798080c070307ce09150788094908a309a507be092108ea092e084908df076808a9088b06d70795085008b008cb2d91,
  0x89b07600700077c0696083007c9088e0821070d0805078c06c5081e08a007f6090e08ff08820979084b09b40836087107a807d707670821082e080b076d08dd084b082a07950740076c0708076c090f079107e507ac0771088808aa0799074d0868078f07f10812072406dd08280814088807f608ae0794079b0832083a0797063d07a9071108b1089406cd092c07560992076d06c308ae084a087c07e8069a093d07ba07ef0806077108dd070a07a207e707cb084608bf087907c2069206c7077007ed07ef073708ed08a006f30762084008550901085d07cc07dd093606be07c1071107ba07c2070707df087c092907d307c90853095d071f083f0835073c07e808b8082907a9088f08d808b9072507bf084a075608740818082007ad077f07a507f909b20736087207df07c107730798084e0897085508550796084f0846076708a3093007c407aa06ff07370812074a07ef0801084d071e087006d106a007b207da0785097906d6087009c1085b07ad07fc07df072d06ef07620947074e08a707ea07ed080b075607e3083d0755082c08bd07f008260891074f06c2079a089d091a07e8074c072b07c5079d0877081007ee086008f608140759071e07f00805075e07ca077e085607d8078a06c1083d066b081d08a907ac073b08ca06f3088607d407e207c2080d082b0870076b073a08780747089608d108cf08b70820082c0857080f07a7080808bd083d0795074d08e006f90802087e07d207bf085006a407ab077007d70732070f08f407e507dc077b0845080e085d075c0743077608e40848078808d306e90900087907d808aa0825080807da06ef08120779082b093c06ad06f5087c09b7081608b407d4086208090916074c07110916080a089207f9087507f70851070007ef06b50899084e06ee080b08d306b6074808b70833083b0912084b07f90828085e079a086c07560803072907e2082107c007b7081b088e07830887071b0757087908eb08b80781080708b107fe077a074307c407fc0857060507320820074d07d4079c05ff0893088d086c07f90815085207c608bd07e10863072b07030801094c09190777080007da086d088707e807b8084e06de07ac08c007d1088907f906e107d307ce087d075207f8072d076007b30843091708ee070a07390816073706cf073909170986072c08fe08b8083008e90829085307c60898082308e70775079a06d90878080607e9076908c0086b087a0834073608e4079e087a06d008d308e908cd079c07fb083e080d07c9074a076807f80911084907ce08af091208c707fd08d407f5068d078607180772095d072807c608612d87,
  0x8c8076207f807bf06af06a50928080b0753082c080008be086b088607dc07b20718077007b707c206fc07da094f07dc082c0913068e0737081c07a6088a07ce070c087f0835073f08f907c00813083207dc087e08bb07b807a1080b096207c3071f092508ba07d908a4070507bd07d8085707e5082808ec0819089506e10805081f082d081d071806a509630826085c07ce084807da081d06ec08840801079b0907081a08f0077505f60771075207b009dd08e1073907bd08190812070d081008aa084606f709a508d1084d081e099707a907f1083006ef08c908df08d708a907c50813087b074d083207810848082f077a07fd06f107a408bc0711081e08d40808075007c9076d08e708b10751084b07e0079d095b08f407ce09b706e2080408e3083808a9080207480796077107f008e8075d097007510914084908e107b6092e0811077e09f1088708f5076d084b07b7083a07a6075c07ff078306e107a2086107bd084807d607c307f20793097b088e0795084a07e708e3088a070f07db08a208f7072e080608c9089c0780075d0849087907e607a5072106aa088c076a07b6083008c108db06d408770873083607b108ab07f60804082807d80986080a0861069707b207ac079007cb0706096507bf079f08580731072608e3090e079c074e07f7083607cb08c507370578074c088d06da0811091f089a07f6085b07e2082207de08ab0787086e089806e407a6072d079a097707b30796078109f6094e076007c10931084806f508c007310826083a07c60754089907a508e9071b068208690730082306fe08c9073e05d00813075007b90845079507370836075f07d408db08790661083f094907fe08c109e408c8088e0722080408e108a10795074f0894088c06ce08da084d090207a406fe06cc078f083b0729078007fe087208a3087e07ad06fd0845083e080b090507e6085f0894089307f408d5089f09bb07d7076f088707310812086a07be082e08aa082e0855084d0862072a0850085a087a07f6082908af07ed0719088908fb078b087c07d00819086507fe07eb07f507f5080e087a099909030681081207c6081d0795085207ee087708a10796077e09d90699077d0798089b082a088b0999077c0811084b076f072e080707f4077208ff080c07ab07150819087e07bf085f075308b5082007b5085c06e408a90845082f07660717086e074e0834071507a706be07dc075b07b4084f0941081a07e6081e07b0096306c407e4086406a7081a077f0a1b07e90815091c07b306f60858071e080d074407fc084a08c20906093808450792082a088c07080891071708932d98,
  0x85906f207a50797075806ef08700793085b089b076c077d07eb06da07fc080f08080775075d07e307ce07d607bf07e4082107a907c107d9088707b1087f0819075a073d078f081607b20802078b087907ac093706d907f707070732095007dd0820088206ee07d406f9079a0955072e0874074508850731079c07aa07b2077e07ed07f506aa07f407a50749075c086c08e107990856085407ae06bd0820087009360719085e08d2097a092c079407ea07ec087e076c0799089d07cc07d8075d071506b807e2076e095507eb092306d8093e07bf074b07b4084407ce07f608d5082a07ca079b07e90833096607b8084208b70819079e091e06c608a207dc07dd089e083a084a0773091f086507e3074e074d07ad08a707ec072607910831076b0835085608840759078008d808b107f9096a08bc0837083008b908040820068d078e07a908e108b9078f082507fa082f07ae0837082106f7082006750768081b089708440694079c0759086f08e207d608b607e407da08f5075b0927094c07ac08fa07ec06a70707088e071f092409cb089107b608d1097b08cf076207270779094908250762080708be085a08350822080b077208680874084106ea08b807960824083107ec07fc07670820077807db07c2084f080b077e0754086007a3081408ba077b07da08780708079b08a906cc0774087e09510789079207d607970810085a0690081c07d2077e085c07b907c60701087708c908440887077707be086c0790080c080106f10846083b065e07e4074807bd07d306ee078e081e07c7084307830976088707b608c2086c093507a20827089a07f2085a08310884095d08ff08e80881075b0905096006c6083507c70777084b075f0776074f07aa082a08db06260812075607a8084507c70947078c08c6080307f6086408130a02091507c00890080e09370708071808b2075308a9080208af077408640977087b0758072206f5081d089e088608f4072f08d2077e06c008b907c107c60796087f080b0752085f0815099b07c3079c076406a70763086b08d808ed07db08b507be077e0835076f087207dd076f08eb0869083b075f080f083907d8074c0894081d0849089e0828071008ed080a090a0842082a07ac07f5082307e70741082c06df08340829086306c807fb082e07c0089c0738084208c1094b075e0978084807ee075408e30865092708cc0828082f07f5084e07cc075f0686091d07cc087c08a107f807ff07e70674081b07220872086d083707d1070d0791078a08400809071e07c008ed072508f407f4080b0800090006d20843074b073807ff0902063a08642d8f,
  0x90a083d0715077008360704077d081707e406f4081f08790748080208d4084807c509ba075f083108c307750777083707d407dc07480923077a0785086007d808640879080408d8088f081e083d08070845073807d408c10642088006f4073908b3074007ea084707470956070c088b073307bc081508a90904094c080908e90837085c07f007a307fe077407e107ea0836091c09090717082f082d07f907c707ce087d07560862071307eb07d70822071b07290780087507c207d4073b079d07c3086b064507cc083c08c5080308760629064f085d08ed07eb07da07bf086d086b07fc08c1088a095c07c2093c08f707a70811080b088208b7092f0771080b085b07c008540636089506cf084a07c0077d0863086c090207f608520814081d06f4092b070d08d707860827084807cc088f085a08de0816084c08410812078508460902099f074a083708210729086307c808050926087d07b3079209690769082008a2072407840835079d082b072607a10655093d078807f607c506e507ef07be077a07be096207c60778078008410718086a084007f707d607a00926087906ea0889085608c507a1084d07ec085807c2089e085d079a07b606d7079907e1075d08fa079f078307c9082e08ab089707f7081d0758084306d2079a07cb079b087208b807ee08b7095108890857076608b007d406410787076707ab077c07d0077f078f07ab086a08af07a406c906ff07c007f308290743082b085c072309c0069808de079d080c06cd086e093c085107c80820067608b1074a084d06c808cc07230931086306f108c207d80908076007f90890072a06f407e507cb07cc089508760876075d0775096f07f0081406fb08a8095308df07b8073e061e084507fa0789082a07a10875074e087707bb089109420828073d0707084607e2077608b006eb0803084206e9096d0960081307ca07ee08ab070b09a509650899088f080c08db0855091506e2088e080a071e07b207a6079808f207be084c084f06cc07e907a507eb084607c608ce05fa091c07770736083107bf07ee07b4072b086508d60600082b080b07de083e07be0816084c07be082708e107690884083907530729084406c807d0072c08aa086209b807930838081008970774074d091f077c089f07ad07e908c8082007d907fa07cb080f08c8079b09da083c06c00734088c082408d309c40769086907eb08da079e07ea080b08e108450899087707c20732085f082407de078d0716093806dc085708bd08c10793081e075907fc08b909e6081f07be07e9074c08040865079f08960823084c06b4077b07d4081f2d76,
  0x7ee077108510818083807d608ba08a607a8096407d5079907ee07b207c808bb0867077c07b50850083708e808770758086507bd0771080f09aa07aa08d4077b07c9079e06ca084b084309b407c1084108600875083e07b308f207040ac2078207bf07d6099107f809620735086f07ec077007ae073a074a07a3087807ec08650718079e076108ec079a08b707e208c108a3080e081d074a08b10919067c08f007a0085a06fa074908d50875086407fc07b30841076507b908ad088c087d082e07dc089307e3069d07b0065007d707a507fa078f086b079b083c076306b708c208a7082f074707be082208bb07d7083207b907a50822074508e6077607e2075b0790099b06d50792088c08f107a00918084407e80864092b0776072108cf08b608950889077907a40768077d06e806c60886077d07e10712083408a907f00a0c094a087708cc07fd0665080b076408a507a108840892086f085d0865084e061608fd09030600072407c107b5079b096108200809084308b8063908a507df07eb080007dd08ef073c07ee07d50802085e08c2080b06ab0897071306b207810801085008b706e508cc071f095d0790072e093b07d707b1072d08b808ab0896070d074407e407d20804080a08e207c206b907f207f8085a077f07c508520745093e080f07eb082708cb07a307e4097f077c07af07b70880095c089c07c40837080a0740084d06e108480829093209b7075b088c07a607c1091308a207cb076e0817081c073607b0085808740864075c07320916083c082007f408040942078e0665088c08660751087208dc08b7083407b908ad076706f2074907d6089508a00764081407ca076d079607b1073d071407c9066d0809088f070c077b0814088907ff087f0887083d08c1076407c2080707e407c507e7080d087d08160861071407ed07a8087f08bf07f3081009a4069f096607e407ed0804080d07ed099407ec080d07fa085e07d3077a084a08e0081f088207b40724081706fd087b07cf08fb08af0872086407cc08f206cc089f082807ae0860075707320829085f08f10795088d07dc074407a0087708e407fe08400832081d08d2073406ea07ad092507bb087b07a707c7089c077b08fa076507f008eb075508f6076b089f075708cc070d07c507eb07c407b9079109750831087e085306f90865080e07e9089707a508b3088707f6093f06d008e7075b085a080b0869089d09a507de080c074f07b40725088c0846076e080007dd0852094507980756082a0879061408b008a30796085d070f07d307fd07aa08c206d9070e0863096007a9074307dc08002d87,
  0x730071008b30834088e07a10816074c093a084207d2072207dc0936084c08bb0801097807a4084d0932074d09160876067d08030712078907b9091308b406d2070c08c00727077f07a908ca0821078b08b4074108e207d8087e085406f1082708d407e508c8091108a807a8094008a406d608bc090e07640778083e08b406d3089c07ac074f08480758084e07fe0771076b07b6080a089607e6077c07e3089207290816073209b107d806ee075007cc079b075c07f6079b06f408fc084607690866093b08a8093a095c07f106df081e080f07ab070807be06dc07910881077c070c0722085c0834077108740843081e08ea07d708320741078c0600069907fc07c50948077707c307c30816080907b607b8092b085b07b407c707f5089106a507c3090a07e208a1098d07740905093207c9079d084c07fc082407ab08f407d10804090c093b08ab0869075807b3073c06210748074c07ce080c092208cb07ab07c107d0068007bd08fd077907c106cd0857080909a709ca083d07590768084c06ea082008960808070e07f407d9077e082006e0087d07bb08e906db081a07f7079907ad06b606e107ca08c3089007b1084308d207b807d60754085607a607d708c3087e078c07fa0982079207770884088108a7071907480825088f0859091108d90898090206b107ea078306d90707076207bf06c007e70708074b08f9089d078e08c308d50833083b0882086b084c081f088e07e107e2076c089e0728086d089f07c809470809070407fd0806073707560858079e087b07e607b808e007d007c306480842079d085e08ad089d08830794073d085907da0781082207a40787089607ff077b08ad086d06f8084a089a07f3086b06ab090d08d807cc090006e1084407fe0755076e084606cb07ab070b07ac07f60803080007d807600721087906c708af08ea07f60899089807a507e20912080b079c07cd070c075008ba09510770070b07b9070d0844076d074007a2089907ce086d077308e80795073b085008740811086a07e9070b08270908079b0896071e088109070868078007e207940712082f082208d0095a076008d8079707e807f807e20816076807b0089c079708c908fd077807e50926083a079207f0084d091b07d407cc083f072a08e108f008c208f707d7081407da08750816086b07f90848096607c508f90863091a086308fb0941083f07a8085a0767080107e10802075307f108580899089f074e0904074808930878074f0801092f0631076807bf07660872078008b80834079407660876089a079d08ea09510892077607c907b7089c091f2d7b,
  0x8d207b006e30792086e0852085908cf07b1072107cf099607eb076f086d07f5079c083c078a06f6087b08bc06dd08ad07f907360869075f08bb0854074907c7087707230857086e07c608f307a2085707ed07d60830085e0799072907f207ca085607a907c706a1065f082a08fa07b3088b0709085407f0073807ab077f081407ba075508ed086b07c707ca081d07ad07e107fe089007d4092d07b807ef07c0084b06ed075107f608370814088507ce071008820810077707dc07e607bd08c50816071f082f08fa07b9093407b307910842080b08750890081907fa075c077a069c07e506ef0781081c072507ba08730806073a08a007ac08970844083407f307b2085a07690793078207a5087008c50696082406dd0745083c08e207960700086a08600779094b07a40817077d08da0802071307ba082c08d206960810087d08b9088508f0068006cd08030832073d080d07f2076b08a5081c07830867083a07a508e30736092508410a6d076f081f06a707e507340689089f093307df07c808f0081e08d808000829081b0788072f088908490816070e07c5088207fc098208f708c10840072c07e4084a072a08ad08fb075006fe0810095d07f20757095b076d07b907d0085907e707a6088c0855083f07db077c08ff0877085d07b708bd0880077a07710697085508a40751092006f00800082b078d089508dd0715081407b50823088e07cc07f907dc088a07820817074f071e078b079107f3084407b3079e079b06fb05ad06eb079607f807e4099e07ce08330840076f070c0817090106d7080306ee083e07880766087107f5074607be081007d90738077a096f089407fe070007b308be072409290814084a07e506ff0828084805c9070306c807dc07d3080207e507b4080e08f5072908fc083707f30800086b08e1086007a0088b089907d607f506f90848074608b80806077a081d081108cc07850928077a07cb06cc08670718088c08b707af081f07ed06d7083107c8075a081c06910787071907590723078f0885084d090d096d082f082f0919092a070906b308d9084a0903080407c907fe0846082907e007ee07ef086f084008a7075c0848079b08ad07ac077a06a907c406940844080b0880084707e6080d0897085307be07ce0754083b083608c2094807f207c20835076c07e207f408f307e607670652086b06c807f3080008ef071f07a808f107d10820086308720759067e07ec07dd07c506a208a8090207fe082c088307bc084f071607e308910856076e07a507ad086608060793098b07af080d081307cd074308720853078e07d92d9d,
  0x70608b107eb076406f708bc078808fe0885079c07b50855097f07f2075c06b207b907e1077107e307bf0700081b07fb06e90835081b0941092207e2078e086f079e0733077907a608c50787078e0809079f08fb088f083708d807a0085a0841084708c4093d074d08260902097d07660870085f07e7072e093108f1080f07f107d00861080a06f707820673080308ee081807510835086008180743082a0827088007e007e5078b093c076d088c0871071d076f087c072e07eb081c0762086c07d5068e07d708010874074008560826083007fb082f08df071c084c07aa088b07c307770832082c07a90795080f08850893088f0882082e08ca08780706084807c1089a07fb07c208bd077d08ed08cc081a08b2081c080e06ca06e407b508da09df07b8086a07f408dd0955085907ab080607e1069608a008e5075707af08b108da083c06ea073308740956079e070d079608a4079f06e6077e07d1074607db07db07b907e007d3078d08f8082308da0744072c08b00882078007b90870077408a508150744078406850734081e08a907d908d3085f0712089807b108340881074207eb08e0083f07b8077308be076209150851087d0721079d082907bb08cd08500851079207d708af089308de087107fd092407c5085607f4084207a2071008090a3508c1077808b107c507ec079a09cd088b076d07d9088308e7079b06d908800707071407fc07060878072a08d6074e08bf06c407b6077709c507c6070d06f1077407b00711079608390825077108af081607b906b50662086f07fc07ee0856082f081806cc082e094808cc0839084e071e08320888077b07360846072d07be06c1080808020686086008b80858078c08720757078b07e506880882077908fb08d6070a085a08e8077807d40715077a083c07c308210920070b07fc07de07b907c806d7074c07e207960745083c06f7082d0892084008520700071e07b708a807d006d807c407d8093709e2078906cc094507c60842089906cc085208fb06f9081a08bc084208a7094408a30767088208ab082908af07b6081e0850076c085808830875080707d707af07c20920081b07ca095a07990811083907810814081708230859082107c007640847092507750782086c0797089e0704079807b407b80757082d0718086407a4086f089b079f085b080b06ea07c508c7071d07e8069b07e8075d07d9086a089b078b097f07e9087d091107e707dc0940080e08a9083a07e107f907ca0784081c0807076e087b084d067606ea091907e5088206f907e407b005ae073b086908ff057b088608232d7f,
  0x7ca078207f107ee081507780856087c07a5080306ba077707b1082d09320814087108d8084b0a0b08a40707080707cf088a076a07b207680937079208880913085107a70884073a078207c9073507f0073d08df094806a90820084a07950748079108080739075b06ec0866082f0637081407130831082e08ff08e90784086608b807bb0813085006f307a907ff082107f6090407e207b5096007f50727086709100850077008dd08a2088708db08bf08cc08060796080c07ac07e808f408d807350894077207f408a2083207ad073107c4076807e8068507c50758083d0870081107ab09a6088307b10780086607eb091507ec085308740845079e086f071207f0087c06fb083606af080a07b807540783077d072208af08ab0748086507e3073d06f30983080807a708690742081f08df09290755094a07270770079d08ec06c907b008b308f906e3098d08be072f07d7083a069208960838089f075b08420818081f08840890082f091a086b07f3076b0814095a075d099c07dc083f0836076907d908640740077409a208b207f2084307f406d8078d0891069c096108770888086d083a063206ff073007fc0733090c0930090208a207c108ad080c077b075f07cc07a707a3088b06f4076c07e0083007cb080607e4085f08e5094a07230715082b07b70646082007ba087a07100724082608ce08480829077e07d70923081907d207cd0824081607e608e8076d075707680770077d06fe0801076a08f4090e070307c40835077c0833080d08e0088c0759089708cb09820749079d070707b20653088c0898081307df07b508e7078b0883082e078e075f0850087c075007fc092106b707d107dc071407c108ae0821077d06bf073608f2090109a50842085807af06ff074a076a0877073e07610883078f086107bd086c0829082d077c08ae083c09280882074b079408230815081b08da07d308b3071b0731088c06a1077507c408ce0812081d080608b5080207d30743080508c507d3073f08a3094008ea081207e207e5089a080e07dc06d8084d090b07f106ec080908c907d407c00703075307da085e08070951085507e6088007cf07dc0803083106d607db086d07df07a607d60704076f09550701081608920773080707ef094a0813077f08a80856083f07da078c0986083407dc07d7082f081c07690796077707c7087e08d907e30831091e078207e808640854096807ca079b0798081b07c5075a084706ac08e20780076507a80780072f089308ca06ee0866076307d90772090a081f075708bd08c4082308b5072f087a085407d12d93,
  0x74e06dd07bb084707ce0819068c076308d607c607ad0694084b0a2c05e408070751098307d8078c06ef0836074b08350afc086a07b307ef078308df07f5086607580710085608440778081f0759073a0870091707af08ca079c0799081308ef07c407f1089107da070a085c07900a210793095e083006c7078908df07c708d609830836073f0756095507e5084f081e07b806db0761077807b406cb08b007a706d5076007ec07d207d7089b08a3077d0888074107170729089a082c08670754089e080307f7082808e30707098008610864072108c4088807ce093b07530846091909490830093b07ca07c30881079a07a008fe07ca07a506c307c4087607e2074e077c0807081e07970725090506e407e607d4083e071b08b508310838082a05cf0a0206ef07c9083706b6069a090707560806087b07c808cd07320756094d0684082308d2087b08610728083206f9074907bf06e4083f08c107fe08e2098806b90882085207f30802081d07ee083507a2075f07a607ed068f06b607db078e064e08df08c9089408df0892084c091e07fb07e2084108b1084d0754097508c6075406e707df08af07ab093b09af085f089308990882087308a3073e07b206b908df07740733079b076b06b007d608b308d607b708ad075c087c085b088f086208ab06e706a006b80896081a08d707b50836084a0771083a092b07850808088e076a076308e308a007d5074609130808073a088608b4070c073f081007c2085f084f0760083a097107cb07de0778086907cf074208f1089408ff063f07a8082b0771080d0871093608e40754074908ba07b407d70873098b08a608a0078007d5072507cb07b507da07fd070a08e607dd0858093b080c089b07e107cd089607ce077e07ab0814074007830875073d0854075407e808ce08ad085a0843090f087106c0072507ab082d085a07580886072207fd0733079107ff088307d808f108f908f2086f07b5075b096b082d0833079208d3089b06f806a90864088007ee083507b208e507cf080d08ef08a108760825086c073306bf078f07a2067708b806510895082907b408e40732071f06a708de082907b606940772079508b307b307dd084d07df08a40960080108e808980750085b080107de079708b20766083a07e807f306e2089709610805084e065306fc078d0730084007ca092b0893081107b0092f072a076707f20849083408c80776070a07d9073c085d0809081908500886076107640734086308e0082807ac06cf07a8076b0851084d077608e9061508b3095c083807d0086d088a074a09322d8d,
  0x75e0887081d074908c60840073507ec07a50865094008390909095106e808cc08660827089d08b8082a07d808d2080f0788080c087e0827072c083e06dd07d507db099e06ff07cf06e6069b079808360779086a078e08d5089306d907b30782078b06dd07fa076509b30838083508840a31078f073f073d077a08090877078108d10694079407cb06a2088c08b7092a08c0087908be0841084907b60791076b086c07a507ec085a080607f6081a088f077c07a6093f080f083107b5094207fd0622071207cf080e0872066c080106e40886073007690966091108d8075f069005f5093308c308d008270815076c07e90784081907e008ad07fb0751092f087808eb08b8083507ac092a0736088f078108c108750873078d0668089407be07d3080506e9084e0779077f08ca084f0755083007b8077107ff079907ee06b4074d07ef07a8078507e007ec08ca086108e5083907be08b507520857072a078c07580971073f0685070706f8072a07bd07a9077506ed08ed099e0858093a07a80683083307b8078b07ab071d088f08af0843087c0761090307e60801091808d207a7075c07fe082c084608c20802087d083208650745077107d107ab07c0088b0891070807f4077107bc085709a808930903084a081f089207e708c108f806d207be0844083f0781085608340891080a085408e508ec086a0818080107f809350817081d0807079a0775072c081d07ce07ce07cb087b06a308a80738090b075b07830958076e07d50764072f061807560783081e089908930794068508be08270713081b074409560726080f08bc07bf08de098407d407cd084e079008af083307fb07f007220916082307b008c80802084d09920777076707d0081f073a06c3086a072b088507aa08be084007c608190709072807b30742085907a4080a081508d40823088e0745097407da06e407a6084f083c072f07aa0820085408a906bd081c07f307dc060d081407bb083c07c606c007cc06a3088f0824076b0798081b0927088e072e079f087e06b8080308ec076d07ff097208b70910085d08bb06f607ac076d07a807550747080f076408c0077507e607fe0786071907c6072208b6078f0974083d08ba067507ab06d1074907bc086406d70809092b0839077407b207c4077f084106a808c4086607fb093208b2078d08130784084106a908e0082708b3074d07b70783073908560803080a083d079b0824085908ba07f308f8087f09c90956074c08cd07a1083608cf0862085e08c60712074a081707e208f1076b07db081007e6088c072c057107602d63,
  0x7d40823072c089e07f60834078e078007dd081908e507a308fe07070801089c06f5089907c50728094308d607e3097f08d907bf08990712076b080a081807ca0738080f085b08100936088e084909300801082408fb08f8082a07a9078407bc0775076308bf07c408760887078907e008ea07be07ed08d508da097608ab081d077608440865081008a6087a081307ea077007fe07dc0737074307b007bb07660817075207be07dc09090898084b0803084d08b208d4087b0777083e097b07fd0713091d081307ab072607030943073c077d0918086f07e0082a072406c2083907b3084b0760081c07f508490857084d085908f2083a0798077f07da079b082907f30804088e082906e109c7083808e107b90867071307e1078c091206d30846088708f007c107eb066707ca087f07ce07d007690828072b072207a907490859081209410905080307f1076e084a087408d40857091007c606ee08100861089b07d507a0086f07cc0743078e073d0804086f0806075a06c3073807c808b007ec0744084707f2081607230811089c082c0738084b069e06de05eb08b008e408f90832082b0725094c088307430768080407ef078109160848079a08b4082807cf079808e0069f0867096a07fe08b207c0085c06e608160860082b089207cd088b0834084c080407d508a307f508c4079d07cc07a307d2089c081508b0076f07ac08770729077e084d0786083e093e09c9074207a50761094808f4089908f907970888073908a7098707a9078a06bc07af096d07ac072d08d1081b077008f107b807e90a2d0700094007050865077107f80874087a0857072a0883099508b605dd093b0870085f07df063b08970701074b079d08d907f607be0753086c071c06fb072008ab081e0813078d07c907fd08530844083106f006d40704091c0779079a084a09470725070708aa08a3082408fc08ba06b207d706940882082a073e0822064a08cf076b076507a8082406de07b307dc07f4069108bf0778079307fa070b081a06ce08fb082d07f10910081b088b075e070808400915077f08a0080406d7097208d1084f081e086c069b08630882062707fe07b607800811074908a706c6079608ef08e1078408f4087608e2076a07b7081c08920891085d09f108bf076f080006ed0820083107de075107eb088f08230790080e08ad087b083907bb092b085e075705cd08f107ff07b80788070f06d8087208ce075c07d508ec07a6084a080408320860080e088d083607fb095d0874082b062a0799083e07e308b107fa08b2077b078e07ed066e2d8d,
  0x7e90921087f06b5090908fd07ba07f8086c074d086a080c090e07330836080e086a076d07470848091a07ab06cc08b5067008d1074a08b408870889090908f507bb08410808087707dc081b085d0851080f08bb081608d80776074d089d091607a708410844078407db08a20774083407c7092f07b907b808c807f107c707f40861087206de095007d0071f0826080608960909098408d1080808b207e007dd07bc088d070f07c008fd08640794080d084e07fb06e7084e07af066a08d70690085d079c07380868075a078b06ae07d908e2085e0723071008440838076407d3075407b707d1082a081d077508bb094b0784081e0889076908d907db086d081708b508830791078808a207af06ec081c0873086f07fe0956078c071d06df07bc0731073a0899074c08050824081b081208f1077708bd07c10705093007640954087a070408170771073e08bb086306e609290886074a085c083806c108bc0907080d07f705e608fe081709530655087e08c2080908fb062406c108ba095f070c082806c9077a081c06fe082908480704079907b0074208c5071906ec082a074d07170867080408af08750790084f0a3f06d0070108a807270740088507e3072807d407b9077606b807f608bd07c708c8087e0770075c091e08880894087a082d07de08ee0707088f0884090d081d084b088d07f9080509c3073b07c008db080a087a07b008100793091008b8083108bc082b08bb079f088608a4085a0808068707b507ba06bd093d087a07b307e506e1075f08080702081b06c208d20873080e08160711086d065908f907a207d308b307ef08f907aa07dc07f5086d082d0781086108b709290844069707dc07a00753077607c8075f07d708280720071107ac07a207e107df08480786071207480885072807b9079108a6074e074806a5081608cb093306f608110882083406f9087909a6079f075907c9088d075d0813086007420752077b09b1075007fb08b807fa08800809079c0895071d086c07520778095c073b07f907da0733078b088b06e7089c071f079f078908e5090d076607a6093707560854087507bc07d4079c07da074d088b080308a507ae07d7080008eb072008630a1406e109dc07c2075a07cd08d206f2078b08c708380938082306ff0818087c088809d4085807ca0772073506bb086606ff081c07410750066307c007f708df083c0763080a085808040853078d07ab07fc094408b8076108710879089b082207a808ad077b077207ec07c6087e069b086c0774099508410788077e086707600768074c2d5f,
  0x80d07f606be0787075d08ad08b806ba0705073207e3086607d5084506e1089607b40757093a07b4081d07a306b9062b07e90717084008cd076b084e0790069e083508c008020866083307bf080408100792087908ac078e08250814076b08070814085607d20747071307a508f0082e086f085f06d107f7093707a40850080e081b07f80953072a083d075c07a5099507eb08c4084108cd08c60672080f07a3081c07bf08f4081c082708e80664071f090708cf07d608ae06fe07810827083f0703080f07f6076408180671079b0917080c0785084507d308c9092206e507aa07d409910786088007f3079207ce075f076107e608bb0800088207da081e091c091e077d09280859078f072307d1083c08e50821084c075f08a507aa078b07d6081307d408d0088b074b07ee07e107ea075206f708ce08d8093d0758081d08d5081d07ee083407a807c8083f07dc0838076306ea08b107a0079c073d0743070c070e06ad07d907870773083806c608220929076d082607a607bf08be0746073207a708c40864071f0739079307a008dd0772084c08ef076f0883088c07b209a8075607f506ef08ba089608530816080f080a07fa08510846088207ef07be078b07a308e007bc07a308080807070c080a08780782076006b108b808da080407c0072a0841081508d1082f08830931091a07490738087908af0863080b0822078e08a807e706d10728072f081f082d080507ab075e07f607d107260888087e0830084d08e5088d082d087c08c307cd0861081408c80680082f06e7097107f50818083c08c3074007ab072b086b074c074e06e7084b08a6077a0a0f09150758062e07f2072c08c108a206a8067407a807a407a0082807ba095208c807570918077306c008e7096708760829084907d206ed091107a8079c073c078c06fe069c075d084c07b2084707f208c107020756084c09470805083b080d084a08710a2f069a0796066c083107370805076e07a5074d083c099409350758082207ca07f6082c071407ed0875072c089a076f07a806f1087607ca07e50783073b088708b908960715077c081b07be07d4084507cc087607fc06d8086c0790073908b1073f0895080b08a9075807540912078606ec093c06f7086f07d60761079c080a081a07330867075b076907b607c7081b088f08b606fc07c40786086a07e4071c06900815085907cd0713082608bf08000845081207ac0754080007cc068807bb081508f007e5079b06e2090b07e207a3089f08a606e50962079607d6074b07df089508a5073c06bf07112d7d,
  0x772087a073d07e1084008e605fd084c0671073007f008570784074807fa07d207e20841074606d0075d08a307d4088707e208be077c07eb083f08c7081b0719085408430787090507ea0994085808c808d407f00747080708070859080a082e080007e108640819077107110785080a0969070507ce075e08d007ba080108ef084507fb083a092908f1083107b6072607c809380812083706e007f6080f085007760890071a085708bd079309c2081e0706073b06d608fa07d607c3064606ad08e4094c07d0077d0872067e0786080507b109090804076b078907a207ae087d080b086c07fc064f07e108a008350728075c079c07b10908088207cc07690654087b070a08e607ce0871078007f806a90931091d082407c407f107ee09210717083c0784070a0853086907880918076108ac08e00853090506fa078b085d08e90871087807ab0716083f0843062408df07d6072307b40861079106fe090f080c087508ad075d08d3086f0815075d080b07d908bb078b07160777083b0827088b078308970734079507660898079c074e071e09b107aa082a080e088e08e408a907cb0767088b0813081507fc092407ca08a406bb08640762078e089d097a085707b3084d075d065f079907d90703091008fb099c0916076707a7076108ff06d807ac080b073f0892072109280750084409660867072507d0082708b107b2083b07b1080308f508170839077708c007cb0801070f077908c807920838086307db084209cb0840071e078108b306de07aa0864072d0726079006f507a1081308d6089b0741076706cb08f607e209050877093c0839079f079107ec08ea08c7077b076f07fa090407f9076d070b07030820082707f9089d08ac07e407610844079007d208460867069c08a2071c086a08a9081a08be0964085707fd07d307ef074507ef07bc07f706ec079e086c07c9089e089208d807a3064007120771080307b807eb074506f306a6082407a70840078506cb08860814082b07e906200886081707dc08270885077b0851081c087406e7076e0654076907e1070608f1072107d9078807cc07ee069d08450881072206fd0684088d089407cb06f00883075e085108a708210831075807480732085008a70741084b0753089d08c507fc082607f7091b072708f9079c0718073508db082a07f2087408a70815072a082b06fd09270818081809b1083a08f80861088108fd0821085c080b07cd06fe08300856081807b4076908100892079c076b07e50839079307b2089908a5085a0882071e07b106e208142d74,
  0x91707b60899075508bc066a07ce073307e6078b0830097b072c060d081b07bb076607bf08140750072808dd073806a2086d082107e309730960077a077807830865084008ff074f08f00790088706fb079f0726070a07a306ee084d082007a308080770081207b908b6078206ae081c085808210778085508b1082e079207f5075d08dd08b80911081f097c07a5085208df0843088f0784064c07b8090208e507ca08bb08c807d2085007fd08600764070907cf07bb099b08290766077c084e07ac07d20875091c0808085708770886080f077f086d07e608c0080307c5086c075e073007d7074007d30826077607cc0791076b06f90831078706ee0773078e0690086b0814073707c607be0710088508b607e10799091708d90785085107f0092b091808d9095d07ab07ab07ca08d006ec076a08fb074c07cd0766073108b508e20727079f070d078107bf086a07de0864082f082707ef07a706c707a7093908f7074d08d608d9089006d70780090107710787077a078d063b07f906fc084f083a066308490846096006d307e606fd08f8076008c70649087b083d07f407f3077207b10837076c0817087b07c209190800070906f2084007df087007ef081806ed067806a007750966083f078d0832082e06df07b2082007a50747074d0797072a08e6080d080206fe079e08ee07d8089a06ad07dd088e07a006db076108e10841082f0756089707f6086b06740878093c081b081f086a075607ea0a7d07eb088c07d4088f07dc07b2080d0789076907ff08ff07a4078e082507e907ec09c8087108ae080f090907b3083c085b07ae083207d0081b082407b10824075706d208cf08e2081407990720071207f1082c07de089f09530680082607fd076c068f06c407590a110810092d073906fe07f008ad06fe083d07e307030733088a079107fd06b5086007b40940092c08830762071407ab077c0856075207d60706089d0817083b080408270892087d0787080508bc08ae0811085207ee079f07a7081a076c0733084c070607fe075c0796071106f8078507ed06c50829086e07ea09020889073707a007c207a20699081d0881070308660800074c07ba0799079f0714075908450752073906f207c308b207e307d60884088b084007c8083007fb07cb07dc0787085d088a083f08e6086c08950825073907f4093e06c308df087507d6083c083d07c1083b07c4089308020761082708120967075107be071006c308e90829075006da0969078507a0078809050878083907ea07e6077808980857088107e92d89,
  0x7b5074106d8073a087a086f087508ac088a089e06ed0830078707a7072c079a07ac07690835081a065b085c0827073606db07c2077a079e06950833088c07ca083b08d7080307d408ec088207da075c076c07a70779064f077306ff083d067c085a072c08ce0925082e0690094d071d0775081a080208a1077d075a07be063307e507bd0645082d06f008030813077707d308800806087307c8082608700744082a082f07ce072c085908e407de07df07a5087b08db07db07e80842081e071007b00651073b087c09bb0887089108c0080107d5070407a007c9089f078f078007d208900871080e0846075206f90706084b08c80729083f083707e906f1090d07a308db0831075f06a0092f07c2083407d9063a0842082608e70884084d0869081a083908e5084a0908078e0889085207d5086508c00849087c08d007c708e1087a085007dc07fb088607fa087007a708ec082a07690735066807bf075b07b907f5095c083608e107b906bd08a4082f08510734078508e706c9083208d0096308e9077206e907a8072907ec078507de0755080708b1072c077a0769077f08a807df089208130742080c083b0941084e08790816088a070b08bb08e5075507e8086a076f07d008a60801092007c7084507240873085107c9087d08250872070e066e08ea07a907e706d2082a087a084606ad09cb085c06c2076c080c084508280804084a08b40741077a073c077e06f9087207ea07f809d407b508c8070e07ec07a407ff07c6084d080508c208350857071d0876068207d5079a086a07aa07640762073507aa07e4075707a807ec075608c107eb081c07de081a07f607cd07660885091c07a80880083a06cb07d507c709a008660801071906fe067406e20794086407ea07d108c908f2080007b008ae08a108a0095e08b006bc06f4091f08610a9a07de078808e2082608fd076b08eb0772086207440851081a098007600794093f077107c206a4088c093707cf0774073907b8088008a2075108de07de081f06d707ad082007b70889076f07a6095507b808ef07d40780078008dd07af086a077c091d07df076f0746071a07c107470660077d06f508a408dd07ec088e07cd081b084707e2081a0787074107e307750706082f07cd07020795074b086d07b107c707330713089c0774072407a7094e08ca08b708b7087d0707067507060855064c0731087f0858075e08cf08bf08da06ec0756088607b2079206db077f0802079d08710836089a07ee07fd0702084b0833088c07e807bf087207ae084508cc2d72,
  0x893094f08c0073e075606f307d407ac085f06bd06ea072008660803088107ca08c107d60916078f06b4088406b108470775081608aa07a1072d07b208800898072706a0084d0832085207a706dd094c08ac07db07a607ef078b07b508e3085507dc08b508e1077508d608c8090d0845077d06660792074607c60844090b07a407c8070d075a077508480819076e083008db07c8075d0820078e06910809091f075c079b08c108ce065008ba083a08e408220854081d079b06ac07da08b807fa082d0771081a080407b80785070e07b2085d066d06ff0697080e07b6070007ed07760770085b094c084507f8085a08810752077007e90741081b086c074b07fb0870071d08c807c30800081907e3087e09320867083408e108bf070f06b9080808b707dc081b07a0088c083d086d07ef084807fc0816077207ba07b707370835087506210a46078c0703082f07170891088e086e07ac07c4086f081307b807a60942083d084d0901079b07e2074608f20795077f080a06c7080806bd06fd077008bd08ab07ed07fb083808a706f0076c077c08920720085c078107f609b9078f07ae07a5080a085b07b707070953089507710832076b07bf084d086c07a0072a073a0963071d081708c2088407550867078b081707f5084d08cf06fd07a3088807ca085f080308e5084b075406d808300793086a07f20752080407fe071c074608060856075f076c076e07f30719072d0740075507c60825083208ab083b07ff0914088707c007f608750899075807c106ca0842077808e008b5075e07960937075e070e0878080d0870081a081307c7084e070407b707e907280876083a070208570836083008a507a10841082b07b0073d06c0078b06ec08a00875080a086807ef072c07c207f8085f07c106d10615074208d1078d07cd084407f70756085608da085607cb08e506fe07b3082106d7085d08380838066507fb0806088907540819086e07d408030790080208b60783073e07bf0780079807fe07c00880084508870672091a08d0088d085e08c40849078508ad08cc0975088f076408c8098c072c070608dd091008a0074e084c07990847086907c208250735088b0980081c07d207f20779078b08ea07d208bc08c108f60942089c082608d806c4087807a2075a07f2070607f608a308bd07d707e30904075a09f7076708460950082e06db084608310830081108a307c606f9092d082207c407c70814081a07550824081707c5081f09940911082507ad07b1089a081509a707b0075c07a107f708df2d8d,
  0x8aa0763089f07ae07c10816089f0820084d077d093c06f908420834077307d90724079706f707b6095a08ce067607eb07f80801096407fc06cf0775088e095a079f08d8071707a306b7073008600868084809c0083707d407db076d076d08f909a207e507d407c9081507e3092c07f108d2079b07cd07180770079a0849084b0850077d074a078e09020859082006ad0818074a079508c1081308410819071606dc06fc07860956086a083c097e0823084408910750080e0852085c070a077207c90747082e07b2083207c2071606c9076407e60886088408c207cb07e906ba077509cf084a08ee06a6076306ed072c08e407cf08af0767078806e0085406f406f5081e07b0080b0861086e076c07c3092107ef08bb07a5087508d90763073f08dd0872075206b608f7079f07a90945082b068108ef082c07b508c5080808d7089707d8083707ba085a068307d107f2075f083207980713084f06f108de088e06ab07dd06a608f2097a078a07ad07bb086707aa0836074b069408820768083607f20839086008c9076e07960829079708c30813089807d7082d094305df0809097d06900816097a07ff076607b4081d070a07e0080d072b07e207c808dd093107b90696082908360759074a077a0862084b077e07a907b408f7085608610971075608ee07ba07fa07b2074c06f109190849066908a0089c088f07ab0850060f06e107bb080707ce077c080307c307e6075f072f0896070b084c07bf07dd080907b606c706fa08e2087e08a3076307bf08cd07e008bb08f80911088407b308b0087b0809070f082807a4079d0797060308e30876080008fb08c707b908e907af0715073707ae0751079e080505c30939084407eb07f3085208520786089f08a407ed078a0952082c0850069d0807085708400901084208e90547070f089108730855080908a808cc07f5085f075d0852086807d1095906bd07e40839076a08c1088008530864073c075e095607c30909087407e708120862080f07cb087b084b083108bc07a6081709660831079c08a9075c078b06ee07d4088507c907af074a085705f007cf07f9079508b607e7083607e007fe07a2084407730a58079d08e208530875081b082c084407da06d307080944084d074c073708e7078107c4087e07c207df08350829082406a606e407d208d7072e076d08f407ab0816072907dd085a071408ee08660724071907300856082108fd083307be08040898076a07930802074a08060848076d06cc08ea081c0a0a086507fb07bb096b07462d4d,
  0x8330876069c07f2076907b70906073d07b60860084b07d007b307f9087f07690943082b07640a00083607a2089f07f5071707ae078107ec06e408a409030a01081f077e08580776085e08fb0860079e070e092607ce08c1074e07a208de083008d807fa07930807077906c308840764067c07ad078307b4078a0866089507b208a407ad083a088a07e007bd076408d806ec078707bb06de08ff087d07f508020968079206d207a208070972075708ca082a082b08e107e006b1086106c2074206f6062307c7084507cd086908d008af084c088a0867078f084d07bd083b09d4080c08c208540748081607aa07fa07c706fd071806ee06eb083a0970081806db081d079f075c07f5067c081707f907b7070e07c20781078406b907ab05a2088708fe0886088c07df089c07f207f9081c082e0787076c07fe0801090706da070c080b07b5086907ff074f07c107b10860094d072008fa072507160848076b067507a40824080e078907c2065507ea077906f70761076b079e07ef07e1093707440900088a077b081f0962087f081007a2087307620862079d07ac079e078b095508fa0828084707f707c606f509b707d9079707b507f4092607bc08c2085107e108080848089b0740084d08e909c3086907e1078f081207e30773082f07c907f207a7086d0837076d077e0867085c076006b20960088e07ea0714088e0753078f07380767087c0705094208d208010773071608bf08de0777081a0750084b0660076c079209150863086508fb07a90999088107090842084407e6089b081e07db09210956078807f90851084108d5066e0773075008ba085e0704084f085507b20828086007300935091f079f087307bf093e086208e8084807e708b8085a080207f207e908fe06f3075908e6081d07cf078a084e07cd083c07e0087008a507d40791071f087a06c307fe08510786089e071807e508b308720808085007ff080c07a007b30880086206c3070908ff07cd084e073008800858083d07f608a5077c06b0084508a60736064d07e5077f0799087d078e083f0941091307a207a407db09390848095107ff07c107870794073e07e208d908e106be080408a10852085f076107b909b808a907f1070c092507e107c607890768075f07b1084308a007df09e406b70631073307bb0751073a069c07b3098507b2089e0796084008e107a7086107ef09b30739076806e907a306fc084b08d50705088c08810761088708b00774084c09d907b0084c0638085207b5075707d906950756088b2d88,
  0x81a082a079b090f0876076d07a607e307cf091b075607ac06ab084c083d078c08f108870829073e07cc080f0844079007380866071d085f075e07cc080a0828090308fb071906ad07f9099f081008170853071a090c073d07ba080b082b06ee078807ee07b408b0072a089d07ba07d3089c06f6086608d8073b08e1079c0864074207c507b20875085e074c08530852080a076207e7077306e106dc08ad082207850872078e06cf073707bd087a06d507ff090208d108fb08ea08bb08f1077c0795086e07b307cd077b07c60811080c086308b907ea08760874076c08090864087c096b08b7083d08770861079a072d06c407b5078408cd07a6066c0791089608e7076d07c006bf088409f008b9075c08f407e60841085808b7082608a1085e078007200825090c08030857083107d1076a083308860921084b078e0808080007ca08ce082708540718076607e307cc0775078e081c09670748081006fb09170851080c08b807d10834080e0763087206e00952075907a008a5094907e906d309d907db086207ed077507c70886088007a508c1094707bc075a088e0838066907e806f90818084a0760080f08430889074207ac088e07cd075c074006ff08ca0985081a080207bc077907b008e107970796082a08690793068a07dc082607a807840823084c0884081e083a087c07b008020823081c07b50771098c07df08c80832080f07c4083308f207ce08c008c1082e073a075507d4086106d108e8073f0728085f083408f3066807bc07af08270737073307f308300713083e067a0988088307ae07d20873091608ac08400823077a0898085507e50883086006d1097907e7082906f6090e07b00733073607ec080007ef086e08960931086907bb0857096108050803084e0872080607ce0882089007f506c3082e08a7073d076b07fa087f0802088207f905fe07e908720821077e07af07ad08bb077407be08a5070508f207d007c60792087c07af089b071c079607a3076408da073808d9064f07ef08e5079f0639091307af07ca084407a007ee0850083307820765075808370884080307a9070309a6084f07ea072606f1089507e2085e083308e608f907b908b90703074407e808b607f0070b09be096708e507b008a80925089e07440800067c07b4086a0797079f075e0862082406a508900866080e08380798070c0a1807cf086807b106a008a5086907d807a107760821065007db081d07770843088507500714083107be075d062d07e30756089606ac05ca079608802d7d,
  0x873062907ba06fe0875074f0882085e0841074d07dd074d073b086308c1097d084a08d507b606ed07e807f508fc0851074607b108bb08c008eb07fc088407c90853083508da063a07e208a5082507ff07de07fa084907de075c07e8081408f506c2086b092c0971075b096d08db0926075307d508af0828083207c4067607d108fb081a08b207cd080f0737088008b8089d07ea07b60761089707980676088b07bb07bf0760091e07050861083808bb07d106d4091507b607c1080107ba08c106f30750073b081908a207930710081106b60835080006f20859075e08ba0953081b0880078f076b07f1085208e6075008b10789076d06b106a6080507060771079908080871086707c60800075408ef0802079d07590878080207be081d06be087b07d109b7082408d9087b089e085008f507b80841077706da089f0727099107d907ce07fe075907c907bf06d7074808eb0840081d0912086d08f40847084d081c07ab087406510887078908b508b40889074307cc075907e40759071b08e007c20757084a083707ef06c207af081f0835076a080907f507ef08ea090807f308aa0665070208c7089507de06cd075e076c07f407db0789076308800843091f07800812097f08910722081f092f09a20851082a092b0942085409a40879090c085b073706fd087a097b0815069b08e608bc07d208c408cf075c08bb07a407cd0899076709410851093807a707b607fc06b507510747086f0851090607de07ca0996068c07ca083008bd0797079b07810828084606d706950921073b071a072007c6074808b2076707b9079b0835072d06ef08ca07c507ae079407dc0805093507c5074a07ed06870773078d0869079208c107c7082607c107db08d808cd07f406f408f309410844073a077a075507e00778094a07c308790857082607d5092408530979084307b608db0913088007f707f1087c081907ed08d706f9080407e20850069d079e085a083a083907ce07cf07c0086608bf09210818091807ed085c06bb06ed084f087007550866074f0702078f075607fb089708a60821081007e007c0081b07d3074e07d70680085f082508e008150894089a08e4083c070d079e0762084306a307ff083a077f07d2088c07be072d0837072e0a70083b077f080b07b3083307f9083407a108b507a7075f08e50866080f07b0071b0850071807a207fc078c077d076a06cc07190833091c0849074307f308c808b008f00787069e0914081b089607dc06a0084406fa0787077608d607cd2d8f,
  0x6eb08f308b8082b0883088d08af07af0923092d0609080408410881088b091a07e3085e07f108af075a093907f20858085407fb09f20881074c084b0892071107600818073807de06d7083e07e008c106750820084a07a7081807e007b8081207f607d5087e080807ec087608e007f207b2083c082d095c0738093607ef07bc081b0749067c07f0073e070d07c2076c083f0823081d07e20939079b0862082708e908470859079707e6074408ed077d08b0081d08a106cd084d093107bd07da07520702080a08c60893073a07d708810920090b086208bf0783086806e10816089e0787079b083b07ea07ae084f0871085008ba08e306c40847082b08b9081e08690891085607ee06da084708750830077f080808a107f20652071f079f06c408d1086a068d0743083d0883074306ee0795079308330678081e083808e007ea08e707db08800779082d0753088b08460a0c08f80868081a070207630724088206e906e007b807cd081308c207d6086107c1068a08ee073706e2075507fe06110816078a07040806073a06be08f9081e084308040884080407ae07dc087008570726079f07d808ce09ca084607f60800074f07de084007ac0798099e07ba086207f90919078a0946082d078f097007f107d608470879075f07fb08a007ff08070719095a07e2086c0900083e0a37082e0806087b07d508b1082a09160630070607e707df06350903083e0897076407e1078807e307f707a106ad071107d908410727082908af067d08f7092f0822080607d407b4080d0702080407aa072f078e0717071906d007780772080608800786076807b908e6084f07e409280766073507aa0820078f072f07e908d3076009c9085e087f07ac089007ab0859093a06a508a107be07f808e3076d0743078e06c10932073207d807370814071e07da07bd08f70889076e074e0748078c073e0827077f07f2094407fb06bb075307d60862092608c407b707c007c0088d0835086407d20841074b089408b8082708e6090708c9077e08e2078f077507420799086908ea08f80739086a07e30759084f082c07d207bd08b407fd06fd095d08a308eb078d084709c1073908c9072d07e9084d079308d508b507570799070f08a6082207d806f807ec07df06eb07a808a7086108b4088907da07df079a086109250985080e09be07bb07390857080b07e20806094c083b079c075808ea07f30820079d0798084508cb06f806f4070908ca089e070d070008c1088d07c0078f083a08ee07e2081f2d6d,
  0x8060972085f0644086407c3074a091c087508030908088c079b084707c106a2090a090f08bd08ac078c08ba08db0703082408a607ec07d107ec07da07f20749086c07c606ee07e007c4073d08be072507b70750077a071609930823084807a208b9088606fc08a7074e090f08520853093c0733088c07ad089707c0078009c306a7083908280768071907c0082e0798081a088d0898076907fd072a0880086f08a807e8077107a9086d080a082b074407ec0806066f0881080007b4086708e5070c077e075d093106cd090707fa0871089908b2097908f706fe082f0873077907a807b9085c079106dc08840839093f08a1088a0832079307ed07b3074f0871079506dc085e06c40878087d08ea079007f708e208ce08e007210731087508c606ec0844085b081807e108c608d0084409ae078e07a50861079407fc08ed0807082508be0756076d077d0752090008b306fc0865094006d2084107ba07b208ac095f071007b507b2089d083407590752073609430633084006bf085b07bc0649072708a0076706c008fa0819078f07f508e3087808530914090e083008bc078c05d10793081007d2097408930807082308c7075207dd085606e508a608100754085a07ec068706b307f0080c0702075a08ff072b077f07a60812081c085d076507a9083108d1066b08470808070a08d6090108f9074307090710078507d1088607e00720082507c007a208c307f6093007f9089608fc07d30843073e075007e1082a06d50864079f06e2078208ae087c07190822092a07e0087f07f40804076608bc0794088a08d40708080509020802076107f0079d078b07c4092807ca08c708bd087c077708d40877088f0784081207bb078e080f089107e7081608920797076a0753073c077307b806d2082207dd083306dd0803077a07dd06da07c507ce07c406f708e6080f08930739096507120744061b075107d9072b080f0763087e070907f3081607b408640877078a086f087907150797086908db08dc0791080c076b07c3083c080c088d07a9086d07c308d1071f08f008b30831076407d2090d07af07eb07ec08bc081b0959080b0918086c07e108a207f507f307ce081309d70868084c07a4087d08cf07c606e9077208ed08d30801085106b5075f087a0791085e073907c7083e072907ac07ab08f207b406be07e807bb072708ac088c08ae07e00896085f0755094007ae092c077f0779084107ca08110686076407c808c606c1083207e307f507f708610856079108252d6f,
  0x709085a08d4097606ea08ba06b407d1088f097807e9075206bc094007be08b708bb0853093a082f072d081807c807b3087606fb086107eb08940818071f08be082407e9079707a40916081507b908c108f407a4088e07dd07ce087b077a091b0665098306f707fe088207cb07c0081e07ec080c066f0854077d076e07e4066f0802075907da08fc089806ab06fb07f807de07c5079b0846080809590900076708370805086a07cb07f008cb07510706080408e207e208c008bd081e079e07ce063207e0075507e107fb07d8074b07b00839082f0919074d07a60838084908d8076a076e07d2070808f6082108a005a3081c07d007aa077507d909b2081d08090902084207c30748078907a508b006ec06e907aa077806fd08340726084a0794081d06f9081d0907075f082507b8078b086907dc066207a907df087e0653085e068508a4064d08fa079a09bb0896080806fa0713073e0839096b08780726082d076f080b078f073f07a90848084e073c07fd074d06a8080b086a07d7082b075607f70721089d08c5076f08660903094907d50754072b07b2085807bc08cc085308930788081c070e08cd087508af0962090f079107b3087807c2092b079d07ce08f507de07fe071f0872085b08f808180881090e080f074d067e0717082307c407cc0711076c07a3081d0895091207fe07fb066c07b20721095208c707bb085f07dd074a074a092b096f06f0088d083a0767085a0a25091e06b408a807ac07e008a509d107fd06eb0770075f081607d607d90795079106ed0885083108d2089907410794090208cd08b0082d0888084c07a808c807de090e07ff08940967076408a307da08740852074b07bb092b07aa079008d708110780077b089f088908a50823068e077107f60614076506e50768080807380703089308a60778081806fc081f0731076c0875077809a30851077a07da07ca0758089e07640781071c075d084508280973086e092a071d07a508ff081e0719078a086b07a50701099308a207f00744088d08af07ac07a507b908550833085708c40810084e07de074008e7084c07a208820756087d086907a40756083e072307d208ac0880088d0931082507f5076d078d086f0674073b073807b70607074c06f0079e0955075908a10760089707f2088806aa07a30841079f07a508cc087b0792083a08210683086a0889086e070808f3083c07f808a00873081908c207a607a407f80845079a074409020736085007a2083707fd086007f907ed2d4c,
  0x7bb080308f20621087e085b086b085c090f082c0917076d07ec082007e3085206f808c108e80953081a0724087609e908260805097907f707ee078408500867075e07a307ab08ce075b090d07ca07dc090107f5077c08a3086908cd080607c50708083508610820081108430776089b07b7078e0779084b0852079b06d70850084a087d087506f806d1078b089008a6066b073607d5077e08de08b707ab089a07a907de06e7070306ca080b077c083c071e081d0867084c07a208300a030809080107fe07bc06e3075706fd080c095e0747083b085c07070748071a068e075a08c007ba09ae083b07cb083a0799088608c8084f082d08ea06eb089b08b10827087b07f80954082a07a5080107ab07ed085908a4081907b407130830086007fb07e1084607c6082f0911073906e707c9087e08910814084f0890079d08a408640711071708620929074e07c907d90726079e08990806086d081d088e0806073f0627074c07e407c709010880075107630807087b08af088607620836073507a008f4070a08930920086e086d079607f80813077108cd089c0986062307b008bd077a0757078a087c08080791091b07ef07af0867080b0837084f07c808d0074108190757075e073d077b06d007830804086808b9090d08ec07da07de0832083208820786087707c407fb07810768082607c908c707d20818082706f408ea08150703083a07c00885089807480850078b085508dc072f08d8076907a3078f080609ca07ab07bb08140783085809440713085f08a307dc085a071907cd08b0079307ad074e083707ce0a000794083308b20892081908dd0719085507960657087907d1080607ef087407f90814089f07940800081407c908370765083208a3089608a608a6077f07f807a1088507ea06da078408d9083607e7085c07ef096c07ff0764090b08830803086307db06f9082108a306b307f008c206ee07d808650713079407e2069e08540881091c08140958090f0857085c076b0872080608370849063908a0086208be088408cd07cc08a107c807e1081208de07df074b077a08ba07a80805082c081b08ea075c08ad07ba08d908b707b706a6078109b1074d081f075b082007cd08a60742085908dc075508080822072408cb071f07ba0842086c08fe078907e607da075108b0070907f8071b06bf07c808a007bb099707c4082008500738090f0942076c092c07d6079d096e076806160849081807f10800072f08790859086008640908094707902d6d,
  0x89508bc0853077a080e07c008f30781079906d407a1076d06e708d7080c076b077308bc084e085f084707dc095c0857078307c90808081c06e507d907f6063f07ba07d4079d080b072d0846096508c308f8090507110810078907cd0891087a08ad07bc085d0875070e076207bf09de066e08f708c407e106630917082908b1083f07af073e07b207d607d007ba07a20844083007ba0809068808a2080307d608b307e1078f071105ef070407a30719084e07d0082208e9061808c808b6092a09b9089b07ed0903075b0792089a082107d207ec06de076508f4085e07fb07950809080a07ea0801081008280a0708b60943074f072b06f7083208b20790083808c20894072607c4077608c007c3081f080406fb0869080a082e082c0856095107f108bc085e072d089e07e207c8090d086c0800070108eb08300681072b07a5084b086d089807a50749068607aa08d70761086d07a00998098d0922076f091d07d8084207770874087507c306f2081c07a807b2072808bd0742080f07eb07d708960826083807b2084b084f0851079207cb07ac0796074607aa074a08b007f307cc0891073408a7088707b20874078008be08450817082e06ee0859077c0872084a093207c9076f06e7080607d407f5086908e2073508dd092209df09720885089107b8072407a4079006ca0754073507dd085207ba082607c606a6091a08620820089a0721080c0828087008980926072c08a00831083407df090408260903085f075e087a079007b80771078e07ee0899081f080508d50918080c087008a9081808fa083007a107ef089109e2090207b90833070e088907a008e1092807fb08ca07da0835081a068c0772086e08970832079708650866083b072b099f07ff072d07b907da06bb092c076b0741094e08750852084a08b608ce07350754079306a807e6087407f507ee081c07380865073708da0709082807f308cd08c70882072507530714073d090f083e07b508b1079508ed07c5073307a5078a0821085707b2079f07e1079307bf09050926099f0931084b082207a6086706cc075108690707079e0800070707df08600766065407fe081e0739083c07bc08120899064807da0836087e069207e6089908ac08e607b60825085a0776080707e8084707d2087809d8083b084308e70991072c08600710086107cb0800071e085207dd08cc081607ac078807d1086007890780079b0839087f071e079c07e6080807d9091d07d608d708cf07e107e308c12d6d,
  0x6f5080407ec0821092308e7085006ed0683076207c708a008770926086a07b8075907ab084a074908a30873072b097a07de0774077a082306f206bd077807a7089507b808bd08ad085206a80818083407c4091107bf0784075b080c07db07f707c3085206c007830816079e0925075a0962074106cb084908a1087c06f2090607aa0921078d0814085f084a08de081c06de08fe086c080507e20838094707350889084c06a907dd07ec072a08f5081b07d108430758091a07920803072208300776076007a7091707f609050763077706c008140726080508ca0806086b08c907f9090f0820084d079407040777093807c20741070a06db0778081c083f0735086e07680864086107f2079707ec073e076507d7087e082b090806fd079b0790081e077e080708af08b409f4079608370a1c06c9081f0811080408f8083007de07f707520939090c08b407a806cd06d1092c078c0945078406f805e108230828088a07d207b707b507cd088b07af07cc083807cd067b068d08c207fe068807f708f7088a07ee06c80964074b0768077b07ae08cc0936087709200767082307120915079d087f07e2083c07ee08fb0865086107bf0868068307d6089606a208cc08350863073b079408d7071d081b0910064607a007e9089108cb07aa087e080c06b208a2063f079c09a6087d082a08a508d50702084607d609a00817075307fc08440646086f075808d408430715092e08cc054a089c073a080d07f4091208030894074f08e507df0909073508da088308ec076006b0084807f308a707b6091f097f071107cb07d8088407fd063e07a40896089c08df0938081c087f094b07d5062406d807be079408d2070f08110737089b07f607f709430913071a074b085908de07a8084608dc07f70814080d07e7071d073908870794067306f80837065d068b06f507c005eb07a8080a07ed073508b808e0085508e40712074d0720077a083b085c08d908e806ce0826070b0850080107ea081b09a207e30637074b080206a1077d07f9089107d1071107a5085d076308e6081106ee074307a80732077f07f908ea094908eb0775079607bf07fa08ae07ed07e907f5083c07a808cf091207d1076c081c07200812080406ef07aa094b073808a8073508a6097f085a078707cf0691077e089906e5069b08eb07dd07bb0901072d0902082305a309ab0738078c07f909bf07e5087c085f082d08b608eb0966082f0816072407610808088f079c0782073c089d07db2d4a,
  0x80c0786085207f807d208b3085f097906a407f0074807fe08ec0882088c06aa07d90820079e087207cd08a209dc07de077707fd07f20942070d08820710078809b607d8086608f906c2085b06c6077907e407c6084b060a0914084407d0072407de07a307f406e707270825071907c807940789080c07df083e091d089b08710778083b085e07a2077f083a076208db076f07e3076d0761085208030708075d07f0072208a207f907c5085e083b07b0068708280864079d07fa083508a807550770087f0732089a08c7080b07f0085706ca087c06b1097d08c908090719081c081a08b307b50775063c08bf0725086b073f078e078b08a707e80778086307ab0794087308570807088108fc082807c3080208090780078907ce079307da078b087f072e08260867068b078107f2075d0844099d07cc07bf07de07dd0872071d0875095006d107c807a4089f085507d607fe089b07fa090c08e4073207ac07cf076306ca07d109c008dc06d3081307270777073a08e7073808940812064d08350889087d08a608cb08a9084a07f406710912093b081f07f806b408850816074a08b9078d07f5087508b509b3076a07fe072208c707b007ae0831081607770822089807d109110736097506f607e0084307db092508da06bb07cd08c107d206f7081908260836081f0896078508a7080a07fc090d087c05d7082d088307a90812081b09be07d40797084f093f08c907ce07bc06f8088007c4074c085d091f07c3075d08a5086807f207d2078c0717069708bb090b087607a3075e08f1080a07b707ee0799082c09080697079f07a806db06db07b2086307fa07c30870082c079b082707a107cd089708270839092d07ef08a00792089007b8089107de07c008e30959082408c407d2099006e908b70742080007bf087107aa078507a90947075c088e076c07ab07b50925087108410847068f0779072d07f107f30718087308fd084f0853089108e806a908b8082c07de079d075a079e0842096a07ce0862092807e808120752078007c506bb07cd084707ec08c0068d07c606d707f3085d086008e0082d067508a106f506c1084a0746087c077e089c07ff07b5078e0831079908a508d908820816074208a7084c08d509f00743087808f0092e080f08e6071908d8080908da0777082b08f9082608b70885077b087608040668076b0890068a0814072507cd079b08310802068c081f08ab08af0934081907d7099407d7093007b208d207ee08432d82,
  0x8f807bb082508f1070507b9087d08850788075f07fe06d207eb08080792076c09c4084b088608ac08d40790093b0792074f08120853073e0799088a08aa07c2083a077a07ee08b8082f0830084d07a0074608170825071d07090784085307d407ee081f08b207f1089808c1077307d0076207d4084a078d075208d508540887068c084d08cd088f088c07d007ab08900839071807e508a7080707d808ce084e06ef077c0749086b0628098c080008e706df077b07a0077609160820082308f307a308420901077707ea092507d8075207a006cd0902095707a007de08de07fd076b084307c407f007de0720076608d8086907e907da090d078206db085707ca0722087b08f10805079a089b073e079807440895071f07c806ee081d090e084406ec082e089f0971077807dd087707e106e806bf08a708330720084f071b080b075307e50889095107580870097b098e07e607d40886086407d8081107cb07970837089a0896087b076a0693078e08ff094807b4090708c6074c06e70855075b07e708ae08a9074d080408a408b6071d076b08f608b407f70a38081608a507e6084a080607b0066d0853075d0836084f07e607a8086f079b0804070107b4083e08bc080b08cd08b406c8083f07ca070f0981079806f8089906d906e207f10686072c0896085007df073b080b083a07d308e1077b077b079d0892075e0981078208b307a608b207280813070f08ef0793070307d3073f07dc0877085606f9089506d106ed085e0751079a079d0849087e081b083f06fa081e076b0858074206e508170894085d067e08a00858087e07ff08eb073e07200799082908c6073108ec086406e30734082d0771081f06f4089008bc086c09a8079807b1086407bc07a0082f07ea0741067d08ca07f807ec0842083007430871083808b2085b081b08de06fb07e009080732080b087908c107d30874080f0760074a089808320819085006ca07e4082906b6071107500801080f06db0713082107b006c1073c07ff09bc082d089b088c06d108e50734074c0737093308b607f608c107f007d507b706f7082507360775077109030814088d07ad07f7086308c206a008d8088108e1084e0829080508d80699082506970784071d08aa085b0746092007760730088407e3075e081a073f083a07be067f08e007e3091b071c076e0761078f089208b607c007d2086707b9082d06c1084a0703096909f1083208a107700814091608d5077c094c083908f72d6e,
  0x6f608eb08470866088d08c9087c07a8075907a0095007fe0856087d08fd076b07360731082f08d70629080e08780830083f078207ad07eb084e078f082907c507c7086507bd073408690918084508d508a20824079a087b093e0944069007c709950753088e0888076107d5076706fe07ae084a07dc08b3079107490764082a082608f2080607c5072d0806084b0850076a0845076b081e087e078c07f5089806f50885096b0732088108dc0809081c06d508c207980865082807fd05d8079e083808a008b3075f08ec0763083a08780813091b0834084009110854089407e30807077207d307b106d908bb085f074e090008c906d808e70850062b09270844072208c00924088509e207310695077e09430765071d06ce07d4075a08ed0852073907fa0743085d090d083907cd081207b7078607ad070e08440763084d06e5092d08c70802085d07d10802075605a106f20745076707de08be076808a808dc073d084906e808d1085f07a408160829084f0848088407da05a80972081408440797089e06a7078708f6075207b408220916086d088b07b107b507f607a9077607cd078706e006d706c908c107f808fc08410687079d081207f408fc08f3076a06af07f807aa073509720800083f08eb0842098808c006a608c408e509e3082407dc082007bf080107a208f20893066f088b076a089207ad0813072e089d091e06f40828078f083d089908b407a9083d08a9082707a90789071207fb093808ce05e108b1085e07d5085e07e1089907ab07a608b8078508210739074107bb086b079e089b084707d607d406500767089206cb07d7089708ca075f0824069c086e07f8085907f6071a0800074d07fe0922076c0743082508ec07be07c8073b0726084108290933089e07bf082b072008eb076a07f906f407e807b8073408c607d2081b072e076c07f008680821083d06d306d206b6091d08e208d6087d07fb07f4083707b4080b075c092c0696089b076c0820096608e5094f0701095a07cd07900790068d07a2073f08ce0868083e0721076506f006ed07400777079d085108320730089c0889093f09cf07730730087906b10785070007bf073c07be08130736080c083007a109e506b7087f085208b006f5081907f708a508790820075a07aa084107ca076407aa087e06d3091b0869079f08a3080708c90819088006d707dc07df07ab081c097406a409490844087e06e507a007d7080f07fb072207f907aa089706d82d5d,
  0x79c07c907f107af085f09ef0786089507ce07d70865086107e6075808a10757074b07f7073a081d078207ad0782081c08cb06c707900909080907e907f508b107c306f50797071f09900937081908e4081c08db06ec0918087e07ab088b085a088b07db0817072008bc078d0812063a08e70753087707ff089107c40841097d0866086b07ac07e308ee087a0840095408fb07a90812087209130724077108b907df086608a107e90849082608c4080607f607c2094007ad07b107af07830807077c0810083b0897075b080207b70794081a07d4077408ad07ab0770079107320864084f079c082e07f909ae087109030872080308b20762071307b907eb0698077a088408b7091e08a3076a07c607d607fc077f090608b9084708a8088807a3091e073b079f086d08e508d009a4086a071908660736073307070874078208d707d20717078d078007d907be0658078d080a088908c90899083a07bf0895082f098c08f807880775071f06c508180881089f078e078a06d40792087608b70842087708da0736082c083c072808be086a08a407a2087d07e508da08e207a907b6072a07de0899075308e308f8076b08c60764075d07fd07290704077e085a07c3077d08760792072d07f608af08040866083b086407c90807091307250827079406ba086308a107f1088008b709090729072207db06cb07ab07d407cc06c00845075607d107d107e60837092007930716079705ea07b907bb06d309830810086e086108eb0794085f0803081308680865088908aa08eb084f075a070f0886088f082d0848090308f307f8089a08bd08c80844076c07e8079c08670805082e08170786086407d9071f079007a407bd07f70841075107e9079d0771086008f7081b080f07870813089d06ee06e9083c069b05e7077f088a08650843099409b80903070c089008bc08030759094b07ec086106a2089a086e072a07d507d807c0082a08720871087a08360846079407d206c308290919072e07390827078e081e085d080307300799072307ce06bc077606790864083e08ad088807bd079c07aa08c407ae0679088d070d09b40929083e07f80920082f0800068b077a086b076306db08ee06d106dd0836084b07a007e707a108c60812081407eb087005d807da08f906d507af0908087508700825080208db08de06ed082b08f60758082607cc08480897087409a90887085907f807c6076107d107d8082a08b80824074e0734074308272d6c,
  0x84008f8089f08a5072a07ce0851075b07d3088d07d608ba081f080308d806af077a07180782081707d708ad07c80715076c085c092507ab077e087d087e066b08b707970805091707de081e07a8095507bf074b0771081e087d083d06ae079c07af08e208fb078007ed0823073508d606fc0810071408e7072408ce08e206c208ff08b907bd06de08b4079c066206d307d608f808af07940825086d0856085a07cb099c076c075c07d0066007400789087f07c9082f077906a807fc082808b107a7085608b708f8075a082d08810903086c081108f0086f08b2079e089b08a1098e077707550932080f08a507ac076307c50987081007d308ca081d08b50862081f08110811068f078e07c70912074907fb097908d408390804078408490855095c08b2094b08b5089c07670883080908af087f073d083a0820085007c90813093108320727086309100912087408390789079b084d07f807cf0820065008390862086407d1095208a20850090407c60835074c0862080b07db081607330690072e080107f2074c078208aa07eb0828083408bf087e083907390907076c07710761085308b107d507fa08b907d0072007c3079a076207d6073f081c06b8085b0915087707ae07fb0928079e075507c2074507f5084d077906bc085307d7089c075d0823076f08dd083c07a7086608ac07bc086f07cd0785080f07eb08ef070b079a070807c1091c076f073707f807cb090b0801091a07b407cb08b1072c07b2073f09230637079207780796079b094c065e08800809085807f30836095e085307db07ca08b1088d07c10831080d083d06b7083a08a1086a07a607c408860832083a08d60873089407670827085c07d10820080f080a08a307b507a8096d087e08bf082108bd07d607670762078b09050752089f08ec08d408b807de06ef07fe068e076a070c0764076607bb0820083508b5075407d807d6077b0873084c06ea07b607c3090c0819069607df07ef07f3086707e007cb088207380912083d091406fc090e086907e8079e074108550803086906e406e30761081b078108d706cb07d7083808730861080a082f07cb0960083e07110812082c093407cc08a2075107b60869085108cb07be0872085f076907be078b082b089706cd0929089807090977080007f5072a07f60783073707dd08940849082607610665084508c3086708b506c1077d076a079106de090508ae085b0829092208bd078f07a90568081c2d71,
  0x86207d0087408110956071008a008b907f10854089d08760808085708d008d008a306ce06cc082b0694091708bc086b08f8081f085308d70813075e096e08e1078b07a4091907d8073807d30779081709540855079207a1080106b5087a083807d706b007c5072d080d07dd07a107770742077e097709990837087006f207a9089809710718082807d708d20751078008b106a6069f07220944071c07cc086b06ef07a60796083906b608ae093b087d079c0717077a06e609b0079707a4074508bb0828071a0765083107dd0781073f0903080c0752059e086a07a207fd08960942091008f507d8081308cd076c077806df089a07b608b6092c06b0078f078208da0806073a07cf07a107d1076d066e06d407060898082e075b0750087607aa087f07a308a4079d085207980711072c065707f1077f067c086e081a08c0078a07f008620733079e08fa081c096307e707c5093e0756077e073e0921075d08b207ca08ac074c08b7074a0837081607f008c10827082a08c4090c081a084d08bc081807d607d106c1081707e1081108dd07e908a407d1089e086507660883084208790764082d07b7083807670761081a07a40764081708a208dd083a08a20690083908d107f009a7080807d8086107e6089d078b06cf0809082b0756083e081607d6086b084f085b0825087a080e07a6072507e3087b0851075c07a30795070d086d07bb0868077507ce08eb07c5083407c0084807420860088a073507cb082407eb084e0784094c0907083a0921084508f60828083f093d077707af0815071f0915070b08de07d507710817075707dc08140860074e06d408c00774074d09a807af07b00847079f086006670810088108140853087b087e06fc07d9087907cc08d508060798079007fe07f807f80778083e0705086308c6086a0813084208fc06f508b908a608c8079f0804098009cb08cc073b0795086d0769080807f0089207f506f507fc079908500707082308770856093509640960079507e709010735097b06c8076a083c077007ca0751080a07d10735080906eb08b6070e08ca08e00921088807b1086c080209e207b6087a0853084807b20a0b07240906078d07fa08ee074807940881085e085f077d07b80701081f0746080908f708040819093907b10763078207dc06d9083807af0786092507a4089f08c50843079307410734071f07e408aa088305ea074a086908db0745089a073b0758073b08db07a32d47,
  0x72f06cb084007d3075708c507b70808080b095c089f084809be090309470783081c07b407c107e40825085e089c088d087f065a0824086008cc071907fc07d9079c073a07b807b608b808b608a1079a074a06bc07440756077307a007e7081b07e00765086306d808f508bb080d07f007d307fd07d407f4087007d006e507a30885087d07c807e108fe0897076707d607df07c207c207bb0861088108dd08540824067c082c077b0817073007f9081308b9083e06ca070308220846076b08a6071f081707220875071608ae07be084107f3074606d60904073a0915096c07ae0853073107ec086d083507ae0790077f07ab083807e107e807d607d307fb08460814080507bc0835087b07ab0800090f0823075408db084107330666088f0785087909400804083d0898078307a908eb084a07cf080207d006e8085706920801082108c1068506d608d4095308100720073d076c076108230784081a085a07ae079d0956077a0735090807a8084108a008970724087f07ca07f207f706f707ee0844089c07fb099b08c0076006f9080807b6080f080306c708a70855078208410801072806ff0797083b082907d0071507e40826070d080e06f9084b07fa08270743080708810832099607d4082a0831087c07d207100867073f0798073109b1091b07750816085608f2076207d0091d081508330758076508ea088b08f807f90716074407f108e7070a06e708420839081207dc07ad08ac090d0759088708f307a6084508920871078a07ea07c808f706d509a707cf0840082307a60898076406a6085d07c0077a07a507d4084907d307cb07c20743072a08630775071a088b087e08d4088e075e075708dd08c007db0693065f0781077907c906ec07a7083b0a13082808680834082f07fa06ce071007b70826095a08eb08c5086208bc07270772077d088a08ba08b2092b090209af06eb07db07cf085a086c091d080309360810084509600849083708a7082d07cb07d6073e084a0789083107a708e8075f082e094008620875090c0806095a07aa07fe07bc07cf06a70705084e087308500843077f08a707aa09310700090507980828094407f808f70880083608c5074a090907740685099d08b5080e08ee08fa0806086a0930079108a108e60886072008600904087a074c090f080d078907510733072f0869080b06ba088d072508370853084b0795088b078e07ec079a07be07d008ce08ed0871080609322d6c,
  0x73507f306ed07700898086007d907290877081f08510783083e098d0790078d079707e80771083b0816076307920887083e06850788070608640635084d077807e108280709081708cf0720073f073007ed086907670757079c070e080f07b6074d083f07bd06e608d507fd0804071e084e075509020852073b07a8089306c5089e08aa07fd07de079907ee075c08f80832072a0919084b08c10846077607ab07bd08cb08a5080d08b207c0084d0854097308040910084b072707ef06ef0852085c069c0748086a07d407ea079b0899086a09310815070f076a0752083e07c20861087006bf081607f307b708760850084d07ff08790787085a08e207e208d607fb084c07ae0889074e076f084f073e072008d8080e090109e8089006a4070e07f807c80752088e07bd079a080a084607c807c70824079e08ae07b60779077f08b707c5083c085c076a08a307370606084a07dc07e907be071d0752086d085d092f0841076106f407a7069708e608b3076c089507a806c707d20816079607ca098707a108a90788082a07f40881090006dc07a0081b0729072607ef07f00868072f0913087f07c206ad08bd0919078408e3083207da073c0766099c08950816071408540789076407b608cf07ab083208310757089207a808b80822077407e2072207c708b4083e082907f8076c07220774074808020877075b073f08390785088308c4089908ae080407c407c307060767077107940856073506e507cb081307f5080a076107c60809076d08840948076608e8091b079a087407b6077707bf069b07e207fb089407d6075d07c0085d083907e2081208b508af074207b207b80835085808a8078f078c095c0780064e085408640806082b076508cb079b07c707da083b089d08b3078807270840089a0860088108b007dc07530836084308bb083d077508c907980916087f07bb07aa075b070507be099b07eb07a907cc07d2080e07ed091d091107b108f1076507ce08d408780863087506c208ab07e1077e07d108aa08a407aa08a207f607e807e8065806670795075107a807b6092808e1079307c906ee088307d808c708f807e40895080a06d708f20762083407c707d607160837081808ce06ef09690811085b0727074c081f07bb07480819082307b3075906f6073c07b207920889086d07ed07f50705074d0747094f07db08f5081e0968084e09a9070a0899086207c30763081c07f8067d08ee07382d63,
  0x799086d07c308f008d608e808cb089507a8082207cb08d009230881071a077707e307e508070830079907b4073b07ea09800851079608c1088906b3091a06d3083a0850078e07fb07db083d092e0824080607cb072f072b08f407aa08540824073908440852081f09250853087b08e108f4086f08d2089f07d0080707b109e307b9090f0767078c07d1085508e4087b07b207cd08e106c9097207b1088907a907400721073d06c808b308de0890085808aa06eb07e8071f083d07c4077608b4071c07ab06ed067f07f906c108f007e607290826089007e307980884074d08c7077b0848081f06bc0869080907ab07ae0819073b07c707d108170864089f0760086307c1083807b20841090f08b707d80839073d083406650875080308b8074e07dd082e079508cb07b508440729086f0713072806a608c8072207ab082c082b0858088608a708150724071c06bc079407730828091b07a1073a075e080d078e0845083a0726076a0863080f06e607bf0873076e08370811083806ef079e071107a109c807d2075008f10772089207e108eb0765084407a808a608de08e9094d071407a808ba086a077007d1085508fe07b607800967073a081608320813089b09020894081407d208fb069507ff082407d50836076f0883080a095806dd072b06b90815074c07b1084207e2082a08560882090406fb07a7086e078b07a0075c083407ed0779080808f806f6093907d00a8e08aa08ca08360878082408c607620845078b076807e308130779096b090807c206fb05ff08e408f606700877080707dc0781082a075d083c070507ea081707f0068d080f07c8081307cb07f20752070e07e9075c07ad0801083b078a082107c708bb089307e407c9069907af07ce0742076b077a088309d8079207d8073407e7071b08490756070108e40705072706f407b207e008ba0801083e08ab084e08360784087607fc077b08a6084208530898078608830717086907a107f006c2075807e307f907f706fa07a3091106fe080707d1080b07c908f2083e0856082c088c082806d708200799078b0819068e08b708b306e2078c071f085e074f083d08f607a608e0086c065307c9082e07c00897086908a2081f07f907be08d5080b095b088a070d086507cd0773077109c308340818075d07e407da078f08090860089a07d308770847076b08c908cd086107ba08c10801074c08e5091d07fc06b208320810078905d82d5b,
  0x7ac0710072507ec07d908c5088f0753076207300833084608c10812086c085607d7082b07e30861074408cf074007520951086f075708240855090c07cc0677072c06f607cd079508fc071e081607c80822087207fb069e084c096b0766087c07a0082e0771087e0877087808a8090b0809079808550846090508e9066c0868071a085207b7076708840828082307b90860071e0809082a07f706db08f5084406f5086f085807ae088f08d208f8071d07fb07af086d085f0869089c074009b7085e081d07c2085c07fa0902084a0838074e088c07ab082707bb07ec06490752076f07d706d40859083e086307a107c7093407c0080e08cc06f907ce08bb075107f1075507940844082007dd082c0a39089b071a0757077708450754093f08070805080b07e50782077e078b07e50680075307fc0902075b0763089d0747075e073c073e096508240750067507e107b80784076607fd07a6088108350888080e077b07c70720070b07de06f507d6080f09e308560725091008d1080d07d6071607580800083a07fa0776084a07eb078a0913078b08170702072d080c0908075208d10733088e075808b207c207ba078007c7073d0905076b07de090e07ea083d093e082f06a507ab0830086d08a907e808e306e508d109750897072d076b079907cd072d0842073107b8070907e1080107e8070008b307e509200770087308d3082006b4078707ef06c806e608250902086907a608cf097d07fb086c0915082a068a07d7097c080e084409630723083007f507fc08e308670973071007f90816081907a607f906f80816079e083708d6088a06ce076b08ee09d6080408ca078207fb07bd072708a3081e08920877086f06f608b009f807fc07fe075706fb07340831078b07e908aa09c50867087d076f07c1073708520740072a0805088b07db086d08e107b6071b078208a807d108430853092308340758084907710851097508cd079a084a076608da0814089a07c2081f06fc0840084a08d70840090f093d0835098d084c07ab08fe08170807082d084d089a081507540871075b0923066a08d107fe07890829082a071907c9086f06a7087a0787086f0791096e08460884095a07e40829084408a606ae08ba07c108fe082a073607c207cf077006bb076808a5077105e8081d08f80827091007d40835078808c20885096a06eb07a00871072a08f60771084c070f090808cb07fb081b082a079e2d5b,
  0x74807cf078c07fb08b1081b0802097e08f207b8081f083b081507f4075009520821084d071d08480859086707cb089508240872081007a907400776094f074e0814079a069c086a0778071509210715080e08b10805076e08bb07fb0878072f087507c4086b0873070f06d907db084307a40908077907f008ac078a07ed0782077c0711078d089506860802096008630817087b08500897086a07e406d2083207ea075f076b0834083807a707c10932082e06ff08c6076708b30815076f087207fa076e085808500834091a08b807d007d6085808a905e507d208330974089c0722090b0857079308cb09140897079609450830071a071a07dd0971079408b808be076e070707ef080c0821090207b008b109420800073a0a0408c6072906df065606a008a5080f08f007a408d70724086306bd091c0812091d08200754091308b6078c0a1a08f30736078409a5095d086307c4082e06b207fb086e0856078f08540779076c090a077b0954070508a4075308b7066908d608580795085b07f707db0828061507f609d308c407240904070b082707f608a307f2077b086809cb07c708c907df07a6084a07fd07b207a207f70931072d092407ea079207ae079f07bb07c206b7081a072c090e08600908084c0799080b084408a507cc08ab0886072006920816068b089107690748078f07ce0877076307ae09bb073c07880829079e070d07fa07180993086e06410795080607ea07e1088d078608df071308e907fd07850832080e066307ee080207980786078e07cd09a207b2078907d0088b082a064207c407d5073406a108fe084e0839081b087108080745080806df074f07a1079e07a507e209d308b5088f084c079507dd0927092d07d0082007f60832084707a108a9086206e7081f09300770086506b407e9080e07f4080f087508bf093008dd08ea07f6098d074f070c081b083e07a3083d0870075b06ff08c407180867075f083106fa085b0740067f07e507a1086507f00889070507c407d108b6070308de082a085a08a4094c083a0895085b0879080b0750079b088807d2075c085505d707f60786074608ce081708270950084306d706bf076c08bb084e08af0750082b08a80808072c07eb0791083f0725082d077d07fc095608860857087d085f07bb08e308570908088406bf087b0897070d085a078e0767080308dd0794081d088807e6071608ff07eb071a07fb083107292d38,
  0x86d09350873077608d8071c0826082c07c5090c08600994073b07fa093a075308a207e2085507c1089f08510855074208d507aa0794079a080c072507810826081708a0084a078a0795081d084207c108a30854074c07eb067c07fe084c08ac09c0087806fa089707d707cf085607fe084007610884089808310791072508ae089e07e308ae08ac0772080c088a08b7081907d0071907f6067507e5083005a3079d072708420919082a08ac07850648076a07ec08c10783095007b8086c07a007b1076e08160856089d08d9089208c108790713091a08340784077c0914080d08c4085909e708e8084f08e40812073c08a2080d073e08e8078e076f08cb086808f307cd073808de08c008bf06730839090207580758075c0945082106e0079d08210926082d07ec0779076d087e07d80939079709f50962080d06e2094e07530892077f07d4088308ce08d308eb06da0775089906ce088407c4084907750a8e081507bc090608d70883078e071b07a5075c08c10917077d091208df09a60776082c0803077d0908066a075708d008a907ff080308cd07460862083107ee083f076b088d071d0797085508540761090608490936073c07e5090d08760734090b073d089308f80749083a0669095608a307d1071207fb07d40931084d07ff077d0724083007b40855072e07d308660992081b07970834074508db0812071008e70745060408980833073b079b083707df07d0094609ad07c7078b077108a5087e08bf06c807b60717071c091e077f070e06a2078106e9090209c1086c063d07d4082a080d089a06ab075108530913079107e20907080f07ab0839073a087207f007ca0867086709fc071a06f7084b07b6072007850740077c086409a407cc080306bc0755082308510647079007d30896087c07c707ff086108cb08010748072408940991091908ee099a080307c3093408a1087f078b072606c208fb0958074c07fb06a606de079b07c306ee07f8079e080d0924080007eb08940780071608ee07a708b0075f08f9081f07e908a6083e073608c107bb074e070107da07d4072f0677089708580859073c086e06cb07da0765079607810791081c06fc08fc0851085e08c907e30946093b06a508ae079506cb0803085306a2084a089f07f207890740073e07bd08520867076a071708f1082708d2080708fc07f408ba069f07a3077e07ff0900082b08070807088b0720081b2d52,
  0x8c308ba0713070606e008c70763077207ed092406ff086307da08d1087f0776088407cf08a208e807c808070834083a094d08b2081707990777082e07e207b10764083a074e071d088a075d076807a2087a07a20833083c07b2083d0759071f08dc08b806ff08da07460801084c07380a2c09b7083108a2082e06f308bb0653083907b5071f074d0728086307f208850957073f095707bd0913089708fd089e07320803082d07e3090e071909090849086f086f07c806dc0898076107f107c908670734078009b00863081a0738072e0847077c079306e7085a08240859087a084d07c7081108790748076f074d07d2081c0809081b06fa07bf07a9081907280843085607f2076507f307f1084f07c4089108d00892076406e80843086507d807eb08ac072d08560942072807d30620075a08be089a08d7083208c607e908e306ad090a06fb08360943075d082906ea0a1907b4081f07cd07320880082e08020742074f080607f2083c088907ea07d20891066d07d40894072509050768087b09d2082c0737080807b008b508dd08df078a077108b507fe077909a008b8096b07ce08b8085c07c907c308da07a70844087607900799093d070a089707d308f40702078607160747089708220746073406ea07cb06f907b508ff0937087807ee0849086a077a07a20757094b080407ab07030960081007fa077e087a08d606d50871078907bf0820089207ff07e509150793089e06c7081707a606d607ec079d06fa085a0804088d073f05ee0832071d07c3090f082507cd07ce07c507ac085307ab08f40802075e07ea0816083306b6077a08d8068c08da075e08b507e607e2086608e3087d0732088b072c080f0797080a07fe06c407b1076a06e3073b08ff07a606b906e707b308bb08b008cd072d08a308e9072505ef077e082408b5074407610724080e0899079b089c0801088f086207c508e007ee06fc0852087307df08ae078b07d80884085607240731068e07a9090a093208300781080607ff07870760069d07ff086309d0078a073908e207f107d707f0076707e00858079e084a0815080f0874080d072407a0079408c607f70887088707f708b908ad072907ec07d4068c084108a207cb086306fe082b08300838084e085e084f084107bd0748086f06e30813083508990831079b084d076707a706c7081f09dd0799082d09bd090d075b071a078c07e207b1089708a52d52,
  0x80608a1077c089a07e7083207aa07f0089707ac07e4095c070a0881082a07e8079b08a407ac079907f5080407f908d9092b0887079a06ba081c0828089d07e707b607cb07b308a407a608a7081607c406fa082507e2077d07e60787080a08fb07d3086307e908cb084507de07c40851082b083e089a07c5076107a807f4085f08ad07ec080b089007ef0857081407b90839082208a406bd07ac078006bd077c086c084c07a6066108c50690072a066406cd07e407b706ef069d074e066706f407fc084407de08e007d907fb089008ef089e07cf082307f30880088008aa081b06ac081d078f083d088d081b09150812072a0858077c084508de08bd08f708340849081d07a3077708e6074b08a3092009f60837085d06a809070830076008e107c6089e0716095e085f0667076b08ad06b507ee083c08a408b308aa08bb07c607ee077908890787085f07f5072207be07510787086a06d307370828084208bd0849081d099f074007af07b007a608dc0870082e07d9078808a508c208cd06f80710077a0750090e080606be080908c70839079106300784081d07eb0777086405cf083c080808010817082007cb087506be0937088e07ca091e086c088008ad08500866082107d508f7084e06b507e90799070a078f07910670088407a308fb06b006b60843071607930721076f074507690801085108ca07d607e7071208a608c40737079708510895088a07b3088e077d086407c908ab08fe08040831075207d7082f0857078b07fe094408dd07e1090f07dd08ac08b808c9078709a507f907c308a9079e08a2070008f8080508a7092107e707c2085b084f07aa077d084e07c00797081a079a073607fa090f076a07f60915074b088c07740989085c07d507110830081308bd079d0900084b08010893075f0900072208470913062b083c08450782081507750852078e07d708fa084108a40757079b0843088b08b70755085707f508b4093b0903073c0768072f0823087e0838076509b608a8093807d8086307fd07940757071106d2065b07e808590610094e074a075e06e4067907a606be08f408d406ef092108f508c107c5085907b108270723076b074b087407ed07fc07ba083108fb082707de0970071f089a081807560837067a0815080308c3076f090b088d08b908ed0828081206db0835075207f906b507ef08e5067d080b092107b2098c07e208dc08c5085f2d4c,
  0x89608a2081507e3077708f3079f088f081c085707d8075b09f6093c08d208cb07d708e108c107fd08fa07b4089d0789079e07ff081f08be080107a5088a082908690829088a0644086d07420867070507da08cb094807a008c4086808f808c208ce07c909770882083f075a07d406ea0762077408b70831078a090f081608cd065708070733079707ab07c2077f0893089a068f07a708e008330777075707b808e307ec0780090007a508b20778082b07c307c707fc080c0996081c089107150879088c082a095e08f907d4082f0839075c06fa0741084b080706fe08720747081108a8077309c00918083d0861092c08a607e308f6095c07e90985078f082407e20753088908db072f0861079d07ac082007fe084e080407af093907d307b407e1083d085d088a076808250903092f07ad077008490925074107d5086d08800825089407f90770078c07f308b607c10876091406f807c4078c05e907c0078208200637077408d2081c083508280857076d07a5080b0939079706dc073207d609350888086a07f6076c07910723081e0731080d074007d2097d080406fb087d087908ee081708720898072c09550705080208a0079d088006a4078f091206e80702088a07f7078607cd07dc08f608e80874076b07a9082b06dd0824086208f8074008f0072d0871077f07d107cb0700078608ae072609070742080708ee07b8078707ee0795079d07f108b4086a08480783098906b0087907ef076f08cc09440746086d08570915091c08c607f407ed07fd07f8084b07ff073207e308ce078f07ef07da0695082f08c706a40706083f082b07b8086607e1078108a0074e08cd080407ed078c078e07b80826074f07a10819082607d1080d070c08e2076a076e095f080b082d07d4082d095008bf08dc07b70805084f07a406ed07cd08d10772078508d4087608310797080e090f08f40843077e07ea08dd084e07b507ab084f085209ea07d107d507fd0816075807e8077807dc07df07b3084d06c307ac092506dc0861076706bb086e080e07510876082e08a808410986069a076b077808e6075f08a407ba07be075507da084f08d808b6081907aa0843081308530a0806c1061107e608dc074b07f406a208d007cb089f08a5074107be088707ae085b08f5067507f90846087b072407c7082b0860089f070b0820075707c607930881069708a00861081b07d006d6071f2d5a,
  0x82407af08cb07c308be08ac07b906cb075f087208bc07e808b6066408b0088008090702085608f5093f074e0917080406cb08000851077c06b107c2086c07d408f207a807ef07e2074407e9078f097607aa09af08dd080d08070814087407e807ce07a80797084a08ba0725084308ac076d07e607f408b607b4080508a809160880077007c6074c07fd0870079206e507e407ca080108d7086007d607a9082c0827078609f108a7082f08df089008100902078c07e407b807ee083408b206f10845068a088107e906f908be0737081d0772085008110790090b082a08bb07ef0852089807c7081f07de0928080b08e9088707b00850062e08b5089b088809ba071e0786089507df081a082f072f08b707f507e40958079c090b08260770073d08b909580858074e082e088f087109a908cb07b4084107b2083207d70714077707890820079e086f096b078b08640a2d08a708a607f90819088108b7082007eb0718078107c70890080508f5086e07ef070707a3066b08ea08bf06fe07c306b50874082f07b708af06e208a008c10777076207e408ea0a0a096708470833082e090e08c0089909e108dc06f1076f0797083608dd0824088107570866086e085f072107e407c1074706700927073c0872082107f80764075907ce08b00821081e08590812091f08e7082f0842078a0777075b08170810073d0834078107e10872098906e907dc077e086d07a008d1074f06f807740870077d0785084008f80914088407eb084d07d3079707fe076f0854077e076107f4088807bb0921085f0848082606cc0792084c087a084a087507ef06cf07c709af071f067c074c07a9090808fb06e5088c092c08bc0865073a0847076108160607087a08f408b208de0a43087e081f0938087b0769074c0808079f0787075c083007c907190960084a082c08b2091a078e077907c1088308700824084b093b07db07dd083e084f0844088a078b08df08ba081e07dc07a7080d0825089508a807d307ef07d2096e089707fc080b07100862079d0762085e080408af0867097a091b08bf07eb073c08cc0804077707c008f806c3067f083507330770086c087706820871073f083c078b08c40841081608a90864074b079307c0088207df07cf07fc086008c8081f07490814083508ab095108aa073607b6077d077f0878082207a8083508bd087f082808b9084d0686084708b3086b2d56,
  0x7a90778074e08b907d608b0082f07cf08cd093007b907b4076e08ce091c090d07fd07b70921085108b8084908c307b607ff074a0758096708c1089f084c09a4074a07da095b072f081409230845095307f506b208fb073d07fa07f1076c0876088e08b5087d088e085208c307fe07f1084a084707b30934083808540957079b087208d708c50954072a084a079108b5086c077808a8089508a40859075e079907fa088107170939080e081e076907f3061307cb0866088e07f908660922089c089707a6083e07af0760077a08e707e20784082507cc07e1080e083f0840090508fd08c507cf083d07b206d0073b083806ec08f907900987089b0839085c0719082b09920852082106f908cc079207e007d9083a086d08a307f6086f0769075f0882081407ac0736080406ca068f07b807d107c3074707d80896082907b108fe081407be0761079308fb08f3077708410800084e077c08560824087e0788069f070b0896072907a0070e080c08a607db085307e2081f07c40830082107d9089a08420876096407c3074b07fe08ca0924084c08d407f509110a1306a107070823087108dd06de083606af078808bf07a80812087209000947082a075107f1075307ca08140773081c079307a207be07e807ce074608a00886088a06f807dc08a407790809083707f1075a078c0883090d077807c708c7080f077e06c5096e086608bc0869091a06f5068308aa08830784086408d706cd085a0738072408600874069f07c9084309c3099b098808dd06f807cc089407870818087007770818070f088c077b077807e6080e081f073607dd0877094608ad08a9078b08c107870836088e081f096f07b606800845079c07e9086b080e085f06e207fd0891076606a5082e0895074507a3075807f0079507bf074d08be091f086c074d089b088e0884072407fc083a08ad07fb07ee08ca08ec073b090307dd089a089a08e708250871083d07e4070e0733071f08580914087907b9088d07f7083607cb08f30836089c08bc07e0084a07d2076e07f3064c086007f8092e071b071f08f9084107b808c20861077307f807df086b08c9077e082d06d508a40772083e08b207e907e707ad07c7082f08f908b9081c07a0074907e6098108a507ea07f8086c080806ad073c089306dc0637095e089d075d075a073007de074b07bd08310700077307d908110731066c075109502d3a,
  0x76b07bb06c506ca0780088007f3075d08f408470831094909610896086707ed0769076806e508570792070e08e5096007a4081f07aa082d076308b3073a07f607e4088f0886089d08aa0684092b07da074607ff080b08c008840843076b086d072c09b907fd090906c808610834076608e8086d0886088908da07a40779091e085e0739081a07680724085d086907c808580838096e07340852087407d408f006d406e50829075f0773076d06f4080b0899081f093208ac07c7065f06780854062c06fd076808dd08c0085808e2083c078307e6076d07d4065609760864073b069f094807bd06ff07ff0a1f07fc0891087707d409a8081f08be06c108c807cc06f40721089e06b40716078407fc078608b60724073308a207c5076e07fb075906f708ef08af079c079b07f708df077a091c077b074b075b086f077b07c207790860081c08cd08d6087707dc08d7076b0714077507fe06e607f8092407b60869090a07f607cd08f8088e078607c6080e078008c808b008ad0803080507cd07f10880060e084b0784091508f107bb087c072406f9082008d607e007620856082407960779074007d907a9090a06eb06af086d07b4077d080b07ec07eb0931087509570756080507ca081c08090832092807f308a7083c090f07c009c90905087b06ac080b0713077207ca084b07cb087806a1077b07e907c607a107d608a807bd08a60957081e07cf0805079d066e084c0822098607fd07a0073b09450680077f07cc066b089c080e064a069a0858088406f60739083e084b0633077707ec08520782084e0835071208f506a9077408050930090007b9083f07210847088507c6080b066c07b80766078308f008d7073208bf07b607b9079f084c093207dc07c7086f075e080c097b0875080a0751081b0905082b098e076e0784089e063a07ad06ef077807c4076407bf0752081e07e70812079e06d006f308e007cd08d108d2086906bc074d07a4063807d308f5075608d007e2072c08c1074408ea0826073207d806fb0946083f07af07bf086107bc080907f606f80912070a07f007e706de088307f907060809086c0898082a076607f907b107cc0860086508600757096407e406ec09fb0697078b08d8071d07a3078d0875078508db091f074806d908b60966083b08e6091608ac081e073b0777098607e20744075007ec08a908b307ad0854078c09972d4b,
  0x8b50780079908c10812073e06b407e40850081d070a0934076f0831085007bf0833093108ea065b06bd085507b8085508c60931084c08db08a907fb0809069207f708c1074a077507990798084f0738082106c9077c087f0976074507fe08440942073c0765079809020891089309360745083a06e40742069c0887082507d707d0087607ee087307990839074a0809078f06d1084307e907a1088d085a07f1070707c0091007c507d308b7074e073e06eb08bf084c087407db070408950935086c081708c107820767078c08bb087006f808e0085108ea09ac07f806c9086c07b7079e0836086a0884078707b607cc086f081806ce07d5084507a307da078807aa086b07c0086b074408bb08d308b6079e086d08c307ad064f094407f808050853081206ee07f308610834079a06df07420775093e08fc081a07fb08230825081208c508d8070b077c07d107f607c707c0083e09660866085b08f907be07d5084407ce07a9092e07cd0806080a088907ea08d40871093c081607da076a07c007a007da086608380827075207ca0882083f0756085609da06c108ca0856082a087207ed07c807a106e9080307df07db084d08f20795079307bc071d087e097407ae085f079707ee074408c2089908c7089b0871078a0824073f08400756088208970734093f0834077e085708e9077b088b07a9083407df06e007fc08cb07a4076207d306f50841077a0729095b08ba07f306440668083508610810095f07fd0750086e093406cd07ef06b20717086708df094006d1086007270812073407e60879083106e30865092e08e7082d084e075008ed088b07dc092e07fd08ca080d082d081b079b07dc076707f90836079007d1085309e5080c079b073a07780831084d07cb08eb0797085207360840084f09bd07330673077b06ea060c077407eb08000724076c08fa08b007af07e908000776088308ee07ab083d07d107c6078007460883086207c307e808c508f407fa07ec07a80856069e07f2077505ee07de08c3090c07aa06db083608be0851084c0876074c07ff081007e4078908bf08a809b208240668078f0748054f077b07b90840090f06ef079607bd0815073d0872085107bb0880086d09a108110923083307e307e00920087908b00854083206aa08ed081b07e1081d07f507c5082607f5075108770833089b06b707ad091d07eb074608332d01,
  0x8cc07c8077f0678093809890725088208e1088207e707940826083307b4084d07bd0763082807e808920765088f08d3078807e208cb077f06ce080b07a608780801079008e8088007f108e40805084e08840878082e08a1091408ef08b207e6075a08a808d40855075707eb074a0831072a0a2e0840098a070306f8080a080a0898086e0800076c07c50765090208010785084407f8082d0853087506a007e0084007c806a80693075306f807490807093407ea08bd074d071d07eb07b908460808072a07cd08be096b08070743084b07da0920088107af06bc080b06a308c00811093408ce078a07cd08e20708082306d3073f07d4078707f008ee07d0086507fb07b10835088a0812086a068008db07a206a5088d082007d3081c0833081e078f07a106f0089008c107f207ed07000819083c085f08060850084e078d07be07420915072606de074d07ae08b6070008c907bd073c088e087a09450764082707ba084f086107e7082408ea08bd079e0760092e06fa0650071c08ae0837089908be086509000883087607d7073407bc076b08680843088106de07aa07b007b307dc082a074607d0072407f00737087708da0889074909df087f07f708b8075f08d30799079508ba071d08b90939070c080f085908f3087a08d6087608a5080908700736087307a60906083c07de079307d607dd07b907bf08d207c90923077707e9081407f2077f086407c7072607e20891072a07ef077807b008a707ed083e084408c9082c088f0803084207ab07fa0772077b0756078b0758084d086106d2082007f207a208e807d806ea0862073b08400762080a0892079d073e083d06a1085109390a2307d1070b08f106d508d408ca0895079b08290a48072a0969077f07b5095007c7089b06f9089b0808073c07bf08cb084106f10828073109db07f90776080407300874081b06e007eb07b607c408c207d007810761088f0907071e073b08c3076407d6086408da08950848086f08dd0871082f06a90914086c089b07b708f0086708b207ec073b073d07e407e408ae06a5085d08d0090b076f084308980745088e089d0715073107c9082307560783077f07940804070c075b07dc089f0807080d087107b807a30837089d08ae073308a509050975081708fc065c096f077508e207d1077107e7075807ec08c8083507d60719086c0874081f07a609562d1f,
  0x8cb0870075b074906d907db07ee099207c5075c08350704081a086a074b08b9085807e608f2076d070b0822093908410825083e085807b207a908ab06de07fb083a0905082b07a2078707a008aa0839083e082207ee083c0818073b06a608b2088a07d807cb07fe0895072e086208d90898085707f3075207a907ea087d07b907d9085007da08980789078b07a907c407de07f707e007de087908220846078e08a508b7081c074b087f0843075c07090721089108c007a0093006cd0881076e067b074706c507e9079e078e07c707c206ef0798075b083e07ba08ee07ec078408830762072d0858077c07d5079a084e083707a206db0868089d06b6071e0836088c082b0762081e08df0729074907ae0834064c083f075f079508e9082f09d107bd076708bc07a507b308bc08af0672086d07af06e3083f08850793087c0844085f0829072507b5089507b6081307f40902079207f1076f08a7070f08160761083809cd0899083006d008a8089a078b077b05fc093b090b087207f0078607d408a208ae06fc07c70752086107da06810881072a080f09740768081a0832088006c4081e07f8078f07ec080408e7062208a007ea073b07b1094006d208250912082206d10897075d06dc092b089e07240820080508be08de082008ce073407fe080a087a074a082f08de07520864084e091d08800921079807530813081808e209690887086b07c20752086207ae089008400994084708c4085d079b075e07ee085e073d07cb0898082308d208d308e508ea078506c007aa076407f807e407510820080608ba072908c90847077207f7080e07b20788082f089a07e20814082c090f06d407a007c3080708f007730863063406be082d066a0839077b07300924075c08e507ca08b808c2077408d909540827087408c60822078907c307a407d6079908d1085506b407ce07dc07f708a4089b089c07ec07be075308a107780855079b0834069a06a2085d07740875079c074707b2088907be08fb073507d108d40813078a0805091307e50993076f095708fd08b10790073609f60805077a0890078e088b07c906e9098407c707b007bd086806d5083c08c1072007c9083e07f707c1083e070f07600874078807c107c107970839085f078207c0080606ff082f0817076707520873084106ec0834086206e4097c089d06f0080d079a0734070b2d57,
  0x82c07810877075d08880848074907d2089d0718093f079308a6074f07a308d808700811081c0810088a083f098307b807a907af099a07e70743086c087207fb07c008a4090d07ba08660731074f06d307db0806092b07f7083b07bf07f90834091b075a079007cd087b079108030903097808df08cd077609c1080d082408540789093e084006e9082307c3089608ad076f080e077707ee07dd081f070906ee06cd08a208fc07b30807073106a006ea06d5077007de07f4084f0838082d076007dd081b07a20872070d085108bd083e07e5089607f9074307c107a9073b0709075b07d8078a092506fb06820777077b08fc07cc063508840894084008a907b5079f073c088b080a086e06ce0894073208f3078f075b07760883084e06bd086007b4079207d407c708410898078a084c0912067a080d08a107750902094c067707c2085007fc074c076d089907be082c0861085807900794094a087308c706aa0822078c070906e5087d07420898085c07cb075d086107d30845083806ec095008680805077e088f099a077406aa074908660826086d083e07e40873061f081f08a2073707ef08980849088b08b206ef06fb08e8089107af08f508ea0874074e09660849081c07f7075d08a508950935087a07c208c2076d06c40805072d085008590892070408e30878085c08fe083a08a2072807ac08e80829084b07de07b0079b07680867074608c50878077208cb07c107bf072c08a309960803083907e507ab088b09010847087c0784082407b5069e080106e6087c080206d50742081508f50778077006ee07920937084c0822079207c0081e08dd0863072b0826089807a30749075e07cf084d07f1081308370892072f07a407cf072808a6076808e307bc0883072f075907e3087e070708f607b0073d087909680910083a07dc08bd0903075f078e07fa07eb0682075007b807f30819088107df06ee09180852083808740886076908f2070408b208ba07fc095f09fc098307b707fb089206d5089009370855077607b207af0710097d086b07bd07d106f60857071206cc081506a907900836081d09eb084e088208860763076307cb081109e9060f06d00a23075906d908290932077c07f5082b07e107c5098907e008000789083b076c07ca087705cd07b7075206ef062b079907b807e4095007c1076e075b0819084408782d60,
  0x7d3089707c906e606f7082407ee092708a7085a086608e4086008f10884088607b30758081d0751082c085807c3078c07aa082907d408d3081907f007d008bd07c007a9082207e80774080907520882079b08b809340891076307b108b6088b07d6078a09c9088206b8076407d4084808060763080c08d80766087e07fb086b081c087609c408a6093e078c08f307170834070f083a084a082506f3078907cf077e07d508d108d9079b09bc087b07d508a1081006d20591076407ce09790797090a082508a70764083e0790078206ce087a06e7079707c707f6068e07d6077b07e3072709da0755088a08420838082907c5087d0827089207cc076808ac088208800835090c0879087a072c087b0770077c080708a707b2071c091b080c086f07750737085c07e308ba088b06f7085708ca0857082608a207d3086a071b07e508e506fe07ba0713082607a30761076e07a608a807fe07d207ca06b2091f08f108e3094a0869080c08a1085e0871086e09250721081d06d4080f092708b7078708db0929063d078d07ba094c084508c1077407f50812070d0788080c081a08f1080f076f093907c4094a0772081f0912085a07e6089608a6089e091807bc08a2065b0913085e07120885076c083407b008250793079208df071707c4095b07d90a03083506ff08e108e6080408ec07ea08810958081e0982076908e2070a08700887077e091b084e076207720796088507d00765084707f707f3090c06e407e607f108fc077a06c10864086c094e06f307d20769087c07ee079208680887086c093c0804086d07fd075607f1084307c006f70802073207260896077f096c0783077607ef084a083206ac07b609ac066507a6088f07a9088e07e3076d0813078c069d083e07b807cd0811081808ad0969097f07fe0756082707f307ba07f5080b0837077b07dd074207aa089c06f90806080b06b70906064f092d06c20730079307d5078e070f08a20854082608a307f7072009a607b108b5099b077407290755087d081607a607090898079a07d107be08f907ba06b8084f07e908f6082208cf06a208170883075507a008700721070e08210812077007ad06d3082d080e0724070408df076707a8086f08370783077407dc08a607ba0749080f07be08b8074209390895093307da083407a908ff07ec08960897084d07b808bb089c2d18,
  0x81507ed081a084d07f7085c064a070c0761072e05df0738079209c60753086807e406d6075d0750093908a80853079e07a706fe083207d9087008e108910870083207d60819080108fe069f071c070908a90755089e05e008880825085a080a071d08610760074408340882094008b6075b0841066b08c107fb072b07d5089007ef07ae073b08e8084508fc0839077507d4085e0772090807ff0787088807ed086b078b083b0741079b06d6082607fb083b075d085f09b108670905080908bd09af081907c908af07c6079107f00731078a08a807630675090307f50824082107c7090907ba07090788074d06e908280869097e07d7081407f2079207a6080408cf076c06e308d406ac087606dd077906b708a4073a08ad08c9073707670845077507e3086a0730080e08e807fb06e908a9082508e208b10783089f081e081908a3086e07e607cd08df07d707f707ab08e0085806d7074b07df05fd080b06e90837083507d6084d075708b3084b07e90956071e087406f707c707040724090c06c207b006e3080508ae084608f708ae084d085f08b807ca07b0079a0937075507e4092e08b507b30826061708b9065707390776083507cf077e08210767073b094007f708340800083d071607f80839068607c00822070f08cc084808260868084808c0085a06b8082708e406e2083607f0084b081b07c507c9089f08ab06c6072d0723080507d307f308be084b079007d8076808720855067307e70863089f07d2089408e007da08df07dc0889088f08cc079807ac084a0881071a07ed0802085406a9082f092b07570882084108f907c408c1086307560801088708ca07dd0736084008aa0875082806ad085c0989083d0760077109170821077907b607630960072108f806c3075a070f08f00883084d083b0837070f0744086007a907f00930082b086707be088c0860060707d4077a08ac099307c00817086808f405f8087307c807fc07b406ff080c0920087b075a087c06de0789084508380679073c0836082d073407ec087d08f4076608ff07130804091c0726071007cf07a008e908cb07ac0800073b079907f8085906cc083b081b079808c30891075008d40867081a054f098608bf06ef0715074807e607a50798074e082d07bf086707a20855087a07c1064d092e073b08180842083907d9093107ee07f908382d31,
  0x7f108d907dc081b089f06e5084408b506d7080f0701094507d4070308bd08470826066908f007e0084608ef08b6071c0711079007e208d107ff07bf0931086408530846085207c707ad084409a1081307af073106db06e307b7070c081407eb087c0849087e08200789096006a00739078b076908af091e074d0833077607a7084806c50961072e086a07e708cc07930710091d085806cf084c081a07cd08530774075e08af08de06a208cb087708d8063b080406ad08e6081a08200874084e07d70852088908830771082c07ff096e078207f607b5076d078707d3066a07bf06e0081b089606ec081e071e090a073208680834070007f008e2087b088c077406ba0888077608180821090e08e406d408ea0851075d07d307e8079b05f50747071508b4088908ca06a9088007d1080f07dd08a90768078f08510662085507e50888079807de08ad072007f7080f095a073f0878090f06a60782083007990809081908cb0863079d0749078d086807cb0715085a08ca092e07bd08430756082307ad075c07f507fa080407a108a607bb08d907c30755086f074c07fe088408a009240959087f093a09290a23085d07ce05d207f906d3076c069e0876083108c006e60717095b074a0824078f078a08ed0816081d06b8092507df08c2086907ec071007ac068c089308ff082107c407ba087908620779072c081008b9088408bc07c107e507f207d40691080d078c07e8073906c6072d09620797083d07bb088d085c0808089e07d407b60817074206f907ac08ef073907c107f1082208c0082007ad07e7071b07da064207cc0959084706f4079509c3083b08740823092008f3087807dd084a085f088607b0089e087407f506c508e207f60770070a07c7072409bf0744073807ef07ad0586071d06d40746077a07b0080a0771082905e0089108b206d2096407cf076f07f508d9079f06b408c50781083507d208360859071e07df07d70877075a08840822085b08a4081206d608700824069f082d08c209620936097707df08b2093706fd0989078e084d085008c00929084a08de077307fc0711072c07be07e807fd083507f8070607c7082508db0738088f07cd096b07cd08fb09390874074b07c106d807bb080707eb082308d209ba07660895086c081b0938084407df08450845095d07d50899092c07d907c208292d23,
  0x8190748083d072e081d08b707bd08fc0802083c07f6094b0925087c08460855077b08f9082f07e0079607cc0892074f08d20819088907f90678084208b7086a072608fd07e506c50843086d08b408ef072a06b508a0073609aa07a1084e07c606bf07ab08e50668070108a308b907ea08ff09a50845077c06a707bb084b06eb073a05ff080407e106f40601074508c608e0090b0920080a083e0755074e0844082308ff08f7089a07c907af0783081f078d071108bb07d6070b0828087408cb08d507bd06190886072308d808c60776080b06b806a506cf076607b107b7075507b00765092e079b0805078d085308bc0796074e06aa08d10808087d07770831093c094d08a208a40853070807b0075007f7073a0883086708c407af0851080d077907be07ec07cd08fe0781075b080b08250718081c08ca08d8069e082b081106d8084107cd074c07ed08310845077a080408ad092d07f00834083d07780897085d0878089b070a082c089b07d10921082f088308e307e007d3080e07d50768080c07af06fd079a083007a107fb08790744082406f607980819080b080a090d0871077206f1074907be062908ad06aa0725072f083307e708b708af07b70679082e08430897080406a1068d077b065f0798073308d706fb06ab07bf077f08ce08e8068208d50666092f088d0759090c07f9081b081a088506ea07c0087707d908d2081d081c07f0089b069f06a5079b081608cc07c106f108af08500870070607b60783076508910775076509af09a2088f0920080b0945070407250845075a091e07cb07f007e2071b08aa09400708085d08e4070f09790917083b07ec08a7081a0888079a0710096c080308c9076a07fb06bd08a808c5080307f607a70689082308a10892081307d7079a07d4088f07b407f008df075d092206bd081a095d07b40691084808d807c50800085808a808d8091e07ce07a5086106c507cb087c08210757081b08f6079d083108b00778090f0750077d06c2081c086907a407f00818097307bc0889076d0807083a086b08fa084c064207a107da08d707ef07df072a086c086108b507a7086b07e0073707fe07bc08a3066d09b20781086c07a00728078906d707e2077f08a907b9086f067e06c206c0075d08ab079b07ca07e20788097307e107a7077e07550741077a070d083708f62d5a,
  0x8540802085b07db08fa0793077d074007e408530898081907bf0761084908660759059f092309450834077a07e0095808f808190970079f0906092907a907f5088c07a50892070907e608270807081e080d08b808a107a5074707d2087007ca089407e9081907b9091308b008aa07d0097d072707c808b50948093c0733083807dd080a078c073c07ed07b307b40812089807b907d708a407bd08a808a1088c08200898072d08fc09fe0866082f083007d00796080a089d0938070b076e07b20864078207db0712081c087d0826087608e808d60853086e07e80821073f0940077307eb06fb07c107bc08d40787084b08f8079008a3084e082c07d9094607f0086408b6073d07c305f407cb0725085907dd07db0753077506ac06f407a6078d088d08c3071d07a7084608c108f109a4089d07a206b0079b085307fa0834080f090c0765065b084106dc083f07e507f3088607e208fc0781082d07df07f60828076106ff07f6073e07d2086e086208bb07fd069507a30743071b09d008c407db068507e907340870080508100973085b099507e708540919088707b306a5063d07d807ca07d4074d08d908d4087a07190704076e082707d707de078b075208c808b206b7081106f40823075e08020a0f06a707fd081009a7075008a9082b08c907e506ea078406fd08a6077b08470749083206810889090108c107c208cd08a80930072809ab07fb08df07ec087808d60793069a079207910714080c06eb066907c307e00876074408ca074407be08d9076906e3088a077708d5077d077507a0083607f807ee058607780880071406d8080c08a407a508fe07b3076308af076806380860081e088b06fd07800803085d096e07ef07c608be078e085b07ab07ad080b0876080107f607a30803083407bc084b07f408c6082707bf090206ab081f096807d007b20911082e077d075f086307e1077607cc08eb07f30738066a081b08aa092907110918075407b8081d090a07b309a8073b084107e2077107f007c2084006b806bf07b607b10849076406f5078a0808083d0745086808f3066a0730087907c40837084108c607ff06d807c307b108dd0821076b08cc087606cd07e708ea07f9091506e30772084507a106f7077908af08ab08cb066b077507660778086b072e093f07d908dc0826085a06ec0707087a2d51,
  0x94a0830092e078107350739082a080c075607ae08c906fe08680885084b06a107de07e1071507580804090f088f087d08380771077e085908980793086107a1080a07f90965078a084807f2082d0746079d082b0800078707d708670874075507cd07e4077506300704083f06b5076c0858069709ce07c8074e07de0765088507e90852098b08b808c1089e0887089508be076107b608800855087308590892072b0829089a073c07d90893083c07fd080e0752080b08a608fe088b081c0751088c080808f808b407b9089b0808098c06f807b608ce079a07500988076206ef078a07f907d2095207d30881072a0907084707bb0906078f080507b808ba0815078d06b60896072d073409080927072a08340850096007c30965075c0795083e07bd0896095c0908068705da07da083206be0932083f0682073e070906cd082307db07ba088c074e08130858081007b007c5086d0891077e08a508d608c5078507e807e60782080507cc07ad097708dc07ce07c5080c07d4084e07e9060a06f007c4082e096f076b07200878073b084007f107d60820090f084a080007a009aa082b074e08e008fd06ee08ac0832081b07d6085d080a073e081807dc090c07a9081b078b06ff079a07b007bb072f07ad08850805075b0865082908b907b4089708df07880964084f077a07fb071907680871092e06be06a3097507c407800877086e0851077407a3079606d0086708a608d507e3072a089907fb08a607d207ad08b908c907dc083c06ef07fc0821077b0634081b07a407a8089708b8081106df0819083e07e30874088406dc0820079f0992075207d408210824085c06ed090507b607b4087e07fa07df07da079e084706f8087307800712088a083407d0082008c4085c0896091108c707f507b90782062e07690819074b083d08090985096306fb098508a60837095706ec07b007b608b806b207ce07a007be073d078208ef08ea087307f00873081707b607ee083908e308830729072506b4077d081c0acf08bd07e2083609aa0870077c083808c208fd0765073308c907b207c209b7083b084d079707e507c1087c08e707f008b6079d085d06f508b308cd084706f707a80873077c08b608d6091a07b5094806f008cc06a80760078208c5084d084f07d70734068a0913088607c5089d07d5099e08612d29,
  0x8ad09f507920837074b08cb08b807ef080d07aa07d6083e08fc0771083d0753085e08540809086408ad079d090f095307b306a7074f07f0095509970852083207940805084207eb079f0944074507b609630845088f08e707c907ad088f0777073607f508b807030763089107ca07c50711087c06ae079206fd07f5085c080407b0075008c808a506cf076007b9090007eb086707860965078c086508e308bf085409cd07f407b0084c06e708870846069c08b5071e080c092307570854087e08d307e9098e07ec076407e4083808e10844077d067407a0091e079c0799079607a30742077c0812072d07ac08ae08b00844072b074106b60830075106f10810079b0882068d091b08b207c007e9078807fc0810079005d7076e0793075c0752080c0811075c0798074707cb083406c206710801082707f4091f07dd0949081e08db0826079206a20831079c06f407480800086d0759073b07fd074d0802062107dd0756078c078f098809170731082107db07ce084306db07ba0915097e06e607740a1007ae08ce07c807d00982075c0698074d0a2307da06eb07eb07fc0601076307b2069e083a08b6090a070907ef08ce09340869074b06d407a808cb072f086006c5077a08e207ef07750786078508d106f607c307c007f507a008a8091a094a07760827074107bf060407f907d508ec08bf081c09320933070608e5081808a7082b082108740746063f07d809050897072a090c0873078f072c084c079c07eb08bb082007ea071a071206ce082e07bb08bf087b091a077b095407100780074b08b4088206d1088f08840844077707bc084007fe06bc078307fc06eb081107b507ed070c07db078a07d907fe071a0787080d088e07d608e607aa092307ee07480841089a083109820704095107f00942075d086607fe07ed07ab075b080b08ec095808360876092409cb083907e3084b086a086b08da075e08e50771089407bd080106da08ba082a08fa079807fd07cf081507dd06bf09c40792076a079a0646082f079f08bb0720081d06f908a208b107e3089c06b1080c06ec072007fa083d0807086906ad081c073007df07d7092107c007b306ca07b6081d07a3089a07e007b8080b07ed0827082808e107b208670858074708eb07800841079806df089c0880076c0889088607fd07ea08b22d3d,
  0x704062107cb079f077d08740872073606b3088707590863071c08a807c907cc07c908e107720802088507ce094b07cb07c5085606a90710075307d4080b08f50859079a0730082207f108cf0878080a08b207b2088a082407a309fe07c007a907f107da07f907dc07f609a90720092d07e1075c08ab083708a3092a084c0760090207fb076508f60908080a06f907bd0822080a08b8073a0864088107cc07e7078608ca06960814081708be078e084f07a5076e06e2086b073e07de087c0881071b078806e90768084f082307ef0894086707bb07db07fa07f607fa072f07e8092a07d6094a085d087807600759087107b0078f0795088d081707c707800692093c072d08550721083008b20731078f0807083c076807f008ab07cc085308140993076607bc08fe096c073d06a608ac07c507ed06fd073509030866080f083c084b06e3091f084d08510812092408d20843073e0768078407990834094e0807087d07b407df088608bb0880074307ff08c208490798076b09d207af089f07e808f1070c07860818078c07a6088b079e07dc073f07e90774083608c307f208e208d208590801083307c5067f08060833092a06c10946073a065a07be077607a607c208df082f07850759079608fe085c096907da08f007a306d608640722098507f40715082b090a091007c4074d07f7074007ba0830077f07c6086b08ad06ff076808180976072a086308b307ca076f073e0772078c07a508420776084906d7078506b607fb08d30782086307ca07f5084c072507cf087e082e086b072c084e06e307ac08d009080890077107df078d0673089107d80876089907990865087d08e208dc07fe076a07d1075e070d07d9075506f6088107ff0948083a071807d907d0072408d7073b0775088f06cf08ac077a083507b107790829088e06e907de082806d9087608ce0772079e099607fa094c085f07f008de09c3070108ba07520881073b089f0925092d07a90678078307a3078f0891080208120841080e06ef070f07f706e806e0070f081f08530847077407b6084d06bc08da072a083e08da08310733094007fb083907bd07c5079707bd078d0716098208a50949077b09da08e4075b08a007db07c308bf07e707ff06e4079207eb08b406e80756077f0771079f084d0978075308b808ac07b22d35,
  0x84907f9081e090908ea08a3082d07ef0984081007bf0909071c07ae0818069a084308da079008eb084a07d40768074508cd081d084e0722065506e408410936068f082c0814079b07df07cd086d08d3091008bd072108a3077b07a208ee092507a6073e07450836071b07fc072b07f9086207870835082a082d076b077607fb075906c107380725086608d008c207e7087c08cc090a07e306e40912080307d308260755073b07e306d8085b077b075608ee072e07170875090e0763088e084307350780076b07e507d907fc07f2084e07fe076507d2071b0902097e08d907a9074708fa0814086d076308ff081708e907c8084d073a06e00834085f08c607f5079f076906b108190632097f07ff068d0787076d08af084f075b07be079407730910079d0890080c08d8074a060a0816089f077c082b07c507a007b1086207e10738080b085b06f60818088f080b09db07d008f406e307bb08a8097706cc07b706ea087b07bd070808630843079607c507fb07ee07b6080106bf07ed082e0840077c08e508eb082c06ab085d06da082908ef0770080d09bc0855066a075608c408f307d0086708e5081907e9080a086507c30837082407f0085d07a3083d084808e907db07e807f9075407d1084d07b507d307c70806087e07b907fe08bc079907f90803086e0672095707140861075f0802082407bc088e08040764085807ce077e078507f808c708d007cf088207970829090207a307e108bd076f07a307c5075007bb06590762073a077f0726075007ea079707b808c806bb0826071c08f70a19089507f707bd0735080708e1079007490875084706ff07db0686086e084a07ee0879078806ca08ab08740971072d07e008440938075f072308c508000852089a0739078b08fe074c091b082108ec07a406c008ba09d2088b07cb08a2097a07f4080206cd086c07cd08e3085b0943086008e70757083207680916070d0872075d079806fb083508250762086207d307f1080f0708081b07db0854077e06790736072407e907f507f108570963086a083a08c007e409060904080706c8086008e00729079e069c092e090d07a0071007cc084b0748074708cd07fe080409400778074c091e079a07e8085f086508af07a507ee0776084e085a0807089a074a07d70768089b07b5079008712d4c,
  0x6f808f80817087b06be086508d0073d073a0867084a06b208180792072308bd078008ed08b609640873090a0775078a06d4087308b6071208e2083b07b3073707be07ec07e907af0750081208810834087608b1077408fd08c307330791077809c6086a0788084f08720706096a073e07d608e4081107c80866080d085908af078f08f807ff0a2408aa085207b6093c082c07f907cf08f306c6085108390648092d08d007f907e807dc08ef07d7075b079408700831085d0897088c07630675077f0771080f08110811091f084f0724088b083b08de083907ea07700833073e099307bc077408cf091f071a0809088006e307a5072008a907780860085a07730799087a06e107ae08db06dc07f9083c08830803086e06ff07ee08f2064a07e2073a075d082408c207a8088707b4078d0785066a0856092507530913080906c409b007b20936080d084c07d1091a07db084d080608470799076406a00867081b06e407ff06f906ab0818084c079907a308b706e307d7077e06bc06e107dc07440885083207f4087407cb070508a5081a090b08a408870863094107db0655084406ed079b08db086e07b207d6070f07520914089a087207bf080208380746082007a7078007d8077b080207630815074e0842089109020843070c087b0805071f08dc089407d808d307f1085a0a08084207fc079c07c507710813092907dc08a4083907fd087d07730839082b077807730858085f080a08d10a1e07c2066b07d707eb08d507f3075e07c1070808cd081908d5077f07d9087708b3083707ae07a4083d07f608d7073a08f0093107e7078a07bd08ab0762080107e20832069106d80819081908380860087f087e06d407d2081c07d8080f08af0762084906b407ba077e0652071c084607870803082c083507ef081b0797082b071d060b07db06ff095708d307650802078d08c5085a07e107a2087b0833058b076b07f4086207b7073f086d087207d3083c075d08fb07f009140702078808f00867086207b1082a0825088308ca08c608e208460918078c06f9087d07a807cb093a082e0855082d085b0956093909fd07400851079209390817087107fb08b80753073208bd090407b308710796085b088607c8082b07a307e4083b0823060b082b090a07f0073308b707b507db075a090b2d4b,
  0xa2a084a07820830090a078206bf062007f10832085307ea07bc082607700803088907ea068307650790079d0a1007e2082a092408d107c306f9076d073507c307fc081508ba076a0693070b07b307140752089b08f207f8079406a107cc08620907071c07e606fd08110834084f086b07b3087a078206ad08bd081d06ec09240892080106c507ea086a07360826083d087f07ce076c075d0808092f07bd087c0a180871086608530742075f0836070b07f408a4081708b008ba080c079a07d609ae07ad08a7083205580739070309720832081d085a08b30818084e0773088f06c60793082f081707ea06ff07fe083c063f080c078e08a4082708b806d1080608a4078d08470870076b07d207ef081707230847088c0755072e089607d908bd083e07a908eb081f09090844091706ec08d7081a0823085a08040817087d07df0754093d07dc05a40932073f0832084d078607d0079306ef074007b60920077c0840067e07d108b607000704075d07760746098d0666095508ab078f0680071d096d07d4078308fa092b08db05ec07cf0783091608bb0820082e07e607a407e5086b07eb07720882077e0842094f08b9093c083f07f207ae07f907fb06b806e408710a1f07c707e7086d06a608bb0933075f0831094c06970810070308ab087a080308b3079c07c3080608b6085d06ba08ba07f908d1083106e9098606f306a90867083d075207d4088908db075d06ae091a07f90772082e087d087609150753081508ac079c07c407b907bc076707b106fb07b20784094d073f089e09b9070a081208c207d0096407b107fc08fb07e1082108f5070f075207de091f086e07a50874075708a908bf0822088808be0869088d0888099e077f07a6087507ef07d307f706dc083b08a807a6086707c3084206ae07e1076a07de0711084f084b079c07a2077306aa067e07c907dd081c072308d6070e0778089d084307f307ac078b089707d108580784077808a909bd07830722080008c8070a08f208aa087c0893079d0764085505ce077c06d20706082a082d08cc075007eb074606ee07d906e10740081f0831070b07be08d40836074a082f094f074b09e008ef069708e608e707e2090e079a08b9089206d707d3072f07b1071a07c6093707e60728085406da07210804090f07cf2d2d,
  0x7c6096e07350755079f064b07d0080007980906082a07e1082b0842077b0742085c085b089c09020936084a08de066b07fb085608b2082f07bb076108310898083708d307fb073908a10840085a07ed07be083f0840085b08b508b507d807c608d606fa07af08d3092e08420834077e08b6074107ce08f7083107ea07f708de06ff08d6080707fc07e907a307ad083106980867079a0720074c07f706d5072309b209c908b507b406cc072a084d0800073707a307a007730760082707fb077808e608ac0771082b07f8082408b50773090c07ad082c08d40895067a0803079c0841078008a70796075c06b2095e085e06990759077b09320803065d0717077e06b108090843079807e50879076c085d072608fc07ba077b067908aa07550936085f085808aa086708dc085a07110867084907bd07fc07e70720066e075b07f2094e08be07d608cb07a0093a07df07f307ca0849092607fa0739080008ee093f0720088607e407fe078e06b0076406bd082007d00897079a0757084e07be0759070e07fc07a40852074b078707ef080d079e074907d006c607be083f0722081908c8081c0895077b0863084a083b08a708d0087706d108e008ff082007d608d5075408b90926077806e908ac095c07ff082b092e07bb0876079108dd074e064c084a070a085508ac07d108ba0890079507f1078907df07f7070f08700856075b07aa081907eb088507f2087f09c307c908920795078508e70965082406f507420706097f07b80857086608020854089608840a6a071f079308ad086d089a07ee072408690869086507e50799078b078b087e088507800733087306d508460797084308d307a1071f080c097e07710720084b081d088707da083c08cc085007d2088b0869084c06a90829075f07b207f4073408120725087b086207c907d8075c0921073907d7091006c50948082b089906cf07f208dd09d40762081e072d077607f509240846084508640854080b07bb08ba093308b409d5082306e807870699077407c90874080408d808840a310956084f07e0074807a4088008d2085f0863070f086f07e307ac07b1079207ac07b407e4086808c0084006f6093a08440713083107260747092b0832077308b8082f07840785073e0837080a0966088308d807fb0746083a2d56,
  0x7e808f407c8084506e90706085806fe093507f8089408050907082a08b307a907d90958086b06da07d9082e07c707c407860714083808c408b207be08240827078008ff07d1086107f2089e082f08650735087107d006450890083a0708082107170809075307ba085307c40902071b07f6092e07530891071a087a07ed089b08b7082107ec093507710887076b087f069e07c3076108d00883075e07ca08970806088a07dc07ea07820825072d07ef068008f6081e0a2c08bb08960883099307f508690829074508aa07490833075c080f07b906eb066c082d07db08250850076e0966081f083f072a06d3076907490917086f077b062d07f608280803060d0857073e08e3074f076707df084e080d075d083406cd089207a6082f085d07e5081a075108c6088c07360842076d075907dd082e07fc0839083107be096107e40799072407c3080407ae08b2085b074a0883080d082907c7087607df064d057507b30925078e0751085a075608f1093b07a708e6090e0666088c07d507a00856071307d7083f080e080e088c08a5082b07dd079606c607ba06e4080d07e6079507f2088407ff06f607ab084b07fa082f07ff08820841071708590887078608280a2407e70895091c0807086e083c0824068d08e0091d08fd086206a00758079706f708e708140785079b08510765081a067d08be07410866078f088007c3067d06eb071e075907750734078b07b1082308a1071808320868081206f90935076d082207bf08780885084a07f908aa0859080c084808a207d00829079006a8081607570784083908a208ef089507ce085c07f9089c0885096007dc092e08060855083c0796081108a5081e07b00936089808380828088c0742079b07dc074a07fd08c607fc07ae0927082008460928080c0906088a08140783081706ae07d10816075b07dd0838087806fd08b1088008d907ae084b091a079e08380995092c079106740792086407f3076c083c09330a4f07ff070e082e089f0831082c0842076f087d077c07c307380886085007b6074106d40802083f084c099407cc0756083a07d3080d0780076b082607fa07710853079308ae086607b507190797097708c806a907470811091207ad07a3096307cc09160853076f07da083b082c0877094c07d9070b2d03,
  0x7ef07ae0884071c080a07d0078b08090833088407a20894091f08200861089707df087a09b9078d07400894077d07bc08660700073007d8086608ff074b0780071508730850073507a2078807ee08810807077b074b079e0867095908060809080707f506e9078f0767070707e3082a09060855073708bb0939089f079908c206d108de09ae0a0c093b08d40822092a080f082906f6085e0835087b08aa07bc0787076f06f707dc07b509190839083d07a4077f07ac085b080a06b3084d07a10834069406fc06cb07bf08c5091a086e071507f708240866080f074e080d08f708a908f8078e084a070b0860083c084c082c08790771085a07f008e6074d077807b807fc08250813066e08e5081c0680070d099008440813069208e70799089e078b080208000878075907a207a606d907a5074c084c07a3090308330795091e09ea08680868083e0809079a090b07d608d00799082d07ac082807fa078709060862072907bc08820703086607ec07000838067206f30877091207c20981083108f5085608ba086d08a30891072d078e073407dc07fc06f6084f086f0832081c07de083e0884071708a6074b090107a2088c07cd0756090408be0844089607e508b607be0843079508160735091a0815090307b3082008f5097407a508480780086708a407bc087d077b08480875093e07730932086c091f08750842081908a0071f07cb07b0075207be084e08b50791078a08be08f708d7080f074f08b6081d07e507fd07c107ef077607c208220707084b08460640084f073a07d90841085808f2080c082308820840084c07b107db097706a20899086808bf07800827089707f30860084b07fb0803078d07a50816066f08f608d606ce08c0081b076f085007f10840099607af07b807e5077a07a108cc0899082f07ec075a07ca08bc0772080e08d8086907ac07aa081506c6077f07ff06d207aa07cc080407c006e307eb066e07c30836075d07fc0854088f0826083607e108dd0884086b07d5079d079007c00787090008f908e607e1087c0730089f07d007a307b508ba0765089b081b0901090607a5091a07a407ce06fd091607b4070f08000982080d095907d5082708a908e5068e0817081b07a9087e07ed07d508da082c06e2083e090c075406f108522d41,
  0x70907bd086707a80816079b0773082909020a2e084e082a07af0864086806c30850085e07fa077e078908050800074209790939076f07f2080d072c075107ff08d50927078e076f083007b3075105b406fa07d1099907d3064c0802097b0835094307ec069406cc088506d00982078308f106a807a307a80873075d09cb075208690879079507d3083607d408ab08920782084b078e077d096006ee092b08b9081e097a0786080708ea07d2090b0809097f07e10943084f0884085508ac088508db07dd070b0870088c088d078308a607fe0795083406b1079e08830841085f08ca07e3082408d307f107cb06a1088f07fe078f0962089808b4086508400815085c0788093707910841072a0766081807db071c076b077b085808e208c507ce07ed05f9078a083c06120766070f08f708a4066c069b09a106b7089c07c5085b0840077f08c4074f0953075a071508d90733085907e6084c08f407500833076b08fd07b809510827074b092907fb08810899093c0983081f087b0759079008e308520859085607be064907e407c107fd06650702072307b70799092b0832077d08c308040815083d089907ad07e908d0070d070608b0077207cf080707da06b507510895081a0927075408d0078c07aa0831078a07290738076c07270764074a06f809020814093e08440790083b087507bd07a008b5075807d80830078708ab0871076d0874084e07a80767079107bc083e086d07dd08cc08fb06cb07ed07ab08e307b6065008dd085209dc0903066e071c07e2085c08ae07ef07f006f70797087a08650880091e0809079106af083109f80789087408890958076407c0074d07f006ea081d07e407ab07c706c907be07f90810081c0710080509ad0836078907aa092b07ac082b087e08b507c7083e077e0816074b08fc084e0a4f082c0757087e080008a7081a0825076f085d089b079a0749070908f406b109220766080b098508a2097b071e090c076e080f07f306d80871089e074007c707d907150933071a082406bc074507d4074a08d50780081907e807fe076008e5084708fe08bf06f308e808ff0729072008dd07c4087f091f07eb08d3084f081108a108cf080507f306b8087907e007ee069c086c08a6077b088608a7077d095d076d06de079a2d1b,
  0x87008d6085006f6070106cc0898070a0637079e0838091806ad07eb085a07a508110895094507df07f3093607f1079508390888082308c208260966075e076d07fc069806b8074108630920075607ba08e2077d076907aa07f5075f08aa08f80838090a0853073a07d707cf07ef07b008af07b4078908f6086b08dd089308080812076c09e407770843073a07dc086f07eb0a2b06e4073107270825090b072e084207e1072f07a70861081a073f0785091b080e0756069e082e07b708f7096e089c062c08d109610757086d081c07a3079807c509770894098507cc078d0877080b0898083d0855079c075f06ad07b0078b07d1081008850715076b086609a0077f081806f00965078b075c081108d408370898081909d70911086c085508a2076b087706bd086c080807ae07e906d007e6074a0746094a08a90926072d06d4091108910740071307790864087107cf089a086907d507d5081808b007d40715071408060877078b09c3076c07ea0837076009400877083206ee098a09e007500876072e07ea0848062d086307dc076d094a082b0887082b0696086208130849090506b90870078007df071f073009940820086c0714086f06bc07a60735088e078e08d307fe071e086307b9082c07ab07d10701083007f208be089407cb08300813075b088107fc087e08500909086d085e081d091c0734097f083708d108ad0877074d08ca07e5092a07ef07bc07ca084a094c07c907d5076d085208b308080905093807fd07a906d5081b07c707b40788095c085308a606d5098c080b089d08070803086607f20759077f075506680719079b0845088d07e909160701084208d4074807d3086307b4079c082806f4070208620858085307f2077c07b5083306e2079a07d2079607e4097a09b20704073308d1085907850854073408d0090108b8079b07c107be07320780084907df074e065b0703087306ef072106aa06e4096308890777074a08ac087e08a0089106b5085008ae070808d5093e085608400822086c0737088d07cb077906eb07f707870910083d07b205fe08d40835082408bb087509f808db086b083506dd0745077b0925072d08a7076a089e0710094f08d80808077907d808ab06cc081a081407b7085507b8067e07e008a608a82d05,
  0x9fd083a076f07670851086408dc084706f207cc0956088f07640883085508510900087008ca069b070e07210800074508c0086506cc079007ca081507c8070a08d70782077e08690774074407a6079007bd07ea092f08c708b6076b086b07d907c508c00807082e07ad07f709a8087708a7086b095e088607cf089308e60874083c07d107f307a907d207860728094807850771072e0744088d08ea073508110852088109520798089e07d50698081a08a5071607de094208080721076c079507ee0753071c08010800089c08390764081c08d309a1081a087a081d0834074a08910845074907ef0915084807ba0949096c0827086a075208ed07f40863080d07ab08dd0767079b07e006c3083b0931090806940787090f06f6073c072a09170932077a087c087d0784077a06750684083805840647091f074d08120777073907e7078c08de077507b90795078c084b079206b20955079408d80851083406f0093d07eb08000766077709d2075308d008c807fc0862073f08db08460879078106fa06df08dd07ed07e207f1092107d3080c0675075507d109210853066f076107be08a80750088307170827082306da08b407700796077e078908120872074107f807a807a5085707aa07d9076a074907fd086807f6083c081d06f10771079a07e507d5087007de07b607ff0918077506f906e60878077007c807ba06f406580831087e07b90764080b073e086907dc087f07eb0745068a0782079d06de07fa075b078d071007e107fd07ff07de078606ab074a078907e7083008c2081407af07d909f4077107df074b07e9074408f109380863082308d2076406eb08a708d2093e068707d607ca07720709080907ca08f2085e0906072e085b07d4072808f907d9093b08810904088a08ec07bc07da0798090b096e07bc07db078e08dc081f08d6087608d0082e077d0810077b07ab073507be07dc0885083c08cc088c08e60913074f08b90775082a080c074207cc075807f708cd08b0086f088e08dd07d6084407ec079807fb06bd092c071e07cf07ff08d4095d06d708ab07aa07cd081a07b107f0081608240812078c089e087706da07fe0789079c077208e80780080b0789080f07660888084306d407d4086407c70947081307bc0754087b2d53,
  0x890075c087407a8084a08dc07a607c909b40805086e07d4091d0961074d06f408c907cb080306e9074907ba0931088006a7080407a10807072b096b0717075707a507b1077207bf07a7087e0741077d070c09bb084f07e508180963079e07c1092a081507350790089a072a08e50718074307bc09490681077f083008c9081507490762079c07dc088807e008d1079f07c5080506d908950965079a0860099f0839074808680861083e06f207e20805076f091a078308e2091f08d407f907be08ed08f1076807d7089b08ae08e007df08d3066406d606ca0836090806f606fe077c079107c807d5082e086207d8079f07cc075808f507d3078906f208b3093c08c6082408070725091907f608a407d7081208b808a9096107a607c008bc07a40753079c0719084507ee07c008490863077f0771090c07e207b60747082a08ec076b071c070f09a907d407cf080b073f082f08e406e808040916075b084a072007e007b907a1080e07ab078707cc088b07fa0869085108c307080825088907de08e50729077008590835089f08af087d082c06aa0801093e082808260820086c07530825089c06710806080a07ae0890077d06bd08300764063f06f306ed0850082707ae07f30838077107d90886083208c70997081c09510880065b06c908a308550774082407ce06a6073a07ef081007fe07f007db086d0784087107e606790839081507d00810081d07f00713074007c7078a073206f20796081407d00896077e096a08c007d7081507d4075c080f063706bd083c09a9072706c90739075207cb0959082d07d8085d07cd079f0924071c07e9087e08ff08c6088706b108ca05ee0861084a07e3087e0865080707c20851084f0898078f087d08d707f507ef07880790089a07510829078108b7079507a4082b084a0890075d081f07a3080007ee07550769081f07fe07f9088107bc078008a6088e08f908850851080906a608ed0809094707ed07ae081d08730952077708e606ac068c07b207e7073e088d0987085c07bd0761077c08f50782088d088e07cf091708e908330725083508280772086508e30850083d0951077508db07dd0812090c092e07780792080c08c00829073f087507a2080607fc093506e8085809010859076f08632d13,
  0x8fb08f806d80706088b09bd07d00809078b08ae0868075e0801090207f607af08ee06bf08f308af092a078a07de073e079b0849085f06ef07c008e4090206fe08cb075e08a1094207a607560766087c094c078f075f08ea06d9084d075a06ba072a07db07ee08ee08b906f808f2096307e707f30829081e0866067a083807ad08aa074008e60743085707fe06a406c4090907c90753091b085207bb06bb06c10926084106b40719074808c00852076507ea082e079e083a07a80848085008330810080e0856098207250848076608fe08e907ef0929097f085407be071906f3079d083e080d081d08a106bb0828090c07c0090408e808ab081f06d608f2087f06f908a9071f07f808ec0983085d06d50806094a078e0921079e0828065e08cd08740a03084b094007b107eb07d70793071f0749085d077208ca082f07d7092d090706fb0743072307fc07e6075e085a093c0803096907fc06dc069608a9068b06c409950803084309a708e90747071608a907d1072406a5078b08fb081a062f07fe07b1079a088a083a073207f9075409a307e60818084807d507b9076f076506d207a20899083108a5095508fe076c0773080a06fe06b80832090a0865081207fd07ef0720074d0841073a0664080a07a507da06d8082c07a406f1075007df06f206f10831086708490807077707a0077306fb075c08af07b006670825075b0881098307f8086d08a30888086f084707fe093f07d606ea087507f407b2074f0864082407f30813086106e507580898091207f1085107b708c008620812085208300a6f07800752082507fe0789082a08c1075808a007d607ba094807f008cd07c9077a07ca07ce07e5087c088b073f0839069d07b0086607bb076b079b087e076507a8087608f6078908480744088907f60720085106b9095806bd0768081e0873076a08510685070f0810089107ac074b087e07e708a9081008c008b80884084c083807a807dc09f4079707d2082b0802083608190733082e087c080607f60726077707890678071f06ef06f607b707a2076709530824072009180837077d07d306db07f4067807500962084c08ce06c1096107e8074b08020832084d084b08c9088f07e107d708750877092d06b9092908d3088d09432d13,
  0x88c083308b606fd06e208c8080a07f008f9072b07c40833076008680837089a07ac08b207a908e308140a12067b08a3093107ee079d088f0904084106ba07c607cc07bf067f07d007f5078307ea08a807d008ce087706fb07480821090d088a086e07fd062a07c007a5080d08f108cf0719095a072b06f70811083e06560749080608ab08880982097f07eb073107c4086d07c5079d09140677073c0742072608fd07b407e307bb081507f5075f063b09f9084b0920085907e10930080e067e082406d00868092d0773083c082708a407fa07c708310808081b091709440771073a072e0651084f0915075f0858080307ce07e7078308df070008e608d6089709b2087e07dd0945072a074208cd07bf08b907f1075808bd08dd088c085107f708b9060807ba075b07f108ab07b607c408a807780842098807e809af0708089108e5079507e6089d08ce07d408cb077c086e07d50748084908060734070008cf079208390733085a07240776087907ac072f07fc07f207f60855070a082b08770784088a08ec06fe083e0817067208420843077f08db07260950090a07cb08210708075907c2079c07f1080206fb07e0087d08c908c9088f095e088e084c09050785072e0811070a095f07e3082a088d0797077b07ce0966081d082c08070905075208c10859077f070d0885078a0997073007f907b408ce087b072f06e007cc075806270830089407e2085a07ff08fe08710963096108410921074207bd0831081307fe076307e2087e09110733076008c7080f085a0845076407f5076f0789080e0761075207d6073408fc06a4086d07ce081306e1089707da09090866084406df07c8079e074108260812076f078607e90884075308db081807e407f5074507c5070f083f07d1077508eb07a608df07e1083d08e707fd073608c2091407ff080106c80884092408a4073307f90753085807e607ee07f006ec0897082307810924077c077b07dc078908f7074e0966080608bd089307c607f208af088007ac08b007fd07c008ce07b6093408b807ea070907250672071b081b07d8080a097e0696089d07be0895088a0849078e08ad07560718089f0a06083407e307dc08b00600083e065f08f0081a0935089408f2070d07cc07752d19,
  0x72007df06a007b7071607750829079706eb082f090108eb099708740770077007ae08da0779092808120881087606dd08ce087707ee08f907180862080f083508f905a7079007cd088e077d072c0702087008bd078a077907ae072e097c09190810088007a2087707400759073008460839089d075c0722083e091e086507a9077606cf090908e907e706f30825087806d208190858091b0867086806920863068908a9081406ab071708fb0799085907b107e8081b088506be08e3087a073f083e07b10788083d081406f106f9078407ef07f207bb0778074707c7066707d907c307280914085608150817089807ab086908e808b50816088706770772079109e20840085707760776078d07d807310715076107b0075408960719083b06ca081e07e606e7086b08bb07e10842088c07dc086e0877076f076e08c408ee07d0083f07b00888078c07ec079f07970882089807fb085608c4083a080207da07bb070509ae069a084d07f8078d081b09840859087107f7074d071d07ff082707a0072d07ba07790727084c08dc0854081807750886086907960881072b073209140868091b0828089f083607cb0891086207d3076108e6070b0812082408fa0792082a0731076606d306c90811083a077e08f007a707fd07f30803076308630881090a087909c6083007f508970698068a071f097b06d7088a073e07ea084706a707b60880076407b107c807ec08ed07ed083907ba0852092b07e407a808730882089b06f3081506ff0809096a07bb091307cb0815074008a90764076c094807c008f207aa094207f3077806e5086e07bf081308be0773088e080408a707950820087107e30856075608d008930714083407130815079a08e906f107f708f106f3083a0800081807100790082d08a809330769094107de077107ba07be085109eb07f8080b07bf077b082807a40747092907fb077008a708010721079708180822083b07f40837070c084508f6086b083907d807af07c2074706dc0828080d081c07660773089c083b075b086d08b906de07e407bd06cc087207c10826082e07dc078606c3082407df0908088207c107b607c007f207d60898081507cd082208fa07770818078b08630904079607db078d081507ad2d48,
  0x7d6084d076407fd062507d7073e069406c2086407b1089a07c4084b099c077d08a707a608c6081f08c007dc0885089a088a073a082f083f079807fd08ec08b106e508a407a906840755080e0853080906e6085407bc07cd08dd07d907e507d707ab079406ec06a60831099a06f708d90838087007920774081b08aa077907fe0912082106fc069e07330829076a080907b4089c079d078c0964080307ae065f08da0807086206c207d808bb072b073007d807ec0786077908600772085b08c307a2082e080008a807750756083707a808300797087f0881081d08a9083b070c0849088107c208dc07e80726077909500780073f08b406c1077608ee086c08ac08df082d08e008710793075e07a508a7074408b807eb06e4091707c0078708f107de088508f1083008360977081008f408da082b0812079d091108550821082408de099907d907500772081f086a070c08940714080f088e081a0850073808ef07760727076a07b80774077a08a708e707da074a083f08e008ca0914080a06eb08730722068e0a6307b0087006cc0867087b08c107e607570870094c07ae0932091407e5072a07d807f9075a074c097907ca074b085f0876083f071408fd086d06a10845084b06fc0853083c08c50784095c07cb08f9083507c308e40858085306f6076009460782097f09eb09300728083808ea07fb07d408090a14081b07d109f5094807f30908068b07df07ec070d07c7087406c107b3074e06a407f506a0072107d508d306f207b70816074808b4072a07020808079d077208c9081d08ca077c080b08d20838080e06f908440884089107cc08a8079108c7081a080f08e1076406f208db06b7087c072007aa0954091007b5087508970726095f0933076508de08cc0748085f078d08d607ca0846088606cf079d088a07a407f4082606d4082207360859079d07990712087b069508c208ae0845086f079307d708d107a90767097608fd08ea083a0860086b094007bb07ac08b307ba06ff081507a106be07a1087e08e0079c07e6071b08af085c070207450698087d082e06b0087f06c8087507fe086907ea07a108b507850756077d07e2088f085008a0062f086908ff07e0089109220849084b086e083b096307cc2d46,
  0x76b082406d2077e088f07520795073c079708ab070708d0073d081008e307ac06c2082f07f607ef059d088d07c807f6085106b20807079c08130707080007be06ed08700775073607e7083a07ff07fb096b073b073607de08320888082f08d1078e075d07e0071907c7081a06e00778089607ed085108a608c806a507a5075a082607e5081307e3067a07f4070d07490a2e07be07cd07e60777075f07ed088f08ad0760080f08b907fc06e407dc067e07ac07400839083606ed07c307d6079608000750071307d50862072d088b08460807078c0816085a077507880915091708660885077e06f8083b084d0881065e073307ad0796082408560778066b086a09b3085d06c7082a07050761079d087006f408f70879083b081f082707ca07c207a907890775078208db073f0775088307e40862084107f80935079b0811080d0899084a06d806760776090e08a70709085a07f007cd07b507c209b9076108510859074c08b606ad064b08110669087e0807072507b00995070b07d007f3087f079b07f1084a08150833075a06da07fa0702088208610683076b07b60777089c0787082e089407ab082d0863095b07a707f9082b07db08eb0853085908d30721082c08be089a080f0785085307fd080308cc07f8083806e9074207b10835089d07dc074207a008a8075307f8097b087a080a0855085207fc06ff087207cb07aa0908078c088207e307b1090906e7077c081a0950099507ca074307b808b6075f09e707a808ed0870069c0878080a098307df07fa077606e3081f080f08780856074907c308470837074c07d6091708a207bc07a20720077408db080207180851093207cc08b1086208bb07e0085107740744099f085d085e07a70a37082d0810082c0849092509a5082d0898085d078d08170930089309140893081c075a0827086007760768080f08e90a1306be0921083a07720785088b070b07fe0820088f0857097d091a06fa07dc082007f0081a08b807d407fc07b108120917075107e1085a07520815076d083c080a07aa08e6085507b307b00837070608a4089b07da06e6093107af09320745084d05ad08c8073b086208a808b507fb07e4083808d707f407ef06bd08380776077a092b091a2d05,
  0x91e08020779092b0826086f074d07ea087907e708bc07b507f40869072d071a08120722074a083e085807fe0805089d08ac07ce0808088207a3081a085508c4098108e2092707c308ac07f108c006fd08b10999082208e4089a08bb086e08640a4808790853080b087307dc0808087a07ed080d088207e207d208f3070608e808b1080e0850076207f1073507e4074b071e081f07cf0862092a07dc07ca07bc075707fa081107cb083207b60786080706d4079006db07fc08b00825075f081b070907eb08e508ce079606b908b907df0745077c084f08de06f5080e07ea07db07a208b108f8089d076b0893072908ae08580952080508a10752077408de0852077008a0075008fe083706f9094e07db05fc06ef081307c6075d0824081306ec06e10869079808ce0815092a0849092a07e10788076c06ee0734082007e307160807070c0802084f07e00810080f076208c908e208af06e0074f06e707a507d70809089206cc08ec083b07db07ef080c095c07d9084b081d073a093d098006f606f208840881081f07c90808095308b2080a09130762077a0889074c094506c3097607d40826089e079907c6078a083f0682081308ff0807088307830767081807e10743077d08d7081607ce07d807eb06df08f0085107fe090508e307e10868097a081f082507f008430822072807cf086c08c8069d081107d90762084e079f061e07d007a007f20931074e07fb0864087e07bd06fc0854080e077f069308c208b007fc087a080a083c07b807f106960873086708de08e008ec08eb086807910800095c08af085007b0067b08130756087a07860972078b0757066707b6094d08700854082308e1081b07720851084d085a0998085a077108b107f4080307c106560853088d087c084f06c4067906e606c0081c08f2085a073f074d08b008d707d007e507bd06ff073a07d0080f087207b7075f0762071c075c081f073c079b084309b8078706d3072d075d0842076307ae075a0882083e080807b307d2083d072807e20809082307c0077c078d075b07c507d50947089a087f084106eb07d607b807bc092807f3083e08ff089008e106f5084b06f4088108270749087408850740081c07f30748083c085007b52d19,
  0x708087d082f07b5070308a306b3064a0739083b088006ee07c8083407840752087e071b07bd084908b70806080e0887087b072e084107eb08470750087908a9080c07dd075008f0082d08a806df07720720080b08da085007b80719090608df089a0900087a091c06d708a9094107150889089d06e5088c0793072b07d107e60723078b0731073e07c7077a087f07d5089e077308da094f08420845077b079d073d07a007f108620989089008500862095c0856072b07ef06860821086707a707f107a308270823097e085206e506eb084b07a107d307c40771091108c8072c081808b40753078a087d095f07bf0910089b07240840076a07f4083108c1081207a4091408af085707f408e008aa0723086e069005b408c7086d07c7080208f90779083c08c5072908bd0920090d07a3095c07b506d8072505f707a407b80722068a084f062d08cf07a207d7074b088c08a9068605ce06b6092107d706d9089e07ea07fa07d80846073407cc0897083a07f7072e0852098007f9072d084408af078907c4083e05f4077d0870084307ce07a2078a08ce098a094b0853084c0776094708a606c905e007a10867075c05f008900804079808b00670072906d6078906de05d007c40840086007de07d7072208de093b0789070f0910081407d008d107d8065e07900722079b083407b5099f099105fd086708a608b907cf08ba08ba087c090e07ee07f108bc0844073007c8086808830800083207be096808ea07cf089607e2071c07b50923065a098205f007b80885083d076a086c081a087f086008d307bc06fe083506fe08690879075308da080c07d5084206de06e9090b065e0773084507cd0767077408410830089a090907650804085e089f09d7084407f2077a07aa076a088a0858074a08f408f20840082708ab07f60810080c0814083c0819075f0873090d09300775074906ea08000752077308bf08990770076d0793083907bf077308a207f2089f0836066407c207b90731074a07e3085d087e07d107bf08b5091b09e8074a07890776075c0848080d070807ae075607a407d70809085c07560887094c0846088d09bb088008be07c2079e08b2074b0866068708a2074e088707840786082407d92ce7,
  0x91a07ba07e4084b08fa0868079b089c07ec0950081b080d08410746082d0829079c089e090c08fd083008390864061e077107c3070c0a3208d3086c08c60831085e08a1081207950886087708d906c606f6094407c8084d0736080709e30795087e090c083f0891081106f1088c08e6081d078d0951086c084108ce07ed07ed089006b0075a085807e7080507e8088807a1094d068e08a3083008b307ff0798082308c907db085a077f089706b8092a078806ac083508b709640808080a086607dd07df08910803089b082c075a07bd07d407b4077807a006fd089607db078408ac08b508b407c906e106b70748087d0725082508d507ed079e078408480795081d08af08610800080808d407a5082108a1083e081f085307e10754086d08a107cc0889081808ef071f080c08aa0897080e0771081c08bd08b8083d086e077b080707ae086d07a1093b07b80806093b089b0790080107d3087408f1079707310861081008cd0767080707b90853086807800723080a0838082f07ea0832076a07a70878076d084e073907e007a807e707b5083e09b507e40907074807b6074f07df071607f6090508f507a408e40957084e0808085307980852078c076407e407c4081d08b6075306b506d2090307fc081f07bc076107e007c6076107d9078c07b4080007240796076b08a0085307cf083f07b408cf07d807c0080508b507860821082a077806b307f208440683083a07b90890085f098307f30820082f06cd08c408d808dd084408aa08ea0840077207b7080c081708410800085d08f108460782070c090007e8084f071f09490717080307920899090707cc0752074806aa07a4083c08a00845075608b80814086c08a5064e07e7079a077c07ef080306d8065307da071c0778080e083a081c06bd07e10737070a084a0765082e08bd094c093d083f06f907e506c809e6067807f6069f082208d708a20754076708f607aa07e008aa082606e907e5081a098d083006760798084706fa07df083007c90889086b0929083b084306e407e007540735096a082508b008d107ba079606b4090a076a0776093e072a075d08e00806083f0753081809c4084d08bd07ac09e207f90974086308d007b106e32d0e,
  0x6e607c807c2097d08a307cb0746082208e807bb0741077a07b1076f075c08e20758077e071d082707f4078a078907d80885071d072f093d081e07f4080c08cf089807e4085c07f00851088b073408840687080808fc0811083608d407a307ff064a07dd06f606af0861074707f6077608920988078f08eb0848081608c5071c090f07a8075c07b506ff081e06bf061a06ad076a0813089c071b086f084e07d8082906f1085b06b2097907ba072d07a906cd083c083f08a507a5066d07c70855082507f7080b099d0a2b06e2087607ae067a08ff086b06c806ff06990877087008f907a608e7075e07ac083007fa070408480965070d08d308fb07c307af078a0794099706e207c207fc092d08c6084307e607690787082b085d091407e908750811076e0853076d09650808067f0830073406c807540906081c0799075607f70769077b07c30980087e088508b107e20738085407bc092407f5082507f7078608a4086708a0091c06fa079e088506dd0728083406c107fb06e5096907ff0835085d090907df091a07df07c208cb0854077007d906ff072008bd0761098f08b3085806bb08ae087c088c085107e3085f083506a7080607d5088c08260776083707a2076e0906072306c6076b0891094707d608c7088e0741082a0885096c072406e807ab082708170704089a07bc07e008650891076907870820088708e806e0080b087b0805085408100816073c07c3081a07bf088906650834089907aa077d08dd07a808a709d507c3078707ec07ef0763073908d7078f08cb075807c6095d07fd078108d507a70767076206d1085c08da082809370801075e089a06e1077c074608de08c3087607ad07b408840889085c068e079a080a087f087a07bc07850856079f0864091e073c08d008690723073906940900075506b80815088908cc073f06a307650922083d081208140842066208a107ac08d907a3078d06ab081b08130987088007c2086b080007b60914089b0853080d07d008d8086408df07fb07b5077c0717086208730889085e091505dc08e507290888084407c7078008aa081106b1078007c8076e085008c607ca07c307ce084e0867087d07c5085907d7078f07160837087d2d25,
  0x7f2086c082e0929082f084c088108910852073e086d083607e106f5079909de083807c7089e07c40831079b071e08ea07cb07f50865082307830702070a07a2083307f5097c08b0081a063f084f082b0743092208560780086e0761081707f8081a08010799074e07d009f807ca064009040831088f081d084e0760084c07ba084d06f7086707ae08a3080108930876090e094e087708710872088307d1079207b2091706d7081e07530860080a07a107c908060885078a071307f509350771082f08ed07c8077808d6079807ba07cf07f206c9074a084807b6069f075a09c3076e084f0857089607e708120848084d083c0829086a08a508ae0854072d0834096908a707fa094e076d07bb08660831074d07c608ef086f07e608fa086406d20704089c08db089607ac090a082e0753086007b6079b086107c307ed092a086b08720727072b08db075a06f807ef087a07ab08b0082507bd093408c2079908a4098807d9076806fe08f007ab064c0859083d08310854092207e40727083507fd07a607bc07a3081206e10870093e06b107ad0871078307f30897081a07c1085307f2085707a206dc08f107c607b407e9082908d70871074b085f085606d807e0085e07c9077c09a706c207e908b206c3098808b5089109f008dc07dc074e07eb071c090707d8075708a6078d085d087306f507f50842089a08e6076407a90855081708870733079507b907cf07db06d308c8076107d3074007e208a6076507380830076507c707ed07cf078508270814094e07a70706087b07f006e1089008c306a7089c07f1069e081b081e07dc083608320708084b09570911071608dc07a1078b081e086507ad07b006ce084806e408c7082207fc075908b20782079e085f078007d5071b081f0899092e0868076d0881082c06f9073608420869084e07b607ac07b4083107ee076307f007da075008b1078d07f9077f08c5070907610772084808b906e9079208e7077606be08a4074a074807ef07800804065a07c807940872071206d1079f0780083a0938088e097108e0092808e107510879062607a8081d07ab07f8089107c8082f085a070e091607f407ef06de0877068708990865086d07de09142d12,
  0x96107960883076308080649082908c107760856086f0698066e07b7083e07a408ae07e6088b05f0073c07b5076907560866084d08f90823087a0829071f072e077e07930720073c082e07ad07ae0770084b06fb0910084b083e083807ad0772081d07f007c707a709b207a7090f0729084d080a07b80641074708d407ed098b07020808088e083308c208da082f07bf07a207a307db06e6080009820872084607a906a107e707d808c307d6080206db08570826093e083508650896078c087d07a308d40754087d084409a607dc089c083c088307430997079a085109a20646080f074407f607c50854087d08870738077d094b098b08cd07f70876075e07c7060408d606c3088e07750766087d0878084c079f089908b107ff07c708fa093807a408db08240842083607b90869084d073d076a082b0813086e06e707a6074c08fe07ce07d207f6083b07e406750671066508740948086d070806a70823076708df085f070407e4074e0815079e082607c7084507d90923081108af0765089908b7075607ed0724082c079c081e068106fc08a207390650074907fe071e076007bf067708b3079006d208c8085c089e0848074d086506e30779085207b80962068908f7080406f50774070c086208da0767077c06d907760801088e091007100767083308a508ba0709076f075208920819087207e807fc0809077806b208a807fb080708dd079f082d096b07200850096306d70898080208a70820093807230947093e083907d706e408460908082807fb0919072708a4078006ce093c0783075907100817094706110763080d071508a206c4087f07e8086f07ff076708040798073f081e07aa084308b507530824096208eb0876080807d20912077207e006b807fe0774072807c207750906078e08dc08910762087d06c3073409cf07d408ac089f08770836075c09ae0891080208c007bc086707aa078308880763070607e3074a091f0793097908af07e107bd0880077208440833081207f4088d07f4094008a60824083008a90881078507f9077e090c080e082007d90846075507e206b0094706ce0a1207f8078708290898080707db0839079207ee0868079807ca08e808fd2ce0,
  0x7f607d407fa084e0790079608d5083d09a2096d077308c9083507eb07f007e009f70732075908a5090f088907e707c1089d08a2086d0718074708c907f009dd090d08ad0a2608fd074709b1091007c5085206dc075c087e0701084607d808c0097608af070a069a084906d9068507da07e207d907a9082f078907f3085908d107000777078d084707af083c079209340846072908d9069b070f079f075b085d07b2098d083706e707e7072d072f077b07e7094b06c4091e082f08ba07230856088b081d05af06e2097b0827090d07620787081407d7071f0735081807fe087f07b0086508e407f007d9079407fa0864085007fd089a07800885077f08490860080b072108eb0776078007f6086f0766073107df084107b4094f08be08ce085c088c08200778087b080207ae073b07b0096e090c07cc0720078c0785093206e907a707c9085707650707092808c30890087b068907070745072b064607fd08730848079108890781088908690829082007fe0804067607b7087807d208bf07cf077d08ae0724083f075108900987093807e807ee09000870095a081d0958086908e7076307d208690883077c080708c308cf071e08bd085f093106620896079107b408dc06db07a20808086d08bf089f07690885072508cc085307c407e007d4073f084f07e007a707ed07bb07200757094f08b408750675081407f2083e08110755074f080e08fd089c078c080c06b3088907780875081707620689088807ff0881082207bf07bd076b0838089e07f10835075606c8086c088206d107320914074a07bf08e107b808df093106770824089b08b9070c081409170961079c08df084b07d608620807091a07a40800091207e1082907f1088e0833085005b0097d083506f906a2080e079a08b3087d09a3085b0750071407f907a9089207dd070d0633071808a6084b0719084e07f007b6078b088f08a7084e08b407330896075b07e107fa081307f606e7077f086108130861088808b8073007db07af082407490738070c06920855089c080208d307e207ae070a090f07b8080807a7080f082907e108110833081f08dd07d9072808770863079208820803082a084907ba07f508312d1f,
  0x8c9075e08cc06e206e6080306ff087209140910088407a5079d08680758076a069a08c90763060f09320884087c0785080607d40957076e0739071d08ea0918085b084d08580882084407bc071f082e07ae079e088e08120859072108e90878074d078a080e08640713078408120793086c099806e408fa07440892086c07d306f90776087d07c60757089008ba0864084906dc08e9082a090e081905db0865084408c209dc087206e9082607d8086f09870955072507f806cc07f80798072e078807d60924088007bc07bd0829081207d40749084607b407eb079d087906d1082b0757073607210982070b095b09500844088d0772078407fc096406bc0800088d07a00838092e0737078e07eb08a6082806fa085407bb096a08a706e3084b06f3071a081b08fe08540811075007f108580797074209100837093f0704085d08460882079e07ee075a07e80744079e084c08e806d60749099d06d707ce082b0810089b077d08e0082d08b4080709ba07f107fd08f8067508350623077108a3085e0995080806ee08720821076d090007db07d9075908980750086a080c07cb07b908ad087507e80783078e093b08ac08e00831082c0732086c088a086f094808460817084907dc0908076c088906c106ab081708a007bf0854079708820962079b07f408b10793073208100849082708d907ad080b08460868081307d507b607d2080607ec07a00749074f0854086206e8086207870763075a08be08e5096a089b0842071d089407da080f08f307b908de094608010799074d080907370828077108cd0725081c07330737085408ae081808d807bd08cb07b3080707d007b9096d079408d5076f08f60687079a077e085d0821074606bc06d306dd084a078a082e08ee07e108aa07b308a607da097f0a2b08b707df09a1089c08000849071f08d007af0886078607ff08740733075f074c06630859084009240854089f073f086a092008070962078707aa092507bc07e9086107f907c007a009950737077f082a076e08010868075507fb07dc073b08f7080307b6081707d00877085308d1081c07fc089f07f00892077608a007d0078f0756077208f808e507df077b082f2d17,
  0x83a0771081607a00762082f08c6070e085107fb06b6070107cd070708b007c007b409410913082008680813080a082e086c080c08eb092908cb0884089d075a089108af08e207fa088709cb07d807c80756071108b9091708130745069e08a6077707c707fb07a108c907a3082606a906ce06b107d807ab070007a50910079b07f5088f0827094b085d080b09700882088f07f3076707af07be079607dd076f0780071e08ea07b8081e079209c6089f083706a807ad08a206a809290647074608570910068a0801077808bf07b107ed0881077a087b07bd0944082c089c07560798087007c807d707de084d080d074c08b208330872084707c809d107a7090507540766084f08fd08ff094c0846075b094108310773074b07fd08bd079b074c085e07d1076e076d073f0862080a0943075c071608210737086607bf06d308d0081a0760085a07cb07480792070b0714087f07d9080e07cb07f3082c08aa0834076a07e60719074d080007e009b407ff076306de075907f3093908fb082a092507e708060928072407ba07980855074607f407ae07bc07e6077207d7081a08b207f3079107bd07a007d7071f08540771074008b70831078e07fd07c9071f06f306c9086e07a2065108db083b082b080f078107da071d091b089007ad0739083d084406fa07de07b107fe07ee07c807b707e1080a06af07eb07d705a4076707dc08b6085c0794084f088a083107b8087907e6087b07c408c207f209720974092108390837078b080e07eb086c093507cd08900917083b07850877084409ec07390935086f08550943084608fd089208a608960895082d08620861088208f207b90845088707620752088408600915073008540909080007860830084a086408da07a2082e0814067908b206a0073f07b8080d0915081f08550785090507b4078906bc074b07d5075c07dd082b075408c5086d086207d708f0070007c707010814081b07f008ee07e8078107bc0865069b080d08b0083207b907740811089008d608260803076808950968078808af08360875080d075a07820752084106c4085806e6085908410774076007b90821073c07f0070407d40707088e085808012cf6,
  0x80307b5076e071b06e209a3086308390862089d097f081e075107d607f90801081307a7080308ad06f006ac078408b807ad0820078d0930088f0860086307ea08cd083707d608fd082b08b3080507e8075d07a206cc089907ac081c0785084f080307fd08a1090007c008e5083108170743088c078307e308690726087e07830807080508e60a2a08c707ee07a90881079b058709af07da0781091107c9080a0809075707ea06fe085f07f4080a0899098b082f0689078508220729082f07230825067308900765079c07da07f5095a0928086e0908088a07c908730796085f07e9079d07c706e3096d08d107a60785076007d7087b08700806087f081007e1085907ef06ff07350791079f08d008a8085b07660902089d07d107670923083f07a907d906ca076408c8072d070707ae0858079e08820734079607bd083f0a40087607b907d10721075f082307510830074306f90775082d080c06d2087808cf0843070807cc07dd087c0a8a0741082507a4084006a3077106a306d80753095d0675092e087a064b08a8091e07cd079207af0771085207e6064f079d08e00807081a06f1059708b407ed077505fe08080764084c07ac081f078c079808f7070a075f072107ee076106f107db07e30852093808f9080e080a08ea0896099807fd0948076b0916077908ca07e708040835086a084c0894077107a807820777095f09080828081107950870083807f5069e079508e207ef075e078508a208000a3007d606d0086c06ff069507e1083a08f1076408ae08cb07f807af08f107dc0822085a077108c80864088c074907db0728076208e8092e0717085807d6078a07bb07f1066a082d063808c607c007ff08e108220900087509d508b40895075a08f007d007e507e309a8091607cc0886067c078e0994093e072f07e3079107cc085607d607ba081207bb088d07f0081c0763078407e608110901092f07a409740708094a090807aa083f085a07d8072807a0084a086707dd07f909a4089f083f087f07e207c108bb091705ea06e80677070f08b907f206bf07bc098706dd06a708120745083008250898081907800966074e07e806ab07d7077508db08802d0a,
  0x7a5090107bb077908f407ca095f069108b207af074707d4078408e70914088b08a3083c07a9083d06f807a60840071e08df07c9084e070507730873079307a90821090a093e0693075a074507e9074f062d08970783086707a2081507ac09520744080e0819069808be092f087507c008ad08e009d70774090c086907cd07d10855081b07110829077207cf0876072f080407ed070c0864078308e707e006e10a6a07b408dd07e407cd070d07fe0715066907a90893082a08080840071b079007a408b6082408b2085006b008f807a0074d086206d00827081106c6084c08a7095e07b7080008110845060c08ab08c008b207980868075c08f0089907bb08a50762085008430867077906bf06cc092207b5066908c5074408820745078c07cf063c095e082f08db0751087108c7087c088b084a08cc083b07940776080e07ca07c7080e077806d105ca07cf075c05ce077607c408290917083908ed0722074f078408ce088d07c3076306a90823082d072e0890071708aa090c0832070f06f408f108bb078c090e06d907d9082b0799078509420949069c07be08e30870079607d70890086f07960950070407dd07a606a1088c0b19065b08410820079f07dd091708d5081507cd0615077c09a207d40768068c092d095b080f07b1075e07de07cc08cc070d082b081a085d0857080708c7087708c90898086a09fa0706092807df078806c00926093c06d706d3085008ea094d082a073b079c07060876076b078606b308b307f8074d077d09fc0826069a06ed08270982087a07cd08bc06c6071107b908a807b9068008da078a083607a907890789086506b5068f08cf0881081f0832091d0858085d084d087d091f093c07040873084b070008fb07800607090c077406c909240719085407cf0786071607820784070006da086e08c107d10879086a074106c207f70849085107e10716080a09a607a608e108140794077006e60851080707be081108b7089b07d3084c07cb082d07f30743088d070107a40993080c07f50801061508780692074c07cb08030801081f07ae085a06fc075206d607b707e408140752089507e907c308830849092a084b08cc2ceb,
  0x828073208b0083907b706f607aa079106b107d4094007f007a20700077207cf07b606ef089d06b9092608790860091e087f07e8079e089306f107bc081d075407fb0797079407fb074e08e007670840082c091706f7083209e2086707ee0920089c06b7074607b908e906d80acd08fa085f071208180808094108a3079409490772093108c208cf07fb0726096f086606880775072207d508a2070007d30809072108f30866085e0902083c07f706ca077209ea07d107d906e407f10843088b088c099b0843078907c607810861083c07fb0833085706880894076b07b7072f081e07e2083506de063a08bd0821071908de072e072508090702077e08050855065107ce08670954082c0673071a098f093108cc0802083808790793098a08c608430831068f07f708e4097508750807088608500835078a071908ac0867073007b2073e0824081f079c07ee06ef0818083c08a20911087c094607ed08c2088b06d7082306b6074f0784076f074b08f0093108c0090f078407b807bd087f08a10607075807ab07b40954073206d60873079608d8088d07f9087908ec0742088507ba098d0798088d07bc0818078307e308ab088007c807790796073a08c607780772092a070b070907bd08f6089008da07b3088407e207a1081a0862087f0742092107e207fb08ea06d70760087e07d9082e07d408010701079c07f707a9079c08a908bd075c075b087d080608ac06d606ff0793083608e908e30785081008ac07fb09160895087607e0086b08d6082108d807d808210704090a0876085d0780091e0768070707d80853078a07a60820088e069e07cf088d08b8070b084a084007d707bb0965076c06a307650767078207b3091d07a0089308b5091808a908ec05dd0841080a077a07610788096007c0080d086307b4083b0873088f086807cb085c0916082d08a008350737076d063f079907b5084907030750099908a807a4071606ec06b0078607dd07bb0827071f0893079b0841080f095a06f108b30894092a06b1084306b507fd093f082208ef06ff07650857078d089e078c08210782080707ce084a07c908ef075b07f407260848086808a7082d2d1c,
  0x8f1083107ac08af07ea085c09210817093a084607d00832073005fc06f8083d091e07b607ba09040857077607370802072307f8080108b2079107e1092d06e0077005bf083309b108e1071c07c2089d08b7073608b9096b07e9071f0751067906fe0865093c088e081c08130831084a0663071407e7076b07aa07c607e107ed08790874088708ae062707bb085c093a07b30874078f077006bb076506fd08b80761096d07f606dd08b009a8084207dd07d307a007780781081f07c2079a085107e3084e07810638080c071f079207fa08280772088906eb07ed06c3080b093a0808081e0981081c093908af0863097407420820075b08a808dd07a608f106e1073808bf085d0759087e085707d00820080d085807f6077e06c208d407f70858080908c70838076908e9086209d507d50736081d073b086409550711072608b406d40764087f08c006d60863075f076608d9077308b4076408220865079407e808ad0743074506e607b0083005f5076f078f0940085a07fc07060829068108160825078a0794084d07de079108c607bd082d085f06f007bd08c906c608ad093f07ae08a4070808c407b208db074807ec085207ed06d8076208d6086c095907cc07bb0752084108fc08310814078007390848076607ee080007e0072208c407ad07d40708088706e308d1078b080b082f070c09b1082a0868079207340707071307e207630837071b08bc07bc07f007a507bd06370914082007720760080406b10808057a08b507990953073b087c080c077808ad0898081507a6069707ea0774088e082807c80744095b08f107d9081b07f2085c08cb06fd082407e2076c079e07260720077306dc076507af0922090a0882080e08b9083b07e6084a079c07a5082209720849079a089007f708e5071407b907cf078c07ce08ac087f073e06da090c08d407cd06bf07c8099c071c081b081608b20872070c08db07bc083307df078907d107c507be069206d4089206df090f0860075407fc08e3071b086807f106d6078f0805075b0761079f081206c0095707a6087608d8082d08e2067807ad06ec082407dd07d508c908290871085007a8080e07b62cda,
  0x83d083d070d089c0779074507b1084807be068b0912076a08f607c106b607d707cd0803084508120837081c0778078c073f07310866077408d2093d0720085e075e065407dd085607ed091a081407e609b807c2075008d008f607fd090308a70866080909210868083206da06d1080307ec07900738082607aa077008e7081a07bd08b5087707a7072b064107af07f1087505f3085007e10883076a07600855070a08580853082a07b30937090a08b2084708a70916093607f50668081f083b0827068e08b5077a0755075f070e07e205de08df088606c408b0089407190700088d08a708aa09a0072d080706c707e9084a07ce072107d0082a07d9071b07a709a9075d083d086407be08b106eb085508a5072b08ad07f307a608b606ce095c07de07e5070a08e8087206f1081f0832085507c207c006e1081b073905bf065606b6083b082507a2071b083b0827085308630766074406bc0892076b08fc08b406d7087d07bf087d085507e107c9088e08b5087a072f06a807a407be0839085707fd083f078c08a6074d08eb08ad086f08a2072a0730088e07a9076f06e0063908600922080e06c6073f077c080b074607c107ee07d507d20821079309e2081007d507d7078d08bb08e5093206d2085f099e071d08c00701087a08ec08ad08300848085d077d075f0788075308f106e50832090106f9081008d4079f082d0819086506bb06cc06a2085a078f079208a4082407240887086307c509bd078208910822072f08230676087908a007ce086e07b70789070e087d07b60840090f086c0850077c08ce080a0965072808db0818083b08d408c50861073107f2074007d807c708d507a0088d0799062d094208b1077c08f907e809c007f8084f0793087107e50755082a08ba0871072608b10979075c08630829092d07760746093e081c07e50822071807c707e407de08b507b70782090507a107b80914072507bd083807a10802076f091e088207e607a2089e0842079d08200751074907f8082107d5066706c9086d083e07b10900076e0811083c08f108a90732075d084f075607dc07280661071b07b307c0071e07d10770084e07c72d17,
  0x81208a7086807f6076409440930095d0999077708df082c07e5083e083007b0084208c1065b069d074f07e50912085d08a5066907e0065906b80863075a074907e107670713080c086e0872086a092008070787095c07dd091108ce071107d6078e0800080709020738080606e507b80876083d07de085507700839088807e1070c083e07ca0873071607c0091f078b07c6076308c1081c06a6080d08ef08c1070d07e7079507f908b708ba075e080c098b07f408e607ef082e07f1094d069207e207a706c806e107a00818081a0899082607c808d6086707ed083e088208d20840081007d9082207be083208ff098307db090d07a807e0085008c6088f07660894081d08940706098b08b80875085d07e70825088e073c079906e407dd07bc06c607460807079d06c4074d077b0913077807b2083a087208ce084307a3086308df08860937080b084908f7081d092407dc082e07d4081a09ea08b207fd09270853087707b30797085006cf092e084e07f3079e081207b106ae06ca076e07a808790936078706f00857084107ec075907f80799091f07c207c50808075a07cb07e30845073d0824081c079508be0907080b09b90790080207b007a507fa08640854078b07ff07ea09760876085506f508e4089e076007e20861084b077307f40812078e077b080a086007ee082909160802084008c907fa08bc0829089b07d207790845081c079606b9078e086608f706b507ef095406d9097907e608c1081b07c8080d084d077a080d07ef07a9082508760823085b08eb06d6099f0736092608030772090f08a90726087007fe078908240839073408f5077d0876084f0861082d0756080f07b8076507cd084e07fc087e084207bc08bb079607f0083307fc088d07bd07a708a6079a06fd076208ba07ad08b906bb07d9084a08ae0807087808b7086107650842082c07d7082b086a089e079b0885092b07a506d10995079e0731068207a907b2077f07b6080706f907900968083d0894077b0897080a079506ad083c093007e30824091a085906f208d90720073607cf0890076c074b08eb0818089906f2087b06e9089e079e095609582d42,
  0x7d7070b084106e2086b078e085307e407ae07800687062e0889097808070705099f08b707350741083b0887074d075707f207f20838081607af081607a5087b0873074a07ac08d1079007dd07cc083808300711082a075e07dc08f707af070b079107dc087b07b2092106e2089f07e408d808910801090c09ca08da08900803071f089b07af087807b7084608f60764097e0906085607e2078d07e0080e07fe073b0805080d0787069c085907880729070108d2083f0827075e0881088807660956083808cf087f089d0792080408ea07d4083407de088e09b10838068f0791086d09a5084506ab07ee08b60865079906bf099f066b094b088a083b0960080c06f70743077e07bc082908d7071c08b208f6092906a0087c08cf0775076a085608ac07ef087008dd08070805079f06e308da075a091d0782082c077707b707e2074f081f09bd076d094a089d08e707c3089e089c086408d5087b06a008810819078807f50807094a087e076208e40786085408d9085307fb0741091b06d308cb07c80722083a07560807083c07e6089b079b08cf08330735076c06a607bf081507e10820070c07f506f7084b083c075407e206a007440894092b08a00919084d084507f7092506bd08bb081c079a08b90863079e0804068d0754077108e30808084a086108e407a70778084006f407340797076a0786084e072e06e706f507a6077b07a407bb0677083607f1087308f607c6086f07f608c706f107fa07870865083f07c807720723083c084e076108a50744071907d2081b08340795070507df08a508010824085707a608210876094e08d90847095e08ae08e2081808b90748081c0706080007b907fc071506f50840084308ac0920071907aa074a079a071207e5084f06c1085f088b090a0696082a0848077907e2088007ea0829077d0761099607e9073f07e1079808b708b907b208c1082a079908ae076a083c088408e10668084207c7065d079c07d207950844070907a5085c075e08600809083c080d08940769087f082d07a806ec07ba07c2070e0838077d086c080c096d084307a20853086908b807e7074c07d9072707462cfb,
  0x74306af0817087e0779076b07fb07ef071b0823088b08bf06f2076e097d084407a807ef07a408ac0905072a0822082907da06b8086a092d079407e2079f08ed081d08d70a3c079d076f087a082606d2077406b6077d07d90764085c0837088e07460870080f07da087c0708070d06de082c07ef07b8076907ae082907dd086b084607df088f07df083d07220958078108bb085e07c608bd0719085d073c078207c008410806078b064e08980826070e07bc0713070c0831088407f90881078e08c308be08a2085008590808070a07e3090107ef06ec080008ad0762075b079506a808dc070006a607070872076407f608a108b707d40826080808ea07d908de088306fd072907bb07e708f4079d07ba078f071d07760769071607c507ee066b08ba08fe0794070a082908e007be0761067a08e0079f07d2083b07250703077507e1071208b5088906b70747073008a607a4085808ef07d808d408f907bf07550979086a0886079308ad07e1085f093c06ea07c80784088c08b308a2086608d8083407c207e707f4070c0860089408320666087807da08e7082b0840074d075408e107da075d088608170767083607b4085208000857087908ad080f09ec09ce078607fd08ae078c07e808fe078e08410702088a076407ed0816080d0845078b08250664075407670653092607c50772069e079507aa07a8072906a8078a09d108f1078408a40769093c07b1083b06d009350876075e086806e1088e0a3e079807d309770888068107e0085007f50901078f07e2062c07d7087108fb090b07a40843076a08f40781094c083008c70782092907c607d80779080006f1094e086308a8081807970885087f07af0869061f08f9078d08e007e207ac0740095d07b4071707530813075908cd07fd0927069808f70900086308080860086807ab08dd09750865083607bc0788073c07e9080e0755092808c007280858099807c207f30822084f07c9075607dc083a0845079806c307b5079b084607d907c2085f07380865085b07da06ef077206eb07780921083208a8081a097c078c07a807120927079506a30878069b0917089907982d12,
  0x75908a5093f0816081b085e082d0820078e075d074508cd07cb08080891088206d7078607ef06d7087a087b068c07cc0880088208c006c10754088908ab087807f607d10868074d0802081e0942087b0835094805f8087507ba082c07ef07b9092808030759077908860708073f08c30770084c085c08d1083b08600771092b08a2084d0862086f07c707c708f806be08b2075f07f0081e076f069609a80779077409560889074608bb07d208e00720069108de0723083907f5088e082106ae09920755080808240751087208b1084306c9073e06bf08430826085507ef086908810850083e07890707077b089c0677074d07bd070a069807a807b20802083807ce069b08b00859070b075f0740082d078a07db084806e708700836089808da075a088c073406e106f30769078907e207c1085908020898078207ed087f086d0924084607f40739074308c107e808be08c108c007e708d007b706a4080607a806f807ab072e087206de0883075c077608bb0953075d07c2080507e008b009270819087d085208c3070e08b607900813080a081509180924072b091606fb0780083207e507c7071b07a006dd0713089c070b07b3091e0931085707f2087d07f909db08a7088307d8084408b308db09170724073d07c40853087b086008be074507ac087607d408b907f6076f084b08a3084c078007cc06c0078407e3071a0964071f082d0909072608c107fa07bf07c2075b08d7088d0747072f07de08ad0712087a07ca087007fa08a2085708af07f207050718076a074c085407e50822081607660845083c07b40839084608030872085508cf07e7082708ee083e08e2084808710817072f087c07dd07a10763083e084f0882082d0915078c077208db073c078a07a808b807ae0746072107a808b0078d07c50835087607b207eb078d08f007d5073a077808cb076906e407c207ab07400856092f074d078d07db0781089707a1086d0895075e085607c6082007d80752081e0776090607c60822080f06aa07bd0721079a075307290802077d0894092207e1079b07c9082b08f8082c070b0762088207d907e9069608fb2d27,
  0x922077b0729089c07e4074806b707a806f807eb0817089a086c06f8087c068c07ad099207bd069707a307c00965088a08150933081a0986090a0899082c072d08530799086708f0094707b4073f07e708ca0834090807ff095206fd067b08a1074a07de07f30891090f0768076106e307e407520604080c077608f3075d075b086608290847090a07a20945081507f2077507a508b408d507a20878084608f808d80771083a07a6086107aa0731086006d407740993075905fb07440893084f08120830079c07c808c907b3092108e1087d07f00893095b07ff07da072f06fb069307f9084c07cc08dd075d07960661091e085c073308ab06fc07f7077b083c07fc080d08f7074206b4084d0853092b082207e4085d075f06d7087807f6094e096e0854063407d2085507b3074107a2075508ec085208f80796078007c507630772088f095108a008a8082d085306ec074606c7086c08a509e1095a078b086b08200749084107ef093607e208c80758080b07d8086c072406e8077707870a63080707e1095c085609110864082a0756080b067e089a076f0976092e074507af081207a6083908e007bc08df063208b1081f08b7073c085507ad084e083c08ee089b06e4083807ea0776076f074707cc079d084107b60898074f07a508d607b40999074c08a208a2085c077f08eb07c1093c096a07d208e6077408210909080d08ee074e0789076f08b40883085409b1088707a60874088b08fe0a3407f2076906ed082c0934073a079407ea068e089a08ef093c080f07ed095106fb078006fa063308c5083d06be091b082407db0881080d082c07ed071c07c5077206e7088f08240700097b070b0765086d09b7079c096809ef0826082a07d507dd08480993079f08b709cb079408cc07b508f3087a0728078b0824082c077a093907ea06c108c7085d08d00816090407df0702070f07d407a30763080c07b20809094e075e08f2080807d207b50708087e0753077d086d067708cd08c607a807f707cc081406eb081107f7087c085b081808a4085f07f3077207c0080206e2079e092b083d07fc087a079108a608782cc9,
  0x70908bf07c1080d084207d5082107a9077c095806ed079e0874097d06c1082d07c907770957087d08a6078d0730077a0644083b099d08ba0835089508ed06a607ee0999088e07b1076c06ea0810092106d008d306f0081f07450814090f080a080008d607ad08ed071807f0070e088608ca0871081a090d07650906088207fb0877094f085c0830078107e808390855085a081c06bc089108eb081b0862078e093807f6086b0811075c07c2093c07e40839073008b1073c066a080807fb082107e3073f05dd088707bd083107f80897075a090f07d3079407f9080d083a088d086c093308fd087207ca07d2082f08e6066b068c08460741089108d206f2081d091307f707f0081107d208c908ca07ea07b60825083c079a08cd08250891075f0766091307fe0840073d073007b008c4086008a308590926092d084f079f08c0088e082f06fc07c008bf074907c3084407ef07c108c809d50712071d076907bd07950756084d091007410791076007f407ad076b08dd070407e407990849070208fc0960067206ec083c085e079b08e807d80837076206eb0830081b087b083107a90897081b077d08330850083b076f06de078107890760086a088d07c308d707da07af092e092a07bd072107ee07cd068606df08b506c5072c0839081807bf0713091b086b07dc07e307fa07b0088308ca079308280860071d080308000701087c090e08c506bd08030861066a08f607570916085c06d907bb080e07e008e50882071608da08f807cc0848081008a10800081e085f097f08fa085a07d907f708ab073108bb08850768072706f1076c078607380836084607cc08d0069607c307f2077d08df076708e40794084a084c08bf08b0088b07fb08d607d906f90766087f074009520889086f0862079d07ca0844084207e507ba060e06c308da07ac06e40717079908d6098008fc096a08540709072909250831077e07d408cd081206af08c707a907fc076d085a075f086e07e407c1077b07c906f9074907c208b307310908084c078b080707f5073f083e0849096a0696081507f60870083a07a6086f07ee0832091a2ce8,
  0x806077d06840854082107b40857083c078b08e207b707b1074407c4078807f5088f095208c3086d0905087a084d08cd08350893072c094d0882076a0772091b09060845072907f008c208b4089e084006680749066208ba066308470829082e083007df07a8095e07a307150673076407a1080a082a084508530801083407b909650537079e0718082608a207cd072a080f06f008cf0705079708ed084307f90960084f0813074e072d07a8076a08140948063d07e10870086e07f606ef082b07a008a60964083e076f074808de08dc088b079808be07d607ca098807f2095607490897079f06e4079b07d307f80867092208f808320847070a073a07be07b40810075607ee08130815080e070007a0075b082207850719074d0753092e07ef09150a3f08830835082c0811089007cb078609ac0861082707f7083208ba08c90708085f06e8073707d7078708b6094e09480888089d089306d807c7076f079f084e081d08f3083a07fc07af0897074e077907b507c3088008a108df0a4f083c0971075f0739089507af081d07bf075f06be0808093b07fa081d07ea08780839078007de07e8089807e2087f088a07be07f407e206f306ea076d0711092f07b6083b07b1078907ac07bf07fe087c076306ed0786077707820736086c0763096e08070758087607b40820076f0625077f07e0090206eb0799081407ff07f307a9077e0741078d07a507b8087e08ad0783082b090007e708b207eb085d075f08c00770084c07b1074907d0081d07390809075c0934080d086e07b9081e07c1087f06b7092008d708f007f107a808d608af086a08f0086b06c9070f080d093106a508d0064a07c508b7072e086b08d00783073207a1090f077d0766073408ff08d808c6066409330840085806af096d09580726079d0815070e07b60920091e074c07ce083c0744087d07f4089207a0080b078407b208a50722085b08980657095d08d9088d0689079407ba080d07750873070f080b08fb084c09740872087c06cd07270760073e0858074f0833073308bb08f808630a350712074c084c073f089c0843067e07972cea,
  0x7710849087f07d40a200797088b08d00877077707e207a707f607f1078c075c08950889076a081007f7078407ce08a40823082509200898082d06120890087707be085407c008f907b30904081d0685074d070307c80835070908d1083e07340758066e086f090708c4079a071b074508da0766087c075e0776079a07db0920069008420812081e07e108b5081b0823079d075508a107ba082107590675088106c6085a09a7092006c8077c07fb079f0823071e07d9088908d207df089d088508ce074a08ab081e081f07ce08c5077e07ec0907081709b707f707b5095906ca08280930073f079508b2079207f60620079d080a08a60845081006b007670770082e097a07e20887085208b3079206da070c072607c80743084c07ca095b05ec084807aa07c2072d07b407aa0857072607e30848086a08790760072607ea0969069308fa085a07a307cc076f080a07db0828081209a00825071f083e0849078d0914080e06db08eb088706f7095607ff0774089e07c6086607cf07b5075f09680619084208f2082508d208ec09210708070f07e2082a082007d3086a087d073c07d6083c08c2078507a90789078307d108c909150728085508740790082f08b9081a07d808d60853081207fb07e60753082107b108670821078f07cf0774080407a0075108420958075f082e07ec08d507ce07e108d6083207a80666091b08f2068908c00864084906770874099c080e0749080107ac07d2072f08d70813084306d007d507cd07be0714075808be084f08530857079e06c10698073b06f407f0075a068b0723083808e70950094c073809460829073306ef0a22080508b407cd0818082006a309180772070b0701077c090d07cb083507c406ed06e1080508c607f3086207830854084a070f08160749081506d507800859079d07560833076b07b4095f070708d1084c0870078a07b408d407f70849076f0741071a0759079a06f80785082a08ce083107b90894071406eb05d007d608bc077206ca077806e1084e07ec079707b508c7075a0714063206cb06d40701086f07c607750741082408e807cc2d05,
  0x78e07a2073708c2085e071c07df0947084308240804071e07f00746078d0894080407fa081907d409ec07a106a90733097f088c07f1077c080207b108260836083c08be07ef075b073e07cc0979087a084707cd080d097b06ad083b09f7084e070908dc09e6080507a309e1076d084b0865091007c706e7080d0719079e092a08b5062007c205ef08b0079c08d607a708f9072e09e70932084708680797085a07c9081707f408d307b807de092f0827079f06f40740088a07db073b090309610760083e091b092f07e807f5082907b307f40872083407c8083b07aa076108b307d1082b08c0084807670849081c07e3088e0763086d082708cd087506e106de089f074c06ad0843079b09ed06ac06ba07e1091108a006ed082b073507a3083a08f00899096008b2086c084c0956091a08360689078e0934067608f307b00904078e081107e5082a07c00725095508fa094507ef07c607b60791077a090b07f1093008df07fc08a3079d07eb078c080807d308ce083307820924085207ac080508430872087208770926089d086908d5085b0959077009480a01085d0748085008da0887089908a4067d07b5081107910883083f073b094306de07f808b2082807c2075605c0080d074a07ce07d4075a092d076e08dd079208fe06f80837094208760774085208c20876077406a5085e08370691075008b707c1078508de07b807b207e0074e07b20842087d0821076406c307b607f1063d07570819071806c9074707df076608c9086407d406f20851078c0856086607ec08f3086507ee085c07a308870787085e091a084409bf08090883092208c007d20702082608e607b1089a089308a70986080d0739075d095c0842073f075a092d073a0756084e07c6072306d107d607d407be0895074807ad086908910883088a081e086907aa082006a708d507e70824074207a408bf082407a207e5087007700819073c07c408b6075708ac074e088507fd08c6081807c8083607b108180760079e06d407c6087d07d206f80788083a089b07bb08ca06a506b508e5085108b0072007de078506fe08022ce3,
  0x924090908c406da0773072c0748078107d608250802087c087d07f709b107c1080208ca07b90871098a07b00a5b0786071308310886080f082706dc085a07d407f30986078e073607d3081b083f088e07a10a08080d0835095e06e708dc06d20a2208b3072908af080507800824083b06f2088807ca078b08c0089b0734073909a00833081107ed06b3076c07290888077c073507b5079307d6072507320743080f095708a807f907e30801077c078c078a0745094f0710070208ec0820085608f3083e0771090107c107ad071c09b40884076007ba08fc0645083707f8071808160667086e084b083c0795080a078608b707ab06d2084208d2088008d4092e097508c806cc074c08830808086a0781086407cb084407ee08d607d107570840083a07560845094e088108ea07f30911071307a8084d0888069707a208bf0797084a07e107d9061a078c081707d907c7076d07b3095e068f086008ba08bd0820076407c007b707af061a07dc077a08eb06cb084c099c0856082908c606eb073d082606ac074a07c6066806f608150757072e07b7090005ed07e4079f078c07ff07eb0836086a084b08260752086208730760086e081907d0085a0785092907cb0746078c077b08ac07de08c706e1084d0821080f09a80825088507fd078006ac0884080607b009e5068e088b07ac074407f1084b07be084e0786086c068207d8096e071a07d907d207ea087c071a080f074307fb08020782072f0843080c08d408d40660070d074708a7077809070816072307e3086708a8073e08f00867080b069606ad087c07d90898084509e9072407aa096c090507ff07dc0949095b0895070607be063305fd08c908630891082b07ae0773082a076807e1089e08f407c7066705c10888084908fd0893085108b308260982085008ed076f07c7070c06ff07fd080d093c08eb080908c507fb070007f7092d072f086d0915089f0822070407a4074c069c06a4083e08b006ef079a0897078708f607670715080706660886079b086e06b9095b06bf0746097c0843087a0847083606dc081108bb06bc08722ce2,
  0x8250847075508bb07df07fe077c06e108240753089507b707df07c3076d084c077406fc07b8073f08b0075c089d092808ae08fd07d207e007bb08d307c9079d07eb07c308f40742085b086e08d607b30765088d08a808a90790075e0728075d07e70893086606d408c008570839086107c409a70809071f0751073d0628087408b007e9089606c207ba0733093e07b808020813084707c807d608af08c7074e071e084d07be081109a3085a081008b00817074106da07d108b108c707390773076f083109e507bd0724085507e4067806b00803075e08b9083a07fc07eb084907ce0857084d085e078607fd085e06aa08170690082707bc0818066507c9085f075c075e070a078907fb0784086f083c086b082c07c80706091a082b081507920796083d084a082807b9071f091608310855077108bb08a3079c072e082b08be0791089707f208a408bc07e507ba07a106fe07c0084a07d807ad07e808f1085d07c407720676079308af072d0671084508db07bd086d098108690899074c080e08da07770805095f08020805077507df07f2078b065907a8080907f907c00825073d076b07a20740081808d8086d08680775093b078207c0081f074a075f06e30835081e07530736088108c60825085006f0085909a707c408010794079307c5080a0995071d07a70794083907b707b708d1084c078f09cb0802091108db094a092c0716086708a6086306ea082207b507ff0840092707720840081c062d0639092305e3085c082308a90885081b09e5083907e6089d088e082a082509380784080d08aa0874063007c308a80882081008990856081c08680918073607d605bc07d707e908770839081307ce06da09400845088a082408fa071309de074207e50817080e07e908b9083008d9080e086207ed07e908cd0806089607c406f408030678089b07350a4a07ad07ce0860081b07be095a0890061f08b307d3084607bc08230785073b070f064d07cc0a0407d70816084e07700866061f07fa087908ad086d083b08c4077006a60759094808b107c607b907b1082907e507f808782ce4,
  0x7f70723087b077607ec075907d107a0070d088d0896079a076e07a5073507c30802085f0760091a08330779087109440829070309bb0915078c07c606e1074807b5087407e408d2087008f907c8082a077c07c3086a08b1061a081007eb07e20880083f07a008920742079c09a307ce0934076c0700073f0792076f09f6084e07b9078708f10810068e074107df081407070866087808e907a6096206dd06c107e607d8065a0725086006dd07e507ac06cb06d4070808ae07e608be07d2083608a5083507f708b00722077f086a0629086207ad084107c6083107bc086f08bb07dd0840080b075b09310855077b0803082b07ac07e808cf073908c8084a08070878088207b307aa07a8087f072e08dc074f07d207cd081407d307b2088707e106e60810073b083607a90738091b084f084c0767076d0779080f07a7086b08690792063208a9081607f208ac08ea089307b6074608c908a606ec08c90844088b08860737084e073b077d083407aa0841097c074f07e907740758087f087e0763069307ce07bf081007f807fb0799081307c6079507400921077906ec06a206fd08d207ce06cb07e006f208ae08f5084c080a0922090b077c08a1080607ab09b60867075d07a0071f075407a90828082c07b00972076008d10861085308f7086f0771084307ad07d3079a07840671067208d508900761085e0835075308f7089007d60770080806e3083e0797077607bd08020764075b073407a707bf087f07fe08a10833085b07dc092106f70823082d084607d40741075d07db0767089b083f07ee084d083b08b808930931088306fb07a6091c090f08d8076b08b207cd07c20751085a0885076908ea08f2091a094d08b807a209470835068d0715076e07680858075a0604082907d5085a089f07e30794074a07e008940738095a077608bb074e0798071d0893075f084a077d083a07a70820070d07b4076b084d06f507e806fb07fd065d090e087c0738084708ed07d507f4075b087c0821081308db06ee07ad07df078a089b05b508a7075b072f091007b907b108240886080f2cf1,
  0x7be0923072708f2063c077607ca0711087e07cf07a407770779090b07250798069f0952082807f70622085608d3083909bf079e07c4088307e6087f08230748064e07c407b0085e072f0797076507d307ec0729099707170a54084a06a1086209430740076507e007a408720843084c06e80862089007a207bb09fd08940a07087608f10728091307e6079307bb090f065407890854080a08cf09380836080106f7086507ff07b606fd092107e806c107f4089b07e008c8086e07e6073f081508c007b308d90800090508bf07cb0794095b081c08ee08df08cf082008e406e3078208020942098107c8082907a707bc084b06f30788080c07e10872095c08c9083107f10814093e084b0849084a07520719083608a708a70869084f08ef09c4084f077107ab06fb07130775096107ba070a08b6076406db08e408df096e07d207bc07f607270754077e07ca07d40866086507a4080007cd08c6089c088b086c07dd06be06a4073d07b007f507a90791085407d607fa080c07da065b07f508040848086b0a65092c08e708bc085407c407f2076207c707ca0834081f07d107fe07a90903085f083d08a3081f08d008f00751080c071a085e07f007d50943071b083b07280792073107b306ed08540971090908b10881081907e80829068907bb087a072206c2097a087808e508da0725073f06d006ac084b084a093f084707e3089a07e708b4073d086c07de07b808bb07120829086d08aa08dd08d807ff090a0849086109230888075c084007300913072f08eb082106b1086d088e08a008ef06c3087108f608e307470805081508290864082d083206b807d608b0077c089107b50750075e08d708b6081c094b0871085b08a5082b089b07630893092008a5080808440849070008e207cf07a2085508bc08130862078a0753081606fd080806200815080f08f608300761071607ed08190796082708ce070307c609dd06e007e108b7089409be0728068409ab083908ab07d707d306a90884073b088807f20802079e083a07e2085c074108d50960075407c8080e0755079d2d06,
  0x84f07fc0895083b073406da08a2081c071a0735070c085a0821088808d60934088106ae07df0852092e07650786091e07c406cf08ea074408900740083e074308150812072f09290748079a092d06e9087e081607b506e007cb089907bd082408f4077a0761080007f00878075c07010887077a07bd07e107f608a8072007c60868090707c3066807b2088e0900083a08e0093407b7078c094a08370837075807e2061b07cc09ad07d906d408f806e6079006f80835082b07e007c5076707c8088b094208ee09e5090008ad0913079a076d08530937090d0881082a08e307b707a8082f087308fc079008630762082506cf08d1089b08ac08db0831079a0a3308d30765085b0856083807e60905082307b1094b08d5079d090007660908088c08cc07650839084a07b8086e08d10845067907ff0a240817083f080e077f093007fa096606c7077c095f07fd07d70786074608110885076606bd080407ef08e9098e06410946088407b4066408980793080f097f06cf0943087108c306f5081007d208a506f50854085d08b00868076d083709df081007e6086e08ef091707800847080b06bc077a07cf08b6075c07bb08b407c8089007de084c084b068f085007c909340712085108eb06d207cc093207970771082907a107e8088c083608fc078507ee072a076106e30810084f08ee08d208a906f507be08cb08100805098808ad082008cd072207e6083607ee07a407db071507fe076a08530775089908d507e60873080a0865076a071e07790892087d08c4085e0816072507a509370835079b08a206090901076f085e081f07ca076e07a607ff0889084707bb06f007e6070108310871085b07a4081108fd06e4077007cf071a0895075e07f9082408f507f706f208a7079a0772088e07de08cd07c7080206de07db092c08a10923079607570857084b08220950072e0811087207e4080507d207c1086a0894078e07cf07fd07c8082b06d107ee085907f9077506f5084707a407d707be072d081207dc077208c4073a084208e006bb0920092407d5086e06c4080e2cd8,
  0x81a0800067e07530770089107d0084106d407a4081a086b079a08a707e408160864058d07a8086006df08b9097907580998074607e206e8097d08be081c08f308390819067607d3074207c408a1078008210711085a0735073d0906070e096b0945077d074c07c308790753091a08b607fa084907b607c1084a08580793082108a508a9072608b407d2076807de085b078c080b090207a607e706d106dd082d084b087108b107ef081e07d708f6085f08c50914083708e70810095307a0083d07f5070907b307b406c307530765093f0913093f08b5067a08c306b607c20845095107e508510814087206c5062e077507a606b3086408dc08d00902082907eb08b7083c07cb07cf087006db078c0898093606f608b2088509e507cc0a7108470749070e07f908b2079e073406e906640750077d091e07fb08400848083a07d10738095e06e607a5081d09280873075307780763070b06f807cf068f0828094006c408c6073c07440855085408dc087707ce08b008fd07a408ac097207f90787085b073a064308a9074f0774073707f3065f078708bd074e073e08690669077408700844089c0657084e081507e307220861081907ea07d7087007fa077f0780074406aa08d2082a081e075d071806ee08970773094107e8084307920775087507f4076007c008bc087b070b083b091a08ed099d0871082308ca09ac06ff0828071607a206ff071306f2066d0888086c0793076c07be063f083a08070734085c06f8075c08cd0767086007ee088608ee071108f208c208bc06c80823079007a407b6083a08d908a708b906ff0757072307f3089c08320881077f0866074006dd08ba07d307a4082a083e08d307a008da07000770079207380851084f083608c60a0b08d00849085407bb07b3076b09b007410820091807c9087a06ef0897070e0880078c08710776080606bc087b0955084b08400745091707ff09360851074607c307c507e7090d074108870812080f0868077507be086b080907820844072a07b609050811094e070f07e207e507a707d3083807912cec,
  0x84306f607f1064407d00745075607bb08c00764079207af08ef0a5309150716073b08510735084c08a008a707fd086207de086d071b082107e5070f07f208c806f00a0608090839066107e508de06e507f3097908260892083c08280787080e099e074c093a0718062507e0082c08ec07b007ba0788084407a208620955088d083509f406ff081306980866082707c208d20901097806e209410944072608620741076506dd06ff07f30902090a06b507bc0754087b06cc086209c3071a087b08e5090f07920782086206d608c9077f073507c508270747064a089307c2077d08e908d607fc080c07c807cc06a60767074a07d5075908a606d5081807f408470859099d081b079b0898086406600878086208520837076b07bf087309880763071a068a088f085d074c063a08100875077f07e1087907d6096a080a074107de088007c1075a0724084f084b076a064707ea08a706b908f2093807f4089607fb063907b30729087208fe06120884093107dc082d08d107650742086506f9082706df096608d007c508bd096306a4084008d20714077408d107dc0772069b081507ec074105b807430703091208b00706080c0816091508af090b082d075c08050978083607ff074a095a072208d90822076e078b08b2077c088909090798066207d6082c087909af089e08b80829085708f808450761089607d2086d08bf083e07be09d80737074a089409f90825090608c7087d076d0725089c084b079c082706d308cb083607bb0820088107fe0838084f07ad07c108f207c307ea091d07bc0850074007cf07cf078f078107f4066807a107d10742087f087707a808b0076e07a908e507fd073e08ff083607f707ab09890877090b0814072306a90796069307dc083107b507cd0802088c060708c60928088007c607d20728076f085b08a6074f060a0739092e094706ce085c08ec0853079207db08b607b6064207ed088308ef07bd087208d105f1092409ca0850094207cd066807f90692090c082107ae0815086d087708b208e005b2092a07b7078f075f2ca2,
  0x80c078a0829081f07990813072f07c8081d092708ed0757097d07c7083d07fa084107520769084707ac07af08c908d107fd0748077e07b6083b06f2098e082b0745077507d707f308ab0835072a086308fd0795074b075206cb089907dd084006e207a7086606fc07d1081207b508fb06d606f808420714079307aa085f07b0083a08fb08e108d30838087e089108280776076307ea088006ff06ef077d0728080a086306f407ec075f06f507a908a708460806083407f4074a08df07b7075908ba0976083e07e4081c06e60875088208b0075e0974082f085107fb098e08ed095407b9079f08b907fe082b08dd07b90941066707a4082108b4069807f4077d075b073e087107c3084f07af070b07c406c1086a079b07a807c608330798080908b8082f06680864061806de078f088008d9080b087406df07430882084d098408df08a107f0088008810869074207d707e40872089508d4084307d007e208000719081408ad079c083b07c00887080207630856073b06be070e081a094b08a7068408a4077608da0860084c067708ba069e07df07c50837094308de07e508360724095807c40763071c07e5084b08d7084a0792091f078207af083908620880075506fa083007ed082e07d908c7070707dd074d0800084f076e082a07e60973080f073d08bd07f107fc0745068908470866081e07ba092906d6081107bb090f084e07d7080b091f074d08a9090b07eb07b8077908220832096f07c307e40739082a08e409340913094a080b07db084d08860825098d088307a606fc0808077f089f0890080008320798081e080a0834084a075b081f084108bc0882072c0821076e093609000676071e0889079106aa0751099b072c09ba087708c2088c082507b0085d082407d506c20620071e08b5082807a308bc089c08d408a3074c0840080507f40894082a084e082e07de06f908bc084e0858084f07f408110a8f077206f406f407f009ab074a088b07c0089c07b307c5082d0686081807ff078c07b2074f07bf0815070c0780072007fb06d508372ce2,
  0x7890899073108bf081607a906cb06ce074a068307ab089706bb0829091407f8079408a007c0075d08b607ea086808ef0843075907d807c208b006b807710975071107c3083707e8088408bd07ec078f08a4093c076d092c084207f4073806f2082c07920776081609f908fb0842079e08cb07d7087e0706072a0798079b083e07d8096d08a50767077b087608800889083b0988082e098a076608750867087907ba07c908af08060839076c07e907b1076609820923094407db0709085a08bd069a073407f307a4083807ba0887073306bc081a07d608f108cb069e07b2084d0746070c07f6088907c2076f08a706e307950871079409a408490721090808d3080f07d307f7088508f9076e077f087b093a08a60748084508eb08ed088a075408cf081a089606b7072f097c08ce07f807fb07bc08440758077a07be085906d6078707ed08ea089907a0085e076a07ba08f107fe088d082007ca08290736091c06c90814068c086b098f073e08920812091c08c908f00819095c08f306ed08de0748074c0725088206ff080c083f0770082c08070739072a0752084107370938090a08d70799085907e5088708a608db0726065f083e0881085608030864095d05db07a807e505c2090c07c307f80948088a064d091207e308a8074908cb06d8077f087c078b093307c40957086d096608c1083309540734085708a1076d08350723085d08a0092307e3086e07af08c507f8080607c4086807a3085107840809088b09630772073f06c008f5075608c3076a08f307bc080a099707cf06fe079908030723086707f20809083c07d70731086c086f08bb06bd08c70756072707360731089809050952070b07ba07bb08650878082c06ac0a37077f08fd084f07d507c0073906fc06a80858086c07140823083f07f906a8073f085a06d7079d07450817088806b208bf087e0864085a082908670844083a086806110772092e073807ca08610a0a06af07c107b508150916089c06ee075d0874091507a1073c065607c6074007a1086809440894094509042ce1,
  0x7f0077706a007ee08690800093008d3086f0875098a089b076a081d07a5081d08a807e0079c0992077606d2065806ed07c7084a074407f70815091e085b078a08da07e0067807fe0872082f08d408bf07e407fc081f0929062e066e096807a406f408a00782082707e9082d08c9073508c7084808340761074c08a807c6081407e1091d079f085f070007bc08ad088507a4077907b808e807fe077b0714077d097507e606f9084208f00a16087908b408a107f806c007b7083707e4064506c9072008af08cd06e00783088b0813087508390933082d0830080e0843083208ae08bf075c088a086308aa08a308ed08eb0767088007a8083e086d070208c60697084c08d607da07e908f208fe065d06d80844080d079c0917076107a807d5071c06ab070607ec090d08090830081b07a109cd0633080c085307c108d00800080f08190874089307510766090a08a6084507c606c408670876088307c108550821092406ea070708860884083508d20980083608ca08f1070b06ad0812087e081d0770080306a2077807b507f10895091d093d089708c8078409760822085a07e109c60672086207d606e3080a075a0822076008f0080f075e07be07a1083e068e07bf083208e9080e093808be072507e407b90879089a0911079108e3088c081b07c00929093207d7092e093b07e8073806b209810821096d085f082107f2084706200871093b06d2088807a008860788078d08f4076108da07a1083807b1071c08810644088208730836065b079306f908c0084d07ae071b075e0825075707270838090108c607c8068b0896096e0855090607a4080606ef076b089507d508340940086108a807b6074606e5082b073b07fb06ac07790828084b089d0824066606e808160778081806a407820698081a07ca08af086f093e07ef073c079f08ec08fe07c1085807620717083d0815092307990697078308cc0906079808940951086c067a084c08c3087307e8088807180874075e083f081207d406b307e807be0845076807b9072905b1093707442cd2,
  0x8fe06f707eb08a208b20905079f088707fa088c0731085b0870094707ef0806080b070d081907f4068a094607f5080806be06e009910728083c08b007f808a208a4077f09820a090697081e088d079f07ca08b3078506cb070107cc084807a00783085608a2083408b10883088b075208bb0863083d089b08cb079209db08940869079d0712085a077f07bd0794073f08a00795068307e708d9070d08cc086f0a9507e00806082908d1080e083b08c70736072b086307e707bb0565080007c607f5090d085a08df070f082106cd0804079c086a07bc072f085b092b08e907b5092b08b00782074c076407cd07fe085a07e10832090007ea081d07d70783084b07b2086f080c085407c7068c07d1084c084706260833084f08a108200851084407aa08bf07600785079a07c507c607ff0846090b074508b6076d092607d608640776080007e708bf08270767077e06ed093f082e07d60822082408600755072a08a1075b087c08da081508dd09670863075308450743086e072d07d208d6099d07b00866077d074007f7078b077d0973083d08b109590853077b075f0822063507f0080f057708e4082906da079b08ac081407d708820859072207230763086007e8089d07340773080907f30641071d082d075d07ac06dc07e7074a08f8069606af081d0877080b0747070e08a90880074c084f08f608160785062107a707db075b07cd083b062f092507d9079c086a092c09470761070f06b7079d07f307f307fc07890849080808180a3f080c080f0855085108cc0730084e086307c807fd08ab084907a608bf08b7077407ff08670925088f07c50894079a07710830084107f80721080908ed0776066708bc0818079008f3085f08f4084c090b0776073c07df0922082c094e08510869087006af07c2086e0852066307fe07e408b309600792074408280791076e07890812087407ab082b07e009b50872081406fa0876092707e608fe086a094e089708820768078b07dc06d00805098407e1079607d20925074807f206b4076207962cb0,
  0x70d0744075408ae0896087207e007e8080807530904075f0810093508ca085c084d078b080b08d7092408810820087807950903081206c1082508e8074f0886088c07690825095906c007ed0930083c07110795074e082306eb087508f006ba0811079c075407d90720094b0769067f08d3076208ec09cc087b086407d6080e084708be0709084d084107b707fa07a909810856089c077d07b607a00720074907aa0828080d09e6070a08fd08cb06e008560652069907720775081a082509d9082f086b087b084208b008e307c607ba088a087407cc08e30806083e06c40715080108b9081e090607670827077107ed07dd077407be086f0788070d085e08400806065a081a0784079008140850067b073a070b08500942089508aa0862075d08b508bd077b080007bf0849089006d8071707b2090407fd0832089a075f08ba074e088207d907d40907081007bc088507ac078408670809082f07af08c5094e07c20709090a0673095b07a5096007ec076307ef09070740084e081d065d074208fa0763077408f707d806c4071006c507ec08fb075308a806b2089006890754076c0784073f078f07bc096207420916075f0866079d082c09a7085b083b06cc06620832081e070c090107d906c608a9083908c207b3067907b808c9079c06c007a1071905e709d406bd07f60955067e07f106ff07ed080f07f007a9083c08be0793078808070824081d08e607e90683087907a608cc08b208800837083b072d070d080407fd06f30812084906ef077e07e7082e0720079e086e074a08dc088a080d077f0771075f06da07f7097b05d706e4087b088508ad0976081c07e208420880085207520855086b0734076407f5089a0867087a083c0852086108c1080a08120835079c08700a55090307c0081b07a007db07be087d093b082c075507d507e7067f089b08df08470879082b0869093808d90845089a07d008f6084f0701083109760783088206c80840090d0750076307bc0877075a08b6092c07f108880866082e0897075508cd2cd7,
  0x96e086407ae08de085c087608a308020865083608c5088806eb08a907a808b907f8079205dd086c0846071d0898095c0868084f06c1083706ff081508b2071708c0084a085f08c90831085a078508d3085d08ac097208460774082508af073c056c088b080907fa0963072607ee07b206a108d3077e066c08f408a8089307b306c8070006dd08a4067a083008b407e40823089e065707b1091307c4062906af08e4091c078b0758076e095406c007c408d7074907f30841068707b6080d070e07de07480873086c081b083206ed084a088a0839072508b908a30841080e097508c30767082e06bb097d083907eb083307a70738087d0753075008ad076f08160940085006d5075307f108a406a60905077407c40810095b07a106fb07ea07c6086308b507b10764074f07a708a1080c0890071806c007660855086507ce08aa072707cd080107c408cc083b076608de081209810804076b083c0899077b07cb0899070d077c08810739073007d00700071d0852097c073207cf087e095c0822083f07dc088d0889074907db081408be085706e008ba09150901085c08510784073707db06b606e9085007c5075b07c108020908084508a307f006fc087a06890883066e08500809075e080308d60828091c07a9082108b407460820076d08f307ca083708fe084a07f008100759072d073a086c08d708c90673082807b4092d07b6095507d6070f095a0813082f07fd081006b0094508ab07e40866088407d308e3077107ca07fa08430802099307d407cb087d098507b6064108450736080707b00935080d08b0080a0980076307f508a107f0086e08b5078d07d708d207b507af07e4077f0704093207de0976075208940809085207820898094a083207a408020913076b092707ca06f9078806bc06cb08750880093d080a08ec0801084907e5087a07d0072d075f07f1066206e1081207db07a907d8094306f907d6081f086106ff062f0811081b088d082707db075407170701077d08c6079d076a07a3083f07ee066208532c9d,
  0x77d08a607600847093907980857077a087d085108b90998086c0865089507af08e3079507b2084508fb077d088c075d07d40889088b07320751082907ad06a0078306f90866077507a00759078406b7082f07c507bd07b00778084807f4078508de07ac078c06db088d07e007b608ad071e070108a808f808a40839074e08f608760952073f080408f407a407320832084008cb082906f607ad075707c3078f091207f407500860091a083307cd06e9077108c307b308a0076b0798073907f807c407b3090e071707bf07e8087d084d07ed079908100782089d081a0871072007a408c906f3086407c60711088c087607f407bc06ac09ac08a30723088307bb086707b007d90876079e07a8077d0861070307ff093f0889076f07c8089d085807d8073406b4082f09650913079107ac071208230786071d07a407a708d408450859079b07d307d50896083707f309930814092f07ff07e5079206db09b707e90825089108490708080b070b0844086e08390800077c08b106e4060e07280870090f082108c607cc08c7085107bb08040893081e08c4080909a80887077009220831084e07d30718076807fd082407e5080d0842084d07e807a20860089e0758076208f007ea070c0818093d087b093d07a908a307f506860685089807a9081f076f089b083807c906e9081d0943070d0798074e08cb089306180681077708d90816078509670689094a093608a90814076607b40763075107920846093406cf077007f0082807d808e107e70760073a09bb06b2085a074f0939058b0868092b082d095e0772085707a2097c082108a107c607fc0718099f084508ea0879085807660a49085f082807b208140785079708ee090e09b0082d08f8088606ef07cf06ac07b408a106ae07f50882079c07bd092706be07ab091208270776082208d80794072d07790777083d080307cd083d0766087708dd0771088a0950086707d7089c076c0910086d08b50896080707d308310874072b079c0805080c08d8082b08e80831085f2cd7,
  0x8c707b508d608e10904078007da07ae0913078d07c708af076a071d08c307d70831076207da07f807bf080207ac085f080f08fd082008bb0824089007ce08f0092e078f0941070d073d077807970859082707ee08d9095307f2081a07e70832096b07fe07db06cf089706fb09070759082b06cb087a06f807bf097c06f107b107b007bd082606e108f1083c07e607c7080307a20816077807dc0a0a084a07b0086a072d087f071607cb07d00907077b08220705094607f506b407f906d607ca089508f906ef087e081e06ad07c5072407e807e307330756097c0896085a083007bd089108bf07cd085e081907d506af0864076908250890080e08150767074f079a07d306fa077f0923096f07d7086a07ba078b072d0795087908ee089607e60804087e07c807eb0754090d07b409a005ac078f079507c4079308de09090765085b07bd066607c707ed064a05e20773085408470906086b074a087c093e07cb0871088a0774085f07ce094a068c084107d60799079506f508dc0a1e08bc08060725088206b70771084908d2076f074807b2098b07a60786081907e4088d07a00851077c0948079d07f809130883060507bd06ad085e06d10889080b073b097806e808e107cc082f07a507e70847087407f506190890081107af078b064f0808074a08c708e107c906c90806073707f3089908e9078407ac066207a50886085507ea07d5085b080d08540890085e088808370787073d081b091507a00997091d087507920929095d086b087f0838082c07d8077c081607800901079606ec07ff06fc088f082007ee07e40882075207bd081f08af0910084508a107be076f0763061b071e07ce07040774075008a007ab06a4076507cd089d084507f4070d080e080c08b408d30731074a08ad09b3090607af0819081b070108b607dd089e077107c407ad07d1097e0794085508aa086d08ab085a07e3095808d607be0867079a07d20672076d082f0896086a0766084a07c9088407c60745082e07f707d0086e07d607932cf0,
  0x7c1076c0795084c0768076f07810798082306a20813089e07ee06d408d7079a06e8084107b307f006d7087e088308ec080d085c077707a5075c0892074f07a3086c06fd089409da08010757075809a707e2080a0726092e08b1071f07d207fb08e2072d0815081d0788097a07270764081607940859085d07b007e306e808bc085408d307fe07dc07c006fe0813079008790679072c075108f3097d076109a307e9098007dc06e0071a08f907ec082f07ad07780964087a076407b2085407a707ae08c60938077d07d208040834069d08260885074d07a308e407400836074307bb087c08cb06ff0726093208f306aa0752074608140786088c064a07700728082506f00779064d0757094d077908e60872074f087507d8089007ec07dc0783094808f2085907dd0867086a08e307b5094908d606f007c707fb078207c50887078607bc082307340813088307de073608630945073a081d07f60721085307b80708087d06c8085b078e07fb0793086e07d007c107c10618071f075f094c099006d808d607d9077e077508940831086e075708e007ee068c070a079607c5083907370873089907e307fd074b07b307e107e806bb0838071e082607ee09030769087b08af0723078d0962082a0796085c071d07b30788096608ee084108e407f408640788082f085a08f10968083d0715076e080c06b807cd07960795072707ae085d080f06a8084d08b3086608eb07db077a077407700757070509a8080507840900082e07ac08f2077d075608730801089f07d308ca06b5087e07f1092408860875086e08d2078308c6089d07ff07ee08a30a1e07c806ce06b0091f08f40886088707a007d807bd07be05f308e40865087608fe07c1094e083d075b0777086a071e06f0083f07db087907cc0687081508fc078a0966076b08ad093f07b107bb082d0949071407b9072a08c908a4083e0910083b05de08a9084007d308b4080e08340556092f077908d707430884097e07de078807e1085608720828090306d2092d2ce3,
  0x736095407610934079e09b107cf082208b308bc0874076c089e083f0763089b082c08a3085208c707680680087f07b7080e081007a107fa0836077908ad08ae080a078208b708ff0ab008c406f0083d0878078c0723090a079008a30893074f07e9084a087b086906b607020862081806a3080807c807e007c406950764085e088a074c08d406ca07e0076c08a709560762079a08b1080f073a07350739085e07a008b5073308d708ae08e70836087407e707f208aa08cc07e2081b07f6083607bd06d20832093a07c807010855096d0742083d09b10965086a08c3085407fe085e06ff07d508340717086c07b808d4074d07e708bb083808660801091c066008c2084a0852073308510963074b072f08f5093e06ec07300721080307cb08c4082d082e07d3093b06fd08690956097b0838073f07dc08670831074a0818085308ca07de09ef077c09460803074508e708c907e307fc077f06f107fe076d088b082e0792093908c1099a0800090d06ce070708ca06a308ce08fb06a509bb07a6093f08a007aa07f70827093907fa099d06ed088e0803081108a8090d097007d207db088007a306a907e3080d084f06eb07ad095e06e308520767077707ba076e0815084307cc0782086607c3079507d7068c05e408ae081a073f085607b1070a08a108970746069f08bb0838078007e60821091c07d006f807af06cd099d090e073f0758088807df080907d808fe087c080e0872099407b008e507a7078c08b40822079406d6078a08e4090307ab085108bd08860772081306f407fd075f08ea07d908e0088b077d07c008d1071407790799085708760763072605b6075007240927079805f007990708084a07d5075f083b07ed0794094f069607dd084b079506ca082b08c208130777085607f608b907b507dd07fd08720898076907d007cf070c085107c506a2085f08130931082f07b407a009aa09670827084e08ee06f70825085e081c08890743082806bc079108bd08c4083f07de08830676073407012cd0,
  0x76708cb078a082d086107780728072408d5087407b309f907c9086006d7079d0781082d0742075c077c06ba07a8082e08a107b1076108cb081006c808aa08c007e20741081f088707e809df0968099d085c075c08c709040865094808340757085707610770092b08cd08ed071f070b06c307e707c8097f08d707ff0840078507f3077f07af07a907d8098d083507bd09050904093806fc082e07f90849076507fb090f082b071507fe08d1092e0809080c070b07f707c4077c0770082508a909a007610896067208cf070d096b063a087a090c068107b9079506f607a208de07c007710727074807820836094a09050802080908de0861088107b406b6076808a5080908bb07a408620820079f0851078e078406db076708e807f80910077d07e20884082707e308ad086c082507de08fd07e4095e06b2089e0862091707a406500722081d07a10843073e07e2075008b207a508c206c1087907ce076e082307a008ba072d088f099e08f806ce0809088c098207b109d707c6090809ec0958078f083406720864079408ed08a707c70720074608830763075b078f081f0801077d096807d807c006c308ad080408e207df085907a807c9081c0781084f08640922076f08e807e2096e082e089208e4070f074d07450820082b07cb08cb083e085308730819084e07ff08e207cb07cb077f07d10823089807e9098206710616079607df086f084007db0957079407aa096c0708081407f6090f071408dc076d0740085107ed07d107a807640812087b06ce07ea08240894070b07ec079e091b06d707f007fb083e083508e8085d085c081009960718076d0863071907ff072c080e0811083809d30804091d085e08370731075c079009ae082007ea07af07c1094b08f407b80709071508b508600802081d08a407a1061c07bd07da07e3062f080806af084607c0071709750870083107f1076e0839091e07b508f0068a07980874087207c008cf08440675071208cf07a7077f076f075d095a06f507f22cba,
  0x90c07e606d806e9089a06bf085e07440861087f07bb08bc075b079c080b07cc06a307e1083d084a0860077507b0086007240701077307f20698088d096e075508f4081b083e06f3098d095c07ed082b090d074107bf089e08730a0107ca07cf08c907ba0884072d076008240903081d090707b008bd07e007d80844072f06f006b1084608b107de06ed07a5070208bc0864079b0865094f07520675094307be08e3097607be086207bb08730692093406ee069e08970852084f086909540825085f094e080707ac07cc07bb0853092b071606d306db083c0847063f09490779079c080608500897080007ab0978081107cb07e407a5090308ed07c307b0076307cd0847088d071d067407d807d1089f0746086d083b084207ca07b4081d08da0635076707d5084408510920082108770949076d099d09bc08b306340918087b08a908b80994082d09550815085e07cc082408f908ca0821098f08600765098b06a3065b066807ea081c073b09810718075b05ba08da070c08c807e608e608510889077c061807cd071b06f006ed0799078008af091f0776083e08880893076c07700862077a079808bb06f8077607a6086108d6083608130746069606cf082b07d706d9078708680810088a08c4071a062f063f07b6087e081e098006e10723084509a40775095307f306c00861071807d508ee07d4080406f5089408b0095a079708f8086e08cd0841091008110855088e087307ed077f07f0088e08040789089407ec074e07bc0768072407f2084507f20759081207e905a2081f06d3078808b507bd081708b7090706ad081b06b007a80704095d07f908bc077a07ba0847078a07cf065107fd083107ef066606c708dc072607c207d507f0090e07a8078107f208ce07e8071c074f0848085607ff0841085406c007d608e306b807c5075507c4080807a608cd082b06c70853078e084d084d08be085e07b707db0754071f082e08f00821086007d8091c072c089f07fb08d80758074007b307b52cf3,
  0x863084607ac0936073d07fc075e089607dc073f084707ae07fb089b086d087e06d407e50731084a083107db0789079407670711071208d1091a0797088906c7074b072708ae06cb086408a708ff0854083208ff073e093d08ba07ea08b008d007ac080e089607f8086f086807c10790070d06da07eb07d107a7081507080860086e082a093c080e08c707f607ce07ac077f065f074f082c07f4082e08fc08da08f40798087107d5073808d4079c083907a2076f0843097a08f706da0760087b073507b2076906d9073708bf08dc076d07d8073c081a07bf077e07600873089f06d9066a08da079d0740099d087708c50887084e08f8083e094107a606eb075008d908030710087d0817079e083c0645082907bd07ff087907c8086a093d07da084b077c08fd07fb0705087809f4089e08a60a1a07d2082b07c00861076908c90779087807a606a707eb090107ee084f089b07f6087e06670621069b07d3092208df078406e7089008730843079607e606d109440890081a091606e1082d07160798086007ba08df063f0951085407e006f807ea084e078309c4075c0981091b088108ff0863076c079d07ca08f9070f087c07f70623076f086607450948082707ed07d3093807c6083007c5094c0937088407da075707fd07fb076b08d2076007f108c607d20705086b07df074f06550909092b0887091b086c0871075307a2070407410790065f08620749099f095607b006c0084d0791083a0755083f08d70a3a0829074208070776082807b608e2095c094f064f07dc071207ff09070883090c06f107a3071d08c40942088c083e092607db07f907a607740835081f0821086907ef084f092207bd074206ac06fc077c07b308ab08d708830826085d07df07ed086d06ff07fd084906de07f30754096908af07a407ad08f20686096c07d806df093b0946075107b0085d07a30838088c088107de09ff07d7082607ba08f4083908150731084707b7079c06d307b2070e089f06a60870094c2cc7,
  0x868082d0784069807a806a9090208710852079707c9077e08d107c108e7078e085d066a09cc094b087b08bc08710987088007b007e8079e08130717099307cf07f8090d07c0058b084f079d07fb0773074e086407ce07af077e081f08e4071b07e0084b07bb0738064a078a06b408670847076a095d0813081708c107830606089307eb085906d907e8070f07ea080c077a08d509fd089208e40904076f078507280864087e08b608d9083e0832080e07650861074e07e507c90848080b08b307c3085807eb07d706f9089a07f9075f07c908e6090107c9085b083b07c0076207a7085d07500766082e084f0742077107c407e6079b08540a2f08da085a087408b2088608f50736084a092507b706db076807c3081a08a30844080807b0084006db076b089909c00784073808a5095307970636090c076606d708310886076808d9083307ad07cc07d008d007cc077e070b07b00716085607870919075108a307bb076f07de07d1075806f0085d09b0074a07eb089d072e078307ef075608f8073108e3076a075f07df078608a107eb072708060627086207c8079307d907a00812089908c607c106d407f70829085c07c607a7092307ad065c08d6072f078207d7076405d40808075e0896071f079907f907d20837084206af07dc06b808140789086a07dd078107af0893066c076f07ed0798076d0891080508aa08cc07e60954086f088a072a08c306a807c7088f083e08fa07d60709081508a7069e078808ab07b807160859082b0773083108a20704089f06f708230608090207e2072e085607c4094f06e309ff06e9083f06eb07f807e3083407ed075407e008b607740792088a07fd07b7092c091c06ef08a407e307cf083206c006f106f408ae07c1088c08e408c707e407e9068107c607b80852080408ab089608cd09a807610804082d077a08d70793083a074f07b4078008600910082e07a707c807910747069c05c608100891085806c408af08190823084b0688075b088e2cbc,
  0x8d40762083507ed0605079906ee06e208f5077a081107d80919074a088a080607b908a808e707ef07f2074607e0074b086b0884079b072f0831087e0834087f0802068e06c40905077708ca07b9074a085d07a30790091e06cf07ab082408bb077307f5081906d80928076707da0a7e073908fd07bd073306f50790082d087e089006fe07a40807086e07720730083e0860080e078c08df07dc0828078c0973097708610862085e0872085906f307f70778084d087a0789071008340864083a08c807ad0757089107b1083f06ff08a20677069e06f3082d07e90853076a07d3078807ea08d908ee0841075b07fc082a0844067a09670835078e08f0085608d207dd06f007a4086208a808b4081b089f087508e8081d07c7083b079d0776095107e907e0067b09650898071e082e082b078a08f80875073d07c80879092f093206d808220754084d083d088f088607c408b206c30766089a093e08a707ec0755067108230816070f08b7091d0797092a07410828083e0958076a06fb07be07c1086208300868089007dd089507a308c407fe0840075b08dc0863083908320799073d084606a307f4087f0808085c099e0891093408eb087d080e073f083506fe083907c1086d07a00922076707aa077b0797074a0819079f07ff07ea07a008990903070508e0080108950726079206c8075008270716085108ea065d071607d008aa0921086c08ae07fb0830074907d507cc0776099b08b507c30896082308d20857076d08cf08d0078306b7079e07a6075707cb08360820083507ec08aa08a008af090a084908b0092f0950092607e307f1078f08450942085b07320706082c0740092b07640846081c06a8084b080a07f1074e074608560859080b085c08c608830840077007bf087109760741080608be084e07d50737087f093707bb080808a807990820073206d708db0a3b07a0091a082d06af0989084b0898090c086507d209a6074e092207ec08c107bb08a4084b08b007282cf6,
  0x8a907fe0881089c07b8088d057a079609e507de082d075206db0835070d0727080d073f089f0823081a074007ff08010683079d074e079c07870837077707cd071e07950840087b07d107b9088f08f7069107b5097d0926078907e4078a08dc0710085d07bf07c306950901090d072b0863088d087708f70829086707aa089307cd07660747091f086308cc08fd07f007f8089308280883085b087e081e07d50903073d088706e007db0837081e0820085e08e40811088a0799083c087f07570807083c081e07e1079f072009ab072907b708bb084c074708560878072b07fc089d0894077608e508ab0834072709650821081b0736073c079008c107f807d9075b07b40912078c082109d4088207ca072a08750948081c0907087e077607790756081b06dd071c078a0861095c08c9086f0756081907ee0806082206a007d50864068d072809ca092306f107f00872087e07f708b80853088307300834087f072208500839079e08ed089c07c108a60758092106fe0736075b0669071e087306de094a07d706e6077007f10965079b08bc08c9073807d10842070307910898068c07600714085007c80795072506ac068b061d07860778071308fa073308830832081707b106eb096f062807be084307960790076d083d0844080106fb0769082807a608d3079807b507e0086c07de0840072f06c808170689088c0812081208e10888099a072608b1070208ce08bc0872077d076d06f508b407ba07a807af08d7090f08380910088e06d907ef08c508ef08c708fd07df07ec0741073c07840916077b07dd091107aa08d006d90893088b07fb09bd092d079308a0095607e50654090d08a408b806ad0815071907960810071508950914086b098308de06d6090207f707a107e807b7095107a8072408df088108b908d6094d07e208b1081507d9079406cd080a08570862079c08180877090c085e07fa07360688085f078808a6081008300a5a075a073d09b808a208c5073f2d04,
  0x5d8085d074f084e0827055506f007f7076507a4089f06f4093308c8076706f808280848078e072a07f0087507cd0727076b0743085507b6084807280764078d089c0745078f082e09900813082f07fd0835083506de077607f5073c0839076008050870088006ea07780800071d0893074d07db0863071a06e808ab0825080d072b07490745084d08f508e007f80810063708f1089207bc0770084b06c0077d07a207c3096a092206aa07dc096e088206d50986069307de06dc07ba08030945079d08400916084d07cc076c08ba08f207da081408a609f507ab07fd07ac083c090408c407c6070e08640771071d083208b7078e071b0888078508bb070a070307db089b09320771070006df0a1e07a307ef08e3066807d607dd07c3089e072a06d108440769095207f0084007bc070407a1075608f20827070f0813081508aa066b083a072407c1079e080f074f0904087d094309a908440776080406f605e908b508e205f807d5082c0740081b079c082c082b087f07c6088007fa07cc099107f0073408b8075e08ce0714085f06ce07830862075d090306da08b5086808130840090c082a085e070c0894062f08f8092207c3088107a906e907b307a00838095806fb07f0079e07a4079d095f07aa0a1307b208df074d06e306da07f1078306d407440764085d07b30790087b078508690887084b086e07e2087d0761079b098e088606bf07a807e20880075607ff0913073b086f069107740774071c08e707c906a608c107bf06d8079507710846083807cb08080751081f07eb074e077806d7071f076f08be094408db07d307de08df08b6082d090408e50a6b08610823089d08030800084209b209ee0927086208930807090207ba0851072c07bd08210830075c0767076e08c7067a0766082f06d407f2093b082d07fb07d2077c07e8091507840786085007a40801076807e808570853065806e7070608640857082e07fa08170873073f076a07db08d1091408642cbf,
  0x84007fb087b0761076f081008330899074e082307da08090935079f07de0816097107e8087707d608300823085407f80861070c085008b408800791086607f408a30687073806ca070607fa074607f607b907d008db06e406d108760811082108b308bc07f008cc07d807a60727068f082d070d07c2074c064708b5081a07e50844076908140857077c08ad083c07ae07cf08ea08490a8207c5078e08b1079f082b07a9083706c3087e07d6098b06d20804081807c9079307fa08450815096908e70812080908d9088b076406c507d1087707dc084108de08df07af07e108bc0725087508b607b5076706b707df094608bd0842088307a107de085906ec07bc078c074107de0915089e07c50819083d070907430876082a0765072a08810842091c08d408ff07760729085f07f0072e0885087507550807082a092307a8082b06db0810086807a807ae07bb087308a8077d073e07ef075107a407c807550685089009bf0946096307ac089608a708de0770081a098409190778088c08f30841082608d808d1075907080884090c0731077b084a08ff0727083e0805098b06b9079207ed07d008270779084c08b408c40950086e08f507e807ed075c0832092207f208b3097c073f07a408d2086c07980772077207f208f6076f07b007f00871076807150750084a08aa08de07b4071d077a07ce06f5073908a80787089b086d084a074208a608400795079607b907a1081407c207e5079a07fa081d08d1075f069a08a707dd0781081307d808ce07d508380714060107d5092b0901075c089008380861081e08050801077907b707e809490880089f088a088d080d08930875084708e807d5090c077a0766089a070e079407df091806c106c2063e08f00873081507b507dd077407a708b008e00894089107ba06ec085b09360a1607f6089007d80886075c07da0715088a08c608a3078708840876082b07ff079f05b206fc08ba083d0826075e08c9080d077907b72cf2,
  0x8cd07be071407d40823081107da088207dc081f07bd0802080e07a4079f08d008a9080e065507db07c307e7085a076b08be083907000867091108af084c079e07b8093708a8076d07ef087c08ce0844088a06e507c306c1074f07d507e90823074d08e5084809f6080b07e608f706f708230a03078b072507fa07c208ca08c706d60865083c08cf07d708c607a0082f0889065f0879080e0733074206de0898065e07810903086b0980084007b3088d07ce07b9079706f907b70705091b071b07db08d7093408da08b107f9084d090c08ce0879084a08f508bb065a07f50990089d07e507c6085908cd084e08f30801076208ab065407f206de086a0813070406c7071c0837083709320769091b0647082f072208e1074a0767079a073208ca082e0881086507e1087c07fe083c08d7089a08db0757085b0720078a076907dd07370871085707e90863088e07b4085707b1080806fb07f30668080607c8094908bb0834076307a606e9083a0793090b094c073407d0092508b808bb0722073b0923078507bb080407ff087807de08d0072e08ce07f3076e07e308c207e707930888073006f80847084b0886087807a308c70854079c08410743079d07a107e7073f082b06c107c8072a08ab07ad081f0818080a09b5079d090d0884067a080c096507060763086009b1083e081c06c809440840096207e007fb07f0072f09ae07f7079f08d4076e085e077707ca074908c90799080e08f10750079e080307ef06da075d085b0872079f07ff07b5076e08c3095c075c091406e806980a78077c075408190880078c08bd07ef087a078b0828067d0791079207a10871083c087808da07df07ff086b0808063d08700837082207ba074107ab07a0083108e90960076b08670874083b08bc087d07e00871087706d706f508870894075e086c073608120691090b06780884077707f00737076908260852078509e408c80748079f0860077e06c5073c0867092306f42cbd,
  0x7b608c90864069c06f4087e089708530729084c08c809a007c10737077d099e07b4078e0876083e0859068b07f508af08340883089e089e077e07a2070008270a80083d08d307a2090f088f08ba073a0928085b07f3085a0760088408f707cb088906a7073008640762076607740739087b07b907bb08c80842097c08c605f307ee070c07b708300798084b081d077607e306cf0849071e07dc071207cd07d907f8081606c70842093c082806ee082c0a0c07c9078507e0075809330787087a075709550732090d08eb07a708f90aa4074b07d4082708290865078b071d08ab073e096f076a082b0748099c08c6074106ef06bb0896072a085807b1080207d7083a0829076e06f9083908db086d07c609c207a707a007570819089c083d070d079a075b082e090807840725083708ab087a07f808b407a0060c06f70a2108c90763095b087407bf087a080e08c4097107870861086608c5067f098506c307cf08e807ed08cc08c208b408c807be070a0879080207c508f9092007ad08510646076e07e3084f08a1070c077c07f3089c079507fd079c063e08dc08d808dc08770727085608a908da06a5090408de08fc069a090707b50788079e082906e5081a064d088a07a008b2065d0a0d07f9076907c707e606c9080207da07d808130958089b07c607fa079807e3078b069a072106ea08a407f6074b082207f0064b084c07dd0712087607c908160814090808b808bc06810984080706c3073008060828075106a8087707c107ed079606ee07e9093707730794080b07d9089807de08b607ae077e07a7094508880711072f08870708081c085506b20787086208a50786079706ff08380796086b071607af05f209330725072508e608e0077907fe0842080d07fd08f807b20853077d0940093c073e0745082406df07f407d10798077107e007c90870076008c90983093f07ec084b06f3084b08dd08bc07c708d0077508c0093907cd08140883074b2cab,
  0x70f0811082808d1096f082108bc071b0822088a09e108eb06c607ff0675083607e30839088c085e07e4081207b807a807fe082007be07ef0871072906bd085b07d207b60883092408e108db08c507d20707076a095a0885092d06810748072807d905d007d2085507d107e1086d079e0842076d089408d2092107530962081a07ec080a083908480789080906fc07f7075e08e70869071c097708cc07a6096b085308cb07850733085208bd086507430819084f07d407e30844074307670904081d07d80883080b080009140880087d0927086f095207b8084e081d08af08ea07ac078307a107690819098d087e07a2079a0891075d085307ff07bc0a7e06e90790063d080e06f407b607eb0a2308c007e3080a079408a80859081f08ae06f508dc07810822077c0830077308bc08be0875087607f8073c08df06bd080907b807da07b3083707f3081a094e07cd07050834086c09e107d408f5080e0695087e085807ab086a07a4073a099007c4075907a80796085c07e207eb079a088206d7084d07de07ff07b70768084c087108bd0867075d07b307dd077b0878088508c9078e0800081e07f1084307cc073d08c9076f07c5082c07490819083d085e071b085e0a060857083a07a0085b08880920089b08f3074b0942076a084c082c07d70795071e08cf080b0837081e07460781080807fa08ad0776085608800778085f0840070b06f50742083406b2087108000835083106e808a707b706dd07ed08a2084c07cd07b4086d08ac08170894084807a107c70745083008ba08380851083809090867083a079f086b07b1070a081d079f075508e0071e0863092b06c207fc080907bb073e08a008a806b809560868073c078f07d508eb07f507b4081808a9083406c0084d081d07e5079108a908fe086b07af0831091c0878074306cf07f2093707b307ab089a07ec094908d208a0080b078d06db07d207b8076d08d107f30828076007f80785086f2d02,
  0x7eb093f0864084e07d50720088a077806c407c706ad0663086d080a095c086e07a4082b088d08af081f06f5084c07cd073e082f07a908c20897074d0869082606d4082a0824076508d8083e082f083a06b6082a07fe07ac0706087207df08570956080b07a8074c08a208d1086d07ce087408df080e072f077607a70775077607bb084307d7082908070789085108540845083a089107c1080c093107d90763074106dd07b0070e06df07e507d3078807e60810075c07c007de09b9069f0899088f088008bf072d084007b4089b08ce083907c30861085506f307260826078d06bb087e0843081907b907e9079f08ed07bf06c1088f0907090d0853080c0729080707e30795079906c5089b079c07cc077d072f07d40764072b0968084e06c008ae06c1088a07f107980875081b08de0889091d07aa08e4074408d6083d073007fc07720671092607f907c0073406e8096507a107b007d20825075207dd0825083e064606cb092e079f06ac08a60875071607da08b9080c0881079506e507f6069a07260815071307b30906087007ce08820883079708e008830859081207e40866088f07df0846076e071608d7072a0943076208310850096e087f055407dc076408c407c60727091106ee082f08dd06df089e09130886085d082f080007ea083d081e076e0741083107b708df08a707f3085c07ef082a0845088d06bf08ec095107c20865076f082e07fc06f40816074906dd0796076e08710761082607ca077607fd074f07fc0777079a0885086807e60924078908a405f808b7077e075807ff06f4074908e607200a3607d1077f086006e9075207e707c608b1072d082107d7066f081308cf073108bb0887086c096e08ad07af086d074b08ab083f093d095f07b9078a08e2083e06b807ad0929079e077808c3083807ff07c806c908170713076707d90816081a070606b0084e072706e008650805083f064c098a088c0789073107d608822cb7,
  0x787082607a5071307f80889089d07c306ef08b006dd08c10814080307b40761088506a7075507f4083e07b6074b07d006bf080909b808c3076c087a07a0074007a308b2078106e3076e078c08080899085e0a02075a07e60820090607d10747090708b3087608ea0915076108e3090a088506eb0867078f09ec0810081e09ce08c1080b07de07780707088e0838076f08d5082107200791087408b908c307e906d707ce084b084107e1086408580789082606cf07d0090607ca08c2095a08c4086e0838088007b4083a07490757084007150858080909c1079008c6069d096e080f0829082c06c507a908b007ee0813071108820859091f076f07de087909380859089206e90829072c089a08a3082607eb07a008b708cd06ab08210852062e07e3093e09470853086108d9079c06f6071e08b9097d093808a507d3089d08dc084f0808089e07bf09890783088b07ca081208e1089d08360717088e082308f807b907fb0762085b07d20821079a08150906071b083f0a1807750857082807ab070b078f07a2074f08f107b0080807b6077d0953084e08f10766080f07d50970073c08010815084806f30871073507dd074207d8084c07fc08ca06f6086e079908740911072c07dd07160802071f083108a5079508a507cf07a40881087206fb074e07e7094806ba06d6074608e006e2094209f206f307b907fe07b1078508ca06f3076a067a080f07c909a9080a07b409340880094109d4069f07d6079309cb06da06cc06b5071607c4088c089007c307ae06fb080d086c082908e90725075e07f307420800072a06da06dd08a1084d086307c007a007ab065608b40813068309b1062f07b4070d073008c9076c0925083e06ef08e8082308b708c4084d080906f207a6083f076707d7095e0762088907e707ae0787078a07cb082f073d075509040863084e07e007b7079706bb0892079406c20744084f07e20a60077407ba085b07a107d02c90,
  0x7e908fe08220799089b0834087107f9081b079906b70813070a0810077007da0707073208bc085b09f80847093e085307b007ef07f00947079408f10799082d06f308bb0750070207e508a808470791081f089d08a508e608ca084b0801085b077307dc083609f1072e088207f908e908cb0847081107f5084c07ea07dd07ac08390831088a07cc0894068208ef07e50857086d08a6082f078d07840833074507af088207c107cd0900081b08ca0815076207650892064e073b093608cc07bf09030713089c0867099d05bb06fd08440839073e08340990086509de089207f6083507840927073107c508cc079c077c08a907b8076c07cf078706cf07ce08550882083e08e608c808490873084f0815082807f607220848084c085f07e8082808ad077207ca07d7095d08700877077c0800081107b30775076e075608700821075e06eb080007dd06fa0995074f0a020824090c06ef086e07da07eb075606d30837090007a50753086608a2079707150799078d079005de07a10751087207900918078c0755077e075206be080307d006e806e608ff08bd0756079a079506e9076407f908c8076408af0736077b078808bb08de079f078708250731083908940848071106fd091507c3086e088107e8081a07ea08da082e0a180878078b084807e2083407e7078207750771074406dc087a08790816082d092e086307f2096b07a107c507ec083907c4082408f00724084708cf06d5084d08e2075c07f207540801084d07bb087c07a507e408c207b408660803086008fd074a0797060f0871087d0845082b070408ad08f8077906ee073e07eb0904082406900a56083c083d07b107e908430758060207e5075708ba08e806e008b707df07af07fe081908cb07bf07ca081c08d508ac0869091e0850087007fc084407af08b5085708b807b50753084107c40809082c078606580876088807ba074b072f08a30903079a07f7069c08ae2c94,
  0x7fc07d7078408a007b708a1091208c2088907c3079708cd0768081c0814074e08170897069f082a077b081f0824084a078407f907a20816070c07f308b807d4083706cc068a090506d4080f090c0943087c07a8080808a1082408ac078307d30889086d08ac088807be095508ae07d406f707d8066d078b08d30787065a06cc073307ed0866080a06fc0742094e070b06d507b705bf07e909760799089d07f8063a078407eb07870767070a0644075d084606eb0921079a07c807cb076d082a07cd07ff07c0075e080c081f0735075b0770096a07e705da08b7082808a207de079b07a60845080907fd0736077f071b08ae0779095306c407f30868075106cf079806db07a2084d08af088b0847075c08a508a3076106ba089f071f0796064b07b10753081e07e606e706650832081408d2085907b8090f08c507ad087b080d09720860083a06e1097b073a074b0871085607c0072308dc087e08d408d3076e08160893078e0742068e08d807e60802092d081607260779089a07fa09ca0a75076907eb07c9073606ac097c073b099108930748088e080e082d073306ef08aa080608d907a8071b072e070d07f506fa0a1007ae0869064608bf07f006d806d50710093e075106ed084a084b065a0727088f077e06e9088a0888088708d807fa07cf098d07f807110781070406da0924090906ac08c608db06f3078308e90886087008a0089f07c107ce08400878082a084207f5096a0911086907ef08e606cd086606da07c307fc081407e008f606450941087e07130999067607ae06ed070e089a07d608470722085d079d08a207ad06e908d10599082c07a4080d0988082a08fb083b0760070307570789084a073c07e2087307fa08b108fd081108a2077305cb086a075c06da06ec07a708170858086a07bb084107bc08c4077e07a6074407f9089308220843076608f807f108570855084c06d7095c09b90927096e074509492c8d,
  0x8a409b40873076f07da068f0963072d093a072a084407b6087406e7092d07a308a507ee07d908ef0967084d086e077907c8066b0930074407b807a20858089508a90950086c078708cb0903085d09950796088c07bd07fe081d071207be0739091b07b80827081f06c5091207ba089f087208c6082a07cd09570843064807f3076f0903085b082807e308910779063807d408aa08b1080606c4084a07d30874074c07c808cb0953079b074c080a080e0789093207ad0902076308b4088a08e507e1093907b9078907c508200789077e085b087007e107ba087207f50971070e099606fb091007d6080907100837093b06be07b506ae07e708be08dd0803081a081507fa07cd0623085708790760071e0748088f0717081106bc08a0075108c4090d07a40829080f06f5091407e00890075d077c087607cc08e60872086d082b083c06c507c707d806fd081006ea0928088e0750084e091b076607d607c0089606b2088a08a908d508b9073207c80779089d09bc082105fd08f308d106f2081f07f707a6071c082b087007f1079e0873078f07f50707081707d606bf07e507f508a608290865096308480780082d072e08d3088e076d087507e5083e08b607cf07db076f0739096b07ee08340907080c081206f9082607a206d408a307ec0815083f0874072c06ca0824086f058c072607e308fb080909b60734082607e2070f07c107e1075607fb06e007d2079607d0066f07dc081208ea0a37064109460864094507af0858088e0884089607a508b20796076a093c0752077f07d9080d078c08220873074e081309130898074b071008c4080a08d507d20848091007e30784083d07ee081e07ab06a7093d08f508c6088807f8076c077c0730072008d807d707f407de06e80874075605f2081a08d5080d087f0777081c07f707a80707075007a3085e086807a6080007cd082807890732084b091107190842079a0714078b2ca8,
  0x6c809cf068c0869083d07b306ed079d07b6089b07bd086b07a0079e079408100898085206e3083307c20792083507d708ae06160811078c080507ff07e5084a08e5072907bb092a079a091d07150643089608c607f8074d08a308d808260878080007a3067c07d5068b09a307d0061c08650720066c06e70826087908b706ef072707c007f307b407060741081e08cf0666094709520778073307bb0768067d06d407c0078007ef080907fd08b607a7077d08c30825078806ef08b8070108a1081c076907d3087d074306e107ec089109310789081307130961075e08fc0798078c079208cf07b308de0823086b078907f507a80730080a08710872097f08c108e707ef068207b206cf07de08800941084407cd080508ba08a70918080c07d8071a078706e407b2070f086d075807980854078208bd075d08d60777092307bd08b008d707ab082b07ad0890064b06ee07f60872072907d3069b077c076508b90857081f08cc08cd075107f5091909540805073a089607ed0779080c087809410880085a07b2093008090895085d07a407fe075107b9072f069e088507c2080e072d08eb07c607ba08190797085a08c1082a0710091208ef0886079607ea086206e906670712073307d30773079f0883076a0790088907a0085508ac0945073f06c5080b07eb079507ac085807c7093208af07cb07c407730829083f07f2075c07d4060c08c407bc07ba08cb07fe087d08a207c5081e070c07df07db075e0821075f09bb0824080c0952090108da07ee077c079208800852071d0834084e07d5077a0752085a07e908e9085c07a1072d071209270812090d0910087508d407b007c30873084f077f07a407e408860825084f085e076407fe0845088907d707c907ba083207da092707bf08e50953088a081907a0076f07ed083407b107cc071e08f1081508b2085808310742082906c007c508f70929090808f507fa082c2cd4,
  0x72207d308dc06610940073b083e07130731091e0816090f07e507c507ec07a307af0864082b076207de087907820858070d087f08970842090408cd071707c4080b091c081705d2084a0868076c08c9083007e106d507a806f307fd07ba088907ce083c08c0084d07af07820902063108cc06df08fe08bd06d407d407fa07b707060893087507970846084007ed07070842078208c3086c083708410903094e0918079907ca083d09ce092607f6083d076206bf07800740096107b106fd0910074b0824081b08400787083907d2061e080a089607d507950771078208880877082f06da07b3077f084307a907a308560848097e0862087c07f4089e0765077a07db0799069f09280776074308b1066a066806fe070c081d06bd071e07e308a5092708220a08077a08ea07db081407b106ee073506d8083f08b907430654090d076c075906f607d7072b089b06d906f20789091e06fc06930825091607e107eb093807d307b508d5079007ed0983083a07fb08ae06df0798081008c80943089907f8098206b0077c07a206b807f105ec07f8074208a907ef07c806b8079c074b0956075e08a8085708e9086008bd08da07a8081c076407f1071808de0747081408500799073208a7076d099807ee08e507fd06b1073d07620672087a07d50692072e084d0868087506aa0750089a0719082d083007910729086e07ff078c083e085b08020745088e0803082b07bc07b90953081707dd07d6074508870821074a080e083c060107d507d007eb087306ef07ee07ee077308290769091d07a308700985088908630764072307e1089808d5090e089c08ed08ae084e07f20979080f073807e307c708c8082608b708d0070407a807d908b906b106ca07a706f9086e078b07cd08c807ea080c080409c3081f091f0715072c087c05f208e908b10855081707d707c007490871079a089308ac07b60718082b07ee07e606c02c68,
  0x877078608c106ea07c50725083808eb07b706a807c107880863074707f5099f08cf08d4083e07bf072e079d06e9083d07d20812079e08ec081c089a0919083c080808cc081907be07ac079407de06fc079e064508a7082408a40831073709b1068d07fd07a308df06ea08fb070906cc0943073806f406b0071c09cf07e908d9075508f3086807e2079807e6083c08350793089808c7079c07ee07c1087608b60830081307e608720824092f08e4087607b208f308b70820085c073a074107ab0746080f07eb077407b90808080006980756074a077709bf077b075f08190866089a07d507fe08ec08640712083508ff0764077e08e308d8082d088b07aa089b07c607bf0826070d088d07b2067d074a074b091e095a0804089407a308ff080e08db06ed07f907db07350848088108c108340910075b077b08d106e606be094a07f30877080e08b106f9073307bb07c00805069807e8086408b608cd0779088d0774078d0702085b08190720089d0756065907c208210835082d072208910709070c087307d80742083707c90a1d07f5082707d7088c082708dd06e2095608b206c5069008d4082b081f070a08aa07f707db079b07b8094f080d07ba070f080108870953094507fa088d068807bb082d094c06bc0958087d08f608e807eb08500764087607c5080f0900073b07c108fa07be06b907a0077e094b0821078a07a908b1098e078d08cc08cd072c07e7096c077d076a06f2079307d107fe088e06f708f0084c080b084e07d907c008e008fb078607f407970758070a08c50931087808a107bf08c307fd08350848071d082f071e08e80852093107e40768070107be07f107d6089707bd0864072407e407e209d4087906d3089108120868075a07eb09b207970850074207ca077f08cd07bd086e075607d9083507ba07c7067507b7080b09170807090f088f081a07d7077a0733073d0918078406cd2c8a,
  0x7de08ff07ef08be082707d9073a07b108f107ec0787085b08d0082e0839077c0790091d099d08430794099f0790084007e708b909ba0761084f06fd08ac0850084808ef07ac072e06f308490812082207f5086908cd0795085108870713085d08c40856069a0796077c0766088d06c107eb07470834086b070306f607e0093c0974089f07cc07fb0853079d08cf08c207bf08e908b5093707b30953085d0948091508e307a607fd083806ff087307ba07670816085a08b40918080e071a076508e4095107b0093507f207d3072707a909fa0a4d085207a307fa082d082107b70759084908c20967076306e8067a0636087506df0813078408840920079c08de076d08c707e5082607c0079e085307f308aa08a808b7079108ca083208a80873089e08320817080907b5082a081d0811066506db08500716089c06fd08370895082e0808078706f407f8078a08f808f8084d07720728082b073a08a306e107d00896083e068008e9094a088d078d07b907a306b0094e08c1077e090e07ec092507cc071008ac07f907ac078f0885076b074307940859086f062808ce080708370842073a084f0866081e09ef07f3098e068807a2069808e408fa0891083e08e4076107e3093a06a2082006ea07a107ae082807fd071707d508c808bb088905e40722083d07ee0864073608af085b076e074508d706e606a608150803082208d307db07ca088b08b40806077807d808fa0892076008e907a80865075c08360819091707b508ec083207f6082b081f0911070a07c207b907d6077308ec06a908a8087a0765088c082e070708fb06f006f2087d08ba07c0083a0897089c079308c6081508b4081e0909086c08c0077b08530998078d07b1074906e308cb0862078c07ea079708a306c3074f082b086a07a80701076408ca0877086007b5094f0753070e097e07e807e707fb08b80794081c097e0787078b08b02c8b,
  0x7e7074a0929088e081b0792081207c30738073e0876085907a3079c0851080a0854071d0855067007da079a078a082f0801088b093306c2062d07dd071307ea0887086506e7080a084907b0074e07d0096f078a08470658080b07b80892080e07130792080706e7075a06df08c508d008e007e3087506d907750773084107f8064b07c507ec092509e7091d085c0779084e084a08070874084908910678080e06a70803078808ee0751080508800710074f07f9067606f80963088c082107f2086608a7080e08790658088d07e2077508ca076d08ba089d0660082107b409e90795084706f7079407e5082f06bd087208f3073906a307cc07fd07f60883088b071a094c07a207b00645077b07f507b808e9087907cf075b076b06db06c107ae0825081b088a065d095c08bc082807cf0846093807d5081a06410802085007e408de07fd09dc07c8081806660898087006d507f5077f0879089008b50796080e08ab078b09520818081c06a5064c084a090d087e083a079b0782071507e308ae06ae078707f8078108200843070b06d108df080106f007a808bf07e6070c083e0750066908ba081306d308d806e1086407ce074c08af08660847094c083407a80825079c0806077406e40836089d085808ac08d1085f07b9070e074207f6077407d6089e07fe083307a208bc070b080307a209e50734079e0674079d07ca087a086007fa06f8079d074a08b5079c06aa07170787082007f00882086c07520782090f086907f105ce06fb081d07630785088807d407c009b1095a08710a28095d088506f6086d070d0710088c072f083807ea0660073f07a8069f07de0946075e07d908e30820082607f00851070f08c3081f077907c206c6073107af073907ad06f8076908e907e90945073a07a90688094507e0073d0701074908f4080e079808060717083a07a70773062a063a0959073908ca07d42c73,
  0x84d0706082c0765094507e9080b07220726090c089e09270841075506f807d807cc07e90894079106ef083608d4090b083806c3071607d308ad07bf0791075207f007ff06540ab208ad077e08f3089d09e007a0082d0873079a087c08720754083b069c073d093b0827064707dc08cf08ba087b080b079a0911081008b2083c075b072b099c089b0816077f07a6075d096008430832083008a807e307c7081207a6074b07be07cc074e08c707d407e507f2087608410727069e070c091307a3066606f5082307860739092b082a092d069107aa0780064f07e106f408080885084d069c072207eb09190909080b0741074f08e307c508b80860087807e0085c07d808ec06f1081c091407a9097908e80a9007a307e0090708f306e607a9087e077909580844091d079a066607d6068e0888070607c10759092807680914082f072c085d08c7072f07e009100863081c07380751084107f307b80903077b080b07c7082106ff087e06390894075707f007c507ed08a5092906f4092e07b908af0759068308e506b506e2079806fa081e07e807ad07bc091906e70782091a09a508a107fe08530778089707c906e6088a093806fb082807f0074a079f09040725085907530838073208e707210671072908b107c607360804086807f207b3081b07b5063c09ce074e072e077c081d083a0844084a075f06f2073a074c0785082008b6082f078a075707fd0745086d079108b5088807d30715089b0909083107ad07f90729070c091d06fa079707ca06e0059f08e3086109750785088407c9072d0859093907850839091b0698080707ce093e08570682062907f2078e0742098509dc0923079a0806097206ee08c6077907a8084c075908ff06a808aa08b90739086d082c0777094709c9096c0698081f074606fe088608770818087207e3071e07fd073a087d082007d7095508ee083b080108032cc0,
  0x6bf07870980072d085008550856085907ec08b207e2088e086a08f3080d076b087f08bf07c7080f07d9089e07050864090008d5085209210823076706e607a10843076e06e8097b096f06de0787074107f307ff08c107be0819074c0757085b089906c308b207ca0986082c0880077609ca075f07cd083906fe07f708930885072607af08bf07cb082308e208c7090e078007a408dd07860a0a07af084e0938080f07f40868077108ae07b8086908ee0a680719071a07f0083a0730092a0766088f06d408210740084808c8098d08b5089308c308dd08f4078f08d5075507fb0790076806a307f10836094f07040975086f0872083b08d2080a083607cc08c4082d076007a1080c0717081b094d0930083608a607ef07ce077b083008ca08b707ec0602076908b80775088707b608aa0893075e07d807be0875081008560677097008c4067206dd06810817089307430725079c07a7090608c60867084007bf09df07bb066f08d908d2072d075c0712074d078c07e1088707ac090409d706f607e3083b073b084b087007c007b508c5075907d908a80997079809090829079408a5077f08520740086109a9089e08b10834084f07b0082c06aa08cf07d8085d07b4082507a8084708f307ed093b064f06d6082d0850093908810865091d083108ca06a808f8082e08c2081207e207b9084c0896080906f7095806dc08d2080007a608c5075c085f08f1084f08ce07c50913095007c0082406ba08b007dc078f08cf079306e5088305fb06b70869076606ea081608bd08a806a808b3095c077f0722086507c208bc072d081a07d707e10870082b074607bf07c2088f07fc08e408f50741094a0807080208a807af0742066707f6087a081507dd074f06bf083c08f407da0876079006c2070d07de0a2c07fd087b08d907740885088b083c078007090904077707420877076506dc06fc080b2cb2,
  0x7ce07dd065807d6079e07eb084e0945078308f408ae084206e1089908db0749087d0826083608b5070807a1086a071408af0673088008c207d6075c088a07b6089308ab088a075508fe087e081b078c0899086806b4077b07da084e08450805090007b9077809640844094308810753083b082c07f808ba06c6091c080f0924074f06ed082608c3083707ce087707c2078c082e0765084e0766077907c6088207e1073b086e07550880078c079e08da06b406c308ae07ca0810088507ed089a07e507c5082c09090865076b0901072b086408f208600828080a07ad0714078d07f307e30876065a06bd071707cb083a080e0839086707fe08f40851081208a9065d071a0791070506d508c106c607c9083406d80792091006a5076a073c0805084f06dc078c0873080a082d0716094308ab088906b808d6079a0843089606ad084b07b307b107ca05e107780818089a089f08a3075c0940084a08a307e90756076c083b084b07db07ff06df087808af081408200734078d07d4076e093208dd088c081a079708be08cf087207c207a608d207a4085e085b070208af0772085707be090607f007c107e409810790079907350671074608730752084b0677078607f2075707eb0912078107700831091207be0830084d089c085907fa07e9073d072c08b8089808570747089607ae07ad073e08f807d106c30682091c082508740804079908d1082808930731075806eb080a084f070607f507c70866085608b407ca07970898070507ae08eb073c091c0799099308630830086707780747082708e008f1076008b9077707d907d207dd077706b60705092908420831075807160781070b08a0088d075407cb08b807e508c507a708de0849087f08680784072108390806083d0899078d08290842073107e5088c07bf081e081a074a088b073c07f307db08180941073808cb065607c72cdc,
  0x8ee091908f4078108ac08670711080107640679082c07f6085c074c06bb0888081107d308eb071e089c0753079e097a07eb06e0083309250825078707c30623088108de077908e608860793071f0732062408af07a408f80940085c063208650781079e075b07960791087008c9081607e807c307aa0790085306a7082707c208c607e7080a08d108e106ff08d40861066c084808a70889082306f608cb0829075108cf090907d007b30832083809a8077007a807c00764071308680780075609a807ec091007a6084607d60795092207d10851094d08b4079e077b081c083e0719062007ad06f3081c0798099608020961068b07f006af0753084907e70851077c06cc08d207a107ab07fc0777091806c7077d076a09500842089807e2094f083507f1084e081a07dd08090690079e078507ff0750082d089607d508c908d30878085707a208b7064b073006a0089506fd07cd084407000817079a0840085d078e074309130888089a085308a40823080e088a0783074a097e071b06c3086707bb0811092b07f909ba076d07100a7108290858071108c5090a0864076607e806c40841077107ad08950885081a08670925081a07d608150839087d08e707a10771074c0822089306ba086d081808a80720083107d306d10985087e084e08d907b707d2070b084608ed082308c50806085c06f70869081e087307c70872090f084f081008e807b50804084d069d083f08850864083407ba08af07b7086e08010874097e07bb07ad07b10740076007ee07810847086d062d07d906e8089d073708e706e8086b081a089507ad07b5086e085307540929087509dc08210868085b064f08c207be08780911077e08f10936076d08b607cf082a0a1e075b07f7072f081d073e092908ab07260712067c08a7077b07b107a90748081207cc075d078c080d081f07b107a308f60881081a2cc9,
  0x7ea078b07ba078208740934076c081f07a807d50650072607ab073e089607b0067f07cd07a50816083008d8077908b507a1076b07d20858083a0725078f073f07c3071a08da0854089f07f0064d08ca083d094708510798080d070806b9075107f707f8083f080a07b7086b085d07ff075707d106b70655096007c6086c078f0809072e080e08550785077807f107dc085807bb08770862089b072c070e0664072306ec08df07e3071f072f06c908320878079c07940a5406be069308b70736082f0842084a076b09ff064a085007ca095e0858081707e707120837080208bc07650767086f084207a30784082009150825084a073207ad074f0849071f086407ff086307f308f207fe07ec092b0767071209710855075306ba06c4076a078707a607ab079e061708600792085b0747081b080607cf089a08f00970079e0733085308230889089807020687070808700a04073d0683087808fb08a20842077408ac071e06d3072508130730074d06d7076a08110768080c090c0715083208ae083f0746082309e508b70810071807e6086c06050851083c086d0753086107ea080d099507e808620731085f0716077908dc0787087406ab08ef0848077e07aa093b08ec074908760726076408e1073108950808090708f507ca089808fb089f08bf078e07bf07f3076007ad0801084f0789081b078508b00947084807fb08e1074f07ae0782087108570858088a0839077b075708d3073c074e07b607a4089d088208d707e70650086c07a50877084707c7072308ea06b707eb06f30727068b088e073e085d06c8089308ad09120849085c0865076507b00811082e0893071407bf078608a207d206b7081d080607a907a5087a06c1085a0899080008cf085807bc09f108dd086e07f8069d07b907c6080d095407de080d071308d408b0086007f608ed07d70728086407f82c9c,
  0x8a3081307910672074307d00796088207c606b108dc07aa0775082b0895088c08cc069f077b06c808d608e70936072f086b08e20739063906fd088e070d08b408150804093f0808070b079d07c70699077c079507e90672083c0876082d0866084407f4077a0763081207dd073e095a07a507b908600721089b070b07f80720074508830876072d081e07070930074b0694078d089b07fb09280724091b0899089f08020789099e08c907650740081609e308ad07dd0778080007f30922078607dc090e08160944079107e9089d07ba0a25087f09190955083908c607c008250813074407b407d6086108240670080a088207b00774090a084a08760840094507a8084808d0086407de0701070d08300801085d060e068a08c5069907aa082f06fc079808640757084d07380678081507c307c208220869074b08e308440753080d081408d20927086107d308df083407a008110725080907d407dd0764089305d106cf081b083607b508620a66073d086c0800073808280914081a07f807c107eb0823075b074d0834097e0770081808460712085b0a400813081d07e0088a087b07b30743089008b70709076507ca079308320a2009b90a5207b9084507a90878081a061407ef07cc081508e80811070408a3088007980870084907d9072807490810075808c0099e07c806ba07d1079e08d5084507a407690a0d076f08e807ee082d0698076a07050808088c07c4089307b6074405ee07f60839081807220794068d0835082908bf08c906fe088f0694075b0899072f083d090c081908f7079506ca073e07a207200747060b083e07ba082e07f908bf07b008ca093808c907ad07d907ad09e506b80945079308ba08b407ac07f2082c087b0727080508c108ea0884085e07c4090308da07c108d20713087108f7079809a307d106c20884064007ff0842093e08022c86,
  0x8230828078408b9086007d20986089308d9088f07e408500653091a07dc070908630733082507ea0810087f07fd084e07db06f00822087a06d1094c0750082e0939071509800792085a08830881080608dc07010856080408a506b9078f081c07af09bf07ba0825092c086808b70787086f0754082008d00838095808370873076206e407d206dd088c08c10652069c07fa090a065b08260781081b079f068008ee08b708250894073207b709870703087706f5091c083407a8080508dc07640877085807b8081a0779071c0860078f080c0742071308a3093b071107a1086708600838087e073c06cf074c07b3079b0874084d08c107a30889089e0902076e08cf080d06da06b30800086507b307070933082207c8083a078607ef08e307f4070a073e080208e40761077807ab0823086207790728082406f6084d05fe07170783071808d907f4088307060758089608020750089808b606d20878075007ca084e086007a2080e0877081b08650791090208cf0746088e08a4084d08f408910775073e084608c6062209c5074b08d20879087507f1081b07c508eb07500731088f08a30998087607ad07e507a308970740079c094c08b80745074008b107a8082b0879078107c90884068b092106a0070a073009a30839074e0889082108810812081906e70881076207d707d107110799086f088a08380905092506d6088206e507e4071b07d0074707c80886077f086206d8095c074307e4076e07be069907b50719084d07d20861081209040704093407f90821070707100872078f094f08570798082808a609ff07c608480820083a072907dd0869082e074408f207fd08d107cc081f0895088207d708850898083d0738074e07bf07fb082607b1087d0869076f076407b3095c088e086e08b1073306fb0797081608a7089908af07c3062f071107c607392cc3,
  0x8350684087d06f407a40972088c07ea07a6082308ab07ed086d077a06bf0827078e07a3071308a1079608a506720738081a083307e0079308da082007c9071b0877074f087e08f307fa07ca08cd07b1078f09550743087307cc07be082f08120795091a088108760876086106a608f6060a07f707d007fd08fc08d007e9089108920873085e099b0798095207af083008250777083d08cc06f8082406e607ff07ab08700871083508a808c9097807b60827093407cc08c2067d06d9075e07710804092a077307bf06a6080606c408200750083a085607f308f1073b068f0912077d074a072309150832093208b60951081f084e093006c80836088308230804096307e80781079b087b066f082c084a08b008d007ab06f507bd0860088f07a0077c084608bb07c40816092308ea071d0817078508d10810071907990728065a091007a5093407a706dd078507ce08790890088f07a606fe070907c008d6070c08a809db088807f80819081307a2090209ba089106d0074c082706da072507da083207b507ef0818083608830833075e07b30950080709b7088906c7083907db082d06ed08b10969076a070f07e2078c08c4098b07420817094e09b308a509a2089007f006fb073b080e07d108e20713087d08c8088308a1082b085608d90857090d079c0844094608dc08bc08a6078907d608790828073e0869084e084c087907c9078b074f08fe09ce07920710080b084706fb086308c5072907d0087f097a073d07d107b3083e07b0096a077d075b07920829085707c706d9082b080108b6097f08f20746089507b4084108010766081d07d6083208aa06d0085d0942081f089f06c8088a08d90793083d07bc077a08bb097708f408d8080607d0073207260728086f083408240695084206dc08ec085d085c084306d5077c0812086806b807eb080208432c84,
  0x74c087e081b07dd08a6080707440803086f063f08fc071608630750076506c907fa093907d807c606f5075f073e09d807eb081008790946068d084d081407c2080d07ac07c7076a093a0747069508070741083608ec097907dc08ee079d084f07cb084e084a0833083a06be08a30851071c08ef0797072308a708080864094107d0075d079007d007280893080007950830080709550913077208ed0893085208a90725083507c90880074c08750815080207e00801086d07e207a0086108c6078207b6083a06f007390675088207e50764089a0729093e091d07ec074c071d082d0862086907db0790074207f6080b068b08b8075f0806079107af08ca075308ca06e8082d0817090a087808bd08c608b70860082e084b0811085f08460740085d081f0822085607aa08ba07ca05e6091d081f078809af08b608a707eb08350868091707520831097007e307f90883090408fe080308b907d8089509770728068a07500744077b08bc081c081c0835070006a406bc07bb0896084f0848087e07d207930828072f082808e20757083e0832076b085f0752070107e806c706d8091d075a070c074306b3090f08d908ed077a087e092107d8088d0643077408e8089f078408ae078b086f085f085e0831079c08c6078e06c3091b0800086506fb069c0922071e07d00934091f08e10785091807e00686088e071607f309cf08880840098506e708bb094007a507d30894089607ed072e0822071508a20814074407ea077a08ba081f0882087b0833078c083c071707de082207d606f808f9074c089a081408ee07f60824081a084307bc08d00919071a08c5065b07f7080a07d0076d07f207a909ca060a07dc074c088608ea082706e908880718077707cb07c907d30860089107cc085c08c407c1095507b707a6069b07e40703076a084407b007b008032ce8,
  0x79e080d07a307e207a008f406f4071808ff082507b009f506cb075b0737086608330856084f092b07d8085107c406fd08790773094d089a076a0985086608cd07da0762075507f1071e070d080707d0074e079307fc0682082108e208b50991087607db07b2082a079407b90731086707e708a507a1089f077d09b609be082d077208ed0715075b07dd07de06170877096b08b2097207ad07d0087e0708080009be07b3069806fa06d808c108b10787073e07be07830784063108a908f60854084c06f907a9079307e707430889080d06b207b608a1077a071708b4085d081c086f086e08a307d0090f06be088507e2070807c3077d0803078809a7076d0697076e0855073e083d07bf08a508aa072108d807eb07eb07dc07f907cd095309ae062307ec076008ba07fa07f107520843089306d706d408c9077f07f10712077007ea07ce07210730080e08210812077f084d06c108ec084709d106d908e80883076a093c087908aa06b906e3090c08b00a0d080c064a082506c808c307a407170898073c07840711092108fb064107f20897076a07f008cd071c07e9071c08200850061306cd06dc07a7086c088c06e907b807f0081707dc089108de07af0691085e090507f507fe07ae092a074108b008ce0804082e065007fe084a06f0079107b6083207b107880747092308130861087608e807fa08c5090708710748080108ee0908070b07780897093c087507e308f4084606fd0744074107c709180810067b085e088a087b06dd07e8070a061d08dc08550766085e06bd06dc0827082d0798086e08780924081c074c072108d1066508c3089708ce080c08c608b007b2084c07e00854091d07b907a8084b08ba080b07000922093206ff0743084007c508cb07920816088d084e092a08780897083108ee077c067a0864077f08f108ec073d2c86,
  0x81807b7096d07f8075a07930758075d070407bd0855094707bb0923080e08b60828087e07eb08330787079208d108ea08bb07fb07cf0774076b08260787071308ab08e4097208fb08a8081a09bd079908a107ab076e081807c209cc05f508dc092f09ae07c206e707fc0688055607ab0879093507ec06ec0779080f076d081e0837089d07e808380879082b06eb070707ce075d088907a4093f08950882087b07ca07e906bf075407df06de08e20827079207ed06a0085807950749080e08e50759080706d008a2078707a3089a06b40887085508c108cb076d08ec0813085008c907b3087f08de0763081c080707be084c06b5080e074b0a52089907cb06870881079a09080813082506ed06a607a2082b084b09c9077a078b082b08c0087d06d8087207e8071e080f0739078508b508920784060b07e90833081307a4094507a408b1089e074208980723079908f3072105d50874089406c507ac08b408d8073c0819072f080e09b9092007f407ac085f0843096e08e908fa0776079b065607db085209d3081909680949069f08c107a8063007fd08ad08f9078e08b5085506d706f40732079e06f3083c080907cc08ec0826081b075b07e2079f07ef075006b60815064e060609000695089607f2065308100847080907f408a8076e081b07b407e806800832088508bb07a60713079e08f50758084107f1087208e3089506b506f7080c08e80829087e092107e3092807c4085606970908086b076508490865077706ec08bb08b207d807da08770786087907e8079406bb079a0943080608ea08f4086108c1083d08290617076407f907bc070208dc089b08b407e3076a074808e1083308e206d40846082d073807c40859092b09770864077708a30895091307dd0834089608a50945080c082807ad0784090d08f50870080407fd079b2c3a,
  0x88e097d0903073007050875068c0759071b074f07f3083607dc0929076208d2089908180863073608c7072407f70941084b080d084507d208ea07330753086d0828077b079f0865076506cb094c078107f507fa086f08ea09c2070a0692069b08f907a106b107b2091e086308df071807e007a3081a094b09e8087b077607ed07a60818085f087106f70846092008b30706083f086d077d07780825083906dd08450957087b0852089a0765086e070208b3080a08e1079007630836082d098d072d0975076b0791083706360876098607f9079b07ad085f085106cc07fd07690858085d084c06fc06cf08d9083c063d082606c7080807720769093c06ea08620880071308e7079c081d07f107e10909083909370764075508320826087808e8080f069008d80827090507f0085b08a008650861087007fe080506dd085d07d5072a088d0818079b080d06e007880777084a083c080407e606f4077a06a208e5084b087707a00909076207a506f106cb07ed0760075107e20a510719085709b208ad082706bf07de0775078408630744070608ed0873074d07cd0997083c0917071408cc086e07bb0852097e077409c70a1e088607f1082507a107d807f0086207e30842089507a509fe069e0823084407d8082d086b0718082007eb07e6089b096706d307a30a1608f807f80814084507ab084307e106d308f408d007f7073408350876085d08de064c08fc08d9079d07bb07a508ef06e508e508eb08ae09ef089e081008d30701077c079d07630886070907c207f807db080c08dc06850810076107b1078907e50a7009c506a307740839080b07320885082807d80878068308cc070e07e4087307fa0803072e0782075a07b9076a093e0840081d07ac0852077e08d5071205d107b4095507e308bf06fe08da07ae076a0879077b078e2cb6,
  0x732097707f907ab07ed06cb083d07810738082b07f207d8082a07d4085107fd075908720788080208e407a207aa076707f2096d06fe064e07db06e308c80761076709ea084f0993088a07ed090509a108f6082807f00877072708cb0745072d076a08e9086a0844072208ec0981071d075207cd07de081b07cb076408010719081c075e076107b6077d07bb08ad07be0781092308cc07b907fc087507ff075d060e0949076e089908d907c507c00831081208e406d0081306fb083a07a108bd07cf090007c408ea08bc0839082a093309e30632080a0894086b07e807040806060207ff076507f2085709cf096b06fc082a08c4077f078009f1073b0871073a077f074207c006ae07f1086e06ce07c8077b08ef07a307c308ab0883065908c70895080e07e6077c06b7082908570779078c0786088c079108e50794088108930832082d08f9074a07a9084707450940072806d108a4084a07bd0709092408e606c1087c08d5089f083908930744076c083c07da099807f20829085d073107c8072007a2081e074f0787067008c90844082408e407aa07c8082408d50840082a078308b6089207c308070815069b0a8207da0949073c07f1074908350809074a0887082108a1077d095d07830878088107940822080b096f076f0820086c08630780086506f4084d08eb08b907cc08d707e2079008510807069008f508e606f10a090853070408b007de075b071908cc074608f1082008c808cc074307b305d407fb077207a307c607ac08320710080107b2073506c6076708a608c108a507a2068f081607bd06bc0665081508cc07b90836080f079307cc091d08670707088c07f806a107fc0902074f0806089207a907ec09a206fd07ef07e307fc07d808f3089e07510914088e08c706eb06ee08e80815072c068f0897078508bc2c6a,
  0x81a09aa089606450766098208f9082b0893088b078a084c078508d108a308cd086e07db083606a106fe083607ee0778074008340833080507d209f807d10776091108ae07d2099607a507c3095108660777081c07c5083a0a170733081706f609cf07150987077b07990882083109550849097b083f073106bd08e90576073107cc06e2068e080606a1085a0886085508ba075b079508ab0756086408f3063d08c408ad089506ea07c8083e0814079a071f082a07ee091d088d082b08470860085507ae072608f50779079b0753089107b5083007cf084507d208470923070707ea0775082b07e0070b0708083e071d0706084807f40966073a06d4085a07c6072f09640676076708d107ea07bb06fd06fc0773074007fd078208b5081f07c207a206fe07e6077a098e099e07ff060308120731092608b307b50762083a078d079008fd070e07870779084f094e077408f908d3095a080a078006a307ef08f907950774071408b9087b0917086b06c6078a099b083c062a0824085007d306170805070e07d009690720086907ae095a094007df082c079a07fe08c40722092307fd073907f60653086007f307cd072b0749071c06a7068a0753077607f607fd06f9072b070307d207f308f807c907c1087a087608c707a207bd0812086206d307f1092208230796087b07a6087108b6098a08550779087907a707c3079d07cb07a4087107d708f007ec08b20747081b080d07a906bf06b807bb0846084f08af080f0803081907c1088707eb07730769081e080c0778085906da08bf07c4074b08dd06b6089507ee07ed082b0816067707f20799089b07e707580920071907d70a10078808d7079b06d20744077108f4094e06f608f908c708ee079f083807e508e4087308d108cf070106f0089d085907a90854076808dd07f42c79,
  0x8eb0838074a0930089206fe088f07bc07b3084e0870081e080d0866078a080e066108b0081f07e406a1090c079a06c20723095a08bd08a4082e076f089907880848091a07b305db07a6072e076307cc07f70a7f08090697085106e308d307e90902082e06f108b508e206d909be090c0840079b072008bd07f007c7087f082d07f807c106bc0881087e098b073f07c707ca0707076e08b6085b098d098606ab082205d7082a074e07660839076b071a07f6081f082a082b07df08250837070e0757062a06a0098507da0830083f086d0721089306cf07b207740885071b091507e307a40752086f086707d807bc09280809092008420894084608bc074e07c6072008c609500893074c089e078d0883080808a807f806fd0718094d0699082307e0084f085e0828088306f208d10705081b081008de06e108f50756081a07c408bb07bd07c70892078807990757079508a60840087c070d070507d60736074408c60793089f0902074f07b2071608710958087606d9082407d50797082f0839084907c7084f0604086d077107d9061a063c07160a150870084a071407ec087a077507bc0866080b07f10857083d096e065007dd0994086a08f007f907c407fa072807a4076108ee06e2075d0935083007d7076706c20873067808e308db07e9075607d70807081407a4080307a8085407b1089c08c10768089908fd08080708073d077e072a06ec08dc08f107dc0920087d07f80835083008bf0759078e0923077e082e075a0773080608ee080a06ff07dd072f083708fe084a081c076208a507fa083608dc07390725082b092807a2079306fa079c07de0845096f0825083007ef07a4072508610758082b083d09570744097e08d807e507ad075205d1086c0757074d090d07e608b606cc08cf0675068f084e084208432c7c,
  0x7bd07f608970902086107db07ac075507350745085108b1086c07d907f8088107d2077807b1078107690905076b09a008bc073b084407f8083f09880848074507ca06c9085a087608cd0821072b07fe074307a9074f08dc081c098b067807e7078007bd07c4092a07df0812088d07bc07b2083207a6097a078a08d4093e08bd07c5079b08b7073d087407e207cd076e07d80818095b0887081c07c2072207cc08df0740075807f7080e08c6065908c007a807f80918084c074707f507c7083b075c06b008bf085509190745089207bd08b407fe0741072e076c07cd074207e107c807c907f7084d087507c60846082906e8081c084208f406cd080f07a407b8087707f1080d0856086b087a080507ef080b070e068507d907d806a7088807c506a70857089b07fb093c082407f807b1065a07e508b5089c084108f6080606d507bb087e083e07d3082a0782086c066c085208c1088608c706c1091d07f60771071408e907bc085009e0085d0677088d07a6090407300879088208de08a907f007880862073108b608390854087707f008a0088208ba07b007db07a80906082208440800081e07c5084e0896085c0833086907bb07c308dc07aa078e08dc066b082c088f068a075806e00824088b077f077508ee088b0883089e087506f5079806e7071107c007910826080606f906ab08e209bb07b4066f07520833093007a10918084f0792087a08ae084f07c907b4080a082f076c079907a107670886081307f7088409450852073e0866066b08400870087b08fb08bd088f06e9073c07d307ec073f07a5070807d108220700075307f308c007f8076507530740082b074b07ed06c9087609bb071107c60706088007a708ad07ec07e1082c080307d70795073d07a107f7084c07b607fb08860672071d0663062f2caf,
  0x85f081a07b4080906ed079f08a306da08d60845078708c80721082507bb089808b108fa087107f2083d096a06f907140829084b09ea07600770073b0786090308f908840737078e08ee08d4081a08cc080f084507c408c207fb093406b906ed086b07b0081e089507ce07b6084407a1084c0710078107ed073b08da088708bd0648084f08040775073707ef07c008fc08d2081207b4081f081808ad08410850071d08480846090a07a308e4084f081607b30883086b0848099e07930a010812082508a8078005ac08bc07ec07d8073b083f085506ad08ba08c5060e068807e007d40701090b08bc0787064d08e3074d073b085a07440706072d088a0817087208c907c7087f079b080f08c308fb08a807bf08c2085d087306fa09240680095407d8076b07ff07b4078f094206ce07a606790958086607cf070f085607750821078407d2085a07ab08a8074c08fc0895093f08410853082b0889098708b0096207850760087306f2081e08400864090f083308a00926084607c406d808090788086e077906d0092e07ce0820078d07bb087708eb07720751085f0985086c070607e2097f08e0088c0978074d0911084d076d079207fe082807e6067508220904085908a308af07ec083c07f9086e083c080d075208860719093708ac06f708fd0967084707ca0919082b077a082c07b007ea07a509aa077406a506dd08ad082d07a506c80841093806ac07c607bd0766078606bb06e808450834069a08be082608fc095f07af070708160953090c064c099a096207a308170845087a08a9096707fa08d507c207cb0786089208ab07fe0628070d090a0854091e085d073508d2082d082f0790093d082b075207f1078d07b20816076f0811081b074206fd082f05e108c9071906fc05ca084f0870077c07ed06fe2cae,
  0x848087409ab097708d6091708f508c5073206e307c30998081106350843080a08f9089508640779080a0795069208a307d00879082108b307b908a807fb08ee078e082408050825087c070d082c08310965086407cf076e084e08ab06fc06d60997068305dc08c6078d0742089806fd0896079308b008d50848089b08d6087d0715062a08b808a0083e082107230763077608a007de078307d10807076409680893085907a907f6086a086907fa069806f5090d07fc08620951085a080c090608950827082d085707090892077b08ba076a0769095108dd07dc085f08540862085e09200816080b07ff07f907f70817072e06ed0747085e0790067f079f089607000752080b0756081607520891079c082908f807db06c7095e083606a4079e073d08160990072a09100878069b088208200862076106080774069f08c1096b0818082207f8079808c6088408d307f806de086c07f6075c07b008ed071a05f3080206f4081307d708b2082107e00711087f06890812093b07b0091008050708072107b90712089807bc082e084b083007e208bb0850078a0995083308ba08c6071c07a609b207da081d07ca07f60935080207920961089b07fd0924085106ef0893087f06b8077c0898083d08710723090206770803083805ba08a3075a091405d1083307900725086f074807710684099008dd07be06ce087908d407b4091b075d072c07f6089b06bc07930853073a083e06b207d0093408a8089a06f9085c0829085007c808a607bc073d0a330786077d069f078d091a08df0788065c07c107ad080507de07b7083507b7072b085f07af07160750078d07580818085b099d080f07e608080793087507cd074008aa088807d2084b06be06ed077609110732087d0851083807ba0758077b07c2076508a42cba,
  0x779079c079a07a0096308fc07ec05f807000827088a079c08ca08ff08b5074f08a906dc07b708fb0833083d084d080c0738076f07fd089407a10819084b07f007da06c707bc099a096307f107e808b9087a084e08b8089207f808cc073c07930898088d08a50801082c079f0771072c0846072107b207c8093f08560901071607bb07a20821091a08f4079f0829089f08bf06c708030859078f08d1086c06b0086507e908bf085f08ae0697077908cd0897072c092c08490803087008b60856080608d307f408a608b1075407e709bd076808a308bc07c3070a07e406ca07e8079207e507dd08b8084807ce0855082d0829086407af07d307c1076808cf092007c00838066c0898087f06c0069a078c070f07f607ac07b306b207ef08210745084b084b06db07fd089207750970071f081107e5070b078b06fb06be06a8081c07ae084c095a085207f708b807bc07f5076007d1084407e0079b0896092e078c06b108c207ca0826083008da08db083e079307270794084d077208af074908f708530741093708d308ec077c074a06fa08c707dc078d08ec07d00869084e079709c3078b084808b7081f0822082b090306fb07a607fb07e006fc07c907b8079d075207b907be09a1082907da0737081a075008a7092b0769084207b3081909c505cc07330763086b07ec089d084508c708aa084f07e9072d087b0864082e083b0731092106e2073a07dd08c007e6084a08b4081e06fd0776083707b9078a096a07e2075a0879099c090e08b506cd091708110868089a06b107bd082e07b307bb07d407c30763072d08f106eb078c073d089c06bd07d9071507380824079007d3083c06b708cb080a087907dc08a10868080a096d068e081c09030931079f071209eb0719083907ed081a093107e406022c88,
  0x92007a407d1093d0865082207de08e107d9080e07d407e607f907d008dd07ba07b6075c0849099c067407d1085708040819074006ff0819081c07c607ae0634063a078e089c073f074a075907d7076d071e06870878077508790823080207cb067108c9078606190932081f09ce07eb07d507cc093b086509c407b3083d073e0759072f083607eb07290681089308da08d408570761084109ec0786082f08b1095a07fc077607be071d094507ae09d7065807f10795083608e1068d090807d10772072907e40934061409300847071a083707ef075808290870079306b50893075b08cf0863071008360710089e072a07e9074e0869081b068c07a006b308e908560804078f081608f608a407b8087906b607e9078007f907ce06d106e806e5069d097e06ed07e1088307da08d806d908e507d3076806fa089808ef07b807f6066d07cf091c07a107eb086608fc070e084907ac0a110889081309f3071a0581091706fa07b506e0083607de083b093f072e081e0849091a08830740072b08db07e009c1070d0909092d07af07d308c307d2084f06ee06f2089c07d3084a074807e906ce081f082c08b9081f078e07e506c107aa06f7092606780785076007fe085908d9075207f5084605e2079108b90960089307ad083308b807840834077f085908e008b806c2081a064707550867075a08a4088e06c006e7078d079d07630810088907f1079107f6078107ea076f07e2077709a00778072f07d208b608db0804084208b609a4078f0867078707b508c8092d088f07a908a6067c08ee08e10801072d082e069708ae083b0840081d085107d7089307d507e6066c082b081b079608f5074a097408450884077b08af0810080f07c7071e08e4082308ce071907a5087006d807a4091106d508912c3c,
  0x8900788086907b608440784070207b9088a0659069507600881092d098c075d08ab07e90688075606ed07cd079c076506c907c3076106ff080306b107fa07f007e50868082908720697077d094a088f07ee09df068b08a7078c09c406b7077a07e608ea0788084208120916075f0a6e08d50848092b0740089b088907cc086c08d607ba094508910876072108b40936080507dc086e088e08a10753076108a6072e07d207c70793085109fd0715069c08b00829072408c907c408cd07b508a707eb06f5077e07b0079c083608ce078507b0099b08aa0872076608d40784091a079106e707d9086906e70788085c07aa0816081f0771075b082806ea07e2093708dc08340844070306920833068908c8071e08be09bb080b08c40604078f08300805089b08570898068d079e07c70789075b07ee087b07b707bc087e07fa096a07a5074208ac08c0070008640913074b08c507c0072d087e0872079207f9086b073a07b907c708bf075b075208bf090708c7086b0858072b07ee087e0671072b05d009c2083307cd080b0862077107e508b307bc065407930850086c06d80981088f083007900847084f078d0769085b074407ac08da089408a8089909c307910863088207b8070c09ae078d07b60994082b08d407c6086a084007e209a507e208b308670811088c09e20870091e0871075106d907b007d007a907d20873090006f909760809090407c308440906084b07000857074b073a07f107d007f407dd077307200756086f0768071d087e083b06d907d6080d0773086607690816084007bc087308660858083708de09d709230892087607b7089c07ae07b2092f08b1073f09b908f60937079c083807e6097806c9076e0977076a076f083608ab0653090607de077f08cc080306bc2c47,
  0x78808fb081e072408a70700094407b306f6080f085c084609ea0785093a076206b007ed0835084707e508fe078008d806d907df078f088b082e07fa08ae07d809de08eb0819072908ee09be074e082407d60815086e0679070d071e06d207b606c7088b071a0801082108f408bf07e1069f085607b505eb06a1092f089306ea08dd07d608ca0687092e08370861082b06d3072e089d081d088a078906b6073d063607f6081d0877085808a50837082c07be087c06a1098c088d078b074e08ab08fe080f097707df07ae082608a8076408bd0818089e08a5088808390837094806a5078d08a6070208d4084a074807ff07dc07a10863075508fc06c007f2068a084f080a082607dd06ff08b9078907d207d308f50793084505ed0700080d072707e607cb07f107aa07af078f0968085107020947087e065f087e080a085608940911074d089d08a0065807ef07d806db084f097c08bb08500713073c077808400944078805ee087a07810773075f068a06140828081406b4073f066f080206f4085706fd0794097c073c059308bc087a07c60807083507fd07fc078f0857078107f007c008db087208b10770089f078f066c07fb0713071a069f07a906e407e707100769085c06130728083c083a077107d507ed07030a1408430871082e076d08bb071d07c00849079907bd06a008ee093a080e06ac07970822081608b507d7070e090107f70818074a065c07d3073b06c006120857091c07c1085c075306d208070751078108c707590778081c078308030941079b081e07600897090207ee084c0791075e084007b60927099b08b2073207f0072e077607c807f6080507d407cc082009fd085b0790076a0926074b08ca092d092807d507da064909e907700924073e09070877078f2c16,
  0x6a2076608b6079309a207b806c10723092f098c0805084e087907f008a308fc087c08b708eb085d09ad0727063c0662094c086d095707e407dd084607f009340831079207b9073e08a308660731099d07810955078007d6096d07bc06f308e8088505ee07bd0717073f096107ec094807ac07b407a308c1088c07f2076e088508bb06b806bb084c09f3087608a107110637096507d608c8086e088707ac072f0975089306e208b408f5089506d107c2072f09a4083d092608c0081107b8072907620851070706cf0762061c06ea082b06cb08590783070a094e077c087707de08bd07a2089e082b07660802096408d707f708a8076b07670830095107b6083108c8084507f10853077707a309f40800071a07b108ad07e908ff083c0766084b07d906fe096a06f607fb0838070d08c308bb08aa094b084e08c507b007dd083008d40787075007ec084f084109b307c6089908b2090b08e407fd0935085e08dd088c0a5f075f08dd078a07f40738074f07210924070e075d096d07f509f907d00766066b06800950086f06f0086e08b6082107cc069208ee097b07e80874082106e8084f098806f108e507f308e507f1079f0876083207e906aa080f06ad08de08c6085008a3082f077407950a26075c07ae07a806e1087607dc08b209170848079406bd084a07530940079708ba07b6078606ff08780839091407cf087407b7071406a109250a0308cb0891085407bc06f008ee05b6079908b307d1072e08ad07d108e308d808c407d0095c087307250750083a0787073507a605ff07a7072d089207e107790773076d0794085406c308d109d70872082507360788080007bc08ec08d507ce060a0767082f0860067506b3075307070911084f07e4076e07da071d099407b708112c83,
  0x8e706f3096107d3082b06a508010847087407b906cd076a07be086c07ee074d09010a2609ec07b2093f075a093c07df08ee09c1083a089a06f108c308d907cb06a305b3087807da086c090008bb084109a3087708c9080a0a56085208cc08f1091d0782076707950808092609b308db076f06250899074d0844081e09200940073908290768093c08ac07f8090f0869068c084e0615078f067b082f081208aa0733090707d50852077f081a07640703071708050801091807e6089c09410803090509d4080e073b083708d6089b06db07c4095808600753090807d20940084707b008590881070d07c0072008bc083b0856072e0709077c068c093d07da086c079f07c80883089407b006e1083f089d080208a107950641084507c608550a05088a0968060308e308230813078c08ef07ac08d309350920087c070f084e071c086a0881083a0914092b0709079a079f07cf07ce073d09250846091b08100859082108d306ea077708a60725070306d708420753087107e808ba06b50954087b0859081607af0805074d099f07c5082809c809cc087b076b089b082e07e808ec0850089c07b2078508f1086606dc083008ba06e907f90893078a062c067d08a208d6087308d1075b08b9071b07d10862084d06d807e30806071207b206e208030914084507d608f206e808e106e6081007b008a0081d085306a108390893087007f906b70984084007ed086309d307dd0661079706ac09730a240829085107fb085608e0086b07ab0828086d077a0788087d08f607e1084e080b07c2088007c9082207d30736075d089908c409060855076506f307c607580843099a09a6077a068d0921076f077e0816080d07a308620726083f06a8089e071f08930890083a06c2078707622c89,
  0x99a083507fc093d0906094206f1082708bb082307940793086f089e07db08bd07c3089307ae0839089b078a088e0695093307e40733071408410763085f08f5055f071407eb092e07cc07c8080c07ea07760782083c0856080606d408a307db088306f2085906f908c3078e093507c908be071f081d07b50826089608ad097807f5080207c1078d079a074b097e083d072d09a907b2079f081a07e10868082c086107ee06db07f307f4072e07e8081c083c08a7069907f007a7077408f9083b08700953089707ba07b7086c08a3089108a906fb07c9076e06fd071a08690807091e079208f9084607a30671093e07b607e0081507f707b808ac09b90785070308f60818079007750924076e086a086e05ec074e0994089b083808800817077407460760082008570751092e084606ff0949084207f007b1088407eb080d07630772088e08f1091f07cb08240797089406ed0782084508200900094908210820077f08ca0733067607be071608e807890835085d093c083908770876084608a3081108f8079b07d607b4090d07ea084008d0093a06c9089407b0077908b807de087d0977073d08a506da0768091509b9078c0765098a07de08ff0844080f08960919098506f50826094f06dc077e08370827073007d708a108a708790802086d08b408e20712075208a10831077e06c107410850084b087708eb08f6086e080b0956081208ee084008190687077f07f7084b07390747095a07aa07c107190881084b0797076b0764074107c20a1807d407d406df0771087507c5079107ba07a3070006cf0718078108890a1e07da073107410746075d08d6085a07b708b40814080709740838089b07c7081d08ff07840779057d086806ee074a077b07fd078807fb07232c84,
  0x67b093d0965090106b8073908b40821079a0869086c0844091a084c09540889091308bf08bf086608db088d07cc07ba0800073208bc06a008e80816076006e708270878090c08c707e107760872064b07c2078c0729080307e707cc096a0991079407c9078507a4081007e407a708550933085708040699089407e707d908b7088108330856081709580960074f0835096106fb0843086a07b408940877091708810876077a0785076c071607eb076d093f087607eb07760817078b0739079b086d084f08ec08c9079308d207b20738088a0891084d087e096308ef089f074707330806081c08ec08ae07ac07ca078b08df07af07c10821093f080007cc091d07c4067107e407da08020ac308f4067c07a0087b089c0877083607c2087d07af07dc07e507ce08f5085006a9078c082907c508f0083c080c078908a607ad08be08630704072107a20792071508ec084507e107b40843076b07310742077207e30875084a087e086e06b50649079208d1077f083b08b3093f08cf082f074d076308080806090506d7077107cd07e907430810090b083807e8076e07cb08b30a1507cc05eb096b0834095507a1079a0990076f071a0909078507ba07ec07d907fa088808ff0811075e08c4065d076c08d4071f08850859089a083e071c08770746073d091308bb0843074b07c90985081d088007b7074306e8092706b507be08d806910783085308700782093108c6074e07540864099308d006b5086e07dd07f2074d087508250761077407b307ef083d06be08ab07bf0924096806db08f709940719095809bc093107de08a008f5083a06c208ba074e082906b40a5d06e0085e0814084007b108b30927083e07b007d3093f07bf08fc0764084c072f077908dd081f2cae,
  0x8d3083a076b075f0869090c07980925082e082b081b082a06da0602075807bb078e0861075105c908ed07d408ca07f308ea09ae090b07f1082107fb07320833072c086607f107f30780084c06be0701080c0997073d09d707a5084c07f107cc08e808dd07e6098a08d408df087f090b0860074d089a07ce089e076f065f0972084507ef0851090a07c1079807ef0772082e07cd074508cf08fb072c088307090725079c0762085808cd086d07540807078e073708800822077f071a084407ed06e508dd085c074607f207e1082d070a08890694089e07c9079707eb07550772088006b107e807d1071f085107b4070f083c07c60827089a062d08ef09b907f1085e08ad06e708a007af094607750731092808d707960703075e098506c60756081e0888072b06d0085b082c08670886083007e3073407f60836090c07a90748082406a2096107690881075c06ea090408cb08dc075f088a091e08f90a3d07df0a4d0876073708f907370947074408c109fa097706680839082107e60a8209e707a8089507c5078607a607e20741078807fc088c0915077b08930958077e076107920916079c08ae08920743076908060896091308670a0b0795078708bf073507230829065907e10762090a076b089008a9080207a5081e080d086b092b073e093c088e073f06f506c908190857086608f607ce083d08bd05b006a008330825090505f108ee075009110874084c072307a708a80761088107c208f708d009ab086a087506e705e207f907fb076207ca08c307b207ab080e096306b8081a08530889089809e808f007ce08e2089b069707c207f8074c082007f4079807fa0887094a07d70768077c0801082f0726064607cd08aa07cc07ae074b07b007cd06e72c1d,
  0x71e07d5084107b409410869089908b70a4d07900715094a0830097f070b0725078c0900071a07ec0824083205e505d90822080608fe09c8085b07a80813085507e0087408d9079208d0082f0848087707ca0890080c0733088a073008ea075508140906092e085e0837094109c108db08c106f40806096c0875093d07ed0852085a078d072909d40775086608ed0856076b079008380a6a078606d50744083d072d07a3075508a008de073707b408050747079c0820093f0851075107d0078f08b807ce084e082b07a108080956078f084408730752080c070b07ec075a088608420929083206e7091d06f3088309ac06f406c00884079e07c807f107b908c407d108b707ef082307ed07af0729092d07a10894074906ef082207fb06d9077d07f007530843081607d80857079e0783066f078407bb074107da085b07b5086e09dd07040981072d099107b9064907c6077b092507ed08300771086a08b3087e088b076a08b707a306a3070a089a0929086208e3075607d50820091107f8092506580779073607e30903076407a207f709310874077e076a08d906f90740077c095b09480753075b075c07e2086e076f078c06f608ff076008a00a0508a6076d0810094207840821081b07b008b10811089f0738082f084b087208e206af086f07aa0760084f0710075608b8077107ef0860083f082a08af04d408660845086f07c308ba07ac0791077b081106d508a3093908720775084d08510607083a07f108b107c40826097708b7091e076e07d7084106dc081208e508a1072007ed0810076c05fd06a20835066a072d08eb078607700925072509a307b8081709870769062808cb07ea08fc0845081e07b20895081707690784086b078d071f082b2c80,
  0x8910681072408a2081c087e072d08cc086e078208ca07cd08d308e30782079e08cd0829076c083908aa0827067e076908f908ce096a078e08c3068d0781086f092d0958091b070209740814082605f707bb07d307450769077606ef079007d908260731087d08380854082408b6088f09500738081d08de0731069b088509e5083707ab07da093e08c6079f08ad08f3077b0777089c074f06f108770902076d0719087e07b1085d08c508b407a70907083008a2093c0a2b084407ac07ec076406bb06e30745060a07a608a208f006d9072108f1087907a008d807ab07330841080107fc07f3081007f708cf08540799089c07a107a5089508210806091c09c4092b0885074c08360729095b0809080606b4074b07af081c078209c9066b0796077907f007ba08890787073d071e08520868061e0813091607a50799073507b008fd070e082e060708fd085b07350759089b083607c4085c0756068a076c085f07e8090909570824080206eb072c0828090d08d70629077c0835082e07d1084d077b07fd08ca07d5096606c10746070608cb08900873076f07fc081d08ca079e084d070808e507da071907ef082008ca077907db07b8079c090a06f5089b07d8075a080707c309030909089d07d3080c080e08d3089b08590808070906d507a6081c089e0875085b0715082b07cd0742083207bf08ea0845082d093408bc08dc071e08db07f708a60905082c081707970833086b07390805082b079e091c06e4078c05ee08d308db071107af08190866083a07c30819082e08130720084e08a106f108cd079b075a07970832066307a3083407e307f4092b08c6068c074e07b00735078a09ba07ed08a3089e0704084d09250858088b0665078507312c8a,
  0x659079e076006cc07f607a808e808bf0795065d088808ee099a07bc0774078607fb08ef08fc080607ff08ef069e075a07c208070828081c08df07d407ec065208ef0926095d072107a508f407eb07ea0866078f084d071308d506f006c307770789085f09a906e6075b089f081708e4084108e9081807bc0731088d08ec077607e307d70902078309aa07d308c806e1086208bf09d4083308c208ba075907d905e107e607810703078207b808550774087f084005d40845075b072e080709c209e70886088f06a8080e07ef086908b208800870081007fc08f10807073c07a0082408a10997066a08670788077d07fd082e0893081607ea08510825067e06d708a808df07bf075f079d084e08df083808e908ff077607c1076a0865079407a108d00721085f0911083e08b80918072a07e00950082707650936097607d4073507e108f70687077607f6067908fc08d8094d07f5091308e7087f083306fc072808d70a1108de08910972086407ab081b084309e70724073d07a9091d07e1074a073b09d40918088c098f0880073a07dd07ca08ac07d9084308e10834088807a606530718070708b8083508d3085d088b09c2080607ea070706dd07dc07ac0870099607ee06a10852082708180719081706c7069a0792090207ac085707af096a08d4077f081e085109de07b106a207da08c208f0070c08b007d508f907e707770753065d071b0766073008a108c607b1086707dd083e07cc064a07b7084d088b0772090a06f2070906b9076f06fd07bf07d3083307f20745081408200845084107ad07c507f107110816088c06d8080907ce07dc0706082b08c408b0092c07c0082e08ee075d07f3085907af089406d907e0078a07ed07b0069b2c47,
  0x77e084107da089a06c1066708c008b108ef08db08a208d2084d0852082b080d079d09920784083607b00920079207bf08e0083d080705d308ec090e06f008aa078008820818062d083308c606dd0816084a081107d107b10761071e07f2082307cf07d306f30899073507d008fa096308d80944086d076a0786085508180807088e07c30878078d07c908aa078207ab085808080925086707da0953078907720828080f07d807130783082107cf07b105be079107aa0868085508a60751076f07fb089b088d0980077108ef06ae077507560717076308e8090107e3083607ee07bc074b07260648081507da07a9071306f8090b090a08320812092e08cf094f073b0862077205c207c7078f0725077b0835080707810648087507a7080d08490836080b089f080607a9085a08c10897071a08d7088f078207b1087e07e1078a07f608d90871086b071007d2086607c2076c075a083e08c9085e0869074e07af07fa093908cc07de06d3074e0823096a087606270878067a077f0957083208750810086a082b088307a10835087a085a096107e90679082d08e608b6068108310801078a085008a70860077208c40877087907d5090807ea077e08620707080f08c1080a0889077107a8076007b407a6078d066e083c089d06dc080e0847079c07c006eb0797070b0823090f082c079d086c08c707880733085e08cb08b5097607b108460863086307a708340773066806f308b706f1087e0889086d070307c10705076f06ae065807fc073208ff095306e409110678089907fb076e07c4066c071a07ff08e608b0076f0a2708f40726093a07ca07a107a707dd084b081b086108f4087d07270897086107e8088e086b0836072c086908252c7d,
  0x9650844079b08b008ad079707fe09b708b209530799064b0821073007cb072f09690810087d081e08a707e20795073f07fe08f207a20a5d082e07b20839078907d809ea0824057807610815077d082c075a074507ec067506e108d207a5075b07d607dc087306d0084b06a508e4086807f306bc0881084807f0072409340863085f085f07fc074908e4074907dc087e07d9083b06c108fc0802080e0812080007330861092b092c07c609cc07ad07e806e707cc06be07f9095d07c407bd07b50872087806930771086b093f07080736094207690763079607e607db07dd08070799090307fd07f5083a072606470869086f07d707e7095b07aa08e207a307d9078a0847076b0714084b084e076c07350761068108e807e906b406c7075f090d078b079d09ba08cb0787081c074907cf07c90780072d080e074207e207f10848072206b506d0076b092b08ae089c082e073b0788086908c1078d082b078706e8094a08a4086508e5065c0724086a08cd07cc07b90a2c079d08fe09c308dd0830082e07e0087a07ff0699075709c206a2073e0785067b081908a2079b07db079409b10862096b075b0746081209070876083607e308c0084a09c108e508e0089e08cd070e087a098d076a0938085707e7073c07ec0862083e08fc065c06f907ad072c09400850086506fb075107d10747079307de073507b509c008bf0882083908c408bf07b00840075e0656076807ed079b072a080d08d807b7080e084607c5087f0815067408bf079306d10871075f07a807ba0850079a083408fb064107ce058f07d708a307a607d507df07fd0722071406b4084908bb078907a6085b0860087f092c076308d5089508f507dc07de07b0063e08c82c4c,
  0x70d08cc07ee08aa08000a1c07d2083a085306f506b207730819074e07e3093d06de092508da07f208900733082107e408c1080c08ac0763078f07db08dd09530776068c0701099509480870079809a0091708f6083a085008220809079007ca07dc070c08ba083e072c08a10906075307fa081908a709ac07ff08cf081806ff08f8077d085a0770078d074907150771095d0779081a08bd080e072f06f7082307e2074808130a620842087b0682092407b807fc08cc07910834082508e406fa0670088307e1096b097b086f07c207fd08160797084d085e07cd0703080007fd083306d9074a085907ea08cb08a5075f07ed085f08d9076f078407710885094b095f06a507c506d6095a0847085706cf08dd08b70796074d088f077e079207cc0793076708f707af073608fe084607f108a408ad08d509a40804085107e2072c084409c3078808110a9508720703071f08840773063e084d08b408de0882096907d808c6071e084b0961077b0862081007480759086d08260949086107d007460780071806e4084d084c078208a908a80783082b0720081e0898087e08ee07bf07ca09ce07c8083a078f077b080c08ca0921084907c50938087d064807ca0849081e06fc095b086408b706ca0715089e070e0768078007f40893094d071d0899084409140779077c085f087207fa08f107fd06ed08a607c90723088107bb07e70713095a08c007c3075508260784084a0602080207e2082207bc08800740082309950797091507df0983094a08240695076607f708b907aa081c073206eb0739066f06cf07fc06fd087007ad07e108c107240792085d08f20838080407170849080d08e9069706b5071c05d707f6088d07f8070d2c47,
  0x743084a08460754082408e307fe08cf08e5093e09b007dd076808280873082207f4071b09a707d707a3072d080c085b07a6078d082408bd071c097207c808c8086907f7071d07b607bc07ff084f092507d107d5082908cb0930076b0a000773075a0770073907ba089a085b08b3084408f3082508bf082e07d109410776087907ea08260887071707840894083d07c5079a099c0803080408dd086307d1080f080a092207fa07aa06ad082908c3079f07f908e9070707ba089c0805091307d9080307db07f10761084108a906b608ff085708fa05d607df073d082c08b607ff08e306d0070807b507780788092d08f9089b080e06d608e3078d08c80878081e086807df0746080409dd087207f8081b08990824076a0837081c075c071607a8095208460a8d090508a608c208400740087608de088207cd08490993087909c5080106870875075907910882085a092f088d08560818079f0a06094f07da0624087f085107520795075e0805086408c1089e07440797073108e808a7074c076408de07ce0675092705fd08f0080408190949085a07a707b10885089e08b0093607ea0812074a0858075409220913068c078007100653070408f908ef077307cf071107000915073c05fd089206cb07bd07d10842071c0916083b07a407ff0804076006c8076c06d407a007eb065b081207d7082b08ba05f90810086c089e08dd076707bd078907fb0793081c080507ef087f07a7082d07670722079307b5076e08b706ff07a906ed070806e7085407cd073407e807c607b60888086b07950a2407bf071008800754076a086d091807590708078e08d1090f074a081f08c7076709f007ee08a90816081e0924075a090e05a22c3c,
  0x6a208010a12078908d207cc07fa072a082609300797078c08150776085107ab082407ba08df07f107fa08c308c7082e07e60798073f065e097a0628072f06dd0782061a065106e4081b07b507e707e70900079808ad074a094f082007c0086d07e206d407ed0832087408b2071d091f08230853086a08b408c7086e07bc07cc07350799081c096d0961081e08010749063c0883083208a20788072b0935074b075c089f08fc07730848090508d207f608bf07e00780077008a806140964073a079a072b06f407510826086b07a3080106d4080e0885068e092e094007e9084d0878065b06490952075c09310777087e0867089f07ed080f07c1072e07190705090907ac07d508b2088c07bc077308ca087707ec08ae0739090306900759083707ac086e084e08a7080007bc086009c60781084b09ab07a708920897074607ab071508a0071b073b07d008b40842076006a108620897079c084408aa07f807d507c608240868083b0707091d078b080508b408e3097d0850082c082b098f06a4073f088607390710071e0889071908a4091b081a077b0822075307c907b408b908c2080b0890080d07f609ac078006ee08c9080106a8074a077508e408cd07e20743080f07cc0a1b07b4095e081d0850077107840668076d07d00908088d092a09b008120790083f08cf080f06e20898089008a30867081908b3088908db074308010690081e074a06600765095608aa085009430822076c082607d206e809140928073b078b063e0771089a073006d708f3084308850742081108510765089e071a086c07e107a8076406e507f0089f07410710078a07ef0a1c0854094f0856092e08b5071507e606c607eb06cf07c92c53,
  0x7fa0747075d072708b008900811071507d109a1083d08250920074a075a093007bb0926084a07d00866078a081c095e07f9087a082d07d909000824070408dc08db077108f508d90848076b06de063707bf06d50911084a06c507a508ce093306310793090f083d079e074b07d205b508b2079f08c70817082c08ad078c079d06b80890088e083a07db08d5083a070d08840965086d077f089f069f093906ed07a108bd0660096f081b085307be07bc08e60661077107c70679085b06de067b0707097e07c40796082e072308da084007b6060e08d908520794071d084907fd07270826074c086a083708cf08bd09b1088a08250881078f084108a5078b07e707e1082508450768080707b20959066d07b3075d0808073e06f307b90810080e073e06d2086c06ef091607e5084f09580827091607320911093107a7096108a509220718073b07dc08000819080a0892086b08d60840088807890849085207610910086606d40720080d079407f307f107d70891089c087b07fe07f80a0907bf084c07a80816089d07f6067b085407b6067907df07fc096e09550890083d0730077d07e7087c07fc07db07cc074d08360847075707d9070506b7082a080408d906c00858094407de07c8090e08ab07db061d068e06df08c106a808c006f0081208fe0543070e08920959079e090308ae071e0897063807cd066305b0083807cd081306ea0850097707f106ea0996091707ab07c308e708b7087109a0083b0843079009310668088e087e086506e707d7094a09b3081f075c077d0824075d070f07fd08ec07a008b1075d0701092407b3083908350738079c087d072d080e08650912085c0879075c085c079908c02c62,
  0x84207d6099f06ab074f0842079e083908ea0793086607a206ab06b307bc078407ff077c082d068b099d094a06450808071207f30807083a0686076209180831080a086f075e06730817087a075708890887079708e009370906092a08810662085e076808a007f607e60869077b0785080d0809095c08a0091707ad07b00728082e076f08df09120864080607b008e707de079907e4080b07b7087c091b07f907300885075108ae086807b5072308360751087c092608260903079e087f066c077f0721089c07a7086e08ce0716089b078809140788081b08de07ff06c0075609dc084e0751094008a9072c07e008660981071f0777081e0869068b070109dc06f3077408a609340913087c06f106ec07c0081506f708f40930084808c70814086607e7073708c9081207be07d207cb07a00820088907af073008010678094308ac09b10acb0795085f088a07d9081b083a07aa07820825079107840811086608b7084708de07bc08190698070f077108dd081b078d0867082b081207a207ee0764090f06ba082a06f6071d08e707c3078a07d3092807b908b508bb0798083107c806de07e307ac06ea077a093006ae088106f1081d076807e907a70a1d0857075f07fc079c078d07760841089107ca08f607a1071606e708730854073d079a08db092a092707aa07080879079e07e907790867098b07e6071e0794083c0892069507c708ca09d1090e08600a9006e208310743072107bc0787062606f007e908c6075b08310828082408c606fe07f207170772078d08c907a00763083b088a099c083f073307dd0874076c080b070408c4082507d8088207f9089109720727076b082d0831084a07eb07502c61,
  0x789074808d908b706f708d608f6077f0781077c088b085d078406b908d007c40845084c08aa081907d3080f087207e8081b078e085b06680861090a085b0876078106cd087508a30700092309c106a608d4076508580795075808cb08af05f8069907c20844076906b1082d08d107cc06cb0920082d093308150853069f08780908087808d607ae07f107c8079707480867076d0729087d087507da079f093f08810a270872084f07ee0a5006e4087b07ac0804076b081b08a306010860077207a209060878087208b607d7086609c2069e06cd066805dc09c6072c072c07b808bc0ace08f5088a08830795088c085706b6082607390572081b06440798064408d5072108b5084807bc08e106ce087308b6071a0836071a089906e208e10814085d07280800080f077608ec086808f1090007a2085109060720075508880862092408b208d208a208b407080876066107cc06ee06fd079807fa077b08fd0846089e06ad07cd0826096c092207dd0935080808bd09550761083a079c08570818079c077307ed08c207f107fa08b5098207b50902083507e20816075408b6074808580893064e084a086806b007f307d808e10820085506e407e70735074c06e606df0731084b094408d007bc069d090f087007b608430708088509cf0877070d08d0077c06fd080408b306a607e107c70760089008d1079107c207ae070307a806e807ea0852080b07ba079707fc07120846086105b108c307b0086407ac07fe08fb0958074d073d07fc0817080c079907f208cd083e088e07a806dc062c0823092c0764089f08410996078e075607bf07fa085b07b3076206f3083207c5077d080108af06f4080407b22c51,
  0x84007db07c7082c06af089606b20705069f075c083d084807e006c309640783084a08a007e406fd07a407fa073f087607bd06d10846070e08de090806f7096207ed07f4080108fb08cd07dd084d0912076607f7084e0804081108c0077207ad06e7087207d4088e091608fb0818098d07a208dd0823081c07e2093b083e086e08ab0768095608a30874084e07d108c407fc0886076607f90872080b085e086206d006ce07b208b80944096b087d074e07c208a507f208d1078206cf09d00948078207de07650874081e070f071307f606f508cc08a10905076c098b075d0805081007b007bd097d06cb08340838095507bf0a3a07330948084907b5081207cc0713075a0811092f07c0092606af08670812082607db070907cd07ca0866076c09f407d40788073407ca09a908360849082406fb084408e3068e08e606fd079507f7084e074d0889085c07b7073407b4088907a308330844081208d0096909bc06ea078d092f077c0a5b0827079d084608d708c506ea05760749086c07fa06f50876073907b407d606b908b4088f0816074c07c808e705c4084f0854078f0747074907ff071d0664086507db0735076e08d6086e087508bf086407a7076f069708ed088d07eb09470872078b0874083c075d0727086008ec0886096f07dd079007cf08e906a007ab07c7085d081308ef07ff09300886091708ba08a308e607ef06a707d106b5084f082507eb08510838079d06be06d108db08010919090307f1092608df080e093c095808d2070306a809b307e0077e082b086707f0075b06e807e507a00820074707060787088b08a608a4075e07b207c5070007380868067906ef0925085008d82c48,
  0x6ac0784092e07c5070a093506ff06b4069a091707df086d08c70733093d08c007a1083b06ce07ff0871060a07da0912088f095908cb089906b0076008af083507d9076c07bd085e08c507160705081f07cc0802078c070d07ad066907cb0820083a07c7080008a30753088a07cd07a208c3095107cf068808bb07cb068b07f007ce075108550847085e080b08680851081d07d30761078b080f0855067508910733099e085607bd07e207b2086307c4093f06880876075405ca0820072407b3079c08c006af090207bd086807640799083a06980897076408a40a570927083c085d075d0854082808710906087807af080b07d508f8073d079b06c9096d06e008a2093506de081c068e08ce08660888096a0846082f0867087b07700716087d079c07e90740084b07c0080808010964082f080107d907d307f907be0898089e0a6a080308dd07b507b407b20636080f077507aa075d073d08d107ae085f07e50846081a07950792080b0825073707b40757079d07ef069d07fc073d0887076207c70612077e07df081105dc081c086c07580781082907bb095f08c80710088d080d088206be085a07e0087706bd05fb086307c308bd05cb087708c109270814067d07d709410756072d093b08af0714095707da08f908e0077b081a08dc09a7079107a007c306cf075e08c308f009cb087d07d7071e079e073306df0823075a08a807e4074c081e0801080a06c8073507880820068f07780939070e080008d50889086206f7077308620657094a08a108bc0721087108f5074106ee073f07ae07e40875069509e5066b063607f1078e0949082b07f2087f07ba08a506ff0807072306d806bf2c20,
  0x76d075506d30947078407a4081f078008ea069c07fc08c6096505fa08b207a3085e092208600781077006fd088e070908ad089207f1069808c907d50826070d0729089a06e3087c085a085c0741082d07990934094407e4082d082d089007bd090107960764092308ba07b7080007cc07f8086607710887091207920789071a08520744083e09c40831072308920824093007bd083c076d073f0768086207dd079808650922090a071608e60785086b0796088b07ca06d6087d08d208d30858087c077d06a808f5083c0996078b088c07660812081b087c08b2075808d6075d08530855089d089007190710094706f7084a0721073508740694073b0906064e06d4077f07ee06dc087c09880975081d077f0981069d07030831087c07060818080c07cb08cb0983082c0865073d07eb07ec08560830088607d208bb07f40752087607fc081c07dd08b2079607e108b107e208310801073507ab081807fb080e088c07a3083e076d0868078908420819086a08b107e0082b0a9908100850079509650788078e05df084f08a1085b085f0737081e07f507f6078507ab08dc06ed073b0802094306e707d408870753069d081c08f607d4083307f206b2087407be08a8070d082c07fd084a07d1079c07e907fd07c206e9077f0742087c06480794078c091b07a906f8085a057107aa064d08300856081d07fa08dd089207b307d106db078c07cf074507ff072707460610081308cf098408b3081b0863070509e906cf062e074c06bf07bc06ce07c506f208c10787083b0946080007af05a109520773079d0784089d0992080c0837088f06a30749089e071309a9084a080207ad08e4088b2c6f,
  0x722088f07f9067c067b086d092a084906e3076e079107ae075e0951089d09cf084f05ec08f20650084107a4075c094806a509be0875092c0742088108a7080b0875088007520805092c07670780091206e9081a077507e507540702078808b9094c083b06cd0840079007d8080407330792076406f6075f096506ec076e08d506f7084109b007ec086607cc07da08d2073305ea09f107c00847087b07b307b7082607ce088607c807a20776074e073708f0082f08c4086c079209a7075907f7081c078d07d906a408ab092e082e08bf0928083007a1091f09050899077b061a075509cd082006b807a008060787099e08fb09f209cb083d0771077f0984083507bc07b6069f0876090f0672086208c7085a07dc076e0659087a07f208da072408e5086d07b40829077207d90935081c0842065a0615087608650902086c085107a907530a150714070808110738086308b8092c0816084b0783066707f306560819079406d308cd0808078907c207e4081b07c5077107e20950080f0815078e07fd069c077506b308ee088e06ac063f08ae080408df08f00755086a0713089f06fc082f090f0868085c081407a30757076108b8075406ba081507d7099c08be08d608d1083c07940774073308d507f107eb0770069f077007270914089707e607410819094a08d2093c084907f70735080d0884086506f307b909ae07e70817095c0751066f05a106d807ad06e908b407d708270740091707f207ff070d084c07ab07d0086407a806d8087107a9094f095d087007b1066b07eb09aa07dd07e307210882083c098a0785082a06bb080808ec08b408880705089208ff084007ec09af2c59,
  0x90f074f094c085f0958082506ac0800075706ba07a6088f08b309c405bb06f70752071906d107bd087a06c1078406a90855073a093f08b407df06130799076d068f06ab08ad07fe07d8086006e7087b085a0867091307e9080e0811076f076907c208860688070d07ed08640a530756074307b7087a078b07d307f807bc080f080907c4066708ee082707c9084509860679088106ea078c095b0855071307fc073c074d07bd06a6082207e80773091b075d078d093207110775079c07c908ba09bf093f08c7071e08200777092106f507780915080a072b0872082108e108b807a508d10a9d08990823080208bd0808085806c408480688079307a5082809a30844075a082b08b707ad08a5088008a30779086607fc07d007c607f707b10743088106eb075f06c408c0094006e907ad073806ea06b0080908240926077c0882081e072d0785096c084507b606ed083407640733084607bd083307ae08f30903065407b1085c06fb08190860064506eb073b06f9085e07d507f1095b061207ac07080879098e08970934074107a708aa0851072f08cb07d3095e06a9067906a6085508390718071408e4081f07c50846076006a409d5083908ce07aa089a08e1080108c707f109ea089006a908fc0a7e080d086f0951091f099e080207070811080907a20875081707b9087807cc0801087507b108a9086d07cc08c905b3077d083f082d08a5072e0923083907ed086607d505e306e406f208a90781070a07440931093b088209a30a0107ad07af08610823078207fc0809093605f4088a0754091806be07b806a4081b07c006f707a2083608de0724094f0998071207f907ac2c49,
  0x62e07f30726083e07da08ec08fc0732076c07c207dc066d0759084a07bb06de081c068f083108b20858080b073c07b4087d089308d4090c076108a707df07c1082b085c0780085f085a08ed080907fc08d607f50758087807aa0737065c072507ee08700866088808aa07fd08ec07f3069b08ea070d069c094108a30663080608dd074107d408c906df093a08650981079e0a4607b507f1072f070c084a06db08790794075607c9084707ae08fb088609940835085b08c3074b082c08b007c707ba072108fe082608a606f707da06ee0849086407f407520722096207c50879082a08be08ec071d076407bd09c607ab0888078d086507e008040763075c08ed080607c20872090b088f07b6079a0984078407d1057d08cd083e0852080608c008d60847075a08950855082c099f086e088d075f07ae093408e7087a08bd089706c908740885084e07c5070006ea07d6081b0767083e091207440687091a07bd05fb07a808b107d808c908370782086e08030a03085f08c2073f07aa074707d407e8075907aa0790088107ca07c20826078f093507dd06b907c30790086008810720078306e805b307c3082308f6085c0902090b08810693091c0828067207a0070207fa06c406ac087a0882081d068b073c074208b60652089d0823089b08230721085c07d7074106ab073408cc082c07b308a906c4089a08ee085108de08650739084108470877089c075f089007c6083f06eb07f3095c07e008c508270839091007c8083207f50a81078a0718083808a007d7074308a507ca08840988073107dd06fc078b07a5065a08560710085b0785084b08d00894077f082907352c64,
  0x9e5086d073c08c4075b07d3067e078807a3082509840779092a084f08bb0813073808130848090a066e0890073307490647082808dc084a088b075507c107af077507d0087f082e089e07a008df0814091108ac072c07c706dd07e008410789085f080b07c9079907e806fd07b20853079e08ec077707f207a3081c074c076808fc079309280881078d08720691091a08b807fd06ec07f708d707980852087108b108df083e078c07d407c307d1098306d807ec08ce075a092608390687079007eb08670867080808c3088c0959085b0690075d088f083708ad081208e2080e07c907eb0797081c080d092a0797083606af07b408480ac3072b06ef088e07a80689083e091707690816062c096a06bd09700894087907c90863095a08160871073108d6070607fb07c6063e07b1071a06c2078c092608c50a6b0766095b071307db088807460772088b0859093608220750084907b9099c078f07d708bc090106a906dc07f208c0089007db069a065d073408980937088e07000687075e080309980824089c08950886077806bd08fe07c808d50942072c08fc097308e808050767079d081007c3088b06c207aa097c07440840076a07a8073a078e06e905c106ca07ae0852089c07d2080207f309bc08f8071b08ac07b2075c07d307ef084007c9089309db081a087707ef076608dd09bc07e607e207830866083d08480827085106d4085e09820868078f07500757082109c707c908bf06cd0767077c076a066f079e081209d907b108a0099f08e00633081407e409270826088d083606a106ca07d00821086907bb0650088209020909067c08ee06cf08da08ba2c25,
  0x828056607c00991091608c4071108a407fd08e807e5084707d807a307ad082c07d606b3075906fc07cb05b706e907c6082b07230845080c086907fa085209d307e20912078b08b207b3082307f007a4091a06e907da08c4067c07ef07a90870078b08a006c5071d08c9078807e10660088e064d08d3096d094306f906db082c0817089207d20806082707b30a18083b08630953076a081b079d0700063c07be07b207a607a506c20963087c076f09f508c10735078007720803071a084e06ee065307e6076a05d9084208ef08a807df06bb0813064e05b006f4071406e1084c07e5093008b608b907a9094e069e06bf0888087d0963080007870951086008e008a50913072f084a083f0686077409ee0821084107ad07ad072507ed08ae07e3082008880889084906eb085d07fd088c088307a90899079306b2076a07740720083d075108fe08ea07d707f2081c063b0862071d07e708e0088f0a4b086b08ed07df06ac092b07bb0962077106df073d072f08b607e4093c08b107f409e0096e070e08cc081408850698085207b308050776085906bb07960796083b082e0766076207d7080307ab080c078a077a07620733096e091209140898079f0797076c071008c6089609e308d9073707ee077d087a076d08ae072d084c0795088e07150846077707f107cb091d079c082e07a7067006cd07b7088e073f05dd0817091607bc0962073408910897072507d808a20897079a089b08a3073606a107bb0844075307d1079a08020753081c09660791089108ed08c707c1082c07f70837084507dc0726088906b607e506590813069308a006420847087808f92c29,
  0x88b091307f1076c066b08a90854080407ba09cb082707d006b5072c08d50815089107b007140a3c08e2081b08c308610771084107c0096c081e091b08ce073b07ac0820088f06bb06f8088307190887067a08bc08f308c7084207a60773084d07e308830986085c07ba07d309ca08b906da099808f706ef07d507ee06c809390901068107bd07930668071605de078a07b807fd077608ab07530902067a07f109290836060808330807078308ca077b07d906b3081e080f0868071b086f084d066708040818095a08a0083b078208f207b707a0090906af067908b2080f07f207d1072508b9083d08c808b10776099c07f2084e07d9075e082607e706fd080107c508fc087e07f0086906d0073e068e08f6077b08760a6a073e07b3085906c3079707e108cb086c08c2075009df0927093d07e506880908061e07600749085d0903076908f4083a080c08a80933088a08e6072006a10792086709d807f207d108930862081f082c087208da07bc093a084f075d074d077d079d08a5090d086f09410809087908ac05f9080f08d8084c084f084f0804085008a00794080507280901086f08b207b5073707e30824081a0857085c0662086707e908ac074107f4076f07a90787092e089c07ac08bc087e060707f109b4085c07d10783084008c80759074a07ca06df07ca08c707250696091009b6076807e10846082c082b0972069608ca06e106fa095608bf088508db0739083907280877080e0878071d0806085907880841070d087307aa089207e207810899082f099806cd0820097b08c707ec08cf087e06f108f207fb08550857075508c3089c07d32c4b,
  0x6b4081b087f08e5093b06f507ff082e088607f806a7083e089406cd081807df07580819074e07ca073d07550866085e06af090a06fc097d08f507d207e5087f07a907c70774086c08a808ec08f008f6087107a108bf09070953084208d206cc0714058508cf0978083e068e0771076507fa0874072c080f08f508920729085b087307ae09d50822080f0855079a081a084f05d1078607be07a8082b074d082e086308450836085607a7087f0733084608e5081908150733081d083f0885069a071f08130827078706b508f807ef07fa07ec07e6088f0819076b070c06d90920073d06e70842064a0769080d07cc07c9071b093e084b0898082307fe072a08cd07d70884077506d608280904083c087307e307b908f807ea06b607a808600826073309b3096d07cf090f079007c6072006f208a90952080108ea07ad08740794093b08da087f06db078c0968087f089a083c06e2084008a307ef086f07ff078308770850085b0a8b08c8083e0704079e080a0749088708d108950819097d0852063e08f50959082a08070994059a0801083a079e0808066d06b207ff092908390884074e07f8090608ca080e082408340886098d079607a906c8074808cf075a085c070306c008c7075707f5079309080815075705d608ff079a07370966086a08cc080108d70851084407140804078b0864092606bc07e4084b08a407e8075d087b087b06f4097f07e3088c099906f007430868088f099e08aa08a507d108ae07d208b3068808a1070f07e60703081e09f1092807aa0825078c094e08d807b107410805085b087f07c406e1075f07c607e907a007522c66,
  0x723086b077f071d08a407a3096c09ab075e087107c009d507bf087307f3095e088008cb078607d7080c08c6085507cd07d807e107760756075a070807ce080b079c05c7074f084f084b08d907eb08230884093307b6087d07c807c1082508a40754057e067a088708de07e0071b081c08f308e706130876081806f1080408b60812078707dc08b40936088a07ec070e08d3071a06e507b00848080c07ca092d0823074f078407b008cf0770077f07ac074a086908300684075d074c0685075b088407d606d5075107d60806087c073707e7079f081b080506ca08a207e108a107c0087707a606cd07af08030983086f06c306d008790788090e0827066d06b3086707fb087907a605e4080b0746083a086b07b80980067c06f2079a094d078c07ea071707f708ad080b056606c80643082308c00811074e07a107f6076808dd07a40a9b068e06c8078008de07d107ed07be07c50896089008ad083908bb07ed08080857086b0937085b07a9082a08460867085207ae095205e5087308a90847067e088b079607bb0812084a06ce08be076a06f2081707ee07d1082b077b0932070707c207a107760883080e08f6075f08e2075d0813067709a808850727081c08a6099707c9085f097d07ee08d2077a08170898075a08b90785075208a40844081e07f40863071207a90800079f08fb077d078d079e07c206b9073008bf06c807a607e30828088b0845080d08ca08430817081b094a0863084d08fe07f9089f07d70846083006b707c608a407cb09ef090c08010822081c0871070b07f1077107af07d608a308e4079a07cc078f084b08f609202c76,
  0x85507fa08b2091b06d308c90907076707f90832081406d6079308dd07640764078f0818092408b206d40733085d07190813089d079d090c0801087707fb070c086c07cf073c0672078a07e80825078c099607c709770778088808dd08c708a6084707e4081c0821081007d5080d089008620803092a072d07050827087707c506260739092a082207e608b70689066606ed092c07c307f90872073d07f907e4068c05d1085a08e4080106fa08e108af084406b107f00764082008cd08a406e4087e087207c407a4083f086a07220960074c078e09a908ea0736079d09290808066408b80813080207220a43073008090706077a08520796076e06dc08870826070b06f50938082e07be071a081d08dc085307cd07ca0970057d0786078c085507f9075b086a0984080709210867080807be07dc073a089c0740080306c1081307fb07e707d608d70802085a07e007bd08680763089808000863099c06f7090509ed0738085207b9080307ee0774070708f1089b0750087a07ed070d0702075a08cc079d08ed0828072d0761068d072d08730907075306a0093a0a1708d3078806cd0868071e0810086508ff089d07fe06e907b5075608b6077408ec075e07b8076f089b0778086d081507f107ff08390865083908d7085c0879076d0613085c075507cb089906870743084e074f089f0817096c09f6072808a1078e0777097f07cd08b8094707aa074007c9084b07bc084307b108e9093a0861090c07bc083c08b5081007020751076008150708089008cf0885077208770721081b0967078f071007a90743091c072707e1084807af084f2c4b,
  0x84c08df07d308010769095e082c0698084907bb07c3078707b706c60805077d074d09ba08b008f607ed07ba0882078406d108a208a7079d07e9087007be07c808340802080a07d007ba082407ed0772079c081d07e508330940094b085b06e6085f070d07a0084a079c08c007a308ab0665080108aa084008510934088008a3093d0781077b07f0077506a2083d08ca07e60923079c073b083d06c007bc0761085309130778092d07b70815074606cb084d079f07ff07b5086a084a0931094107c407b507d808ba08340854084f07e607a7081907ea08f2082207a407f60881077507ce081a074109a604910723070c0867075e06ad073907fc071b07610961076f0836085007a20972080b084a07d306fc082c0849068c08ac07ec082a089b084707590750092a08c308ff0759094a085d0876078708d007d307890837066508f90879074607d108d107680821093508f4078a07ba092f0826093307cd08a7086a07280702078e08ed08f4077e07b20851083b0701084a0a3507ed079a08a808e10903075b071d0801078c077f06ba0937089b083608650727076a07e808ca091a089d08b708c207b20899082607f20931078f0922084e073e07fd0739071808270829070208ff086606c1085908cb07eb07d409020771089008d5077a0889094a086a071106ba08570780073006b507d4073d087a06b906ba082008f707500712085406f7068c07d1079c07df064e07610717085b07b708ae0767092608e607af08d208d7081c07db087906d5067607a30826077408be06aa080107d9093f069f08b30804079d08b90807089307962c4e,
  0x8da06f7083d0802080707e90814081a081607f7082907db07cd07c0086308a307c907b60794083808a9075a0883086807a009bb07c8097e07ed07e507bb087b073e074d083307a706c90944073006c3076f072108a907cf08f4088409c2062e0821079d082207f405ca089407e60739091107c108ab082207d507d808370887071507e1086507a307e908770860071407a30828089208e707af09df078a06fd08e8082a074f085207d4075008f509c506b2071f084606e1086d07b507c608f90696088c07ba0899086a09df079308f4089f07860863083b08f806a007f208b9081b08f1076b077d07cc0916064e06f307f307130841075f07c8075a083a07e5097a06e90844080b08a8081e082e090b07c00798090b07f70844088c07f20630084e081e06f4082708300958087e072207df0671089c074d087e0998096a080707d508a309a8071c06d707ba0837093208f907a908ce06ac076a0961092c0870084c07f5081e067c08d4087108f206d7089106f008cf07f308c809b307d8082c087207dc076d09310869088a082e08dc07a307da087306e808f8073007a6073809ae078b07a908ad07ef07cc07cd087d078c0870089c0823069e07ce08f807ff084e08090808087c088c06dc079f07b90766079b0a5a0635077e08bc077b06dc07cf072d079b0834085b085d07f7077508440988087b0850076807f908d4077e098e08d407fc087407f609b5064d08e907fd081a085c06e008a106cf0830084f0934087f085308e107ed090f07bd07970778090108db078b07d4084b071c078407f808b1080a078c075b080e09682c78,
  0x649086407990738076908d708fa0799081d082e078e07dc0732074a06ce08b60867052907ee07bb0876076607ba0936089507bc06ca077708b0094c072607d806e7093d092d08d30957070d080c07b507e6080a085307cf085008f405fd08bd07e206b008040779095b06bc080a06de06fc08c8075308a609c107ac083007cd07fe09a90845078807bd080a074107ba0687088d09300749071608b4075807c6086e084008a206ad07f90785082907cc0830097e07c508190876071f0986075207ab07bf08b608c108aa070f075f08880801076c096d073f06cf082a088f087e08330812083a07a207df07cf07ff07b8066307a2089a08a40849063d075a096108b1091b098a07fd08c3074e099e08d00768075f086a07c808570977090908f607ab082d0817075e071c08f00777082e082706be073606f40928086b077b08a007ff080d0792092c080b07d90734069307d207e6080809a506ed05da07bc07bf069b091707c60932088e087a090407ae0754081707cb07db09ab086b077e0741060509590970068f0887077f070909000832066e07a607d107ef07c608f908780755078b080a0779091f087807b407a10739078208e4087108d40883079f092407fa08410883071207f3090a082408b4084b07a80860080207d707d406ad088d070d0742078b086e0885077f06ee0745075f0692072e087809bf08a807ce074d08130733087207dd080b06e60879088f0a2a0867079206bf08150721087e071c09c8075a08df095a091607ea085508bb07d5071207f707a30780081306fa06fe08ca08440735094108c507fb2bff,
  0x800073a072d07b8091d087c07d3082606fd07ff08d2078b07e2094106e80825073c06d90803082f08ce07e808190948076d07de077f0872081008270778084e08eb081307eb08600968088807f50746082a0945089e085207b2074c06c00772076107ef07c607c407b207f406af076907f806b8088908ee08ff07fd082307d6088607a208bd06f20861089d0825080307600784066f07560a3d0794083d08c7071a06dd07ad07ac077d08820836083f08d00707081407bb07d907a507bf08e4070f088508140766079a0778084a086b06390724089c070708830996088e071308f409ae072607af06c2097c088408ea080d06e4085e08ad07bd07df084907c307f1074e084809b9089c064c0816082806f906f607a0074207e407d7086806ac06c807b5085e0760083605f807ac077e08d006c50849073e0860073809740875099d08cc0950074e081007ef0835076b0677065b076407a5096a07b609f507eb0680080a083b08ff086b072b08740813086f06b707e4087907300893083907ec0703078206a808e3090d08a4063008c4079a08bb08bd086f075f0826091d08c007bd07100918091308c107ed07ba07d5086c08ad07f407f70844088a08c0090306c9078a0973085506dc07b1074a094f087a08d3081807f908a9090009e00853073706eb07f60807077307db0776085b0887081e069b072a078f0864084507b7081707b605d306ed099207b3095008f508fa095107b8084b05d406f0075907f3076a08f106ad09bb08f9098e073d089b052807af088e07a007aa07da07f5064b0752087a08e706e6078a2c17,
  0x806093207b507e1088508eb07c2090308a807cb0890096807c809760750083407c30704085b06a1075909c606ce071a08fc09ed08cf068506d5069d090508d307c5092e063b07c107a9062406c909f307f407b607eb082a07be095108a6081d07ae075608440731075807d408c807b1092108560846087d07a7075e082e09c8067f0770089e0784081d08d2079007670a0f0998073e06f1077908c6086a06af08bb05d307a4082a08ac077c092d076f076407df06eb08650709084e06aa074c0716077b07ab0934075208290770068a0acb0868092f090c083a08c0080707c3061706cf086307cb087b084d0722092d084909ce08ab082f07bf08510873088f07010783078b08bb072806f8087d09060831076506d807b107f3072a059f06b908f9077f086c06d3075908c8078b086c05e707d507410790094608b307e90693097209e507ee077507cb082a0831084a065207e607ad0831088f07bf07ce0801080808a307be074d07fd08c3070107f507dc07c707f9080306c9098b084b081f070407a0072b06e108fa070a076c07a308b208dd097b06ef06a60832085608d4086507fc099b070c0826086d06fd080e067d07c707a007af08cf08fa07a20838078f08da084406f3081d07c7089b09a4068c08f907ce087e079807b8080a08c00786081f08e2078907ab08b70902088106a4090c083b086d0727080008ef08e60801088f084a090f0935097f076207e60847081d07b1077c087f06ef076b081608aa07d4061d08a807af07d307ea07d4085207c8074d079b0a32075708fb084d074e07dc086308962bfe,
  0x8fa076f093e0912091007e008ef0935085b06b2085d07bb082807e808de078408180765086108e606c607d9080608b6079c07f707dd091b07d807bb0789072f06aa08850845078f07bd07cd08e30901093e07ea07ef09a70a4f0818075d081106e90985079307df07f3078808fb086e08d107bf08f507e0087d0828070e077d095507410762070d08080820096909450894082507d80994080e07950925064306320871070708580824093d07ce07fc07b9095007b4085d083706e40877095407b9097b07ec0786081c089a070607520728089f077e074705f00794075307c504fc072508a90864082d07d508ad070b091207f306b808cc075806e506dc0899088e086107380869090a06e0080407d50827074107b2080107cb07d207610798086a09bd087007c70987094a0a8d078407da06a1087b08bb08ac07d00765089207b5080d084c07b207c9090d08720807083006b908990766089d0902087f085f069f092c08fe0664080708920668075408a5067209bd083a087507c407850825077108d6073708d80735084b095306ef07a2085208c707970831063f07a00808089507a90813073407e7080c075c08ce080f095b07400786075b084f08ed089608610733085109a506f706ef07ed089d07e907a009210a0a087908b1075d07990697093e0636081608f8077a06dc06fe07c007e4089908f6092307410826074b092b0882078806ee08b20706086607a2077c084f07130711082907a906a507ce08b9079a086c079708430948084a0792088a082a05bf07f0088808c50733080207e8085e06822c11,
  0x6bc08a6088707070832086c07a307a207e6092c07be07cb07d3089c0a1107f7079107ef07dc0742094108d9078b077908250830091207e1093806480884069507a0096208b707b9089e07be085607860701089c07d607ff081d06bd07e1083507e60751085108de0775083e0986071a08f90744080d07f007b1076407750870073307c507ff0708077608d2091e0708081b089c06c807ea076d077f07320811079f072a0950097607e707ab0a3a067f08ae098e087908a006da0862085c07bd07ea08c909cd08c607af089a08da077007f807cb091a08ca080c071007a9076d071b08a8072a08030636077b0773092708b10749079207d308cb087d0765082606b0083008f3090d0814075208f808f20925087907e50895093e06c4076a09870866076607c207e6083809b7082c0877075107f6083908b1083407da0841089407dd08950820080807d007ea0735076107cc0795087c072206fe0864095208970717098f086e07ae077b07b6092b07ca07ba083c07d107f306f1075007ac08e507c6083c092c08540869091007db072507a8089a079107b00857084a080707800875087c070d089a088e076c0771078609fb086c07b808cd081907f6085f086d06f2085a0826098508b308bf083d084508fe07f307a908b707e1078807c4088807ca06a0080307380879075107c80862072306e9084f07fa08bb082b06ad06460664084f07bb08b807ec08430873070907ae072b068f093c07840698091209a807a6060c083308fa0993097b070c070b09be0784077a082d07520769073607eb08ca08792c87,
  0x78506ed087c085108810882084608bb07fc06a8071f0775081907720834092706f70718088007a6080f07e407a8082706f30723086a07b2084007bd077f084a0815071006a8070607cb083c07c406d907ba083007e80683089f06cc077a08480797067c07c0077107d8077e094907f807930622073f094208db07a8074e067307f407b10950083c06eb07cc092007cc061f078a093a0856079b0839086107d2071b087507e707c307f20626069f09210971078a094507f80944086a07e308610a4507410831087b092f07a7085508880908085f0669068a07d1078507fd07d807d1085408c007ff072f07c506cb082b087f08d707cb066808c308fe07430872078207e30900085707060769077907ea0859077e07c3071708f209760858072907ef06390774075a0894095d0804084307ac086007bf0805088e08fb080e082d071208e808420966083e07f40891082507a408d107b2096308a2088507db091d079906c40841074108bc079006fb06a307dc0965075c08740990072f073c0888069409500707087c0862079a07c608a108b807f907d7080706ea0637080b07c8079a09da06c40789064c07bc082808fa07d6082c078a07850838082a06c0068d08c408aa0865072b088708450798094a08810684081a073807ec086e090e08c9085c097e06f007170898069908f30971072607a807db080f08b207e4069a07b3087e089e093c07a207c2087e07c008d1084b072d085307e906be07da06e9092108d007d308cb07b10708098d0828078406ff0787076d080c06fb07e9096b07ba08a42c1d,
  0x843084b076508fa06be07b207de08b80804082a07fb077d0a0f08f407d1086c084f09df085407340818067f06eb0729090c0886084006e80839078607a7094407e908150696089f086f08f2086007ec07dd089507bc06a6072207880860066507b907ba080206900865084c0708094c0763082b07cd085c08a8080c095f06ce09e106b607f0079f07ea083708690880097507ad078f075b088007ed08a9083e082008fb087708c5077005e20744075e070c062f080e07240827077607800810081c097307c307f208b707ae088b08e007ef071e0703088e063e088c0805079808b9093d065007b6080b076207620844087d0867093a087a087707ec072a079e08310777084406d807e0074008250a120816088c0878073308d108830756075a07d50973082708c30700070f095007cc074b08bb076806a508ba08b6088806f6082e08410736078107fb082b07bf0853072b0874082906d807240886085206c409110863086a08f8085307c5069008ac07d606c908c8086b08760a4d08cc0849093d070f0769087b087f07f508e907fb07ac092f07800729082909c5091b082206aa089908c007a8085d071907eb09e708c407e607b2071f07d307de07f908fc096907ee088a096e0846075108d408d707c5071f090408fc08a4074106f409a306c60848076b08a007fb08800785081d0810084b07bf073608a3098808d5084407c10878075e07d7065407a007cd06bb082f07ff07c90792067e0821081908d8074b080e08af081e073e07c806bc093c067707d6079b079d08a1088307c707f02c25,
  0x7fe075f07050663080e08b4077c0839082a0838086e077607ac06ef07a807d7082d07e707e1088b0867072f0865073d077707a907a6084d0936080d08f407f6080908fd079907990945080d07c0084607d209a70950082b084407d7068108a407a30863087705ed082f06d108ed080c0739079a082f06d606da091707ab07cb073e079907fe0819069d081b081e085108ab0988084c08b008f7079607ec076a08a906eb084a080407f707fc08a0082c06c70785075a07b0087f08a6072507db07d50871080705d507f707cb0768097b067b081d07e807a707c307f40897070c07e1071107b4065a07e1082b08bd07bb073f0879098c081308410780083e07cc079a092e08ea0991077205af07e3071907ca076c0952075b068e086807aa075507dd07fa07ee06620825078a07ee07b909060683071b09230783085b087806fd081608cd085a08e1072e07da0839072c081f077008a309e507c3074d07e3081806ff087c0834071308c10778083e078c088907950979077c0872089c0701090707150890082a08a207a807f7079a098208af0790071609bb07d407c108c807a908640950077b08ab070007610729068d07e60800089008280952091107620815088c07a40917088a080207f806ac070407da069b09dd098c090107400933083d0731084e0793073108ca06f607ef07f10ae008ad09520aba08c508a70937087f093f0789086f07eb0907072507d90819071407a60710086d08c40911080f07e608a7089607be091b078d071f05fc08dd06be06cd083007920801087f08702c49,
  0x7cb075008990913083b082f08ae093106f0096c0818084a070e0807074d07a009700709086207ec07b6079c079b071e079b09700792060b0795085a082208d8082d08c3079a06bd07e8074f0747090f09af08f408c307ca075a090608000721065a06d40809099f084a087408a2081e085206f307d109b909260679073706e3078807e7081f077307a308bc0834082c08b5080107c9081a07be07ee08f107a808bd08d80861086806ec094308b706d408340745095c094508ac0703080507f507e307720717086808dc08f4078007e9085f08b807b106e0081109a207bc0886088d087e0838076207350759086b084c089808bb08a3064607ef064f08dc066908c60885090a07dc092e0a2008b408ae088f080407d2080007de07580648070c06c50801083707d707f407f9074507dd07b5068a09d0086a078107fd0936070107c1083808bb08de0801080c08f3087707f9086707b80733080a089d080f083708f407e80897087d07eb083f09e0078a079407ab08d8067407bf08f808b30a0308cb078c06d108d2084c07f2094b0740081c07580ab60a220734064308a7087209030995084906d807d307a605310742082a09040920076e08a707ba0897084607ea0607087b08420750083f07e008940896071308390940058807560720079d07f60841080a07df0787067e07be07e006ee073508d90808089008e408cf07a9067b087e080a0864076706b5081908aa0613081608d507ac08b706d608ce08ed0719077e07fd080e095e06df090606ed066507e7082e08c3077b075d2bcb,
  0x75306b907a1098208a5094308d608f30989071408410701081408e607bd08c108c70832075e08bc07a0083d07d208630a6a07b9080d068c082807310774076b075f05f8088607b608bc0616071406d6072e0856087c07d3081a08f4073708620836062607d70886073909040856078306f1092908d6084a07f7076f073b0815082608c106b50891093808780786085b08400799083f06c907ed061d069808da07fe071f074306fc087c07ce074e0900068a08a708ce07c807eb06b1089e08d507aa07dd072708c5082207130a7a078406a4078306e406c7086107c108a4096408b307f1084509570952078e094c06bd07a507d00820078707bb089207c5081f087a06d708360857080609310840082b07ea0796076b08ac090d08730740078d0694085f0742084008d8081d071c08210790074c076108df079f074408b807db07ae0694085e095a08100754081c0727080307bd075908bc07cb0862092107f30737083b093a07b1087a07a40876078f087a0a360677097a081607e107d309d307d507db073a08e409070977077509a0085e077b065907a00a2507b906f807650798079f07b2078808fe089407da06c30775064a09a607ea07b3078e0759090e08570798078c0827082c086b07d308c2081e08df089508b108ec08da0837096b077b07bc07910682086a0726085b08770862079a0762088e078e0747080807bc06fc07d8092a083807760713086307a1077507c6084706d8084d06f508d8079c0600083507b3087507c9083107550813077c08e508a308790a3f2c16,
  0x8b10888075e05b5078f098906f4094608b90838081d08f6089907aa0793074706ed0772072b0887075d0765086a092e070c071407d209a607a5098b072506b90841089407a508440a1f098909500770081f07ff07f708ac089408c008eb08e8089107d3090c0830082607bc06e107c30981098d07d0078f094d084f0733086e07fb0864085c07ac066a075007f7073a083b083608440863071008fb0895083d082c08f5082707aa071f088707310736080f06bc0917075e0907071a083a06f00830073d08ae07f607cb07a8072c0960078f087c082b086006a2073407ca072e0721088b075b073307b9081306df084f05a2086807f3075209a1090a091407460a1f0950082c0703073206e6078d0765088007e2098107fb087f083207fe08590880067508aa09a50689069908720852099207d906ea083709090779082c0854088308e907ca06a6086907be07e10901095707f407c4064308f50916091207fb08060738068109c007f508a407c40879074b080a08c0077f08e7088c085f084909bd07270724084d063a070f06fc0782087e07570880092e066d0822072a0849080a06ce0840069c06a60848089b090108fc09480665082d07ee067806ea076b085707e9082308a407db084607f007c406dd0853079c070f076407f0079007b808e5098f0783083f078e0a72078107e3084208bf07d407fd0822083107390860085808aa0745072f0884090109c3087c0793080f07e5088e07e407a707a508ae05d908a2073b07d80734062b07080778072609f107bf087a2bc3,
  0x88d07ad0739086d070e06f30806078506d3070c07be07ae07d1075908a6084c0838086a089f075b085f081707930792072406e007cb08be09be0890071a085c09e4077908b607fe080208b8071c086b071c081707f907bb085c07db076108000867090108960809078b0832085d07e807b1086e086908bb08df086b07c0083c087108760858084208a108460711070c086c0832088807eb086007c3081f07e4077c084d0836097a08ed07a1080208fa0817093b075c06bb077508b9075207d9070007af080d0754086c07bc079f0804090808da089d09780749083a08a10772086407a107cd06af071b08c107af07de08b209770762078d0647087e0718072a0864066b07c9075306b707d607600775073808b4084608a8069f08c6072306af092908680760070709280830079408350802086407cc06ef089908cc088a0815070c0779075a088307b408e406ce070809040695093509ce086207ff08a1083607b408c006f807c7081f07ff0986065c087507c307f906ee07b60847076008b206ce07fa09da074d0818072706bf089f086408470781092a086a08650762082b06e908e708160872080908d7065c071808e808f207df0883086008e309a1072f07ce07c807df08b008d007e80829080b06d308730664086c08d50897083608aa098907f506e20a5e094908bf07d007cf07a60638083c083c079708e908dd07a3097e087b09240769084908820703094607fa080e06e906f3072d07ec089d073908f308a4078e087c08ce089307530813095d091f09152c49,
  0x73807f207880892084f07c508f008ae074507670854091608ad086107c2092609b2089c087707f408af08d10702077507d90814072a07e20878077d085b068907b7094a087006e306dd086b08bc06c4083304f907d4075707bd06ed07ce072208e2080f0709077f07dd06f9077c0748083608d108af089f079b075d0878076f0871088208cc083c062a08300860090207b7095608620797080a080a079206a50659074607c2076b07960851081106f407d9095807400920081508bb079207090823081f07bb07da07ad08f7062306da079d07c2078b0888075707c2083a08b706b206fd08d9090a07f7068508340823083e08b507c6075909570953066c074b078607c107850816071907970833072d08bd06d408ab07c40851079d085908890803078009e008a107b907a5082f080107e406e008c807ff08af07c1072e08f308b908f5087f095d08a80859086e07cf08480790073b0861089f06f707a307c50874096607cf07b6072d093507e209ad07cf07a00920083f076506f70908091309d90790073307fe083808cb079306b407bf091b092e07b40865081f07c207a408e9075708e307f8076b088008ed090e075b07fd08f0085d08bc07a0084c08cf07bb08fc08fc07e5076d085808a8087108b808de067308b50727065708e307ca06630872068906d60765083607f90724081b05ab07e406cd08ed0855085607e807ab083e07b6095d07120744083a078f099d0866079709a708ef0796080807e0078a081b08d806a3082b084d079d07a4079406702c3b,
  0x70c08ae08e108c20916090408050709084c069b080f0795089408ed07d608f0092c072706d7074c08e8079406a6080207900880085b06fb079c083e072a08d507dd07ad098307f90797066d082008c2090e0a4008e108ec07420763075e08050873084008e20704083c071807c2098a084408030873070d09af0800086e0821089506ff0740095e06eb073307e80847079508610865076b086205c50935084e072c07d2082a077a08ad086608ef0757089c092b08a709820792078807e906ba07810584095807b907ec0700072807f407a908150849070c083c08a8081f087408a5083407e507f1083a07ab077607b6080707fd08850791087b08bc08f50798084607b8078b0856080f076c06d10776090c073607da077c0876074207f108630697093f08fe072b0758084007b007c308440716078507b90941086a07af083e075a0846092108a607dc0807078e086006cb07cc06bd0854076706ff075a074807a509db08db081c08470873081c071507ba0701061f07cd07be08f507b1069908070785080207c808fa098f078008e608a807a1094c07b7095206da07f908b4082209140867084008ea088a0780095c07b107b20977087209dc0736073c081f099d0959076f07ec07ea083306e108cb07e507c808cb080d064b07e906f20803073f09130738075306c1074207c407d0082207a208f309a9098c08620759076b09b6077b098808f20863095007b7067408f3092d081906da072d08160883068a07a9077b07f6078707aa078107c307c306fa2c32,
  0x87908fa080a06f7073e06b208fe0767090307d4092a07da08ce08c0097007c3093006a6080c086b07560751069a0724080307e5075f081c07e707aa082408eb0795087c0742093b08b307a508ae0708075b085708890838077f084106f20706093f084d08f606f408da081206f008560710074f0a850823095006dd09950879087008ce087c06cc070a0742092707a8072407fd086b07ae07c907b50888084b07ea08ff09c50800073f06a8066907c7080007ff07fb088808cc081808f0089f074c08560944079b093408d0087b098407720836074806c7085708c208a407dc095307d306f30865083c08a407ca05e707fa07c307e4085d096608e1088f093c0874062a0916077007f0057b085b088e07ef069609be07a309dc072007f3095c088608e108e40754081b06a006dd079107f60823099a0758086d07fd08a1061c08d3085f08ba06e0083007c908c107d806ee063a0782082d08ed091406c2078e07a907dd07c0078b07dd08c907dd07c407540677084009cc08d60b2106e6078d0977068f065f07f3083c08ad08bc090006c705dd087709ef072c06db0743085008bc078d070f08190718073c073c09100758076d07ee0805089d06eb07dc0757095008100837068007ec074d075308b20773083c0908084a079d06f6091608f8083e083008620831068e084b079f074c0911083f07d5070a079207ab07f206c30800079707ee093d088c078907ab0789098d08de07d206e1078d05dd06c907d50643080c076907a20721073a07ef08372bb5,
  0x8c408f408a107fe0a1e087708ce08a307c008d90759087807c4073907b1078d074e09a1064f07ee07f808f907a5080207bc08b9072e081208130815080208e20833070c07e7080907210730075d0765088b06ad08e60744081b08720977086f08130a15089b0856070f083d08a208b0077a078a07ba08c8080f0842086b0871080007cc075f089a09050805091508360901073a07330899079a06d207060798078f08d2074208b106cd081906e707c40792081107c607f60833071d095e089b0828087f08a507d008970868077d087807a9080106e706cf074c074a08770732080707680899098e0885073f082d094108aa080707b607c806f107b508a807ac079e078c08bb0854093208bd088307d1090d092407e406b708ba082f06a207c7079e072106f408340750081806eb066708be078c08c4087a07820856083c06e2080807e50781079109a7083d074a087a080807d606ea08d108720970095d08a6088e079b07fa073f0740092a08c1079a079209200856082209af0932090407620774074a08c70734075f08a907e9081e0810081a0865086c08ef06ce08b707b80a9107f407180753089b091906ad096507db085f077208df07f807a507a4074406ae0818071c07d6086f0833085c083d079308f907f1073008820728085c07ca097708b507c108d9079b06d2085108b5083406b3089c08ac08e408690689087b06fd078e086e0897075108ee08aa07f107c808a407c708f80871072107660816085f081306e50826084c07ca086e2c2d,
  0x8ec0772083407c208a107c307d706c70738066a082a079d089d08cb07eb087107b8085c08e8077208f8070e089608bc07b308970856076008e108ca075f07b008ff0648082d069209420892086108f807520a2309800808086f0687079506d007fa0643081507ad075b060a06c5082f07dd072607f5093006fb088906fe075e07cd082f07d808af08a606b10784088608c30871079708060724078c08e908040868078408390886070d0848072d080e07880771076e080d06b107da08c5088906be07e90947096208b0086c080909fb091f081608f208190a4808ec065708b8061f08e00789089c06840776075208b8086f08b007b80694094707a4080707210836080407190869097008c8077208d3091c09510754073e06a409d1070f084409ad08ce07e4077e075006d3089a074c08a708ec08b408dd08df079b07f506eb07e8088307f8083c07e007d3095b0961078e07810877083a082f081909910715079c08c208b7083109fc07e6072209b7085f0ac0063e085c0872072c06cb078d07b507a0085108fd08a708e505f507f4096f06f5076e07ab079807d2080b07fc0862059805c30930076f09de08270881087a08360743091807b1078a08d407b30940070f092f080908a709760801082c08870754072906cc098607ba07fe084b06ba06e5084308cf071e07d80751089c09440880092307f6091f07df07d00716078c06b0066507f1082a09200a7f08000797078b07a506c4092108a708a107b80774098f08e307ab07d707692bec,
  0x8a608b807fb07d907fb07d407a8070f07560818080b078307f6076a063a061c08f307da081306fc08210663084e09a5063208c607a907ed07a408b207eb064e082b08ca066a086f0881079e087c07b808f906ec08640a2b08a8080c0659088907ac078e081007480705086907e00796099509890677072807e7077d076307c208a20838083908f5080a07f1079e08bb088b083508cd06b607d208160783088d075e09ad0818078b06eb085307b209030835085907ea074f08f107f207da078909ee079a095e07be082008ae07d909030837079c082e076d06ea08ff089b06de076506e207ab083b08f6076207ee06c90862086b07ce0705072306d007100769073e0929079c06e208f0082a08ca087b063508710829080c06cc080a0787073407ff07500909084f08c107c70819072a0995079207c6081e075808aa06ca08ab06ef068c06ec081f07a9077c09b70789065a07ce083a075209ab0748078507a1088a089807e2087e0827083e079406b8077907ea081208ab070808a5065a087a08cc087c08dd07cc096f0769091908c60873086d07b309c508cc07d407fa07940906068d075006510683098c06b7078f094107ce0849065c0833078c0819089108c6071608550739096e08b607ce082606d908790917082e08d6074a07ef07f007e5068807420934077c085807d8076a07de086108150a1909c907a807560815086208ca07b60775095406e4072d07ca074b062807a007410769090c088d076b079907f1067908f606912c16,
  0x810071507b4084c07da0733083a097808500714077507d108ef077108c0070d0810097a079006ee07d2075409080958081d071a0770078b076506f008fa075908f407ec071d090e08d8073507f906c6080707a5077f07e707430863068808ba06e906ab06b607c508f2083b0668080809ad073507a4090c06c308d808ed0835072a083f086207b109fd0878083a0670087d07aa095a0704092b088d087e07e507c4068a092e05de08f406160745079e0879074707b0072f082507b8077c08b107ad06fb071e077e085a094709c709c90697076507f90782070f07d3079b07b206dc0788085507e4082308290795067f0727095608e107f5074508b308cb08ab07ac08c5075f066006e307b8088307f20776086608c107b5092c089c088807ae07d808cb08b209af089b073d097f093408d2085d08c3078c083707f806ef08ee070b079107fe06f9076e086f0aa9081c075e088a08e80905087608070654083b0ac207ed0755083e087d079207430879078c08310798089608130896070207f807960939078d081e07fc07bd07d406eb07380832084407c707b509a5090408f907d90706090a08cd07a608f407d4096d08e208e80720083006ab07c107c808030898090e070d06e10793070806e0080f092c07c0077608c608bd077e092c083508210784080307c007ce071f08380798088c09020956065a08da07f307d7080d08b707b307510810073e090f07d10698096f08ee09e1075707e209a007d70956084e07fe07fa08092c2b,
  0x87b092708ca082f081407ea09fb098f07c407c007980825073b080207db08ce08a10870078706ac086c0854099007f408af082408d6081907a907a7079505ea081205da0716076c080a080b059207b706e809110758076107e7082c075a085e094108b10787091b088c07e307e808cc08c508a708bf07660783083f07fd0823065f06c60841083706f1071d07a70651082f086f0923068c072c07d3085b07f406690763099d07bc076f080e084e069c084f0754066707b808e7088e062d089f08160718092e076a0727081b06ec08d60822079307e008db087d08ea077908e806ad07a706d2081a07fd07d0082d08130907080f08060829081108670801068d07d6087d0836073406f5076d07a606c207e2095b0858085406e6079a07310742091607430831088407f008da0940079f07f708f608d508bd07890774075e05ff06be079108fa073908b30808082e0859073f077a06210768096e067d07280928088708c20772081d089b093c0806079207e407b00606074607ab07af09720831070b075207880809079f089d08ca075808a80734094b07a30892078107ea09ed06b10a62077f084b06d30818078c083c085508210673086208f20790085308e6093706c6088c069607e5088d0783071c07ac083806b00829075908f00a67071b086f083108380720077808ac093b07d507fb08bf083f086a076f091f07f6081107b8075e06df07f1075407dd0710087c091e08ee0954083c070c0826063a08d307f20a1a079f2bde,
  0x7d0081f097c07b5093908bb084b08bb083708fa087207a1092907e50772074307e708730823075708c9084e07cd080c08d20971082e07ac08b207130824091b07ec06de0773094f07b607fd08f609c507f407d108a609d00778062407f4070107660702087607a507aa0785075206e508e207780890081f082c069b08920762070d07e9085a076d092c0829081d07900a2707cd086d0950092c078a07c708b30615092e074807e80814087507f607a4085507480721076d084f082f0915078d07c30755071008d2071808a20802092808a008250821088b080c08d109130739076a06ee076f087807d90950078b094206ee07de07c8092308b5084c085407b8086d07c107dc084707db06c30742080a08a908be0826071408aa09c6071707ec0880070d08b306f707b60909076207de0825070c0681087f077907ce07550848087106e309a706ce084a0781070e079f073907fe070607720a4508130853092908e00757075608af071408ec08f607bd06f007d40853088308a608aa087b073708df089a0974063c06a70787079008ac080607a5088b084307a808d40716078708e808cd0849072808f105c305e00737076d0950083806ac07c3086d08ec07e707100781071908bd07e807e006a306bf072a07c0064507fc085b0847073f07e50926079108c0098e08af07a607670701080409b60849084a086106ca07e2090f07cd076a0834074d070d06e0076b07d6089608d70813080c075008bb06dc07cd085a08a72c45,
  0x82c07ef088f075b070b089509e5087809c508b3087b08c808f607c7084a074a06f90891082507dc06cc0772081e073e07c4082307d70691083106c606f507c60911089e073206ff08160686091708620923086907f4089407310675091d07d3081c08d306b9091707b6095809f409a606fd091b087807940805073e0804079907f70788079e085d075e08c908fc08ad069e067208b7070a07f5084f07cc08cd0866071e07ad088c0941095508850803083e077907cf073c07e006d507ee07f006c6072f075607ce07dd08b5079e08010771091a081607d406f70761080707b907b9079406fc08a508d8099c07f507fb09450841070008f908be0792083507480881086207da0775086a08a7079b085109bf077806e107440a2f079e06f008ea074709b10a1c08bd079c084d06c208f00927073007ae07ed075708720860090606ce07d608630826087908a3088607ed080e06fd092c0785070b0714066f08b306c307b30751085807100832073e087507f607f2081407db08de081508e0080707d507a308dd0706090d07660842077c086007a007eb0799072e083108f307d309d707f30714086608a3080f073807c8067408d5084f08f907050628092406d107e8072406ab0834075408eb07fa091d08310834082307ca06e3072e06a708d207ce09c00806076407f10800066b08a8069a08c5088507ce07e4080d0745082f080b08b3088d08e408b5072507be0750088d078f0988083307ee07a8091d073f09022bc2,
  0x718082206c9082f090009ba064e092008b607d707bd08d2099906d9083c075a099107e6090d088108c508ba07bc076608430902070d0851081a088407e407ff08a707f5078607d1067907cb07ab0888080e08c407df0715083d094f075f084e085506ba0782090608dd080d07730785081707db07b707a807ad091008e1071307e8083307570884072a074107410828096307dd0a2607f2085f074407fb07b4076d08fc07d5068e088206e8072206ec077e080d07a407d20955077a06c3078009290720081409240828079c0a2f095908010749074c08ba088e07f508f8080d0760078f06bc07cb07b907e80635091908680607085108600946087d089d06bd06da092808ab0766084a065c087806ae072906f10716075506c007e4082d08ec085608b1099f090408a2069e06ae080e07c80807083407bc07e608a8089c07da07c5081808320774079a07fa082b07c3087e086b0740084907760789081d080b07ff095708b70779077906f5090b082a08cc08c308b2097b082608c50866086307f6082506ad0864094b07f60804076807fb0862087808e00817086106a607c808bc0802081308b306f20841088a08ba0829080c06c0081c0857063b0656078808c508bb0903070f06c507e1079f074b094809f908c2093906c10660080a073307fd07710985089a07f7079a08dd08cd08b307b8068508d1088b082b0959092908ea08f706810891077c084f083007be071b080507c408e90813064108a608862bd8,
  0x6b907c8068f078d083306c4089e0748065c081007e5081407330836077d0837088e08940756090a07be08ed0831080d0925091607ae07a7072a082708c20846074e072e08a6073e083c077a08e608440794064308a8089a069907fb08d4088b06d00891070707900803095d08db07bb06d7071208560764075406ee07ac0852088707a2083d0806088f077108e5087207ea0753091207450761085308ea08810824080e074607230aae08be07de07e307d806e607e106c907f10894071908890796080a09c007c9079107cf074207d1097c09590880078407e90886085908b5082607d2078a08a107dc07c60858063a0715083106f0076a099106fc0842071307f608cf06f7083b0804082108440791086d07f2078507b2083f082b07f009ac0950076c08c4084c0777081807e5081e076f05f70831092306a40727086f0767081d07a6089207b10850070808d307b007a8076b0884097908090823080307bd075f0755086806d9079e06d50721064808220827079e07ca083d08980713064208c4071c070b0976075007e208ea078808af077007af06f6086407dc07690925080c06650942080d082a090c07d807e607a207e40863083f0939080a07df071009bf08b90755070407a108e208d3075a07a2098206ed09af0928080b0615076307d507d1083b095c08ab094d0765091c087306cb0862089a080a08c6087e08f4087308980977080d08fc082e085208b6088208a5092f073d08f8081107e12be0,
  0x88f094607cf082606df085d092708b7096607c40751076607a409fd06cb07eb07760744091908d40741072f08aa0a1307e508220891073107c508e4080307c7081b070f06ec07f707dd097107ff0867089108ed07b8087f06dc07190785063408a4088908bd07f9065c078507230847081a08af089907de082a080707bf0742081906ae07f0073f08700810076c078c0810086708580811089b080b07470791079c091c079806f907d8070a06b5089d06b007c9074f05f007fc082908fa07c709300788081007c6084c09d4092a07df07f8094c0823080806d8088f083e074709320793096e089207390875070408aa096307820896086e07cf06a708e1084f078a086a084406af082d06f70847084a08ef08a3085f084d093607ec0801075007ae05c309580805084706d008bb07f2084207ed082d084d074c087906d608c50a1807e008f608c9080e08a208f507750756075907ae075e07e60a2f079c07ef07ef09bf07e307a808c808b3087006e0089d0728097f081609f109420770082a083c07c907fd08ac082c0985081208f708c50728063507690865079d07e5087507c408cd081207e90776084d07a00a26080a08b707e206f007d10873075107630895073c082908ab07e106d5088c075907fc08610801074b078c0891095c08bc0870085006f90689084f086008e7086c08470a5a0798088808b908b4092807c9077d073808d4076208f50844081107a00802092e0763078f09c108cb2c0a,
  0x7b80812096b07f1086706dd0a06073a08b7087b0769091406f608760714086b079c06fb07ee093e07780903065007f108d8085307bd0787083e06350883087d07b50a6a07ab072f071b07790832077c077d07a4088b0733068507f3090006f2091e08e10565076d06a609d7082206ee08b1067a08c3090a098a08b907d0081f085c068407100959085b085f086d078c063007df077a073806ba07bc07ba0804074a086007dd0773074d05f2087207890798094e079808a50952080e077d08c107c807900708085d07fc072007eb082e093b085c07cc07c7080d07190886092909280867094808b507e3074e080a09e2085308460888081f083706ff071a07bf081707e509dc08b707fb07a908cf078b06590909087007cd08ae092707ce07dc07890849070e07f1059507db071006ec086107ad097505f807d6080c090f07ce074e09160938065507f6083c08d107c908b2087c090507a205fd07db0748089f079c098e092d072208530859078a0781080508c80697094a0a1d093e07640830091a08ba06bf07a707bf07020867083a0827084d08dc08230861065f074907bc099308b0079807a608db08200763077807ab081a08d4088e093607bc08c206c407ec091d07f60793063706600913080308ad07bb08d8076d078e070707ae07c507a008f207dc087f07ce096d085b087507bc082208a607370774090b080c072907a608e20852070a07eb06de07df0830074b080d0766078607a32c04,
  0x7260844084c07400981090008950843074408cc077708fe081708ed08ab08ac0752079307290877082208df080908570709091b08fa087b078c08b90769077f0813079e07c109e007d10916082b08b5077f078f05e20820067f0717083706f207ce0834090907d5085b07ed074207d1086f088507a1094108560809083f08590a1b063408f60667072f0887078f077708c4076808d20838094805a8078d087d080a086308b107ea088d081e07e5097e082108a60795077107be07f108d80838080d06ce08dc089408af082f080f08d10845084e07f8076f073c07820666076407be09b2083508820840083107c4084b085208aa088009670945089406e80874080a077306e208bf089607e707ad0725060706c2083408c6080806a8084f068f0831087e0784085c08d807ed09c806480878082206860893070d06400755078d06ec082307ef082506cf07bd07d3070a078907a307e2087809ce079b0803071a0962084a06940894078c086a083507a208ab0658067909d80798087d076c07b40677082a06f40924080508d408dc0936080b08b70843087f0847082508c50799083807eb07ff082f074b095e086a087506f40790083209a00726074008160851076b079907af06ac07cf091f07d30874083506ed083f077b08e2087a091508630835087d08f406f708f107e3087606d308cd08f2079b077308bb0658077b08a80709099307ae08990841084207e806c307f408e907d707812c07,
  0x8cd076d079d085906ef071c088a079507e90659082406ee07d2091309090809087a0769082a07a006f4074509d8090407db080f0786070c07e30781072e089d07fc092808ad083b070f07bd07bd090e076d08d607cf092807b40760075708a106ce06d6079c05d2067707a8075a084d08d209ce08c107b1074c07b206f00864090c07b307a60706080c070c06d107b607f907500a0b06b208a9084c0984066c09ad084507ce09ff079c06390878091b07bc07f3089307150807062206f7089707810702082b08e207c40710085f0864072b083b092608ac0841082f089908fe08f4084307da070d08a40808078f08010733084c08f00633080607da05f6096008b508a107a707ee07a307af079e08a307b4085207db08ab083406fd087107e706bc079b07e208fd0a6307ee080e08d7075f077d08a5075b06cb07600774085a07b7073907c9081b0770093b0a5d067606e707fb0819079207b6080e07ec072b0800083e085c090708e1084c07d707a9078a07ca081c07b1077d080b081407dc079708920715083808f70812075807d5084306d4069808cd08b107bf079a0866081b08b0086408d306e707c307f308a20783078b089d07830775070607e4084e08ec080607b709a6067307e707a007350766088e08c1070e08ae08f20801092007f707fe0729074108f808f907e70a6b0871069e07d307b2080e0863068c067408fa0870074604fc081c07d106e9084907dd074708652bd9,
  0x79406a608730670086f08af06eb077f079308b9081b090106e906c5083d07bc0825090b08fb07cb091307ae07a70746075b0972090a08a8076e0803083f09f608660928089e06e7086f091307b1074f0677089507ed0703088b08540848077c0a4307ad097e0861069d09ed08d5071409e9073808d8083e085b08d208cd09d308e2083d07bd0731089908a00841087f087708a0086a067e083f08e506fb086f094e07ae065406f80613086b0760092e067f0889081f07bc07a608860a43089b070708f008b507b6081306d50847068c08580852073f07bb06f5093607c405ec07b107e9077e0794074b070807cb091108900985086607f107bc073308dc084407d9079508dc087007c406d607c208f9075a07ac066a084407e00910085407190a100816073b06cc07d0098607a207e708e7084606c408e9095807c6072806b6091e0832087f066506eb085f05ad07a508dd081009460878072f077d09bd07520669092b07ae09170792076909080888077607e6096e06cf06ca0803075c07c3089d06bd07a10717072107a609600901085108ec078107a8085606d40715081508810746066b07510804071a085406b307d007d6096308b506d60808074307ac086c08620819093f07aa08ca088408d408aa07f008a6089908ba08bc070d076c0761093607ef0878075c0992079c06f208c606d1089a093b07090889087507830969090807ef06fe08d707ff087407f506fc07e12bbb,
  0x76c082107f9088f07b50843070a0936075a08480889086608bf072e075407d1072607a1080f05f9076a076407d3093b077906a3078a07ee083c0741093008470812064309b0087807f907c908c8084e08a9085b0885062c087e080b0883073a07fa073b07e70757079c084308a5061e070806dc067508ea07df08d407a209c8061508fb097d0881089a08b6087a08ad07ea082507a3075b07cb0963074107d6076608b4086e08d9069d07390a09085307b10774076e08a807a1080e08f70937087009a708de078c07660805081407400771078707060856081506f806f409890776081608c0075d0733078f070d07d007e306bb077d071b07d0085d07730742097608210837083c082907f007f308fd0940090507e90812075207a7078c0836098606a008500729080e08810859080a0770094c08d2073d07af085b07fa08b40707064609130830088607ac06f207d607fa06a20a980803074708a9083007d8094f08f506760808078e05e606f507f90861090306c10637078307e9069608c807e907850766087c08a5073808c1082f07db086a06a7082807ba07c908300716080b0859078e07f007440855085307fe07f207ba07ad06d5086a0873077608da071f087107e407c007ea087007db09c907f709a00836087309b90756098008cb06da07770665084707de07a608d00617083407bb07c1070007f2097b07270559089b0858089f07890882066208cd05e606e02bbb,
  0x88507f008e107fa072b086f07ef092f089b06ae0833069007bc07b607c5093e07de0957078108030a34085107db08a6072808150863062908ac073c07740830074e083f072306c7083307aa065c09cd072b09de087d09c208eb084807fa09d3080e078a07d407d4064709240934084406e2072806f606dd087907fc071107e1095208b907cc0817093f072107b70837092506d506f40760076406ff07de098508f5084207d30736079b094e074507a2076108d2086007f6073c08d3074207d4068c08af07aa076108070869084506db0794071a07f80728096808da09010701075d0898083605ff075108810903081108ba08530878074f06f907f707a5085407f007c4080507fc0851095f07ae0692061807aa0826080b0803071906b20737083207ec094b067309ab0824093609170917083b08490798076208a2072808db07ec0747084c08d2070407f6084a08290759086307ee09270865074f07f808cf07cb0a0808da07ea07f506fa071e08e008af08700855074508270779094709510844083d06b2090e084808f50979078f091607a10814080e096507f3082907b708ed08ae075a080307eb06e807300706080c08aa07a60814072d061a092507280743085d08fd07b2075f079d075507b407e706cd08f2081b07e30857087107d7084607cc06a9085f08e107dd075808fe08030802090f095a06fd074f088607c7086408220935068e0695083a08ed06a32c15,
  0x6e4063d0915089c07de089f097708620868087307eb065c075a071e0999083c092208b20781081a08bb07bc077e07db081d073f0739078a073506dd06eb07dc08b6087906fc07e606d40a210805089908e1080b06d20821075e087508f8066c07cc074508950874086408540794076c077d0938074d07e40725072407dd07fc08cf085607da0615086c082407f108e808a007e2082e07af0837076a07d507aa096e084707d5086107e407eb089007ef07a8071a0712079607c307fd0860080c08f1089c08460910077308d8080608900803080d0796076108cf06de0769075b08b4092a08850608086c07ad07e107c1071b07410733076b074f070008960894071e07ad082807b6079607dc090e07e1075707a607d1082a07e307ab076209a606ca088c085b06e109070810055908ed0894098007cd08220877070c078e07e4087a0725084e082a08dc070608c9090a0825079c08bc08a507a1072c079b0717096a0957069c094c07ff078e06a4077c0912071d076108af08920742082007bd08a20694065a0856085b074b07c8087e0781087c07e607c507b708a708a8083b07b4076f07f9077d06ca060006dc093008f207a508b1088107b905ef07b705f1077307f9075f082c07b307e3085d08d8089c099b08c2083108250729080e0816081d08610970075c07e6080506b807a0068e088e08a3065b0759089307ae089506be07b5087d0890086c084d08552c16,
  0x7ae082d070e0819077108300765074c099e07d7072f084d073b07410835082b095608e6074e075e073b069207410838079108540718090d07040858078806d207b706f307e907f3075706b107820953064e071906c0094f075606bc08f5085008aa094907fc07e2077f08fe07f8081d07e4090d07e906e8081d0732080a074d094307ae07b4085c06ec07990761074107600907090308c308c707460892070f081107d80898096e08220706077c087b082208e207e30908083908fb05e5074208f10741074309f206b3094e087a08ea088406d1056408c70692083e09ca07a6089c07b207b108a308c1089206cb093a087b07dc07d008a6076a089608b608d407d406e8071807f407e0064807f80851071f0652078d08f40819075606df07d507cb08d707cc096a08a10a34084807aa07e4066f083a0831078808c4078f070b074b06e7083607a707a0071f0739077d08980848071f06d008850837081c08c608c8061e08e00689077b08fc08a507b60803064b0849070e0811092f076f089b08f7073c069507fc091207ca0713078e079e07a40839088607e3075d07ac089307a007c607f1093007da07f406f70818073c0784080b07d6078f097507ef073607c9077b083e07ec0879080308880756078f087808a3078708c908b90796069c065e08630754077408c707bd08a6084d085b0839084208c8092507cd095306e809d50a2b082506d107e507632bea,
  0x88207e7072e09b907d3081609b108b807f5080a088e06ce0837067506ee0858076c075b094e080d084106b006c2089d091d0784068707d90855080e07e108c70804087607c1081008810827097e08f407970822086e073b06c707c8061e082a0685097108a40866082308e1098407a907de079307d60826077207c708010764075607f3088a07b907d907720840092906ae091408f40896087206fe092209110705084d087408dd08a20992078c08de08120850063d098708f5081108c007d70825077e07f407f4078209df075b085e06e7074d089e080807f906b3097c09cc0860087c0849086808c807ff086b07c308b807750835072a075508a609310664085407cc0853085907ec08d309310868085e06eb0876077407cf080a0842092f06af0757082d0900071c08a5089a08e0077f095706b9081c07d6093407180786063406f3094f071c07c208e5075807a706580769074f084f087b0741080e07d9072d07270825071d0868077c07ef075c070f0896098e083a09200752088807f10833074407dc08a4060106b709c7090f075006ec084d088509130848092305dc09cd089509ac077f0955077e0780074c07e5085d087f06f007cf073c08f70894086b08510936085b0779072a07aa081008530863093f0a1a06ae08b00735081e07fe0697076807e208cf08be06fb083f07d5062e0683088c08a3089f07b30724077e072b081e0826088e2c07,
  0x697071308360735086b070207df0985083808f4080d08af08d4083e0860090008e906e6080f072a0a5008600a1307a5076e06f8074d07d307a206ec0801084e079f079f07130810063306ba08b7085b082a05fe07f00562081807f7080807b2088e0779073407fb070e095708c608b108d906a1071d07cb06f807f20966075d06c2076f0872087d078c07ac080707600887078a0892080e085806a6089107d10786084d099b085c0789071d076f08d2086606d0087d077d08460807099b09600845095106e007e1087a080c08ae07a8098707f5081d0919085a086207c50737084807810826097306f506ec069907b1077a099d078106f40813071607ae07bf07e408ca08e407fe07bf080607a40894089408be07cc069c08c707ba07c3088d08d7079e08c6072c064907c7082408ac07dd08c208ef089907a1077508a8096207b80863080008540991074607b4087406f108420722077c075e07df06bf07a0088807a9088007a706ec08d908fe08dc06d907af0a2b07a207fd0781079d088908ad081c06fb08d407890823079a076707b00a58082e07d108500a5b073b07c2078b094107f4082708f907d10827083708db07bb078c07a6083b07b50819072c07a906fd08f6096708a3083d090906ba0ab7069d0676087f06f707b8084f082809110746077408d507c40893076f0873079d07df0842077308280857073d064306ec0759077808762c1b,
  0x99b07530762089f0820087408ad081c06d207ae0807076d081a077c06c0087607da05d107fc077e077b064a08b0075b07cd0810078a074508b308af083106aa07d308be066008520823086d07ff081b0853091509e807cd08f707550917080707f00830070f07db06ef078207f3070d077306ce07f808310994075308cc075d0839081a07c106c2089c07940941089306db07be095c05a0087407e2086e06f0084b0769083207ab06bd083f078c07dd077507ce080b060107a60766083a08b008bf0741090408a4080908e008a9085c07780797084c07ad085009c707f906d909d8092e083b07e2087c083e06de084b07e3089e073c0955074f08ac082807a3082707b108e709570872079006f30861078f06f707c10acb081b0924075a06dd0859075f06ca08ed090b07e70901072406b9083f075407b607be08fd07a10746082107d008f308da0855070007f708c107fc08760853064b07ab064e08c3066d090706a5075d07650714080907ad08d908d10807072f081b07a90683073b093209f9086e07aa07780818093007b707b2087b07b408dc070f08340750074207650786098606dc078e079106e5076f07f5086007c107c5078d08f0085a07920708080d08ac08ef0a0e06a307b607cb080d083906cc0921069a09ce07e3091a071906c3091a07da07b8091908c706cc0870077f09e70921088f07e708c90812065b08fc075a08572be4,
  0x88b0886079907780996083907fa0817068606e108c1074b09a207b3082507e707aa07e90895096806890756079b07600821087d08390a0f084008c405fa07020862090206a60830093f078d087e08dc07a4098007ff0752090406f6062f073807ff07c908d4083d07b707cc076808f308aa07eb06e108d808bd08a5087f098308ba06d30825072507480753079b0811083c07820894081e09bf07e8066b0892089f096c08430743071a09040733076e08ca081f08d208d506e7089508750a0d05b1083707f7081807a60712094208bf074306a30755071008d007ce0505092106cf084808740907074707a2073608f2084808e508a807e708b8096e087f07c808a907ce07fa0759078f070d0733090f080a08fb08c9078b06190762089507fd0896082d085a0882084f0823083c06f50879088e076f06fb06f2068e07af07a208310758088b06e60769091f079408ac08d6098e08b306aa093307c7088905d70680077907e607a806f608210942098506c1088f0722076007be08a507fe0776085807aa073607f509e407ac07a6076a07f707bb086b08970715081407420837081a08e9085d088507760810066508d90946091908a2073a080c076a07d4072508d106fd075e080907f607f209b907bc08b0094a081f08bf08430825086a0817064e087c0999094c079a07a608ed07c608df07fb08c80923082b0916081d073508ab093e2bef,
  0x846084b079f088708cb083f081307fd085e082408c8079f07a907ed077d084008b8079d0858082907eb0a38080906f6088107ee09010705090006d207d50899074c0705090808560a60089b082f092108ec09b8087207e507e207d6078108380837080f07a8070a077c076c086308bc087f06e2085b082c06ca084e06a20802076107b40788079908fc08d6079e074608de069707300839067406ec083508440740079507e609210840076708ab05ac07b0084606d708b007c107e8072a0791082f0798082b084f082f070d082307880877072d096c07a509ac08d00811096507c0078006dd07af082c07a6097b07df08bc080706070799070608a008bf08ef07ea08b307410820072a0817092c0803095309bc07d10799086509100784084b092d079307a1063c089f076006b0090709160888089e087f0860093c081406dd08260680070d073109060777086c087a08d2082b0822081406bd073a074908ab088408c608670764077b08a1073408e2075c097d0781069e0832088c08c80627073808c908bb08d5071a080d07c108b70716085c092b075d099a09bc083807a307dc08e30a50089a096407b30860083407e90832085e078b088709ae07f009c308f908b007bd070a05f808d507df0846078406ce075c087607dd084708e60860083b074d071f0658086307ec071207ec087409f506a908b30889086806ca072d07592bd5,
  0x6b907ed08ac0933068208c909a508ed06ad07e707e7088a081d09ac08cb07e609a10935079c08ff08f70848067206be08a2080007ba070208130881080f0951091b090006b10788078a09fc07e0082c092f07c507d509440682073507f5079008bb072f072c08d607f4085607f907eb07910808078d080107e6076506de085d090307b6083207af08d508ef0703083e078f07b90855072707a807f0071f07b2072a0873080f0803078f082a0878075807510752071a083e08db094a08e107cc089d08d207ed071108ea08a207a107cc082c0958083808210695073907bc075d099307f509290939071e0776085e080507360810077f0862072506d607da066e071906f4094f09ff076b08ee0869087b0775078d076e086e079807f3089b086807a80734083c07f8069b066c07b2079f0881085608b408580797087a077c0695092d0823099c083508720736087b088c08460724081e081307f807730780088308a908a70797098b084807d509b607ae0900094c07bb08fd077708d7085d07e2081c068e0820099008c90870075a08e907e1075b08aa087307e5072708100755081907dd091e08b8088607a1085208b9077f07520788085809100748089808dd078206a50880089b0a9007370a2f07590753082d0816088f07e20901079907ac091808e907cb073f08b407c807690822065208f7082d06c908d1079a083708982bdc,
  0x82408f5071a0807083106e9082c079308080811093f077e089e08f0073208cc08fb0716072a073f07e4070c096307d0082907f107bb082108e4065a080c081506c10652077109310869083d07df082108dd08a20846080b07f40794087508ab072707d20803076107d4084b07f60841086d0895082308a309e0072f074e065607fa077007930841064f0843075f06a906af067b06ef076f08ae084e078407cd079c086708e70841073d072e079b0945080407fb07fa073707440781087609ab086006f2066007c3077b08c70840071c07f2063e088407fb086007bd070607fb09ba06d208800764088706ab07eb081408b6082509cf06e007d10906083e0730088e07df07b30742079108aa090808e908ec0863083c070c07cc0838065e078b098208fd08560805098d06ab0763074e08d3080608dc08c208d108a907b007be063e085f06ed06f608e0086c086807aa084e08ac092e072706b406a8079b069b06f80851085d094a06b308430652085806f308d7085e069a077c07c907170855085e08e2073e0876088d07000963094b07580961083407c8088306b3083c08ee079d08f107ee096507a8076a07c4066409b3080b07f1077f07c506c8082908930931083e084e0900089307830729077e08810835083407b5081e08ed09400a4d08de0761081f070608e307e306c00786076506f80879086907ee086007172bc6,
  0x965086407ef076008f307d708cd076d077008ea0828085206a7078507ea08d007b4076d085d068407d3078e07db060c079408150a0b07d307970664075b078e07a606ef08ea07c0075b08af07c00745081007b307ab080a08cc066a07cd081006f60875062b083408b208c007de06f8084907e208e108ec071d085b07a308dd08cc079f06dd08fc08a907e109df088b0922075508c705da092307f907a807fd09090a1208760638073a0953084c073c087a090e095907da06d708f00873080e080508e608f7084e0751084906fc07d00892087c0926081007c0061307d60966087209310868086c07ab086e07f60739079e07600938070408b6090108d1072f07e0076e078f0801086406830a1807a109a40878081206de0860081408aa06b8081b0771073b088f07af097e0857079d07fc096a065108b806cf06f60770087a066307ca082407d907a8077507b90863087306a9099506c607a706d50833081207e508770826089c07be0a0e0602091606da0801070e07530976080406ae06b606cd076b07fe07dd080c06a707be0777076e08af0854078508f307cb086b0686064e08400897075507a708b8086707d107b005f508b008010950077206f008bf06ae085c07f708e409060928092509f4091d079309590783070306de0847080a0762075d08cc0703089207100864080106c20824089e06df08bb08672bf5,
  0x72106e8089306e30a280952090207c508c60887082f0834081a07e406fc07d208c5088c086d084708cb07c9089e07b307ca078f09c408b407660824089807b606e8067a082a0b4f07de076e0839069e085a070006610a8e077a08220914091d071a06d50982086e084f061f075706d708c108a3092907e8077d073f081909e40891094d088408160797085b08b3080407d908ab071b089108980897074b08e1062008d107d906c0081e0815070108d007a8061b06b20893074f07160808083c0867095e082e07f6079a080906cb0898077507f8075f078907e70855079207e10789091806b4089c086e083d082e087a0896072e0856084e081e06e7081c091a075a0919066a0845087a098b088306ba07f2079908d608eb091f06cc079508c3076908e706d307480864077608cc0897084e0817065b090b077f06d507e0095a090a07220902089f07f507d407a607f7074207ba08e3083009fd07e6074c07cb08a4097d082b08fe08e9091606f40823079f085c0827093f068107ae082c095206ca0a980913087108ca073c0839078a085e067108af092909ac079d081c079f074c07cd0724073d06e607f8081f05fb080d087f07dd07e906bc070c0774082d0650072507f9080309b0091d0627071b0813081106700775086c087f083206bb096b07dd089a06c807a006a007770717075b0655065207d506f72bb4,
  0x8b70892064a085d087107fe07b1072e0979082608ae08430824087d0894089007a808ae087a08580798087b082107e6081208710898074e074706b208be088e07e308f108c4083c0874085607ed071807c8072f0884085708370776090f06ac088b07cd07b307e906b908410a1606b7070406aa095b08fc0837077e08fc088d0739080a077808320701092207a3063608fa0713072506f308630816069f086f09460966071b0884072c08030620094f068b079807cc07d20663086b08c706ca072508ef0871080e0780088a08d60611093908b507a6075607c0082c0745083e0929090e07e40726096e08440a390804080b079d079b08190860067506ae07bc084007d9085007d606bc083006db07370787088807d50722079e072a0699079508c707e107b0080c093708eb077b097207ab0907079607a50820086c0919085c098b075008ba07c6095606ae08720835084c09d60866086507b4087b096f070c070f0842079d085e083206bf07be06da083a079e08220867064908020933092d07d2086707da080007cb0849081008ec0869092507a3078d08c0083308a408e406470a860666085a0695077d083d063d0725079706cd07f106fa065308b4063c05e608cb065706e50726078f07e108690703071107fd06a807d7081107c2080207da0895081b084606ce09a507d8088306c8092f08bc08e32b9a,
  0x6a4077e0a07086d077908a70907084106fb0ae1082a080d07f408dc0747079307610725081f078407a9091308c707c30732082a085d07fb063807a0079809440a2b0719083c09ac07460915085d062f07a6078105de06fa06f007c6082506b90987083b0567093c0860087306e406de08de07bd08e8097607c208c1092e0840086207db09ac089d086c08340845089e0808077d089c06c608cc08730897085a08b0074b087406ff078e078c08d4078107f307f309b10761077f0876079c070708c0077005c60959079509f8087708bb090208bc08450a280774086107a807fc07d4089907b2082807860849065d07c708970888081607b208950809077d08e106d0061906fd063f07d007db08060a0f07cc089607f2078009fb0766091808f706f50649082d08ce0792075e0773073d075a094005da07b207b806b4092b073908c9083f08000762076c089c0957089206da087408c1070a07c0077a071d072809700774070d0903074208e9070907f807ca073306df0a2b087007fc08fd088b080407d005e5083e062a076207c9077c071e09f408c2085a06eb097e085508a70844064d08b2095109100946081c08700737082f08330935089708d106c20816070b080707bf06cf08830872079e08bb06d5082305ed070d088c0838088c081606d50644090f0714074406c20780088c0748080a07a92bb7,
  0x8080798080a070207ed075408ef08a308910847085f066c096e0782085d085e081b0829073108b50917071d07d1099507720707089509fd08ed08ba09d807f8081d078c06e9083307a8096c0752072906fc063806b5070d075408340819098a07a40863084e0783081e069b07b507f80768084108a006df084c0848072909d10807085e082b06940761095a08ee089308a0075f0a14093f07310a3a080908a507cb075508c5074c06cf07c508b3077a08170807067908b90793091a07c5073c08f1092b0909091608a407650872075b0722080b09a607a606d50900090207d60735088407ed07db079d080006f0081d074406a8087c07ba06b80880075b06ab0891096907d106c9081907a6090806de08170916082407eb08cf06dc098209b407120965078508a50847087d09e0086b06c2072e07c8069107a4081007cb0865096e0831089a0850078606df06eb070407540824080f07180881072007ec0711086507ae07df09ea079707f308b408a007c007c7076307dc081c07ff078b07260772077d08190829090806e607ba074d07a1095006750799085307bd085f0815084207720806080507cd08420920080b07ee076408610840080808370683089a08c407b408c7068a091e086f06ee0875084707da07140815079408ae07e007d109ce0791070a073c08c1090607b407aa07f409532c11,
  0x790081e0965070e0957074b0734080207ed087f08580773082d090e0798098d077c08ea090b0790095b083807e307a107c8085c07560816074807760884092d08eb08a60712087107a1071007a10769077207bb0782088d06f708330888071a073608b007f3085208c4084507f907d7071807690840091008a7084007c908c508950990091e08ba07500860080e07e608d408b8072307ff07dd08560861075e0646097408db087e0774078c09a80969088f0995073209e209bc09070736084707af07d90788074e08bd098c077a069f07bf07c9074d089c071a07970819076807210809074f084e0850069e08ac074509660834087d06c806b2076c0929078c07cd07d7072309e2087609dd08fe08a8072406ce08310894089a06e2079808540a22085007a10682080f079f07b40751086e06e507fa07fa071508d608100912072006d906b40921095b086d06d107f207b80735083209af07f7075508f908370768084e08fa083e06a3076d07d0083d07e8096508850809084006f8089a08d3083407be08d006dd07ea06370980082408b708fb073e088e0a020673065c08bc075408a8082d09040905063c06df06ec07e507e809090814086307bc07c909de092a071e08a4079e08bc0930065f07e108ad085606cf086c082607b207df08a3085406b907020961089107af094f089f07a12b34,
  0x8dd076b06bd0899071607af09e3085208bf085d084c07e606ec091a077508c3083307e009180873088d087f07aa072308d2084007a207ca062f076e08b3099607a407d8076c07db082c079c087007f6087e071e0905077808d40764097406ad067807a9067108c4079306be09e206db07bb083f084b09730889073d095606b3089107bd080507df0780079e093f07e206cf0925070705d506fe072807cb06a30857098606840944074a091d075407b607d7090d07df07a808ac08fd084707e708870935082a09cd088e09d4078c08bf090a07f506aa069607a3073a08b907f6081f09c3080108a208bd08c208df088508cb07130881078909d1095d07d208db084906270881061f073f094c07de089d06f70821086f08990837084c07db07590802086108b208b408b7083f07d507e006ff067006ac085e090d0823097708500849070507f90a2e083c077307e4071a078d0866081207910884082d086907b30933074208a607fd093c07d7089a0805070408a908a7083908a8067d09c108fb079a0818073f0765089e06a709a90709073d06ea087407380779067d06a40907067d085408980862087607fc085f09110783090208340843091508a308e30717070908da08510954098a07e108e108c309b2090406e0079006f30843094107e2076d0841087807b107a907b1083f06c02bf4,
  0x81407a3075308ce091107a208c807e0080d083608760673092b0619082a078e085f080806710888098407f1086b07fc07ed0a1306d209ca07d608910948082a06fb083e08f4072307c909400870078807cb082b06e00796085207e6080a080b093e0904086a07f208a50557071507c607d107b30967091d08f808ae08630947096c07e90811078406c4077f078a08500799078e080707de0857088305a7095b07070984064f0778070f092a071c08ff070107ff06be08dd088209fa084c08b108630a28088e0731081807bf079308cb089f082f08b6079b08ed070f056009d7076d087d0829087d0812081708ab07bd09ad080b07ea080f072907bc074a09060854068e075c07dc06fd078d07cc07fc071f079808ef0846078e07e306c908cf083b089707d3083d08c107de07d207ce076d075a086c0852082b06a8091407c006de082209ac077207d3073807ff08f4079c07ad081a083908e9079c06cd072d074909bf077507d80866077c090c08f4073807d707e5083d0775084e06b2084f088f091506bf08340940084808b5083309250839080e07c4076705de06f9081f08230703099006be06b7091108f308a6076609ad082d079406ae06ed098307fc0808088a05fe069406df084e080f075607e0090d06a1084f069008a106e306ff09080894083d087408fa080e07552bae,
  0x87a0647082a072606b20906089f08bc08be08e1089f0755078d08ea07c0071e085e074108dc090a098d087d08ab097f060c084605be090a076606c90682086f09370842091b079408ef074f07ca083c08af0818096b078c07480827083807bd06a5095a072607f307c5088607c107df07f20775083907d308180857091b078907a006bc077d077e083606e208d306f60646087c08b708c80835088b077e08df05e207a806ca08ad07360871078f087e086a07a5071a091d070308e4098c08b608e0080106d608ba07f1089e0723085a07d407f109440797082608e708d507d10848082707e6060508b6088508f2085608850957083e08ad073206f0080a07a307d408c0080a07d108df07be06c408a508a909df0737074a086c084906e808a70760096909cd08e0080408860805097b0779087a078e050d07f1084d086507e3076406e60a2c080208b307d3080907ea08ad06960838091206b908bd0616072a094707e108b208b908670897081107a0090607c807e207a7098a07e8077807de086a07b906f709b5065b070b0688076f0895076408140848088407d4093c086f088a071809400943077707d407d906c209d6085b071308280764084f0a75091408ce07a0072a0987061e084707f5084907db074706ea0a7e083708ff08b308f2084a087e08100780094a07f42b7c,
  0x6a40793089908e608ee072608880750098c0744085e06ac0821075008cf081f072507de07f907e00805077a06ce07cd078c072c076f0732083b089b08a2075e07ee0770084e083707e607e707c706c4088d085906e8077b07e407e807d6077a06ab06d40840073d09330732087a07bb06a6072a078b08a6091108df07db06f106aa0676086d088607070667091f06ef08d3073205f7077d078a077108ec08c408a607a308cf08ca07a00737078d093d087e087d092907e7089e077e0806082d0908080607f506cf06f8087808ac09b307bc074e067e077808bb0730081608920865090a07ae078807b0076207dc080307e1063108a00817077008e9084f07eb07be0874084f08a308c809ca092b08c5081a0890077b07ca078107b60866084207af080a082906a80843065f07ee07d30822082608b808d8071d07f508cb085507a80747071a089e07f1077b06e7082f07ed08b50765085e0835086807b7093c0922076c0867073408cc08d606da071b07cb08aa081408420858084a07c60912072d0870086907c6082107ac08d807a306880814070f092909150729082d051407370a3908f1083308b2063b0776076807a008fc08f60828081807cd067907c2083a07760847095e087407f106e908e608de058707b208b207810735077c088e09d208bd07d7067c08482c27,
  0x7b908c4077e0855085d06d008b907fd0930082f078b07fa05ec0926086a073907d3080208d708290791092007810726083107e90925076807e208a00745097608ee0756082407de077a08ba081607d1081f08a30809074807f209200898073e09940876089607b1093e06db078e074607f9078d091e078f075008a908c9082e072d08b7083c091207de0850076b0885098f07c90579073b072b087a079f070e091c075008f3087406b606920802079d073b077c09e40916077407d3086b07540964085f090a080907e8086e06c70602074c079b078d07a707ce087409810779086e085207230691086507d2070c076b0904083007cb088708460860093709a907240850075e07c706b707eb073f0770084508020845088807090a6308c407350889089b08a50732084a05ab086306c4063008a5085a084507a90843081d0891084b08a2060f0807093d0867076207a40595084906de0714080708040761080908b707f9092e08f2074f05e40775082a084907b307ee0a2f06cb08f807bd07a007b5064508ab068d083c081c07ef06f7090c08af09aa078c07420750067308bd077807d708ee062507f408f0083507c306cf085a06c408ca0904071e08d407e8076d080d05de07d4084607fe06fe08c10986080107ee07f3089b06280774076a06900917083008272bec,
  0x6bb078e084108900796093308b1085709850880078e082b0641080c079b07e30844083808b7093807bc079b0841074b0809073e084e074d0801088d07e9076506d0060d07c0092e07a408fc066108e709e10847081b083007280807084f09d907ff06dd07a906b607fd085908f907fe088f08b107c008020805066905c5088207bb056808660727084c0927083a07a9081e08a70802079307fb06fd087a07cb07c4070b08070653089c07ec08020800077407e5077407e5076907a106f506f307ad0790085d07eb0726092408f906870899064308540720084a092308ae07ea07a5089a07ec067f0805073f08c90953087e08b20898076008c607d70791090008d90891067707f508600a760981081b08bd07b0079107c00930077f0771080306bf075407c008cc0940089107c407530853085e088808980882083f081c083b081708f007b408cf08b408ad08cb079208180801063c0741071b095807bf094708f6086708f007bf080908160860085408740869065a08c508d2079c0863085006da096d068c0856075e09540897083b0780082b06f207fd092807b409da079c06f80924082c06ba085807700872072307b9069d085b079b088d08b506f807f308630871073507aa089006ac078307b8088e079707fe081c07fa068308ca090807bd07fa08eb2b9d,
  0x7f90980085f080f067507990815070407c7079a074b0828089108a5074508b2084107a906c208f008f907320896098e07d8065608730668076b086c07f207b2091507b0089d08c0081a080f0927080808de072c07e30726078208e4080508e907d90883087808f90750086808db089f086808ed099907d30834084507d007af08d4093207f2085f079507f5085f07ce084d088b089b0772073a077607fc06eb07ed084d081c0a1608370715094c08e007ac085406e20978089a079308780854067e09ee0894077909c506d207d407a706ac07c407b807d5079b08a409410782083d088807da081006660694094f076508fd095705f206170827086308e30616077807fa07bf085507dd079a073e06f107c9082e0843083f07e307a7089e08d807e107cc06b7076607da082e0abb09bd095e073b097d07aa065b0993084e0891084a0739081a097a08740756080a072406f306eb07fa080d0727081c08c809bd0835083b0971069c08c008d60901082f08e106bc082e06b207f708020852082a09f70787089a09a2090306a50807086608db07ee05f50828088d077a087f060808f0092a06fb07e7091108a708d708ea07ed08c908290829087f07590858081a07b8072f082b0783074007f307bc098c06a406b7084a086a096f099d08fd086408d608972bf3,
  0x6e30677081e0810088007b8062706b00954095108bb0a1e08a008f6072608a208a30746078b076e088f08870979099509e806f607e108e30903083a0835083907360584086b096e07b9078c06f507aa088e06e709720783076f075f07420841061d07cd0839088d075d076e06a006d707c007b406a008ac06ba071b088a081406a7079d07ab0793096608d707a007a209a808fc0931086307e908100719078b082908f60925076008f607a608e207b808ea07d905cd0882064d07a008e508f508b407ef088f081008fd08640873082f093d067708a207b106e9090d077f077606cd0788077207aa07dc096a086a0863085e088d0806075807ae08d50844089708c907750809079d087d077909500a4f0843075e083e0676070d079706f007e7083b0897073e07d108aa0824072f0860076c082208ba084307ee090a077c08e70691073207ca0925076c0779088c072b076f0805085905f608ec09d808cc07e808c5097407cc07f307e108d809f30852084a08da078f08f107cb086107f9090b073b074b09bd0911079108060831080a079209100888088f083108bf07f6079308f7070f080a0744072608660700074908d1080c08a407e107fe095008ff088206f0071e089406b00760071307da061907d8095707c808ec0853093d086c0ab008d62b8d,
  0x7c308ba06ae07f008d4085708c7087206f3071a07e1073a088a087609b006a00880065f088908a305f9086f0709088a07e60858091e0857072e093407c20799076108e107f5079d083a082c08200834066f0986097306ed07370726063f078c087708f8069d079c0732076207b4066e0826073607eb087b0824091b083b071b07b807c807890748076508f4071b08aa075f08f4089f061a0730079b0809066e098f07df073d079b06d707970860078b079f07720951090007d506e205f20725081007bf06e309b106ae083c084d08030735081407a1088507ee08c50991080a085208a0081008190863083b0720096206f4082507cb07e0093b07b9089f087806220727067f086f06c3088307ef091b08eb07f605c509b80934089508ac087f081d084409a108e106d908870758072d07ee0676077e084e0885071f082d095106ff0707076407b2069108ed089c085207f008540843079b05f405d3078e07b507c4085a08ed093a07eb06ce077208f0093e07dd076d081106ca0807083b087f083e0661081d06e4081f063d07a3080408c8078707de07110851084c08a3089706fa0753088106eb07aa08cc07e5095206ef073209a0066309a4088406860806083708610775086f08db098f0935084707b4078608ba088e084306e8081b07052b8a,
  0x6e707e3072507f507ac082a083907e306d007a0076807c2088307d8088607780754089f07c30749077a088907ae07c7078308df094707b6084008bc08c5090608cd092108990777081b0743080a07cb08170899072607980948085d08e1079e0a07081d07b207210827077d07ca068308480681089e0881083908e409be097808980923085608cc079c0787088b079707ec080505fa085806cb08f2086b084008d708a2070607900803096b081e076e0687097b0846085b0a3908d206c708f4082207ba07e6075c09c10928076f073808600a2908290862078b0730068e07fc088b08a908c4089e079506fd073b083a074008470736093808b207c10713089406b707d908d3072007a007c6084c07a307e7086507e2097f0848085908cb08b1083b06e108a208da06cb08b507d907ed069406bf069f08d10806073d0763077307ef07ac087a08a9079d08dd0760086708a808a108310803090107dd06d0081f08a5084307ca07f3080e06fd0744074307bd07a00832074e07c4064309050718075c085506f9071907c4080609050797074e091208f60754072d06de068c07cc07ef065b08cb086908bf09ab077c088e062b08670894088708aa06b0087c07c606b7082508c507260787091c07f308410883087e07d30671088006a0087b2bd1,
  0x92e080307b90621086407a10687077f08b0077f06c3081b08f7080b0844069d0830094808c208ca086908c2080707cf09c3095f078c07f306c907a3079707e307810817090306a007cf085d07af082b07420642077b080e08d009b108ef086b08ac07d80795076d097607e50952087507ac078f0a0f08a0083c08ab07ef08110829084e072207e207dc07e105ee083606e20848072c07ab086707da07fd0840079808e508c709160918082f072b078a07db08370909084d085c08d1093b071c078107c9086207f007b206be080b069c09400807084a081c077106990809076e07d3090a07d7088308fc072706f207d0070906af0791080c06f607a80764071b079e071409e6075709e6088408b807060689094b06a90923081a095c08a809900750093a06d509050630081e07c5086d0697062f074108af079607ea082b080d07f2080f068207900837075d08e0081c081008b90980077207cb0909092c08380838063a0983072f077d0723089107b607ac06cc0909085c085d082a075d06f5091b065a08c1078c0923069e0889079a0802084308ff06f807ea096c083408ca088f0927089e0744091908960763064b07e8079507f20829070407cf05f607b10951089d078609c909500802089d07bd06de077109a5079b071f06d02ba2,
  0x7d3084008bd07f40856076d083008fd088f092a078b075c07b00814080a06b30843087607ca080c0730085e082306f3074d08990739078207af07a7088b08bc087507960858086008ba07be06e206ff078f07a807a707e20817085907f6085607b006fa08dc073b08f007f207780750082706d907ce076208040805078c088f077c07bc078a090d0930084c07e0081609ee070905db0852075b072c07920873088608ec0966077e074806b607e507c306fb086d094808e508ba07cc085406fd07e80817073e072f077708dc069307a008a3095a08e9079a077006d107ba082e07a407b6080206ed06b90785067e07d007a208d0078c096f08f906c208d206c607bf070207d807a10827078a084a0772087b077b0746092d08f00879086b079a070d07d908a9092707df079e07200765079d087308f9079d079b090a076d07cb070a079606b9071a073e093a089e098e07ea0813088506dc07b508a6078e060f088b09c408b0097f07510935070308a4085a082308c6088808420750080607b80720089d0a2c0928081a08c407fe077a0698085a0843074c072e080007c006a1084308e108b606e107ec07fc086a09cc085d071e0806078408fd0745079e0836082206d1082407cc07c70888086c08050998078907cd06e307ca2be6,
  0x77d06d6096c082507be074309ce086108530a3307fc0938081f064b094008df099d086e083407e708560695089b0838084e09fc085b07060799087a086807c60842090208140718086a078207ae078c08790722080007b0074807c5099406740846072408c407c00803081f081e08bf078b0720092b0845086c0862083e06f2066e06d5084207f806d5076b0647069c08ed088a083e0842076808bd07d1071808120912073907e908380875080106ca07ad08ed08840899074307e60782076808da0898071c085d0724093807d207be08a907010957072a08ef073a08e108ac08f00751079c07e00880088f0756087408c507e207af09d6082c082b0857073d069109b80803062e08a207350a3e070f092e07ff07c507430683075c07c90810065d082608c508650745079a073b08d208020949086e08ac098f079607c907de07b8093f084b06f90716091b072007c60759086a08de081f071307d3061c072207c10706081e072d08c3096108e40866082007e6082e07c5089d0702087308ae099d071c064807df08a807aa06f7073708ae081509c2087f0869080c088109ab06ae07ae07d0082c06c7086f09ce08a307e6081c08f607120720083d0822068807e607c708820799083507f9069f09b9082c071a07d606c42baa,
  0x72b060c090b06d706bb07700757081106b707750691070e085408a2068c077b080c07fb078f07d607ca08e2091d077f07c007e7096c07020682084e083708c5068e088e0663089b077d08a8076805f407de081c072b0855088307e609e1085d098b073008c407a2073706e50777070c084907b906b008540848061909e907cf08d8081d06aa0787069208490704087208a8084907f50882074506e2082f07f9095109a008e307d8084a0882080d0788080e084d0a01069d0826084c070c073f0935083f084d09480833082107fc08dd074b083008170749088207fb0913088009b4093d0816076e069d088507c1071b05cd08c006180a100939076906ed07f80848082907b4087c09d7073e07d0068e08fc081d073708a40a3d086107fd08ee07560723062e0877075b079307510731080e084706ed081807c9075708ea087c075c09f006dc07f30a0d086e078f089c07f50879095d0755078b06f20902081807ed060307ef0709089a07a008a60772093d07ff0864091507990737068c08090903083d079406cf09df07cb077e093a06ad087407dc0720064607cf073e095908940795059a08440759089508c807c506ba07c7080e0842079e09900909061a07b807db085e088408bc081d06b0095707d507e408482b67,
  0x716085809d0074908e1077c076a075c0844096607d80881088008d507d10789082708d7086106ae081e08a0098b0788080c096e08e208b707f00684091f07a808db067e09290989081a0812078d069e07e80887064f07b6081206d207e6085008b7077e076507b7089405fd06fd087b07f0072d07c009f3071c07ba06d0089107c80892092408830a2d083407a206fe07a106e908cf07db081607bc0a200909071407b506fd07f60820095807b0080808fd0766070105d60860092906d007be08ab0789084907f706c10a3407f707f9097407f808b5079c0895084406cb08340800076b06ff075e081607f508ae092b08bf09a00866086208b3080f077b080207bc07730740073807e7099d07f90870086d091907fe073c0856074c074f0952082d09c1092007ae07290712076209bf0767082e08c907120abb077407c40955080606f70909068e09e50887073d088806e1090a07aa08a3092807eb0820072b08fb08b106bd079407d30894085706d6085a07be07cc0813069e0716098c0826065809b6080205c10656084207bd0584080706bd0901086a06c908bd06a8087d07480784084407c108ef06bc08f407c007a208ef08020895079a087909b008c00785085f086d079d086b08d408220771089908922b7d,
  0x9b407aa07c309240842076609740822087607fa05e4081a070f080208e008b208ef07e008db07d7082d08f50717074b07d4086c0724065408880882096c08880926078b07df0639081608dd0870075d0964086207470781071408b407ea081d082708d1088006c2073707ee0931074f062204cf081d07fe085f09e9072c07f507d307da097507a706680764074608110923098607eb089f069a07ae08d508c708560843081008980805079f07f20663076f07c30956072208ad0828092d06d207ef083c081807a80771099607ff075f069807e506d608a0093508000898088808d007c7094907b5070e04ef074408fa08120845087b0890062607e0085106080762088908ef07bf08900714068b080b082a08a807cd07a607dd08d80791077b0840080505f0073a073e07c0097a08a107df08b2089208eb08a9094e08d608f40826084f0866082707f3058f07720864081c07e408bd08c3069208a206810818083a07010839084e074308c508370814095608f6082e07b108b8080709e607e5086509520662076e08840883074007fc08310ad8081f07a808c30937077a0754069009aa083d06b307c006480858088e06b608e408c8085d0737094a079307e208ce082108f209df0869083306ef0680082b2b9c,
  0x7bc08bf086e08de08c1084b094406d107de08360732080906fc087407dd083508690682084e0875083b08a5085d0a45098606be086509ff06f008430890077b07df089608a409b8091e094c0829085c075e082b07e209b106c908050850086f08a0095c074e08ac07aa0888081a079007b0092c0881094a078e0828061c08dc08d40847085f087b0931085607180723060408c7085308dd079c0889094507810726074006d808e607dc072e084a0845097c08a9080006bc078e0965079306c0094f08ed07ad08590882071f08150802077f063e07a908b007e7083009a9072406a20781077b08a907cb088a08bd084b087509fe071f06a20863081307f406ee08cd070b087607cb07970821077c082207c006fe070d08e0089707f207b6088807d706e908fd083c080f0860087707940958084906dd092e07b808c9074606d4084e074107c907980632076b08b307db079c07ed08ef088106d907c6071c077207ff08db089c07d2093407f807d90911085107a707cb08b007df0a9808d6079008f708f8075c083006aa06ba07cb090607a6066b081409cd0949084509d20795080c07b5082d06e60827086f088208ac08d3085a07e106810837093906b109ac0886089f07c507e5092b066507a008312ba0,
  0x8270805085e0780072a088b082d0962092c085b091406f5075b083108ae0717088a0893081a08dd08d509ae0748093b084f07f007f9089507d209160933083a08ba0786074008dc088207b906fa08a707c30739087c088f071a07b0079d08bd07b5081e080507bc07bb072b072c079607c507ed07dd077f05d1075507d8073707520821085f084f07a90769075b077608af080807c5093f076107a007cc07970876088908c1082207ee07c3075508d609130883055908b7070707ef094d07da07cd079e07c0082107e9085f079307a30947078407640a0c084b09470817078a08b9076a0791083007cf0866082c09db0891083b0a3d07e606f70824062a08a7083208f10801092a085908d40818089c0851086307ca077806cd07bf07c509cb085e074a0815087307d807530692073a0821076e072c088207d3071b07eb081207680811084008d507ce077e074e093f09a0080e0729091508c8098307150736092c088406ee0717078707440909075e075208400761086008a8083408e40794093108f208ad083206ee070f092a090007da081306a107c808b909df07e509550857086008ff081a06b8072606be0777098807ca08a30879078b08a907e808a7084808550805084108da06da08502ba9,
  0x8af07d807de084a07f90806077b088806c708c608de08a7077e068e080d072c08820727086a08b4078608bf07a4090c0732079a084a07dc093407f607a00724088607bd07b20af6074c081f08cf086f09120830081707db072708f0092b086b0731092508ac088e084807f806f407b408e10817077a06cf082e083806750808088b08b50837067e069408f60792079c09bd084c08e8095f07dd078407e1092e07530926098a088f08e8079c089c07d908680629065b081f09c307c60883077e0822073309ac087a0773091f063d085305e6086706f706a2099708b008b006e106c40808069e071507b207cb07b605ef0770079d07de07b0078d06a3095e07b5089a08520711074d09bb079a08f607ef09dc0770099008bb083607010736072c0848099f0771090309b4078807c8082907ae08a0089c08e308130822081808a006b1083d08d607b9082308070911088406f907ae08b808080936066a08250618077a07e8089908ae08c3089d082508ed083508cc085e0910062206a907440949074a09af075206a907de08a507fc08ce0878092707e20782090507dc0881077c065807d605c8094f0883074e0730070d06bd08c906a1079e066a075906a5088607bb06e20802075608ab07e22ba8,
  0x8f0071b07ff0a6e0797081a07a507db096406f706d406dc086d0a77075006db0803084d085b07e7079e0797082e072d09ad07010768081507c0084d08a307430740069308f507c3086a0839080b08a50796074208eb0771076108c906f90818074f093707110735076c0929086f0877099e075807fa072d08bc084d084109b108b9068a082608ea0955094408e0087c07b008560704078e094b092308f807d707fe05df069108dd07ca078507dd08490613082d06ba083607a1092d08d6099d0930089706c607d706870872084e071406f10740083b07500823087f07e206b108ac09700a9f087a07d806d10851083a0935081a08430807086907bc07d3080d081c063109dc0729082208d0082f05f1080e07ac07fa070f0895085708a706d507d1093206df0968077605da08ad079307c908240855082a078107960616068f080b090f085109a70936075606c906e307ed087507f307da07ec091a0854094608410724080c079409a6067c088e071a07ed08b60801082a0954090707f508d108bc092f08c9082608fc07ed07d00805079b077e06fa08ed083207c009a0088607ed081c095307df06e207ab080008bc089e083c08d7069f069407ff07a406e608e4092f093907d9087d2ba9,
  0x835074a07890703098f0885075308ad084e090506ec07bf079007db072e08a3069b07740795090006e10736087b07f8072c07df07c6099d06fb080a08dc0736095409e408bd0680077d071406be08d607ec0a1508ad0709083609170ab108d7079e084707100741086c06d5073b081c07e706bf09d70812087409340866065a0800077406d6083808d308db072105f5070a0684077308e10849085608d7066e078f069e070908e707d7073206b808450804072c0853084707e808080840096d081007d8070108500916083607d50815081f07ca07c207a6094709c7082a0856087506d7082a067f07c007b2095308b107980730091407f707da07bf06f008e4082c085e07390865074e06d20838065d072405e706cf0895066108c907aa07c70812083808f7065608960863075408a3071808e80823073208190808092b07fa094106c20912071c075607110875086d07dd09cd08ba0782074e097708ce0721078c08a9089b06e305b3092c0764074d08fa08f907d0085f08d80791078507df0903075b0703081607c70877088b06fe06d106d608d8082608d4081f08ea077f0a8a0863091a099f09a906b6084a07a60724078607af091407f8071b09280728093c074707b8078d2b45,
  0x94e087407f606f707f20622062a0654076b0762085008d4074f0719084c085207bb099a077d08bc06ea08f307c109ea07e007df079306fe0636092006fa07d8074506de079108fd08860813076307ef07b706b7071907b1075108b306a5087807e607d8077107a309a007f2064a0835082707ce0779081d094909fc088408820692099309810817072f0893086607a607df07d7099d087707d208b806eb0747079f076f083d05b9078c087907fc0661080a0848075f093b073209a30654076206d606040883089a0719085006aa0780085e085d0a290932093c09c408440768059e066d087406fc090f088b097f07db08ca06b2084f09dc08ed089e086907c607930779073507a408c906ef089907f1081c086a085f07fb09110730089c070a069f08da07bf087f082d06e207e60972078f0958089b0757081e07d507ec08c0088a079e091e07c6086e0758077f06da077c06f907d30867088606ed069107ba081e09fa0792082d0918066608310827065e076a064f097b07880858070e077404b7082007d50908074a0790085f090608d40847093a078e083f0812085f0a8506fb07ec07f8095407f5090608e70868067c07bb09e0070008a508d3085c084b06c2093c07872b32,
  0x8c0080c088306dc07970827082107db08ae07b207a207e40819085c07ad0862077a06eb0708091407a6082106f107940944085507c6071c07f2083f07a0064e07f508aa08ec09b4078d06db084d080108a906f808b9095008cb087e080b07fa0931083b0872087d08090735078909cd083d0a8007f607ee08af0887085c071f0856075a0898087307d607fb06e9073c07aa063608f208a3085108af07ab07a7077608ba075b0804085c068808030826077507e707bd087a063c07df092609410718080c083b0a0e074e0884087d06ac0828085f098807a906c406b106f0076607a2080907de087d08c108c50677086b07fa083606cd089b07d007df067108a9085c0635084e076c08230735089c0733068508c409730903090d07fc05ed077307de08bf082e082b0943087c087c085c07b80707086c081a0762087107fa0891098107370885062a07dd0808087c091809720811080c08b507bb0821086607f007ec07ce06e00870086508c1085907be08ec0870061608a308b408f00795074d06e208890903071e08e908e6076a076d07c708d707db075507590874077c08d007b208b20785075708ba08bf08a007ed08f708f708010802065b08090a0805de0744095e2bb8,
  0x8ba0819072e07b807cd0828086a07200761085e09a30760076d0796089d0696081907bf095e08a30851078f09c509ff06eb087907790786090a09b0066f07aa08de096207fd081508b908f507b507c4081208ec07bb07a50842074c07b7075a07f408f9093008bf0810086907ab07ac094709320607085206cc08b707f5075d08d5074f09610893073d088008ae07fb07a7076b0912099c07bd088007f206e308090ac6083f09180802099f093e087a0754093b06f6085d09da07ca096c08720711070107ed08aa093d07fa069c080f082009b3065f061107ed090008da086a07a107e2079a085107c207db07c707a307f2089e06f3070807f9073c08800710083408c5083e06b1087309e107b406cb09f2079907b308d1075707860764074d0886082708ee063508130744087f067e074306930842082e0898070f082c07dd077607cb07bc083a070d07c107c309e40821085a06fd067b080e080107100715062f0717072f083008c50952091f078a064f073008f706b3063108fc07d7099108c9068308bf09d708ab085008d10777082e072207ed08d3082407f7080206ac07880814086b08560717086307a3076e083d082b085c097f0829069a093008e007612baa,
  0x80f0980074c07800820092508d108b906e4097008da089007b606ca0a6c076e09970706082408390770074d07290775072b085609f807be082806d4082308a80805075807e307a10786077b09940614089807a607dc092108160688086b08ac0895071b07f0097907ed096f06f4070b08f3077507ce07d50607073507ed07b7090307ba09350834086b0917085c07d60864086506a807380712072e07ad07ac07d9081608250947089e08a2088d095408c4073006ed07b20704080a0a0c074906e909e0068908fe08de0944080707ea08a8072808300754091508590819070407ea08c809ba0991096e0960084307d70775074a08cb095808ee07f708c207fa07bc073f081109df088b0776073f075b0a6d0919086308c407c0074f07bc061d08e008ae07fb07ae090d083008400a4f08390827061a0840074e06cd07c8095509a107f208c308350893076a06ff0772075108710876093f079d06660933090808d107df07a607f1076d07fb074308da05fa0705088d08f5076f08c90901085b07b0081907af07bb0628070c06ab088406ec093b07f90627086d0950060907e908de07d60681092309130889092107dd081406f306c7081408cc090e06e707312b5a,
  0x84d06d9079909140760081d08e8086008ab07d7078b08b6085b06c70858093e074006ca06e108ec06a006ce07fd068308130689084c071508710974080e092a073a085108c80703076a07a307fd08310931081c07b306c807d7082008aa067807c4075707d407050717091f07e7095d06f007de06c907de0976073f099a06f3075b084006c0082e073205fa075f07fd083106d5073e085a086b05f606d307fe094707e30808081806c508d306f308c708cc074608a907a0085f07fb077f08e606d108c5082809a707ee08c1077d095c089308550891064907ca086007da08b209a2076d0a060688067709e306fd08950756079b063f09f50972075107c4081f085006810842085a07230836060a05ca0937083b078907040a0d081707910826078808140872081a07ba06cd07cd0790075c084a080107be082d091e09260888072e08ae06f8089408f107fc08d40915073509330732077b080b06eb090908d408e00700072606f807810902074a06d9096408c80797074607bd079b06d7091c0976073609120836088307ec06d6089007ad08c1094907b808250797086f0898088d08a905e7069707b80621088f073d0758091e0824080f0796063408232b59,
  0x86d09b0089008ea0826090f08fc08000730078707eb0881084e07c60a190753087607fa08d8095d0779071007b6086207fb09180983074a07410a14076206b5082506d707c4080e072f0740087a074f0792085c0832076607bc089a083f0782072407ef08600746081b0a3c08a7073c08d308bb07eb07b6071508c407540700086b073a07090867083f08d8079006f7071808e408c8082606f708b408b5071807a00725081c0802082405e8084f07e9087f071809d0097808ff090a079108840941090e08ab09c106c50855093908410721073e082d0776091f06e9084a089a0873083708c40755086e061f07ae083a049b0607091608f607f40830068b06fa0826089507d6067a086a079b07b1081e076a0880071708ab06fe08fd095707640819060507b4086607f70962087809520916071907390b06070b081d084d08e4099a0929066309bf08cc06a6072607e6083e083d075409b908d7071b070007f8099407f207c00802089206d007b60707072306fb079c07ac076007a1095607cc08eb07c706a1084a07e007d4087507c7075a08f807d7083b0891080609ef074c077c07d507d1077208320929083908e5082807bc0863076408d908ca2b20,
  0x81b07d407b8086206b40797076f06bd0880083108ba083d093308e207b4085c078708f607c5085808c6067708cb09220823070108e9075a08eb0974084c08360882078406e007ef071f099609360835071d0864074c09950742097c077505ba084a076208fe08de071608d8087a0848074b089008470667095f081809b5091f0736082d077806e3077806860778072e07fc06ab074105a10869065207a507c8080a090906180819078708f105e20819079707c1093a07fd0945074808d3098706f907ec095a06f8086c095d080d08ee07b408670839081c07dd0795086a07a707c0085308860809078c088906af0778079d08a907ff07e007fd075e089c07ae082b06de08aa081c081e085008f2074a08ea085a07f60934091308bb0a96095b0906080607c607920711074709c308e607fe09a3083d079d085f078f083c069305bc09b00767088e089e0780093607f407c7092e06c307db08d507690856067e063908ed062d088f08300728072608ba07d608560819084407180782094607de09340854084c085608ba06bb078c085508f706e70997084d08f106ce082f0619084c08fa06d806f907d106e606ba0a6e08d208d108ae087107832b82,
  0x6fd06be08d7086a0862079c078e07490876088a07a0083d08fc057008d506ab094d091a073107d3085507c10989097d087b062a06d408e2090c087607bb06280872070f086507380a62098008ab077707790781082c09f308940986088b07cc088b07c208c8094106f708260841076f076508b809cf07c708cb0868083f081a08330724094406c7099a0836070a08d007b7088c093708dd08f008a9090b0939085c08330771080009a10740077b09e0077707f0073707ce08d208e209930927076307da084d09b90845083b077b08a206e9063c08ac0800094106b3082207c7076f06e706da059b0878089d0824071008c408d8081d07f405fb06fe06c10877085706df0713073c07f208da089b075108d207ee084707ff076e06dc07a40843079c08e8067708a8094807eb0955089b078d08d40814087c07e306540782087307a108c708fe073607a8083a07ab07ef092d092009ed07b508130899081a084009ae0762075607a70919082008e106ca08800790088107d5088a06f00917072608a608c2087408b70962078507bc0845077c076d0723088d092807da08010788091306ec0799086008610677077c077a074b07c9065807352b78,
  0x618083307ed07d6079f08d609aa078e072a07c307de07c6083e081007ce06e007a1060a08290755078806a7088a07b50510097b0733092f06d20920085d063507bd078d070f084a097b084b0910090207ef07bd0880081e079106c407e507880784065b08cc07450731083808a807ff082108a907460594079c08b706f206d60863081707e807b2088d08e307460732080508c5072907a6081b08dc07fb0735061f094e070f05b00696076d089c085a0883073508b908e406f807ec0686082808ac086c07eb071207580794079a0822084306f80929079508e10893079907a2077e09d2080808b208f607a10739085809b107380865071008cc06e0083805c9083407f50794078707a007af09c4094a07e0066707aa08c6089e086106c807d708a807f307d90a0608a007de08df087e07a40863092608d707a308cc08ea08cf08e4071308130730070c080d06b706e506ef07930953076907f105f307e007e8080808880860077407ef06f1084407ee08140934081405b2073807cc08ff086e08b5085507fd06dd07550760078d08ca08f807aa06dc0880081806a6072d0749066807af086106ad0709077d07bd070d077c07f008c72bc8,
  0x8f6089e05fd077907ac07c207c00a1606b8085c07fa07fb06e90806097a070407d6083508fc081f096d07bc07ea080306fb078406bf08fe09e90828073c05b808aa0725074a0980088708b6090808b607be0746080409e808c8068007e008d3072a088b08e80a6c076808ea08b2077e080808e5087708570726071f0763085b09170785095806e00801088a07fe075408af07020864075907ab07b6094f08c00839083c0852093207c80800088708e708b8076e090f074c08c707480817072007c006d408ae081408e90a4d077f08840958071007c8089c07a30804079d071007e408e3074c07fa08b209930886066f06b80795069008e907f9074d086005c1080707ce085807b608da07cc07d8061e08a807ea0752094a07340912073407cb0a2508320a76089e0939075c0a73075f077709820747081a0967079f0775070408760871081c07a407fe08bf081b097e0884085c0712074f09c708c50870086009060910079a08bb08cc06dc082407e70821088f094907df06fd076407e8071e08e3068209520878073f0849072007950871088908d3092407240817098f09fd081607e00841077c07db09b307ea06bb0835090f2b75,
  0x95708e207df0899091d08290730071d07fb07a807710927070f07c50893079108e9080d08c407930747093208b6075c082908a507f007fc079807ed0877098107cb077b075007b10866069f0715084c07b9079a07c4079a0779088a094007e4084a075a075a0770084907e20842068808d4081e09010788069b08f0089b07c307a4087b06ec07480a320895075e08b20804090307cf06ea085a07c708b508d00823070a095d0600088307b308a3074d07f80910084e086f08470803065d085708c508f507cc087606c005bd081a05c50841086307e30686081d08c507b90791086e0733087c078a088708e2072808a407f408450781087708b2081c0882089206ca098a08ba090807b30889083d075707e105c1085e080d0739073209600790087b07c6073807fc0911086406f6082c07c70838065e06fd074b088506ff078f072b0865081e0a3606e0068e084906e90824087f07b6087707d007e207d2086f08a2082506f509a40684085b070208af0878086e07b40857089709e2074308a706de087c07d007a608c8086b0841089e092508b1069c06e707cd08b0085508540805085e07aa0907083107c9081d096406b32bbe,
  0x8630818079808a308c008b5082b085a08b807e506dd09dc07e00916082b096806b506360785079206b8088b066306f808760896092c0817058708c109820a3a07290a06099f0705073207a5088208ba074d07aa088f07b406ca07fa098507b5093908a00809079d082b073c08d306ae0799077b098109e1081707b50a7a07c00802080a0832078f079a08b00805082c085808f607e00980083608e507db073a07f007ac07c4085b079707a1094908cd072206a509a4089808500853079d06b9078908610849092d06b70898074406c908e208d206fb0836080d080506b1084707e1080c08b107d1085108e6086b0798082d07f70697093f06f7085b0b690a450898091c079d083507ed09ab070308140860086a083609e907fb06e107ba07460693092107d5088606fe077f07f4093106f5072908cb072907ec076c084507f007aa077908fb0785075d092307120806080d090c082407d4089505f307db08be06a7064006b607270783082006cc08a307df07cc0938081607e908e908290696078d091e06bc07ce093d07f409820890086706ee07ba06e906ce0846073106df08ac075f08d4095a086e07ce089d08122b56,
  0x72a0680076307a5089809bb075607db079d07f00846087b07e7087b0944099107a8072a07fd08cf08d0081407720766087106ce07f407c108d108310a4f07ec083c074b08350701092706e9073d076306440739080b07ab095307d6079609bd06f108cd092008a307d209520747082508c308c1073107ed09df07e0064e075407ed08c3080b093e06f6077b070b0856096107a207410981088208fe05f308c3088207ef08db0767074d0876097609d008d105a1094b095706d7082608e508a8081907be07de07bb08310667087006960865094f068207d708b30a8b09ee07030a39099105f0066807220820098407ea0900079c083e075608550722071b06f50859082f07f3085a07d908bd07e6073e085b071606ed092607bd06b807d606ee074f08fa07ce0640079807e0085a07b307cf0a0707430831067e0709074408ea08d8079a0855080f092007380677084608ae07f207a90651085d06c90972089d0700078b097707a70783079e09c5072a079708d608490814089f066906fa08a006aa08c608a30629077b08c707f50988081c07fb07db0830083707850648067b06c5081607aa0844074b07f5084e2acb,
  0x88707ac091507e40877080009fd080107b40698086107a7084e0859085507c2096f07990778083d08d0084c082d090b080e087b06b7084d0901081007c0067d09a7083307b40a2107e7073307c507da0860093c0845090709dd07f20720065d06b109a30832080c073009be0917083a073e08c408e4079c09630731082b087306a3080f076d0927082a084608b3080208cf08a707f60805078b061507d9067806c00891085d0730082107f80851075b08db0947090507ab071e07b9084608c40658071d080b086107100979081306b0086c0893087f07dc076807d308e70703086a087d076807d007ff09f10879086c080308480958062a0730071f08760848080d075408fe07a00713071b09610a56080308c807c406d708dc07c506fa07c7096106e506ef079c09e50a0d07cc062e089a076307ea090c0743087908820642089f078709130970076707f407d60815086f083b089e08df0b190861082a08f2091907e0081a074d0824088207e5070807d2087f07c106d107f007fa090f099707d307e50857078406870822092608450800078c0a1508d607b40a77075b08100888088b0805081d090207ab2bac,
  0x88d06f30956088f07cd08dc071408bc07e907a907c1083b070e0673088a097c088b07430747083708fd081207ff051e080a075008060661087d07e2093d09de06fa08f1086d078a09120920083a08e9077a077a078a0903082b08c20795072106f9069908610610080607e90877083c065e07e9074a0728097c07dd08720783068e07e70826085e08e606d1070a07650935074906dd080f08f506ca089b0750095f06b5077c08f9068b07c508eb09460975086c08a10896085707e4083507eb07f1093a07e70654072f097807e507da07470685073e079009f4077e096907c408d40794095806b8094a06960909094706d1095e081708f407d807a50978076e097c063a08ff08bf069608bd07ea086608380742093d081f0858086d08a409390952081707e106f109c8090a073c097b07d60866093007df08830873083007c907c807720994078708690798085009cf07e208380795082809490799099c0977074f073208170811065109c609110914095407c9089d076408120677085808a709e108e90856070e07c707a6090b07b5075d088407de07440992070107bc074407820935079807e6096a2b6d,
  0x9b1077f072b08dc077f0781078d07f307ce074f090c07510705082f06e9061b076f07a6076a073e088f07cd06b30831073a0836083c08d20767073a07d20725087207a80767071a0867091a07e308940791077e08c808fb0814075307ab074708b408ad093b072c097e06ff083b06dd07de07f40841082907a108720852089d0918081e07c8074105fc07fc09670804086607cc085e0885082b09c0076606b1068e08d307e7078b0811087a075f077e089d07c7072007ff067e090105f107b509450836077c06f0079f0757081c0900073508d608460713084b09a8077907900730082b076f079e07e6088f0667099a07ff072107850797099507b0080506d20890088006af06f9083c074b086505d70885079a085909f306d60797071306f807810941090c095808ff07ea08e107f9076a08d0088008fe06f507b1071108860759095508e508bd096e071f07a5087d086707ff07b3089f07b6080b07f806c708fa097d07f608c309340906070e082308b008a60886080d09f4082f092f0a6509850839078c07390857089a06d8076e07d8078f0678084007530636089e0991060b074a07e406c42bae,
  0x70207f906b2074b079807ff0885087c06e8077606ee077507fd090e07c706bc08680746083908d4080607200763077108ba068e07ce06dd085a0a7c090f07a305be07df067706d707b707b907b7084807d50879073807c608ac0a2b08280930090e08350881080706c007fb090106b108db08b707aa076c08a106c707c2082f06d208ba082308ab0941069f0888091109c2075806870773092c073a092508bc07aa074e07ce07af08060908085407a0079506e9094b088406f207e1077007270838077108b8087409a208c0085c07c40827076f07870750075507fd0a22083d078107fe08dc07b0085407c407d60888080d07c9084208a008cb071a08df070f09a2082d0886078907fd0795072708e2076d08700790089909d109ab08c008e7075007ee0820080807f7088c086b07490816077308b10869071d07e207ee081a06ca0945063007ad07480af307f106b9075707f7079807c1086d084908130927075009a5082f089607fb083909e9071f082207f30874082d079808b90933077b091e071608fa06fc06cd088d07b3084307de0807085508c3089b06dd08970652077907a108ae2b83,
  0x73c0763087a0878073407d7075e077c06e007c70821083b06f507ff095707e5082c08d107d606ee087d0707093b0933075d070107d1088507d508b0085907bc07970772084c08d20831095d09b6077406d8071b085207780890080508d005ce08c208310a4b096706d908b5097c090b059d098307d0074407d107d70904077709f808db066f08bd06e3079f07fb07ee08200719075d06da07ea07ab066708e609bf0708078305b107a707b106a208d106d406fe08890828076407790a1807c50854097809f306fd084807b308970984078a07ae073a068007950937080e0815087508f7087107c106e108ed0832095f074607ae06a0083c07fa087608b306650876090007ea0a1e094806bf078409f809b407f6075507b207cd075409d506a6079c084706b707d6089c0913087307f30a05094e081f06f1096606b1099008b0075208570805085d088206c2078908e107ca0735097f09f409f9085c096808770700078d086f081907d0082808d908c209120825069a0a020638079c064c07cc07b308c40832078e080b08fb069b09a007f6075207dd08c7072407db06f207db0794084b2b1e,
  0x75807f10816082308aa07540858083b074f096b08e407ac088f08a306f0079409ce0802083207a70804086d077408b1086408a308270aaf0908096408000883086f090907f707cc071b07d00a46069806da065909290885086907da080b091706ec09560742084f07cd05eb0608076909fa095308c1069507e7073607ce09b3087b0aa907fd07eb0ab5075e08c607550a250870083d08de07a807fc07ec0736080907f00657061508c2085607d2082c08b507680680062408e8085007140804088e07dd06d6093806a207a007410809076407cb0928095f0817083308c806c508ab092206f8085c07d9084b067906fb075809c8084c0844074c086a07b008a7079d079a06a406ea0807078e077807e90933075508f2089d086508a2095007cc0747090308590978084d066c084307ff082906de07be08b108a607020712076808340a670888078b07110923088f0716087c05fb093e0971079806d406e8077b0844079f08d3094c085f076f08f2077e08ad065b080508dc078b0755068706db074008710856081007e40822062506b7087407b3085b07ad06b2081207fc08fd07882b23,
  0x81b07ea077e085006ff0683078c0826086007fb08fa084606b107be0798098a08c808740a2b065b086707be0768075908e709e508bb065407bc0839075b07420824068e06eb08a5087509b5094e07c10876076007a9086b091d072005b0090107db06450795082007c1086706ac06fc07b008c9078007ee090907f908cd0803093608ab07c5094e0730080107d3093308940836071e05d4082f089f071a079d081a08640718064807eb073006a3067c08eb077d09480742075308c905f20767075207e30831084907a90746076b096607f10819079f08ea08af0899079107cc078008c007780867071e0710090f08aa078107ae06e2073408a1082b071206f9085507d4086b0622073507c608fa08dd076a080a085409610823083808d806f9074508ac06cd080f09a206d508c10617068109f70839098909040825094d0a6e0899082c0705089308ec077c0871088a087a076307da083d080a04ee05fe068f07b208b5088c080b093f074c06b006fb068606f60703060a07960516087e064e06b0088b0828077c08ac07ab07a10883064e087f072c0783096007c407f008922b36,
  0x7db073c082c0860089f08f1085e06bf08830889099e075f09f7072907140809073f06bb07c107cb0824079907ce07f90771068d07a806d90996086908d8087c080708fb097106cc07c2081e069507f107ef073707b9076d060008800728087e077b082909b307d808ba07830a0807ae085807de070f0865082d07fe07a7075007c80827072e07af083f07d30739083d09c008f408840821066506fd07c80807085d091407c0095507c7068c07c408ab065206d60866099208b7075709a107460768095709b507d708bc07e5074608b2080d083d06c008d9080e071b07f7078b08190973090f07d9063f06b6070b079b08d8082508c604df0634084408c5076d083d089e089309b108fe095807cf072f096807d907eb092f065f0732085c0927086607100745069107b1087608b50897088e084a071a072507e1097a084606920867075406ff07b607d407770664081507960821089d07c8082d07940818081d074c06ea08b0080d092f0863079e0933080208b107c506d0086e087f08f6078207880864096f0945078f07470944088a08ac07b707d00a1b0905081b06e22b23,
  0x94d07e807d106de085708cb07bc08b808ef07ac08d707c5076507a008f506e80844086506a0062b085b080509de0761082a08a508c5073607bf07e20870098607dc0908076a076206c0073d087307f30869085d0939083208ab06f80878074e096507650776091c077507ea088107a3082207f906ff06f907c107d5084d087508c009cf06a908cc084107320769091f08a80835079109a70786085e072e06f60921097908a406de087b07c3079d081107ca086307c8074b085b099008ac08250940094108dd0776071008bd078e074b092308bd07e107ef096c089207b8068207b7079d070807ac06e80682065707ee08a207eb065408c70776093708ad08a5079806eb07d8084e07290845069708010882072609d5088e07f80922070d08b309620898071307e30808084f06e807f606ed07da081908a606f4087309b3074908ff06ee0802080b080f0759081a0877090308b9084807760ab90747095907aa0718071a085206c807c1083c098808e909240917080306d0062d083c070a0837085906de088407dd079206fb07700891087c07bb082c0731086707b92b40,
  0x7ad067b0889079b0832070808460671095d0825071d07e3082807bb069f080d07850804080c08f80792074406a409eb062e073d066c08c0088e084608f208b906b40752078106e10789086c07f707a207800715090e09b1078a07fc087d076107d107d909a80956077d060d083c0656074e081707d508f50948081007ad08340737090e076e0825074d0717083707f8076e08600665078e078008230873082a08150710070106890664088b070c08bd082c09e90820085c07a6081408e6089e08a1068808d206e808ef07090656071f092007e807700634086c074e08ad08db0882076508a708ae098105c7086e08160929081f08670858092807cb06d007a807f2097306840826083807de0838081707ca06c60824083c085706a9078b072908c80968094807d8079b077507a2068a06fd06a3085307a5089a0778082307490755086408cd093e07590859077e07ac07740876072306dc087307bc09e40704076c09cd087d066006ce07da07b706a3081f0770072b080906c208d407f307f9072108b3092c07cb08cc097307da07a207c8073107e5096e07f92b45,
  0x5e309a90745063e079b070f091908cf0826079707180851082d08d7078806eb06d407ab07f0073305ff0924082807b707df08f50883077608fc07a60798091d07d9095506cf0955082d07660870087a08e107cd0701081509af073f07a2084c0887060a093c0939092206de077b07b90849080a08dd099606f5082d092607e608b508bd08b1065409170756083b07ed0853081c09a9073c06f809eb07a00871088d0846093d06d108e90846084d0797089708fd08b90609078b07a7089908bd092907950835085e07fa06f507440857091509f507a60713080e071b05130650089a06c306cb067a083a077807a0068706af085e0600084009bc090a08af090106ca083c07f3086b0935070f07fc094108d005d107aa08db08df07c80765078b06f80855070807a3068d079006bf04a1065408050a2707920861075c07e606fc07df0a6e0767070105f6082307ec081609c607df088d07ed08dd0887085807d9066607a9074d08db078f077e07cc09030869086307b2081b0708085008b807ac078c0718086e05f0076508380787060f079c07dd066407352af6,
  0x9230972078008420648088908f80850078107d708b50895078107d30851080d06570958074b075506d6083c07500781085909bd070e079308aa06fe07760960078308f807ea077407be07f9082c0864071e07ef084108d709670891076606de088107300804078c08d9092a083d06ce07da081f085008e508b809ef079b06a1084306e50714072706ec08ad07f8073406c908d805f8084407d2083307ca072b088508d70933070909ac073b08f1077b08060814096407270722088c070a0892077108040749097006e6088d08550678085407e707bd0977096c0745083f087e07c808ad091708e3077207d4073106e0063008ba06fa09ac0751070f075907a8075007f80820086e07a708e3080908bb082708e907da079d09c9078307d9082208af089507f2087207b60904086408e705e607e308f708b508e406e8082007cf0840090308d606ad08b6074e0716068e071b076a07ad0816068706fc0723075007b40731097c09480790078105d70a23072009140a3a073e07e8083b07630825082308bc075f0838067a0934078407f706b20a14083d2b1e,
  0x75306a507dc08ad074f06a6083108a809be070107e306ba0942077e08a20756071b084a088f080a07fc068f071a084e085c07d0091d07c108d008a8085a073c06fa07e508ca064d0840080609ef09440755072e07b908f906ec07d807e6094c071a073508f3065808520890068708d4096e08e00849078307f407f70768081808cf07d10871071e099a08c308d406c90639088608b3061607a109b305e1079b087108810812077a085108c8078409e40748080905fb081107da07f6080b089407fe09d9081b07730867058f095406a7071007df0896078f08a20808080108080829080b0797072f08c7085a07eb06d30744075e083b078408bc0969068807a80898085106c00732076f08e40890086307b707b70771090307a0077b075108dc08890639075f0749079e073507690907084f081106cc08d50770066407da088405d3075e0748095f07da07cd087507c708e4071608e40a69076a095008ce089307e008c0097e079a074806f307b808fe0964093c07e807cc0a0807d60772087806fb086708b908ea0824080c077b090d083a08542b1e,
  0x7200958080f0727081108db0711075308c006e7077c085b077309c205e3072a07f308ac07d807ef079506fa08b7086f078f07b00777097407ed0a1307fc07c605ad0897086e083d091606ff06ff09560815087f091c094307bd07a0070e08b1061606e1083a08bf080607940783083308060904077c06c7075b072d0890078f07010880083d078507ee071c086c07f90637075b09c3080508d5087908c008220679068907cc070108ae07ba06e307f2096c086f074b07bd07d107ef06f309ac070605ec07de0755086c079d0746098b07a908e0083606ec08e3086b080d0797067d07b606e707ed09c807f709510819099206ed0861073408df0845085609d007ee09100937078b08770809085b06fe0839080e087f07d7077f077e0912091a078107080764073607d605970712071408b1077b0698074a08db0786068b06ec0880068007d9081f0711095e081b07eb075806ba06cc077c086a09a007bc097c06ea08e1078006a7086708d6085d086a07b607fe07e306e108a308bf081d084f077f086d09cb09490771084208da084e07832b4f,
  0x61407ef06b1085006b4081c0725077e07cf086a067e079b088507420866096906f807e706f7081f06d206b30886079a0795070b0738086d07e1073c093a085f06d00903075708e708ca084907cd060d07ba06620964094206e1085f087307c707ad08390812091d08c206bc076606d506c3085f08bf091f07db06ce0877065808ea069f07b2087a077a07d407aa07f108700635077b084e0852090d07d0082e07a407d808020892085b0748089d07d10a190806084907b7089907db07c2080208ca0803075a09930890071d08390a3c08d30683064e07d207cc06530808089408cf09ab097b085d0948085a06e3072206fc0740087c0a26092208270598088308930713090106cb0773088c086407fe0800081606c20830093507b009530879063e090806e90827074f087a08940834079c08940921086f06f906160928089d06dc08a1084208c5083c08bc07df081d089e07fb07d5080606fc090908af08150a9807f9082108ba07ba08cb080106ec0719085209bc08b1081d07c208d406e808bf07210748086f076408210901069a2bd5,
  0x7c708f808e507a70860073008b909d706b007ab0852077b080808290801072b06ce08f00909080c071d08b8081007e7075f08e2085e076e0816081b073e06f008f10822088c065f06ca06d106f00789084708060687078f08b7083c07d307630771080505fe09ed08b806be088907a508cb075a0924086f071908e0075f0931072e0889070a087408c3097008df07ff086e08d9094e0857083e092008b8089f073106a807be0886074007ab084805f808fc082a091107fa080e07c20618093a080107f6063a08120784090006a607d808a8087e0783088906f706ec06bb074a067d08d8074407be089a073d06f507b908f2088808610733087408c3074b09280802083e070d073f080008bc07c806f1085407ab0710079d07aa0790078e07b907ba089d090a084d07fd09090969079c06b50684081e06fc074f075f06bb081408ed077207c406d7077f0885073d08bc0780086107c207e50916080b082807250982098606f609140725086407e2074208bb086a08490758076305f7086b094a0801090407170736088c070207c02b71,
  0x8050695076f085e07560742070607660805071407fe08fd08f308ff084a0654076f07fb07460730062808b4089709ea06d307c8090f065807eb07cd06d3062f0831084a085a0801098d074f095f079c08aa0853075708ad08e8082407fc08190a0106bc075408b808bd066d07fd08da0702092c07c6077309c106cc0667063f07650ab5076e07f70857071b078c090608c00840086a071608e4073c07b1071607bc050208db087607ad06cb066d081608f2079d0829097806f90834084706700722086206d3081f080506ea07eb087406ae06ef08de087e07620814092b08670769074d0781068a076d079406d0093e061c089d069c07d8071b08af07910764087e07f507a8097608e2065e07ba08e5087308c80685075a07a0080408100890069e080c0887089307db05780771085409140826089108250823075808550919096c0a09088406fe07ff0768077f07d006ba075808340a4e07f40802092e0822079b083505f6089d07ea07dc091c08b7096c07f605a20796089d094206d60836090508290951072108e308482b28,
  0x8e9083208df05d7092f077c07c3084a08a20937077b079b0961074c0880081806ca084a08b9083008960853077508d207da0841089d08ed07900766085c080b080f09cc0744079008200675089f07e4087d087506a608bc064406b308a6077707f7078006f809300801095f08c5088a08ed081a080f0900068507c908da07bf08a30924075007dc059c072c06f7091707c508180864077c07cb0738077106bc076108ae07480a260941091608bf07bf098d080806c608ac08350781071807c1076908d50731099e085408d1074807c0080906f1089a09df07210820085807b50827075b05ec08c4087d086b083008d4073b07f7076c079f076205c0080007a2082607f30856082b08b3085108680824082b0755062a0931073f09d00754080a08c007d9078c078b08c1087b0819092e05ff0709080406b108650847098d088207b70812088607b407fe088a075f06d507b70a3e0a2e083f06f407e206ff0707085b090e06e706f4076f06cf0760071c076e088a074a0686067508200872074306d0066e07b0073d07e32b69,
  0x8ae09ca0840080205b90982094d07c1077809f8085d076705cd0866089a088907f1075a088008bd09a607a5082307c9065a07760647081508ac07d3092c092f07f20703093108dc07ca09b308ee0a5b07aa099808610894086e061d093f0923084e08d4082f080d08f307a407e90847075805e209d1083a079c094207840658080b07d409ee081908fe073609a4060907bf086b05ad0a420793079e098b07390811095b082c08b4076b08210768065f0a3b088a08b808240870072d09910825067a071507a7087e0892078a06ac085e08300832081e0756071607bc08cc076a085507b308970a4408c207b306ee082f070808380a9b0889097a07ad0a19066608e90912085a07f608b606e708ef087f094307bf079f06a108f108c707d80714093107950a5607e8071208bf090b08ed081208e2074c092f079e066d07a50841082a0611074708cd082a098b084b09140747089607d707a507bd09850614086106ec0816079c089d06c509af07d20798075208370a62074c08ff093e09be069108310877086b07142add,
  0x6fd095d07f80867088406be08b0088c083c07f6070d0840079f07d807a2071b07ac08300986078006b608a70783065c080508c2094d08c3078e067a07d4078708ee086406380710074f06b608d80795076008fe08fd07db08e70731090407e609ac0799072e091c07620638088b073a08a207ea087d08de086307e70854077f07b107df07210950070e083e091f08c208e0080008780904096f0745072d09290664079208460849073c081c08c0078409c508ab08d506d90776083708b506bf0822087107a4097d07a308c1089a085a090a097d07d2085c0741098109c8082207a20808053c0805091a085206fa09a2083808ac085f085b0931068e08b40767082107620924088f085d081209a507940a4f0796074308f207b70755093307450748082009d807fa07b2088507ae08fe07a808b6080d068609b306960654095d092d070d074a07250a5806a806c608ec0702089807e3077b078106d20846078d0713085407b0091906ad093c0a0208ba087a087d08520769078207e3093707dc066e08ce08a32b33,
  0x77c084e06d1076408a2075709eb099007f408f407cd09110722088e09d109890925069108a10872084f0938079808b907a408c308cd081c056d08170a450905090608e406e50737069c0881093d09ed083009d5058807fc06ef07a6092b067f09850884061b079907c3099709380614080f07e008f709ac081a07c707490656089806f3083d07e3064308e708b00790071408a008ad07c1083f06ae0913074c09af08320715086008c80980080b08b806f8079f0779084f08c90880074f075d08d807d506de091806990863093e079b08cd077c0678077309c50770076509b20929089f08a40726073a07d2095e08df084408eb08610848098206ab05c3080408bd07e10856071b08fe06c807fb08520848079d0889074b07ff0750082b084805e0070208bb09af0953099a08e508330848078a0938095407ac067208bf05d0081b08d80a87063208a808290912075407e3081a09b60702081906a508dd081608d906b3080e08df083907d6089708d3098d07fc06a507b507fc07c70940074b097f08022abd,
  0x8e9067707fa066107ce077a085605f306880808075f07410769064508a60846084e070d076608c0088507b706d9077b082809e30928092006820887062f085909020929055508790825088c071a08aa08c1081707a806fd080c075b07d606ea07c1080a0756096408a708ff086706e3081808f207a4079007c006db0736086f08fd077f072c07d9080a084c069408ec084f081907b607e9067108ff083d07d4089206e90a1e096a07e407dd08220673078506d50a090a3e067108f409af085407ba0835077b08e7089c087d0734082907a708df06c908ce07400745086107d9079c094306ef08a007a9091b074d07d9076307da090e07b607ea08a50a61065407c90685070207a00788067f082c099808c707ac07b2094b07db081e07f108ac08cd082808bf085e0832088f078606f40797082208cc07c20925077d0a1d07bb094908c50875071f08eb077b0900088009ed0639084b0657073908c20854085d07a105cd080a08e7076106de085208e108f4067c08bb0800079f08ba06ed082109052b33,
  0x6ff08580a3c08f2096d0588071d080d07ff070b070f07c0081508cb076f076206d407d60873067b070909f50616088c074608b108bf08a008d5081f073008900774059807ba0a2e08bd08270790081407ab085e06d007ae08e307ed0749097e07dd06f408c607e809e30740083f098809540795071d08aa08ae093e07cd0943083f084b0a1508b2085a08ba0832081307de074408d308b907d7095406ca09680746071a0748067008a307cb06d5063707ff075406e107b507a4088807a508ed08d7080507d20716070e08cb087f06c607dc096709bc09b306d90700060d077105ff09630692079c086c092b0809073d08fa07f50859070308e50728083909a7078809a206d008a007ef07f407b808750872072e086b074307b405630927068f071109130780072f088b06ed062808170721084f073b0704071b07a8084b095b080e0709079f08d408f608ef073a07b1073007d307ac09430847075c086107c0082a0a2c07f609a907b7074e077208c207f2076c07fb072d07d307cb077c07c22a9b,
  0x657095c080f07250880074609ab06df072407ed07890887082607d4084e08e8094b0812084108da075b07c107cb093a07f809580902071607e50996082708be0839070809c40703085007f2093a0973064a071e0786083307a607ba09bd08870838084d083506130869090908340994086108e1089d069e078608f80947082b082e05f208de071607ac06c40673087c0853070208b406d2089c08910852087b09c708cc07b206720901099f080d0671089d08ec071a0858096f07760771074a06b707a608a2089b08a70703066208c308c3087f091508e20963062f06e107b708ef074b08250a55080207ee086b09d706bf08bd07b6095707b807bf099b0853085008ff084307e107a007e006f407f708b80a020929086f086d086609040942084c092209640a3307a1087108ec073108ed084d07db07240812081b07b90745084907db0709065f07bb087908ee08f4083f07e709b0067506e2079907d8097906ad077807a50768080c07c006f706ff08f507d9096e081507f308a606fd2ae8,
  0x8b2075908b007af07e40835077b063d074404c706c7061d0842090707c70866079e089c06bc062b08b307a0088a0790092107a3098507c50722072107f9061b07840913091308c106ed0754098c0728075c077a092f06f6086c093507d6074a07060876078a070d08d209fc06b6089a07f5087d06cc072c094308c408f708a8099e0902072b07f707c808cc06030a19086708ca0a02084d085a08db06de095a06ad078a09e9078905bc062c094909440658097e08e707b7082708d108ff09ad09e70955097208c80756078d068f0942074507f5095806830849089906c9073c079c07a1084c0951072207d40869059906ba08c306bf07e4081c06b0083b0889088b06d80942080d09d507e4084c07c1079508f8098408cf08c608ba06b307ff0817087507ce081207e9071306b1065907ff06ac08e1088c08180711077307ff05ef091808ad06ab088306ac093407d3085c06e508b6066707870588091207c906a90681078d070e086206c3085909b7089907cd091a085907c606822a43,
  0x67c072d08e1093f06ce08b7072c079a075b08e609d60624082907e1074a0a1c06dd094c0a6a0797088c090b0a6506f606e20769088806fc069e08da077e06c508d406bc087b089008a106fe082e061207ac0743080207c30a5b07980777073807c20668074d07ca078e086508b6098305e907f507c207f20849081507fc088c078e08f30732097d08bf073007d00a6207c006b707ed06b107d107e807ba086b082d08af085007160797094006d1089107e008a808d10893088f08530965079b0753092607f50580073e089d08ab089707a207890924090d088607ed07fe090e0869088807d707c6078f0762094e097607ca06aa0772075908380864077d05fd079507f907d5081306cf07d208b406be071d07dc07cc08db07f8076106e108a2064506aa06fa069f078209a7088d086f086f092a0888097e082707a1087a090407cf07e20968093707f9080508d50905090708ab07c20777098c05c208b6076608fd071f07af077a08c2089d0819091407a808a6094205e606772ab3,
  0x7b207c407d00715084d0822075c07ba0795085c08e8084d0964084c07f1078b085c07d90728091c067b0a8008cc083e0675083508260817077f07ef097d072e07fe070f071209ca0724084407cf085008ae08b806c406ce08ee07f107c908aa092007d809c7090106a607e70848086c097608cd06150707061d0838093c0732070e08a4064b07ff065f077b06c80831080107ef06680825073b0885078b0a16088c06e207bb06f907e608760936077f074e084d083e075f06c407e9076a069f080d082e099d087106ea08a1071e0710082508da0993083907cc09e607dd07c7093308430679088c067508710886081606b20926063608f708ba07270894065306f60851070608ff0687079906f5095208680656081a0ab4073907380921076007eb098e053b06bb08cc083c08c20817087c0809080c07890894072c08ae08e3088c097807e2089206f308af0879069d0781092908d209c30910052b0921064306e708d1081a079f076e078708a1095f08c9076b08e906ff2a99,
  0x87c083c06f3081107190903077309510999069a08c607dd07d106f70901083c07b208a7078f065108260745082c07e10663072507d2087908b809b1093608b5089f07360852073e0933080b05b60b2706d707ea08c2089008fd06e607ae08af06bf07b2095d06df05d50a8708f6095807dc07f407b3070e081009290891077708150a0c08d80955085f05dd083708b406860898083a08690975086e06cf06c2079008100879088b07dc097509e20850072308120833088a069d091106d2088508090708086b07a5075306cb076306ac07e2088e091e09780998076e06f70848084f07cf081407c808000743076f07e107fa08f206b405dc06bf081c08c405b9092607ef079e07ec071d0973065e06a108b708590628088e091b080a05c008060a1107b306ad07d608c209a607ed096b06cd07d209a708890799092f072307b509c805df088306fa07bb082b065807630a0008d307750721084f06e007a609150652085607ab06cf08a50b2e08fb083907c007e907162a58,
  0x7af06e408a609b1085b0872077507e90985063b07e6086606a80799075707a3083c07eb07c806bb077c0906070708a7081307c0082908ed084b08980844082c075b06fb09a9082d08f30879063208680775087405fd0736051c07cf08d7083e07e107eb069508fa08050696074c093d0867089706cc070107e707ff0887091607c607ce08c7096a0a7f0794071a07c208b6071b08eb06b2071d07eb0741088e07af06da08f20669095e07720829074307b0090808900992065708220747089407e6048409180892080606d2099907f206de082009160853088608ec06890a030841082807ed067108cc078108b2089d080f087b07aa077a07c00ad405ef087507b0068906fb07dd091a086b0a80095406e0088d07bd075d07f50792070b0798086f07e206ff0848080e05af06b407e0096a0729079909430817077207b9081707650872084c089307f4079e06d2079f087d06ea06bb088708b20834090b08060863090c084807000885085407aa077e08ac09c32a7e,
  0x72e07910890087c068a06a107e6083107730894071a07b109f8085907980787092409020743086007e6091508160796087207ec091a0ac6060109a30885081507de088306900898076608cf06d309020851084f0928083708db0841073f0788080409b80947073a07fb075c06cb078b08eb0973084e07e3088e0795097007b8087607a30996079707d7074c066e09ea07ea07bc0850076c09490934089c071e094e07bf0814084006f506eb0705090205fc060408bd07c408aa087007d1075e070b08bb071b084b071b08c907c0077a069b071d06b0098e0815076508a4079307c608a6066f085208aa08ec0810078d087307ef072008ff08a108030787091307e607e3075a07f607a20605073207f407f507f309750986070d080c084b0789086c09b5098408780850084607da082e077607dc0772054e086c077d08b3098c097b099c073f077a085709cb0816068a075f087707df075a082107d307770864074b07e10588069306da07db067e08c907fc2afd,
  0x87b09ec08a90862091c075508ac06c808f40847086306d10842083008da0825082d088c0a94093c09b80714073b072c06d406890661092307890746082f080f07b807ca090e089b095c06eb0925067806f404df0762083107be069d06900959066e0910086b06a4075c08640854074007dd081b07a6070707c6078a085a07d309350782082908ea0751087f0955087607d6082b07390660079908b1071f07830995086006d608a20712087407af08f40789090d080e085b099e0781082b070a05d906db07c5081b08210817080a0a0a086007d107fb096c075406f6098b0847076806df088c0874098d07fa09d608f8079e05ff08e00861085c08bb071008ac07fa081008660680083e07ae0820075b074f08f30943071708b407a607f8078a088e08a207b2068a071f08b8081407dd07b607cb07ac084a09a3063a0783099006ee089007870884084b07f008db07fd07f707b7068e09f508c508e40660072d0753074a082807f109fa06a306f006e92b65,
  0x8a407c5082f084e0916079a085e074b094108650696076205aa089006b807f807ad085c0869089d093305b70824084d06c9087f0656077d07da082e077707e408b90739085b08b207a406a907aa08490939078508ca09b908960929062307e00928081206f9099006af078c080a066c086f07b508160826095706c7079b072307d406f706ed08fd08e008ba070306ab0779077708ce07940878081108ef04cb092508c6071208e2085d075406b508b1091c07b008bb08380868089a07ef0706084a06ad084c07d00a9f069908c7087c083908da080707d207ab07a80987092607d8080b07d006f80897086b07b2084a06a506fd07fe091b07bf071d050c075107050816095306e6074b08e20787069505fb09bf080d0705073609190730086d079108d3082b069b08e008930865098306d307520686078f07ff0802083f07aa066408ca08bf07af08cd06f00902083207c5089907ee087408e8081f08b7091f09220768079707210766081607042b42,
  0x9e9086609010a5f0895071707e908020921083c088208e4082908700787081305f107c8090b06c3087e08830718089907f508c208df07c906c80699077a0853074307a807ff08a807f607bd0969076008de090808c50a4007a407b508e7080e094e07c0084d05f50882076e08ee08480797096a0917079e093208070700091f08e706930990090d09560887098e075007b1086d07860630063a0863077907ff07840827082105d9082a0616078307ce075a079c08a1072f081e078b073a06fd079208e306f5077f07a60731077807c607b307b607ee08180852087a058a08b306100834093408260953081108420706088f06c506df072308f9075506790a36078e0844071b099c07ad07f20736072808d3091f090e07ad079e08fb07d0077f0738088108d4090e0a3f07b508ea07cb07ba086808c00875086f084e092a078307f30747080508070662074809d60881072706a107ba09ae07fc0726075a086808cd089c0649073f07be072f2ab6,
  0x7a306f407f60801064c0531074f073c0822061506b106ac084e08a408c706be07fb0a53096708ff08360922067907cf08ac0602089708ca07de087807d1081a08090871073607ab092e07f708a406760745098906b306fe077c086c07ce095e06790672086e065208a808ad081e0655093a06b90832086a0812090f078b090908d9094a08d9077d08410a1a08a008bd087b080606f2053b059808a6080e0790065706ac06b307e7068907f907b7085006b5072708bc09c508f90acc0780068808f107af090c07fe0688083c09550824070507a50741094607b2076806a9074209440aa806bb074a074f078508fb06fe06ef071d064a0874089a07f506a209b506be08d9085d07ba07ba088e06a508c80753089e06b3091207d1090108ef07bd0879085106cd08c807ec076c08810787082108e907e108b607be079607cf068206f809be06ac09db07f706c107a00764081808aa08d209db07c707fb08d707b1085c08770914081b09492aae,
  0x7bb091a0758075b088b06f7079709ad080f0acd0779089d071908b806d008e608b2068407de0831082f0865087c071808e107d406e807ef075f075d082607fd074408740610077906d70655074609f10719074f07ad0702077e05fa08ff08520894081a0791088d094008a809610852083406ed07de079f093b0907064306e8074909f2076c076e083c08470768078207e6069b078f08b0092b094107890657079908c1084005f209160714073d07f3093509110987082507500813075b07d8073607120747073708ea08420820072f08d9080e0736087708da06f50a910928095a0708075708280862071f087f084407cc09d80796096008970933075608e40801082c080108fc06f9081808ef0976075407910685074c07d508ed07b8099c08e206c60ac407d3096508e70820082907d808f9072d072c073d069a0784090a086e06a3077e06e507dc08de081007a807b7084f083f083807ea07da07b607150899074807ce09af2b16,
  0x7f806dc087a098a083c092908ab077b08f106bd08fc081807ec0727087a080907d70859087108b108a5073d072f087308ff07220792080307dd089b091706dd071206dc08cb07dc07eb05c1079608b407e6062809be06ff09a0084008290845068d0b3d088407af06c609f809a90814071608690a00085a0821077a09580743081207d207b3089607c706ea085c0a2e07590960082b0776085306e9075406fe0806087d072408a7078f07390734087807e9087a07ab08e807ce0924099f094707b9089b08da06e608600754087b087108f0063508830705095607ca080d082007d906b8083308cd080e069009cc076909f806c906fc0725086e079e076708c6074507910a6309030870079d0803087e055307b109400917090e084707a307cb0951063205de071607cd09e6087d079f072408840749068408bd0a3907e207e0059907c30772087b081d07d206da06cb07a908ad06da073d092309d20879093f0694065707842aff,
  0x71a097907c1078709220961077306e606ec073b07af074008d508c8088d0971059d07e207180810084109740a8c091f0866072b08f5090307aa096a085607f10722075307bb09a10891071907e7095b08d3088707e9092a096d08940966080a0904073a095d07b6080006fb08c1077c070e094708010600082007ba068e0a6f06f708b308ad06ea07f7074e0841091307b207be090407da084607cb086d083306dd084408ad08e60716085f07d406a4076408ad071c07f706960652078d073e068007c508da080b079c07c407bd079308610844079d081a080c071a07f70724067f07070a0107fc08cd0821076b085607530817078d098a085408c9078f077a08dd08b206da083d08950760089906ce073b08ff086a080e082b0716082508f10862087c085e07af073a0804063b08a507aa08fb06fe076c09290812083e073a09590807086105ea07e5090f0642082907280851085c087209c007180821063b0824084c2ae1,
  0x85e06e9086d071506ad09b5078f06be07ac0991086c0971070e06aa07d50850074a06e0085b094806eb06d0084808d708a2080e089507e6069c06e608bc075d08640971073507e106b307ee077007c2088e06c708ff077007b60a2608ce05fe0936096407f607bd0916088607790811066d07ce07a9081e08b8071f08e705be07d10691079d07d706a5073807480905097d091c083708e9092207c3082f0758093c093a082b0a2408c4098807b007c6076f070f088a07f50a2a07b20923071e07c008810804089f0722087c08dd07ed099906e7073008b2077b06a5095f092b07c108cc080e082b083d083b073807f00649072107f8098f08420ad2087f082f07ee06f909e607cb066e093706ee080407c6090f076f08020754090607b2083d074406e2066c07bf06a109af08720809083e06d7088107fa08dc07aa090f089107e80929089007c2087806d408b2076e0961078e084c050807d3092d08620b6506062a79,
  0x825084c06c40798078507860734068e0974072c097f0783088e096f0714081a06ff0782079d091a086807c50862073f09680751098c077d070a08b1097a0a2405f6092506ca078b08cb091808a908e8073b091908b0084807f308a10678096409a5076a0990080d069408400912095a05ba095907130650087a080d06e30785085f0901082208bd076a06d2073008d6074f0846065d08cc084607fc07350872086608e6070907f0080509a509080942070d09e2096f07fb071307b509ef08c307540804085d06cf083f06840780076c0684094c07f40755089a0a1d079307330a4605ca070d09c7074605db090207d9072f0747069307c108f608e2098c083707740874082d08f108b007c405c507b10808080307ce0728095708880719079207ae08e106a006b5067a087605cb07bd072f072508bc085809dc0858082707bd071e0886088b06ca07ba0890085805b308bf07790855090906b806c90861094c2a40,
  0x8cd074d066e07ba083308c708a90899073b092108fa08b809dc07b60840071d08ca07890928086d072407e7086f088d06ba08b406920a5a08a1079107b0070f081c07af06760796098808bc07a90670069c082308540776085c06a807a50784077a06580863078d08ba06ae0829071d086b07ba06d7072907f207dc094809fd07d507a80765079f0728091d084707a306fd078306cb07d908c0091a071908fe08f50980077f07dd0753086a072d07cc07ba082c078007bc083909a7087a085c07a007450968084f07720904070e08e6065c077f07a607b908a008c8074208bc094109c60817082e07440580069808c20859082208d606c7079a07c30689077006f307270681074408020741088e08ba089706f9060e0799075906ae0710062607690946098207e8084b061608b4069507770917065e06bd08120715081507bb078b066e0816074d071c076b0802095107d4091c0968082d07f1068206de2a81,
  0x9a80a1c08ec095505d8077f09f80786074a08ba081b089308ff07b90917097c08ad07f20a55081a068c07b6084408a30641077306fa08a507770752078a0975092b0a1207e7083407ff076208e10810095d071606f006f107f808030860084208180663072b06ed070f07ac08a1082308f008d2095f08e006710807097d061c06cb070607db076a081f06260801078b06f009ae083707e5082a082f0832085e083208cb0695071106bf0782068c06bc097308fe07fc082a088e0797073d078e0835072d067c0711073a08e20789081f08810887086f08ec084b082908060a69088d08630783092f089b0828060507af084607f208ab080007e0087a07a307e8084508ee08d1065d066308dc0a2506d207bd079206e4077408d9072e06f00888089007a2098708f907bb081006cf0821083509f907b0079907b80720078c09970786077506400839078f0933092807dc071906d007fe0852076409a32b0a,
  0x7090902076507ed075808cc097d079005d6068008d006e3094a088006fb08a60937055a083506e007db09be0514054e077b0a2408c7067308b40777077d07a608f9089d07d609390866072a08d2087a069509d6073006c107e006f707f107950a5407cb076d0803088b06b707b208d007d309f00705053908e70713066208730808094d075a0937080508cd07650943080d08740a05070708aa08ff0856077a085d07ec0a1c05ba0764074d0864066708110a11078308af087d09360621069f087906bd0852096f074a06eb0848080b07df08c2092d085508ed082b075b07c508e0087e07040836074a0792086b087c07c707d607680856081d063a086e07b306cf08280744092f06b807070734062f079f0861075908f307c308a607b508cb06dd097205bf08e807c40955082109a4095f0732073608c908b008b108ae07e3099b06bc07a007aa08840853070c072d08a40849081f0888062829b7,
  0x601092d07570755071a073306dc06e007a5085404d208100836082707b2081508be067507a809a0074c09180696073007a807e409a7072408f30753085f0915086d08bb08df06900a31095708a5069b07cf07a1076b070a057b0853095b0747083e097605ba06ec07e908090725073106ca06cc071107e709790739077e07d5078206d408470775071a094007810857064906b60845082d068b093707cb0669083706ec079d083106f406ab095107f8071c07020807094108570773067a072c06e608c106950b1908b606f509ce079e07e007b6090a091b07ce07bd09c00994096c082a082a076b078e069d076e084807f9093608d9080a08d8072f077b07c0081c08b6074f078d07c408d0090c08a50887083d0704078106fe085508510874079808c1098e07f00739083808e4089b06cf088207de078108fd07ba091c08fc06e609410725065a091b08990941089e07ef07a008d006d22a98,
  0x8b2078a07f5070c06ab09c3067607450877099d083f09370887068b06870a5407b505cb07490890074e06ee0a4d079d08c0086307b907c7093d0811092407f1085b085d07c909010801090f08d607fa08460788083d074808ac082708e5081c07f0097a07d30983073509e9078306490833073208b50782098d06bb081e076a069e0686076607be068407ed088609530a07068b09b0098308f3078a095d089308310a970814093e088d08b0091906e6083e079108670613085905fb082908e607df072f07580971094907b1064c07de091307c107a8070708c8080d085707f106d007150875089b07a5080807c8080d07f1090b082f075408fd086809a806ce091e077f087606a407b507bc084f07ce074f079508a409b508a1093306a1077c09cc08210993086307e50843095f05fe076f0871088006a0085808bb0670077a0957068207c00734077808d307e3097408da0956080c2ab1,
  0x8b907d5092d08e9073308f607d308a7087506b806a5079707700861080507e707b908990703072d09a508f1073c086906b008ba071205c00948090907fa09b706ec066c076c08d40730070d0592083008f2086708a2076206ff077806be0a13085b0855099e0858072a07b10722088a05da08ce072c07ee087d0728086c0762070e091708300865074b080a08d706fa08b9076d06d507ac08470792082a0900062807a507fa0887083407d7069107b50aa5086a085f07dc08ae076b077a075007b006a10869079a08cd0808076107310882075a07c4082d084e09de07d608bc081d05e508d7096a081d071e07fe083b08c207bb07ba0715092c0811085509b808dd078f0892087207670871073206e7082107100789078c089a079507f508bf0863069208c006c1083e0705069107f8086907e108ef0804096207ea085a088a07c4087c077a09f2099f07f607f407b506e808042af9,
  0x8f408b6087b09630605080e0806070d07ec0766075d0717069706f9080d08c6095109650839089a081b073e073f071207be087b076e0537081c085a07d3075207ae08990721085607e408e1092308de089a056d079b092c06e60825068e07c1066608a208a40889085107f30825062707da0a5607b206b307dd064c065408d8095808cb0876061b09df07ac08810992078e08f2082708790850091706e407b4077e07b207e1074608a607eb0912084307d907b4072308640749078d08590717061308ae07b8063a08f508b90739072706e20868092d07da072a07070835090b06390879079c094f0804077807d807a70922070a07db08a108790852087406ed08d1084209110842092b06d6071407f408b807a4082f069f06db074f07bd08b506fe077307260909077107ad07c0066908c40884068d089d098a089806590706097b0862084c07dd07bc086a08c7074d07962b5b,
  0x8dd08cf07fb08950829078708e708a3077907590841077f07c6083b089a0838079508da08a4075f07da0856092e083a092509c10709067c074406cf0815083207050892082a07130964074208ed06f607b3086e074607c607df07b8082e083008400735084506ac07890512080d0754082907c207d108ce06c4087f08a407cd0698083809a8079809ff088108ab06b3075508040746069c082606c407d709d006cf062807bb08ec06c607b2081d090307cc0808081507da07f7081207d306de07b209b1092c075f06f2084508a00947087207fe07cb083d072c0973094307d50894081609e3081508a9089b082a087c097b089c078809c109b505a6071508cf06ca0981074c079909ca088c09ef0881086e0575090e070d093307de091d084f06ca080d08820783080b0687078107d807de078306b7077e08b8050b082a06fc08f907a4075c07a508d00922084007222b3f,
  0x82f070a078008760778062208ae071508c9075706b407ac0967098e08cc06ae07d808e907d8062e0724092605b109a6099906cb06aa08ac091407bb085807e1067d080b074a07a6077907c2072308a407f0076d080d07390789085206050913086e0827084506d907c2090b0a330714074e099e09b40775065007a406b9060608a3094806f20777067908b2069d08dc07d209a30817083a0993075a06f70795083b061f074807500927084106ea073f068508ae08c40803073c07b806a2092b07cf078107e308de0792074707cc0663078e079a0767064106ca080f08fa071708e1081008b808c0095a080b08af079d07b308ca088408cc08b5072706ba08fa0859084207660a39076b05fb0860096907030665071e080c08f408d3089f074f060d079a066908b9097d076c083609610745075907a207aa0852091907f40764089f0931074708bb067c0840066b2acd,
  0x6be07a5080308cb08d808d1065907c507ae076407ce078d0677091309c405cb072008b506cf0610081c079107c20879094f07c10819091b08510869091b08c407b508f207ab08fb0980089906ea0807071a07d606a908460872070d082908a708c907cf08ec088e0893075b08f806b707f50730085606b3096208c008a00844074608c0077b093807f0079609a607db092d07bb07ae06ae084906ea09360718056c078109a10831073f083909a306d2084a087908590865059b089b074307ac086f0960085a07dc082806b006bd0709083c0796082608ec08a1093509190679083f081d07f5072a06b10768085a0998079e058c06ed07f307b30818096a076f077d071d07f0082508f608670961086c087807cf06c80786076009ad07f6078309fa06fd05cc075a073a07c807e1090d06df081605a607130831085b066b073809bd0781089d06e9081b07422ac6,
  0x983076f084608190b91081007e90663093906c5077907b4078305e30822078308fa0a120915069608d307c3070d095608df084807cb07e9077507960878065f0958083b0894078c068d091807f20684089c07bb081c079307f308e7079b06bb07a0079e06c0087607e90a33087f074305dc0759077408d2087d09160740090f07ea0658061b06c6082d08580af30857083e08ad09060694085307b40820079a07c0077c0884079806c90830090206ad08f90801081407fd08c408a3085d076f09180a0b0a6908050848068f07ad07a1080e089307dd08d608f60893064c0768078209a6083807ee078705ec07be0946077905a8091d0599076509290695072d065e09030737082008af08e308100788084308fc083b058b06ad070f07dd0717074a078f05f4063807f508c708d0086d078508620845082a08bf08b9091408510857076c0967090508d82b5a,
  0x74908800740074b087b069f084208110781080d088e089106fb07de083208d206e506fa08c1089606aa07fb07730a30076707be06be09af094b07fb096107d408ef082c08d907ac0758076d0711075f06360862068e086e08ee0897083308e408c006a50817085d07b5074f078607420774083908c405a10666091e07090739081208830909075408a00795087408330824088109e4087b08e508ec06da07f609620691074804b109a408b808b108b5074c09c706e0075e06fe063d06b70786092d0710072c06a909660770080107a908b407ce095007e7077607ef06fa0803081c06fa07200823075f081f073e0866092e0818093307ea08cc099307dd099a07c9087b07ce09230885076206e4097f086f06900869094e0737065f08ee0874071907d008f00867095e075809700820083a06bf0699067507ff075807fc07c806b4078a08a608252b03,
  0x69f0a42074b054c09280804077b095208140a01073e09e707a108f6084106da080c09e6083406f6079f08ee07b907f10a3e08550b1808b206030691083807eb07d709c40861080708df0841096807ff08d207c005c50963091c073a09bd07830aa906ce086b07dc0695089d066a07f70883083207b308a208f908430830093e081c0866094707ae0874061306a907cd088706ed08f307d008ca085407b6083c085709ea082e094505f5077608010672070e070908fd07ad06cb070307f40850089406d3075707f4063e077407c50852078e08410876093408b806e20743081e08b6067506de077307ec09b7077909610625075b076408e207ca090708bd074d097b071405ff07d0087b06f408410793091d08b0087d08c1071a074a072b0a0a097d07ae079e089c070f06d3074307eb079a0827084c073f073008130853072f0917080f076c2a7e,
  0x77a091408d906e2079205ad06d90835087808aa07be069b093608d506a9070808cb06940a3608fc06e6074e089c06cb076906a909cc085c0959089c0728082c081f092a08da06cc07f50895066b088f07ac0864076f072107ef087f09160948073c070b08ef061908670759079308ca093e093a07f508c405d206f007dd06d50a1707a1079c064e083a08bc06f607f80a0707fe05f006630842093d098808be094e0776078c08c8061905e3078806900905086f078b074508780830067906b708e207fc07fb091108a105b908e706e10814082107ca0769074a0819099a06dd08c807d40689085b07c1081e0642085606a4087c065b094f094307bf06d409e70809083c08a308630773084e0a1f0758079407b3091808be06f109bb0af707e1088e0711084407da07e907e80797067e0859094407c108d20953093a08cc084706c3082f2a37,
  0x9640838077708f30878094b0985097b099108680834075907a807dd089d073407980875084908340836083007ad06b006900b2f08a609ce089506b1086207530891070e0817070f0932088707ba08e5064708b50854076406ad05d207f706ff07050805077308bb07d307810a350841086506ca08d907a10841081506ba0855071f0740095208e708f607c20839075e06eb06df08eb0958074d082d073c078f05940a1307df08d20735080908c208e6088a0a0205fc083c076f07f50837082107f107ae08cb072a08d60775079107d407fe08e80777073c07360911085c08ff089c073f08fe096c0998085e077f08c30b050874092b05ee0679086409d407e4072d0841076307c1070f08fd0835085d075c07a207050785081507bf05af073908ac068409b307de091c09c707eb09f1091d087b083b068c06d5092b0738099809422ac4,
  0x780055f088f089a077007f80861076b08760837080d06d30837087d061e073308ad083e07a707e6072507a808a5086908e905d2076d095e07e3076e07b507ae07c9064c09350882089705e807b1075b095a07d8095c0874069608f3073f07e606e309d207a1082b098606fc064907ff0890081606d60852077d08c809eb06b1080006d906d60794070007b806ec094f073207fe08cb06d809530733090008ea079e095d087c07a6076608cb07330894087409c406ff08400ab207d7080209c90989077707ae076708570747080007dd07f506b806d006ce07660943076d075e087a072f08c5070008b008bb0709062f072e083b082e096706f707a806e80981085d07c3083a07da08e307f007e907c907df07660671095d085e08510a6e079f082d07c10862077f07f4095b090e056a095409710848075b070a08e7073e07f42a31,
  0x85b08ed076b09cd07d4086107ad07230680073b080b081206f708df08b506d90805077e068407fd07e008da0845065308dc076807f307510833090607bf08b90785086d0946079f086f06f8074608ee06d3089f07c2070b08b40817084a069a0991089b090707ae07bd091c08120793078d0723096b096c090808d60854097507c107ea07420628077906f2085f06b306e9080007cf079a074308090a650721085f07900931080808d608730683083506a008f9080507e0078307f306e609a007df08cf09450882083107c508cd06b607e9083c072006270768068005c805fc0766088509250894074a06bd0861073608ec0725075c089b0801085c096a076c077b082c0856082d0872068c08f007bf09250681066a0647078908b1073b0a0509560753075c08b40801094307b5063f077a082506ce082d0719084007c22ab7,
  0x90706e8085707f907a70926074808d80907084308df070707df090a078b0697084d07ca079b073e08b8089c088c08bc07db05e9078a08a40a4109de084007ad0733070807b708e0083606d807b0089b07b30755080d0aca08210782071a08b305e909020983086d0833087b077e076308720904072d07dc07cd08c007df08d507f508d108910865098f080a073906ea092b07060923081c097207fd0826078a05d706b608e5078a09880888091d085107e307d407ab06b907ca079f0a48074106c2068d07db069508b107cc05d306f2074a081e07b707a907d0084b08ce07a7090707310908088b07bc082d080607e007b508f408d307dc06cb09f3093c08c0069b0884095806db08a0087c079c070c074807310854081c06c907210766083308cc0759094706ea080d089609fc078c08db07000551076f068308d52b1e,
  0x7f9090e072e085e0815085b09770857060707d6074d08fe078e086408c5077a091b08bf088a07ee083d07e909a909b90736089508db0926070208440893074e076b093608750830090607fa0ad0077908e7077605af08e5079807a507650830095e06e307e2070c083006eb057b063507b40623092b09d106e1089e078d082e0825080208a2075407af07e208d808970627081806e4073d083a0717076108b90906080005e907750883083f07cc093b05f1075a08af089e09060873075b07b006b207b706ab07fc07b707dc085f09e207b4077b0716087407f2080e07c208bd07e708f3077a08c40826097808940769071707d009aa08f7094207f1075c08c5077008a60689060008a708320a26088a099508d3084007ca07db071e08a6086007f30a0708a3076b08a7045107cf08f007c0088b072907e808972adf,
  0x7f109550885079708d3086a088608c90752076f08bd07da07df07d70802070c080a07c4077d07cb090706f80922079a082a08790810077e080c07e80890086809af0756082106b608eb08d60685078e088e07fe078708ed077408e609890858091d08d5078a07f1099f09370742088e086206b50865076c084e0823070507e9077807120911088809fd071c080507a0083b05ad0828099c072307b607b40888084f085708c406ce09b8091b098d0801080206d9078508e20800092b0990091c09140926087d094208e3082306a108580643089708220813075e078d07cc07c9085a08340974080607860a52080808080a71065307ee0806072f072e08bc075707e3086608c108b9081d0918074f0698081c073a0651090b081d06be0788082108b405c4080d08f308c108fa085107c509c00725079709042abf,
  0x73107b50841088909030740082005ae0956083d07e5093609bc0831077d06e808a6077207a309250786088307c509650671068a06ae08a0077e07fb077b092608ea083e07be07e0070306c30756079608ba077106c607e509dd0811069b07060769085b069b07360987072b069908690631058f083209fc084209270997075f070e07e2079b07b507790825081907480831077d08c60852095808d7065f08e008d807ee065a063a062907cc0a1606cc073c091b077a081e0865089105dc0710079b0905072c062d08e208bc07f108320962093b071108a407030846080a08b7070807fd07db0769090f083a07ca0822092307a2080a072707e807bc085509ab085908ef097707cd077c0868061c07d2089708520a0e089907c1078e07bb0888089908e7078e06ea083f06ee080a092c075e08b506ef2abc,
  0x786087f08ad078b08bb09ea08460939089b091008cc07d0077807aa06e706b606fe073708b407fc07cc085e07d4081e07db089a094008f208df08f106d3084b08b708bc077a08440938083606bb077f05ff077e070509f4080a071708a8082a065a09b8088007f008a6075907e00609075c084f066907820755085809210943081c08e906cf080008250876075a0845068f07e009330643099407f5071c0940089f078a06b706ad093107b507b908a708950739098c071706b307c00866078d0666064c08f907e2086a07bb079b06d908a0088408020757067d0859089707b507d7096e09e8092f09340934063e0936087a079a0a63081e08f5092a0721078906c209570756089a091a06ed084e07dd07de05f3073e06ab05bc078d090e08230a2506e706eb06cb094008c8084c09750973090f2a64,
  0x8c70840081a07ed0a2f08840940089107e70551085f069606eb08ee067707590a0706e4076309a308640982070d095d082f0959083e090107af07b20a44068707fe09da076605360817071209b6073f07ac06c20a6308cd071507f90877088c08e3098b06f80818092006c1098c085f08c70908081f095f0899085f0865076b07c707a1077908100758083c06ee08bb06a007fd08fb0907069607e7084f069e077c086407a708bf09fb0971098b096007d5086707500801084c069608a3086607a1062f08170917089507e7070406d8083c09070a44060108610899091a079d08b90904068b08f709680772084e07b4085108a008b30813079a079507cb086c06cd085e0713079f06fc0822077507a3080e07f208670907077408e4077d089a076b074706e50934073e08340717079207db2a97,
  0x8e008bd08980941085105b107f9086107a1071c0660087f06df081008e008ae06ad0802079b0654083b088f071c07c1098c08d308b30847090f078f0905085506a20883086207d00793072d066b077f07fb06ee07c007850891084f06f706b907d805e607a9085b087008b107180702072f063e0a530a1507f608fe0a1d071508f708bc0650076807e9086b07d408ed09260897081b083808e407f408fb05d006510876083e07e8090c0988094606ab06f307f40ad8076508d2090506e9091409f707a809550a350910085a06b307230b2b08a609180877087e092a0727087c082a080f070108e3091906b3079107c906220728070e09cd094f086007310906072a077e0817088a07d90800088d06b20866072f076c08a50764077d084c087f08a9091d08fd07a607bd08d9063507372adc,
  0x86a0840068d068509fc0719083a08d0070e07bb07ee0712082b088e06d5085f08f0072807d3073505d2084c084907fd08d1074706e907ed07da087d06840751073807e906d20a3907f707d607ab08a50855089e0626089a0821080d081b0717083208e307a50897083a073a076e068c08740a100667095d08dd09e007e0077908f0062807590886069707cf08510988096c08b1082707e2089a090b065f0814083708f108ea079a06fb07fa073a077a071c082707c1071708a107b708960a4b0767063e0908069507a6089c06410813088b0776079106b5074107d9069707260863087a05f106fa07fc070808d5074908610927079b095307c007b00770095009fa082707fb080509b506d608d20895066b06cc083a07d0073e0758094c058c087408460830077307dd071507232a26,
  0x63a06a1088107930875091c08a6081d0930076b07730901077d089f086707d6087f083307cb069007310b03059a04e509cc087e089f086f074c06b506660a3d07950a1b0826082206a8070f06070942093808aa07c6060b085708d00923088a093e063c06e50735079406d806fe09a70920084607bf0aaa08de07a308d907e006a90865073b07cd09cf087a082b084207a907e207940815083f07ee08a3091107b1076e080607d5084b085a062e0650070309fc08c8060d07a3077809350796073b0809065e08e706d607c8091c0742094208f7087f079e084a076a06f4077708e907e408d106b0091b066d0814080e065e07fc06c1075607e906ce07f209cf08d7077b076a0819066907ad0970096506d9065306f70675075b06e905c00893070707620713065506cb06212a77,
  0x7fb08a60754082d082106cc068e07ad0902094408b009fa09560a83079d079b06a208ac0781067a078109e3098c07d7090a06bb06b107ab087a09b6074a0811071706ea06dc08f208b709a5096c06bf087506dd06d706f006ef085a070d089a080c061a087006fe088505b604d609b807ec083b06cc0913082e08850976082807e80874092a09af090808a00748079408a1070e0631083c098f082c0741087d08210794070d07c10782076e06da084707cb061b07cb072907f608560607078a07300790089906d0079208d808d9088106d7080908be07c2077a0950084007020a17096608b906a507d0088306b906b70712083e083b089c08ea095b089907e9080d0846072206ca0820092b08a6084509f8088309d506d9095b079d085407800675095e075c098c066729f0,
  0x82a094307e006f308210918076d08d807cf09a6068708170918092d071408cd0741089708930816075907660824082e092f076a0802066b079c083809d507d0077508dc097a076408cb081e09ee06dd081706fe07e706cd057d087908c307d3092b08f30763070d07b508740720070a08990691079006f607b908c909bb084206ae076a07dc07fd08a007500874098807a809f007a00818074306d00841092308520870076508b406f90810084d05ed07c0084f086109d309a507ae0855078d075b089c05fc072c08cb065508f9088c08a908fc08fd095c085e069707c807d9099e08500828085f060a06c6061408c107e206e60963070b085c086a09860734071407ce0a65081c094b089d08d9073808e808ac07c607e308b1092a0887098c079c07f607aa09132ab9,
  0x7f40684096907f00946084805f3060e0793085a096e083507eb071f0798086f071a07e408c307e008e209d307ad077507520798085c07f8086407f9088a0a2d06b60811094b089808c10656078508a606f109de06b008930a0f0830064b080f0790082f09ae072e0743077c085207bb065f076e082907b00608089509d207d2065a0947072f095508a40992098a0786096207db0716084a07c8080407ae080607e807b7086608b107a6091807a9073307c9098709f60790093f081d083e089007e2092d086006f6083f06e708c7073b0b9807a806cc076b088b09100875082f07ee06fa079c07120806087408f5082b07a9077b0798059406ea0856087c08ce07de088006d808f5074c083508af090c06b2069e07f30773061906e9077b06f40964089908182abd,
  0x689069508be084b0807095405ec059e0818088207f606960905089606b807a6077d08c406f9090f06fb08150831088609e708160893064507a209240754083507ff06c6067c09e8089d09a2080c064909f8058a05fd07d9090d087b07ef086008cf076108660787075709e508270885078f086a06eb06a1083407c60a5c08de08910a140809092708c106d8082909950856084b080d0666082006fd071608f8074007f908030750098106f707dd08ec0723096e082e0822062708bc07cd0994089708f0082b075406c407c708bb0771087e07df092d071b082d086905dc075f08990aaa082d0844070807c807b3078a087404fa064506fa064207bd085b08c2070906f008b608b80949077a0647098e0582077d087807ad0813084c093a07f0073b075629e1,
  0x61b08730921070907080af1084d08e10991081e0859083507a208c108a107e806d60a2a05ac070808c006fb0814071508ad08820917073a0881086908a3071609f008530611072b074708b607570663089a05e1093505b609080677074f074a0864074b075f06d2062a0b120adb077407ab06b6084808c807ef0849072c075406f7090008aa097306fd07c807e608fc07740a2a08b20964099406e1070107c10745076f05fd0755083407da0845081608f9092d08ae089e07f90942081308ee08ab0848074806d8097f073007c606a007bc088d0892074b07b407be080d070208b4096e09d508b106e0085a07eb08ce0865059e0829071a08c9096806e607dd0968074f094a0800079b0964080b080f07be080806f3078a0879095d0902081e08052a7c,
  0x6b7082e07cf07a0078908b1078108540968082807a8071f070609140759086a08ac0916072e081f0750079806ba08be0816077107b006a8071608e008e007b409040763095d06e40608078106f1055e0777072d07ae077c06a4095e078808850aa1064d0702078d07ba06ca086608e006840a9009ab0813087507cf075a06b408a4086707ea07a2069107a207d6082e0770075908030825099d06ca068608bb087406db06e5072a09c408e606fe086207f2071a069f0742082907f505ab05ff07a606db081706c70826071c098508d20691084508a7082c0746074b07930931081c093f07a3073b091707a907f10864077f076d08d309230850073a071f07dc08000910083607ee07c1087408830774085e082e098308d308ff06a808df07792a67,
  0x88a0676084c099c092d09300885096d084f08f1084e097307c507a1078f084f077f078f07bc06c906ac084106b408b905bd08cf0839095e07ba06c2075e073107bd082f091907a007940966073e0806065f09ca0804087708210849084107bd06cb0806071f080e06ec0945071707540849083a06b2081707ef0887078806da094807b40866084707b7097d093d073008f10856060007440913082706d508010757079e077e083b070906e10835092008200688080d067807bc084c06d408dc086207b508d006e107080811076a078407ed08f2064f0717073509ab0676076c07db098908700517085d09a1085606a108ca08fc095607b006fc0676074e07ba08930822069e06d6084606e3077106db0721063c0765087307e6080d07f82aa4,
  0x989076b068707fc095509bc08d108ca0847070d08a9082009a9069d0772082408860805076a0790098b0859081705fe080c095207db074a063c0646084c07d208d8095a08fb07bd07cd066c076d0b2209260943085d080e08b507420ad607b207a3075607ca08f106be083a08f10a1308b308bf0872083009de0627081f07e106250605088308fb0943086a07120714076707be07a009580780081b0777058d066008a7074509f207650975071109f206f1086d067f0819073d06ba087f07cf06b20799085809e0081209b506a507dc08c0083e0752087e088307ed065d089308d008260788079808d305de09da09a20a410859060d05ca078408f3097006a9089d082106be06c4084709f507f206cf075d0a560838065c090708aa2a3c,
  0x71507f3097907e0093a07e009110848078d09290944097208de089009f00776087e081d064e07bd064808260965088707fd066d075f08ed08ad0872088a0865085d070f07cc08d107d3085706e706d10893068806a707ea079708b90837087406aa068807bb080607ac081a07ec0948087609e00896098f093208b007cd09e9079c06ec08b905ae079c07ad087d0787076b087607e308d5095208200723092a07e507c00821079f082c079e06d2076607dc076206c60830075e0858082b07a6065e07a50823085307ce0969070006cc077b084006ef085906910975066e08a2073106bc07a707fc07b10905076a07f0099808a309f8063e087d08be0770080208440933057207fd082208d207780895098e078e08340729078e2ad2,
  0x8cc090107a3097309830831084a070e07f9096a081406e908e10659096408a609f6081008da0a3b088407dc080908d606fc087e080a0aba09000926084007f1099209fd07b706e109a508fb06b508d4081d08c8087307f5071407f60717083f07000882093f08af08c3065007e7071307ea0697063a06e306750839072608ce06de07f4080d0753075c06d306ef079d0825087b08c507d807d7080607e5079d07dc064707ea08d7098209370837096308aa05bb07d9088709810765088807bf074f089e08c0058007e90764081a077908d707d00841099f077b06fa05bf09e0061b07b107da076706d907d408ff0a60077307eb08c6085d072608cb080006d5074109d40793080506d0085e08cd0684048f0767083e09ab2a11,
  0x7f2087f085d0a2207b6083d0933083709af0856088b077908b107b3079d07a4077208c2074c072608e6076009d907a508ce085907ad05c70874076b0773097e087f0690088208d8080707c5082407340777085b0773079f077307bd08b2086f07db07f507900762083d08cd079509ba06f806e306b50942084a08b1072b07d106aa071106c8088608c408a40a0e076807c2077a077809a108ed08fd083807d407940872088607bc073e09220675072208b2094106fb07f308760840086f0854064f082e07460742094208a109f4070d06e907d208060891070707ef089f08ea084f0801088e079f0772060108ad073007e20799099906f7080808b6081d07c1099307d90881074a08c30851070b088108f90a20083f2a60,
  0x6a2081a068608bd07bd0864093a079c07f40872079d06be066a07a7083e062708030897091e07d9088008c208d5082c0733081a08df0789072508570686081307fd07a307e4068009af08f505ac096307210769093a06fc0641075b06e60764073b08db05f308e9082f0949099806fe074d063407bf084707f507ab0717059d071e07cf07e007e5082e08c30761084b07d1081406d8070f08ab08c30a23074c066b08ba06e90993095e087007cb085d076a08910915082807c207610957096c089a0748079f09e0078f06b407a906cc084008ab078208ab08ef0979095c06d4092e0834069a071506b708cf079d08e107ee08160746084a060b059809b4070506db0836074d07e0090d08a207e6089c0726074b2ad3,
  0x7490696071808dd093c08e7086708d708ed095c09520828065c06db075108c4084006dc07150800062708da07c3085e087f089e085b0a54090d08d2076206c1086b0a12070e07ab087807b308940785074106c607760731078608af08a90933074d060d08d608db08e707010807072508ba08a107fb084b0604072a071307d009a9098007a8076b089b079b06ce081707b807a4078f084408e2084007d5073d07ca06d6098905ec08ae09b50828082a084607f2091506d407e70874072d0776098e079807a207e40809073b072e058d07fd071d0568059d059b0893083c0641083707fa08cf06ad095408ec0868078a0a590881085c07d4084807a2074b089206f7085806d60a56077005420740089705622a72,
  0x81105aa06f909770935080006f9068808110799073c062d07ed0886072409e50738070906df0ac609e30870078206230939080007a80735060507930855072b07c90918085f088d09ed08a8067708060709076f08ee075e08950a5707ba093e089e08d906cb05fd07d2089108da06b00817086d0899081d08a10813083b08620871084e07f0093607e10811063007d30630070c08750708092b074a0970082207ef07fe070a082a083d079a077009a007a108ae0756084608df090a08090a5208d507ee0896075b0851077f08ee06d408cb07c807b7086005e70848074507f9084e083d0917064d087a04f40a5f0970086d07a8082d07ec06d6071404fb08cc06b105a4093c08060610082f07d507fa29ed,
  0xa320a7c085a0959078407df0809093308070809078c06590777078608ad08c5086b0a3008a5091d0a6209d2095e07d806eb07c107d7081c07d708ef08a2085c05db097009900630083306c6065807e20738086507960851074a09ba090408a406fc0898099808d707c007d10701087607b808a6093607c3079b08e307ca077a09540733084b08b0088b080007d906d508c907ad099c0925077f0895086d07fc0739089b08700a1505c608f807ba08d10880072b079d09bc095a08bb0701061006c909820728086e0850070a056307d706e1084c093207be08960879076707af06f608bf0782083108060770079208e107e406c70661093808e008810767061f07a60855083006c808d2098308a52a22,
  0x94b06110733072608580852098407f0082e07ad080b072b093d07b807b907d9088106c7077609b808450789096607cd0866078907eb071306ee092e07a508f307a9082708ea06d505f407c707fa0896084b08e008b2076f0851091e079f06ef074a09810957089d071708e70940098206d707d8085e06f4080c068808cb071909390973074307e706670757081f091b087807be07b608b707b30928068a089f085c07a607af08ec090d0929071b09a5072f07ba07b3081508220999086407370826085c0714089808210682078c069607ea080c064a09150a1508e305d8078e0902069e087a07e907a90737066d0755089a080d072b08e2083e0758082f085e081407d7075b0978080a07642a50,
  0x874078b086e05ab077a0866079c066c084b08a606fb08480838098006d7088907c20620087207a506b509ac064e0659086d094208330a1a081d085f05a506dc065d088107b6096306f407df0abf07ce091808a30721069f095c054507c7097609a6083207be053c092307f706d709210762093108a6072008ca08560870083409dd09a0085808800631082906d30822076007e507b406d1089006de07940633092e09be0a85083c089c0539068f07b0077d0895084c0640077d072f07dd081607be077b0935071b07860791087a0851053307f107860733057a071b06b407c90760064506da08e9081407f506d909b1073e082e083b08a409b807ed07e0060b0669087f087a09ab071e29c3,
  0x77b077c06cb083107b006e307b906e90712082008630992090507f808e307b708b908b006f8088207b7093606ec054f089107e1092908b608020724077108290858087509e006f5087407c8070407a9096b07de085204a50774086d07e2081c068e093807ba059806cf090908ab0905092e08b4076f0809074708e908700708070a0741065408a40852074c074406e2066807e4080307ad075108fa092a067c0945082e066507fa07700815081e080d088f0803088007f008330917078108ba086a072007d907c60640066f0957089b0861086f07e307f506b508c2076109ba07cb07ff0740061e0871099b08870825082e09f007270633088408fa0774089407d1070e075e07d72aac,
  0x7f4083f076507b7075606e909ef081209a1085c0710091a080d06f70807066b092f09d0079508f3080306d307df08f207450755074c07a806ae08ea082f06b6094b08c8086c0a410897096509dd094b07d3067e0794084e061908b9082c078506b809050794096c08740725064a0759090208b908b408cb06c60973088406fb067f07e5083108dc08420767078c0606081405fd097a06b408a00a7808980a0006da09b506d60a0c079a087806ca06fc0777072c06fc067207ed07f806a607d9073f08da06d108c5073308d707c7093d08ff0776089f08d607d7072e074f08ba075308c508ab0541097d085207f606a506dd0755097f085d08a70804081006970921077307eb2aa6,
  0x6fb07b4077c068f0a79077b097b08b8078d08d507a3085a088c07b608310838087607b2063607a5070508f407ab079c07b9085f0836096608a107df07dd07de072b0785089a086c0775088b0742086307f1089807360853069e07e008a4091f0797060208ab08aa0918085206a007cf07c6099707ca07200601069d057b0a91079d085508570701084a07d309740807082b070c0688081006ba0956076208450890057f06d9075a093d0a900698089b0807065d0783080706fc08db06e607030801069808fd08f5056308ce077d07d7082f085807dc084108f909d2084a08ec075306280704064f09ad09b9098a068c07f70a430898092f08d707710823093e087408dd2a8a,
  0x7e207890936097d05b508770797070d06e505eb0855075308fb088b083c07b0090208b5076007c1089407ed078507d409cb0815084a060307bb075d06ac0782085d078a07da0a1a06ad078908620842085706c6096207ed070608dc070b071c076908a806920a2607dd0a1c07fe0811077d08bf08d308ae0975067d094209f7077108dd08a0098109c00906087a082407cf06e4066e068e09070755098f08640723092d08490a2407220967086f09f0082e0916076107a2080f0905072b096f08930939079d08340785096a089a08b0081607560834070a09fd07d807ac07f309480a4709f407880772087408e507020789085d0691068505d008b8065707e709352ab5,
  0x83807c6098307d108b207c7085a075c080e07f2086f063b06700728098106fa07b8080c089b0704078709a5085c0760079e08c6090d09240829092e091b06a9085e078106b106d407ea06ee0825078e078a0689071b07f507d7078006e7084a092208720838085309ad0689089d0752090007fa074e072f0662097f08a5094606db07bc08d70667092708b5073c06bc07e9070507fa05b9068b07b7088008b6070a06a908b106d50a3906f80912088c0711084a0851089c099c09d907d407a8092208be0809084a081a086d077d07a908c309bc081d08b807bf087208640604093408f60852085a06f00721079a08a609b206c0086408d2076007a807a2086c2ae7,
  0x85f0711073709a0073a097e0921093a06d7089b099a07f808b4055e083e09100801093d079b088208fe07c40835070806b208e3061606dc07e407db08b8066308f0054206c1074709e40994084d0a1508de071b07de08db067d064d092007aa07c108c8089708fb07d709e7089d06c906b507370931071b089008de06c4073d084808570836094c082c07ee0832082d0773070e076e0718080208610949093608090a5c093c0ab2079d09b509db0708083a076706f308fb07910728089a06e2075b093b079e0697091f07740730083f060907dc08d30842080e074f093809ab08a4094e092b088406ad07c7077909a1054c07d1086307cd0799080608592992,
  0x79d069a08d30805076604a6083c08e707f6064107a3075108ca079b0724090408230a6008ae08a007a508d70848096f079e086f06360821089d0693093807100757082408860619066a087608fd060c080b06aa0805086309a7097c07a109580698069008b3069006ec07440819064907b90b0407f7096a0810079707ad07c208b407f5078f088f06db08f706ae083c05a607a607e8081c0992080806cc07830745085806fb092507f3085106cb0945094e07f806c507d3073508c3077109b80ab40842058809b6086706190a0506f20718073d086107e106ac07ec0722096c0790088c09ee066707df0641095c0811074e06fd085f07de0a51069a29d4,
  0x7cb06fd06cd077d082808e2099007450727087307f30682072d0778089406d40761078a080d09eb080108c40802090f056f096806aa08ec0757089c071304e40825070e07f806a107520a47070f07ab08910804080109a707c60920082506be09400795082d071407f40809071d073c08c8076b07e208df08ce0744055b06f006f607490951085c0800085e0685096307790747065b088a08610743089c092e061d084d07e607b30818097e0816071408670754077807ba0aa507eb073408f109370aa1087f090e0794091c0746070e076a095608a208b008c50917073d05b7077008dd08cc07b40561094408480611075a09e0073709a609422a05,
  0x8f906830a1208010732099107c8078208f4087c0984062d07f4075a0711076308a5091d06a30650087c098e07e808f60804081b07b808a10766082007770836075a07ae078b0742089f07d8072b0919075207f0084f08d407d008040813078207ee094b079609d50815093d092e09eb06c4087c072708020718087e0710092f06040800079d0979085e086b068f079a0964084d082a087c095908260894083d077606e408bc099f07a606eb088c08f406b307ed072308900968098e0a41092a065e07a208d806c9084506a40797091007fa0613092808a507ec07b6080c07e607a2077708a706e0070108e7074c077e08b007d507b606962a7a,
  0x824072a080b0a0509dd091508af07e708e705580a4a0a3508be088005be071d085007e3093405d30950071007eb08f2063c0800090a07dc08840669084a0861092506b007a4079408b6092d081f09ca08c7081f073c06980802075e067908eb056907aa06e9082e05ae0948091c090307b50a91097e088c07f2078007fa0872086907cd06e108ee073e0929099f07fb07310868093f08790877089a06a3077205e0092208aa07ab073507fa09b60909091e079f06e3084c07fc077d08980878071d08bc079f06800a0b04fe07db078c078d091f06fb073508ca0917081607ae074f0983090a079606f106e4076a08920abb07a909b52978,
  0x8b307c707bc0772078f069a074406e00736065c073808f2084707fb0803069c08e70822081407e807a309ad0a5306b408ad065c08ad066806a2071706a80815056207d008d40896088c06bc08e40954081d07d6085407e109e0080c08ce06c9086104dd08bd074306d908ac08e508f806f4094208e207c70832072b0a6d07fb08850ab40923092f06b8078a06ba09ff07bb070f087907ae064d08e7085105f7083a089b080a09c90792087708a207d0061b083907fb088a07ea089b092a074408570ab008c1079806c206ea08c0086607c00815090808170904082d06170841060b0693075a088a075306f9092206d3064b083f2a23,
  0x7fb098c09d808ac08c708cc06390661072b062e08050747085807ed07f2087c077508e3088607bb081705b4084607ae082d087107c907bd076907be0a450827071e07e40753074f07c10828080b04e3081a06c907ef080308d708e60865080808ae07d607da06a1077308f7074107f40781061e09aa078b07c308f9089707cf087f0819073e091a067705c408e909a206cd082008860772083807fc074f0890068708600743088907b30821080c06a3081d07b0082108ef08e208040753085a0915098408bf07d8085106d207cb090d07db065408f80773088d077407d5096407b50a5d09b8098e081a0636079107ef06442a2b,
  0x811085308c80790058e07e50852086e0779087a068707dc08c80820075b09400756080f07ad09e906a40806074a07a3089608c707e6087008e20919076d07a705e208a6096d08b10742084f083708f80905082f07ca092207b008cf08c706840852064109e006c008fd0705054c08160898080707f60a3f07a408a5099a0711086308f5061107e506f908bc0597095709d608ce089a06010747084b071307aa09b007f707e009e807ed090408c7065c07f1073b0a1d06cd08ad07ac080c05a6090a094707a209e9065f05a8084008a1082607d907b30869086f075e08ef096807d3097006b405d6083507ed0804070029c6,
  0x748068c0802085307b2074b074308330746068c084307c108aa070908d0073f0755088a062d07f7063e0896085e0a110845071808780854091207ca0657084407f40783091c088e06d5087d08cf071908b6070408830847083909a5070b0934065c07cb0697097a0884084907ef081b09dc07c1076a08b606ea07d908b60762088b095908380583084206ee0894080808da07ee088709010735096b088009cb072d078a08d507470a2c0832076c08bf059908c7097b04a909210934080009da08030a25090d07e2083507ac07d3078a0769091b07d2074707e7080107580615068c093308a0077a0855083f082a29fe,
  0x92407ef077c07d20669087a081c08d6076b0a28087d07d008a107fd08460809074705ba095e079606360753085308c4061009f0096c095609a808fc075308bc0a5c09df0641066b060308f407dc06d807c4067f0873069c07da07fb08f107b2096f087807b5078c0887063806fe087b08a806e5079508b10809095f0a07078308c607cf09c5072607f107ab074406fa0933078908db07d909cc087407ce08990666086708f70738080706a1087205e3094406d3089c06100a4506e206e805e407c607c606980b0f074508020803074507e70ae209fc09e8066707bd0861076d08df0a2706f40a6206a708522a2f,
  0x97508c8075b096e0835072e08c806d8097c066b07bd08ed075407db0890081409cb091b09e508a80879092e08b3070a0779081608d8063107b608620ab109000722074b083b0730085007b908740684070d06e70726069507d007ab07d3075209f806f207c30659082508cc0a4407d407be07d50687075c084a08d908e108bb0840070007c4093106a00800073c08ee0704088e068a0810073f0795084306180a9a08ad085e07a706b90686085f068506ae0b6d085c090708ed08eb0886086209df07fc08db07100814074c0860069507db06f505f4092f08bc06cc066806f30906075e08b509ba093b2971,
  0x67c06c1074707b8076a07bb086206fd06d507e509ab085e07fd077c08cf07750723064108a007bf0916077d0981071c072c07d9085e06d00912097e0786095609150914075e06fe07ef09a1092107fb085d09fd074f06da08af091f0724072b09c4077c07f30808088b095f067e086d090f060c07cf09a508e9078e07b2089b078808f5077f07e006c207860869081508dc0848076c099907e70632092f076506ed08ab0a510814086006210a76075f06b60751086f09de08a9089209a6094609770a58081a080508bf06c806fc082405ff0978093707b208cd0a2b07dc076208d009a6085708892adb,
  0x678061e074f063909140744080a0a2e07ae089107bf087d077d079907d505f607390749069c06d4079f087007ac076c075b05e2079a083107d1090706d30707097608c609ad08940a3308ca06c9090c083e08fe0725093707910a82081f07c8059a08cc07d708e208a206ad078d07eb081b085206ac091f0888088607960753060b06ea089308b10992087a0886071f07ae07b40943064a06f10a5e07b0079e088305df07a507f30904060c083a093a06d8057a082007a407e009de06bb09a807c607d6086b078f06a80814097f083607f407a307de088208ae08db075609c10790077a07a929e7,
  0x73908e30830069d080806c00770082908b909300844072f093507f90770089208e3095f092604af06a709cd081c09260785086b085508ec08920805061107bf087a08900730083009ca06aa079809af08a908d3079807ba07a0072c093707be0842072c085d092207660649073208550a4108cb08a208b4080206980764059f0899083a07ea071f083a0840067a0893096a07a10a4d0945078309b708ec076f08ed078e0858089f07ce073b08e6078d0722059d081407b008f7080a06380710081b05da08c307ad0770083a067609f607ac084008670c0b07e709f307ca082f06de07072a16,
  0x8a808d1084107c7091407ca07ac07d208c109ee06820abf0764067d06b80789091708d1073008fd079008ad0a1007c2097806ef07db07b50881064d073e086106d5074d08ef0869085a05b406600b25082c0b2108be09e908ef08ac07ac09a1091008d4095307b8093d0827085008f6061b08db071504f6072406b306e507fc06130949086d078908600691064608110712078009cd091706f80857073c068d08a907c60997080d09d5076307ff08c407ba094706490840071a06c908b3063d06ed0616084b07b30767096806b70820090405cc086a099b075808f30908087007ef29bd,
  0x7b908cc091a08b20916074d07180750072b071007c7082d086106c7081407d407c7078407a807420809095007720ad3083d0808090f0a15076a071405dd062f06a5076b074107f107e4070c07fd091008c6083f090b07c808b1079b075f084d066906ce06f20917099e079a071e070109bd0797084d076b05fc0892088f094e091e06bb09c805ea07a6083608b2078008d108420a02091a083a087a070f072206c5062c087207af08dd08870804075a08b307a106f008ad08e608260605092006ec090a08850887084d08bf0821084c08ec07c10970079f0684087205f4063d2a27,
  0x6df0872087e045f077a0810058d092907480792098f071307970988094b05db07040975078d071d09c707e2081007e0081a086e098e080c07dd099907cb06d00827079007780842076a06cd0866071906de06c408ad094d0933073807ed084508ce080407f4083d081b065f08e9089808f6083008ac0627077d0913091108a407240ac708b50625087d0809079f08e308810770076608360920089f091507f106b7078f0ad007d60717072308cf072206fc082109af077c0932090e08d70921099b095307fb09a7077508290511061a07ca07d306eb07a005760a0709972a39,
  0x81507cc076d08240b1c08e206d907b7061e05c2087708d20aa40629083107f807bf08d007fb06de06b008c9082706c7076608fd093708fd067f08c60657089607ea08790a0b084d07a5092f086708800875096306c9075f07ce07c1078606b00728079d08d4073007ae07e6072f096c089006da08830b75087e09e709a2085b098c05b108a106b5082307af085908a40673078d0902087f0710095f051d0a0207f4069d06b1061409400a2d085709b80702089905f508cf08f5091808c10b34085207ab07fc059107ff067b07cd089008f5086e08e006e9099f05e0294f,
  0x914093506c50805085a07b60866082708940736073107f3082605c4085d0a2b08f807530782080107ac05e5070706cd085807ec0776083a08a106cb0848079108f107c50a27073d07e7076609a108640805061407de08de0a6607ec086606860706088d08790777088c09020a740688067207ed092409a007e608250893080506dc07d908390872065906b2079608f0076a079307b708dd068207cd07f2083008300b4708bb09dd089308cc07ae0887059f0a4f0875088d0866084608c9082e0708089a0741063c082e07e4081b080606b30622074807a3086c2a00,
  0x6ac08c107bc07af077e077406fc089a06b70a47068507c20a3e083c0749080f0683092306a607f107a1079f07fc08d107d70844069309990903089206e4080b08aa08700618095c083106d8090f076608c0071f070409a10707071f085a085009210ab9077908a108cb05bb0780087f07db0a3a0884086f0724088c099f081f0942079607f107d008410960074c07ff07aa08cb08ff07520923083c080108de069b07ab07430832085505e907b707a0087b07e90881069508bd092908c20867077a067e06970795090707d0084507740811087508fe081d29e0,
  0x90105e007ee07e30921085e07a206f708550719070107ec07a7083506b6077f0786061e05f7098107f007e1071307f208f2082807b506d508da075208cc08eb066f089508a408c207420926097b073309ff080f0901077807580800087809fa057a0822080706a0074007a509ec081307ca073f07c20aae0877068407ff07ce0a0807b90716063708a4085b086c08810722086906f1080d076d066c06f209d8083d08d007e305180814097507160a6507de096008dd080c06b9077907e60a50089208fd079e0696086d07f8074305870627084b068b2971,
  0x7f6065207280941089109af08ed07e60934079707a208d908e706b009d207f7083a0828077a07e806d007c20788076b082b07c2081d08720704082607ed094d078b0976087b0622070e08df07e7084607180932071507ff087e082009aa074a0776076308eb06ab07b4074e09bf068a06950916073a0a59089507a2062f087108ae07cf0648074f079707fb094708290926099b05d9075308810759083108c0097908a0085e090a0733067306b5087e06af07a10a89085e0909074f0841070b08fd07a3072306d40835084e08d0075d070007232a0b,
  0x91e08230765084b069b0870062f07cc077108a8076e0816094106270832096e08c409c305d607420a4f062107f008ed0a5206c705da0864086006a407d10799051e07c007940a1f08a706cb07ef06ef0767087a08ef091c070208b20846081b082c075608c607e8070407ac0904089e0600074207ff06e4073e05eb085f07c307bd06f508d2084c072e07db06fb08dc08f4091207c90745082c0679095f06c70834079807f6093306b60731070d091a064f0677059d07dc062407b408c408cc07790992070a08930783077208c4097d06f92a77,
  0x892069d079407d2061108f307f5091c08d805ba084b0655091308450869087f072907b105b708c108dc06af0802079c07e706c10787073c07bb09d1075c0838078107f507c0077d09070903090f078607da0983080c08da080b08b106ea0a8906b5088408ab0620077a089f07a709f3080109ef07c8074e090c08fc05bb09ef0a3208c3098507e4078b085c06fd091b061d07bb06f707da06e006be08eb0914081808cf092c08b9079207f50777083006380835083d0aa3063307800844098a068308ba074506a006b30787070107de29e6,
  0x8cf06ed092808bd0847081f072a081a0a7a060d07600766068509420827090507e0088305c4095406e50ac9066607e009cb09090940081e07d7061008cc084c07560920087a06c705e507c3067b086f074d06af0802063b082507eb0826099107f709e3085707f308a3085409e106ea0837076e075408ed06e605d6067a0992065e09c5065807170a0a08590784084a087709c304cd0923088c089207d606ca066c088608a907a108e60a5e0b01089007f608f00864072f06430810086908db091107b6062a06c7066e08480848297d,
  0x960094b08f4066f084909990a27090f06cc08b4076907bc0718071a070106d40789087107f7066e090e0a6808cd08a70502077507af090208b30aa6091e08ab07be08bc05b3063b066307ac075409c50972083909d9092e07a40864085c06e2085e0958084e091606d407ad08080940074308ba090d069c07ca08c0080d087e076c0948075b0701074107a305ff074e099209a2084b090e08600a6d082709e406b9091208bd09b9061a09f80a0b07aa08bd0813082408610805085709b6076b07430756089b08b1081408d12a2f,
  0x6a9091b06b7075508a008fe05af053f0950051c081e073008c707ee05c0071c075a087708c20847077d07b40847074807b305f108fe08fe083809fd0982093b063d07ac0a6c069909b9083406b108730699094a07660833080f096107360a130746069b0b17063508b70858079d0a4006f209d507630657081108be078107110a8b07ea04a9083f067f07cf083e08fa06ec08860980060b08b107ca077f060d081907a308eb062908cf076707c908930912097d08880865067107ff08e8093f08bc096909020656099c2991,
  0x967082307f8071708390846077c08e50767072d091d086b095f07c008bd06d4083b080a07970823059809cd0837079f097807f309610733067e073c064d0779092506da09b209a407e2083a081d08d5081807da0711084d07f1071c086b0931080708c907af05bc07d408b1072d087e072f078606580729082507d908120a6d07a407f20a28094e0a39084b06f7084e07ac0831076306b30783087c07e608c3084f0752092d0829063507680939080507e20712076208c7079e087906f00781087b07f608d1082a2a81,
  0x6d306b708710a2e097209fc069b081c093d05d309db083c07c707440768093506de091b084f062707be079f083b090b0709070a06b4065b082508dc091a0a0a07c9061107c5091e0a0b09bb078108e9092507f206ea093209890735060a092e08d306a8095305f50938090a078c09f7052e04ab081d0799074e08ed079a09a006da08d80a170aa50959079109ef07e106d007b30820070d087a07a7062a09400669078a07ce0650094e0a7b07da09cc078b09200767097109d806e608ac089906cc08eb08892911,
  0x76606d30a5e0771056a08ac086b09b208e609a207e207d508da0ae207f807d6089808f40841093205e30740082d078c0778094808b6082105c606cf07570991088308b906f6073b06aa070a096b06e60954073e082f0719071f0783070008b50869083e051a079808f506f9079807810a2407b30aca087808620820092a0695063606c0081508d607f908d706f607f70883073c082b09fc0987081208bb08f5078307d30669083609ad08da098506e909f3085807ec077906a607660795088c08b0082d2a24,
  0x6b6097206f605bf0817094508b8089e0910087c07b1098a082808d406990775085107a70784078c0501091c06cc0926074508aa069007f3094308fc078007cf099107f005ee0726094c062e05bd0982063308f5058f087f0644065c08780a7d06e10830078609250871073407f708d809900a1f064d08f10858065407c0069507bc075e08a008a7071107c40604080b06e5087009fc083608d50842099e07ba08d705e60807057b099e0888063508210b6309d108ac08d807fc057c06c507fc06362927,
  0x88207ee06b3087707a409350798080e07ad090309ec088c087406c408cf096e08240994090208fd08b707050808081f06bf0709072e0569091b07c805a8096008a70869067808cf09cb055d07870a0b0796077505e409af06cf05fd0866095606b008ae07de0a34071f082308da07aa081c08f408e4093f0948087d06380942075106df0952075706f006e509b007e10894087e096408660896075806b4089609f006d7069b092d09640a5a04d30a0608a208390848095f079b0660079b07a129c1,
  0x85c0a5808bc063706e4092209be09000af60b980560083206f106c507f1094908fa08840a0007eb06c109c606d207ba066807f7081507f5066707fe08950843095e09bc07670809060d082207e008220829075f083a0a35070d06da0a1e083e0a4f05b7094908510a2c04af086f07ff07940a8e0831082507a8070006fd078006ee095807d608ea089907c9070907040ab807730838074c065207f307d1069f098807cf07b3093707cf080f0918067a08cd07a3099305eb0935079f06012985,
  0x79e09350675091f079c0605089c0817075c06d7076708b80789082307a109c0074107b8062f07d306c108310688092207280a2207eb07a207c40720080b06650862092806be0783065c07aa0744077f06b7072904150824062906ca07bf0994096a07ba05f705e8088b066e064706e508ea080306a707c705e2079907f9073b08ff071b07bc08690732092207e0067e075d0776093d06ad08fa08340888068408df07650545046609850764095906850a140726082405ea082e08b02911,
  0x6e5086807a908af080d08d0067709e30854085508310971065c077907510916077a068907270877055607e80687078506cb076307ba05eb09ab0781074f07c507b40a24076c07cd06eb0701091f08fc07da08a907c40863088f079e0938098d06b6064208e807830800087706e00884088d090a07580766090506b4079f07290790079407d407d4070607cd07630909085007d507bc08ff097007a908dd09b90958085e08060978095008c508680782083f065a0709077706e22a8a,
  0x7a3060e079f0737076b0891075407e408f006b6076a097407a1096805f3082906c008ca063d07b9084307210821083e086207d0091e079806d7071807bb07230662077808e10a0c085c076b06c4099e07d208e9083408b2083605f308310a4e07cd075308bc0810072808ce09ce086d073e092306c107e4097d087008690800073e08dd091d08c807ef07e7081a07c708730a23070206bc07da07fd066b069e07fc072d06f106e506b806b1083a081b07e006ce0975087f296f,
  0x61208aa08a1072a077007de09270927085c0a1f06ed089e08f609b9065508220777091d074606bf065407550976081807d90a030848097a086206bf06dd071707900788052c08b0038d099c085f07c0081b075508a807fc08270714095308c5099f06e2083008a4081606ec06b1080809ad087c077308e6066907920920065107cd0a0b0750063e0a4507a607a4067a09e4070c08fd06de0a50077409a90884084207e0071907810a3508d708820776082705ea088f29b0,
  0x8f908a107b507fb0985078407e708670784083009e50953094506b406ab08670aae08fd08d807ac090907a308bb096a07b0077f05cf08c8084a05b6078908030881065d09040806079b0921096609a307f4081b0857070e0495087408a3084e07c70882072b06b806c4077b05ae09e0072f08da0844064b06d8065507480a0607f1068a092c0714085108e609cf068805f107910981095707a408490666081804e5093c0866095707a80a13089508d208e0094f293c,
  0x8e706d305f80793098e082907ae0a8107f70a8c07b00808085107d50a8907d6058e08d10617085e07b104bc092f07ff077907e207ce094a08cd0909084206d1094007aa077e0708088308880804079808720825073209d3065c08e7087d0867067a06c3098f091206f808ca060b06f60a540798092909bf0827075007b5082b08ce06c90969067a08000826070606dd0b3c073606d1070e08720888067e07bb07f906d70742091507f6084708800a8a07f52938,
  0x837075106e308ab0a6f05c3074005d807df075d072207f209b5075607ab06d507bc0a0f08b2077b086008c509310736094805df0c0307df07d209b0090e07aa07d108c80ae206f8088a094107ba077e0916095e074807180a880a58062f066609c10717098d05e2072d0a2d089208b807e707bb0881072408c40a1e08f908ec07f0084608e7093406e9067d073b08e5083d095106e007d507dd07e407f708a8090108db07e2080b06cc059908f008e2293a,
  0x8150b4809dd0639072906c00a7d072f06aa09490572086b05e708130805076d08f1097e095606ab05de0a0f079207b809cc08a40847075006e8078d070706b608af0876075f071305f207b307e3073a08d008d4076f0719095307ac071107750b26061604d9074e0a78064107cb076a0979079408c0077108bf09730759084806ea06ac072a07b407fd079908a108410b2709d208be094906af088b08ae07b90706077d08680701082306f4097d2973,
  0x96306eb063f094306ff084c07a807fe088d096907120763083d080406b2077907dc090b09b9093b09020669095c0834075d08b10605078e075e08f005cb091a07f706e708d7095108f5080c077308240819099a08720839095008b007bd0894073906b9070c086807cc075008880a680745096e078808670b3f072d05f306dd0989078c089c0884082105c9080d088f063004e90781069809ba07c308ab09780a0707d2057c0688072e06f5296f,
  0x7840864085f07de072107d907d906a407d608cd052c08b608100b5b079106be076a0759083406aa090707be08af085f0aea086e09a5074708290786069305e50966084808bd090906fc088807ae05b2081f085f08370786092c066f06f3093009d708c10700061e0890074c06f90764092009a5062006dd0905088d07ef05bd0828071907df071607e50a85071305dc08410926077f06ea066608710929089308ac080f095b06db056228c0,
  0xaf108330789096907ae076e07e4071d077607c9070e0724092708c507b607b108a309f809ae07ff0a24093c091d065e059b06e2086308f4053b08250937082d06f1073f09ba08f8092307fa0979066607ff09e2077d071d097d07fd0a250645078207150b4705c7056d079a053a0932061608f206bc09760812097308be09c80712079d0764091707ac0924075c07a309f7083b062704df076e0979081e084008d7098b08b809bd291c,
  0x6700895089907e009ec089407d2070007d206cc07600943075e0861060a07f70745066b083306980512088d08080a120926095d083108c608fa0ad1080007e009880668072608a608cd06fd06630519068107a8067f098609df07f7055309cf09d50611066805c0095b0670067607b8085708e5064b060707a5081506cf093709b507e20854076d08fd092b08f7070c08ec08670a430621083708dd077b08810973054a06582831,
  0x7a706e006ce088508d9086e09db080309120844070507e5083308ce06cd08f2089d0858089a0a6e08db0651063409c0079b0933051408aa05b909e90945092808e90811086c08a607aa09230a26068e08bb06250780080c0814090607540762071407e3070107740539092009a506a807aa07310a6a07e607f1081209dd06e709880687089f08d1078e080b08e107f3076f09a007f9079e0a40090c0749085e09e9089029a4,
  0x59106d1082d06f70aa6075c07f709d907800666048d062507a70924092d07e606be07ec04c6074804920879071e08e708bb05bf07d608e20a0308380792071008b907fe06ed06ec087d05b70612076e073308b907cb07610658093d07140a0308ef07f0072e086108a80705078d07eb099708ce07e106660752077606f008c0061e082f07c8072a09d20a3408f505b20837077f07e0064d079a0825081208a8092028fe,
  0x76f077a09400996090d08dd083308e308660663086b066b08f507ba064806f20719076107040737096407fe07b609070a0d0963073a0a310928067c088f04e607ee08140784085a09f6089606c809c60987074c09cb08e4090e085407e5079806cb086506eb0941080d08e0086407f00a7906e9090c0817088507c4082c07fa059807360a8e07c808d409060abf07380643081a09e308aa09de072207ff0945289a,
  0x84c090d068607f5075c05b9091c07b5073e095e06d0084206fd0984087d07d908c7077e09c3070409bd085606ac069d08a108b9075d070207b3088407e90742074f0a5307bb08050691059407a209e507fb07960892082a07ea06e6075a05fd086c0804070906f9081a08b3084d082e08ad086c078d073808ba0915068505bc061706fb06e408a1076508b606f506b1079b09ab06e00708063707ab08f72991,
  0x5a105f50899070a09f708b80770094c09db0789097f09ad095b06c106550a780843087e07bc09e7077d06c607b7091707b408c00969095f076b078b09090a170846072a08530897073408b805fa086307b3070a0820074f081e07df064607df083e06a508f70752068e07d208f507ee060e0b100785088d07d407e3089908ff09fc075d08b10835067607ec07740963075207fc089f082a08d5077429c8,
  0x72807310894070e09200a93087e09270a5708020784068e08f909e907c808e8091b06bf06c60827081108340833075e0966064907c4061408cf085b07dd085c078b070107410972078707da075008240ac0082f07c7082b07f50769068207fb0915072209030874081008dc09bd084d0784075007cb07b9087c06c407c007bf0827078b077507d4067506410875070309eb08b205a0071b07fd29be,
  0x82809f806ff075f07b505bc097a075d087e0717070d08af07a7072f0962089e0861087a077d08c107860a7006fb062a08cb0745081d06df086b075308ad087707c008160a1d06c0082608bf07c8078a091a089f078b087a074807af088c088c09130960097508d107aa0749088b0835082c07d106de080207d30952060b0a1007ff07df085007d70886090207e207d508a808b4078f081529ab,
  0x75406120665095f07c50508096a0741076207d106bb07a8071509a5080c072b08e8092e09fe05a507c7082e07e90822085c075e08e705f4071008c007200757077407c70a090a080792088607e5067a0901074405fb092e07dc07e6071008f7085205e507140685074c08d005fb076c083e09a908a70a770928089f0920097b08dd09a405f7072d095f0939092f087f06eb077e07882943,
  0x97a07e007aa0a5407d4079f09930793082408b907a1067b07050b090a2007dc060e085e0684099b09200916071b04c707de07fe083307d8078c07eb089b08fb06a805d00a6507ba0792091b0934069d0a4d0a0f093e07c6086007d3084807fa08c706b009bf045d0828075309e907bb05a3054b08f7089e09af086006d9077207ad09a407750b46078607da07e007fa0878091c2881,
  0x665069b077d06ce06fe07d505cd084a08320884076e05470825092107b0070d06fb08d3064b089f083b07e009df081805c40798079707fc07de082b0710092f07e406a408f2077f099609ae07c4081a070607b1065508c207be079109bf099308590764083a0b66084c06e0061507f1075f092e06c107e107dc06f90865081106f008a306de09a20981068c06b506c009a829a5,
  0x893083c06f308f2080106f9077d07480670066a098b08a407e108d30772077207f808bc08ed09d909ce0618077d090c06fc09be0660090105c907480805068407a0070909b906d5098708be094507510878086a08f00659083406b405d508da079a0903058d066c04a80a520a0d08cb05cd07f3089d08e3090b08a4081008a408a006d00b040901071408010a13081728be,
  0x7cc08bc08f7070d0917073508c00a01084b08c306fe07d4074a07cf09a40797056b07d206f207d608c708c908790963075607e306a307e708b60944069e07d3089906a508ef07d2066b07e107500905084109a506f6086506d207640855098308700775080e09b1076c070604a508600914076908b508bb07e3088e05f708bd0659052708fc064a0aae0b63078f29f6,
  0x8580892087f06eb05c2079507e1078607f9098e0767093e0880093e077307b8075e081f07800b76064e0aa709d9079d089407b507bf094206d10c2707f008a9074c08ce06fe06b4063c069d072a090f093e07a107db087c077c0ab2093f07cf0a4d06c409bc07b2077006d2071e09fe07d50b2a067306d307df08eb091e054407b208a1073807fa066a07a22988,
  0x82b09ce074d07e20834093107cd076908b20888099407dc07f706c907e2088408ba08e00827091a09350604091f096605e205ad07f407d907bd08e409aa0a38065d09090860069e088e082e07d0091d074507c7089b08510a58088906cc07a80a33085d09b107de053108a209ae0967072c077208e606cb093a079408e207af06fe0955085906f4072e2a38,
  0x84f086c046a060907b0072e086107b909d8077b088808be085608160746099e09cb079d08150c2807ac062d096d08fc068806b707a209c4088707f70898089e06700923064a07ee07d707f109150780075907bb0810086e091c092306d1056e06b2079e09f007880841091f0a96094506800977082c0826098e0963086305880ae807c905cb083d28da,
  0x82c0a6907d905ce085a062a08e80a2f0759096007e308ae07a90801090b07b807960544077f0863073d071708bd0a2c08b40830098308f9092e088107d60770086609aa06d10548083808df07eb08ae072606f007b9086b05f80619084809db072c08f409c209090765073606ca07a10c10083d0960095206680750066707b60a4406880809297f,
  0x77906a00803084308b308270823062e0b93084705ca066505aa07de05e607e908cf0878068f098506650723076d06810990082308cc078b05ea064308f5084306860ac20760074603e305e4081f0732061c0a02098106ee09fd0a4408d4061b096d079208f3076707e7086c0a1b082f073e0a5b078309650717083808eb056109dd07bd2971,
  0x90809ec078f095608510a1809570a9f085f07e9074e089a06af05c7092409f9078b081e09ea09ac061006e90795084b089308ec076b09270683074007d8083b0962075708b3067a08d609c7074b09b6095f089207bf07e805fb081e091505c906f4086d0581083005dc089c081d06fc0a74081b0934097107fe083d079305780929290d,
  0x72007df091f07260850087808d6098c08c109c307be091108b5081f078e0572080809bc082705b107aa0a54097b07b80774067306f805e2075f084508d707f1085b066a077e08b3092b05a206af07b60a6505ac08830635087508bc09490718087807be076e08cd07f905c2080f078e085e057307a606c7076509cd08b0095c28eb,
  0x728093507800764054707c708db086f097b09ea067d07a606b306e3080009990807053b08420902060905b007d5076807ef0768062107cb083a07ae07d207fc073909ce05c505d4080e076408b3093f0a5f07dc0a0e07b505d1084706b0052006fd093a086506d80770076e0764081006e809060a0d0942089b07690afd2876,
  0xa84091a0771088a093c0897098708fc0843079a07be06d104bf08060b0b08e9077c05ca05c909250779072908c7095f08f60924083b07590b17081608b104de09ed066e083b05e807fc099d07be0b2408130bfe064f0afc0804078108a10a7b091d065208a2080e089e0958087408d507d9090c06e6049709a806ef28ad,
  0x78b07c505ea07050828092806a109980a1108cb077707db092807ad07160aae090a058807770843087e062c085506e309b208a208a00678095203eb07c6091206a7087906090749083a07a809490928091606650810095e060f0751085e09300795079f087009bc06d608370ace071a08150939078d0745081129c3,
  0x868099807c1082d07d3070208dd091b097208d008be08ac07df089b08d308c908710ab60963081507720a5a089908c706a30886087b0a0407fb077a0a3b07d0087a07fc075007d9070a085b08cb094507a507dc06b207e9076206ed086a0967070a077a089908b00936066c0589078808d608c306ba0637293d,
  0x946096e073406a3079309a9069407e50742069c093705da06dc07fb069205e509a9084a06a2072907ab070b0869090207de07ff075407b50a770b540872051308f9055c06370839085d05b00647096b067708fc08e8093e07ef07fe07980af70988093f096c05c2099b08d409730a4906310ac405b72809,
  0x6a50682068a074e07c808bc051105af07d00861072709ab083d076507810735088e07fa06e307a1085209a7081707f10847078408bb085e09a509e00630067409f507b705160a5e07ed096a059607c209460733073d0806070807d506530a0306d9077d089107f30a20080a060108ad092409f5296d,
  0x8f8067e085b0a230bac08820813083a07980939080e090d066906cf0b1406dc074b067809c608850a87082f07c1071406cc09fa093d07ed093404ad0a800bc7097d0606089f06d209780a70071b06b80a4e08db085a0555067b07af078f05dd08a107ae057c0535098508e908f304a707032785,
  0xaef0844074f0a54059d08f80746047e0a96074107e5061f08880523074a0938076d08ff065f09890b450704086807f8061c073f045c064307ee082d0a0a0979056704dc09f808900959096a0799094d0826079b0a7c08f709a909eb080d05bb099608120b5b062e077409cf0a7e09f3284a,
  0x75806a407470a1309ae07af099109b9085f0a0d05d80935061407970a2806a4062406dd075409fe07d107c305d40b1808ef0775079e07df06c405ab091009f808f8093d074508e009de09bb08b605f70739048b08430878077006e606d4076e07380927055209610729082a0855287a,
  0x60208d50909063b0776054308180a4304c9071b068f0b33085706b308d30762079b07ae0717059604d909f30a2e091c08a2093f07b00ac7083b08f606a007f40a3e08aa08d80b1907ca094709f006970978082104cf08dc052309db0add09c50816084a078b08d809d005022723,
  0x66608fa07e805940724064508a507e706b80b3d068207ea081c0a39063b06e6079e0778098206ba05370ace08b108e8066e093c08080c5b087e075a06f008aa089a099c080109490832070608ea05dc08bb088b06d209b4049c07fd0a500a590a40058708b009040be327c0,
  0x9de087506080809072c0a7a088c084b0969076d09c107ea09df078d097008e0070409ad085e09ae0b4208e9082a080d074a072a0620072d071006d709460b59078907f6095906b10935099408610956071807ad090b07620a05088b089405c706de096c0950092528e8,
  0xa27069507bd08c708c706d40790044907a9046307ed08b20a1509870733078607180586096d07d706fa07a4078c061509af082709e60654072d08a5099d0961077e07960c8506db07260916073505a308230a8a080405ae09f6064e05d0094d0a06055b09b327f6,
  0x73e07c9099e09ac0a3605b408120966055b0863074a09d706070953097d072c08a707b20a6805fc06fa09110859092d09730af6078a07470718037006b5064b0a8c08470594077e07ad06ec076705b7091b07110811043304f60670071e0823095e085e282a,
  0x4ff07fb086007dc098a07d907b108340882074c06ec09c3069506d107c20a10079009a00a4205f904e209770993072c07380a510998064e07bb07fd064f084106d8075605c309dc071108360650073007be092e05a208e60b4e08420878083609592868,
  0x84404fa05c70a4a0998090807b70a5808eb05cf099106150ac804b506f40855093b065d07a1090b08b80356079d099b07830492056908a80aaa07f5071d071d077007ff089b09ef0a2908f005a80aed074704590a4f07fc05f807e4065208af276c,
  0x979080d08a609df07f909180a43083608af0931085f090a08f2078c093407f6081a08df0a7007ed098a07f6090e063206920a4208930696054906d308bb08d207da0a8707bd077b082309270a54076909c2077f0bf006940ae409de0a0c2843,
  0x79206f60871095c09a10792070403ab06f6041908d4067a096609f8080606810827088a080907f80921063805b20aad090d059407aa07730b47095a05df05da083d07aa08090814087c099207de094406f406d409b606ec0a4d08702873,
  0x8ba09a10720073b072c07790a47093f074b08450b4808f907910924093c06a308190687089205fc081807a2061107e4073b0af70a20094d099a068e06a6072b08ae06780757088208fa0875085e0a4106ed08c8076c08e7080728fe,
  0x665069c06c607490896068c0a390b8306e30ac6067f077d0729071207e5099e08a8056204cb0868063e06e205620b2c06fe08d606c008ea091606570716091b0962099406cb0829081509cd0631087f08d4056c062907ec2749,
  0x69c068d08a90ac6091f0586092408d70652074206e5090c0a190a7d090a0a1308c207310983089d06a10b2a07db034f077e07eb08660684061604ba08e608d80a3608c1093e045e054706a305e70434087505a709092827,
  0x50a087808c905d8099006a1082a0934060d088a060b0a040714082e0b47074e096e08b9089f05cc054d0b0706ac08a805fe0774096107d9086d08bb07fc096f09de082f08cb0ae407fa07c808d006be071507eb2861,
  0x705072b083208aa07ee0630077409ad0a2f0b9f085708300738069608ea09860ac0091007f6077e0721071e067409cf07d706b6056a06dc07ce08c408e7066307f107e6055809640731086908a0050b09182720,
  0x875088205d2064107e6087906b5076a08bb063209aa0667075006c108c7097c07b907fc06fd093e091d0691088008f2075507e707b20b50086c084d0922071206b90a8308d606320793078a05f307f52950,
  0x78706210ba706c30850056d06b607bd05ba0bbb079607d708b90a7c09ab07d907e509b30854086b064007d10a6108710b0008b5087508b506ef06f0084708c609cf08b60a6f078405e9071c0c012700,
  0x6710542078706d5093108de04cb078c095f080a08b40744074405a8063c084708d8091405ae0622066309e60793089e075d0738079c08570a150a22073c066908d406bb070006f0083f0707281e,
  0x89109d40a6906140906085b06ab0a19088206da082d08a509360975062a09d0095406ac082f061904df095b07c1068e08a2098e07cc066705ac06e9072007d005f1092a07be09620575285c,
  0x82806c70b7f06ba08ba05d1094009c209010a850534094c074a0a4b07fb09a809c4068007cb06e1063809a207e5070407500aa4094f069d053907ca07b60756080d0b2f0673086b280a,
  0xa3c0ba9051306dd06f907330a97093208860787098d059207d407da0b15097a064807c3099f0b1407cf07f507c7053f06870b160a6a083a06f108190b0d089f08000ae5095226cd,
  0x478089c07b905b905c70b7b09310a3d08290b43080a07eb07910805075d06fc09cf0850079e05de05df075b090809b908b40a59070407b60a0b085f0727064c072508cc277c,
  0x7db04c30aaf0b7a09580adf065f058a091804110af908f507eb07f906f406d2081d0c9a060b069d09ad06e909820a8a0616059c066f06bd09460a2606e105a2085626f9,
  0x9d9088506da08c30490081c05de065b09d105d8069105620888082906fe08e2072a08c805db084d08fe08b6098906c10965058d07770722074806b80910077d28d2,
  0x72d083e08f5071109c0081b08cb08e20503068207cd0607081d07a8070305a6087309290674065205c5070a096f0b89087e07b8079c0ad30a6c097c05f32793,
  0x73806ef0a0405f10724083307e3070c04be07d009170911090b07d2049a0510081e086a071e047204760925078c09ac089908dc079d06c20aee09b928df,
  0x89a08b607ec0a5e0a4a05a7076c0a1607d5096106e909fd0860080b09b10802081507df0758076309d208e207d8063b0ba40acb09c4065207b92718,
  0xa18079d08dc073e0644086509f907cf0aab07f205ba09c806250b2b08380a01079a09630b170a6109cc0acf0925054508070a18096007db27eb,
  0x72e067807cf0c4904d208af06e60539093705fd08b0091208780a8609d309c10821094707d704f9097207d908df02cc09b7083f07e0269f,
  0xa4305fa05120b0d06d60941081208d509870862089105ea08eb05ff076d0927088d082605a40aa709b406b009680beb0502069f2818,
  0x4e20470066f084d07c20a08047c03e70ac005f807ec06cb0a5e0739072a07190934096705b4096008f206cb09890aa107c3276f,
  0x79f084e08b106cf078a08a608b70901077e095708c806c9089504e5085c068407c706500b16095e0a6e07d208ae0a6127a7,
  0x94f098d07030b38054707c80856077f0841098806270860063e0bdf09b20b2b095307670a5a093e088b0b78055225a4,
  0x615087b07ef09dd096607c50b65082e096505ed063b079f075d07b3082008e808db058c074c0882070309d92808,
  0x9720518045808d708030c30062906bd09b0086c0b5a06e6089c03e305b807fc070b05cc06290b6c0a9226c0,
  0x3a6081909ec042d072c060b085a0a170614080c05270cd6072e093705cf0612077b05c907f3043625e3,
  0x52808270e09073c09c005d205680a5803d306fa07100c7608c808f806cb052208200a8d08272650,
  0x69604f606e3068e0a300ac8053808c10a8505a907d706ea08f9065c068f07dd077e05fc2781,
  0x86d07ec05fb06780a3309ac0ae709f505870a78088009e4065f06f906000adc08ef26c5,
  0x74c0799064b077906cf095e071006eb07cc07af0844096108b6095207aa06e4297d,
  0x832077407a50778098c04d206c506de053b06f808a708b609210853073c27ec,
  0x56f04d708d9063c08d30a6805ce06ce0aa7077308fa071b0826094f27ad,
  0xcb1073606f6096909b60a0f07fe08e8084c07f00bd9082308192668,
  0x99009f40873093f05dd06a80ba9086e087c0a6f054a08802815,
  0xa670820065208e405920a9406ad05060ad2055c0695274f,
  0x3b509670a310680076204bc0980082606b7089327af,
  0xb78058005e90ce10ab008d7057003f307b72520,
  0x6a609c00a2906bc086c034508980856267b,
  0x8fe066806970a7205b4079901172613,
  0x83e02f30690072c096f092f25c5,
  0x5e20a7e0ba306c808222548,
  0xa100ba0083e092c2619,
  0x33c0c630b35256e,
  0xd0a07602672,
  0x5652529,
  0x249b
]

private theorem low20RawCholCols_length : low20RawCholCols.length = 512 := by decide

private theorem low20Cert_ok :
    checkCert low20SliceVal low20RawCholCols 523912 = true := by
  decide +kernel

private theorem secp256k1_low20_cert_summary :
    (∑ u : Fin (2 ^ 9), ∑ v : Fin (2 ^ 11),
      if isValidSecpXBool (splitLowBits 9 11 256 0 u v) then (1 : ℕ) else 0) = 523912 ∧
    HasOpNormLe (secpSplitSignMatrix 9 11) 68 := by
  have h := checkCert_sound low20SliceVal low20SliceVal_lt low20RawCholCols
    low20RawCholCols_length 523912 low20Cert_ok
  dsimp only at h
  have hbit : ∀ (u : Fin 512) (v : Fin 2048),
      (low20SliceVal ⟨v.val / 128, by have := v.isLt; omega⟩).testBit (512 * (v.val % 128) + u.val) =
        isValidSecpXBool (splitLowBits 9 11 256 0 u v) := by
    intro u v
    have ht : 512 * (v.val % 128) + u.val < 65536 := by
      have hu := u.isLt; have hvm := Nat.mod_lt v.val (by decide : 0 < 128); omega
    rw [low20SliceVal_testBit_eq ⟨v.val / 128, by have := v.isLt; omega⟩ _ ht]
    unfold splitLowBits
    congr 2
    dsimp only
    omega
  have hM : (Matrix.of fun (u : Fin 512) (v : Fin 2048) =>
      (1 : ℝ) - 2 * ((if (low20SliceVal ⟨v.val / 128, by have := v.isLt; omega⟩).testBit
        (512 * (v.val % 128) + u.val) then (1 : ℕ) else 0 : ℕ) : ℝ)) =
      secpSplitSignMatrix 9 11 := by
    ext u v
    simp only [Matrix.of_apply, secpSplitSignMatrix, boolSignMatrix, hbit u v]
    cases isValidSecpXBool (splitLowBits 9 11 256 0 u v) <;> norm_num [boolSign]
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · simp only [hbit] at h1
    exact h1
  · rwa [hM] at h2

/-- **Kernel-Certified Spectral Operator Norm on Bitcoin `secp256k1` `Low20` (`512 × 2048`):**
The `512 × 2048` (`1,048,576`-point) single-key sign matrix `M(u, v) = boolSign(isValidSecpXBool(u + 512·v))`
satisfies `‖M‖_op ≤ 68` (`2.125 · √1024`), verified via a 512-column integer Cholesky + diagonal
dominance certificate inside the Lean kernel. -/
theorem secp256k1_low20_hasOpNormLe_68 :
    HasOpNormLe (secpSplitSignMatrix 9 11) 68 :=
  secp256k1_low20_cert_summary.2

/-- Exact global `±1` bias on the `1,048,576`-point `Low20` single-key `secp256k1` slice:
`523,912` valid x-coordinates and `524,664` invalid x-coordinates, giving `|∑ M| = 752`. -/
theorem secp256k1_low20_bias_eq :
    |∑ u : Fin (2 ^ 9), ∑ v : Fin (2 ^ 11),
      (boolSign (isValidSecpXBool (splitLowBits 9 11 256 0 u v)) : ℝ)| = 752 := by
  have hones : (∑ u : Fin (2 ^ 9), ∑ v : Fin (2 ^ 11),
      if isValidSecpXBool (splitLowBits 9 11 256 0 u v) then (1 : ℕ) else 0) = 523912 :=
    secp256k1_low20_cert_summary.1
  have hsum : (∑ u : Fin (2 ^ 9), ∑ v : Fin (2 ^ 11),
      (boolSign (isValidSecpXBool (splitLowBits 9 11 256 0 u v)) : ℝ)) = 752 := by
    have hterm : ∀ (u : Fin (2 ^ 9)) (v : Fin (2 ^ 11)),
        (boolSign (isValidSecpXBool (splitLowBits 9 11 256 0 u v)) : ℝ) =
        1 - 2 * ((if isValidSecpXBool (splitLowBits 9 11 256 0 u v) then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      intro u v; cases isValidSecpXBool (splitLowBits 9 11 256 0 u v) <;> norm_num [boolSign]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcast : (∑ u : Fin (2 ^ 9), ∑ v : Fin (2 ^ 11),
        ((if isValidSecpXBool (splitLowBits 9 11 256 0 u v) then (1 : ℕ) else 0 : ℕ) : ℝ)) = 523912 := by
      have hR : ((∑ u : Fin (2 ^ 9), ∑ v : Fin (2 ^ 11),
          if isValidSecpXBool (splitLowBits 9 11 256 0 u v) then (1 : ℕ) else 0 : ℕ) : ℝ) = 523912 := by
        rw [hones]; norm_num
      simpa only [Nat.cast_sum] using hR
    rw [hcast]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  rw [hsum]; norm_num

/-- **Unconditional Single-Key `secp256k1` Sign-Rank Floor (`signRank ≥ 16`):**
Forster's spectral theorem applied to `secp256k1_low20_hasOpNormLe_68` (`√(512·2048) / 68 = 1024 / 68 > 15`). -/
theorem secp256k1_isValidSecpX_singleKey_signRank_ge_16 :
    16 ≤ signRank (secpSplitSignMatrix 9 11) := by
  have h := forster_signRank_lower_bound_signRank
    (isSignMatrix_boolSignMatrix (fun (u : Fin (2 ^ 9)) (v : Fin (2 ^ 11)) =>
      isValidSecpXBool (splitLowBits 9 11 256 0 u v)))
    secp256k1_low20_hasOpNormLe_68
  have hsqrt : Real.sqrt ((Fintype.card (Fin (2 ^ 9)) : ℝ) * (Fintype.card (Fin (2 ^ 11)) : ℝ)) = 1024 := by
    have : (Fintype.card (Fin (2 ^ 9)) : ℝ) * (Fintype.card (Fin (2 ^ 11)) : ℝ) = (1024 : ℝ) ^ 2 := by
      simp only [Fintype.card_fin]; norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at h
  change (1024 : ℝ) ≤ (signRank (secpSplitSignMatrix 9 11) : ℝ) * 68 at h
  by_contra hlt
  have hd : (signRank (secpSplitSignMatrix 9 11) : ℝ) ≤ 15 := by exact_mod_cast (show signRank _ ≤ 15 by omega)
  linarith

/-- **Unconditional Single-Key `secp256k1` `UPP` Communication Floor (`UPP ≥ 4` bits):**
Strictly separates Bitcoin `secp256k1` from single-clock `modAffineLSB` (`UPP = 3`). -/
theorem secp256k1_isValidSecpX_singleKey_upp_ge_4
    (P : UPPProtocol (Fin (2 ^ 9)) (Fin (2 ^ 11)))
    (hP : P.Computes (fun u v => isValidSecpXBool (splitLowBits 9 11 256 0 u v))) :
    4 ≤ P.depth := by
  have hle := (upp_signRank_le P _ hP).1.trans (upp_signRank_le P _ hP).2
  have h16 : 2 ^ 4 ≤ 2 ^ P.depth := secp256k1_isValidSecpX_singleKey_signRank_ge_16.trans hle
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h16

/-- **Unconditional Single-Key `secp256k1` Margin Complexity Floor (`γ ≤ 17/256`, `mc ≥ 256/17 > 15`):**
Every unit-bounded Euclidean arrangement realizing the signs of `secpSplitSignMatrix 9 11` has
margin `γ ≤ 17 / 256`, regardless of embedding dimension `d`. -/
theorem secp256k1_isValidSecpX_singleKey_margin_le {d : ℕ}
    {u : Fin (2 ^ 9) → Fin d → ℝ} {v : Fin (2 ^ 11) → Fin d → ℝ} {γ : ℝ}
    (hM : MarginRealizes d (secpSplitSignMatrix 9 11) u v γ) :
    γ ≤ 17 / 256 := by
  have h := margin_le_opNorm_div_sqrt secp256k1_low20_hasOpNormLe_68 hM
  have hsqrt : Real.sqrt ((Fintype.card (Fin (2 ^ 9)) : ℝ) * (Fintype.card (Fin (2 ^ 11)) : ℝ)) = 1024 := by
    have : (Fintype.card (Fin (2 ^ 9)) : ℝ) * (Fintype.card (Fin (2 ^ 11)) : ℝ) = (1024 : ℝ) ^ 2 := by
      simp only [Fintype.card_fin]; norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at h
  linarith

/-- **Unconditional Zero-Weight-Restriction `THR_W ∘ LTF` Weight-Sum Floor on `Low20` (`weightSum ≥ 4`):**
Applies the exact trigonometric staircase bound (`stairConst 512 ≤ 5.007`), exact global bias `752`,
and kernel-certified `‖M‖_op ≤ 68` to rule out `weightSum ≤ 3` with arbitrary real weights. -/
theorem secp256k1_isValidSecpX_low20_thrOfLTF_weightSum_ge_4 {s : ℕ}
    (C : ThrOfLTF s (Fin (2 ^ 9)) (Fin (2 ^ 11)))
    (hC : ∀ u v, C.eval u v = isValidSecpXBool (splitLowBits 9 11 256 0 u v)) :
    4 ≤ C.weightSum := by
  have htrue : ∃ (u : Fin (2 ^ 9)) (v : Fin (2 ^ 11)),
      isValidSecpXBool (splitLowBits 9 11 256 0 u v) = true :=
    ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by simpa [splitLowBits] using isValidSecpXBool_one⟩
  have hfalse : ∃ (u : Fin (2 ^ 9)) (v : Fin (2 ^ 11)),
      isValidSecpXBool (splitLowBits 9 11 256 0 u v) = false :=
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by simpa [splitLowBits] using isValidSecpXBool_zero⟩
  have htrig := thrOfLTF_weightSum_lower_trig C
    (fun u v => isValidSecpXBool (splitLowBits 9 11 256 0 u v)) 68
    secp256k1_low20_hasOpNormLe_68 hC htrue hfalse
  rw [secp256k1_low20_bias_eq, Fintype.card_fin, Fintype.card_fin] at htrig
  have hsqrt : Real.sqrt (((2 ^ 9 : ℕ) : ℝ) * ((2 ^ 11 : ℕ) : ℝ)) = 1024 := by
    have : ((2 ^ 9 : ℕ) : ℝ) * ((2 ^ 11 : ℕ) : ℝ) = (1024 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at htrig
  have hsc : stairConst (2 ^ 9) ≤ 5007 / 1000 := stairConst_512_le
  have hsc_nn : 0 ≤ stairConst (2 ^ 9) := by
    unfold stairConst
    have : 0 ≤ ∑ r ∈ Finset.range (2 ^ 9),
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 ^ 9 : ℕ) : ℝ))) :=
      Finset.sum_nonneg fun r hr => (one_div_pos.mpr (sin_odd_angle_pos (Finset.mem_range.mp hr))).le
    positivity
  by_contra hlt
  have hW3 : (C.weightSum : ℝ) ≤ 3 := by exact_mod_cast (show C.weightSum ≤ 3 by omega)
  have h1 : (C.weightSum : ℝ) * stairConst (2 ^ 9) ≤ 3 * (5007 / 1000 : ℝ) :=
    mul_le_mul hW3 hsc hsc_nn (by norm_num)
  have hmul : (C.weightSum : ℝ) * stairConst (2 ^ 9) * 68 * 1024 ≤
      3 * (5007 / 1000 : ℝ) * 68 * 1024 := by nlinarith
  norm_num at htrig hmul
  linarith

private theorem splitLowBits_9_11_lt_p (u : Fin (2 ^ 9)) (v : Fin (2 ^ 11)) :
    u.val + 2 ^ 9 * v.val + 2 ^ (9 + 11) * 0 < Secp256k1.p := by
  have hu := u.isLt; have hv := v.isLt
  have hp : 2 ^ 20 < Secp256k1.p := by decide
  omega

/-- **Unconditional Zero-Weight-Restriction Single-Key `secp256k1` `THR_W ∘ RealLTF` Floor (`W ≥ 4`):**
Every single-key 256-bit `THR_W ∘ RealLTF` circuit with **arbitrary real weights** on the bottom
gates agreeing with `isValidSecpXBool` on `x < Secp256k1.p` has top-gate `ℓ₁` weight sum `≥ 4`. -/
theorem secp256k1_isValidSecpX_singleKey_unbounded_thrOfLTF_ge_4 {s : ℕ}
    (g : Fin s → RealLTF 256) (wTop : Fin s → ℤ) (θTop : ℤ)
    (hcomp : ∀ x < Secp256k1.p,
      evalLTF wTop θTop (fun j => (g j).eval (encodeNat 256 x)) = isValidSecpXBool (encodeNat 256 x)) :
    4 ≤ ∑ j : Fin s, (wTop j).natAbs := by
  let T := intTopThrToSeparableLowBits 9 11 0 g wTop θTop
  have hT : ∀ u v, T.eval u v = isValidSecpXBool (splitLowBits 9 11 256 0 u v) := fun u v => by
    rw [intTopThrToSeparableLowBits_eval]
    exact hcomp _ (splitLowBits_9_11_lt_p u v)
  exact secp256k1_isValidSecpX_low20_thrOfLTF_weightSum_ge_4 T hT

/-- **Unconditional Zero-Weight-Restriction Single-Key `secp256k1` `MAJ_s / TH_t^s ∘ RealLTF` Floor:**
With **ZERO weight, margin, or slack restriction** on the bottom `RealLTF 256` gates:
1. Every `Depth2MajCircuit 256 s` agreeing with `isValidSecpXBool` on `x < Secp256k1.p` has `4 ≤ s`.
2. Every `evalThSRealLTF t g` agreeing with `isValidSecpXBool` on `x < Secp256k1.p` has `4 ≤ s`.
3. Every odd balanced majority `evalMajSRealLTF g` agreeing on `x < Secp256k1.p` has **`5 ≤ s`**
   (strictly beating single-clock `modAffineLSB`'s exact `s = 3` balanced `MajOfLTF 3`). -/
theorem secp256k1_isValidSecpX_singleKey_unbounded_majOfLTF_ge_4 :
    (∀ (s : ℕ) (C : Depth2MajCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      4 ≤ s) ∧
    (∀ (s t : ℕ) (g : Fin s → RealLTF 256),
      (∀ x < Secp256k1.p, evalThSRealLTF t g (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      4 ≤ s) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 256), Odd s →
      (∀ x < Secp256k1.p, evalMajSRealLTF g (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      5 ≤ s) := by
  have hDepth2 : ∀ (s : ℕ) (C : Depth2MajCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) → 4 ≤ s := by
    intro s C hcomp
    let M := depth2MajToSeparableLowBits 9 11 0 C
    have hM : ∀ u v, M.toThrOfLTF.eval u v = isValidSecpXBool (splitLowBits 9 11 256 0 u v) := fun u v => by
      rw [MajOfLTF.eval_toThrOfLTF, depth2MajToSeparableLowBits_eval]
      exact hcomp _ (splitLowBits_9_11_lt_p u v)
    simpa [MajOfLTF.weightSum_toThrOfLTF] using
      secp256k1_isValidSecpX_low20_thrOfLTF_weightSum_ge_4 M.toThrOfLTF hM
  have hThS : ∀ (s t : ℕ) (g : Fin s → RealLTF 256),
      (∀ x < Secp256k1.p, evalThSRealLTF t g (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      4 ≤ s := by
    intro s t g hcomp
    exact hDepth2 s ⟨g, (t : ℤ)⟩ fun x hxp => by
      rw [← evalThSRealLTF_eq_depth2Maj]; exact hcomp x hxp
  refine ⟨hDepth2, hThS, fun s g hodd hcomp => ?_⟩
  have h4 := hThS s (s / 2 + 1) g hcomp
  rcases hodd with ⟨k, rfl⟩
  omega

/-! ## Section 3: Full-256-Bit Character-Sum → Unbounded-Weight Single-Key `MAJ_s ∘ LTF` / `signRank` / `UPP` Bridges -/

instance : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩

theorem secp256k1_cubic_add_seven_ne_zero (x : ZMod Secp256k1.p) : x ^ 3 + 7 ≠ 0 := by
  intro h0
  have hx3 : x ^ 3 = (-7 : ZMod Secp256k1.p) := eq_neg_of_add_eq_zero_left h0
  have hsub7 : ((Secp256k1.p - 7 : ℕ) : ZMod Secp256k1.p) = (-7 : ZMod Secp256k1.p) := by
    have hp7 : 7 ≤ Secp256k1.p := by decide
    rw [Nat.cast_sub hp7, ZMod.natCast_self, zero_sub]; norm_num
  have hne7 : (-7 : ZMod Secp256k1.p) ≠ 0 := by
    rw [← hsub7, Ne, ZMod.natCast_eq_zero_iff]; decide
  have hx0 : x ≠ 0 := by
    intro h; rw [h] at hx3
    have h0' : (0 : ZMod Secp256k1.p) = -7 := by simpa using hx3
    exact hne7 h0'.symm
  have hpow1 : (-7 : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 3) = 1 := by
    rw [← hx3, ← pow_mul, show 3 * ((Secp256k1.p - 1) / 3) = Secp256k1.p - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hfuel : (Secp256k1.p - 1) / 3 < 2 ^ 256 := by decide
  have hcast : ((powModFuel 256 (Secp256k1.p - 7) ((Secp256k1.p - 1) / 3) Secp256k1.p : ℕ) :
      ZMod Secp256k1.p) = ((Secp256k1.p - 7 : ℕ) : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 3) :=
    powModFuel_cast_zmod hfuel (dvd_refl Secp256k1.p)
  rw [hsub7, hpow1] at hcast
  have hlt : powModFuel 256 (Secp256k1.p - 7) ((Secp256k1.p - 1) / 3) Secp256k1.p < Secp256k1.p := by decide
  have h1 : powModFuel 256 (Secp256k1.p - 7) ((Secp256k1.p - 1) / 3) Secp256k1.p = 1 := by
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
    exact hval
  have hne : powModFuel 256 (Secp256k1.p - 7) ((Secp256k1.p - 1) / 3) Secp256k1.p ≠ 1 := by decide
  exact hne h1

theorem secp256k1_boolSign_isValidSecpX_eq_neg_legendreSym (x : ℕ) (hx : x < Secp256k1.p) :
    (boolSign (isValidSecpXBool (encodeNat 256 x)) : ℝ) =
      -(legendreSym Secp256k1.p ((x : ℤ) ^ 3 + 7) : ℝ) := by
  have hx256 : x < 2 ^ 256 := hx.trans (by decide : Secp256k1.p < 2 ^ 256)
  rw [isValidSecpXBool, decodeNat_encodeNat 256 x hx256]
  have hne : (((x : ℤ) ^ 3 + 7 : ℤ) : ZMod Secp256k1.p) ≠ 0 := by
    push_cast
    exact secp256k1_cubic_add_seven_ne_zero (x : ZMod Secp256k1.p)
  cases h : isValidSecpXNat x with
  | true =>
    have hiff := (isValidSecpXNat_eq_true_iff x).mp h
    rcases hiff.2 with ⟨y, hy⟩
    rw [WeierstrassCurve.Affine.equation_iff] at hy
    have hsq : IsSquare (((x : ℤ) ^ 3 + 7 : ℤ) : ZMod Secp256k1.p) := by
      refine ⟨y, ?_⟩
      change y ^ 2 + 0 * (x : ZMod Secp256k1.p) * y + 0 * y =
        (x : ZMod Secp256k1.p) ^ 3 + 0 * (x : ZMod Secp256k1.p) ^ 2 + 0 * (x : ZMod Secp256k1.p) + 7 at hy
      push_cast; linear_combination -hy
    have hleg : legendreSym Secp256k1.p ((x : ℤ) ^ 3 + 7) = 1 :=
      (legendreSym.eq_one_iff Secp256k1.p hne).mpr hsq
    simp [boolSign, hleg]
  | false =>
    have hnot : ¬ IsSquare (((x : ℤ) ^ 3 + 7 : ℤ) : ZMod Secp256k1.p) := by
      rintro ⟨y, hy⟩
      have heq : Secp256k1.affCurve.Equation (x : ZMod Secp256k1.p) y := by
        rw [WeierstrassCurve.Affine.equation_iff]
        change y ^ 2 + 0 * (x : ZMod Secp256k1.p) * y + 0 * y =
          (x : ZMod Secp256k1.p) ^ 3 + 0 * (x : ZMod Secp256k1.p) ^ 2 + 0 * (x : ZMod Secp256k1.p) + 7
        push_cast at hy; linear_combination -hy
      have ht := (isValidSecpXNat_eq_true_iff x).mpr ⟨hx, y, heq⟩
      rw [h] at ht; exact Bool.noConfusion ht
    have hleg : legendreSym Secp256k1.p ((x : ℤ) ^ 3 + 7) = -1 :=
      (legendreSym.eq_neg_one_iff Secp256k1.p).mpr hnot
    simp [boolSign, hleg]

theorem hasOpNormLe_of_gram_gershgorin {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (M : Matrix X Y ℝ) (D R : ℝ) (hDR : 0 ≤ D + R)
    (hdiag : ∀ v : Y, ∑ u : X, M u v * M u v ≤ D)
    (hoff : ∀ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |∑ u : X, M u v₁ * M u v₂| ≤ R) :
    HasOpNormLe M (Real.sqrt (D + R)) := by
  refine ⟨Real.sqrt_nonneg _, fun w => ?_⟩
  rw [Real.sq_sqrt hDR]
  let G : Y → Y → ℝ := fun v₁ v₂ => ∑ u : X, M u v₁ * M u v₂
  have hsym : ∀ v₁ v₂, G v₁ v₂ = G v₂ v₁ := fun v₁ v₂ =>
    Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hexpand : (∑ u : X, (∑ v : Y, M u v * w v) ^ 2) =
      ∑ v₁ : Y, ∑ v₂ : Y, G v₁ v₂ * (w v₁ * w v₂) := by
    calc (∑ u : X, (∑ v : Y, M u v * w v) ^ 2)
        = ∑ u : X, (∑ v₁ : Y, M u v₁ * w v₁) * (∑ v₂ : Y, M u v₂ * w v₂) := by simp_rw [sq]
      _ = ∑ u : X, ∑ v₁ : Y, ∑ v₂ : Y, (M u v₁ * M u v₂) * (w v₁ * w v₂) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₂ _ => by ring
      _ = ∑ v₁ : Y, ∑ v₂ : Y, G v₁ v₂ * (w v₁ * w v₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₂ _ => by rw [← Finset.sum_mul]
  rw [hexpand]
  have hsplit : ∀ v₁ : Y,
      (∑ v₂ : Y, G v₁ v₂ * (w v₁ * w v₂)) =
        G v₁ v₁ * w v₁ ^ 2 + ∑ v₂ ∈ Finset.univ.erase v₁, G v₁ v₂ * (w v₁ * w v₂) := fun v₁ => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁), sq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ v₁ : Y, G v₁ v₁ * w v₁ ^ 2) ≤ D * ∑ v₁ : Y, w v₁ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v₁ _ => mul_le_mul_of_nonneg_right (hdiag v₁) (sq_nonneg _)
  have h2 : (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, G v₁ v₂ * (w v₁ * w v₂)) ≤
      R * ∑ v₁ : Y, w v₁ ^ 2 := by
    have hpt : ∀ v₁ v₂ : Y, G v₁ v₂ * (w v₁ * w v₂) ≤
        |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 := fun v₁ v₂ => by
      have hab : |w v₁ * w v₂| ≤ (w v₁ ^ 2 + w v₂ ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w v₁ - w v₂), sq_nonneg (w v₁ + w v₂)]
      calc G v₁ v₂ * (w v₁ * w v₂)
          ≤ |G v₁ v₂ * (w v₁ * w v₂)| := le_abs_self _
        _ = |G v₁ v₂| * |w v₁ * w v₂| := abs_mul _ _
        _ ≤ |G v₁ v₂| * ((w v₁ ^ 2 + w v₂ ^ 2) / 2) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
        _ = |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 := by ring
    have hsym_sum :
        (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2) =
        ∑ v₁ : Y, (∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂|) * w v₁ ^ 2 := by
      have hhalf : ∀ v₁ v₂ : Y, |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 =
          |G v₁ v₂| * w v₁ ^ 2 / 2 + |G v₁ v₂| * w v₂ ^ 2 / 2 := fun _ _ => by ring
      simp_rw [hhalf, Finset.sum_add_distrib]
      have hsecond : (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * w v₂ ^ 2 / 2) =
          ∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * w v₁ ^ 2 / 2 := by
        have hfilt : ∀ (f : Y → Y → ℝ),
            (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, f v₁ v₂) =
            ∑ v₁ : Y, ∑ v₂ : Y, if v₂ ≠ v₁ then f v₁ v₂ else 0 := fun f => by
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext v₂; simp [Finset.mem_erase]
        rw [hfilt, hfilt, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
        by_cases h : v₁ = v₂
        · subst h; simp
        · simp [h, Ne.symm h, hsym v₂ v₁]
      rw [hsecond, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₂ _ => by ring
    calc (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, G v₁ v₂ * (w v₁ * w v₂))
        ≤ ∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 :=
          Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ => hpt v₁ v₂
      _ = ∑ v₁ : Y, (∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂|) * w v₁ ^ 2 := hsym_sum
      _ ≤ ∑ v₁ : Y, R * w v₁ ^ 2 :=
          Finset.sum_le_sum fun v₁ _ => mul_le_mul_of_nonneg_right (hoff v₁) (sq_nonneg _)
      _ = R * ∑ v₁ : Y, w v₁ ^ 2 := by rw [← Finset.mul_sum]
  linarith


theorem secp256k1_unbalanced_gram_master (a b : ℕ) (ha : 1 ≤ a) (hab : a + b ≤ 255)
    (C_pv : ℝ) (hC_nn : 0 ≤ C_pv)
    (hpv : ∀ v₁ v₂ : Fin (2 ^ b), v₁ ≠ v₂ →
      |∑ u : Fin (2 ^ a),
        (legendreSym Secp256k1.p
          ((((u.val + 2 ^ a * v₁.val : ℕ) : ℤ) ^ 3 + 7) *
           (((u.val + 2 ^ a * v₂.val : ℕ) : ℤ) ^ 3 + 7)) : ℝ)| ≤ C_pv) :
    let B := Real.sqrt ((2 : ℝ) ^ a + ((2 ^ b - 1 : ℕ) : ℝ) * C_pv)
    HasOpNormLe (secpSplitSignMatrix a b) B ∧
    Real.sqrt ((2 : ℝ) ^ (a + b)) ≤ (signRank (secpSplitSignMatrix a b) : ℝ) * B ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 256) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < Secp256k1.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 256 x)) = isValidSecpXBool (encodeNat 256 x)) →
      Real.sqrt ((2 : ℝ) ^ (a + b)) ≤
        ((∑ j : Fin s, (wTop j).natAbs : ℕ) : ℝ) * (stairConst (2 ^ b) + 1) * B) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      Real.sqrt ((2 : ℝ) ^ (a + b)) ≤ (s : ℝ) * (stairConst (2 ^ b) + 1) * B) := by
  intro B
  have hlt_p : ∀ (u : Fin (2 ^ a)) (v : Fin (2 ^ b)), u.val + 2 ^ a * v.val < Secp256k1.p := by
    intro u v
    have h1 : u.val + 2 ^ a * v.val < 2 ^ (a + b) := by
      rw [pow_add]
      have hu := u.isLt; have hv := v.isLt; have hp := Nat.two_pow_pos a
      nlinarith
    have h2 : 2 ^ (a + b) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) hab
    have h3 : 2 ^ 255 < Secp256k1.p := by decide
    omega
  have hB : HasOpNormLe (secpSplitSignMatrix a b) B := by
    refine hasOpNormLe_of_gram_gershgorin (secpSplitSignMatrix a b)
      ((2 : ℝ) ^ a) (((2 ^ b - 1 : ℕ) : ℝ) * C_pv) (by positivity) ?_ ?_
    · intro v
      have hsq : ∀ u : Fin (2 ^ a), secpSplitSignMatrix a b u v * secpSplitSignMatrix a b u v = 1 := fun u => by
        rw [← sq]; exact (isSignMatrix_boolSignMatrix _).sq_eq_one u v
      simp [hsq]
    · intro v₁
      have hcard : (Finset.univ.erase v₁).card = 2 ^ b - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_fin]
      calc (∑ v₂ ∈ Finset.univ.erase v₁,
              |∑ u : Fin (2 ^ a), secpSplitSignMatrix a b u v₁ * secpSplitSignMatrix a b u v₂|)
          ≤ ∑ _v₂ ∈ Finset.univ.erase v₁, C_pv := by
            refine Finset.sum_le_sum fun v₂ hv₂ => ?_
            have hne : v₁ ≠ v₂ := (Finset.mem_erase.mp hv₂).1.symm
            have heq : (∑ u : Fin (2 ^ a), secpSplitSignMatrix a b u v₁ * secpSplitSignMatrix a b u v₂) =
                ∑ u : Fin (2 ^ a),
                  (legendreSym Secp256k1.p
                    ((((u.val + 2 ^ a * v₁.val : ℕ) : ℤ) ^ 3 + 7) *
                     (((u.val + 2 ^ a * v₂.val : ℕ) : ℤ) ^ 3 + 7)) : ℝ) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              unfold secpSplitSignMatrix boolSignMatrix splitLowBits
              simp only [Matrix.of_apply, mul_zero, add_zero]
              rw [secp256k1_boolSign_isValidSecpX_eq_neg_legendreSym _ (hlt_p u v₁),
                  secp256k1_boolSign_isValidSecpX_eq_neg_legendreSym _ (hlt_p u v₂),
                  neg_mul_neg, ← Int.cast_mul, ← legendreSym.mul]
            rw [heq]; exact hpv v₁ v₂ hne
        _ = ((2 ^ b - 1 : ℕ) : ℝ) * C_pv := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hcard_eq : (Fintype.card (Fin (2 ^ a)) : ℝ) * (Fintype.card (Fin (2 ^ b)) : ℝ) =
      (2 : ℝ) ^ (a + b) := by simp [pow_add]
  have hSR : Real.sqrt ((2 : ℝ) ^ (a + b)) ≤ (signRank (secpSplitSignMatrix a b) : ℝ) * B := by
    have h := forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix _) hB
    rwa [hcard_eq] at h
  have h1lt : 1 < 2 ^ a := Nat.one_lt_two_pow (by omega)
  have htrue : ∃ (u : Fin (2 ^ a)) (v : Fin (2 ^ b)),
      isValidSecpXBool (splitLowBits a b 256 0 u v) = true :=
    ⟨⟨1, h1lt⟩, ⟨0, Nat.two_pow_pos b⟩, by simpa [splitLowBits] using isValidSecpXBool_one⟩
  have hfalse : ∃ (u : Fin (2 ^ a)) (v : Fin (2 ^ b)),
      isValidSecpXBool (splitLowBits a b 256 0 u v) = false :=
    ⟨⟨0, Nat.two_pow_pos a⟩, ⟨0, Nat.two_pow_pos b⟩, by simpa [splitLowBits] using isValidSecpXBool_zero⟩
  have : Nonempty (Fin (2 ^ b)) := ⟨⟨0, Nat.two_pow_pos b⟩⟩
  refine ⟨hB, hSR, ?_, ?_⟩
  · intro s g wTop θTop hC
    let T := intTopThrToSeparableLowBits a b 0 g wTop θTop
    have hT : ∀ u v, T.eval u v = isValidSecpXBool (splitLowBits a b 256 0 u v) := fun u v => by
      rw [intTopThrToSeparableLowBits_eval]
      unfold splitLowBits
      simpa only [mul_zero, add_zero] using hC (u.val + 2 ^ a * v.val) (hlt_p u v)
    have h := thrOfLTF_weightSum_lower_trig_opNorm_right T _ B hB hT htrue hfalse
    rw [hcard_eq, Fintype.card_fin] at h
    exact h
  · intro s C hC
    let M := depth2MajToSeparableLowBits a b 0 C
    have hM : ∀ u v, M.toThrOfLTF.eval u v = isValidSecpXBool (splitLowBits a b 256 0 u v) := fun u v => by
      rw [MajOfLTF.eval_toThrOfLTF, depth2MajToSeparableLowBits_eval]
      unfold splitLowBits
      simpa only [mul_zero, add_zero] using hC (u.val + 2 ^ a * v.val) (hlt_p u v)
    have h := thrOfLTF_weightSum_lower_trig_opNorm_right M.toThrOfLTF _ B hB hM htrue hfalse
    rw [hcard_eq, Fintype.card_fin, MajOfLTF.weightSum_toThrOfLTF] at h
    exact h

/-- **Unbalanced `(2^200, 2^55)` Weil + Pólya–Vinogradov Single-Key Breakout (No Burgess Needed!):**
Given the standard Weil + Pólya–Vinogradov incomplete character-sum pair bound `≤ 2^144` on the
non-square degree-6 product `((u + 2^200·v₁)³ + 7)((u + 2^200·v₂)³ + 7)`, Gershgorin on the
`2^55 × 2^55` Gram matrix yields `‖M‖_op ≤ √(3/2) · 2^100`, immediately forcing on ONE SINGLE
256-bit Bitcoin key (with ZERO weight restriction on bottom `RealLTF` gates!):
- `signRank > 150,000,000`,
- `UPP ≥ 28` bits,
- unbounded-weight `THR_W ∘ RealLTF` top-gate `ℓ₁` weight sum `> 5,000,000`,
- unbounded-weight `Depth2MajCircuit 256 s` width `s > 5,000,000`. -/
theorem secp256k1_unbalanced_200_55_weil_pv_floors
    (hpv : ∀ v₁ v₂ : Fin (2 ^ 55), v₁ ≠ v₂ →
      |∑ u : Fin (2 ^ 200),
        (legendreSym Secp256k1.p
          ((((u.val + 2 ^ 200 * v₁.val : ℕ) : ℤ) ^ 3 + 7) *
           (((u.val + 2 ^ 200 * v₂.val : ℕ) : ℤ) ^ 3 + 7)) : ℝ)| ≤ (2 : ℝ) ^ 144) :
    150000000 < signRank (secpSplitSignMatrix 200 55) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 200)) (Fin (2 ^ 55)),
      P.Computes (fun u v => isValidSecpXBool (splitLowBits 200 55 256 0 u v)) → 28 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 256) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < Secp256k1.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 256 x)) = isValidSecpXBool (encodeNat 256 x)) →
      5000000 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      5000000 < s) := by
  obtain ⟨_, hSR, hThr, hMaj⟩ := secp256k1_unbalanced_gram_master 200 55 (by decide) (by decide)
    ((2 : ℝ) ^ 144) (by positivity) hpv
  set B : ℝ := Real.sqrt ((2 : ℝ) ^ 200 + ((2 ^ 55 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ 144)
  have hB_le : B ≤ Real.sqrt ((3 / 2 : ℝ) * (2 : ℝ) ^ 200) := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : ((2 ^ 55 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 55 := by exact_mod_cast Nat.sub_le (2 ^ 55) 1
    have h2 : ((2 ^ 55 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ 144 ≤ (2 : ℝ) ^ 55 * (2 : ℝ) ^ 144 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hpow : (2 : ℝ) ^ 55 * (2 : ℝ) ^ 144 = (1 / 2 : ℝ) * (2 : ℝ) ^ 200 := by norm_num
    linarith
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hSR_gt : 150000000 < signRank (secpSplitSignMatrix 200 55) := by
    by_contra hle
    have hd : (signRank (secpSplitSignMatrix 200 55) : ℝ) ≤ 150000000 := by exact_mod_cast (not_lt.mp hle)
    have h1 : Real.sqrt ((2 : ℝ) ^ 255) ≤ (150000000 : ℝ) * Real.sqrt ((3 / 2 : ℝ) * (2 : ℝ) ^ 200) := by
      calc Real.sqrt ((2 : ℝ) ^ 255)
          ≤ (signRank (secpSplitSignMatrix 200 55) : ℝ) * B := hSR
        _ ≤ 150000000 * Real.sqrt ((3 / 2 : ℝ) * (2 : ℝ) ^ 200) :=
            mul_le_mul hd hB_le hB_nn (by norm_num)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hcontra : (150000000 : ℝ) ^ 2 * ((3 / 2 : ℝ) * (2 : ℝ) ^ 200) < (2 : ℝ) ^ 255 := by
      have : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 55 * (2 : ℝ) ^ 200 := by norm_num
      rw [this]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ 200 := by positivity
      have hnum : (150000000 : ℝ) ^ 2 * (3 / 2 : ℝ) < (2 : ℝ) ^ 55 := by norm_num
      nlinarith
    linarith
  have hW_gt : ∀ W : ℕ, Real.sqrt ((2 : ℝ) ^ 255) ≤ (W : ℝ) * (stairConst (2 ^ 55) + 1) * B →
      5000000 < W := by
    intro W hW
    have hsc : stairConst (2 ^ 55) + 1 ≤ 27 := by linarith [stairConst_2pow55_le]
    have hsc_nn : 0 ≤ stairConst (2 ^ 55) + 1 := by
      unfold stairConst
      have : 0 ≤ ∑ r ∈ Finset.range (2 ^ 55),
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 ^ 55 : ℕ) : ℝ))) :=
        Finset.sum_nonneg fun r hr => (one_div_pos.mpr (sin_odd_angle_pos (Finset.mem_range.mp hr))).le
      positivity
    by_contra hle
    have hWR : (W : ℝ) ≤ 5000000 := by exact_mod_cast (not_lt.mp hle)
    have h1 : Real.sqrt ((2 : ℝ) ^ 255) ≤ (5000000 : ℝ) * 27 * Real.sqrt ((3 / 2 : ℝ) * (2 : ℝ) ^ 200) := by
      calc Real.sqrt ((2 : ℝ) ^ 255)
          ≤ (W : ℝ) * (stairConst (2 ^ 55) + 1) * B := hW
        _ ≤ (5000000 * 27) * Real.sqrt ((3 / 2 : ℝ) * (2 : ℝ) ^ 200) :=
            mul_le_mul (mul_le_mul hWR hsc hsc_nn (by norm_num)) hB_le hB_nn (by norm_num)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hcontra : ((5000000 : ℝ) * 27) ^ 2 * ((3 / 2 : ℝ) * (2 : ℝ) ^ 200) < (2 : ℝ) ^ 255 := by
      have : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 55 * (2 : ℝ) ^ 200 := by norm_num
      rw [this]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ 200 := by positivity
      have hnum : ((5000000 : ℝ) * 27) ^ 2 * (3 / 2 : ℝ) < (2 : ℝ) ^ 55 := by norm_num
      nlinarith
    linarith
  refine ⟨hSR_gt, ?_, fun s g wTop θTop hC => hW_gt _ (hThr s g wTop θTop hC),
    fun s C hC => hW_gt _ (hMaj s C hC)⟩
  intro P hP
  have hle := (upp_signRank_le P _ hP).1.trans (upp_signRank_le P _ hP).2
  have hgt : 2 ^ 27 < 2 ^ P.depth := lt_of_lt_of_le (by omega : 2 ^ 27 < 150000000) (hSR_gt.le.trans hle)
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
  omega

theorem hasOpNormLe_of_fourthMoment {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h4 : ∑ u₁ : X, ∑ u₂ : X, (∑ v : Y, M u₁ v * M u₂ v) ^ 2 ≤ B ^ 4) :
    HasOpNormLe M B := by
  rw [← hasOpNormLe_transpose_iff]
  refine ⟨hB, fun x => ?_⟩
  let G : X → X → ℝ := fun u₁ u₂ => ∑ v : Y, M u₁ v * M u₂ v
  have hexp : (∑ v : Y, (∑ u : X, Mᵀ v u * x u) ^ 2) =
      ∑ p : X × X, G p.1 p.2 * (x p.1 * x p.2) := by
    rw [Fintype.sum_prod_type]
    calc (∑ v : Y, (∑ u : X, Mᵀ v u * x u) ^ 2)
        = ∑ v : Y, (∑ u₁ : X, M u₁ v * x u₁) * (∑ u₂ : X, M u₂ v * x u₂) := by
            simp_rw [sq, Matrix.transpose_apply]
      _ = ∑ v : Y, ∑ u₁ : X, ∑ u₂ : X, (M u₁ v * M u₂ v) * (x u₁ * x u₂) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u₂ _ => by ring
      _ = ∑ u₁ : X, ∑ u₂ : X, G u₁ u₂ * (x u₁ * x u₂) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u₂ _ => by rw [← Finset.sum_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (X × X))
    (fun p => G p.1 p.2) (fun p => x p.1 * x p.2)
  have hGsq : (∑ p : X × X, G p.1 p.2 ^ 2) ≤ B ^ 4 := by
    rw [Fintype.sum_prod_type]; exact h4
  have hxsq : (∑ p : X × X, (x p.1 * x p.2) ^ 2) = (∑ u : X, x u ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ => by ring
  have hnn_rhs : 0 ≤ B ^ 2 * ∑ u : X, x u ^ 2 :=
    mul_nonneg (sq_nonneg B) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq_le : (∑ v : Y, (∑ u : X, Mᵀ v u * x u) ^ 2) ^ 2 ≤ (B ^ 2 * ∑ u : X, x u ^ 2) ^ 2 := by
    rw [hexp]
    calc (∑ p : X × X, G p.1 p.2 * (x p.1 * x p.2)) ^ 2
        ≤ (∑ p : X × X, G p.1 p.2 ^ 2) * (∑ p : X × X, (x p.1 * x p.2) ^ 2) := hcs
      _ ≤ B ^ 4 * (∑ u : X, x u ^ 2) ^ 2 := by
          rw [hxsq]
          exact mul_le_mul_of_nonneg_right hGsq (sq_nonneg _)
      _ = (B ^ 2 * ∑ u : X, x u ^ 2) ^ 2 := by ring
  exact le_of_sq_le_sq hsq_le hnn_rhs

theorem hasOpNormLe_of_pair_corr_fourthMoment {N K : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (hM : IsSignMatrix M)
    (bad : Fin N → Finset (Fin N)) (hbad : ∀ u₁, (bad u₁).card ≤ K)
    (C_pair : ℝ)
    (hcorr : ∀ u₁ u₂ : Fin N, u₂ ≠ u₁ → u₂ ∉ bad u₁ → |∑ v : Fin N, M u₁ v * M u₂ v| ≤ C_pair) :
    HasOpNormLe M (Real.sqrt (Real.sqrt ((N : ℝ) ^ 3 + (K : ℝ) * (N : ℝ) ^ 3 + (N : ℝ) ^ 2 * C_pair ^ 2))) := by
  have hB4_nn : 0 ≤ (N : ℝ) ^ 3 + (K : ℝ) * (N : ℝ) ^ 3 + (N : ℝ) ^ 2 * C_pair ^ 2 := by positivity
  refine hasOpNormLe_of_fourthMoment M _ (Real.sqrt_nonneg _) ?_
  have hpow4 : (Real.sqrt (Real.sqrt ((N : ℝ) ^ 3 + (K : ℝ) * (N : ℝ) ^ 3 + (N : ℝ) ^ 2 * C_pair ^ 2))) ^ 4 =
      (N : ℝ) ^ 3 + (K : ℝ) * (N : ℝ) ^ 3 + (N : ℝ) ^ 2 * C_pair ^ 2 := by
    have hsq2 : ∀ z : ℝ, z ^ 4 = (z ^ 2) ^ 2 := fun z => by ring
    rw [hsq2, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hB4_nn]
  rw [hpow4]
  have htriv : ∀ u₁ u₂ : Fin N, (∑ v : Fin N, M u₁ v * M u₂ v) ^ 2 ≤ (N : ℝ) ^ 2 := by
    intro u₁ u₂
    have habs : |∑ v : Fin N, M u₁ v * M u₂ v| ≤ (N : ℝ) := by
      calc |∑ v : Fin N, M u₁ v * M u₂ v|
          ≤ ∑ v : Fin N, |M u₁ v * M u₂ v| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _v : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun v _ => by
            rw [abs_mul, hM.abs_eq_one, hM.abs_eq_one, mul_one]
        _ = (N : ℝ) := by simp
    have := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs] at this
  have hrow : ∀ u₁ : Fin N,
      (∑ u₂ : Fin N, (∑ v : Fin N, M u₁ v * M u₂ v) ^ 2) ≤
        (N : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) * C_pair ^ 2 := by
    intro u₁
    have hsplit : ∀ u₂ : Fin N,
        (∑ v : Fin N, M u₁ v * M u₂ v) ^ 2 ≤
        (if u₂ = u₁ then (N : ℝ) ^ 2 else 0) +
        (if u₂ ∈ bad u₁ then (N : ℝ) ^ 2 else 0) +
        C_pair ^ 2 := by
      intro u₂
      by_cases heq : u₂ = u₁
      · subst heq; simp only [↓reduceIte]; have := htriv u₂ u₂; split_ifs <;> nlinarith [sq_nonneg (N : ℝ), sq_nonneg C_pair]
      · by_cases hmem : u₂ ∈ bad u₁
        · simp only [heq, hmem, ↓reduceIte, zero_add]; have := htriv u₁ u₂; nlinarith [sq_nonneg C_pair]
        · simp only [heq, hmem, ↓reduceIte, zero_add]
          have hc := hcorr u₁ u₂ heq hmem
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hc 2
          rwa [sq_abs] at hsq
    calc (∑ u₂ : Fin N, (∑ v : Fin N, M u₁ v * M u₂ v) ^ 2)
        ≤ ∑ u₂ : Fin N, ((if u₂ = u₁ then (N : ℝ) ^ 2 else 0) +
            (if u₂ ∈ bad u₁ then (N : ℝ) ^ 2 else 0) + C_pair ^ 2) :=
          Finset.sum_le_sum fun u₂ _ => hsplit u₂
      _ = (N : ℝ) ^ 2 + ((bad u₁).card : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) * C_pair ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) * C_pair ^ 2 := by
          have hk : ((bad u₁).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hbad u₁
          nlinarith [sq_nonneg (N : ℝ)]
  calc (∑ u₁ : Fin N, ∑ u₂ : Fin N, (∑ v : Fin N, M u₁ v * M u₂ v) ^ 2)
      ≤ ∑ _u₁ : Fin N, ((N : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) * C_pair ^ 2) :=
        Finset.sum_le_sum fun u₁ _ => hrow u₁
    _ = (N : ℝ) ^ 3 + (K : ℝ) * (N : ℝ) ^ 3 + (N : ℝ) ^ 2 * C_pair ^ 2 := by
        simp [Finset.sum_const]; ring

private theorem legendreSym_abs_le_one (p : ℕ) [Fact (Nat.Prime p)] (z : ℤ) :
    |(legendreSym p z : ℝ)| ≤ 1 := by
  by_cases hz : (z : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p z).mpr hz]; simp
  · rcases legendreSym.eq_one_or_neg_one p hz with h | h <;> simp [h]

theorem secp256k1_balanced_128_master {K : ℕ}
    (bad : Fin (2 ^ 128) → Finset (Fin (2 ^ 128))) (hbad : ∀ u₁, (bad u₁).card ≤ K)
    (C_pair : ℝ)
    (hcorr : ∀ u₁ u₂ : Fin (2 ^ 128), u₂ ≠ u₁ → u₂ ∉ bad u₁ →
      |∑ v : Fin (2 ^ 128),
        (legendreSym Secp256k1.p
          ((((u₁.val + 2 ^ 128 * v.val : ℕ) : ℤ) ^ 3 + 7) *
           (((u₂.val + 2 ^ 128 * v.val : ℕ) : ℤ) ^ 3 + 7)) : ℝ)| ≤ C_pair) :
    let N : ℝ := (2 : ℝ) ^ 128
    let B := Real.sqrt (Real.sqrt (N ^ 3 + (K : ℝ) * N ^ 3 + N ^ 2 * (C_pair + 2) ^ 2))
    HasOpNormLe (secpSplitSignMatrix 128 128) B ∧
    N ≤ (signRank (secpSplitSignMatrix 128 128) : ℝ) * B ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 256 s),
      (∀ x : Cube 256, C.eval x = isValidSecpXBool x) →
      N ≤ (s : ℝ) * (stairConst (2 ^ 128) + 1) * B) := by
  intro N B
  have hM_corr : ∀ u₁ u₂ : Fin (2 ^ 128), u₂ ≠ u₁ → u₂ ∉ bad u₁ →
      |∑ v : Fin (2 ^ 128), secpSplitSignMatrix 128 128 u₁ v * secpSplitSignMatrix 128 128 u₂ v| ≤
        C_pair + 2 := by
    intro u₁ u₂ hne hnb
    let vLast : Fin (2 ^ 128) := ⟨2 ^ 128 - 1, by decide⟩
    let chiProd : Fin (2 ^ 128) → ℝ := fun v =>
      (legendreSym Secp256k1.p
        ((((u₁.val + 2 ^ 128 * v.val : ℕ) : ℤ) ^ 3 + 7) *
         (((u₂.val + 2 ^ 128 * v.val : ℕ) : ℤ) ^ 3 + 7)) : ℝ)
    have hagree : ∀ v : Fin (2 ^ 128), v ≠ vLast →
        secpSplitSignMatrix 128 128 u₁ v * secpSplitSignMatrix 128 128 u₂ v = chiProd v := by
      intro v hv
      have hv_lt : v.val < 2 ^ 128 - 1 := by
        have h1 : v.val ≠ 2 ^ 128 - 1 := fun h => hv (Fin.ext h)
        have h2 := v.isLt; omega
      have hlt_p : ∀ u : Fin (2 ^ 128), u.val + 2 ^ 128 * v.val < Secp256k1.p := fun u => by
        have hu := u.isLt
        have htop : 2 ^ 128 + 2 ^ 128 * (2 ^ 128 - 2) < Secp256k1.p := by decide
        have hv2 : v.val ≤ 2 ^ 128 - 2 := by omega
        have hmul : 2 ^ 128 * v.val ≤ 2 ^ 128 * (2 ^ 128 - 2) := Nat.mul_le_mul_left _ hv2
        omega
      unfold secpSplitSignMatrix boolSignMatrix splitLowBits
      simp only [Matrix.of_apply, mul_zero, add_zero]
      rw [secp256k1_boolSign_isValidSecpX_eq_neg_legendreSym _ (hlt_p u₁),
          secp256k1_boolSign_isValidSecpX_eq_neg_legendreSym _ (hlt_p u₂),
          neg_mul_neg, ← Int.cast_mul, ← legendreSym.mul]
    have hdiff : (∑ v : Fin (2 ^ 128), secpSplitSignMatrix 128 128 u₁ v * secpSplitSignMatrix 128 128 u₂ v) -
        (∑ v : Fin (2 ^ 128), chiProd v) =
        secpSplitSignMatrix 128 128 u₁ vLast * secpSplitSignMatrix 128 128 u₂ vLast - chiProd vLast := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single vLast]
      · intro v _ hv; rw [hagree v hv, sub_self]
      · intro h; exact absurd (Finset.mem_univ vLast) h
    have hlast_le : |secpSplitSignMatrix 128 128 u₁ vLast * secpSplitSignMatrix 128 128 u₂ vLast - chiProd vLast| ≤ 2 := by
      have h1 : |secpSplitSignMatrix 128 128 u₁ vLast * secpSplitSignMatrix 128 128 u₂ vLast| = 1 := by
        unfold secpSplitSignMatrix
        rw [abs_mul, (isSignMatrix_boolSignMatrix _).abs_eq_one, (isSignMatrix_boolSignMatrix _).abs_eq_one, mul_one]
      have h2 : |chiProd vLast| ≤ 1 := legendreSym_abs_le_one Secp256k1.p _
      calc |secpSplitSignMatrix 128 128 u₁ vLast * secpSplitSignMatrix 128 128 u₂ vLast - chiProd vLast|
          ≤ |secpSplitSignMatrix 128 128 u₁ vLast * secpSplitSignMatrix 128 128 u₂ vLast| + |chiProd vLast| :=
            abs_sub _ _
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
    have hc := hcorr u₁ u₂ hne hnb
    have htri : |∑ v : Fin (2 ^ 128), secpSplitSignMatrix 128 128 u₁ v * secpSplitSignMatrix 128 128 u₂ v| ≤
        |∑ v : Fin (2 ^ 128), chiProd v| +
        |(∑ v : Fin (2 ^ 128), secpSplitSignMatrix 128 128 u₁ v * secpSplitSignMatrix 128 128 u₂ v) -
          (∑ v : Fin (2 ^ 128), chiProd v)| := by
      have := abs_add_le (∑ v : Fin (2 ^ 128), chiProd v)
        ((∑ v : Fin (2 ^ 128), secpSplitSignMatrix 128 128 u₁ v * secpSplitSignMatrix 128 128 u₂ v) -
          (∑ v : Fin (2 ^ 128), chiProd v))
      simpa using this
    rw [hdiff] at htri
    linarith
  have hcastN : ((2 ^ 128 : ℕ) : ℝ) = N := by norm_num [N]
  have hB : HasOpNormLe (secpSplitSignMatrix 128 128) B := by
    have h := hasOpNormLe_of_pair_corr_fourthMoment (secpSplitSignMatrix 128 128)
      (isSignMatrix_boolSignMatrix _) bad hbad (C_pair + 2) hM_corr
    rwa [hcastN] at h
  have hcard_sqrt : Real.sqrt ((Fintype.card (Fin (2 ^ 128)) : ℝ) * (Fintype.card (Fin (2 ^ 128)) : ℝ)) = N := by
    rw [Fintype.card_fin, hcastN]
    exact Real.sqrt_mul_self (by positivity)
  have hSR : N ≤ (signRank (secpSplitSignMatrix 128 128) : ℝ) * B := by
    have h := forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix _) hB
    rwa [hcard_sqrt] at h
  have htrue : ∃ (u v : Fin (2 ^ 128)), isValidSecpXBool (splitLowBits 128 128 256 0 u v) = true :=
    ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by simpa [splitLowBits] using isValidSecpXBool_one⟩
  have hfalse : ∃ (u v : Fin (2 ^ 128)), isValidSecpXBool (splitLowBits 128 128 256 0 u v) = false :=
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by simpa [splitLowBits] using isValidSecpXBool_zero⟩
  refine ⟨hB, hSR, fun s C hC => ?_⟩
  let M := depth2MajToSeparableLowBits 128 128 0 C
  have hM : ∀ u v, M.toThrOfLTF.eval u v = isValidSecpXBool (splitLowBits 128 128 256 0 u v) := fun u v => by
    rw [MajOfLTF.eval_toThrOfLTF, depth2MajToSeparableLowBits_eval, hC]
  have h := thrOfLTF_weightSum_lower_trig_opNorm M.toThrOfLTF _ B hB hM htrue hfalse
  rw [hcard_sqrt, Fintype.card_fin, MajOfLTF.weightSum_toThrOfLTF] at h
  exact h

theorem secp256k1_balanced_128_burgess_r2_floors
    (hcorr : ∀ u₁ u₂ : Fin (2 ^ 128), u₂ ≠ u₁ →
      |∑ v : Fin (2 ^ 128),
        (legendreSym Secp256k1.p
          ((((u₁.val + 2 ^ 128 * v.val : ℕ) : ℤ) ^ 3 + 7) *
           (((u₂.val + 2 ^ 128 * v.val : ℕ) : ℤ) ^ 3 + 7)) : ℝ)| ≤ (2 : ℝ) ^ 112) :
    255 < signRank (secpSplitSignMatrix 128 128) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 128)) (Fin (2 ^ 128)),
      P.Computes (fun u v => isValidSecpXBool (splitLowBits 128 128 256 0 u v)) → 8 ≤ P.depth) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 256 s),
      (∀ x : Cube 256, C.eval x = isValidSecpXBool x) → 5 ≤ s) := by
  obtain ⟨_, hSR, hMaj⟩ := secp256k1_balanced_128_master (K := 0) (fun _ => ∅) (fun _ => by simp)
    ((2 : ℝ) ^ 112) (fun u₁ u₂ hne _ => hcorr u₁ u₂ hne)
  set N : ℝ := (2 : ℝ) ^ 128
  set B := Real.sqrt (Real.sqrt (N ^ 3 + ((0 : ℕ) : ℝ) * N ^ 3 + N ^ 2 * ((2 : ℝ) ^ 112 + 2) ^ 2))
  have hB_lt : B < (256 / 255 : ℝ) * (2 : ℝ) ^ 120 := by
    have hpow4 : (N ^ 3 + ((0 : ℕ) : ℝ) * N ^ 3 + N ^ 2 * ((2 : ℝ) ^ 112 + 2) ^ 2) <
        (((256 / 255 : ℝ) * (2 : ℝ) ^ 120) ^ 2) ^ 2 := by dsimp [N]; norm_num
    have h1 : Real.sqrt (N ^ 3 + ((0 : ℕ) : ℝ) * N ^ 3 + N ^ 2 * ((2 : ℝ) ^ 112 + 2) ^ 2) <
        ((256 / 255 : ℝ) * (2 : ℝ) ^ 120) ^ 2 := by
      rw [Real.sqrt_lt' (by positivity)]; exact hpow4
    dsimp [B]; rw [Real.sqrt_lt' (by positivity)]; exact h1
  have hSR_gt : 255 < signRank (secpSplitSignMatrix 128 128) := by
    by_contra hle
    have hd : (signRank (secpSplitSignMatrix 128 128) : ℝ) ≤ 255 := by exact_mod_cast (not_lt.mp hle)
    have h1 : (2 : ℝ) ^ 128 < (255 : ℝ) * ((256 / 255 : ℝ) * (2 : ℝ) ^ 120) := by
      calc (2 : ℝ) ^ 128
          ≤ (signRank (secpSplitSignMatrix 128 128) : ℝ) * B := hSR
        _ ≤ 255 * B := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
        _ < 255 * ((256 / 255 : ℝ) * (2 : ℝ) ^ 120) := mul_lt_mul_of_pos_left hB_lt (by norm_num)
    norm_num at h1
  refine ⟨hSR_gt, ?_, ?_⟩
  · intro P hP
    have hle := (upp_signRank_le P _ hP).1.trans (upp_signRank_le P _ hP).2
    have hgt : 2 ^ 7 < 2 ^ P.depth := lt_of_lt_of_le (by decide : 2 ^ 7 < 256) (hSR_gt.trans_le hle)
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
    omega
  · intro s C hC
    have hm := hMaj s C hC
    have hsc : stairConst (2 ^ 128) + 1 ≤ 59 := by linarith [stairConst_2pow128_le]
    by_contra hle
    have hs : (s : ℝ) ≤ 4 := by exact_mod_cast (show s ≤ 4 by omega)
    have hsc_nn : 0 ≤ stairConst (2 ^ 128) + 1 := by
      unfold stairConst
      have : 0 ≤ ∑ r ∈ Finset.range (2 ^ 128),
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 ^ 128 : ℕ) : ℝ))) :=
        Finset.sum_nonneg fun r hr => (one_div_pos.mpr (sin_odd_angle_pos (Finset.mem_range.mp hr))).le
      positivity
    have h1 : (2 : ℝ) ^ 128 ≤ 4 * 59 * ((256 / 255 : ℝ) * (2 : ℝ) ^ 120) := by
      calc (2 : ℝ) ^ 128 ≤ (s : ℝ) * (stairConst (2 ^ 128) + 1) * B := hm
        _ ≤ (4 * 59) * ((256 / 255 : ℝ) * (2 : ℝ) ^ 120) :=
            mul_le_mul (mul_le_mul hs hsc hsc_nn (by norm_num)) hB_lt.le (Real.sqrt_nonneg _) (by norm_num)
    norm_num at h1

theorem secp256k1_balanced_128_quarter_saving_floors
    (hcorr : ∀ u₁ u₂ : Fin (2 ^ 128), u₂ ≠ u₁ →
      |∑ v : Fin (2 ^ 128),
        (legendreSym Secp256k1.p
          ((((u₁.val + 2 ^ 128 * v.val : ℕ) : ℤ) ^ 3 + 7) *
           (((u₂.val + 2 ^ 128 * v.val : ℕ) : ℤ) ^ 3 + 7)) : ℝ)| ≤ (2 : ℝ) ^ 98) :
    2 ^ 14 < signRank (secpSplitSignMatrix 128 128) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 128)) (Fin (2 ^ 128)),
      P.Computes (fun u v => isValidSecpXBool (splitLowBits 128 128 256 0 u v)) → 15 ≤ P.depth) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 256 s),
      (∀ x : Cube 256, C.eval x = isValidSecpXBool x) → 512 ≤ s) := by
  obtain ⟨_, hSR, hMaj⟩ := secp256k1_balanced_128_master (K := 0) (fun _ => ∅) (fun _ => by simp)
    ((2 : ℝ) ^ 98) (fun u₁ u₂ hne _ => hcorr u₁ u₂ hne)
  set N : ℝ := (2 : ℝ) ^ 128
  set B := Real.sqrt (Real.sqrt (N ^ 3 + ((0 : ℕ) : ℝ) * N ^ 3 + N ^ 2 * ((2 : ℝ) ^ 98 + 2) ^ 2))
  have hB_lt : B < (101 / 100 : ℝ) * (2 : ℝ) ^ 113 := by
    have hpow4 : (N ^ 3 + ((0 : ℕ) : ℝ) * N ^ 3 + N ^ 2 * ((2 : ℝ) ^ 98 + 2) ^ 2) <
        (((101 / 100 : ℝ) * (2 : ℝ) ^ 113) ^ 2) ^ 2 := by dsimp [N]; norm_num
    have h1 : Real.sqrt (N ^ 3 + ((0 : ℕ) : ℝ) * N ^ 3 + N ^ 2 * ((2 : ℝ) ^ 98 + 2) ^ 2) <
        ((101 / 100 : ℝ) * (2 : ℝ) ^ 113) ^ 2 := by
      rw [Real.sqrt_lt' (by positivity)]; exact hpow4
    dsimp [B]; rw [Real.sqrt_lt' (by positivity)]; exact h1
  have hSR_gt : 2 ^ 14 < signRank (secpSplitSignMatrix 128 128) := by
    by_contra hle
    have hd : (signRank (secpSplitSignMatrix 128 128) : ℝ) ≤ (2 : ℝ) ^ 14 := by exact_mod_cast (not_lt.mp hle)
    have h1 : (2 : ℝ) ^ 128 ≤ (2 : ℝ) ^ 14 * ((101 / 100 : ℝ) * (2 : ℝ) ^ 113) :=
      hSR.trans (mul_le_mul hd hB_lt.le (Real.sqrt_nonneg _) (by positivity))
    norm_num at h1
  refine ⟨hSR_gt, ?_, ?_⟩
  · intro P hP
    have hle := (upp_signRank_le P _ hP).1.trans (upp_signRank_le P _ hP).2
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_lt_of_le hSR_gt hle)
    omega
  · intro s C hC
    have hm := hMaj s C hC
    have hsc : stairConst (2 ^ 128) + 1 ≤ 59 := by linarith [stairConst_2pow128_le]
    by_contra hle
    have hs : (s : ℝ) ≤ 511 := by exact_mod_cast (show s ≤ 511 by omega)
    have hsc_nn : 0 ≤ stairConst (2 ^ 128) + 1 := by
      unfold stairConst
      have : 0 ≤ ∑ r ∈ Finset.range (2 ^ 128),
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 ^ 128 : ℕ) : ℝ))) :=
        Finset.sum_nonneg fun r hr => (one_div_pos.mpr (sin_odd_angle_pos (Finset.mem_range.mp hr))).le
      positivity
    have h1 : (2 : ℝ) ^ 128 ≤ 511 * 59 * ((101 / 100 : ℝ) * (2 : ℝ) ^ 113) :=
      hm.trans (mul_le_mul (mul_le_mul hs hsc hsc_nn (by norm_num)) hB_lt.le (Real.sqrt_nonneg _) (by norm_num))
    norm_num at h1

/-! ## Section 4: Honest Scope & Single-Clock / Anomalous `n = p` Contrast (Paul's Loophole Test!) -/

def splitModAffineLSB (p mul off a b : ℕ) (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) : Bool :=
  decide (((mul * (u.val + 2 ^ a * v.val) + off) % p) % 2 = 1)

theorem splitModAffineLSB_eq_modAffineLSB (p mul off a b n : ℕ) (hab : a + b ≤ n)
    (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) :
    splitModAffineLSB p mul off a b u v = modAffineLSB p mul off (splitLowBits a b n 0 u v) := by
  unfold splitModAffineLSB modAffineLSB splitLowBits
  have hlt : u.val + 2 ^ a * v.val + 2 ^ (a + b) * 0 < 2 ^ n := by
    simp only [mul_zero, add_zero]
    have h1 : u.val + 2 ^ a * v.val < 2 ^ (a + b) := by
      rw [pow_add]; have hu := u.isLt; have hv := v.isLt; have hp := Nat.two_pow_pos a; nlinarith
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) hab)
  rw [decodeNat_encodeNat n _ hlt, mul_zero, add_zero]

private theorem odd_mod_add_parity {p : ℕ} (hp : Odd p) (α β : ℕ) (hα : α < p) (hβ : β < p) :
    ((α + β) % p) % 2 = 1 ↔
      ((α % 2 = 1) ≠ (β % 2 = 1)) ≠ (p ≤ α + β) := by
  rcases hp with ⟨k, rfl⟩
  by_cases hwrap : 2 * k + 1 ≤ α + β
  · have hmod : (α + β) % (2 * k + 1) = α + β - (2 * k + 1) := by
      rw [Nat.mod_eq_sub_mod hwrap, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases h1 : α % 2 = 1 <;> by_cases h2 : β % 2 = 1 <;> simp [hwrap, h1, h2] <;> omega
  · have hmod : (α + β) % (2 * k + 1) = α + β := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases h1 : α % 2 = 1 <;> by_cases h2 : β % 2 = 1 <;> simp [hwrap, h1, h2] <;> omega

theorem modAffineLSB_split_signRank_le_2 {p : ℕ} (hp : Odd p) (mul off a b : ℕ) :
    signRank (boolSignMatrix (splitModAffineLSB p mul off a b)) ≤ 2 := by
  have hp_pos : 0 < p := by rcases hp with ⟨k, rfl⟩; omega
  let α : Fin (2 ^ a) → ℕ := fun u => (mul * u.val + off) % p
  let β : Fin (2 ^ b) → ℕ := fun v => (mul * (2 ^ a * v.val)) % p
  let sA : Fin (2 ^ a) → ℝ := fun u => if α u % 2 = 1 then -1 else 1
  let sB : Fin (2 ^ b) → ℝ := fun v => if β v % 2 = 1 then -1 else 1
  let U : Fin (2 ^ a) → Fin 2 → ℝ := fun u i =>
    if i.val = 0 then sA u * ((p : ℝ) - 1 / 2 - (α u : ℝ)) else sA u * (-1)
  let V : Fin (2 ^ b) → Fin 2 → ℝ := fun v i =>
    if i.val = 0 then sB v else sB v * (β v : ℝ)
  refine signRank_le_of_signRealizes (u := U) (v := V) fun u v => ?_
  have hsum : (∑ i : Fin 2, U u i * V v i) =
      sA u * sB v * ((p : ℝ) - 1 / 2 - (α u : ℝ) - (β v : ℝ)) := by
    rw [Fin.sum_univ_two]; dsimp [U, V]; ring
  rw [hsum]
  have hmod_eq : (mul * (u.val + 2 ^ a * v.val) + off) % p = (α u + β v) % p := by
    have : mul * (u.val + 2 ^ a * v.val) + off = (mul * u.val + off) + mul * (2 ^ a * v.val) := by ring
    rw [this, Nat.add_mod]
  have hpar := odd_mod_add_parity hp (α u) (β v) (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos)
  unfold boolSignMatrix splitModAffineLSB boolSign
  simp only [Matrix.of_apply, hmod_eq]
  by_cases hwrap : p ≤ α u + β v
  · have hneg : (p : ℝ) - 1 / 2 - (α u : ℝ) - (β v : ℝ) ≤ -1 / 2 := by
      have : (p : ℝ) ≤ (α u : ℝ) + (β v : ℝ) := by exact_mod_cast hwrap
      linarith
    by_cases ha : α u % 2 = 1 <;> by_cases hb : β v % 2 = 1 <;>
      simp [hpar, hwrap, ha, hb, sA, sB] <;> nlinarith
  · have hpos : (1 / 2 : ℝ) ≤ (p : ℝ) - 1 / 2 - (α u : ℝ) - (β v : ℝ) := by
      have : (α u : ℝ) + (β v : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show α u + β v + 1 ≤ p by omega)
      linarith
    by_cases ha : α u % 2 = 1 <;> by_cases hb : β v % 2 = 1 <;>
      simp [hpar, hwrap, ha, hb, sA, sB] <;> nlinarith

theorem modAffineLSB_split_upp_le_3 {p : ℕ} (hp : Odd p) (mul off a b : ℕ) :
    ∃ P : UPPProtocol (Fin (2 ^ a)) (Fin (2 ^ b)),
      P.depth = 3 ∧ P.Computes (splitModAffineLSB p mul off a b) := by
  have hp_pos : 0 < p := by rcases hp with ⟨k, rfl⟩; omega
  have hp_R : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let α : Fin (2 ^ a) → ℕ := fun u => (mul * u.val + off) % p
  let β : Fin (2 ^ b) → ℕ := fun v => (mul * (2 ^ a * v.val)) % p
  let sA : Fin (2 ^ a) → ℝ := fun u => if α u % 2 = 1 then -1 else 1
  let sB : Fin (2 ^ b) → ℝ := fun v => if β v % 2 = 1 then -1 else 1
  let pL : Fin (2 ^ a) → ℝ := fun u => (1 + sA u * ((p : ℝ) - 1 / 2 - (α u : ℝ)) / (p : ℝ)) / 2
  let qL : Fin (2 ^ b) → ℝ := fun v => (1 + sB v) / 2
  let pR : Fin (2 ^ a) → ℝ := fun u => (1 - sA u) / 2
  let qR : Fin (2 ^ b) → ℝ := fun v => (1 + sB v * (β v : ℝ) / (p : ℝ)) / 2
  have hpL : ∀ u, 0 ≤ pL u ∧ pL u ≤ 1 := fun u => by
    have hα : (α u : ℝ) + 1 ≤ (p : ℝ) := by
      have : α u + 1 ≤ p := by dsimp [α]; have := Nat.mod_lt (mul * u.val + off) hp_pos; omega
      exact_mod_cast this
    have hα0 : (0 : ℝ) ≤ α u := Nat.cast_nonneg _
    have habs : |((p : ℝ) - 1 / 2 - (α u : ℝ)) / (p : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hp_R, div_le_one hp_R, abs_le]; constructor <;> linarith
    rcases abs_le.mp habs with ⟨h1, h2⟩
    dsimp [pL, sA]; split_ifs <;> simp only [one_mul, neg_mul, neg_div] <;> constructor <;> linarith
  have hqL : ∀ v, 0 ≤ qL v ∧ qL v ≤ 1 := fun v => by
    dsimp [qL, sB]; split_ifs <;> norm_num
  have hpR : ∀ u, 0 ≤ pR u ∧ pR u ≤ 1 := fun u => by
    dsimp [pR, sA]; split_ifs <;> norm_num
  have hqR : ∀ v, 0 ≤ qR v ∧ qR v ≤ 1 := fun v => by
    have hβ : (β v : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mod_lt (mul * (2 ^ a * v.val)) hp_pos).le
    have hβ0 : (0 : ℝ) ≤ β v := Nat.cast_nonneg _
    have hdiv : 0 ≤ (β v : ℝ) / (p : ℝ) ∧ (β v : ℝ) / (p : ℝ) ≤ 1 := ⟨by positivity, (div_le_one hp_R).mpr hβ⟩
    dsimp [qR, sB]; split_ifs <;> simp only [one_mul, neg_mul, neg_div] <;> constructor <;> linarith
  let leaf0 : UPPProtocol (Fin (2 ^ a)) (Fin (2 ^ b)) := .leaf 0 (by norm_num)
  let leaf1 : UPPProtocol (Fin (2 ^ a)) (Fin (2 ^ b)) := .leaf 1 (by norm_num)
  let branchL : UPPProtocol (Fin (2 ^ a)) (Fin (2 ^ b)) :=
    .alice pL hpL (.bob qL hqL leaf0 leaf1) (.bob qL hqL leaf1 leaf0)
  let branchR : UPPProtocol (Fin (2 ^ a)) (Fin (2 ^ b)) :=
    .alice pR hpR (.bob qR hqR leaf0 leaf1) (.bob qR hqR leaf1 leaf0)
  let P : UPPProtocol (Fin (2 ^ a)) (Fin (2 ^ b)) :=
    .alice (fun _ => 1 / 2) (fun _ => by norm_num) branchL branchR
  refine ⟨P, rfl, fun u v => ?_⟩
  have hbias : 1 - 2 * P.acceptProb u v =
      (1 / (2 * (p : ℝ))) * (sA u * sB v * ((p : ℝ) - 1 / 2 - (α u : ℝ) - (β v : ℝ))) := by
    dsimp [P, branchL, branchR, leaf0, leaf1, UPPProtocol.acceptProb, pL, qL, pR, qR]
    field_simp [hp_R.ne']; ring
  have hmod_eq : (mul * (u.val + 2 ^ a * v.val) + off) % p = (α u + β v) % p := by
    have : mul * (u.val + 2 ^ a * v.val) + off = (mul * u.val + off) + mul * (2 ^ a * v.val) := by ring
    rw [this, Nat.add_mod]
  have hpar := odd_mod_add_parity hp (α u) (β v) (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos)
  unfold UPPProtocol.successProb splitModAffineLSB
  simp only [hmod_eq]
  have h2p_pos : (0 : ℝ) < (p : ℝ)⁻¹ * 2⁻¹ := by positivity
  by_cases hwrap : p ≤ α u + β v
  · have hneg : (p : ℝ) - 1 / 2 - (α u : ℝ) - (β v : ℝ) ≤ -1 / 2 := by
      have : (p : ℝ) ≤ (α u : ℝ) + (β v : ℝ) := by exact_mod_cast hwrap
      linarith
    by_cases ha : α u % 2 = 1 <;> by_cases hb : β v % 2 = 1 <;>
      simp [hpar, hwrap, ha, hb, sA, sB] at hbias ⊢ <;> nlinarith
  · have hpos : (1 / 2 : ℝ) ≤ (p : ℝ) - 1 / 2 - (α u : ℝ) - (β v : ℝ) := by
      have : (α u : ℝ) + (β v : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show α u + β v + 1 ≤ p by omega)
      linarith
    by_cases ha : α u % 2 = 1 <;> by_cases hb : β v % 2 = 1 <;>
      simp [hpar, hwrap, ha, hb, sA, sB] at hbias ⊢ <;> nlinarith

theorem modAffineLSB_split_majOfLTF_3 {p : ℕ} (hp : Odd p) (mul off a b : ℕ) :
    ∃ C : MajOfLTF 3 (Fin (2 ^ a)) (Fin (2 ^ b)),
      C.threshold = 2 ∧
      ∀ u v, C.eval u v = splitModAffineLSB p mul off a b u v := by
  have hp_pos : 0 < p := by rcases hp with ⟨k, rfl⟩; omega
  let α : Fin (2 ^ a) → ℕ := fun u => (mul * u.val + off) % p
  let β : Fin (2 ^ b) → ℕ := fun v => (mul * (2 ^ a * v.val)) % p
  let A : Fin (2 ^ a) → ℝ := fun u => if α u % 2 = 1 then 1 else 0
  let B : Fin (2 ^ b) → ℝ := fun v => if β v % 2 = 1 then 1 else 0
  let M : ℝ := 2 * (p : ℝ) + 1
  let g0 : SeparableLTF (Fin (2 ^ a)) (Fin (2 ^ b)) :=
    { a := fun u => (α u : ℝ) + M * A u
      b := fun v => (β v : ℝ) - M * B v
      θ := (p : ℝ) }
  let g1 : SeparableLTF (Fin (2 ^ a)) (Fin (2 ^ b)) :=
    { a := fun u => (α u : ℝ) - M * A u
      b := fun v => (β v : ℝ) + M * B v
      θ := (p : ℝ) }
  let g2 : SeparableLTF (Fin (2 ^ a)) (Fin (2 ^ b)) :=
    { a := fun u => -(α u : ℝ)
      b := fun v => -(β v : ℝ)
      θ := 1 - (p : ℝ) }
  let C : MajOfLTF 3 (Fin (2 ^ a)) (Fin (2 ^ b)) :=
    { gates := ![g0, g1, g2], threshold := 2 }
  refine ⟨C, rfl, fun u v => ?_⟩
  classical
  have hα_lt : α u < p := Nat.mod_lt _ hp_pos
  have hβ_lt : β v < p := Nat.mod_lt _ hp_pos
  have hα_R : (0 : ℝ) ≤ (α u : ℝ) ∧ (α u : ℝ) < (p : ℝ) := ⟨Nat.cast_nonneg _, by exact_mod_cast hα_lt⟩
  have hβ_R : (0 : ℝ) ≤ (β v : ℝ) ∧ (β v : ℝ) < (p : ℝ) := ⟨Nat.cast_nonneg _, by exact_mod_cast hβ_lt⟩
  have hmod_eq : (mul * (u.val + 2 ^ a * v.val) + off) % p = (α u + β v) % p := by
    have : mul * (u.val + 2 ^ a * v.val) + off = (mul * u.val + off) + mul * (2 ^ a * v.val) := by ring
    rw [this, Nat.add_mod]
  have hpar := odd_mod_add_parity hp (α u) (β v) hα_lt hβ_lt
  have hg2 : g2.eval u v = decide (¬ (p ≤ α u + β v)) := by
    unfold SeparableLTF.eval g2
    refine decide_eq_decide.mpr ?_
    constructor
    · intro hle hwrap
      have : (p : ℝ) ≤ (α u : ℝ) + (β v : ℝ) := by exact_mod_cast hwrap
      linarith
    · intro hnot
      have : (α u : ℝ) + (β v : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show α u + β v + 1 ≤ p by omega)
      linarith
  have hg0_same : A u = B v → g0.eval u v = decide (p ≤ α u + β v) := fun hAB => by
    unfold SeparableLTF.eval g0; dsimp only
    refine decide_eq_decide.mpr ?_
    rw [hAB]; constructor
    · intro h; exact_mod_cast (show (p : ℝ) ≤ ((α u + β v : ℕ) : ℝ) by push_cast; linarith)
    · intro h
      have h' : (p : ℝ) ≤ (α u : ℝ) + (β v : ℝ) := by exact_mod_cast h
      linarith
  have hg1_same : A u = B v → g1.eval u v = decide (p ≤ α u + β v) := fun hAB => by
    unfold SeparableLTF.eval g1; dsimp only
    refine decide_eq_decide.mpr ?_
    rw [hAB]; constructor
    · intro h; exact_mod_cast (show (p : ℝ) ≤ ((α u + β v : ℕ) : ℝ) by push_cast; linarith)
    · intro h
      have h' : (p : ℝ) ≤ (α u : ℝ) + (β v : ℝ) := by exact_mod_cast h
      linarith
  unfold MajOfLTF.eval splitModAffineLSB
  simp only [C, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hmod_eq, hg2]
  by_cases ha : α u % 2 = 1 <;> by_cases hb : β v % 2 = 1
  · have hAB : A u = B v := by simp [A, B, ha, hb]
    simp only [hg0_same hAB, hg1_same hAB]
    by_cases hwrap : p ≤ α u + β v <;> simp [hpar, ha, hb, hwrap]
  · have h0 : g0.eval u v = true := by
      unfold SeparableLTF.eval g0; apply decide_eq_true
      simp only [A, B, ha, hb, ↓reduceIte, M]; linarith
    have h1 : g1.eval u v = false := by
      unfold SeparableLTF.eval g1; apply decide_eq_false
      simp only [A, B, ha, hb, ↓reduceIte, M]; linarith
    simp only [h0, h1]
    by_cases hwrap : p ≤ α u + β v <;> simp [hpar, ha, hb, hwrap]
  · have h0 : g0.eval u v = false := by
      unfold SeparableLTF.eval g0; apply decide_eq_false
      simp only [A, B, ha, hb, ↓reduceIte, M]; linarith
    have h1 : g1.eval u v = true := by
      unfold SeparableLTF.eval g1; apply decide_eq_true
      simp only [A, B, ha, hb, ↓reduceIte, M]; linarith
    simp only [h0, h1]
    by_cases hwrap : p ≤ α u + β v <;> simp [hpar, ha, hb, hwrap]
  · have hAB : A u = B v := by simp [A, B, ha, hb]
    simp only [hg0_same hAB, hg1_same hAB]
    by_cases hwrap : p ≤ α u + β v <;> simp [hpar, ha, hb, hwrap]


/-- **Unconditional Single-Clock vs. Bitcoin `secp256k1` Single-Key Forster / Depth-2 `TC⁰`
Separation (`singleClock_vs_secp256k1_singleKey_forster_separation`):**
Direct side-by-side separation on **one single 256-bit key** with **ZERO weight restriction**
(arbitrary real weights on all bottom `LTF` gates):

1. **Single-Clock Upper Bounds (for EVERY multiplier `mul`, offset `off`, and bit-split `(a, b)`):**
   - `modAffineLSB Secp256k1.p mul off` is computed by a `TC0Circuit 256 2` of size `257`,
   - `signRank ≤ 2`,
   - `UPP` communication depth `= 3`,
   - exact balanced `MajOfLTF 3` (`s = 3`, `threshold = 2`, `weightSum = 3`).

2. **Bitcoin `secp256k1` Unconditional Single-Key Lower Bounds (`Low20 512 × 2048`):**
   - `16 ≤ signRank (secpSplitSignMatrix 9 11)` (`8×` above single-clock `≤ 2`),
   - `4 ≤ P.depth` for every `UPP` protocol (strictly above single-clock `= 3`),
   - `γ ≤ 17 / 256` margin ceiling (`mc ≥ 256 / 17 > 15`),
   - `4 ≤ ∑ j, (wTop j).natAbs` for EVERY unbounded-weight `THR_W ∘ RealLTF`
     (strictly above single-clock `weightSum = 3`),
   - `4 ≤ s` for EVERY `Depth2MajCircuit 256 s` / `TH_t^s ∘ RealLTF`,
   - `5 ≤ s` for EVERY odd balanced `MAJ_s ∘ RealLTF` (strictly above single-clock `s = 3`). -/
theorem singleClock_vs_secp256k1_singleKey_forster_separation :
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
    16 ≤ signRank (secpSplitSignMatrix 9 11) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 9)) (Fin (2 ^ 11)),
      P.Computes (fun u v => isValidSecpXBool (splitLowBits 9 11 256 0 u v)) → 4 ≤ P.depth) ∧
    (∀ {d : ℕ} {u : Fin (2 ^ 9) → Fin d → ℝ} {v : Fin (2 ^ 11) → Fin d → ℝ} {γ : ℝ},
      MarginRealizes d (secpSplitSignMatrix 9 11) u v γ → γ ≤ 17 / 256) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 256) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < Secp256k1.p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 256 x)) = isValidSecpXBool (encodeNat 256 x)) →
      4 ≤ ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      4 ≤ s) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 256), Odd s →
      (∀ x < Secp256k1.p, evalMajSRealLTF g (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      5 ≤ s) :=
  ⟨fun mul off => (secp256k1_singleClock_modAffineLSB_depth2_TC0 mul off).1,
   fun mul off a b =>
     ⟨modAffineLSB_split_signRank_le_2 secp256k1_p_odd mul off a b,
      modAffineLSB_split_upp_le_3 secp256k1_p_odd mul off a b,
      modAffineLSB_split_majOfLTF_3 secp256k1_p_odd mul off a b⟩,
   secp256k1_isValidSecpX_singleKey_signRank_ge_16,
   secp256k1_isValidSecpX_singleKey_upp_ge_4,
   secp256k1_isValidSecpX_singleKey_margin_le,
   fun _ g wTop θTop h => secp256k1_isValidSecpX_singleKey_unbounded_thrOfLTF_ge_4 g wTop θTop h,
   secp256k1_isValidSecpX_singleKey_unbounded_majOfLTF_ge_4.1,
   secp256k1_isValidSecpX_singleKey_unbounded_majOfLTF_ge_4.2.2⟩

end RhoFloor.SingleKeyForsterTC0Floor
