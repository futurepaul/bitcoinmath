module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track38.BeyondDegreeCore
public import RhoFloor.Frontier.Track38.StripEngine
public import RhoFloor.Frontier.Track38.SecpCert12B

/-!
# Track 38 — Section 4 (`SecpRecord518`):
Flagship Record 2 — Literal Bitcoin `secp256k1` Modular Multiplication (`MC ≥ 518` & `B₂ NL ≥ 518`)

Pushes the unconditional arbitrary-depth multiplicative complexity and full-`B₂` nonlinear
gate count of literal Bitcoin `secp256k1` (`p = 2^256 - 2^32 - 977`) modular multiplication
`(x, y) ↦ (x * y) mod p` strictly past Track 28's `515` barrier by **`+3`** to **`518`**
(`D = 264`, `r = 256`, `264 + 256 - 2 = 518`), even on the promised canonical valid operand
domain `0 ≤ x, y < 2^256 - 2^32 - 977`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track38

open scoped BigOperators
open Finset

section Section4Secp256k1Record

/-- Literal Bitcoin `secp256k1` prime modulus `2^256 - 2^32 - 977`. -/
def secp256k1P : ℕ := SecpCert12.secpP

/-- Canonical valid operand promise for Bitcoin `secp256k1`: `0 ≤ x, y < 2^256 - 2^32 - 977`. -/
def ValidSecp256k1Pair (z : Fin (256 + 256) → Bool) : Prop :=
  ValidModMulPair 256 secp256k1P z

/-- Literal Bitcoin `secp256k1` modular multiplication `(x, y) ↦ (x * y) mod secp256k1P`. -/
def secp256k1MulBits (z : Fin (256 + 256) → Bool) : Fin 256 → Bool :=
  modMulBits 256 secp256k1P z

private lemma lt_two_pow_of_lt_two {a k : ℕ} (ha : a < 2) (hk : 1 ≤ k) : a < 2 ^ k :=
  lt_of_lt_of_le ha (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk)

lemma secp256k1P_eq : secp256k1P = 2 ^ 256 - 2 ^ 32 - 977 := by
  simp [secp256k1P, SecpCert12.secpP]

lemma secp256k1P_pos : 0 < secp256k1P := by rw [secp256k1P_eq]; norm_num
lemma secp256k1P_odd : secp256k1P % 2 = 1 := by rw [secp256k1P_eq]; norm_num
lemma secp256k1P_lt : secp256k1P < 2 ^ 256 := by rw [secp256k1P_eq]; norm_num
lemma secp256k1P_gt_half : 2 ^ 255 < secp256k1P := by rw [secp256k1P_eq]; norm_num

/-! ### 4.1 Helper Soundness: `extractRevTree`, `par12`, `oddBlockMask12`, `lowBitFromA12`, & `lowBitsLoop12` -/

private lemma extractRevTree_spec (Py e u : ℕ) :
    ∀ (d lo j : ℕ),
      bitZ2 (SecpCert12.extractRevTree Py e u d lo) j =
        if 0 < j ∧ j < u ∧ lo + 1 ≤ u - j ∧ u - j < lo + 1 + 2 ^ d then
          bitZ2 Py ((u - j) * 2 ^ e)
        else 0
  | 0, lo, j => by
      unfold SecpCert12.extractRevTree
      dsimp only
      by_cases hlt : lo + 1 < u
      · have hblt : Nat.blt (Nat.add lo 1) u = true := Nat.blt_eq.mpr hlt
        simp only [hblt, Bool.cond_true]
        rw [bitZ2_shiftLeft, nat_sub_eq, nat_add_eq]
        by_cases hjeq : j = u - (lo + 1)
        · subst hjeq
          have hc : 0 < u - (lo + 1) ∧ u - (lo + 1) < u ∧
              lo + 1 ≤ u - (u - (lo + 1)) ∧ u - (u - (lo + 1)) < lo + 1 + 2 ^ 0 := by omega
          simp only [le_refl, ↓reduceIte, Nat.sub_self, hc, and_self, bitZ2_land, bitZ2_shiftRight, zero_add,
            shiftLeft_eq']
          have h1 : bitZ2 1 0 = 1 := by decide
          rw [h1, mul_one, show u - (u - (lo + 1)) = lo + 1 by omega]
        · have hnc : ¬ (0 < j ∧ j < u ∧ lo + 1 ≤ u - j ∧ u - j < lo + 1 + 2 ^ 0) := by omega
          simp only [hnc, ↓reduceIte]
          by_cases hge : u - (lo + 1) ≤ j
          · simp only [hge, ↓reduceIte]
            have hb_lt2 : Nat.land (Nat.shiftRight Py (Nat.shiftLeft (Nat.add lo 1) e)) 1 < 2 := by
              rw [land_one_is_mod]; exact Nat.mod_lt _ (by omega)
            exact bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hb_lt2 (by omega))
          · simp [hge]
      · have hblt : Nat.blt (Nat.add lo 1) u = false := by
          cases h : Nat.blt (Nat.add lo 1) u
          · rfl
          · exact absurd (Nat.blt_eq.mp h) hlt
        have hnc : ¬ (0 < j ∧ j < u ∧ lo + 1 ≤ u - j ∧ u - j < lo + 1 + 2 ^ 0) := by omega
        rw [hblt, Bool.cond_false, bitZ2_zero, ite_eq_right hnc]
  | d + 1, lo, j => by
      unfold SecpCert12.extractRevTree
      by_cases hcut : u ≤ lo + 1
      · have hble : Nat.ble u (Nat.add lo 1) = true := Nat.ble_eq.mpr hcut
        have hnc : ¬ (0 < j ∧ j < u ∧ lo + 1 ≤ u - j ∧ u - j < lo + 1 + 2 ^ (d + 1)) := by omega
        rw [hble, Bool.cond_true, bitZ2_zero, ite_eq_right hnc]
      · have hble : Nat.ble u (Nat.add lo 1) = false := by
          cases h : Nat.ble u (Nat.add lo 1)
          · rfl
          · exact absurd (Nat.ble_eq.mp h) hcut
        simp only [hble, Bool.cond_false]
        have hL := extractRevTree_spec Py e u d lo j
        have hR := extractRevTree_spec Py e u d (Nat.add lo (Nat.shiftLeft 1 d)) j
        rw [nat_add_eq, shiftLeft_one_eq] at hR
        have hdisj : bitZ2 (SecpCert12.extractRevTree Py e u d lo) j = 0 ∨
            bitZ2 (SecpCert12.extractRevTree Py e u d (Nat.add lo (Nat.shiftLeft 1 d))) j = 0 := by
          rw [nat_add_eq, shiftLeft_one_eq, hL, hR]
          by_cases hmid : u - j < lo + 1 + 2 ^ d
          · right; rw [ite_eq_right (by omega)]
          · left; rw [ite_eq_right (by omega)]
        rw [bitZ2_lor_of_disjoint _ _ j hdisj, nat_add_eq, shiftLeft_one_eq, hL, hR]
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        by_cases hc : 0 < j ∧ j < u ∧ lo + 1 ≤ u - j ∧ u - j < lo + 1 + 2 ^ (d + 1)
        · rw [ite_eq_left hc]
          by_cases hmid : u - j < lo + 1 + 2 ^ d
          · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
          · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add]
        · rw [ite_eq_right hc, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

private lemma par12_spec {x : ℕ} (_hx : x < 2 ^ 4096) :
    SecpCert12.par12 x < 2 ∧
    ((SecpCert12.par12 x : ℕ) : ZMod 2) = ∑ v ∈ Finset.range 4096, bitZ2 x v := by
  unfold SecpCert12.par12
  set x0 := Nat.xor x (Nat.shiftRight x 2048)
  set x1 := Nat.xor x0 (Nat.shiftRight x0 1024)
  set x2 := Nat.xor x1 (Nat.shiftRight x1 512)
  set x3 := Nat.xor x2 (Nat.shiftRight x2 256)
  set x4 := Nat.xor x3 (Nat.shiftRight x3 128)
  set x5 := Nat.xor x4 (Nat.shiftRight x4 64)
  set x6 := Nat.xor x5 (Nat.shiftRight x5 32)
  set x7 := Nat.xor x6 (Nat.shiftRight x6 16)
  set x8 := Nat.xor x7 (Nat.shiftRight x7 8)
  set x9 := Nat.xor x8 (Nat.shiftRight x8 4)
  have hlt : Nat.land (Nat.shiftRight 0x6996 (Nat.land x9 15)) 1 < 2 := by
    rw [land_one_is_mod]; exact Nat.mod_lt _ (by omega)
  refine ⟨hlt, ?_⟩
  have hfold : ∀ (n a : ℕ), ∑ v ∈ Finset.range n, bitZ2 (Nat.xor a (Nat.shiftRight a n)) v =
      ∑ v ∈ Finset.range (2 * n), bitZ2 a v := fun n a => by
    have h2n : 2 * n = n + n := by ring
    rw [h2n, Finset.sum_range_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by rw [bitZ2_xor, bitZ2_shiftRight, add_comm v n]
  have hsum4 : (∑ v ∈ Finset.range 4096, bitZ2 x v) = ∑ v ∈ Finset.range 4, bitZ2 x9 v := by
    calc ∑ v ∈ Finset.range 4096, bitZ2 x v
        = ∑ v ∈ Finset.range 2048, bitZ2 x0 v := (hfold 2048 x).symm
      _ = ∑ v ∈ Finset.range 1024, bitZ2 x1 v := (hfold 1024 x0).symm
      _ = ∑ v ∈ Finset.range 512, bitZ2 x2 v := (hfold 512 x1).symm
      _ = ∑ v ∈ Finset.range 256, bitZ2 x3 v := (hfold 256 x2).symm
      _ = ∑ v ∈ Finset.range 128, bitZ2 x4 v := (hfold 128 x3).symm
      _ = ∑ v ∈ Finset.range 64, bitZ2 x5 v := (hfold 64 x4).symm
      _ = ∑ v ∈ Finset.range 32, bitZ2 x6 v := (hfold 32 x5).symm
      _ = ∑ v ∈ Finset.range 16, bitZ2 x7 v := (hfold 16 x6).symm
      _ = ∑ v ∈ Finset.range 8, bitZ2 x8 v := (hfold 8 x7).symm
      _ = ∑ v ∈ Finset.range 4, bitZ2 x9 v := (hfold 4 x8).symm
  rw [hsum4]
  set r := Nat.land x9 15
  have hr_eq : r = x9 % 16 := by
    have : (15 : ℕ) = 2 ^ 4 - 1 := by norm_num
    dsimp only [r]; rw [this, land_two_pow_sub_one_eq_mod]; norm_num
  have hr_lt : r < 16 := by rw [hr_eq]; exact Nat.mod_lt _ (by omega)
  have hsum_r : ∑ v ∈ Finset.range 4, bitZ2 x9 v = ∑ v ∈ Finset.range 4, bitZ2 r v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mem_range] at hv
    rw [hr_eq, show (16 : ℕ) = 2 ^ 4 by norm_num, bitZ2_mod_two_pow hv]
  rw [hsum_r]
  change ((Nat.land (Nat.shiftRight 0x6996 r) 1 : ℕ) : ZMod 2) = ∑ v ∈ Finset.range 4, bitZ2 r v
  generalize r = rv at hr_lt ⊢
  interval_cases rv <;> decide

private lemma oddBlockMaskLoop_spec {y : ℕ} (hy : 0 < y) :
    ∀ (steps sh m : ℕ), 0 < sh → m < 2 ^ y →
      SecpCert12.oddBlockMaskLoop (2 ^ y - 1) steps sh m < 2 ^ y ∧
      ∀ v < y, (SecpCert12.oddBlockMaskLoop (2 ^ y - 1) steps sh m).testBit v = true ↔
        ∃ d < 2 ^ steps, d * sh ≤ v ∧ m.testBit (v - d * sh) = true
  | 0, _, m, _, hm => ⟨hm, fun v _ => by
      simp only [SecpCert12.oddBlockMaskLoop, pow_zero]
      constructor
      · intro h; exact ⟨0, by omega, by omega, by simpa using h⟩
      · rintro ⟨d, hd, _, h⟩
        have hd0 : d = 0 := by omega
        subst hd0
        simp only [zero_mul, Nat.sub_zero] at h
        exact h⟩
  | steps + 1, sh, m, hsh, hm => by
      unfold SecpCert12.oddBlockMaskLoop
      set m' := Nat.land (Nat.lor m (Nat.shiftLeft m sh)) (2 ^ y - 1)
      have hm'_lt : m' < 2 ^ y := by
        refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
        rw [bitZ2_land, bitZ2_two_pow_sub_one]; simp [Nat.not_lt_of_ge hb]
      have hsh2 : Nat.shiftLeft sh 1 = 2 * sh := by rw [shiftLeft_eq']; ring
      obtain ⟨hlt, hiff⟩ := oddBlockMaskLoop_spec hy steps (Nat.shiftLeft sh 1) m' (by omega) hm'_lt
      refine ⟨hlt, fun v hv => ?_⟩
      rw [hiff v hv, hsh2]
      constructor
      · rintro ⟨d, hd, hle, htb⟩
        have hlt_v : v - d * (2 * sh) < y := by omega
        simp only [m', testBit_land, testBit_lor, Nat.testBit_two_pow_sub_one,
          hlt_v, decide_true, Bool.and_true, Bool.or_eq_true, testBit_shiftLeft',
          Bool.and_eq_true, decide_eq_true_eq] at htb
        rcases htb with h0 | ⟨hge, h1⟩
        · refine ⟨2 * d, by rw [pow_succ]; omega, ?_, ?_⟩
          · have : 2 * d * sh = d * (2 * sh) := by ring
            omega
          · have : 2 * d * sh = d * (2 * sh) := by ring
            rwa [this]
        · refine ⟨2 * d + 1, by rw [pow_succ]; omega, ?_, ?_⟩
          · have : (2 * d + 1) * sh = d * (2 * sh) + sh := by ring
            omega
          · have : v - (2 * d + 1) * sh = v - d * (2 * sh) - sh := by
              have : (2 * d + 1) * sh = d * (2 * sh) + sh := by ring
              omega
            rwa [this]
      · rintro ⟨d, hd, hle, htb⟩
        have hlt_d2 : d / 2 < 2 ^ steps := by
          rw [pow_succ] at hd; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
        have hle2 : d / 2 * (2 * sh) ≤ d * sh := by
          have h1 : 2 * (d / 2) ≤ d := by omega
          calc d / 2 * (2 * sh) = 2 * (d / 2) * sh := by ring
            _ ≤ d * sh := Nat.mul_le_mul_right sh h1
        refine ⟨d / 2, hlt_d2, by omega, ?_⟩
        have hlt_v : v - d / 2 * (2 * sh) < y := by omega
        simp only [m', testBit_land, testBit_lor, Nat.testBit_two_pow_sub_one,
          hlt_v, decide_true, Bool.and_true, Bool.or_eq_true, testBit_shiftLeft',
          Bool.and_eq_true, decide_eq_true_eq]
        rcases Nat.mod_two_eq_zero_or_one d with hev | hodd
        · left
          have : d / 2 * (2 * sh) = d * sh := by
            have : 2 * (d / 2) = d := by omega
            nlinarith
          rwa [this]
        · right
          have h1 : d * sh = d / 2 * (2 * sh) + sh := by
            have : d = 2 * (d / 2) + 1 := by omega
            nlinarith
          refine ⟨by omega, ?_⟩
          have h2 : v - d / 2 * (2 * sh) - sh = v - d * sh := by omega
          rwa [h2]

private lemma oddBlockMask12_spec {y b : ℕ} (hy : 0 < y) (hy12 : y ≤ 4096) (hb : 1 ≤ b) :
    SecpCert12.oddBlockMask12 (2 ^ y - 1) b < 2 ^ y ∧
    ∀ v < y, bitZ2 (SecpCert12.oddBlockMask12 (2 ^ y - 1) b) v = (((v / 2 ^ b) % 2 : ℕ) : ZMod 2) := by
  unfold SecpCert12.oddBlockMask12
  set step := 2 ^ b
  have hstep_eq : Nat.shiftLeft 1 b = step := by rw [shiftLeft_eq', one_mul]
  have hstep_pos : 0 < step := Nat.two_pow_pos b
  rw [hstep_eq]
  set m0 := Nat.land (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 step) 1) step) (2 ^ y - 1)
  have hm0_lt : m0 < 2 ^ y := by
    refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
    rw [bitZ2_land, bitZ2_two_pow_sub_one]; simp [Nat.not_lt_of_ge hk]
  have hm0_tb : ∀ w, m0.testBit w = true ↔ w < y ∧ step ≤ w ∧ w < 2 * step := by
    intro w
    dsimp only [m0]
    rw [testBit_land, testBit_shiftLeft', nat_sub_eq, shiftLeft_eq', one_mul,
        Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hsh2 : Nat.shiftLeft step 1 = 2 * step := by rw [shiftLeft_eq']; ring
  obtain ⟨hlt, hiff⟩ := oddBlockMaskLoop_spec hy 11 (Nat.shiftLeft step 1) m0 (by omega) hm0_lt
  refine ⟨hlt, fun v hv => ?_⟩
  have hiff_v : (SecpCert12.oddBlockMaskLoop (2 ^ y - 1) 11 (Nat.shiftLeft step 1) m0).testBit v = true ↔
      (v / step) % 2 = 1 := by
    rw [hiff v hv, hsh2]
    constructor
    · rintro ⟨d, _, hle, htb⟩
      obtain ⟨_, h1, h2⟩ := (hm0_tb _).mp htb
      have hdiv : v / step = 2 * d + 1 := by
        have hlo : (2 * d + 1) * step ≤ v := by
          have : (2 * d + 1) * step = d * (2 * step) + step := by ring
          omega
        have hhi : v < (2 * d + 2) * step := by
          have : (2 * d + 2) * step = d * (2 * step) + 2 * step := by ring
          omega
        have hA := (Nat.le_div_iff_mul_le hstep_pos).mpr hlo
        have hB := (Nat.div_lt_iff_lt_mul hstep_pos).mpr hhi
        omega
      omega
    · intro hodd
      set d := (v / step) / 2
      have hdv : v / step = 2 * d + 1 := by omega
      have hd_lt : d < 2 ^ 11 := by
        have h2b : 2 ≤ step := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
        have hvs : v / step < 2048 := (Nat.div_lt_iff_lt_mul hstep_pos).mpr (by nlinarith)
        norm_num; omega
      have hdm := Nat.div_add_mod v step
      have hmod := Nat.mod_lt v hstep_pos
      have hd2 : d * (2 * step) + step = step * (v / step) := by rw [hdv]; ring
      refine ⟨d, hd_lt, by omega, (hm0_tb _).mpr ⟨by omega, by omega, by omega⟩⟩
  rw [bitZ2_eq_boolToZ2_testBit]
  rcases Nat.mod_two_eq_zero_or_one (v / step) with h0 | h1
  · have hf : (SecpCert12.oddBlockMaskLoop (2 ^ y - 1) 11 (Nat.shiftLeft step 1) m0).testBit v = false := by
      cases ht : (SecpCert12.oddBlockMaskLoop (2 ^ y - 1) 11 (Nat.shiftLeft step 1) m0).testBit v
      · rfl
      · have := hiff_v.mp ht; omega
    rw [hf, h0]; rfl
  · have ht : (SecpCert12.oddBlockMaskLoop (2 ^ y - 1) 11 (Nat.shiftLeft step 1) m0).testBit v = true :=
      hiff_v.mpr h1
    rw [ht, h1]; rfl

private lemma sum_Icc_div_eq {mb q r vq : ℕ} (hmb : 0 < mb) (hvq_lt : vq < mb) (hr_lt : r < mb) :
    (∑ t ∈ Finset.Icc 1 (q * mb + r), (t + mb - 1 - vq) / mb) =
      mb * (q * (q - 1) / 2) + q * (mb - vq) + q * r + if vq < r then r - vq else 0 := by
  have hsplit : Finset.Icc 1 (q * mb + r) = Finset.Icc 1 (q * mb) ∪ Finset.Icc (q * mb + 1) (q * mb + r) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (q * mb)) (Finset.Icc (q * mb + 1) (q * mb + r)) := by
    rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hfull : (∑ t ∈ Finset.Icc 1 (q * mb), (t + mb - 1 - vq) / mb) =
      mb * (q * (q - 1) / 2) + q * (mb - vq) := by
    have hbij : (∑ t ∈ Finset.Icc 1 (q * mb), (t + mb - 1 - vq) / mb) =
        ∑ s ∈ Finset.range q, ∑ t' ∈ Finset.Icc 1 mb, (s * mb + t' + mb - 1 - vq) / mb := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => p.1 * mb + p.2) ?_ ?_ ?_ ?_
      · rintro ⟨s, t'⟩ hp; simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        refine ⟨by omega, ?_⟩
        have h1 : (s + 1) * mb ≤ q * mb := Nat.mul_le_mul_right mb (by omega)
        have h2 : (s + 1) * mb = s * mb + mb := by ring
        omega
      · rintro ⟨s₁, t₁⟩ hp₁ ⟨s₂, t₂⟩ hp₂ heq
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp₁ hp₂
        dsimp only at heq
        have h1 : (s₁ * mb + t₁ - 1) / mb = s₁ := by
          have : s₁ * mb + t₁ - 1 = (t₁ - 1) + mb * s₁ := by rw [mul_comm mb s₁]; omega
          rw [this, Nat.add_mul_div_left _ _ hmb, Nat.div_eq_of_lt (by omega), zero_add]
        have h2 : (s₂ * mb + t₂ - 1) / mb = s₂ := by
          have : s₂ * mb + t₂ - 1 = (t₂ - 1) + mb * s₂ := by rw [mul_comm mb s₂]; omega
          rw [this, Nat.add_mul_div_left _ _ hmb, Nat.div_eq_of_lt (by omega), zero_add]
        have hs : s₁ = s₂ := by rw [← h1, ← h2, heq]
        subst hs
        exact Prod.ext rfl (by omega)
      · intro t ht; simp only [Finset.mem_Icc] at ht
        refine ⟨((t - 1) / mb, (t - 1) % mb + 1), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
          refine ⟨(Nat.div_lt_iff_lt_mul hmb).mpr (by omega), by omega, by have := Nat.mod_lt (t - 1) hmb; omega⟩
        · dsimp only
          have hdm := Nat.div_add_mod (t - 1) mb
          rw [mul_comm] at hdm; omega
      · intro _ _; rfl
    rw [hbij]
    have hinner : ∀ s ∈ Finset.range q,
        (∑ t' ∈ Finset.Icc 1 mb, (s * mb + t' + mb - 1 - vq) / mb) = mb * s + (mb - vq) := by
      intro s _
      have hterm : ∀ t' ∈ Finset.Icc 1 mb,
          (s * mb + t' + mb - 1 - vq) / mb = s + if vq < t' then 1 else 0 := by
        intro t' ht'
        simp only [Finset.mem_Icc] at ht'
        have hre : s * mb + t' + mb - 1 - vq = (t' + mb - 1 - vq) + mb * s := by rw [mul_comm mb s]; omega
        rw [hre, Nat.add_mul_div_left _ _ hmb, add_comm]
        congr 1
        by_cases hlt : vq < t'
        · simp only [hlt, ↓reduceIte]
          have : t' + mb - 1 - vq = mb + (t' - 1 - vq) := by omega
          rw [this, Nat.add_div_left _ hmb, Nat.div_eq_of_lt (by omega)]
        · simp only [hlt, ↓reduceIte]
          exact Nat.div_eq_of_lt (by omega)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
          smul_eq_mul, show mb + 1 - 1 = mb by omega, ← Finset.card_filter]
      congr 1
      have hset : (Finset.Icc 1 mb).filter (fun t' => vq < t') = Finset.Icc (vq + 1) mb := by
        ext t'; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hset, Nat.card_Icc]; omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_range_eq_mul_pred_div_two, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hpart : (∑ t ∈ Finset.Icc (q * mb + 1) (q * mb + r), (t + mb - 1 - vq) / mb) =
      q * r + if vq < r then r - vq else 0 := by
    have hbij : (∑ t ∈ Finset.Icc (q * mb + 1) (q * mb + r), (t + mb - 1 - vq) / mb) =
        ∑ t' ∈ Finset.Icc 1 r, (q + if vq < t' then 1 else 0) := by
      refine Finset.sum_bij (fun t _ => t - q * mb) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ h; simp only [Finset.mem_Icc] at ht₁ ht₂; omega
      · intro t' ht'; simp only [Finset.mem_Icc] at ht'
        exact ⟨q * mb + t', by simp; omega, by omega⟩
      · intro t ht; simp only [Finset.mem_Icc] at ht
        set t' := t - q * mb
        have ht'_le : t' ≤ mb := by omega
        have ht'_pos : 1 ≤ t' := by omega
        have hre : t + mb - 1 - vq = (t' + mb - 1 - vq) + mb * q := by rw [mul_comm mb q]; omega
        rw [hre, Nat.add_mul_div_left _ _ hmb, add_comm]
        congr 1
        by_cases hlt : vq < t'
        · simp only [hlt, ↓reduceIte]
          have : t' + mb - 1 - vq = mb + (t' - 1 - vq) := by omega
          rw [this, Nat.add_div_left _ hmb, Nat.div_eq_of_lt (by omega)]
        · simp only [hlt, ↓reduceIte]
          exact Nat.div_eq_of_lt (by omega)
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
        show r + 1 - 1 = r by omega, mul_comm r q, ← Finset.card_filter]
    congr 1
    by_cases hlt : vq < r
    · simp only [hlt, ↓reduceIte]
      have hset : (Finset.Icc 1 r).filter (fun t' => vq < t') = Finset.Icc (vq + 1) r := by
        ext t'; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hset, Nat.card_Icc]; omega
    · simp only [hlt, ↓reduceIte]
      have hset : (Finset.Icc 1 r).filter (fun t' => vq < t') = ∅ := by
        ext t'; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hset, Finset.card_empty]
  rw [hfull, hpart]; ring

private lemma lowBitFromA12_spec {y mb b Zb Avec nStr lenOdd : ℕ}
    (hb : 1 ≤ b) (hmb : 0 < mb) (hy_eq : y = mb * 2 ^ b) (hy12 : y ≤ 4096)
    (hAvec_lt : Avec < 2 ^ y) (vs : ℕ → ℕ) (hvs_lt : ∀ j < nStr, vs j < y)
    (hAvec_bit : ∀ v < y, bitZ2 Avec v = ∑ j ∈ Finset.range nStr, if vs j = v then (1 : ZMod 2) else 0)
    (_hLen : lenOdd ≤ 1) :
    SecpCert12.lowBitFromA12 (2 ^ y - 1) Zb Avec mb b nStr lenOdd < 2 ∧
    ((SecpCert12.lowBitFromA12 (2 ^ y - 1) Zb Avec mb b nStr lenOdd : ℕ) : ZMod 2) =
      ((lenOdd : ℕ) : ZMod 2) * ((Zb : ℕ) : ZMod 2) +
        ∑ j ∈ Finset.range nStr, ∑ t ∈ Finset.Icc 1 Zb, (((t * 2 ^ b + y - 1 - vs j) / y : ℕ) : ZMod 2) := by
  have hy_pos : 0 < y := by rw [hy_eq]; exact Nat.mul_pos hmb (Nat.two_pow_pos b)
  set q := Zb / mb
  set r := Zb % mb
  have hsingle : ∀ v < y,
      (∑ t ∈ Finset.Icc 1 Zb, (((t * 2 ^ b + y - 1 - v) / y : ℕ) : ZMod 2)) =
        (((mb * (q * (q - 1) / 2) + q * mb + q * r : ℕ) : ZMod 2) +
          ((q : ℕ) : ZMod 2) * (((v / 2 ^ b) % 2 : ℕ) : ZMod 2) +
          if v / 2 ^ b < r then (((r : ℕ) : ZMod 2) + (((v / 2 ^ b) % 2 : ℕ) : ZMod 2)) else 0) := by
    intro v hv
    set vq := v / 2 ^ b
    set vr := v % 2 ^ b
    have hvq_lt : vq < mb := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr (by rw [← hy_eq]; exact hv)
    have hvr_lt : vr < 2 ^ b := Nat.mod_lt v (Nat.two_pow_pos b)
    have hv_dm : 2 ^ b * vq + vr = v := Nat.div_add_mod v (2 ^ b)
    have hdiv_b : ∀ t, (t * 2 ^ b + y - 1 - v) / y = (t + mb - 1 - vq) / mb := by
      intro t
      have h2b_pos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hnum : t * 2 ^ b + y - 1 - v = (t + mb - 1 - vq) * 2 ^ b + (2 ^ b - 1 - vr) := by
        have h1 : (t + mb - 1 - vq) * 2 ^ b + 2 ^ b = (t + mb - vq) * 2 ^ b := by
          rw [Nat.sub_right_comm]
          cases h : t + mb - vq with
          | zero => omega
          | succ m => simp only [Nat.add_sub_cancel]; ring
        have h2 : (t + mb - vq) * 2 ^ b + vq * 2 ^ b = (t + mb) * 2 ^ b := by
          rw [← add_mul, Nat.sub_add_cancel (by omega)]
        have h3 : (t + mb) * 2 ^ b = t * 2 ^ b + mb * 2 ^ b := by ring
        rw [mul_comm (2 ^ b) vq] at hv_dm
        rw [hy_eq] at hv ⊢
        omega
      have hvr_le : 2 ^ b - 1 - vr < 2 ^ b := by omega
      rw [hnum, hy_eq, mul_comm mb (2 ^ b), ← Nat.div_div_eq_div_mul,
          mul_comm (t + mb - 1 - vq) (2 ^ b), Nat.mul_add_div h2b_pos,
          Nat.div_eq_of_lt hvr_le, add_zero]
    rw [Finset.sum_congr rfl fun t _ => congrArg (fun n : ℕ => (n : ZMod 2)) (hdiv_b t)]
    have hZb_eq : Zb = q * mb + r := by have := Nat.div_add_mod Zb mb; rw [mul_comm] at this; exact this.symm
    have hr_lt : r < mb := Nat.mod_lt Zb hmb
    have hnat : (∑ t ∈ Finset.Icc 1 Zb, (t + mb - 1 - vq) / mb) =
        mb * (q * (q - 1) / 2) + q * (mb - vq) + q * r + if vq < r then r - vq else 0 := by
      rw [hZb_eq]
      exact sum_Icc_div_eq hmb hvq_lt hr_lt
    rw [← Nat.cast_sum, hnat]
    have hsub_z2 : ∀ a c : ℕ, c ≤ a → ((a - c : ℕ) : ZMod 2) = ((a : ℕ) : ZMod 2) + ((c : ℕ) : ZMod 2) := by
      intro a c hca
      have := congrArg (fun n : ℕ => (n : ZMod 2)) (Nat.sub_add_cancel hca)
      simp only [Nat.cast_add] at this
      have h := congrArg (fun u => u + ((c : ℕ) : ZMod 2)) this
      rw [add_assoc, z2_add_self, add_zero] at h
      exact h
    have hvq_z2 : ((vq : ℕ) : ZMod 2) = (((vq % 2) : ℕ) : ZMod 2) := (ZMod.natCast_mod vq 2).symm
    push_cast
    rw [hsub_z2 mb vq (le_of_lt hvq_lt)]
    by_cases hlt : vq < r
    · simp only [hlt, ↓reduceIte, hsub_z2 r vq (le_of_lt hlt), hvq_z2]
      ring
    · simp only [hlt, ↓reduceIte, add_zero, hvq_z2]
      ring
  unfold SecpCert12.lowBitFromA12
  set constP := Nat.land (Nat.mul (Nat.land nStr 1)
    (Nat.xor (Nat.xor (Nat.mul mb (Nat.shiftRight (Nat.mul q (Nat.sub q 1)) 1)) (Nat.mul q mb)) (Nat.mul q r))) 1
  set obm := SecpCert12.oddBlockMask12 (2 ^ y - 1) b
  set t1 := cond (Nat.beq (Nat.land q 1) 1) obm 0
  set ltM := Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft r b)) 1
  set t2 := Nat.land ltM (cond (Nat.beq (Nat.land r 1) 1) (Nat.xor (2 ^ y - 1) obm) obm)
  set acc := SecpCert12.par12 (Nat.land Avec (Nat.xor t1 t2))
  have hacc_lt_and := par12_spec (x := Nat.land Avec (Nat.xor t1 t2)) (by
    refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
    rw [bitZ2_land, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hAvec_lt (Nat.pow_le_pow_right (by norm_num) (by omega))), zero_mul])
  have hlt2 : Nat.xor (Nat.xor (Nat.land (Nat.mul lenOdd (Nat.land Zb 1)) 1) constP) acc < 2 := by
    refine nat_lt_two_pow_of_bitZ2 (n := 1) fun k hk => ?_
    rw [bitZ2_xor, bitZ2_xor, bitZ2_land, bitZ2_land]
    have h1 : bitZ2 1 k = 0 := bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two (by norm_num) hk)
    have ha : bitZ2 acc k = 0 := bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hacc_lt_and.1 hk)
    simp [h1, ha]
  refine ⟨hlt2, ?_⟩
  obtain ⟨hobm_lt, hobm_bit⟩ := oddBlockMask12_spec hy_pos hy12 hb
  have h1_0 : bitZ2 1 0 = 1 := by decide
  have hconstP_z2 : ((constP : ℕ) : ZMod 2) =
      ((nStr : ℕ) : ZMod 2) * ((mb * (q * (q - 1) / 2) + q * mb + q * r : ℕ) : ZMod 2) := by
    rw [natCast_z2_eq_bit0]
    dsimp only [constP]
    rw [bitZ2_land, h1_0, mul_one, ← natCast_z2_eq_bit0, nat_mul_eq, Nat.cast_mul,
        natCast_z2_eq_bit0 (Nat.land nStr 1), bitZ2_land, h1_0, mul_one, ← natCast_z2_eq_bit0,
        natCast_z2_eq_bit0 (Nat.xor _ _), bitZ2_xor, bitZ2_xor,
        ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0,
        nat_mul_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq, nat_sub_eq,
        show Nat.shiftRight (q * (q - 1)) 1 = q * (q - 1) / 2 by rw [shiftRight_eq']; rfl]
    push_cast; ring
  have ht1t2_bit : ∀ v < y,
      bitZ2 (Nat.xor t1 t2) v =
        ((q : ℕ) : ZMod 2) * (((v / 2 ^ b) % 2 : ℕ) : ZMod 2) +
        if v / 2 ^ b < r then (((r : ℕ) : ZMod 2) + (((v / 2 ^ b) % 2 : ℕ) : ZMod 2)) else 0 := by
    intro v hv
    rw [bitZ2_xor]
    congr 1
    · dsimp only [t1]
      rw [land_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · have hb0 : Nat.beq (q % 2) 1 = false := by rw [h0]; rfl
        have hqz : ((q : ℕ) : ZMod 2) = 0 := by rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h0
        simp only [hb0, Bool.cond_false, bitZ2_zero, hqz, zero_mul]
      · have hb1 : Nat.beq (q % 2) 1 = true := by rw [h1]; rfl
        have hqz : ((q : ℕ) : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, h1]; rfl
        simp only [hb1, Bool.cond_true, hqz, one_mul, obm, hobm_bit v hv]
    · dsimp only [t2, ltM]
      rw [bitZ2_land, nat_sub_eq, shiftLeft_eq', shiftLeft_eq', one_mul, bitZ2_two_pow_sub_one]
      have hiff_lt : v < r * 2 ^ b ↔ v / 2 ^ b < r := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).symm
      simp only [hiff_lt]
      by_cases hlt : v / 2 ^ b < r
      · simp only [hlt, ↓reduceIte, one_mul, land_one_is_mod]
        rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
        · have hb0 : Nat.beq (r % 2) 1 = false := by rw [h0]; rfl
          have hrz : ((r : ℕ) : ZMod 2) = 0 := by rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h0
          simp only [hb0, Bool.cond_false, hrz, zero_add, obm, hobm_bit v hv]
        · have hb1 : Nat.beq (r % 2) 1 = true := by rw [h1]; rfl
          have hrz : ((r : ℕ) : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, h1]; rfl
          simp only [hb1, Bool.cond_true, hrz, bitZ2_xor, bitZ2_two_pow_sub_one, hv, ↓reduceIte, obm, hobm_bit v hv]
      · simp only [hlt, ↓reduceIte, zero_mul]
  have hacc_z2 : ((acc : ℕ) : ZMod 2) =
      ∑ j ∈ Finset.range nStr,
        (((q : ℕ) : ZMod 2) * (((vs j / 2 ^ b) % 2 : ℕ) : ZMod 2) +
         if vs j / 2 ^ b < r then (((r : ℕ) : ZMod 2) + (((vs j / 2 ^ b) % 2 : ℕ) : ZMod 2)) else 0) := by
    rw [hacc_lt_and.2]
    have hsplit : Finset.range 4096 = Finset.range y ∪ Finset.Ico y 4096 := by
      ext v; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range y) (Finset.Ico y 4096) := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ v ∈ Finset.Ico y 4096, bitZ2 (Nat.land Avec (Nat.xor t1 t2)) v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      simp only [Finset.mem_Ico] at hv
      rw [bitZ2_land, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hAvec_lt (Nat.pow_le_pow_right (by norm_num) hv.1)), zero_mul]
    rw [hzero, add_zero]
    have hrew : ∀ v ∈ Finset.range y,
        bitZ2 (Nat.land Avec (Nat.xor t1 t2)) v =
          ∑ j ∈ Finset.range nStr, (if vs j = v then (1 : ZMod 2) else 0) * bitZ2 (Nat.xor t1 t2) v := by
      intro v hv
      simp only [Finset.mem_range] at hv
      rw [bitZ2_land, hAvec_bit v hv, Finset.sum_mul]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [Finset.sum_eq_single (vs j)]
    · simp only [↓reduceIte, one_mul]
      exact ht1t2_bit (vs j) (hvs_lt j hj)
    · intro v _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (hvs_lt j hj)) hnot
  change ((Nat.xor (Nat.xor (Nat.land (Nat.mul lenOdd (Nat.land Zb 1)) 1) constP) acc : ℕ) : ZMod 2) = _
  rw [natCast_z2_eq_bit0, bitZ2_xor, bitZ2_xor, bitZ2_land, h1_0, mul_one,
      ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0, nat_mul_eq,
      Nat.cast_mul, natCast_z2_eq_bit0 (Nat.land Zb 1), bitZ2_land, h1_0, mul_one,
      ← natCast_z2_eq_bit0, hconstP_z2, hacc_z2]
  rw [Finset.sum_congr rfl fun j hj => hsingle (vs j) (hvs_lt j (Finset.mem_range.mp hj))]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private lemma lowBitFromA12_lt2 (maskY Zb Avec mb b nStr lenOdd : ℕ) :
    SecpCert12.lowBitFromA12 maskY Zb Avec mb b nStr lenOdd < 2 := by
  unfold SecpCert12.lowBitFromA12
  have hpar : ∀ x, SecpCert12.par12 x < 2 := fun x => by
    unfold SecpCert12.par12; rw [land_one_is_mod]; exact Nat.mod_lt _ (by omega)
  refine nat_lt_two_pow_of_bitZ2 (n := 1) fun j hj => ?_
  rw [bitZ2_xor, bitZ2_xor, bitZ2_land, bitZ2_land]
  have h1 : bitZ2 1 j = 0 := bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two (by norm_num) hj)
  have hp0 : ∀ x, bitZ2 (SecpCert12.par12 x) j = 0 := fun x =>
    bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two (hpar x) hj)
  simp [h1, hp0]

private lemma lowBitsLoop12_spec (p y Ay k loLast vLast lastVal L : ℕ)
    (_hy : 0 < y) (_hy12 : y ≤ 4096) :
    ∀ (e bit0 : ℕ), 2 ^ e ∣ y → bit0 < 2 →
      SecpCert12.lowBitsLoop12 p y (2 ^ y - 1) Ay k loLast vLast lastVal L e bit0 < 2 ^ (e + 1) ∧
      bitZ2 (SecpCert12.lowBitsLoop12 p y (2 ^ y - 1) Ay k loLast vLast lastVal L e bit0) 0 = bitZ2 bit0 0 ∧
      ∀ b, 1 ≤ b → b ≤ e →
        bitZ2 (SecpCert12.lowBitsLoop12 p y (2 ^ y - 1) Ay k loLast vLast lastVal L e bit0) b =
          bitZ2 (SecpCert12.lowBitFromA12 (2 ^ y - 1) ((p - 1) / 2 ^ b) Ay (y / 2 ^ b) b k (loLast % 2)) 0 +
          bitZ2 (SecpCert12.lowBitFromA12 (2 ^ y - 1) (lastVal / 2 ^ b) (2 ^ vLast) (y / 2 ^ b) b 1 ((L - loLast) % 2)) 0 := by
  have hgen : ∀ (m ans : ℕ), 2 ^ m ∣ y → (∀ j, 1 ≤ j → j ≤ m → bitZ2 ans j = 0) →
      (∀ j, m < j → bitZ2 (SecpCert12.lowBitsLoop12 p y (2 ^ y - 1) Ay k loLast vLast lastVal L m ans) j = bitZ2 ans j) ∧
      bitZ2 (SecpCert12.lowBitsLoop12 p y (2 ^ y - 1) Ay k loLast vLast lastVal L m ans) 0 = bitZ2 ans 0 ∧
      ∀ b, 1 ≤ b → b ≤ m →
        bitZ2 (SecpCert12.lowBitsLoop12 p y (2 ^ y - 1) Ay k loLast vLast lastVal L m ans) b =
          bitZ2 (SecpCert12.lowBitFromA12 (2 ^ y - 1) ((p - 1) / 2 ^ b) Ay (y / 2 ^ b) b k (loLast % 2)) 0 +
          bitZ2 (SecpCert12.lowBitFromA12 (2 ^ y - 1) (lastVal / 2 ^ b) (2 ^ vLast) (y / 2 ^ b) b 1 ((L - loLast) % 2)) 0 := by
    intro m
    induction m with
    | zero => intro ans _ _; exact ⟨fun _ _ => rfl, rfl, fun _ h1 h0 => by omega⟩
    | succ m ihm =>
        intro ans hdvd_m hans_m
        unfold SecpCert12.lowBitsLoop12
        set bI := Nat.add m 1
        have hbI : bI = m + 1 := rfl
        set mbI := Nat.shiftRight y bI
        set bcI := SecpCert12.lowBitFromA12 (2 ^ y - 1) (Nat.shiftRight (Nat.sub p 1) bI) Ay mbI bI k (Nat.land loLast 1)
        set blI := SecpCert12.lowBitFromA12 (2 ^ y - 1) (Nat.shiftRight lastVal bI) (Nat.shiftLeft 1 vLast) mbI bI 1 (Nat.land (Nat.sub L loLast) 1)
        have hbcI_lt : bcI < 2 := lowBitFromA12_lt2 _ _ _ _ _ _ _
        have hblI_lt : blI < 2 := lowBitFromA12_lt2 _ _ _ _ _ _ _
        have hxorI_lt : Nat.xor bcI blI < 2 := by
          refine nat_lt_two_pow_of_bitZ2 (n := 1) fun j hj => ?_
          rw [bitZ2_xor,
              bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hbcI_lt hj),
              bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hblI_lt hj), add_zero]
        set ans' := Nat.lor ans (Nat.shiftLeft (Nat.xor bcI blI) bI)
        have hans'_bit : ∀ j, bitZ2 ans' j = if j = m + 1 then bitZ2 bcI 0 + bitZ2 blI 0 else bitZ2 ans j := by
          intro j
          have hdisj : ans.testBit j = false ∨ (Nat.shiftLeft (Nat.xor bcI blI) bI).testBit j = false := by
            by_cases hj : j = m + 1
            · left
              have h0 := hans_m j (by omega) (by omega)
              rw [bitZ2_eq_boolToZ2_testBit] at h0
              cases ht : ans.testBit j
              · rfl
              · simp [ht] at h0
            · right
              rw [testBit_shiftLeft']
              by_cases hge : bI ≤ j
              · simp only [hge, decide_true, Bool.true_and]
                have hlt_pow : Nat.xor bcI blI < 2 ^ (j - bI) :=
                  calc Nat.xor bcI blI < 2 ^ 1 := hxorI_lt
                    _ ≤ 2 ^ (j - bI) := Nat.pow_le_pow_right (by norm_num) (by omega)
                exact Nat.testBit_lt_two_pow hlt_pow
              · simp [hge]
          rw [bitZ2_lor_of_testBit_disjoint hdisj, bitZ2_shiftLeft]
          by_cases hj : j = m + 1
          · subst hj
            simp only [hbI, le_refl, ↓reduceIte, Nat.sub_self, hans_m (m + 1) (by omega) (le_refl _),
              zero_add, bitZ2_xor]
          · simp only [hj, ↓reduceIte]
            by_cases hge : bI ≤ j
            · simp only [hge, ↓reduceIte]
              have hlt_pow : Nat.xor bcI blI < 2 ^ (j - bI) :=
                calc Nat.xor bcI blI < 2 ^ 1 := hxorI_lt
                  _ ≤ 2 ^ (j - bI) := Nat.pow_le_pow_right (by norm_num) (by omega)
              rw [bitZ2_eq_zero_of_lt hlt_pow, add_zero]
            · simp [hge]
        have hdvd_prev : 2 ^ m ∣ y := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ m)) hdvd_m
        obtain ⟨h1, h0, hmid⟩ := ihm ans' hdvd_prev (fun j hj1 hjm => by
          rw [hans'_bit j]; simp only [show j ≠ m + 1 by omega, ↓reduceIte]; exact hans_m j hj1 (by omega))
        refine ⟨fun j hj => ?_, ?_, fun b hb1 hbm => ?_⟩
        · rw [h1 j (by omega), hans'_bit j]; simp [show j ≠ m + 1 by omega]
        · rw [h0, hans'_bit 0]; simp
        · by_cases hbe : b = m + 1
          · subst hbe
            rw [h1 (m + 1) (by omega), hans'_bit (m + 1)]
            simp only [↓reduceIte, bcI, blI, mbI, hbI, shiftRight_eq', shiftLeft_eq',
              one_mul, land_one_is_mod, nat_sub_eq]
          · exact hmid b hb1 (by omega)
  intro e bit0 hdvd hb0
  obtain ⟨hhi, h0, hmid⟩ := hgen e bit0 hdvd (fun j hj1 _ =>
    bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hb0 hj1))
  refine ⟨?_, h0, hmid⟩
  refine nat_lt_two_pow_of_bitZ2 fun j hj => ?_
  rw [hhi j (by omega)]
  exact bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hb0 (by omega))

/-! ### 4.2 Exact Soundness of `SecpCert12.secpStripFast12` -/

private lemma fsRaw_lt2 : ∀ (fuel n m a b s : ℕ), s < 2 → SecpCert12.fsRaw fuel n m a b s < 2
  | 0, _, _, _, _, _, hs => hs
  | f + 1, n, m, a, b, s, hs => by
      unfold SecpCert12.fsRaw
      cases Nat.beq n 0
      · simp only [Bool.cond_false]
        refine fsRaw_lt2 f _ _ _ _ _ ?_
        refine nat_lt_two_pow_of_bitZ2 (n := 1) fun j hj => ?_
        rw [bitZ2_xor, bitZ2_xor, bitZ2_land, bitZ2_land,
            bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hs hj)]
        have h1 : bitZ2 1 j = 0 := bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two (by norm_num) hj)
        simp [h1]
      · simp only [Bool.cond_true]; exact hs

private lemma strip_v_mod {p y : ℕ} (hy_pos : 0 < y) (j : ℕ) :
    y * ((j * p + y - 1) / y) - j * p = (j * ((y - p % y) % y)) % y := by
  set lo_j := (j * p + y - 1) / y
  set v_j := y * lo_j - j * p
  have hge : j * p ≤ y * lo_j := by
    dsimp only [lo_j]
    have := Nat.div_add_mod (j * p + y - 1) y
    have := Nat.mod_lt (j * p + y - 1) hy_pos
    omega
  have hlt : v_j < y := by
    dsimp only [v_j, lo_j]
    have := Nat.div_add_mod (j * p + y - 1) y; omega
  have h0 : (v_j + j * p) % y = 0 := by
    have : v_j + j * p = y * lo_j := by dsimp [v_j]; omega
    rw [this, Nat.mul_mod_right]
  have h1 : (j * ((y - p % y) % y) + j * p) % y = 0 := by
    rw [← mul_add]
    have hc : (y - p % y) % y + p % y = y ∨ (y - p % y) % y + p % y = 0 := by
      by_cases hpy : p % y = 0
      · right; simp [hpy]
      · left
        have hpy_lt : p % y < y := Nat.mod_lt p hy_pos
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hsum_mod : ((y - p % y) % y + p) % y = 0 := by
      rw [Nat.add_mod, Nat.mod_mod]
      rcases hc with hc | hc <;> simp [hc]
    rw [Nat.mul_mod, hsum_mod]; simp
  set a := v_j; set b := (j * ((y - p % y) % y)) % y
  have ha : a < y := hlt; have hb : b < y := Nat.mod_lt _ hy_pos
  set c := (j * p) % y; have hc : c < y := Nat.mod_lt _ hy_pos
  have hab : (a + c) % y = (b + c) % y := by
    have hA : (a + c) % y = 0 := by rw [Nat.add_mod_mod]; exact h0
    have hB : (b + c) % y = 0 := by
      have : (b + j * p) % y = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
      rw [Nat.add_mod_mod]; exact this
    rw [hA, hB]
  by_cases h1c : a + c < y <;> by_cases h2c : b + c < y
  · rw [Nat.mod_eq_of_lt h1c, Nat.mod_eq_of_lt h2c] at hab; omega
  · rw [Nat.mod_eq_of_lt h1c, show b + c = (b + c - y) + y by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hab; omega
  · rw [Nat.mod_eq_of_lt h2c, show a + c = (a + c - y) + y by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hab; omega
  · rw [show a + c = (a + c - y) + y by omega, show b + c = (b + c - y) + y by omega,
        Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab
    omega

private lemma strip_div_scale {y u e b b' v0 t : ℕ} (hy_ue : y = u * 2 ^ e) (hb : b' + e = b)
    (hv0 : v0 < y) :
    (t * 2 ^ b + y - 1 - v0) / y = (t * 2 ^ b' + u - 1 - v0 / 2 ^ e) / u := by
  set vq := v0 / 2 ^ e
  set vr := v0 % 2 ^ e
  have h2e_pos : 0 < 2 ^ e := Nat.two_pow_pos e
  have hvq_lt : vq < u := (Nat.div_lt_iff_lt_mul h2e_pos).mpr (by rw [← hy_ue]; exact hv0)
  have hvr_lt : vr < 2 ^ e := Nat.mod_lt v0 h2e_pos
  have hdm := Nat.div_add_mod v0 (2 ^ e)
  have htb : t * 2 ^ b = (t * 2 ^ b') * 2 ^ e := by rw [mul_assoc, ← pow_add, hb]
  have hnum : t * 2 ^ b + y - 1 - v0 = (t * 2 ^ b' + u - 1 - vq) * 2 ^ e + (2 ^ e - 1 - vr) := by
    have h1 : (t * 2 ^ b' + u - 1 - vq) * 2 ^ e + 2 ^ e = (t * 2 ^ b' + u - vq) * 2 ^ e := by
      rw [Nat.sub_right_comm]
      cases h : t * 2 ^ b' + u - vq with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; ring
    have h2 : (t * 2 ^ b' + u - vq) * 2 ^ e + vq * 2 ^ e = (t * 2 ^ b' + u) * 2 ^ e := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h3 : (t * 2 ^ b' + u) * 2 ^ e = (t * 2 ^ b') * 2 ^ e + u * 2 ^ e := by ring
    rw [mul_comm (2 ^ e) vq] at hdm
    rw [htb, hy_ue]
    omega
  have hvr_le : 2 ^ e - 1 - vr < 2 ^ e := by omega
  rw [hnum, hy_ue, mul_comm u (2 ^ e), ← Nat.div_div_eq_div_mul,
      mul_comm (t * 2 ^ b' + u - 1 - vq) (2 ^ e), Nat.mul_add_div h2e_pos,
      Nat.div_eq_of_lt hvr_le, add_zero]

private lemma strip_reciprocity_formula {p y L : ℕ} (hp_pos : 0 < p) (hy_pos : 0 < y) (hL_pos : 0 < L)
    (b : ℕ) :
    let k := (y * (L - 1)) / p
    let lo : ℕ → ℕ := fun j => (j * p + y - 1) / y
    let v : ℕ → ℕ := fun j => y * lo j - j * p
    let lastVal := y * (L - 1) - k * p
    (∑ x ∈ Finset.range L, bitZ2 ((x * y) % p) b) =
      ((lo k : ℕ) : ZMod 2) * (((p - 1) / 2 ^ b : ℕ) : ZMod 2) +
      (∑ t ∈ Finset.Icc 1 ((p - 1) / 2 ^ b),
        ∑ j ∈ Finset.range k, (((t * 2 ^ b + y - 1 - v j) / y : ℕ) : ZMod 2)) +
      (((L - lo k : ℕ) : ZMod 2) * ((lastVal / 2 ^ b : ℕ) : ZMod 2) +
       ∑ t ∈ Finset.Icc 1 (lastVal / 2 ^ b),
        (((t * 2 ^ b + y - 1 - v k) / y : ℕ) : ZMod 2)) := by
  intro k lo v lastVal
  have hlo_ge : ∀ j, j * p ≤ y * lo j := fun j => by
    dsimp only [lo]
    have := Nat.div_add_mod (j * p + y - 1) y
    have := Nat.mod_lt (j * p + y - 1) hy_pos
    omega
  have hv_lt : ∀ j, v j < y := fun j => by
    dsimp only [v, lo]
    have := Nat.div_add_mod (j * p + y - 1) y; omega
  have hlo_mono : ∀ j, lo j ≤ lo (j + 1) := fun j =>
    Nat.div_le_div_right (by
      have : (j + 1) * p = j * p + p := by ring
      omega)
  have hlo_k_lt : lo k < L := by
    dsimp only [lo]
    have hkp_le : k * p ≤ y * (L - 1) := by dsimp only [k]; rw [mul_comm]; exact Nat.mul_div_le _ _
    have h1 : k * p + y - 1 < L * y := by
      have : y * (L - 1) + y = L * y := by cases h : L with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    exact (Nat.div_lt_iff_lt_mul hy_pos).mpr h1
  have hlo_k1_ge : L ≤ lo (k + 1) := by
    dsimp only [lo]
    have hlt_yL : y * (L - 1) < (k + 1) * p := by
      have := Nat.lt_mul_div_succ (y * (L - 1)) hp_pos
      dsimp only [k]; nlinarith
    refine (Nat.le_div_iff_mul_le hy_pos).mpr ?_
    have : L * y = y * (L - 1) + y := by cases h : L with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  rw [strip_partition_sum hp_pos hy_pos hL_pos]
  dsimp only
  rw [Finset.sum_range_succ]
  congr 1
  · have hcomp : ∀ j ∈ Finset.range k,
        (∑ i ∈ Finset.range (min L (lo (j + 1)) - lo j), bitZ2 (v j + y * i) b) =
          ((lo (j + 1) - lo j : ℕ) : ZMod 2) * (((p - 1) / 2 ^ b : ℕ) : ZMod 2) +
            ∑ t ∈ Finset.Icc 1 ((p - 1) / 2 ^ b), (((t * 2 ^ b + y - 1 - v j) / y : ℕ) : ZMod 2) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hhi_j : min L (lo (j + 1)) = lo (j + 1) := by
        have : lo (j + 1) ≤ lo k :=
          Nat.div_le_div_right (by have : (j + 1) * p ≤ k * p := Nat.mul_le_mul_right p (by omega); omega)
        exact min_eq_right (by omega)
      rw [hhi_j]
      refine threshold_reciprocity hy_pos (hv_lt j) ?_ ?_
      · intro hpos
        have hlt1 : y * (lo (j + 1) - 1) < (j + 1) * p := by
          have hdm := Nat.div_add_mod ((j + 1) * p + y - 1) y
          have h2 : y * (lo (j + 1) - 1) + y = y * lo (j + 1) := by
            cases h : lo (j + 1) with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
          dsimp only [lo] at h2 ⊢; omega
        have hge := hlo_ge j
        have heq : v j + y * (lo (j + 1) - lo j - 1) = y * (lo (j + 1) - 1) - j * p := by
          have : lo j + (lo (j + 1) - lo j - 1) = lo (j + 1) - 1 := by omega
          have hmul : y * lo j + y * (lo (j + 1) - lo j - 1) = y * (lo (j + 1) - 1) := by rw [← mul_add, this]
          dsimp only [v]; omega
        rw [heq]
        have : (j + 1) * p = j * p + p := by ring
        omega
      · have hge_j := hlo_ge j; have hge_j1 := hlo_ge (j + 1); have hle_j := hlo_mono j
        have heq : v j + y * (lo (j + 1) - lo j) = y * lo (j + 1) - j * p := by
          have : lo j + (lo (j + 1) - lo j) = lo (j + 1) := by omega
          have hmul : y * lo j + y * (lo (j + 1) - lo j) = y * lo (j + 1) := by rw [← mul_add, this]
          dsimp only [v]; omega
        rw [heq]
        have : (j + 1) * p = j * p + p := by ring
        omega
    rw [Finset.sum_congr rfl hcomp, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
    congr 1
    rw [← Nat.cast_sum]
    have hlo0 : lo 0 = 0 := by dsimp [lo]; exact Nat.div_eq_of_lt (by omega)
    have htele : ∀ m, ∑ j ∈ Finset.range m, (lo (j + 1) - lo j) = lo m := by
      intro m; induction m with
      | zero => simp [hlo0]
      | succ m ihm => rw [Finset.sum_range_succ, ihm]; have := hlo_mono m; omega
    rw [htele k]
  · rw [min_eq_left hlo_k1_ge]
    refine threshold_reciprocity hy_pos (hv_lt k) ?_ ?_
    · intro _
      have hge := hlo_ge k
      have heq : v k + y * (L - lo k - 1) = y * (L - 1) - k * p := by
        have : lo k + (L - lo k - 1) = L - 1 := by omega
        have hmul : y * lo k + y * (L - lo k - 1) = y * (L - 1) := by rw [← mul_add, this]
        dsimp only [v]; omega
      rw [heq]
    · have hge := hlo_ge k
      have hkp_le : k * p ≤ y * (L - 1) := by dsimp only [k]; rw [mul_comm]; exact Nat.mul_div_le _ _
      have heq : v k + y * (L - lo k) = y * L - k * p := by
        have : lo k + (L - lo k) = L := by omega
        have hmul : y * lo k + y * (L - lo k) = y * L := by rw [← mul_add, this]
        dsimp only [v]; omega
      have hLy : y * L = y * (L - 1) + y := by cases h : L with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
      rw [heq]; dsimp only [lastVal]; omega

private lemma forceZero_eq {α : Type} (x : ℕ) (f : ℕ → α) :
    cond (Nat.beq x 0) (f 0) (f x) = f x := by
  cases hx : Nat.beq x 0
  · rfl
  · have h := Nat.eq_of_beq_eq_true hx; subst h; rfl

private lemma secpStripFast12_elim {y w : ℕ} (hy : y ≠ 0) (P : ℕ → Prop)
    (h : ∀ (p L e u J k loLast vLast lastVal maskY cY Ay maskU Pc0 omRev Pc vLastHi Pl0 Pl nHi wCompHi wLastHi ansHi bit0 ansLo : ℕ),
      p = SecpCert12.secpP → L = 2 ^ w → e = SecpCert12.ctzLoop 14 y 0 → u = y / 2 ^ e →
      J = (y * (L - 1)) / p + 1 → k = J - 1 → loLast = (k * p + y - 1) / y →
      vLast = y * loLast - k * p → lastVal = y * (L - 1) - k * p →
      maskY = 2 ^ y - 1 → cY = (y - p % y) % y → Ay = SecpCert12.buildA 13 y maskY cY k →
      maskU = 2 ^ u - 1 →
      Pc0 = cond (Nat.beq e 0) (SecpCert12.suffXor12No0 maskU (SecpCert12.buildA 13 u maskU (p % u) k))
        (SecpCert12.extractRevTree (SecpCert12.prefXor12 maskY Ay) e u 11 0) →
      omRev = cond (Nat.beq u 1) 0 (SecpCert12.oddMaskRev u) →
      Pc = cond (Nat.beq (Nat.land k 1) 1) (Nat.xor Pc0 omRev) Pc0 →
      vLastHi = vLast / 2 ^ e →
      Pl0 = cond (Nat.ble u (vLastHi + 1)) 0 (Nat.shiftLeft (2 ^ (u - 1 - vLastHi) - 1) 1) →
      Pl = Nat.xor Pl0 omRev → nHi = 256 - e →
      wCompHi = SecpCert12.evalOddD12 u ((p - 1) / 2 ^ e) Pc nHi (Nat.land loLast 1) →
      wLastHi = SecpCert12.evalOddD12 u (lastVal / 2 ^ e) Pl nHi (Nat.land (L - loLast) 1) →
      ansHi = Nat.shiftLeft (Nat.xor wCompHi wLastHi) e →
      bit0 = SecpCert12.fsRaw 64 L p y 0 0 →
      ansLo = SecpCert12.lowBitsLoop12 p y maskY Ay k loLast vLast lastVal L e bit0 →
      P (Nat.lor ansHi ansLo)) :
    P (SecpCert12.secpStripFast12 y w) := by
  unfold SecpCert12.secpStripFast12
  rw [nat_beq_false hy, Bool.cond_false]
  have hf1 : ∀ u zc pc nh lo1,
      cond (Nat.beq pc 0) (SecpCert12.evalOddD12 u zc 0 nh lo1) (SecpCert12.evalOddD12 u zc pc nh lo1) =
        SecpCert12.evalOddD12 u zc pc nh lo1 := fun u zc pc nh lo1 =>
    forceZero_eq pc (fun x => SecpCert12.evalOddD12 u zc x nh lo1)
  have hf2 : ∀ p y mY ay k loL vL lv L e b0,
      cond (Nat.beq ay 0) (SecpCert12.lowBitsLoop12 p y mY 0 k loL vL lv L e b0)
        (SecpCert12.lowBitsLoop12 p y mY ay k loL vL lv L e b0) =
        SecpCert12.lowBitsLoop12 p y mY ay k loL vL lv L e b0 := fun p y mY ay k loL vL lv L e b0 =>
    forceZero_eq ay (fun x => SecpCert12.lowBitsLoop12 p y mY x k loL vL lv L e b0)
  simp -zeta -zetaDelta only [shiftLeft_one_eq, shiftRight_eq', hf1, hf2]
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Exact soundness of `SecpCert12.secpStripFast12` for `w ∈ {254, 255}` and ANY `y < 4096`. -/
theorem secpStripFast12_sound {y w : ℕ} (hw : w = 255 ∨ w = 254) (hy_lt : y < 4096) :
    ∀ b < 256, bitZ2 (SecpCert12.secpStripFast12 y w) b =
      ∑ x ∈ Finset.range (2 ^ w), bitZ2 ((x * y) % secp256k1P) b := by
  by_cases hy0 : y = 0
  · subst hy0; intro b _; simp [SecpCert12.secpStripFast12, bitZ2_zero]
  · have hy_pos : 0 < y := Nat.pos_of_ne_zero hy0
    change ∀ b < 256, bitZ2 (SecpCert12.secpStripFast12 y w) b =
      ∑ x ∈ Finset.range (2 ^ w), bitZ2 ((x * y) % SecpCert12.secpP) b
    refine secpStripFast12_elim hy0
      (fun val => ∀ b < 256, bitZ2 val b = ∑ x ∈ Finset.range (2 ^ w), bitZ2 ((x * y) % SecpCert12.secpP) b) ?_
    intro p L e u J k loLast vLast lastVal maskY cY Ay maskU Pc0 omRev Pc vLastHi Pl0 Pl nHi wCompHi wLastHi ansHi bit0 ansLo
      hp_def hL_def he_def hu_def hJ_def hk_def hloLast_def hvLast_def hlastVal_def hmaskY_def hcY_def hAy_def hmaskU_def
      hPc0_def homRev_def hPc_def hvLastHi_def hPl0_def hPl_def hnHi_def hwCompHi_def hwLastHi_def hansHi_def hbit0_def hansLo_def
    rw [← hL_def, ← hp_def]
    have hp_pos : 0 < p := hp_def ▸ secp256k1P_pos
    have hp_odd : p % 2 = 1 := hp_def ▸ secp256k1P_odd
    have hp_lt : p < 2 ^ 256 := hp_def ▸ secp256k1P_lt
    have hL_pos : 0 < L := hL_def ▸ Nat.two_pow_pos w
    obtain ⟨_, he_lt14, hdvd_e, hu_odd⟩ := ctzLoop_spec 14 y 0 hy_pos (by norm_num; omega)
    simp only [Nat.sub_zero, ← he_def, ← hu_def] at he_lt14 hdvd_e hu_odd
    have hy_ue : y = u * 2 ^ e := by rw [hu_def]; exact (Nat.div_mul_cancel hdvd_e).symm
    have hu_pos : 0 < u := by rw [hu_def]; exact Nat.div_pos (Nat.le_of_dvd hy_pos hdvd_e) (Nat.two_pow_pos e)
    have he_lt12 : e < 12 := by
      by_contra hge
      have h2e : 2 ^ 12 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 4096 ≤ y := by
        calc 4096 = 2 ^ 12 := by norm_num
          _ ≤ 1 * 2 ^ e := by rw [one_mul]; exact h2e
          _ ≤ u * 2 ^ e := Nat.mul_le_mul_right _ hu_pos
          _ = y := hy_ue.symm
      omega
    have hu_le_y : u ≤ y := hu_def ▸ Nat.div_le_self y _
    have hk_eq : k = (y * (L - 1)) / p := by rw [hk_def, hJ_def]; exact Nat.add_sub_cancel _ 1
    have hk_lt : k < 4096 := by
      rw [hk_eq]
      refine (Nat.div_lt_iff_lt_mul hp_pos).mpr ?_
      have hL_lt_p : L < p := by
        rw [hL_def, hp_def]
        rcases hw with rfl | rfl
        · exact secp256k1P_gt_half
        · have : 2 ^ 254 < 2 ^ 255 := by norm_num
          exact lt_trans this secp256k1P_gt_half
      calc y * (L - 1) ≤ y * p := Nat.mul_le_mul_left y (by omega)
        _ < 4096 * p := Nat.mul_lt_mul_of_pos_right hy_lt hp_pos
    let lo : ℕ → ℕ := fun j => (j * p + y - 1) / y
    let v : ℕ → ℕ := fun j => y * lo j - j * p
    have hlo_k : lo k = loLast := hloLast_def.symm
    have hv_k : v k = vLast := by dsimp only [v]; rw [hlo_k, hvLast_def]
    have hv_lt : ∀ j, v j < y := fun j => by
      dsimp only [v, lo]
      have := Nat.div_add_mod (j * p + y - 1) y; omega
    have hv_mod : ∀ j, v j = (j * ((y - p % y) % y)) % y := fun j => strip_v_mod hy_pos j
    have hlastVal_lt : lastVal < p := by
      have hdm := Nat.div_add_mod (y * (L - 1)) p
      have hmod := Nat.mod_lt (y * (L - 1)) hp_pos
      rw [mul_comm p _] at hdm
      have : lastVal = (y * (L - 1)) % p := by rw [hlastVal_def, hk_eq]; omega
      omega
    have hstrip_formula : ∀ b,
        (∑ x ∈ Finset.range L, bitZ2 ((x * y) % p) b) =
          ((loLast : ℕ) : ZMod 2) * (((p - 1) / 2 ^ b : ℕ) : ZMod 2) +
          (∑ t ∈ Finset.Icc 1 ((p - 1) / 2 ^ b),
            ∑ j ∈ Finset.range k, (((t * 2 ^ b + y - 1 - v j) / y : ℕ) : ZMod 2)) +
          (((L - loLast : ℕ) : ZMod 2) * ((lastVal / 2 ^ b : ℕ) : ZMod 2) +
           ∑ t ∈ Finset.Icc 1 (lastVal / 2 ^ b),
            (((t * 2 ^ b + y - 1 - vLast) / y : ℕ) : ZMod 2)) := fun b => by
      have hf := strip_reciprocity_formula hp_pos hy_pos hL_pos b
      dsimp only at hf
      simpa only [← hk_eq, ← hloLast_def, ← hvLast_def, ← hlastVal_def] using hf
    have hcY_lt : cY < y := hcY_def ▸ Nat.mod_lt _ hy_pos
    obtain ⟨hAy_lt, hAy_bit⟩ := buildA_spec 13 y cY k hy_pos hcY_lt (by norm_num; omega)
    have hAy_eq : SecpCert12.buildA 13 y (2 ^ y - 1) cY k = Ay := by rw [← hmaskY_def, ← hAy_def]
    rw [hAy_eq] at hAy_lt hAy_bit
    have hAy_v : ∀ w < y, bitZ2 Ay w = ∑ j ∈ Finset.range k, if v j = w then (1 : ZMod 2) else 0 := by
      intro w hw_y
      rw [hAy_bit w hw_y]
      refine Finset.sum_congr rfl fun j _ => by rw [hv_mod j, ← hcY_def]
    have hPc0_spec : Pc0 < 2 ^ u ∧ bitZ2 Pc0 0 = 0 ∧
        ∀ m < u, bitZ2 Pc0 ((u - m) % u) = ∑ j ∈ Finset.range k, if v j / 2 ^ e < m then (1 : ZMod 2) else 0 := by
      rw [hPc0_def]
      by_cases he0 : e = 0
      · have hbe : Nat.beq e 0 = true := by rw [he0]; rfl
        simp only [hbe, Bool.cond_true]
        rw [hmaskU_def]
        have hu_y : u = y := by rw [hu_def, he0]; simp
        obtain ⟨h1, h2, h3⟩ := suffXorNo0_buildA_spec (steps := 12) (fuel := 13)
          (y := u) (p := p) (k := k) hu_pos (by norm_num; omega) (by norm_num; omega)
        refine ⟨h1, h2, fun m hm => ?_⟩
        unfold SecpCert12.suffXor12No0
        rw [h3 m hm]
        refine Finset.sum_congr rfl fun j _ => by
          have : v j / 2 ^ e = v j := by rw [he0]; simp
          rw [this, hv_mod j, hu_y]
      · have hbe : Nat.beq e 0 = false := nat_beq_false he0
        simp only [hbe, Bool.cond_false]
        obtain ⟨hPy_lt, hPy_bit⟩ := prefXor12_spec (A := Ay) hy_pos (by omega)
        rw [← hmaskY_def] at hPy_lt hPy_bit
        have hu_lt2048 : u < 2048 := by
          have h2e : 2 ≤ 2 ^ e := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hle : u * 2 ≤ u * 2 ^ e := Nat.mul_le_mul_left u h2e
          rw [← hy_ue] at hle
          omega
        have hlt_u : SecpCert12.extractRevTree (SecpCert12.prefXor12 maskY Ay) e u 11 0 < 2 ^ u := by
          refine nat_lt_two_pow_of_bitZ2 fun j hj => ?_
          rw [extractRevTree_spec]
          rw [ite_eq_right (by omega)]
        have hbit0_0 : bitZ2 (SecpCert12.extractRevTree (SecpCert12.prefXor12 maskY Ay) e u 11 0) 0 = 0 := by
          rw [extractRevTree_spec]
          simp
        refine ⟨hlt_u, hbit0_0, fun m hm => ?_⟩
        by_cases hm0 : m = 0
        · subst hm0; simp [Nat.mod_self, hbit0_0]
        · have hmod : (u - m) % u = u - m := Nat.mod_eq_of_lt (by omega)
          rw [hmod, extractRevTree_spec]
          have hcond : 0 < u - m ∧ u - m < u ∧ 0 + 1 ≤ u - (u - m) ∧ u - (u - m) < 0 + 1 + 2 ^ 11 := by
            have h11 : (2 : ℕ) ^ 11 = 2048 := by norm_num
            omega
          rw [ite_eq_left hcond, show u - (u - m) = m by omega]
          have hme_lt : m * 2 ^ e < y := by rw [hy_ue]; exact Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos e)
          rw [hPy_bit (m * 2 ^ e) hme_lt]
          have hrew : ∀ w ∈ Finset.range (m * 2 ^ e),
              bitZ2 Ay w = ∑ j ∈ Finset.range k, if v j = w then (1 : ZMod 2) else 0 :=
            fun w hw_m => hAy_v w (lt_trans (Finset.mem_range.mp hw_m) hme_lt)
          rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hiff : v j / 2 ^ e < m ↔ v j < m * 2 ^ e := Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)
          simp only [hiff]
          by_cases hlt : v j < m * 2 ^ e
          · simp only [hlt, ↓reduceIte]
            rw [Finset.sum_eq_single (v j)]
            · simp
            · intro w _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
          · simp only [hlt, ↓reduceIte]
            refine Finset.sum_eq_zero fun w hw_m => ?_
            simp only [Finset.mem_range] at hw_m
            have : v j ≠ w := by omega
            simp [this]
    have hom_spec : omRev < 2 ^ u ∧ bitZ2 omRev 0 = 0 ∧
        ∀ m < u, bitZ2 omRev ((u - m) % u) = ((m : ℕ) : ZMod 2) := by
      rw [homRev_def]
      by_cases hu1 : u = 1
      · have hbu : Nat.beq u 1 = true := by rw [hu1]; rfl
        simp only [hbu, Bool.cond_true]
        refine ⟨Nat.two_pow_pos u, bitZ2_zero 0, fun m hm => ?_⟩
        have hm0 : m = 0 := by omega
        subst hm0; simp [bitZ2_zero]
      · have hbu : Nat.beq u 1 = false := nat_beq_false hu1
        simp only [hbu, Bool.cond_false]
        exact oddMaskRev_spec hu_odd (by omega)
    have hPc_lt : Pc < 2 ^ u := by
      rw [hPc_def]; cases Nat.beq (Nat.land k 1) 1
      · exact hPc0_spec.1
      · simp only [Bool.cond_true]
        refine nat_lt_two_pow_of_bitZ2 fun j hj => ?_
        rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hPc0_spec.1 (Nat.pow_le_pow_right (by norm_num) hj)),
            bitZ2_eq_zero_of_lt (lt_of_lt_of_le hom_spec.1 (Nat.pow_le_pow_right (by norm_num) hj)), add_zero]
    have hPc_0 : bitZ2 Pc 0 = 0 := by
      rw [hPc_def]; cases Nat.beq (Nat.land k 1) 1
      · exact hPc0_spec.2.1
      · simp only [Bool.cond_true]; rw [bitZ2_xor, hPc0_spec.2.1, hom_spec.2.1, add_zero]
    have hPc_bit : ∀ m < u, bitZ2 Pc ((u - m) % u) =
        ((k : ℕ) : ZMod 2) * ((m : ℕ) : ZMod 2) +
          ∑ j ∈ Finset.range k, if v j / 2 ^ e < m then (1 : ZMod 2) else 0 := by
      intro m hm
      rw [hPc_def, land_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · have hbe : Nat.beq (k % 2) 1 = false := by rw [h0]; rfl
        have hk0 : ((k : ℕ) : ZMod 2) = 0 := by rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h0
        simp only [hbe, Bool.cond_false, hk0, zero_mul, zero_add, hPc0_spec.2.2 m hm]
      · have hbe : Nat.beq (k % 2) 1 = true := by rw [h1]; rfl
        have hk1 : ((k : ℕ) : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, h1]; rfl
        simp only [hbe, Bool.cond_true, hk1, one_mul, bitZ2_xor, hPc0_spec.2.2 m hm, hom_spec.2.2 m hm, add_comm]
    have hvLastHi_lt : vLastHi < u := by
      rw [hvLastHi_def]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr (by rw [← hy_ue, ← hv_k]; exact hv_lt k)
    have hPl0_lt : Pl0 < 2 ^ u := by
      rw [hPl0_def]
      by_cases hv1 : u ≤ vLastHi + 1
      · have hble : Nat.ble u (vLastHi + 1) = true := Nat.ble_eq.mpr hv1
        simp only [hble, Bool.cond_true]; exact Nat.two_pow_pos u
      · have hble : Nat.ble u (vLastHi + 1) = false := by
          cases h : Nat.ble u (vLastHi + 1)
          · rfl
          · exact absurd (Nat.ble_eq.mp h) hv1
        simp only [hble, Bool.cond_false]
        rw [shiftLeft_eq']
        have hpow_le : 2 ^ (u - 1 - vLastHi) * 2 ≤ 2 ^ u := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpos : 1 ≤ 2 ^ (u - 1 - vLastHi) := Nat.two_pow_pos _
        have hmul_lt : (2 ^ (u - 1 - vLastHi) - 1) * 2 ^ 1 < 2 ^ (u - 1 - vLastHi) * 2 := by
          rw [pow_one, Nat.sub_mul, one_mul]; omega
        omega
    have hPl0_bit : ∀ m < u, bitZ2 Pl0 ((u - m) % u) = if vLastHi < m then 1 else 0 := by
      intro m hm
      rw [hPl0_def]
      by_cases hv1 : u ≤ vLastHi + 1
      · have hble : Nat.ble u (vLastHi + 1) = true := Nat.ble_eq.mpr hv1
        simp only [hble, Bool.cond_true, bitZ2_zero, show ¬ vLastHi < m by omega, ↓reduceIte]
      · have hble : Nat.ble u (vLastHi + 1) = false := by
          cases h : Nat.ble u (vLastHi + 1)
          · rfl
          · exact absurd (Nat.ble_eq.mp h) hv1
        simp only [hble, Bool.cond_false]
        rw [bitZ2_shiftLeft]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · rw [Nat.mod_eq_of_lt (by omega : u - m < u)]
          simp only [show 1 ≤ u - m by omega, ↓reduceIte]
          rw [bitZ2_two_pow_sub_one]
          have hiff : u - m - 1 < u - 1 - vLastHi ↔ vLastHi < m := by omega
          simp [hiff]
    have hPl_lt : Pl < 2 ^ u := by
      rw [hPl_def]
      refine nat_lt_two_pow_of_bitZ2 fun j hj => ?_
      rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hPl0_lt (Nat.pow_le_pow_right (by norm_num) hj)),
          bitZ2_eq_zero_of_lt (lt_of_lt_of_le hom_spec.1 (Nat.pow_le_pow_right (by norm_num) hj)), add_zero]
    have hPl_0 : bitZ2 Pl 0 = 0 := by
      rw [hPl_def, bitZ2_xor, hom_spec.2.1, add_zero]; simpa using hPl0_bit 0 hu_pos
    have hPl_bit : ∀ m < u, bitZ2 Pl ((u - m) % u) = ((m : ℕ) : ZMod 2) + if vLastHi < m then 1 else 0 := by
      intro m hm; rw [hPl_def, bitZ2_xor, hPl0_bit m hm, hom_spec.2.2 m hm, add_comm]
    have hZc_lt : (p - 1) / 2 ^ e < 2 ^ nHi :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr (by rw [← pow_add, show nHi + e = 256 by omega]; omega)
    have hZl_lt : lastVal / 2 ^ e < 2 ^ nHi :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr (by rw [← pow_add, show nHi + e = 256 by omega]; omega)
    have hlo_len : Nat.land loLast 1 ≤ 1 := by rw [land_one_is_mod]; omega
    have hrem_len : Nat.land (L - loLast) 1 ≤ 1 := by rw [land_one_is_mod]; omega
    obtain ⟨hwC0, hwChi, hwCmid⟩ := evalOddD12_sound hu_odd (by omega) hZc_lt hPc_lt hPc_0 hlo_len
    obtain ⟨hwL0, hwLhi, hwLmid⟩ := evalOddD12_sound hu_odd (by omega) hZl_lt hPl_lt hPl_0 hrem_len
    rw [← hwCompHi_def] at hwC0 hwChi hwCmid
    rw [← hwLastHi_def] at hwL0 hwLhi hwLmid
    have hbit0_lt2 : bit0 < 2 := hbit0_def ▸ fsRaw_lt2 64 L p y 0 0 (by omega)
    have hbit0_sound : bitZ2 bit0 0 = ∑ x ∈ Finset.range L, bitZ2 ((x * y) % p) 0 := by
      rw [← natCast_z2_eq_bit0, hL_def, bit0_mod_odd_sum hp_odd (by rcases hw with rfl | rfl <;> omega)]
      have hmod_lt : y % p < 2 ^ (64 / 2) := by
        have := Nat.mod_le y p; norm_num; omega
      have hfs := fsRaw_sound 64 L p y 0 0 hp_pos (by omega) hmod_lt
      rw [hbit0_def, hfs, Nat.cast_zero, zero_add, hL_def]
    obtain ⟨hansLo_lt, hansLo_0, hansLo_mid⟩ :=
      lowBitsLoop12_spec p y Ay k loLast vLast lastVal L hy_pos (by omega) e bit0 hdvd_e hbit0_lt2
    have hansLo_eq : SecpCert12.lowBitsLoop12 p y (2 ^ y - 1) Ay k loLast vLast lastVal L e bit0 = ansLo := by
      rw [← hmaskY_def, ← hansLo_def]
    rw [hansLo_eq] at hansLo_lt hansLo_0 hansLo_mid
    intro b hb
    have hdisj_b : ansHi.testBit b = false ∨ ansLo.testBit b = false := by
      by_cases hbe : b ≤ e
      · left
        rw [hansHi_def, testBit_shiftLeft']
        by_cases hge : e ≤ b
        · have heq : b = e := by omega
          subst heq
          simp only [le_refl, decide_true, Bool.true_and, Nat.sub_self, testBit_xor']
          have h1 : wCompHi.testBit 0 = false := by
            rw [bitZ2_eq_boolToZ2_testBit] at hwC0
            cases ht : wCompHi.testBit 0
            · rfl
            · simp [ht] at hwC0
          have h2 : wLastHi.testBit 0 = false := by
            rw [bitZ2_eq_boolToZ2_testBit] at hwL0
            cases ht : wLastHi.testBit 0
            · rfl
            · simp [ht] at hwL0
          simp [h1, h2]
        · simp [hge]
      · right
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hansLo_lt (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [bitZ2_lor_of_testBit_disjoint hdisj_b]
    by_cases hb0 : b = 0
    · subst hb0
      have hhi0 : bitZ2 ansHi 0 = 0 := by
        rw [hansHi_def, bitZ2_shiftLeft]
        by_cases he0 : e = 0
        · simp only [he0, le_refl, ↓reduceIte, Nat.sub_self, bitZ2_xor, hwC0, hwL0, add_zero]
        · simp only [show ¬ e ≤ 0 by omega, ↓reduceIte]
      rw [hhi0, zero_add, hansLo_0, hbit0_sound]
    · by_cases hbe : b ≤ e
      · have hhi0 : bitZ2 ansHi b = 0 := by
          rw [hansHi_def, bitZ2_shiftLeft]
          by_cases hge : e ≤ b
          · have heq : b = e := by omega
            subst heq; simp only [le_refl, ↓reduceIte, Nat.sub_self, bitZ2_xor, hwC0, hwL0, add_zero]
          · simp only [hge, ↓reduceIte]
        rw [hhi0, zero_add, hansLo_mid b (by omega) hbe]
        have hdvd_b : 2 ^ b ∣ y := dvd_trans (Nat.pow_dvd_pow 2 hbe) hdvd_e
        have hy_mb : y = (y / 2 ^ b) * 2 ^ b := (Nat.div_mul_cancel hdvd_b).symm
        have hmb_pos : 0 < y / 2 ^ b := Nat.div_pos (Nat.le_of_dvd hy_pos hdvd_b) (Nat.two_pow_pos b)
        have hC := (lowBitFromA12_spec (y := y) (mb := y / 2 ^ b) (b := b) (Zb := (p - 1) / 2 ^ b)
          (Avec := Ay) (nStr := k) (lenOdd := loLast % 2) (by omega) hmb_pos hy_mb (by omega) hAy_lt
          v (fun j _ => hv_lt j) hAy_v (by omega)).2
        have hVlast_lt : 2 ^ vLast < 2 ^ y := Nat.pow_lt_pow_right (by omega) (hv_k ▸ hv_lt k)
        have hVlast_bit : ∀ w < y, bitZ2 (2 ^ vLast) w = ∑ j ∈ Finset.range 1, if vLast = w then (1 : ZMod 2) else 0 := by
          intro w _
          rw [Finset.sum_range_one]
          have := bitZ2_one_shiftLeft vLast w
          rw [shiftLeft_eq', one_mul] at this
          rw [this]
          by_cases heq : vLast = w
          · simp [heq]
          · simp [heq, Ne.symm heq]
        have hL_low := (lowBitFromA12_spec (y := y) (mb := y / 2 ^ b) (b := b) (Zb := lastVal / 2 ^ b)
          (Avec := 2 ^ vLast) (nStr := 1) (lenOdd := (L - loLast) % 2) (by omega) hmb_pos hy_mb (by omega)
          hVlast_lt (fun _ => vLast) (fun _ _ => hv_k ▸ hv_lt k) hVlast_bit (by omega)).2
        rw [← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0, hC, hL_low, hstrip_formula b]
        rw [ZMod.natCast_mod loLast 2, ZMod.natCast_mod (L - loLast) 2, Finset.sum_range_one, Finset.sum_comm]
      · have hlo0 : bitZ2 ansLo b = 0 :=
          bitZ2_eq_zero_of_lt (lt_of_lt_of_le hansLo_lt (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [hlo0, add_zero, hansHi_def, bitZ2_shiftLeft]
        simp only [show e ≤ b by omega, ↓reduceIte, bitZ2_xor]
        set b' := b - e
        have hb'_pos : 1 ≤ b' := by omega
        have hb'_lt : b' < nHi := by omega
        rw [hwCmid b' hb'_pos hb'_lt, hwLmid b' hb'_pos hb'_lt, hstrip_formula b]
        have hdiv_M : ∀ M, (M / 2 ^ e) / 2 ^ b' = M / 2 ^ b := fun M => by
          rw [Nat.div_div_eq_div_mul, ← pow_add, show e + b' = b by omega]
        have hdiv_strip : ∀ v0 t, v0 < y →
            (((t * 2 ^ b + y - 1 - v0) / y : ℕ) : ZMod 2) =
              (((t * 2 ^ b' + u - 1 - v0 / 2 ^ e) / u : ℕ) : ZMod 2) := fun v0 t hv0 =>
          congrArg (fun n : ℕ => (n : ZMod 2)) (strip_div_scale hy_ue (by omega) hv0)
        rw [hdiv_M (p - 1), hdiv_M lastVal, land_one_is_mod, land_one_is_mod,
            ZMod.natCast_mod loLast 2, ZMod.natCast_mod (L - loLast) 2]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hPc_bit _ (Nat.mod_lt _ hu_pos)]
          have hterm : ∀ j ∈ Finset.range k,
              (((t * 2 ^ b + y - 1 - v j) / y : ℕ) : ZMod 2) =
                (((t * 2 ^ b') % u : ℕ) : ZMod 2) + if v j / 2 ^ e < (t * 2 ^ b') % u then 1 else 0 := by
            intro j _
            rw [hdiv_strip (v j) t (hv_lt j)]
            exact quot_split_odd_mod2 hu_odd ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr (by rw [← hy_ue]; exact hv_lt j)) hb'_pos
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        · congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hPl_bit _ (Nat.mod_lt _ hu_pos), hdiv_strip vLast t (hv_k ▸ hv_lt k), ← hvLastHi_def]
          exact (quot_split_odd_mod2 hu_odd hvLastHi_lt hb'_pos).symm

/-! ### 4.3 Verified `BinTree` Combinators & 256-Face Full-Span Certificate (`D = 264, MC ≥ 518`) -/

private lemma submaskXorTree_build (f : ℕ → ℕ) :
    ∀ (d lo m b : ℕ), m < 2 ^ d →
      bitZ2 (SecpCert12.submaskXorTree (SecpCert12.BinTree.build f d lo) d m) b =
        ∑ y' ∈ (Finset.range (2 ^ d)).filter (fun y' => Nat.land y' m = y'), bitZ2 (f (lo + y')) b
  | 0, lo, m, b, hm => by
      have hm0 : m = 0 := by simp at hm; omega
      subst hm0
      have hset : (Finset.range (2 ^ 0)).filter (fun y' => Nat.land y' 0 = y') = {0} := by decide
      rw [hset]
      simp [SecpCert12.BinTree.build, SecpCert12.submaskXorTree]
  | d + 1, lo, m, b, hm => by
      unfold SecpCert12.BinTree.build SecpCert12.submaskXorTree
      have hland : Nat.land (Nat.shiftRight m d) 1 = (m / 2 ^ d) % 2 := by
        rw [land_one_is_mod, shiftRight_eq']
      have hsh : Nat.shiftLeft 1 d = 2 ^ d := by rw [shiftLeft_eq', one_mul]
      set m0 := m % 2 ^ d
      have hm0_lt : m0 < 2 ^ d := Nat.mod_lt m (Nat.two_pow_pos d)
      have hsub_mod : ∀ (k lo' x : ℕ),
          SecpCert12.submaskXorTree (SecpCert12.BinTree.build f k lo') k x =
          SecpCert12.submaskXorTree (SecpCert12.BinTree.build f k lo') k (x % 2 ^ k) := by
        intro k; induction k with
        | zero => intro _ _; rfl
        | succ k ihk =>
            intro lo' x
            unfold SecpCert12.BinTree.build SecpCert12.submaskXorTree
            have hbit : Nat.land (Nat.shiftRight (x % 2 ^ (k + 1)) k) 1 = Nat.land (Nat.shiftRight x k) 1 := by
              rw [land_one_is_mod, land_one_is_mod, shiftRight_eq', shiftRight_eq']
              have hdm := Nat.div_add_mod x (2 ^ (k + 1))
              have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
              have hdiv : x / 2 ^ k = 2 * (x / 2 ^ (k + 1)) + (x % 2 ^ (k + 1)) / 2 ^ k := by
                have h1 : x = (x % 2 ^ (k + 1)) + 2 ^ k * (2 * (x / 2 ^ (k + 1))) := by
                  calc x = 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + x % 2 ^ (k + 1) := hdm.symm
                    _ = (x % 2 ^ (k + 1)) + 2 ^ k * (2 * (x / 2 ^ (k + 1))) := by rw [hpow]; ring
                conv_lhs => rw [h1]
                rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]; ring
              rw [hdiv, Nat.mul_add_mod]
            rw [hbit]
            have hmod_k : (x % 2 ^ (k + 1)) % 2 ^ k = x % 2 ^ k :=
              Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (Nat.le_succ k))
            cases Nat.beq (Nat.land (Nat.shiftRight x k) 1) 1
            · simp only [Bool.cond_false]; rw [ihk lo' x, ihk lo' (x % 2 ^ (k + 1)), hmod_k]
            · simp only [Bool.cond_true]
              rw [ihk lo' x, ihk lo' (x % 2 ^ (k + 1)),
                  ihk (Nat.add lo' (Nat.shiftLeft 1 k)) x, ihk (Nat.add lo' (Nat.shiftLeft 1 k)) (x % 2 ^ (k + 1)),
                  hmod_k]
      have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have hrange_split : Finset.range (2 ^ (d + 1)) = Finset.range (2 ^ d) ∪ Finset.Ico (2 ^ d) (2 ^ (d + 1)) := by
        ext y'; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint ((Finset.range (2 ^ d)).filter (fun y' => Nat.land y' m = y'))
          ((Finset.Ico (2 ^ d) (2 ^ (d + 1))).filter (fun y' => Nat.land y' m = y')) := by
        rw [Finset.disjoint_left]; intro y' h1 h2; simp at h1 h2; omega
      rw [hrange_split, Finset.filter_union, Finset.sum_union hdisj]
      have hlo_eq : (Finset.range (2 ^ d)).filter (fun y' => Nat.land y' m = y') =
          (Finset.range (2 ^ d)).filter (fun y' => Nat.land y' m0 = y') := by
        ext y'; simp only [Finset.mem_filter, Finset.mem_range]
        refine and_congr_right fun hy' => ?_
        have hland_eq : Nat.land y' m = Nat.land y' m0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [testBit_land, testBit_land]
          by_cases hk : k < d
          · simp [m0, Nat.testBit_mod_two_pow, hk]
          · have h0 : y'.testBit k = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hy' (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [h0]
        rw [hland_eq]
      by_cases hhi : 2 ^ d ≤ m
      · have hq : m / 2 ^ d = 1 := by
          have h1 : 1 ≤ m / 2 ^ d := (Nat.le_div_iff_mul_le (Nat.two_pow_pos d)).mpr (by omega)
          have h2 : m / 2 ^ d < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr (by rw [pow_succ] at hm; linarith)
          omega
        have hbe : Nat.beq (Nat.land (Nat.shiftRight m d) 1) 1 = true := by rw [hland, hq]; rfl
        simp only [hbe, Bool.cond_true, hsh, bitZ2_xor, nat_add_eq]
        rw [hsub_mod d lo m, hsub_mod d (lo + 2 ^ d) m,
            submaskXorTree_build f d lo m0 b hm0_lt,
            submaskXorTree_build f d (lo + 2 ^ d) m0 b hm0_lt, hlo_eq]
        congr 1
        refine Finset.sum_bij (fun y' _ => y' + 2 ^ d) ?_ ?_ ?_ ?_
        · intro y' hy'; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hy' ⊢
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          apply Nat.eq_of_testBit_eq; intro k
          rw [testBit_land]
          have hadd : y' + 2 ^ d = Nat.lor y' (2 ^ d) := by
            refine add_eq_lor_of_land_zero ?_
            apply Nat.eq_of_testBit_eq; intro j
            rw [testBit_land, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases hj : d = j
            · subst hj; simp [Nat.testBit_lt_two_pow hy'.1]
            · simp [hj]
          rw [hadd, testBit_lor, Nat.testBit_two_pow]
          by_cases hk : k < d
          · have hne : d ≠ k := by omega
            have ht := congrArg (fun n => n.testBit k) hy'.2
            rw [testBit_land] at ht
            have hm_tb : m.testBit k = m0.testBit k := by simp [m0, Nat.testBit_mod_two_pow, hk]
            simp [hne, hm_tb, ht]
          · by_cases hkd : d = k
            · subst hkd
              have hm_d : m.testBit d = true := by
                rw [Nat.testBit_eq_decide_div_mod_eq, hq]; rfl
              simp [hm_d]
            · have hy_0 : y'.testBit k = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hy'.1 (Nat.pow_le_pow_right (by omega) (by omega)))
              simp [hkd, hy_0]
        · intro a _ c _ h; omega
        · intro y' hy'; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hy' ⊢
          refine ⟨y' - 2 ^ d, ⟨by omega, ?_⟩, by omega⟩
          apply Nat.eq_of_testBit_eq; intro k
          rw [testBit_land]
          by_cases hk : k < d
          · have hsub_tb : (y' - 2 ^ d).testBit k = y'.testBit k := by
              have h1 : y' = (y' - 2 ^ d) + 2 ^ d := by omega
              have hadd : (y' - 2 ^ d) + 2 ^ d = Nat.lor (y' - 2 ^ d) (2 ^ d) := by
                refine add_eq_lor_of_land_zero ?_
                apply Nat.eq_of_testBit_eq; intro j
                rw [testBit_land, Nat.testBit_two_pow, Nat.zero_testBit]
                by_cases hj : d = j
                · subst hj; simp [Nat.testBit_lt_two_pow (by omega : y' - 2 ^ d < 2 ^ d)]
                · simp [hj]
              have := congrArg (fun n => n.testBit k) (h1.trans hadd)
              rw [testBit_lor, Nat.testBit_two_pow] at this
              have hne : d ≠ k := by omega
              simp [hne] at this
              exact this.symm
            have hm_tb : m0.testBit k = m.testBit k := by simp [m0, Nat.testBit_mod_two_pow, hk]
            have ht := congrArg (fun n => n.testBit k) hy'.2
            rw [testBit_land] at ht
            rw [hsub_tb, hm_tb, ht]
          · have h0 : (y' - 2 ^ d).testBit k = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : y' - 2 ^ d < 2 ^ d) (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [h0]
        · intro y' _; congr 2; omega
      · have hq : m / 2 ^ d = 0 := Nat.div_eq_of_lt (by omega)
        have hbe : Nat.beq (Nat.land (Nat.shiftRight m d) 1) 1 = false := by rw [hland, hq]; rfl
        simp only [hbe, Bool.cond_false]
        rw [hsub_mod d lo m, submaskXorTree_build f d lo m0 b hm0_lt, hlo_eq]
        have hempty : (Finset.Ico (2 ^ d) (2 ^ (d + 1))).filter (fun y' => Nat.land y' m = y') = ∅ := by
          ext y'; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and]
          intro hy' heq
          have htb := congrArg (fun n => n.testBit d) heq
          rw [testBit_land, Nat.testBit_lt_two_pow (by omega : m < 2 ^ d), Bool.and_false] at htb
          have hy_d : y'.testBit d = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have h1 : 1 ≤ y' / 2 ^ d := (Nat.le_div_iff_mul_le (Nat.two_pow_pos d)).mpr (by rw [one_mul]; exact hy'.1)
            have h2 : y' / 2 ^ d < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr (by have hy2 := hy'.2; rw [pow_succ, mul_comm] at hy2; exact hy2)
            have hq1 : y' / 2 ^ d = 1 := by omega
            simp [hq1]
          exact absurd (htb.trans hy_d) (by decide)
        rw [hempty, Finset.sum_empty, add_zero]

def binTreeIsDepth : ℕ → SecpCert12.BinTree → Bool
  | 0, .leaf _ => true
  | d + 1, .node l r => Bool.and (binTreeIsDepth d l) (binTreeIsDepth d r)
  | _, _ => false

private lemma faceRowsTree_isDepth8 : binTreeIsDepth 8 SecpCert12.faceRowsTree = true := rfl

private lemma combineMaskTree_spec :
    ∀ (d : ℕ) (T : SecpCert12.BinTree) (mask b : ℕ),
      binTreeIsDepth d T = true →
      bitZ2 (SecpCert12.combineMaskTree T d mask) b =
        ∑ i ∈ Finset.range (2 ^ d), bitZ2 mask i * bitZ2 (SecpCert12.BinTree.get T d i) b
  | 0, .leaf v, mask, b, _ => by
      simp only [SecpCert12.combineMaskTree, SecpCert12.BinTree.get, pow_zero, Finset.sum_range_one]
      rw [land_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one mask with h0 | h1
      · have hbe : Nat.beq (mask % 2) 1 = false := by rw [h0]; rfl
        have hb0 : bitZ2 mask 0 = 0 := by rw [bitZ2_eq_div]; simp [ZMod.natCast_eq_zero_iff, Nat.dvd_of_mod_eq_zero h0]
        simp [hbe, hb0, bitZ2_zero]
      · have hbe : Nat.beq (mask % 2) 1 = true := by rw [h1]; rfl
        have hb1 : bitZ2 mask 0 = 1 := by rw [bitZ2_eq_div, pow_zero, Nat.div_one, ← ZMod.natCast_mod, h1]; rfl
        simp [hbe, hb1]
  | 0, .node _ _, _, _, h => by simp [binTreeIsDepth] at h
  | d + 1, .leaf _, _, _, h => by simp [binTreeIsDepth] at h
  | d + 1, .node l r, mask, b, h => by
      simp only [binTreeIsDepth, Bool.and_eq_true] at h
      unfold SecpCert12.combineMaskTree
      rw [bitZ2_xor, combineMaskTree_spec d l mask b h.1,
          combineMaskTree_spec d r (Nat.shiftRight mask (Nat.shiftLeft 1 d)) b h.2]
      have hsh : Nat.shiftLeft 1 d = 2 ^ d := by rw [shiftLeft_eq', one_mul]
      rw [hsh, show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ]; ring, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range] at hi
        congr 2
        have hq : i / 2 ^ d = 0 := Nat.div_eq_of_lt hi
        have hbe : Nat.beq (Nat.land (Nat.shiftRight i d) 1) 1 = false := by
          rw [land_one_is_mod, shiftRight_eq', hq]; rfl
        simp only [SecpCert12.BinTree.get, hbe, Bool.cond_false]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range] at hi
        rw [bitZ2_shiftRight, add_comm i (2 ^ d)]
        congr 2
        have hget_add : ∀ (k : ℕ) (U : SecpCert12.BinTree) (x : ℕ), binTreeIsDepth k U = true →
            SecpCert12.BinTree.get U k (x + 2 ^ k) = SecpCert12.BinTree.get U k x := by
          intro k; induction k with
          | zero => intro U x hU; cases U <;> simp_all [binTreeIsDepth, SecpCert12.BinTree.get]
          | succ k ihk =>
              intro U x hU
              cases U with
              | leaf _ => simp [binTreeIsDepth] at hU
              | node u1 u2 =>
                  simp only [binTreeIsDepth, Bool.and_eq_true] at hU
                  unfold SecpCert12.BinTree.get
                  have hbit : Nat.land (Nat.shiftRight (x + 2 ^ (k + 1)) k) 1 = Nat.land (Nat.shiftRight x k) 1 := by
                    rw [land_one_is_mod, land_one_is_mod, shiftRight_eq', shiftRight_eq',
                        pow_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mod_right]
                  rw [hbit]
                  have h2 : x + 2 ^ (k + 1) = (x + 2 ^ k) + 2 ^ k := by rw [pow_succ]; ring
                  cases Nat.beq (Nat.land (Nat.shiftRight x k) 1) 1
                  · simp only [Bool.cond_false]; rw [h2, ihk u1 (x + 2 ^ k) hU.1, ihk u1 x hU.1]
                  · simp only [Bool.cond_true]; rw [h2, ihk u2 (x + 2 ^ k) hU.2, ihk u2 x hU.2]
        have hq : (2 ^ d + i) / 2 ^ d = 1 := by
          rw [add_comm, Nat.add_div_right _ (Nat.two_pow_pos d), Nat.div_eq_of_lt hi]
        have hbe : Nat.beq (Nat.land (Nat.shiftRight (2 ^ d + i) d) 1) 1 = true := by
          rw [land_one_is_mod, shiftRight_eq', hq]; rfl
        simp only [SecpCert12.BinTree.get, hbe, Bool.cond_true]
        rw [add_comm (2 ^ d) i, hget_add d r i h.2]

private lemma popcount12_eq_card {m : ℕ} (hm : m < 4096) :
    SecpCert12.popcount12 m = (Finset.univ.filter fun j : Fin 256 => m.testBit j.1 = true).card := by
  have hbij : (Finset.univ.filter fun j : Fin 256 => m.testBit j.1 = true).card =
      ((Finset.range 12).filter fun k => m.testBit k = true).card := by
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
      refine ⟨?_, hj⟩
      by_contra hge
      have h0 : m.testBit j.1 = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (by calc 4096 = 2 ^ 12 := by norm_num
                                                           _ ≤ 2 ^ j.1 := Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0] at hj; exact absurd hj (by decide)
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, by simp [hk.2], rfl⟩
  rw [hbij, Finset.card_filter]
  have hbit : ∀ k : ℕ, (if m.testBit k = true then 1 else 0) = Nat.land (Nat.shiftRight m k) 1 := by
    intro k
    rw [land_one_is_mod, shiftRight_eq', Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun k _ => hbit k]
  have hsum : ∑ k ∈ Finset.range 12, Nat.land (Nat.shiftRight m k) 1 =
      (Nat.land m 1 + Nat.land (Nat.shiftRight m 1) 1) +
      (Nat.land (Nat.shiftRight m 2) 1 + Nat.land (Nat.shiftRight m 3) 1) +
      ((Nat.land (Nat.shiftRight m 4) 1 + Nat.land (Nat.shiftRight m 5) 1) +
       (Nat.land (Nat.shiftRight m 6) 1 + Nat.land (Nat.shiftRight m 7) 1)) +
      ((Nat.land (Nat.shiftRight m 8) 1 + Nat.land (Nat.shiftRight m 9) 1) +
       (Nat.land (Nat.shiftRight m 10) 1 + Nat.land (Nat.shiftRight m 11) 1)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : Nat.shiftRight m 0 = m := rfl
    rw [h0]; ring
  rw [hsum]
  unfold SecpCert12.popcount12
  simp only [nat_add_eq]

private lemma checkFacesTree_spec :
    ∀ (d lo : ℕ), SecpCert12.checkFacesTree d lo = true →
      ∀ j < 2 ^ d, SecpCert12.checkFaceOne (lo + j) = true
  | 0, lo, h, j, hj => by
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; simpa [SecpCert12.checkFacesTree] using h
  | d + 1, lo, h, j, hj => by
      unfold SecpCert12.checkFacesTree at h
      simp only [Bool.and_eq_true, nat_add_eq, shiftLeft_one_eq] at h
      by_cases hlo : j < 2 ^ d
      · exact checkFacesTree_spec d lo h.1 j hlo
      · have hhi : j - 2 ^ d < 2 ^ d := by rw [pow_succ] at hj; omega
        have := checkFacesTree_spec d (lo + 2 ^ d) h.2 (j - 2 ^ d) hhi
        rwa [show lo + 2 ^ d + (j - 2 ^ d) = lo + j by omega] at this

private lemma checkInvTree_spec :
    ∀ (d lo : ℕ), SecpCert12.checkInvTree d lo = true →
      ∀ j < 2 ^ d, SecpCert12.checkInvOne (lo + j) = true
  | 0, lo, h, j, hj => by
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; simpa [SecpCert12.checkInvTree] using h
  | d + 1, lo, h, j, hj => by
      unfold SecpCert12.checkInvTree at h
      simp only [Bool.and_eq_true, nat_add_eq, shiftLeft_one_eq] at h
      by_cases hlo : j < 2 ^ d
      · exact checkInvTree_spec d lo h.1 j hlo
      · have hhi : j - 2 ^ d < 2 ^ d := by rw [pow_succ] at hj; omega
        have := checkInvTree_spec d (lo + 2 ^ d) h.2 (j - 2 ^ d) hhi
        rwa [show lo + 2 ^ d + (j - 2 ^ d) = lo + j by omega] at this

private lemma secp12_face_ok (i : Fin 256) :
    (264 ≤ SecpCert12.faceWidth i.1 + SecpCert12.popcount12 (SecpCert12.faceMask i.1)) ∧
    ((SecpCert12.faceWidth i.1 = 255 ∧ SecpCert12.faceMask i.1 < 4096 ∧
      SecpCert12.submaskXorTree SecpCert12.t255_full 12 (SecpCert12.faceMask i.1) = SecpCert12.faceRowVal i.1) ∨
     (SecpCert12.faceWidth i.1 = 254 ∧ SecpCert12.faceMask i.1 < 2048 ∧
      SecpCert12.submaskXorTree SecpCert12.t254_full 11 (SecpCert12.faceMask i.1) = SecpCert12.faceRowVal i.1)) := by
  have hchk := checkFacesTree_spec 8 0 SecpCert12.secp12_faces_cert i.1 (by simp)
  simp only [zero_add, SecpCert12.checkFaceOne] at hchk
  by_cases hw : SecpCert12.faceWidth i.1 = 255
  · have hb : Nat.beq (SecpCert12.faceWidth i.1) 255 = true := by rw [hw]; rfl
    simp only [hb, Bool.cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hchk
    exact ⟨hchk.1, Or.inl ⟨hw, hchk.2.1, hchk.2.2⟩⟩
  · have hb : Nat.beq (SecpCert12.faceWidth i.1) 255 = false := nat_beq_false hw
    simp only [hb, Bool.cond_false, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hchk
    exact ⟨hchk.2.1, Or.inr ⟨hchk.1, hchk.2.2.1, hchk.2.2.2⟩⟩

/-- The 256 canonical `≥ 264`-dim coordinate faces for Bitcoin `secp256k1` (`252` at `w = 255` + `4` at `w = 254`). -/
def secp256k1Faces12 (i : Fin 256) : CoordFace (256 + 256) :=
  rectFace 256 (SecpCert12.faceWidth i.1) 0 (SecpCert12.faceMask i.1)

private lemma secp256k1Faces12_dim (i : Fin 256) : 264 ≤ (secp256k1Faces12 i).dim := by
  obtain ⟨hD, hCase⟩ := secp12_face_ok i
  have hM4096 : SecpCert12.faceMask i.1 < 4096 := by
    rcases hCase with ⟨_, hM, _⟩ | ⟨_, hM, _⟩ <;> omega
  have hWle : SecpCert12.faceWidth i.1 ≤ 256 := by
    rcases hCase with ⟨hW, _, _⟩ | ⟨hW, _, _⟩ <;> omega
  unfold secp256k1Faces12
  rw [rectFace_dim hWle, ← popcount12_eq_card hM4096]
  exact hD

private lemma secp256k1Faces12_valid (i : Fin 256) (z : Fin (256 + 256) → Bool)
    (hz : z ∈ facePoints (secp256k1Faces12 i)) : ValidSecp256k1Pair z := by
  obtain ⟨_, hCase⟩ := secp12_face_ok i
  have hM4096 : SecpCert12.faceMask i.1 < 4096 := by
    rcases hCase with ⟨_, hM, _⟩ | ⟨_, hM, _⟩ <;> omega
  have hWle : SecpCert12.faceWidth i.1 ≤ 256 := by
    rcases hCase with ⟨hW, _, _⟩ | ⟨hW, _, _⟩ <;> omega
  unfold secp256k1Faces12 at hz
  have h4096_lt : 4096 < 2 ^ 256 := by norm_num
  rw [rectFace_mem_iff hWle (Nat.two_pow_pos 256) (lt_trans hM4096 h4096_lt) (by simp)] at hz
  rcases hz with ⟨hx, y', _, hy'_sub, hy_eq⟩
  have hy'_lt : y' < 4096 := by
    refine nat_lt_two_pow_of_testBit (n := 12) fun k hk => ?_
    have htb := congrArg (fun n => n.testBit k) hy'_sub
    rw [testBit_land] at htb
    have hm0 : (SecpCert12.faceMask i.1).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hM4096 (by calc 4096 = 2 ^ 12 := by norm_num
                                                             _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk))
    rw [hm0, Bool.and_false] at htb
    exact htb.symm
  refine ⟨?_, ?_⟩
  · rcases hCase with ⟨h255, _, _⟩ | ⟨h254, _, _⟩
    · rw [h255] at hx; exact lt_trans hx secp256k1P_gt_half
    · rw [h254] at hx; exact lt_trans hx (lt_trans (by norm_num : 2 ^ 254 < 2 ^ 255) secp256k1P_gt_half)
  · change yVal z < secp256k1P
    rw [hy_eq, zero_add]
    have : 4096 < secp256k1P := by rw [secp256k1P_eq]; norm_num
    omega

private lemma secp256k1Faces12_faceRow (i : Fin 256) (b : Fin 256) :
    faceRow (secp256k1Faces12 i) secp256k1MulBits b = bitZ2 (SecpCert12.faceRowVal i.1) b.1 := by
  obtain ⟨_, hCase⟩ := secp12_face_ok i
  unfold secp256k1Faces12 secp256k1MulBits
  have h4096_lt : 4096 < 2 ^ 256 := by norm_num
  rcases hCase with ⟨h255, hM_lt, hRow⟩ | ⟨h254, hM_lt, hRow⟩
  · rw [← hRow, h255, ← SecpCert12.t255_full_cert,
        submaskXorTree_build (fun y => SecpCert12.secpStripFast12 y 255) 12 0 (SecpCert12.faceMask i.1) b.1 (by norm_num; exact hM_lt),
        faceRow_rectFace_modMulBits (by omega) (Nat.two_pow_pos 256) (lt_trans hM_lt h4096_lt) (by simp)]
    have hfilt : (Finset.range (2 ^ 256)).filter (fun y' => Nat.land y' (SecpCert12.faceMask i.1) = y') =
        (Finset.range (2 ^ 12)).filter (fun y' => Nat.land y' (SecpCert12.faceMask i.1) = y') := by
      ext y'; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hsub⟩
        refine ⟨?_, hsub⟩
        refine nat_lt_two_pow_of_testBit fun k hk => ?_
        have htb := congrArg (fun n => n.testBit k) hsub
        rw [testBit_land, Nat.testBit_lt_two_pow (lt_of_lt_of_le hM_lt (by calc 4096 = 2 ^ 12 := by norm_num
                                                                                    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk)),
            Bool.and_false] at htb
        exact htb.symm
      · rintro ⟨hy', hsub⟩; exact ⟨lt_trans hy' (by norm_num), hsub⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun y' hy' => ?_
    simp only [Finset.mem_filter, Finset.mem_range, zero_add] at hy' ⊢
    exact (secpStripFast12_sound (Or.inl rfl) (by norm_num at hy'; exact hy'.1) b.1 b.isLt).symm
  · rw [← hRow, h254, ← SecpCert12.t254_full_cert,
        submaskXorTree_build (fun y => SecpCert12.secpStripFast12 y 254) 11 0 (SecpCert12.faceMask i.1) b.1 (by norm_num; exact hM_lt),
        faceRow_rectFace_modMulBits (by omega) (Nat.two_pow_pos 256) (lt_trans (by omega : SecpCert12.faceMask i.1 < 4096) h4096_lt) (by simp)]
    have hfilt : (Finset.range (2 ^ 256)).filter (fun y' => Nat.land y' (SecpCert12.faceMask i.1) = y') =
        (Finset.range (2 ^ 11)).filter (fun y' => Nat.land y' (SecpCert12.faceMask i.1) = y') := by
      ext y'; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hsub⟩
        refine ⟨?_, hsub⟩
        refine nat_lt_two_pow_of_testBit fun k hk => ?_
        have htb := congrArg (fun n => n.testBit k) hsub
        rw [testBit_land, Nat.testBit_lt_two_pow (lt_of_lt_of_le hM_lt (by calc 2048 = 2 ^ 11 := by norm_num
                                                                                    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk)),
            Bool.and_false] at htb
        exact htb.symm
      · rintro ⟨hy', hsub⟩; exact ⟨lt_trans hy' (by norm_num), hsub⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun y' hy' => ?_
    simp only [Finset.mem_filter, Finset.mem_range, zero_add] at hy' ⊢
    exact (secpStripFast12_sound (Or.inr rfl) (by norm_num at hy'; omega) b.1 b.isLt).symm

/-- Full 256-bit row span from 256 `≥ 264`-dim coordinate faces for Bitcoin `secp256k1`. -/
theorem secp256k1_k12_faces_full_span :
    Submodule.span (ZMod 2) (Set.range fun i : Fin 256 => faceRow (secp256k1Faces12 i) secp256k1MulBits) = ⊤ := by
  set S := Submodule.span (ZMod 2) (Set.range fun i : Fin 256 => faceRow (secp256k1Faces12 i) secp256k1MulBits)
  have he_mem : ∀ k : Fin 256, Pi.single k (1 : ZMod 2) ∈ S := by
    intro k
    have hinv : SecpCert12.combineMaskTree SecpCert12.faceRowsTree 8 (SecpCert12.invRowVal k.1) = Nat.shiftLeft 1 k.1 := by
      have hchk := checkInvTree_spec 8 0 SecpCert12.secp12_inv_cert k.1 (by simp)
      simp only [zero_add, SecpCert12.checkInvOne, Nat.beq_eq] at hchk
      exact hchk
    have heq : Pi.single k (1 : ZMod 2) =
        ∑ j : Fin 256, bitZ2 (SecpCert12.invRowVal k.1) j.1 • faceRow (secp256k1Faces12 j) secp256k1MulBits := by
      funext b
      simp only [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, secp256k1Faces12_faceRow]
      have hspec := combineMaskTree_spec 8 SecpCert12.faceRowsTree (SecpCert12.invRowVal k.1) b.1 faceRowsTree_isDepth8
      rw [hinv, bitZ2_one_shiftLeft] at hspec
      have hLHS : (if b = k then (1 : ZMod 2) else 0) = if b.1 = k.1 then 1 else 0 := by
        by_cases h : b = k
        · subst h; simp
        · have hne : b.1 ≠ k.1 := fun hv => h (Fin.ext hv)
          simp [h, hne]
      rw [hLHS, hspec, show (2 ^ 8 : ℕ) = 256 by norm_num, ← Fin.sum_univ_eq_sum_range]
      rfl
    rw [heq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ k : Fin 256, v k • Pi.single k (1 : ZMod 2) := by
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hv]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (he_mem k)

/-- **FLAGSHIP RECORD 2A — Literal Bitcoin `secp256k1` Modular Multiplication (`MCCircuit`, Valid Pairs):**
Every unrestricted arbitrary-depth AND/XOR/1 circuit computing `(x * y) mod (2^256 - 2^32 - 977)`
on all canonical valid pairs `0 ≤ x, y < secp256k1P` requires at least **`518`** AND gates
(`264 + 256 - 2 = 518`, strictly surpassing Track 28's `515` by `+3`). -/
theorem secp256k1_modMul_mc_ge_518_on_valid (C : MCCircuit (256 + 256) 256)
    (hC : C.computesOn ValidSecp256k1Pair secp256k1MulBits) :
    518 ≤ C.mcSize :=
  mc_ge_of_face_full_span (D := 264) (by omega) (by omega)
    ValidSecp256k1Pair secp256k1MulBits secp256k1Faces12 secp256k1Faces12_dim
    secp256k1Faces12_valid secp256k1_k12_faces_full_span C hC

/-- **FLAGSHIP RECORD 2B — Literal Bitcoin `secp256k1` Modular Multiplication (`MCCircuit`, Total Domain):** -/
theorem secp256k1_modMul_mc_ge_518 (C : MCCircuit (256 + 256) 256)
    (hC : C.computes secp256k1MulBits) :
    518 ≤ C.mcSize :=
  secp256k1_modMul_mc_ge_518_on_valid C (C.computes_imp_computesOn hC)

/-- **FLAGSHIP RECORD 2C — Literal Bitcoin `secp256k1` Modular Multiplication (Full 16-Gate `B₂`, Valid Pairs):**
Every unrestricted full-`B₂` circuit computing `(x * y) mod (2^256 - 2^32 - 977)` on canonical
valid pairs `0 ≤ x, y < secp256k1P` requires at least **`518`** nonlinear binary gates. -/
theorem secp256k1_modMul_b2_nl_ge_518_on_valid (B : B2Circuit (256 + 256) 256)
    (hB : B.computesOn ValidSecp256k1Pair secp256k1MulBits) :
    518 ≤ B.nonlinearGateCount :=
  b2_nl_ge_of_face_full_span (D := 264) (by omega) (by omega)
    ValidSecp256k1Pair secp256k1MulBits secp256k1Faces12 secp256k1Faces12_dim
    secp256k1Faces12_valid secp256k1_k12_faces_full_span B hB

/-- **FLAGSHIP RECORD 2D — Literal Bitcoin `secp256k1` Modular Multiplication (Full 16-Gate `B₂`, Total Domain):** -/
theorem secp256k1_modMul_b2_nl_ge_518 (B : B2Circuit (256 + 256) 256)
    (hB : B.computes secp256k1MulBits) :
    518 ≤ B.nonlinearGateCount :=
  secp256k1_modMul_b2_nl_ge_518_on_valid B (B.computes_imp_computesOn hB)

end Section4Secp256k1Record

end RhoFloor.Frontier.Track38
