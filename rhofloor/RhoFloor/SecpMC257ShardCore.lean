module

public import RhoFloor.GradedQuotientMCFloor
public import RhoFloor.Secp384k1CurveFloor

/-!
# Wave 26B Core Engine — Generic `W`-Bit Base-4 Möbius, `outerProd384`, & Sliced `k = 20` ANF Machinery

Shared kernel-verified primitives for `RhoFloor/SecpMC257Shard0..8.lean` and
`RhoFloor/SecpBeyond256MCFloor.lean`:
* Generic `W`-bit prime-field base-4 Möbius evaluators (`mobiusCubeP_4`, `mobiusMulP_4`,
  `mobiusLowCube60_4`) + bit-parallel Boolean Möbius butterfly (`mobiusBitLoop`),
* Bit-parallel `outerProd256` and `outerProd384` (`384 × 384` `𝔽₂` inverse matrix verifiers),
* Sliced `k = 20` ANF decomposition (`anfCoeffAt_sliced20_eq_sum`: any mask `0xF0000 ||| m₁₆`
  decomposes identically into the `𝔽₂`-sum across all 16 `k = 16` slices),
* `secp384CubeBits` (`x ↦ (x³ + c384.b) mod c384.p`) and `rightLowBitsEmb384` subcube adapters,
* Shared `secp256k1` `k = 20` sorted mask lists (`cube20Masks`, `mul20Masks`, `low20Masks`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.SecpMC257ShardCore

open scoped BigOperators Matrix
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.LayerSliceMCFloor
open RhoFloor.BeyondDegreeMCFloor
open RhoFloor.WalshDivisibilityMCFloor
open RhoFloor.GradedQuotientMCFloor
open RhoFloor.Secp384k1CurveFloor

/-! ## 1. Basic `ZMod 2` & `Nat` Bitwise Helpers -/

theorem boolToZ2_xor_sc (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

theorem boolToZ2_and_sc (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> decide

theorem list_all_getElem_sc {α : Type*} {p : α → Bool} {l : List α}
    (h : l.all p = true) (i : ℕ) (hi : i < l.length) : p l[i] = true :=
  (List.all_eq_true.mp h) l[i] (List.getElem_mem hi)

theorem list_all_getElem_decide_sc {α : Type*} {p : α → Prop} [DecidablePred p]
    {l : List α} (h : l.all (fun x => decide (p x)) = true) (i : ℕ) (hi : i < l.length) :
    p l[i] :=
  of_decide_eq_true (list_all_getElem_sc h i hi)

theorem decodeNat_lt_two_pow_sc {w : ℕ} (x : Fin w → Bool) : decodeNat x < 2 ^ w := by
  induction w with
  | zero => simp [decodeNat]
  | succ w ih =>
      unfold decodeNat
      rw [Fin.sum_univ_castSucc]
      have hprev : (∑ i : Fin w, if x i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ w :=
        ih (fun i => x i.castSucc)
      have hlast : (if x (Fin.last w) then 2 ^ (Fin.last w).val else 0) ≤ 2 ^ w := by
        split_ifs <;> simp
      rw [pow_succ, mul_two]
      omega

theorem encodeNat_decodeNat_sc {w : ℕ} (x : Fin w → Bool) :
    encodeNat w (decodeNat x) = x := by
  have hinj : Function.Injective (fun t : Fin (2 ^ w) => encodeNat w t.val) := by
    intro a b hab; dsimp only at hab
    exact Fin.ext (by rw [← decodeNat_encodeNat w a.val a.isLt, ← decodeNat_encodeNat w b.val b.isLt, hab])
  have hbij : Function.Bijective (fun t : Fin (2 ^ w) => encodeNat w t.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  obtain ⟨t, ht⟩ := hbij.2 x
  rw [← ht, decodeNat_encodeNat w t.val t.isLt]

theorem testBit_add_two_pow_mul_of_lt (a q k i : ℕ) (ha : a < 2 ^ k) :
    (q * 2 ^ k + a).testBit i = if i < k then a.testBit i else q.testBit (i - k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte]
    have hdvd : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    rcases hdvd with ⟨r, hr⟩
    have heq : q * 2 ^ k + a = a + (2 * (q * r)) * 2 ^ i := by
      rw [hr, pow_succ]; ring
    rw [heq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left,
      ← Nat.testBit_eq_decide_div_mod_eq]
  · simp only [hik, ↓reduceIte]
    have hsplit : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add]; congr 1; omega
    have hcomm : q * 2 ^ k + a = a + q * 2 ^ k := by ring
    rw [hsplit, ← Nat.div_div_eq_div_mul, hcomm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
      Nat.div_eq_of_lt ha, zero_add, ← Nat.testBit_eq_decide_div_mod_eq]

private theorem testBit_and_mask_eq_self_iff_sc (u mask : ℕ) :
    (u &&& mask) = u ↔ ∀ i : ℕ, u.testBit i = true → mask.testBit i = true := by
  constructor
  · intro h i hui
    have hb := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_and, hui, Bool.true_and] at hb
    exact hb
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    cases hui : u.testBit i
    · simp
    · simp [h i hui]

/-! ## 2. Block-Mask, Bit-Parallel Möbius Butterfly, & Sorted Slot Extractors -/

def blockMask (B S : ℕ) : ℕ → ℕ
  | 0 => (1 <<< B) - 1
  | d + 1 =>
      let m := blockMask B S d
      m ||| (m <<< ((1 <<< d) * S))

theorem blockMask_testBit (B S : ℕ) (hBS : B ≤ S) (hB : 0 < B) :
    ∀ (d t : ℕ), (blockMask B S d).testBit t = (decide (t % S < B) && decide (t / S < 2 ^ d))
  | 0, t => by
      have hS : 0 < S := lt_of_lt_of_le hB hBS
      unfold blockMask
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      by_cases htB : t < B
      · have htS : t < S := lt_of_lt_of_le htB hBS
        simp [htB, Nat.mod_eq_of_lt htS, Nat.div_eq_of_lt htS]
      · simp only [htB, decide_false]
        by_cases htS : t < S
        · simp [Nat.mod_eq_of_lt htS, htB]
        · have hge : 1 ≤ t / S := (Nat.le_div_iff_mul_le hS).mpr (by omega)
          simp [show ¬ (t / S < 1) by omega]
  | d + 1, t => by
      have hS : 0 < S := lt_of_lt_of_le hB hBS
      unfold blockMask
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, blockMask_testBit B S hBS hB d t,
        Nat.shiftLeft_eq, one_mul]
      by_cases hlt : t < 2 ^ d * S
      · have hge : ¬ (2 ^ d * S ≤ t) := by omega
        have hq : t / S < 2 ^ d := (Nat.div_lt_iff_lt_mul hS).mpr (by simpa [mul_comm] using hlt)
        have hq2 : t / S < 2 ^ (d + 1) := lt_trans hq (by rw [pow_succ]; have := Nat.two_pow_pos d; omega)
        simp [hge, hq, hq2]
      · have hge : 2 ^ d * S ≤ t := by omega
        have hq_ge : 2 ^ d ≤ t / S := (Nat.le_div_iff_mul_le hS).mpr (by simpa [mul_comm] using hge)
        have hq_not : ¬ (t / S < 2 ^ d) := by omega
        rw [blockMask_testBit B S hBS hB d (t - 2 ^ d * S)]
        have hmod : (t - 2 ^ d * S) % S = t % S := by
          have h1 : t = (t - 2 ^ d * S) + 2 ^ d * S := by omega
          conv_rhs => rw [h1]; rw [Nat.add_mul_mod_self_right]
        have hdiv : (t - 2 ^ d * S) / S = t / S - 2 ^ d := by
          have h1 : t = (t - 2 ^ d * S) + 2 ^ d * S := by omega
          have h2 : t / S = (t - 2 ^ d * S) / S + 2 ^ d := by
            conv_lhs => rw [h1]; rw [Nat.add_mul_div_right _ _ hS]
          omega
        rw [hmod, hdiv]
        have hiff : (t / S - 2 ^ d < 2 ^ d) ↔ (t / S < 2 ^ (d + 1)) := by rw [pow_succ]; omega
        simp [hge, hq_not, hiff]

def mobiusBitLoop (k : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x =>
      let x' := mobiusBitLoop k j x
      let m := blockMask (1 <<< j) (1 <<< (j + 1)) (k - 1 - j)
      x' ^^^ ((x' &&& m) <<< (1 <<< j))

private def MobiusBitInv (k t : ℕ) (f : ℕ → Bool) (x : ℕ) : Prop :=
  x < 2 ^ (2 ^ k) ∧
  ∀ u < 2 ^ k,
    boolToZ2 (x.testBit u) =
      ∑ v ∈ (Finset.range (2 ^ k)).filter (fun v =>
          (∀ i : Fin k, t ≤ i.val → v.testBit i.val = u.testBit i.val) ∧
          (∀ i : Fin k, i.val < t → v.testBit i.val = true → u.testBit i.val = true)),
        boolToZ2 (f v)

private theorem testBit_eq_decide_mod_lt_sc (u j : ℕ) :
    u.testBit j = false ↔ u % 2 ^ (j + 1) < 2 ^ j := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [pow_succ]
  have hmod_div : u % (2 ^ j * 2) = u % 2 ^ j + (u / 2 ^ j % 2) * 2 ^ j := by
    have h1 := (Nat.div_add_mod u (2 ^ j)).symm
    have h2 := (Nat.div_add_mod (u / 2 ^ j) 2).symm
    have h3 : u = (u % 2 ^ j + (u / 2 ^ j % 2) * 2 ^ j) + (u / 2 ^ j / 2) * (2 ^ j * 2) := by
      have : 2 ^ j * (u / 2 ^ j) = 2 ^ j * (2 * (u / 2 ^ j / 2) + u / 2 ^ j % 2) := by rw [← h2]
      linarith
    conv_lhs => rw [h3]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
    have hm1 : u % 2 ^ j < 2 ^ j := Nat.mod_lt u hpos
    have hm2 : u / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by decide)
    nlinarith
  rw [hpow, hmod_div]
  have hm1 : u % 2 ^ j < 2 ^ j := Nat.mod_lt u hpos
  rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ j) with h0 | h1
  · simp [h0, hm1]
  · simp [h1]

private theorem mobiusBitMask_testBit_sc (k j u : ℕ) (hj : j < k) :
    (blockMask (1 <<< j) (1 <<< (j + 1)) (k - 1 - j)).testBit u =
      (decide (u < 2 ^ k) && !u.testBit j) := by
  have hB : 1 <<< j = 2 ^ j := by rw [Nat.shiftLeft_eq, one_mul]
  have hS : 1 <<< (j + 1) = 2 ^ (j + 1) := by rw [Nat.shiftLeft_eq, one_mul]
  rw [hB, hS, blockMask_testBit (2 ^ j) (2 ^ (j + 1))
    (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos j) (k - 1 - j) u]
  have hpow : 2 ^ (k - 1 - j) * 2 ^ (j + 1) = 2 ^ k := by
    rw [← pow_add]; congr 1; omega
  have hdiv_iff : (u / 2 ^ (j + 1) < 2 ^ (k - 1 - j)) ↔ (u < 2 ^ k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (j + 1)), hpow]
  rw [Bool.and_comm]
  congr 1
  · exact decide_eq_decide.mpr hdiv_iff
  · cases h : u.testBit j
    · simp [(testBit_eq_decide_mod_lt_sc u j).mp h]
    · have hnot : ¬ (u % 2 ^ (j + 1) < 2 ^ j) := fun hc => by
        have := (testBit_eq_decide_mod_lt_sc u j).mpr hc; rw [h] at this; cases this
      simp [hnot]

private theorem testBit_sub_two_pow_sc (u j : ℕ) (hge : 2 ^ j ≤ u) :
    (u - 2 ^ j).testBit j = !u.testBit j := by
  have heq : u = (u - 2 ^ j) + 1 * 2 ^ j := by omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  conv_rhs => rw [heq]
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
  rcases Nat.mod_two_eq_zero_or_one ((u - 2 ^ j) / 2 ^ j) with h0 | h1
  · simp [Nat.add_mod, h0]
  · simp [Nat.add_mod, h1]

private theorem testBit_sub_two_pow_ne_sc (u j i : ℕ) (hj : u.testBit j = true) (hne : i ≠ j) :
    (u - 2 ^ j).testBit i = u.testBit i := by
  have hge : 2 ^ j ≤ u := by
    by_contra hlt
    rw [Nat.testBit_lt_two_pow (by omega)] at hj
    cases hj
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · have hpow : 2 ^ j = (2 * 2 ^ (j - i - 1)) * 2 ^ i := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have heq : u = (u - 2 ^ j) + (2 * 2 ^ (j - i - 1)) * 2 ^ i := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    conv_rhs => rw [heq]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]
  · have hdiv_eq : (u - 2 ^ j) / 2 ^ i = u / 2 ^ i := by
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      have hrem : 2 ^ j ≤ u % 2 ^ i := by
        have hb : (u % 2 ^ i).testBit j = true := by
          rw [Nat.testBit_mod_two_pow]; simp [hji, hj]
        by_contra hlt
        rw [Nat.testBit_lt_two_pow (by omega)] at hb; cases hb
      have hmod_lt : u % 2 ^ i < 2 ^ i := Nat.mod_lt u hpos
      have hm : (u / 2 ^ i) * 2 ^ i + u % 2 ^ i = u := by
        rw [mul_comm]; exact Nat.div_add_mod u (2 ^ i)
      have hsplit : u - 2 ^ j = (u % 2 ^ i - 2 ^ j) + (u / 2 ^ i) * 2 ^ i := by omega
      rw [hsplit, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hmod_lt), zero_add]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]

private theorem testBit_log2_self_sc {n : ℕ} (hn : n ≠ 0) : n.testBit n.log2 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlo : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn
  have hhi : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hpos : 0 < 2 ^ n.log2 := Nat.two_pow_pos _
  have hq1 : 1 ≤ n / 2 ^ n.log2 := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hlo)
  have hq2 : n / 2 ^ n.log2 < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [pow_succ, mul_comm] at hhi; exact hhi)
  have hq : n / 2 ^ n.log2 = 1 := by omega
  simp [hq]

private theorem mobiusBitLoop_preserves (k : ℕ) (f : ℕ → Bool) (x₀ : ℕ)
    (hx₀ : MobiusBitInv k 0 f x₀) :
    ∀ j ≤ k, MobiusBitInv k j f (mobiusBitLoop k j x₀)
  | 0, _ => hx₀
  | j + 1, hj => by
      have ih := mobiusBitLoop_preserves k f x₀ hx₀ j (by omega)
      set x' := mobiusBitLoop k j x₀
      set m := blockMask (1 <<< j) (1 <<< (j + 1)) (k - 1 - j)
      have hsh_eq : 1 <<< j = 2 ^ j := by rw [Nat.shiftLeft_eq, one_mul]
      have hsh_lt : (x' &&& m) <<< (1 <<< j) < 2 ^ (2 ^ k) := by
        have hlt_all : ∀ u, 2 ^ k ≤ u → ((x' &&& m) <<< (1 <<< j)).testBit u = false := fun u hu => by
          rw [Nat.testBit_shiftLeft, hsh_eq]
          by_cases hge : 2 ^ j ≤ u
          · rw [Nat.testBit_and, mobiusBitMask_testBit_sc k j (u - 2 ^ j) (by omega)]
            by_cases hsub : u - 2 ^ j < 2 ^ k
            · have hbit_true : (u - 2 ^ j).testBit j = true := by
                rw [Nat.testBit_eq_decide_div_mod_eq]
                have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
                have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
                have h2kj : 2 ≤ 2 ^ (k - j) := by
                  calc 2 = 2 ^ 1 := by decide
                    _ ≤ 2 ^ (k - j) := Nat.pow_le_pow_right (by decide) (by omega)
                have hlo : (2 ^ (k - j) - 1) * 2 ^ j ≤ u - 2 ^ j := by
                  have h1 : (2 ^ (k - j) - 1) * 2 ^ j + 2 ^ j = 2 ^ k := by
                    calc (2 ^ (k - j) - 1) * 2 ^ j + 2 ^ j
                        = (2 ^ (k - j) - 1 + 1) * 2 ^ j := by ring
                      _ = 2 ^ (k - j) * 2 ^ j := by rw [Nat.sub_add_cancel (by omega)]
                      _ = 2 ^ k := hpow.symm
                  omega
                have hhi : u - 2 ^ j < 2 ^ (k - j) * 2 ^ j := by rwa [← hpow]
                have hq_ge : 2 ^ (k - j) - 1 ≤ (u - 2 ^ j) / 2 ^ j :=
                  (Nat.le_div_iff_mul_le hpos).mpr hlo
                have hq_lt : (u - 2 ^ j) / 2 ^ j < 2 ^ (k - j) :=
                  (Nat.div_lt_iff_lt_mul hpos).mpr hhi
                have hq_eq : (u - 2 ^ j) / 2 ^ j = 2 ^ (k - j) - 1 := by omega
                rw [hq_eq]
                have heven : 2 ^ (k - j) % 2 = 0 := by
                  have h1 : 2 ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
                    rw [← pow_succ']; congr 1; omega
                  omega
                have hodd : (2 ^ (k - j) - 1) % 2 = 1 := by omega
                simp [hodd]
              simp [hbit_true]
            · simp [hsub]
          · simp [hge]
        by_contra hnot
        have hge : 2 ^ (2 ^ k) ≤ (x' &&& m) <<< (1 <<< j) := by omega
        have hpos : (x' &&& m) <<< (1 <<< j) ≠ 0 := by
          have := Nat.two_pow_pos (2 ^ k); omega
        have htop_ge : 2 ^ k ≤ Nat.log2 ((x' &&& m) <<< (1 <<< j)) := by
          rw [Nat.le_log2 hpos]; exact hge
        have htop_true := testBit_log2_self_sc hpos
        rw [hlt_all _ htop_ge] at htop_true
        cases htop_true
      refine ⟨Nat.xor_lt_two_pow ih.1 hsh_lt, fun u hu => ?_⟩
      change boolToZ2 ((x' ^^^ ((x' &&& m) <<< (1 <<< j))).testBit u) = _
      rw [Nat.testBit_xor, boolToZ2_xor_sc, Nat.testBit_shiftLeft, hsh_eq]
      by_cases huj : u.testBit j = false
      · have hsh_false : (decide (2 ^ j ≤ u) && (x' &&& m).testBit (u - 2 ^ j)) = false := by
          by_cases hge : 2 ^ j ≤ u
          · rw [Nat.testBit_and, mobiusBitMask_testBit_sc k j (u - 2 ^ j) (by omega),
              testBit_sub_two_pow_sc u j hge, huj]
            simp
          · simp [hge]
        rw [hsh_false]
        have hz : boolToZ2 false = 0 := rfl
        rw [hz, add_zero, ih.2 u hu]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨fun ⟨hv, h1, h2⟩ => ⟨hv, fun i hi => h1 i (by omega), fun i hi hvi => ?_⟩,
                fun ⟨hv, h1, h2⟩ => ⟨hv, fun i hi => ?_, fun i hi hvi => h2 i (by omega) hvi⟩⟩
        · by_cases hij : i.val = j
          · rw [h1 i (by omega)] at hvi; exact hvi
          · exact h2 i (by omega) hvi
        · by_cases hij : i.val = j
          · cases hvi : v.testBit i.val
            · rw [hij, huj]
            · exfalso; have := h2 i (by omega) hvi; rw [hij, huj] at this; cases this
          · exact h1 i (by omega)
      · have huj' : u.testBit j = true := by cases h : u.testBit j <;> simp_all
        have hge : 2 ^ j ≤ u := by
          by_contra hlt
          rw [Nat.testBit_lt_two_pow (by omega)] at huj'; cases huj'
        have hu'_lt : u - 2 ^ j < 2 ^ k := lt_of_le_of_lt (Nat.sub_le u (2 ^ j)) hu
        have hu'_j : (u - 2 ^ j).testBit j = false := by
          rw [testBit_sub_two_pow_sc u j hge, huj']; rfl
        rw [Nat.testBit_and, mobiusBitMask_testBit_sc k j (u - 2 ^ j) (by omega)]
        simp only [hge, decide_true, hu'_lt, hu'_j, Bool.not_false, Bool.and_true, Bool.true_and]
        rw [ih.2 u hu, ih.2 (u - 2 ^ j) hu'_lt]
        rw [← Finset.sum_union]
        · congr 1
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro (⟨hv, h1, h2⟩ | ⟨hv, h1, h2⟩)
            · refine ⟨hv, fun i hi => h1 i (by omega), fun i hi hvi => ?_⟩
              by_cases hij : i.val = j
              · rw [hij]; exact huj'
              · exact h2 i (by omega) hvi
            · refine ⟨hv, fun i hi => ?_, fun i hi hvi => ?_⟩
              · rw [h1 i (by omega), testBit_sub_two_pow_ne_sc u j i.val huj' (by omega)]
              · by_cases hij : i.val = j
                · rw [hij]; exact huj'
                · have := h2 i (by omega) hvi
                  rwa [testBit_sub_two_pow_ne_sc u j i.val huj' hij] at this
          · rintro ⟨hv, h1, h2⟩
            cases hvj : v.testBit j
            · right
              refine ⟨hv, fun i hi => ?_, fun i hi hvi => ?_⟩
              · by_cases hij : i.val = j
                · rw [hij, hvj, hu'_j]
                · rw [h1 i (by omega), testBit_sub_two_pow_ne_sc u j i.val huj' hij]
              · rw [testBit_sub_two_pow_ne_sc u j i.val huj' (by omega)]
                exact h2 i (by omega) hvi
            · left
              refine ⟨hv, fun i hi => ?_, fun i hi hvi => h2 i (by omega) hvi⟩
              by_cases hij : i.val = j
              · rw [hij, hvj, huj']
              · exact h1 i (by omega)
        · rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [Finset.mem_filter] at hv1 hv2
          have h1 := hv1.2.1 ⟨j, by omega⟩ (le_refl j)
          have h2 := hv2.2.1 ⟨j, by omega⟩ (le_refl j)
          rw [hu'_j] at h2; rw [huj'] at h1; rw [h1] at h2; cases h2

theorem mobiusBitLoop_isMobiusPacked (k raw : ℕ) :
    IsMobiusPacked 1 k (fun u => if raw.testBit u then 1 else 0)
      (mobiusBitLoop k k (raw &&& ((1 <<< (1 <<< k)) - 1))) := by
  have hmask_eq : raw &&& ((1 <<< (1 <<< k)) - 1) = raw % 2 ^ (2 ^ k) := by
    apply Nat.eq_of_testBit_eq; intro u
    rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
      Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  have hinit : MobiusBitInv k 0 (fun u => raw.testBit u) (raw &&& ((1 <<< (1 <<< k)) - 1)) := by
    rw [hmask_eq]
    refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), fun u hu => ?_⟩
    rw [Nat.testBit_mod_two_pow]
    simp only [hu, decide_true, Bool.true_and]
    have hfilt : (Finset.range (2 ^ k)).filter (fun v =>
        (∀ i : Fin k, 0 ≤ i.val → v.testBit i.val = u.testBit i.val) ∧
        (∀ i : Fin k, i.val < 0 → v.testBit i.val = true → u.testBit i.val = true)) = {u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, h1, _⟩
        apply Nat.eq_of_testBit_eq; intro i
        by_cases hik : i < k
        · exact h1 ⟨i, hik⟩ (Nat.zero_le _)
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))]
      · rintro rfl
        exact ⟨hu, fun _ _ => rfl, fun _ hi => by omega⟩
    rw [hfilt]; simp
  have hfin := mobiusBitLoop_preserves k (fun u => raw.testBit u) _ hinit k le_rfl
  refine ⟨by simpa using hfin.1, fun mask b hmask hb => ?_⟩
  have hb0 : b = 0 := by omega
  subst hb0
  simp only [one_mul, add_zero]
  rw [hfin.2 mask hmask]
  have hfilt_eq :
      (Finset.range (2 ^ k)).filter (fun v =>
        (∀ i : Fin k, k ≤ i.val → v.testBit i.val = mask.testBit i.val) ∧
        (∀ i : Fin k, i.val < k → v.testBit i.val = true → mask.testBit i.val = true)) =
      (Finset.range (2 ^ k)).filter (fun u => (u &&& mask) == u) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨hv, _, h2⟩
      refine ⟨hv, (testBit_and_mask_eq_self_iff_sc v mask).mpr fun i hvi => ?_⟩
      by_cases hik : i < k
      · exact h2 ⟨i, hik⟩ hik hvi
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))] at hvi
        cases hvi
    · rintro ⟨hv, hand⟩
      exact ⟨hv, fun i hi => by omega,
        fun i _ hvi => (testBit_and_mask_eq_self_iff_sc v mask).mp hand i.val hvi⟩
  rw [hfilt_eq]
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only
  cases raw.testBit u <;> decide

def isSortedFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, m :: ms => decide (prev ≤ m) && isSortedFrom m ms

def extractSortedSlots (W : ℕ) (M : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, m :: ms =>
      let M' := M >>> (W * (m - prev))
      (M' &&& ((1 <<< W) - 1)) :: extractSortedSlots W M' m ms

def xorSortedSlots (W : ℕ) (M : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | prev, m :: ms, acc =>
      let M' := M >>> (W * (m - prev))
      xorSortedSlots W M' m ms (acc ^^^ (M' &&& ((1 <<< W) - 1)))

def xorBitsAt (M : ℕ) : List ℕ → Bool → Bool
  | [], acc => acc
  | m :: ms, acc => xorBitsAt M ms (xor acc (M.testBit m))

def xorLists : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x ^^^ y) :: xorLists xs ys
  | _, _ => []

theorem xorLists_length : ∀ (xs ys : List ℕ), xs.length = ys.length → (xorLists xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by simp [xorLists, xorLists_length xs ys (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem xorLists_getElem : ∀ (xs ys : List ℕ) (hlen : xs.length = ys.length) (i : ℕ) (hi : i < xs.length),
    (xorLists xs ys)[i]'(by rw [xorLists_length xs ys hlen]; exact hi) =
      xs[i] ^^^ ys[i]'(hlen ▸ hi)
  | [], [], _, _, hi => by simp at hi
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: xs, _ :: ys, h, 0, _ => rfl
  | _ :: xs, _ :: ys, h, i + 1, hi =>
      xorLists_getElem xs ys (by simpa using h) i (by simp at hi; omega)

theorem extractSortedSlots_length (W M : ℕ) :
    ∀ (prev : ℕ) (ms : List ℕ), (extractSortedSlots W M prev ms).length = ms.length
  | _, [] => rfl
  | prev, m :: ms => by
      simp [extractSortedSlots, extractSortedSlots_length W (M >>> (W * (m - prev))) m ms]

theorem shiftRight_shiftRight_sc (M a b : ℕ) : (M >>> a) >>> b = M >>> (a + b) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  congr 1; omega

theorem isSortedFrom_le :
    ∀ (prev : ℕ) (ms : List ℕ) (i : ℕ) (hi : i < ms.length),
      isSortedFrom prev ms = true → prev ≤ ms[i]
  | _, [], _, hi, _ => by simp at hi
  | prev, m :: ms, 0, _, h => by
      simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
  | prev, m :: ms, i + 1, hi, h => by
      simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      exact le_trans h.1 (isSortedFrom_le m ms i (by simp at hi; omega) h.2)

theorem extractSortedSlots_getElem (W : ℕ) :
    ∀ (M prev : ℕ) (ms : List ℕ) (i : ℕ) (hi : i < ms.length),
      isSortedFrom prev ms = true →
      (extractSortedSlots W M prev ms)[i]'(by rw [extractSortedSlots_length]; exact hi) =
        (M >>> (W * (ms[i] - prev))) &&& ((1 <<< W) - 1)
  | _, _, [], _, hi, _ => by simp at hi
  | M, prev, m :: ms, 0, _, _ => rfl
  | M, prev, m :: ms, i + 1, hi, h => by
      simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      have hi' : i < ms.length := by simp at hi; omega
      have hle : m ≤ ms[i] := isSortedFrom_le m ms i hi' h.2
      have ih := extractSortedSlots_getElem W (M >>> (W * (m - prev))) m ms i hi' h.2
      change (extractSortedSlots W (M >>> (W * (m - prev))) m ms)[i]'(by rw [extractSortedSlots_length]; exact hi') = _
      rw [ih, shiftRight_shiftRight_sc]
      have hsum : W * (m - prev) + W * (ms[i] - m) = W * (ms[i] - prev) := by
        have h1 : (m - prev) + (ms[i] - m) = ms[i] - prev := by omega
        rw [← mul_add, h1]
      rw [hsum]
      rfl

theorem and_low_mask_lt (x W : ℕ) : (x &&& ((1 <<< W) - 1)) < 2 ^ W := by
  have heq : x &&& ((1 <<< W) - 1) = x % 2 ^ W := by
    apply Nat.eq_of_testBit_eq; intro u
    rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow, Bool.and_comm]
  rw [heq]
  exact Nat.mod_lt x (Nat.two_pow_pos W)

theorem and_low_mask_testBit (x W b : ℕ) (hb : b < W) :
    (x &&& ((1 <<< W) - 1)).testBit b = x.testBit b := by
  rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp [hb]

theorem xorSortedSlots_testBit (W b : ℕ) (hb : b < W) :
    ∀ (M prev : ℕ) (ms : List ℕ) (acc : ℕ),
      isSortedFrom prev ms = true →
      boolToZ2 ((xorSortedSlots W M prev ms acc).testBit b) =
        boolToZ2 (acc.testBit b) +
        ∑ i : Fin ms.length, boolToZ2 (M.testBit (W * (ms[i.val] - prev) + b))
  | _, _, [], acc, _ => by simp [xorSortedSlots]
  | M, prev, m :: ms, acc, h => by
      simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      unfold xorSortedSlots
      rw [xorSortedSlots_testBit W b hb (M >>> (W * (m - prev))) m ms _ h.2,
        Nat.testBit_xor, boolToZ2_xor_sc, and_low_mask_testBit _ W b hb, Nat.testBit_shiftRight]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      have htail :
          (∑ x : Fin ms.length,
            boolToZ2 ((M >>> (W * (m - prev))).testBit (W * (ms[x.val] - m) + b))) =
          ∑ x : Fin ms.length, boolToZ2 (M.testBit (W * (ms[x.val] - prev) + b)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Nat.testBit_shiftRight]
        have hle : m ≤ ms[x.val] := isSortedFrom_le m ms x.val x.isLt h.2
        have hidx : W * (m - prev) + (W * (ms[x.val] - m) + b) = W * (ms[x.val] - prev) + b := by
          have h1 : (m - prev) + (ms[x.val] - m) = ms[x.val] - prev := by omega
          calc W * (m - prev) + (W * (ms[x.val] - m) + b)
              = W * ((m - prev) + (ms[x.val] - m)) + b := by ring
            _ = W * (ms[x.val] - prev) + b := by rw [h1]
        rw [hidx]
      rw [htail]
      ring

theorem xorBitsAt_eq (M : ℕ) :
    ∀ (ms : List ℕ) (acc : Bool),
      boolToZ2 (xorBitsAt M ms acc) =
        boolToZ2 acc + ∑ i : Fin ms.length, boolToZ2 (M.testBit ms[i.val])
  | [], acc => by simp [xorBitsAt]
  | m :: ms, acc => by
      unfold xorBitsAt
      rw [xorBitsAt_eq M ms (xor acc (M.testBit m)), boolToZ2_xor_sc]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      ring

/-! ## 3. Generic `W`-Bit Prime-Field Base-4 Finite-Difference Möbius Evaluators -/

def addModFastP (p a b : ℕ) : ℕ :=
  let s := a + b
  match Nat.ble p s with
  | true => s - p
  | false => s

theorem addModFastP_eq {p a b : ℕ} (ha : a < p) (hb : b < p) :
    addModFastP p a b = (a + b) % p := by
  unfold addModFastP
  dsimp only
  cases hble : Nat.ble p (a + b)
  · have hlt : a + b < p := by
      have : ¬ (p ≤ a + b) := by
        intro hle
        have := Nat.ble_eq.mpr hle
        rw [hble] at this; cases this
      omega
    exact (Nat.mod_eq_of_lt hlt).symm
  · have hle : p ≤ a + b := Nat.ble_eq.mp hble
    have hsub_lt : a + b - p < p := by omega
    have heq : a + b = (a + b - p) + 1 * p := by omega
    conv_rhs => rw [heq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]

structure CubeAcc where
  m : ℕ
  rhs : ℕ
  d1 : ℕ
  d2 : ℕ

def mobiusCubeP_4 (W p : ℕ) : ℕ → ℕ → ℕ → ℕ → CubeAcc
  | 0, r0, a0, b0 =>
      let r1 := addModFastP p r0 a0; let a1 := addModFastP p a0 b0; let b1 := addModFastP p b0 6
      let r2 := addModFastP p r1 a1; let a2 := addModFastP p a1 b1; let b2 := addModFastP p b1 6
      let r3 := addModFastP p r2 a2; let a3 := addModFastP p a2 b2; let b3 := addModFastP p b2 6
      let r4 := addModFastP p r3 a3; let a4 := addModFastP p a3 b3; let b4 := addModFastP p b3 6
      let lo := r0 ||| ((r0 ^^^ r1) <<< W)
      let hi := r2 ||| ((r2 ^^^ r3) <<< W)
      ⟨lo ||| ((lo ^^^ hi) <<< (2 * W)), r4, a4, b4⟩
  | d + 1, rhs, d1, d2 =>
      let lo := mobiusCubeP_4 W p d rhs d1 d2
      let hi := mobiusCubeP_4 W p d lo.rhs lo.d1 lo.d2
      ⟨lo.m ||| ((lo.m ^^^ hi.m) <<< ((4 * W) <<< d)), hi.rhs, hi.d1, hi.d2⟩

def cubePNat (p b x : ℕ) : ℕ := (x ^ 3 + b) % p
def cubePD1 (p x : ℕ) : ℕ := (3 * x * x + 3 * x + 1) % p
def cubePD2 (p x : ℕ) : ℕ := (6 * x + 6) % p

theorem cubeP_step (p b x : ℕ) (h6 : 6 < p) :
    addModFastP p (cubePNat p b x) (cubePD1 p x) = cubePNat p b (x + 1) ∧
    addModFastP p (cubePD1 p x) (cubePD2 p x) = cubePD1 p (x + 1) ∧
    addModFastP p (cubePD2 p x) 6 = cubePD2 p (x + 1) := by
  have hp : 0 < p := by omega
  have hr : cubePNat p b x < p := Nat.mod_lt _ hp
  have hd1 : cubePD1 p x < p := Nat.mod_lt _ hp
  have hd2 : cubePD2 p x < p := Nat.mod_lt _ hp
  refine ⟨?_, ?_, ?_⟩
  · rw [addModFastP_eq hr hd1]; unfold cubePNat cubePD1
    rw [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; ring
  · rw [addModFastP_eq hd1 hd2]; unfold cubePD1 cubePD2
    rw [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; ring
  · rw [addModFastP_eq hd2 h6]; unfold cubePD2
    rw [Nat.mod_add_mod]; congr 1

theorem mobiusCubeP_4_sound (W p b : ℕ) (h6 : 6 < p) (hpW : p ≤ 2 ^ W) :
    ∀ (d off : ℕ),
      IsMobiusPacked W (d + 2) (fun u => cubePNat p b (off + u))
        (mobiusCubeP_4 W p d (cubePNat p b off) (cubePD1 p off) (cubePD2 p off)).m ∧
      (mobiusCubeP_4 W p d (cubePNat p b off) (cubePD1 p off) (cubePD2 p off)).rhs =
        cubePNat p b (off + 2 ^ (d + 2)) ∧
      (mobiusCubeP_4 W p d (cubePNat p b off) (cubePD1 p off) (cubePD2 p off)).d1 =
        cubePD1 p (off + 2 ^ (d + 2)) ∧
      (mobiusCubeP_4 W p d (cubePNat p b off) (cubePD1 p off) (cubePD2 p off)).d2 =
        cubePD2 p (off + 2 ^ (d + 2))
  | 0, off => by
      have hp : 0 < p := by omega
      have hltW : ∀ z, cubePNat p b z < 2 ^ W := fun z => lt_of_lt_of_le (Nat.mod_lt _ hp) hpW
      unfold mobiusCubeP_4
      dsimp only
      obtain ⟨hr1, ha1, hb1⟩ := cubeP_step p b off h6
      obtain ⟨hr2, ha2, hb2⟩ := cubeP_step p b (off + 1) h6
      obtain ⟨hr3, ha3, hb3⟩ := cubeP_step p b (off + 2) h6
      obtain ⟨hr4, ha4, hb4⟩ := cubeP_step p b (off + 3) h6
      rw [hr1, ha1, hb1, hr2, ha2, hb2, hr3, ha3, hb3, hr4, ha4, hb4]
      have h0 : IsMobiusPacked W 0 (fun u => cubePNat p b (off + u)) (cubePNat p b off) :=
        isMobiusPacked_zero W _ (by simpa using hltW off)
      have h1 : IsMobiusPacked W 0 (fun u => cubePNat p b (off + (u + 2 ^ 0))) (cubePNat p b (off + 1)) :=
        isMobiusPacked_zero W _ (by simpa using hltW (off + 1))
      have h2 : IsMobiusPacked W 0 (fun u => cubePNat p b (off + (u + 2 ^ 1))) (cubePNat p b (off + 2)) :=
        isMobiusPacked_zero W _ (by simpa using hltW (off + 2))
      have h3 : IsMobiusPacked W 0 (fun u => cubePNat p b (off + ((u + 2 ^ 0) + 2 ^ 1))) (cubePNat p b (off + 3)) :=
        isMobiusPacked_zero W _ (by simpa using hltW (off + 3))
      have hlo := isMobiusPacked_step W 0 (fun u => cubePNat p b (off + u)) _ _ h0 h1
      have hhi := isMobiusPacked_step W 0 (fun u => cubePNat p b (off + (u + 2 ^ 1))) _ _ h2 h3
      have hall := isMobiusPacked_step W 1 (fun u => cubePNat p b (off + u)) _ _ hlo hhi
      have hall' : IsMobiusPacked W (0 + 2) (fun u => cubePNat p b (off + u))
          (cubePNat p b off ||| (cubePNat p b off ^^^ cubePNat p b (off + 1)) <<< W |||
            ((cubePNat p b off ||| (cubePNat p b off ^^^ cubePNat p b (off + 1)) <<< W) ^^^
              (cubePNat p b (off + 1 + 1) |||
                (cubePNat p b (off + 1 + 1) ^^^ cubePNat p b (off + 2 + 1)) <<< W)) <<< (2 * W)) := by
        simpa only [pow_zero, pow_one, mul_one, mul_comm W 2, Nat.add_assoc] using hall
      exact ⟨hall', by rfl, by rfl, by rfl⟩
  | d + 1, off => by
      obtain ⟨hlo_m, hlo_r, hlo_1, hlo_2⟩ := mobiusCubeP_4_sound W p b h6 hpW d off
      obtain ⟨hhi_m, hhi_r, hhi_1, hhi_2⟩ := mobiusCubeP_4_sound W p b h6 hpW d (off + 2 ^ (d + 2))
      unfold mobiusCubeP_4
      dsimp only
      rw [hlo_r, hlo_1, hlo_2]
      have hshift : (4 * W) <<< d = W * 2 ^ (d + 2) := by rw [Nat.shiftLeft_eq]; ring
      rw [hshift]
      have hhi_m' : IsMobiusPacked W (d + 2)
          (fun u => cubePNat p b (off + (u + 2 ^ (d + 2))))
          (mobiusCubeP_4 W p d (cubePNat p b (off + 2 ^ (d + 2)))
            (cubePD1 p (off + 2 ^ (d + 2))) (cubePD2 p (off + 2 ^ (d + 2)))).m := by
        have hfun : (fun u => cubePNat p b (off + (u + 2 ^ (d + 2)))) =
            (fun u => cubePNat p b (off + 2 ^ (d + 2) + u)) := funext fun u => by congr 1; omega
        rw [hfun]; exact hhi_m
      have hall := isMobiusPacked_step W (d + 2) (fun u => cubePNat p b (off + u)) _ _ hlo_m hhi_m'
      have hoff : off + 2 ^ (d + 2) + 2 ^ (d + 2) = off + 2 ^ (d + 1 + 2) := by
        rw [show d + 1 + 2 = (d + 2) + 1 by omega, pow_succ]; ring
      exact ⟨hall, by rw [hhi_r, hoff], by rw [hhi_1, hoff], by rw [hhi_2, hoff]⟩

structure MulAcc where
  m : ℕ
  cur : ℕ

def mobiusMulP_4 (W p step : ℕ) : ℕ → ℕ → MulAcc
  | 0, c0 =>
      let c1 := addModFastP p c0 step
      let c2 := addModFastP p c1 step
      let c3 := addModFastP p c2 step
      let c4 := addModFastP p c3 step
      let lo := c0 ||| ((c0 ^^^ c1) <<< W)
      let hi := c2 ||| ((c2 ^^^ c3) <<< W)
      ⟨lo ||| ((lo ^^^ hi) <<< (2 * W)), c4⟩
  | d + 1, cur =>
      let lo := mobiusMulP_4 W p step d cur
      let hi := mobiusMulP_4 W p step d lo.cur
      ⟨lo.m ||| ((lo.m ^^^ hi.m) <<< ((4 * W) <<< d)), hi.cur⟩

def mulPNat (p step x : ℕ) : ℕ := (step * x) % p

theorem mulP_step (p step x : ℕ) (hstep : step < p) :
    addModFastP p (mulPNat p step x) step = mulPNat p step (x + 1) := by
  have hp : 0 < p := by omega
  have hx : mulPNat p step x < p := Nat.mod_lt _ hp
  rw [addModFastP_eq hx hstep]
  unfold mulPNat
  rw [Nat.mod_add_mod]
  congr 1

theorem mobiusMulP_4_sound (W p step : ℕ) (hstep : step < p) (hpW : p ≤ 2 ^ W) :
    ∀ (d off : ℕ),
      IsMobiusPacked W (d + 2) (fun u => mulPNat p step (off + u))
        (mobiusMulP_4 W p step d (mulPNat p step off)).m ∧
      (mobiusMulP_4 W p step d (mulPNat p step off)).cur = mulPNat p step (off + 2 ^ (d + 2))
  | 0, off => by
      have hp : 0 < p := by omega
      have hltW : ∀ z, mulPNat p step z < 2 ^ W := fun z => lt_of_lt_of_le (Nat.mod_lt _ hp) hpW
      unfold mobiusMulP_4
      dsimp only
      rw [mulP_step p step off hstep, mulP_step p step (off + 1) hstep,
        mulP_step p step (off + 2) hstep, mulP_step p step (off + 3) hstep]
      have h0 : IsMobiusPacked W 0 (fun u => mulPNat p step (off + u)) (mulPNat p step off) :=
        isMobiusPacked_zero W _ (by simpa using hltW off)
      have h1 : IsMobiusPacked W 0 (fun u => mulPNat p step (off + (u + 2 ^ 0))) (mulPNat p step (off + 1)) :=
        isMobiusPacked_zero W _ (by simpa using hltW (off + 1))
      have h2 : IsMobiusPacked W 0 (fun u => mulPNat p step (off + (u + 2 ^ 1))) (mulPNat p step (off + 2)) :=
        isMobiusPacked_zero W _ (by simpa using hltW (off + 2))
      have h3 : IsMobiusPacked W 0 (fun u => mulPNat p step (off + ((u + 2 ^ 0) + 2 ^ 1))) (mulPNat p step (off + 3)) :=
        isMobiusPacked_zero W _ (by simpa using hltW (off + 3))
      have hlo := isMobiusPacked_step W 0 (fun u => mulPNat p step (off + u)) _ _ h0 h1
      have hhi := isMobiusPacked_step W 0 (fun u => mulPNat p step (off + (u + 2 ^ 1))) _ _ h2 h3
      have hall := isMobiusPacked_step W 1 (fun u => mulPNat p step (off + u)) _ _ hlo hhi
      have hall' : IsMobiusPacked W (0 + 2) (fun u => mulPNat p step (off + u))
          (mulPNat p step off ||| (mulPNat p step off ^^^ mulPNat p step (off + 1)) <<< W |||
            ((mulPNat p step off ||| (mulPNat p step off ^^^ mulPNat p step (off + 1)) <<< W) ^^^
              (mulPNat p step (off + 1 + 1) |||
                (mulPNat p step (off + 1 + 1) ^^^ mulPNat p step (off + 2 + 1)) <<< W)) <<< (2 * W)) := by
        simpa only [pow_zero, pow_one, mul_one, mul_comm W 2, Nat.add_assoc] using hall
      exact ⟨hall', by rfl⟩
  | d + 1, off => by
      obtain ⟨hlo_m, hlo_c⟩ := mobiusMulP_4_sound W p step hstep hpW d off
      obtain ⟨hhi_m, hhi_c⟩ := mobiusMulP_4_sound W p step hstep hpW d (off + 2 ^ (d + 2))
      unfold mobiusMulP_4
      dsimp only
      rw [hlo_c]
      have hshift : (4 * W) <<< d = W * 2 ^ (d + 2) := by rw [Nat.shiftLeft_eq]; ring
      rw [hshift]
      have hhi_m' : IsMobiusPacked W (d + 2)
          (fun u => mulPNat p step (off + (u + 2 ^ (d + 2))))
          (mobiusMulP_4 W p step d (mulPNat p step (off + 2 ^ (d + 2)))).m := by
        have hfun : (fun u => mulPNat p step (off + (u + 2 ^ (d + 2)))) =
            (fun u => mulPNat p step (off + 2 ^ (d + 2) + u)) := funext fun u => by congr 1; omega
        rw [hfun]; exact hhi_m
      have hall := isMobiusPacked_step W (d + 2) (fun u => mulPNat p step (off + u)) _ _ hlo_m hhi_m'
      have hoff : off + 2 ^ (d + 2) + 2 ^ (d + 2) = off + 2 ^ (d + 1 + 2) := by
        rw [show d + 1 + 2 = (d + 2) + 1 by omega, pow_succ]; ring
      exact ⟨hall, by rw [hhi_c, hoff]⟩

/-! ### 60-Bit Unreduced Low-Cube Evaluator (`x < 2^20 ⇒ x^3 + 7 < 2^60 < Secp256k1.p`) -/

def lowCube60Nat (x : ℕ) : ℕ := x ^ 3 + 7
def lowCube60D1 (x : ℕ) : ℕ := 3 * x * x + 3 * x + 1
def lowCube60D2 (x : ℕ) : ℕ := 6 * x + 6

theorem lowCube60Nat_lt_two_pow_60 {x : ℕ} (hx : x < 2 ^ 20) : lowCube60Nat x < 2 ^ 60 := by
  unfold lowCube60Nat
  have h1 : x ≤ 2 ^ 20 - 1 := by omega
  have h2 : x ^ 3 ≤ (2 ^ 20 - 1) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 : (2 ^ 20 - 1) ^ 3 + 7 < 2 ^ 60 := by decide
  omega

theorem secpCube7Nat_eq_lowCube60Nat {x : ℕ} (hx : x < 2 ^ 20) :
    secpCube7Nat x = lowCube60Nat x := by
  unfold secpCube7Nat
  have hx3 : x * x * x + 7 = lowCube60Nat x := by unfold lowCube60Nat; ring
  rw [hx3]
  exact Nat.mod_eq_of_lt (lt_trans (lowCube60Nat_lt_two_pow_60 hx) (by decide : 2 ^ 60 < Secp256k1.p))

def mobiusLowCube60_4 : ℕ → ℕ → ℕ → ℕ → CubeAcc
  | 0, r0, a0, b0 =>
      let r1 := r0 + a0; let a1 := a0 + b0; let b1 := b0 + 6
      let r2 := r1 + a1; let a2 := a1 + b1; let b2 := b1 + 6
      let r3 := r2 + a2; let a3 := a2 + b2; let b3 := b2 + 6
      let r4 := r3 + a3; let a4 := a3 + b3; let b4 := b3 + 6
      let lo := r0 ||| ((r0 ^^^ r1) <<< 60)
      let hi := r2 ||| ((r2 ^^^ r3) <<< 60)
      ⟨lo ||| ((lo ^^^ hi) <<< 120), r4, a4, b4⟩
  | d + 1, rhs, d1, d2 =>
      let lo := mobiusLowCube60_4 d rhs d1 d2
      let hi := mobiusLowCube60_4 d lo.rhs lo.d1 lo.d2
      ⟨lo.m ||| ((lo.m ^^^ hi.m) <<< (240 <<< d)), hi.rhs, hi.d1, hi.d2⟩

theorem mobiusLowCube60_4_sound :
    ∀ (d off : ℕ), off + 2 ^ (d + 2) ≤ 2 ^ 20 →
      IsMobiusPacked 60 (d + 2) (fun u => lowCube60Nat (off + u))
        (mobiusLowCube60_4 d (lowCube60Nat off) (lowCube60D1 off) (lowCube60D2 off)).m ∧
      (mobiusLowCube60_4 d (lowCube60Nat off) (lowCube60D1 off) (lowCube60D2 off)).rhs =
        lowCube60Nat (off + 2 ^ (d + 2)) ∧
      (mobiusLowCube60_4 d (lowCube60Nat off) (lowCube60D1 off) (lowCube60D2 off)).d1 =
        lowCube60D1 (off + 2 ^ (d + 2)) ∧
      (mobiusLowCube60_4 d (lowCube60Nat off) (lowCube60D1 off) (lowCube60D2 off)).d2 =
        lowCube60D2 (off + 2 ^ (d + 2))
  | 0, off, hle => by
      have hstep : ∀ x, lowCube60Nat x + lowCube60D1 x = lowCube60Nat (x + 1) ∧
          lowCube60D1 x + lowCube60D2 x = lowCube60D1 (x + 1) ∧
          lowCube60D2 x + 6 = lowCube60D2 (x + 1) := fun x => by
        unfold lowCube60Nat lowCube60D1 lowCube60D2; refine ⟨by ring, by ring, by ring⟩
      unfold mobiusLowCube60_4
      dsimp only
      obtain ⟨hr1, ha1, hb1⟩ := hstep off
      obtain ⟨hr2, ha2, hb2⟩ := hstep (off + 1)
      obtain ⟨hr3, ha3, hb3⟩ := hstep (off + 2)
      obtain ⟨hr4, ha4, hb4⟩ := hstep (off + 3)
      rw [hr1, ha1, hb1, hr2, ha2, hb2, hr3, ha3, hb3, hr4, ha4, hb4]
      have h0 := isMobiusPacked_zero 60 (fun u => lowCube60Nat (off + u))
        (by simpa using lowCube60Nat_lt_two_pow_60 (by omega))
      have h1 := isMobiusPacked_zero 60 (fun u => lowCube60Nat (off + (u + 2 ^ 0)))
        (by simpa using lowCube60Nat_lt_two_pow_60 (by omega))
      have h2 := isMobiusPacked_zero 60 (fun u => lowCube60Nat (off + (u + 2 ^ 1)))
        (by simpa using lowCube60Nat_lt_two_pow_60 (by omega))
      have h3 := isMobiusPacked_zero 60 (fun u => lowCube60Nat (off + ((u + 2 ^ 0) + 2 ^ 1)))
        (by simpa using lowCube60Nat_lt_two_pow_60 (by omega))
      have hlo := isMobiusPacked_step 60 0 (fun u => lowCube60Nat (off + u)) _ _ h0 h1
      have hhi := isMobiusPacked_step 60 0 (fun u => lowCube60Nat (off + (u + 2 ^ 1))) _ _ h2 h3
      have hall := isMobiusPacked_step 60 1 (fun u => lowCube60Nat (off + u)) _ _ hlo hhi
      exact ⟨hall, by rfl, by rfl, by rfl⟩
  | d + 1, off, hle => by
      have hoff : off + 2 ^ (d + 2) + 2 ^ (d + 2) = off + 2 ^ (d + 1 + 2) := by
        rw [show d + 1 + 2 = (d + 2) + 1 by omega, pow_succ]; ring
      have hpos : 0 < 2 ^ (d + 2) := Nat.two_pow_pos (d + 2)
      obtain ⟨hlo_m, hlo_r, hlo_1, hlo_2⟩ := mobiusLowCube60_4_sound d off (by omega)
      obtain ⟨hhi_m, hhi_r, hhi_1, hhi_2⟩ := mobiusLowCube60_4_sound d (off + 2 ^ (d + 2)) (by omega)
      unfold mobiusLowCube60_4
      dsimp only
      rw [hlo_r, hlo_1, hlo_2]
      have hshift : 240 <<< d = 60 * 2 ^ (d + 2) := by rw [Nat.shiftLeft_eq]; ring
      rw [hshift]
      have hhi_m' : IsMobiusPacked 60 (d + 2)
          (fun u => lowCube60Nat (off + (u + 2 ^ (d + 2))))
          (mobiusLowCube60_4 d (lowCube60Nat (off + 2 ^ (d + 2)))
            (lowCube60D1 (off + 2 ^ (d + 2))) (lowCube60D2 (off + 2 ^ (d + 2)))).m := by
        have hfun : (fun u => lowCube60Nat (off + (u + 2 ^ (d + 2)))) =
            (fun u => lowCube60Nat (off + 2 ^ (d + 2) + u)) := funext fun u => by congr 1; omega
        rw [hfun]; exact hhi_m
      have hall := isMobiusPacked_step 60 (d + 2) (fun u => lowCube60Nat (off + u)) _ _ hlo_m hhi_m'
      exact ⟨hall, by rw [hhi_r, hoff], by rw [hhi_1, hoff], by rw [hhi_2, hoff]⟩

/-! ## 4. Bit-Parallel `outerProd256` & `outerProd384` Inverse Verifiers -/

def spreadStepW (W K k x : ℕ) : ℕ :=
  let B := 2 ^ k
  let S := B * W
  let loM := blockMask B (2 * S) (K - 1 - k)
  (x &&& loM) ||| ((x &&& (loM <<< B)) <<< (B * (W - 1)))

def spreadAuxW (W K : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => spreadAuxW W K k (spreadStepW W K k x)

private def SpreadInvW (W K k c x : ℕ) : Prop :=
  ∀ t : ℕ, x.testBit t =
    (decide (t % (2 ^ k * W) < 2 ^ k) &&
     decide (t / (2 ^ k * W) < 2 ^ (K - k)) &&
     c.testBit ((t / (2 ^ k * W)) * 2 ^ k + t % (2 ^ k * W)))

private theorem spreadStepW_preserves (W K k c x : ℕ) (hW : 2 ≤ W) (hk : k + 1 ≤ K)
    (hx : SpreadInvW W K (k + 1) c x) :
    SpreadInvW W K k c (spreadStepW W K k x) := by
  intro t
  unfold spreadStepW
  set B := 2 ^ k
  set S := B * W
  have hB_pos : 0 < B := Nat.two_pow_pos k
  have hBS : B ≤ S := by change B ≤ B * W; nlinarith
  have hB2S : B ≤ 2 * S := by omega
  have hS_pos : 0 < S := by omega
  have h2S_pos : 0 < 2 * S := by omega
  have hB2 : 2 ^ (k + 1) = 2 * B := by rw [pow_succ]; ring
  have h2SW : 2 ^ (k + 1) * W = 2 * S := by rw [hB2]; change 2 * B * W = 2 * (B * W); ring
  have hKk : K - (k + 1) = K - 1 - k := by omega
  have hKk' : K - k = (K - 1 - k) + 1 := by omega
  have hBW1 : B * (W - 1) + B = S := by
    calc B * (W - 1) + B = B * ((W - 1) + 1) := by ring
      _ = B * W := by rw [Nat.sub_add_cancel (by omega)]
      _ = S := rfl
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftLeft, blockMask_testBit B (2 * S) hB2S hB_pos (K - 1 - k)]
  set q := t / S
  set r := t % S
  have hr_lt : r < S := Nat.mod_lt t hS_pos
  have ht_eq : t = q * S + r := by rw [mul_comm q S]; exact (Nat.div_add_mod t S).symm
  rcases Nat.mod_two_eq_zero_or_one q with heven | hodd
  · set q₀ := q / 2
    have hq_eq : q = 2 * q₀ := by omega
    have ht_2S : t = q₀ * (2 * S) + r := by rw [ht_eq, hq_eq]; ring
    have hmod_2S : t % (2 * S) = r := by
      rw [ht_2S, show q₀ * (2 * S) + r = r + q₀ * (2 * S) by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv_2S : t / (2 * S) = q₀ := by
      rw [ht_2S, show q₀ * (2 * S) + r = r + q₀ * (2 * S) by ring,
        Nat.add_mul_div_right _ _ h2S_pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hhi_false : (decide (B * (W - 1) ≤ t) &&
        (x.testBit (t - B * (W - 1)) &&
         (decide (B ≤ t - B * (W - 1)) &&
          (blockMask B (2 * S) (K - 1 - k)).testBit (t - B * (W - 1) - B)))) = false := by
      by_cases h1 : B * (W - 1) ≤ t
      · by_cases h2 : B ≤ t - B * (W - 1)
        · have hsub : t - B * (W - 1) - B = t - S := by rw [Nat.sub_sub, hBW1]
          rw [hsub, blockMask_testBit B (2 * S) hB2S hB_pos (K - 1 - k)]
          have hq0_pos : 0 < q₀ := by
            by_contra h0
            have hq00 : q₀ = 0 := by omega
            rw [hq00, zero_mul, zero_add] at ht_2S; omega
          have hts : t - S = (q₀ - 1) * (2 * S) + (S + r) := by
            have h1' : (q₀ - 1) * (2 * S) + 2 * S = q₀ * (2 * S) := by
              calc (q₀ - 1) * (2 * S) + 2 * S
                  = (q₀ - 1 + 1) * (2 * S) := by ring
                _ = q₀ * (2 * S) := by rw [Nat.sub_add_cancel hq0_pos]
            omega
          have hmod' : (t - S) % (2 * S) = S + r := by
            rw [hts, show (q₀ - 1) * (2 * S) + (S + r) = (S + r) + (q₀ - 1) * (2 * S) by ring,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          simp [show ¬ ((t - S) % (2 * S) < B) by rw [hmod']; omega]
        · simp [h2]
      · simp [h1]
    rw [hhi_false, Bool.or_false, hmod_2S, hdiv_2S]
    have hq_iff : (q₀ < 2 ^ (K - 1 - k)) ↔ (q < 2 ^ (K - k)) := by rw [hq_eq, hKk', pow_succ]; omega
    by_cases hrB : r < B
    · by_cases hqlt : q₀ < 2 ^ (K - 1 - k)
      · have hxt := hx t
        rw [h2SW, hB2, hKk, hmod_2S, hdiv_2S] at hxt
        simp only [show r < 2 * B by omega, decide_true, hqlt, Bool.true_and] at hxt
        have hidx : q₀ * (2 * B) + r = q * B + r := by rw [hq_eq]; ring
        simp [hrB, hqlt, hq_iff.mp hqlt, hxt, hidx]
      · simp [hrB, hqlt, show ¬ (q < 2 ^ (K - k)) from fun h => hqlt (hq_iff.mpr h)]
    · simp [hrB]
  · set q₀ := q / 2
    have hq_eq : q = 2 * q₀ + 1 := by omega
    have ht_2S : t = q₀ * (2 * S) + (S + r) := by rw [ht_eq, hq_eq]; ring
    have hmod_2S : t % (2 * S) = S + r := by
      rw [ht_2S, show q₀ * (2 * S) + (S + r) = (S + r) + q₀ * (2 * S) by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [show ¬ (t % (2 * S) < B) by rw [hmod_2S]; omega, decide_false, Bool.false_and,
      Bool.and_false, Bool.false_or]
    have h1 : B * (W - 1) ≤ t := by omega
    set t' := t - B * (W - 1)
    have ht'_eq : t' = q₀ * (2 * S) + (B + r) := by omega
    have h2 : B ≤ t' := by omega
    have ht''_eq : t' - B = q₀ * (2 * S) + r := by omega
    rw [blockMask_testBit B (2 * S) hB2S hB_pos (K - 1 - k)]
    have hmod'' : (t' - B) % (2 * S) = r := by
      rw [ht''_eq, show q₀ * (2 * S) + r = r + q₀ * (2 * S) by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv'' : (t' - B) / (2 * S) = q₀ := by
      rw [ht''_eq, show q₀ * (2 * S) + r = r + q₀ * (2 * S) by ring,
        Nat.add_mul_div_right _ _ h2S_pos, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hmod'', hdiv'']
    have hq_iff : (q₀ < 2 ^ (K - 1 - k)) ↔ (q < 2 ^ (K - k)) := by rw [hq_eq, hKk', pow_succ]; omega
    by_cases hrB : r < B
    · by_cases hqlt : q₀ < 2 ^ (K - 1 - k)
      · have hmod' : t' % (2 * S) = B + r := by
          rw [ht'_eq, show q₀ * (2 * S) + (B + r) = (B + r) + q₀ * (2 * S) by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hdiv' : t' / (2 * S) = q₀ := by
          rw [ht'_eq, show q₀ * (2 * S) + (B + r) = (B + r) + q₀ * (2 * S) by ring,
            Nat.add_mul_div_right _ _ h2S_pos, Nat.div_eq_of_lt (by omega), zero_add]
        have hxt' := hx t'
        rw [h2SW, hB2, hKk, hmod', hdiv'] at hxt'
        simp only [show B + r < 2 * B by omega, decide_true, hqlt, Bool.true_and] at hxt'
        have hidx : q₀ * (2 * B) + (B + r) = q * B + r := by rw [hq_eq]; ring
        simp [h1, h2, hrB, hqlt, hq_iff.mp hqlt, hxt', hidx]
      · simp [h1, h2, hrB, hqlt, show ¬ (q < 2 ^ (K - k)) from fun h => hqlt (hq_iff.mpr h)]
    · simp [h1, h2, hrB]

private theorem spreadAuxW_preserves (W K c : ℕ) (hW : 2 ≤ W) :
    ∀ k x, k ≤ K → SpreadInvW W K k c x → SpreadInvW W K 0 c (spreadAuxW W K k x)
  | 0, _, _, hinv => hinv
  | k + 1, x, hk, hinv =>
      spreadAuxW_preserves W K c hW k (spreadStepW W K k x) (by omega)
        (spreadStepW_preserves W K k c x hW hk hinv)

private theorem spreadAuxW_testBit (W K c t : ℕ) (hW : 2 ≤ W) (hK : 1 ≤ K) :
    (spreadAuxW W K K c).testBit t =
      (decide (t % W = 0) && decide (t / W < 2 ^ K) && c.testBit (t / W)) := by
  have hstepTop : spreadStepW W K (K - 1) c = spreadStepW W K (K - 1) (c % 2 ^ (2 ^ K)) := by
    unfold spreadStepW
    have hm : blockMask (2 ^ (K - 1)) (2 * (2 ^ (K - 1) * W)) (K - 1 - (K - 1)) =
        2 ^ (2 ^ (K - 1)) - 1 := by
      rw [Nat.sub_self]; unfold blockMask; rw [Nat.shiftLeft_eq, one_mul]
    have h2K : 2 ^ (K - 1) + 2 ^ (K - 1) = 2 ^ K := by
      have : K = (K - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ, mul_two]
    have hlo : c &&& blockMask (2 ^ (K - 1)) (2 * (2 ^ (K - 1) * W)) (K - 1 - (K - 1)) =
        (c % 2 ^ (2 ^ K)) &&& blockMask (2 ^ (K - 1)) (2 * (2 ^ (K - 1) * W)) (K - 1 - (K - 1)) := by
      apply Nat.eq_of_testBit_eq; intro u
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow, hm, Nat.testBit_two_pow_sub_one]
      by_cases hu : u < 2 ^ (K - 1)
      · simp [hu, show u < 2 ^ K by omega]
      · simp [hu]
    have hhi : c &&& (blockMask (2 ^ (K - 1)) (2 * (2 ^ (K - 1) * W)) (K - 1 - (K - 1)) <<< 2 ^ (K - 1)) =
        (c % 2 ^ (2 ^ K)) &&& (blockMask (2 ^ (K - 1)) (2 * (2 ^ (K - 1) * W)) (K - 1 - (K - 1)) <<< 2 ^ (K - 1)) := by
      apply Nat.eq_of_testBit_eq; intro u
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hm,
        Nat.testBit_two_pow_sub_one]
      by_cases hu : u < 2 ^ K
      · simp [hu]
      · have hnot : ¬ (u - 2 ^ (K - 1) < 2 ^ (K - 1)) := by omega
        simp only [hu, decide_false, Bool.false_and, hnot, Bool.and_false]
    dsimp only; rw [hlo, hhi]
  have hinvK : SpreadInvW W K K c (c % 2 ^ (2 ^ K)) := by
    intro u
    rw [Nat.testBit_mod_two_pow, Nat.sub_self, pow_zero]
    have hpos : 0 < 2 ^ K * W := Nat.mul_pos (Nat.two_pow_pos K) (by omega)
    by_cases hu : u < 2 ^ K
    · have huW : u < 2 ^ K * W := by nlinarith
      rw [Nat.mod_eq_of_lt huW, Nat.div_eq_of_lt huW]
      simp [hu]
    · by_cases huW : u < 2 ^ K * W
      · rw [Nat.mod_eq_of_lt huW, Nat.div_eq_of_lt huW]
        simp [hu]
      · have hge : 1 ≤ u / (2 ^ K * W) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
        have hnot : ¬ (u / (2 ^ K * W) < 1) := by omega
        simp [hu, hnot]
  have hKeq : K = (K - 1) + 1 := by omega
  have hinvK' : SpreadInvW W K ((K - 1) + 1) c (c % 2 ^ (2 ^ K)) := hKeq ▸ hinvK
  have h0 := spreadAuxW_preserves W K c hW (K - 1) (spreadStepW W K (K - 1) c) (by omega)
    (by rw [hstepTop]; exact spreadStepW_preserves W K (K - 1) c (c % 2 ^ (2 ^ K)) hW (by omega) hinvK') t
  have haux : spreadAuxW W K K c = spreadAuxW W K (K - 1) (spreadStepW W K (K - 1) c) := by
    nth_rw 2 [hKeq]; rfl
  rw [haux, h0]
  simp only [pow_zero, one_mul, mul_one, Nat.sub_zero]
  by_cases h0' : t % W = 0
  · simp [h0']
  · simp [h0', show ¬ (t % W < 1) by omega]

private theorem sum_mul_two_pow_W_lt (W : ℕ) (f : ℕ → ℕ) (hf : ∀ m, f m < 2 ^ W) :
    ∀ N : ℕ, (∑ m ∈ Finset.range N, f m * 2 ^ (m * W)) < 2 ^ (N * W)
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_range_succ]
      have ih := sum_mul_two_pow_W_lt W f hf N
      have hpow : 2 ^ ((N + 1) * W) = 2 ^ W * 2 ^ (N * W) := by rw [← pow_add]; congr 1; ring
      have hmul : f N * 2 ^ (N * W) + 2 ^ (N * W) ≤ 2 ^ W * 2 ^ (N * W) := by
        calc f N * 2 ^ (N * W) + 2 ^ (N * W) = (f N + 1) * 2 ^ (N * W) := by ring
          _ ≤ 2 ^ W * 2 ^ (N * W) := Nat.mul_le_mul_right _ (hf N)
      omega

private theorem sum_mul_two_pow_W_testBit (W : ℕ) (f : ℕ → ℕ) (hf : ∀ m, f m < 2 ^ W) :
    ∀ (N j b : ℕ), b < W →
      (∑ m ∈ Finset.range N, f m * 2 ^ (m * W)).testBit (j * W + b) =
        if j < N then (f j).testBit b else false
  | 0, _, _, _ => by simp
  | N + 1, j, b, hb => by
      rw [Finset.sum_range_succ]
      have hlt := sum_mul_two_pow_W_lt W f hf N
      by_cases hj : j < N
      · simp only [show j < N + 1 by omega, ↓reduceIte]
        have hdvd : 2 ^ (j * W + b + 1) ∣ 2 ^ (N * W) := Nat.pow_dvd_pow 2 (by nlinarith)
        rcases hdvd with ⟨q, hq⟩
        rw [Nat.testBit_eq_decide_div_mod_eq, hq, pow_succ]
        have heq : (∑ m ∈ Finset.range N, f m * 2 ^ (m * W)) + f N * (2 ^ (j * W + b) * 2 * q) =
            (∑ m ∈ Finset.range N, f m * 2 ^ (m * W)) + (2 * (f N * q)) * 2 ^ (j * W + b) := by ring
        rw [heq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left,
          ← Nat.testBit_eq_decide_div_mod_eq, sum_mul_two_pow_W_testBit W f hf N j b hb]
        simp [hj]
      · by_cases hjeq : j = N
        · subst hjeq
          simp only [lt_add_iff_pos_right, Nat.zero_lt_one, ↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            pow_add, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, zero_add]
        · simp only [show ¬ (j < N + 1) by omega, ↓reduceIte]
          have htot := sum_mul_two_pow_W_lt W f hf (N + 1)
          rw [Finset.sum_range_succ] at htot
          have hle_exp : (N + 1) * W ≤ j * W + b := by
            have : (N + 1) * W ≤ j * W := Nat.mul_le_mul_right W (by omega)
            omega
          exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le htot (Nat.pow_le_pow_right (by decide) hle_exp))

private theorem spreadAuxW_mul_testBit (W K c r j b : ℕ) (hW : 2 ≤ W) (hK : 1 ≤ K)
    (hr : r < 2 ^ W) (hj : j < 2 ^ K) (hb : b < W) :
    (spreadAuxW W K K c * r).testBit (j * W + b) = (c.testBit j && r.testBit b) := by
  have hsum_eq : spreadAuxW W K K c =
      ∑ m ∈ Finset.range (2 ^ K), (if c.testBit m then 1 else 0) * 2 ^ (m * W) := by
    have hf : ∀ m, (if c.testBit m then 1 else 0) < 2 ^ W := fun m => by
      have : 1 < 2 ^ W := by calc 1 < 2 ^ 1 := by decide
                                _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
      cases c.testBit m
      · simp
      · simp; omega
    apply Nat.eq_of_testBit_eq; intro t
    rw [spreadAuxW_testBit W K c t hW hK]
    have ht : t = (t / W) * W + (t % W) := by
      have hdm := (Nat.div_add_mod t W).symm; rw [mul_comm] at hdm; exact hdm
    conv_rhs => rw [ht]
    rw [sum_mul_two_pow_W_testBit W _ hf (2 ^ K) (t / W) (t % W) (Nat.mod_lt t (by omega))]
    by_cases hq : t / W < 2 ^ K
    · simp only [hq, decide_true, Bool.and_true, ↓reduceIte]
      cases c.testBit (t / W)
      · simp
      · simp only [↓reduceIte, Bool.and_true]
        by_cases hr0 : t % W = 0
        · simp [hr0]
        · simp only [hr0, decide_false]
          exact (Nat.testBit_lt_two_pow (by
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (t % W) := Nat.pow_le_pow_right (by decide) (by omega))).symm
    · simp [hq]
  rw [hsum_eq, Finset.sum_mul]
  have heq : (∑ m ∈ Finset.range (2 ^ K), (if c.testBit m then 1 else 0) * 2 ^ (m * W) * r) =
      ∑ m ∈ Finset.range (2 ^ K), (if c.testBit m then r else 0) * 2 ^ (m * W) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    cases c.testBit m <;> simp [mul_comm]
  rw [heq]
  have hf : ∀ m, (if c.testBit m then r else 0) < 2 ^ W := fun m => by
    cases c.testBit m
    · exact Nat.two_pow_pos W
    · exact hr
  rw [sum_mul_two_pow_W_testBit W _ hf (2 ^ K) j b hb]
  simp only [hj, ↓reduceIte]
  cases c.testBit j <;> simp

def targetIdAuxW (W : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc => targetIdAuxW W j (acc ||| (1 <<< (j * W + j)))

theorem targetIdAuxW_testBit (W : ℕ) :
    ∀ (m acc j b : ℕ), m ≤ W → j < W → b < W →
      (targetIdAuxW W m acc).testBit (j * W + b) =
        (acc.testBit (j * W + b) || (decide (j < m) && decide (b = j)))
  | 0, acc, _, _, _, _, _ => by simp [targetIdAuxW]
  | m + 1, acc, j, b, hm, hj, hb => by
      unfold targetIdAuxW
      rw [targetIdAuxW_testBit W m _ j b (by omega) hj hb, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1bit : ∀ u : ℕ, (1 : ℕ).testBit u = decide (u = 0) := fun u => by
        cases u with
        | zero => decide
        | succ k =>
            exact Nat.testBit_lt_two_pow (by
              calc 1 < 2 ^ 1 := by decide
                _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega))
      rw [h1bit]
      have heq_iff : (m * W + m ≤ j * W + b ∧ j * W + b - (m * W + m) = 0) ↔
          (j = m ∧ b = j) := by
        constructor
        · rintro ⟨h1, h2⟩
          have heq : j * W + b = m * W + m := by omega
          have hjm : j = m := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (j + 1) * W ≤ m * W := Nat.mul_le_mul_right W (by omega)
              nlinarith
            · have : (m + 1) * W ≤ j * W := Nat.mul_le_mul_right W (by omega)
              nlinarith
          subst hjm; exact ⟨rfl, by omega⟩
        · rintro ⟨rfl, rfl⟩; omega
      have hterm : (decide (m * W + m ≤ j * W + b) &&
          decide (j * W + b - (m * W + m) = 0)) =
          (decide (j = m) && decide (b = j)) :=
        Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact heq_iff)
      rw [hterm]
      by_cases hjm : j = m
      · subst hjm; simp [Nat.lt_succ_self j]
      · simp [hjm, show (j < m + 1) ↔ (j < m) by omega]

/-! ### Fast `outerProd256` (`W = 256, K = 8`) & `outerProd384` (`W = 384, K = 9`) -/

def spread256 (m7 m6 m5 m4 m3 m2 m1 m0 c : ℕ) : ℕ :=
  let step (B m x : ℕ) : ℕ := (x &&& m) ||| ((x &&& (m <<< B)) <<< (B * 255))
  let x := step 128 m7 c
  let x := step 64  m6 x
  let x := step 32  m5 x
  let x := step 16  m4 x
  let x := step 8   m3 x
  let x := step 4   m2 x
  let x := step 2   m1 x
  step 1 m0 x

theorem spread256_eq (c : ℕ) :
    spread256
      (blockMask 128 65536 0) (blockMask 64 32768 1)
      (blockMask 32  16384 2) (blockMask 16 8192  3)
      (blockMask 8   4096  4) (blockMask 4  2048  5)
      (blockMask 2   1024  6) (blockMask 1  512   7) c =
    spreadAuxW 256 8 8 c := rfl

def outerProd256Loop (m7 m6 m5 m4 m3 m2 m1 m0 : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | c :: cs, r :: rs, acc =>
      outerProd256Loop m7 m6 m5 m4 m3 m2 m1 m0 cs rs
        (acc ^^^ (spread256 m7 m6 m5 m4 m3 m2 m1 m0 c * r))
  | _, _, acc => acc

def outerProd256 (cols rows : List ℕ) : ℕ :=
  outerProd256Loop
    (blockMask 128 65536 0) (blockMask 64 32768 1)
    (blockMask 32  16384 2) (blockMask 16 8192  3)
    (blockMask 8   4096  4) (blockMask 4  2048  5)
    (blockMask 2   1024  6) (blockMask 1  512   7)
    cols rows 0

def targetId256 : ℕ := targetIdAuxW 256 256 0

private theorem outerProd256Loop_testBit (j b : ℕ) (hj : j < 256) (hb : b < 256) :
    ∀ (cols rows : List ℕ) (acc : ℕ) (hlen : cols.length = rows.length),
      (∀ r ∈ rows, r < 2 ^ 256) →
      boolToZ2 ((outerProd256Loop
        (blockMask 128 65536 0) (blockMask 64 32768 1)
        (blockMask 32  16384 2) (blockMask 16 8192  3)
        (blockMask 8   4096  4) (blockMask 4  2048  5)
        (blockMask 2   1024  6) (blockMask 1  512   7)
        cols rows acc).testBit (j * 256 + b)) =
      boolToZ2 (acc.testBit (j * 256 + b)) +
      ∑ i : Fin rows.length,
        boolToZ2 ((cols[i.val]'(hlen.symm ▸ i.isLt)).testBit j) * boolToZ2 (rows[i.val].testBit b)
  | [], [], acc, _, _ => by simp [outerProd256Loop]
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | c :: cs, r :: rs, acc, hlen, hlt => by
      have hlen' : cs.length = rs.length := by simpa using hlen
      have hr : r < 2 ^ 256 := hlt r (by simp)
      have hlt' : ∀ r' ∈ rs, r' < 2 ^ 256 := fun r' hr' => hlt r' (by simp [hr'])
      unfold outerProd256Loop
      rw [outerProd256Loop_testBit j b hj hb cs rs _ hlen' hlt',
        Nat.testBit_xor, boolToZ2_xor_sc, spread256_eq,
        spreadAuxW_mul_testBit 256 8 c r j b (by decide) (by decide) hr hj hb, boolToZ2_and_sc]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      ring

theorem outerProd256_targetId_sound (cols rows : List ℕ)
    (hlen : cols.length = rows.length) (hlt : ∀ r ∈ rows, r < 2 ^ 256)
    (hok : outerProd256 cols rows = targetId256) (j b : ℕ) (hj : j < 256) (hb : b < 256) :
    (∑ i : Fin rows.length,
      boolToZ2 ((cols[i.val]'(by omega)).testBit j) * boolToZ2 (rows[i.val].testBit b)) =
      if b = j then 1 else 0 := by
  have hL := outerProd256Loop_testBit j b hj hb cols rows 0 hlen hlt
  change boolToZ2 ((outerProd256 cols rows).testBit (j * 256 + b)) =
      boolToZ2 ((0 : ℕ).testBit (j * 256 + b)) + _ at hL
  rw [Nat.zero_testBit] at hL
  have hz : boolToZ2 false = 0 := rfl
  rw [hz, zero_add, hok] at hL
  have hR := targetIdAuxW_testBit 256 256 0 j b (le_refl 256) hj hb
  change (targetId256).testBit (j * 256 + b) = _ at hR
  simp only [Nat.zero_testBit, Bool.false_or, hj, decide_true, Bool.true_and] at hR
  rw [hR] at hL
  rw [← hL]
  by_cases h : b = j <;> simp [h, boolToZ2]

def spread384 (m8 m7 m6 m5 m4 m3 m2 m1 m0 c : ℕ) : ℕ :=
  let step (B m x : ℕ) : ℕ := (x &&& m) ||| ((x &&& (m <<< B)) <<< (B * 383))
  let x := step 256 m8 c
  let x := step 128 m7 x
  let x := step 64  m6 x
  let x := step 32  m5 x
  let x := step 16  m4 x
  let x := step 8   m3 x
  let x := step 4   m2 x
  let x := step 2   m1 x
  step 1 m0 x

theorem spread384_eq (c : ℕ) :
    spread384
      (blockMask 256 196608 0) (blockMask 128 98304 1)
      (blockMask 64  49152  2) (blockMask 32  24576 3)
      (blockMask 16  12288  4) (blockMask 8   6144  5)
      (blockMask 4   3072   6) (blockMask 2   1536  7)
      (blockMask 1   768    8) c =
    spreadAuxW 384 9 9 c := rfl

def outerProd384Loop (m8 m7 m6 m5 m4 m3 m2 m1 m0 : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | c :: cs, r :: rs, acc =>
      outerProd384Loop m8 m7 m6 m5 m4 m3 m2 m1 m0 cs rs
        (acc ^^^ (spread384 m8 m7 m6 m5 m4 m3 m2 m1 m0 c * r))
  | _, _, acc => acc

def outerProd384 (cols rows : List ℕ) : ℕ :=
  outerProd384Loop
    (blockMask 256 196608 0) (blockMask 128 98304 1)
    (blockMask 64  49152  2) (blockMask 32  24576 3)
    (blockMask 16  12288  4) (blockMask 8   6144  5)
    (blockMask 4   3072   6) (blockMask 2   1536  7)
    (blockMask 1   768    8)
    cols rows 0

def targetId384 : ℕ := targetIdAuxW 384 384 0

private theorem outerProd384Loop_testBit (j b : ℕ) (hj : j < 384) (hb : b < 384) :
    ∀ (cols rows : List ℕ) (acc : ℕ) (hlen : cols.length = rows.length),
      (∀ r ∈ rows, r < 2 ^ 384) →
      boolToZ2 ((outerProd384Loop
        (blockMask 256 196608 0) (blockMask 128 98304 1)
        (blockMask 64  49152  2) (blockMask 32  24576 3)
        (blockMask 16  12288  4) (blockMask 8   6144  5)
        (blockMask 4   3072   6) (blockMask 2   1536  7)
        (blockMask 1   768    8)
        cols rows acc).testBit (j * 384 + b)) =
      boolToZ2 (acc.testBit (j * 384 + b)) +
      ∑ i : Fin rows.length,
        boolToZ2 ((cols[i.val]'(hlen.symm ▸ i.isLt)).testBit j) * boolToZ2 (rows[i.val].testBit b)
  | [], [], acc, _, _ => by simp [outerProd384Loop]
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | c :: cs, r :: rs, acc, hlen, hlt => by
      have hlen' : cs.length = rs.length := by simpa using hlen
      have hr : r < 2 ^ 384 := hlt r (by simp)
      have hlt' : ∀ r' ∈ rs, r' < 2 ^ 384 := fun r' hr' => hlt r' (by simp [hr'])
      unfold outerProd384Loop
      rw [outerProd384Loop_testBit j b hj hb cs rs _ hlen' hlt',
        Nat.testBit_xor, boolToZ2_xor_sc, spread384_eq,
        spreadAuxW_mul_testBit 384 9 c r j b (by decide) (by decide) hr (by omega) hb, boolToZ2_and_sc]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      ring

theorem outerProd384_targetId_sound (cols rows : List ℕ)
    (hlen : cols.length = rows.length) (hlt : ∀ r ∈ rows, r < 2 ^ 384)
    (hok : outerProd384 cols rows = targetId384) (j b : ℕ) (hj : j < 384) (hb : b < 384) :
    (∑ i : Fin rows.length,
      boolToZ2 ((cols[i.val]'(by omega)).testBit j) * boolToZ2 (rows[i.val].testBit b)) =
      if b = j then 1 else 0 := by
  have hL := outerProd384Loop_testBit j b hj hb cols rows 0 hlen hlt
  change boolToZ2 ((outerProd384 cols rows).testBit (j * 384 + b)) =
      boolToZ2 ((0 : ℕ).testBit (j * 384 + b)) + _ at hL
  rw [Nat.zero_testBit] at hL
  have hz : boolToZ2 false = 0 := rfl
  rw [hz, zero_add, hok] at hL
  have hR := targetIdAuxW_testBit 384 384 0 j b (le_refl 384) hj hb
  change (targetId384).testBit (j * 384 + b) = _ at hR
  simp only [Nat.zero_testBit, Bool.false_or, hj, decide_true, Bool.true_and] at hR
  rw [hR] at hL
  rw [← hL]
  by_cases h : b = j <;> simp [h, boolToZ2]

/-! ## 5. Sliced `k = 20` ANF Decomposition (`0xF0000 ||| m₁₆`) & `secp384k1` Subcube Adapters -/

theorem natPopcount_add_f0000 (m16 : ℕ) (hm : m16 < 2 ^ 16) :
    natPopcount 20 (15 * 2 ^ 16 + m16) = 4 + natPopcount 16 m16 := by
  have htop : ∀ j, 16 ≤ j → j < 20 → (15 * 2 ^ 16 + m16).testBit j = true := fun j h1 h2 => by
    rw [testBit_add_two_pow_mul_of_lt m16 15 16 j hm]
    simp only [show ¬ (j < 16) by omega, ↓reduceIte]
    have hlt4 : j - 16 < 4 := by omega
    interval_cases (j - 16) <;> decide
  have hlo : ∀ k ≤ 16, natPopcount k (15 * 2 ^ 16 + m16) = natPopcount k m16 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        unfold natPopcount
        rw [ih (by omega), testBit_add_two_pow_mul_of_lt m16 15 16 k hm]
        simp [show k < 16 by omega]
  have hstep : ∀ k, natPopcount (k + 1) (15 * 2 ^ 16 + m16) =
      natPopcount k (15 * 2 ^ 16 + m16) + if (15 * 2 ^ 16 + m16).testBit k then 1 else 0 := fun _ => rfl
  rw [hstep 19, hstep 18, hstep 17, hstep 16,
    htop 19 (by omega) (by omega), htop 18 (by omega) (by omega),
    htop 17 (by omega) (by omega), htop 16 (by omega) (by omega),
    hlo 16 (le_refl 16)]
  simp; omega

/-- **Sliced `k = 20` ANF Decomposition:** For ANY `16`-bit mask `m₁₆ < 2^16`, the `20`-variable
ANF coefficient at `0xF0000 ||| m₁₆` equals the exact `ZMod 2`-sum over all 16 slices `s : Fin 16`
of the `16`-variable ANF coefficient at `m₁₆` on slice `[s · 65536, (s + 1) · 65536)`. -/
theorem anfCoeffAt_sliced20_eq_sum (g : ℕ → Bool) (m16 : ℕ) (hm : m16 < 2 ^ 16) :
    anfCoeffAt (maskToFinset 20 (15 * 2 ^ 16 + m16)) (boolFunToZ2 fun y : Fin 20 → Bool => g (decodeNat y)) =
      ∑ s : Fin 16,
        anfCoeffAt (maskToFinset 16 m16) (boolFunToZ2 fun y16 : Fin 16 → Bool => g (s.val * 65536 + decodeNat y16)) := by
  simp only [anfCoeffAt, LinearMap.coe_mk, AddHom.coe_mk, boolFunToZ2]
  have hprod :
      (∑ s : Fin 16, ∑ y16 ∈ f2Cube (maskToFinset 16 m16), boolToZ2 (g (s.val * 65536 + decodeNat y16))) =
      ∑ p ∈ (Finset.univ : Finset (Fin 16)) ×ˢ f2Cube (maskToFinset 16 m16),
        boolToZ2 (g (p.1.val * 65536 + decodeNat p.2)) :=
    (Finset.sum_product' _ _ _).symm
  rw [hprod]
  refine Finset.sum_bij (fun y _ => (⟨decodeNat (fun j : Fin 4 => y ⟨16 + j.val, by omega⟩),
        decodeNat_lt_two_pow_sc _⟩, fun j : Fin 16 => y ⟨j.val, by omega⟩)) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_univ, true_and, f2Cube, Finset.mem_filter,
      maskToFinset] at hy ⊢
    intro j hj
    apply hy ⟨j.val, by omega⟩
    intro hmem
    apply hj
    rw [testBit_add_two_pow_mul_of_lt m16 15 16 j.val hm] at hmem
    simpa [j.isLt] using hmem
  · intro y₁ _ y₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have hhi : (fun j : Fin 4 => y₁ ⟨16 + j.val, by omega⟩) =
        (fun j : Fin 4 => y₂ ⟨16 + j.val, by omega⟩) := by
      have hv : decodeNat (fun j : Fin 4 => y₁ ⟨16 + j.val, by omega⟩) =
          decodeNat (fun j : Fin 4 => y₂ ⟨16 + j.val, by omega⟩) := congrArg Fin.val h1
      rw [← encodeNat_decodeNat_sc (fun j : Fin 4 => y₁ ⟨16 + j.val, by omega⟩),
        ← encodeNat_decodeNat_sc (fun j : Fin 4 => y₂ ⟨16 + j.val, by omega⟩), hv]
    funext i
    by_cases hi : i.val < 16
    · exact congrFun h2 ⟨i.val, hi⟩
    · have hj : i.val - 16 < 4 := by omega
      have h := congrFun hhi ⟨i.val - 16, hj⟩
      have hidx : (⟨16 + (i.val - 16), by omega⟩ : Fin 20) = i := Fin.ext (by dsimp; omega)
      simpa [hidx] using h
  · intro p hp
    rcases p with ⟨s, y16⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, f2Cube, Finset.mem_filter,
      maskToFinset] at hp
    let y : Fin 20 → Bool := fun i =>
      if h : i.val < 16 then y16 ⟨i.val, h⟩ else encodeNat 4 s.val ⟨i.val - 16, by omega⟩
    refine ⟨y, ?_, ?_⟩
    · simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and, maskToFinset]
      intro j hj
      by_cases h16 : j.val < 16
      · simp only [y, h16, ↓reduceDIte]
        apply hp ⟨j.val, h16⟩
        intro hmem
        apply hj
        rw [testBit_add_two_pow_mul_of_lt m16 15 16 j.val hm]
        simpa [h16] using hmem
      · exfalso; apply hj
        rw [testBit_add_two_pow_mul_of_lt m16 15 16 j.val hm]
        simp only [h16, ↓reduceIte]
        have hlt4 : j.val - 16 < 4 := by omega
        interval_cases (j.val - 16) <;> decide
    · apply Prod.ext
      · apply Fin.ext; dsimp only
        have hfun : (fun j : Fin 4 => y ⟨16 + j.val, by omega⟩) = encodeNat 4 s.val := by
          funext j
          have hnot : ¬ (16 + j.val < 16) := by omega
          simp only [y, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        rw [hfun, decodeNat_encodeNat 4 s.val s.isLt]
      · funext j; simp [y, j.isLt]
  · intro y _
    dsimp only
    apply congrArg boolToZ2
    apply congrArg g
    unfold decodeNat
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 20 => i.val < 16), add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_mul]
      refine Finset.sum_bij (fun i hi => (⟨i.val - 16, by have := i.isLt; have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin 4))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j _
        exact ⟨⟨16 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by simp)⟩
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        have hidx : (⟨16 + (i.val - 16), by omega⟩ : Fin 20) = i := Fin.ext (by dsimp; omega)
        simp only [hidx]
        split_ifs
        · rw [show (65536 : ℕ) = 2 ^ 16 by decide, ← pow_add]
          exact congrArg (2 ^ ·) (by omega)
        · simp
    · refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin 16))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) h)
      · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      · intro _ _; rfl

/-- Generic `384`-bit `y² = x³ + c384.b (mod c384.p)` RHS map on `Fin 384 → Bool`. -/
def secp384CubeBits (c384 : J0CurveParams) (x : Fin 384 → Bool) (j : Fin 384) : Bool :=
  (cubePNat c384.p c384.b (decodeNat x)).testBit j.val

def rightLowBitsEmb384 (k : ℕ) (hk : k ≤ 384) : Fin k ↪ Fin (384 + 384) :=
  ⟨fun j => Fin.natAdd 384 ⟨j.val, by omega⟩, fun a b h => by
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd] at hv
    exact Fin.ext (by omega)⟩

theorem mulModPBits384_subcubeEmbed_rightLowBits (p k : ℕ) (hk : k ≤ 384) (a y₀ : ℕ)
    (ha_lt : a < 2 ^ 384) (hy₀_lt : y₀ < 2 ^ 384)
    (hy₀_low : ∀ j : Fin k, y₀.testBit j.val = false) (y : Fin k → Bool) (c : Fin 384) :
    mulModPBits 384 p
      (subcubeEmbed (Fin.append (encodeNat 384 a) (encodeNat 384 y₀)) (rightLowBitsEmb384 k hk) y) c =
      (mulPNat p a (y₀ + decodeNat y)).testBit c.val := by
  classical
  unfold mulModPBits mulPNat
  have hL : leftHalf 384
      (subcubeEmbed (Fin.append (encodeNat 384 a) (encodeNat 384 y₀)) (rightLowBitsEmb384 k hk) y) =
      encodeNat 384 a := by
    funext i
    unfold leftHalf subcubeEmbed
    have hnex : ¬ ∃ j : Fin k, rightLowBitsEmb384 k hk j = Fin.castAdd 384 i := by
      rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      simp [rightLowBitsEmb384] at hv; omega
    simp [hnex]
  have hR : rightHalf 384
      (subcubeEmbed (Fin.append (encodeNat 384 a) (encodeNat 384 y₀)) (rightLowBitsEmb384 k hk) y) =
      subcubeEmbed (encodeNat 384 y₀) (lowBitsEmb 384 k hk) y := by
    funext i
    unfold rightHalf subcubeEmbed
    by_cases hik : i.val < k
    · have hex1 : ∃ j : Fin k, rightLowBitsEmb384 k hk j = Fin.natAdd 384 i :=
        ⟨⟨i.val, hik⟩, Fin.ext (by simp [rightLowBitsEmb384])⟩
      have hex2 : ∃ j : Fin k, lowBitsEmb 384 k hk j = i := ⟨⟨i.val, hik⟩, Fin.ext rfl⟩
      have hc1 : hex1.choose = ⟨i.val, hik⟩ :=
        (rightLowBitsEmb384 k hk).injective (hex1.choose_spec.trans (Fin.ext (by simp [rightLowBitsEmb384])))
      have hc2 : hex2.choose = ⟨i.val, hik⟩ :=
        (lowBitsEmb 384 k hk).injective hex2.choose_spec
      simp only [hex1, hex2, ↓reduceDIte, hc1, hc2]
    · have hnex1 : ¬ ∃ j : Fin k, rightLowBitsEmb384 k hk j = Fin.natAdd 384 i := by
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        simp [rightLowBitsEmb384] at hv; have := j.isLt; omega
      have hnex2 : ¬ ∃ j : Fin k, lowBitsEmb 384 k hk j = i := by
        rintro ⟨j, hj⟩
        have hv : j.val = i.val := congrArg (Fin.val : Fin 384 → ℕ) hj
        have := j.isLt; omega
      simp only [hnex1, hnex2, ↓reduceDIte, Fin.append_right]
  rw [hL, hR, decodeNat_encodeNat 384 a ha_lt,
    decodeNat_subcubeEmbed_lowBits 384 k hk y₀ hy₀_lt hy₀_low y]

/-- Universal `384 × 384` biorthogonality bridge from `IsMobiusPacked 384 16` + `outerProd384`. -/
theorem biorth_of_mobius384_outerProd {N : ℕ}
    (base : Fin N → Bool) (emb : Fin 16 ↪ Fin N)
    (F : (Fin N → Bool) → (Fin 384 → Bool))
    (f : ℕ → ℕ)
    (hmatch : ∀ (c : Fin 384) (y : Fin 16 → Bool),
      F (subcubeEmbed base emb y) c = (f (decodeNat y)).testBit c.val)
    (masks cols : List ℕ) (M : ℕ)
    (hmlen : masks.length = 384) (hclen : cols.length = 384)
    (hsorted : isSortedFrom 0 masks = true)
    (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true)
    (hmob : IsMobiusPacked 384 16 f M)
    (houter : outerProd384 cols (extractSortedSlots 384 M 0 masks) = targetId384)
    (r c : Fin 384) :
    (∑ i : Fin 384,
      boolToZ2 ((cols[i.val]'(by rw [hclen]; exact i.isLt)).testBit r.val) •
        subcubeAnfFunc base emb (maskToFinset 16 (masks[i.val]'(by rw [hmlen]; exact i.isLt))))
      (boolFunToZ2 fun x => F x c) =
      if r = c then 1 else 0 := by
  let rows := extractSortedSlots 384 M 0 masks
  have hrows_len : rows.length = 384 := by rw [extractSortedSlots_length, hmlen]
  have hrows_lt : ∀ row ∈ rows, row < 2 ^ 384 := by
    intro row hrow
    rcases List.mem_iff_getElem.mp hrow with ⟨i, hi, rfl⟩
    have hi_m : i < masks.length := by rw [extractSortedSlots_length] at hi; exact hi
    rw [extractSortedSlots_getElem 384 M 0 masks i hi_m hsorted]
    exact and_low_mask_lt _ 384
  have hrow_bit : ∀ (i : Fin 384),
      subcubeAnfFunc base emb (maskToFinset 16 (masks[i.val]'(by rw [hmlen]; exact i.isLt)))
        (boolFunToZ2 fun x => F x c) =
      boolToZ2 ((rows[i.val]'(by rw [hrows_len]; exact i.isLt)).testBit c.val) := fun i => by
    have hmi_lt : (masks[i.val]'(by rw [hmlen]; exact i.isLt)) < 2 ^ 16 :=
      list_all_getElem_decide_sc hlt i.val (by rw [hmlen]; exact i.isLt)
    have hsub : (fun y : Fin 16 → Bool =>
        boolFunToZ2 (fun x => F x c) (subcubeEmbed base emb y)) =
        boolFunToZ2 (fun y : Fin 16 → Bool => (f (decodeNat y)).testBit c.val) := by
      funext y; unfold boolFunToZ2; dsimp only; rw [hmatch c y]
    rw [subcubeAnfFunc_apply, hsub,
      ← isMobiusPacked_eq_anfCoeffAt hmob (masks[i.val]'(by rw [hmlen]; exact i.isLt)) c.val hmi_lt c.isLt]
    have hget := extractSortedSlots_getElem 384 M 0 masks i.val (by rw [hmlen]; exact i.isLt) hsorted
    change boolToZ2 (M.testBit (384 * (masks[i.val]'(by rw [hmlen]; exact i.isLt)) + c.val)) =
      boolToZ2 ((extractSortedSlots 384 M 0 masks)[i.val].testBit c.val)
    rw [hget, and_low_mask_testBit _ 384 c.val c.isLt, Nat.testBit_shiftRight, Nat.sub_zero]
  rw [LinearMap.sum_apply]
  have hsum : (∑ i : Fin 384,
      (boolToZ2 ((cols[i.val]'(by rw [hclen]; exact i.isLt)).testBit r.val) •
        subcubeAnfFunc base emb (maskToFinset 16 (masks[i.val]'(by rw [hmlen]; exact i.isLt))))
        (boolFunToZ2 fun x => F x c)) =
      ∑ i : Fin rows.length,
        boolToZ2 ((cols[i.val]'(by rw [hclen, ← hrows_len]; exact i.isLt)).testBit r.val) *
          boolToZ2 (rows[i.val].testBit c.val) := by
    refine Finset.sum_bij (fun i _ => (⟨i.val, by rw [hrows_len]; exact i.isLt⟩ : Fin rows.length))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin rows.length → ℕ) h))
      (fun j _ => ⟨⟨j.val, by rw [← hrows_len]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => by simp only [LinearMap.smul_apply, smul_eq_mul, hrow_bit i])
  rw [hsum]
  have hres := outerProd384_targetId_sound cols rows (by rw [hclen, hrows_len]) hrows_lt houter r.val c.val r.isLt c.isLt
  rw [hres]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hne : c.val ≠ r.val := fun h => hrc (Fin.ext h.symm)
    simp [hrc, hne]

/-! ## 6. Shared Basepoints, Sorted Mask Lists, & Multi-Slice Helpers -/

def gxAligned20 : ℕ := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f00000
def gyAligned20 : ℕ := 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb100000
def x0_384 : ℕ := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798483ada7726a3c4655da4fbfc0e110000
def a0_384 : ℕ := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798483ada7726a3c4655da4fbfc0e1108a9
def y0_384 : ℕ := 0x314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482530000

def cube20Masks : List ℕ := [
  8191, 12287, 14335, 15359, 15871, 16127, 16255, 16319, 16351, 16367, 16375, 16379, 16381, 16382, 16383, 20479,
  22527, 23551, 24063, 24319, 24447, 24511, 24543, 24559, 24567, 24571, 24573, 24574, 24575, 26623, 27647, 28159,
  28415, 28543, 28607, 28639, 28655, 28663, 28667, 28669, 28670, 28671, 29695, 30207, 30463, 30591, 30655, 30687,
  30703, 30711, 30715, 30717, 30718, 30719, 31231, 31487, 31615, 31679, 31711, 31727, 31735, 31739, 31741, 31742,
  31743, 31999, 32127, 32191, 32223, 32239, 32247, 32251, 32253, 32254, 32255, 32383, 32447, 32479, 32495, 32503,
  32507, 32509, 32510, 32511, 32575, 32607, 32623, 32631, 32635, 32637, 32638, 32639, 32671, 32687, 32695, 32699,
  32701, 32702, 32703, 32719, 32727, 32731, 32733, 32734, 32735, 32743, 32747, 32749, 32750, 32751, 32755, 32757,
  32758, 32759, 32761, 32762, 32763, 32764, 32765, 32766, 32767, 36863, 38911, 39935, 40447, 40703, 40831, 40895,
  40927, 40943, 40951, 40955, 40957, 40958, 40959, 43007, 44031, 44543, 44799, 44927, 44991, 45023, 45039, 45047,
  45051, 45053, 45054, 45055, 46079, 46591, 46847, 46975, 47039, 47071, 47087, 47095, 47099, 47101, 47102, 47103,
  47615, 47871, 47999, 48063, 48095, 48111, 48119, 48123, 48125, 48126, 48127, 48383, 48511, 48575, 48607, 48623,
  48631, 48635, 48637, 48638, 48639, 48767, 48831, 48863, 48879, 48887, 48891, 48893, 48894, 48895, 48959, 48991,
  49007, 49015, 49019, 49021, 49022, 49023, 49055, 49071, 49079, 49083, 49085, 49086, 49087, 49103, 49111, 49115,
  49117, 49118, 49119, 49127, 49131, 49133, 49134, 49135, 49139, 49141, 49142, 49143, 49145, 49146, 49147, 49148,
  49149, 49150, 49151, 51199, 52223, 52735, 52991, 53119, 53183, 53215, 53231, 53239, 53243, 53245, 53246, 53247,
  54271, 54783, 55039, 55167, 55231, 55263, 55279, 55287, 55291, 55293, 55294, 55295, 55807, 56063, 56255, 56287
]
def mul20Masks : List ℕ := [
  8191, 12287, 14335, 15359, 15871, 16127, 16255, 16319, 16351, 16367, 16375, 16379, 16381, 16382, 16383, 20479,
  22527, 23551, 24063, 24319, 24447, 24511, 24543, 24559, 24567, 24571, 24573, 24574, 24575, 26623, 27647, 28159,
  28415, 28543, 28607, 28639, 28655, 28663, 28667, 28669, 28670, 28671, 29695, 30207, 30463, 30591, 30655, 30687,
  30703, 30711, 30715, 30717, 30718, 30719, 31231, 31487, 31615, 31679, 31711, 31727, 31735, 31739, 31741, 31742,
  31743, 31999, 32127, 32191, 32223, 32239, 32247, 32251, 32253, 32254, 32255, 32383, 32447, 32479, 32495, 32503,
  32507, 32509, 32510, 32511, 32575, 32607, 32623, 32631, 32635, 32637, 32638, 32639, 32671, 32687, 32695, 32699,
  32701, 32702, 32703, 32719, 32727, 32731, 32733, 32734, 32735, 32743, 32747, 32749, 32750, 32751, 32755, 32757,
  32758, 32759, 32761, 32762, 32763, 32764, 32765, 32766, 32767, 36863, 38911, 39935, 40447, 40703, 40831, 40895,
  40927, 40943, 40951, 40955, 40957, 40958, 40959, 43007, 44031, 44543, 44799, 44927, 44991, 45023, 45039, 45047,
  45051, 45053, 45054, 45055, 46079, 46591, 46847, 46975, 47039, 47071, 47087, 47095, 47099, 47101, 47102, 47103,
  47615, 47871, 47999, 48063, 48095, 48111, 48119, 48123, 48125, 48126, 48127, 48383, 48511, 48575, 48607, 48623,
  48631, 48635, 48637, 48638, 48639, 48767, 48831, 48863, 48879, 48887, 48891, 48893, 48894, 48895, 48959, 48991,
  49007, 49015, 49019, 49021, 49022, 49023, 49055, 49071, 49079, 49083, 49085, 49086, 49087, 49103, 49111, 49115,
  49117, 49118, 49119, 49127, 49131, 49133, 49134, 49135, 49139, 49141, 49142, 49143, 49145, 49146, 49147, 49148,
  49149, 49150, 49151, 51199, 52223, 52735, 52991, 53119, 53183, 53215, 53231, 53239, 53243, 53245, 53246, 53247,
  54271, 54783, 55039, 55167, 55231, 55263, 55279, 55287, 55291, 55293, 55294, 55295, 55807, 56063, 56191, 56255
]
def low20Masks : List ℕ := [
  28671, 30719, 31743, 32255, 32511, 32751, 32765, 32767, 40959, 45055, 47103, 48639, 48895, 49119, 49151, 63487,
  64511, 65023, 65279, 65519, 65533
]

theorem cube20Masks_len : cube20Masks.length = 256 := by decide
theorem cube20Masks_sorted : isSortedFrom 0 cube20Masks = true := by decide
theorem cube20Masks_lt : cube20Masks.all (fun m => decide (m < 2 ^ 16)) = true := by decide
theorem cube20Masks_wt : cube20Masks.all (fun m => decide (12 < natPopcount 16 m)) = true := by decide

theorem mul20Masks_len : mul20Masks.length = 256 := by decide
theorem mul20Masks_sorted : isSortedFrom 0 mul20Masks = true := by decide
theorem mul20Masks_lt : mul20Masks.all (fun m => decide (m < 2 ^ 16)) = true := by decide
theorem mul20Masks_wt : mul20Masks.all (fun m => decide (12 < natPopcount 16 m)) = true := by decide

theorem low20Masks_sorted : isSortedFrom 0 low20Masks = true := by decide
theorem low20Masks_lt : low20Masks.all (fun m => decide (m < 2 ^ 16)) = true := by decide
theorem low20Masks_wt : low20Masks.all (fun m => decide (12 < natPopcount 16 m)) = true := by decide

/-- Generic 4-table XOR of extracted sorted `W`-bit slots (abstract `M₀..M₃`, zero reduction). -/
def xor4Extract (W M0 M1 M2 M3 : ℕ) (masks : List ℕ) : List ℕ :=
  xorLists (xorLists (extractSortedSlots W M0 0 masks) (extractSortedSlots W M1 0 masks))
           (xorLists (extractSortedSlots W M2 0 masks) (extractSortedSlots W M3 0 masks))

theorem xor4Extract_length (W M0 M1 M2 M3 : ℕ) (masks : List ℕ) :
    (xor4Extract W M0 M1 M2 M3 masks).length = masks.length := by
  unfold xor4Extract
  rw [xorLists_length _ _ (by rw [xorLists_length, xorLists_length] <;> simp [extractSortedSlots_length]),
      xorLists_length _ _ (by simp [extractSortedSlots_length]), extractSortedSlots_length]

theorem xor4Extract_getElem_testBit (W : ℕ) (f : ℕ → ℕ) (baseOff M0 M1 M2 M3 : ℕ)
    (h0 : IsMobiusPacked W 16 (fun u => f (baseOff + u)) M0)
    (h1 : IsMobiusPacked W 16 (fun u => f (baseOff + 65536 + u)) M1)
    (h2 : IsMobiusPacked W 16 (fun u => f (baseOff + 131072 + u)) M2)
    (h3 : IsMobiusPacked W 16 (fun u => f (baseOff + 196608 + u)) M3)
    (masks : List ℕ) (hsorted : isSortedFrom 0 masks = true)
    (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true)
    (i : ℕ) (hi : i < masks.length) (b : ℕ) (hb : b < W) :
    boolToZ2 (((xor4Extract W M0 M1 M2 M3 masks)[i]'(by rw [xor4Extract_length]; exact hi)).testBit b) =
      ∑ t : Fin 4,
        anfCoeffAt (maskToFinset 16 masks[i])
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (f (baseOff + t.val * 65536 + decodeNat y16)).testBit b) := by
  have hmi : masks[i] < 2 ^ 16 := list_all_getElem_decide_sc hlt i hi
  have hsl : ∀ (M off : ℕ), IsMobiusPacked W 16 (fun u => f (off + u)) M →
      boolToZ2 (((extractSortedSlots W M 0 masks)[i]'(by rw [extractSortedSlots_length]; exact hi)).testBit b) =
        anfCoeffAt (maskToFinset 16 masks[i])
          (boolFunToZ2 fun y16 : Fin 16 → Bool => (f (off + decodeNat y16)).testBit b) := fun M off hM => by
    rw [extractSortedSlots_getElem W M 0 masks i hi hsorted,
      and_low_mask_testBit _ W b hb, Nat.testBit_shiftRight, Nat.sub_zero]
    exact isMobiusPacked_eq_anfCoeffAt hM masks[i] b hmi hb
  have hget : (xor4Extract W M0 M1 M2 M3 masks)[i]'(by rw [xor4Extract_length]; exact hi) =
      (((extractSortedSlots W M0 0 masks)[i]'(by rw [extractSortedSlots_length]; exact hi)) ^^^
       ((extractSortedSlots W M1 0 masks)[i]'(by rw [extractSortedSlots_length]; exact hi))) ^^^
      (((extractSortedSlots W M2 0 masks)[i]'(by rw [extractSortedSlots_length]; exact hi)) ^^^
       ((extractSortedSlots W M3 0 masks)[i]'(by rw [extractSortedSlots_length]; exact hi))) := by
    have ha := xorLists_getElem
      (xorLists (extractSortedSlots W M0 0 masks) (extractSortedSlots W M1 0 masks))
      (xorLists (extractSortedSlots W M2 0 masks) (extractSortedSlots W M3 0 masks))
      (by rw [xorLists_length, xorLists_length] <;> simp [extractSortedSlots_length]) i
      (by rw [xorLists_length _ _ (by simp [extractSortedSlots_length]), extractSortedSlots_length]; exact hi)
    have hb1 := xorLists_getElem (extractSortedSlots W M0 0 masks) (extractSortedSlots W M1 0 masks)
      (by simp [extractSortedSlots_length]) i (by rw [extractSortedSlots_length]; exact hi)
    have hb2 := xorLists_getElem (extractSortedSlots W M2 0 masks) (extractSortedSlots W M3 0 masks)
      (by simp [extractSortedSlots_length]) i (by rw [extractSortedSlots_length]; exact hi)
    exact ha.trans (by rw [hb1, hb2])
  rw [hget]
  simp only [Nat.testBit_xor, boolToZ2_xor_sc,
    hsl M0 baseOff h0, hsl M1 (baseOff + 65536) h1,
    hsl M2 (baseOff + 131072) h2, hsl M3 (baseOff + 196608) h3,
    Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    zero_mul, add_zero, one_mul]
  ring

/-- Generic 8-table XOR of extracted sorted `W`-bit slots. -/
def xor8Extract (W M0 M1 M2 M3 M4 M5 M6 M7 : ℕ) (masks : List ℕ) : List ℕ :=
  xorLists (xor4Extract W M0 M1 M2 M3 masks) (xor4Extract W M4 M5 M6 M7 masks)

theorem xor8Extract_length (W M0 M1 M2 M3 M4 M5 M6 M7 : ℕ) (masks : List ℕ) :
    (xor8Extract W M0 M1 M2 M3 M4 M5 M6 M7 masks).length = masks.length := by
  unfold xor8Extract
  rw [xorLists_length _ _ (by rw [xor4Extract_length, xor4Extract_length]), xor4Extract_length]

theorem xor8Extract_getElem_testBit (W : ℕ) (f : ℕ → ℕ) (baseOff M0 M1 M2 M3 M4 M5 M6 M7 : ℕ)
    (h0 : IsMobiusPacked W 16 (fun u => f (baseOff + u)) M0)
    (h1 : IsMobiusPacked W 16 (fun u => f (baseOff + 65536 + u)) M1)
    (h2 : IsMobiusPacked W 16 (fun u => f (baseOff + 131072 + u)) M2)
    (h3 : IsMobiusPacked W 16 (fun u => f (baseOff + 196608 + u)) M3)
    (h4 : IsMobiusPacked W 16 (fun u => f (baseOff + 262144 + u)) M4)
    (h5 : IsMobiusPacked W 16 (fun u => f (baseOff + 327680 + u)) M5)
    (h6 : IsMobiusPacked W 16 (fun u => f (baseOff + 393216 + u)) M6)
    (h7 : IsMobiusPacked W 16 (fun u => f (baseOff + 458752 + u)) M7)
    (masks : List ℕ) (hsorted : isSortedFrom 0 masks = true)
    (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true)
    (i : ℕ) (hi : i < masks.length) (b : ℕ) (hb : b < W) :
    boolToZ2 (((xor8Extract W M0 M1 M2 M3 M4 M5 M6 M7 masks)[i]'(by rw [xor8Extract_length]; exact hi)).testBit b) =
      ∑ t : Fin 8,
        anfCoeffAt (maskToFinset 16 masks[i])
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (f (baseOff + t.val * 65536 + decodeNat y16)).testBit b) := by
  have hget := xorLists_getElem (xor4Extract W M0 M1 M2 M3 masks) (xor4Extract W M4 M5 M6 M7 masks)
    (by rw [xor4Extract_length, xor4Extract_length]) i (by rw [xor4Extract_length]; exact hi)
  change boolToZ2 (((xorLists (xor4Extract W M0 M1 M2 M3 masks) (xor4Extract W M4 M5 M6 M7 masks))[i]'(by
    rw [xorLists_length _ _ (by rw [xor4Extract_length, xor4Extract_length]), xor4Extract_length]; exact hi)).testBit b) = _
  rw [hget, Nat.testBit_xor, boolToZ2_xor_sc,
    xor4Extract_getElem_testBit W f baseOff M0 M1 M2 M3 h0 h1 h2 h3 masks hsorted hlt i hi b hb,
    xor4Extract_getElem_testBit W f (baseOff + 262144) M4 M5 M6 M7
      h4 (by simpa [Nat.add_assoc] using h5) (by simpa [Nat.add_assoc] using h6)
      (by simpa [Nat.add_assoc] using h7) masks hsorted hlt i hi b hb]
  let g : ℕ → ZMod 2 := fun k =>
    anfCoeffAt (maskToFinset 16 masks[i])
      (boolFunToZ2 fun y16 : Fin 16 → Bool =>
        (f (baseOff + k * 65536 + decodeNat y16)).testBit b)
  have h2 : (∑ t : Fin 4,
      anfCoeffAt (maskToFinset 16 masks[i])
        (boolFunToZ2 fun y16 : Fin 16 → Bool =>
          (f (baseOff + 262144 + t.val * 65536 + decodeNat y16)).testBit b)) =
      ∑ t : Fin 4, g (t.val + 4) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    apply congrArg (anfCoeffAt (maskToFinset 16 masks[i]))
    funext y16; unfold boolFunToZ2; dsimp only
    apply congrArg boolToZ2
    apply congrArg (fun x : ℕ => x.testBit b)
    apply congrArg f
    omega
  rw [h2]
  change (∑ t : Fin 4, g t.val) + (∑ t : Fin 4, g (t.val + 4)) = ∑ t : Fin 8, g t.val
  simp only [Fin.sum_univ_four, Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, show (3 : Fin 8).val = 3 from rfl,
    show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
    show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl]
  ring

/-- Generic 4-table XOR of `xorSortedSlots 60`. -/
def xor4LowSum (M0 M1 M2 M3 : ℕ) (masks : List ℕ) : ℕ :=
  (xorSortedSlots 60 M0 0 masks 0 ^^^ xorSortedSlots 60 M1 0 masks 0) ^^^
  (xorSortedSlots 60 M2 0 masks 0 ^^^ xorSortedSlots 60 M3 0 masks 0)

theorem xor4LowSum_testBit (f : ℕ → ℕ) (baseOff M0 M1 M2 M3 : ℕ)
    (h0 : IsMobiusPacked 60 16 (fun u => f (baseOff + u)) M0)
    (h1 : IsMobiusPacked 60 16 (fun u => f (baseOff + 65536 + u)) M1)
    (h2 : IsMobiusPacked 60 16 (fun u => f (baseOff + 131072 + u)) M2)
    (h3 : IsMobiusPacked 60 16 (fun u => f (baseOff + 196608 + u)) M3)
    (masks : List ℕ) (hsorted : isSortedFrom 0 masks = true)
    (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true) (b : ℕ) (hb : b < 60) :
    boolToZ2 ((xor4LowSum M0 M1 M2 M3 masks).testBit b) =
      ∑ t : Fin 4, ∑ i : Fin masks.length,
        anfCoeffAt (maskToFinset 16 masks[i.val])
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (f (baseOff + t.val * 65536 + decodeNat y16)).testBit b) := by
  have hsl : ∀ (M off : ℕ), IsMobiusPacked 60 16 (fun u => f (off + u)) M →
      boolToZ2 ((xorSortedSlots 60 M 0 masks 0).testBit b) =
      ∑ i : Fin masks.length,
        anfCoeffAt (maskToFinset 16 masks[i.val])
          (boolFunToZ2 fun y16 : Fin 16 → Bool => (f (off + decodeNat y16)).testBit b) := fun M off hM => by
    rw [xorSortedSlots_testBit 60 b hb M 0 masks 0 hsorted, Nat.zero_testBit]
    have hz : boolToZ2 false = 0 := rfl
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.sub_zero]
    exact isMobiusPacked_eq_anfCoeffAt hM masks[i.val] b (list_all_getElem_decide_sc hlt i.val i.isLt) hb
  unfold xor4LowSum
  simp only [Nat.testBit_xor, boolToZ2_xor_sc,
    hsl M0 baseOff h0, hsl M1 (baseOff + 65536) h1,
    hsl M2 (baseOff + 131072) h2, hsl M3 (baseOff + 196608) h3,
    Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    zero_mul, add_zero, one_mul]
  ring

/-- Helper: XOR of 4 `k = 16` extracted slot lists for `cube7` slices `[4*s .. 4*s+3]`. -/
def xor4Cube256Slices (baseOff : ℕ) (masks : List ℕ) : List ℕ :=
  xor4Extract 256
    (mobiusCubeP_4 256 Secp256k1.p 14 (cubePNat Secp256k1.p 7 baseOff)
      (cubePD1 Secp256k1.p baseOff) (cubePD2 Secp256k1.p baseOff)).m
    (mobiusCubeP_4 256 Secp256k1.p 14 (cubePNat Secp256k1.p 7 (baseOff + 65536))
      (cubePD1 Secp256k1.p (baseOff + 65536)) (cubePD2 Secp256k1.p (baseOff + 65536))).m
    (mobiusCubeP_4 256 Secp256k1.p 14 (cubePNat Secp256k1.p 7 (baseOff + 131072))
      (cubePD1 Secp256k1.p (baseOff + 131072)) (cubePD2 Secp256k1.p (baseOff + 131072))).m
    (mobiusCubeP_4 256 Secp256k1.p 14 (cubePNat Secp256k1.p 7 (baseOff + 196608))
      (cubePD1 Secp256k1.p (baseOff + 196608)) (cubePD2 Secp256k1.p (baseOff + 196608))).m
    masks

theorem xor4Cube256Slices_length (baseOff : ℕ) (masks : List ℕ) :
    (xor4Cube256Slices baseOff masks).length = masks.length :=
  xor4Extract_length _ _ _ _ _ _

theorem xor4Cube256Slices_getElem_testBit (baseOff : ℕ) (masks : List ℕ)
    (hsorted : isSortedFrom 0 masks = true) (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true)
    (i : ℕ) (hi : i < masks.length) (b : ℕ) (hb : b < 256) :
    boolToZ2 (((xor4Cube256Slices baseOff masks)[i]'(by rw [xor4Cube256Slices_length]; exact hi)).testBit b) =
      ∑ t : Fin 4,
        anfCoeffAt (maskToFinset 16 masks[i])
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (cubePNat Secp256k1.p 7 (baseOff + t.val * 65536 + decodeNat y16)).testBit b) :=
  xor4Extract_getElem_testBit 256 (cubePNat Secp256k1.p 7) baseOff _ _ _ _
    (mobiusCubeP_4_sound 256 Secp256k1.p 7 (by decide) (by decide) 14 baseOff).1
    (mobiusCubeP_4_sound 256 Secp256k1.p 7 (by decide) (by decide) 14 (baseOff + 65536)).1
    (mobiusCubeP_4_sound 256 Secp256k1.p 7 (by decide) (by decide) 14 (baseOff + 131072)).1
    (mobiusCubeP_4_sound 256 Secp256k1.p 7 (by decide) (by decide) 14 (baseOff + 196608)).1
    masks hsorted hlt i hi b hb

/-- Helper: XOR of 4 `k = 16` `lowCube60` sums for slices `[4*s .. 4*s+3]`. -/
def xor4Low60Slices (baseOff : ℕ) (masks : List ℕ) : ℕ :=
  xor4LowSum
    (mobiusLowCube60_4 14 (lowCube60Nat baseOff) (lowCube60D1 baseOff) (lowCube60D2 baseOff)).m
    (mobiusLowCube60_4 14 (lowCube60Nat (baseOff + 65536)) (lowCube60D1 (baseOff + 65536))
      (lowCube60D2 (baseOff + 65536))).m
    (mobiusLowCube60_4 14 (lowCube60Nat (baseOff + 131072)) (lowCube60D1 (baseOff + 131072))
      (lowCube60D2 (baseOff + 131072))).m
    (mobiusLowCube60_4 14 (lowCube60Nat (baseOff + 196608)) (lowCube60D1 (baseOff + 196608))
      (lowCube60D2 (baseOff + 196608))).m
    masks

theorem xor4Low60Slices_testBit (baseOff : ℕ) (hbound : baseOff + 262144 ≤ 2 ^ 20)
    (masks : List ℕ) (hsorted : isSortedFrom 0 masks = true)
    (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true) (b : ℕ) (hb : b < 60) :
    boolToZ2 ((xor4Low60Slices baseOff masks).testBit b) =
      ∑ t : Fin 4, ∑ i : Fin masks.length,
        anfCoeffAt (maskToFinset 16 masks[i.val])
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (lowCube60Nat (baseOff + t.val * 65536 + decodeNat y16)).testBit b) :=
  xor4LowSum_testBit lowCube60Nat baseOff _ _ _ _
    (mobiusLowCube60_4_sound 14 baseOff (by omega)).1
    (mobiusLowCube60_4_sound 14 (baseOff + 65536) (by omega)).1
    (mobiusLowCube60_4_sound 14 (baseOff + 131072) (by omega)).1
    (mobiusLowCube60_4_sound 14 (baseOff + 196608) (by omega)).1
    masks hsorted hlt b hb

/-- Helper: XOR of 8 `k = 16` extracted slot lists for `mulGx` slices `[8*s .. 8*s+7]`. -/
def xor8Mul256Slices (baseOff : ℕ) (masks : List ℕ) : List ℕ :=
  xor8Extract 256
    (mobiusMulP_4 256 Secp256k1.p Secp256k1.Gx 14 (mulPNat Secp256k1.p Secp256k1.Gx baseOff)).m
    (mobiusMulP_4 256 Secp256k1.p Secp256k1.Gx 14 (mulPNat Secp256k1.p Secp256k1.Gx (baseOff + 65536))).m
    (mobiusMulP_4 256 Secp256k1.p Secp256k1.Gx 14 (mulPNat Secp256k1.p Secp256k1.Gx (baseOff + 131072))).m
    (mobiusMulP_4 256 Secp256k1.p Secp256k1.Gx 14 (mulPNat Secp256k1.p Secp256k1.Gx (baseOff + 196608))).m
    (mobiusMulP_4 256 Secp256k1.p Secp256k1.Gx 14 (mulPNat Secp256k1.p Secp256k1.Gx (baseOff + 262144))).m
    (mobiusMulP_4 256 Secp256k1.p Secp256k1.Gx 14 (mulPNat Secp256k1.p Secp256k1.Gx (baseOff + 327680))).m
    (mobiusMulP_4 256 Secp256k1.p Secp256k1.Gx 14 (mulPNat Secp256k1.p Secp256k1.Gx (baseOff + 393216))).m
    (mobiusMulP_4 256 Secp256k1.p Secp256k1.Gx 14 (mulPNat Secp256k1.p Secp256k1.Gx (baseOff + 458752))).m
    masks

theorem xor8Mul256Slices_length (baseOff : ℕ) (masks : List ℕ) :
    (xor8Mul256Slices baseOff masks).length = masks.length :=
  xor8Extract_length _ _ _ _ _ _ _ _ _ _

theorem xor8Mul256Slices_getElem_testBit (baseOff : ℕ) (masks : List ℕ)
    (hsorted : isSortedFrom 0 masks = true) (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true)
    (i : ℕ) (hi : i < masks.length) (b : ℕ) (hb : b < 256) :
    boolToZ2 (((xor8Mul256Slices baseOff masks)[i]'(by rw [xor8Mul256Slices_length]; exact hi)).testBit b) =
      ∑ t : Fin 8,
        anfCoeffAt (maskToFinset 16 masks[i])
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (mulPNat Secp256k1.p Secp256k1.Gx (baseOff + t.val * 65536 + decodeNat y16)).testBit b) :=
  xor8Extract_getElem_testBit 256 (mulPNat Secp256k1.p Secp256k1.Gx) baseOff _ _ _ _ _ _ _ _
    (mobiusMulP_4_sound 256 Secp256k1.p Secp256k1.Gx (by decide) (by decide) 14 baseOff).1
    (mobiusMulP_4_sound 256 Secp256k1.p Secp256k1.Gx (by decide) (by decide) 14 (baseOff + 65536)).1
    (mobiusMulP_4_sound 256 Secp256k1.p Secp256k1.Gx (by decide) (by decide) 14 (baseOff + 131072)).1
    (mobiusMulP_4_sound 256 Secp256k1.p Secp256k1.Gx (by decide) (by decide) 14 (baseOff + 196608)).1
    (mobiusMulP_4_sound 256 Secp256k1.p Secp256k1.Gx (by decide) (by decide) 14 (baseOff + 262144)).1
    (mobiusMulP_4_sound 256 Secp256k1.p Secp256k1.Gx (by decide) (by decide) 14 (baseOff + 327680)).1
    (mobiusMulP_4_sound 256 Secp256k1.p Secp256k1.Gx (by decide) (by decide) 14 (baseOff + 393216)).1
    (mobiusMulP_4_sound 256 Secp256k1.p Secp256k1.Gx (by decide) (by decide) 14 (baseOff + 458752)).1
    masks hsorted hlt i hi b hb

/-- Generic 2-table XOR of extracted sorted `W`-bit slots. -/
def xor2Extract (W M0 M1 : ℕ) (masks : List ℕ) : List ℕ :=
  xorLists (extractSortedSlots W M0 0 masks) (extractSortedSlots W M1 0 masks)

theorem xor2Extract_length (W M0 M1 : ℕ) (masks : List ℕ) :
    (xor2Extract W M0 M1 masks).length = masks.length := by
  unfold xor2Extract
  rw [xorLists_length _ _ (by simp [extractSortedSlots_length]), extractSortedSlots_length]

theorem xor2Extract_getElem_testBit (W : ℕ) (f : ℕ → ℕ) (baseOff M0 M1 : ℕ)
    (h0 : IsMobiusPacked W 16 (fun u => f (baseOff + u)) M0)
    (h1 : IsMobiusPacked W 16 (fun u => f (baseOff + 65536 + u)) M1)
    (masks : List ℕ) (hsorted : isSortedFrom 0 masks = true)
    (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true)
    (i : ℕ) (hi : i < masks.length) (b : ℕ) (hb : b < W) :
    boolToZ2 (((xor2Extract W M0 M1 masks)[i]'(by rw [xor2Extract_length]; exact hi)).testBit b) =
      ∑ t : Fin 2,
        anfCoeffAt (maskToFinset 16 masks[i])
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (f (baseOff + t.val * 65536 + decodeNat y16)).testBit b) := by
  have hmi : masks[i] < 2 ^ 16 := list_all_getElem_decide_sc hlt i hi
  have hsl : ∀ (M off : ℕ), IsMobiusPacked W 16 (fun u => f (off + u)) M →
      boolToZ2 (((extractSortedSlots W M 0 masks)[i]'(by rw [extractSortedSlots_length]; exact hi)).testBit b) =
        anfCoeffAt (maskToFinset 16 masks[i])
          (boolFunToZ2 fun y16 : Fin 16 → Bool => (f (off + decodeNat y16)).testBit b) := fun M off hM => by
    rw [extractSortedSlots_getElem W M 0 masks i hi hsorted,
      and_low_mask_testBit _ W b hb, Nat.testBit_shiftRight, Nat.sub_zero]
    exact isMobiusPacked_eq_anfCoeffAt hM masks[i] b hmi hb
  have hget := xorLists_getElem (extractSortedSlots W M0 0 masks) (extractSortedSlots W M1 0 masks)
    (by simp [extractSortedSlots_length]) i (by rw [extractSortedSlots_length]; exact hi)
  change boolToZ2 (((xorLists (extractSortedSlots W M0 0 masks) (extractSortedSlots W M1 0 masks))[i]'(by
    rw [xorLists_length _ _ (by simp [extractSortedSlots_length]), extractSortedSlots_length]; exact hi)).testBit b) = _
  rw [hget, Nat.testBit_xor, boolToZ2_xor_sc,
    hsl M0 baseOff h0, hsl M1 (baseOff + 65536) h1,
    Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_mul, add_zero, one_mul]

/-- Generic 2-table XOR of `xorSortedSlots 60`. -/
def xor2LowSum (M0 M1 : ℕ) (masks : List ℕ) : ℕ :=
  xorSortedSlots 60 M0 0 masks 0 ^^^ xorSortedSlots 60 M1 0 masks 0

theorem xor2LowSum_testBit (f : ℕ → ℕ) (baseOff M0 M1 : ℕ)
    (h0 : IsMobiusPacked 60 16 (fun u => f (baseOff + u)) M0)
    (h1 : IsMobiusPacked 60 16 (fun u => f (baseOff + 65536 + u)) M1)
    (masks : List ℕ) (hsorted : isSortedFrom 0 masks = true)
    (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true) (b : ℕ) (hb : b < 60) :
    boolToZ2 ((xor2LowSum M0 M1 masks).testBit b) =
      ∑ t : Fin 2, ∑ i : Fin masks.length,
        anfCoeffAt (maskToFinset 16 masks[i.val])
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (f (baseOff + t.val * 65536 + decodeNat y16)).testBit b) := by
  have hsl : ∀ (M off : ℕ), IsMobiusPacked 60 16 (fun u => f (off + u)) M →
      boolToZ2 ((xorSortedSlots 60 M 0 masks 0).testBit b) =
      ∑ i : Fin masks.length,
        anfCoeffAt (maskToFinset 16 masks[i.val])
          (boolFunToZ2 fun y16 : Fin 16 → Bool => (f (off + decodeNat y16)).testBit b) := fun M off hM => by
    rw [xorSortedSlots_testBit 60 b hb M 0 masks 0 hsorted, Nat.zero_testBit]
    have hz : boolToZ2 false = 0 := rfl
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.sub_zero]
    exact isMobiusPacked_eq_anfCoeffAt hM masks[i.val] b (list_all_getElem_decide_sc hlt i.val i.isLt) hb
  unfold xor2LowSum
  rw [Nat.testBit_xor, boolToZ2_xor_sc,
    hsl M0 baseOff h0, hsl M1 (baseOff + 65536) h1,
    Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_mul, add_zero, one_mul]

/-- Fast 2-slice `cube7` extractor (`~13s` solo on `mac`). -/
def xor2Cube256Slices (baseOff : ℕ) (masks : List ℕ) : List ℕ :=
  xor2Extract 256
    (mobiusCubeP_4 256 Secp256k1.p 14 (cubePNat Secp256k1.p 7 baseOff)
      (cubePD1 Secp256k1.p baseOff) (cubePD2 Secp256k1.p baseOff)).m
    (mobiusCubeP_4 256 Secp256k1.p 14 (cubePNat Secp256k1.p 7 (baseOff + 65536))
      (cubePD1 Secp256k1.p (baseOff + 65536)) (cubePD2 Secp256k1.p (baseOff + 65536))).m
    masks

theorem xor2Cube256Slices_length (baseOff : ℕ) (masks : List ℕ) :
    (xor2Cube256Slices baseOff masks).length = masks.length :=
  xor2Extract_length _ _ _ _

theorem xor2Cube256Slices_getElem_testBit (baseOff : ℕ) (masks : List ℕ)
    (hsorted : isSortedFrom 0 masks = true) (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true)
    (i : ℕ) (hi : i < masks.length) (b : ℕ) (hb : b < 256) :
    boolToZ2 (((xor2Cube256Slices baseOff masks)[i]'(by rw [xor2Cube256Slices_length]; exact hi)).testBit b) =
      ∑ t : Fin 2,
        anfCoeffAt (maskToFinset 16 masks[i])
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (cubePNat Secp256k1.p 7 (baseOff + t.val * 65536 + decodeNat y16)).testBit b) :=
  xor2Extract_getElem_testBit 256 (cubePNat Secp256k1.p 7) baseOff _ _
    (mobiusCubeP_4_sound 256 Secp256k1.p 7 (by decide) (by decide) 14 baseOff).1
    (mobiusCubeP_4_sound 256 Secp256k1.p 7 (by decide) (by decide) 14 (baseOff + 65536)).1
    masks hsorted hlt i hi b hb

/-- Fast 2-slice `lowCube60` XOR sum (`~5s` solo on `mac`). -/
def xor2Low60Slices (baseOff : ℕ) (masks : List ℕ) : ℕ :=
  xor2LowSum
    (mobiusLowCube60_4 14 (lowCube60Nat baseOff) (lowCube60D1 baseOff) (lowCube60D2 baseOff)).m
    (mobiusLowCube60_4 14 (lowCube60Nat (baseOff + 65536)) (lowCube60D1 (baseOff + 65536))
      (lowCube60D2 (baseOff + 65536))).m
    masks

theorem xor2Low60Slices_testBit (baseOff : ℕ) (hbound : baseOff + 131072 ≤ 2 ^ 20)
    (masks : List ℕ) (hsorted : isSortedFrom 0 masks = true)
    (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true) (b : ℕ) (hb : b < 60) :
    boolToZ2 ((xor2Low60Slices baseOff masks).testBit b) =
      ∑ t : Fin 2, ∑ i : Fin masks.length,
        anfCoeffAt (maskToFinset 16 masks[i.val])
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (lowCube60Nat (baseOff + t.val * 65536 + decodeNat y16)).testBit b) :=
  xor2LowSum_testBit lowCube60Nat baseOff _ _
    (mobiusLowCube60_4_sound 14 baseOff (by omega)).1
    (mobiusLowCube60_4_sound 14 (baseOff + 65536) (by omega)).1
    masks hsorted hlt b hb

/-- Fast 4-slice `mulGx` extractor (`~14s` solo on `mac`). -/
def xor4Mul256Slices (baseOff : ℕ) (masks : List ℕ) : List ℕ :=
  xor4Extract 256
    (mobiusMulP_4 256 Secp256k1.p Secp256k1.Gx 14 (mulPNat Secp256k1.p Secp256k1.Gx baseOff)).m
    (mobiusMulP_4 256 Secp256k1.p Secp256k1.Gx 14 (mulPNat Secp256k1.p Secp256k1.Gx (baseOff + 65536))).m
    (mobiusMulP_4 256 Secp256k1.p Secp256k1.Gx 14 (mulPNat Secp256k1.p Secp256k1.Gx (baseOff + 131072))).m
    (mobiusMulP_4 256 Secp256k1.p Secp256k1.Gx 14 (mulPNat Secp256k1.p Secp256k1.Gx (baseOff + 196608))).m
    masks

theorem xor4Mul256Slices_length (baseOff : ℕ) (masks : List ℕ) :
    (xor4Mul256Slices baseOff masks).length = masks.length :=
  xor4Extract_length _ _ _ _ _ _

theorem xor4Mul256Slices_getElem_testBit (baseOff : ℕ) (masks : List ℕ)
    (hsorted : isSortedFrom 0 masks = true) (hlt : masks.all (fun m => decide (m < 2 ^ 16)) = true)
    (i : ℕ) (hi : i < masks.length) (b : ℕ) (hb : b < 256) :
    boolToZ2 (((xor4Mul256Slices baseOff masks)[i]'(by rw [xor4Mul256Slices_length]; exact hi)).testBit b) =
      ∑ t : Fin 4,
        anfCoeffAt (maskToFinset 16 masks[i])
          (boolFunToZ2 fun y16 : Fin 16 → Bool =>
            (mulPNat Secp256k1.p Secp256k1.Gx (baseOff + t.val * 65536 + decodeNat y16)).testBit b) :=
  xor4Extract_getElem_testBit 256 (mulPNat Secp256k1.p Secp256k1.Gx) baseOff _ _ _ _
    (mobiusMulP_4_sound 256 Secp256k1.p Secp256k1.Gx (by decide) (by decide) 14 baseOff).1
    (mobiusMulP_4_sound 256 Secp256k1.p Secp256k1.Gx (by decide) (by decide) 14 (baseOff + 65536)).1
    (mobiusMulP_4_sound 256 Secp256k1.p Secp256k1.Gx (by decide) (by decide) 14 (baseOff + 131072)).1
    (mobiusMulP_4_sound 256 Secp256k1.p Secp256k1.Gx (by decide) (by decide) 14 (baseOff + 196608)).1
    masks hsorted hlt i hi b hb

end RhoFloor.SecpMC257ShardCore
