module

public import RhoFloor.Low16Cert
public import RhoFloor.Low18Cert1
public import RhoFloor.Low18Cert2
public import RhoFloor.Low18Cert3
public import RhoFloor.CurveCheckPush6
public import RhoFloor.ConcreteCircuitPush8
public import RhoFloor.TC0FunnelFloor
import all RhoFloor.CurveCheckPush6
import all RhoFloor.ConcreteCircuitPush8

/-!
# Concrete 256-Bit Bitcoin `secp256k1` Silicon Push #9 (Wave 20 Moonshot Lane 2A)

Unconditional concrete single-key Bitcoin `secp256k1` circuit lower-bound breakthroughs across
**both** 256-bit curve-membership (`isValidSecpXBool`) and exact 256-bit ECDLP
(`SolvesSecpExactB2` / `SolvesSecpExact`), reusing cached `.olean` certificates (`Low16Cert`,
`Low18Cert1..3`, `Push8Cert`) with zero new 256-bit EC witness tables:

1. **Part 1 — `isValidSecpXBool` via `Low18` (`[0, 262143]`) + Unified `(3, 2; 6)` Weighted Gate Elimination:**
   * `secp256k1_isValidSecpX_anfDegree_ge_18`, `secp256k1_isValidSecpX_exactRealDeg_ge_18`,
     `secp256k1_isValidSecpX_b2_nonlinear_ge_17` (`+1` past `NearP16Cert`'s `17 / 17 / 16`!)
   * `b2_weighted32_ge_of_hasAllQ23DownTo` — general `(3, 2; 6)` weighted full-`B_2` gate elimination
     (`6 * (n - r) + 2 * r ≤ 3 * C.linearGateCount + 2 * C.nonlinearGateCount`) on any `HasAllQ23DownTo r`
   * `secp256k1_isValidSecpX_b2_size_ge_272` (`+4` full-`B_2` gates past `CurveCheckPush6`'s `268`!)
   * `secp256k1_isValidSecpX_u2_binaryGateCount_ge_280` & `secp256k1_isValidSecpX_u2_size_ge_288`
     (`+5` raw-`U_2` gates past `CurveCheckPush6`'s `275 / 283`!)
   * `secp256k1_isValidSecpX_b2_full_profile_v4` (`272 ≤ C.size ∧ 8 ≤ C.depth ∧ 17 ≤ C.nonlinearGateCount`)

2. **Part 2 — Exact 256-Bit `secp256k1` ECDLP Raw `U_2` & `TC0FunnelFloor` Upgrade (`785` Binary / `786` Total):**
   * `secp256k1_exact_b2_sym_allAnd_size_ge_785`, `secp256k1_exact_b2_noLinear_size_ge_785`,
     `secp256k1_exact_u2_binaryGateCount_ge_785`, `secp256k1_exact_u2_size_ge_786` (`+2` past Push #8!)
   * `secp256k1_exact_b2_xor_budget_tradeoff_v2` (`785 ≤ N + 3L ∧ 785 ≤ size + 2L ∧ 518 ≤ size`)

3. **Part 3 — Exact 256-Bit `secp256k1` ECDLP Full-`B_2` Breakthrough (`518 ≤ C.size`, `2n + 6`):**
   * `secp256k1_exact_b2_sym_size_ge_518` & `secp256k1_exact_b2_size_ge_518` (`+2` past Push #8's `516`!)
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.ConcreteCircuitPush9

open scoped BigOperators
open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.AC0Floor
open RhoFloor.PTFSensitivityFloor
open RhoFloor.MAJ3SpectralPush
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.ConcreteCircuitPush3
open RhoFloor.ConcreteCircuitPush4
open RhoFloor.ConcreteCircuitPush5
open RhoFloor.ConcreteCircuitPush6
open RhoFloor.ConcreteCircuitPush7
open RhoFloor.Low16Cert
open RhoFloor.Low18Cert1
open RhoFloor.Low18Cert2
open RhoFloor.Low18Cert3
open RhoFloor.CurveCheckPush6
open RhoFloor.ConcreteCircuitPush8
open RhoFloor.ConcreteCircuitPush8.P8Ctx
open RhoFloor.TC0FunnelFloor
open RhoFloor.DecisionTreeSpectralFloor

/-! ## Part 1: `Low18` Curve-Check Breakthroughs (`anfDegree ≥ 18`, `nonlinear ≥ 17`, `B_2 ≥ 272`, `U_2 ≥ 280 / 288`) -/

/-! ### 1A. Combining `Low16Cert + Low18Cert1..3` into `tt18LowVal` & Proving `ANF Degree ≥ 18` -/

/-- Exact `2^18 = 262,144`-bit truth table of `isValidSecpXBool` on `[0, 262143]`. -/
def tt18LowVal : ℕ :=
  tt16LowVal ||| (tt16Slice1Val <<< 65536) ||| (tt16Slice2Val <<< 131072) ||| (tt16Slice3Val <<< 196608)

private theorem tt16LowVal_hi : tt16LowVal >>> 65536 = 0 := by decide +kernel
private theorem tt16Slice1Val_hi : tt16Slice1Val >>> 65536 = 0 := by decide +kernel
private theorem tt16Slice2Val_hi : tt16Slice2Val >>> 65536 = 0 := by decide +kernel
private theorem tt16Slice3Val_hi : tt16Slice3Val >>> 65536 = 0 := by decide +kernel

private theorem testBit_eq_false_of_shr_eq_zero {n s k : ℕ} (h : n >>> s = 0) (hk : s ≤ k) :
    n.testBit k = false := by
  have h1 := congrArg (fun m => m.testBit (k - s)) h
  rw [Nat.testBit_shiftRight, Nat.zero_testBit, show s + (k - s) = k by omega] at h1
  exact h1

theorem tt18LowVal_testBit_eq (t : ℕ) (ht : t < 262144) :
    tt18LowVal.testBit t = isValidSecpXBool (encodeNat 256 t) := by
  unfold tt18LowVal
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases h1 : t < 65536
  · have hge1 : ¬ (65536 ≤ t) := by omega
    have hge2 : ¬ (131072 ≤ t) := by omega
    have hge3 : ¬ (196608 ≤ t) := by omega
    simp only [hge1, hge2, hge3, decide_false, Bool.false_and, Bool.or_false]
    exact tt16LowVal_testBit_eq t h1
  · by_cases h2 : t < 131072
    · have h0 := testBit_eq_false_of_shr_eq_zero tt16LowVal_hi (by omega : 65536 ≤ t)
      have hge1 : 65536 ≤ t := by omega
      have hge2 : ¬ (131072 ≤ t) := by omega
      have hge3 : ¬ (196608 ≤ t) := by omega
      simp only [h0, hge1, hge2, hge3, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.false_or, Bool.or_false]
      have h := tt16Slice1Val_testBit_eq (t - 65536) (by omega)
      rwa [show 65536 + (t - 65536) = t by omega] at h
    · by_cases h3 : t < 196608
      · have h0 := testBit_eq_false_of_shr_eq_zero tt16LowVal_hi (by omega : 65536 ≤ t)
        have hs1 := testBit_eq_false_of_shr_eq_zero tt16Slice1Val_hi (by omega : 65536 ≤ t - 65536)
        have hge1 : 65536 ≤ t := by omega
        have hge2 : 131072 ≤ t := by omega
        have hge3 : ¬ (196608 ≤ t) := by omega
        simp only [h0, hs1, hge1, hge2, hge3, decide_true, decide_false, Bool.true_and,
          Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false]
        have h := tt16Slice2Val_testBit_eq (t - 131072) (by omega)
        rwa [show 131072 + (t - 131072) = t by omega] at h
      · have h0 := testBit_eq_false_of_shr_eq_zero tt16LowVal_hi (by omega : 65536 ≤ t)
        have hs1 := testBit_eq_false_of_shr_eq_zero tt16Slice1Val_hi (by omega : 65536 ≤ t - 65536)
        have hs2 := testBit_eq_false_of_shr_eq_zero tt16Slice2Val_hi (by omega : 65536 ≤ t - 131072)
        have hge1 : 65536 ≤ t := by omega
        have hge2 : 131072 ≤ t := by omega
        have hge3 : 196608 ≤ t := by omega
        simp only [h0, hs1, hs2, hge1, hge2, hge3, decide_true, Bool.true_and,
          Bool.and_false, Bool.false_or]
        have h := tt16Slice3Val_testBit_eq (t - 196608) (by omega)
        rwa [show 196608 + (t - 196608) = t by omega] at h

theorem tt18LowVal_testBit_eq_nat (t : ℕ) (ht : t < 262144) :
    tt18LowVal.testBit t = isValidSecpXNat t := by
  rw [tt18LowVal_testBit_eq t ht]
  unfold isValidSecpXBool
  have hlt256 : t < 2 ^ 256 := lt_trans ht (by decide)
  rw [decodeNat_encodeNat 256 t hlt256]

/-- Fast `k`-step XOR fold computing parity of `2^k` consecutive bits in `k` GMP shifts. -/
private def xorFoldPow2 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => xorFoldPow2 k (x ^^^ (x >>> (2 ^ k)))

private theorem boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

private theorem xorFoldPow2_testBit_z2 :
    ∀ (k x j : ℕ),
      boolToZ2 ((xorFoldPow2 k x).testBit j) =
        ∑ t ∈ Finset.range (2 ^ k), boolToZ2 (x.testBit (j + t))
  | 0, x, j => by simp [xorFoldPow2]
  | k + 1, x, j => by
      rw [xorFoldPow2, xorFoldPow2_testBit_z2 k _ j]
      have hstep : ∀ t, boolToZ2 ((x ^^^ (x >>> 2 ^ k)).testBit (j + t)) =
          boolToZ2 (x.testBit (j + t)) + boolToZ2 (x.testBit (j + (2 ^ k + t))) := fun t => by
        rw [Nat.testBit_xor, Nat.testBit_shiftRight, boolToZ2_xor,
          show 2 ^ k + (j + t) = j + (2 ^ k + t) by omega]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ, mul_two],
        Finset.sum_range_add]

private theorem tt18LowVal_parity_true : (xorFoldPow2 18 tt18LowVal).testBit 0 = true := by
  decide +kernel

/-- The low `18`-bit function `x ↦ isValidSecpXNat (decodeNat x)` on `Fin 18 → Bool`. -/
def low18SecpFn (x : Fin 18 → Bool) : Bool :=
  isValidSecpXNat (decodeNat x)

private theorem low18_decodeNat_lt (x : Fin 18 → Bool) : decodeNat x < 262144 :=
  decodeNat_lt_p6 x

private theorem encodeNat_decodeNat_w {w : ℕ} (x : Fin w → Bool) :
    encodeNat w (decodeNat x) = x := by
  have hinj : Function.Injective (fun t : Fin (2 ^ w) => encodeNat w t.val) := by
    intro a b hab
    dsimp only at hab
    exact Fin.ext (by
      rw [← decodeNat_encodeNat w a.val a.isLt, ← decodeNat_encodeNat w b.val b.isLt, hab])
  have hbij : Function.Bijective (fun t : Fin (2 ^ w) => encodeNat w t.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  obtain ⟨t, ht⟩ := hbij.2 x
  rw [← ht, decodeNat_encodeNat w t.val t.isLt]

private theorem sum_range_262144_low18_eq_one :
    ∑ t ∈ Finset.range 262144, boolToZ2 (isValidSecpXNat t) = (1 : ZMod 2) := by
  have h1 := xorFoldPow2_testBit_z2 18 tt18LowVal 0
  rw [tt18LowVal_parity_true] at h1
  change (1 : ZMod 2) = ∑ t ∈ Finset.range 262144, boolToZ2 (tt18LowVal.testBit (0 + t)) at h1
  rw [h1]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Nat.zero_add, tt18LowVal_testBit_eq_nat t (Finset.mem_range.mp ht)]

/-- Top monomial coefficient of `low18SecpFn` is `1` (`popcount = 131,075`, odd!). -/
theorem secp256k1_low18_anfDegree_ge_18 : HasANFDegreeAtLeast low18SecpFn 18 := by
  refine ⟨fun _ => false, Finset.univ, by simp, ?_⟩
  rw [subcubeParity_zero_base]
  unfold f2MonomialCoeff
  have hcube : f2Cube (Finset.univ : Finset (Fin 18)) = Finset.univ := by
    ext x; simp [f2Cube]
  rw [hcube]
  have hbij : ∑ x : Fin 18 → Bool, boolToZ2 (low18SecpFn x) =
      ∑ t ∈ Finset.range 262144, boolToZ2 (isValidSecpXNat t) := by
    refine Finset.sum_bij (fun x _ => decodeNat x) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.mpr (low18_decodeNat_lt x)
    · intro x₁ _ x₂ _ hEq
      rw [← encodeNat_decodeNat_w x₁, ← encodeNat_decodeNat_w x₂, hEq]
    · intro t ht
      refine ⟨encodeNat 18 t, Finset.mem_univ _, decodeNat_encodeNat 18 t (Finset.mem_range.mp ht)⟩
    · intro x _; rfl
  rw [hbij, sum_range_262144_low18_eq_one]
  decide

/-- **`17 ≤ C.nonlinearGateCount` directly on `low18SecpFn`:** -/
theorem secp256k1_low18_b2_nonlinear_ge_17 (b : Bool) (C : B2Circuit 18 1)
    (hcomp : ∀ x : Fin 18 → Bool, C.eval x 0 = xor b (low18SecpFn x)) :
    17 ≤ C.nonlinearGateCount :=
  b2Circuit_nonlinear_ge_anfDegree_sub_one secp256k1_low18_anfDegree_ge_18 b C hcomp

private def dirs18Low : Finset (Fin 256) := Finset.univ.filter fun j => j.val < 18

private theorem dirs18Low_card : dirs18Low.card = 18 := by decide

/-- **NEW ANF DEGREE BREAKTHROUGH (`18 ≤ deg_{𝔽₂}(isValidSecpXBool)`, `+1` Past `NearP16Cert`'s `17`!):** -/
theorem secp256k1_isValidSecpX_anfDegree_ge_18 :
    HasANFDegreeAtLeast isValidSecpXBool 18 := by
  refine ⟨fun _ => false, dirs18Low, dirs18Low_card, ?_⟩
  rw [subcubeParity_zero_base]
  unfold f2MonomialCoeff
  have hbij : ∑ x ∈ f2Cube dirs18Low, boolToZ2 (isValidSecpXBool x) =
      ∑ t ∈ Finset.range 262144, boolToZ2 (isValidSecpXNat t) := by
    refine Finset.sum_bij (fun x _ => decodeNat x) ?_ ?_ ?_ ?_
    · intro x hx
      have hzero : ∀ j : Fin 256, 18 ≤ j.val → x j = false := fun j hj =>
        (Finset.mem_filter.mp hx).2 j (by simp [dirs18Low]; omega)
      have hlt : decodeNat x < 2 ^ 18 := by
        have hsum : decodeNat x = ∑ j ∈ dirs18Low, if x j then 2 ^ j.val else 0 := by
          unfold decodeNat
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
          have hj18 : 18 ≤ j.val := by simp [dirs18Low] at hnot; omega
          simp [hzero j hj18]
        rw [hsum]
        calc ∑ j ∈ dirs18Low, (if x j then 2 ^ j.val else 0)
            ≤ ∑ j ∈ dirs18Low, 2 ^ j.val :=
              Finset.sum_le_sum fun j _ => by split_ifs; exact le_refl _; exact Nat.zero_le _
          _ < 2 ^ 18 := by decide
      exact Finset.mem_range.mpr hlt
    · intro x₁ _ x₂ _ hEq
      rw [← encodeNat_decodeNat_w x₁, ← encodeNat_decodeNat_w x₂, hEq]
    · intro t ht
      have ht18 : t < 2 ^ 18 := Finset.mem_range.mp ht
      have ht256 : t < 2 ^ 256 := lt_trans ht18 (by decide)
      refine ⟨encodeNat 256 t, ?_, decodeNat_encodeNat 256 t ht256⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      have hj18 : 18 ≤ j.val := by simp [dirs18Low] at hj; omega
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ht18 (Nat.pow_le_pow_right (by decide) hj18))
    · intro x _; rfl
  rw [hbij, sum_range_262144_low18_eq_one]
  decide

/-- **NEW EXACT REAL DEGREE BREAKTHROUGH (`18 ≤ exactRealDeg isValidSecpXBool`, `+1` Past `17`!):** -/
theorem secp256k1_isValidSecpX_exactRealDeg_ge_18 :
    18 ≤ exactRealDeg isValidSecpXBool :=
  exactRealDeg_ge_of_anfDegree secp256k1_isValidSecpX_anfDegree_ge_18

/-- **NEW MULTIPLICATIVE COMPLEXITY BREAKTHROUGH (`17 ≤ C.nonlinearGateCount`, `+1` Past `16`!):**
Every unrestricted full-16-gate `B2Circuit 256 1` computing `isValidSecpXBool` (or its negation)
requires **at least `17` nonlinear (`AND`-type) gates**! -/
theorem secp256k1_isValidSecpX_b2_nonlinear_ge_17 (b : Bool) (C : B2Circuit 256 1)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (isValidSecpXBool xb)) :
    17 ≤ C.nonlinearGateCount :=
  b2Circuit_nonlinear_ge_anfDegree_sub_one secp256k1_isValidSecpX_anfDegree_ge_18 b C hcomp

/-! ### 1B. Unified `(3, 2; 6)` Weighted Full-`B_2` Gate Elimination on `HasAllQ23DownTo r` -/

/-- `(3, 2)` weighted gate count `3 * #linear + 2 * #nonlinear`. -/
def b2ProgWeighted32 {n g : ℕ} (P : B2Program n g) : ℕ :=
  3 * P.linearGateCount + 2 * P.nonlinearGateCount

def b2CircuitWeighted32 {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  b2ProgWeighted32 C.program

/-- `(3, 2)` weight of a subset `E` of gates in `P`. -/
private def gateSetWeight32 {n g : ℕ} (P : B2Program n g) (E : Finset (Fin g)) : ℕ :=
  3 * (P.linearGates ∩ E).card + 2 * (P.nonlinearGates ∩ E).card

private theorem b2SimplifyProgramOv_weighted32_add_eliminated {n n' g : ℕ}
    (inMap : Fin n → B2SymWire n' 0) (gateOv : Fin g → Option Bool) (P : B2Program n g) :
    b2ProgWeighted32 (b2SimplifyProgramOv inMap gateOv P).program +
      gateSetWeight32 P (b2SimplifyProgramOv inMap gateOv P).eliminated = b2ProgWeighted32 P := by
  have hl := b2SimplifyProgramOv_linear_add_eliminated inMap gateOv P
  have hnl := b2SimplifyProgramOv_nonlinear_add_eliminated inMap gateOv P
  unfold b2ProgWeighted32 gateSetWeight32
  omega

private theorem gateSetWeight32_mono {n g : ℕ} (P : B2Program n g)
    {E₁ E₂ : Finset (Fin g)} (h : E₁ ⊆ E₂) :
    gateSetWeight32 P E₁ ≤ gateSetWeight32 P E₂ := by
  unfold gateSetWeight32
  have h1 := Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl P.linearGates) h)
  have h2 := Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl P.nonlinearGates) h)
  omega

private theorem gateSetWeight32_eq_sum_of_essential {n g : ℕ} (P : B2Program n g)
    (hess : ∀ u : Fin g, isEssentialB2Op (P.lines u).op = true) (E : Finset (Fin g)) :
    gateSetWeight32 P E = ∑ u ∈ E, if isLinearB2Op (P.lines u).op = true then 3 else 2 := by
  classical
  have hsplit := (Finset.sum_filter_add_sum_filter_not E
    (fun u => isLinearB2Op (P.lines u).op = true)
    (fun u => if isLinearB2Op (P.lines u).op = true then 3 else 2)).symm
  rw [hsplit]
  have h1 : E.filter (fun u => isLinearB2Op (P.lines u).op = true) = P.linearGates ∩ E := by
    ext u; simp [B2Program.linearGates, and_comm]
  have h2 : E.filter (fun u => ¬ isLinearB2Op (P.lines u).op = true) = P.nonlinearGates ∩ E := by
    ext u; simp only [Finset.mem_filter, Finset.mem_inter, B2Program.nonlinearGates, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huE, hnot⟩
      rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hess u) with hl | ha
      · exact absurd hl hnot
      · exact ⟨ha, huE⟩
    · rintro ⟨ha, huE⟩
      refine ⟨huE, fun hl => ?_⟩
      unfold isAndTypeB2Op at ha; simp [hl] at ha
  have hs1 : (∑ u ∈ E.filter (fun u => isLinearB2Op (P.lines u).op = true),
      if isLinearB2Op (P.lines u).op = true then 3 else 2) = 3 * (P.linearGates ∩ E).card := by
    calc _ = ∑ _u ∈ E.filter (fun u => isLinearB2Op (P.lines u).op = true), 3 :=
          Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_filter.mp hu).2]
      _ = 3 * (P.linearGates ∩ E).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm, h1]
  have hs2 : (∑ u ∈ E.filter (fun u => ¬ isLinearB2Op (P.lines u).op = true),
      if isLinearB2Op (P.lines u).op = true then 3 else 2) = 2 * (P.nonlinearGates ∩ E).card := by
    calc _ = ∑ _u ∈ E.filter (fun u => ¬ isLinearB2Op (P.lines u).op = true), 2 :=
          Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_filter.mp hu).2]
      _ = 2 * (P.nonlinearGates ∩ E).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm, h2]
  rw [hs1, hs2]; rfl

private theorem gateSetWeight32_ge_two_mul {n g : ℕ} (P : B2Program n g)
    (hess : ∀ u : Fin g, isEssentialB2Op (P.lines u).op = true) (E : Finset (Fin g)) :
    2 * E.card ≤ gateSetWeight32 P E := by
  rw [gateSetWeight32_eq_sum_of_essential P hess E]
  calc 2 * E.card = ∑ _u ∈ E, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun u _ => by split_ifs <;> omega

/-- Universal `Q_{2,3}` predicate down to `r` variables under ALL 1-variable constant restrictions. -/
inductive HasAllQ23DownTo (r : ℕ) : ∀ {n : ℕ}, ((Fin n → Bool) → Bool) → Prop where
  | base {f : (Fin r → Bool) → Bool} : HasQ23 f → HasAllQ23DownTo r f
  | step {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} :
      r ≤ n → HasQ23 f →
      (∀ (i : Fin (n + 1)) (c : Bool), HasAllQ23DownTo r (restrictFn f i c)) →
      HasAllQ23DownTo r f

theorem HasAllQ23DownTo.hasQ23 {r : ℕ} : ∀ {n : ℕ} {f : (Fin n → Bool) → Bool},
    HasAllQ23DownTo r f → HasQ23 f
  | _, _, .base hq => hq
  | _, _, .step _ hq _ => hq

theorem HasAllQ23DownTo.nonconst {r : ℕ} (hr : 2 ≤ r) : ∀ {n : ℕ} {f : (Fin n → Bool) → Bool},
    HasAllQ23DownTo r f → ∃ x y : Fin n → Bool, f x ≠ f y
  | _, _, .base hq => hq.nonconst (by omega)
  | _, _, .step hrm hq _ => hq.nonconst (by omega)

/-- Base floor: any `B2Circuit n 1` (`3 ≤ n`) computing a `HasQ23` function has `2 * n ≤ b2CircuitWeighted32 C`. -/
private theorem b2_weighted32_ge_two_mul_of_hasQ23 {n : ℕ} (hn : 3 ≤ n)
    {f : (Fin n → Bool) → Bool} (hf : HasQ23 f) (b : Bool) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) :
    2 * n ≤ b2CircuitWeighted32 C := by
  suffices hmain : ∀ (s : ℕ) (b : Bool) (C : B2Circuit n 1),
      C.size = s → (∀ x, C.eval x 0 = xor b (f x)) → 2 * n ≤ b2CircuitWeighted32 C from
    hmain C.size b C rfl hcomp
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih_s =>
      intro b C hsz hcomp
      let S₀ := b2SimplifyProgram (idSymInMap n) C.program
      have hS₀_le : S₀.size ≤ s := by
        have h1 := b2SimplifyProgramOv_size_add_eliminated (idSymInMap n) (fun _ => none) C.program
        change S₀.size + _ = C.size at h1; omega
      have hwt_le : b2ProgWeighted32 S₀.program ≤ b2CircuitWeighted32 C := by
        have h1 := b2SimplifyProgramOv_weighted32_add_eliminated (idSymInMap n) (fun _ => none) C.program
        change b2ProgWeighted32 S₀.program + _ = b2CircuitWeighted32 C at h1; omega
      have hnorm : ∀ u : Fin S₀.size, (S₀.program.lines u).left ≠ (S₀.program.lines u).right ∧
          isEssentialB2Op (S₀.program.lines u).op = true :=
        b2SimplifyProgramOv_normalized (idSymInMap n) (fun _ => none) C.program
      have hsound : ∀ x, (S₀.env (C.outputs 0)).eval S₀.program x = xor b (f x) := by
        intro x
        have h1 := b2SimplifyProgramOv_sound (idSymInMap n) (fun _ => none) C.program x
          (fun _ _ h => by cases h) (C.outputs 0)
        have hin : (fun i => (idSymInMap n i).eval .empty x) = x := by
          funext i; simp [idSymInMap, B2SymWire.eval]
        rw [hin] at h1; exact h1.trans (hcomp x)
      cases hout : S₀.env (C.outputs 0) with
      | const c =>
          exfalso
          obtain ⟨x, y, hxy⟩ := hf.nonconst (by omega)
          have hx := hsound x; rw [hout] at hx
          have hy := hsound y; rw [hout] at hy
          simp only [B2SymWire.eval] at hx hy
          exact hxy (bool_xor_inj (hx.symm.trans hy))
      | wire neg w₀ =>
          let C₀ : B2Circuit n 1 := ⟨S₀.size, S₀.program, fun _ => w₀⟩
          have hC₀_comp : ∀ x, C₀.eval x 0 = xor (xor b neg) (f x) := by
            intro x; have h1 := hsound x; rw [hout] at h1
            simp only [B2SymWire.eval] at h1; change S₀.program.trace x w₀ = _
            have h2 := (bool_xor_eq_iff neg (S₀.program.trace x w₀) _).mp h1
            rw [h2]; cases b <;> cases neg <;> cases f x <;> rfl
          cases hw₀ : w₀ with
          | input k => exact absurd hw₀ (hf.output_ne_input (by omega) hC₀_comp k)
          | gate u_out =>
              by_cases hdead : ∃ v : Fin S₀.size, v ≠ u_out ∧ S₀.program.wireFanout (.gate v) = 0
              · obtain ⟨v, hv_ne, hv_fan0⟩ := hdead
                have hno_read : ∀ u : Fin S₀.size,
                    (S₀.program.lines u).left ≠ .gate v ∧ (S₀.program.lines u).right ≠ .gate v := by
                  intro u
                  have hempty : S₀.program.wireReaders (.gate v) = ∅ := Finset.card_eq_zero.mp hv_fan0
                  have hnot : u ∉ S₀.program.wireReaders (.gate v) := by rw [hempty]; simp
                  unfold B2Program.wireReaders at hnot
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
                  exact hnot
                obtain ⟨k, hk, Q, ρ, hρ_ev, _, hlin, hnl⟩ :=
                  b2_exists_deleteDeadGate S₀.program v (by omega) hno_read
                let C₁ : B2Circuit n 1 := ⟨k, Q, fun _ => ρ (.gate u_out)⟩
                have hC₁_comp : ∀ x, C₁.eval x 0 = xor (xor b neg) (f x) := by
                  intro x; change Q.trace x (ρ (.gate u_out)) = _
                  rw [hρ_ev x (.gate u_out) (fun h => hv_ne (by injection h with h'; exact h'.symm))]
                  simpa [C₀, B2Circuit.eval, hw₀] using hC₀_comp x
                have hih := ih_s k (by omega) (xor b neg) C₁ rfl hC₁_comp
                unfold b2CircuitWeighted32 b2ProgWeighted32 at hih hwt_le ⊢
                dsimp only [C₁] at hih; omega
              · push Not at hdead
                have hpos : 0 < S₀.size := lt_of_le_of_lt (Nat.zero_le _) u_out.isLt
                let g₀ : Fin S₀.size := ⟨0, hpos⟩
                have hg₀_in : ∃ i j : Fin n,
                    (S₀.program.lines g₀).left = .input i ∧ (S₀.program.lines g₀).right = .input j ∧ i ≠ j := by
                  cases hl : (S₀.program.lines g₀).left with
                  | gate v => have hlt := S₀.program.lines_left_lt g₀; rw [hl] at hlt; simp [g₀, b2WireLt] at hlt
                  | input i =>
                      cases hr : (S₀.program.lines g₀).right with
                      | gate v => have hlt := S₀.program.lines_right_lt g₀; rw [hr] at hlt; simp [g₀, b2WireLt] at hlt
                      | input j => exact ⟨i, j, rfl, rfl, fun h => (hnorm g₀).1 (by rw [hl, hr, h])⟩
                obtain ⟨i₀, j₀, hgl, hgr, hij⟩ := hg₀_in
                obtain ⟨g', hg'ne, hg'r⟩ := hf.exists_other_reader_of_input_gate (by omega) hC₀_comp g₀ hij hgl hgr
                have hpair_ge2 : ∀ (k : Fin n),
                    ((S₀.program.lines g₀).left = .input k ∨ (S₀.program.lines g₀).right = .input k) →
                    ((S₀.program.lines g').left = .input k ∨ (S₀.program.lines g').right = .input k) →
                    2 ≤ S₀.program.wireFanout (.input k) := fun k h1 h2 => by
                  have hsub : ({g₀, g'} : Finset (Fin S₀.size)) ⊆ S₀.program.wireReaders (.input k) := by
                    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
                  have hcard := Finset.card_le_card hsub
                  rw [Finset.card_pair hg'ne.symm] at hcard; exact hcard
                have hex_fan2 : ∃ k : Fin n, 2 ≤ S₀.program.wireFanout (.input k) := by
                  rcases hg'r with h1 | h2 | h3 | h4
                  · exact ⟨i₀, hpair_ge2 i₀ (Or.inl hgl) (Or.inl h1)⟩
                  · exact ⟨i₀, hpair_ge2 i₀ (Or.inl hgl) (Or.inr h2)⟩
                  · exact ⟨j₀, hpair_ge2 j₀ (Or.inr hgr) (Or.inl h3)⟩
                  · exact ⟨j₀, hpair_ge2 j₀ (Or.inr hgr) (Or.inr h4)⟩
                obtain ⟨kstar, hkstar2⟩ := hex_fan2
                have hin_pos : ∀ k : Fin n, 1 ≤ S₀.program.wireFanout (.input k) := fun k => by
                  have hdep : k ∈ C₀.inputSupport := by
                    have hdep_f : ∃ x : Fin n → Bool, f x ≠ f (Function.update x k (!x k)) := by
                      have hj_ex : ∃ j : Fin n, k ≠ j := by
                        by_cases hk0 : k.val = 0
                        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
                        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
                      obtain ⟨j, hkj⟩ := hj_ex
                      obtain ⟨p₁, p₂, p₃, ⟨x₁₂, h12⟩, ⟨x₁₃, h13⟩, ⟨x₂₃, h23⟩⟩ := hf k j hkj
                      have hpair_flip : ∀ (p q : Bool × Bool) (x : Fin n → Bool),
                          p.2 = q.2 → p.1 ≠ q.1 →
                          f (Function.update (Function.update x k p.1) j p.2) ≠
                            f (Function.update (Function.update x k q.1) j q.2) →
                          ∃ y : Fin n → Bool, f y ≠ f (Function.update y k (!y k)) := by
                        intro p q x h2 h1 hneq
                        let y := Function.update (Function.update x k p.1) j p.2
                        refine ⟨y, ?_⟩
                        have hupd : Function.update y k (!y k) = Function.update (Function.update x k q.1) j q.2 := by
                          funext t
                          by_cases htk : t = k
                          · subst htk; simp [y, hkj]; cases hp : p.1 <;> cases hq' : q.1 <;> simp_all
                          · by_cases htj : t = j
                            · subst htj; simp [y, htk, h2]
                            · simp [y, htk, htj]
                        rwa [hupd]
                      have hne12 : p₁ ≠ p₂ := fun h => h12 (by rw [h])
                      have hne13 : p₁ ≠ p₃ := fun h => h13 (by rw [h])
                      have hne23 : p₂ ≠ p₃ := fun h => h23 (by rw [h])
                      rcases p₁ with ⟨a1, b1⟩; rcases p₂ with ⟨a2, b2⟩; rcases p₃ with ⟨a3, b3⟩
                      by_cases hb12 : b1 = b2
                      · exact hpair_flip (a1, b1) (a2, b2) x₁₂ hb12 (fun h => hne12 (Prod.ext h hb12)) h12
                      · by_cases hb13 : b1 = b3
                        · exact hpair_flip (a1, b1) (a3, b3) x₁₃ hb13 (fun h => hne13 (Prod.ext h hb13)) h13
                        · have hb23 : b2 = b3 := by cases b1 <;> cases b2 <;> cases b3 <;> simp_all
                          exact hpair_flip (a2, b2) (a3, b3) x₂₃ hb23 (fun h => hne23 (Prod.ext h hb23)) h23
                    obtain ⟨x, hx⟩ := hdep_f
                    by_contra hnot
                    have h1 := hC₀_comp x
                    have h2 := hC₀_comp (Function.update x k (!x k))
                    have heq := B2Circuit.dependsOn_eval C₀ (x := x) (y := Function.update x k (!x k))
                      (fun j hj => by
                        have hjk : j ≠ k := fun h => hnot (h ▸ hj)
                        exact (Function.update_of_ne hjk _ _).symm)
                    rw [congrFun heq 0] at h1
                    exact hx (bool_xor_inj (h1.symm.trans h2))
                  have hex_r : ∃ u : Fin S₀.size, (S₀.program.lines u).left = .input k ∨
                      (S₀.program.lines u).right = .input k := by
                    by_contra hnone; push Not at hnone
                    have hnot_in : ∀ (m : ℕ) (hm : m < S₀.size), k ∉ S₀.program.gateSupport ⟨m, hm⟩ := by
                      intro m; induction m using Nat.strong_induction_on with
                      | ind m ih =>
                          intro hm
                          let v : Fin S₀.size := ⟨m, hm⟩
                          rw [B2Program.gateSupport_eq_lines]
                          intro hmem; rcases Finset.mem_union.mp hmem with hL | hR
                          · cases hl : (S₀.program.lines v).left with
                            | input a =>
                                rw [hl] at hL; simp only [B2Program.wireSupport, Finset.mem_singleton] at hL
                                exact (hnone v).1 (by rw [hl, hL])
                            | gate u =>
                                rw [hl] at hL
                                have hlt := S₀.program.lines_left_lt v; rw [hl] at hlt
                                exact ih u.val hlt u.isLt hL
                          · cases hr : (S₀.program.lines v).right with
                            | input a =>
                                rw [hr] at hR; simp only [B2Program.wireSupport, Finset.mem_singleton] at hR
                                exact (hnone v).2 (by rw [hr, hR])
                            | gate u =>
                                rw [hr] at hR
                                have hlt := S₀.program.lines_right_lt v; rw [hr] at hlt
                                exact ih u.val hlt u.isLt hR
                    exact hnot_in u_out.val u_out.isLt (by simpa [B2Circuit.inputSupport, C₀, hw₀, B2Program.wireSupport] using hdep)
                  obtain ⟨u, hu⟩ := hex_r
                  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
                have hsum_in : n + 1 ≤ ∑ k : Fin n, S₀.program.wireFanout (.input k) := by
                  have hsplit := Finset.add_sum_erase Finset.univ (fun k => S₀.program.wireFanout (.input k)) (Finset.mem_univ kstar)
                  have hrest : n - 1 ≤ ∑ k ∈ Finset.univ.erase kstar, S₀.program.wireFanout (.input k) := by
                    calc n - 1 = (Finset.univ.erase kstar).card := by
                          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                      _ = ∑ _k ∈ Finset.univ.erase kstar, 1 := by simp
                      _ ≤ _ := Finset.sum_le_sum fun k _ => hin_pos k
                  omega
                have hsum_gate : S₀.size - 1 ≤ ∑ v : Fin S₀.size, S₀.program.wireFanout (.gate v) := by
                  have hsplit := Finset.add_sum_erase Finset.univ (fun v => S₀.program.wireFanout (.gate v)) (Finset.mem_univ u_out)
                  have hrest : S₀.size - 1 ≤ ∑ v ∈ Finset.univ.erase u_out, S₀.program.wireFanout (.gate v) := by
                    calc S₀.size - 1 = (Finset.univ.erase u_out).card := by
                          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                      _ = ∑ _v ∈ Finset.univ.erase u_out, 1 := by simp
                      _ ≤ _ := Finset.sum_le_sum fun v hv => by
                          have hne : v ≠ u_out := (Finset.mem_erase.mp hv).1
                          have := hdead v hne; omega
                  omega
                have htotal := S₀.program.sum_wireFanout_eq_two_mul (fun u => (hnorm u).1)
                have hsz_ge : n ≤ S₀.size := by omega
                have hess_sum := S₀.program.linearGateCount_add_nonlinearGateCount_eq_of_essential (fun u => (hnorm u).2)
                unfold b2CircuitWeighted32 b2ProgWeighted32 at hwt_le ⊢
                omega

/-- **UNIFIED `(3, 2; 6)` WEIGHTED FULL-`B_2` GATE ELIMINATION THEOREM (`b2_weighted32_ge_of_hasAllQ23DownTo`):**
For EVERY `3 ≤ r`, EVERY `f : (Fin n → Bool) → Bool` satisfying `HasAllQ23DownTo r f`, EVERY polarity
`b`, and EVERY full-16-gate `B2Circuit n 1` computing `x ↦ xor b (f x)`:
**`6 * (n - r) + 2 * r ≤ 3 * C.linearGateCount + 2 * C.nonlinearGateCount`**!
Simultaneously implies:
1. Full `B_2` with `d - 1 ≤ C.nonlinearGateCount`: **`6 * (n - r) + 2 * r + (d - 1) ≤ 3 * C.size`**,
2. All-AND / raw `U_2` (`C.linearGateCount = 0`): **`3 * (n - r) + r ≤ C.size`**! -/
theorem b2_weighted32_ge_of_hasAllQ23DownTo {r : ℕ} (hr : 3 ≤ r) :
    ∀ {n : ℕ} {f : (Fin n → Bool) → Bool},
      HasAllQ23DownTo r f →
      ∀ (b : Bool) (C : B2Circuit n 1),
        (∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) →
        6 * (n - r) + 2 * r ≤ b2CircuitWeighted32 C
  | _, _, .base hq, b, C, hcomp => by
      have h := b2_weighted32_ge_two_mul_of_hasQ23 hr hq b C hcomp
      omega
  | m + 1, f, .step hrm hq hrec, b, C, hcomp => by
      suffices hinner : ∀ (s : ℕ) (b : Bool) (C : B2Circuit (m + 1) 1),
          C.size = s → (∀ x, C.eval x 0 = xor b (f x)) →
          6 * (m + 1 - r) + 2 * r ≤ b2CircuitWeighted32 C from hinner C.size b C rfl hcomp
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih_s =>
          intro b C hsz hcomp
          suffices hnorm_goal : ∀ (b : Bool) (C : B2Circuit (m + 1) 1),
              C.size ≤ s →
              (∀ u : Fin C.size, (C.program.lines u).left ≠ (C.program.lines u).right ∧
                isEssentialB2Op (C.program.lines u).op = true) →
              (∀ x, C.eval x 0 = xor b (f x)) →
              6 * (m + 1 - r) + 2 * r ≤ b2CircuitWeighted32 C by
            let SN := b2SimplifyProgram (idSymInMap (m + 1)) C.program
            have hsz_SN : SN.size ≤ s := by
              have h := b2SimplifyProgramOv_size_add_eliminated (idSymInMap (m + 1)) (fun _ => none) C.program
              change SN.size + _ = C.size at h; omega
            have hwt_SN : b2ProgWeighted32 SN.program ≤ b2CircuitWeighted32 C := by
              have h := b2SimplifyProgramOv_weighted32_add_eliminated (idSymInMap (m + 1)) (fun _ => none) C.program
              change b2ProgWeighted32 SN.program + _ = b2CircuitWeighted32 C at h; omega
            have hsound : ∀ x, (SN.env (C.outputs 0)).eval SN.program x = xor b (f x) := by
              intro x
              have h := b2SimplifyProgramOv_sound (idSymInMap (m + 1)) (fun _ => none) C.program x
                (fun _ _ h => by cases h) (C.outputs 0)
              have hin : (fun i => (idSymInMap (m + 1) i).eval .empty x) = x := by
                funext i; simp [idSymInMap, B2SymWire.eval]
              rw [hin] at h; exact h.trans (hcomp x)
            cases hout : SN.env (C.outputs 0) with
            | const c =>
                exfalso; obtain ⟨x, y, hxy⟩ := hq.nonconst (by omega)
                have hx := hsound x; rw [hout] at hx; have hy := hsound y; rw [hout] at hy
                simp only [B2SymWire.eval] at hx hy; exact hxy (bool_xor_inj (hx.symm.trans hy))
            | wire neg w =>
                let C' : B2Circuit (m + 1) 1 := ⟨SN.size, SN.program, fun _ => w⟩
                have hcomp' : ∀ x, C'.eval x 0 = xor (xor b neg) (f x) := by
                  intro x; have h := hsound x; rw [hout] at h; simp only [B2SymWire.eval] at h
                  change SN.program.trace x w = _
                  have h2 := (bool_xor_eq_iff neg (SN.program.trace x w) _).mp h
                  rw [h2]; cases b <;> cases neg <;> cases f x <;> rfl
                exact le_trans (hnorm_goal (xor b neg) C' hsz_SN
                  (b2SimplifyProgramOv_normalized (idSymInMap (m + 1)) (fun _ => none) C.program) hcomp') hwt_SN
          clear b C hsz hcomp
          intro b C hCsize hnorm hcomp
          have hsmaller : ∀ (b' : Bool) (C' : B2Circuit (m + 1) 1),
              C'.size < C.size → b2CircuitWeighted32 C' ≤ b2CircuitWeighted32 C →
              (∀ x, C'.eval x 0 = xor b' (f x)) →
              6 * (m + 1 - r) + 2 * r ≤ b2CircuitWeighted32 C := fun b' C' hlt hwt hcp =>
            le_trans (ih_s C'.size (by omega) b' C' rfl hcp) hwt
          -- P1: Eliminate dead gates!
          by_cases hused : ∀ u : Fin C.size, C.outputs 0 = .gate u ∨
              ∃ v : Fin C.size, (C.program.lines v).left = .gate u ∨
                (C.program.lines v).right = .gate u
          · -- Helper: 1-variable constant restriction `x_i := a` winning whenever `6 ≤ gateSetWeight32 S.eliminated`.
            have hwin_1var : ∀ (i : Fin (m + 1)) (a : Bool),
                let S := b2SimplifyProgram (b2RestrictInMap i a) C.program
                6 ≤ gateSetWeight32 C.program S.eliminated →
                6 * (m + 1 - r) + 2 * r ≤ b2CircuitWeighted32 C := by
              intro i a S hwt6
              have hsound : ∀ y : Fin m → Bool,
                  (S.env (C.outputs 0)).eval S.program y = xor b (restrictFn f i a y) := by
                intro y
                have h := b2SimplifyProgramOv_sound (b2RestrictInMap i a) (fun _ => none) C.program y
                  (fun _ _ h => by cases h) (C.outputs 0)
                rw [b2RestrictInMap_eval] at h
                exact h.trans (hcomp (i.insertNth a y))
              cases hout : S.env (C.outputs 0) with
              | const c =>
                  exfalso
                  obtain ⟨x, y, hxy⟩ := (hrec i a).nonconst (by omega)
                  have hx := hsound x; rw [hout] at hx; have hy := hsound y; rw [hout] at hy
                  simp only [B2SymWire.eval] at hx hy; exact hxy (bool_xor_inj (hx.symm.trans hy))
              | wire neg w =>
                  let C' : B2Circuit m 1 := ⟨S.size, S.program, fun _ => w⟩
                  have hcomp' : ∀ y, C'.eval y 0 = xor (xor b neg) (restrictFn f i a y) := by
                    intro y; have h := hsound y; rw [hout] at h; simp only [B2SymWire.eval] at h
                    change S.program.trace y w = _
                    have h2 := (bool_xor_eq_iff neg (S.program.trace y w) _).mp h
                    rw [h2]; cases b <;> cases neg <;> cases restrictFn f i a y <;> rfl
                  have hih := b2_weighted32_ge_of_hasAllQ23DownTo hr (hrec i a) (xor b neg) C' hcomp'
                  have hcons := b2SimplifyProgramOv_weighted32_add_eliminated (b2RestrictInMap i a) (fun _ => none) C.program
                  change b2CircuitWeighted32 C' + gateSetWeight32 C.program S.eliminated = b2CircuitWeighted32 C at hcons
                  omega
            -- Case 1: Some input `i` feeds `≥ 3` distinct gates → `x_i := false`, kills `≥ 3` gates (`wt ≥ 6`).
            by_cases hcase1 : ∃ (i : Fin (m + 1)) (g₁ g₂ g₃ : Fin C.size),
                g₁ ≠ g₂ ∧ g₁ ≠ g₃ ∧ g₂ ≠ g₃ ∧
                ((C.program.lines g₁).left = .input i ∨ (C.program.lines g₁).right = .input i) ∧
                ((C.program.lines g₂).left = .input i ∨ (C.program.lines g₂).right = .input i) ∧
                ((C.program.lines g₃).left = .input i ∨ (C.program.lines g₃).right = .input i)
            · obtain ⟨i, g₁, g₂, g₃, h12, h13, h23, hr1, hr2, hr3⟩ := hcase1
              apply hwin_1var i false
              let S := b2SimplifyProgram (b2RestrictInMap i false) C.program
              have hi_const : S.env (.input i) = .const false :=
                b2SimplifyProgramOv_env_input_const (b2RestrictInMap i false) i false
                  (b2RestrictInMap_self i false) (fun _ => none) C.program
              have he : ∀ u : Fin C.size,
                  ((C.program.lines u).left = .input i ∨ (C.program.lines u).right = .input i) →
                  u ∈ S.eliminated := fun u hru =>
                b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap i false) (fun _ => none) C.program u false
                  (by
                    rcases hru with hl | hr
                    · left; rw [hl]; exact hi_const
                    · right; rw [hr]; exact hi_const)
              have hsub : ({g₁, g₂, g₃} : Finset (Fin C.size)) ⊆ S.eliminated := by
                intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> exact he v ‹_›
              have hcard : ({g₁, g₂, g₃} : Finset (Fin C.size)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
              have hwt2 := gateSetWeight32_ge_two_mul C.program (fun u => (hnorm u).2) {g₁, g₂, g₃}
              have hmono := gateSetWeight32_mono C.program hsub
              dsimp only [S] at hmono
              omega
            · -- Case 2: Some input `i` feeds `≥ 2` distinct gates, one of which `g₁` is `AND`-type!
              by_cases hcase2 : ∃ (i : Fin (m + 1)) (g₁ g₂ : Fin C.size),
                  g₁ ≠ g₂ ∧ isAndTypeB2Op (C.program.lines g₁).op = true ∧
                  ((C.program.lines g₁).left = .input i ∨ (C.program.lines g₁).right = .input i) ∧
                  ((C.program.lines g₂).left = .input i ∨ (C.program.lines g₂).right = .input i)
              · obtain ⟨i, g₁, g₂, h12, hg₁_and, hr1, hr2⟩ := hcase2
                have hctrl : ∃ a c : Bool,
                    let S := b2SimplifyProgram (b2RestrictInMap i a) C.program
                    g₁ ∈ S.eliminated ∧ S.env (.gate g₁) = .const c := by
                  rcases hr1 with hl | hr
                  · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hg₁_and
                    refine ⟨a, c, b2SimplifyProgramOv_const_of_controlling_left
                      (b2RestrictInMap i a) (fun _ => none) C.program g₁ a c rfl hc ?_⟩
                    rw [hl]; exact b2SimplifyProgramOv_env_input_const (b2RestrictInMap i a) i a
                      (b2RestrictInMap_self i a) (fun _ => none) C.program
                  · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hg₁_and
                    refine ⟨a, c, b2SimplifyProgramOv_const_of_controlling_right
                      (b2RestrictInMap i a) (fun _ => none) C.program g₁ a c rfl hc ?_⟩
                    rw [hr]; exact b2SimplifyProgramOv_env_input_const (b2RestrictInMap i a) i a
                      (b2RestrictInMap_self i a) (fun _ => none) C.program
                obtain ⟨a, c, hg₁_elim, hg₁_const⟩ := hctrl
                let S := b2SimplifyProgram (b2RestrictInMap i a) C.program
                have hi_const : S.env (.input i) = .const a :=
                  b2SimplifyProgramOv_env_input_const (b2RestrictInMap i a) i a
                    (b2RestrictInMap_self i a) (fun _ => none) C.program
                have hg₂_elim : g₂ ∈ S.eliminated :=
                  b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap i a) (fun _ => none) C.program g₂ a
                    (by
                      rcases hr2 with hl | hr
                      · left; rw [hl]; exact hi_const
                      · right; rw [hr]; exact hi_const)
                have hg₁_not_out : C.outputs 0 ≠ .gate g₁ := by
                  intro hout
                  obtain ⟨x, y, hxy⟩ := (hrec i a).nonconst (by omega)
                  have hsound : ∀ z : Fin m → Bool,
                      (S.env (C.outputs 0)).eval S.program z = xor b (restrictFn f i a z) := fun z => by
                    have h := b2SimplifyProgramOv_sound (b2RestrictInMap i a) (fun _ => none)
                      C.program z (fun _ _ h => by cases h) (C.outputs 0)
                    rw [b2RestrictInMap_eval] at h; exact h.trans (hcomp (i.insertNth a z))
                  have hx := hsound x; rw [hout, hg₁_const] at hx
                  have hy := hsound y; rw [hout, hg₁_const] at hy
                  simp only [B2SymWire.eval] at hx hy; exact hxy (bool_xor_inj (hx.symm.trans hy))
                by_cases hex_h : ∃ h : Fin C.size, h ≠ g₂ ∧
                    ((C.program.lines h).left = .gate g₁ ∨ (C.program.lines h).right = .gate g₁)
                · obtain ⟨h, hh_ne_g₂, hh_read⟩ := hex_h
                  have hg₁_ne_h : g₁ ≠ h := by
                    intro heq; subst heq
                    rcases hh_read with hl | hr
                    · have hlt := C.program.lines_left_lt g₁; rw [hl] at hlt; exact lt_irrefl _ hlt
                    · have hlt := C.program.lines_right_lt g₁; rw [hr] at hlt; exact lt_irrefl _ hlt
                  have hh_elim : h ∈ S.eliminated :=
                    b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap i a) (fun _ => none) C.program h c
                      (by
                        rcases hh_read with hl | hr
                        · left; rw [hl]; exact hg₁_const
                        · right; rw [hr]; exact hg₁_const)
                  apply hwin_1var i a
                  have hsub : ({g₁, g₂, h} : Finset (Fin C.size)) ⊆ S.eliminated := by
                    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl | rfl <;> assumption
                  have hcard : ({g₁, g₂, h} : Finset (Fin C.size)).card = 3 := by
                    rw [Finset.card_insert_of_notMem (by simp [h12, hg₁_ne_h]), Finset.card_pair hh_ne_g₂.symm]
                  have hwt2 := gateSetWeight32_ge_two_mul C.program (fun u => (hnorm u).2) {g₁, g₂, h}
                  have hmono := gateSetWeight32_mono C.program hsub
                  dsimp only [S] at hmono
                  omega
                · -- Subcase 2b: `g₂` is sole reader of `g₁` → merge `{g₁, g₂}` into `op'(x_i, w_other)` (wt drops `≥ 4` to `≤ 3`)!
                  push Not at hex_h
                  have hg₂_reads_g₁ : (C.program.lines g₂).left = .gate g₁ ∨
                      (C.program.lines g₂).right = .gate g₁ := by
                    rcases hused g₁ with hout | ⟨v, hv⟩
                    · exact absurd hout hg₁_not_out
                    · by_cases hvg₂ : v = g₂
                      · subst hvg₂; exact hv
                      · rcases hv with hl | hr
                        · exact absurd hl (hex_h v hvg₂).1
                        · exact absurd hr (hex_h v hvg₂).2
                  have hg₁_lt_g₂ : g₁.val < g₂.val := by
                    rcases hg₂_reads_g₁ with hl | hr
                    · have hlt := C.program.lines_left_lt g₂; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt g₂; rw [hr] at hlt; exact hlt
                  have hw_other_ex : ∃ (w_other : B2Wire (m + 1) C.size) (op' : B2Op),
                      b2WireLt w_other g₁ ∧ b2WireLt w_other g₂ ∧
                      ∀ x : Fin (m + 1) → Bool,
                        op' (x i) (C.program.trace x w_other) = C.program.eval x g₂ := by
                    have htr_lt : ∀ ww : B2Wire (m + 1) C.size, b2WireLt ww g₁ → b2WireLt ww g₂ := fun ww hww => by
                      cases ww with | input _ => trivial | gate v => exact lt_trans hww hg₁_lt_g₂
                    rcases hr1 with h1l | h1r
                    · let w_o := (C.program.lines g₁).right
                      have hwlt1 : b2WireLt w_o g₁ := C.program.lines_right_lt g₁
                      have hwlt : b2WireLt w_o g₂ := htr_lt w_o hwlt1
                      rcases hg₂_reads_g₁ with h2l | h2r
                      · have h2r_i : (C.program.lines g₂).right = .input i := by
                          rcases hr2 with h2il | h2ir
                          · exfalso; rw [h2l] at h2il; cases h2il
                          · exact h2ir
                        exact ⟨w_o, fun a₁ a₂ => (C.program.lines g₂).op ((C.program.lines g₁).op a₁ a₂) a₁,
                          hwlt1, hwlt, fun x => by
                            rw [C.program.eval_eq_lines x g₂, h2l, h2r_i, B2Program.trace_gate,
                              B2Program.trace_input, C.program.eval_eq_lines x g₁, h1l, B2Program.trace_input]⟩
                      · have h2l_i : (C.program.lines g₂).left = .input i := by
                          rcases hr2 with h2il | h2ir
                          · exact h2il
                          · exfalso; rw [h2r] at h2ir; cases h2ir
                        exact ⟨w_o, fun a₁ a₂ => (C.program.lines g₂).op a₁ ((C.program.lines g₁).op a₁ a₂),
                          hwlt1, hwlt, fun x => by
                            rw [C.program.eval_eq_lines x g₂, h2l_i, h2r, B2Program.trace_gate,
                              B2Program.trace_input, C.program.eval_eq_lines x g₁, h1l, B2Program.trace_input]⟩
                    · let w_o := (C.program.lines g₁).left
                      have hwlt1 : b2WireLt w_o g₁ := C.program.lines_left_lt g₁
                      have hwlt : b2WireLt w_o g₂ := htr_lt w_o hwlt1
                      rcases hg₂_reads_g₁ with h2l | h2r
                      · have h2r_i : (C.program.lines g₂).right = .input i := by
                          rcases hr2 with h2il | h2ir
                          · exfalso; rw [h2l] at h2il; cases h2il
                          · exact h2ir
                        exact ⟨w_o, fun a₁ a₂ => (C.program.lines g₂).op ((C.program.lines g₁).op a₂ a₁) a₁,
                          hwlt1, hwlt, fun x => by
                            rw [C.program.eval_eq_lines x g₂, h2l, h2r_i, B2Program.trace_gate,
                              B2Program.trace_input, C.program.eval_eq_lines x g₁, h1r, B2Program.trace_input]⟩
                      · have h2l_i : (C.program.lines g₂).left = .input i := by
                          rcases hr2 with h2il | h2ir
                          · exact h2il
                          · exfalso; rw [h2r] at h2ir; cases h2ir
                        exact ⟨w_o, fun a₁ a₂ => (C.program.lines g₂).op a₁ ((C.program.lines g₁).op a₂ a₁),
                          hwlt1, hwlt, fun x => by
                            rw [C.program.eval_eq_lines x g₂, h2l_i, h2r, B2Program.trace_gate,
                              B2Program.trace_input, C.program.eval_eq_lines x g₁, h1r, B2Program.trace_input]⟩
                  obtain ⟨w_other, op', hw_lt_g₁, hw_lt_g₂, hop'⟩ := hw_other_ex
                  obtain ⟨Q, hQ_ev, hQ_g₂, hQ_ne, hQ_lin, hQ_nl⟩ :=
                    b2_exists_replaceGate_on (fun _ => True) C.program g₂ op' (.input i) w_other
                      trivial hw_lt_g₂ (fun x _ => hop' x)
                  have hdead_Q : ∀ v : Fin C.size,
                      (Q.lines v).left ≠ .gate g₁ ∧ (Q.lines v).right ≠ .gate g₁ := by
                    intro v
                    by_cases hvg₂ : v = g₂
                    · subst hvg₂; rw [hQ_g₂]; refine ⟨by simp, fun hEq => ?_⟩
                      cases w_other with
                      | input _ => simp at hEq
                      | gate u =>
                          have hu : u = g₁ := by cases hEq; rfl
                          subst hu; exact Nat.lt_irrefl _ hw_lt_g₁
                    · rw [hQ_ne v hvg₂]; exact hex_h v hvg₂
                  obtain ⟨k, hk, Q', ρ, hρ_ev, _, hQ'_lin, hQ'_nl⟩ :=
                    b2_exists_deleteDeadGate Q g₁ (by omega) hdead_Q
                  let C' : B2Circuit (m + 1) 1 := ⟨k, Q', fun _ => ρ (C.outputs 0)⟩
                  have hC'_comp : ∀ x, C'.eval x 0 = xor b (f x) := fun x => by
                    change Q'.trace x (ρ (C.outputs 0)) = _
                    rw [hρ_ev x (C.outputs 0) hg₁_not_out]
                    have htr : Q.trace x (C.outputs 0) = C.program.trace x (C.outputs 0) := by
                      cases C.outputs 0 with
                      | input _ => rfl
                      | gate v => exact congrFun (hQ_ev x trivial) v
                    rw [htr]; exact hcomp x
                  have hC'_wt : b2CircuitWeighted32 C' ≤ b2CircuitWeighted32 C := by
                    have hQ_g₁ : Q.lines g₁ = C.program.lines g₁ := hQ_ne g₁ h12
                    rw [hQ_g₁] at hQ'_lin hQ'_nl
                    have hg₂_wt : 2 ≤ 3 * (if isLinearB2Op (C.program.lines g₂).op = true then 1 else 0) +
                        2 * (if isAndTypeB2Op (C.program.lines g₂).op = true then 1 else 0) := by
                      rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm g₂).2 with hl | ha
                      · simp [hl]; omega
                      · simp [ha]
                    have hop'_wt : 3 * (if isLinearB2Op op' = true then 1 else 0) +
                        2 * (if isAndTypeB2Op op' = true then 1 else 0) ≤ 3 := by
                      by_cases hl : isLinearB2Op op' = true
                      · have ha : isAndTypeB2Op op' = false := by unfold isAndTypeB2Op; simp [hl]
                        simp [hl, ha]
                      · split_ifs <;> simp_all
                    have hg₁_lin_f : isLinearB2Op (C.program.lines g₁).op = false := by
                      cases hl : isLinearB2Op (C.program.lines g₁).op
                      · rfl
                      · unfold isAndTypeB2Op at hg₁_and; simp [hl] at hg₁_and
                    simp only [hg₁_and, hg₁_lin_f, Bool.false_eq_true, ↓reduceIte, add_zero] at hQ'_lin hQ'_nl
                    dsimp only [C', b2CircuitWeighted32, b2ProgWeighted32]
                    omega
                  exact hsmaller b C' (by change k < C.size; omega) hC'_wt hC'_comp
              · -- Case 3: Every input has `fanout ≤ 2`, and every `fanout = 2` input feeds ONLY linear gates!
                -- Top gate `g₀ = (x_{i₀}, x_{j₀})` has an input `i` with another reader `g' ≠ g₀` by `HasQ23`.
                -- Both `g₀` and `g'` are linear (wt `3` each!), so `x_i := false` kills weight `3 + 3 = 6`!
                push Not at hcase1 hcase2
                have hCpos : 0 < C.size := by
                  by_contra h0
                  cases hout : C.outputs 0 with
                  | gate u => have := u.isLt; omega
                  | input k => exact hq.output_ne_input (by omega) hcomp k hout
                let g₀ : Fin C.size := ⟨0, hCpos⟩
                have hg₀_inputs : ∃ i₀ j₀ : Fin (m + 1),
                    (C.program.lines g₀).left = .input i₀ ∧ (C.program.lines g₀).right = .input j₀ ∧ i₀ ≠ j₀ := by
                  cases hl : (C.program.lines g₀).left with
                  | gate v => have hlt := C.program.lines_left_lt g₀; rw [hl] at hlt; simp [g₀, b2WireLt] at hlt
                  | input i₀ =>
                      cases hr : (C.program.lines g₀).right with
                      | gate v => have hlt := C.program.lines_right_lt g₀; rw [hr] at hlt; simp [g₀, b2WireLt] at hlt
                      | input j₀ => exact ⟨i₀, j₀, rfl, rfl, fun h => (hnorm g₀).1 (by rw [hl, hr, h])⟩
                obtain ⟨i₀, j₀, hgl₀, hgr₀, hij₀⟩ := hg₀_inputs
                obtain ⟨g', hg'ne, hg'r⟩ := hq.exists_other_reader_of_input_gate (by omega) hcomp g₀ hij₀ hgl₀ hgr₀
                have hex_i : ∃ i : Fin (m + 1),
                    ((C.program.lines g₀).left = .input i ∨ (C.program.lines g₀).right = .input i) ∧
                    ((C.program.lines g').left = .input i ∨ (C.program.lines g').right = .input i) := by
                  rcases hg'r with h1 | h2 | h3 | h4
                  · exact ⟨i₀, Or.inl hgl₀, Or.inl h1⟩
                  · exact ⟨i₀, Or.inl hgl₀, Or.inr h2⟩
                  · exact ⟨j₀, Or.inr hgr₀, Or.inl h3⟩
                  · exact ⟨j₀, Or.inr hgr₀, Or.inr h4⟩
                obtain ⟨i, hg₀_i, hg'_i⟩ := hex_i
                have hg₀_lin : isLinearB2Op (C.program.lines g₀).op = true := by
                  rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm g₀).2 with hl | ha
                  · exact hl
                  · exfalso
                    have hcon := hcase2 i g₀ g' hg'ne.symm ha hg₀_i
                    rcases hg'_i with hli | hri <;> [exact hcon.1 hli; exact hcon.2 hri]
                have hg'_lin : isLinearB2Op (C.program.lines g').op = true := by
                  rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm g').2 with hl | ha
                  · exact hl
                  · exfalso
                    have hcon := hcase2 i g' g₀ hg'ne ha hg'_i
                    rcases hg₀_i with hli | hri <;> [exact hcon.1 hli; exact hcon.2 hri]
                apply hwin_1var i false
                let S := b2SimplifyProgram (b2RestrictInMap i false) C.program
                have hi_const : S.env (.input i) = .const false :=
                  b2SimplifyProgramOv_env_input_const (b2RestrictInMap i false) i false
                    (b2RestrictInMap_self i false) (fun _ => none) C.program
                have hg₀_elim : g₀ ∈ S.eliminated :=
                  b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap i false) (fun _ => none) C.program g₀ false
                    (by
                      rcases hg₀_i with hl | hr
                      · left; rw [hl]; exact hi_const
                      · right; rw [hr]; exact hi_const)
                have hg'_elim : g' ∈ S.eliminated :=
                  b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap i false) (fun _ => none) C.program g' false
                    (by
                      rcases hg'_i with hl | hr
                      · left; rw [hl]; exact hi_const
                      · right; rw [hr]; exact hi_const)
                have hsub : ({g₀, g'} : Finset (Fin C.size)) ⊆ S.eliminated := by
                  intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                  rcases hv with rfl | rfl <;> assumption
                have hwt_pair : gateSetWeight32 C.program {g₀, g'} = 6 := by
                  rw [gateSetWeight32_eq_sum_of_essential C.program (fun u => (hnorm u).2),
                    Finset.sum_pair hg'ne.symm, hg₀_lin, hg'_lin]
                  simp
                have hmono := gateSetWeight32_mono C.program hsub
                dsimp only [S] at hmono
                omega
          · -- Dead gate exists → delete it (reduces `C.size`, does not increase `b2CircuitWeighted32`)!
            push Not at hused
            obtain ⟨u, hu_not_out, hu_no_read⟩ := hused
            obtain ⟨k, hk, Q, ρ, hρ_ev, _, hQ_lin, hQ_nl⟩ :=
              b2_exists_deleteDeadGate C.program u (by omega) hu_no_read
            let C' : B2Circuit (m + 1) 1 := ⟨k, Q, fun _ => ρ (C.outputs 0)⟩
            have hC'_comp : ∀ x, C'.eval x 0 = xor b (f x) := fun x => by
              change Q.trace x (ρ (C.outputs 0)) = _
              rw [hρ_ev x (C.outputs 0) hu_not_out]; exact hcomp x
            have hC'_wt : b2CircuitWeighted32 C' ≤ b2CircuitWeighted32 C := by
              dsimp only [C', b2CircuitWeighted32, b2ProgWeighted32]; omega
            exact hsmaller b C' (by change k < C.size; omega) hC'_wt hC'_comp

/-! ### 1C. Bit-Parallel GMP Kernel Certificate: `HasAllQ23DownTo 6` on `Low18` (`0` of `76,038,144` Fail!) -/

private def maskZero18 (d : ℕ) : ℕ :=
  repBlockP6 ((1 <<< (1 <<< d)) - 1) (1 <<< (d + 1)) (17 - d)

private theorem testBit_maskZero18 (d : ℕ) (hd : d < 18) (x : ℕ) :
    (maskZero18 d).testBit x = (decide (x < 262144) && !(x.testBit d)) := by
  unfold maskZero18
  have hp1 : (1 <<< d) = 2 ^ d := by simp [Nat.shiftLeft_eq]
  have hp2 : (1 <<< (d + 1)) = 2 ^ (d + 1) := by simp [Nat.shiftLeft_eq]
  have hp3 : (1 <<< (2 ^ d)) = 2 ^ (2 ^ d) := by simp [Nat.shiftLeft_eq]
  rw [hp1, hp2, hp3]
  have hlt : 2 ^ (2 ^ d) - 1 < 2 ^ (2 ^ (d + 1)) := by
    have h1 : 2 ^ (2 ^ d) - 1 < 2 ^ (2 ^ d) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hbase : ∀ j < 2 ^ (d + 1), (2 ^ (2 ^ d) - 1).testBit j = !(j.testBit d) := by
    intro j hj
    rw [Nat.testBit_two_pow_sub_one, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hjd : j < 2 ^ d
    · have hdiv0 : j / 2 ^ d = 0 := Nat.div_eq_of_lt hjd
      simp [hjd, hdiv0]
    · have hdiv1 : j / 2 ^ d = 1 := by
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
        have hlo : 1 ≤ j / 2 ^ d := Nat.div_pos (by omega) (Nat.two_pow_pos d)
        have hhi : j / 2 ^ d < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      simp [hjd, hdiv1]
  have hper : ∀ j, (!((j + 2 ^ (d + 1)).testBit d)) = !(j.testBit d) := fun j => by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
    rw [h2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos d)]; simp
  have hrep := repBlockP6_testBit (17 - d) (2 ^ (2 ^ d) - 1) (2 ^ (d + 1)) (fun j => !(j.testBit d)) hlt hbase hper x
  rw [hrep]
  have hmul : 2 ^ (d + 1) * 2 ^ (17 - d) = 262144 := by
    rw [← pow_add, show d + 1 + (17 - d) = 18 by omega]; decide
  rw [hmul]

private def maskList18 : List ℕ → ℕ
  | [] => (1 <<< 262144) - 1
  | v :: rest => maskList18 rest &&& maskZero18 v

private theorem testBit_maskList18 : ∀ (L : List ℕ) (_hlt : ∀ v ∈ L, v < 18) (x : ℕ),
    (maskList18 L).testBit x = true ↔ x < 262144 ∧ ∀ v ∈ L, x.testBit v = false
  | [], _, x => by
      unfold maskList18
      rw [one_shiftLeft_eq_pow 262144, Nat.testBit_two_pow_sub_one]; simp
  | v :: rest, hlt, x => by
      have hv : v < 18 := hlt v (List.mem_cons_self ..)
      have hrest : ∀ w ∈ rest, w < 18 := fun w hw => hlt w (List.mem_cons_of_mem _ hw)
      unfold maskList18
      rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskList18 rest hrest x, testBit_maskZero18 v hv x]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.mem_cons, forall_eq_or_imp]
      tauto

private def triMask18 (d01 d02 d03 d12 d13 d23 : ℕ) : ℕ :=
  (d01 &&& d02 &&& d12) ||| (d01 &&& d03 &&& d13) |||
  (d02 &&& d03 &&& d23) ||| (d12 &&& d13 &&& d23)

private theorem testBit_foldOrList_mono : ∀ (L : List ℕ) (M y : ℕ),
    M.testBit y = true → (foldOrListP6 L M).testBit y = true
  | [], _, _, h => h
  | v :: rest, M, y, h =>
      testBit_foldOrList_mono rest (foldOrP6 v M) y (by rw [foldOrP6, Nat.testBit_or, h, Bool.true_or])

private theorem triMask18_foldOrList_mono (L : List ℕ) (d01 d02 d03 d12 d13 d23 y : ℕ)
    (h : (triMask18 d01 d02 d03 d12 d13 d23).testBit y = true) :
    (triMask18 (foldOrListP6 L d01) (foldOrListP6 L d02) (foldOrListP6 L d03)
      (foldOrListP6 L d12) (foldOrListP6 L d13) (foldOrListP6 L d23)).testBit y = true := by
  simp only [triMask18, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl (Or.inl (Or.inl ⟨⟨testBit_foldOrList_mono L _ y h1, testBit_foldOrList_mono L _ y h2⟩, testBit_foldOrList_mono L _ y h3⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨⟨testBit_foldOrList_mono L _ y h1, testBit_foldOrList_mono L _ y h2⟩, testBit_foldOrList_mono L _ y h3⟩))
  · exact Or.inl (Or.inr ⟨⟨testBit_foldOrList_mono L _ y h1, testBit_foldOrList_mono L _ y h2⟩, testBit_foldOrList_mono L _ y h3⟩)
  · exact Or.inr ⟨⟨testBit_foldOrList_mono L _ y h1, testBit_foldOrList_mono L _ y h2⟩, testBit_foldOrList_mono L _ y h3⟩

/-- Prefix-tree DFS with precomputed `(v, maskZero18 v)` pairs and early-stop pruning! -/
private def checkQ23DFS18 : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, d01, d02, d03, d12, d13, d23, vmask =>
      (triMask18 d01 d02 d03 d12 d13 d23 &&& vmask) == vmask
  | [], _ + 1, _, _, _, _, _, _, _ => true
  | (v, mv) :: rest, r + 1, d01, d02, d03, d12, d13, d23, vmask =>
      if (triMask18 d01 d02 d03 d12 d13 d23 &&& vmask) == vmask then true
      else
        checkQ23DFS18 rest r
          (foldOrP6 v d01) (foldOrP6 v d02) (foldOrP6 v d03)
          (foldOrP6 v d12) (foldOrP6 v d13) (foldOrP6 v d23)
          (vmask &&& mv) &&
        checkQ23DFS18 rest (r + 1) d01 d02 d03 d12 d13 d23 vmask

private theorem checkQ23DFS18_sound :
    ∀ (others : List (ℕ × ℕ)) (rem : ℕ) (d01 d02 d03 d12 d13 d23 vmask : ℕ),
      (∀ p ∈ others, p.2 = maskZero18 p.1) →
      checkQ23DFS18 others rem d01 d02 d03 d12 d13 d23 vmask = true →
      ∀ (T : List ℕ), T.Sublist (others.map Prod.fst) → T.length = rem →
      ∀ y : ℕ, (vmask &&& maskList18 T).testBit y = true →
        (triMask18 (foldOrListP6 T d01) (foldOrListP6 T d02) (foldOrListP6 T d03)
          (foldOrListP6 T d12) (foldOrListP6 T d13) (foldOrListP6 T d23)).testBit y = true
  | _, 0, d01, d02, d03, d12, d13, d23, vmask, _, hchk, T, _, hlen, y, hy => by
      have hT : T = [] := List.eq_nil_of_length_eq_zero hlen
      subst hT
      simp only [checkQ23DFS18, beq_iff_eq] at hchk
      simp only [foldOrListP6]
      have hyv : vmask.testBit y = true := (Bool.and_eq_true _ _ |>.mp (Nat.testBit_and .. ▸ hy)).1
      have htb := congrArg (fun m => m.testBit y) hchk
      rw [Nat.testBit_and, hyv, Bool.and_true] at htb
      exact htb
  | [], r + 1, _, _, _, _, _, _, _, _, _, T, hsub, hlen, _, _ => by
      have hT := List.sublist_nil.mp hsub; subst hT; simp at hlen
  | (v, mv) :: rest, r + 1, d01, d02, d03, d12, d13, d23, vmask, hmv, hchk, T, hsub, hlen, y, hy => by
      have hv_eq : mv = maskZero18 v := hmv (v, mv) (List.mem_cons_self ..)
      have hrest_mv : ∀ p ∈ rest, p.2 = maskZero18 p.1 := fun p hp => hmv p (List.mem_cons_of_mem _ hp)
      unfold checkQ23DFS18 at hchk
      split_ifs at hchk with hearly
      · rw [beq_iff_eq] at hearly
        have hyv : vmask.testBit y = true := (Bool.and_eq_true _ _ |>.mp (Nat.testBit_and .. ▸ hy)).1
        have htb := congrArg (fun m => m.testBit y) hearly
        rw [Nat.testBit_and, hyv, Bool.and_true] at htb
        exact triMask18_foldOrList_mono T d01 d02 d03 d12 d13 d23 y htb
      · simp only [Bool.and_eq_true] at hchk
        simp only [List.map_cons] at hsub
        cases hsub with
        | cons _ hsub' =>
            exact checkQ23DFS18_sound rest (r + 1) d01 d02 d03 d12 d13 d23 vmask hrest_mv hchk.2 T hsub' hlen y hy
        | cons_cons _ hsub' =>
            rename_i T'
            have hlen' : T'.length = r := by simp at hlen; omega
            have hy' : ((vmask &&& mv) &&& maskList18 T').testBit y = true := by
              rw [hv_eq]
              simp only [maskList18, Nat.testBit_and, Bool.and_eq_true] at hy ⊢
              exact ⟨⟨hy.1, hy.2.2⟩, hy.2.1⟩
            exact checkQ23DFS18_sound rest r
              (foldOrP6 v d01) (foldOrP6 v d02) (foldOrP6 v d03)
              (foldOrP6 v d12) (foldOrP6 v d13) (foldOrP6 v d23)
              (vmask &&& mv) hrest_mv hchk.1 T' hsub' hlen' y hy'

private def checkQ23Pair18 (a b : ℕ) : Bool :=
  let m_ab := maskZero18 a &&& maskZero18 b
  let t00 := tt18LowVal &&& m_ab
  let t10 := (tt18LowVal >>> (1 <<< a)) &&& m_ab
  let t01 := (tt18LowVal >>> (1 <<< b)) &&& m_ab
  let t11 := (tt18LowVal >>> ((1 <<< a) + (1 <<< b))) &&& m_ab
  let others := ((List.range 18).filter fun v => v != a && v != b).map fun v => (v, maskZero18 v)
  checkQ23DFS18 others 4 (t00 ^^^ t10) (t00 ^^^ t01) (t00 ^^^ t11) (t10 ^^^ t01) (t10 ^^^ t11) (t01 ^^^ t11) m_ab

private def checkQ23Row18 (a : ℕ) : Bool :=
  (List.range 18).all fun b => !(a < b) || checkQ23Pair18 a b

private theorem checkQ23Row18_0  : checkQ23Row18 0  = true := by decide +kernel
private theorem checkQ23Row18_1  : checkQ23Row18 1  = true := by decide +kernel
private theorem checkQ23Row18_2  : checkQ23Row18 2  = true := by decide +kernel
private theorem checkQ23Row18_3  : checkQ23Row18 3  = true := by decide +kernel
private theorem checkQ23Row18_4  : checkQ23Row18 4  = true := by decide +kernel
private theorem checkQ23Row18_5  : checkQ23Row18 5  = true := by decide +kernel
private theorem checkQ23Row18_6  : checkQ23Row18 6  = true := by decide +kernel
private theorem checkQ23Row18_7  : checkQ23Row18 7  = true := by decide +kernel
private theorem checkQ23Row18_8  : checkQ23Row18 8  = true := by decide +kernel
private theorem checkQ23Row18_9  : checkQ23Row18 9  = true := by decide +kernel
private theorem checkQ23Row18_10 : checkQ23Row18 10 = true := by decide +kernel
private theorem checkQ23Row18_11 : checkQ23Row18 11 = true := by decide +kernel
private theorem checkQ23Row18_12 : checkQ23Row18 12 = true := by decide +kernel
private theorem checkQ23Row18_13 : checkQ23Row18 13 = true := by decide +kernel
private theorem checkQ23Row18_14 : checkQ23Row18 14 = true := by decide +kernel
private theorem checkQ23Row18_15 : checkQ23Row18 15 = true := by decide +kernel
private theorem checkQ23Row18_16 : checkQ23Row18 16 = true := by decide +kernel
private theorem checkQ23Row18_17 : checkQ23Row18 17 = true := by decide +kernel

private theorem checkQ23Pair18_all {a b : ℕ} (ha : a < 18) (hb : b < 18) (hab : a < b) :
    checkQ23Pair18 a b = true := by
  have hrow : checkQ23Row18 a = true := by
    interval_cases a
    · exact checkQ23Row18_0
    · exact checkQ23Row18_1
    · exact checkQ23Row18_2
    · exact checkQ23Row18_3
    · exact checkQ23Row18_4
    · exact checkQ23Row18_5
    · exact checkQ23Row18_6
    · exact checkQ23Row18_7
    · exact checkQ23Row18_8
    · exact checkQ23Row18_9
    · exact checkQ23Row18_10
    · exact checkQ23Row18_11
    · exact checkQ23Row18_12
    · exact checkQ23Row18_13
    · exact checkQ23Row18_14
    · exact checkQ23Row18_15
    · exact checkQ23Row18_16
    · exact checkQ23Row18_17
  have h1 := List.all_eq_true.mp hrow b (List.mem_range.mpr hb)
  simpa [hab] using h1

private def assignList18 : (S : List ℕ) → (Fin S.length → Bool) → (Fin 18 → Bool) → (Fin 18 → Bool)
  | [], _, baseFn => baseFn
  | a :: rest, y, baseFn =>
      fun t => if t.val = a then y ⟨0, Nat.zero_lt_succ _⟩
        else assignList18 rest (fun k => y k.succ) baseFn t

private theorem assignList18_getElem :
    ∀ (S : List ℕ) (_hnodup : S.Nodup) (y : Fin S.length → Bool) (baseFn : Fin 18 → Bool)
      (k : Fin S.length) (t : Fin 18),
      t.val = S[k.val] → assignList18 S y baseFn t = y k
  | [], _, _, _, k, _, _ => Fin.elim0 k
  | a :: rest, hnodup, y, baseFn, k, t, ht => by
      cases k using Fin.cases with
      | zero => simp only [assignList18, Fin.val_zero, List.getElem_cons_zero] at ht ⊢; simp [ht]
      | succ k' =>
          have ha_not : a ∉ rest := (List.nodup_cons.mp hnodup).1
          have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnodup).2
          have hmem : rest[k'.val] ∈ rest := List.getElem_mem _
          have hne : t.val ≠ a := by
            simp only [Fin.val_succ, List.getElem_cons_succ] at ht
            intro heq; rw [ht] at heq; exact ha_not (heq ▸ hmem)
          simp only [assignList18, hne, ↓reduceIte]
          exact assignList18_getElem rest hrest_nd (fun j => y j.succ) baseFn k' t ht

private theorem assignList18_not_mem :
    ∀ (S : List ℕ) (y : Fin S.length → Bool) (baseFn : Fin 18 → Bool) (t : Fin 18),
      t.val ∉ S → assignList18 S y baseFn t = baseFn t
  | [], _, _, _, _ => rfl
  | a :: rest, y, baseFn, t, hnot => by
      have hne : t.val ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
      have hnot' : t.val ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
      simp only [assignList18, hne, ↓reduceIte]
      exact assignList18_not_mem rest (fun k => y k.succ) baseFn t hnot'

private theorem assignList18_range18 (y : Fin (List.range 18).length → Bool) (baseFn : Fin 18 → Bool) :
    assignList18 (List.range 18) y baseFn = fun t => y ⟨t.val, by simp⟩ := by
  funext t
  have h1 := assignList18_getElem (List.range 18) List.nodup_range y baseFn ⟨t.val, by simp⟩ t (by simp)
  exact h1

private theorem assignList18_eraseIdx
    (S : List ℕ) {m : ℕ} (hlen : S.length = m + 1) (hnodup : S.Nodup)
    (hlt : ∀ a ∈ S, a < 18) (baseFn : Fin 18 → Bool) (i : Fin (m + 1)) (b : Bool) (y : Fin m → Bool) :
    assignList18 S ((i.insertNth b y) ∘ Fin.cast hlen) baseFn =
      assignList18 (S.eraseIdx i.val)
        (y ∘ Fin.cast (by rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega))
        (Function.update baseFn ⟨S[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩ b) := by
  have hlen_e : (S.eraseIdx i.val).length = m := by
    rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega
  have hnd_e : (S.eraseIdx i.val).Nodup := hnodup.sublist (List.eraseIdx_sublist _ _)
  funext t
  by_cases htS : t.val ∈ S
  · obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp htS
    rw [assignList18_getElem S hnodup _ baseFn ⟨k, hk_lt⟩ t hk_eq.symm]
    simp only [Function.comp_apply, Fin.cast_mk]
    by_cases hki : (⟨k, by omega⟩ : Fin (m + 1)) = i
    · have hk_eq_i : k = i.val := congrArg Fin.val hki
      rw [hki, Fin.insertNth_apply_same]
      have hnot_e : t.val ∉ S.eraseIdx i.val := by
        intro hmem
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
        rw [List.getElem_eraseIdx] at hj_eq
        split_ifs at hj_eq with hji
        · have h1 := (List.Nodup.getElem_inj_iff hnodup).mp (hj_eq.trans hk_eq.symm)
          omega
        · have h1 := (List.Nodup.getElem_inj_iff hnodup).mp (hj_eq.trans hk_eq.symm)
          omega
      rw [assignList18_not_mem _ _ _ t hnot_e]
      have hteq : t = ⟨S[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩ := Fin.ext (by simpa [hk_eq_i] using hk_eq.symm)
      simp [hteq]
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hki
      rw [← hj, Fin.insertNth_apply_succAbove]
      have hj_get : t.val = (S.eraseIdx i.val)[j.val]'(by omega) := by
        rw [List.getElem_eraseIdx]
        have hval : (i.succAbove j).val = k := congrArg Fin.val hj
        by_cases hji : j.val < i.val
        · have h1 : (i.succAbove j).val = j.val :=
            congrArg Fin.val (Fin.succAbove_of_castSucc_lt i j hji)
          have hkj : k = j.val := hval.symm.trans h1
          simp only [hji, ↓reduceDIte]
          rw [← hk_eq]; congr 1
        · have h1 : (i.succAbove j).val = j.val + 1 :=
            congrArg Fin.val (Fin.succAbove_of_le_castSucc i j (Nat.le_of_not_lt hji))
          have hkj : k = j.val + 1 := hval.symm.trans h1
          simp only [hji, ↓reduceDIte]
          rw [← hk_eq]; congr 1
      rw [assignList18_getElem (S.eraseIdx i.val) hnd_e _ _ ⟨j.val, by omega⟩ t hj_get]
      rfl
  · have hnot_e : t.val ∉ S.eraseIdx i.val := fun h => htS ((List.eraseIdx_sublist _ _).subset h)
    have hne : t ≠ ⟨S[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩ := fun h =>
      htS (by rw [congrArg Fin.val h]; exact List.getElem_mem _)
    rw [assignList18_not_mem S _ baseFn t htS, assignList18_not_mem _ _ _ t hnot_e,
      Function.update_of_ne hne]

private def subFn18Sized {m : ℕ} (S : List ℕ) (hlen : S.length = m) (baseFn : Fin 18 → Bool) :
    (Fin m → Bool) → Bool :=
  fun y => isValidSecpXNat (decodeNat (assignList18 S (y ∘ Fin.cast hlen) baseFn))

private theorem subFn18Sized_restrict {m : ℕ} (S : List ℕ) (hlen : S.length = m + 1)
    (hnodup : S.Nodup) (hlt : ∀ a ∈ S, a < 18) (baseFn : Fin 18 → Bool)
    (i : Fin (m + 1)) (b : Bool) :
    restrictFn (subFn18Sized S hlen baseFn) i b =
      subFn18Sized (S.eraseIdx i.val)
        (by rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega)
        (Function.update baseFn ⟨S[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩ b) := by
  funext y; unfold restrictFn subFn18Sized
  rw [assignList18_eraseIdx S hlen hnodup hlt baseFn i b y]

/-- Every `6`-dimensional subcube of `Low18` (`[0, 262143]`) satisfies **`HasQ23`**! -/
private theorem secp256k1_low18_dim6_hasQ23 (S : List ℕ) (hlen : S.length = 6)
    (hpw : S.Pairwise (· < ·)) (hlt : ∀ a ∈ S, a < 18) (baseFn : Fin 18 → Bool) :
    HasQ23 (subFn18Sized S hlen baseFn) := by
  have hnd : S.Nodup := hpw.imp ne_of_lt
  have hlt_case : ∀ (i j : Fin 6), i.val < j.val →
      ∃ (p₁ p₂ p₃ : Bool × Bool),
        (∃ x, subFn18Sized S hlen baseFn (Function.update (Function.update x i p₁.1) j p₁.2) ≠
              subFn18Sized S hlen baseFn (Function.update (Function.update x i p₂.1) j p₂.2)) ∧
        (∃ x, subFn18Sized S hlen baseFn (Function.update (Function.update x i p₁.1) j p₁.2) ≠
              subFn18Sized S hlen baseFn (Function.update (Function.update x i p₃.1) j p₃.2)) ∧
        (∃ x, subFn18Sized S hlen baseFn (Function.update (Function.update x i p₂.1) j p₂.2) ≠
              subFn18Sized S hlen baseFn (Function.update (Function.update x i p₃.1) j p₃.2)) := by
    intro i j hij
    let a := S[i.val]'(by omega)
    let b := S[j.val]'(by omega)
    have ha18 : a < 18 := hlt a (List.getElem_mem _)
    have hb18 : b < 18 := hlt b (List.getElem_mem _)
    have hab : a < b := List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hij
    let T := S.filter fun v => v != a && v != b
    have hT_sub_S : T.Sublist S := List.filter_sublist
    have hT_pw : T.Pairwise (· < ·) := hpw.sublist hT_sub_S
    have hT_nd : T.Nodup := hT_pw.imp ne_of_lt
    have hT_lt : ∀ v ∈ T, v < 18 := fun v hv => hlt v (hT_sub_S.subset hv)
    have hT_sub_others : T.Sublist ((List.range 18).filter fun v => v != a && v != b) :=
      (sublist_range_of_pairwise_lt S 18 hpw hlt).filter _
    have hT_len : T.length = 4 := by
      have ha_in : a ∈ S := List.getElem_mem _
      have hb_in : b ∈ S := List.getElem_mem _
      have hab_ne : a ≠ b := ne_of_lt hab
      have hcard_S : S.toFinset.card = 6 := by rw [List.toFinset_card_of_nodup hnd, hlen]
      have hcard_T : T.toFinset.card = T.length := List.toFinset_card_of_nodup hT_nd
      have heq_fs : T.toFinset = (S.toFinset.erase a).erase b := by
        ext v; simp [T, Finset.mem_erase, and_comm, and_assoc]
      rw [← hcard_T, heq_fs, Finset.card_erase_of_mem, Finset.card_erase_of_mem, hcard_S]
      · exact List.mem_toFinset.mpr ha_in
      · exact Finset.mem_erase.mpr ⟨hab_ne.symm, List.mem_toFinset.mpr hb_in⟩
    let y0 : ℕ := decodeNat (fun t : Fin 18 => if t.val ∈ S then false else baseFn t)
    have hy0_lt : y0 < 262144 := low18_decodeNat_lt _
    have hy0_tb : ∀ t : Fin 18, y0.testBit t.val = (if t.val ∈ S then false else baseFn t) := fun t => by
      have h := congrFun (encodeNat_decodeNat_w (fun t : Fin 18 => if t.val ∈ S then false else baseFn t)) t
      simpa [encodeNat, y0] using h
    have hy0_S : ∀ v ∈ S, y0.testBit v = false := fun v hv => by
      have h := hy0_tb ⟨v, hlt v hv⟩; simp [hv] at h; exact h
    have hy0_vmask : ((maskZero18 a &&& maskZero18 b) &&& maskList18 T).testBit y0 = true := by
      rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
        testBit_maskZero18 a ha18 y0, testBit_maskZero18 b hb18 y0,
        testBit_maskList18 T hT_lt y0]
      exact ⟨⟨by simp [hy0_lt, hy0_S a (List.getElem_mem _)], by simp [hy0_lt, hy0_S b (List.getElem_mem _)]⟩,
        hy0_lt, fun v hv => hy0_S v (hT_sub_S.subset hv)⟩
    have hchk := checkQ23Pair18_all ha18 hb18 hab
    unfold checkQ23Pair18 at hchk
    have hT_sub_map : T.Sublist ((((List.range 18).filter fun v => v != a && v != b).map fun v => (v, maskZero18 v)).map Prod.fst) := by
      have hmap : (((List.range 18).filter fun v => v != a && v != b).map fun v => (v, maskZero18 v)).map Prod.fst =
          ((List.range 18).filter fun v => v != a && v != b) := by
        rw [List.map_map]; simp [Function.comp_def]
      rw [hmap]; exact hT_sub_others
    have htri := checkQ23DFS18_sound _ 4 _ _ _ _ _ _ _
      (fun p hp => by rcases List.mem_map.mp hp with ⟨v, _, rfl⟩; rfl) hchk T hT_sub_map hT_len y0 hy0_vmask
    let m_ab := maskZero18 a &&& maskZero18 b
    let tSlice : Bool × Bool → ℕ := fun p =>
      (tt18LowVal >>> ((if p.1 then 1 <<< a else 0) + (if p.2 then 1 <<< b else 0))) &&& m_ab
    have hs00 : tt18LowVal &&& m_ab = tSlice (false, false) := by
      simp [tSlice]
    have hs10 : (tt18LowVal >>> (1 <<< a)) &&& m_ab = tSlice (true, false) := by
      simp [tSlice]
    have hs01 : (tt18LowVal >>> (1 <<< b)) &&& m_ab = tSlice (false, true) := by
      simp [tSlice]
    have hs11 : (tt18LowVal >>> ((1 <<< a) + (1 <<< b))) &&& m_ab = tSlice (true, true) := by
      simp [tSlice]
    have hwit : ∀ (p q : Bool × Bool) {t1 t2 : ℕ}, t1 = tSlice p → t2 = tSlice q →
        (foldOrListP6 T (t1 ^^^ t2)).testBit y0 = true →
        ∃ x : Fin 6 → Bool,
          subFn18Sized S hlen baseFn (Function.update (Function.update x i p.1) j p.2) ≠
          subFn18Sized S hlen baseFn (Function.update (Function.update x i q.1) j q.2) := by
      intro p q t1 t2 ht1 ht2 hf
      rw [ht1, ht2] at hf
      obtain ⟨z, hz_agree, hdz⟩ :=
        (testBit_foldOrListP6 T _ y0 hT_nd (fun v hv => hy0_S v (hT_sub_S.subset hv))).mp hf
      simp only [tSlice, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight] at hdz
      have hmab : m_ab.testBit z = true := by
        cases h : m_ab.testBit z <;> [simp [h] at hdz; rfl]
      simp only [hmab, Bool.and_true] at hdz
      dsimp only [m_ab] at hmab
      rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskZero18 a ha18 z,
        testBit_maskZero18 b hb18 z] at hmab
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hmab
      have hz_lt : z < 262144 := hmab.1.1
      have hza : z.testBit a = false := hmab.1.2
      have hzb : z.testBit b = false := hmab.2.2
      let x : Fin 6 → Bool := fun idx => z.testBit (S[idx.val]'(by omega))
      refine ⟨x, ?_⟩
      have heval_p : ∀ r : Bool × Bool,
          decodeNat (assignList18 S ((Function.update (Function.update x i r.1) j r.2) ∘ Fin.cast hlen) baseFn) =
            ((if r.1 then 1 <<< a else 0) + (if r.2 then 1 <<< b else 0)) + z := by
        intro r
        have h1 : (if r.1 then 1 <<< a else 0) + (if r.2 then 1 <<< b else 0) + z =
            (z ||| (if r.1 then 1 <<< a else 0)) ||| (if r.2 then 1 <<< b else 0) := by
          have hp_a : (1 <<< a) = 2 ^ a := by simp [Nat.shiftLeft_eq]
          have hp_b : (1 <<< b) = 2 ^ b := by simp [Nat.shiftLeft_eq]
          cases r.1 <;> cases r.2
          · simp
          · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.or_zero]
            rw [Nat.add_comm, hp_b, nat_add_two_pow_eq_or hzb, hp_b]
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.or_zero]
            rw [Nat.add_comm, hp_a, nat_add_two_pow_eq_or hza, hp_a]
          · simp only [↓reduceIte]
            have h1' : z + 2 ^ a = z ||| 2 ^ a := by rw [nat_add_two_pow_eq_or hza, hp_a]
            have hzb' : (z ||| 2 ^ a).testBit b = false := by
              rw [Nat.testBit_or, Nat.testBit_two_pow]; simp [hzb, ne_of_lt hab]
            have h2' : (z ||| 2 ^ a) + 2 ^ b = (z ||| 2 ^ a) ||| 2 ^ b := by
              rw [nat_add_two_pow_eq_or hzb', hp_b]
            rw [hp_a, hp_b, show 2 ^ a + 2 ^ b + z = (z + 2 ^ a) + 2 ^ b by omega, h1', h2']
        have hsum_lt : ((if r.1 then 1 <<< a else 0) + (if r.2 then 1 <<< b else 0)) + z < 262144 := by
          rw [h1]
          change ((z ||| (if r.1 then 1 <<< a else 0)) ||| (if r.2 then 1 <<< b else 0)) < 2 ^ 18
          refine Nat.or_lt_two_pow (Nat.or_lt_two_pow hz_lt ?_) ?_
          · cases r.1 <;> [exact Nat.two_pow_pos 18; (rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) ha18)]
          · cases r.2 <;> [exact Nat.two_pow_pos 18; (rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) hb18)]
        have hbits_eq : assignList18 S ((Function.update (Function.update x i r.1) j r.2) ∘ Fin.cast hlen) baseFn =
            encodeNat 18 (((if r.1 then 1 <<< a else 0) + (if r.2 then 1 <<< b else 0)) + z) := by
          rw [h1]; funext t
          have hrhs : encodeNat 18 ((z ||| (if r.1 then 1 <<< a else 0)) ||| (if r.2 then 1 <<< b else 0)) t =
              if t.val = a then r.1 else if t.val = b then r.2 else z.testBit t.val := by
            unfold encodeNat; rw [Nat.testBit_or, Nat.testBit_or]
            have hbit (c : Bool) (v : ℕ) :
                (if c then 1 <<< v else 0).testBit t.val = (decide (v = t.val) && c) := by
              cases c
              · simp
              · simp only [↓reduceIte, one_shiftLeft_eq_pow, Nat.testBit_two_pow, Bool.and_true]
            rw [hbit, hbit]
            by_cases hta : t.val = a
            · simp [hta, hza, ne_of_gt hab]
            · by_cases htb : t.val = b
              · rw [ite_eq_right hta, ite_eq_left htb]; simp [htb, hzb, ne_of_lt hab]
              · simp [hta, htb, Ne.symm hta, Ne.symm htb]
          rw [hrhs]
          by_cases htS : t.val ∈ S
          · obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp htS
            rw [assignList18_getElem S hnd _ baseFn ⟨k, hk_lt⟩ t hk_eq.symm]
            simp only [Function.comp_apply, Fin.cast_mk]
            by_cases hkj : (⟨k, by omega⟩ : Fin 6) = j
            · have htb : t.val = b := hk_eq.symm.trans (congrArg (fun idx : Fin 6 => S[idx.val]'(by omega)) hkj)
              simp [hkj, htb, ne_of_gt hab]
            · by_cases hki : (⟨k, by omega⟩ : Fin 6) = i
              · have hta : t.val = a := hk_eq.symm.trans (congrArg (fun idx : Fin 6 => S[idx.val]'(by omega)) hki)
                have hij_ne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
                simp [hki, hta, hij_ne]
              · have hta : t.val ≠ a := fun h => hki (Fin.ext (by
                  have h1' : S[k]'hk_lt = S[i.val]'(by omega) := hk_eq.trans h
                  exact (List.Nodup.getElem_inj_iff hnd).mp h1'))
                have htb : t.val ≠ b := fun h => hkj (Fin.ext (by
                  have h1' : S[k]'hk_lt = S[j.val]'(by omega) := hk_eq.trans h
                  exact (List.Nodup.getElem_inj_iff hnd).mp h1'))
                simp [hkj, hki, hta, htb, x, hk_eq]
          · rw [assignList18_not_mem S _ baseFn t htS]
            have hta : t.val ≠ a := fun h => htS (h ▸ List.getElem_mem _)
            have htb : t.val ≠ b := fun h => htS (h ▸ List.getElem_mem _)
            have ht_notT : t.val ∉ T := fun h => htS (hT_sub_S.subset h)
            simp only [hta, htb, ↓reduceIte]
            rw [hz_agree t.val ht_notT, hy0_tb t]; simp [htS]
        rw [hbits_eq, decodeNat_encodeNat 18 _ hsum_lt]
      have hlt_p : ((if p.1 then 1 <<< a else 0) + (if p.2 then 1 <<< b else 0)) + z < 262144 := by
        rw [← heval_p p]; exact low18_decodeNat_lt _
      have hlt_q : ((if q.1 then 1 <<< a else 0) + (if q.2 then 1 <<< b else 0)) + z < 262144 := by
        rw [← heval_p q]; exact low18_decodeNat_lt _
      unfold subFn18Sized
      rw [heval_p p, heval_p q, ← tt18LowVal_testBit_eq_nat _ hlt_p, ← tt18LowVal_testBit_eq_nat _ hlt_q]
      intro heq; rw [heq, Bool.xor_self] at hdz; cases hdz
    simp only [triMask18, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at htri
    rcases htri with ((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨(false, false), (true, false), (false, true),
        hwit _ _ hs00 hs10 h1, hwit _ _ hs00 hs01 h2, hwit _ _ hs10 hs01 h3⟩
    · exact ⟨(false, false), (true, false), (true, true),
        hwit _ _ hs00 hs10 h1, hwit _ _ hs00 hs11 h2, hwit _ _ hs10 hs11 h3⟩
    · exact ⟨(false, false), (false, true), (true, true),
        hwit _ _ hs00 hs01 h1, hwit _ _ hs00 hs11 h2, hwit _ _ hs01 hs11 h3⟩
    · exact ⟨(true, false), (false, true), (true, true),
        hwit _ _ hs10 hs01 h1, hwit _ _ hs10 hs11 h2, hwit _ _ hs01 hs11 h3⟩
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
  · exact hlt_case i j hlt'
  · obtain ⟨p₁, p₂, p₃, h12, h13, h23⟩ := hlt_case j i hgt'
    have hsw : ∀ (x : Fin 6 → Bool) (p : Bool × Bool),
        Function.update (Function.update x j p.1) i p.2 =
        Function.update (Function.update x i p.2) j p.1 := fun x p =>
      Function.update_comm (Ne.symm hij) p.1 p.2 x
    refine ⟨(p₁.2, p₁.1), (p₂.2, p₂.1), (p₃.2, p₃.1), ?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := h12; exact ⟨x, by simpa only [hsw] using hx⟩
    · obtain ⟨x, hx⟩ := h13; exact ⟨x, by simpa only [hsw] using hx⟩
    · obtain ⟨x, hx⟩ := h23; exact ⟨x, by simpa only [hsw] using hx⟩

private theorem hasQ23_of_forall_restrict {n : ℕ} (hn : 3 ≤ n) {f : (Fin (n + 1) → Bool) → Bool}
    (hrec : ∀ (i : Fin (n + 1)) (c : Bool), HasQ23 (restrictFn f i c)) : HasQ23 f := by
  intro i j hij
  have hex_k : ∃ k : Fin (n + 1), k ≠ i ∧ k ≠ j := by
    let T : Finset (Fin (n + 1)) := {i, j}
    have hlt : T.card < (Finset.univ : Finset (Fin (n + 1))).card := by
      have h1 : T.card ≤ 2 := Finset.card_le_two
      have h2 : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
      omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨k, hk.1, hk.2⟩
  obtain ⟨k, hki, hkj⟩ := hex_k
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hki.symm
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hkj.symm
  have hij' : i' ≠ j' := fun h => hij (by rw [← hi', ← hj', h])
  obtain ⟨p₁, p₂, p₃, ⟨x₁₂, h₁₂⟩, ⟨x₁₃, h₁₃⟩, ⟨x₂₃, h₂₃⟩⟩ := hrec k false i' j' hij'
  have hlins : ∀ (x : Fin n → Bool) (a b : Bool),
      restrictFn f k false (Function.update (Function.update x i' a) j' b) =
        f (Function.update (Function.update (k.insertNth false x) i a) j b) := by
    intro x a b; unfold restrictFn; congr 1; funext t
    by_cases htk : t = k
    · subst htk; simp [hki, hkj]
    · obtain ⟨t', rfl⟩ := Fin.exists_succAbove_eq htk
      rw [Fin.insertNth_apply_succAbove]
      by_cases htj : t' = j'
      · subst htj; simp [hj']
      · have htj2 : k.succAbove t' ≠ j := fun h => htj (Fin.succAbove_right_injective (h.trans hj'.symm))
        by_cases hti : t' = i'
        · subst hti; simp [hi', htj, hij]
        · have hti2 : k.succAbove t' ≠ i := fun h => hti (Fin.succAbove_right_injective (h.trans hi'.symm))
          simp [htj, htj2, hti, hti2]
  exact ⟨p₁, p₂, p₃,
    ⟨k.insertNth false x₁₂, by rwa [← hlins, ← hlins]⟩,
    ⟨k.insertNth false x₁₃, by rwa [← hlins, ← hlins]⟩,
    ⟨k.insertNth false x₂₃, by rwa [← hlins, ← hlins]⟩⟩

private theorem secp256k1_low18_level_ge6_hasAllQ23 :
    ∀ (d : ℕ) (S : List ℕ) (hlen : S.length = 6 + d)
      (_hpw : S.Pairwise (· < ·)) (_hlt : ∀ a ∈ S, a < 18) (baseFn : Fin 18 → Bool),
      HasAllQ23DownTo 6 (subFn18Sized S hlen baseFn)
  | 0, S, hlen, hpw, hlt, baseFn =>
      HasAllQ23DownTo.base (secp256k1_low18_dim6_hasQ23 S hlen hpw hlt baseFn)
  | d + 1, S, hlen, hpw, hlt, baseFn => by
      have hnd : S.Nodup := hpw.imp ne_of_lt
      have hrec : ∀ (i : Fin (6 + d + 1)) (c : Bool),
          HasAllQ23DownTo 6 (restrictFn (subFn18Sized S hlen baseFn) i c) := fun i c => by
        rw [subFn18Sized_restrict S hlen hnd hlt baseFn i c]
        exact secp256k1_low18_level_ge6_hasAllQ23 d (S.eraseIdx i.val)
          (by rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega)
          (hpw.sublist (List.eraseIdx_sublist _ _))
          (fun a ha => hlt a ((List.eraseIdx_sublist _ _).subset ha)) _
      exact HasAllQ23DownTo.step (Nat.le_add_right 6 d)
        (hasQ23_of_forall_restrict (by exact Nat.le_trans (by decide : 3 ≤ 6) (Nat.le_add_right 6 d))
          (fun i c => (hrec i c).hasQ23)) hrec

/-- **`HasAllQ23DownTo 6` on `low18SecpFn` (all `76,038,144` dim-6 subcubes certified `HasQ23`!):** -/
theorem secp256k1_low18_hasAllQ23DownTo_6 : HasAllQ23DownTo 6 low18SecpFn := by
  have h := secp256k1_low18_level_ge6_hasAllQ23 12 (List.range 18) (by simp)
    List.pairwise_lt_range (fun a ha => List.mem_range.mp ha) (fun _ => false)
  have hfun : subFn18Sized (List.range 18) (by simp) (fun _ => false) = low18SecpFn := by
    funext x; unfold subFn18Sized low18SecpFn; rw [assignList18_range18]; rfl
  rwa [hfun] at h

/-- **Weighted `(3, 2; 6)` Floor on `low18SecpFn` (`84 ≤ 3 * #XOR + 2 * #AND`):** -/
theorem secp256k1_low18_b2_weighted32_ge_84 (b : Bool) (C : B2Circuit 18 1)
    (hcomp : ∀ x : Fin 18 → Bool, C.eval x 0 = xor b (low18SecpFn x)) :
    84 ≤ b2CircuitWeighted32 C := by
  have h := b2_weighted32_ge_of_hasAllQ23DownTo (r := 6) (by decide)
    secp256k1_low18_hasAllQ23DownTo_6 b C hcomp
  omega

/-! ### 1D. Headline Curve-Check Breakthroughs (`B_2 ≥ 272`, `U_2 ≥ 280 / 288`, Profile v4) -/

private def topZero238 : Fin 238 → Bool := fun _ => false

private theorem decodeNat_topZero238 : decodeNat topZero238 = 0 := by
  unfold decodeNat topZero238; simp

/-- **NEW FULL-`B_2` CURVE-CHECK BREAKTHROUGH (`272 ≤ C.size`, `+4` Full-`B_2` Gates Past `CurveCheckPush6`'s `268`!):**
Eliminates `≥ 238` gates via `b2_restrict_top_const_eliminates_ge` (fixing top 238 bits to `false`),
then combines `84 ≤ 3 * C18.linearGateCount + 2 * C18.nonlinearGateCount` with `17 ≤ C18.nonlinearGateCount`
(`anfDegree(Low18) = 18`) to force `101 ≤ 3 * C18.size`, i.e., `34 ≤ C18.size`, hence **`272 ≤ C.size`**! -/
theorem secp256k1_isValidSecpX_b2_size_ge_272 (b : Bool) (C : B2Circuit 256 1)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (isValidSecpXBool xb)) :
    272 ≤ C.size := by
  have hsupp_univ : C.program.wireSupport (C.outputs 0) = Finset.univ := by
    have h := secp256k1_isValidSecpX_b2_inputSupport_eq_univ b C hcomp
    simpa [B2Circuit.inputSupport] using h
  have hsupp_top : ∀ t : Fin 238, (⟨18 + t.val, by omega⟩ : Fin (18 + 238)) ∈
      C.program.wireSupport (C.outputs 0) := fun t => by
    rw [hsupp_univ]; exact Finset.mem_univ _
  let S := b2SimplifyProgram (inMapTopConst 18 238 topZero238) C.program
  have hS_sound : ∀ x : Fin 18 → Bool,
      (S.env (C.outputs 0)).eval S.program x = xor b (low18SecpFn x) := by
    intro x
    have h1 := b2SimplifyProgramOv_sound (inMapTopConst 18 238 topZero238) (fun _ => none) C.program x
      (fun _ _ h => by cases h) (C.outputs 0)
    rw [inMapTopConst_eval] at h1
    have h2 := hcomp (padTopConst topZero238 x)
    unfold B2Circuit.eval isValidSecpXBool at h2
    rw [decodeNat_padTopConst, decodeNat_topZero238] at h2
    change (S.env (C.outputs 0)).eval S.program x = _ at h1
    simpa [low18SecpFn] using h1.trans h2
  cases hout : S.env (C.outputs 0) with
  | const c =>
      exfalso
      obtain ⟨x, y, hxy⟩ := secp256k1_low18_hasAllQ23DownTo_6.nonconst (by decide)
      have hx := hS_sound x; rw [hout] at hx; have hy := hS_sound y; rw [hout] at hy
      simp only [B2SymWire.eval] at hx hy; exact hxy (bool_xor_inj (hx.symm.trans hy))
  | wire neg w' =>
      have helim : 238 + S.size ≤ C.size :=
        b2_restrict_top_const_eliminates_ge (m := 18) (k := 238) topZero238 C.program (C.outputs 0) hsupp_top hout
      let C18 : B2Circuit 18 1 := ⟨S.size, S.program, fun _ => w'⟩
      have hC18_comp : ∀ x : Fin 18 → Bool, C18.eval x 0 = xor (xor b neg) (low18SecpFn x) := by
        intro x; have h1 := hS_sound x; rw [hout] at h1; simp only [B2SymWire.eval] at h1
        change S.program.trace x w' = _
        have h2 := (bool_xor_eq_iff neg (S.program.trace x w') _).mp h1
        rw [h2]; cases b <;> cases neg <;> cases low18SecpFn x <;> rfl
      have h84 := secp256k1_low18_b2_weighted32_ge_84 (xor b neg) C18 hC18_comp
      have h17 := secp256k1_low18_b2_nonlinear_ge_17 (xor b neg) C18 hC18_comp
      have hsum := C18.linear_add_nonlinear_le_size
      unfold b2CircuitWeighted32 b2ProgWeighted32 at h84
      unfold B2Circuit.linearGateCount B2Circuit.nonlinearGateCount at h17 hsum
      change C18.program.linearGateCount + C18.program.nonlinearGateCount ≤ S.size at hsum
      omega

/-- **NEW ALL-AND-TYPE (`U_2`) BINARY-GATE BREAKTHROUGH ON `isValidSecpXBool` (`280 ≤ C.size`, `+5` Past `275`!):** -/
theorem secp256k1_isValidSecpX_b2_allAnd_size_ge_280 (b : Bool) (C : B2Circuit 256 1)
    (hall : ∀ u : Fin C.size, isAndTypeB2Op (C.program.lines u).op = true)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (isValidSecpXBool xb)) :
    280 ≤ C.size := by
  have hsupp_univ : C.program.wireSupport (C.outputs 0) = Finset.univ := by
    have h := secp256k1_isValidSecpX_b2_inputSupport_eq_univ b C hcomp
    simpa [B2Circuit.inputSupport] using h
  have hsupp_top : ∀ t : Fin 238, (⟨18 + t.val, by omega⟩ : Fin (18 + 238)) ∈
      C.program.wireSupport (C.outputs 0) := fun t => by
    rw [hsupp_univ]; exact Finset.mem_univ _
  let S := b2SimplifyProgram (inMapTopConst 18 238 topZero238) C.program
  have hS_sound : ∀ x : Fin 18 → Bool,
      (S.env (C.outputs 0)).eval S.program x = xor b (low18SecpFn x) := by
    intro x
    have h1 := b2SimplifyProgramOv_sound (inMapTopConst 18 238 topZero238) (fun _ => none) C.program x
      (fun _ _ h => by cases h) (C.outputs 0)
    rw [inMapTopConst_eval] at h1
    have h2 := hcomp (padTopConst topZero238 x)
    unfold B2Circuit.eval isValidSecpXBool at h2
    rw [decodeNat_padTopConst, decodeNat_topZero238] at h2
    change (S.env (C.outputs 0)).eval S.program x = _ at h1
    simpa [low18SecpFn] using h1.trans h2
  cases hout : S.env (C.outputs 0) with
  | const c =>
      exfalso
      obtain ⟨x, y, hxy⟩ := secp256k1_low18_hasAllQ23DownTo_6.nonconst (by decide)
      have hx := hS_sound x; rw [hout] at hx; have hy := hS_sound y; rw [hout] at hy
      simp only [B2SymWire.eval] at hx hy; exact hxy (bool_xor_inj (hx.symm.trans hy))
  | wire neg w' =>
      have helim : 238 + S.size ≤ C.size :=
        b2_restrict_top_const_eliminates_ge (m := 18) (k := 238) topZero238 C.program (C.outputs 0) hsupp_top hout
      let C18 : B2Circuit 18 1 := ⟨S.size, S.program, fun _ => w'⟩
      have hC18_all : ∀ u : Fin C18.size, isAndTypeB2Op (C18.program.lines u).op = true :=
        b2SimplifyProgramOv_allAndType (inMapTopConst 18 238 topZero238) (fun _ => none) C.program hall
      have hC18_lin0 : C18.linearGateCount = 0 := by
        unfold B2Circuit.linearGateCount B2Program.linearGateCount B2Program.linearGates
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have hl := (Finset.mem_filter.mp hu).2
        have ha := hC18_all u; unfold isAndTypeB2Op at ha; simp [hl] at ha
      have hC18_comp : ∀ x : Fin 18 → Bool, C18.eval x 0 = xor (xor b neg) (low18SecpFn x) := by
        intro x; have h1 := hS_sound x; rw [hout] at h1; simp only [B2SymWire.eval] at h1
        change S.program.trace x w' = _
        have h2 := (bool_xor_eq_iff neg (S.program.trace x w') _).mp h1
        rw [h2]; cases b <;> cases neg <;> cases low18SecpFn x <;> rfl
      have h84 := secp256k1_low18_b2_weighted32_ge_84 (xor b neg) C18 hC18_comp
      have hsum := C18.linear_add_nonlinear_le_size
      unfold b2CircuitWeighted32 b2ProgWeighted32 at h84
      unfold B2Circuit.linearGateCount at hC18_lin0
      unfold B2Circuit.linearGateCount B2Circuit.nonlinearGateCount at hsum
      change C18.program.linearGateCount + C18.program.nonlinearGateCount ≤ S.size at hsum
      omega

/-- **NEW RAW `U_2` BINARY-GATE BREAKTHROUGH ON `isValidSecpXBool` (`280 ≤ binaryGateCount C`, `+5` Past `275`!):** -/
theorem secp256k1_isValidSecpX_u2_binaryGateCount_ge_280 (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    280 ≤ binaryGateCount C := by
  let acc := boolProgramToB2Acc C.program
  have hsound : ∀ xb : Fin 256 → Bool, (acc.env (C.outputs 0)).eval acc.program xb = isValidSecpXBool xb :=
    fun xb => (boolProgramToB2Acc_sound C.program xb (C.outputs 0)).trans (hcomp xb)
  cases hout : acc.env (C.outputs 0) with
  | const c =>
      exfalso
      obtain ⟨x, y, hxy⟩ := secp256k1_low18_hasAllQ23DownTo_6.nonconst (by decide)
      have hx := hsound (padTopConst topZero238 x); rw [hout] at hx
      have hy := hsound (padTopConst topZero238 y); rw [hout] at hy
      simp only [B2SymWire.eval, isValidSecpXBool, decodeNat_padTopConst, decodeNat_topZero238] at hx hy
      exact hxy (by simpa [low18SecpFn] using hx.symm.trans hy)
  | wire neg w' =>
      let C' : B2Circuit 256 1 := ⟨acc.size, acc.program, fun _ => w'⟩
      have hC'_all : ∀ u : Fin C'.size, isAndTypeB2Op (C'.program.lines u).op = true :=
        boolProgramToB2Acc_allAndType C.program
      have hC'_comp : ∀ xb : Fin 256 → Bool, C'.eval xb 0 = xor neg (isValidSecpXBool xb) := fun xb => by
        have h1 := hsound xb; rw [hout] at h1; simp only [B2SymWire.eval] at h1
        change acc.program.trace xb w' = _
        exact (bool_xor_eq_iff neg (acc.program.trace xb w') _).mp h1
      exact le_trans (secp256k1_isValidSecpX_b2_allAnd_size_ge_280 neg C' hC'_all hC'_comp)
        (boolProgramToB2Acc_size_le C.program)

/-- **NEW RAW `U_2` TOTAL-SIZE BREAKTHROUGH ON `isValidSecpXBool` (`288 ≤ C.size`, `+5` Past `283`!):** -/
theorem secp256k1_isValidSecpX_u2_size_ge_288 (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    288 ≤ C.size := by
  have hbin := secp256k1_isValidSecpX_u2_binaryGateCount_ge_280 C hcomp
  have hnot := secp256k1_isValidSecpX_notGateCount_ge_8 C hcomp
  have hsum := binaryGateCount_add_notGateCount_le_size C
  omega

/-- **Upgraded Combined Full-`B_2` Silicon Profile v4 on Concrete `secp256k1` Curve Membership:**
`272 ≤ C.size ∧ 8 ≤ C.depth ∧ 17 ≤ C.nonlinearGateCount`! -/
theorem secp256k1_isValidSecpX_b2_full_profile_v4 (b : Bool) (C : B2Circuit 256 1)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (isValidSecpXBool xb)) :
    272 ≤ C.size ∧ 8 ≤ C.depth ∧ 17 ≤ C.nonlinearGateCount :=
  ⟨secp256k1_isValidSecpX_b2_size_ge_272 b C hcomp,
   (secp256k1_isValidSecpX_b2_depth_ge_8 b C hcomp).2,
   secp256k1_isValidSecpX_b2_nonlinear_ge_17 b C hcomp⟩

/-! ## Part 2: Exact 256-Bit `secp256k1` ECDLP Raw `U_2` Breakthrough (`785` Binary / `786` Total) -/

/-! ### 2A. Pure Combinatorics: Double-Counted Mantel & Convex-Quadratic Fiber Bounds -/

private theorem minMaxPairP8_comm {s : ℕ} (a b : Fin s) :
    minMaxPairP8 a b = minMaxPairP8 b a := by
  unfold minMaxPairP8
  split_ifs with h1 h2 h2
  · exfalso; exact lt_asymm h1 h2
  · rfl
  · rfl
  · have heq : a = b := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
    subst heq; rfl

private theorem minMaxPairP8_eq_of_lt {s : ℕ} {a b : Fin s} (h : a < b) :
    minMaxPairP8 a b = (a, b) := by
  unfold minMaxPairP8; simp [h]

private theorem p9_graph_mantel_aux {s : ℕ}
    (V : Finset (Fin s)) (E₁ E₂ : Finset (Fin s × Fin s))
    (hE21 : E₂ ⊆ E₁)
    (hE1V : ∀ p ∈ E₁, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2)
    (hno_tri : ∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, u ≠ v → u ≠ w → v ≠ w →
      minMaxPairP8 u v ∈ E₂ → minMaxPairP8 u w ∈ E₂ → minMaxPairP8 v w ∉ E₁) :
    2 * (E₁.card + E₂.card) ≤ V.card * V.card := by
  suffices h : ∀ n : ℕ, ∀ (V : Finset (Fin s)) (E₁ E₂ : Finset (Fin s × Fin s)),
      V.card = n → E₂ ⊆ E₁ →
      (∀ p ∈ E₁, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2) →
      (∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, u ≠ v → u ≠ w → v ≠ w →
        minMaxPairP8 u v ∈ E₂ → minMaxPairP8 u w ∈ E₂ → minMaxPairP8 v w ∉ E₁) →
      2 * (E₁.card + E₂.card) ≤ V.card * V.card from h V.card V E₁ E₂ rfl hE21 hE1V hno_tri
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro V E₁ E₂ hVn hE21 hE1V hno_tri
      by_cases hE2_em : E₂ = ∅
      · rw [hE2_em, Finset.card_empty, add_zero]
        have hdisj : Disjoint E₁ (E₁.image Prod.swap) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp2 with ⟨q, hq, hqp⟩
          have h1 := (hE1V p hp1).2.2
          have h2 := (hE1V q hq).2.2
          rw [← hqp] at h1
          exact lt_asymm h1 h2
        have hsub : E₁ ∪ E₁.image Prod.swap ⊆ V ×ˢ V := by
          intro p hp; rcases Finset.mem_union.mp hp with h1 | h2
          · exact Finset.mem_product.mpr ⟨(hE1V p h1).1, (hE1V p h1).2.1⟩
          · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
            exact Finset.mem_product.mpr ⟨(hE1V q hq).2.1, (hE1V q hq).1⟩
        have hcard_u := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective E₁ Prod.swap_injective,
          Finset.card_product] at hcard_u
        omega
      · obtain ⟨⟨u, v⟩, huv2⟩ := Finset.nonempty_iff_ne_empty.mpr hE2_em
        have huv1 : (u, v) ∈ E₁ := hE21 huv2
        obtain ⟨huV, hvV, huv_lt⟩ := hE1V (u, v) huv1
        have huv_ne : u ≠ v := ne_of_lt huv_lt
        let V' := (V.erase u).erase v
        have hv_in_eu : v ∈ V.erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, hvV⟩
        have hV'_card : V'.card + 2 = V.card := by
          have h1 : (V.erase u).card + 1 = V.card := Finset.card_erase_add_one huV
          have h2 : ((V.erase u).erase v).card + 1 = (V.erase u).card := Finset.card_erase_add_one hv_in_eu
          dsimp only [V']; omega
        let E₁' := E₁.filter fun p => p.1 ∈ V' ∧ p.2 ∈ V'
        let E₂' := E₂.filter fun p => p.1 ∈ V' ∧ p.2 ∈ V'
        have hih := ih V'.card (by omega) V' E₁' E₂' rfl
          (fun p hp => Finset.mem_filter.mpr ⟨hE21 (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
          (fun p hp => ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2, (hE1V p (Finset.mem_filter.mp hp).1).2.2⟩)
          (fun a ha b hb c hc hab hac hbc h2ab h2ac h1bc =>
            hno_tri a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha))
              b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
              c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
              hab hac hbc (Finset.mem_filter.mp h2ab).1 (Finset.mem_filter.mp h2ac).1 (Finset.mem_filter.mp h1bc).1)
        -- Count edges touching `{u, v}`:
        let rem1 := E₁ \ E₁'
        let rem2 := E₂ \ E₂'
        have hE1_split : rem1.card + E₁'.card = E₁.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        have hE2_split : rem2.card + E₂'.card = E₂.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        -- Map each edge in `rem \ {(u, v)}` to its endpoint in `V'`:
        let otherOf : Fin s × Fin s → Fin s := fun p => if p.1 = u ∨ p.1 = v then p.2 else p.1
        have hrem_mem : ∀ E : Finset (Fin s × Fin s), E ⊆ E₁ →
            ∀ p ∈ (E \ E.filter (fun p => p.1 ∈ V' ∧ p.2 ∈ V')).erase (u, v),
              otherOf p ∈ V' ∧ (p = minMaxPairP8 u (otherOf p) ∨ p = minMaxPairP8 v (otherOf p)) := by
          intro E hE p hp
          rcases Finset.mem_erase.mp hp with ⟨hp_ne, hp_sd⟩
          rcases Finset.mem_sdiff.mp hp_sd with ⟨hpE, hpNot⟩
          have hp1 := hE1V p (hE hpE)
          have hnotBoth : ¬ (p.1 ∈ V' ∧ p.2 ∈ V') := fun h => hpNot (Finset.mem_filter.mpr ⟨hpE, h⟩)
          have hmemV' : ∀ x ∈ V, x ≠ u → x ≠ v → x ∈ V' := fun x hx hxu hxv =>
            Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
          by_cases h1 : p.1 = u ∨ p.1 = v
          · have h2u : p.2 ≠ u := by
              intro h2u; rcases h1 with h1u | h1v
              · exact lt_irrefl _ (h1u ▸ h2u ▸ hp1.2.2)
              · exact lt_asymm huv_lt (h1v ▸ h2u ▸ hp1.2.2)
            have h2v : p.2 ≠ v := by
              intro h2v; rcases h1 with h1u | h1v
              · exact hp_ne (Prod.ext h1u h2v)
              · exact lt_irrefl _ (h1v ▸ h2v ▸ hp1.2.2)
            have hwV' : p.2 ∈ V' := hmemV' p.2 hp1.2.1 h2u h2v
            simp only [otherOf, h1, ↓reduceIte]
            refine ⟨hwV', ?_⟩
            rcases h1 with h1u | h1v
            · left; rw [minMaxPairP8_eq_of_lt (h1u ▸ hp1.2.2), ← h1u]
            · right; rw [minMaxPairP8_eq_of_lt (h1v ▸ hp1.2.2), ← h1v]
          · push Not at h1
            have h1V' : p.1 ∈ V' := hmemV' p.1 hp1.1 h1.1 h1.2
            have h2uv : p.2 = u ∨ p.2 = v := by
              by_contra h2; push Not at h2
              exact hnotBoth ⟨h1V', hmemV' p.2 hp1.2.1 h2.1 h2.2⟩
            simp only [otherOf, h1.1, h1.2, or_self, ↓reduceIte]
            refine ⟨h1V', ?_⟩
            rcases h2uv with h2u | h2v
            · left; rw [minMaxPairP8_comm, minMaxPairP8_eq_of_lt (h2u ▸ hp1.2.2), ← h2u]
            · right; rw [minMaxPairP8_comm, minMaxPairP8_eq_of_lt (h2v ▸ hp1.2.2), ← h2v]
        have hrem_card : ∀ E : Finset (Fin s × Fin s), E ⊆ E₁ →
            (E \ E.filter (fun p => p.1 ∈ V' ∧ p.2 ∈ V')).card ≤
              1 + ∑ w ∈ V', ((if minMaxPairP8 u w ∈ E then 1 else 0) + (if minMaxPairP8 v w ∈ E then 1 else 0)) := by
          intro E hE
          let R := E \ E.filter (fun p => p.1 ∈ V' ∧ p.2 ∈ V')
          have h1 : R.card ≤ 1 + (R.erase (u, v)).card := by
            by_cases hm : (u, v) ∈ R
            · have := Finset.card_erase_add_one hm; omega
            · rw [Finset.erase_eq_of_notMem hm]; omega
          have hfib := Finset.card_eq_sum_card_fiberwise (f := otherOf) (s := R.erase (u, v)) (t := V')
            (fun p hp => (hrem_mem E hE p hp).1)
          have hle_sum : ∑ w ∈ V', ((R.erase (u, v)).filter (fun p => otherOf p = w)).card ≤
              ∑ w ∈ V', ((if minMaxPairP8 u w ∈ E then 1 else 0) + (if minMaxPairP8 v w ∈ E then 1 else 0)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            let F := (R.erase (u, v)).filter (fun p => otherOf p = w)
            let T : Finset (Fin s × Fin s) :=
              (if minMaxPairP8 u w ∈ E then {minMaxPairP8 u w} else ∅) ∪
              (if minMaxPairP8 v w ∈ E then {minMaxPairP8 v w} else ∅)
            have hFT : F ⊆ T := by
              intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpR, hpw⟩
              have hpE : p ∈ E := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hpR).2).1
              rcases (hrem_mem E hE p hpR).2 with hpu | hpv
              · rw [hpw] at hpu; subst hpu
                exact Finset.mem_union_left _ (by simp [hpE])
              · rw [hpw] at hpv; subst hpv
                exact Finset.mem_union_right _ (by simp [hpE])
            have hT_le : T.card ≤ (if minMaxPairP8 u w ∈ E then 1 else 0) + (if minMaxPairP8 v w ∈ E then 1 else 0) := by
              have hu := Finset.card_union_le
                (if minMaxPairP8 u w ∈ E then ({minMaxPairP8 u w} : Finset _) else ∅)
                (if minMaxPairP8 v w ∈ E then ({minMaxPairP8 v w} : Finset _) else ∅)
              refine le_trans hu ?_
              split_ifs <;> simp
            exact le_trans (Finset.card_le_card hFT) hT_le
          dsimp only [R] at h1 hfib hle_sum
          omega
        have hrem1 := hrem_card E₁ (Finset.Subset.refl _)
        have hrem2 := hrem_card E₂ hE21
        have hsum_le2 : ∑ w ∈ V', (((if minMaxPairP8 u w ∈ E₁ then 1 else 0) + (if minMaxPairP8 v w ∈ E₁ then 1 else 0)) +
            ((if minMaxPairP8 u w ∈ E₂ then 1 else 0) + (if minMaxPairP8 v w ∈ E₂ then 1 else 0))) ≤ 2 * V'.card := by
          calc _ ≤ ∑ _w ∈ V', 2 := Finset.sum_le_sum fun w hw => by
                have hwV : w ∈ V := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
                have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
                have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
                have huv2' : minMaxPairP8 u v ∈ E₂ := by rwa [minMaxPairP8_eq_of_lt huv_lt]
                have hvu2' : minMaxPairP8 v u ∈ E₂ := by rwa [minMaxPairP8_comm]
                by_cases huw : minMaxPairP8 u w ∈ E₂
                · have hvw1 : minMaxPairP8 v w ∉ E₁ := hno_tri u huV v hvV w hwV huv_ne hwu.symm hwv.symm huv2' huw
                  have hvw2 : minMaxPairP8 v w ∉ E₂ := fun h => hvw1 (hE21 h)
                  simp [hvw1, hvw2, hE21 huw, huw]
                · by_cases hvw : minMaxPairP8 v w ∈ E₂
                  · have huw1 : minMaxPairP8 u w ∉ E₁ := hno_tri v hvV u huV w hwV huv_ne.symm hwv.symm hwu.symm hvu2' hvw
                    simp [huw1, huw, hE21 hvw, hvw]
                  · simp only [huw, hvw, ↓reduceIte, add_zero]
                    split_ifs <;> omega
            _ = 2 * V'.card := by simp [mul_comm]
        rw [Finset.sum_add_distrib] at hsum_le2
        have hsq : V.card * V.card = V'.card * V'.card + 4 * V'.card + 4 := by rw [← hV'_card]; ring
        dsimp only [rem1, rem2, E₁', E₂'] at hE1_split hE2_split hih
        omega

private theorem p9_sum_sq_le_of_pos {α : Type*} [DecidableEq α]
    (D : Finset α) (d : α → ℕ) (hd : ∀ a ∈ D, 1 ≤ d a) (hne : D.Nonempty) :
    ∑ a ∈ D, d a * d a ≤ (∑ a ∈ D, d a - D.card + 1) ^ 2 + (D.card - 1) := by
  induction D using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s has ih =>
      have ha1 : 1 ≤ d a := hd a (Finset.mem_insert_self a s)
      by_cases hs : s = ∅
      · subst hs; have hda : d a - 1 + 1 = d a := by omega
        simp [sq, hda]
      · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
        have hih := ih (fun b hb => hd b (Finset.mem_insert_of_mem hb)) hsne
        have hscard : 1 ≤ s.card := Finset.card_pos.mpr hsne
        have hssum : s.card ≤ ∑ b ∈ s, d b := by
          calc s.card = ∑ _b ∈ s, 1 := by simp
            _ ≤ ∑ b ∈ s, d b := Finset.sum_le_sum fun b hb => hd b (Finset.mem_insert_of_mem hb)
        rw [Finset.sum_insert has, Finset.sum_insert has, Finset.card_insert_of_notMem has]
        set S := ∑ b ∈ s, d b
        set k := s.card
        set x := d a
        have hx : 1 ≤ x := ha1
        have h1 : (x + S - (k + 1) + 1) = (x - 1) + (S - k) + 1 := by omega
        have h3 : k + 1 - 1 = k := by omega
        rw [h1, h3]
        set u := x - 1
        set v := S - k
        have hxu : x = u + 1 := by omega
        have hk1 : k = (k - 1) + 1 := by omega
        rw [hxu]
        nlinarith

private theorem p9_fiber_convex_bound {α : Type*} [DecidableEq α]
    (D : Finset α) (f : α → ℕ) (R1 W : ℕ)
    (hf2 : ∀ a ∈ D, 2 ≤ f a)
    (hsumR : ∑ a ∈ D, (f a - 1) = R1) :
    2 * (∑ a ∈ D, (f a * f a / 2) + W * ∑ a ∈ D, f a) ≤
      if R1 = 0 then 0 else max ((R1 + 1) * (R1 + 1) + 2 * W * (R1 + 1)) (4 * R1 + 4 * W * R1) := by
  by_cases hR0 : R1 = 0
  · subst hR0
    have hD0 : D = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have hge : 1 ≤ f a - 1 := by have := hf2 a ha; omega
      have hle : f a - 1 ≤ ∑ b ∈ D, (f b - 1) :=
        Finset.single_le_sum (f := fun b => f b - 1) (fun _ _ => Nat.zero_le _) ha
      omega
    subst hD0; simp
  · simp only [hR0, ↓reduceIte]
    have hDne : D.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem] at hsumR; simp at hsumR; exact hR0 hsumR.symm
    let d : α → ℕ := fun a => f a - 1
    have hd1 : ∀ a ∈ D, 1 ≤ d a := fun a ha => by have := hf2 a ha; dsimp only [d]; omega
    have hsumf : ∑ a ∈ D, f a = R1 + D.card := by
      have h1 : ∑ a ∈ D, f a = ∑ a ∈ D, (d a + 1) := Finset.sum_congr rfl fun a ha => by
        have := hf2 a ha; dsimp only [d]; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]; exact congrArg (· + D.card) hsumR
    have hsq_le : 2 * ∑ a ∈ D, (f a * f a / 2) ≤ ∑ a ∈ D, f a * f a := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => Nat.mul_div_le (f a * f a) 2
    have hsum_sqf : ∑ a ∈ D, f a * f a = (∑ a ∈ D, d a * d a) + 2 * R1 + D.card := by
      have h1 : ∑ a ∈ D, f a * f a = ∑ a ∈ D, (d a * d a + 2 * d a + 1) :=
        Finset.sum_congr rfl fun a ha => by
          have := hf2 a ha
          have hf : f a = d a + 1 := by dsimp only [d]; omega
          rw [hf]; ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, smul_eq_mul, mul_one, hsumR]
    have hdsq := p9_sum_sq_le_of_pos D d hd1 hDne
    rw [hsumR] at hdsq
    have hk_pos : 1 ≤ D.card := Finset.card_pos.mpr hDne
    have hk_le : D.card ≤ R1 := by
      calc D.card = ∑ _a ∈ D, 1 := by simp
        _ ≤ ∑ a ∈ D, d a := Finset.sum_le_sum hd1
        _ = R1 := hsumR
    set k := D.card
    set M := max ((R1 + 1) * (R1 + 1) + 2 * W * (R1 + 1)) (4 * R1 + 4 * W * R1)
    have hM1 : (R1 + 1) * (R1 + 1) + 2 * W * (R1 + 1) ≤ M := le_max_left _ _
    have hM2 : 4 * R1 + 4 * W * R1 ≤ M := le_max_right _ _
    -- Let `t = k - 1`, `m = R1 - k` so `k = t + 1` and `R1 = m + t + 1`.
    set t := k - 1
    set m := R1 - k
    have hk_eq : k = t + 1 := by omega
    have hR_eq : R1 = m + t + 1 := by omega
    have hQ_bound : (R1 - k + 1) ^ 2 + (k - 1) + 2 * R1 + k + 2 * W * (R1 + k) ≤ M := by
      have hQ1 : (R1 - k + 1) = m + 1 := by omega
      rw [hQ1]
      rw [hR_eq] at hM1 hM2 ⊢
      rw [hk_eq]
      by_cases hmt : m + t = 0
      · have hm0 : m = 0 := by omega
        have ht0 : t = 0 := by omega
        rw [hm0, ht0] at hM1 ⊢; simp at hM1 ⊢; omega
      · have hpos : 0 < m + t := by omega
        have hmul : (m + t) * ((m + 1) ^ 2 + (t + 1 - 1) + 2 * (m + t + 1) + (t + 1) + 2 * W * (m + t + 1 + (t + 1))) ≤
            (m + t) * M := by
          have hconv_eq : m * ((m + t + 1 + 1) * (m + t + 1 + 1) + 2 * W * (m + t + 1 + 1)) +
              t * (4 * (m + t + 1) + 4 * W * (m + t + 1)) =
              (m + t) * ((m + 1) ^ 2 + t + 2 * (m + t + 1) + (t + 1) + 2 * W * (m + t + 1 + (t + 1))) +
              m * t * (m + t) := by ring
          have h1 : m * ((m + t + 1 + 1) * (m + t + 1 + 1) + 2 * W * (m + t + 1 + 1)) ≤ m * M :=
            Nat.mul_le_mul_left m hM1
          have h2 : t * (4 * (m + t + 1) + 4 * W * (m + t + 1)) ≤ t * M :=
            Nat.mul_le_mul_left t hM2
          have hsub1 : t + 1 - 1 = t := by omega
          rw [hsub1]
          have hmul_sum : m * M + t * M = (m + t) * M := by ring
          omega
        exact Nat.le_of_mul_le_mul_left hmul hpos
    calc 2 * (∑ a ∈ D, (f a * f a / 2) + W * ∑ a ∈ D, f a)
        = 2 * ∑ a ∈ D, (f a * f a / 2) + 2 * W * (R1 + k) := by rw [hsumf]; ring
      _ ≤ (∑ a ∈ D, f a * f a) + 2 * W * (R1 + k) := Nat.add_le_add_right hsq_le _
      _ = (∑ a ∈ D, d a * d a) + 2 * R1 + k + 2 * W * (R1 + k) := by rw [hsum_sqf]
      _ ≤ (R1 - k + 1) ^ 2 + (k - 1) + 2 * R1 + k + 2 * W * (R1 + k) := by
            dsimp only [m, t] at hdsq; omega
      _ ≤ M := hQ_bound

/-! ### 2B. Tightened `P8Ctx` Structural Lemmas (Fiber-Min `A_MM`, Universal Mantel, Joint `B_e0 + L_e0`) -/

/-- **Push #9 Exact `A_MM` Fiber-Minimum Decomposition (`amm_decomp_p9`):**
Splits `K.A_MM` into `A_MM_U` (one fiber-minimum representative per saturated `S_1A` coordinate fiber,
injecting via `eMM` into `K.U` with exact `1`-coord `eMM`-forcing rule) and `K.A_MM \ A_MM_U` of size
**`≤ K.R_1`** (slashing Push #8's `2 * R_1 + U` to **`R_1 + U`**)! -/
private theorem amm_decomp_p9 {s : ℕ} (K : P8Ctx s) :
    ∃ (A_MM_U : Finset (Fin s)) (eMM : Fin s → Fin s),
      A_MM_U ⊆ K.A_MM ∧
      (K.A_MM \ A_MM_U).card ≤ K.R_1 ∧
      (∀ u ∈ A_MM_U, eMM u ∈ K.U) ∧
      Set.InjOn eMM A_MM_U ∧
      (∀ u ∈ A_MM_U, ∃ (j : Fin 256) (a : Fin 513) (ca cg majOut : Bool),
        u = K.gOut j ∧ 1 ≤ a.val ∧
        ∀ x : ZMod Secp256k1.n, x ≠ 0 → encodeSecpPoint (x • Secp256k1.gen) a = ca →
          (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut ↔
           K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (eMM u)) = cg)) := by
  classical
  let coords : Finset (Fin 513) := K.S_1A.image K.coordOf
  let F : Fin 513 → Finset (Fin s) := fun a => K.S_1A.filter fun v => K.coordOf v = a
  let M : Fin 513 → Finset (Fin s) := fun a => K.A_MM.filter fun u => K.coordOf (K.leftChild u) = a
  have hM_le_F : ∀ a : Fin 513, (M a).card ≤ (F a).card := fun a =>
    Finset.card_le_card_of_injOn K.leftChild
      (fun u hu => Finset.mem_filter.mpr
        ⟨K.lmm_rmm_props.2.2.2.1 (Finset.mem_image_of_mem K.leftChild (Finset.mem_filter.mp hu).1),
         (Finset.mem_filter.mp hu).2⟩)
      (K.lmm_rmm_props.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  let C_sat : Finset (Fin 513) := coords.filter fun a => (M a).card = (F a).card
  -- For every saturated coordinate `a ∈ C_sat`, pick minimum-index child `v_min` in `V_a` and its parent `u_min ∈ M a`!
  have hsat_ex : ∀ a ∈ C_sat,
      ∃ (u : Fin s) (v : Fin s),
        u ∈ M a ∧ (K.leftChild u = v ∨ K.rightChild u = v) ∧
        K.wOf v ∈ K.U ∧
        ∃ (j : Fin 256) (ca cg majOut : Bool),
          u = K.gOut j ∧ 1 ≤ a.val ∧
          ∀ x : ZMod Secp256k1.n, x ≠ 0 → encodeSecpPoint (x • Secp256k1.gen) a = ca →
            (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut ↔
             K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.wOf v)) = cg) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haC, hcard_eq⟩
    have hF_ne : (F a).Nonempty := by
      rcases Finset.mem_image.mp haC with ⟨v, hvS, rfl⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨hvS, rfl⟩⟩
    have hM_ne : (M a).Nonempty := Finset.card_pos.mp (by rw [hcard_eq]; exact Finset.card_pos.mpr hF_ne)
    have hML_eq_F : (M a).image K.leftChild = F a := by
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · rcases Finset.mem_image.mp hv with ⟨u, huM, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨K.lmm_rmm_props.2.2.2.1 (Finset.mem_image_of_mem K.leftChild (Finset.mem_filter.mp huM).1),
           (Finset.mem_filter.mp huM).2⟩
      · rw [Finset.card_image_of_injOn (K.lmm_rmm_props.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
          hcard_eq]
    let V_a : Finset (Fin s) := (M a).image K.leftChild ∪ (M a).image K.rightChild
    have hVa_ne : V_a.Nonempty := by
      obtain ⟨u0, hu0⟩ := hM_ne
      exact ⟨K.leftChild u0, Finset.mem_union_left _ (Finset.mem_image_of_mem K.leftChild hu0)⟩
    obtain ⟨v_min, hv_min_mem, hv_min_le⟩ := Finset.exists_min_image V_a (fun v => v.val) hVa_ne
    have hparent : ∃ u ∈ M a, K.leftChild u = v_min ∨ K.rightChild u = v_min := by
      rcases Finset.mem_union.mp hv_min_mem with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨u, hu, rfl⟩; exact ⟨u, hu, Or.inl rfl⟩
      · rcases Finset.mem_image.mp hR with ⟨u, hu, rfl⟩; exact ⟨u, hu, Or.inr rfl⟩
    obtain ⟨u, huM, huv⟩ := hparent
    have huMM : u ∈ K.A_MM := (Finset.mem_filter.mp huM).1
    have huCa : K.coordOf (K.leftChild u) = a := (Finset.mem_filter.mp huM).2
    obtain ⟨hcLR, _, j, majOut, rfl, hpr⟩ := K.amm_props huMM
    have hv_1A : v_min ∈ K.I_1A := by
      rcases huv with hL | hR
      · rw [← hL]; exact (Finset.mem_filter.mp huMM).2.1
      · rw [← hR]; exact (Finset.mem_filter.mp huMM).2.2
    have hv_coord : K.coordOf v_min = a := by
      rcases huv with hL | hR
      · rw [← hL]; exact huCa
      · rw [← hR, hcLR]; exact huCa
    have ha1 : 1 ≤ a.val := by rw [← hv_coord]; exact (K.i1a_spec hv_1A).1
    set w := K.wOf v_min
    have hw_lt_v : w.val < v_min.val := (K.i1a_spec hv_1A).2.1
    have hv_lt_u : v_min.val < (K.gOut j).val := by
      have hA := (Finset.mem_filter.mp huMM).1
      obtain ⟨hL, hR, _⟩ := K.aout_children_gates (K.gOut j) hA
      rcases huv with h | h
      · rw [← h]; have hlt := K.P.lines_left_lt (K.gOut j); rw [hL] at hlt; exact hlt
      · rw [← h]; have hlt := K.P.lines_right_lt (K.gOut j); rw [hR] at hlt; exact hlt
    have hiff_w : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        encodeSecpPoint (x • Secp256k1.gen) a = !(K.cInOf v_min) →
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut ↔
         K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate w) = K.cGOf v_min) := fun x hx hxa => by
      rcases huv with hL | hR
      · subst hL
        exact ((hpr x hx).2.1 (by rwa [huCa])).1
      · subst hR
        have hxaR : encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.rightChild (K.gOut j))) =
            !(K.cInOf (K.rightChild (K.gOut j))) := by rw [hv_coord]; exact hxa
        have h1a := (K.i1a_spec hv_1A).2.2.2.2 (encodeSecpPoint (x • Secp256k1.gen))
        constructor
        · intro hnm
          have htr := ((hpr x hx).1 hnm).2
          by_contra hncg
          have hbad := h1a.mpr ⟨hxaR, bool_eq_not_of_ne_p8 hncg⟩
          rw [htr] at hbad; cases hm0 : K.majOf (K.rightChild (K.gOut j)) <;> rw [hm0] at hbad <;> cases hbad
        · intro hcg
          by_contra hne
          have hmaj : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut :=
            bool_eq_of_ne_not_p8 hne
          have htr := (hpr x hx).2.2 hxaR hmaj
          have hbad := (h1a.mp htr).2
          rw [hcg] at hbad; cases hcg0 : K.cGOf (K.rightChild (K.gOut j)) <;> rw [hcg0] at hbad <;> cases hbad
    have hrule : ∀ x : ZMod Secp256k1.n, x ≠ 0 → encodeSecpPoint (x • Secp256k1.gen) a = !(K.cInOf v_min) →
        ∀ bw : Bool, K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate w) = bw →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = (if bw = K.cGOf v_min then !majOut else majOut) := by
      intro x hx hxa bw hbw
      have hiff := hiff_w x hx hxa
      by_cases hcg : bw = K.cGOf v_min
      · simp only [hcg, ↓reduceIte]; exact hiff.mpr (hbw.trans hcg)
      · simp only [hcg, ↓reduceIte]; by_contra hne
        have hnm := (bool_not_eq_of_ne_p8 (Ne.symm hne)).symm
        have hbad := hiff.mp hnm; rw [hbw] at hbad; exact hcg hbad
    have hwU : w ∈ K.U := by
      rcases K.gate_partition w with hwO | hw2L | hwFL | hw2A | hwZP | hw1A | hwU
      · exfalso; rw [K.hO_eq] at hwO; rcases Finset.mem_image.mp hwO with ⟨j', _, hw_eq⟩
        have hjne : j ≠ j' := by rintro rfl; rw [← hw_eq] at hw_lt_v; omega
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne a ha1 false (!(K.cInOf v_min))
          (if xor (K.neg j') false = K.cGOf v_min then !majOut else majOut) fun x hx hj' hxa =>
          hrule x hx hxa (xor (K.neg j') false) (by have htr := K.htrace_out x hx j'; rw [hw_eq, hj'] at htr; exact htr)
      · exfalso; obtain ⟨b, c, c0, hb1, hc1, _, _, _, hev⟩ := K.i2l_spec hw2L
        let T : Finset (Fin 513) := {a, b, c}
        have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
        have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
        let f : Fin 513 → Bool := fun d => if d = a then !(K.cInOf v_min) else false
        exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f
          (if xor c0 (xor (f b) (f c)) = K.cGOf v_min then !majOut else majOut) fun x hx hmatch => by
          have hxa : encodeSecpPoint (x • Secp256k1.gen) a = !(K.cInOf v_min) := by simpa [f] using hmatch a (by simp [T])
          have hxb : encodeSecpPoint (x • Secp256k1.gen) b = f b := hmatch b (by simp [T])
          have hxc : encodeSecpPoint (x • Secp256k1.gen) c = f c := hmatch c (by simp [T])
          exact hrule x hx hxa _ (by rw [hev, hxb, hxc])
      · exfalso; obtain ⟨j', d, c', hu', _, hd1, _, hev'⟩ := K.fl_spec hwFL
        have hjne : j ≠ j' := by
          rintro rfl; have ha' := (Finset.mem_filter.mp (Finset.mem_filter.mp huMM).1).2
          have hl := (Finset.mem_filter.mp hu').2.1; unfold isAndTypeB2Op at ha'; simp [hl] at ha'
        let T : Finset (Fin 513) := {a, d}
        let f : Fin 513 → Bool := fun t => if t = a then !(K.cInOf v_min) else false
        have hT1 : ∀ t ∈ T, 1 ≤ t.val := fun t ht => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
        have hT3 : T.card ≤ 3 := le_trans Finset.card_le_two (by decide)
        exact pair_out_finset3_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne T hT1 hT3 f false
          (if xor c' (f d) = K.cGOf v_min then !majOut else majOut) fun x hx hj' hmatch => by
          have hxa : encodeSecpPoint (x • Secp256k1.gen) a = !(K.cInOf v_min) := by simpa [f] using hmatch a (by simp [T])
          have hxd : encodeSecpPoint (x • Secp256k1.gen) d = f d := hmatch d (by simp [T])
          have hval := hev' x hx; rw [hj', hxd] at hval
          have hw_val : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate w) = xor c' (f d) := by
            have hs := xor_solve_p8 hval; simpa using hs
          exact hrule x hx hxa _ hw_val
      · exfalso; obtain ⟨b, c, cb, cc, majw, hb1, hc1, _, _, _, hspecw, _, _⟩ := K.i2a_spec hw2A
        let T : Finset (Fin 513) := {a, b, c}
        have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
        have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
        let f : Fin 513 → Bool := fun d => if d = a then !(K.cInOf v_min) else false
        let bw : Bool := if (f b = !cb ∧ f c = !cc) then !majw else majw
        exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f
          (if bw = K.cGOf v_min then !majOut else majOut) fun x hx hmatch => by
          have hxa : encodeSecpPoint (x • Secp256k1.gen) a = !(K.cInOf v_min) := by simpa [f] using hmatch a (by simp [T])
          have hxb : encodeSecpPoint (x • Secp256k1.gen) b = f b := hmatch b (by simp [T])
          have hxc : encodeSecpPoint (x • Secp256k1.gen) c = f c := hmatch c (by simp [T])
          have hwv : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate w) = bw := by
            dsimp only [bw]; split_ifs with hcond
            · exact (hspecw _).mpr ⟨hxb.trans hcond.1, hxc.trans hcond.2⟩
            · by_contra hne
              have hnm := (bool_not_eq_of_ne_p8 (Ne.symm hne)).symm
              have ⟨h1, h2⟩ := (hspecw _).mp hnm; rw [hxb] at h1; rw [hxc] at h2; exact hcond ⟨h1, h2⟩
          exact hrule x hx hxa bw hwv
      · exfalso; obtain ⟨u', j', cw', maj', _, rfl, hread, hsp'⟩ := K.pzr_ctrl hwZP
        have hjne : j ≠ j' := by
          rintro rfl
          have hwI : w ∈ K.I_non1A := by
            rcases Finset.mem_union.mp hwZP with hZ | hP
            · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.1 hZ)).1
            · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 hP)).1
          have hw_1A : w ∈ K.I_1A := by
            rcases hread with hL | hR
            · rw [← hL]; exact (Finset.mem_filter.mp huMM).2.1
            · rw [← hR]; exact (Finset.mem_filter.mp huMM).2.2
          rcases Finset.mem_union.mp hwI with h1L | h0
          · have ha' := (Finset.mem_filter.mp hw_1A).2.2; unfold isAndTypeB2Op at ha'
            simp [(Finset.mem_filter.mp h1L).2.2] at ha'
          · have h1 := (Finset.mem_filter.mp hw_1A).2.1; have h0' := (Finset.mem_filter.mp h0).2; omega
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne a ha1 (!maj') (!(K.cInOf v_min))
          (if (!cw') = K.cGOf v_min then !majOut else majOut) fun x hx hj' hxa =>
          hrule x hx hxa (!cw') ((hsp' x hx).2 hj')
      · exfalso
        by_cases hba : K.coordOf w = a
        · -- Every `w ∈ I_1A` with `coordOf w = a` belongs to `V_a` (`F a ∪ (M a).image rightChild`)!
          have hwVa : w ∈ V_a := by
            by_cases hwR : w ∈ K.R_MM
            · rcases Finset.mem_image.mp hwR with ⟨u', hu'MM, hw_eq⟩
              have hu'M : u' ∈ M a := Finset.mem_filter.mpr ⟨hu'MM, (K.amm_props hu'MM).1.symm.trans (by rw [hw_eq]; exact hba)⟩
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u', hu'M, hw_eq⟩)
            · have hwF : w ∈ F a := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw1A, hwR⟩, hba⟩
              rw [← hML_eq_F] at hwF
              exact Finset.mem_union_left _ hwF
          have hle := hv_min_le w hwVa
          omega
        · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j a (K.coordOf w) ha1 (K.i1a_spec hw1A).1
            (Ne.symm hba) (!(K.cInOf v_min)) (K.cInOf w)
            (if K.majOf w = K.cGOf v_min then !majOut else majOut)
            fun x hx hxa hxb => hrule x hx hxa (K.majOf w) (K.i1a_ctrl_in hw1A _ hxb)
      · exact hwU
    exact ⟨K.gOut j, v_min, huM, huv, hwU, j, !(K.cInOf v_min), K.cGOf v_min, majOut, rfl, ha1, hiff_w⟩
  choose uSat vSat huSat huvSat hwSat hjSat hcaSat hcgSat hmajSat huEqSat ha1Sat hiffSat using hsat_ex
  let A_MM_U : Finset (Fin s) := C_sat.attach.image fun a => uSat a.1 a.2
  have hAMMU_sub : A_MM_U ⊆ K.A_MM := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨a, ha⟩, _, rfl⟩
    exact (Finset.mem_filter.mp (huSat a ha)).1
  have huSat_coord : ∀ (a : Fin 513) (ha : a ∈ C_sat), K.coordOf (K.leftChild (uSat a ha)) = a :=
    fun a ha => (Finset.mem_filter.mp (huSat a ha)).2
  let eMM : Fin s → Fin s := fun u =>
    if h : K.coordOf (K.leftChild u) ∈ C_sat then K.wOf (vSat (K.coordOf (K.leftChild u)) h) else u
  have heMM_eq : ∀ (a : Fin 513) (ha : a ∈ C_sat), eMM (uSat a ha) = K.wOf (vSat a ha) := by
    intro a ha; dsimp only [eMM]; simp [huSat_coord a ha, ha]
  have heMM_mem : ∀ u ∈ A_MM_U, eMM u ∈ K.U := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨a, ha⟩, _, rfl⟩
    rw [heMM_eq a ha]; exact hwSat a ha
  have heMM_spec : ∀ u ∈ A_MM_U, ∃ (j : Fin 256) (a : Fin 513) (ca cg majOut : Bool),
      u = K.gOut j ∧ 1 ≤ a.val ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 → encodeSecpPoint (x • Secp256k1.gen) a = ca →
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut ↔
         K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (eMM u)) = cg) := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨a, ha⟩, _, rfl⟩
    rw [heMM_eq a ha]
    exact ⟨hjSat a ha, a, hcaSat a ha, hcgSat a ha, hmajSat a ha, huEqSat a ha, ha1Sat a ha, hiffSat a ha⟩
  have heMM_inj : Set.InjOn eMM A_MM_U := by
    intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
    rcases Finset.mem_image.mp hu₁ with ⟨⟨a₁, ha₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨⟨a₂, ha₂⟩, _, rfl⟩
    have ha_ne : a₁ ≠ a₂ := fun h => hne (by subst h; rfl)
    have h1 := heMM_spec (uSat a₁ ha₁) hu₁
    have h2 := heMM_spec (uSat a₂ ha₂) hu₂
    have hjne : hjSat a₂ ha₂ ≠ hjSat a₁ ha₁ := fun h => hne (by rw [huEqSat a₁ ha₁, huEqSat a₂ ha₂, h])
    rw [heMM_eq a₁ ha₁, heMM_eq a₂ ha₂] at heq
    exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat (hjSat a₂ ha₂) (hjSat a₁ ha₁) hjne
      a₁ a₂ (ha1Sat a₁ ha₁) (ha1Sat a₂ ha₂) ha_ne (!(hmajSat a₁ ha₁)) (hcaSat a₁ ha₁) (hcaSat a₂ ha₂)
      (if hcgSat a₁ ha₁ = hcgSat a₂ ha₂ then !(hmajSat a₂ ha₂) else hmajSat a₂ ha₂)
      fun x hx hm1 hxa1 hxa2 => by
        have hw1 := (hiffSat a₁ ha₁ x hx hxa1).mp hm1
        rw [heq] at hw1
        have hiff2 := hiffSat a₂ ha₂ x hx hxa2
        split_ifs with hcg
        · exact hiff2.mpr (hw1.trans hcg)
        · by_contra hne2
          have hbad := hiff2.mp (bool_not_eq_of_ne_p8 (Ne.symm hne2)).symm
          rw [hw1] at hbad; exact hcg hbad
  have hrem_le : (K.A_MM \ A_MM_U).card ≤ K.R_1 := by
    have hmem_c : ∀ u ∈ K.A_MM \ A_MM_U, K.coordOf (K.leftChild u) ∈ coords := fun u hu =>
      Finset.mem_image_of_mem K.coordOf
        (K.lmm_rmm_props.2.2.2.1 (Finset.mem_image_of_mem K.leftChild (Finset.mem_sdiff.mp hu).1))
    rw [Finset.card_eq_sum_card_fiberwise (f := fun u => K.coordOf (K.leftChild u)) (s := K.A_MM \ A_MM_U) (t := coords) hmem_c]
    have hfib_le : ∀ a ∈ coords, ((K.A_MM \ A_MM_U).filter fun u => K.coordOf (K.leftChild u) = a).card ≤ (F a).card - 1 := by
      intro a ha
      have hMle := hM_le_F a
      by_cases hsat : a ∈ C_sat
      · have hu_in : uSat a hsat ∈ M a := huSat a hsat
        have hu_in_U : uSat a hsat ∈ A_MM_U := Finset.mem_image.mpr ⟨⟨a, hsat⟩, Finset.mem_attach _ _, rfl⟩
        have hsub : ((K.A_MM \ A_MM_U).filter fun u => K.coordOf (K.leftChild u) = a) ⊆ (M a).erase (uSat a hsat) := by
          intro u hu; rcases Finset.mem_filter.mp hu with ⟨huS, huc⟩
          rcases Finset.mem_sdiff.mp huS with ⟨huMM, hunU⟩
          exact Finset.mem_erase.mpr ⟨fun h => hunU (h ▸ hu_in_U), Finset.mem_filter.mpr ⟨huMM, huc⟩⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hu_in] at hc
        omega
      · have hlt : (M a).card < (F a).card := by
          have hne : (M a).card ≠ (F a).card := fun h => hsat (Finset.mem_filter.mpr ⟨ha, h⟩)
          omega
        have hsub : ((K.A_MM \ A_MM_U).filter fun u => K.coordOf (K.leftChild u) = a) ⊆ M a := by
          intro u hu; rcases Finset.mem_filter.mp hu with ⟨huS, huc⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huS).1, huc⟩
        exact le_trans (Finset.card_le_card hsub) (by omega)
    have hsum_F : ∑ a ∈ coords, (F a).card = K.S_1A.card :=
      (Finset.card_eq_sum_card_fiberwise (f := K.coordOf) (s := K.S_1A) (t := coords)
        (fun v hv => Finset.mem_image_of_mem K.coordOf hv)).symm
    have hF_pos : ∀ a ∈ coords, 1 ≤ (F a).card := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨v, hvS, rfl⟩
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, rfl⟩⟩
    have hsum_sub : ∑ a ∈ coords, ((F a).card - 1) + coords.card = K.S_1A.card := by
      have h1 : ∑ a ∈ coords, ((F a).card - 1) + ∑ _a ∈ coords, 1 = ∑ a ∈ coords, (F a).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hF_pos a ha)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      rw [hsum_F] at h1; exact h1
    have hle := Finset.sum_le_sum hfib_le
    dsimp only [coords] at hsum_sub hle ⊢
    unfold P8Ctx.R_1
    omega
  exact ⟨A_MM_U, eMM, hAMMU_sub, hrem_le, heMM_mem, heMM_inj, heMM_spec⟩

/-! ### 2B-2. Universal Double-Counted Mantel Theorem on Any Vertex Set `V` -/

private theorem p9_i0a_pair_spec {s : ℕ} (K : P8Ctx s) {z u v : Fin s} (hz : z ∈ K.I_0A)
    (heq : minMaxPairP8 (K.leftChild z) (K.rightChild z) = minMaxPairP8 u v) :
    ∃ cu cv majz : Bool,
      ∀ xb : Fin 513 → Bool,
        K.P.trace xb (.gate z) = !majz ↔ (K.P.trace xb (.gate u) = !cu ∧ K.P.trace xb (.gate v) = !cv) := by
  obtain ⟨_, _, _, _, _, cL, cR, majz, hzsp⟩ := K.i0a_spec hz
  rcases minMaxPairP8_eq_iff heq with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact ⟨cL, cR, majz, fun xb => by rw [← hL, ← hR]; exact hzsp xb⟩
  · exact ⟨cR, cL, majz, fun xb => by rw [← hL, ← hR]; exact (hzsp xb).trans and_comm⟩

/-- Helper: any two gates `v₁ ≠ v₂ ∈ F_0A` have distinct minority sets (from `no_pair_xor_list_p8`). -/
private theorem p9_f0a_no_same_min {s : ℕ} (K : P8Ctx s) {v₁ v₂ : Fin s} {m₁ m₂ : Bool}
    (hv₁ : v₁ ∈ K.F_L.filter fun v => v ∈ K.I_0A) (hv₂ : v₂ ∈ K.F_L.filter fun v => v ∈ K.I_0A) (hne : v₁ ≠ v₂)
    (hiff : ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate v₁) = !m₁ ↔ K.P.trace xb (.gate v₂) = !m₂) : False := by
  obtain ⟨j₁, a₁, c₁, _, hlm₁, ha1, _, hev₁⟩ := K.fl_spec (Finset.mem_filter.mp hv₁).1
  obtain ⟨j₂, a₂, c₂, _, hlm₂, ha2, _, hev₂⟩ := K.fl_spec (Finset.mem_filter.mp hv₂).1
  have hjne : j₁ ≠ j₂ := fun h => hne (by rw [← hlm₁, ← hlm₂, h])
  apply no_pair_xor_list_p8 K.Cmat K.hCmat j₁ j₂ hjne (xor (xor c₁ c₂) (xor m₁ m₂)) [a₁, a₂]
    (fun d hd => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> assumption)
  intro x hx
  rw [hev₁ x hx, hev₂ x hx]
  have hvv : xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁))
                 (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₂)) = xor m₁ m₂ := by
    have h1 := hiff (encodeSecpPoint (x • Secp256k1.gen))
    cases hb1 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁) <;>
      cases hb2 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₂) <;>
      cases m₁ <;> cases m₂ <;> simp_all
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hxz : ∀ a b : Bool, b2z (xor a b) = b2z a + b2z b := fun a b => by cases a <;> cases b <;> decide
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hvvz : b2z (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁)) +
      b2z (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₂)) = b2z m₁ + b2z m₂ := by
    rw [← hxz, hvv, hxz]
  simp only [hxz]
  linear_combination hvvz

/-- Helper: any two gates `v₁ ≠ v₂ ∈ F_0A` cannot share a child `y` with opposite controlling polarities! -/
private theorem p9_f0a_no_opp_shared {s : ℕ} (K : P8Ctx s) {v₁ v₂ y : Fin s} {c₁ c₂ m₁ m₂ : Bool}
    (hv₁ : v₁ ∈ K.F_L.filter fun v => v ∈ K.I_0A) (hv₂ : v₂ ∈ K.F_L.filter fun v => v ∈ K.I_0A) (hne : v₁ ≠ v₂)
    (hnc : c₁ ≠ c₂)
    (h1 : ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate v₁) = !m₁ → K.P.trace xb (.gate y) = !c₁)
    (h2 : ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate y) = c₂ → K.P.trace xb (.gate v₂) = m₂) : False := by
  have hnot : (!c₁) = c₂ := (bool_eq_not_of_ne_p8 (Ne.symm hnc)).symm
  obtain ⟨j₁, a₁, cu₁, _, hlm₁, ha1, _, hev₁⟩ := K.fl_spec (Finset.mem_filter.mp hv₁).1
  obtain ⟨j₂, a₂, cu₂, _, hlm₂, ha2, _, hev₂⟩ := K.fl_spec (Finset.mem_filter.mp hv₂).1
  have hjne : j₁ ≠ j₂ := fun h => hne (by rw [← hlm₁, ← hlm₂, h])
  let T : Finset (Fin 513) := {a₁, a₂}
  have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> assumption
  have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a₁) (b := a₂)) (by decide)
  exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) T hT1 hT3
    (xor cu₁ (!m₁)) (fun _ => false) (xor cu₂ m₂)
    fun x hx hj1 hm => by
      have hv1 := hev₁ x hx; rw [hj1, hm a₁ (by simp [T])] at hv1
      have hvm1 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁) = !m₁ := by
        have hs := xor_solve_p8 hv1; rw [hs]; cases cu₁ <;> cases m₁ <;> decide
      have hvm2 := h2 _ ((h1 _ hvm1).trans hnot)
      rw [hev₂ x hx, hvm2, hm a₂ (by simp [T])]; cases cu₂ <;> cases m₂ <;> decide

/-- `kF : v ↦ minMaxPairP8 (leftChild v) (rightChild v)` is injective on ALL of `F_0A`! -/
private theorem p9_f0a_kF_inj {s : ℕ} (K : P8Ctx s) :
    Set.InjOn (fun v => minMaxPairP8 (K.leftChild v) (K.rightChild v)) (K.F_L.filter fun v => v ∈ K.I_0A) := by
  intro v₁ hv₁ v₂ hv₂ heq; by_contra hne
  obtain ⟨c1a, c1b, m1, hsp1⟩ := p9_i0a_pair_spec K (Finset.mem_filter.mp hv₁).2 rfl
  obtain ⟨c2a, c2b, m2, hsp2⟩ := p9_i0a_pair_spec K (Finset.mem_filter.mp hv₂).2 heq.symm
  by_cases hc1 : c1a = c2a
  · by_cases hc2 : c1b = c2b
    · exact p9_f0a_no_same_min K hv₁ hv₂ hne fun xb => by rw [hsp1 xb, hsp2 xb, hc1, hc2]
    · exact p9_f0a_no_opp_shared K hv₁ hv₂ hne hc2 (fun xb h => ((hsp1 xb).mp h).2) (i0_ctrl_p8 hsp2).2
  · exact p9_f0a_no_opp_shared K hv₁ hv₂ hne hc1 (fun xb h => ((hsp1 xb).mp h).1) (i0_ctrl_p8 hsp2).1

/-- No `u ∈ A_MN_0A` and `v ∈ F_0A` can share the same unordered child pair! -/
private theorem p9_amn_f0a_same_pair_false {s : ℕ} (K : P8Ctx s) {u v : Fin s}
    (hu : u ∈ K.A_MN_0A) (hv : v ∈ K.F_L.filter fun w => w ∈ K.I_0A)
    (heq : minMaxPairP8 (K.leftChild (K.zMN u)) (K.rightChild (K.zMN u)) =
           minMaxPairP8 (K.leftChild v) (K.rightChild v)) : False := by
  rcases Finset.mem_filter.mp hu with ⟨huMN, hz0A⟩
  obtain ⟨hmS, _, ju, czu, maju, rfl, hamn⟩ := K.amn_spec huMN
  obtain ⟨jv, av, cuv, huL, _, hav1, _, hev⟩ := K.fl_spec (Finset.mem_filter.mp hv).1
  have hjne : ju ≠ jv := fun h => by
    have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp huMN).1).2
    have hl := (Finset.mem_filter.mp huL).2.1
    rw [h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
  obtain ⟨c1u, c2u, majzu, hspu⟩ := p9_i0a_pair_spec K hz0A heq
  obtain ⟨c1v, c2v, majzv, hspv⟩ := p9_i0a_pair_spec K (Finset.mem_filter.mp hv).2 rfl
  have ham1 : 1 ≤ (K.coordOf (K.mMN (K.gOut ju))).val := (K.i1a_spec (Finset.mem_sdiff.mp hmS).1).1
  -- Helper: if some child `y` has `cu ≠ cv`, `u` forces `y = !cu = cv ⇒ v = majzv ⇒ k_{jv}`!
  have hkill_diff : ∀ (y : Fin s) (cu cv : Bool), cu ≠ cv →
      (∀ xb, K.P.trace xb (.gate (K.zMN (K.gOut ju))) = !majzu → K.P.trace xb (.gate y) = !cu) →
      (∀ xb, K.P.trace xb (.gate y) = cv → K.P.trace xb (.gate v) = majzv) → False := by
    intro y cu cv hne_c h1 h2
    have hnot : (!cu) = cv := (bool_eq_not_of_ne_p8 (Ne.symm hne_c)).symm
    by_cases hP : majzu = czu
    · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat jv ju (Ne.symm hjne) av hav1 (!maju) false (xor cuv majzv)
        fun x hx hju hxa => by
          have hzm : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut ju))) = !majzu := by
            rw [hP]; exact (hamn x hx).2.1 hju
          rw [hev x hx, h2 _ ((h1 _ hzm).trans hnot), hxa]; cases cuv <;> cases majzv <;> decide
    · have hN : majzu = !czu := bool_eq_not_of_ne_p8 hP
      let T : Finset (Fin 513) := {av, K.coordOf (K.mMN (K.gOut ju))}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := av) (b := K.coordOf (K.mMN (K.gOut ju)))) (by decide)
      let f : Fin 513 → Bool := fun d => if d = K.coordOf (K.mMN (K.gOut ju)) then K.cInOf (K.mMN (K.gOut ju)) else false
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat jv ju (Ne.symm hjne) T hT1 hT3 maju f
        (xor cuv (xor majzv (f av))) fun x hx hju hm => by
          have hzm : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut ju))) = !majzu := by
            rw [hN, Bool.not_not]
            exact (hamn x hx).2.2.2 (by simpa [f] using hm (K.coordOf (K.mMN (K.gOut ju))) (by simp [T])) hju
          rw [hev x hx, h2 _ ((h1 _ hzm).trans hnot), hm av (by simp [T])]
  by_cases hc1 : c1u = c1v
  · by_cases hc2 : c2u = c2v
    · -- Same polarities: `z_u = !majzu ↔ v = !majzv`!
      have hiff : ∀ xb, K.P.trace xb (.gate (K.zMN (K.gOut ju))) = !majzu ↔ K.P.trace xb (.gate v) = !majzv :=
        fun xb => by rw [hspu xb, hspv xb, hc1, hc2]
      by_cases hP : majzu = czu
      · -- `v = majzv ⇒ z_u = majzu = czu ⇒ k_{ju} = maju`!
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat ju jv hjne av hav1 (xor cuv majzv) false maju
          fun x hx hjv hxa => (hamn x hx).1 (by
            have hv0 := hev x hx; rw [hjv, hxa] at hv0
            have hvm : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = majzv := by
              have hs := xor_solve_p8 hv0; rw [hs]; cases cuv <;> cases majzv <;> decide
            rw [← hP]; by_contra hnm
            have hbad := (hiff _).mp (bool_eq_not_of_ne_p8 hnm)
            rw [hvm] at hbad; cases majzv <;> cases hbad)
      · have hN : majzu = !czu := bool_eq_not_of_ne_p8 hP
        -- `v = !majzv ⇒ z_u = !majzu = czu ⇒ k_{ju} = maju`!
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat ju jv hjne av hav1 (xor cuv (!majzv)) false maju
          fun x hx hjv hxa => (hamn x hx).1 (by
            have hv0 := hev x hx; rw [hjv, hxa] at hv0
            have hvm : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !majzv := by
              have hs := xor_solve_p8 hv0; rw [hs]; cases cuv <;> cases majzv <;> decide
            have h1 := (hiff _).mpr hvm; rw [hN, Bool.not_not] at h1; exact h1)
    · exact hkill_diff (K.rightChild v) c2u c2v hc2 (fun xb h => ((hspu xb).mp h).2) (i0_ctrl_p8 hspv).2
  · exact hkill_diff (K.leftChild v) c1u c1v hc1 (fun xb h => ((hspu xb).mp h).1) (i0_ctrl_p8 hspv).1

/-- No `u ∈ A_NN_hi_0A` and `v ∈ F_0A` can share the same unordered child pair! -/
private theorem p9_ann_f0a_same_pair_false {s : ℕ} (K : P8Ctx s) {u v : Fin s}
    (hu : u ∈ K.A_NN_hi_0A) (hv : v ∈ K.F_L.filter fun w => w ∈ K.I_0A)
    (heq : minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u)) =
           minMaxPairP8 (K.leftChild v) (K.rightChild v)) : False := by
  rcases Finset.mem_filter.mp hu with ⟨huhi, hz0A⟩
  obtain ⟨ju, _, czu, rfl, hpair, hsib, ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon huhi
  obtain ⟨js, rfl, hjsj, hsps⟩ := hsib us hus hus_ne hus_rd
  obtain ⟨jv, av, cuv, huL, _, hav1, _, hev⟩ := K.fl_spec (Finset.mem_filter.mp hv).1
  have hju_ne_jv : ju ≠ jv := fun h => by
    have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp huhi).1).1).2
    have hl := (Finset.mem_filter.mp huL).2.1
    rw [h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
  have hjs_ne_jv : js ≠ jv := fun h => by
    have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hus).1).2
    have hl := (Finset.mem_filter.mp huL).2.1
    rw [h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
  obtain ⟨c1u, c2u, majzu, hspu⟩ := p9_i0a_pair_spec K hz0A heq
  obtain ⟨c1v, c2v, majzv, hspv⟩ := p9_i0a_pair_spec K (Finset.mem_filter.mp hv).2 rfl
  have hkill_diff : ∀ (y : Fin s) (cu cv : Bool), cu ≠ cv →
      (∀ xb, K.P.trace xb (.gate (K.leafNN (K.gOut ju))) = !majzu → K.P.trace xb (.gate y) = !cu) →
      (∀ xb, K.P.trace xb (.gate y) = cv → K.P.trace xb (.gate v) = majzv) → False := by
    intro y cu cv hne_c h1 h2
    have hnot : (!cu) = cv := (bool_eq_not_of_ne_p8 (Ne.symm hne_c)).symm
    by_cases hP : majzu = czu
    · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat jv ju (Ne.symm hju_ne_jv) av hav1
        (!(K.majOutOf ju)) false (xor cuv majzv) fun x hx hju hxa => by
          have hzm : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut ju))) = !majzu := by
            rw [hP]; exact ((hpair x hx).1.mp hju).2
          rw [hev x hx, h2 _ ((h1 _ hzm).trans hnot), hxa]; cases cuv <;> cases majzv <;> decide
    · have hN : majzu = !czu := bool_eq_not_of_ne_p8 hP
      exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat jv ju js (Ne.symm hju_ne_jv) (Ne.symm hjs_ne_jv)
        (Ne.symm hjsj) av hav1 (K.majOutOf ju) (!(K.majOutOf js)) false (xor cuv majzv) fun x hx hju hjs hxa => by
          have hzm : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut ju))) = !majzu := by
            rw [hN, Bool.not_not]; exact (hsps x hx).2.2 hjs hju
          rw [hev x hx, h2 _ ((h1 _ hzm).trans hnot), hxa]; cases cuv <;> cases majzv <;> decide
  by_cases hc1 : c1u = c1v
  · by_cases hc2 : c2u = c2v
    · have hiff : ∀ xb, K.P.trace xb (.gate (K.leafNN (K.gOut ju))) = !majzu ↔ K.P.trace xb (.gate v) = !majzv :=
        fun xb => by rw [hspu xb, hspv xb, hc1, hc2]
      by_cases hP : majzu = czu
      · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat ju jv hju_ne_jv av hav1 (xor cuv majzv) false (K.majOutOf ju)
          fun x hx hjv hxa => (hpair x hx).2.2 (by
            have hv0 := hev x hx; rw [hjv, hxa] at hv0
            have hvm : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = majzv := by
              have hs := xor_solve_p8 hv0; rw [hs]; cases cuv <;> cases majzv <;> decide
            rw [← hP]; by_contra hnm
            have hbad := (hiff _).mp (bool_eq_not_of_ne_p8 hnm)
            rw [hvm] at hbad; cases majzv <;> cases hbad)
      · have hN : majzu = !czu := bool_eq_not_of_ne_p8 hP
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat ju jv hju_ne_jv av hav1 (xor cuv (!majzv)) false (K.majOutOf ju)
          fun x hx hjv hxa => (hpair x hx).2.2 (by
            have hv0 := hev x hx; rw [hjv, hxa] at hv0
            have hvm : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !majzv := by
              have hs := xor_solve_p8 hv0; rw [hs]; cases cuv <;> cases majzv <;> decide
            have h1 := (hiff _).mpr hvm; rw [hN, Bool.not_not] at h1; exact h1)
    · exact hkill_diff (K.rightChild v) c2u c2v hc2 (fun xb h => ((hspu xb).mp h).2) (i0_ctrl_p8 hspv).2
  · exact hkill_diff (K.leftChild v) c1u c1v hc1 (fun xb h => ((hspu xb).mp h).1) (i0_ctrl_p8 hspv).1

/-- Double-edge characterization for any two distinct `u₁, u₂ ∈ A_MN_0A` sharing child pair `{u, v}`:
both MUST be `Type N` (`majz = !cz`), share `coordOf (mMN ·) = a`, have opposite `cInOf (mMN ·)`,
and differ in controlling polarity on at least one of `{u, v}`! -/
private theorem p9_double_z4_spec {s : ℕ} (K : P8Ctx s) {g₁ g₂ u v : Fin s}
    (hg₁ : g₁ ∈ K.A_MN_0A) (hg₂ : g₂ ∈ K.A_MN_0A) (hne : g₁ ≠ g₂)
    (heq₁ : minMaxPairP8 (K.leftChild (K.zMN g₁)) (K.rightChild (K.zMN g₁)) = minMaxPairP8 u v)
    (heq₂ : minMaxPairP8 (K.leftChild (K.zMN g₂)) (K.rightChild (K.zMN g₂)) = minMaxPairP8 u v) :
    ∃ (j₁ j₂ : Fin 256) (a : Fin 513) (c1u c1v c2u c2v maj₁ maj₂ : Bool),
      g₁ = K.gOut j₁ ∧ g₂ = K.gOut j₂ ∧ j₁ ≠ j₂ ∧ 1 ≤ a.val ∧
      K.coordOf (K.mMN g₁) = a ∧ K.coordOf (K.mMN g₂) = a ∧
      K.cInOf (K.mMN g₁) = !(K.cInOf (K.mMN g₂)) ∧
      (c1u ≠ c2u ∨ c1v ≠ c2v) ∧
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = !c1u ∧
         K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !c1v →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = maj₁) ∧
        (encodeSecpPoint (x • Secp256k1.gen) a = K.cInOf (K.mMN g₁) →
         K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = maj₁ →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = !c1u ∧
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !c1v) ∧
        (encodeSecpPoint (x • Secp256k1.gen) a = K.cInOf (K.mMN g₁) →
         (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = c1u ∨
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = c1v) →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !maj₁)) ∧
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = !c2u ∧
         K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !c2v →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = maj₂) ∧
        (encodeSecpPoint (x • Secp256k1.gen) a = K.cInOf (K.mMN g₂) →
         K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = maj₂ →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = !c2u ∧
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !c2v) ∧
        (encodeSecpPoint (x • Secp256k1.gen) a = K.cInOf (K.mMN g₂) →
         (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = c2u ∨
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = c2v) →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !maj₂)) := by
  have hopp := K.amn_0a_same_pair_opp_m hg₁ hg₂ hne (heq₁.trans heq₂.symm)
  rcases Finset.mem_filter.mp hg₁ with ⟨h1MN, hz10A⟩
  rcases Finset.mem_filter.mp hg₂ with ⟨h2MN, hz20A⟩
  obtain ⟨hm1S, _, j₁, cz₁, maj₁, rfl, hamn₁⟩ := K.amn_spec h1MN
  obtain ⟨hm2S, _, j₂, cz₂, maj₂, rfl, hamn₂⟩ := K.amn_spec h2MN
  have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
  obtain ⟨c1u, c1v, majz₁, hsp₁⟩ := p9_i0a_pair_spec K hz10A heq₁
  obtain ⟨c2u, c2v, majz₂, hsp₂⟩ := p9_i0a_pair_spec K hz20A heq₂
  set a := K.coordOf (K.mMN (K.gOut j₁))
  have ha1 : 1 ≤ a.val := (K.i1a_spec (Finset.mem_sdiff.mp hm1S).1).1
  have hca2 : K.coordOf (K.mMN (K.gOut j₂)) = a := hopp.1.symm
  -- Neither gate can be `Type P` (`majz = cz`):
  have hnotP : ∀ (ja jb : Fin 256) (cza czb maja majb majza majzb cau cav cbu cbv : Bool) (za zb : Fin s),
      ja ≠ jb → K.coordOf (K.mMN (K.gOut jb)) = a →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate za) = cza → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) ja = maja) ∧
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) ja = !maja → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate za) = !cza)) →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate zb) = czb → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jb = majb) ∧
        (encodeSecpPoint (x • Secp256k1.gen) a = K.cInOf (K.mMN (K.gOut jb)) →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate zb) = !czb → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jb = !majb)) →
      (∀ xb, K.P.trace xb (.gate za) = !majza ↔ (K.P.trace xb (.gate u) = !cau ∧ K.P.trace xb (.gate v) = !cav)) →
      (∀ xb, K.P.trace xb (.gate zb) = !majzb ↔ (K.P.trace xb (.gate u) = !cbu ∧ K.P.trace xb (.gate v) = !cbv)) →
      majza = cza → False := by
    intro ja jb cza czb maja majb majza majzb cau cav cbu cbv za zb hjab _ hA hB hspa hspb hPa
    have hkill_child : ∀ (y : Fin s) (ca cb : Bool), ca ≠ cb →
        (∀ xb, K.P.trace xb (.gate za) = !majza → K.P.trace xb (.gate y) = !ca) →
        (∀ xb, K.P.trace xb (.gate y) = cb → K.P.trace xb (.gate zb) = majzb) → False := by
      intro y ca cb hnc h1 h2
      have hnot : (!ca) = cb := (bool_eq_not_of_ne_p8 (Ne.symm hnc)).symm
      by_cases hPb : majzb = czb
      · obtain ⟨k, hlo, hhi, hka, hkb⟩ := all4_output_pair_p8 ja jb hjab (!maja) (!majb)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hja : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) ja = !maja := by
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi ja, hka]
        have hzb : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate zb) = czb := by
          rw [← hPb]; exact h2 _ ((h1 _ (by rw [hPa]; exact (hA _ hne0).2 hja)).trans hnot)
        have hbad := (hB _ hne0).1 hzb
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi jb, hkb] at hbad; cases majb <;> cases hbad
      · have hNb : majzb = !czb := bool_eq_not_of_ne_p8 hPb
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat jb ja (Ne.symm hjab) a ha1 (!maja) (K.cInOf (K.mMN (K.gOut jb))) (!majb)
          fun x hx hja hxa => (hB x hx).2 hxa (by rw [← hNb]; exact h2 _ ((h1 _ (by rw [hPa]; exact (hA x hx).2 hja)).trans hnot))
    by_cases hcu : cau = cbu
    · by_cases hcv : cav = cbv
      · have hiff : ∀ xb, K.P.trace xb (.gate za) = !majza ↔ K.P.trace xb (.gate zb) = !majzb :=
          fun xb => by rw [hspa xb, hspb xb, hcu, hcv]
        by_cases hPb : majzb = czb
        · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat jb ja (Ne.symm hjab) a ha1 (!maja) (K.cInOf (K.mMN (K.gOut jb))) (!majb)
            fun x hx hja hxa => (hB x hx).2 hxa (by rw [← hPb]; exact (hiff _).mp (by rw [hPa]; exact (hA x hx).2 hja))
        · have hNb : majzb = !czb := bool_eq_not_of_ne_p8 hPb
          obtain ⟨k, hlo, hhi, hka, hkb⟩ := all4_output_pair_p8 ja jb hjab (!maja) (!majb)
          have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
          have hja : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) ja = !maja := by
            rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi ja, hka]
          have hzb : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate zb) = czb := by
            have h := (hiff _).mp (by rw [hPa]; exact (hA _ hne0).2 hja); rw [hNb, Bool.not_not] at h; exact h
          have hbad := (hB _ hne0).1 hzb
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi jb, hkb] at hbad; cases majb <;> cases hbad
      · exact hkill_child v cav cbv hcv (fun xb h => ((hspa xb).mp h).2) (i0_ctrl_p8 hspb).2
    · exact hkill_child u cau cbu hcu (fun xb h => ((hspa xb).mp h).1) (i0_ctrl_p8 hspb).1
  have hN1 : majz₁ = !cz₁ := by
    by_contra h; exact hnotP j₁ j₂ cz₁ cz₂ maj₁ maj₂ majz₁ majz₂ c1u c1v c2u c2v (K.zMN (K.gOut j₁)) (K.zMN (K.gOut j₂))
      hjne hca2 (fun x hx => ⟨(hamn₁ x hx).1, (hamn₁ x hx).2.1⟩)
      (fun x hx => ⟨(hamn₂ x hx).1, by rw [← hca2]; exact (hamn₂ x hx).2.2.1⟩) hsp₁ hsp₂ (bool_eq_of_ne_not_p8 h)
  have hN2 : majz₂ = !cz₂ := by
    by_contra h; exact hnotP j₂ j₁ cz₂ cz₁ maj₂ maj₁ majz₂ majz₁ c2u c2v c1u c1v (K.zMN (K.gOut j₂)) (K.zMN (K.gOut j₁))
      (Ne.symm hjne) rfl (fun x hx => ⟨(hamn₂ x hx).1, (hamn₂ x hx).2.1⟩)
      (fun x hx => ⟨(hamn₁ x hx).1, (hamn₁ x hx).2.2.1⟩) hsp₂ hsp₁ (bool_eq_of_ne_not_p8 h)
  have hdiff : c1u ≠ c2u ∨ c1v ≠ c2v := by
    by_contra hsame; push Not at hsame
    exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ hjne a ha1 (!maj₂) (K.cInOf (K.mMN (K.gOut j₁))) (!maj₁)
      fun x hx hj2 hxa => (hamn₁ x hx).2.2.1 hxa (by
        have hz2 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j₂))) = !cz₂ := (hamn₂ x hx).2.1 hj2
        rw [← hN1]; by_contra hnm
        have h1 := (hsp₁ _).mp (bool_eq_not_of_ne_p8 hnm)
        rw [hsame.1, hsame.2] at h1
        have h2 := (hsp₂ _).mpr h1
        rw [hN2, Bool.not_not] at h2; rw [hz2] at h2; cases cz₂ <;> cases h2)
  refine ⟨j₁, j₂, a, c1u, c1v, c2u, c2v, maj₁, maj₂, rfl, rfl, hjne, ha1, rfl, hca2, hopp.2, hdiff, ?_, ?_⟩
  · intro x hx
    refine ⟨fun ⟨hu1, hv1⟩ => (hamn₁ x hx).1 (by have h := (hsp₁ _).mpr ⟨hu1, hv1⟩; rw [hN1, Bool.not_not] at h; exact h),
      fun hxa hm1 => (hsp₁ _).mp (by rw [hN1, Bool.not_not]; exact (hamn₁ x hx).2.2.2 hxa hm1),
      fun hxa huv => (hamn₁ x hx).2.2.1 hxa (by
        rw [← hN1]; rcases huv with hu1 | hv1
        · exact (i0_ctrl_p8 hsp₁).1 _ hu1
        · exact (i0_ctrl_p8 hsp₁).2 _ hv1)⟩
  · intro x hx
    refine ⟨fun ⟨hu2, hv2⟩ => (hamn₂ x hx).1 (by have h := (hsp₂ _).mpr ⟨hu2, hv2⟩; rw [hN2, Bool.not_not] at h; exact h),
      fun hxa hm2 => (hsp₂ _).mp (by rw [hN2, Bool.not_not]; exact (hamn₂ x hx).2.2.2 (by rw [hca2]; exact hxa) hm2),
      fun hxa huv => (hamn₂ x hx).2.2.1 (by rw [hca2]; exact hxa) (by
        rw [← hN2]; rcases huv with hu2 | hv2
        · exact (i0_ctrl_p8 hsp₂).1 _ hu2
        · exact (i0_ctrl_p8 hsp₂).2 _ hv2)⟩

/-- **Universal Double-Counted Mantel Theorem (`p9_mantel_on_vertex_set`):**
On ANY vertex set `V : Finset (Fin s)` (applied identically to `V = K.U` AND to every colliding fiber
`V = fib(a) ⊆ K.S_1A`!), the total number of `A_MN_0A` gates, distinct `A_NN_hi_0A` child pairs, and `F_0A`
gates with both children in `V` satisfies:
1. **`2 * (A_V.card + TL_V.card + F_V.card) ≤ V.card * V.card`**,
2. When `K.R_1 = 0`: **`A_V.card + TL_V.card + F_V.card ≤ V.card * (V.card - 1) / 2`**! -/
private theorem p9_mantel_on_vertex_set {s : ℕ} (K : P8Ctx s) (V : Finset (Fin s)) :
    let A_V := K.A_MN_0A.filter fun u => K.leftChild (K.zMN u) ∈ V ∧ K.rightChild (K.zMN u) ∈ V
    let L_V := K.A_NN_hi_0A.filter fun u => K.leftChild (K.leafNN u) ∈ V ∧ K.rightChild (K.leafNN u) ∈ V
    let F_V := (K.F_L.filter fun v => v ∈ K.I_0A).filter fun v => K.leftChild v ∈ V ∧ K.rightChild v ∈ V
    let TL_V := L_V.image fun u => minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u))
    2 * (A_V.card + TL_V.card + F_V.card) ≤ V.card * V.card ∧
    (K.R_1 = 0 → A_V.card + TL_V.card + F_V.card ≤ V.card * (V.card - 1) / 2) := by
  intro A_V L_V F_V TL_V
  let kZ : Fin s → Fin s × Fin s := fun u => minMaxPairP8 (K.leftChild (K.zMN u)) (K.rightChild (K.zMN u))
  let kL : Fin s → Fin s × Fin s := fun u => minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u))
  let kF : Fin s → Fin s × Fin s := fun v => minMaxPairP8 (K.leftChild v) (K.rightChild v)
  let TZ := A_V.image kZ
  let TF := F_V.image kF
  let E₁ := TZ ∪ TL_V ∪ TF
  let E₂ := TZ.filter fun p => 2 ≤ (A_V.filter fun u => kZ u = p).card
  have hE21 : E₂ ⊆ E₁ := fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hp).1)
  have hE1V : ∀ p ∈ E₁, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 := by
    intro p hp
    have hmem_pair : ∀ {a b : Fin s}, a ∈ V → b ∈ V → a ≠ b →
        (minMaxPairP8 a b).1 ∈ V ∧ (minMaxPairP8 a b).2 ∈ V ∧ (minMaxPairP8 a b).1 < (minMaxPairP8 a b).2 := by
      intro a b ha hb hne
      have h := Finset.mem_filter.mp (minMaxPairP8_mem ha hb hne)
      exact ⟨(Finset.mem_product.mp h.1).1, (Finset.mem_product.mp h.1).2, h.2⟩
    rcases Finset.mem_union.mp hp with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩
        rcases Finset.mem_filter.mp hu with ⟨hu0A, hLV, hRV⟩
        exact hmem_pair hLV hRV (K.i0a_spec (Finset.mem_filter.mp hu0A).2).2.2.1
      · rcases Finset.mem_image.mp h2 with ⟨u, hu, rfl⟩
        rcases Finset.mem_filter.mp hu with ⟨hu0A, hLV, hRV⟩
        exact hmem_pair hLV hRV (K.i0a_spec (Finset.mem_filter.mp hu0A).2).2.2.1
    · rcases Finset.mem_image.mp h3 with ⟨v, hv, rfl⟩
      rcases Finset.mem_filter.mp hv with ⟨hv0A, hLV, hRV⟩
      exact hmem_pair hLV hRV (K.i0a_spec (Finset.mem_filter.mp hv0A).2).2.2.1
  -- Disjointness of `TZ, TL_V, TF` and `F_V.card = TF.card`:
  have hdisj_ZL : Disjoint TZ TL_V := by
    rw [Finset.disjoint_left]; intro p hpZ hpL
    rcases Finset.mem_image.mp hpZ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hpL with ⟨u₂, hu₂, hEq⟩
    exact K.amn_ann_same_pair_false (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 hEq.symm
  have hdisj_ZF : Disjoint TZ TF := by
    rw [Finset.disjoint_left]; intro p hpZ hpF
    rcases Finset.mem_image.mp hpZ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hpF with ⟨v₂, hv₂, hEq⟩
    exact p9_amn_f0a_same_pair_false K (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hv₂).1 hEq.symm
  have hdisj_LF : Disjoint TL_V TF := by
    rw [Finset.disjoint_left]; intro p hpL hpF
    rcases Finset.mem_image.mp hpL with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hpF with ⟨v₂, hv₂, hEq⟩
    exact p9_ann_f0a_same_pair_false K (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hv₂).1 hEq.symm
  have hTF_eq : TF.card = F_V.card :=
    Finset.card_image_of_injOn ((p9_f0a_kF_inj K).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  have hE1_card : E₁.card = TZ.card + TL_V.card + F_V.card := by
    have h1 : Disjoint (TZ ∪ TL_V) TF := Finset.disjoint_union_left.mpr ⟨hdisj_ZF, hdisj_LF⟩
    rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint hdisj_ZL, hTF_eq]
  -- Each fiber of `kZ` on `A_V` has card `≤ 2`, so `A_V.card = TZ.card + E₂.card`!
  have hfib_le2 : ∀ p ∈ TZ, (A_V.filter fun u => kZ u = p).card ≤ 2 := by
    intro p _; by_contra hgt
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < (A_V.filter fun u => kZ u = p).card)
    rcases Finset.mem_filter.mp hu₁ with ⟨h1A, hk1⟩; rcases Finset.mem_filter.mp hu₂ with ⟨h2A, hk2⟩; rcases Finset.mem_filter.mp hu₃ with ⟨h3A, hk3⟩
    have h12p := (K.amn_0a_same_pair_opp_m (Finset.mem_filter.mp h1A).1 (Finset.mem_filter.mp h2A).1 h12 (hk1.trans hk2.symm)).2
    have h13p := (K.amn_0a_same_pair_opp_m (Finset.mem_filter.mp h1A).1 (Finset.mem_filter.mp h3A).1 h13 (hk1.trans hk3.symm)).2
    have h23p := (K.amn_0a_same_pair_opp_m (Finset.mem_filter.mp h2A).1 (Finset.mem_filter.mp h3A).1 h23 (hk2.trans hk3.symm)).2
    rw [h23p, Bool.not_not] at h12p; rw [h13p] at h12p
    cases h3 : K.cInOf (K.mMN u₃) <;> rw [h3] at h12p <;> cases h12p
  have hAV_eq : A_V.card = TZ.card + E₂.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := kZ) (s := A_V) (t := TZ) (fun u hu => Finset.mem_image_of_mem kZ hu)]
    have hsum : ∑ p ∈ TZ, (A_V.filter fun u => kZ u = p).card =
        ∑ p ∈ TZ, (1 + if 2 ≤ (A_V.filter fun u => kZ u = p).card then 1 else 0) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpos : 1 ≤ (A_V.filter fun u => kZ u = p).card := by
        rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
      have hle := hfib_le2 p hp
      split_ifs <;> omega
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole]
    rfl
  -- Part (2): When `K.R_1 = 0`, `E₂ = ∅`!
  have hR0_case : K.R_1 = 0 → A_V.card + TL_V.card + F_V.card ≤ V.card * (V.card - 1) / 2 := by
    intro hR0
    have hE20 : E₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hge2⟩
      obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A_V.filter fun u => kZ u = p).card)
      rcases Finset.mem_filter.mp hu₁ with ⟨h1A, hk1⟩; rcases Finset.mem_filter.mp hu₂ with ⟨h2A, hk2⟩
      have hopp := K.amn_0a_same_pair_opp_m (Finset.mem_filter.mp h1A).1 (Finset.mem_filter.mp h2A).1 h12 (hk1.trans hk2.symm)
      have hm1S := (K.amn_spec (Finset.mem_filter.mp (Finset.mem_filter.mp h1A).1).1).1
      have hm2S := (K.amn_spec (Finset.mem_filter.mp (Finset.mem_filter.mp h2A).1).1).1
      have hm_ne : K.mMN u₁ ≠ K.mMN u₂ := fun h => by
        have hp2 := hopp.2; rw [h] at hp2; cases c : K.cInOf (K.mMN u₂) <;> rw [c] at hp2 <;> cases hp2
      have himg : (K.S_1A.erase (K.mMN u₁)).image K.coordOf = K.S_1A.image K.coordOf := by
        ext c; simp only [Finset.mem_image]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact ⟨w, Finset.mem_of_mem_erase hw, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          by_cases h1 : w = K.mMN u₁
          · subst h1; exact ⟨K.mMN u₂, Finset.mem_erase.mpr ⟨hm_ne.symm, hm2S⟩, hopp.1.symm⟩
          · exact ⟨w, Finset.mem_erase.mpr ⟨h1, hw⟩, rfl⟩
      have hcard_er := Finset.card_erase_add_one hm1S
      have hle_img : (K.S_1A.image K.coordOf).card ≤ (K.S_1A.erase (K.mMN u₁)).card := by
        rw [← himg]; exact Finset.card_image_le
      unfold P8Ctx.R_1 at hR0; omega
    have hE1_sub : E₁ ⊆ (V ×ˢ V).filter fun p => p.1 < p.2 := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hE1V p hp).1, (hE1V p hp).2.1⟩, (hE1V p hp).2.2⟩
    have hcard_lt : ((V ×ˢ V).filter fun p => p.1 < p.2).card ≤ V.card * (V.card - 1) / 2 := by
      let P := (V ×ˢ V).filter fun p => p.1 < p.2
      have hdisj_sw : Disjoint P (P.image Prod.swap) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_image.mp hp2 with ⟨q, hq, hqp⟩
        have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hq).2
        rw [← hqp] at h1; exact lt_asymm h1 h2
      have hdisj_d : Disjoint (P ∪ P.image Prod.swap) (V.image fun x => (x, x)) := by
        rw [Finset.disjoint_left]; intro p hp hd
        rcases Finset.mem_image.mp hd with ⟨x, _, rfl⟩
        rcases Finset.mem_union.mp hp with h1 | h2
        · exact lt_irrefl _ (Finset.mem_filter.mp h1).2
        · rcases Finset.mem_image.mp h2 with ⟨q, hq, hqx⟩
          have hlt := (Finset.mem_filter.mp hq).2
          have hq1 : q.2 = x := congrArg Prod.fst hqx
          have hq2 : q.1 = x := congrArg Prod.snd hqx
          rw [hq1, hq2] at hlt; exact lt_irrefl _ hlt
      have hsub_all : (P ∪ P.image Prod.swap) ∪ (V.image fun x => (x, x)) ⊆ V ×ˢ V := by
        intro p hp; rcases Finset.mem_union.mp hp with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
            exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2,
              (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1⟩
        · rcases Finset.mem_image.mp h3 with ⟨x, hx, rfl⟩; exact Finset.mem_product.mpr ⟨hx, hx⟩
      have hc := Finset.card_le_card hsub_all
      rw [Finset.card_union_of_disjoint hdisj_d, Finset.card_union_of_disjoint hdisj_sw,
        Finset.card_image_of_injective P Prod.swap_injective,
        Finset.card_image_of_injective V (fun _ _ h => congrArg Prod.fst h), Finset.card_product] at hc
      have hsq : V.card * (V.card - 1) + V.card = V.card * V.card := by
        cases hcV : V.card with
        | zero => simp
        | succ k => simp [Nat.mul_succ, Nat.succ_mul]
      dsimp only [P] at hc
      omega
    have hE1_le := le_trans (Finset.card_le_card hE1_sub) hcard_lt
    rw [hE20, Finset.card_empty, add_zero] at hAV_eq
    omega
  -- Part (1): Triangle-exclusion `hno_tri` → `p9_graph_mantel_aux`!
  have hno_tri : ∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, u ≠ v → u ≠ w → v ≠ w →
      minMaxPairP8 u v ∈ E₂ → minMaxPairP8 u w ∈ E₂ → minMaxPairP8 v w ∉ E₁ := by
    intro u _ v _ w _ huv huw hvw huv2 huw2 hvw1
    have huv_ge2 : 2 ≤ (A_V.filter fun x => kZ x = minMaxPairP8 u v).card := (Finset.mem_filter.mp huv2).2
    have huw_ge2 : 2 ≤ (A_V.filter fun x => kZ x = minMaxPairP8 u w).card := (Finset.mem_filter.mp huw2).2
    obtain ⟨g₁, hg₁f, g₂, hg₂f, hne_g⟩ := Finset.one_lt_card.mp (by omega : 1 < (A_V.filter fun x => kZ x = minMaxPairP8 u v).card)
    obtain ⟨h₁, hh₁f, h₂, hh₂f, hne_h⟩ := Finset.one_lt_card.mp (by omega : 1 < (A_V.filter fun x => kZ x = minMaxPairP8 u w).card)
    rcases Finset.mem_filter.mp hg₁f with ⟨hg₁V, hkg₁⟩; rcases Finset.mem_filter.mp hg₂f with ⟨hg₂V, hkg₂⟩
    rcases Finset.mem_filter.mp hh₁f with ⟨hh₁V, hkh₁⟩; rcases Finset.mem_filter.mp hh₂f with ⟨hh₂V, hkh₂⟩
    have hg₁0A := (Finset.mem_filter.mp hg₁V).1; have hg₂0A := (Finset.mem_filter.mp hg₂V).1
    have hh₁0A := (Finset.mem_filter.mp hh₁V).1; have hh₂0A := (Finset.mem_filter.mp hh₂V).1
    obtain ⟨jg₁, jg₂, a, cg1u, cg1v, cg2u, cg2v, majg₁, majg₂, rfl, rfl, hjg12, ha1, hca1, hca2, hoppg, hdiffg, hspg1, hspg2⟩ :=
      p9_double_z4_spec K hg₁0A hg₂0A hne_g hkg₁ hkg₂
    obtain ⟨jh₁, jh₂, b, ch1u, ch1w, ch2u, ch2w, majh₁, majh₂, rfl, rfl, hjh12, hb1, hcb1, hcb2, hopph, hdiffh, hsph1, hsph2⟩ :=
      p9_double_z4_spec K hh₁0A hh₂0A hne_h hkh₁ hkh₂
    -- `{jg₁, jg₂}` and `{jh₁, jh₂}` are disjoint (since `minMaxPairP8 u v ≠ minMaxPairP8 u w` because `v ≠ w`!)
    have hpair_uv_uw : minMaxPairP8 u v ≠ minMaxPairP8 u w := fun h => by
      rcases minMaxPairP8_eq_iff h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hvw h2
      · exact huw h1
    have hpair_uv_vw : minMaxPairP8 u v ≠ minMaxPairP8 v w := fun h => by
      rcases minMaxPairP8_eq_iff h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv h1
      · exact huw h1
    have hpair_uw_vw : minMaxPairP8 u w ≠ minMaxPairP8 v w := fun h => by
      rcases minMaxPairP8_eq_iff h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv h1
      · exact huw h1
    have hj_gh : ∀ jg ∈ ({jg₁, jg₂} : Finset (Fin 256)), ∀ jh ∈ ({jh₁, jh₂} : Finset (Fin 256)), jg ≠ jh := by
      intro jg hjg jh hjh heqj; subst heqj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjg hjh
      rcases hjg with rfl | rfl <;> rcases hjh with rfl | rfl
      · exact hpair_uv_uw (hkg₁.symm.trans hkh₁)
      · exact hpair_uv_uw (hkg₁.symm.trans hkh₂)
      · exact hpair_uv_uw (hkg₂.symm.trans hkh₁)
      · exact hpair_uv_uw (hkg₂.symm.trans hkh₂)
    have hjg1h1 : jg₁ ≠ jh₁ := hj_gh jg₁ (by simp) jh₁ (by simp)
    have hjg1h2 : jg₁ ≠ jh₂ := hj_gh jg₁ (by simp) jh₂ (by simp)
    have hjg2h1 : jg₂ ≠ jh₁ := hj_gh jg₂ (by simp) jh₁ (by simp)
    have hjg2h2 : jg₂ ≠ jh₂ := hj_gh jg₂ (by simp) jh₂ (by simp)
    -- Classify the witness `r` of `minMaxPairP8 v w ∈ E₁` into a uniform interface:
    -- `crv, crw`: controlling polarities on `v, w`;
    -- either `r` is Type-P (`0`-coord force `v = !crv` via `jr`, AND `(v = crv ∨ w = crw) ⇒ kr`),
    -- or `r ∈ F_V` (`1`-coord `d` force `v = !crv` via `jr`, AND `(v = crv ∨ w = crw) ⇒ kr`),
    -- or `r ∈ L_V` Type-N (`(v = !crv ∧ w = !crw) ⇒ kr = majr`, AND `(v = crv ∨ w = crw) ∧ k_js = !majs ⇒ kr = !majr`),
    -- or `r ∈ A_V` Type-N (`(v = !crv ∧ w = !crw) ⇒ kr = majr`, AND `(v = crv ∨ w = crw) ∧ x_{c_r} = cIn_r ⇒ kr = !majr`)!
    have hkill_from_r :
        ∀ (crv crw : Bool) (jr : Fin 256),
          jr ≠ jg₁ → jr ≠ jg₂ → jr ≠ jh₁ → jr ≠ jh₂ →
          -- Property A: whenever `(x_p = xp, k_{jsrc} = bsrc) ⇒ (v = crv ∨ w = crw)` (with `jsrc ∈ {jg₁, jg₂, jh₁, jh₂}`),
          --             contradiction UNLESS `r` is `A_V` Type-N with `coord = p ∧ cIn = !xp`!
          -- Property B: if `r` is Type-P or `F_V`, `(v = !crv)` forces `k_{jg₁} = majg₁ ∨ k_{jg₂} = majg₂` contradiction when `cg1u ≠ cg2u ∧ cg1v = crv ∧ cg2v = crv`!
          -- Property C: if `r` is Type-N (`A_V` or `L_V`), `(v = !crv ∧ w = !crw) ⇒ k_{jr} = majr`!
          ((∃ (d : Fin 513) (majr : Bool),
              (1 ≤ d.val) ∧
              -- Type-P (`A_V`/`L_V`) OR `F_V`:
              (∀ (p : Fin 513) (jsrc : Fin 256) (xp bsrc : Bool), 1 ≤ p.val → jsrc ≠ jr →
                (∀ x : ZMod Secp256k1.n, x ≠ 0 → encodeSecpPoint (x • Secp256k1.gen) p = xp →
                  K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jsrc = bsrc →
                  K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = crv ∨
                  K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate w) = crw) → False) ∧
              (∀ (b1 b2 : Bool),
                (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !crv →
                  K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jg₁ = b1 ∨
                  K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jg₂ = b2) → False)) ∨
           (∃ (majr : Bool) (copt : Option (Fin 513 × Bool)),
              (∀ x : ZMod Secp256k1.n, x ≠ 0 →
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !crv →
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate w) = !crw →
                K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jr = majr) ∧
              (∀ (p : Fin 513) (jsrc : Fin 256) (xp bsrc : Bool), 1 ≤ p.val →
                jsrc ∈ ({jg₁, jg₂, jh₁, jh₂} : Finset (Fin 256)) →
                copt ≠ some (p, !xp) →
                (∀ x : ZMod Secp256k1.n, x ≠ 0 → encodeSecpPoint (x • Secp256k1.gen) p = xp →
                  K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jsrc = bsrc →
                  K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = crv ∨
                  K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate w) = crw) → False))) →
          False := by
      intro crv crw jr hjrg1 hjrg2 hjrh1 hjrh2 hspec
      -- Helper to run the unified `a ≠ b` and `a = b` contradiction!
      by_cases hab : a = b
      · -- Case 2: `a = b`! WLOG pair `(g_f, h_f)` at `x_a = false` and `(g_t, h_t)` at `x_a = true`!
        have hgf_ex : ∃ (jgf jgt : Fin 256) (cgfu cgfv cgtu cgtv majgf majgt : Bool),
            jgf ∈ ({jg₁, jg₂} : Finset (Fin 256)) ∧ jgt ∈ ({jg₁, jg₂} : Finset (Fin 256)) ∧
            jgf ≠ jgt ∧ (cgfu ≠ cgtu ∨ cgfv ≠ cgtv) ∧
            (∀ x : ZMod Secp256k1.n, x ≠ 0 →
              (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = !cgfu ∧
               K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !cgfv →
                K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jgf = majgf) ∧
              (encodeSecpPoint (x • Secp256k1.gen) a = false →
               K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jgf = majgf →
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = !cgfu ∧
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !cgfv) ∧
              (encodeSecpPoint (x • Secp256k1.gen) a = false →
               (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = cgfu ∨
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = cgfv) →
                K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jgf = !majgf)) ∧
            (∀ x : ZMod Secp256k1.n, x ≠ 0 →
              (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = !cgtu ∧
               K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !cgtv →
                K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jgt = majgt) ∧
              (encodeSecpPoint (x • Secp256k1.gen) a = true →
               K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jgt = majgt →
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = !cgtu ∧
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !cgtv) ∧
              (encodeSecpPoint (x • Secp256k1.gen) a = true →
               (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = cgtu ∨
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = cgtv) →
                K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jgt = !majgt)) := by
          cases hc1 : K.cInOf (K.mMN (K.gOut jg₁))
          · have hc2 : K.cInOf (K.mMN (K.gOut jg₂)) = true :=
              (by decide : ∀ a b : Bool, a = !b → a = false → b = true) _ _ hoppg hc1
            exact ⟨jg₁, jg₂, cg1u, cg1v, cg2u, cg2v, majg₁, majg₂, by simp, by simp, hjg12, hdiffg,
              fun x hx => by have h := hspg1 x hx; rw [hc1] at h; exact h,
              fun x hx => by have h := hspg2 x hx; rw [hc2] at h; exact h⟩
          · have hc2 : K.cInOf (K.mMN (K.gOut jg₂)) = false :=
              (by decide : ∀ a b : Bool, a = !b → a = true → b = false) _ _ hoppg hc1
            exact ⟨jg₂, jg₁, cg2u, cg2v, cg1u, cg1v, majg₂, majg₁, by simp, by simp, Ne.symm hjg12,
              hdiffg.imp Ne.symm Ne.symm,
              fun x hx => by have h := hspg2 x hx; rw [hc2] at h; exact h,
              fun x hx => by have h := hspg1 x hx; rw [hc1] at h; exact h⟩
        have hhf_ex : ∃ (jhf jht : Fin 256) (chfu chfw chtu chtw majhf majht : Bool),
            jhf ∈ ({jh₁, jh₂} : Finset (Fin 256)) ∧ jht ∈ ({jh₁, jh₂} : Finset (Fin 256)) ∧
            jhf ≠ jht ∧ (chfu ≠ chtu ∨ chfw ≠ chtw) ∧
            (∀ x : ZMod Secp256k1.n, x ≠ 0 →
              (encodeSecpPoint (x • Secp256k1.gen) a = false →
               K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jhf = majhf →
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = !chfu ∧
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate w) = !chfw)) ∧
            (∀ x : ZMod Secp256k1.n, x ≠ 0 →
              (encodeSecpPoint (x • Secp256k1.gen) a = true →
               K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jht = majht →
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = !chtu ∧
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate w) = !chtw)) := by
          subst hab
          cases hc1 : K.cInOf (K.mMN (K.gOut jh₁))
          · have hc2 : K.cInOf (K.mMN (K.gOut jh₂)) = true :=
              (by decide : ∀ a b : Bool, a = !b → a = false → b = true) _ _ hopph hc1
            exact ⟨jh₁, jh₂, ch1u, ch1w, ch2u, ch2w, majh₁, majh₂, by simp, by simp, hjh12, hdiffh,
              fun x hx => by have h := (hsph1 x hx).2.1; rw [hc1] at h; exact h,
              fun x hx => by have h := (hsph2 x hx).2.1; rw [hc2] at h; exact h⟩
          · have hc2 : K.cInOf (K.mMN (K.gOut jh₂)) = false :=
              (by decide : ∀ a b : Bool, a = !b → a = true → b = false) _ _ hopph hc1
            exact ⟨jh₂, jh₁, ch2u, ch2w, ch1u, ch1w, majh₂, majh₁, by simp, by simp, Ne.symm hjh12,
              hdiffh.imp Ne.symm Ne.symm,
              fun x hx => by have h := (hsph2 x hx).2.1; rw [hc2] at h; exact h,
              fun x hx => by have h := (hsph1 x hx).2.1; rw [hc1] at h; exact h⟩
        obtain ⟨jgf, jgt, cgfu, cgfv, cgtu, cgtv, majgf, majgt, hjgf_m, hjgt_m, hjgft, hdiffg', hgf_sp, hgt_sp⟩ := hgf_ex
        obtain ⟨jhf, jht, _, chfw, _, chtw, majhf, majht, hjhf_m, hjht_m, _, _, hhf_sp, hht_sp⟩ := hhf_ex
        have hjgf_ne_r : jgf ≠ jr := by simp only [Finset.mem_insert, Finset.mem_singleton] at hjgf_m; rcases hjgf_m with rfl | rfl <;> exact Ne.symm ‹_›
        have hjgt_ne_r : jgt ≠ jr := by simp only [Finset.mem_insert, Finset.mem_singleton] at hjgt_m; rcases hjgt_m with rfl | rfl <;> exact Ne.symm ‹_›
        have hjhf_ne_r : jhf ≠ jr := by simp only [Finset.mem_insert, Finset.mem_singleton] at hjhf_m; rcases hjhf_m with rfl | rfl <;> exact Ne.symm ‹_›
        have hjht_ne_r : jht ≠ jr := by simp only [Finset.mem_insert, Finset.mem_singleton] at hjht_m; rcases hjht_m with rfl | rfl <;> exact Ne.symm ‹_›
        have hjgf_ne_hf : jgf ≠ jhf := hj_gh jgf hjgf_m jhf hjhf_m
        have hjgt_ne_ht : jgt ≠ jht := hj_gh jgt hjgt_m jht hjht_m
        rcases hspec with ⟨_, _, _, hA, hB⟩ | ⟨majr, copt, hC, hA⟩
        · -- Subcase 2A: `r` is Type-P or `F_V`!
          by_cases h1 : cgfv ≠ crv
          · have hnot : (!cgfv) = crv := (bool_eq_not_of_ne_p8 (Ne.symm h1)).symm
            exact hA a jgf false majgf ha1 hjgf_ne_r fun x hx hxa hmg => Or.inl (((hgf_sp x hx).2.1 hxa hmg).2.trans hnot)
          · push Not at h1
            by_cases h2 : cgtv ≠ crv
            · have hnot : (!cgtv) = crv := (bool_eq_not_of_ne_p8 (Ne.symm h2)).symm
              exact hA a jgt true majgt ha1 hjgt_ne_r fun x hx hxa hmg => Or.inl (((hgt_sp x hx).2.1 hxa hmg).2.trans hnot)
            · push Not at h2
              have hcu_ne : cgfu ≠ cgtu := by rcases hdiffg' with hu | hv; exact hu; exact absurd (h1.trans h2.symm) hv
              have hbool_or : ∀ b0 a1 a2 : Bool, a1 ≠ a2 → b0 ≠ !a1 → b0 = !a2 := by decide
              have hpair_or : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
                  K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !crv →
                  K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jgf = majgf ∨
                  K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jgt = majgt := fun x hx hv_v => by
                by_cases hu_v : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate u) = !cgfu
                · exact Or.inl ((hgf_sp x hx).1 ⟨hu_v, h1.symm ▸ hv_v⟩)
                · exact Or.inr ((hgt_sp x hx).1 ⟨hbool_or _ cgfu cgtu hcu_ne hu_v, h2.symm ▸ hv_v⟩)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hjgf_m hjgt_m
              rcases hjgf_m with rfl | rfl <;> rcases hjgt_m with rfl | rfl
              · exact absurd rfl hjgft
              · exact hB majgf majgt hpair_or
              · exact hB majgt majgf fun x hx hv_v => (hpair_or x hx hv_v).symm
              · exact absurd rfl hjgft
        · -- Subcase 2B: `r` is Type-N (`A_V` or `L_V`)!
          by_cases h1 : cgfv = crv ∧ chfw = crw
          · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat jr jgf jhf (Ne.symm hjgf_ne_r) (Ne.symm hjhf_ne_r)
              hjgf_ne_hf a ha1 majgf majhf false majr fun x hx hgf hhf hxa =>
              hC x hx (h1.1 ▸ ((hgf_sp x hx).2.1 hxa hgf).2) (h1.2 ▸ (hhf_sp x hx hxa hhf).2)
          · by_cases h2 : cgtv = crv ∧ chtw = crw
            · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat jr jgt jht (Ne.symm hjgt_ne_r) (Ne.symm hjht_ne_r)
                hjgt_ne_ht a ha1 majgt majht true majr fun x hx hgt hht hxa =>
                hC x hx (h2.1 ▸ ((hgt_sp x hx).2.1 hxa hgt).2) (h2.2 ▸ (hht_sp x hx hxa hht).2)
            · have hf_kill : copt ≠ some (a, true) → False := fun hne_opt => by
                by_cases hgf_d : cgfv ≠ crv
                · have hnot : (!cgfv) = crv := (bool_eq_not_of_ne_p8 (Ne.symm hgf_d)).symm
                  exact hA a jgf false majgf ha1 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hjgf_m ⊢; rcases hjgf_m with rfl | rfl <;> simp)
                    hne_opt fun x hx hxa hmg => Or.inl (((hgf_sp x hx).2.1 hxa hmg).2.trans hnot)
                · have hgf_eq : cgfv = crv := Classical.not_not.mp hgf_d
                  have hhf_d : chfw ≠ crw := fun h => h1 ⟨hgf_eq, h⟩
                  have hnot : (!chfw) = crw := (bool_eq_not_of_ne_p8 (Ne.symm hhf_d)).symm
                  exact hA a jhf false majhf ha1 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hjhf_m ⊢; rcases hjhf_m with rfl | rfl <;> simp)
                    hne_opt fun x hx hxa hmh => Or.inr ((hhf_sp x hx hxa hmh).2.trans hnot)
              have ht_kill : copt ≠ some (a, false) → False := fun hne_opt => by
                by_cases hgt_d : cgtv ≠ crv
                · have hnot : (!cgtv) = crv := (bool_eq_not_of_ne_p8 (Ne.symm hgt_d)).symm
                  exact hA a jgt true majgt ha1 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hjgt_m ⊢; rcases hjgt_m with rfl | rfl <;> simp)
                    hne_opt fun x hx hxa hmg => Or.inl (((hgt_sp x hx).2.1 hxa hmg).2.trans hnot)
                · have hgt_eq : cgtv = crv := Classical.not_not.mp hgt_d
                  have hht_d : chtw ≠ crw := fun h => h2 ⟨hgt_eq, h⟩
                  have hnot : (!chtw) = crw := (bool_eq_not_of_ne_p8 (Ne.symm hht_d)).symm
                  exact hA a jht true majht ha1 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hjht_m ⊢; rcases hjht_m with rfl | rfl <;> simp)
                    hne_opt fun x hx hxa hmh => Or.inr ((hht_sp x hx hxa hmh).2.trans hnot)
              by_cases hopt : copt = some (a, true)
              · exact ht_kill (by rw [hopt]; intro h; cases h)
              · exact hf_kill hopt
      · -- Case 1: `a ≠ b`!
        have hbool_flip : ∀ a1 a2 c : Bool, a1 ≠ a2 → (!a1) ≠ c → (!a2) = c := by decide
        have hg_same_u : cg1u = cg2u := by
          by_contra hne_u
          by_cases h1 : (!cg1u) = ch1u
          · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat jh₁ jg₁ (Ne.symm hjg1h1) a b ha1 hb1 hab
              majg₁ (K.cInOf (K.mMN (K.gOut jg₁))) (K.cInOf (K.mMN (K.gOut jh₁))) (!majh₁)
              fun x hx hmg hxa hxb => (hsph1 x hx).2.2 hxb (Or.inl (((hspg1 x hx).2.1 hxa hmg).1.trans h1))
          · have h2 : (!cg2u) = ch1u := hbool_flip cg1u cg2u ch1u hne_u h1
            exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat jh₁ jg₂ (Ne.symm hjg2h1) a b ha1 hb1 hab
              majg₂ (K.cInOf (K.mMN (K.gOut jg₂))) (K.cInOf (K.mMN (K.gOut jh₁))) (!majh₁)
              fun x hx hmg hxa hxb => (hsph1 x hx).2.2 hxb (Or.inl (((hspg2 x hx).2.1 hxa hmg).1.trans h2))
        have hh_same_u : ch1u = ch2u := by
          by_contra hne_u
          by_cases h1 : (!ch1u) = cg1u
          · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat jg₁ jh₁ hjg1h1 b a hb1 ha1 (Ne.symm hab)
              majh₁ (K.cInOf (K.mMN (K.gOut jh₁))) (K.cInOf (K.mMN (K.gOut jg₁))) (!majg₁)
              fun x hx hmh hxb hxa => (hspg1 x hx).2.2 hxa (Or.inl (((hsph1 x hx).2.1 hxb hmh).1.trans h1))
          · have h2 : (!ch2u) = cg1u := hbool_flip ch1u ch2u cg1u hne_u h1
            exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat jg₁ jh₂ hjg1h2 b a hb1 ha1 (Ne.symm hab)
              majh₂ (K.cInOf (K.mMN (K.gOut jh₂))) (K.cInOf (K.mMN (K.gOut jg₁))) (!majg₁)
              fun x hx hmh hxb hxa => (hspg1 x hx).2.2 hxa (Or.inl (((hsph2 x hx).2.1 hxb hmh).1.trans h2))
        have hg_diff_v : cg1v ≠ cg2v := by rcases hdiffg with h | h; exact absurd hg_same_u h; exact h
        have hh_diff_w : ch1w ≠ ch2w := by rcases hdiffh with h | h; exact absurd hh_same_u h; exact h
        have hg_star : ∃ (jg : Fin 256) (xa_g bg : Bool), jg ∈ ({jg₁, jg₂} : Finset (Fin 256)) ∧
            ∀ x : ZMod Secp256k1.n, x ≠ 0 → encodeSecpPoint (x • Secp256k1.gen) a = xa_g →
              K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jg = bg →
              K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = crv := by
          by_cases h1 : (!cg1v) = crv
          · exact ⟨jg₁, K.cInOf (K.mMN (K.gOut jg₁)), majg₁, by simp, fun x hx hxa hmg => ((hspg1 x hx).2.1 hxa hmg).2.trans h1⟩
          · have h2 : (!cg2v) = crv := hbool_flip cg1v cg2v crv hg_diff_v h1
            exact ⟨jg₂, K.cInOf (K.mMN (K.gOut jg₂)), majg₂, by simp, fun x hx hxa hmg => ((hspg2 x hx).2.1 hxa hmg).2.trans h2⟩
        have hh_star : ∃ (jh : Fin 256) (xb_h bh : Bool), jh ∈ ({jh₁, jh₂} : Finset (Fin 256)) ∧
            ∀ x : ZMod Secp256k1.n, x ≠ 0 → encodeSecpPoint (x • Secp256k1.gen) b = xb_h →
              K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jh = bh →
              K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate w) = crw := by
          by_cases h1 : (!ch1w) = crw
          · exact ⟨jh₁, K.cInOf (K.mMN (K.gOut jh₁)), majh₁, by simp, fun x hx hxb hmh => ((hsph1 x hx).2.1 hxb hmh).2.trans h1⟩
          · have h2 : (!ch2w) = crw := hbool_flip ch1w ch2w crw hh_diff_w h1
            exact ⟨jh₂, K.cInOf (K.mMN (K.gOut jh₂)), majh₂, by simp, fun x hx hxb hmh => ((hsph2 x hx).2.1 hxb hmh).2.trans h2⟩
        obtain ⟨jg, xa_g, bg, hjg_m, hfg⟩ := hg_star
        obtain ⟨jh, xb_h, bh, hjh_m, hfh⟩ := hh_star
        have hjg_ne_r : jg ≠ jr := by simp only [Finset.mem_insert, Finset.mem_singleton] at hjg_m; rcases hjg_m with rfl | rfl <;> exact Ne.symm ‹_›
        rcases hspec with ⟨_, _, _, hA, _⟩ | ⟨_, copt, _, hA⟩
        · exact hA a jg xa_g bg ha1 hjg_ne_r fun x hx hxa hmg => Or.inl (hfg x hx hxa hmg)
        · by_cases hopt : copt = some (a, !xa_g)
          · have hne_b : copt ≠ some (b, !xb_h) := by
              rw [hopt]; intro heq; exact hab (congrArg Prod.fst (Option.some.inj heq))
            exact hA b jh xb_h bh hb1 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hjh_m ⊢; rcases hjh_m with rfl | rfl <;> simp)
              hne_b fun x hx hxb hmh => Or.inr (hfh x hx hxb hmh)
          · exact hA a jg xa_g bg ha1 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hjg_m ⊢; rcases hjg_m with rfl | rfl <;> simp)
              hopt fun x hx hxa hmg => Or.inl (hfg x hx hxa hmg)
    -- Now dispatch the 3 witness types for `minMaxPairP8 v w ∈ E₁`:
    rcases Finset.mem_union.mp hvw1 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · -- Witness `r ∈ A_V`:
        rcases Finset.mem_image.mp h1 with ⟨r, hrV, hkr⟩
        have hr0A := (Finset.mem_filter.mp hrV).1
        rcases Finset.mem_filter.mp hr0A with ⟨hrMN, hzr0A⟩
        obtain ⟨hmrS, _, jr, czr, majr, rfl, hamnr⟩ := K.amn_spec hrMN
        have hjrg1 : jr ≠ jg₁ := fun h => hpair_uv_vw (by rw [← hkg₁, ← hkr, h])
        have hjrg2 : jr ≠ jg₂ := fun h => hpair_uv_vw (by rw [← hkg₂, ← hkr, h])
        have hjrh1 : jr ≠ jh₁ := fun h => hpair_uw_vw (by rw [← hkh₁, ← hkr, h])
        have hjrh2 : jr ≠ jh₂ := fun h => hpair_uw_vw (by rw [← hkh₂, ← hkr, h])
        obtain ⟨crv, crw, majzr, hspr⟩ := p9_i0a_pair_spec K hzr0A hkr
        apply hkill_from_r crv crw jr hjrg1 hjrg2 hjrh1 hjrh2
        by_cases hPr : majzr = czr
        · left
          refine ⟨K.coordOf (K.mMN (K.gOut jr)), majr, (K.i1a_spec (Finset.mem_sdiff.mp hmrS).1).1, ?_, ?_⟩
          · intro p jsrc xp bsrc hp1 hne_sr hforce
            exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat jr jsrc (Ne.symm hne_sr) p hp1 bsrc xp majr
              fun x hx hbs hxp => (hamnr x hx).1 (by
                rw [← hPr]; rcases hforce x hx hxp hbs with hv_c | hw_c
                · exact (i0_ctrl_p8 hspr).1 _ hv_c
                · exact (i0_ctrl_p8 hspr).2 _ hw_c)
          · intro b1 b2 hor
            obtain ⟨k, hlo, hhi, hkr', hkg1', hkg2'⟩ :=
              all8_output_triple_p8 jr jg₁ jg₂ hjrg1 hjrg2 hjg12 (!majr) (!b1) (!b2)
            have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
            have hmr : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) jr = !majr := by
              rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi jr, hkr']
            have hv_nc : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate v) = !crv :=
              ((hspr _).mp (by rw [hPr]; exact (hamnr _ hne0).2.1 hmr)).1
            rcases hor _ hne0 hv_nc with hb1 | hb2
            · rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi jg₁, hkg1'] at hb1; cases b1 <;> cases hb1
            · rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi jg₂, hkg2'] at hb2; cases b2 <;> cases hb2
        · right
          have hNr : majzr = !czr := bool_eq_not_of_ne_p8 hPr
          set cr := K.coordOf (K.mMN (K.gOut jr))
          have hcr1 : 1 ≤ cr.val := (K.i1a_spec (Finset.mem_sdiff.mp hmrS).1).1
          refine ⟨majr, some (cr, K.cInOf (K.mMN (K.gOut jr))), ?_, ?_⟩
          · intro x hx hv_v hw_v
            exact (hamnr x hx).1 (by have h := (hspr _).mpr ⟨hv_v, hw_v⟩; rw [hNr, Bool.not_not] at h; exact h)
          · intro p jsrc xp bsrc hp1 hjsrc_m hne_opt hforce
            have hjne_sr : jr ≠ jsrc := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hjsrc_m
              rcases hjsrc_m with rfl | rfl | rfl | rfl <;> assumption
            by_cases hpc : p = cr
            · subst hpc
              have hxp_eq : xp = K.cInOf (K.mMN (K.gOut jr)) := by
                by_contra hneq
                exact hne_opt (by congr 1; exact Prod.ext rfl (bool_eq_not_of_ne_p8 (Ne.symm hneq)))
              exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat jr jsrc hjne_sr cr hp1 bsrc xp (!majr)
                fun x hx hbs hxp => (hamnr x hx).2.2.1 (by rwa [← hxp_eq]) (by
                  rw [← hNr]; rcases hforce x hx hxp hbs with hv_c | hw_c
                  · exact (i0_ctrl_p8 hspr).1 _ hv_c
                  · exact (i0_ctrl_p8 hspr).2 _ hw_c)
            · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat jr jsrc hjne_sr p cr hp1 hcr1 hpc
                bsrc xp (K.cInOf (K.mMN (K.gOut jr))) (!majr)
                fun x hx hbs hxp hxc => (hamnr x hx).2.2.1 hxc (by
                  rw [← hNr]; rcases hforce x hx hxp hbs with hv_c | hw_c
                  · exact (i0_ctrl_p8 hspr).1 _ hv_c
                  · exact (i0_ctrl_p8 hspr).2 _ hw_c)
      · -- Witness `r ∈ L_V`:
        rcases Finset.mem_image.mp h2 with ⟨r, hrV, hkr⟩
        have hr0A := (Finset.mem_filter.mp hrV).1
        rcases Finset.mem_filter.mp hr0A with ⟨hrhi, hzr0A⟩
        obtain ⟨jr, _, czr, rfl, hpair, hsib, ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon hrhi
        obtain ⟨js, rfl, hjsj, hsps⟩ := hsib us hus hus_ne hus_rd
        -- `A_NN` is disjoint from `A_MN`, so `jr, js ∉ {jg₁, jg₂, jh₁, jh₂}`!
        have hNN_ne_MN : ∀ (ja jm : Fin 256), K.gOut ja ∈ K.A_NN → K.gOut jm ∈ K.A_MN → ja ≠ jm := fun ja jm ha hm heq => by
          rw [heq] at ha
          have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hm).2
          rcases h2 with ⟨hL, _⟩ | ⟨_, hR⟩
          · exact h1.1 hL
          · exact h1.2 hR
        have hjrNN := (Finset.mem_sdiff.mp hrhi).1
        have hjrg1 : jr ≠ jg₁ := hNN_ne_MN jr jg₁ hjrNN (Finset.mem_filter.mp hg₁0A).1
        have hjrg2 : jr ≠ jg₂ := hNN_ne_MN jr jg₂ hjrNN (Finset.mem_filter.mp hg₂0A).1
        have hjrh1 : jr ≠ jh₁ := hNN_ne_MN jr jh₁ hjrNN (Finset.mem_filter.mp hh₁0A).1
        have hjrh2 : jr ≠ jh₂ := hNN_ne_MN jr jh₂ hjrNN (Finset.mem_filter.mp hh₂0A).1
        have hjsg1 : js ≠ jg₁ := hNN_ne_MN js jg₁ hus (Finset.mem_filter.mp hg₁0A).1
        have hjsg2 : js ≠ jg₂ := hNN_ne_MN js jg₂ hus (Finset.mem_filter.mp hg₂0A).1
        have hjsh1 : js ≠ jh₁ := hNN_ne_MN js jh₁ hus (Finset.mem_filter.mp hh₁0A).1
        have hjsh2 : js ≠ jh₂ := hNN_ne_MN js jh₂ hus (Finset.mem_filter.mp hh₂0A).1
        obtain ⟨crv, crw, majzr, hspr⟩ := p9_i0a_pair_spec K hzr0A hkr
        apply hkill_from_r crv crw jr hjrg1 hjrg2 hjrh1 hjrh2
        by_cases hPr : majzr = czr
        · left
          refine ⟨a, K.majOutOf jr, ha1, ?_, ?_⟩
          · intro p jsrc xp bsrc hp1 hne_sr hforce
            exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat jr jsrc (Ne.symm hne_sr) p hp1 bsrc xp (K.majOutOf jr)
              fun x hx hbs hxp => (hpair x hx).2.2 (by
                rw [← hPr]; rcases hforce x hx hxp hbs with hv_c | hw_c
                · exact (i0_ctrl_p8 hspr).1 _ hv_c
                · exact (i0_ctrl_p8 hspr).2 _ hw_c)
          · intro b1 b2 hor
            obtain ⟨k, hlo, hhi, hkr', hkg1', hkg2'⟩ :=
              all8_output_triple_p8 jr jg₁ jg₂ hjrg1 hjrg2 hjg12 (!(K.majOutOf jr)) (!b1) (!b2)
            have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
            have hmr : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) jr = !(K.majOutOf jr) := by
              rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi jr, hkr']
            have hv_nc : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate v) = !crv :=
              ((hspr _).mp (by rw [hPr]; exact ((hpair _ hne0).1.mp hmr).2)).1
            rcases hor _ hne0 hv_nc with hb1 | hb2
            · rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi jg₁, hkg1'] at hb1; cases b1 <;> cases hb1
            · rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi jg₂, hkg2'] at hb2; cases b2 <;> cases hb2
        · right
          have hNr : majzr = !czr := bool_eq_not_of_ne_p8 hPr
          refine ⟨K.majOutOf jr, none, ?_, ?_⟩
          · intro x hx hv_v hw_v
            exact (hpair x hx).2.2 (by have h := (hspr _).mpr ⟨hv_v, hw_v⟩; rw [hNr, Bool.not_not] at h; exact h)
          · intro p jsrc xp bsrc hp1 hjsrc_m _ hforce
            have hjne_sr : jr ≠ jsrc := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hjsrc_m
              rcases hjsrc_m with rfl | rfl | rfl | rfl <;> assumption
            have hjs_ne_sr : jsrc ≠ js := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hjsrc_m
              rcases hjsrc_m with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›
            exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat jr jsrc js hjne_sr (Ne.symm hjsj) hjs_ne_sr
              p hp1 bsrc (!(K.majOutOf js)) xp (!(K.majOutOf jr))
              fun x hx hbs hms hxp => (hsps x hx).2.1 hms (by
                rw [← hNr]; rcases hforce x hx hxp hbs with hv_c | hw_c
                · exact (i0_ctrl_p8 hspr).1 _ hv_c
                · exact (i0_ctrl_p8 hspr).2 _ hw_c)
    · -- Witness `r ∈ F_V`:
      rcases Finset.mem_image.mp h3 with ⟨r, hrV, hkr⟩
      have hr0A := (Finset.mem_filter.mp hrV).1
      obtain ⟨jr, dr, cur, huL, _, hdr1, _, hevr⟩ := K.fl_spec (Finset.mem_filter.mp hr0A).1
      have hL_ne_MN : ∀ (jm : Fin 256), K.gOut jm ∈ K.A_MN → jr ≠ jm := fun jm hm heq => by
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
        have hl := (Finset.mem_filter.mp huL).2.1
        rw [heq] at hl; unfold isAndTypeB2Op at ha; simp [hl] at ha
      have hjrg1 : jr ≠ jg₁ := hL_ne_MN jg₁ (Finset.mem_filter.mp hg₁0A).1
      have hjrg2 : jr ≠ jg₂ := hL_ne_MN jg₂ (Finset.mem_filter.mp hg₂0A).1
      have hjrh1 : jr ≠ jh₁ := hL_ne_MN jh₁ (Finset.mem_filter.mp hh₁0A).1
      have hjrh2 : jr ≠ jh₂ := hL_ne_MN jh₂ (Finset.mem_filter.mp hh₂0A).1
      obtain ⟨crv, crw, majzr, hspr⟩ := p9_i0a_pair_spec K (Finset.mem_filter.mp hr0A).2 hkr
      apply hkill_from_r crv crw jr hjrg1 hjrg2 hjrh1 hjrh2
      left
      refine ⟨dr, majzr, hdr1, ?_, ?_⟩
      · intro p jsrc xp bsrc hp1 hne_sr hforce
        let T : Finset (Fin 513) := {p, dr}
        have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> assumption
        have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := p) (b := dr)) (by decide)
        let f : Fin 513 → Bool := fun d => if d = p then xp else false
        exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat jr jsrc (Ne.symm hne_sr) T hT1 hT3
          bsrc f (xor cur (xor majzr (f dr))) fun x hx hbs hm => by
            have hxp : encodeSecpPoint (x • Secp256k1.gen) p = xp := by simpa [f] using hm p (by simp [T])
            have hrm : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate r) = majzr := by
              rcases hforce x hx hxp hbs with hv_c | hw_c
              · exact (i0_ctrl_p8 hspr).1 _ hv_c
              · exact (i0_ctrl_p8 hspr).2 _ hw_c
            rw [hevr x hx, hrm, hm dr (by simp [T])]
      · intro b1 b2 hor
        exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat jg₁ jr jg₂ (Ne.symm hjrg1) hjg12 hjrg2
          dr hdr1 (xor cur (!majzr)) (!b2) false b1 fun x hx hmr hmb2 hxd => by
            have hrv := hevr x hx; rw [hmr, hxd] at hrv
            have hr_nm : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate r) = !majzr := by
              have hs := xor_solve_p8 hrv; rw [hs]; cases cur <;> cases majzr <;> decide
            have hv_nc : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !crv := ((hspr _).mp hr_nm).1
            rcases hor x hx hv_nc with hb1 | hb2
            · exact hb1
            · exfalso; rw [hmb2] at hb2; cases b2 <;> cases hb2
  have hmantel := p9_graph_mantel_aux V E₁ E₂ hE21 hE1V hno_tri
  refine ⟨?_, hR0_case⟩
  omega

/-! ### 2B-3. Exact Bucket Decompositions (`A_MN_0A`, `A_NN_hi_0A`) & Joint `B_e0 + L_e0 ≤ 4 * U` -/

/-- Exact `B_coll2 / B_opp / B_coll1 / B_e0` decomposition of `K.A_MN_0A \ K.Z_4` preserving
per-fiber bounds for Push #9's convex-quadratic fiber bound and joint `B_e0 + L_e0` bound. -/
private theorem p9_amn_0a_decomp {s : ℕ} (K : P8Ctx s) :
    let A_rem := K.A_MN_0A \ K.Z_4
    let B_coll2 := A_rem.filter fun u =>
      K.leftChild (K.zMN u) ∈ K.S_1A ∧ K.rightChild (K.zMN u) ∈ K.S_1A ∧
      K.coordOf (K.leftChild (K.zMN u)) = K.coordOf (K.rightChild (K.zMN u))
    let isOpp : Fin s → Fin s → Prop := fun u y =>
      y ∈ K.S_1A ∧ K.coordOf y = K.coordOf (K.mMN u) ∧ K.cInOf y = !(K.cInOf (K.mMN u))
    let B_opp := (A_rem \ B_coll2).filter fun u =>
      (isOpp u (K.leftChild (K.zMN u)) ∧ K.rightChild (K.zMN u) ∈ K.U) ∨
      (isOpp u (K.rightChild (K.zMN u)) ∧ K.leftChild (K.zMN u) ∈ K.U)
    let B_coll1 := (A_rem \ (B_coll2 ∪ B_opp)).filter fun u =>
      K.leftChild (K.zMN u) ∉ K.U ∧ K.rightChild (K.zMN u) ∉ K.U
    let B_e0 := A_rem \ (B_coll2 ∪ B_opp ∪ B_coll1)
    A_rem.card ≤ B_coll2.card + B_opp.card + B_coll1.card + B_e0.card ∧
    B_opp.card ≤ K.S_opp_coll.card * K.U.card ∧
    B_coll1.card ≤ K.S_opp_coll.card ∧
    (∀ u ∈ B_e0, u ∈ K.A_MN_0A ∧ K.eUOf (K.zMN u) ∈ K.U) ∧
    (∀ e ∈ K.U, ∀ ce : Bool, (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = ce).card ≤ 2) := by
  intro A_rem B_coll2 isOpp B_opp B_coll1 B_e0
  have hisOpp_mem : ∀ u ∈ K.A_MN, ∀ y, isOpp u y → y ∈ K.S_opp_coll := fun u hu y ⟨hyS, hc, hp⟩ => by
    have hmS := (K.amn_spec hu).1
    exact Finset.mem_filter.mpr ⟨hyS, K.mMN u, hmS, hc.symm, by rw [hp, Bool.not_not]⟩
  have hcover : A_rem ⊆ B_coll2 ∪ B_opp ∪ B_coll1 ∪ B_e0 := fun u hu => by
    by_cases h1 : u ∈ B_coll2 ∪ B_opp ∪ B_coll1
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, h1⟩)
  have hsum_le : A_rem.card ≤ B_coll2.card + B_opp.card + B_coll1.card + B_e0.card := by
    calc A_rem.card
        ≤ (B_coll2 ∪ B_opp ∪ B_coll1 ∪ B_e0).card := Finset.card_le_card hcover
      _ ≤ (B_coll2 ∪ B_opp ∪ B_coll1).card + B_e0.card := Finset.card_union_le _ _
      _ ≤ (B_coll2 ∪ B_opp).card + B_coll1.card + B_e0.card := by have := Finset.card_union_le (B_coll2 ∪ B_opp) B_coll1; omega
      _ ≤ B_coll2.card + B_opp.card + B_coll1.card + B_e0.card := by have := Finset.card_union_le B_coll2 B_opp; omega
  have hB_opp : B_opp.card ≤ K.S_opp_coll.card * K.U.card := by
    let fOpp : Fin s → Fin s × Fin s := fun u =>
      if K.rightChild (K.zMN u) ∈ K.U then (K.leftChild (K.zMN u), K.rightChild (K.zMN u))
      else (K.rightChild (K.zMN u), K.leftChild (K.zMN u))
    have hmem : ∀ u ∈ B_opp, fOpp u ∈ K.S_opp_coll ×ˢ K.U := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huS, hLR⟩
      have hu0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huS).1).1
      have huMN := (Finset.mem_filter.mp hu0A).1
      have hnotZ4 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huS).1).2
      rcases hLR with ⟨hoL, hRU⟩ | ⟨hoR, hLU⟩
      · dsimp only [fOpp]; simp only [hRU, ↓reduceIte]
        exact Finset.mem_product.mpr ⟨hisOpp_mem u huMN _ hoL, hRU⟩
      · have hRnU : K.rightChild (K.zMN u) ∉ K.U := fun hRU => hnotZ4 (Finset.mem_filter.mpr ⟨hu0A, hLU, hRU⟩)
        dsimp only [fOpp]; simp only [hRnU, ↓reduceIte]
        exact Finset.mem_product.mpr ⟨hisOpp_mem u huMN _ hoR, hLU⟩
    have hinj : Set.InjOn fOpp B_opp := by
      intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
      rcases Finset.mem_filter.mp hu₁ with ⟨hu₁S, hLR₁⟩; rcases Finset.mem_filter.mp hu₂ with ⟨hu₂S, hLR₂⟩
      have hu₁0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₁S).1).1
      have hu₂0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₂S).1).1
      have hnotZ4₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₁S).1).2
      have hnotZ4₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₂S).1).2
      have h1_pair : minMaxPairP8 (K.leftChild (K.zMN u₁)) (K.rightChild (K.zMN u₁)) = minMaxPairP8 (fOpp u₁).1 (fOpp u₁).2 ∧
                     K.cInOf (fOpp u₁).1 = !(K.cInOf (K.mMN u₁)) := by
        rcases hLR₁ with ⟨hoL, hRU⟩ | ⟨hoR, hLU⟩
        · have hf1 : fOpp u₁ = (K.leftChild (K.zMN u₁), K.rightChild (K.zMN u₁)) := by dsimp only [fOpp]; split_ifs; rfl
          rw [hf1]; exact ⟨rfl, hoL.2.2⟩
        · have hRnU : K.rightChild (K.zMN u₁) ∉ K.U := fun hRU => hnotZ4₁ (Finset.mem_filter.mpr ⟨hu₁0A, hLU, hRU⟩)
          have hf1 : fOpp u₁ = (K.rightChild (K.zMN u₁), K.leftChild (K.zMN u₁)) := by dsimp only [fOpp]; split_ifs; rfl
          rw [hf1]; exact ⟨minMaxPairP8_comm _ _, hoR.2.2⟩
      have h2_pair : minMaxPairP8 (K.leftChild (K.zMN u₂)) (K.rightChild (K.zMN u₂)) = minMaxPairP8 (fOpp u₂).1 (fOpp u₂).2 ∧
                     K.cInOf (fOpp u₂).1 = !(K.cInOf (K.mMN u₂)) := by
        rcases hLR₂ with ⟨hoL, hRU⟩ | ⟨hoR, hLU⟩
        · have hf2 : fOpp u₂ = (K.leftChild (K.zMN u₂), K.rightChild (K.zMN u₂)) := by dsimp only [fOpp]; split_ifs; rfl
          rw [hf2]; exact ⟨rfl, hoL.2.2⟩
        · have hRnU : K.rightChild (K.zMN u₂) ∉ K.U := fun hRU => hnotZ4₂ (Finset.mem_filter.mpr ⟨hu₂0A, hLU, hRU⟩)
          have hf2 : fOpp u₂ = (K.rightChild (K.zMN u₂), K.leftChild (K.zMN u₂)) := by dsimp only [fOpp]; split_ifs; rfl
          rw [hf2]; exact ⟨minMaxPairP8_comm _ _, hoR.2.2⟩
      have hsame : minMaxPairP8 (K.leftChild (K.zMN u₁)) (K.rightChild (K.zMN u₁)) =
                   minMaxPairP8 (K.leftChild (K.zMN u₂)) (K.rightChild (K.zMN u₂)) := by rw [h1_pair.1, h2_pair.1, heq]
      have hopp := (K.amn_0a_same_pair_opp_m hu₁0A hu₂0A hne hsame).2
      have h12 : K.cInOf (K.mMN u₁) = K.cInOf (K.mMN u₂) := by
        have h := congrArg (fun p => K.cInOf p.1) heq; rw [h1_pair.2, h2_pair.2] at h
        simpa using congrArg Bool.not h
      rw [h12] at hopp; cases c2 : K.cInOf (K.mMN u₂) <;> rw [c2] at hopp <;> cases hopp
    have hle := Finset.card_le_card_of_injOn fOpp (fun u hu => hmem u hu) hinj
    rwa [Finset.card_product] at hle
  have hB_coll1 : B_coll1.card ≤ K.S_opp_coll.card := by
    let fC1 : Fin s → Fin s := fun u =>
      if K.leftChild (K.zMN u) ∈ K.S_1A ∧ K.coordOf (K.leftChild (K.zMN u)) = K.coordOf (K.mMN u) ∧
         K.cInOf (K.leftChild (K.zMN u)) = !(K.cInOf (K.mMN u))
      then K.leftChild (K.zMN u) else K.rightChild (K.zMN u)
    have hC1_spec : ∀ u ∈ B_coll1,
        isOpp u (fC1 u) ∧
        ((K.leftChild (K.zMN u) = fC1 u ∧ K.rightChild (K.zMN u) ∉ K.U ∧
          (K.rightChild (K.zMN u) ∈ K.S_1A → K.coordOf (K.rightChild (K.zMN u)) ≠ K.coordOf (fC1 u))) ∨
         (K.rightChild (K.zMN u) = fC1 u ∧ K.leftChild (K.zMN u) ∉ K.U ∧
          (K.leftChild (K.zMN u) ∈ K.S_1A → K.coordOf (K.leftChild (K.zMN u)) ≠ K.coordOf (fC1 u)))) := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huS, hLnU, hRnU⟩
      have huR := (Finset.mem_sdiff.mp huS).1
      have hnotC2 : u ∉ B_coll2 := fun h => (Finset.mem_sdiff.mp huS).2 (Finset.mem_union_left _ h)
      have hu0A := (Finset.mem_sdiff.mp huR).1
      rcases K.amn_0a_nonU_pair_classify hu0A hLnU hRnU with hboth | hLopp | hRopp
      · exact absurd (Finset.mem_filter.mpr ⟨huR, hboth⟩) hnotC2
      · have hfc : fC1 u = K.leftChild (K.zMN u) := by dsimp only [fC1]; split_ifs; rfl
        rw [hfc]
        refine ⟨hLopp, Or.inl ⟨rfl, hRnU, fun hRS hc => hnotC2 (Finset.mem_filter.mpr ⟨huR, hLopp.1, hRS, hc.symm⟩)⟩⟩
      · by_cases hLopp : K.leftChild (K.zMN u) ∈ K.S_1A ∧ K.coordOf (K.leftChild (K.zMN u)) = K.coordOf (K.mMN u) ∧
            K.cInOf (K.leftChild (K.zMN u)) = !(K.cInOf (K.mMN u))
        · have hfc : fC1 u = K.leftChild (K.zMN u) := by dsimp only [fC1]; split_ifs; rfl
          rw [hfc]
          refine ⟨hLopp, Or.inl ⟨rfl, hRnU, fun hRS hc => hnotC2 (Finset.mem_filter.mpr ⟨huR, hLopp.1, hRS, hc.symm⟩)⟩⟩
        · have hfc : fC1 u = K.rightChild (K.zMN u) := by dsimp only [fC1]; split_ifs; rfl
          rw [hfc]
          refine ⟨hRopp, Or.inr ⟨rfl, hLnU, fun hLS hc => hnotC2 (Finset.mem_filter.mpr ⟨huR, hLS, hRopp.1, hc⟩)⟩⟩
    refine Finset.card_le_card_of_injOn fC1 (fun u hu => hisOpp_mem u (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1).1).1 _ (hC1_spec u hu).1) ?_
    intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
    have h1 := hC1_spec u₁ hu₁; have h2 := hC1_spec u₂ hu₂
    have hu₁0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₁).1).1).1
    have hu₂0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₂).1).1).1
    rw [heq] at h1
    exact K.amn_0a_bcoll1_inj_contra hu₁0A hu₂0A hne h2.1.1 h1.2 h2.2 ⟨h1.1.2.1, h1.1.2.2⟩ ⟨h2.1.2.1, h2.1.2.2⟩
  have hBe0_props : ∀ u ∈ B_e0,
      u ∈ K.A_MN_0A ∧ K.eUOf (K.zMN u) ∈ K.U ∧ K.yUOf (K.zMN u) ∉ K.U ∧ ¬ isOpp u (K.yUOf (K.zMN u)) := by
    intro u hu; rcases Finset.mem_sdiff.mp hu with ⟨huR, hun⟩
    have hu0A := (Finset.mem_sdiff.mp huR).1; have hnZ4 := (Finset.mem_sdiff.mp huR).2
    have hnC2 : u ∉ B_coll2 := fun h => hun (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hnOpp : u ∉ B_opp := fun h => hun (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnC1 : u ∉ B_coll1 := fun h => hun (Finset.mem_union_right _ h)
    by_cases hLU : K.leftChild (K.zMN u) ∈ K.U
    · have hRnU : K.rightChild (K.zMN u) ∉ K.U := fun hRU => hnZ4 (Finset.mem_filter.mpr ⟨hu0A, hLU, hRU⟩)
      refine ⟨hu0A, by simp [P8Ctx.eUOf, hLU], by simp [P8Ctx.yUOf, hLU, hRnU], fun ho => ?_⟩
      simp only [P8Ctx.yUOf, hLU, ↓reduceIte] at ho
      exact hnOpp (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huR, hnC2⟩, Or.inr ⟨ho, hLU⟩⟩)
    · have hRU : K.rightChild (K.zMN u) ∈ K.U := by
        by_contra hRnU
        exact hnC1 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huR, fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hnC2 h1; exact hnOpp h2]⟩, hLU, hRnU⟩)
      refine ⟨hu0A, by simp [P8Ctx.eUOf, hLU, hRU], by simp [P8Ctx.yUOf, hLU], fun ho => ?_⟩
      simp only [P8Ctx.yUOf, hLU, ↓reduceIte] at ho
      exact hnOpp (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huR, hnC2⟩, Or.inl ⟨ho, hRU⟩⟩)
  have hfib2 : ∀ e ∈ K.U, ∀ ce : Bool,
      (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = ce).card ≤ 2 := by
    intro e _ ce; by_contra hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = ce).card)
    have hsort : ∃ u₁ u₂ u₃ : Fin s,
        u₁ ∈ B_e0 ∧ (K.eUOf (K.zMN u₁) = e ∧ K.ceUOf (K.zMN u₁) = ce) ∧
        u₂ ∈ B_e0 ∧ (K.eUOf (K.zMN u₂) = e ∧ K.ceUOf (K.zMN u₂) = ce) ∧
        u₃ ∈ B_e0 ∧ (K.eUOf (K.zMN u₃) = e ∧ K.ceUOf (K.zMN u₃) = ce) ∧
        u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧ (K.zMN u₁).val < (K.zMN u₂).val ∧ (K.zMN u₂).val < (K.zMN u₃).val := by
      have hlt_ne : ∀ x y : Fin s, x ∈ B_e0 → y ∈ B_e0 → x ≠ y → (K.zMN x).val < (K.zMN y).val ∨ (K.zMN y).val < (K.zMN x).val := by
        intro x y hx hy hne
        have hzx_ne : K.zMN x ≠ K.zMN y := fun he => hne (K.zMN_inj (Finset.mem_filter.mp (hBe0_props x hx).1).1 (Finset.mem_filter.mp (hBe0_props y hy).1).1 he)
        rcases lt_or_gt_of_ne hzx_ne with h | h <;> [exact Or.inl h; exact Or.inr h]
      rcases Finset.mem_filter.mp ha with ⟨haB, hfa⟩; rcases Finset.mem_filter.mp hb with ⟨hbB, hfb⟩; rcases Finset.mem_filter.mp hc with ⟨hcB, hfc⟩
      rcases hlt_ne a b haB hbB hab with h1 | h1 <;> rcases hlt_ne b c hbB hcB hbc with h2 | h2 <;> rcases hlt_ne a c haB hcB hac with h3 | h3
      · exact ⟨a, b, c, haB, hfa, hbB, hfb, hcB, hfc, hab, hac, hbc, h1, h2⟩
      · omega
      · exact ⟨a, c, b, haB, hfa, hcB, hfc, hbB, hfb, hac, hab, Ne.symm hbc, h3, h2⟩
      · exact ⟨c, a, b, hcB, hfc, haB, hfa, hbB, hfb, Ne.symm hac, Ne.symm hbc, hab, h3, h1⟩
      · exact ⟨b, a, c, hbB, hfb, haB, hfa, hcB, hfc, Ne.symm hab, hbc, hac, h1, h3⟩
      · exact ⟨b, c, a, hbB, hfb, hcB, hfc, haB, hfa, hbc, Ne.symm hab, Ne.symm hac, h2, h3⟩
      · omega
      · exact ⟨c, b, a, hcB, hfc, hbB, hfb, haB, hfa, Ne.symm hbc, Ne.symm hac, Ne.symm hab, h2, h1⟩
    obtain ⟨u₁, u₂, u₃, h1B, hf1, h2B, hf2, h3B, hf3, h12, h13, h23, hlt12, hlt23⟩ := hsort
    obtain ⟨hu₁0A, he₁, hy₁nU, hnopp₁⟩ := hBe0_props u₁ h1B
    obtain ⟨hu₂0A, he₂, hy₂nU, hnopp₂⟩ := hBe0_props u₂ h2B
    obtain ⟨hu₃0A, he₃, hy₃nU, hnopp₃⟩ := hBe0_props u₃ h3B
    have hy_lt : ∀ u ∈ B_e0, (K.yUOf (K.zMN u)).val < (K.zMN u).val := fun u hu => by
      have hsp := K.i0a_spec (Finset.mem_filter.mp (hBe0_props u hu).1).2
      dsimp only [P8Ctx.yUOf]; split_ifs <;> [exact hsp.2.2.2.2.1; exact hsp.2.2.2.1]
    have h13_r := K.amn_0a_be0_pair_rule hu₁0A hu₃0A h13 he₁ hy₁nU he₃ hy₃nU (hf1.1.trans hf3.1.symm) (hf1.2.trans hf3.2.symm) hnopp₁ hnopp₃
    have h23_r := K.amn_0a_be0_pair_rule hu₂0A hu₃0A h23 he₂ hy₂nU he₃ hy₃nU (hf2.1.trans hf3.1.symm) (hf2.2.trans hf3.2.symm) hnopp₂ hnopp₃
    have h12_r := K.amn_0a_be0_pair_rule hu₁0A hu₂0A h12 he₁ hy₁nU he₂ hy₂nU (hf1.1.trans hf2.1.symm) (hf1.2.trans hf2.2.symm) hnopp₁ hnopp₂
    have hy1_ne_z3 : K.yUOf (K.zMN u₁) ≠ K.zMN u₃ := fun h => by have := hy_lt u₁ h1B; rw [h] at this; omega
    have hy2_ne_z3 : K.yUOf (K.zMN u₂) ≠ K.zMN u₃ := fun h => by have := hy_lt u₂ h2B; rw [h] at this; omega
    have hy1_ne_z2 : K.yUOf (K.zMN u₁) ≠ K.zMN u₂ := fun h => by have := hy_lt u₁ h1B; rw [h] at this; omega
    have hz_not_1A : ∀ u ∈ B_e0, K.zMN u ∉ K.I_1A := fun u hu h1A => by
      have h0A := (Finset.mem_filter.mp (hBe0_props u hu).1).2
      have h0 := (Finset.mem_filter.mp h0A).2.1; have h1 := (Finset.mem_filter.mp h1A).2.1; omega
    rcases h13_r with hy3_z1 | hy1_z3 | ⟨hy3_1A, hcy3_1, hpy3_1, hy1_1A, hcy1_3, hpy1_3, hy1_mm⟩
    · rcases h23_r with hy3_z2 | hy2_z3 | ⟨hy3_1A, _, _, _, _, _, _⟩
      · have heq := hy3_z1.symm.trans hy3_z2; rw [heq] at hlt12; exact lt_irrefl _ hlt12
      · exact hy2_ne_z3 hy2_z3
      · exact hz_not_1A u₁ h1B (hy3_z1 ▸ hy3_1A)
    · exact hy1_ne_z3 hy1_z3
    · rcases h23_r with hy3_z2 | hy2_z3 | ⟨_, hcy3_2, hpy3_2, hy2_1A, _, _, _⟩
      · exact hz_not_1A u₂ h2B (hy3_z2 ▸ hy3_1A)
      · exact hy2_ne_z3 hy2_z3
      · rcases h12_r with hy2_z1 | hy1_z2 | ⟨_, _, _, _, hcy1_2, hpy1_2, _⟩
        · exact hz_not_1A u₁ h1B (hy2_z1 ▸ hy2_1A)
        · exact hy1_ne_z2 hy1_z2
        · have hcm12 : K.coordOf (K.mMN u₁) = K.coordOf (K.mMN u₂) := hcy3_1.symm.trans hcy3_2
          have hpm12 : K.cInOf (K.mMN u₁) = K.cInOf (K.mMN u₂) := by
            have h := hpy3_1.symm.trans hpy3_2; simpa using congrArg Bool.not h
          have hcy1_1 : K.coordOf (K.yUOf (K.zMN u₁)) = K.coordOf (K.mMN u₁) := hcy1_2.trans hcm12.symm
          have hpy1_1 : K.cInOf (K.yUOf (K.zMN u₁)) = !(K.cInOf (K.mMN u₁)) := hpy1_2.trans (congrArg Bool.not hpm12.symm)
          have hy1S : K.yUOf (K.zMN u₁) ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hy1_1A, fun hR => by
            have h := hy1_mm (Finset.mem_union_right _ hR); rw [hpy1_1] at h
            cases c1 : K.cInOf (K.mMN u₁) <;> rw [c1] at h <;> cases h⟩
          exact hnopp₁ ⟨hy1S, hcy1_1, hpy1_1⟩
  exact ⟨hsum_le, hB_opp, hB_coll1, fun u hu => ⟨(hBe0_props u hu).1, (hBe0_props u hu).2.1⟩, hfib2⟩

/-- Joint `B_e0 + L_e0` exclusivity: any gate `u_L ∈ A_NN_hi_0A` with `eUOf (leafNN u_L) = e` and
controlling polarity `ce_L` forces `e = !ce_L` using `0` coords (`1` or `2` `A_NN` outputs),
killing EVERY `u_M ∈ A_MN_0A` with `eUOf (zMN u_M) = e` and opposite controlling polarity `!ce_L`! -/
private theorem p9_ann0a_kills_amn0a_opp_e {s : ℕ} (K : P8Ctx s) {u_L u_M e : Fin s}
    (huL : u_L ∈ K.A_NN_hi_0A) (huM : u_M ∈ K.A_MN_0A)
    (heL : K.eUOf (K.leafNN u_L) = e) (heM : K.eUOf (K.zMN u_M) = e)
    (heU : e ∈ K.U)
    (hce : K.ceUOf (K.leafNN u_L) ≠ K.ceUOf (K.zMN u_M)) : False := by
  rcases Finset.mem_filter.mp huL with ⟨huhi, hzL0A⟩
  rcases Finset.mem_filter.mp huM with ⟨huMN, hzM0A⟩
  obtain ⟨jL, _, czL, rfl, hpairL, hsibL, ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon huhi
  obtain ⟨js, rfl, hjsj, hsps⟩ := hsibL us hus hus_ne hus_rd
  obtain ⟨hmS, _, jM, czM, majM, rfl, hamn⟩ := K.amn_spec huMN
  have hNN_ne_MN : ∀ (ja : Fin 256), K.gOut ja ∈ K.A_NN → ja ≠ jM := fun ja ha heq => by
    rw [heq] at ha; have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp huMN).2
    rcases h2 with ⟨hL, _⟩ | ⟨_, hR⟩
    · exact h1.1 hL
    · exact h1.2 hR
  have hjLM : jL ≠ jM := hNN_ne_MN jL (Finset.mem_sdiff.mp huhi).1
  have hjsM : js ≠ jM := hNN_ne_MN js hus
  -- Extract canonical specs for `leafNN (gOut jL)` and `zMN (gOut jM)` on `e`:
  have hspL0 := (K.i0a_spec_canon hzL0A).2.2.2.2.2
  have hspM0 := (K.i0a_spec_canon hzM0A).2.2.2.2.2
  set majzL := (andTypeTripleP8 (K.P.lines (K.leafNN (K.gOut jL))).op).2.2
  set majzM := (andTypeTripleP8 (K.P.lines (K.zMN (K.gOut jM))).op).2.2
  have heL_imp : ∀ xb, K.P.trace xb (.gate (K.leafNN (K.gOut jL))) = !majzL →
      K.P.trace xb (.gate e) = !(K.ceUOf (K.leafNN (K.gOut jL))) := fun xb h => by
    rw [← heL]; dsimp only [P8Ctx.eUOf, P8Ctx.ceUOf]; split_ifs
    · exact ((hspL0 xb).mp h).1
    · exact ((hspL0 xb).mp h).2
  have heM_ctrl : ∀ xb, K.P.trace xb (.gate e) = K.ceUOf (K.zMN (K.gOut jM)) →
      K.P.trace xb (.gate (K.zMN (K.gOut jM))) = majzM := fun xb h => by
    rw [← heM] at h; dsimp only [P8Ctx.eUOf, P8Ctx.ceUOf] at h; split_ifs at h
    · exact (i0_ctrl_p8 hspM0).1 xb h
    · exact (i0_ctrl_p8 hspM0).2 xb h
  have hnot_ce : (!(K.ceUOf (K.leafNN (K.gOut jL)))) = K.ceUOf (K.zMN (K.gOut jM)) :=
    (bool_eq_not_of_ne_p8 (Ne.symm hce)).symm
  -- Note `heU` ensures `eUOf` picked a real child (true even without `heU` since `eUOf` is always left or right)!
  have _ := heU
  have hM_from_e : ∀ (J : Finset (Fin 256)) (f : Fin 256 → Bool),
      jM ∉ J → J.card ≤ 2 →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 → (∀ j ∈ J, K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = f j) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = K.ceUOf (K.zMN (K.gOut jM))) → False := by
    intro J f hjM_nJ hJ2 hforce
    by_cases hPM : majzM = czM
    · let J' := insert jM J
      have hJ'10 : J'.card ≤ 10 := le_trans (Finset.card_insert_le _ _) (by omega)
      let f' : Fin 256 → Bool := fun i => if i = jM then !majM else f i
      exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J' hJ'10 f' fun x hx hf' => by
        have hM_val : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jM = !majM := by
          simpa [f'] using hf' jM (Finset.mem_insert_self _ _)
        have he_val := hforce x hx fun j hj => by
          have hne : j ≠ jM := fun h => hjM_nJ (h ▸ hj)
          simpa [f', hne] using hf' j (Finset.mem_insert_of_mem hj)
        have hbad := (hamn x hx).1 ((heM_ctrl _ he_val).trans hPM)
        rw [hM_val] at hbad; cases majM <;> cases hbad
    · have hNM : majzM = !czM := bool_eq_not_of_ne_p8 hPM
      have ham1 : 1 ≤ (K.coordOf (K.mMN (K.gOut jM))).val := (K.i1a_spec (Finset.mem_sdiff.mp hmS).1).1
      -- Case split on `J.card ≤ 2` (`{jL}` or `{jL, js}`):
      have hJ_le : J.card = 0 ∨ J.card = 1 ∨ J.card = 2 := by omega
      rcases hJ_le with h0 | h1 | h2
      · have hJem : J = ∅ := Finset.card_eq_zero.mp h0
        exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat jM (K.coordOf (K.mMN (K.gOut jM))) ham1
          (K.cInOf (K.mMN (K.gOut jM))) (!majM) fun x hx hxa =>
            (hamn x hx).2.2.1 hxa ((heM_ctrl _ (hforce x hx fun j hj => by rw [hJem] at hj; exact absurd hj (Finset.notMem_empty _))).trans hNM)
      · obtain ⟨j1, rfl⟩ := Finset.card_eq_one.mp h1
        have hjM1 : jM ≠ j1 := fun h => hjM_nJ (h ▸ Finset.mem_singleton_self _)
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat jM j1 hjM1 (K.coordOf (K.mMN (K.gOut jM))) ham1
          (f j1) (K.cInOf (K.mMN (K.gOut jM))) (!majM) fun x hx h1v hxa =>
            (hamn x hx).2.2.1 hxa ((heM_ctrl _ (hforce x hx fun j hj => by rw [Finset.mem_singleton.mp hj]; exact h1v)).trans hNM)
      · obtain ⟨j1, j2, h12, rfl⟩ := Finset.card_eq_two.mp h2
        have hjM1 : jM ≠ j1 := fun h => hjM_nJ (h ▸ Finset.mem_insert_self _ _)
        have hjM2 : jM ≠ j2 := fun h => hjM_nJ (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat jM j1 j2 hjM1 hjM2 h12
          (K.coordOf (K.mMN (K.gOut jM))) ham1 (f j1) (f j2) (K.cInOf (K.mMN (K.gOut jM))) (!majM)
          fun x hx h1v h2v hxa =>
            (hamn x hx).2.2.1 hxa ((heM_ctrl _ (hforce x hx fun j hj => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl <;> assumption)).trans hNM)
  by_cases hPL : majzL = czL
  · exact hM_from_e {jL} (fun _ => !(K.majOutOf jL)) (by simp [Ne.symm hjLM]) (by simp)
      fun x hx hf => (heL_imp _ (by rw [hPL]; exact ((hpairL x hx).1.mp (hf jL (by simp))).2)).trans hnot_ce
  · have hNL : majzL = !czL := bool_eq_not_of_ne_p8 hPL
    exact hM_from_e {jL, js} (fun i => if i = jL then K.majOutOf jL else !(K.majOutOf js))
      (by simp [Ne.symm hjLM, Ne.symm hjsM]) (Finset.card_le_two)
      fun x hx hf => (heL_imp _ (by
        rw [hNL, Bool.not_not]
        exact (hsps x hx).2.2 (by simpa [hjsj] using hf js (by simp)) (by simpa using hf jL (by simp)))).trans hnot_ce

/-- Exact `L_O / L_1A1A / L_e0` decomposition of `K.A_NN_hi_0A \ K.L_00` exposing per-`e` `L_e0` fiber
bounds (`≤ 2`) and showing `L_1A1A` maps into `K.P_opp` (hence colliding fibers `fib(a)`!). -/
private theorem p9_ann_0a_decomp {s : ℕ} (K : P8Ctx s) :
    let A_rem := K.A_NN_hi_0A \ K.L_00
    let L_O := A_rem.filter fun u => K.leftChild (K.leafNN u) ∈ K.O ∨ K.rightChild (K.leafNN u) ∈ K.O
    let A_noO := A_rem \ L_O
    let L_1A1A := A_noO.filter fun u => K.leftChild (K.leafNN u) ∉ K.U ∧ K.rightChild (K.leafNN u) ∉ K.U
    let L_e0 := A_noO \ L_1A1A
    A_rem.card ≤ L_O.card + L_1A1A.card + L_e0.card ∧
    L_O.card ≤ K.H.card ∧
    (∀ u ∈ L_1A1A, minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u)) ∈ K.P_opp) ∧
    (∀ u ∈ L_e0, u ∈ K.A_NN_hi_0A ∧ K.eUOf (K.leafNN u) ∈ K.U) ∧
    (∀ e ∈ K.U, (L_e0.filter fun u => K.eUOf (K.leafNN u) = e).card ≤ 2) := by
  intro A_rem L_O A_noO L_1A1A L_e0
  have hpart_all : A_rem.card ≤ L_O.card + L_1A1A.card + L_e0.card := by
    have h1 : A_noO.card + L_O.card = A_rem.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have h2 : L_e0.card + L_1A1A.card = A_noO.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  -- Reuse the exact proof structure of `ann_0a_bound` for `L_O`, `L_1A1A`, and `L_e0`!
  have hLO_card : L_O.card ≤ K.H.card := by
    have hLO_spec : ∀ u ∈ L_O, ∃ y : Fin s, y ∈ K.A_NN ∧ y ≠ u ∧ y.val < u.val ∧
        (K.leftChild y = K.hubNN u ∨ K.rightChild y = K.hubNN u) ∧
        ∀ w ∈ K.A_NN, w ≠ u → (K.leftChild w = K.hubNN u ∨ K.rightChild w = K.hubNN u) → w = y := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huR, hO_ch⟩
      have hu0A := (Finset.mem_sdiff.mp huR).1
      rcases Finset.mem_filter.mp hu0A with ⟨huhi, hz0A⟩
      obtain ⟨j, _, cz, rfl, hpair, hsib, ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon huhi
      obtain ⟨_, _, _, hyL_lt, hyR_lt, cL, cR, majz, hzsp⟩ := K.i0a_spec hz0A
      have hz_lt_u : (K.leafNN (K.gOut j)).val < (K.gOut j).val := by
        have huA := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huhi).1).1
        obtain ⟨hL, hR, _⟩ := K.aout_children_gates (K.gOut j) huA
        dsimp only [P8Ctx.leafNN]; split_ifs
        · have h := K.P.lines_right_lt (K.gOut j); rw [hR] at h; exact h
        · have h := K.P.lines_left_lt (K.gOut j); rw [hL] at h; exact h
      have hex : ∃ (y : Fin s) (cy : Bool), y ∈ K.O ∧ y.val < (K.leafNN (K.gOut j)).val ∧
          ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate (K.leafNN (K.gOut j))) = majz := by
        rcases hO_ch with hLO | hRO
        · exact ⟨K.leftChild (K.leafNN (K.gOut j)), cL, hLO, hyL_lt, (i0_ctrl_p8 hzsp).1⟩
        · exact ⟨K.rightChild (K.leafNN (K.gOut j)), cR, hRO, hyR_lt, (i0_ctrl_p8 hzsp).2⟩
      obtain ⟨y, cy, hyO, hy_lt_z, hcy⟩ := hex
      rw [K.hO_eq] at hyO; rcases Finset.mem_image.mp hyO with ⟨j', _, rfl⟩
      have hjne : j ≠ j' := by rintro rfl; omega
      have hmz' : majz = !cz := by
        by_contra hne; have heq : majz = cz := bool_eq_of_ne_not_p8 hne
        obtain ⟨k, hlo, hhi, hkj, hkj'⟩ := all4_output_pair_p8 j j' hjne (!(K.majOutOf j)) (xor (K.neg j') cy)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have htr' := K.htrace_out _ hne0 j'; rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hkj'] at htr'
        have hyc : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.gOut j')) = cy := by
          rw [htr']; cases K.neg j' <;> cases cy <;> rfl
        have hf := (hpair _ hne0).2.2 ((hcy _ hyc).trans heq)
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
      have hall_sib_eq : ∀ w ∈ K.A_NN, w ≠ K.gOut j → (K.leftChild w = K.hubNN (K.gOut j) ∨ K.rightChild w = K.hubNN (K.gOut j)) → w = K.gOut j' := by
        intro w hw hwne hwrd; by_contra hwy
        obtain ⟨jw, rfl, hjwj, hspw⟩ := hsib w hw hwne hwrd
        have hjw' : jw ≠ j' := fun h => hwy (congrArg K.gOut h)
        obtain ⟨k, hlo, hhi, hkj, hkjw, hkj'⟩ := all8_output_triple_p8 j jw j' (Ne.symm hjwj) hjne hjw' (K.majOutOf j) (!(K.majOutOf jw)) (xor (K.neg j') cy)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have htr' := K.htrace_out _ hne0 j'; rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hkj'] at htr'
        have hyc : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.gOut j')) = cy := by
          rw [htr']; cases K.neg j' <;> cases cy <;> rfl
        have hf := (hspw _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi jw, hkjw]) ((hcy _ hyc).trans hmz')
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
      have hus_eq : us = K.gOut j' := hall_sib_eq us hus hus_ne hus_rd
      exact ⟨K.gOut j', hus_eq ▸ hus, fun h => hjne (K.gOut_inj h.symm), lt_trans hy_lt_z hz_lt_u, hus_eq ▸ hus_rd, hall_sib_eq⟩
    refine Finset.card_le_card_of_injOn K.hubNN (fun u hu => (K.ann_hi_spec (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1).1).1) ?_
    intro u₁ hu₁ u₂ hu₂ hheq; by_contra hne
    obtain ⟨y₁, _, _, hy₁lt, _, hall₁⟩ := hLO_spec u₁ hu₁
    obtain ⟨y₂, _, _, hy₂lt, _, hall₂⟩ := hLO_spec u₂ hu₂
    have hu₁hi := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₁).1).1).1
    have hu₂hi := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₂).1).1).1
    have hread : ∀ u ∈ K.A_NN_hi, K.leftChild u = K.hubNN u ∨ K.rightChild u = K.hubNN u := fun u hu => by
      rcases K.ann_star.2.2 u hu with ⟨hL, _, _, _⟩ | ⟨_, _, hLn, _⟩ <;> [exact Or.inl (by dsimp only [P8Ctx.hubNN]; split_ifs; rfl); exact Or.inr (by dsimp only [P8Ctx.hubNN]; split_ifs; rfl)]
    have h1 : u₂ = y₁ := hall₁ u₂ (Finset.mem_sdiff.mp hu₂hi).1 (Ne.symm hne) (by rw [hheq]; exact hread u₂ hu₂hi)
    have h2 : u₁ = y₂ := hall₂ u₁ (Finset.mem_sdiff.mp hu₁hi).1 hne (by rw [← hheq]; exact hread u₁ hu₁hi)
    rw [← h1] at hy₁lt; rw [← h2] at hy₂lt; exact lt_asymm hy₁lt hy₂lt
  -- Every child of `leafNN u` (`u ∈ A_noO`) lies in `(Z_MN ∪ P_NN) ∪ I_1A ∪ U`:
  have hchild_mem : ∀ u ∈ A_noO, ∀ y : Fin s,
      (K.leftChild (K.leafNN u) = y ∨ K.rightChild (K.leafNN u) = y) →
      y ∈ (K.Z_MN ∪ K.P_NN) ∨ y ∈ K.I_1A ∨ y ∈ K.U := by
    intro u hu y hy_ch
    rcases Finset.mem_sdiff.mp hu with ⟨huR, hunO⟩
    have hu0A := (Finset.mem_sdiff.mp huR).1
    rcases Finset.mem_filter.mp hu0A with ⟨huhi, hz0A⟩
    obtain ⟨j, _, cz, rfl, hpair, hsib, ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon huhi
    obtain ⟨js, rfl, hjsj, hsps⟩ := hsib us hus hus_ne hus_rd
    obtain ⟨_, _, _, _, _, cL, cR, majz, hzsp⟩ := K.i0a_spec hz0A
    have hcy : ∃ cy : Bool, ∀ xb : Fin 513 → Bool,
        K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate (K.leafNN (K.gOut j))) = majz := by
      rcases hy_ch with hL | hR
      · exact ⟨cL, fun xb hy => (i0_ctrl_p8 hzsp).1 xb (by rwa [hL])⟩
      · exact ⟨cR, fun xb hy => (i0_ctrl_p8 hzsp).2 xb (by rwa [hR])⟩
    obtain ⟨cy, hcy⟩ := hcy
    rcases K.gate_partition y with hyO | hy2L | hyFL | hy2A | hyZP | hy1A | hyU
    · exfalso; apply hunO; refine Finset.mem_filter.mpr ⟨huR, ?_⟩
      rcases hy_ch with hL | hR <;> [exact Or.inl (hL.symm ▸ hyO); exact Or.inr (hR.symm ▸ hyO)]
    · exfalso; obtain ⟨a, b, c0, ha1, hb1, hab, _, _, hev⟩ := K.i2l_spec hy2L
      have hxb : ∃ ca cb : Bool, xor c0 (xor ca cb) = cy := ⟨false, xor c0 cy, by cases c0 <;> cases cy <;> decide⟩
      obtain ⟨ca, cb, hcab⟩ := hxb
      by_cases hmz : majz = cz
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j a b ha1 hb1 hab ca cb (K.majOutOf j) fun x hx hxa hxb =>
          (hpair x hx).2.2 ((hcy _ (by rw [hev, hxa, hxb, hcab])).trans hmz)
      · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) a b ha1 hb1 hab
          (!(K.majOutOf js)) ca cb (!(K.majOutOf j)) fun x hx hms hxa hxb =>
            (hsps x hx).2.1 hms ((hcy _ (by rw [hev, hxa, hxb, hcab])).trans (bool_eq_not_of_ne_p8 hmz))
    · exfalso; obtain ⟨j', d, cd, hu'L, _, hd1, _, hy_ev⟩ := K.fl_spec hyFL
      have hjj' : j ≠ j' := fun h => by
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp huhi).1).1).2
        have hl := (Finset.mem_filter.mp hu'L).2.1
        rw [← h] at hl; unfold isAndTypeB2Op at ha; simp [hl] at ha
      have hjsj' : js ≠ j' := fun h => by
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hus).1).2
        have hl := (Finset.mem_filter.mp hu'L).2.1
        rw [← h] at hl; unfold isAndTypeB2Op at ha; simp [hl] at ha
      by_cases hmz : majz = cz
      · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' d hd1 (xor cd cy) false (K.majOutOf j)
          fun x hx hj' hxd => (hpair x hx).2.2 ((hcy _ (by
            have hvy := hy_ev x hx; rw [hj', hxd] at hvy; have hs := xor_solve_p8 hvy; rw [hs]; cases cd <;> cases cy <;> decide)).trans hmz)
      · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js j' (Ne.symm hjsj) hjj' hjsj' d hd1
          (!(K.majOutOf js)) (xor cd cy) false (!(K.majOutOf j))
          fun x hx hms hj' hxd => (hsps x hx).2.1 hms ((hcy _ (by
            have hvy := hy_ev x hx; rw [hj', hxd] at hvy; have hs := xor_solve_p8 hvy; rw [hs]; cases cd <;> cases cy <;> decide)).trans (bool_eq_not_of_ne_p8 hmz))
    · exfalso; obtain ⟨a, b, ca, cb, majy, ha1, hb1, hab, _, _, hspy, hca, _⟩ := K.i2a_spec hy2A
      have hxb : ∃ va vb : Bool, ∀ xb : Fin 513 → Bool, xb a = va → xb b = vb → K.P.trace xb (.gate y) = cy := by
        by_cases hmy : majy = cy
        · exact ⟨ca, false, fun xb hxa _ => (hca xb hxa).trans hmy⟩
        · exact ⟨!ca, !cb, fun xb hxa hxb => ((hspy xb).mpr ⟨hxa, hxb⟩).trans (bool_eq_not_of_ne_p8 (Ne.symm hmy)).symm⟩
      obtain ⟨va, vb, hvb⟩ := hxb
      by_cases hmz : majz = cz
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j a b ha1 hb1 hab va vb (K.majOutOf j) fun x hx hxa hxb =>
          (hpair x hx).2.2 ((hcy _ (hvb _ hxa hxb)).trans hmz)
      · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) a b ha1 hb1 hab
          (!(K.majOutOf js)) va vb (!(K.majOutOf j)) fun x hx hms hxa hxb =>
            (hsps x hx).2.1 hms ((hcy _ (hvb _ hxa hxb)).trans (bool_eq_not_of_ne_p8 hmz))
    · exact Or.inl hyZP
    · exact Or.inr (Or.inl hy1A)
    · exact Or.inr (Or.inr hyU)
  -- Local helpers for `L_1A1A` and `L_e0`:
  have hpzr_eq : ∀ {u y : Fin s} {j j' js : Fin 256} {cz cy cy' majz : Bool},
      u ∈ K.A_NN_hi_0A → u = K.gOut j → j ≠ j' → js ≠ j →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j) →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js = !(K.majOutOf js) → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !(K.majOutOf j)) →
      (∀ xb, K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate (K.leafNN u)) = majz) →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy') →
      cy' = cy := by
    intro u y j j' js cz cy cy' majz _ rfl hjj' hjsj hmaj hsib hcy hsp'
    by_contra hne; have hnot : (!cy') = cy := (bool_eq_not_of_ne_p8 (Ne.symm hne)).symm
    by_cases hmz : majz = cz
    · obtain ⟨k, hlo, hhi, hkj, hkj'⟩ := all4_output_pair_p8 j j' hjj' (!(K.majOutOf j)) (!(K.majOutOf j'))
      have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
      have hf := hmaj _ hne0 ((hcy _ ((hsp' _ hne0 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hkj'])).trans hnot)).trans hmz)
      rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
    · have hmz' := bool_eq_not_of_ne_p8 hmz
      by_cases hjs' : js = j'
      · subst hjs'
        obtain ⟨k, hlo, hhi, hkj, hkjs⟩ := all4_output_pair_p8 j js (Ne.symm hjsj) (K.majOutOf j) (!(K.majOutOf js))
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hms : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) js = !(K.majOutOf js) := by
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi js, hkjs]
        have hf := hsib _ hne0 hms ((hcy _ ((hsp' _ hne0 hms).trans hnot)).trans hmz')
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
      · obtain ⟨k, hlo, hhi, hkj, hkjs, hkj'⟩ := all8_output_triple_p8 j js j' (Ne.symm hjsj) hjj' hjs' (K.majOutOf j) (!(K.majOutOf js)) (!(K.majOutOf j'))
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hms : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) js = !(K.majOutOf js) := by
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi js, hkjs]
        have hm' : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j' = !(K.majOutOf j') := by
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hkj']
        have hf := hsib _ hne0 hms ((hcy _ ((hsp' _ hne0 hm').trans hnot)).trans hmz')
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
  have hi1a_ok : ∀ {u y : Fin s} {j js : Fin 256} {cz cy majz : Bool},
      u ∈ K.A_NN_hi_0A → u = K.gOut j → K.gOut js ∈ K.A_NN → js ≠ j →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j) →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js = !(K.majOutOf js) → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !(K.majOutOf j)) →
      (∀ xb, K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate (K.leafNN u)) = majz) →
      y ∈ K.I_1A → K.majOf y = !cy ∧ y ∈ K.S_1A := by
    intro u y j js cz cy majz hu0A rfl hjsNN hjsj hmaj hsib hcy hy1A
    have ha1 := (K.i1a_spec hy1A).1
    have hmy : K.majOf y = !cy := by
      apply bool_eq_not_of_ne_p8; intro heq
      by_cases hmz : majz = cz
      · exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) ha1 (K.cInOf y) (K.majOutOf j) fun x hx hxa =>
          hmaj x hx ((hcy _ ((K.i1a_ctrl_in hy1A _ hxa).trans heq)).trans hmz)
      · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) (K.coordOf y) ha1 (!(K.majOutOf js)) (K.cInOf y) (!(K.majOutOf j)) fun x hx hms hxa =>
          hsib x hx hms ((hcy _ ((K.i1a_ctrl_in hy1A _ hxa).trans heq)).trans (bool_eq_not_of_ne_p8 hmz))
    refine ⟨hmy, Finset.mem_sdiff.mpr ⟨hy1A, fun hR => ?_⟩⟩
    obtain ⟨_, uM, jM, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl (Finset.mem_union_right _ hR)
    have hjjM : j ≠ jM := fun h => by
      have hNN := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0A).1).1
      rw [h] at hNN; exact (Finset.mem_filter.mp hNN).2.1 (Finset.mem_filter.mp huM).2.1
    have hjsjM : js ≠ jM := fun h => by
      rw [h] at hjsNN; exact (Finset.mem_filter.mp hjsNN).2.1 (Finset.mem_filter.mp huM).2.1
    by_cases hmz : majz = cz
    · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j jM hjjM (K.coordOf y) ha1 majM (!(K.cInOf y)) (K.majOutOf j) fun x hx hmM hxa =>
        hmaj x hx ((hcy _ (by have h := (hM x hx).2 hxa hmM; rw [hmy, Bool.not_not] at h; exact h)).trans hmz)
    · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js jM (Ne.symm hjsj) hjjM hjsjM (K.coordOf y) ha1 (!(K.majOutOf js)) majM (!(K.cInOf y)) (!(K.majOutOf j)) fun x hx hms hmM hxa =>
        hsib x hx hms ((hcy _ (by have h := (hM x hx).2 hxa hmM; rw [hmy, Bool.not_not] at h; exact h)).trans (bool_eq_not_of_ne_p8 hmz))
  have havoid_self : ∀ {u y : Fin s}, u ∈ K.A_NN_hi_0A → (K.leftChild (K.leafNN u) = y ∨ K.rightChild (K.leafNN u) = y) →
      (K.leftChild u = y ∨ K.rightChild u = y → y ∈ K.H) := by
    intro u y hu0A hy_ch hread
    have hz0A := (Finset.mem_filter.mp hu0A).2
    have hsp0 := K.i0a_spec hz0A
    have hy_lt_z : y.val < (K.leafNN u).val := by rcases hy_ch with h | h <;> rw [← h]; exact hsp0.2.2.2.1; exact hsp0.2.2.2.2.1
    rcases K.ann_star.2.2 u (Finset.mem_filter.mp hu0A).1 with ⟨hLH, _, _, _⟩ | ⟨hRH, _, hLnH, _⟩
    · rcases hread with h | h
      · exact h ▸ hLH
      · have hz : K.leafNN u = K.rightChild u := by dsimp only [P8Ctx.leafNN]; split_ifs; rfl
        rw [hz, h] at hy_lt_z; exact absurd hy_lt_z (lt_irrefl _)
    · rcases hread with h | h
      · have hz : K.leafNN u = K.leftChild u := by dsimp only [P8Ctx.leafNN]; split_ifs; rfl
        rw [hz, h] at hy_lt_z; exact absurd hy_lt_z (lt_irrefl _)
      · exact h ▸ hRH
  -- `L_1A1A` maps into `K.P_opp`:
  have hmem_opp : ∀ u ∈ L_1A1A, minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u)) ∈ K.P_opp := by
    intro u hu; rcases Finset.mem_filter.mp hu with ⟨huNo, hLnU, hRnU⟩
    have hu0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huNo).1).1
    rcases Finset.mem_filter.mp hu0A with ⟨huhi, hz0A⟩
    obtain ⟨j, _, cz, rfl, hpair, hsib, ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon huhi
    obtain ⟨js, rfl, hjsj, hsps⟩ := hsib us hus hus_ne hus_rd
    obtain ⟨_, _, hneLR, _, _, cL, cR, majz, hzsp⟩ := K.i0a_spec hz0A
    set z := K.leafNN (K.gOut j); set yL := K.leftChild z; set yR := K.rightChild z
    have hLm := hchild_mem (K.gOut j) huNo yL (Or.inl rfl)
    have hRm := hchild_mem (K.gOut j) huNo yR (Or.inr rfl)
    have hPZR_I1A : ∀ (y w : Fin s) (cy cw : Bool),
        (K.leftChild z = y ∨ K.rightChild z = y) →
        (∀ xb, K.P.trace xb (.gate z) = !majz ↔ (K.P.trace xb (.gate y) = !cy ∧ K.P.trace xb (.gate w) = !cw)) →
        y ∈ K.Z_MN ∪ K.P_NN → w ∈ K.I_1A → False := by
      intro y w cy cw hy_ch hsp_yw hyZP hw1A
      obtain ⟨j', cy', _, hne', _, hsp'⟩ := K.pzr_ctrl_canon hyZP (K.gOut j) (havoid_self hu0A hy_ch)
      have hjj' : j ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
      have hcy_eq := hpzr_eq hu0A rfl hjj' hjsj (fun x hx => (hpair x hx).2.2) (fun x hx => (hsps x hx).2.1)
        (i0_ctrl_p8 hsp_yw).1 (fun x hx => (hsp' x hx).2)
      have hmw' := (hi1a_ok hu0A rfl hus hjsj (fun x hx => (hpair x hx).2.2) (fun x hx => (hsps x hx).2.1) (i0_ctrl_p8 hsp_yw).2 hw1A).1
      have hwa1 := (K.i1a_spec hw1A).1
      by_cases hmz : majz = cz
      · by_cases hjs' : js = j'
        · subst hjs'
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) (K.coordOf w) hwa1 (!(K.majOutOf js)) (K.cInOf w) (!(K.majOutOf j))
            fun x hx hms hxw => (hsps x hx).2.1 hms (by rw [← hmz]; exact (hsp_yw _).mpr ⟨hcy_eq ▸ (hsp' x hx).2 hms, (K.i1a_ctrl_in hw1A _ hxw).trans hmw'⟩)
        · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js j' (Ne.symm hjsj) hjj' hjs' (K.coordOf w) hwa1 (!(K.majOutOf js)) (!(K.majOutOf j')) (K.cInOf w) (!(K.majOutOf j))
            fun x hx hms hm' hxw => (hsps x hx).2.1 hms (by rw [← hmz]; exact (hsp_yw _).mpr ⟨hcy_eq ▸ (hsp' x hx).2 hm', (K.i1a_ctrl_in hw1A _ hxw).trans hmw'⟩)
      · have hmz' : majz = !cz := bool_eq_not_of_ne_p8 hmz
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' (K.coordOf w) hwa1 (!(K.majOutOf j')) (K.cInOf w) (K.majOutOf j)
          fun x hx hm' hxw => (hpair x hx).2.2 (by have h := (hsp_yw _).mpr ⟨hcy_eq ▸ (hsp' x hx).2 hm', (K.i1a_ctrl_in hw1A _ hxw).trans hmw'⟩; rw [hmz', Bool.not_not] at h; exact h)
    rcases hLm with hLZP | hL1A | hLU
    · rcases hRm with hRZP | hR1A | hRU
      · exfalso
        obtain ⟨j₁, cL', _, hne₁, _, hsp₁⟩ := K.pzr_ctrl_canon hLZP (K.gOut j) (havoid_self hu0A (Or.inl rfl))
        obtain ⟨j₂, cR', _, hne₂, _, hsp₂⟩ := K.pzr_ctrl_canon hRZP (K.gOut j) (havoid_self hu0A (Or.inr rfl))
        have hjj₁ : j ≠ j₁ := fun h => hne₁ (congrArg K.gOut h.symm)
        have hjj₂ : j ≠ j₂ := fun h => hne₂ (congrArg K.gOut h.symm)
        have hcL_eq := hpzr_eq hu0A rfl hjj₁ hjsj (fun x hx => (hpair x hx).2.2) (fun x hx => (hsps x hx).2.1) (i0_ctrl_p8 hzsp).1 (fun x hx => (hsp₁ x hx).2)
        have hcR_eq := hpzr_eq hu0A rfl hjj₂ hjsj (fun x hx => (hpair x hx).2.2) (fun x hx => (hsps x hx).2.1) (i0_ctrl_p8 hzsp).2 (fun x hx => (hsp₂ x hx).2)
        by_cases hmz : majz = cz
        · let J : Finset (Fin 256) := {j, js, j₁, j₂}
          let f : Fin 256 → Bool := fun i => if i = j then K.majOutOf j else !(K.majOutOf i)
          exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J (card_insert4_le_10_p8 j js j₁ j₂) f fun x hx hf => by
            have hfj : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j := by simpa [f] using hf j (by simp [J])
            have hfjs : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js = !(K.majOutOf js) := by simpa [f, hjsj] using hf js (by simp [J])
            have hfj1 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) := by simpa [f, Ne.symm hjj₁] using hf j₁ (by simp [J])
            have hfj2 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !(K.majOutOf j₂) := by simpa [f, Ne.symm hjj₂] using hf j₂ (by simp [J])
            have hbad := (hsps x hx).2.1 hfjs (by rw [← hmz]; exact (hzsp _).mpr ⟨hcL_eq ▸ (hsp₁ x hx).2 hfj1, hcR_eq ▸ (hsp₂ x hx).2 hfj2⟩)
            rw [hfj] at hbad; cases hm0 : K.majOutOf j <;> rw [hm0] at hbad <;> cases hbad
        · have hmz' := bool_eq_not_of_ne_p8 hmz
          let J : Finset (Fin 256) := {j, j₁, j₂}
          let f : Fin 256 → Bool := fun i => if i = j then !(K.majOutOf j) else !(K.majOutOf i)
          exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J (card_insert3_le_10_p8 j j₁ j₂) f fun x hx hf => by
            have hfj : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !(K.majOutOf j) := by simpa [f] using hf j (by simp [J])
            have hfj1 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) := by simpa [f, Ne.symm hjj₁] using hf j₁ (by simp [J])
            have hfj2 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !(K.majOutOf j₂) := by simpa [f, Ne.symm hjj₂] using hf j₂ (by simp [J])
            have hbad := (hpair x hx).2.2 (by have h := (hzsp _).mpr ⟨hcL_eq ▸ (hsp₁ x hx).2 hfj1, hcR_eq ▸ (hsp₂ x hx).2 hfj2⟩; rw [hmz', Bool.not_not] at h; exact h)
            rw [hfj] at hbad; cases hm0 : K.majOutOf j <;> rw [hm0] at hbad <;> cases hbad
      · exact absurd (hPZR_I1A yL yR cL cR (Or.inl rfl) hzsp hLZP hR1A) False.elim
      · exact absurd hRU hRnU
    · rcases hRm with hRZP | hR1A | hRU
      · exact absurd (hPZR_I1A yR yL cR cL (Or.inr rfl) (fun xb => (hzsp xb).trans and_comm) hRZP hL1A) False.elim
      · obtain ⟨hmL, hLS⟩ := hi1a_ok hu0A rfl hus hjsj (fun x hx => (hpair x hx).2.2) (fun x hx => (hsps x hx).2.1) (i0_ctrl_p8 hzsp).1 hL1A
        obtain ⟨hmR, hRS⟩ := hi1a_ok hu0A rfl hus hjsj (fun x hx => (hpair x hx).2.2) (fun x hx => (hsps x hx).2.1) (i0_ctrl_p8 hzsp).2 hR1A
        have hLa1 := (K.i1a_spec hL1A).1; have hRa1 := (K.i1a_spec hR1A).1
        have hceq : K.coordOf yL = K.coordOf yR := by
          by_contra hnc
          by_cases hmz : majz = cz
          · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) (K.coordOf yL) (K.coordOf yR) hLa1 hRa1 hnc
              (!(K.majOutOf js)) (K.cInOf yL) (K.cInOf yR) (!(K.majOutOf j)) fun x hx hms hxL hxR =>
                (hsps x hx).2.1 hms (by rw [← hmz]; exact (hzsp _).mpr ⟨(K.i1a_ctrl_in hL1A _ hxL).trans hmL, (K.i1a_ctrl_in hR1A _ hxR).trans hmR⟩)
          · have hmz' := bool_eq_not_of_ne_p8 hmz
            exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf yL) (K.coordOf yR) hLa1 hRa1 hnc
              (K.cInOf yL) (K.cInOf yR) (K.majOutOf j) fun x hx hxL hxR =>
                (hpair x hx).2.2 (by have h := (hzsp _).mpr ⟨(K.i1a_ctrl_in hL1A _ hxL).trans hmL, (K.i1a_ctrl_in hR1A _ hxR).trans hmR⟩; rw [hmz', Bool.not_not] at h; exact h)
        have hpeq : K.cInOf yL ≠ K.cInOf yR := by
          intro hpe
          by_cases hmz : majz = cz
          · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) (K.coordOf yL) hLa1
              (!(K.majOutOf js)) (K.cInOf yL) (!(K.majOutOf j)) fun x hx hms hxL =>
                (hsps x hx).2.1 hms (by rw [← hmz]; exact (hzsp _).mpr ⟨(K.i1a_ctrl_in hL1A _ hxL).trans hmL, (K.i1a_ctrl_in hR1A _ (by rw [← hceq, ← hpe]; exact hxL)).trans hmR⟩)
          · have hmz' := bool_eq_not_of_ne_p8 hmz
            exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf yL) hLa1 (K.cInOf yL) (K.majOutOf j) fun x hx hxL =>
              (hpair x hx).2.2 (by have h := (hzsp _).mpr ⟨(K.i1a_ctrl_in hL1A _ hxL).trans hmL, (K.i1a_ctrl_in hR1A _ (by rw [← hceq, ← hpe]; exact hxL)).trans hmR⟩; rw [hmz', Bool.not_not] at h; exact h)
        have hpm := Finset.mem_filter.mp (minMaxPairP8_mem hLS hRS hneLR)
        refine Finset.mem_filter.mpr ⟨hpm.1, hpm.2, ?_, ?_⟩
        · dsimp only [minMaxPairP8]; split_ifs <;> [exact hceq; exact hceq.symm]
        · dsimp only [minMaxPairP8]; split_ifs <;> [exact hpeq; exact Ne.symm hpeq]
      · exact absurd hRU hRnU
    · exact absurd hLU hLnU
  -- `L_e0`: every `u ∈ L_e0` has `eUOf (leafNN u) ∈ K.U` and fiber card `≤ 2`!
  have hLe0_spec : ∀ u ∈ L_e0, u ∈ A_noO ∧ u ∈ K.A_NN_hi_0A ∧ K.eUOf (K.leafNN u) ∈ K.U ∧ K.yUOf (K.leafNN u) ∉ K.U ∧
      (K.leftChild (K.leafNN u) = K.yUOf (K.leafNN u) ∨ K.rightChild (K.leafNN u) = K.yUOf (K.leafNN u)) ∧
      (K.yUOf (K.leafNN u) ∈ K.Z_MN ∪ K.P_NN ∨ K.yUOf (K.leafNN u) ∈ K.I_1A) := by
    intro u hu; rcases Finset.mem_sdiff.mp hu with ⟨huNo, hun11⟩
    have huR := (Finset.mem_sdiff.mp huNo).1
    have hu0A := (Finset.mem_sdiff.mp huR).1; have hunL00 := (Finset.mem_sdiff.mp huR).2
    have h_oneU : K.leftChild (K.leafNN u) ∈ K.U ∨ K.rightChild (K.leafNN u) ∈ K.U := by
      by_contra hne; push Not at hne; exact hun11 (Finset.mem_filter.mpr ⟨huNo, hne.1, hne.2⟩)
    by_cases hLU : K.leftChild (K.leafNN u) ∈ K.U
    · have hRnU : K.rightChild (K.leafNN u) ∉ K.U := fun hRU => hunL00 (Finset.mem_filter.mpr ⟨hu0A, hLU, hRU⟩)
      have hRm := hchild_mem u huNo (K.rightChild (K.leafNN u)) (Or.inr rfl)
      have hR_m : K.rightChild (K.leafNN u) ∈ K.Z_MN ∪ K.P_NN ∨ K.rightChild (K.leafNN u) ∈ K.I_1A := by
        rcases hRm with h1 | h2 | h3; exact Or.inl h1; exact Or.inr h2; exact absurd h3 hRnU
      exact ⟨huNo, hu0A, by simp [P8Ctx.eUOf, hLU], by simp [P8Ctx.yUOf, hLU, hRnU], Or.inr (by simp [P8Ctx.yUOf, hLU]), by simp only [P8Ctx.yUOf, hLU, ↓reduceIte]; exact hR_m⟩
    · have hRU : K.rightChild (K.leafNN u) ∈ K.U := by rcases h_oneU with h | h; exact absurd h hLU; exact h
      have hLm := hchild_mem u huNo (K.leftChild (K.leafNN u)) (Or.inl rfl)
      have hL_m : K.leftChild (K.leafNN u) ∈ K.Z_MN ∪ K.P_NN ∨ K.leftChild (K.leafNN u) ∈ K.I_1A := by
        rcases hLm with h1 | h2 | h3; exact Or.inl h1; exact Or.inr h2; exact absurd h3 hLU
      exact ⟨huNo, hu0A, by simp [P8Ctx.eUOf, hLU, hRU], by simp [P8Ctx.yUOf, hLU], Or.inl (by simp [P8Ctx.yUOf, hLU]), by simp only [P8Ctx.yUOf, hLU, ↓reduceIte]; exact hL_m⟩
  have hLe0_canon : ∀ u ∈ L_e0, ∃ (j : Fin 256) (ch cz cy majz : Bool), u = K.gOut j ∧
      (∀ xb, K.P.trace xb (.gate (K.leafNN u)) = !majz ↔
        (K.P.trace xb (.gate (K.eUOf (K.leafNN u))) = !(K.ceUOf (K.leafNN u)) ∧ K.P.trace xb (.gate (K.yUOf (K.leafNN u))) = !cy)) ∧
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !(K.majOutOf j) ↔
          (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u)) = !ch ∧ K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = !cz)) ∧
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u)) = ch → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j) ∧
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j)) ∧
      (∀ w ∈ K.A_NN, w ≠ u → (K.leftChild w = K.hubNN u ∨ K.rightChild w = K.hubNN u) →
        ∃ jw : Fin 256, w = K.gOut jw ∧ jw ≠ j ∧
          ∀ x : ZMod Secp256k1.n, x ≠ 0 →
            (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jw = !(K.majOutOf jw) → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u)) = !ch) ∧
            (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jw = !(K.majOutOf jw) → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !(K.majOutOf j)) ∧
            (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jw = !(K.majOutOf jw) → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = cz)) ∧
      (∃ us ∈ K.A_NN, us ≠ u ∧ (K.leftChild us = K.hubNN u ∨ K.rightChild us = K.hubNN u)) := by
    intro u hu
    have hu0A := (hLe0_spec u hu).2.1
    rcases Finset.mem_filter.mp hu0A with ⟨huhi, hz0A⟩
    obtain ⟨j, ch, cz, rfl, hpair, hsib, hex⟩ := K.ann_hi_canon huhi
    have hsp0 := (K.i0a_spec_canon hz0A).2.2.2.2.2
    set t := andTypeTripleP8 (K.P.lines (K.leafNN (K.gOut j))).op
    by_cases hLU : K.leftChild (K.leafNN (K.gOut j)) ∈ K.U
    · refine ⟨j, ch, cz, t.2.1, t.2.2, rfl, fun xb => ?_, hpair, hsib, hex⟩
      simp only [P8Ctx.eUOf, P8Ctx.ceUOf, P8Ctx.yUOf, hLU, ↓reduceIte]; exact hsp0 xb
    · refine ⟨j, ch, cz, t.1, t.2.2, rfl, fun xb => ?_, hpair, hsib, hex⟩
      simp only [P8Ctx.eUOf, P8Ctx.ceUOf, P8Ctx.yUOf, hLU, ↓reduceIte]; exact (hsp0 xb).trans and_comm
  have hsame_hub : ∀ u₁ ∈ L_e0, ∀ u₂ ∈ L_e0, K.eUOf (K.leafNN u₁) = K.eUOf (K.leafNN u₂) → K.hubNN u₁ = K.hubNN u₂ := by
    have hdiff_lt : ∀ u₁ ∈ L_e0, ∀ u₂ ∈ L_e0, K.eUOf (K.leafNN u₁) = K.eUOf (K.leafNN u₂) →
        K.hubNN u₁ ≠ K.hubNN u₂ → (K.leafNN u₁).val < (K.leafNN u₂).val → False := by
      intro u₁ h1 u₂ h2 he_eq hhub_ne hlt12
      obtain ⟨_, hu₁0A, _, _, hy₁ch, hy₁m⟩ := hLe0_spec u₁ h1
      obtain ⟨_, hu₂0A, _, _, hy₂ch, hy₂m⟩ := hLe0_spec u₂ h2
      obtain ⟨j₁, ch₁, cz₁, cy₁, majz₁, rfl, hsp₁, hp₁, hsib₁, ⟨us₁, hus₁, hus₁_ne, hus₁_rd⟩⟩ := hLe0_canon u₁ h1
      obtain ⟨j₂, ch₂, cz₂, cy₂, majz₂, rfl, hsp₂, hp₂, hsib₂, ⟨us₂, hus₂, hus₂_ne, hus₂_rd⟩⟩ := hLe0_canon u₂ h2
      obtain ⟨js₁, rfl, hjs1_1, hsp_s1⟩ := hsib₁ us₁ hus₁ hus₁_ne hus₁_rd
      obtain ⟨js₂, rfl, hjs2_2, hsp_s2⟩ := hsib₂ us₂ hus₂ hus₂_ne hus₂_rd
      have hu₁hi := (Finset.mem_filter.mp hu₁0A).1; have hu₂hi := (Finset.mem_filter.mp hu₂0A).1
      have hh₁H := (K.ann_hi_spec hu₁hi).1; have hh₂H := (K.ann_hi_spec hu₂hi).1
      have h12_ne : j₁ ≠ j₂ := fun h => hhub_ne (by rw [h])
      have hjs1_2 : js₁ ≠ j₂ := fun h => hhub_ne (K.ann_hi_hub_unique hu₂hi hh₁H (by rw [← h]; exact hus₁_rd)).symm
      have hjs2_1 : js₂ ≠ j₁ := fun h => hhub_ne (K.ann_hi_hub_unique hu₁hi hh₂H (by rw [← h]; exact hus₂_rd))
      have hjs12 : js₁ ≠ js₂ := by
        intro h
        have h1hi : K.gOut js₁ ∈ K.A_NN_hi := Finset.mem_sdiff.mpr ⟨hus₁, fun hI => by
          have hd := (Finset.mem_filter.mp hI).2; have h2d := (Finset.mem_filter.mp hh₁H).2
          rcases hus₁_rd with hr | hr <;> [rw [hr] at hd; rw [hr] at hd] <;> omega⟩
        exact hhub_ne ((K.ann_hi_hub_unique h1hi hh₁H hus₁_rd).symm.trans (K.ann_hi_hub_unique h1hi hh₂H (h ▸ hus₂_rd)))
      set e := K.eUOf (K.leafNN (K.gOut j₁)); set ce₁ := K.ceUOf (K.leafNN (K.gOut j₁)); set ce₂ := K.ceUOf (K.leafNN (K.gOut j₂))
      have hsp₂' : ∀ xb, K.P.trace xb (.gate (K.leafNN (K.gOut j₂))) = !majz₂ ↔ (K.P.trace xb (.gate e) = !ce₂ ∧ K.P.trace xb (.gate (K.yUOf (K.leafNN (K.gOut j₂)))) = !cy₂) :=
        fun xb => by rw [he_eq]; exact hsp₂ xb
      by_cases hce : ce₁ = ce₂
      · by_cases hP1_N2 : majz₁ = cz₁ ∧ majz₂ = !cz₂
        · have hf1 : ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) →
              K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce₂ := fun x hx hm => by
            rw [← hce]; exact ((hsp₁ _).mp (hP1_N2.1.symm ▸ ((hp₁ x hx).1.mp hm).2)).1
          rcases hy₂m with hy2ZP | hy2_1A
          · obtain ⟨j', cy', _, hne', _, hsp'⟩ := K.pzr_ctrl_canon hy2ZP (K.gOut j₂) (havoid_self hu₂0A hy₂ch)
            have hj2' : j₂ ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
            have hcy2_eq := hpzr_eq hu₂0A rfl hj2' hjs2_2 (fun x hx => (hp₂ x hx).2.2) (fun x hx => (hsp_s2 x hx).2.1) (i0_ctrl_p8 hsp₂').2 (fun x hx => (hsp' x hx).2)
            let J : Finset (Fin 256) := {j₂, j₁, j'}
            let f : Fin 256 → Bool := fun i => if i = j₂ then !(K.majOutOf j₂) else !(K.majOutOf i)
            exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J (card_insert3_le_10_p8 j₂ j₁ j') f fun x hx hf => by
              have hf2 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !(K.majOutOf j₂) := by simpa [f] using hf j₂ (by simp [J])
              have hf1v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) := by simpa [f, h12_ne] using hf j₁ (by simp [J])
              have hf'v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') := by simpa [f, Ne.symm hj2'] using hf j' (by simp [J])
              have hbad := (hp₂ x hx).2.2 (by have h := (hsp₂' _).mpr ⟨hf1 x hx hf1v, hcy2_eq ▸ (hsp' x hx).2 hf'v⟩; rw [hP1_N2.2, Bool.not_not] at h; exact h)
              rw [hf2] at hbad; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hbad <;> cases hbad
          · have hmy2 := (hi1a_ok hu₂0A rfl hus₂ hjs2_2 (fun x hx => (hp₂ x hx).2.2) (fun x hx => (hsp_s2 x hx).2.1) (i0_ctrl_p8 hsp₂').2 hy2_1A).1
            exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm h12_ne) (K.coordOf (K.yUOf (K.leafNN (K.gOut j₂)))) (K.i1a_spec hy2_1A).1
              (!(K.majOutOf j₁)) (K.cInOf (K.yUOf (K.leafNN (K.gOut j₂)))) (K.majOutOf j₂) fun x hx hm1 hxy =>
              (hp₂ x hx).2.2 (by have h := (hsp₂' _).mpr ⟨hf1 x hx hm1, (K.i1a_ctrl_in hy2_1A _ hxy).trans hmy2⟩; rw [hP1_N2.2, Bool.not_not] at h; exact h)
        · have hcase : majz₂ = cz₂ ∨ (majz₁ = !cz₁ ∧ majz₂ = !cz₂) := by
            by_cases h2P : majz₂ = cz₂
            · exact Or.inl h2P
            · exact Or.inr ⟨by by_contra h1N; exact hP1_N2 ⟨bool_eq_of_ne_not_p8 h1N, bool_eq_not_of_ne_p8 h2P⟩, bool_eq_not_of_ne_p8 h2P⟩
          have hf2_e : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
              K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = (if majz₂ = cz₂ then !(K.majOutOf j₂) else K.majOutOf j₂) →
              K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js₂ = !(K.majOutOf js₂) →
              K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce₁ := fun x hx hm2 hms2 => by
            rw [hce]; by_cases h2P : majz₂ = cz₂
            · simp only [h2P, ↓reduceIte] at hm2; exact ((hsp₂' _).mp (h2P.symm ▸ ((hp₂ x hx).1.mp hm2).2)).1
            · simp only [h2P, ↓reduceIte] at hm2
              exact ((hsp₂' _).mp (by rw [bool_eq_not_of_ne_p8 h2P, Bool.not_not]; exact (hsp_s2 x hx).2.2 hms2 hm2)).1
          rcases hy₁m with hy1ZP | hy1_1A
          · have hy1_lt_z2 : (K.yUOf (K.leafNN (K.gOut j₁))).val < (K.leafNN (K.gOut j₂)).val := by
              have hsp := K.i0a_spec (Finset.mem_filter.mp hu₁0A).2
              have hlt : (K.yUOf (K.leafNN (K.gOut j₁))).val < (K.leafNN (K.gOut j₁)).val := by
                dsimp only [P8Ctx.yUOf]; split_ifs <;> [exact hsp.2.2.2.2.1; exact hsp.2.2.2.1]
              exact lt_trans hlt hlt12
            have hex_j' : ∃ (j' : Fin 256) (cy' : Bool), j' ≠ j₁ ∧ j' ≠ j₂ ∧
                ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
                  K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.yUOf (K.leafNN (K.gOut j₁)))) = !cy' := by
              by_cases h_is_h2 : K.yUOf (K.leafNN (K.gOut j₁)) = K.hubNN (K.gOut j₂)
              · exact ⟨js₂, ch₂, hjs2_1, hjs2_2, fun x hx hm => by rw [h_is_h2]; exact (hsp_s2 x hx).1 hm⟩
              · by_cases h_is_h1 : K.yUOf (K.leafNN (K.gOut j₁)) = K.hubNN (K.gOut j₁)
                · exact ⟨js₁, ch₁, hjs1_1, hjs1_2, fun x hx hm => by rw [h_is_h1]; exact (hsp_s1 x hx).1 hm⟩
                · obtain ⟨j', cy', _, hne1', hread', hsp'⟩ := K.pzr_ctrl_canon hy1ZP (K.gOut j₁) (havoid_self hu₁0A hy₁ch)
                  have hne2' : K.gOut j' ≠ K.gOut j₂ := by
                    intro heq; rw [heq] at hread'
                    rcases K.ann_star.2.2 (K.gOut j₂) hu₂hi with ⟨hL, _, _, _⟩ | ⟨_, _, hLn, _⟩
                    · rcases hread' with hl | hr
                      · exact h_is_h2 (hl.symm.trans (by dsimp only [P8Ctx.hubNN]; split_ifs; rfl))
                      · have hz2 : K.leafNN (K.gOut j₂) = K.rightChild (K.gOut j₂) := by dsimp only [P8Ctx.leafNN]; split_ifs; rfl
                        rw [hz2, hr] at hy1_lt_z2; exact lt_irrefl _ hy1_lt_z2
                    · rcases hread' with hl | hr
                      · have hz2 : K.leafNN (K.gOut j₂) = K.leftChild (K.gOut j₂) := by dsimp only [P8Ctx.leafNN]; split_ifs; rfl
                        rw [hz2, hl] at hy1_lt_z2; exact lt_irrefl _ hy1_lt_z2
                      · exact h_is_h2 (hr.symm.trans (by dsimp only [P8Ctx.hubNN]; split_ifs; rfl))
                  exact ⟨j', cy', fun h => hne1' (congrArg K.gOut h), fun h => hne2' (congrArg K.gOut h), fun x hx => (hsp' x hx).2⟩
            obtain ⟨j', cy', hj'1, hj'2, hsp'⟩ := hex_j'
            have hcy1_eq := hpzr_eq hu₁0A rfl (Ne.symm hj'1) hjs1_1 (fun x hx => (hp₁ x hx).2.2) (fun x hx => (hsp_s1 x hx).2.1) (i0_ctrl_p8 hsp₁).2 hsp'
            let J : Finset (Fin 256) := insert j' {j₁, js₁, j₂, js₂}
            have hJ5 : J.card ≤ 10 := by
              have h1 := Finset.card_insert_le j' ({j₁, js₁, j₂, js₂} : Finset (Fin 256))
              have h2 := Finset.card_insert_le j₁ ({js₁, j₂, js₂} : Finset (Fin 256))
              have h3 := Finset.card_insert_le js₁ ({j₂, js₂} : Finset (Fin 256))
              have h4 := Finset.card_le_two (a := j₂) (b := js₂)
              change (insert j' ({j₁, js₁, j₂, js₂} : Finset (Fin 256))).card ≤ 10; omega
            let f : Fin 256 → Bool := fun i =>
              if i = j₁ then (if majz₁ = cz₁ then K.majOutOf j₁ else !(K.majOutOf j₁))
              else if i = j₂ then (if majz₂ = cz₂ then !(K.majOutOf j₂) else K.majOutOf j₂)
              else !(K.majOutOf i)
            exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J hJ5 f fun x hx hf => by
              have hf1v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = if majz₁ = cz₁ then K.majOutOf j₁ else !(K.majOutOf j₁) := by
                simpa [f] using hf j₁ (by simp [J])
              have hfs1v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js₁ = !(K.majOutOf js₁) := by
                simpa [f, hjs1_1, hjs1_2] using hf js₁ (by simp [J])
              have hf2v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = if majz₂ = cz₂ then !(K.majOutOf j₂) else K.majOutOf j₂ := by
                simpa [f, Ne.symm h12_ne] using hf j₂ (by simp [J])
              have hfs2v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js₂ = !(K.majOutOf js₂) := by
                simpa [f, hjs2_1, hjs2_2] using hf js₂ (by simp [J])
              have hf'v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') := by
                simpa [f, hj'1, hj'2] using hf j' (by simp [J])
              have hev := hf2_e x hx hf2v hfs2v
              have hyv := hcy1_eq ▸ hsp' x hx hf'v
              by_cases h1P : majz₁ = cz₁
              · simp only [h1P, ↓reduceIte] at hf1v
                have hbad := (hsp_s1 x hx).2.1 hfs1v (by rw [← h1P]; exact (hsp₁ _).mpr ⟨hev, hyv⟩)
                rw [hf1v] at hbad; cases hm0 : K.majOutOf j₁ <;> rw [hm0] at hbad <;> cases hbad
              · simp only [h1P, ↓reduceIte] at hf1v
                have hbad := (hp₁ x hx).2.2 (by have h := (hsp₁ _).mpr ⟨hev, hyv⟩; rw [bool_eq_not_of_ne_p8 h1P, Bool.not_not] at h; exact h)
                rw [hf1v] at hbad; cases hm0 : K.majOutOf j₁ <;> rw [hm0] at hbad <;> cases hbad
          · have hmy1 := (hi1a_ok hu₁0A rfl hus₁ hjs1_1 (fun x hx => (hp₁ x hx).2.2) (fun x hx => (hsp_s1 x hx).2.1) (i0_ctrl_p8 hsp₁).2 hy1_1A).1
            have hya1 := (K.i1a_spec hy1_1A).1
            rcases hcase with h2P | ⟨h1N, h2N⟩
            · by_cases h1P : majz₁ = cz₁
              · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ js₁ h12_ne (Ne.symm hjs1_1) (Ne.symm hjs1_2)
                  (K.coordOf (K.yUOf (K.leafNN (K.gOut j₁)))) hya1 (!(K.majOutOf j₂)) (!(K.majOutOf js₁)) (K.cInOf (K.yUOf (K.leafNN (K.gOut j₁)))) (!(K.majOutOf j₁))
                  fun x hx hm2 hms1 hxy => (hsp_s1 x hx).2.1 hms1 (by
                    have hev : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce₁ := by
                      rw [hce]; exact ((hsp₂' _).mp (h2P.symm ▸ ((hp₂ x hx).1.mp hm2).2)).1
                    rw [← h1P]; exact (hsp₁ _).mpr ⟨hev, (K.i1a_ctrl_in hy1_1A _ hxy).trans hmy1⟩)
              · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ h12_ne
                  (K.coordOf (K.yUOf (K.leafNN (K.gOut j₁)))) hya1 (!(K.majOutOf j₂)) (K.cInOf (K.yUOf (K.leafNN (K.gOut j₁)))) (K.majOutOf j₁)
                  fun x hx hm2 hxy => (hp₁ x hx).2.2 (by
                    have hev : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce₁ := by
                      rw [hce]; exact ((hsp₂' _).mp (h2P.symm ▸ ((hp₂ x hx).1.mp hm2).2)).1
                    have h := (hsp₁ _).mpr ⟨hev, (K.i1a_ctrl_in hy1_1A _ hxy).trans hmy1⟩; rw [bool_eq_not_of_ne_p8 h1P, Bool.not_not] at h; exact h)
            · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ js₂ h12_ne (Ne.symm hjs2_1) (Ne.symm hjs2_2)
                (K.coordOf (K.yUOf (K.leafNN (K.gOut j₁)))) hya1 (K.majOutOf j₂) (!(K.majOutOf js₂)) (K.cInOf (K.yUOf (K.leafNN (K.gOut j₁)))) (K.majOutOf j₁)
                fun x hx hm2 hms2 hxy => (hp₁ x hx).2.2 (by
                  have hev : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce₁ := by
                    rw [hce]; exact ((hsp₂' _).mp (by rw [h2N, Bool.not_not]; exact (hsp_s2 x hx).2.2 hms2 hm2)).1
                  have h := (hsp₁ _).mpr ⟨hev, (K.i1a_ctrl_in hy1_1A _ hxy).trans hmy1⟩; rw [h1N, Bool.not_not] at h; exact h)
      · have hnce : (!ce₁) = ce₂ := (bool_eq_not_of_ne_p8 (Ne.symm hce)).symm
        let J : Finset (Fin 256) := {j₁, js₁, j₂, js₂}
        let f : Fin 256 → Bool := fun i =>
          if i = j₁ then (if majz₁ = cz₁ then !(K.majOutOf j₁) else K.majOutOf j₁)
          else if i = js₁ then !(K.majOutOf js₁)
          else if i = j₂ then (if majz₂ = cz₂ then !(K.majOutOf j₂) else K.majOutOf j₂)
          else !(K.majOutOf js₂)
        exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J (card_insert4_le_10_p8 j₁ js₁ j₂ js₂) f fun x hx hf => by
          have hf1v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = if majz₁ = cz₁ then !(K.majOutOf j₁) else K.majOutOf j₁ := by simpa [f] using hf j₁ (by simp [J])
          have hfs1v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js₁ = !(K.majOutOf js₁) := by simpa [f, hjs1_1] using hf js₁ (by simp [J])
          have hf2v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = if majz₂ = cz₂ then !(K.majOutOf j₂) else K.majOutOf j₂ := by simpa [f, Ne.symm h12_ne, Ne.symm hjs1_2] using hf j₂ (by simp [J])
          have hfs2v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js₂ = !(K.majOutOf js₂) := by simpa [f, hjs2_1, Ne.symm hjs12, hjs2_2] using hf js₂ (by simp [J])
          have he_ce2 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = ce₂ := by
            rw [← hnce]; by_cases h1P : majz₁ = cz₁
            · simp only [h1P, ↓reduceIte] at hf1v; exact ((hsp₁ _).mp (h1P.symm ▸ ((hp₁ x hx).1.mp hf1v).2)).1
            · simp only [h1P, ↓reduceIte] at hf1v
              exact ((hsp₁ _).mp (by rw [bool_eq_not_of_ne_p8 h1P, Bool.not_not]; exact (hsp_s1 x hx).2.2 hfs1v hf1v)).1
          by_cases h2P : majz₂ = cz₂
          · simp only [h2P, ↓reduceIte] at hf2v
            have hbad := (hp₂ x hx).2.2 (((i0_ctrl_p8 hsp₂').1 _ he_ce2).trans h2P)
            rw [hf2v] at hbad; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hbad <;> cases hbad
          · simp only [h2P, ↓reduceIte] at hf2v
            have hbad := (hsp_s2 x hx).2.1 hfs2v (((i0_ctrl_p8 hsp₂').1 _ he_ce2).trans (bool_eq_not_of_ne_p8 h2P))
            rw [hf2v] at hbad; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hbad <;> cases hbad
    intro u₁ h1 u₂ h2 he_eq; by_contra hhub_ne
    have hne : u₁ ≠ u₂ := fun h => hhub_ne (by rw [h])
    have hl_ne : K.leafNN u₁ ≠ K.leafNN u₂ := fun h => hne (K.ann_hi_leaf_inj (Finset.mem_filter.mp (hLe0_spec u₁ h1).2.1).1 (Finset.mem_filter.mp (hLe0_spec u₂ h2).2.1).1 h)
    rcases lt_or_gt_of_ne hl_ne with hlt | hgt
    · exact hdiff_lt u₁ h1 u₂ h2 he_eq hhub_ne hlt
    · exact hdiff_lt u₂ h2 u₁ h1 he_eq.symm (Ne.symm hhub_ne) hgt
  have hfib2 : ∀ e ∈ K.U, (L_e0.filter fun u => K.eUOf (K.leafNN u) = e).card ≤ 2 := by
    intro e _; by_contra hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < (L_e0.filter fun u => K.eUOf (K.leafNN u) = e).card)
    have hsort : ∃ u₁ u₂ u₃ : Fin s,
        u₁ ∈ L_e0 ∧ K.eUOf (K.leafNN u₁) = e ∧ u₂ ∈ L_e0 ∧ K.eUOf (K.leafNN u₂) = e ∧ u₃ ∈ L_e0 ∧ K.eUOf (K.leafNN u₃) = e ∧
        u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧ (K.leafNN u₁).val < (K.leafNN u₂).val ∧ (K.leafNN u₂).val < (K.leafNN u₃).val := by
      have hlt_ne : ∀ x y : Fin s, x ∈ L_e0 → y ∈ L_e0 → x ≠ y → (K.leafNN x).val < (K.leafNN y).val ∨ (K.leafNN y).val < (K.leafNN x).val := by
        intro x y hx hy hne
        have hne_l : K.leafNN x ≠ K.leafNN y := fun h => hne (K.ann_hi_leaf_inj (Finset.mem_filter.mp (hLe0_spec x hx).2.1).1 (Finset.mem_filter.mp (hLe0_spec y hy).2.1).1 h)
        rcases lt_or_gt_of_ne hne_l with h | h <;> [exact Or.inl h; exact Or.inr h]
      rcases Finset.mem_filter.mp ha with ⟨haL, hea⟩; rcases Finset.mem_filter.mp hb with ⟨hbL, heb⟩; rcases Finset.mem_filter.mp hc with ⟨hcL, hec⟩
      rcases hlt_ne a b haL hbL hab with h1 | h1 <;> rcases hlt_ne b c hbL hcL hbc with h2 | h2 <;> rcases hlt_ne a c haL hcL hac with h3 | h3
      · exact ⟨a, b, c, haL, hea, hbL, heb, hcL, hec, hab, hac, hbc, h1, h2⟩
      · omega
      · exact ⟨a, c, b, haL, hea, hcL, hec, hbL, heb, hac, hab, Ne.symm hbc, h3, h2⟩
      · exact ⟨c, a, b, hcL, hec, haL, hea, hbL, heb, Ne.symm hac, Ne.symm hbc, hab, h3, h1⟩
      · exact ⟨b, a, c, hbL, heb, haL, hea, hcL, hec, Ne.symm hab, hbc, hac, h1, h3⟩
      · exact ⟨b, c, a, hbL, heb, hcL, hec, haL, hea, hbc, Ne.symm hab, Ne.symm hac, h2, h3⟩
      · omega
      · exact ⟨c, b, a, hcL, hec, hbL, heb, haL, hea, Ne.symm hbc, Ne.symm hac, Ne.symm hab, h2, h1⟩
    obtain ⟨u₁, u₂, u₃, h1L, he₁, h2L, he₂, h3L, he₃, h12, h13, h23, hlt12, hlt23⟩ := hsort
    have hh12 : K.hubNN u₁ = K.hubNN u₂ := hsame_hub u₁ h1L u₂ h2L (he₁.trans he₂.symm)
    have hh13 : K.hubNN u₁ = K.hubNN u₃ := hsame_hub u₁ h1L u₃ h3L (he₁.trans he₃.symm)
    obtain ⟨_, hu₁0A, _, _, hy₁ch, hy₁m⟩ := hLe0_spec u₁ h1L
    obtain ⟨_, hu₂0A, _, _, _, _⟩ := hLe0_spec u₂ h2L
    obtain ⟨_, hu₃0A, _, _, _, _⟩ := hLe0_spec u₃ h3L
    obtain ⟨j₁, ch₁, cz₁, cy₁, majz₁, rfl, hsp₁, hp₁, _, _⟩ := hLe0_canon u₁ h1L
    obtain ⟨j₂, ch₂, cz₂, cy₂, majz₂, rfl, hsp₂, hp₂, _, _⟩ := hLe0_canon u₂ h2L
    obtain ⟨j₃, ch₃, cz₃, cy₃, majz₃, rfl, hsp₃, hp₃, _, _⟩ := hLe0_canon u₃ h3L
    have hj12 : j₁ ≠ j₂ := fun h => h12 (congrArg K.gOut h)
    have hj13 : j₁ ≠ j₃ := fun h => h13 (congrArg K.gOut h)
    have hj23 : j₂ ≠ j₃ := fun h => h23 (congrArg K.gOut h)
    have hu₁NN := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₁0A).1).1
    have hu₂NN := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₂0A).1).1
    have hu₃NN := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₃0A).1).1
    have hch12 : ch₁ = ch₂ := K.hub_same_ctrl (Finset.mem_filter.mp hu₁NN).1 (Finset.mem_filter.mp hu₂NN).1 h12 rfl rfl
      (fun x hx => (hp₁ x hx).2.1) (fun x hx hm => by rw [hh12]; exact ((hp₂ x hx).1.mp hm).1)
    have hch13 : ch₁ = ch₃ := K.hub_same_ctrl (Finset.mem_filter.mp hu₁NN).1 (Finset.mem_filter.mp hu₃NN).1 h13 rfl rfl
      (fun x hx => (hp₁ x hx).2.1) (fun x hx hm => by rw [hh13]; exact ((hp₃ x hx).1.mp hm).1)
    have hsp₁' : ∀ xb, K.P.trace xb (.gate (K.leafNN (K.gOut j₁))) = !majz₁ ↔ (K.P.trace xb (.gate e) = !(K.ceUOf (K.leafNN (K.gOut j₁))) ∧ K.P.trace xb (.gate (K.yUOf (K.leafNN (K.gOut j₁)))) = !cy₁) := fun xb => by rw [← he₁]; exact hsp₁ xb
    have hsp₂' : ∀ xb, K.P.trace xb (.gate (K.leafNN (K.gOut j₂))) = !majz₂ ↔ (K.P.trace xb (.gate e) = !(K.ceUOf (K.leafNN (K.gOut j₂))) ∧ K.P.trace xb (.gate (K.yUOf (K.leafNN (K.gOut j₂)))) = !cy₂) := fun xb => by rw [← he₂]; exact hsp₂ xb
    have hsp₃' : ∀ xb, K.P.trace xb (.gate (K.leafNN (K.gOut j₃))) = !majz₃ ↔ (K.P.trace xb (.gate e) = !(K.ceUOf (K.leafNN (K.gOut j₃))) ∧ K.P.trace xb (.gate (K.yUOf (K.leafNN (K.gOut j₃)))) = !cy₃) := fun xb => by rw [← he₃]; exact hsp₃ xb
    have hP_kills_same : ∀ (u_p u_t : Fin s) (j_p j_t : Fin 256) (ch_t cz_p cz_t cy_t majz_t : Bool),
        u_p ∈ L_e0 → u_t ∈ L_e0 → u_p = K.gOut j_p → u_t = K.gOut j_t → j_p ≠ j_t →
        K.hubNN u_p = K.hubNN u_t → K.eUOf (K.leafNN u_p) = e → K.eUOf (K.leafNN u_t) = e →
        (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_p = !(K.majOutOf j_p) →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !(K.ceUOf (K.leafNN u_p)) ∧
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u_t)) = !ch_t) →
        (∀ x : ZMod Secp256k1.n, x ≠ 0 →
          (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_t = !(K.majOutOf j_t) ↔
            (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u_t)) = !ch_t ∧
             K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u_t)) = !cz_t)) ∧
          (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u_t)) = cz_t →
            K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_t = K.majOutOf j_t)) →
        (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate (K.leafNN u_t)) = !majz_t ↔
          (K.P.trace xb (.gate e) = !(K.ceUOf (K.leafNN u_t)) ∧ K.P.trace xb (.gate (K.yUOf (K.leafNN u_t))) = !cy_t)) →
        False := by
      intro u_p u_t j_p j_t ch_t _ cz_t cy_t majz_t hpL htL rfl rfl hjpt _ _ _ hf_p hpt hspt
      have hut0A := (hLe0_spec (K.gOut j_t) htL).2.1
      have hupNN := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hLe0_spec (K.gOut j_p) hpL).2.1).1).1
      have hyt_ch := (hLe0_spec (K.gOut j_t) htL).2.2.2.2.1
      have hyt_m := (hLe0_spec (K.gOut j_t) htL).2.2.2.2.2
      have hps_t : ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_p = !(K.majOutOf j_p) →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j_t))) = !cz_t →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_t = !(K.majOutOf j_t) :=
        fun x hx hmp hz => (hpt x hx).1.mpr ⟨(hf_p x hx hmp).2, hz⟩
      by_cases hce : K.ceUOf (K.leafNN (K.gOut j_p)) = K.ceUOf (K.leafNN (K.gOut j_t))
      · rcases hyt_m with hytZP | hyt1A
        · obtain ⟨j', cy', _, hne', _, hsp'⟩ := K.pzr_ctrl_canon hytZP (K.gOut j_t) (havoid_self hut0A hyt_ch)
          have hjt' : j_t ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
          have hcy_eq := hpzr_eq hut0A rfl hjt' hjpt (fun x hx => (hpt x hx).2) hps_t (i0_ctrl_p8 hspt).2 (fun x hx => (hsp' x hx).2)
          let J : Finset (Fin 256) := {j_t, j_p, j'}
          let f : Fin 256 → Bool := fun i => if i = j_t then (if majz_t = cz_t then K.majOutOf j_t else !(K.majOutOf j_t)) else !(K.majOutOf i)
          exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J (card_insert3_le_10_p8 j_t j_p j') f fun x hx hf => by
            have hftv : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_t = if majz_t = cz_t then K.majOutOf j_t else !(K.majOutOf j_t) := by simpa [f] using hf j_t (by simp [J])
            have hfpv : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_p = !(K.majOutOf j_p) := by simpa [f, hjpt] using hf j_p (by simp [J])
            have hf'v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') := by simpa [f, Ne.symm hjt'] using hf j' (by simp [J])
            have hev : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !(K.ceUOf (K.leafNN (K.gOut j_t))) := hce ▸ (hf_p x hx hfpv).1
            have hyv := hcy_eq ▸ (hsp' x hx).2 hf'v
            by_cases hmzt : majz_t = cz_t
            · simp only [hmzt, ↓reduceIte] at hftv
              have hbad := hps_t x hx hfpv (by rw [← hmzt]; exact (hspt _).mpr ⟨hev, hyv⟩)
              rw [hftv] at hbad; cases hm0 : K.majOutOf j_t <;> rw [hm0] at hbad <;> cases hbad
            · simp only [hmzt, ↓reduceIte] at hftv
              have hbad := (hpt x hx).2 (by have h := (hspt _).mpr ⟨hev, hyv⟩; rw [bool_eq_not_of_ne_p8 hmzt, Bool.not_not] at h; exact h)
              rw [hftv] at hbad; cases hm0 : K.majOutOf j_t <;> rw [hm0] at hbad <;> cases hbad
        · have hmyt := (hi1a_ok hut0A rfl hupNN hjpt (fun x hx => (hpt x hx).2) hps_t (i0_ctrl_p8 hspt).2 hyt1A).1
          have hyta1 := (K.i1a_spec hyt1A).1
          by_cases hmzt : majz_t = cz_t
          · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j_t j_p (Ne.symm hjpt) (K.coordOf (K.yUOf (K.leafNN (K.gOut j_t)))) hyta1 (!(K.majOutOf j_p)) (K.cInOf (K.yUOf (K.leafNN (K.gOut j_t)))) (!(K.majOutOf j_t))
              fun x hx hmp hxy => hps_t x hx hmp (by rw [← hmzt]; exact (hspt _).mpr ⟨hce ▸ (hf_p x hx hmp).1, (K.i1a_ctrl_in hyt1A _ hxy).trans hmyt⟩)
          · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j_t j_p (Ne.symm hjpt) (K.coordOf (K.yUOf (K.leafNN (K.gOut j_t)))) hyta1 (!(K.majOutOf j_p)) (K.cInOf (K.yUOf (K.leafNN (K.gOut j_t)))) (K.majOutOf j_t)
              fun x hx hmp hxy => (hpt x hx).2 (by have h := (hspt _).mpr ⟨hce ▸ (hf_p x hx hmp).1, (K.i1a_ctrl_in hyt1A _ hxy).trans hmyt⟩; rw [bool_eq_not_of_ne_p8 hmzt, Bool.not_not] at h; exact h)
      · have hnce : (!(K.ceUOf (K.leafNN (K.gOut j_p)))) = K.ceUOf (K.leafNN (K.gOut j_t)) := (bool_eq_not_of_ne_p8 (Ne.symm hce)).symm
        obtain ⟨k, hlo, hhi, hkp, hkt⟩ := all4_output_pair_p8 j_p j_t hjpt (!(K.majOutOf j_p)) (if majz_t = cz_t then !(K.majOutOf j_t) else K.majOutOf j_t)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hmp : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j_p = !(K.majOutOf j_p) := by
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j_p, hkp]
        have he_ce : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate e) = K.ceUOf (K.leafNN (K.gOut j_t)) :=
          (hf_p _ hne0 hmp).1.trans hnce
        by_cases hmzt : majz_t = cz_t
        · simp only [hmzt, ↓reduceIte] at hkt
          have hf := (hpt _ hne0).2 (((i0_ctrl_p8 hspt).1 _ he_ce).trans hmzt)
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j_t, hkt] at hf; cases hm0 : K.majOutOf j_t <;> rw [hm0] at hf <;> cases hf
        · simp only [hmzt, ↓reduceIte] at hkt
          have hf := hps_t _ hne0 hmp (((i0_ctrl_p8 hspt).1 _ he_ce).trans (bool_eq_not_of_ne_p8 hmzt))
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j_t, hkt] at hf; cases hm0 : K.majOutOf j_t <;> rw [hm0] at hf <;> cases hf
    have hN1 : majz₁ = !cz₁ := by
      by_contra h; have h1P := bool_eq_of_ne_not_p8 h
      exact hP_kills_same (K.gOut j₁) (K.gOut j₂) j₁ j₂ ch₂ cz₁ cz₂ cy₂ majz₂ h1L h2L rfl rfl hj12 hh12 he₁ he₂
        (fun x hx hm => ⟨((hsp₁' _).mp (h1P.symm ▸ ((hp₁ x hx).1.mp hm).2)).1, by rw [← hh12, ← hch12]; exact ((hp₁ x hx).1.mp hm).1⟩)
        (fun x hx => ⟨(hp₂ x hx).1, (hp₂ x hx).2.2⟩) hsp₂'
    have hN2 : majz₂ = !cz₂ := by
      by_contra h; have h2P := bool_eq_of_ne_not_p8 h
      exact hP_kills_same (K.gOut j₂) (K.gOut j₁) j₂ j₁ ch₁ cz₂ cz₁ cy₁ majz₁ h2L h1L rfl rfl (Ne.symm hj12) hh12.symm he₂ he₁
        (fun x hx hm => ⟨((hsp₂' _).mp (h2P.symm ▸ ((hp₂ x hx).1.mp hm).2)).1, by rw [hh12, hch12]; exact ((hp₂ x hx).1.mp hm).1⟩)
        (fun x hx => ⟨(hp₁ x hx).1, (hp₁ x hx).2.2⟩) hsp₁'
    have hN3 : majz₃ = !cz₃ := by
      by_contra h; have h3P := bool_eq_of_ne_not_p8 h
      exact hP_kills_same (K.gOut j₃) (K.gOut j₁) j₃ j₁ ch₁ cz₃ cz₁ cy₁ majz₁ h3L h1L rfl rfl (Ne.symm hj13) hh13.symm he₃ he₁
        (fun x hx hm => ⟨((hsp₃' _).mp (h3P.symm ▸ ((hp₃ x hx).1.mp hm).2)).1, by rw [hh13, hch13]; exact ((hp₃ x hx).1.mp hm).1⟩)
        (fun x hx => ⟨(hp₁ x hx).1, (hp₁ x hx).2.2⟩) hsp₁'
    have hce31 : K.ceUOf (K.leafNN (K.gOut j₃)) = K.ceUOf (K.leafNN (K.gOut j₁)) := by
      by_contra hne_ce
      have hnce : (!(K.ceUOf (K.leafNN (K.gOut j₃)))) = K.ceUOf (K.leafNN (K.gOut j₁)) := (bool_eq_not_of_ne_p8 (Ne.symm hne_ce)).symm
      obtain ⟨k, hlo, hhi, hk1, hk2, hk3⟩ := all8_output_triple_p8 j₁ j₂ j₃ hj12 hj13 hj23 (K.majOutOf j₁) (!(K.majOutOf j₂)) (K.majOutOf j₃)
      have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
      have hh2 : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.hubNN (K.gOut j₁))) = !ch₁ := by
        rw [hh12, hch12]; exact ((hp₂ _ hne0).1.mp (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2])).1
      have hz3 : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₃))) = cz₃ := by
        by_contra hnz; have hbad := (hp₃ _ hne0).1.mpr ⟨by rw [← hh13, ← hch13]; exact hh2, bool_eq_not_of_ne_p8 hnz⟩
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₃, hk3] at hbad; cases hm0 : K.majOutOf j₃ <;> rw [hm0] at hbad <;> cases hbad
      have hev : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate e) = K.ceUOf (K.leafNN (K.gOut j₁)) :=
        (((hsp₃' _).mp (by rw [hN3, Bool.not_not]; exact hz3)).1).trans hnce
      have hbad := (hp₁ _ hne0).1.mpr ⟨hh2, ((i0_ctrl_p8 hsp₁').1 _ hev).trans hN1⟩
      rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1] at hbad; cases hm0 : K.majOutOf j₁ <;> rw [hm0] at hbad <;> cases hbad
    have h32_forces_e : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₃ = K.majOutOf j₃ →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !(K.majOutOf j₂) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !(K.ceUOf (K.leafNN (K.gOut j₁))) := fun x hx hm3 hm2 => by
      rw [← hce31]
      have hh2 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN (K.gOut j₃))) = !ch₃ := by
        rw [← hh13, ← hch13, hh12, hch12]; exact ((hp₂ x hx).1.mp hm2).1
      have hz3 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₃))) = cz₃ := by
        by_contra hnz; have hbad := (hp₃ x hx).1.mpr ⟨hh2, bool_eq_not_of_ne_p8 hnz⟩
        rw [hm3] at hbad; cases hm0 : K.majOutOf j₃ <;> rw [hm0] at hbad <;> cases hbad
      exact ((hsp₃' _).mp (by rw [hN3, Bool.not_not]; exact hz3)).1
    have h2_sib1 : ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !(K.majOutOf j₂) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₁))) = !cz₁ →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) := fun x hx hm2 hz =>
      (hp₁ x hx).1.mpr ⟨by rw [hh12, hch12]; exact ((hp₂ x hx).1.mp hm2).1, hz⟩
    rcases hy₁m with hy1ZP | hy1_1A
    · have hy1_lt_z3 : (K.yUOf (K.leafNN (K.gOut j₁))).val < (K.leafNN (K.gOut j₃)).val := by
        have hsp := K.i0a_spec (Finset.mem_filter.mp hu₁0A).2
        have hlt : (K.yUOf (K.leafNN (K.gOut j₁))).val < (K.leafNN (K.gOut j₁)).val := by
          dsimp only [P8Ctx.yUOf]; split_ifs <;> [exact hsp.2.2.2.2.1; exact hsp.2.2.2.1]
        exact lt_trans (lt_trans hlt hlt12) hlt23
      have hex_j' : ∃ (j' : Fin 256) (cy' : Bool), j' ≠ j₁ ∧ j' ≠ j₃ ∧
          ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
            K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.yUOf (K.leafNN (K.gOut j₁)))) = !cy' := by
        by_cases h_is_h : K.yUOf (K.leafNN (K.gOut j₁)) = K.hubNN (K.gOut j₁)
        · exact ⟨j₂, ch₂, Ne.symm hj12, hj23, fun x hx hm => by rw [h_is_h, hh12]; exact ((hp₂ x hx).1.mp hm).1⟩
        · obtain ⟨j', cy', _, hne1', hread', hsp'⟩ := K.pzr_ctrl_canon hy1ZP (K.gOut j₁) (havoid_self hu₁0A hy₁ch)
          have hne3' : K.gOut j' ≠ K.gOut j₃ := by
            intro heq; rw [heq] at hread'
            rcases K.ann_star.2.2 (K.gOut j₃) (Finset.mem_filter.mp hu₃0A).1 with ⟨hL, _, _, _⟩ | ⟨_, _, hLn, _⟩
            · rcases hread' with hl | hr
              · exact h_is_h (hl.symm.trans ((by dsimp only [P8Ctx.hubNN]; split_ifs; rfl : K.hubNN (K.gOut j₃) = K.leftChild (K.gOut j₃)).symm.trans hh13.symm))
              · have hz3 : K.leafNN (K.gOut j₃) = K.rightChild (K.gOut j₃) := by dsimp only [P8Ctx.leafNN]; split_ifs; rfl
                rw [hz3, hr] at hy1_lt_z3; exact lt_irrefl _ hy1_lt_z3
            · rcases hread' with hl | hr
              · have hz3 : K.leafNN (K.gOut j₃) = K.leftChild (K.gOut j₃) := by dsimp only [P8Ctx.leafNN]; split_ifs; rfl
                rw [hz3, hl] at hy1_lt_z3; exact lt_irrefl _ hy1_lt_z3
              · exact h_is_h (hr.symm.trans ((by dsimp only [P8Ctx.hubNN]; split_ifs; rfl : K.hubNN (K.gOut j₃) = K.rightChild (K.gOut j₃)).symm.trans hh13.symm))
          exact ⟨j', cy', fun h => hne1' (congrArg K.gOut h), fun h => hne3' (congrArg K.gOut h), fun x hx => (hsp' x hx).2⟩
      obtain ⟨j', cy', hj'1, hj'3, hsp'⟩ := hex_j'
      have hcy1_eq := hpzr_eq hu₁0A rfl (Ne.symm hj'1) (Ne.symm hj12) (fun x hx => (hp₁ x hx).2.2) h2_sib1 (i0_ctrl_p8 hsp₁').2 hsp'
      let J : Finset (Fin 256) := {j₁, j₂, j₃, j'}
      let f : Fin 256 → Bool := fun i => if i = j₁ then !(K.majOutOf j₁) else if i = j₃ then K.majOutOf j₃ else !(K.majOutOf i)
      exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J (card_insert4_le_10_p8 j₁ j₂ j₃ j') f fun x hx hf => by
        have hf1v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) := by simpa [f] using hf j₁ (by simp [J])
        have hf2v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !(K.majOutOf j₂) := by simpa [f, Ne.symm hj12, hj23] using hf j₂ (by simp [J])
        have hf3v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₃ = K.majOutOf j₃ := by simpa [f, Ne.symm hj13] using hf j₃ (by simp [J])
        have hf'v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') := by simpa [f, hj'1, hj'3] using hf j' (by simp [J])
        have hbad := (hp₁ x hx).2.2 (by have h := (hsp₁' _).mpr ⟨h32_forces_e x hx hf3v hf2v, hcy1_eq ▸ hsp' x hx hf'v⟩; rw [hN1, Bool.not_not] at h; exact h)
        rw [hf1v] at hbad; cases hm0 : K.majOutOf j₁ <;> rw [hm0] at hbad <;> cases hbad
    · have hmy1 := (hi1a_ok hu₁0A rfl hu₂NN (Ne.symm hj12) (fun x hx => (hp₁ x hx).2.2) h2_sib1 (i0_ctrl_p8 hsp₁').2 hy1_1A).1
      exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₃ j₂ hj13 hj12 (Ne.symm hj23)
        (K.coordOf (K.yUOf (K.leafNN (K.gOut j₁)))) (K.i1a_spec hy1_1A).1 (K.majOutOf j₃) (!(K.majOutOf j₂))
        (K.cInOf (K.yUOf (K.leafNN (K.gOut j₁)))) (K.majOutOf j₁) fun x hx hm3 hm2 hxy =>
        (hp₁ x hx).2.2 (by have h := (hsp₁' _).mpr ⟨h32_forces_e x hx hm3 hm2, (K.i1a_ctrl_in hy1_1A _ hxy).trans hmy1⟩; rw [hN1, Bool.not_not] at h; exact h)
  exact ⟨hpart_all, hLO_card, hmem_opp, fun u hu => ⟨(hLe0_spec u hu).2.1, (hLe0_spec u hu).2.2.1⟩, hfib2⟩

/-! ### 2C. Part 2 Headline Theorems: Raw `U_2` `785` Binary / `786` Total (`+2` Past Push #8!) -/

private theorem part2_arith_contra_p9 :
    ∀ R1 K1 K2 U : Fin 17,
      R1.val + K1.val + K2.val + U.val ≤ 16 →
      let amm := R1.val + U.val
      let z4_tl00 := if R1.val = 0 then U.val * (U.val - 1) / 2 else U.val * U.val / 2
      let W := 1 + U.val
      let coll := if R1.val = 0 then 0 else max ((R1.val + 1) * (R1.val + 1) + 2 * W * (R1.val + 1)) (4 * R1.val + 4 * W * R1.val) / 2
      let be0_le0 := 4 * U.val
      let extra_ann := if K2.val = 0 then 0 else 2 * K2.val
      amm + K1.val + z4_tl00 + coll + be0_le0 + extra_ann < 256 := by
  decide

private theorem part2_ge_785 {s : ℕ} (K : P8Ctx s)
    (hall : ∀ u : Fin s, isAndTypeB2Op (K.P.lines u).op = true) :
    785 ≤ s := by
  by_contra hlt
  have hs_le : s ≤ 784 := by omega
  have hnot_lin : ∀ u : Fin s, isLinearB2Op (K.P.lines u).op ≠ true := fun u hlin => by
    have ha := hall u; unfold isAndTypeB2Op at ha; simp [hlin] at ha
  have hAout_eq : K.A_out = K.O := by
    ext u; simp only [P8Ctx.A_out, Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, hall u⟩⟩
  have hLmix0 : K.L_mix = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu => hnot_lin u (Finset.mem_filter.mp hu).2.1
  have hFL0 : K.F_L = ∅ := by unfold P8Ctx.F_L; rw [hLmix0]; simp
  have hI1L0 : K.I_1L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => hnot_lin v (Finset.mem_filter.mp hv).2.2
  have hAMN_0A : K.A_MN_0A = K.A_MN := by
    ext u; simp only [P8Ctx.A_MN_0A, Finset.mem_filter]
    refine ⟨fun h => h.1, fun hu => ⟨hu, ?_⟩⟩
    have hz := (Finset.mem_sdiff.mp (K.c5_pnn.2.1 (Finset.mem_image_of_mem K.zMN hu))).1
    rcases Finset.mem_union.mp hz with h1L | h0
    · rw [hI1L0] at h1L; exact absurd h1L (Finset.notMem_empty _)
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h0).1, (Finset.mem_filter.mp h0).2, hall _⟩
  have hANN_0A : K.A_NN_hi_0A = K.A_NN_hi := by
    ext u; simp only [P8Ctx.A_NN_hi_0A, Finset.mem_filter]
    refine ⟨fun h => h.1, fun hu => ⟨hu, ?_⟩⟩
    have hz := (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (K.ann_hi_spec hu).2.1)).1
    rcases Finset.mem_union.mp hz with h1L | h0
    · rw [hI1L0] at h1L; exact absurd h1L (Finset.notMem_empty _)
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h0).1, (Finset.mem_filter.mp h0).2, hall _⟩
  obtain ⟨hs256, hI_card, hAout_card, _, hI_decomp, _, hc1⟩ := K.c1_slack
  have hAout256 : K.A_out.card = 256 := by rw [hAout_eq, K.hO_card]
  have hsum16 : K.R_1 + K.E_iso.card + K.H.card + K.U.card ≤ 16 := by
    rw [hLmix0, hI1L0] at hc1; rw [hFL0] at hI_decomp; simp only [Finset.card_empty] at hc1 hI_decomp; omega
  -- 1. `A_MM ≤ R_1 + U`:
  obtain ⟨A_MM_U, eMM, hAMMU_sub, hAMM_rem, heMM_mem, heMM_inj, _⟩ := amm_decomp_p9 K
  have hAMM_card : K.A_MM.card ≤ K.R_1 + K.U.card := by
    have hsplit : (K.A_MM \ A_MM_U).card + A_MM_U.card = K.A_MM.card := Finset.card_sdiff_add_card_eq_card hAMMU_sub
    have hUle : A_MM_U.card ≤ K.U.card := Finset.card_le_card_of_injOn eMM (fun u hu => heMM_mem u hu) heMM_inj
    omega
  -- 2. Buckets of `A_MN_0A \ Z_4` and `A_NN_hi_0A \ L_00`:
  obtain ⟨hAMN_split_rem, hBopp_le, hBcoll1_le, hBe0_mem, hBe0_fib2⟩ := p9_amn_0a_decomp K
  obtain ⟨hANN_split_rem, hLO_le, hL1A1A_opp, hLe0_mem, hLe0_fib2⟩ := p9_ann_0a_decomp K
  let A_rem := K.A_MN_0A \ K.Z_4
  let B_coll2 := A_rem.filter fun u =>
    K.leftChild (K.zMN u) ∈ K.S_1A ∧ K.rightChild (K.zMN u) ∈ K.S_1A ∧
    K.coordOf (K.leftChild (K.zMN u)) = K.coordOf (K.rightChild (K.zMN u))
  let isOpp : Fin s → Fin s → Prop := fun u y =>
    y ∈ K.S_1A ∧ K.coordOf y = K.coordOf (K.mMN u) ∧ K.cInOf y = !(K.cInOf (K.mMN u))
  let B_opp := (A_rem \ B_coll2).filter fun u =>
    (isOpp u (K.leftChild (K.zMN u)) ∧ K.rightChild (K.zMN u) ∈ K.U) ∨
    (isOpp u (K.rightChild (K.zMN u)) ∧ K.leftChild (K.zMN u) ∈ K.U)
  let B_coll1 := (A_rem \ (B_coll2 ∪ B_opp)).filter fun u =>
    K.leftChild (K.zMN u) ∉ K.U ∧ K.rightChild (K.zMN u) ∉ K.U
  let B_e0 := A_rem \ (B_coll2 ∪ B_opp ∪ B_coll1)
  let L_rem := K.A_NN_hi_0A \ K.L_00
  let L_O := L_rem.filter fun u => K.leftChild (K.leafNN u) ∈ K.O ∨ K.rightChild (K.leafNN u) ∈ K.O
  let A_noO := L_rem \ L_O
  let L_1A1A := A_noO.filter fun u => K.leftChild (K.leafNN u) ∉ K.U ∧ K.rightChild (K.leafNN u) ∉ K.U
  let L_e0 := A_noO \ L_1A1A
  change A_rem.card ≤ B_coll2.card + B_opp.card + B_coll1.card + B_e0.card at hAMN_split_rem
  change B_opp.card ≤ K.S_opp_coll.card * K.U.card at hBopp_le
  change B_coll1.card ≤ K.S_opp_coll.card at hBcoll1_le
  change ∀ u ∈ B_e0, u ∈ K.A_MN_0A ∧ K.eUOf (K.zMN u) ∈ K.U at hBe0_mem
  change ∀ e ∈ K.U, ∀ ce : Bool, (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = ce).card ≤ 2 at hBe0_fib2
  change L_rem.card ≤ L_O.card + L_1A1A.card + L_e0.card at hANN_split_rem
  change L_O.card ≤ K.H.card at hLO_le
  change ∀ u ∈ L_1A1A, minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u)) ∈ K.P_opp at hL1A1A_opp
  change ∀ u ∈ L_e0, u ∈ K.A_NN_hi_0A ∧ K.eUOf (K.leafNN u) ∈ K.U at hLe0_mem
  change ∀ e ∈ K.U, (L_e0.filter fun u => K.eUOf (K.leafNN u) = e).card ≤ 2 at hLe0_fib2
  -- 3. `B_e0.card + L_e0.card ≤ 4 * K.U.card`:
  have hBe0_Le0 : B_e0.card + L_e0.card ≤ 4 * K.U.card := by
    have hBe0_sum := Finset.card_eq_sum_card_fiberwise (f := fun u => K.eUOf (K.zMN u)) (s := B_e0) (t := K.U)
      (fun u hu => (hBe0_mem u hu).2)
    have hLe0_sum := Finset.card_eq_sum_card_fiberwise (f := fun u => K.eUOf (K.leafNN u)) (s := L_e0) (t := K.U)
      (fun u hu => (hLe0_mem u hu).2)
    rw [hBe0_sum, hLe0_sum, ← Finset.sum_add_distrib]
    calc ∑ e ∈ K.U, ((B_e0.filter fun u => K.eUOf (K.zMN u) = e).card +
          (L_e0.filter fun u => K.eUOf (K.leafNN u) = e).card)
        ≤ ∑ _e ∈ K.U, 4 := Finset.sum_le_sum fun e he => by
          have hL2 := hLe0_fib2 e he
          have hBf := hBe0_fib2 e he false
          have hBt := hBe0_fib2 e he true
          have hBsplit : (B_e0.filter fun u => K.eUOf (K.zMN u) = e).card ≤
              (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = false).card +
              (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = true).card := by
            have hsub : (B_e0.filter fun u => K.eUOf (K.zMN u) = e) ⊆
                (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = false) ∪
                (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = true) := by
              intro u hu; rcases Finset.mem_filter.mp hu with ⟨huB, hue⟩
              cases hc : K.ceUOf (K.zMN u)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huB, hue, hc⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huB, hue, hc⟩)
            exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          by_cases hLem : (L_e0.filter fun u => K.eUOf (K.leafNN u) = e).card = 0
          · omega
          · obtain ⟨uL, huLf⟩ := Finset.card_pos.mp (by omega : 0 < (L_e0.filter fun u => K.eUOf (K.leafNN u) = e).card)
            rcases Finset.mem_filter.mp huLf with ⟨huL_mem, heL⟩
            have hkill_opp : (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = !(K.ceUOf (K.leafNN uL))).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro uM huM; rcases Finset.mem_filter.mp huM with ⟨huM_mem, heM, hceM⟩
              exact p9_ann0a_kills_amn0a_opp_e K (hLe0_mem uL huL_mem).1 (hBe0_mem uM huM_mem).1 heL heM he
                (by rw [hceM]; cases K.ceUOf (K.leafNN uL) <;> decide)
            cases hcL : K.ceUOf (K.leafNN uL) <;> rw [hcL] at hkill_opp <;> simp only [Bool.not_false, Bool.not_true] at hkill_opp <;> omega
      _ = 4 * K.U.card := by simp [mul_comm]
  -- 4. Single `+ K2` from `ann_0a_pair_card_le` over `L_00 ∪ L_1A1A`:
  let kL : Fin s → Fin s × Fin s := fun u => minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u))
  let TL_00 := K.L_00.image kL
  let TL_1A1A := L_1A1A.image kL
  have hdisj_L00_1A1A : Disjoint K.L_00 L_1A1A := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).2 h1
  have hL00_1A1A_card : K.L_00.card + L_1A1A.card ≤ TL_00.card + TL_1A1A.card + K.H.card := by
    have hsub : K.L_00 ∪ L_1A1A ⊆ K.A_NN_hi_0A := Finset.union_subset (Finset.filter_subset _ _)
      (fun u hu => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1).1)
    have hle := (K.ann_0a_pair_card_le (K.L_00 ∪ L_1A1A) ((K.L_00 ∪ L_1A1A).image kL) hsub (fun u hu => Finset.mem_image_of_mem kL hu)).1
    rw [Finset.card_union_of_disjoint hdisj_L00_1A1A, Finset.image_union] at hle
    change K.L_00.card + L_1A1A.card ≤ (TL_00 ∪ TL_1A1A).card + K.H.card at hle
    have hu := Finset.card_union_le TL_00 TL_1A1A
    omega
  -- 5. Universal Mantel on `V = K.U` gives `Z_4 + TL_00`:
  have hMantel_U := p9_mantel_on_vertex_set K K.U
  change 2 * (K.Z_4.card + TL_00.card + _) ≤ K.U.card * K.U.card ∧
      (K.R_1 = 0 → K.Z_4.card + TL_00.card + _ ≤ K.U.card * (K.U.card - 1) / 2) at hMantel_U
  have hZ4_TL00 : K.Z_4.card + TL_00.card ≤ if K.R_1 = 0 then K.U.card * (K.U.card - 1) / 2 else K.U.card * K.U.card / 2 := by
    by_cases hR0 : K.R_1 = 0
    · simp only [hR0, ↓reduceIte]; have := hMantel_U.2 hR0; omega
    · simp only [hR0, ↓reduceIte]; have := hMantel_U.1; omega
  -- 6. Convex-quadratic fiber bound over colliding `S_1A` fibers `D_coll` for `B_coll2 + TL_1A1A + B_coll1 + B_opp`:
  let fib : Fin 513 → Finset (Fin s) := fun a => K.S_1A.filter fun v => K.coordOf v = a
  let D_coll : Finset (Fin 513) := (K.S_1A.image K.coordOf).filter fun a => 2 ≤ (fib a).card
  have hsum_R1 : ∑ a ∈ D_coll, ((fib a).card - 1) = K.R_1 := by
    have hall_sum : ∑ a ∈ K.S_1A.image K.coordOf, ((fib a).card - 1) = K.R_1 := by
      have h1 : ∑ a ∈ K.S_1A.image K.coordOf, (fib a).card = K.S_1A.card :=
        (Finset.card_eq_sum_card_fiberwise (f := K.coordOf) (s := K.S_1A) (t := K.S_1A.image K.coordOf)
          (fun v hv => Finset.mem_image_of_mem K.coordOf hv)).symm
      have hpos : ∀ a ∈ K.S_1A.image K.coordOf, 1 ≤ (fib a).card := fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨v, hvS, rfl⟩
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, rfl⟩⟩
      have h2 : ∑ a ∈ K.S_1A.image K.coordOf, ((fib a).card - 1) + ∑ _a ∈ K.S_1A.image K.coordOf, 1 =
          ∑ a ∈ K.S_1A.image K.coordOf, (fib a).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hpos a ha)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
      unfold P8Ctx.R_1; omega
    rw [← hall_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot => ?_
    have hlt2 : (fib a).card < 2 := by by_contra hge; exact hnot (Finset.mem_filter.mpr ⟨ha, by omega⟩)
    omega
  have hSopp_le_sum : K.S_opp_coll.card ≤ ∑ a ∈ D_coll, (fib a).card := by
    have hsub : K.S_opp_coll ⊆ D_coll.biUnion fib := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, w, hwS, hcw, hpw⟩
      have hne : v ≠ w := fun h => by rw [h] at hpw; cases c : K.cInOf w <;> rw [c] at hpw <;> cases hpw
      have h2 : 2 ≤ (fib (K.coordOf v)).card := by
        have hp : ({v, w} : Finset (Fin s)) ⊆ fib (K.coordOf v) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hvS, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hwS, hcw⟩
        have := Finset.card_le_card hp; rw [Finset.card_pair hne] at this; exact this
      exact Finset.mem_biUnion.mpr ⟨K.coordOf v, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem K.coordOf hvS, h2⟩,
        Finset.mem_filter.mpr ⟨hvS, rfl⟩⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hBcoll2_TL1A1A_le_sum : B_coll2.card + TL_1A1A.card ≤ ∑ a ∈ D_coll, ((fib a).card * (fib a).card / 2) := by
    have hBmem : ∀ u ∈ B_coll2, K.coordOf (K.leftChild (K.zMN u)) ∈ D_coll := fun u hu => by
      rcases Finset.mem_filter.mp hu with ⟨huR, hLS, hRS, hceq⟩
      have hne := (K.i0a_spec (Finset.mem_filter.mp (Finset.mem_sdiff.mp huR).1).2).2.2.1
      have h2 : 2 ≤ (fib (K.coordOf (K.leftChild (K.zMN u)))).card := by
        have hp : ({K.leftChild (K.zMN u), K.rightChild (K.zMN u)} : Finset (Fin s)) ⊆ fib (K.coordOf (K.leftChild (K.zMN u))) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hLS, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hRS, hceq.symm⟩
        have := Finset.card_le_card hp; rw [Finset.card_pair hne] at this; exact this
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem K.coordOf hLS, h2⟩
    have hTLmem : ∀ p ∈ TL_1A1A, K.coordOf p.1 ∈ D_coll := fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
      have hopp := Finset.mem_filter.mp (hL1A1A_opp u hu)
      have h1S := (Finset.mem_product.mp hopp.1).1; have h2S := (Finset.mem_product.mp hopp.1).2
      have hne : (kL u).1 ≠ (kL u).2 := ne_of_lt hopp.2.1
      have h2 : 2 ≤ (fib (K.coordOf (kL u).1)).card := by
        have hp' : ({(kL u).1, (kL u).2} : Finset (Fin s)) ⊆ fib (K.coordOf (kL u).1) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨h1S, rfl⟩
          · exact Finset.mem_filter.mpr ⟨h2S, hopp.2.2.1.symm⟩
        have := Finset.card_le_card hp'; rw [Finset.card_pair hne] at this; exact this
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem K.coordOf h1S, h2⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := fun u : Fin s => K.coordOf (K.leftChild (K.zMN u))) (s := B_coll2) (t := D_coll) hBmem,
      Finset.card_eq_sum_card_fiberwise (f := fun p : Fin s × Fin s => K.coordOf p.1) (s := TL_1A1A) (t := D_coll) hTLmem,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hM := (p9_mantel_on_vertex_set K (fib a)).1
    have hBa_sub : (B_coll2.filter fun u => K.coordOf (K.leftChild (K.zMN u)) = a) ⊆
        K.A_MN_0A.filter fun u => K.leftChild (K.zMN u) ∈ fib a ∧ K.rightChild (K.zMN u) ∈ fib a := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huB, hca⟩
      rcases Finset.mem_filter.mp huB with ⟨huR, hLS, hRS, hceq⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huR).1,
        Finset.mem_filter.mpr ⟨hLS, hca⟩, Finset.mem_filter.mpr ⟨hRS, hceq.symm.trans hca⟩⟩
    have hTLa_sub : (TL_1A1A.filter fun p => K.coordOf p.1 = a) ⊆
        (K.A_NN_hi_0A.filter fun u => K.leftChild (K.leafNN u) ∈ fib a ∧ K.rightChild (K.leafNN u) ∈ fib a).image kL := by
      intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpTL, hca⟩
      rcases Finset.mem_image.mp hpTL with ⟨u, huL, rfl⟩
      have hopp := Finset.mem_filter.mp (hL1A1A_opp u huL)
      have h1S := (Finset.mem_product.mp hopp.1).1; have h2S := (Finset.mem_product.mp hopp.1).2
      have h1f : (kL u).1 ∈ fib a := Finset.mem_filter.mpr ⟨h1S, hca⟩
      have h2f : (kL u).2 ∈ fib a := Finset.mem_filter.mpr ⟨h2S, hopp.2.2.1.symm.trans hca⟩
      have hLRf : K.leftChild (K.leafNN u) ∈ fib a ∧ K.rightChild (K.leafNN u) ∈ fib a := by
        dsimp only [kL, minMaxPairP8] at h1f h2f; split_ifs at h1f h2f <;> exact ⟨‹_›, ‹_›⟩
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp huL).1).1).1, hLRf⟩, rfl⟩
    have h1 := Finset.card_le_card hBa_sub
    have h2 := Finset.card_le_card hTLa_sub
    change 2 * ((K.A_MN_0A.filter fun u => K.leftChild (K.zMN u) ∈ fib a ∧ K.rightChild (K.zMN u) ∈ fib a).card +
      ((K.A_NN_hi_0A.filter fun u => K.leftChild (K.leafNN u) ∈ fib a ∧ K.rightChild (K.leafNN u) ∈ fib a).image kL).card + _) ≤
      (fib a).card * (fib a).card at hM
    omega
  have hcoll_bound : B_coll2.card + TL_1A1A.card + B_coll1.card + B_opp.card ≤
      if K.R_1 = 0 then 0 else
        max ((K.R_1 + 1) * (K.R_1 + 1) + 2 * (1 + K.U.card) * (K.R_1 + 1))
            (4 * K.R_1 + 4 * (1 + K.U.card) * K.R_1) / 2 := by
    have hconv := p9_fiber_convex_bound D_coll (fun a => (fib a).card) K.R_1 (1 + K.U.card)
      (fun a ha => (Finset.mem_filter.mp ha).2) hsum_R1
    have hlin : B_coll1.card + B_opp.card ≤ (1 + K.U.card) * ∑ a ∈ D_coll, (fib a).card := by
      have h1 : B_coll1.card + B_opp.card ≤ (1 + K.U.card) * K.S_opp_coll.card := by
        have := Nat.add_mul 1 K.U.card K.S_opp_coll.card; rw [one_mul, mul_comm K.U.card] at this; omega
      exact le_trans h1 (Nat.mul_le_mul_left _ hSopp_le_sum)
    split_ifs at hconv ⊢ <;> omega
  -- 7. Combine everything and trigger `part2_arith_contra_p9`!
  have hAMN_split : K.A_MN.card = A_rem.card + K.Z_4.card := by
    rw [← hAMN_0A]; exact (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).symm
  have hANN_split : K.A_NN.card = K.E_iso.card + L_rem.card + K.L_00.card := by
    have hEsub : K.E_iso ⊆ K.A_NN := Finset.filter_subset _ _
    have h1 : K.A_NN_hi.card + K.E_iso.card = K.A_NN.card := Finset.card_sdiff_add_card_eq_card hEsub
    have h2 : L_rem.card + K.L_00.card = K.A_NN_hi.card := by
      rw [← hANN_0A]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  have hlt256 := part2_arith_contra_p9
    ⟨K.R_1, by omega⟩ ⟨K.E_iso.card, by omega⟩ ⟨K.H.card, by omega⟩ ⟨K.U.card, by omega⟩ hsum16
  dsimp only at hlt256
  by_cases hH0 : K.H.card = 0
  · have hH_em : K.H = ∅ := Finset.card_eq_zero.mp hH0
    have hhi0 : K.A_NN_hi = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
      have := (K.ann_hi_spec hu).1; rw [hH_em] at this; exact Finset.notMem_empty _ this
    have hL00_0 : K.L_00.card = 0 := by
      have hsub : K.L_00 ⊆ K.A_NN_hi_0A := Finset.filter_subset _ _
      rw [hANN_0A, hhi0] at hsub; rw [Finset.subset_empty.mp hsub]; simp
    have hLrem0 : L_rem.card = 0 := by
      have hsub : L_rem ⊆ K.A_NN_hi_0A := Finset.sdiff_subset
      rw [hANN_0A, hhi0] at hsub; rw [Finset.subset_empty.mp hsub]; simp
    have hTL1_0 : TL_1A1A.card = 0 := by
      have hsub : L_1A1A ⊆ L_rem := fun u hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
      have hL10 : L_1A1A.card = 0 := by have := Finset.card_le_card hsub; omega
      have hL1e : L_1A1A = ∅ := Finset.card_eq_zero.mp hL10
      dsimp only [TL_1A1A]; rw [hL1e]; simp
    simp only [hH0, ↓reduceIte] at hlt256
    omega
  · simp only [hH0, ↓reduceIte] at hlt256
    omega

private theorem b2_exact_allAnd_simplified_ge_785_p9 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hO_card : (Finset.univ.image gOut).card = 256)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (hall : ∀ u : Fin s, isAndTypeB2Op (P.lines u).op = true)
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j)) :
    785 ≤ s :=
  part2_ge_785 ⟨Cmat, hCmat, P, neg, gOut, Finset.univ.image gOut, rfl, hO_card, hnorm, hno0, htrace_out⟩ hall

/-- **ALL-AND-TYPE SYMBOLIC `B_2` BREAKTHROUGH (`785 ≤ g`, `+2` Gates Past Push #8's `783`!):**
Every all-AND-type `B2Program 513 g` with symbolic outputs solving Bitcoin's exact 256-bit
`secp256k1` ECDLP has **at least `785` gates**! -/
theorem secp256k1_exact_b2_sym_allAnd_size_ge_785 {g : ℕ} (P : B2Program 513 g)
    (outs : Fin 256 → B2SymWire 513 g) (hP : SolvesSecpExactB2Sym P outs)
    (hall : ∀ u : Fin g, isAndTypeB2Op (P.lines u).op = true) :
    785 ≤ g := by
  obtain ⟨Cmat, hCmat, s, e, Q, neg, gOut, hsz_eq, hO_card, _, hnorm, hno0, htrace_out, _, hallQ⟩ :=
    b2_sym_simplify_p8 P outs hP
  have h785 := b2_exact_allAnd_simplified_ge_785_p9 Cmat hCmat Q neg gOut hO_card hnorm hno0 (hallQ hall) htrace_out
  omega

/-- **ZERO-LINEAR `B_2` BREAKTHROUGH (`785 ≤ C.size`, `+2` Gates Past Push #8's `783`!):**
Every `B2Circuit 513 256` with `C.linearGateCount = 0` solving Bitcoin's exact 256-bit
`secp256k1` ECDLP has **at least `785` gates**! -/
theorem secp256k1_exact_b2_noLinear_size_ge_785 (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) (hlin0 : C.linearGateCount = 0) :
    785 ≤ C.size := by
  let S := b2SimplifyProgram (idSymInMap 513) C.program
  have hS_le : S.size ≤ C.size := by
    have h := b2SimplifyProgramOv_size_add_eliminated (idSymInMap 513) (fun _ => none) C.program
    change S.size + S.eliminated.card = C.size at h; omega
  have hS_norm := b2SimplifyProgramOv_normalized (idSymInMap 513) (fun _ => none) C.program
  have hS_lin0 : S.program.linearGateCount = 0 := by
    have h := b2SimplifyProgramOv_linear_add_eliminated (idSymInMap 513) (fun _ => none) C.program
    change S.program.linearGateCount + (C.program.linearGates ∩ S.eliminated).card = C.linearGateCount at h
    omega
  have hS_allAnd : ∀ u : Fin S.size, isAndTypeB2Op (S.program.lines u).op = true := by
    intro u
    rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hS_norm u).2 with hlin | hand
    · exfalso
      have hpos : 0 < S.program.linearGateCount :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlin⟩⟩
      omega
    · exact hand
  have hS_sym : SolvesSecpExactB2Sym S.program (fun j => S.env (C.outputs j)) := fun x => by
    have hx := hC x; unfold solvesSecpAtB2 at hx
    have hfun : (fun j => (S.env (C.outputs j)).eval S.program (encodeSecpPoint (x • Secp256k1.gen))) =
        C.eval (encodeSecpPoint (x • Secp256k1.gen)) := by
      funext j
      have hs := b2SimplifyProgramOv_sound (idSymInMap 513) (fun _ => none) C.program
        (encodeSecpPoint (x • Secp256k1.gen)) (fun _ _ h => by cases h) (C.outputs j)
      have hin : (fun i => (idSymInMap 513 i).eval .empty (encodeSecpPoint (x • Secp256k1.gen))) =
          encodeSecpPoint (x • Secp256k1.gen) := by funext i; simp [idSymInMap, B2SymWire.eval]
      rw [hin] at hs; exact hs
    rw [hfun]; exact hx
  exact le_trans (secp256k1_exact_b2_sym_allAnd_size_ge_785 S.program _ hS_sym hS_allAnd) hS_le

/-- **RAW `U_2` BINARY-GATE BREAKTHROUGH (`785 ≤ binaryGateCount C`, `+2` Gates Past Push #8's `783`!):**
Every unrestricted `Cslib` De Morgan `BoolCircuit 513 256` solving Bitcoin's concrete 256-bit
`secp256k1` ECDLP has **at least `785` binary (`AND`/`OR`) gates alone**! -/
theorem secp256k1_exact_u2_binaryGateCount_ge_785 (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    785 ≤ binaryGateCount C := by
  let acc := boolProgramToB2Acc C.program
  have hsym : SolvesSecpExactB2Sym acc.program (fun j => acc.env (C.outputs j)) := fun x => by
    have hx := hC x; unfold solvesSecpAt at hx
    have hfun : (fun j => (acc.env (C.outputs j)).eval acc.program (encodeSecpPoint (x • Secp256k1.gen))) =
        evalBool C (encodeSecpPoint (x • Secp256k1.gen)) := by
      funext j; exact boolProgramToB2Acc_sound C.program (encodeSecpPoint (x • Secp256k1.gen)) (C.outputs j)
    rw [hfun]; exact hx
  exact le_trans
    (secp256k1_exact_b2_sym_allAnd_size_ge_785 acc.program _ hsym (boolProgramToB2Acc_allAndType C.program))
    (boolProgramToB2Acc_size_le C.program)

/-- **UNRESTRICTED RAW `U_2` TOTAL-SIZE BREAKTHROUGH (`786 ≤ C.size`, `+2` Gates Past Push #8's `784`!):**
Stacks `785 ≤ binaryGateCount C` with `1 ≤ notGateCount C` via
`binaryGateCount_add_notGateCount_le_size`! -/
theorem secp256k1_exact_u2_size_ge_786 (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    786 ≤ C.size := by
  have hbin := secp256k1_exact_u2_binaryGateCount_ge_785 C hC
  have hnot := secp256k1_exact_u2_notGateCount_ge_1 C hC
  have hsum := binaryGateCount_add_notGateCount_le_size C
  omega

/-! ## Part 3: Exact 256-Bit `secp256k1` ECDLP Full-`B_2` Breakthrough (`518`, `+2` Past Push #8's `516`) & `TC0FunnelFloor` Upgrade v2 -/

/-! ### 3A. Exact Full-`B_2` Bucket Decompositions (`I_0L`, `L_pure_bad`, `A_MN_1L`, `A_NN_hi_1L`, `F_L`) -/

private def y1L_p9 {s : ℕ} (K : P8Ctx s) (z : Fin s) : Fin s :=
  match (K.P.lines z).left, (K.P.lines z).right with
  | .input _, .gate y => y
  | .gate y, .input _ => y
  | _, _ => z

private theorem y1L_p9_spec {s : ℕ} (K : P8Ctx s) {z : Fin s} (hz : z ∈ K.I_1L) :
    ∃ (b : Fin 513) (c0 : Bool), 1 ≤ b.val ∧ (y1L_p9 K z).val < z.val ∧
      ∀ xb : Fin 513 → Bool,
        K.P.trace xb (.gate z) = xor c0 (xor (K.P.trace xb (.gate (y1L_p9 K z))) (xb b)) := by
  obtain ⟨b, y, c0, hb1, hlt, hlr, hev⟩ := K.i1l_spec hz
  have hy : y1L_p9 K z = y := by rcases hlr with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [y1L_p9, p, q]
  rw [hy]; exact ⟨b, c0, hb1, hlt, hev⟩

private def P_spec_p9 {s : ℕ} (K : P8Ctx s) : Finset (Fin s) :=
  K.H ∪ (K.E_iso.biUnion fun u => {K.leftChild u, K.rightChild u})

private theorem P_spec_p9_card_le {s : ℕ} (K : P8Ctx s) :
    (P_spec_p9 K).card ≤ 2 * K.E_iso.card + K.H.card := by
  have h1 := Finset.card_union_le K.H (K.E_iso.biUnion fun u => {K.leftChild u, K.rightChild u})
  have h2 : (K.E_iso.biUnion fun u => {K.leftChild u, K.rightChild u}).card ≤ 2 * K.E_iso.card := by
    calc (K.E_iso.biUnion fun u => {K.leftChild u, K.rightChild u}).card
        ≤ ∑ u ∈ K.E_iso, ({K.leftChild u, K.rightChild u} : Finset (Fin s)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ K.E_iso, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = 2 * K.E_iso.card := by simp [mul_comm]
  dsimp only [P_spec_p9]; omega

private theorem P_spec_p9_subset_PNN {s : ℕ} (K : P8Ctx s) :
    P_spec_p9 K ⊆ K.P_NN := fun y hy => by
  rcases Finset.mem_union.mp hy with hH | hE
  · exact (Finset.mem_filter.mp hH).1
  · rcases Finset.mem_biUnion.mp hE with ⟨u, hu, hyu⟩
    exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_filter.mp hu).1, hyu⟩

/-- **Disjoint `I_0L` Conservation:** Since `Z_MN`, `P_NN`, and `F_L` are pairwise disjoint subsets
of `I`, their `I_0L` intersections sum to at most `K.I_0L.card` (saving `4 * I_0L` in `full_entropy_cut`). -/
private theorem p9_disjoint_i0l {s : ℕ} (K : P8Ctx s) :
    (K.A_MN.filter fun u => K.zMN u ∈ K.I_0L).card +
    (K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_0L).card +
    (K.F_L.filter fun v => v ∈ K.I_0L).card ≤ K.I_0L.card := by
  let A0 := K.A_MN.filter fun u => K.zMN u ∈ K.I_0L
  let H0 := K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_0L
  let F0 := K.F_L.filter fun v => v ∈ K.I_0L
  let S1 := A0.image K.zMN
  let S2 := H0.image K.leafNN
  have hS1_eq : S1.card = A0.card := Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq =>
    K.zMN_inj (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 heq
  have hS2_eq : S2.card = H0.card := Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq =>
    K.ann_hi_leaf_inj (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 heq
  have hS1_Z : S1 ⊆ K.Z_MN := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact Finset.mem_image_of_mem K.zMN (Finset.mem_filter.mp hu).1
  have hS2_P : S2 ⊆ K.P_NN := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact (K.ann_hi_spec (Finset.mem_filter.mp hu).1).2.1
  have hF0_F : F0 ⊆ K.F_L := Finset.filter_subset _ _
  have hd12 : Disjoint S1 S2 := Disjoint.mono hS1_Z hS2_P K.c5_pnn.2.2.2.1
  have hd13 : Disjoint S1 F0 := Finset.disjoint_left.mpr fun v hv1 hv3 =>
    (Finset.mem_sdiff.mp (K.c5_pnn.2.1 (hS1_Z hv1))).2 (hF0_F hv3)
  have hd23 : Disjoint S2 F0 := Finset.disjoint_left.mpr fun v hv2 hv3 =>
    (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (hS2_P hv2))).2 (hF0_F hv3)
  have hsub : S1 ∪ S2 ∪ F0 ⊆ K.I_0L := fun v hv => by
    rcases Finset.mem_union.mp hv with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2
      · rcases Finset.mem_image.mp h2 with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2
    · exact (Finset.mem_filter.mp h3).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12, hS1_eq, hS2_eq] at hcard
  exact hcard

private theorem p9_i2a_or_i1a_ctrl {s : ℕ} (K : P8Ctx s) {y : Fin s} (hy : y ∈ K.I_2A ∪ K.I_1A) :
    ∃ (a : Fin 513) (ca vy : Bool), 1 ≤ a.val ∧
      ∀ xb : Fin 513 → Bool, xb a = ca → K.P.trace xb (.gate y) = vy := by
  rcases Finset.mem_union.mp hy with h2A | h1A
  · obtain ⟨a, _, ca, _, maj, ha1, _, _, _, _, _, hca, _⟩ := K.i2a_spec h2A
    exact ⟨a, ca, maj, ha1, hca⟩
  · exact ⟨K.coordOf y, K.cInOf y, K.majOf y, (K.i1a_spec h1A).1, K.i1a_ctrl_in h1A⟩

/-- Exact decomposition of `K.L_pure_bad` into `L_pb_11` (`≤ K.R_1`) and `L_pb_U` (per-`e` fiber `≤ 2`
with the opposite-polarity `I_1A` pair rule!). -/
private theorem p9_lpb_decomp {s : ℕ} (K : P8Ctx s) :
    let L_pb_11 := K.L_pure_bad.filter fun u => K.leftChild u ∈ K.S_1A ∧ K.rightChild u ∈ K.S_1A
    let L_pb_U := K.L_pure_bad \ L_pb_11
    K.L_pure_bad.card = L_pb_11.card + L_pb_U.card ∧
    L_pb_11.card ≤ K.R_1 ∧
    (∀ u ∈ L_pb_U, K.eUOf u ∈ K.U ∧ K.yUOf u ∈ K.I_2A ∪ K.I_1A ∧
      ∃ (j : Fin 256) (c : Bool), u = K.gOut j ∧
        ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            xor c (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.eUOf u)))
                       (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.yUOf u))))) ∧
    (∀ u₁ ∈ L_pb_U, ∀ u₂ ∈ L_pb_U, u₁ ≠ u₂ → K.eUOf u₁ = K.eUOf u₂ →
      K.yUOf u₁ ∈ K.I_1A ∧ K.yUOf u₂ ∈ K.I_1A ∧
      K.coordOf (K.yUOf u₁) = K.coordOf (K.yUOf u₂) ∧
      K.cInOf (K.yUOf u₁) = !(K.cInOf (K.yUOf u₂))) ∧
    (∀ e ∈ K.U, (L_pb_U.filter fun u => K.eUOf u = e).card ≤ 2) := by
  intro L_pb_11 L_pb_U
  have hsplit : K.L_pure_bad.card = L_pb_11.card + L_pb_U.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u => K.leftChild u ∈ K.S_1A ∧ K.rightChild u ∈ K.S_1A) K.L_pure_bad)
    change L_pb_U.card + L_pb_11.card = K.L_pure_bad.card at h1
    omega
  have hclassify : ∀ u ∈ K.L_pure_bad,
      (K.leftChild u ∈ K.S_1A ∧ K.rightChild u ∈ K.S_1A ∧
        K.coordOf (K.leftChild u) = K.coordOf (K.rightChild u) ∧
        K.cInOf (K.leftChild u) = !(K.cInOf (K.rightChild u))) ∨
      (K.eUOf u ∈ K.U ∧ K.yUOf u ∈ K.I_2A ∪ K.I_1A) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huLp, hchA⟩
    obtain ⟨j, c0, rfl, _, _, _, hltL, hltR, hev⟩ := K.lpure_spec huLp
    have hpair : ∀ (yA yB : Fin s),
        (yA = K.leftChild (K.gOut j) ∧ yB = K.rightChild (K.gOut j) ∨
         yA = K.rightChild (K.gOut j) ∧ yB = K.leftChild (K.gOut j)) →
        yA ∈ K.I_2A ∪ K.I_1A →
        (yA ∈ K.S_1A ∧ yB ∈ K.S_1A ∧ K.coordOf yA = K.coordOf yB ∧ K.cInOf yA = !(K.cInOf yB)) ∨
        yB ∈ K.U := by
      intro yA yB hyAB hyA
      have hevAB : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            xor c0 (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yA))
                        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yB))) := fun x hx => by
        rcases hyAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hev x hx
        · rw [hev x hx]; generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild (K.gOut j))) = a
          generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild (K.gOut j))) = b
          cases c0 <;> cases a <;> cases b <;> rfl
      have hyB_lt : yB.val < (K.gOut j).val := by rcases hyAB with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      obtain ⟨a, ca, vyA, ha1, hfA⟩ := p9_i2a_or_i1a_ctrl K hyA
      rcases K.gate_partition yB with hBO | hB2L | hBFL | hB2A | hBZP | hB1A | hBU
      · exfalso; rw [K.hO_eq] at hBO; rcases Finset.mem_image.mp hBO with ⟨j', _, hBeq⟩
        have hjj' : j ≠ j' := fun h => by rw [h, hBeq] at hyB_lt; exact lt_irrefl _ hyB_lt
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 false ca
          (xor c0 (xor vyA (xor (K.neg j') false))) fun x hx hj' hxa => by
            have htr' := K.htrace_out x hx j'; rw [hBeq, hj'] at htr'
            rw [hevAB x hx, hfA _ hxa, htr']
      · exfalso; obtain ⟨b, c, cb, hb1, hc1, _, _, _, hB_ev⟩ := K.i2l_spec hB2L
        let T : Finset (Fin 513) := {a, b, c}
        have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
        have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
        let f : Fin 513 → Bool := fun d => if d = a then ca else false
        exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f
          (xor c0 (xor vyA (xor cb (xor (f b) (f c))))) fun x hx hm => by
            rw [hevAB x hx, hfA _ (by simpa [f] using hm a (by simp [T])), hB_ev, hm b (by simp [T]), hm c (by simp [T])]
      · exfalso; obtain ⟨j', d, cd, hu'L, _, hd1, _, hB_ev⟩ := K.fl_spec hBFL
        have hjj' : j ≠ j' := fun h => by
          have hc0 := (Finset.mem_filter.mp huLp).2.2; have hcne := (Finset.mem_filter.mp hu'L).2.2
          rw [← h] at hcne; exact hcne hc0
        by_cases had : a = d
        · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 false ca
            (xor c0 (xor vyA (xor cd (xor false ca)))) fun x hx hj' hxa => by
              have hv := hB_ev x hx; rw [hj', ← had, hxa] at hv
              have hyB : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yB) = xor cd (xor false ca) := by
                have hs := xor_solve_p8 hv; rw [hs]; cases cd <;> cases ca <;> decide
              rw [hevAB x hx, hfA _ hxa, hyB]
        · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a d ha1 hd1 had false ca false
            (xor c0 (xor vyA (xor cd (xor false false)))) fun x hx hj' hxa hxd => by
              have hv := hB_ev x hx; rw [hj', hxd] at hv
              have hyB : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yB) = xor cd (xor false false) := by
                have hs := xor_solve_p8 hv; rw [hs]; cases cd <;> decide
              rw [hevAB x hx, hfA _ hxa, hyB]
      · exfalso; obtain ⟨b, c, cb, cc, majB, hb1, hc1, hbc, _, _, _, hcb, hcc⟩ := K.i2a_spec hB2A
        by_cases hab : a = b
        · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j a c ha1 hc1 (by rw [hab]; exact hbc) ca cc (xor c0 (xor vyA majB))
            fun x hx hxa hxc => by rw [hevAB x hx, hfA _ hxa, hcc _ hxc]
        · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j a b ha1 hb1 hab ca cb (xor c0 (xor vyA majB))
            fun x hx hxa hxb => by rw [hevAB x hx, hfA _ hxa, hcb _ hxb]
      · exfalso; obtain ⟨_, j', cy', maj', hu'A, rfl, _, hsp'⟩ := K.pzr_ctrl hBZP
        have hjj' : j ≠ j' := fun h => by
          have ha := (Finset.mem_filter.mp hu'A).2; have hl := (Finset.mem_filter.mp huLp).2.1
          rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 (!maj') ca (xor c0 (xor vyA (!cy')))
          fun x hx hj' hxa => by rw [hevAB x hx, hfA _ hxa, (hsp' x hx).2 hj']
      · left
        have hA1A : yA ∈ K.I_1A := by
          rcases Finset.mem_union.mp hyA with hA2A | hA1A
          · exfalso; obtain ⟨b, c, cb, cc, majA, hb1, hc1, hbc, _, _, _, hcb, hcc⟩ := K.i2a_spec hA2A
            by_cases hbb : b = K.coordOf yB
            · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j c (K.coordOf yB) hc1 (K.i1a_spec hB1A).1
                (by rw [← hbb]; exact Ne.symm hbc) cc (K.cInOf yB) (xor c0 (xor majA (K.majOf yB)))
                fun x hx hxc hxb => by rw [hevAB x hx, hcc _ hxc, K.i1a_ctrl_in hB1A _ hxb]
            · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b (K.coordOf yB) hb1 (K.i1a_spec hB1A).1
                hbb cb (K.cInOf yB) (xor c0 (xor majA (K.majOf yB)))
                fun x hx hxb hxB => by rw [hevAB x hx, hcb _ hxb, K.i1a_ctrl_in hB1A _ hxB]
          · exact hA1A
        have hceq : K.coordOf yA = K.coordOf yB := by
          by_contra hne
          exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf yA) (K.coordOf yB)
            (K.i1a_spec hA1A).1 (K.i1a_spec hB1A).1 hne (K.cInOf yA) (K.cInOf yB) (xor c0 (xor (K.majOf yA) (K.majOf yB)))
            fun x hx h1 h2 => by rw [hevAB x hx, K.i1a_ctrl_in hA1A _ h1, K.i1a_ctrl_in hB1A _ h2]
        have hpeq : K.cInOf yA = !(K.cInOf yB) := by
          apply bool_eq_not_of_ne_p8; intro heq
          exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf yA) (K.i1a_spec hA1A).1 (K.cInOf yA)
            (xor c0 (xor (K.majOf yA) (K.majOf yB))) fun x hx h1 => by
              rw [hevAB x hx, K.i1a_ctrl_in hA1A _ h1, K.i1a_ctrl_in hB1A _ (by rw [← hceq, ← heq]; exact h1)]
        have hnotMM : ∀ (y₁ y₂ : Fin s), y₁ ∈ K.I_1A → y₂ ∈ K.I_1A →
            (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
              xor c0 (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y₁)) (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y₂)))) →
            y₁ ∉ K.R_MM := fun y₁ y₂ _ hy₂ hev12 hR => by
          obtain ⟨_, _, jM, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl (Finset.mem_union_right _ hR)
          have hjjM : j ≠ jM := fun h => by
            have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp huM).1).2; have hl := (Finset.mem_filter.mp huLp).2.1
            rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j jM hjjM (K.coordOf y₂) (K.i1a_spec hy₂).1 (!majM) (K.cInOf y₂)
            (xor c0 (xor (K.majOf y₁) (K.majOf y₂))) fun x hx hmM hx2 => by
              rw [hev12 x hx, (hM x hx).1 hmM, K.i1a_ctrl_in hy₂ _ hx2]
        have hAS : yA ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hA1A, hnotMM yA yB hA1A hB1A hevAB⟩
        have hBS : yB ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hB1A, hnotMM yB yA hB1A hA1A fun x hx => by
          rw [hevAB x hx]; generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yA) = a1
          generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yB) = a2
          cases c0 <;> cases a1 <;> cases a2 <;> rfl⟩
        exact ⟨hAS, hBS, hceq, hpeq⟩
      · exact Or.inr hBU
    rcases hchA with hLA | hRA
    · rcases hpair (K.leftChild (K.gOut j)) (K.rightChild (K.gOut j)) (Or.inl ⟨rfl, rfl⟩) hLA with h11 | hRU
      · exact Or.inl h11
      · right
        have hLnU : K.leftChild (K.gOut j) ∉ K.U := fun hU => by
          have hN := (Finset.mem_sdiff.mp hU).1
          rcases Finset.mem_union.mp hLA with h2A | h1A
          · have c2 := (Finset.mem_filter.mp h2A).2.1
            rcases Finset.mem_union.mp hN with h1L | h0
            · have c1 := (Finset.mem_filter.mp h1L).2.1; omega
            · have c0' := (Finset.mem_filter.mp h0).2; omega
          · have ha := (Finset.mem_filter.mp h1A).2.2; have c1 := (Finset.mem_filter.mp h1A).2.1
            rcases Finset.mem_union.mp hN with h1L | h0
            · unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
            · have c0' := (Finset.mem_filter.mp h0).2; omega
        exact ⟨by simp [P8Ctx.eUOf, hLnU, hRU], by simp only [P8Ctx.yUOf, hLnU, ↓reduceIte]; exact hLA⟩
    · rcases hpair (K.rightChild (K.gOut j)) (K.leftChild (K.gOut j)) (Or.inr ⟨rfl, rfl⟩) hRA with h11 | hLU
      · exact Or.inl ⟨h11.2.1, h11.1, h11.2.2.1.symm, by rw [h11.2.2.2, Bool.not_not]⟩
      · exact Or.inr ⟨by simp [P8Ctx.eUOf, hLU], by simp only [P8Ctx.yUOf, hLU, ↓reduceIte]; exact hRA⟩
  have h11_le : L_pb_11.card ≤ K.R_1 := by
    let rT : Fin s → Fin s := fun u => if K.cInOf (K.leftChild u) = true then K.leftChild u else K.rightChild u
    let rF : Fin s → Fin s := fun u => if K.cInOf (K.leftChild u) = true then K.rightChild u else K.leftChild u
    have hr_spec : ∀ u ∈ L_pb_11, rT u ∈ K.S_1A ∧ rF u ∈ K.S_1A ∧ K.cInOf (rT u) = true ∧ K.cInOf (rF u) = false ∧
        K.coordOf (rT u) = K.coordOf (rF u) := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huB, hLS, hRS⟩
      rcases hclassify u huB with ⟨_, _, hceq, hpeq⟩ | ⟨heU, _⟩
      · dsimp only [rT, rF]; split_ifs with hL
        · have hR : K.cInOf (K.rightChild u) = false := by simpa [hL] using (congrArg Bool.not hpeq).symm
          exact ⟨hLS, hRS, hL, hR, hceq⟩
        · have hLf : K.cInOf (K.leftChild u) = false := Bool.eq_false_iff.mpr hL
          have hRt : K.cInOf (K.rightChild u) = true := by simpa [hLf] using (congrArg Bool.not hpeq).symm
          exact ⟨hRS, hLS, hRt, hLf, hceq.symm⟩
      · exfalso
        have hnotU : ∀ v ∈ K.S_1A, v ∉ K.U := fun v hv hU => by
          have h1A := (Finset.mem_sdiff.mp hv).1; have ha := (Finset.mem_filter.mp h1A).2.2; have c1 := (Finset.mem_filter.mp h1A).2.1
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hU).1 with h1L | h0
          · unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have c0' := (Finset.mem_filter.mp h0).2; omega
        dsimp only [P8Ctx.eUOf] at heU; split_ifs at heU with hLU
        · exact hnotU _ hLS hLU
        · exact hnotU _ hRS heU
    have hrT_inj : Set.InjOn rT L_pb_11 := by
      intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
      obtain ⟨j₁, c₁, rfl, _, _, _, _, _, hev₁⟩ := K.lpure_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1
      obtain ⟨j₂, c₂, rfl, _, _, _, _, _, hev₂⟩ := K.lpure_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1
      have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
      have h1 := hr_spec (K.gOut j₁) hu₁; have h2 := hr_spec (K.gOut j₂) hu₂
      have hev_rf : ∀ (u : Fin s) (j : Fin 256) (c : Bool), u = K.gOut j →
          (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            xor c (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild u))) (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild u))))) →
          ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            xor c (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (rT u))) (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (rF u)))) := by
        intro u j c rfl hev x hx; dsimp only [rT, rF]; split_ifs
        · exact hev x hx
        · rw [hev x hx]; generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild (K.gOut j))) = a1
          generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild (K.gOut j))) = a2
          cases c <;> cases a1 <;> cases a2 <;> rfl
      have h1' := hev_rf (K.gOut j₁) j₁ c₁ rfl hev₁; have h2' := hev_rf (K.gOut j₂) j₂ c₂ rfl hev₂
      have hc12 : K.coordOf (rF (K.gOut j₁)) = K.coordOf (rF (K.gOut j₂)) :=
        h1.2.2.2.2.symm.trans ((congrArg K.coordOf heq).trans h2.2.2.2.2)
      have ha1 : 1 ≤ (K.coordOf (rF (K.gOut j₁))).val := (K.i1a_spec (Finset.mem_sdiff.mp h1.2.1).1).1
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ hjne (K.coordOf (rF (K.gOut j₁))) ha1 false false
        (xor c₁ (xor (K.majOf (rF (K.gOut j₁))) (xor c₂ (K.majOf (rF (K.gOut j₂)))))) fun x hx hj2 hxa => by
          have hv1 := h1' x hx; have hv2 := h2' x hx; rw [hj2, ← heq] at hv2
          have hrf1 := K.i1a_ctrl_in (Finset.mem_sdiff.mp h1.2.1).1 _ (by rw [h1.2.2.2.1]; exact hxa)
          have hrf2 := K.i1a_ctrl_in (Finset.mem_sdiff.mp h2.2.1).1 _ (by rw [← hc12, h2.2.2.2.1]; exact hxa)
          rw [hrf1] at hv1; rw [hrf2] at hv2
          have hrt := xor_solve_p8 hv2; rw [hv1, hrt]
          generalize K.majOf (rF (K.gOut j₁)) = m1; generalize K.majOf (rF (K.gOut j₂)) = m2
          cases c₁ <;> cases c₂ <;> cases m1 <;> cases m2 <;> decide
    let T_img : Finset (Fin s) := L_pb_11.image rT
    have hT_sub : T_img ⊆ K.S_1A := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩; exact (hr_spec u hu).1
    have hImg_eq : (K.S_1A \ T_img).image K.coordOf = K.S_1A.image K.coordOf := by
      ext a; simp only [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, (Finset.mem_sdiff.mp hv).1, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        by_cases hvT : v ∈ T_img
        · rcases Finset.mem_image.mp hvT with ⟨u, hu, rfl⟩
          have hrF_nT : rF u ∉ T_img := fun h => by
            rcases Finset.mem_image.mp h with ⟨u', hu', he⟩
            have h1 := (hr_spec u hu).2.2.2.1; have h2 := (hr_spec u' hu').2.2.1
            rw [← he] at h1; rw [h2] at h1; cases h1
          exact ⟨rF u, Finset.mem_sdiff.mpr ⟨(hr_spec u hu).2.1, hrF_nT⟩, (hr_spec u hu).2.2.2.2.symm⟩
        · exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvT⟩, rfl⟩
    have hcard_T : T_img.card = L_pb_11.card := Finset.card_image_of_injOn hrT_inj
    have hle1 : (K.S_1A.image K.coordOf).card ≤ (K.S_1A \ T_img).card := by rw [← hImg_eq]; exact Finset.card_image_le
    have hle2 : (K.S_1A \ T_img).card + T_img.card = K.S_1A.card := Finset.card_sdiff_add_card_eq_card hT_sub
    unfold P8Ctx.R_1; omega
  have hU_spec : ∀ u ∈ L_pb_U, K.eUOf u ∈ K.U ∧ K.yUOf u ∈ K.I_2A ∪ K.I_1A ∧
      ∃ (j : Fin 256) (c : Bool), u = K.gOut j ∧
        ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            xor c (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.eUOf u)))
                       (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.yUOf u)))) := by
    intro u hu; rcases Finset.mem_sdiff.mp hu with ⟨huB, hn11⟩
    have hU : K.eUOf u ∈ K.U ∧ K.yUOf u ∈ K.I_2A ∪ K.I_1A := by
      rcases hclassify u huB with ⟨hLS, hRS, _, _⟩ | hU
      · exact absurd (Finset.mem_filter.mpr ⟨huB, hLS, hRS⟩) hn11
      · exact hU
    obtain ⟨j, c, rfl, _, _, _, _, _, hev⟩ := K.lpure_spec (Finset.mem_filter.mp huB).1
    refine ⟨hU.1, hU.2, j, c, rfl, fun x hx => ?_⟩
    dsimp only [P8Ctx.eUOf, P8Ctx.yUOf]; split_ifs
    · exact hev x hx
    · rw [hev x hx]; generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild (K.gOut j))) = a1
      generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild (K.gOut j))) = a2
      cases c <;> cases a1 <;> cases a2 <;> rfl
  have hpair_rule : ∀ u₁ ∈ L_pb_U, ∀ u₂ ∈ L_pb_U, u₁ ≠ u₂ → K.eUOf u₁ = K.eUOf u₂ →
      K.yUOf u₁ ∈ K.I_1A ∧ K.yUOf u₂ ∈ K.I_1A ∧
      K.coordOf (K.yUOf u₁) = K.coordOf (K.yUOf u₂) ∧
      K.cInOf (K.yUOf u₁) = !(K.cInOf (K.yUOf u₂)) := by
    intro ua hua ub hub hne he_eq
    obtain ⟨_, hyA, ja, ca, rfl, hax⟩ := hU_spec ua hua
    obtain ⟨_, hyB, jb, cb, rfl, hbx⟩ := hU_spec ub hub
    have hjne : ja ≠ jb := fun h => hne (congrArg K.gOut h)
    set e := K.eUOf (K.gOut ja)
    have hbx' : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jb =
          xor cb (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e))
                      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.yUOf (K.gOut jb))))) :=
      fun x hx => by rw [← he_eq] at hbx; exact hbx x hx
    have hkill_2A : ∀ (y₁ y₂ : Fin s) (j₁ j₂ : Fin 256) (c₁ c₂ : Bool), j₁ ≠ j₂ →
        y₁ ∈ K.I_2A → y₂ ∈ K.I_2A ∪ K.I_1A →
        (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ =
          xor c₁ (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e)) (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y₁)))) →
        (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ =
          xor c₂ (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e)) (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y₂)))) →
        False := by
      intro y₁ y₂ j₁ j₂ c₁ c₂ hne12 hy1_2A hy2_A hv1 hv2
      obtain ⟨a, b, ca1, cb1, maj1, ha1, hb1, hab, _, _, _, hca1, hcb1⟩ := K.i2a_spec hy1_2A
      obtain ⟨d, cd, vy2, hd1, hf2⟩ := p9_i2a_or_i1a_ctrl K hy2_A
      have hpick : ∃ (p : Fin 513) (cp : Bool), 1 ≤ p.val ∧ p ≠ d ∧ ∀ xb : Fin 513 → Bool, xb p = cp → K.P.trace xb (.gate y₁) = maj1 := by
        by_cases hda : a = d
        · exact ⟨b, cb1, hb1, by rw [← hda]; exact Ne.symm hab, hcb1⟩
        · exact ⟨a, ca1, ha1, hda, hca1⟩
      obtain ⟨p, cp, hp1, hpd, hfp⟩ := hpick
      exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ hne12 p d hp1 hd1 hpd false cp cd
        (xor c₁ (xor maj1 (xor c₂ vy2))) fun x hx hj2 hxp hxd => by
          have e1 := hv1 x hx; have e2 := hv2 x hx; rw [hj2, hf2 _ hxd] at e2; rw [hfp _ hxp] at e1
          have hev_e := xor_solve_p8 e2; rw [e1, hev_e]
          cases c₁ <;> cases c₂ <;> cases maj1 <;> cases vy2 <;> decide
    have hyA1A : K.yUOf (K.gOut ja) ∈ K.I_1A := by
      rcases Finset.mem_union.mp hyA with h2A | h1A
      · exact absurd (hkill_2A _ _ ja jb ca cb hjne h2A hyB hax hbx') False.elim
      · exact h1A
    have hyB1A : K.yUOf (K.gOut jb) ∈ K.I_1A := by
      rcases Finset.mem_union.mp hyB with h2A | h1A
      · exact absurd (hkill_2A _ _ jb ja cb ca (Ne.symm hjne) h2A hyA hbx' hax) False.elim
      · exact h1A
    have hceq : K.coordOf (K.yUOf (K.gOut ja)) = K.coordOf (K.yUOf (K.gOut jb)) := by
      by_contra hne_c
      exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat ja jb hjne
        (K.coordOf (K.yUOf (K.gOut ja))) (K.coordOf (K.yUOf (K.gOut jb))) (K.i1a_spec hyA1A).1 (K.i1a_spec hyB1A).1 hne_c
        false (K.cInOf (K.yUOf (K.gOut ja))) (K.cInOf (K.yUOf (K.gOut jb)))
        (xor ca (xor (K.majOf (K.yUOf (K.gOut ja))) (xor cb (K.majOf (K.yUOf (K.gOut jb)))))) fun x hx hjb hxa hxb => by
          have e1 := hax x hx; have e2 := hbx' x hx; rw [hjb, K.i1a_ctrl_in hyB1A _ hxb] at e2; rw [K.i1a_ctrl_in hyA1A _ hxa] at e1
          have hev_e := xor_solve_p8 e2; rw [e1, hev_e]
          generalize K.majOf (K.yUOf (K.gOut ja)) = m1; generalize K.majOf (K.yUOf (K.gOut jb)) = m2
          cases ca <;> cases cb <;> cases m1 <;> cases m2 <;> decide
    have hpeq : K.cInOf (K.yUOf (K.gOut ja)) = !(K.cInOf (K.yUOf (K.gOut jb))) := by
      apply bool_eq_not_of_ne_p8; intro heq
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat ja jb hjne
        (K.coordOf (K.yUOf (K.gOut ja))) (K.i1a_spec hyA1A).1 false (K.cInOf (K.yUOf (K.gOut ja)))
        (xor ca (xor (K.majOf (K.yUOf (K.gOut ja))) (xor cb (K.majOf (K.yUOf (K.gOut jb)))))) fun x hx hjb hxa => by
          have e1 := hax x hx; have e2 := hbx' x hx
          rw [hjb, K.i1a_ctrl_in hyB1A _ (by rw [← hceq, ← heq]; exact hxa)] at e2
          rw [K.i1a_ctrl_in hyA1A _ hxa] at e1
          have hev_e := xor_solve_p8 e2; rw [e1, hev_e]
          generalize K.majOf (K.yUOf (K.gOut ja)) = m1; generalize K.majOf (K.yUOf (K.gOut jb)) = m2
          cases ca <;> cases cb <;> cases m1 <;> cases m2 <;> decide
    exact ⟨hyA1A, hyB1A, hceq, hpeq⟩
  have hfib2 : ∀ e ∈ K.U, (L_pb_U.filter fun u => K.eUOf u = e).card ≤ 2 := by
    intro e _; by_contra hgt
    obtain ⟨u₁, h1, u₂, h2, u₃, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < (L_pb_U.filter fun u => K.eUOf u = e).card)
    rcases Finset.mem_filter.mp h1 with ⟨h1U, he1⟩; rcases Finset.mem_filter.mp h2 with ⟨h2U, he2⟩; rcases Finset.mem_filter.mp h3 with ⟨h3U, he3⟩
    have hp12 := (hpair_rule u₁ h1U u₂ h2U h12 (he1.trans he2.symm)).2.2.2
    have hp13 := (hpair_rule u₁ h1U u₃ h3U h13 (he1.trans he3.symm)).2.2.2
    have hp23 := (hpair_rule u₂ h2U u₃ h3U h23 (he2.trans he3.symm)).2.2.2
    cases c1 : K.cInOf (K.yUOf u₁) <;> cases c2 : K.cInOf (K.yUOf u₂) <;> cases c3 : K.cInOf (K.yUOf u₃) <;>
      rw [c1, c2] at hp12 <;> rw [c1, c3] at hp13 <;> rw [c2, c3] at hp23 <;>
      first | exact Bool.noConfusion hp12 | exact Bool.noConfusion hp13 | exact Bool.noConfusion hp23
  exact ⟨hsplit, h11_le, hU_spec, hpair_rule, hfib2⟩

/-- Exact decomposition of `A_MN_1L` into `A_1L_U` (per-`e` fiber `≤ 1`) and `A_1L_S` (`≤ K.S_opp_coll.card`). -/
private theorem p9_amn_1l_decomp {s : ℕ} (K : P8Ctx s) :
    let A_1L := K.A_MN.filter fun u => K.zMN u ∈ K.I_1L
    let A_1L_U := A_1L.filter fun u => y1L_p9 K (K.zMN u) ∈ K.U
    let A_1L_S := A_1L \ A_1L_U
    A_1L.card = A_1L_U.card + A_1L_S.card ∧
    A_1L_S.card ≤ K.S_opp_coll.card ∧
    (∀ e ∈ K.U, (A_1L_U.filter fun u => y1L_p9 K (K.zMN u) = e).card ≤ 1) := by
  intro A_1L A_1L_U A_1L_S
  have hsplit : A_1L.card = A_1L_U.card + A_1L_S.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u => y1L_p9 K (K.zMN u) ∈ K.U) A_1L)
    change A_1L_S.card + A_1L_U.card = A_1L.card at h1
    omega
  have hclassify : ∀ u ∈ A_1L,
      y1L_p9 K (K.zMN u) ∈ K.U ∨
      (y1L_p9 K (K.zMN u) ∈ K.S_opp_coll ∧ K.coordOf (y1L_p9 K (K.zMN u)) = K.coordOf (K.mMN u) ∧
        K.cInOf (y1L_p9 K (K.zMN u)) = !(K.cInOf (K.mMN u))) := by
    intro u hu; rcases Finset.mem_filter.mp hu with ⟨huMN, hz1L⟩
    obtain ⟨hmS, _, j, cz, majOut, rfl, hamn⟩ := K.amn_spec huMN
    have hm1A := (Finset.mem_sdiff.mp hmS).1
    obtain ⟨b, c0, hb1, hlt_yz, hz_ev⟩ := y1L_p9_spec K hz1L
    set y := y1L_p9 K (K.zMN (K.gOut j))
    have hlt_zu : (K.zMN (K.gOut j)).val < (K.gOut j).val := by
      have hA := (Finset.mem_filter.mp huMN).1; obtain ⟨hL, hR, _⟩ := K.aout_children_gates _ hA
      have hltL := K.P.lines_left_lt (K.gOut j); rw [hL] at hltL
      have hltR := K.P.lines_right_lt (K.gOut j); rw [hR] at hltR
      dsimp only [P8Ctx.zMN]; split_ifs <;> assumption
    rcases K.gate_partition y with hyO | hy2L | hyFL | hy2A | hyZP | hy1A | hyU
    · exfalso; rw [K.hO_eq] at hyO; rcases Finset.mem_image.mp hyO with ⟨j', _, hyeq⟩
      have hjj' : j ≠ j' := fun h => by
        have h1 : y = K.gOut j := hyeq.symm.trans (congrArg K.gOut h.symm)
        rw [h1] at hlt_yz; omega
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' b hb1 false (xor c0 (xor cz (xor (K.neg j') false))) majOut
        fun x hx hj' hxb => (hamn x hx).1 (by
          have htr' := K.htrace_out x hx j'; rw [hyeq, hj'] at htr'
          rw [hz_ev, htr', hxb]; cases c0 <;> cases cz <;> cases K.neg j' <;> decide)
    · exfalso; obtain ⟨c, d, cd, hc1, hd1, hcd, _, _, hy_ev⟩ := K.i2l_spec hy2L
      let T : Finset (Fin 513) := {b, c, d}
      have hT1 : ∀ a ∈ T, 1 ≤ a.val := fun a ha => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := c) (b := d); omega)
      have hex_f : ∃ f : Fin 513 → Bool, xor c0 (xor (xor cd (xor (f c) (f d))) (f b)) = cz := by
        by_cases hbc : b = c
        · refine ⟨fun a => if a = d then xor c0 (xor cd cz) else false, ?_⟩
          simp only [hbc, hcd, ↓reduceIte]; cases c0 <;> cases cd <;> cases cz <;> decide
        · by_cases hbd : b = d
          · refine ⟨fun a => if a = c then xor c0 (xor cd cz) else false, ?_⟩
            simp only [hbd, Ne.symm hcd, ↓reduceIte]; cases c0 <;> cases cd <;> cases cz <;> decide
          · refine ⟨fun a => if a = b then xor c0 (xor cd cz) else false, ?_⟩
            simp only [Ne.symm hbc, Ne.symm hbd, ↓reduceIte]; cases c0 <;> cases cd <;> cases cz <;> decide
      obtain ⟨f, hf⟩ := hex_f
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f majOut fun x hx hm =>
        (hamn x hx).1 (by rw [hz_ev, hy_ev, hm c (by simp [T]), hm d (by simp [T]), hm b (by simp [T]), hf])
    · exfalso; obtain ⟨j', d, cd, hu'L, _, hd1, _, hy_ev⟩ := K.fl_spec hyFL
      have hjj' : j ≠ j' := fun h => by
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp huMN).1).2; have hl := (Finset.mem_filter.mp hu'L).2.1
        rw [← h] at hl; unfold isAndTypeB2Op at ha; simp [hl] at ha
      by_cases hbd : b = d
      · obtain ⟨k, hlo, hhi, hkj, hkj'⟩ := all4_output_pair_p8 j j' hjj' (!majOut) (xor cd (xor c0 cz))
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hvy := hy_ev _ hne0; rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hkj'] at hvy
        have htr_y := xor_solve_p8 hvy
        have hzv : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.zMN (K.gOut j))) = cz := by
          rw [hz_ev, htr_y, hbd]; generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) d = xd
          cases c0 <;> cases cd <;> cases cz <;> cases xd <;> decide
        have hf := (hamn _ hne0).1 hzv
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases majOut <;> cases hf
      · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' b d hb1 hd1 hbd (xor cd (xor c0 cz)) false false majOut
          fun x hx hj' hxb hxd => (hamn x hx).1 (by
            have hvy := hy_ev x hx; rw [hj', hxd] at hvy; have htr_y := xor_solve_p8 hvy
            rw [hz_ev, htr_y, hxb]; cases c0 <;> cases cd <;> cases cz <;> decide)
    · exfalso; obtain ⟨c, d, cc, cd, majy, hc1, hd1, hcd, _, _, _, hcc, hcd_c⟩ := K.i2a_spec hy2A
      by_cases hbc : b = c
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b d hb1 hd1 (by rw [hbc]; exact hcd) (xor c0 (xor cz majy)) cd majOut
          fun x hx hxb hxd => (hamn x hx).1 (by rw [hz_ev, hcd_c _ hxd, hxb]; cases c0 <;> cases cz <;> cases majy <;> decide)
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b c hb1 hc1 hbc (xor c0 (xor cz majy)) cc majOut
          fun x hx hxb hxc => (hamn x hx).1 (by rw [hz_ev, hcc _ hxc, hxb]; cases c0 <;> cases cz <;> cases majy <;> decide)
    · exfalso; obtain ⟨_, j', cy', maj', _, rfl, hread', hsp'⟩ := K.pzr_ctrl hyZP
      have hjj' : j ≠ j' := by
        rintro rfl
        have hy_ni : y ∉ K.I_1A := by
          have hN : y ∈ K.I_non1A := by
            rcases Finset.mem_union.mp hyZP with hZ | hP
            · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.1 hZ)).1
            · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 hP)).1
          intro h1A; rcases Finset.mem_union.mp hN with h1L | h0
          · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have h1 := (Finset.mem_filter.mp h1A).2.1; have h0' := (Finset.mem_filter.mp h0).2; omega
        rcases (Finset.mem_filter.mp huMN).2 with ⟨hL, _⟩ | ⟨hL, hR⟩
        · rcases hread' with h | h
          · exact hy_ni (h ▸ hL)
          · have hz : K.zMN (K.gOut j) = y := by dsimp only [P8Ctx.zMN]; split_ifs; exact h
            rw [hz] at hlt_yz; exact lt_irrefl _ hlt_yz
        · rcases hread' with h | h
          · have hz : K.zMN (K.gOut j) = y := by dsimp only [P8Ctx.zMN]; split_ifs; exact h
            rw [hz] at hlt_yz; exact lt_irrefl _ hlt_yz
          · exact hy_ni (h ▸ hR)
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' b hb1 (!maj') (xor c0 (xor cz (!cy'))) majOut
        fun x hx hj' hxb => (hamn x hx).1 (by rw [hz_ev, (hsp' x hx).2 hj', hxb]; cases c0 <;> cases cz <;> cases cy' <;> decide)
    · right
      have hby : b = K.coordOf y := by
        by_contra hne
        exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b (K.coordOf y) hb1 (K.i1a_spec hy1A).1 hne
          (xor c0 (xor cz (K.majOf y))) (K.cInOf y) majOut fun x hx hxb hxy =>
            (hamn x hx).1 (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hxb]; cases c0 <;> cases cz <;> cases K.majOf y <;> decide)
      have hz_ncz : xor c0 (xor (K.majOf y) (K.cInOf y)) = !cz := by
        apply bool_eq_not_of_ne_p8; intro heq
        exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) (K.i1a_spec hy1A).1 (K.cInOf y) majOut
          fun x hx hxy => (hamn x hx).1 (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hby, hxy, heq])
      have hcm : K.coordOf y = K.coordOf (K.mMN (K.gOut j)) := by
        by_contra hne
        exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) (K.coordOf (K.mMN (K.gOut j)))
          (K.i1a_spec hy1A).1 (K.i1a_spec hm1A).1 hne (K.cInOf y) (K.cInOf (K.mMN (K.gOut j))) (!majOut) fun x hx hxy hxm =>
            (hamn x hx).2.2.1 hxm (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hby, hxy, hz_ncz])
      have hpm : K.cInOf y = !(K.cInOf (K.mMN (K.gOut j))) := by
        apply bool_eq_not_of_ne_p8; intro heq
        exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) (K.i1a_spec hy1A).1 (K.cInOf y) (!majOut)
          fun x hx hxy => (hamn x hx).2.2.1 (by rw [← hcm, ← heq]; exact hxy) (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hby, hxy, hz_ncz])
      have hyS : y ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hy1A, fun hR => by
        obtain ⟨_, _, jM, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl (Finset.mem_union_right _ hR)
        have hjjM : j ≠ jM := fun h => by
          rw [← h] at huM; have hMM := (Finset.mem_filter.mp huM).2
          rcases (Finset.mem_filter.mp huMN).2 with ⟨_, hRn⟩ | ⟨hLn, _⟩ <;> [exact hRn hMM.2; exact hLn hMM.1]
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j jM hjjM (K.coordOf y) (K.i1a_spec hy1A).1 (!majM) (!(K.cInOf y)) majOut
          fun x hx hmM hxy => (hamn x hx).1 (by
            rw [hz_ev, (hM x hx).1 hmM, hby, hxy]
            generalize K.majOf y = my at hz_ncz ⊢; generalize K.cInOf y = cy at hz_ncz ⊢
            cases c0 <;> cases my <;> cases cy <;> cases cz <;> first | rfl | cases hz_ncz)⟩
      exact ⟨Finset.mem_filter.mpr ⟨hyS, K.mMN (K.gOut j), hmS, hcm.symm, by rw [hpm, Bool.not_not]⟩, hcm, hpm⟩
    · exact Or.inl hyU
  have hU_inj : Set.InjOn (fun u => y1L_p9 K (K.zMN u)) A_1L_U := by
    intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp hu₁).1; have h2 := (Finset.mem_filter.mp hu₂).1
    obtain ⟨_, _, j₁, cz₁, maj₁, rfl, hamn₁⟩ := K.amn_spec (Finset.mem_filter.mp h1).1
    obtain ⟨hmS₂, _, j₂, cz₂, maj₂, rfl, hamn₂⟩ := K.amn_spec (Finset.mem_filter.mp h2).1
    have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
    obtain ⟨b₁, c₁, hb1, _, hz1_ev⟩ := y1L_p9_spec K (Finset.mem_filter.mp h1).2
    obtain ⟨b₂, c₂, hb2, _, hz2_ev⟩ := y1L_p9_spec K (Finset.mem_filter.mp h2).2
    by_cases hb12 : b₁ = b₂
    · by_cases hpol : xor c₁ (xor c₂ (!cz₁)) = cz₂
      · obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne (!maj₁) (!maj₂)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hz1v := (hamn₁ _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])
        rw [hz1_ev] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
        have hz2v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.zMN (K.gOut j₂))) = cz₂ := by
          rw [hz2_ev, ← heq, hy1, hb12]
          generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) b₂ = xb
          cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> cases xb <;> first | rfl | cases hpol
        have hf := (hamn₂ _ hne0).1 hz2v
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2] at hf; cases maj₂ <;> cases hf
      · have hpol' : xor c₁ (xor c₂ (!cz₁)) = !cz₂ := bool_eq_not_of_ne_p8 hpol
        have hm2_1A := (Finset.mem_sdiff.mp hmS₂).1
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) (K.coordOf (K.mMN (K.gOut j₂))) (K.i1a_spec hm2_1A).1
          (!maj₁) (K.cInOf (K.mMN (K.gOut j₂))) (!maj₂) fun x hx hm1 hxm => (hamn₂ x hx).2.2.1 hxm (by
            have hz1v := (hamn₁ x hx).2.1 hm1; rw [hz1_ev] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
            rw [hz2_ev, ← heq, hy1, hb12]
            generalize encodeSecpPoint (x • Secp256k1.gen) b₂ = xb
            cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> cases xb <;> first | rfl | cases hpol')
    · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) b₁ b₂ hb1 hb2 hb12
        (!maj₁) false (xor c₁ (xor c₂ (xor (!cz₁) cz₂))) maj₂ fun x hx hm1 hx1 hx2 => (hamn₂ x hx).1 (by
          have hz1v := (hamn₁ x hx).2.1 hm1; rw [hz1_ev, hx1] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
          rw [hz2_ev, ← heq, hy1, hx2]; cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> decide)
  have hU_fib1 : ∀ e ∈ K.U, (A_1L_U.filter fun u => y1L_p9 K (K.zMN u) = e).card ≤ 1 := fun e _ =>
    Finset.card_le_one.mpr fun u₁ h1 u₂ h2 =>
      hU_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
        ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
  have hS_le : A_1L_S.card ≤ K.S_opp_coll.card := by
    have hS_spec : ∀ u ∈ A_1L_S, y1L_p9 K (K.zMN u) ∈ K.S_opp_coll ∧
        K.coordOf (y1L_p9 K (K.zMN u)) = K.coordOf (K.mMN u) ∧ K.cInOf (y1L_p9 K (K.zMN u)) = !(K.cInOf (K.mMN u)) := fun u hu => by
      rcases Finset.mem_sdiff.mp hu with ⟨hu1L, hnU⟩
      rcases hclassify u hu1L with hU | hS
      · exact absurd (Finset.mem_filter.mpr ⟨hu1L, hU⟩) hnU
      · exact hS
    refine Finset.card_le_card_of_injOn (fun u => y1L_p9 K (K.zMN u)) (fun u hu => (hS_spec u hu).1) ?_
    intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
    dsimp only at heq
    have h1 := (Finset.mem_sdiff.mp hu₁).1; have h2 := (Finset.mem_sdiff.mp hu₂).1
    obtain ⟨_, _, j₁, cz₁, maj₁, rfl, hamn₁⟩ := K.amn_spec (Finset.mem_filter.mp h1).1
    obtain ⟨_, _, j₂, cz₂, maj₂, rfl, hamn₂⟩ := K.amn_spec (Finset.mem_filter.mp h2).1
    have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
    obtain ⟨b₁, c₁, hb1, _, hz1_ev⟩ := y1L_p9_spec K (Finset.mem_filter.mp h1).2
    obtain ⟨b₂, c₂, hb2, _, hz2_ev⟩ := y1L_p9_spec K (Finset.mem_filter.mp h2).2
    set y := y1L_p9 K (K.zMN (K.gOut j₁))
    have hy1A : y ∈ K.I_1A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hS_spec (K.gOut j₁) hu₁).1).1).1
    have hb_eq : ∀ (u : Fin s) (j : Fin 256) (cz maj : Bool) (b : Fin 513) (c : Bool),
        u = K.gOut j → y1L_p9 K (K.zMN u) = y → 1 ≤ b.val →
        (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = cz →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = maj) →
        (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate (K.zMN u)) = xor c (xor (K.P.trace xb (.gate y)) (xb b))) →
        b = K.coordOf y ∧ xor c (xor (K.majOf y) (K.cInOf y)) = !cz := by
      intro u j cz maj b c rfl _ hb1' hctrl hevz
      have hby : b = K.coordOf y := by
        by_contra hne_b
        exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b (K.coordOf y) hb1' (K.i1a_spec hy1A).1 hne_b
          (xor c (xor cz (K.majOf y))) (K.cInOf y) maj fun x hx hxb hxy =>
            hctrl x hx (by rw [hevz, K.i1a_ctrl_in hy1A _ hxy, hxb]; cases c <;> cases cz <;> cases K.majOf y <;> decide)
      refine ⟨hby, bool_eq_not_of_ne_p8 fun hce => ?_⟩
      exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) (K.i1a_spec hy1A).1 (K.cInOf y) maj
        fun x hx hxy => hctrl x hx (by rw [hevz, K.i1a_ctrl_in hy1A _ hxy, hby, hxy, hce])
    obtain ⟨hb1y, hp1⟩ := hb_eq (K.gOut j₁) j₁ cz₁ maj₁ b₁ c₁ rfl rfl hb1 (fun x hx => (hamn₁ x hx).1) hz1_ev
    obtain ⟨hb2y, hp2⟩ := hb_eq (K.gOut j₂) j₂ cz₂ maj₂ b₂ c₂ rfl heq.symm hb2 (fun x hx => (hamn₂ x hx).1) (fun xb => by rw [hz2_ev, ← heq])
    have hm2_sp := hS_spec (K.gOut j₂) hu₂; rw [← heq] at hm2_sp
    have hcm2 : K.coordOf (K.mMN (K.gOut j₂)) = K.coordOf y := hm2_sp.2.1.symm
    have hpm2 : K.cInOf (K.mMN (K.gOut j₂)) = !(K.cInOf y) := by rw [hm2_sp.2.2, Bool.not_not]
    exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) (K.coordOf y) (K.i1a_spec hy1A).1
      (!maj₁) (!(K.cInOf y)) (!maj₂) fun x hx hm1 hxy =>
        (hamn₂ x hx).2.2.1 (by rw [hcm2, hpm2]; exact hxy) (by
          have hz1v := (hamn₁ x hx).2.1 hm1
          rw [hz1_ev, hb1y] at hz1v
          rw [hz2_ev, ← heq, hb2y]
          generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = vy at hz1v ⊢
          generalize encodeSecpPoint (x • Secp256k1.gen) (K.coordOf y) = xv at hz1v ⊢
          generalize K.majOf y = my at hp1 hp2; generalize K.cInOf y = cy at hp1 hp2
          have hvy : xor vy xv = xor my cy := bool_xor_inj (hz1v.trans hp1.symm)
          rw [hvy, hp2])
  exact ⟨hsplit, hS_le, hU_fib1⟩

/-- Exact per-`e` decomposition of `H_1L := A_NN_hi.filter (leafNN · ∈ I_1L)`: every gate maps into
`K.U` injectively (`fiber ≤ 1`). -/
private theorem p9_ann_hi_1l_decomp {s : ℕ} (K : P8Ctx s) :
    let H_1L := K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_1L
    (∀ u ∈ H_1L, y1L_p9 K (K.leafNN u) ∈ K.U) ∧
    (∀ e ∈ K.U, (H_1L.filter fun u => y1L_p9 K (K.leafNN u) = e).card ≤ 1) := by
  intro H_1L
  have hmemU : ∀ u ∈ H_1L, y1L_p9 K (K.leafNN u) ∈ K.U := by
    intro u hu; rcases Finset.mem_filter.mp hu with ⟨huhi, hz1L⟩
    obtain ⟨j, _, cz, rfl, hpair, hsib, ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon huhi
    obtain ⟨js, rfl, hjsj, hsps⟩ := hsib us hus hus_ne hus_rd
    obtain ⟨b, c0, hb1, hlt_yz, hz_ev⟩ := y1L_p9_spec K hz1L
    set y := y1L_p9 K (K.leafNN (K.gOut j))
    have hlt_zu : (K.leafNN (K.gOut j)).val < (K.gOut j).val := by
      have hA := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huhi).1).1
      obtain ⟨hL, hR, _⟩ := K.aout_children_gates _ hA
      have hltL := K.P.lines_left_lt (K.gOut j); rw [hL] at hltL
      have hltR := K.P.lines_right_lt (K.gOut j); rw [hR] at hltR
      dsimp only [P8Ctx.leafNN]; split_ifs <;> assumption
    rcases K.gate_partition y with hyO | hy2L | hyFL | hy2A | hyZP | hy1A | hyU
    · exfalso; rw [K.hO_eq] at hyO; rcases Finset.mem_image.mp hyO with ⟨j', _, hyeq⟩
      have hjj' : j ≠ j' := fun h => by
        have h1 : y = K.gOut j := hyeq.symm.trans (congrArg K.gOut h.symm)
        rw [h1] at hlt_yz; omega
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' b hb1 false (xor c0 (xor cz (xor (K.neg j') false))) (K.majOutOf j)
        fun x hx hj' hxb => (hpair x hx).2.2 (by
          have htr' := K.htrace_out x hx j'; rw [hyeq, hj'] at htr'
          rw [hz_ev, htr', hxb]; cases c0 <;> cases cz <;> cases K.neg j' <;> decide)
    · exfalso; obtain ⟨c, d, cd, hc1, hd1, hcd, _, _, hy_ev⟩ := K.i2l_spec hy2L
      let T : Finset (Fin 513) := {b, c, d}
      have hT1 : ∀ a ∈ T, 1 ≤ a.val := fun a ha => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := c) (b := d); omega)
      have hex_f : ∃ f : Fin 513 → Bool, xor c0 (xor (xor cd (xor (f c) (f d))) (f b)) = cz := by
        by_cases hbc : b = c
        · refine ⟨fun a => if a = d then xor c0 (xor cd cz) else false, ?_⟩
          simp only [hbc, hcd, ↓reduceIte]; cases c0 <;> cases cd <;> cases cz <;> decide
        · by_cases hbd : b = d
          · refine ⟨fun a => if a = c then xor c0 (xor cd cz) else false, ?_⟩
            simp only [hbd, Ne.symm hcd, ↓reduceIte]; cases c0 <;> cases cd <;> cases cz <;> decide
          · refine ⟨fun a => if a = b then xor c0 (xor cd cz) else false, ?_⟩
            simp only [Ne.symm hbc, Ne.symm hbd, ↓reduceIte]; cases c0 <;> cases cd <;> cases cz <;> decide
      obtain ⟨f, hf⟩ := hex_f
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (K.majOutOf j) fun x hx hm =>
        (hpair x hx).2.2 (by rw [hz_ev, hy_ev, hm c (by simp [T]), hm d (by simp [T]), hm b (by simp [T]), hf])
    · exfalso; obtain ⟨j', d, cd, hu'L, _, hd1, _, hy_ev⟩ := K.fl_spec hyFL
      have hjj' : j ≠ j' := fun h => by
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp huhi).1).1).2
        have hl := (Finset.mem_filter.mp hu'L).2.1
        rw [← h] at hl; unfold isAndTypeB2Op at ha; simp [hl] at ha
      by_cases hbd : b = d
      · obtain ⟨k, hlo, hhi, hkj, hkj'⟩ := all4_output_pair_p8 j j' hjj' (!(K.majOutOf j)) (xor cd (xor c0 cz))
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hvy := hy_ev _ hne0; rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hkj'] at hvy
        have htr_y := xor_solve_p8 hvy
        have hzv : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j))) = cz := by
          rw [hz_ev, htr_y, hbd]; generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) d = xd
          cases c0 <;> cases cd <;> cases cz <;> cases xd <;> decide
        have hf := (hpair _ hne0).2.2 hzv
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
      · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' b d hb1 hd1 hbd (xor cd (xor c0 cz)) false false (K.majOutOf j)
          fun x hx hj' hxb hxd => (hpair x hx).2.2 (by
            have hvy := hy_ev x hx; rw [hj', hxd] at hvy; have htr_y := xor_solve_p8 hvy
            rw [hz_ev, htr_y, hxb]; cases c0 <;> cases cd <;> cases cz <;> decide)
    · exfalso; obtain ⟨c, d, cc, cd, majy, hc1, hd1, hcd, _, _, _, hcc, hcd_c⟩ := K.i2a_spec hy2A
      by_cases hbc : b = c
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b d hb1 hd1 (by rw [hbc]; exact hcd) (xor c0 (xor cz majy)) cd (K.majOutOf j)
          fun x hx hxb hxd => (hpair x hx).2.2 (by rw [hz_ev, hcd_c _ hxd, hxb]; cases c0 <;> cases cz <;> cases majy <;> decide)
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b c hb1 hc1 hbc (xor c0 (xor cz majy)) cc (K.majOutOf j)
          fun x hx hxb hxc => (hpair x hx).2.2 (by rw [hz_ev, hcc _ hxc, hxb]; cases c0 <;> cases cz <;> cases majy <;> decide)
    · exfalso
      have havoid : K.leftChild (K.gOut j) = y ∨ K.rightChild (K.gOut j) = y → y ∈ K.H := fun hread => by
        rcases K.ann_star.2.2 (K.gOut j) huhi with ⟨hL, _, _, _⟩ | ⟨hR, _, hLn, _⟩
        · rcases hread with hl | hr
          · exact hl ▸ hL
          · have hz : K.leafNN (K.gOut j) = y := by dsimp only [P8Ctx.leafNN]; split_ifs; exact hr
            rw [hz] at hlt_yz; exact absurd hlt_yz (lt_irrefl _)
        · rcases hread with hl | hr
          · have hz : K.leafNN (K.gOut j) = y := by dsimp only [P8Ctx.leafNN]; split_ifs; exact hl
            rw [hz] at hlt_yz; exact absurd hlt_yz (lt_irrefl _)
          · exact hr ▸ hR
      obtain ⟨j', cy', _, hne', _, hsp'⟩ := K.pzr_ctrl_canon hyZP (K.gOut j) havoid
      have hjj' : j ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' b hb1 (!(K.majOutOf j')) (xor c0 (xor cz (!cy'))) (K.majOutOf j)
        fun x hx hj' hxb => (hpair x hx).2.2 (by rw [hz_ev, (hsp' x hx).2 hj', hxb]; cases c0 <;> cases cz <;> cases cy' <;> decide)
    · exfalso
      by_cases hby : b = K.coordOf y
      · by_cases hcz : xor c0 (xor (K.majOf y) (K.cInOf y)) = cz
        · exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) (K.i1a_spec hy1A).1 (K.cInOf y) (K.majOutOf j)
            fun x hx hxy => (hpair x hx).2.2 (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hby, hxy, hcz])
        · have hncz := bool_eq_not_of_ne_p8 hcz
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) (K.coordOf y) (K.i1a_spec hy1A).1
            (!(K.majOutOf js)) (K.cInOf y) (!(K.majOutOf j)) fun x hx hms hxy =>
              (hsps x hx).2.1 hms (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hby, hxy, hncz])
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b (K.coordOf y) hb1 (K.i1a_spec hy1A).1 hby
          (xor c0 (xor cz (K.majOf y))) (K.cInOf y) (K.majOutOf j) fun x hx hxb hxy =>
            (hpair x hx).2.2 (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hxb]; cases c0 <;> cases cz <;> cases K.majOf y <;> decide)
    · exact hyU
  have hinj : Set.InjOn (fun u => y1L_p9 K (K.leafNN u)) H_1L := by
    intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
    dsimp only at heq
    rcases Finset.mem_filter.mp hu₁ with ⟨h1hi, h1_1L⟩; rcases Finset.mem_filter.mp hu₂ with ⟨h2hi, h2_1L⟩
    obtain ⟨j₁, _, cz₁, rfl, hp₁, _, _⟩ := K.ann_hi_canon h1hi
    obtain ⟨j₂, _, cz₂, rfl, hp₂, hsib₂, ⟨us₂, hus₂, hus2_ne, hus2_rd⟩⟩ := K.ann_hi_canon h2hi
    obtain ⟨js₂, rfl, hjs2_2, hsps₂⟩ := hsib₂ us₂ hus₂ hus2_ne hus2_rd
    have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
    obtain ⟨b₁, c₁, hb1, _, hz1_ev⟩ := y1L_p9_spec K h1_1L
    obtain ⟨b₂, c₂, hb2, _, hz2_ev⟩ := y1L_p9_spec K h2_1L
    by_cases hb12 : b₁ = b₂
    · by_cases hpol : xor c₁ (xor c₂ (!cz₁)) = cz₂
      · obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne (!(K.majOutOf j₁)) (!(K.majOutOf j₂))
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hz1v := ((hp₁ _ hne0).1.mp (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])).2
        rw [hz1_ev] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
        have hz2v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₂))) = cz₂ := by
          rw [hz2_ev, ← heq, hy1, hb12]
          generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) b₂ = xb
          cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> cases xb <;> first | rfl | cases hpol
        have hf := (hp₂ _ hne0).2.2 hz2v
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2] at hf; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hf <;> cases hf
      · have hpol' : xor c₁ (xor c₂ (!cz₁)) = !cz₂ := bool_eq_not_of_ne_p8 hpol
        by_cases hj1s : j₁ = js₂
        · subst hj1s
          obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne (!(K.majOutOf j₁)) (K.majOutOf j₂)
          have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
          have hm1 : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) := by
            rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1]
          have hz1v := ((hp₁ _ hne0).1.mp hm1).2; rw [hz1_ev] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
          have hz2v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₂))) = !cz₂ := by
            rw [hz2_ev, ← heq, hy1, hb12]
            generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) b₂ = xb
            cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> cases xb <;> first | rfl | cases hpol'
          have hf := (hsps₂ _ hne0).2.1 hm1 hz2v
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2] at hf; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hf <;> cases hf
        · obtain ⟨k, hlo, hhi, hk1, hk2, hks⟩ := all8_output_triple_p8 j₁ j₂ js₂ hjne hj1s (Ne.symm hjs2_2)
            (!(K.majOutOf j₁)) (K.majOutOf j₂) (!(K.majOutOf js₂))
          have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
          have hz1v := ((hp₁ _ hne0).1.mp (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])).2
          rw [hz1_ev] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
          have hz2v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₂))) = !cz₂ := by
            rw [hz2_ev, ← heq, hy1, hb12]
            generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) b₂ = xb
            cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> cases xb <;> first | rfl | cases hpol'
          have hf := (hsps₂ _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi js₂, hks]) hz2v
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2] at hf; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hf <;> cases hf
    · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) b₁ b₂ hb1 hb2 hb12
        (!(K.majOutOf j₁)) false (xor c₁ (xor c₂ (xor (!cz₁) cz₂))) (K.majOutOf j₂) fun x hx hm1 hx1 hx2 => (hp₂ x hx).2.2 (by
          have hz1v := ((hp₁ x hx).1.mp hm1).2; rw [hz1_ev, hx1] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
          rw [hz2_ev, ← heq, hy1, hx2]; cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> decide)
  exact ⟨hmemU, fun e _ => Finset.card_le_one.mpr fun u₁ h1 u₂ h2 =>
    hinj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)⟩

/-- Exact decomposition of `K.F_L` into `F_0L`, `F_1L`, `FL_SS` (maps into `K.P_opp`), `FL_UU`,
`FL_SU` (per-`e` `≤ 1`), and `FL_PU` (per-`e` `≤ 2*K1 + K2`), exposing `eUOf` membership & forcing! -/
private theorem p9_f_decomp {s : ℕ} (K : P8Ctx s) :
    let F_0L := K.F_L.filter fun v => v ∈ K.I_0L
    let F_1L := K.F_L.filter fun v => v ∈ K.I_1L
    let F_0A := K.F_L.filter fun v => v ∈ K.I_0A
    let FL_SS := F_0A.filter fun v => K.leftChild v ∈ K.S_1A ∧ K.rightChild v ∈ K.S_1A
    let FL_UU := F_0A.filter fun v => K.leftChild v ∈ K.U ∧ K.rightChild v ∈ K.U
    let FL_SU := (F_0A \ (FL_SS ∪ FL_UU)).filter fun v => K.yUOf v ∈ K.S_1A
    let FL_PU := (F_0A \ (FL_SS ∪ FL_UU)) \ FL_SU
    K.F_L.card ≤ F_0L.card + F_1L.card + FL_SS.card + FL_UU.card + FL_SU.card + FL_PU.card ∧
    (∀ v ∈ F_1L, y1L_p9 K v ∈ K.U) ∧
    (∀ e ∈ K.U, (F_1L.filter fun v => y1L_p9 K v = e).card ≤ 1) ∧
    (∀ v ∈ FL_SS, minMaxPairP8 (K.leftChild v) (K.rightChild v) ∈ K.P_opp) ∧
    (∀ v ∈ FL_SU ∪ FL_PU, v ∈ F_0A ∧ K.eUOf v ∈ K.U) ∧
    (∀ e ∈ K.U, (FL_SU.filter fun v => K.eUOf v = e).card ≤ 1) ∧
    (∀ e ∈ K.U, (FL_PU.filter fun v => K.eUOf v = e).card ≤ 2 * K.E_iso.card + K.H.card) := by
  intro F_0L F_1L F_0A FL_SS FL_UU FL_SU FL_PU
  have hF_part : K.F_L.card ≤ F_0L.card + F_1L.card + FL_SS.card + FL_UU.card + FL_SU.card + FL_PU.card := by
    have hsub : K.F_L ⊆ F_0L ∪ F_1L ∪ F_0A := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rcases Finset.mem_union.mp (K.lmix_child_props.1 u hu) with h1L | h0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h1L⟩))
      · rcases Finset.mem_filter.mp h0 with ⟨hI, hc0⟩
        rcases (isEssentialB2Op_iff_linear_or_andType _).mp (K.hnorm _).2 with hlin | hand
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, Finset.mem_filter.mpr ⟨hI, hc0, hlin⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, Finset.mem_filter.mpr ⟨hI, hc0, hand⟩⟩)
    have h0 := Finset.card_le_card hsub
    have h1 := Finset.card_union_le (F_0L ∪ F_1L) F_0A
    have h2 := Finset.card_union_le F_0L F_1L
    have h3 : FL_PU.card + FL_SU.card = (F_0A \ (FL_SS ∪ FL_UU)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have h4 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) : FL_SS ∪ FL_UU ⊆ F_0A)
    have h5 := Finset.card_union_le FL_SS FL_UU
    omega
  -- 1. F_1L maps into K.U injectively:
  have hF1L_memU : ∀ v ∈ F_1L, y1L_p9 K v ∈ K.U := by
    intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvFL, hv1L⟩
    obtain ⟨j, a, cu, huL, hlm, ha1, hlt_vu, hjev⟩ := K.fl_spec hvFL
    obtain ⟨b, cv, hb1, hlt_yv, hvev⟩ := y1L_p9_spec K hv1L
    set y := y1L_p9 K v
    rcases K.gate_partition y with hyO | hy2L | hyFL | hy2A | hyZP | hy1A | hyU
    · exfalso; rw [K.hO_eq] at hyO; rcases Finset.mem_image.mp hyO with ⟨j', _, hyeq⟩
      have hjj' : j ≠ j' := fun h => by rw [h, hyeq] at hlt_vu; omega
      let T : Finset (Fin 513) := {a, b}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := b)) (by decide)
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' T hT1 hT3 false (fun _ => false)
        (xor cu (xor (xor cv (xor (xor (K.neg j') false) false)) false)) fun x hx hj' hm => by
          have htr' := K.htrace_out x hx j'; rw [hyeq, hj'] at htr'
          rw [hjev x hx, hvev, htr', hm a (by simp [T]), hm b (by simp [T])]
    · exfalso; obtain ⟨c, d, cd, hc1, hd1, _, _, _, hy_ev⟩ := K.i2l_spec hy2L
      let T : Finset (Fin 513) := {a, b, c, d}
      have hT1 : ∀ e ∈ T, 1 ≤ e.val := fun e he => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _) (by have := Finset.card_le_two (a := c) (b := d); omega))
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 (fun _ => false)
        (xor cu (xor (xor cv (xor (xor cd (xor false false)) false)) false)) fun x hx hm => by
          rw [hjev x hx, hvev, hy_ev, hm a (by simp [T]), hm b (by simp [T]), hm c (by simp [T]), hm d (by simp [T])]
    · exfalso; obtain ⟨j', d, cd, _, hlm', hd1, _, hy_ev⟩ := K.fl_spec hyFL
      have hjj' : j ≠ j' := fun h => by rw [← h, hlm] at hlm'; rw [hlm'] at hlt_yv; exact lt_irrefl _ hlt_yv
      let T : Finset (Fin 513) := {a, b, d}
      have hT1 : ∀ e ∈ T, 1 ≤ e.val := fun e he => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := d); omega)
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' T hT1 hT3 false (fun _ => false)
        (xor cu (xor (xor cv (xor (xor cd false) false)) false)) fun x hx hj' hm => by
          have hvy := hy_ev x hx; rw [hj', hm d (by simp [T])] at hvy
          have htr_y : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = xor cd false := by
            have hs := xor_solve_p8 hvy; rw [hs]; cases cd <;> decide
          rw [hjev x hx, hvev, htr_y, hm a (by simp [T]), hm b (by simp [T])]
    · exfalso; obtain ⟨c, _, cc, _, majy, hc1, _, _, _, _, _, hcc, _⟩ := K.i2a_spec hy2A
      let T : Finset (Fin 513) := {a, b, c}
      have hT1 : ∀ e ∈ T, 1 ≤ e.val := fun e he => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl <;> assumption
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
      let f : Fin 513 → Bool := fun e => if e = c then cc else false
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f
        (xor cu (xor (xor cv (xor majy (f b))) (f a))) fun x hx hm => by
          rw [hjev x hx, hvev, hcc _ (by simpa [f] using hm c (by simp [T])), hm b (by simp [T]), hm a (by simp [T])]
    · exfalso; obtain ⟨_, j', cy', maj', hu'A, rfl, _, hsp'⟩ := K.pzr_ctrl hyZP
      have hjj' : j ≠ j' := fun h => by
        have ha := (Finset.mem_filter.mp hu'A).2; have hl := (Finset.mem_filter.mp huL).2.1
        rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
      let T : Finset (Fin 513) := {a, b}
      have hT1 : ∀ e ∈ T, 1 ≤ e.val := fun e he => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := b)) (by decide)
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' T hT1 hT3 (!maj') (fun _ => false)
        (xor cu (xor (xor cv (xor (!cy') false)) false)) fun x hx hj' hm => by
          rw [hjev x hx, hvev, (hsp' x hx).2 hj', hm a (by simp [T]), hm b (by simp [T])]
    · exfalso
      let T : Finset (Fin 513) := {a, b, K.coordOf y}
      have hT1 : ∀ e ∈ T, 1 ≤ e.val := fun e he => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl; exact ha1; exact hb1; exact (K.i1a_spec hy1A).1
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := K.coordOf y); omega)
      let f : Fin 513 → Bool := fun e => if e = K.coordOf y then K.cInOf y else false
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f
        (xor cu (xor (xor cv (xor (K.majOf y) (f b))) (f a))) fun x hx hm => by
          rw [hjev x hx, hvev, K.i1a_ctrl_in hy1A _ (by simpa [f] using hm (K.coordOf y) (by simp [T])), hm b (by simp [T]), hm a (by simp [T])]
    · exact hyU
  have hF1L_inj : Set.InjOn (y1L_p9 K) F_1L := by
    intro v₁ hv₁ v₂ hv₂ heq; by_contra hne
    obtain ⟨j₁, a₁, cu₁, _, hlm₁, ha1, _, hjev₁⟩ := K.fl_spec (Finset.mem_filter.mp hv₁).1
    obtain ⟨j₂, a₂, cu₂, _, hlm₂, ha2, _, hjev₂⟩ := K.fl_spec (Finset.mem_filter.mp hv₂).1
    have hjne : j₁ ≠ j₂ := fun h => hne (by rw [← hlm₁, ← hlm₂, h])
    obtain ⟨b₁, cv₁, hb1, _, hvev₁⟩ := y1L_p9_spec K (Finset.mem_filter.mp hv₁).2
    obtain ⟨b₂, cv₂, hb2, _, hvev₂⟩ := y1L_p9_spec K (Finset.mem_filter.mp hv₂).2
    apply no_pair_xor_list_p8 K.Cmat K.hCmat j₁ j₂ hjne (xor (xor cu₁ cv₁) (xor cu₂ cv₂)) [a₁, b₁, a₂, b₂]
      (fun d hd => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> assumption)
    intro x hx
    rw [hjev₁ x hx, hjev₂ x hx, hvev₁, hvev₂, heq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hxz : ∀ a b : Bool, b2z (xor a b) = b2z a + b2z b := fun a b => by cases a <;> cases b <;> decide
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp only [hxz]; ring_nf; rw [h2]; ring
  have hF1L_fib1 : ∀ e ∈ K.U, (F_1L.filter fun v => y1L_p9 K v = e).card ≤ 1 := fun e _ =>
    Finset.card_le_one.mpr fun v₁ h1 v₂ h2 =>
      hF1L_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
        ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
  -- 2. Classify every child of v ∈ F_0A:
  have hchild_spec : ∀ v ∈ F_0A, ∀ (y : Fin s) (cy majv : Bool),
      (K.leftChild v = y ∨ K.rightChild v = y) →
      (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate v) = majv) →
      (y ∈ K.S_1A ∧ K.majOf y = !cy) ∨
      (y ∈ P_spec_p9 K ∧ ∃ j' : Fin 256, K.gOut j' ∈ K.A_NN ∧
        ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy) ∨
      y ∈ K.U := by
    intro v hv y cy majv hy_ch hcy
    rcases Finset.mem_filter.mp hv with ⟨hvFL, hv0A⟩
    obtain ⟨j, a, cu, huL, hlm, ha1, hlt_vu, hjev⟩ := K.fl_spec hvFL
    have hsp0 := K.i0a_spec hv0A
    have hlt_yv : y.val < v.val := by rcases hy_ch with h | h <;> rw [← h]; exact hsp0.2.2.2.1; exact hsp0.2.2.2.2.1
    rcases K.gate_partition y with hyO | hy2L | hyFL | hy2A | hyZP | hy1A | hyU
    · exfalso; rw [K.hO_eq] at hyO; rcases Finset.mem_image.mp hyO with ⟨j', _, hyeq⟩
      have hjj' : j ≠ j' := fun h => by rw [h, hyeq] at hlt_vu; omega
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 (xor (K.neg j') cy) false (xor cu (xor majv false))
        fun x hx hj' hxa => by
          have htr' := K.htrace_out x hx j'; rw [hyeq, hj'] at htr'
          have hyc : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = cy := by
            rw [htr']; cases K.neg j' <;> cases cy <;> decide
          rw [hjev x hx, hcy _ hyc, hxa]
    · exfalso; obtain ⟨b, c, cb, hb1, hc1, hbc, _, _, hy_ev⟩ := K.i2l_spec hy2L
      let T : Finset (Fin 513) := {a, b, c}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
      have hex_f : ∃ f : Fin 513 → Bool, xor cb (xor (f b) (f c)) = cy := by
        refine ⟨fun d => if d = c then xor cb cy else false, ?_⟩
        simp only [hbc, ↓reduceIte]; cases cb <;> cases cy <;> decide
      obtain ⟨f, hf⟩ := hex_f
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (xor cu (xor majv (f a))) fun x hx hm => by
        have hyc : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = cy := by
          rw [hy_ev, hm b (by simp [T]), hm c (by simp [T]), hf]
        rw [hjev x hx, hcy _ hyc, hm a (by simp [T])]
    · exfalso; obtain ⟨j', d, cd, _, hlm', hd1, _, hy_ev⟩ := K.fl_spec hyFL
      have hjj' : j ≠ j' := fun h => by rw [← h, hlm] at hlm'; rw [hlm'] at hlt_yv; exact lt_irrefl _ hlt_yv
      let T : Finset (Fin 513) := {a, d}
      have hT1 : ∀ e ∈ T, 1 ≤ e.val := fun e he => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := d)) (by decide)
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' T hT1 hT3 (xor cd cy) (fun _ => false) (xor cu (xor majv false))
        fun x hx hj' hm => by
          have hvy := hy_ev x hx; rw [hj', hm d (by simp [T])] at hvy
          have hyc : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = cy := by
            have hs := xor_solve_p8 hvy; rw [hs]; cases cd <;> cases cy <;> decide
          rw [hjev x hx, hcy _ hyc, hm a (by simp [T])]
    · exfalso; obtain ⟨b, c, cb, cc, majy, hb1, hc1, hbc, _, _, hspy, hcb, _⟩ := K.i2a_spec hy2A
      let T : Finset (Fin 513) := {a, b, c}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
      have hex_f : ∃ f : Fin 513 → Bool, ∀ xb : Fin 513 → Bool, (∀ d ∈ T, xb d = f d) → K.P.trace xb (.gate y) = cy := by
        by_cases hmy : majy = cy
        · exact ⟨fun d => if d = b then cb else false, fun xb hm => (hcb xb (by simpa using hm b (by simp [T]))).trans hmy⟩
        · exact ⟨fun d => if d = b then !cb else if d = c then !cc else false, fun xb hm =>
            ((hspy xb).mpr ⟨by simpa using hm b (by simp [T]), by
              have hc' := hm c (by simp [T])
              by_cases hbc' : c = b
              · exfalso; exact hbc hbc'.symm
              · simpa [hbc'] using hc'⟩).trans (bool_eq_not_of_ne_p8 (Ne.symm hmy)).symm⟩
      obtain ⟨f, hf⟩ := hex_f
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (xor cu (xor majv (f a))) fun x hx hm => by
        rw [hjev x hx, hcy _ (hf _ hm), hm a (by simp [T])]
    · rcases Finset.mem_union.mp hyZP with hZ | hP
      · exfalso; rcases Finset.mem_image.mp hZ with ⟨u', hu'MN, rfl⟩
        obtain ⟨hmS', _, j', cz', maj', rfl, hamn'⟩ := K.amn_spec hu'MN
        have hjj' : j ≠ j' := fun h => by
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hu'MN).1).2; have hl := (Finset.mem_filter.mp huL).2.1
          rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
        by_cases hcz : cz' = cy
        · let T : Finset (Fin 513) := {a, K.coordOf (K.mMN (K.gOut j'))}
          have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl | rfl; exact ha1; exact (K.i1a_spec (Finset.mem_sdiff.mp hmS').1).1
          have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := K.coordOf (K.mMN (K.gOut j')))) (by decide)
          let f : Fin 513 → Bool := fun d => if d = K.coordOf (K.mMN (K.gOut j')) then K.cInOf (K.mMN (K.gOut j')) else false
          exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' T hT1 hT3 maj' f (xor cu (xor majv (f a)))
            fun x hx hj' hm => by
              have hzm := (hamn' x hx).2.2.2 (by simpa [f] using hm (K.coordOf (K.mMN (K.gOut j'))) (by simp [T])) hj'
              rw [hjev x hx, hcy _ (hzm.trans hcz), hm a (by simp [T])]
        · have hnot : (!cz') = cy := (bool_eq_not_of_ne_p8 (Ne.symm hcz)).symm
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 (!maj') false (xor cu (xor majv false))
            fun x hx hj' hxa => by rw [hjev x hx, hcy _ (((hamn' x hx).2.1 hj').trans hnot), hxa]
      · right; left
        rcases Finset.mem_biUnion.mp hP with ⟨u', hu'NN, hyu'⟩
        have hu'A := (Finset.mem_filter.mp hu'NN).1
        rcases Finset.mem_filter.mp hu'A with ⟨hu'O, _⟩; rw [K.hO_eq] at hu'O; rcases Finset.mem_image.mp hu'O with ⟨j', _, rfl⟩
        have hjj' : j ≠ j' := fun h => by
          have ha := (Finset.mem_filter.mp hu'A).2; have hl := (Finset.mem_filter.mp huL).2.1
          rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
        have hsp' := K.aout_canon hu'A
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyu'
        have hcy'_ex : ∃ cy' : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
            K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
            K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy' := by
          rcases hyu' with rfl | rfl
          · exact ⟨(andTypeTripleP8 (K.P.lines (K.gOut j')).op).1, fun x hx hm => ((hsp' x hx).1.mp hm).1⟩
          · exact ⟨(andTypeTripleP8 (K.P.lines (K.gOut j')).op).2.1, fun x hx hm => ((hsp' x hx).1.mp hm).2⟩
        obtain ⟨cy', hcy'⟩ := hcy'_ex
        have hceq : cy' = cy := by
          by_contra hnc; have hnot : (!cy') = cy := (bool_eq_not_of_ne_p8 (Ne.symm hnc)).symm
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 (!(K.majOutOf j')) false (xor cu (xor majv false))
            fun x hx hj' hxa => by rw [hjev x hx, hcy _ ((hcy' x hx hj').trans hnot), hxa]
        subst hceq
        have hy_pspec : y ∈ P_spec_p9 K := by
          by_contra hnP
          have hnotH : y ∉ K.H := fun hH => hnP (Finset.mem_union_left _ hH)
          have hu'hi : K.gOut j' ∈ K.A_NN_hi := Finset.mem_sdiff.mpr ⟨hu'NN, fun hE =>
            hnP (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K.gOut j', hE, by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hyu'⟩))⟩
          obtain ⟨j_eq, _, cz', hj'eq, hp', hsib', ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon hu'hi
          have hj_same : j' = j_eq := K.gOut_inj hj'eq
          subst hj_same
          obtain ⟨js, rfl, hjsj', hsps'⟩ := hsib' us hus hus_ne hus_rd
          have hjs_ne_j : j ≠ js := fun h => by
            have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hus).1).2; have hl := (Finset.mem_filter.mp huL).2.1
            rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
          have hy_leaf : y = K.leafNN (K.gOut j') := by
            rcases K.ann_star.2.2 (K.gOut j') hu'hi with ⟨hLH, _, _, _⟩ | ⟨hRH, _, hLnH, _⟩
            · rcases hyu' with rfl | rfl
              · exact absurd hLH hnotH
              · dsimp only [P8Ctx.leafNN]; split_ifs; rfl
            · rcases hyu' with rfl | rfl
              · dsimp only [P8Ctx.leafNN]; split_ifs; rfl
              · exact absurd hRH hnotH
          have hcz_eq : cz' = cy' := by
            by_contra hnc; have hnot : (!cz') = cy' := (bool_eq_not_of_ne_p8 (Ne.symm hnc)).symm
            exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 (!(K.majOutOf j')) false (xor cu (xor majv false))
              fun x hx hj' hxa => by
                have hz := ((hp' x hx).1.mp hj').2; rw [← hy_leaf] at hz
                rw [hjev x hx, hcy _ (hz.trans hnot), hxa]
          exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' js hjj' hjs_ne_j (Ne.symm hjsj') a ha1
            (K.majOutOf j') (!(K.majOutOf js)) false (xor cu (xor majv false)) fun x hx hm' hms hxa => by
              have hz := (hsps' x hx).2.2 hms hm'; rw [← hy_leaf, hcz_eq] at hz
              rw [hjev x hx, hcy _ hz, hxa]
        exact ⟨hy_pspec, j', hu'NN, hcy'⟩
    · left
      have hmy : K.majOf y = !cy := by
        apply bool_eq_not_of_ne_p8; intro heq
        let T : Finset (Fin 513) := {a, K.coordOf y}
        have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl; exact ha1; exact (K.i1a_spec hy1A).1
        have hT4 : T.card ≤ 4 := le_trans (Finset.card_le_two (a := a) (b := K.coordOf y)) (by decide)
        let f : Fin 513 → Bool := fun d => if d = K.coordOf y then K.cInOf y else false
        exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (xor cu (xor majv (f a))) fun x hx hm => by
          rw [hjev x hx, hcy _ ((K.i1a_ctrl_in hy1A _ (by simpa [f] using hm (K.coordOf y) (by simp [T]))).trans heq), hm a (by simp [T])]
      have hyS : y ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hy1A, fun hR => by
        obtain ⟨_, _, jM, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl (Finset.mem_union_right _ hR)
        have hjjM : j ≠ jM := fun h => by
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp huM).1).2; have hl := (Finset.mem_filter.mp huL).2.1
          rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
        let T : Finset (Fin 513) := {a, K.coordOf y}
        have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl; exact ha1; exact (K.i1a_spec hy1A).1
        have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := K.coordOf y)) (by decide)
        let f : Fin 513 → Bool := fun d => if d = K.coordOf y then !(K.cInOf y) else false
        exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j jM hjjM T hT1 hT3 majM f (xor cu (xor majv (f a)))
          fun x hx hmM hm => by
            have hy_v := (hM x hx).2 (by simpa [f] using hm (K.coordOf y) (by simp [T])) hmM
            rw [hmy, Bool.not_not] at hy_v; rw [hjev x hx, hcy _ hy_v, hm a (by simp [T])]⟩
      exact ⟨hyS, hmy⟩
    · exact Or.inr (Or.inr hyU)
  -- 3. FL_SS maps into K.P_opp:
  have hSS_opp : ∀ v ∈ FL_SS, minMaxPairP8 (K.leftChild v) (K.rightChild v) ∈ K.P_opp := by
    intro v hv; rcases Finset.mem_filter.mp hv with ⟨hv0A, hLS, hRS⟩
    obtain ⟨j, a, cu, _, _, ha1, _, hjev⟩ := K.fl_spec (Finset.mem_filter.mp hv0A).1
    have hsp0 := (K.i0a_spec_canon (Finset.mem_filter.mp hv0A).2).2.2.2.2.2
    have hneLR := (K.i0a_spec (Finset.mem_filter.mp hv0A).2).2.2.1
    set t := andTypeTripleP8 (K.P.lines v).op
    have hL1A := (Finset.mem_sdiff.mp hLS).1; have hR1A := (Finset.mem_sdiff.mp hRS).1
    have hmyL : K.majOf (K.leftChild v) = !t.1 := by
      rcases hchild_spec v hv0A (K.leftChild v) t.1 t.2.2 (Or.inl rfl) (i0_ctrl_p8 hsp0).1 with ⟨_, h⟩ | ⟨hP, _⟩ | hU
      · exact h
      · exfalso; have hN := (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (P_spec_p9_subset_PNN K hP))).1
        rcases Finset.mem_union.mp hN with h1L | h0
        · have ha := (Finset.mem_filter.mp hL1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
        · have c1 := (Finset.mem_filter.mp hL1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
      · exfalso; rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hU).1 with h1L | h0
        · have ha := (Finset.mem_filter.mp hL1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
        · have c1 := (Finset.mem_filter.mp hL1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
    have hmyR : K.majOf (K.rightChild v) = !t.2.1 := by
      rcases hchild_spec v hv0A (K.rightChild v) t.2.1 t.2.2 (Or.inr rfl) (i0_ctrl_p8 hsp0).2 with ⟨_, h⟩ | ⟨hP, _⟩ | hU
      · exact h
      · exfalso; have hN := (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (P_spec_p9_subset_PNN K hP))).1
        rcases Finset.mem_union.mp hN with h1L | h0
        · have ha := (Finset.mem_filter.mp hR1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
        · have c1 := (Finset.mem_filter.mp hR1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
      · exfalso; rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hU).1 with h1L | h0
        · have ha := (Finset.mem_filter.mp hR1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
        · have c1 := (Finset.mem_filter.mp hR1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
    have hceq : K.coordOf (K.leftChild v) = K.coordOf (K.rightChild v) := by
      by_contra hnc
      let T : Finset (Fin 513) := {a, K.coordOf (K.leftChild v), K.coordOf (K.rightChild v)}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl; exact ha1; exact (K.i1a_spec hL1A).1; exact (K.i1a_spec hR1A).1
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := K.coordOf (K.leftChild v)) (b := K.coordOf (K.rightChild v)); omega)
      let f : Fin 513 → Bool := fun d => if d = K.coordOf (K.leftChild v) then K.cInOf (K.leftChild v) else if d = K.coordOf (K.rightChild v) then K.cInOf (K.rightChild v) else false
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (xor cu (xor (!t.2.2) (f a))) fun x hx hm => by
        have hvL := (K.i1a_ctrl_in hL1A _ (by simpa [f] using hm (K.coordOf (K.leftChild v)) (by simp [T]))).trans hmyL
        have hvR := (K.i1a_ctrl_in hR1A _ (by simpa [f, Ne.symm hnc] using hm (K.coordOf (K.rightChild v)) (by simp [T]))).trans hmyR
        rw [hjev x hx, (hsp0 _).mpr ⟨hvL, hvR⟩, hm a (by simp [T])]
    have hpeq : K.cInOf (K.leftChild v) = !(K.cInOf (K.rightChild v)) := by
      apply bool_eq_not_of_ne_p8; intro hp
      let T : Finset (Fin 513) := {a, K.coordOf (K.leftChild v)}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl; exact ha1; exact (K.i1a_spec hL1A).1
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_le_two (a := a) (b := K.coordOf (K.leftChild v))) (by decide)
      let f : Fin 513 → Bool := fun d => if d = K.coordOf (K.leftChild v) then K.cInOf (K.leftChild v) else false
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (xor cu (xor (!t.2.2) (f a))) fun x hx hm => by
        have hxL : encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.leftChild v)) = K.cInOf (K.leftChild v) := by
          simpa [f] using hm (K.coordOf (K.leftChild v)) (by simp [T])
        have hvL := (K.i1a_ctrl_in hL1A _ hxL).trans hmyL
        have hvR := (K.i1a_ctrl_in hR1A _ (by rw [← hceq, ← hp]; exact hxL)).trans hmyR
        rw [hjev x hx, (hsp0 _).mpr ⟨hvL, hvR⟩, hm a (by simp [T])]
    have hne_p : K.cInOf (K.leftChild v) ≠ K.cInOf (K.rightChild v) := by
      rw [hpeq]; cases K.cInOf (K.rightChild v) <;> decide
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, minMaxPairP8_lt hneLR, ?_, ?_⟩
    · unfold minMaxPairP8; split_ifs <;> exact ⟨‹_›, ‹_›⟩
    · unfold minMaxPairP8; split_ifs; exact hceq; exact hceq.symm
    · unfold minMaxPairP8; split_ifs; exact hne_p; exact Ne.symm hne_p
  -- 4. FL_SU and FL_PU specs & per-e bounds:
  have hPU_spec : ∀ v ∈ FL_PU, K.eUOf v ∈ K.U ∧ K.yUOf v ∈ P_spec_p9 K ∧
      ∃ (j' : Fin 256) (cy majv : Bool), K.gOut j' ∈ K.A_NN ∧
        (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.yUOf v)) = !cy) ∧
        (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate v) = !majv ↔
          (K.P.trace xb (.gate (K.eUOf v)) = !(K.ceUOf v) ∧ K.P.trace xb (.gate (K.yUOf v)) = !cy)) := by
    intro v hv; rcases Finset.mem_sdiff.mp hv with ⟨hvR, hnSU⟩
    rcases Finset.mem_sdiff.mp hvR with ⟨hv0A, hnSSUU⟩
    have hnSS : v ∉ FL_SS := fun h => hnSSUU (Finset.mem_union_left _ h)
    have hnUU : v ∉ FL_UU := fun h => hnSSUU (Finset.mem_union_right _ h)
    obtain ⟨j, a, cu, huL, _, ha1, _, hjev⟩ := K.fl_spec (Finset.mem_filter.mp hv0A).1
    have hsp0 := (K.i0a_spec_canon (Finset.mem_filter.mp hv0A).2).2.2.2.2.2
    set t := andTypeTripleP8 (K.P.lines v).op
    have hLsp := hchild_spec v hv0A (K.leftChild v) t.1 t.2.2 (Or.inl rfl) (i0_ctrl_p8 hsp0).1
    have hRsp := hchild_spec v hv0A (K.rightChild v) t.2.1 t.2.2 (Or.inr rfl) (i0_ctrl_p8 hsp0).2
    have hkill_PS : ∀ (yP yS : Fin s) (cP cS : Bool) (j' : Fin 256),
        K.gOut j' ∈ K.A_NN → yS ∈ K.S_1A → K.majOf yS = !cS →
        (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yP) = !cP) →
        (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate v) = !t.2.2 ↔
          (K.P.trace xb (.gate yP) = !cP ∧ K.P.trace xb (.gate yS) = !cS)) → False := by
      intro yP yS cP cS j' hj'NN hyS hmyS hfj' hsp
      have hjj' : j ≠ j' := fun h => by
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hj'NN).1).2; have hl := (Finset.mem_filter.mp huL).2.1
        rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
      let T : Finset (Fin 513) := {a, K.coordOf yS}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl; exact ha1; exact (K.i1a_spec (Finset.mem_sdiff.mp hyS).1).1
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := K.coordOf yS)) (by decide)
      let f : Fin 513 → Bool := fun d => if d = K.coordOf yS then K.cInOf yS else false
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' T hT1 hT3 (!(K.majOutOf j')) f (xor cu (xor (!t.2.2) (f a)))
        fun x hx hj' hm => by
          have hv_m := (hsp _).mpr ⟨hfj' x hx hj', (K.i1a_ctrl_in (Finset.mem_sdiff.mp hyS).1 _ (by simpa [f] using hm (K.coordOf yS) (by simp [T]))).trans hmyS⟩
          rw [hjev x hx, hv_m, hm a (by simp [T])]
    have hkill_PP : ∀ (j₁' j₂' : Fin 256), K.gOut j₁' ∈ K.A_NN → K.gOut j₂' ∈ K.A_NN →
        (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁' = !(K.majOutOf j₁') →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild v)) = !t.1) →
        (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂' = !(K.majOutOf j₂') →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild v)) = !t.2.1) → False := by
      intro j₁' j₂' h1NN h2NN hf1 hf2
      have hj1 : j ≠ j₁' := fun h => by
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp h1NN).1).2; have hl := (Finset.mem_filter.mp huL).2.1
        rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
      have hj2 : j ≠ j₂' := fun h => by
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp h2NN).1).2; have hl := (Finset.mem_filter.mp huL).2.1
        rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
      by_cases h12 : j₁' = j₂'
      · subst h12
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j₁' hj1 a ha1 (!(K.majOutOf j₁')) false (xor cu (xor (!t.2.2) false))
          fun x hx hm1 hxa => by rw [hjev x hx, (hsp0 _).mpr ⟨hf1 x hx hm1, hf2 x hx hm1⟩, hxa]
      · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j₁' j₂' hj1 hj2 h12 a ha1 (!(K.majOutOf j₁')) (!(K.majOutOf j₂')) false (xor cu (xor (!t.2.2) false))
          fun x hx hm1 hm2 hxa => by rw [hjev x hx, (hsp0 _).mpr ⟨hf1 x hx hm1, hf2 x hx hm2⟩, hxa]
    have hnotU_P : ∀ y ∈ P_spec_p9 K, y ∉ K.U := fun y hy hU =>
      (Finset.mem_sdiff.mp hU).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (P_spec_p9_subset_PNN K hy)))
    rcases hLsp with ⟨hLS, hmyL⟩ | ⟨hLP, jL', hjL'NN, hfL⟩ | hLU
    · rcases hRsp with ⟨hRS, _⟩ | ⟨_, jR', hjR'NN, hfR⟩ | hRU
      · exact absurd (Finset.mem_filter.mpr ⟨hv0A, hLS, hRS⟩) hnSS
      · exact absurd (hkill_PS (K.rightChild v) (K.leftChild v) t.2.1 t.1 jR' hjR'NN hLS hmyL hfR fun xb => (hsp0 xb).trans and_comm) False.elim
      · exfalso
        have hLnU : K.leftChild v ∉ K.U := fun hU => by
          have h1A := (Finset.mem_sdiff.mp hLS).1; have ha := (Finset.mem_filter.mp h1A).2.2; have c1 := (Finset.mem_filter.mp h1A).2.1
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hU).1 with h1L | h0
          · unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have c0' := (Finset.mem_filter.mp h0).2; omega
        exact hnSU (Finset.mem_filter.mpr ⟨hvR, by simp only [P8Ctx.yUOf, hLnU, ↓reduceIte]; exact hLS⟩)
    · rcases hRsp with ⟨hRS, hmyR⟩ | ⟨_, jR', hjR'NN, hfR⟩ | hRU
      · exact absurd (hkill_PS (K.leftChild v) (K.rightChild v) t.1 t.2.1 jL' hjL'NN hRS hmyR hfL hsp0) False.elim
      · exact absurd (hkill_PP jL' jR' hjL'NN hjR'NN hfL hfR) False.elim
      · have hLnU := hnotU_P _ hLP
        refine ⟨by simp [P8Ctx.eUOf, hLnU, hRU], by simp only [P8Ctx.yUOf, hLnU, ↓reduceIte]; exact hLP, jL', t.1, t.2.2, hjL'NN,
          by simp only [P8Ctx.yUOf, hLnU, ↓reduceIte]; exact hfL, fun xb => by
            simp only [P8Ctx.eUOf, P8Ctx.yUOf, P8Ctx.ceUOf, hLnU, ↓reduceIte]; exact (hsp0 xb).trans and_comm⟩
    · rcases hRsp with ⟨hRS, _⟩ | ⟨hRP, jR', hjR'NN, hfR⟩ | hRU
      · exact absurd (Finset.mem_filter.mpr ⟨hvR, by simp only [P8Ctx.yUOf, hLU, ↓reduceIte]; exact hRS⟩) hnSU
      · refine ⟨by simp [P8Ctx.eUOf, hLU], by simp only [P8Ctx.yUOf, hLU, ↓reduceIte]; exact hRP, jR', t.2.1, t.2.2, hjR'NN,
          by simp only [P8Ctx.yUOf, hLU, ↓reduceIte]; exact hfR, fun xb => by
            simp only [P8Ctx.eUOf, P8Ctx.yUOf, P8Ctx.ceUOf, hLU, ↓reduceIte]; exact hsp0 xb⟩
      · exact absurd (Finset.mem_filter.mpr ⟨hv0A, hLU, hRU⟩) hnUU
  have hSU_spec : ∀ v ∈ FL_SU, K.eUOf v ∈ K.U ∧ K.yUOf v ∈ K.S_1A ∧
      ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate v) = !(andTypeTripleP8 (K.P.lines v).op).2.2 ↔
        (K.P.trace xb (.gate (K.eUOf v)) = !(K.ceUOf v) ∧ K.P.trace xb (.gate (K.yUOf v)) = K.majOf (K.yUOf v)) := by
    intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvR, hyS⟩
    rcases Finset.mem_sdiff.mp hvR with ⟨hv0A, hnSSUU⟩
    have hnSS : v ∉ FL_SS := fun h => hnSSUU (Finset.mem_union_left _ h)
    have hsp0 := (K.i0a_spec_canon (Finset.mem_filter.mp hv0A).2).2.2.2.2.2
    set t := andTypeTripleP8 (K.P.lines v).op
    have hnotU_S : ∀ y ∈ K.S_1A, y ∉ K.U := fun y hy hU => by
      have h1A := (Finset.mem_sdiff.mp hy).1; have ha := (Finset.mem_filter.mp h1A).2.2; have c1 := (Finset.mem_filter.mp h1A).2.1
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hU).1 with h1L | h0
      · unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
      · have c0' := (Finset.mem_filter.mp h0).2; omega
    by_cases hLU : K.leftChild v ∈ K.U
    · simp only [P8Ctx.yUOf, hLU, ↓reduceIte] at hyS
      have hmyR : K.majOf (K.rightChild v) = !t.2.1 := by
        rcases hchild_spec v hv0A (K.rightChild v) t.2.1 t.2.2 (Or.inr rfl) (i0_ctrl_p8 hsp0).2 with ⟨_, h⟩ | ⟨hP, _⟩ | hU
        · exact h
        · exfalso; have h1A := (Finset.mem_sdiff.mp hyS).1
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (P_spec_p9_subset_PNN K hP))).1 with h1L | h0
          · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have c1 := (Finset.mem_filter.mp h1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
        · exact absurd hU (hnotU_S _ hyS)
      refine ⟨by simp [P8Ctx.eUOf, hLU], by simp only [P8Ctx.yUOf, hLU, ↓reduceIte]; exact hyS, fun xb => ?_⟩
      simp only [P8Ctx.eUOf, P8Ctx.yUOf, P8Ctx.ceUOf, hLU, ↓reduceIte]; rw [hmyR]; exact hsp0 xb
    · simp only [P8Ctx.yUOf, hLU, ↓reduceIte] at hyS
      have hRU : K.rightChild v ∈ K.U := by
        rcases hchild_spec v hv0A (K.rightChild v) t.2.1 t.2.2 (Or.inr rfl) (i0_ctrl_p8 hsp0).2 with ⟨hRS, _⟩ | ⟨_, jR', hjR'NN, hfR⟩ | hRU
        · exact absurd (Finset.mem_filter.mpr ⟨hv0A, hyS, hRS⟩) hnSS
        · exfalso
          obtain ⟨j, a, cu, huL, _, ha1, _, hjev⟩ := K.fl_spec (Finset.mem_filter.mp hv0A).1
          have hmyL : K.majOf (K.leftChild v) = !t.1 := by
            rcases hchild_spec v hv0A (K.leftChild v) t.1 t.2.2 (Or.inl rfl) (i0_ctrl_p8 hsp0).1 with ⟨_, h⟩ | ⟨hP, _⟩ | hU
            · exact h
            · exfalso; have h1A := (Finset.mem_sdiff.mp hyS).1
              rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (P_spec_p9_subset_PNN K hP))).1 with h1L | h0
              · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
              · have c1 := (Finset.mem_filter.mp h1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
            · exact absurd hU hLU
          have hjj' : j ≠ jR' := fun h => by
            have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hjR'NN).1).2; have hl := (Finset.mem_filter.mp huL).2.1
            rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
          let T : Finset (Fin 513) := {a, K.coordOf (K.leftChild v)}
          have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl | rfl; exact ha1; exact (K.i1a_spec (Finset.mem_sdiff.mp hyS).1).1
          have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := K.coordOf (K.leftChild v))) (by decide)
          let f : Fin 513 → Bool := fun d => if d = K.coordOf (K.leftChild v) then K.cInOf (K.leftChild v) else false
          exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j jR' hjj' T hT1 hT3 (!(K.majOutOf jR')) f (xor cu (xor (!t.2.2) (f a)))
            fun x hx hj' hm => by
              have hv_m := (hsp0 _).mpr ⟨(K.i1a_ctrl_in (Finset.mem_sdiff.mp hyS).1 _ (by simpa [f] using hm (K.coordOf (K.leftChild v)) (by simp [T]))).trans hmyL, hfR x hx hj'⟩
              rw [hjev x hx, hv_m, hm a (by simp [T])]
        · exact hRU
      have hmyL : K.majOf (K.leftChild v) = !t.1 := by
        rcases hchild_spec v hv0A (K.leftChild v) t.1 t.2.2 (Or.inl rfl) (i0_ctrl_p8 hsp0).1 with ⟨_, h⟩ | ⟨hP, _⟩ | hU
        · exact h
        · exfalso; have h1A := (Finset.mem_sdiff.mp hyS).1
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (P_spec_p9_subset_PNN K hP))).1 with h1L | h0
          · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have c1 := (Finset.mem_filter.mp h1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
        · exact absurd hU hLU
      refine ⟨by simp [P8Ctx.eUOf, hLU, hRU], by simp only [P8Ctx.yUOf, hLU, ↓reduceIte]; exact hyS, fun xb => ?_⟩
      simp only [P8Ctx.eUOf, P8Ctx.yUOf, P8Ctx.ceUOf, hLU, ↓reduceIte]; rw [hmyL]; exact (hsp0 xb).trans and_comm
  have hSUPU_mem : ∀ v ∈ FL_SU ∪ FL_PU, v ∈ F_0A ∧ K.eUOf v ∈ K.U := fun v hv => by
    rcases Finset.mem_union.mp hv with hSU | hPU
    · exact ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hSU).1).1, (hSU_spec v hSU).1⟩
    · exact ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hPU).1).1, (hPU_spec v hPU).1⟩
  have hSU_inj : Set.InjOn K.eUOf FL_SU := by
    intro v₁ hv₁ v₂ hv₂ heq; by_contra hne
    have hv₁0A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₁).1).1
    have hv₂0A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₂).1).1
    have h1 := hSU_spec v₁ hv₁; have h2 := hSU_spec v₂ hv₂
    set m₁ := (andTypeTripleP8 (K.P.lines v₁).op).2.2
    set m₂ := (andTypeTripleP8 (K.P.lines v₂).op).2.2
    by_cases hce : K.ceUOf v₁ = K.ceUOf v₂
    · obtain ⟨j₁, a₁, cu₁, _, hlm₁, ha1, _, hev₁⟩ := K.fl_spec (Finset.mem_filter.mp hv₁0A).1
      obtain ⟨j₂, a₂, cu₂, _, hlm₂, ha2, _, hev₂⟩ := K.fl_spec (Finset.mem_filter.mp hv₂0A).1
      have hjne : j₁ ≠ j₂ := fun h => hne (by rw [← hlm₁, ← hlm₂, h])
      have hy₂1A := (Finset.mem_sdiff.mp h2.2.1).1
      let T : Finset (Fin 513) := {a₁, a₂, K.coordOf (K.yUOf v₂)}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl; exact ha1; exact ha2; exact (K.i1a_spec hy₂1A).1
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := a₂) (b := K.coordOf (K.yUOf v₂)); omega)
      let f : Fin 513 → Bool := fun d => if d = K.coordOf (K.yUOf v₂) then K.cInOf (K.yUOf v₂) else false
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) T hT1 hT3 (xor cu₁ (xor (!m₁) (f a₁))) f (xor cu₂ (xor (!m₂) (f a₂)))
        fun x hx hj1 hm => by
          have hv1 := hev₁ x hx; rw [hj1, hm a₁ (by simp [T])] at hv1
          have hvm1 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁) = !m₁ := by
            have hs := xor_solve_p8 hv1; rw [hs]; generalize f a₁ = fa1; cases cu₁ <;> cases m₁ <;> cases fa1 <;> decide
          have hev_e : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.eUOf v₂)) = !(K.ceUOf v₂) := by
            rw [← heq, ← hce]; exact ((h1.2.2 _).mp hvm1).1
          have hyv2 := K.i1a_ctrl_in hy₂1A _ (by simpa [f] using hm (K.coordOf (K.yUOf v₂)) (by simp [T]))
          have hvm2 := (h2.2.2 _).mpr ⟨hev_e, hyv2⟩
          rw [hev₂ x hx, hvm2, hm a₂ (by simp [T])]
    · exact p9_f0a_no_opp_shared K hv₁0A hv₂0A hne hce
        (fun xb h => ((h1.2.2 xb).mp h).1) (fun xb h => by
          by_contra hnm; have h' := ((h2.2.2 xb).mp (bool_eq_not_of_ne_p8 hnm)).1
          rw [← heq, h] at h'; generalize K.ceUOf v₂ = ce at h'; cases ce <;> cases h')
  have hSU_fib1 : ∀ e ∈ K.U, (FL_SU.filter fun v => K.eUOf v = e).card ≤ 1 := fun e _ =>
    Finset.card_le_one.mpr fun v₁ h1 v₂ h2 =>
      hSU_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
        ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
  have hPU_fib : ∀ e ∈ K.U, (FL_PU.filter fun v => K.eUOf v = e).card ≤ 2 * K.E_iso.card + K.H.card := by
    intro e _
    have hle : (FL_PU.filter fun v => K.eUOf v = e).card ≤ (P_spec_p9 K).card := by
      refine Finset.card_le_card_of_injOn K.yUOf (fun v hv => (hPU_spec v (Finset.mem_filter.mp hv).1).2.1) ?_
      intro v₁ hv₁ v₂ hv₂ hy_eq; by_contra hne
      rcases Finset.mem_filter.mp hv₁ with ⟨hv1PU, he1⟩
      rcases Finset.mem_filter.mp hv₂ with ⟨hv2PU, he2⟩
      have he_eq : K.eUOf v₁ = K.eUOf v₂ := he1.trans he2.symm
      have hv₁0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv1PU).1).1
      have hv₂0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv2PU).1).1
      obtain ⟨_, _, j₁', cy₁, m₁, hj1NN, hf₁', hsp₁⟩ := hPU_spec v₁ hv1PU
      obtain ⟨_, _, _, cy₂, m₂, _, _, hsp₂⟩ := hPU_spec v₂ hv2PU
      by_cases hcy : cy₁ = cy₂
      · by_cases hce : K.ceUOf v₁ = K.ceUOf v₂
        · exact p9_f0a_no_same_min K hv₁0A hv₂0A hne fun xb => by rw [hsp₁ xb, hsp₂ xb, he_eq, hy_eq, hce, hcy]
        · exact p9_f0a_no_opp_shared K hv₁0A hv₂0A hne hce
            (fun xb h => ((hsp₁ xb).mp h).1) (fun xb h => by
              by_contra hnm; have h' := ((hsp₂ xb).mp (bool_eq_not_of_ne_p8 hnm)).1
              rw [← he_eq, h] at h'; generalize K.ceUOf v₂ = ce at h'; cases ce <;> cases h')
      · have hnot : (!cy₁) = cy₂ := (bool_eq_not_of_ne_p8 (Ne.symm hcy)).symm
        obtain ⟨j₂, a₂, cu₂, hu2L, _, ha2, _, hev₂⟩ := K.fl_spec (Finset.mem_filter.mp hv₂0A).1
        have hj21' : j₂ ≠ j₁' := fun h => by
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hj1NN).1).2; have hl := (Finset.mem_filter.mp hu2L).2.1
          rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁' hj21' a₂ ha2 (!(K.majOutOf j₁')) false (xor cu₂ (xor m₂ false))
          fun x hx hm1' hxa => by
            have hyv : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.yUOf v₂)) = cy₂ := by
              rw [← hy_eq]; exact (hf₁' x hx hm1').trans hnot
            have hvm2 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₂) = m₂ := by
              by_contra hnm; have h' := ((hsp₂ _).mp (bool_eq_not_of_ne_p8 hnm)).2
              rw [hyv] at h'; cases cy₂ <;> cases h'
            rw [hev₂ x hx, hvm2, hxa]
    exact le_trans hle (P_spec_p9_card_le K)
  exact ⟨hF_part, hF1L_memU, hF1L_fib1, hSS_opp, hSUPU_mem, hSU_fib1, hPU_fib⟩

/-! ### 3B. Unified Per-`e ∈ K.U` Cross-Bucket Exclusivity (`w(e) ≤ max(10, 6+4K1)` / `max(10, 10+4K1+2K2)`) -/

private theorem p9_i0a_eU_spec {s : ℕ} (K : P8Ctx s) {z e : Fin s}
    (hz0A : z ∈ K.I_0A) (he : K.eUOf z = e) :
    let m := (andTypeTripleP8 (K.P.lines z).op).2.2
    (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate e) = K.ceUOf z → K.P.trace xb (.gate z) = m) ∧
    (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate z) = !m → K.P.trace xb (.gate e) = !(K.ceUOf z)) := by
  have hsp := (K.i0a_spec_canon hz0A).2.2.2.2.2
  dsimp only [P8Ctx.eUOf, P8Ctx.ceUOf] at he ⊢
  split_ifs at he ⊢
  · rw [← he]; exact ⟨(i0_ctrl_p8 hsp).1, fun xb h => ((hsp xb).mp h).1⟩
  · rw [← he]; exact ⟨(i0_ctrl_p8 hsp).2, fun xb h => ((hsp xb).mp h).2⟩

/-- Any `v ∈ F_0A` hitting `e` kills every `uM ∈ A_MN_0A` hitting `e` with opposite polarity `ceUOf`. -/
private theorem p9_f0a_kills_be0_opp_e {s : ℕ} (K : P8Ctx s) {v uM e : Fin s}
    (hv0A : v ∈ K.F_L.filter fun x => x ∈ K.I_0A) (huM0A : uM ∈ K.A_MN_0A)
    (heF : K.eUOf v = e) (heM : K.eUOf (K.zMN uM) = e)
    (hce : K.ceUOf (K.zMN uM) = !(K.ceUOf v)) : False := by
  obtain ⟨jF, aF, cuF, huFL, _, haF1, _, hevF⟩ := K.fl_spec (Finset.mem_filter.mp hv0A).1
  obtain ⟨hmS, _, jM, czM, majM, rfl, hamn⟩ := K.amn_spec (Finset.mem_filter.mp huM0A).1
  have hjMF : jM ≠ jF := fun h => by
    have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp huM0A).1).1).2
    have hl := (Finset.mem_filter.mp huFL).2.1
    rw [h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
  have hF_imp := (p9_i0a_eU_spec K (Finset.mem_filter.mp hv0A).2 heF).2
  have hM_ctrl := (p9_i0a_eU_spec K (Finset.mem_filter.mp huM0A).2 heM).1
  set mF := (andTypeTripleP8 (K.P.lines v).op).2.2
  set mM := (andTypeTripleP8 (K.P.lines (K.zMN (K.gOut jM))).op).2.2
  set aM := K.coordOf (K.mMN (K.gOut jM))
  have haM1 : 1 ≤ aM.val := (K.i1a_spec (Finset.mem_sdiff.mp hmS).1).1
  let T : Finset (Fin 513) := {aF, aM}
  have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> assumption
  have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := aF) (b := aM)) (by decide)
  let f : Fin 513 → Bool := fun d => if d = aM then K.cInOf (K.mMN (K.gOut jM)) else false
  have hforce_zM : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jF = xor cuF (xor (!mF) (f aF)) →
      (∀ d ∈ T, encodeSecpPoint (x • Secp256k1.gen) d = f d) →
      K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut jM))) = mM := by
    intro x hx hjF hm
    have hv := hevF x hx; rw [hjF, hm aF (by simp [T])] at hv
    have hvm : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !mF := by
      have hs := xor_solve_p8 hv; rw [hs]; generalize f aF = fa; cases cuF <;> cases mF <;> cases fa <;> decide
    exact hM_ctrl _ ((hF_imp _ hvm).trans hce.symm)
  by_cases hPM : mM = czM
  · exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat jM jF hjMF T hT1 hT3
      (xor cuF (xor (!mF) (f aF))) f majM fun x hx hjF hm =>
      (hamn x hx).1 ((hforce_zM x hx hjF hm).trans hPM)
  · have hNM : mM = !czM := bool_eq_not_of_ne_p8 hPM
    exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat jM jF hjMF T hT1 hT3
      (xor cuF (xor (!mF) (f aF))) f (!majM) fun x hx hjF hm =>
      (hamn x hx).2.2.1 (by simpa [f] using hm aM (by simp [T])) ((hforce_zM x hx hjF hm).trans hNM)

/-- Unified Kill Lemma 1: any `(j_src, T_src)` (`|T_src| ≤ 2`) that can force `e = ceUOf v` kills
every `v ∈ F_0A` hitting `e` (provided `j_src ≠ j_F`). -/
private theorem p9_forcer_kills_fl0a {s : ℕ} (K : P8Ctx s) {v e : Fin s}
    (hv0A : v ∈ K.F_L.filter fun x => x ∈ K.I_0A) (heF : K.eUOf v = e)
    (j_src : Fin 256) (T_src : Finset (Fin 513)) (b_src : Bool) (f_src : Fin 513 → Bool)
    (hT1 : ∀ d ∈ T_src, 1 ≤ d.val) (hT2 : T_src.card ≤ 2)
    (hne_F : ∀ jF : Fin 256, K.lmixChild (K.gOut jF) = v → K.gOut jF ∈ K.L_mix → j_src ≠ jF)
    (hforce : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_src = b_src →
      (∀ d ∈ T_src, encodeSecpPoint (x • Secp256k1.gen) d = f_src d) →
      K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = K.ceUOf v) : False := by
  obtain ⟨jF, aF, cuF, huFL, hlmF, haF1, _, hevF⟩ := K.fl_spec (Finset.mem_filter.mp hv0A).1
  have hne := Ne.symm (hne_F jF hlmF huFL)
  have hF_ctrl := (p9_i0a_eU_spec K (Finset.mem_filter.mp hv0A).2 heF).1
  set mF := (andTypeTripleP8 (K.P.lines v).op).2.2
  let T : Finset (Fin 513) := insert aF T_src
  have hT1' : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
    rcases Finset.mem_insert.mp hd with rfl | h; exact haF1; exact hT1 d h
  have hT3 : T.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (by omega)
  let f : Fin 513 → Bool := fun d => if d ∈ T_src then f_src d else false
  exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat jF j_src hne T hT1' hT3
    b_src f (xor cuF (xor mF (f aF))) fun x hx hbs hm => by
      have hev := hforce x hx hbs fun d hd => by
        have h1 := hm d (Finset.mem_insert_of_mem hd); simpa [f, hd] using h1
      rw [hevF x hx, hF_ctrl _ hev, hm aF (Finset.mem_insert_self _ _)]

/-- Unified Kill Lemma 2: any 1-coord `(j_src, d_src)` that forces `e = ceUOf (leafNN uL)` kills
every `uL ∈ A_NN_hi_0A` hitting `e` (provided `j_src ≠ j_L`, and `j_src = js → b_src = !majOutOf js`). -/
private theorem p9_forcer1_kills_le0 {s : ℕ} (K : P8Ctx s) {uL e : Fin s}
    (huL0A : uL ∈ K.A_NN_hi_0A) (heL : K.eUOf (K.leafNN uL) = e)
    (j_src : Fin 256) (d_src : Fin 513) (b_src x_src : Bool)
    (hd1 : 1 ≤ d_src.val) (hne_L : K.gOut j_src ≠ uL)
    (hsib_compat : K.gOut j_src ∈ K.A_NN → b_src = !(K.majOutOf j_src))
    (hforce : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_src = b_src →
      encodeSecpPoint (x • Secp256k1.gen) d_src = x_src →
      K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = K.ceUOf (K.leafNN uL)) : False := by
  obtain ⟨jL, _, czL, rfl, hpairL, hsibL, ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon (Finset.mem_filter.mp huL0A).1
  obtain ⟨js, rfl, hjsj, hsps⟩ := hsibL us hus hus_ne hus_rd
  have hjne : jL ≠ j_src := fun h => hne_L (congrArg K.gOut h.symm)
  have hL_ctrl := (p9_i0a_eU_spec K (Finset.mem_filter.mp huL0A).2 heL).1
  set mL := (andTypeTripleP8 (K.P.lines (K.leafNN (K.gOut jL))).op).2.2
  by_cases hPL : mL = czL
  · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat jL j_src hjne d_src hd1 b_src x_src (K.majOutOf jL)
      fun x hx hbs hxd => (hpairL x hx).2.2 ((hL_ctrl _ (hforce x hx hbs hxd)).trans hPL)
  · have hNL : mL = !czL := bool_eq_not_of_ne_p8 hPL
    by_cases hjs_src : j_src = js
    · subst hjs_src
      have hbeq : b_src = !(K.majOutOf j_src) := hsib_compat hus
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat jL j_src hjne d_src hd1 b_src x_src (!(K.majOutOf jL))
        fun x hx hbs hxd => (hsps x hx).2.1 (hbeq ▸ hbs) ((hL_ctrl _ (hforce x hx hbs hxd)).trans hNL)
    · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat jL j_src js hjne (Ne.symm hjsj) hjs_src
        d_src hd1 b_src (!(K.majOutOf js)) x_src (!(K.majOutOf jL))
        fun x hx hbs hms hxd => (hsps x hx).2.1 hms ((hL_ctrl _ (hforce x hx hbs hxd)).trans hNL)

/-- `A_MN_1L_U(e)` and `A_NN_hi_1L(e)` cannot both hit the same `e ∈ K.U`. -/
private theorem p9_amn1l_ann1l_same_e_false {s : ℕ} (K : P8Ctx s) {u₁ u₂ e : Fin s}
    (hu₁ : u₁ ∈ K.A_MN.filter fun u => K.zMN u ∈ K.I_1L)
    (hu₂ : u₂ ∈ K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_1L)
    (he₁ : y1L_p9 K (K.zMN u₁) = e) (he₂ : y1L_p9 K (K.leafNN u₂) = e) : False := by
  rcases Finset.mem_filter.mp hu₁ with ⟨hu1MN, hz1_1L⟩
  rcases Finset.mem_filter.mp hu₂ with ⟨hu2hi, hz2_1L⟩
  obtain ⟨_, _, j₁, cz₁, maj₁, rfl, hamn₁⟩ := K.amn_spec hu1MN
  obtain ⟨j₂, _, cz₂, rfl, hp₂, hsib₂, ⟨us₂, hus₂, hus2_ne, hus2_rd⟩⟩ := K.ann_hi_canon hu2hi
  obtain ⟨js₂, rfl, hjs2_2, hsps₂⟩ := hsib₂ us₂ hus₂ hus2_ne hus2_rd
  have hMN_ne_NN : ∀ (jm jn : Fin 256), K.gOut jm ∈ K.A_MN → K.gOut jn ∈ K.A_NN → jm ≠ jn := fun jm jn hm hn heq => by
    rw [heq] at hm; rcases (Finset.mem_filter.mp hm).2 with ⟨hL, _⟩ | ⟨_, hR⟩
    · exact (Finset.mem_filter.mp hn).2.1 hL
    · exact (Finset.mem_filter.mp hn).2.2 hR
  have hjne : j₁ ≠ j₂ := hMN_ne_NN j₁ j₂ hu1MN (Finset.mem_sdiff.mp hu2hi).1
  have hj1s : j₁ ≠ js₂ := hMN_ne_NN j₁ js₂ hu1MN hus₂
  obtain ⟨b₁, c₁, hb1, _, hz1_ev⟩ := y1L_p9_spec K hz1_1L
  obtain ⟨b₂, c₂, hb2, _, hz2_ev⟩ := y1L_p9_spec K hz2_1L
  have heq : y1L_p9 K (K.zMN (K.gOut j₁)) = y1L_p9 K (K.leafNN (K.gOut j₂)) := he₁.trans he₂.symm
  by_cases hb12 : b₁ = b₂
  · by_cases hpol : xor c₁ (xor c₂ (!cz₁)) = cz₂
    · obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne (!maj₁) (!(K.majOutOf j₂))
      have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
      have hz1v := (hamn₁ _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])
      rw [hz1_ev] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
      have hz2v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₂))) = cz₂ := by
        rw [hz2_ev, ← heq, hy1, hb12]
        generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) b₂ = xb
        cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> cases xb <;> first | rfl | cases hpol
      have hf := (hp₂ _ hne0).2.2 hz2v
      rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2] at hf; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hf <;> cases hf
    · have hpol' : xor c₁ (xor c₂ (!cz₁)) = !cz₂ := bool_eq_not_of_ne_p8 hpol
      obtain ⟨k, hlo, hhi, hk1, hk2, hks⟩ := all8_output_triple_p8 j₁ j₂ js₂ hjne hj1s (Ne.symm hjs2_2)
        (!maj₁) (K.majOutOf j₂) (!(K.majOutOf js₂))
      have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
      have hz1v := (hamn₁ _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])
      rw [hz1_ev] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
      have hz2v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₂))) = !cz₂ := by
        rw [hz2_ev, ← heq, hy1, hb12]
        generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) b₂ = xb
        cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> cases xb <;> first | rfl | cases hpol'
      have hf := (hsps₂ _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi js₂, hks]) hz2v
      rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2] at hf; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hf <;> cases hf
  · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) b₁ b₂ hb1 hb2 hb12
      (!maj₁) false (xor c₁ (xor c₂ (xor (!cz₁) cz₂))) (K.majOutOf j₂) fun x hx hm1 hx1 hx2 => (hp₂ x hx).2.2 (by
        have hz1v := (hamn₁ x hx).2.1 hm1; rw [hz1_ev, hx1] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
        rw [hz2_ev, ← heq, hy1, hx2]; cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> decide)

/-- **Joint Per-`e ∈ K.U` Cross-Bucket Weight Cap:**
For EVERY `e ∈ K.U`, the weighted sum of all `9` `U`-incident gate families hitting `e` is bounded by
`if K.H.card = 0 then max 10 (6 + 4 * K.E_iso.card) else max 10 (10 + 4 * K.E_iso.card + 2 * K.H.card)`! -/
private theorem p9_joint_u_weight_bound {s : ℕ} (K : P8Ctx s)
    (A_MM_U : Finset (Fin s)) (eMM : Fin s → Fin s)
    (hAMMU_sub : A_MM_U ⊆ K.A_MM)
    (heMM_inj : Set.InjOn eMM A_MM_U)
    (heMM_spec : ∀ u ∈ A_MM_U, ∃ (j : Fin 256) (a : Fin 513) (ca cg maj : Bool),
      u = K.gOut j ∧ 1 ≤ a.val ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 → encodeSecpPoint (x • Secp256k1.gen) a = ca →
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !maj ↔
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (eMM u)) = cg))
    (L_pb_U A_1L_U H_1L F_1L B_e0 L_e0 FL_SU FL_PU : Finset (Fin s))
    (hLpb_spec : ∀ u ∈ L_pb_U, K.eUOf u ∈ K.U ∧ K.yUOf u ∈ K.I_2A ∪ K.I_1A ∧
      ∃ (j : Fin 256) (c : Bool), u = K.gOut j ∧
        ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            xor c (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.eUOf u)))
                       (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.yUOf u)))))
    (hLpb_pair : ∀ u₁ ∈ L_pb_U, ∀ u₂ ∈ L_pb_U, u₁ ≠ u₂ → K.eUOf u₁ = K.eUOf u₂ →
      K.yUOf u₁ ∈ K.I_1A ∧ K.yUOf u₂ ∈ K.I_1A ∧
      K.coordOf (K.yUOf u₁) = K.coordOf (K.yUOf u₂) ∧
      K.cInOf (K.yUOf u₁) = !(K.cInOf (K.yUOf u₂)))
    (hLpb_fib2 : ∀ e ∈ K.U, (L_pb_U.filter fun u => K.eUOf u = e).card ≤ 2)
    (hLpb_sub : L_pb_U ⊆ K.L_pure_bad)
    (hA1LU_sub : A_1L_U ⊆ K.A_MN.filter fun u => K.zMN u ∈ K.I_1L)
    (hA1LU_fib1 : ∀ e ∈ K.U, (A_1L_U.filter fun u => y1L_p9 K (K.zMN u) = e).card ≤ 1)
    (hH1L_sub : H_1L ⊆ K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_1L)
    (hH1L_fib1 : ∀ e ∈ K.U, (H_1L.filter fun u => y1L_p9 K (K.leafNN u) = e).card ≤ 1)
    (hF1L_sub : F_1L ⊆ K.F_L.filter fun v => v ∈ K.I_1L)
    (hF1L_fib1 : ∀ e ∈ K.U, (F_1L.filter fun v => y1L_p9 K v = e).card ≤ 1)
    (hBe0_sub : B_e0 ⊆ K.A_MN_0A)
    (hBe0_fib2 : ∀ e ∈ K.U, ∀ ce : Bool, (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = ce).card ≤ 2)
    (hLe0_sub : L_e0 ⊆ K.A_NN_hi_0A)
    (hLe0_fib2 : ∀ e ∈ K.U, (L_e0.filter fun u => K.eUOf (K.leafNN u) = e).card ≤ 2)
    (hFLSU_sub : FL_SU ⊆ K.F_L.filter fun v => v ∈ K.I_0A)
    (hFLSU_fib1 : ∀ e ∈ K.U, (FL_SU.filter fun v => K.eUOf v = e).card ≤ 1)
    (hFLPU_sub : FL_PU ⊆ K.F_L.filter fun v => v ∈ K.I_0A)
    (hFLPU_fib : ∀ e ∈ K.U, (FL_PU.filter fun v => K.eUOf v = e).card ≤ 2 * K.E_iso.card + K.H.card)
    (e : Fin s) (heU : e ∈ K.U) :
    (A_MM_U.filter fun u => eMM u = e).card +
    (L_pb_U.filter fun u => K.eUOf u = e).card +
    2 * ((A_1L_U.filter fun u => y1L_p9 K (K.zMN u) = e).card +
         (H_1L.filter fun u => y1L_p9 K (K.leafNN u) = e).card +
         (F_1L.filter fun v => y1L_p9 K v = e).card +
         (B_e0.filter fun u => K.eUOf (K.zMN u) = e).card +
         (L_e0.filter fun u => K.eUOf (K.leafNN u) = e).card +
         (FL_SU.filter fun v => K.eUOf v = e).card +
         (FL_PU.filter fun v => K.eUOf v = e).card) ≤
    if K.H.card = 0 then max 10 (6 + 4 * K.E_iso.card)
    else max 10 (10 + 4 * K.E_iso.card + 2 * K.H.card) := by
  let S_AMMU := A_MM_U.filter fun u => eMM u = e
  let S_LPB := L_pb_U.filter fun u => K.eUOf u = e
  let S_A1L := A_1L_U.filter fun u => y1L_p9 K (K.zMN u) = e
  let S_H1L := H_1L.filter fun u => y1L_p9 K (K.leafNN u) = e
  let S_F1L := F_1L.filter fun v => y1L_p9 K v = e
  let S_Be0 := B_e0.filter fun u => K.eUOf (K.zMN u) = e
  let S_Le0 := L_e0.filter fun u => K.eUOf (K.leafNN u) = e
  let S_SU := FL_SU.filter fun v => K.eUOf v = e
  let S_PU := FL_PU.filter fun v => K.eUOf v = e
  change S_AMMU.card + S_LPB.card +
    2 * (S_A1L.card + S_H1L.card + S_F1L.card + S_Be0.card + S_Le0.card + S_SU.card + S_PU.card) ≤ _
  -- Individual fiber caps:
  have hAMMU_le1 : S_AMMU.card ≤ 1 := Finset.card_le_one.mpr fun u₁ h1 u₂ h2 =>
    heMM_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
  have hLPB_le2 : S_LPB.card ≤ 2 := hLpb_fib2 e heU
  have hA1L_le1 : S_A1L.card ≤ 1 := hA1LU_fib1 e heU
  have hH1L_le1 : S_H1L.card ≤ 1 := hH1L_fib1 e heU
  have hF1L_le1 : S_F1L.card ≤ 1 := hF1L_fib1 e heU
  have hBe0_split : S_Be0.card ≤
      (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = false).card +
      (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = true).card := by
    have hsub : S_Be0 ⊆
        (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = false) ∪
        (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = true) := fun u hu => by
      rcases Finset.mem_filter.mp hu with ⟨huB, hue⟩
      cases hc : K.ceUOf (K.zMN u)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huB, hue, hc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huB, hue, hc⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hBf2 := hBe0_fib2 e heU false
  have hBt2 := hBe0_fib2 e heU true
  have hBe0_le4 : S_Be0.card ≤ 4 := by omega
  have hLe0_le2 : S_Le0.card ≤ 2 := hLe0_fib2 e heU
  have hSU_le1 : S_SU.card ≤ 1 := hFLSU_fib1 e heU
  have hPU_le : S_PU.card ≤ 2 * K.E_iso.card + K.H.card := hFLPU_fib e heU
  -- Helper: disjointness of output gate classes:
  have hAnd_ne_Lin : ∀ (jA jL : Fin 256), K.gOut jA ∈ K.A_out → isLinearB2Op (K.P.lines (K.gOut jL)).op = true → jA ≠ jL :=
    fun jA jL hA hL heq => by
      have ha := (Finset.mem_filter.mp hA).2; rw [heq] at ha; unfold isAndTypeB2Op at ha; simp [hL] at ha
  have hLpure_ne_Lmix : ∀ (jP jM : Fin 256), K.gOut jP ∈ K.L_pure → K.gOut jM ∈ K.L_mix → jP ≠ jM :=
    fun jP jM hP hM heq => by
      have h0 := (Finset.mem_filter.mp hP).2.2; have hne := (Finset.mem_filter.mp hM).2.2
      rw [heq] at h0; exact hne h0
  have hMM_ne_NN : ∀ (jM jN : Fin 256), K.gOut jM ∈ K.A_MM → K.gOut jN ∈ K.A_NN → jM ≠ jN :=
    fun jM jN hM hN heq => by
      rw [heq] at hM; exact (Finset.mem_filter.mp hN).2.1 (Finset.mem_filter.mp hM).2.1
  have hMN_ne_MM : ∀ (j1 j2 : Fin 256), K.gOut j1 ∈ K.A_MN → K.gOut j2 ∈ K.A_MM → j1 ≠ j2 :=
    fun j1 j2 h1 h2 heq => by
      rw [heq] at h1; rcases (Finset.mem_filter.mp h1).2 with ⟨_, hRn⟩ | ⟨hLn, _⟩
      · exact hRn (Finset.mem_filter.mp h2).2.2
      · exact hLn (Finset.mem_filter.mp h2).2.1
  have hMN_ne_NN : ∀ (j1 j2 : Fin 256), K.gOut j1 ∈ K.A_MN → K.gOut j2 ∈ K.A_NN → j1 ≠ j2 :=
    fun j1 j2 h1 h2 heq => by
      rw [heq] at h1; rcases (Finset.mem_filter.mp h1).2 with ⟨hL, _⟩ | ⟨_, hR⟩
      · exact (Finset.mem_filter.mp h2).2.1 hL
      · exact (Finset.mem_filter.mp h2).2.2 hR
  -- Helper: any 1-coord `A_MN_1L_U` / `A_NN_hi_1L` witness kills `A_MM_U` and `L_pb_U`!
  have h1L_kills_AMMU_LPB : ∀ (j1 : Fin 256) (b1 k1 b_src : Bool → Bool) (b1c : Fin 513),
      1 ≤ b1c.val → K.gOut j1 ∈ K.A_MN ∪ K.A_NN →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j1 = b_src true →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = xor (k1 true) (encodeSecpPoint (x • Secp256k1.gen) b1c)) →
      S_AMMU.card = 0 ∧ S_LPB.card = 0 := by
    intro j1 _ k1 b_src b1c hb1c h1MNN hf1
    constructor
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro uM huM
      rcases Finset.mem_filter.mp huM with ⟨huMM, heM⟩
      obtain ⟨jM, aM, caM, cgM, majM, rfl, haM1, hspM⟩ := heMM_spec uM huMM
      have hjne : jM ≠ j1 := by
        rcases Finset.mem_union.mp h1MNN with hMN | hNN
        · exact Ne.symm (hMN_ne_MM j1 jM hMN (hAMMU_sub huMM))
        · exact hMM_ne_NN jM j1 (hAMMU_sub huMM) hNN
      let T : Finset (Fin 513) := {b1c, aM}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := b1c) (b := aM)) (by decide)
      let f : Fin 513 → Bool := fun d => if d = aM then caM else false
      let outVal : Bool := if xor (k1 true) (f b1c) = cgM then !majM else majM
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat jM j1 hjne T hT1 hT3
        (b_src true) f outVal fun x hx h1v hm => by
          have hxa : encodeSecpPoint (x • Secp256k1.gen) aM = caM := by simpa [f] using hm aM (by simp [T])
          have hev : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (eMM (K.gOut jM))) = xor (k1 true) (f b1c) := by
            rw [heM, hf1 x hx h1v, hm b1c (by simp [T])]
          have hiff := hspM x hx hxa
          dsimp only [outVal]; split_ifs with hcg
          · exact hiff.mpr (hev.trans hcg)
          · by_contra hne; have hnm := bool_eq_not_of_ne_p8 hne
            exact hcg (hev.symm.trans (hiff.mp hnm))
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro uL huL
      rcases Finset.mem_filter.mp huL with ⟨huLP, heL⟩
      obtain ⟨_, hyA, jL, cL, rfl, hevL⟩ := hLpb_spec uL huLP
      obtain ⟨dL, cdL, vyL, hdL1, hfL⟩ := p9_i2a_or_i1a_ctrl K hyA
      have hjne : jL ≠ j1 := by
        have h1A : K.gOut j1 ∈ K.A_out := by
          rcases Finset.mem_union.mp h1MNN with hMN | hNN
          · exact (Finset.mem_filter.mp hMN).1
          · exact (Finset.mem_filter.mp hNN).1
        have hLP := (Finset.mem_filter.mp (Finset.mem_filter.mp (hLpb_sub huLP)).1).2.1
        exact Ne.symm (hAnd_ne_Lin j1 jL h1A hLP)
      let T : Finset (Fin 513) := {b1c, dL}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := b1c) (b := dL)) (by decide)
      let f : Fin 513 → Bool := fun d => if d = dL then cdL else false
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat jL j1 hjne T hT1 hT3
        (b_src true) f (xor cL (xor (xor (k1 true) (f b1c)) vyL)) fun x hx h1v hm => by
          have hev : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.eUOf (K.gOut jL))) = xor (k1 true) (f b1c) := by
            rw [heL, hf1 x hx h1v, hm b1c (by simp [T])]
          have hyv := hfL _ (by simpa [f] using hm dL (by simp [T]))
          rw [hevL x hx, hev, hyv]
  -- Dispatch the 6 mutually-exclusive regimes on `e ∈ K.U`!
  -- Regime 1: `S_F1L ≠ ∅` → kills `A_MM_U, L_pb_U, A_1L_U, H_1L, B_e0, FL_SU, FL_PU` (`w ≤ 6 ≤ 10`)!
  by_cases hF1 : 0 < S_F1L.card
  · obtain ⟨vF, hvF⟩ := Finset.card_pos.mp hF1
    rcases Finset.mem_filter.mp hvF with ⟨hvF1L, heF1L⟩
    have hvF_mem := hF1L_sub hvF1L
    obtain ⟨jF, aF, cuF, huFL, hlmF, haF1, _, hevF⟩ := K.fl_spec (Finset.mem_filter.mp hvF_mem).1
    obtain ⟨bF, cvF, hbF1, _, hvevF⟩ := y1L_p9_spec K (Finset.mem_filter.mp hvF_mem).2
    have heF_eq : ∀ (val : Bool) (f : Fin 513 → Bool) (x : ZMod Secp256k1.n), x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jF = xor cuF (xor cvF (xor val (xor (f aF) (f bF)))) →
        encodeSecpPoint (x • Secp256k1.gen) aF = f aF →
        encodeSecpPoint (x • Secp256k1.gen) bF = f bF →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = val := by
      intro val f x hx hjF hxa hxb
      have h1 := hevF x hx; rw [hjF, hvevF, heF1L, hxa, hxb] at h1
      generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = ve at h1 ⊢
      generalize f aF = fa at h1; generalize f bF = fb at h1
      cases cuF <;> cases cvF <;> cases val <;> cases ve <;> cases fa <;> cases fb <;> first | rfl | cases h1
    have hAMMU0 : S_AMMU.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro uM huM
      rcases Finset.mem_filter.mp huM with ⟨huMM, heM⟩
      obtain ⟨jM, aM, caM, cgM, majM, rfl, haM1, hspM⟩ := heMM_spec uM huMM
      have hjne := hAnd_ne_Lin jM jF (Finset.mem_filter.mp (hAMMU_sub huMM)).1 (Finset.mem_filter.mp huFL).2.1
      let T : Finset (Fin 513) := {aF, bF, aM}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := bF) (b := aM); omega)
      let f : Fin 513 → Bool := fun d => if d = aM then caM else false
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat jM jF hjne T hT1 hT3
        (xor cuF (xor cvF (xor cgM (xor (f aF) (f bF))))) f (!majM) fun x hx hjF hm =>
        (hspM x hx (by simpa [f] using hm aM (by simp [T]))).mpr (by
          rw [heM]; exact heF_eq cgM f x hx hjF (hm aF (by simp [T])) (hm bF (by simp [T])))
    have hLPB0 : S_LPB.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro uL huL
      rcases Finset.mem_filter.mp huL with ⟨huLP, heL⟩
      obtain ⟨_, hyA, jL, cL, rfl, hevL⟩ := hLpb_spec uL huLP
      obtain ⟨dL, cdL, vyL, hdL1, hfL⟩ := p9_i2a_or_i1a_ctrl K hyA
      have hjne := hLpure_ne_Lmix jL jF (Finset.mem_filter.mp (hLpb_sub huLP)).1 huFL
      let T : Finset (Fin 513) := {aF, bF, dL}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := bF) (b := dL); omega)
      let f : Fin 513 → Bool := fun d => if d = dL then cdL else false
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat jL jF hjne T hT1 hT3
        (xor cuF (xor cvF (xor false (xor (f aF) (f bF))))) f (xor cL (xor false vyL)) fun x hx hjF hm => by
          rw [hevL x hx, heL, heF_eq false f x hx hjF (hm aF (by simp [T])) (hm bF (by simp [T])),
            hfL _ (by simpa [f] using hm dL (by simp [T]))]
    have hA1L0 : S_A1L.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro u1 hu1
      rcases Finset.mem_filter.mp hu1 with ⟨hu1U, he1⟩
      have hu1_m := hA1LU_sub hu1U
      obtain ⟨_, _, j1, cz1, maj1, rfl, hamn1⟩ := K.amn_spec (Finset.mem_filter.mp hu1_m).1
      obtain ⟨b1, c1, hb1, _, hz1_ev⟩ := y1L_p9_spec K (Finset.mem_filter.mp hu1_m).2
      have hjne := hAnd_ne_Lin j1 jF (Finset.mem_filter.mp (Finset.mem_filter.mp hu1_m).1).1 (Finset.mem_filter.mp huFL).2.1
      let T : Finset (Fin 513) := {aF, bF, b1}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := bF) (b := b1); omega)
      let val : Bool := xor c1 cz1
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j1 jF hjne T hT1 hT3
        (xor cuF (xor cvF (xor val (xor false false)))) (fun _ => false) maj1 fun x hx hjF hm =>
        (hamn1 x hx).1 (by
          rw [hz1_ev, he1, heF_eq val (fun _ => false) x hx hjF (hm aF (by simp [T])) (hm bF (by simp [T])), hm b1 (by simp [T])]
          dsimp only [val]; cases c1 <;> cases cz1 <;> decide)
    have hH1L0 : S_H1L.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro u2 hu2
      rcases Finset.mem_filter.mp hu2 with ⟨hu2U, he2⟩
      have hu2_m := hH1L_sub hu2U
      obtain ⟨j2, _, cz2, rfl, hp2, _, _⟩ := K.ann_hi_canon (Finset.mem_filter.mp hu2_m).1
      obtain ⟨b2, c2, hb2, _, hz2_ev⟩ := y1L_p9_spec K (Finset.mem_filter.mp hu2_m).2
      have hjne := hAnd_ne_Lin j2 jF (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2_m).1).1).1 (Finset.mem_filter.mp huFL).2.1
      let T : Finset (Fin 513) := {aF, bF, b2}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := bF) (b := b2); omega)
      let val : Bool := xor c2 cz2
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j2 jF hjne T hT1 hT3
        (xor cuF (xor cvF (xor val (xor false false)))) (fun _ => false) (K.majOutOf j2) fun x hx hjF hm =>
        (hp2 x hx).2.2 (by
          rw [hz2_ev, he2, heF_eq val (fun _ => false) x hx hjF (hm aF (by simp [T])) (hm bF (by simp [T])), hm b2 (by simp [T])]
          dsimp only [val]; cases c2 <;> cases cz2 <;> decide)
    have hBe00 : S_Be0.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro uB huB
      rcases Finset.mem_filter.mp huB with ⟨huBm, heB⟩
      have huB0A := hBe0_sub huBm
      obtain ⟨hmS, _, jB, czB, majB, rfl, hamnB⟩ := K.amn_spec (Finset.mem_filter.mp huB0A).1
      have hjne := hAnd_ne_Lin jB jF (Finset.mem_filter.mp (Finset.mem_filter.mp huB0A).1).1 (Finset.mem_filter.mp huFL).2.1
      have hB_ctrl := (p9_i0a_eU_spec K (Finset.mem_filter.mp huB0A).2 heB).1
      set mB := (andTypeTripleP8 (K.P.lines (K.zMN (K.gOut jB))).op).2.2
      set aB := K.coordOf (K.mMN (K.gOut jB))
      have haB1 : 1 ≤ aB.val := (K.i1a_spec (Finset.mem_sdiff.mp hmS).1).1
      let T : Finset (Fin 513) := {aF, bF, aB}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := bF) (b := aB); omega)
      let f : Fin 513 → Bool := fun d => if d = aB then K.cInOf (K.mMN (K.gOut jB)) else false
      let ceB := K.ceUOf (K.zMN (K.gOut jB))
      by_cases hPB : mB = czB
      · exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat jB jF hjne T hT1 hT3
          (xor cuF (xor cvF (xor ceB (xor (f aF) (f bF))))) f majB fun x hx hjF hm =>
          (hamnB x hx).1 ((hB_ctrl _ (heF_eq ceB f x hx hjF (hm aF (by simp [T])) (hm bF (by simp [T])))).trans hPB)
      · have hNB : mB = !czB := bool_eq_not_of_ne_p8 hPB
        exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat jB jF hjne T hT1 hT3
          (xor cuF (xor cvF (xor ceB (xor (f aF) (f bF))))) f (!majB) fun x hx hjF hm =>
          (hamnB x hx).2.2.1 (by simpa [f] using hm aB (by simp [T]))
            ((hB_ctrl _ (heF_eq ceB f x hx hjF (hm aF (by simp [T])) (hm bF (by simp [T])))).trans hNB)
    have hkill_FL0A : ∀ v0, v0 ∈ K.F_L.filter (fun x => x ∈ K.I_0A) → K.eUOf v0 = e → False := fun v0 hv0 he0 => by
      let T : Finset (Fin 513) := {aF, bF}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> assumption
      refine p9_forcer_kills_fl0a K hv0 he0 jF T (xor cuF (xor cvF (xor (K.ceUOf v0) (xor false false))))
        (fun _ => false) hT1 Finset.card_le_two (fun j0 hlm0 _ heq => ?_) fun x hx hjF hm =>
        heF_eq (K.ceUOf v0) (fun _ => false) x hx hjF (hm aF (by simp [T])) (hm bF (by simp [T]))
      have hv_eq : vF = v0 := by rw [← hlmF, ← hlm0, heq]
      have h1L := (Finset.mem_filter.mp hvF_mem).2; have h0A := (Finset.mem_filter.mp hv0).2
      rw [hv_eq] at h1L; have h1 := (Finset.mem_filter.mp h1L).2.1; have h0 := (Finset.mem_filter.mp h0A).2.1; omega
    have hSU0 : S_SU.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
      hkill_FL0A v (hFLSU_sub (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2)
    have hPU0 : S_PU.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
      hkill_FL0A v (hFLPU_sub (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2)
    split_ifs <;> omega
  -- Now `S_F1L.card = 0`!
  have hF1L0 : S_F1L.card = 0 := by omega
  -- Regime 2: `S_A1L ≠ ∅` → kills `H_1L, A_MM_U, L_pb_U, L_e0, FL_SU, FL_PU` (`w ≤ 2 + 8 = 10`)!
  by_cases hA1 : 0 < S_A1L.card
  · obtain ⟨u1, hu1⟩ := Finset.card_pos.mp hA1
    rcases Finset.mem_filter.mp hu1 with ⟨hu1U, he1⟩
    have hu1_m := hA1LU_sub hu1U
    obtain ⟨_, _, j1, cz1, maj1, rfl, hamn1⟩ := K.amn_spec (Finset.mem_filter.mp hu1_m).1
    obtain ⟨b1, c1, hb1, _, hz1_ev⟩ := y1L_p9_spec K (Finset.mem_filter.mp hu1_m).2
    have hforce1 : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j1 = !maj1 →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) =
          xor (xor c1 (!cz1)) (encodeSecpPoint (x • Secp256k1.gen) b1) := fun x hx hm1 => by
      have hz := (hamn1 x hx).2.1 hm1; rw [hz1_ev, he1] at hz
      have hs := xor_solve_p8 hz.symm; rw [hs]
      generalize encodeSecpPoint (x • Secp256k1.gen) b1 = xb
      cases c1 <;> cases cz1 <;> cases xb <;> decide
    obtain ⟨hAMMU0, hLPB0⟩ := h1L_kills_AMMU_LPB j1 (fun _ => false) (fun _ => xor c1 (!cz1)) (fun _ => !maj1) b1 hb1
      (Finset.mem_union_left _ (Finset.mem_filter.mp hu1_m).1) hforce1
    have hH1L0 : S_H1L.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun u2 hu2 =>
      p9_amn1l_ann1l_same_e_false K hu1_m (hH1L_sub (Finset.mem_filter.mp hu2).1) he1 (Finset.mem_filter.mp hu2).2)
    have hLe00 : S_Le0.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun uL huL => by
      rcases Finset.mem_filter.mp huL with ⟨huLm, heL⟩
      have huL0A := hLe0_sub huLm
      refine p9_forcer1_kills_le0 K huL0A heL j1 b1 (!maj1) (xor (xor c1 (!cz1)) (K.ceUOf (K.leafNN uL))) hb1
        (fun heq => by
          have huLNN := (Finset.mem_sdiff.mp (Finset.mem_filter.mp huL0A).1).1
          rw [← heq] at huLNN
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hu1_m).1).2 with ⟨hL, _⟩ | ⟨_, hR⟩
          · exact (Finset.mem_filter.mp huLNN).2.1 hL
          · exact (Finset.mem_filter.mp huLNN).2.2 hR)
        (fun hNN => absurd (hMN_ne_NN j1 j1 (Finset.mem_filter.mp hu1_m).1 hNN) (not_not.mpr rfl))
        fun x hx hm1 hxb => by
          rw [hforce1 x hx hm1, hxb]; generalize K.ceUOf (K.leafNN uL) = ce
          cases c1 <;> cases cz1 <;> cases ce <;> decide)
    have hkill_FL0A : ∀ v0, v0 ∈ K.F_L.filter (fun x => x ∈ K.I_0A) → K.eUOf v0 = e → False := fun v0 hv0 he0 =>
      p9_forcer_kills_fl0a K hv0 he0 j1 {b1} (!maj1) (fun _ => xor (xor c1 (!cz1)) (K.ceUOf v0))
        (fun d hd => by rw [Finset.mem_singleton.mp hd]; exact hb1) (by simp)
        (fun j0 _ hu0L => hAnd_ne_Lin j1 j0 (Finset.mem_filter.mp (Finset.mem_filter.mp hu1_m).1).1 (Finset.mem_filter.mp hu0L).2.1)
        fun x hx hm1 hm => by
          rw [hforce1 x hx hm1, hm b1 (by simp)]; generalize K.ceUOf v0 = ce
          cases c1 <;> cases cz1 <;> cases ce <;> decide
    have hSU0 : S_SU.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
      hkill_FL0A v (hFLSU_sub (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2)
    have hPU0 : S_PU.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
      hkill_FL0A v (hFLPU_sub (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2)
    split_ifs <;> omega
  have hA1L0 : S_A1L.card = 0 := by omega
  -- Regime 3: `S_H1L ≠ ∅` → kills `A_MM_U, L_pb_U, L_e0, FL_SU, FL_PU` (`w ≤ 2 + 8 = 10`)!
  by_cases hH1 : 0 < S_H1L.card
  · obtain ⟨u2, hu2⟩ := Finset.card_pos.mp hH1
    rcases Finset.mem_filter.mp hu2 with ⟨hu2U, he2⟩
    have hu2_m := hH1L_sub hu2U
    obtain ⟨j2, _, cz2, rfl, hp2, _, _⟩ := K.ann_hi_canon (Finset.mem_filter.mp hu2_m).1
    obtain ⟨b2, c2, hb2, _, hz2_ev⟩ := y1L_p9_spec K (Finset.mem_filter.mp hu2_m).2
    have hforce2 : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j2 = !(K.majOutOf j2) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) =
          xor (xor c2 (!cz2)) (encodeSecpPoint (x • Secp256k1.gen) b2) := fun x hx hm2 => by
      have hz := ((hp2 x hx).1.mp hm2).2; rw [hz2_ev, he2] at hz
      have hs := xor_solve_p8 hz.symm; rw [hs]
      generalize encodeSecpPoint (x • Secp256k1.gen) b2 = xb
      cases c2 <;> cases cz2 <;> cases xb <;> decide
    obtain ⟨hAMMU0, hLPB0⟩ := h1L_kills_AMMU_LPB j2 (fun _ => false) (fun _ => xor c2 (!cz2)) (fun _ => !(K.majOutOf j2)) b2 hb2
      (Finset.mem_union_right _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2_m).1).1) hforce2
    have hLe00 : S_Le0.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun uL huL => by
      rcases Finset.mem_filter.mp huL with ⟨huLm, heL⟩
      have huL0A := hLe0_sub huLm
      refine p9_forcer1_kills_le0 K huL0A heL j2 b2 (!(K.majOutOf j2)) (xor (xor c2 (!cz2)) (K.ceUOf (K.leafNN uL))) hb2
        (fun heq => by
          have h1L := (Finset.mem_filter.mp hu2_m).2; have h0A := (Finset.mem_filter.mp huL0A).2
          rw [heq] at h1L; have h1 := (Finset.mem_filter.mp h1L).2.1; have h0 := (Finset.mem_filter.mp h0A).2.1; omega)
        (fun _ => rfl)
        fun x hx hm2 hxb => by
          rw [hforce2 x hx hm2, hxb]; generalize K.ceUOf (K.leafNN uL) = ce
          cases c2 <;> cases cz2 <;> cases ce <;> decide)
    have hkill_FL0A : ∀ v0, v0 ∈ K.F_L.filter (fun x => x ∈ K.I_0A) → K.eUOf v0 = e → False := fun v0 hv0 he0 =>
      p9_forcer_kills_fl0a K hv0 he0 j2 {b2} (!(K.majOutOf j2)) (fun _ => xor (xor c2 (!cz2)) (K.ceUOf v0))
        (fun d hd => by rw [Finset.mem_singleton.mp hd]; exact hb2) (by simp)
        (fun j0 _ hu0L => hAnd_ne_Lin j2 j0 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2_m).1).1).1 (Finset.mem_filter.mp hu0L).2.1)
        fun x hx hm2 hm => by
          rw [hforce2 x hx hm2, hm b2 (by simp)]; generalize K.ceUOf v0 = ce
          cases c2 <;> cases cz2 <;> cases ce <;> decide
    have hSU0 : S_SU.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
      hkill_FL0A v (hFLSU_sub (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2)
    have hPU0 : S_PU.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
      hkill_FL0A v (hFLPU_sub (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2)
    split_ifs <;> omega
  have hH1L0 : S_H1L.card = 0 := by omega
  -- Regime 4: `S_AMMU ≠ ∅` → kills `L_e0, FL_SU, FL_PU` AND caps `S_LPB ≤ 1` (`w ≤ 1 + 1 + 8 = 10`)!
  by_cases hAM : 0 < S_AMMU.card
  · obtain ⟨uM, huM⟩ := Finset.card_pos.mp hAM
    rcases Finset.mem_filter.mp huM with ⟨huMM, heM⟩
    obtain ⟨jM, aM, caM, cgM, majM, rfl, haM1, hspM⟩ := heMM_spec uM huMM
    have hforceM : ∀ (val : Bool) (x : ZMod Secp256k1.n), x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jM = (if val = cgM then !majM else majM) →
        encodeSecpPoint (x • Secp256k1.gen) aM = caM →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = val := by
      intro val x hx hjm hxa
      have hiff := hspM x hx hxa; rw [heM] at hiff
      split_ifs at hjm with hvc
      · exact (hiff.mp hjm).trans hvc.symm
      · by_contra hne
        have hcg : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = cgM :=
          (by decide : ∀ t c v : Bool, v ≠ c → t ≠ v → t = c) _ _ _ hvc hne
        have hbad := hiff.mpr hcg; rw [hjm] at hbad; cases majM <;> cases hbad
    have hLe00 : S_Le0.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun uL huL => by
      rcases Finset.mem_filter.mp huL with ⟨huLm, heL⟩
      have huL0A := hLe0_sub huLm
      refine p9_forcer1_kills_le0 K huL0A heL jM aM (if K.ceUOf (K.leafNN uL) = cgM then !majM else majM) caM haM1
        (fun heq => by
          have huLNN := (Finset.mem_sdiff.mp (Finset.mem_filter.mp huL0A).1).1
          rw [← heq] at huLNN; exact (Finset.mem_filter.mp huLNN).2.1 (Finset.mem_filter.mp (hAMMU_sub huMM)).2.1)
        (fun hNN => absurd (hMM_ne_NN jM jM (hAMMU_sub huMM) hNN) (not_not.mpr rfl))
        (hforceM (K.ceUOf (K.leafNN uL))))
    have hkill_FL0A : ∀ v0, v0 ∈ K.F_L.filter (fun x => x ∈ K.I_0A) → K.eUOf v0 = e → False := fun v0 hv0 he0 =>
      p9_forcer_kills_fl0a K hv0 he0 jM {aM} (if K.ceUOf v0 = cgM then !majM else majM) (fun _ => caM)
        (fun d hd => by rw [Finset.mem_singleton.mp hd]; exact haM1) (by simp)
        (fun j0 _ hu0L => hAnd_ne_Lin jM j0 (Finset.mem_filter.mp (hAMMU_sub huMM)).1 (Finset.mem_filter.mp hu0L).2.1)
        fun x hx hjm hm => hforceM (K.ceUOf v0) x hx hjm (hm aM (by simp))
    have hSU0 : S_SU.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
      hkill_FL0A v (hFLSU_sub (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2)
    have hPU0 : S_PU.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
      hkill_FL0A v (hFLPU_sub (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2)
    have hLPB_le1 : S_LPB.card ≤ 1 := by
      by_contra hgt
      obtain ⟨u₁, h1, u₂, h2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < S_LPB.card)
      rcases Finset.mem_filter.mp h1 with ⟨hu1L, he1⟩
      rcases Finset.mem_filter.mp h2 with ⟨hu2L, he2⟩
      obtain ⟨hy1_1A, hy2_1A, hceq, hpeq⟩ := hLpb_pair u₁ hu1L u₂ hu2L h12 (he1.trans he2.symm)
      have hkill_one : ∀ uL ∈ L_pb_U, K.eUOf uL = e → K.yUOf uL ∈ K.I_1A →
          (K.coordOf (K.yUOf uL) ≠ aM ∨ K.cInOf (K.yUOf uL) = caM) → False := by
        intro uL huL heL hy1A hok
        obtain ⟨_, _, jL, cL, rfl, hevL⟩ := hLpb_spec uL huL
        have hjne := Ne.symm (hAnd_ne_Lin jM jL (Finset.mem_filter.mp (hAMMU_sub huMM)).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp (hLpb_sub huL)).1).2.1)
        rcases hok with hdc | hpc
        · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat jL jM hjne
            aM (K.coordOf (K.yUOf (K.gOut jL))) haM1 (K.i1a_spec hy1A).1 (Ne.symm hdc)
            (!majM) caM (K.cInOf (K.yUOf (K.gOut jL))) (xor cL (xor cgM (K.majOf (K.yUOf (K.gOut jL)))))
            fun x hx hmM hxa hxd => by
              rw [hevL x hx, heL, hforceM cgM x hx (by simp only [↓reduceIte]; exact hmM) hxa, K.i1a_ctrl_in hy1A _ hxd]
        · have hdeq : K.coordOf (K.yUOf (K.gOut jL)) = aM := by
            by_contra hdc
            exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat jL jM hjne
              aM (K.coordOf (K.yUOf (K.gOut jL))) haM1 (K.i1a_spec hy1A).1 (Ne.symm hdc)
              (!majM) caM (K.cInOf (K.yUOf (K.gOut jL))) (xor cL (xor cgM (K.majOf (K.yUOf (K.gOut jL)))))
              fun x hx hmM hxa hxd => by
                rw [hevL x hx, heL, hforceM cgM x hx (by simp only [↓reduceIte]; exact hmM) hxa, K.i1a_ctrl_in hy1A _ hxd]
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat jL jM hjne aM haM1 (!majM) caM
            (xor cL (xor cgM (K.majOf (K.yUOf (K.gOut jL))))) fun x hx hmM hxa => by
              rw [hevL x hx, heL, hforceM cgM x hx (by simp only [↓reduceIte]; exact hmM) hxa,
                K.i1a_ctrl_in hy1A _ (by rw [hdeq, hpc]; exact hxa)]
      by_cases hdc : K.coordOf (K.yUOf u₁) ≠ aM
      · exact hkill_one u₁ hu1L he1 hy1_1A (Or.inl hdc)
      · by_cases hp1 : K.cInOf (K.yUOf u₁) = caM
        · exact hkill_one u₁ hu1L he1 hy1_1A (Or.inr hp1)
        · have hp2 : K.cInOf (K.yUOf u₂) = caM :=
            (by decide : ∀ x y c : Bool, x = !y → x ≠ c → y = c) _ _ _ hpeq hp1
          exact hkill_one u₂ hu2L he2 hy2_1A (Or.inr hp2)
    split_ifs <;> omega
  have hAMMU0 : S_AMMU.card = 0 := by omega
  -- Regime 5: `S_LPB ≠ ∅` → kills `L_e0, FL_SU, FL_PU` (`w ≤ 2 + 8 = 10`)!
  by_cases hLP : 0 < S_LPB.card
  · obtain ⟨uP, huP⟩ := Finset.card_pos.mp hLP
    rcases Finset.mem_filter.mp huP with ⟨huPL, heP⟩
    obtain ⟨_, hyA, jP, cP, rfl, hevP⟩ := hLpb_spec uP huPL
    obtain ⟨dP, cdP, vyP, hdP1, hfP⟩ := p9_i2a_or_i1a_ctrl K hyA
    have hforceP : ∀ (val : Bool) (x : ZMod Secp256k1.n), x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) jP = xor cP (xor val vyP) →
        encodeSecpPoint (x • Secp256k1.gen) dP = cdP →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = val := by
      intro val x hx hjp hxd
      have h1 := hevP x hx; rw [hjp, heP, hfP _ hxd] at h1
      generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = ve at h1 ⊢
      cases cP <;> cases val <;> cases vyP <;> cases ve <;> first | rfl | cases h1
    have hLe00 : S_Le0.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun uL huL => by
      rcases Finset.mem_filter.mp huL with ⟨huLm, heL⟩
      have huL0A := hLe0_sub huLm
      refine p9_forcer1_kills_le0 K huL0A heL jP dP (xor cP (xor (K.ceUOf (K.leafNN uL)) vyP)) cdP hdP1
        (fun heq => by
          have huLA := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp huL0A).1).1).1
          have hlin := (Finset.mem_filter.mp (Finset.mem_filter.mp (hLpb_sub huPL)).1).2.1
          rw [← heq] at huLA; have ha := (Finset.mem_filter.mp huLA).2; unfold isAndTypeB2Op at ha; simp [hlin] at ha)
        (fun hNN => absurd (hAnd_ne_Lin jP jP (Finset.mem_filter.mp hNN).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp (hLpb_sub huPL)).1).2.1) (not_not.mpr rfl))
        (hforceP (K.ceUOf (K.leafNN uL))))
    have hkill_FL0A : ∀ v0, v0 ∈ K.F_L.filter (fun x => x ∈ K.I_0A) → K.eUOf v0 = e → False := fun v0 hv0 he0 =>
      p9_forcer_kills_fl0a K hv0 he0 jP {dP} (xor cP (xor (K.ceUOf v0) vyP)) (fun _ => cdP)
        (fun d hd => by rw [Finset.mem_singleton.mp hd]; exact hdP1) (by simp)
        (fun j0 _ hu0L => hLpure_ne_Lmix jP j0 (Finset.mem_filter.mp (hLpb_sub huPL)).1 hu0L)
        fun x hx hjp hm => hforceP (K.ceUOf v0) x hx hjp (hm dP (by simp))
    have hSU0 : S_SU.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
      hkill_FL0A v (hFLSU_sub (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2)
    have hPU0 : S_PU.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
      hkill_FL0A v (hFLPU_sub (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2)
    split_ifs <;> omega
  have hLPB0 : S_LPB.card = 0 := by omega
  -- Regime 6: All 5 `S_lin(e)` sets are empty! Only `S_Be0, S_Le0, S_SU, S_PU` can be nonzero!
  have hLe0_zero_if_H0 : K.H.card = 0 → S_Le0.card = 0 := fun hH0 => by
    have hHem : K.H = ∅ := Finset.card_eq_zero.mp hH0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro u hu
    have h1 := (K.ann_hi_spec (Finset.mem_filter.mp (hLe0_sub (Finset.mem_filter.mp hu).1)).1).1
    rw [hHem] at h1; exact Finset.notMem_empty _ h1
  by_cases hnone : S_Le0.card = 0 ∧ S_SU.card = 0 ∧ S_PU.card = 0
  · split_ifs <;> omega
  · -- At least one witness in `S_Le0 ∪ S_SU ∪ S_PU` kills half of `S_Be0`, giving `S_Be0.card ≤ 2`!
    have hBe0_le2 : S_Be0.card ≤ 2 := by
      have hkill_half : ∀ ce : Bool,
          (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = !ce).card = 0 → S_Be0.card ≤ 2 := fun ce h0 => by
        cases ce <;> simp only [Bool.not_false, Bool.not_true] at h0 <;> omega
      by_cases hL : 0 < S_Le0.card
      · obtain ⟨uL, huL⟩ := Finset.card_pos.mp hL
        rcases Finset.mem_filter.mp huL with ⟨huLm, heL⟩
        refine hkill_half (K.ceUOf (K.leafNN uL)) (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun uM huM => ?_))
        rcases Finset.mem_filter.mp huM with ⟨huMm, heM, hceM⟩
        exact p9_ann0a_kills_amn0a_opp_e K (hLe0_sub huLm) (hBe0_sub huMm) heL heM heU
          (by rw [hceM]; cases K.ceUOf (K.leafNN uL) <;> decide)
      · by_cases hS : 0 < S_SU.card
        · obtain ⟨v, hv⟩ := Finset.card_pos.mp hS
          rcases Finset.mem_filter.mp hv with ⟨hvm, hev⟩
          refine hkill_half (K.ceUOf v) (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun uM huM => ?_))
          rcases Finset.mem_filter.mp huM with ⟨huMm, heM, hceM⟩
          exact p9_f0a_kills_be0_opp_e K (hFLSU_sub hvm) (hBe0_sub huMm) hev heM hceM
        · have hP : 0 < S_PU.card := by omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hP
          rcases Finset.mem_filter.mp hv with ⟨hvm, hev⟩
          refine hkill_half (K.ceUOf v) (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun uM huM => ?_))
          rcases Finset.mem_filter.mp huM with ⟨huMm, heM, hceM⟩
          exact p9_f0a_kills_be0_opp_e K (hFLPU_sub hvm) (hBe0_sub huMm) hev heM hceM
    by_cases hH0 : K.H.card = 0
    · have := hLe0_zero_if_H0 hH0
      simp only [hH0, ↓reduceIte]; omega
    · simp only [hH0, ↓reduceIte]; omega

/-! ### 3C. Part 3 Headline Theorems: Full-`B_2` `518` (`+2` Past Push #8) & `TC0FunnelFloor` Upgrade v2 -/

private theorem part3_arith_contra_p9 (R1 K1 K2 U I2L I0L : ℕ)
    (hsum : R1 + K1 + K2 + U + I2L + I0L ≤ 10) :
    let z4_etc := if R1 = 0 then U * (U - 1) / 2 else U * U / 2
    let W := 2 + U
    let coll2 := if R1 = 0 then 0 else max ((R1 + 1) * (R1 + 1) + 2 * W * (R1 + 1)) (4 * R1 + 4 * W * R1)
    let per_e := if K2 = 0 then max 10 (6 + 4 * K1) else max 10 (10 + 4 * K1 + 2 * K2)
    let extra_ann := if K2 = 0 then 0 else 4 * K2
    2 * R1 + 2 * I0L + 2 * z4_etc + coll2 + per_e * U + 3 * K1 + K2 + U + I2L + extra_ann < 256 := by
  have hR1 : R1 ≤ 10 := by omega
  have hU : U ≤ 10 := by omega
  dsimp only
  interval_cases R1 <;> interval_cases U <;> first | omega | (by_cases hK2_0 : K2 = 0 <;> simp only [hK2_0, ↓reduceIte] <;> norm_num <;> omega)

private theorem part3_ge_518 {s : ℕ} (K : P8Ctx s) (e : ℕ)
    (hnl : 256 ≤ K.P.nonlinearGateCount + e) :
    518 ≤ s + e := by
  by_contra hlt
  obtain ⟨hs256, hI_card, _, _, hI_decomp, hnl_eq, hc1⟩ := K.c1_slack
  have hIe_le : K.I.card + e ≤ 261 := by omega
  have hFL_eq := K.lmixChild_inj.2
  have hsum10 : K.R_1 + K.E_iso.card + K.H.card + K.U.card + K.I_2L.card + K.I_0L.card ≤ 10 := by omega
  have hcut := K.full_entropy_cut
  -- 1. All 6 bucket decompositions:
  obtain ⟨A_MM_U, eMM, hAMMU_sub, hAMM_rem, heMM_mem, heMM_inj, heMM_spec⟩ := amm_decomp_p9 K
  have hAMM_split : K.A_MM.card = (K.A_MM \ A_MM_U).card + A_MM_U.card :=
    (Finset.card_sdiff_add_card_eq_card hAMMU_sub).symm
  obtain ⟨hLPB_split, hLPB11_le, hLPBU_spec, hLPBU_pair, hLPBU_fib2⟩ := p9_lpb_decomp K
  let L_pb_11 := K.L_pure_bad.filter fun u => K.leftChild u ∈ K.S_1A ∧ K.rightChild u ∈ K.S_1A
  let L_pb_U := K.L_pure_bad \ L_pb_11
  change K.L_pure_bad.card = L_pb_11.card + L_pb_U.card at hLPB_split
  change L_pb_11.card ≤ K.R_1 at hLPB11_le
  change ∀ u ∈ L_pb_U, K.eUOf u ∈ K.U ∧ K.yUOf u ∈ K.I_2A ∪ K.I_1A ∧ _ at hLPBU_spec
  change ∀ u₁ ∈ L_pb_U, ∀ u₂ ∈ L_pb_U, u₁ ≠ u₂ → K.eUOf u₁ = K.eUOf u₂ → _ at hLPBU_pair
  change ∀ e ∈ K.U, (L_pb_U.filter fun u => K.eUOf u = e).card ≤ 2 at hLPBU_fib2
  obtain ⟨hA1L_split, hA1LS_le, hA1LU_fib1⟩ := p9_amn_1l_decomp K
  let A_1L := K.A_MN.filter fun u => K.zMN u ∈ K.I_1L
  let A_1L_U := A_1L.filter fun u => y1L_p9 K (K.zMN u) ∈ K.U
  let A_1L_S := A_1L \ A_1L_U
  change A_1L.card = A_1L_U.card + A_1L_S.card at hA1L_split
  change A_1L_S.card ≤ K.S_opp_coll.card at hA1LS_le
  change ∀ e ∈ K.U, (A_1L_U.filter fun u => y1L_p9 K (K.zMN u) = e).card ≤ 1 at hA1LU_fib1
  obtain ⟨hH1L_memU, hH1L_fib1⟩ := p9_ann_hi_1l_decomp K
  let H_1L := K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_1L
  change ∀ u ∈ H_1L, y1L_p9 K (K.leafNN u) ∈ K.U at hH1L_memU
  change ∀ e ∈ K.U, (H_1L.filter fun u => y1L_p9 K (K.leafNN u) = e).card ≤ 1 at hH1L_fib1
  obtain ⟨hF_part, hF1L_memU, hF1L_fib1, hFLSS_opp, hSUPU_mem, hFLSU_fib1, hFLPU_fib⟩ := p9_f_decomp K
  let F_0L := K.F_L.filter fun v => v ∈ K.I_0L
  let F_1L := K.F_L.filter fun v => v ∈ K.I_1L
  let F_0A := K.F_L.filter fun v => v ∈ K.I_0A
  let FL_SS := F_0A.filter fun v => K.leftChild v ∈ K.S_1A ∧ K.rightChild v ∈ K.S_1A
  let FL_UU := F_0A.filter fun v => K.leftChild v ∈ K.U ∧ K.rightChild v ∈ K.U
  let FL_SU := (F_0A \ (FL_SS ∪ FL_UU)).filter fun v => K.yUOf v ∈ K.S_1A
  let FL_PU := (F_0A \ (FL_SS ∪ FL_UU)) \ FL_SU
  change K.F_L.card ≤ F_0L.card + F_1L.card + FL_SS.card + FL_UU.card + FL_SU.card + FL_PU.card at hF_part
  change ∀ v ∈ F_1L, y1L_p9 K v ∈ K.U at hF1L_memU
  change ∀ e ∈ K.U, (F_1L.filter fun v => y1L_p9 K v = e).card ≤ 1 at hF1L_fib1
  change ∀ v ∈ FL_SS, minMaxPairP8 (K.leftChild v) (K.rightChild v) ∈ K.P_opp at hFLSS_opp
  change ∀ v ∈ FL_SU ∪ FL_PU, v ∈ F_0A ∧ K.eUOf v ∈ K.U at hSUPU_mem
  change ∀ e ∈ K.U, (FL_SU.filter fun v => K.eUOf v = e).card ≤ 1 at hFLSU_fib1
  change ∀ e ∈ K.U, (FL_PU.filter fun v => K.eUOf v = e).card ≤ 2 * K.E_iso.card + K.H.card at hFLPU_fib
  obtain ⟨hAMN_split_rem, hBopp_le, hBcoll1_le, hBe0_mem, hBe0_fib2⟩ := p9_amn_0a_decomp K
  obtain ⟨hANN_split_rem, hLO_le, hL1A1A_opp, hLe0_mem, hLe0_fib2⟩ := p9_ann_0a_decomp K
  let A_rem := K.A_MN_0A \ K.Z_4
  let B_coll2 := A_rem.filter fun u =>
    K.leftChild (K.zMN u) ∈ K.S_1A ∧ K.rightChild (K.zMN u) ∈ K.S_1A ∧
    K.coordOf (K.leftChild (K.zMN u)) = K.coordOf (K.rightChild (K.zMN u))
  let isOpp : Fin s → Fin s → Prop := fun u y =>
    y ∈ K.S_1A ∧ K.coordOf y = K.coordOf (K.mMN u) ∧ K.cInOf y = !(K.cInOf (K.mMN u))
  let B_opp := (A_rem \ B_coll2).filter fun u =>
    (isOpp u (K.leftChild (K.zMN u)) ∧ K.rightChild (K.zMN u) ∈ K.U) ∨
    (isOpp u (K.rightChild (K.zMN u)) ∧ K.leftChild (K.zMN u) ∈ K.U)
  let B_coll1 := (A_rem \ (B_coll2 ∪ B_opp)).filter fun u =>
    K.leftChild (K.zMN u) ∉ K.U ∧ K.rightChild (K.zMN u) ∉ K.U
  let B_e0 := A_rem \ (B_coll2 ∪ B_opp ∪ B_coll1)
  let L_rem := K.A_NN_hi_0A \ K.L_00
  let L_O := L_rem.filter fun u => K.leftChild (K.leafNN u) ∈ K.O ∨ K.rightChild (K.leafNN u) ∈ K.O
  let A_noO := L_rem \ L_O
  let L_1A1A := A_noO.filter fun u => K.leftChild (K.leafNN u) ∉ K.U ∧ K.rightChild (K.leafNN u) ∉ K.U
  let L_e0 := A_noO \ L_1A1A
  change A_rem.card ≤ B_coll2.card + B_opp.card + B_coll1.card + B_e0.card at hAMN_split_rem
  change B_opp.card ≤ K.S_opp_coll.card * K.U.card at hBopp_le
  change B_coll1.card ≤ K.S_opp_coll.card at hBcoll1_le
  change ∀ u ∈ B_e0, u ∈ K.A_MN_0A ∧ K.eUOf (K.zMN u) ∈ K.U at hBe0_mem
  change ∀ e ∈ K.U, ∀ ce : Bool, (B_e0.filter fun u => K.eUOf (K.zMN u) = e ∧ K.ceUOf (K.zMN u) = ce).card ≤ 2 at hBe0_fib2
  change L_rem.card ≤ L_O.card + L_1A1A.card + L_e0.card at hANN_split_rem
  change L_O.card ≤ K.H.card at hLO_le
  change ∀ u ∈ L_1A1A, minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u)) ∈ K.P_opp at hL1A1A_opp
  change ∀ u ∈ L_e0, u ∈ K.A_NN_hi_0A ∧ K.eUOf (K.leafNN u) ∈ K.U at hLe0_mem
  change ∀ e ∈ K.U, (L_e0.filter fun u => K.eUOf (K.leafNN u) = e).card ≤ 2 at hLe0_fib2
  -- 2. Disjoint `I_0L` + full `A_MN` / `A_NN_hi` splits:
  let A_0L := K.A_MN.filter fun u => K.zMN u ∈ K.I_0L
  let H_0L := K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_0L
  have hI0L_disj : A_0L.card + H_0L.card + F_0L.card ≤ K.I_0L.card := p9_disjoint_i0l K
  have hAMN_split : K.A_MN.card ≤ A_0L.card + A_1L.card + A_rem.card + K.Z_4.card := by
    have hsub : K.A_MN ⊆ A_0L ∪ A_1L ∪ K.A_MN_0A := fun u hu => by
      have hz := (Finset.mem_sdiff.mp (K.c5_pnn.2.1 (Finset.mem_image_of_mem K.zMN hu))).1
      rcases Finset.mem_union.mp hz with h1L | h0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h1L⟩))
      · rcases Finset.mem_filter.mp h0 with ⟨hI, hc0⟩
        rcases (isEssentialB2Op_iff_linear_or_andType _).mp (K.hnorm _).2 with hlin | hand
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, Finset.mem_filter.mpr ⟨hI, hc0, hlin⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, Finset.mem_filter.mpr ⟨hI, hc0, hand⟩⟩)
    have h0 := Finset.card_le_card hsub
    have h1 := Finset.card_union_le (A_0L ∪ A_1L) K.A_MN_0A
    have h2 := Finset.card_union_le A_0L A_1L
    have h3 : A_rem.card + K.Z_4.card = K.A_MN_0A.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  have hANN_hi_split : K.A_NN_hi.card ≤ H_0L.card + H_1L.card + L_rem.card + K.L_00.card := by
    have hsub : K.A_NN_hi ⊆ H_0L ∪ H_1L ∪ K.A_NN_hi_0A := fun u hu => by
      have hz := (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (K.ann_hi_spec hu).2.1)).1
      rcases Finset.mem_union.mp hz with h1L | h0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h1L⟩))
      · rcases Finset.mem_filter.mp h0 with ⟨hI, hc0⟩
        rcases (isEssentialB2Op_iff_linear_or_andType _).mp (K.hnorm _).2 with hlin | hand
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, Finset.mem_filter.mpr ⟨hI, hc0, hlin⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, Finset.mem_filter.mpr ⟨hI, hc0, hand⟩⟩)
    have h0 := Finset.card_le_card hsub
    have h1 := Finset.card_union_le (H_0L ∪ H_1L) K.A_NN_hi_0A
    have h2 := Finset.card_union_le H_0L H_1L
    have h3 : L_rem.card + K.L_00.card = K.A_NN_hi_0A.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  have hANN_eq : K.A_NN_hi.card + K.E_iso.card = K.A_NN.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ K.A_NN : K.E_iso ⊆ K.A_NN)
  -- 3. Sum the joint per-`e ∈ K.U` weight cap across `e ∈ K.U`:
  have hU_weight_sum :
      A_MM_U.card + L_pb_U.card +
      2 * (A_1L_U.card + H_1L.card + F_1L.card + B_e0.card + L_e0.card + FL_SU.card + FL_PU.card) ≤
      (if K.H.card = 0 then max 10 (6 + 4 * K.E_iso.card)
       else max 10 (10 + 4 * K.E_iso.card + 2 * K.H.card)) * K.U.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := eMM) (s := A_MM_U) (t := K.U) (fun u hu => heMM_mem u hu),
      Finset.card_eq_sum_card_fiberwise (f := K.eUOf) (s := L_pb_U) (t := K.U) (fun u hu => (hLPBU_spec u hu).1),
      Finset.card_eq_sum_card_fiberwise (f := fun u => y1L_p9 K (K.zMN u)) (s := A_1L_U) (t := K.U) (fun u hu => (Finset.mem_filter.mp hu).2),
      Finset.card_eq_sum_card_fiberwise (f := fun u => y1L_p9 K (K.leafNN u)) (s := H_1L) (t := K.U) hH1L_memU,
      Finset.card_eq_sum_card_fiberwise (f := y1L_p9 K) (s := F_1L) (t := K.U) hF1L_memU,
      Finset.card_eq_sum_card_fiberwise (f := fun u => K.eUOf (K.zMN u)) (s := B_e0) (t := K.U) (fun u hu => (hBe0_mem u hu).2),
      Finset.card_eq_sum_card_fiberwise (f := fun u => K.eUOf (K.leafNN u)) (s := L_e0) (t := K.U) (fun u hu => (hLe0_mem u hu).2),
      Finset.card_eq_sum_card_fiberwise (f := K.eUOf) (s := FL_SU) (t := K.U) (fun v hv => (hSUPU_mem v (Finset.mem_union_left _ hv)).2),
      Finset.card_eq_sum_card_fiberwise (f := K.eUOf) (s := FL_PU) (t := K.U) (fun v hv => (hSUPU_mem v (Finset.mem_union_right _ hv)).2)]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    set cap := if K.H.card = 0 then max 10 (6 + 4 * K.E_iso.card) else max 10 (10 + 4 * K.E_iso.card + 2 * K.H.card)
    calc ∑ e ∈ K.U, ((A_MM_U.filter fun u => eMM u = e).card + (L_pb_U.filter fun u => K.eUOf u = e).card +
          2 * ((A_1L_U.filter fun u => y1L_p9 K (K.zMN u) = e).card +
               (H_1L.filter fun u => y1L_p9 K (K.leafNN u) = e).card +
               (F_1L.filter fun v => y1L_p9 K v = e).card +
               (B_e0.filter fun u => K.eUOf (K.zMN u) = e).card +
               (L_e0.filter fun u => K.eUOf (K.leafNN u) = e).card +
               (FL_SU.filter fun v => K.eUOf v = e).card +
               (FL_PU.filter fun v => K.eUOf v = e).card))
        ≤ ∑ _e ∈ K.U, cap := Finset.sum_le_sum fun e he =>
          p9_joint_u_weight_bound K A_MM_U eMM hAMMU_sub heMM_inj heMM_spec
            L_pb_U A_1L_U H_1L F_1L B_e0 L_e0 FL_SU FL_PU
            hLPBU_spec hLPBU_pair hLPBU_fib2 Finset.sdiff_subset
            (Finset.filter_subset _ _) hA1LU_fib1 Finset.Subset.rfl hH1L_fib1 Finset.Subset.rfl hF1L_fib1
            (fun u hu => (hBe0_mem u hu).1) hBe0_fib2 (fun u hu => (hLe0_mem u hu).1) hLe0_fib2
            (fun v hv => (hSUPU_mem v (Finset.mem_union_left _ hv)).1) hFLSU_fib1
            (fun v hv => (hSUPU_mem v (Finset.mem_union_right _ hv)).1) hFLPU_fib e he
      _ = cap * K.U.card := by simp [mul_comm]
  -- 4. Single `+ K2` from `ann_0a_pair_card_le` over `L_00 ∪ L_1A1A`:
  let kL : Fin s → Fin s × Fin s := fun u => minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u))
  let TL_00 := K.L_00.image kL
  let TL_1A1A := L_1A1A.image kL
  have hdisj_L00_1A1A : Disjoint K.L_00 L_1A1A := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).2 h1
  have hL00_1A1A_card : K.L_00.card + L_1A1A.card ≤ TL_00.card + TL_1A1A.card + K.H.card := by
    have hsub : K.L_00 ∪ L_1A1A ⊆ K.A_NN_hi_0A := Finset.union_subset (Finset.filter_subset _ _)
      (fun u hu => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1).1)
    have hle := (K.ann_0a_pair_card_le (K.L_00 ∪ L_1A1A) ((K.L_00 ∪ L_1A1A).image kL) hsub (fun u hu => Finset.mem_image_of_mem kL hu)).1
    rw [Finset.card_union_of_disjoint hdisj_L00_1A1A, Finset.image_union] at hle
    change K.L_00.card + L_1A1A.card ≤ (TL_00 ∪ TL_1A1A).card + K.H.card at hle
    have hu := Finset.card_union_le TL_00 TL_1A1A
    omega
  -- 5. Universal Mantel on `V = K.U` gives `Z_4 + TL_00 + FL_UU`:
  have hMantel_U := p9_mantel_on_vertex_set K K.U
  change 2 * (K.Z_4.card + TL_00.card + FL_UU.card) ≤ K.U.card * K.U.card ∧
      (K.R_1 = 0 → K.Z_4.card + TL_00.card + FL_UU.card ≤ K.U.card * (K.U.card - 1) / 2) at hMantel_U
  have hZ4_etc : K.Z_4.card + TL_00.card + FL_UU.card ≤
      if K.R_1 = 0 then K.U.card * (K.U.card - 1) / 2 else K.U.card * K.U.card / 2 := by
    by_cases hR0 : K.R_1 = 0
    · simp only [hR0, ↓reduceIte]; exact hMantel_U.2 hR0
    · simp only [hR0, ↓reduceIte]; have := hMantel_U.1; omega
  -- 6. Convex-quadratic fiber bound over `D_coll` with `W = 2 + K.U.card` for `B_coll2 + TL_1A1A + FL_SS + A_1L_S + B_coll1 + B_opp`:
  let fib : Fin 513 → Finset (Fin s) := fun a => K.S_1A.filter fun v => K.coordOf v = a
  let D_coll : Finset (Fin 513) := (K.S_1A.image K.coordOf).filter fun a => 2 ≤ (fib a).card
  have hsum_R1 : ∑ a ∈ D_coll, ((fib a).card - 1) = K.R_1 := by
    have hall_sum : ∑ a ∈ K.S_1A.image K.coordOf, ((fib a).card - 1) = K.R_1 := by
      have h1 : ∑ a ∈ K.S_1A.image K.coordOf, (fib a).card = K.S_1A.card :=
        (Finset.card_eq_sum_card_fiberwise (f := K.coordOf) (s := K.S_1A) (t := K.S_1A.image K.coordOf)
          (fun v hv => Finset.mem_image_of_mem K.coordOf hv)).symm
      have hpos : ∀ a ∈ K.S_1A.image K.coordOf, 1 ≤ (fib a).card := fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨v, hvS, rfl⟩
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, rfl⟩⟩
      have h2 : ∑ a ∈ K.S_1A.image K.coordOf, ((fib a).card - 1) + ∑ _a ∈ K.S_1A.image K.coordOf, 1 =
          ∑ a ∈ K.S_1A.image K.coordOf, (fib a).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hpos a ha)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
      unfold P8Ctx.R_1; omega
    rw [← hall_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot => ?_
    have hlt2 : (fib a).card < 2 := by by_contra hge; exact hnot (Finset.mem_filter.mpr ⟨ha, by omega⟩)
    omega
  have hSopp_le_sum : K.S_opp_coll.card ≤ ∑ a ∈ D_coll, (fib a).card := by
    have hsub : K.S_opp_coll ⊆ D_coll.biUnion fib := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, w, hwS, hcw, hpw⟩
      have hne : v ≠ w := fun h => by rw [h] at hpw; cases c : K.cInOf w <;> rw [c] at hpw <;> cases hpw
      have h2 : 2 ≤ (fib (K.coordOf v)).card := by
        have hp : ({v, w} : Finset (Fin s)) ⊆ fib (K.coordOf v) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hvS, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hwS, hcw⟩
        have := Finset.card_le_card hp; rw [Finset.card_pair hne] at this; exact this
      exact Finset.mem_biUnion.mpr ⟨K.coordOf v, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem K.coordOf hvS, h2⟩,
        Finset.mem_filter.mpr ⟨hvS, rfl⟩⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hQuad_le_sum : B_coll2.card + TL_1A1A.card + FL_SS.card ≤ ∑ a ∈ D_coll, ((fib a).card * (fib a).card / 2) := by
    have hBmem : ∀ u ∈ B_coll2, K.coordOf (K.leftChild (K.zMN u)) ∈ D_coll := fun u hu => by
      rcases Finset.mem_filter.mp hu with ⟨huR, hLS, hRS, hceq⟩
      have hne := (K.i0a_spec (Finset.mem_filter.mp (Finset.mem_sdiff.mp huR).1).2).2.2.1
      have h2 : 2 ≤ (fib (K.coordOf (K.leftChild (K.zMN u)))).card := by
        have hp : ({K.leftChild (K.zMN u), K.rightChild (K.zMN u)} : Finset (Fin s)) ⊆ fib (K.coordOf (K.leftChild (K.zMN u))) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hLS, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hRS, hceq.symm⟩
        have := Finset.card_le_card hp; rw [Finset.card_pair hne] at this; exact this
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem K.coordOf hLS, h2⟩
    have hTLmem : ∀ p ∈ TL_1A1A, K.coordOf p.1 ∈ D_coll := fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
      have hopp := Finset.mem_filter.mp (hL1A1A_opp u hu)
      have h1S := (Finset.mem_product.mp hopp.1).1; have h2S := (Finset.mem_product.mp hopp.1).2
      have hne : (kL u).1 ≠ (kL u).2 := ne_of_lt hopp.2.1
      have h2 : 2 ≤ (fib (K.coordOf (kL u).1)).card := by
        have hp' : ({(kL u).1, (kL u).2} : Finset (Fin s)) ⊆ fib (K.coordOf (kL u).1) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨h1S, rfl⟩
          · exact Finset.mem_filter.mpr ⟨h2S, hopp.2.2.1.symm⟩
        have := Finset.card_le_card hp'; rw [Finset.card_pair hne] at this; exact this
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem K.coordOf h1S, h2⟩
    have hFmem : ∀ v ∈ FL_SS, K.coordOf (K.leftChild v) ∈ D_coll := fun v hv => by
      have hopp := Finset.mem_filter.mp (hFLSS_opp v hv)
      have h1S := (Finset.mem_product.mp hopp.1).1; have h2S := (Finset.mem_product.mp hopp.1).2
      have hLS := (Finset.mem_filter.mp hv).2.1; have hRS := (Finset.mem_filter.mp hv).2.2
      have hceq : K.coordOf (K.leftChild v) = K.coordOf (K.rightChild v) := by
        have h := hopp.2.2.1; unfold minMaxPairP8 at h; split_ifs at h; exact h; exact h.symm
      have hne := (K.i0a_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2).2.2.1
      have h2 : 2 ≤ (fib (K.coordOf (K.leftChild v))).card := by
        have hp' : ({K.leftChild v, K.rightChild v} : Finset (Fin s)) ⊆ fib (K.coordOf (K.leftChild v)) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hLS, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hRS, hceq.symm⟩
        have := Finset.card_le_card hp'; rw [Finset.card_pair hne] at this; exact this
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem K.coordOf hLS, h2⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := fun u : Fin s => K.coordOf (K.leftChild (K.zMN u))) (s := B_coll2) (t := D_coll) hBmem,
      Finset.card_eq_sum_card_fiberwise (f := fun p : Fin s × Fin s => K.coordOf p.1) (s := TL_1A1A) (t := D_coll) hTLmem,
      Finset.card_eq_sum_card_fiberwise (f := fun v : Fin s => K.coordOf (K.leftChild v)) (s := FL_SS) (t := D_coll) hFmem,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hM := (p9_mantel_on_vertex_set K (fib a)).1
    have hBa_sub : (B_coll2.filter fun u => K.coordOf (K.leftChild (K.zMN u)) = a) ⊆
        K.A_MN_0A.filter fun u => K.leftChild (K.zMN u) ∈ fib a ∧ K.rightChild (K.zMN u) ∈ fib a := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huB, hca⟩
      rcases Finset.mem_filter.mp huB with ⟨huR, hLS, hRS, hceq⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huR).1,
        Finset.mem_filter.mpr ⟨hLS, hca⟩, Finset.mem_filter.mpr ⟨hRS, hceq.symm.trans hca⟩⟩
    have hTLa_sub : (TL_1A1A.filter fun p => K.coordOf p.1 = a) ⊆
        (K.A_NN_hi_0A.filter fun u => K.leftChild (K.leafNN u) ∈ fib a ∧ K.rightChild (K.leafNN u) ∈ fib a).image kL := by
      intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpTL, hca⟩
      rcases Finset.mem_image.mp hpTL with ⟨u, huL, rfl⟩
      have hopp := Finset.mem_filter.mp (hL1A1A_opp u huL)
      have h1S := (Finset.mem_product.mp hopp.1).1; have h2S := (Finset.mem_product.mp hopp.1).2
      have h1f : (kL u).1 ∈ fib a := Finset.mem_filter.mpr ⟨h1S, hca⟩
      have h2f : (kL u).2 ∈ fib a := Finset.mem_filter.mpr ⟨h2S, hopp.2.2.1.symm.trans hca⟩
      have hLRf : K.leftChild (K.leafNN u) ∈ fib a ∧ K.rightChild (K.leafNN u) ∈ fib a := by
        dsimp only [kL, minMaxPairP8] at h1f h2f; split_ifs at h1f h2f <;> exact ⟨‹_›, ‹_›⟩
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp huL).1).1).1, hLRf⟩, rfl⟩
    have hFa_sub : (FL_SS.filter fun v => K.coordOf (K.leftChild v) = a) ⊆
        F_0A.filter fun v => K.leftChild v ∈ fib a ∧ K.rightChild v ∈ fib a := by
      intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvS, hca⟩
      rcases Finset.mem_filter.mp hvS with ⟨hv0A, hLS, hRS⟩
      have hopp := Finset.mem_filter.mp (hFLSS_opp v hvS)
      have hceq : K.coordOf (K.leftChild v) = K.coordOf (K.rightChild v) := by
        have h := hopp.2.2.1; unfold minMaxPairP8 at h; split_ifs at h; exact h; exact h.symm
      exact Finset.mem_filter.mpr ⟨hv0A, Finset.mem_filter.mpr ⟨hLS, hca⟩, Finset.mem_filter.mpr ⟨hRS, hceq.symm.trans hca⟩⟩
    have h1 := Finset.card_le_card hBa_sub
    have h2 := Finset.card_le_card hTLa_sub
    have h3 := Finset.card_le_card hFa_sub
    change 2 * ((K.A_MN_0A.filter fun u => K.leftChild (K.zMN u) ∈ fib a ∧ K.rightChild (K.zMN u) ∈ fib a).card +
      ((K.A_NN_hi_0A.filter fun u => K.leftChild (K.leafNN u) ∈ fib a ∧ K.rightChild (K.leafNN u) ∈ fib a).image kL).card +
      (F_0A.filter fun v => K.leftChild v ∈ fib a ∧ K.rightChild v ∈ fib a).card) ≤
      (fib a).card * (fib a).card at hM
    omega
  have hcoll2_bound :
      2 * (B_coll2.card + TL_1A1A.card + FL_SS.card + A_1L_S.card + B_coll1.card + B_opp.card) ≤
      if K.R_1 = 0 then 0 else
        max ((K.R_1 + 1) * (K.R_1 + 1) + 2 * (2 + K.U.card) * (K.R_1 + 1))
            (4 * K.R_1 + 4 * (2 + K.U.card) * K.R_1) := by
    have hconv := p9_fiber_convex_bound D_coll (fun a => (fib a).card) K.R_1 (2 + K.U.card)
      (fun a ha => (Finset.mem_filter.mp ha).2) hsum_R1
    have hlin : A_1L_S.card + B_coll1.card + B_opp.card ≤ (2 + K.U.card) * ∑ a ∈ D_coll, (fib a).card := by
      have h1 : A_1L_S.card + B_coll1.card + B_opp.card ≤ (2 + K.U.card) * K.S_opp_coll.card := by
        have := Nat.add_mul 2 K.U.card K.S_opp_coll.card; rw [mul_comm K.U.card] at this; omega
      exact le_trans h1 (Nat.mul_le_mul_left _ hSopp_le_sum)
    split_ifs at hconv ⊢ <;> omega
  -- 7. Trigger `part3_arith_contra_p9`!
  have hlt256 := part3_arith_contra_p9 K.R_1 K.E_iso.card K.H.card K.U.card K.I_2L.card K.I_0L.card hsum10
  dsimp only at hlt256
  by_cases hH0 : K.H.card = 0
  · have hH_em : K.H = ∅ := Finset.card_eq_zero.mp hH0
    have hhi0 : K.A_NN_hi = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
      have := (K.ann_hi_spec hu).1; rw [hH_em] at this; exact Finset.notMem_empty _ this
    have hhi_card0 : K.A_NN_hi.card = 0 := by rw [hhi0]; simp
    have hL00_0 : K.L_00.card = 0 := by
      have hsub : K.L_00 ⊆ K.A_NN_hi := fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
      rw [hhi0] at hsub; rw [Finset.subset_empty.mp hsub]; simp
    have hLrem0 : L_rem.card = 0 := by
      have hsub : L_rem ⊆ K.A_NN_hi := fun u hu => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
      rw [hhi0] at hsub; rw [Finset.subset_empty.mp hsub]; simp
    simp only [hH0, ↓reduceIte] at hlt256 hU_weight_sum
    omega
  · simp only [hH0, ↓reduceIte] at hlt256 hU_weight_sum
    omega

private theorem b2_exact_simplified_ge_518_p9 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (e : ℕ) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hO_card : (Finset.univ.image gOut).card = 256)
    (hnl : 256 ≤ P.nonlinearGateCount + e)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j)) :
    518 ≤ s + e :=
  part3_ge_518 ⟨Cmat, hCmat, P, neg, gOut, Finset.univ.image gOut, rfl, hO_card, hnorm, hno0, htrace_out⟩ e hnl

/-- **FULL-`B_2` SYMBOLIC BREAKTHROUGH (`518 ≤ g`, `2n + 6`, `+2` Gates Past Push #8's `516`!):**
Every full-16-gate `B2Program 513 g` with symbolic outputs solving Bitcoin's exact 256-bit
`secp256k1` ECDLP has **at least `518` gates**! -/
theorem secp256k1_exact_b2_sym_size_ge_518 {g : ℕ} (P : B2Program 513 g)
    (outs : Fin 256 → B2SymWire 513 g) (hP : SolvesSecpExactB2Sym P outs) :
    518 ≤ g := by
  obtain ⟨Cmat, hCmat, s, e, Q, neg, gOut, hsz_eq, hO_card, hnl, hnorm, hno0, htrace_out, _, _⟩ :=
    b2_sym_simplify_p8 P outs hP
  have h518 := b2_exact_simplified_ge_518_p9 Cmat hCmat Q e neg gOut hO_card hnl hnorm hno0 htrace_out
  omega

/-- **FULL-`B_2` CIRCUIT BREAKTHROUGH (`518 ≤ C.size`, `2n + 6`, `+2` Gates Past Push #8's `516`!):**
Every unrestricted full-16-gate `B2Circuit 513 256` (unit-cost `XOR`/`XNOR`, arbitrary depth)
solving Bitcoin's exact 256-bit `secp256k1` ECDLP has **at least `518` gates**! -/
theorem secp256k1_exact_b2_size_ge_518 (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C) :
    518 ≤ C.size :=
  secp256k1_exact_b2_sym_size_ge_518 C.program (fun j => .wire false (C.outputs j)) fun x => by
    have hx := hC x
    unfold solvesSecpAtB2 B2Circuit.eval at hx
    have hfun : (fun j => (B2SymWire.wire false (C.outputs j)).eval C.program
        (encodeSecpPoint (x • Secp256k1.gen))) =
        fun j => C.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (C.outputs j) := by
      funext j; simp [B2SymWire.eval]
    rw [hfun]; exact hx

/-- **UPGRADED BITCOIN `secp256k1` `XOR`-BUDGET TRADEOFF v2 (`TC0FunnelFloor` + Push #9):**
EVERY full-16-gate `B2Circuit 513 256` solving exact 256-bit Bitcoin `secp256k1` ECDLP satisfies:
1. **`785 ≤ C.nonlinearGateCount + 3 * C.linearGateCount`** (`+2` past `TC0FunnelFloor`'s `783`),
2. **`785 ≤ C.size + 2 * C.linearGateCount`** (`+2` past `TC0FunnelFloor`'s `783`),
3. **`518 ≤ C.size`** (`+2` past Push #8's `516`)! -/
theorem secp256k1_exact_b2_xor_budget_tradeoff_v2 (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) :
    785 ≤ C.nonlinearGateCount + 3 * C.linearGateCount ∧
    785 ≤ C.size + 2 * C.linearGateCount ∧
    518 ≤ C.size := by
  have h785 : 785 ≤ binaryGateCount (b2Circuit_to_boolCircuit C) :=
    secp256k1_exact_u2_binaryGateCount_ge_785 (b2Circuit_to_boolCircuit C) hC.toBoolCircuit
  rw [b2Circuit_to_boolCircuit_binaryGateCount] at h785
  have hsum := C.linear_add_nonlinear_le_size
  have h518 := secp256k1_exact_b2_size_ge_518 C hC
  exact ⟨h785, by omega, h518⟩

/-- **UPGRADED MANDATORY `XOR`/`XNOR` RECRUITMENT THEOREM v2 ON EXACT `secp256k1` ECDLP:**
1. Unconditionally: **`(785 - C.size + 1) / 2 ≤ C.linearGateCount`**,
2. Under any `XOR` budget `C.linearGateCount ≤ X`: **`785 - 2 * X ≤ C.size`** and
   **`785 - 3 * X ≤ C.nonlinearGateCount`**,
3. At the Push #9 full-`B_2` frontier `C.size = 518`: **`134 ≤ C.linearGateCount`** and
   **`258 * C.size < 1000 * C.linearGateCount`** (`> 25.8%` `XOR`/`XNOR` density)! -/
theorem secp256k1_small_b2_must_recruit_xor_v2 (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) :
    (785 - C.size + 1) / 2 ≤ C.linearGateCount ∧
    (∀ X : ℕ, C.linearGateCount ≤ X →
      785 - 2 * X ≤ C.size ∧ 785 - 3 * X ≤ C.nonlinearGateCount) ∧
    (C.size = 518 → 134 ≤ C.linearGateCount ∧ 258 * C.size < 1000 * C.linearGateCount) := by
  obtain ⟨hnl, hsz, _⟩ := secp256k1_exact_b2_xor_budget_tradeoff_v2 C hC
  refine ⟨by omega, fun X hX => ⟨by omega, by omega⟩, fun h518 => ?_⟩
  omega

end RhoFloor.ConcreteCircuitPush9

