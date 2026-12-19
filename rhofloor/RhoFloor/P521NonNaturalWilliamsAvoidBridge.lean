module

public import RhoFloor.WilliamsAlgorithmicFloor
public import RhoFloor.P521ConcretePvsNPBridge
public import RhoFloor.P521ConcreteBoolCircuitFloors

/-!
# Shield 34 — Non-Natural Williams `#SAT`/`CAPP` & Range-Avoidance (`Avoid`) Bridge for Literal `NIST P-521`

This module closes the non-natural circuit-analysis and `Avoid`-reduction track for literal
`NIST P-521` (`secp521r1`, `y² = x³ - 3x + b₅₂₁` over `𝔽_{2^521 - 1}`), giving exact `P-521`
peers to `WilliamsAlgorithmicFloor`'s `secp256k1` circuit-analysis corollaries and isolating the
exact minimal missing reduction from `#SAT`-driven Range Avoidance (`E^{#SAT} ⊄ P/poly`) to
`NIST P-521` / uniform ECDLP:

1. **Section 1 — Literal `NIST P-521` `#SAT` & `CAPP` Curve-Agreement & Distinguisher-Gap Corollaries:**
   * **`p521CurveEqBool` & `p521CurveEqBool_eq_true_iff`:** Concrete 1042-bit `NIST P-521` affine
     curve-equation predicate (`x < p521_p ∧ y < p521_p ∧ p521_affCurve.Equation x y`).
   * **`p521_sharpSAT_counts_curve_agreement`:** Exact `#SAT` disagreement count, agreement count,
     `acceptProb = p521XAgreementProb C`, and single-query equivalence certificate across all `2^521`
     inputs against `P521ConcreteBoolCircuitFloors.isValidP521XBool521`.
   * **`p521_sharpSAT_counts_affCurve_agreement`:** Exact `#SAT` disagreement/agreement counts and
     single-query equivalence across all `2^1042` `(x, y)` bit pairs for `y² = x³ - 3x + b₅₂₁ mod p₅₂₁`.
   * **`p521_capp_decides_distinguisher_gap`:** Deterministic `gap`-biased circuit distinguisher
     detector on `NIST P-521` from any `ε < gap / 2` `CAPP` solver.
2. **Section 2 — Non-Naturality & Razborov–Pich Proof-Naturality Bypass at Literal `n = 521`:**
   * **`p521_williams_diag_evades_natural_proofs`:** Instantiates Williams's `#SAT`-driven
     diagonalization at literal `n = 521`, proving the resulting target `fStar : TruthTable 521`
     has singleton property `singletonDiagProp fStar` that is simultaneously **Useful** against
     size `s`, **NOT Large** (`1 / 2^(2^521) < 2^(-521)`), **NOT Natural** (dodging Razborov–Rudich),
     and **NOT Proof-Natural** for every `CircuitLBProofSystem 521 s` (dodging Razborov–Pich!).
   * **`p521_prf_natural_lockout_vs_williams_non_natural_bypass`:** Explicitly pairs Shield 31's
     `P-521` PRF → `MCSP ∉ P/poly` natural-proofs lockout with Williams's non-natural bypass at
     `n = 521`.
3. **Section 3 — Exact Minimal Missing Reduction from `#SAT`-Driven `Avoid` to `NIST P-521` & Uniform ECDLP:**
   * **`p521_fixed_size_lower_bound_of_reduction_from_avoid`:** Finite-instance transfer at literal
     `521` bits: any reduction from Williams's `#SAT`-`Avoid` hard function `fStar : TruthTable 521`
     (hard against size `s`) to ANY `1043`-bit `NIST P-521` ECDLP bit oracle `g` with overhead `φ`
     unconditionally forces `s < φ D.size` for every `BoolCircuit 1043 1` computing `g`!
   * **`p521_anchored_ecdlp_not_Ppoly_of_avoid_reduction` & `p521_anchored_ecdlp_not_Ppoly_of_explicitHardFamily_reduction`:**
     Instantiates `SubexpCountingBridge`'s `#SAT`-`Avoid` → `ECDLPBit ∉ P/poly` bridge on the
     `NIST P-521`-anchored family `p521AnchoredKMin` (`p521AnchoredKMin 521 = p521_n`), isolating
     the exact single missing polynomial-size reduction `PolyReducesToECDLPBit`.
   * **`p521_target_not_Ppoly_of_explicitHardFamily_reduction`:** Generic polynomial-size reduction
     transfer from `SubexpCountingBridge.explicitHardFamily A` to ANY explicit target family
     `T : ∀ ℓ, (Fin (inBits ℓ) → Bool) → Bool`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 522

namespace RhoFloor.P521NonNaturalWilliamsAvoidBridge

open scoped BigOperators
open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521ConcreteBoolCircuitFloors
open RhoFloor.P521ConcretePvsNPBridge
open RhoFloor.SubexpCountingBridge
open RhoFloor.RazborovPichUnprovabilityFloor
open RhoFloor.WilliamsAlgorithmicFloor

/-! ## Section 1: Literal `NIST P-521` `#SAT` & `CAPP` Curve-Agreement Corollaries -/

/-- Concrete 1042-bit `NIST P-521` affine curve-equation predicate `y² = x³ - 3x + b₅₂₁ (mod p₅₂₁)`
with canonical field bounds `x < p521_p ∧ y < p521_p`. Written additively as
`(y² + 3x) % p521_p = (x³ + b₅₂₁) % p521_p` to avoid underflow. -/
def p521CurveEqBool (xy : WilliamsAlgorithmicFloor.Bits 1042) : Bool :=
  let x : ℕ := decodeNat (fun i : Fin 521 => xy ⟨i.val, by omega⟩)
  let y : ℕ := decodeNat (fun i : Fin 521 => xy ⟨i.val + 521, by omega⟩)
  decide (x < p521_p) &&
    decide (y < p521_p) &&
    decide ((y * y + 3 * x) % p521_p = (x * x % p521_p * x + p521_b) % p521_p)

/-- Exact equivalence between `p521CurveEqBool` and Mathlib's `p521_affCurve.Equation` with
canonical field bounds `x < p521_p ∧ y < p521_p`. -/
theorem p521CurveEqBool_eq_true_iff (xy : WilliamsAlgorithmicFloor.Bits 1042) :
    p521CurveEqBool xy = true ↔
      let x : ℕ := decodeNat (fun i : Fin 521 => xy ⟨i.val, by omega⟩)
      let y : ℕ := decodeNat (fun i : Fin 521 => xy ⟨i.val + 521, by omega⟩)
      x < p521_p ∧ y < p521_p ∧
        p521_affCurve.Equation (x : ZMod p521_p) (y : ZMod p521_p) := by
  unfold p521CurveEqBool
  set x : ℕ := decodeNat (fun i : Fin 521 => xy ⟨i.val, by omega⟩)
  set y : ℕ := decodeNat (fun i : Fin 521 => xy ⟨i.val + 521, by omega⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [WeierstrassCurve.Affine.equation_iff]
  change (y * y + 3 * x) % p521_p = (x * x % p521_p * x + p521_b) % p521_p ↔
    (y : ZMod p521_p) ^ 2 + 0 * (x : ZMod p521_p) * (y : ZMod p521_p) +
      0 * (y : ZMod p521_p) =
    (x : ZMod p521_p) ^ 3 + 0 * (x : ZMod p521_p) ^ 2 +
      (-3 : ZMod p521_p) * (x : ZMod p521_p) + (p521_b : ZMod p521_p)
  simp only [zero_mul, add_zero]
  have hlhs : (((y * y + 3 * x) % p521_p : ℕ) : ZMod p521_p) =
      (y : ZMod p521_p) ^ 2 + 3 * (x : ZMod p521_p) := by
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hrhs : (((x * x % p521_p * x + p521_b) % p521_p : ℕ) : ZMod p521_p) =
      (x : ZMod p521_p) ^ 3 + (p521_b : ZMod p521_p) := by
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]; ring
  constructor
  · intro h
    have hz : (y : ZMod p521_p) ^ 2 + 3 * (x : ZMod p521_p) =
        (x : ZMod p521_p) ^ 3 + (p521_b : ZMod p521_p) := by
      rw [← hlhs, ← hrhs, h]
    linear_combination hz
  · intro h
    have hz : (((y * y + 3 * x) % p521_p : ℕ) : ZMod p521_p) =
        (((x * x % p521_p * x + p521_b) % p521_p : ℕ) : ZMod p521_p) := by
      rw [hlhs, hrhs]; linear_combination h
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ p521_p_prime.pos),
        ZMod.val_natCast_of_lt (Nat.mod_lt _ p521_p_prime.pos)] at hv
    exact hv

/-- Exact agreement probability of a 521-bit `BoolCircuit 521 1` against literal `NIST P-521`'s
`P521ConcreteBoolCircuitFloors.isValidP521XBool521` across all `2^521` inputs. -/
noncomputable def p521XAgreementProb (C : BoolCircuit 521 1) : ℚ :=
  ((Finset.univ.filter fun x : WilliamsAlgorithmicFloor.Bits 521 =>
      evalBool1 C x = isValidP521XBool521 x).card : ℚ) / (2 ^ 521 : ℚ)

private theorem card_filter_univ_congr_p521 {α : Type*} [Fintype α] {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x : α, p x ↔ q x) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card :=
  Finset.card_bij (fun x _ => x)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, (h x).mp (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ hxy => hxy)
    (fun x hx => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, (h x).mpr (Finset.mem_filter.mp hx).2⟩, rfl⟩)

/-- **HEADLINE 34A — Exact `#SAT` Curve-Agreement & Equivalence Certifier on Literal `NIST P-521`:**
Exact `P-521` peer to `WilliamsAlgorithmicFloor.secp256k1_sharpSAT_counts_curve_agreement`.
Given any reference circuit `C_curve : BoolCircuit 521 1` computing `isValidP521XBool521` and any
candidate `C : BoolCircuit 521 1`:
1. `sharpSAT (xorCircuit C C_curve)` equals the exact disagreement count across all `2^521` inputs;
2. `sharpSAT (notCircuit (xorCircuit C C_curve))` equals the exact agreement count across all `2^521` inputs;
3. `acceptProb (notCircuit (xorCircuit C C_curve)) = p521XAgreementProb C`;
4. `sharpSAT (xorCircuit C C_curve) = 0 ↔ ∀ x, evalBool1 C x = isValidP521XBool521 x`. -/
theorem p521_sharpSAT_counts_curve_agreement (C C_curve : BoolCircuit 521 1)
    (hcurve : ∀ x : WilliamsAlgorithmicFloor.Bits 521, evalBool1 C_curve x = isValidP521XBool521 x) :
    sharpSAT (xorCircuit C C_curve) =
      (Finset.univ.filter fun x : WilliamsAlgorithmicFloor.Bits 521 =>
        evalBool1 C x ≠ isValidP521XBool521 x).card ∧
    sharpSAT (notCircuit (xorCircuit C C_curve)) =
      (Finset.univ.filter fun x : WilliamsAlgorithmicFloor.Bits 521 =>
        evalBool1 C x = isValidP521XBool521 x).card ∧
    acceptProb (notCircuit (xorCircuit C C_curve)) = p521XAgreementProb C ∧
    (sharpSAT (xorCircuit C C_curve) = 0 ↔
      ∀ x : WilliamsAlgorithmicFloor.Bits 521, evalBool1 C x = isValidP521XBool521 x) := by
  have hdis : sharpSAT (xorCircuit C C_curve) =
      (Finset.univ.filter fun x : WilliamsAlgorithmicFloor.Bits 521 =>
        evalBool1 C x ≠ isValidP521XBool521 x).card := by
    rw [sharpSAT_xor_eq_disagreeCount]
    exact card_filter_univ_congr_p521 fun x => by rw [hcurve x]
  have hag : sharpSAT (notCircuit (xorCircuit C C_curve)) =
      (Finset.univ.filter fun x : WilliamsAlgorithmicFloor.Bits 521 =>
        evalBool1 C x = isValidP521XBool521 x).card := by
    unfold sharpSAT
    exact card_filter_univ_congr_p521 fun x => by
      rw [eval_notCircuit, eval_xorCircuit, hcurve x]
      cases evalBool1 C x <;> cases isValidP521XBool521 x <;> decide
  have hap : acceptProb (notCircuit (xorCircuit C C_curve)) = p521XAgreementProb C := by
    unfold acceptProb p521XAgreementProb
    rw [hag]
  have heq : sharpSAT (xorCircuit C C_curve) = 0 ↔
      ∀ x : WilliamsAlgorithmicFloor.Bits 521, evalBool1 C x = isValidP521XBool521 x := by
    rw [← circuitEquiv_iff_sharpSAT_xor_eq_zero C C_curve]
    exact ⟨fun h x => (h x).trans (hcurve x), fun h x => (h x).trans (hcurve x).symm⟩
  exact ⟨hdis, hag, hap, heq⟩

/-- **HEADLINE 34B — Exact `#SAT` Affine Curve-Equation Agreement Certifier on Literal `NIST P-521`:**
Exact `P-521` peer to `WilliamsAlgorithmicFloor.secp256k1_sharpSAT_counts_affCurve_agreement`
across all `2^1042` `(x, y)` bit pairs for `y² = x³ - 3x + b₅₂₁ (mod p₅₂₁)`. -/
theorem p521_sharpSAT_counts_affCurve_agreement (C C_eq : BoolCircuit 1042 1)
    (heq_ref : ∀ xy : WilliamsAlgorithmicFloor.Bits 1042, evalBool1 C_eq xy = p521CurveEqBool xy) :
    sharpSAT (xorCircuit C C_eq) =
      (Finset.univ.filter fun xy : WilliamsAlgorithmicFloor.Bits 1042 =>
        evalBool1 C xy ≠ p521CurveEqBool xy).card ∧
    sharpSAT (notCircuit (xorCircuit C C_eq)) =
      (Finset.univ.filter fun xy : WilliamsAlgorithmicFloor.Bits 1042 =>
        evalBool1 C xy = p521CurveEqBool xy).card ∧
    (sharpSAT (xorCircuit C C_eq) = 0 ↔
      ∀ xy : WilliamsAlgorithmicFloor.Bits 1042, evalBool1 C xy = p521CurveEqBool xy) := by
  have hdis : sharpSAT (xorCircuit C C_eq) =
      (Finset.univ.filter fun xy : WilliamsAlgorithmicFloor.Bits 1042 =>
        evalBool1 C xy ≠ p521CurveEqBool xy).card := by
    rw [sharpSAT_xor_eq_disagreeCount]
    exact card_filter_univ_congr_p521 fun xy => by rw [heq_ref xy]
  have hag : sharpSAT (notCircuit (xorCircuit C C_eq)) =
      (Finset.univ.filter fun xy : WilliamsAlgorithmicFloor.Bits 1042 =>
        evalBool1 C xy = p521CurveEqBool xy).card := by
    unfold sharpSAT
    exact card_filter_univ_congr_p521 fun xy => by
      rw [eval_notCircuit, eval_xorCircuit, heq_ref xy]
      cases evalBool1 C xy <;> cases p521CurveEqBool xy <;> decide
  have heq : sharpSAT (xorCircuit C C_eq) = 0 ↔
      ∀ xy : WilliamsAlgorithmicFloor.Bits 1042, evalBool1 C xy = p521CurveEqBool xy := by
    rw [← circuitEquiv_iff_sharpSAT_xor_eq_zero C C_eq]
    exact ⟨fun h xy => (h xy).trans (heq_ref xy), fun h xy => (h xy).trans (heq_ref xy).symm⟩
  exact ⟨hdis, hag, heq⟩

/-- **HEADLINE 34C — Literal `NIST P-521` `CAPP` Distinguisher-Gap Detector:**
Exact `P-521` peer to `WilliamsAlgorithmicFloor.secp256k1_capp_decides_distinguisher_gap`.
Any `CAPP` solver with additive error `ε < gap / 2` deterministically separates unbiased `P-521`
abscissa predictors (`p521XAgreementProb C = 1/2`) from `gap`-biased distinguishers! -/
theorem p521_capp_decides_distinguisher_gap {𝒞 : BoolCircuit 521 1 → Prop}
    {ε gap : ℚ} {est : BoolCircuit 521 1 → ℚ}
    (hCAPP : IsCAPPSolver 𝒞 ε est) (hε : ε < gap / 2)
    (C C_curve : BoolCircuit 521 1)
    (hcurve : ∀ x : WilliamsAlgorithmicFloor.Bits 521, evalBool1 C_curve x = isValidP521XBool521 x)
    (hmem : 𝒞 (notCircuit (xorCircuit C C_curve))) :
    let C_agree := notCircuit (xorCircuit C C_curve)
    (p521XAgreementProb C = (1 : ℚ) / 2 → |est C_agree - (1 : ℚ) / 2| < gap / 2) ∧
    (gap ≤ |p521XAgreementProb C - (1 : ℚ) / 2| → gap / 2 < |est C_agree - (1 : ℚ) / 2|) := by
  have hag := (p521_sharpSAT_counts_curve_agreement C C_curve hcurve).2.2.1
  have hgap := capp_decides_distinguisher_gap (baseline := (1 : ℚ) / 2) hCAPP hε hmem
  simpa only [hag] using hgap

/-! ## Section 2: Non-Naturality & Razborov–Pich Bypass at Literal `n = 521` -/

/-- **HEADLINE 34D — Simultaneous Usefulness, Razborov–Rudich Non-Naturality, and Razborov–Pich
Proof-Naturality Bypass on Williams's `#SAT` Diagonalizer at Literal `n = 521`:**
For any size bound `s` with `encBits 521 s < 2^521` and any exact `#SAT` oracle `O` on prefix
extensions of `universalTruthTableGen 521 s`, the diagonalized `521`-bit function `fStar` has
singleton property `singletonDiagProp fStar` that:
1. IS **Useful** against size `s` (`NaturalProofs.IsUseful (singletonDiagProp fStar) s`);
2. FAILS **Largeness** (`¬ NaturalProofs.IsLarge ... 1 (2^521)`);
3. FAILS **Naturality** (`¬ NaturalProofs.IsNaturalProperty ... 1 (2^521) t s`);
4. **Evades Razborov–Pich Proof-Naturality** (`¬ IsProofNatural PS p 1 (2^521) t`) for EVERY
   propositional lower-bound proof system `PS : CircuitLBProofSystem 521 s` whose short proofs
   certify `fStar`! -/
theorem p521_williams_diag_evades_natural_proofs {s t : ℕ}
    (h : SubexpCountingBridge.encBits 521 s < 2 ^ 521)
    (O : BoolCircuit (SubexpCountingBridge.encBits 521 s) 1 → ℕ)
    (hO : ∀ C : BoolCircuit (SubexpCountingBridge.encBits 521 s) 1,
      C.size ≤ (SubexpCountingBridge.universalTruthTableGen 521 s).size +
        2 * (SubexpCountingBridge.encBits 521 s + 1) + 1 →
      O C = sharpSAT C) :
    let fStar : NaturalProofs.TruthTable 521 :=
      RangeAvoidance.unpackTruthTable
        (avoidBitByBitExact O (SubexpCountingBridge.universalTruthTableGen 521 s) h)
    NaturalProofs.IsUseful (singletonDiagProp fStar) s ∧
      ¬ NaturalProofs.IsLarge (singletonDiagProp fStar) 1 (2 ^ 521) ∧
      ¬ NaturalProofs.IsNaturalProperty (singletonDiagProp fStar) 1 (2 ^ 521) t s ∧
      (∀ (PS : CircuitLBProofSystem 521 s) (p : ℕ),
        (∀ g : NaturalProofs.TruthTable 521, HasShortLBProof PS p g ↔ singletonDiagProp fStar g) →
        ¬ IsProofNatural PS p 1 (2 ^ 521) t) := by
  have h1 : (1 : ℕ) ≤ 521 := by omega
  have hw := williams_diag_useful_yet_not_natural (n := 521) (s := s) (t := t) h1 h O hO
  refine ⟨hw.1, hw.2.1, hw.2.2, fun PS p hsing => ?_⟩
  exact williams_singleton_evades_proof_naturality h1 PS _ hsing

/-- **HEADLINE 34E — Combined `NIST P-521` PRF Natural-Proofs Lockout vs. Williams Non-Natural Bypass:**
Formally contrasts why any secure small-circuit `NIST P-521` PRF forbids `MCSP` circuits (and all
large/constructive Razborov–Rudich natural proofs), while Williams's `#SAT`-driven singleton
diagonalizer at `n = 521` remains strictly **Useful** yet **Non-Natural** and **Non-Proof-Natural**. -/
theorem p521_prf_natural_lockout_vs_williams_non_natural_bypass
    {m K sPRF tPRF sDiag tDiag : ℕ}
    (hK : 0 < K)
    (F : Fin K → NaturalProofs.TruthTable m)
    (hF_small : ∀ k : Fin K, RangeAvoidance.ComputableInSize m sPRF (F k))
    (hF_sec : NaturalProofs.IsSecurePRF F tPRF 1 2)
    (hShannon : 2 * ((m + sPRF + 1) * (5 * (m + sPRF + 1) ^ 2) ^ sPRF) ≤ 2 ^ (2 ^ m))
    (hDiag : SubexpCountingBridge.encBits 521 sDiag < 2 ^ 521)
    (O : BoolCircuit (SubexpCountingBridge.encBits 521 sDiag) 1 → ℕ)
    (hO : ∀ C : BoolCircuit (SubexpCountingBridge.encBits 521 sDiag) 1,
      C.size ≤ (SubexpCountingBridge.universalTruthTableGen 521 sDiag).size +
        2 * (SubexpCountingBridge.encBits 521 sDiag + 1) + 1 →
      O C = sharpSAT C) :
    (¬ ∃ D : BoolCircuit (2 ^ m) 1,
        D.size ≤ tPRF ∧
        ∀ T : NaturalProofs.TruthTable m,
          evalBool D (NaturalProofs.packTruthTable T) 0 = mcspPredicate m sPRF T) ∧
    (let fStar : NaturalProofs.TruthTable 521 :=
        RangeAvoidance.unpackTruthTable
          (avoidBitByBitExact O (SubexpCountingBridge.universalTruthTableGen 521 sDiag) hDiag)
     NaturalProofs.IsUseful (singletonDiagProp fStar) sDiag ∧
       ¬ NaturalProofs.IsNaturalProperty (singletonDiagProp fStar) 1 (2 ^ 521) tDiag sDiag) :=
  have hw := p521_williams_diag_evades_natural_proofs (s := sDiag) (t := tDiag) hDiag O hO
  ⟨p521_prf_security_forbids_mcsp_circuit hK F hF_small hF_sec hShannon, ⟨hw.1, hw.2.2.1⟩⟩

/-! ## Section 3: Exact Minimal Missing Reduction from `#SAT`-Driven `Avoid` to `NIST P-521` & Uniform ECDLP -/

/-- **HEADLINE 34F — Finite-Instance Transfer at Literal `521` Bits:**
Given Williams's `#SAT`-`Avoid` hard function `fStar : TruthTable 521` (provably outside size `s`),
if `fStar` reduces to ANY `1043`-bit `NIST P-521` ECDLP bit oracle `g : Bits 1043 → Bool` with
circuit-size overhead `φ : ℕ → ℕ`, then EVERY `BoolCircuit 1043 1` computing `g` satisfies
`s < φ D.size`! -/
theorem p521_fixed_size_lower_bound_of_reduction_from_avoid {s : ℕ}
    (h : SubexpCountingBridge.encBits 521 s < 2 ^ 521)
    (O : BoolCircuit (SubexpCountingBridge.encBits 521 s) 1 → ℕ)
    (hO : ∀ C : BoolCircuit (SubexpCountingBridge.encBits 521 s) 1,
      C.size ≤ (SubexpCountingBridge.universalTruthTableGen 521 s).size +
        2 * (SubexpCountingBridge.encBits 521 s + 1) + 1 →
      O C = sharpSAT C)
    (g : WilliamsAlgorithmicFloor.Bits 1043 → Bool)
    (φ : ℕ → ℕ)
    (hRed : ∀ D : BoolCircuit 1043 1,
      (∀ x : WilliamsAlgorithmicFloor.Bits 1043, evalBool D x 0 = g x) →
      RangeAvoidance.ComputableInSize 521 (φ D.size)
        (RangeAvoidance.unpackTruthTable
          (avoidBitByBitExact O (SubexpCountingBridge.universalTruthTableGen 521 s) h))) :
    ∀ D : BoolCircuit 1043 1,
      (∀ x : WilliamsAlgorithmicFloor.Bits 1043, evalBool D x 0 = g x) →
      s < φ D.size := by
  intro D hD
  have hdiag := (williams_direct_diagonalization_from_sharpSAT h O hO).1
  obtain ⟨C, hC_le, hC_eval⟩ := hRed D hD
  by_contra hnot
  have hle : φ D.size ≤ s := Nat.le_of_not_lt hnot
  exact hdiag ⟨C, le_trans hC_le hle, hC_eval⟩

/-- A `NIST P-521`-anchored group-order schedule `kMin : ℕ → ℕ` whose `ℓ = 521` fiber is the exact
literal `NIST P-521` prime order `p521_n`. -/
def p521AnchoredKMin (ℓ : ℕ) : ℕ :=
  if ℓ = 521 then p521_n else 1

theorem p521AnchoredKMin_521 : p521AnchoredKMin 521 = p521_n := by
  simp [p521AnchoredKMin]

/-- **HEADLINE 34G — Exact Minimal Missing Bridge from `#SAT`-`Avoid` (`explicitHardFamily A`) to
`NIST P-521`-Anchored Uniform `ECDLPBit ∉ P/poly`:**
Directly instantiates `SubexpCountingBridge.ecdlp_not_Ppoly_of_explicitHardFamily_reduction` on
`p521AnchoredKMin` (and for arbitrary `kMin`): given ANY `SatCountAlgo A`, if the unconditionally
non-`P/poly` `#SAT`-`Avoid` family `explicitHardFamily A` polynomially reduces to
`ECDLPBitFunc p521AnchoredKMin`, then `ECDLPBitFunc p521AnchoredKMin ∉ P/poly`! -/
theorem p521_anchored_ecdlp_not_Ppoly_of_explicitHardFamily_reduction (A : SatCountAlgo)
    (hRed : PolyReducesToECDLPBit p521AnchoredKMin (explicitHardFamily A)) :
    ¬ ComplexityBridge.HasPolySizeCircuits ComplexityBridge.ecdlpBitInputBits
        (ComplexityBridge.ECDLPBitFunc p521AnchoredKMin) :=
  ecdlp_not_Ppoly_of_explicitHardFamily_reduction p521AnchoredKMin A hRed

/-- Generic polynomial-size circuit reduction from a Boolean family `f` to an arbitrary explicit
target family `T` of input width `inBits ℓ` (generalizing `PolyReducesToECDLPBit` to any `P-521`
curve/bit-family encoding). -/
def PolyReducesToTargetFamily (inBits : ℕ → ℕ)
    (T : ∀ ℓ : ℕ, (Fin (inBits ℓ) → Bool) → Bool)
    (f : ∀ ℓ : ℕ, (Fin ℓ → Bool) → Bool) : Prop :=
  ∃ c₁ d₁ c₂ d₂ : ℕ, ∀ ℓ : ℕ,
    let m := c₁ * ℓ ^ d₁ + c₁
    ∀ D : BoolCircuit (inBits m) 1,
      (∀ x : Fin (inBits m) → Bool, evalBool D x 0 = T m x) →
      RangeAvoidance.ComputableInSize ℓ (c₂ * (ℓ + D.size) ^ d₂ + c₂) (f ℓ)

/-- **HEADLINE 34H — Generic `#SAT`-`Avoid` Reduction Transfer to ANY Explicit Target Family `T`:**
For any `SatCountAlgo A` and any target family `T` (e.g., uniform `P-521`-family ECDLP, curve
membership, or PRG distinguishers), a single polynomial-size circuit reduction from
`SubexpCountingBridge.explicitHardFamily A` to `T` unconditionally yields `T ∉ P/poly`! -/
theorem p521_target_not_Ppoly_of_explicitHardFamily_reduction (A : SatCountAlgo)
    (inBits : ℕ → ℕ) (T : ∀ ℓ : ℕ, (Fin (inBits ℓ) → Bool) → Bool)
    (hRed : PolyReducesToTargetFamily inBits T (explicitHardFamily A)) :
    ¬ ComplexityBridge.HasPolySizeCircuits inBits T := by
  have hfHard : ¬ ComplexityBridge.HasPolySizeCircuits id (explicitHardFamily A) :=
    (subexp_counting_implies_circuit_lower_bound A).2.1
  intro hPoly
  apply hfHard
  obtain ⟨c₀, d₀, hPolyD⟩ := hPoly
  obtain ⟨c₁, d₁, c₂, d₂, hRedStep⟩ := hRed
  let K : ℕ := 1 + c₀ * (2 * c₁ + 1) ^ d₀ + c₀
  let deg : ℕ := (d₁ * d₀ + 1) * d₂
  let cTot : ℕ := max (c₂ * K ^ d₂ + c₂) (c₂ * (c₀ * (2 * c₁) ^ d₀ + c₀) ^ d₂ + c₂)
  refine ⟨cTot, deg, fun ℓ => ?_⟩
  let m : ℕ := c₁ * ℓ ^ d₁ + c₁
  obtain ⟨D, hD_size, hD_eval⟩ := hPolyD m
  obtain ⟨C, hC_size, hC_eval⟩ := hRedStep ℓ D hD_eval
  refine ⟨C, ?_, hC_eval⟩
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have hm0 : m ≤ 2 * c₁ := by
      dsimp only [m]
      cases d₁ <;> simp <;> omega
    have hD0 : D.size ≤ c₀ * (2 * c₁) ^ d₀ + c₀ :=
      le_trans hD_size (Nat.add_le_add_right (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hm0 d₀)) c₀)
    rw [zero_add] at hC_size
    have hC0 : C.size ≤ c₂ * (c₀ * (2 * c₁) ^ d₀ + c₀) ^ d₂ + c₂ :=
      le_trans hC_size
        (Nat.add_le_add_right (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hD0 d₂)) c₂)
    have hle : c₂ * (c₀ * (2 * c₁) ^ d₀ + c₀) ^ d₂ + c₂ ≤ cTot := le_max_right _ _
    omega
  · have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
    have hpow_d1 : 1 ≤ ℓ ^ d₁ := Nat.pow_pos hℓ_pos
    have hm_le : m ≤ (2 * c₁ + 1) * ℓ ^ d₁ := by
      dsimp only [m]
      have h1 : c₁ ≤ (c₁ + 1) * ℓ ^ d₁ := by
        calc c₁ ≤ c₁ + 1 := Nat.le_succ c₁
          _ = (c₁ + 1) * 1 := (mul_one _).symm
          _ ≤ (c₁ + 1) * ℓ ^ d₁ := Nat.mul_le_mul_left _ hpow_d1
      have hdist : (2 * c₁ + 1) * ℓ ^ d₁ = c₁ * ℓ ^ d₁ + (c₁ + 1) * ℓ ^ d₁ := by ring
      omega
    have hm_pow : m ^ d₀ ≤ (2 * c₁ + 1) ^ d₀ * ℓ ^ (d₁ * d₀) := by
      calc m ^ d₀ ≤ ((2 * c₁ + 1) * ℓ ^ d₁) ^ d₀ := Nat.pow_le_pow_left hm_le d₀
        _ = (2 * c₁ + 1) ^ d₀ * (ℓ ^ d₁) ^ d₀ := mul_pow _ _ _
        _ = (2 * c₁ + 1) ^ d₀ * ℓ ^ (d₁ * d₀) := by rw [← pow_mul]
    have hpow_mono1 : ℓ ≤ ℓ ^ (d₁ * d₀ + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hℓ_pos (by omega : 1 ≤ d₁ * d₀ + 1)
    have hpow_mono2 : ℓ ^ (d₁ * d₀) ≤ ℓ ^ (d₁ * d₀ + 1) :=
      Nat.pow_le_pow_right hℓ_pos (Nat.le_succ _)
    have hpow_mono3 : 1 ≤ ℓ ^ (d₁ * d₀ + 1) := Nat.pow_pos hℓ_pos
    have hsum_le : ℓ + D.size ≤ K * ℓ ^ (d₁ * d₀ + 1) := by
      have hD1 : D.size ≤ c₀ * ((2 * c₁ + 1) ^ d₀ * ℓ ^ (d₁ * d₀)) + c₀ :=
        le_trans hD_size (Nat.add_le_add_right (Nat.mul_le_mul_left c₀ hm_pow) c₀)
      have hD2 : c₀ * ((2 * c₁ + 1) ^ d₀ * ℓ ^ (d₁ * d₀)) ≤
          (c₀ * (2 * c₁ + 1) ^ d₀) * ℓ ^ (d₁ * d₀ + 1) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left _ hpow_mono2
      have hD3 : c₀ ≤ c₀ * ℓ ^ (d₁ * d₀ + 1) := by
        calc c₀ = c₀ * 1 := (mul_one c₀).symm
          _ ≤ c₀ * ℓ ^ (d₁ * d₀ + 1) := Nat.mul_le_mul_left c₀ hpow_mono3
      have hKdist : K * ℓ ^ (d₁ * d₀ + 1) =
          ℓ ^ (d₁ * d₀ + 1) + (c₀ * (2 * c₁ + 1) ^ d₀) * ℓ ^ (d₁ * d₀ + 1) +
            c₀ * ℓ ^ (d₁ * d₀ + 1) := by
        dsimp only [K]; ring
      omega
    have hC_bound : C.size ≤ (c₂ * K ^ d₂) * ℓ ^ deg + c₂ := by
      have hp : (ℓ + D.size) ^ d₂ ≤ K ^ d₂ * ℓ ^ deg := by
        calc (ℓ + D.size) ^ d₂
            ≤ (K * ℓ ^ (d₁ * d₀ + 1)) ^ d₂ := Nat.pow_le_pow_left hsum_le d₂
          _ = K ^ d₂ * (ℓ ^ (d₁ * d₀ + 1)) ^ d₂ := mul_pow _ _ _
          _ = K ^ d₂ * ℓ ^ deg := by rw [← pow_mul]
      calc C.size ≤ c₂ * (ℓ + D.size) ^ d₂ + c₂ := hC_size
        _ ≤ c₂ * (K ^ d₂ * ℓ ^ deg) + c₂ :=
            Nat.add_le_add_right (Nat.mul_le_mul_left c₂ hp) c₂
        _ = (c₂ * K ^ d₂) * ℓ ^ deg + c₂ := by ring
    have hcoeff : c₂ * K ^ d₂ ≤ cTot := le_trans (Nat.le_add_right _ c₂) (le_max_left _ _)
    have hconst : c₂ ≤ cTot := le_trans (Nat.le_add_left c₂ _) (le_max_left _ _)
    calc C.size ≤ (c₂ * K ^ d₂) * ℓ ^ deg + c₂ := hC_bound
      _ ≤ cTot * ℓ ^ deg + cTot :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hcoeff) hconst

/-! ## Section 4: Master Shield 34 Suite Bundle -/

/-- Unified `Prop` bundle for **Shield 34** (Literal `NIST P-521` `#SAT`/`CAPP` Curve-Agreement
& Distinguisher-Gap Corollaries, Simultaneous Usefulness + Razborov–Rudich & Razborov–Pich
Non-Naturality Bypass at `n = 521`, Finite-Instance `521`-Bit `Avoid` Transfer, and Exact Minimal
Missing `#SAT`-`Avoid` Reduction Bridge to `NIST P-521`-Anchored Uniform `ECDLP ∉ P/poly`). -/
def P521Shield34Suite : Prop :=
  (∀ xy : WilliamsAlgorithmicFloor.Bits 1042,
    p521CurveEqBool xy = true ↔
      let x : ℕ := decodeNat (fun i : Fin 521 => xy ⟨i.val, by omega⟩)
      let y : ℕ := decodeNat (fun i : Fin 521 => xy ⟨i.val + 521, by omega⟩)
      x < p521_p ∧ y < p521_p ∧ p521_affCurve.Equation (x : ZMod p521_p) (y : ZMod p521_p)) ∧
  (∀ C C_curve : BoolCircuit 521 1,
    (∀ x : WilliamsAlgorithmicFloor.Bits 521, evalBool1 C_curve x = isValidP521XBool521 x) →
    sharpSAT (xorCircuit C C_curve) =
      (Finset.univ.filter fun x : WilliamsAlgorithmicFloor.Bits 521 =>
        evalBool1 C x ≠ isValidP521XBool521 x).card ∧
    sharpSAT (notCircuit (xorCircuit C C_curve)) =
      (Finset.univ.filter fun x : WilliamsAlgorithmicFloor.Bits 521 =>
        evalBool1 C x = isValidP521XBool521 x).card ∧
    acceptProb (notCircuit (xorCircuit C C_curve)) = p521XAgreementProb C ∧
    (sharpSAT (xorCircuit C C_curve) = 0 ↔
      ∀ x : WilliamsAlgorithmicFloor.Bits 521, evalBool1 C x = isValidP521XBool521 x)) ∧
  (∀ C C_eq : BoolCircuit 1042 1,
    (∀ xy : WilliamsAlgorithmicFloor.Bits 1042, evalBool1 C_eq xy = p521CurveEqBool xy) →
    sharpSAT (xorCircuit C C_eq) =
      (Finset.univ.filter fun xy : WilliamsAlgorithmicFloor.Bits 1042 =>
        evalBool1 C xy ≠ p521CurveEqBool xy).card ∧
    sharpSAT (notCircuit (xorCircuit C C_eq)) =
      (Finset.univ.filter fun xy : WilliamsAlgorithmicFloor.Bits 1042 =>
        evalBool1 C xy = p521CurveEqBool xy).card ∧
    (sharpSAT (xorCircuit C C_eq) = 0 ↔
      ∀ xy : WilliamsAlgorithmicFloor.Bits 1042, evalBool1 C xy = p521CurveEqBool xy)) ∧
  (∀ {𝒞 : BoolCircuit 521 1 → Prop} {ε gap : ℚ} {est : BoolCircuit 521 1 → ℚ},
    IsCAPPSolver 𝒞 ε est → ε < gap / 2 →
    ∀ C C_curve : BoolCircuit 521 1,
      (∀ x : WilliamsAlgorithmicFloor.Bits 521, evalBool1 C_curve x = isValidP521XBool521 x) →
      𝒞 (notCircuit (xorCircuit C C_curve)) →
      let C_agree := notCircuit (xorCircuit C C_curve)
      (p521XAgreementProb C = (1 : ℚ) / 2 → |est C_agree - (1 : ℚ) / 2| < gap / 2) ∧
      (gap ≤ |p521XAgreementProb C - (1 : ℚ) / 2| → gap / 2 < |est C_agree - (1 : ℚ) / 2|)) ∧
  (∀ {s t : ℕ} (h : SubexpCountingBridge.encBits 521 s < 2 ^ 521)
      (O : BoolCircuit (SubexpCountingBridge.encBits 521 s) 1 → ℕ),
    (∀ C : BoolCircuit (SubexpCountingBridge.encBits 521 s) 1,
      C.size ≤ (SubexpCountingBridge.universalTruthTableGen 521 s).size +
        2 * (SubexpCountingBridge.encBits 521 s + 1) + 1 →
      O C = sharpSAT C) →
    let fStar : NaturalProofs.TruthTable 521 :=
      RangeAvoidance.unpackTruthTable
        (avoidBitByBitExact O (SubexpCountingBridge.universalTruthTableGen 521 s) h)
    NaturalProofs.IsUseful (singletonDiagProp fStar) s ∧
      ¬ NaturalProofs.IsLarge (singletonDiagProp fStar) 1 (2 ^ 521) ∧
      ¬ NaturalProofs.IsNaturalProperty (singletonDiagProp fStar) 1 (2 ^ 521) t s ∧
      (∀ (PS : CircuitLBProofSystem 521 s) (p : ℕ),
        (∀ g : NaturalProofs.TruthTable 521, HasShortLBProof PS p g ↔ singletonDiagProp fStar g) →
        ¬ IsProofNatural PS p 1 (2 ^ 521) t)) ∧
  (p521AnchoredKMin 521 = p521_n ∧
   ∀ (A : SatCountAlgo),
     PolyReducesToECDLPBit p521AnchoredKMin (explicitHardFamily A) →
     ¬ ComplexityBridge.HasPolySizeCircuits ComplexityBridge.ecdlpBitInputBits
         (ComplexityBridge.ECDLPBitFunc p521AnchoredKMin)) ∧
  (∀ (A : SatCountAlgo) (inBits : ℕ → ℕ) (T : ∀ ℓ : ℕ, (Fin (inBits ℓ) → Bool) → Bool),
    PolyReducesToTargetFamily inBits T (explicitHardFamily A) →
    ¬ ComplexityBridge.HasPolySizeCircuits inBits T)

/-- **Master Theorem for Shield 34 (`0 sorry`, `0 native_decide`, standard 3 axioms):** -/
theorem p521_shield34_suite : P521Shield34Suite :=
  ⟨p521CurveEqBool_eq_true_iff,
   p521_sharpSAT_counts_curve_agreement,
   p521_sharpSAT_counts_affCurve_agreement,
   fun hCAPP hε C C_curve hcurve hmem =>
     p521_capp_decides_distinguisher_gap hCAPP hε C C_curve hcurve hmem,
   fun h O hO => p521_williams_diag_evades_natural_proofs h O hO,
   ⟨p521AnchoredKMin_521, p521_anchored_ecdlp_not_Ppoly_of_explicitHardFamily_reduction⟩,
   p521_target_not_Ppoly_of_explicitHardFamily_reduction⟩

end RhoFloor.P521NonNaturalWilliamsAvoidBridge
