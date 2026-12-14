module

public import P521Sweep.P521Base
public import P521Sweep.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import P521Sweep

/-!
# Solution Module for `p521-unconditional-sweep`

Exports complete, kernel-checked proofs of all 20 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace `P521Sweep`,
strictly within `[propext, Classical.choice, Quot.sound]`, with zero placeholders and compiled
under default recursion depth and default heartbeats.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace P521Sweep

open scoped BigOperators Polynomial

/-- Non-vanishing of the `NIST P-521` right-hand cubic `x³ - 3x + b₅₂₁` over `𝔽_{2^521 - 1}`. -/
theorem p521_cubic_ne_zero (x : ZMod p521_p) :
    x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 :=
  Proofs.p521_cubic_ne_zero x

open Classical in
/-- Two separate `≥ (p521_n - 1) / 2` generator-population lower bounds for `swLsbAtGen` on
literal `NIST P-521`. -/
theorem p521_generator_avg_maj_thr_and_signRank_unconditional :
    ((p521_n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod p521_n)).filter fun α =>
      (∀ {s : ℕ} (C : Depth2MajCircuit 521 s),
        (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
          C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
            swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
        280000000000000 < s ∧ 2 ^ 48 < s) ∧
      (∀ {s : ℕ} (C : Depth2ThrCircuit 521 s),
        (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
          C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
            swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
        29 ≤ s)).card) ∧
    ((p521_n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod p521_n)).filter fun α =>
      ∀ (F : Fin (2 ^ 343) → Fin (2 ^ 177) → Bool),
        (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 343 177 0,
          F q.1 q.2 = swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 343 * q.2.val)) →
        2 ^ 34 ≤ signRank (boolSignMatrix F)).card) :=
  Proofs.p521_generator_avg_maj_thr_and_signRank_unconditional

open Classical in
/-- Generator-averaged depth-2 `TC0Circuit 521 2` gate-count floor (`30 ≤ C.size`). -/
theorem p521_generator_avg_tc0_depth2_ge_30_unconditional :
    (p521_n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod p521_n)).filter fun α =>
      ∀ (C : TC0Circuit 521 2),
        (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
          C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
            swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
        30 ≤ C.size).card :=
  Proofs.p521_generator_avg_tc0_depth2_ge_30_unconditional

/-- Truncated nonzero-frequency `L¹` indicator Fourier bound at cutoff `1 ≤ K ≤ p / 2`. -/
theorem sum_norm_indicatorFourierSum_fin_truncated_le {p H K : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hHp : H ≤ p) (hK1 : 1 ≤ K) (hKp : K ≤ p / 2) :
    ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
        ‖indicatorFourierSum ((Finset.range H).image (Nat.cast : ℕ → ZMod p)) ξ‖ ≤
      2 * (K : ℝ) * (H : ℝ) +
        (2 / Real.pi) * (p : ℝ) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        (p : ℝ) * (Real.pi / 7) :=
  Proofs.sum_norm_indicatorFourierSum_fin_truncated_le hp3 hHp hK1 hKp

/-- Truncated Weil–Pólya–Vinogradov quadratic-character sum bound on any shifted interval. -/
theorem abs_sum_fin_shift_quadraticChar_eval_truncated_le {p H K : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f)
    (s₀ : ZMod p) (hHp : H ≤ p) (hK1 : 1 ≤ K) (hKp : K ≤ p / 2) :
    |∑ u : Fin H, (quadraticChar (ZMod p) (f.eval ((u.val : ZMod p) + s₀)) : ℝ)| ≤
      ((H : ℝ) / (p : ℝ)) * ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p +
      ((2 * (K : ℝ) * (H : ℝ) / (p : ℝ) +
        (2 / Real.pi) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        Real.pi / 7) * (f.natDegree : ℝ)) * Real.sqrt p :=
  Proofs.abs_sum_fin_shift_quadraticChar_eval_truncated_le hp3 hf hnsq s₀ hHp hK1 hKp

/-- Kernel-verified upper bound `murogaWeightBound 32 ≤ 86,600,000,000,000,000`. -/
theorem murogaWeightBound_32_le_86600T : murogaWeightBound 32 ≤ 86600000000000000 :=
  Proofs.murogaWeightBound_32_le_86600T

/-- Single-key `NIST P-521` `isValidP521XBool` sign-rank & `UPP` floors on `(396, 124)`. -/
theorem p521_unconditional_singleKey_exp_floors_396_124 :
    3940000000000000000 < signRank (p521SplitSignMatrix 396 124) ∧
    2 ^ 61 < signRank (p521SplitSignMatrix 396 124) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 124)),
      P.Computes (fun u v => isValidP521XBool (splitLowBits 396 124 521 0 u v)) → 62 ≤ P.depth) :=
  Proofs.p521_unconditional_singleKey_exp_floors_396_124

/-- Single-key `NIST P-521` `isValidP521XBool` sign-rank, `UPP`, `THR_W ∘ RealLTF`, and
`Depth2MajCircuit` floors on `(396, 125)` / `x < p521_p`. -/
theorem p521_unconditional_singleKey_exp_floors_396_125 :
    (4950000000000000000 < signRank (p521SplitSignMatrix 396 125) ∧
      2 ^ 62 < signRank (p521SplitSignMatrix 396 125)) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 125)),
      P.Computes (fun u v => isValidP521XBool (splitLowBits 396 125 521 0 u v)) → 63 ≤ P.depth) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 521) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < p521_p, evalLTF wTop θTop (fun j => (g j).eval (encodeNat 521 x)) =
        isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < ∑ j : Fin s, (wTop j).natAbs ∧
      2 ^ 56 < ∑ j : Fin s, (wTop j).natAbs ∧
      2 ^ 55 < ∑ j : Fin s, (wTop j).natAbs) ∧
    (∀ (s : ℕ) (C : Depth2MajCircuit 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s ∧ 2 ^ 55 < s) :=
  Proofs.p521_unconditional_singleKey_exp_floors_396_125

/-- Standalone `Depth2MajCircuit`, `TH_t^s ∘ RealLTF`, and `MAJ_s ∘ RealLTF` floors (`> 2^56`). -/
theorem p521_isValidP521X_unbounded_majOfLTF_gt_2pow56 :
    (∀ (s : ℕ) (C : Depth2MajCircuit 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s ∧ 2 ^ 55 < s) ∧
    (∀ (s t : ℕ) (g : Fin s → RealLTF 521),
      (∀ x < p521_p, evalThSRealLTF t g (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 521),
      (∀ x < p521_p, evalMajSRealLTF g (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s) :=
  Proofs.p521_isValidP521X_unbounded_majOfLTF_gt_2pow56

/-- Unrestricted depth-2 `THR_s ∘ THR` (`33 ≤ s`) and `TC0Circuit 521 2` (`34 ≤ C.size`) floors. -/
theorem p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33 :
    (∀ (s : ℕ) (C : Depth2ThrCircuit 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      33 ≤ s) ∧
    (∀ (C : TC0Circuit 521 2),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      34 ≤ C.size) :=
  Proofs.p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33

/-- Exact integer router cutoff inequalities for `p521_n - 1` at `B = 2^320` and `B = 2^256`. -/
theorem p521_n_sub_one_gt_router_cutoffs :
    (6 * 2 ^ 320 * 2 ^ 198 < p521_n - 1 ∧ 3 * 2 ^ 320 * 2 ^ 199 < p521_n - 1) ∧
    (6 * 2 ^ 256 * 2 ^ 262 < p521_n - 1 ∧ 3 * 2 ^ 256 * 2 ^ 263 < p521_n - 1) :=
  Proofs.p521_n_sub_one_gt_router_cutoffs

/-- Universal `B`-bucket `x`-only non-`n`-antisymmetric rational-bank floor `p521_n - 1 ≤ 6 * B * D`. -/
theorem p521_xonly_non_antisym_rat_bank_floor {B D : ℕ}
    {bank : RoutedRatBank p521_p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hno_antisym : ∀ j : Fin B,
      bank.IsUsedBucket
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    p521_n - 1 ≤ 6 * B * D :=
  Proofs.p521_xonly_non_antisym_rat_bank_floor hxonly hexact hdeg hno_antisym

/-- Universal `B`-bucket `x`-only non-`n`-antisymmetric polynomial-bank floor `p521_n - 1 ≤ 3 * B * D`. -/
theorem p521_xonly_non_antisym_poly_bank_floor {B D : ℕ}
    {bank : RoutedRatBank p521_p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hpoly : ∀ j : Fin B, bank.den j = 1)
    (hno_antisym : ∀ j : Fin B,
      bank.IsUsedBucket
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    p521_n - 1 ≤ 3 * B * D :=
  Proofs.p521_xonly_non_antisym_poly_bank_floor hxonly hexact hdeg hpoly hno_antisym

/-- Universal `B`-bucket `x`-only shared-polynomial-wire Möbius floor (`deg A ≥ 1`). -/
theorem p521_xonly_shared_poly_wire_mobius_floor {B : ℕ}
    {C : SharedPolyWireCircuit p521_p B}
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hA_nonconst : 1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree) :
    p521_n - 1 ≤ 6 * B * C.wire.totalDegree :=
  Proofs.p521_xonly_shared_poly_wire_mobius_floor hxonly hexact hA_nonconst

/-- Universal `B`-bucket `x`-only shared-polynomial-wire affine floors (`deg A ≥ 1`). -/
theorem p521_xonly_shared_poly_wire_affine_floor {B : ℕ}
    {C : SharedPolyWireCircuit p521_p B}
    (haff : C.IsAffine)
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hA_nonconst : 1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree) :
    p521_n - 1 ≤ 2 * B * (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree ∧
    p521_n - 1 ≤ 3 * B * C.wire.totalDegree :=
  Proofs.p521_xonly_shared_poly_wire_affine_floor haff hxonly hexact hA_nonconst

/-- Concrete `B = 2^320` rational-bank floor (`2^198 < D`, `D ≤ 2^depth → 199 ≤ depth`). -/
theorem p521_xonly_mobius_floor_2pow320 {D : ℕ}
    {bank : RoutedRatBank p521_p (2 ^ 320)}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hno_antisym : ∀ j : Fin (2 ^ 320),
      bank.IsUsedBucket
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    2 ^ 198 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 199 ≤ depth :=
  Proofs.p521_xonly_mobius_floor_2pow320 hxonly hexact hdeg hno_antisym

/-- Concrete `B = 2^320` polynomial-bank floor (`2^199 < D`, `D ≤ 2^depth → 200 ≤ depth`). -/
theorem p521_xonly_poly_floor_2pow320 {D : ℕ}
    {bank : RoutedRatBank p521_p (2 ^ 320)}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hpoly : ∀ j : Fin (2 ^ 320), bank.den j = 1)
    (hno_antisym : ∀ j : Fin (2 ^ 320),
      bank.IsUsedBucket
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    2 ^ 199 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 200 ≤ depth :=
  Proofs.p521_xonly_poly_floor_2pow320 hxonly hexact hdeg hpoly hno_antisym

/-- Concrete `B = 2^320` shared-polynomial-wire Möbius & affine floors on literal `NIST P-521`. -/
theorem p521_shared_poly_wire_floors_2pow320
    {C : SharedPolyWireCircuit p521_p (2 ^ 320)}
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP
      (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hA_nonconst : 1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree) :
    (2 ^ 198 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 199 ≤ depth) ∧
    (C.IsAffine →
      2 ^ 199 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 200 ≤ depth) :=
  Proofs.p521_shared_poly_wire_floors_2pow320 hxonly hexact hA_nonconst

/-- Concrete `B = 2^256` rational-bank & shared-polynomial-wire floors on literal `NIST P-521`. -/
theorem p521_xonly_router_floors_2pow256 :
    (∀ {D : ℕ} {bank : RoutedRatBank p521_p (2 ^ 256)},
      IsXOnlyRouter bank.route →
      bank.SolvesExactECDLP
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
      bank.BranchDegreeLe D →
      (∀ j : Fin (2 ^ 256),
        bank.IsUsedBucket
          (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
          p521_n j →
        tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) →
      2 ^ 262 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 263 ≤ depth) ∧
    (∀ {C : SharedPolyWireCircuit p521_p (2 ^ 256)},
      IsXOnlyRouter C.route →
      C.toRatBank.SolvesExactECDLP
        (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
      1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree →
      (2 ^ 262 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 263 ≤ depth) ∧
      (C.IsAffine →
        2 ^ 263 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 264 ≤ depth)) :=
  Proofs.p521_xonly_router_floors_2pow256

open Classical in
/-- Unified master bundle combining the generator-averaged `lsb(k)` floors, single-key
`isValidP521XBool` circuit/communication floors, and `B = 2^320` `x`-only rational-bank and
shared-polynomial-wire router floors on literal `NIST P-521`. -/
theorem track26_p521_unconditional_sweep_master :
    (((p521_n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod p521_n)).filter fun α =>
        (∀ {s : ℕ} (C : Depth2MajCircuit 521 s),
          (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
            C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
              swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
          280000000000000 < s ∧ 2 ^ 48 < s) ∧
        (∀ {s : ℕ} (C : Depth2ThrCircuit 521 s),
          (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
            C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
              swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
          29 ≤ s)).card) ∧
      ((p521_n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod p521_n)).filter fun α =>
        ∀ (F : Fin (2 ^ 343) → Fin (2 ^ 177) → Bool),
          (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 343 177 0,
            F q.1 q.2 = swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 343 * q.2.val)) →
          2 ^ 34 ≤ signRank (boolSignMatrix F)).card)) ∧
    (2 ^ 61 < signRank (p521SplitSignMatrix 396 124) ∧
      2 ^ 62 < signRank (p521SplitSignMatrix 396 125) ∧
      (∀ P : UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 125)),
        P.Computes (fun u v => isValidP521XBool (splitLowBits 396 125 521 0 u v)) → 63 ≤ P.depth) ∧
      (∀ (s : ℕ) (C : Depth2MajCircuit 521 s),
        (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
        86600000000000000 < s ∧ 2 ^ 56 < s ∧ 2 ^ 55 < s) ∧
      (∀ (s : ℕ) (C : Depth2ThrCircuit 521 s),
        (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) → 33 ≤ s) ∧
      (∀ (C : TC0Circuit 521 2),
        (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) → 34 ≤ C.size)) ∧
    ((∀ {D : ℕ} {bank : RoutedRatBank p521_p (2 ^ 320)},
        IsXOnlyRouter bank.route →
        bank.SolvesExactECDLP
          (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
        bank.BranchDegreeLe D →
        (∀ j : Fin (2 ^ 320),
          bank.IsUsedBucket
            (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
            p521_n j →
          tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) →
        2 ^ 198 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 199 ≤ depth) ∧
      (∀ {C : SharedPolyWireCircuit p521_p (2 ^ 320)},
        IsXOnlyRouter C.route →
        C.toRatBank.SolvesExactECDLP
          (p521_G : (swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
        1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree →
        (2 ^ 198 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 199 ≤ depth) ∧
        (C.IsAffine →
          2 ^ 199 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 200 ≤ depth))) :=
  Proofs.track26_p521_unconditional_sweep_master

end P521Sweep
