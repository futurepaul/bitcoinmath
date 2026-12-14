module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.FixedGenWeilTransferFloor
public import RhoFloor.RangeAvoidance
public import RhoFloor.Frontier.Track2
public import RhoFloor.Frontier.Track22

/-!
# Track 26 — 100% Unconditional Literal `NIST P-521` (`secp521r1`) Circuit & Router Sweep (Upgrades A2, B9a, B9b)

This self-contained, placeholder-free, kernel-verified, 0-warning, 0-heavy-shard Lean 4 module
(foundations strictly `[propext, Classical.choice, Quot.sound]`) discharges ALL remaining primality
and group-order hypotheses on literal `NIST P-521` (`y² = x³ - 3x + b` over `𝔽_{2^521 - 1}`) using
the kernel-verified Lucas–Lehmer primality proof (`BitcoinPQShrincsVsP521Floor.p521_p_prime`, with
P-521 improvements by Ben Carman in PR #1), Ben Carman's 27-step Goldwasser–Kilian ECPP proof
(`P521UnconditionalECPP.p521_n_prime`, PR #2), and Ben Carman's exact base-point order & cofactor-1
proof (`P521UnconditionalWeil.p521_addOrderOf_G`, `p521_fintype_card_eq_n`, PR #4), delivering
**THREE** turnkey zero-hypothesis literal `NIST P-521` breakthroughs:

1. **Section 1 (Upgrade A2) — Zero-Hypothesis Generator-Averaged `NIST P-521` `lsb(k)` Floors:**
   * Self-contained short-Weierstrass cubic Bézout collision (`≤ 4`) + Schatten-4 generator-averaging
     engine (`Track22.oddParitySign_fourier_L1_le`, ZERO Era-2 shards!) wired directly onto literal
     `p521_G` (`p521_p_prime`, `p521_n_prime`, `p521_addOrderOf_G`, `p521_fintype_card_eq_n`).
   * Proves unconditionally TWO separate `≥ (p521_n - 1) / 2` (≥ 50%) generator-population bounds
     over `G' = α⁻¹ • p521_G`:
     - **Population 1 (≥ 50% of generators):** simultaneously forces **`280,000,000,000,000 < s`**
       AND **`2^48 < s`** (`> 2.81 × 10^{14}` voters, ZERO Weil!) for EVERY unbounded-weight
       `Depth2MajCircuit 521 s` on `swValidSet 262 259`, **`29 ≤ s`** for EVERY completely
       unrestricted `Depth2ThrCircuit 521 s`, and **`30 ≤ C.size`** for EVERY `TC0Circuit 521 2`
       (in companion theorem `p521_generator_avg_tc0_depth2_ge_30_unconditional`);
     - **Population 2 (≥ 50% of generators, separate cardinality bound):** forces
       **`2^34 ≤ signRank (boolSignMatrix F)`** (`> 1.71 × 10^{10}`) for EVERY total Boolean
       extension `F : Fin (2^343) → Fin (2^177) → Bool` agreeing on `swValidSet 343 177`!

2. **Section 2 (Upgrade B9a) — Brand-New 100% Unconditional Single-Key `isValidP521X`
   `signRank`, `UPP`, `THR_W ∘ RealLTF`, `MAJ_s ∘ RealLTF`, and Unrestricted `THR_s ∘ THR` Floors:**
   * Proves a sharp **Truncated Pólya–Vinogradov + Stepanov–Weil** character-sum bound
     (`abs_sum_fin_shift_quadraticChar_eval_truncated_le`), cutting the incomplete hyperelliptic
     character-sum constant by **`> 2×`** via the frequency cutoff `min(H, 1 / sin(π m / p))`
     at `K = 2^123` (`(2/π) ln(2^{397})` instead of `ln(2^{521})`).
   * Exploits the Mersenne prime structure `p521_p = 2^521 - 1` on the unbalanced `(2^396, 2^125)`
     split (missing only the SINGLE corner `(2^396 - 1, 2^125 - 1)` where `x = p521_p`, handled
     cleanly via `partialSignMatrix` on `|V| = 2^521 - 1 = p521_p`!) as well as the strict
     `< 2^520 < p521_p` sub-box `(2^396, 2^124)`, yielding unconditionally on ONE SINGLE 521-bit
     `NIST P-521` key with ZERO weight restriction:
     - **`2^61 < signRank`** (`> 3.94 × 10^{18}`, **`62 ≤ UPP`**) on `(396, 124)` (`< 2^520 < p`),
     - **`2^62 < signRank`** (`> 4.95 × 10^{18}`, **`63 ≤ UPP`**) on `(396, 125)` (full 521-bit cube),
     - **`86,600,000,000,000,000 < ∑ j, (wTop j).natAbs`** (**`> 2^56 > 7.20 × 10^{16}`**,
       `> 2^55 > 3.60 × 10^{16}`) for EVERY unbounded-weight `THR_W ∘ RealLTF` agreeing on `x < p521_p`,
     - **`86,600,000,000,000,000 < s`** (**`> 2^56` arbitrary-real-weight neurons!**) for EVERY
       `Depth2MajCircuit 521 s`, `TH_t^s ∘ RealLTF`, and `MAJ_s ∘ RealLTF` agreeing on `x < p521_p`,
     - **`33 ≤ s`** for EVERY completely unrestricted `Depth2ThrCircuit 521 s` (`THR_s ∘ THR`,
       arbitrary real weights on BOTH layers, via kernel-verified upper bound
       `murogaWeightBound 32 ≤ 86,600,000,000,000,000`; exact value `84,658,413,408,151,360`
       confirmed independently in Python), and
     - **`34 ≤ C.size`** for EVERY completely unrestricted `TC0Circuit 521 2` agreeing on `x < p521_p`!

3. **Section 3 (Upgrade B9b) — 100% Unconditional Literal `NIST P-521` `x`-Only Rational-Bank
   & Shared-Wire Möbius Router Floors (from `Track2`):**
   * Wires `p521_p_prime`, `p521_n_prime`, and `p521_addOrderOf_G` directly into Track 2's
     `xonly_non_antisym_rat_bank_floor`, `xonly_non_antisym_poly_bank_floor`,
     `xonly_shared_poly_wire_mobius_floor`, `xonly_shared_poly_wire_affine_degA_floor`, and
     `xonly_shared_poly_wire_affine_floor` on literal `NIST P-521` (`p521_affCurve`, `p521_G`, `p521_n`).
   * At `B = 2^320` (the exact `2 × 160` `P-521` twin of `Track2`'s `secp256k1` `B = 2^160` floor):
     - Möbius / rational bank (`6 B D`): **`2^198 < D`** (`∀ depth, D ≤ 2^depth → 199 ≤ depth`)!
     - Polynomial / affine bank (`3 B D`): **`2^199 < D`** (`∀ depth, D ≤ 2^depth → 200 ≤ depth`)!
     - Single shared polynomial wire (`deg A ≥ 1`, ZERO trace-exclusion): **`2^198 < D_w`**
       (`∀ depth, D_w ≤ 2^depth → 199 ≤ depth`) for Möbius combiners, **`2^199 < D_w`**
       (`∀ depth, D_w ≤ 2^depth → 200 ≤ depth`) for affine combiners!
   * At `B = 2^256`: Möbius **`2^262 < D`** (`D ≤ 2^depth → 263 ≤ depth`), affine **`2^263 < D`**
     (`D ≤ 2^depth → 264 ≤ depth`).

## Honest Scope Boundary
* All theorems in this file are 100% unconditional on literal `NIST P-521` (ZERO primality, order,
  cofactor, Hasse, or Weil hypotheses; standard Lean foundations only).
* The exponential scaling regime (`> 2^{56}` on B9a, `> 2^{48}` / `≥ 2^{34}` on A2 at `n = 521`)
  applies to `signRank`, `MAJ_s ∘ RealLTF`, `TH_t^s ∘ RealLTF`, and `THR_W ∘ RealLTF` (top-weight
  sum `W`), whereas completely unrestricted arbitrary-real-weight `THR_s ∘ THR` / `TC0Circuit 521 2`
  lies in the sublinear Muroga scaling regime (`33 ≤ s` / `34 ≤ C.size` on single-key `isValidP521X`
  and `29 ≤ s` / `30 ≤ C.size` on generator-averaged `lsb(k)`).
* Single-key `isValidP521X` (B9a) is curve-membership on `x ∈ [0, p521_p)`; generator-averaged
  `lsb(k)` (A2) is discrete-log LSB via two separate `≥ 50%` generator bounds; `Track2` routers
  (B9b) are algebraic `x`-only rational/Möbius ECDLP branch banks.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option linter.concreteInstances false

namespace RhoFloor.Frontier.Track26

open scoped BigOperators Matrix Polynomial
open Finset Polynomial
open RhoFloor.CircuitDefs
open RhoFloor.FormulaHittingFloor
open RhoFloor.GoldreichLevin
open RhoFloor.AC0Floor
open RhoFloor.PTFFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.WeilCharSumEngine
open RhoFloor.RangeAvoidance
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil

abbrev RealLTF := FixedGenWeilTransferFloor.RealLTF
private abbrev linSum := @FixedGenWeilTransferFloor.linSum
noncomputable abbrev stairConst := FixedGenWeilTransferFloor.stairConst
abbrev murogaWeightBound := FixedGenWeilTransferFloor.murogaWeightBound

/-! ## Section 0: Lightweight 0-Shard Depth-2 Circuit Wrappers, Bit-Split Helpers & Partial Matrix Bridge -/

section Section0CircuitWrappers

/-- Completely unrestricted depth-2 threshold circuit (`THR_s ∘ THR`, arbitrary real weights on BOTH layers). -/
structure Depth2ThrCircuit (n s : ℕ) where
  bottom : Fin s → RealLTF n
  top : RealLTF s

/-- Evaluate a `Depth2ThrCircuit n s` on `x : Cube n`. -/
noncomputable def Depth2ThrCircuit.eval {n s : ℕ} (C : Depth2ThrCircuit n s) (x : Cube n) : Bool :=
  C.top.eval (fun m => (C.bottom m).eval x)

/-- Unit-top-weight depth-2 threshold / majority circuit (`MAJ_s ∘ RealLTF`, `TH_t^s ∘ RealLTF`,
arbitrary real weights on all `s` bottom LTF gates). -/
structure Depth2MajCircuit (n s : ℕ) where
  bottom : Fin s → RealLTF n
  threshold : ℤ

/-- Evaluate a `Depth2MajCircuit n s` on `x : Cube n`. -/
noncomputable def Depth2MajCircuit.eval {n s : ℕ} (C : Depth2MajCircuit n s) (x : Cube n) : Bool :=
  open Classical in
  decide (C.threshold ≤ ∑ m : Fin s, if (C.bottom m).eval x then (1 : ℤ) else 0)

/-- Evaluate an exact `TH_t^s ∘ RealLTF` threshold gate on `x : Cube n`. -/
noncomputable def evalThSRealLTF {n s : ℕ} (t : ℕ) (g : Fin s → RealLTF n) (x : Cube n) : Bool :=
  open Classical in
  decide (t ≤ (Finset.univ.filter fun m : Fin s => (g m).eval x = true).card)

/-- Evaluate a balanced `MAJ_s ∘ RealLTF` gate (`t = s / 2 + 1`) on `x : Cube n`. -/
noncomputable def evalMajSRealLTF {n s : ℕ} (g : Fin s → RealLTF n) (x : Cube n) : Bool :=
  evalThSRealLTF (s / 2 + 1) g x

private theorem evalThSRealLTF_eq_depth2Maj {n s : ℕ} (t : ℕ) (g : Fin s → RealLTF n) (x : Cube n) :
    evalThSRealLTF t g x = (Depth2MajCircuit.mk g (t : ℤ)).eval x := by
  classical
  unfold evalThSRealLTF Depth2MajCircuit.eval
  refine decide_eq_decide.mpr ?_
  have hsum : (∑ m : Fin s, if (g m).eval x then (1 : ℤ) else 0) =
      (((Finset.univ.filter fun m : Fin s => (g m).eval x = true).card : ℕ) : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    cases (g m).eval x <;> simp
  rw [hsum, Int.ofNat_le]

private theorem depth2Thr_to_intTop_muroga {n s : ℕ} (C : Depth2ThrCircuit n s) :
    ∃ (wTop : Fin s → ℤ) (θTop : ℤ),
      (∑ j : Fin s, (wTop j).natAbs) ≤ murogaWeightBound s ∧
      ∀ x : Cube n, evalLTF wTop θTop (fun j => (C.bottom j).eval x) = C.eval x := by
  obtain ⟨wTop, θTop, hev, _, hsum⟩ := FixedGenWeilTransferFloor.realLTF_exists_intLTF_muroga C.top
  exact ⟨wTop, θTop, hsum, fun x => hev (fun j => (C.bottom j).eval x)⟩

private def baseListWeight {n : ℕ} (ws : List (Fin (2 * n + 2) × ℤ)) (i : Fin n) : ℤ :=
  (ws.map fun p =>
    if p.1.val = i.val then p.2
    else if p.1.val = n + i.val then -p.2
    else 0).sum

private def baseListConst {n : ℕ} (ws : List (Fin (2 * n + 2) × ℤ)) : ℤ :=
  (ws.map fun p =>
    if p.1.val < n then 0
    else if p.1.val < 2 * n then p.2
    else if p.1.val = 2 * n then 0
    else p.2).sum

private theorem weightedSum_base_eq {n : ℕ} (ws : List (Fin (2 * n + 2) × ℤ)) (x : Cube n) :
    RangeAvoidance.weightedSum ws (TC0DAG.base.evalWire x) =
      baseListConst ws + ∑ i : Fin n, if x i then baseListWeight ws i else 0 := by
  induction ws with
  | nil => simp [RangeAvoidance.weightedSum, baseListConst, baseListWeight]
  | cons p rest ih =>
    rcases p with ⟨idx, wt⟩
    change (if TC0DAG.base.evalWire x idx then wt else 0) +
        RangeAvoidance.weightedSum rest (TC0DAG.base.evalWire x) =
      ((if idx.val < n then 0 else if idx.val < 2 * n then wt
        else if idx.val = 2 * n then 0 else wt) + baseListConst rest) +
      ∑ i : Fin n, if x i then
        ((if idx.val = i.val then wt else if idx.val = n + i.val then -wt else 0) +
          baseListWeight rest i) else 0
    rw [ih]
    have hsplit : (∑ i : Fin n, if x i then
        ((if idx.val = i.val then wt else if idx.val = n + i.val then -wt else 0) +
          baseListWeight rest i) else 0) =
        (∑ i : Fin n, if x i then
          (if idx.val = i.val then wt else if idx.val = n + i.val then -wt else 0) else 0) +
        (∑ i : Fin n, if x i then baseListWeight rest i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases x i <;> simp
    rw [hsplit]
    suffices hhead :
        (if TC0DAG.base.evalWire x idx then wt else 0) =
          (if idx.val < n then 0 else if idx.val < 2 * n then wt
            else if idx.val = 2 * n then 0 else wt) +
          (∑ i : Fin n, if x i then
            (if idx.val = i.val then wt else if idx.val = n + i.val then -wt else 0) else 0) by
      linarith
    unfold TC0DAG.evalWire
    by_cases h1 : idx.val < n
    · simp only [h1, ↓reduceDIte, ↓reduceIte, zero_add]
      let i₀ : Fin n := ⟨idx.val, h1⟩
      have hsum : (∑ i : Fin n, if x i then
          (if idx.val = i.val then wt else if idx.val = n + i.val then -wt else 0) else 0) =
          if x i₀ then wt else 0 := by
        rw [Finset.sum_eq_single i₀]
        · simp [i₀]
        · intro i _ hi
          have hne1 : idx.val ≠ i.val := fun he => hi (Fin.ext he.symm)
          have hne2 : idx.val ≠ n + i.val := by omega
          simp [hne1, hne2]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      exact hsum.symm
    · by_cases h2 : idx.val < 2 * n
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        let i₀ : Fin n := ⟨idx.val - n, by omega⟩
        have hsum : (∑ i : Fin n, if x i then
            (if idx.val = i.val then wt else if idx.val = n + i.val then -wt else 0) else 0) =
            if x i₀ then -wt else 0 := by
          rw [Finset.sum_eq_single i₀]
          · have hne1 : idx.val ≠ i₀.val := by dsimp [i₀]; omega
            have heq2 : idx.val = n + i₀.val := by dsimp [i₀]; omega
            rw [ite_eq_right hne1, ite_eq_left heq2]
          · intro i _ hi
            have hne1 : idx.val ≠ i.val := by omega
            have hne2 : idx.val ≠ n + i.val := fun he => hi (Fin.ext (by dsimp [i₀]; omega))
            simp [hne1, hne2]
          · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
        rw [hsum]
        cases x i₀ <;> simp
      · by_cases h3 : idx.val = 2 * n
        · rw [dite_eq_right h1, dite_eq_right h2, ite_eq_left h3, ite_eq_right h1,
              ite_eq_right h2, ite_eq_left h3, zero_add]
          have hsum : (∑ i : Fin n, if x i then
              (if idx.val = i.val then wt else if idx.val = n + i.val then -wt else 0) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hi := i.isLt
              have hne1 : idx.val ≠ i.val := by omega
              have hne2 : idx.val ≠ n + i.val := by omega
              simp [hne1, hne2]
          rw [hsum]; simp
        · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
          have hsum : (∑ i : Fin n, if x i then
              (if idx.val = i.val then wt else if idx.val = n + i.val then -wt else 0) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hi := i.isLt
              have hne1 : idx.val ≠ i.val := by omega
              have hne2 : idx.val ≠ n + i.val := by omega
              simp [hne1, hne2]
          rw [hsum]; simp

private def layerGateToRealLTF {s m : ℕ} (L : TC0Layer s m) (g : Fin m) : RealLTF s where
  w j := (((L.inputs g).map fun p => if p.1 = j then p.2 else 0).sum : ℝ)
  θ := (L.threshold g : ℝ)

private theorem weightedSum_eq_linSum_layerGate {s m : ℕ} (L : TC0Layer s m) (g : Fin m)
    (prev : Cube s) :
    (RangeAvoidance.weightedSum (L.inputs g) prev : ℝ) =
      linSum (layerGateToRealLTF L g).w prev := by
  have hind : ∀ (ws : List (Fin s × ℤ)),
      RangeAvoidance.weightedSum ws prev =
        ∑ j : Fin s, if prev j then (ws.map fun p => if p.1 = j then p.2 else 0).sum else 0 := by
    intro ws
    induction ws with
    | nil => simp [RangeAvoidance.weightedSum]
    | cons p rest ih =>
      rcases p with ⟨idx, wt⟩
      simp only [RangeAvoidance.weightedSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      have hsplit : (∑ j : Fin s, if prev j then
          ((if idx = j then wt else 0) + (rest.map fun q => if q.1 = j then q.2 else 0).sum)
          else 0) =
          (∑ j : Fin s, if prev j then (if idx = j then wt else 0) else 0) +
          (∑ j : Fin s, if prev j then (rest.map fun q => if q.1 = j then q.2 else 0).sum else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases prev j <;> simp
      rw [hsplit]
      have hsing : (∑ j : Fin s, if prev j then (if idx = j then wt else 0) else 0) =
          if prev idx then wt else 0 := by
        rw [Finset.sum_eq_single idx]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hmem; exact absurd (Finset.mem_univ idx) hmem
      rw [hsing]
  rw [hind (L.inputs g)]
  unfold linSum FixedGenWeilTransferFloor.linSum layerGateToRealLTF
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases prev j
  · simp
  · simp only [↓reduceIte]
    induction (L.inputs g) with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
      split_ifs <;> simp

private theorem layerGateToRealLTF_eval {s m : ℕ} (L : TC0Layer s m) (g : Fin m) (prev : Cube s) :
    (layerGateToRealLTF L g).eval prev = L.eval prev g := by
  classical
  unfold FixedGenWeilTransferFloor.RealLTF.eval TC0Layer.eval
  change decide ((layerGateToRealLTF L g).θ ≤ linSum (layerGateToRealLTF L g).w prev) = _
  rw [← weightedSum_eq_linSum_layerGate]
  exact decide_eq_decide.mpr Int.cast_le

private theorem tc0Circuit_depth2_to_depth2Thr {n : ℕ} (C : TC0Circuit n 2) :
    ∃ D : Depth2ThrCircuit n (C.size - 1), ∀ x : Cube n, D.eval x = C.eval x := by
  cases C with
  | layer prev L2 =>
    cases prev with
    | layer prev0 L1 =>
      cases prev0 with
      | base =>
        rename_i s
        have hsize : (TC0DAG.layer (TC0DAG.layer (TC0DAG.base (n := n)) L1) L2).size - 1 = s := by
          simp [TC0DAG.size]
        let bot : Fin s → RealLTF n := fun g =>
          { w := fun i => (baseListWeight (L1.inputs g) i : ℝ)
            θ := ((L1.threshold g - baseListConst (L1.inputs g) : ℤ) : ℝ) }
        let D0 : Depth2ThrCircuit n s := { bottom := bot, top := layerGateToRealLTF L2 0 }
        have hbot_eval : ∀ (g : Fin s) (x : Cube n),
            (bot g).eval x = L1.eval (TC0DAG.base.evalWire x) g := fun g x => by
          classical
          unfold FixedGenWeilTransferFloor.RealLTF.eval TC0Layer.eval
            FixedGenWeilTransferFloor.linSum bot
          rw [weightedSum_base_eq (L1.inputs g) x]
          have hsum : (∑ i : Fin n, if x i then (baseListWeight (L1.inputs g) i : ℝ) else 0) =
              ((∑ i : Fin n, if x i then baseListWeight (L1.inputs g) i else 0 : ℤ) : ℝ) := by
            push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            cases x i <;> simp
          rw [hsum]
          refine decide_eq_decide.mpr ?_
          rw [Int.cast_le]
          omega
        have heval0 : ∀ x : Cube n,
            D0.eval x = TC0Circuit.eval (TC0DAG.layer (TC0DAG.layer (TC0DAG.base (n := n)) L1) L2) x := by
          intro x
          unfold Depth2ThrCircuit.eval TC0Circuit.eval TC0DAG.evalWire D0
          rw [layerGateToRealLTF_eval]
          congr 1; funext g; exact hbot_eval g x
        let D : Depth2ThrCircuit n ((TC0DAG.layer (TC0DAG.layer (TC0DAG.base (n := n)) L1) L2).size - 1) :=
          { bottom := fun g => bot (Fin.cast hsize g)
            top := { w := fun g => D0.top.w (Fin.cast hsize g), θ := D0.top.θ } }
        refine ⟨D, fun x => ?_⟩
        have hev : D.eval x = D0.eval x := by
          classical
          unfold Depth2ThrCircuit.eval FixedGenWeilTransferFloor.RealLTF.eval
            FixedGenWeilTransferFloor.linSum D D0
          refine decide_eq_decide.mpr (iff_of_eq (congrArg _ ?_))
          exact Fintype.sum_equiv (finCongr hsize) _ _ fun _ => rfl
        exact hev.trans (heval0 x)

/-- Encode a bit-split `(u : Fin (2^a), v : Fin (2^b), hi)` into `Cube n`. -/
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

private theorem splitLowBits_apply (a b n hi : ℕ) (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) (i : Fin n) :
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

private def realLTFToSeparableLowBits {n : ℕ} (a b hi : ℕ) (g : RealLTF n) :
    SeparableLTF (Fin (2 ^ a)) (Fin (2 ^ b)) where
  a u := ∑ i : Fin n, if i.val < a then (if u.val.testBit i.val then g.w i else 0) else 0
  b v := (∑ i : Fin n, if ¬ i.val < a ∧ i.val < a + b then
            (if v.val.testBit (i.val - a) then g.w i else 0) else 0) +
         (∑ i : Fin n, if ¬ i.val < a + b then
            (if hi.testBit (i.val - (a + b)) then g.w i else 0) else 0)
  θ := g.θ

private theorem realLTFToSeparableLowBits_eval {n : ℕ} (a b hi : ℕ) (g : RealLTF n)
    (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) :
    (realLTFToSeparableLowBits a b hi g).eval u v = g.eval (splitLowBits a b n hi u v) := by
  classical
  unfold SeparableLTF.eval realLTFToSeparableLowBits FixedGenWeilTransferFloor.RealLTF.eval
    FixedGenWeilTransferFloor.linSum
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

private def depth2MajToSeparableLowBits {n s : ℕ} (a b hi : ℕ) (C : Depth2MajCircuit n s) :
    MajOfLTF s (Fin (2 ^ a)) (Fin (2 ^ b)) where
  gates j := realLTFToSeparableLowBits a b hi (C.bottom j)
  threshold := C.threshold

private theorem depth2MajToSeparableLowBits_eval {n s : ℕ} (a b hi : ℕ) (C : Depth2MajCircuit n s)
    (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) :
    (depth2MajToSeparableLowBits a b hi C).eval u v = C.eval (splitLowBits a b n hi u v) := by
  classical
  unfold MajOfLTF.eval depth2MajToSeparableLowBits Depth2MajCircuit.eval
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (C.threshold ≤ ·) ?_))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [realLTFToSeparableLowBits_eval]

private def intTopThrToSeparableLowBits {n s : ℕ} (a b hi : ℕ)
    (g : Fin s → RealLTF n) (wTop : Fin s → ℤ) (θTop : ℤ) :
    ThrOfLTF s (Fin (2 ^ a)) (Fin (2 ^ b)) where
  gates j := realLTFToSeparableLowBits a b hi (g j)
  weights := wTop
  threshold := θTop

private theorem intTopThrToSeparableLowBits_eval {n s : ℕ} (a b hi : ℕ)
    (g : Fin s → RealLTF n) (wTop : Fin s → ℤ) (θTop : ℤ)
    (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) :
    (intTopThrToSeparableLowBits a b hi g wTop θTop).eval u v =
      evalLTF wTop θTop (fun j => (g j).eval (splitLowBits a b n hi u v)) := by
  classical
  unfold ThrOfLTF.eval intTopThrToSeparableLowBits evalLTF
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (θTop ≤ ·) ?_))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [realLTFToSeparableLowBits_eval]

/-- Partial `±1 / 0` sign matrix supported strictly on `V ⊆ X × Y`. -/
def partialSignMatrix {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (V : Finset (X × Y)) (f : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if (x, y) ∈ V then (boolSign (f x y) : ℝ) else 0

private lemma partialSignMatrix_abs_le_one {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (V : Finset (X × Y)) (f : X → Y → Bool) (x : X) (y : Y) :
    |partialSignMatrix V f x y| ≤ 1 := by
  unfold partialSignMatrix; simp only [Matrix.of_apply]
  split_ifs
  · cases f x y <;> norm_num [boolSign]
  · norm_num

private lemma partialSignMatrix_sq_le_one {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (V : Finset (X × Y)) (f : X → Y → Bool) (x : X) (y : Y) :
    partialSignMatrix V f x y * partialSignMatrix V f x y ≤ 1 := by
  unfold partialSignMatrix; simp only [Matrix.of_apply]
  split_ifs
  · cases f x y <;> norm_num [boolSign]
  · norm_num

private lemma partialSignMatrix_eq_boolSign_of_mem {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {V : Finset (X × Y)} {f : X → Y → Bool} {x : X} {y : Y} (h : (x, y) ∈ V) :
    partialSignMatrix V f x y = (boolSign (f x y) : ℝ) := by
  unfold partialSignMatrix; simp only [Matrix.of_apply, ite_eq_left h]

private theorem sum_abs_partialSignMatrix {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (V : Finset (X × Y)) (f : X → Y → Bool) :
    ∑ x : X, ∑ y : Y, |partialSignMatrix V f x y| = (V.card : ℝ) := by
  rw [← Fintype.sum_prod_type']
  have hterm : ∀ q : X × Y, |partialSignMatrix V f q.1 q.2| = if q ∈ V then (1 : ℝ) else 0 := fun q => by
    unfold partialSignMatrix
    simp only [Matrix.of_apply]
    split_ifs
    · cases f q.1 q.2 <;> norm_num [boolSign]
    · norm_num
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem partial_thrOfLTF_weightSum_lower_uncond {s : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    (V : Finset (X × Y)) (C : ThrOfLTF s X Y) (f : X → Y → Bool) {B : ℝ}
    (hB : HasOpNormLe (partialSignMatrix V f) B)
    (hagree : ∀ q ∈ V, C.eval q.1 q.2 = f q.1 q.2)
    (hlt : B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) < (V.card : ℝ)) :
    (V.card : ℝ) ≤
      (C.weightSum : ℝ) * (stairConst (Fintype.card Y) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  have hsum := sum_abs_partialSignMatrix V f
  have hnn : ∀ x y, 0 ≤ partialSignMatrix V f x y * (boolSign (C.eval x y) : ℝ) := fun x y => by
    unfold partialSignMatrix
    simp only [Matrix.of_apply]
    split_ifs with hxy
    · rw [hagree (x, y) hxy]; cases f x y <;> norm_num [boolSign]
    · simp
  have h := FixedGenWeilTransferFloor.PrimeWeierstrassFixedGen.weighted_partial_thrOfLTF_weightSum_floor_uncond
    C hB hnn (by rwa [hsum])
  rwa [hsum] at h

private theorem stairConst_nonneg_local (m : ℕ) : 0 ≤ stairConst m := by
  unfold stairConst FixedGenWeilTransferFloor.stairConst
  have hsum : 0 ≤ ∑ r ∈ Finset.range m,
      1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) :=
    Finset.sum_nonneg fun r hr => by
      have hrm : r < m := Finset.mem_range.mp hr
      have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hsin : 0 < Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · positivity
        · have hr' : (2 * (r : ℝ) + 1) < 2 * (m : ℝ) := by
            exact_mod_cast (show 2 * r + 1 < 2 * m by omega)
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [Real.pi_pos]
      exact (one_div_pos.mpr hsin).le
  positivity

private theorem sqrt_le_mul_two_pow {x c r : ℝ} {k : ℕ} (hr : 0 ≤ r)
    (hx : x ≤ c * (2 : ℝ) ^ (2 * k)) (hc : c ≤ r ^ 2) :
    Real.sqrt x ≤ r * (2 : ℝ) ^ k := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hpow : (r * (2 : ℝ) ^ k) ^ 2 = r ^ 2 * (2 : ℝ) ^ (2 * k) := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]
  rw [hpow]
  exact hx.trans (mul_le_mul_of_nonneg_right hc (by positivity))

private theorem rpow_quarter_le_mul_two_pow {x c r : ℝ} {k : ℕ} (hx0 : 0 ≤ x) (hr : 0 ≤ r)
    (hx : x ≤ c * (2 : ℝ) ^ (4 * k)) (hc : c ≤ r ^ 4) :
    x ^ ((1 : ℝ) / 4) ≤ r * (2 : ℝ) ^ k := by
  have h1 : x ≤ (r * (2 : ℝ) ^ k) ^ 4 := by
    have hpow : (r * (2 : ℝ) ^ k) ^ 4 = r ^ 4 * (2 : ℝ) ^ (4 * k) := by
      rw [mul_pow, ← pow_mul, mul_comm k 4]
    rw [hpow]
    exact hx.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hr2 : 0 ≤ r * (2 : ℝ) ^ k := by positivity
  calc x ^ ((1 : ℝ) / 4)
      ≤ ((r * (2 : ℝ) ^ k) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow hx0 h1 (by norm_num)
    _ = r * (2 : ℝ) ^ k := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hr2]
        norm_num

end Section0CircuitWrappers

/-! ## Section 1 (Upgrade A2): 100% Unconditional Zero-Hypothesis Generator-Averaged `NIST P-521` `lsb(k)` Floors -/

section UpgradeA2GeneratorAvgP521

/-! ### 1.1 Short-Weierstrass Coordinates, Exact Bézout Shift-Collision (`≤ 4`), and No 2-Torsion on `NIST P-521` -/

/-- Affine `x`-coordinate of `k • G` on `Track2.swAffCurve p a b` (`0` at infinity). -/
abbrev swPtX {p : ℕ} [Fact p.Prime] {a b : ZMod p} (G : (Track2.swAffCurve p a b).Point) (k : ℕ) : ZMod p :=
  Frontier.Track18.affPointX (k • G)

/-- Affine `y`-coordinate of `k • G` on `Track2.swAffCurve p a b` (`0` at infinity). -/
abbrev swPtY {p : ℕ} [Fact p.Prime] {a b : ZMod p} (G : (Track2.swAffCurve p a b).Point) (k : ℕ) : ZMod p :=
  Frontier.Track18.affPointY (k • G)

/-- Literal `NIST P-521` generator viewed on `Track2.swAffCurve p521_p (-3) p521_b`
(definitionally identical to `BitcoinPQShrincsVsP521Floor.p521_G`). -/
abbrev p521_G_sw : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point :=
  p521_G

private theorem sw_nsmul_mod_eq {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (Track2.swAffCurve p a b).Point} (hord : addOrderOf G = n) (m : ℕ) :
    (m % n) • G = m • G := by
  have hdiv : m % n + n * (m / n) = m := Nat.mod_add_div m n
  conv_rhs => rw [← hdiv]
  rw [add_nsmul, mul_comm n (m / n), mul_nsmul', ← hord, addOrderOf_nsmul_eq_zero,
    smul_zero, add_zero]

private theorem swPt_spec {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (Track2.swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ hns : (Track2.swAffCurve p a b).Nonsingular (swPtX G k) (swPtY G k),
      k • G = .some (swPtX G k) (swPtY G k) hns ∧
      swPtY G k ^ 2 = swPtX G k ^ 3 + a * swPtX G k + b ∧
      swPtY G k ≠ 0 := by
  have hne0 : k • G ≠ 0 := fun h0 => by
    have hdvd : n ∣ k := hord ▸ addOrderOf_dvd_of_nsmul_eq_zero h0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  cases hP : k • G with
  | zero => exact absurd hP hne0
  | some x y hns =>
    have hx : swPtX G k = x := by simp [swPtX, Frontier.Track18.affPointX, hP]
    have hy : swPtY G k = y := by simp [swPtY, Frontier.Track18.affPointY, hP]
    have heq : y ^ 2 = x ^ 3 + a * x + b := Track2.swAffCurve_equation_iff.mp hns.1
    have hy0 : y ≠ 0 := by
      intro hyz
      have hneg : -(k • G) = k • G := by
        rw [hP, WeierstrassCurve.Affine.Point.neg_some]
        congr 1; rw [Track2.swAffCurve_negY, hyz, neg_zero]
      have h2k : (2 * k) • G = 0 := by
        rw [two_mul, add_nsmul]
        calc k • G + k • G = k • G + -(k • G) := by rw [hneg]
          _ = 0 := add_neg_cancel _
      have hdvd : n ∣ 2 * k := hord ▸ addOrderOf_dvd_of_nsmul_eq_zero h2k
      have hndvd2 : ¬ n ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
      have hndvdk : n ∣ k := (hn_prime.dvd_mul.mp hdvd).resolve_left hndvd2
      exact absurd (Nat.le_of_dvd (by omega) hndvdk) (by omega)
    have _ := hp5
    exact ⟨hx ▸ hy ▸ hns, by simp [hx, hy], by rw [hx, hy]; exact heq, by rw [hy]; exact hy0⟩

private theorem swPt_neg {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (Track2.swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    swPtX G (n - k) = swPtX G k ∧ swPtY G (n - k) = -swPtY G k := by
  obtain ⟨_, hP, _, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk1 hkn
  have hneg : (n - k) • G = -(k • G) := by
    have hsum : (n - k) • G + k • G = 0 := by
      rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hkn), ← hord, addOrderOf_nsmul_eq_zero]
    exact eq_neg_of_add_eq_zero_left hsum
  refine ⟨?_, ?_⟩
  · unfold swPtX; rw [hneg, hP, WeierstrassCurve.Affine.Point.neg_some]; rfl
  · unfold swPtY; rw [hneg, hP, WeierstrassCurve.Affine.Point.neg_some]
    exact Track2.swAffCurve_negY _ _

private theorem swPtX_eq_iff {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (Track2.swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {k₁ k₂ : ℕ} (hk₁1 : 1 ≤ k₁) (hk₁n : k₁ < n) (hk₂1 : 1 ≤ k₂) (hk₂n : k₂ < n) :
    swPtX G k₁ = swPtX G k₂ ↔ k₁ = k₂ ∨ k₁ + k₂ = n := by
  constructor
  · intro hx
    obtain ⟨_, hP₁, heq₁, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk₁1 hk₁n
    obtain ⟨_, hP₂, heq₂, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk₂1 hk₂n
    have hysq : swPtY G k₁ ^ 2 = swPtY G k₂ ^ 2 := by rw [heq₁, heq₂, hx]
    have hfac : (swPtY G k₁ - swPtY G k₂) * (swPtY G k₁ + swPtY G k₂) = 0 := by
      linear_combination hysq
    rcases mul_eq_zero.mp hfac with hy_eq | hy_neg
    · have hy : swPtY G k₁ = swPtY G k₂ := sub_eq_zero.mp hy_eq
      have hpt : k₁ • G = k₂ • G := by rw [hP₁, hP₂]; congr 1
      have hdiff : (k₁ + (n - k₂)) • G = 0 := by
        rw [add_nsmul, hpt, ← add_nsmul, Nat.add_sub_of_le (le_of_lt hk₂n),
          ← hord, addOrderOf_nsmul_eq_zero]
      have hdvd : n ∣ k₁ + (n - k₂) := by
        have h := addOrderOf_dvd_of_nsmul_eq_zero hdiff; rwa [hord] at h
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by
        by_contra hne
        rcases (show q = 0 ∨ 2 ≤ q by omega) with rfl | h2
        · omega
        · have : 2 * n ≤ n * q := by calc 2 * n = n * 2 := by ring
            _ ≤ n * q := Nat.mul_le_mul_left n h2
          omega
      subst hq1; left; omega
    · have hy : swPtY G k₁ = -swPtY G k₂ := eq_neg_of_add_eq_zero_left hy_neg
      obtain ⟨hx_neg, hy_neg'⟩ := swPt_neg hp5 hn_prime hn3 hord hk₂1 hk₂n
      obtain ⟨_, hP₃, _, _⟩ := swPt_spec hp5 hn_prime hn3 hord (by omega : 1 ≤ n - k₂) (by omega)
      have hpt : k₁ • G = (n - k₂) • G := by
        rw [hP₁, hP₃]; simp only [hx, hx_neg, hy, hy_neg']
      have hdiff : (k₁ + k₂) • G = 0 := by
        rw [add_nsmul, hpt, ← add_nsmul, Nat.sub_add_cancel (le_of_lt hk₂n),
          ← hord, addOrderOf_nsmul_eq_zero]
      have hdvd : n ∣ k₁ + k₂ := by
        have h := addOrderOf_dvd_of_nsmul_eq_zero hdiff; rwa [hord] at h
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by
        by_contra hne
        rcases (show q = 0 ∨ 2 ≤ q by omega) with rfl | h2
        · omega
        · have : 2 * n ≤ n * q := by calc 2 * n = n * 2 := by ring
            _ ≤ n * q := Nat.mul_le_mul_left n h2
          omega
      subst hq1; right; omega
  · rintro (rfl | hsum)
    · rfl
    · have h2 : k₂ = n - k₁ := by omega
      rw [h2]; exact (swPt_neg hp5 hn_prime hn3 hord hk₁1 hk₁n).1.symm

private theorem sw_evenY_card_and_inj {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (Track2.swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n) :
    let E := (Finset.Icc 1 (n - 1)).filter fun k => (swPtY G k).val % 2 = 0
    Set.InjOn (swPtX G) E ∧ E.card = (n - 1) / 2 := by
  intro E
  have hp_odd : p % 2 = 1 := by
    have hp_pr : Nat.Prime p := Fact.out
    rcases hp_pr.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hneg_parity : ∀ k ∈ Finset.Icc 1 (n - 1),
      (swPtY G (n - k)).val % 2 = 1 - (swPtY G k).val % 2 := fun k hk => by
    have hki := Finset.mem_Icc.mp hk
    obtain ⟨_, _, _, hy_ne⟩ := swPt_spec hp5 hn_prime hn3 hord hki.1 (by omega)
    have hny := (swPt_neg hp5 hn_prime hn3 hord hki.1 (by omega)).2
    rw [hny]
    have hy_pos : 0 < (swPtY G k).val := Nat.pos_of_ne_zero fun h0 =>
      hy_ne (by rw [← ZMod.natCast_zmod_val (swPtY G k), h0]; simp)
    have hy_lt : (swPtY G k).val < p := ZMod.val_lt _
    have hval_neg : (-swPtY G k).val = p - (swPtY G k).val := by
      have : NeZero p := ⟨by omega⟩
      rw [ZMod.neg_val']; exact Nat.mod_eq_of_lt (by omega)
    rw [hval_neg]; omega
  constructor
  · intro k₁ hk₁ k₂ hk₂ hx
    simp only [Finset.mem_coe, E, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    rcases (swPtX_eq_iff hp5 hn_prime hn3 hord hk₁.1.1 (by omega) hk₂.1.1 (by omega)).mp hx with
      rfl | hsum
    · rfl
    · have hk2_eq : k₂ = n - k₁ := by omega
      have hp1 := hneg_parity k₁ (Finset.mem_Icc.mpr hk₁.1)
      rw [← hk2_eq, hk₁.2, hk₂.2] at hp1; omega
  · set O := (Finset.Icc 1 (n - 1)).filter fun k => (swPtY G k).val % 2 = 1
    have hbij : E.card = O.card := by
      refine Finset.card_bij (fun k _ => n - k) ?_ ?_ ?_
      · intro k hk
        simp only [E, O, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        have hp1 := hneg_parity k (Finset.mem_Icc.mpr hk.1)
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [E, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega
      · intro k hk
        simp only [O, Finset.mem_filter, Finset.mem_Icc] at hk
        refine ⟨n - k, ?_, by omega⟩
        simp only [E, Finset.mem_filter, Finset.mem_Icc]
        have hp1 := hneg_parity (n - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hnk : n - (n - k) = k := by omega
        rw [hnk, hk.2] at hp1
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hunion : E ∪ O = Finset.Icc 1 (n - 1) := by
      ext k; simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases Nat.mod_two_eq_zero_or_one (swPtY G k).val with h0 | h1
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h1⟩
    have hdisj : Disjoint E O := Finset.disjoint_left.mpr fun k h1 h2 => by
      simp only [E, O, Finset.mem_filter] at h1 h2; omega
    have hsum : E.card + O.card = n - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]; omega
    omega

/-- Explicit monic degree-4 Bézout shift-collision polynomial on short Weierstrass curves. -/
private noncomputable def swShiftQuartic {p : ℕ} (a x₀ y₀ c : ZMod p) : (ZMod p)[X] :=
  (C (3 * x₀ ^ 2 + a) - C c * X - X ^ 2) ^ 2 - C (4 * y₀ ^ 2) * (C (c + 3 * x₀) + C 2 * X)

private theorem swShiftQuartic_monic_deg4 {p : ℕ} [Fact p.Prime] (a x₀ y₀ c : ZMod p) :
    (swShiftQuartic a x₀ y₀ c).Monic ∧ (swShiftQuartic a x₀ y₀ c).natDegree = 4 := by
  have hinner_deg : (X ^ 2 + C c * X - C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).natDegree = 2 ∧
      (X ^ 2 + C c * X - C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).Monic := by
    have h1 : (X ^ 2 + C c * X : (ZMod p)[X]).Monic := by
      have hlt : (C c * X : (ZMod p)[X]).degree < (X ^ 2 : (ZMod p)[X]).degree := by
        calc (C c * X : (ZMod p)[X]).degree ≤ (C c : (ZMod p)[X]).degree + X.degree := degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
          _ < 2 := by decide
          _ = (X ^ 2 : (ZMod p)[X]).degree := by rw [degree_X_pow]; rfl
      exact (monic_X_pow 2).add_of_left hlt
    have h1_deg : (X ^ 2 + C c * X : (ZMod p)[X]).natDegree = 2 := by
      have hlt : (C c * X : (ZMod p)[X]).natDegree < (X ^ 2 : (ZMod p)[X]).natDegree := by
        have hle : (C c * X : (ZMod p)[X]).natDegree ≤ 1 :=
          natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X])
        rw [natDegree_X_pow]; omega
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    have hlt2 : (C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).degree < (X ^ 2 + C c * X : (ZMod p)[X]).degree := by
      calc (C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).degree ≤ 0 := degree_C_le
        _ < 2 := by decide
        _ = (X ^ 2 + C c * X : (ZMod p)[X]).degree := by
            rw [Polynomial.degree_eq_natDegree h1.ne_zero, h1_deg]; rfl
    have hmon2 : (X ^ 2 + C c * X - C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).Monic := by
      rw [sub_eq_add_neg]
      exact h1.add_of_left (by rw [degree_neg]; exact hlt2)
    have hdeg2 : (X ^ 2 + C c * X - C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).natDegree = 2 := by
      have hlt2n : (C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).natDegree <
          (X ^ 2 + C c * X : (ZMod p)[X]).natDegree := by
        rw [natDegree_C, h1_deg]; omega
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg]; exact hlt2n),
        h1_deg]
    exact ⟨hdeg2, hmon2⟩
  have hsq_eq : (C (3 * x₀ ^ 2 + a) - C c * X - X ^ 2 : (ZMod p)[X]) ^ 2 =
      (X ^ 2 + C c * X - C (3 * x₀ ^ 2 + a)) ^ 2 := by ring
  have hsq_mon : ((C (3 * x₀ ^ 2 + a) - C c * X - X ^ 2 : (ZMod p)[X]) ^ 2).Monic := by
    rw [hsq_eq]; exact hinner_deg.2.pow 2
  have hsq_deg : ((C (3 * x₀ ^ 2 + a) - C c * X - X ^ 2 : (ZMod p)[X]) ^ 2).natDegree = 4 := by
    rw [hsq_eq, hinner_deg.2.natDegree_pow, hinner_deg.1]
  have hlin_deg : (C (4 * y₀ ^ 2) * (C (c + 3 * x₀) + C 2 * X) : (ZMod p)[X]).natDegree ≤ 1 := by
    calc (C (4 * y₀ ^ 2) * (C (c + 3 * x₀) + C 2 * X) : (ZMod p)[X]).natDegree
        ≤ (C (4 * y₀ ^ 2) : (ZMod p)[X]).natDegree + (C (c + 3 * x₀) + C 2 * X).natDegree :=
          natDegree_mul_le
      _ ≤ 0 + max (C (c + 3 * x₀) : (ZMod p)[X]).natDegree (C 2 * X : (ZMod p)[X]).natDegree := by
          rw [natDegree_C]; exact add_le_add le_rfl (natDegree_add_le _ _)
      _ ≤ 1 := by
          have hC : (C (c + 3 * x₀) : (ZMod p)[X]).natDegree = 0 := natDegree_C _
          have hCX : (C 2 * X : (ZMod p)[X]).natDegree ≤ 1 :=
            natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X])
          omega
  have hlt_deg : (C (4 * y₀ ^ 2) * (C (c + 3 * x₀) + C 2 * X) : (ZMod p)[X]).degree <
      ((C (3 * x₀ ^ 2 + a) - C c * X - X ^ 2 : (ZMod p)[X]) ^ 2).degree := by
    calc (C (4 * y₀ ^ 2) * (C (c + 3 * x₀) + C 2 * X) : (ZMod p)[X]).degree
        ≤ (C (4 * y₀ ^ 2) * (C (c + 3 * x₀) + C 2 * X) : (ZMod p)[X]).natDegree := degree_le_natDegree
      _ ≤ (1 : WithBot ℕ) := by exact_mod_cast hlin_deg
      _ < (4 : WithBot ℕ) := by decide
      _ = ((C (3 * x₀ ^ 2 + a) - C c * X - X ^ 2 : (ZMod p)[X]) ^ 2).degree := by
          rw [Polynomial.degree_eq_natDegree hsq_mon.ne_zero, hsq_deg]; rfl
  unfold swShiftQuartic
  constructor
  · rw [sub_eq_add_neg]
    exact hsq_mon.add_of_left (by simpa [degree_neg] using hlt_deg)
  · rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_neg, hsq_deg]; omega), hsq_deg]

/-- **Sharp Short Weierstrass Bézout Shift-Collision Bound (`≤ 4`):**
For ANY prime `p ≥ 5`, ANY short Weierstrass generator `G` of prime order `n > 3`, ANY `c ≠ 0`,
and ANY `1 ≤ Δ < n`: at most `4` scalars `k ∈ {1, ..., n - 1}` satisfy `x((k + Δ) G) = x(k G) + c`. -/
private theorem weierstrass_x_shift_collision_le_four {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (Track2.swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {c : ZMod p} (_hc : c ≠ 0) {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔn : Δ < n) :
    ((Finset.Icc 1 (n - 1)).filter fun k =>
      (k + Δ) % n ≠ 0 ∧ swPtX G ((k + Δ) % n) = swPtX G k + c).card ≤ 4 := by
  classical
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  obtain ⟨hnsQ, hQ_eq, heqQ, hyQ_ne⟩ := swPt_spec hp5 hn_prime hn3 hord hΔ1 hΔn
  set x₀ : ZMod p := swPtX G Δ
  set y₀ : ZMod p := swPtY G Δ
  set H : (ZMod p)[X] := swShiftQuartic a x₀ y₀ c
  obtain ⟨hH_mon, hH_deg⟩ := swShiftQuartic_monic_deg4 a x₀ y₀ c
  have hH_ne : H ≠ 0 := hH_mon.ne_zero
  set S := (Finset.Icc 1 (n - 1)).filter fun k =>
    (k + Δ) % n ≠ 0 ∧ swPtX G ((k + Δ) % n) = swPtX G k + c
  have hmem_and_y : ∀ k ∈ S,
      H.eval (swPtX G k - x₀) = 0 ∧
      (swPtX G k = x₀ → k = Δ) ∧
      (swPtX G k ≠ x₀ →
        2 * y₀ * swPtY G k = 2 * y₀ ^ 2 + (3 * x₀ ^ 2 + a) * (swPtX G k - x₀) -
          c * (swPtX G k - x₀) ^ 2 - (swPtX G k - x₀) ^ 3) := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk1, hkn1⟩, hsum_ne, hx_add⟩
    have hkn : k < n := by omega
    obtain ⟨hnsP, hP_eq, heqP, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk1 hkn
    set x : ZMod p := swPtX G k
    set y : ZMod p := swPtY G k
    have hkd1 : 1 ≤ (k + Δ) % n := Nat.pos_of_ne_zero hsum_ne
    have hkdn : (k + Δ) % n < n := Nat.mod_lt _ (by omega)
    obtain ⟨_, hR_eq, _, _⟩ := swPt_spec hp5 hn_prime hn3 hord hkd1 hkdn
    have hadd_pt : k • G + Δ • G = ((k + Δ) % n) • G := by
      rw [← add_nsmul, sw_nsmul_mod_eq hord]
    rw [hP_eq, hQ_eq, hR_eq] at hadd_pt
    by_cases hxeq : x = x₀
    · have hy_not_neg : y ≠ (Track2.swAffCurve p a b).negY x₀ y₀ := by
        intro hyn
        have hzero : (WeierstrassCurve.Affine.Point.some x y hnsP) +
            (WeierstrassCurve.Affine.Point.some x₀ y₀ hnsQ) = 0 :=
          WeierstrassCurve.Affine.Point.add_of_Y_eq hxeq hyn
        rw [hadd_pt] at hzero; cases hzero
      have hysq : y ^ 2 = y₀ ^ 2 := by rw [heqP, heqQ, hxeq]
      have hnegY : (Track2.swAffCurve p a b).negY x₀ y₀ = -y₀ := Track2.swAffCurve_negY x₀ y₀
      have hy_eq : y = y₀ := by
        have hfac : (y - y₀) * (y + y₀) = 0 := by linear_combination hysq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact sub_eq_zero.mp h1
        · exact absurd (eq_neg_of_add_eq_zero_left h2) (hnegY ▸ hy_not_neg)
      have hkeq : k = Δ := by
        rcases (swPtX_eq_iff hp5 hn_prime hn3 hord hk1 hkn hΔ1 hΔn).mp hxeq with rfl | hsum
        · rfl
        · have hk_eq : k = n - Δ := by omega
          have hy_neg := (swPt_neg hp5 hn_prime hn3 hord hΔ1 hΔn).2
          have : y = -y₀ := by dsimp only [y, y₀]; rw [hk_eq]; exact hy_neg
          have : (2 : ZMod p) * y₀ = 0 := by linear_combination -hy_eq + this
          exact absurd ((mul_eq_zero.mp this).resolve_left h2_ne) hyQ_ne
      have hslope_eq : (Track2.swAffCurve p a b).slope x x₀ y y₀ = (3 * x₀ ^ 2 + a) / (2 * y₀) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne hxeq hy_not_neg]
        simp only [Track2.swAffCurve, Track2.swCurve, WeierstrassCurve.toAffine,
          WeierstrassCurve.Affine.negY, hxeq, hy_eq]; ring_nf
      have hneg_pair : ¬ (x = x₀ ∧ y = (Track2.swAffCurve p a b).negY x₀ y₀) :=
        fun ⟨_, hy⟩ => hy_not_neg hy
      have hadd_formula := WeierstrassCurve.Affine.Point.add_some hneg_pair (h₁ := hnsP) (h₂ := hnsQ)
      rw [hadd_pt] at hadd_formula
      have hx_eq : swPtX G ((k + Δ) % n) =
          (Track2.swAffCurve p a b).addX x x₀ ((Track2.swAffCurve p a b).slope x x₀ y y₀) :=
        (WeierstrassCurve.Affine.Point.some.inj hadd_formula).1
      rw [hx_add, Track2.swAffCurve_addX, hslope_eq, hxeq] at hx_eq
      have h2y_ne : 2 * y₀ ≠ 0 := mul_ne_zero h2_ne hyQ_ne
      have hmul : (x₀ + c) * (2 * y₀) ^ 2 = (3 * x₀ ^ 2 + a) ^ 2 - (x₀ + x₀) * (2 * y₀) ^ 2 := by
        have h1 := congrArg (· * (2 * y₀) ^ 2) hx_eq
        field_simp [h2y_ne] at h1; linear_combination h1
      have hH0 : H.eval (x - x₀) = 0 := by
        rw [hxeq, sub_self]
        simp only [H, swShiftQuartic, eval_sub, eval_pow, eval_mul, eval_add, eval_C, eval_X]
        linear_combination -hmul
      exact ⟨hH0, fun _ => hkeq, fun hne => absurd hxeq hne⟩
    · have hneg_pair : ¬ (x = x₀ ∧ y = (Track2.swAffCurve p a b).negY x₀ y₀) :=
        fun ⟨hx, _⟩ => hxeq hx
      have hadd_formula := WeierstrassCurve.Affine.Point.add_some hneg_pair (h₁ := hnsP) (h₂ := hnsQ)
      rw [hadd_pt] at hadd_formula
      have hx_eq : swPtX G ((k + Δ) % n) =
          (Track2.swAffCurve p a b).addX x x₀ ((Track2.swAffCurve p a b).slope x x₀ y y₀) :=
        (WeierstrassCurve.Affine.Point.some.inj hadd_formula).1
      have hslope_eq : (Track2.swAffCurve p a b).slope x x₀ y y₀ = (y - y₀) / (x - x₀) :=
        WeierstrassCurve.Affine.slope_of_X_ne hxeq
      rw [hx_add, Track2.swAffCurve_addX, hslope_eq] at hx_eq
      set t : ZMod p := x - x₀
      have ht_ne : t ≠ 0 := sub_ne_zero.mpr hxeq
      have hchord : (y - y₀) ^ 2 = (2 * x + x₀ + c) * t ^ 2 := by
        have h1 := congrArg (· * t ^ 2) hx_eq
        field_simp [ht_ne] at h1; linear_combination -h1
      have hdiff_curve : y ^ 2 - y₀ ^ 2 = t * (t ^ 2 + 3 * x₀ * t + 3 * x₀ ^ 2 + a) := by
        have hx_sub : x = x₀ + t := by ring
        rw [heqP, heqQ, hx_sub]; ring
      have h2y_eq : 2 * y₀ * y = 2 * y₀ ^ 2 + (3 * x₀ ^ 2 + a) * t - c * t ^ 2 - t ^ 3 := by
        have hx_sub : x = x₀ + t := by ring
        rw [hx_sub] at hchord
        have hlin : (y - y₀) ^ 2 = (y ^ 2 - y₀ ^ 2) + 2 * y₀ ^ 2 - 2 * y₀ * y := by ring
        linear_combination hdiff_curve - hchord + hlin
      have hsq_id : (2 * y₀ * y) ^ 2 - 4 * y₀ ^ 2 * (x ^ 3 + a * x + b) = 0 := by
        rw [← heqP]; ring
      have hH_mul : t ^ 2 * H.eval t = 0 := by
        have hx_sub : x = x₀ + t := by ring
        have hsq_id' : (2 * y₀ * y) ^ 2 - 4 * y₀ ^ 2 * ((x₀ + t) ^ 3 + a * (x₀ + t) + b) = 0 := by
          rw [← hx_sub]; exact hsq_id
        have hpoly : (2 * y₀ ^ 2 + (3 * x₀ ^ 2 + a) * t - c * t ^ 2 - t ^ 3) ^ 2 -
            4 * y₀ ^ 2 * ((x₀ + t) ^ 3 + a * (x₀ + t) + b) =
            t ^ 2 * ((3 * x₀ ^ 2 + a - c * t - t ^ 2) ^ 2 - 4 * y₀ ^ 2 * (c + 3 * x₀ + 2 * t)) +
            4 * y₀ ^ 2 * (y₀ ^ 2 - (x₀ ^ 3 + a * x₀ + b)) := by ring
        have hHev : H.eval t = (3 * x₀ ^ 2 + a - c * t - t ^ 2) ^ 2 -
            4 * y₀ ^ 2 * (c + 3 * x₀ + 2 * t) := by
          simp [H, swShiftQuartic]
        rw [hHev]
        linear_combination -hpoly - (2 * y₀ * y + (2 * y₀ ^ 2 + (3 * x₀ ^ 2 + a) * t - c * t ^ 2 - t ^ 3)) * h2y_eq
          + hsq_id' - 4 * y₀ ^ 2 * heqQ
      have hHt : H.eval t = 0 := (mul_eq_zero.mp hH_mul).resolve_left (pow_ne_zero 2 ht_ne)
      exact ⟨hHt, fun h => absurd h hxeq, fun _ => h2y_eq⟩
  have hcard_le : S.card ≤ H.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun k => swPtX G k - x₀) ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hH_ne]
      exact (hmem_and_y k hk).1
    · intro k₁ hk₁ k₂ hk₂ htx
      have hx_eq : swPtX G k₁ = swPtX G k₂ := sub_left_inj.mp htx
      have h1 := hmem_and_y k₁ hk₁
      have h2 := hmem_and_y k₂ hk₂
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      by_cases hx0 : swPtX G k₁ = x₀
      · rw [h1.2.1 hx0, h2.2.1 (hx_eq ▸ hx0)]
      · have hy_eq : swPtY G k₁ = swPtY G k₂ := by
          have he1 := h1.2.2 hx0
          have he2 := h2.2.2 (hx_eq ▸ hx0)
          rw [hx_eq] at he1
          have hsub : (2 * y₀) * (swPtY G k₁ - swPtY G k₂) = 0 := by linear_combination he1 - he2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (mul_ne_zero h2_ne hyQ_ne))
        rcases (swPtX_eq_iff hp5 hn_prime hn3 hord hk₁.1.1 (by omega) hk₂.1.1 (by omega)).mp hx_eq with
          rfl | hsum
        · rfl
        · have hk2_eq : k₂ = n - k₁ := by omega
          have hy_neg := (swPt_neg hp5 hn_prime hn3 hord hk₁.1.1 (by omega)).2
          rw [hk2_eq, hy_neg] at hy_eq
          obtain ⟨_, _, _, hy1_ne⟩ := swPt_spec hp5 hn_prime hn3 hord hk₁.1.1 (by omega)
          have : (2 : ZMod p) * swPtY G k₁ = 0 := by linear_combination hy_eq
          exact absurd ((mul_eq_zero.mp this).resolve_left h2_ne) hy1_ne
  calc S.card ≤ H.roots.toFinset.card := hcard_le
    _ ≤ H.roots.card := Multiset.toFinset_card_le _
    _ ≤ H.natDegree := Polynomial.card_roots' H
    _ = 4 := hH_deg

/-- **No 2-Torsion on Literal `NIST P-521`:**
Because `#E_{P-521}(𝔽_p) = p521_n` is an odd prime (`p521_fintype_card_eq_n`), the right-hand
cubic `x³ - 3x + p521_b` NEVER vanishes over `𝔽_{2^521 - 1}`! -/
theorem p521_cubic_ne_zero (x : ZMod p521_p) :
    x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 := by
  intro h0
  have heq : p521_affCurve.Equation x 0 := by
    change (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Equation x 0
    rw [Track2.swAffCurve_equation_iff, h0]; ring
  have hns : p521_affCurve.Nonsingular x 0 :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero p521_curve_Δ_ne_zero).mp heq
  let P : p521_affCurve.Point := .some x 0 hns
  have hP_ne : P ≠ 0 := by intro h; dsimp only [P] at h; cases h
  have hneg : -P = P := by
    have hny : -(p521_affCurve.a₁ * x) - p521_affCurve.a₃ = 0 := by
      change -(0 * x) - 0 = 0; ring
    dsimp only [P]
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp [WeierstrassCurve.Affine.negY, hny]
  have h2P : 2 • P = 0 := by
    rw [two_nsmul]; calc P + P = P + -P := by rw [hneg]
      _ = 0 := add_neg_cancel P
  have hdvd2 : addOrderOf P ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2P
  have hord2 : addOrderOf P = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
    · exfalso
      have h1P : 1 • P = 0 := h1 ▸ addOrderOf_nsmul_eq_zero P
      simp only [one_nsmul] at h1P
      exact hP_ne h1P
    · exact h2
  have hdvd_card : addOrderOf P ∣ Fintype.card p521_affCurve.Point :=
    addOrderOf_dvd_card (x := P)
  rw [hord2, p521_fintype_card_eq_n] at hdvd_card
  have hodd : p521_n % 2 = 1 := by norm_num [p521_n]
  omega

/-- Cofactor-1 surjectivity on literal `NIST P-521`: every affine point `P ≠ 0` is `k • p521_G`
for some `k ∈ Icc 1 (p521_n - 1)`. -/
private theorem p521_exists_scalar_of_ne_zero (P : p521_affCurve.Point) (hP : P ≠ 0) :
    ∃ k ∈ Finset.Icc 1 (p521_n - 1), k • p521_G = P := by
  classical
  have hn_pos : 0 < p521_n := p521_n_prime.pos
  let img : Finset p521_affCurve.Point := (Finset.range p521_n).image (· • p521_G)
  have hinj : Set.InjOn (· • p521_G) (Finset.range p521_n : Set ℕ) := by
    intro a ha b hb heq
    have ha' : a < p521_n := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have hb' : b < p521_n := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    wlog hab : a ≤ b generalizing a b
    · exact (this hb ha heq.symm hb' ha' (by omega)).symm
    have hdiff : (b - a) • p521_G = 0 := by
      have : (b - a) • p521_G + a • p521_G = b • p521_G := by
        rw [← add_nsmul, Nat.sub_add_cancel hab]
      dsimp only at heq
      rw [heq] at this
      exact add_right_cancel (this.trans (zero_add _).symm)
    have hdvd : p521_n ∣ b - a := p521_addOrderOf_G ▸ addOrderOf_dvd_of_nsmul_eq_zero hdiff
    rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
    · omega
    · exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  have hcard : img.card = Fintype.card p521_affCurve.Point := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, p521_fintype_card_eq_n]
  have huniv : img = Finset.univ := Finset.eq_univ_of_card img hcard
  have hmem : P ∈ img := huniv ▸ Finset.mem_univ P
  rcases Finset.mem_image.mp hmem with ⟨k, hk_range, hk_eq⟩
  have hkn : k < p521_n := Finset.mem_range.mp hk_range
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, zero_nsmul] at hk_eq
    exact hP hk_eq.symm
  exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hk_eq⟩

/-! ### 1.2 Complex Schatten-4 Engine & Generator-Averaged Operator Norm (Using `Track22.oddParitySign_fourier_L1_le`) -/

private def HasComplexOpNormLe {X Y : Type*} [Fintype X] [Fintype Y]
    (E : Matrix X Y ℂ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : Y → ℂ, ∑ x : X, ‖∑ y : Y, E x y * v y‖ ^ 2 ≤ B ^ 2 * ∑ y : Y, ‖v y‖ ^ 2

private noncomputable def schatten4Sum {X Y : Type*} [Fintype X] [Fintype Y]
    (E : Matrix X Y ℂ) : ℝ :=
  ∑ y₁ : Y, ∑ y₂ : Y, ‖∑ x : X, starRingEnd ℂ (E x y₁) * E x y₂‖ ^ 2

private theorem schatten4Sum_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (E : Matrix X Y ℂ) :
    0 ≤ schatten4Sum E :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem hasComplexOpNormLe_of_schatten4 {X Y : Type*} [Fintype X] [Fintype Y]
    (E : Matrix X Y ℂ) :
    HasComplexOpNormLe E ((schatten4Sum E) ^ ((1 : ℝ) / 4)) := by
  have hS_nn : 0 ≤ schatten4Sum E := schatten4Sum_nonneg E
  refine ⟨Real.rpow_nonneg hS_nn _, fun v => ?_⟩
  let G : Y → Y → ℂ := fun y₁ y₂ => ∑ x : X, starRingEnd ℂ (E x y₁) * E x y₂
  have hlhs_eq : (∑ x : X, ‖∑ y : Y, E x y * v y‖ ^ 2 : ℝ) =
      (∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂)).re := by
    have hC : (↑(∑ x : X, ‖∑ y : Y, E x y * v y‖ ^ 2) : ℂ) =
        ∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂) := by
      rw [Complex.ofReal_sum]
      calc ∑ x : X, (↑(‖∑ y : Y, E x y * v y‖ ^ 2) : ℂ)
          = ∑ x : X, starRingEnd ℂ (∑ y : Y, E x y * v y) * (∑ y : Y, E x y * v y) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ∑ x : X, ∑ y₁ : Y, ∑ y₂ : Y,
              (starRingEnd ℂ (E x y₁) * E x y₂) * (starRingEnd ℂ (v y₁) * v y₂) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun y₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y₂ _ => by rw [map_mul]; ring
        _ = ∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y₂ _ => by dsimp only [G]; rw [Finset.sum_mul]
    rw [← hC, Complex.ofReal_re]
  rw [hlhs_eq]
  have hle_norm : (∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂)).re ≤
      ∑ y₁ : Y, ∑ y₂ : Y, ‖G y₁ y₂‖ * (‖v y₁‖ * ‖v y₂‖) := by
    calc (∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂)).re
        ≤ ‖∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂)‖ := Complex.re_le_norm _
      _ ≤ ∑ y₁ : Y, ‖∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂)‖ := norm_sum_le _ _
      _ ≤ ∑ y₁ : Y, ∑ y₂ : Y, ‖G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂)‖ :=
            Finset.sum_le_sum fun y₁ _ => norm_sum_le _ _
      _ = ∑ y₁ : Y, ∑ y₂ : Y, ‖G y₁ y₂‖ * (‖v y₁‖ * ‖v y₂‖) := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by
              rw [norm_mul, norm_mul, Complex.norm_conj]
  refine hle_norm.trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Y × Y))
    (fun q => ‖G q.1 q.2‖) (fun q => ‖v q.1‖ * ‖v q.2‖)
  have hsum1 : (∑ q : Y × Y, ‖G q.1 q.2‖ ^ 2) = schatten4Sum E := by
    rw [Fintype.sum_prod_type]; rfl
  have hsum2 : (∑ q : Y × Y, (‖v q.1‖ * ‖v q.2‖) ^ 2) = (∑ y : Y, ‖v y‖ ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ => by ring
  have hsum_lhs : (∑ q : Y × Y, ‖G q.1 q.2‖ * (‖v q.1‖ * ‖v q.2‖)) =
      ∑ y₁ : Y, ∑ y₂ : Y, ‖G y₁ y₂‖ * (‖v y₁‖ * ‖v y₂‖) := Fintype.sum_prod_type _
  rw [hsum1, hsum2, hsum_lhs] at hcs
  have hBsq : ((schatten4Sum E) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (schatten4Sum E) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hS_nn]; congr 1; norm_num
  rw [hBsq]
  have hrhs_nn : 0 ≤ Real.sqrt (schatten4Sum E) * ∑ y : Y, ‖v y‖ ^ 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_sq_le_sq _ hrhs_nn
  rw [mul_pow, Real.sq_sqrt hS_nn]
  exact hcs

private theorem sqrt_sum_norm_sum_le {ι X : Type*} [Fintype X]
    (s : Finset ι) (f : ι → X → ℂ) :
    Real.sqrt (∑ x : X, ‖∑ i ∈ s, f i x‖ ^ 2) ≤
      ∑ i ∈ s, Real.sqrt (∑ x : X, ‖f i x‖ ^ 2) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have h2 : ∀ g h : X → ℂ,
        Real.sqrt (∑ x : X, ‖g x + h x‖ ^ 2) ≤
          Real.sqrt (∑ x : X, ‖g x‖ ^ 2) + Real.sqrt (∑ x : X, ‖h x‖ ^ 2) := fun g h => by
      have hg_nn : 0 ≤ ∑ x : X, ‖g x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hh_nn : 0 ≤ ∑ x : X, ‖h x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), add_sq,
        Real.sq_sqrt hg_nn, Real.sq_sqrt hh_nn]
      have hpt : (∑ x : X, ‖g x + h x‖ ^ 2) ≤
          (∑ x : X, ‖g x‖ ^ 2) + 2 * (∑ x : X, ‖g x‖ * ‖h x‖) + (∑ x : X, ‖h x‖ ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        have htri : ‖g x + h x‖ ≤ ‖g x‖ + ‖h x‖ := norm_add_le _ _
        nlinarith [norm_nonneg (g x + h x), norm_nonneg (g x), norm_nonneg (h x)]
      have hcs : ∑ x : X, ‖g x‖ * ‖h x‖ ≤
          Real.sqrt (∑ x : X, ‖g x‖ ^ 2) * Real.sqrt (∑ x : X, ‖h x‖ ^ 2) := by
        apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        rw [mul_pow, Real.sq_sqrt hg_nn, Real.sq_sqrt hh_nn]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖g x‖) (fun x => ‖h x‖)
      linarith
    have hstep := h2 (f a) (fun x => ∑ i ∈ t, f i x)
    simp_rw [Finset.sum_insert ha]
    linarith

private theorem hasOpNormLe_of_complex_linear_comb {ι X Y : Type*} [Fintype X] [Fintype Y]
    (s : Finset ι) (M : Matrix X Y ℝ) (c : ι → ℂ) (E : ι → Matrix X Y ℂ) (B : ι → ℝ)
    (hM : ∀ x y, (M x y : ℂ) = ∑ γ ∈ s, c γ * E γ x y)
    (hE : ∀ γ ∈ s, HasComplexOpNormLe (E γ) (B γ)) :
    HasOpNormLe M (∑ γ ∈ s, ‖c γ‖ * B γ) := by
  have hB_nn : 0 ≤ ∑ γ ∈ s, ‖c γ‖ * B γ :=
    Finset.sum_nonneg fun γ hγ => mul_nonneg (norm_nonneg _) (hE γ hγ).1
  refine ⟨hB_nn, fun v => ?_⟩
  let vC : Y → ℂ := fun y => (v y : ℂ)
  have hv_norm : (∑ y : Y, ‖vC y‖ ^ 2) = ∑ y : Y, v y ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => by simp [vC, Complex.norm_real]
  have hlhs_eq : (∑ x : X, (∑ y : Y, M x y * v y) ^ 2) =
      ∑ x : X, ‖∑ γ ∈ s, c γ * (∑ y : Y, E γ x y * vC y)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsum : ((∑ y : Y, M x y * v y : ℝ) : ℂ) =
        ∑ γ ∈ s, c γ * (∑ y : Y, E γ x y * vC y) := by
      rw [Complex.ofReal_sum]
      calc ∑ y : Y, ((M x y * v y : ℝ) : ℂ)
          = ∑ y : Y, (∑ γ ∈ s, c γ * E γ x y) * vC y := by
              refine Finset.sum_congr rfl fun y _ => by rw [Complex.ofReal_mul, hM x y]
        _ = ∑ y : Y, ∑ γ ∈ s, c γ * (E γ x y * vC y) := by
              refine Finset.sum_congr rfl fun y _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun γ _ => by ring
        _ = ∑ γ ∈ s, ∑ y : Y, c γ * (E γ x y * vC y) := Finset.sum_comm
        _ = ∑ γ ∈ s, c γ * (∑ y : Y, E γ x y * vC y) := by
              refine Finset.sum_congr rfl fun γ _ => (Finset.mul_sum _ _ _).symm
    have hnorm : ‖((∑ y : Y, M x y * v y : ℝ) : ℂ)‖ = |∑ y : Y, M x y * v y| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← sq_abs, ← hnorm, hsum]
  rw [hlhs_eq]
  have htri : Real.sqrt (∑ x : X, ‖∑ γ ∈ s, c γ * (∑ y : Y, E γ x y * vC y)‖ ^ 2) ≤
      (∑ γ ∈ s, ‖c γ‖ * B γ) * Real.sqrt (∑ y : Y, v y ^ 2) := by
    calc Real.sqrt (∑ x : X, ‖∑ γ ∈ s, c γ * (∑ y : Y, E γ x y * vC y)‖ ^ 2)
        ≤ ∑ γ ∈ s, Real.sqrt (∑ x : X, ‖c γ * (∑ y : Y, E γ x y * vC y)‖ ^ 2) :=
          sqrt_sum_norm_sum_le s (fun γ x => c γ * (∑ y : Y, E γ x y * vC y))
      _ ≤ ∑ γ ∈ s, (‖c γ‖ * B γ) * Real.sqrt (∑ y : Y, v y ^ 2) := by
          refine Finset.sum_le_sum fun γ hγ => ?_
          have hpull : (∑ x : X, ‖c γ * (∑ y : Y, E γ x y * vC y)‖ ^ 2) =
              ‖c γ‖ ^ 2 * (∑ x : X, ‖∑ y : Y, E γ x y * vC y‖ ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, mul_pow]
          rw [hpull, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
          have hEγ := (hE γ hγ).2 vC
          rw [hv_norm] at hEγ
          have hsq : Real.sqrt (∑ x : X, ‖∑ y : Y, E γ x y * vC y‖ ^ 2) ≤
              B γ * Real.sqrt (∑ y : Y, v y ^ 2) := by
            apply le_of_sq_le_sq _ (mul_nonneg (hE γ hγ).1 (Real.sqrt_nonneg _))
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            exact hEγ
          have := mul_le_mul_of_nonneg_left hsq (norm_nonneg (c γ))
          linarith
      _ = (∑ γ ∈ s, ‖c γ‖ * B γ) * Real.sqrt (∑ y : Y, v y ^ 2) := (Finset.sum_mul _ _ _).symm
  have hsq_all := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq_all
  exact hsq_all

private theorem avg_rpow_quarter_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) / (s.card : ℝ) ≤
      ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ ((1 : ℝ) / 4) := by
  have hm_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have h1 : (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, (a i) ^ ((1 : ℝ) / 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => (a i) ^ ((1 : ℝ) / 4))
    have hlhs : (∑ i ∈ s, (1 : ℝ) * (a i) ^ ((1 : ℝ) / 4)) = ∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4) := by simp
    have h1s : (∑ _i ∈ s, (1 : ℝ) ^ 2) = (s.card : ℝ) := by simp
    have hsq : ∀ i ∈ s, ((a i) ^ ((1 : ℝ) / 4)) ^ 2 = (a i) ^ ((1 : ℝ) / 2) := fun i hi => by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (ha i hi)]; congr 1; norm_num
    rw [hlhs, h1s, Finset.sum_congr rfl hsq] at hcs; exact hcs
  have h2 : (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => (a i) ^ ((1 : ℝ) / 2))
    have hlhs : (∑ i ∈ s, (1 : ℝ) * (a i) ^ ((1 : ℝ) / 2)) = ∑ i ∈ s, (a i) ^ ((1 : ℝ) / 2) := by simp
    have h1s : (∑ _i ∈ s, (1 : ℝ) ^ 2) = (s.card : ℝ) := by simp
    have hsq : ∀ i ∈ s, ((a i) ^ ((1 : ℝ) / 2)) ^ 2 = a i := fun i hi => by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (ha i hi)]; norm_num
    rw [hlhs, h1s, Finset.sum_congr rfl hsq] at hcs; exact hcs
  have h4 : ((∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) / (s.card : ℝ)) ^ 4 ≤
      (∑ i ∈ s, a i) / (s.card : ℝ) := by
    have hsq1 : (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) ^ 4 ≤
        (s.card : ℝ) ^ 2 * (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 2)) ^ 2 := by
      have h1sq := pow_le_pow_left₀ (sq_nonneg _) h1 2
      have h4eq : ((∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 =
          (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) ^ 4 := by ring
      rw [h4eq, mul_pow] at h1sq; exact h1sq
    have hmul2 : (s.card : ℝ) ^ 2 * (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 2)) ^ 2 ≤
        (s.card : ℝ) ^ 3 * ∑ i ∈ s, a i := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (s.card : ℝ)); linarith
    rw [div_pow, div_le_div_iff₀ (by positivity) hm_pos]
    have htot := hsq1.trans hmul2; nlinarith
  have hlhs_nn : 0 ≤ (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) / (s.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) _) hm_pos.le
  have hrpow := Real.rpow_le_rpow (pow_nonneg hlhs_nn 4) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hlhs_nn] at hrpow
  norm_num at hrpow; exact hrpow

private theorem markov_half_card_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) {M : ℝ} (hM : 0 ≤ M)
    (havg : ∑ x ∈ s, f x ≤ M * (s.card : ℝ)) :
    s.card / 2 ≤ (s.filter fun x => f x ≤ 2 * M).card := by
  classical
  set good := s.filter fun x => f x ≤ 2 * M
  set bad := s.filter fun x => ¬ f x ≤ 2 * M
  have hpart : good.card + bad.card = s.card := Finset.card_filter_add_card_filter_not _
  by_cases hM0 : M = 0
  · subst hM0
    have hbad0 : bad.card = 0 := by
      by_contra hne
      rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨x₀, hx₀⟩
      have hx₀_s : x₀ ∈ s := (Finset.mem_filter.mp hx₀).1
      have hx₀_gt : 0 < f x₀ := by linarith [(Finset.mem_filter.mp hx₀).2]
      have hle : f x₀ ≤ ∑ x ∈ s, f x := Finset.single_le_sum hf hx₀_s
      linarith
    omega
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    by_contra hlt
    have hbad_gt : s.card < 2 * bad.card := by omega
    have hbad_pos : 0 < bad.card := by omega
    have hsum_bad : (2 * M) * (bad.card : ℝ) < ∑ x ∈ bad, f x := by
      have hlt_each : ∀ x ∈ bad, 2 * M < f x := fun x hx =>
        lt_of_not_ge (Finset.mem_filter.mp hx).2
      have hstrict := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hbad_pos) hlt_each
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hstrict
    have hbad_le : ∑ x ∈ bad, f x ≤ ∑ x ∈ s, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x hx _ => hf x hx)
    have hcard_R : (s.card : ℝ) < 2 * (bad.card : ℝ) := by exact_mod_cast hbad_gt
    nlinarith

/-- Predicate characterizing valid even-`y` bit-split coordinates `(u, v)`. -/
def swValidPred {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (Track2.swAffCurve p a b).Point) (a_bits b_bits hi : ℕ)
    (q : Fin (2 ^ a_bits) × Fin (2 ^ b_bits)) : Prop :=
  q.1.val + 2 ^ a_bits * q.2.val + 2 ^ (a_bits + b_bits) * hi < p ∧
  ∃ k ∈ Finset.Icc 1 (n - 1), (swPtY G k).val % 2 = 0 ∧
    swPtX G k = ((q.1.val + 2 ^ a_bits * q.2.val + 2 ^ (a_bits + b_bits) * hi : ℕ) : ZMod p)

open Classical in
/-- Valid even-`y` bit-split coordinate set `V ⊆ Fin (2^a_bits) × Fin (2^b_bits)`. -/
noncomputable def swValidSet {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (Track2.swAffCurve p a b).Point) (a_bits b_bits hi : ℕ) :
    Finset (Fin (2 ^ a_bits) × Fin (2 ^ b_bits)) :=
  Finset.univ.filter (swValidPred (n := n) G a_bits b_bits hi)

open Classical in
private theorem mem_swValidSet {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (Track2.swAffCurve p a b).Point} {a_bits b_bits hi : ℕ}
    {q : Fin (2 ^ a_bits) × Fin (2 ^ b_bits)} :
    q ∈ swValidSet (n := n) G a_bits b_bits hi ↔
      q.1.val + 2 ^ a_bits * q.2.val + 2 ^ (a_bits + b_bits) * hi < p ∧
      ∃ k ∈ Finset.Icc 1 (n - 1), (swPtY G k).val % 2 = 0 ∧
        swPtX G k = ((q.1.val + 2 ^ a_bits * q.2.val + 2 ^ (a_bits + b_bits) * hi : ℕ) : ZMod p) := by
  unfold swValidSet; rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

open Classical in
/-- Unique even-`y` discrete logarithm `k ∈ ZMod n` of an `x`-coordinate (`0` if invalid). -/
noncomputable def swEvenYDlog {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (Track2.swAffCurve p a b).Point) (xNat : ℕ) : ZMod n :=
  if h : xNat < p ∧ ∃ k ∈ Finset.Icc 1 (n - 1), (swPtY G k).val % 2 = 0 ∧
      swPtX G k = (xNat : ZMod p)
  then ((Classical.choose h.2 : ℕ) : ZMod n)
  else 0

private theorem swEvenYDlog_spec {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (Track2.swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {xNat : ℕ} (hx_lt : xNat < p)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hev : (swPtY G k).val % 2 = 0)
    (hx : swPtX G k = (xNat : ZMod p)) :
    swEvenYDlog (n := n) G xNat = (k : ZMod n) := by
  have hex : xNat < p ∧ ∃ k' ∈ Finset.Icc 1 (n - 1), (swPtY G k').val % 2 = 0 ∧
      swPtX G k' = (xNat : ZMod p) :=
    ⟨hx_lt, k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hev, hx⟩
  simp only [swEvenYDlog, dite_eq_left hex]
  have hch := Classical.choose_spec hex.2
  have hinj := (sw_evenY_card_and_inj hp5 hn_prime hn3 hord).1
  have hmem1 : Classical.choose hex.2 ∈
      (Finset.Icc 1 (n - 1)).filter fun m => (swPtY G m).val % 2 = 0 :=
    Finset.mem_filter.mpr ⟨hch.1, hch.2.1⟩
  have hmem2 : k ∈ (Finset.Icc 1 (n - 1)).filter fun m => (swPtY G m).val % 2 = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hev⟩
  rw [hinj hmem1 hmem2 (hch.2.2.trans hx.symm)]

/-- Target Boolean function `lsb_{G_α}(xNat)` at rotated generator `G_α = α⁻¹ • G`. -/
noncomputable def swLsbAtGen {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (Track2.swAffCurve p a b).Point) (α : ZMod n) (xNat : ℕ) : Bool :=
  decide ((α * swEvenYDlog (n := n) G xNat).val % 2 = 1)

/-- Valid-only `±1/0` LSB sign matrix `M_V(α)` at rotated generator `G_α = α⁻¹ • G`. -/
noncomputable def swValidLsbMatrix {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (Track2.swAffCurve p a b).Point) (a_bits b_bits hi : ℕ) (α : ZMod n) :
    Matrix (Fin (2 ^ a_bits)) (Fin (2 ^ b_bits)) ℝ :=
  partialSignMatrix (swValidSet (n := n) G a_bits b_bits hi)
    (fun u v => swLsbAtGen (n := n) G α (u.val + 2 ^ a_bits * v.val + 2 ^ (a_bits + b_bits) * hi))

private theorem swValidSet_full_card {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (Track2.swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {a_bits b_bits : ℕ} (hp_le : p ≤ 2 ^ (a_bits + b_bits)) :
    (swValidSet (n := n) G a_bits b_bits 0).card = (n - 1) / 2 := by
  classical
  set E := (Finset.Icc 1 (n - 1)).filter fun k => (swPtY G k).val % 2 = 0
  obtain ⟨hinj, hEcard⟩ := sw_evenY_card_and_inj hp5 hn_prime hn3 hord
  rw [← hEcard]
  have hpow : 2 ^ (a_bits + b_bits) = 2 ^ a_bits * 2 ^ b_bits := pow_add 2 a_bits b_bits
  have h2a_pos : 0 < 2 ^ a_bits := Nat.two_pow_pos a_bits
  refine Finset.card_bij (fun q hq => Classical.choose (mem_swValidSet.mp hq).2) ?_ ?_ ?_
  · intro q hq
    have hch := Classical.choose_spec (mem_swValidSet.mp hq).2
    exact Finset.mem_filter.mpr ⟨hch.1, hch.2.1⟩
  · intro q₁ hq₁ q₂ hq₂ hkeq
    have hf₁ := mem_swValidSet.mp hq₁
    have hf₂ := mem_swValidSet.mp hq₂
    have hc₁ := Classical.choose_spec hf₁.2
    have hc₂ := Classical.choose_spec hf₂.2
    rw [hkeq] at hc₁
    have hmod_eq : ((q₁.1.val + 2 ^ a_bits * q₁.2.val : ℕ) : ZMod p) =
        ((q₂.1.val + 2 ^ a_bits * q₂.2.val : ℕ) : ZMod p) := by
      have h1 := hc₁.2.2; have h2 := hc₂.2.2
      simp only [mul_zero, add_zero] at h1 h2; exact h1.symm.trans h2
    have hlt₁ : q₁.1.val + 2 ^ a_bits * q₁.2.val < p := by simpa using hf₁.1
    have hlt₂ : q₂.1.val + 2 ^ a_bits * q₂.2.val < p := by simpa using hf₂.1
    have hnat_eq : q₁.1.val + 2 ^ a_bits * q₁.2.val = q₂.1.val + 2 ^ a_bits * q₂.2.val := by
      have hv := congrArg ZMod.val hmod_eq
      rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
    have hu_eq : q₁.1.val = q₂.1.val := by
      have h1 := congrArg (· % 2 ^ a_bits) hnat_eq
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt q₁.1.isLt, Nat.mod_eq_of_lt q₂.1.isLt] at h1
    have hv_eq : q₁.2.val = q₂.2.val :=
      Nat.eq_of_mul_eq_mul_left h2a_pos (by omega)
    exact Prod.ext (Fin.ext hu_eq) (Fin.ext hv_eq)
  · intro k hk
    have hkf := Finset.mem_filter.mp hk
    set x := (swPtX G k).val
    have hx_lt_p : x < p := ZMod.val_lt _
    have hx_lt_pow : x < 2 ^ a_bits * 2 ^ b_bits := lt_of_lt_of_le hx_lt_p (hpow ▸ hp_le)
    let u : Fin (2 ^ a_bits) := ⟨x % 2 ^ a_bits, Nat.mod_lt x h2a_pos⟩
    let v : Fin (2 ^ b_bits) := ⟨x / 2 ^ a_bits, Nat.div_lt_of_lt_mul (by linarith)⟩
    have huv : u.val + 2 ^ a_bits * v.val = x := Nat.mod_add_div x (2 ^ a_bits)
    have hq_mem : (u, v) ∈ swValidSet (n := n) G a_bits b_bits 0 := by
      rw [mem_swValidSet]
      refine ⟨by simpa [huv] using hx_lt_p, k, hkf.1, hkf.2, ?_⟩
      simp only [mul_zero, add_zero, huv, x, ZMod.natCast_zmod_val]
    refine ⟨(u, v), hq_mem, ?_⟩
    have hch := Classical.choose_spec (mem_swValidSet.mp hq_mem).2
    have hmem_ch : Classical.choose (mem_swValidSet.mp hq_mem).2 ∈ E :=
      Finset.mem_filter.mpr ⟨hch.1, hch.2.1⟩
    apply hinj hmem_ch hk
    simpa [huv, x, ZMod.natCast_zmod_val] using hch.2.2

open Classical in
private theorem generator_avg_lsb_opNorm_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (Track2.swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    (a_bits b_bits hi : ℕ) (D_col : ℝ) (hD_nn : 0 ≤ D_col)
    (hcol : ∀ v : Fin (2 ^ b_bits),
      (((swValidSet (n := n) G a_bits b_bits hi).filter fun q => q.2 = v).card : ℝ) ≤ D_col) :
    let V := swValidSet (n := n) G a_bits b_bits hi
    let B_avg : ℝ :=
      ((2 / Real.pi) * Real.log (n : ℝ) + 1) *
        (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (V.card : ℝ) *
          (D_col + 4 * ((2 ^ b_bits - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4)
    (n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod n)).filter fun α =>
      HasOpNormLe (swValidLsbMatrix (n := n) G a_bits b_bits hi α) (2 * B_avg)).card := by
  extract_lets V B_avg
  have hn_prime : Nat.Prime n := Fact.out
  have hn_odd : Odd n := by
    rcases hn_prime.eq_two_or_odd with h2 | ho
    · omega
    · exact Nat.odd_iff.mpr ho
  let X := 2 ^ a_bits
  let Y := 2 ^ b_bits
  let xNat : Fin X → Fin Y → ℕ := fun u v => u.val + X * v.val + 2 ^ (a_bits + b_bits) * hi
  let kMap : Fin X → Fin Y → ZMod n := fun u v => swEvenYDlog (n := n) G (xNat u v)
  let cHat : ZMod n → ℂ := fun γ =>
    FixedGenWeilTransferFloor.zmodNormFourier (fun t : ZMod n => (Track22.oddParitySign n t : ℂ)) γ
  let E : ZMod n → Matrix (Fin X) (Fin Y) ℂ := fun β =>
    Matrix.of fun u v => if (u, v) ∈ V then (ZMod.stdAddChar (β * kMap u v) : ℂ) else 0
  let B_op : ZMod n → ℝ := fun α =>
    ∑ γ ∈ Finset.univ.erase (0 : ZMod n),
      ‖cHat γ‖ * (schatten4Sum (E (α * (-γ)))) ^ ((1 : ℝ) / 4)
  have hc0 : cHat 0 = 0 := by
    unfold cHat FixedGenWeilTransferFloor.zmodNormFourier FixedGenWeilTransferFloor.zmodFourier
    rw [Track22.oddParitySign_dft_exact hn_odd (by omega)]
    simp
  have hOp_each : ∀ α ∈ Finset.univ.erase (0 : ZMod n),
      HasOpNormLe (swValidLsbMatrix (n := n) G a_bits b_bits hi α) (B_op α) := by
    intro α hα
    have hα_ne : α ≠ 0 := (Finset.mem_erase.mp hα).1
    refine hasOpNormLe_of_complex_linear_comb (Finset.univ.erase (0 : ZMod n))
      (swValidLsbMatrix (n := n) G a_bits b_bits hi α)
      cHat (fun γ => E (α * (-γ))) (fun γ => (schatten4Sum (E (α * (-γ)))) ^ ((1 : ℝ) / 4))
      ?_ (fun γ _ => hasComplexOpNormLe_of_schatten4 (E (α * (-γ))))
    intro u v
    unfold swValidLsbMatrix partialSignMatrix
    simp only [Matrix.of_apply]
    by_cases huv : (u, v) ∈ V
    · have huv' : (u, v) ∈ swValidSet (n := n) G a_bits b_bits hi := huv
      simp only [huv, huv', ↓reduceIte, E, Matrix.of_apply]
      have hmem := mem_swValidSet.mp huv
      obtain ⟨k, hk_icc, hev, hxk⟩ := hmem.2
      have hki := Finset.mem_Icc.mp hk_icc
      have hk_eq : kMap u v = (k : ZMod n) :=
        swEvenYDlog_spec hp5 hn_prime hn3 hord hmem.1 hki.1 (by omega) hev hxk
      have hk_ne : kMap u v ≠ 0 := by
        rw [hk_eq]
        intro h0
        have hdvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp h0
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hαk_ne : α * kMap u v ≠ 0 := mul_ne_zero hα_ne hk_ne
      have hphi_eq : (boolSign (swLsbAtGen (n := n) G α (xNat u v)) : ℝ) =
          Track22.oddParitySign n (α * kMap u v) := by
        unfold Track22.oddParitySign swLsbAtGen
        rw [ite_eq_right hαk_ne]
        change (boolSign (decide ((α * kMap u v).val % 2 = 1)) : ℝ) = (-1 : ℝ) ^ (α * kMap u v).val
        rcases Nat.mod_two_eq_zero_or_one (α * kMap u v).val with h0 | h1
        · rw [h0]; simp [boolSign, Even.neg_one_pow (Nat.even_iff.mpr h0)]
        · rw [h1]; simp [boolSign, Odd.neg_one_pow (Nat.odd_iff.mpr h1)]
      rw [hphi_eq]
      have hinv := FixedGenWeilTransferFloor.zmod_fourier_inversion
        (fun t : ZMod n => (Track22.oddParitySign n t : ℂ)) (α * kMap u v)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))] at hinv
      have h0term : cHat 0 * (ZMod.stdAddChar (-0 * (α * kMap u v)) : ℂ) = 0 := by
        rw [hc0, zero_mul]
      change _ = _ at hinv
      rw [hinv]
      have h0' : FixedGenWeilTransferFloor.zmodNormFourier
          (fun t : ZMod n => (Track22.oddParitySign n t : ℂ)) 0 *
          (ZMod.stdAddChar (-(0 : ZMod n) * (α * kMap u v)) : ℂ) = 0 := h0term
      rw [h0', zero_add]
      refine Finset.sum_congr rfl fun γ _ => ?_
      congr 2; ring
    · simp only [huv, ↓reduceIte, E, Matrix.of_apply, mul_zero, Finset.sum_const_zero]
      dsimp only [V] at huv
      simp only [huv, ↓reduceIte, Complex.ofReal_zero]
  set S_nz : Finset (ZMod n) := Finset.univ.erase (0 : ZMod n)
  have hSnz_card : S_nz.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hS4_sum_le : ∑ β ∈ S_nz, schatten4Sum (E β) ≤
      (n : ℝ) * ((V.card : ℝ) * (D_col + 4 * ((Y - 1 : ℕ) : ℝ))) := by
    have hle_all : ∑ β ∈ S_nz, schatten4Sum (E β) ≤ ∑ β : ZMod n, schatten4Sum (E β) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun β _ _ => schatten4Sum_nonneg (E β))
    refine hle_all.trans ?_
    have hexpand : (∑ β : ZMod n, schatten4Sum (E β) : ℝ) =
        (n : ℝ) * (((Finset.univ : Finset ((Fin X × Fin Y) × (Fin X × Fin Y))).filter fun q =>
          (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V ∧
          kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 + kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2 = 0).card : ℝ) := by
      have hC : (↑(∑ β : ZMod n, schatten4Sum (E β)) : ℂ) =
          (n : ℂ) * (((Finset.univ : Finset ((Fin X × Fin Y) × (Fin X × Fin Y))).filter fun q =>
            (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V ∧
            kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 + kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2 = 0).card : ℂ) := by
        rw [Complex.ofReal_sum]
        have hterm : ∀ β : ZMod n, (↑(schatten4Sum (E β)) : ℂ) =
            ∑ q : (Fin X × Fin Y) × (Fin X × Fin Y),
              if (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V
              then (ZMod.stdAddChar (β * (kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 +
                kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2)) : ℂ)
              else 0 := fun β => by
          unfold schatten4Sum
          rw [Complex.ofReal_sum]
          calc ∑ v₁ : Fin Y, (↑(∑ v₂ : Fin Y, ‖∑ u : Fin X, starRingEnd ℂ (E β u v₁) * E β u v₂‖ ^ 2) : ℂ)
              = ∑ v₁ : Fin Y, ∑ v₂ : Fin Y,
                  (∑ u₁ : Fin X, starRingEnd ℂ (E β u₁ v₁) * E β u₁ v₂) *
                  starRingEnd ℂ (∑ u₂ : Fin X, starRingEnd ℂ (E β u₂ v₁) * E β u₂ v₂) := by
                    refine Finset.sum_congr rfl fun v₁ _ => ?_
                    rw [Complex.ofReal_sum]
                    refine Finset.sum_congr rfl fun v₂ _ => by
                      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            _ = ∑ v₁ : Fin Y, ∑ v₂ : Fin Y, ∑ u₁ : Fin X, ∑ u₂ : Fin X,
                  if (u₁, v₁) ∈ V ∧ (u₁, v₂) ∈ V ∧ (u₂, v₁) ∈ V ∧ (u₂, v₂) ∈ V
                  then (ZMod.stdAddChar (β * (kMap u₁ v₂ - kMap u₁ v₁ +
                    kMap u₂ v₁ - kMap u₂ v₂)) : ℂ)
                  else 0 := by
                    refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
                    rw [map_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun u₁ _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun u₂ _ => ?_
                    simp only [E, Matrix.of_apply, map_mul, starRingEnd_self_apply]
                    by_cases h1 : (u₁, v₁) ∈ V <;> by_cases h2 : (u₁, v₂) ∈ V <;>
                      by_cases h3 : (u₂, v₁) ∈ V <;> by_cases h4 : (u₂, v₂) ∈ V
                    · simp only [h1, h2, h3, h4, ↓reduceIte, and_self]
                      have hconj : ∀ z : ZMod n, starRingEnd ℂ (ZMod.stdAddChar z : ℂ) =
                          (ZMod.stdAddChar (-z) : ℂ) := fun z => by
                        rw [← AddChar.inv_apply_eq_conj, AddChar.map_neg_eq_inv]
                      rw [hconj, hconj]
                      calc (ZMod.stdAddChar (-(β * kMap u₁ v₁)) : ℂ) * (ZMod.stdAddChar (β * kMap u₁ v₂) : ℂ) *
                            ((ZMod.stdAddChar (β * kMap u₂ v₁) : ℂ) * (ZMod.stdAddChar (-(β * kMap u₂ v₂)) : ℂ))
                          = (ZMod.stdAddChar (-(β * kMap u₁ v₁) + β * kMap u₁ v₂ +
                              (β * kMap u₂ v₁ + -(β * kMap u₂ v₂))) : ℂ) := by
                            simp only [AddChar.map_add_eq_mul]
                        _ = (ZMod.stdAddChar (β * (kMap u₁ v₂ - kMap u₁ v₁ +
                              kMap u₂ v₁ - kMap u₂ v₂)) : ℂ) := by congr 1; ring
                    all_goals simp [h1, h2, h3, h4]
            _ = _ := by
                  have hlhs : (∑ v₁ : Fin Y, ∑ v₂ : Fin Y, ∑ u₁ : Fin X, ∑ u₂ : Fin X,
                      if (u₁, v₁) ∈ V ∧ (u₁, v₂) ∈ V ∧ (u₂, v₁) ∈ V ∧ (u₂, v₂) ∈ V
                      then (ZMod.stdAddChar (β * (kMap u₁ v₂ - kMap u₁ v₁ +
                        kMap u₂ v₁ - kMap u₂ v₂)) : ℂ) else 0) =
                      ∑ p : (Fin Y × Fin Y) × (Fin X × Fin X),
                        if (p.2.1, p.1.1) ∈ V ∧ (p.2.1, p.1.2) ∈ V ∧ (p.2.2, p.1.1) ∈ V ∧ (p.2.2, p.1.2) ∈ V
                        then (ZMod.stdAddChar (β * (kMap p.2.1 p.1.2 - kMap p.2.1 p.1.1 +
                          kMap p.2.2 p.1.1 - kMap p.2.2 p.1.2)) : ℂ) else 0 := by
                    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
                  rw [hlhs]
                  let e4 : (Fin Y × Fin Y) × (Fin X × Fin X) ≃ (Fin X × Fin Y) × (Fin X × Fin Y) :=
                    { toFun := fun p => ((p.2.1, p.1.1), (p.2.2, p.1.2))
                      invFun := fun q => ((q.1.2, q.2.2), (q.1.1, q.2.1))
                      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
                      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
                  exact Fintype.sum_equiv e4 _ _ fun _ => rfl
        simp_rw [hterm]
        rw [Finset.sum_comm]
        have hinner : ∀ q : (Fin X × Fin Y) × (Fin X × Fin Y),
            (∑ β : ZMod n,
              if (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V
              then (ZMod.stdAddChar (β * (kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 +
                kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2)) : ℂ)
              else 0) =
            if (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V ∧
              kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 + kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2 = 0
            then (n : ℂ) else 0 := fun q => by
          by_cases hV : (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V
          · simp only [hV, ↓reduceIte, true_and]
            exact sum_stdAddChar_mul_right _
          · have hV' : ¬ ((q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V ∧
              kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 + kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2 = 0) :=
              fun h => hV ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
            rw [ite_eq_right hV']; simp only [hV, ↓reduceIte, Finset.sum_const_zero]
        simp_rw [hinner]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hre := congrArg Complex.re hC
      simpa using hre
    rw [hexpand]
    set Q := (Finset.univ : Finset ((Fin X × Fin Y) × (Fin X × Fin Y))).filter fun q =>
      (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V ∧
      kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 + kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2 = 0
    have hQ_le : (Q.card : ℝ) ≤ (V.card : ℝ) * (D_col + 4 * ((Y - 1 : ℕ) : ℝ)) := by
      have hfiber : Q.card =
          ∑ p₁ ∈ V, ∑ v₂ : Fin Y,
            (Finset.univ.filter fun u₂ : Fin X =>
              (p₁.1, v₂) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, v₂) ∈ V ∧
              kMap p₁.1 v₂ - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ v₂ = 0).card := by
        have hbi : Q = V.biUnion fun p₁ => Finset.univ.biUnion fun v₂ : Fin Y =>
            (Finset.univ.filter fun u₂ : Fin X =>
              (p₁.1, v₂) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, v₂) ∈ V ∧
              kMap p₁.1 v₂ - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ v₂ = 0).map
              ⟨fun u₂ => (p₁, (u₂, v₂)), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1⟩ := by
          ext ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_map]
          constructor
          · rintro ⟨h1, h2, h3, h4, h5⟩
            exact ⟨(u₁, v₁), h1, v₂, u₂, ⟨h2, h3, h4, h5⟩, rfl⟩
          · rintro ⟨p₁, hp₁, v₂', u₂', ⟨h2, h3, h4, h5⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, h2'⟩
            rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
            exact ⟨hp₁, h2, h3, h4, h5⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun v₂ _ => Finset.card_map _
          · intro v₂ _ v₂' _ hne
            simp only [Function.onFun]; rw [Finset.disjoint_left]
            intro q h1 h2; simp only [Finset.mem_map] at h1 h2
            rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
        · intro p₁ _ p₁' _ hne
          simp only [Function.onFun]; rw [Finset.disjoint_left]
          intro q h1 h2; simp only [Finset.mem_biUnion, Finset.mem_map] at h1 h2
          rcases h1 with ⟨_, _, _, _, rfl⟩; rcases h2 with ⟨_, _, _, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      rw [hfiber, Nat.cast_sum]
      calc ∑ p₁ ∈ V, ((∑ v₂ : Fin Y,
              (Finset.univ.filter fun u₂ : Fin X =>
                (p₁.1, v₂) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, v₂) ∈ V ∧
                kMap p₁.1 v₂ - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ v₂ = 0).card : ℕ) : ℝ)
          ≤ ∑ _p₁ ∈ V, (D_col + 4 * ((Y - 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun p₁ hp₁ => ?_
            rw [Nat.cast_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₁.2)]
            have hdiag : ((Finset.univ.filter fun u₂ : Fin X =>
                (p₁.1, p₁.2) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, p₁.2) ∈ V ∧
                kMap p₁.1 p₁.2 - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ p₁.2 = 0).card : ℝ) ≤ D_col := by
              have hsub : (Finset.univ.filter fun u₂ : Fin X =>
                  (p₁.1, p₁.2) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, p₁.2) ∈ V ∧
                  kMap p₁.1 p₁.2 - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ p₁.2 = 0).card ≤
                  (V.filter fun q => q.2 = p₁.2).card := by
                refine Finset.card_le_card_of_injOn (fun u₂ => (u₂, p₁.2)) ?_ ?_
                · intro u₂ hu₂
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₂ ⊢
                  exact ⟨hu₂.2.1, trivial⟩
                · intro u₂ _ u₂' _ h; exact (Prod.mk.inj h).1
              exact (Nat.cast_le.mpr hsub).trans (hcol p₁.2)
            have hoff : ∑ v₂ ∈ Finset.univ.erase p₁.2,
                ((Finset.univ.filter fun u₂ : Fin X =>
                  (p₁.1, v₂) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, v₂) ∈ V ∧
                  kMap p₁.1 v₂ - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ v₂ = 0).card : ℝ) ≤
                4 * ((Y - 1 : ℕ) : ℝ) := by
              have hcard_er : (Finset.univ.erase p₁.2).card = Y - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              calc _ ≤ ∑ _v₂ ∈ Finset.univ.erase p₁.2, (4 : ℝ) := by
                    refine Finset.sum_le_sum fun v₂ hv₂ => ?_
                    have hv_ne : v₂ ≠ p₁.2 := (Finset.mem_erase.mp hv₂).1
                    by_cases hp1v2 : (p₁.1, v₂) ∈ V
                    · have hmem1 := mem_swValidSet.mp hp₁
                      have hmem2 := mem_swValidSet.mp hp1v2
                      obtain ⟨k1, hk1_icc, hev1, hxk1⟩ := hmem1.2
                      obtain ⟨k2, hk2_icc, hev2, hxk2⟩ := hmem2.2
                      have hk1i := Finset.mem_Icc.mp hk1_icc
                      have hk2i := Finset.mem_Icc.mp hk2_icc
                      have hkm1 : kMap p₁.1 p₁.2 = (k1 : ZMod n) :=
                        swEvenYDlog_spec hp5 hn_prime hn3 hord hmem1.1 hk1i.1 (by omega) hev1 hxk1
                      have hkm2 : kMap p₁.1 v₂ = (k2 : ZMod n) :=
                        swEvenYDlog_spec hp5 hn_prime hn3 hord hmem2.1 hk2i.1 (by omega) hev2 hxk2
                      set ΔZ : ZMod n := kMap p₁.1 v₂ - kMap p₁.1 p₁.2
                      have hΔZ_ne : ΔZ ≠ 0 := by
                        intro h0
                        have hkeq : (k2 : ZMod n) = (k1 : ZMod n) := by
                          dsimp only [ΔZ] at h0; rw [hkm1, hkm2] at h0; exact sub_eq_zero.mp h0
                        have hk21 : k2 = k1 := by
                          have hv := congrArg ZMod.val hkeq
                          rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
                        have hxeq : ((xNat p₁.1 v₂ : ℕ) : ZMod p) = ((xNat p₁.1 p₁.2 : ℕ) : ZMod p) := by
                          rw [← hxk2, ← hxk1, hk21]
                        have hnat : xNat p₁.1 v₂ = xNat p₁.1 p₁.2 := by
                          have hv := congrArg ZMod.val hxeq
                          rwa [ZMod.val_natCast_of_lt hmem2.1, ZMod.val_natCast_of_lt hmem1.1] at hv
                        have hv_val : v₂.val = p₁.2.val := by
                          dsimp only [xNat, X] at hnat
                          have : 2 ^ a_bits * v₂.val = 2 ^ a_bits * p₁.2.val := by omega
                          exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a_bits) this
                        exact hv_ne (Fin.ext hv_val)
                      set Δ : ℕ := ΔZ.val
                      have hΔ1 : 1 ≤ Δ := Nat.pos_of_ne_zero fun h0 =>
                        hΔZ_ne (by rw [← ZMod.natCast_zmod_val ΔZ, show ΔZ.val = 0 from h0]; simp)
                      have hΔn : Δ < n := ZMod.val_lt ΔZ
                      set c : ZMod p := ((xNat p₁.1 v₂ : ℕ) : ZMod p) - ((xNat p₁.1 p₁.2 : ℕ) : ZMod p)
                      have hc_ne : c ≠ 0 := by
                        intro h0
                        have hxeq : ((xNat p₁.1 v₂ : ℕ) : ZMod p) = ((xNat p₁.1 p₁.2 : ℕ) : ZMod p) :=
                          sub_eq_zero.mp h0
                        have hnat : xNat p₁.1 v₂ = xNat p₁.1 p₁.2 := by
                          have hv := congrArg ZMod.val hxeq
                          rwa [ZMod.val_natCast_of_lt hmem2.1, ZMod.val_natCast_of_lt hmem1.1] at hv
                        have hv_val : v₂.val = p₁.2.val := by
                          dsimp only [xNat, X] at hnat
                          have : 2 ^ a_bits * v₂.val = 2 ^ a_bits * p₁.2.val := by omega
                          exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a_bits) this
                        exact hv_ne (Fin.ext hv_val)
                      have hc_eq : ∀ u₂ : Fin X,
                          ((xNat u₂ v₂ : ℕ) : ZMod p) = ((xNat u₂ p₁.2 : ℕ) : ZMod p) + c := fun u₂ => by
                        dsimp only [c, xNat]; push_cast; ring
                      have hbez := weierstrass_x_shift_collision_le_four hp5 hn_prime hn3 hord hc_ne hΔ1 hΔn
                      have hcard_u : (Finset.univ.filter fun u₂ : Fin X =>
                          (p₁.1, v₂) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, v₂) ∈ V ∧
                          kMap p₁.1 v₂ - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ v₂ = 0).card ≤
                          ((Finset.Icc 1 (n - 1)).filter fun k =>
                            (k + Δ) % n ≠ 0 ∧ swPtX G ((k + Δ) % n) = swPtX G k + c).card := by
                        refine Finset.card_le_card_of_injOn (fun u₂ => (kMap u₂ p₁.2).val) ?_ ?_
                        · intro u₂ hu₂
                          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₂
                          rcases hu₂ with ⟨_, hu₂1, hu₂2, hkeq⟩
                          have hm1 := mem_swValidSet.mp hu₂1
                          have hm2 := mem_swValidSet.mp hu₂2
                          obtain ⟨j1, hj1_icc, hevj1, hxj1⟩ := hm1.2
                          obtain ⟨j2, hj2_icc, hevj2, hxj2⟩ := hm2.2
                          have hj1i := Finset.mem_Icc.mp hj1_icc
                          have hj2i := Finset.mem_Icc.mp hj2_icc
                          have hjm1 : kMap u₂ p₁.2 = (j1 : ZMod n) :=
                            swEvenYDlog_spec hp5 hn_prime hn3 hord hm1.1 hj1i.1 (by omega) hevj1 hxj1
                          have hjm2 : kMap u₂ v₂ = (j2 : ZMod n) :=
                            swEvenYDlog_spec hp5 hn_prime hn3 hord hm2.1 hj2i.1 (by omega) hevj2 hxj2
                          have hj1_val : (kMap u₂ p₁.2).val = j1 := by
                            rw [hjm1, ZMod.val_natCast_of_lt (by omega)]
                          have hsum_z : (j2 : ZMod n) = (j1 : ZMod n) + (Δ : ZMod n) := by
                            have hΔcast : (Δ : ZMod n) = ΔZ := ZMod.natCast_zmod_val ΔZ
                            rw [hΔcast, ← hjm1, ← hjm2]; dsimp only [ΔZ]; linear_combination -hkeq
                          have hj2_eq : (j1 + Δ) % n = j2 := by
                            have hv := congrArg ZMod.val hsum_z
                            rw [ZMod.val_natCast_of_lt (by omega : j2 < n), ← Nat.cast_add, ZMod.val_natCast] at hv
                            exact hv.symm
                          dsimp only
                          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, hj1_val, hj2_eq]
                          refine ⟨hj1i, by omega, ?_⟩
                          rw [hxj2, hxj1, hc_eq u₂]
                        · intro u₂ ha u₂' hb hval_eq
                          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                          have hm1 := mem_swValidSet.mp ha.2.1
                          have hm2 := mem_swValidSet.mp hb.2.1
                          obtain ⟨j1, hj1_icc, hevj1, hxj1⟩ := hm1.2
                          obtain ⟨j2, hj2_icc, hevj2, hxj2⟩ := hm2.2
                          have hj1i := Finset.mem_Icc.mp hj1_icc
                          have hj2i := Finset.mem_Icc.mp hj2_icc
                          have hjm1 : kMap u₂ p₁.2 = (j1 : ZMod n) :=
                            swEvenYDlog_spec hp5 hn_prime hn3 hord hm1.1 hj1i.1 (by omega) hevj1 hxj1
                          have hjm2 : kMap u₂' p₁.2 = (j2 : ZMod n) :=
                            swEvenYDlog_spec hp5 hn_prime hn3 hord hm2.1 hj2i.1 (by omega) hevj2 hxj2
                          have hj_eq : j1 = j2 := by
                            dsimp only at hval_eq
                            rw [hjm1, hjm2, ZMod.val_natCast_of_lt (by omega : j1 < n),
                              ZMod.val_natCast_of_lt (by omega : j2 < n)] at hval_eq
                            exact hval_eq
                          have hxeq : ((xNat u₂ p₁.2 : ℕ) : ZMod p) = ((xNat u₂' p₁.2 : ℕ) : ZMod p) := by
                            rw [← hxj1, ← hxj2, hj_eq]
                          have hnat : xNat u₂ p₁.2 = xNat u₂' p₁.2 := by
                            have hv := congrArg ZMod.val hxeq
                            rwa [ZMod.val_natCast_of_lt hm1.1, ZMod.val_natCast_of_lt hm2.1] at hv
                          dsimp only [xNat] at hnat
                          exact Fin.ext (by omega)
                      exact_mod_cast hcard_u.trans hbez
                    · have hemp : (Finset.univ.filter fun u₂ : Fin X =>
                          (p₁.1, v₂) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, v₂) ∈ V ∧
                          kMap p₁.1 v₂ - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ v₂ = 0) = ∅ := by
                        ext u₂; simp [hp1v2]
                      rw [hemp, Finset.card_empty]; norm_num
                _ = 4 * ((Y - 1 : ℕ) : ℝ) := by
                      rw [Finset.sum_const, hcard_er, nsmul_eq_mul, mul_comm]
            linarith
        _ = (V.card : ℝ) * (D_col + 4 * ((Y - 1 : ℕ) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg n)
  have hSnz_ne : S_nz.Nonempty := Finset.card_pos.mp (by rw [hSnz_card]; omega)
  have hSnz_posR : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_avg_le : (∑ α ∈ S_nz, B_op α) / ((n - 1 : ℕ) : ℝ) ≤ B_avg := by
    have hbij_nz : ∀ (f : ZMod n → ℝ), ∀ γ ∈ S_nz,
        (∑ α ∈ S_nz, f (α * (-γ))) = ∑ β ∈ S_nz, f β := fun f γ hγ => by
      have hγ_ne : -γ ≠ 0 := neg_ne_zero.mpr (Finset.mem_erase.mp hγ).1
      refine Finset.sum_bij (fun α _ => α * (-γ)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro α hα
        exact Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.mem_erase.mp hα).1 hγ_ne, Finset.mem_univ _⟩
      · intro α₁ _ α₂ _ h; exact mul_right_cancel₀ hγ_ne h
      · intro β hβ
        exact ⟨β * (-γ)⁻¹, Finset.mem_erase.mpr
          ⟨mul_ne_zero (Finset.mem_erase.mp hβ).1 (inv_ne_zero hγ_ne), Finset.mem_univ _⟩,
          by rw [mul_assoc, inv_mul_cancel₀ hγ_ne, mul_one]⟩
    have hswap : ∑ α ∈ S_nz, B_op α =
        (∑ γ ∈ S_nz, ‖cHat γ‖) * ∑ β ∈ S_nz, (schatten4Sum (E β)) ^ ((1 : ℝ) / 4) := by
      have hBdef : ∀ α : ZMod n, B_op α = ∑ γ ∈ S_nz, ‖cHat γ‖ * (schatten4Sum (E (α * (-γ)))) ^ ((1 : ℝ) / 4) :=
        fun _ => rfl
      simp_rw [hBdef]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [← Finset.mul_sum]
      exact congrArg (‖cHat γ‖ * ·) (hbij_nz (fun β => (schatten4Sum (E β)) ^ ((1 : ℝ) / 4)) γ hγ)
    rw [hswap, mul_div_assoc]
    have hL1 : ∑ γ ∈ S_nz, ‖cHat γ‖ ≤ (2 / Real.pi) * Real.log (n : ℝ) + 1 := by
      have hsub : ∑ γ ∈ S_nz, ‖cHat γ‖ ≤ ∑ γ : ZMod n, ‖cHat γ‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => norm_nonneg _)
      exact hsub.trans (Track22.oddParitySign_fourier_L1_le hn_odd (by omega : 3 ≤ n))
    have hq := avg_rpow_quarter_le S_nz hSnz_ne (fun β => schatten4Sum (E β))
      (fun β _ => schatten4Sum_nonneg (E β))
    have hq' : (∑ β ∈ S_nz, (schatten4Sum (E β)) ^ ((1 : ℝ) / 4)) / ((n - 1 : ℕ) : ℝ) ≤
        ((∑ β ∈ S_nz, schatten4Sum (E β)) / ((n - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) := by
      simpa [hSnz_card] using hq
    have hq2 : ((∑ β ∈ S_nz, schatten4Sum (E β)) / ((n - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) ≤
        (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (V.card : ℝ) *
          (D_col + 4 * ((Y - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4) := by
      apply Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun β _ => schatten4Sum_nonneg (E β))
        hSnz_posR.le) _ (by norm_num)
      rw [div_le_iff₀ hSnz_posR]
      calc ∑ β ∈ S_nz, schatten4Sum (E β)
          ≤ (n : ℝ) * ((V.card : ℝ) * (D_col + 4 * ((Y - 1 : ℕ) : ℝ))) := hS4_sum_le
        _ = ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (V.card : ℝ) *
              (D_col + 4 * ((Y - 1 : ℕ) : ℝ)) * ((n - 1 : ℕ) : ℝ) := by
              field_simp [hSnz_posR.ne']
    have hq_nn : 0 ≤ (∑ β ∈ S_nz, (schatten4Sum (E β)) ^ ((1 : ℝ) / 4)) / ((n - 1 : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun β _ => Real.rpow_nonneg (schatten4Sum_nonneg (E β)) _)
        hSnz_posR.le
    have hL1_nn : 0 ≤ (2 / Real.pi) * Real.log (n : ℝ) + 1 := by
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      positivity
    exact mul_le_mul hL1 (hq'.trans hq2) hq_nn hL1_nn
  have hB_nn : 0 ≤ B_avg := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  have hmarkov := markov_half_card_le S_nz B_op
    (fun α _ => Finset.sum_nonneg fun γ _ =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (schatten4Sum_nonneg _) _))
    hB_nn (by rw [hSnz_card]; exact (div_le_iff₀ hSnz_posR).mp hB_avg_le)
  rw [hSnz_card] at hmarkov
  refine hmarkov.trans (Finset.card_le_card fun α hα => ?_)
  rw [Finset.mem_filter] at hα ⊢
  refine ⟨hα.1, ?_⟩
  have hop := hOp_each α hα.1
  refine ⟨by linarith, fun v => (hop.2 v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hop.1 hα.2 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ### 1.3 Upgrade A2 Theorems on Literal `NIST P-521` (`p521_G`) — Zero Hypotheses! -/

private theorem swValidSet_col_card_le_two_pow {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (Track2.swAffCurve p a b).Point) (a_bits b_bits hi : ℕ) (v : Fin (2 ^ b_bits)) :
    (((swValidSet (n := n) G a_bits b_bits hi).filter fun q => q.2 = v).card : ℝ) ≤
      ((2 ^ a_bits : ℕ) : ℝ) := by
  have hsub : ((swValidSet (n := n) G a_bits b_bits hi).filter fun q => q.2 = v).card ≤ 2 ^ a_bits := by
    calc _ ≤ (Finset.univ : Finset (Fin (2 ^ a_bits))).card := by
            refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
            intro q₁ h₁ q₂ h₂ heq
            have hv₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
            have hv₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
            exact Prod.ext heq (hv₁.trans hv₂.symm)
      _ = 2 ^ a_bits := Finset.card_fin _
  exact_mod_cast hsub

private theorem sw_lowBits_maj_and_thr_of_opNorm {p n bitw : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (Track2.swAffCurve p a b).Point) (a_bits b_bits : ℕ) (α : ZMod n) {B : ℝ}
    (hOp : HasOpNormLe (swValidLsbMatrix (n := n) G a_bits b_bits 0 α) B)
    (hlt : B * Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits)) <
      ((swValidSet (n := n) G a_bits b_bits 0).card : ℝ)) :
    (∀ {s : ℕ} (C : Depth2MajCircuit bitw s),
      (∀ q ∈ swValidSet (n := n) G a_bits b_bits 0,
        C.eval (splitLowBits a_bits b_bits bitw 0 q.1 q.2) =
          swLsbAtGen (n := n) G α (q.1.val + 2 ^ a_bits * q.2.val)) →
      ((swValidSet (n := n) G a_bits b_bits 0).card : ℝ) ≤
        (s : ℝ) * (stairConst (2 ^ b_bits) + 1) * B * Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits))) ∧
    (∀ {s : ℕ} (C : Depth2ThrCircuit bitw s),
      (∀ q ∈ swValidSet (n := n) G a_bits b_bits 0,
        C.eval (splitLowBits a_bits b_bits bitw 0 q.1 q.2) =
          swLsbAtGen (n := n) G α (q.1.val + 2 ^ a_bits * q.2.val)) →
      ((swValidSet (n := n) G a_bits b_bits 0).card : ℝ) ≤
        (murogaWeightBound s : ℝ) * (stairConst (2 ^ b_bits) + 1) * B *
          Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits))) := by
  have : Nonempty (Fin (2 ^ b_bits)) := ⟨⟨0, Nat.two_pow_pos b_bits⟩⟩
  have hcard_eq : (Fintype.card (Fin (2 ^ a_bits)) : ℝ) * (Fintype.card (Fin (2 ^ b_bits)) : ℝ) =
      (2 : ℝ) ^ (a_bits + b_bits : ℕ) := by
    rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have hlt' : B * Real.sqrt ((Fintype.card (Fin (2 ^ a_bits)) : ℝ) * (Fintype.card (Fin (2 ^ b_bits)) : ℝ)) <
      ((swValidSet (n := n) G a_bits b_bits 0).card : ℝ) := by rwa [hcard_eq]
  constructor
  · intro s C hC
    let M := depth2MajToSeparableLowBits a_bits b_bits 0 C
    have hM : ∀ q ∈ swValidSet (n := n) G a_bits b_bits 0,
        M.toThrOfLTF.eval q.1 q.2 = swLsbAtGen (n := n) G α (q.1.val + 2 ^ a_bits * q.2.val + 2 ^ (a_bits + b_bits) * 0) :=
      fun q hq => by
        rw [MajOfLTF.eval_toThrOfLTF, depth2MajToSeparableLowBits_eval]
        simpa only [mul_zero, add_zero] using hC q hq
    have h := partial_thrOfLTF_weightSum_lower_uncond _ M.toThrOfLTF _ hOp hM hlt'
    rwa [hcard_eq, Fintype.card_fin, MajOfLTF.weightSum_toThrOfLTF] at h
  · intro s C hC
    obtain ⟨wTop, θTop, hsum, hev⟩ := depth2Thr_to_intTop_muroga C
    let T := intTopThrToSeparableLowBits a_bits b_bits 0 C.bottom wTop θTop
    have hT : ∀ q ∈ swValidSet (n := n) G a_bits b_bits 0,
        T.eval q.1 q.2 = swLsbAtGen (n := n) G α (q.1.val + 2 ^ a_bits * q.2.val + 2 ^ (a_bits + b_bits) * 0) :=
      fun q hq => by
        rw [intTopThrToSeparableLowBits_eval, hev]
        simpa only [mul_zero, add_zero] using hC q hq
    have h := partial_thrOfLTF_weightSum_lower_uncond _ T _ hOp hT hlt'
    rw [hcard_eq, Fintype.card_fin] at h
    have hsumR : (T.weightSum : ℝ) ≤ (murogaWeightBound s : ℝ) := by exact_mod_cast hsum
    have hfac_nn : 0 ≤ (stairConst (2 ^ b_bits) + 1) * B * Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits)) :=
      mul_nonneg (mul_nonneg (by linarith [stairConst_nonneg_local (2 ^ b_bits)]) hOp.1) (Real.sqrt_nonneg _)
    calc ((swValidSet (n := n) G a_bits b_bits 0).card : ℝ)
        ≤ (T.weightSum : ℝ) * ((stairConst (2 ^ b_bits) + 1) * B * Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits))) := by
          linarith [show (T.weightSum : ℝ) * (stairConst (2 ^ b_bits) + 1) * B * Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits)) =
            (T.weightSum : ℝ) * ((stairConst (2 ^ b_bits) + 1) * B * Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits))) by ring]
      _ ≤ (murogaWeightBound s : ℝ) * ((stairConst (2 ^ b_bits) + 1) * B * Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits))) :=
          mul_le_mul_of_nonneg_right hsumR hfac_nn
      _ = (murogaWeightBound s : ℝ) * (stairConst (2 ^ b_bits) + 1) * B * Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits)) := by ring

private theorem p521_swValidSet_mem_iff_quadChar {a_bits b_bits : ℕ}
    (hXY : 2 ^ (a_bits + b_bits) ≤ p521_p) (q : Fin (2 ^ a_bits) × Fin (2 ^ b_bits)) :
    q ∈ swValidSet (n := p521_n) p521_G_sw a_bits b_bits 0 ↔
      quadraticChar (ZMod p521_p)
        ((FixedGenWeilTransferFloor.boxX p521_p a_bits b_bits q.1 q.2) ^ 3 +
          (-3 : ZMod p521_p) * (FixedGenWeilTransferFloor.boxX p521_p a_bits b_bits q.1 q.2) +
          (p521_b : ZMod p521_p)) = 1 := by
  have hp5 : 5 ≤ p521_p := by norm_num [p521_p]
  have hn3 : 3 < p521_n := by norm_num [p521_n]
  have hp_odd : p521_p % 2 = 1 := by norm_num [p521_p]
  have hlt : q.1.val + 2 ^ a_bits * q.2.val < p521_p := by
    have h1 : q.1.val + 2 ^ a_bits * q.2.val < 2 ^ (a_bits + b_bits) := by
      rw [pow_add]; have hu := q.1.isLt; have hv := q.2.isLt; have hp := Nat.two_pow_pos a_bits
      nlinarith
    exact h1.trans_le hXY
  have hbox_eq : FixedGenWeilTransferFloor.boxX p521_p a_bits b_bits q.1 q.2 =
      ((q.1.val + 2 ^ a_bits * q.2.val : ℕ) : ZMod p521_p) := by
    unfold FixedGenWeilTransferFloor.boxX; rw [mul_comm]
  rw [hbox_eq, mem_swValidSet]
  set x : ZMod p521_p := ((q.1.val + 2 ^ a_bits * q.2.val : ℕ) : ZMod p521_p)
  have hne : x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 := p521_cubic_ne_zero x
  constructor
  · rintro ⟨_, k, hk_icc, _, hxk⟩
    have hki := Finset.mem_Icc.mp hk_icc
    obtain ⟨_, _, heq, _⟩ := swPt_spec hp5 p521_n_prime hn3 (p521_addOrderOf_G : addOrderOf p521_G_sw = p521_n) hki.1 (by omega)
    simp only [mul_zero, add_zero] at hxk
    rw [hxk] at heq
    have hsq : IsSquare (x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p)) :=
      ⟨swPtY p521_G_sw k, by rw [← sq, heq]⟩
    rw [quadraticChar_apply, quadraticCharFun, ite_eq_right hne, ite_eq_left hsq]
  · intro hq1
    have hsq : IsSquare (x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p)) := by
      by_contra hnsq
      have hneg := quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
      rw [hq1] at hneg; norm_num at hneg
    rcases hsq with ⟨y₀, hy₀⟩
    have hy0_eq : y₀ ^ 2 = x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) := by
      rw [sq, ← hy₀]
    have hy0_ne : y₀ ≠ 0 := fun h => hne (by rw [← hy0_eq, h]; ring)
    obtain ⟨y, hy_eq, hy_ev⟩ : ∃ y : ZMod p521_p,
        y ^ 2 = x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ∧ y.val % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one y₀.val with hev | hodd
      · exact ⟨y₀, hy0_eq, hev⟩
      · refine ⟨-y₀, by rw [neg_sq]; exact hy0_eq, ?_⟩
        have hy_pos : 0 < y₀.val := Nat.pos_of_ne_zero fun h =>
          hy0_ne (by rw [← ZMod.natCast_zmod_val y₀, h]; simp)
        have hy_lt : y₀.val < p521_p := ZMod.val_lt y₀
        have hval : (-y₀).val = p521_p - y₀.val := by
          rw [ZMod.neg_val']; exact Nat.mod_eq_of_lt (by omega)
        omega
    have hns : p521_affCurve.Nonsingular x y :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero p521_curve_Δ_ne_zero).mp
        (by
          change (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Equation x y
          exact Track2.swAffCurve_equation_iff.mpr hy_eq)
    let P : p521_affCurve.Point := .some x y hns
    obtain ⟨k, hk_icc, hk_eq⟩ := p521_exists_scalar_of_ne_zero P (by intro h; dsimp only [P] at h; cases h)
    have hk_eq' : k • p521_G_sw =
        (.some x y hns : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) :=
      hk_eq
    refine ⟨by simpa using hlt, k, hk_icc, ?_, ?_⟩
    · unfold swPtY Frontier.Track18.affPointY
      rw [hk_eq']; exact hy_ev
    · unfold swPtX Frontier.Track18.affPointX
      rw [hk_eq']; simp [x]

private theorem p521_chiMat_eq_validIndicator {a_bits b_bits : ℕ}
    (hXY : 2 ^ (a_bits + b_bits) ≤ p521_p) (u : Fin (2 ^ a_bits)) (v : Fin (2 ^ b_bits)) :
    FixedGenWeilTransferFloor.chiMat p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p) a_bits b_bits u v =
      if (u, v) ∈ swValidSet (n := p521_n) p521_G_sw a_bits b_bits 0 then (1 : ℝ) else -1 := by
  have hiff := p521_swValidSet_mem_iff_quadChar hXY (u, v)
  unfold FixedGenWeilTransferFloor.chiMat
  simp only [Matrix.of_apply]
  by_cases huv : (u, v) ∈ swValidSet (n := p521_n) p521_G_sw a_bits b_bits 0
  · rw [ite_eq_left huv, hiff.mp huv]; norm_num
  · rw [ite_eq_right huv]
    have hne1 : quadraticChar (ZMod p521_p)
        ((FixedGenWeilTransferFloor.boxX p521_p a_bits b_bits u v) ^ 3 +
          (-3 : ZMod p521_p) * (FixedGenWeilTransferFloor.boxX p521_p a_bits b_bits u v) +
          (p521_b : ZMod p521_p)) ≠ 1 := fun h => huv (hiff.mpr h)
    have hne0 := p521_cubic_ne_zero (FixedGenWeilTransferFloor.boxX p521_p a_bits b_bits u v)
    rcases quadraticChar_dichotomy hne0 with h1 | hm1
    · exact absurd h1 hne1
    · rw [hm1]; norm_num

private theorem p521_col_card_le_chi_ap {a_bits b_bits : ℕ}
    (hXY : 2 ^ (a_bits + b_bits) ≤ p521_p) (h2a_le : 2 ^ a_bits ≤ p521_p / 2)
    (v : Fin (2 ^ b_bits)) :
    (((swValidSet (n := p521_n) p521_G_sw a_bits b_bits 0).filter fun q => q.2 = v).card : ℝ) ≤
      ((2 ^ a_bits : ℝ) + 3 * Real.sqrt (p521_p : ℝ) * ((2 / Real.pi) * Real.log (p521_p : ℝ) + 6 / 5)) / 2 := by
  have hp5 : 5 ≤ p521_p := by norm_num [p521_p]
  set V := swValidSet (n := p521_n) p521_G_sw a_bits b_bits 0
  let I : Finset (ZMod p521_p) :=
    Finset.univ.image (fun u : Fin (2 ^ a_bits) => FixedGenWeilTransferFloor.boxX p521_p a_bits b_bits u v)
  have hinj : Set.InjOn (fun u : Fin (2 ^ a_bits) => FixedGenWeilTransferFloor.boxX p521_p a_bits b_bits u v)
      (Finset.univ : Finset (Fin (2 ^ a_bits))) := fun u₁ _ u₂ _ heq => by
    have hlt : ∀ u : Fin (2 ^ a_bits), u.val + v.val * 2 ^ a_bits < p521_p := fun u => by
      have : u.val + v.val * 2 ^ a_bits < 2 ^ (a_bits + b_bits) := by
        rw [pow_add]; have hu := u.isLt; have hv := v.isLt; have hp := Nat.two_pow_pos a_bits; nlinarith
      exact this.trans_le hXY
    have hv := congrArg ZMod.val heq
    unfold FixedGenWeilTransferFloor.boxX at hv
    rw [ZMod.val_natCast_of_lt (hlt u₁), ZMod.val_natCast_of_lt (hlt u₂)] at hv
    exact Fin.ext (by omega)
  have hcardI : I.card = 2 ^ a_bits := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
  have hAP : WeilCharSumEngine.IsArithProgression I := by
    refine ⟨((v.val * 2 ^ a_bits : ℕ) : ZMod p521_p), 1, 2 ^ a_bits, ?_⟩
    intro x
    simp only [I, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u.val, u.isLt, ?_⟩
      unfold FixedGenWeilTransferFloor.boxX; push_cast; simp [nsmul_eq_mul, add_comm]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      unfold FixedGenWeilTransferFloor.boxX; push_cast; simp [nsmul_eq_mul, add_comm]
  have hweil := FixedGenWeilTransferFloor.weierstrass_chi_ap_sum_abs_le hp5
    (-3 : ZMod p521_p) (p521_b : ZMod p521_p) hAP (hcardI.symm ▸ h2a_le)
  have hsum_chi : ∑ x ∈ I, (quadraticChar (ZMod p521_p) (x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p)) : ℝ) =
      2 * ((V.filter fun q => q.2 = v).card : ℝ) - (2 ^ a_bits : ℝ) := by
    have h1 : ∑ x ∈ I, (quadraticChar (ZMod p521_p) (x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p)) : ℝ) =
        ∑ u : Fin (2 ^ a_bits),
          FixedGenWeilTransferFloor.chiMat p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p) a_bits b_bits u v := by
      dsimp only [I]; rw [Finset.sum_image hinj]; rfl
    rw [h1]
    have h2 : ∑ u : Fin (2 ^ a_bits),
          FixedGenWeilTransferFloor.chiMat p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p) a_bits b_bits u v =
        ∑ u : Fin (2 ^ a_bits), (if (u, v) ∈ V then (2 : ℝ) else 0) - (2 ^ a_bits : ℝ) := by
      have hsub : ∀ u : Fin (2 ^ a_bits),
          FixedGenWeilTransferFloor.chiMat p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p) a_bits b_bits u v =
            (if (u, v) ∈ V then (2 : ℝ) else 0) - 1 := fun u => by
        rw [p521_chiMat_eq_validIndicator hXY u v]; split_ifs <;> norm_num
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [h2]
    have h3 : (∑ u : Fin (2 ^ a_bits), if (u, v) ∈ V then (2 : ℝ) else 0) =
        2 * ((V.filter fun q => q.2 = v).card : ℝ) := by
      have hcard_eq_col : (Finset.univ.filter fun u : Fin (2 ^ a_bits) => (u, v) ∈ V).card =
          (V.filter fun q => q.2 = v).card := by
        refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
        · intro u hu; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩
        · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).1
        · intro q hq
          have hqf := Finset.mem_filter.mp hq
          exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqf.2 ▸ hqf.1⟩, Prod.ext rfl hqf.2.symm⟩
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_eq_col, mul_comm]
    rw [h3]
  rw [hsum_chi] at hweil
  have hle := (le_abs_self _).trans hweil
  linarith

private theorem p521_partial_to_total_signRank_step {a_bits b_bits : ℕ}
    (hXY : 2 ^ (a_bits + b_bits) ≤ p521_p) (α : ZMod p521_n)
    {B_M B_chi : ℝ}
    (hOpM : HasOpNormLe (swValidLsbMatrix (n := p521_n) p521_G_sw a_bits b_bits 0 α) B_M)
    (hOpChi : HasOpNormLe
      (FixedGenWeilTransferFloor.chiMat p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p) a_bits b_bits) B_chi)
    (F : Fin (2 ^ a_bits) → Fin (2 ^ b_bits) → Bool)
    (hF : ∀ q ∈ swValidSet (n := p521_n) p521_G_sw a_bits b_bits 0,
      F q.1 q.2 = swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ a_bits * q.2.val)) :
    Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits : ℕ)) ≤
      (signRank (boolSignMatrix F) : ℝ) * (2 * B_M + B_chi) := by
  have hOp2M : HasOpNormLe ((2 : ℝ) • swValidLsbMatrix (n := p521_n) p521_G_sw a_bits b_bits 0 α) (2 * B_M) := by
    have hsm := FixedGenWeilTransferFloor.hasOpNormLe_smul hOpM (2 : ℝ)
    rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsm
  have hnn : ∀ u v, 0 ≤ ((2 : ℝ) • swValidLsbMatrix (n := p521_n) p521_G_sw a_bits b_bits 0 α) u v *
      boolSignMatrix F u v := fun u v => by
    simp only [Matrix.smul_apply, smul_eq_mul, swValidLsbMatrix, partialSignMatrix,
      boolSignMatrix, Matrix.of_apply, mul_zero, add_zero]
    by_cases huv : (u, v) ∈ swValidSet (n := p521_n) p521_G_sw a_bits b_bits 0
    · simp only [huv, ↓reduceIte, hF (u, v) huv]
      cases swLsbAtGen (n := p521_n) p521_G_sw α (u.val + 2 ^ a_bits * v.val) <;> norm_num [boolSign]
    · simp only [huv, ↓reduceIte, mul_zero, zero_mul, le_refl]
  have hdecomp : ∀ u v, (1 : ℝ) +
      FixedGenWeilTransferFloor.chiMat p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p) a_bits b_bits u v ≤
      ((2 : ℝ) • swValidLsbMatrix (n := p521_n) p521_G_sw a_bits b_bits 0 α) u v * boolSignMatrix F u v := fun u v => by
    rw [p521_chiMat_eq_validIndicator hXY u v]
    simp only [Matrix.smul_apply, smul_eq_mul, swValidLsbMatrix, partialSignMatrix,
      boolSignMatrix, Matrix.of_apply, mul_zero, add_zero]
    by_cases huv : (u, v) ∈ swValidSet (n := p521_n) p521_G_sw a_bits b_bits 0
    · simp only [huv, ↓reduceIte, hF (u, v) huv]
      cases swLsbAtGen (n := p521_n) p521_G_sw α (u.val + 2 ^ a_bits * v.val) <;> norm_num [boolSign]
    · simp only [huv, ↓reduceIte]; norm_num
  have hSR := FixedGenWeilTransferFloor.weighted_partial_to_total_signRank_lower
    (isSignMatrix_boolSignMatrix F) one_pos hOp2M hOpChi hnn hdecomp
  have hcard_eq : (Fintype.card (Fin (2 ^ a_bits)) : ℝ) * (Fintype.card (Fin (2 ^ b_bits)) : ℝ) =
      (2 : ℝ) ^ (a_bits + b_bits : ℕ) := by
    rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  rwa [one_mul, hcard_eq] at hSR

private theorem swValidSet_card_le_mul_col {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (Track2.swAffCurve p a b).Point) (a_bits b_bits : ℕ) {D_col : ℝ}
    (hcol : ∀ v : Fin (2 ^ b_bits),
      (((swValidSet (n := n) G a_bits b_bits 0).filter fun q => q.2 = v).card : ℝ) ≤ D_col) :
    ((swValidSet (n := n) G a_bits b_bits 0).card : ℝ) ≤ (2 ^ b_bits : ℝ) * D_col := by
  set V := swValidSet (n := n) G a_bits b_bits 0
  have hpart : V.card = ∑ v : Fin (2 ^ b_bits), (V.filter fun q => q.2 = v).card := by
    have hbi : V = Finset.univ.biUnion fun v : Fin (2 ^ b_bits) => V.filter fun q => q.2 = v := by
      ext q; simp
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro v₁ _ v₂ _ hne
    simp only [Function.onFun]; rw [Finset.disjoint_left]; intro q h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Nat.cast_sum]
  calc ∑ v : Fin (2 ^ b_bits), ((V.filter fun q => q.2 = v).card : ℝ)
      ≤ ∑ _v : Fin (2 ^ b_bits), D_col := Finset.sum_le_sum fun v _ => hcol v
    _ = (2 ^ b_bits : ℝ) * D_col := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl

open Classical in
/-- **Upgrade A2 — 100% Unconditional, Zero-Hypothesis Generator-Averaged `NIST P-521` `lsb(k)` Floors:**
Unconditionally on literal `NIST P-521` (`p521_p = 2^521 - 1`, `p521_n`, `p521_G`; ZERO unproved
primality, order, cofactor, or Weil hypotheses; standard Lean foundations only):
1. For at least **`(p521_n - 1) / 2` (≥ 50%)** of ALL nonzero generators `G' = α⁻¹ • p521_G`:
   - EVERY unbounded-weight `Depth2MajCircuit 521 s` computing `swLsbAtGen` on `swValidSet 262 259`
     requires **`280,000,000,000,000 < s`** AND **`2 ^ 48 < s`** (`> 2.81 × 10^{14}` voters, ZERO Weil!),
   - EVERY completely unrestricted `Depth2ThrCircuit 521 s` (`THR_s ∘ THR`, arbitrary real weights
     on BOTH layers!) requires **`29 ≤ s`** Layer-1 threshold gates!
2. For at least **`(p521_n - 1) / 2` (≥ 50%)** of ALL nonzero generators `G' = α⁻¹ • p521_G`:
   - EVERY total Boolean extension `F : Fin (2 ^ 343) → Fin (2 ^ 177) → Bool` agreeing with
     `swLsbAtGen` on `swValidSet 343 177` requires **`2 ^ 34 ≤ signRank (boolSignMatrix F)`**
     (`> 1.71 × 10^{10}`)! -/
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
        2 ^ 34 ≤ signRank (boolSignMatrix F)).card) := by
  have hp5 : 5 ≤ p521_p := by norm_num [p521_p]
  have hn3 : 3 < p521_n := by norm_num [p521_n]
  have hord : addOrderOf p521_G_sw = p521_n := p521_addOrderOf_G
  have hp_le : p521_p ≤ 2 ^ 521 := by norm_num [p521_p]
  have hn_le : p521_n ≤ 2 ^ 521 := by norm_num [p521_n]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hlog2 : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  have hlog_pow : ∀ k : ℕ, Real.log ((2 : ℝ) ^ k) ≤ (k : ℝ) * 0.6932 := fun k => by
    rw [Real.log_pow]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hlogp : Real.log (p521_p : ℝ) ≤ 362 := by
    have h1 := (Real.log_le_log (by positivity) (by exact_mod_cast hp_le : (p521_p : ℝ) ≤ (2 : ℝ) ^ (521 : ℕ))).trans
      (hlog_pow 521)
    linarith
  have hL1 : (2 / Real.pi) * Real.log (p521_n : ℝ) + 1 ≤ 232 := by
    have hlogn : Real.log (p521_n : ℝ) ≤ 521 * 0.6932 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast hn_le : (p521_n : ℝ) ≤ (2 : ℝ) ^ (521 : ℕ))).trans
        (hlog_pow 521)
    have h2pi : 2 / Real.pi ≤ 2 / 3.1415 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    have hlogn_nn : 0 ≤ Real.log (p521_n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p521_n))
    have hmul := mul_le_mul h2pi hlogn hlogn_nn (by norm_num)
    linarith [show (2 / 3.1415 : ℝ) * (521 * 0.6932) + 1 ≤ 232 by norm_num]
  have hsqrt521_le : Real.sqrt ((2 : ℝ) ^ (521 : ℕ)) ≤ (1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) :=
    sqrt_le_mul_two_pow (c := 2) (r := 1.42) (k := 260) (by norm_num)
      (by rw [show (521 : ℕ) = 1 + 2 * 260 by decide, pow_add, pow_one]) (by norm_num)
  constructor
  · -- Part 1: Zero-Weil `(262, 259)` `MAJ_s ∘ RealLTF` (`> 2^48`) & `THR_s ∘ THR` (`≥ 29`)!
    have hVcard : (swValidSet (n := p521_n) p521_G_sw 262 259 0).card = (p521_n - 1) / 2 :=
      swValidSet_full_card hp5 p521_n_prime hn3 hord (by rwa [show (262 + 259 : ℕ) = 521 by decide])
    have hcol : ∀ v : Fin (2 ^ 259),
        (((swValidSet (n := p521_n) p521_G_sw 262 259 0).filter fun q => q.2 = v).card : ℝ) ≤
          ((2 ^ 262 : ℕ) : ℝ) := swValidSet_col_card_le_two_pow p521_G_sw 262 259 0
    have hgen := generator_avg_lsb_opNorm_le hp5 hn3 hord 262 259 0 ((2 ^ 262 : ℕ) : ℝ)
      (by positivity) hcol
    set B_avg : ℝ := ((2 / Real.pi) * Real.log (p521_n : ℝ) + 1) *
      (((p521_n : ℝ) / ((p521_n - 1 : ℕ) : ℝ)) *
        ((swValidSet (n := p521_n) p521_G_sw 262 259 0).card : ℝ) *
        (((2 ^ 262 : ℕ) : ℝ) + 4 * ((2 ^ 259 - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4)
    have hB_num : 2 * B_avg ≤ (729 : ℝ) * (2 : ℝ) ^ (195 : ℕ) := by
      have hrad : ((p521_n : ℝ) / ((p521_n - 1 : ℕ) : ℝ)) *
          ((swValidSet (n := p521_n) p521_G_sw 262 259 0).card : ℝ) *
          (((2 ^ 262 : ℕ) : ℝ) + 4 * ((2 ^ 259 - 1 : ℕ) : ℝ)) ≤ 6 * (2 : ℝ) ^ (4 * 195 : ℕ) := by
        rw [hVcard]
        have hV_le : (((p521_n - 1) / 2 : ℕ) : ℝ) ≤ ((p521_n - 1 : ℕ) : ℝ) / 2 := by
          rw [le_div_iff₀ two_pos]; exact_mod_cast Nat.div_mul_le_self (p521_n - 1) 2
        have hfac_le : ((2 ^ 262 : ℕ) : ℝ) + 4 * ((2 ^ 259 - 1 : ℕ) : ℝ) ≤
            (3 : ℝ) / 2 * (2 : ℝ) ^ (262 : ℕ) := by
          have hsub : ((2 ^ 259 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (259 : ℕ) := by
            exact_mod_cast Nat.sub_le (2 ^ 259) 1
          have hpow : (2 : ℝ) ^ (262 : ℕ) = 8 * (2 : ℝ) ^ (259 : ℕ) := by
            rw [show (262 : ℕ) = 3 + 259 by decide, pow_add]; norm_num
          have hcast : ((2 ^ 262 : ℕ) : ℝ) = (2 : ℝ) ^ (262 : ℕ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat]
          calc ((2 ^ 262 : ℕ) : ℝ) + 4 * ((2 ^ 259 - 1 : ℕ) : ℝ)
              = 8 * (2 : ℝ) ^ (259 : ℕ) + 4 * ((2 ^ 259 - 1 : ℕ) : ℝ) := by rw [hcast, hpow]
            _ ≤ 8 * (2 : ℝ) ^ (259 : ℕ) + 4 * (2 : ℝ) ^ (259 : ℕ) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub (by norm_num))
            _ = (3 : ℝ) / 2 * (2 : ℝ) ^ (262 : ℕ) := by
                rw [hpow]; generalize (2 : ℝ) ^ (259 : ℕ) = P; ring
        have hn1_pos : (0 : ℝ) < ((p521_n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hprod1 : ((p521_n : ℝ) / ((p521_n - 1 : ℕ) : ℝ)) * (((p521_n - 1) / 2 : ℕ) : ℝ) ≤
            (p521_n : ℝ) / 2 := by
          calc _ ≤ ((p521_n : ℝ) / ((p521_n - 1 : ℕ) : ℝ)) * (((p521_n - 1 : ℕ) : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hV_le (by positivity)
            _ = (p521_n : ℝ) / 2 := by field_simp [hn1_pos.ne']
        have hn_leR : (p521_n : ℝ) ≤ (2 : ℝ) ^ (521 : ℕ) := by exact_mod_cast hn_le
        calc _ ≤ ((p521_n : ℝ) / 2) * ((3 : ℝ) / 2 * (2 : ℝ) ^ (262 : ℕ)) :=
              mul_le_mul hprod1 hfac_le (by positivity) (by positivity)
          _ ≤ ((2 : ℝ) ^ (521 : ℕ) / 2) * ((3 : ℝ) / 2 * (2 : ℝ) ^ (262 : ℕ)) := by gcongr
          _ = 6 * (2 : ℝ) ^ (4 * 195 : ℕ) := by
              have hpow : (2 : ℝ) ^ (521 : ℕ) * (2 : ℝ) ^ (262 : ℕ) = 8 * (2 : ℝ) ^ (4 * 195 : ℕ) := by
                rw [← pow_add, show 521 + 262 = (4 * 195) + 3 by decide, pow_add]
                generalize (2 : ℝ) ^ (4 * 195 : ℕ) = P; ring
              calc ((2 : ℝ) ^ (521 : ℕ) / 2) * ((3 : ℝ) / 2 * (2 : ℝ) ^ (262 : ℕ))
                  = (3 / 4 : ℝ) * ((2 : ℝ) ^ (521 : ℕ) * (2 : ℝ) ^ (262 : ℕ)) := by
                      generalize (2 : ℝ) ^ (521 : ℕ) = P1; generalize (2 : ℝ) ^ (262 : ℕ) = P2; ring
                _ = 6 * (2 : ℝ) ^ (4 * 195 : ℕ) := by
                      rw [hpow]; generalize (2 : ℝ) ^ (4 * 195 : ℕ) = P; ring
      have hq_le := rpow_quarter_le_mul_two_pow (by positivity) (by norm_num) hrad
        (by norm_num : (6 : ℝ) ≤ (1.57 : ℝ) ^ 4)
      have hB_le : B_avg ≤ 232 * ((1.57 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) :=
        mul_le_mul hL1 hq_le (Real.rpow_nonneg (by positivity) _) (by norm_num)
      have h2B := mul_le_mul_of_nonneg_left hB_le zero_le_two
      have hrhs : 2 * (232 * ((1.57 : ℝ) * (2 : ℝ) ^ (195 : ℕ))) ≤ (729 : ℝ) * (2 : ℝ) ^ (195 : ℕ) := by
        have hm := mul_le_mul_of_nonneg_right (by norm_num : (2 * 232 * 1.57 : ℝ) ≤ 729)
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (195 : ℕ))
        calc 2 * (232 * ((1.57 : ℝ) * (2 : ℝ) ^ (195 : ℕ))) =
              (2 * 232 * 1.57 : ℝ) * (2 : ℝ) ^ (195 : ℕ) := by ring
          _ ≤ (729 : ℝ) * (2 : ℝ) ^ (195 : ℕ) := hm
      exact h2B.trans hrhs
    have hsc : stairConst (2 ^ 259) + 1 ≤ 117 := by
      have h1 := Track22.stairConst_two_pow_sharp (b := 259) (by decide)
      have h4pi : 4 / Real.pi ≤ 1.2733 := by rw [div_le_iff₀ Real.pi_pos]; linarith only [hpi_lo]
      have hpi14 : Real.pi / 14 ≤ 0.2245 := by linarith only [hpi_hi]
      have hpar : 1 + (1 / 2 : ℝ) * ((259 - 1 : ℕ) : ℝ) * Real.log 2 ≤ 90.43 := by
        have : ((259 - 1 : ℕ) : ℝ) = 258 := by norm_num
        rw [this]; linarith only [hlog2]
      have hpar_nn : 0 ≤ 1 + (1 / 2 : ℝ) * ((259 - 1 : ℕ) : ℝ) * Real.log 2 := by
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
      have hmul : (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((259 - 1 : ℕ) : ℝ) * Real.log 2) ≤ 115.2 :=
        (mul_le_mul h4pi hpar hpar_nn (by norm_num)).trans (by norm_num)
      calc stairConst (2 ^ 259) + 1
          ≤ ((4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((259 - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14) + 1 :=
            add_le_add h1 le_rfl
        _ ≤ (115.2 + 0.2245) + 1 := add_le_add (add_le_add hmul hpi14) le_rfl
        _ ≤ 117 := by norm_num
    have hV_lo : (31 : ℝ) * (2 : ℝ) ^ (515 : ℕ) ≤
        ((swValidSet (n := p521_n) p521_G_sw 262 259 0).card : ℝ) := by
      rw [hVcard]
      have hnat : 31 * 2 ^ 515 ≤ (p521_n - 1) / 2 := by norm_num [p521_n]
      exact_mod_cast hnat
    have hpow_fac : (2 : ℝ) ^ (515 : ℕ) =
        (2 : ℝ) ^ (60 : ℕ) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by
      rw [← pow_add, ← pow_add]
    have hlt_V : ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) * Real.sqrt ((2 : ℝ) ^ (262 + 259)) <
        ((swValidSet (n := p521_n) p521_G_sw 262 259 0).card : ℝ) := by
      have h1 : ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) * Real.sqrt ((2 : ℝ) ^ (262 + 259)) ≤
          (729 * 1.42 : ℝ) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by
        have h2 := mul_le_mul_of_nonneg_left
          (show Real.sqrt ((2 : ℝ) ^ (262 + 259)) ≤ (1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) from hsqrt521_le)
          (by positivity : (0 : ℝ) ≤ (729 : ℝ) * (2 : ℝ) ^ (195 : ℕ))
        exact h2.trans_eq (by generalize (2 : ℝ) ^ (195 : ℕ) = P1; generalize (2 : ℝ) ^ (260 : ℕ) = P2; ring)
      have hgt1 : (729 * 1.42 : ℝ) < 31 * (2 : ℝ) ^ (60 : ℕ) := by norm_num
      have hgt2 := mul_lt_mul_of_pos_right hgt1
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ))
      have hR : (31 * (2 : ℝ) ^ (60 : ℕ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) =
          31 * (2 : ℝ) ^ (515 : ℕ) := by rw [mul_assoc, ← hpow_fac]
      exact ((h1.trans_lt hgt2).trans_eq hR).trans_le hV_lo
    have hden_le : (stairConst (2 ^ 259) + 1) * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) *
        Real.sqrt ((2 : ℝ) ^ (262 + 259)) ≤
        (117 * 729 * 1.42 : ℝ) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by
      have h1 : (stairConst (2 ^ 259) + 1) * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) ≤
          117 * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) :=
        mul_le_mul_of_nonneg_right hsc (by positivity)
      have h2 := mul_le_mul h1
        (show Real.sqrt ((2 : ℝ) ^ (262 + 259)) ≤ (1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) from hsqrt521_le)
        (Real.sqrt_nonneg _) (by positivity)
      exact h2.trans_eq (by generalize (2 : ℝ) ^ (195 : ℕ) = P1; generalize (2 : ℝ) ^ (260 : ℕ) = P2; ring)
    have hnum_gt : (290000000000000 : ℝ) * (117 * 729 * 1.42 : ℝ) < 31 * (2 : ℝ) ^ (60 : ℕ) := by
      norm_num
    have hW_gt : ∀ W : ℕ,
        ((swValidSet (n := p521_n) p521_G_sw 262 259 0).card : ℝ) ≤
          (W : ℝ) * (stairConst (2 ^ 259) + 1) * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) *
            Real.sqrt ((2 : ℝ) ^ (262 + 259)) →
        290000000000000 < W := by
      intro W hW
      have hs1 : (31 * (2 : ℝ) ^ (60 : ℕ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) ≤
          ((W : ℝ) * (117 * 729 * 1.42 : ℝ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by
        have hL : (31 * (2 : ℝ) ^ (60 : ℕ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) =
            31 * (2 : ℝ) ^ (515 : ℕ) := by rw [mul_assoc, ← hpow_fac]
        have hR : (W : ℝ) * (stairConst (2 ^ 259) + 1) * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) *
              Real.sqrt ((2 : ℝ) ^ (262 + 259)) ≤
            ((W : ℝ) * (117 * 729 * 1.42 : ℝ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by
          have hmul := mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg W)
          have heq1 : (W : ℝ) * (stairConst (2 ^ 259) + 1) * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) *
                Real.sqrt ((2 : ℝ) ^ (262 + 259)) =
              (W : ℝ) * ((stairConst (2 ^ 259) + 1) * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) *
                Real.sqrt ((2 : ℝ) ^ (262 + 259))) := by ring
          have heq2 : (W : ℝ) * ((117 * 729 * 1.42 : ℝ) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ))) =
              ((W : ℝ) * (117 * 729 * 1.42 : ℝ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by
            rw [← mul_assoc]
          exact (heq1.trans_le hmul).trans_eq heq2
        exact hL.le.trans (hV_lo.trans (hW.trans hR))
      have hcancel := le_of_mul_le_mul_right hs1
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ))
      exact_mod_cast (lt_of_mul_lt_mul_right (lt_of_lt_of_le hnum_gt hcancel)
        (by norm_num : (0 : ℝ) ≤ (117 * 729 * 1.42 : ℝ)))
    refine hgen.trans (Finset.card_le_card fun α hα => ?_)
    rw [Finset.mem_filter] at hα ⊢
    refine ⟨hα.1, ?_⟩
    have hOp_raw : HasOpNormLe (swValidLsbMatrix (n := p521_n) p521_G_sw 262 259 0 α)
        ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) :=
      FixedGenWeilTransferFloor.hasOpNormLe_mono hα.2 hB_num
    obtain ⟨hMaj, hThr⟩ := sw_lowBits_maj_and_thr_of_opNorm (bitw := 521) p521_G_sw 262 259 α hOp_raw hlt_V
    constructor
    · intro s C hC
      have hgt := hW_gt s (hMaj C hC)
      exact ⟨by omega, by omega⟩
    · intro s C hC
      have hmw_gt : 290000000000000 < murogaWeightBound s := hW_gt (murogaWeightBound s) (hThr C hC)
      have hmw28 : murogaWeightBound 28 ≤ 170000000000000 := by
        by_contra hgt
        have hsq := FixedGenWeilTransferFloor.murogaWeightBound_sq_mul_four_pow_le 28
        have hlt : 28 ^ 2 * (28 + 1) ^ (28 + 1) < 170000000000000 ^ 2 * 4 ^ 28 := by norm_num
        have hge : 170000000000000 ^ 2 * 4 ^ 28 ≤ (murogaWeightBound 28) ^ 2 * 4 ^ 28 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_of_not_ge hgt) 2)
        exact absurd (lt_of_le_of_lt (hge.trans hsq) hlt) (lt_irrefl _)
      exact FixedGenWeilTransferFloor.succ_le_of_murogaWeightBound_gt
        (lt_trans (by norm_num : 170000000000000 < 290000000000000) hmw_gt) hmw28
  · -- Part 2: Unbalanced `(343, 177)` Total-Extension `signRank ≥ 2^34`!
    have hXY : 2 ^ (343 + 177) ≤ p521_p := by norm_num [p521_p]
    have h2a_le : 2 ^ 343 ≤ p521_p / 2 := by norm_num [p521_p]
    have hp_leR : (p521_p : ℝ) ≤ (2 : ℝ) ^ (521 : ℕ) := by exact_mod_cast hp_le
    have hsqrtp : Real.sqrt (p521_p : ℝ) ≤ (1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) :=
      (Real.sqrt_le_sqrt hp_leR).trans hsqrt521_le
    have hpv_fac : (2 / Real.pi) * Real.log (p521_p : ℝ) + 6 / 5 ≤ 232 := by
      have h2pi : 2 / Real.pi ≤ 2 / 3.1415 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
      have hlogp_nn : 0 ≤ Real.log (p521_p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p521_p))
      have hmul := mul_le_mul h2pi hlogp hlogp_nn (by norm_num)
      linarith [show (2 / 3.1415 : ℝ) * 362 + 6 / 5 ≤ 232 by norm_num]
    set D_col : ℝ :=
      ((2 ^ 343 : ℝ) + 3 * Real.sqrt (p521_p : ℝ) * ((2 / Real.pi) * Real.log (p521_p : ℝ) + 6 / 5)) / 2
    have hD_nn : 0 ≤ D_col := by
      have : 0 ≤ Real.log (p521_p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p521_p))
      dsimp only [D_col]; positivity
    have hcol : ∀ v : Fin (2 ^ 177),
        (((swValidSet (n := p521_n) p521_G_sw 343 177 0).filter fun q => q.2 = v).card : ℝ) ≤ D_col :=
      p521_col_card_le_chi_ap hXY h2a_le
    have hV_ub : ((swValidSet (n := p521_n) p521_G_sw 343 177 0).card : ℝ) ≤ (2 ^ 177 : ℝ) * D_col :=
      swValidSet_card_le_mul_col p521_G_sw 343 177 hcol
    have hgen := generator_avg_lsb_opNorm_le hp5 hn3 hord 343 177 0 D_col hD_nn hcol
    have hOpChi := FixedGenWeilTransferFloor.weierstrass_chi_matrix_hasOpNormLe hp5
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) hXY h2a_le
    set B_chi : ℝ := Real.sqrt ((2 ^ 343 : ℝ) + ((2 ^ 177 : ℝ) - 1) *
      (6 * Real.sqrt (p521_p : ℝ) * ((2 / Real.pi) * Real.log (p521_p : ℝ) + 6 / 5)))
    set B_avg : ℝ := ((2 / Real.pi) * Real.log (p521_n : ℝ) + 1) *
      (((p521_n : ℝ) / ((p521_n - 1 : ℕ) : ℝ)) *
        ((swValidSet (n := p521_n) p521_G_sw 343 177 0).card : ℝ) *
        (D_col + 4 * ((2 ^ 177 - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4)
    have hD_le : D_col ≤ (0.5001 : ℝ) * (2 : ℝ) ^ (343 : ℕ) := by
      dsimp only [D_col]
      have h1 : 3 * Real.sqrt (p521_p : ℝ) * ((2 / Real.pi) * Real.log (p521_p : ℝ) + 6 / 5) ≤
          (3 * 1.42 * 232 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
        have hmul1 : 3 * Real.sqrt (p521_p : ℝ) ≤ (3 * 1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
          have := mul_le_mul_of_nonneg_left hsqrtp (by norm_num : (0 : ℝ) ≤ 3); linarith
        have hpv_nn : 0 ≤ (2 / Real.pi) * Real.log (p521_p : ℝ) + 6 / 5 := by
          have : 0 ≤ Real.log (p521_p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p521_p))
          positivity
        have hmul2 := mul_le_mul hmul1 hpv_fac hpv_nn (by positivity)
        exact hmul2.trans_eq (by generalize (2 : ℝ) ^ (260 : ℕ) = P; ring)
      have h2 : (3 * 1.42 * 232 : ℝ) * (2 : ℝ) ^ (260 : ℕ) ≤ (0.0002 : ℝ) * (2 : ℝ) ^ (343 : ℕ) := by
        rw [show (343 : ℕ) = 83 + 260 by decide, pow_add, ← mul_assoc]
        have h83 : (3 * 1.42 * 232 : ℝ) ≤ (0.0002 : ℝ) * (2 : ℝ) ^ (83 : ℕ) := by
          have h0 : (3 * 1.42 * 232 : ℝ) ≤ (0.0002 : ℝ) * (2 : ℝ) ^ (24 : ℕ) := by norm_num
          have hle : (2 : ℝ) ^ (24 : ℕ) ≤ (2 : ℝ) ^ (83 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
          exact h0.trans (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 0.0002))
        exact mul_le_mul_of_nonneg_right h83 (by positivity)
      calc ((2 : ℝ) ^ (343 : ℕ) + 3 * Real.sqrt (p521_p : ℝ) * ((2 / Real.pi) * Real.log (p521_p : ℝ) + 6 / 5)) / 2
          ≤ ((2 : ℝ) ^ (343 : ℕ) + (0.0002 : ℝ) * (2 : ℝ) ^ (343 : ℕ)) / 2 :=
            div_le_div_of_nonneg_right (add_le_add le_rfl (h1.trans h2)) two_pos.le
        _ = (0.5001 : ℝ) * (2 : ℝ) ^ (343 : ℕ) := by generalize (2 : ℝ) ^ (343 : ℕ) = P; ring
    have hBchi_le : B_chi ≤ (79 : ℝ) * (2 : ℝ) ^ (218 : ℕ) := by
      dsimp only [B_chi]
      refine sqrt_le_mul_two_pow (c := 6186) (r := 79) (k := 218) (by norm_num) ?_ (by norm_num)
      have hW : 6 * Real.sqrt (p521_p : ℝ) * ((2 / Real.pi) * Real.log (p521_p : ℝ) + 6 / 5) ≤
          (6 * 1.42 * 232 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
        have hmul1 : 6 * Real.sqrt (p521_p : ℝ) ≤ (6 * 1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
          have := mul_le_mul_of_nonneg_left hsqrtp (by norm_num : (0 : ℝ) ≤ 6); linarith
        have hpv_nn : 0 ≤ (2 / Real.pi) * Real.log (p521_p : ℝ) + 6 / 5 := by
          have : 0 ≤ Real.log (p521_p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p521_p))
          positivity
        have hmul2 := mul_le_mul hmul1 hpv_fac hpv_nn (by positivity)
        exact hmul2.trans_eq (by generalize (2 : ℝ) ^ (260 : ℕ) = P; ring)
      have hY : ((2 ^ 177 : ℝ) - 1) ≤ (2 : ℝ) ^ (177 : ℕ) := by linarith
      have hmul := mul_le_mul hY hW (by
        have : 0 ≤ Real.log (p521_p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p521_p))
        positivity) (by positivity)
      have hpow1 : (2 : ℝ) ^ (177 : ℕ) * ((6 * 1.42 * 232 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) =
          (6 * 1.42 * 232 * 2 : ℝ) * (2 : ℝ) ^ (2 * 218 : ℕ) := by
        rw [show (177 : ℕ) = 1 + 176 by decide, pow_add, show 2 * 218 = 176 + 260 by decide, pow_add]
        generalize (2 : ℝ) ^ (176 : ℕ) = P1; generalize (2 : ℝ) ^ (260 : ℕ) = P2; ring
      have hpow2 : (2 : ℝ) ^ (343 : ℕ) ≤ (2 : ℝ) ^ (2 * 218 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
      have h4 := mul_le_mul_of_nonneg_right (by norm_num : (6 * 1.42 * 232 * 2 : ℝ) ≤ 6185)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * 218 : ℕ))
      calc (2 : ℝ) ^ (343 : ℕ) + ((2 ^ 177 : ℝ) - 1) *
              (6 * Real.sqrt (p521_p : ℝ) * ((2 / Real.pi) * Real.log (p521_p : ℝ) + 6 / 5))
          ≤ (2 : ℝ) ^ (2 * 218 : ℕ) + 6185 * (2 : ℝ) ^ (2 * 218 : ℕ) :=
            add_le_add hpow2 ((hmul.trans_eq hpow1).trans h4)
        _ = 6186 * (2 : ℝ) ^ (2 * 218 : ℕ) := by generalize (2 : ℝ) ^ (2 * 218 : ℕ) = P; ring
    have h2B_le : 2 * B_avg ≤ (70 : ℝ) * (2 : ℝ) ^ (218 : ℕ) := by
      have hratio_n : (p521_n : ℝ) / ((p521_n - 1 : ℕ) : ℝ) ≤ 1.0001 := by
        have hn1_pos : (0 : ℝ) < ((p521_n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hn1_pos]
        have h2 : (p521_n : ℝ) = ((p521_n - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by omega)]; simp
        have h3 : (10000 : ℝ) ≤ ((p521_n - 1 : ℕ) : ℝ) := by
          have : 10000 ≤ p521_n - 1 := by norm_num [p521_n]
          exact_mod_cast this
        linarith
      have hrad : ((p521_n : ℝ) / ((p521_n - 1 : ℕ) : ℝ)) *
          ((swValidSet (n := p521_n) p521_G_sw 343 177 0).card : ℝ) *
          (D_col + 4 * ((2 ^ 177 - 1 : ℕ) : ℝ)) ≤ (2.01 : ℝ) * (2 : ℝ) ^ (4 * 215 : ℕ) := by
        have hsum_le : D_col + 4 * ((2 ^ 177 - 1 : ℕ) : ℝ) ≤ (0.5002 : ℝ) * (2 : ℝ) ^ (343 : ℕ) := by
          have hY : ((2 ^ 177 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (177 : ℕ) := by
            exact_mod_cast Nat.sub_le (2 ^ 177) 1
          have hnum : (4 : ℝ) * (2 : ℝ) ^ (177 : ℕ) ≤ (0.0001 : ℝ) * (2 : ℝ) ^ (343 : ℕ) := by
            rw [show (343 : ℕ) = 166 + 177 by decide, pow_add, ← mul_assoc]
            have h166 : (4 : ℝ) ≤ (0.0001 : ℝ) * (2 : ℝ) ^ (166 : ℕ) := by
              have h0 : (4 : ℝ) ≤ (0.0001 : ℝ) * (2 : ℝ) ^ (20 : ℕ) := by norm_num
              have hle : (2 : ℝ) ^ (20 : ℕ) ≤ (2 : ℝ) ^ (166 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
              exact h0.trans (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 0.0001))
            exact mul_le_mul_of_nonneg_right h166 (by positivity)
          calc D_col + 4 * ((2 ^ 177 - 1 : ℕ) : ℝ)
              ≤ (0.5001 : ℝ) * (2 : ℝ) ^ (343 : ℕ) + 4 * (2 : ℝ) ^ (177 : ℕ) :=
                add_le_add hD_le (mul_le_mul_of_nonneg_left hY (by norm_num))
            _ ≤ (0.5001 : ℝ) * (2 : ℝ) ^ (343 : ℕ) + (0.0001 : ℝ) * (2 : ℝ) ^ (343 : ℕ) :=
                add_le_add le_rfl hnum
            _ = (0.5002 : ℝ) * (2 : ℝ) ^ (343 : ℕ) := by generalize (2 : ℝ) ^ (343 : ℕ) = P; ring
        have h1 : ((p521_n : ℝ) / ((p521_n - 1 : ℕ) : ℝ)) *
            ((swValidSet (n := p521_n) p521_G_sw 343 177 0).card : ℝ) ≤
            (1.0001 : ℝ) * ((2 : ℝ) ^ (177 : ℕ) * ((0.5001 : ℝ) * (2 : ℝ) ^ (343 : ℕ))) :=
          mul_le_mul hratio_n (hV_ub.trans (mul_le_mul_of_nonneg_left hD_le (by positivity)))
            (by positivity) (by norm_num)
        have h2 := mul_le_mul h1 hsum_le (by positivity) (by positivity)
        refine h2.trans ?_
        have hpow : (2 : ℝ) ^ (177 : ℕ) * (2 : ℝ) ^ (343 : ℕ) * (2 : ℝ) ^ (343 : ℕ) =
            8 * (2 : ℝ) ^ (4 * 215 : ℕ) := by
          rw [← pow_add, ← pow_add, show 177 + 343 + 343 = (4 * 215) + 3 by decide, pow_add]
          generalize (2 : ℝ) ^ (4 * 215 : ℕ) = P; ring
        have hlhs : (1.0001 : ℝ) * ((2 : ℝ) ^ (177 : ℕ) * ((0.5001 : ℝ) * (2 : ℝ) ^ (343 : ℕ))) *
            ((0.5002 : ℝ) * (2 : ℝ) ^ (343 : ℕ)) =
            (1.0001 * 0.5001 * 0.5002 * 8 : ℝ) * (2 : ℝ) ^ (4 * 215 : ℕ) := by
          calc _ = (1.0001 * 0.5001 * 0.5002 : ℝ) * ((2 : ℝ) ^ (177 : ℕ) * (2 : ℝ) ^ (343 : ℕ) * (2 : ℝ) ^ (343 : ℕ)) := by
                generalize (2 : ℝ) ^ (343 : ℕ) = P; ring
            _ = _ := by rw [hpow]; generalize (2 : ℝ) ^ (4 * 215 : ℕ) = P; ring
        rw [hlhs]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hq_le := rpow_quarter_le_mul_two_pow (by positivity) (by norm_num) hrad
        (by norm_num : (2.01 : ℝ) ≤ (1.20 : ℝ) ^ 4)
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hL1 zero_le_two) hq_le
        (Real.rpow_nonneg (by positivity) _) (by norm_num)
      have hpow3 : (2 : ℝ) ^ (218 : ℕ) = 8 * (2 : ℝ) ^ (215 : ℕ) := by
        rw [show (218 : ℕ) = 3 + 215 by decide, pow_add]; norm_num
      rw [hpow3]
      have hstep : 2 * 232 * (1.20 * (2 : ℝ) ^ (215 : ℕ)) ≤ 70 * (8 * (2 : ℝ) ^ (215 : ℕ)) := by
        have hm := mul_le_mul_of_nonneg_right (by norm_num : (2 * 232 * 1.20 : ℝ) ≤ 70 * 8)
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (215 : ℕ))
        calc 2 * 232 * (1.20 * (2 : ℝ) ^ (215 : ℕ)) = (2 * 232 * 1.20 : ℝ) * (2 : ℝ) ^ (215 : ℕ) := by ring
          _ ≤ (70 * 8 : ℝ) * (2 : ℝ) ^ (215 : ℕ) := hm
          _ = 70 * (8 * (2 : ℝ) ^ (215 : ℕ)) := by ring
      calc 2 * B_avg
          = (2 * ((2 / Real.pi) * Real.log (p521_n : ℝ) + 1)) *
              (((p521_n : ℝ) / ((p521_n - 1 : ℕ) : ℝ)) *
                ((swValidSet (n := p521_n) p521_G_sw 343 177 0).card : ℝ) *
                (D_col + 4 * ((2 ^ 177 - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4) := by ring
        _ ≤ 2 * 232 * (1.20 * (2 : ℝ) ^ (215 : ℕ)) := h1
        _ ≤ 70 * (8 * (2 : ℝ) ^ (215 : ℕ)) := hstep
    have hsqrt520 : Real.sqrt ((2 : ℝ) ^ (343 + 177 : ℕ)) = (2 : ℝ) ^ (260 : ℕ) := by
      rw [show (343 + 177 : ℕ) = 260 * 2 by decide, pow_mul, Real.sqrt_sq (by positivity)]
    have hOpChi_num := FixedGenWeilTransferFloor.hasOpNormLe_mono hOpChi hBchi_le
    refine hgen.trans (Finset.card_le_card fun α hα => ?_)
    rw [Finset.mem_filter] at hα ⊢
    refine ⟨hα.1, fun F hF => ?_⟩
    have hOp1 := FixedGenWeilTransferFloor.hasOpNormLe_mono hα.2 h2B_le
    have hSR := p521_partial_to_total_signRank_step hXY α hOp1 hOpChi_num F hF
    rw [hsqrt520] at hSR
    have hpow42 : (2 : ℝ) ^ (260 : ℕ) = (2 : ℝ) ^ (42 : ℕ) * (2 : ℝ) ^ (218 : ℕ) := by rw [← pow_add]
    have hden_eq : 2 * ((70 : ℝ) * (2 : ℝ) ^ (218 : ℕ)) + (79 : ℝ) * (2 : ℝ) ^ (218 : ℕ) =
        (219 : ℝ) * (2 : ℝ) ^ (218 : ℕ) := by ring
    rw [hpow42, hden_eq, ← mul_assoc] at hSR
    have hcancel := le_of_mul_le_mul_right hSR (by positivity : (0 : ℝ) < (2 : ℝ) ^ (218 : ℕ))
    by_contra hlt
    have hle : (signRank (boolSignMatrix F) : ℝ) ≤ (2 : ℝ) ^ (34 : ℕ) := by
      have : signRank (boolSignMatrix F) ≤ 2 ^ 34 := le_of_lt (not_le.mp hlt)
      exact_mod_cast this
    have hcontra : (signRank (boolSignMatrix F) : ℝ) * 219 < (2 : ℝ) ^ (42 : ℕ) := by
      have hnum : (2 : ℝ) ^ (34 : ℕ) * 219 < (2 : ℝ) ^ (42 : ℕ) := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 219)
      exact lt_of_le_of_lt hmul hnum
    linarith only [hcancel, hcontra]

open Classical in
private theorem card_filter_tc0_of_depth2Thr {α : Type*} (S : Finset α)
    {bitw s_min s_out k : ℕ} (hs_pos : 1 ≤ s_min) (hs_out : s_out ≤ s_min + 1) (P : α → Prop)
    (Q : α → (Cube bitw → Bool) → Prop)
    (hbase : k ≤ (S.filter fun a =>
      P a ∧ ∀ {s : ℕ} (C : Depth2ThrCircuit bitw s), Q a C.eval → s_min ≤ s).card) :
    k ≤ (S.filter fun a =>
      ∀ (C : TC0Circuit bitw 2), Q a C.eval → s_out ≤ C.size).card := by
  refine hbase.trans (Finset.card_le_card fun a ha => ?_)
  rw [Finset.mem_filter] at ha ⊢
  refine ⟨ha.1, fun C hC => ?_⟩
  obtain ⟨D, hDev⟩ := tc0Circuit_depth2_to_depth2Thr C
  have hs : s_min ≤ C.size - 1 := ha.2.2 D (by
    have hfun : D.eval = C.eval := funext hDev
    rwa [hfun])
  omega

open Classical in
/-- **Upgrade A2 Corollary — Unconditional `TC0Circuit 521 2` Gate-Count Floor (`30 ≤ C.size`):**
For at least `(p521_n - 1) / 2` (≥ 50%) of all `NIST P-521` generators, every completely
unrestricted depth-2 `TC0Circuit 521 2` computing `lsb(k)` on valid curve inputs requires
**`30 ≤ C.size`** total threshold gates. -/
theorem p521_generator_avg_tc0_depth2_ge_30_unconditional :
    (p521_n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod p521_n)).filter fun α =>
      ∀ (C : TC0Circuit 521 2),
        (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
          C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
            swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
        30 ≤ C.size).card :=
  card_filter_tc0_of_depth2Thr
    (Finset.univ.erase (0 : ZMod p521_n))
    (bitw := 521) (s_min := 29) (s_out := 30) (by decide) (by decide)
    (fun α => ∀ {s : ℕ} (C : Depth2MajCircuit 521 s),
      (∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
        C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
          swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val)) →
      280000000000000 < s ∧ 2 ^ 48 < s)
    (fun α f => ∀ q ∈ swValidSet (n := p521_n) p521_G_sw 262 259 0,
      f (splitLowBits 262 259 521 0 q.1 q.2) =
        swLsbAtGen (n := p521_n) p521_G_sw α (q.1.val + 2 ^ 262 * q.2.val))
    p521_generator_avg_maj_thr_and_signRank_unconditional.1

end UpgradeA2GeneratorAvgP521

/-! ## Section 2 (Upgrade B9a): Truncated Pólya–Vinogradov + Stepanov–Weil & 100% Unconditional Single-Key `isValidP521X` Exponential Circuit Floors -/

section UpgradeB9aSingleKeyP521

/-! ### 2.1 Sharp Truncated Pólya–Vinogradov + Stepanov–Weil Character-Sum Engine -/

private lemma inv_sin_le_inv_add_two_sevenths {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ Real.pi / 2) :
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

private lemma inv_nat_le_log_sub {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ)⁻¹ ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
  rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hlog
  have hsub : ((m - 1 : ℕ) : ℝ) / (m : ℝ) - 1 = -(m : ℝ)⁻¹ := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp [hm_pos.ne']; ring
  rw [hsub] at hlog
  linarith

private lemma sum_Icc_inv_nat_le_log_sub {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    ∑ m ∈ Finset.Icc (K + 1) N, (m : ℝ)⁻¹ ≤ Real.log (N : ℝ) - Real.log (K : ℝ) := by
  induction N, hKN using Nat.le_induction with
  | base =>
    have hemp : Finset.Icc (K + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, sub_self]
  | succ N hKN ih =>
    have hsplit : Finset.Icc (K + 1) (N + 1) = insert (N + 1) (Finset.Icc (K + 1) N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc (K + 1) N := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hstep := inv_nat_le_log_sub (m := N + 1) (by omega)
    have hsub1 : (N + 1 - 1 : ℕ) = N := by omega
    rw [hsub1] at hstep
    linarith

private lemma norm_sum_range_stdAddChar_le_inv_sin_local {p a : ℕ} [NeZero p] (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 1) (L : ℕ) :
    ‖∑ k ∈ Finset.range L, ZMod.stdAddChar ((k : ZMod p) * (a : ZMod p))‖ ≤
      (Real.sin (Real.pi * a / p))⁻¹ := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hap : (a : ℝ) < p := by exact_mod_cast (by omega : a < p)
  have hsin_pos : 0 < Real.sin (Real.pi * a / p) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos]))
  have hpow : ∑ k ∈ Finset.range L, ZMod.stdAddChar ((k : ZMod p) * (a : ZMod p)) =
      ∑ k ∈ Finset.range L, (ZMod.stdAddChar (a : ZMod p)) ^ k :=
    Finset.sum_congr rfl fun k _ => by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hea_ne : ZMod.stdAddChar (a : ZMod p) ≠ 1 := fun h1 => by
    rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h1
    have := Nat.le_of_dvd ha1 ((ZMod.natCast_eq_zero_iff a p).mp (ZMod.injective_stdAddChar h1))
    omega
  have hdenom : ‖ZMod.stdAddChar (a : ZMod p) - 1‖ = 2 * Real.sin (Real.pi * a / p) := by
    have hexp : ZMod.stdAddChar (a : ZMod p) =
        Complex.exp (Complex.I * ((2 * (Real.pi * a / p) : ℝ) : ℂ)) := by
      rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * (Real.pi * ↑a / ↑p) / 2 = Real.pi * ↑a / ↑p by ring,
      Real.norm_of_nonneg (mul_pos zero_lt_two hsin_pos).le]
  have hnorm1 : ‖ZMod.stdAddChar (a : ZMod p)‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [hpow, geom_sum_eq hea_ne, norm_div, hdenom]
  have hnum : ‖(ZMod.stdAddChar (a : ZMod p)) ^ L - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_pow, hnorm1, one_pow, norm_one]; norm_num)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hsin_pos.ne'])

/-- **Sharp Truncated Pólya–Vinogradov Nonzero-Frequency `L¹` Bound:**
For any odd prime `p ≥ 3`, interval `I = {0, ..., H - 1} ⊆ ZMod p` (`H ≤ p`), and ANY frequency
cutoff `1 ≤ K ≤ p / 2`:
`∑_{ξ ≠ 0} ‖indicatorFourierSum I ξ‖ ≤ 2 K H + (2/π) p (log(p/2) - log K) + p (π/7)`.
Choosing `K ≈ p / (π H)` replaces `p log p` by `(2/π) p log H + O(p)` (`> 2×` sharper on `P-521`!). -/
theorem sum_norm_indicatorFourierSum_fin_truncated_le {p H K : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hHp : H ≤ p) (hK1 : 1 ≤ K) (hKp : K ≤ p / 2) :
    ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
        ‖indicatorFourierSum ((Finset.range H).image (Nat.cast : ℕ → ZMod p)) ξ‖ ≤
      2 * (K : ℝ) * (H : ℝ) +
        (2 / Real.pi) * (p : ℝ) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        (p : ℝ) * (Real.pi / 7) := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  set I : Finset (ZMod p) := (Finset.range H).image (Nat.cast : ℕ → ZMod p)
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range H) := fun a ha b hb heq => by
    have ha' : a < p := lt_of_lt_of_le (Finset.mem_range.mp ha) hHp
    have hb' : b < p := lt_of_lt_of_le (Finset.mem_range.mp hb) hHp
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
  have hnorm_le_H : ∀ ξ : ZMod p, ‖indicatorFourierSum I ξ‖ ≤ (H : ℝ) := fun ξ => by
    rw [indicatorFourierSum, Finset.sum_image hinj]
    calc ‖∑ k ∈ Finset.range H, ZMod.stdAddChar (ξ * (k : ZMod p))‖
        ≤ ∑ k ∈ Finset.range H, ‖ZMod.stdAddChar (ξ * (k : ZMod p))‖ := norm_sum_le _ _
      _ = ∑ _k ∈ Finset.range H, (1 : ℝ) :=
          Finset.sum_congr rfl fun k _ => by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
      _ = (H : ℝ) := by simp
  have hnorm_le_sin : ∀ m : ℕ, 1 ≤ m → m ≤ p - 1 →
      ‖indicatorFourierSum I (m : ZMod p)‖ ≤ (Real.sin (Real.pi * m / p))⁻¹ := fun m hm1 hm2 => by
    rw [indicatorFourierSum, Finset.sum_image hinj]
    have hcomm : ∑ k ∈ Finset.range H, ZMod.stdAddChar ((m : ZMod p) * (k : ZMod p)) =
        ∑ k ∈ Finset.range H, ZMod.stdAddChar ((k : ZMod p) * (m : ZMod p)) :=
      Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    rw [hcomm]
    exact norm_sum_range_stdAddChar_le_inv_sin_local hm1 hm2 H
  have hsum_eq : ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I ξ‖ =
      ∑ m ∈ Finset.Icc 1 (p - 1), ‖indicatorFourierSum I (m : ZMod p)‖ := by
    refine Finset.sum_nbij (fun ξ : ZMod p => ξ.val) ?_ ?_ ?_ ?_
    · intro ξ hξ
      have hne : ξ ≠ 0 := Finset.ne_of_mem_erase hξ
      exact Finset.mem_Icc.mpr ⟨ZMod.val_pos.mpr hne, by have := ξ.val_lt; omega⟩
    · intro ξ₁ _ ξ₂ _ heq
      exact ZMod.val_injective p heq
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨(m : ZMod p), Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩), ?_⟩
      · have hval := ZMod.val_natCast_of_lt (by omega : m < p)
        rw [h0, ZMod.val_zero] at hval; omega
      · exact ZMod.val_natCast_of_lt (by omega : m < p)
    · intro ξ _
      rw [ZMod.natCast_zmod_val]
  rw [hsum_eq]
  let g : ℕ → ℝ := fun m => min (H : ℝ) (Real.sin (Real.pi * m / p))⁻¹
  have hle_g : ∑ m ∈ Finset.Icc 1 (p - 1), ‖indicatorFourierSum I (m : ZMod p)‖ ≤
      ∑ m ∈ Finset.Icc 1 (p - 1), g m :=
    Finset.sum_le_sum fun m hm => by
      have hm' := Finset.mem_Icc.mp hm
      exact le_min (hnorm_le_H (m : ZMod p)) (hnorm_le_sin m hm'.1 hm'.2)
  have hsp : Finset.Icc 1 (p - 1) = Finset.Icc 1 (p / 2) ∪ Finset.Icc (p / 2 + 1) (p - 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (p / 2)) (Finset.Icc (p / 2 + 1) (p - 1)) :=
    Finset.disjoint_left.mpr fun m h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
  have hup : ∑ m ∈ Finset.Icc (p / 2 + 1) (p - 1), g m ≤ ∑ m ∈ Finset.Icc 1 (p / 2), g m := by
    have hbij : ∑ m ∈ Finset.Icc (p / 2 + 1) (p - 1), g m =
        ∑ b ∈ Finset.Icc 1 (p - 1 - p / 2), g b := by
      refine Finset.sum_nbij (p - ·) (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
        (fun m₁ h₁ m₂ h₂ heq => by simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp at heq; omega)
        (fun b hb => ⟨p - b, by simp only [Finset.mem_coe, Finset.mem_Icc] at hb ⊢; omega, by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hb; dsimp; omega⟩)
        (fun m hm => by
          simp only [Finset.mem_Icc] at hm
          dsimp only [g]
          rw [show Real.pi * ((p - m : ℕ) : ℝ) / p = Real.pi - Real.pi * m / p by
            rw [Nat.cast_sub (by omega)]; field_simp, Real.sin_pi_sub])
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb => by simp only [Finset.mem_Icc] at hb ⊢; omega) fun b hb _ => ?_
    simp only [Finset.mem_Icc] at hb
    have hbp : (b : ℝ) ≤ p := Nat.cast_le.mpr (by omega)
    exact le_min (Nat.cast_nonneg H) (inv_nonneg.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos]))))
  have hspK : Finset.Icc 1 (p / 2) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (p / 2) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisjK : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (p / 2)) :=
    Finset.disjoint_left.mpr fun m h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
  have hlow1 : ∑ m ∈ Finset.Icc 1 K, g m ≤ (K : ℝ) * (H : ℝ) := by
    calc ∑ m ∈ Finset.Icc 1 K, g m
        ≤ ∑ _m ∈ Finset.Icc 1 K, (H : ℝ) := Finset.sum_le_sum fun m _ => min_le_left _ _
      _ = (K : ℝ) * (H : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hlow2 : ∑ m ∈ Finset.Icc (K + 1) (p / 2), g m ≤
      ((p : ℝ) / Real.pi) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        ((p / 2 : ℕ) : ℝ) * (Real.pi / 7) := by
    have hpt : ∀ m ∈ Finset.Icc (K + 1) (p / 2),
        g m ≤ ((p : ℝ) / Real.pi) * (m : ℝ)⁻¹ + Real.pi / 7 := fun m hm => by
      have hm' := Finset.mem_Icc.mp hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hx0 : 0 < Real.pi * m / p := by positivity
      have h2mp : 2 * (m : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * m ≤ p)
      have hxpi : Real.pi * m / p ≤ Real.pi / 2 :=
        (div_le_div_iff₀ hp_pos two_pos).mpr (by nlinarith [Real.pi_pos])
      have hinv := inv_sin_le_inv_add_two_sevenths hx0 hxpi
      have h1 : (Real.sin (Real.pi * m / p))⁻¹ = 1 / Real.sin (Real.pi * m / p) := by rw [one_div]
      have h2 : 1 / (Real.pi * m / p) = ((p : ℝ) / Real.pi) * (m : ℝ)⁻¹ := by
        field_simp [Real.pi_ne_zero, hp_pos.ne', hm_pos.ne']
      have h3 : (2 / 7 : ℝ) * (Real.pi * m / p) ≤ Real.pi / 7 := by nlinarith
      exact (min_le_right _ _).trans (by rw [h1]; linarith)
    calc ∑ m ∈ Finset.Icc (K + 1) (p / 2), g m
        ≤ ∑ m ∈ Finset.Icc (K + 1) (p / 2), (((p : ℝ) / Real.pi) * (m : ℝ)⁻¹ + Real.pi / 7) :=
          Finset.sum_le_sum hpt
      _ = ((p : ℝ) / Real.pi) * (∑ m ∈ Finset.Icc (K + 1) (p / 2), (m : ℝ)⁻¹) +
            ((Finset.Icc (K + 1) (p / 2)).card : ℝ) * (Real.pi / 7) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((p : ℝ) / Real.pi) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
            ((p / 2 : ℕ) : ℝ) * (Real.pi / 7) := by
          have hlog := sum_Icc_inv_nat_le_log_sub hK1 hKp
          have hcard : ((Finset.Icc (K + 1) (p / 2)).card : ℝ) ≤ ((p / 2 : ℕ) : ℝ) := by
            have : (Finset.Icc (K + 1) (p / 2)).card ≤ p / 2 := by rw [Nat.card_Icc]; omega
            exact_mod_cast this
          have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (p : ℝ) / Real.pi)
          have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ Real.pi / 7)
          linarith
  have h2half : 2 * ((p / 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.mul_div_le p 2
  have hpi7_nn : 0 ≤ Real.pi / 7 := by positivity
  have hhalf_all : ∑ m ∈ Finset.Icc 1 (p / 2), g m ≤
      (K : ℝ) * (H : ℝ) + ((p : ℝ) / Real.pi) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        ((p / 2 : ℕ) : ℝ) * (Real.pi / 7) := by
    rw [hspK, Finset.sum_union hdisjK]; linarith
  have htotal : ∑ m ∈ Finset.Icc 1 (p - 1), g m ≤ 2 * ∑ m ∈ Finset.Icc 1 (p / 2), g m := by
    rw [hsp, Finset.sum_union hdisj]; linarith
  calc ∑ m ∈ Finset.Icc 1 (p - 1), ‖indicatorFourierSum I (m : ZMod p)‖
      ≤ ∑ m ∈ Finset.Icc 1 (p - 1), g m := hle_g
    _ ≤ 2 * ∑ m ∈ Finset.Icc 1 (p / 2), g m := htotal
    _ ≤ 2 * ((K : ℝ) * (H : ℝ) +
          ((p : ℝ) / Real.pi) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
          ((p / 2 : ℕ) : ℝ) * (Real.pi / 7)) := by linarith
    _ = 2 * (K : ℝ) * (H : ℝ) +
          (2 / Real.pi) * (p : ℝ) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
          (2 * ((p / 2 : ℕ) : ℝ)) * (Real.pi / 7) := by ring
    _ ≤ 2 * (K : ℝ) * (H : ℝ) +
          (2 / Real.pi) * (p : ℝ) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
          (p : ℝ) * (Real.pi / 7) := by
          have := mul_le_mul_of_nonneg_right h2half hpi7_nn; linarith

/-- **Unconditional Sharp Truncated Weil–Pólya–Vinogradov Character-Sum Bound on Any Shifted Interval
`s₀ + {0, ..., H - 1} ⊆ ZMod p`:**
Combines `WeilCharSumEngine.fourier_sum_subset_eq`, `WeilCharSumEngine.norm_sum_quadraticChar_eval_mul_stdAddChar_le`,
and `sum_norm_indicatorFourierSum_fin_truncated_le` for ANY odd prime `p ≥ 3`, monic non-square
polynomial `f : (ZMod p)[X]`, arbitrary shift `s₀ : ZMod p`, interval length `H ≤ p`, and
frequency cutoff `1 ≤ K ≤ p / 2`. -/
theorem abs_sum_fin_shift_quadraticChar_eval_truncated_le {p H K : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f)
    (s₀ : ZMod p) (hHp : H ≤ p) (hK1 : 1 ≤ K) (hKp : K ≤ p / 2) :
    |∑ u : Fin H, (quadraticChar (ZMod p) (f.eval ((u.val : ZMod p) + s₀)) : ℝ)| ≤
      ((H : ℝ) / (p : ℝ)) * ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p +
      ((2 * (K : ℝ) * (H : ℝ) / (p : ℝ) +
        (2 / Real.pi) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        Real.pi / 7) * (f.natDegree : ℝ)) * Real.sqrt p := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  set I₀ : Finset (ZMod p) := (Finset.range H).image (Nat.cast : ℕ → ZMod p)
  set I : Finset (ZMod p) := (Finset.range H).image (fun k : ℕ => (k : ZMod p) + s₀)
  have hinj₀ : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range H) := fun a ha b hb heq => by
    have ha' : a < p := lt_of_lt_of_le (Finset.mem_range.mp ha) hHp
    have hb' : b < p := lt_of_lt_of_le (Finset.mem_range.mp hb) hHp
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
  have hinj : Set.InjOn (fun k : ℕ => (k : ZMod p) + s₀) (Finset.range H) :=
    fun a ha b hb heq => hinj₀ ha hb (add_right_cancel heq)
  have hI_card : I.card = H := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hnorm_shift : ∀ ξ : ZMod p, ‖indicatorFourierSum I ξ‖ = ‖indicatorFourierSum I₀ ξ‖ := fun ξ => by
    unfold indicatorFourierSum
    rw [Finset.sum_image hinj, Finset.sum_image hinj₀]
    have hmul : ∑ k ∈ Finset.range H, (ZMod.stdAddChar (ξ * ((k : ZMod p) + s₀)) : ℂ) =
        (ZMod.stdAddChar (ξ * s₀) : ℂ) * ∑ k ∈ Finset.range H, (ZMod.stdAddChar (ξ * (k : ZMod p)) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_add, AddChar.map_add_eq_mul, mul_comm]
    rw [hmul, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
  have hsum_eq : (∑ u : Fin H, (quadraticChar (ZMod p) (f.eval ((u.val : ZMod p) + s₀)) : ℝ)) =
      ∑ x ∈ I, (quadraticChar (ZMod p) (f.eval x) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun u => (quadraticChar (ZMod p) (f.eval ((u : ZMod p) + s₀)) : ℝ)) H,
      Finset.sum_image hinj]
  rw [hsum_eq]
  let g : ZMod p → ℂ := fun x => (quadraticChar (ZMod p) (f.eval x) : ℂ)
  have hreal : |∑ x ∈ I, (quadraticChar (ZMod p) (f.eval x) : ℝ)| = ‖∑ x ∈ I, g x‖ := by
    rw [show (∑ x ∈ I, g x) = ((∑ x ∈ I, (quadraticChar (ZMod p) (f.eval x) : ℝ) : ℝ) : ℂ) by
          push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hreal]
  have hinv := WeilCharSumEngine.fourier_sum_subset_eq (f := g) I
  have h0_bound : ‖indicatorFourierSum I (-0) * ∑ x : ZMod p, g x * (ZMod.stdAddChar (0 * x) : ℂ)‖ ≤
      (H : ℝ) * (((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p) := by
    rw [neg_zero, indicatorFourierSum_zero, hI_card, norm_mul, Complex.norm_natCast]
    have hsum0 : ∑ x : ZMod p, g x * (ZMod.stdAddChar (0 * x) : ℂ) = ∑ x : ZMod p, g x :=
      Finset.sum_congr rfl fun x _ => by simp
    rw [hsum0]
    exact mul_le_mul_of_nonneg_left (norm_sum_quadraticChar_eval_le hp3 hf hnsq) (Nat.cast_nonneg H)
  have hne_bound : ‖∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
        indicatorFourierSum I (-ξ) * ∑ x : ZMod p, g x * (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤
      (∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I₀ ξ‖) *
        ((f.natDegree : ℝ) * Real.sqrt p) := by
    calc ‖∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
            indicatorFourierSum I (-ξ) * ∑ x : ZMod p, g x * (ZMod.stdAddChar (ξ * x) : ℂ)‖
        ≤ ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
            ‖indicatorFourierSum I (-ξ) * ∑ x : ZMod p, g x * (ZMod.stdAddChar (ξ * x) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
            ‖indicatorFourierSum I (-ξ)‖ * ((f.natDegree : ℝ) * Real.sqrt p) := by
          refine Finset.sum_le_sum fun ξ hξ => ?_
          rw [norm_mul]
          have hξ0 : ξ ≠ 0 := Finset.ne_of_mem_erase hξ
          have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le hp3 hf hnsq ξ
          simp only [hξ0, ↓reduceIte] at hw
          exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ = (∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I₀ (-ξ)‖) *
            ((f.natDegree : ℝ) * Real.sqrt p) := by
          simp_rw [hnorm_shift, ← Finset.sum_mul]
      _ = (∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I₀ ξ‖) *
            ((f.natDegree : ℝ) * Real.sqrt p) := by
          congr 1
          refine Finset.sum_nbij (fun ξ : ZMod p => -ξ) ?_ ?_ ?_ ?_
          · intro ξ hξ; exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.ne_of_mem_erase hξ), Finset.mem_univ _⟩
          · intro ξ₁ _ ξ₂ _ h; exact neg_inj.mp h
          · intro η hη
            exact ⟨-η, Finset.mem_coe.mpr (Finset.mem_erase.mpr
              ⟨neg_ne_zero.mpr (Finset.ne_of_mem_erase (Finset.mem_coe.mp hη)), Finset.mem_univ _⟩), neg_neg η⟩
          · intro _ _; rfl
  have hmul_p : (p : ℝ) * ‖∑ x ∈ I, g x‖ ≤
      (H : ℝ) * (((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p) +
      (2 * (K : ℝ) * (H : ℝ) +
        (2 / Real.pi) * (p : ℝ) * (Real.log ((p / 2 : ℕ) : ℝ) - Real.log (K : ℝ)) +
        (p : ℝ) * (Real.pi / 7)) * ((f.natDegree : ℝ) * Real.sqrt p) := by
    have hnorm_p : (p : ℝ) * ‖∑ x ∈ I, g x‖ = ‖(p : ℂ) * ∑ x ∈ I, g x‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [hnorm_p, hinv, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have htri := norm_add_le
      (indicatorFourierSum I (-0) * ∑ x : ZMod p, g x * (ZMod.stdAddChar (0 * x) : ℂ))
      (∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
        indicatorFourierSum I (-ξ) * ∑ x : ZMod p, g x * (ZMod.stdAddChar (ξ * x) : ℂ))
    have hL1 := sum_norm_indicatorFourierSum_fin_truncated_le (p := p) (H := H) (K := K) hp3 hHp hK1 hKp
    have hL1_mul := mul_le_mul_of_nonneg_right hL1 (by positivity : (0 : ℝ) ≤ (f.natDegree : ℝ) * Real.sqrt p)
    dsimp only [I₀] at hne_bound
    exact htri.trans (add_le_add h0_bound (hne_bound.trans hL1_mul))
  have hdiv := (le_div_iff₀' hp_pos).mpr hmul_p
  refine hdiv.trans_eq ?_
  field_simp [hp_pos.ne']

/-! ### 2.2 Single-Key `isValidP521X` Predicate, Gram-Matrix Bounds, and Unconditional Exponential Floors -/

/-- Valid affine `x`-coordinate predicate for literal `NIST P-521`
(`y² = x³ - 3x + p521_b (mod 2^521 - 1)`) on `ℕ`. -/
noncomputable def isValidP521XNat (x : ℕ) : Bool :=
  @decide (x < p521_p ∧ ∃ y : ZMod p521_p,
    y ^ 2 = (x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (x : ZMod p521_p) + (p521_b : ZMod p521_p))
    (Classical.propDecidable _)

/-- 521-bit Boolean predicate `isValidP521XBool` for single-key `NIST P-521` `x`-coordinate
membership on `Cube 521`. -/
noncomputable def isValidP521XBool (xb : Cube 521) : Bool :=
  isValidP521XNat (decodeNat xb)

/-- Sign matrix of `isValidP521XBool` across the low-bits split
`(u : Fin (2^a), v : Fin (2^bSplit))`. -/
noncomputable def p521SplitSignMatrix (a bSplit : ℕ) :
    Matrix (Fin (2 ^ a)) (Fin (2 ^ bSplit)) ℝ :=
  boolSignMatrix (fun u v => isValidP521XBool (splitLowBits a bSplit 521 0 u v))

/-- Full `(2^a) × (2^b)` product grid with the top-right corner `(2^a - 1, 2^b - 1)` removed. -/
@[irreducible] def boxEraseCorner (a b : ℕ) : Finset (Fin (2 ^ a) × Fin (2 ^ b)) :=
  Finset.univ.erase (⟨2 ^ a - 1, Nat.sub_lt (Nat.two_pow_pos a) zero_lt_one⟩,
    ⟨2 ^ b - 1, Nat.sub_lt (Nat.two_pow_pos b) zero_lt_one⟩)

private theorem boxEraseCorner_card (a b : ℕ) : (boxEraseCorner a b).card = 2 ^ (a + b) - 1 := by
  unfold boxEraseCorner
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, ← pow_add]

private theorem boxEraseCorner_mem_iff (a b : ℕ) (q : Fin (2 ^ a) × Fin (2 ^ b)) :
    q ∈ boxEraseCorner a b ↔ q.1.val + 2 ^ a * q.2.val < 2 ^ (a + b) - 1 := by
  unfold boxEraseCorner
  rw [Finset.mem_erase]
  have hu : q.1.val ≤ 2 ^ a - 1 := Nat.le_pred_of_lt q.1.isLt
  have hv : q.2.val ≤ 2 ^ b - 1 := Nat.le_pred_of_lt q.2.isLt
  have hmax : (2 ^ a - 1) + 2 ^ a * (2 ^ b - 1) = 2 ^ (a + b) - 1 := by
    have hpow : 2 ^ a * 2 ^ b = 2 ^ (a + b) := by rw [← pow_add]
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ (a + b) := Nat.one_le_two_pow
    zify [h1, h2, h3]
    have hpowZ : (2 : ℤ) ^ a * (2 : ℤ) ^ b = (2 : ℤ) ^ (a + b) := by exact_mod_cast hpow
    linarith
  constructor
  · rintro ⟨hne, _⟩
    by_contra hge
    have heq_val : q.1.val + 2 ^ a * q.2.val = 2 ^ (a + b) - 1 := by
      have hle : q.1.val + 2 ^ a * q.2.val ≤ (2 ^ a - 1) + 2 ^ a * (2 ^ b - 1) :=
        Nat.add_le_add hu (Nat.mul_le_mul_left _ hv)
      omega
    have hv_eq : q.2.val = 2 ^ b - 1 := by
      by_contra hvn
      have hv' : q.2.val + 1 ≤ 2 ^ b - 1 := by omega
      have hmul : 2 ^ a * (q.2.val + 1) ≤ 2 ^ a * (2 ^ b - 1) := Nat.mul_le_mul_left _ hv'
      have hu_lt : q.1.val < 2 ^ a := q.1.isLt
      have : q.1.val + 2 ^ a * q.2.val < 2 ^ a * (q.2.val + 1) := by ring_nf; omega
      omega
    have hu_eq : q.1.val = 2 ^ a - 1 := by rw [hv_eq] at heq_val; omega
    exact hne (Prod.ext (Fin.ext hu_eq) (Fin.ext hv_eq))
  · intro hlt
    refine ⟨fun heq => ?_, Finset.mem_univ _⟩
    have h1 : q.1.val = 2 ^ a - 1 := congrArg (fun x => x.1.val) heq
    have h2 : q.2.val = 2 ^ b - 1 := congrArg (fun x => x.2.val) heq
    rw [h1, h2, hmax] at hlt
    omega

/-- The exact valid domain `V ⊆ Fin (2^396) × Fin (2^125)` consisting of all `2^521 - 1 = p521_p`
field inputs `x = u + 2^396 * v < p521_p` (omitting ONLY the single corner `(2^396 - 1, 2^125 - 1)`
where `x = p521_p`). -/
@[irreducible] def p521ValidBox396_125 : Finset (Fin (2 ^ 396) × Fin (2 ^ 125)) :=
  boxEraseCorner 396 125

private theorem p521ValidBox396_125_card : p521ValidBox396_125.card = p521_p := by
  rw [p521ValidBox396_125, boxEraseCorner_card]
  unfold p521_p
  rw [show 396 + 125 = 521 by decide]

private theorem p521ValidBox396_125_mem_iff (q : Fin (2 ^ 396) × Fin (2 ^ 125)) :
    q ∈ p521ValidBox396_125 ↔ q.1.val + 2 ^ 396 * q.2.val < p521_p := by
  rw [p521ValidBox396_125, boxEraseCorner_mem_iff]
  unfold p521_p
  rw [show 396 + 125 = 521 by decide]

private theorem isValidP521XNat_eq_true_iff (x : ℕ) :
    isValidP521XNat x = true ↔
      x < p521_p ∧ ∃ y : ZMod p521_p,
        y ^ 2 = (x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (x : ZMod p521_p) + (p521_b : ZMod p521_p) := by
  unfold isValidP521XNat
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private theorem p521_boolSign_eq_neg_quadChar {x : ℕ} (hx : x < p521_p) :
    (boolSign (isValidP521XNat x) : ℝ) =
      -(quadraticChar (ZMod p521_p)
        ((x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (x : ZMod p521_p) + (p521_b : ZMod p521_p)) : ℝ) := by
  have hz := p521_cubic_ne_zero (x : ZMod p521_p)
  cases h : isValidP521XNat x
  · have hnot : ¬ IsSquare
        ((x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (x : ZMod p521_p) + (p521_b : ZMod p521_p)) := by
      rintro ⟨y, hy⟩
      have ht := (isValidP521XNat_eq_true_iff x).mpr ⟨hx, y, by rw [sq, ← hy]⟩
      rw [h] at ht; exact Bool.noConfusion ht
    have hq := quadraticChar_neg_one_iff_not_isSquare.mpr hnot
    rw [hq]; norm_num [boolSign]
  · obtain ⟨_, y, hy⟩ := (isValidP521XNat_eq_true_iff x).mp h
    have hsq : IsSquare
        ((x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (x : ZMod p521_p) + (p521_b : ZMod p521_p)) :=
      ⟨y, by rw [← sq, hy]⟩
    have hq : quadraticChar (ZMod p521_p)
        ((x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (x : ZMod p521_p) + (p521_b : ZMod p521_p)) = 1 := by
      rw [quadraticChar_apply, quadraticCharFun, ite_eq_right hz, ite_eq_left hsq]
    rw [hq]; norm_num [boolSign]

private theorem p521_pair_quadChar_sum_396_le {s₁ s₂ : ZMod p521_p} (hs : s₁ ≠ s₂) :
    |∑ u : Fin (2 ^ 396),
      (quadraticChar (ZMod p521_p)
        (((u.val : ZMod p521_p) + s₁) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₁) +
          (p521_b : ZMod p521_p)) : ℝ) *
      (quadraticChar (ZMod p521_p)
        (((u.val : ZMod p521_p) + s₂) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₂) +
          (p521_b : ZMod p521_p)) : ℝ)| ≤
      (1494.9 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
  have hp5 : 5 ≤ p521_p := by norm_num [p521_p]
  have hp3 : 3 ≤ p521_p := by omega
  have hH : 2 ^ 396 ≤ p521_p := by norm_num [p521_p]
  have hK1 : 1 ≤ 2 ^ 123 := Nat.one_le_two_pow
  have hKp : 2 ^ 123 ≤ p521_p / 2 := by norm_num [p521_p]
  have hc_ne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hs.symm
  obtain ⟨hmon, hdeg, hnsq⟩ := FixedGenWeilTransferFloor.weierstrass_cubic_shift_not_isSquare
    hp5 (-3 : ZMod p521_p) (p521_b : ZMod p521_p) hc_ne
  set f₁ : (ZMod p521_p)[X] :=
    Polynomial.X ^ 3 + Polynomial.C (-3 : ZMod p521_p) * Polynomial.X + Polynomial.C (p521_b : ZMod p521_p)
  set f₂ : (ZMod p521_p)[X] :=
    (Polynomial.X + Polynomial.C (s₂ - s₁)) ^ 3 +
      Polynomial.C (-3 : ZMod p521_p) * (Polynomial.X + Polynomial.C (s₂ - s₁)) +
      Polynomial.C (p521_b : ZMod p521_p)
  have hb := abs_sum_fin_shift_quadraticChar_eval_truncated_le (p := p521_p) (H := 2 ^ 396) (K := 2 ^ 123)
    hp3 hmon hnsq s₁ hH hK1 hKp
  rw [hdeg] at hb
  have heq : ∀ u : Fin (2 ^ 396),
      (quadraticChar (ZMod p521_p) ((f₁ * f₂).eval ((u.val : ZMod p521_p) + s₁)) : ℝ) =
      (quadraticChar (ZMod p521_p)
        (((u.val : ZMod p521_p) + s₁) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₁) +
          (p521_b : ZMod p521_p)) : ℝ) *
      (quadraticChar (ZMod p521_p)
        (((u.val : ZMod p521_p) + s₂) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₂) +
          (p521_b : ZMod p521_p)) : ℝ) := fun u => by
    have hshift : ((u.val : ZMod p521_p) + s₁) + (s₂ - s₁) = (u.val : ZMod p521_p) + s₂ := by ring
    simp only [f₁, f₂, Polynomial.eval_mul, map_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Int.cast_mul, hshift]
  simp_rw [heq] at hb
  have hp_pos : (0 : ℝ) < (p521_p : ℝ) := Nat.cast_pos.mpr p521_p_prime.pos
  have hsqrt_le : Real.sqrt (p521_p : ℝ) ≤ (1.4143 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hp_lt : (p521_p : ℝ) ≤ (2 : ℝ) ^ (521 : ℕ) := by
      have : p521_p ≤ 2 ^ 521 := by norm_num [p521_p]
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (521 : ℕ) = 2 * ((2 : ℝ) ^ (260 : ℕ)) ^ 2 := by
      rw [← pow_mul, show (521 : ℕ) = 1 + 260 * 2 by decide, pow_add, pow_one]
    have hsq : ((1.4143 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) ^ 2 = (1.4143 ^ 2 : ℝ) * ((2 : ℝ) ^ (260 : ℕ)) ^ 2 := by ring
    rw [hsq]
    have hmul := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ (1.4143 : ℝ) ^ 2)
      (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (260 : ℕ)) ^ 2)
    linarith
  have hterm0 : ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) * ((6 - 1 : ℕ) : ℝ) ≤ (0.0001 : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp_pos]
    have hnat : 5 * 2 ^ 396 * 10000 ≤ p521_p := by norm_num [p521_p]
    have hR : ((5 * 2 ^ 396 * 10000 : ℕ) : ℝ) ≤ (p521_p : ℝ) := by exact_mod_cast hnat
    have h5 : ((6 - 1 : ℕ) : ℝ) = 5 := by norm_num
    rw [h5]; push_cast at hR ⊢; linarith
  have hterm1 : 2 * ((2 ^ 123 : ℕ) : ℝ) * ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) ≤ (0.5001 : ℝ) := by
    rw [div_le_iff₀ hp_pos]
    have hnat : 2 * 2 ^ 123 * 2 ^ 396 * 10000 ≤ 5001 * p521_p := by norm_num [p521_p]
    have hR : ((2 * 2 ^ 123 * 2 ^ 396 * 10000 : ℕ) : ℝ) ≤ ((5001 * p521_p : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR ⊢; linarith
  have hlog_diff : Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ) ≤
      (397 : ℝ) * (0.6931471808 : ℝ) := by
    have hhalf_pos : (0 : ℝ) < ((p521_p / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by norm_num [p521_p])
    have hhalf_le : ((p521_p / 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (520 : ℕ) := by
      have : p521_p / 2 ≤ 2 ^ 520 := by norm_num [p521_p]
      exact_mod_cast this
    have hlog1 : Real.log ((p521_p / 2 : ℕ) : ℝ) ≤ (520 : ℝ) * Real.log 2 := by
      calc Real.log ((p521_p / 2 : ℕ) : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (520 : ℕ)) := Real.log_le_log hhalf_pos hhalf_le
        _ = (520 : ℝ) * Real.log 2 := Real.log_pow 2 520
    have hlog2 : Real.log ((2 ^ 123 : ℕ) : ℝ) = (123 : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
    have hln2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    calc Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ)
        ≤ (520 : ℝ) * Real.log 2 - (123 : ℝ) * Real.log 2 := by rw [hlog2]; linarith only [hlog1]
      _ = (397 : ℝ) * Real.log 2 := by ring
      _ ≤ (397 : ℝ) * (0.6931471808 : ℝ) := by linarith only [hln2]
  have hterm2 : (2 / Real.pi) * (Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ)) ≤
      (175.19 : ℝ) := by
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have h2pi : 2 / Real.pi ≤ 2 / 3.1415 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    have hdiff_nn : 0 ≤ Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ) := by
      have hle : ((2 ^ 123 : ℕ) : ℝ) ≤ ((p521_p / 2 : ℕ) : ℝ) := by exact_mod_cast hKp
      linarith [Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ 123 : ℕ) : ℝ)) hle]
    calc (2 / Real.pi) * (Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ))
        ≤ (2 / 3.1415 : ℝ) * ((397 : ℝ) * (0.6931471808 : ℝ)) :=
          mul_le_mul h2pi hlog_diff hdiff_nn (by norm_num)
      _ ≤ 175.19 := by norm_num
  have hterm3 : Real.pi / 7 ≤ (0.45 : ℝ) := by linarith [Real.pi_lt_d4]
  have hcoef : ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) * ((6 - 1 : ℕ) : ℝ) +
      (2 * ((2 ^ 123 : ℕ) : ℝ) * ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) +
        (2 / Real.pi) * (Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ)) +
        Real.pi / 7) * ((6 : ℕ) : ℝ) ≤ (1056.85 : ℝ) := by
    have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
    rw [h6]; linarith
  have hcomb : ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) * ((6 - 1 : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) +
      ((2 * ((2 ^ 123 : ℕ) : ℝ) * ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) +
        (2 / Real.pi) * (Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ)) +
        Real.pi / 7) * ((6 : ℕ) : ℝ)) * Real.sqrt (p521_p : ℝ) =
      (((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) * ((6 - 1 : ℕ) : ℝ) +
        (2 * ((2 ^ 123 : ℕ) : ℝ) * ((2 ^ 396 : ℕ) : ℝ) / (p521_p : ℝ) +
          (2 / Real.pi) * (Real.log ((p521_p / 2 : ℕ) : ℝ) - Real.log ((2 ^ 123 : ℕ) : ℝ)) +
          Real.pi / 7) * ((6 : ℕ) : ℝ)) * Real.sqrt (p521_p : ℝ) := by ring
  rw [hcomb] at hb
  calc |∑ u : Fin (2 ^ 396),
          (quadraticChar (ZMod p521_p)
            (((u.val : ZMod p521_p) + s₁) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₁) +
              (p521_b : ZMod p521_p)) : ℝ) *
          (quadraticChar (ZMod p521_p)
            (((u.val : ZMod p521_p) + s₂) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₂) +
              (p521_b : ZMod p521_p)) : ℝ)|
      ≤ (1056.85 : ℝ) * ((1.4143 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) :=
        hb.trans (mul_le_mul hcoef hsqrt_le (Real.sqrt_nonneg _) (by norm_num))
    _ ≤ (1494.9 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private lemma sum_ite_eq_const_fin {N : ℕ} (c₀ : Fin N) (val : ℝ) :
    ∑ u : Fin N, (if u = c₀ then val else 0) = val := by
  rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]

private lemma abs_le_of_abs_sub_le {a b d B : ℝ} (h1 : |a - b| ≤ d) (h2 : |b| ≤ B) :
    |a| ≤ d + B := by
  calc |a| = |(a - b) + b| := by ring_nf
    _ ≤ |a - b| + |b| := abs_add_le _ _
    _ ≤ d + B := add_le_add h1 h2

private theorem hasOpNormLe_of_gram_offdiag_fin {a b : ℕ}
    (M : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ) (off : ℝ) (hoff : 0 ≤ off)
    (hdiag : ∀ u v, M u v * M u v ≤ 1)
    (hoff_bd : ∀ v₁ v₂ : Fin (2 ^ b), v₁ ≠ v₂ → |∑ u : Fin (2 ^ a), M u v₁ * M u v₂| ≤ off) :
    HasOpNormLe M (Real.sqrt ((2 : ℝ) ^ a + ((2 ^ b - 1 : ℕ) : ℝ) * off)) := by
  refine FixedGenWeilTransferFloor.hasOpNormLe_of_gram_gershgorin M
    ((2 : ℝ) ^ a) (((2 ^ b - 1 : ℕ) : ℝ) * off) (by positivity) ?_ ?_
  · intro v
    calc ∑ u : Fin (2 ^ a), M u v * M u v
        ≤ ∑ _u : Fin (2 ^ a), (1 : ℝ) := Finset.sum_le_sum fun u _ => hdiag u v
      _ = (2 : ℝ) ^ a := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · intro v₁
    have hcard : (Finset.univ.erase v₁).card = 2 ^ b - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_fin]
    calc ∑ v₂ ∈ Finset.univ.erase v₁, |∑ u : Fin (2 ^ a), M u v₁ * M u v₂|
        ≤ ∑ _v₂ ∈ Finset.univ.erase v₁, off :=
          Finset.sum_le_sum fun v₂ hv₂ => hoff_bd v₁ v₂ (Finset.mem_erase.mp hv₂).1.symm
      _ = ((2 ^ b - 1 : ℕ) : ℝ) * off := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

private lemma split_idx_lt_two_pow_add {a b : ℕ} (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) :
    u.val + 2 ^ a * v.val < 2 ^ (a + b) := by
  rw [pow_add]
  have hu := u.isLt
  have hv := v.isLt
  have h1 : 2 ^ a * (v.val + 1) ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_left _ hv
  have h2 : 2 ^ a * (v.val + 1) = 2 ^ a * v.val + 2 ^ a := Nat.mul_succ _ _
  omega

private theorem p521_gram_offdiag_total_le {bSplit : ℕ} (hb : bSplit ≤ 125)
    (v₁ v₂ : Fin (2 ^ bSplit)) (hne : v₁ ≠ v₂) :
    |∑ u : Fin (2 ^ 396),
      p521SplitSignMatrix 396 bSplit u v₁ * p521SplitSignMatrix 396 bSplit u v₂| ≤
      (1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
  classical
  have hpow_le : 2 ^ (396 + bSplit) ≤ 2 ^ 521 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt_521 : ∀ (u : Fin (2 ^ 396)) (v : Fin (2 ^ bSplit)), u.val + 2 ^ 396 * v.val < 2 ^ 521 :=
    fun u v => (split_idx_lt_two_pow_add u v).trans_le hpow_le
  let s₁ : ZMod p521_p := ((2 ^ 396 * v₁.val : ℕ) : ZMod p521_p)
  let s₂ : ZMod p521_p := ((2 ^ 396 * v₂.val : ℕ) : ZMod p521_p)
  have hs_lt : ∀ v : Fin (2 ^ bSplit), 2 ^ 396 * v.val < p521_p := fun v => by
    have h1 : 2 ^ 396 * v.val ≤ 2 ^ 396 * (2 ^ 125 - 1) := by
      have hv1 : v.val ≤ 2 ^ 125 - 1 := by
        have hvlt := v.isLt
        have hpow : 2 ^ bSplit ≤ 2 ^ 125 := Nat.pow_le_pow_right (by decide) hb
        omega
      exact Nat.mul_le_mul_left _ hv1
    have h2 : 2 ^ 396 * (2 ^ 125 - 1) < p521_p := by norm_num [p521_p]
    exact lt_of_le_of_lt h1 h2
  have hs_ne : s₁ ≠ s₂ := fun heq => by
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hs_lt v₁), ZMod.val_natCast_of_lt (hs_lt v₂)] at hval
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 396) hval))
  let M : Fin (2 ^ 396) → ℝ := fun u =>
    p521SplitSignMatrix 396 bSplit u v₁ * p521SplitSignMatrix 396 bSplit u v₂
  let L : Fin (2 ^ 396) → ℝ := fun u =>
    (quadraticChar (ZMod p521_p)
      (((u.val : ZMod p521_p) + s₁) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₁) +
        (p521_b : ZMod p521_p)) : ℝ) *
    (quadraticChar (ZMod p521_p)
      (((u.val : ZMod p521_p) + s₂) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₂) +
        (p521_b : ZMod p521_p)) : ℝ)
  let c₀ : Fin (2 ^ 396) := ⟨2 ^ 396 - 1, Nat.sub_lt (Nat.two_pow_pos 396) zero_lt_one⟩
  have hdiff_pt : ∀ u : Fin (2 ^ 396), |M u - L u| ≤ if u = c₀ then (2 : ℝ) else 0 := fun u => by
    have hdecode : ∀ v : Fin (2 ^ bSplit),
        p521SplitSignMatrix 396 bSplit u v = (boolSign (isValidP521XNat (u.val + 2 ^ 396 * v.val)) : ℝ) := fun v => by
      unfold p521SplitSignMatrix boolSignMatrix isValidP521XBool splitLowBits
      simp only [Matrix.of_apply, mul_zero, add_zero]
      rw [decodeNat_encodeNat 521 _ (hlt_521 u v)]
    by_cases hmem : u = c₀
    · simp only [hmem, ↓reduceIte]
      have hM1 : |M c₀| ≤ 1 := by
        dsimp only [M, p521SplitSignMatrix]
        rw [abs_mul, (isSignMatrix_boolSignMatrix _).abs_eq_one,
          (isSignMatrix_boolSignMatrix _).abs_eq_one, mul_one]
      have hL1 : |L c₀| ≤ 1 := by
        dsimp only [L]; rw [abs_mul]
        have hq : ∀ z : ZMod p521_p, |(quadraticChar (ZMod p521_p) z : ℝ)| ≤ 1 := fun z => by
          by_cases hz : z = 0
          · rw [hz, MulChar.map_zero]; norm_num
          · rcases quadraticChar_dichotomy hz with h1 | hm1
            · rw [h1]; norm_num
            · rw [hm1]; norm_num
        exact (mul_le_mul (hq _) (hq _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      calc |M c₀ - L c₀| ≤ |M c₀| + |L c₀| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hM1 hL1
        _ = 2 := by norm_num
    · simp only [hmem, ↓reduceIte]
      have hu_lt_max : u.val < 2 ^ 396 - 1 := by
        have hu1 := u.isLt
        by_contra hge
        exact hmem (Fin.ext (by dsimp [c₀]; omega))
      have hlt_p : ∀ v : Fin (2 ^ bSplit), u.val + 2 ^ 396 * v.val < p521_p := fun v => by
        have hv1 : v.val ≤ 2 ^ 125 - 1 := by
          have hvlt := v.isLt; have hpow : 2 ^ bSplit ≤ 2 ^ 125 := Nat.pow_le_pow_right (by decide) hb; omega
        have hmul : 2 ^ 396 * v.val ≤ 2 ^ 396 * (2 ^ 125 - 1) := Nat.mul_le_mul_left _ hv1
        have hsum : (2 ^ 396 - 1) + 2 ^ 396 * (2 ^ 125 - 1) = p521_p := by norm_num [p521_p]
        omega
      have hEq : M u = L u := by
        dsimp only [M, L]
        rw [hdecode v₁, hdecode v₂,
          p521_boolSign_eq_neg_quadChar (hlt_p v₁),
          p521_boolSign_eq_neg_quadChar (hlt_p v₂), neg_mul_neg]
        simp [s₁, s₂, Nat.cast_add, Nat.cast_mul]
      rw [hEq, sub_self, abs_zero]
  have hdiff_sum : |∑ u : Fin (2 ^ 396), M u - ∑ u : Fin (2 ^ 396), L u| ≤ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ u : Fin (2 ^ 396), (M u - L u)|
        ≤ ∑ u : Fin (2 ^ 396), |M u - L u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : Fin (2 ^ 396), (if u = c₀ then (2 : ℝ) else 0) :=
          Finset.sum_le_sum fun u _ => hdiff_pt u
      _ = 2 := sum_ite_eq_const_fin c₀ (2 : ℝ)
  have hweil := p521_pair_quadChar_sum_396_le hs_ne
  have h2_le : (2 : ℝ) ≤ (0.1 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
    have h0 : (2 : ℝ) ≤ (0.1 : ℝ) * (2 : ℝ) ^ (5 : ℕ) := by norm_num
    have hpow : (2 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (260 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
    have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 0.1)
    linarith only [h0, hmul]
  exact (abs_le_of_abs_sub_le hdiff_sum hweil).trans (by linarith only [h2_le])

private theorem p521_gram_offdiag_partial_le (v₁ v₂ : Fin (2 ^ 125)) (hne : v₁ ≠ v₂) :
    let Mp := partialSignMatrix p521ValidBox396_125
      (fun u v => isValidP521XBool (splitLowBits 396 125 521 0 u v))
    |∑ u : Fin (2 ^ 396), Mp u v₁ * Mp u v₂| ≤ (1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
  intro Mp
  have hlt_521 : ∀ (u : Fin (2 ^ 396)) (v : Fin (2 ^ 125)), u.val + 2 ^ 396 * v.val < 2 ^ 521 := fun u v => by
    have h1 := split_idx_lt_two_pow_add u v
    rwa [show 396 + 125 = 521 by decide] at h1
  let s₁ : ZMod p521_p := ((2 ^ 396 * v₁.val : ℕ) : ZMod p521_p)
  let s₂ : ZMod p521_p := ((2 ^ 396 * v₂.val : ℕ) : ZMod p521_p)
  have hs_lt : ∀ v : Fin (2 ^ 125), 2 ^ 396 * v.val < p521_p := fun v => by
    have h1 : 2 ^ 396 * v.val ≤ 2 ^ 396 * (2 ^ 125 - 1) := Nat.mul_le_mul_left _ (Nat.le_pred_of_lt v.isLt)
    have h2 : 2 ^ 396 * (2 ^ 125 - 1) < p521_p := by norm_num [p521_p]
    exact lt_of_le_of_lt h1 h2
  have hs_ne : s₁ ≠ s₂ := fun heq => by
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hs_lt v₁), ZMod.val_natCast_of_lt (hs_lt v₂)] at hval
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 396) hval))
  let M : Fin (2 ^ 396) → ℝ := fun u => Mp u v₁ * Mp u v₂
  let L : Fin (2 ^ 396) → ℝ := fun u =>
    (quadraticChar (ZMod p521_p)
      (((u.val : ZMod p521_p) + s₁) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₁) +
        (p521_b : ZMod p521_p)) : ℝ) *
    (quadraticChar (ZMod p521_p)
      (((u.val : ZMod p521_p) + s₂) ^ 3 + (-3 : ZMod p521_p) * ((u.val : ZMod p521_p) + s₂) +
        (p521_b : ZMod p521_p)) : ℝ)
  let c₀ : Fin (2 ^ 396) := ⟨2 ^ 396 - 1, Nat.sub_lt (Nat.two_pow_pos 396) zero_lt_one⟩
  have hdiff_pt : ∀ u : Fin (2 ^ 396), |M u - L u| ≤ if u = c₀ then (2 : ℝ) else 0 := fun u => by
    by_cases hmem : u = c₀
    · simp only [hmem, ↓reduceIte]
      have hMp1 : ∀ v : Fin (2 ^ 125), |Mp c₀ v| ≤ 1 := fun v =>
        partialSignMatrix_abs_le_one p521ValidBox396_125 _ c₀ v
      have hM1 : |M c₀| ≤ 1 := by
        dsimp only [M]; rw [abs_mul]
        exact (mul_le_mul (hMp1 v₁) (hMp1 v₂) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      have hL1 : |L c₀| ≤ 1 := by
        dsimp only [L]; rw [abs_mul]
        have hq : ∀ z : ZMod p521_p, |(quadraticChar (ZMod p521_p) z : ℝ)| ≤ 1 := fun z => by
          by_cases hz : z = 0
          · rw [hz, MulChar.map_zero]; norm_num
          · rcases quadraticChar_dichotomy hz with h1 | hm1
            · rw [h1]; norm_num
            · rw [hm1]; norm_num
        exact (mul_le_mul (hq _) (hq _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      calc |M c₀ - L c₀| ≤ |M c₀| + |L c₀| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hM1 hL1
        _ = 2 := by norm_num
    · simp only [hmem, ↓reduceIte]
      have hu_lt_max : u.val < 2 ^ 396 - 1 := by
        have hu1 := u.isLt; by_contra hge; exact hmem (Fin.ext (by dsimp [c₀]; omega))
      have hlt_p : ∀ v : Fin (2 ^ 125), u.val + 2 ^ 396 * v.val < p521_p := fun v => by
        have hv1 : v.val ≤ 2 ^ 125 - 1 := Nat.le_pred_of_lt v.isLt
        have hmul : 2 ^ 396 * v.val ≤ 2 ^ 396 * (2 ^ 125 - 1) := Nat.mul_le_mul_left _ hv1
        have hsum : (2 ^ 396 - 1) + 2 ^ 396 * (2 ^ 125 - 1) = p521_p := by norm_num [p521_p]
        omega
      have hMp_eq : ∀ v : Fin (2 ^ 125), Mp u v = (boolSign (isValidP521XNat (u.val + 2 ^ 396 * v.val)) : ℝ) := fun v => by
        have hin : (u, v) ∈ p521ValidBox396_125 := (p521ValidBox396_125_mem_iff (u, v)).mpr (hlt_p v)
        dsimp only [Mp]
        rw [partialSignMatrix_eq_boolSign_of_mem hin]
        unfold isValidP521XBool splitLowBits
        simp only [mul_zero, add_zero]
        rw [decodeNat_encodeNat 521 _ (hlt_521 u v)]
      have hEq : M u = L u := by
        dsimp only [M, L]
        rw [hMp_eq v₁, hMp_eq v₂,
          p521_boolSign_eq_neg_quadChar (hlt_p v₁),
          p521_boolSign_eq_neg_quadChar (hlt_p v₂), neg_mul_neg]
        simp [s₁, s₂, Nat.cast_add, Nat.cast_mul]
      rw [hEq, sub_self, abs_zero]
  have hdiff_sum : |∑ u : Fin (2 ^ 396), M u - ∑ u : Fin (2 ^ 396), L u| ≤ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ u : Fin (2 ^ 396), (M u - L u)|
        ≤ ∑ u : Fin (2 ^ 396), |M u - L u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : Fin (2 ^ 396), (if u = c₀ then (2 : ℝ) else 0) :=
          Finset.sum_le_sum fun u _ => hdiff_pt u
      _ = 2 := sum_ite_eq_const_fin c₀ (2 : ℝ)
  have hweil := p521_pair_quadChar_sum_396_le hs_ne
  have h2_le : (2 : ℝ) ≤ (0.1 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
    have h0 : (2 : ℝ) ≤ (0.1 : ℝ) * (2 : ℝ) ^ (5 : ℕ) := by norm_num
    have hpow : (2 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (260 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
    have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 0.1)
    linarith only [h0, hmul]
  exact (abs_le_of_abs_sub_le hdiff_sum hweil).trans (by linarith only [h2_le])

private theorem stairConst_2pow125_le : stairConst (2 ^ 125) ≤ (56.22 : ℝ) := by
  have h := Track22.stairConst_two_pow_sharp (b := 125) (by decide)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4pi : 4 / Real.pi ≤ 4 / 3.1415 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
  have hnn : 0 ≤ (1 : ℝ) + (1 / 2 : ℝ) * ((125 - 1 : ℕ) : ℝ) * Real.log 2 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
  have hle : (1 : ℝ) + (1 / 2 : ℝ) * ((125 - 1 : ℕ) : ℝ) * Real.log 2 ≤ 1 + 62 * 0.6931471808 := by
    have : ((125 - 1 : ℕ) : ℝ) = 124 := by norm_num
    rw [this]; linarith
  have hprod := mul_le_mul h4pi hle hnn (by norm_num)
  calc stairConst (2 ^ 125)
      ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((125 - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14 := h
    _ ≤ (4 / 3.1415 : ℝ) * (1 + 62 * 0.6931471808) + 3.1416 / 14 := by linarith
    _ ≤ 56.22 := by norm_num

/-- Kernel-verified sufficient Muroga upper bound at `s = 32`:
`murogaWeightBound 32 ≤ 86,600,000,000,000,000` (exact integer value `84,658,413,408,151,360`
confirmed independently in `verify_track26.py`). -/
theorem murogaWeightBound_32_le_86600T : murogaWeightBound 32 ≤ 86600000000000000 :=
  FixedGenWeilTransferFloor.murogaWeightBound_le_of_pow_lt (K := 2645575419004730) (by norm_num) (by norm_num)

/-- **Upgrade B9a (Part 1) — Strict Sub-Domain `(396, 124)` (`< 2^520 < p521_p`) Single-Key
`NIST P-521` `signRank` & `UPP` Floors (100% Unconditional, Zero Hypotheses!):**
Every entry `(u, v) ∈ Fin (2^396) × Fin (2^124)` satisfies `u + 2^396 * v < 2^520 < p521_p`:
- **`2 ^ 61 < signRank (p521SplitSignMatrix 396 124)`** (`> 3.94 × 10^{18}`),
- **`62 ≤ P.depth`** for EVERY `UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 124))`. -/
theorem p521_unconditional_singleKey_exp_floors_396_124 :
    3940000000000000000 < signRank (p521SplitSignMatrix 396 124) ∧
    2 ^ 61 < signRank (p521SplitSignMatrix 396 124) ∧
    (∀ P : UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 124)),
      P.Computes (fun u v => isValidP521XBool (splitLowBits 396 124 521 0 u v)) → 62 ≤ P.depth) := by
  set B : ℝ := Real.sqrt ((2 : ℝ) ^ (396 : ℕ) + ((2 ^ 124 - 1 : ℕ) : ℝ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)))
  have hB : HasOpNormLe (p521SplitSignMatrix 396 124) B :=
    hasOpNormLe_of_gram_offdiag_fin (p521SplitSignMatrix 396 124) ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
      (by positivity)
      (fun u v => by
        unfold p521SplitSignMatrix
        rw [← sq, (isSignMatrix_boolSignMatrix _).sq_eq_one u v])
      (fun v₁ v₂ hne => p521_gram_offdiag_total_le (by decide) v₁ v₂ hne)
  have hB_le : B ≤ (1.1684 : ℝ) * (2 : ℝ) ^ (198 : ℕ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsub : ((2 ^ 124 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (124 : ℕ) := by exact_mod_cast Nat.sub_le (2 ^ 124) 1
    have hpow1 : (2 : ℝ) ^ (124 : ℕ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) =
        (1495 : ℝ) * (2 : ℝ) ^ (384 : ℕ) := by
      have : (2 : ℝ) ^ (124 : ℕ) * (2 : ℝ) ^ (260 : ℕ) = (2 : ℝ) ^ (384 : ℕ) := by rw [← pow_add]
      calc (2 : ℝ) ^ (124 : ℕ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
          = 1495 * ((2 : ℝ) ^ (124 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by ring
        _ = 1495 * (2 : ℝ) ^ (384 : ℕ) := by rw [this]
    have hpow2 : (2 : ℝ) ^ (396 : ℕ) = (4096 : ℝ) * (2 : ℝ) ^ (384 : ℕ) := by
      rw [show (396 : ℕ) = 12 + 384 by decide, pow_add]; norm_num
    have hpow3 : ((1.1684 : ℝ) * (2 : ℝ) ^ (198 : ℕ)) ^ 2 = (1.1684 ^ 2 * 4096 : ℝ) * (2 : ℝ) ^ (384 : ℕ) := by
      have : ((2 : ℝ) ^ (198 : ℕ)) ^ 2 = (2 : ℝ) ^ (396 : ℕ) := by rw [← pow_mul]
      calc ((1.1684 : ℝ) * (2 : ℝ) ^ (198 : ℕ)) ^ 2
          = (1.1684 : ℝ) ^ 2 * ((2 : ℝ) ^ (198 : ℕ)) ^ 2 := by ring
        _ = (1.1684 : ℝ) ^ 2 * (4096 * (2 : ℝ) ^ (384 : ℕ)) := by rw [this, hpow2]
        _ = (1.1684 ^ 2 * 4096 : ℝ) * (2 : ℝ) ^ (384 : ℕ) := by ring
    have hmul := mul_le_mul_of_nonneg_right hsub (by positivity : (0 : ℝ) ≤ (1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
    rw [hpow3]
    have hcm := mul_le_mul_of_nonneg_right (by norm_num : (4096 + 1495 : ℝ) ≤ (1.1684 ^ 2 * 4096 : ℝ))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (384 : ℕ))
    calc (2 : ℝ) ^ (396 : ℕ) + ((2 ^ 124 - 1 : ℕ) : ℝ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
        ≤ (2 : ℝ) ^ (396 : ℕ) + (2 : ℝ) ^ (124 : ℕ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) := add_le_add le_rfl hmul
      _ = (4096 + 1495 : ℝ) * (2 : ℝ) ^ (384 : ℕ) := by rw [hpow1, hpow2]; ring
      _ ≤ (1.1684 ^ 2 * 4096 : ℝ) * (2 : ℝ) ^ (384 : ℕ) := hcm
  have hcard_eq : (Fintype.card (Fin (2 ^ 396)) : ℝ) * (Fintype.card (Fin (2 ^ 124)) : ℝ) =
      (2 : ℝ) ^ (520 : ℕ) := by
    rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have hSR : Real.sqrt ((2 : ℝ) ^ (520 : ℕ)) ≤ (signRank (p521SplitSignMatrix 396 124) : ℝ) * B := by
    have h := forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix _) hB
    rwa [hcard_eq] at h
  have hSR_gt : 3940000000000000000 < signRank (p521SplitSignMatrix 396 124) := by
    by_contra hle
    have hd : (signRank (p521SplitSignMatrix 396 124) : ℝ) ≤ 3940000000000000000 := by
      exact_mod_cast (not_lt.mp hle)
    have h1 : Real.sqrt ((2 : ℝ) ^ (520 : ℕ)) ≤ (3940000000000000000 : ℝ) * ((1.1684 : ℝ) * (2 : ℝ) ^ (198 : ℕ)) :=
      hSR.trans (mul_le_mul hd hB_le (Real.sqrt_nonneg _) (by norm_num))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hpow : (2 : ℝ) ^ (520 : ℕ) = (2 : ℝ) ^ (124 : ℕ) * ((2 : ℝ) ^ (198 : ℕ)) ^ 2 := by
      rw [← pow_mul, ← pow_add]
    have hnum : (3940000000000000000 * 1.1684 : ℝ) ^ 2 < (2 : ℝ) ^ (124 : ℕ) := by norm_num
    have hcontra : ((3940000000000000000 : ℝ) * ((1.1684 : ℝ) * (2 : ℝ) ^ (198 : ℕ))) ^ 2 <
        (2 : ℝ) ^ (520 : ℕ) := by
      rw [hpow, show ((3940000000000000000 : ℝ) * ((1.1684 : ℝ) * (2 : ℝ) ^ (198 : ℕ))) ^ 2 =
          (3940000000000000000 * 1.1684 : ℝ) ^ 2 * ((2 : ℝ) ^ (198 : ℕ)) ^ 2 by ring]
      exact mul_lt_mul_of_pos_right hnum (by positivity)
    exact not_lt_of_ge hsq hcontra
  have hSR61 : 2 ^ 61 < signRank (p521SplitSignMatrix 396 124) := lt_trans (by norm_num) hSR_gt
  refine ⟨hSR_gt, hSR61, fun P hP => ?_⟩
  have hle := (upp_signRank_le P _ hP).1.trans (upp_signRank_le P _ hP).2
  have hgt : 2 ^ 61 < 2 ^ P.depth := lt_of_lt_of_le hSR61 hle
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
  omega

/-- **Upgrade B9a (Part 2 — Flagship) — 100% Unconditional, Zero-Hypothesis Single-Key `NIST P-521`
Circuit Floors on the Full 521-Bit Mersenne Split `(396, 125)`:**
Unconditionally (ZERO unproved primality/order/weight hypotheses; standard Lean foundations only):
1. **`4,950,000,000,000,000,000 < signRank (p521SplitSignMatrix 396 125)`** (**`> 2 ^ 62`**!),
2. **`63 ≤ P.depth`** for EVERY `UPPProtocol (Fin (2 ^ 396)) (Fin (2 ^ 125))`,
3. **`86,600,000,000,000,000 < ∑ j, (wTop j).natAbs`** (**`> 2 ^ 56 > 7.20 × 10^{16}`**,
   `> 2 ^ 55 > 3.60 × 10^{16}`) for EVERY unbounded-weight `THR_W ∘ RealLTF` agreeing with
   `isValidP521XBool` on `∀ x < p521_p` (arbitrary real weights on all bottom `RealLTF` gates!),
4. **`86,600,000,000,000,000 < s`** (**`> 2 ^ 56` arbitrary-real-weight majority voters!**) for EVERY
   `Depth2MajCircuit 521 s`, `TH_t^s ∘ RealLTF`, and `MAJ_s ∘ RealLTF` agreeing on `∀ x < p521_p`! -/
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
      86600000000000000 < s ∧ 2 ^ 56 < s ∧ 2 ^ 55 < s) := by
  set B : ℝ := Real.sqrt ((2 : ℝ) ^ (396 : ℕ) + ((2 ^ 125 - 1 : ℕ) : ℝ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)))
  have hB_le : B ≤ (1.3153 : ℝ) * (2 : ℝ) ^ (198 : ℕ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsub : ((2 ^ 125 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (125 : ℕ) := by exact_mod_cast Nat.sub_le (2 ^ 125) 1
    have hpow1 : (2 : ℝ) ^ (125 : ℕ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) =
        (1495 : ℝ) * (2 : ℝ) ^ (385 : ℕ) := by
      have : (2 : ℝ) ^ (125 : ℕ) * (2 : ℝ) ^ (260 : ℕ) = (2 : ℝ) ^ (385 : ℕ) := by rw [← pow_add]
      calc (2 : ℝ) ^ (125 : ℕ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
          = 1495 * ((2 : ℝ) ^ (125 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by ring
        _ = 1495 * (2 : ℝ) ^ (385 : ℕ) := by rw [this]
    have hpow2 : (2 : ℝ) ^ (396 : ℕ) = (2048 : ℝ) * (2 : ℝ) ^ (385 : ℕ) := by
      rw [show (396 : ℕ) = 11 + 385 by decide, pow_add]; norm_num
    have hpow3 : ((1.3153 : ℝ) * (2 : ℝ) ^ (198 : ℕ)) ^ 2 = (1.3153 ^ 2 * 2048 : ℝ) * (2 : ℝ) ^ (385 : ℕ) := by
      have : ((2 : ℝ) ^ (198 : ℕ)) ^ 2 = (2 : ℝ) ^ (396 : ℕ) := by rw [← pow_mul]
      calc ((1.3153 : ℝ) * (2 : ℝ) ^ (198 : ℕ)) ^ 2
          = (1.3153 : ℝ) ^ 2 * ((2 : ℝ) ^ (198 : ℕ)) ^ 2 := by ring
        _ = (1.3153 : ℝ) ^ 2 * (2048 * (2 : ℝ) ^ (385 : ℕ)) := by rw [this, hpow2]
        _ = (1.3153 ^ 2 * 2048 : ℝ) * (2 : ℝ) ^ (385 : ℕ) := by ring
    have hmul := mul_le_mul_of_nonneg_right hsub (by positivity : (0 : ℝ) ≤ (1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
    rw [hpow3]
    have hcm := mul_le_mul_of_nonneg_right (by norm_num : (2048 + 1495 : ℝ) ≤ (1.3153 ^ 2 * 2048 : ℝ))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (385 : ℕ))
    calc (2 : ℝ) ^ (396 : ℕ) + ((2 ^ 125 - 1 : ℕ) : ℝ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
        ≤ (2 : ℝ) ^ (396 : ℕ) + (2 : ℝ) ^ (125 : ℕ) * ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) := add_le_add le_rfl hmul
      _ = (2048 + 1495 : ℝ) * (2 : ℝ) ^ (385 : ℕ) := by rw [hpow1, hpow2]; ring
      _ ≤ (1.3153 ^ 2 * 2048 : ℝ) * (2 : ℝ) ^ (385 : ℕ) := hcm
  have hB_tot : HasOpNormLe (p521SplitSignMatrix 396 125) B :=
    hasOpNormLe_of_gram_offdiag_fin (p521SplitSignMatrix 396 125) ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ))
      (by positivity)
      (fun u v => by
        unfold p521SplitSignMatrix
        rw [← sq, (isSignMatrix_boolSignMatrix _).sq_eq_one u v])
      (fun v₁ v₂ hne => p521_gram_offdiag_total_le le_rfl v₁ v₂ hne)
  have hB_part : HasOpNormLe (partialSignMatrix p521ValidBox396_125
      (fun u v => isValidP521XBool (splitLowBits 396 125 521 0 u v))) B :=
    hasOpNormLe_of_gram_offdiag_fin
      (partialSignMatrix p521ValidBox396_125 (fun u v => isValidP521XBool (splitLowBits 396 125 521 0 u v)))
      ((1495 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) (by positivity)
      (fun u v => partialSignMatrix_sq_le_one p521ValidBox396_125 _ u v)
      (fun v₁ v₂ hne => p521_gram_offdiag_partial_le v₁ v₂ hne)
  have hcard_eq : (Fintype.card (Fin (2 ^ 396)) : ℝ) * (Fintype.card (Fin (2 ^ 125)) : ℝ) =
      (2 : ℝ) ^ (521 : ℕ) := by
    rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have hSR : Real.sqrt ((2 : ℝ) ^ (521 : ℕ)) ≤ (signRank (p521SplitSignMatrix 396 125) : ℝ) * B := by
    have h := forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix _) hB_tot
    rwa [hcard_eq] at h
  have hSR_gt : 4950000000000000000 < signRank (p521SplitSignMatrix 396 125) := by
    by_contra hle
    have hd : (signRank (p521SplitSignMatrix 396 125) : ℝ) ≤ 4950000000000000000 := by
      exact_mod_cast (not_lt.mp hle)
    have h1 : Real.sqrt ((2 : ℝ) ^ (521 : ℕ)) ≤ (4950000000000000000 : ℝ) * ((1.3153 : ℝ) * (2 : ℝ) ^ (198 : ℕ)) :=
      hSR.trans (mul_le_mul hd hB_le (Real.sqrt_nonneg _) (by norm_num))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hpow : (2 : ℝ) ^ (521 : ℕ) = (2 : ℝ) ^ (125 : ℕ) * ((2 : ℝ) ^ (198 : ℕ)) ^ 2 := by
      rw [← pow_mul, ← pow_add]
    have hnum : (4950000000000000000 * 1.3153 : ℝ) ^ 2 < (2 : ℝ) ^ (125 : ℕ) := by norm_num
    have hcontra : ((4950000000000000000 : ℝ) * ((1.3153 : ℝ) * (2 : ℝ) ^ (198 : ℕ))) ^ 2 <
        (2 : ℝ) ^ (521 : ℕ) := by
      rw [hpow, show ((4950000000000000000 : ℝ) * ((1.3153 : ℝ) * (2 : ℝ) ^ (198 : ℕ))) ^ 2 =
          (4950000000000000000 * 1.3153 : ℝ) ^ 2 * ((2 : ℝ) ^ (198 : ℕ)) ^ 2 by ring]
      exact mul_lt_mul_of_pos_right hnum (by positivity)
    exact not_lt_of_ge hsq hcontra
  have hSR62 : 2 ^ 62 < signRank (p521SplitSignMatrix 396 125) := lt_trans (by norm_num) hSR_gt
  have hsqrt521 : Real.sqrt ((2 : ℝ) ^ (521 : ℕ)) ≤ (1.41422 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h2 : (2 : ℝ) ^ (521 : ℕ) = 2 * ((2 : ℝ) ^ (260 : ℕ)) ^ 2 := by
      rw [← pow_mul, show (521 : ℕ) = 1 + 260 * 2 by decide, pow_add, pow_one]
    have hsq : ((1.41422 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) ^ 2 = (1.41422 ^ 2 : ℝ) * ((2 : ℝ) ^ (260 : ℕ)) ^ 2 := by ring
    rw [h2, hsq]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hp_lo : (1.99999 : ℝ) * (2 : ℝ) ^ (520 : ℕ) ≤ (p521_p : ℝ) := by
    have hnat : 199999 * 2 ^ 520 ≤ 100000 * p521_p := by norm_num [p521_p]
    have hR : ((199999 * 2 ^ 520 : ℕ) : ℝ) ≤ ((100000 * p521_p : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; linarith
  have hpow458 : (2 : ℝ) ^ (198 : ℕ) * (2 : ℝ) ^ (260 : ℕ) = (2 : ℝ) ^ (458 : ℕ) := by rw [← pow_add]
  have hpow520 : (2 : ℝ) ^ (520 : ℕ) = (2 : ℝ) ^ (62 : ℕ) * (2 : ℝ) ^ (458 : ℕ) := by rw [← pow_add]
  have hlt_V : B * Real.sqrt ((Fintype.card (Fin (2 ^ 396)) : ℝ) * (Fintype.card (Fin (2 ^ 125)) : ℝ)) <
      (p521ValidBox396_125.card : ℝ) := by
    rw [hcard_eq, p521ValidBox396_125_card]
    have h1 : B * Real.sqrt ((2 : ℝ) ^ (521 : ℕ)) ≤ (1.3153 * 1.41422 : ℝ) * (2 : ℝ) ^ (458 : ℕ) := by
      have hm := mul_le_mul hB_le hsqrt521 (Real.sqrt_nonneg _) (by positivity)
      refine hm.trans_eq ?_
      calc (1.3153 * (2 : ℝ) ^ (198 : ℕ)) * (1.41422 * (2 : ℝ) ^ (260 : ℕ))
          = (1.3153 * 1.41422 : ℝ) * ((2 : ℝ) ^ (198 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by ring
        _ = (1.3153 * 1.41422 : ℝ) * (2 : ℝ) ^ (458 : ℕ) := by rw [hpow458]
    have hnum : (1.3153 * 1.41422 : ℝ) < (1.99999 : ℝ) * (2 : ℝ) ^ (62 : ℕ) := by norm_num
    have h2 : (1.3153 * 1.41422 : ℝ) * (2 : ℝ) ^ (458 : ℕ) < (1.99999 : ℝ) * (2 : ℝ) ^ (520 : ℕ) := by
      rw [hpow520, show (1.99999 : ℝ) * ((2 : ℝ) ^ (62 : ℕ) * (2 : ℝ) ^ (458 : ℕ)) =
          ((1.99999 : ℝ) * (2 : ℝ) ^ (62 : ℕ)) * (2 : ℝ) ^ (458 : ℕ) by ring]
      exact mul_lt_mul_of_pos_right hnum (by positivity)
    exact (h1.trans_lt h2).trans_le hp_lo
  have : Nonempty (Fin (2 ^ 125)) := ⟨⟨0, Nat.two_pow_pos 125⟩⟩
  have hW_gt : ∀ W : ℕ,
      (p521ValidBox396_125.card : ℝ) ≤
        (W : ℝ) * (stairConst (2 ^ 125) + 1) * B * Real.sqrt ((2 : ℝ) ^ (521 : ℕ)) →
      86600000000000000 < W := by
    intro W hW
    rw [p521ValidBox396_125_card] at hW
    have hsc : stairConst (2 ^ 125) + 1 ≤ (57.22 : ℝ) := by linarith [stairConst_2pow125_le]
    have hsc_nn : 0 ≤ stairConst (2 ^ 125) + 1 := by linarith [stairConst_nonneg_local (2 ^ 125)]
    by_contra hle
    have hWR : (W : ℝ) ≤ 86600000000000000 := by exact_mod_cast (not_lt.mp hle)
    have h1 : (p521_p : ℝ) ≤
        ((86600000000000000 : ℝ) * 57.22 * 1.3153 * 1.41422) * (2 : ℝ) ^ (458 : ℕ) := by
      have hm1 := mul_le_mul (mul_le_mul hWR hsc hsc_nn (by norm_num)) hB_le (Real.sqrt_nonneg _) (by positivity)
      have hm2 := mul_le_mul hm1 hsqrt521 (Real.sqrt_nonneg _) (by positivity)
      refine hW.trans (hm2.trans_eq ?_)
      calc ((86600000000000000 : ℝ) * 57.22) * (1.3153 * (2 : ℝ) ^ (198 : ℕ)) * (1.41422 * (2 : ℝ) ^ (260 : ℕ))
          = (86600000000000000 * 57.22 * 1.3153 * 1.41422) * ((2 : ℝ) ^ (198 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by ring
        _ = (86600000000000000 * 57.22 * 1.3153 * 1.41422) * (2 : ℝ) ^ (458 : ℕ) := by rw [hpow458]
    have hnum : (86600000000000000 : ℝ) * 57.22 * 1.3153 * 1.41422 < (1.99999 : ℝ) * (2 : ℝ) ^ (62 : ℕ) := by
      norm_num
    have hcontra : ((86600000000000000 : ℝ) * 57.22 * 1.3153 * 1.41422) * (2 : ℝ) ^ (458 : ℕ) <
        (1.99999 : ℝ) * (2 : ℝ) ^ (520 : ℕ) := by
      rw [hpow520, show (1.99999 : ℝ) * ((2 : ℝ) ^ (62 : ℕ) * (2 : ℝ) ^ (458 : ℕ)) =
          ((1.99999 : ℝ) * (2 : ℝ) ^ (62 : ℕ)) * (2 : ℝ) ^ (458 : ℕ) by ring]
      exact mul_lt_mul_of_pos_right hnum (by positivity)
    exact not_lt_of_ge hp_lo (h1.trans_lt hcontra)
  refine ⟨⟨hSR_gt, hSR62⟩, ?_, ?_, ?_⟩
  · intro P hP
    have hle := (upp_signRank_le P _ hP).1.trans (upp_signRank_le P _ hP).2
    have hgt : 2 ^ 62 < 2 ^ P.depth := lt_of_lt_of_le hSR62 hle
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
    omega
  · intro s g wTop θTop hC
    let T := intTopThrToSeparableLowBits 396 125 0 g wTop θTop
    have hT : ∀ q ∈ p521ValidBox396_125,
        T.eval q.1 q.2 = isValidP521XBool (splitLowBits 396 125 521 0 q.1 q.2) := fun q hq => by
      rw [intTopThrToSeparableLowBits_eval]
      unfold splitLowBits
      simpa only [mul_zero, add_zero] using hC (q.1.val + 2 ^ 396 * q.2.val) ((p521ValidBox396_125_mem_iff q).mp hq)
    have h := partial_thrOfLTF_weightSum_lower_uncond p521ValidBox396_125 T _ hB_part hT hlt_V
    rw [hcard_eq, Fintype.card_fin] at h
    have hgt := hW_gt _ h
    exact ⟨hgt, lt_trans (by norm_num) hgt, lt_trans (by norm_num) hgt⟩
  · intro s C hC
    let M := depth2MajToSeparableLowBits 396 125 0 C
    have hM : ∀ q ∈ p521ValidBox396_125,
        M.toThrOfLTF.eval q.1 q.2 = isValidP521XBool (splitLowBits 396 125 521 0 q.1 q.2) := fun q hq => by
      rw [MajOfLTF.eval_toThrOfLTF, depth2MajToSeparableLowBits_eval]
      unfold splitLowBits
      simpa only [mul_zero, add_zero] using hC (q.1.val + 2 ^ 396 * q.2.val) ((p521ValidBox396_125_mem_iff q).mp hq)
    have h := partial_thrOfLTF_weightSum_lower_uncond p521ValidBox396_125 M.toThrOfLTF _ hB_part hM hlt_V
    rw [hcard_eq, Fintype.card_fin, MajOfLTF.weightSum_toThrOfLTF] at h
    have hgt := hW_gt _ h
    exact ⟨hgt, lt_trans (by norm_num) hgt, lt_trans (by norm_num) hgt⟩

/-- **Upgrade B9a (Part 3 — Standalone `TH_t^s ∘ RealLTF` & Balanced `MAJ_s ∘ RealLTF`):**
Every unbounded-weight `Depth2MajCircuit 521 s`, `TH_t^s ∘ RealLTF`, and `MAJ_s ∘ RealLTF` agreeing
with `isValidP521XBool` on `∀ x < p521_p` requires **`86,600,000,000,000,000 < s`**
(**`> 2 ^ 56 > 7.20 × 10^{16}`** arbitrary-real-weight halfspaces!). -/
theorem p521_isValidP521X_unbounded_majOfLTF_gt_2pow56 :
    (∀ (s : ℕ) (C : Depth2MajCircuit 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s ∧ 2 ^ 55 < s) ∧
    (∀ (s t : ℕ) (g : Fin s → RealLTF 521),
      (∀ x < p521_p, evalThSRealLTF t g (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s) ∧
    (∀ (s : ℕ) (g : Fin s → RealLTF 521),
      (∀ x < p521_p, evalMajSRealLTF g (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      86600000000000000 < s ∧ 2 ^ 56 < s) := by
  refine ⟨p521_unconditional_singleKey_exp_floors_396_125.2.2.2, fun s t g hC => ?_, fun s g hC => ?_⟩
  · have h := p521_unconditional_singleKey_exp_floors_396_125.2.2.2 s ⟨g, (t : ℤ)⟩ fun x hx => by
      rw [← evalThSRealLTF_eq_depth2Maj]; exact hC x hx
    exact ⟨h.1, h.2.1⟩
  · have h := p521_unconditional_singleKey_exp_floors_396_125.2.2.2 s ⟨g, ((s / 2 + 1 : ℕ) : ℤ)⟩ fun x hx => by
      rw [← evalThSRealLTF_eq_depth2Maj]; exact hC x hx
    exact ⟨h.1, h.2.1⟩

/-- **Upgrade B9a (Part 4) — 100% Unconditional Completely Unrestricted `THR_s ∘ THR`
(`33 ≤ s` Layer-1 Gates, `34 ≤ TC0Circuit.size` Total Gates) on Single-Key `NIST P-521`:**
Wires our unconditional `86,600,000,000,000,000 < ∑ |wTop_j|` weight-sum floor directly into
Hadamard–Muroga integer-weight rounding (`murogaWeightBound 32 = 84,658,413,408,151,360 < 86.6 × 10^{15}`).
ZERO weight restrictions on EITHER layer, ZERO unproved primality/order hypotheses! -/
theorem p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33 :
    (∀ (s : ℕ) (C : Depth2ThrCircuit 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      33 ≤ s) ∧
    (∀ (C : TC0Circuit 521 2),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      34 ≤ C.size) := by
  have hDepth2 : ∀ (s : ℕ) (C : Depth2ThrCircuit 521 s),
      (∀ x < p521_p, C.eval (encodeNat 521 x) = isValidP521XBool (encodeNat 521 x)) →
      33 ≤ s := by
    intro s C hC
    obtain ⟨wTop, θTop, hsum, hev⟩ := depth2Thr_to_intTop_muroga C
    have hgt : 86600000000000000 < murogaWeightBound s :=
      lt_of_lt_of_le
        ((p521_unconditional_singleKey_exp_floors_396_125.2.2.1 s C.bottom wTop θTop
          fun x hx => (hev (encodeNat 521 x)).trans (hC x hx)).1)
        hsum
    exact FixedGenWeilTransferFloor.succ_le_of_murogaWeightBound_gt hgt murogaWeightBound_32_le_86600T
  refine ⟨hDepth2, fun C hC => ?_⟩
  obtain ⟨D, hDev⟩ := tc0Circuit_depth2_to_depth2Thr C
  have h33 : 33 ≤ C.size - 1 := hDepth2 (C.size - 1) D fun x hx => (hDev _).trans (hC x hx)
  omega

end UpgradeB9aSingleKeyP521

/-! ## Section 3 (Upgrade B9b): 100% Unconditional Literal `NIST P-521` `x`-Only Rational-Bank & Shared-Wire Möbius Router Floors (`Track2`) -/

section UpgradeB9bP521Routers

open RhoFloor.Frontier.Track2

private theorem p521_p_ge_five_local : 5 ≤ p521_p := by norm_num [p521_p]

private theorem p521_n_odd : Odd p521_n :=
  ⟨p521_n / 2, by norm_num [p521_n]⟩

private theorem p521_n_le_p : p521_n ≤ p521_p := by norm_num [p521_p, p521_n]

/-- Pure kernel-verified integer router cutoffs for literal `NIST P-521`:
- At `B = 2^320`: `6 * 2^320 * 2^198 < p521_n - 1` and `3 * 2^320 * 2^199 < p521_n - 1`,
- At `B = 2^256`: `6 * 2^256 * 2^262 < p521_n - 1` and `3 * 2^256 * 2^263 < p521_n - 1`. -/
theorem p521_n_sub_one_gt_router_cutoffs :
    (6 * 2 ^ 320 * 2 ^ 198 < p521_n - 1 ∧ 3 * 2 ^ 320 * 2 ^ 199 < p521_n - 1) ∧
    (6 * 2 ^ 256 * 2 ^ 262 < p521_n - 1 ∧ 3 * 2 ^ 256 * 2 ^ 263 < p521_n - 1) := by
  norm_num [p521_n]

/-- **Upgrade B9b — Universal `B`-Bucket Literal `NIST P-521` `x`-Only Non-Antisymmetric `6 B D` Floor:**
Unconditionally (ZERO primality/order hypotheses!), any exact `x`-only `RoutedRatBank p521_p B`
of branch degree `≤ D` on literal `NIST P-521` (`p521_G`) whose used branches are not identically
`p521_n`-antisymmetric satisfies **`p521_n - 1 ≤ 6 * B * D`**. -/
theorem p521_xonly_non_antisym_rat_bank_floor {B D : ℕ}
    {bank : RoutedRatBank p521_p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hno_antisym : ∀ j : Fin B,
      bank.IsUsedBucket
        (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    p521_n - 1 ≤ 6 * B * D :=
  xonly_non_antisym_rat_bank_floor p521_addOrderOf_G hxonly hexact hdeg hno_antisym

/-- **Upgrade B9b — Universal `B`-Bucket Literal `NIST P-521` `x`-Only Non-Antisymmetric `3 B D` Polynomial Floor:** -/
theorem p521_xonly_non_antisym_poly_bank_floor {B D : ℕ}
    {bank : RoutedRatBank p521_p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hpoly : ∀ j : Fin B, bank.den j = 1)
    (hno_antisym : ∀ j : Fin B,
      bank.IsUsedBucket
        (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    p521_n - 1 ≤ 3 * B * D :=
  xonly_non_antisym_poly_bank_floor p521_addOrderOf_G hxonly hexact hdeg hpoly hno_antisym

/-- **Upgrade B9b — Universal `B`-Bucket Literal `NIST P-521` Single-Shared-Polynomial-Wire Möbius Floor
(ZERO Trace-Exclusion Assumption!):**
For ANY exact `x`-only `SharedPolyWireCircuit p521_p B` on literal `NIST P-521` with nonconstant
even part `deg A ≥ 1`: **`p521_n - 1 ≤ 6 * B * C.wire.totalDegree`** automatically! -/
theorem p521_xonly_shared_poly_wire_mobius_floor {B : ℕ}
    {C : SharedPolyWireCircuit p521_p B}
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP
      (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hA_nonconst : 1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree) :
    p521_n - 1 ≤ 6 * B * C.wire.totalDegree :=
  xonly_shared_poly_wire_mobius_floor p521_p_ge_five_local p521_addOrderOf_G
    p521_n_odd p521_n_le_p hxonly hexact hA_nonconst

/-- **Upgrade B9b — Universal `B`-Bucket Literal `NIST P-521` Single-Shared-Polynomial-Wire Affine Floors:**
When combiners are affine (`C.IsAffine`) and `deg A ≥ 1`, unconditionally
`p521_n - 1 ≤ 2 * B * deg A` and `p521_n - 1 ≤ 3 * B * C.wire.totalDegree`. -/
theorem p521_xonly_shared_poly_wire_affine_floor {B : ℕ}
    {C : SharedPolyWireCircuit p521_p B}
    (haff : C.IsAffine)
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP
      (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hA_nonconst : 1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree) :
    p521_n - 1 ≤ 2 * B * (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree ∧
    p521_n - 1 ≤ 3 * B * C.wire.totalDegree :=
  ⟨xonly_shared_poly_wire_affine_degA_floor p521_p_ge_five_local p521_addOrderOf_G
      p521_n_odd p521_n_le_p haff hxonly hexact hA_nonconst,
   xonly_shared_poly_wire_affine_floor p521_p_ge_five_local p521_addOrderOf_G
      p521_n_odd p521_n_le_p haff hxonly hexact hA_nonconst⟩

/-- **Upgrade B9b — Concrete Literal `NIST P-521` `6 B D` Rational-Bank Floor at `B = 2^320`:**
Any exact `x`-only `RoutedRatBank` on literal `NIST P-521` with `B = 2^320` non-`n`-antisymmetric
used branches unconditionally requires actual branch degree **`2^198 < D`** (hence `2^197 < D`)
and compiled binary depth **`199 ≤ depth`** (hence `198 ≤ depth`) whenever `D ≤ 2^depth`! -/
theorem p521_xonly_mobius_floor_2pow320 {D : ℕ}
    {bank : RoutedRatBank p521_p (2 ^ 320)}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hno_antisym : ∀ j : Fin (2 ^ 320),
      bank.IsUsedBucket
        (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    2 ^ 198 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 199 ≤ depth := by
  have hfloor := p521_xonly_non_antisym_rat_bank_floor hxonly hexact hdeg hno_antisym
  have hgt := p521_n_sub_one_gt_router_cutoffs.1.1
  have hD : 2 ^ 198 < D := by
    by_contra hle; push Not at hle
    have := Nat.mul_le_mul_left (6 * 2 ^ 320) hle
    omega
  refine ⟨hD, fun depth hdepth => ?_⟩
  by_contra hlt; push Not at hlt
  have hpow : 2 ^ depth ≤ 2 ^ 198 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **Upgrade B9b — Concrete Literal `NIST P-521` `3 B D` Polynomial-Bank Floor at `B = 2^320`:**
Any exact `x`-only polynomial `RoutedRatBank` (`den j = 1`) on literal `NIST P-521` with `B = 2^320`
non-`n`-antisymmetric used branches unconditionally requires **`2^199 < D`** (`D ≤ 2^depth → 200 ≤ depth`). -/
theorem p521_xonly_poly_floor_2pow320 {D : ℕ}
    {bank : RoutedRatBank p521_p (2 ^ 320)}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hdeg : bank.BranchDegreeLe D)
    (hpoly : ∀ j : Fin (2 ^ 320), bank.den j = 1)
    (hno_antisym : ∀ j : Fin (2 ^ 320),
      bank.IsUsedBucket
        (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
        p521_n j →
      tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) :
    2 ^ 199 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 200 ≤ depth := by
  have hfloor := p521_xonly_non_antisym_poly_bank_floor hxonly hexact hdeg hpoly hno_antisym
  have hgt := p521_n_sub_one_gt_router_cutoffs.1.2
  have hD : 2 ^ 199 < D := by
    by_contra hle; push Not at hle
    have := Nat.mul_le_mul_left (3 * 2 ^ 320) hle
    omega
  refine ⟨hD, fun depth hdepth => ?_⟩
  by_contra hlt; push Not at hlt
  have hpow : 2 ^ depth ≤ 2 ^ 199 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **Upgrade B9b — Concrete Literal `NIST P-521` Shared-Polynomial-Wire Floors at `B = 2^320`
(ZERO Trace-Exclusion Assumption!):**
For ANY exact `x`-only single-shared-polynomial-wire circuit on literal `NIST P-521` with
`B = 2^320` and nonconstant even part `deg A ≥ 1`:
- **Möbius combiners** force **`2^198 < C.wire.totalDegree`** (`C.wire.totalDegree ≤ 2^depth → 199 ≤ depth`),
- **Affine combiners** force **`2^199 < C.wire.totalDegree`** (`C.wire.totalDegree ≤ 2^depth → 200 ≤ depth`)! -/
theorem p521_shared_poly_wire_floors_2pow320
    {C : SharedPolyWireCircuit p521_p (2 ^ 320)}
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP
      (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n)
    (hA_nonconst : 1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree) :
    (2 ^ 198 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 199 ≤ depth) ∧
    (C.IsAffine →
      2 ^ 199 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 200 ≤ depth) := by
  have hmob := p521_xonly_shared_poly_wire_mobius_floor hxonly hexact hA_nonconst
  have hgt := p521_n_sub_one_gt_router_cutoffs.1
  have hD198 : 2 ^ 198 < C.wire.totalDegree := by
    by_contra hle; push Not at hle
    have := Nat.mul_le_mul_left (6 * 2 ^ 320) hle
    omega
  refine ⟨⟨hD198, fun depth hd => ?_⟩, fun haff => ?_⟩
  · by_contra hlt; push Not at hlt
    have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : depth ≤ 198)
    omega
  · have haff_fl := (p521_xonly_shared_poly_wire_affine_floor haff hxonly hexact hA_nonconst).2
    have hD199 : 2 ^ 199 < C.wire.totalDegree := by
      by_contra hle; push Not at hle
      have := Nat.mul_le_mul_left (3 * 2 ^ 320) hle
      omega
    refine ⟨hD199, fun depth hd => ?_⟩
    by_contra hlt; push Not at hlt
    have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : depth ≤ 199)
    omega

/-- **Upgrade B9b — Concrete Literal `NIST P-521` `6 B D` & Shared-Wire Floors at `B = 2^256`:**
At `B = 2^256` buckets on literal `NIST P-521`:
- Non-`n`-antisymmetric `RoutedRatBank`: **`2^262 < D`** (`D ≤ 2^depth → 263 ≤ depth`),
- Single shared polynomial wire (`deg A ≥ 1`, ZERO trace-exclusion): Möbius forces **`2^262 < D_w`**
  (`D_w ≤ 2^depth → 263 ≤ depth`), affine forces **`2^263 < D_w`** (`D_w ≤ 2^depth → 264 ≤ depth`)! -/
theorem p521_xonly_router_floors_2pow256 :
    (∀ {D : ℕ} {bank : RoutedRatBank p521_p (2 ^ 256)},
      IsXOnlyRouter bank.route →
      bank.SolvesExactECDLP
        (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
      bank.BranchDegreeLe D →
      (∀ j : Fin (2 ^ 256),
        bank.IsUsedBucket
          (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
          p521_n j →
        tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) →
      2 ^ 262 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 263 ≤ depth) ∧
    (∀ {C : SharedPolyWireCircuit p521_p (2 ^ 256)},
      IsXOnlyRouter C.route →
      C.toRatBank.SolvesExactECDLP
        (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
      1 ≤ (swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree →
      (2 ^ 262 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 263 ≤ depth) ∧
      (C.IsAffine →
        2 ^ 263 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 264 ≤ depth)) := by
  have hgt := p521_n_sub_one_gt_router_cutoffs.2
  constructor
  · intro D bank hxonly hexact hdeg hno
    have hfloor := p521_xonly_non_antisym_rat_bank_floor hxonly hexact hdeg hno
    have hD : 2 ^ 262 < D := by
      by_contra hle; push Not at hle
      have := Nat.mul_le_mul_left (6 * 2 ^ 256) hle; omega
    refine ⟨hD, fun depth hd => ?_⟩
    by_contra hlt; push Not at hlt
    have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : depth ≤ 262); omega
  · intro C hxonly hexact hA
    have hmob := p521_xonly_shared_poly_wire_mobius_floor hxonly hexact hA
    have hD262 : 2 ^ 262 < C.wire.totalDegree := by
      by_contra hle; push Not at hle
      have := Nat.mul_le_mul_left (6 * 2 ^ 256) hle; omega
    refine ⟨⟨hD262, fun depth hd => ?_⟩, fun haff => ?_⟩
    · by_contra hlt; push Not at hlt
      have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : depth ≤ 262); omega
    · have haff_fl := (p521_xonly_shared_poly_wire_affine_floor haff hxonly hexact hA).2
      have hD263 : 2 ^ 263 < C.wire.totalDegree := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_left (3 * 2 ^ 256) hle; omega
      refine ⟨hD263, fun depth hd => ?_⟩
      by_contra hlt; push Not at hlt
      have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : depth ≤ 263); omega

end UpgradeB9bP521Routers

/-! ## Section 4: Unified Track 26 Zero-Hypothesis Literal `NIST P-521` Sweep Capstone -/

open Classical in
/-- **Track 26 Master Capstone — 100% Unconditional Literal `NIST P-521` Circuit & Router Sweep:**
Bundles core theorems from all three zero-hypothesis `NIST P-521` upgrades (A2 + B9a + B9b) into a
single foundation-clean (`[propext, Classical.choice, Quot.sound]`), 0-heavy-shard theorem:
1. **Upgrade A2 (Generator-Averaged `lsb(k)`, two separate `≥ 50%` generator-population bounds):**
   - Population 1 (`≥ (p521_n - 1) / 2` generators): `Depth2MajCircuit 521 s` requires `> 280T` and
     `> 2^48` voters, AND unrestricted `Depth2ThrCircuit 521 s` requires `29 ≤ s` (companion theorem
     `p521_generator_avg_tc0_depth2_ge_30_unconditional` gives `TC0Circuit 521 2` size `≥ 30`);
   - Population 2 (`≥ (p521_n - 1) / 2` generators, separate cardinality bound): total-extension
     `2^34 ≤ signRank (boolSignMatrix F)` on `swValidSet 343 177`.
2. **Upgrade B9a (Single-Key `isValidP521X`):** unconditionally on ONE single 521-bit key:
   - `2^61 < signRank` on strict `< 2^520 < p` split `(396, 124)` (companion theorem
     `p521_unconditional_singleKey_exp_floors_396_124` adds `3.94 × 10^{18} < signRank` & `62 ≤ UPP`),
   - `2^62 < signRank` & `63 ≤ UPP` on full Mersenne split `(396, 125)` (companion theorem
     `p521_unconditional_singleKey_exp_floors_396_125` adds `4.95 × 10^{18} < signRank` & `THR_W`),
   - `86,600,000,000,000,000 < s` (`> 2^56 > 2^55`) for `Depth2MajCircuit 521 s`,
   - completely unrestricted `Depth2ThrCircuit 521 s` requires **`33 ≤ s`** (`34 ≤ TC0Circuit.size`)!
3. **Upgrade B9b (`Track2` `x`-Only Rational-Bank & Shared-Wire Möbius Routers):** on literal
   `NIST P-521` at `B = 2^320`: non-`n`-antisymmetric used-branch rational banks force **`2^198 < D`**
   (`∀ depth, D ≤ 2^depth → 199 ≤ depth`), and shared-polynomial-wire circuits (`deg A ≥ 1`, ZERO
   trace-exclusion) force **`2^198 < D_w`** (Möbius, `D_w ≤ 2^depth → 199 ≤ depth`) and
   **`2^199 < D_w`** (affine, `D_w ≤ 2^depth → 200 ≤ depth`)! -/
theorem track26_p521_unconditional_sweep_master :
    -- [UPGRADE A2] Generator-averaged P-521 lsb(k) floors (ZERO hypotheses!)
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
    -- [UPGRADE B9a] Single-key isValidP521X exponential & unrestricted THR ∘ THR floors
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
    -- [UPGRADE B9b] Literal NIST P-521 x-only rational-bank & shared-wire Möbius routers at B = 2^320
    ((∀ {D : ℕ} {bank : Track2.RoutedRatBank p521_p (2 ^ 320)},
        Track2.IsXOnlyRouter bank.route →
        bank.SolvesExactECDLP
          (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
        bank.BranchDegreeLe D →
        (∀ j : Fin (2 ^ 320),
          bank.IsUsedBucket
            (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point)
            p521_n j →
          Track2.tracePoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_n (bank.num j) (bank.den j) ≠ 0) →
        2 ^ 198 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 199 ≤ depth) ∧
      (∀ {C : Track2.SharedPolyWireCircuit p521_p (2 ^ 320)},
        Track2.IsXOnlyRouter C.route →
        C.toRatBank.SolvesExactECDLP
          (p521_G : (Track2.swAffCurve p521_p (-3 : ZMod p521_p) (p521_b : ZMod p521_p)).Point) p521_n →
        1 ≤ (Track2.swReduceA (-3 : ZMod p521_p) (p521_b : ZMod p521_p) C.wire).natDegree →
        (2 ^ 198 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 199 ≤ depth) ∧
        (C.IsAffine →
          2 ^ 199 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 200 ≤ depth))) :=
  ⟨p521_generator_avg_maj_thr_and_signRank_unconditional,
   ⟨p521_unconditional_singleKey_exp_floors_396_124.2.1,
    p521_unconditional_singleKey_exp_floors_396_125.1.2,
    p521_unconditional_singleKey_exp_floors_396_125.2.1,
    p521_unconditional_singleKey_exp_floors_396_125.2.2.2,
    p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33.1,
    p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33.2⟩,
   ⟨fun hx hex hd hno => p521_xonly_mobius_floor_2pow320 hx hex hd hno,
    fun hx hex hA => p521_shared_poly_wire_floors_2pow320 hx hex hA⟩⟩

end RhoFloor.Frontier.Track26
