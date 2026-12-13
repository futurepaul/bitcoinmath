module

public import RhoFloor.PTFDeg8All256Push
public import RhoFloor.DecisionTreeSpectralFloor
public import RhoFloor.AndreevShrinkageFloor
public import RhoFloor.TC0FunnelFloor
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Kane–Williams / Erdős–Littlewood–Offord Single-Input Depth-2 `TC⁰` (`THR ∘ THR`) Super-Linear Engine & Concrete Single-Key Bitcoin `secp256k1` Breakthroughs

On two-player split-key targets (`RhoFloor.ForsterSignRankFloor`, `RhoFloor.TC0FunnelFloor`),
depth-2 `TC⁰` (`MAJ ∘ LTF` / `THR ∘ LTF`) already obeys exponential `> 2^119` lower bounds,
whereas single-key Bitcoin `secp256k1` (`isValidSecpXBool` and `lsb(k)`) in
`RhoFloor.TC0Depth2Push` and `RhoFloor.MAJ3HigherOrderPush` remained trapped at `3–4` gates.
Yet unlike depth-4 `TC⁰` (which houses Naor–Reingold PRFs and triggers the Razborov–Rudich
Natural Proofs barrier formalized in `RhoFloor.NaturalProofs`), depth-2 `TC⁰` (`THR ∘ THR`)
admits unconditional super-linear single-input lower bounds via random-restriction LTF collapse.

This module builds the complete three-pillar framework in Lean 4:

1. **Pillar 1 — Exact LYM / Sperner, Erdős (1945) Littlewood–Offord Anti-Concentration, Sharp
   Monotone/LTF Total Influence (`I(g) ≤ √|supp(g)|`), & Random-Restriction LTF Collapse
   (Sections 1–3):**
   * Exposes exact LYM (`lym_antichain_ineq`) and Sperner (`sperner_antichain_card_le`), proves
     the elementary central-binomial ceiling `C(k, ⌊k/2⌋)² · (k + 1) ≤ 4^k`
     (`central_binom_sq_mul_le_four_pow`), and deduces the **exact Erdős (1945) Littlewood–Offord
     anti-concentration theorem** (`erdos_littlewood_offord_exact`, `erdos_littlewood_offord_sqrt`,
     `erdos_littlewood_offord_interval_cover`): any real linear form with `k` weights `|w_i| ≥ δ > 0`
     places at most `C(k, ⌊k/2⌋) · 2^(n - k) ≤ 2^n / √(k + 1)` points of `{0, 1}^n` in any
     half-open interval `[t, t + δ)`.
   * Proves via maximal-chain double counting in `Equiv.Perm (Fin n)` the sharp monotone and LTF
     total-influence bound `I(g) ≤ d · C(d - 1, ⌊(d - 1)/2⌋) / 2^(d - 1) ≤ √d` (constant `1`!,
     beating `PTFSensitivityFloor`'s general-PTF constant `8`), yielding `I(F ∘ LTF) ≤ √(s · W)`
     for ANY arbitrary top Boolean combiner `F : Cube s → Bool`.
   * Proves the **Kane–Williams / Impagliazzo–Paturi–Saks random-restriction LTF collapse engine**:
     - Fixed-set subcube collapse (`spread_ltf_fixedSet_collapse_prob`),
     - Uniform block-restriction collapse (`ltf_blockRestriction_survival_le_sqrt_min`,
       `ltf_blockRestriction_survival_le_sqrt_b`, `ltf_blockRestriction_survival_le_fanIn_div_b`):
       for ANY real-weight `LTF` on `r * b` variables, a uniform block restriction keeping `1`
       live variable per block leaves the gate non-constant with probability at most
       `2 r √(min(b, d)) / b` (hence `≤ 2 r / √b` AND `≤ d / b`),
     - Simultaneous gate/wire/tradeoff collapse for ANY `s`-gate, `W`-wire `THR_s ∘ LTF` circuit
       (`depth2Thr_blockRestriction_collapse_exists`), including collapse to a constant/low-depth
       decision tree/low-degree PTF below threshold (`depth2Thr_subthreshold_collapses_to_const`,
       `depth2Any_collapses_to_decTree_and_poly`).

2. **Pillar 2 — Radon + Sauer–Shelah Counting & Unconditional Super-Linear Single-Input
   `THR ∘ THR` (`TC0Circuit N 2`) Gate (`Ω(N^{3/2}/log^{7/2} N)`) & Wire (`Ω(N^2/log^3 N)`)
   Lower Bounds (Section 4):**
   * Proves Radon's affine/linear dependence theorems (`radon_affine_dependence`,
     `radon_linear_dependence`), Sauer–Shelah VC-dimension bounds on real halfspaces
     (`card_realLTF_le`, `card_depth2Thr_le`, and the hyperplane-arrangement capacity theorem
     `ltf_layer_range_card_le`), and existence of `THR ∘ THR`-hard truth tables
     (`exists_thr_hard_table`).
   * Composes Pillar 1 and Sauer–Shelah counting on `AndreevShrinkageFloor.andreevFn` (ONE single
     input!) to prove unconditional non-asymptotic lower bounds for EVERY unrestricted real-weight
     `Depth2ThrCircuit (2^r + r * b) s` AND EVERY `RangeAvoidance.TC0Circuit (2^r + r * b) 2`:
     - **Super-linear gates:** `Ω(N^{3/2} / log^{7/2} N)`,
     - **Near-quadratic wires:** `Ω(N^2 / log^3 N)`,
     - **Gate–wire tradeoff:** `s · W = Ω(N^4 / log^9 N)`
       (`andreev_depth2Thr_gate_wire_master`, `andreev_depth2Thr_superlinear_all_ge_12`,
       `andreev_tc0Circuit_depth2_superlinear`).
   * Verifies explicit concrete super-linear thresholds:
     - At `r = 32, b = 2^27` (`N = 2^33`): `10 * N < W` AND `N^7 < W^5` (`N^{1.4} < W`)!
     - At `r = 64, b = 2^58` (`N = 2^65`): `200 * N < s` (gates!) AND `N^3 < W^2` (`N^{1.5} < W`!)!
     - At `r = 128, b = 2^121` (`N = 2^129`): `N^5 < s^4` (`N^{1.25} < s`!) AND `N^7 < W^4` (`N^{1.75} < W`!)!
   * Pulls back onto `AndreevShrinkageFloor.secp256k1AndreevLookup` (single-input multi-point
     `secp256k1` lookup, `secp256k1_andreev_tc0Circuit_depth2_superlinear`), and explicitly
     contrasts depth-2 `TC⁰` with `TC0FunnelFloor` and `NaturalProofs`.

3. **Pillar 3 — Concrete Single-Key Bitcoin `secp256k1` Depth-2 `TC⁰` Breakthroughs Past the
   3–4 Gate Cage & Exact 1-Hidden-Layer Neural-Network ECDLP Floors (Sections 5–6):**
   * **Single-key `isValidSecpXBool` (arbitrary `s`, ZERO weight restrictions!):**
     - `XOR_s ∘ LTF` and `XNOR_s ∘ LTF` (`secp256k1_isValidSecpX_xorOfLTF_ge_9`,
       `secp256k1_isValidSecpX_xnorOfLTF_ge_9`): **`9 ≤ s`** via exact degree-`s` real-PTF product
       collapse wired into `PTFDeg8All256Push` (`deg_PTF ≥ 9`)!
     - `AND_s ∘ LTF` and `OR_s ∘ LTF` (`secp256k1_isValidSecpX_andOfLTF_ge_64`,
       `secp256k1_isValidSecpX_orOfLTF_ge_64`): **`64 ≤ s`** (a `16×` jump past
       `MAJ3HigherOrderPush`'s `4 ≤ s`!) via kernel-verified 64-element convex-midpoint cliques on
       `Low16Cert.tt16LowVal`!
     - Arbitrary `THR_s ∘ LTF` & `TC0Circuit 256 2` (arbitrary `s`, even `s = 2^1000`):
       **`9 ≤ maxFanIn`** (`secp256k1_isValidSecpX_thrOfLTF_maxFanIn_ge_9`), **`172 ≤ W`**
       (`secp256k1_isValidSecpX_depth2Any_wireCount_ge_172`), **`3 ≤ s`** (`4 ≤ C.size`) and
       **`64 ≤ s * W_16`** (`secp256k1_isValidSecpX_depth2Any_low16_gate_wire_floor`) via exact
       SWAR-verified 16-bit total influence `I_16 = 523944 / 65536 ≈ 7.9948`!
   * **Single-key `lsb(k)` (257-bit compressed):**
     - **`3 ≤ s`** for `XOR_s ∘ evalLTF` (`secp256k1_lsb_xorOfLTF_ge_3`), **`3 ≤ maxFanIn`** for
       arbitrary `THR_s ∘ evalLTF` (`secp256k1_lsb_thrOfLTF_maxFanIn_ge_3`), and **`5 ≤ W`** for
       arbitrary `Depth2AnyCircuit 257 s` (`secp256k1_lsb_depth2Any_wireCount_ge_5`).
   * **Exact 256-bit `secp256k1` ECDLP 1-hidden-layer threshold neural networks (`HiddenLayerTC0`,
     `TC0DAG 513 2 256`, `TC0DAG 257 2 256`):**
     - Information capacity: **`256 ≤ h`** hidden neurons even with an arbitrary unbounded readout
       (`secp256k1_exact_hiddenLayer_width_ge_256`), and **`256 - k ≤ h`** even for `2^(-k)`
       probabilistic accuracy (`255 ≤ h` at `50%` accuracy!).
     - Feature-bottleneck hyperplane-arrangement blowup: any `d`-dimensional feature bottleneck
       feeding `h` hidden LTFs forces `2^255 < Secp256k1.n ≤ ∑_{k ≤ d+1} C(h, k) ≤ (h + 1)^(d + 1)`,
       giving **`32,768 ≤ h`** at `d = 16` and **`268,435,456 ≤ h`** at `d = 8`!
     - Full 1-hidden-layer `THR ∘ THR` wire & mixing floors:
       - Uncompressed 513-bit exact ECDLP: **`256 ≤ h`**, **`512 ≤ totalGates`**,
         **`257 ≤ layer1Wires`**, **`511 ≤ layer2Wires`**, **`768 ≤ totalWires`**, plus mandatory
         `(x, y)`-mixing hidden connectivity for every output bit `j ≠ 1` (`255/256` outputs!).
       - Compressed 257-bit exact ECDLP: **`256 ≤ h`**, **`3 ≤ maxLayer1FanIn`**,
         **`258 ≤ layer1Wires`**, **`512 ≤ layer2Wires`**, **`770 ≤ totalWires`**!

## Honest Scope Boundary
* Concrete single-key `secp256k1` breakthroughs past `3–4` gates hold unconditionally for
  `XOR_s ∘ LTF` (`≥ 9`), `AND_s ∘ LTF` (`≥ 64`), `OR_s ∘ LTF` (`≥ 64`), wire/fan-in floors on
  arbitrary `THR_s ∘ LTF` (`W ≥ 172`, `maxFanIn ≥ 9`, `64 ≤ s · W_16`), and multi-output
  1-hidden-layer exact ECDLP (`h ≥ 256`, `W ≥ 768`).
* Proving `s ≥ 1000` (or super-constant `s`) for completely unrestricted unbounded-weight
  `MAJ_s ∘ LTF` / `THR_s ∘ LTF` computing ONE single output bit of concrete 256-bit `secp256k1`
  (`isValidSecpXBool` or `lsb(k)`) remains open; our asymptotic Kane–Williams `Ω(N^{3/2}/log^{7/2} N)`
  gate and `Ω(N^2/log^3 N)` wire lower bounds apply to single-input `andreevFn` (and the
  multi-point `secp256k1AndreevLookup` pullback) at large `N`.
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.KaneWilliamsTC0Floor

open scoped BigOperators
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.RangeAvoidance
open RhoFloor.NaturalProofs
open RhoFloor.PTFFloor
open RhoFloor.PTFDepth2AndDeg3
open RhoFloor.PTFSensitivityFloor
open RhoFloor.MAJ3SpectralPush
open RhoFloor.MAJ3HigherOrderPush
open RhoFloor.DecisionTreeSpectralFloor
open RhoFloor.QuantumQueryFloor
open RhoFloor.Low16Cert
open RhoFloor.PTFDeg8All256Push
open RhoFloor.AndreevShrinkageFloor
open RhoFloor.TC0FunnelFloor

/-! ## Section 1: Real-Weight `LTF` & Depth-2 `THR ∘ LTF` / `MAJ ∘ LTF` / `TC0Circuit` Models -/

/-- Weighted real linear sum `∑ i : Fin n, if x i then w i else 0` on the Boolean cube `Cube n`. -/
def linSum {n : ℕ} (w : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ i : Fin n, if x i then w i else 0

/-- An arbitrary real-weight Linear Threshold Function (`LTF`) on `Cube n`. -/
structure RealLTF (n : ℕ) where
  w : Fin n → ℝ
  θ : ℝ

/-- Evaluate a `RealLTF n` on `x : Cube n`: `true` iff `θ ≤ ∑ i, if x i then w i else 0`. -/
noncomputable def RealLTF.eval {n : ℕ} (g : RealLTF n) (x : Cube n) : Bool :=
  open Classical in decide (g.θ ≤ linSum g.w x)

/-- Active input-wire support `supp(g) = {i : Fin n | g.w i ≠ 0}`. -/
noncomputable def RealLTF.support {n : ℕ} (g : RealLTF n) : Finset (Fin n) :=
  open Classical in Finset.univ.filter fun i => g.w i ≠ 0

/-- Number of active input wires (`|supp(g)|`) feeding into `g`. -/
noncomputable def RealLTF.fanIn {n : ℕ} (g : RealLTF n) : ℕ :=
  g.support.card

/-- Embed an integer-weight `PTFFloor.evalLTF` into `RealLTF n`. -/
def RealLTF.ofInt {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) : RealLTF n where
  w i := (w i : ℝ)
  θ := (θ : ℝ)

theorem RealLTF.ofInt_eval {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) (x : Cube n) :
    (RealLTF.ofInt w θ).eval x = evalLTF w θ x := by
  classical
  unfold RealLTF.eval RealLTF.ofInt linSum evalLTF
  have hsum : (∑ i : Fin n, if x i then (w i : ℝ) else 0) =
      ((∑ i : Fin n, if x i then w i else 0 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> simp
  rw [hsum]
  exact decide_eq_decide.mpr Int.cast_le

theorem linSum_eq_sum_support {n : ℕ} (g : RealLTF n) (x : Cube n) :
    linSum g.w x = ∑ i ∈ g.support, if x i then g.w i else 0 := by
  classical
  unfold linSum RealLTF.support
  rw [← Finset.sum_subset (Finset.subset_univ _)]
  intro i _ hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
  simp [hi]

theorem RealLTF.eval_eq_of_agree_support {n : ℕ} (g : RealLTF n) {x y : Cube n}
    (h : ∀ i ∈ g.support, x i = y i) : g.eval x = g.eval y := by
  classical
  unfold RealLTF.eval
  rw [linSum_eq_sum_support g x, linSum_eq_sum_support g y]
  congr 1
  have hs : (∑ i ∈ g.support, if x i then g.w i else 0) =
      ∑ i ∈ g.support, if y i then g.w i else 0 :=
    Finset.sum_congr rfl fun i hi => by rw [h i hi]
  rw [hs]

/-- Real-weight feature threshold gate `decide (θ ≤ ∑ i, w i * φ a i)`. -/
noncomputable def evalFeatureRealLTF {α : Type*} {d : ℕ} (φ : α → Fin d → ℝ)
    (w : Fin d → ℝ) (θ : ℝ) (a : α) : Bool :=
  open Classical in decide (θ ≤ ∑ i : Fin d, w i * φ a i)

theorem RealLTF.eval_eq_evalFeatureRealLTF {n : ℕ} (g : RealLTF n) (x : Cube n) :
    g.eval x = evalFeatureRealLTF (fun z i => boolToReal z i) g.w g.θ x := by
  classical
  unfold RealLTF.eval evalFeatureRealLTF linSum
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (g.θ ≤ ·) ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hx : x i <;> simp [boolToReal, bit, hx]

/-- Unrestricted single-input depth-2 threshold circuit `THR_s ∘ LTF` with `s` real-weight
bottom LTF gates and an arbitrary real-weight top LTF gate. -/
structure Depth2ThrCircuit (n s : ℕ) where
  bottom : Fin s → RealLTF n
  top : RealLTF s

/-- Evaluate a `Depth2ThrCircuit n s` on `x : Cube n`. -/
noncomputable def Depth2ThrCircuit.eval {n s : ℕ} (C : Depth2ThrCircuit n s) (x : Cube n) : Bool :=
  C.top.eval (fun m => (C.bottom m).eval x)

/-- Total active Layer-1 wire count `W = ∑ m : Fin s, |supp(bottom m)|`. -/
noncomputable def Depth2ThrCircuit.wireCount {n s : ℕ} (C : Depth2ThrCircuit n s) : ℕ :=
  ∑ m : Fin s, (C.bottom m).fanIn

/-- Maximum bottom-gate fan-in `max_{m : Fin s} |supp(bottom m)|`. -/
noncomputable def Depth2ThrCircuit.maxFanIn {n s : ℕ} (C : Depth2ThrCircuit n s) : ℕ :=
  Finset.univ.sup fun m : Fin s => (C.bottom m).fanIn

/-- Single-input unit-top-weight `MAJ_s ∘ LTF` (`TH_t^s ∘ LTF`) circuit. -/
structure Depth2MajCircuit (n s : ℕ) where
  bottom : Fin s → RealLTF n
  threshold : ℤ

/-- Evaluate a `Depth2MajCircuit n s` on `x : Cube n`. -/
noncomputable def Depth2MajCircuit.eval {n s : ℕ} (C : Depth2MajCircuit n s) (x : Cube n) : Bool :=
  open Classical in
  decide (C.threshold ≤ ∑ m : Fin s, if (C.bottom m).eval x then (1 : ℤ) else 0)

/-- Coerce `Depth2MajCircuit n s` to `Depth2ThrCircuit n s` preserving bottom gates and evaluation. -/
def Depth2MajCircuit.toDepth2Thr {n s : ℕ} (C : Depth2MajCircuit n s) : Depth2ThrCircuit n s where
  bottom := C.bottom
  top := { w := fun _ => 1, θ := (C.threshold : ℝ) }

theorem Depth2MajCircuit.toDepth2Thr_eval {n s : ℕ} (C : Depth2MajCircuit n s) (x : Cube n) :
    C.toDepth2Thr.eval x = C.eval x := by
  classical
  change decide ((C.threshold : ℝ) ≤ ∑ m : Fin s, if (C.bottom m).eval x then (1 : ℝ) else 0) =
    decide (C.threshold ≤ ∑ m : Fin s, if (C.bottom m).eval x then (1 : ℤ) else 0)
  have hsum : (∑ m : Fin s, if (C.bottom m).eval x then (1 : ℝ) else 0) =
      ((∑ m : Fin s, if (C.bottom m).eval x then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    cases (C.bottom m).eval x <;> simp
  rw [hsum]
  exact decide_eq_decide.mpr Int.cast_le

/-- Depth-2 circuit with `s` real-weight bottom LTFs and an ARBITRARY top Boolean combiner
`top : Cube s → Bool` (subsumes `THR ∘ LTF`, `MAJ ∘ LTF`, `SYM ∘ LTF`, `XOR ∘ LTF`, `OR ∘ LTF`,
`AND ∘ LTF`). -/
structure Depth2AnyCircuit (n s : ℕ) where
  bottom : Fin s → RealLTF n
  top : Cube s → Bool

noncomputable def Depth2AnyCircuit.eval {n s : ℕ} (C : Depth2AnyCircuit n s) (x : Cube n) : Bool :=
  C.top (fun m => (C.bottom m).eval x)

noncomputable def Depth2AnyCircuit.wireCount {n s : ℕ} (C : Depth2AnyCircuit n s) : ℕ :=
  ∑ m : Fin s, (C.bottom m).fanIn

/-- Coerce `Depth2ThrCircuit n s` to `Depth2AnyCircuit n s`. -/
noncomputable def Depth2ThrCircuit.toAny {n s : ℕ} (C : Depth2ThrCircuit n s) :
    Depth2AnyCircuit n s where
  bottom := C.bottom
  top := C.top.eval

@[simp] theorem Depth2ThrCircuit.toAny_eval {n s : ℕ} (C : Depth2ThrCircuit n s) (x : Cube n) :
    C.toAny.eval x = C.eval x := rfl

@[simp] theorem Depth2ThrCircuit.toAny_wireCount {n s : ℕ} (C : Depth2ThrCircuit n s) :
    C.toAny.wireCount = C.wireCount := rfl

/-! ### Exact Lossless Bridge From `RangeAvoidance.TC0Circuit n 2` to `Depth2ThrCircuit` -/

/-- Collapse a `TC0Layer (2 * n + 2) s` reading the base literals of `TC0DAG.base` into an
equivalent `RealLTF n` for each gate `g : Fin s`. -/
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
              have hne2 : idx.val ≠ n + i.val := by
                intro he; apply hi; apply Fin.ext; dsimp [i₀]; omega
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

private theorem baseListWeight_support_card_le {n : ℕ} (ws : List (Fin (2 * n + 2) × ℤ)) :
    (Finset.univ.filter fun i : Fin n => (baseListWeight ws i : ℝ) ≠ 0).card ≤ ws.length := by
  classical
  have hsub : (Finset.univ.filter fun i : Fin n => (baseListWeight ws i : ℝ) ≠ 0) ⊆
      (ws.filterMap fun p =>
        if h1 : p.1.val < n then some (⟨p.1.val, h1⟩ : Fin n)
        else if h2 : p.1.val < 2 * n then some (⟨p.1.val - n, by omega⟩ : Fin n)
        else none).toFinset := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Int.cast_eq_zero] at hi
    rw [List.mem_toFinset, List.mem_filterMap]
    by_contra hnone
    push Not at hnone
    apply hi
    unfold baseListWeight
    refine List.sum_eq_zero fun z hz => ?_
    rw [List.mem_map] at hz
    rcases hz with ⟨⟨idx, wt⟩, hmem, rfl⟩
    have hni := hnone (idx, wt) hmem
    by_cases h1 : idx.val = i.val
    · exfalso
      have hlt : idx.val < n := h1 ▸ i.isLt
      simp only [hlt, ↓reduceDIte] at hni
      exact hni (congrArg some (Fin.ext h1))
    · by_cases h2 : idx.val = n + i.val
      · exfalso
        have hlt1 : ¬ idx.val < n := by omega
        have hlt2 : idx.val < 2 * n := by have := i.isLt; omega
        simp only [hlt1, hlt2, ↓reduceDIte] at hni
        exact hni (congrArg some (Fin.ext (show idx.val - n = i.val by omega)))
      · simp [h1, h2]
  calc (Finset.univ.filter fun i : Fin n => (baseListWeight ws i : ℝ) ≠ 0).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := List.toFinset_card_le _
    _ ≤ ws.length := List.length_filterMap_le _ _

/-- Collapse a `TC0Layer s m` over `s` previous wires into `m` `RealLTF s` gates. -/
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
  unfold linSum layerGateToRealLTF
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
  unfold RealLTF.eval TC0Layer.eval
  rw [← weightedSum_eq_linSum_layerGate]
  exact decide_eq_decide.mpr Int.cast_le

/-- Total raw literal wires entering Layer 1 of a `TC0Circuit n 2`. -/
def tc0Depth2Layer1Wires {n : ℕ} : TC0Circuit n 2 → ℕ
  | .layer (.layer .base L1) _ => ∑ g, (L1.inputs g).length

/-- Exact lossless bridge: every `RangeAvoidance.TC0Circuit n 2` yields an equivalent
`Depth2ThrCircuit n (C.size - 1)` with exact same evaluation and `wireCount ≤ tc0Depth2Layer1Wires C`. -/
theorem tc0Circuit_depth2_to_depth2Thr {n : ℕ} (C : TC0Circuit n 2) :
    ∃ D : Depth2ThrCircuit n (C.size - 1),
      D.wireCount ≤ tc0Depth2Layer1Wires C ∧ ∀ x : Cube n, D.eval x = C.eval x := by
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
        let D0 : Depth2ThrCircuit n s :=
          { bottom := bot, top := layerGateToRealLTF L2 0 }
        have hbot_eval : ∀ (g : Fin s) (x : Cube n),
            (bot g).eval x = L1.eval (TC0DAG.base.evalWire x) g := by
          intro g x
          classical
          unfold RealLTF.eval TC0Layer.eval linSum bot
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
        have hwire0 : D0.wireCount ≤ ∑ g : Fin s, (L1.inputs g).length := by
          unfold Depth2ThrCircuit.wireCount RealLTF.fanIn RealLTF.support D0 bot
          exact Finset.sum_le_sum fun g _ => baseListWeight_support_card_le (L1.inputs g)
        have heval0 : ∀ x : Cube n,
            D0.eval x = TC0Circuit.eval (TC0DAG.layer (TC0DAG.layer (TC0DAG.base (n := n)) L1) L2) x := by
          intro x
          unfold Depth2ThrCircuit.eval TC0Circuit.eval TC0DAG.evalWire D0
          rw [layerGateToRealLTF_eval]
          congr 1
          funext g
          exact hbot_eval g x
        let D : Depth2ThrCircuit n ((TC0DAG.layer (TC0DAG.layer (TC0DAG.base (n := n)) L1) L2).size - 1) :=
          { bottom := fun g => bot (Fin.cast hsize g)
            top := { w := fun g => D0.top.w (Fin.cast hsize g), θ := D0.top.θ } }
        refine ⟨D, ?_, ?_⟩
        · have hwire : D.wireCount = D0.wireCount := by
            unfold Depth2ThrCircuit.wireCount D D0
            exact Fintype.sum_equiv (finCongr hsize) _ _ (fun _ => rfl)
          rw [hwire]
          simpa [tc0Depth2Layer1Wires] using hwire0
        · intro x
          have hev : D.eval x = D0.eval x := by
            classical
            unfold Depth2ThrCircuit.eval RealLTF.eval linSum D D0
            refine decide_eq_decide.mpr (iff_of_eq (congrArg (D0.top.θ ≤ ·) ?_))
            exact Fintype.sum_equiv (finCongr hsize) _ _ (fun _ => rfl)
          rw [hev]
          exact heval0 x

/-! ## Section 2: Pillar 1A — LYM, Sperner, Exact Erdős–Littlewood–Offord & Sharp LTF Influence -/

/-- **LYM Antichain Inequality** on `Finset (Fin n)`:
`∑ A ∈ ℱ, (Nat.choose n A.card : ℝ)⁻¹ ≤ 1`. -/
theorem lym_antichain_ineq {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) :
    ∑ A ∈ ℱ, ((Nat.choose n A.card : ℝ))⁻¹ ≤ 1 := by
  simpa using (Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℝ) hℱ)

/-- **Sperner's Theorem** on `Finset (Fin n)`:
every antichain `ℱ` has cardinality at most `C(n, ⌊n/2⌋)`. -/
theorem sperner_antichain_card_le {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) :
    ℱ.card ≤ Nat.choose n (n / 2) := by
  simpa using hℱ.sperner

/-- Elementary exact central-binomial identity:
`(m + 1) * C(2m + 2, m + 1) = 2 * (2m + 1) * C(2m, m)`. -/
private theorem central_binom_step_even (m : ℕ) :
    (m + 1) * Nat.choose (2 * m + 2) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at this
    exact this
  have h2 : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
    rw [Nat.choose_succ_succ, hsym]; ring
  have h3 : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
    rw [← hsym]
    have := Nat.add_one_mul_choose_eq (2 * m) m
    linarith
  rw [h2]
  linarith

private theorem central_binom_even_sq_mul_le (m : ℕ) :
    (Nat.choose (2 * m) m) ^ 2 * (2 * m + 1) ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep := central_binom_step_even m
      have hsq : ((m + 1) ^ 2) * ((Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (2 * (m + 1) + 1)) ≤
          ((m + 1) ^ 2) * 4 ^ (2 * (m + 1)) := by
        have h1 : (m + 1) ^ 2 * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 =
            4 * (2 * m + 1) ^ 2 * (Nat.choose (2 * m) m) ^ 2 := by
          have : ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) ^ 2 =
              (2 * (2 * m + 1) * Nat.choose (2 * m) m) ^ 2 := congrArg (· ^ 2) hstep
          calc (m + 1) ^ 2 * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2
              = ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) ^ 2 := by ring_nf
            _ = (2 * (2 * m + 1) * Nat.choose (2 * m) m) ^ 2 := this
            _ = 4 * (2 * m + 1) ^ 2 * (Nat.choose (2 * m) m) ^ 2 := by ring
        have hineq : (2 * m + 1) * (2 * m + 3) ≤ (2 * m + 2) ^ 2 := by nlinarith
        calc (m + 1) ^ 2 * ((Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (2 * (m + 1) + 1))
            = (m + 1) ^ 2 * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (2 * m + 3) := by ring
          _ = 4 * ((2 * m + 1) * (2 * m + 3)) * ((Nat.choose (2 * m) m) ^ 2 * (2 * m + 1)) := by
              rw [h1]; ring
          _ ≤ 4 * ((2 * m + 2) ^ 2) * 4 ^ (2 * m) := by
              have hA := Nat.mul_le_mul_left 4 hineq
              exact Nat.mul_le_mul hA ih
          _ = (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
              have hp : 4 ^ (2 * (m + 1)) = 16 * 4 ^ (2 * m) := by
                rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
              rw [hp]; ring
      exact Nat.le_of_mul_le_mul_left hsq (by positivity)

/-- **Exact Elementary Central-Binomial Ceiling** (no Stirling needed!):
for EVERY `k : ℕ`, `C(k, ⌊k/2⌋)² · (k + 1) ≤ 4^k`. -/
theorem central_binom_sq_mul_le_four_pow (k : ℕ) :
    (Nat.choose k (k / 2)) ^ 2 * (k + 1) ≤ 4 ^ k := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv, show m + m = 2 * m by omega]
    exact central_binom_even_sq_mul_le m
  · subst hm
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have h2 : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
      rw [Nat.choose_succ_succ]
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
        have hsub : 2 * m + 1 - m = m + 1 := by omega
        rwa [hsub] at this
      rw [hsym]; ring
    have heven := central_binom_even_sq_mul_le (m + 1)
    have hmul : 4 * ((Nat.choose (2 * m + 1) m) ^ 2 * (2 * m + 1 + 1)) ≤ 4 * 4 ^ (2 * m + 1) := by
      calc 4 * ((Nat.choose (2 * m + 1) m) ^ 2 * (2 * m + 1 + 1))
          = (2 * Nat.choose (2 * m + 1) m) ^ 2 * (2 * m + 2) := by ring
        _ = (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (2 * m + 2) := by
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, h2]
        _ ≤ (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (2 * (m + 1) + 1) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ 4 ^ (2 * (m + 1)) := heven
        _ = 4 * 4 ^ (2 * m + 1) := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
    exact Nat.le_of_mul_le_mul_left hmul (by decide)

/-- Real square-root central-binomial bound: `C(k, ⌊k/2⌋) / 2^k ≤ 1 / √(k + 1)`. -/
theorem central_binom_div_two_pow_le_inv_sqrt (k : ℕ) :
    (Nat.choose k (k / 2) : ℝ) / (2 : ℝ) ^ k ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpos2 : (0 : ℝ) < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ hpos1 hpos2, one_mul]
  have hsq : ((Nat.choose k (k / 2) : ℝ) * Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
    exact_mod_cast central_binom_sq_mul_le_four_pow k
  exact le_of_sq_le_sq hsq (by positivity)

/-- Number of Boolean cube points `x ∈ Cube n` whose linear form `linSum w x` lands in the
half-open interval `[t, t + L)`. -/
noncomputable def slabCount {n : ℕ} (w : Fin n → ℝ) (t L : ℝ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun x : Cube n => t ≤ linSum w x ∧ linSum w x < t + L).card

/-- **Exact Erdős (1945) Littlewood–Offord Anti-Concentration Theorem:**
For ANY real weights `w : Fin n → ℝ`, ANY subset `S ⊆ Fin n` of size `k = S.card` with
`∀ i ∈ S, δ ≤ |w i|` (`δ > 0`), and ANY `t : ℝ`, the number of Boolean cube points `x ∈ Cube n`
with `t ≤ ∑ i, (if x i then w i else 0) < t + δ` is at most `C(k, ⌊k/2⌋) · 2^(n - k)`. -/
theorem erdos_littlewood_offord_exact {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) {δ : ℝ}
    (hS : ∀ i ∈ S, δ ≤ |w i|) (t : ℝ) :
    slabCount w t δ ≤ Nat.choose S.card (S.card / 2) * 2 ^ (n - S.card) := by
  classical
  unfold slabCount
  -- Step 1: Flip signs on coordinates `i ∈ S` with `w i < 0` so all weights on `S` become `|w i| ≥ δ`.
  let flipS : Cube n ≃ Cube n :=
    { toFun := fun x i => if i ∈ S ∧ w i < 0 then !(x i) else x i
      invFun := fun x i => if i ∈ S ∧ w i < 0 then !(x i) else x i
      left_inv := fun x => by
        funext i; by_cases h : i ∈ S ∧ w i < 0 <;> simp [h]
      right_inv := fun x => by
        funext i; by_cases h : i ∈ S ∧ w i < 0 <;> simp [h] }
  let offset : ℝ := ∑ i ∈ S, if w i < 0 then w i else 0
  let wPos : Fin n → ℝ := fun i => if i ∈ S then |w i| else w i
  have hsum_flip : ∀ y : Cube n, linSum w (flipS y) = offset + linSum wPos y := by
    intro y
    unfold linSum offset wPos flipS
    simp only [Equiv.coe_fn_mk]
    have hsplit : (∑ i : Fin n, if (if i ∈ S ∧ w i < 0 then !(y i) else y i) then w i else 0) =
        (∑ i ∈ S, if (if w i < 0 then !(y i) else y i) then w i else 0) +
        (∑ i ∈ Sᶜ, if y i then w i else 0) := by
      rw [← Finset.sum_add_sum_compl S]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => by simp [hi]
      · refine Finset.sum_congr rfl fun i hi => by
          have hni : i ∉ S := Finset.mem_compl.mp hi
          simp [hni]
    have hsplit2 : (∑ i : Fin n, if y i then (if i ∈ S then |w i| else w i) else 0) =
        (∑ i ∈ S, if y i then |w i| else 0) + (∑ i ∈ Sᶜ, if y i then w i else 0) := by
      rw [← Finset.sum_add_sum_compl S]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => by simp [hi]
      · refine Finset.sum_congr rfl fun i hi => by
          have hni : i ∉ S := Finset.mem_compl.mp hi
          simp [hni]
    rw [hsplit, hsplit2, ← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hneg : w i < 0
    · rw [abs_of_neg hneg]
      cases y i <;> simp [hneg]
    · have hnn : 0 ≤ w i := not_lt.mp hneg
      rw [abs_of_nonneg hnn]
      cases y i <;> simp [hneg]
  -- Biject the slab via `flipS` onto the positive-on-`S` slab at `t' = t - offset`.
  let t' : ℝ := t - offset
  let slabOrig := Finset.univ.filter fun x : Cube n => t ≤ linSum w x ∧ linSum w x < t + δ
  let slabPos := Finset.univ.filter fun y : Cube n => t' ≤ linSum wPos y ∧ linSum wPos y < t' + δ
  have hcard_eq : slabOrig.card = slabPos.card := by
    refine Finset.card_bij (fun x _ => flipS.symm x) ?_ ?_ ?_
    · intro x hx
      simp only [slabOrig, slabPos, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have heq := hsum_flip (flipS.symm x)
      rw [Equiv.apply_symm_apply] at heq
      constructor <;> linarith
    · intro x₁ _ x₂ _ h; exact flipS.symm.injective h
    · intro y hy
      refine ⟨flipS y, ?_, flipS.symm_apply_apply y⟩
      simp only [slabOrig, slabPos, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hsum_flip y]
      constructor <;> linarith
  change slabOrig.card ≤ _
  rw [hcard_eq]
  -- Step 2: Fiber `slabPos` by the restriction `z : {i // i ∉ S} → Bool` on `Sᶜ`.
  let proj : Cube n → ({i : Fin n // i ∉ S} → Bool) := fun y i => y i.1
  have hfiber : slabPos.card =
      ∑ z : ({i : Fin n // i ∉ S} → Bool), (slabPos.filter fun y => proj y = z).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext y; simp
    · intro z₁ _ z₂ _ hne
      change Disjoint (slabPos.filter fun y => proj y = z₁) (slabPos.filter fun y => proj y = z₂)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      exact hne (h1.symm.trans h2)
  rw [hfiber]
  -- Step 3: Each fiber is an antichain in `Finset {i // i ∈ S}`, hence has card ≤ `C(|S|, |S|/2)`.
  have hfiber_le : ∀ z : ({i : Fin n // i ∉ S} → Bool),
      (slabPos.filter fun y => proj y = z).card ≤ Nat.choose S.card (S.card / 2) := by
    intro z
    let toSet : Cube n → Finset {i : Fin n // i ∈ S} :=
      fun y => Finset.univ.filter fun i => y i.1 = true
    let ℱ : Finset (Finset {i : Fin n // i ∈ S}) :=
      (slabPos.filter fun y => proj y = z).image toSet
    have hinj : Set.InjOn toSet (slabPos.filter fun y => proj y = z : Set (Cube n)) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have hz₁ : proj y₁ = z := (Finset.mem_filter.mp hy₁).2
      have hz₂ : proj y₂ = z := (Finset.mem_filter.mp hy₂).2
      funext i
      by_cases hi : i ∈ S
      · have hmem : (⟨i, hi⟩ : {j // j ∈ S}) ∈ toSet y₁ ↔ (⟨i, hi⟩ : {j // j ∈ S}) ∈ toSet y₂ := by
          rw [heq]
        simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact Bool.eq_iff_iff.mpr hmem
      · have h1 := congrFun hz₁ ⟨i, hi⟩
        have h2 := congrFun hz₂ ⟨i, hi⟩
        exact h1.trans h2.symm
    have hcard_ℱ : (slabPos.filter fun y => proj y = z).card = ℱ.card :=
      (Finset.card_image_of_injOn hinj).symm
    rw [hcard_ℱ]
    have hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset {i : Fin n // i ∈ S})) := by
      intro A hA B hB hne hsub
      rcases Finset.mem_image.mp hA with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨y₂, hy₂, rfl⟩
      have hssub : toSet y₁ ⊂ toSet y₂ := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      obtain ⟨i₀, hi₀_mem2, hi₀_nmem1⟩ := Finset.exists_of_ssubset hssub
      have hz₁ : proj y₁ = z := (Finset.mem_filter.mp hy₁).2
      have hz₂ : proj y₂ = z := (Finset.mem_filter.mp hy₂).2
      have hslab₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).2
      have hslab₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).2
      -- Compute `linSum wPos y₂ - linSum wPos y₁ ≥ |w i₀.1| ≥ δ`.
      have hdiff : δ ≤ linSum wPos y₂ - linSum wPos y₁ := by
        unfold linSum
        rw [← Finset.sum_sub_distrib]
        have hterm_nn : ∀ i : Fin n,
            0 ≤ (if y₂ i then wPos i else 0) - (if y₁ i then wPos i else 0) := by
          intro i
          by_cases hi : i ∈ S
          · have hwi : 0 ≤ wPos i := by simp [wPos, hi]
            by_cases hy1i : y₁ i = true
            · have him1 : (⟨i, hi⟩ : {j // j ∈ S}) ∈ toSet y₁ := by simp [toSet, hy1i]
              have him2 : (⟨i, hi⟩ : {j // j ∈ S}) ∈ toSet y₂ := hsub him1
              have hy2i : y₂ i = true := (Finset.mem_filter.mp him2).2
              simp [hy1i, hy2i]
            · have hy1f : y₁ i = false := Bool.eq_false_iff.mpr hy1i
              cases y₂ i <;> simp [hy1f, hwi]
          · have heqi : y₁ i = y₂ i :=
              (congrFun hz₁ ⟨i, hi⟩).trans (congrFun hz₂ ⟨i, hi⟩).symm
            simp [heqi]
        have hi₀_term : δ ≤ (if y₂ i₀.1 then wPos i₀.1 else 0) -
            (if y₁ i₀.1 then wPos i₀.1 else 0) := by
          have hy2 : y₂ i₀.1 = true := (Finset.mem_filter.mp hi₀_mem2).2
          have hy1 : y₁ i₀.1 = false := by
            by_contra hc
            have ht : y₁ i₀.1 = true := by cases h : y₁ i₀.1 <;> simp_all
            exact hi₀_nmem1 (by simp [toSet, ht])
          simp only [hy2, ↓reduceIte, hy1, Bool.false_eq_true, sub_zero, wPos, i₀.2]
          exact hS i₀.1 i₀.2
        exact hi₀_term.trans (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₀.1))
      linarith [hslab₁.1, hslab₂.2]
    have hsp := hanti.sperner
    simpa [Fintype.card_coe] using hsp
  calc ∑ z : ({i : Fin n // i ∉ S} → Bool), (slabPos.filter fun y => proj y = z).card
      ≤ ∑ _z : ({i : Fin n // i ∉ S} → Bool), Nat.choose S.card (S.card / 2) :=
        Finset.sum_le_sum fun z _ => hfiber_le z
    _ = Fintype.card ({i : Fin n // i ∉ S} → Bool) * Nat.choose S.card (S.card / 2) := by
        simp [Finset.sum_const]
    _ = Nat.choose S.card (S.card / 2) * 2 ^ (n - S.card) := by
        rw [mul_comm, Fintype.card_fun, Fintype.card_bool]
        congr 2
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- **Square-Root Erdős–Littlewood–Offord Bound:**
under the hypotheses of `erdos_littlewood_offord_exact`, at most `2^n / √(|S| + 1)` cube points
land in `[t, t + δ)`. -/
theorem erdos_littlewood_offord_sqrt {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) {δ : ℝ}
    (hS : ∀ i ∈ S, δ ≤ |w i|) (t : ℝ) :
    (slabCount w t δ : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt ((S.card : ℝ) + 1) := by
  have hex : (slabCount w t δ : ℝ) ≤
      (Nat.choose S.card (S.card / 2) : ℝ) * (2 : ℝ) ^ (n - S.card) := by
    exact_mod_cast erdos_littlewood_offord_exact w S hS t
  have hle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hpow : (2 : ℝ) ^ S.card * (2 : ℝ) ^ (n - S.card) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hcb := central_binom_div_two_pow_le_inv_sqrt S.card
  calc (slabCount w t δ : ℝ)
      ≤ ((Nat.choose S.card (S.card / 2) : ℝ) / (2 : ℝ) ^ S.card) *
          ((2 : ℝ) ^ S.card * (2 : ℝ) ^ (n - S.card)) := by
          have hpos : (2 : ℝ) ^ S.card ≠ 0 := by positivity
          field_simp [hpos]
          exact hex
    _ ≤ (1 / Real.sqrt ((S.card : ℝ) + 1)) * (2 : ℝ) ^ n := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_right hcb (by positivity)
    _ = (2 : ℝ) ^ n / Real.sqrt ((S.card : ℝ) + 1) := by ring

/-- **Multi-Interval Erdős–Littlewood–Offord Cover:**
covering `[t, t + L)` with `L ≤ m * δ` by `m` half-open intervals of width `δ`. -/
theorem erdos_littlewood_offord_interval_cover {n m : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n))
    {δ L : ℝ} (hδ : 0 < δ) (hS : ∀ i ∈ S, δ ≤ |w i|) (hL : L ≤ (m : ℝ) * δ) (t : ℝ) :
    (slabCount w t L : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ n / Real.sqrt ((S.card : ℝ) + 1) := by
  classical
  let A := Finset.univ.filter fun x : Cube n => t ≤ linSum w x ∧ linSum w x < t + L
  let B : Fin m → Finset (Cube n) := fun j =>
    Finset.univ.filter fun x : Cube n =>
      t + (j.val : ℝ) * δ ≤ linSum w x ∧ linSum w x < t + (j.val : ℝ) * δ + δ
  have hsub : A ⊆ Finset.univ.biUnion B := by
    intro x hx
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hnn : 0 ≤ (linSum w x - t) / δ := div_nonneg (by linarith) hδ.le
    let idx : ℕ := Nat.floor ((linSum w x - t) / δ)
    have hidx_lt : idx < m := by
      have hdiv_lt : (linSum w x - t) / δ < (m : ℝ) := (div_lt_iff₀ hδ).mpr (by linarith)
      exact (Nat.floor_lt hnn).mpr hdiv_lt
    refine Finset.mem_biUnion.mpr ⟨⟨idx, hidx_lt⟩, Finset.mem_univ _, ?_⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlo : (idx : ℝ) ≤ (linSum w x - t) / δ := Nat.floor_le hnn
    have hhi : (linSum w x - t) / δ < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo' : (idx : ℝ) * δ ≤ linSum w x - t := (le_div_iff₀ hδ).mp hlo
    have hhi' : linSum w x - t < ((idx : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hhi
    constructor <;> linarith
  have hcard : (slabCount w t L : ℝ) ≤ ∑ j : Fin m, (slabCount w (t + (j.val : ℝ) * δ) δ : ℝ) := by
    have hA : slabCount w t L = A.card := by unfold slabCount; congr 1
    have hB : ∀ j : Fin m, slabCount w (t + (j.val : ℝ) * δ) δ = (B j).card := fun j => by
      unfold slabCount; congr 1
    simp_rw [hA, hB]
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (slabCount w t L : ℝ)
      ≤ ∑ j : Fin m, (slabCount w (t + (j.val : ℝ) * δ) δ : ℝ) := hcard
    _ ≤ ∑ _j : Fin m, ((2 : ℝ) ^ n / Real.sqrt ((S.card : ℝ) + 1)) :=
        Finset.sum_le_sum fun j _ => erdos_littlewood_offord_sqrt w S hS (t + (j.val : ℝ) * δ)
    _ = (m : ℝ) * (2 : ℝ) ^ n / Real.sqrt ((S.card : ℝ) + 1) := by
        simp [Finset.sum_const, mul_div_assoc]

/-! ### Exact Sharp Monotone & `LTF` Total Influence (`I(g) ≤ d · C(d-1, ⌊(d-1)/2⌋) / 2^(d-1) ≤ √d`) -/

/-- Exact total influence `I(f) = (1 / 2^n) ∑_i |{x : f x ≠ f (flipBit i x)}|` of `f : Cube n → Bool`. -/
noncomputable def totalInfluence {n : ℕ} (f : Cube n → Bool) : ℝ :=
  open Classical in
  (∑ i : Fin n, ((Finset.univ.filter fun x : Cube n => f x ≠ f (flipBit i x)).card : ℝ)) /
    (2 : ℝ) ^ n

theorem totalInfluence_eq_averageSensitivity {n : ℕ} (f : Cube n → Bool) :
    totalInfluence f = PTFSensitivityFloor.averageSensitivity (PTFSensitivityFloor.boolSign ∘ f) := by
  classical
  unfold totalInfluence PTFSensitivityFloor.averageSensitivity PTFSensitivityFloor.sensitiveVertices
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine congrArg Nat.cast (congrArg Finset.card ?_)
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, flipBit]
  cases f x <;> cases f (PTFSensitivityFloor.flip i x) <;>
    simp [PTFSensitivityFloor.boolSign] <;> norm_num

/-- Number of directed up-boundary edges `(A, i)` (`i ∉ A`, `g A = false`, `g (insert i A) = true`)
for `g : Finset (Fin n) → Bool`. -/
noncomputable def monotoneBoundaryCount {n : ℕ} (g : Finset (Fin n) → Bool) : ℕ :=
  open Classical in
  (Finset.univ.filter fun e : Finset (Fin n) × Fin n =>
    e.2 ∉ e.1 ∧ g e.1 = false ∧ g (insert e.2 e.1) = true).card

/-- Maximal-chain double counting on `Fin n`: for ANY monotone Boolean function
`g : Finset (Fin n) → Bool` (`n ≥ 1`), the number of directed up-boundary edges
`{(A, i) | i ∉ A ∧ g A = false ∧ g (insert i A) = true}` is at most `n * C(n - 1, (n - 1) / 2)`. -/
theorem monotone_boundary_edges_le {n : ℕ} (hn : 1 ≤ n) (g : Finset (Fin n) → Bool)
    (hmono : ∀ A B : Finset (Fin n), A ⊆ B → g A = true → g B = true) :
    monotoneBoundaryCount g ≤ n * Nat.choose (n - 1) ((n - 1) / 2) := by
  classical
  unfold monotoneBoundaryCount
  let E : Finset (Finset (Fin n) × Fin n) :=
    Finset.univ.filter fun e => e.2 ∉ e.1 ∧ g e.1 = false ∧ g (insert e.2 e.1) = true
  change E.card ≤ _
  let prefixSet (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
    (Finset.univ.filter fun j : Fin n => j.val < k).image π
  let hits (e : Finset (Fin n) × Fin n) (π : Equiv.Perm (Fin n)) : Prop :=
    ∃ hk : e.1.card < n, prefixSet π e.1.card = e.1 ∧ π ⟨e.1.card, hk⟩ = e.2
  -- (1) Each permutation `π` hits at most ONE boundary edge `e ∈ E` (by monotonicity of `g`).
  have hperm_le_one : ∀ π : Equiv.Perm (Fin n), (E.filter fun e => hits e π).card ≤ 1 := by
    intro π
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
    obtain ⟨he₁E, hk₁, hp₁, hπ₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂E, hk₂, hp₂, hπ₂⟩ := Finset.mem_filter.mp he₂
    have hg₁ := (Finset.mem_filter.mp he₁E).2
    have hg₂ := (Finset.mem_filter.mp he₂E).2
    have hcard_eq : e₁.1.card = e₂.1.card := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : insert e₁.2 e₁.1 ⊆ e₂.1 := by
          rw [← hp₁, ← hp₂, ← hπ₁]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, prefixSet] at hx ⊢
          rcases hx with rfl | ⟨j, hj, rfl⟩
          · exact ⟨⟨e₁.1.card, hk₁⟩, hlt, rfl⟩
          · exact ⟨j, lt_trans hj hlt, rfl⟩
        have htrue := hmono _ _ hsub hg₁.2.2
        rw [hg₂.2.1] at htrue
        exact Bool.noConfusion htrue
      · have hsub : insert e₂.2 e₂.1 ⊆ e₁.1 := by
          rw [← hp₁, ← hp₂, ← hπ₂]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, prefixSet] at hx ⊢
          rcases hx with rfl | ⟨j, hj, rfl⟩
          · exact ⟨⟨e₂.1.card, hk₂⟩, hgt, rfl⟩
          · exact ⟨j, lt_trans hj hgt, rfl⟩
        have htrue := hmono _ _ hsub hg₂.2.2
        rw [hg₁.2.1] at htrue
        exact Bool.noConfusion htrue
    apply Prod.ext
    · rw [← hp₁, ← hp₂, hcard_eq]
    · rw [← hπ₁, ← hπ₂]; congr 1; exact Fin.ext hcard_eq
  -- (2) Each edge `e = (A, i) ∈ E` is hit by exactly `|A|! * (n - 1 - |A|)!` permutations `π`.
  have hedge_card : ∀ e ∈ E,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => hits e π).card =
        e.1.card.factorial * (n - 1 - e.1.card).factorial := by
    intro e he
    have hni : e.2 ∉ e.1 := (Finset.mem_filter.mp he).2.1
    set k := e.1.card with hk_def
    have hk_lt : k < n := by
      have hcard_ins : (insert e.2 e.1).card = k + 1 := Finset.card_insert_of_notMem hni
      have hle : (insert e.2 e.1).card ≤ n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      omega
    let LIdx := {j : Fin n // j.val < k}
    let RIdx := {j : Fin n // k < j.val}
    let LVal := {x : Fin n // x ∈ e.1}
    let RVal := {x : Fin n // x ∉ insert e.2 e.1}
    have hcard_LIdx : Fintype.card LIdx = k := by
      rw [Fintype.card_subtype]
      have hbij : (Finset.univ.filter fun j : Fin n => j.val < k).card =
          (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin k))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
        · intro j _
          exact ⟨⟨j.val, lt_trans j.isLt hk_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hcard_LVal : Fintype.card LVal = k := by simp [LVal, hk_def]
    have hcard_RIdx : Fintype.card RIdx = n - 1 - k := by
      rw [Fintype.card_subtype]
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => j.val < k)
          (insert (⟨k, hk_lt⟩ : Fin n) (Finset.univ.filter fun j : Fin n => k < j.val)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj1 hj2
        rcases hj2 with rfl | hj2
        · exact lt_irrefl k hj1
        · exact absurd (lt_trans hj1 hj2) (lt_irrefl _)
      have hunion : (Finset.univ.filter fun j : Fin n => j.val < k) ∪
          insert (⟨k, hk_lt⟩ : Fin n) (Finset.univ.filter fun j : Fin n => k < j.val) = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, iff_true]
        rcases lt_trichotomy j.val k with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr h)
      have hnotmem : (⟨k, hk_lt⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => k < j.val) := by
        simp
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hnotmem,
          Finset.card_univ, Fintype.card_fin] at hc
      have hL : (Finset.univ.filter fun j : Fin n => j.val < k).card = k := by
        simpa [LIdx, Fintype.card_subtype] using hcard_LIdx
      omega
    have hcard_RVal : Fintype.card RVal = n - 1 - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
          Finset.card_insert_of_notMem hni]
      omega
    let eL : LIdx ≃ LVal := Fintype.equivOfCardEq (hcard_LIdx.trans hcard_LVal.symm)
    let eR : RIdx ≃ RVal := Fintype.equivOfCardEq (hcard_RIdx.trans hcard_RVal.symm)
    have hcard_prod : Fintype.card ((LIdx ≃ LVal) × (RIdx ≃ RVal)) =
        k.factorial * (n - 1 - k).factorial := by
      rw [Fintype.card_prod]
      have h1 : Fintype.card (LIdx ≃ LVal) = k.factorial := by
        rw [Fintype.card_equiv eL, hcard_LIdx]
      have h2 : Fintype.card (RIdx ≃ RVal) = (n - 1 - k).factorial := by
        rw [Fintype.card_equiv eR, hcard_RIdx]
      rw [h1, h2]
    rw [← hcard_prod, ← Finset.card_univ]
    refine Finset.card_bij
      (fun π hπ =>
        let hhit := (Finset.mem_filter.mp hπ).2
        let fL : LIdx ≃ LVal :=
          Equiv.ofBijective
            (fun j => ⟨π j.1, by
              rcases hhit with ⟨_, hp, _⟩
              rw [← hp]
              exact Finset.mem_image.mpr ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun a b hab => Subtype.ext (π.injective (congrArg Subtype.val hab)),
               hcard_LIdx.trans hcard_LVal.symm⟩)
        let fR : RIdx ≃ RVal :=
          Equiv.ofBijective
            (fun j => ⟨π j.1, by
              rcases hhit with ⟨hk', hp, hπk⟩
              intro hmem
              rcases Finset.mem_insert.mp hmem with heq | hmem1
              · have := π.injective (heq.trans hπk.symm)
                have hval : j.1.val = k := congrArg Fin.val this
                exact ne_of_gt j.2 hval
              · rw [← hp] at hmem1
                rcases Finset.mem_image.mp hmem1 with ⟨j', hj', heq⟩
                have := π.injective heq
                have hj'lt : j'.val < k := (Finset.mem_filter.mp hj').2
                have hjgt : k < j.1.val := j.2
                have hval : j'.val = j.1.val := congrArg Fin.val this
                omega⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun a b hab => Subtype.ext (π.injective (congrArg Subtype.val hab)),
               hcard_RIdx.trans hcard_RVal.symm⟩)
        (fL, fR))
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have hhit₁ := (Finset.mem_filter.mp hπ₁).2
      have hhit₂ := (Finset.mem_filter.mp hπ₂).2
      ext j
      rcases lt_trichotomy j.val k with hlt | hjeq | hgt
      · exact congrArg (fun f : LIdx ≃ LVal => (f ⟨j, hlt⟩).1.val) h1
      · rcases hhit₁ with ⟨hk₁, _, hπk₁⟩
        rcases hhit₂ with ⟨hk₂, _, hπk₂⟩
        have hj : j = ⟨k, hk_lt⟩ := Fin.ext hjeq
        rw [hj]
        have h1' : π₁ ⟨k, hk_lt⟩ = e.2 := by simpa [hk_def] using hπk₁
        have h2' : π₂ ⟨k, hk_lt⟩ = e.2 := by simpa [hk_def] using hπk₂
        exact congrArg Fin.val (h1'.trans h2'.symm)
      · exact congrArg (fun f : RIdx ≃ RVal => (f ⟨j, hgt⟩).1.val) h2
    · rintro ⟨fL, fR⟩ _
      let fwd : Fin n → Fin n := fun j =>
        if hlt : j.val < k then (fL ⟨j, hlt⟩).1
        else if hgt : k < j.val then (fR ⟨j, hgt⟩).1
        else e.2
      have hfwd_inj : Function.Injective fwd := by
        intro j₁ j₂ hjeq
        dsimp only [fwd] at hjeq
        by_cases h1 : j₁.val < k <;> by_cases h2 : j₂.val < k
        · simp only [h1, h2, ↓reduceDIte] at hjeq
          exact congrArg Subtype.val (fL.injective (Subtype.ext hjeq))
        · by_cases h2' : k < j₂.val
          · simp only [h1, h2, h2', ↓reduceDIte] at hjeq
            have hm1 := (fL ⟨j₁, h1⟩).2
            have hm2 := (fR ⟨j₂, h2'⟩).2
            exfalso; exact hm2 (Finset.mem_insert_of_mem (hjeq ▸ hm1))
          · simp only [h1, h2, h2', ↓reduceDIte] at hjeq
            exfalso; exact hni (hjeq ▸ (fL ⟨j₁, h1⟩).2)
        · by_cases h1' : k < j₁.val
          · simp only [h1, h1', h2, ↓reduceDIte] at hjeq
            have hm1 := (fR ⟨j₁, h1'⟩).2
            have hm2 := (fL ⟨j₂, h2⟩).2
            exfalso; exact hm1 (Finset.mem_insert_of_mem (hjeq.symm ▸ hm2))
          · simp only [h1, h1', h2, ↓reduceDIte] at hjeq
            exfalso; exact hni (hjeq.symm ▸ (fL ⟨j₂, h2⟩).2)
        · by_cases h1' : k < j₁.val <;> by_cases h2' : k < j₂.val
          · simp only [h1, h1', h2, h2', ↓reduceDIte] at hjeq
            exact congrArg Subtype.val (fR.injective (Subtype.ext hjeq))
          · simp only [h1, h1', h2, h2', ↓reduceDIte] at hjeq
            exfalso
            have hm1 : (fR ⟨j₁, h1'⟩).1 ∉ insert e.2 e.1 := (fR ⟨j₁, h1'⟩).2
            rw [hjeq] at hm1
            exact hm1 (Finset.mem_insert_self _ _)
          · simp only [h1, h1', h2, h2', ↓reduceDIte] at hjeq
            exfalso
            have hm2 : (fR ⟨j₂, h2'⟩).1 ∉ insert e.2 e.1 := (fR ⟨j₂, h2'⟩).2
            rw [← hjeq] at hm2
            exact hm2 (Finset.mem_insert_self _ _)
          · exact Fin.ext (by omega)
      let π : Equiv.Perm (Fin n) := Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfwd_inj)
      have hπ_hits : hits e π := by
        refine ⟨hk_lt, ?_, ?_⟩
        · ext x
          simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩
            change fwd j ∈ e.1
            have hj' : j.val < k := hj
            simp only [fwd, dite_eq_left hj']
            exact (fL ⟨j, hj'⟩).2
          · intro hx
            refine ⟨(fL.symm ⟨x, hx⟩).1, (fL.symm ⟨x, hx⟩).2, ?_⟩
            change fwd (fL.symm ⟨x, hx⟩).1 = x
            simp only [fwd, dite_eq_left (fL.symm ⟨x, hx⟩).2]
            exact congrArg Subtype.val (fL.apply_symm_apply ⟨x, hx⟩)
        · change fwd ⟨k, hk_lt⟩ = e.2
          simp [fwd]
      refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ_hits⟩, ?_⟩
      ext j
      · change (fwd j.1).val = (fL j).1.val
        simp [fwd, dite_eq_left j.2]
      · change (fwd j.1).val = (fR j).1.val
        have hnot : ¬ j.1.val < k := by have := j.2; omega
        simp [fwd, dite_eq_right hnot, dite_eq_left j.2]
  -- (3) Double-count pairs `(e, π)` with `e ∈ E` and `hits e π`.
  have hdouble :
      ∑ e ∈ E, (Finset.univ.filter fun π : Equiv.Perm (Fin n) => hits e π).card =
        ∑ π : Equiv.Perm (Fin n), (E.filter fun e => hits e π).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hupper : ∑ π : Equiv.Perm (Fin n), (E.filter fun e => hits e π).card ≤ n.factorial := by
    calc ∑ π : Equiv.Perm (Fin n), (E.filter fun e => hits e π).card
        ≤ ∑ _π : Equiv.Perm (Fin n), 1 := Finset.sum_le_sum fun π _ => hperm_le_one π
      _ = Fintype.card (Equiv.Perm (Fin n)) := by simp
      _ = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  have hlower : E.card * (n - 1).factorial ≤
      Nat.choose (n - 1) ((n - 1) / 2) *
        ∑ e ∈ E, (Finset.univ.filter fun π : Equiv.Perm (Fin n) => hits e π).card := by
    rw [Finset.mul_sum]
    calc E.card * (n - 1).factorial
        = ∑ _e ∈ E, (n - 1).factorial := by simp [Finset.sum_const]
      _ ≤ ∑ e ∈ E, Nat.choose (n - 1) ((n - 1) / 2) *
            (Finset.univ.filter fun π : Equiv.Perm (Fin n) => hits e π).card := by
          refine Finset.sum_le_sum fun e he => ?_
          rw [hedge_card e he]
          have hni : e.2 ∉ e.1 := (Finset.mem_filter.mp he).2.1
          have hle : e.1.card ≤ n - 1 := by
            have := Finset.card_insert_of_notMem hni
            have hle' : (insert e.2 e.1).card ≤ n :=
              (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
            omega
          have hfac := Nat.choose_mul_factorial_mul_factorial hle
          have hmid := Nat.choose_le_middle e.1.card (n - 1)
          calc (n - 1).factorial
              = Nat.choose (n - 1) e.1.card * (e.1.card.factorial * (n - 1 - e.1.card).factorial) := by
                linarith [hfac]
            _ ≤ Nat.choose (n - 1) ((n - 1) / 2) * (e.1.card.factorial * (n - 1 - e.1.card).factorial) :=
                Nat.mul_le_mul_right _ hmid
  have hcomb : E.card * (n - 1).factorial ≤
      (n * Nat.choose (n - 1) ((n - 1) / 2)) * (n - 1).factorial := by
    have hfac_n : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    calc E.card * (n - 1).factorial
        ≤ Nat.choose (n - 1) ((n - 1) / 2) * n.factorial := by
          rw [hdouble] at hlower
          exact hlower.trans (Nat.mul_le_mul_left _ hupper)
      _ = (n * Nat.choose (n - 1) ((n - 1) / 2)) * (n - 1).factorial := by
          rw [hfac_n]; ring
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.factorial_pos _)

/-- **Sharp `LTF` Total Influence Theorem (Full Dimension `n`):**
every arbitrary real-weight `RealLTF n` (`n ≥ 1`) has total influence at most
`n · C(n - 1, ⌊(n - 1)/2⌋) / 2^(n - 1)`. -/
theorem ltf_totalInfluence_le_choose_full {n : ℕ} (hn : 1 ≤ n) (g : RealLTF n) :
    totalInfluence g.eval ≤
      (n : ℝ) * (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ (n - 1) := by
  classical
  -- Flip coordinates where `g.w i < 0` to obtain a monotone function with identical total influence.
  let flipNeg : Cube n ≃ Cube n :=
    { toFun := fun x i => if g.w i < 0 then !(x i) else x i
      invFun := fun x i => if g.w i < 0 then !(x i) else x i
      left_inv := fun x => by funext i; by_cases h : g.w i < 0 <;> simp [h]
      right_inv := fun x => by funext i; by_cases h : g.w i < 0 <;> simp [h] }
  let gMon : Cube n → Bool := fun y => g.eval (flipNeg y)
  have hflip_comm : ∀ (i : Fin n) (y : Cube n), flipNeg (flipBit i y) = flipBit i (flipNeg y) := by
    intro i y; funext j
    unfold flipNeg flipBit PTFSensitivityFloor.flip
    simp only [Equiv.coe_fn_mk]
    by_cases hij : j = i
    · subst hij; by_cases h : g.w j < 0 <;> simp [h]
    · simp [hij]
  have hinf_eq : totalInfluence g.eval = totalInfluence gMon := by
    unfold totalInfluence
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.card_bij (fun x _ => flipNeg.symm x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp only [gMon, hflip_comm, Equiv.apply_symm_apply]
      exact hx
    · intro x₁ _ x₂ _ h; exact flipNeg.symm.injective h
    · intro y hy
      refine ⟨flipNeg y, ?_, flipNeg.symm_apply_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simpa only [gMon, hflip_comm] using hy
  rw [hinf_eq]
  -- Convert `gMon` to a monotone function on `Finset (Fin n)`.
  let toCube : Finset (Fin n) ≃ Cube n :=
    { toFun := fun A i => decide (i ∈ A)
      invFun := fun y => Finset.univ.filter fun i => y i = true
      left_inv := fun A => by ext i; simp
      right_inv := fun y => by funext i; cases h : y i <;> simp [h] }
  let gm : Finset (Fin n) → Bool := fun A => gMon (toCube A)
  have hgm_mono : ∀ A B : Finset (Fin n), A ⊆ B → gm A = true → gm B = true := by
    intro A B hAB hA
    simp only [gm, gMon, RealLTF.eval, decide_eq_true_eq] at hA ⊢
    refine hA.trans ?_
    unfold linSum
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [flipNeg, toCube, Equiv.coe_fn_mk]
    by_cases hneg : g.w i < 0
    · by_cases hiA : i ∈ A
      · have hiB : i ∈ B := hAB hiA
        simp [hneg, hiA, hiB]
      · by_cases hiB : i ∈ B
        · simp [hneg, hiA, hiB]; linarith
        · simp [hneg, hiA, hiB]
    · have hnn : 0 ≤ g.w i := not_lt.mp hneg
      by_cases hiA : i ∈ A
      · have hiB : i ∈ B := hAB hiA
        simp [hneg, hiA, hiB]
      · by_cases hiB : i ∈ B
        · simp [hneg, hiA, hiB, hnn]
        · simp [hneg, hiA, hiB]
  -- Count directed sensitive pairs `(x, i)` = `2 * |up-boundary edges|`.
  let E : Finset (Finset (Fin n) × Fin n) :=
    Finset.univ.filter fun e => e.2 ∉ e.1 ∧ gm e.1 = false ∧ gm (insert e.2 e.1) = true
  have hsum_eq : ∑ i : Fin n, (Finset.univ.filter fun y : Cube n => gMon y ≠ gMon (flipBit i y)).card =
      2 * E.card := by
    have h1 : ∀ i : Fin n,
        (Finset.univ.filter fun y : Cube n => gMon y ≠ gMon (flipBit i y)).card =
        2 * (Finset.univ.filter fun A : Finset (Fin n) =>
          i ∉ A ∧ gm A = false ∧ gm (insert i A) = true).card := by
      intro i
      let S0 := Finset.univ.filter fun y : Cube n => y i = false ∧ gMon y ≠ gMon (flipBit i y)
      let S1 := Finset.univ.filter fun y : Cube n => y i = true ∧ gMon y ≠ gMon (flipBit i y)
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro y hy0 hy1
        have h0 := (Finset.mem_filter.mp hy0).2.1
        have h1' := (Finset.mem_filter.mp hy1).2.1
        rw [h0] at h1'; exact Bool.noConfusion h1'
      have hunion : S0 ∪ S1 = Finset.univ.filter fun y : Cube n => gMon y ≠ gMon (flipBit i y) := by
        ext y; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases y i <;> simp
      have h01 : S0.card = S1.card := by
        refine Finset.card_bij (fun y _ => flipBit i y) ?_ ?_ ?_
        · intro y hy
          simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          refine ⟨by simp [flipBit, PTFSensitivityFloor.flip, hy.1], ?_⟩
          have hff : flipBit i (flipBit i y) = y := by
            funext j; unfold flipBit PTFSensitivityFloor.flip; by_cases h : j = i <;> simp [h]
          rw [hff]; exact Ne.symm hy.2
        · intro y₁ _ y₂ _ h
          have hff : ∀ y, flipBit i (flipBit i y) = y := fun y => by
            funext j; unfold flipBit PTFSensitivityFloor.flip; by_cases hj : j = i <;> simp [hj]
          rw [← hff y₁, ← hff y₂, h]
        · intro y hy
          refine ⟨flipBit i y, ?_, by
            funext j; unfold flipBit PTFSensitivityFloor.flip; by_cases hj : j = i <;> simp [hj]⟩
          simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have hff : flipBit i (flipBit i y) = y := by
            funext j; unfold flipBit PTFSensitivityFloor.flip; by_cases hj : j = i <;> simp [hj]
          exact ⟨by simp [flipBit, PTFSensitivityFloor.flip, hy.1], by rw [hff]; exact Ne.symm hy.2⟩
      have hS0_eq : S0.card = (Finset.univ.filter fun A : Finset (Fin n) =>
          i ∉ A ∧ gm A = false ∧ gm (insert i A) = true).card := by
        refine Finset.card_bij (fun y _ => toCube.symm y) ?_ ?_ ?_
        · intro y hy
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have hni : i ∉ toCube.symm y := by simp [toCube, hy.1]
          have hins : toCube (insert i (toCube.symm y)) = flipBit i y := by
            funext j; unfold toCube flipBit PTFSensitivityFloor.flip
            by_cases hj : j = i
            · subst hj; simp [hy.1]
            · simp [hj]
          have hne : gm (toCube.symm y) ≠ gm (insert i (toCube.symm y)) := by
            simpa only [gm, hins, Equiv.apply_symm_apply] using hy.2
          have hf : gm (toCube.symm y) = false := by
            cases hgv : gm (toCube.symm y) with
            | false => rfl
            | true =>
                have ht := hgm_mono _ _ (Finset.subset_insert i _) hgv
                rw [hgv, ht] at hne; exact absurd rfl hne
          have ht : gm (insert i (toCube.symm y)) = true := by
            cases hgv : gm (insert i (toCube.symm y)) with
            | true => rfl
            | false => rw [hf, hgv] at hne; exact absurd rfl hne
          exact ⟨hni, hf, ht⟩
        · intro y₁ _ y₂ _ h; exact toCube.symm.injective h
        · intro A hA
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
          refine ⟨toCube A, ?_, toCube.symm_apply_apply A⟩
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
          have hflip : flipBit i (toCube A) = toCube (insert i A) := by
            funext j; unfold flipBit PTFSensitivityFloor.flip toCube
            by_cases hj : j = i
            · subst hj; simp [hA.1]
            · simp [hj]
          refine ⟨by simp [toCube, hA.1], ?_⟩
          rw [hflip]
          change gm A ≠ gm (insert i A)
          rw [hA.2.1, hA.2.2]; decide
      rw [← hunion, Finset.card_union_of_disjoint hdisj, ← h01, ← two_mul, hS0_eq]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    have hE_eq : E.card = ∑ i : Fin n,
        (Finset.univ.filter fun A : Finset (Fin n) =>
          i ∉ A ∧ gm A = false ∧ gm (insert i A) = true).card := by
      have hfib : E.card = ∑ i : Fin n, (E.filter fun e => e.2 = i).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext e; simp
        · intro i₁ _ i₂ _ hne
          change Disjoint (E.filter fun e => e.2 = i₁) (E.filter fun e => e.2 = i₂)
          rw [Finset.disjoint_left]; intro e h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfib]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        rcases he with ⟨⟨hni, hf, ht⟩, rfl⟩
        exact ⟨hni, hf, ht⟩
      · intro e₁ h₁ e₂ h₂ hfst
        have hs1 := (Finset.mem_filter.mp h₁).2
        have hs2 := (Finset.mem_filter.mp h₂).2
        exact Prod.ext hfst (hs1.trans hs2.symm)
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        exact ⟨(A, i), by simp [E, hA], rfl⟩
    exact hE_eq.symm
  unfold totalInfluence
  have hsumR : (∑ i : Fin n, ((Finset.univ.filter fun y : Cube n => gMon y ≠ gMon (flipBit i y)).card : ℝ)) =
      2 * (E.card : ℝ) := by
    exact_mod_cast hsum_eq
  rw [hsumR]
  have hE_eq_cnt : E.card = monotoneBoundaryCount gm := by unfold monotoneBoundaryCount; congr 1
  have hE_le : (E.card : ℝ) ≤ (n : ℝ) * (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) := by
    rw [hE_eq_cnt]
    exact_mod_cast monotone_boundary_edges_le hn gm hgm_mono
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  rw [hpow, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right hE_le (by positivity)

/-- **Support-Sharp `LTF` Total Influence Theorem:**
every `RealLTF n` has `totalInfluence g.eval ≤ √|supp(g)|` (exact constant `1`!!). -/
theorem ltf_totalInfluence_le_sqrt_fanIn {n : ℕ} (g : RealLTF n) :
    totalInfluence g.eval ≤ Real.sqrt (g.fanIn : ℝ) := by
  classical
  by_cases h0 : g.fanIn = 0
  · have hsupp : g.support = ∅ := Finset.card_eq_zero.mp h0
    have hconst : ∀ x y : Cube n, g.eval x = g.eval y := fun x y =>
      g.eval_eq_of_agree_support fun i hi => by rw [hsupp] at hi; exact absurd hi (Finset.notMem_empty i)
    have hinf0 : totalInfluence g.eval = 0 := by
      unfold totalInfluence
      have hzero : ∀ i : Fin n, (Finset.univ.filter fun x : Cube n => g.eval x ≠ g.eval (flipBit i x)).card = 0 := by
        intro i; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _; exact not_not.mpr (hconst x (flipBit i x))
      simp [hzero]
    rw [hinf0]; exact Real.sqrt_nonneg _
  · have hpos : 1 ≤ g.fanIn := Nat.pos_of_ne_zero h0
    -- Compress `g` onto its `d = g.fanIn` active support coordinates.
    set d := g.fanIn
    let eS : Fin d ≃ {i : Fin n // i ∈ g.support} :=
      (Fintype.equivFinOfCardEq (by simp [d, RealLTF.fanIn])).symm
    let gS : RealLTF d := { w := fun j => g.w (eS j).1, θ := g.θ }
    have hinf_eq : totalInfluence g.eval = totalInfluence gS.eval := by
      unfold totalInfluence
      -- Coordinates outside `g.support` have zero influence.
      have hout : ∀ i : Fin n, i ∉ g.support →
          (Finset.univ.filter fun x : Cube n => g.eval x ≠ g.eval (flipBit i x)).card = 0 := by
        intro i hni
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _
        refine not_not.mpr (g.eval_eq_of_agree_support fun j hj => ?_)
        have hji : j ≠ i := fun h => hni (h ▸ hj)
        simp [flipBit, PTFSensitivityFloor.flip, hji]
      have hsum_supp : (∑ i : Fin n, ((Finset.univ.filter fun x : Cube n => g.eval x ≠ g.eval (flipBit i x)).card : ℝ)) =
          ∑ j : Fin d, ((Finset.univ.filter fun x : Cube n => g.eval x ≠ g.eval (flipBit (eS j).1 x)).card : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ g.support) (fun i _ hni => by simp [hout i hni])]
        rw [← Finset.sum_attach g.support]
        exact (eS.sum_comp (fun u : {i : Fin n // i ∈ g.support} =>
          ((Finset.univ.filter fun x : Cube n => g.eval x ≠ g.eval (flipBit u.1 x)).card : ℝ))).symm
      rw [hsum_supp, Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      -- Each coordinate `j : Fin d` has `card_n = 2^(n - d) * card_d`.
      let splitEquiv : Cube n ≃ (Cube d × ({i : Fin n // i ∉ g.support} → Bool)) :=
        { toFun := fun x => (fun k => x (eS k).1, fun u => x u.1)
          invFun := fun p i =>
            if hi : i ∈ g.support then p.1 (eS.symm ⟨i, hi⟩)
            else p.2 ⟨i, hi⟩
          left_inv := fun x => by
            funext i; by_cases hi : i ∈ g.support <;> simp [hi]
          right_inv := fun p => by
            ext k
            · simp [(eS k).2]
            · simp [k.2] }
      have heval_split : ∀ x : Cube n, g.eval x = gS.eval (splitEquiv x).1 := by
        intro x
        unfold RealLTF.eval
        refine decide_eq_decide.mpr (iff_of_eq (congrArg (g.θ ≤ ·) ?_))
        rw [linSum_eq_sum_support g x]
        unfold linSum gS
        rw [← Finset.sum_attach g.support]
        exact (eS.sum_comp (fun u : {i : Fin n // i ∈ g.support} =>
          if x u.1 then g.w u.1 else 0)).symm
      have hflip_split : ∀ x : Cube n, (splitEquiv (flipBit (eS j).1 x)).1 = flipBit j (splitEquiv x).1 := by
        intro x; funext k
        unfold splitEquiv flipBit PTFSensitivityFloor.flip
        simp only [Equiv.coe_fn_mk]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : (eS k).1 ≠ (eS j).1 := fun h => hkj (eS.injective (Subtype.ext h))
          simp [hkj, hne]
      have hcard_prod : (Finset.univ.filter fun x : Cube n => g.eval x ≠ g.eval (flipBit (eS j).1 x)).card =
          (Finset.univ.filter fun y : Cube d => gS.eval y ≠ gS.eval (flipBit j y)).card *
            2 ^ (n - d) := by
        have hbij : (Finset.univ.filter fun x : Cube n => g.eval x ≠ g.eval (flipBit (eS j).1 x)).card =
            ((Finset.univ.filter fun y : Cube d => gS.eval y ≠ gS.eval (flipBit j y)) ×ˢ
              (Finset.univ : Finset ({i : Fin n // i ∉ g.support} → Bool))).card := by
          refine Finset.card_bij (fun x _ => splitEquiv x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hx ⊢
            rw [heval_split x, heval_split (flipBit (eS j).1 x), hflip_split x] at hx
            exact hx
          · intro x₁ _ x₂ _ h; exact splitEquiv.injective h
          · rintro ⟨y, z⟩ hyz
            refine ⟨splitEquiv.symm (y, z), ?_, splitEquiv.apply_symm_apply (y, z)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hyz ⊢
            rw [heval_split, heval_split, hflip_split, splitEquiv.apply_symm_apply]
            exact hyz
        rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
        rfl
      have hdn : d ≤ n := (Finset.card_le_univ g.support).trans_eq (Fintype.card_fin n)
      have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ d * (2 : ℝ) ^ (n - d) := by
        rw [← pow_add, Nat.add_sub_of_le hdn]
      rw [hcard_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow,
          mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ (n - d) ≠ 0)]
    rw [hinf_eq]
    have hch := ltf_totalInfluence_le_choose_full hpos gS
    have hcb := central_binom_div_two_pow_le_inv_sqrt (d - 1)
    have hsub_add : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
      have : (d - 1) + 1 = d := Nat.sub_add_cancel hpos
      exact_mod_cast this
    rw [hsub_add] at hcb
    calc totalInfluence gS.eval
        ≤ (d : ℝ) * ((Nat.choose (d - 1) ((d - 1) / 2) : ℝ) / (2 : ℝ) ^ (d - 1)) := by
          simpa only [mul_div_assoc] using hch
      _ ≤ (d : ℝ) * (1 / Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hcb (Nat.cast_nonneg d)
      _ = Real.sqrt (d : ℝ) := by
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsq : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
          field_simp [hsq]
          exact (Real.sq_sqrt hd_pos.le).symm

/-- **Arbitrary-Top-Gate Depth-2 `LTF` Total Influence Bound (`I(F ∘ LTF) ≤ √(s · W)`):**
for ANY `C : Depth2AnyCircuit n s`, `totalInfluence C.eval` is bounded both by
`√(s · W)` AND (for `n ≥ 1`) by `s · n · C(n - 1, ⌊(n - 1)/2⌋) / 2^(n - 1)`. -/
theorem depth2Any_totalInfluence_le {n s : ℕ} (C : Depth2AnyCircuit n s) :
    totalInfluence C.eval ≤ ∑ m : Fin s, Real.sqrt ((C.bottom m).fanIn : ℝ) ∧
    totalInfluence C.eval ≤ Real.sqrt ((s : ℝ) * (C.wireCount : ℝ)) ∧
    (1 ≤ n → totalInfluence C.eval ≤
      (s : ℝ) * ((n : ℝ) * (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ (n - 1))) := by
  classical
  have hunion : totalInfluence C.eval ≤ ∑ m : Fin s, totalInfluence (C.bottom m).eval := by
    unfold totalInfluence
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsub : (Finset.univ.filter fun x : Cube n => C.eval x ≠ C.eval (flipBit i x)) ⊆
        Finset.univ.biUnion fun m : Fin s =>
          Finset.univ.filter fun x : Cube n => (C.bottom m).eval x ≠ (C.bottom m).eval (flipBit i x) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_contra hnone
      apply hx
      unfold Depth2AnyCircuit.eval
      congr 1; funext m
      by_contra hne
      exact hnone (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, by simp [hne]⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h1 : totalInfluence C.eval ≤ ∑ m : Fin s, Real.sqrt ((C.bottom m).fanIn : ℝ) :=
    hunion.trans (Finset.sum_le_sum fun m _ => ltf_totalInfluence_le_sqrt_fanIn (C.bottom m))
  have h2 : ∑ m : Fin s, Real.sqrt ((C.bottom m).fanIn : ℝ) ≤
      Real.sqrt ((s : ℝ) * (C.wireCount : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin s))
      (fun _ => (1 : ℝ)) (fun m => Real.sqrt ((C.bottom m).fanIn : ℝ))
    have hsq : (∑ m : Fin s, Real.sqrt ((C.bottom m).fanIn : ℝ)) ^ 2 ≤
        (s : ℝ) * (C.wireCount : ℝ) := by
      calc (∑ m : Fin s, Real.sqrt ((C.bottom m).fanIn : ℝ)) ^ 2
          = (∑ m : Fin s, (1 : ℝ) * Real.sqrt ((C.bottom m).fanIn : ℝ)) ^ 2 := by simp
        _ ≤ (∑ _m : Fin s, (1 : ℝ) ^ 2) * ∑ m : Fin s, (Real.sqrt ((C.bottom m).fanIn : ℝ)) ^ 2 := hcs
        _ = (s : ℝ) * (C.wireCount : ℝ) := by
            simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one, Real.sq_sqrt (Nat.cast_nonneg _), Depth2AnyCircuit.wireCount, Nat.cast_sum]
    have hsq' : (∑ m : Fin s, Real.sqrt ((C.bottom m).fanIn : ℝ)) ^ 2 ≤
        (Real.sqrt ((s : ℝ) * (C.wireCount : ℝ))) ^ 2 := by
      rwa [Real.sq_sqrt (by positivity)]
    exact le_of_sq_le_sq hsq' (Real.sqrt_nonneg _)
  have h3 : 1 ≤ n → totalInfluence C.eval ≤
      (s : ℝ) * ((n : ℝ) * (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ (n - 1)) := by
    intro hn
    calc totalInfluence C.eval
        ≤ ∑ m : Fin s, totalInfluence (C.bottom m).eval := hunion
      _ ≤ ∑ _m : Fin s, ((n : ℝ) * (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ (n - 1)) :=
          Finset.sum_le_sum fun m _ => ltf_totalInfluence_le_choose_full hn (C.bottom m)
      _ = _ := by simp [Finset.sum_const]
  exact ⟨h1, h1.trans h2, h3⟩

/-! ## Section 3: Pillar 1B — Kane–Williams / IPS Random-Restriction `LTF` & `THR ∘ LTF` Collapse Engine -/

/-- Patch live coordinates `L` with `z` and fix all coordinates outside `L` to `ρ`. -/
def patchCube {n : ℕ} (L : Finset (Fin n)) (ρ z : Cube n) : Cube n :=
  fun i => if i ∈ L then z i else ρ i

/-- Predicate stating that `g : RealLTF n` remains non-constant on the subcube determined by
fixing coordinates outside `L` to `ρ`. -/
def RealLTF.nonConstOn {n : ℕ} (g : RealLTF n) (L : Finset (Fin n)) (ρ : Cube n) : Prop :=
  ∃ z₁ z₂ : Cube n, g.eval (patchCube L ρ z₁) ≠ g.eval (patchCube L ρ z₂)

/-- Fraction of fixed-coordinate assignments `ρ ∈ Cube n` on which `g` fails to collapse to a
constant on live set `L`. -/
noncomputable def fixedSetSurvivalProb {n : ℕ} (g : RealLTF n) (L : Finset (Fin n)) : ℝ :=
  open Classical in
  ((Finset.univ.filter fun ρ : Cube n => g.nonConstOn L ρ).card : ℝ) / (2 : ℝ) ^ n

theorem fixedSetSurvivalProb_le_one {n : ℕ} (g : RealLTF n) (L : Finset (Fin n)) :
    fixedSetSurvivalProb g L ≤ 1 := by
  classical
  unfold fixedSetSurvivalProb
  rw [div_le_one (by positivity)]
  have hle : (Finset.univ.filter fun ρ : Cube n => g.nonConstOn L ρ).card ≤ 2 ^ n := by
    calc (Finset.univ.filter fun ρ : Cube n => g.nonConstOn L ρ).card
        ≤ (Finset.univ : Finset (Cube n)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp [Finset.card_univ, Fintype.card_bool]
  exact_mod_cast hle

theorem fixedSetSurvivalProb_eq_zero_of_live_zero {n : ℕ} (g : RealLTF n) (L : Finset (Fin n))
    (hzero : ∀ i ∈ L, g.w i = 0) :
    fixedSetSurvivalProb g L = 0 := by
  classical
  unfold fixedSetSurvivalProb
  have hemp : (Finset.univ.filter fun ρ : Cube n => g.nonConstOn L ρ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro ρ _ hnc
    rcases hnc with ⟨z₁, z₂, hne⟩
    apply hne
    refine g.eval_eq_of_agree_support fun i hi => ?_
    unfold patchCube
    by_cases hiL : i ∈ L
    · exfalso
      have hw : g.w i ≠ 0 := (Finset.mem_filter.mp hi).2
      exact hw (hzero i hiL)
    · simp [hiL]
  simp [hemp]

/-- **Fixed-Set Subcube `LTF` Anti-Concentration Collapse:**
If `S ⊆ Lᶜ` consists of `k = |S|` fixed coordinates with `|g.w i| ≥ δ > 0`, and the live
`ℓ₁`-weight `∑ i ∈ L, |g.w i| ≤ m * δ`, then `g` fails to collapse to a constant with probability
at most `m / √(|S| + 1)` over uniform fixed-coordinate assignments `ρ`. -/
theorem spread_ltf_fixedSet_collapse_prob {n m : ℕ} (g : RealLTF n) (L S : Finset (Fin n))
    {δ : ℝ} (hδ : 0 < δ) (hdisj : Disjoint S L) (hS : ∀ i ∈ S, δ ≤ |g.w i|)
    (hlive : ∑ i ∈ L, |g.w i| ≤ (m : ℝ) * δ) :
    fixedSetSurvivalProb g L ≤ (m : ℝ) / Real.sqrt ((S.card : ℝ) + 1) := by
  classical
  let wFixed : Fin n → ℝ := fun i => if i ∈ L then 0 else g.w i
  let low : ℝ := ∑ i ∈ L, min (g.w i) 0
  let high : ℝ := ∑ i ∈ L, max (g.w i) 0
  have hwidth : high - low = ∑ i ∈ L, |g.w i| := by
    unfold high low
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (g.w i) 0 with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg h]; ring
  have hsplit : ∀ ρ z : Cube n,
      linSum g.w (patchCube L ρ z) =
        linSum wFixed ρ + ∑ i ∈ L, if z i then g.w i else 0 := by
    intro ρ z
    unfold linSum wFixed patchCube
    rw [← Finset.sum_add_sum_compl L (f := fun i => if (if i ∈ L then z i else ρ i) then g.w i else 0)]
    rw [← Finset.sum_add_sum_compl L (f := fun i => if ρ i then (if i ∈ L then 0 else g.w i) else 0)]
    have hL0 : (∑ i ∈ L, if ρ i then (if i ∈ L then (0 : ℝ) else g.w i) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hi]
    have hLc : (∑ i ∈ Lᶜ, if (if i ∈ L then z i else ρ i) then g.w i else 0) =
        ∑ i ∈ Lᶜ, if ρ i then (if i ∈ L then 0 else g.w i) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hni : i ∉ L := Finset.mem_compl.mp hi
      simp [hni]
    have hL1 : (∑ i ∈ L, if (if i ∈ L then z i else ρ i) then g.w i else 0) =
        ∑ i ∈ L, if z i then g.w i else 0 :=
      Finset.sum_congr rfl fun i hi => by simp [hi]
    rw [hL0, zero_add, hLc, hL1, add_comm]
  have hbounds : ∀ z : Cube n, low ≤ (∑ i ∈ L, if z i then g.w i else 0) ∧
      (∑ i ∈ L, if z i then g.w i else 0) ≤ high := by
    intro z
    constructor
    · refine Finset.sum_le_sum fun i _ => ?_
      cases z i <;> simp
    · refine Finset.sum_le_sum fun i _ => ?_
      cases z i <;> simp
  have hsub : (Finset.univ.filter fun ρ : Cube n => g.nonConstOn L ρ) ⊆
      Finset.univ.filter fun ρ : Cube n =>
        g.θ - high ≤ linSum wFixed ρ ∧ linSum wFixed ρ < (g.θ - high) + (high - low) := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    rcases hρ with ⟨z₁, z₂, hne⟩
    have hcases : (g.eval (patchCube L ρ z₁) = true ∧ g.eval (patchCube L ρ z₂) = false) ∨
        (g.eval (patchCube L ρ z₂) = true ∧ g.eval (patchCube L ρ z₁) = false) := by
      cases h1 : g.eval (patchCube L ρ z₁) <;> cases h2 : g.eval (patchCube L ρ z₂) <;>
        simp_all
    have extract : ∀ a b : Cube n, g.eval (patchCube L ρ a) = true →
        g.eval (patchCube L ρ b) = false →
        g.θ - high ≤ linSum wFixed ρ ∧ linSum wFixed ρ < (g.θ - high) + (high - low) := by
      intro a b ha hb
      unfold RealLTF.eval at ha hb
      have hge : g.θ ≤ linSum g.w (patchCube L ρ a) := of_decide_eq_true ha
      have hlt : linSum g.w (patchCube L ρ b) < g.θ := lt_of_not_ge (of_decide_eq_false hb)
      rw [hsplit] at hge hlt
      have ha_hi := (hbounds a).2
      have hb_lo := (hbounds b).1
      constructor <;> linarith
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact extract z₁ z₂ h1 h2
    · exact extract z₂ z₁ h1 h2
  have hSfixed : ∀ i ∈ S, δ ≤ |wFixed i| := by
    intro i hi
    have hni : i ∉ L := Finset.disjoint_left.mp hdisj hi
    simpa [wFixed, hni] using hS i hi
  have hcard_le : ((Finset.univ.filter fun ρ : Cube n => g.nonConstOn L ρ).card : ℝ) ≤
      (slabCount wFixed (g.θ - high) (high - low) : ℝ) := by
    unfold slabCount
    exact_mod_cast Finset.card_le_card hsub
  have hlo := erdos_littlewood_offord_interval_cover wFixed S hδ hSfixed
    (hwidth.symm ▸ hlive) (g.θ - high)
  unfold fixedSetSurvivalProb
  rw [div_le_iff₀ (by positivity)]
  calc ((Finset.univ.filter fun ρ : Cube n => g.nonConstOn L ρ).card : ℝ)
      ≤ (m : ℝ) * (2 : ℝ) ^ n / Real.sqrt ((S.card : ℝ) + 1) := hcard_le.trans hlo
    _ = (m : ℝ) / Real.sqrt ((S.card : ℝ) + 1) * (2 : ℝ) ^ n := by ring

/-- Elementary discrete inverse-square-root sum: `∑_{t=0}^{M-1} 1 / √(t + 1) ≤ 2 √M`. -/
theorem sum_inv_sqrt_le_two_sqrt (M : ℕ) :
    ∑ t ∈ Finset.range M, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hpos : (0 : ℝ) < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hstep : (1 : ℝ) / Real.sqrt ((m : ℝ) + 1) ≤
          2 * Real.sqrt ((m : ℝ) + 1) - 2 * Real.sqrt (m : ℝ) := by
        rw [div_le_iff₀ hpos]
        have hsq1 : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
          Real.mul_self_sqrt (by positivity)
        have hprod : 2 * Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1) ≤ 2 * (m : ℝ) + 1 := by
          have hsq : (2 * Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1)) ^ 2 ≤
              (2 * (m : ℝ) + 1) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (by positivity)]
            nlinarith
          exact le_of_sq_le_sq hsq (by positivity)
        nlinarith
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith

/-- Telescoping representation of a function `h : ℕ → ℝ` on `{0, ..., b - 1}` in terms of
step differences `h t - h (t + 1)`. -/
private theorem telescope_antitone_nat {b : ℕ} (hb : 1 ≤ b) (h : ℕ → ℝ) (k : ℕ) (hk : k < b) :
    h k = h (b - 1) + ∑ t ∈ Finset.range (b - 1), if k ≤ t then h t - h (t + 1) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  clear hb
  simp only [Nat.add_sub_cancel]
  induction m generalizing k with
  | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; simp
  | succ m ih =>
      by_cases hlast : k = m + 1
      · subst hlast
        have hzero : ∑ t ∈ Finset.range (m + 1), (if m + 1 ≤ t then h t - h (t + 1) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have hlt : t < m + 1 := Finset.mem_range.mp ht
            simp [show ¬ m + 1 ≤ t by omega]
        rw [hzero, add_zero]
      · have hk_lt : k < m + 1 := by omega
        rw [Finset.sum_range_succ, ite_eq_left (show k ≤ m by omega)]
        have hih := ih k hk_lt
        linarith

/-- **Stochastic-Dominance Abel Summation Lemma:**
If `X : Ω → ℕ` satisfies `Pr[X ≤ t] ≤ (t + 1) / b` for all `t < b` (`b ≥ 1`), then for EVERY
antitone `h : ℕ → ℝ`, `E[h(X)] ≤ (1 / b) ∑_{t = 0}^{b - 1} h(t)`. -/
theorem avg_antitone_le_of_cdf_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {b : ℕ} (hb : 1 ≤ b)
    (X : Ω → ℕ) (h : ℕ → ℝ) (hanti : Antitone h)
    (hcdf : ∀ t < b,
      ((Finset.univ.filter fun ω : Ω => X ω ≤ t).card : ℝ) * (b : ℝ) ≤
        ((t : ℝ) + 1) * (Fintype.card Ω : ℝ)) :
    (∑ ω : Ω, h (X ω)) / (Fintype.card Ω : ℝ) ≤
      (∑ t ∈ Finset.range b, h t) / (b : ℝ) := by
  classical
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  let Y : Ω → ℕ := fun ω => min (X ω) (b - 1)
  have hstep1 : ∑ ω : Ω, h (X ω) ≤ ∑ ω : Ω, h (Y ω) :=
    Finset.sum_le_sum fun ω _ => hanti (Nat.min_le_left _ _)
  have hY_lt : ∀ ω : Ω, Y ω < b := fun ω => by
    have : Y ω ≤ b - 1 := Nat.min_le_right _ _
    omega
  have hY_sum : (∑ ω : Ω, h (Y ω)) / (Fintype.card Ω : ℝ) =
      h (b - 1) + ∑ t ∈ Finset.range (b - 1),
        (((Finset.univ.filter fun ω : Ω => Y ω ≤ t).card : ℝ) / (Fintype.card Ω : ℝ)) *
          (h t - h (t + 1)) := by
    have h1 : ∑ ω : Ω, h (Y ω) =
        (Fintype.card Ω : ℝ) * h (b - 1) +
        ∑ t ∈ Finset.range (b - 1),
          ((Finset.univ.filter fun ω : Ω => Y ω ≤ t).card : ℝ) * (h t - h (t + 1)) := by
      calc ∑ ω : Ω, h (Y ω)
          = ∑ ω : Ω, (h (b - 1) + ∑ t ∈ Finset.range (b - 1),
              if Y ω ≤ t then h t - h (t + 1) else 0) :=
            Finset.sum_congr rfl fun ω _ => telescope_antitone_nat hb h (Y ω) (hY_lt ω)
        _ = (∑ _ω : Ω, h (b - 1)) +
            ∑ ω : Ω, ∑ t ∈ Finset.range (b - 1), if Y ω ≤ t then h t - h (t + 1) else 0 :=
            Finset.sum_add_distrib
        _ = (Fintype.card Ω : ℝ) * h (b - 1) +
            ∑ t ∈ Finset.range (b - 1), ∑ ω : Ω, if Y ω ≤ t then h t - h (t + 1) else 0 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm]
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1, add_div, mul_div_cancel_left₀ _ hΩpos.ne', Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun t _ => by ring
  have hunif_sum : (∑ k ∈ Finset.range b, h k) / (b : ℝ) =
      h (b - 1) + ∑ t ∈ Finset.range (b - 1), (((t : ℝ) + 1) / (b : ℝ)) * (h t - h (t + 1)) := by
    have h1 : ∑ k ∈ Finset.range b, h k =
        (b : ℝ) * h (b - 1) +
        ∑ t ∈ Finset.range (b - 1), ((t : ℝ) + 1) * (h t - h (t + 1)) := by
      calc ∑ k ∈ Finset.range b, h k
          = ∑ k ∈ Finset.range b, (h (b - 1) + ∑ t ∈ Finset.range (b - 1),
              if k ≤ t then h t - h (t + 1) else 0) :=
            Finset.sum_congr rfl fun k hk => telescope_antitone_nat hb h k (Finset.mem_range.mp hk)
        _ = (∑ _k ∈ Finset.range b, h (b - 1)) +
            ∑ k ∈ Finset.range b, ∑ t ∈ Finset.range (b - 1), if k ≤ t then h t - h (t + 1) else 0 :=
            Finset.sum_add_distrib
        _ = (b : ℝ) * h (b - 1) +
            ∑ t ∈ Finset.range (b - 1), ∑ k ∈ Finset.range b, if k ≤ t then h t - h (t + 1) else 0 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_comm]
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun t ht => ?_
            have htlt : t < b - 1 := Finset.mem_range.mp ht
            have hfilt : (Finset.range b).filter (fun k => k ≤ t) = Finset.range (t + 1) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast; ring
    rw [h1, add_div, mul_div_cancel_left₀ _ hbpos.ne', Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun t _ => by ring
  calc (∑ ω : Ω, h (X ω)) / (Fintype.card Ω : ℝ)
      ≤ (∑ ω : Ω, h (Y ω)) / (Fintype.card Ω : ℝ) := div_le_div_of_nonneg_right hstep1 hΩpos.le
    _ = h (b - 1) + ∑ t ∈ Finset.range (b - 1),
          (((Finset.univ.filter fun ω : Ω => Y ω ≤ t).card : ℝ) / (Fintype.card Ω : ℝ)) *
            (h t - h (t + 1)) := hY_sum
    _ ≤ h (b - 1) + ∑ t ∈ Finset.range (b - 1),
          (((t : ℝ) + 1) / (b : ℝ)) * (h t - h (t + 1)) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun t ht => ?_)
        have htlt : t < b - 1 := Finset.mem_range.mp ht
        have hdiff_nn : 0 ≤ h t - h (t + 1) := sub_nonneg.mpr (hanti (Nat.le_succ t))
        have hY_eq : (Finset.univ.filter fun ω : Ω => Y ω ≤ t) =
            Finset.univ.filter fun ω : Ω => X ω ≤ t := by
          ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y, min_le_iff]
          omega
        rw [hY_eq]
        have hpr : ((Finset.univ.filter fun ω : Ω => X ω ≤ t).card : ℝ) / (Fintype.card Ω : ℝ) ≤
            ((t : ℝ) + 1) / (b : ℝ) := by
          rw [div_le_div_iff₀ hΩpos hbpos]
          exact hcdf t (by omega)
        exact mul_le_mul_of_nonneg_right hpr hdiff_nn
    _ = (∑ k ∈ Finset.range b, h k) / (b : ℝ) := hunif_sum.symm

/-! ### Uniform Block Restrictions & Exact Kane–Williams / IPS `LTF` Shrinkage -/

/-- The `r`-element live coordinate set selected by picking `j a ∈ Fin b` in each block `a : Fin r`. -/
def blockLiveSet {r b : ℕ} (j : Fin r → Fin b) : Finset (Fin (r * b)) :=
  Finset.univ.image fun a : Fin r => finProdFinEquiv (a, j a)

theorem blockLiveSet_card {r b : ℕ} (j : Fin r → Fin b) : (blockLiveSet j).card = r := by
  unfold blockLiveSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a₁ a₂ h
    exact congrArg Prod.fst (finProdFinEquiv.injective h)

/-- Embed `z : Cube r` onto the live coordinates `blockLiveSet j` and fix all other coordinates to `ρ`. -/
def embedBlock {r b : ℕ} (j : Fin r → Fin b) (ρ : Cube (r * b)) (z : Cube r) : Cube (r * b) :=
  fun u =>
    if (finProdFinEquiv.symm u).2 = j (finProdFinEquiv.symm u).1 then
      z (finProdFinEquiv.symm u).1
    else
      ρ u

theorem mem_blockLiveSet_iff {r b : ℕ} (j : Fin r → Fin b) (u : Fin (r * b)) :
    u ∈ blockLiveSet j ↔ (finProdFinEquiv.symm u).2 = j (finProdFinEquiv.symm u).1 := by
  unfold blockLiveSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    refine ⟨(finProdFinEquiv.symm u).1, ?_⟩
    conv_rhs => rw [← finProdFinEquiv.apply_symm_apply u]
    congr 1
    exact Prod.ext rfl h.symm

/-- Restrict a `RealLTF (r * b)` along block choice `j` and fixed assignment `ρ` into a `RealLTF r`. -/
def blockRestrictLTF {r b : ℕ} (g : RealLTF (r * b)) (j : Fin r → Fin b) (ρ : Cube (r * b)) :
    RealLTF r where
  w a := g.w (finProdFinEquiv (a, j a))
  θ := g.θ - ∑ u ∈ (blockLiveSet j)ᶜ, if ρ u then g.w u else 0

theorem blockRestrictLTF_eval {r b : ℕ} (g : RealLTF (r * b)) (j : Fin r → Fin b)
    (ρ : Cube (r * b)) (z : Cube r) :
    (blockRestrictLTF g j ρ).eval z = g.eval (embedBlock j ρ z) := by
  classical
  have hsplit : linSum g.w (embedBlock j ρ z) =
      linSum (blockRestrictLTF g j ρ).w z +
      (∑ u ∈ (blockLiveSet j)ᶜ, if ρ u then g.w u else 0) := by
    unfold linSum blockRestrictLTF
    rw [← Finset.sum_add_sum_compl (blockLiveSet j)]
    congr 1
    · unfold blockLiveSet
      rw [Finset.sum_image (fun a₁ _ a₂ _ h => congrArg Prod.fst (finProdFinEquiv.injective h))]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [embedBlock]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hni : u ∉ blockLiveSet j := Finset.mem_compl.mp hu
      have hne : (finProdFinEquiv.symm u).2 ≠ j (finProdFinEquiv.symm u).1 :=
        fun h => hni ((mem_blockLiveSet_iff j u).mpr h)
      unfold embedBlock
      rw [ite_eq_right hne]
  unfold RealLTF.eval
  rw [hsplit]
  refine decide_eq_decide.mpr ?_
  change g.θ - (∑ u ∈ (blockLiveSet j)ᶜ, if ρ u then g.w u else 0) ≤ _ ↔ _
  constructor <;> intro h <;> linarith

/-- Event that `g : RealLTF (r * b)` remains non-constant under block restriction `(j, ρ)`. -/
def blockGateSurvives {r b : ℕ} (g : RealLTF (r * b)) (j : Fin r → Fin b) (ρ : Cube (r * b)) :
    Prop :=
  ∃ z₁ z₂ : Cube r, (blockRestrictLTF g j ρ).eval z₁ ≠ (blockRestrictLTF g j ρ).eval z₂

theorem blockGateSurvives_iff_nonConstOn {r b : ℕ} (g : RealLTF (r * b)) (j : Fin r → Fin b)
    (ρ : Cube (r * b)) :
    blockGateSurvives g j ρ ↔ g.nonConstOn (blockLiveSet j) ρ := by
  unfold blockGateSurvives RealLTF.nonConstOn
  constructor
  · rintro ⟨z₁, z₂, hne⟩
    refine ⟨fun u => z₁ (finProdFinEquiv.symm u).1, fun u => z₂ (finProdFinEquiv.symm u).1, ?_⟩
    have h1 : patchCube (blockLiveSet j) ρ (fun u => z₁ (finProdFinEquiv.symm u).1) =
        embedBlock j ρ z₁ := by
      funext u; unfold patchCube embedBlock
      by_cases hm : u ∈ blockLiveSet j
      · rw [ite_eq_left hm, ite_eq_left ((mem_blockLiveSet_iff j u).mp hm)]
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm ((mem_blockLiveSet_iff j u).mpr h))]
    have h2 : patchCube (blockLiveSet j) ρ (fun u => z₂ (finProdFinEquiv.symm u).1) =
        embedBlock j ρ z₂ := by
      funext u; unfold patchCube embedBlock
      by_cases hm : u ∈ blockLiveSet j
      · rw [ite_eq_left hm, ite_eq_left ((mem_blockLiveSet_iff j u).mp hm)]
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm ((mem_blockLiveSet_iff j u).mpr h))]
    rw [h1, h2, ← blockRestrictLTF_eval, ← blockRestrictLTF_eval]
    exact hne
  · rintro ⟨x₁, x₂, hne⟩
    refine ⟨fun a => x₁ (finProdFinEquiv (a, j a)), fun a => x₂ (finProdFinEquiv (a, j a)), ?_⟩
    have h1 : embedBlock j ρ (fun a => x₁ (finProdFinEquiv (a, j a))) =
        patchCube (blockLiveSet j) ρ x₁ := by
      funext u; unfold embedBlock patchCube
      by_cases hm : u ∈ blockLiveSet j
      · have hjeq := (mem_blockLiveSet_iff j u).mp hm
        rw [ite_eq_left hjeq, ite_eq_left hm]
        have hu_eq : finProdFinEquiv ((finProdFinEquiv.symm u).1, j (finProdFinEquiv.symm u).1) = u := by
          rw [← hjeq]; exact finProdFinEquiv.apply_symm_apply u
        dsimp only
        rw [hu_eq]
      · rw [ite_eq_right (fun h => hm ((mem_blockLiveSet_iff j u).mpr h)), ite_eq_right hm]
    have h2 : embedBlock j ρ (fun a => x₂ (finProdFinEquiv (a, j a))) =
        patchCube (blockLiveSet j) ρ x₂ := by
      funext u; unfold embedBlock patchCube
      by_cases hm : u ∈ blockLiveSet j
      · have hjeq := (mem_blockLiveSet_iff j u).mp hm
        rw [ite_eq_left hjeq, ite_eq_left hm]
        have hu_eq : finProdFinEquiv ((finProdFinEquiv.symm u).1, j (finProdFinEquiv.symm u).1) = u := by
          rw [← hjeq]; exact finProdFinEquiv.apply_symm_apply u
        dsimp only
        rw [hu_eq]
      · rw [ite_eq_right (fun h => hm ((mem_blockLiveSet_iff j u).mpr h)), ite_eq_right hm]
    rw [blockRestrictLTF_eval, blockRestrictLTF_eval, h1, h2]
    exact hne

/-- Survival probability of `g : RealLTF (r * b)` under a uniform block restriction `(j, ρ)`. -/
noncomputable def blockSurvivalProb {r b : ℕ} (g : RealLTF (r * b)) : ℝ :=
  open Classical in
  ((Finset.univ.filter fun p : (Fin r → Fin b) × Cube (r * b) =>
      blockGateSurvives g p.1 p.2).card : ℝ) /
    (((b ^ r : ℕ) : ℝ) * (2 : ℝ) ^ (r * b))

theorem blockSurvivalProb_eq_avg {r b : ℕ} (g : RealLTF (r * b)) :
    blockSurvivalProb g =
      (∑ j : Fin r → Fin b, fixedSetSurvivalProb g (blockLiveSet j)) / ((b ^ r : ℕ) : ℝ) := by
  classical
  unfold blockSurvivalProb fixedSetSurvivalProb
  rw [← Finset.sum_div, div_div, mul_comm ((2 : ℝ) ^ (r * b))]
  congr 1
  have hfib : (Finset.univ.filter fun p : (Fin r → Fin b) × Cube (r * b) =>
      blockGateSurvives g p.1 p.2).card =
      ∑ j : Fin r → Fin b, (Finset.univ.filter fun ρ : Cube (r * b) =>
        g.nonConstOn (blockLiveSet j) ρ).card := by
    let S := Finset.univ.filter fun p : (Fin r → Fin b) × Cube (r * b) =>
      blockGateSurvives g p.1 p.2
    have h1 : S.card = ∑ j : Fin r → Fin b, (S.filter fun p => p.1 = j).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro j₁ _ j₂ _ hne
        change Disjoint (S.filter fun p => p.1 = j₁) (S.filter fun p => p.1 = j₂)
        rw [Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hsurv, rfl⟩
      exact (blockGateSurvives_iff_nonConstOn g p.1 p.2).mp hsurv
    · intro p₁ h₁ p₂ h₂ h2eq
      have h11 := (Finset.mem_filter.mp h₁).2
      have h21 := (Finset.mem_filter.mp h₂).2
      exact Prod.ext (h11.trans h21.symm) h2eq
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      refine ⟨(j, ρ), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact (blockGateSurvives_iff_nonConstOn g j ρ).mpr hρ
  exact_mod_cast hfib

/-- Exact count of block choices hitting a single coordinate `u : Fin (r * b)`: `b^(r - 1)`. -/
private theorem card_blockChoice_mem_mul {r b : ℕ} (hr : 1 ≤ r) (u : Fin (r * b)) :
    (Finset.univ.filter fun j : Fin r → Fin b => u ∈ blockLiveSet j).card * b = b ^ r := by
  let a₀ : Fin r := (finProdFinEquiv.symm u).1
  let t₀ : Fin b := (finProdFinEquiv.symm u).2
  let equivFix : {j : Fin r → Fin b // j a₀ = t₀} ≃ ({a : Fin r // a ≠ a₀} → Fin b) :=
    { toFun := fun j a => j.1 a.1
      invFun := fun f =>
        ⟨fun a => if h : a = a₀ then t₀ else f ⟨a, h⟩, by simp⟩
      left_inv := fun j => by
        apply Subtype.ext; funext a
        by_cases h : a = a₀
        · subst h; simp [j.2]
        · simp [h]
      right_inv := fun f => by
        funext a; simp [a.2] }
  have hcard : (Finset.univ.filter fun j : Fin r → Fin b => u ∈ blockLiveSet j).card =
      b ^ (r - 1) := by
    have hfilt : (Finset.univ.filter fun j : Fin r → Fin b => u ∈ blockLiveSet j).card =
        Fintype.card {j : Fin r → Fin b // j a₀ = t₀} := by
      rw [Fintype.card_subtype]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blockLiveSet_iff, a₀, t₀]
      exact eq_comm
    have hne_card : Fintype.card {a : Fin r // a ≠ a₀} = r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have hsing : Fintype.card {a : Fin r // a = a₀} = 1 := Fintype.card_unique
      rw [hsing]
    rw [hfilt, Fintype.card_congr equivFix, Fintype.card_fun, Fintype.card_fin, hne_card]
  rw [hcard, ← pow_succ, Nat.sub_add_cancel hr]

/-- **Core Kane–Williams / IPS Unified Block-Restriction `LTF` Collapse Lemma:**
For ANY real-weight `LTF` `g : RealLTF (r * b)` (`r ≥ 1`, `b ≥ 1`),
`blockSurvivalProb g ≤ (1 / b) * ∑ t ∈ Finset.range (min b g.fanIn), min 1 (r / √(t + 1))`. -/
theorem ltf_blockRestriction_survival_le_sum {r b : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    (g : RealLTF (r * b)) :
    blockSurvivalProb g ≤
      (∑ t ∈ Finset.range (min b g.fanIn), min (1 : ℝ) ((r : ℝ) / Real.sqrt ((t : ℝ) + 1))) /
        (b : ℝ) := by
  classical
  have hne_fin : Nonempty (Fin r → Fin b) := ⟨fun _ => ⟨0, by omega⟩⟩
  -- Sort coordinates of `Fin (r * b)` by descending `|g.w u|` (equivalently ascending `-|g.w u|`).
  let e : Fin (r * b) ≃ Fin (r * b) := Tuple.sort (fun u : Fin (r * b) => -|g.w u|)
  have he_anti : ∀ i₁ i₂ : Fin (r * b), i₁ ≤ i₂ → |g.w (e i₂)| ≤ |g.w (e i₁)| := by
    intro i₁ i₂ hle
    have hmono := Tuple.monotone_sort (fun u : Fin (r * b) => -|g.w u|) hle
    dsimp only [e, Function.comp_apply] at hmono ⊢
    linarith
  have hzero_ge_fanIn : ∀ i : Fin (r * b), g.fanIn ≤ i.val → g.w (e i) = 0 := by
    intro i hi
    by_contra hne
    have hpos : 0 < |g.w (e i)| := abs_pos.mpr hne
    have hsub : ((Finset.univ.filter fun k : Fin (r * b) => k.val ≤ i.val).image e) ⊆ g.support := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      have hkle : k ≤ i := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hk).2
      have hge := he_anti k i hkle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, abs_pos.mp (lt_of_lt_of_le hpos hge)⟩
    have hcard : (Finset.univ.filter fun k : Fin (r * b) => k.val ≤ i.val).card = i.val + 1 := by
      have hbij : (Finset.univ.filter fun k : Fin (r * b) => k.val ≤ i.val).card =
          (Finset.univ : Finset (Fin (i.val + 1))).card := by
        refine Finset.card_bij
          (fun k hk => (⟨k.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2⟩ : Fin (i.val + 1)))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin (i.val + 1) → ℕ) h))
          (fun k _ => ⟨⟨k.val, by have := k.isLt; have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k.val ≤ i.val by have := k.isLt; omega⟩,
            Fin.ext rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ e.injective, hcard] at hle
    change i.val + 1 ≤ g.fanIn at hle
    omega
  -- For each block choice `j`, let `rankMin j` be the minimum sorted index hitting `blockLiveSet j`.
  have hlive_ne : ∀ j : Fin r → Fin b,
      (Finset.univ.filter fun idx : Fin (r * b) => e idx ∈ blockLiveSet j).Nonempty := by
    intro j
    let u₀ : Fin (r * b) := finProdFinEquiv (⟨0, by omega⟩, j ⟨0, by omega⟩)
    refine ⟨e.symm u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Equiv.apply_symm_apply]
    exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  let rankFin (j : Fin r → Fin b) : Fin (r * b) :=
    (Finset.univ.filter fun idx : Fin (r * b) => e idx ∈ blockLiveSet j).min' (hlive_ne j)
  let X (j : Fin r → Fin b) : ℕ := (rankFin j).val
  -- Define the antitone cutoff function `h`.
  let h (t : ℕ) : ℝ :=
    if t < g.fanIn then min (1 : ℝ) ((r : ℝ) / Real.sqrt ((t : ℝ) + 1)) else 0
  have hanti : Antitone h := by
    intro t₁ t₂ h12
    dsimp only [h]
    by_cases h2 : t₂ < g.fanIn
    · have h1 : t₁ < g.fanIn := lt_of_le_of_lt h12 h2
      rw [ite_eq_left h1, ite_eq_left h2]
      refine min_le_min_left 1 ?_
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg r) (Real.sqrt_pos.mpr (by positivity)) ?_
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right h12 1)
    · rw [ite_eq_right h2]
      split_ifs
      · exact le_min zero_le_one (by positivity)
      · exact le_rfl
  -- Pointwise survival bound `fixedSetSurvivalProb g (blockLiveSet j) ≤ h (X j)`.
  have hpt : ∀ j : Fin r → Fin b, fixedSetSurvivalProb g (blockLiveSet j) ≤ h (X j) := by
    intro j
    set m := rankFin j
    have hm_le : ∀ u ∈ blockLiveSet j, |g.w u| ≤ |g.w (e m)| := by
      intro u hu
      have hmem : e.symm u ∈ Finset.univ.filter (fun idx : Fin (r * b) => e idx ∈ blockLiveSet j) := by
        simp [hu]
      have hmin : m ≤ e.symm u := Finset.min'_le _ _ hmem
      have h := he_anti m (e.symm u) hmin
      rwa [Equiv.apply_symm_apply] at h
    by_cases hw0 : g.w (e m) = 0
    · have hzero : ∀ u ∈ blockLiveSet j, g.w u = 0 := by
        intro u hu
        have hle := hm_le u hu
        rw [hw0, abs_zero] at hle
        exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      rw [fixedSetSurvivalProb_eq_zero_of_live_zero g (blockLiveSet j) hzero]
      dsimp only [h]; split_ifs
      · exact le_min zero_le_one (by positivity)
      · exact le_rfl
    · have hm_lt_fanIn : X j < g.fanIn := by
        by_contra hge
        exact hw0 (hzero_ge_fanIn m (not_lt.mp hge))
      have hδ : 0 < |g.w (e m)| := abs_pos.mpr hw0
      let S : Finset (Fin (r * b)) :=
        (Finset.univ.filter fun idx : Fin (r * b) => idx.val < m.val).image e
      have hdisj : Disjoint S (blockLiveSet j) := by
        rw [Finset.disjoint_left]
        intro u huS huL
        rcases Finset.mem_image.mp huS with ⟨idx, hidx, rfl⟩
        have hlt : idx.val < m.val := (Finset.mem_filter.mp hidx).2
        have hmin : m ≤ idx := Finset.min'_le _ idx (by simp [huL])
        exact absurd hlt (not_lt.mpr hmin)
      have hS_heavy : ∀ u ∈ S, |g.w (e m)| ≤ |g.w u| := by
        intro u huS
        rcases Finset.mem_image.mp huS with ⟨idx, hidx, rfl⟩
        have hle : idx ≤ m := le_of_lt (Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hidx).2)
        exact he_anti idx m hle
      have hS_card : S.card = X j := by
        rw [Finset.card_image_of_injective _ e.injective]
        have hbij : (Finset.univ.filter fun idx : Fin (r * b) => idx.val < m.val).card =
            (Finset.univ : Finset (Fin m.val)).card := by
          refine Finset.card_bij
            (fun idx hidx => (⟨idx.val, (Finset.mem_filter.mp hidx).2⟩ : Fin m.val))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin m.val → ℕ) h))
            (fun k _ => ⟨⟨k.val, lt_trans k.isLt m.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      have hlive_sum : ∑ u ∈ blockLiveSet j, |g.w u| ≤ (r : ℝ) * |g.w (e m)| := by
        calc ∑ u ∈ blockLiveSet j, |g.w u|
            ≤ ∑ _u ∈ blockLiveSet j, |g.w (e m)| := Finset.sum_le_sum fun u hu => hm_le u hu
          _ = (r : ℝ) * |g.w (e m)| := by
              rw [Finset.sum_const, blockLiveSet_card, nsmul_eq_mul]
      have hlo := spread_ltf_fixedSet_collapse_prob g (blockLiveSet j) S hδ hdisj hS_heavy hlive_sum
      rw [hS_card] at hlo
      dsimp only [h]
      rw [ite_eq_left hm_lt_fanIn]
      exact le_min (fixedSetSurvivalProb_le_one g (blockLiveSet j)) hlo
  -- CDF bound: `Pr_j[X j ≤ t] ≤ (t + 1) / b` for all `t < b`.
  have hcdf : ∀ t < b,
      ((Finset.univ.filter fun j : Fin r → Fin b => X j ≤ t).card : ℝ) * (b : ℝ) ≤
        ((t : ℝ) + 1) * (Fintype.card (Fin r → Fin b) : ℝ) := by
    intro t ht
    have ht_lt : t < r * b := by
      calc t < b := ht
        _ = 1 * b := (one_mul b).symm
        _ ≤ r * b := Nat.mul_le_mul_right b hr
    have hsub : (Finset.univ.filter fun j : Fin r → Fin b => X j ≤ t) ⊆
        (Finset.univ.filter fun idx : Fin (r * b) => idx.val ≤ t).biUnion fun idx =>
          Finset.univ.filter fun j : Fin r → Fin b => e idx ∈ blockLiveSet j := by
      intro j hj
      have hle : X j ≤ t := (Finset.mem_filter.mp hj).2
      refine Finset.mem_biUnion.mpr ⟨rankFin j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact (Finset.mem_filter.mp (Finset.min'_mem _ (hlive_ne j))).2
    have hcard_idx : (Finset.univ.filter fun idx : Fin (r * b) => idx.val ≤ t).card = t + 1 := by
      have hbij : (Finset.univ.filter fun idx : Fin (r * b) => idx.val ≤ t).card =
          (Finset.univ : Finset (Fin (t + 1))).card := by
        refine Finset.card_bij
          (fun idx hidx => (⟨idx.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hidx).2⟩ : Fin (t + 1)))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin (t + 1) → ℕ) h))
          (fun k _ => ⟨⟨k.val, by have := k.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k.val ≤ t by have := k.isLt; omega⟩,
            Fin.ext rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hnat : (Finset.univ.filter fun j : Fin r → Fin b => X j ≤ t).card * b ≤
        (t + 1) * b ^ r := by
      calc (Finset.univ.filter fun j : Fin r → Fin b => X j ≤ t).card * b
          ≤ (∑ idx ∈ Finset.univ.filter (fun idx : Fin (r * b) => idx.val ≤ t),
              (Finset.univ.filter fun j : Fin r → Fin b => e idx ∈ blockLiveSet j).card) * b :=
            Nat.mul_le_mul_right b ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
        _ = ∑ idx ∈ Finset.univ.filter (fun idx : Fin (r * b) => idx.val ≤ t),
              ((Finset.univ.filter fun j : Fin r → Fin b => e idx ∈ blockLiveSet j).card * b) :=
            Finset.sum_mul _ _ _
        _ = ∑ _idx ∈ Finset.univ.filter (fun idx : Fin (r * b) => idx.val ≤ t), b ^ r := by
            refine Finset.sum_congr rfl fun idx _ => ?_
            convert card_blockChoice_mem_mul hr (e idx)
        _ = (t + 1) * b ^ r := by rw [Finset.sum_const, hcard_idx, smul_eq_mul]
    have hcard_fun : Fintype.card (Fin r → Fin b) = b ^ r := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hcard_fun]
    exact_mod_cast hnat
  -- Combine `blockSurvivalProb_eq_avg`, `hpt`, and `avg_antitone_le_of_cdf_le`.
  have hcard_fun : Fintype.card (Fin r → Fin b) = b ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hrange : ∑ t ∈ Finset.range b, h t =
      ∑ t ∈ Finset.range (min b g.fanIn), min (1 : ℝ) ((r : ℝ) / Real.sqrt ((t : ℝ) + 1)) := by
    have hsub_r : Finset.range (min b g.fanIn) ⊆ Finset.range b :=
      Finset.range_mono (Nat.min_le_left _ _)
    rw [← Finset.sum_subset hsub_r]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have htlt : t < g.fanIn := lt_of_lt_of_le (Finset.mem_range.mp ht) (Nat.min_le_right _ _)
      simp [h, htlt]
    · intro t ht hnt
      have htb : t < b := Finset.mem_range.mp ht
      have hge : min b g.fanIn ≤ t := not_lt.mp (fun hlt => hnt (Finset.mem_range.mpr hlt))
      have hnot : ¬ t < g.fanIn := by omega
      simp [h, hnot]
  rw [blockSurvivalProb_eq_avg, ← hrange]
  calc (∑ j : Fin r → Fin b, fixedSetSurvivalProb g (blockLiveSet j)) / ((b ^ r : ℕ) : ℝ)
      ≤ (∑ j : Fin r → Fin b, h (X j)) / (Fintype.card (Fin r → Fin b) : ℝ) := by
        rw [hcard_fun]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hpt j) (by positivity)
    _ ≤ (∑ t ∈ Finset.range b, h t) / (b : ℝ) := avg_antitone_le_of_cdf_le hb X h hanti hcdf

/-- **Kane–Williams / IPS `√min(b, d) / b` `LTF` Block-Restriction Shrinkage:**
`blockSurvivalProb g ≤ 2 r √(min b g.fanIn) / b`. -/
theorem ltf_blockRestriction_survival_le_sqrt_min {r b : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    (g : RealLTF (r * b)) :
    blockSurvivalProb g ≤
      (2 * (r : ℝ) * Real.sqrt ((min b g.fanIn : ℕ) : ℝ)) / (b : ℝ) := by
  have h1 := ltf_blockRestriction_survival_le_sum hr hb g
  have h2 : ∑ t ∈ Finset.range (min b g.fanIn), min (1 : ℝ) ((r : ℝ) / Real.sqrt ((t : ℝ) + 1)) ≤
      2 * (r : ℝ) * Real.sqrt ((min b g.fanIn : ℕ) : ℝ) := by
    calc ∑ t ∈ Finset.range (min b g.fanIn), min (1 : ℝ) ((r : ℝ) / Real.sqrt ((t : ℝ) + 1))
        ≤ ∑ t ∈ Finset.range (min b g.fanIn), (r : ℝ) * (1 / Real.sqrt ((t : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact (min_le_right _ _).trans_eq (by ring)
      _ = (r : ℝ) * ∑ t ∈ Finset.range (min b g.fanIn), 1 / Real.sqrt ((t : ℝ) + 1) := by
          rw [Finset.mul_sum]
      _ ≤ (r : ℝ) * (2 * Real.sqrt ((min b g.fanIn : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_two_sqrt _) (Nat.cast_nonneg r)
      _ = 2 * (r : ℝ) * Real.sqrt ((min b g.fanIn : ℕ) : ℝ) := by ring
  exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))

/-- **Gate-Shrinkage Corollary:** `blockSurvivalProb g ≤ 2 r / √b` for EVERY real-weight `LTF`. -/
theorem ltf_blockRestriction_survival_le_sqrt_b {r b : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    (g : RealLTF (r * b)) :
    blockSurvivalProb g ≤ (2 * (r : ℝ)) / Real.sqrt (b : ℝ) := by
  have h1 := ltf_blockRestriction_survival_le_sqrt_min hr hb g
  have hmin : Real.sqrt ((min b g.fanIn : ℕ) : ℝ) ≤ Real.sqrt (b : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.min_le_left _ _))
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt : Real.sqrt (b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hbpos).ne'
  calc blockSurvivalProb g
      ≤ (2 * (r : ℝ) * Real.sqrt (b : ℝ)) / (b : ℝ) :=
        h1.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmin (by positivity)) hbpos.le)
    _ = (2 * (r : ℝ)) / Real.sqrt (b : ℝ) := by
        field_simp [hsqrt]
        rw [Real.sq_sqrt hbpos.le]

/-- **Wire-Shrinkage Corollary:** `blockSurvivalProb g ≤ g.fanIn / b` for EVERY real-weight `LTF`. -/
theorem ltf_blockRestriction_survival_le_fanIn_div_b {r b : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    (g : RealLTF (r * b)) :
    blockSurvivalProb g ≤ (g.fanIn : ℝ) / (b : ℝ) := by
  have h1 := ltf_blockRestriction_survival_le_sum hr hb g
  have h2 : ∑ t ∈ Finset.range (min b g.fanIn), min (1 : ℝ) ((r : ℝ) / Real.sqrt ((t : ℝ) + 1)) ≤
      (g.fanIn : ℝ) := by
    calc ∑ t ∈ Finset.range (min b g.fanIn), min (1 : ℝ) ((r : ℝ) / Real.sqrt ((t : ℝ) + 1))
        ≤ ∑ _t ∈ Finset.range (min b g.fanIn), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = ((min b g.fanIn : ℕ) : ℝ) := by simp
      _ ≤ (g.fanIn : ℝ) := Nat.cast_le.mpr (Nat.min_le_right _ _)
  exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))

/-- **Depth-2 `THR ∘ LTF` Block-Restriction Collapse Theorem:**
For ANY `s`-gate, `W`-wire `Depth2ThrCircuit (r * b) s` (`r ≥ 1`, `b ≥ 1`), there EXISTS a
specific block restriction `(j, ρ)` under which `C` collapses to an equivalent
`Depth2ThrCircuit r s'` on the `r` live variables whose surviving gate count `s'` simultaneously
obeys ALL THREE Kane–Williams shrinkage bounds:
* `s' ≤ 2 r s / √b` (pure gate shrinkage),
* `s' ≤ 2 r √(s · W) / b` (gate–wire tradeoff shrinkage), and
* `s' ≤ W / b` (pure wire shrinkage). -/
theorem depth2Thr_blockRestriction_collapse_exists {r b s : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    (C : Depth2ThrCircuit (r * b) s) :
    ∃ (j : Fin r → Fin b) (ρ : Cube (r * b)) (s' : ℕ) (C' : Depth2ThrCircuit r s'),
      (s' : ℝ) ≤ (2 * (r : ℝ) * (s : ℝ)) / Real.sqrt (b : ℝ) ∧
      (s' : ℝ) ≤ (2 * (r : ℝ) * Real.sqrt ((s : ℝ) * (C.wireCount : ℝ))) / (b : ℝ) ∧
      (s' : ℝ) ≤ (C.wireCount : ℝ) / (b : ℝ) ∧
      (∀ z : Cube r, C'.eval z = C.eval (embedBlock j ρ z)) := by
  classical
  let Ω := (Fin r → Fin b) × Cube (r * b)
  have hΩ_ne : Nonempty Ω := ⟨(fun _ => ⟨0, by omega⟩, fun _ => false)⟩
  have hΩ_card : Fintype.card Ω = b ^ r * 2 ^ (r * b) := by
    simp [Ω, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  let survCount (p : Ω) : ℕ :=
    (Finset.univ.filter fun m : Fin s => blockGateSurvives (C.bottom m) p.1 p.2).card
  -- Compute exact average `∑ p, survCount p / |Ω| = ∑ m, blockSurvivalProb (C.bottom m)`.
  have havg : (∑ p : Ω, (survCount p : ℝ)) / (Fintype.card Ω : ℝ) =
      ∑ m : Fin s, blockSurvivalProb (C.bottom m) := by
    unfold blockSurvivalProb
    rw [← Finset.sum_div, hΩ_card]
    congr 1
    · have hdouble : ∑ p : Ω, survCount p =
          ∑ m : Fin s, (Finset.univ.filter fun p : Ω => blockGateSurvives (C.bottom m) p.1 p.2).card := by
        simp only [survCount, Finset.card_filter]
        exact Finset.sum_comm
      exact_mod_cast hdouble
    · push_cast; rfl
  -- Pigeonhole: pick `p* = (j*, ρ*)` minimizing `survCount`, so `survCount p* ≤ average`.
  obtain ⟨p₀, _, hp₀_min⟩ := Finset.exists_min_image Finset.univ survCount Finset.univ_nonempty
  have hp₀_le_avg : (survCount p₀ : ℝ) ≤ ∑ m : Fin s, blockSurvivalProb (C.bottom m) := by
    rw [← havg, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    calc (survCount p₀ : ℝ) * (Fintype.card Ω : ℝ)
        = ∑ _p : Ω, (survCount p₀ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p : Ω, (survCount p : ℝ) :=
          Finset.sum_le_sum fun p _ => Nat.cast_le.mpr (hp₀_min p (Finset.mem_univ p))
  -- Establish all three upper bounds on `∑ m, blockSurvivalProb (C.bottom m)`.
  have hb1 : ∑ m : Fin s, blockSurvivalProb (C.bottom m) ≤
      (2 * (r : ℝ) * (s : ℝ)) / Real.sqrt (b : ℝ) := by
    calc ∑ m : Fin s, blockSurvivalProb (C.bottom m)
        ≤ ∑ _m : Fin s, ((2 * (r : ℝ)) / Real.sqrt (b : ℝ)) :=
          Finset.sum_le_sum fun m _ => ltf_blockRestriction_survival_le_sqrt_b hr hb (C.bottom m)
      _ = (2 * (r : ℝ) * (s : ℝ)) / Real.sqrt (b : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hb2 : ∑ m : Fin s, blockSurvivalProb (C.bottom m) ≤
      (2 * (r : ℝ) * Real.sqrt ((s : ℝ) * (C.wireCount : ℝ))) / (b : ℝ) := by
    have hcs : ∑ m : Fin s, Real.sqrt ((C.bottom m).fanIn : ℝ) ≤
        Real.sqrt ((s : ℝ) * (C.wireCount : ℝ)) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin s))
        (fun _ => (1 : ℝ)) (fun m => Real.sqrt ((C.bottom m).fanIn : ℝ))
      have hsq : (∑ m : Fin s, Real.sqrt ((C.bottom m).fanIn : ℝ)) ^ 2 ≤
          (Real.sqrt ((s : ℝ) * (C.wireCount : ℝ))) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        calc (∑ m : Fin s, Real.sqrt ((C.bottom m).fanIn : ℝ)) ^ 2
            = (∑ m : Fin s, (1 : ℝ) * Real.sqrt ((C.bottom m).fanIn : ℝ)) ^ 2 := by simp
          _ ≤ (∑ _m : Fin s, (1 : ℝ) ^ 2) * ∑ m : Fin s, (Real.sqrt ((C.bottom m).fanIn : ℝ)) ^ 2 := h
          _ = (s : ℝ) * (C.wireCount : ℝ) := by
              simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_one, Real.sq_sqrt (Nat.cast_nonneg _), Depth2ThrCircuit.wireCount, Nat.cast_sum]
      exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    calc ∑ m : Fin s, blockSurvivalProb (C.bottom m)
        ≤ ∑ m : Fin s, ((2 * (r : ℝ) * Real.sqrt ((C.bottom m).fanIn : ℝ)) / (b : ℝ)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          refine (ltf_blockRestriction_survival_le_sqrt_min hr hb (C.bottom m)).trans ?_
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.min_le_right _ _))
      _ = (2 * (r : ℝ) * ∑ m : Fin s, Real.sqrt ((C.bottom m).fanIn : ℝ)) / (b : ℝ) := by
          rw [← Finset.sum_div, Finset.mul_sum]
      _ ≤ (2 * (r : ℝ) * Real.sqrt ((s : ℝ) * (C.wireCount : ℝ))) / (b : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcs (by positivity)) (by positivity)
  have hb3 : ∑ m : Fin s, blockSurvivalProb (C.bottom m) ≤ (C.wireCount : ℝ) / (b : ℝ) := by
    calc ∑ m : Fin s, blockSurvivalProb (C.bottom m)
        ≤ ∑ m : Fin s, (((C.bottom m).fanIn : ℝ) / (b : ℝ)) :=
          Finset.sum_le_sum fun m _ => ltf_blockRestriction_survival_le_fanIn_div_b hr hb (C.bottom m)
      _ = (C.wireCount : ℝ) / (b : ℝ) := by
          rw [← Finset.sum_div]; unfold Depth2ThrCircuit.wireCount; push_cast; rfl
  -- Fold all constant bottom gates into `C'.top.θ`, keeping only the `s' = survCount p₀` survivors.
  let survSet : Finset (Fin s) :=
    Finset.univ.filter fun m : Fin s => blockGateSurvives (C.bottom m) p₀.1 p₀.2
  set s' := survSet.card
  let eSurv : Fin s' ≃ {m : Fin s // m ∈ survSet} :=
    (Fintype.equivFinOfCardEq (by simp [s'])).symm
  let constSum : ℝ :=
    ∑ m ∈ survSetᶜ, if (blockRestrictLTF (C.bottom m) p₀.1 p₀.2).eval (fun _ => false)
      then C.top.w m else 0
  let C' : Depth2ThrCircuit r s' :=
    { bottom := fun k => blockRestrictLTF (C.bottom (eSurv k).1) p₀.1 p₀.2
      top :=
        { w := fun k => C.top.w (eSurv k).1
          θ := C.top.θ - constSum } }
  have hC'_eval : ∀ z : Cube r, C'.eval z = C.eval (embedBlock p₀.1 p₀.2 z) := by
    intro z
    have hsplit : (∑ m : Fin s, if (C.bottom m).eval (embedBlock p₀.1 p₀.2 z) then C.top.w m else 0) =
        (∑ k : Fin s', if (blockRestrictLTF (C.bottom (eSurv k).1) p₀.1 p₀.2).eval z
          then C.top.w (eSurv k).1 else 0) + constSum := by
      rw [← Finset.sum_add_sum_compl survSet]
      congr 1
      · rw [← Finset.sum_attach survSet]
        change (∑ u : {m : Fin s // m ∈ survSet},
            if (C.bottom u.1).eval (embedBlock p₀.1 p₀.2 z) then C.top.w u.1 else 0) = _
        rw [← eSurv.sum_comp (fun u : {m : Fin s // m ∈ survSet} =>
          if (C.bottom u.1).eval (embedBlock p₀.1 p₀.2 z) then C.top.w u.1 else 0)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [blockRestrictLTF_eval]
      · unfold constSum
        refine Finset.sum_congr rfl fun m hm => ?_
        have hns : ¬ blockGateSurvives (C.bottom m) p₀.1 p₀.2 := by
          have := Finset.mem_compl.mp hm
          simpa [survSet] using this
        have hconst : (blockRestrictLTF (C.bottom m) p₀.1 p₀.2).eval z =
            (blockRestrictLTF (C.bottom m) p₀.1 p₀.2).eval (fun _ => false) := by
          by_contra hne
          exact hns ⟨z, fun _ => false, hne⟩
        rw [← blockRestrictLTF_eval, hconst]
    change decide (C.top.θ - constSum ≤
        ∑ k : Fin s', if (blockRestrictLTF (C.bottom (eSurv k).1) p₀.1 p₀.2).eval z
          then C.top.w (eSurv k).1 else 0) =
      decide (C.top.θ ≤
        ∑ m : Fin s, if (C.bottom m).eval (embedBlock p₀.1 p₀.2 z) then C.top.w m else 0)
    rw [hsplit]
    refine decide_eq_decide.mpr ?_
    constructor <;> intro h <;> linarith
  exact ⟨p₀.1, p₀.2, s', C', hp₀_le_avg.trans hb1, hp₀_le_avg.trans hb2, hp₀_le_avg.trans hb3,
    hC'_eval⟩

/-- **Sub-Threshold Collapse to Constant:**
Whenever a `Depth2ThrCircuit (r * b) s` satisfies `2 * r * s < √b` OR `C.wireCount < b`,
there exists a block restriction collapsing `C` to a constant (`dtDepth = 0`, `maxSensitivity = 0`). -/
theorem depth2Thr_subthreshold_collapses_to_const {r b s : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    (C : Depth2ThrCircuit (r * b) s)
    (hsmall : (2 * (r : ℝ) * (s : ℝ)) < Real.sqrt (b : ℝ) ∨ C.wireCount < b) :
    ∃ (j : Fin r → Fin b) (ρ : Cube (r * b)) (c : Bool),
      ∀ z : Cube r, C.eval (embedBlock j ρ z) = c := by
  obtain ⟨j, ρ, s', C', h1, _, h3, heval⟩ := depth2Thr_blockRestriction_collapse_exists hr hb C
  have hs'0 : s' = 0 := by
    have hlt1 : (s' : ℝ) < 1 := by
      rcases hsmall with hs | hw
      · exact lt_of_le_of_lt h1 ((div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr hs)
      · exact lt_of_le_of_lt h3 ((div_lt_one (by positivity)).mpr (by exact_mod_cast hw))
    have : s' < 1 := by exact_mod_cast hlt1
    omega
  refine ⟨j, ρ, C'.eval (fun _ => false), fun z => ?_⟩
  rw [← heval z]
  change decide (C'.top.θ ≤ ∑ m : Fin s', if (C'.bottom m).eval z then C'.top.w m else 0) =
    decide (C'.top.θ ≤ ∑ m : Fin s', if (C'.bottom m).eval (fun _ => false) then C'.top.w m else 0)
  have hsum : ∀ u : Cube r,
      (∑ m : Fin s', if (C'.bottom m).eval u then C'.top.w m else 0) = 0 := fun _ =>
    Finset.sum_eq_zero fun m _ => Fin.elim0 (hs'0 ▸ m)
  rw [hsum z, hsum (fun _ => false)]

private theorem mvPoly_totalDegree_prod_le {σ R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem mvPoly_totalDegree_sum_le {σ R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ) (hd : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hd a (Finset.mem_insert_self a s'))
          (ih fun i hi => hd i (Finset.mem_insert_of_mem hi)))

/-- **Exact Multilinear Polynomial Interpolation on `Cube k`:**
any Boolean function `f : Cube n → Bool` depending only on coordinates in `U : Finset (Fin n)`
is computed by an exact `DecTree n` of depth `≤ U.card` AND an exact real `MvPolynomial (Fin n) ℝ`
of `totalDegree ≤ U.card`. -/
theorem junta_exists_decTree_and_realPoly {n : ℕ} (f : Cube n → Bool) (U : Finset (Fin n))
    (hdep : ∀ x y : Cube n, (∀ i ∈ U, x i = y i) → f x = f y) :
    (∃ t : DecTree n, t.depth ≤ U.card ∧ ∀ x : Cube n, t.eval x = f x) ∧
    (∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ U.card ∧
      ∀ x : Cube n, MvPolynomial.eval (boolToReal x) P = bit (f x)) := by
  classical
  -- Part 1: Decision tree querying all variables in `U` (by induction on `U`).
  have hdt : ∀ (S : Finset (Fin n)) (g : Cube n → Bool),
      (∀ x y : Cube n, (∀ i ∈ S, x i = y i) → g x = g y) →
      ∃ t : DecTree n, t.depth ≤ S.card ∧ ∀ x : Cube n, t.eval x = g x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro g hg
        refine ⟨DecTree.leaf (g (fun _ => false)), by simp [DecTree.depth], fun x => ?_⟩
        exact hg _ _ (fun _ h => absurd h (Finset.notMem_empty _))
    | @insert a S' ha ih =>
        intro g hg
        let g0 : Cube n → Bool := fun x => g (fun i => if i = a then false else x i)
        let g1 : Cube n → Bool := fun x => g (fun i => if i = a then true else x i)
        have hg0 : ∀ x y : Cube n, (∀ i ∈ S', x i = y i) → g0 x = g0 y := by
          intro x y hxy; apply hg; intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simp
          · have hne : i ≠ a := fun h => ha (h ▸ hi')
            simp [hne, hxy i hi']
        have hg1 : ∀ x y : Cube n, (∀ i ∈ S', x i = y i) → g1 x = g1 y := by
          intro x y hxy; apply hg; intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simp
          · have hne : i ≠ a := fun h => ha (h ▸ hi')
            simp [hne, hxy i hi']
        obtain ⟨t0, hd0, he0⟩ := ih g0 hg0
        obtain ⟨t1, hd1, he1⟩ := ih g1 hg1
        refine ⟨DecTree.branch a t0 t1, ?_, ?_⟩
        · simp only [DecTree.depth, Finset.card_insert_of_notMem ha]
          omega
        · intro x
          simp only [DecTree.eval]
          cases hxa : x a
          · rw [he0 x]; apply hg; intro i _; by_cases hia : i = a
            · subst hia; simp [hxa]
            · simp [hia]
          · rw [he1 x]; apply hg; intro i _; by_cases hia : i = a
            · subst hia; simp [hxa]
            · simp [hia]
  -- Part 2: Exact `{0, 1}` Lagrange polynomial `∑_{v : U → Bool} bit(f(v)) * ∏_{i ∈ U} (if v i then X i else 1 - X i)`.
  let indPoly (v : Cube n) : MvPolynomial (Fin n) ℝ :=
    ∏ i ∈ U, if v i then MvPolynomial.X i else (1 - MvPolynomial.X i)
  have hind_deg : ∀ v : Cube n, (indPoly v).totalDegree ≤ U.card := by
    intro v
    calc (indPoly v).totalDegree
        ≤ ∑ i ∈ U, (if v i then (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)
            else 1 - MvPolynomial.X i).totalDegree := mvPoly_totalDegree_prod_le _ _
      _ ≤ ∑ _i ∈ U, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          cases v i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
          · simp
      _ = U.card := by simp
  have hind_eval : ∀ v x : Cube n,
      MvPolynomial.eval (boolToReal x) (indPoly v) = if (∀ i ∈ U, x i = v i) then 1 else 0 := by
    intro v x
    unfold indPoly
    rw [map_prod]
    by_cases hmatch : ∀ i ∈ U, x i = v i
    · rw [ite_eq_left hmatch]
      refine Finset.prod_eq_one fun i hi => ?_
      have hxv := hmatch i hi
      cases hv : v i <;> simp [hv, hxv, boolToReal, bit]
    · rw [ite_eq_right hmatch]
      push Not at hmatch
      rcases hmatch with ⟨i₀, hi₀, hne⟩
      refine Finset.prod_eq_zero hi₀ ?_
      cases hv : v i₀ <;> cases hx : x i₀ <;> simp_all [boolToReal, bit]
  -- Sum over `a : {i : Fin n // i ∈ U} → Bool` to avoid overcounting outside `U`.
  let extend (a : {i : Fin n // i ∈ U} → Bool) : Cube n :=
    fun i => if hi : i ∈ U then a ⟨i, hi⟩ else false
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ a : ({i : Fin n // i ∈ U} → Bool), MvPolynomial.C (bit (f (extend a))) * indPoly (extend a)
  have hP_deg : P.totalDegree ≤ U.card := by
    refine mvPoly_totalDegree_sum_le _ _ U.card fun a _ => ?_
    calc (MvPolynomial.C (bit (f (extend a))) * indPoly (extend a)).totalDegree
        ≤ (MvPolynomial.C (bit (f (extend a)))).totalDegree + (indPoly (extend a)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ U.card := by simp [hind_deg]
  have hP_eval : ∀ x : Cube n, MvPolynomial.eval (boolToReal x) P = bit (f x) := by
    intro x
    unfold P
    rw [map_sum]
    let a₀ : {i : Fin n // i ∈ U} → Bool := fun i => x i.1
    rw [Finset.sum_eq_single a₀]
    · rw [map_mul, MvPolynomial.eval_C, hind_eval]
      have hm : ∀ i ∈ U, x i = extend a₀ i := fun i hi => by simp [extend, hi, a₀]
      rw [ite_eq_left hm, mul_one, hdep (extend a₀) x (fun i hi => (hm i hi).symm)]
    · intro a _ hne
      rw [map_mul, MvPolynomial.eval_C, hind_eval]
      have hnot : ¬ ∀ i ∈ U, x i = extend a i := by
        intro hm; apply hne; funext ⟨i, hi⟩
        have := hm i hi; simpa [extend, hi, a₀] using this.symm
      rw [ite_eq_right hnot, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ a₀) hmem
  exact ⟨hdt U f hdep, ⟨P, hP_deg, hP_eval⟩⟩

/-- **Small-Support Depth-2 `THR ∘ LTF` Collapse to Decision Tree & Low-Degree Polynomial:**
any `Depth2AnyCircuit n s` whose combined Layer-1 support has cardinality `≤ D` (in particular,
`D = C.wireCount`) collapses to a `DecTree n` of depth `≤ D` and an exact real polynomial of
degree `≤ D` (and hence `maxSensitivity ≤ D`, `dtDepth ≤ D`). -/
theorem depth2Any_collapses_to_decTree_and_poly {n s : ℕ} (C : Depth2AnyCircuit n s) :
    (∃ t : DecTree n, t.depth ≤ C.wireCount ∧ ∀ x : Cube n, t.eval x = C.eval x) ∧
    (∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ C.wireCount ∧
      ∀ x : Cube n, MvPolynomial.eval (boolToReal x) P = bit (C.eval x)) := by
  classical
  let U : Finset (Fin n) := Finset.univ.biUnion fun m : Fin s => (C.bottom m).support
  have hU_card : U.card ≤ C.wireCount := Finset.card_biUnion_le
  have hdep : ∀ x y : Cube n, (∀ i ∈ U, x i = y i) → C.eval x = C.eval y := by
    intro x y hxy
    unfold Depth2AnyCircuit.eval
    congr 1; funext m
    exact (C.bottom m).eval_eq_of_agree_support fun i hi =>
      hxy i (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hi⟩)
  obtain ⟨⟨t, htd, hte⟩, ⟨P, hPd, hPe⟩⟩ := junta_exists_decTree_and_realPoly C.eval U hdep
  exact ⟨⟨t, htd.trans hU_card, hte⟩, ⟨P, hPd.trans hU_card, hPe⟩⟩

/-! ## Section 4: Pillar 2 — Radon + Sauer–Shelah Counting & Unconditional Super-Linear Single-Input `THR ∘ THR` (`TC0Circuit N 2`) Lower Bounds -/

/-! ### 4.1 Radon's Theorem & Unified Sauer–Shelah Halfspace / Hyperplane-Arrangement Counting -/

/-- **Radon Linear Dependence:** any `d + 2` vectors in `ℝ^(d + 1)` satisfy a nontrivial
homogeneous linear relation `∑ j, c j * v j i = 0`. -/
theorem radon_linear_dependence {d : ℕ} (v : Fin (d + 2) → (Fin (d + 1) → ℝ)) :
    ∃ c : Fin (d + 2) → ℝ, c ≠ 0 ∧ ∀ i : Fin (d + 1), ∑ j : Fin (d + 2), c j * v j i = 0 := by
  let T : (Fin (d + 2) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun c i => ∑ j : Fin (d + 2), c j * v j i
      map_add' := fun c₁ c₂ => by
        funext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hnotinj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨c₁, c₂, heq, hne⟩
  refine ⟨c₁ - c₂, sub_ne_zero.mpr hne, fun i => ?_⟩
  have h0 : T (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
  exact congrFun h0 i

/-- **Radon Affine Dependence:** any `d + 2` points in `ℝ^d` have a nonzero balanced relation
`∑ j, c j = 0` and `∀ i, ∑ j, c j * v j i = 0`. -/
theorem radon_affine_dependence {d : ℕ} (v : Fin (d + 2) → (Fin d → ℝ)) :
    ∃ c : Fin (d + 2) → ℝ, c ≠ 0 ∧ (∑ j : Fin (d + 2), c j = 0) ∧
      ∀ i : Fin d, ∑ j : Fin (d + 2), c j * v j i = 0 := by
  obtain ⟨c, hne, hrel⟩ := radon_linear_dependence (fun j => Fin.cons (1 : ℝ) (v j))
  refine ⟨c, hne, ?_, ?_⟩
  · simpa using hrel 0
  · intro i
    simpa using hrel i.succ

/-- Elementary binomial tail bound: `∑ k ∈ Finset.Iic d, Nat.choose N k ≤ (N + 1) ^ d`. -/
theorem sum_choose_le_succ_pow (N d : ℕ) :
    ∑ k ∈ Finset.Iic d, Nat.choose N k ≤ (N + 1) ^ d := by
  have hch_le : ∀ k : ℕ, Nat.choose N k ≤ N ^ k := fun k => by
    calc Nat.choose N k
        ≤ k.factorial * Nat.choose N k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
      _ = N.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose N k).symm
      _ ≤ N ^ k := Nat.descFactorial_le_pow N k
  induction d with
  | zero => simp
  | succ d ih =>
      have hins : Finset.Iic (d + 1) = insert (d + 1) (Finset.Iic d) := by
        ext k; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have hni : d + 1 ∉ Finset.Iic d := by simp
      rw [hins, Finset.sum_insert hni]
      calc Nat.choose N (d + 1) + ∑ k ∈ Finset.Iic d, Nat.choose N k
          ≤ N ^ (d + 1) + (N + 1) ^ d := Nat.add_le_add (hch_le (d + 1)) ih
        _ ≤ N * (N + 1) ^ d + (N + 1) ^ d := by
            refine Nat.add_le_add_right ?_ _
            rw [pow_succ']
            exact Nat.mul_le_mul_left N (Nat.pow_le_pow_left (Nat.le_succ N) d)
        _ = (N + 1) ^ (d + 1) := by rw [pow_succ']; ring

/-- Number of distinct Boolean dichotomies on `α` realizable by homogeneous real halfspaces
`decide (0 ≤ ∑ i, W i * u a i)` in `ℝ^(d + 1)`. -/
noncomputable def homogeneousHalfspaceCount {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    (u : α → (Fin (d + 1) → ℝ)) : ℕ :=
  open Classical in
  (Finset.univ.filter fun f : α → Bool =>
    ∃ W : Fin (d + 1) → ℝ, ∀ a : α, decide (0 ≤ ∑ i : Fin (d + 1), W i * u a i) = f a).card

/-- **Unified Sauer–Shelah Bound for Homogeneous Halfspace Dichotomies in `ℝ^(d + 1)`:**
Given ANY finite ground set `α` and ANY embedding `u : α → (Fin (d + 1) → ℝ)`, the family of
subsets `{a : α | 0 ≤ ∑ i, W i * u a i}` as `W` ranges over `Fin (d + 1) → ℝ` shatters NO
subset of cardinality `d + 2`, hence has cardinality at most `∑ k ∈ Iic (d + 1), C(|α|, k) ≤ (|α| + 1)^(d + 1)`. -/
theorem homogeneous_halfspaces_card_le_sum_choose {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    (u : α → (Fin (d + 1) → ℝ)) :
    homogeneousHalfspaceCount u ≤
      ∑ k ∈ Finset.Iic (d + 1), Nat.choose (Fintype.card α) k := by
  classical
  unfold homogeneousHalfspaceCount
  let toSet : (α → Bool) ≃ Finset α :=
    { toFun := fun f => Finset.univ.filter fun a => f a = true
      invFun := fun A a => decide (a ∈ A)
      left_inv := fun f => by funext a; cases h : f a <;> simp [h]
      right_inv := fun A => by ext a; simp }
  let famF : Finset (α → Bool) :=
    Finset.univ.filter fun f : α → Bool =>
      ∃ W : Fin (d + 1) → ℝ, ∀ a : α, decide (0 ≤ ∑ i : Fin (d + 1), W i * u a i) = f a
  let 𝒜 : Finset (Finset α) := famF.image toSet
  have hcard_eq : famF.card = 𝒜.card := (Finset.card_image_of_injective _ toSet.injective).symm
  -- Show `𝒜.vcDim ≤ d + 1` by Radon's theorem!
  have hvc : 𝒜.vcDim ≤ d + 1 := by
    by_contra hgt
    have hge : d + 2 ≤ 𝒜.vcDim := by omega
    -- Find a shattered set `S` of card `𝒜.vcDim ≥ d + 2`.
    unfold Finset.vcDim at hge
    have hne_sh : 𝒜.shatterer.Nonempty := by
      by_contra hempty
      have heq : 𝒜.shatterer = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
      simp [heq] at hge
    obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image 𝒜.shatterer Finset.card hne_sh
    have hS_card : d + 2 ≤ S.card := by
      have hsup : 𝒜.shatterer.sup Finset.card ≤ S.card := Finset.sup_le fun T hT => hS_max T hT
      omega
    obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hS_card
    have hS'_sh : 𝒜.Shatters S' := (Finset.mem_shatterer.mp hS_mem).mono_right hS'_sub
    -- Biject `Fin (d + 2) ≃ S'` and apply `radon_linear_dependence`.
    let eS : Fin (d + 2) ≃ {a : α // a ∈ S'} :=
      (Fintype.equivFinOfCardEq (by simp [hS'_card])).symm
    obtain ⟨c₀, hc₀_ne, hrel₀⟩ := radon_linear_dependence (fun j => u (eS j).1)
    -- Ensure at least one coordinate is strictly negative (negating `c₀` if needed).
    have hex_neg : ∃ c : Fin (d + 2) → ℝ,
        (∃ j₁, c j₁ < 0) ∧ ∀ i : Fin (d + 1), ∑ j : Fin (d + 2), c j * u (eS j).1 i = 0 := by
      by_cases hneg : ∃ j₁, c₀ j₁ < 0
      · exact ⟨c₀, hneg, hrel₀⟩
      · push Not at hneg
        have hex_pos : ∃ j₁, 0 < c₀ j₁ := by
          by_contra hno; push Not at hno
          apply hc₀_ne; funext j; exact le_antisymm (hno j) (hneg j)
        rcases hex_pos with ⟨j₁, hj₁⟩
        refine ⟨-c₀, ⟨j₁, by simp [hj₁]⟩, fun i => ?_⟩
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hrel₀ i, neg_zero]
    rcases hex_neg with ⟨c, ⟨j₁, hj₁_neg⟩, hrel⟩
    -- Target subset `T := {eS j | 0 ≤ c j} ⊆ S'`.
    let T : Finset α := (Finset.univ.filter fun j : Fin (d + 2) => 0 ≤ c j).image (fun j => (eS j).1)
    have hT_sub : T ⊆ S' := by
      intro a ha; rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩; exact (eS j).2
    obtain ⟨A, hA_mem, hAT⟩ := hS'_sh hT_sub
    rcases Finset.mem_image.mp hA_mem with ⟨f, hf_fam, rfl⟩
    obtain ⟨W, hW⟩ := (Finset.mem_filter.mp hf_fam).2
    let M (j : Fin (d + 2)) : ℝ := ∑ i : Fin (d + 1), W i * u (eS j).1 i
    have hterm_nn : ∀ j : Fin (d + 2), 0 ≤ c j * M j := by
      intro j
      by_cases hcj : 0 ≤ c j
      · have hmemT : (eS j).1 ∈ T :=
          Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩, rfl⟩
        have hmemA : (eS j).1 ∈ toSet f := (Finset.mem_inter.mp (hAT.symm ▸ hmemT)).2
        have hft : f (eS j).1 = true := (Finset.mem_filter.mp hmemA).2
        have hge : 0 ≤ M j := of_decide_eq_true ((hW (eS j).1).trans hft)
        exact mul_nonneg hcj hge
      · have hcn : c j < 0 := lt_of_not_ge hcj
        have hnotT : (eS j).1 ∉ T := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨j', hj', heq⟩
          have hjj' : j' = j := eS.injective (Subtype.ext heq)
          exact hcj (hjj' ▸ (Finset.mem_filter.mp hj').2)
        have hnotA : (eS j).1 ∉ toSet f := by
          intro hm
          exact hnotT (hAT ▸ Finset.mem_inter.mpr ⟨(eS j).2, hm⟩)
        have hff : f (eS j).1 = false := by
          cases hfv : f (eS j).1
          · rfl
          · exfalso; exact hnotA (by simp [toSet, hfv])
        have hlt : M j < 0 := lt_of_not_ge (of_decide_eq_false ((hW (eS j).1).trans hff))
        exact mul_nonneg_of_nonpos_of_nonpos hcn.le hlt.le
    have hj₁_pos : 0 < c j₁ * M j₁ := by
      have hnotT : (eS j₁).1 ∉ T := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨j', hj', heq⟩
        have hjj' : j' = j₁ := eS.injective (Subtype.ext heq)
        exact (not_le.mpr hj₁_neg) (hjj' ▸ (Finset.mem_filter.mp hj').2)
      have hnotA : (eS j₁).1 ∉ toSet f := fun hm =>
        hnotT (hAT ▸ Finset.mem_inter.mpr ⟨(eS j₁).2, hm⟩)
      have hff : f (eS j₁).1 = false := by
        cases hfv : f (eS j₁).1
        · rfl
        · exfalso; exact hnotA (by simp [toSet, hfv])
      have hlt : M j₁ < 0 := lt_of_not_ge (of_decide_eq_false ((hW (eS j₁).1).trans hff))
      exact mul_pos_of_neg_of_neg hj₁_neg hlt
    have hpos : 0 < ∑ j : Fin (d + 2), c j * M j :=
      Finset.sum_pos' (fun j _ => hterm_nn j) ⟨j₁, Finset.mem_univ j₁, hj₁_pos⟩
    have hzero : (∑ j : Fin (d + 2), c j * M j) = 0 := by
      calc (∑ j : Fin (d + 2), c j * ∑ i : Fin (d + 1), W i * u (eS j).1 i)
          = ∑ j : Fin (d + 2), ∑ i : Fin (d + 1), W i * (c j * u (eS j).1 i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin (d + 1), W i * ∑ j : Fin (d + 2), c j * u (eS j).1 i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hrel i, mul_zero]
    linarith
  -- Apply Mathlib's Sauer–Shelah lemma `card_le_card_shatterer` + `card_shatterer_le_sum_vcDim`.
  have hss : 𝒜.card ≤ ∑ k ∈ Finset.Iic (d + 1), Nat.choose (Fintype.card α) k := by
    calc 𝒜.card
        ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
      _ ≤ ∑ k ∈ Finset.Iic 𝒜.vcDim, Nat.choose (Fintype.card α) k := Finset.card_shatterer_le_sum_vcDim
      _ ≤ ∑ k ∈ Finset.Iic (d + 1), Nat.choose (Fintype.card α) k :=
          Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
  change famF.card ≤ _
  rw [hcard_eq]
  exact hss

/-- Set of all Boolean functions `Cube r → Bool` computable by a real-weight `RealLTF r`. -/
noncomputable def realLTFFunctions (r : ℕ) : Finset (Cube r → Bool) :=
  open Classical in
  Finset.univ.filter fun f : Cube r → Bool => ∃ g : RealLTF r, ∀ x : Cube r, g.eval x = f x

/-- **Sauer–Shelah `RealLTF` Function Count:**
the number of distinct real-weight LTFs on `Cube r` is at most `2^((r + 1)^2)`. -/
theorem card_realLTF_le (r : ℕ) : (realLTFFunctions r).card ≤ 2 ^ ((r + 1) ^ 2) := by
  classical
  let u : Cube r → (Fin (r + 1) → ℝ) := fun x => Fin.cons (-1 : ℝ) (boolToReal x)
  have hsub : realLTFFunctions r ⊆
      Finset.univ.filter fun f : Cube r → Bool =>
        ∃ W : Fin (r + 1) → ℝ, ∀ x : Cube r, decide (0 ≤ ∑ i : Fin (r + 1), W i * u x i) = f x := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨g, hg⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Fin.cons g.θ g.w, fun x => ?_⟩⟩
    rw [← hg x, g.eval_eq_evalFeatureRealLTF]
    unfold evalFeatureRealLTF
    rw [Fin.sum_univ_succ]
    simp only [u, Fin.cons_zero, Fin.cons_succ]
    refine decide_eq_decide.mpr ?_
    constructor <;> intro h <;> linarith
  have hle1 : (realLTFFunctions r).card ≤
      ∑ k ∈ Finset.Iic (r + 1), Nat.choose (Fintype.card (Cube r)) k :=
    (Finset.card_le_card hsub).trans (by
      have := homogeneous_halfspaces_card_le_sum_choose u
      unfold homogeneousHalfspaceCount at this
      convert this)
  have hcard : Fintype.card (Cube r) = 2 ^ r := by simp
  rw [hcard] at hle1
  calc (realLTFFunctions r).card
      ≤ (2 ^ r + 1) ^ (r + 1) := hle1.trans (sum_choose_le_succ_pow (2 ^ r) (r + 1))
    _ ≤ (2 ^ (r + 1)) ^ (r + 1) := by
        refine Nat.pow_le_pow_left ?_ (r + 1)
        have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        rw [pow_succ']; omega
    _ = 2 ^ ((r + 1) ^ 2) := by rw [← pow_mul, sq]

/-- Set of functions `Cube r → Bool` computable by a top `RealLTF s'` above fixed bottom gates `B`. -/
noncomputable def topLTFFunctionsOn {r s' : ℕ} (B : Fin s' → Cube r → Bool) :
    Finset (Cube r → Bool) :=
  open Classical in
  Finset.univ.filter fun f : Cube r → Bool =>
    ∃ top : RealLTF s', ∀ x : Cube r, top.eval (fun m => B m x) = f x

theorem card_topLTF_on_fixed_bottom_le {r s' : ℕ} (B : Fin s' → Cube r → Bool) :
    (topLTFFunctionsOn B).card ≤ 2 ^ ((r + 1) * (s' + 1)) := by
  classical
  let u : Cube r → (Fin (s' + 1) → ℝ) :=
    fun x => Fin.cons (-1 : ℝ) (boolToReal (fun m => B m x))
  have hsub : topLTFFunctionsOn B ⊆
      Finset.univ.filter fun f : Cube r → Bool =>
        ∃ W : Fin (s' + 1) → ℝ, ∀ x : Cube r, decide (0 ≤ ∑ i : Fin (s' + 1), W i * u x i) = f x := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨top, htop⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Fin.cons top.θ top.w, fun x => ?_⟩⟩
    rw [← htop x, top.eval_eq_evalFeatureRealLTF]
    unfold evalFeatureRealLTF
    rw [Fin.sum_univ_succ]
    simp only [u, Fin.cons_zero, Fin.cons_succ]
    refine decide_eq_decide.mpr ?_
    constructor <;> intro h <;> linarith
  have hle1 : (topLTFFunctionsOn B).card ≤
      ∑ k ∈ Finset.Iic (s' + 1), Nat.choose (Fintype.card (Cube r)) k :=
    (Finset.card_le_card hsub).trans (by
      have := homogeneous_halfspaces_card_le_sum_choose u
      unfold homogeneousHalfspaceCount at this
      convert this)
  have hcard : Fintype.card (Cube r) = 2 ^ r := by simp
  rw [hcard] at hle1
  calc (topLTFFunctionsOn B).card
      ≤ (2 ^ r + 1) ^ (s' + 1) := hle1.trans (sum_choose_le_succ_pow (2 ^ r) (s' + 1))
    _ ≤ (2 ^ (r + 1)) ^ (s' + 1) := by
        refine Nat.pow_le_pow_left ?_ (s' + 1)
        have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        rw [pow_succ']; omega
    _ = 2 ^ ((r + 1) * (s' + 1)) := by rw [← pow_mul]

/-- Set of all Boolean functions `Cube r → Bool` computable by a `Depth2ThrCircuit r s'`. -/
noncomputable def depth2ThrFunctions (r s' : ℕ) : Finset (Cube r → Bool) :=
  open Classical in
  Finset.univ.filter fun f : Cube r → Bool =>
    ∃ C : Depth2ThrCircuit r s', ∀ x : Cube r, C.eval x = f x

/-- **Sauer–Shelah Counting Bound for Unrestricted Real-Weight `THR_{s'} ∘ LTF`:**
at most `2^((r + 1) + s' * (r + 1) * (r + 2))` Boolean functions on `Cube r` are computable by
a `Depth2ThrCircuit r s'`. -/
theorem card_depth2Thr_le (r s' : ℕ) :
    (depth2ThrFunctions r s').card ≤ 2 ^ ((r + 1) + s' * (r + 1) * (r + 2)) := by
  classical
  let tuples : Finset (Fin s' → Cube r → Bool) :=
    Finset.univ.filter fun B : Fin s' → Cube r → Bool => ∀ m : Fin s', B m ∈ realLTFFunctions r
  have hsub : depth2ThrFunctions r s' ⊆ tuples.biUnion topLTFFunctionsOn := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨C, hC⟩
    let B : Fin s' → Cube r → Bool := fun m => (C.bottom m).eval
    refine Finset.mem_biUnion.mpr ⟨B, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨C.bottom m, fun _ => rfl⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨C.top, fun x => hC x⟩⟩
  have htuples_card : tuples.card = (realLTFFunctions r).card ^ s' := by
    have hbij : tuples.card = Fintype.card (Fin s' → {f : Cube r → Bool // f ∈ realLTFFunctions r}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun B hB m => ⟨B m, (Finset.mem_filter.mp hB).2 m⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun B₁ _ B₂ _ h => by funext m; exact congrArg Subtype.val (congrFun h m))
        (fun g _ => ⟨fun m => (g m).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m => (g m).2⟩,
          by funext m; rfl⟩)
    rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  calc (depth2ThrFunctions r s').card
      ≤ ∑ B ∈ tuples, (topLTFFunctionsOn B).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _B ∈ tuples, 2 ^ ((r + 1) * (s' + 1)) :=
        Finset.sum_le_sum fun B _ => card_topLTF_on_fixed_bottom_le B
    _ = tuples.card * 2 ^ ((r + 1) * (s' + 1)) := by simp [Finset.sum_const]
    _ = (realLTFFunctions r).card ^ s' * 2 ^ ((r + 1) * (s' + 1)) := by rw [htuples_card]
    _ ≤ (2 ^ ((r + 1) ^ 2)) ^ s' * 2 ^ ((r + 1) * (s' + 1)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_realLTF_le r) s')
    _ = 2 ^ ((r + 1) + s' * (r + 1) * (r + 2)) := by
        rw [← pow_mul, ← pow_add]
        congr 1; ring

/-- Number of distinct hidden activation bit-vectors in `Cube h` emitted by `h` feature LTFs
`(w_m, θ_m)` on feature map `φ : α → Fin d → ℝ` across `S : Finset α`. -/
noncomputable def featureLayerRangeCard {α : Type*} {d h : ℕ}
    (S : Finset α) (φ : α → Fin d → ℝ) (w : Fin h → Fin d → ℝ) (θ : Fin h → ℝ) : ℕ :=
  open Classical in
  (S.image fun a => (fun m : Fin h => evalFeatureRealLTF φ (w m) (θ m) a)).card

/-- **Hyperplane-Arrangement Capacity Theorem (Dual Sauer–Shelah):**
for ANY `d`-dimensional feature map `φ : α → Fin d → ℝ` and ANY `h` real-weight threshold neurons
`(w_m, θ_m)`, the number of distinct hidden activation bit-vectors in `Cube h` emitted across ANY
finite input set `S : Finset α` is at most `∑ k ∈ Iic (d + 1), C(h, k) ≤ (h + 1)^(d + 1)`
(and also at most `2^h`). -/
theorem ltf_layer_range_card_le {α : Type*} {d h : ℕ}
    (S : Finset α) (φ : α → Fin d → ℝ) (w : Fin h → Fin d → ℝ) (θ : Fin h → ℝ) :
    featureLayerRangeCard S φ w θ ≤ ∑ k ∈ Finset.Iic (d + 1), Nat.choose h k ∧
    featureLayerRangeCard S φ w θ ≤ (h + 1) ^ (d + 1) ∧
    featureLayerRangeCard S φ w θ ≤ 2 ^ h := by
  classical
  unfold featureLayerRangeCard
  let img : Finset (Cube h) := S.image fun a => fun m : Fin h => evalFeatureRealLTF φ (w m) (θ m) a
  let u : Fin h → (Fin (d + 1) → ℝ) := fun m => Fin.cons (-(θ m)) (w m)
  have hsub : img ⊆
      Finset.univ.filter fun f : Fin h → Bool =>
        ∃ W : Fin (d + 1) → ℝ, ∀ m : Fin h, decide (0 ≤ ∑ i : Fin (d + 1), W i * u m i) = f m := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨a, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Fin.cons (1 : ℝ) (φ a), fun m => ?_⟩⟩
    unfold evalFeatureRealLTF
    rw [Fin.sum_univ_succ]
    simp only [u, Fin.cons_zero, Fin.cons_succ]
    refine decide_eq_decide.mpr ?_
    have hcomm : (∑ x : Fin d, φ a x * w m x) = ∑ x : Fin d, w m x * φ a x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hcomm]
    constructor <;> intro h <;> linarith
  have h1 : img.card ≤ ∑ k ∈ Finset.Iic (d + 1), Nat.choose h k := by
    have hle := (Finset.card_le_card hsub).trans (by
      have := homogeneous_halfspaces_card_le_sum_choose u
      unfold homogeneousHalfspaceCount at this
      convert this)
    simpa only [Fintype.card_fin] using hle
  have h2 : img.card ≤ (h + 1) ^ (d + 1) := h1.trans (sum_choose_le_succ_pow h (d + 1))
  have h3 : img.card ≤ 2 ^ h :=
    (Finset.card_le_univ img).trans_eq (by simp [Finset.card_univ])
  exact ⟨h1, h2, h3⟩

/-! ### 4.2 Existence of `THR ∘ THR`-Hard Truth Tables & Unconditional Super-Linear Andreev Lower Bounds -/

private theorem depth2ThrFunctions_mono {r s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    depth2ThrFunctions r s₁ ⊆ depth2ThrFunctions r s₂ := by
  classical
  intro f hf
  rcases (Finset.mem_filter.mp hf).2 with ⟨C, hC⟩
  let C' : Depth2ThrCircuit r s₂ :=
    { bottom := fun m => if hm : m.val < s₁ then C.bottom ⟨m.val, hm⟩ else { w := fun _ => 0, θ := 1 }
      top :=
        { w := fun m => if hm : m.val < s₁ then C.top.w ⟨m.val, hm⟩ else 0
          θ := C.top.θ } }
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨C', fun x => ?_⟩⟩
  rw [← hC x]
  change decide (C.top.θ ≤ ∑ m : Fin s₂,
      if (C'.bottom m).eval x then (if hm : m.val < s₁ then C.top.w ⟨m.val, hm⟩ else 0) else 0) =
    decide (C.top.θ ≤ ∑ m : Fin s₁, if (C.bottom m).eval x then C.top.w m else 0)
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (C.top.θ ≤ ·) ?_))
  let S₁ : Finset (Fin s₂) := Finset.univ.filter fun m : Fin s₂ => m.val < s₁
  rw [← Finset.sum_subset (Finset.subset_univ S₁)]
  · refine Finset.sum_bij
      (fun m hm => (⟨m.val, (Finset.mem_filter.mp hm).2⟩ : Fin s₁))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin s₁ → ℕ) h))
      (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.isLt hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
      (fun m hm => ?_)
    have hlt : m.val < s₁ := (Finset.mem_filter.mp hm).2
    simp only [C', dite_eq_left hlt]
  · intro m _ hm
    have hnot : ¬ m.val < s₁ := fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [dite_eq_right hnot]

/-- **Existence of Shift-Invariant `THR ∘ THR`-Hard Truth Table:**
Whenever `(2 * r + 1) + s₀ * (r + 1) * (r + 2) < 2 ^ r`, there exists `y : Cube (2 ^ r)` such that
for EVERY input XOR-shift `c : Cube r`, EVERY `s' ≤ s₀`, and EVERY `Depth2ThrCircuit r s'`, `C`
cannot compute `z ↦ y (andreevAddress r (fun i => xor (z i) (c i)))`. -/
theorem exists_thr_hard_table (r s₀ : ℕ)
    (hbudget : (2 * r + 1) + s₀ * (r + 1) * (r + 2) < 2 ^ r) :
    ∃ y : Cube (2 ^ r), ∀ (c : Cube r) (s' : ℕ) (C : Depth2ThrCircuit r s'),
      (∀ z : Cube r, C.eval z = y (andreevAddress r (fun i => xor (z i) (c i)))) →
      s₀ < s' := by
  classical
  let shiftTable (p : Cube r × (Cube r → Bool)) : Cube (2 ^ r) :=
    fun k => p.2 (fun i => xor ((andreevAddress r).symm k i) (p.1 i))
  let easy : Finset (Cube (2 ^ r)) :=
    ((Finset.univ : Finset (Cube r)) ×ˢ depth2ThrFunctions r s₀).image shiftTable
  have heasy_lt : easy.card < (Finset.univ : Finset (Cube (2 ^ r))).card := by
    have hle : easy.card ≤ 2 ^ ((2 * r + 1) + s₀ * (r + 1) * (r + 2)) := by
      calc easy.card
          ≤ ((Finset.univ : Finset (Cube r)) ×ˢ depth2ThrFunctions r s₀).card := Finset.card_image_le
        _ = 2 ^ r * (depth2ThrFunctions r s₀).card := by
            rw [Finset.card_product, Finset.card_univ]; simp
        _ ≤ 2 ^ r * 2 ^ ((r + 1) + s₀ * (r + 1) * (r + 2)) :=
            Nat.mul_le_mul_left _ (card_depth2Thr_le r s₀)
        _ = 2 ^ ((2 * r + 1) + s₀ * (r + 1) * (r + 2)) := by
            rw [← pow_add]; congr 1; omega
    have huniv : (Finset.univ : Finset (Cube (2 ^ r))).card = 2 ^ (2 ^ r) := by simp
    rw [huniv]
    exact lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by decide : 1 < 2) hbudget)
  obtain ⟨y, _, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card heasy_lt
  refine ⟨y, fun c s' C hC => ?_⟩
  by_contra hle
  have hs' : s' ≤ s₀ := not_lt.mp hle
  apply hy_not
  refine Finset.mem_image.mpr ⟨(c, C.eval), ?_, ?_⟩
  · refine Finset.mem_product.mpr ⟨Finset.mem_univ c, ?_⟩
    exact depth2ThrFunctions_mono hs' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨C, fun _ => rfl⟩⟩)
  · funext k
    simp only [shiftTable]
    rw [hC]
    congr 1
    have hxor : (fun i => xor (xor ((andreevAddress r).symm k i) (c i)) (c i)) =
        (andreevAddress r).symm k := by
      funext i; cases (andreevAddress r).symm k i <;> cases c i <;> rfl
    rw [hxor, Equiv.apply_symm_apply]

/-- Hardwire the `2^r` table bits `y` into a `Depth2ThrCircuit (2^r + r * b) s`. -/
def hardwireAndreevThr {r b s : ℕ} (y : Cube (2 ^ r))
    (C : Depth2ThrCircuit (2 ^ r + r * b) s) : Depth2ThrCircuit (r * b) s where
  bottom m :=
    { w := fun u => (C.bottom m).w (finSumFinEquiv (Sum.inr u))
      θ := (C.bottom m).θ -
        ∑ k : Fin (2 ^ r), if y k then (C.bottom m).w (finSumFinEquiv (Sum.inl k)) else 0 }
  top := C.top

theorem hardwireAndreevThr_wireCount_le {r b s : ℕ} (y : Cube (2 ^ r))
    (C : Depth2ThrCircuit (2 ^ r + r * b) s) :
    (hardwireAndreevThr y C).wireCount ≤ C.wireCount := by
  classical
  unfold Depth2ThrCircuit.wireCount RealLTF.fanIn RealLTF.support hardwireAndreevThr
  refine Finset.sum_le_sum fun m _ => ?_
  have hsub : ((Finset.univ.filter fun u : Fin (r * b) =>
      (C.bottom m).w (finSumFinEquiv (Sum.inr u)) ≠ 0).image (fun u => finSumFinEquiv (Sum.inr u))) ⊆
      Finset.univ.filter fun j : Fin (2 ^ r + r * b) => (C.bottom m).w j ≠ 0 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  calc (Finset.univ.filter fun u : Fin (r * b) =>
        (C.bottom m).w (finSumFinEquiv (Sum.inr u)) ≠ 0).card
      = ((Finset.univ.filter fun u : Fin (r * b) =>
          (C.bottom m).w (finSumFinEquiv (Sum.inr u)) ≠ 0).image
          (fun u => finSumFinEquiv (Sum.inr u))).card :=
        (Finset.card_image_of_injective _ (finSumFinEquiv.injective.comp Sum.inr_injective)).symm
    _ ≤ (Finset.univ.filter fun j : Fin (2 ^ r + r * b) => (C.bottom m).w j ≠ 0).card :=
        Finset.card_le_card hsub

theorem hardwireAndreevThr_eval {r b s : ℕ} (y : Cube (2 ^ r))
    (C : Depth2ThrCircuit (2 ^ r + r * b) s) (x : Cube (r * b)) :
    (hardwireAndreevThr y C).eval x =
      C.eval (andreevInput y (fun a t => x (finProdFinEquiv (a, t)))) := by
  classical
  unfold Depth2ThrCircuit.eval
  congr 1; funext m
  unfold RealLTF.eval hardwireAndreevThr linSum
  simp only
  have hsplit : (∑ i : Fin (2 ^ r + r * b),
      if andreevInput y (fun a t => x (finProdFinEquiv (a, t))) i then (C.bottom m).w i else 0) =
      (∑ k : Fin (2 ^ r), if y k then (C.bottom m).w (finSumFinEquiv (Sum.inl k)) else 0) +
      (∑ u : Fin (r * b), if x u then (C.bottom m).w (finSumFinEquiv (Sum.inr u)) else 0) := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [andreevInput]
    · refine Finset.sum_congr rfl fun u _ => ?_
      simp only [andreevInput, Equiv.symm_apply_apply, Sum.elim_inr]
      have heq : finProdFinEquiv ((finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2) = u := by
        simpa using finProdFinEquiv.apply_symm_apply u
      rw [heq]
  rw [hsplit]
  refine decide_eq_decide.mpr ?_
  constructor <;> intro h <;> linarith

/-- Under ANY block restriction `(j, ρ)`, the block-parity of block `a` on `embedBlock j ρ z`
equals `xor (z a) (c a)` for a shift bit `c a` independent of `z`. -/
private theorem blockParity_embedBlock {r b : ℕ} (j : Fin r → Fin b) (ρ : Cube (r * b))
    (z : Cube r) (a : Fin r) :
    blockParity (fun t : Fin b => embedBlock j ρ z (finProdFinEquiv (a, t))) =
      xor (z a) (decide ((∑ t ∈ Finset.univ.erase (j a), (ρ (finProdFinEquiv (a, t))).toNat) % 2 = 1)) := by
  unfold blockParity
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (j a))]
  have hhead : embedBlock j ρ z (finProdFinEquiv (a, j a)) = z a := by
    simp [embedBlock]
  have htail : ∑ t ∈ Finset.univ.erase (j a), (embedBlock j ρ z (finProdFinEquiv (a, t))).toNat =
      ∑ t ∈ Finset.univ.erase (j a), (ρ (finProdFinEquiv (a, t))).toNat := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have hne : t ≠ j a := (Finset.mem_erase.mp ht).1
    simp [embedBlock, hne]
  simp only [hhead, htail]
  set S := ∑ t ∈ Finset.univ.erase (j a), (ρ (finProdFinEquiv (a, t))).toNat
  cases z a <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_xor, Bool.true_xor,
    zero_add]
  by_cases hodd : S % 2 = 1
  · have h0 : (1 + S) % 2 ≠ 1 := by omega
    simp [hodd, h0]
  · have h1 : (1 + S) % 2 = 1 := by omega
    simp [hodd, h1]

/-- **Master Unconditional Single-Input `THR ∘ THR` Lower Bound on Andreev's Function:**
For ANY `r, b, s₀ : ℕ` (`1 ≤ r`, `1 ≤ b`) with `(2 * r + 1) + s₀ * (r + 1) * (r + 2) < 2 ^ r`,
EVERY unrestricted real-weight `Depth2ThrCircuit (2^r + r * b) s` computing `andreevFn r b`
simultaneously obeys:
1. **Super-linear gate floor (`Ω(N^{3/2} / log^{7/2} N)`):** `(s₀ + 1) · √b ≤ 2 r · s`,
2. **Near-quadratic wire floor (`Ω(N^2 / log^3 N)`):** `(s₀ + 1) · b ≤ W`,
3. **Gate–wire tradeoff (`s · W = Ω(N^4 / log^9 N)`):** `((s₀ + 1) · b)² ≤ 4 r² · s · W`. -/
theorem andreev_depth2Thr_gate_wire_master {r b s s₀ : ℕ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hbudget : (2 * r + 1) + s₀ * (r + 1) * (r + 2) < 2 ^ r)
    (C : Depth2ThrCircuit (2 ^ r + r * b) s)
    (hC : ∀ y x, C.eval (andreevInput y x) = andreevFn r b y x) :
    ((s₀ + 1 : ℕ) : ℝ) * Real.sqrt (b : ℝ) ≤ 2 * (r : ℝ) * (s : ℝ) ∧
    (s₀ + 1) * b ≤ C.wireCount ∧
    (((s₀ + 1 : ℕ) : ℝ) * (b : ℝ)) ^ 2 ≤ 4 * (r : ℝ) ^ 2 * (s : ℝ) * (C.wireCount : ℝ) := by
  obtain ⟨y, hy⟩ := exists_thr_hard_table r s₀ hbudget
  let Ch := hardwireAndreevThr y C
  have hW_le : Ch.wireCount ≤ C.wireCount := hardwireAndreevThr_wireCount_le y C
  obtain ⟨j, ρ, s', C', hgate, htrade, hwire, heval⟩ :=
    depth2Thr_blockRestriction_collapse_exists hr hb Ch
  let c : Cube r := fun a =>
    decide ((∑ t ∈ Finset.univ.erase (j a), (ρ (finProdFinEquiv (a, t))).toNat) % 2 = 1)
  have hC'_andreev : ∀ z : Cube r, C'.eval z = y (andreevAddress r (fun a => xor (z a) (c a))) := by
    intro z
    rw [heval z, hardwireAndreevThr_eval, hC]
    unfold andreevFn
    congr 2
    funext a
    exact blockParity_embedBlock j ρ z a
  have hs'_gt : s₀ < s' := hy c s' C' hC'_andreev
  have hs'_ge : ((s₀ + 1 : ℕ) : ℝ) ≤ (s' : ℝ) := Nat.cast_le.mpr hs'_gt
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hbpos
  have h1 : ((s₀ + 1 : ℕ) : ℝ) * Real.sqrt (b : ℝ) ≤ 2 * (r : ℝ) * (s : ℝ) :=
    (le_div_iff₀ hsqrt_pos).mp (hs'_ge.trans hgate)
  have h2R : ((s₀ + 1 : ℕ) : ℝ) * (b : ℝ) ≤ (C.wireCount : ℝ) := by
    have hCh := (le_div_iff₀ hbpos).mp (hs'_ge.trans hwire)
    exact hCh.trans (Nat.cast_le.mpr hW_le)
  have h2 : (s₀ + 1) * b ≤ C.wireCount := by exact_mod_cast h2R
  have h3 : (((s₀ + 1 : ℕ) : ℝ) * (b : ℝ)) ^ 2 ≤ 4 * (r : ℝ) ^ 2 * (s : ℝ) * (C.wireCount : ℝ) := by
    have htr := (le_div_iff₀ hbpos).mp (hs'_ge.trans htrade)
    have htr' : ((s₀ + 1 : ℕ) : ℝ) * (b : ℝ) ≤
        2 * (r : ℝ) * Real.sqrt ((s : ℝ) * (C.wireCount : ℝ)) := by
      refine htr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hW_le) (Nat.cast_nonneg s))
    calc (((s₀ + 1 : ℕ) : ℝ) * (b : ℝ)) ^ 2
        ≤ (2 * (r : ℝ) * Real.sqrt ((s : ℝ) * (C.wireCount : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith [show (0 : ℝ) ≤ ((s₀ + 1 : ℕ) : ℝ) * (b : ℝ) by positivity,
            show (0 : ℝ) ≤ 2 * (r : ℝ) * Real.sqrt ((s : ℝ) * (C.wireCount : ℝ)) by positivity]) htr'
      _ = 4 * (r : ℝ) ^ 2 * (s : ℝ) * (C.wireCount : ℝ) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  exact ⟨h1, h2, h3⟩

/-- Automatic budget lemma for all `r ≥ 12`:
`s₀ = 2^r / (2 * (r + 1) * (r + 2))` strictly satisfies the Sauer–Shelah budget. -/
theorem andreev_thr_budget_of_ge_12 {r : ℕ} (hr : 12 ≤ r) :
    (2 * r + 1) + (2 ^ r / (2 * (r + 1) * (r + 2))) * (r + 1) * (r + 2) < 2 ^ r := by
  have hhalf : (2 ^ r / (2 * (r + 1) * (r + 2))) * (r + 1) * (r + 2) ≤ 2 ^ r / 2 := by
    have hmul : 2 * ((2 ^ r / (2 * (r + 1) * (r + 2))) * (r + 1) * (r + 2)) =
        (2 ^ r / (2 * (r + 1) * (r + 2))) * (2 * (r + 1) * (r + 2)) := by ring
    have hle := Nat.div_mul_le_self (2 ^ r) (2 * (r + 1) * (r + 2))
    omega
  have hlin : ∀ k : ℕ, 12 ≤ k → 4 * k + 4 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ']; omega
  have h4 := hlin r hr
  omega

/-- **Unconditional Asymptotic-Scale `THR ∘ THR` Gate & Wire Lower Bounds (All `r ≥ 12`):**
At balanced `b = 2^r / r` (`N = 2^r + r * b = Θ(2^r)`), gives
`s = Ω(N^{3/2} / log^{7/2} N)` AND `W = Ω(N^2 / log^3 N)` AND `s · W = Ω(N^4 / log^9 N)`! -/
theorem andreev_depth2Thr_superlinear_all_ge_12 {r b s : ℕ} (hr : 12 ≤ r) (hb : 1 ≤ b)
    (C : Depth2ThrCircuit (2 ^ r + r * b) s)
    (hC : ∀ y x, C.eval (andreevInput y x) = andreevFn r b y x) :
    (((2 ^ r / (2 * (r + 1) * (r + 2)) + 1 : ℕ) : ℝ)) * Real.sqrt (b : ℝ) ≤
      2 * (r : ℝ) * (s : ℝ) ∧
    (2 ^ r / (2 * (r + 1) * (r + 2)) + 1) * b ≤ C.wireCount ∧
    (((2 ^ r / (2 * (r + 1) * (r + 2)) + 1 : ℕ) : ℝ) * (b : ℝ)) ^ 2 ≤
      4 * (r : ℝ) ^ 2 * (s : ℝ) * (C.wireCount : ℝ) :=
  andreev_depth2Thr_gate_wire_master (by omega) hb (andreev_thr_budget_of_ge_12 hr) C hC

/-- **Direct `RangeAvoidance.TC0Circuit` Depth-2 Super-Linear Gate & Wire Lower Bound:**
transfers immediately to the repo's layered-DAG `TC0Circuit (2^r + r * b) 2` model! -/
theorem andreev_tc0Circuit_depth2_superlinear {r b : ℕ} (hr : 12 ≤ r) (hb : 1 ≤ b)
    (C : TC0Circuit (2 ^ r + r * b) 2)
    (hC : ∀ y x, C.eval (andreevInput y x) = andreevFn r b y x) :
    (((2 ^ r / (2 * (r + 1) * (r + 2)) + 1 : ℕ) : ℝ)) * Real.sqrt (b : ℝ) ≤
      2 * (r : ℝ) * ((C.size - 1 : ℕ) : ℝ) ∧
    (2 ^ r / (2 * (r + 1) * (r + 2)) + 1) * b ≤ tc0Depth2Layer1Wires C := by
  obtain ⟨D, hW, heval⟩ := tc0Circuit_depth2_to_depth2Thr C
  have hD : ∀ y x, D.eval (andreevInput y x) = andreevFn r b y x := fun y x =>
    (heval _).trans (hC y x)
  have hm := andreev_depth2Thr_superlinear_all_ge_12 hr hb D hD
  exact ⟨hm.1, hm.2.1.trans hW⟩

/-! ### 4.3 Concrete Explicit Super-Linear Instantiations (Beating `10·N`, `N^{1.4}`, `400·N`, `N^{1.5}`, `N^{1.25}`) -/

/-- **Concrete `r = 32` (`N = 2^33`) Wire Breakthrough:**
EVERY `Depth2ThrCircuit (2^32 + 32 * 2^27) s` (and `TC0Circuit (2^32 + 32 * 2^27) 2`) computing
`andreevFn 32 (2^27)` has wire count strictly exceeding BOTH `10 * N` AND `N^{1.4}` (`N^7 < W^5`)! -/
theorem andreev_32_wires_beat_10N_and_N_pow_14 {s : ℕ}
    (C : Depth2ThrCircuit (2 ^ 32 + 32 * 2 ^ 27) s)
    (hC : ∀ y x, C.eval (andreevInput y x) = andreevFn 32 (2 ^ 27) y x) :
    10 * (2 ^ 32 + 32 * 2 ^ 27) < C.wireCount ∧
    (2 ^ 32 + 32 * 2 ^ 27) ^ 7 < C.wireCount ^ 5 := by
  have hW := (andreev_depth2Thr_superlinear_all_ge_12 (r := 32) (b := 2 ^ 27)
    (by decide) (by decide) C hC).2.1
  have h1 : 10 * (2 ^ 32 + 32 * 2 ^ 27) < (2 ^ 32 / (2 * (32 + 1) * (32 + 2)) + 1) * 2 ^ 27 := by
    decide
  have h2 : (2 ^ 32 + 32 * 2 ^ 27) ^ 7 <
      ((2 ^ 32 / (2 * (32 + 1) * (32 + 2)) + 1) * 2 ^ 27) ^ 5 := by
    decide
  exact ⟨lt_of_lt_of_le h1 hW, lt_of_lt_of_le h2 (Nat.pow_le_pow_left hW 5)⟩

/-- **Concrete `r = 64` (`N = 2^65`) Super-Linear Gate (`> 200·N`) & Super-`N^{1.5}` Wire Breakthrough:**
EVERY unrestricted `Depth2ThrCircuit (2^64 + 64 * 2^58) s` computing `andreevFn 64 (2^58)` has:
* **strictly more than `200 * N` Layer-1 gates**, AND
* **wire count `W` satisfying `N^3 < W^2` (`N^{1.5} < W`)**! -/
theorem andreev_64_gates_beat_200N_and_wires_beat_N_pow_15 {s : ℕ}
    (C : Depth2ThrCircuit (2 ^ 64 + 64 * 2 ^ 58) s)
    (hC : ∀ y x, C.eval (andreevInput y x) = andreevFn 64 (2 ^ 58) y x) :
    200 * (2 ^ 64 + 64 * 2 ^ 58) < s ∧
    (2 ^ 64 + 64 * 2 ^ 58) ^ 3 < C.wireCount ^ 2 := by
  have hm := andreev_depth2Thr_superlinear_all_ge_12 (r := 64) (b := 2 ^ 58)
    (by decide) (by decide) C hC
  have hsqrt : Real.sqrt ((2 ^ 58 : ℕ) : ℝ) = ((2 ^ 29 : ℕ) : ℝ) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    norm_num
  have hgR := hm.1
  rw [hsqrt] at hgR
  have hgN : (2 ^ 64 / (2 * (64 + 1) * (64 + 2)) + 1) * 2 ^ 29 ≤ 2 * 64 * s := by
    exact_mod_cast hgR
  have hg_num : 2 * 64 * (200 * (2 ^ 64 + 64 * 2 ^ 58)) <
      (2 ^ 64 / (2 * (64 + 1) * (64 + 2)) + 1) * 2 ^ 29 := by
    decide
  have hs_gt : 200 * (2 ^ 64 + 64 * 2 ^ 58) < s := by omega
  have hW_num : (2 ^ 64 + 64 * 2 ^ 58) ^ 3 <
      ((2 ^ 64 / (2 * (64 + 1) * (64 + 2)) + 1) * 2 ^ 58) ^ 2 := by
    decide
  exact ⟨hs_gt, lt_of_lt_of_le hW_num (Nat.pow_le_pow_left hm.2.1 2)⟩

/-- Direct `RangeAvoidance.TC0Circuit` version at `r = 64` (`N = 2^65`): `200 * N < C.size`. -/
theorem andreev_64_tc0Circuit_depth2_beats_200N
    (C : TC0Circuit (2 ^ 64 + 64 * 2 ^ 58) 2)
    (hC : ∀ y x, C.eval (andreevInput y x) = andreevFn 64 (2 ^ 58) y x) :
    200 * (2 ^ 64 + 64 * 2 ^ 58) < C.size ∧
    (2 ^ 64 + 64 * 2 ^ 58) ^ 3 < (tc0Depth2Layer1Wires C) ^ 2 := by
  obtain ⟨D, hW, heval⟩ := tc0Circuit_depth2_to_depth2Thr C
  have hb := andreev_64_gates_beat_200N_and_wires_beat_N_pow_15 D (fun y x => (heval _).trans (hC y x))
  exact ⟨by omega, lt_of_lt_of_le hb.2 (Nat.pow_le_pow_left hW 2)⟩

/-- **Concrete `r = 128` (`N = 2^129`, Matching `AndreevShrinkageFloor`) Super-Linear Gate (`N^{1.25} < s`)
& Super-`N^{1.75}` Wire Breakthrough:**
EVERY `Depth2ThrCircuit (2^128 + 128 * 2^121) s` computing `andreevFn 128 (2^121)` obeys
`N^5 < s^4` (`N^{1.25} < s`) AND `N^7 < W^4` (`N^{1.75} < W`)! -/
theorem andreev_128_gates_beat_N_pow_125_and_wires_beat_N_pow_175 {s : ℕ}
    (C : Depth2ThrCircuit (2 ^ 128 + 128 * 2 ^ 121) s)
    (hC : ∀ y x, C.eval (andreevInput y x) = andreevFn 128 (2 ^ 121) y x) :
    (2 ^ 128 + 128 * 2 ^ 121) ^ 5 < s ^ 4 ∧
    (2 ^ 128 + 128 * 2 ^ 121) ^ 7 < C.wireCount ^ 4 := by
  have hm := andreev_depth2Thr_superlinear_all_ge_12 (r := 128) (b := 2 ^ 121)
    (by decide) (by decide) C hC
  set A : ℕ := 2 ^ 128 / (2 * (128 + 1) * (128 + 2)) + 1
  have hA : 2 ^ 112 ≤ A := by
    dsimp [A]
    have hdiv : 2 ^ 112 * (2 * (128 + 1) * (128 + 2)) ≤ 2 ^ 128 := by
      have : 2 * (128 + 1) * (128 + 2) ≤ 2 ^ 16 := by decide
      calc 2 ^ 112 * (2 * (128 + 1) * (128 + 2))
          ≤ 2 ^ 112 * 2 ^ 16 := Nat.mul_le_mul_left _ this
        _ = 2 ^ 128 := by rw [← pow_add]
    have hle : 2 ^ 112 ≤ 2 ^ 128 / (2 * (128 + 1) * (128 + 2)) :=
      (Nat.le_div_iff_mul_le (by decide)).mpr hdiv
    omega
  have hN : 2 ^ 128 + 128 * 2 ^ 121 = 2 ^ 129 := by
    have : 128 * 2 ^ 121 = 2 ^ 128 := by
      calc 128 * 2 ^ 121 = 2 ^ 7 * 2 ^ 121 := by norm_num
        _ = 2 ^ 128 := by rw [← pow_add]
    rw [this, pow_succ']; ring
  -- Part 1: `(2^129)^5 = 2^645 < s^4` via `(2^112)^2 * 2^121 ≤ (2^8 * s)^2` ⇒ `2^690 ≤ 2^32 * s^4`.
  have h1 : ((A : ℝ) * Real.sqrt ((2 ^ 121 : ℕ) : ℝ)) ^ 2 ≤ (2 * (128 : ℝ) * (s : ℝ)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hm.1
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
  have hsqR : ((A ^ 2 * 2 ^ 121 : ℕ) : ℝ) ≤ (((256 * s) ^ 2 : ℕ) : ℝ) := by
    have hL : ((A ^ 2 * 2 ^ 121 : ℕ) : ℝ) = (A : ℝ) ^ 2 * ((2 ^ 121 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow]
    have hR : (((256 * s) ^ 2 : ℕ) : ℝ) = (2 * (128 : ℝ) * (s : ℝ)) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_mul]; push_cast; ring
    rw [hL, hR]; exact h1
  have hsqN : A ^ 2 * 2 ^ 121 ≤ (256 * s) ^ 2 := by exact_mod_cast hsqR
  have hpow_g : 2 ^ 345 ≤ (2 ^ 8 * s) ^ 2 := by
    calc 2 ^ 345 = (2 ^ 112) ^ 2 * 2 ^ 121 := by rw [← pow_mul, ← pow_add]
      _ ≤ A ^ 2 * 2 ^ 121 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA 2)
      _ ≤ (256 * s) ^ 2 := hsqN
      _ = (2 ^ 8 * s) ^ 2 := by norm_num
  have h4N : 2 ^ 690 ≤ 2 ^ 32 * s ^ 4 := by
    calc 2 ^ 690 = (2 ^ 345) ^ 2 := by rw [← pow_mul]
      _ ≤ ((2 ^ 8 * s) ^ 2) ^ 2 := Nat.pow_le_pow_left hpow_g 2
      _ = 2 ^ 32 * s ^ 4 := by ring
  have hs_pow : (2 ^ 128 + 128 * 2 ^ 121) ^ 5 < s ^ 4 := by
    rw [hN, ← pow_mul]
    have hlt : 2 ^ 32 * 2 ^ (129 * 5) < 2 ^ 32 * s ^ 4 := by
      have hcmp : 2 ^ 32 * 2 ^ (129 * 5) < 2 ^ 690 := by
        rw [← pow_add]
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
      exact lt_of_lt_of_le hcmp h4N
    exact Nat.lt_of_mul_lt_mul_left hlt
  -- Part 2: `(2^129)^7 = 2^903 < 2^932 = (2^233)^4 ≤ W^4`.
  have hW_pow : (2 ^ 128 + 128 * 2 ^ 121) ^ 7 < C.wireCount ^ 4 := by
    have hW_ge : 2 ^ 233 ≤ C.wireCount := by
      calc 2 ^ 233 = 2 ^ 112 * 2 ^ 121 := by rw [← pow_add]
        _ ≤ A * 2 ^ 121 := Nat.mul_le_mul_right _ hA
        _ ≤ C.wireCount := hm.2.1
    calc (2 ^ 128 + 128 * 2 ^ 121) ^ 7
        = (2 ^ 129) ^ 7 := congrArg (· ^ 7) hN
      _ = 2 ^ (129 * 7) := by rw [← pow_mul]
      _ < 2 ^ (233 * 4) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
      _ = (2 ^ 233) ^ 4 := by rw [pow_mul]
      _ ≤ C.wireCount ^ 4 := Nat.pow_le_pow_left hW_ge 4
  exact ⟨hs_pow, hW_pow⟩

/-! ### 4.4 Pullback to Single-Input Multi-Point `secp256k1AndreevLookup` & Natural Proofs Contrast -/

/-- Pull back a `RealLTF (2^r + (r * b) * 257)` along the `{0, G}` compressed `secp256k1`
encoding of `AndreevShrinkageFloor.secp256k1AndreevLookup` into an exact `RealLTF (2^r + r * b)`. -/
noncomputable def secpAndreevPullbackLTF {r b : ℕ} (g : RealLTF (2 ^ r + (r * b) * 257)) :
    RealLTF (2 ^ r + r * b) where
  w j :=
    (finSumFinEquiv.symm j).elim
      (fun k => g.w (finSumFinEquiv (Sum.inl k)))
      (fun u => ∑ t : Fin 257,
        if encodeCompressedSecp 1 t then
          g.w (finSumFinEquiv (Sum.inr (finProdFinEquiv (u, t))))
        else 0)
  θ := g.θ

private theorem secpAndreevPullbackLTF_eval {r b : ℕ} (g : RealLTF (2 ^ r + (r * b) * 257))
    (y : Cube (2 ^ r)) (x : Fin r → Cube b) :
    (secpAndreevPullbackLTF g).eval (andreevInput y x) =
      g.eval (secp256k1AndreevInput y (fun i t => bitToSecp (x i t))) := by
  classical
  unfold RealLTF.eval
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (g.θ ≤ ·) ?_))
  unfold linSum secpAndreevPullbackLTF
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  conv_rhs => rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [andreevInput, secp256k1AndreevInput]
  · let eSlot : (Fin (r * b) × Fin 257) ≃ Fin ((r * b) * 257) := finProdFinEquiv
    rw [← eSlot.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [andreevInput, secp256k1AndreevInput, Equiv.symm_apply_apply, Sum.elim_inr]
    have heSlot : ∀ t : Fin 257, (eSlot (u, t)).val = u.val * 257 + t.val := fun t => by
      simp [eSlot, finProdFinEquiv]; ring
    have hbit_eval : ∀ t : Fin 257,
        encodeCompressedSecpTuple
            (fun k : Fin (r * b) => bitToSecp (x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))
            (eSlot (u, t)) =
          if x (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 then encodeCompressedSecp 1 t else false := by
      intro t
      unfold encodeCompressedSecpTuple
      have hdiv : (eSlot (u, t)).val / 257 = u.val := by rw [heSlot]; have := t.isLt; omega
      have hmod : (eSlot (u, t)).val % 257 = t.val := by rw [heSlot]; have := t.isLt; omega
      have hfin : (⟨(eSlot (u, t)).val / 257, by rw [hdiv]; exact u.isLt⟩ : Fin (r * b)) = u :=
        Fin.ext hdiv
      have hrem : (⟨(eSlot (u, t)).val % 257, Nat.mod_lt _ (by decide)⟩ : Fin 257) = t :=
        Fin.ext hmod
      rw [hfin, hrem]
      change encodeCompressedSecpPoint
          (bitToSecp (x (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2)) t = _
      cases x (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
      · simp [bitToSecp, encodeCompressedSecpPoint]
      · simp [bitToSecp, encodeCompressedSecpPoint, Secp256k1.gen_ne_zero, secpDlog_gen]
    cases hx : x (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      have hb := hbit_eval t
      rw [hx] at hb
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      change (if encodeCompressedSecpTuple
          (fun k => bitToSecp (x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))
          (eSlot (u, t)) = true then _ else 0) = 0
      rw [hb]; simp
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hb := hbit_eval t
      rw [hx] at hb
      simp only [↓reduceIte] at hb
      change (if encodeCompressedSecp 1 t = true then _ else 0) =
        (if encodeCompressedSecpTuple
          (fun k => bitToSecp (x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))
          (eSlot (u, t)) = true then _ else 0)
      rw [hb]

/-- **Single-Input Multi-Point `secp256k1` Depth-2 `TC⁰` Super-Linear Lower Bound:**
EVERY `TC0Circuit (2^r + (r * b) * 257) 2` computing `secp256k1AndreevLookup r b` (`12 ≤ r`,
`1 ≤ b < Secp256k1.n`) inherits the exact `Ω(N^{3/2} / log^{7/2} N)` gate lower bound
(in particular `> 200 * 2^65` gates at `r = 64, b = 2^58`)! -/
theorem secp256k1_andreev_tc0Circuit_depth2_superlinear {r b : ℕ} (hr : 12 ≤ r) (hb : 1 ≤ b)
    (hbn : b < Secp256k1.n) (C : TC0Circuit (2 ^ r + (r * b) * 257) 2)
    (hC : ∀ y P, C.eval (secp256k1AndreevInput y P) = secp256k1AndreevLookup r b y P) :
    (((2 ^ r / (2 * (r + 1) * (r + 2)) + 1 : ℕ) : ℝ)) * Real.sqrt (b : ℝ) ≤
      2 * (r : ℝ) * ((C.size - 1 : ℕ) : ℝ) := by
  obtain ⟨D, _, heval⟩ := tc0Circuit_depth2_to_depth2Thr C
  let D' : Depth2ThrCircuit (2 ^ r + r * b) (C.size - 1) :=
    { bottom := fun m => secpAndreevPullbackLTF (D.bottom m)
      top := D.top }
  have hD' : ∀ y x, D'.eval (andreevInput y x) = andreevFn r b y x := by
    intro y x
    have hbot : (fun m => (D'.bottom m).eval (andreevInput y x)) =
        fun m => (D.bottom m).eval (secp256k1AndreevInput y (fun i t => bitToSecp (x i t))) := by
      funext m; exact secpAndreevPullbackLTF_eval (D.bottom m) y x
    change D.top.eval (fun m => (D'.bottom m).eval (andreevInput y x)) = _
    rw [hbot]
    change D.eval _ = _
    rw [heval, hC]
    exact secp256k1AndreevLookup_bitToSecp hbn y x
  exact (andreev_depth2Thr_superlinear_all_ge_12 hr hb D' hD').1

/-- **Barrier & Model Contrast Theorem:**
Packages side-by-side:
1. Two-player split-key exponential depth-2 `TC⁰` lower bound (`> 2^119` gates on `secp256k1`
   from `TC0FunnelFloor` / `ForsterSignRankFloor`),
2. Single-input super-linear depth-2 `TC⁰` gate lower bound (`> 200 * 2^65` gates on `TC0Circuit`
   escaping the linear barrier because depth-2 `TC⁰` is NOT known to contain PRFs), and
3. Razborov–Rudich Natural Proofs barrier (`NaturalProofs.razborov_rudich_natural_proofs_barrier`),
   which blocks natural proofs once depth reaches depth-4 Naor–Reingold PRFs in `TC⁰`. -/
theorem depth2_tc0_single_vs_split_and_natural_proofs :
    (∀ (s : ℕ) (C : ForsterSignRankFloor.MajOfLTF s CommunicationFloor.ShortKeys
        CommunicationFloor.ShortKeys),
      (∀ P Q, C.eval P Q = ForsterSignRankFloor.secpSplitInnerProd P Q) → 2 ^ 119 < s) ∧
    (∀ C : TC0Circuit (2 ^ 64 + 64 * 2 ^ 58) 2,
      (∀ y x, C.eval (andreevInput y x) = andreevFn 64 (2 ^ 58) y x) →
      200 * (2 ^ 64 + 64 * 2 ^ 58) < C.size) ∧
    (∀ (m K pNum pDen t s : ℕ) (P : TruthTable m → Prop),
      IsNaturalProperty P pNum pDen t s →
      ∀ (F : Fin K → TruthTable m), (∀ k : Fin K, ComputableInSize s (F k)) →
        ∃ D : BoolCircuit (2 ^ m) 1, D.size ≤ t ∧ BreaksPRF D F pNum pDen) := by
  refine ⟨fun s C hC => (singleClock_vs_secp256k1_depth2_TC0_separation.2.2.2.1 s C hC).1,
    fun C hC => (andreev_64_tc0Circuit_depth2_beats_200N C hC).1,
    fun m K pNum pDen t s P hNat F hF => by
      obtain ⟨D, hsz, _, _, hbr⟩ := razborov_rudich_natural_proofs_barrier P hNat F hF
      exact ⟨D, hsz, hbr⟩⟩

/-! ## Section 5: Pillar 3A — Concrete Single-Key 256-Bit `secp256k1` Breakthroughs Past the 3–4 Gate Cage -/

/-! ### 5.1 `XOR_s ∘ LTF` & `XNOR_s ∘ LTF` Exact Degree-`s` PTF Collapse (`9 ≤ s` on `isValidSecpXBool`, `3 ≤ s` on `lsb(k)`) -/

/-- Parity (`XOR_s ∘ LTF`) of `s` arbitrary real-weight linear threshold gates. -/
noncomputable def xorOfLTF {n s : ℕ} (g : Fin s → RealLTF n) (x : Cube n) : Bool :=
  decide ((∑ m : Fin s, ((g m).eval x).toNat) % 2 = 1)

/-- Negated parity (`XNOR_s ∘ LTF`) of `s` arbitrary real-weight linear threshold gates. -/
noncomputable def xnorOfLTF {n s : ℕ} (g : Fin s → RealLTF n) (x : Cube n) : Bool :=
  !(xorOfLTF g x)

/-- Strictly non-vanishing affine real polynomial representing any `RealLTF n` on the finite cube
`Cube n`: positive where `g.eval x = true` and strictly negative where `g.eval x = false`. -/
private theorem realLTF_strict_affine_poly {n : ℕ} (g : RealLTF n) :
    ∃ L : MvPolynomial (Fin n) ℝ, L.totalDegree ≤ 1 ∧
      ∀ x : Cube n,
        (g.eval x = true → 0 < MvPolynomial.eval (boolToReal x) L) ∧
        (g.eval x = false → MvPolynomial.eval (boolToReal x) L < 0) := by
  classical
  let negSet : Finset (Cube n) := Finset.univ.filter fun x : Cube n => linSum g.w x < g.θ
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ x : Cube n, linSum g.w x < g.θ → linSum g.w x - g.θ + ε < 0 := by
    by_cases hne : negSet.Nonempty
    · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
        Finset.exists_min_image negSet (fun x => g.θ - linSum g.w x) hne
      have hx₀_lt : linSum g.w x₀ < g.θ := (Finset.mem_filter.mp hx₀_mem).2
      refine ⟨(g.θ - linSum g.w x₀) / 2, by linarith, fun x hx => ?_⟩
      have hmin := hx₀_min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
      exfalso
      exact hne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  rcases hex_eps with ⟨ε, hε_pos, hε_neg⟩
  let L : MvPolynomial (Fin n) ℝ :=
    (∑ i : Fin n, MvPolynomial.C (g.w i) * MvPolynomial.X i) + MvPolynomial.C (ε - g.θ)
  have hdeg : L.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
    refine mvPoly_totalDegree_sum_le _ _ 1 fun i _ => ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  have heval : ∀ x : Cube n, MvPolynomial.eval (boolToReal x) L = linSum g.w x - g.θ + ε := by
    intro x
    unfold L linSum
    rw [map_add, map_sum, MvPolynomial.eval_C]
    have hsum : (∑ i : Fin n, MvPolynomial.eval (boolToReal x) (MvPolynomial.C (g.w i) * MvPolynomial.X i)) =
        ∑ i : Fin n, if x i then g.w i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      cases hx : x i <;> simp [boolToReal, bit, hx]
    rw [hsum]; ring
  refine ⟨L, hdeg, fun x => ⟨fun ht => ?_, fun hf => ?_⟩⟩
  · rw [heval]
    have hge : g.θ ≤ linSum g.w x := of_decide_eq_true ht
    linarith
  · rw [heval]
    have hlt : linSum g.w x < g.θ := lt_of_not_ge (of_decide_eq_false hf)
    exact hε_neg x hlt

/-- **Exact Degree-`s` Real-PTF Collapse of `XOR_s ∘ LTF` & `XNOR_s ∘ LTF`:**
Every `XOR_s ∘ LTF` (and `XNOR_s ∘ LTF`) with arbitrary unbounded real weights is computed
EXACTLY by a real polynomial threshold function of `totalDegree ≤ s`. -/
theorem xorOfLTF_exists_realPTF {n s : ℕ} (g : Fin s → RealLTF n) :
    (∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ s ∧
      ∀ x : Cube n, decide (0 ≤ MvPolynomial.eval (boolToReal x) P) = xorOfLTF g x) ∧
    (∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ s ∧
      ∀ x : Cube n, decide (0 ≤ MvPolynomial.eval (boolToReal x) Q) = xnorOfLTF g x) := by
  classical
  choose L hLdeg hLsign using fun m : Fin s => realLTF_strict_affine_poly (g m)
  let Q : MvPolynomial (Fin n) ℝ := ∏ m : Fin s, (-L m)
  have hQdeg : Q.totalDegree ≤ s := by
    calc Q.totalDegree
        ≤ ∑ m : Fin s, (-L m).totalDegree := mvPoly_totalDegree_prod_le _ _
      _ ≤ ∑ _m : Fin s, 1 := Finset.sum_le_sum fun m _ => by
            rw [MvPolynomial.totalDegree_neg]; exact hLdeg m
      _ = s := by simp
  have hQsign : ∀ (S : Finset (Fin s)) (x : Cube n),
      ((∑ m ∈ S, ((g m).eval x).toNat) % 2 = 0 →
        0 < ∏ m ∈ S, -(MvPolynomial.eval (boolToReal x) (L m))) ∧
      ((∑ m ∈ S, ((g m).eval x).toNat) % 2 = 1 →
        ∏ m ∈ S, -(MvPolynomial.eval (boolToReal x) (L m)) < 0) := by
    intro S x
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S' ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        cases hga : (g a).eval x
        · have hneg : 0 < -(MvPolynomial.eval (boolToReal x) (L a)) :=
            neg_pos.mpr ((hLsign a x).2 hga)
          simp only [Bool.toNat_false, zero_add]
          exact ⟨fun h0 => mul_pos hneg (ih.1 h0), fun h1 => mul_neg_of_pos_of_neg hneg (ih.2 h1)⟩
        · have hpos : -(MvPolynomial.eval (boolToReal x) (L a)) < 0 :=
            neg_lt_zero.mpr ((hLsign a x).1 hga)
          simp only [Bool.toNat_true]
          constructor
          · intro h0
            have h1 : (∑ m ∈ S', ((g m).eval x).toNat) % 2 = 1 := by omega
            exact mul_pos_of_neg_of_neg hpos (ih.2 h1)
          · intro h1
            have h0 : (∑ m ∈ S', ((g m).eval x).toNat) % 2 = 0 := by omega
            exact mul_neg_of_neg_of_pos hpos (ih.1 h0)
  have hQeval : ∀ x : Cube n, decide (0 ≤ MvPolynomial.eval (boolToReal x) Q) = xnorOfLTF g x := by
    intro x
    have hmap : MvPolynomial.eval (boolToReal x) Q =
        ∏ m : Fin s, -(MvPolynomial.eval (boolToReal x) (L m)) := by
      unfold Q; rw [map_prod]; refine Finset.prod_congr rfl fun m _ => map_neg _ _
    rw [hmap]
    unfold xnorOfLTF xorOfLTF
    rcases Nat.mod_two_eq_zero_or_one (∑ m : Fin s, ((g m).eval x).toNat) with h0 | h1
    · have hp := (hQsign Finset.univ x).1 h0
      simp [h0, hp.le]
    · have hn := (hQsign Finset.univ x).2 h1
      simp [h1, not_le.mpr hn]
  have hPeval : ∀ x : Cube n, decide (0 ≤ MvPolynomial.eval (boolToReal x) (-Q)) = xorOfLTF g x := by
    intro x
    have hmap : MvPolynomial.eval (boolToReal x) (-Q) =
        -(∏ m : Fin s, -(MvPolynomial.eval (boolToReal x) (L m))) := by
      rw [map_neg]; unfold Q; rw [map_prod]
      congr 1; refine Finset.prod_congr rfl fun m _ => map_neg _ _
    rw [hmap]
    unfold xorOfLTF
    rcases Nat.mod_two_eq_zero_or_one (∑ m : Fin s, ((g m).eval x).toNat) with h0 | h1
    · have hp := (hQsign Finset.univ x).1 h0
      have hneg : -(∏ m : Fin s, -(MvPolynomial.eval (boolToReal x) (L m))) < 0 := neg_lt_zero.mpr hp
      simp [h0, not_le.mpr hneg]
    · have hn := (hQsign Finset.univ x).2 h1
      have hpos : 0 < -(∏ m : Fin s, -(MvPolynomial.eval (boolToReal x) (L m))) := neg_pos.mpr hn
      simp [h1, hpos.le]
  exact ⟨⟨-Q, by rw [MvPolynomial.totalDegree_neg]; exact hQdeg, hPeval⟩, ⟨Q, hQdeg, hQeval⟩⟩

/-- **Single-Key Bitcoin `secp256k1` `XOR_s ∘ LTF` Breakthrough (`9 ≤ s`, Zero Weight Restrictions!):**
EVERY unrestricted real-weight `XOR_s ∘ LTF` computing `isValidSecpXBool` (even only on in-field
`x < Secp256k1.p`) requires at least **`9`** Layer-1 halfspaces — shattering the old `3–4` gate
cage with ZERO weight bounds! -/
theorem secp256k1_isValidSecpX_xorOfLTF_ge_9 {s : ℕ} (g : Fin s → RealLTF 256)
    (hcomp : ∀ x < Secp256k1.p, xorOfLTF g (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) :
    9 ≤ s := by
  by_contra! hlt
  obtain ⟨⟨P, hPdeg, hPeval⟩, _⟩ := xorOfLTF_exists_realPTF g
  exact secp256k1_isValidSecpX_not_in_deg8_realPTF_inField P (hPdeg.trans (by omega)) 0
    fun x hx => (hPeval (encodeNat 256 x)).trans (hcomp x hx)

/-- Dual `XNOR_s ∘ LTF` breakthrough on single-key `isValidSecpXBool`: **`9 ≤ s`**. -/
theorem secp256k1_isValidSecpX_xnorOfLTF_ge_9 {s : ℕ} (g : Fin s → RealLTF 256)
    (hcomp : ∀ x < Secp256k1.p, xnorOfLTF g (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) :
    9 ≤ s := by
  by_contra! hlt
  obtain ⟨_, ⟨Q, hQdeg, hQeval⟩⟩ := xorOfLTF_exists_realPTF g
  exact secp256k1_isValidSecpX_not_in_deg8_realPTF_inField Q (hQdeg.trans (by omega)) 0
    fun x hx => (hQeval (encodeNat 256 x)).trans (hcomp x hx)

/-- Exact integer-polynomial collapse for integer-weight `XOR_s ∘ evalLTF` using the odd shift
`2 * (∑ w_i X_i - θ) + 1`, wired directly into `PTFFloor.secp256k1_lsb_not_in_deg2_PTF`. -/
theorem secp256k1_lsb_xorOfLTF_ge_3 {s : ℕ} (w : Fin s → Fin 257 → ℤ) (θ : Fin s → ℤ)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      xorOfLTF (fun m => RealLTF.ofInt (w m) (θ m)) (encodeCompressedSecp k) =
        decide (k % 2 = 1)) :
    3 ≤ s := by
  by_contra! hlt
  let L : Fin s → MvPolynomial (Fin 257) ℤ := fun m =>
    MvPolynomial.C (2 : ℤ) *
      ((∑ i : Fin 257, MvPolynomial.C (w m i) * MvPolynomial.X i) - MvPolynomial.C (θ m)) +
      MvPolynomial.C (1 : ℤ)
  have hLdeg : ∀ m : Fin s, (L m).totalDegree ≤ 1 := fun m => by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
    refine mvPoly_totalDegree_sum_le _ _ 1 fun i _ =>
      (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  have hLsign : ∀ (m : Fin s) (x : Cube 257),
      (evalLTF (w m) (θ m) x = true → 0 < (L m).eval (fun i => boolToInt (x i))) ∧
      (evalLTF (w m) (θ m) x = false → (L m).eval (fun i => boolToInt (x i)) < 0) := by
    intro m x
    have hev : (L m).eval (fun i => boolToInt (x i)) =
        2 * ((∑ i : Fin 257, if x i then w m i else 0) - θ m) + 1 := by
      unfold L
      rw [map_add, map_mul, map_sub, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
      congr 2; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      cases x i <;> simp [boolToInt]
    rw [hev]; unfold evalLTF
    constructor <;> intro h
    · have := of_decide_eq_true h; omega
    · have := of_decide_eq_false h; omega
  let P : MvPolynomial (Fin 257) ℤ := -(∏ m : Fin s, (-L m))
  have hPdeg : P.totalDegree ≤ 2 := by
    rw [MvPolynomial.totalDegree_neg]
    calc (∏ m : Fin s, (-L m)).totalDegree
        ≤ ∑ m : Fin s, (-L m).totalDegree := mvPoly_totalDegree_prod_le _ _
      _ ≤ ∑ _m : Fin s, 1 := Finset.sum_le_sum fun m _ => by
            rw [MvPolynomial.totalDegree_neg]; exact hLdeg m
      _ = s := by simp
      _ ≤ 2 := by omega
  have hsign : ∀ (S : Finset (Fin s)) (x : Cube 257),
      ((∑ m ∈ S, (evalLTF (w m) (θ m) x).toNat) % 2 = 0 →
        0 < ∏ m ∈ S, -((L m).eval (fun i => boolToInt (x i)))) ∧
      ((∑ m ∈ S, (evalLTF (w m) (θ m) x).toNat) % 2 = 1 →
        ∏ m ∈ S, -((L m).eval (fun i => boolToInt (x i))) < 0) := by
    intro S x
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S' ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        cases hga : evalLTF (w a) (θ a) x
        · have hp : 0 < -((L a).eval (fun i => boolToInt (x i))) := neg_pos.mpr ((hLsign a x).2 hga)
          simp only [Bool.toNat_false, zero_add]
          exact ⟨fun h0 => mul_pos hp (ih.1 h0), fun h1 => mul_neg_of_pos_of_neg hp (ih.2 h1)⟩
        · have hn : -((L a).eval (fun i => boolToInt (x i))) < 0 := neg_lt_zero.mpr ((hLsign a x).1 hga)
          simp only [Bool.toNat_true]
          constructor
          · intro h0; exact mul_pos_of_neg_of_neg hn (ih.2 (by omega))
          · intro h1; exact mul_neg_of_neg_of_pos hn (ih.1 (by omega))
  refine secp256k1_lsb_not_in_deg2_PTF P hPdeg 0 fun k hk => ?_
  rw [← hcomp k hk]
  unfold evalPTF xorOfLTF
  have hmap : P.eval (fun i => boolToInt (encodeCompressedSecp k i)) =
      -(∏ m : Fin s, -((L m).eval (fun i => boolToInt (encodeCompressedSecp k i)))) := by
    unfold P; rw [map_neg, map_prod]
    congr 1; refine Finset.prod_congr rfl fun m _ => map_neg _ _
  have hsum_eq : (∑ m : Fin s, ((RealLTF.ofInt (w m) (θ m)).eval (encodeCompressedSecp k)).toNat) =
      ∑ m : Fin s, (evalLTF (w m) (θ m) (encodeCompressedSecp k)).toNat :=
    Finset.sum_congr rfl fun m _ => by rw [RealLTF.ofInt_eval]
  rw [hmap, hsum_eq]
  rcases Nat.mod_two_eq_zero_or_one (∑ m : Fin s, (evalLTF (w m) (θ m) (encodeCompressedSecp k)).toNat) with h0 | h1
  · have hp := (hsign Finset.univ (encodeCompressedSecp k)).1 h0
    have hnot : ¬ (0 : ℤ) ≤ -(∏ m : Fin s, -((L m).eval fun i => boolToInt (encodeCompressedSecp k i))) := by omega
    rw [decide_eq_false hnot]; simp [h0]
  · have hn := (hsign Finset.univ (encodeCompressedSecp k)).2 h1
    have hpos : (0 : ℤ) ≤ -(∏ m : Fin s, -((L m).eval fun i => boolToInt (encodeCompressedSecp k i))) := by omega
    rw [decide_eq_true hpos]; simp [h1]

/-! ### 5.2 `AND_s ∘ LTF` & `OR_s ∘ LTF` Convex-Midpoint Clique Obstruction (`64 ≤ s` on `isValidSecpXBool`!) -/

/-- Intersection of `s` arbitrary real-weight halfspaces (`AND_s ∘ LTF`). -/
noncomputable def andOfLTF {n s : ℕ} (g : Fin s → RealLTF n) (x : Cube n) : Bool :=
  decide (∀ m : Fin s, (g m).eval x = true)

/-- Union of `s` arbitrary real-weight halfspaces (`OR_s ∘ LTF`). -/
noncomputable def orOfLTF {n s : ℕ} (g : Fin s → RealLTF n) (x : Cube n) : Bool :=
  decide (∃ m : Fin s, (g m).eval x = true)

/-- **Convex-Midpoint Clique Obstruction for `AND_s ∘ LTF`:**
If `m` FALSE points `z 0, ..., z (m-1)` have the property that for every pair `i < j`, there exist
two TRUE points `u, v` with the exact same coordinatewise `{0, 1}` midpoint (`u + v = z i + z j`),
then NO single halfspace containing all TRUE points can eliminate both `z i` and `z j` — forcing
**`m ≤ s`** for EVERY unrestricted real-weight `AND_s ∘ LTF`! -/
theorem andOfLTF_ge_of_convexClique {n m s : ℕ} (g : Fin s → RealLTF n) (z : Fin m → Cube n)
    (hz : ∀ i : Fin m, andOfLTF g (z i) = false)
    (hpair : ∀ i j : Fin m, i < j →
      ∃ u v : Cube n, andOfLTF g u = true ∧ andOfLTF g v = true ∧
        ∀ k : Fin n, boolToReal u k + boolToReal v k = boolToReal (z i) k + boolToReal (z j) k) :
    m ≤ s := by
  classical
  have hex_kill : ∀ i : Fin m, ∃ t : Fin s, (g t).eval (z i) = false := by
    intro i
    have hf := of_decide_eq_false (hz i)
    push Not at hf
    rcases hf with ⟨t, ht⟩
    exact ⟨t, Bool.eq_false_iff.mpr ht⟩
  choose kill hkill using hex_kill
  have hinj : Function.Injective kill := by
    intro i j heq
    by_contra hne
    have hcontra : ∀ a b : Fin m, a < b → kill a = kill b → False := by
      intro a b hab hkab
      obtain ⟨u, v, hu, hv, hmid⟩ := hpair a b hab
      set t := kill a
      have hta : linSum (g t).w (z a) < (g t).θ :=
        lt_of_not_ge (of_decide_eq_false (hkill a))
      have htb : linSum (g t).w (z b) < (g t).θ :=
        lt_of_not_ge (of_decide_eq_false (hkab ▸ hkill b))
      have htu : (g t).θ ≤ linSum (g t).w u :=
        of_decide_eq_true (of_decide_eq_true hu t)
      have htv : (g t).θ ≤ linSum (g t).w v :=
        of_decide_eq_true (of_decide_eq_true hv t)
      have hlin_eq : ∀ x : Cube n, linSum (g t).w x = ∑ k : Fin n, (g t).w k * boolToReal x k := by
        intro x; unfold linSum; refine Finset.sum_congr rfl fun k _ => ?_
        cases hx : x k <;> simp [boolToReal, bit, hx]
      have hsum_eq : linSum (g t).w u + linSum (g t).w v =
          linSum (g t).w (z a) + linSum (g t).w (z b) := by
        rw [hlin_eq, hlin_eq, hlin_eq, hlin_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc (g t).w k * boolToReal u k + (g t).w k * boolToReal v k
            = (g t).w k * (boolToReal u k + boolToReal v k) := by ring
          _ = (g t).w k * (boolToReal (z a) k + boolToReal (z b) k) := by rw [hmid k]
          _ = (g t).w k * boolToReal (z a) k + (g t).w k * boolToReal (z b) k := by ring
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra i j hlt heq
    · exact hcontra j i hgt heq.symm
  have hcard := Fintype.card_le_of_injective kill hinj
  simpa using hcard

/-- **Dual Convex-Midpoint Clique Obstruction for `OR_s ∘ LTF`:**
If `m` TRUE points have pairwise FALSE midpoints `(u, v)`, then EVERY unrestricted real-weight
`OR_s ∘ LTF` requires **`m ≤ s`**. -/
theorem orOfLTF_ge_of_convexClique {n m s : ℕ} (g : Fin s → RealLTF n) (z : Fin m → Cube n)
    (hz : ∀ i : Fin m, orOfLTF g (z i) = true)
    (hpair : ∀ i j : Fin m, i < j →
      ∃ u v : Cube n, orOfLTF g u = false ∧ orOfLTF g v = false ∧
        ∀ k : Fin n, boolToReal u k + boolToReal v k = boolToReal (z i) k + boolToReal (z j) k) :
    m ≤ s := by
  classical
  have hex_cov : ∀ i : Fin m, ∃ t : Fin s, (g t).eval (z i) = true := fun i =>
    of_decide_eq_true (hz i)
  choose cov hcov using hex_cov
  have hinj : Function.Injective cov := by
    intro i j heq
    by_contra hne
    have hcontra : ∀ a b : Fin m, a < b → cov a = cov b → False := by
      intro a b hab hcab
      obtain ⟨u, v, hu, hv, hmid⟩ := hpair a b hab
      set t := cov a
      have hta : (g t).θ ≤ linSum (g t).w (z a) := of_decide_eq_true (hcov a)
      have htb : (g t).θ ≤ linSum (g t).w (z b) := of_decide_eq_true (hcab ▸ hcov b)
      have huf : (g t).eval u = false := by
        have hno := of_decide_eq_false hu; push Not at hno
        exact Bool.eq_false_iff.mpr (hno t)
      have hvf : (g t).eval v = false := by
        have hno := of_decide_eq_false hv; push Not at hno
        exact Bool.eq_false_iff.mpr (hno t)
      have htu : linSum (g t).w u < (g t).θ := lt_of_not_ge (of_decide_eq_false huf)
      have htv : linSum (g t).w v < (g t).θ := lt_of_not_ge (of_decide_eq_false hvf)
      have hlin_eq : ∀ x : Cube n, linSum (g t).w x = ∑ k : Fin n, (g t).w k * boolToReal x k := by
        intro x; unfold linSum; refine Finset.sum_congr rfl fun k _ => ?_
        cases hx : x k <;> simp [boolToReal, bit, hx]
      have hsum_eq : linSum (g t).w u + linSum (g t).w v =
          linSum (g t).w (z a) + linSum (g t).w (z b) := by
        rw [hlin_eq, hlin_eq, hlin_eq, hlin_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc (g t).w k * boolToReal u k + (g t).w k * boolToReal v k
            = (g t).w k * (boolToReal u k + boolToReal v k) := by ring
          _ = (g t).w k * (boolToReal (z a) k + boolToReal (z b) k) := by rw [hmid k]
          _ = (g t).w k * boolToReal (z a) k + (g t).w k * boolToReal (z b) k := by ring
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra i j hlt heq
    · exact hcontra j i hgt heq.symm
  have hcard := Fintype.card_le_of_injective cov hinj
  simpa using hcard

/-- Bitwise AND/OR equality implies exact coordinatewise `{0, 1}` midpoint equality on `encodeNat 256`. -/
private theorem bitwise_midpoint_encodeNat {a b u v : ℕ}
    (hand : u &&& v = a &&& b) (hor : u ||| v = a ||| b) (k : Fin 256) :
    boolToReal (encodeNat 256 u) k + boolToReal (encodeNat 256 v) k =
      boolToReal (encodeNat 256 a) k + boolToReal (encodeNat 256 b) k := by
  have ha := congrArg (fun n => Nat.testBit n k.val) hand
  have ho := congrArg (fun n => Nat.testBit n k.val) hor
  simp only [Nat.testBit_and, Nat.testBit_or] at ha ho
  unfold boolToReal encodeNat bit
  cases hu : u.testBit k.val <;> cases hv : v.testBit k.val <;>
    cases ha' : a.testBit k.val <;> cases hb' : b.testBit k.val <;>
    simp_all

private def checkCliqueRow (tt : ℕ) (pairVal : Bool) (z : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | y :: rest, acc =>
      let u := acc % 65536
      let v := (y + z) - u
      decide (u ≤ y + z) && decide (v < 65536) &&
      decide (u &&& v = y &&& z) && decide (u ||| v = y ||| z) &&
      (tt.testBit u == pairVal) && (tt.testBit v == pairVal) &&
      checkCliqueRow tt pairVal z rest (acc / 65536)

private def checkCliqueAux (tt : ℕ) (cval : Bool) : List ℕ → List ℕ → List ℕ → Bool
  | [], [], _ => true
  | z :: zs, r :: rs, prev =>
      decide (z < 65536) && (tt.testBit z == cval) &&
      checkCliqueRow tt (!cval) z prev r &&
      checkCliqueAux tt cval zs rs (z :: prev)
  | _, _, _ => false

private theorem checkCliqueRow_sound (tt : ℕ) (pairVal : Bool) (z : ℕ) :
    ∀ (prev : List ℕ) (acc : ℕ), checkCliqueRow tt pairVal z prev acc = true →
      ∀ y ∈ prev, ∃ u v : ℕ, u < 65536 ∧ v < 65536 ∧
        u &&& v = y &&& z ∧ u ||| v = y ||| z ∧
        tt.testBit u = pairVal ∧ tt.testBit v = pairVal
  | [], _, _, y, hy => absurd hy (by simp)
  | y₀ :: rest, acc, hok, y, hy => by
      simp only [checkCliqueRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨_, hvlt⟩, hand⟩, hor⟩, htu⟩, htv⟩, hrest⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact ⟨acc % 65536, y + z - acc % 65536, Nat.mod_lt _ (by decide), hvlt, hand, hor, htu, htv⟩
      · exact checkCliqueRow_sound tt pairVal z rest (acc / 65536) hrest y hmem

private theorem checkCliqueAux_sound (tt : ℕ) (cval : Bool) :
    ∀ (pts rows prev : List ℕ), checkCliqueAux tt cval pts rows prev = true →
      (∀ z ∈ pts, z < 65536 ∧ tt.testBit z = cval) ∧
      (∀ z ∈ pts, ∀ y ∈ prev, ∃ u v : ℕ, u < 65536 ∧ v < 65536 ∧
        u &&& v = y &&& z ∧ u ||| v = y ||| z ∧
        tt.testBit u = !cval ∧ tt.testBit v = !cval) ∧
      (∀ (i j : ℕ) (hi : i < pts.length) (hj : j < pts.length), i < j →
        ∃ u v : ℕ, u < 65536 ∧ v < 65536 ∧
          u &&& v = pts[i] &&& pts[j] ∧ u ||| v = pts[i] ||| pts[j] ∧
          tt.testBit u = !cval ∧ tt.testBit v = !cval)
  | [], [], _, _ => ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp),
      fun _ _ hi => absurd hi (by simp)⟩
  | z :: zs, r :: rs, prev, hok => by
      simp only [checkCliqueAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      rcases hok with ⟨⟨⟨hzlt, hzt⟩, hrow⟩, hrest⟩
      have hrow_s := checkCliqueRow_sound tt (!cval) z prev r hrow
      obtain ⟨hpts_s, hprev_s, hpair_s⟩ := checkCliqueAux_sound tt cval zs rs (z :: prev) hrest
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨hzlt, hzt⟩
        · exact hpts_s x hmem
      · intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hrow_s y hy
        · exact hprev_s x hmem y (List.mem_cons_of_mem z hy)
      · intro i j hi hj hij
        cases i with
        | zero =>
            cases j with
            | zero => omega
            | succ j' =>
                have hj' : j' < zs.length := by simpa using hj
                have hmem : zs[j'] ∈ zs := List.getElem_mem hj'
                simpa using hprev_s zs[j'] hmem z (List.mem_cons_self)
        | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
                simpa using hpair_s i' j' (by simpa using hi) (by simpa using hj) (by omega)
  | [], _ :: _, _, hok => by simp [checkCliqueAux] at hok
  | _ :: _, [], _, hok => by simp [checkCliqueAux] at hok

private def falseCliquePts : List ℕ := [
  0, 175, 217, 357, 406, 826, 1358, 1547, 1589, 2016, 2135, 2814, 2828, 3234, 3353, 3955,
  4340, 4690, 5033, 5439, 5509, 6251, 6538, 6951, 7133, 7749, 8806, 9415, 9660, 10444, 10675, 11088,
  11284, 11361, 11935, 12635, 12782, 13489, 13916, 14210, 15043, 15918, 17297, 17528, 18060, 18431, 18613, 19719,
  20426, 20531, 21021, 21658, 21833, 22183, 23856, 24066, 24703, 25487, 26320, 26404, 26635, 28329, 29120, 29281
]

private def falseCliqueRows : List ℕ := [
  0x0,
  0xae,
  0xd100ef,
  0x12001ed01f9,
  0x19401b701db01f4,
  0x33203be03f8037103ba,
  0x54a05ce05db056d05ce075e,
  0x408040f06cb0763079e073a064e,
  0x63406bd06f5066507b5063e077d062b,
  0x7c007e507f1076107e407ba07e407cb07e5,
  0x85508df08dd096709560b7b0c4e0e470e370ff2,
  0xafa0aae0afa0bfd0a960b7a0fce0efe0eb70fec0ade,
  0xb080bae0bd90b440b9c0b380d4c0f0e0f3c0fe80b4f0bfc,
  0xca00ca30cfa0de60d960eb20dea0ea20eb40ce20ce20ee20fa4,
  0xd110d9d0d990d710d9b0f380d5c0f190f350fd00d570ffe0f090db9,
  0xf710ffb0f510f650ff20f7a0f7a0f530f710ff20f530ffe0f7e0fe30f71,
  0x10c410f710fc107511d613fa15f616fe167516f018f618fe1bd41cf41df41ff4,
  0x125012fe12da134113d2133a174e1653167617e01a561a7a1b581ea21f1a1e521276,
  0x13a813ab13d913e113bb13ba17ed17a9173517e01bfd1bfe1ba81fa91fa91ff313f413da,
  0x153e112f15fd156f15be153e156f173b173d17fd1d1f1ffe1f3e1daa1d1f1f7b15fd177b17b9,
  0x1504158715d91505158717bc15ce1789173517e41d451ffe1f051da21d991ff515f417d417a915b7,
  0x186a18ab18d9196519fe1b7a1d4a1e4b1e751fe1187b1aeb1b6d1cea1d5b1f6b18fb1a531be91d2b1de9,
  0x198819ab19cb19ee198e1b9a1dca1e8b1fbe1fc819d71bce198e1c821d9a1f7b19fa1b5a1ba81dba1d8e19cb,
  0x1b251ba71bfd19251bb61b361f6e1f271e271f661b371bfe1b2c1da61f311f731ba71b631bad1f2f1f271b631bae,
  0x1bd51bef18d91b7519d71bfd1fcd1fdd1ed51ff41bd71bfe1b5d1ffe1dd91ff51bf51bd81bad1ffd1fcd1bfd1b9e1bef,
  0x1e411ea71ed51a651fd51f7c1f4e1e411e151fc51e471ef61f4c1ee51f551f731ed51e531fe11f771e851e6d1fcd1f451fd5,
  0x226422ee22fd2167238623622746266e263727622a472aee2b6c2ea22f7e2f6332e4327233e7373f37e53a6b3bca32673bfd3e65,
  0x24c6248f24d5244725c627fe25c626cb26f527e62c472eee2fc72ce32dd92fc334e7365637eb35f735c53cc73dc33f073fcd3e4526e6,
  0x25b825be25f825f421bc273e25ee27bb273d27e02ddf2efc2f3c2dba2db92ffc35f437f837ad35bc35bc3dec3d8e3fb53ffc3fdc27b425f7,
  0x28c428cf20d929ec29ce2bba2c4e2ecb2eed2fe828de2ace284c2cca2dd92ffb38ec3ad23bec3dfe3dcc38ec398a3bec3bdc3ecc2ac42cce2dbc,
  0x29b229af299129e129b22b3a2dfb2fa32f352ff129932bbe2bbe2da32d992b7339f33bb239bb3db73da739a339b23ba73bfd3fe32be32db72dba29fd,
  0x2b102bfd2b582b552b922b582f4a2f522f742fe02b562bfc2b542fb22f112f713b703b503bd93f7c3fd43b7a3bca3b763b5d3f452b522fd62fdc2bc42b93,
  0x28142cb62cd92d652d942f3a2d5c2e1e26142fd02c542edc2f142cb02d1c2f753cd43e523fb93d3c3d143c7d3d963f273fdc2e552e042cd52d342cd42db32f50,
  0x2c602ce32ce129612df52f702d6b2e612e712de12c632efa2f652ce12d112f713cf43e713fa93d7b3d612c633de93f613ff93c612c662ce32df52ce42db32f702c74,
  0x2e992eaf2ed92fd72f9e2f9a2fcf2e8b2eb52ffc2e972efe2f9d2ebe2f992ffb3efc3ed73fbb3f1f3f9d3eab3e9e3fa73f9f3ecf2ef72ec72fbd2ece2fb72fdb2e952efb,
  0x315931ef31d9317d31db337a355e374b377537f839573bfa3b5d3de23d593f5b31fc315233eb353b35db317b399b3b733bd93f5b337b35db35f839de39d33b5a3d5b3d733f1f,
  0x31e831ae31fc31e531ae33fa35ce37eb37fd37ea39df3afe3bec3de63dfe3ff731f633ea33e835bf35e439ee39ea3be63bec3f6f33e634e735be38ec39fe3be83df63dec3ffe31db,
  0x34b034b334f1356135b637b335fd36ab363537e13cb73efc3fb93ca03db13f7134f136d134b935bb35a13cf13db13fa73fd93ee136f634f135bc3cf43db13fd03cb43c713ebd35f335fb,
  0x365436fd34d83775371e3778374e365b367537c03e543efc3e1c3efc3f193f7e36d4365a37f9375d37d53e6f3fd83f7d3fdc3654367636de371c3cdc3ffc3f503e1c3e793ede375d37ec36fc,
  0x370037a337da37e63792379a378a370337b637e03fd63fe23f8834823f993fd337f43752378b37b737853fe23d823fa33fde3fc6376237c637b63fc63fa33fc03f803fe23f96379b37ea37b037da,
  0x3ac23aaf3ad93be33b973bfa3f4f3ec33ef53fc038d73af33bce3ee23fd93fd33af332d33bc93ff73ec33ae33aca3bc33bdb3ec53ae23ec33ffe3acd3b933bd03ed23ee13e833bd33beb3ec33ede3ec3,
  0x3e2c3eae3efb3f6d3f163f2a3e6e3e0e3e373fe63e6e3eae3e2c3e263f3b3f7e3ef43e723fad3f2f3fad3e6b3f2a3f273ffe3e6d3e263eae3eae3ece3fbb3f6a3e3c3e6e3e9e3f7e3eae3eb83e6e3f2a3ee2,
  0x439043b742d943c5439643b847d84793471547a14b114bfc4b894fb24f914fd353f453d253b157bd57855be35b9a5ba55bd15fd163f667c767b06bd96b916b916f146fd16f9d73d373fe76b177dc77927bc17fbe,
  0x447044f844f8457c45fa453a457a466a467c46e04c7d4ef84f784cf04d194f7350fc567057e9557d55fc5c795dca5f795ffc5e74667864fb65bc6cf86df36f706c706c706ebc757a75fc7478765c77f87ef97e7c47b9,
  0x468846ad46dc47c44796479e46cc468b46b547c44ed74efc4b8c4ea84f894ffe56f456c457a857bc57855eeb5e8c5fae5f9c5e44668e66cc679c68cc6fbe6fc46e946ec4668e77d977ec76b4765c77867ec77e8e479846dc,
  0x47fe47ef47fb47f547fe47fe47fe47fb47b747fb4fdf47fe4ffe4fea4ff94f7357fc57fa57fd45bf57fd5ffb5ffe5fe75bdf5ff567f767f767bf6fee6ff76ff66ffd6ff76fbf757f77fe77f977de77fe7fe37fbe47fb47f947cf,
  0x48b448a548f5483549b44bb74df74ebd4a354fb548f54abe4bb54cb44db54fb558f45af15bb55db55d8558fd59be5bb55bf55eb56af46c956dbc68ed69b16bf06c956ca16eb779f779f77cb17edd7fb57af57eb54ab54cf04e944fb7,
  0x4d064d874ddd4d654d964f3e4d474f0b4f354fe44d474ffe4f044da34d194f735df55f565fa95d275d075d4b5d825d275fdd5f056f466d076dbe6dc76db36f556d156d436f977d537de77db17f5d7f067fc37f274f914d7e4f8e4fef4d87,
  0x4fc84fcf4fd94fe94fda4fea4f4a4f8a4ffe4fe24fdb4ffa4fc84fe24fc84ffa5ffc5fca5fca5ffe5fca5eea5b8a5feb5fdd5fca6fc66fca6fee6fca6fe36fca6fda6fe36fda7fda7fca7ff27fd87fc27ec37fca4fda4f7a4fcc4ffe4ffe4fc6,
  0x503250bb50f1517151b35332557b5623543757e350735af65b3e5c225d335e3350f5523253b1513f55b5586b59aa58275bfb5e73722674d375bb78fe79337b317c337c337e13715b71f67431767e77a37a737e365313547856bd57f358b55d335ff3,
  0x5219529d529d5375539d533d571e560d423d57fc585f5afc530c5ebc531d5f7552f5525c53b9563d57955a795b9c5b2f5b9d5e55727e769f771d7adc7b957b587c1c7e717a9d735b73fe76b9725c77997ad37e3e5315565d568c57bd5a1d5f0f5fdd5237,
  0x541254bb54d955fe5596573a558e468a56bd57e85cdb5eba5f1a5c925d1a5fdb54f4565257aa55be559d5cfa598a5fbe5fdd5edd76fa74d775ba7cd87d9b7f927c9c7cf3769f755b75da749976da77927ed37eba57905478569c57fb5cbb5d9b5fca54b3569c,
  0x554155eb54d9556555de5768554c5749576d57e85d575ffe5f4c5dea4d495d7355fc57535769557b55c15d695dca5f695dc95e49776675c775fc7dcc7df97f507d5c7d617f9f715b75e97599775977c17fc37f6c57c15568578d57fb5df55d4b5dca5579574d55d9,
  0x56a646a756fb57e557a657ae57ee56a356a557e25e675eef5fae56a65fb95fe356f456f356ad57a757a55ee75fae57a75fef5e6776a676a777b67eee7fa77ff47eb57ee57eaf77f777e776b176fd76a77ee37ea757b156fc56ad57b75eb55f075fee563756ad56b357e9,
  0x5d105dbe5db85d605db25b385d705f3a5e345d705d735ffc5f2c5da05d185f725d745f525fb85d3e5db15d7a5da25f325ffc5f657f707df17db87df07db17f506d347c607fbe7d797df87d317f707f927ff17f3c5f905d705fac5ffe5d355d335fe259335f3c5db85d715fb3,
  0x5e005e8b5ed35f655f925f325e4e560a5e365fc25e565ef65f0a5e225f1a5f725ee65a425fa95f225f835e2b5d0a5f025fda5e447a067ec37fb87ec67fb27e407e107e417e9e7f527fe27e917e565f827e835e265f925e685e845ff65eb55f025fc25e325e1b5e925f425e835f22,
  0x607e60ef60f9617561b6637e655f665b667767f7685f687f6b7e6cfb6d5f6f7770fd727e73f9743f75dd787b79fb7b377bfd7e6f627e64d765fd68ee697f6b7e6c7e6c776e9f715f71fe74fd767e77eb7afb7e7e63d7647e66dd65ff68bd6d076fef7073725f74fb757d76a77d797e73,
  0x638762af63cb63ed619e63ba67ce660f67af67e96b876bfe6b8e6eaf6f9b6ff373fe73de73ad773f77857bcf7b8e7b2f7bcf7f8763ce67c7679f6b8f6bb36bd46f976fe96e9f73cb73ee77b177dc738b7bcb7f2e639d67e9628c67cf6bb76f0f6f8b7393729f779a77cb778f7fb87f87636f,
  0x66c066fb62d067e0679667b867ce66da66f467d06ed66eda6fc46ee06fd06ff076f076d077f177fe77d07ef97fd87ff47edd7e5566f466d567f46ed06fd36ed06ed06ee06ed877d977f076f076d467d07ed17ef46790665066cc67fb6ed06fd66fca76d076dc76d077d176f57fb07ec066fc67d9,
  0x670467a667e9632567a6673c654e672e663567e06f756ff66b0c6f266f386f757764777077a5773e77a47f647fa07b277ff47e45626667e6673c6fe46fa76f446d246f646fbe777c77a477a5776c77a47fe5762e67a06774670c67f76eb46f266fca7723771577bc776077a57d347e24677767a567e0,
  0x6009688b68cb6963699b6b2a6d4b6a0b6e3d6fe9685b6adb6a0e6c2a6d0b6f5b78fe7a137b2b7d1b7d8d586b780a7b2b7bcf7e096a4f6c8b6dba68ce69036b596c186c616e0f781b798a7ca37e5b7f0a7a0b7c0f6a116c486e8d6fdb68b76d076fca781b780f789b7d0b7eab7d307a03685b6b0f6ed86f2b,
  0x6ea86eab6ee96fad6fbe6f3a6fe86e896ea56fe86efd6eee6fac6ea86f996fe97ef47efa7ea97fad7fa97c6b7ea87fad7fe97ec16ee86eed6ebc6ee96fa16fe96ebc6e296eaf7fbb7fe97ea97ef97fa27ec37eac6fb16ee96e8d6fef6ea16fad6fe97eb97ea97eb97f297eab7fa97ea96eed6fad6ee06fa46e8b,
  0x718071eb71d171e471d273f2754877c377f171e079c57bfa7b4c7da27dd17ff271f0734073e875fb75c079e371c27be37bd87fc472c275c075e478cc79f17b407d547dc17fde71cb71e475c077cc75c07bc27fec73c075f076c077fc79e57dc17bca71f173d475c075c077e17d907f4271fe73ce76d077c4798a7fc1,
  0x724172e972f1616573f6737a77667669766577617a737afb7b6c7ee27f617e7172f1726372e1777577e1786b7be87b637be17e457266766577fc7ae57be37b417e607c617efd737173ee76b1767077c372417e6c73b1766976c477f97a657f617fe97231726d76f9774176a37f707e40727d73ed76f077617a697e2173c0
]

private def trueCliquePts : List ℕ := [
  14, 112, 189, 329, 707, 819, 980, 1127, 1435, 1792, 1918, 2471, 2653, 3276, 3766, 3885,
  4578, 4648, 5334, 5404, 5775, 5873, 6167, 6923, 7273, 7553, 7770, 8120, 8890, 9233, 9709, 10276,
  10514, 11263, 11690, 11984, 12103, 12425, 12663, 13132, 14588, 15253, 17290, 17717, 18641, 18977, 19054, 19586,
  21175, 21329, 22015, 22372, 22596, 22841, 24668, 24983, 25312, 25970, 26187, 26747, 27916, 28595, 29092, 29743
]

private def trueCliqueRows : List ℕ := [
  0x0,
  0x74,
  0xaf00fc,
  0x14e017801dd,
  0x2c202f002fd03c1,
  0x33a037203bb036b03e3,
  0x3c6027403fc03d903d603d3,
  0x466047404ef056506e3073707f5,
  0x51a05f905bd05d907c3079b07dc05ef,
  0x704067007b8070107c1073007c407620781,
  0x76e077c07bc077a07fa077a07f6067f07fe077a,
  0x9ae09f509b509cf0bc70ba70bf60ca70dbb0fa50ff6,
  0xa4f0a710abd0a590acf0b7d0b5c0e750fdb0f590f5c0bf7,
  0x88c0cec0cfc0d490ec80ffa0dd40cec0ddc0f4c0ffc0de70edc,
  0xe960ef40eb50ffa0ef30f370ff40e770fb70fa60f360fa70efd0eee,
  0xf2c0f790ead0f0d0fe10f390ff50f670fad0f2c0f6c0fad0f0d0fad0fbc,
  0x11e611f011fe11e913c313f213e615e215fa17c017fa19e61bfc1de21ff21fee,
  0x122c127012bc134812e3133913f8166b17ab1720176c1bac1a791eac1ebc1a2d13e0,
  0x14c614d414fe15de16d217d314d414f615da17d2177e1de71edd1ccc1ed61ff615e216fa,
  0x150e157415bc151817d8173e1794157e159e1718175e1dbe1f1d1d1c1f9e1f1c15fc171815d4,
  0x128f16fa149d17cd16cb17b317de16cf178b178c17de1fa71edd1ccd1eb71f2d17ea16ae16cf178e,
  0x16fa167114f117d116c317b117d016e717f117e117fc1fe71ed11ef81ef51fed17f116e116f417fc16f9,
  0x181e187618b7195b1ac31a171bd61c171d9b1f121f7e19871a571cdd1e961f3719d61a3e1c561d1c1c9f1ed1,
  0x1b0a1b721bbd1b491ac31b231bde1f671d9b1f0a1f7e1b8b1b1f1fce1fbb1f2d1bea1b2a1fca1f1c1f0f1fe31b1b,
  0x1c6d1c701cb91c491ee11f791ffc1c6d1dab1f291f6d1deb1e791ccd1efe1d6d1dea1e281cfe1d6d1ecf1ce11c7d1f49,
  0x1d8a1dc01da91d411e811f911f851de51d8b1d801ff81d871fd91dc91fb21fa51dc11fa81dd41d951f8b1fd11d951d8b1d61,
  0x1e4e1e581efd1f581eca1f7a1fda1e7e1fda1f581f7a1ff61e5c1eca1ede1f7e1ff21e4a1cda1f581ecf1ef21e571f1b1e4a1fd9,
  0x1fbc1ef81ebc1fd81ffa1f3b1f981ff81fba1fa01ffa1fbd1fd91fe81fb41fb91ff81fa81ffc1f9c1fba1ef81fba1fba1fe81f901ff8,
  0x22ae22f822bc23fa22fa23b323fc26fe259b27b826fe2bb22afe2ede22b62fbe32f232aa36d237bc36ae36f33aba3b9b3efa3fb13e9a3aba,
  0x241a247024b9254926c3273127d0246525992701277c2da52e592cd02eb42f3935e2363034d23518369736913c153e0b3c593c813e533fb126b3,
  0x25ac25e524fd25c927eb27fd27ec256f25ef27e927fd2ded2fed2cec2ffe2ded35ee37ac35fe35cd37cd37f53dfd3fcf3d6d3dc13ffd3fec27ef25e5,
  0x280e282028ac29482ae22b342bd428252db82e242f6c29a52a7c2ca42eb42f2c39e230283cd63d243e8f3ef138363b2b3c683da43e7a3fa02ab22c342dad,
  0x2916295029bd29502ac32b122bd42d722d132d022f7629b32b5d2dc62f122f3939e23b283d123d1c3f9a3ff238133b033d7a3d903e123fb22b9a2c102dfe2932,
  0x2bfe2bfe2bbf2bef2bf32b372bf72def2fbb2ffe2f7f2bf72b7d2fdf2ffe2ffd3bf63bfe3ef73ffd3fbf3ffb3b573bef3ffd3fef3ffa3ffa2bbf2ff92ffd2bfe2bfe,
  0x2d8e2df02db82dca2fea2fba2ff62de62d9a2fa02fee2dae2ffe2dce2fba2fae35ea3fa83dea3dbc3fae3ffa3dbb3faa3de83d8a3fca3faa2faa2db22da82da62db22fee,
  0x2ed42e502ef82fd12ed22ff02bd42ef62fd32fc02ffa2ff02ed42ed42ef22ff93fe03ef03ed43f5c3edd3ef03ed63fc83ef83fc13e503ff02ef82e912ff92ef02f122ffe2ff2,
  0x2f4e2f762ffd2f4b2ec32f432fd52c672fd32f462f772f272f552fcd2fa72f673fc33f6b3fc73f5c3f473fc53e473f473f6b3fc33f4b3ffd2ffa2f152fc52f462f462ff72fea2fd3,
  0x300d30e120bd310932c933b133c834e53599378037fe39a93a593cc83ebc3e8d31ea32a834d9359c348f36f138973b093cc93d813ed93eb932a8349135e938a839983bed3d8a3e893fc7,
  0x317e317631fd317933f3317333f6257735df3766317e39273b773dfd3f763f7531f2337c35d6357d37ef37f539173b773d7d3de33f7a3ffd33f7355335ef397639763b773dfb3ff23f4731cb,
  0x330c336c33ec334833cd337c33c4376c37dc3740375c3bee3b4d3f4c3ff43f4d33ec334837dc374c378c37fc3b573b4d3f4d3fc13f583fec33ee375c37cd3b443b583bfe3fe83fc43f4733c9337d,
  0x38ee38f838bc39e83af83bfe3bd43cfc3dfc3fe03dfc39fc3adc3cec3ebe3fac39fc3af83cfc3d7c3efd3cfc38f63bf93cf93dfc3efa3ef83afc3cfc3ced38b439fc3afd3dfa3ef83fee38dd39f73bcc,
  0x3b9e3bf03abd3b893bd53bb123d53ff53f9b3f853ff43b873add3fd53fb63f953be43bbc3f953f953f953fb13a173b9d3ff13f853fdd3fbc3bbc3f153ff53b943b943bf53fbc3f953f853b893bf53bd53bf5,
  0x430e43e843bc43c843c343ba43d647e7459b470047de4bae4bdb4ec84fba4fab538a532857da579a578e57f85b925b0b5fea5f885f9a5faa639a679167ee6ba46b826bfb6f8a6fc26fce738973ef73ca7bfc7b97,
  0x453c453441bd457947f3473547f4447545bb4731477e49354f1d4df44fb64d2d55f6573955f6553c57af57b55d175f3b5d655da55f7b5fb067bd653165f56c356d326f7f6dbb6ff16f4775b5753777557dfc7f3547be,
  0x48da48d048f9495148d34bf14ad04cf54dd14fc04ffb49e54a554cdc4ef54ff159d15af058d15ddc5ed95ad158955bd35cc95c915ed85ff16ab264d16df968f469d26bfd6de96ad16fd5788179d77bdc78f17b914bda4dd1,
  0x4a2a4a3148b94b414a614a314bf14e654fb34e204f7b4b234a714eec4eb34b295be152205ef05f385ea35eb15a055a235a695e015e795fb06ab26e216fe568216b326be96fa96ee16f617aa17b737b617af87ba14ba04d314ab1,
  0x420e4a724aac4b694aea4b7b4bf64c6f4feb4f664e7e4baf4a4f4ecc4ef64f6d5b625a685eee5f5c5eee5efe5a765b6a5e6c5fea5a4a5fea6afa6e7a6f6f6a6c6b7a6b6f6faa6efc6e6e7aee7b7e7a4c7afc7bfc4bea4f7c4afe4a6d,
  0x4c064ce04cbc4dc14ec24fa34fd04ce64c9b4f004fe649824ed94cca4ea64faa5ca25ea054825d9a5e8e5ef15c875e8a5ce84c815ed25faa6eaa6c906dee6ca26d826ffa6caa6ec06fc27c887de67f8a7cfa7f904e824db34cc34ea04ee6,
  0x52a752f650bd53fb52f35333539656e756bf57b557fe5ba75afd5eee5eb65fbd53f652bb56f657b556b756b758375bb75ef95fa35efa5fbd72ba76b577fd7ab67b977bb77fb67ef67fe772b973b773ef7afd7bb553bb57b55af55ab35aee5ea7,
  0x535a535053f953495353533153d0575557915741577a5bf35a595fdc5ff45f6153f053705751575557c957d15b515b595f615f415f595ff173f8761177ed7b707b127bfb7ff97f517f5373d1735573587bf97b5553d857515ad15b515b7c5fd053b5,
  0x55ef55fd55bf55fb57e7573b57fe557f55fb57f857fe5dbf5fdf5dec5fb75ffd55fb57fe55df55df56bf56ff5ddf5fdf5d7b5ded5fdf5fbd77fb75fd75fd7df57df77dff7dfa7ffe7f7f75fd71ff77ee7cfe7ff757ef55f75ddd5ff95f6f5dfa57bf57f7,
  0x5744577057b5574c57c6577657c4566557f8570457765fe45f5c5eec5ff45f255766566857f4574457e757f05f545f6b5f685fc05f7a5ff477fa775477e57f247f547ffe7fea7ff07f6677e47774774c7f7c7fd557c655645ff15f615f665fc657f6575557f7,
  0x580c585058fc594c5ac45b7259d45c655dd85d405f7459e55a555cc45ed45f2559e25a685cd45d545ecd5ef158175b4e5c695dc45e5a5ff47aec7c507d4d686479527bf77de87ec47e46788979747b4478ec7bc45bca5d2458d45a645a465c845af55b515de55d64,
  0x593c597849bd59095bf353315bfc5d7b5d395f105f7d59bb5b195df85fbc5d3959f95b285df85d395fad5ff159315b1b58795d995f5b5db97b387c397de9793079327bbb7dba7ff87f7d7889793f7b7979f97bb55bb95d3959d15a215b7d5dba5bb959715dbd5f715971,
  0x604c607060bd614962db637d62d4647d65dd6744677c69fe685d6c5c6ef66f6c71ee726c7456741c76ce76f178557b5d7c697dd87e5a7ff862fa645565dd686469566bfd6dfc6ed46f5e70cd717c734c787c7b5d63da655c68d96a79687e6cd272fc735875fe777478547979,
  0x618661f660bf61db63d3639763d665b765976786677f69976bdd6ddc6f966faf71d373ba75977595779777f370977b977df77d937f5e7fbc63bb651765f769b569926bbf6db76f936f87719b71d773dd79fd7995639b65b568d56ba56bf66d83739773d175f777f679c479bd61de,
  0x62cc60f062fc63e162e263f163c466e567f8672067fc6be46af16ec86ef26fa873e072a076e477e476ec76e17ae47be97e617fc07ef87fe862f066f067e46a646bc06bfd6fa866f06fe172c973f573447af87bf163ca67f16ae16a616aec6ec072f473e177fd73e47ae07bf162f063f1,
  0x6576657065fe657367f2477367f0657665f26752657a6df26f7b6dfc6fb66f7b75e277787572757477f377f27d567f6b7d7a7de37f5a7ff067f2657165f56d726d326ffe65fa6fd26f5675f8757277787dfc7ff067f265736dd16f726f6e6da277f2757375fe75747d70797b657a65f266f0,
  0x664e667a66fd6749624b675367dd664767cb6749675f6feb6e4d6ecd6efe6f4f77ea764976de775a764f76e37e577e4b7e497fc95e5b7ff966fa664967eb6e6e6f5a6feb6fcb6ed96e4376c97777774d7efc7fdb67ca677d6ed96e496e6e6e8376fb774977fb776e7e4d7f79665a67d366e8677a,
  0x687e687968bb695b6a636a7b6bfb6c7b6d5b6f726d7f69f768796cfa6efe6f7b79fa7a7a7cfa7d7b7eeb7e7b78777b6b7c797de97e7a7ff96afa6c336def687769536bfb6dfa6efa6f7b78d9797b7b7c78fb7bf76bea6d3b68d96a796a7e6cfa7a777b717d7b7f7d787e697b687e69f76afa6c7a6c7b,
  0x680e6d606dad690d6fc56f3d6f9c6d4d6d9d6f006f4e6dad6f4c6d8c6fae6f0c7dec7e287d4c750c7f8e7ff97d1d7f0d7d687d857f5c7fa86fae6c1d6dad6c0c6d1a6ffe6d0e6fd86f4e7d087d7e7d4c7cec7f9c6f8c65246ddc6f2c6f4c6d8c7fb77f5c7dfc7f2c7d0c7d396d1c6d976fcc6d766f496d7d,
  0x6fba6ff26fb96ff16e834fb36ff16f376f936fb26ffb6da36ffb6ffb6fb66fb97fb37fb97fb77fb77fb77fb37f977fb37ff97f917fdb6fb96eba6e136ffb6fb46fb26fbb6fa26ff26f937fb17fb77ffe7ffe7fb36fb26f376f936fa36ffe6fa27eb77fb17ffb7ff57ff67fb96ffc6f936ff26fb26feb6e3b6fb9,
  0x718e71b470b571cc73e473b671d475e675b8778077f679a67bfc7da47fb47f2c71a072ac75f475b477ac77f479a47bae7de87d847ffc7dac73ba75b475ec792479b27bfc7dac7ff07fa671ac71b473a479f479a573a875a479f47ba17be67da473b473e475fe772479a479bc71dc719773a475e677ee79f97da47fb4,
  0x742e747d743d756d76e7772f77f47467759b772c777e7d2f7e7d7c6c7ebe7e2d75ee762d74fe753c768f76fb7c2f7f0b7c6d7dad7e7a7fbc76be743975ed7c2d7d3e7f7f7d2e7ef87f4f74ab7567776e7cec7fb777ae74377cf17e277e2e7cae76af776d74ff776e7c6e7d2d747e75b776ec757e764f7c2b7d2e7fb7752e
]

private theorem falseClique_checked :
    checkCliqueAux tt16LowVal false falseCliquePts falseCliqueRows [] = true := by
  decide +kernel

private theorem trueClique_checked :
    checkCliqueAux tt16LowVal true trueCliquePts trueCliqueRows [] = true := by
  decide +kernel

private theorem falseCliquePts_len : falseCliquePts.length = 64 := by decide
private theorem trueCliquePts_len : trueCliquePts.length = 64 := by decide

/-- **Single-Key Bitcoin `secp256k1` `AND_s ∘ LTF` Breakthrough (`64 ≤ s`, `16×` Past Old `4 ≤ s` Record!):**
EVERY unrestricted intersection of `s` arbitrary real-weight halfspaces (`andOfLTF`) computing
`isValidSecpXBool` (even restricted to in-field `x < Secp256k1.p`) requires **`64 ≤ s`**! -/
theorem secp256k1_isValidSecpX_andOfLTF_ge_64 {s : ℕ} (g : Fin s → RealLTF 256)
    (hcomp : ∀ x < Secp256k1.p, andOfLTF g (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) :
    64 ≤ s := by
  obtain ⟨hpts, _, hpairs⟩ := checkCliqueAux_sound tt16LowVal false falseCliquePts falseCliqueRows [] falseClique_checked
  have hltp : ∀ x : ℕ, x < 65536 → x < Secp256k1.p := fun x hx =>
    lt_of_lt_of_le hx (by decide : 65536 ≤ Secp256k1.p)
  let z : Fin 64 → Cube 256 := fun i =>
    encodeNat 256 (falseCliquePts[i.val]'(by rw [falseCliquePts_len]; exact i.isLt))
  refine andOfLTF_ge_of_convexClique g z (fun i => ?_) (fun i j hij => ?_)
  · have hmem : falseCliquePts[i.val]'(by rw [falseCliquePts_len]; exact i.isLt) ∈ falseCliquePts :=
      List.getElem_mem _
    obtain ⟨hlt, hbit⟩ := hpts _ hmem
    rw [hcomp _ (hltp _ hlt), ← tt16LowVal_testBit_eq _ hlt, hbit]
  · obtain ⟨u, v, hult, hvlt, hand, hor, htu, htv⟩ :=
      hpairs i.val j.val (by rw [falseCliquePts_len]; exact i.isLt) (by rw [falseCliquePts_len]; exact j.isLt) hij
    refine ⟨encodeNat 256 u, encodeNat 256 v, ?_, ?_, fun k => bitwise_midpoint_encodeNat hand hor k⟩
    · rw [hcomp u (hltp u hult), ← tt16LowVal_testBit_eq u hult, htu]; rfl
    · rw [hcomp v (hltp v hvlt), ← tt16LowVal_testBit_eq v hvlt, htv]; rfl

/-- **Single-Key Bitcoin `secp256k1` `OR_s ∘ LTF` Breakthrough (`64 ≤ s`, `16×` Past Old `4 ≤ s` Record!):**
EVERY unrestricted union of `s` arbitrary real-weight halfspaces (`orOfLTF`) computing
`isValidSecpXBool` (even restricted to in-field `x < Secp256k1.p`) requires **`64 ≤ s`**! -/
theorem secp256k1_isValidSecpX_orOfLTF_ge_64 {s : ℕ} (g : Fin s → RealLTF 256)
    (hcomp : ∀ x < Secp256k1.p, orOfLTF g (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) :
    64 ≤ s := by
  obtain ⟨hpts, _, hpairs⟩ := checkCliqueAux_sound tt16LowVal true trueCliquePts trueCliqueRows [] trueClique_checked
  have hltp : ∀ x : ℕ, x < 65536 → x < Secp256k1.p := fun x hx =>
    lt_of_lt_of_le hx (by decide : 65536 ≤ Secp256k1.p)
  let z : Fin 64 → Cube 256 := fun i =>
    encodeNat 256 (trueCliquePts[i.val]'(by rw [trueCliquePts_len]; exact i.isLt))
  refine orOfLTF_ge_of_convexClique g z (fun i => ?_) (fun i j hij => ?_)
  · have hmem : trueCliquePts[i.val]'(by rw [trueCliquePts_len]; exact i.isLt) ∈ trueCliquePts :=
      List.getElem_mem _
    obtain ⟨hlt, hbit⟩ := hpts _ hmem
    rw [hcomp _ (hltp _ hlt), ← tt16LowVal_testBit_eq _ hlt, hbit]
  · obtain ⟨u, v, hult, hvlt, hand, hor, htu, htv⟩ :=
      hpairs i.val j.val (by rw [trueCliquePts_len]; exact i.isLt) (by rw [trueCliquePts_len]; exact j.isLt) hij
    refine ⟨encodeNat 256 u, encodeNat 256 v, ?_, ?_, fun k => bitwise_midpoint_encodeNat hand hor k⟩
    · rw [hcomp u (hltp u hult), ← tt16LowVal_testBit_eq u hult, htu]; rfl
    · rw [hcomp v (hltp v hvlt), ← tt16LowVal_testBit_eq v hvlt, htv]; rfl

/-! ### 5.3 Unrestricted-`s` `THR_s ∘ LTF` (`TC0Circuit 256 2`) Max-Fan-In, Wire, & Exact SWAR 16-Bit Influence Floors -/

/-- **Unrestricted-`s` `THR_s ∘ LTF` PTF-Degree Collapse to `maxFanIn`:**
For ANY `s` (even `s = 2^1000`!), every `Depth2ThrCircuit n s` is computed EXACTLY by a real
polynomial threshold function of `totalDegree ≤ C.maxFanIn`. -/
theorem depth2Thr_exists_realPTF_deg_le_maxFanIn {n s : ℕ} (C : Depth2ThrCircuit n s) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ C.maxFanIn ∧
      ∀ x : Cube n, decide (C.top.θ ≤ MvPolynomial.eval (boolToReal x) P) = C.eval x := by
  classical
  choose p hpdeg hpeval using fun m : Fin s =>
    (junta_exists_decTree_and_realPoly (C.bottom m).eval (C.bottom m).support
      (fun _ _ h => (C.bottom m).eval_eq_of_agree_support h)).2
  let P : MvPolynomial (Fin n) ℝ := ∑ m : Fin s, MvPolynomial.C (C.top.w m) * p m
  have hPdeg : P.totalDegree ≤ C.maxFanIn := by
    refine mvPoly_totalDegree_sum_le _ _ C.maxFanIn fun m _ => ?_
    calc (MvPolynomial.C (C.top.w m) * p m).totalDegree
        ≤ (MvPolynomial.C (C.top.w m)).totalDegree + (p m).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ (C.bottom m).fanIn := by simp [hpdeg m, RealLTF.fanIn]
      _ ≤ C.maxFanIn := Finset.le_sup (f := fun m : Fin s => (C.bottom m).fanIn) (Finset.mem_univ m)
  refine ⟨P, hPdeg, fun x => ?_⟩
  change decide (C.top.θ ≤ MvPolynomial.eval (boolToReal x) (∑ m : Fin s, MvPolynomial.C (C.top.w m) * p m)) =
    decide (C.top.θ ≤ ∑ m : Fin s, if (C.bottom m).eval x then C.top.w m else 0)
  rw [map_sum]
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (C.top.θ ≤ ·) ?_))
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, MvPolynomial.eval_C, hpeval m x]
  cases (C.bottom m).eval x <;> simp [bit]

/-- **Single-Key `secp256k1` `THR_s ∘ LTF` Max-Fan-In Floor (`9 ≤ maxFanIn`, Arbitrary `s`!):**
EVERY `Depth2ThrCircuit 256 s` of ANY width `s` (arbitrary real weights!) computing
`isValidSecpXBool` on `x < Secp256k1.p` MUST have at least one Layer-1 gate with fan-in `≥ 9`. -/
theorem secp256k1_isValidSecpX_thrOfLTF_maxFanIn_ge_9 {s : ℕ} (C : Depth2ThrCircuit 256 s)
    (hcomp : ∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) :
    9 ≤ C.maxFanIn := by
  by_contra! hlt
  obtain ⟨P, hPdeg, hPeval⟩ := depth2Thr_exists_realPTF_deg_le_maxFanIn C
  exact secp256k1_isValidSecpX_not_in_deg8_realPTF_inField P (hPdeg.trans (by omega)) C.top.θ
    fun x hx => (hPeval (encodeNat 256 x)).trans (hcomp x hx)

/-- Exact integer-polynomial interpolation of an `U`-junta `f : Cube n → Bool` (for `PTFFloor.evalPTF`). -/
private theorem junta_exists_intPoly {n : ℕ} (f : Cube n → Bool) (U : Finset (Fin n))
    (hdep : ∀ x y : Cube n, (∀ i ∈ U, x i = y i) → f x = f y) :
    ∃ P : MvPolynomial (Fin n) ℤ, P.totalDegree ≤ U.card ∧
      ∀ x : Cube n, P.eval (fun i => boolToInt (x i)) = boolToInt (f x) := by
  classical
  let indPoly (v : Cube n) : MvPolynomial (Fin n) ℤ :=
    ∏ i ∈ U, if v i then MvPolynomial.X i else (1 - MvPolynomial.X i)
  have hind_deg : ∀ v : Cube n, (indPoly v).totalDegree ≤ U.card := fun v => by
    calc (indPoly v).totalDegree
        ≤ ∑ i ∈ U, (if v i then (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)
            else 1 - MvPolynomial.X i).totalDegree := mvPoly_totalDegree_prod_le _ _
      _ ≤ ∑ _i ∈ U, 1 := Finset.sum_le_sum fun i _ => by
            cases v i
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
            · simp
      _ = U.card := by simp
  have hind_eval : ∀ v x : Cube n,
      (indPoly v).eval (fun i => boolToInt (x i)) = if (∀ i ∈ U, x i = v i) then 1 else 0 := by
    intro v x; unfold indPoly; rw [map_prod]
    by_cases hmatch : ∀ i ∈ U, x i = v i
    · rw [ite_eq_left hmatch]
      refine Finset.prod_eq_one fun i hi => ?_
      have hxv := hmatch i hi
      cases hv : v i <;> simp [hv, hxv, boolToInt]
    · rw [ite_eq_right hmatch]; push Not at hmatch
      rcases hmatch with ⟨i₀, hi₀, hne⟩
      refine Finset.prod_eq_zero hi₀ ?_
      cases hv : v i₀ <;> cases hx : x i₀ <;> simp_all [boolToInt]
  let extend (a : {i : Fin n // i ∈ U} → Bool) : Cube n :=
    fun i => if hi : i ∈ U then a ⟨i, hi⟩ else false
  let P : MvPolynomial (Fin n) ℤ :=
    ∑ a : ({i : Fin n // i ∈ U} → Bool), MvPolynomial.C (boolToInt (f (extend a))) * indPoly (extend a)
  refine ⟨P, ?_, fun x => ?_⟩
  · refine mvPoly_totalDegree_sum_le _ _ U.card fun a _ =>
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact hind_deg _)
  · unfold P; rw [map_sum]
    let a₀ : {i : Fin n // i ∈ U} → Bool := fun i => x i.1
    rw [Finset.sum_eq_single a₀]
    · rw [map_mul, MvPolynomial.eval_C, hind_eval]
      have hm : ∀ i ∈ U, x i = extend a₀ i := fun i hi => by simp [extend, hi, a₀]
      rw [ite_eq_left hm, mul_one, hdep (extend a₀) x (fun i hi => (hm i hi).symm)]
    · intro a _ hne
      rw [map_mul, MvPolynomial.eval_C, hind_eval]
      have hnot : ¬ ∀ i ∈ U, x i = extend a i := by
        intro hm; apply hne; funext ⟨i, hi⟩
        have := hm i hi; simpa [extend, hi, a₀] using this.symm
      rw [ite_eq_right hnot, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ a₀) hmem

/-- **Single-Key `secp256k1` `lsb(k)` `THR_s ∘ LTF` Max-Fan-In Floor (`3 ≤ maxFanIn`, Arbitrary `s`!):**
For ANY `s`, any integer-weight depth-2 threshold circuit computing `secp256k1` `lsb(k)` on
`Icc 1 (n - 1)` MUST have at least one bottom gate with fan-in `≥ 3`! -/
theorem secp256k1_lsb_thrOfLTF_maxFanIn_ge_3 {s : ℕ}
    (wBot : Fin s → Fin 257 → ℤ) (θBot : Fin s → ℤ) (wTop : Fin s → ℤ) (θTop : ℤ)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalLTF wTop θTop (fun m => evalLTF (wBot m) (θBot m) (encodeCompressedSecp k)) =
        decide (k % 2 = 1)) :
    ∃ m : Fin s, 3 ≤ (RealLTF.ofInt (wBot m) (θBot m)).fanIn := by
  classical
  by_contra hno; push Not at hno
  choose p hpdeg hpeval using fun m : Fin s =>
    junta_exists_intPoly (RealLTF.ofInt (wBot m) (θBot m)).eval
      (RealLTF.ofInt (wBot m) (θBot m)).support
      (fun _ _ h => (RealLTF.ofInt (wBot m) (θBot m)).eval_eq_of_agree_support h)
  let P : MvPolynomial (Fin 257) ℤ := ∑ m : Fin s, MvPolynomial.C (wTop m) * p m
  have hPdeg : P.totalDegree ≤ 2 := by
    refine mvPoly_totalDegree_sum_le _ _ 2 fun m _ => ?_
    have hm : (RealLTF.ofInt (wBot m) (θBot m)).fanIn ≤ 2 := by have := hno m; omega
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (hpdeg m).trans hm)
  refine secp256k1_lsb_not_in_deg2_PTF P hPdeg θTop fun k hk => ?_
  rw [← hcomp k hk]
  change decide (θTop ≤ (∑ m : Fin s, MvPolynomial.C (wTop m) * p m).eval (fun i => boolToInt (encodeCompressedSecp k i))) =
    decide (θTop ≤ ∑ m : Fin s, if evalLTF (wBot m) (θBot m) (encodeCompressedSecp k) then wTop m else 0)
  rw [map_sum]
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (θTop ≤ ·) ?_))
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, MvPolynomial.eval_C, hpeval m, RealLTF.ofInt_eval]
  cases evalLTF (wBot m) (θBot m) (encodeCompressedSecp k) <;> simp [boolToInt]

/-- **Wire Floor From Maximum Sensitivity:**
for ANY `Depth2AnyCircuit n s` (arbitrary top gate, arbitrary `s`!) computing `f`,
`maxSensitivity f ≤ C.wireCount`. -/
theorem depth2Any_wireCount_ge_maxSensitivity {n s : ℕ} (C : Depth2AnyCircuit n s)
    (f : Cube n → Bool) (hC : ∀ x : Cube n, C.eval x = f x) :
    maxSensitivity f ≤ C.wireCount := by
  obtain ⟨⟨t, htd, hte⟩, _⟩ := depth2Any_collapses_to_decTree_and_poly C
  have hdt : dtDepth f ≤ C.wireCount :=
    (dtDepth_le_of_decTree t fun x => (hte x).trans (hC x)).trans htd
  exact (maxSensitivity_le_blockSensitivity f).trans
    ((blockSensitivity_le_certComplexity f).trans ((certComplexity_le_dtDepth f).trans hdt))

/-- **Single-Key `secp256k1` `isValidSecpXBool` Unrestricted Wire Floor (`172 ≤ W`, Arbitrary `s` & Top Gate!):**
EVERY `Depth2AnyCircuit 256 s` (and every `TC0Circuit 256 2`) computing `isValidSecpXBool` MUST
have at least **`172`** Layer-1 input wires! -/
theorem secp256k1_isValidSecpX_depth2Any_wireCount_ge_172 {s : ℕ} (C : Depth2AnyCircuit 256 s)
    (hC : ∀ x : Cube 256, C.eval x = isValidSecpXBool x) :
    172 ≤ C.wireCount :=
  secp256k1_isValidSecpX_maxSensitivity_ge_172.trans
    (depth2Any_wireCount_ge_maxSensitivity C isValidSecpXBool hC)

theorem secp256k1_isValidSecpX_tc0Circuit_wireCount_ge_172 (C : TC0Circuit 256 2)
    (hC : ∀ x : Cube 256, C.eval x = isValidSecpXBool x) :
    172 ≤ tc0Depth2Layer1Wires C := by
  obtain ⟨D, hW, heval⟩ := tc0Circuit_depth2_to_depth2Thr C
  exact (secp256k1_isValidSecpX_depth2Any_wireCount_ge_172 D.toAny
    fun x => (heval x).trans (hC x)).trans hW

/-- **Single-Key `secp256k1` `lsb(k)` Unrestricted Wire Floor (`5 ≤ W`, Arbitrary `s` & Top Gate!):**
EVERY `Depth2AnyCircuit 257 s` computing `secp256k1` `lsb(k)` on `Icc 1 (n - 1)` MUST have at
least **`5`** Layer-1 input wires! -/
theorem secp256k1_lsb_depth2Any_wireCount_ge_5 {s : ℕ} (C : Depth2AnyCircuit 257 s)
    (hC : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      C.eval (encodeCompressedSecp k) = decide (k % 2 = 1)) :
    5 ≤ C.wireCount := by
  classical
  let U : Finset (Fin 257) := Finset.univ.biUnion fun m : Fin s => (C.bottom m).support
  have hU_le : U.card ≤ C.wireCount := Finset.card_biUnion_le
  have h5 : 5 ≤ U.card :=
    secp256k1_lsb_compressed_ptf_total_support_ge_5 (fun z => boolToInt (C.eval z)) 1 U
      (fun k hk => by rw [hC k hk]; cases decide (k % 2 = 1) <;> decide)
      (fun z₁ z₂ hagree => by
        congr 1; unfold Depth2AnyCircuit.eval; congr 1; funext m
        exact (C.bottom m).eval_eq_of_agree_support fun i hi =>
          hagree i (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hi⟩))
  exact h5.trans hU_le

/-! ### 5.4 Fast SWAR-Verified Exact 16-Bit Total Influence (`I_16 = 523944 / 65536`) & Gate–Wire Floor (`3 ≤ s`, `64 ≤ s · W_16`) -/

/-- `w`-bit lane value at index `i` inside `n`. -/
private def laneVal (w n i : ℕ) : ℕ := (n / 2 ^ (w * i)) % 2 ^ w

/-- Mask with `2^k` alternating `w`-bit blocks of ones (at even lane indices `0, 2, ..., 2*(2^k-1)`). -/
private def swarMask (w : ℕ) : ℕ → ℕ
  | 0 => 2 ^ w - 1
  | k + 1 => swarMask w k + swarMask w k * 2 ^ (w * 2 ^ (k + 1))

private theorem swarMask_lt (w : ℕ) : ∀ k : ℕ, swarMask w k < 2 ^ (w * 2 ^ (k + 1))
  | 0 => by
      simp only [swarMask, zero_add, pow_one]
      have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      have h2 : 2 ^ w ≤ 2 ^ (w * 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  | k + 1 => by
      have ih := swarMask_lt w k
      have hpow : 2 ^ (w * 2 ^ (k + 1)) * 2 ^ (w * 2 ^ (k + 1)) = 2 ^ (w * 2 ^ (k + 2)) := by
        rw [← pow_add]; congr 1; rw [pow_succ]; ring
      unfold swarMask
      nlinarith

private theorem testBit_add_mul_two_pow {a b S t : ℕ} (ha : a < 2 ^ S) :
    (a + 2 ^ S * b).testBit t = if t < S then a.testBit t else b.testBit (t - S) := by
  by_cases ht : t < S
  · rw [ite_eq_left ht, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ S = 2 ^ t * 2 ^ (S - t) := by rw [← pow_add, Nat.add_sub_of_le ht.le]
    have hdiv : (a + 2 ^ S * b) / 2 ^ t = a / 2 ^ t + 2 ^ (S - t) * b := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]
    rw [hdiv]
    have heven : 2 ∣ 2 ^ (S - t) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨q, hq⟩
    have hmod : (a / 2 ^ t + 2 ^ (S - t) * b) % 2 = (a / 2 ^ t) % 2 := by
      rw [hq, mul_assoc, Nat.add_mul_mod_self_left]
    rw [hmod]
  · rw [ite_eq_right ht, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hle : S ≤ t := le_of_not_gt ht
    have hpow : 2 ^ t = 2 ^ S * 2 ^ (t - S) := by rw [← pow_add, Nat.add_sub_of_le hle]
    have hdiv : (a + 2 ^ S * b) / 2 ^ t = b / 2 ^ (t - S) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos S),
          Nat.div_eq_of_lt ha, zero_add]
    rw [hdiv]

private theorem swarMask_testBit (w : ℕ) (hw : 1 ≤ w) :
    ∀ (k b : ℕ), b < w * 2 ^ (k + 1) →
      (swarMask w k).testBit b = decide ((b / w) % 2 = 0)
  | 0, b, hb => by
      unfold swarMask
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hlt : b < w
      · have h0 : b / w = 0 := Nat.div_eq_of_lt hlt
        simp [hlt, h0]
      · have h1 : b / w = 1 := by
          have : b < w * 2 := by simpa using hb
          have hge : 1 ≤ b / w := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hlt2 : b / w < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        simp [hlt, h1]
  | k + 1, b, hb => by
      have hlt_m := swarMask_lt w k
      set S := w * 2 ^ (k + 1)
      have hshift : swarMask w (k + 1) = swarMask w k + swarMask w k * 2 ^ S := rfl
      rw [hshift, mul_comm (swarMask w k) (2 ^ S), testBit_add_mul_two_pow hlt_m]
      by_cases hlow : b < S
      · rw [ite_eq_left hlow]
        exact swarMask_testBit w hw k b hlow
      · rw [ite_eq_right hlow]
        have hsub_lt : b - S < S := by
          have hb2 : b < S + S := by
            have h2 : w * 2 ^ (k + 1 + 1) = S + S := by dsimp [S]; rw [pow_succ]; ring
            omega
          omega
        rw [swarMask_testBit w hw k (b - S) hsub_lt]
        have hdiv : (b - S) / w = b / w - 2 ^ (k + 1) := by
          change (b - w * 2 ^ (k + 1)) / w = b / w - 2 ^ (k + 1)
          exact Nat.sub_mul_div b w (2 ^ (k + 1))
        rw [hdiv]
        have heven : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
        rcases heven with ⟨q, hq⟩
        have hge : 2 ^ (k + 1) ≤ b / w :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp [S] at hlow; nlinarith)
        rw [hq] at hge ⊢
        exact decide_eq_decide.mpr (by omega)

/-- Carryless lane-wise addition: if every `W`-bit lane sum is `< 2^W`, then addition is exact
lane-by-lane with zero carries. -/
private theorem laneVal_add_of_lt (W : ℕ) :
    ∀ (i a b : ℕ), (∀ j ≤ i, laneVal W a j + laneVal W b j < 2 ^ W) →
      laneVal W (a + b) i = laneVal W a i + laneVal W b i
  | 0, a, b, hlt => by
      have h0 := hlt 0 le_rfl
      unfold laneVal at h0 ⊢
      simp only [mul_zero, pow_zero, Nat.div_one] at h0 ⊢
      have hmod : (a + b) % 2 ^ W = (a % 2 ^ W + b % 2 ^ W) % 2 ^ W := Nat.add_mod a b (2 ^ W)
      rw [hmod, Nat.mod_eq_of_lt h0]
  | i + 1, a, b, hlt => by
      have h0 := hlt 0 (Nat.zero_le _)
      unfold laneVal at h0
      simp only [mul_zero, pow_zero, Nat.div_one] at h0
      have hdiv_add : (a + b) / 2 ^ W = a / 2 ^ W + b / 2 ^ W := by
        have ha := Nat.div_add_mod a (2 ^ W)
        have hb := Nat.div_add_mod b (2 ^ W)
        have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
        have hcomb : a + b = (a % 2 ^ W + b % 2 ^ W) + 2 ^ W * (a / 2 ^ W + b / 2 ^ W) := by linarith
        rw [hcomb, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h0, zero_add]
      have hshift_lane : ∀ x j : ℕ, laneVal W (x / 2 ^ W) j = laneVal W x (j + 1) := fun x j => by
        unfold laneVal
        rw [Nat.div_div_eq_div_mul, ← pow_add, show W + W * j = W * (j + 1) by ring]
      rw [← hshift_lane (a + b) i, ← hshift_lane a i, ← hshift_lane b i, hdiv_add]
      exact laneVal_add_of_lt W i (a / 2 ^ W) (b / 2 ^ W) fun j hj => by
        rw [hshift_lane, hshift_lane]; exact hlt (j + 1) (Nat.add_le_add_right hj 1)

private theorem laneVal_land_swarMask {w k : ℕ} (hw : 1 ≤ w) (x i : ℕ) (hi : i < 2 ^ k) :
    laneVal (2 * w) (x &&& swarMask w k) i = laneVal w x (2 * i) := by
  apply Nat.eq_of_testBit_eq
  intro t
  unfold laneVal
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      Nat.testBit_div_two_pow, Nat.testBit_and]
  by_cases ht1 : t < w
  · have ht2 : t < 2 * w := by omega
    have hidx_lt : 2 * w * i + t < w * 2 ^ (k + 1) := by
      have : w * 2 ^ (k + 1) = 2 * w * 2 ^ k := by rw [pow_succ]; ring
      nlinarith
    rw [add_comm t (2 * w * i), swarMask_testBit w hw k (2 * w * i + t) hidx_lt]
    have hdiv : (2 * w * i + t) / w = 2 * i := by
      have hmul : 2 * w * i + t = t + w * (2 * i) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht1, zero_add]
    have heq_idx : 2 * w * i + t = t + w * (2 * i) := by ring
    rw [hdiv, heq_idx]
    simp [ht1, ht2]
  · by_cases ht2 : t < 2 * w
    · have hidx_lt : 2 * w * i + t < w * 2 ^ (k + 1) := by
        have : w * 2 ^ (k + 1) = 2 * w * 2 ^ k := by rw [pow_succ]; ring
        nlinarith
      rw [add_comm t (2 * w * i), swarMask_testBit w hw k (2 * w * i + t) hidx_lt]
      have hdiv : (2 * w * i + t) / w = 2 * i + 1 := by
        have hsub : 2 * w * i + t = (t - w) + w * (2 * i + 1) := by
          zify [le_of_not_gt ht1]; ring
        have hltw : t - w < w := by omega
        rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hltw, zero_add]
      rw [hdiv]
      simp [ht1, ht2]
    · simp [ht1, ht2]

private theorem sum_range_two_mul (f : ℕ → ℕ) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) = ∑ j ∈ Finset.range (2 * n), f j
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, sum_range_two_mul f n,
          show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

/-- One carryless SWAR reduction step halving `2^(k+1)` lanes of width `w` into `2^k` lanes of width `2w`. -/
private def swarStep (w k x : ℕ) : ℕ :=
  let m := swarMask w k
  (x &&& m) + ((x >>> w) &&& m)

private theorem swarStep_sum {w k : ℕ} (hw : 1 ≤ w) (x : ℕ) :
    ∑ i ∈ Finset.range (2 ^ k), laneVal (2 * w) (swarStep w k x) i =
      ∑ j ∈ Finset.range (2 ^ (k + 1)), laneVal w x j := by
  have hlane : ∀ i < 2 ^ k,
      laneVal (2 * w) (swarStep w k x) i = laneVal w x (2 * i) + laneVal w x (2 * i + 1) := by
    intro i hi
    unfold swarStep
    have hlt_each : ∀ j ≤ i,
        laneVal (2 * w) (x &&& swarMask w k) j +
        laneVal (2 * w) ((x >>> w) &&& swarMask w k) j < 2 ^ (2 * w) := by
      intro j hj
      have hjlt : j < 2 ^ k := lt_of_le_of_lt hj hi
      rw [laneVal_land_swarMask hw x j hjlt, laneVal_land_swarMask hw (x >>> w) j hjlt]
      have h1 : laneVal w x (2 * j) < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
      have h2 : laneVal w (x >>> w) (2 * j) < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
      have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
        calc 2 ^ w + 2 ^ w = 2 ^ (w + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [laneVal_add_of_lt (2 * w) i _ _ hlt_each,
        laneVal_land_swarMask hw x i hi, laneVal_land_swarMask hw (x >>> w) i hi]
    congr 1
    unfold laneVal
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
        show w + w * (2 * i) = w * (2 * i + 1) by ring]
  calc ∑ i ∈ Finset.range (2 ^ k), laneVal (2 * w) (swarStep w k x) i
      = ∑ i ∈ Finset.range (2 ^ k), (laneVal w x (2 * i) + laneVal w x (2 * i + 1)) :=
        Finset.sum_congr rfl fun i hi => hlane i (Finset.mem_range.mp hi)
    _ = ∑ j ∈ Finset.range (2 * 2 ^ k), laneVal w x j :=
        sum_range_two_mul (fun j => laneVal w x j) (2 ^ k)
    _ = ∑ j ∈ Finset.range (2 ^ (k + 1)), laneVal w x j := by
        rw [pow_succ']

/-- Full `2^d`-bit SWAR popcount in `d` carryless reduction steps. -/
private def swarPop : ℕ → ℕ → ℕ → ℕ
  | w, 0, x => laneVal w x 0
  | w, k + 1, x => swarPop (2 * w) k (swarStep w k x)

private theorem swarPop_eq_sum : ∀ (d w x : ℕ), 1 ≤ w →
    swarPop w d x = ∑ j ∈ Finset.range (2 ^ d), laneVal w x j
  | 0, w, x, _ => by simp [swarPop]
  | k + 1, w, x, hw => by
      simp only [swarPop]
      rw [swarPop_eq_sum k (2 * w) (swarStep w k x) (by omega), swarStep_sum hw x]

private theorem swarPop16_eq_card (x : ℕ) :
    swarPop 1 16 x = (Finset.univ.filter fun i : Fin (2 ^ 16) => x.testBit i.val = true).card := by
  rw [swarPop_eq_sum 16 1 x le_rfl]
  have h1 : ∑ j ∈ Finset.range (2 ^ 16), laneVal 1 x j =
      ∑ i : Fin (2 ^ 16), if x.testBit i.val = true then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold laneVal
    simp only [one_mul, pow_one, Nat.testBit_eq_decide_div_mod_eq]
    cases h : (x / 2 ^ i.val) % 2 with
    | zero => simp
    | succ m =>
        have hm : m = 0 := by have := Nat.mod_lt (x / 2 ^ i.val) (by decide : 0 < 2); omega
        subst hm; simp
  rw [h1, Finset.sum_boole]
  exact Nat.cast_id _

/-- Directed sensitive edges along bit `b : Fin 16` of a 16-bit truth table packed in `tt : ℕ`:
`2 * popcount((tt ^^^ (tt >>> 2^b)) &&& swarMask (2^b) (15 - b))`. -/
private def low16BitEdges (tt : ℕ) (b : Fin 16) : ℕ :=
  2 * swarPop 1 16 ((tt ^^^ (tt >>> (2 ^ b.val))) &&& swarMask (2 ^ b.val) (15 - b.val))

private def low16TotalEdges (tt : ℕ) : ℕ :=
  ∑ b : Fin 16, low16BitEdges tt b

private theorem low16TotalEdges_tt16LowVal :
    low16TotalEdges tt16LowVal = 523944 := by
  decide +kernel

/-- Low-16-bit projection of `isValidSecpXBool`: `y : Cube 16 ↦ isValidSecpXBool (encodeNat 256 (decodeNat y))`. -/
def isValidSecpXLow16 (y : Cube 16) : Bool :=
  isValidSecpXBool (encodeNat 256 (decodeNat y))

/-- Generic soundness of `low16BitEdges` for any 16-bit truth table `tt : ℕ` (keeps `tt` abstract
so kernel/elaborator `whnf` never unfolds a 65536-bit integer literal). -/
private theorem low16BitEdges_eq_card (tt : ℕ) (f : Cube 16 → Bool)
    (htt : ∀ y : Cube 16, tt.testBit (decodeNat y) = f y) (b : Fin 16) :
    (Finset.univ.filter fun y : Cube 16 => f y ≠ f (flipBit b y)).card =
      low16BitEdges tt b := by
  unfold low16BitEdges
  rw [swarPop16_eq_card]
  let S0 := Finset.univ.filter fun y : Cube 16 => y b = false ∧ f y ≠ f (flipBit b y)
  let S1 := Finset.univ.filter fun y : Cube 16 => y b = true ∧ f y ≠ f (flipBit b y)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro y h0 h1
    have ha := (Finset.mem_filter.mp h0).2.1
    have hb := (Finset.mem_filter.mp h1).2.1
    rw [ha] at hb; exact Bool.noConfusion hb
  have hunion : S0 ∪ S1 = Finset.univ.filter fun y : Cube 16 => f y ≠ f (flipBit b y) := by
    ext y; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases y b <;> simp
  have h01 : S0.card = S1.card := by
    have hff : ∀ y : Cube 16, flipBit b (flipBit b y) = y := fun y => by
      funext j; unfold flipBit PTFSensitivityFloor.flip; by_cases h : j = b <;> simp [h]
    refine Finset.card_bij (fun y _ => flipBit b y) ?_ ?_ ?_
    · intro y hy
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨by simp [flipBit, PTFSensitivityFloor.flip, hy.1], by rw [hff]; exact Ne.symm hy.2⟩
    · intro y₁ _ y₂ _ h; rw [← hff y₁, ← hff y₂, h]
    · intro y hy
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨flipBit b y, ⟨by simp [flipBit, PTFSensitivityFloor.flip, hy.1],
        by rw [hff]; exact Ne.symm hy.2⟩, hff y⟩
  have hflip_dec_fn : ∀ y : Cube 16, y b = false → decodeNat (flipBit b y) = decodeNat y + 2 ^ b.val := by
    intro y hyb
    unfold decodeNat flipBit PTFSensitivityFloor.flip
    rw [← Finset.add_sum_erase Finset.univ (fun i : Fin 16 => if Function.update y b (!y b) i then 2 ^ i.val else 0) (Finset.mem_univ b),
        ← Finset.add_sum_erase Finset.univ (fun i : Fin 16 => if y i then 2 ^ i.val else 0) (Finset.mem_univ b)]
    have hrest : (∑ i ∈ Finset.univ.erase b, if Function.update y b (!y b) i then 2 ^ i.val else 0) =
        ∑ i ∈ Finset.univ.erase b, if y i then 2 ^ i.val else 0 :=
      Finset.sum_congr rfl fun i hi => by simp [Function.update, (Finset.mem_erase.mp hi).1]
    rw [hrest, Function.update_self, hyb]; simp [add_comm]
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← h01, ← two_mul]
  refine congrArg (2 * ·) ?_
  have hdec_inj : ∀ y₁ y₂ : Cube 16, decodeNat y₁ = decodeNat y₂ → y₁ = y₂ := by
    intro y₁ y₂ h
    have heq : (finPowEquivBits 16).symm y₁ = (finPowEquivBits 16).symm y₂ := Fin.ext h
    exact (finPowEquivBits 16).symm.injective heq
  refine Finset.card_bij
    (fun y _ => (⟨decodeNat y, decodeNat_lt_two_pow y⟩ : Fin (2 ^ 16)))
    ?_
    (fun y₁ _ y₂ _ h => hdec_inj y₁ y₂ (congrArg Fin.val h))
    ?_
  · intro y hy
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    let x := decodeNat y
    have hx_lt : x < 2 ^ 16 := decodeNat_lt_two_pow y
    have hflip_dec : decodeNat (flipBit b y) = x + 2 ^ b.val := hflip_dec_fn y hy.1
    have hxb0 : (x / 2 ^ b.val) % 2 = 0 := by
      have htb : x.testBit b.val = false := by
        have := congrFun ((finPowEquivBits 16).apply_symm_apply y) b
        change (decodeNat y).testBit b.val = y b at this
        rw [this, hy.1]
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb
      have := Nat.mod_lt (x / 2 ^ b.val) (by decide : 0 < 2)
      omega
    have hmask_lt : x < 2 ^ b.val * 2 ^ (15 - b.val + 1) := by
      have hpow : 2 ^ b.val * 2 ^ (15 - b.val + 1) = 2 ^ 16 := by
        rw [← pow_add, show b.val + (15 - b.val + 1) = 16 by have := b.isLt; omega]
      omega
    have hmask_bit : (swarMask (2 ^ b.val) (15 - b.val)).testBit x = true := by
      rw [swarMask_testBit (2 ^ b.val) Nat.one_le_two_pow (15 - b.val) x hmask_lt]
      simp [hxb0]
    have hfx : tt.testBit x = f y := htt y
    have hffx : tt.testBit (x + 2 ^ b.val) = f (flipBit b y) := by
      rw [← hflip_dec]; exact htt (flipBit b y)
    change ((tt ^^^ (tt >>> (2 ^ b.val))) &&& swarMask (2 ^ b.val) (15 - b.val)).testBit x = true
    rw [Nat.testBit_and, hmask_bit, Bool.and_true, Nat.testBit_xor, Nat.testBit_shiftRight,
        add_comm (2 ^ b.val) x, hfx, hffx]
    exact bne_iff_ne.mpr hy.2
  · intro i hi
    have hbi : ((tt ^^^ (tt >>> (2 ^ b.val))) &&& swarMask (2 ^ b.val) (15 - b.val)).testBit i.val = true :=
      (Finset.mem_filter.mp hi).2
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, Nat.testBit_shiftRight] at hbi
    rcases hbi with ⟨hxor, hmask⟩
    let y : Cube 16 := encodeNat 16 i.val
    have hdec : decodeNat y = i.val := decodeNat_encodeNat 16 i.val i.isLt
    have hmask_lt : i.val < 2 ^ b.val * 2 ^ (15 - b.val + 1) := by
      have hpow : 2 ^ b.val * 2 ^ (15 - b.val + 1) = 2 ^ 16 := by
        rw [← pow_add, show b.val + (15 - b.val + 1) = 16 by have := b.isLt; omega]
      have := i.isLt; omega
    rw [swarMask_testBit (2 ^ b.val) Nat.one_le_two_pow (15 - b.val) i.val hmask_lt,
        decide_eq_true_eq] at hmask
    have hyb : y b = false := by
      change i.val.testBit b.val = false
      rw [Nat.testBit_eq_decide_div_mod_eq, hmask]; decide
    have hflip_dec : decodeNat (flipBit b y) = i.val + 2 ^ b.val := by
      rw [hflip_dec_fn y hyb, hdec]
    have hfx : tt.testBit i.val = f y := by rw [← hdec]; exact htt y
    have hffx : tt.testBit (2 ^ b.val + i.val) = f (flipBit b y) := by
      rw [add_comm, ← hflip_dec]; exact htt (flipBit b y)
    rw [hfx, hffx] at hxor
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb, bne_iff_ne.mp hxor⟩, Fin.ext hdec⟩

/-- **Kernel-Verified Exact 16-Bit Total Influence of `secp256k1` `isValidSecpXBool`:**
`totalInfluence isValidSecpXLow16 = 523944 / 65536` (`≈ 7.994751`)! -/
theorem secp256k1_isValidSecpX_low16_totalInfluence :
    totalInfluence isValidSecpXLow16 = (523944 : ℝ) / (65536 : ℝ) := by
  have hsum_nat : (∑ b : Fin 16,
      (Finset.univ.filter fun y : Cube 16 => isValidSecpXLow16 y ≠ isValidSecpXLow16 (flipBit b y)).card) =
      523944 := by
    calc (∑ b : Fin 16,
            (Finset.univ.filter fun y : Cube 16 => isValidSecpXLow16 y ≠ isValidSecpXLow16 (flipBit b y)).card)
        = ∑ b : Fin 16, low16BitEdges tt16LowVal b :=
          Finset.sum_congr rfl fun b _ =>
            low16BitEdges_eq_card tt16LowVal isValidSecpXLow16
              (fun y => tt16LowVal_testBit_eq (decodeNat y) (decodeNat_lt_two_pow y)) b
      _ = 523944 := low16TotalEdges_tt16LowVal
  unfold totalInfluence
  have hsum_real : (∑ b : Fin 16,
      ((Finset.univ.filter fun y : Cube 16 => isValidSecpXLow16 y ≠ isValidSecpXLow16 (flipBit b y)).card : ℝ)) =
      (523944 : ℝ) := by
    exact_mod_cast hsum_nat
  rw [hsum_real]
  norm_num

/-- Active Layer-1 wires on the low 16 bits `0..15` of a `Depth2AnyCircuit 256 s`. -/
noncomputable def low16WireCount {s : ℕ} (C : Depth2AnyCircuit 256 s) : ℕ :=
  open Classical in
  ∑ m : Fin s, (Finset.univ.filter fun i : Fin 16 => (C.bottom m).w ⟨i.val, by omega⟩ ≠ 0).card

/-- **Single-Key `secp256k1` `isValidSecpXBool` Unrestricted Top-Gate Size (`3 ≤ s`) & Low-16 Gate–Wire
Product Floor (`64 ≤ s · W_16`):**
For EVERY `Depth2AnyCircuit 256 s` (ANY arbitrary top Boolean combiner `top : Cube s → Bool` and
arbitrary real weights!) computing `isValidSecpXBool` on `x < Secp256k1.p`:
* **`3 ≤ s`** (zero weight or top-gate restrictions!), AND
* **`64 ≤ s * low16WireCount C`** (so even at `s = 3`, `22 ≤ low16WireCount C` on just the low 16 bits!). -/
theorem secp256k1_isValidSecpX_depth2Any_low16_gate_wire_floor {s : ℕ} (C : Depth2AnyCircuit 256 s)
    (hcomp : ∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) :
    3 ≤ s ∧ 64 ≤ s * low16WireCount C := by
  classical
  -- Restrict `C` to the low 16 bits (setting bits `16..255` to `false`).
  let C16 : Depth2AnyCircuit 16 s :=
    { bottom := fun m =>
        { w := fun i => (C.bottom m).w ⟨i.val, by omega⟩
          θ := (C.bottom m).θ }
      top := C.top }
  have hC16_eval : ∀ y : Cube 16, C16.eval y = isValidSecpXLow16 y := by
    intro y
    have hlt : decodeNat y < Secp256k1.p :=
      lt_of_lt_of_le (decodeNat_lt_two_pow y) (by decide : 65536 ≤ Secp256k1.p)
    unfold isValidSecpXLow16
    rw [← hcomp (decodeNat y) hlt]
    refine congrArg C.top (funext fun m => ?_)
    change decide ((C.bottom m).θ ≤ ∑ i : Fin 16, if y i then (C.bottom m).w ⟨i.val, by omega⟩ else 0) =
      decide ((C.bottom m).θ ≤ ∑ j : Fin 256, if encodeNat 256 (decodeNat y) j then (C.bottom m).w j else 0)
    refine decide_eq_decide.mpr (iff_of_eq (congrArg ((C.bottom m).θ ≤ ·) ?_))
    let lowSet : Finset (Fin 256) := Finset.univ.filter fun j : Fin 256 => j.val < 16
    rw [← Finset.sum_subset (Finset.subset_univ lowSet)]
    · refine Finset.sum_bij
        (fun i _ => (⟨i.val, by omega⟩ : Fin 256))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin 256 → ℕ) h))
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => ?_)
      have htb : encodeNat 256 (decodeNat y) ⟨i.val, by omega⟩ = y i := by
        have h := congrFun ((finPowEquivBits 16).apply_symm_apply y) i
        exact h
      rw [htb]
    · intro j _ hj
      have hge : 16 ≤ j.val := by
        have : ¬ j.val < 16 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      have hlt2 : decodeNat y < 2 ^ j.val :=
        lt_of_lt_of_le (decodeNat_lt_two_pow y) (Nat.pow_le_pow_right (by decide) hge)
      have hbit : encodeNat 256 (decodeNat y) j = false := Nat.testBit_lt_two_pow hlt2
      simp [hbit]
  have hinf_eq : totalInfluence C16.eval = (523944 : ℝ) / (65536 : ℝ) := by
    have hf : C16.eval = isValidSecpXLow16 := funext hC16_eval
    rw [hf, secp256k1_isValidSecpX_low16_totalInfluence]
  have hbounds := depth2Any_totalInfluence_le C16
  have hW_eq : C16.wireCount = low16WireCount C := by
    unfold Depth2AnyCircuit.wireCount RealLTF.fanIn RealLTF.support low16WireCount C16
    rfl
  -- Part 1: `3 ≤ s` from `523944 / 65536 ≤ s * (16 * C(15, 7) / 2^15)`.
  have hs3 : 3 ≤ s := by
    have hch := hbounds.2.2 (by decide)
    rw [hinf_eq] at hch
    have h15 : Nat.choose 15 7 = 6435 := by decide
    simp only [show (16 - 1 : ℕ) = 15 by decide, show (15 / 2 : ℕ) = 7 by decide, h15] at hch
    by_contra! hlt
    have hs2 : (s : ℝ) ≤ 2 := by exact_mod_cast (show s ≤ 2 by omega)
    norm_num at hch
    linarith
  -- Part 2: `64 ≤ s * low16WireCount C` from `(523944 / 65536)^2 ≤ s * W_16`.
  have hsw : 64 ≤ s * low16WireCount C := by
    have hsqrt := hbounds.2.1
    rw [hinf_eq, hW_eq] at hsqrt
    have hsq : ((523944 : ℝ) / 65536) ^ 2 ≤ (s : ℝ) * (low16WireCount C : ℝ) := by
      have h := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr hsqrt
      rwa [Real.sq_sqrt (by positivity)] at h
    have hgt63 : (63 : ℝ) < ((s * low16WireCount C : ℕ) : ℝ) := by
      push_cast; norm_num at hsq; linarith
    have hnat : 63 < s * low16WireCount C := by exact_mod_cast hgt63
    omega
  exact ⟨hs3, hsw⟩

/-! ## Section 6 (Pillar 3B): Multi-Output 1-Hidden-Layer Threshold Neural Networks on Exact & Probabilistic 256-Bit `secp256k1` ECDLP -/

/-! ### 6.1 Exact Real-to-Integer Rounding Bridge & Real-Weight `secp256k1` Bit Obstructions -/

/-- Exact rounding of any real separable threshold function on finite domains `α × β` to an
equivalent integer-valued separable threshold function (zero weight assumptions!). -/
private theorem real_separable_to_int_separable {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) (θ : ℝ) :
    ∃ (F : α → ℤ) (G : β → ℤ) (Θ : ℤ),
      ∀ (a : α) (b : β), decide (Θ ≤ F a + G b) = decide (θ ≤ f a + g b) := by
  classical
  let S : Finset (α × β) := Finset.univ.filter fun p => f p.1 + g p.2 < θ
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ a b, f a + g b < θ → f a + g b + δ ≤ θ := by
    by_cases hne : S.Nonempty
    · obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image S (fun p => θ - (f p.1 + g p.2)) hne
      have hlt : f p₀.1 + g p₀.2 < θ := (Finset.mem_filter.mp hp₀).2
      refine ⟨θ - (f p₀.1 + g p₀.2), by linarith, fun a b hab => ?_⟩
      have hle := hp₀_min (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun a b hab => ?_⟩
      exact absurd ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩ hne
  rcases hδ with ⟨δ, hδ_pos, hδ_gap⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (3 / δ)
  have hMδ : (3 : ℝ) < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hM
  let F : α → ℤ := fun a => ⌈(M : ℝ) * f a⌉
  let G : β → ℤ := fun b => ⌈(M : ℝ) * g b⌉
  let Θ : ℤ := ⌈(M : ℝ) * θ⌉
  refine ⟨F, G, Θ, fun a b => decide_eq_decide.mpr ⟨fun hle => ?_, fun hle => ?_⟩⟩
  · by_contra! hlt
    have hgap := hδ_gap a b hlt
    have hFa : (F a : ℝ) < (M : ℝ) * f a + 1 := Int.ceil_lt_add_one _
    have hGb : (G b : ℝ) < (M : ℝ) * g b + 1 := Int.ceil_lt_add_one _
    have hΘ : (M : ℝ) * θ ≤ (Θ : ℝ) := Int.le_ceil _
    have hleR : (Θ : ℝ) ≤ (F a : ℝ) + (G b : ℝ) := by exact_mod_cast hle
    nlinarith
  · have hFa : (M : ℝ) * f a ≤ (F a : ℝ) := Int.le_ceil _
    have hGb : (M : ℝ) * g b ≤ (G b : ℝ) := Int.le_ceil _
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hmul : (M : ℝ) * θ ≤ (M : ℝ) * (f a + g b) := mul_le_mul_of_nonneg_left hle hMnn
    have hsum : (M : ℝ) * θ ≤ ((F a + G b : ℤ) : ℝ) := by push_cast; linarith
    exact Int.ceil_le.mpr hsum

/-- Exact rounding of ANY real-weight `RealLTF n` to an equivalent integer-weight `evalLTF`
that PRESERVES zero weights (`g.w i = 0 → w i = 0`, hence `supp(w) ⊆ supp(g)`). -/
theorem realLTF_to_intLTF {n : ℕ} (g : RealLTF n) :
    ∃ (w : Fin n → ℤ) (θ : ℤ),
      (∀ i : Fin n, g.w i = 0 → w i = 0) ∧
      ∀ x : Cube n, evalLTF w θ x = g.eval x := by
  classical
  let S : Finset (Cube n) := Finset.univ.filter fun x => linSum g.w x < g.θ
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ x : Cube n, linSum g.w x < g.θ → linSum g.w x + δ ≤ g.θ := by
    by_cases hne : S.Nonempty
    · obtain ⟨x₀, hx₀, hx₀_min⟩ := Finset.exists_min_image S (fun x => g.θ - linSum g.w x) hne
      have hlt : linSum g.w x₀ < g.θ := (Finset.mem_filter.mp hx₀).2
      refine ⟨g.θ - linSum g.w x₀, by linarith, fun x hx => ?_⟩
      have hle := hx₀_min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
      exact absurd ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩ hne
  rcases hδ with ⟨δ, hδ_pos, hδ_gap⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (((n : ℝ) + 2) / δ)
  have hMδ : (n : ℝ) + 2 < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hM
  let w : Fin n → ℤ := fun i => ⌈(M : ℝ) * g.w i⌉
  let θ : ℤ := ⌈(M : ℝ) * g.θ⌉
  refine ⟨w, θ, fun i hi => by simp [w, hi], fun x => ?_⟩
  unfold evalLTF RealLTF.eval
  refine decide_eq_decide.mpr ⟨fun hle => ?_, fun hle => ?_⟩
  · by_contra! hlt
    have hgap := hδ_gap x hlt
    have hθ : (M : ℝ) * g.θ ≤ (θ : ℝ) := Int.le_ceil _
    have hleR : (θ : ℝ) ≤ ∑ i : Fin n, if x i then (w i : ℝ) else 0 := by
      have hcast : ((∑ i : Fin n, if x i then w i else 0 : ℤ) : ℝ) =
          ∑ i : Fin n, if x i then (w i : ℝ) else 0 := by
        rw [Int.cast_sum]; refine Finset.sum_congr rfl fun i _ => by cases x i <;> simp
      rw [← hcast]; exact_mod_cast hle
    have hsum_ub : (∑ i : Fin n, if x i then (w i : ℝ) else 0) ≤
        (M : ℝ) * linSum g.w x + (n : ℝ) := by
      calc (∑ i : Fin n, if x i then (w i : ℝ) else 0)
          ≤ ∑ i : Fin n, ((if x i then (M : ℝ) * g.w i else 0) + 1) := by
            refine Finset.sum_le_sum fun i _ => ?_
            cases x i
            · simp
            · simp only [↓reduceIte]; exact (Int.ceil_lt_add_one _).le
        _ = (∑ i : Fin n, if x i then (M : ℝ) * g.w i else 0) + (n : ℝ) := by
            rw [Finset.sum_add_distrib]; simp
        _ = (M : ℝ) * linSum g.w x + (n : ℝ) := by
            congr 1; unfold linSum; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by cases x i <;> simp
    nlinarith
  · have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hmul : (M : ℝ) * g.θ ≤ (M : ℝ) * linSum g.w x := mul_le_mul_of_nonneg_left hle hMnn
    have hsum_lb : (M : ℝ) * linSum g.w x ≤ ((∑ i : Fin n, if x i then w i else 0 : ℤ) : ℝ) := by
      rw [Int.cast_sum]; unfold linSum; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      cases x i
      · simp
      · simp only [↓reduceIte]; exact Int.le_ceil _
    exact Int.ceil_le.mpr (hmul.trans hsum_lb)

/-- Real-valued upgrade of `PTFFloor.secp256k1_all_bits_ne_one_uncompressed_requires_xy_interaction`:
for EVERY private-key bit `j ≠ 1` (`255/256` bits!), NO real separable threshold function
`decide (θ ≤ P_x(x_bits) + P_y(y_bits))` computes `k.testBit j.val` on `Icc 1 (n - 1)`. -/
theorem secp256k1_all_bits_ne_one_uncompressed_requires_xy_interaction_real
    (j : Fin 256) (hj : j.val ≠ 1) (P_x P_y : Cube 256 → ℝ) (θ : ℝ) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decide (θ ≤ P_x (uncompressedXBits (k • Secp256k1.gen)) +
        P_y (uncompressedYBits (k • Secp256k1.gen))) = k.testBit j.val := by
  intro hcomp
  obtain ⟨Fx, Fy, Θ, hround⟩ := real_separable_to_int_separable P_x P_y θ
  refine secp256k1_all_bits_ne_one_uncompressed_requires_xy_interaction j hj Fx Fy Θ fun k hk => ?_
  rw [hround, hcomp k hk]

/-- Real-valued upgrade of `PTFFloor.secp256k1_all_bits_ne_one_compressed_requires_sign_x_interaction`:
for EVERY private-key bit `j ≠ 1` (`255/256` bits!), NO real additive-sign threshold function
`decide (θ ≤ P₀(x_bits) + w_sign * y_parity)` computes `k.testBit j.val` on `Icc 1 (n - 1)`. -/
theorem secp256k1_all_bits_ne_one_compressed_requires_sign_x_interaction_real
    (j : Fin 256) (hj : j.val ≠ 1) (P₀ : Cube 256 → ℝ) (w_sign θ : ℝ) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decide (θ ≤ P₀ (compressedXBits k) + (if compressedSignBit k then w_sign else 0)) =
        k.testBit j.val := by
  intro hcomp
  obtain ⟨F₀, Fs, Θ, hround⟩ :=
    real_separable_to_int_separable P₀ (fun b : Bool => if b then w_sign else 0) θ
  refine secp256k1_all_bits_ne_one_compressed_requires_sign_x_interaction j hj
    (fun xb => F₀ xb + Fs false) (Fs true - Fs false) Θ fun k hk => ?_
  have h1 := hround (compressedXBits k) (compressedSignBit k)
  have h2 : F₀ (compressedXBits k) + Fs false + (if compressedSignBit k then Fs true - Fs false else 0) =
      F₀ (compressedXBits k) + Fs (compressedSignBit k) := by
    cases compressedSignBit k <;> simp
  rw [h2, h1, hcomp k hk]

/-- Real-weight upgrade of `secp256k1_lsb_thrOfLTF_maxFanIn_ge_3`: EVERY arbitrary real-weight
`Depth2ThrCircuit 257 s` (ANY width `s`) computing `secp256k1` `lsb(k)` on `Icc 1 (n - 1)` MUST
have `3 ≤ C.maxFanIn`! -/
theorem secp256k1_lsb_realDepth2Thr_maxFanIn_ge_3 {s : ℕ} (C : Depth2ThrCircuit 257 s)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      C.eval (encodeCompressedSecp k) = decide (k % 2 = 1)) :
    3 ≤ C.maxFanIn := by
  classical
  choose wBot θBot hsuppBot hevalBot using fun m : Fin s => realLTF_to_intLTF (C.bottom m)
  obtain ⟨wTop, θTop, _, hevalTop⟩ := realLTF_to_intLTF C.top
  have hcomp_int : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalLTF wTop θTop (fun m => evalLTF (wBot m) (θBot m) (encodeCompressedSecp k)) =
        decide (k % 2 = 1) := fun k hk => by
    have hinner : (fun m : Fin s => evalLTF (wBot m) (θBot m) (encodeCompressedSecp k)) =
        (fun m : Fin s => (C.bottom m).eval (encodeCompressedSecp k)) :=
      funext fun m => hevalBot m (encodeCompressedSecp k)
    rw [hinner, hevalTop]
    exact hcomp k hk
  obtain ⟨m, hm⟩ := secp256k1_lsb_thrOfLTF_maxFanIn_ge_3 wBot θBot wTop θTop hcomp_int
  have hfan_le : (RealLTF.ofInt (wBot m) (θBot m)).fanIn ≤ (C.bottom m).fanIn := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [RealLTF.support, RealLTF.ofInt, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, Int.cast_eq_zero] at hi ⊢
    intro h0; exact hi (hsuppBot m i h0)
  exact hm.trans (hfan_le.trans
    (Finset.le_sup (f := fun m : Fin s => (C.bottom m).fanIn) (Finset.mem_univ m)))

/-- Real-weight upgrade of `PTFDepth2AndDeg3.secp256k1_lsb_two_LTF_error_ge_5`: NO Boolean
combination `g : Bool → Bool → Bool` of two arbitrary real-weight `RealLTF 257`s computes
`secp256k1` `lsb(k)` on `Icc 1 (n - 1)`. -/
theorem secp256k1_lsb_two_realLTF_impossible (g : Bool → Bool → Bool)
    (L₁ L₂ : RealLTF 257) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      g (L₁.eval (encodeCompressedSecp k)) (L₂.eval (encodeCompressedSecp k)) =
        decide (k % 2 = 1) := by
  intro hcomp
  obtain ⟨w₁, θ₁, _, h₁⟩ := realLTF_to_intLTF L₁
  obtain ⟨w₂, θ₂, _, h₂⟩ := realLTF_to_intLTF L₂
  have herr := secp256k1_lsb_two_LTF_error_ge_5 g w₁ w₂ θ₁ θ₂
  have hempty : ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun k =>
      PTFBit1AndDepth2.evalTwoLTF g w₁ w₂ θ₁ θ₂ (encodeCompressedSecp k) ≠ decide (k % 2 = 1)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k hk
    push Not
    unfold PTFBit1AndDepth2.evalTwoLTF
    rw [h₁, h₂]
    exact hcomp k hk
  rw [hempty, Finset.card_empty] at herr
  omega

/-! ### 6.2 Multi-Output 1-Hidden-Layer Threshold Neural Networks (`HiddenLayerTC0`) & `TC0DAG m 2 k` Bridge -/

/-- A multi-output 1-hidden-layer threshold neural network (`THR ∘ THR`) with `m` Boolean inputs,
`h` hidden real-weight LTF neurons, and `k` output real-weight LTF neurons. -/
structure HiddenLayerTC0 (m h k : ℕ) where
  hidden : Fin h → RealLTF m
  output : Fin k → RealLTF h

/-- Hidden-layer activation vector `Φ(x) ∈ {0, 1}^h`. -/
noncomputable def HiddenLayerTC0.evalHidden {m h k : ℕ} (Net : HiddenLayerTC0 m h k) (x : Cube m) :
    Cube h :=
  fun i => (Net.hidden i).eval x

/-- Full `k`-bit output vector `Net(x) ∈ {0, 1}^k`. -/
noncomputable def HiddenLayerTC0.eval {m h k : ℕ} (Net : HiddenLayerTC0 m h k) (x : Cube m) :
    Cube k :=
  fun j => (Net.output j).eval (Net.evalHidden x)

/-- Total threshold neuron count `h + k` across hidden and output layers. -/
def HiddenLayerTC0.totalGates {m h k : ℕ} (_Net : HiddenLayerTC0 m h k) : ℕ :=
  h + k

/-- Total active Layer-1 (input → hidden) wires `∑ i : Fin h, |supp(hidden i)|`. -/
noncomputable def HiddenLayerTC0.layer1Wires {m h k : ℕ} (Net : HiddenLayerTC0 m h k) : ℕ :=
  ∑ i : Fin h, (Net.hidden i).fanIn

/-- Total active Layer-2 (hidden → output) wires `∑ j : Fin k, |supp(output j)|`. -/
noncomputable def HiddenLayerTC0.layer2Wires {m h k : ℕ} (Net : HiddenLayerTC0 m h k) : ℕ :=
  ∑ j : Fin k, (Net.output j).fanIn

/-- Total active wires across both layers (`layer1Wires + layer2Wires`). -/
noncomputable def HiddenLayerTC0.totalWires {m h k : ℕ} (Net : HiddenLayerTC0 m h k) : ℕ :=
  Net.layer1Wires + Net.layer2Wires

/-- Maximum fan-in of any Layer-1 hidden neuron. -/
noncomputable def HiddenLayerTC0.maxLayer1FanIn {m h k : ℕ} (Net : HiddenLayerTC0 m h k) : ℕ :=
  Finset.univ.sup fun i : Fin h => (Net.hidden i).fanIn

/-- Previous-layer width of any non-base `TC0DAG m (d + 1) k` (free-index `d` so iota reduction is definitional). -/
def tc0DAGPrevWidth {m d k : ℕ} : TC0DAG m (d + 1) k → ℕ
  | .layer (w := h) _ _ => h

/-- Hidden-layer width of a depth-2 `RangeAvoidance.TC0DAG m 2 k`. -/
abbrev tc0DAGDepth2HiddenWidth {m k : ℕ} (C : TC0DAG m 2 k) : ℕ :=
  tc0DAGPrevWidth C

/-- Raw Layer-1 literal wires of a depth-2 `RangeAvoidance.TC0DAG m 2 k`. -/
def tc0DAGDepth2Layer1Wires {m k : ℕ} : TC0DAG m 2 k → ℕ
  | .layer (.layer .base L1) _ => ∑ i, (L1.inputs i).length

/-- Raw Layer-2 hidden-to-output wires of a depth-2 `RangeAvoidance.TC0DAG m 2 k`. -/
def tc0DAGDepth2Layer2Wires {m k : ℕ} : TC0DAG m 2 k → ℕ
  | .layer _ L2 => ∑ j, (L2.inputs j).length

/-- Total raw wires across Layers 1 and 2 of a depth-2 `RangeAvoidance.TC0DAG m 2 k`. -/
def tc0DAGDepth2TotalWires {m k : ℕ} (C : TC0DAG m 2 k) : ℕ :=
  tc0DAGDepth2Layer1Wires C + tc0DAGDepth2Layer2Wires C

private theorem layerGateToRealLTF_fanIn_le {s m : ℕ} (L : TC0Layer s m) (g : Fin m) :
    (layerGateToRealLTF L g).fanIn ≤ (L.inputs g).length := by
  have hsub : (layerGateToRealLTF L g).support ⊆ ((L.inputs g).map Prod.fst).toFinset := by
    intro j hj
    rw [RealLTF.support, Finset.mem_filter] at hj
    rw [List.mem_toFinset, List.mem_map]
    by_contra hnone; push Not at hnone
    apply hj.2
    unfold layerGateToRealLTF
    refine List.sum_eq_zero fun z hz => ?_
    rw [List.mem_map] at hz
    rcases hz with ⟨⟨idx, wt⟩, hmem, rfl⟩
    have hne : idx ≠ j := hnone (idx, wt) hmem
    simp [hne]
  calc (layerGateToRealLTF L g).fanIn
      ≤ ((L.inputs g).map Prod.fst).toFinset.card := Finset.card_le_card hsub
    _ ≤ ((L.inputs g).map Prod.fst).length := List.toFinset_card_le _
    _ = (L.inputs g).length := List.length_map _

/-- **Exact Lossless Bridge From `RangeAvoidance.TC0DAG m 2 k` to `HiddenLayerTC0`:**
Every multi-output depth-2 `TC⁰` DAG compiles losslessly to a `HiddenLayerTC0` with exact same
hidden width, exact same total gate count (`C.size`), and no increase in Layer-1, Layer-2, or
total wire count. -/
theorem tc0DAG_depth2_to_hiddenLayerTC0 {m k : ℕ} :
    ∀ (C : TC0DAG m 2 k),
      ∃ Net : HiddenLayerTC0 m (tc0DAGDepth2HiddenWidth C) k,
        Net.totalGates = C.size ∧
        Net.layer1Wires ≤ tc0DAGDepth2Layer1Wires C ∧
        Net.layer2Wires ≤ tc0DAGDepth2Layer2Wires C ∧
        Net.totalWires ≤ tc0DAGDepth2TotalWires C ∧
        ∀ (x : Cube m) (j : Fin k), Net.eval x j = C.evalWire x j
  | .layer (.layer .base L1) L2 => by
      let Net : HiddenLayerTC0 m _ k :=
        { hidden := fun i =>
            { w := fun idx => (baseListWeight (L1.inputs i) idx : ℝ)
              θ := ((L1.threshold i - baseListConst (L1.inputs i) : ℤ) : ℝ) }
          output := fun j => layerGateToRealLTF L2 j }
      have hL1_eval : ∀ (x : Cube m) (i : Fin _),
          (Net.hidden i).eval x = L1.eval (TC0DAG.base.evalWire x) i := by
        intro x i
        unfold RealLTF.eval TC0Layer.eval linSum Net
        dsimp only
        rw [weightedSum_base_eq]
        have hsum : (∑ idx : Fin m, if x idx then (baseListWeight (L1.inputs i) idx : ℝ) else 0) =
            ((∑ idx : Fin m, if x idx then baseListWeight (L1.inputs i) idx else 0 : ℤ) : ℝ) := by
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun idx _ => by cases x idx <;> simp
        rw [hsum]
        refine decide_eq_decide.mpr ?_
        constructor <;> intro h
        · have hint : L1.threshold i - baseListConst (L1.inputs i) ≤
              ∑ idx : Fin m, if x idx then baseListWeight (L1.inputs i) idx else 0 :=
            Int.cast_le.mp h
          omega
        · exact Int.cast_le.mpr (by omega)
      have hW1 : Net.layer1Wires ≤ ∑ i, (L1.inputs i).length :=
        Finset.sum_le_sum fun i _ => baseListWeight_support_card_le (L1.inputs i)
      have hW2 : Net.layer2Wires ≤ ∑ j, (L2.inputs j).length :=
        Finset.sum_le_sum fun j _ => layerGateToRealLTF_fanIn_le L2 j
      refine ⟨Net, ?_, hW1, hW2, Nat.add_le_add hW1 hW2, fun x j => ?_⟩
      · simp [HiddenLayerTC0.totalGates, TC0DAG.size, tc0DAGDepth2HiddenWidth, tc0DAGPrevWidth]
      · change (layerGateToRealLTF L2 j).eval (fun i => (Net.hidden i).eval x) =
            L2.eval (fun i => L1.eval (TC0DAG.base.evalWire x) i) j
        rw [funext (hL1_eval x)]
        exact layerGateToRealLTF_eval L2 j _

/-! ### 6.3 Information-Capacity Hidden-Width & Hyperplane-Arrangement Bottleneck Blowup Floors -/

/-- **Exact `secp256k1` ECDLP Hidden-Layer Information Capacity (`256 ≤ h`):**
ANY `h` hidden Boolean features `Φ : Cube 513 → Cube h` followed by an ARBITRARY unbounded readout
`R : Cube h → Cube 256` solving exact `secp256k1` ECDLP (`ZMod n`) MUST have `256 ≤ h`! -/
theorem secp256k1_exact_hiddenLayer_width_ge_256 {h : ℕ}
    (Φ : Cube 513 → Cube h) (R : Cube h → Cube 256)
    (hsol : ∀ x : ZMod Secp256k1.n,
      (decodeNat (R (Φ (encodeSecpPoint (x • Secp256k1.gen)))) : ZMod Secp256k1.n) = x) :
    256 ≤ h := by
  have hinj : Function.Injective (fun x : ZMod Secp256k1.n => Φ (encodeSecpPoint (x • Secp256k1.gen))) := by
    intro x y hxy
    dsimp only at hxy
    have h1 := hsol x
    have h2 := hsol y
    rw [hxy] at h1
    exact h1.symm.trans h2
  have hcard : Fintype.card (ZMod Secp256k1.n) ≤ Fintype.card (Cube h) :=
    Fintype.card_le_of_injective _ hinj
  rw [ZMod.card, card_cube] at hcard
  have hgt : 2 ^ 255 < Secp256k1.n := by decide
  by_contra! hlt
  have hle : 2 ^ h ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Probabilistic `secp256k1` ECDLP Hidden-Layer Width Floor (`256 - k ≤ h`):**
Even if `R ∘ Φ` only recovers `x` on a subset `S ⊆ ZMod n` of density `≥ 2^(-k)`
(`Secp256k1.n ≤ 2 ^ k * S.card`), it STILL requires `256 - k ≤ h` hidden neurons! -/
theorem secp256k1_prob_hiddenLayer_width_ge {h k : ℕ}
    (Φ : Cube 513 → Cube h) (R : Cube h → Cube 256)
    (S : Finset (ZMod Secp256k1.n))
    (hsol : ∀ x ∈ S,
      (decodeNat (R (Φ (encodeSecpPoint (x • Secp256k1.gen)))) : ZMod Secp256k1.n) = x)
    (hdens : Secp256k1.n ≤ 2 ^ k * S.card) :
    256 - k ≤ h := by
  classical
  have hinj : Set.InjOn (fun x : ZMod Secp256k1.n => Φ (encodeSecpPoint (x • Secp256k1.gen))) (S : Set _) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have h1 := hsol x hx
    have h2 := hsol y hy
    rw [hxy] at h1
    exact h1.symm.trans h2
  have hcard : S.card ≤ 2 ^ h := by
    calc S.card
        = (S.image fun x => Φ (encodeSecpPoint (x • Secp256k1.gen))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Cube h)).card := Finset.card_le_univ _
      _ = 2 ^ h := by rw [Finset.card_univ, card_cube]
  have hgt : 2 ^ 255 < Secp256k1.n := by decide
  have hbound : 2 ^ 255 < 2 ^ (k + h) := by
    rw [pow_add]
    calc 2 ^ 255 < Secp256k1.n := hgt
      _ ≤ 2 ^ k * S.card := hdens
      _ ≤ 2 ^ k * 2 ^ h := Nat.mul_le_mul_left _ hcard
  by_contra! hlt
  have hle : 2 ^ (k + h) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Concrete `50%`-accuracy corollary: recovering `secp256k1` ECDLP on half of all scalars still
forces **`255 ≤ h`** hidden neurons! -/
theorem secp256k1_half_prob_hiddenLayer_width_ge_255 {h : ℕ}
    (Φ : Cube 513 → Cube h) (R : Cube h → Cube 256)
    (S : Finset (ZMod Secp256k1.n))
    (hsol : ∀ x ∈ S,
      (decodeNat (R (Φ (encodeSecpPoint (x • Secp256k1.gen)))) : ZMod Secp256k1.n) = x)
    (hhalf : Secp256k1.n ≤ 2 * S.card) :
    255 ≤ h :=
  secp256k1_prob_hiddenLayer_width_ge (k := 1) Φ R S hsol (by simpa using hhalf)

/-- **Compressed 257-Bit Exact `secp256k1` ECDLP Hidden-Layer Width Floor (`256 ≤ h`):** -/
theorem secp256k1_compressed_exact_hiddenLayer_width_ge_256 {h : ℕ}
    (Φ : Cube 257 → Cube h) (R : Cube h → Cube 256)
    (hsol : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decodeNat (R (Φ (encodeCompressedSecp k))) = k) :
    256 ≤ h := by
  classical
  have hinj : Set.InjOn (fun k => Φ (encodeCompressedSecp k)) (Finset.Icc 1 (Secp256k1.n - 1) : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have h1 := hsol a ha
    have h2 := hsol b hb
    rw [hab] at h1
    exact h1.symm.trans h2
  have hcard : (Finset.Icc 1 (Secp256k1.n - 1)).card ≤ 2 ^ h := by
    calc (Finset.Icc 1 (Secp256k1.n - 1)).card
        = ((Finset.Icc 1 (Secp256k1.n - 1)).image fun k => Φ (encodeCompressedSecp k)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Cube h)).card := Finset.card_le_univ _
      _ = 2 ^ h := by rw [Finset.card_univ, card_cube]
  have hgt : 2 ^ 255 < (Finset.Icc 1 (Secp256k1.n - 1)).card := by
    rw [Nat.card_Icc]
    decide
  by_contra! hlt
  have hle : 2 ^ h ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Feature-Bottleneck Hyperplane-Arrangement Width Blowup (`ltf_layer_range_card_le`):**
If `h` hidden LTF neurons act on ANY `d`-dimensional real feature embedding
`φ : Secp256k1.Subgroup → Fin d → ℝ` (arbitrary real features of the public key!) and an arbitrary
unbounded readout `R : Cube h → Cube 256` solves exact `secp256k1` ECDLP, then the hidden layer's
sign-pattern count MUST cover all `Secp256k1.n` keys:
`Secp256k1.n ≤ ∑ k ∈ Iic (d + 1), C(h, k) ≤ (h + 1)^(d + 1)`! -/
theorem secp256k1_bottleneck_hiddenLayer_card_ge {d h : ℕ}
    (φ : Secp256k1.Subgroup → Fin d → ℝ)
    (w : Fin h → Fin d → ℝ) (θ : Fin h → ℝ)
    (R : Cube h → Cube 256)
    (hsol : ∀ x : ZMod Secp256k1.n,
      (decodeNat (R (fun i => evalFeatureRealLTF φ (w i) (θ i) (x • Secp256k1.gen))) :
        ZMod Secp256k1.n) = x) :
    Secp256k1.n ≤ (∑ k ∈ Finset.Iic (d + 1), Nat.choose h k) ∧
      Secp256k1.n ≤ (h + 1) ^ (d + 1) := by
  classical
  let feat : Secp256k1.Subgroup → Cube h := fun P i => evalFeatureRealLTF φ (w i) (θ i) P
  have hinj : Function.Injective (fun x : ZMod Secp256k1.n => feat (x • Secp256k1.gen)) := by
    intro x y hxy
    dsimp only at hxy
    have h1 := hsol x
    have h2 := hsol y
    change (decodeNat (R (feat (x • Secp256k1.gen))) : ZMod Secp256k1.n) = x at h1
    change (decodeNat (R (feat (y • Secp256k1.gen))) : ZMod Secp256k1.n) = y at h2
    rw [hxy] at h1
    exact h1.symm.trans h2
  have hn_le : Secp256k1.n ≤ featureLayerRangeCard (Finset.univ : Finset Secp256k1.Subgroup) φ w θ := by
    have hsub : (Finset.univ.image fun x : ZMod Secp256k1.n => feat (x • Secp256k1.gen)) ⊆
        Finset.univ.image feat := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
      exact Finset.mem_image.mpr ⟨x • Secp256k1.gen, Finset.mem_univ _, rfl⟩
    calc Secp256k1.n
        = (Finset.univ : Finset (ZMod Secp256k1.n)).card := by rw [Finset.card_univ, ZMod.card]
      _ = (Finset.univ.image fun x : ZMod Secp256k1.n => feat (x • Secp256k1.gen)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.image feat).card := Finset.card_le_card hsub
      _ = featureLayerRangeCard (Finset.univ : Finset Secp256k1.Subgroup) φ w θ := rfl
  have hcap := ltf_layer_range_card_le (Finset.univ : Finset Secp256k1.Subgroup) φ w θ
  exact ⟨hn_le.trans hcap.1, hn_le.trans hcap.2.1⟩

/-- Concrete bottleneck blowup at `d = 16` real features: **`32,768 ≤ h`** hidden LTF neurons! -/
theorem secp256k1_bottleneck_d16_hidden_ge_32768 {h : ℕ}
    (φ : Secp256k1.Subgroup → Fin 16 → ℝ) (w : Fin h → Fin 16 → ℝ) (θ : Fin h → ℝ)
    (R : Cube h → Cube 256)
    (hsol : ∀ x : ZMod Secp256k1.n,
      (decodeNat (R (fun i => evalFeatureRealLTF φ (w i) (θ i) (x • Secp256k1.gen))) :
        ZMod Secp256k1.n) = x) :
    32768 ≤ h := by
  have hb : Secp256k1.n ≤ (h + 1) ^ 17 := (secp256k1_bottleneck_hiddenLayer_card_ge φ w θ R hsol).2
  by_contra! hlt
  have hpow : (h + 1) ^ 17 ≤ 32768 ^ 17 := Nat.pow_le_pow_left (by omega) 17
  have h32 : 32768 ^ 17 < Secp256k1.n := by decide
  omega

/-- Concrete bottleneck blowup at `d = 8` real features: **`268,435,456 ≤ h`** (`2^28`) hidden LTF neurons! -/
theorem secp256k1_bottleneck_d8_hidden_ge_268435456 {h : ℕ}
    (φ : Secp256k1.Subgroup → Fin 8 → ℝ) (w : Fin h → Fin 8 → ℝ) (θ : Fin h → ℝ)
    (R : Cube h → Cube 256)
    (hsol : ∀ x : ZMod Secp256k1.n,
      (decodeNat (R (fun i => evalFeatureRealLTF φ (w i) (θ i) (x • Secp256k1.gen))) :
        ZMod Secp256k1.n) = x) :
    268435456 ≤ h := by
  have hb : Secp256k1.n ≤ (h + 1) ^ 9 := (secp256k1_bottleneck_hiddenLayer_card_ge φ w θ R hsol).2
  by_contra! hlt
  have hpow : (h + 1) ^ 9 ≤ 268435456 ^ 9 := Nat.pow_le_pow_left (by omega) 9
  have h28 : 268435456 ^ 9 < Secp256k1.n := by decide
  omega

/-- Concrete bottleneck blowup at `d = 4` real features: **`2^51 ≤ h`** hidden LTF neurons! -/
theorem secp256k1_bottleneck_d4_hidden_ge_2pow51 {h : ℕ}
    (φ : Secp256k1.Subgroup → Fin 4 → ℝ) (w : Fin h → Fin 4 → ℝ) (θ : Fin h → ℝ)
    (R : Cube h → Cube 256)
    (hsol : ∀ x : ZMod Secp256k1.n,
      (decodeNat (R (fun i => evalFeatureRealLTF φ (w i) (θ i) (x • Secp256k1.gen))) :
        ZMod Secp256k1.n) = x) :
    2 ^ 51 ≤ h := by
  have hb : Secp256k1.n ≤ (h + 1) ^ 5 := (secp256k1_bottleneck_hiddenLayer_card_ge φ w θ R hsol).2
  by_contra! hlt
  have hpow : (h + 1) ^ 5 ≤ (2 ^ 51) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h51 : (2 ^ 51) ^ 5 < Secp256k1.n := by decide
  omega

/-! ### 6.4 Full 1-Hidden-Layer `THR ∘ THR` (`HiddenLayerTC0` & `TC0DAG`) Wire, Fan-In, & Mandatory `(x, y)`-Mixing Floors -/

/-- Output bit `j` of an uncompressed 513-bit 1-hidden-layer network connects to at least one
hidden neuron that genuinely mixes both `x`-coordinate (`1..256`) and `y`-coordinate (`257..512`)
input bits. -/
def HiddenLayerTC0.HasXYMixingHidden {h : ℕ} (Net : HiddenLayerTC0 513 h 256) (j : Fin 256) : Prop :=
  ∃ i ∈ (Net.output j).support,
    (∃ a : Fin 256, (Net.hidden i).w ⟨a.val + 1, by omega⟩ ≠ 0) ∧
    (∃ b : Fin 256, (Net.hidden i).w ⟨b.val + 257, by omega⟩ ≠ 0)

/-- Output bit `j` of a compressed 257-bit 1-hidden-layer network connects to at least one hidden
neuron that genuinely mixes both `x`-coordinate (`0..255`) and `y`-parity sign (`256`) bits. -/
def HiddenLayerTC0.HasSignXMixingHidden {h : ℕ} (Net : HiddenLayerTC0 257 h 256) (j : Fin 256) : Prop :=
  ∃ i ∈ (Net.output j).support,
    (∃ a : Fin 256, (Net.hidden i).w ⟨a.val, by omega⟩ ≠ 0) ∧
    (Net.hidden i).w ⟨256, by decide⟩ ≠ 0

private theorem decodeNat_testBit_eq {w : ℕ} (y : Cube w) (j : Fin w) :
    (decodeNat y).testBit j.val = y j :=
  congrFun ((finPowEquivBits w).apply_symm_apply y) j

private theorem encodeSecpPoint_nsmul_bit0 {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Secp256k1.n) :
    encodeSecpPoint (k • Secp256k1.gen) ⟨0, by decide⟩ = true := by
  have hne : (k • Secp256k1.gen).1 ≠ 0 := by
    intro h0
    have hsub : k • Secp256k1.gen = 0 := Subtype.ext h0
    have hkz : ((k : ZMod Secp256k1.n) • Secp256k1.gen) = (0 : ZMod Secp256k1.n) • Secp256k1.gen := by
      rw [Secp256k1.zmod_smul_def, ZMod.val_natCast_of_lt hkn, hsub, zero_smul]
    have hzero : (k : ZMod Secp256k1.n) = 0 := Secp256k1.smul_gen_bijective.1 hkz
    have hval := congrArg ZMod.val hzero
    rw [ZMod.val_natCast_of_lt hkn, ZMod.val_zero] at hval
    omega
  unfold encodeSecpPoint encodeAffinePoint
  cases hpt : (k • Secp256k1.gen).1 with
  | zero => exact absurd hpt hne
  | some x y hns => simp

private theorem sum_fin513_split_real (f : Fin 513 → ℝ) :
    (∑ i : Fin 513, f i) =
      f ⟨0, by decide⟩ +
        (∑ a : Fin 256, f ⟨a.val + 1, by omega⟩) +
        (∑ b : Fin 256, f ⟨b.val + 257, by omega⟩) := by
  rw [Fin.sum_univ_succ]
  have h2 : (∑ j : Fin 512, f j.succ) =
      (∑ a : Fin 256, f ⟨a.val + 1, by omega⟩) +
        (∑ b : Fin 256, f ⟨b.val + 257, by omega⟩) := by
    have hsplit := Fin.sum_univ_add (a := 256) (b := 256)
      (fun j : Fin (256 + 256) => f ⟨j.val + 1, by omega⟩)
    change (∑ j : Fin (256 + 256), f ⟨j.val + 1, by omega⟩) = _
    rw [hsplit]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun b _ => ?_)
    congr 1; ext; simp [Fin.natAdd]; omega
  rw [h2, add_assoc]
  rfl

/-- Helper: every single `RealLTF 513` is separable in `(x, y)` on `Icc 1 (n - 1)`, so it CANNOT
compute `k.testBit j.val` for any `j ≠ 1`. -/
private theorem secp256k1_all_bits_ne_one_uncompressed_not_realLTF (j : Fin 256) (hj : j.val ≠ 1)
    (g : RealLTF 513) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      g.eval (encodeSecpPoint (k • Secp256k1.gen)) = k.testBit j.val := by
  classical
  intro hcomp
  have hn1 : 1 < Secp256k1.n := by decide
  refine secp256k1_all_bits_ne_one_uncompressed_requires_xy_interaction_real j hj
    (fun xb => g.w ⟨0, by decide⟩ + ∑ a : Fin 256, if xb a then g.w ⟨a.val + 1, by omega⟩ else 0)
    (fun yb => ∑ b : Fin 256, if yb b then g.w ⟨b.val + 257, by omega⟩ else 0) g.θ fun k hk => ?_
  have hki := Finset.mem_Icc.mp hk
  have hbit0 := encodeSecpPoint_nsmul_bit0 hki.1 (by omega)
  rw [← hcomp k hk]
  unfold RealLTF.eval linSum
  rw [sum_fin513_split_real, hbit0]
  simp only [uncompressedXBits, uncompressedYBits, ↓reduceIte]
  exact decide_eq_decide.mpr Iff.rfl

/-- Helper: a `RealLTF h` of fan-in `≤ 1` applied to `h` `RealLTF m`s collapses to a single
`RealLTF m` (constant, `H_i`, or `!H_i`). -/
private theorem fanIn_le_one_comp_realLTF {m h : ℕ} (H : Fin h → RealLTF m) (O : RealLTF h)
    (hfan : O.fanIn ≤ 1) :
    ∃ L : RealLTF m, ∀ x : Cube m, O.eval (fun i => (H i).eval x) = L.eval x := by
  classical
  by_cases hh0 : h = 0
  · subst hh0
    refine ⟨{ w := fun _ => 0, θ := O.θ }, fun x => ?_⟩
    unfold RealLTF.eval linSum
    simp
  · have : Nonempty (Fin h) := ⟨⟨0, Nat.pos_of_ne_zero hh0⟩⟩
    have hcard : O.support.card ≤ 1 := hfan
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨i₀, hsub⟩
    have hOeval : ∀ x : Cube m,
        O.eval (fun i => (H i).eval x) =
          decide (O.θ ≤ if (H i₀).eval x then O.w i₀ else 0) := by
      intro x
      unfold RealLTF.eval linSum
      refine decide_eq_decide.mpr (iff_of_eq (congrArg (O.θ ≤ ·) ?_))
      rw [Finset.sum_eq_single i₀]
      · intro i _ hne
        have h0 : O.w i = 0 := by
          by_contra hnz
          have hmem : i ∈ O.support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
          exact hne (Finset.mem_singleton.mp (hsub hmem))
        simp [h0]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    by_cases hT : O.θ ≤ O.w i₀
    · by_cases hF : O.θ ≤ 0
      · refine ⟨{ w := fun _ => 0, θ := 0 }, fun x => ?_⟩
        rw [hOeval x]
        cases (H i₀).eval x <;> simp [RealLTF.eval, linSum, hT, hF]
      · refine ⟨H i₀, fun x => ?_⟩
        rw [hOeval x]
        cases (H i₀).eval x <;> simp [hT, hF]
    · by_cases hF : O.θ ≤ 0
      · let negSet : Finset (Cube m) := Finset.univ.filter fun x => linSum (H i₀).w x < (H i₀).θ
        have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ x : Cube m, linSum (H i₀).w x < (H i₀).θ →
            linSum (H i₀).w x + δ ≤ (H i₀).θ := by
          by_cases hne : negSet.Nonempty
          · obtain ⟨x₀, hx₀, hx₀_min⟩ :=
              Finset.exists_min_image negSet (fun x => (H i₀).θ - linSum (H i₀).w x) hne
            have hlt : linSum (H i₀).w x₀ < (H i₀).θ := (Finset.mem_filter.mp hx₀).2
            refine ⟨(H i₀).θ - linSum (H i₀).w x₀, by linarith, fun x hx => ?_⟩
            have hle := hx₀_min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
            linarith
          · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
            exact absurd ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩ hne
        rcases hδ with ⟨δ, hδ_pos, hδ_gap⟩
        refine ⟨{ w := fun k => -((H i₀).w k), θ := δ - (H i₀).θ }, fun x => ?_⟩
        rw [hOeval x]
        have hneg_sum : linSum (fun k => -((H i₀).w k)) x = -linSum (H i₀).w x := by
          unfold linSum; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by cases x k <;> simp
        cases hb : (H i₀).eval x
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true hF]
          have hlt : linSum (H i₀).w x < (H i₀).θ := lt_of_not_ge (of_decide_eq_false hb)
          have hgap := hδ_gap x hlt
          unfold RealLTF.eval; rw [hneg_sum]
          exact (decide_eq_true (by linarith)).symm
        · simp only [↓reduceIte, decide_eq_false hT]
          have hge : (H i₀).θ ≤ linSum (H i₀).w x := of_decide_eq_true hb
          unfold RealLTF.eval; rw [hneg_sum]
          exact (decide_eq_false (by linarith)).symm
      · refine ⟨{ w := fun _ => 0, θ := 1 }, fun x => ?_⟩
        rw [hOeval x]
        cases (H i₀).eval x <;> simp [RealLTF.eval, linSum, hT, hF]

/-- **Full Uncompressed 513-Bit Exact `secp256k1` ECDLP 1-Hidden-Layer `THR ∘ THR` Floors:**
For EVERY arbitrary real-weight `Net : HiddenLayerTC0 513 h 256` solving canonical exact
`secp256k1` ECDLP on `Icc 1 (n - 1)`:
1. **`256 ≤ h`** hidden neurons and **`512 ≤ Net.totalGates`** total threshold neurons;
2. Every output bit `j ≠ 1` (`255/256` bits!) MUST connect to at least one `(x, y)`-mixing hidden
   neuron (`Net.HasXYMixingHidden j`) AND have **`2 ≤ (Net.output j).fanIn`**;
3. **`257 ≤ Net.layer1Wires`**, **`511 ≤ Net.layer2Wires`**, and **`768 ≤ Net.totalWires`**! -/
theorem secp256k1_exact_uncompressed_hiddenLayer_floors {h : ℕ}
    (Net : HiddenLayerTC0 513 h 256)
    (hsol : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decodeNat (Net.eval (encodeSecpPoint (k • Secp256k1.gen))) = k) :
    256 ≤ h ∧
    512 ≤ Net.totalGates ∧
    (∀ j : Fin 256, j.val ≠ 1 → Net.HasXYMixingHidden j) ∧
    (∀ j : Fin 256, j.val ≠ 1 → 2 ≤ (Net.output j).fanIn) ∧
    257 ≤ Net.layer1Wires ∧
    511 ≤ Net.layer2Wires ∧
    768 ≤ Net.totalWires := by
  classical
  have hbit : ∀ (j : Fin 256), ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      Net.eval (encodeSecpPoint (k • Secp256k1.gen)) j = k.testBit j.val := by
    intro j k hk
    rw [← decodeNat_testBit_eq (Net.eval (encodeSecpPoint (k • Secp256k1.gen))) j, hsol k hk]
  -- Active (non-zero fan-in) hidden neurons must be at least 256 by information capacity.
  let A : Finset (Fin h) := Finset.univ.filter fun i : Fin h => 1 ≤ (Net.hidden i).fanIn
  have hA_card : 256 ≤ A.card := by
    let proj : Finset (Fin h) → Cube h → ({i : Fin h // i ∈ A} → Bool) := fun _ v i => v i.1
    have hconst_off : ∀ i : Fin h, i ∉ A → ∀ x y : Cube 513,
        (Net.hidden i).eval x = (Net.hidden i).eval y := by
      intro i hi x y
      have h0 : (Net.hidden i).fanIn = 0 := by
        have : ¬ 1 ≤ (Net.hidden i).fanIn := fun h1 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        omega
      have hemp : (Net.hidden i).support = ∅ := Finset.card_eq_zero.mp h0
      exact (Net.hidden i).eval_eq_of_agree_support fun idx hmem => by rw [hemp] at hmem; simp at hmem
    have hinj : Set.InjOn
        (fun k => fun i : {i : Fin h // i ∈ A} => (Net.hidden i.1).eval (encodeSecpPoint (k • Secp256k1.gen)))
        (Finset.Icc 1 (Secp256k1.n - 1) : Set ℕ) := by
      intro a ha b hb hab
      have hH : Net.evalHidden (encodeSecpPoint (a • Secp256k1.gen)) =
          Net.evalHidden (encodeSecpPoint (b • Secp256k1.gen)) := by
        funext i
        by_cases hi : i ∈ A
        · exact congrFun hab ⟨i, hi⟩
        · exact hconst_off i hi _ _
      have h1 := hsol a ha
      have h2 := hsol b hb
      unfold HiddenLayerTC0.eval at h1 h2
      rw [hH] at h1
      exact h1.symm.trans h2
    have hle : (Finset.Icc 1 (Secp256k1.n - 1)).card ≤ 2 ^ A.card := by
      calc (Finset.Icc 1 (Secp256k1.n - 1)).card
          = ((Finset.Icc 1 (Secp256k1.n - 1)).image fun k =>
              fun i : {i : Fin h // i ∈ A} => (Net.hidden i.1).eval (encodeSecpPoint (k • Secp256k1.gen))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset ({i : Fin h // i ∈ A} → Bool)).card := Finset.card_le_univ _
        _ = 2 ^ A.card := by simp [Fintype.card_pi]
    have hgt : 2 ^ 255 < (Finset.Icc 1 (Secp256k1.n - 1)).card := by rw [Nat.card_Icc]; decide
    by_contra! hlt
    have hpow : 2 ^ A.card ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hh256 : 256 ≤ h := hA_card.trans (by
    calc A.card ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_le_univ _
      _ = h := Finset.card_fin h)
  -- Mandatory `(x, y)`-mixing hidden neuron for every output bit `j ≠ 1`.
  have hmix : ∀ j : Fin 256, j.val ≠ 1 → Net.HasXYMixingHidden j := by
    intro j hj
    by_contra hno
    unfold HiddenLayerTC0.HasXYMixingHidden at hno
    push Not at hno
    have hn1 : 1 < Secp256k1.n := by decide
    -- Split `supp(output j)` into `x`-only hidden neurons (`w` zero on `257..512`) and `y`-only hidden neurons (`w` zero on `1..256`).
    let Sx : Finset (Fin h) := (Net.output j).support.filter fun i =>
      ∀ b : Fin 256, (Net.hidden i).w ⟨b.val + 257, by omega⟩ = 0
    let Sy : Finset (Fin h) := (Net.output j).support \ Sx
    have hdisj : Disjoint Sx Sy := disjoint_sdiff_self_right
    have hunion : Sx ∪ Sy = (Net.output j).support :=
      Finset.union_sdiff_of_subset fun i hi => (Finset.mem_filter.mp hi).1
    let fxOf (i : Fin h) (xb : Cube 256) : Bool :=
      decide ((Net.hidden i).θ ≤ (Net.hidden i).w ⟨0, by decide⟩ +
        ∑ a : Fin 256, if xb a then (Net.hidden i).w ⟨a.val + 1, by omega⟩ else 0)
    let fyOf (i : Fin h) (yb : Cube 256) : Bool :=
      decide ((Net.hidden i).θ ≤ (Net.hidden i).w ⟨0, by decide⟩ +
        ∑ b : Fin 256, if yb b then (Net.hidden i).w ⟨b.val + 257, by omega⟩ else 0)
    refine secp256k1_all_bits_ne_one_uncompressed_requires_xy_interaction_real j hj
      (fun xb => ∑ i ∈ Sx, if fxOf i xb then (Net.output j).w i else 0)
      (fun yb => ∑ i ∈ Sy, if fyOf i yb then (Net.output j).w i else 0)
      (Net.output j).θ fun k hk => ?_
    have hki := Finset.mem_Icc.mp hk
    have hbit0 := encodeSecpPoint_nsmul_bit0 hki.1 (by omega)
    rw [← hbit j k hk]
    change decide ((Net.output j).θ ≤
        (∑ i ∈ Sx, if fxOf i (uncompressedXBits (k • Secp256k1.gen)) then (Net.output j).w i else 0) +
        (∑ i ∈ Sy, if fyOf i (uncompressedYBits (k • Secp256k1.gen)) then (Net.output j).w i else 0)) =
      decide ((Net.output j).θ ≤
        ∑ i : Fin h, if (Net.hidden i).eval (encodeSecpPoint (k • Secp256k1.gen)) then (Net.output j).w i else 0)
    refine decide_eq_decide.mpr (iff_of_eq (congrArg ((Net.output j).θ ≤ ·) ?_))
    rw [← Finset.sum_subset (Finset.subset_univ (Net.output j).support)]
    · rw [← hunion, Finset.sum_union hdisj]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
      · have hy0 : ∀ b : Fin 256, (Net.hidden i).w ⟨b.val + 257, by omega⟩ = 0 :=
          (Finset.mem_filter.mp hi).2
        have hfx : fxOf i (uncompressedXBits (k • Secp256k1.gen)) =
            (Net.hidden i).eval (encodeSecpPoint (k • Secp256k1.gen)) := by
          unfold fxOf RealLTF.eval linSum
          rw [sum_fin513_split_real, hbit0]
          have hzero : (∑ b : Fin 256, if encodeSecpPoint (k • Secp256k1.gen) ⟨b.val + 257, by omega⟩ then
              (Net.hidden i).w ⟨b.val + 257, by omega⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun b _ => by rw [hy0 b]; simp
          rw [hzero]; simp only [uncompressedXBits, ↓reduceIte, add_zero]
          exact decide_eq_decide.mpr Iff.rfl
        rw [hfx]
      · have hmem := (Finset.mem_sdiff.mp hi).1
        have hnotx := (Finset.mem_sdiff.mp hi).2
        have hx0 : ∀ a : Fin 256, (Net.hidden i).w ⟨a.val + 1, by omega⟩ = 0 := by
          by_contra hne; push Not at hne
          rcases hne with ⟨a, ha⟩
          exact hnotx (Finset.mem_filter.mpr ⟨hmem, hno i hmem ⟨a, ha⟩⟩)
        have hfy : fyOf i (uncompressedYBits (k • Secp256k1.gen)) =
            (Net.hidden i).eval (encodeSecpPoint (k • Secp256k1.gen)) := by
          unfold fyOf RealLTF.eval linSum
          rw [sum_fin513_split_real, hbit0]
          have hzero : (∑ a : Fin 256, if encodeSecpPoint (k • Secp256k1.gen) ⟨a.val + 1, by omega⟩ then
              (Net.hidden i).w ⟨a.val + 1, by omega⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => by rw [hx0 a]; simp
          rw [hzero]; simp only [uncompressedYBits, ↓reduceIte, add_zero]
          exact decide_eq_decide.mpr Iff.rfl
        rw [hfy]
    · intro i _ hi
      have h0 : (Net.output j).w i = 0 := by
        by_contra hnz
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      simp [h0]
  -- Every output bit `j ≠ 1` requires Layer-2 fan-in `≥ 2`.
  have hfan2 : ∀ j : Fin 256, j.val ≠ 1 → 2 ≤ (Net.output j).fanIn := by
    intro j hj
    by_contra! hlt
    obtain ⟨L, hLeval⟩ := fanIn_le_one_comp_realLTF Net.hidden (Net.output j) (by omega)
    exact secp256k1_all_bits_ne_one_uncompressed_not_realLTF j hj L fun k hk => by
      rw [← hLeval, ← hbit j k hk]; rfl
  -- Output bit `j = 1` is non-constant (`1.testBit 1 = false`, `2.testBit 1 = true`), so `1 ≤ fanIn`.
  have hfan1 : 1 ≤ (Net.output ⟨1, by decide⟩).fanIn := by
    by_contra! h0
    have hemp : (Net.output ⟨1, by decide⟩).support = ∅ :=
      Finset.card_eq_zero.mp (by change (Net.output ⟨1, by decide⟩).fanIn = 0; omega)
    have hconst : Net.eval (encodeSecpPoint (1 • Secp256k1.gen)) ⟨1, by decide⟩ =
        Net.eval (encodeSecpPoint (2 • Secp256k1.gen)) ⟨1, by decide⟩ :=
      (Net.output ⟨1, by decide⟩).eval_eq_of_agree_support fun i hi => by rw [hemp] at hi; simp at hi
    rw [hbit ⟨1, by decide⟩ 1 (Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩),
        hbit ⟨1, by decide⟩ 2 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)] at hconst
    exact Bool.noConfusion hconst
  -- Layer-1 wires `≥ 257`: `256` active hidden neurons, plus at least one `(x, y)`-mixing neuron of fan-in `≥ 2`.
  have hW1 : 257 ≤ Net.layer1Wires := by
    obtain ⟨i₀, _, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hmix ⟨0, by decide⟩ (by decide)
    have hi₀_fan : 2 ≤ (Net.hidden i₀).fanIn := by
      let idxA : Fin 513 := ⟨a.val + 1, by omega⟩
      let idxB : Fin 513 := ⟨b.val + 257, by omega⟩
      have hne : idxA ≠ idxB := fun he => by
        have := congrArg Fin.val he; dsimp [idxA, idxB] at this; omega
      have hsub : ({idxA, idxB} : Finset (Fin 513)) ⊆ (Net.hidden i₀).support := by
        intro idx hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        · rw [Finset.mem_singleton.mp hmem']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      have h2 : ({idxA, idxB} : Finset (Fin 513)).card = 2 := Finset.card_pair hne
      exact h2 ▸ Finset.card_le_card hsub
    have hi₀_mem : i₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    calc 257 ≤ A.card + 1 := by omega
      _ = (A.erase i₀).card + 2 := by rw [Finset.card_erase_of_mem hi₀_mem]; omega
      _ = (∑ _i ∈ A.erase i₀, 1) + 2 := by simp
      _ ≤ (∑ i ∈ A.erase i₀, (Net.hidden i).fanIn) + (Net.hidden i₀).fanIn :=
          Nat.add_le_add
            (Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2)
            hi₀_fan
      _ = ∑ i ∈ A, (Net.hidden i).fanIn := by
          rw [add_comm, Finset.add_sum_erase A (fun i => (Net.hidden i).fanIn) hi₀_mem]
      _ ≤ Net.layer1Wires := Finset.sum_le_sum_of_subset (Finset.subset_univ A)
  -- Layer-2 wires `≥ 511`: `255` outputs of fan-in `≥ 2` plus bit `1` of fan-in `≥ 1`.
  have hW2 : 511 ≤ Net.layer2Wires := by
    let j1 : Fin 256 := ⟨1, by decide⟩
    have hcard_er : (Finset.univ.erase j1 : Finset (Fin 256)).card = 255 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j1), Finset.card_fin]
    calc 511 = 1 + 255 * 2 := by decide
      _ = 1 + ∑ _j ∈ (Finset.univ.erase j1 : Finset (Fin 256)), 2 := by
          rw [Finset.sum_const, hcard_er]; rfl
      _ ≤ (Net.output j1).fanIn + ∑ j ∈ Finset.univ.erase j1, (Net.output j).fanIn :=
          Nat.add_le_add hfan1 (Finset.sum_le_sum fun j hj =>
            hfan2 j fun he => (Finset.mem_erase.mp hj).1 (Fin.ext he))
      _ = Net.layer2Wires := Finset.add_sum_erase Finset.univ (fun j => (Net.output j).fanIn) (Finset.mem_univ j1)
  exact ⟨hh256, by unfold HiddenLayerTC0.totalGates; omega, hmix, hfan2, hW1, hW2,
    by unfold HiddenLayerTC0.totalWires; omega⟩

/-- **Full Uncompressed 513-Bit Exact `secp256k1` ECDLP `TC0DAG 513 2 256` Floors:** -/
theorem secp256k1_exact_uncompressed_tc0DAG_floors (C : TC0DAG 513 2 256)
    (hsol : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decodeNat (C.evalWire (encodeSecpPoint (k • Secp256k1.gen))) = k) :
    256 ≤ tc0DAGDepth2HiddenWidth C ∧
    512 ≤ C.size ∧
    257 ≤ tc0DAGDepth2Layer1Wires C ∧
    511 ≤ tc0DAGDepth2Layer2Wires C ∧
    768 ≤ tc0DAGDepth2TotalWires C := by
  obtain ⟨Net, hG, hW1, hW2, hWT, heval⟩ := tc0DAG_depth2_to_hiddenLayerTC0 C
  have hsolN : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decodeNat (Net.eval (encodeSecpPoint (k • Secp256k1.gen))) = k := fun k hk => by
    have heq : Net.eval (encodeSecpPoint (k • Secp256k1.gen)) =
        C.evalWire (encodeSecpPoint (k • Secp256k1.gen)) := funext (heval _)
    rw [heq]; exact hsol k hk
  obtain ⟨hh, htot, _, _, hw1, hw2, hwt⟩ := secp256k1_exact_uncompressed_hiddenLayer_floors Net hsolN
  exact ⟨hh, hG ▸ htot, hw1.trans hW1, hw2.trans hW2, hwt.trans hWT⟩

/-- Helper: if `g : RealLTF 257` is either `x`-only (zero on bit `256`) or sign-only (zero on
`0..255`), then on `encodeCompressedSecp k` it depends ONLY on `compressedXBits k` or ONLY on
`compressedSignBit k`. -/
private theorem realLTF257_unmixed_eval (g : RealLTF 257)
    (hunmix : (∀ a : Fin 256, g.w ⟨a.val, by omega⟩ = 0) ∨ g.w ⟨256, by decide⟩ = 0) :
    (∃ fx : Cube 256 → Bool, ∀ k : ℕ, g.eval (encodeCompressedSecp k) = fx (compressedXBits k)) ∨
    (∃ fs : Bool → Bool, ∀ k : ℕ, g.eval (encodeCompressedSecp k) = fs (compressedSignBit k)) := by
  classical
  rcases hunmix with hx0 | hs0
  · right
    refine ⟨fun sb => decide (g.θ ≤ if sb then g.w ⟨256, by decide⟩ else 0), fun k => ?_⟩
    unfold RealLTF.eval linSum
    rw [Fin.sum_univ_castSucc]
    have hzero : (∑ a : Fin 256, if encodeCompressedSecp k a.castSucc then g.w a.castSucc else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [show g.w a.castSucc = 0 from hx0 a]; simp
    rw [hzero, zero_add]; rfl
  · left
    refine ⟨fun xb => decide (g.θ ≤ ∑ a : Fin 256, if xb a then g.w a.castSucc else 0), fun k => ?_⟩
    unfold RealLTF.eval linSum
    rw [Fin.sum_univ_castSucc, show g.w (Fin.last 256) = 0 from hs0]
    simp only [compressedXBits, ite_self, add_zero]
    exact decide_eq_decide.mpr Iff.rfl

/-- Helper: every single `RealLTF 257` is additive in `(x, sign)`, so it CANNOT compute
`k.testBit j.val` for any `j ≠ 1`. -/
private theorem secp256k1_all_bits_ne_one_compressed_not_realLTF (j : Fin 256) (hj : j.val ≠ 1)
    (g : RealLTF 257) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      g.eval (encodeCompressedSecp k) = k.testBit j.val := by
  classical
  intro hcomp
  refine secp256k1_all_bits_ne_one_compressed_requires_sign_x_interaction_real j hj
    (fun xb => ∑ a : Fin 256, if xb a then g.w a.castSucc else 0)
    (g.w (Fin.last 256)) g.θ fun k hk => ?_
  rw [← hcomp k hk]
  unfold RealLTF.eval linSum
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (g.θ ≤ ·) ?_))
  symm
  rw [Fin.sum_univ_castSucc]
  rfl

/-- **Full Compressed 257-Bit Exact `secp256k1` ECDLP 1-Hidden-Layer `THR ∘ THR` Floors:**
For EVERY arbitrary real-weight `Net : HiddenLayerTC0 257 h 256` solving canonical exact compressed
`secp256k1` ECDLP on `Icc 1 (n - 1)`:
1. **`256 ≤ h`** hidden neurons and **`512 ≤ Net.totalGates`** total threshold neurons;
2. Every output bit `j ≠ 1` (`255/256` bits!) MUST connect to at least one `(x, sign)`-mixing
   hidden neuron (`Net.HasSignXMixingHidden j`) AND have **`2 ≤ (Net.output j).fanIn`**, with
   **`3 ≤ (Net.output 0).fanIn`** on `lsb(k)`;
3. **`3 ≤ Net.maxLayer1FanIn`** (at least one hidden neuron has fan-in `≥ 3`);
4. **`258 ≤ Net.layer1Wires`**, **`512 ≤ Net.layer2Wires`**, and **`770 ≤ Net.totalWires`**! -/
theorem secp256k1_exact_compressed_hiddenLayer_floors {h : ℕ}
    (Net : HiddenLayerTC0 257 h 256)
    (hsol : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decodeNat (Net.eval (encodeCompressedSecp k)) = k) :
    256 ≤ h ∧
    512 ≤ Net.totalGates ∧
    (∀ j : Fin 256, j.val ≠ 1 → Net.HasSignXMixingHidden j) ∧
    3 ≤ (Net.output ⟨0, by decide⟩).fanIn ∧
    (∀ j : Fin 256, j.val ≠ 1 → 2 ≤ (Net.output j).fanIn) ∧
    3 ≤ Net.maxLayer1FanIn ∧
    258 ≤ Net.layer1Wires ∧
    512 ≤ Net.layer2Wires ∧
    770 ≤ Net.totalWires := by
  classical
  have hbit : ∀ (j : Fin 256), ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      Net.eval (encodeCompressedSecp k) j = k.testBit j.val := by
    intro j k hk
    rw [← decodeNat_testBit_eq (Net.eval (encodeCompressedSecp k)) j, hsol k hk]
  -- Active (fan-in ≥ 1) hidden neurons must be at least 256.
  let A : Finset (Fin h) := Finset.univ.filter fun i : Fin h => 1 ≤ (Net.hidden i).fanIn
  have hA_card : 256 ≤ A.card := by
    have hconst_off : ∀ i : Fin h, i ∉ A → ∀ x y : Cube 257,
        (Net.hidden i).eval x = (Net.hidden i).eval y := by
      intro i hi x y
      have h0 : (Net.hidden i).fanIn = 0 := by
        have : ¬ 1 ≤ (Net.hidden i).fanIn := fun h1 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        omega
      have hemp : (Net.hidden i).support = ∅ := Finset.card_eq_zero.mp h0
      exact (Net.hidden i).eval_eq_of_agree_support fun idx hmem => by rw [hemp] at hmem; simp at hmem
    have hinj : Set.InjOn
        (fun k => fun i : {i : Fin h // i ∈ A} => (Net.hidden i.1).eval (encodeCompressedSecp k))
        (Finset.Icc 1 (Secp256k1.n - 1) : Set ℕ) := by
      intro a ha b hb hab
      have hH : Net.evalHidden (encodeCompressedSecp a) = Net.evalHidden (encodeCompressedSecp b) := by
        funext i
        by_cases hi : i ∈ A
        · exact congrFun hab ⟨i, hi⟩
        · exact hconst_off i hi _ _
      have h1 := hsol a ha
      have h2 := hsol b hb
      unfold HiddenLayerTC0.eval at h1 h2
      rw [hH] at h1
      exact h1.symm.trans h2
    have hle : (Finset.Icc 1 (Secp256k1.n - 1)).card ≤ 2 ^ A.card := by
      calc (Finset.Icc 1 (Secp256k1.n - 1)).card
          = ((Finset.Icc 1 (Secp256k1.n - 1)).image fun k =>
              fun i : {i : Fin h // i ∈ A} => (Net.hidden i.1).eval (encodeCompressedSecp k)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset ({i : Fin h // i ∈ A} → Bool)).card := Finset.card_le_univ _
        _ = 2 ^ A.card := by simp [Fintype.card_pi]
    have hgt : 2 ^ 255 < (Finset.Icc 1 (Secp256k1.n - 1)).card := by rw [Nat.card_Icc]; decide
    by_contra! hlt
    have hpow : 2 ^ A.card ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hh256 : 256 ≤ h := hA_card.trans (by
    calc A.card ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_le_univ _
      _ = h := Finset.card_fin h)
  -- Mandatory `(x, sign)`-mixing hidden neuron for every output bit `j ≠ 1`.
  have hmix : ∀ j : Fin 256, j.val ≠ 1 → Net.HasSignXMixingHidden j := by
    intro j hj
    by_contra hno
    unfold HiddenLayerTC0.HasSignXMixingHidden at hno
    push Not at hno
    have hunmix : ∀ i : Fin h, i ∈ (Net.output j).support →
        (∃ fx : Cube 256 → Bool, ∀ k : ℕ, (Net.hidden i).eval (encodeCompressedSecp k) = fx (compressedXBits k)) ∨
        (∃ fs : Bool → Bool, ∀ k : ℕ, (Net.hidden i).eval (encodeCompressedSecp k) = fs (compressedSignBit k)) := by
      intro i hi
      apply realLTF257_unmixed_eval (Net.hidden i)
      by_cases hx : ∀ a : Fin 256, (Net.hidden i).w ⟨a.val, by omega⟩ = 0
      · exact Or.inl hx
      · right; push Not at hx
        rcases hx with ⟨a, ha⟩
        exact hno i hi ⟨a, ha⟩
    let Sx : Finset (Fin h) := (Net.output j).support.filter fun i =>
      ∃ fx : Cube 256 → Bool, ∀ k : ℕ, (Net.hidden i).eval (encodeCompressedSecp k) = fx (compressedXBits k)
    let Ss : Finset (Fin h) := (Net.output j).support \ Sx
    have hdisj : Disjoint Sx Ss := disjoint_sdiff_self_right
    have hunion : Sx ∪ Ss = (Net.output j).support :=
      Finset.union_sdiff_of_subset fun i hi => (Finset.mem_filter.mp hi).1
    let fxOf (i : Fin h) : Cube 256 → Bool :=
      if h : ∃ fx : Cube 256 → Bool, ∀ k : ℕ,
        (Net.hidden i).eval (encodeCompressedSecp k) = fx (compressedXBits k) then h.choose else fun _ => false
    let fsOf (i : Fin h) : Bool → Bool :=
      if h : ∃ fs : Bool → Bool, ∀ k : ℕ,
        (Net.hidden i).eval (encodeCompressedSecp k) = fs (compressedSignBit k) then h.choose else fun _ => false
    let cF : ℝ := ∑ i ∈ Ss, if fsOf i false then (Net.output j).w i else 0
    let cT : ℝ := ∑ i ∈ Ss, if fsOf i true then (Net.output j).w i else 0
    refine secp256k1_all_bits_ne_one_compressed_requires_sign_x_interaction_real j hj
      (fun xb => (∑ i ∈ Sx, if fxOf i xb then (Net.output j).w i else 0) + cF)
      (cT - cF) (Net.output j).θ fun k hk => ?_
    rw [← hbit j k hk]
    change decide ((Net.output j).θ ≤
        ((∑ i ∈ Sx, if fxOf i (compressedXBits k) then (Net.output j).w i else 0) + cF) +
        (if compressedSignBit k then cT - cF else 0)) =
      decide ((Net.output j).θ ≤
        ∑ i : Fin h, if (Net.hidden i).eval (encodeCompressedSecp k) then (Net.output j).w i else 0)
    refine decide_eq_decide.mpr (iff_of_eq (congrArg ((Net.output j).θ ≤ ·) ?_))
    have hsign_eq : cF + (if compressedSignBit k then cT - cF else 0) =
        ∑ i ∈ Ss, if fsOf i (compressedSignBit k) then (Net.output j).w i else 0 := by
      cases compressedSignBit k <;> simp [cF, cT]
    rw [add_assoc, hsign_eq, ← Finset.sum_subset (Finset.subset_univ (Net.output j).support)]
    · rw [← hunion, Finset.sum_union hdisj]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
      · have hex := (Finset.mem_filter.mp hi).2
        have hfx : fxOf i (compressedXBits k) = (Net.hidden i).eval (encodeCompressedSecp k) := by
          unfold fxOf; rw [dite_eq_left hex]; exact (hex.choose_spec k).symm
        rw [hfx]
      · have hmem := (Finset.mem_sdiff.mp hi).1
        have hnotx := (Finset.mem_sdiff.mp hi).2
        have hex : ∃ fs : Bool → Bool, ∀ m : ℕ,
            (Net.hidden i).eval (encodeCompressedSecp m) = fs (compressedSignBit m) := by
          rcases hunmix i hmem with hx | hs
          · exact absurd (Finset.mem_filter.mpr ⟨hmem, hx⟩) hnotx
          · exact hs
        have hfs : fsOf i (compressedSignBit k) = (Net.hidden i).eval (encodeCompressedSecp k) := by
          unfold fsOf; rw [dite_eq_left hex]; exact (hex.choose_spec k).symm
        rw [hfs]
    · intro i _ hi
      have h0 : (Net.output j).w i = 0 := by
        by_contra hnz
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      simp [h0]
  -- Output bit `j = 0` (`lsb(k)`) has `3 ≤ (Net.output 0).fanIn` via `secp256k1_lsb_two_realLTF_impossible`!
  have hbit0_lsb : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      Net.eval (encodeCompressedSecp k) ⟨0, by decide⟩ = decide (k % 2 = 1) := fun k hk => by
    rw [hbit ⟨0, by decide⟩ k hk, Nat.testBit_zero]
  have hfan0 : 3 ≤ (Net.output ⟨0, by decide⟩).fanIn := by
    by_contra! hlt
    have : Nonempty (Fin h) := ⟨⟨0, by omega⟩⟩
    let S := (Net.output ⟨0, by decide⟩).support
    have hcard : S.card ≤ 2 := by change (Net.output ⟨0, by decide⟩).fanIn ≤ 2; omega
    have hpair : ∃ i₁ i₂ : Fin h, S ⊆ {i₁, i₂} := by
      by_cases hemp : S = ∅
      · have hpos : 0 < h := by omega
        exact ⟨⟨0, hpos⟩, ⟨0, hpos⟩, by rw [hemp]; exact Finset.empty_subset _⟩
      · obtain ⟨i₁, hi₁⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have her : (S.erase i₁).card ≤ 1 := by rw [Finset.card_erase_of_mem hi₁]; omega
        rcases Finset.card_le_one_iff_subset_singleton.mp her with ⟨i₂, hsub⟩
        refine ⟨i₁, i₂, fun i hi => ?_⟩
        by_cases he : i = i₁
        · subst he; simp
        · have hmem : i ∈ S.erase i₁ := Finset.mem_erase.mpr ⟨he, hi⟩
          have he2 := Finset.mem_singleton.mp (hsub hmem)
          subst he2; simp
    rcases hpair with ⟨i₁, i₂, hsub⟩
    let comb (b₁ b₂ : Bool) : Bool :=
      decide ((Net.output ⟨0, by decide⟩).θ ≤
        if i₁ = i₂ then (if b₁ then (Net.output ⟨0, by decide⟩).w i₁ else 0)
        else (if b₁ then (Net.output ⟨0, by decide⟩).w i₁ else 0) +
             (if b₂ then (Net.output ⟨0, by decide⟩).w i₂ else 0))
    refine secp256k1_lsb_two_realLTF_impossible comb (Net.hidden i₁) (Net.hidden i₂) fun k hk => ?_
    rw [← hbit0_lsb k hk]
    change decide ((Net.output ⟨0, by decide⟩).θ ≤
        if i₁ = i₂ then (if (Net.hidden i₁).eval (encodeCompressedSecp k) then (Net.output ⟨0, by decide⟩).w i₁ else 0)
        else (if (Net.hidden i₁).eval (encodeCompressedSecp k) then (Net.output ⟨0, by decide⟩).w i₁ else 0) +
             (if (Net.hidden i₂).eval (encodeCompressedSecp k) then (Net.output ⟨0, by decide⟩).w i₂ else 0)) =
      decide ((Net.output ⟨0, by decide⟩).θ ≤
        ∑ i : Fin h, if (Net.hidden i).eval (encodeCompressedSecp k) then (Net.output ⟨0, by decide⟩).w i else 0)
    refine decide_eq_decide.mpr (iff_of_eq (congrArg ((Net.output ⟨0, by decide⟩).θ ≤ ·) ?_))
    rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin h)))]
    · by_cases heq : i₁ = i₂
      · subst heq; simp
      · rw [ite_eq_right heq, Finset.sum_pair heq]
    · intro i _ hi
      have hnotS : i ∉ S := fun hmem => hi (hsub hmem)
      have h0 : (Net.output ⟨0, by decide⟩).w i = 0 := by
        by_contra hnz
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      rw [h0]; simp
  -- Every output bit `j ≠ 1` has `2 ≤ (Net.output j).fanIn`.
  have hfan2 : ∀ j : Fin 256, j.val ≠ 1 → 2 ≤ (Net.output j).fanIn := by
    intro j hj
    by_contra! hlt
    obtain ⟨L, hLeval⟩ := fanIn_le_one_comp_realLTF Net.hidden (Net.output j) (by omega)
    exact secp256k1_all_bits_ne_one_compressed_not_realLTF j hj L fun k hk => by
      rw [← hLeval, ← hbit j k hk]; rfl
  -- Output bit `j = 1` is non-constant, so `1 ≤ (Net.output 1).fanIn`.
  have hfan1 : 1 ≤ (Net.output ⟨1, by decide⟩).fanIn := by
    by_contra! h0
    have hemp : (Net.output ⟨1, by decide⟩).support = ∅ :=
      Finset.card_eq_zero.mp (by change (Net.output ⟨1, by decide⟩).fanIn = 0; omega)
    have hconst : Net.eval (encodeCompressedSecp 1) ⟨1, by decide⟩ =
        Net.eval (encodeCompressedSecp 2) ⟨1, by decide⟩ :=
      (Net.output ⟨1, by decide⟩).eval_eq_of_agree_support fun i hi => by rw [hemp] at hi; simp at hi
    rw [hbit ⟨1, by decide⟩ 1 (Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩),
        hbit ⟨1, by decide⟩ 2 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)] at hconst
    exact Bool.noConfusion hconst
  -- `3 ≤ Net.maxLayer1FanIn` from `secp256k1_lsb_realDepth2Thr_maxFanIn_ge_3` on output bit `0`!
  have hmax3 : 3 ≤ Net.maxLayer1FanIn := by
    let C0 : Depth2ThrCircuit 257 h := { bottom := Net.hidden, top := Net.output ⟨0, by decide⟩ }
    exact secp256k1_lsb_realDepth2Thr_maxFanIn_ge_3 C0 hbit0_lsb
  -- Layer-1 wires `≥ 258`: `256` active hidden neurons, plus one of fan-in `≥ 3`.
  have hW1 : 258 ≤ Net.layer1Wires := by
    have hex3 : ∃ i₀ : Fin h, 3 ≤ (Net.hidden i₀).fanIn := by
      by_contra hno; push Not at hno
      have hsup : Net.maxLayer1FanIn ≤ 2 :=
        Finset.sup_le fun i _ => by have := hno i; omega
      omega
    rcases hex3 with ⟨i₀, hi₀_fan⟩
    have hi₀_mem : i₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    calc 258 ≤ A.card + 2 := by omega
      _ = (A.erase i₀).card + 3 := by rw [Finset.card_erase_of_mem hi₀_mem]; omega
      _ = (∑ _i ∈ A.erase i₀, 1) + 3 := by simp
      _ ≤ (∑ i ∈ A.erase i₀, (Net.hidden i).fanIn) + (Net.hidden i₀).fanIn :=
          Nat.add_le_add
            (Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2)
            hi₀_fan
      _ = ∑ i ∈ A, (Net.hidden i).fanIn := by
          rw [add_comm, Finset.add_sum_erase A (fun i => (Net.hidden i).fanIn) hi₀_mem]
      _ ≤ Net.layer1Wires := Finset.sum_le_sum_of_subset (Finset.subset_univ A)
  -- Layer-2 wires `≥ 512`: bit `0` (`≥ 3`) + bit `1` (`≥ 1`) + `254` remaining bits (`≥ 2` each).
  have hW2 : 512 ≤ Net.layer2Wires := by
    let j0 : Fin 256 := ⟨0, by decide⟩
    let j1 : Fin 256 := ⟨1, by decide⟩
    have h01 : j0 ≠ j1 := by decide
    let R : Finset (Fin 256) := (Finset.univ.erase j0).erase j1
    have hj1_mem : j1 ∈ (Finset.univ.erase j0 : Finset (Fin 256)) :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ j1⟩
    have hR_card : R.card = 254 := by
      unfold R
      rw [Finset.card_erase_of_mem hj1_mem, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_fin]
    have hsplit : Net.layer2Wires =
        (Net.output j0).fanIn + (Net.output j1).fanIn + ∑ j ∈ R, (Net.output j).fanIn := by
      unfold HiddenLayerTC0.layer2Wires R
      rw [← Finset.add_sum_erase Finset.univ (fun j => (Net.output j).fanIn) (Finset.mem_univ j0),
          ← Finset.add_sum_erase (Finset.univ.erase j0) (fun j => (Net.output j).fanIn) hj1_mem,
          add_assoc]
    rw [hsplit]
    have hR_sum : 254 * 2 ≤ ∑ j ∈ R, (Net.output j).fanIn := by
      calc 254 * 2 = ∑ _j ∈ R, 2 := by rw [Finset.sum_const, hR_card]; rfl
        _ ≤ ∑ j ∈ R, (Net.output j).fanIn := Finset.sum_le_sum fun j hj =>
            hfan2 j fun he => (Finset.mem_erase.mp hj).1 (Fin.ext he)
    have hj0_ge : 3 ≤ (Net.output j0).fanIn := hfan0
    have hj1_ge : 1 ≤ (Net.output j1).fanIn := hfan1
    omega
  exact ⟨hh256, by unfold HiddenLayerTC0.totalGates; omega, hmix, hfan0, hfan2, hmax3, hW1, hW2,
    by unfold HiddenLayerTC0.totalWires; omega⟩

/-- **Full Compressed 257-Bit Exact `secp256k1` ECDLP `TC0DAG 257 2 256` Floors:** -/
theorem secp256k1_exact_compressed_tc0DAG_floors (C : TC0DAG 257 2 256)
    (hsol : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decodeNat (C.evalWire (encodeCompressedSecp k)) = k) :
    256 ≤ tc0DAGDepth2HiddenWidth C ∧
    512 ≤ C.size ∧
    258 ≤ tc0DAGDepth2Layer1Wires C ∧
    512 ≤ tc0DAGDepth2Layer2Wires C ∧
    770 ≤ tc0DAGDepth2TotalWires C := by
  obtain ⟨Net, hG, hW1, hW2, hWT, heval⟩ := tc0DAG_depth2_to_hiddenLayerTC0 C
  have hsolN : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decodeNat (Net.eval (encodeCompressedSecp k)) = k := fun k hk => by
    have heq : Net.eval (encodeCompressedSecp k) = C.evalWire (encodeCompressedSecp k) :=
      funext (heval _)
    rw [heq]; exact hsol k hk
  obtain ⟨hh, htot, _, _, _, _, hw1, hw2, hwt⟩ := secp256k1_exact_compressed_hiddenLayer_floors Net hsolN
  exact ⟨hh, hG ▸ htot, hw1.trans hW1, hw2.trans hW2, hwt.trans hWT⟩

end RhoFloor.KaneWilliamsTC0Floor
