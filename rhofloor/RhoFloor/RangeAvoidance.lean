module

public import RhoFloor.NaturalProofs
public import RhoFloor.AC0ECBridge

/-!
# The `TC⁰` Wall, Range Avoidance (`Avoid`), and Shannon's Counting Lower Bound

This module completes the Barrier Desk & `TC⁰` rim milestone for `rhofloor` across three
complementary formalizations:

1. **Layered-DAG Constant-Depth Threshold Circuits (`TC⁰`) & Collapse of `AC⁰`/`AC⁰[q]` Hard
   Functions (`TC0Layer`, `TC0DAG`, `TC0Circuit`, `ac0_embeds_in_TC0`, `linearPredCircuit_eval`,
   `symmetric_in_TC0_depth2`, `exactWeight_in_TC0_depth2`, `parity_in_TC0`, `modR_in_TC0`,
   `mod3_in_TC0`, `mod3Div_in_TC0`, `divBy3_in_TC0_unitWeights`, `divBy3_in_TC0`):**
   * Formalizes genuine layered-DAG `TC⁰` circuits whose gates compute integer-weighted linear
     threshold functions `θ ≤ ∑ (w, wt), if prev w then wt else 0`.
   * Proves `AC⁰ ⊆ TC⁰` with identical depth, identical gate count, and unit weights (`+1`).
   * Proves via an exact telescoping-difference construction that **every** symmetric Boolean
     function on `n` bits (and every predicate of a `{-1, 0, +1}`-weighted linear sum) lies in
     **depth-2 `TC⁰`** with all weights in `{-1, 0, +1}` (equivalently unweighted `MAJ`).
   * Constructively collapses every hard function separated by `RhoFloor.AC0Floor`,
     `RhoFloor.AC0ModFloor`, and `RhoFloor.AC0ECBridge` into tiny depth-2 `TC⁰` circuits:
     - `Parity n`: depth `2`, exact size `n + 1`, weights `∈ {-1, 0, +1}`;
     - `MOD_3 n` (`modRFn 3 n`): depth `2`, exact size `n + 1`, weights `∈ {-1, 0, +1}`;
     - Binary divisibility by 3 (`decodeNat bits % 3 = 0`): depth `2`, size `2 * m + 1 ≤ 2 * m + 2`,
       weights `∈ {-1, 0, +1}` (using `2 ^ j ≡ (-1) ^ j (mod 3)`).
     Together with `RhoFloor.NaturalProofs` (Razborov–Rudich + Naor–Reingold's `TC⁰` PRFs), this
     explains constructively why every switching-lemma and Razborov–Smolensky weapon stops dead at
     the `TC⁰` rim.

2. **Range Avoidance (`Avoid`) & Korten's Non-Natural Lower-Bound Bridge (`AvoidsRange`,
   `rangeAvoidance_exists`, `ComputableInSize`, `unpackTruthTable`, `IsTruthTableGen`,
   `avoid_truthTableGen_gives_circuit_floor`, `rangeAvoidance_implies_hard_function_exists`):**
   * Formalizes the total search problem `Avoid` directly over `Cslib` `BoolCircuit m k` and proves
     existence for every stretching circuit `m < k` via `Compression.lossless_incompressibility`.
   * Proves Korten's (2021) / Ren–Santhanam–Wang's (2022) non-natural bridge: any string `y`
     avoiding the range of a truth-table generator `G : BoolCircuit m (2 ^ ℓ)` for size-`s`
     circuits yields an explicit Boolean function requiring `Cslib` `BoolCircuit ℓ 1` size `> s`.

3. **Unconditional Shannon Counting Lower Bound on `Cslib` `BoolCircuit` (`CircuitCode`,
   `encodeCircuit`, `decodeCircuit`, `card_boolCircuit_truthTables_le`, `card_computableInSize_le`,
   `shannon_boolCircuit_lower_bound`, `shannon_boolCircuit_asymptotic`, `shannon_boolCircuit_16`):**
   * Constructs an explicit finite code space `CircuitCode ℓ s` of exact cardinality
     `(ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s` and lossless encoder/decoder for every `Cslib`
     De Morgan `BoolCircuit ℓ 1` of size `≤ s`.
   * Applies `RhoFloor.Compression.card_recovered_le` to bound the number of computable truth tables
     and deduces Shannon's unconditional exponential circuit lower bound: for every `ℓ ≥ 6`, there
     exists a Boolean function on `ℓ` bits requiring strictly more than `2 ^ ℓ / (4 * ℓ)` De Morgan
     gates (in particular, `> 1024` gates at `ℓ = 16`).
-/

@[expose] public section

namespace RhoFloor.RangeAvoidance

open Cslib.Circuits
open RhoFloor.Compression
open RhoFloor.CircuitDefs
open RhoFloor.NaturalProofs
open RhoFloor.AC0Floor
open RhoFloor.AC0ModFloor
open RhoFloor.AC0ECBridge

/-! ## 1. Layered-DAG Constant-Depth Threshold Circuits (`TC⁰`) -/

/-- Weighted integer sum of previous-layer Boolean wire values:
`∑ (w, wt) ∈ ws, if prev w then wt else 0`. -/
def weightedSum {prevWires : ℕ} (ws : List (Fin prevWires × ℤ))
    (prev : Fin prevWires → Bool) : ℤ :=
  (ws.map fun p => if prev p.1 then p.2 else 0).sum

/-- A single layer of `numGates` linear threshold (LTF) gates over `prevWires` input wires.
Gate `g` outputs `true` iff `threshold g ≤ weightedSum (inputs g) prev`. -/
structure TC0Layer (prevWires numGates : ℕ) where
  inputs : Fin numGates → List (Fin prevWires × ℤ)
  threshold : Fin numGates → ℤ

/-- Evaluate one `TC0Layer` given the Boolean values of the previous layer's wires. -/
def TC0Layer.eval {prevWires numGates : ℕ} (L : TC0Layer prevWires numGates)
    (prev : Fin prevWires → Bool) (g : Fin numGates) : Bool :=
  decide (L.threshold g ≤ weightedSum (L.inputs g) prev)

/-- Every gate weight in layer `L` has absolute value at most `B`
(`B = 1` means all weights lie in `{-1, 0, +1}`, i.e. unweighted majority / small-weight `TC⁰`). -/
def TC0Layer.WeightsBoundedBy {prevWires numGates : ℕ}
    (L : TC0Layer prevWires numGates) (B : ℕ) : Prop :=
  ∀ g : Fin numGates, ∀ p ∈ L.inputs g, p.2.natAbs ≤ B

/-- **Layered-DAG `TC⁰` Circuit** of depth `d` and output width `w` on `n` Boolean inputs:
layer `0` supplies all `2 * n + 2` literals and constants (`x_i`, `¬x_i`, `false`, `true`),
mirroring `AC0DAG` and `AC0ModDAG`; layers `1, ..., d` are arbitrary layers of linear threshold
gates with arbitrary fan-out across layers. -/
inductive TC0DAG (n : ℕ) : ℕ → ℕ → Type where
  /-- Base layer (depth `0`): the `2 * n + 2` input literals and Boolean constants. -/
  | base : TC0DAG n 0 (2 * n + 2)
  /-- Add one threshold layer of `m` gates above a depth-`d` DAG of `w` wires. -/
  | layer {d w m : ℕ} (prev : TC0DAG n d w) (L : TC0Layer w m) : TC0DAG n (d + 1) m

/-- A complete depth-`d` `TC⁰` circuit on `n` bits is a `TC0DAG n d 1` (single output wire). -/
abbrev TC0Circuit (n d : ℕ) := TC0DAG n d 1

/-- Total number of threshold gates in a `TC0DAG` (strictly counting layers `1..d`). -/
def TC0DAG.size {n d w : ℕ} : TC0DAG n d w → ℕ
  | .base => 0
  | .layer (m := m) prev _ => prev.size + m

/-- Every integer weight across all layers of a `TC0DAG` has absolute value at most `B`. -/
def TC0DAG.WeightsBoundedBy {n d w : ℕ} : TC0DAG n d w → ℕ → Prop
  | .base, _ => True
  | .layer prev L, B => prev.WeightsBoundedBy B ∧ L.WeightsBoundedBy B

/-- Evaluate wire `i` of a `TC0DAG` on input `x : Fin n → Bool`. -/
def TC0DAG.evalWire {n : ℕ} (x : Fin n → Bool) : ∀ {d w : ℕ}, TC0DAG n d w → Fin w → Bool
  | 0, _, .base, i =>
      if h1 : i.val < n then x ⟨i.val, h1⟩
      else if h2 : i.val < 2 * n then !(x ⟨i.val - n, by omega⟩)
      else if i.val = 2 * n then false
      else true
  | _ + 1, _, .layer prev L, g => L.eval (prev.evalWire x) g

/-- Evaluate a complete `TC0Circuit n d` on input `x : Fin n → Bool`. -/
def TC0Circuit.eval {n d : ℕ} (C : TC0Circuit n d) (x : Fin n → Bool) : Bool :=
  C.evalWire x 0

/-! ### Embedding `AC⁰ ⊆ TC⁰` With Exact Depth, Exact Size, and Unit Weights -/

private theorem weightedSum_ones_eq_countP {w : ℕ} (ws : List (Fin w)) (prev : Fin w → Bool) :
    weightedSum (ws.map fun i => (i, (1 : ℤ))) prev = (ws.countP prev : ℤ) := by
  induction ws with
  | nil => simp [weightedSum]
  | cons a rest ih =>
      change (if prev a then (1 : ℤ) else 0) +
          weightedSum (rest.map fun i => (i, (1 : ℤ))) prev =
        (((a :: rest).countP prev) : ℤ)
      rw [ih, List.countP_cons]
      cases prev a
      · simp
      · simp [add_comm]

/-- Convert an `AC0Layer` (`OR`/`AND` gates) into an equivalent unit-weight `TC0Layer`
(`OR` = threshold `1`, `AND` = threshold `inputs.length`, all weights `+1`). -/
def ac0LayerToTC0 {prevWires numGates : ℕ} (L : AC0Layer prevWires numGates) :
    TC0Layer prevWires numGates where
  inputs g := (L.inputs g).map fun i => (i, (1 : ℤ))
  threshold g :=
    match L.kind g with
    | .orGate => 1
    | .andGate => ((L.inputs g).length : ℤ)

private theorem ac0LayerToTC0_eval {prevWires numGates : ℕ} (L : AC0Layer prevWires numGates)
    (prev : Fin prevWires → Bool) (g : Fin numGates) :
    (ac0LayerToTC0 L).eval prev g = L.eval prev g := by
  simp only [TC0Layer.eval, ac0LayerToTC0, AC0Layer.eval, weightedSum_ones_eq_countP]
  cases L.kind g with
  | orGate =>
      dsimp only
      by_cases h : (L.inputs g).any prev = true
      · rw [h]
        have hpos : 0 < (L.inputs g).countP prev := List.countP_pos_iff.mpr (List.any_eq_true.mp h)
        exact decide_eq_true (by omega)
      · have hf : (L.inputs g).any prev = false := Bool.eq_false_iff.mpr h
        rw [hf]
        have h0 : (L.inputs g).countP prev = 0 := by
          by_contra hne
          have hpos : 0 < (L.inputs g).countP prev := Nat.pos_of_ne_zero hne
          exact h (List.any_eq_true.mpr (List.countP_pos_iff.mp hpos))
        rw [h0]
        simp
  | andGate =>
      dsimp only
      by_cases h : (L.inputs g).all prev = true
      · rw [h]
        have heq : (L.inputs g).countP prev = (L.inputs g).length :=
          List.countP_eq_length.mpr (List.all_eq_true.mp h)
        rw [heq]
        exact decide_eq_true (le_refl _)
      · have hf : (L.inputs g).all prev = false := Bool.eq_false_iff.mpr h
        rw [hf]
        have hlt : (L.inputs g).countP prev < (L.inputs g).length := by
          have hle : (L.inputs g).countP prev ≤ (L.inputs g).length := List.countP_le_length
          have hne : (L.inputs g).countP prev ≠ (L.inputs g).length := fun heq =>
            h (List.all_eq_true.mpr (List.countP_eq_length.mp heq))
          omega
        exact decide_eq_false (by omega)

/-- Embed any layered-DAG `AC0DAG` into a `TC0DAG` with identical depth, width, and gate count. -/
def ac0DAGToTC0 {n : ℕ} : ∀ {d w : ℕ}, AC0DAG n d w → TC0DAG n d w
  | 0, _, .base => .base
  | _ + 1, _, .layer prev L => .layer (ac0DAGToTC0 prev) (ac0LayerToTC0 L)

private theorem ac0DAGToTC0_size {n : ℕ} :
    ∀ {d w : ℕ} (C : AC0DAG n d w), (ac0DAGToTC0 C).size = C.size
  | 0, _, .base => rfl
  | _ + 1, _, .layer prev _ => by
      simp only [ac0DAGToTC0, TC0DAG.size, AC0DAG.size, ac0DAGToTC0_size prev]

private theorem ac0DAGToTC0_weights {n : ℕ} :
    ∀ {d w : ℕ} (C : AC0DAG n d w), (ac0DAGToTC0 C).WeightsBoundedBy 1
  | 0, _, .base => trivial
  | _ + 1, _, .layer prev L => by
      refine ⟨ac0DAGToTC0_weights prev, fun g p hp => ?_⟩
      simp only [ac0LayerToTC0, List.mem_map] at hp
      rcases hp with ⟨_, _, rfl⟩
      simp

private theorem ac0DAGToTC0_evalWire {n : ℕ} (x : Fin n → Bool) :
    ∀ {d w : ℕ} (C : AC0DAG n d w) (g : Fin w),
      (ac0DAGToTC0 C).evalWire x g = C.evalWire x g
  | 0, _, .base, _ => rfl
  | _ + 1, _, .layer prev L, g => by
      simp only [ac0DAGToTC0, TC0DAG.evalWire, AC0DAG.evalWire]
      have hprev : (ac0DAGToTC0 prev).evalWire x = prev.evalWire x :=
        funext fun i => ac0DAGToTC0_evalWire x prev i
      rw [hprev]
      exact ac0LayerToTC0_eval L (prev.evalWire x) g

/-- **`AC⁰ ⊆ TC⁰` Embedding:** Every depth-`d` `AC0Circuit` is computed by a depth-`d` `TC0Circuit`
with exact same gate count `C.size` and unit weights `∈ {+1}`. -/
theorem ac0_embeds_in_TC0 {n d : ℕ} (C : AC0Circuit n d) :
    ∃ T : TC0Circuit n d,
      T.size = C.size ∧ T.WeightsBoundedBy 1 ∧ ∀ x : Fin n → Bool, T.eval x = C.eval x :=
  ⟨ac0DAGToTC0 C, ac0DAGToTC0_size C, ac0DAGToTC0_weights C,
    fun x => ac0DAGToTC0_evalWire x C 0⟩

/-! ### Universal Depth-2 `TC⁰` Telescoping Construction (`linearPredCircuit`) -/

private theorem list_map_finRange_sum :
    ∀ (m : ℕ) (f : Fin m → ℤ), ((List.finRange m).map f).sum = ∑ i : Fin m, f i
  | 0, _ => by simp
  | m + 1, f => by
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (f 0 + ·) (list_map_finRange_sum m (f ∘ Fin.succ))

private theorem weightedSum_map_finRange {m w : ℕ} (wire : Fin m → Fin w) (wt : Fin m → ℤ)
    (prev : Fin w → Bool) :
    weightedSum ((List.finRange m).map fun i => (wire i, wt i)) prev =
      ∑ i : Fin m, if prev (wire i) then wt i else 0 := by
  unfold weightedSum
  rw [List.map_map]
  exact list_map_finRange_sum m (fun i => if prev (wire i) then wt i else 0)

/-- Exact telescoping prefix sum over `Fin M`:
`∑ k : Fin M, (if k.val < a then g (k.val + 1) - g k.val else 0) = g a - g 0` for every `a ≤ M`. -/
private theorem sum_telescope_prefix :
    ∀ (M a : ℕ) (_ha : a ≤ M) (g : ℕ → ℤ),
      (∑ k : Fin M, if k.val < a then g (k.val + 1) - g k.val else 0) = g a - g 0
  | 0, a, ha, g => by
      have ha0 : a = 0 := by omega
      subst ha0
      simp
  | M + 1, a, ha, g => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      by_cases hle : a ≤ M
      · have hnot : ¬ (M < a) := by omega
        simp only [hnot, ↓reduceIte, add_zero]
        exact sum_telescope_prefix M a hle g
      · have haeq : a = M + 1 := by omega
        subst haeq
        have hlt : M < M + 1 := by omega
        simp only [hlt, ↓reduceIte]
        have hcongr :
            (∑ k : Fin M, if k.val < M + 1 then g (k.val + 1) - g k.val else 0) =
              ∑ k : Fin M, if k.val < M then g (k.val + 1) - g k.val else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk1 : k.val < M + 1 := by omega
          have hk2 : k.val < M := k.isLt
          simp [hk1, hk2]
        rw [hcongr, sum_telescope_prefix M M (le_refl M) g]
        ring

/-- Explicit depth-2 `TC⁰` circuit of size `M + 1` deciding `P ((∑ i, if x i then wt i else 0) - lo)`
whenever the linear sum lies in `[lo, lo + M]`.
* Layer 1 (`M` gates): indicators `T_k = [∑ x_i · wt_i ≥ lo + k + 1]` for `k = 0, ..., M - 1`.
* Layer 2 (`1` gate): telescoping difference sum `∑ (g(k + 1) - g(k)) · T_k ≥ 1 - g(0)`,
  where `g(k) = if P k then 1 else 0` (so every Layer-2 weight lies in `{-1, 0, +1}`). -/
def linearPredCircuit (n M : ℕ) (wt : Fin n → ℤ) (lo : ℤ) (P : ℕ → Bool) :
    TC0Circuit n 2 :=
  let g : ℕ → ℤ := fun k => if P k then 1 else 0
  let L1 : TC0Layer (2 * n + 2) M :=
    { inputs := fun _ => (List.finRange n).map fun i => (⟨i.val, by omega⟩, wt i)
      threshold := fun k => lo + (k.val + 1 : ℤ) }
  let L2 : TC0Layer M 1 :=
    { inputs := fun _ => (List.finRange M).map fun k => (k, g (k.val + 1) - g k.val)
      threshold := fun _ => 1 - g 0 }
  .layer (.layer .base L1) L2

theorem linearPredCircuit_size (n M : ℕ) (wt : Fin n → ℤ) (lo : ℤ) (P : ℕ → Bool) :
    (linearPredCircuit n M wt lo P).size = M + 1 := by
  simp [linearPredCircuit, TC0DAG.size]

theorem linearPredCircuit_weightsBounded {n M B : ℕ} (hB : 1 ≤ B) (wt : Fin n → ℤ)
    (hwt : ∀ i : Fin n, (wt i).natAbs ≤ B) (lo : ℤ) (P : ℕ → Bool) :
    (linearPredCircuit n M wt lo P).WeightsBoundedBy B := by
  refine ⟨⟨trivial, ?_⟩, ?_⟩
  · intro _ p hp
    simp only [List.mem_map] at hp
    rcases hp with ⟨i, _, rfl⟩
    exact hwt i
  · intro _ p hp
    simp only [List.mem_map] at hp
    rcases hp with ⟨k, _, rfl⟩
    dsimp only
    cases P (k.val + 1) <;> cases P k.val <;> omega

/-- **Universal Depth-2 `TC⁰` Linear-Sum Predicate Theorem:**
For any linear weights `wt : Fin n → ℤ` whose sum `S(x) = ∑ i, if x i then wt i else 0` lies in
`[lo, lo + M]` for every `x : Fin n → Bool`, and any predicate `P : ℕ → Bool`, the depth-2
threshold circuit `linearPredCircuit n M wt lo P` of exact size `M + 1` computes
`x ↦ P (S(x) - lo).toNat`. -/
theorem linearPredCircuit_eval (n M : ℕ) (wt : Fin n → ℤ) (lo : ℤ) (P : ℕ → Bool)
    (x : Fin n → Bool)
    (hlo : lo ≤ ∑ i : Fin n, if x i then wt i else 0)
    (hhi : (∑ i : Fin n, if x i then wt i else 0) ≤ lo + (M : ℤ)) :
    (linearPredCircuit n M wt lo P).eval x =
      P ((∑ i : Fin n, if x i then wt i else 0) - lo).toNat := by
  set S : ℤ := ∑ i : Fin n, if x i then wt i else 0
  set a : ℕ := (S - lo).toNat
  have ha_eq : (a : ℤ) = S - lo := Int.toNat_of_nonneg (by omega)
  have ha_le : a ≤ M := by omega
  let g : ℕ → ℤ := fun k => if P k then 1 else 0
  -- Evaluate Layer 1 wire `k : Fin M`.
  have hL1 : ∀ k : Fin M,
      (TC0DAG.layer (TC0DAG.base (n := n))
        { inputs := fun _ : Fin M => (List.finRange n).map fun i => (⟨i.val, by omega⟩, wt i)
          threshold := fun k => lo + (k.val + 1 : ℤ) }).evalWire x k = decide (k.val < a) := by
    intro k
    change decide (lo + (k.val + 1 : ℤ) ≤
      weightedSum ((List.finRange n).map fun i => (⟨i.val, by omega⟩, wt i))
        (TC0DAG.base.evalWire x)) = decide (k.val < a)
    rw [weightedSum_map_finRange]
    have hsum :
        (∑ i : Fin n, if TC0DAG.base.evalWire x ⟨i.val, by omega⟩ then wt i else 0) = S := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [TC0DAG.evalWire, i.isLt]
    rw [hsum]
    have hiff : lo + (k.val + 1 : ℤ) ≤ S ↔ k.val < a := by omega
    exact decide_eq_decide.mpr hiff
  -- Evaluate Layer 2 output wire `0 : Fin 1`.
  change decide (1 - g 0 ≤
    weightedSum ((List.finRange M).map fun k => (k, g (k.val + 1) - g k.val))
      ((TC0DAG.layer (TC0DAG.base (n := n))
        { inputs := fun _ : Fin M => (List.finRange n).map fun i => (⟨i.val, by omega⟩, wt i)
          threshold := fun k => lo + (k.val + 1 : ℤ) }).evalWire x)) = P a
  rw [weightedSum_map_finRange]
  have hsum2 :
      (∑ k : Fin M,
        if (TC0DAG.layer (TC0DAG.base (n := n))
          { inputs := fun _ : Fin M => (List.finRange n).map fun i => (⟨i.val, by omega⟩, wt i)
            threshold := fun k => lo + (k.val + 1 : ℤ) }).evalWire x k
        then g (k.val + 1) - g k.val else 0) = g a - g 0 := by
    have hcongr :
        (∑ k : Fin M,
          if (TC0DAG.layer (TC0DAG.base (n := n))
            { inputs := fun _ : Fin M => (List.finRange n).map fun i => (⟨i.val, by omega⟩, wt i)
              threshold := fun k => lo + (k.val + 1 : ℤ) }).evalWire x k
          then g (k.val + 1) - g k.val else 0) =
        ∑ k : Fin M, if k.val < a then g (k.val + 1) - g k.val else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hL1 k]
      simp
    rw [hcongr]
    exact sum_telescope_prefix M a ha_le g
  rw [hsum2]
  cases hPa : P a <;> simp [g, hPa]

/-! ### Constructive Collapse of Symmetric Functions, `Parity`, `MOD_r`, `MOD_3`, and `divBy3` into Depth-2 `TC⁰` -/

private theorem countP_finRange_int {n : ℕ} (x : Fin n → Bool) :
    (((List.finRange n).countP fun i => x i) : ℤ) = ∑ i : Fin n, if x i then (1 : ℤ) else 0 := by
  have h1 := list_map_finRange_sum n (fun i => if x i then (1 : ℤ) else 0)
  rw [← h1]
  have hgo : ∀ l : List (Fin n),
      ((l.countP fun i => x i) : ℤ) = (l.map fun i => if x i then (1 : ℤ) else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
        simp only [List.countP_cons, List.map_cons, List.sum_cons]
        cases x a
        · simp [ih]
        · simp [ih, add_comm]
  exact hgo (List.finRange n)

/-- **Every Symmetric Boolean Function Is in Depth-2 Unit-Weight `TC⁰`:**
For any `n` and any predicate `P : ℕ → Bool` on Hamming weight, there exists a depth-`2` `TC⁰`
circuit of exact size `n + 1` with all weights in `{-1, 0, +1}` computing
`x ↦ P (hammingWeight x)`. -/
theorem symmetric_in_TC0_depth2 (n : ℕ) (P : ℕ → Bool) :
    ∃ C : TC0Circuit n 2,
      C.size = n + 1 ∧
      C.WeightsBoundedBy 1 ∧
      ∀ x : Fin n → Bool, C.eval x = P ((List.finRange n).countP fun i => x i) := by
  refine ⟨linearPredCircuit n n (fun _ => 1) 0 P,
    linearPredCircuit_size n n (fun _ => 1) 0 P,
    linearPredCircuit_weightsBounded (le_refl 1) (fun _ => 1) (fun _ => by decide) 0 P, ?_⟩
  intro x
  have hS : (∑ i : Fin n, if x i then (1 : ℤ) else 0) =
      (((List.finRange n).countP fun i => x i) : ℤ) := (countP_finRange_int x).symm
  have hlo : (0 : ℤ) ≤ ∑ i : Fin n, if x i then (1 : ℤ) else 0 := by
    rw [hS]; exact Int.natCast_nonneg _
  have hhi : (∑ i : Fin n, if x i then (1 : ℤ) else 0) ≤ 0 + (n : ℤ) := by
    rw [hS, zero_add]
    exact_mod_cast (le_trans List.countP_le_length (by simp) :
      ((List.finRange n).countP fun i => x i) ≤ n)
  rw [linearPredCircuit_eval n n (fun _ => 1) 0 P x hlo hhi, hS, sub_zero, Int.toNat_natCast]

/-- **Exact-Weight Indicator in Depth-2 Unit-Weight `TC⁰`:**
Testing whether the Hamming weight of `x : Fin n → Bool` equals `k` lies in depth-`2` `TC⁰` with
size `n + 1` and all weights in `{-1, 0, +1}`. -/
theorem exactWeight_in_TC0_depth2 (n k : ℕ) :
    ∃ C : TC0Circuit n 2,
      C.size = n + 1 ∧
      C.WeightsBoundedBy 1 ∧
      ∀ x : Fin n → Bool, C.eval x = decide (((List.finRange n).countP fun i => x i) = k) :=
  symmetric_in_TC0_depth2 n (fun w => decide (w = k))

/-- **`MOD_r` in Depth-2 Unit-Weight `TC⁰` (for EVERY modulus `r`):**
`modRFn r n` is computed by a depth-`2` `TC⁰` circuit of exact size `n + 1` and weights
`∈ {-1, 0, +1}`. -/
theorem modR_in_TC0 (r n : ℕ) :
    ∃ C : TC0Circuit n 2,
      C.size = n + 1 ∧
      C.WeightsBoundedBy 1 ∧
      ∀ x : Fin n → Bool, C.eval x = modRFn r n x :=
  symmetric_in_TC0_depth2 n (fun w => decide (w % r ≠ 0))

/-- **Headline Collapse 1 — `Parity ∈ TC⁰` (Depth `2`, Size `n + 1`):**
While `AC0Floor.parity_not_in_AC0` and `AC0ModFloor.parity_not_in_AC0Mod` prove exponential lower
bounds for `Parity` against `AC⁰` and `AC⁰[q]` (every odd prime `q`), `Parity n` collapses into
depth-`2` `TC⁰` with exact gate count `n + 1` and weights in `{-1, 0, +1}`. -/
theorem parity_in_TC0 (n : ℕ) :
    ∃ C : TC0Circuit n 2, C.size = n + 1 ∧ ∀ x : Fin n → Bool, C.eval x = parityFn n x := by
  obtain ⟨C, hsize, _, heval⟩ := modR_in_TC0 2 n
  refine ⟨C, hsize, fun x => ?_⟩
  rw [heval x, modRFn_two_eq_parityFn]

/-- **Headline Collapse 2 — `MOD_3 ∈ TC⁰` (Depth `2`, Size `n + 1`):**
While `AC0ModFloor.mod3_not_in_AC0Xor` proves exponential lower bounds for `modRFn 3` against
`AC⁰[2]` (with unbounded `XOR` gates), `modRFn 3 n` collapses into depth-`2` `TC⁰` with exact
gate count `n + 1` and weights in `{-1, 0, +1}`. -/
theorem mod3_in_TC0 (n : ℕ) :
    ∃ C : TC0Circuit n 2, C.size = n + 1 ∧ ∀ x : Fin n → Bool, C.eval x = modRFn 3 n x := by
  obtain ⟨C, hsize, _, heval⟩ := modR_in_TC0 3 n
  exact ⟨C, hsize, heval⟩

/-- Complement `mod3Fn` (Hamming weight divisible by `3`) also collapses into depth-`2` `TC⁰`
with exact size `n + 1`. -/
theorem mod3Div_in_TC0 (n : ℕ) :
    ∃ C : TC0Circuit n 2, C.size = n + 1 ∧ ∀ x : Fin n → Bool, C.eval x = mod3Fn n x := by
  obtain ⟨C, hsize, _, heval⟩ := symmetric_in_TC0_depth2 n (fun w => decide (w % 3 = 0))
  exact ⟨C, hsize, heval⟩

/-- Alternating signs `(-1)^j ∈ {-1, +1}` witnessing `2^j ≡ (-1)^j (mod 3)`. -/
def altSign (j : ℕ) : ℤ :=
  if j % 2 = 0 then 1 else -1

private theorem three_dvd_two_pow_sub_altSign :
    ∀ j : ℕ, (3 : ℤ) ∣ (((2 ^ j : ℕ) : ℤ) - altSign j)
  | 0 => by simp [altSign]
  | j + 1 => by
      obtain ⟨q, hq⟩ := three_dvd_two_pow_sub_altSign j
      have hsign : altSign (j + 1) = -altSign j := by
        unfold altSign
        have hmod := Nat.mod_two_eq_zero_or_one j
        rcases hmod with h0 | h0 <;> simp [h0, Nat.add_mod]
      refine ⟨2 * q + altSign j, ?_⟩
      rw [hsign, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
      linarith

private theorem three_dvd_decodeNat_sub_altSum {m : ℕ} (bits : Fin m → Bool) :
    (3 : ℤ) ∣
      ((decodeNat bits : ℤ) - ∑ j : Fin m, if bits j then altSign j.val else 0) := by
  unfold decodeNat
  rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  cases h : bits j
  · simp
  · simp only [↓reduceIte]
    exact three_dvd_two_pow_sub_altSign j.val

private theorem altSum_bounds {m : ℕ} (bits : Fin m → Bool) :
    -(m : ℤ) ≤ (∑ j : Fin m, if bits j then altSign j.val else 0) ∧
      (∑ j : Fin m, if bits j then altSign j.val else 0) ≤ (m : ℤ) := by
  have hlo : (∑ _j : Fin m, (-1 : ℤ)) ≤ ∑ j : Fin m, if bits j then altSign j.val else 0 :=
    Finset.sum_le_sum fun j _ => by
      cases bits j <;> unfold altSign <;> split_ifs <;> omega
  have hhi : (∑ j : Fin m, if bits j then altSign j.val else 0) ≤ ∑ _j : Fin m, (1 : ℤ) :=
    Finset.sum_le_sum fun j _ => by
      cases bits j <;> unfold altSign <;> split_ifs <;> omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
  constructor <;> linarith

/-- **Binary Divisibility by 3 ∈ Unit-Weight Depth-2 `TC⁰` (`divBy3_in_TC0_unitWeights`):**
Using `2 ^ j ≡ (-1) ^ j (mod 3)`, testing `decodeNat bits % 3 = 0` on `m`-bit binary integers
lies in depth-`2` `TC⁰` with exact gate count `2 * m + 1` and ALL weights in `{-1, 0, +1}`. -/
theorem divBy3_in_TC0_unitWeights (m : ℕ) :
    ∃ C : TC0Circuit m 2,
      C.size = 2 * m + 1 ∧
      C.WeightsBoundedBy 1 ∧
      ∀ bits : Fin m → Bool, C.eval bits = decide (decodeNat bits % 3 = 0) := by
  let wt : Fin m → ℤ := fun j => altSign j.val
  let P : ℕ → Bool := fun a => decide (a % 3 = m % 3)
  have hwt : ∀ j : Fin m, (wt j).natAbs ≤ 1 := fun j => by
    dsimp only [wt]; unfold altSign; split_ifs <;> decide
  refine ⟨linearPredCircuit m (2 * m) wt (-(m : ℤ)) P,
    linearPredCircuit_size m (2 * m) wt (-(m : ℤ)) P,
    linearPredCircuit_weightsBounded (le_refl 1) wt hwt (-(m : ℤ)) P, ?_⟩
  intro bits
  obtain ⟨hlo, hhi⟩ := altSum_bounds bits
  have hhi' : (∑ j : Fin m, if bits j then wt j else 0) ≤ -(m : ℤ) + ((2 * m : ℕ) : ℤ) := by
    dsimp only [wt]
    push_cast
    linarith
  rw [linearPredCircuit_eval m (2 * m) wt (-(m : ℤ)) P bits hlo hhi']
  set S : ℤ := ∑ j : Fin m, if bits j then altSign j.val else 0
  set a : ℕ := (S - -(m : ℤ)).toNat
  have ha_eq : (a : ℤ) = S + (m : ℤ) := by
    have hnonneg : 0 ≤ S - -(m : ℤ) := by linarith
    have h := Int.toNat_of_nonneg hnonneg
    linarith
  obtain ⟨q, hq⟩ := three_dvd_decodeNat_sub_altSum bits
  have hmod_int : ((decodeNat bits + m : ℕ) : ℤ) % 3 = (a : ℤ) % 3 := by
    have h1 : ((decodeNat bits + m : ℕ) : ℤ) = (a : ℤ) + 3 * q := by
      push_cast; linarith
    rw [h1, Int.add_mul_emod_self_left]
  have hmod_nat : (decodeNat bits + m) % 3 = a % 3 := by
    exact_mod_cast hmod_int
  dsimp only [P]
  refine decide_eq_decide.mpr ?_
  rw [← hmod_nat, Nat.add_mod]
  have hd : decodeNat bits % 3 < 3 := Nat.mod_lt _ (by decide)
  have hm : m % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

/-- **Headline Collapse 3 — Binary Divisibility by 3 ∈ `TC⁰` (Depth `2`, Size `≤ 2 * m + 2`):**
While `AC0ECBridge.divBy3_not_in_AC0` and `AC0ECBridge.divBy3_not_in_AC0Xor` prove exponential lower
bounds for testing `N % 3 = 0` on binary integers against `AC⁰` and `AC⁰[2]`, binary divisibility
by `3` on `m`-bit integers collapses into depth-`2` `TC⁰` with `≤ 2 * m + 2` gates (in fact
`2 * m + 1` gates with all weights in `{-1, 0, +1}`). -/
theorem divBy3_in_TC0 (m : ℕ) :
    ∃ C : TC0Circuit m 2,
      C.size ≤ 2 * m + 2 ∧
      ∀ bits : Fin m → Bool, C.eval bits = decide (decodeNat bits % 3 = 0) := by
  obtain ⟨C, hsize, _, heval⟩ := divBy3_in_TC0_unitWeights m
  exact ⟨C, by omega, heval⟩

/-! ## 2. Range Avoidance (`Avoid`) & Korten's Non-Natural Lower-Bound Bridge -/

/-- Output string `y : Fin k → Bool` **avoids the range** of `Cslib` Boolean circuit
`G : BoolCircuit m k`: no input `x : Fin m → Bool` evaluates under `G` to `y`. -/
def AvoidsRange {m k : ℕ} (G : BoolCircuit m k) (y : Fin k → Bool) : Prop :=
  ∀ x : Fin m → Bool, evalBool G x ≠ y

/-- **Range Avoidance Existence (`Avoid` is a total search problem):**
For every stretching `Cslib` Boolean circuit `G : BoolCircuit m k` with `m < k`, there exists an
output string `y : Fin k → Bool` avoiding the range of `G`. Proved directly via
`Compression.lossless_incompressibility`. -/
theorem rangeAvoidance_exists {m k : ℕ} (hmk : m < k) (G : BoolCircuit m k) :
    ∃ y : Fin k → Bool, AvoidsRange G y := by
  by_contra hno
  push Not at hno
  unfold AvoidsRange at hno
  push Not at hno
  let enc : (Fin k → Bool) → (Fin m → Bool) := fun y => Classical.choose (hno y)
  have hdec : ∀ y : Fin k → Bool, evalBool G (enc y) = y := fun y => Classical.choose_spec (hno y)
  have hle := lossless_incompressibility enc (evalBool G) hdec
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have hlt : 2 ^ m < 2 ^ k := Nat.pow_lt_pow_right (by decide) hmk
  omega

/-- A Boolean function `f : (Fin ℓ → Bool) → Bool` is computable by a `Cslib` De Morgan
`BoolCircuit ℓ 1` of size at most `s`. -/
def ComputableInSize (ℓ s : ℕ) (f : (Fin ℓ → Bool) → Bool) : Prop :=
  ∃ C : BoolCircuit ℓ 1, C.size ≤ s ∧ ∀ x : Fin ℓ → Bool, evalBool C x 0 = f x

/-- `RangeAvoidance.ComputableInSize` coincides identically with `NaturalProofs.ComputableInSize`. -/
theorem computableInSize_iff_naturalProofs (ℓ s : ℕ) (f : (Fin ℓ → Bool) → Bool) :
    ComputableInSize ℓ s f ↔ NaturalProofs.ComputableInSize s f :=
  Iff.rfl

/-- Unpack a `2 ^ ℓ`-bit vector `y : Fin (2 ^ ℓ) → Bool` into its Boolean function
`x ↦ y ⟨decodeNat x, _⟩`. -/
def unpackTruthTable {ℓ : ℕ} (y : Fin (2 ^ ℓ) → Bool) : (Fin ℓ → Bool) → Bool :=
  fun x => y ⟨decodeNat x, decodeNat_lt_two_pow x⟩

/-- `G : BoolCircuit m (2 ^ ℓ)` is a **Truth-Table Generator** for size-`s` Boolean circuits on
`ℓ` inputs if every Boolean function computable in size `≤ s` is generated by some `m`-bit seed. -/
def IsTruthTableGen (ℓ s m : ℕ) (G : BoolCircuit m (2 ^ ℓ)) : Prop :=
  ∀ f : (Fin ℓ → Bool) → Bool, ComputableInSize ℓ s f →
    ∃ seed : Fin m → Bool,
      ∀ x : Fin ℓ → Bool, evalBool G seed ⟨decodeNat x, decodeNat_lt_two_pow x⟩ = f x

/-- **Korten's Non-Natural Lower-Bound Bridge (`avoid_truthTableGen_gives_circuit_floor`):**
If `G : BoolCircuit m (2 ^ ℓ)` is a truth-table generator for size-`s` circuits and `y` avoids the
range of `G`, then `f_y := unpackTruthTable y` is NOT computable by ANY `Cslib` `BoolCircuit ℓ 1`
of size `≤ s` (`∀ C, (∀ x, evalBool C x 0 = f_y x) → s < C.size`).

Unlike Razborov–Rudich natural proofs (`NaturalProofs.razborov_rudich_natural_proofs_barrier`),
finding a single avoidance witness `y` requires NO Large truth-table distinguisher. -/
theorem avoid_truthTableGen_gives_circuit_floor {ℓ s m : ℕ}
    (G : BoolCircuit m (2 ^ ℓ)) (y : Fin (2 ^ ℓ) → Bool)
    (hGen : IsTruthTableGen ℓ s m G) (hAvoid : AvoidsRange G y) :
    ¬ ComputableInSize ℓ s (unpackTruthTable y) ∧
      ∀ C : BoolCircuit ℓ 1, (∀ x : Fin ℓ → Bool, evalBool C x 0 = unpackTruthTable y x) →
        s < C.size := by
  have hnot : ¬ ComputableInSize ℓ s (unpackTruthTable y) := by
    intro hcomp
    obtain ⟨seed, hseed⟩ := hGen (unpackTruthTable y) hcomp
    apply hAvoid seed
    funext i
    have h1 := hseed (encodeNat ℓ i.val)
    have hidx : (⟨decodeNat (encodeNat ℓ i.val), decodeNat_lt_two_pow (encodeNat ℓ i.val)⟩ :
        Fin (2 ^ ℓ)) = i := Fin.ext (decodeNat_encodeNat ℓ i.val i.isLt)
    simpa [unpackTruthTable, hidx] using h1
  refine ⟨hnot, fun C hC => ?_⟩
  by_contra hle
  exact hnot ⟨C, by omega, hC⟩

/-- **Range Avoidance ⇒ Hard Function Existence (`rangeAvoidance_implies_hard_function_exists`):**
Combining `rangeAvoidance_exists` with `avoid_truthTableGen_gives_circuit_floor`: whenever a
size-`s` truth-table generator `G : BoolCircuit m (2 ^ ℓ)` stretches (`m < 2 ^ ℓ`), there
unconditionally exists a Boolean function on `ℓ` bits requiring `Cslib` `BoolCircuit ℓ 1`
size strictly greater than `s`. -/
theorem rangeAvoidance_implies_hard_function_exists {ℓ s m : ℕ}
    (hm : m < 2 ^ ℓ) (G : BoolCircuit m (2 ^ ℓ)) (hGen : IsTruthTableGen ℓ s m G) :
    ∃ f : (Fin ℓ → Bool) → Bool,
      ¬ ComputableInSize ℓ s f ∧
      ∀ C : BoolCircuit ℓ 1, (∀ x : Fin ℓ → Bool, evalBool C x 0 = f x) → s < C.size := by
  obtain ⟨y, hy⟩ := rangeAvoidance_exists hm G
  exact ⟨unpackTruthTable y, avoid_truthTableGen_gives_circuit_floor G y hGen hy⟩

/-! ## 3. Unconditional Shannon Counting Lower Bound on `Cslib` `BoolCircuit` -/

/-- Code for one De Morgan gate: one of the `5` `Boolean.Op` constructors plus up to two wire
indices in `Fin (ℓ + s + 1)`. -/
abbrev GateCode (ℓ s : ℕ) : Type :=
  Boolean.Op × Fin (ℓ + s + 1) × Fin (ℓ + s + 1)

/-- Finite code space representing any single-output `Cslib` `BoolCircuit ℓ 1` of size `≤ s`:
an output wire index plus `s` gate codes. -/
abbrev CircuitCode (ℓ s : ℕ) : Type :=
  Fin (ℓ + s + 1) × (Fin s → GateCode ℓ s)

/-- Exact cardinality of `CircuitCode ℓ s`: `(ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s`. -/
theorem card_circuitCode (ℓ s : ℕ) :
    Fintype.card (CircuitCode ℓ s) = (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s := by
  simp only [CircuitCode, GateCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Boolean.Op.card]
  ring

/-- Encode a `Cslib` `Wire ℓ g` (`g ≤ s`) as an index in `Fin (ℓ + s + 1)`:
input `i ↦ i.val`, gate `j ↦ ℓ + j.val`. -/
def encodeWire {ℓ g s : ℕ} (hg : g ≤ s) : Wire ℓ g → Fin (ℓ + s + 1)
  | .input i => ⟨i.val, by omega⟩
  | .gate j => ⟨ℓ + j.val, by omega⟩

private theorem encodeWire_val_lt {ℓ g s : ℕ} (hg : g ≤ s) (w : Wire ℓ g) :
    (encodeWire hg w).val < ℓ + g := by
  cases w with
  | input i => dsimp [encodeWire]; omega
  | gate j => dsimp [encodeWire]; omega

private theorem encodeWire_castSucc {ℓ g s : ℕ} (hg : g + 1 ≤ s) (w : Wire ℓ g) :
    (encodeWire hg w.castSucc).val = (encodeWire (by omega : g ≤ s) w).val := by
  cases w <;> rfl

/-- Encode one De Morgan `Line Boolean.signature ℓ k` (`k ≤ s`) into a `GateCode ℓ s`. -/
def encodeLine {ℓ k s : ℕ} (hk : k ≤ s) (line : Line Boolean.signature ℓ k) : GateCode ℓ s :=
  match line with
  | ⟨.const v, _⟩ => (.const v, ⟨0, by omega⟩, ⟨0, by omega⟩)
  | ⟨.not, ws⟩ => (.not, encodeWire hk (ws 0), ⟨0, by omega⟩)
  | ⟨.and, ws⟩ => (.and, encodeWire hk (ws 0), encodeWire hk (ws 1))
  | ⟨.or, ws⟩ => (.or, encodeWire hk (ws 0), encodeWire hk (ws 1))

/-- Encode a `Cslib` De Morgan `Program Boolean.signature ℓ g` (`g ≤ s`) into `Fin s → GateCode ℓ s`,
padding unused gate slots `≥ g` with dummy constants. -/
def encodeProgram {ℓ s : ℕ} :
    ∀ {g : ℕ}, g ≤ s → Program Boolean.signature ℓ g → Fin s → GateCode ℓ s
  | 0, _, .empty, _ => (.const false, ⟨0, by omega⟩, ⟨0, by omega⟩)
  | g + 1, hg, .gate p line, k =>
      if k.val = g then encodeLine (by omega : g ≤ s) line
      else encodeProgram (by omega : g ≤ s) p k

/-- Encode a single-output `Cslib` `BoolCircuit ℓ 1` of size `≤ s` into `CircuitCode ℓ s`. -/
def encodeCircuit {ℓ s : ℕ} (C : BoolCircuit ℓ 1) (hC : C.size ≤ s) : CircuitCode ℓ s :=
  (encodeWire hC (C.outputs 0), encodeProgram hC C.program)

/-- Evaluate wire index `n` of a gate table `gates : Fin s → GateCode ℓ s` on input `x` by
well-founded recursion on `n` (acyclic backward references `a.val < n`, `b.val < n`). -/
def evalCodeWire (ℓ s : ℕ) (gates : Fin s → GateCode ℓ s) (x : Fin ℓ → Bool) : ℕ → Bool
  | n =>
    if h1 : n < ℓ then x ⟨n, h1⟩
    else if h2 : n - ℓ < s then
      match gates ⟨n - ℓ, h2⟩ with
      | (.const v, _, _) => v
      | (.not, a, _) =>
          !(if _ha : a.val < n then evalCodeWire ℓ s gates x a.val else false)
      | (.and, a, b) =>
          (if _ha : a.val < n then evalCodeWire ℓ s gates x a.val else false) &&
          (if _hb : b.val < n then evalCodeWire ℓ s gates x b.val else false)
      | (.or, a, b) =>
          (if _ha : a.val < n then evalCodeWire ℓ s gates x a.val else false) ||
          (if _hb : b.val < n then evalCodeWire ℓ s gates x b.val else false)
    else false

/-- Decode a `CircuitCode ℓ s` into the Boolean truth table `(Fin ℓ → Bool) → Bool` it computes. -/
def decodeCircuit {ℓ s : ℕ} (code : CircuitCode ℓ s) : (Fin ℓ → Bool) → Bool :=
  fun x => evalCodeWire ℓ s code.2 x code.1.val

private theorem evalCodeWire_congr {ℓ s : ℕ}
    (gates₁ gates₂ : Fin s → GateCode ℓ s) (x : Fin ℓ → Bool) (N : ℕ)
    (hagree : ∀ k : Fin s, ℓ + k.val < N → gates₁ k = gates₂ k) :
    ∀ n : ℕ, n < N → evalCodeWire ℓ s gates₁ x n = evalCodeWire ℓ s gates₂ x n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hnN
      rw [evalCodeWire, evalCodeWire]
      split_ifs with h1 h2
      · rfl
      · have hk : ℓ + (⟨n - ℓ, h2⟩ : Fin s).val < N := by dsimp; omega
        rw [hagree ⟨n - ℓ, h2⟩ hk]
        have hrec : ∀ w : Fin (ℓ + s + 1),
            (if w.val < n then evalCodeWire ℓ s gates₁ x w.val else false) =
              (if w.val < n then evalCodeWire ℓ s gates₂ x w.val else false) := by
          intro w
          split_ifs with hw
          · exact ih w.val hw (lt_trans hw hnN)
          · rfl
        rcases gates₂ ⟨n - ℓ, h2⟩ with ⟨op, a, b⟩
        cases op with
        | const v => rfl
        | not => exact congrArg Bool.not (hrec a)
        | and => exact congrArg₂ Bool.and (hrec a) (hrec b)
        | or => exact congrArg₂ Bool.or (hrec a) (hrec b)
      · rfl

private theorem evalCodeWire_encodeProgram {ℓ s : ℕ} (x : Fin ℓ → Bool) :
    ∀ {g : ℕ} (hg : g ≤ s) (p : Program Boolean.signature ℓ g) (w : Wire ℓ g),
      evalCodeWire ℓ s (encodeProgram hg p) x (encodeWire hg w).val =
        p.trace Boolean.interpretation x w
  | 0, hg, .empty, w => by
      cases w with
      | input i =>
          rw [evalCodeWire]
          simp [encodeWire, i.isLt]
      | gate j => exact Fin.elim0 j
  | g + 1, hg, .gate p line, w => by
      have hg' : g ≤ s := by omega
      have hagree : ∀ k : Fin s, ℓ + k.val < ℓ + g →
          encodeProgram hg (.gate p line) k = encodeProgram hg' p k := by
        intro k hk
        have hne : k.val ≠ g := by omega
        simp [encodeProgram, hne]
      have hpref : ∀ n : ℕ, n < ℓ + g →
          evalCodeWire ℓ s (encodeProgram hg (.gate p line)) x n =
            evalCodeWire ℓ s (encodeProgram hg' p) x n :=
        evalCodeWire_congr _ _ x (ℓ + g) hagree
      induction w using Wire.lastCases with
      | castSucc w' =>
          rw [encodeWire_castSucc hg w',
            hpref (encodeWire hg' w').val (encodeWire_val_lt hg' w'),
            evalCodeWire_encodeProgram x hg' p w',
            Program.trace_gate_castSucc]
      | last =>
          have hval : (encodeWire hg (.gate (Fin.last g))).val = ℓ + g := rfl
          rw [hval, evalCodeWire]
          have hnotlt : ¬ (ℓ + g < ℓ) := by omega
          have hsublt : ℓ + g - ℓ < s := by omega
          simp only [hnotlt, ↓reduceDIte, hsublt]
          have hgate : encodeProgram hg (.gate p line) ⟨ℓ + g - ℓ, hsublt⟩ =
              encodeLine hg' line := by
            simp [encodeProgram]
          rw [hgate]
          have htr : (p.gate line).trace Boolean.interpretation x (.gate (Fin.last g)) =
              line.eval Boolean.interpretation x (p.eval Boolean.interpretation x) := by
            change (p.gate line).eval Boolean.interpretation x (Fin.last g) = _
            exact Program.eval_gate_last p line Boolean.interpretation x
          rw [htr]
          rcases line with ⟨op, ws⟩
          cases op with
          | const v =>
              rfl
          | not =>
              have h0lt : (encodeWire hg' (ws 0)).val < ℓ + g := encodeWire_val_lt hg' (ws 0)
              simp only [encodeLine, h0lt, ↓reduceDIte]
              rw [hpref _ h0lt, evalCodeWire_encodeProgram x hg' p (ws 0)]
              rfl
          | and =>
              have h0lt : (encodeWire hg' (ws 0)).val < ℓ + g := encodeWire_val_lt hg' (ws 0)
              have h1lt : (encodeWire hg' (ws 1)).val < ℓ + g := encodeWire_val_lt hg' (ws 1)
              simp only [encodeLine, h0lt, h1lt, ↓reduceDIte]
              rw [hpref _ h0lt, hpref _ h1lt,
                evalCodeWire_encodeProgram x hg' p (ws 0),
                evalCodeWire_encodeProgram x hg' p (ws 1)]
              rfl
          | or =>
              have h0lt : (encodeWire hg' (ws 0)).val < ℓ + g := encodeWire_val_lt hg' (ws 0)
              have h1lt : (encodeWire hg' (ws 1)).val < ℓ + g := encodeWire_val_lt hg' (ws 1)
              simp only [encodeLine, h0lt, h1lt, ↓reduceDIte]
              rw [hpref _ h0lt, hpref _ h1lt,
                evalCodeWire_encodeProgram x hg' p (ws 0),
                evalCodeWire_encodeProgram x hg' p (ws 1)]
              rfl

/-- Exact round-trip soundness of `encodeCircuit` / `decodeCircuit`: every `Cslib` `BoolCircuit ℓ 1`
of size `≤ s` decodes back to its exact truth table `(Fin ℓ → Bool) → Bool`. -/
theorem decodeCircuit_encodeCircuit {ℓ s : ℕ} (C : BoolCircuit ℓ 1) (hC : C.size ≤ s) :
    decodeCircuit (encodeCircuit C hC) = fun x : Fin ℓ → Bool => evalBool C x 0 := by
  funext x
  exact evalCodeWire_encodeProgram x hC C.program (C.outputs 0)

/-- **Tight Counting Bound on `Cslib` `BoolCircuit` Truth Tables (`card_boolCircuit_truthTables_le`):**
At most `(ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s` distinct Boolean functions on `ℓ` bits are
computable by `Cslib` `BoolCircuit ℓ 1` circuits of size `≤ s`. Proved via
`RhoFloor.Compression.card_recovered_le` over `CircuitCode ℓ s`. -/
theorem card_boolCircuit_truthTables_le (ℓ s : ℕ) :
    open Classical in
    (Finset.univ.filter fun f : (Fin ℓ → Bool) → Bool => ComputableInSize ℓ s f).card ≤
      (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s := by
  classical
  let defaultCode : CircuitCode ℓ s :=
    (⟨0, by omega⟩, fun _ => (.const false, ⟨0, by omega⟩, ⟨0, by omega⟩))
  let enc : ((Fin ℓ → Bool) → Bool) → CircuitCode ℓ s := fun f =>
    if h : ComputableInSize ℓ s f then
      encodeCircuit (Classical.choose h) (Classical.choose_spec h).1
    else defaultCode
  have hsub :
      (Finset.univ.filter fun f : (Fin ℓ → Bool) → Bool => ComputableInSize ℓ s f) ⊆
      (Finset.univ.filter fun f : (Fin ℓ → Bool) → Bool => decodeCircuit (enc f) = f) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    simp only [enc, hf, ↓reduceDIte, decodeCircuit_encodeCircuit]
    funext x
    exact (Classical.choose_spec hf).2 x
  calc (Finset.univ.filter fun f : (Fin ℓ → Bool) → Bool => ComputableInSize ℓ s f).card
      ≤ (Finset.univ.filter fun f : (Fin ℓ → Bool) → Bool => decodeCircuit (enc f) = f).card :=
        Finset.card_le_card hsub
    _ ≤ Fintype.card (CircuitCode ℓ s) := card_recovered_le enc decodeCircuit
    _ = (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s := card_circuitCode ℓ s

/-- **Counting Bound on Size-`s` Computable Boolean Functions (`card_computableInSize_le`):**
`(Finset.univ.filter (ComputableInSize ℓ s)).card ≤ (s + 1) * (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s`. -/
theorem card_computableInSize_le (ℓ s : ℕ) :
    open Classical in
    (Finset.univ.filter fun f : (Fin ℓ → Bool) → Bool => ComputableInSize ℓ s f).card ≤
      (s + 1) * (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s := by
  classical
  calc (Finset.univ.filter fun f : (Fin ℓ → Bool) → Bool => ComputableInSize ℓ s f).card
      ≤ (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s := card_boolCircuit_truthTables_le ℓ s
    _ = 1 * ((ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s) := (one_mul _).symm
    _ ≤ (s + 1) * ((ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = (s + 1) * (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s := by ring

/-- **Unconditional Shannon Counting Lower Bound on `Cslib` `BoolCircuit`
(`shannon_boolCircuit_lower_bound`):**
Whenever `(s + 1) * (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s < 2 ^ (2 ^ ℓ)`, there exists a Boolean
function `f : (Fin ℓ → Bool) → Bool` that CANNOT be computed by any `Cslib` `BoolCircuit ℓ 1` of
size `≤ s` (every circuit computing `f` satisfies `s < C.size`). -/
theorem shannon_boolCircuit_lower_bound {ℓ s : ℕ}
    (h : (s + 1) * (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s < 2 ^ (2 ^ ℓ)) :
    ∃ f : (Fin ℓ → Bool) → Bool,
      ¬ ComputableInSize ℓ s f ∧
      ∀ C : BoolCircuit ℓ 1, (∀ x : Fin ℓ → Bool, evalBool C x 0 = f x) → s < C.size := by
  classical
  have hex : ∃ f : (Fin ℓ → Bool) → Bool, ¬ ComputableInSize ℓ s f := by
    by_contra hall
    push Not at hall
    have hfilt :
        (Finset.univ.filter fun f : (Fin ℓ → Bool) → Bool => ComputableInSize ℓ s f) =
          Finset.univ := Finset.filter_true_of_mem fun f _ => hall f
    have hle := card_computableInSize_le ℓ s
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hle
    omega
  obtain ⟨f, hf⟩ := hex
  refine ⟨f, hf, fun C hC => ?_⟩
  by_contra hle
  exact hf ⟨C, by omega, hC⟩

private theorem eight_mul_lt_two_pow : ∀ ℓ : ℕ, 6 ≤ ℓ → 8 * ℓ < 2 ^ ℓ
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, _ => by decide
  | k + 7, _ => by
      have ih := eight_mul_lt_two_pow (k + 6) (by omega)
      rw [pow_succ']
      omega

/-- **Asymptotic Exponential Shannon Lower Bound (`shannon_boolCircuit_asymptotic`):**
For EVERY `ℓ ≥ 6`, there exists a Boolean function `f : (Fin ℓ → Bool) → Bool` requiring strictly
more than **`2 ^ ℓ / (4 * ℓ)`** De Morgan gates in `Cslib` `BoolCircuit ℓ 1`. -/
theorem shannon_boolCircuit_asymptotic (ℓ : ℕ) (hℓ : 6 ≤ ℓ) :
    ∃ f : (Fin ℓ → Bool) → Bool,
      ¬ ComputableInSize ℓ (2 ^ ℓ / (4 * ℓ)) f ∧
      ∀ C : BoolCircuit ℓ 1,
        (∀ x : Fin ℓ → Bool, evalBool C x 0 = f x) → 2 ^ ℓ / (4 * ℓ) < C.size := by
  set s := 2 ^ ℓ / (4 * ℓ)
  have h8 : 8 * ℓ < 2 ^ ℓ := eight_mul_lt_two_pow ℓ hℓ
  have hmul : 4 * ℓ * s ≤ 2 ^ ℓ := Nat.mul_div_le (2 ^ ℓ) (4 * ℓ)
  have h2s : 2 * s ≤ 2 ^ ℓ := by
    have : 2 * s ≤ 4 * ℓ * s := Nat.mul_le_mul_right s (by omega)
    exact le_trans this hmul
  have hls : ℓ + s + 1 ≤ 2 ^ ℓ := by omega
  have hs1 : s + 1 ≤ 2 ^ ℓ := by omega
  have h5 : 5 * (ℓ + s + 1) ^ 2 ≤ 2 ^ (2 * ℓ + 3) := by
    calc 5 * (ℓ + s + 1) ^ 2
        ≤ 8 * (2 ^ ℓ) ^ 2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hls 2)
      _ = 2 ^ 3 * 2 ^ (2 * ℓ) := by rw [← pow_mul, mul_comm ℓ 2]; norm_num
      _ = 2 ^ (2 * ℓ + 3) := by rw [← pow_add, add_comm]
  have hprod : (s + 1) * (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s ≤
      2 ^ (2 * ℓ + (2 * ℓ + 3) * s) := by
    calc (s + 1) * (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s
        ≤ 2 ^ ℓ * 2 ^ ℓ * (2 ^ (2 * ℓ + 3)) ^ s :=
          Nat.mul_le_mul (Nat.mul_le_mul hs1 hls) (Nat.pow_le_pow_left h5 s)
      _ = 2 ^ (2 * ℓ + (2 * ℓ + 3) * s) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1; ring
  have hexp : 2 * ℓ + (2 * ℓ + 3) * s < 2 ^ ℓ := by
    have h12 : (8 * ℓ + 12) * s ≤ 12 * ℓ * s := Nat.mul_le_mul_right s (by omega)
    have h4 : 4 * (2 * ℓ + (2 * ℓ + 3) * s) < 4 * 2 ^ ℓ := by linarith
    omega
  exact shannon_boolCircuit_lower_bound
    (lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by decide) hexp))

/-- **Concrete `ℓ = 16` Shannon Lower Bound (`shannon_boolCircuit_16`):**
There exists a 16-variable Boolean function requiring strictly more than `1024` gates in every
`Cslib` De Morgan `BoolCircuit 16 1`. -/
theorem shannon_boolCircuit_16 :
    ∃ f : (Fin 16 → Bool) → Bool,
      ¬ ComputableInSize 16 1024 f ∧
      ∀ C : BoolCircuit 16 1, (∀ x : Fin 16 → Bool, evalBool C x 0 = f x) → 1024 < C.size := by
  simpa using shannon_boolCircuit_asymptotic 16 (by decide)

end RhoFloor.RangeAvoidance
