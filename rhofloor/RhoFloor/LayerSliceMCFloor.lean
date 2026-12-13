module

public import RhoFloor.ShadowDimensionFloor
public import RhoFloor.PTFDeg8All256Push
public import RhoFloor.ConcreteCircuitPush4
public import RhoFloor.EquivariantCutFloor
public import RhoFloor.BatchCurveTensorFloor

/-!
# Multiplicative Complexity (`MC`), Unbounded-Depth Free-`XOR` Curve Floors, Valiant Layer-Slicing, and Superlinear Direct-Sum Back-Transfer

This module develops four compounding pillars linking alternative Boolean circuit designs
(multiplicative complexity `MC` with free `XOR`, and Valiant layer-sliced circuits) directly to
our verified shadow-dimension, sign-rank, polynomial-threshold, GLV-coupling, and batch-routing
lower bounds on Bitcoin's `secp256k1` and all five audited `secp384k1` candidates:

1. **Section 1 — Multiplicative Complexity (`MCCircuit`) & Exact Bidirectional Equivalence Bridges:**
   * Defines `MCAffine`, `MCGate`, `MCProgram`, and `MCCircuit n m`, where every `AND` gate
     multiplies two arbitrary `𝔽₂`-affine combinations of primary inputs and strictly earlier
     `AND` gates, every output is an arbitrary `𝔽₂`-affine combination, and `XOR`/`XNOR`/`NOT`
     and constants carry cost `0` (`mcSize` = number of `AND` gates).
   * Proves exact bidirectional compilation with BOTH full-16-gate `B2Circuit` (`B_2`) and `Cslib`
     De Morgan `BoolCircuit` (`U_2`):
     - `b2Circuit_to_mcCircuit`: exact evaluation with `mcSize = C.nonlinearGateCount ≤ C.size`.
     - `boolCircuit_to_mcCircuit`: exact evaluation with `mcSize = binaryGateCount C ≤ C.size`.
     - `mcCircuit_to_b2Circuit` (for `0 < n`): exact evaluation with explicit
       `size ≤ k * (2 * (n + k) + 1) + m * (n + k + 1)` and `nonlinearGateCount ≤ k`.
     - `mcCircuit_to_boolCircuit` (for all `n, m`): exact evaluation with explicit
       `size ≤ 4 * (k * (2 * (n + k) + 1) + m * (n + k + 1))`.

2. **Section 2 — Global Potential Functions on `MC` & Unbounded-Depth Free-`XOR` Curve Floors:**
   * **Schnorr–Boyar–Peralta Exact `𝔽₂` Degree Potential:** defines `f2Degree` via
     `FullBasisGateElimFloor.f2MonomialCoeff` and proves `f2Degree_le_mcSize_add_one`
     (`f2Degree (fun x => C.eval x 0) ≤ C.mcSize + 1`) and `mcCircuit_anfDegree_le_mcSize_add_one`
     by peeling the first `AND` gate `g₀ = L₀ ∧ R₀`. Composing with
     `ConcreteCircuitPush4.secp256k1_isValidSecpX_anfDegree_ge_15` yields
     `secp256k1_isValidSecpX_mc_ge_14` (`14 ≤ C.mcSize`, unbounded depth, free `XOR`).
   * **Shadow-Dimension, Sign-Rank, Real-Rank, & Communication Potentials:** splitting the first
     `AND` gate `L₀(u, v) = c_L ⊕ a(u) ⊕ b(v)` into the four disjoint blocks `(a(u), b(v))` proves:
     - `nonnegRank_le_two_mul_four_pow_mc`: `nonnegRank (boolZeroOneMatrix f) ≤ 2 * 4 ^ C.mcSize`
       (and `psdRank (boolZeroOneMatrix f) ≤ 2 * 4 ^ C.mcSize`),
     - `signRank_le_four_pow_mc` & `realRank_sign_le_four_pow_mc`:
       `signRank (boolSignMatrix f) ≤ 4 ^ C.mcSize` and `(boolSignMatrix f).rank ≤ 4 ^ C.mcSize`,
     - `mcCircuit_to_commProtocol`: deterministic two-party communication protocol of depth
       `2 * C.mcSize + 2` and leaf count `4 ^ (C.mcSize + 1)`.
   * **Concrete Unconditional Bitcoin `secp256k1` & `secp384k1` Unbounded-Depth Free-`XOR` Payoffs:**
     - On `secp256k1` split-key inner product (`secpSplitInnerProd` / `splitKeyInnerProd`, under
       ANY encodings including 257-bit compressed and 513-bit uncompressed public keys):
       `64 ≤ C.mcSize` (Forster `signRank`), `127 ≤ C.mcSize` (`ShadowDimensionFloor` sharp
       `2^254` spectral 1-rectangle `nonnegRank`), and `128 ≤ C.mcSize` (exact real rank), plus
       `127 ≤ C.mcSize` on split-key point-sum LSB and public-key equality (`CommunicationFloor`),
       and `35 ≤ C.mcSize` on `secp256k1PatternValid 65536` (`PTFDeg8All256Push`).
     - On `secp384k1` (`secp384k1SplitInnerProd c384` across all five audited
       `allSecp384k1Candidates`, under arbitrary curve-point encodings `encA, encB`):
       `96 ≤ C.mcSize` (Forster `signRank`), `191 ≤ C.mcSize` (`ShadowDimensionFloor` sharp
       `2^382` `nonnegRank`), and `192 ≤ C.mcSize` (exact real rank), certifying the exact
       `+32`-AND (Forster) / `+64`-AND (shadow/rank) jump from `secp256k1` to `secp384k1`.

3. **Section 3 — Valiant Layer-Slicing & Multiplicative "Peel-the-Bottom × Crush-the-Top" Compounding:**
   * Defines `SlicedCircuit n c`, proves exact `B2Circuit` level-slicing (`b2Circuit_slice_at_level`),
     pigeonhole thin-layer existence (`b2Program_exists_thin_layer`), and Valiant's 1977 dyadic
     edge-cut depth-halving theorem (`valiant_dyadic_edge_cut_halves_depth`: deleting a cut of at
     most `2 * g / t` edges drops every path strictly below `2 ^ (t - 1)`).
   * Proves multiplicative shadow-rank & sign-rank compounding across slices
     (`sliced_cut_nonnegRank_mul_bound`, `sliced_pure_mc_nonnegRank_mul_bound`,
     `sliced_skip_mc_nonnegRank_mul_bound`, `sliced_pure_mc_signRank_mul_bound`,
     `sliced_skip_mc_signRank_mul_bound`) with explicit tradeoffs on `secp256k1` and `secp384k1`.
   * Proves multiplicative PTF-degree compounding (`sliced_realPTF_deg_mul_compose`,
     `b2Circuit_exact_real_poly_deg_le_two_pow_depth`), linking directly to `PTFDeg8All256Push`
     (`9 ≤ D_bot * D_top`, `9 ≤ 2 ^ d_bot * D_top`, and `4 ≤ d_bot` for `LTF`/`MAJ ∘ bottom_slab`
     on `isValidSecpXBool`) and `PTFFloor` (`3 ≤ D_bot * D_top` and `2 ≤ d_bot` on `secp256k1`
     discrete-log LSB).

4. **Section 4 — Superlinear Direct-Sum Back-Transfer & Concrete `GLV` / Batch Instantiations:**
   * Builds constructive `m`-fold replication compilers for both `BoolCircuit` and `MCCircuit`,
     proves exact back-transfer laws in `ℕ` and `ℝ`, the linear `÷ m` dilution barrier, and the
     superlinear unbounded-lift criterion (`Filter.Tendsto`), instantiating concretely on
     `BatchCurveTensorFloor`'s `N · c √(log N)` Hadamard routing floor and
     `EquivariantCutFloor.glvTripleOverhead` (`m = 3`, `8537088` threshold).
-/

@[expose] public section

set_option exponentiation.threshold 512

namespace RhoFloor.LayerSliceMCFloor

open scoped BigOperators Matrix
open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.FormulaHittingFloor
open RhoFloor.GoldreichLevin
open RhoFloor.CommunicationFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.ShadowDimensionFloor
open RhoFloor.Secp384k1CurveFloor
open RhoFloor.GateElimSharp
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.ConcreteCircuitPush4
open RhoFloor.PTFFloor
open RhoFloor.QuantumQueryFloor
open RhoFloor.LiftingQueryCommFloor
open RhoFloor.PTFDeg8All256Push
open RhoFloor.EquivariantCutFloor
open RhoFloor.BatchCurveTensorFloor

/-! ## Section 1: Multiplicative Complexity (`MCCircuit`) & Exact `B_2 ↔ MC` / `U_2 ↔ MC` Bridges -/

/-! ### 1.1 `𝔽₂`-Affine Forms (`MCAffine`) -/

/-- An `𝔽₂`-affine linear form `c ⊕ ⨁_i (mask i ∧ v i)` over `k` Boolean wires. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

private theorem boolToZ2_injective {a b : Bool} (h : boolToZ2 a = boolToZ2 b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

namespace MCAffine

/-- Evaluate an `MCAffine k` over `ZMod 2`. -/
def evalZ2 {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : ZMod 2 :=
  boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (v i)

/-- Evaluate an `MCAffine k` as a `Bool`. -/
def eval {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : Bool :=
  z2ToBool (a.evalZ2 v)

theorem boolToZ2_eval {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) :
    boolToZ2 (a.eval v) = a.evalZ2 v :=
  boolToZ2_z2ToBool _

/-- Constant affine form. -/
def constForm {k : ℕ} (c : Bool) : MCAffine k :=
  ⟨c, fun _ => false⟩

/-- Single coordinate affine form `v i`. -/
def var {k : ℕ} (i : Fin k) : MCAffine k :=
  ⟨false, fun j => decide (j = i)⟩

/-- Negate an affine form (`!a(v)`). -/
def not {k : ℕ} (a : MCAffine k) : MCAffine k :=
  ⟨!a.const, a.mask⟩

/-- XOR (sum in `𝔽₂`) of two affine forms. -/
def add {k : ℕ} (a b : MCAffine k) : MCAffine k :=
  ⟨xor a.const b.const, fun i => xor (a.mask i) (b.mask i)⟩

/-- Embed an affine form on `k` wires into `k + 1` wires (ignoring the new last wire). -/
def castSucc {k : ℕ} (a : MCAffine k) : MCAffine (k + 1) :=
  ⟨a.const, Fin.lastCases false a.mask⟩

@[simp] theorem eval_constForm {k : ℕ} (c : Bool) (v : Fin k → Bool) :
    (constForm c).eval v = c := by
  unfold eval evalZ2 constForm
  have hsum : (∑ i : Fin k, boolToZ2 false * boolToZ2 (v i)) = 0 := by
    refine Finset.sum_eq_zero fun _ _ => ?_
    simp [boolToZ2]
  rw [hsum, add_zero]
  exact z2ToBool_boolToZ2 c

@[simp] theorem eval_var {k : ℕ} (i : Fin k) (v : Fin k → Bool) :
    (var i).eval v = v i := by
  unfold eval evalZ2 var
  have hterm : ∀ j : Fin k, boolToZ2 (decide (j = i)) * boolToZ2 (v j) =
      if j = i then boolToZ2 (v i) else 0 := fun j => by
    by_cases hji : j = i
    · subst hji; simp [boolToZ2]
    · simp [hji, boolToZ2]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, boolToZ2, Bool.false_eq_true, zero_add]
  exact z2ToBool_boolToZ2 (v i)

@[simp] theorem eval_add {k : ℕ} (a b : MCAffine k) (v : Fin k → Bool) :
    (a.add b).eval v = xor (a.eval v) (b.eval v) := by
  apply boolToZ2_injective
  rw [boolToZ2_eval, boolToZ2_xor, boolToZ2_eval, boolToZ2_eval]
  unfold evalZ2 add
  rw [boolToZ2_xor]
  have hsum :
      (∑ i : Fin k, boolToZ2 (xor (a.mask i) (b.mask i)) * boolToZ2 (v i)) =
      (∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (v i)) +
      (∑ i : Fin k, boolToZ2 (b.mask i) * boolToZ2 (v i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [boolToZ2_xor, add_mul]
  rw [hsum]
  ring

@[simp] theorem eval_not {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) :
    a.not.eval v = !(a.eval v) := by
  have h1 : a.not = (constForm true).add a := by
    rcases a with ⟨c, m⟩
    unfold not add constForm
    congr 1
    · cases c <;> rfl
    · funext i; exact (Bool.false_xor (m i)).symm
  rw [h1, eval_add, eval_constForm]
  cases a.eval v <;> rfl

@[simp] theorem eval_castSucc {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) (b : Bool) :
    a.castSucc.eval (Fin.snoc v b) = a.eval v := by
  unfold eval evalZ2 castSucc
  congr 2
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_castSucc, boolToZ2,
    Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]

/-- Pull back an affine form along a reindexing of wires `f : Fin k₁ → Fin k₂` (by summing masks
over preimages, or simply via composition on affine forms below). More generally, compose an
affine form `a : MCAffine k` with an environment `env : Fin k → MCAffine m`. -/
def bind {k m : ℕ} (a : MCAffine k) (env : Fin k → MCAffine m) : MCAffine m :=
  ⟨z2ToBool (boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (env i).const),
   fun j => z2ToBool (∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 ((env i).mask j))⟩

@[simp] theorem eval_bind {k m : ℕ} (a : MCAffine k) (env : Fin k → MCAffine m)
    (v : Fin m → Bool) :
    (a.bind env).eval v = a.eval (fun i => (env i).eval v) := by
  apply boolToZ2_injective
  rw [boolToZ2_eval, boolToZ2_eval]
  unfold evalZ2 bind
  simp_rw [boolToZ2_z2ToBool, boolToZ2_eval, evalZ2, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hterm :
      (∑ i : Fin k, ∑ j : Fin m, boolToZ2 (a.mask i) * boolToZ2 ((env i).mask j) * boolToZ2 (v j)) =
      ∑ i : Fin k, boolToZ2 (a.mask i) * ∑ j : Fin m, boolToZ2 ((env i).mask j) * boolToZ2 (v j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hterm]
  ring

/-- Substitute wire index `n` (the first `AND` gate in `Fin (n + (g + 1))`) with an affine form
`r : MCAffine n` over the primary inputs, producing an affine form on `Fin (n + g)`. -/
def substFirst {n g : ℕ} (a : MCAffine (n + (g + 1))) (r : MCAffine n) : MCAffine (n + g) :=
  a.bind fun idx =>
    if hlt : idx.val < n then
      var ⟨idx.val, by omega⟩
    else if heq : idx.val = n then
      { const := r.const
        mask := fun j => if hj : j.val < n then r.mask ⟨j.val, hj⟩ else false }
    else
      var ⟨idx.val - 1, by omega⟩

/-- Insert a single bit `b` at index `n` inside a wire vector `w : Fin (n + g) → Bool`. -/
def insertAtN {n g : ℕ} (b : Bool) (w : Fin (n + g) → Bool) : Fin (n + (g + 1)) → Bool :=
  fun idx =>
    if hlt : idx.val < n then w ⟨idx.val, by omega⟩
    else if heq : idx.val = n then b
    else w ⟨idx.val - 1, by omega⟩

theorem insertAtN_zero {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    insertAtN (g := 0) b x = Fin.snoc x b := by
  funext idx
  unfold insertAtN
  by_cases hlt : idx.val < n
  · have hcast : idx = Fin.castSucc ⟨idx.val, hlt⟩ := Fin.ext rfl
    simp only [hlt, ↓reduceDIte]
    conv_rhs => rw [hcast, Fin.snoc_castSucc]
  · have heq : idx.val = n := by omega
    have hlast : idx = Fin.last n := Fin.ext heq
    simp only [heq, Nat.lt_irrefl, ↓reduceDIte]
    conv_rhs => rw [hlast, Fin.snoc_last]

theorem insertAtN_snoc {n g : ℕ} (b last : Bool) (w : Fin (n + g) → Bool) :
    insertAtN (g := g + 1) b (Fin.snoc w last) = Fin.snoc (insertAtN (g := g) b w) last := by
  funext idx
  have hidx_lt : idx.val < n + g + 2 := by
    have := idx.isLt; omega
  unfold insertAtN
  by_cases hlt : idx.val < n
  · have hlt1 : idx.val < n + g + 1 := by omega
    have h1 : idx = Fin.castSucc (⟨idx.val, hlt1⟩ : Fin (n + (g + 1))) := Fin.ext rfl
    have h2 : (⟨idx.val, by omega⟩ : Fin (n + (g + 1))) = Fin.castSucc (⟨idx.val, by omega⟩ : Fin (n + g)) :=
      Fin.ext rfl
    simp only [hlt, ↓reduceDIte]
    conv_lhs => rw [h2, Fin.snoc_castSucc]
    conv_rhs => rw [h1, Fin.snoc_castSucc]
    simp only [hlt, ↓reduceDIte]
  · by_cases heq : idx.val = n
    · have hlt1 : idx.val < n + g + 1 := by omega
      have h1 : idx = Fin.castSucc (⟨idx.val, hlt1⟩ : Fin (n + (g + 1))) := Fin.ext rfl
      conv_rhs => rw [h1, Fin.snoc_castSucc]
      simp only [heq, Nat.lt_irrefl, ↓reduceDIte]
    · by_cases htop : idx.val = n + g + 1
      · have h1 : idx = Fin.last (n + (g + 1)) := Fin.ext (by simp [Fin.val_last]; omega)
        have h2 : (⟨idx.val - 1, by omega⟩ : Fin (n + (g + 1))) = Fin.last (n + g) :=
          Fin.ext (by simp [Fin.val_last]; omega)
        simp only [hlt, heq, ↓reduceDIte]
        rw [h2]
        have hL : (Fin.snoc (α := fun _ => Bool) w last) (Fin.last (n + g)) = last := by simp
        have hR : (Fin.snoc (α := fun _ => Bool)
            (fun idx : Fin (n + (g + 1)) =>
              if hlt : idx.val < n then w ⟨idx.val, by omega⟩
              else if heq : idx.val = n then b
              else w ⟨idx.val - 1, by omega⟩) last) idx = last := by
          subst h1; simp
        rw [hL, hR]
      · have hlt1 : idx.val < n + g + 1 := by omega
        have h1 : idx = Fin.castSucc (⟨idx.val, hlt1⟩ : Fin (n + (g + 1))) := Fin.ext rfl
        have h2 : (⟨idx.val - 1, by omega⟩ : Fin (n + (g + 1))) =
            Fin.castSucc (⟨idx.val - 1, by omega⟩ : Fin (n + g)) := Fin.ext rfl
        simp only [hlt, heq, ↓reduceDIte]
        rw [h2, Fin.snoc_castSucc]
        conv_rhs => rw [h1, Fin.snoc_castSucc]
        simp only [hlt, heq, ↓reduceDIte]

theorem eval_substFirst {n g : ℕ} (a : MCAffine (n + (g + 1))) (r : MCAffine n)
    (w : Fin (n + g) → Bool) (x : Fin n → Bool)
    (hx : ∀ i : Fin n, w ⟨i.val, by omega⟩ = x i) :
    (a.substFirst r).eval w = a.eval (insertAtN (r.eval x) w) := by
  unfold substFirst
  rw [eval_bind]
  congr 1
  funext idx
  unfold insertAtN
  by_cases hlt : idx.val < n
  · simp [hlt]
  · by_cases heq : idx.val = n
    · simp only [heq, Nat.lt_irrefl, ↓reduceDIte]
      apply boolToZ2_injective
      rw [boolToZ2_eval, boolToZ2_eval]
      unfold evalZ2
      congr 1
      rw [Fin.sum_univ_add]
      have htail : (∑ j : Fin g,
          boolToZ2 (if hj : (Fin.natAdd n j).val < n then r.mask ⟨(Fin.natAdd n j).val, hj⟩ else false) *
          boolToZ2 (w (Fin.natAdd n j))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [boolToZ2]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (Fin.castAdd g i).val < n := i.isLt
      simp only [hi, ↓reduceDIte]
      have hwi : w (Fin.castAdd g i) = x i := hx i
      rw [hwi]
      rfl
    · simp [hlt, heq]

/-- Left `nA`-bit linear part (constant-free) of an affine form on `Fin (nA + nB)`. -/
def leftPart {nA nB : ℕ} (a : MCAffine (nA + nB)) : MCAffine nA :=
  ⟨false, fun i => a.mask (Fin.castAdd nB i)⟩

/-- Right `nB`-bit linear part (constant-free) of an affine form on `Fin (nA + nB)`. -/
def rightPart {nA nB : ℕ} (a : MCAffine (nA + nB)) : MCAffine nB :=
  ⟨false, fun j => a.mask (Fin.natAdd nA j)⟩

/-- Exact bipartite splitting of an affine form on `Fin (nA + nB)`:
`a(u ‖ v) = a.const ⊕ a.leftPart(u) ⊕ a.rightPart(v)`. -/
theorem eval_append {nA nB : ℕ} (a : MCAffine (nA + nB))
    (u : Fin nA → Bool) (v : Fin nB → Bool) :
    a.eval (Fin.append u v) = xor a.const (xor (a.leftPart.eval u) (a.rightPart.eval v)) := by
  apply boolToZ2_injective
  rw [boolToZ2_eval, boolToZ2_xor, boolToZ2_xor, boolToZ2_eval, boolToZ2_eval]
  unfold evalZ2 leftPart rightPart
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, boolToZ2, Bool.false_eq_true, ↓reduceIte, zero_add]

/-- Input shift of an affine form on `Fin (n + g)` by XOR-ing primary input `i : Fin n` with
`base i`. -/
def shiftInputs {n g : ℕ} (a : MCAffine (n + g)) (base : Fin n → Bool) : MCAffine (n + g) :=
  a.bind fun idx =>
    if hlt : idx.val < n then
      if base ⟨idx.val, hlt⟩ then (var idx).not else var idx
    else
      var idx

theorem eval_shiftInputs {n g : ℕ} (a : MCAffine (n + g)) (base : Fin n → Bool)
    (w : Fin (n + g) → Bool) :
    (a.shiftInputs base).eval w =
      a.eval (fun idx =>
        if hlt : idx.val < n then xor (base ⟨idx.val, hlt⟩) (w idx) else w idx) := by
  unfold shiftInputs
  rw [eval_bind]
  congr 1
  funext idx
  by_cases hlt : idx.val < n
  · simp only [hlt, ↓reduceDIte]
    cases base ⟨idx.val, hlt⟩ <;> simp
  · simp [hlt]

end MCAffine

/-! ### 1.2 Multiplicative Complexity Circuits (`MCProgram` & `MCCircuit`) -/

/-- A single `AND` gate in a multiplicative-complexity circuit, multiplying two arbitrary
`𝔽₂`-affine forms over the `n` primary inputs and `g` earlier `AND` gates. -/
structure MCGate (n g : ℕ) : Type where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)

/-- Straight-line acyclic multiplicative-complexity program with `g` `AND` gates on `n` inputs. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)

/-- Multi-output multiplicative-complexity circuit (`MC` model): `mcSize` `AND` gates plus
completely free `𝔽₂`-affine (`XOR`/`XNOR`/`NOT`/const) wiring at every gate input and output. -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

/-- Evaluate all `n + g` wires (the `n` primary inputs followed by the `g` `AND` gates) of an
`MCProgram n g` on input `x : Fin n → Bool`. -/
def MCProgram.allWires {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (Fin n → Bool) → Fin (n + g) → Bool
  | 0, .empty, x => x
  | _ + 1, .gate prev line, x =>
      let w := prev.allWires x
      Fin.snoc w (line.lhs.eval w && line.rhs.eval w)

/-- Evaluate an `MCCircuit n m` on input `x : Fin n → Bool`. -/
def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.program.allWires x)

theorem MCProgram.allWires_input {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (x : Fin n → Bool) (i : Fin n),
      P.allWires x ⟨i.val, by omega⟩ = x i
  | 0, .empty, _, _ => rfl
  | g + 1, .gate prev line, x, i => by
      have hi : i.val < n + g := by omega
      have hi2 : i.val < n + (g + 1) := by omega
      have hcast : (⟨i.val, hi2⟩ : Fin (n + (g + 1))) = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
      change (Fin.snoc (α := fun _ => Bool) (prev.allWires x)
        (line.lhs.eval (prev.allWires x) && line.rhs.eval (prev.allWires x))) ⟨i.val, hi2⟩ = x i
      rw [hcast, Fin.snoc_castSucc]
      exact prev.allWires_input x i

/-- Extract the topologically first `AND` gate of a nonempty `MCProgram n (g + 1)` as a pair of
pure `𝔽₂`-affine forms over the `n` primary inputs. -/
def MCProgram.firstGate {n : ℕ} : ∀ {g : ℕ}, MCProgram n (g + 1) → MCAffine n × MCAffine n
  | 0, .gate .empty line => (line.lhs, line.rhs)
  | _ + 1, .gate prev _ => prev.firstGate

/-- Substitute the topologically first `AND` gate of `P : MCProgram n (g + 1)` with an affine form
`r : MCAffine n`, reducing the number of `AND` gates from `g + 1` to `g`. -/
def MCProgram.substFirstGate {n : ℕ} (r : MCAffine n) :
    ∀ {g : ℕ}, MCProgram n (g + 1) → MCProgram n g
  | 0, .gate .empty _ => .empty
  | _ + 1, .gate prev line =>
      (prev.substFirstGate r).gate ⟨line.lhs.substFirst r, line.rhs.substFirst r⟩

/-- Substitute the first `AND` gate of `C : MCCircuit n m` (with `C.mcSize = g + 1`) by an affine
form `r : MCAffine n`, producing an `MCCircuit n m` of `mcSize = g`. -/
def MCCircuit.substFirst {n m g : ℕ} (r : MCAffine n)
    (P : MCProgram n (g + 1)) (outs : Fin m → MCAffine (n + (g + 1))) : MCCircuit n m :=
  ⟨g, P.substFirstGate r, fun j => (outs j).substFirst r⟩

theorem MCProgram.allWires_substFirstGate {n : ℕ} (r : MCAffine n) :
    ∀ {g : ℕ} (P : MCProgram n (g + 1)) (x : Fin n → Bool),
      r.eval x = (P.firstGate.1.eval x && P.firstGate.2.eval x) →
      MCAffine.insertAtN (n := n) (g := g) (r.eval x) ((P.substFirstGate r).allWires x) = P.allWires x
  | 0, .gate .empty line, x, hr => by
      change MCAffine.insertAtN (n := n) (g := 0) (r.eval x) x =
        Fin.snoc x (line.lhs.eval x && line.rhs.eval x)
      rw [MCAffine.insertAtN_zero, hr]
      rfl
  | g + 1, .gate prev line, x, hr => by
      have ih := prev.allWires_substFirstGate r x hr
      change MCAffine.insertAtN (n := n) (g := g + 1) (r.eval x)
        (Fin.snoc ((prev.substFirstGate r).allWires x)
          ((line.lhs.substFirst r).eval ((prev.substFirstGate r).allWires x) &&
           (line.rhs.substFirst r).eval ((prev.substFirstGate r).allWires x))) =
        Fin.snoc (prev.allWires x) (line.lhs.eval (prev.allWires x) && line.rhs.eval (prev.allWires x))
      rw [MCAffine.insertAtN_snoc, ih]
      congr 1
      have hL : (line.lhs.substFirst r).eval ((prev.substFirstGate r).allWires x) =
          line.lhs.eval (prev.allWires x) := by
        rw [MCAffine.eval_substFirst line.lhs r ((prev.substFirstGate r).allWires x) x
          ((prev.substFirstGate r).allWires_input x), ih]
      have hR : (line.rhs.substFirst r).eval ((prev.substFirstGate r).allWires x) =
          line.rhs.eval (prev.allWires x) := by
        rw [MCAffine.eval_substFirst line.rhs r ((prev.substFirstGate r).allWires x) x
          ((prev.substFirstGate r).allWires_input x), ih]
      rw [hL, hR]

/-- Fundamental first-gate collapse lemma for `MCCircuit`: whenever the affine replacement `r`
matches the first `AND` gate at input `x`, `substFirst r` evaluates identically to the original
circuit with one fewer `AND` gate. -/
theorem MCCircuit.eval_substFirst {n m g : ℕ} (r : MCAffine n)
    (P : MCProgram n (g + 1)) (outs : Fin m → MCAffine (n + (g + 1))) (x : Fin n → Bool)
    (hr : r.eval x = (P.firstGate.1.eval x && P.firstGate.2.eval x)) :
    (MCCircuit.substFirst r P outs).eval x = (⟨g + 1, P, outs⟩ : MCCircuit n m).eval x := by
  funext j
  unfold MCCircuit.eval MCCircuit.substFirst
  dsimp only
  rw [MCAffine.eval_substFirst (outs j) r ((P.substFirstGate r).allWires x) x
    ((P.substFirstGate r).allWires_input x), P.allWires_substFirstGate r x hr]

/-- Shift primary inputs of an `MCProgram` by XOR-ing with `base : Fin n → Bool` (preserving
`mcSize` identically). -/
def MCProgram.shiftInputs {n : ℕ} (base : Fin n → Bool) : ∀ {g : ℕ}, MCProgram n g → MCProgram n g
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      (prev.shiftInputs base).gate ⟨line.lhs.shiftInputs base, line.rhs.shiftInputs base⟩

/-- Shift primary inputs of an `MCCircuit` by XOR-ing with `base : Fin n → Bool` (preserving
`mcSize` identically). -/
def MCCircuit.shiftInputs {n m : ℕ} (base : Fin n → Bool) (C : MCCircuit n m) : MCCircuit n m :=
  ⟨C.mcSize, C.program.shiftInputs base, fun j => (C.outputs j).shiftInputs base⟩

private theorem MCProgram.allWires_shiftInputs {n : ℕ} (base : Fin n → Bool) :
    ∀ {g : ℕ} (P : MCProgram n g) (x : Fin n → Bool),
      (fun idx : Fin (n + g) =>
        if hlt : idx.val < n then xor (base ⟨idx.val, hlt⟩) ((P.shiftInputs base).allWires x idx)
        else (P.shiftInputs base).allWires x idx) =
      P.allWires (shiftCube base x)
  | 0, .empty, x => by
      funext i
      simp [MCProgram.shiftInputs, MCProgram.allWires, shiftCube]
  | g + 1, .gate prev line, x => by
      have ih := prev.allWires_shiftInputs base x
      have hL : (line.lhs.shiftInputs base).eval ((prev.shiftInputs base).allWires x) =
          line.lhs.eval (prev.allWires (shiftCube base x)) := by
        rw [MCAffine.eval_shiftInputs, ih]
      have hR : (line.rhs.shiftInputs base).eval ((prev.shiftInputs base).allWires x) =
          line.rhs.eval (prev.allWires (shiftCube base x)) := by
        rw [MCAffine.eval_shiftInputs, ih]
      funext idx
      by_cases htop : idx.val = n + g
      · have hlast : idx = Fin.last (n + g) := Fin.ext htop
        subst hlast
        have hnot : ¬ (Fin.last (n + g)).val < n := by simp
        simp only [hnot, ↓reduceDIte, MCProgram.shiftInputs, MCProgram.allWires, hL, hR]
        simp
      · have hlt_ng : idx.val < n + g := by
          have := idx.isLt; omega
        have hcast : idx = Fin.castSucc ⟨idx.val, hlt_ng⟩ := Fin.ext rfl
        have hprev := congrFun ih ⟨idx.val, hlt_ng⟩
        simp only [MCProgram.shiftInputs, MCProgram.allWires]
        rw [hcast]
        simp only [Fin.snoc_castSucc]
        exact hprev

theorem MCCircuit.eval_shiftInputs {n m : ℕ} (base : Fin n → Bool) (C : MCCircuit n m)
    (x : Fin n → Bool) :
    (C.shiftInputs base).eval x = C.eval (shiftCube base x) := by
  funext j
  unfold MCCircuit.eval MCCircuit.shiftInputs
  dsimp only
  rw [MCAffine.eval_shiftInputs, C.program.allWires_shiftInputs base x]

/-! ### 1.3 Exact Forward Compilers: `B2Circuit → MCCircuit` & `BoolCircuit → MCCircuit` -/

/-- Exact affine representation of any non-`AND`-type `B_2` operation `op`:
when `isAndTypeB2Op op = false`, `op a b = xor (op false false) (xor (m₁ && a) (m₂ && b))`. -/
private theorem nonAndType_b2Op_affine (op : B2Op) (h : isAndTypeB2Op op = false) (a b : Bool) :
    op a b =
      xor (op false false)
        (xor ((op true false != op false false) && a)
             ((op false true != op false false) && b)) := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases a <;> cases b <;> simp_all

/-- Constructive `AND`-normal form of any `AND`-type `B_2` operation `op`:
when `isAndTypeB2Op op = true`, `op a b = xor c ((xor a₀ a) && (xor b₀ b))` with explicit constants
determined from `op`'s truth table. -/
def andTypeConst (op : B2Op) : Bool :=
  if op false false == op false true then op false false else op true false

def andTypeFlipL (op : B2Op) : Bool :=
  !(op false false == op false true)

def andTypeFlipR (op : B2Op) : Bool :=
  !(op false false == op true false)

private theorem andType_b2Op_explicit (op : B2Op) (h : isAndTypeB2Op op = true) (a b : Bool) :
    op a b = xor (andTypeConst op) ((xor (andTypeFlipL op) a) && (xor (andTypeFlipR op) b)) := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  unfold andTypeConst andTypeFlipL andTypeFlipR
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases a <;> cases b <;> simp_all

/-- Accumulator translating a `B2Program n g` into an `MCProgram n mcSize` with zero `AND` gates
for every linear or degenerate `B_2` gate. -/
structure B2ToMCAcc (n g : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  env : B2Wire n g → MCAffine (n + mcSize)

def b2WireLastCases {n g : ℕ} {α : Type*} (lastVal : α) (prev : B2Wire n g → α) :
    B2Wire n (g + 1) → α
  | .input i => prev (.input i)
  | .gate u => Fin.lastCases lastVal (fun u' => prev (.gate u')) u

def b2ProgramToMCAcc {n : ℕ} : ∀ {g : ℕ}, B2Program n g → B2ToMCAcc n g
  | 0, .empty =>
      { mcSize := 0
        program := .empty
        env := fun w => match w with | .input i => MCAffine.var i | .gate u => Fin.elim0 u }
  | _ + 1, .gate prev line =>
      let acc := b2ProgramToMCAcc prev
      let aL := acc.env line.left
      let aR := acc.env line.right
      if isAndTypeB2Op line.op then
        let gL := if andTypeFlipL line.op then aL.not else aL
        let gR := if andTypeFlipR line.op then aR.not else aR
        let outAff0 : MCAffine (n + (acc.mcSize + 1)) :=
          MCAffine.var (Fin.last (n + acc.mcSize))
        let outAff := if andTypeConst line.op then outAff0.not else outAff0
        { mcSize := acc.mcSize + 1
          program := acc.program.gate ⟨gL, gR⟩
          env := b2WireLastCases outAff (fun w => (acc.env w).castSucc) }
      else
        let c0 := MCAffine.constForm (line.op false false)
        let termL := if line.op true false != line.op false false then aL else MCAffine.constForm false
        let termR := if line.op false true != line.op false false then aR else MCAffine.constForm false
        let outAff := c0.add (termL.add termR)
        { mcSize := acc.mcSize
          program := acc.program
          env := b2WireLastCases outAff acc.env }

private theorem b2ProgramToMCAcc_mcSize {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g),
      (b2ProgramToMCAcc P).mcSize = P.nonlinearGateCount
  | 0, .empty => by
      simp [b2ProgramToMCAcc, B2Program.nonlinearGateCount, B2Program.nonlinearGates]
  | _ + 1, .gate prev line => by
      rw [B2Program.nonlinearGateCount_gate]
      unfold b2ProgramToMCAcc
      dsimp only
      split_ifs with h
      · simp [h, b2ProgramToMCAcc_mcSize prev]
      · simp [h, b2ProgramToMCAcc_mcSize prev]

private theorem b2ProgramToMCAcc_sound {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (x : Fin n → Bool) (w : B2Wire n g),
      ((b2ProgramToMCAcc P).env w).eval ((b2ProgramToMCAcc P).program.allWires x) = P.trace x w
  | 0, .empty, x, w => by
      cases w with
      | input i => simp [b2ProgramToMCAcc, MCProgram.allWires, B2Program.trace]
      | gate u => exact Fin.elim0 u
  | _ + 1, .gate prev line, x, w => by
      have ihL := b2ProgramToMCAcc_sound prev x line.left
      have ihR := b2ProgramToMCAcc_sound prev x line.right
      by_cases h : isAndTypeB2Op line.op = true
      · have hacc : b2ProgramToMCAcc (prev.gate line) =
            let acc := b2ProgramToMCAcc prev
            let aL := acc.env line.left
            let aR := acc.env line.right
            let gL := if andTypeFlipL line.op then aL.not else aL
            let gR := if andTypeFlipR line.op then aR.not else aR
            let outAff0 : MCAffine (n + (acc.mcSize + 1)) :=
              MCAffine.var (Fin.last (n + acc.mcSize))
            let outAff := if andTypeConst line.op then outAff0.not else outAff0
            { mcSize := acc.mcSize + 1
              program := acc.program.gate ⟨gL, gR⟩
              env := b2WireLastCases outAff (fun w => (acc.env w).castSucc) } := by
          rw [b2ProgramToMCAcc]
          simp only [h, ↓reduceIte]
        rw [hacc]
        dsimp only
        cases w with
        | input i =>
            change ((b2ProgramToMCAcc prev).env (.input i)).castSucc.eval (Fin.snoc _ _) = x i
            rw [MCAffine.eval_castSucc]
            exact b2ProgramToMCAcc_sound prev x (.input i)
        | gate u =>
            cases u using Fin.lastCases with
            | last =>
                simp only [b2WireLastCases, Fin.lastCases_last]
                rw [B2Program.trace_gate, B2Program.eval_gate_last,
                  andType_b2Op_explicit line.op h]
                have hvar :
                    (MCAffine.var (Fin.last (n + (b2ProgramToMCAcc prev).mcSize))).eval
                      (Fin.snoc ((b2ProgramToMCAcc prev).program.allWires x)
                        ((if andTypeFlipL line.op then ((b2ProgramToMCAcc prev).env line.left).not
                          else (b2ProgramToMCAcc prev).env line.left).eval
                            ((b2ProgramToMCAcc prev).program.allWires x) &&
                         (if andTypeFlipR line.op then ((b2ProgramToMCAcc prev).env line.right).not
                          else (b2ProgramToMCAcc prev).env line.right).eval
                            ((b2ProgramToMCAcc prev).program.allWires x))) =
                    (xor (andTypeFlipL line.op) (prev.trace x line.left) &&
                     xor (andTypeFlipR line.op) (prev.trace x line.right)) := by
                  rw [MCAffine.eval_var, Fin.snoc_last]
                  congr 1
                  · cases andTypeFlipL line.op <;> simp [ihL]
                  · cases andTypeFlipR line.op <;> simp [ihR]
                cases hc : andTypeConst line.op
                · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
                  exact hvar
                · simp only [↓reduceIte, Bool.true_xor, MCAffine.eval_not]
                  exact congrArg (!·) hvar
            | cast u' =>
                simp only [b2WireLastCases, Fin.lastCases_castSucc, MCProgram.allWires]
                rw [MCAffine.eval_castSucc, B2Program.trace_gate, B2Program.eval_gate_castSucc]
                exact b2ProgramToMCAcc_sound prev x (.gate u')
      · have hf : isAndTypeB2Op line.op = false := by
          cases hval : isAndTypeB2Op line.op <;> simp_all
        have hacc : b2ProgramToMCAcc (prev.gate line) =
            let acc := b2ProgramToMCAcc prev
            let aL := acc.env line.left
            let aR := acc.env line.right
            let c0 := MCAffine.constForm (line.op false false)
            let termL := if line.op true false != line.op false false then aL else MCAffine.constForm false
            let termR := if line.op false true != line.op false false then aR else MCAffine.constForm false
            let outAff := c0.add (termL.add termR)
            { mcSize := acc.mcSize
              program := acc.program
              env := b2WireLastCases outAff acc.env } := by
          rw [b2ProgramToMCAcc]
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [hacc]
        dsimp only
        cases w with
        | input i =>
            exact b2ProgramToMCAcc_sound prev x (.input i)
        | gate u =>
            cases u using Fin.lastCases with
            | last =>
                simp only [b2WireLastCases, Fin.lastCases_last]
                rw [B2Program.trace_gate, B2Program.eval_gate_last,
                  nonAndType_b2Op_affine line.op hf (prev.trace x line.left) (prev.trace x line.right)]
                rw [MCAffine.eval_add, MCAffine.eval_add, MCAffine.eval_constForm]
                congr 1
                congr 1
                · cases (line.op true false != line.op false false) <;> simp [ihL]
                · cases (line.op false true != line.op false false) <;> simp [ihR]
            | cast u' =>
                simp only [b2WireLastCases, Fin.lastCases_castSucc]
                rw [B2Program.trace_gate, B2Program.eval_gate_castSucc]
                exact b2ProgramToMCAcc_sound prev x (.gate u')

/-- **Exact Forward Bridge (`B_2 → MC`):** compile ANY full-16-gate `B2Circuit n m` into an
equivalent `MCCircuit n m` with exact `mcSize = C.nonlinearGateCount` (every `XOR`/`XNOR`/`NOT`
and degenerate gate contributes `0` `AND` gates!). -/
def b2Circuit_to_mcCircuit {n m : ℕ} (C : B2Circuit n m) : MCCircuit n m :=
  let acc := b2ProgramToMCAcc C.program
  ⟨acc.mcSize, acc.program, fun j => acc.env (C.outputs j)⟩

theorem b2Circuit_to_mcCircuit_eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) :
    (b2Circuit_to_mcCircuit C).eval x = C.eval x := by
  funext j
  exact b2ProgramToMCAcc_sound C.program x (C.outputs j)

theorem b2Circuit_to_mcCircuit_mcSize {n m : ℕ} (C : B2Circuit n m) :
    (b2Circuit_to_mcCircuit C).mcSize = C.nonlinearGateCount :=
  b2ProgramToMCAcc_mcSize C.program

theorem b2Circuit_to_mcCircuit_mcSize_le {n m : ℕ} (C : B2Circuit n m) :
    (b2Circuit_to_mcCircuit C).mcSize ≤ C.size := by
  rw [b2Circuit_to_mcCircuit_mcSize]
  have h := C.linear_add_nonlinear_le_size
  omega

/-- Direct accumulator compiling a `Cslib` `Program Boolean.signature n g` into an `MCProgram`
with `0` `AND` gates for `.const` and `.not`, and `1` `AND` gate for `.and` and `.or`. -/
structure BoolToMCAcc (n g : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  env : Wire n g → MCAffine (n + mcSize)

def boolProgramToMCAcc {n : ℕ} :
    ∀ {g : ℕ}, Program Boolean.signature n g → BoolToMCAcc n g
  | 0, .empty =>
      { mcSize := 0
        program := .empty
        env := fun w => match w with | .input i => MCAffine.var i | .gate u => Fin.elim0 u }
  | _ + 1, .gate prev line =>
      let acc := boolProgramToMCAcc prev
      match line with
      | ⟨.const b, _⟩ =>
          { mcSize := acc.mcSize
            program := acc.program
            env := Wire.lastCases (MCAffine.constForm b) acc.env }
      | ⟨.not, wires⟩ =>
          { mcSize := acc.mcSize
            program := acc.program
            env := Wire.lastCases (acc.env (wires 0)).not acc.env }
      | ⟨.and, wires⟩ =>
          { mcSize := acc.mcSize + 1
            program := acc.program.gate ⟨acc.env (wires 0), acc.env (wires 1)⟩
            env := Wire.lastCases (MCAffine.var (Fin.last (n + acc.mcSize)))
              (fun w => (acc.env w).castSucc) }
      | ⟨.or, wires⟩ =>
          { mcSize := acc.mcSize + 1
            program := acc.program.gate ⟨(acc.env (wires 0)).not, (acc.env (wires 1)).not⟩
            env := Wire.lastCases (MCAffine.var (Fin.last (n + acc.mcSize))).not
              (fun w => (acc.env w).castSucc) }

private theorem boolProgramToMCAcc_mcSize {n : ℕ} :
    ∀ {g : ℕ} (P : Program Boolean.signature n g),
      (boolProgramToMCAcc P).mcSize = programBinaryGateCount P
  | 0, .empty => by
      simp [boolProgramToMCAcc, programBinaryGateCount_empty]
  | _ + 1, .gate prev line => by
      rcases line with ⟨op, wires⟩
      cases op with
      | const b =>
          simp [boolProgramToMCAcc, programBinaryGateCount_gate, isBinaryOp, boolProgramToMCAcc_mcSize prev]
      | not =>
          simp [boolProgramToMCAcc, programBinaryGateCount_gate, isBinaryOp, boolProgramToMCAcc_mcSize prev]
      | and =>
          simp [boolProgramToMCAcc, programBinaryGateCount_gate, isBinaryOp, boolProgramToMCAcc_mcSize prev]
      | or =>
          simp [boolProgramToMCAcc, programBinaryGateCount_gate, isBinaryOp, boolProgramToMCAcc_mcSize prev]

private theorem boolProgramToMCAcc_sound {n : ℕ} :
    ∀ {g : ℕ} (P : Program Boolean.signature n g) (x : Fin n → Bool) (w : Wire n g),
      ((boolProgramToMCAcc P).env w).eval ((boolProgramToMCAcc P).program.allWires x) =
        P.trace Boolean.interpretation x w
  | 0, .empty, x, w => by
      cases w with
      | input i => simp [boolProgramToMCAcc, MCProgram.allWires, Program.trace]
      | gate u => exact Fin.elim0 u
  | _ + 1, .gate prev line, x, w => by
      rcases line with ⟨op, wires⟩
      cases op with
      | const b =>
          rw [boolProgramToMCAcc]
          dsimp only
          cases w with
          | input i =>
              simpa [Wire.lastCases, Program.trace_gate_castSucc] using
                boolProgramToMCAcc_sound prev x (.input i)
          | gate u =>
              cases u using Fin.lastCases with
              | last =>
                  simp [Wire.lastCases, Program.trace, Line.eval, Boolean.interpretation]
              | cast u' =>
                  simpa [Wire.lastCases, Program.trace] using
                    boolProgramToMCAcc_sound prev x (.gate u')
      | not =>
          rw [boolProgramToMCAcc]
          dsimp only
          cases w with
          | input i =>
              simpa [Wire.lastCases, Program.trace_gate_castSucc] using
                boolProgramToMCAcc_sound prev x (.input i)
          | gate u =>
              cases u using Fin.lastCases with
              | last =>
                  have h0 := boolProgramToMCAcc_sound prev x (wires 0)
                  simp [Wire.lastCases, Program.trace, Line.eval, Boolean.interpretation, h0]
              | cast u' =>
                  simpa [Wire.lastCases, Program.trace] using
                    boolProgramToMCAcc_sound prev x (.gate u')
      | and =>
          rw [boolProgramToMCAcc]
          dsimp only
          cases w with
          | input i =>
              have ih := boolProgramToMCAcc_sound prev x (.input i)
              change ((boolProgramToMCAcc prev).env (.input i)).castSucc.eval (Fin.snoc _ _) = _
              rw [MCAffine.eval_castSucc]
              simpa [Program.trace] using ih
          | gate u =>
              cases u using Fin.lastCases with
              | last =>
                  have h0 := boolProgramToMCAcc_sound prev x (wires 0)
                  have h1 := boolProgramToMCAcc_sound prev x (wires 1)
                  simp [Wire.lastCases, MCProgram.allWires, Program.trace, Line.eval,
                    Boolean.interpretation, h0, h1]
              | cast u' =>
                  have ih := boolProgramToMCAcc_sound prev x (.gate u')
                  simp only [Wire.lastCases, Fin.lastCases_castSucc, MCProgram.allWires,
                    MCAffine.eval_castSucc]
                  simpa [Program.trace] using ih
      | or =>
          rw [boolProgramToMCAcc]
          dsimp only
          cases w with
          | input i =>
              have ih := boolProgramToMCAcc_sound prev x (.input i)
              change ((boolProgramToMCAcc prev).env (.input i)).castSucc.eval (Fin.snoc _ _) = _
              rw [MCAffine.eval_castSucc]
              simpa [Program.trace] using ih
          | gate u =>
              cases u using Fin.lastCases with
              | last =>
                  have h0 := boolProgramToMCAcc_sound prev x (wires 0)
                  have h1 := boolProgramToMCAcc_sound prev x (wires 1)
                  simp [Wire.lastCases, MCProgram.allWires, Program.trace, Line.eval,
                    Boolean.interpretation, h0, h1]
              | cast u' =>
                  have ih := boolProgramToMCAcc_sound prev x (.gate u')
                  simp only [Wire.lastCases, Fin.lastCases_castSucc, MCProgram.allWires,
                    MCAffine.eval_castSucc]
                  simpa [Program.trace] using ih

/-- **Exact Forward Bridge (`Cslib BoolCircuit → MC`):** compile ANY `Cslib` De Morgan
`BoolCircuit n m` into an equivalent `MCCircuit n m` with exact `mcSize = binaryGateCount C ≤ C.size`
(constants and `.not` gates contribute `0` `AND` gates!). -/
def boolCircuit_to_mcCircuit {n m : ℕ} (C : BoolCircuit n m) : MCCircuit n m :=
  let acc := boolProgramToMCAcc C.program
  ⟨acc.mcSize, acc.program, fun j => acc.env (C.outputs j)⟩

theorem boolCircuit_to_mcCircuit_eval {n m : ℕ} (C : BoolCircuit n m) (x : Fin n → Bool) :
    (boolCircuit_to_mcCircuit C).eval x = evalBool C x := by
  funext j
  exact boolProgramToMCAcc_sound C.program x (C.outputs j)

theorem boolCircuit_to_mcCircuit_mcSize {n m : ℕ} (C : BoolCircuit n m) :
    (boolCircuit_to_mcCircuit C).mcSize = binaryGateCount C :=
  boolProgramToMCAcc_mcSize C.program

theorem boolCircuit_to_mcCircuit_mcSize_le {n m : ℕ} (C : BoolCircuit n m) :
    (boolCircuit_to_mcCircuit C).mcSize ≤ C.size := by
  rw [boolCircuit_to_mcCircuit_mcSize]
  exact binaryGateCount_le_size C

/-! ### 1.4 Exact Reverse Compilers: `MCCircuit → B2Circuit` & `MCCircuit → BoolCircuit` -/

/-- Step structure extending a `B2Program n g` by `extra` gates to compute a target function `f`
into a symbolic wire `out : B2SymWire n (g + extra)`. -/
structure B2ExtStep (n g : ℕ) (P : B2Program n g) (f : (Fin n → Bool) → Bool) : Type where
  extra : ℕ
  prog : B2Program n (g + extra)
  out : B2SymWire n (g + extra)
  ren : B2SymWire n g → B2SymWire n (g + extra)
  renW : B2Wire n g → B2Wire n (g + extra)
  ren_eval : ∀ x s, (ren s).eval prog x = s.eval P x
  renW_eval : ∀ x w, prog.trace x (renW w) = P.trace x w
  out_eval : ∀ x, out.eval prog x = f x
  nl_le : prog.nonlinearGateCount ≤ P.nonlinearGateCount

/-- XOR a symbolic wire `acc` with another symbolic wire `term` using at most `1` linear `B_2` gate
(`0` nonlinear gates!). -/
def b2SymXorStep {n g : ℕ} (P : B2Program n g) (s₁ s₂ : B2SymWire n g) :
    B2ExtStep n g P (fun x => xor (s₁.eval P x) (s₂.eval P x)) :=
  match s₁, s₂ with
  | .const c₁, .const c₂ =>
      { extra := 0, prog := P, out := .const (xor c₁ c₂), ren := id, renW := id
        ren_eval := fun _ _ => rfl
        renW_eval := fun _ _ => rfl
        out_eval := fun _ => rfl
        nl_le := le_rfl }
  | .const c₁, .wire neg₂ w₂ =>
      { extra := 0, prog := P, out := .wire (xor c₁ neg₂) w₂, ren := id, renW := id
        ren_eval := fun _ _ => rfl
        renW_eval := fun _ _ => rfl
        out_eval := fun x => by
          simp only [B2SymWire.eval]
          cases c₁ <;> cases neg₂ <;> cases P.trace x w₂ <;> rfl
        nl_le := le_rfl }
  | .wire neg₁ w₁, .const c₂ =>
      { extra := 0, prog := P, out := .wire (xor neg₁ c₂) w₁, ren := id, renW := id
        ren_eval := fun _ _ => rfl
        renW_eval := fun _ _ => rfl
        out_eval := fun x => by
          simp only [B2SymWire.eval]
          cases c₂ <;> cases neg₁ <;> cases P.trace x w₁ <;> rfl
        nl_le := le_rfl }
  | .wire neg₁ w₁, .wire neg₂ w₂ =>
      let line : B2Gate n g := ⟨xor, w₁, w₂⟩
      { extra := 1
        prog := P.gate line
        out := .wire (xor neg₁ neg₂) (.gate (Fin.last g))
        ren := B2SymWire.castSucc
        renW := B2Wire.castSucc
        ren_eval := fun x s => by
          cases s with
          | const b => rfl
          | wire neg w => simp [B2SymWire.castSucc, B2SymWire.eval]
        renW_eval := fun x w => B2Program.trace_gate_castSucc P line x w
        out_eval := fun x => by
          simp only [B2SymWire.eval, B2Program.trace_gate, B2Program.eval_gate_last, line]
          cases neg₁ <;> cases neg₂ <;> cases P.trace x w₁ <;> cases P.trace x w₂ <;> rfl
        nl_le := by
          rw [P.nonlinearGateCount_gate line]
          have hnot : isAndTypeB2Op xor = false := by decide
          simp [line, hnot] }

private theorem b2SymXorStep_extra_le {n g : ℕ} (P : B2Program n g) (s₁ s₂ : B2SymWire n g) :
    (b2SymXorStep P s₁ s₂).extra ≤ 1 := by
  cases s₁ <;> cases s₂ <;> simp [b2SymXorStep]

/-- Compile an `MCAffine k` into a `B2Program` given symbolic wires `env : Fin k → B2SymWire n g`,
spending at most `k` linear `B_2` gates and `0` nonlinear gates! -/
structure B2AffComp (n g k budget : ℕ) (P : B2Program n g) (env : Fin k → B2SymWire n g)
    (a : MCAffine k) : Type where
  size : ℕ
  size_le : size ≤ g + budget
  prog : B2Program n size
  out : B2SymWire n size
  ren : B2SymWire n g → B2SymWire n size
  renW : B2Wire n g → B2Wire n size
  ren_eval : ∀ x s, (ren s).eval prog x = s.eval P x
  renW_eval : ∀ x w, prog.trace x (renW w) = P.trace x w
  out_eval : ∀ x, out.eval prog x = a.eval (fun i => (env i).eval P x)
  nl_le : prog.nonlinearGateCount ≤ P.nonlinearGateCount

def compileAffinePrefix {n g k : ℕ} (P : B2Program n g) (env : Fin k → B2SymWire n g)
    (a : MCAffine k) :
    ∀ (t : ℕ) (_ht : t ≤ k),
      B2AffComp n g k t P env
        ⟨a.const, fun i => if i.val < t then a.mask i else false⟩
  | 0, _ =>
      { size := g
        size_le := by omega
        prog := P
        out := .const a.const
        ren := id
        renW := id
        ren_eval := fun _ _ => rfl
        renW_eval := fun _ _ => rfl
        out_eval := fun x => by
          apply boolToZ2_injective
          rw [MCAffine.boolToZ2_eval]
          change boolToZ2 a.const =
            boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (if i.val < 0 then a.mask i else false) *
              boolToZ2 ((env i).eval P x)
          have h0 : (∑ i : Fin k, boolToZ2 (if i.val < 0 then a.mask i else false) *
              boolToZ2 ((env i).eval P x)) = 0 := by
            refine Finset.sum_eq_zero fun i _ => by simp [boolToZ2]
          rw [h0, add_zero]
        nl_le := le_rfl }
  | t + 1, ht =>
      let prev := compileAffinePrefix P env a t (by omega)
      let idx : Fin k := ⟨t, by omega⟩
      if hm : a.mask idx = true then
        let step := b2SymXorStep prev.prog prev.out (prev.ren (env idx))
        { size := prev.size + step.extra
          size_le := by
            have h1 := prev.size_le
            have h2 : step.extra ≤ 1 := b2SymXorStep_extra_le prev.prog prev.out (prev.ren (env idx))
            omega
          prog := step.prog
          out := step.out
          ren := fun s => step.ren (prev.ren s)
          renW := fun w => step.renW (prev.renW w)
          ren_eval := fun x s => by rw [step.ren_eval, prev.ren_eval]
          renW_eval := fun x w => by rw [step.renW_eval, prev.renW_eval]
          out_eval := fun x => by
            rw [step.out_eval, prev.out_eval, prev.ren_eval]
            apply boolToZ2_injective
            rw [boolToZ2_xor, MCAffine.boolToZ2_eval, MCAffine.boolToZ2_eval]
            unfold MCAffine.evalZ2
            have hdiff :
                (∑ i : Fin k, boolToZ2 (if i.val < t + 1 then a.mask i else false) *
                  boolToZ2 ((env i).eval P x)) =
                (∑ i : Fin k, boolToZ2 (if i.val < t then a.mask i else false) *
                  boolToZ2 ((env i).eval P x)) +
                boolToZ2 ((env idx).eval P x) := by
              have hsplit : ∀ i : Fin k,
                  boolToZ2 (if i.val < t + 1 then a.mask i else false) * boolToZ2 ((env i).eval P x) =
                  boolToZ2 (if i.val < t then a.mask i else false) * boolToZ2 ((env i).eval P x) +
                  if i = idx then boolToZ2 ((env idx).eval P x) else 0 := fun i => by
                by_cases hi : i = idx
                · subst hi
                  have hlt : t < t + 1 := Nat.lt_succ_self t
                  simp [idx, hlt, hm, boolToZ2]
                · have hne : i.val ≠ t := fun heq => hi (Fin.ext heq)
                  have hiff : i.val < t + 1 ↔ i.val < t := by omega
                  simp [hi, hiff]
              simp_rw [hsplit]
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
              simp
            rw [hdiff]; ring
          nl_le := step.nl_le.trans prev.nl_le }
      else
        { size := prev.size
          size_le := by have h1 := prev.size_le; omega
          prog := prev.prog
          out := prev.out
          ren := prev.ren
          renW := prev.renW
          ren_eval := prev.ren_eval
          renW_eval := prev.renW_eval
          out_eval := fun x => by
            rw [prev.out_eval]
            have hf : a.mask idx = false := by cases h : a.mask idx <;> simp_all
            apply boolToZ2_injective
            rw [MCAffine.boolToZ2_eval, MCAffine.boolToZ2_eval]
            unfold MCAffine.evalZ2
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i = idx
            · subst hi
              simp [idx, hf]
            · have hne : i.val ≠ t := fun heq => hi (Fin.ext heq)
              have hiff : i.val < t + 1 ↔ i.val < t := by omega
              simp [hiff]
          nl_le := prev.nl_le }

def compileAffine {n g k : ℕ} (P : B2Program n g) (env : Fin k → B2SymWire n g)
    (a : MCAffine k) : B2AffComp n g k k P env a :=
  let c := compileAffinePrefix P env a k le_rfl
  { size := c.size
    size_le := c.size_le
    prog := c.prog
    out := c.out
    ren := c.ren
    renW := c.renW
    ren_eval := c.ren_eval
    renW_eval := c.renW_eval
    out_eval := fun x => by
      rw [c.out_eval x]
      congr 1
      rcases a with ⟨ac, am⟩
      congr 1
      funext i
      simp [i.isLt]
    nl_le := c.nl_le }

/-- AND two symbolic wires in `B_2` using at most `1` gate (`≤ 1` nonlinear gate). -/
structure B2AndStep (n g : ℕ) (P : B2Program n g) (s₁ s₂ : B2SymWire n g) : Type where
  size : ℕ
  size_le : size ≤ g + 1
  prog : B2Program n size
  out : B2SymWire n size
  ren : B2SymWire n g → B2SymWire n size
  ren_eval : ∀ x s, (ren s).eval prog x = s.eval P x
  out_eval : ∀ x, out.eval prog x = (s₁.eval P x && s₂.eval P x)
  nl_le : prog.nonlinearGateCount ≤ P.nonlinearGateCount + 1

def b2SymAndStep {n g : ℕ} (P : B2Program n g) (s₁ s₂ : B2SymWire n g) :
    B2AndStep n g P s₁ s₂ :=
  match s₁, s₂ with
  | .const c₁, .const c₂ =>
      { size := g, size_le := by omega, prog := P, out := .const (c₁ && c₂), ren := id
        ren_eval := fun _ _ => rfl, out_eval := fun _ => rfl, nl_le := by omega }
  | .const c₁, .wire neg₂ w₂ =>
      { size := g, size_le := by omega, prog := P
        out := if c₁ then .wire neg₂ w₂ else .const false, ren := id
        ren_eval := fun _ _ => rfl
        out_eval := fun x => by cases c₁ <;> simp [B2SymWire.eval]
        nl_le := by omega }
  | .wire neg₁ w₁, .const c₂ =>
      { size := g, size_le := by omega, prog := P
        out := if c₂ then .wire neg₁ w₁ else .const false, ren := id
        ren_eval := fun _ _ => rfl
        out_eval := fun x => by cases c₂ <;> simp [B2SymWire.eval]
        nl_le := by omega }
  | .wire neg₁ w₁, .wire neg₂ w₂ =>
      let line : B2Gate n g := ⟨B2Op.flipInputs (fun a b => a && b) neg₁ neg₂, w₁, w₂⟩
      { size := g + 1
        size_le := le_rfl
        prog := P.gate line
        out := .wire false (.gate (Fin.last g))
        ren := B2SymWire.castSucc
        ren_eval := fun x s => by
          cases s with
          | const b => rfl
          | wire neg w => simp [B2SymWire.castSucc, B2SymWire.eval]
        out_eval := fun x => by
          simp [B2SymWire.eval, B2Program.trace_gate, B2Program.eval_gate_last, line,
            B2Op.flipInputs]
        nl_le := by
          rw [P.nonlinearGateCount_gate line]
          split_ifs <;> omega }

/-- Accumulator compiling an `MCProgram n k` into a `B2Program`. -/
structure MCToB2Acc (n k : ℕ) (P : MCProgram n k) : Type where
  size : ℕ
  size_le : size ≤ k * (2 * (n + k) + 1)
  prog : B2Program n size
  env : Fin (n + k) → B2SymWire n size
  sound : ∀ x i, (env i).eval prog x = P.allWires x i
  nl_le : prog.nonlinearGateCount ≤ k

def mcProgramToB2Acc {n : ℕ} : ∀ {k : ℕ} (P : MCProgram n k), MCToB2Acc n k P
  | 0, .empty =>
      { size := 0
        size_le := by simp
        prog := .empty
        env := fun i => .wire false (.input i)
        sound := fun _ _ => by simp [B2SymWire.eval, MCProgram.allWires]
        nl_le := by simp [B2Program.nonlinearGateCount, B2Program.nonlinearGates] }
  | k + 1, .gate prev line =>
      let acc := mcProgramToB2Acc prev
      let cL := compileAffine acc.prog acc.env line.lhs
      let envL := fun i => cL.ren (acc.env i)
      let cR := compileAffine cL.prog envL line.rhs
      let step := b2SymAndStep cR.prog (cR.ren cL.out) cR.out
      { size := step.size
        size_le := by
          have h1 := acc.size_le
          have h2 := cL.size_le
          have h3 := cR.size_le
          have h4 := step.size_le
          have hmono : k * (2 * (n + k) + 1) ≤ k * (2 * (n + (k + 1)) + 1) :=
            Nat.mul_le_mul_left k (by omega)
          have hmul : (k + 1) * (2 * (n + (k + 1)) + 1) =
              k * (2 * (n + (k + 1)) + 1) + (2 * (n + (k + 1)) + 1) := by ring
          omega
        prog := step.prog
        env := Fin.snoc (fun i => step.ren (cR.ren (cL.ren (acc.env i)))) step.out
        sound := fun x i => by
          cases i using Fin.lastCases with
          | last =>
              rw [Fin.snoc_last, step.out_eval, cR.ren_eval, cL.out_eval, cR.out_eval]
              have hL : (fun j => (acc.env j).eval acc.prog x) = prev.allWires x :=
                funext (acc.sound x)
              have hR : (fun j => (envL j).eval cL.prog x) = prev.allWires x :=
                funext fun j => by rw [cL.ren_eval, acc.sound x j]
              rw [hL, hR]
              simp [MCProgram.allWires]
          | cast i' =>
              rw [Fin.snoc_castSucc, step.ren_eval, cR.ren_eval, cL.ren_eval, acc.sound x i']
              simp [MCProgram.allWires]
        nl_le := by
          have h1 := step.nl_le
          have h2 := cR.nl_le
          have h3 := cL.nl_le
          have h4 := acc.nl_le
          omega }

/-- Materialize a single `B2SymWire n g` into a concrete `B2Wire n size` (`size ≤ g + 1`,
`0` nonlinear gates!) whenever `0 < n`. -/
structure B2MatWire (n g : ℕ) (P : B2Program n g) (s : B2SymWire n g) : Type where
  size : ℕ
  size_le : size ≤ g + 1
  prog : B2Program n size
  wire : B2Wire n size
  ren : B2SymWire n g → B2SymWire n size
  renW : B2Wire n g → B2Wire n size
  ren_eval : ∀ x t, (ren t).eval prog x = t.eval P x
  renW_eval : ∀ x w, prog.trace x (renW w) = P.trace x w
  wire_eval : ∀ x, prog.trace x wire = s.eval P x
  nl_le : prog.nonlinearGateCount ≤ P.nonlinearGateCount

def materializeB2SymWire {n g : ℕ} (hn : 0 < n) (P : B2Program n g) (s : B2SymWire n g) :
    B2MatWire n g P s :=
  match s with
  | .const c =>
      let w0 : B2Wire n g := .input ⟨0, hn⟩
      let line : B2Gate n g := ⟨fun _ _ => c, w0, w0⟩
      { size := g + 1
        size_le := le_rfl
        prog := P.gate line
        wire := .gate (Fin.last g)
        ren := B2SymWire.castSucc
        renW := B2Wire.castSucc
        ren_eval := fun x t => by
          cases t with
          | const b => rfl
          | wire neg w => simp [B2SymWire.castSucc, B2SymWire.eval]
        renW_eval := fun x w => B2Program.trace_gate_castSucc P line x w
        wire_eval := fun x => by
          simp [B2Program.trace_gate, B2Program.eval_gate_last, line, B2SymWire.eval]
        nl_le := by
          rw [P.nonlinearGateCount_gate line]
          have hnot : isAndTypeB2Op (fun _ _ => c) = false := by cases c <;> decide
          simp [line, hnot] }
  | .wire false w =>
      { size := g, size_le := by omega, prog := P, wire := w, ren := id, renW := id
        ren_eval := fun _ _ => rfl, renW_eval := fun _ _ => rfl,
        wire_eval := fun _ => by simp [B2SymWire.eval], nl_le := le_rfl }
  | .wire true w =>
      let line : B2Gate n g := ⟨fun a _ => !a, w, w⟩
      { size := g + 1
        size_le := le_rfl
        prog := P.gate line
        wire := .gate (Fin.last g)
        ren := B2SymWire.castSucc
        renW := B2Wire.castSucc
        ren_eval := fun x t => by
          cases t with
          | const b => rfl
          | wire neg w' => simp [B2SymWire.castSucc, B2SymWire.eval]
        renW_eval := fun x w' => B2Program.trace_gate_castSucc P line x w'
        wire_eval := fun x => by
          simp [B2Program.trace_gate, B2Program.eval_gate_last, line, B2SymWire.eval]
        nl_le := by
          rw [P.nonlinearGateCount_gate line]
          have hnot : isAndTypeB2Op (fun a _ => !a) = false := by decide
          simp [line, hnot] }

/-- Materialize `m` affine outputs `outs : Fin m → MCAffine (n + k)` on top of `P : B2Program n g`. -/
structure B2OutsComp (n g k m : ℕ) (P : B2Program n g)
    (env : Fin (n + k) → B2SymWire n g) (outs : Fin m → MCAffine (n + k)) : Type where
  size : ℕ
  size_le : size ≤ g + m * (n + k + 1)
  prog : B2Program n size
  outputs : Fin m → B2Wire n size
  ren : B2SymWire n g → B2SymWire n size
  ren_eval : ∀ x t, (ren t).eval prog x = t.eval P x
  sound : ∀ x j, prog.trace x (outputs j) = (outs j).eval (fun i => (env i).eval P x)
  nl_le : prog.nonlinearGateCount ≤ P.nonlinearGateCount

def compileMCOutputs {n g k : ℕ} (hn : 0 < n) (P : B2Program n g)
    (env : Fin (n + k) → B2SymWire n g) :
    ∀ (m : ℕ) (outs : Fin m → MCAffine (n + k)), B2OutsComp n g k m P env outs
  | 0, _ =>
      { size := g
        size_le := by simp
        prog := P
        outputs := Fin.elim0
        ren := id
        ren_eval := fun _ _ => rfl
        sound := fun _ j => Fin.elim0 j
        nl_le := le_rfl }
  | m + 1, outs =>
      let prev := compileMCOutputs hn P env m (fun j => outs j.castSucc)
      let env1 := fun i => prev.ren (env i)
      let c0 := compileAffine prev.prog env1 (outs (Fin.last m))
      let mat := materializeB2SymWire hn c0.prog c0.out
      { size := mat.size
        size_le := by
          have h1 := prev.size_le
          have h2 := c0.size_le
          have h3 := mat.size_le
          have hmul : (m + 1) * (n + k + 1) = m * (n + k + 1) + (n + k + 1) := by ring
          omega
        prog := mat.prog
        outputs := Fin.lastCases mat.wire (fun j => mat.renW (c0.renW (prev.outputs j)))
        ren := fun t => mat.ren (c0.ren (prev.ren t))
        ren_eval := fun x t => by rw [mat.ren_eval, c0.ren_eval, prev.ren_eval]
        sound := fun x j => by
          cases j using Fin.lastCases with
          | last =>
              rw [Fin.lastCases_last, mat.wire_eval, c0.out_eval]
              congr 1
              funext i
              exact prev.ren_eval x (env i)
          | cast j' =>
              rw [Fin.lastCases_castSucc, mat.renW_eval, c0.renW_eval, prev.sound x j']
        nl_le := (mat.nl_le.trans c0.nl_le).trans prev.nl_le }

/-- **Exact Reverse Bridge (`MC → B_2`):** compile ANY `MCCircuit n m` (`0 < n`) of multiplicative
complexity `k = C.mcSize` back into an equivalent full-basis `B2Circuit n m` with at most
`k * (2 * (n + k) + 1) + m * (n + k + 1)` total `B_2` gates and at most `k` nonlinear gates! -/
def mcCircuit_to_b2Circuit {n m : ℕ} (hn : 0 < n) (C : MCCircuit n m) : B2Circuit n m :=
  let acc := mcProgramToB2Acc C.program
  let out := compileMCOutputs hn acc.prog acc.env m C.outputs
  ⟨out.size, out.prog, out.outputs⟩

theorem mcCircuit_to_b2Circuit_eval {n m : ℕ} (hn : 0 < n) (C : MCCircuit n m)
    (x : Fin n → Bool) :
    (mcCircuit_to_b2Circuit hn C).eval x = C.eval x := by
  funext j
  unfold mcCircuit_to_b2Circuit B2Circuit.eval MCCircuit.eval
  dsimp only
  rw [(compileMCOutputs hn (mcProgramToB2Acc C.program).prog (mcProgramToB2Acc C.program).env
    m C.outputs).sound x j]
  congr 1
  funext i
  exact (mcProgramToB2Acc C.program).sound x i

theorem mcCircuit_to_b2Circuit_size_le {n m : ℕ} (hn : 0 < n) (C : MCCircuit n m) :
    (mcCircuit_to_b2Circuit hn C).size ≤
      C.mcSize * (2 * (n + C.mcSize) + 1) + m * (n + C.mcSize + 1) := by
  unfold mcCircuit_to_b2Circuit
  dsimp only
  have h1 := (mcProgramToB2Acc C.program).size_le
  have h2 := (compileMCOutputs hn (mcProgramToB2Acc C.program).prog
    (mcProgramToB2Acc C.program).env m C.outputs).size_le
  omega

theorem mcCircuit_to_b2Circuit_nonlinear_le {n m : ℕ} (hn : 0 < n) (C : MCCircuit n m) :
    (mcCircuit_to_b2Circuit hn C).nonlinearGateCount ≤ C.mcSize := by
  unfold mcCircuit_to_b2Circuit B2Circuit.nonlinearGateCount
  dsimp only
  exact (compileMCOutputs hn (mcProgramToB2Acc C.program).prog
    (mcProgramToB2Acc C.program).env m C.outputs).nl_le.trans (mcProgramToB2Acc C.program).nl_le

/-- Helper: compile a `0`-input constant vector `f : Fin m → Bool` into a `Cslib`
`BoolCircuit 0 m` of size `m`. -/
def constBoolProgram0 : ∀ (m : ℕ), (Fin m → Bool) → Program Boolean.signature 0 m
  | 0, _ => .empty
  | m + 1, vals =>
      (constBoolProgram0 m (fun j => vals j.castSucc)).gate
        ⟨.const (vals (Fin.last m)), Fin.elim0⟩

private theorem constBoolProgram0_eval :
    ∀ (m : ℕ) (vals : Fin m → Bool) (x : Fin 0 → Bool) (j : Fin m),
      (constBoolProgram0 m vals).eval Boolean.interpretation x j = vals j
  | 0, _, _, j => Fin.elim0 j
  | m + 1, vals, x, j => by
      cases j using Fin.lastCases with
      | last =>
          simp [constBoolProgram0, Program.eval_gate_last, Line.eval, Boolean.interpretation]
      | cast j' =>
          simp only [constBoolProgram0, Program.eval_gate_castSucc]
          exact constBoolProgram0_eval m (fun i => vals i.castSucc) x j'

def constBoolCircuit0 {m : ℕ} (vals : Fin m → Bool) : BoolCircuit 0 m :=
  ⟨constBoolProgram0 m vals, fun j => .gate j⟩

private theorem constBoolCircuit0_eval {m : ℕ} (vals : Fin m → Bool) (x : Fin 0 → Bool) :
    evalBool (constBoolCircuit0 vals) x = vals := by
  funext j
  exact constBoolProgram0_eval m vals x j

/-- **Exact Reverse Bridge (`MC → Cslib BoolCircuit`):** compile ANY `MCCircuit n m` (for ALL
`n, m : ℕ`) into an equivalent `Cslib` De Morgan `BoolCircuit n m` with explicit polynomial gate
count `≤ 4 * (k * (2 * (n + k) + 1) + m * (n + k + 1))`. -/
def mcCircuit_to_boolCircuit {n m : ℕ} (C : MCCircuit n m) : BoolCircuit n m :=
  match n with
  | 0 => constBoolCircuit0 (C.eval Fin.elim0)
  | n' + 1 => b2Circuit_to_boolCircuit (mcCircuit_to_b2Circuit (Nat.succ_pos n') C)

theorem mcCircuit_to_boolCircuit_eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) :
    evalBool (mcCircuit_to_boolCircuit C) x = C.eval x := by
  cases n with
  | zero =>
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hx
      exact constBoolCircuit0_eval (C.eval Fin.elim0) Fin.elim0
  | succ n' =>
      unfold mcCircuit_to_boolCircuit
      rw [b2Circuit_to_boolCircuit_eval, mcCircuit_to_b2Circuit_eval]

theorem mcCircuit_to_boolCircuit_size_le {n m : ℕ} (C : MCCircuit n m) :
    (mcCircuit_to_boolCircuit C).size ≤
      4 * (C.mcSize * (2 * (n + C.mcSize) + 1) + m * (n + C.mcSize + 1)) := by
  cases n with
  | zero =>
      change m ≤ 4 * (C.mcSize * (2 * (0 + C.mcSize) + 1) + m * (0 + C.mcSize + 1))
      have h1 : m ≤ m * (0 + C.mcSize + 1) := Nat.le_mul_of_pos_right m (by omega)
      omega
  | succ n' =>
      unfold mcCircuit_to_boolCircuit
      exact (b2Circuit_to_boolCircuit_size_le _).trans
        (Nat.mul_le_mul_left 4 (mcCircuit_to_b2Circuit_size_le (Nat.succ_pos n') C))

/-! ## Section 2: Global Potential Functions on `MC` & Unbounded-Depth Free-`XOR` Curve Floors -/

/-! ### 2A. Schnorr–Boyar–Peralta Exact `𝔽₂` Algebraic Degree Potential (`f2Degree ≤ mcSize + 1`) -/

/-- Exact `𝔽₂` algebraic normal form (ANF) degree of a Boolean function `f : (Fin n → Bool) → Bool`:
maximum cardinality of a subset `S ⊆ Fin n` with nonzero Möbius/ANF coefficient
`f2MonomialCoeff f S ≠ 0`. -/
def f2Degree {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) => f2MonomialCoeff f S ≠ 0).sup Finset.card

theorem f2Degree_le_iff {n d : ℕ} {f : (Fin n → Bool) → Bool} :
    f2Degree f ≤ d ↔ ∀ S : Finset (Fin n), f2MonomialCoeff f S ≠ 0 → S.card ≤ d := by
  unfold f2Degree
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every `MCAffine n` agrees with `FullBasisGateElimFloor.affineEval` for an explicit `ZMod 2`
linear functional. -/
private def mcAffineLin {n : ℕ} (a : MCAffine n) : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ i : Fin n, boolToZ2 (a.mask i) * v i
  map_add' u v := by
    simp_rw [Pi.add_apply, mul_add]
    exact Finset.sum_add_distrib
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

private theorem mcAffine_eq_affineEval {n : ℕ} (a : MCAffine n) :
    a.eval = affineEval (boolToZ2 a.const) (mcAffineLin a) := by
  funext x
  rfl

theorem f2MonomialCoeff_mcAffine_eq_zero {n : ℕ} (a : MCAffine n) (S : Finset (Fin n))
    (hcard : 2 ≤ S.card) :
    f2MonomialCoeff a.eval S = 0 := by
  rw [mcAffine_eq_affineEval]
  exact f2MonomialCoeff_affine (boolToZ2 a.const) (mcAffineLin a) S hcard

theorem f2MonomialCoeff_and_mcAffine {n : ℕ} (a : MCAffine n) (g : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) (hne : f2MonomialCoeff (fun x => a.eval x && g x) S ≠ 0) :
    ∃ S' ⊆ S, S.card ≤ S'.card + 1 ∧ f2MonomialCoeff g S' ≠ 0 := by
  rw [mcAffine_eq_affineEval] at hne
  exact f2MonomialCoeff_and_affine (boolToZ2 a.const) (mcAffineLin a) g S hne

/-- **Schnorr / Boyar–Peralta–Pochuev Exact `𝔽₂`-Degree Bound on `MCCircuit`:**
Every nonzero ANF monomial `S` of a single-output `MCCircuit n 1` satisfies
`S.card ≤ C.mcSize + 1` (proved directly by 1-gate restriction induction on the first `AND` gate
`g₀ = L₀ ∧ R₀`). -/
theorem mcCircuit_f2MonomialCoeff_card_le {n : ℕ} :
    ∀ (k : ℕ) (P : MCProgram n k) (out : MCAffine (n + k)) (S : Finset (Fin n)),
      f2MonomialCoeff (fun x => (⟨k, P, fun _ => out⟩ : MCCircuit n 1).eval x 0) S ≠ 0 →
      S.card ≤ k + 1
  | 0, .empty, out, S, hne => by
      by_contra hgt
      exact hne (f2MonomialCoeff_mcAffine_eq_zero out S (by omega))
  | k + 1, P, out, S, hne => by
      let g0 := P.firstGate
      let C : MCCircuit n 1 := ⟨k + 1, P, fun _ => out⟩
      let C0 : MCCircuit n 1 := MCCircuit.substFirst (MCAffine.constForm false) P (fun _ => out)
      let C1 : MCCircuit n 1 := MCCircuit.substFirst g0.2 P (fun _ => out)
      have hdecomp : (fun x => C.eval x 0) =
          fun x => xor (C0.eval x 0) (g0.1.eval x && xor (C0.eval x 0) (C1.eval x 0)) := by
        funext x
        cases hL : g0.1.eval x
        · have h0 := congrFun (MCCircuit.eval_substFirst (MCAffine.constForm false) P (fun _ => out) x
            (by simp [g0, hL])) (0 : Fin 1)
          change C0.eval x 0 = C.eval x 0 at h0
          rw [h0]; cases C.eval x 0 <;> rfl
        · have h1 := congrFun (MCCircuit.eval_substFirst g0.2 P (fun _ => out) x
            (by simp [g0, hL])) (0 : Fin 1)
          change C1.eval x 0 = C.eval x 0 at h1
          rw [h1]; cases C0.eval x 0 <;> cases C.eval x 0 <;> rfl
      change f2MonomialCoeff (fun x => C.eval x 0) S ≠ 0 at hne
      rw [hdecomp, f2MonomialCoeff_xor] at hne
      by_cases h0 : f2MonomialCoeff (fun x => C0.eval x 0) S ≠ 0
      · have ih := mcCircuit_f2MonomialCoeff_card_le k (P.substFirstGate (MCAffine.constForm false))
          (out.substFirst (MCAffine.constForm false)) S h0
        omega
      · push Not at h0
        rw [h0, zero_add] at hne
        obtain ⟨S', _, hcard, hne'⟩ := f2MonomialCoeff_and_mcAffine g0.1
          (fun x => xor (C0.eval x 0) (C1.eval x 0)) S hne
        rw [f2MonomialCoeff_xor] at hne'
        by_cases h0' : f2MonomialCoeff (fun x => C0.eval x 0) S' ≠ 0
        · have ih := mcCircuit_f2MonomialCoeff_card_le k (P.substFirstGate (MCAffine.constForm false))
            (out.substFirst (MCAffine.constForm false)) S' h0'
          omega
        · push Not at h0'
          rw [h0', zero_add] at hne'
          have ih := mcCircuit_f2MonomialCoeff_card_le k (P.substFirstGate g0.2)
            (out.substFirst g0.2) S' hne'
          omega

/-- **Global `𝔽₂`-Degree Potential on `MC` (`f2Degree_le_mcSize_add_one`):**
For EVERY `MCCircuit n 1` (unbounded depth, unlimited free `XOR`), `f2Degree (fun x => C.eval x 0) ≤ C.mcSize + 1`. -/
theorem f2Degree_le_mcSize_add_one {n : ℕ} (C : MCCircuit n 1) :
    f2Degree (fun x => C.eval x 0) ≤ C.mcSize + 1 := by
  rw [f2Degree_le_iff]
  intro S hne
  exact mcCircuit_f2MonomialCoeff_card_le C.mcSize C.program (C.outputs 0) S hne

/-- Shifted-subcube version: `HasANFDegreeAtLeast f d` forces `d ≤ C.mcSize + 1` (hence
`d - 1 ≤ C.mcSize`) for every `MCCircuit n 1` computing `f` or `!f`. -/
theorem mcCircuit_anfDegree_le_mcSize_add_one {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hdeg : HasANFDegreeAtLeast f d) (b : Bool) (C : MCCircuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) :
    d ≤ C.mcSize + 1 := by
  rcases hdeg with ⟨base, dirs, hcard, hne⟩
  let CS := C.shiftInputs base
  let C' : MCCircuit n 1 :=
    ⟨CS.mcSize, CS.program, fun j => if b then (CS.outputs j).not else CS.outputs j⟩
  have hev : (fun x => C'.eval x 0) = fun x => f (shiftCube base x) := by
    funext x
    unfold C' MCCircuit.eval
    dsimp only
    have hs : (CS.outputs 0).eval (CS.program.allWires x) =
        xor b (f (shiftCube base x)) := by
      have h1 := congrFun (C.eval_shiftInputs base x) 0
      rw [hcomp (shiftCube base x)] at h1
      exact h1
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hs]; exact Bool.false_xor _
    · simp only [↓reduceIte, MCAffine.eval_not]
      rw [hs]; simp
  have hle := f2Degree_le_mcSize_add_one C'
  rw [f2Degree_le_iff] at hle
  have hmem : dirs.card ≤ C'.mcSize + 1 := hle dirs (by rw [hev]; exact hne)
  simpa [C', CS, MCCircuit.shiftInputs, hcard] using hmem

/-- **Concrete Unbounded-Depth Free-`XOR` Curve-Membership MC Floor (`14 ≤ C.mcSize`):**
Every unrestricted-depth `MCCircuit 256 1` (with unlimited free `XOR`) computing Bitcoin's 256-bit
`secp256k1` curve-membership predicate `isValidSecpXBool` (or its negation) MUST use at least
**`14` `AND` gates**! -/
theorem secp256k1_isValidSecpX_mc_ge_14 (b : Bool) (C : MCCircuit 256 1)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (MAJ3SpectralPush.isValidSecpXBool xb)) :
    14 ≤ C.mcSize := by
  have h := mcCircuit_anfDegree_le_mcSize_add_one secp256k1_isValidSecpX_anfDegree_ge_15 b C hcomp
  omega

/-! ### 2B. Matrix Factorization, Sign-Rank, Nonnegative Shadow-Rank, & Communication Potentials on `MC` -/

/-- Exact real rank-`r` matrix factorization `M = A * B`. -/
def HasRealFact {X Y : Type*} (r : ℕ) (M : Matrix X Y ℝ) : Prop :=
  ∃ (A : Matrix X (Fin r) ℝ) (B : Matrix (Fin r) Y ℝ), M = A * B

theorem hasRealFact_implies_rank_le {X Y : Type*} [Fintype Y] {r : ℕ} {M : Matrix X Y ℝ}
    (h : HasRealFact r M) : M.rank ≤ r := by
  rcases h with ⟨A, B, rfl⟩
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

theorem hasRealFact_implies_signRealizes {X Y : Type*} {r : ℕ} {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) (h : HasRealFact r M) :
    ∃ (u : X → Fin r → ℝ) (v : Y → Fin r → ℝ), SignRealizes r M u v := by
  rcases h with ⟨A, B, hAB⟩
  refine ⟨fun x i => A x i, fun y i => B i y, fun x y => ?_⟩
  have hmul : (∑ i : Fin r, A x i * B i y) = M x y := by
    simpa [Matrix.mul_apply] using (congrFun (congrFun hAB x) y).symm
  rw [hmul, ← sq, hM.sq_eq_one]
  norm_num

theorem hasRealFact_implies_signRank_le {X Y : Type*} {r : ℕ} {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) (h : HasRealFact r M) :
    signRank M ≤ r := by
  obtain ⟨u, v, hR⟩ := hasRealFact_implies_signRealizes hM h
  exact signRank_le_of_signRealizes hR

theorem hasRealFact_comap {X Y X' Y' : Type*} {r : ℕ} {M : Matrix X Y ℝ}
    (fX : X' → X) (fY : Y' → Y) (h : HasRealFact r M) :
    HasRealFact r (M.submatrix fX fY) := by
  rcases h with ⟨A, B, rfl⟩
  refine ⟨A.submatrix fX id, B.submatrix id fY, ?_⟩
  ext x y
  simp [Matrix.submatrix_apply, Matrix.mul_apply]

theorem hasNonnegFact_comap {X Y X' Y' : Type*} {r : ℕ} {M : Matrix X Y ℝ}
    (fX : X' → X) (fY : Y' → Y) (h : HasNonnegFact r M) :
    HasNonnegFact r (M.submatrix fX fY) := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  refine ⟨A.submatrix fX id, B.submatrix id fY,
    fun x k => hA (fX x) k, fun k y => hB k (fY y), ?_⟩
  ext x y
  simp [Matrix.submatrix_apply, Matrix.mul_apply]

theorem hasRealFact_add {X Y : Type*} {r₁ r₂ : ℕ} {M₁ M₂ : Matrix X Y ℝ}
    (h₁ : HasRealFact r₁ M₁) (h₂ : HasRealFact r₂ M₂) :
    HasRealFact (r₁ + r₂) (M₁ + M₂) := by
  rcases h₁ with ⟨A₁, B₁, rfl⟩
  rcases h₂ with ⟨A₂, B₂, rfl⟩
  refine ⟨Matrix.of fun x k => Fin.addCases (A₁ x) (A₂ x) k,
    Matrix.of fun k y => Fin.addCases (fun i => B₁ i y) (fun j => B₂ j y) k, ?_⟩
  ext x y
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right]

theorem hasNonnegFact_add {X Y : Type*} {r₁ r₂ : ℕ} {M₁ M₂ : Matrix X Y ℝ}
    (h₁ : HasNonnegFact r₁ M₁) (h₂ : HasNonnegFact r₂ M₂) :
    HasNonnegFact (r₁ + r₂) (M₁ + M₂) := by
  rcases h₁ with ⟨A₁, B₁, hA₁, hB₁, rfl⟩
  rcases h₂ with ⟨A₂, B₂, hA₂, hB₂, rfl⟩
  refine ⟨Matrix.of fun x k => Fin.addCases (A₁ x) (A₂ x) k,
    Matrix.of fun k y => Fin.addCases (fun i => B₁ i y) (fun j => B₂ j y) k,
    fun x k => by
      dsimp only [Matrix.of_apply]
      exact Fin.addCases (motive := fun k => (0 : ℝ) ≤ Fin.addCases (A₁ x) (A₂ x) k)
        (fun i => by simpa using hA₁ x i) (fun j => by simpa using hA₂ x j) k,
    fun k y => by
      dsimp only [Matrix.of_apply]
      exact Fin.addCases (motive := fun k => (0 : ℝ) ≤ Fin.addCases (fun i => B₁ i y) (fun j => B₂ j y) k)
        (fun i => by simpa using hB₁ i y) (fun j => by simpa using hB₂ j y) k, ?_⟩
  ext x y
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right]

theorem hasRealFact_blockMask {X Y : Type*} {r : ℕ} {M : Matrix X Y ℝ}
    (p : X → Bool) (q : Y → Bool) (h : HasRealFact r M) :
    HasRealFact r (Matrix.of fun x y => if p x && q y then M x y else 0) := by
  rcases h with ⟨A, B, rfl⟩
  refine ⟨Matrix.of fun x k => if p x then A x k else 0,
    Matrix.of fun k y => if q y then B k y else 0, ?_⟩
  ext x y
  simp only [Matrix.of_apply, Matrix.mul_apply]
  cases p x <;> cases q y <;> simp

theorem hasNonnegFact_blockMask {X Y : Type*} {r : ℕ} {M : Matrix X Y ℝ}
    (p : X → Bool) (q : Y → Bool) (h : HasNonnegFact r M) :
    HasNonnegFact r (Matrix.of fun x y => if p x && q y then M x y else 0) := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  refine ⟨Matrix.of fun x k => if p x then A x k else 0,
    Matrix.of fun k y => if q y then B k y else 0,
    fun x k => by dsimp only [Matrix.of_apply]; split_ifs; exact hA x k; exact le_rfl,
    fun k y => by dsimp only [Matrix.of_apply]; split_ifs; exact hB k y; exact le_rfl, ?_⟩
  ext x y
  simp only [Matrix.of_apply, Matrix.mul_apply]
  cases p x <;> cases q y <;> simp

/-- Hadamard (entrywise) product closure for `HasNonnegFact`:
`HasNonnegFact r₁ M₁ → HasNonnegFact r₂ M₂ → HasNonnegFact (r₁ * r₂) (M₁ ⊙ M₂)`. -/
theorem hasNonnegFact_hadamard {X Y : Type*} {r₁ r₂ : ℕ} {M₁ M₂ : Matrix X Y ℝ}
    (h₁ : HasNonnegFact r₁ M₁) (h₂ : HasNonnegFact r₂ M₂) :
    HasNonnegFact (r₁ * r₂) (Matrix.of fun x y => M₁ x y * M₂ x y) := by
  rcases h₁ with ⟨A₁, B₁, hA₁, hB₁, rfl⟩
  rcases h₂ with ⟨A₂, B₂, hA₂, hB₂, rfl⟩
  let e : Fin r₁ × Fin r₂ ≃ Fin (r₁ * r₂) := finProdFinEquiv
  refine ⟨Matrix.of fun x k => A₁ x (e.symm k).1 * A₂ x (e.symm k).2,
    Matrix.of fun k y => B₁ (e.symm k).1 y * B₂ (e.symm k).2 y,
    fun x k => mul_nonneg (hA₁ x _) (hA₂ x _),
    fun k y => mul_nonneg (hB₁ _ y) (hB₂ _ y), ?_⟩
  ext x y
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [e.symm.sum_comp (fun p : Fin r₁ × Fin r₂ => (A₁ x p.1 * A₂ x p.2) * (B₁ p.1 y * B₂ p.2 y))]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Exact 4-block decomposition lemma for a bipartite matrix controlled by an affine switch
`L(u, v) = c_L ⊕ a(u) ⊕ b(v)`. -/
private theorem four_block_matrix_decomp {X Y : Type*}
    (cL : Bool) (a : X → Bool) (b : Y → Bool)
    (M M0 M1 : Matrix X Y ℝ)
    (h0 : ∀ x y, xor cL (xor (a x) (b y)) = false → M x y = M0 x y)
    (h1 : ∀ x y, xor cL (xor (a x) (b y)) = true → M x y = M1 x y) :
    M =
      (Matrix.of fun x y => if (!a x) && (b y == cL) then M0 x y else 0) +
      (Matrix.of fun x y => if (a x) && (b y == !cL) then M0 x y else 0) +
      (Matrix.of fun x y => if (!a x) && (b y == !cL) then M1 x y else 0) +
      (Matrix.of fun x y => if (a x) && (b y == cL) then M1 x y else 0) := by
  ext x y
  simp only [Matrix.add_apply, Matrix.of_apply]
  cases ha : a x <;> cases hb : b y <;> cases hc : cL
  · have h := h0 x y (by simp [ha, hb, hc]); simp [h]
  · have h := h1 x y (by simp [ha, hb, hc]); simp [h]
  · have h := h1 x y (by simp [ha, hb, hc]); simp [h]
  · have h := h0 x y (by simp [ha, hb, hc]); simp [h]
  · have h := h1 x y (by simp [ha, hb, hc]); simp [h]
  · have h := h0 x y (by simp [ha, hb, hc]); simp [h]
  · have h := h0 x y (by simp [ha, hb, hc]); simp [h]
  · have h := h1 x y (by simp [ha, hb, hc]); simp [h]

/-- Helper: combine four `HasNonnegFact r` blocks into `HasNonnegFact (4 * r)`. -/
private theorem hasNonnegFact_four_blocks {X Y : Type*} {r : ℕ}
    {M₁ M₂ M₃ M₄ : Matrix X Y ℝ}
    (h₁ : HasNonnegFact r M₁) (h₂ : HasNonnegFact r M₂)
    (h₃ : HasNonnegFact r M₃) (h₄ : HasNonnegFact r M₄) :
    HasNonnegFact (4 * r) (M₁ + M₂ + M₃ + M₄) := by
  have h12 := hasNonnegFact_add h₁ h₂
  have h123 := hasNonnegFact_add h12 h₃
  have h1234 := hasNonnegFact_add h123 h₄
  have hdim : r + r + r + r = 4 * r := by ring
  rwa [hdim] at h1234

/-- Helper: combine four `HasRealFact r` blocks into `HasRealFact (4 * r)`. -/
private theorem hasRealFact_four_blocks {X Y : Type*} {r : ℕ}
    {M₁ M₂ M₃ M₄ : Matrix X Y ℝ}
    (h₁ : HasRealFact r M₁) (h₂ : HasRealFact r M₂)
    (h₃ : HasRealFact r M₃) (h₄ : HasRealFact r M₄) :
    HasRealFact (4 * r) (M₁ + M₂ + M₃ + M₄) := by
  have h12 := hasRealFact_add h₁ h₂
  have h123 := hasRealFact_add h12 h₃
  have h1234 := hasRealFact_add h123 h₄
  have hdim : r + r + r + r = 4 * r := by ring
  rwa [hdim] at h1234

/-- **Global Nonnegative Shadow-Rank Potential on `MC` (`mcCircuit_hasNonnegFact`):**
For EVERY `MCCircuit (nA + nB) 1` of size `k = C.mcSize`, its bipartite `0/1` indicator matrix has
a classical nonnegative shadow factorization of dimension **`2 * 4 ^ k`**! -/
theorem mcCircuit_hasNonnegFact {nA nB : ℕ} :
    ∀ (k : ℕ) (P : MCProgram (nA + nB) k) (out : MCAffine ((nA + nB) + k)),
      HasNonnegFact (2 * 4 ^ k)
        (boolZeroOneMatrix fun u v => (⟨k, P, fun _ => out⟩ : MCCircuit (nA + nB) 1).eval (Fin.append u v) 0)
  | 0, .empty, out => by
      let out' : MCAffine (nA + nB) := out
      let c := out'.const
      let a := out'.leftPart.eval
      let b := out'.rightPart.eval
      refine ⟨Matrix.of fun u i =>
          if i = ⟨0, by decide⟩ then (if a u = false then (1 : ℝ) else 0)
          else (if a u = true then (1 : ℝ) else 0),
        Matrix.of fun i v =>
          if i = ⟨0, by decide⟩ then (if xor c (b v) = true then (1 : ℝ) else 0)
          else (if xor c (b v) = false then (1 : ℝ) else 0),
        fun u i => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num,
        fun i v => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num, ?_⟩
      ext u v
      change (if out'.eval (Fin.append u v) then (1 : ℝ) else 0) =
        ∑ i : Fin 2,
          (if i = ⟨0, by decide⟩ then (if a u = false then (1 : ℝ) else 0)
           else (if a u = true then (1 : ℝ) else 0)) *
          (if i = ⟨0, by decide⟩ then (if xor c (b v) = true then (1 : ℝ) else 0)
           else (if xor c (b v) = false then (1 : ℝ) else 0))
      rw [MCAffine.eval_append, Fin.sum_univ_two]
      change (if xor c (xor (a u) (b v)) then (1 : ℝ) else 0) = _
      cases hc : c <;> cases ha : a u <;> cases hb : b v <;> norm_num
  | k + 1, P, out => by
      let g0 := P.firstGate
      let C : MCCircuit (nA + nB) 1 := ⟨k + 1, P, fun _ => out⟩
      let C0 : MCCircuit (nA + nB) 1 := MCCircuit.substFirst (MCAffine.constForm false) P (fun _ => out)
      let C1 : MCCircuit (nA + nB) 1 := MCCircuit.substFirst g0.2 P (fun _ => out)
      have ih0 := mcCircuit_hasNonnegFact k (P.substFirstGate (MCAffine.constForm false))
        (out.substFirst (MCAffine.constForm false))
      have ih1 := mcCircuit_hasNonnegFact k (P.substFirstGate g0.2) (out.substFirst g0.2)
      have hdecomp := four_block_matrix_decomp g0.1.const g0.1.leftPart.eval g0.1.rightPart.eval
        (boolZeroOneMatrix fun u v => C.eval (Fin.append u v) 0)
        (boolZeroOneMatrix fun u v => C0.eval (Fin.append u v) 0)
        (boolZeroOneMatrix fun u v => C1.eval (Fin.append u v) 0)
        (fun u v hL => by
          have hL' : g0.1.eval (Fin.append u v) = false := by
            rw [MCAffine.eval_append]; exact hL
          have h0 := congrFun (MCCircuit.eval_substFirst (m := 1) (MCAffine.constForm false) P (fun _ => out)
            (Fin.append u v) (by simp [g0, hL'])) 0
          change boolZeroOneMatrix _ u v = boolZeroOneMatrix _ u v
          simp only [boolZeroOneMatrix, Matrix.of_apply]
          exact congrArg (fun z => if z then (1 : ℝ) else 0) h0.symm)
        (fun u v hL => by
          have hL' : g0.1.eval (Fin.append u v) = true := by
            rw [MCAffine.eval_append]; exact hL
          have h1 := congrFun (MCCircuit.eval_substFirst (m := 1) g0.2 P (fun _ => out)
            (Fin.append u v) (by simp [g0, hL'])) 0
          simp only [boolZeroOneMatrix, Matrix.of_apply]
          exact congrArg (fun z => if z then (1 : ℝ) else 0) h1.symm)
      have h4 := hasNonnegFact_four_blocks
        (hasNonnegFact_blockMask (fun u => !g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == g0.1.const) ih0)
        (hasNonnegFact_blockMask (fun u => g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == !g0.1.const) ih0)
        (hasNonnegFact_blockMask (fun u => !g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == !g0.1.const) ih1)
        (hasNonnegFact_blockMask (fun u => g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == g0.1.const) ih1)
      have hdim : 4 * (2 * 4 ^ k) = 2 * 4 ^ (k + 1) := by ring
      rw [← hdim]
      exact hdecomp.symm ▸ h4

/-- **Global Exact Real-Factorization Potential on `MC` (`mcCircuit_sign_hasRealFact`):**
For EVERY `MCCircuit (nA + nB) 1` of size `k = C.mcSize`, its bipartite `±1` sign matrix
`boolSignMatrix f` has an exact real factorization of dimension **`4 ^ k`** — simultaneously
bounding `signRank ≤ 4 ^ k` AND `realRank ≤ 4 ^ k`! -/
theorem mcCircuit_sign_hasRealFact {nA nB : ℕ} :
    ∀ (k : ℕ) (P : MCProgram (nA + nB) k) (out : MCAffine ((nA + nB) + k)),
      HasRealFact (4 ^ k)
        (boolSignMatrix fun u v => (⟨k, P, fun _ => out⟩ : MCCircuit (nA + nB) 1).eval (Fin.append u v) 0)
  | 0, .empty, out => by
      let out' : MCAffine (nA + nB) := out
      refine ⟨Matrix.of fun u _ => boolSign out'.const * boolSign (out'.leftPart.eval u),
        Matrix.of fun _ v => boolSign (out'.rightPart.eval v), ?_⟩
      ext u v
      change (boolSign (out'.eval (Fin.append u v)) : ℝ) =
        ∑ _ : Fin 1, (boolSign out'.const * boolSign (out'.leftPart.eval u) : ℝ) *
          (boolSign (out'.rightPart.eval v) : ℝ)
      rw [MCAffine.eval_append, Fin.sum_univ_one]
      cases out'.const <;> cases out'.leftPart.eval u <;> cases out'.rightPart.eval v <;>
        norm_num [boolSign]
  | k + 1, P, out => by
      let g0 := P.firstGate
      let C : MCCircuit (nA + nB) 1 := ⟨k + 1, P, fun _ => out⟩
      let C0 : MCCircuit (nA + nB) 1 := MCCircuit.substFirst (MCAffine.constForm false) P (fun _ => out)
      let C1 : MCCircuit (nA + nB) 1 := MCCircuit.substFirst g0.2 P (fun _ => out)
      have ih0 := mcCircuit_sign_hasRealFact k (P.substFirstGate (MCAffine.constForm false))
        (out.substFirst (MCAffine.constForm false))
      have ih1 := mcCircuit_sign_hasRealFact k (P.substFirstGate g0.2) (out.substFirst g0.2)
      have hdecomp := four_block_matrix_decomp g0.1.const g0.1.leftPart.eval g0.1.rightPart.eval
        (boolSignMatrix fun u v => C.eval (Fin.append u v) 0)
        (boolSignMatrix fun u v => C0.eval (Fin.append u v) 0)
        (boolSignMatrix fun u v => C1.eval (Fin.append u v) 0)
        (fun u v hL => by
          have hL' : g0.1.eval (Fin.append u v) = false := by
            rw [MCAffine.eval_append]; exact hL
          have h0 := congrFun (MCCircuit.eval_substFirst (m := 1) (MCAffine.constForm false) P (fun _ => out)
            (Fin.append u v) (by simp [g0, hL'])) 0
          simp only [boolSignMatrix, Matrix.of_apply]
          exact congrArg (fun z => (boolSign z : ℝ)) h0.symm)
        (fun u v hL => by
          have hL' : g0.1.eval (Fin.append u v) = true := by
            rw [MCAffine.eval_append]; exact hL
          have h1 := congrFun (MCCircuit.eval_substFirst (m := 1) g0.2 P (fun _ => out)
            (Fin.append u v) (by simp [g0, hL'])) 0
          simp only [boolSignMatrix, Matrix.of_apply]
          exact congrArg (fun z => (boolSign z : ℝ)) h1.symm)
      have h4 := hasRealFact_four_blocks
        (hasRealFact_blockMask (fun u => !g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == g0.1.const) ih0)
        (hasRealFact_blockMask (fun u => g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == !g0.1.const) ih0)
        (hasRealFact_blockMask (fun u => !g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == !g0.1.const) ih1)
        (hasRealFact_blockMask (fun u => g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == g0.1.const) ih1)
      have hdim : 4 * 4 ^ k = 4 ^ (k + 1) := by ring
      rw [← hdim]
      exact hdecomp.symm ▸ h4

/-- **Encoded-Domain Nonnegative Shadow-Rank Upper Bound (`nonnegRank_le_two_mul_four_pow_mc`):**
For ANY bipartite function `f : X → Y → Bool` computed by an `MCCircuit (nA + nB) 1` under ANY
encodings `encA : X → Cube nA` and `encB : Y → Cube nB`:
1. `HasNonnegFact (2 * 4 ^ C.mcSize) (boolZeroOneMatrix f)`,
2. `nonnegRank (boolZeroOneMatrix f) ≤ 2 * 4 ^ C.mcSize`,
3. `psdRank (boolZeroOneMatrix f) ≤ 2 * 4 ^ C.mcSize`. -/
theorem nonnegRank_le_two_mul_four_pow_mc {X Y : Type*} {nA nB : ℕ}
    (encA : X → Cube nA) (encB : Y → Cube nB) (f : X → Y → Bool)
    (C : MCCircuit (nA + nB) 1)
    (hC : ∀ x y, C.eval (Fin.append (encA x) (encB y)) 0 = f x y) :
    HasNonnegFact (2 * 4 ^ C.mcSize) (boolZeroOneMatrix f) ∧
    nonnegRank (boolZeroOneMatrix f) ≤ 2 * 4 ^ C.mcSize ∧
    psdRank (boolZeroOneMatrix f) ≤ 2 * 4 ^ C.mcSize := by
  have hbase := mcCircuit_hasNonnegFact C.mcSize C.program (C.outputs 0)
  have hsub : (boolZeroOneMatrix fun u v => C.eval (Fin.append u v) 0).submatrix encA encB =
      boolZeroOneMatrix f := by
    ext x y
    simp [boolZeroOneMatrix, Matrix.submatrix_apply, hC x y]
  have hN : HasNonnegFact (2 * 4 ^ C.mcSize) (boolZeroOneMatrix f) := by
    rw [← hsub]
    exact hasNonnegFact_comap encA encB hbase
  exact ⟨hN, nonnegRank_le_of_hasNonnegFact hN,
    psdRank_le_of_hasPSDFact (hasNonnegFact_implies_hasPSDFact hN)⟩

/-- **Encoded-Domain Sign-Rank & Real-Rank Upper Bounds (`signRank_le_four_pow_mc`):**
For ANY bipartite function `f : X → Y → Bool` computed by an `MCCircuit (nA + nB) 1` under ANY
encodings `encA : X → Cube nA` and `encB : Y → Cube nB`:
1. `HasRealFact (4 ^ C.mcSize) (boolSignMatrix f)`,
2. `signRank (boolSignMatrix f) ≤ 4 ^ C.mcSize`,
3. `signRank (signOfZeroOne (boolZeroOneMatrix f)) ≤ 4 ^ C.mcSize`,
4. `[Fintype Y] → (boolSignMatrix f).rank ≤ 4 ^ C.mcSize`. -/
theorem signRank_le_four_pow_mc {X Y : Type*} {nA nB : ℕ}
    (encA : X → Cube nA) (encB : Y → Cube nB) (f : X → Y → Bool)
    (C : MCCircuit (nA + nB) 1)
    (hC : ∀ x y, C.eval (Fin.append (encA x) (encB y)) 0 = f x y) :
    HasRealFact (4 ^ C.mcSize) (boolSignMatrix f) ∧
    signRank (boolSignMatrix f) ≤ 4 ^ C.mcSize ∧
    signRank (signOfZeroOne (boolZeroOneMatrix f)) ≤ 4 ^ C.mcSize := by
  have hbase := mcCircuit_sign_hasRealFact C.mcSize C.program (C.outputs 0)
  have hsub : (boolSignMatrix fun u v => C.eval (Fin.append u v) 0).submatrix encA encB =
      boolSignMatrix f := by
    ext x y
    simp [boolSignMatrix, Matrix.submatrix_apply, hC x y]
  have hR : HasRealFact (4 ^ C.mcSize) (boolSignMatrix f) := by
    rw [← hsub]
    exact hasRealFact_comap encA encB hbase
  have hRneg : HasRealFact (4 ^ C.mcSize) (signOfZeroOne (boolZeroOneMatrix f)) := by
    rcases hR with ⟨A, B, hAB⟩
    refine ⟨-A, B, ?_⟩
    have hneg : signOfZeroOne (boolZeroOneMatrix f) = -(boolSignMatrix f) := by
      rw [boolSignMatrix_eq_neg_signOfZeroOne, neg_neg]
    rw [hneg, hAB, Matrix.neg_mul]
  exact ⟨hR,
    hasRealFact_implies_signRank_le (isSignMatrix_boolSignMatrix f) hR,
    hasRealFact_implies_signRank_le (isSignMatrix_signOfZeroOne (isZeroOneMatrix_boolZeroOneMatrix f)) hRneg⟩

theorem realRank_sign_le_four_pow_mc {X Y : Type*} [Fintype Y] {nA nB : ℕ}
    (encA : X → Cube nA) (encB : Y → Cube nB) (f : X → Y → Bool)
    (C : MCCircuit (nA + nB) 1)
    (hC : ∀ x y, C.eval (Fin.append (encA x) (encB y)) 0 = f x y) :
    (boolSignMatrix f).rank ≤ 4 ^ C.mcSize :=
  hasRealFact_implies_rank_le (signRank_le_four_pow_mc encA encB f C hC).1

/-- **Deterministic Two-Party Communication Protocol from `MCCircuit` (`mcCircuit_to_commProtocol`):**
Every `MCCircuit (nA + nB) 1` of size `k` compiles into a deterministic `CommProtocol` of depth
`≤ 2 * k + 2` and leaf count `≤ 4 ^ (k + 1)` (Alice and Bob exchange `2` bits per `AND` gate to
resolve `L_0(u, v) = c_L ⊕ a(u) ⊕ b(v)`, then `2` bits at the final affine leaf). -/
def mcProgramToComm {nA nB : ℕ} :
    ∀ {k : ℕ}, MCProgram (nA + nB) k → MCAffine ((nA + nB) + k) →
      CommProtocol (Cube nA) (Cube nB) Bool
  | 0, .empty, out =>
      let out' : MCAffine (nA + nB) := out
      CommProtocol.alice out'.leftPart.eval
        (CommProtocol.bob out'.rightPart.eval
          (.leaf (xor out'.const (xor true true)))
          (.leaf (xor out'.const (xor true false))))
        (CommProtocol.bob out'.rightPart.eval
          (.leaf (xor out'.const (xor false true)))
          (.leaf (xor out'.const (xor false false))))
  | _ + 1, P, out =>
      let g0 := P.firstGate
      let p0 := mcProgramToComm (P.substFirstGate (MCAffine.constForm false))
        (out.substFirst (MCAffine.constForm false))
      let p1 := mcProgramToComm (P.substFirstGate g0.2) (out.substFirst g0.2)
      CommProtocol.alice g0.1.leftPart.eval
        (CommProtocol.bob g0.1.rightPart.eval
          (if xor g0.1.const (xor true true) then p1 else p0)
          (if xor g0.1.const (xor true false) then p1 else p0))
        (CommProtocol.bob g0.1.rightPart.eval
          (if xor g0.1.const (xor false true) then p1 else p0)
          (if xor g0.1.const (xor false false) then p1 else p0))

def mcCircuit_to_commProtocol {nA nB : ℕ} (C : MCCircuit (nA + nB) 1) :
    CommProtocol (Cube nA) (Cube nB) Bool :=
  mcProgramToComm C.program (C.outputs 0)

private theorem mcProgramToComm_eval {nA nB : ℕ} :
    ∀ {k : ℕ} (P : MCProgram (nA + nB) k) (out : MCAffine ((nA + nB) + k))
      (u : Cube nA) (v : Cube nB),
      (mcProgramToComm P out).eval u v =
        (⟨k, P, fun _ => out⟩ : MCCircuit (nA + nB) 1).eval (Fin.append u v) 0
  | 0, .empty, out, u, v => by
      let out' : MCAffine (nA + nB) := out
      change (CommProtocol.alice out'.leftPart.eval
        (CommProtocol.bob out'.rightPart.eval
          (.leaf (xor out'.const (xor true true)))
          (.leaf (xor out'.const (xor true false))))
        (CommProtocol.bob out'.rightPart.eval
          (.leaf (xor out'.const (xor false true)))
          (.leaf (xor out'.const (xor false false))))).eval u v = out'.eval (Fin.append u v)
      rw [MCAffine.eval_append]
      cases ha : out'.leftPart.eval u <;> cases hb : out'.rightPart.eval v <;>
        simp [CommProtocol.eval, ha, hb]
  | k + 1, P, out, u, v => by
      let g0 := P.firstGate
      have ih0 := mcProgramToComm_eval (P.substFirstGate (MCAffine.constForm false))
        (out.substFirst (MCAffine.constForm false)) u v
      have ih1 := mcProgramToComm_eval (P.substFirstGate g0.2)
        (out.substFirst g0.2) u v
      have hL : g0.1.eval (Fin.append u v) =
          xor g0.1.const (xor (g0.1.leftPart.eval u) (g0.1.rightPart.eval v)) :=
        MCAffine.eval_append g0.1 u v
      have h0 : (⟨k, P.substFirstGate (MCAffine.constForm false),
          fun _ => out.substFirst (MCAffine.constForm false)⟩ : MCCircuit (nA + nB) 1).eval
            (Fin.append u v) 0 =
          (⟨k + 1, P, fun _ => out⟩ : MCCircuit (nA + nB) 1).eval (Fin.append u v) 0 →
          (mcProgramToComm (P.substFirstGate (MCAffine.constForm false))
            (out.substFirst (MCAffine.constForm false))).eval u v =
          (⟨k + 1, P, fun _ => out⟩ : MCCircuit (nA + nB) 1).eval (Fin.append u v) 0 := by
        intro h; rw [ih0, h]
      have h1 : (⟨k, P.substFirstGate g0.2,
          fun _ => out.substFirst g0.2⟩ : MCCircuit (nA + nB) 1).eval
            (Fin.append u v) 0 =
          (⟨k + 1, P, fun _ => out⟩ : MCCircuit (nA + nB) 1).eval (Fin.append u v) 0 →
          (mcProgramToComm (P.substFirstGate g0.2)
            (out.substFirst g0.2)).eval u v =
          (⟨k + 1, P, fun _ => out⟩ : MCCircuit (nA + nB) 1).eval (Fin.append u v) 0 := by
        intro h; rw [ih1, h]
      cases ha : g0.1.leftPart.eval u <;> cases hb : g0.1.rightPart.eval v <;>
        cases hc : g0.1.const <;>
        simp only [mcProgramToComm, CommProtocol.eval, g0, ha, hb, hc, ↓reduceIte,
          Bool.false_eq_true, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
      · exact h0 (congrFun (MCCircuit.eval_substFirst (m := 1) (MCAffine.constForm false) P (fun _ => out)
          (Fin.append u v) (by simp [g0, hL, ha, hb, hc])) 0)
      · exact h1 (congrFun (MCCircuit.eval_substFirst (m := 1) g0.2 P (fun _ => out)
          (Fin.append u v) (by simp [g0, hL, ha, hb, hc])) 0)
      · exact h1 (congrFun (MCCircuit.eval_substFirst (m := 1) g0.2 P (fun _ => out)
          (Fin.append u v) (by simp [g0, hL, ha, hb, hc])) 0)
      · exact h0 (congrFun (MCCircuit.eval_substFirst (m := 1) (MCAffine.constForm false) P (fun _ => out)
          (Fin.append u v) (by simp [g0, hL, ha, hb, hc])) 0)
      · exact h1 (congrFun (MCCircuit.eval_substFirst (m := 1) g0.2 P (fun _ => out)
          (Fin.append u v) (by simp [g0, hL, ha, hb, hc])) 0)
      · exact h0 (congrFun (MCCircuit.eval_substFirst (m := 1) (MCAffine.constForm false) P (fun _ => out)
          (Fin.append u v) (by simp [g0, hL, ha, hb, hc])) 0)
      · exact h0 (congrFun (MCCircuit.eval_substFirst (m := 1) (MCAffine.constForm false) P (fun _ => out)
          (Fin.append u v) (by simp [g0, hL, ha, hb, hc])) 0)
      · exact h1 (congrFun (MCCircuit.eval_substFirst (m := 1) g0.2 P (fun _ => out)
          (Fin.append u v) (by simp [g0, hL, ha, hb, hc])) 0)

private theorem mcProgramToComm_depth {nA nB : ℕ} :
    ∀ {k : ℕ} (P : MCProgram (nA + nB) k) (out : MCAffine ((nA + nB) + k)),
      (mcProgramToComm P out).depth = 2 * k + 2
  | 0, .empty, _ => rfl
  | k + 1, P, out => by
      have ih0 := mcProgramToComm_depth (P.substFirstGate (MCAffine.constForm false))
        (out.substFirst (MCAffine.constForm false))
      have ih1 := mcProgramToComm_depth (P.substFirstGate P.firstGate.2)
        (out.substFirst P.firstGate.2)
      cases h : P.firstGate.1.const <;>
        simp only [mcProgramToComm, CommProtocol.depth, h, Bool.false_eq_true, ↓reduceIte,
          Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, ih0, ih1, max_self] <;> omega

private theorem mcProgramToComm_leafCount {nA nB : ℕ} :
    ∀ {k : ℕ} (P : MCProgram (nA + nB) k) (out : MCAffine ((nA + nB) + k)),
      (mcProgramToComm P out).leafCount = 4 ^ (k + 1)
  | 0, .empty, _ => rfl
  | k + 1, P, out => by
      have ih0 := mcProgramToComm_leafCount (P.substFirstGate (MCAffine.constForm false))
        (out.substFirst (MCAffine.constForm false))
      have ih1 := mcProgramToComm_leafCount (P.substFirstGate P.firstGate.2)
        (out.substFirst P.firstGate.2)
      cases h : P.firstGate.1.const <;>
        simp only [mcProgramToComm, CommProtocol.leafCount, h, Bool.false_eq_true, ↓reduceIte,
          Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, ih0, ih1] <;> ring

theorem mcCircuit_to_commProtocol_eval {nA nB : ℕ} (C : MCCircuit (nA + nB) 1)
    (u : Cube nA) (v : Cube nB) :
    (mcCircuit_to_commProtocol C).eval u v = C.eval (Fin.append u v) 0 :=
  mcProgramToComm_eval C.program (C.outputs 0) u v

theorem mcCircuit_to_commProtocol_depth {nA nB : ℕ} (C : MCCircuit (nA + nB) 1) :
    (mcCircuit_to_commProtocol C).depth = 2 * C.mcSize + 2 :=
  mcProgramToComm_depth C.program (C.outputs 0)

theorem mcCircuit_to_commProtocol_leafCount {nA nB : ℕ} (C : MCCircuit (nA + nB) 1) :
    (mcCircuit_to_commProtocol C).leafCount = 4 ^ (C.mcSize + 1) :=
  mcProgramToComm_leafCount C.program (C.outputs 0)

/-! ### 2C. Concrete Unconditional Bitcoin `secp256k1` & `secp384k1` Unbounded-Depth Free-`XOR` `MC` Floors -/

/-- Exact real rank of `ipMatrix b` (`2 ^ b`), proved cleanly via Walsh–Hadamard orthogonality. -/
theorem ipMatrix_realRank (b : ℕ) : (ipMatrix b).rank = 2 ^ b := by
  let H := ipMatrix b
  have hH_orth : H * Hᵀ = Matrix.diagonal (fun _ : Cube b => (2 : ℝ) ^ b) := by
    ext x y
    rw [Matrix.mul_apply]
    have hterm : ∀ z : Cube b, H x z * Hᵀ z y = ((walshChar x z * walshChar y z : ℤ) : ℝ) := fun z => by
      simp [H, ipMatrix, boolSignMatrix, Matrix.transpose_apply, ← walshChar_eq_boolSign]
    simp_rw [hterm]
    rw [← Int.cast_sum, walshChar_orthogonality x y]
    split_ifs with hxy <;> simp [hxy]
  have hdet_mul : (H * Hᵀ).det ≠ 0 := by
    rw [hH_orth, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero b (by norm_num)
  have hdet : H.det ≠ 0 := fun h0 => hdet_mul (by rw [Matrix.det_mul, h0, zero_mul])
  simpa [Cube] using Matrix.rank_of_det_ne_zero hdet

/-- Arithmetic helper: `2 ^ e < 4 ^ k → e / 2 + 1 ≤ k`. -/
private theorem mc_ge_of_pow_lt_four_pow {e k : ℕ} (h : 2 ^ e < 4 ^ k) : e / 2 + 1 ≤ k := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rw [h4] at h
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  omega

/-- Arithmetic helper: `2 ^ e ≤ 4 ^ k → (e + 1) / 2 ≤ k`. -/
private theorem mc_ge_of_pow_le_four_pow {e k : ℕ} (h : 2 ^ e ≤ 4 ^ k) : (e + 1) / 2 ≤ k := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rw [h4] at h
  have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

/-- Arithmetic helper: `2 ^ e ≤ 2 * 4 ^ k → e / 2 ≤ k`. -/
private theorem mc_ge_of_pow_le_two_mul_four_pow {e k : ℕ} (h : 2 ^ e ≤ 2 * 4 ^ k) :
    e / 2 ≤ k := by
  have h4 : 2 * 4 ^ k = 2 ^ (2 * k + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ, mul_comm]
  rw [h4] at h
  have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

/-- **Bitcoin `secp256k1` Unbounded-Depth Free-`XOR` `MC` Floor on Split-Key Inner Product
(`secp256k1_splitInnerProd_mc_floor`):**
For ANY input bit-widths `nA, nB` and ANY public-key encodings `encA, encB : ShortKeys → Cube _`
(including compressed 257-bit public keys `encodeCompressedSecpPoint` and uncompressed 513-bit
`encodeSecpPoint`), EVERY unrestricted-depth `MCCircuit (nA + nB) 1` (with UNLIMITED free `XOR`)
computing `secpSplitInnerProd` satisfies:
1. `64 ≤ C.mcSize` (via Forster sign-rank `2^127 < signRank ≤ 4^k`, beating `≥ 63`),
2. `127 ≤ C.mcSize` (via `ShadowDimensionFloor` sharp `2^254 ≤ nonnegRank ≤ 2 * 4^k`),
3. **`128 ≤ C.mcSize`** (via exact real rank `2^255 ≤ 4^k`)! -/
theorem secp256k1_splitInnerProd_mc_floor {nA nB : ℕ}
    (encA : ShortKeys → Cube nA) (encB : ShortKeys → Cube nB)
    (C : MCCircuit (nA + nB) 1)
    (hC : ∀ P Q : ShortKeys, C.eval (Fin.append (encA P) (encB Q)) 0 = secpSplitInnerProd P Q) :
    64 ≤ C.mcSize ∧ 127 ≤ C.mcSize ∧ 128 ≤ C.mcSize := by
  have hsr_up := (signRank_le_four_pow_mc encA encB secpSplitInnerProd C hC).2.1
  have hsr_lo := secp256k1_split_innerProd_signRank_ge_2pow127.1
  have h64 : 64 ≤ C.mcSize := mc_ge_of_pow_lt_four_pow (lt_of_lt_of_le hsr_lo hsr_up)
  have hnn_up := (nonnegRank_le_two_mul_four_pow_mc encA encB secpSplitInnerProd C hC).2.1
  have hnn_lo := secp256k1_lp_shadow_dimension_ge_2_pow_126.2.2.2
  have h127 : 127 ≤ C.mcSize := mc_ge_of_pow_le_two_mul_four_pow (hnn_lo.trans hnn_up)
  have hR := (signRank_le_four_pow_mc encA encB secpSplitInnerProd C hC).1
  have hR_ip : HasRealFact (4 ^ C.mcSize) (ipMatrix 255) := by
    have hsub : secpSplitInnerProdMatrix.submatrix shortKeyEquiv shortKeyEquiv = ipMatrix 255 := by
      ext x y
      simp [secpSplitInnerProdMatrix, ipMatrix, boolSignMatrix, secpSplitInnerProd_shortKeyEquiv]
    rw [← hsub]
    exact hasRealFact_comap shortKeyEquiv shortKeyEquiv hR
  have hrk : 2 ^ 255 ≤ 4 ^ C.mcSize := by
    rw [← ipMatrix_realRank 255]
    exact hasRealFact_implies_rank_le hR_ip
  have h128 : 128 ≤ C.mcSize := mc_ge_of_pow_le_four_pow hrk
  exact ⟨h64, h127, h128⟩

/-- Matching unbounded-depth free-`XOR` `MC` floor on `CommunicationFloor.splitKeyInnerProd`
`(x • G, r)`: `64 ≤`, `127 ≤`, and **`128 ≤ C.mcSize`**! -/
theorem secp256k1_splitKeyInnerProd_mc_floor {nA : ℕ}
    (encA : ShortKeys → Cube nA)
    (C : MCCircuit (nA + 255) 1)
    (hC : ∀ (P : ShortKeys) (r : Cube 255),
      C.eval (Fin.append (encA P) r) 0 = splitKeyInnerProd P r) :
    64 ≤ C.mcSize ∧ 127 ≤ C.mcSize ∧ 128 ≤ C.mcSize := by
  have hsr_up := (signRank_le_four_pow_mc encA id splitKeyInnerProd C hC).2.1
  have hsr_lo := secp256k1_splitKeyInnerProd_signRank_ge_2pow127
  have h64 : 64 ≤ C.mcSize := mc_ge_of_pow_lt_four_pow (lt_of_lt_of_le hsr_lo hsr_up)
  have hN := (nonnegRank_le_two_mul_four_pow_mc encA id splitKeyInnerProd C hC).1
  have hsupp : ∀ P r, splitKeyInnerProd P r = true ↔ 0 < boolZeroOneMatrix splitKeyInnerProd P r := by
    intro P r; unfold boolZeroOneMatrix; cases h : splitKeyInnerProd P r <;> simp [h]
  have h254 := (secp256k1_splitKey_lp_shadow_dimension_ge_2_pow_127 hsupp hN).2
  have h127 : 127 ≤ C.mcSize := mc_ge_of_pow_le_two_mul_four_pow h254
  have hR := (signRank_le_four_pow_mc encA id splitKeyInnerProd C hC).1
  have hR_ip : HasRealFact (4 ^ C.mcSize) (ipMatrix 255) := by
    have hsub : (boolSignMatrix splitKeyInnerProd).submatrix shortKeyEquiv id = ipMatrix 255 := by
      ext x y
      simp [ipMatrix, boolSignMatrix, splitKeyInnerProd_shortKeyEquiv]
    rw [← hsub]
    exact hasRealFact_comap shortKeyEquiv id hR
  have hrk : 2 ^ 255 ≤ 4 ^ C.mcSize := by
    rw [← ipMatrix_realRank 255]
    exact hasRealFact_implies_rank_le hR_ip
  exact ⟨h64, h127, mc_ge_of_pow_le_four_pow hrk⟩

/-- Concrete compressed 257-bit public-key specialization on `secp256k1` (`B_2`, `U_2`, and `MC`):
every unrestricted-depth `B2Circuit` requires `128 ≤ nonlinearGateCount`, and every `BoolCircuit`
requires `128 ≤ binaryGateCount ≤ size`. -/
theorem secp256k1_compressed_splitInnerProd_b2_and_u2_ge_128 :
    (∀ C : B2Circuit (257 + 257) 1,
      (∀ P Q : ShortKeys,
        C.eval (Fin.append (encodeCompressedSecpPoint P.val) (encodeCompressedSecpPoint Q.val)) 0 =
          secpSplitInnerProd P Q) →
      128 ≤ C.nonlinearGateCount ∧ 128 ≤ C.size) ∧
    (∀ C : BoolCircuit (257 + 257) 1,
      (∀ P Q : ShortKeys,
        evalBool C (Fin.append (encodeCompressedSecpPoint P.val) (encodeCompressedSecpPoint Q.val)) 0 =
          secpSplitInnerProd P Q) →
      128 ≤ binaryGateCount C ∧ 128 ≤ C.size) := by
  constructor
  · intro C hC
    have hmc := (secp256k1_splitInnerProd_mc_floor
      (fun P : ShortKeys => encodeCompressedSecpPoint P.val)
      (fun Q : ShortKeys => encodeCompressedSecpPoint Q.val)
      (b2Circuit_to_mcCircuit C)
      (fun P Q => by rw [b2Circuit_to_mcCircuit_eval]; exact hC P Q)).2.2
    rw [b2Circuit_to_mcCircuit_mcSize] at hmc
    have hsz := C.linear_add_nonlinear_le_size
    exact ⟨hmc, by omega⟩
  · intro C hC
    have hmc := (secp256k1_splitInnerProd_mc_floor
      (fun P : ShortKeys => encodeCompressedSecpPoint P.val)
      (fun Q : ShortKeys => encodeCompressedSecpPoint Q.val)
      (boolCircuit_to_mcCircuit C)
      (fun P Q => by rw [boolCircuit_to_mcCircuit_eval]; exact hC P Q)).2.2
    rw [boolCircuit_to_mcCircuit_mcSize] at hmc
    exact ⟨hmc, hmc.trans (binaryGateCount_le_size C)⟩

/-- **Unbounded-Depth Free-`XOR` `MC` Floor on `secp256k1` Split-Key Point-Sum LSB (`127 ≤ C.mcSize`):**
Wired via `mcCircuit_to_commProtocol` directly into `CommunicationFloor.secp256k1_split_key_sum_lsb_comm_ge_256`! -/
theorem secp256k1_split_key_sum_lsb_mc_ge_127 {nA nB : ℕ}
    (encA : Secp256k1.Subgroup → Cube nA) (encB : Secp256k1.Subgroup → Cube nB)
    (C : MCCircuit (nA + nB) 1)
    (hC : ∀ P Q : Secp256k1.Subgroup,
      C.eval (Fin.append (encA P) (encB Q)) 0 = decide (secpDlog (P + Q) % 2 = 1)) :
    127 ≤ C.mcSize := by
  let prot := (mcCircuit_to_commProtocol C).comap encA encB
  have hprot : ∀ P Q, prot.eval P Q = decide (secpDlog (P + Q) % 2 = 1) := fun P Q => by
    rw [CommProtocol.eval_comap, mcCircuit_to_commProtocol_eval, hC P Q]
  have h256 := (secp256k1_split_key_sum_lsb_comm_ge_256 prot hprot).2
  have hdep : prot.depth = 2 * C.mcSize + 2 := by
    simp [prot, mcCircuit_to_commProtocol_depth]
  omega

/-- **Unbounded-Depth Free-`XOR` `MC` Floor on `secp256k1` Public-Key Equality (`127 ≤ C.mcSize`):**
Wired via `mcCircuit_to_commProtocol` directly into `CommunicationFloor.secp256k1_pubkey_eq_comm_ge_256`! -/
theorem secp256k1_pubkey_eq_mc_ge_127 {nA nB : ℕ}
    (encA : Secp256k1.Subgroup → Cube nA) (encB : Secp256k1.Subgroup → Cube nB)
    (C : MCCircuit (nA + nB) 1)
    (hC : ∀ P Q : Secp256k1.Subgroup,
      C.eval (Fin.append (encA P) (encB Q)) 0 = decide (P = Q)) :
    127 ≤ C.mcSize := by
  let prot := (mcCircuit_to_commProtocol C).comap encA encB
  have hprot : ∀ P Q, prot.eval P Q = decide (P = Q) := fun P Q => by
    rw [CommProtocol.eval_comap, mcCircuit_to_commProtocol_eval, hC P Q]
  have h256 := (secp256k1_pubkey_eq_comm_ge_256 prot hprot).2
  have hdep : prot.depth = 2 * C.mcSize + 2 := by
    simp [prot, mcCircuit_to_commProtocol_depth]
  omega

/-- **Unbounded-Depth Free-`XOR` `MC` Floor on Sherstov's Pattern-Lifted `secp256k1` Curve-Membership
Predicate (`35 ≤ C.mcSize`):**
Wired directly via `mcCircuit_to_commProtocol` into `PTFDeg8All256Push.secp256k1_pattern_width_65536_comm_ge_72`! -/
theorem secp256k1_patternValid_mc_ge_35 {nA nB : ℕ}
    (encA : Alice 256 65536 → Cube nA) (encB : Bob 256 65536 → Cube nB)
    (C : MCCircuit (nA + nB) 1)
    (hC : ∀ x y, C.eval (Fin.append (encA x) (encB y)) 0 = secp256k1PatternValid 65536 x y) :
    35 ≤ C.mcSize := by
  let prot : CommProtocol (Alice 256 65536) (Bob 256 65536) Bool :=
    (mcCircuit_to_commProtocol C).comap encA encB
  let RProt : RandomizedProtocol Unit (Alice 256 65536) (Bob 256 65536) :=
    { tree := fun _ => prot
      weight := fun _ => 1
      weight_nonneg := fun _ => zero_le_one
      weight_sum := by simp }
  have herr : RProt.ErrorLe (secp256k1PatternValid 65536) 0 := fun x y => by
    have hev : prot.eval x y = secp256k1PatternValid 65536 x y := by
      rw [CommProtocol.eval_comap, mcCircuit_to_commProtocol_eval, hC x y]
    simp [RProt, hev]
  have hdep : ∀ r : Unit, (RProt.tree r).depth ≤ 2 * C.mcSize + 2 := fun _ => by
    simp [RProt, prot, mcCircuit_to_commProtocol_depth]
  have h72 := secp256k1_pattern_width_65536_comm_ge_72 (by norm_num : (0 : ℝ) < 1 / 6) RProt hdep herr
  omega

/-- **`secp384k1` Unbounded-Depth Free-`XOR` `MC` Floor Across All Five Audited 384-Bit Candidates
(`secp384k1_splitInnerProd_mc_floor`):**
For EVERY `c384 ∈ allSecp384k1Candidates`, EVERY `nA, nB`, and EVERY encodings `encA, encB`,
EVERY unrestricted-depth `MCCircuit (nA + nB) 1` (with UNLIMITED free `XOR`) computing
`secp384k1SplitInnerProd c384` satisfies:
1. `96 ≤ C.mcSize` (via Forster sign-rank `2^191 < signRank ≤ 4^k`, beating `≥ 95`),
2. `191 ≤ C.mcSize` (via `ShadowDimensionFloor` sharp `2^382 ≤ nonnegRank ≤ 2 * 4^k`),
3. **`192 ≤ C.mcSize`** (via exact real rank `2^383 ≤ 4^k`)! -/
theorem secp384k1_splitInnerProd_mc_floor
    (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates)
    {nA nB : ℕ}
    (encA : ShortScalars c384.n 383 → Cube nA) (encB : ShortScalars c384.n 383 → Cube nB)
    (C : MCCircuit (nA + nB) 1)
    (hC : ∀ x y, C.eval (Fin.append (encA x) (encB y)) 0 = secp384k1SplitInnerProd c384 x y) :
    96 ≤ C.mcSize ∧ 191 ≤ C.mcSize ∧ 192 ≤ C.mcSize := by
  have h384 := secp384k1_lp_shadow_dimension_ge_2_pow_190 c384 hc
  have hsr_up := (signRank_le_four_pow_mc encA encB (secp384k1SplitInnerProd c384) C hC).2.1
  have h96 : 96 ≤ C.mcSize := mc_ge_of_pow_lt_four_pow (lt_of_lt_of_le h384.1 hsr_up)
  have hnn_up := (nonnegRank_le_two_mul_four_pow_mc encA encB (secp384k1SplitInnerProd c384) C hC).2.1
  have h191 : 191 ≤ C.mcSize := mc_ge_of_pow_le_two_mul_four_pow (h384.2.2.2.2.trans hnn_up)
  have hR := (signRank_le_four_pow_mc encA encB (secp384k1SplitInnerProd c384) C hC).1
  have h383 : 2 ^ 383 < c384.n := all_secp384k1_n_gt_2pow383 c384 hc
  let e := shortScalarEquiv h383
  have hsub : (secp384k1SplitInnerProdMatrix c384).submatrix e e = ipMatrix 383 := by
    ext x y
    simp only [secp384k1SplitInnerProdMatrix, ipMatrix, boolSignMatrix, Matrix.submatrix_apply,
      Matrix.of_apply, secp384k1SplitInnerProd]
    have hx : encodeNat 383 (e x).val.val = x := e.left_inv x
    have hy : encodeNat 383 (e y).val.val = y := e.left_inv y
    rw [hx, hy]
  have hR_ip : HasRealFact (4 ^ C.mcSize) (ipMatrix 383) := by
    rw [← hsub]
    exact hasRealFact_comap e e hR
  have hrk : 2 ^ 383 ≤ 4 ^ C.mcSize := by
    rw [← ipMatrix_realRank 383]
    exact hasRealFact_implies_rank_le hR_ip
  exact ⟨h96, h191, mc_ge_of_pow_le_four_pow hrk⟩

/-- Exact `+32`-AND (Forster sign-rank) and `+64`-AND (spectral/rank) jump from `secp256k1` to all
five `secp384k1` candidates! -/
theorem secp256k1_vs_secp384k1_mc_jump :
    (64 + 32 = 96 ∧ 127 + 64 = 191 ∧ 128 + 64 = 192) ∧
    (∀ (nA nB : ℕ) (encA : ShortKeys → Cube nA) (encB : ShortKeys → Cube nB)
      (C : MCCircuit (nA + nB) 1),
      (∀ P Q, C.eval (Fin.append (encA P) (encB Q)) 0 = secpSplitInnerProd P Q) →
      64 ≤ C.mcSize ∧ 127 ≤ C.mcSize ∧ 128 ≤ C.mcSize) ∧
    (∀ c384 ∈ allSecp384k1Candidates,
      ∀ (nA nB : ℕ) (encA : ShortScalars c384.n 383 → Cube nA)
        (encB : ShortScalars c384.n 383 → Cube nB) (C : MCCircuit (nA + nB) 1),
      (∀ x y, C.eval (Fin.append (encA x) (encB y)) 0 = secp384k1SplitInnerProd c384 x y) →
      96 ≤ C.mcSize ∧ 191 ≤ C.mcSize ∧ 192 ≤ C.mcSize) :=
  ⟨by decide,
   fun _ _ encA encB C hC => secp256k1_splitInnerProd_mc_floor encA encB C hC,
   fun c384 hc _ _ encA encB C hC => secp384k1_splitInnerProd_mc_floor c384 hc encA encB C hC⟩

/-! ## Section 3: Valiant Layer-Slicing & Multiplicative "Peel-the-Bottom × Crush-the-Top" Compounding -/

/-! ### 3A. `SlicedCircuit`, Exact `B_2` Level-Slicing, Thin-Layer Pigeonhole, & Valiant Dyadic Depth-Halving -/

/-- A Valiant layer-sliced computation on `n` Boolean inputs across a cut of `c` intermediate wires:
a bottom slab computing `c` cut-wire functions `cutWires : Fin c → (Fin n → Bool) → Bool`, and a top
combiner `top : (Fin c → Bool) → (Fin n → Bool) → Bool` (which may also inspect primary inputs via
skip edges). -/
structure SlicedCircuit (n c : ℕ) : Type where
  cutWires : Fin c → (Fin n → Bool) → Bool
  top : (Fin c → Bool) → (Fin n → Bool) → Bool

/-- Pure (no skip-edge) layer-sliced circuit `x ↦ G (h_0 x, ..., h_{c-1} x)`. -/
def SlicedCircuit.pure {n c : ℕ} (cutWires : Fin c → (Fin n → Bool) → Bool)
    (G : (Fin c → Bool) → Bool) : SlicedCircuit n c :=
  ⟨cutWires, fun z _ => G z⟩

/-- Evaluate a `SlicedCircuit n c` on input `x : Fin n → Bool`. -/
def SlicedCircuit.eval {n c : ℕ} (S : SlicedCircuit n c) (x : Fin n → Bool) : Bool :=
  S.top (fun i => S.cutWires i x) x

/-- The set of gates in `P : B2Program n g` lying at exact depth `ℓ`. -/
def b2ProgramLayerGates {n g : ℕ} (P : B2Program n g) (ℓ : ℕ) : Finset (Fin g) :=
  Finset.univ.filter fun u : Fin g => P.depths u = ℓ

theorem b2Program_sum_layerGates_card {n g d : ℕ} (P : B2Program n g)
    (hd : ∀ u : Fin g, P.depths u ≤ d) :
    ∑ ℓ ∈ Finset.Icc 1 d, (b2ProgramLayerGates P ℓ).card = g := by
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 d : Set ℕ) (b2ProgramLayerGates P) := by
    intro ℓ₁ _ ℓ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [b2ProgramLayerGates, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  rw [← Finset.card_biUnion hdisj]
  have hunion : (Finset.Icc 1 d).biUnion (b2ProgramLayerGates P) = Finset.univ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_Icc, b2ProgramLayerGates, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    exact ⟨P.depths u, ⟨P.depths_pos u, hd u⟩, rfl⟩
  rw [hunion, Finset.card_univ, Fintype.card_fin]

/-- **Pigeonhole Thin-Layer Existence (`b2Program_exists_thin_layer`):**
Every `B2Program n g` of maximum gate depth `≤ d` (`1 ≤ d`) has a depth layer `ℓ ∈ [1, d]`
containing at most `g / d` gates (`d * |layer_ℓ| ≤ g`). -/
theorem b2Program_exists_thin_layer {n g d : ℕ} (hd1 : 1 ≤ d) (P : B2Program n g)
    (hd : ∀ u : Fin g, P.depths u ≤ d) :
    ∃ ℓ ∈ Finset.Icc 1 d, d * (b2ProgramLayerGates P ℓ).card ≤ g := by
  by_contra hnone
  push Not at hnone
  have hlt : ∑ _ℓ ∈ Finset.Icc 1 d, g < ∑ ℓ ∈ Finset.Icc 1 d, d * (b2ProgramLayerGates P ℓ).card := by
    refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hd1⟩⟩ hnone
  have hlhs : ∑ _ℓ ∈ Finset.Icc 1 d, g = d * g := by
    rw [Finset.sum_const, Nat.card_Icc, show d + 1 - 1 = d by omega, smul_eq_mul]
  have hrhs : ∑ ℓ ∈ Finset.Icc 1 d, d * (b2ProgramLayerGates P ℓ).card = d * g := by
    rw [← Finset.mul_sum, b2Program_sum_layerGates_card P hd]
  omega

/-- Any `B2Circuit n 1` must have at least one primary input (`0 < n`), because `B2Wire 0 g` is
uninhabited by induction on `g`. -/
private theorem b2Wire_zero_isEmpty : ∀ (g : ℕ), B2Program 0 g → B2Wire 0 g → False
  | 0, .empty, .input i => Fin.elim0 i
  | 0, .empty, .gate u => Fin.elim0 u
  | _ + 1, .gate prev line, _ => b2Wire_zero_isEmpty _ prev line.left

theorem b2Circuit_inputs_pos {n : ℕ} (C : B2Circuit n 1) : 0 < n := by
  cases n with
  | zero => exact False.elim (b2Wire_zero_isEmpty C.size C.program (C.outputs 0))
  | succ n' => exact Nat.succ_pos n'

/-- Gates of `C : B2Circuit n 1` at depth `≤ ℓ` that cross the level-`ℓ` boundary (either feeding a
gate of depth `> ℓ` or directly serving as the output wire when output depth is `≤ ℓ`). -/
noncomputable def b2CircuitCrossingGates {n : ℕ} (C : B2Circuit n 1) (ℓ : ℕ) : Finset (Fin C.size) :=
  open Classical in
  Finset.univ.filter fun u : Fin C.size =>
    C.program.depths u ≤ ℓ ∧
      ((∃ v : Fin C.size, ℓ < C.program.depths v ∧
        ((C.program.lines v).left = .gate u ∨ (C.program.lines v).right = .gate u)) ∨
       C.outputs 0 = .gate u)

/-- Accumulator constructing the top `B2Program` above level `ℓ`, treating every cut wire via
`cutIdx : Fin g → Option (Fin c)` as a primary input among the first `c` inputs of `c + n`. -/
structure TopSliceAcc (n c g ℓ : ℕ) (P : B2Program n g) : Type where
  size : ℕ
  size_le : size ≤ g
  prog : B2Program (c + n) size
  env : B2Wire n g → B2Wire (c + n) size

/-- Build the top slab of `P : B2Program n g` above level `ℓ`, skipping all gates of depth `≤ ℓ`
and replacing any gate `u` with `cutLookup u = some i` by cut-input wire `i : Fin c`. -/
def buildTopSlice {n c : ℕ} (hn : 0 < n) (ℓ : ℕ) :
    ∀ {g : ℕ} (P : B2Program n g), (Fin g → Option (Fin c)) →
      TopSliceAcc n c g ℓ P
  | 0, .empty, _ =>
      { size := 0
        size_le := le_rfl
        prog := .empty
        env := fun w => match w with
          | .input j => .input (Fin.natAdd c j)
          | .gate u => Fin.elim0 u }
  | g + 1, .gate prev line, cutLookup =>
      let prevAcc := buildTopSlice hn ℓ prev (fun u => cutLookup u.castSucc)
      let dLast := max (prev.wireDepths line.left) (prev.wireDepths line.right) + 1
      if ℓ < dLast then
        let newLine : B2Gate (c + n) prevAcc.size :=
          ⟨line.op, prevAcc.env line.left, prevAcc.env line.right⟩
        { size := prevAcc.size + 1
          size_le := Nat.add_le_add_right prevAcc.size_le 1
          prog := prevAcc.prog.gate newLine
          env := b2WireLastCases (.gate (Fin.last prevAcc.size)) (fun w => (prevAcc.env w).castSucc) }
      else
        let lastWire : B2Wire (c + n) prevAcc.size :=
          match cutLookup (Fin.last g) with
          | some i => .input (Fin.castAdd n i)
          | none => .input (Fin.natAdd c ⟨0, hn⟩)
        { size := prevAcc.size
          size_le := prevAcc.size_le.trans (Nat.le_succ g)
          prog := prevAcc.prog
          env := b2WireLastCases lastWire prevAcc.env }

/-- Wire-validity predicate for level-`ℓ` slicing: wire `w` is an input, a gate strictly above `ℓ`,
or a gate assigned to a cut wire by `cutLookup`. -/
private def IsValidSliceWire {n c g : ℕ} (P : B2Program n g) (ℓ : ℕ)
    (cutLookup : Fin g → Option (Fin c)) : B2Wire n g → Prop
  | .input _ => True
  | .gate u => ℓ < P.depths u ∨ (cutLookup u).isSome

private theorem buildTopSlice_sound_and_depth {n c : ℕ} (hn : 0 < n) (ℓ : ℕ) :
    ∀ {g : ℕ} (P : B2Program n g) (cutLookup : Fin g → Option (Fin c)),
      (∀ u : Fin g, ℓ < P.depths u →
        IsValidSliceWire P ℓ cutLookup (P.lines u).left ∧
        IsValidSliceWire P ℓ cutLookup (P.lines u).right) →
      ∀ (z : Fin c → Bool) (x : Fin n → Bool),
      (∀ (u : Fin g) (i : Fin c), cutLookup u = some i → z i = P.eval x u) →
      ∀ (w : B2Wire n g),
      IsValidSliceWire P ℓ cutLookup w →
      (buildTopSlice hn ℓ P cutLookup).prog.trace (Fin.append z x)
        ((buildTopSlice hn ℓ P cutLookup).env w) = P.trace x w ∧
      (buildTopSlice hn ℓ P cutLookup).prog.wireDepths
        ((buildTopSlice hn ℓ P cutLookup).env w) ≤ P.wireDepths w - ℓ
  | 0, .empty, _, _, z, x, _, w, _ => by
      cases w with
      | input j =>
          simp [buildTopSlice, B2Program.trace, B2Program.wireDepths]
      | gate u => exact Fin.elim0 u
  | g + 1, .gate prev line, cutLookup, hclosed, z, x, hz, w, hw => by
      have hclosedPrev : ∀ u : Fin g, ℓ < prev.depths u →
          IsValidSliceWire prev ℓ (fun v => cutLookup v.castSucc) (prev.lines u).left ∧
          IsValidSliceWire prev ℓ (fun v => cutLookup v.castSucc) (prev.lines u).right := by
        intro u hu
        have h := hclosed u.castSucc (by simpa using hu)
        simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at h
        constructor
        · cases hL : (prev.lines u).left with
          | input j => trivial
          | gate v =>
              rw [hL] at h
              simpa [IsValidSliceWire, B2Wire.castSucc] using h.1
        · cases hR : (prev.lines u).right with
          | input j => trivial
          | gate v =>
              rw [hR] at h
              simpa [IsValidSliceWire, B2Wire.castSucc] using h.2
      have hzPrev : ∀ (u : Fin g) (i : Fin c), cutLookup u.castSucc = some i → z i = prev.eval x u :=
        fun u i hi => by simpa using hz u.castSucc i hi
      have ih := buildTopSlice_sound_and_depth hn ℓ prev (fun u => cutLookup u.castSucc)
        hclosedPrev z x hzPrev
      let dLast := max (prev.wireDepths line.left) (prev.wireDepths line.right) + 1
      have hdLast_eq : (prev.gate line).depths (Fin.last g) = dLast := by simp [dLast]
      by_cases hgt : ℓ < dLast
      · have hacc : buildTopSlice hn ℓ (prev.gate line) cutLookup =
            let prevAcc := buildTopSlice hn ℓ prev (fun u => cutLookup u.castSucc)
            let newLine : B2Gate (c + n) prevAcc.size :=
              ⟨line.op, prevAcc.env line.left, prevAcc.env line.right⟩
            { size := prevAcc.size + 1
              size_le := Nat.add_le_add_right prevAcc.size_le 1
              prog := prevAcc.prog.gate newLine
              env := b2WireLastCases (.gate (Fin.last prevAcc.size)) (fun w => (prevAcc.env w).castSucc) } := by
          rw [buildTopSlice]
          change (if ℓ < dLast then _ else _) = _
          simp only [hgt, ↓reduceIte]
        rw [hacc]
        dsimp only
        have hlastValid := hclosed (Fin.last g) (by rwa [hdLast_eq])
        simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hlastValid
        have hLvalid : IsValidSliceWire prev ℓ (fun v => cutLookup v.castSucc) line.left := by
          cases hL : line.left with
          | input j => trivial
          | gate v =>
              rw [hL] at hlastValid
              simpa [IsValidSliceWire, B2Wire.castSucc] using hlastValid.1
        have hRvalid : IsValidSliceWire prev ℓ (fun v => cutLookup v.castSucc) line.right := by
          cases hR : line.right with
          | input j => trivial
          | gate v =>
              rw [hR] at hlastValid
              simpa [IsValidSliceWire, B2Wire.castSucc] using hlastValid.2
        have ihL := ih line.left hLvalid
        have ihR := ih line.right hRvalid
        cases w with
        | input j =>
            have ihJ := ih (.input j) trivial
            simp only [b2WireLastCases, B2Program.trace_gate_castSucc, B2Program.wireDepths_gate_castSucc]
            exact ⟨ihJ.1, ihJ.2⟩
        | gate u =>
            cases u using Fin.lastCases with
            | last =>
                constructor
                · simp only [b2WireLastCases, Fin.lastCases_last, B2Program.trace_gate,
                    B2Program.eval_gate_last, ihL.1, ihR.1]
                · simp only [b2WireLastCases, Fin.lastCases_last]
                  rw [B2Program.wireDepths, B2Program.wireDepths,
                    B2Program.depths_gate_last, B2Program.depths_gate_last]
                  dsimp only
                  have h1 := ihL.2
                  have h2 := ihR.2
                  omega
            | cast u' =>
                have huValid : IsValidSliceWire prev ℓ (fun v => cutLookup v.castSucc) (.gate u') := by
                  simpa [IsValidSliceWire] using hw
                have ihU := ih (.gate u') huValid
                constructor
                · simp only [b2WireLastCases, Fin.lastCases_castSucc, B2Program.trace_gate_castSucc,
                    B2Program.trace_gate, B2Program.eval_gate_castSucc]
                  exact ihU.1
                · simp only [b2WireLastCases, Fin.lastCases_castSucc]
                  rw [B2Program.wireDepths_gate_castSucc, B2Program.wireDepths, B2Program.depths_gate_castSucc]
                  exact ihU.2
      · have hacc : buildTopSlice hn ℓ (prev.gate line) cutLookup =
            let prevAcc := buildTopSlice hn ℓ prev (fun u => cutLookup u.castSucc)
            let lastWire : B2Wire (c + n) prevAcc.size :=
              match cutLookup (Fin.last g) with
              | some i => .input (Fin.castAdd n i)
              | none => .input (Fin.natAdd c ⟨0, hn⟩)
            { size := prevAcc.size
              size_le := prevAcc.size_le.trans (Nat.le_succ g)
              prog := prevAcc.prog
              env := b2WireLastCases lastWire prevAcc.env } := by
          rw [buildTopSlice]
          change (if ℓ < dLast then _ else _) = _
          simp only [hgt, ↓reduceIte]
        rw [hacc]
        dsimp only
        cases w with
        | input j =>
            exact ih (.input j) trivial
        | gate u =>
            cases u using Fin.lastCases with
            | last =>
                have hsome : (cutLookup (Fin.last g)).isSome = true := by
                  rcases hw with hlt | hs
                  · exact absurd (by rwa [hdLast_eq] at hlt) hgt
                  · exact hs
                cases hlk : cutLookup (Fin.last g) with
                | none => simp [hlk] at hsome
                | some i =>
                    simp only [b2WireLastCases, Fin.lastCases_last, B2Program.trace_input,
                      Fin.append_left, B2Program.wireDepths, B2Program.trace_gate]
                    exact ⟨hz (Fin.last g) i hlk, Nat.zero_le _⟩
            | cast u' =>
                have huValid : IsValidSliceWire prev ℓ (fun v => cutLookup v.castSucc) (.gate u') := by
                  simpa [IsValidSliceWire] using hw
                have ihU := ih (.gate u') huValid
                simp only [b2WireLastCases, Fin.lastCases_castSucc, B2Program.trace_gate,
                  B2Program.eval_gate_castSucc, B2Program.wireDepths, B2Program.depths_gate_castSucc]
                exact ihU

/-- **Exact Constructive `B_2` Level-Slicing Theorem (`b2Circuit_slice_at_level`):**
EVERY full-basis `B2Circuit n 1` and EVERY cut level `ℓ : ℕ` has an exact `SlicedCircuit n c`
with cut width `c = (b2CircuitCrossingGates C ℓ).card` computing `fun x => C.eval x 0` such that:
1. Every bottom cut wire `i : Fin c` is computed by a `B2Circuit n 1` of depth `≤ ℓ` (and size `≤ C.size`),
2. The top combiner `top z x` is computed by a `B2Circuit (c + n) 1` of depth `≤ C.depth - ℓ`
   (and size `≤ C.size`)! -/
theorem b2Circuit_slice_at_level {n : ℕ} (C : B2Circuit n 1) (ℓ : ℕ) :
    let c := (b2CircuitCrossingGates C ℓ).card
    ∃ (S : SlicedCircuit n c)
      (botC : Fin c → B2Circuit n 1)
      (topC : B2Circuit (c + n) 1),
      (∀ x, S.eval x = C.eval x 0) ∧
      (∀ i, (botC i).depth ≤ ℓ ∧ (botC i).size ≤ C.size ∧ ∀ x, (botC i).eval x 0 = S.cutWires i x) ∧
      topC.depth ≤ C.depth - ℓ ∧ topC.size ≤ C.size ∧
      (∀ z x, topC.eval (Fin.append z x) 0 = S.top z x) := by
  classical
  let cutSet := b2CircuitCrossingGates C ℓ
  let c := cutSet.card
  let e : Fin c ≃ cutSet := (Fintype.equivFinOfCardEq (Fintype.card_coe cutSet)).symm
  let cutLookup : Fin C.size → Option (Fin c) := fun u =>
    if hu : u ∈ cutSet then some (e.symm ⟨u, hu⟩) else none
  let hn : 0 < n := b2Circuit_inputs_pos C
  let acc := buildTopSlice hn ℓ C.program cutLookup
  let topC : B2Circuit (c + n) 1 := ⟨acc.size, acc.prog, fun _ => acc.env (C.outputs 0)⟩
  let botC : Fin c → B2Circuit n 1 := fun i => ⟨C.size, C.program, fun _ => .gate (e i).1⟩
  let S : SlicedCircuit n c :=
    { cutWires := fun i x => C.program.eval x (e i).1
      top := fun z x => topC.eval (Fin.append z x) 0 }
  have hclosed : ∀ u : Fin C.size, ℓ < C.program.depths u →
      IsValidSliceWire C.program ℓ cutLookup (C.program.lines u).left ∧
      IsValidSliceWire C.program ℓ cutLookup (C.program.lines u).right := by
    intro u hu
    constructor
    · cases hL : (C.program.lines u).left with
      | input _ => trivial
      | gate v =>
          by_cases hlv : ℓ < C.program.depths v
          · exact Or.inl hlv
          · right
            have hvMem : v ∈ cutSet := by
              simp only [cutSet, b2CircuitCrossingGates, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by omega, Or.inl ⟨u, hu, Or.inl hL⟩⟩
            simp [cutLookup, hvMem]
    · cases hR : (C.program.lines u).right with
      | input _ => trivial
      | gate v =>
          by_cases hrv : ℓ < C.program.depths v
          · exact Or.inl hrv
          · right
            have hvMem : v ∈ cutSet := by
              simp only [cutSet, b2CircuitCrossingGates, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by omega, Or.inl ⟨u, hu, Or.inr hR⟩⟩
            simp [cutLookup, hvMem]
  have houtValid : IsValidSliceWire C.program ℓ cutLookup (C.outputs 0) := by
    cases hout : C.outputs 0 with
    | input _ => trivial
    | gate u =>
        by_cases hlu : ℓ < C.program.depths u
        · exact Or.inl hlu
        · right
          have huMem : u ∈ cutSet := by
            simp only [cutSet, b2CircuitCrossingGates, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by omega, Or.inr hout⟩
          simp [cutLookup, huMem]
  have htop_eval : ∀ x, S.eval x = C.eval x 0 := by
    intro x
    have hz : ∀ (u : Fin C.size) (i : Fin c), cutLookup u = some i → S.cutWires i x = C.program.eval x u := by
      intro u i hi
      by_cases hu : u ∈ cutSet
      · simp only [cutLookup, hu, ↓reduceDIte, Option.some.injEq] at hi
        subst hi
        change C.program.eval x (e (e.symm ⟨u, hu⟩)).1 = C.program.eval x u
        rw [Equiv.apply_symm_apply]
      · simp [cutLookup, hu] at hi
    exact (buildTopSlice_sound_and_depth hn ℓ C.program cutLookup hclosed
      (fun i => S.cutWires i x) x hz (C.outputs 0) houtValid).1
  refine ⟨S, botC, topC, htop_eval, ?_, ?_, acc.size_le, fun _ _ => rfl⟩
  · intro i
    refine ⟨?_, le_rfl, fun _ => rfl⟩
    have hmem : (e i).1 ∈ cutSet := (e i).2
    have hle : C.program.depths (e i).1 ≤ ℓ :=
      (Finset.mem_filter.mp hmem).2.1
    change (Finset.univ : Finset (Fin 1)).sup (fun _ => C.program.depths (e i).1) ≤ ℓ
    simpa using hle
  · have hz0 : ∀ (u : Fin C.size) (i : Fin c), cutLookup u = some i →
        S.cutWires i (fun _ => false) = C.program.eval (fun _ => false) u := by
      intro u i hi
      by_cases hu : u ∈ cutSet
      · simp only [cutLookup, hu, ↓reduceDIte, Option.some.injEq] at hi
        subst hi
        change C.program.eval _ (e (e.symm ⟨u, hu⟩)).1 = C.program.eval _ u
        rw [Equiv.apply_symm_apply]
      · simp [cutLookup, hu] at hi
    have hwd := (buildTopSlice_sound_and_depth hn ℓ C.program cutLookup hclosed
      (fun i => S.cutWires i (fun _ => false)) (fun _ => false) hz0 (C.outputs 0) houtValid).2
    have hCdep : C.program.wireDepths (C.outputs 0) ≤ C.depth := C.outputDepths_le_depth 0
    have htopD : topC.depth = acc.prog.wireDepths (acc.env (C.outputs 0)) := by
      unfold B2Circuit.depth B2Circuit.outputDepths topC
      simp
    rw [htopD]
    exact hwd.trans (Nat.sub_le_sub_right hCdep ℓ)

/-! #### Valiant's 1977 Dyadic Edge-Cut Depth-Halving Theorem (`valiant_dyadic_edge_cut_halves_depth`) -/

/-- Delete bit `b` from the binary representation of `d`: maps `[0, 2^t)` into `[0, 2^(t-1))`. -/
def deleteBit (b d : ℕ) : ℕ :=
  (d / 2 ^ (b + 1)) * 2 ^ b + d % 2 ^ b

/-- Dyadic cut predicate: bit `b` is the highest bit position where `d₁ < d₂` differ. -/
def isDyadicCutBit (b d₁ d₂ : ℕ) : Prop :=
  d₁ / 2 ^ (b + 1) = d₂ / 2 ^ (b + 1) ∧ d₁ / 2 ^ b < d₂ / 2 ^ b

instance (b d₁ d₂ : ℕ) : Decidable (isDyadicCutBit b d₁ d₂) := by
  unfold isDyadicCutBit; infer_instance

private theorem exists_dyadicCutBit :
    ∀ (t d₁ d₂ : ℕ), d₁ < d₂ → d₂ < 2 ^ t → ∃ b : Fin t, isDyadicCutBit b.val d₁ d₂
  | 0, d₁, d₂, hlt, h2 => by simp at h2; omega
  | t + 1, d₁, d₂, hlt, h2 => by
      have hdiv_le : d₁ / 2 ^ t ≤ d₂ / 2 ^ t := Nat.div_le_div_right hlt.le
      have hdiv2 : d₂ / 2 ^ (t + 1) = 0 := Nat.div_eq_of_lt h2
      have hdiv1 : d₁ / 2 ^ (t + 1) = 0 := Nat.div_eq_of_lt (hlt.trans h2)
      by_cases htop : d₁ / 2 ^ t < d₂ / 2 ^ t
      · exact ⟨Fin.last t, hdiv1.trans hdiv2.symm, htop⟩
      · have htop_eq : d₁ / 2 ^ t = d₂ / 2 ^ t := by omega
        have hmod_lt : d₁ % 2 ^ t < d₂ % 2 ^ t := by
          have h1 := Nat.div_add_mod d₁ (2 ^ t)
          have h2' := Nat.div_add_mod d₂ (2 ^ t)
          rw [htop_eq] at h1
          omega
        obtain ⟨b, hb1, hb2⟩ := exists_dyadicCutBit t (d₁ % 2 ^ t) (d₂ % 2 ^ t) hmod_lt
          (Nat.mod_lt d₂ (by positivity))
        refine ⟨b.castSucc, ?_, ?_⟩
        · have hb_le : b.val + 1 ≤ t := b.isLt
          have hpow : 2 ^ t = 2 ^ (b.val + 1) * 2 ^ (t - (b.val + 1)) := by
            rw [← pow_add, Nat.add_sub_of_le hb_le]
          have hsplit : ∀ x : ℕ, x / 2 ^ (b.val + 1) =
              (x / 2 ^ t) * 2 ^ (t - (b.val + 1)) + (x % 2 ^ t) / 2 ^ (b.val + 1) := fun x => by
            have hx := Nat.div_add_mod x (2 ^ t)
            have h1 : x = (2 ^ (b.val + 1)) * ((x / 2 ^ t) * 2 ^ (t - (b.val + 1))) + (x % 2 ^ t) := by
              calc x = 2 ^ t * (x / 2 ^ t) + x % 2 ^ t := hx.symm
                _ = 2 ^ (b.val + 1) * 2 ^ (t - (b.val + 1)) * (x / 2 ^ t) + x % 2 ^ t := by rw [hpow]
                _ = 2 ^ (b.val + 1) * ((x / 2 ^ t) * 2 ^ (t - (b.val + 1))) + x % 2 ^ t := by ring
            conv_lhs => rw [h1]
            rw [Nat.mul_add_div (by positivity : 0 < 2 ^ (b.val + 1))]
          change d₁ / 2 ^ (b.val + 1) = d₂ / 2 ^ (b.val + 1)
          rw [hsplit d₁, hsplit d₂, htop_eq, hb1]
        · have hb_le : b.val ≤ t := le_of_lt b.isLt
          have hpow : 2 ^ t = 2 ^ b.val * 2 ^ (t - b.val) := by
            rw [← pow_add, Nat.add_sub_of_le hb_le]
          have hsplit : ∀ x : ℕ, x / 2 ^ b.val =
              (x / 2 ^ t) * 2 ^ (t - b.val) + (x % 2 ^ t) / 2 ^ b.val := fun x => by
            have hx := Nat.div_add_mod x (2 ^ t)
            have h1 : x = 2 ^ b.val * ((x / 2 ^ t) * 2 ^ (t - b.val)) + (x % 2 ^ t) := by
              calc x = 2 ^ t * (x / 2 ^ t) + x % 2 ^ t := hx.symm
                _ = 2 ^ b.val * 2 ^ (t - b.val) * (x / 2 ^ t) + x % 2 ^ t := by rw [hpow]
                _ = 2 ^ b.val * ((x / 2 ^ t) * 2 ^ (t - b.val)) + x % 2 ^ t := by ring
            conv_lhs => rw [h1]
            rw [Nat.mul_add_div (by positivity : 0 < 2 ^ b.val)]
          change d₁ / 2 ^ b.val < d₂ / 2 ^ b.val
          rw [hsplit d₁, hsplit d₂, htop_eq]
          omega

private theorem dyadicCutBit_unique {b₁ b₂ d₁ d₂ : ℕ}
    (h1 : isDyadicCutBit b₁ d₁ d₂) (h2 : isDyadicCutBit b₂ d₁ d₂) : b₁ = b₂ := by
  by_contra hne
  wlog hlt : b₁ < b₂ generalizing b₁ b₂
  · exact this h2 h1 (Ne.symm hne) (by omega)
  have hle : b₁ + 1 ≤ b₂ := hlt
  have hpow : 2 ^ b₂ = 2 ^ (b₁ + 1) * 2 ^ (b₂ - (b₁ + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have heq : d₁ / 2 ^ b₂ = d₂ / 2 ^ b₂ := by
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1.1]
  exact Nat.lt_irrefl _ (heq ▸ h2.2)

theorem deleteBit_lt_half {t b d : ℕ} (hb : b < t) (hd : d < 2 ^ t) :
    deleteBit b d < 2 ^ (t - 1) := by
  unfold deleteBit
  have hpow : 2 ^ t = 2 ^ (b + 1) * 2 ^ (t - 1 - b) := by
    rw [← pow_add, show b + 1 + (t - 1 - b) = t by omega]
  have hdiv : d / 2 ^ (b + 1) < 2 ^ (t - 1 - b) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rwa [mul_comm, ← hpow]
  have hmod : d % 2 ^ b < 2 ^ b := Nat.mod_lt d (by positivity)
  have hmul : (d / 2 ^ (b + 1) + 1) * 2 ^ b ≤ 2 ^ (t - 1 - b) * 2 ^ b :=
    Nat.mul_le_mul_right (2 ^ b) hdiv
  have hpow2 : 2 ^ (t - 1 - b) * 2 ^ b = 2 ^ (t - 1) := by
    rw [← pow_add, show t - 1 - b + b = t - 1 by omega]
  rw [hpow2] at hmul
  have hstep : (d / 2 ^ (b + 1)) * 2 ^ b + d % 2 ^ b < (d / 2 ^ (b + 1) + 1) * 2 ^ b := by
    rw [add_mul, one_mul]; omega
  exact lt_of_lt_of_le hstep hmul

theorem deleteBit_strictMono_of_not_cut {b d₁ d₂ : ℕ} (hlt : d₁ < d₂)
    (hnc : ¬ isDyadicCutBit b d₁ d₂) :
    deleteBit b d₁ < deleteBit b d₂ := by
  unfold deleteBit
  have hdiv1_le : d₁ / 2 ^ (b + 1) ≤ d₂ / 2 ^ (b + 1) := Nat.div_le_div_right hlt.le
  by_cases hdiv1_lt : d₁ / 2 ^ (b + 1) < d₂ / 2 ^ (b + 1)
  · have hmod : d₁ % 2 ^ b < 2 ^ b := Nat.mod_lt d₁ (by positivity)
    have hmul : (d₁ / 2 ^ (b + 1) + 1) * 2 ^ b ≤ (d₂ / 2 ^ (b + 1)) * 2 ^ b :=
      Nat.mul_le_mul_right (2 ^ b) hdiv1_lt
    have hstep : (d₁ / 2 ^ (b + 1)) * 2 ^ b + d₁ % 2 ^ b < (d₁ / 2 ^ (b + 1) + 1) * 2 ^ b := by
      rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le hstep (hmul.trans (Nat.le_add_right _ _))
  · have hdiv1_eq : d₁ / 2 ^ (b + 1) = d₂ / 2 ^ (b + 1) := by omega
    have hdiv0_le : d₁ / 2 ^ b ≤ d₂ / 2 ^ b := Nat.div_le_div_right hlt.le
    have hdiv0_not_lt : ¬ d₁ / 2 ^ b < d₂ / 2 ^ b := fun h => hnc ⟨hdiv1_eq, h⟩
    have hdiv0_eq : d₁ / 2 ^ b = d₂ / 2 ^ b := by omega
    have hmod_lt : d₁ % 2 ^ b < d₂ % 2 ^ b := by
      have h1 := Nat.div_add_mod d₁ (2 ^ b)
      have h2 := Nat.div_add_mod d₂ (2 ^ b)
      rw [hdiv0_eq] at h1
      omega
    rw [hdiv1_eq]; omega

/-- Input-port wire of a gate `(u, isRight) : Fin g × Bool` in `P : B2Program n g`. -/
def b2PortWire {n g : ℕ} (P : B2Program n g) (p : Fin g × Bool) : B2Wire n g :=
  if p.2 then (P.lines p.1).right else (P.lines p.1).left

/-- Source depth of port `p` in `P : B2Program n g` (strictly less than `P.depths p.1`). -/
def b2PortSrcDepth {n g : ℕ} (P : B2Program n g) (p : Fin g × Bool) : ℕ :=
  P.wireDepths (b2PortWire P p)

theorem b2PortSrcDepth_lt_dst {n g : ℕ} (P : B2Program n g) (p : Fin g × Bool) :
    b2PortSrcDepth P p < P.depths p.1 := by
  unfold b2PortSrcDepth b2PortWire
  rw [P.depths_eq_lines p.1]
  cases p.2 <;> simp

/-- **Valiant's 1977 Dyadic Edge-Cut Depth-Halving Theorem (`valiant_dyadic_edge_cut_halves_depth`):**
In ANY fan-in-2 `B2Program n g` whose gate depths are all `< 2 ^ t` (`1 ≤ t`), there exists a
cut-edge set `E_cut ⊆ Fin g × Bool` of cardinality **`t * E_cut.card ≤ 2 * g`** (`|E_cut| ≤ 2g / t`)
and a compressed depth labeling `φ : ℕ → ℕ` such that:
1. Every depth `d < 2 ^ t` compresses strictly into `[0, 2 ^ (t - 1))` (half the depth!), and
2. Every surviving edge `p ∉ E_cut` satisfies `φ (srcDepth p) < φ (dstDepth p)` (forcing EVERY
   surviving directed path in `P \ E_cut` to have length `< 2 ^ (t - 1)`)! -/
theorem valiant_dyadic_edge_cut_halves_depth {n g t : ℕ} (ht : 1 ≤ t) (P : B2Program n g)
    (hdepth : ∀ u : Fin g, P.depths u < 2 ^ t) :
    ∃ (E_cut : Finset (Fin g × Bool)) (φ : ℕ → ℕ),
      t * E_cut.card ≤ 2 * g ∧
      (∀ d < 2 ^ t, φ d < 2 ^ (t - 1)) ∧
      (∀ p : Fin g × Bool, p ∉ E_cut → φ (b2PortSrcDepth P p) < φ (P.depths p.1)) := by
  let bucket : Fin t → Finset (Fin g × Bool) := fun b =>
    Finset.univ.filter fun p => isDyadicCutBit b.val (b2PortSrcDepth P p) (P.depths p.1)
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin t)) : Set (Fin t)) bucket := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (Fin.ext (dyadicCutBit_unique h1 h2))
  have hsum : ∑ b : Fin t, (bucket b).card = 2 * g := by
    rw [← Finset.card_biUnion hdisj]
    have hunion : (Finset.univ : Finset (Fin t)).biUnion bucket = Finset.univ := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucket, Finset.mem_filter, iff_true]
      exact exists_dyadicCutBit t (b2PortSrcDepth P p) (P.depths p.1)
        (b2PortSrcDepth_lt_dst P p) (hdepth p.1)
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hex : ∃ b : Fin t, t * (bucket b).card ≤ 2 * g := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ _b : Fin t, (2 * g) < ∑ b : Fin t, t * (bucket b).card := by
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, ht⟩, Finset.mem_univ _⟩ (fun b _ => hnone b)
    have hlhs : ∑ _b : Fin t, (2 * g) = t * (2 * g) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hrhs : ∑ b : Fin t, t * (bucket b).card = t * (2 * g) := by
      rw [← Finset.mul_sum, hsum]
    omega
  obtain ⟨b, hb⟩ := hex
  refine ⟨bucket b, deleteBit b.val, hb, fun d hd => deleteBit_lt_half b.isLt hd, fun p hp => ?_⟩
  have hnc : ¬ isDyadicCutBit b.val (b2PortSrcDepth P p) (P.depths p.1) := by
    intro hc; exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hc⟩)
  exact deleteBit_strictMono_of_not_cut (b2PortSrcDepth_lt_dst P p) hnc

/-! ### 3B. Multiplicative Shadow-Rank & Sign-Rank Compounding ("Peel-the-Bottom × Crush-the-Top") -/

/-- Sum of `m` matrices each having `HasNonnegFact r` has `HasNonnegFact (m * r)`. -/
theorem hasNonnegFact_sum_fin {X Y : Type*} {r : ℕ} :
    ∀ {m : ℕ} (Ms : Fin m → Matrix X Y ℝ),
      (∀ i : Fin m, HasNonnegFact r (Ms i)) →
      HasNonnegFact (m * r) (∑ i : Fin m, Ms i)
  | 0, _, _ => by
      rw [Nat.zero_mul]
      refine ⟨Matrix.of fun _ k => Fin.elim0 k, Matrix.of fun k _ => Fin.elim0 k,
        fun _ k => Fin.elim0 k, fun k _ => Fin.elim0 k, ?_⟩
      ext x y; simp [Matrix.mul_apply]
  | m + 1, Ms, hMs => by
      rw [Fin.sum_univ_castSucc]
      have hprev := hasNonnegFact_sum_fin (fun i : Fin m => Ms i.castSucc) (fun i => hMs i.castSucc)
      have hcomb := hasNonnegFact_add hprev (hMs (Fin.last m))
      have hdim : m * r + r = (m + 1) * r := by ring
      rwa [hdim] at hcomb

/-- Sum of `m` matrices each having `HasRealFact r` has `HasRealFact (m * r)`. -/
theorem hasRealFact_sum_fin {X Y : Type*} {r : ℕ} :
    ∀ {m : ℕ} (Ms : Fin m → Matrix X Y ℝ),
      (∀ i : Fin m, HasRealFact r (Ms i)) →
      HasRealFact (m * r) (∑ i : Fin m, Ms i)
  | 0, _, _ => by
      rw [Nat.zero_mul]
      refine ⟨Matrix.of fun _ k => Fin.elim0 k, Matrix.of fun k _ => Fin.elim0 k, ?_⟩
      ext x y; simp [Matrix.mul_apply]
  | m + 1, Ms, hMs => by
      rw [Fin.sum_univ_castSucc]
      have hprev := hasRealFact_sum_fin (fun i : Fin m => Ms i.castSucc) (fun i => hMs i.castSucc)
      have hcomb := hasRealFact_add hprev (hMs (Fin.last m))
      have hdim : m * r + r = (m + 1) * r := by ring
      rwa [hdim] at hcomb

/-- **Per-Wire Cut × Top-Combiner Multiplicative Nonnegative-Rank Bound
(`sliced_cut_nonnegRank_mul_bound`):**
If `f x y = G (fun i => h i x y) x y` across `c` cut wires where EVERY bottom wire `h i` (and its
negation `!h i`) has `HasNonnegFact R_bot`, and EVERY top slice `G z` has `HasNonnegFact R_top`,
then `boolZeroOneMatrix f` has `HasNonnegFact ((2 * R_bot) ^ c * R_top)` — the exact product of
bottom-wire capacity `(2 * R_bot) ^ c` and top-combiner capacity `R_top`! -/
theorem sliced_cut_nonnegRank_mul_bound {X Y : Type*} {R_bot R_top : ℕ} :
    ∀ {c : ℕ} (h : Fin c → X → Y → Bool) (G : (Fin c → Bool) → X → Y → Bool),
      (∀ i : Fin c, HasNonnegFact R_bot (boolZeroOneMatrix (h i)) ∧
                    HasNonnegFact R_bot (boolZeroOneMatrix fun x y => !(h i x y))) →
      (∀ z : Fin c → Bool, HasNonnegFact R_top (boolZeroOneMatrix (G z))) →
      HasNonnegFact ((2 * R_bot) ^ c * R_top)
        (boolZeroOneMatrix fun x y => G (fun i => h i x y) x y)
  | 0, h, G, _, hG => by
      have heq : (boolZeroOneMatrix fun x y => G (fun i => h i x y) x y) =
          boolZeroOneMatrix (G Fin.elim0) := by
        ext x y
        have hf : (fun i : Fin 0 => h i x y) = Fin.elim0 := funext fun i => Fin.elim0 i
        simp [boolZeroOneMatrix, hf]
      rw [heq, pow_zero, one_mul]
      exact hG Fin.elim0
  | c + 1, h, G, hh, hG => by
      let hPrev : Fin c → X → Y → Bool := fun i => h i.castSucc
      let Gfalse : (Fin c → Bool) → X → Y → Bool := fun z => G (Fin.snoc z false)
      let Gtrue : (Fin c → Bool) → X → Y → Bool := fun z => G (Fin.snoc z true)
      have ihF := sliced_cut_nonnegRank_mul_bound hPrev Gfalse
        (fun i => hh i.castSucc) (fun z => hG (Fin.snoc z false))
      have ihT := sliced_cut_nonnegRank_mul_bound hPrev Gtrue
        (fun i => hh i.castSucc) (fun z => hG (Fin.snoc z true))
      have hLast := hh (Fin.last c)
      have hprodF := hasNonnegFact_hadamard hLast.2 ihF
      have hprodT := hasNonnegFact_hadamard hLast.1 ihT
      have hsum := hasNonnegFact_add hprodF hprodT
      have hdim : R_bot * ((2 * R_bot) ^ c * R_top) + R_bot * ((2 * R_bot) ^ c * R_top) =
          (2 * R_bot) ^ (c + 1) * R_top := by ring
      have hmat :
          (boolZeroOneMatrix fun x y => G (fun i => h i x y) x y) =
          (Matrix.of fun x y =>
            boolZeroOneMatrix (fun x y => !(h (Fin.last c) x y)) x y *
            boolZeroOneMatrix (fun x y => Gfalse (fun i => hPrev i x y) x y) x y) +
          (Matrix.of fun x y =>
            boolZeroOneMatrix (h (Fin.last c)) x y *
            boolZeroOneMatrix (fun x y => Gtrue (fun i => hPrev i x y) x y) x y) := by
        ext x y
        have hvec : (fun i : Fin (c + 1) => h i x y) =
            Fin.snoc (fun i : Fin c => hPrev i x y) (h (Fin.last c) x y) := by
          funext i
          cases i using Fin.lastCases <;> simp [hPrev]
        simp only [Matrix.add_apply, Matrix.of_apply, boolZeroOneMatrix, hvec]
        by_cases hb : h (Fin.last c) x y = true
        · simp [hb, Gtrue]
        · have hbf : h (Fin.last c) x y = false := Bool.eq_false_iff.mpr hb
          simp [hbf, Gfalse]
      rw [hmat, ← hdim]
      exact hsum

/-- **Shared Bottom-MC × Pure Top-Combiner Multiplicative Shadow & Sign-Rank Compounding
(`sliced_pure_mc_hasNonnegFact` & `sliced_pure_mc_hasRealFact`):**
If the bottom slab is a shared multi-output `MCCircuit (nA + nB) c` of total multiplicative
complexity `m_bot` and the top combiner is ANY pure Boolean function `G : (Fin c → Bool) → Bool`,
then:
1. `HasNonnegFact (4 ^ m_bot * 2 ^ c) (boolZeroOneMatrix f)` (`nonnegRank ≤ 4 ^ m_bot * 2 ^ c`),
2. `HasRealFact (4 ^ m_bot * 2 ^ c) (boolSignMatrix f)` (`signRank ≤ 4 ^ m_bot * 2 ^ c` and
   `realRank ≤ 4 ^ m_bot * 2 ^ c`)! -/
theorem sliced_pure_mc_hasNonnegFact {nA nB c : ℕ} (G : Cube c → Bool) :
    ∀ (m_bot : ℕ) (P : MCProgram (nA + nB) m_bot) (outs : Fin c → MCAffine ((nA + nB) + m_bot)),
      HasNonnegFact (4 ^ m_bot * 2 ^ c)
        (boolZeroOneMatrix fun u v =>
          G ((⟨m_bot, P, outs⟩ : MCCircuit (nA + nB) c).eval (Fin.append u v)))
  | 0, .empty, outs => by
      classical
      let outs' : Fin c → MCAffine (nA + nB) := outs
      let e : Cube c ≃ Fin (2 ^ c) := Fintype.equivFinOfCardEq (by simp [Cube])
      have hdim : 4 ^ 0 * 2 ^ c = 2 ^ c := by simp
      rw [hdim]
      refine ⟨Matrix.of fun u k => if (fun i => (outs' i).leftPart.eval u) = e.symm k then (1 : ℝ) else 0,
        Matrix.of fun k v =>
          if G (fun i => xor (outs' i).const (xor (e.symm k i) ((outs' i).rightPart.eval v)))
          then (1 : ℝ) else 0,
        fun u k => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num,
        fun k v => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num, ?_⟩
      ext u v
      simp only [boolZeroOneMatrix, Matrix.of_apply, Matrix.mul_apply]
      let α : Cube c := fun i => (outs' i).leftPart.eval u
      have hsum :
          (∑ k : Fin (2 ^ c),
            (if α = e.symm k then (1 : ℝ) else 0) *
            (if G (fun i => xor (outs' i).const (xor (e.symm k i) ((outs' i).rightPart.eval v)))
             then (1 : ℝ) else 0)) =
          if G (fun i => xor (outs' i).const (xor (α i) ((outs' i).rightPart.eval v)))
          then (1 : ℝ) else 0 := by
        have hterm : ∀ k : Fin (2 ^ c),
            (if α = e.symm k then (1 : ℝ) else 0) *
            (if G (fun i => xor (outs' i).const (xor (e.symm k i) ((outs' i).rightPart.eval v)))
             then (1 : ℝ) else 0) =
            if k = e α then
              (if G (fun i => xor (outs' i).const (xor (α i) ((outs' i).rightPart.eval v)))
               then (1 : ℝ) else 0)
            else 0 := fun k => by
          by_cases hk : k = e α
          · subst hk
            simp [Equiv.symm_apply_apply]
          · have hne : α ≠ e.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
            simp [hk, hne]
        simp_rw [hterm]
        simp [Finset.sum_ite_eq']
      rw [hsum]
      have hev : (⟨0, .empty, outs⟩ : MCCircuit (nA + nB) c).eval (Fin.append u v) =
          fun i => xor (outs' i).const (xor (α i) ((outs' i).rightPart.eval v)) := by
        funext i
        exact MCAffine.eval_append (outs' i) u v
      exact congrArg (fun z => if G z then (1 : ℝ) else 0) hev
  | m_bot + 1, P, outs => by
      let g0 := P.firstGate
      let C : MCCircuit (nA + nB) c := ⟨m_bot + 1, P, outs⟩
      let C0 : MCCircuit (nA + nB) c := MCCircuit.substFirst (MCAffine.constForm false) P outs
      let C1 : MCCircuit (nA + nB) c := MCCircuit.substFirst g0.2 P outs
      have ih0 := sliced_pure_mc_hasNonnegFact G m_bot (P.substFirstGate (MCAffine.constForm false))
        (fun j => (outs j).substFirst (MCAffine.constForm false))
      have ih1 := sliced_pure_mc_hasNonnegFact G m_bot (P.substFirstGate g0.2)
        (fun j => (outs j).substFirst g0.2)
      have hdecomp := four_block_matrix_decomp g0.1.const g0.1.leftPart.eval g0.1.rightPart.eval
        (boolZeroOneMatrix fun u v => G (C.eval (Fin.append u v)))
        (boolZeroOneMatrix fun u v => G (C0.eval (Fin.append u v)))
        (boolZeroOneMatrix fun u v => G (C1.eval (Fin.append u v)))
        (fun u v hL => by
          have hL' : g0.1.eval (Fin.append u v) = false := by
            rw [MCAffine.eval_append]; exact hL
          have h0 := MCCircuit.eval_substFirst (MCAffine.constForm false) P outs
            (Fin.append u v) (by simp [g0, hL'])
          simp only [boolZeroOneMatrix, Matrix.of_apply]
          exact congrArg (fun z => if G z then (1 : ℝ) else 0) h0.symm)
        (fun u v hL => by
          have hL' : g0.1.eval (Fin.append u v) = true := by
            rw [MCAffine.eval_append]; exact hL
          have h1 := MCCircuit.eval_substFirst g0.2 P outs
            (Fin.append u v) (by simp [g0, hL'])
          simp only [boolZeroOneMatrix, Matrix.of_apply]
          exact congrArg (fun z => if G z then (1 : ℝ) else 0) h1.symm)
      have h4 := hasNonnegFact_four_blocks
        (hasNonnegFact_blockMask (fun u => !g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == g0.1.const) ih0)
        (hasNonnegFact_blockMask (fun u => g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == !g0.1.const) ih0)
        (hasNonnegFact_blockMask (fun u => !g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == !g0.1.const) ih1)
        (hasNonnegFact_blockMask (fun u => g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == g0.1.const) ih1)
      have hdim : 4 * (4 ^ m_bot * 2 ^ c) = 4 ^ (m_bot + 1) * 2 ^ c := by ring
      rw [← hdim]
      exact hdecomp.symm ▸ h4

theorem sliced_pure_mc_hasRealFact {nA nB c : ℕ} (G : Cube c → Bool) :
    ∀ (m_bot : ℕ) (P : MCProgram (nA + nB) m_bot) (outs : Fin c → MCAffine ((nA + nB) + m_bot)),
      HasRealFact (4 ^ m_bot * 2 ^ c)
        (boolSignMatrix fun u v =>
          G ((⟨m_bot, P, outs⟩ : MCCircuit (nA + nB) c).eval (Fin.append u v)))
  | 0, .empty, outs => by
      classical
      let outs' : Fin c → MCAffine (nA + nB) := outs
      let e : Cube c ≃ Fin (2 ^ c) := Fintype.equivFinOfCardEq (by simp [Cube])
      have hdim : 4 ^ 0 * 2 ^ c = 2 ^ c := by simp
      rw [hdim]
      refine ⟨Matrix.of fun u k => if (fun i => (outs' i).leftPart.eval u) = e.symm k then (1 : ℝ) else 0,
        Matrix.of fun k v =>
          (boolSign (G (fun i => xor (outs' i).const (xor (e.symm k i) ((outs' i).rightPart.eval v)))) : ℝ),
        ?_⟩
      ext u v
      simp only [boolSignMatrix, Matrix.of_apply, Matrix.mul_apply]
      let α : Cube c := fun i => (outs' i).leftPart.eval u
      have hsum :
          (∑ k : Fin (2 ^ c),
            (if α = e.symm k then (1 : ℝ) else 0) *
            (boolSign (G (fun i => xor (outs' i).const (xor (e.symm k i) ((outs' i).rightPart.eval v)))) : ℝ)) =
          (boolSign (G (fun i => xor (outs' i).const (xor (α i) ((outs' i).rightPart.eval v)))) : ℝ) := by
        have hterm : ∀ k : Fin (2 ^ c),
            (if α = e.symm k then (1 : ℝ) else 0) *
            (boolSign (G (fun i => xor (outs' i).const (xor (e.symm k i) ((outs' i).rightPart.eval v)))) : ℝ) =
            if k = e α then
              (boolSign (G (fun i => xor (outs' i).const (xor (α i) ((outs' i).rightPart.eval v)))) : ℝ)
            else 0 := fun k => by
          by_cases hk : k = e α
          · subst hk
            simp [Equiv.symm_apply_apply]
          · have hne : α ≠ e.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
            simp [hk, hne]
        simp_rw [hterm]
        simp [Finset.sum_ite_eq']
      rw [hsum]
      have hev : (⟨0, .empty, outs⟩ : MCCircuit (nA + nB) c).eval (Fin.append u v) =
          fun i => xor (outs' i).const (xor (α i) ((outs' i).rightPart.eval v)) := by
        funext i
        exact MCAffine.eval_append (outs' i) u v
      exact congrArg (fun z => (boolSign (G z) : ℝ)) hev
  | m_bot + 1, P, outs => by
      let g0 := P.firstGate
      let C : MCCircuit (nA + nB) c := ⟨m_bot + 1, P, outs⟩
      let C0 : MCCircuit (nA + nB) c := MCCircuit.substFirst (MCAffine.constForm false) P outs
      let C1 : MCCircuit (nA + nB) c := MCCircuit.substFirst g0.2 P outs
      have ih0 := sliced_pure_mc_hasRealFact G m_bot (P.substFirstGate (MCAffine.constForm false))
        (fun j => (outs j).substFirst (MCAffine.constForm false))
      have ih1 := sliced_pure_mc_hasRealFact G m_bot (P.substFirstGate g0.2)
        (fun j => (outs j).substFirst g0.2)
      have hdecomp := four_block_matrix_decomp g0.1.const g0.1.leftPart.eval g0.1.rightPart.eval
        (boolSignMatrix fun u v => G (C.eval (Fin.append u v)))
        (boolSignMatrix fun u v => G (C0.eval (Fin.append u v)))
        (boolSignMatrix fun u v => G (C1.eval (Fin.append u v)))
        (fun u v hL => by
          have hL' : g0.1.eval (Fin.append u v) = false := by
            rw [MCAffine.eval_append]; exact hL
          have h0 := MCCircuit.eval_substFirst (MCAffine.constForm false) P outs
            (Fin.append u v) (by simp [g0, hL'])
          simp only [boolSignMatrix, Matrix.of_apply]
          exact congrArg (fun z => (boolSign (G z) : ℝ)) h0.symm)
        (fun u v hL => by
          have hL' : g0.1.eval (Fin.append u v) = true := by
            rw [MCAffine.eval_append]; exact hL
          have h1 := MCCircuit.eval_substFirst g0.2 P outs
            (Fin.append u v) (by simp [g0, hL'])
          simp only [boolSignMatrix, Matrix.of_apply]
          exact congrArg (fun z => (boolSign (G z) : ℝ)) h1.symm)
      have h4 := hasRealFact_four_blocks
        (hasRealFact_blockMask (fun u => !g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == g0.1.const) ih0)
        (hasRealFact_blockMask (fun u => g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == !g0.1.const) ih0)
        (hasRealFact_blockMask (fun u => !g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == !g0.1.const) ih1)
        (hasRealFact_blockMask (fun u => g0.1.leftPart.eval u)
          (fun v => g0.1.rightPart.eval v == g0.1.const) ih1)
      have hdim : 4 * (4 ^ m_bot * 2 ^ c) = 4 ^ (m_bot + 1) * 2 ^ c := by ring
      rw [← hdim]
      exact hdecomp.symm ▸ h4

/-- **Shared Bottom-MC × Skip-Edge Top-Combiner Multiplicative Nonnegative-Rank & Sign-Rank
Compounding (`sliced_skip_mc_hasNonnegFact` & `sliced_skip_mc_hasRealFact`):**
If the bottom slab is a shared `MCCircuit (nA + nB) c` of size `m_bot` and the top combiner
`G : Cube c → X → Y → Bool` (allowed arbitrary skip edges to `(x, y)`!) has `HasNonnegFact R_top`
(resp. `HasRealFact R_top`) on every slice `G z`, then the combined circuit has:
* `HasNonnegFact (4 ^ m_bot * 4 ^ c * R_top)` (`nonnegRank ≤ 4 ^ m_bot * 4 ^ c * R_top`),
* `HasRealFact (4 ^ m_bot * 4 ^ c * R_top)` (`signRank ≤ 4 ^ m_bot * 4 ^ c * R_top`)! -/
theorem sliced_skip_mc_hasNonnegFact {X Y : Type*} {nA nB c R_top : ℕ}
    (encA : X → Cube nA) (encB : Y → Cube nB)
    (G : Cube c → X → Y → Bool)
    (hG : ∀ z : Cube c, HasNonnegFact R_top (boolZeroOneMatrix (G z))) :
    ∀ (m_bot : ℕ) (P : MCProgram (nA + nB) m_bot) (outs : Fin c → MCAffine ((nA + nB) + m_bot)),
      HasNonnegFact (4 ^ m_bot * 4 ^ c * R_top)
        (boolZeroOneMatrix fun x y =>
          G ((⟨m_bot, P, outs⟩ : MCCircuit (nA + nB) c).eval (Fin.append (encA x) (encB y))) x y)
  | 0, .empty, outs => by
      classical
      let outs' : Fin c → MCAffine (nA + nB) := outs
      have hcard : Fintype.card (Cube c × Cube c) = 4 ^ c := by
        rw [Fintype.card_prod]
        simp only [Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [← mul_pow]
        norm_num
      let e : Cube c × Cube c ≃ Fin (4 ^ c) := Fintype.equivFinOfCardEq hcard
      let block : Fin (4 ^ c) → Matrix X Y ℝ := fun k =>
        let α := (e.symm k).1
        let β := (e.symm k).2
        let z : Cube c := fun i => xor (outs' i).const (xor (α i) (β i))
        Matrix.of fun x y =>
          if decide ((fun i => (outs' i).leftPart.eval (encA x)) = α) &&
             decide ((fun i => (outs' i).rightPart.eval (encB y)) = β)
          then boolZeroOneMatrix (G z) x y else 0
      have hblocks : ∀ k : Fin (4 ^ c), HasNonnegFact R_top (block k) := fun k =>
        hasNonnegFact_blockMask _ _ (hG _)
      have hsum := hasNonnegFact_sum_fin block hblocks
      have hmat :
          (boolZeroOneMatrix fun x y =>
            G ((⟨0, .empty, outs⟩ : MCCircuit (nA + nB) c).eval (Fin.append (encA x) (encB y))) x y) =
          ∑ k : Fin (4 ^ c), block k := by
        ext x y
        rw [Matrix.sum_apply]
        let α0 : Cube c := fun i => (outs' i).leftPart.eval (encA x)
        let β0 : Cube c := fun i => (outs' i).rightPart.eval (encB y)
        have hterm : ∀ k : Fin (4 ^ c), block k x y =
            if k = e (α0, β0) then
              boolZeroOneMatrix (G (fun i => xor (outs' i).const (xor (α0 i) (β0 i)))) x y
            else 0 := fun k => by
          by_cases hk : k = e (α0, β0)
          · subst hk
            simp [block, Equiv.symm_apply_apply, α0, β0]
          · have hne : (α0, β0) ≠ e.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
            have hnot : ¬ (α0 = (e.symm k).1 ∧ β0 = (e.symm k).2) := fun ⟨h1, h2⟩ =>
              hne (Prod.ext h1 h2)
            simp only [block, Matrix.of_apply, hk, ↓reduceIte]
            by_cases h1 : α0 = (e.symm k).1
            · have h2 : β0 ≠ (e.symm k).2 := fun h => hnot ⟨h1, h⟩
              simp [α0, β0, h1, h2]
            · simp [α0, h1]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hev : (⟨0, .empty, outs⟩ : MCCircuit (nA + nB) c).eval (Fin.append (encA x) (encB y)) =
            fun i => xor (outs' i).const (xor (α0 i) (β0 i)) := by
          funext i; exact MCAffine.eval_append (outs' i) (encA x) (encB y)
        simp [boolZeroOneMatrix, hev]
      have hdim : 4 ^ 0 * 4 ^ c * R_top = 4 ^ c * R_top := by ring
      rw [hdim, hmat]
      exact hsum
  | m_bot + 1, P, outs => by
      let g0 := P.firstGate
      let C : MCCircuit (nA + nB) c := ⟨m_bot + 1, P, outs⟩
      let C0 : MCCircuit (nA + nB) c := MCCircuit.substFirst (MCAffine.constForm false) P outs
      let C1 : MCCircuit (nA + nB) c := MCCircuit.substFirst g0.2 P outs
      have ih0 := sliced_skip_mc_hasNonnegFact encA encB G hG m_bot
        (P.substFirstGate (MCAffine.constForm false))
        (fun j => (outs j).substFirst (MCAffine.constForm false))
      have ih1 := sliced_skip_mc_hasNonnegFact encA encB G hG m_bot
        (P.substFirstGate g0.2) (fun j => (outs j).substFirst g0.2)
      have hdecomp := four_block_matrix_decomp g0.1.const
        (fun x => g0.1.leftPart.eval (encA x)) (fun y => g0.1.rightPart.eval (encB y))
        (boolZeroOneMatrix fun x y => G (C.eval (Fin.append (encA x) (encB y))) x y)
        (boolZeroOneMatrix fun x y => G (C0.eval (Fin.append (encA x) (encB y))) x y)
        (boolZeroOneMatrix fun x y => G (C1.eval (Fin.append (encA x) (encB y))) x y)
        (fun x y hL => by
          have hL' : g0.1.eval (Fin.append (encA x) (encB y)) = false := by
            rw [MCAffine.eval_append]; exact hL
          have h0 := MCCircuit.eval_substFirst (MCAffine.constForm false) P outs
            (Fin.append (encA x) (encB y)) (by simp [g0, hL'])
          simp only [boolZeroOneMatrix, Matrix.of_apply]
          exact congrArg (fun z => if G z x y then (1 : ℝ) else 0) h0.symm)
        (fun x y hL => by
          have hL' : g0.1.eval (Fin.append (encA x) (encB y)) = true := by
            rw [MCAffine.eval_append]; exact hL
          have h1 := MCCircuit.eval_substFirst g0.2 P outs
            (Fin.append (encA x) (encB y)) (by simp [g0, hL'])
          simp only [boolZeroOneMatrix, Matrix.of_apply]
          exact congrArg (fun z => if G z x y then (1 : ℝ) else 0) h1.symm)
      have h4 := hasNonnegFact_four_blocks
        (hasNonnegFact_blockMask (fun x => !g0.1.leftPart.eval (encA x))
          (fun y => g0.1.rightPart.eval (encB y) == g0.1.const) ih0)
        (hasNonnegFact_blockMask (fun x => g0.1.leftPart.eval (encA x))
          (fun y => g0.1.rightPart.eval (encB y) == !g0.1.const) ih0)
        (hasNonnegFact_blockMask (fun x => !g0.1.leftPart.eval (encA x))
          (fun y => g0.1.rightPart.eval (encB y) == !g0.1.const) ih1)
        (hasNonnegFact_blockMask (fun x => g0.1.leftPart.eval (encA x))
          (fun y => g0.1.rightPart.eval (encB y) == g0.1.const) ih1)
      have hdim : 4 * (4 ^ m_bot * 4 ^ c * R_top) = 4 ^ (m_bot + 1) * 4 ^ c * R_top := by ring
      rw [← hdim]
      exact hdecomp.symm ▸ h4

theorem sliced_skip_mc_hasRealFact {X Y : Type*} {nA nB c R_top : ℕ}
    (encA : X → Cube nA) (encB : Y → Cube nB)
    (G : Cube c → X → Y → Bool)
    (hG : ∀ z : Cube c, HasRealFact R_top (boolSignMatrix (G z))) :
    ∀ (m_bot : ℕ) (P : MCProgram (nA + nB) m_bot) (outs : Fin c → MCAffine ((nA + nB) + m_bot)),
      HasRealFact (4 ^ m_bot * 4 ^ c * R_top)
        (boolSignMatrix fun x y =>
          G ((⟨m_bot, P, outs⟩ : MCCircuit (nA + nB) c).eval (Fin.append (encA x) (encB y))) x y)
  | 0, .empty, outs => by
      classical
      let outs' : Fin c → MCAffine (nA + nB) := outs
      have hcard : Fintype.card (Cube c × Cube c) = 4 ^ c := by
        rw [Fintype.card_prod]
        simp only [Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [← mul_pow]
        norm_num
      let e : Cube c × Cube c ≃ Fin (4 ^ c) := Fintype.equivFinOfCardEq hcard
      let block : Fin (4 ^ c) → Matrix X Y ℝ := fun k =>
        let α := (e.symm k).1
        let β := (e.symm k).2
        let z : Cube c := fun i => xor (outs' i).const (xor (α i) (β i))
        Matrix.of fun x y =>
          if decide ((fun i => (outs' i).leftPart.eval (encA x)) = α) &&
             decide ((fun i => (outs' i).rightPart.eval (encB y)) = β)
          then boolSignMatrix (G z) x y else 0
      have hblocks : ∀ k : Fin (4 ^ c), HasRealFact R_top (block k) := fun k =>
        hasRealFact_blockMask _ _ (hG _)
      have hsum := hasRealFact_sum_fin block hblocks
      have hmat :
          (boolSignMatrix fun x y =>
            G ((⟨0, .empty, outs⟩ : MCCircuit (nA + nB) c).eval (Fin.append (encA x) (encB y))) x y) =
          ∑ k : Fin (4 ^ c), block k := by
        ext x y
        rw [Matrix.sum_apply]
        let α0 : Cube c := fun i => (outs' i).leftPart.eval (encA x)
        let β0 : Cube c := fun i => (outs' i).rightPart.eval (encB y)
        have hterm : ∀ k : Fin (4 ^ c), block k x y =
            if k = e (α0, β0) then
              boolSignMatrix (G (fun i => xor (outs' i).const (xor (α0 i) (β0 i)))) x y
            else 0 := fun k => by
          by_cases hk : k = e (α0, β0)
          · subst hk
            simp [block, Equiv.symm_apply_apply, α0, β0]
          · have hne : (α0, β0) ≠ e.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
            have hnot : ¬ (α0 = (e.symm k).1 ∧ β0 = (e.symm k).2) := fun ⟨h1, h2⟩ =>
              hne (Prod.ext h1 h2)
            simp only [block, Matrix.of_apply, hk, ↓reduceIte]
            by_cases h1 : α0 = (e.symm k).1
            · have h2 : β0 ≠ (e.symm k).2 := fun h => hnot ⟨h1, h⟩
              simp [α0, β0, h1, h2]
            · simp [α0, h1]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hev : (⟨0, .empty, outs⟩ : MCCircuit (nA + nB) c).eval (Fin.append (encA x) (encB y)) =
            fun i => xor (outs' i).const (xor (α0 i) (β0 i)) := by
          funext i; exact MCAffine.eval_append (outs' i) (encA x) (encB y)
        simp [boolSignMatrix, hev]
      have hdim : 4 ^ 0 * 4 ^ c * R_top = 4 ^ c * R_top := by ring
      rw [hdim, hmat]
      exact hsum
  | m_bot + 1, P, outs => by
      let g0 := P.firstGate
      let C : MCCircuit (nA + nB) c := ⟨m_bot + 1, P, outs⟩
      let C0 : MCCircuit (nA + nB) c := MCCircuit.substFirst (MCAffine.constForm false) P outs
      let C1 : MCCircuit (nA + nB) c := MCCircuit.substFirst g0.2 P outs
      have ih0 := sliced_skip_mc_hasRealFact encA encB G hG m_bot
        (P.substFirstGate (MCAffine.constForm false))
        (fun j => (outs j).substFirst (MCAffine.constForm false))
      have ih1 := sliced_skip_mc_hasRealFact encA encB G hG m_bot
        (P.substFirstGate g0.2) (fun j => (outs j).substFirst g0.2)
      have hdecomp := four_block_matrix_decomp g0.1.const
        (fun x => g0.1.leftPart.eval (encA x)) (fun y => g0.1.rightPart.eval (encB y))
        (boolSignMatrix fun x y => G (C.eval (Fin.append (encA x) (encB y))) x y)
        (boolSignMatrix fun x y => G (C0.eval (Fin.append (encA x) (encB y))) x y)
        (boolSignMatrix fun x y => G (C1.eval (Fin.append (encA x) (encB y))) x y)
        (fun x y hL => by
          have hL' : g0.1.eval (Fin.append (encA x) (encB y)) = false := by
            rw [MCAffine.eval_append]; exact hL
          have h0 := MCCircuit.eval_substFirst (MCAffine.constForm false) P outs
            (Fin.append (encA x) (encB y)) (by simp [g0, hL'])
          simp only [boolSignMatrix, Matrix.of_apply]
          exact congrArg (fun z => (boolSign (G z x y) : ℝ)) h0.symm)
        (fun x y hL => by
          have hL' : g0.1.eval (Fin.append (encA x) (encB y)) = true := by
            rw [MCAffine.eval_append]; exact hL
          have h1 := MCCircuit.eval_substFirst g0.2 P outs
            (Fin.append (encA x) (encB y)) (by simp [g0, hL'])
          simp only [boolSignMatrix, Matrix.of_apply]
          exact congrArg (fun z => (boolSign (G z x y) : ℝ)) h1.symm)
      have h4 := hasRealFact_four_blocks
        (hasRealFact_blockMask (fun x => !g0.1.leftPart.eval (encA x))
          (fun y => g0.1.rightPart.eval (encB y) == g0.1.const) ih0)
        (hasRealFact_blockMask (fun x => g0.1.leftPart.eval (encA x))
          (fun y => g0.1.rightPart.eval (encB y) == !g0.1.const) ih0)
        (hasRealFact_blockMask (fun x => !g0.1.leftPart.eval (encA x))
          (fun y => g0.1.rightPart.eval (encB y) == !g0.1.const) ih1)
        (hasRealFact_blockMask (fun x => g0.1.leftPart.eval (encA x))
          (fun y => g0.1.rightPart.eval (encB y) == g0.1.const) ih1)
      have hdim : 4 * (4 ^ m_bot * 4 ^ c * R_top) = 4 ^ (m_bot + 1) * 4 ^ c * R_top := by ring
      rw [← hdim]
      exact hdecomp.symm ▸ h4

/-- **Concrete Bitcoin `secp256k1` Multiplicative Layer-Slice Tradeoffs (`Peel-the-Bottom × Crush-the-Top`):**
1. Pure slice (shared bottom `MCCircuit` of size `m_bot`, cut width `c`, arbitrary top `G`):
   `128 ≤ 2 * m_bot + c` (Forster), `254 ≤ 2 * m_bot + c` (shadow `nonnegRank`), `255 ≤ 2 * m_bot + c` (rank)!
2. Skip-edge slice (shared bottom `MCCircuit` of size `m_bot`, cut width `c`, top combiner of
   per-slice nonnegative rank `≤ R_top` or real rank `≤ R_top`):
   `2 ^ 254 ≤ 4 ^ m_bot * 4 ^ c * R_top` (and `2 ^ 127 < 4 ^ m_bot * 4 ^ c * R_top` via Forster)! -/
theorem secp256k1_sliced_mc_tradeoffs {nA nB c : ℕ}
    (encA : ShortKeys → Cube nA) (encB : ShortKeys → Cube nB)
    (bot : MCCircuit (nA + nB) c) :
    (∀ (G : Cube c → Bool),
      (∀ P Q : ShortKeys, G (bot.eval (Fin.append (encA P) (encB Q))) = secpSplitInnerProd P Q) →
      128 ≤ 2 * bot.mcSize + c ∧ 254 ≤ 2 * bot.mcSize + c ∧ 255 ≤ 2 * bot.mcSize + c) ∧
    (∀ (R_top : ℕ) (G : Cube c → ShortKeys → ShortKeys → Bool),
      (∀ z, HasNonnegFact R_top (boolZeroOneMatrix (G z))) →
      (∀ P Q : ShortKeys,
        G (bot.eval (Fin.append (encA P) (encB Q))) P Q = secpSplitInnerProd P Q) →
      2 ^ 127 ≤ 4 ^ bot.mcSize * 4 ^ c * R_top ∧ 2 ^ 254 ≤ 4 ^ bot.mcSize * 4 ^ c * R_top) := by
  constructor
  · intro G hG
    have hpow2 : 4 ^ bot.mcSize * 2 ^ c = 2 ^ (2 * bot.mcSize + c) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
    have hR0 := sliced_pure_mc_hasRealFact G bot.mcSize bot.program bot.outputs
    have hR : HasRealFact (4 ^ bot.mcSize * 2 ^ c) secpSplitInnerProdMatrix := by
      have hsub : (boolSignMatrix fun u v => G (bot.eval (Fin.append u v))).submatrix encA encB =
          secpSplitInnerProdMatrix := by
        ext P Q; simp [secpSplitInnerProdMatrix, boolSignMatrix, hG P Q]
      rw [← hsub]; exact hasRealFact_comap encA encB hR0
    have hsr_lt : 2 ^ 127 < 2 ^ (2 * bot.mcSize + c) := by
      rw [← hpow2]
      exact lt_of_lt_of_le secp256k1_split_innerProd_signRank_ge_2pow127.1
        (hasRealFact_implies_signRank_le (isSignMatrix_boolSignMatrix secpSplitInnerProd) hR)
    have h128 : 128 ≤ 2 * bot.mcSize + c := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hsr_lt; omega
    have hN0 := sliced_pure_mc_hasNonnegFact G bot.mcSize bot.program bot.outputs
    have hN : HasNonnegFact (4 ^ bot.mcSize * 2 ^ c) secpSplitInnerProdZeroOne := by
      have hsub : (boolZeroOneMatrix fun u v => G (bot.eval (Fin.append u v))).submatrix encA encB =
          secpSplitInnerProdZeroOne := by
        ext P Q; simp [secpSplitInnerProdZeroOne, boolZeroOneMatrix, hG P Q]
      rw [← hsub]; exact hasNonnegFact_comap encA encB hN0
    have h254_le : 2 ^ 254 ≤ 2 ^ (2 * bot.mcSize + c) := by
      rw [← hpow2]
      exact (secp256k1_lp_shadow_dimension_ge_2_pow_126.1 _ hN).2.2
    have h254 : 254 ≤ 2 * bot.mcSize + c :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h254_le
    have hRip : HasRealFact (4 ^ bot.mcSize * 2 ^ c) (ipMatrix 255) := by
      have hsub : secpSplitInnerProdMatrix.submatrix shortKeyEquiv shortKeyEquiv = ipMatrix 255 := by
        ext x y; simp [secpSplitInnerProdMatrix, ipMatrix, boolSignMatrix, secpSplitInnerProd_shortKeyEquiv]
      rw [← hsub]; exact hasRealFact_comap shortKeyEquiv shortKeyEquiv hR
    have h255_le : 2 ^ 255 ≤ 2 ^ (2 * bot.mcSize + c) := by
      rw [← hpow2, ← ipMatrix_realRank 255]
      exact hasRealFact_implies_rank_le hRip
    have h255 : 255 ≤ 2 * bot.mcSize + c :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h255_le
    exact ⟨h128, h254, h255⟩
  · intro R_top G hG hcomp
    have hN := sliced_skip_mc_hasNonnegFact encA encB G hG bot.mcSize bot.program bot.outputs
    have heq : (boolZeroOneMatrix fun x y => G (bot.eval (Fin.append (encA x) (encB y))) x y) =
        secpSplitInnerProdZeroOne := by
      ext P Q; simp [secpSplitInnerProdZeroOne, boolZeroOneMatrix, hcomp P Q]
    rw [heq] at hN
    exact ⟨(secp256k1_lp_shadow_dimension_ge_2_pow_126.1 _ hN).2.1,
      (secp256k1_lp_shadow_dimension_ge_2_pow_126.1 _ hN).2.2⟩

/-- **Concrete `secp384k1` Multiplicative Layer-Slice Tradeoffs Across All Five Audited Candidates:**
1. Pure slice: `192 ≤ 2 * m_bot + c` (Forster), `382 ≤ 2 * m_bot + c` (shadow `nonnegRank`),
   `383 ≤ 2 * m_bot + c` (real rank)!
2. Skip-edge slice: `2 ^ 191 ≤ 4 ^ m_bot * 4 ^ c * R_top` and `2 ^ 382 ≤ 4 ^ m_bot * 4 ^ c * R_top`! -/
theorem secp384k1_sliced_mc_tradeoffs
    (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates)
    {nA nB c : ℕ}
    (encA : ShortScalars c384.n 383 → Cube nA) (encB : ShortScalars c384.n 383 → Cube nB)
    (bot : MCCircuit (nA + nB) c) :
    (∀ (G : Cube c → Bool),
      (∀ x y, G (bot.eval (Fin.append (encA x) (encB y))) = secp384k1SplitInnerProd c384 x y) →
      192 ≤ 2 * bot.mcSize + c ∧ 382 ≤ 2 * bot.mcSize + c ∧ 383 ≤ 2 * bot.mcSize + c) ∧
    (∀ (R_top : ℕ) (G : Cube c → ShortScalars c384.n 383 → ShortScalars c384.n 383 → Bool),
      (∀ z, HasNonnegFact R_top (boolZeroOneMatrix (G z))) →
      (∀ x y, G (bot.eval (Fin.append (encA x) (encB y))) x y = secp384k1SplitInnerProd c384 x y) →
      2 ^ 191 ≤ 4 ^ bot.mcSize * 4 ^ c * R_top ∧ 2 ^ 382 ≤ 4 ^ bot.mcSize * 4 ^ c * R_top) := by
  have h384 := secp384k1_lp_shadow_dimension_ge_2_pow_190 c384 hc
  have h383 : 2 ^ 383 < c384.n := all_secp384k1_n_gt_2pow383 c384 hc
  let e := shortScalarEquiv h383
  constructor
  · intro G hG
    have hpow2 : 4 ^ bot.mcSize * 2 ^ c = 2 ^ (2 * bot.mcSize + c) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
    have hR0 := sliced_pure_mc_hasRealFact G bot.mcSize bot.program bot.outputs
    have hR : HasRealFact (4 ^ bot.mcSize * 2 ^ c) (secp384k1SplitInnerProdMatrix c384) := by
      have hsub : (boolSignMatrix fun u v => G (bot.eval (Fin.append u v))).submatrix encA encB =
          secp384k1SplitInnerProdMatrix c384 := by
        ext x y; simp [secp384k1SplitInnerProdMatrix, boolSignMatrix, hG x y]
      rw [← hsub]; exact hasRealFact_comap encA encB hR0
    have hsr_lt : 2 ^ 191 < 2 ^ (2 * bot.mcSize + c) := by
      rw [← hpow2]
      exact lt_of_lt_of_le h384.1
        (hasRealFact_implies_signRank_le (isSignMatrix_boolSignMatrix _) hR)
    have h192 : 192 ≤ 2 * bot.mcSize + c := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hsr_lt; omega
    have hN0 := sliced_pure_mc_hasNonnegFact G bot.mcSize bot.program bot.outputs
    have hN : HasNonnegFact (4 ^ bot.mcSize * 2 ^ c) (secp384k1SplitInnerProdZeroOne c384) := by
      have hsub : (boolZeroOneMatrix fun u v => G (bot.eval (Fin.append u v))).submatrix encA encB =
          secp384k1SplitInnerProdZeroOne c384 := by
        ext x y; simp [secp384k1SplitInnerProdZeroOne, boolZeroOneMatrix, hG x y]
      rw [← hsub]; exact hasNonnegFact_comap encA encB hN0
    have h382_le : 2 ^ 382 ≤ 2 ^ (2 * bot.mcSize + c) := by
      rw [← hpow2]
      exact (h384.2.1 _ hN).2.2
    have h382 : 382 ≤ 2 * bot.mcSize + c :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h382_le
    have hRip : HasRealFact (4 ^ bot.mcSize * 2 ^ c) (ipMatrix 383) := by
      have hsub : (secp384k1SplitInnerProdMatrix c384).submatrix e e = ipMatrix 383 := by
        ext x y
        simp only [secp384k1SplitInnerProdMatrix, ipMatrix, boolSignMatrix, Matrix.submatrix_apply,
          Matrix.of_apply, secp384k1SplitInnerProd]
        have hx : encodeNat 383 (e x).val.val = x := e.left_inv x
        have hy : encodeNat 383 (e y).val.val = y := e.left_inv y
        rw [hx, hy]
      rw [← hsub]; exact hasRealFact_comap e e hR
    have h383_le : 2 ^ 383 ≤ 2 ^ (2 * bot.mcSize + c) := by
      rw [← hpow2, ← ipMatrix_realRank 383]
      exact hasRealFact_implies_rank_le hRip
    have h383' : 383 ≤ 2 * bot.mcSize + c :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h383_le
    exact ⟨h192, h382, h383'⟩
  · intro R_top G hG hcomp
    have hN := sliced_skip_mc_hasNonnegFact encA encB G hG bot.mcSize bot.program bot.outputs
    have heq : (boolZeroOneMatrix fun x y => G (bot.eval (Fin.append (encA x) (encB y))) x y) =
        secp384k1SplitInnerProdZeroOne c384 := by
      ext x y; simp [secp384k1SplitInnerProdZeroOne, boolZeroOneMatrix, hcomp x y]
    rw [heq] at hN
    exact ⟨(h384.2.1 _ hN).2.1, (h384.2.1 _ hN).2.2⟩

/-! ### 3C. Multiplicative PTF-Degree Composition Across Layer Slices (`PTFDeg8All256Push` & `PTFFloor`) -/

private theorem totalDegree_finset_sum_le_mc {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (B : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact hf a (Finset.mem_insert_self a s)
      · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

/-- **Exact Multiplicative Polynomial-Composition Degree Bound (`totalDegree_eval₂_C_le_mul`):**
Substituting polynomials `Q : σ → MvPolynomial τ R` each of degree `≤ D_bot` into
`P : MvPolynomial σ R` yields a polynomial `MvPolynomial.eval₂ MvPolynomial.C Q P` of total degree
`≤ D_bot * P.totalDegree` over ANY commutative semiring `R` (including `ℝ` and `ℤ`)! -/
theorem totalDegree_eval₂_C_le_mul {R σ τ : Type*} [CommSemiring R]
    (Q : σ → MvPolynomial τ R) (P : MvPolynomial σ R) (D_bot : ℕ)
    (hQ : ∀ i : σ, (Q i).totalDegree ≤ D_bot) :
    (MvPolynomial.eval₂ MvPolynomial.C Q P).totalDegree ≤ D_bot * P.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [MvPolynomial.eval₂_sum]
  refine totalDegree_finset_sum_le_mc P.support _ (D_bot * P.totalDegree) fun d hd => ?_
  rw [MvPolynomial.eval₂_monomial]
  have hprod_le : (d.prod fun i k => Q i ^ k).totalDegree ≤ D_bot * (d.sum fun _ k => k) := by
    rw [Finsupp.prod, Finsupp.sum, Finset.mul_sum]
    refine le_trans (MvPolynomial.totalDegree_finsetProd d.support fun i => Q i ^ d i) ?_
    refine Finset.sum_le_sum fun i _ => ?_
    calc (Q i ^ d i).totalDegree ≤ d i * (Q i).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ d i * D_bot := Nat.mul_le_mul_left _ (hQ i)
      _ = D_bot * d i := mul_comm _ _
  calc (MvPolynomial.C (P.coeff d) * d.prod fun i k => Q i ^ k).totalDegree
      ≤ (MvPolynomial.C (P.coeff d)).totalDegree +
          (d.prod fun i k => Q i ^ k).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ = (d.prod fun i k => Q i ^ k).totalDegree := by simp
    _ ≤ D_bot * (d.sum fun _ k => k) := hprod_le
    _ ≤ D_bot * P.totalDegree := by
        refine Nat.mul_le_mul_left D_bot ?_
        unfold MvPolynomial.totalDegree
        exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hd

theorem eval_eval₂_C_eq {R σ τ : Type*} [CommSemiring R]
    (Q : σ → MvPolynomial τ R) (P : MvPolynomial σ R) (v : τ → R) :
    MvPolynomial.eval v (MvPolynomial.eval₂ MvPolynomial.C Q P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (Q i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Exact `{0, 1}`-valued multivariate polynomial implementing any `B2Op` on two `{0, 1}`-valued
polynomials `p, q : MvPolynomial (Fin n) R` over ANY commutative ring `R`. -/
noncomputable def b2OpPoly {n : ℕ} {R : Type*} [CommRing R] (op : B2Op)
    (p q : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  MvPolynomial.C (bit (op false false)) * (1 - p) * (1 - q) +
  MvPolynomial.C (bit (op false true)) * (1 - p) * q +
  MvPolynomial.C (bit (op true false)) * p * (1 - q) +
  MvPolynomial.C (bit (op true true)) * p * q

theorem eval_b2OpPoly {n : ℕ} {R : Type*} [CommRing R] (op : B2Op)
    (p q : MvPolynomial (Fin n) R) (v : Fin n → R) (a b : Bool)
    (hp : MvPolynomial.eval v p = bit a) (hq : MvPolynomial.eval v q = bit b) :
    MvPolynomial.eval v (b2OpPoly op p q) = bit (op a b) := by
  unfold b2OpPoly
  simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_C, hp, hq]
  cases a <;> cases b <;> simp [bit]

private theorem totalDegree_one_sub_le {n : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n) R) : (1 - p).totalDegree ≤ p.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · rw [MvPolynomial.totalDegree_neg]

theorem totalDegree_b2OpPoly_le {n : ℕ} {R : Type*} [CommRing R] (op : B2Op)
    (p q : MvPolynomial (Fin n) R) :
    (b2OpPoly op p q).totalDegree ≤ p.totalDegree + q.totalDegree := by
  unfold b2OpPoly
  have h1 : (MvPolynomial.C (bit (op false false) : R) * (1 - p) * (1 - q)).totalDegree ≤
      p.totalDegree + q.totalDegree := by
    calc _ ≤ (MvPolynomial.C (bit (op false false) : R) * (1 - p)).totalDegree + (1 - q).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ ((MvPolynomial.C (bit (op false false) : R)).totalDegree + (1 - p).totalDegree) + (1 - q).totalDegree :=
            Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
      _ ≤ p.totalDegree + q.totalDegree := by
            have hp := totalDegree_one_sub_le p
            have hq := totalDegree_one_sub_le q
            simp only [MvPolynomial.totalDegree_C, zero_add]; omega
  have h2 : (MvPolynomial.C (bit (op false true) : R) * (1 - p) * q).totalDegree ≤
      p.totalDegree + q.totalDegree := by
    calc _ ≤ (MvPolynomial.C (bit (op false true) : R) * (1 - p)).totalDegree + q.totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ ((MvPolynomial.C (bit (op false true) : R)).totalDegree + (1 - p).totalDegree) + q.totalDegree :=
            Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
      _ ≤ p.totalDegree + q.totalDegree := by
            have hp := totalDegree_one_sub_le p
            simp only [MvPolynomial.totalDegree_C, zero_add]; omega
  have h3 : (MvPolynomial.C (bit (op true false) : R) * p * (1 - q)).totalDegree ≤
      p.totalDegree + q.totalDegree := by
    calc _ ≤ (MvPolynomial.C (bit (op true false) : R) * p).totalDegree + (1 - q).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ ((MvPolynomial.C (bit (op true false) : R)).totalDegree + p.totalDegree) + (1 - q).totalDegree :=
            Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
      _ ≤ p.totalDegree + q.totalDegree := by
            have hq := totalDegree_one_sub_le q
            simp only [MvPolynomial.totalDegree_C, zero_add]; omega
  have h4 : (MvPolynomial.C (bit (op true true) : R) * p * q).totalDegree ≤
      p.totalDegree + q.totalDegree := by
    calc _ ≤ (MvPolynomial.C (bit (op true true) : R) * p).totalDegree + q.totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ ((MvPolynomial.C (bit (op true true) : R)).totalDegree + p.totalDegree) + q.totalDegree :=
            Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
      _ = p.totalDegree + q.totalDegree := by simp
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)) h3)) h4)

private theorem totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)) ?_
  simp

/-- **Exact `{0, 1}`-Polynomial Representation of Depth-`d` `B_2` Programs (`totalDegree ≤ 2 ^ d`):**
Works uniformly over ANY commutative ring `R` (instantiating immediately to both `ℝ` and `ℤ`)! -/
noncomputable def b2ProgramPoly {n : ℕ} {R : Type*} [CommRing R] :
    ∀ {g : ℕ}, B2Program n g → B2Wire n g → MvPolynomial (Fin n) R
  | 0, .empty, .input i => MvPolynomial.X i
  | 0, .empty, .gate u => Fin.elim0 u
  | _ + 1, .gate _ _, .input i => MvPolynomial.X i
  | _ + 1, .gate prev line, .gate u =>
      Fin.lastCases
        (b2OpPoly line.op (b2ProgramPoly prev line.left) (b2ProgramPoly prev line.right))
        (fun u' => b2ProgramPoly prev (.gate u')) u

theorem b2ProgramPoly_eval_and_deg {n : ℕ} {R : Type*} [CommRing R] :
    ∀ {g : ℕ} (P : B2Program n g) (w : B2Wire n g),
      (∀ x : Fin n → Bool,
        MvPolynomial.eval (fun i => (bit (x i) : R)) (b2ProgramPoly P w) = bit (P.trace x w)) ∧
      (b2ProgramPoly (R := R) P w).totalDegree ≤ 2 ^ (P.wireDepths w)
  | 0, .empty, .input i => by
      refine ⟨fun x => by simp [b2ProgramPoly, B2Program.trace], ?_⟩
      simp only [b2ProgramPoly, B2Program.wireDepths, pow_zero]
      exact totalDegree_X_le_one i
  | 0, .empty, .gate u => Fin.elim0 u
  | _ + 1, .gate prev line, .input i => by
      refine ⟨fun x => by simp [b2ProgramPoly, B2Program.trace], ?_⟩
      simp only [b2ProgramPoly, B2Program.wireDepths, pow_zero]
      exact totalDegree_X_le_one i
  | _ + 1, .gate prev line, .gate u => by
      cases u using Fin.lastCases with
      | last =>
          have ihL := b2ProgramPoly_eval_and_deg (R := R) prev line.left
          have ihR := b2ProgramPoly_eval_and_deg (R := R) prev line.right
          refine ⟨fun x => ?_, ?_⟩
          · simp only [b2ProgramPoly, Fin.lastCases_last, B2Program.trace_gate,
              B2Program.eval_gate_last]
            exact eval_b2OpPoly line.op _ _ _ _ _ (ihL.1 x) (ihR.1 x)
          · simp only [b2ProgramPoly, Fin.lastCases_last]
            rw [B2Program.wireDepths, B2Program.depths_gate_last]
            have h1 := totalDegree_b2OpPoly_le line.op
              (b2ProgramPoly (R := R) prev line.left) (b2ProgramPoly (R := R) prev line.right)
            have hL2 : 2 ^ prev.wireDepths line.left ≤
                2 ^ max (prev.wireDepths line.left) (prev.wireDepths line.right) :=
              Nat.pow_le_pow_right (by decide) (le_max_left _ _)
            have hR2 : 2 ^ prev.wireDepths line.right ≤
                2 ^ max (prev.wireDepths line.left) (prev.wireDepths line.right) :=
              Nat.pow_le_pow_right (by decide) (le_max_right _ _)
            rw [pow_succ]
            omega
      | cast u' =>
          have ih := b2ProgramPoly_eval_and_deg (R := R) prev (.gate u')
          simpa [b2ProgramPoly, B2Program.trace_gate, B2Program.eval_gate_castSucc,
            B2Program.wireDepths, B2Program.depths_gate_castSucc] using ih

theorem b2Circuit_exact_poly_deg_le_two_pow_depth {n : ℕ} {R : Type*} [CommRing R]
    (C : B2Circuit n 1) :
    ∃ Q : MvPolynomial (Fin n) R,
      Q.totalDegree ≤ 2 ^ C.depth ∧
      ∀ x : Fin n → Bool, MvPolynomial.eval (fun i => (bit (x i) : R)) Q = bit (C.eval x 0) := by
  refine ⟨b2ProgramPoly C.program (C.outputs 0), ?_,
    (b2ProgramPoly_eval_and_deg C.program (C.outputs 0)).1⟩
  exact (b2ProgramPoly_eval_and_deg (R := R) C.program (C.outputs 0)).2.trans
    (Nat.pow_le_pow_right (by decide) (C.outputDepths_le_depth 0))

/-- **Multiplicative PTF-Degree Composition Across Any Layer Slice (`sliced_realPTF_deg_mul_compose`):**
If `S = SlicedCircuit.pure h G` has bottom wires `h i` of exact real polynomial degree `≤ D_bot`
and top combiner `G` computed by a real PTF `(P, θ)` of degree `≤ D_top`, then `S.eval` is computed
by a single composed real PTF of total degree **`≤ D_bot * D_top`**! -/
theorem sliced_realPTF_deg_mul_compose {n c D_bot D_top : ℕ}
    (h : Fin c → Cube n → Bool) (G : Cube c → Bool)
    (Q : Fin c → MvPolynomial (Fin n) ℝ)
    (hQdeg : ∀ i, (Q i).totalDegree ≤ D_bot)
    (hQeval : ∀ i x, MvPolynomial.eval (boolToReal x) (Q i) = bit (h i x))
    (P : MvPolynomial (Fin c) ℝ) (hPdeg : P.totalDegree ≤ D_top) (θ : ℝ)
    (hPeval : ∀ z : Cube c, decide (θ ≤ MvPolynomial.eval (boolToReal z) P) = G z) :
    ∃ R : MvPolynomial (Fin n) ℝ,
      R.totalDegree ≤ D_bot * D_top ∧
      ∀ x : Cube n, decide (θ ≤ MvPolynomial.eval (boolToReal x) R) = (SlicedCircuit.pure h G).eval x := by
  refine ⟨MvPolynomial.eval₂ MvPolynomial.C Q P,
    (totalDegree_eval₂_C_le_mul Q P D_bot hQdeg).trans (Nat.mul_le_mul_left D_bot hPdeg),
    fun x => ?_⟩
  rw [eval_eval₂_C_eq]
  have hv : (fun i => MvPolynomial.eval (boolToReal x) (Q i)) =
      boolToReal (fun i => h i x) := funext fun i => hQeval i x
  rw [hv, hPeval]
  rfl

/-- **Concrete `secp256k1` Multiplicative Layer-Slice PTF-Degree Floor (`9 ≤ D_bot * D_top`):**
Wired directly into `PTFDeg8All256Push.secp256k1_isValidSecpX_not_in_deg8_realPTF_inField`:
for ANY cut width `c : ℕ`, if `SlicedCircuit.pure h G` computes `isValidSecpXBool` (even ONLY on
valid field inputs `x < Secp256k1.p`!) with bottom real degree `≤ D_bot` and top real PTF degree
`≤ D_top`, then **`9 ≤ D_bot * D_top`**! -/
theorem secp256k1_isValidSecpX_sliced_ptf_deg_mul_ge_9 {c D_bot D_top : ℕ}
    (h : Fin c → Cube 256 → Bool) (G : Cube c → Bool)
    (Q : Fin c → MvPolynomial (Fin 256) ℝ)
    (hQdeg : ∀ i, (Q i).totalDegree ≤ D_bot)
    (hQeval : ∀ i x, MvPolynomial.eval (boolToReal x) (Q i) = bit (h i x))
    (P : MvPolynomial (Fin c) ℝ) (hPdeg : P.totalDegree ≤ D_top) (θ : ℝ)
    (hPeval : ∀ z : Cube c, decide (θ ≤ MvPolynomial.eval (boolToReal z) P) = G z)
    (hcomp : ∀ x < Secp256k1.p,
      (SlicedCircuit.pure h G).eval (encodeNat 256 x) = MAJ3SpectralPush.isValidSecpXBool (encodeNat 256 x)) :
    9 ≤ D_bot * D_top := by
  obtain ⟨R, hRdeg, hReval⟩ := sliced_realPTF_deg_mul_compose h G Q hQdeg hQeval P hPdeg θ hPeval
  by_contra hlt
  have hle8 : R.totalDegree ≤ 8 := le_trans hRdeg (by omega)
  exact secp256k1_isValidSecpX_not_in_deg8_realPTF_inField R hle8 θ fun x hx => by
    rw [hReval (encodeNat 256 x), hcomp x hx]

/-- **Concrete `secp256k1` Multiplicative Bottom-`B_2`-Depth × Top-PTF-Degree Tradeoff
(`9 ≤ 2 ^ d_bot * D_top`) & `LTF/MAJ ∘ B_2`-Depth Floor (`4 ≤ d_bot`):**
For ANY number `c` of bottom cut wires (even `c = 2^1000`!), if each bottom cut wire is a
`B2Circuit 256 1` of depth `≤ d_bot` and the top combiner has real PTF degree `≤ D_top`:
1. **`9 ≤ 2 ^ d_bot * D_top`**!
2. In particular, for ANY single top `LTF`/`MAJ` (`D_top = 1`), the bottom `B_2` slab MUST have
   depth **`4 ≤ d_bot`**! -/
theorem secp256k1_isValidSecpX_b2_depth_mul_ptf_deg_ge_9 {c d_bot D_top : ℕ}
    (bot : Fin c → B2Circuit 256 1) (hbot : ∀ i, (bot i).depth ≤ d_bot)
    (G : Cube c → Bool) (P : MvPolynomial (Fin c) ℝ) (hPdeg : P.totalDegree ≤ D_top) (θ : ℝ)
    (hPeval : ∀ z : Cube c, decide (θ ≤ MvPolynomial.eval (boolToReal z) P) = G z)
    (hcomp : ∀ x < Secp256k1.p,
      G (fun i => (bot i).eval (encodeNat 256 x) 0) =
        MAJ3SpectralPush.isValidSecpXBool (encodeNat 256 x)) :
    9 ≤ 2 ^ d_bot * D_top ∧ (D_top ≤ 1 → 4 ≤ d_bot) := by
  have hQ : ∀ i : Fin c, ∃ Q : MvPolynomial (Fin 256) ℝ,
      Q.totalDegree ≤ 2 ^ d_bot ∧
      ∀ x : Cube 256, MvPolynomial.eval (boolToReal x) Q = bit ((bot i).eval x 0) := by
    intro i
    obtain ⟨Q, hd, hev⟩ := b2Circuit_exact_poly_deg_le_two_pow_depth (R := ℝ) (bot i)
    exact ⟨Q, hd.trans (Nat.pow_le_pow_right (by decide) (hbot i)), hev⟩
  choose Q hQdeg hQeval using hQ
  have h9 := secp256k1_isValidSecpX_sliced_ptf_deg_mul_ge_9 (fun i x => (bot i).eval x 0) G
    Q hQdeg hQeval P hPdeg θ hPeval hcomp
  refine ⟨h9, fun htop => ?_⟩
  have hpow : 9 ≤ 2 ^ d_bot := by
    have : 2 ^ d_bot * D_top ≤ 2 ^ d_bot * 1 := Nat.mul_le_mul_left _ htop
    omega
  by_contra hlt
  have hle3 : d_bot ≤ 3 := by omega
  have hle8 : 2 ^ d_bot ≤ 8 := (Nat.pow_le_pow_right (by decide : 0 < 2) hle3).trans (by decide)
  omega

/-- **Concrete `secp256k1` Discrete-Log `LSB(k)` Multiplicative Layer-Slice PTF-Degree Floor
(`3 ≤ D_bot * D_top` & `LTF/MAJ ∘ B_2`-Depth `2 ≤ d_bot`):**
Wired directly into `PTFFloor.secp256k1_lsb_ptf_degree_ge_3` on 257-bit compressed public keys! -/
theorem secp256k1_lsb_sliced_b2_depth_mul_ptf_deg_ge_3 {c d_bot D_top : ℕ}
    (bot : Fin c → B2Circuit 257 1) (hbot : ∀ i, (bot i).depth ≤ d_bot)
    (G : Cube c → Bool) (P : MvPolynomial (Fin c) ℤ) (hPdeg : P.totalDegree ≤ D_top) (θ : ℤ)
    (hPeval : ∀ z : Cube c, evalPTF P θ z = G z)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      G (fun i => (bot i).eval (encodeCompressedSecp k) 0) = decide (k % 2 = 1)) :
    3 ≤ 2 ^ d_bot * D_top ∧ (D_top ≤ 1 → 2 ≤ d_bot) := by
  have hQ : ∀ i : Fin c, ∃ Q : MvPolynomial (Fin 257) ℤ,
      Q.totalDegree ≤ 2 ^ d_bot ∧
      ∀ x : Cube 257, MvPolynomial.eval (fun j => boolToInt (x j)) Q = boolToInt ((bot i).eval x 0) := by
    intro i
    obtain ⟨Q, hd, hev⟩ := b2Circuit_exact_poly_deg_le_two_pow_depth (R := ℤ) (bot i)
    exact ⟨Q, hd.trans (Nat.pow_le_pow_right (by decide) (hbot i)), hev⟩
  choose Q hQdeg hQeval using hQ
  let R : MvPolynomial (Fin 257) ℤ := MvPolynomial.eval₂ MvPolynomial.C Q P
  have hRdeg : R.totalDegree ≤ 2 ^ d_bot * D_top :=
    (totalDegree_eval₂_C_le_mul Q P (2 ^ d_bot) hQdeg).trans (Nat.mul_le_mul_left _ hPdeg)
  have h3 : 3 ≤ R.totalDegree := by
    refine secp256k1_lsb_ptf_degree_ge_3 R θ fun k hk => ?_
    unfold evalPTF
    rw [eval_eval₂_C_eq]
    have hv : (fun i => MvPolynomial.eval (fun j => boolToInt (encodeCompressedSecp k j)) (Q i)) =
        fun i => boolToInt ((bot i).eval (encodeCompressedSecp k) 0) :=
      funext fun i => hQeval i (encodeCompressedSecp k)
    rw [hv]
    exact (hPeval _).trans (hcomp k hk)
  have hprod : 3 ≤ 2 ^ d_bot * D_top := h3.trans hRdeg
  refine ⟨hprod, fun htop => ?_⟩
  have hpow : 3 ≤ 2 ^ d_bot := by
    have : 2 ^ d_bot * D_top ≤ 2 ^ d_bot * 1 := Nat.mul_le_mul_left _ htop
    omega
  by_contra hlt
  have hle1 : d_bot ≤ 1 := by omega
  have hle2 : 2 ^ d_bot ≤ 2 := (Nat.pow_le_pow_right (by decide : 0 < 2) hle1).trans (by decide)
  omega

/-! ## Section 4: Superlinear Direct-Sum Back-Transfer Theorem & Concrete `GLV` / Batch Instantiations -/

/-! ### 4A. Constructive `m`-Fold Replication Compilers for `MCCircuit` and `BoolCircuit` -/

/-- Append an `MCProgram n g` on top of an existing `MCProgram p k`, binding the `n` inputs of the
second program to affine forms `inEnv : Fin n → MCAffine (p + k)`. -/
structure MCProgAppendAcc (p k n g : ℕ) : Type where
  prog : MCProgram p (k + g)
  env : Fin (n + g) → MCAffine (p + (k + g))

def mcProgramBind {p k n : ℕ} (base : MCProgram p k) (inEnv : Fin n → MCAffine (p + k)) :
    ∀ {g : ℕ}, MCProgram n g → MCProgAppendAcc p k n g
  | 0, .empty =>
      { prog := base
        env := inEnv }
  | g + 1, .gate prev line =>
      let acc := mcProgramBind base inEnv prev
      let newGate : MCGate p (k + g) := ⟨line.lhs.bind acc.env, line.rhs.bind acc.env⟩
      { prog := acc.prog.gate newGate
        env := Fin.snoc (fun i => (acc.env i).castSucc)
          (MCAffine.var (Fin.last (p + (k + g)))) }

private theorem mcProgramBind_sound {p k n : ℕ} (base : MCProgram p k)
    (inEnv : Fin n → MCAffine (p + k)) :
    ∀ {g : ℕ} (P : MCProgram n g) (x : Fin p → Bool),
      (∀ i : Fin (n + g),
        ((mcProgramBind base inEnv P).env i).eval ((mcProgramBind base inEnv P).prog.allWires x) =
          P.allWires (fun j => (inEnv j).eval (base.allWires x)) i) ∧
      (∀ w : Fin (p + k),
        (mcProgramBind base inEnv P).prog.allWires x ((w.castAdd g).cast (Nat.add_assoc p k g)) =
          base.allWires x w)
  | 0, .empty, x => by
      constructor
      · intro i; rfl
      · intro w
        have hw : (w.castAdd 0).cast (Nat.add_assoc p k 0) = w := Fin.ext rfl
        rw [mcProgramBind, hw]
  | g + 1, .gate prev line, x => by
      have ih := mcProgramBind_sound base inEnv prev x
      constructor
      · intro i
        cases i using Fin.lastCases with
        | last =>
            simp only [mcProgramBind, Fin.snoc_last, MCProgram.allWires, MCAffine.eval_var,
              MCAffine.eval_bind]
            refine (Fin.snoc_last (α := fun _ => Bool) _ _).trans ?_
            congr 1
            · congr 1; funext j; exact ih.1 j
            · congr 1; funext j; exact ih.1 j
        | cast i' =>
            simp only [mcProgramBind, Fin.snoc_castSucc, MCProgram.allWires, MCAffine.eval_castSucc]
            exact ih.1 i'
      · intro w
        have hcast : (w.castAdd (g + 1)).cast (Nat.add_assoc p k (g + 1)) =
            Fin.castSucc ((w.castAdd g).cast (Nat.add_assoc p k g)) := Fin.ext rfl
        rw [hcast]
        simp only [mcProgramBind, MCProgram.allWires, Fin.snoc_castSucc]
        exact ih.2 w

/-- Exact composition of `MCCircuit`s (`(C.comp pre).eval x = C.eval (pre.eval x)` with exact
`mcSize = pre.mcSize + C.mcSize`). -/
def MCCircuit.comp {p n m : ℕ} (C : MCCircuit n m) (pre : MCCircuit p n) : MCCircuit p m :=
  let acc := mcProgramBind pre.program pre.outputs C.program
  ⟨pre.mcSize + C.mcSize, acc.prog, fun j => (C.outputs j).bind acc.env⟩

theorem MCCircuit.eval_comp {p n m : ℕ} (C : MCCircuit n m) (pre : MCCircuit p n)
    (x : Fin p → Bool) :
    (C.comp pre).eval x = C.eval (pre.eval x) := by
  funext j
  unfold MCCircuit.comp MCCircuit.eval
  dsimp only
  rw [MCAffine.eval_bind]
  congr 1
  funext i
  exact (mcProgramBind_sound pre.program pre.outputs C.program x).1 i

theorem MCCircuit.mcSize_comp {p n m : ℕ} (C : MCCircuit n m) (pre : MCCircuit p n) :
    (C.comp pre).mcSize = pre.mcSize + C.mcSize := rfl

/-- Parallel output concatenation of two `MCCircuit`s sharing the same `p` primary inputs
(`mcSize = C₁.mcSize + C₂.mcSize`). -/
def MCCircuit.append {p m₁ m₂ : ℕ} (C₁ : MCCircuit p m₁) (C₂ : MCCircuit p m₂) :
    MCCircuit p (m₁ + m₂) :=
  let inEnv : Fin p → MCAffine (p + C₁.mcSize) := fun i => MCAffine.var (Fin.castAdd C₁.mcSize i)
  let acc := mcProgramBind C₁.program inEnv C₂.program
  let lift1 : MCAffine (p + C₁.mcSize) → MCAffine (p + (C₁.mcSize + C₂.mcSize)) :=
    fun a => a.bind fun w => MCAffine.var ((w.castAdd C₂.mcSize).cast (Nat.add_assoc p C₁.mcSize C₂.mcSize))
  ⟨C₁.mcSize + C₂.mcSize, acc.prog,
   Fin.addCases (fun j => lift1 (C₁.outputs j)) (fun j => (C₂.outputs j).bind acc.env)⟩

theorem MCCircuit.eval_append {p m₁ m₂ : ℕ} (C₁ : MCCircuit p m₁) (C₂ : MCCircuit p m₂)
    (x : Fin p → Bool) :
    (C₁.append C₂).eval x = Fin.append (C₁.eval x) (C₂.eval x) := by
  funext j
  let inEnv : Fin p → MCAffine (p + C₁.mcSize) := fun i => MCAffine.var (Fin.castAdd C₁.mcSize i)
  have hsound := mcProgramBind_sound C₁.program inEnv C₂.program x
  refine Fin.addCases
    (motive := fun j => (C₁.append C₂).eval x j = Fin.append (C₁.eval x) (C₂.eval x) j)
    (fun j₁ => by
      unfold MCCircuit.append MCCircuit.eval
      dsimp only
      rw [Fin.addCases_left, Fin.append_left, MCAffine.eval_bind]
      congr 1
      funext w
      rw [MCAffine.eval_var]
      exact hsound.2 w)
    (fun j₂ => by
      unfold MCCircuit.append MCCircuit.eval
      dsimp only
      rw [Fin.addCases_right, Fin.append_right, MCAffine.eval_bind]
      have hin : (fun i : Fin p => (inEnv i).eval (C₁.program.allWires x)) = x := by
        funext i
        simp only [inEnv, MCAffine.eval_var]
        exact C₁.program.allWires_input x i
      have harg : (fun i => ((mcProgramBind C₁.program inEnv C₂.program).env i).eval
            ((mcProgramBind C₁.program inEnv C₂.program).prog.allWires x)) =
          C₂.program.allWires x := by
        funext i
        rw [hsound.1 i, hin]
      rw [harg]) j

theorem MCCircuit.mcSize_append {p m₁ m₂ : ℕ} (C₁ : MCCircuit p m₁) (C₂ : MCCircuit p m₂) :
    (C₁.append C₂).mcSize = C₁.mcSize + C₂.mcSize := rfl

/-- Constructive `m`-fold replication compiler for `MCCircuit`: given a single-output solver
`C : MCCircuit n 1` and `m` reductions `pre : Fin m → MCCircuit p n`, builds an `m`-output
`MCCircuit p m` with exact multiplicative complexity `m * C.mcSize + ∑ j, (pre j).mcSize`! -/
def mcCircuit_replicate {p n : ℕ} (C : MCCircuit n 1) :
    ∀ (m : ℕ), (Fin m → MCCircuit p n) → MCCircuit p m
  | 0, _ => ⟨0, .empty, Fin.elim0⟩
  | m + 1, pre =>
      (mcCircuit_replicate C m (fun j => pre j.castSucc)).append (C.comp (pre (Fin.last m)))

theorem mcCircuit_replicate_eval {p n : ℕ} (C : MCCircuit n 1) :
    ∀ (m : ℕ) (pre : Fin m → MCCircuit p n) (x : Fin p → Bool) (j : Fin m),
      (mcCircuit_replicate C m pre).eval x j = C.eval ((pre j).eval x) 0
  | 0, _, _, j => Fin.elim0 j
  | m + 1, pre, x, j => by
      unfold mcCircuit_replicate
      rw [MCCircuit.eval_append]
      cases j using Fin.lastCases with
      | last =>
          change Fin.append _ _ (Fin.natAdd m (0 : Fin 1)) = _
          rw [Fin.append_right, MCCircuit.eval_comp]
      | cast j' =>
          change Fin.append _ _ (Fin.castAdd 1 j') = _
          rw [Fin.append_left]
          exact mcCircuit_replicate_eval C m (fun i => pre i.castSucc) x j'

theorem mcCircuit_replicate_mcSize {p n : ℕ} (C : MCCircuit n 1) :
    ∀ (m : ℕ) (pre : Fin m → MCCircuit p n),
      (mcCircuit_replicate C m pre).mcSize = m * C.mcSize + ∑ j : Fin m, (pre j).mcSize
  | 0, _ => by simp [mcCircuit_replicate]
  | m + 1, pre => by
      unfold mcCircuit_replicate
      rw [MCCircuit.mcSize_append, MCCircuit.mcSize_comp,
        mcCircuit_replicate_mcSize C m (fun j => pre j.castSucc), Fin.sum_univ_castSucc]
      ring

/-- Constructive `m`-fold replication compiler for `Cslib` `BoolCircuit`: given a single-output
solver `C : BoolCircuit n 1` and `m` reductions `pre : Fin m → BoolCircuit p n`, builds an
`m`-output `BoolCircuit p m` of exact gate count `m * C.size + ∑ j, (pre j).size`! -/
def boolCircuit_replicate {p n : ℕ} (C : BoolCircuit n 1) :
    ∀ (m : ℕ), (Fin m → BoolCircuit p n) → BoolCircuit p m
  | 0, _ => Circuit.wiring Boolean.signature Fin.elim0
  | m + 1, pre =>
      (boolCircuit_replicate C m (fun j => pre j.castSucc)).append (C.comp (pre (Fin.last m)))

theorem boolCircuit_replicate_eval {p n : ℕ} (C : BoolCircuit n 1) :
    ∀ (m : ℕ) (pre : Fin m → BoolCircuit p n) (x : Fin p → Bool) (j : Fin m),
      evalBool (boolCircuit_replicate C m pre) x j = evalBool C (evalBool (pre j) x) 0
  | 0, _, _, j => Fin.elim0 j
  | m + 1, pre, x, j => by
      unfold boolCircuit_replicate evalBool
      rw [Circuit.eval_append]
      cases j using Fin.lastCases with
      | last =>
          change Fin.append _ _ (Fin.natAdd m (0 : Fin 1)) = _
          rw [Fin.append_right, Circuit.eval_comp]
      | cast j' =>
          change Fin.append _ _ (Fin.castAdd 1 j') = _
          rw [Fin.append_left]
          exact boolCircuit_replicate_eval C m (fun i => pre i.castSucc) x j'

theorem boolCircuit_replicate_size {p n : ℕ} (C : BoolCircuit n 1) :
    ∀ (m : ℕ) (pre : Fin m → BoolCircuit p n),
      (boolCircuit_replicate C m pre).size = m * C.size + ∑ j : Fin m, (pre j).size
  | 0, _ => by simp [boolCircuit_replicate]
  | m + 1, pre => by
      unfold boolCircuit_replicate
      rw [Circuit.size_append, Circuit.size_comp,
        boolCircuit_replicate_size C m (fun j => pre j.castSucc), Fin.sum_univ_castSucc]
      ring

/-! ### 4B. Exact Direct-Sum Back-Transfer Laws & Linear Dilution vs. Superlinear Lift Dichotomy -/

/-- Exact natural-number direct-sum back-transfer (floor & sharp ceiling forms):
`S_m ≤ m * S₁ + O_m` forces `(S_m - O_m) / m ≤ S₁` and `(S_m - O_m + (m - 1)) / m ≤ S₁`. -/
theorem direct_sum_back_transfer_nat {m S₁ O_m S_m : ℕ} (hm : 0 < m)
    (h : S_m ≤ m * S₁ + O_m) :
    (S_m - O_m) / m ≤ S₁ ∧ (S_m - O_m + (m - 1)) / m ≤ S₁ := by
  have hsub : S_m - O_m ≤ m * S₁ := by omega
  have h1 : (S_m - O_m) / m ≤ S₁ := by
    rw [Nat.div_le_iff_le_mul_add_pred hm]; omega
  have h2 : (S_m - O_m + (m - 1)) / m ≤ S₁ := by
    rw [Nat.div_le_iff_le_mul_add_pred hm]; omega
  exact ⟨h1, h2⟩

/-- Exact real-valued direct-sum back-transfer:
`S_m ≤ m * S₁ + O_m` (`0 < m`) forces `(S_m - O_m) / m ≤ S₁`. -/
theorem direct_sum_back_transfer_real {m : ℕ} (hm : 0 < m) {S₁ O_m S_m : ℝ}
    (h : S_m ≤ (m : ℝ) * S₁ + O_m) :
    (S_m - O_m) / (m : ℝ) ≤ S₁ := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_le_iff₀ hmR]
  linarith

/-- Circuit-level direct-sum back-transfer for `MCCircuit`. -/
theorem mcCircuit_direct_sum_back_transfer {p n m S_m : ℕ} (hm : 0 < m)
    (C : MCCircuit n 1) (pre : Fin m → MCCircuit p n)
    (hFloor : ∀ C_m : MCCircuit p m,
      (∀ x j, C_m.eval x j = C.eval ((pre j).eval x) 0) → S_m ≤ C_m.mcSize) :
    (S_m - ∑ j : Fin m, (pre j).mcSize) / m ≤ C.mcSize ∧
    (S_m - ∑ j : Fin m, (pre j).mcSize + (m - 1)) / m ≤ C.mcSize := by
  have hge := hFloor (mcCircuit_replicate C m pre) (mcCircuit_replicate_eval C m pre)
  rw [mcCircuit_replicate_mcSize] at hge
  exact direct_sum_back_transfer_nat hm hge

/-- Circuit-level direct-sum back-transfer for `Cslib` `BoolCircuit`. -/
theorem boolCircuit_direct_sum_back_transfer {p n m S_m : ℕ} (hm : 0 < m)
    (C : BoolCircuit n 1) (pre : Fin m → BoolCircuit p n)
    (hFloor : ∀ C_m : BoolCircuit p m,
      (∀ x j, evalBool C_m x j = evalBool C (evalBool (pre j) x) 0) → S_m ≤ C_m.size) :
    (S_m - ∑ j : Fin m, (pre j).size) / m ≤ C.size ∧
    (S_m - ∑ j : Fin m, (pre j).size + (m - 1)) / m ≤ C.size := by
  have hge := hFloor (boolCircuit_replicate C m pre) (boolCircuit_replicate_eval C m pre)
  rw [boolCircuit_replicate_size] at hge
  exact direct_sum_back_transfer_nat hm hge

/-- **Linear `÷ m` Dilution Barrier (`linear_direct_sum_dilution_barrier`):**
If a multi-output lower bound grows at most linearly (`S_m ≤ c * m + O_m`, or `S_m ≤ c * m` with
`0 ≤ O_m`), then direct-sum back-transfer can NEVER exceed the constant `c` — even as `m → ∞`! -/
theorem linear_direct_sum_dilution_barrier {m : ℕ} (hm : 0 < m) {c O_m S_m : ℝ}
    (hlin : S_m ≤ c * (m : ℝ) + O_m) :
    (S_m - O_m) / (m : ℝ) ≤ c := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_le_iff₀ hmR]
  linarith

/-- **Superlinear Back-Transfer Lift (`superlinear_back_transfer_lift`):**
Whenever a multi-output floor exceeds linear by factor `g m` (`m * g m + O_m ≤ S_m`), back-transfer
cancels the `÷ m` dilution cleanly and lifts **`g m ≤ S₁`**! -/
theorem superlinear_back_transfer_lift {m : ℕ} (hm : 0 < m) {S₁ O_m S_m g_m : ℝ}
    (hsup : (m : ℝ) * g_m + O_m ≤ S_m) (hrep : S_m ≤ (m : ℝ) * S₁ + O_m) :
    g_m ≤ S₁ := by
  have h1 := direct_sum_back_transfer_real hm hrep
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2 : g_m ≤ (S_m - O_m) / (m : ℝ) := by
    rw [le_div_iff₀ hmR]; linarith
  exact h2.trans h1

/-- **Asymptotic Unbounded Superlinear Threshold Criterion (`superlinear_back_transfer_unbounded`):**
If `g : ℕ → ℝ` tends to `+∞` (`Filter.Tendsto g Filter.atTop Filter.atTop`), then for EVERY target
single-circuit bound `B : ℝ` there exists a batch size `M : ℕ` such that for ALL `m ≥ M`, any
single-circuit cost `S₁` witnessing `m * g m + O_m m ≤ S_m m ≤ m * S₁ + O_m m` is forced to
satisfy **`B ≤ S₁`**! -/
theorem superlinear_back_transfer_unbounded {g : ℕ → ℝ}
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) (B : ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ m ≥ M, ∀ S₁ O_m S_m : ℝ,
      (m : ℝ) * g m + O_m ≤ S_m → S_m ≤ (m : ℝ) * S₁ + O_m → B ≤ S₁ := by
  rw [Filter.tendsto_atTop_atTop] at hg
  obtain ⟨M₀, hM₀⟩ := hg B
  refine ⟨max M₀ 1, by omega, fun m hm S₁ O_m S_m hsup hrep => ?_⟩
  have hB : B ≤ g m := hM₀ m (le_trans (le_max_left M₀ 1) hm)
  have hmpos : 0 < m := lt_of_lt_of_le (by omega : 0 < max M₀ 1) hm
  exact hB.trans (superlinear_back_transfer_lift hmpos hsup hrep)

/-! ### 4C. Concrete Instantiations: `BatchCurveTensorFloor` (`N · c √(log N)`) & `EquivariantCutFloor` (`GLV`, `m = 3`) -/

/-- **Concrete Superlinear Batch-Routing Back-Transfer (`batch_varbase_hadamard_back_transfer`):**
Wired directly into `BatchCurveTensorFloor.secp256k1_batch_varbase_smul_trivalentNet_hadamard_floor`:
1. For any `2^h`-point `secp256k1` batch variable-base scalar-mul trivalent bit-network assembled
   from `2^h` copies of a single-point widget of volume `V₁` plus overhead `O_h`
   (`netVolume net ≤ 2^h * V₁ + O_h`), back-transfer yields
   **`c * √(h * log 2) - O_h / 2^h ≤ V₁`**!
2. For ANY `c > 0` and ANY amortized overhead cap `K : ℝ`, the per-instance Hadamard factor
   `h ↦ c * √(h * log 2) - K` tends to `+∞`, beating `÷ N` dilution unconditionally! -/
theorem batch_varbase_hadamard_back_transfer {K_ring : Type*} {extCount h : ℕ}
    (hh : h ≤ 120)
    (net : BitTensorGauge.TrivalentBitNet K_ring extCount)
    (M : BitTensorGauge.FiniteMetric (Fin net.vertices.length))
    (inTerm outTerm : Fin (2 ^ h) → Fin net.vertices.length)
    (Ps : Fin (2 ^ h) → Secp256k1.Subgroup) (hPs : ∀ i, Ps i ≠ 0)
    (hsup : SupportsSecpVarbaseRouting (trivalentNetEdges net) inTerm outTerm Ps)
    (c : ℝ)
    (hEdgeAvg : ∑ w : Fin net.intCount,
      M.dist (trivalentNetEdges net w).1 (trivalentNetEdges net w).2 ≤ (net.intCount : ℝ))
    (hHadamard : ((2 ^ h : ℕ) : ℝ) * (c * Real.sqrt (Real.log ((2 ^ h : ℕ) : ℝ))) ≤
      ∑ π : Equiv.Perm (Fin (2 ^ h)), uniformPermDist (2 ^ h) π *
        (∑ i : Fin (2 ^ h), M.dist (inTerm i) (outTerm (π i))))
    {V₁ O_h : ℝ}
    (hdecomp : (BitTensorGauge.netVolume net : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * V₁ + O_h) :
    c * Real.sqrt ((h : ℝ) * Real.log 2) - O_h / ((2 ^ h : ℕ) : ℝ) ≤ V₁ := by
  have hfloor := secp256k1_batch_varbase_smul_trivalentNet_hadamard_floor hh net M inTerm outTerm
    Ps hPs hsup c hEdgeAvg hHadamard
  have hlog : Real.log ((2 ^ h : ℕ) : ℝ) = (h : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog] at hfloor
  have hNpos : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hbt := direct_sum_back_transfer_real (by positivity : 0 < 2 ^ h) (hfloor.trans hdecomp)
  have hrew : (((2 ^ h : ℕ) : ℝ) * (c * Real.sqrt ((h : ℝ) * Real.log 2)) - O_h) / ((2 ^ h : ℕ) : ℝ) =
      c * Real.sqrt ((h : ℝ) * Real.log 2) - O_h / ((2 ^ h : ℕ) : ℝ) := by
    rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hNpos)]
  rwa [hrew] at hbt

/-- Unbounded growth of the per-instance Hadamard factor `h ↦ c * √(h * log 2) - K` (`c > 0`):
certifies that superlinear batch routing genuinely escapes `÷ N` dilution! -/
theorem batch_hadamard_per_instance_tendsto_atTop {c : ℝ} (hc : 0 < c) (K : ℝ) :
    Filter.Tendsto (fun h : ℕ => c * Real.sqrt ((h : ℝ) * Real.log 2) - K)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let T : ℝ := max ((B + K) / c) 0
  obtain ⟨H, hH⟩ := exists_nat_gt (T ^ 2 / Real.log 2)
  refine ⟨H, fun h hh => ?_⟩
  have hTsq : T ^ 2 ≤ (h : ℝ) * Real.log 2 := by
    have h1 : T ^ 2 / Real.log 2 < (h : ℝ) := lt_of_lt_of_le hH (Nat.cast_le.mpr hh)
    exact (div_lt_iff₀ hlog2).mp h1 |>.le
  have hsqrt : T ≤ Real.sqrt ((h : ℝ) * Real.log 2) := by
    have hT0 : 0 ≤ T := le_max_right _ 0
    rw [← Real.sqrt_sq hT0]
    exact Real.sqrt_le_sqrt hTsq
  have hB : (B + K) / c ≤ Real.sqrt ((h : ℝ) * Real.log 2) :=
    (le_max_left _ 0).trans hsqrt
  have hmul : B + K ≤ c * Real.sqrt ((h : ℝ) * Real.log 2) := by
    have := mul_le_mul_of_nonneg_left hB hc.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at this
  linarith

/-- **Concrete `EquivariantCutFloor` GLV 3-Output Back-Transfer & Exact Dilution Threshold
(`glv_triple_back_transfer_exact_threshold`):**
Instantiates Pillar 4 directly on `EquivariantCutFloor.glvTripleOverhead = 8,537,088 < 2 ^ 24`:
1. Exact numerical ceiling transfer: any `S₃` gate floor on the 3-output GLV triple map
   `P ↦ ![f P, f (φ P), f (φ² P)]` lifts back to **`(S₃ - 8537088 + 2) / 3 ≤ C.size`**!
2. Exact strict-improvement threshold: `S₃` beats a target single-bit floor `S₁` (forcing
   `S₁ < C.size`) IF `3 * S₁ + 8537088 < S₃` (`3 * S₁ + glvTripleOverhead < S₃`), whereas any
   `S₃ ≤ 3 * S₁ + 8537088` is strictly diluted to `(S₃ - 8537088 + 2) / 3 ≤ S₁` by `÷ 3`! -/
theorem glv_triple_back_transfer_exact_threshold
    (f : Secp256k1.Subgroup → Bool) (S₁ S₃ : ℕ) :
    glvTripleOverhead = 8537088 ∧
    ((∀ C₃ : BoolCircuit 513 3,
      (∀ P : Secp256k1.Subgroup,
        evalBool C₃ (encodeSecpPoint P) = ![f P, f (GLVGenericVise.glvEndo P), f (GLVGenericVise.glvEndo (GLVGenericVise.glvEndo P))]) →
      S₃ ≤ C₃.size) →
      ∀ C : BoolCircuit 513 1,
        (∀ P : Secp256k1.Subgroup, evalBool C (encodeSecpPoint P) 0 = f P) →
        (S₃ - 8537088 + 2) / 3 ≤ C.size ∧ (3 * S₁ + 8537088 < S₃ → S₁ < C.size)) ∧
    (S₃ ≤ 3 * S₁ + 8537088 → (S₃ - 8537088 + 2) / 3 ≤ S₁) := by
  refine ⟨glvTripleOverhead_eq, ?_, fun hle => by omega⟩
  intro hFloor C hC
  obtain ⟨C₃, hsz, hev⟩ := secp256k1_glv_triple_circuit_from_single_bit f C hC
  have hge := hFloor C₃ hev
  rw [glvTripleOverhead_eq] at hsz
  have hbound : S₃ ≤ 3 * C.size + 8537088 := hge.trans hsz
  have h2 := (direct_sum_back_transfer_nat (by decide : 0 < 3) hbound).2
  rw [show (3 : ℕ) - 1 = 2 from rfl] at h2
  exact ⟨h2, fun hgt => by omega⟩

private theorem glv_triple_mc_from_single_bit_gen
    (phiC phiSqC : BoolCircuit 513 513) (B : ℕ)
    (hsz1 : phiC.size ≤ B) (hsz2 : phiSqC.size ≤ B)
    (hev1 : ∀ P : Secp256k1.Subgroup, evalBool phiC (encodeSecpPoint P) = encodeSecpPoint (GLVGenericVise.glvEndo P))
    (hev2 : ∀ P : Secp256k1.Subgroup,
      evalBool phiSqC (encodeSecpPoint P) = encodeSecpPoint (GLVGenericVise.glvEndo (GLVGenericVise.glvEndo P)))
    (f : Secp256k1.Subgroup → Bool) (C : MCCircuit 513 1)
    (hC : ∀ P : Secp256k1.Subgroup, C.eval (encodeSecpPoint P) 0 = f P) :
    ∃ C₃ : MCCircuit 513 3,
      C₃.mcSize ≤ 3 * C.mcSize + 2 * B ∧
      ∀ P : Secp256k1.Subgroup,
        C₃.eval (encodeSecpPoint P) =
          ![f P, f (GLVGenericVise.glvEndo P), f (GLVGenericVise.glvEndo (GLVGenericVise.glvEndo P))] := by
  let idMC : MCCircuit 513 513 := ⟨0, .empty, fun i => MCAffine.var i⟩
  let phiMC : MCCircuit 513 513 := boolCircuit_to_mcCircuit phiC
  let phiSqMC : MCCircuit 513 513 := boolCircuit_to_mcCircuit phiSqC
  let pre : Fin 3 → MCCircuit 513 513 := ![idMC, phiMC, phiSqMC]
  let C₃ : MCCircuit 513 3 := mcCircuit_replicate C 3 pre
  refine ⟨C₃, ?_, fun P => ?_⟩
  · rw [mcCircuit_replicate_mcSize, Fin.sum_univ_three]
    have h0 : (pre 0).mcSize = 0 := rfl
    have h1 : (pre 1).mcSize ≤ B :=
      (boolCircuit_to_mcCircuit_mcSize_le phiC).trans hsz1
    have h2 : (pre 2).mcSize ≤ B :=
      (boolCircuit_to_mcCircuit_mcSize_le phiSqC).trans hsz2
    omega
  · funext j
    rw [mcCircuit_replicate_eval]
    fin_cases j
    · have hid : idMC.eval (encodeSecpPoint P) = encodeSecpPoint P := by
        funext i; simp [idMC, MCCircuit.eval, MCProgram.allWires]
      simpa [pre, hid] using hC P
    · have hphi : phiMC.eval (encodeSecpPoint P) = encodeSecpPoint (GLVGenericVise.glvEndo P) := by
        rw [boolCircuit_to_mcCircuit_eval, hev1]
      simpa [pre, hphi] using hC (GLVGenericVise.glvEndo P)
    · have hphi2 : phiSqMC.eval (encodeSecpPoint P) =
          encodeSecpPoint (GLVGenericVise.glvEndo (GLVGenericVise.glvEndo P)) := by
        rw [boolCircuit_to_mcCircuit_eval, hev2]
      simpa [pre, hphi2] using hC (GLVGenericVise.glvEndo (GLVGenericVise.glvEndo P))

/-- **Constructive GLV 3-Output `MCCircuit` Coupling & Back-Transfer
(`secp256k1_glv_triple_mc_from_single_bit`):**
Compiling `EquivariantCutFloor.glvPhiCircuit` and `glvPhiSqCircuit` through `boolCircuit_to_mcCircuit`
maps ANY single-bit `MCCircuit 513 1` computing `f : Secp256k1.Subgroup → Bool` to a 3-output
`MCCircuit 513 3` computing `P ↦ ![f P, f (φ P), f (φ² P)]` with multiplicative complexity
`≤ 3 * C.mcSize + glvTripleOverhead` (`glvTripleOverhead = 8,537,088 < 2 ^ 24`), yielding the exact
same `(S₃ - 8537088 + 2) / 3 ≤ C.mcSize` back-transfer law in the free-`XOR` `MC` model! -/
theorem secp256k1_glv_triple_mc_from_single_bit
    (f : Secp256k1.Subgroup → Bool) (C : MCCircuit 513 1)
    (hC : ∀ P : Secp256k1.Subgroup, C.eval (encodeSecpPoint P) 0 = f P) :
    ∃ C₃ : MCCircuit 513 3,
      C₃.mcSize ≤ 3 * C.mcSize + glvTripleOverhead ∧
      ∀ P : Secp256k1.Subgroup,
        C₃.eval (encodeSecpPoint P) =
          ![f P, f (GLVGenericVise.glvEndo P), f (GLVGenericVise.glvEndo (GLVGenericVise.glvEndo P))] :=
  glv_triple_mc_from_single_bit_gen glvPhiCircuit glvPhiSqCircuit glvPhiBudget
    glvPhiCircuit_size_le glvPhiSqCircuit_size_le glvPhiCircuit_eval glvPhiSqCircuit_eval f C hC

theorem secp256k1_glv_triple_mc_back_transfer
    (f : Secp256k1.Subgroup → Bool) (S₃ : ℕ)
    (hFloor : ∀ C₃ : MCCircuit 513 3,
      (∀ P : Secp256k1.Subgroup,
        C₃.eval (encodeSecpPoint P) =
          ![f P, f (GLVGenericVise.glvEndo P), f (GLVGenericVise.glvEndo (GLVGenericVise.glvEndo P))]) →
      S₃ ≤ C₃.mcSize)
    (C : MCCircuit 513 1)
    (hC : ∀ P : Secp256k1.Subgroup, C.eval (encodeSecpPoint P) 0 = f P) :
    (S₃ - glvTripleOverhead + 2) / 3 ≤ C.mcSize := by
  obtain ⟨C₃, hsz, hev⟩ := secp256k1_glv_triple_mc_from_single_bit f C hC
  have h2 := (direct_sum_back_transfer_nat (by decide : 0 < 3) ((hFloor C₃ hev).trans hsz)).2
  rw [show (3 : ℕ) - 1 = 2 from rfl] at h2
  exact h2

end RhoFloor.LayerSliceMCFloor

