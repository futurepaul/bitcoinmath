module

public import RhoFloor.AC0Floor
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Razborov–Smolensky Exponential Lower Bounds for `AC⁰[q]` Circuits

This module marches our shallow-circuit lower-bound machinery one full algebraic ring deeper beyond
`AC⁰` (`RhoFloor.AC0Floor`), proving **Razborov–Smolensky's unconditional exponential lower bounds**
for constant-depth unbounded-fan-in Boolean circuits augmented with **`MOD_q` counting gates** for
every prime `q`:

1. **Layered-DAG `AC⁰[q]` Circuit Model (`ModGateKind`, `AC0ModLayer`, `AC0ModDAG`,
   `AC0ModCircuit`, `modRFn`, `modRFn_two_eq_parityFn`):**
   * Formalizes genuine layered-DAG circuits of depth `d` with arbitrary fan-out across layers and
     unbounded fan-in `OR`, `AND`, and `MOD_q` gates (`modGate` outputs `true` iff the count of
     `true` input wires is nonzero modulo `q`; for `q = 2` this is unbounded-fan-in `XOR`/Parity).
   * Defines `modRFn r n` and proves `modRFn 2 n x = parityFn n x`.

2. **Razborov–Smolensky Probabilistic Polynomial Approximation over ANY Prime Field `ZMod q`
   (`ac0mod_poly_approx`):**
   * For every prime `q`, every depth-`d` `AC⁰[q]` circuit `C` on `n` bits of total gate count `S`,
     and every error parameter `r ≥ 1`, constructs an explicit randomized polynomial family over
     `MvPolynomial (Fin n) (ZMod q)` (exact degree-`(q - 1)` Fermat lift on `MOD_q` gates,
     `r`-independent random linear combinations on `OR`/`AND` gates with exact `ℕ` bijection error
     counting `q ^ r * |BadGate| ≤ |GateSeed|`).
   * By exact `ℕ` layer-by-layer union bound and double-counting pigeonhole over `Seed × {0, 1}^n`,
     proves there exists a deterministic polynomial `P : MvPolynomial (Fin n) (ZMod q)` with:
     1. `P.totalDegree ≤ (r * (q - 1)) ^ d`, and
     2. `q ^ r * |{x | P(x) ≠ C(x)}| ≤ C.size * 2 ^ n`.

3. **General Smolensky Bridge, Central Binomial Bound, and Exponential Circuit Lower Bounds
   (`ac0mod_floor_of_poly_inapprox`, `smolensky_card_le`, `parity_approx_not_in_AC0Mod`,
   `parity_not_in_AC0Mod`, `GF4`, `zmod2ToGF4`, `mod3_approx_not_in_AC0Xor`, `mod3_not_in_AC0Xor`):**
   * Exposes the general bridge `ac0mod_floor_of_poly_inapprox` turning low-degree `ZMod q`
     inapproximability into exponential `AC⁰[q]` circuit size floors.
   * Proves the pure-`ℕ` central binomial bound `((2 * m).choose m) ^ 2 * (3 * m + 1) ≤ 4 ^ (2 * m)`
     and hence `4 * ∑ k ≤ n / 2 + D, n.choose k < 3 * 2 ^ n` whenever `16 * (D + 1) ^ 2 < n`.
   * Proves the unified Smolensky linear-algebra rank bound `smolensky_card_le` over ANY field `K`
     and ANY two distinct nonzero points `u₀, u₁ ∈ K`.
   * **Parity ∉ `AC⁰[q]` (every odd prime `q`):** Whenever `16 * ((r * (q - 1)) ^ d + 1) ^ 2 < n`,
     every depth-`d` `AC⁰[q]` circuit computing `Parity n` (or even agreeing on `≥ 7/8` of inputs)
     satisfies **`q ^ r ≤ 8 * C.size`** (`2 ^ Ω(n ^ (1 / (2 * d)))`).
   * **`MOD_3` ∉ `AC⁰[2]` (circuits WITH unbounded `XOR` gates!):** Constructs the explicit
     4-element field `GF4` (`𝔽_2[ω]` with `ω² + ω + 1 = 0`) and `zmod2ToGF4 : ZMod 2 →+* GF4`,
     lifts any `ZMod 2` approximator of `modRFn 3 (n + 1)` to a `GF4` polynomial matching
     `∏_{i=1}^n y_i` (`y_i ∈ {1, ω}`), and proves that whenever `16 * (r ^ d + 1) ^ 2 < n`,
     every depth-`d` `AC⁰[2]` circuit computing `modRFn 3 (n + 1)` (or even agreeing on `≥ 15/16`
     of inputs) satisfies **`2 ^ r ≤ 16 * C.size`** (`2 ^ Ω(n ^ (1 / (2 * d)))`).
-/

@[expose] public section

namespace RhoFloor.AC0ModFloor

open RhoFloor.AC0Floor

/-! ## 1. Layered-DAG `AC⁰[q]` Circuit Model & `MOD_r` Boolean Functions -/

/-- Gate kind in an `AC⁰[q]` circuit: unbounded-fan-in `OR`, `AND`, or `MOD_q`. -/
inductive ModGateKind : Type where
  | orGate : ModGateKind
  | andGate : ModGateKind
  | modGate : ModGateKind
deriving DecidableEq

/-- A single layer of unbounded-fan-in `OR`/`AND`/`MOD_q` gates over `prevWires` input wires. -/
structure AC0ModLayer (prevWires numGates : ℕ) where
  kind : Fin numGates → ModGateKind
  inputs : Fin numGates → List (Fin prevWires)

/-- Evaluate one `AC0ModLayer` for modulus `q` given the previous layer's wire values.
A `modGate` outputs `true` iff the count of `true` input wires is nonzero modulo `q`
(for `q = 2` this is exact unbounded-fan-in `XOR`/Parity). -/
def AC0ModLayer.eval (q : ℕ) {prevWires numGates : ℕ} (L : AC0ModLayer prevWires numGates)
    (prev : Fin prevWires → Bool) (g : Fin numGates) : Bool :=
  match L.kind g with
  | .orGate => (L.inputs g).any prev
  | .andGate => (L.inputs g).all prev
  | .modGate => decide (((L.inputs g).countP fun w => prev w) % q ≠ 0)

/-- **Layered-DAG `AC⁰[q]` Circuit** of depth `d` and modulus `q` on `n` Boolean inputs:
layer `0` supplies all `2 * n + 2` literals and constants (`x_i`, `¬x_i`, `false`, `true`);
layers `1, ..., d` are arbitrary unbounded-fan-in `OR`/`AND`/`MOD_q` DAG layers with arbitrary
fan-out across layers. -/
inductive AC0ModDAG (n : ℕ) : ℕ → ℕ → ℕ → Type where
  /-- Base layer (depth `0`): the `2 * n + 2` input literals and Boolean constants. -/
  | base {q : ℕ} : AC0ModDAG n 0 q (2 * n + 2)
  /-- Add one unbounded-fan-in `OR`/`AND`/`MOD_q` layer of `m` gates above a depth-`d` DAG. -/
  | layer {d q w m : ℕ} (prev : AC0ModDAG n d q w) (L : AC0ModLayer w m) :
      AC0ModDAG n (d + 1) q m

/-- A complete depth-`d` `AC⁰[q]` circuit on `n` bits is an `AC0ModDAG n d q 1` (single output). -/
abbrev AC0ModCircuit (n d q : ℕ) := AC0ModDAG n d q 1

/-- Total number of `OR`/`AND`/`MOD_q` gates in an `AC0ModDAG` (layers `1..d`). -/
def AC0ModDAG.size {n d q w : ℕ} : AC0ModDAG n d q w → ℕ
  | .base => 0
  | .layer (m := m) prev _ => prev.size + m

/-- Evaluate wire `i` of an `AC0ModDAG` on input `x : Fin n → Bool`. -/
def AC0ModDAG.evalWire {n : ℕ} (x : Fin n → Bool) :
    ∀ {d q w : ℕ}, AC0ModDAG n d q w → Fin w → Bool
  | 0, _, _, .base, i =>
      if h1 : i.val < n then x ⟨i.val, h1⟩
      else if h2 : i.val < 2 * n then !(x ⟨i.val - n, by omega⟩)
      else if i.val = 2 * n then false
      else true
  | _ + 1, q, _, .layer prev L, g => L.eval q (prev.evalWire x) g

/-- Evaluate a complete `AC0ModCircuit n d q` on input `x : Fin n → Bool`. -/
def AC0ModCircuit.eval {n d q : ℕ} (C : AC0ModCircuit n d q) (x : Fin n → Bool) : Bool :=
  C.evalWire x 0

/-- The `n`-bit `MOD_r` Boolean function: outputs `true` iff the Hamming weight of `x` is
nonzero modulo `r`. -/
def modRFn (r n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (((List.finRange n).countP fun i => x i) % r ≠ 0)

/-- `modRFn 2` coincides identically with `RhoFloor.AC0Floor.parityFn`. -/
theorem modRFn_two_eq_parityFn (n : ℕ) (x : Fin n → Bool) :
    modRFn 2 n x = parityFn n x := by
  unfold modRFn parityFn
  suffices h : ∀ (l : List (Fin n)) (acc : Bool),
      l.foldl (fun a i => xor a (x i)) acc = xor acc (decide ((l.countP fun i => x i) % 2 ≠ 0)) by
    simpa using (h (List.finRange n) false).symm
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a rest ih =>
      intro acc
      simp only [List.foldl_cons, List.countP_cons]
      rw [ih]
      cases hxa : x a
      · simp
      · simp only [↓reduceIte]
        have hmod : decide ((rest.countP (fun i => x i) + 1) % 2 ≠ 0) =
            !(decide ((rest.countP (fun i => x i)) % 2 ≠ 0)) := by
          cases h : (rest.countP fun i => x i) % 2 with
          | zero => simp [Nat.add_mod, h]
          | succ k =>
              have hk : k = 0 := by omega
              subst hk
              simp [Nat.add_mod, h]
        rw [hmod]
        cases acc <;> cases decide ((rest.countP fun i => x i) % 2 ≠ 0) <;> rfl

/-- Embed `Bool` into `ZMod q` via `false ↦ 0`, `true ↦ 1`. -/
def boolToZMod {q : ℕ} (b : Bool) : ZMod q :=
  if b then 1 else 0

/-! ## 2. Polynomial Degree & List-Counting Helpers -/

private theorem totalDegree_finset_sum_le {R σ ι : Type*} [CommSemiring R]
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

private theorem totalDegree_eval₂_C_le {R S σ τ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (g : σ → MvPolynomial τ S) (P : MvPolynomial σ R)
    (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (MvPolynomial.eval₂ (MvPolynomial.C.comp φ) g P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [MvPolynomial.eval₂_sum]
  refine totalDegree_finset_sum_le P.support _ P.totalDegree fun d hd => ?_
  rw [MvPolynomial.eval₂_monomial]
  simp only [RingHom.comp_apply]
  have hprod_le : (d.prod fun i k => g i ^ k).totalDegree ≤ d.sum fun _ k => k := by
    rw [Finsupp.prod, Finsupp.sum]
    refine le_trans (MvPolynomial.totalDegree_finsetProd d.support fun i => g i ^ d i) ?_
    refine Finset.sum_le_sum fun i _ => ?_
    calc (g i ^ d i).totalDegree ≤ d i * (g i).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ d i * 1 := Nat.mul_le_mul_left _ (hg i)
      _ = d i := Nat.mul_one _
  calc (MvPolynomial.C (φ (P.coeff d)) * d.prod fun i k => g i ^ k).totalDegree
      ≤ (MvPolynomial.C (φ (P.coeff d))).totalDegree +
          (d.prod fun i k => g i ^ k).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ = (d.prod fun i k => g i ^ k).totalDegree := by simp
    _ ≤ d.sum fun _ k => k := hprod_le
    _ ≤ P.totalDegree := by
        unfold MvPolynomial.totalDegree
        exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hd

private theorem list_countP_eq_sum_fin {α : Type*} (ws : List α) (p : α → Bool) :
    ws.countP p = ∑ idx : Fin ws.length, if p (ws.get idx) then 1 else 0 := by
  induction ws with
  | nil => simp
  | cons a rest ih =>
      rw [List.countP_cons]
      change rest.countP p + (if p a = true then 1 else 0) =
        ∑ idx : Fin (rest.length + 1), if p ((a :: rest).get idx) then 1 else 0
      rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
        Fin.val_zero, Fin.val_succ]
      have ih' : rest.countP p = ∑ idx : Fin rest.length, if p rest[idx.val] then 1 else 0 := by
        simpa [List.get_eq_getElem] using ih
      rw [ih']
      exact Nat.add_comm _ _

private theorem finRange_countP_eq_sum {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = ∑ i : Fin n, if p i then 1 else 0 := by
  rw [list_countP_eq_sum_fin]
  refine Fintype.sum_equiv (finCongr (List.length_finRange)) _ _ fun idx => ?_
  simp [List.get_eq_getElem]

private theorem list_any_eq_true_iff_fin {α : Type*} (ws : List α) (p : α → Bool) :
    ws.any p = true ↔ ∃ idx : Fin ws.length, p (ws.get idx) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hpa⟩
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨idx, hpa⟩
  · rintro ⟨idx, h⟩
    exact ⟨ws.get idx, List.get_mem ws idx, h⟩

private theorem list_all_eq_false_iff_fin {α : Type*} (ws : List α) (p : α → Bool) :
    ws.all p = false ↔ ∃ idx : Fin ws.length, p (ws.get idx) = false := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have hall : ws.all p = true := by
      rw [List.all_eq_true]
      intro a ha
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp ha
      cases hpi : p (ws.get idx)
      · exact absurd hpi (hno idx)
      · rfl
    rw [hall] at h
    cases h
  · rintro ⟨idx, h⟩
    by_contra hne
    have hall : ws.all p = true := by cases h1 : ws.all p <;> simp_all
    rw [List.all_eq_true] at hall
    have := hall (ws.get idx) (List.get_mem ws idx)
    rw [h] at this
    cases this

/-! ## 3. Step 1 — Razborov–Smolensky Probabilistic Polynomial Approximation (`ac0mod_poly_approx`) -/

/-- Random seed for a single gate of fan-in `fanIn`: `r` vectors in `(ZMod q) ^ fanIn`. -/
private abbrev GateSeed (q r fanIn : ℕ) : Type :=
  Fin r → Fin fanIn → ZMod q

/-- Random seed for a full layer `L`. -/
private abbrev LayerSeed {prevW numGates : ℕ} (L : AC0ModLayer prevW numGates) (q r : ℕ) : Type :=
  ∀ g : Fin numGates, GateSeed q r (L.inputs g).length

/-- Random seed for an entire `AC0ModDAG`, accumulated inductively layer-by-layer. -/
@[reducible] private def DAGSeed {n d q w : ℕ} : AC0ModDAG n d q w → ℕ → Type
  | .base, _ => PUnit
  | .layer prev L, r => DAGSeed prev r × LayerSeed L q r

@[instance_reducible]
private noncomputable def dagSeedFintype {n d q w : ℕ} (r : ℕ) :
    (C : AC0ModDAG n d q w) → [NeZero q] → Fintype (DAGSeed C r)
  | .base, _ => inferInstanceAs (Fintype PUnit)
  | .layer prev L, _ =>
      letI : Fintype (DAGSeed prev r) := dagSeedFintype r prev
      inferInstanceAs (Fintype (DAGSeed prev r × LayerSeed L _ r))

private noncomputable instance instFintypeDAGSeed {n d q w : ℕ} [NeZero q] (r : ℕ)
    (C : AC0ModDAG n d q w) : Fintype (DAGSeed C r) :=
  dagSeedFintype r C

private theorem card_dagSeed_pos {n d q w : ℕ} (r : ℕ) (C : AC0ModDAG n d q w) :
    ∀ [NeZero q], 0 < Fintype.card (DAGSeed C r) := by
  induction C with
  | base =>
      intro _
      change 0 < Fintype.card PUnit
      decide
  | layer prev L ih =>
      rename_i d' q' w' m
      intro _
      change 0 < Fintype.card (DAGSeed prev r × LayerSeed L q' r)
      rw [Fintype.card_prod]
      have hne : Nonempty (LayerSeed L q' r) := ⟨fun _ _ _ => (0 : ZMod q')⟩
      exact Nat.mul_pos ih Fintype.card_pos

/-- Base-layer degree-`≤ 1` polynomials for the `2 * n + 2` literals and constants. -/
private noncomputable def basePoly {n q : ℕ} (i : Fin (2 * n + 2)) :
    MvPolynomial (Fin n) (ZMod q) :=
  if h1 : i.val < n then MvPolynomial.X ⟨i.val, h1⟩
  else if h2 : i.val < 2 * n then 1 - MvPolynomial.X ⟨i.val - n, by omega⟩
  else if i.val = 2 * n then 0
  else 1

private theorem basePoly_spec {n q : ℕ} [Fact q.Prime] (i : Fin (2 * n + 2)) :
    (basePoly (q := q) i).totalDegree ≤ 1 ∧
    ∀ x : Fin n → Bool, (basePoly (q := q) i).eval (boolToZMod ∘ x) =
      boolToZMod ((AC0ModDAG.base (q := q)).evalWire x i) := by
  unfold basePoly AC0ModDAG.evalWire
  split_ifs with h1 h2 h3
  · refine ⟨by rw [MvPolynomial.totalDegree_X], fun x => by simp⟩
  · refine ⟨?_, fun x => ?_⟩
    · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
      · simp
      · rw [MvPolynomial.totalDegree_X]
    · simp only [map_sub, map_one, MvPolynomial.eval_X, Function.comp_apply]
      cases x ⟨i.val - n, by omega⟩ <;> simp [boolToZMod]
  · exact ⟨by simp, fun _ => by simp [boolToZMod]⟩
  · exact ⟨by simp, fun _ => by simp [boolToZMod]⟩

/-- Randomized polynomial construction for a single gate. -/
private noncomputable def gatePoly {n q prevW : ℕ} (r : ℕ) (kind : ModGateKind)
    (ws : List (Fin prevW)) (gs : GateSeed q r ws.length)
    (prevP : Fin prevW → MvPolynomial (Fin n) (ZMod q)) : MvPolynomial (Fin n) (ZMod q) :=
  match kind with
  | .modGate =>
      (∑ idx : Fin ws.length, prevP (ws.get idx)) ^ (q - 1)
  | .orGate =>
      1 - ∏ j : Fin r,
        (1 - (∑ idx : Fin ws.length, MvPolynomial.C (gs j idx) * prevP (ws.get idx)) ^ (q - 1))
  | .andGate =>
      ∏ j : Fin r,
        (1 - (∑ idx : Fin ws.length, MvPolynomial.C (gs j idx) * (1 - prevP (ws.get idx))) ^ (q - 1))

/-- Pointwise field evaluation corresponding to `gatePoly`. -/
private def gateEval {q prevW : ℕ} (r : ℕ) (kind : ModGateKind)
    (ws : List (Fin prevW)) (gs : GateSeed q r ws.length)
    (prevV : Fin prevW → ZMod q) : ZMod q :=
  match kind with
  | .modGate =>
      (∑ idx : Fin ws.length, prevV (ws.get idx)) ^ (q - 1)
  | .orGate =>
      1 - ∏ j : Fin r,
        (1 - (∑ idx : Fin ws.length, gs j idx * prevV (ws.get idx)) ^ (q - 1))
  | .andGate =>
      ∏ j : Fin r,
        (1 - (∑ idx : Fin ws.length, gs j idx * (1 - prevV (ws.get idx))) ^ (q - 1))

private theorem eval_gatePoly {n q prevW : ℕ} (r : ℕ) (kind : ModGateKind)
    (ws : List (Fin prevW)) (gs : GateSeed q r ws.length)
    (prevP : Fin prevW → MvPolynomial (Fin n) (ZMod q)) (v : Fin n → ZMod q) :
    (gatePoly r kind ws gs prevP).eval v = gateEval r kind ws gs (fun w => (prevP w).eval v) := by
  cases kind <;>
    simp only [gatePoly, gateEval, map_sub, map_one, map_prod, map_pow, map_sum, map_mul,
      MvPolynomial.eval_C]

private theorem totalDegree_gatePoly_le {n q prevW : ℕ} (r D : ℕ) (hr : 1 ≤ r)
    (kind : ModGateKind) (ws : List (Fin prevW)) (gs : GateSeed q r ws.length)
    (prevP : Fin prevW → MvPolynomial (Fin n) (ZMod q))
    (hD : ∀ w, (prevP w).totalDegree ≤ D) :
    (gatePoly r kind ws gs prevP).totalDegree ≤ r * (q - 1) * D := by
  cases kind with
  | modGate =>
      simp only [gatePoly]
      have hsum : (∑ idx : Fin ws.length, prevP (ws.get idx)).totalDegree ≤ D :=
        totalDegree_finset_sum_le _ _ D fun idx _ => hD (ws.get idx)
      calc ((∑ idx : Fin ws.length, prevP (ws.get idx)) ^ (q - 1)).totalDegree
          ≤ (q - 1) * (∑ idx : Fin ws.length, prevP (ws.get idx)).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
        _ ≤ (q - 1) * D := Nat.mul_le_mul_left _ hsum
        _ = 1 * ((q - 1) * D) := by ring
        _ ≤ r * ((q - 1) * D) := Nat.mul_le_mul_right _ hr
        _ = r * (q - 1) * D := by ring
  | orGate =>
      simp only [gatePoly]
      let f : Fin r → MvPolynomial (Fin n) (ZMod q) := fun j =>
        1 - (∑ idx : Fin ws.length, MvPolynomial.C (gs j idx) * prevP (ws.get idx)) ^ (q - 1)
      change (1 - ∏ j : Fin r, f j).totalDegree ≤ r * (q - 1) * D
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) ?_)
      have hfac : ∀ j : Fin r, (f j).totalDegree ≤ (q - 1) * D := by
        intro j
        refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) ?_)
        have hsum : (∑ idx : Fin ws.length,
            MvPolynomial.C (gs j idx) * prevP (ws.get idx)).totalDegree ≤ D := by
          refine totalDegree_finset_sum_le _ _ D fun idx _ => ?_
          calc (MvPolynomial.C (gs j idx) * prevP (ws.get idx)).totalDegree
              ≤ (MvPolynomial.C (gs j idx)).totalDegree + (prevP (ws.get idx)).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
            _ = (prevP (ws.get idx)).totalDegree := by simp
            _ ≤ D := hD (ws.get idx)
        exact le_trans (MvPolynomial.totalDegree_pow _ _) (Nat.mul_le_mul_left _ hsum)
      calc (∏ j : Fin r, f j).totalDegree
          ≤ ∑ j : Fin r, (f j).totalDegree := MvPolynomial.totalDegree_finsetProd Finset.univ f
        _ ≤ ∑ _j : Fin r, (q - 1) * D := Finset.sum_le_sum fun j _ => hfac j
        _ = r * ((q - 1) * D) := by simp
        _ = r * (q - 1) * D := by ring
  | andGate =>
      simp only [gatePoly]
      let f : Fin r → MvPolynomial (Fin n) (ZMod q) := fun j =>
        1 - (∑ idx : Fin ws.length, MvPolynomial.C (gs j idx) * (1 - prevP (ws.get idx))) ^ (q - 1)
      change (∏ j : Fin r, f j).totalDegree ≤ r * (q - 1) * D
      have hfac : ∀ j : Fin r, (f j).totalDegree ≤ (q - 1) * D := by
        intro j
        refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) ?_)
        have hsum : (∑ idx : Fin ws.length,
            MvPolynomial.C (gs j idx) * (1 - prevP (ws.get idx))).totalDegree ≤ D := by
          refine totalDegree_finset_sum_le _ _ D fun idx _ => ?_
          have hsub : (1 - prevP (ws.get idx)).totalDegree ≤ D :=
            le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) (hD _))
          calc (MvPolynomial.C (gs j idx) * (1 - prevP (ws.get idx))).totalDegree
              ≤ (MvPolynomial.C (gs j idx)).totalDegree + (1 - prevP (ws.get idx)).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
            _ = (1 - prevP (ws.get idx)).totalDegree := by simp
            _ ≤ D := hsub
        exact le_trans (MvPolynomial.totalDegree_pow _ _) (Nat.mul_le_mul_left _ hsum)
      calc (∏ j : Fin r, f j).totalDegree
          ≤ ∑ j : Fin r, (f j).totalDegree := MvPolynomial.totalDegree_finsetProd Finset.univ f
        _ ≤ ∑ _j : Fin r, (q - 1) * D := Finset.sum_le_sum fun j _ => hfac j
        _ = r * ((q - 1) * D) := by simp
        _ = r * (q - 1) * D := by ring

/-- Exact finite bijection over `ZMod q`: if `v : Fin m → ZMod q` is nonzero, then exactly a `1 / q`
fraction of linear combinations `∑ i, α i * v i` vanish. -/
private theorem card_linear_comb_eq_zero {q m : ℕ} [Fact q.Prime]
    (v : Fin m → ZMod q) (i₀ : Fin m) (hv : v i₀ ≠ 0) :
    q * (Finset.univ.filter fun α : Fin m → ZMod q => ∑ i, α i * v i = 0).card =
      Fintype.card (Fin m → ZMod q) := by
  classical
  let S : Finset (Fin m → ZMod q) :=
    Finset.univ.filter fun α : Fin m → ZMod q => ∑ i, α i * v i = 0
  have hsum_update : ∀ (α : Fin m → ZMod q) (a : ZMod q),
      ∑ i, Function.update α i₀ a i * v i = (∑ i, α i * v i) + (a - α i₀) * v i₀ := by
    intro α a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ (fun i => α i * v i) (Finset.mem_univ i₀)]
    have herase : ∑ i ∈ Finset.univ.erase i₀, Function.update α i₀ a i * v i =
        ∑ i ∈ Finset.univ.erase i₀, α i * v i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [Function.update_of_ne hne]
    rw [herase, Function.update_self]
    ring
  let ψ : S × ZMod q → (Fin m → ZMod q) :=
    fun p => Function.update p.1.1 i₀ (p.1.1 i₀ + p.2)
  have hψ_sum : ∀ p : S × ZMod q, ∑ i, ψ p i * v i = p.2 * v i₀ := by
    rintro ⟨⟨α, hα⟩, c⟩
    have hα0 : ∑ i, α i * v i = 0 := (Finset.mem_filter.mp hα).2
    dsimp only [ψ]
    rw [hsum_update, hα0]
    ring
  have hbij : Function.Bijective ψ := by
    constructor
    · rintro ⟨⟨α₁, hα₁⟩, c₁⟩ ⟨⟨α₂, hα₂⟩, c₂⟩ heq
      have hsum : c₁ * v i₀ = c₂ * v i₀ := by
        rw [← hψ_sum ⟨⟨α₁, hα₁⟩, c₁⟩, ← hψ_sum ⟨⟨α₂, hα₂⟩, c₂⟩, heq]
      have hc : c₁ = c₂ := mul_right_cancel₀ hv hsum
      subst hc
      have hαeq : α₁ = α₂ := by
        funext i
        have hi := congrFun heq i
        dsimp only [ψ] at hi
        by_cases h : i = i₀
        · subst h
          simp only [Function.update_self] at hi
          exact add_right_cancel hi
        · simpa [Function.update_of_ne h] using hi
      exact Prod.ext (Subtype.ext hαeq) rfl
    · intro β
      let c : ZMod q := (∑ i, β i * v i) * (v i₀)⁻¹
      let α : Fin m → ZMod q := Function.update β i₀ (β i₀ - c)
      have hαS : α ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ α, ?_⟩
        dsimp only [α]
        rw [hsum_update]
        have hmul : (β i₀ - c - β i₀) * v i₀ = -(∑ i, β i * v i) := by
          dsimp only [c]
          calc (β i₀ - (∑ i, β i * v i) * (v i₀)⁻¹ - β i₀) * v i₀
              = -((∑ i, β i * v i) * ((v i₀)⁻¹ * v i₀)) := by ring
            _ = -((∑ i, β i * v i) * 1) := by rw [inv_mul_cancel₀ hv]
            _ = -(∑ i, β i * v i) := by ring
        rw [hmul, add_neg_cancel]
      refine ⟨⟨⟨α, hαS⟩, c⟩, ?_⟩
      funext i
      dsimp only [ψ, α]
      by_cases h : i = i₀
      · subst h
        simp [Function.update_self]
      · simp [Function.update_of_ne h]
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_coe, ZMod.card] at hcard
  linarith

/-- Exact `ℕ` single-gate error bound: for any `ModGateKind`, at most a `1 / q ^ r` fraction of
gate seeds err on a fixed Boolean input assignment `prev : Fin prevW → Bool`. -/
private theorem single_gate_bad_card_le {q prevW : ℕ} [Fact q.Prime] (r : ℕ)
    (kind : ModGateKind) (ws : List (Fin prevW)) (prev : Fin prevW → Bool) :
    q ^ r * (Finset.univ.filter fun gs : GateSeed q r ws.length =>
      gateEval r kind ws gs (boolToZMod ∘ prev) ≠
        boolToZMod (match kind with
          | .orGate => ws.any prev
          | .andGate => ws.all prev
          | .modGate => decide ((ws.countP fun w => prev w) % q ≠ 0))).card ≤
      Fintype.card (GateSeed q r ws.length) := by
  classical
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hq1_ne : q - 1 ≠ 0 := by omega
  have hfermat : ∀ a : ZMod q, a ^ (q - 1) = if a = 0 then 0 else 1 := by
    intro a
    by_cases ha : a = 0
    · simp [ha, zero_pow hq1_ne]
    · simp [ha, ZMod.pow_card_sub_one_eq_one ha]
  cases kind with
  | modGate =>
      -- Zero error: Fermat's Little Theorem computes `MOD_q` identically!
      have hzero : ∀ gs : GateSeed q r ws.length,
          gateEval r .modGate ws gs (boolToZMod ∘ prev) =
            boolToZMod (decide ((ws.countP fun w => prev w) % q ≠ 0)) := by
        intro gs
        simp only [gateEval, Function.comp_apply]
        have hsum_cast : (∑ idx : Fin ws.length, boolToZMod (q := q) (prev (ws.get idx))) =
            ((ws.countP fun w => prev w : ℕ) : ZMod q) := by
          rw [list_countP_eq_sum_fin, Nat.cast_sum]
          refine Finset.sum_congr rfl fun idx _ => ?_
          cases prev (ws.get idx) <;> simp [boolToZMod]
        rw [hsum_cast, hfermat]
        have hzero_iff : (((ws.countP fun w => prev w : ℕ) : ZMod q) = 0) ↔
            (ws.countP fun w => prev w) % q = 0 := by
          rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
        by_cases hmod : (ws.countP fun w => prev w) % q = 0
        · have hz : ((ws.countP fun w => prev w : ℕ) : ZMod q) = 0 := hzero_iff.mpr hmod
          simp [hz, hmod, boolToZMod]
        · have hnz : ((ws.countP fun w => prev w : ℕ) : ZMod q) ≠ 0 := fun h => hmod (hzero_iff.mp h)
          simp [hnz, hmod, boolToZMod]
      have hemp : (Finset.univ.filter fun gs : GateSeed q r ws.length =>
          gateEval r .modGate ws gs (boolToZMod ∘ prev) ≠
            boolToZMod (decide ((ws.countP fun w => prev w) % q ≠ 0))) = ∅ := by
        ext gs; simp [hzero gs]
      rw [hemp]
      simp
  | orGate =>
      by_cases hany : ws.any prev = true
      · -- Some input wire is `true`; error occurs ONLY when all `r` random linear forms vanish!
        obtain ⟨idx₀, hidx₀⟩ := (list_any_eq_true_iff_fin ws prev).mp hany
        let v : Fin ws.length → ZMod q := fun idx => boolToZMod (prev (ws.get idx))
        have hv₀ : v idx₀ ≠ 0 := by
          change boolToZMod (prev (ws.get idx₀)) ≠ 0
          rw [hidx₀]
          simp [boolToZMod]
        let S : Finset (Fin ws.length → ZMod q) :=
          Finset.univ.filter fun α => ∑ idx, α idx * v idx = 0
        have hsub : (Finset.univ.filter fun gs : GateSeed q r ws.length =>
            gateEval r .orGate ws gs (boolToZMod ∘ prev) ≠ boolToZMod (ws.any prev)) ⊆
            Fintype.piFinset (fun _ : Fin r => S) := by
          intro gs hgs
          have hne := (Finset.mem_filter.mp hgs).2
          rw [hany] at hne
          refine Fintype.mem_piFinset.mpr fun j => ?_
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnz
          apply hne
          simp only [gateEval, Function.comp_apply, boolToZMod, ↓reduceIte]
          have hfac0 : 1 - (∑ idx : Fin ws.length, gs j idx * v idx) ^ (q - 1) = 0 := by
            rw [hfermat]; simp [hnz]
          have hprod0 : (∏ k : Fin r,
              (1 - (∑ idx : Fin ws.length, gs k idx * v idx) ^ (q - 1))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) hfac0
          change 1 - (∏ k : Fin r,
            (1 - (∑ idx : Fin ws.length, gs k idx * v idx) ^ (q - 1))) = 1
          rw [hprod0, sub_zero]
        have hcard_le : (Finset.univ.filter fun gs : GateSeed q r ws.length =>
            gateEval r .orGate ws gs (boolToZMod ∘ prev) ≠ boolToZMod (ws.any prev)).card ≤
            S.card ^ r := by
          calc _ ≤ (Fintype.piFinset (fun _ : Fin r => S)).card := Finset.card_le_card hsub
            _ = ∏ _j : Fin r, S.card := Fintype.card_piFinset _
            _ = S.card ^ r := by simp
        calc q ^ r * (Finset.univ.filter fun gs : GateSeed q r ws.length =>
              gateEval r .orGate ws gs (boolToZMod ∘ prev) ≠ boolToZMod (ws.any prev)).card
            ≤ q ^ r * S.card ^ r := Nat.mul_le_mul_left _ hcard_le
          _ = (q * S.card) ^ r := by rw [← mul_pow]
          _ = (Fintype.card (Fin ws.length → ZMod q)) ^ r := by
              rw [card_linear_comb_eq_zero v idx₀ hv₀]
          _ = Fintype.card (GateSeed q r ws.length) := by
              simp [GateSeed]
      · -- All input wires are `false`: `orGate` polynomial evaluates identically to `0`!
        have hany_f : ws.any prev = false := by cases h : ws.any prev <;> simp_all
        have hall_f : ∀ idx : Fin ws.length, prev (ws.get idx) = false := by
          intro idx
          by_contra hne
          have ht : prev (ws.get idx) = true := by cases h : prev (ws.get idx) <;> simp_all
          exact hany ((list_any_eq_true_iff_fin ws prev).mpr ⟨idx, ht⟩)
        have hemp : (Finset.univ.filter fun gs : GateSeed q r ws.length =>
            gateEval r .orGate ws gs (boolToZMod ∘ prev) ≠ boolToZMod (ws.any prev)) = ∅ := by
          ext gs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_not, hany_f, gateEval, Function.comp_apply, hall_f, boolToZMod, Bool.false_eq_true,
            ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_pow hq1_ne, sub_zero,
            Finset.prod_const_one, sub_self]
        rw [hemp]
        simp
  | andGate =>
      by_cases hall : ws.all prev = false
      · -- Some input wire is `false`; De Morgan dual vector `1 - v` is nonzero!
        obtain ⟨idx₀, hidx₀⟩ := (list_all_eq_false_iff_fin ws prev).mp hall
        let v : Fin ws.length → ZMod q := fun idx => 1 - boolToZMod (prev (ws.get idx))
        have hv₀ : v idx₀ ≠ 0 := by
          change 1 - boolToZMod (prev (ws.get idx₀)) ≠ 0
          rw [hidx₀]
          simp [boolToZMod]
        let S : Finset (Fin ws.length → ZMod q) :=
          Finset.univ.filter fun α => ∑ idx, α idx * v idx = 0
        have hsub : (Finset.univ.filter fun gs : GateSeed q r ws.length =>
            gateEval r .andGate ws gs (boolToZMod ∘ prev) ≠ boolToZMod (ws.all prev)) ⊆
            Fintype.piFinset (fun _ : Fin r => S) := by
          intro gs hgs
          have hne := (Finset.mem_filter.mp hgs).2
          rw [hall] at hne
          refine Fintype.mem_piFinset.mpr fun j => ?_
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnz
          apply hne
          simp only [gateEval, Function.comp_apply, boolToZMod, Bool.false_eq_true, ↓reduceIte]
          have hfac0 : 1 - (∑ idx : Fin ws.length, gs j idx * v idx) ^ (q - 1) = 0 := by
            rw [hfermat]; simp [hnz]
          exact Finset.prod_eq_zero (Finset.mem_univ j) hfac0
        have hcard_le : (Finset.univ.filter fun gs : GateSeed q r ws.length =>
            gateEval r .andGate ws gs (boolToZMod ∘ prev) ≠ boolToZMod (ws.all prev)).card ≤
            S.card ^ r := by
          calc _ ≤ (Fintype.piFinset (fun _ : Fin r => S)).card := Finset.card_le_card hsub
            _ = ∏ _j : Fin r, S.card := Fintype.card_piFinset _
            _ = S.card ^ r := by simp
        calc q ^ r * (Finset.univ.filter fun gs : GateSeed q r ws.length =>
              gateEval r .andGate ws gs (boolToZMod ∘ prev) ≠ boolToZMod (ws.all prev)).card
            ≤ q ^ r * S.card ^ r := Nat.mul_le_mul_left _ hcard_le
          _ = (q * S.card) ^ r := by rw [← mul_pow]
          _ = (Fintype.card (Fin ws.length → ZMod q)) ^ r := by
              rw [card_linear_comb_eq_zero v idx₀ hv₀]
          _ = Fintype.card (GateSeed q r ws.length) := by
              simp [GateSeed]
      · -- All input wires are `true`: `andGate` polynomial evaluates identically to `1`!
        have hall_t : ws.all prev = true := by cases h : ws.all prev <;> simp_all
        have hall_each : ∀ idx : Fin ws.length, prev (ws.get idx) = true := fun idx =>
          (List.all_eq_true.mp hall_t) (ws.get idx) (List.get_mem ws idx)
        have hemp : (Finset.univ.filter fun gs : GateSeed q r ws.length =>
            gateEval r .andGate ws gs (boolToZMod ∘ prev) ≠ boolToZMod (ws.all prev)) = ∅ := by
          ext gs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_not, hall_t, gateEval, Function.comp_apply, hall_each, boolToZMod, ↓reduceIte,
            sub_self, mul_zero, Finset.sum_const_zero, zero_pow hq1_ne, sub_zero,
            Finset.prod_const_one]
        rw [hemp]
        simp

/-- Randomized polynomial vector for all output wires of an `AC0ModDAG`. -/
private noncomputable def dagPoly {n d q w : ℕ} (r : ℕ) :
    (C : AC0ModDAG n d q w) → DAGSeed C r → Fin w → MvPolynomial (Fin n) (ZMod q)
  | .base, _, i => basePoly i
  | .layer prev L, s, g =>
      gatePoly r (L.kind g) (L.inputs g) (s.2 g) (dagPoly r prev s.1)

private theorem dagPoly_totalDegree_le {n d q w : ℕ} (r : ℕ) (hr : 1 ≤ r)
    (C : AC0ModDAG n d q w) :
    ∀ [Fact q.Prime] (s : DAGSeed C r) (i : Fin w),
      (dagPoly r C s i).totalDegree ≤ (r * (q - 1)) ^ d := by
  induction C with
  | base =>
      rename_i q'
      intro _ _ i
      simpa [dagPoly] using (basePoly_spec (q := q') i).1
  | layer prev L ih =>
      rename_i d' q' w' m
      intro _ s i
      simp only [dagPoly]
      calc (gatePoly r (L.kind i) (L.inputs i) (s.2 i) (dagPoly r prev s.1)).totalDegree
          ≤ r * (q' - 1) * (r * (q' - 1)) ^ d' :=
            totalDegree_gatePoly_le r ((r * (q' - 1)) ^ d') hr _ _ _ _ fun w => ih s.1 w
        _ = (r * (q' - 1)) ^ (d' + 1) := by rw [pow_succ']

/-- Exact `ℕ` layer-by-layer union bound on bad seeds for a fixed Boolean input `x`. -/
private theorem dag_bad_seeds_card_le {n d q w : ℕ} (r : ℕ)
    (C : AC0ModDAG n d q w) (x : Fin n → Bool) :
    ∀ [Fact q.Prime],
      q ^ r * (Finset.univ.filter fun s : DAGSeed C r =>
        ∃ i : Fin w, (dagPoly r C s i).eval (boolToZMod ∘ x) ≠ boolToZMod (C.evalWire x i)).card ≤
        C.size * Fintype.card (DAGSeed C r) := by
  classical
  induction C with
  | base =>
      rename_i q'
      intro _
      have hemp : (Finset.univ.filter fun s : DAGSeed (AC0ModDAG.base (n := n) (q := q')) r =>
          ∃ i : Fin (2 * n + 2),
            (dagPoly r .base s i).eval (boolToZMod ∘ x) ≠
              boolToZMod ((AC0ModDAG.base (q := q')).evalWire x i)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        rcases (Finset.mem_filter.mp hs).2 with ⟨i, hi⟩
        exact hi ((basePoly_spec (q := q') i).2 x)
      rw [hemp]
      simp [AC0ModDAG.size]
  | layer prev L ih =>
      rename_i d' q' w' m
      intro _
      let PrevBad : Finset (DAGSeed prev r) :=
        Finset.univ.filter fun sPrev =>
          ∃ j : Fin w', (dagPoly r prev sPrev j).eval (boolToZMod ∘ x) ≠
            boolToZMod (prev.evalWire x j)
      let GateBad : Fin m → Finset (LayerSeed L q' r) := fun g =>
        Finset.univ.filter fun sLayer =>
          gateEval r (L.kind g) (L.inputs g) (sLayer g) (boolToZMod ∘ prev.evalWire x) ≠
            boolToZMod (L.eval q' (prev.evalWire x) g)
      let LayerBad : Finset (LayerSeed L q' r) := Finset.univ.biUnion GateBad
      have hgate_card : ∀ g : Fin m,
          q' ^ r * (GateBad g).card ≤ Fintype.card (LayerSeed L q' r) := by
        intro g
        let S : ∀ h : Fin m, Finset (GateSeed q' r (L.inputs h).length) := fun h =>
          if h = g then
            Finset.univ.filter fun gs =>
              gateEval r (L.kind h) (L.inputs h) gs (boolToZMod ∘ prev.evalWire x) ≠
                boolToZMod (L.eval q' (prev.evalWire x) h)
          else Finset.univ
        have hEq : GateBad g = Fintype.piFinset S := by
          ext sLayer
          simp only [GateBad, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
          constructor
          · intro hbad h
            dsimp only [S]
            split_ifs with hhg
            · subst hhg
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
            · exact Finset.mem_univ _
          · intro hall
            have hg := hall g
            simp only [S, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hg
            exact hg
        rw [hEq, Fintype.card_piFinset]
        have hSg : q' ^ r * (S g).card ≤ Fintype.card (GateSeed q' r (L.inputs g).length) := by
          simpa [S, AC0ModLayer.eval] using
            single_gate_bad_card_le (q := q') r (L.kind g) (L.inputs g) (prev.evalWire x)
        have hprod_eq : Fintype.card (LayerSeed L q' r) =
            ∏ h : Fin m, Fintype.card (GateSeed q' r (L.inputs h).length) :=
          Fintype.card_pi
        rw [hprod_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ g),
            ← Finset.mul_prod_erase Finset.univ
              (fun h : Fin m => Fintype.card (GateSeed q' r (L.inputs h).length))
              (Finset.mem_univ g)]
        have hrest : ∏ h ∈ Finset.univ.erase g, (S h).card =
            ∏ h ∈ Finset.univ.erase g, Fintype.card (GateSeed q' r (L.inputs h).length) := by
          refine Finset.prod_congr rfl fun h hh => ?_
          have hne : h ≠ g := (Finset.mem_erase.mp hh).1
          simp [S, hne]
        rw [← mul_assoc, hrest]
        exact Nat.mul_le_mul_right _ hSg
      have hlayer_card : q' ^ r * LayerBad.card ≤ m * Fintype.card (LayerSeed L q' r) := by
        calc q' ^ r * LayerBad.card
            ≤ q' ^ r * ∑ g : Fin m, (GateBad g).card :=
              Nat.mul_le_mul_left _ Finset.card_biUnion_le
          _ = ∑ g : Fin m, q' ^ r * (GateBad g).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _g : Fin m, Fintype.card (LayerSeed L q' r) :=
              Finset.sum_le_sum fun g _ => hgate_card g
          _ = m * Fintype.card (LayerSeed L q' r) := by simp
      let FullBad : Finset (DAGSeed prev r × LayerSeed L q' r) :=
        Finset.univ.filter fun s =>
          ∃ g : Fin m, (dagPoly r (.layer prev L) s g).eval (boolToZMod ∘ x) ≠
            boolToZMod ((AC0ModDAG.layer prev L).evalWire x g)
      have hsub : FullBad ⊆
          (PrevBad ×ˢ (Finset.univ : Finset (LayerSeed L q' r))) ∪
            ((Finset.univ : Finset (DAGSeed prev r)) ×ˢ LayerBad) := by
        rintro ⟨sPrev, sLayer⟩ hs
        have hbad := (Finset.mem_filter.mp hs).2
        by_cases hprev : sPrev ∈ PrevBad
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hprev, Finset.mem_univ _⟩)
        · refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hgood : ∀ j : Fin w',
              (dagPoly r prev sPrev j).eval (boolToZMod ∘ x) =
                boolToZMod (prev.evalWire x j) := by
            intro j
            by_contra hne
            exact hprev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hne⟩⟩)
          rcases hbad with ⟨g, hg⟩
          refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [dagPoly, eval_gatePoly, AC0ModDAG.evalWire] at hg
          have hfun : (fun j : Fin w' => (dagPoly r prev sPrev j).eval (boolToZMod ∘ x)) =
              (boolToZMod ∘ prev.evalWire x) := funext hgood
          rwa [hfun] at hg
      have hcard_union : FullBad.card ≤
          PrevBad.card * Fintype.card (LayerSeed L q' r) +
            Fintype.card (DAGSeed prev r) * LayerBad.card := by
        calc FullBad.card
            ≤ ((PrevBad ×ˢ (Finset.univ : Finset (LayerSeed L q' r))) ∪
              ((Finset.univ : Finset (DAGSeed prev r)) ×ˢ LayerBad)).card :=
              Finset.card_le_card hsub
          _ ≤ (PrevBad ×ˢ (Finset.univ : Finset (LayerSeed L q' r))).card +
              ((Finset.univ : Finset (DAGSeed prev r)) ×ˢ LayerBad).card :=
              Finset.card_union_le _ _
          _ = PrevBad.card * Fintype.card (LayerSeed L q' r) +
              Fintype.card (DAGSeed prev r) * LayerBad.card := by
              simp [Finset.card_product]
      have hcard_prod : Fintype.card (DAGSeed (.layer prev L) r) =
          Fintype.card (DAGSeed prev r) * Fintype.card (LayerSeed L q' r) := by
        change Fintype.card (DAGSeed prev r × LayerSeed L q' r) = _
        exact Fintype.card_prod _ _
      change q' ^ r * FullBad.card ≤
        (AC0ModDAG.layer prev L).size * Fintype.card (DAGSeed (.layer prev L) r)
      calc q' ^ r * FullBad.card
          ≤ q' ^ r * (PrevBad.card * Fintype.card (LayerSeed L q' r) +
              Fintype.card (DAGSeed prev r) * LayerBad.card) :=
            Nat.mul_le_mul_left _ hcard_union
        _ = (q' ^ r * PrevBad.card) * Fintype.card (LayerSeed L q' r) +
              Fintype.card (DAGSeed prev r) * (q' ^ r * LayerBad.card) := by ring
        _ ≤ (prev.size * Fintype.card (DAGSeed prev r)) * Fintype.card (LayerSeed L q' r) +
              Fintype.card (DAGSeed prev r) * (m * Fintype.card (LayerSeed L q' r)) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_left _ hlayer_card)
        _ = (prev.size + m) * (Fintype.card (DAGSeed prev r) * Fintype.card (LayerSeed L q' r)) := by
            ring
        _ = (AC0ModDAG.layer prev L).size * Fintype.card (DAGSeed (.layer prev L) r) := by
            rw [hcard_prod, AC0ModDAG.size]

/-- **Razborov–Smolensky Probabilistic Polynomial Approximation Theorem (`ac0mod_poly_approx`):**
For EVERY prime `q`, every depth-`d` layered-DAG `AC⁰[q]` circuit `C` on `n` bits, and every
error parameter `r ≥ 1`, there exists a deterministic multivariate polynomial
`P : MvPolynomial (Fin n) (ZMod q)` such that:
1. `P.totalDegree ≤ (r * (q - 1)) ^ d`, and
2. `q ^ r * |{x : Fin n → Bool | P(x) ≠ C(x)}| ≤ C.size * 2 ^ n`. -/
theorem ac0mod_poly_approx {n d q r : ℕ} [Fact q.Prime] (hr : 1 ≤ r)
    (C : AC0ModCircuit n d q) :
    ∃ P : MvPolynomial (Fin n) (ZMod q),
      P.totalDegree ≤ (r * (q - 1)) ^ d ∧
      q ^ r * (Finset.univ.filter fun x : Fin n → Bool =>
        P.eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)).card ≤ C.size * 2 ^ n := by
  classical
  -- Double counting over `(x, s) ∈ (Fin n → Bool) × DAGSeed C r`.
  let err : (Fin n → Bool) → DAGSeed C r → ℕ := fun x s =>
    if (dagPoly r C s 0).eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x) then 1 else 0
  have hsum_x : ∀ x : Fin n → Bool,
      ∑ s : DAGSeed C r, err x s =
        (Finset.univ.filter fun s : DAGSeed C r =>
          ∃ i : Fin 1, (dagPoly r C s i).eval (boolToZMod ∘ x) ≠
            boolToZMod (C.evalWire x i)).card := by
    intro x
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hiff : ((dagPoly r C s 0).eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)) ↔
        ∃ i : Fin 1, (dagPoly r C s i).eval (boolToZMod ∘ x) ≠ boolToZMod (C.evalWire x i) := by
      constructor
      · intro h; exact ⟨0, h⟩
      · rintro ⟨i, hi⟩
        have hi0 : i = 0 := Subsingleton.elim i 0
        simpa [hi0, AC0ModCircuit.eval] using hi
    dsimp only [err]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · rfl
  have hsum_s : ∀ s : DAGSeed C r,
      ∑ x : Fin n → Bool, err x s =
        (Finset.univ.filter fun x : Fin n → Bool =>
          (dagPoly r C s 0).eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)).card := by
    intro s
    rw [Finset.card_filter]
  have htotal : ∑ s : DAGSeed C r,
      q ^ r * (Finset.univ.filter fun x : Fin n → Bool =>
        (dagPoly r C s 0).eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)).card ≤
      ∑ _s : DAGSeed C r, C.size * 2 ^ n := by
    calc ∑ s : DAGSeed C r,
          q ^ r * (Finset.univ.filter fun x : Fin n → Bool =>
            (dagPoly r C s 0).eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)).card
        = q ^ r * ∑ s : DAGSeed C r, ∑ x : Fin n → Bool, err x s := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun s _ => (hsum_s s).symm
      _ = q ^ r * ∑ x : Fin n → Bool, ∑ s : DAGSeed C r, err x s := by
          rw [Finset.sum_comm]
      _ = ∑ x : Fin n → Bool,
            q ^ r * (Finset.univ.filter fun s : DAGSeed C r =>
              ∃ i : Fin 1, (dagPoly r C s i).eval (boolToZMod ∘ x) ≠
                boolToZMod (C.evalWire x i)).card := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [hsum_x x]
      _ ≤ ∑ _x : Fin n → Bool, C.size * Fintype.card (DAGSeed C r) :=
          Finset.sum_le_sum fun x _ => dag_bad_seeds_card_le r C x
      _ = 2 ^ n * (C.size * Fintype.card (DAGSeed C r)) := by simp
      _ = Fintype.card (DAGSeed C r) * (C.size * 2 ^ n) := by ring
      _ = ∑ _s : DAGSeed C r, C.size * 2 ^ n := by simp
  -- Pigeonhole over nonempty `DAGSeed C r`!
  have hne : (Finset.univ : Finset (DAGSeed C r)).Nonempty :=
    Finset.card_pos.mp (by simpa using card_dagSeed_pos r C)
  have hex : ∃ s ∈ (Finset.univ : Finset (DAGSeed C r)),
      q ^ r * (Finset.univ.filter fun x : Fin n → Bool =>
        (dagPoly r C s 0).eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)).card ≤
      C.size * 2 ^ n := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _s : DAGSeed C r, C.size * 2 ^ n <
        ∑ s : DAGSeed C r,
          q ^ r * (Finset.univ.filter fun x : Fin n → Bool =>
            (dagPoly r C s 0).eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)).card :=
      Finset.sum_lt_sum_of_nonempty hne fun s hs => hall s hs
    omega
  obtain ⟨s, _, hs⟩ := hex
  exact ⟨dagPoly r C s 0, dagPoly_totalDegree_le r hr C s 0, hs⟩

/-! ## 4. General Smolensky Bridge & Pure-`ℕ` Central Binomial Tail Bound -/

/-- **General Smolensky Bridge (`ac0mod_floor_of_poly_inapprox`):**
If every polynomial `P : MvPolynomial (Fin n) (ZMod q)` of total degree `≤ (r * (q - 1)) ^ d`
disagrees with `f` on strictly more than `(num / denom) * 2 ^ n` inputs, and a depth-`d` `AC⁰[q]`
circuit `C` disagrees with `f` on at most `(circErr / denom) * 2 ^ n` inputs (`circErr < num`),
then `(num - circErr) * q ^ r ≤ denom * C.size`. -/
theorem ac0mod_floor_of_poly_inapprox {n d q r denom num circErr : ℕ} [Fact q.Prime]
    (hr : 1 ≤ r) (hgap : circErr < num)
    (f : (Fin n → Bool) → Bool)
    (hinapprox : ∀ P : MvPolynomial (Fin n) (ZMod q),
      P.totalDegree ≤ (r * (q - 1)) ^ d →
      num * 2 ^ n <
        denom * (Finset.univ.filter fun x : Fin n → Bool =>
          P.eval (boolToZMod ∘ x) ≠ boolToZMod (f x)).card)
    (C : AC0ModCircuit n d q)
    (happrox : denom * (Finset.univ.filter fun x : Fin n → Bool => C.eval x ≠ f x).card ≤
      circErr * 2 ^ n) :
    (num - circErr) * q ^ r ≤ denom * C.size := by
  classical
  obtain ⟨P, hdeg, herrP⟩ := ac0mod_poly_approx hr C
  have hP_f := hinapprox P hdeg
  -- Triangle inequality: `err(P, f) ≤ err(P, C) + err(C, f)`.
  have hsub : (Finset.univ.filter fun x : Fin n → Bool =>
        P.eval (boolToZMod ∘ x) ≠ boolToZMod (f x)) ⊆
      (Finset.univ.filter fun x : Fin n → Bool =>
        P.eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)) ∪
      (Finset.univ.filter fun x : Fin n → Bool => C.eval x ≠ f x) := by
    intro x hx
    have hne := (Finset.mem_filter.mp hx).2
    by_cases hcf : C.eval x = f x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rwa [hcf]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcf⟩)
  have htri : (Finset.univ.filter fun x : Fin n → Bool =>
        P.eval (boolToZMod ∘ x) ≠ boolToZMod (f x)).card ≤
      (Finset.univ.filter fun x : Fin n → Bool =>
        P.eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)).card +
      (Finset.univ.filter fun x : Fin n → Bool => C.eval x ≠ f x).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hdiff : (num - circErr) * 2 ^ n <
      denom * (Finset.univ.filter fun x : Fin n → Bool =>
        P.eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)).card := by
    have h1 : num * 2 ^ n <
        denom * (Finset.univ.filter fun x : Fin n → Bool =>
          P.eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)).card +
        denom * (Finset.univ.filter fun x : Fin n → Bool => C.eval x ≠ f x).card := by
      calc num * 2 ^ n
          < denom * (Finset.univ.filter fun x : Fin n → Bool =>
              P.eval (boolToZMod ∘ x) ≠ boolToZMod (f x)).card := hP_f
        _ ≤ denom * ((Finset.univ.filter fun x : Fin n → Bool =>
              P.eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)).card +
            (Finset.univ.filter fun x : Fin n → Bool => C.eval x ≠ f x).card) :=
            Nat.mul_le_mul_left _ htri
        _ = _ := by rw [Nat.mul_add]
    have hsplit : (num - circErr) * 2 ^ n + circErr * 2 ^ n = num * 2 ^ n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hgap)]
    omega
  have hqr_pos : 0 < q ^ r := pow_pos (Fact.out : q.Prime).pos r
  have hmul : ((num - circErr) * q ^ r) * 2 ^ n < (denom * C.size) * 2 ^ n := by
    calc ((num - circErr) * q ^ r) * 2 ^ n
        = q ^ r * ((num - circErr) * 2 ^ n) := by ring
      _ < q ^ r * (denom * (Finset.univ.filter fun x : Fin n → Bool =>
            P.eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)).card) :=
          Nat.mul_lt_mul_of_pos_left hdiff hqr_pos
      _ = denom * (q ^ r * (Finset.univ.filter fun x : Fin n → Bool =>
            P.eval (boolToZMod ∘ x) ≠ boolToZMod (C.eval x)).card) := by ring
      _ ≤ denom * (C.size * 2 ^ n) := Nat.mul_le_mul_left _ herrP
      _ = (denom * C.size) * 2 ^ n := by ring
  exact le_of_lt (Nat.lt_of_mul_lt_mul_right hmul)

/-- Pure-`ℕ` central binomial upper bound: `((2 * m).choose m) ^ 2 * (3 * m + 1) ≤ 4 ^ (2 * m)`. -/
theorem centralBinom_sq_mul_le (m : ℕ) :
    ((2 * m).choose m) ^ 2 * (3 * m + 1) ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hrec : (m + 1) * (2 * (m + 1)).choose (m + 1) =
          2 * (2 * m + 1) * (2 * m).choose m := by
        have h1 := Nat.add_one_mul_choose_eq (2 * m + 1) m
        have h2 := Nat.add_one_mul_choose_eq (2 * m) m
        have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
          have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
          have hsub : 2 * m + 1 - m = m + 1 := by omega
          rw [hsub] at this
          exact this.symm
        have h2m2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
        rw [h2m2]
        nlinarith
      have hpow : 4 ^ (2 * (m + 1)) = 16 * 4 ^ (2 * m) := by
        have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [h2m2, pow_add]
        ring
      have hpoly : 4 * (2 * m + 1) ^ 2 * (3 * (m + 1) + 1) ≤
          16 * (m + 1) ^ 2 * (3 * m + 1) := by nlinarith
      have hmul : (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (3 * (m + 1) + 1)) ≤
          (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
        calc (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (3 * (m + 1) + 1))
            = ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 * (3 * (m + 1) + 1) := by ring
          _ = (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 * (3 * (m + 1) + 1) := by rw [hrec]
          _ = (4 * (2 * m + 1) ^ 2 * (3 * (m + 1) + 1)) * ((2 * m).choose m) ^ 2 := by ring
          _ ≤ (16 * (m + 1) ^ 2 * (3 * m + 1)) * ((2 * m).choose m) ^ 2 :=
              Nat.mul_le_mul_right _ hpoly
          _ = 16 * (m + 1) ^ 2 * (((2 * m).choose m) ^ 2 * (3 * m + 1)) := by ring
          _ ≤ 16 * (m + 1) ^ 2 * 4 ^ (2 * m) := Nat.mul_le_mul_left _ ih
          _ = (m + 1) ^ 2 * (16 * 4 ^ (2 * m)) := by ring
          _ = (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by rw [hpow]
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private theorem mul_centralBinom_sq_le (n : ℕ) :
    n * (n.choose (n / 2)) ^ 2 ≤ (2 ^ n) ^ 2 := by
  have h4pow : ∀ k : ℕ, 4 ^ k = (2 ^ k) ^ 2 := fun k => by
    calc 4 ^ k = (2 ^ 2) ^ k := by norm_num
      _ = (2 ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m]
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv, ← h4pow]
    calc 2 * m * ((2 * m).choose m) ^ 2
        ≤ (3 * m + 1) * ((2 * m).choose m) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = ((2 * m).choose m) ^ 2 * (3 * m + 1) := by ring
      _ ≤ 4 ^ (2 * m) := centralBinom_sq_mul_le m
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv, ← h4pow]
    have hpas : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
        have hsub : 2 * m + 1 - m = m + 1 := by omega
        rwa [hsub] at this
      rw [h2m2, Nat.choose_succ_succ]
      change (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) = 2 * (2 * m + 1).choose m
      rw [hsym]
      ring
    have h4mul : 4 * ((2 * m + 1) * ((2 * m + 1).choose m) ^ 2) ≤ 4 * 4 ^ (2 * m + 1) := by
      calc 4 * ((2 * m + 1) * ((2 * m + 1).choose m) ^ 2)
          = (2 * m + 1) * (2 * (2 * m + 1).choose m) ^ 2 := by ring
        _ = (2 * m + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 := by rw [hpas]
        _ ≤ (3 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
        _ = ((2 * (m + 1)).choose (m + 1)) ^ 2 * (3 * (m + 1) + 1) := by ring
        _ ≤ 4 ^ (2 * (m + 1)) := centralBinom_sq_mul_le (m + 1)
        _ = 4 * 4 ^ (2 * m + 1) := by
            have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
            rw [h2m2, pow_succ']
    exact Nat.le_of_mul_le_mul_left h4mul (by decide)

private theorem two_mul_sum_choose_half_le (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n / 2 + 1), n.choose k ≤ 2 ^ n + n.choose (n / 2) := by
  have hsum_all : ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n := Nat.sum_range_choose n
  have hsplit : ∑ k ∈ Finset.range (n + 1), n.choose k =
      (∑ k ∈ Finset.range (n / 2 + 1), n.choose k) +
      ∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), n.choose k := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n / 2 + 1 ≤ n + 1)]
  -- Mirror `k ↦ n - k` maps `range (n / 2)` injectively into `Ico (n / 2 + 1) (n + 1)`!
  have hmirror : ∑ k ∈ Finset.range (n / 2), n.choose k ≤
      ∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), n.choose k := by
    have hbij : ∑ k ∈ Finset.range (n / 2), n.choose k =
        ∑ j ∈ (Finset.range (n / 2)).image (fun k => n - k), n.choose j := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := by rw [Finset.mem_range] at hk; omega
        exact (Nat.choose_symm hkn).symm
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab
        omega
    rw [hbij]
    refine Finset.sum_le_sum_of_subset ?_
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico]
    omega
  have hsucc : ∑ k ∈ Finset.range (n / 2 + 1), n.choose k =
      (∑ k ∈ Finset.range (n / 2), n.choose k) + n.choose (n / 2) :=
    Finset.sum_range_succ _ _
  omega

/-- Pure-`ℕ` binomial tail bound: whenever `16 * (D + 1) ^ 2 < n`, the sum of the first
`n / 2 + D + 1` binomial coefficients is strictly less than `(3 / 4) * 2 ^ n`. -/
theorem sum_choose_lt_three_fourths {n D : ℕ} (hn : 16 * (D + 1) ^ 2 < n) :
    4 * ∑ k ∈ Finset.range (n / 2 + D + 1), n.choose k < 3 * 2 ^ n := by
  have htail : ∑ k ∈ Finset.range (n / 2 + D + 1), n.choose k ≤
      (∑ k ∈ Finset.range (n / 2 + 1), n.choose k) + D * n.choose (n / 2) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n / 2 + 1 ≤ n / 2 + D + 1)]
    refine Nat.add_le_add_left ?_ _
    calc ∑ k ∈ Finset.Ico (n / 2 + 1) (n / 2 + D + 1), n.choose k
        ≤ ∑ _k ∈ Finset.Ico (n / 2 + 1) (n / 2 + D + 1), n.choose (n / 2) :=
          Finset.sum_le_sum fun k _ => Nat.choose_le_middle k n
      _ = D * n.choose (n / 2) := by simp
  have hhalf := two_mul_sum_choose_half_le n
  have h2sum : 2 * ∑ k ∈ Finset.range (n / 2 + D + 1), n.choose k ≤
      2 ^ n + (2 * D + 1) * n.choose (n / 2) := by
    nlinarith
  have hmid_pos : 0 < n.choose (n / 2) := Nat.choose_pos (Nat.div_le_self n 2)
  have hsq : (4 * (D + 1) * n.choose (n / 2)) ^ 2 < (2 ^ n) ^ 2 := by
    calc (4 * (D + 1) * n.choose (n / 2)) ^ 2
        = (16 * (D + 1) ^ 2) * (n.choose (n / 2)) ^ 2 := by ring
      _ < n * (n.choose (n / 2)) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right hn (pow_pos hmid_pos 2)
      _ ≤ (2 ^ n) ^ 2 := mul_centralBinom_sq_le n
  have hlin : 4 * (D + 1) * n.choose (n / 2) < 2 ^ n := by
    by_contra hge
    push Not at hge
    have hsq_ge := Nat.pow_le_pow_left hge 2
    omega
  have h4D : 2 * (2 * D + 1) * n.choose (n / 2) ≤ 4 * (D + 1) * n.choose (n / 2) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-! ## 5. Unified Smolensky Linear-Algebra Rank Bound Over ANY Field `K` -/

private theorem card_lowSubsets (n B : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ B).card =
      ∑ k ∈ Finset.range (B + 1), n.choose k := by
  classical
  have hEq : (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ B) =
      (Finset.range (B + 1)).biUnion
        (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨S.card, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hEq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have hi := (Finset.mem_powersetCard.mp hSi).2
    have hj := (Finset.mem_powersetCard.mp hSj).2
    exact hij (hi.symm.trans hj)

/-- **Unified Smolensky Rank Bound (`smolensky_card_le`):**
Over ANY field `K` and ANY two distinct nonzero elements `u₀, u₁ ∈ K`, let `y b := if b then u₁ else u₀`.
If a polynomial `Q : MvPolynomial (Fin n) K` of total degree `≤ D` agrees with the full product
`∏ i : Fin n, y (x i)` on every input `x ∈ A`, then every function `A → K` lies in the span of
multilinear monomials of degree `≤ n / 2 + D`, and hence `A.card ≤ ∑ k ≤ n / 2 + D, n.choose k`. -/
theorem smolensky_card_le {K : Type*} [Field K] {n D : ℕ}
    (u₀ u₁ : K) (hne : u₀ ≠ u₁) (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0)
    (A : Finset (Fin n → Bool))
    (Q : MvPolynomial (Fin n) K) (hQdeg : Q.totalDegree ≤ D)
    (hQagree : ∀ x ∈ A,
      Q.eval (fun i => if x i then u₁ else u₀) = ∏ i : Fin n, (if x i then u₁ else u₀)) :
    A.card ≤ ∑ k ∈ Finset.range (n / 2 + D + 1), n.choose k := by
  classical
  let y : Bool → K := fun b => if b then u₁ else u₀
  have hy_ne : ∀ b : Bool, y b ≠ 0 := by
    intro b; cases b <;> simp [y, hu₀, hu₁]
  have hy_sq : ∀ b : Bool, y b ^ 2 = (u₀ + u₁) * y b - u₀ * u₁ := by
    intro b; cases b <;> simp [y] <;> ring
  have hy_inv : ∀ b : Bool, (y b)⁻¹ = (u₀ * u₁)⁻¹ * (u₀ + u₁) - (u₀ * u₁)⁻¹ * y b := by
    intro b
    cases b
    · simp only [y, Bool.false_eq_true, ↓reduceIte]
      field_simp [hu₀, hu₁]
      ring
    · simp only [y, ↓reduceIte]
      field_simp [hu₀, hu₁]
      ring
  have hy_pow_lin : ∀ e : ℕ, ∃ c₀ c₁ : K, ∀ b : Bool, y b ^ e = c₀ + c₁ * y b := by
    intro e
    induction e with
    | zero => exact ⟨1, 0, fun _ => by simp⟩
    | succ e ih =>
        rcases ih with ⟨c₀, c₁, h⟩
        refine ⟨-(c₁ * u₀ * u₁), c₀ + c₁ * (u₀ + u₁), fun b => ?_⟩
        rw [pow_succ, h b]
        have hsq := hy_sq b
        calc (c₀ + c₁ * y b) * y b = c₀ * y b + c₁ * y b ^ 2 := by ring
          _ = c₀ * y b + c₁ * ((u₀ + u₁) * y b - u₀ * u₁) := by rw [hsq]
          _ = -(c₁ * u₀ * u₁) + (c₀ + c₁ * (u₀ + u₁)) * y b := by ring
  let Low : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ n / 2 + D
  let monA : Finset (Fin n) → (A → K) := fun S x => ∏ i ∈ S, y (x.1 i)
  let v : Low → (A → K) := fun S => monA S.1
  let W : Submodule K (A → K) := Submodule.span K (Set.range v)
  -- Helper: any polynomial `R` evaluates on `A` into the span of `{monA T | T.card ≤ R.totalDegree}`.
  have hpoly_in_span : ∀ (R : MvPolynomial (Fin n) K) (M : Submodule K (A → K)),
      (∀ T : Finset (Fin n), T.card ≤ R.totalDegree → monA T ∈ M) →
      (fun x : A => R.eval (fun i => y (x.1 i))) ∈ M := by
    intro R M hM
    have hR : (fun x : A => R.eval (fun i => y (x.1 i))) =
        ∑ d ∈ R.support, R.coeff d •
          (fun x : A => ∏ i ∈ d.support, y (x.1 i) ^ d i) := by
      funext x
      conv_lhs => rw [MvPolynomial.as_sum R]
      rw [map_sum]
      simp only [MvPolynomial.eval_monomial, Finsupp.prod, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hR]
    refine M.sum_mem fun d hd => M.smul_mem _ ?_
    choose c₀ c₁ hc using fun i : Fin n => hy_pow_lin (d i)
    have hprod_exp : (fun x : A => ∏ i ∈ d.support, y (x.1 i) ^ d i) =
        ∑ T ∈ d.support.powerset,
          ((∏ i ∈ T, c₁ i) * (∏ i ∈ d.support \ T, c₀ i)) • monA T := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monA]
      calc ∏ i ∈ d.support, y (x.1 i) ^ d i
          = ∏ i ∈ d.support, (c₁ i * y (x.1 i) + c₀ i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hc i (x.1 i), add_comm]
        _ = ∑ T ∈ d.support.powerset,
              (∏ i ∈ T, (c₁ i * y (x.1 i))) * (∏ i ∈ d.support \ T, c₀ i) :=
            Finset.prod_add _ _ _
        _ = ∑ T ∈ d.support.powerset,
              (∏ i ∈ T, c₁ i) * (∏ i ∈ d.support \ T, c₀ i) * (∏ i ∈ T, y (x.1 i)) := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.prod_mul_distrib]
            ring
    rw [hprod_exp]
    refine M.sum_mem fun T hT => M.smul_mem _ (hM T ?_)
    have hTsub : T ⊆ d.support := Finset.mem_powerset.mp hT
    have hcard_le_sum : d.support.card ≤ d.sum fun _ k => k := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun i hi => ?_
      have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      omega
    have hsum_le_deg : (d.sum fun _ k => k) ≤ R.totalDegree := by
      unfold MvPolynomial.totalDegree
      exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hd
    exact le_trans (Finset.card_le_card hTsub) (le_trans hcard_le_sum hsum_le_deg)
  -- Step 1: EVERY monomial `monA S` (even of high degree `> n / 2 + D`) lies in `W`!
  have hmon_mem : ∀ S : Finset (Fin n), monA S ∈ W := by
    intro S
    by_cases hlow : S.card ≤ n / 2 + D
    · exact Submodule.subset_span ⟨⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hlow⟩⟩, rfl⟩
    · -- High degree: `S.card > n / 2 + D ≥ n / 2`, so `Sᶜ.card ≤ n / 2`!
      have hcompl_card : Sᶜ.card ≤ n / 2 := by
        have htot : S.card + Sᶜ.card = n := by
          rw [Finset.card_add_card_compl, Fintype.card_fin]
        omega
      let a₀ : K := (u₀ * u₁)⁻¹ * (u₀ + u₁)
      let a₁ : K := (u₀ * u₁)⁻¹
      let P_compl : MvPolynomial (Fin n) K :=
        ∏ i ∈ Sᶜ, (MvPolynomial.C a₀ - MvPolynomial.C a₁ * MvPolynomial.X i)
      let R : MvPolynomial (Fin n) K := Q * P_compl
      have hRdeg : R.totalDegree ≤ n / 2 + D := by
        have hprod_deg : P_compl.totalDegree ≤ Sᶜ.card := by
          calc P_compl.totalDegree
              ≤ ∑ i ∈ Sᶜ, (MvPolynomial.C a₀ - MvPolynomial.C a₁ * MvPolynomial.X i).totalDegree :=
                MvPolynomial.totalDegree_finsetProd Sᶜ _
            _ ≤ ∑ _i ∈ Sᶜ, 1 := by
                refine Finset.sum_le_sum fun i _ => ?_
                refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
                · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
                · calc (MvPolynomial.C a₁ * MvPolynomial.X i).totalDegree
                      ≤ (MvPolynomial.C a₁).totalDegree + (MvPolynomial.X i).totalDegree :=
                        MvPolynomial.totalDegree_mul _ _
                    _ = 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
            _ = Sᶜ.card := by simp
        calc R.totalDegree
            ≤ Q.totalDegree + P_compl.totalDegree := MvPolynomial.totalDegree_mul _ _
          _ ≤ D + Sᶜ.card := Nat.add_le_add hQdeg hprod_deg
          _ ≤ n / 2 + D := by omega
      have hReq : monA S = fun x : A => R.eval (fun i => y (x.1 i)) := by
        funext x
        simp only [R, P_compl, a₀, a₁, monA, map_mul, map_prod, map_sub,
          MvPolynomial.eval_C, MvPolynomial.eval_X]
        rw [hQagree x.1 x.2, ← Finset.prod_mul_prod_compl S (fun i => y (x.1 i)), mul_assoc]
        have hcancel : (∏ i ∈ Sᶜ, y (x.1 i)) *
            (∏ i ∈ Sᶜ, ((u₀ * u₁)⁻¹ * (u₀ + u₁) - (u₀ * u₁)⁻¹ * y (x.1 i))) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun i _ => ?_
          rw [← hy_inv (x.1 i), mul_inv_cancel₀ (hy_ne (x.1 i))]
        rw [hcancel, mul_one]
      rw [hReq]
      refine hpoly_in_span R W fun T hT => ?_
      exact Submodule.subset_span
        ⟨⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, le_trans hT hRdeg⟩⟩, rfl⟩
  -- Step 2: EVERY function `f : A → K` is a linear combination of Lagrange indicators, hence in `W`!
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro f _
    let δ : A → (A → K) := fun a x => if x = a then 1 else 0
    have hf_eq : f = ∑ a : A, f a • δ a := by
      funext x
      simp [δ, Finset.sum_apply, Pi.smul_apply]
    rw [hf_eq]
    refine W.sum_mem fun a _ => W.smul_mem _ ?_
    let L : MvPolynomial (Fin n) K :=
      ∏ i : Fin n, MvPolynomial.C (u₀ - u₁)⁻¹ *
        if a.1 i then (MvPolynomial.C u₀ - MvPolynomial.X i)
        else (MvPolynomial.X i - MvPolynomial.C u₁)
    have hL_eq : δ a = fun x : A => L.eval (fun i => y (x.1 i)) := by
      funext x
      have hdiff_ne : u₀ - u₁ ≠ 0 := sub_ne_zero.mpr hne
      simp only [L, map_prod, map_mul, MvPolynomial.eval_C]
      by_cases hxa : x = a
      · subst hxa
        simp only [δ, ↓reduceIte]
        refine (Finset.prod_eq_one fun i _ => ?_).symm
        cases h : x.1 i <;> simp [y, h, inv_mul_cancel₀ hdiff_ne]
      · simp only [δ, hxa, ↓reduceIte]
        have hne_val : x.1 ≠ a.1 := fun h => hxa (Subtype.ext h)
        have hex : ∃ i : Fin n, x.1 i ≠ a.1 i := by
          by_contra hall
          push Not at hall
          exact hne_val (funext hall)
        rcases hex with ⟨i, hi⟩
        refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
        cases hx : x.1 i <;> cases ha : a.1 i
        · exact absurd (hx.trans ha.symm) hi
        · simp [y, hx]
        · simp [y, hx]
        · exact absurd (hx.trans ha.symm) hi
    rw [hL_eq]
    exact hpoly_in_span L W fun T _ => hmon_mem T
  -- Step 3: Compare `Module.finrank K` via surjective `Fintype.linearCombination K v`!
  have hsurj : Function.Surjective (Fintype.linearCombination K v) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact hW_top
  have hrank := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe] at hrank
  rwa [card_lowSubsets] at hrank

/-! ## 6. Parity ∉ `AC⁰[q]` for Every Odd Prime `q` -/

/-- Over any odd prime field `ZMod q`, every degree-`≤ D` polynomial disagrees with `parityFn n`
on strictly more than `(1 / 4) * 2 ^ n` inputs whenever `16 * (D + 1) ^ 2 < n`. -/
theorem parity_poly_inapprox {n q D : ℕ} [Fact q.Prime] (hq : Odd q)
    (hn : 16 * (D + 1) ^ 2 < n) (P : MvPolynomial (Fin n) (ZMod q)) (hdeg : P.totalDegree ≤ D) :
    2 ^ n < 4 * (Finset.univ.filter fun x : Fin n → Bool =>
      P.eval (boolToZMod ∘ x) ≠ boolToZMod (parityFn n x)).card := by
  classical
  have hq_ne2 : q ≠ 2 := by rcases hq with ⟨k, rfl⟩; omega
  have htwo_ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ q := (Fact.out : q.Prime).two_le
    omega
  have h1_ne_neg1 : (1 : ZMod q) ≠ (-1 : ZMod q) := by
    intro h
    apply htwo_ne
    have : (1 : ZMod q) + 1 = 0 := by
      calc (1 : ZMod q) + 1 = 1 + (-1) := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel 1
    simpa [one_add_one_eq_two] using this
  let A : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x : Fin n → Bool => P.eval (boolToZMod ∘ x) = boolToZMod (parityFn n x)
  let g : Fin n → MvPolynomial (Fin n) (ZMod q) :=
    fun i => MvPolynomial.C (2 : ZMod q)⁻¹ * (1 - MvPolynomial.X i)
  have hg_deg : ∀ i : Fin n, (g i).totalDegree ≤ 1 := by
    intro i
    have hsub : (1 - MvPolynomial.X i : MvPolynomial (Fin n) (ZMod q)).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) (by rw [MvPolynomial.totalDegree_X]))
    calc (g i).totalDegree
        ≤ (MvPolynomial.C (2 : ZMod q)⁻¹ : MvPolynomial (Fin n) (ZMod q)).totalDegree +
            (1 - MvPolynomial.X i : MvPolynomial (Fin n) (ZMod q)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = (1 - MvPolynomial.X i : MvPolynomial (Fin n) (ZMod q)).totalDegree := by
          rw [MvPolynomial.totalDegree_C, zero_add]
      _ ≤ 1 := hsub
  let Q : MvPolynomial (Fin n) (ZMod q) :=
    1 - MvPolynomial.C (2 : ZMod q) * MvPolynomial.eval₂ (MvPolynomial.C.comp (RingHom.id _)) g P
  have hQdeg : Q.totalDegree ≤ D := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) ?_)
    calc (MvPolynomial.C (2 : ZMod q) *
            MvPolynomial.eval₂ (MvPolynomial.C.comp (RingHom.id _)) g P).totalDegree
        ≤ (MvPolynomial.C (2 : ZMod q)).totalDegree +
            (MvPolynomial.eval₂ (MvPolynomial.C.comp (RingHom.id _)) g P).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = (MvPolynomial.eval₂ (MvPolynomial.C.comp (RingHom.id _)) g P).totalDegree := by simp
      _ ≤ P.totalDegree := totalDegree_eval₂_C_le (RingHom.id _) g P hg_deg
      _ ≤ D := hdeg
  have hQagree : ∀ x ∈ A,
      Q.eval (fun i => if x i then (-1 : ZMod q) else 1) =
        ∏ i : Fin n, (if x i then (-1 : ZMod q) else (1 : ZMod q)) := by
    intro x hx
    have hPx : P.eval (boolToZMod ∘ x) = boolToZMod (parityFn n x) := (Finset.mem_filter.mp hx).2
    have hgeval : (fun i : Fin n => (g i).eval (fun j => if x j then (-1 : ZMod q) else 1)) =
        (boolToZMod ∘ x) := by
      funext i
      simp only [g, map_mul, map_sub, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Function.comp_apply]
      cases x i
      · simp [boolToZMod]
      · simp only [↓reduceIte, boolToZMod, sub_neg_eq_add, one_add_one_eq_two]
        exact inv_mul_cancel₀ htwo_ne
    have hevalQ : Q.eval (fun i => if x i then (-1 : ZMod q) else 1) =
        1 - 2 * boolToZMod (parityFn n x) := by
      simp only [Q, map_sub, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_eval₂]
      have hcomp : (MvPolynomial.eval (fun i => if x i then (-1 : ZMod q) else 1)).comp
          (MvPolynomial.C.comp (RingHom.id (ZMod q))) = RingHom.id (ZMod q) := by
        ext a; simp
      rw [hcomp, hgeval]
      change 1 - 2 * P.eval (boolToZMod ∘ x) = 1 - 2 * boolToZMod (parityFn n x)
      rw [hPx]
    rw [hevalQ, ← modRFn_two_eq_parityFn, modRFn, finRange_countP_eq_sum]
    have hprod : ∏ i : Fin n, (if x i then (-1 : ZMod q) else (1 : ZMod q)) =
        (-1 : ZMod q) ^ (∑ i : Fin n, if x i = true then 1 else 0) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases x i <;> simp
    rw [hprod]
    generalize (∑ i : Fin n, if x i = true then 1 else 0) = c
    rcases Nat.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hdec : decide ((k + k) % 2 ≠ 0) = false := decide_eq_false (by omega)
      rw [hdec, ← two_mul, pow_mul]
      simp [boolToZMod]
    · have hdec : decide ((2 * k + 1) % 2 ≠ 0) = true := decide_eq_true (by omega)
      have hpow : (-1 : ZMod q) ^ (2 * k + 1) = -1 := by
        rw [pow_succ, pow_mul]
        simp
      rw [hdec, hpow]
      simp only [boolToZMod, ↓reduceIte]
      ring
  have hA_le := smolensky_card_le (1 : ZMod q) (-1 : ZMod q) h1_ne_neg1 one_ne_zero
    (neg_ne_zero.mpr one_ne_zero) A Q hQdeg hQagree
  have hA_lt : 4 * A.card < 3 * 2 ^ n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 4 hA_le) (sum_choose_lt_three_fourths hn)
  have hdisj_eq : (Finset.univ.filter fun x : Fin n → Bool =>
      P.eval (boolToZMod ∘ x) ≠ boolToZMod (parityFn n x)) = Finset.univ \ A := by
    ext x; simp [A]
  have hcompl : A.card + (Finset.univ.filter fun x : Fin n → Bool =>
      P.eval (boolToZMod ∘ x) ≠ boolToZMod (parityFn n x)).card = 2 ^ n := by
    rw [hdisj_eq, add_comm]
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simpa [Fintype.card_fun] using h
  omega

/-- **Razborov–Smolensky Exponential Lower Bound for `Parity` in `AC⁰[q]` (`7/8`-Approximate):**
For EVERY odd prime `q`, every depth `d`, every `r ≥ 1`, and every `n` with
`16 * ((r * (q - 1)) ^ d + 1) ^ 2 < n`, every depth-`d` layered-DAG `AC⁰[q]` circuit agreeing
with `Parity n` on at least `7/8` of all `2 ^ n` inputs must have **`q ^ r ≤ 8 * C.size`**
(i.e. `C.size = 2 ^ Ω(n ^ (1 / (2 * d)))`). -/
theorem parity_approx_not_in_AC0Mod {n d q r : ℕ} [Fact q.Prime] (hq : Odd q)
    (hr : 1 ≤ r) (hn : 16 * ((r * (q - 1)) ^ d + 1) ^ 2 < n)
    (C : AC0ModCircuit n d q)
    (happrox : 8 * (Finset.univ.filter fun x : Fin n → Bool => C.eval x ≠ parityFn n x).card ≤
      2 ^ n) :
    q ^ r ≤ 8 * C.size := by
  have h := ac0mod_floor_of_poly_inapprox (q := q) (denom := 8) (num := 2) (circErr := 1)
    hr (by decide) (parityFn n)
    (fun P hdeg => by
      have h4 := parity_poly_inapprox hq hn P hdeg
      omega)
    C (by simpa using happrox)
  simpa using h

/-- **Razborov–Smolensky Exponential Lower Bound for Exact `Parity` in `AC⁰[q]`:**
For EVERY odd prime `q`, every depth `d`, every `r ≥ 1`, and every `n` with
`16 * ((r * (q - 1)) ^ d + 1) ^ 2 < n`, every depth-`d` layered-DAG `AC⁰[q]` circuit computing
`Parity n` must have **`q ^ r ≤ 8 * C.size`** (`2 ^ Ω(n ^ (1 / (2 * d)))`). -/
theorem parity_not_in_AC0Mod {n d q r : ℕ} [Fact q.Prime] (hq : Odd q)
    (hr : 1 ≤ r) (hn : 16 * ((r * (q - 1)) ^ d + 1) ^ 2 < n)
    (C : AC0ModCircuit n d q) (hcomp : ∀ x : Fin n → Bool, C.eval x = parityFn n x) :
    q ^ r ≤ 8 * C.size := by
  refine parity_approx_not_in_AC0Mod hq hr hn C ?_
  have hemp : (Finset.univ.filter fun x : Fin n → Bool => C.eval x ≠ parityFn n x) = ∅ := by
    ext x; simp [hcomp x]
  simp [hemp]

/-! ## 7. The 4-Element Field `GF4 = 𝔽₂[ω]` & `MOD_3 ∉ AC⁰[2]` (With Unbounded `XOR` Gates!) -/

/-- The 4-element finite field `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)`, represented as `c0 + c1 * ω`
with `c0, c1 : Bool`. -/
structure GF4 where
  c0 : Bool
  c1 : Bool
deriving DecidableEq

namespace GF4

def zero : GF4 := ⟨false, false⟩
def one : GF4 := ⟨true, false⟩
def omega : GF4 := ⟨false, true⟩
def omega2 : GF4 := ⟨true, true⟩

def add (x y : GF4) : GF4 := ⟨xor x.c0 y.c0, xor x.c1 y.c1⟩

def mul (x y : GF4) : GF4 :=
  ⟨xor (x.c0 && y.c0) (x.c1 && y.c1),
   xor (xor (x.c0 && y.c1) (x.c1 && y.c0)) (x.c1 && y.c1)⟩

def inv (x : GF4) : GF4 := ⟨xor x.c0 x.c1, x.c1⟩

instance : Zero GF4 := ⟨zero⟩
instance : One GF4 := ⟨one⟩
instance : Add GF4 := ⟨add⟩
instance : Neg GF4 := ⟨id⟩
instance : Sub GF4 := ⟨add⟩
instance : Mul GF4 := ⟨mul⟩
instance : Inv GF4 := ⟨inv⟩

instance : CommRing GF4 where
  add_assoc := by rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  zero_add := by rintro ⟨_|_, _|_⟩ <;> rfl
  add_zero := by rintro ⟨_|_, _|_⟩ <;> rfl
  add_comm := by rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  neg_add_cancel := by rintro ⟨_|_, _|_⟩ <;> rfl
  sub_eq_add_neg := by rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  mul_assoc := by rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  one_mul := by rintro ⟨_|_, _|_⟩ <;> rfl
  mul_one := by rintro ⟨_|_, _|_⟩ <;> rfl
  zero_mul := by rintro ⟨_|_, _|_⟩ <;> rfl
  mul_zero := by rintro ⟨_|_, _|_⟩ <;> rfl
  mul_comm := by rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  left_distrib := by rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  right_distrib := by rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Field GF4 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by rintro ⟨_|_, _|_⟩ h <;> first | exact absurd rfl h | rfl
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- Minimal polynomial identity in `𝔽₄`: `ω² + ω + 1 = 0`. -/
theorem omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by decide

/-- `ω³ = 1` in `𝔽₄`. -/
theorem omega_cube : omega ^ 3 = 1 := by decide

/-- `ω ^ c` depends only on `c % 3`. -/
theorem omega_pow_mod3 (c : ℕ) : omega ^ c = omega ^ (c % 3) := by
  conv_lhs => rw [← Nat.div_add_mod c 3]
  rw [pow_add, pow_mul, omega_cube, one_pow, one_mul]

end GF4

/-- Canonical field embedding `ZMod 2 →+* GF4`. -/
def zmod2ToGF4 : ZMod 2 →+* GF4 where
  toFun z := if z = 0 then 0 else 1
  map_one' := by decide
  map_mul' := by intro x y; fin_cases x <;> fin_cases y <;> rfl
  map_zero' := by decide
  map_add' := by intro x y; fin_cases x <;> fin_cases y <;> rfl

/-- Over `ZMod 2`, every degree-`≤ D` polynomial on `n + 1` variables disagrees with
`modRFn 3 (n + 1)` on strictly more than `(1 / 8) * 2 ^ (n + 1)` inputs whenever
`16 * (D + 1) ^ 2 < n`. -/
theorem mod3_poly_inapprox {n D : ℕ} (hn : 16 * (D + 1) ^ 2 < n)
    (P : MvPolynomial (Fin (n + 1)) (ZMod 2)) (hdeg : P.totalDegree ≤ D) :
    2 ^ (n + 1) < 8 * (Finset.univ.filter fun z : Fin (n + 1) → Bool =>
      P.eval (boolToZMod ∘ z) ≠ boolToZMod (modRFn 3 (n + 1) z)).card := by
  classical
  -- Restrict `P` to `x_last = 0` (`P₀`) and `x_last = 1` (`P₁`) and lift simultaneously to `GF4`
  -- with variable substitution `x_i ↦ ω * (1 + y_i)` (mapping `y_i ∈ {1, ω}` back to `{0, 1}`).
  let g₀ : Fin (n + 1) → MvPolynomial (Fin n) GF4 :=
    Fin.lastCases 0 (fun i => MvPolynomial.C GF4.omega * (1 + MvPolynomial.X i))
  let g₁ : Fin (n + 1) → MvPolynomial (Fin n) GF4 :=
    Fin.lastCases 1 (fun i => MvPolynomial.C GF4.omega * (1 + MvPolynomial.X i))
  have hvar_deg : ∀ i : Fin n,
      (MvPolynomial.C GF4.omega * (1 + MvPolynomial.X i) : MvPolynomial (Fin n) GF4).totalDegree ≤
        1 := by
    intro i
    have hadd : (1 + MvPolynomial.X i : MvPolynomial (Fin n) GF4).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) (by rw [MvPolynomial.totalDegree_X]))
    calc (MvPolynomial.C GF4.omega * (1 + MvPolynomial.X i)).totalDegree
        ≤ (MvPolynomial.C GF4.omega).totalDegree + (1 + MvPolynomial.X i).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = (1 + MvPolynomial.X i).totalDegree := by simp
      _ ≤ 1 := hadd
  have hg₀_deg : ∀ j : Fin (n + 1), (g₀ j).totalDegree ≤ 1 := fun j => by
    refine Fin.lastCases ?_ ?_ j
    · simp [g₀]
    · intro i; simpa [g₀] using hvar_deg i
  have hg₁_deg : ∀ j : Fin (n + 1), (g₁ j).totalDegree ≤ 1 := fun j => by
    refine Fin.lastCases ?_ ?_ j
    · simp [g₁]
    · intro i; simpa [g₁] using hvar_deg i
  let Q₀ : MvPolynomial (Fin n) GF4 := MvPolynomial.eval₂ (MvPolynomial.C.comp zmod2ToGF4) g₀ P
  let Q₁ : MvPolynomial (Fin n) GF4 := MvPolynomial.eval₂ (MvPolynomial.C.comp zmod2ToGF4) g₁ P
  -- Affine combination `Q := ω² * Q₀ + Q₁` matches `ω ^ (popcount x) = ∏ i, y_i` on the good set!
  let Q : MvPolynomial (Fin n) GF4 := MvPolynomial.C GF4.omega2 * Q₀ + Q₁
  have hQdeg : Q.totalDegree ≤ D := by
    have hQ₀ : Q₀.totalDegree ≤ D := le_trans (totalDegree_eval₂_C_le zmod2ToGF4 g₀ P hg₀_deg) hdeg
    have hQ₁ : Q₁.totalDegree ≤ D := le_trans (totalDegree_eval₂_C_le zmod2ToGF4 g₁ P hg₁_deg) hdeg
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ hQ₁)
    calc (MvPolynomial.C GF4.omega2 * Q₀).totalDegree
        ≤ (MvPolynomial.C GF4.omega2).totalDegree + Q₀.totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = Q₀.totalDegree := by simp
      _ ≤ D := hQ₀
  let snocF (x : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool := Fin.snoc x b
  let E₀ : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x =>
      P.eval (boolToZMod ∘ snocF x false) ≠ boolToZMod (modRFn 3 (n + 1) (snocF x false))
  let E₁ : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x =>
      P.eval (boolToZMod ∘ snocF x true) ≠ boolToZMod (modRFn 3 (n + 1) (snocF x true))
  let A : Finset (Fin n → Bool) := Finset.univ \ (E₀ ∪ E₁)
  -- Helper: evaluating `Q₀` / `Q₁` at `y ∘ x` equals `zmod2ToGF4 (P.eval (boolToZMod ∘ snocF x b))`.
  have hQ_eval : ∀ (b : Bool) (g : Fin (n + 1) → MvPolynomial (Fin n) GF4),
      g = (if b then g₁ else g₀) →
      ∀ x : Fin n → Bool,
        (MvPolynomial.eval₂ (MvPolynomial.C.comp zmod2ToGF4) g P).eval
            (fun i => if x i then GF4.omega else 1) =
          zmod2ToGF4 (P.eval (boolToZMod ∘ snocF x b)) := by
    intro b g hg x
    rw [MvPolynomial.eval_eval₂]
    have hcomp : (MvPolynomial.eval (fun i => if x i then GF4.omega else (1 : GF4))).comp
        (MvPolynomial.C.comp zmod2ToGF4) = zmod2ToGF4 := by
      ext z; simp
    rw [hcomp]
    have hvars : (fun j : Fin (n + 1) =>
        (g j).eval (fun i => if x i then GF4.omega else (1 : GF4))) =
        fun j => zmod2ToGF4 (boolToZMod (snocF x b j)) := by
      funext j
      rw [hg]
      refine Fin.lastCases ?_ ?_ j
      · cases b <;> simp [g₀, g₁, snocF, boolToZMod, zmod2ToGF4]
      · intro i
        have hgi : (if b then g₁ else g₀) i.castSucc =
            MvPolynomial.C GF4.omega * (1 + MvPolynomial.X i) := by
          cases b <;> simp [g₀, g₁]
        rw [hgi]
        simp only [snocF, Fin.snoc_castSucc, map_mul, map_add, map_one,
          MvPolynomial.eval_C, MvPolynomial.eval_X]
        cases x i
        · show GF4.omega * (1 + 1) = zmod2ToGF4 (boolToZMod false); decide
        · show GF4.omega * (1 + GF4.omega) = zmod2ToGF4 (boolToZMod true); decide
    rw [hvars]
    exact (MvPolynomial.hom_eval₂ P (RingHom.id (ZMod 2)) zmod2ToGF4 (boolToZMod ∘ snocF x b)).symm
  have hQagree : ∀ x ∈ A,
      Q.eval (fun i => if x i then GF4.omega else 1) =
        ∏ i : Fin n, (if x i then GF4.omega else (1 : GF4)) := by
    intro x hx
    have hnot : x ∉ E₀ ∪ E₁ := (Finset.mem_sdiff.mp hx).2
    have hgood₀ : P.eval (boolToZMod ∘ snocF x false) =
        boolToZMod (modRFn 3 (n + 1) (snocF x false)) := by
      by_contra hne
      exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩))
    have hgood₁ : P.eval (boolToZMod ∘ snocF x true) =
        boolToZMod (modRFn 3 (n + 1) (snocF x true)) := by
      by_contra hne
      exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩))
    have hev₀ := hQ_eval false g₀ rfl x
    have hev₁ := hQ_eval true g₁ rfl x
    simp only [Q, map_add, map_mul, MvPolynomial.eval_C]
    rw [hev₀, hev₁, hgood₀, hgood₁]
    set c : ℕ := ∑ i : Fin n, if x i then (1 : ℕ) else 0
    have hcnt₀ : (List.finRange (n + 1)).countP (fun j => snocF x false j) = c := by
      rw [finRange_countP_eq_sum, Fin.sum_univ_castSucc]
      simp [snocF, c]
    have hcnt₁ : (List.finRange (n + 1)).countP (fun j => snocF x true j) = c + 1 := by
      rw [finRange_countP_eq_sum, Fin.sum_univ_castSucc]
      simp [snocF, c]
    have hprod : ∏ i : Fin n, (if x i then GF4.omega else (1 : GF4)) = GF4.omega ^ c := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases x i <;> simp
    rw [hprod, GF4.omega_pow_mod3 c, modRFn, modRFn, hcnt₀, hcnt₁]
    have hlt3 : c % 3 < 3 := Nat.mod_lt c (by decide)
    rcases (by omega : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2) with h0 | h1 | h2
    · have h1' : (c + 1) % 3 = 1 := by omega
      rw [h0, h1']
      decide
    · have h2' : (c + 1) % 3 = 2 := by omega
      rw [h1, h2']
      decide
    · have h0' : (c + 1) % 3 = 0 := by omega
      rw [h2, h0']
      decide
  -- Apply the unified Smolensky rank bound over `GF4`!
  have hA_le := smolensky_card_le (1 : GF4) GF4.omega (by decide) (by decide) (by decide)
    A Q hQdeg hQagree
  have hA_lt : 4 * A.card < 3 * 2 ^ n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 4 hA_le) (sum_choose_lt_three_fourths hn)
  -- Relate `E₀.card + E₁.card` to total disagreements of `P` on `Fin (n + 1) → Bool`!
  let E_all : Finset (Fin (n + 1) → Bool) :=
    Finset.univ.filter fun z => P.eval (boolToZMod ∘ z) ≠ boolToZMod (modRFn 3 (n + 1) z)
  have hE_eq : E₀.card + E₁.card = E_all.card := by
    let splitEquiv : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => snocF p.1 p.2
        invFun := fun z => (Fin.init z, z (Fin.last n))
        left_inv := fun ⟨x, b⟩ => Prod.ext (by ext i; simp [snocF, Fin.init]) (by simp [snocF])
        right_inv := fun z => by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp [snocF]
          · intro i; simp [snocF, Fin.init] }
    let E_prod : Finset ((Fin n → Bool) × Bool) :=
      Finset.univ.filter fun p =>
        P.eval (boolToZMod ∘ snocF p.1 p.2) ≠ boolToZMod (modRFn 3 (n + 1) (snocF p.1 p.2))
    have hcard_prod : E_prod.card = E_all.card := by
      refine Finset.card_bij (fun p _ => splitEquiv p) ?_ ?_ ?_
      · intro p hp
        simpa [E_all, E_prod, splitEquiv] using hp
      · intro p₁ _ p₂ _ h; exact splitEquiv.injective h
      · intro z hz
        refine ⟨splitEquiv.symm z, ?_, splitEquiv.apply_symm_apply z⟩
        have hmem := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heq : snocF (splitEquiv.symm z).1 (splitEquiv.symm z).2 = z :=
          splitEquiv.apply_symm_apply z
        rwa [heq]
    have hsplit_prod : E_prod = (E₀ ×ˢ {false}) ∪ (E₁ ×ˢ {true}) := by
      ext ⟨x, b⟩
      cases b <;> simp [E_prod, E₀, E₁]
    have hdisj : Disjoint (E₀ ×ˢ ({false} : Finset Bool)) (E₁ ×ˢ ({true} : Finset Bool)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have hb1 : p.2 = false := Finset.mem_singleton.mp (Finset.mem_product.mp h1).2
      have hb2 : p.2 = true := Finset.mem_singleton.mp (Finset.mem_product.mp h2).2
      rw [hb1] at hb2
      cases hb2
    rw [← hcard_prod, hsplit_prod, Finset.card_union_of_disjoint hdisj]
    simp
  have hA_card : A.card + (E₀ ∪ E₁).card = 2 ^ n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (E₀ ∪ E₁))
    simpa [A, Fintype.card_fun] using h1
  have hunion : (E₀ ∪ E₁).card ≤ E₀.card + E₁.card := Finset.card_union_le E₀ E₁
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  change 2 ^ (n + 1) < 8 * E_all.card
  omega

/-- **Smolensky's Exponential Lower Bound for `MOD_3` in `AC⁰[2]` (`15/16`-Approximate):**
For every depth `d`, every `r ≥ 1`, and every `n` with `16 * (r ^ d + 1) ^ 2 < n`, every depth-`d`
layered-DAG `AC⁰[2]` circuit (WITH unbounded-fan-in `XOR` gates!) agreeing with `modRFn 3 (n + 1)`
on at least `15/16` of all `2 ^ (n + 1)` inputs must have **`2 ^ r ≤ 16 * C.size`**
(`2 ^ Ω(n ^ (1 / (2 * d)))`). -/
theorem mod3_approx_not_in_AC0Xor {n d r : ℕ} (hr : 1 ≤ r)
    (hn : 16 * (r ^ d + 1) ^ 2 < n) (C : AC0ModCircuit (n + 1) d 2)
    (happrox : 16 * (Finset.univ.filter fun z : Fin (n + 1) → Bool =>
      C.eval z ≠ modRFn 3 (n + 1) z).card ≤ 2 ^ (n + 1)) :
    2 ^ r ≤ 16 * C.size := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := ac0mod_floor_of_poly_inapprox (q := 2) (denom := 16) (num := 2) (circErr := 1)
    hr (by decide) (modRFn 3 (n + 1))
    (fun P hdeg => by
      have hdeg' : P.totalDegree ≤ r ^ d := by simpa using hdeg
      have h8 := mod3_poly_inapprox hn P hdeg'
      omega)
    C (by simpa using happrox)
  simpa using h

/-- **Smolensky's Exponential Lower Bound for Exact `MOD_3` in `AC⁰[2]` (With Unbounded `XOR`!):**
For every depth `d`, every `r ≥ 1`, and every `n` with `16 * (r ^ d + 1) ^ 2 < n`, every depth-`d`
layered-DAG `AC⁰[2]` circuit (with unbounded-fan-in `OR`, `AND`, and `XOR` gates!) computing
`modRFn 3 (n + 1)` must have **`2 ^ r ≤ 16 * C.size`** (`2 ^ Ω(n ^ (1 / (2 * d)))`). -/
theorem mod3_not_in_AC0Xor {n d r : ℕ} (hr : 1 ≤ r)
    (hn : 16 * (r ^ d + 1) ^ 2 < n) (C : AC0ModCircuit (n + 1) d 2)
    (hcomp : ∀ z : Fin (n + 1) → Bool, C.eval z = modRFn 3 (n + 1) z) :
    2 ^ r ≤ 16 * C.size := by
  refine mod3_approx_not_in_AC0Xor hr hn C ?_
  have hemp : (Finset.univ.filter fun z : Fin (n + 1) → Bool =>
      C.eval z ≠ modRFn 3 (n + 1) z) = ∅ := by
    ext z; simp [hcomp z]
  simp [hemp]

end RhoFloor.AC0ModFloor
