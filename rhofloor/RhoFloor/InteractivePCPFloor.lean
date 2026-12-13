module

public import RhoFloor.BooleanFourierFloor
public import RhoFloor.ExpanderSpectralFloor
public import RhoFloor.ResolutionProofFloor
public import RhoFloor.CircuitDefs
public import RhoFloor.GoldreichLevin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Constant-Query Hadamard PCP (`NP ⊆ PCP(poly(n), O(1))`) & Bitcoin `secp256k1` PCP Bridges

This module formalizes the Arora–Lund–Motwani–Sudan–Szegedy (ALMSS 1992) constant-query Hadamard
probabilistically checkable proof (`PCP`) system from first principles and bridges it directly to
`3-SAT`, general propositional `CNF`, `Cslib` De Morgan Boolean verification circuits, and
Bitcoin's `secp256k1` elliptic curve.

## Structure

1. **Part 1 — Non-Adaptive `PCPVerifier` Model, Parallel Repetition, and `3-SAT → QuadEqF2`:**
   * `PCPVerifier Ω Q A`: finite randomness space `Ω`, fixed constant query count `q : ℕ`,
     non-adaptive query map `queries : Ω → Fin q → Q`, decision predicate
     `decide : Ω → (Fin q → A) → Bool`, exact acceptance probability `acceptProb V π`,
     and `k`-fold independent parallel repetition `repeatPCP V k` satisfying
     `acceptProb (repeatPCP V k) π = (acceptProb V π) ^ k` (`repeatPCP_acceptProb`).
   * `QuadEqF2 n m`: systems of `m` quadratic equations over `𝔽₂ = ZMod 2` in `n` variables
     `∑ p : Fin n × Fin n, Q e p * x p.1 * x p.2 = rhs e` (since `x_i² = x_i` over `𝔽₂`, all
     linear terms are absorbed onto the diagonal `p.1 = p.2`).
   * Explicit NP-completeness reductions `threeSAT_to_quadEqF2` (1 auxiliary variable and 2
     quadratic equations per 3-clause, proved exact in `threeSAT_satisfiable_iff_quadEqF2_satisfiable`)
     and `cnfToThreeCNF` / `cnfToQuadEqF2` for arbitrary-width `ResolutionProofFloor.CNF`.

2. **Part 2 — BLR Linearity, 2-Query Self-Correction, 4-Query Freivalds Tensor Test & 2-Query QuadSat Test:**
   * Directly reuses `BooleanFourierFloor.blr_soundness_linear_distance` to relate BLR rejection
     probability to distance `distToLinearFn` from a Walsh–Hadamard linear function `hadamard a`.
   * Self-correction `selfCorrect f x r := xor (f (vecXor x r)) (f r)` with pointwise error bound
     `selfCorrect_error_le_two_dist`: `Pr_r[selfCorrect f x r ≠ hadamard a x] ≤ 2 * δ`.
   * Freivalds outer-product consistency (`freivalds_outer_product_test`): whenever `M ≠ a ⊗ a`,
     `Pr_{r, s}[(hadamard a r && hadamard a s) ≠ hadamard M (outerProd r s)] ≥ 1 / 4`, yielding
     the 4-query self-corrected tensor test bound `tensorTest_soundness`:
     `tensorTestRejectProb A B ≥ 1 / 4 - 2 * δ_A - 2 * δ_B`.
   * 2-query random linear combination test `quadSat_test_soundness`: if `a` fails `inst`,
     `quadSatTestRejectProb inst B ≥ 1 / 2 - 2 * δ_B`.

3. **Part 3 — Unified 4-Query Hadamard PCP (`hadamard_pcp_complete`, `hadamard_pcp_sound`):**
   * `hadamardPCP (inst : QuadEqF2 n m)` selects 1 of the 4 sub-tests uniformly at random using a
     product randomness space, making exactly **`q = 4` non-adaptive queries** independent of `n, m`.
   * Completeness `1` (`hadamard_pcp_complete`) and unconditional soundness `≤ 79 / 80`
     (`hadamard_pcp_sound`, threshold `δ = 1 / 20`).
   * `56`-fold parallel repetition (`hadamard_pcp_amplified_half`) achieves soundness `≤ 1 / 2`
     in `224` constant queries; composition with `threeSAT_to_quadEqF2` gives
     `threeSAT_has_const_query_pcp` and `threeSAT_has_const_query_pcp_half`.

4. **Part 4 — `Cslib` `BoolCircuit` Compilation & Concrete Bitcoin `secp256k1` Constant-Query PCPs:**
   * `boolCircuit_to_quadEqF2` and `boolCircuitWithPub_to_quadEqF2` compile any `Cslib` De Morgan
     Boolean verification circuit (with optional fixed public input) directly into `QuadEqF2`
     using 1 variable and 1 quadratic equation per gate.
   * `secp256k1_circuit_verifier_const_query_pcp` & `secp256k1_dlog_verifier_const_query_pcp`:
     4-query PCPs (completeness `1`, soundness `≤ 79 / 80`) for any `Cslib` witness-verification
     circuit on `secp256k1` public keys (`encodeSecpPoint Q`).
   * `secp256k1_expander_const_query_pcp` & `secp256k1_paley_cayley_const_query_pcp`:
     4-query PCPs (and 224-query `≤ 1/2`-soundness PCPs) for `ExpanderSpectralFloor.secp256k1ExpanderCNF`,
     certifying soundness `≤ 79 / 80` against every purported proof on the same unsatisfiable
     `secp256k1` expander curve-sum formulas that force exponential general-DAG Resolution proofs.

## Honest Scope Note

This module formalizes the **exponential-length Hadamard PCP** (`NP ⊆ PCP(poly(N), O(1))`), where
for an `N`-variable quadratic system the verifier uses `O(N² + m)` random bits and `4` proof
queries into a Hadamard proof of length `2^N + 2^(N²)`. Obtaining the **polynomial-length PCP
Theorem** (`NP = PCP(O(log N), O(1))`) additionally requires low-degree testing / proof
composition (ALMSS 1992) or spectral gap amplification (Dinur 2007), which are outside the scope
of this module.
-/

@[expose] public section
noncomputable section

namespace RhoFloor.InteractivePCPFloor

open scoped BigOperators
open RhoFloor.PTFSensitivityFloor (Cube)
open RhoFloor.BooleanFourierFloor
  (expCube mask linearFn blrAcceptProb linearDistance blr_soundness_linear_distance)
open RhoFloor.GoldreichLevin (vecXor basisVec innerProdMod2)
open RhoFloor.ResolutionProofFloor (Lit Clause CNF evalLit evalClause evalCNF Unsat)
open RhoFloor.CircuitDefs (BoolCircuit evalBool encodeSecpPoint decodeNat)

/-! ## Part 1: Non-Adaptive `PCPVerifier` Model & Parallel Repetition -/

/-- A non-adaptive probabilistically checkable proof (PCP) verifier over randomness space `Ω`,
proof index space `Q`, and proof alphabet `A`, making a fixed number `q` of queries per run. -/
structure PCPVerifier (Ω Q A : Type*) where
  /-- Constant number of non-adaptive queries made by the verifier. -/
  q : ℕ
  /-- Non-adaptive query locations determined by the random coins `ω : Ω`. -/
  queries : Ω → Fin q → Q
  /-- Deterministic acceptance predicate given coins `ω` and the `q` proof answers. -/
  decide : Ω → (Fin q → A) → Bool

/-- Whether verifier `V` accepts proof `π` on random coins `ω`. -/
def PCPVerifier.accepts {Ω Q A : Type*} (V : PCPVerifier Ω Q A) (π : Q → A) (ω : Ω) : Bool :=
  V.decide ω (fun i => π (V.queries ω i))

/-- Exact acceptance probability of `V` on proof `π` under uniform random coins `ω : Ω`. -/
def PCPVerifier.acceptProb {Ω Q A : Type*} [Fintype Ω]
    (V : PCPVerifier Ω Q A) (π : Q → A) : ℝ :=
  ((Finset.univ.filter fun ω : Ω => V.accepts π ω = true).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Exact rejection probability of `V` on proof `π` under uniform random coins `ω : Ω`. -/
def PCPVerifier.rejectProb {Ω Q A : Type*} [Fintype Ω]
    (V : PCPVerifier Ω Q A) (π : Q → A) : ℝ :=
  ((Finset.univ.filter fun ω : Ω => V.accepts π ω = false).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Standard completeness-`c` / soundness-`s` PCP specification for a decision property `yes`. -/
def PCPVerifier.HasCompletenessSoundness {Ω Q A : Type*} [Fintype Ω]
    (V : PCPVerifier Ω Q A) (yes : Prop) (c s : ℝ) : Prop :=
  (yes → ∃ π : Q → A, c ≤ V.acceptProb π) ∧
  (¬ yes → ∀ π : Q → A, V.acceptProb π ≤ s)

theorem PCPVerifier.acceptProb_nonneg {Ω Q A : Type*} [Fintype Ω]
    (V : PCPVerifier Ω Q A) (π : Q → A) :
    0 ≤ V.acceptProb π :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem PCPVerifier.acceptProb_le_one {Ω Q A : Type*} [Fintype Ω]
    (V : PCPVerifier Ω Q A) (π : Q → A) :
    V.acceptProb π ≤ 1 := by
  unfold PCPVerifier.acceptProb
  by_cases h0 : Fintype.card Ω = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le (Finset.univ : Finset Ω) _

theorem PCPVerifier.acceptProb_eq_one_of_forall {Ω Q A : Type*} [Fintype Ω] [Nonempty Ω]
    (V : PCPVerifier Ω Q A) (π : Q → A) (h : ∀ ω : Ω, V.accepts π ω = true) :
    V.acceptProb π = 1 := by
  unfold PCPVerifier.acceptProb
  have hf : (Finset.univ.filter fun ω : Ω => V.accepts π ω = true) = Finset.univ :=
    Finset.filter_true_of_mem fun ω _ => h ω
  rw [hf, Finset.card_univ]
  have hne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact div_self hne

theorem PCPVerifier.rejectProb_eq_one_sub_acceptProb {Ω Q A : Type*} [Fintype Ω] [Nonempty Ω]
    (V : PCPVerifier Ω Q A) (π : Q → A) :
    V.rejectProb π = 1 - V.acceptProb π := by
  unfold PCPVerifier.rejectProb PCPVerifier.acceptProb
  have hne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard :
      (Finset.univ.filter fun ω : Ω => V.accepts π ω = true).card +
      (Finset.univ.filter fun ω : Ω => V.accepts π ω = false).card = Fintype.card Ω := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have hpt : ∀ ω : Ω,
        (if V.accepts π ω = true then 1 else 0) + (if V.accepts π ω = false then 1 else 0) = 1 := by
      intro ω
      cases V.accepts π ω <;> decide
    simp [hpt]
  have hcast :
      ((Finset.univ.filter fun ω : Ω => V.accepts π ω = true).card : ℝ) +
      ((Finset.univ.filter fun ω : Ω => V.accepts π ω = false).card : ℝ) =
      (Fintype.card Ω : ℝ) := by exact_mod_cast hcard
  field_simp [hne]
  linarith

/-- `k`-fold independent parallel repetition of a non-adaptive PCP verifier. -/
def repeatPCP {Ω Q A : Type*} (V : PCPVerifier Ω Q A) (k : ℕ) :
    PCPVerifier (Fin k → Ω) Q A where
  q := k * V.q
  queries ω i :=
    let p := finProdFinEquiv.symm i
    V.queries (ω p.1) p.2
  decide ω ans :=
    (List.finRange k).all fun r =>
      V.decide (ω r) (fun j => ans (finProdFinEquiv (r, j)))

theorem repeatPCP_queryCount {Ω Q A : Type*} (V : PCPVerifier Ω Q A) (k : ℕ) :
    (repeatPCP V k).q = k * V.q := rfl

private theorem repeatPCP_accepts_iff {Ω Q A : Type*} (V : PCPVerifier Ω Q A) (k : ℕ)
    (π : Q → A) (ω : Fin k → Ω) :
    (repeatPCP V k).accepts π ω = true ↔ ∀ r : Fin k, V.accepts π (ω r) = true := by
  simp only [PCPVerifier.accepts, repeatPCP, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h r
    simpa [Equiv.symm_apply_apply] using h r
  · intro h r
    simpa [Equiv.symm_apply_apply] using h r

/-- Independent `k`-fold repetition raises exact acceptance probability to the `k`-th power. -/
theorem repeatPCP_acceptProb {Ω Q A : Type*} [Fintype Ω]
    (V : PCPVerifier Ω Q A) (k : ℕ) (π : Q → A) :
    (repeatPCP V k).acceptProb π = (V.acceptProb π) ^ k := by
  unfold PCPVerifier.acceptProb
  let S : Finset Ω := Finset.univ.filter fun ω : Ω => V.accepts π ω = true
  have hset :
      (Finset.univ.filter fun ω : Fin k → Ω => (repeatPCP V k).accepts π ω = true) =
      Fintype.piFinset (fun _ : Fin k => S) := by
    ext ω
    simp [S, repeatPCP_accepts_iff, Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, div_pow]

theorem repeatPCP_complete {Ω Q A : Type*} [Fintype Ω]
    (V : PCPVerifier Ω Q A) (k : ℕ) (π : Q → A) (h : V.acceptProb π = 1) :
    (repeatPCP V k).acceptProb π = 1 := by
  rw [repeatPCP_acceptProb, h, one_pow]

theorem repeatPCP_sound {Ω Q A : Type*} [Fintype Ω]
    (V : PCPVerifier Ω Q A) (k : ℕ) (π : Q → A) {s : ℝ} (h : V.acceptProb π ≤ s) :
    (repeatPCP V k).acceptProb π ≤ s ^ k := by
  rw [repeatPCP_acceptProb]
  exact pow_le_pow_left₀ (V.acceptProb_nonneg π) h k

/-! ## Part 1B: `𝔽₂` Quadratic Systems (`QuadEqF2`) & `3-SAT → QuadEqF2` NP Reduction -/

/-- Canonical embedding `Bool → ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToF2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Canonical projection `ZMod 2 → Bool` (`0 ↦ false`, `1 ↦ true`). -/
def f2ToBool (x : ZMod 2) : Bool := decide (x = 1)

/-- Exhaustion of `ZMod 2`: every element is `0` or `1`. -/
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : a.val < 2 := a.val_lt
  have hval : a = (a.val : ZMod 2) := (ZMod.natCast_zmod_val a).symm
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h0 | h1
  · left; rw [hval, h0]; rfl
  · right; rw [hval, h1]; rfl

theorem f2_mul_self (a : ZMod 2) : a * a = a := by
  rcases zmod2_cases a with rfl | rfl <;> decide

theorem f2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

theorem boolToF2_f2ToBool (a : ZMod 2) : boolToF2 (f2ToBool a) = a := by
  rcases zmod2_cases a with rfl | rfl <;> decide

theorem f2ToBool_boolToF2 (b : Bool) : f2ToBool (boolToF2 b) = b := by
  cases b <;> decide

theorem boolToF2_injective : Function.Injective boolToF2 := by
  intro a b h
  have := congrArg f2ToBool h
  simpa [f2ToBool_boolToF2] using this

theorem f2ToBool_injective : Function.Injective f2ToBool := by
  intro a b h
  have := congrArg boolToF2 h
  simpa [boolToF2_f2ToBool] using this

theorem boolToF2_xor (a b : Bool) : boolToF2 (xor a b) = boolToF2 a + boolToF2 b := by
  cases a <;> cases b <;> decide

theorem boolToF2_and (a b : Bool) : boolToF2 (a && b) = boolToF2 a * boolToF2 b := by
  cases a <;> cases b <;> decide

theorem boolToF2_not (a : Bool) : boolToF2 (!a) = boolToF2 a + 1 := by
  cases a <;> decide

theorem boolToF2_or (a b : Bool) :
    boolToF2 (a || b) = boolToF2 a + boolToF2 b + boolToF2 a * boolToF2 b := by
  cases a <;> cases b <;> decide

private theorem f2_add_eq_iff (a b c : ZMod 2) : a + b = c ↔ a = b + c := by
  rcases zmod2_cases a with rfl | rfl <;>
    rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> decide

/-- A single quadratic equation over `𝔽₂ = ZMod 2` in `n` variables:
`∑ p : Fin n × Fin n, coeff p * x p.1 * x p.2 = rhs`.
Because `x_i² = x_i` over `𝔽₂`, linear terms live on the diagonal `p = (i, i)`. -/
structure QuadEq (n : ℕ) where
  coeff : Fin n × Fin n → ZMod 2
  rhs : ZMod 2

/-- Left-hand side evaluation of a quadratic equation over `𝔽₂`. -/
def QuadEq.eval {n : ℕ} (eq : QuadEq n) (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ p : Fin n × Fin n, eq.coeff p * x p.1 * x p.2

/-- Satisfaction of a single quadratic equation over `𝔽₂`. -/
def QuadEq.SatisfiedBy {n : ℕ} (eq : QuadEq n) (x : Fin n → ZMod 2) : Prop :=
  eq.eval x = eq.rhs

/-- Constant equation `0 = c`. -/
def QuadEq.const {n : ℕ} (c : ZMod 2) : QuadEq n := ⟨fun _ => 0, c⟩

/-- Linear term `x_i = 0`, encoded as diagonal quadratic term `x_i * x_i`. -/
def QuadEq.lin {n : ℕ} (i : Fin n) : QuadEq n :=
  ⟨fun p => if p = (i, i) then 1 else 0, 0⟩

/-- Pure quadratic term `x_i * x_j = 0`. -/
def QuadEq.quad {n : ℕ} (i j : Fin n) : QuadEq n :=
  ⟨fun p => if p = (i, j) then 1 else 0, 0⟩

/-- Pointwise sum of two quadratic equations over `𝔽₂`. -/
def QuadEq.add {n : ℕ} (e₁ e₂ : QuadEq n) : QuadEq n :=
  ⟨fun p => e₁.coeff p + e₂.coeff p, e₁.rhs + e₂.rhs⟩

/-- Scalar multiple of a quadratic equation over `𝔽₂`. -/
def QuadEq.smul {n : ℕ} (c : ZMod 2) (e : QuadEq n) : QuadEq n :=
  ⟨fun p => c * e.coeff p, c * e.rhs⟩

@[simp] theorem QuadEq.eval_const {n : ℕ} (c : ZMod 2) (x : Fin n → ZMod 2) :
    (QuadEq.const c).eval x = 0 := by
  simp [QuadEq.eval, QuadEq.const]

@[simp] theorem QuadEq.eval_lin {n : ℕ} (i : Fin n) (x : Fin n → ZMod 2) :
    (QuadEq.lin i).eval x = x i := by
  simp [QuadEq.eval, QuadEq.lin, f2_mul_self]

@[simp] theorem QuadEq.eval_quad {n : ℕ} (i j : Fin n) (x : Fin n → ZMod 2) :
    (QuadEq.quad i j).eval x = x i * x j := by
  simp [QuadEq.eval, QuadEq.quad]

@[simp] theorem QuadEq.eval_add {n : ℕ} (e₁ e₂ : QuadEq n) (x : Fin n → ZMod 2) :
    (QuadEq.add e₁ e₂).eval x = e₁.eval x + e₂.eval x := by
  simp only [QuadEq.eval, QuadEq.add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

@[simp] theorem QuadEq.eval_smul {n : ℕ} (c : ZMod 2) (e : QuadEq n) (x : Fin n → ZMod 2) :
    (QuadEq.smul c e).eval x = c * e.eval x := by
  simp only [QuadEq.eval, QuadEq.smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

@[simp] theorem QuadEq.rhs_const {n : ℕ} (c : ZMod 2) : (QuadEq.const (n := n) c).rhs = c := rfl
@[simp] theorem QuadEq.rhs_lin {n : ℕ} (i : Fin n) : (QuadEq.lin i).rhs = 0 := rfl
@[simp] theorem QuadEq.rhs_quad {n : ℕ} (i j : Fin n) : (QuadEq.quad i j).rhs = 0 := rfl
@[simp] theorem QuadEq.rhs_add {n : ℕ} (e₁ e₂ : QuadEq n) :
    (QuadEq.add e₁ e₂).rhs = e₁.rhs + e₂.rhs := rfl
@[simp] theorem QuadEq.rhs_smul {n : ℕ} (c : ZMod 2) (e : QuadEq n) :
    (QuadEq.smul c e).rhs = c * e.rhs := rfl

/-- A system of `m` quadratic equations over `𝔽₂ = ZMod 2` in `n` variables. -/
structure QuadEqF2 (n m : ℕ) where
  Q : Fin m → Fin n × Fin n → ZMod 2
  rhs : Fin m → ZMod 2

/-- Build a `QuadEqF2` system from a family of `m` individual `QuadEq n` equations. -/
def QuadEqF2.ofEqs {n m : ℕ} (eqs : Fin m → QuadEq n) : QuadEqF2 n m where
  Q e := (eqs e).coeff
  rhs e := (eqs e).rhs

/-- Extract the `e`-th quadratic equation from a `QuadEqF2` system. -/
def QuadEqF2.eqAt {n m : ℕ} (inst : QuadEqF2 n m) (e : Fin m) : QuadEq n :=
  ⟨inst.Q e, inst.rhs e⟩

/-- `x : Fin n → ZMod 2` satisfies every equation in `inst`. -/
def QuadEqF2.SatisfiedBy {n m : ℕ} (inst : QuadEqF2 n m) (x : Fin n → ZMod 2) : Prop :=
  ∀ e : Fin m, (∑ p : Fin n × Fin n, inst.Q e p * x p.1 * x p.2) = inst.rhs e

/-- Satisfiability of a quadratic equation system over `𝔽₂`. -/
def QuadEqF2.Satisfiable {n m : ℕ} (inst : QuadEqF2 n m) : Prop :=
  ∃ x : Fin n → ZMod 2, inst.SatisfiedBy x

theorem QuadEqF2.satisfiedBy_ofEqs_iff {n m : ℕ} (eqs : Fin m → QuadEq n)
    (x : Fin n → ZMod 2) :
    (QuadEqF2.ofEqs eqs).SatisfiedBy x ↔ ∀ e : Fin m, (eqs e).SatisfiedBy x :=
  Iff.rfl

/-- Indicator in `𝔽₂` that literal `ℓ = (v, s)` is FALSIFIED by `x`:
`x v + boolToF2 s` equals `0` iff `f2ToBool (x v) = s`. -/
def litFalseF2 {n : ℕ} (x : Fin n → ZMod 2) (ℓ : Lit n) : ZMod 2 :=
  x ℓ.1 + boolToF2 ℓ.2

theorem litFalseF2_eq_zero_iff {n : ℕ} (x : Fin n → ZMod 2) (ℓ : Lit n) :
    litFalseF2 x ℓ = 0 ↔ evalLit (fun i => f2ToBool (x i)) ℓ := by
  unfold litFalseF2 evalLit
  rcases ℓ with ⟨v, s⟩
  rcases zmod2_cases (x v) with h | h <;> cases s <;> simp [h, boolToF2, f2ToBool]
  decide

/-- Quadratic equation encoding `x z = litFalseF2 x ℓ₁ * litFalseF2 x ℓ₂`. -/
def eqVarEqLitFalseProd {n : ℕ} (z : Fin n) (ℓ₁ ℓ₂ : Lit n) : QuadEq n :=
  QuadEq.add (QuadEq.lin z)
    (QuadEq.add (QuadEq.quad ℓ₁.1 ℓ₂.1)
      (QuadEq.add (QuadEq.smul (boolToF2 ℓ₂.2) (QuadEq.lin ℓ₁.1))
        (QuadEq.add (QuadEq.smul (boolToF2 ℓ₁.2) (QuadEq.lin ℓ₂.1))
          (QuadEq.const (boolToF2 ℓ₁.2 * boolToF2 ℓ₂.2)))))

theorem eqVarEqLitFalseProd_satisfiedBy_iff {n : ℕ} (z : Fin n) (ℓ₁ ℓ₂ : Lit n)
    (x : Fin n → ZMod 2) :
    (eqVarEqLitFalseProd z ℓ₁ ℓ₂).SatisfiedBy x ↔
      x z = litFalseF2 x ℓ₁ * litFalseF2 x ℓ₂ := by
  simp only [QuadEq.SatisfiedBy, eqVarEqLitFalseProd, QuadEq.eval_add, QuadEq.eval_lin,
    QuadEq.eval_quad, QuadEq.eval_smul, QuadEq.eval_const, QuadEq.rhs_add, QuadEq.rhs_lin,
    QuadEq.rhs_quad, QuadEq.rhs_smul, QuadEq.rhs_const, zero_add, add_zero, mul_zero, litFalseF2]
  rw [f2_add_eq_iff]
  constructor <;> intro h <;> rw [h] <;> ring

/-- Quadratic equation encoding `x z * litFalseF2 x ℓ = 0`. -/
def eqVarMulLitFalseZero {n : ℕ} (z : Fin n) (ℓ : Lit n) : QuadEq n :=
  QuadEq.add (QuadEq.quad z ℓ.1) (QuadEq.smul (boolToF2 ℓ.2) (QuadEq.lin z))

theorem eqVarMulLitFalseZero_satisfiedBy_iff {n : ℕ} (z : Fin n) (ℓ : Lit n)
    (x : Fin n → ZMod 2) :
    (eqVarMulLitFalseZero z ℓ).SatisfiedBy x ↔ x z * litFalseF2 x ℓ = 0 := by
  simp only [QuadEq.SatisfiedBy, eqVarMulLitFalseZero, QuadEq.eval_add, QuadEq.eval_quad,
    QuadEq.eval_smul, QuadEq.eval_lin, QuadEq.rhs_add, QuadEq.rhs_quad, QuadEq.rhs_smul,
    QuadEq.rhs_lin, mul_zero, add_zero, litFalseF2]
  have h : x z * x ℓ.1 + boolToF2 ℓ.2 * x z = x z * (x ℓ.1 + boolToF2 ℓ.2) := by ring
  rw [h]

/-- A 3-CNF clause consisting of three literals over `n` Boolean variables. -/
structure ThreeClause (n : ℕ) where
  l₁ : Lit n
  l₂ : Lit n
  l₃ : Lit n

/-- Evaluation of a 3-clause under a Boolean assignment `a : Fin n → Bool`. -/
def ThreeClause.eval {n : ℕ} (a : Fin n → Bool) (c : ThreeClause n) : Prop :=
  evalLit a c.l₁ ∨ evalLit a c.l₂ ∨ evalLit a c.l₃

/-- A 3-CNF formula over `n` Boolean variables. -/
abbrev ThreeCNF (n : ℕ) := List (ThreeClause n)

/-- Satisfaction of a 3-CNF formula under `a : Fin n → Bool`. -/
def ThreeCNF.eval {n : ℕ} (a : Fin n → Bool) (F : ThreeCNF n) : Prop :=
  ∀ c ∈ F, c.eval a

/-- Satisfiability of a 3-CNF formula. -/
def ThreeCNF.Satisfiable {n : ℕ} (F : ThreeCNF n) : Prop :=
  ∃ a : Fin n → Bool, F.eval a

/-- Embed a literal on `n` variables into `n + k` variables. -/
def liftLitAdd {n k : ℕ} (ℓ : Lit n) : Lit (n + k) :=
  (Fin.castAdd k ℓ.1, ℓ.2)

/-- Explicit NP-completeness compilation `3-SAT → QuadEqF2`:
introduces 1 auxiliary variable `z_c = (1 - ℓ₁)(1 - ℓ₂)` and 2 quadratic equations per 3-clause
(`z_c = (1 - ℓ₁)(1 - ℓ₂)` and `z_c · (1 - ℓ₃) = 0`). -/
def threeSAT_to_quadEqF2 {n : ℕ} (F : ThreeCNF n) :
    QuadEqF2 (n + F.length) (F.length + F.length) :=
  QuadEqF2.ofEqs <|
    Fin.addCases
      (fun k : Fin F.length =>
        let c := F[k]
        eqVarEqLitFalseProd (Fin.natAdd n k) (liftLitAdd c.l₁) (liftLitAdd c.l₂))
      (fun k : Fin F.length =>
        let c := F[k]
        eqVarMulLitFalseZero (Fin.natAdd n k) (liftLitAdd c.l₃))

/-- Exact satisfiability equivalence for the `3-SAT → QuadEqF2` NP reduction. -/
theorem threeSAT_satisfiable_iff_quadEqF2_satisfiable {n : ℕ} (F : ThreeCNF n) :
    F.Satisfiable ↔ (threeSAT_to_quadEqF2 F).Satisfiable := by
  constructor
  · rintro ⟨a, ha⟩
    let x : Fin (n + F.length) → ZMod 2 :=
      Fin.addCases (fun i => boolToF2 (a i))
        (fun k =>
          let c := F[k]
          litFalseF2 (fun i => boolToF2 (a i)) c.l₁ *
          litFalseF2 (fun i => boolToF2 (a i)) c.l₂)
    refine ⟨x, ?_⟩
    rw [threeSAT_to_quadEqF2, QuadEqF2.satisfiedBy_ofEqs_iff]
    intro e
    refine Fin.addCases ?_ ?_ e
    · intro k
      rw [Fin.addCases_left, eqVarEqLitFalseProd_satisfiedBy_iff]
      simp [x, liftLitAdd, litFalseF2]
    · intro k
      rw [Fin.addCases_right, eqVarMulLitFalseZero_satisfiedBy_iff]
      let c := F[k]
      have hc : c.eval a := ha c (List.getElem_mem k.isLt)
      have hzero :
          litFalseF2 (fun i => boolToF2 (a i)) c.l₁ = 0 ∨
          litFalseF2 (fun i => boolToF2 (a i)) c.l₂ = 0 ∨
          litFalseF2 (fun i => boolToF2 (a i)) c.l₃ = 0 := by
        rcases hc with h1 | h2 | h3
        · left
          rw [litFalseF2_eq_zero_iff]
          simpa [f2ToBool_boolToF2] using h1
        · right; left
          rw [litFalseF2_eq_zero_iff]
          simpa [f2ToBool_boolToF2] using h2
        · right; right
          rw [litFalseF2_eq_zero_iff]
          simpa [f2ToBool_boolToF2] using h3
      have hprod :
          litFalseF2 (fun i => boolToF2 (a i)) c.l₁ *
          litFalseF2 (fun i => boolToF2 (a i)) c.l₂ *
          litFalseF2 (fun i => boolToF2 (a i)) c.l₃ = 0 := by
        rcases hzero with h1 | h2 | h3
        · rw [h1, zero_mul, zero_mul]
        · rw [h2, mul_zero, zero_mul]
        · rw [h3, mul_zero]
      simpa [x, c, liftLitAdd, litFalseF2] using hprod
  · rintro ⟨x, hx⟩
    rw [threeSAT_to_quadEqF2, QuadEqF2.satisfiedBy_ofEqs_iff] at hx
    let a : Fin n → Bool := fun i => f2ToBool (x (Fin.castAdd F.length i))
    refine ⟨a, fun c hc => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    let kf : Fin F.length := ⟨k, hk⟩
    have h1 := hx (Fin.castAdd F.length kf)
    have h2 := hx (Fin.natAdd F.length kf)
    rw [Fin.addCases_left, eqVarEqLitFalseProd_satisfiedBy_iff] at h1
    rw [Fin.addCases_right, eqVarMulLitFalseZero_satisfiedBy_iff] at h2
    rw [h1] at h2
    have hmul :
        litFalseF2 x (liftLitAdd (F[kf]).l₁) = 0 ∨
        litFalseF2 x (liftLitAdd (F[kf]).l₂) = 0 ∨
        litFalseF2 x (liftLitAdd (F[kf]).l₃) = 0 := by
      rcases mul_eq_zero.mp h2 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1' | h2'
        · exact Or.inl h1'
        · exact Or.inr (Or.inl h2')
      · exact Or.inr (Or.inr h3)
    rcases hmul with h1' | h2' | h3'
    · left
      have := (litFalseF2_eq_zero_iff x (liftLitAdd (F[kf]).l₁)).mp h1'
      simpa [a, liftLitAdd, evalLit] using this
    · right; left
      have := (litFalseF2_eq_zero_iff x (liftLitAdd (F[kf]).l₂)).mp h2'
      simpa [a, liftLitAdd, evalLit] using this
    · right; right
      have := (litFalseF2_eq_zero_iff x (liftLitAdd (F[kf]).l₃)).mp h3'
      simpa [a, liftLitAdd, evalLit] using this

/-! ### General `ResolutionProofFloor.CNF → ThreeCNF → QuadEqF2` Reduction -/

/-- Cumulative literal count of the first `k` clauses. -/
def clauseOffset {n : ℕ} (clauses : List (List (Lit n))) (k : ℕ) : ℕ :=
  ((clauses.take k).map List.length).sum

private theorem clauseOffset_add_lt {n : ℕ} (clauses : List (List (Lit n))) (k j : ℕ)
    (hk : k < clauses.length) (hj : j < clauses[k].length) :
    clauseOffset clauses k + j < (clauses.map List.length).sum := by
  induction clauses generalizing k with
  | nil => simp at hk
  | cons c cs ih =>
    cases k with
    | zero =>
      simp only [clauseOffset, List.take_zero, List.map_nil, List.sum_nil, zero_add,
        List.map_cons, List.sum_cons]
      simp only [List.getElem_cons_zero] at hj
      omega
    | succ k' =>
      simp only [clauseOffset, List.take_succ_cons, List.map_cons, List.sum_cons]
      simp only [List.length_cons] at hk
      simp only [List.getElem_cons_succ] at hj
      have hrec := ih k' (by omega) hj
      unfold clauseOffset at hrec
      omega

theorem clauseOffset_add_length_le {n : ℕ} (clauses : List (List (Lit n)))
    (k : Fin clauses.length) :
    clauseOffset clauses k.val + clauses[k].length ≤ (clauses.map List.length).sum := by
  cases hc : clauses[k].length with
  | zero =>
    have hle : clauseOffset clauses k.val ≤ (clauses.map List.length).sum := by
      unfold clauseOffset
      have hsub := List.take_append_drop k.val clauses
      calc
        ((clauses.take k.val).map List.length).sum
          ≤ ((clauses.take k.val).map List.length).sum +
            ((clauses.drop k.val).map List.length).sum := Nat.le_add_right _ _
        _ = (((clauses.take k.val) ++ (clauses.drop k.val)).map List.length).sum := by
            rw [List.map_append, List.sum_append]
        _ = (clauses.map List.length).sum := by rw [hsub]
    omega
  | succ r =>
    have hlt := clauseOffset_add_lt clauses k.val r k.isLt (by
      have hlen : clauses[k.val].length = r + 1 := hc
      omega)
    omega

/-- Compile a single arbitrary-width clause `C` into `3-CNF` using prefix-disjunction
auxiliary variables at offset `off` (and a shared dummy variable at index `n` for empty clauses). -/
def splitOneClause {n M : ℕ} (off : ℕ) :
    (C : List (Lit n)) → (hoff : off + C.length ≤ M) → ThreeCNF (n + 1 + M)
  | [], _ =>
    let dVar : Fin (n + 1 + M) := ⟨n, by omega⟩
    [⟨(dVar, true), (dVar, true), (dVar, true)⟩,
     ⟨(dVar, false), (dVar, false), (dVar, false)⟩]
  | ℓ₀ :: rest, hoff =>
    let liftL (ℓ : Lit n) : Lit (n + 1 + M) := (⟨ℓ.1.val, by omega⟩, ℓ.2)
    let pVar (j : ℕ) (hj : j ≤ rest.length) : Fin (n + 1 + M) :=
      ⟨n + 1 + off + j, by simp only [List.length_cons] at hoff; omega⟩
    let c0 : ThreeClause (n + 1 + M) :=
      ⟨(pVar 0 (Nat.zero_le _), false), liftL ℓ₀, liftL ℓ₀⟩
    let steps : ThreeCNF (n + 1 + M) :=
      (List.finRange rest.length).map fun j : Fin rest.length =>
        ⟨(pVar (j.val + 1) (by omega), false),
         (pVar j.val (by omega), true),
         liftL (rest[j.val]'j.isLt)⟩
    let cLast : ThreeClause (n + 1 + M) :=
      ⟨(pVar rest.length (Nat.le_refl _), true),
       (pVar rest.length (Nat.le_refl _), true),
       (pVar rest.length (Nat.le_refl _), true)⟩
    c0 :: (steps ++ [cLast])

/-- Total variable count produced by `listCNFToThreeCNF`. -/
abbrev listCNFVars {n : ℕ} (clauses : List (List (Lit n))) : ℕ :=
  n + 1 + (clauses.map List.length).sum

/-- Tseitin-style prefix-disjunction reduction from arbitrary-width CNF lists to `3-CNF`. -/
def listCNFToThreeCNF {n : ℕ} (clauses : List (List (Lit n))) :
    ThreeCNF (listCNFVars clauses) :=
  (List.finRange clauses.length).flatMap fun k : Fin clauses.length =>
    splitOneClause (clauseOffset clauses k.val) clauses[k] (clauseOffset_add_length_le clauses k)

private def clauseWitnessBits {n : ℕ} (a : Fin n → Bool) (C : List (Lit n)) : List Bool :=
  List.ofFn fun j : Fin C.length =>
    decide (∃ r : Fin C.length, r.val ≤ j.val ∧ a C[r].1 = C[r].2)

private theorem clauseWitnessBits_length {n : ℕ} (a : Fin n → Bool) (C : List (Lit n)) :
    (clauseWitnessBits a C).length = C.length := by
  simp [clauseWitnessBits]

private theorem flatMap_witness_length {n : ℕ} (a : Fin n → Bool)
    (clauses : List (List (Lit n))) :
    (clauses.flatMap (clauseWitnessBits a)).length = (clauses.map List.length).sum := by
  induction clauses with
  | nil => simp
  | cons c cs ih =>
    simp [List.flatMap_cons, List.length_append, clauseWitnessBits_length, ih]

private theorem flatMap_witness_getElem {n : ℕ} (a : Fin n → Bool)
    (clauses : List (List (Lit n))) (k j : ℕ)
    (hk : k < clauses.length) (hj : j < clauses[k].length) :
    (clauses.flatMap (clauseWitnessBits a))[clauseOffset clauses k + j]'(by
      rw [flatMap_witness_length]; exact clauseOffset_add_lt clauses k j hk hj) =
    decide (∃ r : Fin clauses[k].length, r.val ≤ j ∧ a clauses[k][r].1 = clauses[k][r].2) := by
  induction clauses generalizing k with
  | nil => simp at hk
  | cons c cs ih =>
    cases k with
    | zero =>
      simp only [clauseOffset, List.take_zero, List.map_nil, List.sum_nil, zero_add,
        List.flatMap_cons]
      have hj' : j < (clauseWitnessBits a c).length := by
        simpa [clauseWitnessBits_length] using hj
      rw [List.getElem_append_left hj']
      simp only [clauseWitnessBits, List.getElem_ofFn]
      rfl
    | succ k' =>
      simp only [clauseOffset, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.flatMap_cons]
      simp only [List.length_cons] at hk
      simp only [List.getElem_cons_succ] at hj
      have hge : (clauseWitnessBits a c).length ≤
          c.length + ((cs.take k').map List.length).sum + j := by
        rw [clauseWitnessBits_length]; omega
      rw [List.getElem_append_right hge]
      have hsub :
          c.length + ((cs.take k').map List.length).sum + j - (clauseWitnessBits a c).length =
          clauseOffset cs k' + j := by
        rw [clauseWitnessBits_length]; unfold clauseOffset; omega
      simp only [hsub]
      exact ih k' (by omega) hj

private theorem splitOneClause_sound {n M : ℕ} (off : ℕ) (C : List (Lit n))
    (hoff : off + C.length ≤ M) (A : Fin (n + 1 + M) → Bool)
    (hA : ∀ cl ∈ splitOneClause off C hoff, cl.eval A) :
    ∃ ℓ ∈ C, evalLit (fun i => A ⟨i.val, by omega⟩) ℓ := by
  cases C with
  | nil =>
    simp only [splitOneClause] at hA
    have h1 := hA _ (List.mem_cons_self ..)
    have h2 := hA _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [ThreeClause.eval, evalLit, or_self] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  | cons ℓ₀ rest =>
    have hoff' : off + (rest.length + 1) ≤ M := by
      simpa [List.length_cons] using hoff
    let a : Fin n → Bool := fun i => A ⟨i.val, by omega⟩
    have hc0 :
        (⟨(⟨n + 1 + off + 0, by omega⟩, false),
          (⟨ℓ₀.1.val, by omega⟩, ℓ₀.2),
          (⟨ℓ₀.1.val, by omega⟩, ℓ₀.2)⟩ : ThreeClause (n + 1 + M)).eval A :=
      hA _ (List.mem_cons_self ..)
    have hstep : ∀ j : Fin rest.length,
        (⟨(⟨n + 1 + off + (j.val + 1), by omega⟩, false),
          (⟨n + 1 + off + j.val, by omega⟩, true),
          (⟨(rest[j.val]'j.isLt).1.val, by omega⟩,
            (rest[j.val]'j.isLt).2)⟩ : ThreeClause (n + 1 + M)).eval A := by
      intro j
      apply hA
      simp only [splitOneClause]
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have hlast : A ⟨n + 1 + off + rest.length, by omega⟩ = true := by
      have hl := hA _ (by
        simp only [splitOneClause]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
      simpa [ThreeClause.eval, evalLit] using hl
    have hind : ∀ j (hj : j ≤ rest.length),
        A ⟨n + 1 + off + j, by omega⟩ = true →
        ∃ ℓ ∈ ℓ₀ :: rest, evalLit a ℓ := by
      intro j
      induction j with
      | zero =>
        intro hj hp0
        simp only [ThreeClause.eval, evalLit, or_self] at hc0
        rcases hc0 with hf | ht
        · rw [hp0] at hf; exact Bool.noConfusion hf
        · exact ⟨ℓ₀, List.mem_cons_self .., ht⟩
      | succ j' ih =>
        intro hj hp
        have hs := hstep ⟨j', by omega⟩
        simp only [ThreeClause.eval, evalLit] at hs
        rcases hs with hf | hp' | hl
        · rw [hp] at hf; exact Bool.noConfusion hf
        · exact ih (by omega) hp'
        · exact ⟨rest[j']'(by omega),
            List.mem_cons_of_mem _ (List.getElem_mem (by omega)), hl⟩
    exact hind rest.length (Nat.le_refl _) hlast

private theorem splitOneClause_complete {n M : ℕ} (off : ℕ) (C : List (Lit n))
    (hoff : off + C.length ≤ M) (a : Fin n → Bool)
    (A : Fin (n + 1 + M) → Bool)
    (horig : ∀ i : Fin n, A ⟨i.val, by omega⟩ = a i)
    (haux : ∀ (j : ℕ) (hj : j < C.length),
      A ⟨n + 1 + off + j, by omega⟩ =
        decide (∃ t : Fin C.length, t.val ≤ j ∧ a C[t].1 = C[t].2))
    (hsat : ∃ ℓ ∈ C, evalLit a ℓ) :
    ∀ cl ∈ splitOneClause off C hoff, cl.eval A := by
  cases C with
  | nil =>
    obtain ⟨ℓ, hℓ, _⟩ := hsat
    simp at hℓ
  | cons ℓ₀ rest =>
    intro cl hcl
    simp only [splitOneClause] at hcl
    rcases List.mem_cons.mp hcl with rfl | hrest
    · simp only [ThreeClause.eval, evalLit, or_self, horig, haux 0 (by simp)]
      by_cases h0 : a ℓ₀.1 = ℓ₀.2
      · exact Or.inr h0
      · left
        rw [decide_eq_false_iff_not]
        rintro ⟨t, ht, hev⟩
        have ht0 : t = ⟨0, by simp⟩ := Fin.ext (Nat.le_zero.mp ht)
        rw [ht0] at hev
        exact h0 hev
    · rcases List.mem_append.mp hrest with hsteps | hlast
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hsteps
        simp only [ThreeClause.eval, evalLit, horig,
          haux (j.val + 1) (by simp only [List.length_cons]; omega),
          haux j.val (by simp only [List.length_cons]; omega)]
        by_cases hex : ∃ t : Fin (ℓ₀ :: rest).length,
            t.val ≤ j.val + 1 ∧ a (ℓ₀ :: rest)[t].1 = (ℓ₀ :: rest)[t].2
        · obtain ⟨t, ht, hev⟩ := hex
          by_cases htj : t.val ≤ j.val
          · right; left
            exact decide_eq_true ⟨t, htj, hev⟩
          · right; right
            have hteq : t = ⟨j.val + 1, by simp only [List.length_cons]; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hteq] at hev
            simpa using hev
        · left
          exact decide_eq_false hex
      · rcases List.mem_singleton.mp hlast with rfl
        simp only [ThreeClause.eval, evalLit, or_self, haux rest.length (by simp)]
        obtain ⟨ℓ, hℓ, hev⟩ := hsat
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hℓ
        simp only [List.length_cons] at ht
        exact decide_eq_true ⟨⟨t, by simp only [List.length_cons]; omega⟩, by dsimp only; omega, hev⟩

theorem listCNFToThreeCNF_satisfiable_iff {n : ℕ} (clauses : List (List (Lit n))) :
    (∃ a : Fin n → Bool, ∀ C ∈ clauses, ∃ ℓ ∈ C, evalLit a ℓ) ↔
      (listCNFToThreeCNF clauses).Satisfiable := by
  constructor
  · rintro ⟨a, ha⟩
    let bits := clauses.flatMap (clauseWitnessBits a)
    have hbits_len : bits.length = (clauses.map List.length).sum :=
      flatMap_witness_length a clauses
    let A : Fin (listCNFVars clauses) → Bool := fun idx =>
      if h1 : idx.val < n then a ⟨idx.val, h1⟩
      else if h2 : idx.val = n then false
      else bits[idx.val - (n + 1)]'(by
        have hlt := idx.isLt
        unfold listCNFVars at hlt
        omega)
    refine ⟨A, fun cl hcl => ?_⟩
    obtain ⟨k, _, hmem⟩ := List.mem_flatMap.mp hcl
    refine splitOneClause_complete (clauseOffset clauses k.val) clauses[k]
      (clauseOffset_add_length_le clauses k) a A ?_ ?_ ?_ cl hmem
    · intro i
      simp [A, i.isLt]
    · intro j hj
      have h1 : ¬ (n + 1 + clauseOffset clauses k.val + j < n) := by omega
      have h2 : ¬ (n + 1 + clauseOffset clauses k.val + j = n) := by omega
      have hsub : n + 1 + clauseOffset clauses k.val + j - (n + 1) =
          clauseOffset clauses k.val + j := by omega
      simp only [A, h1, h2, ↓reduceDIte]
      have hget := flatMap_witness_getElem a clauses k.val j k.isLt hj
      convert hget using 2
    · exact ha clauses[k] (List.getElem_mem k.isLt)
  · rintro ⟨A, hA⟩
    refine ⟨fun i => A ⟨i.val, by unfold listCNFVars; omega⟩, fun C hC => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hC
    refine splitOneClause_sound (clauseOffset clauses k) clauses[k]
      (clauseOffset_add_length_le clauses ⟨k, hk⟩) A fun cl hcl => ?_
    apply hA
    exact List.mem_flatMap.mpr ⟨⟨k, hk⟩, List.mem_finRange _, hcl⟩

/-- Variable count for compiling an arbitrary `ResolutionProofFloor.CNF n` into `3-CNF`. -/
abbrev cnfThreeVars {n : ℕ} (F : CNF n) : ℕ :=
  listCNFVars (F.toList.map Finset.toList)

/-- Compile any `ResolutionProofFloor.CNF n` (of arbitrary clause width) into a `3-CNF`. -/
def cnfToThreeCNF {n : ℕ} (F : CNF n) : ThreeCNF (cnfThreeVars F) :=
  listCNFToThreeCNF (F.toList.map Finset.toList)

theorem cnfToThreeCNF_satisfiable_iff {n : ℕ} (F : CNF n) :
    (∃ a : Fin n → Bool, evalCNF a F) ↔ (cnfToThreeCNF F).Satisfiable := by
  unfold cnfToThreeCNF
  rw [← listCNFToThreeCNF_satisfiable_iff]
  constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩
  · intro C hC
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
    obtain ⟨ℓ, hℓ, hev⟩ := ha D (Finset.mem_toList.mp hD)
    exact ⟨ℓ, Finset.mem_toList.mpr hℓ, hev⟩
  · intro D hD
    obtain ⟨ℓ, hℓ, hev⟩ := ha D.toList (List.mem_map.mpr ⟨D, Finset.mem_toList.mpr hD, rfl⟩)
    exact ⟨ℓ, Finset.mem_toList.mp hℓ, hev⟩

/-- Compile any `ResolutionProofFloor.CNF n` directly into a `QuadEqF2` system. -/
def cnfToQuadEqF2 {n : ℕ} (F : CNF n) :
    QuadEqF2 (cnfThreeVars F + (cnfToThreeCNF F).length)
      ((cnfToThreeCNF F).length + (cnfToThreeCNF F).length) :=
  threeSAT_to_quadEqF2 (cnfToThreeCNF F)

theorem cnfToQuadEqF2_satisfiable_iff {n : ℕ} (F : CNF n) :
    (∃ a : Fin n → Bool, evalCNF a F) ↔ (cnfToQuadEqF2 F).Satisfiable :=
  (cnfToThreeCNF_satisfiable_iff F).trans
    (threeSAT_satisfiable_iff_quadEqF2_satisfiable (cnfToThreeCNF F))

/-! ## Part 2: BLR Linearity, 2-Query Self-Correction, Freivalds Tensor Test & QuadSat Test -/

/-- Hadamard encoding `x ↦ ⟨a, x⟩ mod 2` of a Boolean vector `a : Cube N`. -/
def hadamard {N : ℕ} (a : Cube N) (x : Cube N) : Bool :=
  innerProdMod2 a x

/-- Support set of a Boolean vector `a : Cube N` (inverse to `BooleanFourierFloor.mask`). -/
def supportOf {N : ℕ} (a : Cube N) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => a i = true

@[simp] theorem mask_supportOf {N : ℕ} (a : Cube N) : mask (supportOf a) = a := by
  funext i
  simp [mask, supportOf]

@[simp] theorem supportOf_mask {N : ℕ} (S : Finset (Fin N)) : supportOf (mask S) = S := by
  ext i
  simp [mask, supportOf]

theorem linearFn_eq_hadamard {N : ℕ} (S : Finset (Fin N)) :
    linearFn S = hadamard (mask S) := rfl

theorem hadamard_eq_linearFn {N : ℕ} (a : Cube N) :
    hadamard a = linearFn (supportOf a) := by
  simp [linearFn_eq_hadamard]

theorem hadamard_xor_right {N : ℕ} (a x y : Cube N) :
    hadamard a (vecXor x y) = xor (hadamard a x) (hadamard a y) :=
  GoldreichLevin.innerProdMod2_xor_right a x y

theorem hadamard_xor_left {N : ℕ} (a b x : Cube N) :
    hadamard (vecXor a b) x = xor (hadamard a x) (hadamard b x) :=
  GoldreichLevin.innerProdMod2_xor_left a b x

/-- Normalized Hamming distance from `f : Cube N → Bool` to `hadamard a`. -/
def distToLinearFn {N : ℕ} (f : Cube N → Bool) (a : Cube N) : ℝ :=
  linearDistance f (supportOf a)

theorem distToLinearFn_eq {N : ℕ} (f : Cube N → Bool) (a : Cube N) :
    distToLinearFn f a = expCube fun x => if f x = hadamard a x then 0 else 1 := by
  simp [distToLinearFn, linearDistance, hadamard_eq_linearFn]

/-- Minimum Hamming distance from `f : Cube N → Bool` to the set of linear functions. -/
def minLinearDistance {N : ℕ} (f : Cube N → Bool) : ℝ :=
  (Finset.univ.image fun a : Cube N => distToLinearFn f a).min'
    (Finset.univ_nonempty.image _)

private theorem expCube_const {N : ℕ} (c : ℝ) : expCube (n := N) (fun _ => c) = c := by
  simp [expCube, Cube, Fintype.card_pi]

private theorem expCube_nonneg {N : ℕ} {f : Cube N → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ expCube f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

private theorem expCube_mono {N : ℕ} {f g : Cube N → ℝ} (h : ∀ x, f x ≤ g x) :
    expCube f ≤ expCube g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem expCube_add {N : ℕ} (f g : Cube N → ℝ) :
    expCube (fun x => f x + g x) = expCube f + expCube g := by
  simp [expCube, Finset.sum_add_distrib, add_div]

private theorem expCube_sub {N : ℕ} (f g : Cube N → ℝ) :
    expCube (fun x => f x - g x) = expCube f - expCube g := by
  simp [expCube, Finset.sum_sub_distrib, sub_div]

private theorem expCube_scale {N : ℕ} (c : ℝ) (f : Cube N → ℝ) :
    expCube (fun x => c * f x) = c * expCube f := by
  simp [expCube, ← Finset.mul_sum, mul_div_assoc]

private theorem expCube_comm {N M : ℕ} (f : Cube N → Cube M → ℝ) :
    expCube (fun x => expCube (fun y => f x y)) =
    expCube (fun y => expCube (fun x => f x y)) := by
  simp only [expCube, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

private theorem expCube_xor_shift {N : ℕ} (x : Cube N) (f : Cube N → ℝ) :
    expCube (fun r => f (vecXor x r)) = expCube f := by
  unfold expCube
  congr 1
  let e : Cube N ≃ Cube N :=
    { toFun := fun r => vecXor x r
      invFun := fun r => vecXor x r
      left_inv := fun r => by
        dsimp only
        rw [← GoldreichLevin.vecXor_assoc, GoldreichLevin.vecXor_self,
          GoldreichLevin.vecXor_zero_left]
      right_inv := fun r => by
        dsimp only
        rw [← GoldreichLevin.vecXor_assoc, GoldreichLevin.vecXor_self,
          GoldreichLevin.vecXor_zero_left] }
  exact Fintype.sum_equiv e (fun r => f (e r)) f (fun _ => rfl)

theorem blrAcceptProb_le_one {N : ℕ} (f : Cube N → Bool) :
    blrAcceptProb f ≤ 1 := by
  have h1 : blrAcceptProb f ≤ expCube (n := N) (fun _ => expCube (n := N) (fun _ => (1 : ℝ))) := by
    apply expCube_mono; intro x
    apply expCube_mono; intro y
    split_ifs <;> norm_num
  simpa [expCube_const] using h1

theorem blr_acceptProb_hadamard {N : ℕ} (a : Cube N) :
    blrAcceptProb (hadamard a) = 1 := by
  simp only [blrAcceptProb, hadamard_xor_right, ↓reduceIte, expCube_const]

/-- BLR soundness in Hadamard-vector form, directly via `BooleanFourierFloor.blr_soundness_linear_distance`. -/
theorem blr_exists_close_linear {N : ℕ} (f : Cube N → Bool) {ε : ℝ}
    (h : 1 - ε ≤ blrAcceptProb f) :
    ∃ a : Cube N, distToLinearFn f a ≤ ε := by
  obtain ⟨S, hS⟩ := blr_soundness_linear_distance f h
  exact ⟨mask S, by simpa [distToLinearFn] using hS⟩

theorem blr_rejectProb_ge_minLinearDistance {N : ℕ} (f : Cube N → Bool) :
    minLinearDistance f ≤ 1 - blrAcceptProb f := by
  obtain ⟨a, ha⟩ := blr_exists_close_linear f (ε := 1 - blrAcceptProb f) (by linarith)
  have hmin : minLinearDistance f ≤ distToLinearFn f a :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  exact hmin.trans ha

/-- Exact Fourier-analytic formula for the BLR linearity sub-test, re-exported directly from
`BooleanFourierFloor.blr_exact_fourier_formula`. -/
theorem blr_acceptProb_fourier_formula {N : ℕ} (f : Cube N → Bool) :
    blrAcceptProb f =
      1 / 2 + (1 / 2) * ∑ S : Finset (Fin N),
        BooleanFourierFloor.fourierCoeff (BooleanFourierFloor.boolToSign f) S ^ 3 :=
  BooleanFourierFloor.blr_exact_fourier_formula f

/-! ### 2-Query Self-Correction -/

/-- 2-query self-correction of `f : Cube N → Bool` at query point `x` using random mask `r`. -/
def selfCorrect {N : ℕ} (f : Cube N → Bool) (x r : Cube N) : Bool :=
  xor (f (vecXor x r)) (f r)

theorem selfCorrect_hadamard {N : ℕ} (a x r : Cube N) :
    selfCorrect (hadamard a) x r = hadamard a x := by
  simp [selfCorrect, hadamard_xor_right]

/-- Self-correction error bound: if `f` is `δ`-close to `hadamard a`, then for EVERY fixed `x`,
`Pr_r[selfCorrect f x r ≠ hadamard a x] ≤ 2 * δ`. -/
theorem selfCorrect_error_le_two_dist {N : ℕ} (f : Cube N → Bool) (a x : Cube N) :
    expCube (fun r => if selfCorrect f x r = hadamard a x then (0 : ℝ) else 1) ≤
      2 * distToLinearFn f a := by
  have hpt : ∀ r : Cube N,
      (if selfCorrect f x r = hadamard a x then (0 : ℝ) else 1) ≤
      (if f (vecXor x r) = hadamard a (vecXor x r) then 0 else 1) +
      (if f r = hadamard a r then 0 else 1) := by
    intro r
    by_cases h1 : f (vecXor x r) = hadamard a (vecXor x r)
    · by_cases h2 : f r = hadamard a r
      · have hsc : selfCorrect f x r = hadamard a x := by
          simp [selfCorrect, h1, h2, hadamard_xor_right]
        simp [hsc, h1, h2]
      · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  calc
    expCube (fun r => if selfCorrect f x r = hadamard a x then (0 : ℝ) else 1)
      ≤ expCube (fun r =>
          (if f (vecXor x r) = hadamard a (vecXor x r) then (0 : ℝ) else 1) +
          (if f r = hadamard a r then 0 else 1)) := expCube_mono hpt
    _ = expCube (fun r => if f (vecXor x r) = hadamard a (vecXor x r) then (0 : ℝ) else 1) +
        expCube (fun r => if f r = hadamard a r then (0 : ℝ) else 1) := expCube_add _ _
    _ = distToLinearFn f a + distToLinearFn f a := by
        rw [expCube_xor_shift x (fun y => if f y = hadamard a y then (0 : ℝ) else 1),
          distToLinearFn_eq]
    _ = 2 * distToLinearFn f a := by ring

/-! ### `𝔽₂` Inner-Product Identities, Outer Products & Freivalds Tensor Test -/

private theorem natCast_zmod2_eq_boolToF2 (k : ℕ) :
    (k : ZMod 2) = boolToF2 (k % 2 == 1) := by
  have hmod : (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_mod]
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · simp [h0, boolToF2]
  · simp [h1, boolToF2]

theorem boolToF2_hadamard {N : ℕ} (a x : Cube N) :
    boolToF2 (hadamard a x) = ∑ i : Fin N, boolToF2 (a i) * boolToF2 (x i) := by
  unfold hadamard innerProdMod2
  rw [← natCast_zmod2_eq_boolToF2]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases a i <;> cases x i <;> decide

theorem hadamard_basisVec {N : ℕ} (v : Cube N) (i : Fin N) :
    hadamard v (basisVec i) = v i := by
  apply boolToF2_injective
  rw [boolToF2_hadamard]
  have hsum :
      (∑ j : Fin N, boolToF2 (v j) * boolToF2 (basisVec i j)) =
      ∑ j : Fin N, if j = i then boolToF2 (v i) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp [basisVec, boolToF2]
    · simp [basisVec, hji, boolToF2]
  rw [hsum, Finset.sum_ite_eq' Finset.univ i]
  simp

/-- Uniform inner product with any nonzero vector over `𝔽₂` is balanced (`Pr = 1/2`). -/
theorem innerProdMod2_nonzero_prob {N : ℕ} {v : Cube N} (hv : ∃ i : Fin N, v i = true) :
    expCube (fun r : Cube N => if hadamard v r = true then (1 : ℝ) else 0) = 1 / 2 := by
  obtain ⟨i, hi⟩ := hv
  let f : Cube N → ℝ := fun r => if hadamard v r = true then 1 else 0
  have hflip : ∀ r : Cube N, f r + f (vecXor (basisVec i) r) = 1 := by
    intro r
    have hx : hadamard v (vecXor (basisVec i) r) = !hadamard v r := by
      rw [hadamard_xor_right, hadamard_basisVec, hi]
      cases hadamard v r <;> rfl
    simp only [f, hx]
    cases hadamard v r <;> norm_num
  have hsum : expCube f + expCube f = 1 := by
    calc
      expCube f + expCube f
        = expCube f + expCube (fun r => f (vecXor (basisVec i) r)) := by
            rw [expCube_xor_shift (basisVec i) f]
      _ = expCube (fun r => f r + f (vecXor (basisVec i) r)) := (expCube_add _ _).symm
      _ = expCube (fun _ => (1 : ℝ)) := by
            congr 1; funext r; exact hflip r
      _ = 1 := expCube_const 1
  linarith

/-- Flatten an `n × n` Boolean matrix into a vector in `Cube (n * n)`. -/
def flatten {n : ℕ} (W : Fin n × Fin n → Bool) : Cube (n * n) :=
  fun k => W (finProdFinEquiv.symm k)

/-- Unflatten a vector in `Cube (n * n)` into an `n × n` Boolean matrix. -/
def unflatten {n : ℕ} (v : Cube (n * n)) : Fin n × Fin n → Bool :=
  fun p => v (finProdFinEquiv p)

@[simp] theorem unflatten_flatten {n : ℕ} (W : Fin n × Fin n → Bool) :
    unflatten (flatten W) = W := by
  funext p
  simp [unflatten, flatten]

@[simp] theorem flatten_unflatten {n : ℕ} (v : Cube (n * n)) :
    flatten (unflatten v) = v := by
  funext k
  simp only [flatten, unflatten, Equiv.apply_symm_apply]

/-- Outer product `r ⊗ s` as a flattened vector in `Cube (n * n)`. -/
def outerProd {n : ℕ} (r s : Cube n) : Cube (n * n) :=
  flatten fun p => r p.1 && s p.2

theorem boolToF2_hadamard_flatten {n : ℕ} (M W : Cube (n * n)) :
    boolToF2 (hadamard M W) =
      ∑ p : Fin n × Fin n, boolToF2 (unflatten M p) * boolToF2 (unflatten W p) := by
  rw [boolToF2_hadamard]
  exact (Fintype.sum_equiv finProdFinEquiv
    (fun p => boolToF2 (unflatten M p) * boolToF2 (unflatten W p))
    (fun k => boolToF2 (M k) * boolToF2 (W k))
    (fun p => rfl)).symm

theorem hadamard_outerProd {n : ℕ} (a r s : Cube n) :
    hadamard (outerProd a a) (outerProd r s) = (hadamard a r && hadamard a s) := by
  apply boolToF2_injective
  rw [boolToF2_hadamard_flatten, boolToF2_and, boolToF2_hadamard, boolToF2_hadamard,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [outerProd, unflatten_flatten, boolToF2_and]
  ring

/-- **Freivalds Outer-Product Consistency Lemma over `𝔽₂`:**
if `M ≠ a ⊗ a`, then for uniform independent `r, s ∈ {0, 1}ⁿ`,
`Pr_{r, s}[(⟨a, r⟩ ∧ ⟨a, s⟩) ≠ ⟨M, r ⊗ s⟩] ≥ 1 / 4`. -/
theorem freivalds_outer_product_test {n : ℕ} (a : Cube n) (M : Cube (n * n))
    (hne : M ≠ outerProd a a) :
    (1 / 4 : ℝ) ≤ expCube fun r => expCube fun s =>
      if (hadamard a r && hadamard a s) = hadamard M (outerProd r s) then (0 : ℝ) else 1 := by
  let D : Fin n × Fin n → Bool := fun p => xor (a p.1 && a p.2) (unflatten M p)
  have hex : ∃ p : Fin n × Fin n, D p = true := by
    by_contra hall
    push Not at hall
    apply hne
    funext k
    have hk := hall (finProdFinEquiv.symm k)
    have hfalse : D (finProdFinEquiv.symm k) = false := Bool.eq_false_iff.mpr hk
    simp only [D, unflatten, Equiv.apply_symm_apply] at hfalse
    have heq : (a (finProdFinEquiv.symm k).1 && a (finProdFinEquiv.symm k).2) = M k := by
      cases h1 : (a (finProdFinEquiv.symm k).1 && a (finProdFinEquiv.symm k).2) <;>
        cases h2 : M k <;> simp_all
    simpa [outerProd, flatten] using heq.symm
  obtain ⟨⟨i₀, j₀⟩, hD0⟩ := hex
  let Ds (s : Cube n) : Cube n := fun i => hadamard (fun j => D (i, j)) s
  have hdiff : ∀ r s : Cube n,
      ((hadamard a r && hadamard a s) ≠ hadamard M (outerProd r s)) ↔
      hadamard (Ds s) r = true := by
    intro r s
    have hf2 :
        boolToF2 (xor (hadamard a r && hadamard a s) (hadamard M (outerProd r s))) =
        boolToF2 (hadamard (Ds s) r) := by
      rw [boolToF2_xor, ← hadamard_outerProd, boolToF2_hadamard_flatten, boolToF2_hadamard_flatten,
        ← Finset.sum_add_distrib, Fintype.sum_prod_type, boolToF2_hadamard]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show Ds s i = hadamard (fun j => D (i, j)) s from rfl, boolToF2_hadamard, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [outerProd, unflatten_flatten, D, boolToF2_xor, boolToF2_and]
      ring
    have hbool : xor (hadamard a r && hadamard a s) (hadamard M (outerProd r s)) =
        hadamard (Ds s) r := boolToF2_injective hf2
    rw [← hbool]
    cases (hadamard a r && hadamard a s) <;> cases hadamard M (outerProd r s) <;> decide
  rw [expCube_comm]
  have hinner : ∀ s : Cube n,
      (1 / 2 : ℝ) * (if Ds s i₀ = true then (1 : ℝ) else 0) ≤
      expCube fun r =>
        if (hadamard a r && hadamard a s) = hadamard M (outerProd r s) then (0 : ℝ) else 1 := by
    intro s
    have heq_f :
        (fun r : Cube n =>
          if (hadamard a r && hadamard a s) = hadamard M (outerProd r s) then (0 : ℝ) else 1) =
        (fun r : Cube n => if hadamard (Ds s) r = true then (1 : ℝ) else 0) := by
      funext r
      by_cases h : (hadamard a r && hadamard a s) = hadamard M (outerProd r s)
      · have hf : ¬ (hadamard (Ds s) r = true) := fun ht => (hdiff r s).mpr ht h
        simp [h, hf]
      · have ht : hadamard (Ds s) r = true := (hdiff r s).mp h
        simp [h, ht]
    rw [heq_f]
    by_cases hs : Ds s i₀ = true
    · simp only [hs, ↓reduceIte, mul_one]
      exact (innerProdMod2_nonzero_prob ⟨i₀, hs⟩).ge
    · simp [hs]
      exact expCube_nonneg fun r => by split_ifs <;> norm_num
  have hrow : expCube (fun s : Cube n => if Ds s i₀ = true then (1 : ℝ) else 0) = 1 / 2 :=
    innerProdMod2_nonzero_prob (v := fun j => D (i₀, j)) ⟨j₀, hD0⟩
  calc
    (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
    _ = (1 / 2 : ℝ) * expCube (fun s : Cube n => if Ds s i₀ = true then (1 : ℝ) else 0) := by
        rw [hrow]
    _ = expCube (fun s : Cube n => (1 / 2 : ℝ) * (if Ds s i₀ = true then (1 : ℝ) else 0)) :=
        (expCube_scale _ _).symm
    _ ≤ expCube fun s => expCube fun r =>
        if (hadamard a r && hadamard a s) = hadamard M (outerProd r s) then (0 : ℝ) else 1 :=
        expCube_mono hinner

/-- 4-query self-corrected tensor-consistency test acceptance predicate:
queries `A(r)`, `A(s)`, `B(r ⊗ s ⊕ W)`, `B(W)` and checks `(A(r) && A(s)) == B(r ⊗ s ⊕ W) ⊕ B(W)`. -/
def tensorTestAccepts {n : ℕ} (A : Cube n → Bool) (B : Cube (n * n) → Bool)
    (r s : Cube n) (W : Cube (n * n)) : Bool :=
  (A r && A s) == selfCorrect B (outerProd r s) W

/-- Rejection probability of the 4-query tensor-consistency test. -/
def tensorTestRejectProb {n : ℕ} (A : Cube n → Bool) (B : Cube (n * n) → Bool) : ℝ :=
  expCube fun r => expCube fun s => expCube fun W =>
    if tensorTestAccepts A B r s W then (0 : ℝ) else 1

theorem tensorTestRejectProb_nonneg {n : ℕ} (A : Cube n → Bool) (B : Cube (n * n) → Bool) :
    0 ≤ tensorTestRejectProb A B :=
  expCube_nonneg fun _ => expCube_nonneg fun _ => expCube_nonneg fun _ => by split_ifs <;> norm_num

theorem tensorTest_complete {n : ℕ} (a : Cube n) :
    tensorTestRejectProb (hadamard a) (hadamard (outerProd a a)) = 0 := by
  simp [tensorTestRejectProb, tensorTestAccepts, selfCorrect_hadamard, hadamard_outerProd,
    expCube_const]

/-- Soundness of the 4-query tensor-consistency test: if `M ≠ a ⊗ a`, then
`tensorTestRejectProb A B ≥ 1 / 4 - 2 * distToLinearFn A a - 2 * distToLinearFn B M`. -/
theorem tensorTest_soundness {n : ℕ} (A : Cube n → Bool) (B : Cube (n * n) → Bool)
    (a : Cube n) (M : Cube (n * n)) (hne : M ≠ outerProd a a) :
    1 / 4 - 2 * distToLinearFn A a - 2 * distToLinearFn B M ≤ tensorTestRejectProb A B := by
  have hpt : ∀ r s : Cube n, ∀ W : Cube (n * n),
      (if (hadamard a r && hadamard a s) = hadamard M (outerProd r s) then (0 : ℝ) else 1) ≤
      (if tensorTestAccepts A B r s W then (0 : ℝ) else 1) +
      (if A r = hadamard a r then (0 : ℝ) else 1) +
      (if A s = hadamard a s then (0 : ℝ) else 1) +
      (if selfCorrect B (outerProd r s) W = hadamard M (outerProd r s) then (0 : ℝ) else 1) := by
    intro r s W
    by_cases hAr : A r = hadamard a r
    · by_cases hAs : A s = hadamard a s
      · by_cases hB : selfCorrect B (outerProd r s) W = hadamard M (outerProd r s)
        · have hacc :
              tensorTestAccepts A B r s W =
              ((hadamard a r && hadamard a s) == hadamard M (outerProd r s)) := by
            simp [tensorTestAccepts, hAr, hAs, hB]
          rw [hacc]
          cases (hadamard a r && hadamard a s) <;>
            cases h2 : hadamard M (outerProd r s) <;> simp [h2, hAr, hAs, hB]
        · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  have hinner : ∀ r s : Cube n,
      (if (hadamard a r && hadamard a s) = hadamard M (outerProd r s) then (0 : ℝ) else 1) ≤
      (expCube fun W => if tensorTestAccepts A B r s W then (0 : ℝ) else 1) +
      (if A r = hadamard a r then (0 : ℝ) else 1) +
      (if A s = hadamard a s then (0 : ℝ) else 1) +
      2 * distToLinearFn B M := by
    intro r s
    have hW := expCube_mono (hpt r s)
    rw [expCube_const, expCube_add, expCube_add, expCube_add, expCube_const, expCube_const] at hW
    linarith [selfCorrect_error_le_two_dist B M (outerProd r s)]
  have h1 := freivalds_outer_product_test a M hne
  have h2 :
      (expCube fun r => expCube fun s =>
        if (hadamard a r && hadamard a s) = hadamard M (outerProd r s) then (0 : ℝ) else 1) ≤
      tensorTestRejectProb A B + distToLinearFn A a + distToLinearFn A a + 2 * distToLinearFn B M := by
    calc
      _ ≤ expCube fun r => expCube fun s =>
          ((expCube fun W => if tensorTestAccepts A B r s W then (0 : ℝ) else 1) +
           (if A r = hadamard a r then (0 : ℝ) else 1) +
           (if A s = hadamard a s then (0 : ℝ) else 1) +
           2 * distToLinearFn B M) := expCube_mono fun r => expCube_mono fun s => hinner r s
      _ = tensorTestRejectProb A B + distToLinearFn A a + distToLinearFn A a +
          2 * distToLinearFn B M := by
        simp only [expCube_add, expCube_const, tensorTestRejectProb, distToLinearFn_eq]
  linarith

/-! ### 2-Query Quadratic-Satisfaction Test -/

/-- Random `𝔽₂`-linear combination of the quadratic coefficient matrices:
`Q_c := ∑_{e : Fin m} c_e · Q_e`, flattened into `Cube (n * n)`. -/
def combinedMatrix {n m : ℕ} (inst : QuadEqF2 n m) (c : Cube m) : Cube (n * n) :=
  flatten fun p => f2ToBool (∑ e : Fin m, boolToF2 (c e) * inst.Q e p)

/-- Random `𝔽₂`-linear combination of the right-hand sides:
`b_c := ∑_{e : Fin m} c_e · rhs_e`. -/
def combinedRhs {n m : ℕ} (inst : QuadEqF2 n m) (c : Cube m) : Bool :=
  f2ToBool (∑ e : Fin m, boolToF2 (c e) * inst.rhs e)

/-- 2-query quadratic-satisfaction test acceptance predicate:
queries `B(Q_c ⊕ W)` and `B(W)` and checks `selfCorrect B Q_c W == b_c`. -/
def quadSatTestAccepts {n m : ℕ} (inst : QuadEqF2 n m) (B : Cube (n * n) → Bool)
    (c : Cube m) (W : Cube (n * n)) : Bool :=
  selfCorrect B (combinedMatrix inst c) W == combinedRhs inst c

/-- Rejection probability of the 2-query quadratic-satisfaction test. -/
def quadSatTestRejectProb {n m : ℕ} (inst : QuadEqF2 n m) (B : Cube (n * n) → Bool) : ℝ :=
  expCube fun c => expCube fun W =>
    if quadSatTestAccepts inst B c W then (0 : ℝ) else 1

theorem quadSatTestRejectProb_nonneg {n m : ℕ} (inst : QuadEqF2 n m) (B : Cube (n * n) → Bool) :
    0 ≤ quadSatTestRejectProb inst B :=
  expCube_nonneg fun _ => expCube_nonneg fun _ => by split_ifs <;> norm_num

/-- Residual vector `e ↦ (∑ p, Q_e(p) x_{p.1} x_{p.2}) + rhs_e` over `𝔽₂`. -/
private def quadResidual {n m : ℕ} (inst : QuadEqF2 n m) (a : Cube n) : Cube m :=
  fun e => f2ToBool
    ((∑ p : Fin n × Fin n, inst.Q e p * boolToF2 (a p.1) * boolToF2 (a p.2)) + inst.rhs e)

private theorem hadamard_combinedMatrix_xor_rhs {n m : ℕ} (inst : QuadEqF2 n m)
    (a : Cube n) (c : Cube m) :
    xor (hadamard (outerProd a a) (combinedMatrix inst c)) (combinedRhs inst c) =
      hadamard (quadResidual inst a) c := by
  apply boolToF2_injective
  rw [boolToF2_xor, boolToF2_hadamard_flatten, boolToF2_hadamard]
  simp only [outerProd, combinedMatrix, combinedRhs, quadResidual, unflatten_flatten,
    boolToF2_f2ToBool, boolToF2_and]
  have h1 :
      (∑ p : Fin n × Fin n,
        boolToF2 (a p.1) * boolToF2 (a p.2) * ∑ e : Fin m, boolToF2 (c e) * inst.Q e p) =
      ∑ e : Fin m, boolToF2 (c e) *
        ∑ p : Fin n × Fin n, inst.Q e p * boolToF2 (a p.1) * boolToF2 (a p.2) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ => by ring
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => by ring

theorem quadSat_test_complete {n m : ℕ} (inst : QuadEqF2 n m) (a : Cube n)
    (hsat : inst.SatisfiedBy (fun i => boolToF2 (a i))) :
    quadSatTestRejectProb inst (hadamard (outerProd a a)) = 0 := by
  have hres : quadResidual inst a = fun _ => false := by
    funext e
    simp [quadResidual, hsat e, f2_add_self, f2ToBool]
  have heq : ∀ c : Cube m,
      hadamard (outerProd a a) (combinedMatrix inst c) = combinedRhs inst c := by
    intro c
    have hx := hadamard_combinedMatrix_xor_rhs inst a c
    rw [hres] at hx
    have hz : hadamard (fun _ : Fin m => false) c = false := by
      apply boolToF2_injective
      rw [boolToF2_hadamard]
      simp [boolToF2]
    rw [hz] at hx
    cases h1 : hadamard (outerProd a a) (combinedMatrix inst c) <;>
      cases h2 : combinedRhs inst c <;> simp_all
  simp [quadSatTestRejectProb, quadSatTestAccepts, selfCorrect_hadamard, heq, expCube_const]

/-- Soundness of the 2-query quadratic-satisfaction test: if `a` does NOT satisfy `inst`, then
`quadSatTestRejectProb inst B ≥ 1 / 2 - 2 * distToLinearFn B (outerProd a a)`. -/
theorem quadSat_test_soundness {n m : ℕ} (inst : QuadEqF2 n m) (B : Cube (n * n) → Bool)
    (a : Cube n) (hunsat : ¬ inst.SatisfiedBy (fun i => boolToF2 (a i))) :
    1 / 2 - 2 * distToLinearFn B (outerProd a a) ≤ quadSatTestRejectProb inst B := by
  have hnonzero : ∃ e : Fin m, quadResidual inst a e = true := by
    unfold QuadEqF2.SatisfiedBy at hunsat
    push Not at hunsat
    obtain ⟨e, he⟩ := hunsat
    refine ⟨e, ?_⟩
    unfold quadResidual f2ToBool
    rw [decide_eq_true_eq]
    generalize hval :
      (∑ p : Fin n × Fin n, inst.Q e p * boolToF2 (a p.1) * boolToF2 (a p.2)) = u at he ⊢
    generalize hrhs : inst.rhs e = v at he ⊢
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
      first | exact (he rfl).elim | decide
  have hhalf :
      expCube (fun c : Cube m =>
        if hadamard (outerProd a a) (combinedMatrix inst c) = combinedRhs inst c
        then (0 : ℝ) else 1) = 1 / 2 := by
    have heqf :
        (fun c : Cube m =>
          if hadamard (outerProd a a) (combinedMatrix inst c) = combinedRhs inst c
          then (0 : ℝ) else 1) =
        (fun c : Cube m => if hadamard (quadResidual inst a) c = true then (1 : ℝ) else 0) := by
      funext c
      have hx := hadamard_combinedMatrix_xor_rhs inst a c
      cases h1 : hadamard (outerProd a a) (combinedMatrix inst c) <;>
        cases h2 : combinedRhs inst c <;> simp_all
    rw [heqf]
    exact innerProdMod2_nonzero_prob hnonzero
  have hpt : ∀ c : Cube m, ∀ W : Cube (n * n),
      (if hadamard (outerProd a a) (combinedMatrix inst c) = combinedRhs inst c
        then (0 : ℝ) else 1) ≤
      (if quadSatTestAccepts inst B c W then (0 : ℝ) else 1) +
      (if selfCorrect B (combinedMatrix inst c) W =
          hadamard (outerProd a a) (combinedMatrix inst c) then (0 : ℝ) else 1) := by
    intro c W
    by_cases hsc :
        selfCorrect B (combinedMatrix inst c) W =
          hadamard (outerProd a a) (combinedMatrix inst c)
    · simp only [quadSatTestAccepts, hsc]
      cases hadamard (outerProd a a) (combinedMatrix inst c) <;>
        cases combinedRhs inst c <;> simp
    · split_ifs <;> norm_num
  have hinner : ∀ c : Cube m,
      (if hadamard (outerProd a a) (combinedMatrix inst c) = combinedRhs inst c
        then (0 : ℝ) else 1) ≤
      (expCube fun W => if quadSatTestAccepts inst B c W then (0 : ℝ) else 1) +
      2 * distToLinearFn B (outerProd a a) := by
    intro c
    have hW := expCube_mono (hpt c)
    rw [expCube_const, expCube_add] at hW
    linarith [selfCorrect_error_le_two_dist B (outerProd a a) (combinedMatrix inst c)]
  have htot := expCube_mono hinner
  rw [hhalf, expCube_add, expCube_const] at htot
  unfold quadSatTestRejectProb
  linarith

/-! ## Part 3: Complete 4-Query Hadamard PCP Theorem (`NP ⊆ PCP(poly(n), O(1))`) -/

/-- Query address space of the Hadamard PCP: either the linear table `A : Cube n → Bool`
or the quadratic table `B : Cube (n * n) → Bool`. -/
abbrev HadamardQuery (n : ℕ) := Cube n ⊕ Cube (n * n)

/-- Product randomness space ensuring exact uniform `1/4` selection among the 4 sub-tests
(BLR on `A`, BLR on `B`, 4-query tensor consistency, and 2-query quadratic satisfaction). -/
abbrev HadamardRand (n m : ℕ) :=
  Fin 4 × Cube n × Cube n × Cube (n * n) × Cube (n * n) × Cube m

/-- Linear table component `A` extracted from a unified Hadamard PCP proof `π`. -/
def proofA {n : ℕ} (π : HadamardQuery n → Bool) : Cube n → Bool :=
  fun x => π (Sum.inl x)

/-- Quadratic table component `B` extracted from a unified Hadamard PCP proof `π`. -/
def proofB {n : ℕ} (π : HadamardQuery n → Bool) : Cube (n * n) → Bool :=
  fun W => π (Sum.inr W)

/-- Honest Hadamard PCP proof `(hadamard a, hadamard (a ⊗ a))` for a satisfying assignment `x`. -/
def honestHadamardProof {n : ℕ} (x : Fin n → ZMod 2) : HadamardQuery n → Bool :=
  let a : Cube n := fun i => f2ToBool (x i)
  Sum.elim (hadamard a) (hadamard (outerProd a a))

/-- The unified **4-query Hadamard PCP verifier** for `QuadEqF2 n m`.
It selects one of the 4 sub-tests uniformly at random:
* Branch 0: BLR linearity test on `A` (3 queries, padded to 4)
* Branch 1: BLR linearity test on `B` (3 queries, padded to 4)
* Branch 2: Self-corrected Freivalds tensor-consistency test (4 queries)
* Branch 3: Self-corrected quadratic-satisfaction test (2 queries, padded to 4) -/
def hadamardPCP {n m : ℕ} (inst : QuadEqF2 n m) :
    PCPVerifier (HadamardRand n m) (HadamardQuery n) Bool where
  q := 4
  queries
    | (⟨0, _⟩, r, s, _, _, _) =>
        ![Sum.inl r, Sum.inl s, Sum.inl (vecXor r s), Sum.inl r]
    | (⟨1, _⟩, _, _, W₁, W₂, _) =>
        ![Sum.inr W₁, Sum.inr W₂, Sum.inr (vecXor W₁ W₂), Sum.inr W₁]
    | (⟨2, _⟩, r, s, W₁, _, _) =>
        ![Sum.inl r, Sum.inl s, Sum.inr (vecXor (outerProd r s) W₁), Sum.inr W₁]
    | (⟨3, _⟩, _, _, W₁, _, c) =>
        ![Sum.inr (vecXor (combinedMatrix inst c) W₁), Sum.inr W₁, Sum.inr W₁, Sum.inr W₁]
  decide
    | (⟨0, _⟩, _, _, _, _, _), ans => (xor (ans 0) (ans 1)) == ans 2
    | (⟨1, _⟩, _, _, _, _, _), ans => (xor (ans 0) (ans 1)) == ans 2
    | (⟨2, _⟩, _, _, _, _, _), ans => (ans 0 && ans 1) == xor (ans 2) (ans 3)
    | (⟨3, _⟩, _, _, _, _, c), ans => xor (ans 0) (ans 1) == combinedRhs inst c

theorem hadamardPCP_queryCount {n m : ℕ} (inst : QuadEqF2 n m) :
    (hadamardPCP inst).q = 4 := rfl

/-- Exact Hadamard PCP proof length: `2^n + 2^(n * n)` bits. -/
theorem hadamardQuery_card (n : ℕ) :
    Fintype.card (HadamardQuery n) = 2 ^ n + 2 ^ (n * n) := by
  simp [HadamardQuery, Cube, Fintype.card_sum, Fintype.card_pi]

private def expFin {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x : α, f x) / (Fintype.card α : ℝ)

private theorem expFin_cube {N : ℕ} (f : Cube N → ℝ) : expFin f = expCube f := by
  simp [expFin, expCube, Cube, Fintype.card_pi]

private theorem expFin_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    expFin f = expFin fun a => expFin fun b => f (a, b) := by
  simp only [expFin, ← Finset.sum_div, div_div, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, mul_comm]

private theorem expFin_fin4 (f : Fin 4 → ℝ) :
    expFin f = (f 0 + f 1 + f 2 + f 3) / 4 := by
  simp [expFin, Fin.sum_univ_four]

private theorem acceptProb_eq_expFin {Ω Q A : Type*} [Fintype Ω]
    (V : PCPVerifier Ω Q A) (π : Q → A) :
    V.acceptProb π = expFin fun ω : Ω => if V.accepts π ω = true then (1 : ℝ) else 0 := by
  unfold PCPVerifier.acceptProb expFin
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ω _ => by cases h : V.accepts π ω <;> simp [h]

private theorem hadamardPCP_accepts_ind_0 {n m : ℕ} (inst : QuadEqF2 n m)
    (π : HadamardQuery n → Bool) (r s : Cube n) (W₁ W₂ : Cube (n * n)) (c : Cube m) :
    (if (hadamardPCP inst).accepts π (0, r, s, W₁, W₂, c) = true then (1 : ℝ) else 0) =
      if xor (proofA π r) (proofA π s) = proofA π (vecXor r s) then (1 : ℝ) else 0 := by
  change (if (xor (proofA π r) (proofA π s) == proofA π (vecXor r s)) = true
    then (1 : ℝ) else 0) = _
  simp only [beq_iff_eq]

private theorem hadamardPCP_accepts_ind_1 {n m : ℕ} (inst : QuadEqF2 n m)
    (π : HadamardQuery n → Bool) (r s : Cube n) (W₁ W₂ : Cube (n * n)) (c : Cube m) :
    (if (hadamardPCP inst).accepts π (1, r, s, W₁, W₂, c) = true then (1 : ℝ) else 0) =
      if xor (proofB π W₁) (proofB π W₂) = proofB π (vecXor W₁ W₂) then (1 : ℝ) else 0 := by
  change (if (xor (proofB π W₁) (proofB π W₂) == proofB π (vecXor W₁ W₂)) = true
    then (1 : ℝ) else 0) = _
  simp only [beq_iff_eq]

private theorem hadamardPCP_accepts_ind_2 {n m : ℕ} (inst : QuadEqF2 n m)
    (π : HadamardQuery n → Bool) (r s : Cube n) (W₁ W₂ : Cube (n * n)) (c : Cube m) :
    (if (hadamardPCP inst).accepts π (2, r, s, W₁, W₂, c) = true then (1 : ℝ) else 0) =
      1 - (if tensorTestAccepts (proofA π) (proofB π) r s W₁ then (0 : ℝ) else 1) := by
  change (if tensorTestAccepts (proofA π) (proofB π) r s W₁ = true then (1 : ℝ) else 0) = _
  cases tensorTestAccepts (proofA π) (proofB π) r s W₁ <;> norm_num

private theorem hadamardPCP_accepts_ind_3 {n m : ℕ} (inst : QuadEqF2 n m)
    (π : HadamardQuery n → Bool) (r s : Cube n) (W₁ W₂ : Cube (n * n)) (c : Cube m) :
    (if (hadamardPCP inst).accepts π (3, r, s, W₁, W₂, c) = true then (1 : ℝ) else 0) =
      1 - (if quadSatTestAccepts inst (proofB π) c W₁ then (0 : ℝ) else 1) := by
  change (if quadSatTestAccepts inst (proofB π) c W₁ = true then (1 : ℝ) else 0) = _
  cases quadSatTestAccepts inst (proofB π) c W₁ <;> norm_num

/-- Exact decomposition of `hadamardPCP` acceptance probability into the average of its 4 sub-tests. -/
theorem hadamardPCP_acceptProb_eq {n m : ℕ} (inst : QuadEqF2 n m)
    (π : HadamardQuery n → Bool) :
    (hadamardPCP inst).acceptProb π =
      (blrAcceptProb (proofA π) +
       blrAcceptProb (proofB π) +
       (1 - tensorTestRejectProb (proofA π) (proofB π)) +
       (1 - quadSatTestRejectProb inst (proofB π))) / 4 := by
  rw [acceptProb_eq_expFin, expFin_prod, expFin_fin4]
  congr 1
  have h0 :
      (expFin fun x : Cube n × Cube n × Cube (n * n) × Cube (n * n) × Cube m =>
        if (hadamardPCP inst).accepts π (0, x) = true then (1 : ℝ) else 0) =
      blrAcceptProb (proofA π) := by
    rw [expFin_prod, expFin_cube]
    simp_rw [expFin_prod, expFin_cube, hadamardPCP_accepts_ind_0, expCube_const]
    rfl
  have h1 :
      (expFin fun x : Cube n × Cube n × Cube (n * n) × Cube (n * n) × Cube m =>
        if (hadamardPCP inst).accepts π (1, x) = true then (1 : ℝ) else 0) =
      blrAcceptProb (proofB π) := by
    rw [expFin_prod, expFin_cube]
    simp_rw [expFin_prod, expFin_cube, hadamardPCP_accepts_ind_1, expCube_const]
    rfl
  have h2 :
      (expFin fun x : Cube n × Cube n × Cube (n * n) × Cube (n * n) × Cube m =>
        if (hadamardPCP inst).accepts π (2, x) = true then (1 : ℝ) else 0) =
      1 - tensorTestRejectProb (proofA π) (proofB π) := by
    rw [expFin_prod, expFin_cube]
    simp_rw [expFin_prod, expFin_cube, hadamardPCP_accepts_ind_2, expCube_sub, expCube_const]
    rfl
  have h3 :
      (expFin fun x : Cube n × Cube n × Cube (n * n) × Cube (n * n) × Cube m =>
        if (hadamardPCP inst).accepts π (3, x) = true then (1 : ℝ) else 0) =
      1 - quadSatTestRejectProb inst (proofB π) := by
    rw [expFin_prod, expFin_cube]
    simp_rw [expFin_prod, expFin_cube, hadamardPCP_accepts_ind_3, expCube_sub, expCube_const]
    rw [expCube_comm]
    rfl
  rw [h0, h1, h2, h3]

/-- **Completeness of the 4-Query Hadamard PCP:**
every satisfiable `QuadEqF2` instance admits an explicit Hadamard proof accepted with probability `1`. -/
theorem hadamard_pcp_complete {n m : ℕ} (inst : QuadEqF2 n m)
    (hsat : inst.Satisfiable) :
    ∃ π : HadamardQuery n → Bool, (hadamardPCP inst).acceptProb π = 1 := by
  obtain ⟨x, hx⟩ := hsat
  refine ⟨honestHadamardProof x, ?_⟩
  rw [hadamardPCP_acceptProb_eq]
  let a : Cube n := fun i => f2ToBool (x i)
  have hA : proofA (honestHadamardProof x) = hadamard a := rfl
  have hB : proofB (honestHadamardProof x) = hadamard (outerProd a a) := rfl
  have hxa : (fun i => boolToF2 (a i)) = x := by
    funext i; exact boolToF2_f2ToBool (x i)
  rw [hA, hB, blr_acceptProb_hadamard, blr_acceptProb_hadamard, tensorTest_complete,
    quadSat_test_complete inst a (hxa.symm ▸ hx)]
  norm_num

/-- **Unconditional Soundness of the 4-Query Hadamard PCP (`≤ 79 / 80`):**
for every unsatisfiable `QuadEqF2 n m` instance and EVERY proof `π` (arbitrary Boolean oracle),
the 4-query verifier accepts with probability at most `79 / 80`, independent of `n` and `m`. -/
theorem hadamard_pcp_sound {n m : ℕ} (inst : QuadEqF2 n m)
    (hunsat : ¬ inst.Satisfiable) (π : HadamardQuery n → Bool) :
    (hadamardPCP inst).acceptProb π ≤ 79 / 80 := by
  rw [hadamardPCP_acceptProb_eq]
  let A := proofA π
  let B := proofB π
  have hA1 : blrAcceptProb A ≤ 1 := blrAcceptProb_le_one A
  have hB1 : blrAcceptProb B ≤ 1 := blrAcceptProb_le_one B
  have hT0 : 0 ≤ tensorTestRejectProb A B := tensorTestRejectProb_nonneg A B
  have hQ0 : 0 ≤ quadSatTestRejectProb inst B := quadSatTestRejectProb_nonneg inst B
  by_cases hA : blrAcceptProb A < 1 - 1 / 20
  · linarith
  · by_cases hB : blrAcceptProb B < 1 - 1 / 20
    · linarith
    · push Not at hA hB
      obtain ⟨a, ha⟩ := blr_exists_close_linear A hA
      obtain ⟨M, hM⟩ := blr_exists_close_linear B hB
      by_cases hMat : M = outerProd a a
      · subst hMat
        have hnot : ¬ inst.SatisfiedBy (fun i => boolToF2 (a i)) :=
          fun hs => hunsat ⟨fun i => boolToF2 (a i), hs⟩
        have hqs := quadSat_test_soundness inst B a hnot
        linarith
      · have hts := tensorTest_soundness A B a M hMat
        linarith

/-- Unified completeness-`1` / soundness-`79 / 80` PCP specification for `hadamardPCP`. -/
theorem hadamard_pcp_spec {n m : ℕ} (inst : QuadEqF2 n m) :
    (hadamardPCP inst).HasCompletenessSoundness inst.Satisfiable 1 (79 / 80) :=
  ⟨fun h => by
      obtain ⟨π, hπ⟩ := hadamard_pcp_complete inst h
      exact ⟨π, hπ.ge⟩,
   fun h π => hadamard_pcp_sound inst h π⟩

/-- Parallel-amplified Hadamard PCP: `4 * k` queries, completeness `1`, soundness `≤ (79 / 80)^k`. -/
theorem hadamard_pcp_amplified {n m : ℕ} (inst : QuadEqF2 n m) (k : ℕ) :
    (repeatPCP (hadamardPCP inst) k).q = 4 * k ∧
    (inst.Satisfiable → ∃ π, (repeatPCP (hadamardPCP inst) k).acceptProb π = 1) ∧
    (¬ inst.Satisfiable → ∀ π, (repeatPCP (hadamardPCP inst) k).acceptProb π ≤ (79 / 80 : ℝ) ^ k) :=
  ⟨Nat.mul_comm k 4,
   fun h => by
     obtain ⟨π, hπ⟩ := hadamard_pcp_complete inst h
     exact ⟨π, repeatPCP_complete _ k π hπ⟩,
   fun h π => repeatPCP_sound _ k π (hadamard_pcp_sound inst h π)⟩

/-- Constant `224`-query (`k = 56`) Hadamard PCP achieving standard soundness `≤ 1 / 2`. -/
theorem hadamard_pcp_amplified_half {n m : ℕ} (inst : QuadEqF2 n m) :
    (repeatPCP (hadamardPCP inst) 56).q = 224 ∧
    (inst.Satisfiable → ∃ π, (repeatPCP (hadamardPCP inst) 56).acceptProb π = 1) ∧
    (¬ inst.Satisfiable → ∀ π, (repeatPCP (hadamardPCP inst) 56).acceptProb π ≤ 1 / 2) := by
  obtain ⟨hq, hc, hs⟩ := hadamard_pcp_amplified inst 56
  have hpow : ((79 / 80 : ℝ) ^ 56) ≤ 1 / 2 := by norm_num
  exact ⟨by simpa using hq, hc, fun h π => (hs h π).trans hpow⟩

/-- Unified 4-query Hadamard PCP verifier for any `3-CNF` formula `F`. -/
def threeSATPCP {n : ℕ} (F : ThreeCNF n) :
    PCPVerifier (HadamardRand (n + F.length) (F.length + F.length))
      (HadamardQuery (n + F.length)) Bool :=
  hadamardPCP (threeSAT_to_quadEqF2 F)

/-- **`NP ⊆ PCP(poly(n), O(1))` for `3-SAT`:**
every `3-SAT` instance admits an explicit 4-query PCP verifier with completeness `1` and
unconditional soundness `≤ 79 / 80`. -/
theorem threeSAT_has_const_query_pcp {n : ℕ} (F : ThreeCNF n) :
    (threeSATPCP F).q = 4 ∧
    (F.Satisfiable → ∃ π, (threeSATPCP F).acceptProb π = 1) ∧
    (¬ F.Satisfiable → ∀ π, (threeSATPCP F).acceptProb π ≤ 79 / 80) := by
  have hiff := threeSAT_satisfiable_iff_quadEqF2_satisfiable F
  exact ⟨rfl,
    fun h => hadamard_pcp_complete _ (hiff.mp h),
    fun h π => hadamard_pcp_sound _ (fun hs => h (hiff.mpr hs)) π⟩

/-- Constant `224`-query PCP for `3-SAT` with completeness `1` and soundness `≤ 1 / 2`. -/
theorem threeSAT_has_const_query_pcp_half {n : ℕ} (F : ThreeCNF n) :
    (repeatPCP (threeSATPCP F) 56).q = 224 ∧
    (F.Satisfiable → ∃ π, (repeatPCP (threeSATPCP F) 56).acceptProb π = 1) ∧
    (¬ F.Satisfiable → ∀ π, (repeatPCP (threeSATPCP F) 56).acceptProb π ≤ 1 / 2) := by
  have hiff := threeSAT_satisfiable_iff_quadEqF2_satisfiable F
  obtain ⟨hq, hc, hs⟩ := hadamard_pcp_amplified_half (threeSAT_to_quadEqF2 F)
  exact ⟨hq, fun h => hc (hiff.mp h), fun h π => hs (fun hs' => h (hiff.mpr hs')) π⟩

/-- Variable count of `cnfPCP F`. -/
abbrev cnfPCPVars {n : ℕ} (F : CNF n) : ℕ :=
  cnfThreeVars F + (cnfToThreeCNF F).length

/-- Equation count of `cnfPCP F`. -/
abbrev cnfPCPEqs {n : ℕ} (F : CNF n) : ℕ :=
  (cnfToThreeCNF F).length + (cnfToThreeCNF F).length

/-- Unified 4-query Hadamard PCP verifier for any arbitrary-width `ResolutionProofFloor.CNF n`. -/
def cnfPCP {n : ℕ} (F : CNF n) :
    PCPVerifier (HadamardRand (cnfPCPVars F) (cnfPCPEqs F))
      (HadamardQuery (cnfPCPVars F)) Bool :=
  hadamardPCP (cnfToQuadEqF2 F)

/-- Constant 4-query PCP for arbitrary `ResolutionProofFloor.CNF n` formulas. -/
theorem cnf_has_const_query_pcp {n : ℕ} (F : CNF n) :
    (cnfPCP F).q = 4 ∧
    ((∃ a : Fin n → Bool, evalCNF a F) → ∃ π, (cnfPCP F).acceptProb π = 1) ∧
    (Unsat F → ∀ π, (cnfPCP F).acceptProb π ≤ 79 / 80) := by
  have hiff := cnfToQuadEqF2_satisfiable_iff F
  refine ⟨rfl,
    fun h => hadamard_pcp_complete _ (hiff.mp h),
    fun h π => hadamard_pcp_sound _ ?_ π⟩
  intro hs
  obtain ⟨a, ha⟩ := hiff.mpr hs
  exact h a ha

/-! ## Part 4: `Cslib` `BoolCircuit` Compilation & Concrete Bitcoin `secp256k1` PCP Bridges -/

open Cslib.Circuits

/-- Map a `Cslib` circuit wire (`input` or internal `gate`) to its variable index in `Fin (m + s)`. -/
def wireVar {m s : ℕ} : Wire m s → Fin (m + s)
  | .input i => Fin.castAdd s i
  | .gate g => Fin.natAdd m g

/-- Single quadratic equation over `𝔽₂` enforcing that gate variable `zg` equals the output of
`line` under the `Cslib` De Morgan Boolean basis (`const`, `not`, `and`, `or`). -/
def gateQuadEq {m s : ℕ} (g : Fin s) (line : Line Boolean.signature m s) : QuadEq (m + s) :=
  let zg := Fin.natAdd m g
  match line with
  | ⟨.const b, _⟩ =>
      QuadEq.add (QuadEq.lin zg) (QuadEq.const (boolToF2 b))
  | ⟨.not, wires⟩ =>
      let w₀ := wireVar (wires 0)
      QuadEq.add (QuadEq.lin zg) (QuadEq.add (QuadEq.lin w₀) (QuadEq.const 1))
  | ⟨.and, wires⟩ =>
      let w₀ := wireVar (wires 0)
      let w₁ := wireVar (wires 1)
      QuadEq.add (QuadEq.lin zg) (QuadEq.quad w₀ w₁)
  | ⟨.or, wires⟩ =>
      let w₀ := wireVar (wires 0)
      let w₁ := wireVar (wires 1)
      QuadEq.add (QuadEq.lin zg)
        (QuadEq.add (QuadEq.lin w₀) (QuadEq.add (QuadEq.lin w₁) (QuadEq.quad w₀ w₁)))

private theorem gateQuadEq_satisfiedBy_iff {m s : ℕ} (g : Fin s)
    (line : Line Boolean.signature m s) (v : Fin (m + s) → ZMod 2) :
    (gateQuadEq g line).SatisfiedBy v ↔
      f2ToBool (v (Fin.natAdd m g)) =
        line.eval Boolean.interpretation
          (fun i => f2ToBool (v (Fin.castAdd s i)))
          (fun j => f2ToBool (v (Fin.natAdd m j))) := by
  let x : Fin m → Bool := fun i => f2ToBool (v (Fin.castAdd s i))
  let gates : Fin s → Bool := fun j => f2ToBool (v (Fin.natAdd m j))
  have hwire : ∀ w : Wire m s, v (wireVar w) = boolToF2 (Wire.elim x gates w) := by
    intro w
    cases w with
    | input i => exact (boolToF2_f2ToBool _).symm
    | gate j => exact (boolToF2_f2ToBool _).symm
  rcases line with ⟨op, wires⟩
  cases op with
  | const b =>
    simp only [gateQuadEq, QuadEq.SatisfiedBy, QuadEq.eval_add, QuadEq.eval_lin,
      QuadEq.eval_const, QuadEq.rhs_add, QuadEq.rhs_lin, QuadEq.rhs_const, zero_add, add_zero,
      Line.eval, Boolean.interpretation]
    constructor
    · intro h
      have := congrArg f2ToBool h
      simpa [f2ToBool_boolToF2] using this
    · intro h
      rw [← h, boolToF2_f2ToBool]
  | not =>
    simp only [gateQuadEq, QuadEq.SatisfiedBy, QuadEq.eval_add, QuadEq.eval_lin,
      QuadEq.eval_const, QuadEq.rhs_add, QuadEq.rhs_lin, QuadEq.rhs_const, zero_add, add_zero,
      Line.eval, Boolean.interpretation, Function.comp_apply]
    rw [f2_add_eq_iff, hwire (wires 0), ← boolToF2_not]
    constructor
    · intro h
      have := congrArg f2ToBool h
      simpa [f2ToBool_boolToF2] using this
    · intro h
      rw [← h, boolToF2_f2ToBool]
  | and =>
    simp only [gateQuadEq, QuadEq.SatisfiedBy, QuadEq.eval_add, QuadEq.eval_lin,
      QuadEq.eval_quad, QuadEq.rhs_add, QuadEq.rhs_lin, QuadEq.rhs_quad, add_zero,
      Line.eval, Boolean.interpretation, Function.comp_apply]
    rw [f2_add_eq_iff, add_zero, hwire (wires 0), hwire (wires 1), ← boolToF2_and]
    constructor
    · intro h
      have := congrArg f2ToBool h
      simpa [f2ToBool_boolToF2] using this
    · intro h
      rw [← h, boolToF2_f2ToBool]
  | or =>
    simp only [gateQuadEq, QuadEq.SatisfiedBy, QuadEq.eval_add, QuadEq.eval_lin,
      QuadEq.eval_quad, QuadEq.rhs_add, QuadEq.rhs_lin, QuadEq.rhs_quad, add_zero,
      Line.eval, Boolean.interpretation, Function.comp_apply]
    rw [f2_add_eq_iff, add_zero, hwire (wires 0), hwire (wires 1), ← add_assoc, ← boolToF2_or]
    constructor
    · intro h
      have := congrArg f2ToBool h
      simpa [f2ToBool_boolToF2] using this
    · intro h
      rw [← h, boolToF2_f2ToBool]

/-- Compile any single-output `Cslib` De Morgan Boolean circuit `C : BoolCircuit m 1` into a
`QuadEqF2 (m + C.size) (C.size + 1)` system (1 quadratic equation per gate + 1 output check). -/
def boolCircuit_to_quadEqF2 {m : ℕ} (C : BoolCircuit m 1) :
    QuadEqF2 (m + C.size) (C.size + 1) :=
  QuadEqF2.ofEqs <|
    Fin.lastCases
      (QuadEq.add (QuadEq.lin (wireVar (C.outputs 0))) (QuadEq.const 1))
      (fun g : Fin C.size => gateQuadEq g (C.program.lines g))

/-- Exact satisfiability equivalence for compiling `Cslib` `BoolCircuit` to `QuadEqF2`. -/
theorem boolCircuit_satisfiable_iff_quadEqF2 {m : ℕ} (C : BoolCircuit m 1) :
    (∃ x : Fin m → Bool, evalBool C x 0 = true) ↔
      (boolCircuit_to_quadEqF2 C).Satisfiable := by
  constructor
  · rintro ⟨x, hx⟩
    let gates : Fin C.size → Bool := C.program.eval Boolean.interpretation x
    let v : Fin (m + C.size) → ZMod 2 :=
      Fin.addCases (fun i => boolToF2 (x i)) (fun g => boolToF2 (gates g))
    refine ⟨v, ?_⟩
    rw [boolCircuit_to_quadEqF2, QuadEqF2.satisfiedBy_ofEqs_iff]
    intro e
    refine Fin.lastCases ?_ ?_ e
    · simp only [Fin.lastCases_last, QuadEq.SatisfiedBy, QuadEq.eval_add, QuadEq.eval_lin,
        QuadEq.eval_const, QuadEq.rhs_add, QuadEq.rhs_lin, QuadEq.rhs_const, zero_add, add_zero]
      have hwire : ∀ w : Wire m C.size,
          v (wireVar w) = boolToF2 (C.program.trace Boolean.interpretation x w) := by
        intro w
        cases w with
        | input i => simp [v, wireVar, Program.trace]
        | gate g => simp [v, wireVar, Program.trace, gates]
      rw [hwire (C.outputs 0)]
      change boolToF2 (evalBool C x 0) = 1
      simp [hx, boolToF2]
    · intro g
      simp only [Fin.lastCases_castSucc]
      rw [gateQuadEq_satisfiedBy_iff]
      have hx' : (fun i => f2ToBool (v (Fin.castAdd C.size i))) = x := by
        funext i; simp [v, f2ToBool_boolToF2]
      have hg' : (fun j => f2ToBool (v (Fin.natAdd m j))) = gates := by
        funext j; simp [v, f2ToBool_boolToF2]
      rw [hx', hg']
      have hgl : f2ToBool (v (Fin.natAdd m g)) = gates g := by simp [v, f2ToBool_boolToF2]
      rw [hgl]
      exact (C.program.lines_eval Boolean.interpretation x g).symm
  · rintro ⟨v, hv⟩
    rw [boolCircuit_to_quadEqF2, QuadEqF2.satisfiedBy_ofEqs_iff] at hv
    let x : Fin m → Bool := fun i => f2ToBool (v (Fin.castAdd C.size i))
    let gates : Fin C.size → Bool := fun g => f2ToBool (v (Fin.natAdd m g))
    have hlines : ∀ g : Fin C.size,
        (C.program.lines g).eval Boolean.interpretation x gates = gates g := by
      intro g
      have hg := hv g.castSucc
      simp only [Fin.lastCases_castSucc] at hg
      exact ((gateQuadEq_satisfiedBy_iff g (C.program.lines g) v).mp hg).symm
    have hgeval : gates = C.program.eval Boolean.interpretation x :=
      C.program.eq_eval_of_forall_lines_eval Boolean.interpretation x gates hlines
    refine ⟨x, ?_⟩
    have hout := hv (Fin.last C.size)
    simp only [Fin.lastCases_last, QuadEq.SatisfiedBy, QuadEq.eval_add, QuadEq.eval_lin,
      QuadEq.eval_const, QuadEq.rhs_add, QuadEq.rhs_lin, QuadEq.rhs_const, zero_add, add_zero]
      at hout
    have hwire : ∀ w : Wire m C.size,
        f2ToBool (v (wireVar w)) = C.program.trace Boolean.interpretation x w := by
      intro w
      cases w with
      | input i => rfl
      | gate g =>
        change gates g = C.program.eval Boolean.interpretation x g
        rw [hgeval]
    have hf := congrArg f2ToBool hout
    rw [hwire (C.outputs 0)] at hf
    simpa [evalBool, Circuit.eval, f2ToBool] using hf

/-- Compile a `Cslib` verification circuit `C : BoolCircuit (p + w) 1` with fixed public input
`pub : Fin p → Bool` and existential witness `wit : Fin w → Bool` into `QuadEqF2`. -/
def boolCircuitWithPub_to_quadEqF2 {p w : ℕ} (C : BoolCircuit (p + w) 1)
    (pub : Fin p → Bool) :
    QuadEqF2 ((p + w) + C.size) (p + (C.size + 1)) :=
  QuadEqF2.ofEqs <|
    Fin.addCases
      (fun i : Fin p =>
        QuadEq.add (QuadEq.lin (Fin.castAdd C.size (Fin.castAdd w i)))
          (QuadEq.const (boolToF2 (pub i))))
      (fun e : Fin (C.size + 1) => (boolCircuit_to_quadEqF2 C).eqAt e)

theorem boolCircuitWithPub_satisfiable_iff_quadEqF2 {p w : ℕ} (C : BoolCircuit (p + w) 1)
    (pub : Fin p → Bool) :
    (∃ wit : Fin w → Bool, evalBool C (Fin.addCases pub wit) 0 = true) ↔
      (boolCircuitWithPub_to_quadEqF2 C pub).Satisfiable := by
  constructor
  · rintro ⟨wit, hwit⟩
    let x : Fin (p + w) → Bool := Fin.addCases pub wit
    let gates : Fin C.size → Bool := C.program.eval Boolean.interpretation x
    let v : Fin ((p + w) + C.size) → ZMod 2 :=
      Fin.addCases (fun i => boolToF2 (x i)) (fun g => boolToF2 (gates g))
    refine ⟨v, ?_⟩
    rw [boolCircuitWithPub_to_quadEqF2, QuadEqF2.satisfiedBy_ofEqs_iff]
    intro e
    refine Fin.addCases ?_ ?_ e
    · intro i
      simp only [Fin.addCases_left, QuadEq.SatisfiedBy, QuadEq.eval_add, QuadEq.eval_lin,
        QuadEq.eval_const, QuadEq.rhs_add, QuadEq.rhs_lin, QuadEq.rhs_const, zero_add, add_zero]
      simp [v, x]
    · intro j
      simp only [Fin.addCases_right]
      have hbase : (boolCircuit_to_quadEqF2 C).SatisfiedBy v := by
        rw [boolCircuit_to_quadEqF2, QuadEqF2.satisfiedBy_ofEqs_iff]
        intro k
        refine Fin.lastCases ?_ ?_ k
        · simp only [Fin.lastCases_last, QuadEq.SatisfiedBy, QuadEq.eval_add, QuadEq.eval_lin,
            QuadEq.eval_const, QuadEq.rhs_add, QuadEq.rhs_lin, QuadEq.rhs_const, zero_add, add_zero]
          have hwire : ∀ wr : Wire (p + w) C.size,
              v (wireVar wr) = boolToF2 (C.program.trace Boolean.interpretation x wr) := by
            intro wr; cases wr with
            | input i => simp [v, wireVar, Program.trace]
            | gate g => simp [v, wireVar, Program.trace, gates]
          rw [hwire (C.outputs 0)]
          change boolToF2 (evalBool C x 0) = 1
          simp [x, hwit, boolToF2]
        · intro g
          simp only [Fin.lastCases_castSucc]
          rw [gateQuadEq_satisfiedBy_iff]
          have hx' : (fun i => f2ToBool (v (Fin.castAdd C.size i))) = x := by
            funext i; simp [v, f2ToBool_boolToF2]
          have hg' : (fun l => f2ToBool (v (Fin.natAdd (p + w) l))) = gates := by
            funext l; simp [v, f2ToBool_boolToF2]
          rw [hx', hg']
          have hgl : f2ToBool (v (Fin.natAdd (p + w) g)) = gates g := by
            simp [v, f2ToBool_boolToF2]
          rw [hgl]
          exact (C.program.lines_eval Boolean.interpretation x g).symm
      exact hbase j
  · rintro ⟨v, hv⟩
    rw [boolCircuitWithPub_to_quadEqF2, QuadEqF2.satisfiedBy_ofEqs_iff] at hv
    have hbase : (boolCircuit_to_quadEqF2 C).SatisfiedBy v := fun j => by
      have := hv (Fin.natAdd p j)
      simpa [Fin.addCases_right, QuadEq.SatisfiedBy, QuadEq.eval, QuadEqF2.eqAt] using this
    rw [boolCircuit_to_quadEqF2, QuadEqF2.satisfiedBy_ofEqs_iff] at hbase
    let x : Fin (p + w) → Bool := fun i => f2ToBool (v (Fin.castAdd C.size i))
    let gates : Fin C.size → Bool := fun g => f2ToBool (v (Fin.natAdd (p + w) g))
    have hlines : ∀ g : Fin C.size,
        (C.program.lines g).eval Boolean.interpretation x gates = gates g := by
      intro g
      have hg := hbase g.castSucc
      simp only [Fin.lastCases_castSucc] at hg
      exact ((gateQuadEq_satisfiedBy_iff g (C.program.lines g) v).mp hg).symm
    have hgeval : gates = C.program.eval Boolean.interpretation x :=
      C.program.eq_eval_of_forall_lines_eval Boolean.interpretation x gates hlines
    have hx_eval : evalBool C x 0 = true := by
      have hout := hbase (Fin.last C.size)
      simp only [Fin.lastCases_last, QuadEq.SatisfiedBy, QuadEq.eval_add, QuadEq.eval_lin,
        QuadEq.eval_const, QuadEq.rhs_add, QuadEq.rhs_lin, QuadEq.rhs_const, zero_add, add_zero]
        at hout
      have hwire : ∀ wr : Wire (p + w) C.size,
          f2ToBool (v (wireVar wr)) = C.program.trace Boolean.interpretation x wr := by
        intro wr; cases wr with
        | input i => rfl
        | gate g =>
          change gates g = C.program.eval Boolean.interpretation x g
          rw [hgeval]
      have hf := congrArg f2ToBool hout
      rw [hwire (C.outputs 0)] at hf
      simpa [evalBool, Circuit.eval, f2ToBool] using hf
    let wit : Fin w → Bool := fun j => x (Fin.natAdd p j)
    have hxeq : x = Fin.addCases pub wit := by
      funext idx
      refine Fin.addCases ?_ ?_ idx
      · intro i
        have hpi := hv (Fin.castAdd (C.size + 1) i)
        simp only [Fin.addCases_left, QuadEq.SatisfiedBy, QuadEq.eval_add, QuadEq.eval_lin,
          QuadEq.eval_const, QuadEq.rhs_add, QuadEq.rhs_lin, QuadEq.rhs_const, zero_add, add_zero]
          at hpi
        have hf := congrArg f2ToBool hpi
        simpa [x, f2ToBool_boolToF2] using hf
      · intro j
        simp [wit]
    exact ⟨wit, hxeq ▸ hx_eval⟩

/-- 4-query Hadamard PCP verifier for any `Cslib` Boolean circuit `C : BoolCircuit m 1`. -/
def boolCircuitPCP {m : ℕ} (C : BoolCircuit m 1) :
    PCPVerifier (HadamardRand (m + C.size) (C.size + 1)) (HadamardQuery (m + C.size)) Bool :=
  hadamardPCP (boolCircuit_to_quadEqF2 C)

theorem boolCircuit_const_query_pcp {m : ℕ} (C : BoolCircuit m 1) :
    (boolCircuitPCP C).q = 4 ∧
    ((∃ x : Fin m → Bool, evalBool C x 0 = true) → ∃ π, (boolCircuitPCP C).acceptProb π = 1) ∧
    ((∀ x : Fin m → Bool, evalBool C x 0 = false) → ∀ π, (boolCircuitPCP C).acceptProb π ≤ 79 / 80) := by
  have hiff := boolCircuit_satisfiable_iff_quadEqF2 C
  refine ⟨rfl,
    fun h => hadamard_pcp_complete _ (hiff.mp h),
    fun h π => hadamard_pcp_sound _ ?_ π⟩
  intro hs
  obtain ⟨x, hx⟩ := hiff.mpr hs
  have hf := h x
  rw [hx] at hf
  exact Bool.noConfusion hf

/-- 4-query Hadamard PCP verifier for a `Cslib` verification circuit `V : BoolCircuit (513 + w) 1`
evaluated on a concrete Bitcoin `secp256k1` public-key encoding `pub : Fin 513 → Bool`. -/
def secp256k1CircuitPCP {w : ℕ} (V : BoolCircuit (513 + w) 1) (pub : Fin 513 → Bool) :
    PCPVerifier (HadamardRand ((513 + w) + V.size) (513 + (V.size + 1)))
      (HadamardQuery ((513 + w) + V.size)) Bool :=
  hadamardPCP (boolCircuitWithPub_to_quadEqF2 V pub)

/-- **Bitcoin `secp256k1` `Cslib` Circuit-Verifier Constant-Query PCP:**
for any witness length `w`, any `Cslib` De Morgan circuit `V : BoolCircuit (513 + w) 1` verifying
a relation `R` on a `secp256k1` subgroup point `Q` and `w`-bit witness `wit`, `secp256k1CircuitPCP`
is a **4-query PCP** with completeness `1` whenever a witness exists and soundness `≤ 79 / 80`
whenever no witness exists. -/
theorem secp256k1_circuit_verifier_const_query_pcp {w : ℕ}
    (V : BoolCircuit (513 + w) 1)
    (R : Secp256k1.Subgroup → (Fin w → Bool) → Prop)
    (hV : ∀ (Q : Secp256k1.Subgroup) (wit : Fin w → Bool),
      evalBool V (Fin.addCases (encodeSecpPoint Q) wit) 0 = true ↔ R Q wit)
    (Q : Secp256k1.Subgroup) :
    (secp256k1CircuitPCP V (encodeSecpPoint Q)).q = 4 ∧
    ((∃ wit : Fin w → Bool, R Q wit) →
      ∃ π, (secp256k1CircuitPCP V (encodeSecpPoint Q)).acceptProb π = 1) ∧
    ((¬ ∃ wit : Fin w → Bool, R Q wit) →
      ∀ π, (secp256k1CircuitPCP V (encodeSecpPoint Q)).acceptProb π ≤ 79 / 80) := by
  have hiff := boolCircuitWithPub_satisfiable_iff_quadEqF2 V (encodeSecpPoint Q)
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨wit, hw⟩
    exact hadamard_pcp_complete _ (hiff.mp ⟨wit, (hV Q wit).mpr hw⟩)
  · intro hno π
    apply hadamard_pcp_sound
    intro hs
    obtain ⟨wit, hw⟩ := hiff.mpr hs
    exact hno ⟨wit, (hV Q wit).mp hw⟩

/-- **Bitcoin `secp256k1` Discrete-Log Verification Constant-Query PCP:**
if a `Cslib` circuit `V : BoolCircuit (513 + 256) 1` faithfully decides the `secp256k1` discrete-log
witness relation `decodeNat wit < n ∧ (decodeNat wit : ZMod n) • G = Q` on 513-bit public strings,
then:
* every valid `secp256k1` subgroup point `Q` has a Hadamard proof accepted by the 4-query verifier
  with probability `= 1` (by `Secp256k1.smul_gen_bijective`), and
* every 513-bit string `pub` outside the image of `encodeSecpPoint` is rejected with soundness
  `acceptProb ≤ 79 / 80` for EVERY purported proof `π`. -/
theorem secp256k1_dlog_verifier_const_query_pcp
    (V : BoolCircuit (513 + 256) 1)
    (hV : ∀ (pub : Fin 513 → Bool) (wit : Fin 256 → Bool),
      evalBool V (Fin.addCases pub wit) 0 = true ↔
        ∃ Q : Secp256k1.Subgroup,
          pub = encodeSecpPoint Q ∧
          decodeNat wit < Secp256k1.n ∧
          (decodeNat wit : ZMod Secp256k1.n) • Secp256k1.gen = Q) :
    (∀ Q : Secp256k1.Subgroup,
      (secp256k1CircuitPCP V (encodeSecpPoint Q)).q = 4 ∧
      ∃ π, (secp256k1CircuitPCP V (encodeSecpPoint Q)).acceptProb π = 1) ∧
    (∀ pub : Fin 513 → Bool, (∀ Q : Secp256k1.Subgroup, pub ≠ encodeSecpPoint Q) →
      (secp256k1CircuitPCP V pub).q = 4 ∧
      ∀ π, (secp256k1CircuitPCP V pub).acceptProb π ≤ 79 / 80) := by
  constructor
  · intro Q
    refine ⟨rfl, ?_⟩
    obtain ⟨k, hk⟩ := Secp256k1.smul_gen_bijective.2 Q
    let wit : Fin 256 → Bool := CircuitDefs.encodeNat 256 k.val
    have hk_lt : k.val < Secp256k1.n := k.val_lt
    have hk_256 : k.val < 2 ^ 256 := lt_trans hk_lt Secp256k1.n_bit_bounds.2
    have hdec : decodeNat wit = k.val := CircuitDefs.decodeNat_encodeNat 256 k.val hk_256
    have hsat : evalBool V (Fin.addCases (encodeSecpPoint Q) wit) 0 = true :=
      (hV (encodeSecpPoint Q) wit).mpr ⟨Q, rfl, hdec ▸ hk_lt, by
        rw [hdec, ZMod.natCast_zmod_val]; exact hk⟩
    exact hadamard_pcp_complete _ ((boolCircuitWithPub_satisfiable_iff_quadEqF2 V _).mp ⟨wit, hsat⟩)
  · intro pub hbad
    refine ⟨rfl, fun π => ?_⟩
    apply hadamard_pcp_sound
    intro hs
    obtain ⟨wit, hw⟩ := (boolCircuitWithPub_satisfiable_iff_quadEqF2 V pub).mpr hs
    obtain ⟨Q, hQ, _, _⟩ := (hV pub wit).mp hw
    exact hbad Q hQ

/-- 4-query Hadamard PCP verifier for the `secp256k1` expander curve-sum Tseitin CNF. -/
def secp256k1ExpanderPCP {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : ExpanderSpectralFloor.RegGraph V d) (v₀ : V) :
    PCPVerifier
      (HadamardRand (cnfPCPVars (ExpanderSpectralFloor.secp256k1ExpanderCNF G v₀))
        (cnfPCPEqs (ExpanderSpectralFloor.secp256k1ExpanderCNF G v₀)))
      (HadamardQuery (cnfPCPVars (ExpanderSpectralFloor.secp256k1ExpanderCNF G v₀)))
      Bool :=
  cnfPCP (ExpanderSpectralFloor.secp256k1ExpanderCNF G v₀)

/-- **Bitcoin `secp256k1` Expander Curve-Sum Constant-Query PCP Soundness:**
for every `d`-regular graph `G` with `d + 1 < Secp256k1.n` and every vertex `v₀ : V`, the
4-query Hadamard PCP verifier rejects every purported satisfying proof for
`secp256k1ExpanderCNF G v₀` with acceptance probability `≤ 79 / 80`, and its `56`-fold parallel
amplification uses `224` queries with acceptance probability `≤ 1 / 2`. -/
theorem secp256k1_expander_const_query_pcp {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : ExpanderSpectralFloor.RegGraph V d) (v₀ : V) (hdn : d + 1 < Secp256k1.n) :
    (secp256k1ExpanderPCP G v₀).q = 4 ∧
    (∀ π, (secp256k1ExpanderPCP G v₀).acceptProb π ≤ 79 / 80) ∧
    (repeatPCP (secp256k1ExpanderPCP G v₀) 56).q = 224 ∧
    (∀ π, (repeatPCP (secp256k1ExpanderPCP G v₀) 56).acceptProb π ≤ 1 / 2) := by
  have hunsat : Unsat (ExpanderSpectralFloor.secp256k1ExpanderCNF G v₀) :=
    ExpanderSpectralFloor.secp256k1_expander_tseitin_unsat G v₀ hdn
  have h4 := (cnf_has_const_query_pcp (ExpanderSpectralFloor.secp256k1ExpanderCNF G v₀)).2.2 hunsat
  have hpow : ((79 / 80 : ℝ) ^ 56) ≤ 1 / 2 := by norm_num
  exact ⟨rfl, h4, rfl, fun π => (repeatPCP_sound _ 56 π (h4 π)).trans hpow⟩

/-- Concrete instantiation on the full `Secp256k1.Subgroup` Paley Cayley spectral expander
(`|V| = Secp256k1.n`, `d = (n - 1) / 2`): whereas general-DAG Resolution requires
`2^(Ω((1 - λ)² d n))` clauses (`secp256k1_paley_cayley_tseitin_dag_size_lower`), the 4-query
Hadamard PCP rejects every purported satisfying proof with acceptance probability `≤ 79 / 80`. -/
theorem secp256k1_paley_cayley_const_query_pcp (v₀ : Secp256k1.Subgroup) :
    (secp256k1ExpanderPCP ExpanderSpectralFloor.secp256k1PaleyCayley v₀).q = 4 ∧
    (∀ π, (secp256k1ExpanderPCP ExpanderSpectralFloor.secp256k1PaleyCayley v₀).acceptProb π ≤
      79 / 80) := by
  have hdn : (Secp256k1.n - 1) / 2 + 1 < Secp256k1.n := by
    have h17 : 17 ≤ Secp256k1.n :=
      le_trans (by norm_num : 17 ≤ 2 ^ 255) Secp256k1.n_bit_bounds.1
    omega
  have h := secp256k1_expander_const_query_pcp ExpanderSpectralFloor.secp256k1PaleyCayley v₀ hdn
  exact ⟨h.1, h.2.1⟩

end RhoFloor.InteractivePCPFloor
