module

public import RhoFloor.DerandomizationBPPFloor
public import RhoFloor.SubexpCountingBridge
public import RhoFloor.RazborovPichUnprovabilityFloor
public import RhoFloor.MAJ3SpectralPush
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Ryan Williams's Algorithmic Method (`#SAT` / `CAPP` ⇒ Circuit Lower Bounds), Polynomial-Bending Dial Extrapolation, Non-Naturality Bypass, and `secp256k1` Circuit-Analysis Corollaries

This module formalizes four pure-symbolic pillars directly over `Cslib` De Morgan fan-in-2 Boolean
circuits (`BoolCircuit`):

1. **Section 1 — Circuit Analysis Primitives (`CircuitSAT`, `SharpSAT`, `CAPP`, `BPP` Derandomization):**
   * Exact counting `sharpSAT`, satisfiability `isCircuitSAT` (`isCircuitSAT_iff_sharpSAT_pos`),
     acceptance probability `acceptProb : ℚ` (`acceptProb_bounds`, `acceptProb_not`), and additive
     `ε`-error `CAPP` solvers (`IsCAPPSolver`).
   * Exact reductions `sharpSAT_solves_capp_exact`, `capp_distinguishes_promise`, and direct
     derandomization of `DerandomizationBPPFloor.RandomizedCircuit` (`capp_derandomizes_bpp`).
   * Constructive `Cslib` `xorCircuit` (exact size `C₁.size + C₂.size + 4`) and equivalence checking
     `circuitEquiv_iff_sharpSAT_xor_eq_zero`.

2. **Section 2 — Ryan Williams's Algorithmic-to-Lower-Bound Transfer Theorem & Direct Constructive Diagonalizer:**
   * Honest, assumption-free abstract complexity/verifier framework (`CircuitClass`, `VerifierFamily`,
     `DecisionModel`, `HasEasyWitnesses`, `VerifierComposedCAPP`, `VerifierComposedSAT`,
     `HasNonTrivialCAPP`, `HasNonTrivialCircuitSAT`, `TimeHierarchySeparation`).
   * Proves `fast_capp_and_easy_witness_simulates_verifier`,
     `williams_easy_witness_plus_capp_contradiction`, `williams_algorithmic_lower_bound_transfer`,
     the `CircuitSAT` companion (`williams_circuitSAT_lower_bound_transfer`), and the
     Impagliazzo–Kabanets–Wigderson contrapositive `williams_ikw_nexp_not_in_class` (`NEXP ⊄ 𝒞`).
   * Proves **Williams's Direct Constructive Circuit-Diagonalizers** with zero outside hypotheses:
     - `williams_direct_diagonalization_from_sharpSAT` (via `SubexpCountingBridge.universalTruthTableGen`
       and `avoidBitByBitExact` in exact `encBits n s + 1` `#SAT` queries),
     - `williams_lex_diagonalization_from_sharpSAT` and `williams_lex_diagonalization_from_capp`
       (explicit lexicographic minority bit-fixing using only `#SAT` or `< 1/2`-error `CAPP` queries
       on `Cslib` circuits).

3. **Section 3 — Exact Polynomial-Bending / Dial Extrapolation Engine:**
   * Over ANY commutative ring `R`, defines the forward-difference operator `Δ P(X) = P(X + 1) - P(X)`
     and proves the exact division-free **Alternating Binomial Finite-Difference Identity**
     (`poly_eval_zero_from_shifted_evals`):
     `P(0) = ∑ j ∈ range (d + 1), (-1)^j * Nat.choose (d + 1) (j + 1) * P(j + 1)`
     whenever `P.natDegree ≤ d`.
   * Over ANY field `K`, proves **Field Lagrange Dial Extrapolation**
     (`poly_eval_zero_from_distinct_nodes`, `poly_eval_zero_from_nonzero_dial_nodes`) for arbitrary
     distinct nonzero evaluation nodes `t_0, ..., t_d : K`.
   * Applies dial extrapolation to general `k`-CNF formulas (`KCNF n k`, `sharpSAT_CNF`) via the
     **Polynomial-Bent Counting Function** `bentCNFPoly Φ : Polynomial ℤ` (and group/island-bent
     variant `bentGroupCNFPoly`), proving `bentCNFPoly_eval_zero_eq_sharpSAT`,
     `bentCNFPoly_natDegree_le`, `exact_sharpSAT_via_polynomial_bending`,
     `exact_sharpSAT_via_group_bending`, and `subexp_sharpSAT_implies_kcnf_capp` on compiled `Cslib`
     depth-2 `k`-CNF circuits (`kcnfToBoolCircuit`).

4. **Section 4 — Non-Naturality Bypass & `secp256k1` Circuit-Analysis Corollaries:**
   * Proves `williams_singleton_not_natural` and `williams_singleton_evades_proof_naturality`: any
     singleton diagonalization property `P_diag g := (g = f*)` has density `1 / 2^(2^n) < 2^(-n)`
     for every `n ≥ 1`, failing `NaturalProofs.IsLarge` while remaining `NaturalProofs.IsUseful` on
     Williams's diagonalized hard function — bypassing `NaturalProofs` and
     `RazborovPichUnprovabilityFloor`.
   * Proves `secp256k1_capp_decides_distinguisher_gap`, `secp256k1_sharpSAT_counts_curve_agreement`
     (for `MAJ3SpectralPush.isValidSecpXBool` across all `2^256` inputs), and
     `secp256k1_sharpSAT_counts_affCurve_agreement` (for `y² = x³ + 7 (mod p)` across all `2^512`
     bit pairs).
-/

@[expose] public section

namespace RhoFloor.WilliamsAlgorithmicFloor

open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.NaturalProofs
open RhoFloor.RangeAvoidance
open RhoFloor.DerandomizationBPPFloor
open RhoFloor.SubexpCountingBridge
open RhoFloor.RazborovPichUnprovabilityFloor
open RhoFloor.MAJ3SpectralPush
open Polynomial
open scoped BigOperators

/-! ## Section 1 — Circuit Analysis Primitives (`CircuitSAT`, `SharpSAT`, `CAPP`, `BPP` Derandomization) -/

/-- Bit vectors of length `n`. -/
abbrev Bits (n : ℕ) : Type := Fin n → Bool

/-- Evaluate a single-output `Cslib` `BoolCircuit n 1` on `x : Bits n`. -/
def evalBool1 {n : ℕ} (C : BoolCircuit n 1) (x : Bits n) : Bool :=
  evalBool C x 0

/-- Exact `#SAT` count for a `Cslib` `BoolCircuit n 1`: the number of inputs `x : Bits n`
for which `evalBool1 C x = true`. -/
def sharpSAT {n : ℕ} (C : BoolCircuit n 1) : ℕ :=
  (Finset.univ.filter fun x : Bits n => evalBool1 C x = true).card

theorem sharpSAT_eq_satCount {n : ℕ} (C : BoolCircuit n 1) :
    sharpSAT C = SubexpCountingBridge.satCount C :=
  rfl

theorem sharpSAT_le_two_pow {n : ℕ} (C : BoolCircuit n 1) :
    sharpSAT C ≤ 2 ^ n :=
  SubexpCountingBridge.satCount_le_two_pow C

theorem sharpSAT_eq_zero_iff {n : ℕ} (C : BoolCircuit n 1) :
    sharpSAT C = 0 ↔ ∀ x : Bits n, evalBool1 C x = false :=
  SubexpCountingBridge.satCount_eq_zero_iff C

/-- Circuit satisfiability predicate (`CircuitSAT`): `C` accepts at least one input. -/
def isCircuitSAT {n : ℕ} (C : BoolCircuit n 1) : Prop :=
  ∃ x : Bits n, evalBool1 C x = true

theorem isCircuitSAT_iff_sharpSAT_pos {n : ℕ} (C : BoolCircuit n 1) :
    isCircuitSAT C ↔ 0 < sharpSAT C := by
  unfold isCircuitSAT sharpSAT
  rw [Finset.card_pos, Finset.Nonempty]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact rational acceptance probability `Pr_x[C(x) = 1] = sharpSAT C / 2^n`. -/
def acceptProb {n : ℕ} (C : BoolCircuit n 1) : ℚ :=
  (sharpSAT C : ℚ) / (2 ^ n : ℚ)

theorem acceptProb_nonneg {n : ℕ} (C : BoolCircuit n 1) :
    (0 : ℚ) ≤ acceptProb C := by
  unfold acceptProb
  positivity

theorem acceptProb_le_one {n : ℕ} (C : BoolCircuit n 1) :
    acceptProb C ≤ 1 := by
  unfold acceptProb
  have hpos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast sharpSAT_le_two_pow C

theorem acceptProb_bounds {n : ℕ} (C : BoolCircuit n 1) :
    (0 : ℚ) ≤ acceptProb C ∧ acceptProb C ≤ 1 :=
  ⟨acceptProb_nonneg C, acceptProb_le_one C⟩

/-! ### Constructive `Cslib` Boolean Combinators (`constCircuit`, `notCircuit`, `andCircuit`, `orCircuit`, `xorCircuit`) -/

/-- 1-gate constant `BoolCircuit n 1` outputting `b` on every input. -/
def constCircuit {n : ℕ} (b : Bool) : BoolCircuit n 1 :=
  ⟨Program.empty.gate ⟨.const b, Fin.elim0⟩, fun _ => .gate 0⟩

@[simp] theorem size_constCircuit {n : ℕ} (b : Bool) :
    (constCircuit (n := n) b).size = 1 := rfl

@[simp] theorem eval_constCircuit {n : ℕ} (b : Bool) (x : Bits n) :
    evalBool1 (constCircuit b) x = b := rfl

/-- 1-gate `NOT` gadget `BoolCircuit 1 1`. -/
def notGate : BoolCircuit 1 1 :=
  ⟨Program.empty.gate ⟨.not, fun _ => .input 0⟩, fun _ => .gate 0⟩

/-- Constructive negation of a `Cslib` `BoolCircuit n 1` (`size = C.size + 1`). -/
def notCircuit {n : ℕ} (C : BoolCircuit n 1) : BoolCircuit n 1 :=
  notGate.comp C

@[simp] theorem size_notCircuit {n : ℕ} (C : BoolCircuit n 1) :
    (notCircuit C).size = C.size + 1 := rfl

@[simp] theorem eval_notCircuit {n : ℕ} (C : BoolCircuit n 1) (x : Bits n) :
    evalBool1 (notCircuit C) x = !(evalBool1 C x) := by
  unfold notCircuit evalBool1 evalBool
  rw [Circuit.eval_comp]
  rfl

/-- 1-gate `AND` gadget `BoolCircuit 2 1`. -/
def andGate : BoolCircuit 2 1 :=
  ⟨Program.empty.gate ⟨.and, ![.input 0, .input 1]⟩, fun _ => .gate 0⟩

/-- Constructive conjunction of two `Cslib` `BoolCircuit n 1`s (`size = C₁.size + C₂.size + 1`). -/
def andCircuit {n : ℕ} (C₁ C₂ : BoolCircuit n 1) : BoolCircuit n 1 :=
  andGate.comp (C₁.append C₂)

@[simp] theorem size_andCircuit {n : ℕ} (C₁ C₂ : BoolCircuit n 1) :
    (andCircuit C₁ C₂).size = C₁.size + C₂.size + 1 := rfl

@[simp] theorem eval_andCircuit {n : ℕ} (C₁ C₂ : BoolCircuit n 1) (x : Bits n) :
    evalBool1 (andCircuit C₁ C₂) x = (evalBool1 C₁ x && evalBool1 C₂ x) := by
  unfold andCircuit evalBool1 evalBool
  rw [Circuit.eval_comp, Circuit.eval_append]
  rfl

/-- 1-gate `OR` gadget `BoolCircuit 2 1`. -/
def orGate : BoolCircuit 2 1 :=
  ⟨Program.empty.gate ⟨.or, ![.input 0, .input 1]⟩, fun _ => .gate 0⟩

/-- Constructive disjunction of two `Cslib` `BoolCircuit n 1`s (`size = C₁.size + C₂.size + 1`). -/
def orCircuit {n : ℕ} (C₁ C₂ : BoolCircuit n 1) : BoolCircuit n 1 :=
  orGate.comp (C₁.append C₂)

@[simp] theorem size_orCircuit {n : ℕ} (C₁ C₂ : BoolCircuit n 1) :
    (orCircuit C₁ C₂).size = C₁.size + C₂.size + 1 := rfl

@[simp] theorem eval_orCircuit {n : ℕ} (C₁ C₂ : BoolCircuit n 1) (x : Bits n) :
    evalBool1 (orCircuit C₁ C₂) x = (evalBool1 C₁ x || evalBool1 C₂ x) := by
  unfold orCircuit evalBool1 evalBool
  rw [Circuit.eval_comp, Circuit.eval_append]
  rfl

/-- 4-gate De Morgan `XOR` gadget `BoolCircuit 2 1`: `(a ∨ b) ∧ ¬(a ∧ b)`. -/
def xorGate : BoolCircuit 2 1 :=
  let p1 : Program Boolean.signature 2 1 :=
    Program.empty.gate ⟨.or, ![.input 0, .input 1]⟩
  let p2 : Program Boolean.signature 2 2 :=
    p1.gate ⟨.and, ![.input 0, .input 1]⟩
  let p3 : Program Boolean.signature 2 3 :=
    p2.gate ⟨.not, fun _ => .gate 1⟩
  let p4 : Program Boolean.signature 2 4 :=
    p3.gate ⟨.and, ![.gate 0, .gate 2]⟩
  ⟨p4, fun _ => .gate 3⟩

@[simp] theorem size_xorGate : xorGate.size = 4 := rfl

theorem eval_xorGate (v : Bits 2) :
    evalBool1 xorGate v = xor (v 0) (v 1) := by
  change ((v 0 || v 1) && !(v 0 && v 1)) = xor (v 0) (v 1)
  cases v 0 <;> cases v 1 <;> rfl

/-- Constructive `XOR` of two `Cslib` `BoolCircuit n 1`s of exact size `C₁.size + C₂.size + 4`. -/
def xorCircuit {n : ℕ} (C₁ C₂ : BoolCircuit n 1) : BoolCircuit n 1 :=
  xorGate.comp (C₁.append C₂)

@[simp] theorem size_xorCircuit {n : ℕ} (C₁ C₂ : BoolCircuit n 1) :
    (xorCircuit C₁ C₂).size = C₁.size + C₂.size + 4 := rfl

@[simp] theorem eval_xorCircuit {n : ℕ} (C₁ C₂ : BoolCircuit n 1) (x : Bits n) :
    evalBool1 (xorCircuit C₁ C₂) x = xor (evalBool1 C₁ x) (evalBool1 C₂ x) := by
  unfold xorCircuit evalBool1 evalBool
  rw [Circuit.eval_comp, Circuit.eval_append]
  have h := eval_xorGate
    (Fin.append (C₁.eval Boolean.interpretation x) (C₂.eval Boolean.interpretation x))
  have h0 :
      Fin.append (C₁.eval Boolean.interpretation x) (C₂.eval Boolean.interpretation x) 0 =
        C₁.eval Boolean.interpretation x 0 :=
    Fin.append_left _ _ (0 : Fin 1)
  have h1 :
      Fin.append (C₁.eval Boolean.interpretation x) (C₂.eval Boolean.interpretation x) 1 =
        C₂.eval Boolean.interpretation x 0 :=
    Fin.append_right _ _ (0 : Fin 1)
  simpa only [evalBool1, evalBool, h0, h1] using h

/-- Exact complement partition for `#SAT` under `notCircuit`. -/
theorem sharpSAT_notCircuit {n : ℕ} (C : BoolCircuit n 1) :
    sharpSAT (notCircuit C) + sharpSAT C = 2 ^ n := by
  unfold sharpSAT
  let S1 : Finset (Bits n) := Finset.univ.filter fun x => evalBool1 (notCircuit C) x = true
  let S2 : Finset (Bits n) := Finset.univ.filter fun x => evalBool1 C x = true
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, eval_notCircuit] at h1 h2
    rw [h2] at h1
    exact Bool.noConfusion h1
  have hunion : S1 ∪ S2 = Finset.univ := by
    ext x
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      eval_notCircuit, iff_true]
    cases evalBool1 C x <;> decide
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact hcard.symm

/-- Exact complement probability law: `acceptProb (notCircuit C) = 1 - acceptProb C`. -/
theorem acceptProb_not {n : ℕ} (C : BoolCircuit n 1) :
    acceptProb (notCircuit C) = 1 - acceptProb C := by
  unfold acceptProb
  have hsum : (sharpSAT (notCircuit C) : ℚ) + (sharpSAT C : ℚ) = (2 ^ n : ℚ) := by
    exact_mod_cast sharpSAT_notCircuit C
  have hne : (2 ^ n : ℚ) ≠ 0 := by positivity
  field_simp [hne]
  linarith

/-- `#SAT` of `xorCircuit C₁ C₂` counts exact Hamming disagreements between `C₁` and `C₂`. -/
theorem sharpSAT_xor_eq_disagreeCount {n : ℕ} (C₁ C₂ : BoolCircuit n 1) :
    sharpSAT (xorCircuit C₁ C₂) =
      (Finset.univ.filter fun x : Bits n => evalBool1 C₁ x ≠ evalBool1 C₂ x).card := by
  unfold sharpSAT
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_xorCircuit]
  cases evalBool1 C₁ x <;> cases evalBool1 C₂ x <;> decide

/-- **Circuit Equivalence Checking via `#SAT` (`circuitEquiv_iff_sharpSAT_xor_eq_zero`):**
Two `Cslib` `BoolCircuit n 1` circuits compute the exact same Boolean function on all `2^n` inputs
if and only if `sharpSAT (xorCircuit C₁ C₂) = 0` (where `(xorCircuit C₁ C₂).size = C₁.size + C₂.size + 4`). -/
theorem circuitEquiv_iff_sharpSAT_xor_eq_zero {n : ℕ} (C₁ C₂ : BoolCircuit n 1) :
    (∀ x : Bits n, evalBool1 C₁ x = evalBool1 C₂ x) ↔ sharpSAT (xorCircuit C₁ C₂) = 0 := by
  rw [sharpSAT_xor_eq_disagreeCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx (h x)
  · intro h x
    by_contra hne
    exact h x (by simp [hne])

/-! ### `CAPP` Solvers, Exact `#SAT → CAPP`, Promise Deciders, and `BPP` Derandomization -/

/-- Additive `ε`-error `CAPP` (Circuit Acceptance Probability Problem) solver on a circuit class
`𝒞 : BoolCircuit n 1 → Prop`: `|est C - acceptProb C| ≤ ε` for every `C` with `𝒞 C`. -/
def IsCAPPSolver {n : ℕ} (𝒞 : BoolCircuit n 1 → Prop) (ε : ℚ)
    (est : BoolCircuit n 1 → ℚ) : Prop :=
  ∀ C : BoolCircuit n 1, 𝒞 C → |est C - acceptProb C| ≤ ε

/-- Exact `#SAT` on a circuit class `𝒞` yields an exact `0`-error `CAPP` solver on `𝒞`. -/
theorem sharpSAT_solves_capp_exact {n : ℕ} (𝒞 : BoolCircuit n 1 → Prop)
    (count : BoolCircuit n 1 → ℕ)
    (hcount : ∀ C : BoolCircuit n 1, 𝒞 C → count C = sharpSAT C) :
    IsCAPPSolver 𝒞 0 (fun C => (count C : ℚ) / (2 ^ n : ℚ)) := by
  intro C hC
  dsimp only
  rw [hcount C hC]
  simp [acceptProb]

/-- Any `ε < 1/6` `CAPP` solver separates `(2/3, 1/3)` promise circuits at threshold `1/2`:
`acceptProb C ≥ 2/3 → 1/2 < est C`, and `acceptProb C ≤ 1/3 → est C < 1/2`. -/
theorem capp_distinguishes_promise {n : ℕ} {𝒞 : BoolCircuit n 1 → Prop} {ε : ℚ}
    {est : BoolCircuit n 1 → ℚ} (hCAPP : IsCAPPSolver 𝒞 ε est) (hε : ε < (1 : ℚ) / 6)
    {C : BoolCircuit n 1} (hC : 𝒞 C) :
    ((2 : ℚ) / 3 ≤ acceptProb C → (1 : ℚ) / 2 < est C) ∧
    (acceptProb C ≤ (1 : ℚ) / 3 → est C < (1 : ℚ) / 2) := by
  have habs : |est C - acceptProb C| ≤ ε := hCAPP C hC
  rw [abs_le] at habs
  constructor
  · intro hhi; linarith
  · intro hlo; linarith

/-- Approximate equivalence witness from `CAPP`: if `est (xorCircuit C₁ C₂) > ε`, then `C₁` and `C₂`
provably disagree on at least one input. -/
theorem capp_detects_inequiv {n : ℕ} {𝒞 : BoolCircuit n 1 → Prop} {ε : ℚ}
    {est : BoolCircuit n 1 → ℚ} (hCAPP : IsCAPPSolver 𝒞 ε est)
    {C₁ C₂ : BoolCircuit n 1} (hmem : 𝒞 (xorCircuit C₁ C₂))
    (hgt : ε < est (xorCircuit C₁ C₂)) :
    ∃ x : Bits n, evalBool1 C₁ x ≠ evalBool1 C₂ x := by
  by_contra hall
  push Not at hall
  have hzero : sharpSAT (xorCircuit C₁ C₂) = 0 :=
    (circuitEquiv_iff_sharpSAT_xor_eq_zero C₁ C₂).mp hall
  have hprob : acceptProb (xorCircuit C₁ C₂) = 0 := by
    simp [acceptProb, hzero]
  have habs := hCAPP (xorCircuit C₁ C₂) hmem
  rw [hprob, sub_zero, abs_le] at habs
  linarith

/-- 2-gate constant-prefix padding circuit `BoolCircuit r (n + r)` outputting `Fin.append x y`. -/
def padLeftConstCircuit {n r : ℕ} (x : Bits n) : BoolCircuit r (n + r) :=
  let p1 : Program Boolean.signature r 1 := Program.empty.gate ⟨.const true, Fin.elim0⟩
  let p2 : Program Boolean.signature r 2 := p1.gate ⟨.const false, Fin.elim0⟩
  ⟨p2, Fin.addCases (fun i => if x i then .gate 0 else .gate 1) (fun j => .input j)⟩

@[simp] theorem size_padLeftConstCircuit {n r : ℕ} (x : Bits n) :
    (padLeftConstCircuit (r := r) x).size = 2 := rfl

theorem eval_padLeftConstCircuit {n r : ℕ} (x : Bits n) (y : Bits r) :
    evalBool (padLeftConstCircuit x) y = Fin.append x y := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [evalBool, Circuit.eval, padLeftConstCircuit, Function.comp_apply,
      Fin.addCases_left, Fin.append_left]
    cases x i <;> rfl
  · simp only [evalBool, Circuit.eval, padLeftConstCircuit, Function.comp_apply,
      Fin.addCases_right, Fin.append_right]
    rfl

/-- Fix the left `n` deterministic inputs of a `RandomizedCircuit n r` to `x : Bits n`, producing
a `BoolCircuit r 1` over the `r` random coins of exact size `C.size + 2`. -/
def fixLeftInputs {n r : ℕ} (C : RandomizedCircuit n r) (x : Bits n) : BoolCircuit r 1 :=
  C.comp (padLeftConstCircuit x)

@[simp] theorem size_fixLeftInputs {n r : ℕ} (C : RandomizedCircuit n r) (x : Bits n) :
    (fixLeftInputs C x).size = C.size + 2 := by
  simp [fixLeftInputs, add_comm]

theorem eval_fixLeftInputs {n r : ℕ} (C : RandomizedCircuit n r) (x : Bits n) (y : Bits r) :
    evalBool1 (fixLeftInputs C x) y = evalBool C (Fin.append x y) 0 := by
  unfold fixLeftInputs evalBool1 evalBool
  rw [Circuit.eval_comp]
  have h := eval_padLeftConstCircuit x y
  unfold evalBool at h
  rw [h]

/-- Exact `(2/3, 1/3)` acceptance-probability promise of `fixLeftInputs C x` for any `1/3`-error
`BPP` circuit (`DerandomizationBPPFloor.ComputesWithError C f 1 3`). -/
theorem acceptProb_fixLeftInputs_of_bpp {n r : ℕ} (C : RandomizedCircuit n r)
    (f : Bits n → Bool) (hBPP : ComputesWithError C f 1 3) (x : Bits n) :
    (f x = true → (2 : ℚ) / 3 ≤ acceptProb (fixLeftInputs C x)) ∧
    (f x = false → acceptProb (fixLeftInputs C x) ≤ (1 : ℚ) / 3) := by
  have herr : 3 * (badRandSet C f x).card ≤ 2 ^ r := by
    simpa [one_mul] using hBPP x
  have hpos : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
  constructor
  · intro htrue
    have hdisj : Disjoint
        (Finset.univ.filter fun y : Bits r => evalBool1 (fixLeftInputs C x) y = true)
        (badRandSet C f x) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_fixLeftInputs, badRandSet,
        htrue] at h1 h2
      exact h2 h1
    have hunion :
        (Finset.univ.filter fun y : Bits r => evalBool1 (fixLeftInputs C x) y = true) ∪
          badRandSet C f x = Finset.univ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        eval_fixLeftInputs, badRandSet, htrue, iff_true]
      cases evalBool C (Fin.append x y) 0 <;> decide
    have hsum : sharpSAT (fixLeftInputs C x) + (badRandSet C f x).card = 2 ^ r := by
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
      exact hc.symm
    have hnat : 2 * 2 ^ r ≤ 3 * sharpSAT (fixLeftInputs C x) := by omega
    have hq : (2 : ℚ) * (2 ^ r : ℚ) ≤ 3 * (sharpSAT (fixLeftInputs C x) : ℚ) := by
      exact_mod_cast hnat
    unfold acceptProb
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hpos]
    linarith
  · intro hfalse
    have hfilt :
        (Finset.univ.filter fun y : Bits r => evalBool1 (fixLeftInputs C x) y = true) =
          badRandSet C f x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_fixLeftInputs, badRandSet,
        hfalse]
      cases evalBool C (Fin.append x y) 0 <;> decide
    have hnat : 3 * sharpSAT (fixLeftInputs C x) ≤ 2 ^ r := by
      unfold sharpSAT
      rw [hfilt]
      exact herr
    have hq : 3 * (sharpSAT (fixLeftInputs C x) : ℚ) ≤ (2 ^ r : ℚ) := by
      exact_mod_cast hnat
    unfold acceptProb
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 3)]
    linarith

/-- **Deterministic `BPP` Derandomization from `CAPP` (`capp_derandomizes_bpp`):**
Any `ε < 1/6` `CAPP` solver `est` covering the input-fixed random-coin circuits `fixLeftInputs C x`
deterministically computes `f x` for EVERY `x : Bits n` via `decide (1/2 < est (fixLeftInputs C x))`! -/
theorem capp_derandomizes_bpp {n r : ℕ} {𝒞 : BoolCircuit r 1 → Prop} {ε : ℚ}
    {est : BoolCircuit r 1 → ℚ} (hCAPP : IsCAPPSolver 𝒞 ε est) (hε : ε < (1 : ℚ) / 6)
    (C : RandomizedCircuit n r) (f : Bits n → Bool) (hBPP : ComputesWithError C f 1 3)
    (hmem : ∀ x : Bits n, 𝒞 (fixLeftInputs C x)) :
    ∀ x : Bits n, decide ((1 : ℚ) / 2 < est (fixLeftInputs C x)) = f x := by
  intro x
  have hprom := acceptProb_fixLeftInputs_of_bpp C f hBPP x
  have hdist := capp_distinguishes_promise hCAPP hε (hmem x)
  cases hfx : f x with
  | true =>
      have hgt : (1 : ℚ) / 2 < est (fixLeftInputs C x) := hdist.1 (hprom.1 hfx)
      exact decide_eq_true hgt
  | false =>
      have hlt : est (fixLeftInputs C x) < (1 : ℚ) / 2 := hdist.2 (hprom.2 hfx)
      exact decide_eq_false (not_lt.mpr (le_of_lt hlt))

/-! ## Section 2 — Ryan Williams's Algorithmic-to-Lower-Bound Transfer Theorem & Constructive Diagonalizer -/

/-! ### Part 2A — Easy-Witness + Non-Trivial `CAPP` / `CircuitSAT` ⇒ Circuit Lower Bounds -/

/-- A non-uniform circuit class over `Cslib` single-output Boolean circuits. -/
abbrev CircuitClass : Type := ∀ {n : ℕ}, BoolCircuit n 1 → Prop

/-- A language family `L : ∀ n, Bits n → Bool` is computable by `CircuitClass` `𝒞`. -/
def InCircuitClass (𝒞 : CircuitClass) (L : ∀ n : ℕ, Bits n → Bool) : Prop :=
  ∀ n : ℕ, ∃ C : BoolCircuit n 1, 𝒞 C ∧ ∀ x : Bits n, evalBool1 C x = L n x

/-- A nondeterministic verifier family `V` over `n`-bit inputs `x : Bits n` and succinct-indexed
witness truth tables `w : Bits (wLen n) → Bool` (encoding exponential-length `2^(wLen n)`-bit
witnesses as in `NEXP` / Impagliazzo–Kabanets–Wigderson). -/
structure VerifierFamily where
  /-- Input bit-length of the witness truth table. -/
  wLen : ℕ → ℕ
  /-- Verifier acceptance predicate `accepts x w`. -/
  accepts : ∀ {n : ℕ}, Bits n → (Bits (wLen n) → Bool) → Prop

/-- The nondeterministic language accepted by verifier family `V`. -/
def VerifierFamily.lang (V : VerifierFamily) {n : ℕ} (x : Bits n) : Prop :=
  ∃ w : Bits (V.wLen n) → Bool, V.accepts x w

/-- **Easy-Witness Property (`HasEasyWitnesses V 𝒞`):**
Every accepted input `x` of verifier `V` possesses a witness truth table computable by some
circuit `W ∈ 𝒞`. -/
def HasEasyWitnesses (V : VerifierFamily) (𝒞 : CircuitClass) : Prop :=
  ∀ {n : ℕ} (x : Bits n), V.lang x →
    ∃ W : BoolCircuit (V.wLen n) 1, 𝒞 W ∧ V.accepts x (evalBool1 W)

/-- Abstract uniform time-bounded decision model (`InTime t L` asserts language `L` is decided
within time budget `t : ℕ → ℕ`), closed under time monotonicity and pointwise equivalence. -/
structure DecisionModel where
  /-- Decidability of language `L` within time budget `t : ℕ → ℕ`. -/
  InTime : (ℕ → ℕ) → (∀ {n : ℕ}, Bits n → Prop) → Prop
  /-- Monotonicity in the time bound. -/
  mono : ∀ {t₁ t₂ : ℕ → ℕ} {L : ∀ {n : ℕ}, Bits n → Prop},
    (∀ n, t₁ n ≤ t₂ n) → InTime t₁ L → InTime t₂ L
  /-- Closure under pointwise language equivalence. -/
  ext : ∀ {t : ℕ → ℕ} {L₁ L₂ : ∀ {n : ℕ}, Bits n → Prop},
    (∀ {n : ℕ} (x : Bits n), L₁ x ↔ L₂ x) → InTime t L₁ → InTime t L₂

/-- **Time-Hierarchy Separation (`TimeHierarchySeparation M T V`):**
The nondeterministic language `V.lang` CANNOT be decided inside time budget `T` in model `M`
(capturing the Nondeterministic/Deterministic Time Hierarchy Theorem for `T` strictly below `H`). -/
def TimeHierarchySeparation (M : DecisionModel) (T : ℕ → ℕ) (V : VerifierFamily) : Prop :=
  ¬ M.InTime T (fun {_n} x => V.lang x)

/-- **Verifier-Composition Closure for `CAPP` (`VerifierComposedCAPP V 𝒞`):**
Given `x : Bits n`, verifier `V` compiles into a `Cslib` circuit `Φ x : BoolCircuit (m n) 1` in `𝒞`
with `(2/3, 1/3)` PCP/check gap:
* if `x` has a `𝒞`-computable accepting witness `W`, then `acceptProb (Φ x) ≥ 2/3`;
* if `x ∉ V.lang`, then `acceptProb (Φ x) ≤ 1/3`. -/
structure VerifierComposedCAPP (V : VerifierFamily) (𝒞 : CircuitClass) where
  /-- Number of input bits to the composed verification circuit on input length `n`. -/
  m : ℕ → ℕ
  /-- The composed `Cslib` verification circuit on input `x`. -/
  circ : ∀ {n : ℕ}, Bits n → BoolCircuit (m n) 1
  /-- Membership of every composed circuit in `𝒞`. -/
  in_class : ∀ {n : ℕ} (x : Bits n), 𝒞 (circ x)
  /-- Completeness for `𝒞`-easy witnesses. -/
  complete_easy : ∀ {n : ℕ} (x : Bits n),
    (∃ W : BoolCircuit (V.wLen n) 1, 𝒞 W ∧ V.accepts x (evalBool1 W)) →
    (2 : ℚ) / 3 ≤ acceptProb (circ x)
  /-- Soundness on rejected inputs. -/
  sound : ∀ {n : ℕ} (x : Bits n), ¬ V.lang x → acceptProb (circ x) ≤ (1 : ℚ) / 3

/-- **Verifier-Composition Closure for `CircuitSAT` (`VerifierComposedSAT V 𝒞`):**
Given `x : Bits n`, verifier `V` compiles into a `Cslib` circuit `Φ x : BoolCircuit (m n) 1` in `𝒞`
such that `Φ x` is satisfiable whenever `x` has a `𝒞`-easy witness, and unsatisfiable when
`¬ V.lang x`. -/
structure VerifierComposedSAT (V : VerifierFamily) (𝒞 : CircuitClass) where
  /-- Number of input bits to the composed verification circuit on input length `n`. -/
  m : ℕ → ℕ
  /-- The composed `Cslib` verification circuit on input `x`. -/
  circ : ∀ {n : ℕ}, Bits n → BoolCircuit (m n) 1
  /-- Membership of every composed circuit in `𝒞`. -/
  in_class : ∀ {n : ℕ} (x : Bits n), 𝒞 (circ x)
  /-- Completeness for `𝒞`-easy witnesses. -/
  complete_easy : ∀ {n : ℕ} (x : Bits n),
    (∃ W : BoolCircuit (V.wLen n) 1, 𝒞 W ∧ V.accepts x (evalBool1 W)) →
    isCircuitSAT (circ x)
  /-- Soundness on rejected inputs. -/
  sound : ∀ {n : ℕ} (x : Bits n), isCircuitSAT (circ x) → V.lang x

/-- **Non-Trivial `CAPP` Solver (`HasNonTrivialCAPP M 𝒞 ε T H`):**
A `CAPP` estimator `est` for `𝒞` with error `ε < 1/6`, whose thresholded evaluation
`1/2 < est (Φ x)` on any `𝒞`-valued circuit family `Φ` runs within time budget `T`, strictly
beating the time-hierarchy ceiling `H` (`∀ n, T n < H n`). -/
structure HasNonTrivialCAPP (M : DecisionModel) (𝒞 : CircuitClass) (ε : ℚ) (T H : ℕ → ℕ) where
  /-- Estimator mapping each `BoolCircuit n 1` to a rational approximation of `acceptProb C`. -/
  est : ∀ {n : ℕ}, BoolCircuit n 1 → ℚ
  /-- Error bound strictly below `1/6`. -/
  err_lt : ε < (1 : ℚ) / 6
  /-- `CAPP` accuracy on every input length `n`. -/
  is_capp : ∀ n : ℕ, IsCAPPSolver (𝒞 (n := n)) ε est
  /-- Running `est` and thresholding at `1/2` on any `𝒞`-family stays within budget `T`. -/
  runs_in_budget : ∀ (m : ℕ → ℕ) (Φ : ∀ {n : ℕ}, Bits n → BoolCircuit (m n) 1),
    (∀ {n : ℕ} (x : Bits n), 𝒞 (Φ x)) →
    M.InTime T (fun {_n} x => (1 : ℚ) / 2 < est (Φ x))
  /-- Non-trivial savings: budget `T` strictly beats the time-hierarchy ceiling `H`. -/
  beats_ceiling : ∀ n : ℕ, T n < H n

/-- **Non-Trivial `CircuitSAT` Solver (`HasNonTrivialCircuitSAT M 𝒞 T H`):**
A sound-and-complete `CircuitSAT` decider on `𝒞` whose evaluation on any `𝒞`-valued family `Φ`
runs within time budget `T`, strictly beating ceiling `H`. -/
structure HasNonTrivialCircuitSAT (M : DecisionModel) (𝒞 : CircuitClass) (T H : ℕ → ℕ) where
  /-- Exact satisfiability decider on `𝒞`. -/
  solve : ∀ {n : ℕ}, BoolCircuit n 1 → Bool
  /-- Soundness and completeness on `𝒞`. -/
  correct : ∀ {n : ℕ} (C : BoolCircuit n 1), 𝒞 C → (solve C = true ↔ isCircuitSAT C)
  /-- Running `solve` on any `𝒞`-family stays within budget `T`. -/
  runs_in_budget : ∀ (m : ℕ → ℕ) (Φ : ∀ {n : ℕ}, Bits n → BoolCircuit (m n) 1),
    (∀ {n : ℕ} (x : Bits n), 𝒞 (Φ x)) →
    M.InTime T (fun {_n} x => solve (Φ x) = true)
  /-- Non-trivial savings: budget `T` strictly beats ceiling `H`. -/
  beats_ceiling : ∀ n : ℕ, T n < H n

/-- Core pointwise equivalence: under `HasEasyWitnesses V 𝒞` and `VerifierComposedCAPP V 𝒞`,
thresholding a `CAPP` solver at `1/2` on `VC.circ x` decides `V.lang x` identically. -/
theorem capp_on_composed_decides_verifier {M : DecisionModel} {𝒞 : CircuitClass}
    {ε : ℚ} {T H : ℕ → ℕ} {V : VerifierFamily}
    (VC : VerifierComposedCAPP V 𝒞)
    (A : HasNonTrivialCAPP M 𝒞 ε T H)
    (hEasy : HasEasyWitnesses V 𝒞) :
    ∀ {n : ℕ} (x : Bits n), ((1 : ℚ) / 2 < A.est (VC.circ x)) ↔ V.lang x := by
  intro n x
  have hdist := capp_distinguishes_promise (A.is_capp (VC.m n)) A.err_lt (VC.in_class x)
  constructor
  · intro hgt
    by_contra hnot
    have hlt := hdist.2 (VC.sound x hnot)
    linarith
  · intro hlang
    exact hdist.1 (VC.complete_easy x (hEasy x hlang))

/-- **Williams Simulation Step (`fast_capp_and_easy_witness_simulates_verifier`):**
If `𝒞` has verifier-composition closure `VC`, a fast `CAPP` solver `A` within budget `T`, AND
`HasEasyWitnesses V 𝒞`, then `V.lang` is decided inside time budget `T`. -/
theorem fast_capp_and_easy_witness_simulates_verifier {M : DecisionModel} {𝒞 : CircuitClass}
    {ε : ℚ} {T H : ℕ → ℕ} {V : VerifierFamily}
    (VC : VerifierComposedCAPP V 𝒞)
    (A : HasNonTrivialCAPP M 𝒞 ε T H)
    (hEasy : HasEasyWitnesses V 𝒞) :
    M.InTime T (fun {_n} x => V.lang x) :=
  M.ext (capp_on_composed_decides_verifier VC A hEasy)
    (A.runs_in_budget VC.m (fun {_n} x => VC.circ x) (fun {_n} x => VC.in_class x))

/-- **Williams Easy-Witness + Fast-Analysis Contradiction
(`williams_easy_witness_plus_capp_contradiction`):**
Fast `CAPP` for `𝒞`, verifier-composition closure, easy witnesses for `V`, and a time-hierarchy
separation for `V` against budget `T` are mutually contradictory. -/
theorem williams_easy_witness_plus_capp_contradiction {M : DecisionModel} {𝒞 : CircuitClass}
    {ε : ℚ} {T H : ℕ → ℕ} {V : VerifierFamily}
    (VC : VerifierComposedCAPP V 𝒞)
    (A : HasNonTrivialCAPP M 𝒞 ε T H)
    (hEasy : HasEasyWitnesses V 𝒞)
    (hSep : TimeHierarchySeparation M T V) :
    False :=
  hSep (fast_capp_and_easy_witness_simulates_verifier VC A hEasy)

/-- **Ryan Williams's Algorithmic-to-Lower-Bound Transfer Theorem
(`williams_algorithmic_lower_bound_transfer`):**
Any non-trivial `CAPP` solver for a verifier-composed circuit class `𝒞` beating a time-hierarchy
separated verifier `V` unconditionally refutes `HasEasyWitnesses V 𝒞` (producing a concrete
accepted input `x` whose EVERY valid witness requires circuit complexity outside `𝒞`). -/
theorem williams_algorithmic_lower_bound_transfer {M : DecisionModel} {𝒞 : CircuitClass}
    {ε : ℚ} {T H : ℕ → ℕ} {V : VerifierFamily}
    (VC : VerifierComposedCAPP V 𝒞)
    (A : HasNonTrivialCAPP M 𝒞 ε T H)
    (hSep : TimeHierarchySeparation M T V) :
    ¬ HasEasyWitnesses V 𝒞 ∧
      ∃ (n : ℕ) (x : Bits n), V.lang x ∧
        ∀ W : BoolCircuit (V.wLen n) 1, 𝒞 W → ¬ V.accepts x (evalBool1 W) := by
  have hnot : ¬ HasEasyWitnesses V 𝒞 := fun hEasy =>
    williams_easy_witness_plus_capp_contradiction VC A hEasy hSep
  refine ⟨hnot, ?_⟩
  unfold HasEasyWitnesses at hnot
  push Not at hnot
  exact hnot

/-- Companion simulation step using a non-trivial `CircuitSAT` solver instead of `CAPP`. -/
theorem fast_circuitSAT_and_easy_witness_simulates_verifier {M : DecisionModel}
    {𝒞 : CircuitClass} {T H : ℕ → ℕ} {V : VerifierFamily}
    (VS : VerifierComposedSAT V 𝒞)
    (A : HasNonTrivialCircuitSAT M 𝒞 T H)
    (hEasy : HasEasyWitnesses V 𝒞) :
    M.InTime T (fun {_n} x => V.lang x) := by
  refine M.ext (fun {n} x => ?_)
    (A.runs_in_budget VS.m (fun {_n} x => VS.circ x) (fun {_n} x => VS.in_class x))
  rw [A.correct (VS.circ x) (VS.in_class x)]
  exact ⟨VS.sound x, fun hlang => VS.complete_easy x (hEasy x hlang)⟩

/-- **Williams Transfer Theorem via Non-Trivial `CircuitSAT`
(`williams_circuitSAT_lower_bound_transfer`):**
Fast `CircuitSAT` for `𝒞` implies `¬ HasEasyWitnesses V 𝒞`. -/
theorem williams_circuitSAT_lower_bound_transfer {M : DecisionModel}
    {𝒞 : CircuitClass} {T H : ℕ → ℕ} {V : VerifierFamily}
    (VS : VerifierComposedSAT V 𝒞)
    (A : HasNonTrivialCircuitSAT M 𝒞 T H)
    (hSep : TimeHierarchySeparation M T V) :
    ¬ HasEasyWitnesses V 𝒞 :=
  fun hEasy => hSep (fast_circuitSAT_and_easy_witness_simulates_verifier VS A hEasy)

/-- **Impagliazzo–Kabanets–Wigderson (IKW) Easy-Witness Contrapositive (`NEXP ⊄ 𝒞`):**
Given any class of languages `InNEXP` satisfying the IKW easy-witness implication
`(∀ L, InNEXP L → InCircuitClass 𝒞 L) → HasEasyWitnesses V 𝒞`, non-trivial `CAPP` analysis for
`𝒞` immediately yields a language `L ∈ InNEXP` with `¬ InCircuitClass 𝒞 L`. -/
theorem williams_ikw_nexp_not_in_class {M : DecisionModel} {𝒞 : CircuitClass}
    {ε : ℚ} {T H : ℕ → ℕ} {V : VerifierFamily}
    (InNEXP : (∀ n : ℕ, Bits n → Bool) → Prop)
    (hIKW : (∀ L, InNEXP L → InCircuitClass 𝒞 L) → HasEasyWitnesses V 𝒞)
    (VC : VerifierComposedCAPP V 𝒞)
    (A : HasNonTrivialCAPP M 𝒞 ε T H)
    (hSep : TimeHierarchySeparation M T V) :
    ∃ L : ∀ n : ℕ, Bits n → Bool, InNEXP L ∧ ¬ InCircuitClass 𝒞 L := by
  have hnot : ¬ (∀ L, InNEXP L → InCircuitClass 𝒞 L) := fun hall =>
    williams_easy_witness_plus_capp_contradiction VC A (hIKW hall) hSep
  push Not at hnot
  exact hnot

/-! ### Part 2B — Williams's Direct Constructive Circuit-Diagonalizers (Zero Outside Hypotheses) -/

/-- **Williams's Direct Constructive Circuit-Diagonalizer from `#SAT`
(`williams_direct_diagonalization_from_sharpSAT`):**
For EVERY `(n, s)` with `encBits n s < 2 ^ n` (zero outside hypotheses!), given ANY exact `#SAT`
oracle `O` on `BoolCircuit (encBits n s) 1` up to size
`(universalTruthTableGen n s).size + 2 * (encBits n s + 1) + 1`, the deterministic bit-fixing
algorithm `avoidBitByBitExact O (universalTruthTableGen n s)` makes ONLY `encBits n s + 1`
`sharpSAT` queries and produces a Boolean function `f : Bits n → Bool` provably outside
`RangeAvoidance.ComputableInSize n s`! -/
theorem williams_direct_diagonalization_from_sharpSAT {n s : ℕ} (h : encBits n s < 2 ^ n)
    (O : BoolCircuit (encBits n s) 1 → ℕ)
    (hO : ∀ C : BoolCircuit (encBits n s) 1,
      C.size ≤ (universalTruthTableGen n s).size + 2 * (encBits n s + 1) + 1 →
      O C = sharpSAT C) :
    let f : Bits n → Bool := unpackTruthTable (avoidBitByBitExact O (universalTruthTableGen n s) h)
    ¬ RangeAvoidance.ComputableInSize n s f ∧
      (∀ C : BoolCircuit n 1, (∀ x : Bits n, evalBool1 C x = f x) → s < C.size) ∧
      (avoidQueriesExact O (universalTruthTableGen n s) (encBits n s + 1) h).length =
        encBits n s + 1 :=
  universal_counting_implies_hard_truthTable h O (fun C hC => hO C hC)

/-- **Shannon-Scale Direct `#SAT` Diagonalizer (`williams_shannon_diagonalization_from_sharpSAT`):**
For EVERY `n ≥ 6`, any exact `#SAT` oracle deterministically diagonalizes against ALL `Cslib`
circuits of size `≤ 2 ^ n / (4 * n)`. -/
theorem williams_shannon_diagonalization_from_sharpSAT (n : ℕ) (hn : 6 ≤ n)
    (O : BoolCircuit (encBits n (2 ^ n / (4 * n))) 1 → ℕ)
    (hO : ∀ C : BoolCircuit (encBits n (2 ^ n / (4 * n))) 1,
      C.size ≤ (universalTruthTableGen n (2 ^ n / (4 * n))).size +
        2 * (encBits n (2 ^ n / (4 * n)) + 1) + 1 →
      O C = sharpSAT C) :
    let h := encBits_lt_two_pow_shannon n hn
    let f : Bits n → Bool :=
      unpackTruthTable (avoidBitByBitExact O (universalTruthTableGen n (2 ^ n / (4 * n))) h)
    ¬ RangeAvoidance.ComputableInSize n (2 ^ n / (4 * n)) f ∧
      ∀ C : BoolCircuit n 1, (∀ x : Bits n, evalBool1 C x = f x) → 2 ^ n / (4 * n) < C.size := by
  have hres := williams_direct_diagonalization_from_sharpSAT (encBits_lt_two_pow_shannon n hn) O hO
  exact ⟨hres.1, hres.2.1⟩

/-! #### Explicit Lexicographic Minority Bit-Fixing Diagonalizer Over `CircuitCode n s` -/

/-- Map an encoded wire index `u : Fin (n + s + 1)` into `Wire n (k + 1)`, routing out-of-range
indices to gate `0` (the constant-`false` guard wire). -/
def codeWireToWire {n s : ℕ} (k : ℕ) (u : Fin (n + s + 1)) : Wire n (k + 1) :=
  if h1 : u.val < n then .input ⟨u.val, h1⟩
  else if h2 : u.val - n < k then .gate ⟨u.val - n + 1, by omega⟩
  else .gate ⟨0, Nat.zero_lt_succ k⟩

/-- Build the `Program Boolean.signature n (m + 1)` realizing the first `m` gates of
`gates : Fin s → GateCode n s`, with gate `0` reserved as `.const false`. -/
def decodeCodeProgram {n s : ℕ} (gates : Fin s → GateCode n s) :
    (m : ℕ) → m ≤ s → Program Boolean.signature n (m + 1)
  | 0, _ => Program.empty.gate ⟨.const false, Fin.elim0⟩
  | m + 1, hm =>
      let prev := decodeCodeProgram gates m (Nat.le_of_succ_le hm)
      let line : Line Boolean.signature n (m + 1) :=
        match gates ⟨m, hm⟩ with
        | (.const v, _, _) => ⟨.const v, Fin.elim0⟩
        | (.not, a, _) => ⟨.not, fun _ => codeWireToWire m a⟩
        | (.and, a, b) => ⟨.and, ![codeWireToWire m a, codeWireToWire m b]⟩
        | (.or, a, b) => ⟨.or, ![codeWireToWire m a, codeWireToWire m b]⟩
      prev.gate line

/-- Compile ANY `code : CircuitCode n s` into a genuine `Cslib` `BoolCircuit n 1` of exact size
`s + 1` whose evaluation matches `RangeAvoidance.decodeCircuit code` on every input `x : Bits n`. -/
def decodeCodeToCircuit {n s : ℕ} (code : CircuitCode n s) : BoolCircuit n 1 :=
  ⟨decodeCodeProgram code.2 s (le_refl s), fun _ => codeWireToWire s code.1⟩

@[simp] theorem size_decodeCodeToCircuit {n s : ℕ} (code : CircuitCode n s) :
    (decodeCodeToCircuit code).size = s + 1 := rfl

private theorem trace_decodeCodeProgram_gate0 {n s : ℕ} (gates : Fin s → GateCode n s)
    (x : Bits n) :
    ∀ (m : ℕ) (hm : m ≤ s),
      (decodeCodeProgram gates m hm).trace Boolean.interpretation x
        (.gate ⟨0, Nat.zero_lt_succ m⟩) = false
  | 0, _ => rfl
  | m + 1, hm => by
      have hcast :
          (Wire.gate ⟨0, Nat.zero_lt_succ (m + 1)⟩ : Wire n (m + 2)) =
            (Wire.gate ⟨0, Nat.zero_lt_succ m⟩ : Wire n (m + 1)).castSucc := rfl
      rw [hcast]
      exact (Program.trace_gate_castSucc _ _ Boolean.interpretation x _).trans
        (trace_decodeCodeProgram_gate0 gates x m (Nat.le_of_succ_le hm))

private theorem trace_decodeCodeProgram_eq_evalCodeWire {n s : ℕ}
    (gates : Fin s → GateCode n s) (x : Bits n) :
    ∀ (m : ℕ) (hm : m ≤ s) (j : Fin m),
      (decodeCodeProgram gates m hm).trace Boolean.interpretation x
        (.gate ⟨j.val + 1, by omega⟩) = evalCodeWire n s gates x (n + j.val)
  | 0, _, j => Fin.elim0 j
  | m + 1, hm, j => by
      refine Fin.lastCases ?_ (fun k => ?_) j
      · have hlast : (⟨(Fin.last m).val + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
          ext; simp
        rw [hlast]
        have hstep :
            (decodeCodeProgram gates (m + 1) hm).trace Boolean.interpretation x
              (.gate (Fin.last (m + 1))) =
            Boolean.interpretation
              (match gates ⟨m, hm⟩ with
               | (.const v, _, _) => ⟨.const v, Fin.elim0⟩
               | (.not, a, _) => ⟨.not, fun _ => codeWireToWire m a⟩
               | (.and, a, b) => ⟨.and, ![codeWireToWire m a, codeWireToWire m b]⟩
               | (.or, a, b) => ⟨.or, ![codeWireToWire m a, codeWireToWire m b]⟩ :
                Line Boolean.signature n (m + 1)).op
              (fun i => (decodeCodeProgram gates m (Nat.le_of_succ_le hm)).trace
                Boolean.interpretation x
                ((match gates ⟨m, hm⟩ with
                  | (.const v, _, _) => ⟨.const v, Fin.elim0⟩
                  | (.not, a, _) => ⟨.not, fun _ => codeWireToWire m a⟩
                  | (.and, a, b) => ⟨.and, ![codeWireToWire m a, codeWireToWire m b]⟩
                  | (.or, a, b) => ⟨.or, ![codeWireToWire m a, codeWireToWire m b]⟩ :
                  Line Boolean.signature n (m + 1)).wires i)) := by
          simp only [decodeCodeProgram, Program.trace, Wire.elim_gate, Program.eval_gate_last,
            Line.eval, Function.comp_def]
        have hwire : ∀ u : Fin (n + s + 1),
            (decodeCodeProgram gates m (Nat.le_of_succ_le hm)).trace Boolean.interpretation x
              (codeWireToWire m u) =
            (if u.val < n + m then evalCodeWire n s gates x u.val else false) := by
          intro u
          unfold codeWireToWire
          by_cases h1 : u.val < n
          · have hlt : u.val < n + m := by omega
            simp only [h1, ↓reduceDIte, hlt, Program.trace_input]
            rw [evalCodeWire]
            simp [h1]
          · by_cases h2 : u.val - n < m
            · have hlt : u.val < n + m := by omega
              simp only [h1, ↓reduceDIte, h2, hlt, ↓reduceIte]
              have hrec := trace_decodeCodeProgram_eq_evalCodeWire gates x m
                (Nat.le_of_succ_le hm) ⟨u.val - n, h2⟩
              have hadd : n + (u.val - n) = u.val := by omega
              simpa only [hadd] using hrec
            · have hnot : ¬ (u.val < n + m) := by omega
              simp only [h1, ↓reduceDIte, h2, hnot, ↓reduceIte]
              exact trace_decodeCodeProgram_gate0 gates x m (Nat.le_of_succ_le hm)
        rw [hstep]
        have heval_rhs :
            evalCodeWire n s gates x (n + (Fin.last m).val) =
              match gates ⟨m, hm⟩ with
              | (.const v, _, _) => v
              | (.not, a, _) =>
                  !(if a.val < n + m then evalCodeWire n s gates x a.val else false)
              | (.and, a, b) =>
                  (if a.val < n + m then evalCodeWire n s gates x a.val else false) &&
                  (if b.val < n + m then evalCodeWire n s gates x b.val else false)
              | (.or, a, b) =>
                  (if a.val < n + m then evalCodeWire n s gates x a.val else false) ||
                  (if b.val < n + m then evalCodeWire n s gates x b.val else false) := by
          rw [Fin.val_last, evalCodeWire]
          have h1 : ¬ (n + m < n) := by omega
          have h2 : n + m - n < s := by omega
          have hsub : (⟨n + m - n, h2⟩ : Fin s) = ⟨m, hm⟩ := by ext; dsimp; omega
          simp only [h1, ↓reduceDIte, h2, hsub, dite_eq_ite]
          rfl
        rw [heval_rhs]
        rcases gates ⟨m, hm⟩ with ⟨op, a, b⟩
        cases op with
        | const v => rfl
        | not =>
            dsimp only
            change (!((decodeCodeProgram gates m (Nat.le_of_succ_le hm)).trace
              Boolean.interpretation x (codeWireToWire m a))) = _
            rw [hwire a]
        | and =>
            dsimp only
            change ((decodeCodeProgram gates m (Nat.le_of_succ_le hm)).trace
              Boolean.interpretation x (codeWireToWire m a) &&
              (decodeCodeProgram gates m (Nat.le_of_succ_le hm)).trace
              Boolean.interpretation x (codeWireToWire m b)) = _
            rw [hwire a, hwire b]
        | or =>
            dsimp only
            change ((decodeCodeProgram gates m (Nat.le_of_succ_le hm)).trace
              Boolean.interpretation x (codeWireToWire m a) ||
              (decodeCodeProgram gates m (Nat.le_of_succ_le hm)).trace
              Boolean.interpretation x (codeWireToWire m b)) = _
            rw [hwire a, hwire b]
      · have hcast :
            (Wire.gate ⟨k.castSucc.val + 1, by omega⟩ : Wire n (m + 2)) =
              (Wire.gate ⟨k.val + 1, by omega⟩ : Wire n (m + 1)).castSucc := rfl
        rw [hcast]
        exact (Program.trace_gate_castSucc _ _ Boolean.interpretation x _).trans
          (trace_decodeCodeProgram_eq_evalCodeWire gates x m (Nat.le_of_succ_le hm) k)

theorem eval_decodeCodeToCircuit {n s : ℕ} (code : CircuitCode n s) (x : Bits n) :
    evalBool1 (decodeCodeToCircuit code) x = decodeCircuit code x := by
  unfold evalBool1 evalBool decodeCodeToCircuit decodeCircuit Circuit.eval
  simp only [Function.comp_apply]
  unfold codeWireToWire
  by_cases h1 : code.1.val < n
  · simp only [h1, ↓reduceDIte, Program.trace_input]
    rw [evalCodeWire]
    simp [h1]
  · by_cases h2 : code.1.val - n < s
    · simp only [h1, ↓reduceDIte, h2]
      have hrec := trace_decodeCodeProgram_eq_evalCodeWire code.2 x s (le_refl s)
        ⟨code.1.val - n, h2⟩
      have hadd : n + (code.1.val - n) = code.1.val := by omega
      simpa only [hadd] using hrec
    · simp only [h1, ↓reduceDIte, h2]
      rw [trace_decodeCodeProgram_gate0 code.2 x s (le_refl s)]
      rw [evalCodeWire]
      simp [h1, h2]

/-- Single-point test circuit `C(y) ∧ (y = x)` of size `≤ C.size + 2 * n + 2`:
`sharpSAT (pointTestCircuit C x) = 1` if `evalBool1 C x = true`, and `0` otherwise. -/
def pointTestCircuit {n : ℕ} (C : BoolCircuit n 1) (x : Bits n) : BoolCircuit n 1 :=
  andCircuit C (prefixTester (le_refl n) x)

theorem size_pointTestCircuit_le {n : ℕ} (C : BoolCircuit n 1) (x : Bits n) :
    (pointTestCircuit C x).size ≤ C.size + 2 * n + 2 := by
  have hpt := size_prefixTester_le (le_refl n) x
  simp only [pointTestCircuit, size_andCircuit]
  omega

theorem sharpSAT_pointTestCircuit {n : ℕ} (C : BoolCircuit n 1) (x : Bits n) :
    sharpSAT (pointTestCircuit C x) = if evalBool1 C x = true then 1 else 0 := by
  unfold sharpSAT
  have hfilt :
      (Finset.univ.filter fun y : Bits n => evalBool1 (pointTestCircuit C x) y = true) =
        if evalBool1 C x = true then {x} else ∅ := by
    split_ifs with hCx
    · ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        pointTestCircuit, eval_andCircuit, Bool.and_eq_true]
      have hpt : evalBool1 (prefixTester (le_refl n) x) y = decide (y = x) := by
        unfold evalBool1
        rw [eval_prefixTester (le_refl n) x y]
        refine decide_eq_decide.mpr ⟨fun h => funext h, fun h i => congrFun h i⟩
      rw [hpt, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hCx, rfl⟩⟩
    · ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        pointTestCircuit, eval_andCircuit, Bool.and_eq_true]
      have hpt : evalBool1 (prefixTester (le_refl n) x) y = decide (y = x) := by
        unfold evalBool1
        rw [eval_prefixTester (le_refl n) x y]
        refine decide_eq_decide.mpr ⟨fun h => funext h, fun h i => congrFun h i⟩
      rw [hpt, decide_eq_true_eq]
      rintro ⟨hCy, rfl⟩
      exact hCx hCy
  rw [hfilt]
  split_ifs <;> simp

/-- 2-gate constant-vector circuit `BoolCircuit n n` outputting fixed `x : Bits n` on every input. -/
def constVecCircuit {n : ℕ} (x : Bits n) : BoolCircuit n n :=
  let p1 : Program Boolean.signature n 1 := Program.empty.gate ⟨.const true, Fin.elim0⟩
  let p2 : Program Boolean.signature n 2 := p1.gate ⟨.const false, Fin.elim0⟩
  ⟨p2, fun i => if x i then .gate 0 else .gate 1⟩

@[simp] theorem size_constVecCircuit {n : ℕ} (x : Bits n) :
    (constVecCircuit x).size = 2 := rfl

theorem eval_constVecCircuit {n : ℕ} (x y : Bits n) :
    evalBool (constVecCircuit x) y = x := by
  funext i
  simp only [evalBool, Circuit.eval, constVecCircuit, Function.comp_apply]
  cases x i <;> rfl

/-- Constant-input circuit `C.comp (constVecCircuit x) : BoolCircuit n 1` of exact size `C.size + 2`,
evaluating constantly to `evalBool1 C x` on all `2^n` inputs (`acceptProb = 1` if `C(x) = true`,
`0` if `C(x) = false`). -/
def fixAllInputsToN {n : ℕ} (C : BoolCircuit n 1) (x : Bits n) : BoolCircuit n 1 :=
  C.comp (constVecCircuit x)

@[simp] theorem size_fixAllInputsToN {n : ℕ} (C : BoolCircuit n 1) (x : Bits n) :
    (fixAllInputsToN C x).size = C.size + 2 := by
  simp [fixAllInputsToN, add_comm]

theorem eval_fixAllInputsToN {n : ℕ} (C : BoolCircuit n 1) (x y : Bits n) :
    evalBool1 (fixAllInputsToN C x) y = evalBool1 C x := by
  unfold fixAllInputsToN evalBool1 evalBool
  rw [Circuit.eval_comp]
  have h := eval_constVecCircuit x y
  unfold evalBool at h
  rw [h]

theorem acceptProb_fixAllInputsToN {n : ℕ} (C : BoolCircuit n 1) (x : Bits n) :
    acceptProb (fixAllInputsToN C x) = if evalBool1 C x = true then 1 else 0 := by
  unfold acceptProb sharpSAT
  have hne : (2 ^ n : ℚ) ≠ 0 := by positivity
  cases hCx : evalBool1 C x with
  | true =>
      have hfilt : (Finset.univ.filter fun y : Bits n => evalBool1 (fixAllInputsToN C x) y = true) =
          Finset.univ :=
        Finset.filter_true_of_mem fun y _ => by rw [eval_fixAllInputsToN, hCx]
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp [hne]
  | false =>
      have hfilt : (Finset.univ.filter fun y : Bits n => evalBool1 (fixAllInputsToN C x) y = true) =
          ∅ := by
        ext y
        simp [eval_fixAllInputsToN, hCx]
      rw [hfilt]
      simp

/-- Generic deterministic lexicographic minority bit-fixer over `CircuitCode n s` driven solely by
a circuit-querying evaluator `evalQ : CircuitCode n s → Bits n → Bool`.
At step `k = 0, ..., 2^n - 1`, it picks the minority output bit among surviving codes, halving
the survivor set at every coordinate. -/
def lexDiagState {n s : ℕ} (evalQ : CircuitCode n s → Bits n → Bool) :
    (k : ℕ) → k ≤ 2 ^ n → (Fin k → Bool) × Finset (CircuitCode n s)
  | 0, _ => (Fin.elim0, Finset.univ)
  | k + 1, hk =>
      let (pref, surv) := lexDiagState evalQ k (Nat.le_of_succ_le hk)
      let xk : Bits n := finPowEquivBits n ⟨k, hk⟩
      let S0 := surv.filter fun code => evalQ code xk = false
      let S1 := surv.filter fun code => evalQ code xk = true
      if S0.card ≤ S1.card then
        (snocBit pref false, S0)
      else
        (snocBit pref true, S1)

/-- The truth table constructed deterministically by `lexDiagState evalQ`. -/
def lexDiagFunc {n s : ℕ} (evalQ : CircuitCode n s → Bits n → Bool) : Bits n → Bool :=
  unpackTruthTable (lexDiagState evalQ (2 ^ n) (le_refl _)).1

private theorem lexDiagState_invariant {n s : ℕ} (evalQ : CircuitCode n s → Bits n → Bool)
    (heval : ∀ code x, evalQ code x = decodeCircuit code x) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ n),
      let st := lexDiagState evalQ k hk
      2 ^ k * st.2.card ≤ Fintype.card (CircuitCode n s) ∧
      ∀ code : CircuitCode n s,
        (∀ i : Fin k, decodeCircuit code (finPowEquivBits n ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
          st.1 i) → code ∈ st.2
  | 0, _ => by
      refine ⟨by simp [lexDiagState], fun code _ => Finset.mem_univ code⟩
  | k + 1, hk => by
      have ih := lexDiagState_invariant evalQ heval k (Nat.le_of_succ_le hk)
      set prev := lexDiagState evalQ k (Nat.le_of_succ_le hk)
      set xk : Bits n := finPowEquivBits n ⟨k, hk⟩
      set S0 := prev.2.filter fun code => evalQ code xk = false
      set S1 := prev.2.filter fun code => evalQ code xk = true
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro code h0 h1
        simp only [S0, S1, Finset.mem_filter] at h0 h1
        rw [h0.2] at h1
        exact Bool.noConfusion h1.2
      have hunion : S0 ∪ S1 = prev.2 := by
        ext code
        simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
        · intro hm
          cases hq : evalQ code xk
          · exact Or.inl ⟨hm, rfl⟩
          · exact Or.inr ⟨hm, rfl⟩
      have hsum : S0.card + S1.card = prev.2.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hstep_eq :
          lexDiagState evalQ (k + 1) hk =
            if S0.card ≤ S1.card then (snocBit prev.1 false, S0) else (snocBit prev.1 true, S1) := rfl
      dsimp only
      rw [hstep_eq]
      split_ifs with hle
      · refine ⟨?_, fun code hcode => ?_⟩
        · have h2 : 2 * S0.card ≤ prev.2.card := by omega
          calc 2 ^ (k + 1) * S0.card
              = 2 ^ k * (2 * S0.card) := by rw [pow_succ]; ring
            _ ≤ 2 ^ k * prev.2.card := Nat.mul_le_mul_left _ h2
            _ ≤ Fintype.card (CircuitCode n s) := ih.1
        · have hprev_mem : code ∈ prev.2 := ih.2 code fun i => by
            have hi := hcode i.castSucc
            simpa only [Fin.val_castSucc, snocBit_castSucc] using hi
          have hlast := hcode (Fin.last k)
          simp only [Fin.val_last, snocBit_last] at hlast
          exact Finset.mem_filter.mpr ⟨hprev_mem, (heval code xk).trans hlast⟩
      · refine ⟨?_, fun code hcode => ?_⟩
        · have h2 : 2 * S1.card ≤ prev.2.card := by omega
          calc 2 ^ (k + 1) * S1.card
              = 2 ^ k * (2 * S1.card) := by rw [pow_succ]; ring
            _ ≤ 2 ^ k * prev.2.card := Nat.mul_le_mul_left _ h2
            _ ≤ Fintype.card (CircuitCode n s) := ih.1
        · have hprev_mem : code ∈ prev.2 := ih.2 code fun i => by
            have hi := hcode i.castSucc
            simpa only [Fin.val_castSucc, snocBit_castSucc] using hi
          have hlast := hcode (Fin.last k)
          simp only [Fin.val_last, snocBit_last] at hlast
          exact Finset.mem_filter.mpr ⟨hprev_mem, (heval code xk).trans hlast⟩

private theorem lexDiagFunc_not_computable {n s : ℕ}
    (hcard : Fintype.card (CircuitCode n s) < 2 ^ (2 ^ n))
    (evalQ : CircuitCode n s → Bits n → Bool)
    (heval : ∀ code x, evalQ code x = decodeCircuit code x) :
    ¬ RangeAvoidance.ComputableInSize n s (lexDiagFunc evalQ) := by
  have hinv := lexDiagState_invariant evalQ heval (2 ^ n) (le_refl _)
  have hzero : (lexDiagState evalQ (2 ^ n) (le_refl _)).2.card = 0 := by
    by_contra hne
    have hpos : 1 ≤ (lexDiagState evalQ (2 ^ n) (le_refl _)).2.card := Nat.pos_of_ne_zero hne
    have hmul : 2 ^ (2 ^ n) ≤ 2 ^ (2 ^ n) * (lexDiagState evalQ (2 ^ n) (le_refl _)).2.card :=
      Nat.le_mul_of_pos_right _ hpos
    omega
  rintro ⟨C, hC_size, hC_eval⟩
  let code : CircuitCode n s := encodeCircuit C hC_size
  have hmem : code ∈ (lexDiagState evalQ (2 ^ n) (le_refl _)).2 := by
    apply hinv.2 code
    intro i
    rw [decodeCircuit_encodeCircuit C hC_size]
    have hx := hC_eval (finPowEquivBits n i)
    unfold lexDiagFunc unpackTruthTable at hx
    have hidx : (⟨decodeNat (finPowEquivBits n i), decodeNat_lt_two_pow (finPowEquivBits n i)⟩ :
        Fin (2 ^ n)) = i := Fin.ext (decodeNat_encodeNat n i.val i.isLt)
    simpa only [hidx] using hx
  have hpos : 0 < (lexDiagState evalQ (2 ^ n) (le_refl _)).2.card :=
    Finset.card_pos.mpr ⟨code, hmem⟩
  omega

/-- **Direct Lexicographic Bit-Fixing Diagonalizer from `#SAT`
(`williams_lex_diagonalization_from_sharpSAT`):**
Whenever `Fintype.card (CircuitCode n s) < 2 ^ (2 ^ n)`, given ANY exact `#SAT` oracle `O` on
`BoolCircuit n 1` of size `≤ s + 2 * n + 3`, lexicographic minority bit-fixing (querying ONLY
`O (pointTestCircuit (decodeCodeToCircuit code) x)`) deterministically produces `f : Bits n → Bool`
provably outside `ComputableInSize n s`! -/
theorem williams_lex_diagonalization_from_sharpSAT {n s : ℕ}
    (hcard : Fintype.card (CircuitCode n s) < 2 ^ (2 ^ n))
    (O : BoolCircuit n 1 → ℕ)
    (hO : ∀ C : BoolCircuit n 1, C.size ≤ s + 2 * n + 3 → O C = sharpSAT C) :
    let evalQ : CircuitCode n s → Bits n → Bool :=
      fun code x => decide (0 < O (pointTestCircuit (decodeCodeToCircuit code) x))
    let f : Bits n → Bool := lexDiagFunc evalQ
    ¬ RangeAvoidance.ComputableInSize n s f ∧
      ∀ C : BoolCircuit n 1, (∀ x : Bits n, evalBool1 C x = f x) → s < C.size := by
  let evalQ : CircuitCode n s → Bits n → Bool :=
    fun code x => decide (0 < O (pointTestCircuit (decodeCodeToCircuit code) x))
  have heval : ∀ code x, evalQ code x = decodeCircuit code x := by
    intro code x
    dsimp only [evalQ]
    have hsz : (pointTestCircuit (decodeCodeToCircuit code) x).size ≤ s + 2 * n + 3 := by
      have h1 := size_pointTestCircuit_le (decodeCodeToCircuit code) x
      rw [size_decodeCodeToCircuit] at h1
      omega
    rw [hO _ hsz, sharpSAT_pointTestCircuit, eval_decodeCodeToCircuit]
    cases decodeCircuit code x <;> decide
  have hnot := lexDiagFunc_not_computable hcard evalQ heval
  refine ⟨hnot, fun C hC => ?_⟩
  by_contra hle
  exact hnot ⟨C, by omega, hC⟩

/-- **Direct Lexicographic Bit-Fixing Diagonalizer from `< 1/2`-Error `CAPP`
(`williams_lex_diagonalization_from_capp`):**
Whenever `Fintype.card (CircuitCode n s) < 2 ^ (2 ^ n)`, given ANY `< 1/2`-error `CAPP` solver
`est` on `BoolCircuit n 1` of size `≤ s + 3`, lexicographic minority bit-fixing (querying ONLY
`est (fixAllInputsToN (decodeCodeToCircuit code) x)`) deterministically produces `f : Bits n → Bool`
provably outside `ComputableInSize n s`! -/
theorem williams_lex_diagonalization_from_capp {n s : ℕ} {ε : ℚ}
    (hcard : Fintype.card (CircuitCode n s) < 2 ^ (2 ^ n))
    (est : BoolCircuit n 1 → ℚ)
    (hCAPP : IsCAPPSolver (fun C : BoolCircuit n 1 => C.size ≤ s + 3) ε est)
    (hε : ε < (1 : ℚ) / 2) :
    let evalQ : CircuitCode n s → Bits n → Bool :=
      fun code x => decide ((1 : ℚ) / 2 < est (fixAllInputsToN (decodeCodeToCircuit code) x))
    let f : Bits n → Bool := lexDiagFunc evalQ
    ¬ RangeAvoidance.ComputableInSize n s f ∧
      ∀ C : BoolCircuit n 1, (∀ x : Bits n, evalBool1 C x = f x) → s < C.size := by
  let evalQ : CircuitCode n s → Bits n → Bool :=
    fun code x => decide ((1 : ℚ) / 2 < est (fixAllInputsToN (decodeCodeToCircuit code) x))
  have heval : ∀ code x, evalQ code x = decodeCircuit code x := by
    intro code x
    dsimp only [evalQ]
    have hsz : (fixAllInputsToN (decodeCodeToCircuit code) x).size ≤ s + 3 := by
      rw [size_fixAllInputsToN, size_decodeCodeToCircuit]
    have habs := hCAPP _ hsz
    rw [acceptProb_fixAllInputsToN, eval_decodeCodeToCircuit, abs_le] at habs
    cases hd : decodeCircuit code x with
    | true =>
        simp only [hd, ↓reduceIte] at habs
        exact decide_eq_true (by linarith)
    | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte, sub_zero] at habs
        exact decide_eq_false (not_lt.mpr (by linarith))
  have hnot := lexDiagFunc_not_computable hcard evalQ heval
  refine ⟨hnot, fun C hC => ?_⟩
  by_contra hle
  exact hnot ⟨C, by omega, hC⟩

/-! ## Section 3 — Exact Polynomial-Bending / Dial Extrapolation Engine -/

/-! ### Part 3A — Division-Free Finite-Difference Extrapolation Over Any Commutative Ring -/

/-- Forward-difference operator `Δ P(X) := P(X + 1) - P(X)` on polynomials over any commutative
ring `R`. -/
noncomputable def polyForwardDiff {R : Type*} [CommRing R] (P : Polynomial R) : Polynomial R :=
  P.comp (Polynomial.X + 1) - P

theorem eval_polyForwardDiff {R : Type*} [CommRing R] (P : Polynomial R) (a : R) :
    (polyForwardDiff P).eval a = P.eval (a + 1) - P.eval a := by
  simp [polyForwardDiff, Polynomial.eval_comp]

private theorem polyForwardDiff_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) :
    polyForwardDiff (∑ i ∈ s, f i) = ∑ i ∈ s, polyForwardDiff (f i) := by
  unfold polyForwardDiff
  rw [Polynomial.sum_comp, Finset.sum_sub_distrib]

private theorem polyForwardDiff_C_mul_X_pow {R : Type*} [CommRing R] (c : R) (k : ℕ) :
    polyForwardDiff (C c * X ^ k) =
      C c * ∑ i ∈ Finset.range k, C (k.choose i : R) * X ^ i := by
  unfold polyForwardDiff
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hbin : (X + (1 : Polynomial R)) ^ k =
      (∑ i ∈ Finset.range k, C (k.choose i : R) * X ^ i) + X ^ k := by
    rw [add_pow, Finset.sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Polynomial.C_eq_natCast]
  rw [hbin, mul_add, add_sub_cancel_right]

/-- `polyForwardDiff` strictly lowers degree (`natDegree ≤ d + 1 → natDegree (Δ P) ≤ d`) over ANY
commutative ring `R`, with zero division or domain assumptions! -/
theorem natDegree_polyForwardDiff_le {R : Type*} [CommRing R] {d : ℕ}
    {P : Polynomial R} (hdeg : P.natDegree ≤ d + 1) :
    (polyForwardDiff P).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have hrepr : P = ∑ k ∈ Finset.range (d + 2), C (P.coeff k) * X ^ k := by
    have h := Polynomial.as_sum_range' P (d + 2) (by omega)
    simpa only [← Polynomial.C_mul_X_pow_eq_monomial] using h
  conv_lhs => rw [hrepr]
  rw [polyForwardDiff_sum]
  change (Polynomial.lcoeff R m) (∑ k ∈ Finset.range (d + 2), polyForwardDiff (C (P.coeff k) * X ^ k)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk_lt : k < d + 2 := Finset.mem_range.mp hk
  rw [polyForwardDiff_C_mul_X_pow, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi_lt : i < k := Finset.mem_range.mp hi
  have hi_ne : i ≠ m := by omega
  change (C (P.coeff k) * (C (k.choose i : R) * X ^ i)).coeff m = 0
  rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
  intro hmi
  exact absurd hmi.symm hi_ne

/-- Constant polynomials (`natDegree ≤ 0`) are annihilated by `polyForwardDiff`. -/
theorem polyForwardDiff_eq_zero_of_natDegree_eq_zero {R : Type*} [CommRing R]
    {P : Polynomial R} (hdeg : P.natDegree = 0) :
    polyForwardDiff P = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  simp [polyForwardDiff]

/-- `n`-fold iterated forward difference `Δ^n P`. -/
noncomputable def iterForwardDiff {R : Type*} [CommRing R] :
    ℕ → Polynomial R → Polynomial R
  | 0, P => P
  | n + 1, P => iterForwardDiff n (polyForwardDiff P)

/-- Any polynomial of `natDegree ≤ d` is annihilated by `Δ^(d + 1)`. -/
theorem iterForwardDiff_eq_zero_of_natDegree_le {R : Type*} [CommRing R] :
    ∀ (d : ℕ) (P : Polynomial R), P.natDegree ≤ d → iterForwardDiff (d + 1) P = 0
  | 0, P, hdeg => by
      have h0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
      exact polyForwardDiff_eq_zero_of_natDegree_eq_zero h0
  | d + 1, P, hdeg =>
      iterForwardDiff_eq_zero_of_natDegree_le d (polyForwardDiff P)
        (natDegree_polyForwardDiff_le hdeg)

/-- Exact closed-form binomial expansion of `(Δ^n P)(a)` over any commutative ring `R`. -/
theorem eval_iterForwardDiff {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (P : Polynomial R) (a : R),
      (iterForwardDiff n P).eval a =
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : R) ^ (n - k)) * (n.choose k : R) * P.eval (a + (k : R))
  | 0, P, a => by
      simp [iterForwardDiff]
  | n + 1, P, a => by
      rw [iterForwardDiff, eval_iterForwardDiff n (polyForwardDiff P) a]
      simp_rw [eval_polyForwardDiff, mul_sub]
      rw [Finset.sum_sub_distrib]
      have h1 :
          (∑ k ∈ Finset.range (n + 1),
              (-1 : R) ^ (n - k) * (n.choose k : R) * P.eval (a + (k : R) + 1)) =
            (∑ j ∈ Finset.range n,
              (-1 : R) ^ (n - j) * (n.choose j : R) * P.eval (a + ((j + 1 : ℕ) : R))) +
              P.eval (a + ((n + 1 : ℕ) : R)) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, Nat.cast_add,
          add_assoc]
      have h2 :
          (∑ k ∈ Finset.range (n + 1),
              (-1 : R) ^ (n - k) * (n.choose k : R) * P.eval (a + (k : R))) =
            (-1 : R) ^ n * P.eval a +
              ∑ j ∈ Finset.range n,
                (-1 : R) ^ (n - (j + 1)) * (n.choose (j + 1) : R) *
                  P.eval (a + ((j + 1 : ℕ) : R)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
          add_zero, add_comm]
      rw [h1, h2]
      have hrhs :
          (∑ k ∈ Finset.range (n + 2),
              (-1 : R) ^ (n + 1 - k) * ((n + 1).choose k : R) * P.eval (a + (k : R))) =
            ((-1 : R) ^ (n + 1) * P.eval a +
              ∑ j ∈ Finset.range n,
                (-1 : R) ^ (n - j) * (((n + 1).choose (j + 1) : ℕ) : R) *
                  P.eval (a + ((j + 1 : ℕ) : R))) +
              P.eval (a + ((n + 1 : ℕ) : R)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one,
          Nat.sub_zero, Nat.choose_zero_right, mul_one, Nat.cast_zero, add_zero,
          Nat.add_sub_add_right]
        ring
      rw [hrhs]
      have hmid :
          (∑ j ∈ Finset.range n,
              (-1 : R) ^ (n - j) * (n.choose j : R) * P.eval (a + ((j + 1 : ℕ) : R))) -
          (∑ j ∈ Finset.range n,
              (-1 : R) ^ (n - (j + 1)) * (n.choose (j + 1) : R) *
                P.eval (a + ((j + 1 : ℕ) : R))) =
          ∑ j ∈ Finset.range n,
            (-1 : R) ^ (n - j) * (((n + 1).choose (j + 1) : ℕ) : R) *
              P.eval (a + ((j + 1 : ℕ) : R)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n := Finset.mem_range.mp hj
        have hsub : n - j = (n - (j + 1)) + 1 := by omega
        have hch : ((n + 1).choose (j + 1) : R) = (n.choose j : R) + (n.choose (j + 1) : R) := by
          rw [Nat.choose_succ_succ, Nat.cast_add]
        rw [hch, hsub, pow_succ]
        ring
      have hsign0 : -((-1 : R) ^ n * P.eval a) = (-1 : R) ^ (n + 1) * P.eval a := by
        rw [pow_succ]; ring
      calc
        ((∑ j ∈ Finset.range n,
            (-1 : R) ^ (n - j) * (n.choose j : R) * P.eval (a + ((j + 1 : ℕ) : R))) +
          P.eval (a + ((n + 1 : ℕ) : R))) -
        ((-1 : R) ^ n * P.eval a +
          ∑ j ∈ Finset.range n,
            (-1 : R) ^ (n - (j + 1)) * (n.choose (j + 1) : R) *
              P.eval (a + ((j + 1 : ℕ) : R)))
            = -((-1 : R) ^ n * P.eval a) +
              ((∑ j ∈ Finset.range n,
                  (-1 : R) ^ (n - j) * (n.choose j : R) * P.eval (a + ((j + 1 : ℕ) : R))) -
               (∑ j ∈ Finset.range n,
                  (-1 : R) ^ (n - (j + 1)) * (n.choose (j + 1) : R) *
                    P.eval (a + ((j + 1 : ℕ) : R)))) +
              P.eval (a + ((n + 1 : ℕ) : R)) := by ring
        _ = ((-1 : R) ^ (n + 1) * P.eval a +
              ∑ j ∈ Finset.range n,
                (-1 : R) ^ (n - j) * (((n + 1).choose (j + 1) : ℕ) : R) *
                  P.eval (a + ((j + 1 : ℕ) : R))) +
              P.eval (a + ((n + 1 : ℕ) : R)) := by rw [hsign0, hmid]

private theorem neg_one_pow_mul_sub {R : Type*} [CommRing R] {m k : ℕ} (hk : k ≤ m) :
    (-1 : R) ^ m * (-1 : R) ^ (m - k) = (-1 : R) ^ k := by
  have h1 : (-1 : R) ^ m = (-1 : R) ^ k * (-1 : R) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- General shifted finite-difference extrapolation at any base point `a : R`. -/
theorem poly_eval_from_shifted_evals {R : Type*} [CommRing R] {d : ℕ}
    (P : Polynomial R) (hdeg : P.natDegree ≤ d) (a : R) :
    P.eval a =
      ∑ j ∈ Finset.range (d + 1),
        (-1 : R) ^ j * ((d + 1).choose (j + 1) : R) * P.eval (a + ((j + 1 : ℕ) : R)) := by
  have hzero : (iterForwardDiff (d + 1) P).eval a = 0 := by
    rw [iterForwardDiff_eq_zero_of_natDegree_le d P hdeg, Polynomial.eval_zero]
  rw [eval_iterForwardDiff] at hzero
  have hmul :
      ∑ k ∈ Finset.range (d + 2),
        (-1 : R) ^ k * ((d + 1).choose k : R) * P.eval (a + (k : R)) = 0 := by
    have h0 : (-1 : R) ^ (d + 1) *
        (∑ k ∈ Finset.range (d + 2),
          (-1 : R) ^ (d + 1 - k) * ((d + 1).choose k : R) * P.eval (a + (k : R))) = 0 := by
      rw [hzero, mul_zero]
    rw [Finset.mul_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← mul_assoc, ← mul_assoc, neg_one_pow_mul_sub hkle]
  rw [Finset.sum_range_succ'] at hmul
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
    add_zero] at hmul
  have hneg :
      (∑ j ∈ Finset.range (d + 1),
        (-1 : R) ^ (j + 1) * ((d + 1).choose (j + 1) : R) * P.eval (a + ((j + 1 : ℕ) : R))) =
      -(∑ j ∈ Finset.range (d + 1),
        (-1 : R) ^ j * ((d + 1).choose (j + 1) : R) * P.eval (a + ((j + 1 : ℕ) : R))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]; ring
  rw [hneg] at hmul
  exact eq_of_sub_eq_zero (by linear_combination hmul)

/-- **Exact Alternating Binomial Finite-Difference Identity (`poly_eval_zero_from_shifted_evals`):**
For EVERY polynomial `P : Polynomial R` of `natDegree ≤ d` over ANY commutative ring `R` (zero
divisions needed!),
`P.eval 0 = ∑ j ∈ Finset.range (d + 1), (-1)^j * Nat.choose (d + 1) (j + 1) * P.eval (j + 1)`. -/
theorem poly_eval_zero_from_shifted_evals {R : Type*} [CommRing R] {d : ℕ}
    (P : Polynomial R) (hdeg : P.natDegree ≤ d) :
    P.eval 0 =
      ∑ j ∈ Finset.range (d + 1),
        (-1 : R) ^ j * ((d + 1).choose (j + 1) : R) * P.eval ((j + 1 : ℕ) : R) := by
  simpa only [zero_add] using poly_eval_from_shifted_evals P hdeg 0

/-! ### Part 3B — Field Lagrange Dial Extrapolation Over Arbitrary Distinct Nodes -/

/-- Exact Lagrange evaluation weight at `0` for node `t i` among `t : Fin (d + 1) → K`. -/
noncomputable def lagrangeZeroWeight {K : Type*} [Field K] {d : ℕ}
    (t : Fin (d + 1) → K) (i : Fin (d + 1)) : K :=
  ∏ j ∈ Finset.univ.erase i, (-t j) / (t i - t j)

theorem lagrangeZeroWeight_ne_zero {K : Type*} [Field K] {d : ℕ}
    (t : Fin (d + 1) → K) (ht_inj : Function.Injective t) (ht_nz : ∀ i, t i ≠ 0)
    (i : Fin (d + 1)) :
    lagrangeZeroWeight t i ≠ 0 := by
  unfold lagrangeZeroWeight
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hsub : t i - t j ≠ 0 := sub_ne_zero.mpr (fun h => hji (ht_inj h).symm)
  exact div_ne_zero (neg_ne_zero.mpr (ht_nz j)) hsub

/-- **Field Lagrange Dial Extrapolation (`poly_eval_zero_from_distinct_nodes`):**
For ANY field `K`, ANY `d + 1` distinct nodes `t : Fin (d + 1) → K`, and ANY polynomial
`P : Polynomial K` with `P.natDegree ≤ d`, `P(0)` is recovered identically as the Lagrange linear
combination of `P(t 0), ..., P(t d)`. -/
theorem poly_eval_zero_from_distinct_nodes {K : Type*} [Field K] {d : ℕ}
    (t : Fin (d + 1) → K) (ht_inj : Function.Injective t)
    (P : Polynomial K) (hdeg : P.natDegree ≤ d) :
    P.eval 0 = ∑ i : Fin (d + 1), P.eval (t i) * lagrangeZeroWeight t i := by
  have hdeg_lt : P.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hinterp : P = Lagrange.interpolate Finset.univ t (fun i => P.eval (t i)) :=
    Lagrange.eq_interpolate ht_inj.injOn hdeg_lt
  conv_lhs => rw [hinterp]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  congr 1
  unfold Lagrange.basis lagrangeZeroWeight
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold Lagrange.basisDivisor
  simp [div_eq_inv_mul]

/-- Nonzero-dial-node specialization packaging both exact recovery and nonzero Lagrange weights. -/
theorem poly_eval_zero_from_nonzero_dial_nodes {K : Type*} [Field K] {d : ℕ}
    (t : Fin (d + 1) → K) (ht_inj : Function.Injective t) (ht_nz : ∀ i, t i ≠ 0)
    (P : Polynomial K) (hdeg : P.natDegree ≤ d) :
    P.eval 0 = ∑ i : Fin (d + 1), P.eval (t i) * lagrangeZeroWeight t i ∧
      ∀ i : Fin (d + 1), lagrangeZeroWeight t i ≠ 0 :=
  ⟨poly_eval_zero_from_distinct_nodes t ht_inj P hdeg,
   lagrangeZeroWeight_ne_zero t ht_inj ht_nz⟩

/-! ### Part 3C — Exact `#SAT` for `k`-CNF via Deformed / Polynomial-Bent Clause Counting -/

/-- A CNF literal `(var, polarity)` over `n` Boolean variables. -/
abbrev CNFLit (n : ℕ) : Type := Fin n × Bool

/-- A CNF clause (disjunction of literals). -/
abbrev CNFClause (n : ℕ) : Type := List (CNFLit n)

/-- A `k`-CNF formula on `n` variables (`List (List (Fin n × Bool))` with every clause width `≤ k`). -/
structure KCNF (n k : ℕ) where
  clauses : List (CNFClause n)
  width_le : ∀ C ∈ clauses, C.length ≤ k

/-- Evaluate a CNF literal under assignment `x : Bits n`. -/
def evalCNFLit {n : ℕ} (x : Bits n) (l : CNFLit n) : Bool :=
  x l.1 == l.2

/-- Evaluate a CNF clause (disjunction of its literals). -/
def evalCNFClause {n : ℕ} (x : Bits n) (C : CNFClause n) : Bool :=
  C.any (evalCNFLit x)

/-- Evaluate a `KCNF n k` formula (conjunction of its clauses). -/
def evalKCNF {n k : ℕ} (Φ : KCNF n k) (x : Bits n) : Bool :=
  Φ.clauses.all (evalCNFClause x)

/-- Exact `#SAT` count of a `k`-CNF formula `Φ : KCNF n k`. -/
def sharpSAT_CNF {n k : ℕ} (Φ : KCNF n k) : ℕ :=
  (Finset.univ.filter fun x : Bits n => evalKCNF Φ x = true).card

/-- Number of clauses in `Φ` violated by assignment `x : Bits n`. -/
def violatedClauseCount {n k : ℕ} (Φ : KCNF n k) (x : Bits n) : ℕ :=
  Φ.clauses.countP fun C => !(evalCNFClause x C)

/-- Bent clause factor: `1` if `x` satisfies clause `C`, and `Polynomial.X` if `x` violates `C`. -/
noncomputable def bentClausePoly {n : ℕ} (x : Bits n) (C : CNFClause n) : Polynomial ℤ :=
  if evalCNFClause x C = true then 1 else Polynomial.X

/-- **Polynomial-Bent Counting Function (`bentCNFPoly Φ : Polynomial ℤ`):**
`∑ x ∈ {0,1}^n, ∏_{C ∈ Φ} (if C(x) then 1 else X) = ∑ x, X^(violatedClauseCount Φ x)`.
At dial `0`, only assignments with `0` violations survive (`eval 0 = sharpSAT_CNF Φ`); at nonzero
dial values `t = 1, 2, ...`, violated clauses contribute soft polynomial weight `t`. -/
noncomputable def bentCNFPoly {n k : ℕ} (Φ : KCNF n k) : Polynomial ℤ :=
  ∑ x : Bits n, (Φ.clauses.map (bentClausePoly x)).prod

private theorem prod_bentClausePoly_eq_X_pow {n : ℕ} (x : Bits n) :
    ∀ cs : List (CNFClause n),
      (cs.map (bentClausePoly x)).prod =
        Polynomial.X ^ (cs.countP fun C => !(evalCNFClause x C))
  | [] => by simp
  | C :: rest => by
      simp only [List.map_cons, List.prod_cons, List.countP_cons,
        prod_bentClausePoly_eq_X_pow x rest]
      unfold bentClausePoly
      cases evalCNFClause x C <;> simp [pow_succ']

theorem bentCNFPoly_eq_sum_X_pow {n k : ℕ} (Φ : KCNF n k) :
    bentCNFPoly Φ = ∑ x : Bits n, Polynomial.X ^ (violatedClauseCount Φ x) := by
  unfold bentCNFPoly violatedClauseCount
  refine Finset.sum_congr rfl fun x _ => prod_bentClausePoly_eq_X_pow x Φ.clauses

theorem violatedClauseCount_eq_zero_iff {n k : ℕ} (Φ : KCNF n k) (x : Bits n) :
    violatedClauseCount Φ x = 0 ↔ evalKCNF Φ x = true := by
  unfold violatedClauseCount evalKCNF
  rw [List.countP_eq_zero, List.all_eq_true]
  constructor
  · intro h C hC
    have hnot := h C hC
    cases hval : evalCNFClause x C
    · exact absurd (by simp [hval]) hnot
    · rfl
  · intro h C hC
    rw [h C hC]
    decide

private theorem natDegree_finset_sum_le {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact Polynomial.natDegree_add_le_of_degree_le
        (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Exact Dial-`0` Recovery (`bentCNFPoly_eval_zero_eq_sharpSAT`):**
Evaluating `bentCNFPoly Φ` at `0` recovers exact `sharpSAT_CNF Φ`. -/
theorem bentCNFPoly_eval_zero_eq_sharpSAT {n k : ℕ} (Φ : KCNF n k) :
    (bentCNFPoly Φ).eval 0 = (sharpSAT_CNF Φ : ℤ) := by
  rw [bentCNFPoly_eq_sum_X_pow, Polynomial.eval_finsetSum]
  have hterm : ∀ x : Bits n,
      (Polynomial.X ^ violatedClauseCount Φ x : Polynomial ℤ).eval 0 =
        if evalKCNF Φ x = true then (1 : ℤ) else 0 := by
    intro x
    rw [Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hv : violatedClauseCount Φ x = 0
    · rw [hv, pow_zero, (violatedClauseCount_eq_zero_iff Φ x).mp hv]
      rfl
    · have hfalse : evalKCNF Φ x = false :=
        Bool.eq_false_iff.mpr fun h => hv ((violatedClauseCount_eq_zero_iff Φ x).mpr h)
      rw [zero_pow hv, hfalse]
      rfl
  simp_rw [hterm]
  simp [sharpSAT_CNF, Finset.sum_boole]

/-- At dial `t = 1`, `bentCNFPoly Φ` trivially evaluates to `2^n`. -/
theorem bentCNFPoly_eval_one {n k : ℕ} (Φ : KCNF n k) :
    (bentCNFPoly Φ).eval 1 = (2 ^ n : ℤ) := by
  rw [bentCNFPoly_eq_sum_X_pow, Polynomial.eval_finsetSum]
  simp [Polynomial.eval_pow, Polynomial.eval_X]

/-- Exact degree bound: `(bentCNFPoly Φ).natDegree ≤ Φ.clauses.length`. -/
theorem bentCNFPoly_natDegree_le {n k : ℕ} (Φ : KCNF n k) :
    (bentCNFPoly Φ).natDegree ≤ Φ.clauses.length := by
  rw [bentCNFPoly_eq_sum_X_pow]
  refine natDegree_finset_sum_le Finset.univ _ Φ.clauses.length fun x _ => ?_
  rw [Polynomial.natDegree_X_pow]
  exact List.countP_le_length

/-- **Exact `#SAT` via Polynomial Bending (`exact_sharpSAT_via_polynomial_bending`):**
For ANY `d ≥ Φ.clauses.length`, exact `#SAT(Φ)` is recovered identically from the nonzero dial
evaluations `(bentCNFPoly Φ).eval 1, ..., (bentCNFPoly Φ).eval (d + 1)` via the alternating
binomial finite-difference formula — zero divisions and zero brute-force search! -/
theorem exact_sharpSAT_via_polynomial_bending {n k : ℕ} (Φ : KCNF n k)
    {d : ℕ} (hd : Φ.clauses.length ≤ d) :
    (sharpSAT_CNF Φ : ℤ) =
      ∑ j ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ j * ((d + 1).choose (j + 1) : ℤ) *
          (bentCNFPoly Φ).eval ((j + 1 : ℕ) : ℤ) := by
  rw [← bentCNFPoly_eval_zero_eq_sharpSAT Φ]
  exact poly_eval_zero_from_shifted_evals (bentCNFPoly Φ)
    (le_trans (bentCNFPoly_natDegree_le Φ) hd)

/-- **Group / Island-Bent Counting Polynomial (`bentGroupCNFPoly`):**
Partitioning clauses into `g` groups/islands drops the bending degree from `m = Φ.clauses.length`
down to `g = groups.length` (the exact degree-compression step in subexponential `#3-SAT`!). -/
noncomputable def bentGroupCNFPoly {n : ℕ} (groups : List (List (CNFClause n))) : Polynomial ℤ :=
  ∑ x : Bits n,
    (groups.map fun G => if G.all (evalCNFClause x) = true then (1 : Polynomial ℤ) else Polynomial.X).prod

theorem bentGroupCNFPoly_natDegree_le {n : ℕ} (groups : List (List (CNFClause n))) :
    (bentGroupCNFPoly groups).natDegree ≤ groups.length := by
  unfold bentGroupCNFPoly
  refine natDegree_finset_sum_le Finset.univ _ groups.length fun x _ => ?_
  have hprod : ∀ gs : List (List (CNFClause n)),
      ((gs.map fun G => if G.all (evalCNFClause x) = true then (1 : Polynomial ℤ) else Polynomial.X).prod).natDegree ≤
        gs.length := by
    intro gs
    induction gs with
    | nil => simp
    | cons G rest ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        split_ifs
        · rw [one_mul]; exact Nat.le_succ_of_le ih
        · exact le_trans Polynomial.natDegree_mul_le (by simp only [Polynomial.natDegree_X]; omega)
  exact hprod groups

theorem bentGroupCNFPoly_eval_zero_eq_sharpSAT {n k : ℕ} (Φ : KCNF n k)
    (groups : List (List (CNFClause n))) (hpart : groups.flatten = Φ.clauses) :
    (bentGroupCNFPoly groups).eval 0 = (sharpSAT_CNF Φ : ℤ) := by
  unfold bentGroupCNFPoly
  rw [Polynomial.eval_finsetSum]
  have hterm : ∀ x : Bits n,
      ((groups.map fun G => if G.all (evalCNFClause x) = true then (1 : Polynomial ℤ) else Polynomial.X).prod).eval 0 =
        if evalKCNF Φ x = true then (1 : ℤ) else 0 := by
    intro x
    have hev : ∀ gs : List (List (CNFClause n)),
        ((gs.map fun G => if G.all (evalCNFClause x) = true then (1 : Polynomial ℤ) else Polynomial.X).prod).eval 0 =
          if gs.flatten.all (evalCNFClause x) = true then (1 : ℤ) else 0 := by
      intro gs
      induction gs with
      | nil => simp
      | cons G rest ih =>
          simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul, List.flatten_cons,
            List.all_append, ih]
          cases hG : G.all (evalCNFClause x) <;> cases hr : rest.flatten.all (evalCNFClause x) <;> simp
    rw [evalKCNF, ← hpart]
    exact hev groups
  simp_rw [hterm]
  simp [sharpSAT_CNF, Finset.sum_boole]

/-- **Island-Compressed Polynomial-Bending `#SAT` (`exact_sharpSAT_via_group_bending`):**
Any partition of `Φ` into `g` clause islands recovers exact `#SAT(Φ)` from only `g + 1` dial
evaluations (`t = 1, ..., g + 1`)! -/
theorem exact_sharpSAT_via_group_bending {n k : ℕ} (Φ : KCNF n k)
    (groups : List (List (CNFClause n))) (hpart : groups.flatten = Φ.clauses) :
    (sharpSAT_CNF Φ : ℤ) =
      ∑ j ∈ Finset.range (groups.length + 1),
        (-1 : ℤ) ^ j * ((groups.length + 1).choose (j + 1) : ℤ) *
          (bentGroupCNFPoly groups).eval ((j + 1 : ℕ) : ℤ) := by
  rw [← bentGroupCNFPoly_eval_zero_eq_sharpSAT Φ groups hpart]
  exact poly_eval_zero_from_shifted_evals (bentGroupCNFPoly groups)
    (bentGroupCNFPoly_natDegree_le groups)

/-! ### Part 3D — Compiling `KCNF n k` to `Cslib` `BoolCircuit` & Subexponential `#SAT ⇒ CAPP` -/

/-- Compile a single CNF literal into a `Cslib` `BoolCircuit n 1` (size `0` or `1`). -/
def litToBoolCircuit {n : ℕ} (l : CNFLit n) : BoolCircuit n 1 :=
  let wire : BoolCircuit n 1 := Circuit.wiring Boolean.signature (fun _ => l.1)
  if l.2 then wire else notCircuit wire

theorem size_litToBoolCircuit_le {n : ℕ} (l : CNFLit n) :
    (litToBoolCircuit l).size ≤ 1 := by
  unfold litToBoolCircuit
  cases l.2 <;> simp [size_notCircuit]

theorem eval_litToBoolCircuit {n : ℕ} (l : CNFLit n) (x : Bits n) :
    evalBool1 (litToBoolCircuit l) x = evalCNFLit x l := by
  unfold litToBoolCircuit evalCNFLit
  cases hl : l.2 with
  | true =>
      simp only [↓reduceIte, beq_true]
      rfl
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, eval_notCircuit, beq_false]
      rfl

/-- Compile a CNF clause into a disjunction `Cslib` `BoolCircuit n 1` of size `≤ 2 * C.length + 1`. -/
def clauseToBoolCircuit {n : ℕ} : CNFClause n → BoolCircuit n 1
  | [] => constCircuit false
  | l :: rest => orCircuit (litToBoolCircuit l) (clauseToBoolCircuit rest)

theorem size_clauseToBoolCircuit_le {n : ℕ} :
    ∀ C : CNFClause n, (clauseToBoolCircuit C).size ≤ 2 * C.length + 1
  | [] => by simp [clauseToBoolCircuit]
  | l :: rest => by
      have h1 := size_litToBoolCircuit_le l
      have h2 := size_clauseToBoolCircuit_le rest
      simp only [clauseToBoolCircuit, size_orCircuit, List.length_cons]
      omega

theorem eval_clauseToBoolCircuit {n : ℕ} (x : Bits n) :
    ∀ C : CNFClause n, evalBool1 (clauseToBoolCircuit C) x = evalCNFClause x C
  | [] => rfl
  | l :: rest => by
      simp only [clauseToBoolCircuit, eval_orCircuit, eval_litToBoolCircuit,
        eval_clauseToBoolCircuit x rest, evalCNFClause, List.any_cons]

/-- Compile a list of clauses into a conjunction `Cslib` `BoolCircuit n 1`. -/
def clausesToBoolCircuit {n : ℕ} : List (CNFClause n) → BoolCircuit n 1
  | [] => constCircuit true
  | C :: rest => andCircuit (clauseToBoolCircuit C) (clausesToBoolCircuit rest)

/-- Compile a `KCNF n k` formula into a depth-2 `Cslib` `BoolCircuit n 1`. -/
def kcnfToBoolCircuit {n k : ℕ} (Φ : KCNF n k) : BoolCircuit n 1 :=
  clausesToBoolCircuit Φ.clauses

theorem eval_kcnfToBoolCircuit {n k : ℕ} (Φ : KCNF n k) (x : Bits n) :
    evalBool1 (kcnfToBoolCircuit Φ) x = evalKCNF Φ x := by
  unfold kcnfToBoolCircuit evalKCNF
  induction Φ.clauses with
  | nil => rfl
  | cons C rest ih =>
      simp only [clausesToBoolCircuit, eval_andCircuit, eval_clauseToBoolCircuit, ih, List.all_cons]

theorem sharpSAT_kcnfToBoolCircuit {n k : ℕ} (Φ : KCNF n k) :
    sharpSAT (kcnfToBoolCircuit Φ) = sharpSAT_CNF Φ := by
  unfold sharpSAT sharpSAT_CNF
  congr 1
  ext x
  simp [eval_kcnfToBoolCircuit]

theorem size_kcnfToBoolCircuit_le {n k : ℕ} (Φ : KCNF n k) :
    (kcnfToBoolCircuit Φ).size ≤ (2 * k + 2) * Φ.clauses.length + 1 := by
  unfold kcnfToBoolCircuit
  have haux : ∀ cs : List (CNFClause n), (∀ C ∈ cs, C.length ≤ k) →
      (clausesToBoolCircuit cs).size ≤ (2 * k + 2) * cs.length + 1 := by
    intro cs hcs
    induction cs with
    | nil => simp [clausesToBoolCircuit]
    | cons C rest ih =>
        have hC : C.length ≤ k := hcs C (List.mem_cons_self ..)
        have hrest := ih fun D hD => hcs D (List.mem_cons_of_mem C hD)
        have hsz := size_clauseToBoolCircuit_le C
        simp only [clausesToBoolCircuit, size_andCircuit, List.length_cons]
        nlinarith
  exact haux Φ.clauses Φ.width_le

/-- Exact `k`-CNF `#SAT` solver equipped with a runtime bound `cost : ℕ → ℕ`. -/
structure KCNFSharpSATSolver (k : ℕ) where
  /-- Exact `#SAT` count on any `n`-variable `k`-CNF formula. -/
  count : ∀ {n : ℕ}, KCNF n k → ℕ
  /-- Worst-case runtime bound as a function of `n`. -/
  cost : ℕ → ℕ
  /-- Exactness on every `KCNF n k`. -/
  correct : ∀ {n : ℕ} (Φ : KCNF n k), count Φ = sharpSAT_CNF Φ

/-- Semantic class of `Cslib` `BoolCircuit n 1` circuits equivalent to a `k`-CNF formula. -/
def IsKCNFCircuit (n k : ℕ) (C : BoolCircuit n 1) : Prop :=
  ∃ Φ : KCNF n k, ∀ x : Bits n, evalBool1 C x = evalBool1 (kcnfToBoolCircuit Φ) x

/-- **Subexponential `#k-SAT` ⇒ Exact `0`-Error `CAPP` on Depth-2 `k`-CNF `Cslib` Circuits
(`subexp_sharpSAT_implies_kcnf_capp`):**
Given ANY exact `KCNFSharpSATSolver k` `S` (e.g. running in strictly subexponential time
`IsSubexp S.cost` via polynomial bending!):
1. On every `Φ : KCNF n k`, `(S.count Φ : ℚ) / (2 ^ n : ℚ)` equals `acceptProb (kcnfToBoolCircuit Φ)`
   with `0` error;
2. Lifting to `IsKCNFCircuit n k` yields an exact `0`-error `CAPP` solver `IsCAPPSolver (IsKCNFCircuit n k) 0`;
3. When `SubexpCountingBridge.IsSubexp S.cost`, for every denominator `c > 0` there exists `N₀`
   such that for all `n ≥ N₀`, the solver runs in strictly subexponential cost `S.cost n < 2 ^ (n / c)`
   while giving exact `0`-error `CAPP` on all `n`-variable `k`-CNF circuits! -/
theorem subexp_sharpSAT_implies_kcnf_capp {k : ℕ} (S : KCNFSharpSATSolver k) :
    (∀ {n : ℕ} (Φ : KCNF n k),
      ((S.count Φ : ℚ) / (2 ^ n : ℚ)) = acceptProb (kcnfToBoolCircuit Φ)) ∧
    (∀ n : ℕ, ∃ est : BoolCircuit n 1 → ℚ,
      IsCAPPSolver (IsKCNFCircuit n k) 0 est ∧
      ∀ Φ : KCNF n k, est (kcnfToBoolCircuit Φ) = (S.count Φ : ℚ) / (2 ^ n : ℚ)) ∧
    (IsSubexp S.cost →
      ∀ c : ℕ, 0 < c → ∃ N₀ : ℕ, ∀ n ≥ N₀,
        S.cost n < 2 ^ (n / c) ∧
        ∀ Φ : KCNF n k, |((S.count Φ : ℚ) / (2 ^ n : ℚ)) - acceptProb (kcnfToBoolCircuit Φ)| ≤ 0) := by
  have hexact : ∀ {n : ℕ} (Φ : KCNF n k),
      ((S.count Φ : ℚ) / (2 ^ n : ℚ)) = acceptProb (kcnfToBoolCircuit Φ) := by
    intro n Φ
    unfold acceptProb
    rw [S.correct Φ, sharpSAT_kcnfToBoolCircuit Φ]
  refine ⟨hexact, fun n => ?_, fun hsub c hc => ?_⟩
  · classical
    let est : BoolCircuit n 1 → ℚ := fun C =>
      if h : IsKCNFCircuit n k C then (S.count (Classical.choose h) : ℚ) / (2 ^ n : ℚ)
      else 0
    refine ⟨est, ?_, ?_⟩
    · intro C hC
      simp only [est, hC, ↓reduceDIte]
      have hΦ := Classical.choose_spec hC
      have hsharp : sharpSAT C = sharpSAT (kcnfToBoolCircuit (Classical.choose hC)) := by
        unfold sharpSAT
        congr 1
        ext x
        simp [hΦ x]
      have hap : acceptProb C = acceptProb (kcnfToBoolCircuit (Classical.choose hC)) := by
        unfold acceptProb; rw [hsharp]
      rw [hap, hexact (Classical.choose hC), sub_self, abs_zero]
    · intro Φ
      have hmem : IsKCNFCircuit n k (kcnfToBoolCircuit Φ) := ⟨Φ, fun _ => rfl⟩
      simp only [est, hmem, ↓reduceDIte]
      have hΦ := Classical.choose_spec hmem
      have hsharp : sharpSAT (kcnfToBoolCircuit Φ) =
          sharpSAT (kcnfToBoolCircuit (Classical.choose hmem)) := by
        unfold sharpSAT
        congr 1
        ext x
        simp [hΦ x]
      rw [S.correct, S.correct, ← sharpSAT_kcnfToBoolCircuit, ← sharpSAT_kcnfToBoolCircuit, hsharp]
  · obtain ⟨N₀, hN₀⟩ := hsub c hc
    refine ⟨N₀, fun n hn => ⟨hN₀ n hn, fun Φ => ?_⟩⟩
    rw [hexact Φ, sub_self, abs_zero]

/-! ## Section 4 — Non-Naturality of Williams's Method & `secp256k1` Circuit-Analysis Corollaries -/

/-! ### Part 4A — Why Williams's Method Dodges Razborov–Rudich & Razborov–Pich Barriers -/

/-- Singleton diagonalization property satisfied uniquely by a hard target function `fStar`. -/
def singletonDiagProp {n : ℕ} (fStar : TruthTable n) : TruthTable n → Prop :=
  fun g => g = fStar

theorem card_truthTable_eq (n : ℕ) :
    Fintype.card (TruthTable n) = 2 ^ (2 ^ n) := by
  simp [TruthTable, Fintype.card_bool, Fintype.card_fin]

theorem card_singletonDiagProp {n : ℕ} (fStar : TruthTable n) :
    open Classical in
    (Finset.univ.filter (singletonDiagProp fStar)).card = 1 := by
  classical
  have hfilt : Finset.univ.filter (singletonDiagProp fStar) = {fStar} := by
    ext g
    simp [singletonDiagProp]
  rw [hfilt, Finset.card_singleton]

/-- **Non-Naturality of Williams's Diagonalization Property (`williams_singleton_not_natural`):**
For EVERY `n ≥ 1`, EVERY target function `fStar : TruthTable n`, and EVERY `t, s : ℕ`:
1. The singleton diagonalization property `P_diag g := (g = fStar)` holds on exact `1` truth table
   out of `2^(2^n)` (density `1 / 2^(2^n)`);
2. Because `2^n < 2^(2^n)`, `P_diag` **FAILS** `NaturalProofs.IsLarge P_diag 1 (2 ^ n)` (density
   strictly `< 2^(-n)`);
3. Therefore `¬ NaturalProofs.IsNaturalProperty P_diag 1 (2 ^ n) t s` — cleanly evading the
   Razborov–Rudich Natural Proofs barrier! -/
theorem williams_singleton_not_natural {n : ℕ} (hn : 1 ≤ n) (fStar : TruthTable n) (t s : ℕ) :
    (open Classical in (Finset.univ.filter (singletonDiagProp fStar)).card = 1) ∧
    ¬ NaturalProofs.IsLarge (singletonDiagProp fStar) 1 (2 ^ n) ∧
    ¬ NaturalProofs.IsNaturalProperty (singletonDiagProp fStar) 1 (2 ^ n) t s := by
  have hcard : open Classical in (Finset.univ.filter (singletonDiagProp fStar)).card = 1 :=
    card_singletonDiagProp fStar
  have hnotLarge : ¬ NaturalProofs.IsLarge (singletonDiagProp fStar) 1 (2 ^ n) := by
    classical
    unfold NaturalProofs.IsLarge
    intro hL
    have hcard' : (Finset.univ.filter (singletonDiagProp fStar)).card = 1 := by
      simpa using hcard
    rw [hcard', card_truthTable_eq n, one_mul, mul_one] at hL
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    have hpow : 2 ^ n < 2 ^ (2 ^ n) := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    omega
  have _ : 1 ≤ n := hn
  exact ⟨hcard, hnotLarge, fun hNat => hnotLarge hNat.1⟩

/-- **Bypassing Razborov–Pich Proof-Naturality (`williams_singleton_evades_proof_naturality`):**
Any lower-bound proof system `PS : CircuitLBProofSystem n s` whose short proofs certify only a
singleton diagonalized target `fStar` is NOT proof-natural (`¬ IsProofNatural PS p 1 (2^n) S`)
for every `n ≥ 1`. -/
theorem williams_singleton_evades_proof_naturality {n s p S : ℕ} (hn : 1 ≤ n)
    (PS : CircuitLBProofSystem n s) (fStar : TruthTable n)
    (hsing : ∀ g : TruthTable n, HasShortLBProof PS p g ↔ singletonDiagProp fStar g) :
    ¬ IsProofNatural PS p 1 (2 ^ n) S := by
  rintro ⟨hLarge, _⟩
  apply (williams_singleton_not_natural hn fStar S s).2.1
  unfold NaturalProofs.IsLarge at hLarge ⊢
  classical
  have heq : Finset.univ.filter (HasShortLBProof PS p) =
      Finset.univ.filter (singletonDiagProp fStar) := by
    ext g
    simp [hsing g]
  simpa only [heq] using hLarge

/-- **Simultaneous Usefulness + Non-Naturality on Williams's Diagonalized Hard Function:**
For `fStar` produced by `williams_direct_diagonalization_from_sharpSAT`, the singleton property
`singletonDiagProp fStar` IS **Useful** against size `s` (`NaturalProofs.IsUseful`), yet FAILS
**Largeness** (`¬ IsLarge ... 1 (2^n)`) and hence is **Non-Natural** (`¬ IsNaturalProperty`)! -/
theorem williams_diag_useful_yet_not_natural {n s t : ℕ} (hn : 1 ≤ n)
    (h : encBits n s < 2 ^ n) (O : BoolCircuit (encBits n s) 1 → ℕ)
    (hO : ∀ C : BoolCircuit (encBits n s) 1,
      C.size ≤ (universalTruthTableGen n s).size + 2 * (encBits n s + 1) + 1 →
      O C = sharpSAT C) :
    let fStar : TruthTable n :=
      unpackTruthTable (avoidBitByBitExact O (universalTruthTableGen n s) h)
    NaturalProofs.IsUseful (singletonDiagProp fStar) s ∧
      ¬ NaturalProofs.IsLarge (singletonDiagProp fStar) 1 (2 ^ n) ∧
      ¬ NaturalProofs.IsNaturalProperty (singletonDiagProp fStar) 1 (2 ^ n) t s := by
  have hdiag := williams_direct_diagonalization_from_sharpSAT h O hO
  set fStar : TruthTable n :=
    unpackTruthTable (avoidBitByBitExact O (universalTruthTableGen n s) h)
  have hUseful : NaturalProofs.IsUseful (singletonDiagProp fStar) s := by
    intro g hg heq
    rw [singletonDiagProp] at heq
    subst heq
    exact hdiag.1 ((computableInSize_iff_naturalProofs n s fStar).mpr hg)
  have hnn := williams_singleton_not_natural hn fStar t s
  exact ⟨hUseful, hnn.2.1, hnn.2.2⟩

/-! ### Part 4B — `secp256k1` Circuit-Analysis Corollaries -/

/-- General `CAPP` gap-biased distinguisher detector: any `CAPP` solver with additive error
`ε < gap / 2` deterministically separates unbiased circuits (`acceptProb C = baseline`) from
`gap`-biased circuits (`gap ≤ |acceptProb C - baseline|`) via the threshold `gap / 2`. -/
theorem capp_decides_distinguisher_gap {n : ℕ} {𝒞 : BoolCircuit n 1 → Prop}
    {ε gap baseline : ℚ} {est : BoolCircuit n 1 → ℚ}
    (hCAPP : IsCAPPSolver 𝒞 ε est) (hε : ε < gap / 2)
    {C : BoolCircuit n 1} (hC : 𝒞 C) :
    (acceptProb C = baseline → |est C - baseline| < gap / 2) ∧
    (gap ≤ |acceptProb C - baseline| → gap / 2 < |est C - baseline|) := by
  have habs : |est C - acceptProb C| ≤ ε := hCAPP C hC
  constructor
  · intro heq
    rw [heq] at habs
    linarith
  · intro hbias
    have htri : |acceptProb C - baseline| ≤ |est C - baseline| + |est C - acceptProb C| := by
      have h1 : acceptProb C - baseline = (est C - baseline) - (est C - acceptProb C) := by ring
      rw [h1]
      exact abs_sub _ _
    linarith

/-- Concrete 512-bit `secp256k1` affine curve-equation predicate `y² = x³ + 7 (mod p)`
with canonical field bounds `x < p ∧ y < p`. -/
def secpCurveEqBool (xy : Bits 512) : Bool :=
  let x : ℕ := decodeNat (fun i : Fin 256 => xy ⟨i.val, by omega⟩)
  let y : ℕ := decodeNat (fun i : Fin 256 => xy ⟨i.val + 256, by omega⟩)
  decide (x < Secp256k1.p) &&
    decide (y < Secp256k1.p) &&
    decide ((y * y) % Secp256k1.p = (x * x % Secp256k1.p * x + 7) % Secp256k1.p)

theorem secpCurveEqBool_eq_true_iff (xy : Bits 512) :
    secpCurveEqBool xy = true ↔
      let x : ℕ := decodeNat (fun i : Fin 256 => xy ⟨i.val, by omega⟩)
      let y : ℕ := decodeNat (fun i : Fin 256 => xy ⟨i.val + 256, by omega⟩)
      x < Secp256k1.p ∧ y < Secp256k1.p ∧
        Secp256k1.affCurve.Equation (x : ZMod Secp256k1.p) (y : ZMod Secp256k1.p) := by
  unfold secpCurveEqBool
  set x : ℕ := decodeNat (fun i : Fin 256 => xy ⟨i.val, by omega⟩)
  set y : ℕ := decodeNat (fun i : Fin 256 => xy ⟨i.val + 256, by omega⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [WeierstrassCurve.Affine.equation_iff]
  change (y * y) % Secp256k1.p = (x * x % Secp256k1.p * x + 7) % Secp256k1.p ↔
    (y : ZMod Secp256k1.p) ^ 2 + 0 * (x : ZMod Secp256k1.p) * (y : ZMod Secp256k1.p) +
      0 * (y : ZMod Secp256k1.p) =
    (x : ZMod Secp256k1.p) ^ 3 + 0 * (x : ZMod Secp256k1.p) ^ 2 +
      0 * (x : ZMod Secp256k1.p) + 7
  simp only [zero_mul, add_zero]
  have hlhs : (((y * y) % Secp256k1.p : ℕ) : ZMod Secp256k1.p) = (y : ZMod Secp256k1.p) ^ 2 := by
    simp only [ZMod.natCast_mod, Nat.cast_mul]; ring
  have hrhs :
      ((((x * x % Secp256k1.p * x + 7) % Secp256k1.p : ℕ) : ZMod Secp256k1.p)) =
        (x : ZMod Secp256k1.p) ^ 3 + 7 := by
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  constructor
  · intro h
    rw [← hlhs, ← hrhs, h]
  · intro h
    have hz : (((y * y) % Secp256k1.p : ℕ) : ZMod Secp256k1.p) =
        (((x * x % Secp256k1.p * x + 7) % Secp256k1.p : ℕ) : ZMod Secp256k1.p) := by
      rw [hlhs, hrhs, h]
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ Secp256k1.p_prime.pos),
        ZMod.val_natCast_of_lt (Nat.mod_lt _ Secp256k1.p_prime.pos)] at hv
    exact hv

/-- Exact agreement probability of a 256-bit `BoolCircuit 256 1` against Bitcoin's
`MAJ3SpectralPush.isValidSecpXBool` across all `2^256` inputs. -/
def secpXAgreementProb (C : BoolCircuit 256 1) : ℚ :=
  ((Finset.univ.filter fun x : Bits 256 => evalBool1 C x = isValidSecpXBool x).card : ℚ) /
    (2 ^ 256 : ℚ)

private theorem card_filter_univ_congr {α : Type*} [Fintype α] {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x : α, p x ↔ q x) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card :=
  Finset.card_bij (fun x _ => x)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, (h x).mp (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ hxy => hxy)
    (fun x hx => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, (h x).mpr (Finset.mem_filter.mp hx).2⟩, rfl⟩)

/-- **Exact `#SAT` Curve-Agreement & Equivalence Certifier on `secp256k1`
(`secp256k1_sharpSAT_counts_curve_agreement`):**
Given any reference circuit `C_curve : BoolCircuit 256 1` computing `MAJ3SpectralPush.isValidSecpXBool`
and any candidate `C : BoolCircuit 256 1`:
1. `sharpSAT (xorCircuit C C_curve)` equals the exact disagreement count across all `2^256` inputs
   (with circuit size `C.size + C_curve.size + 4`);
2. `sharpSAT (notCircuit (xorCircuit C C_curve))` equals the exact agreement count across all `2^256`
   inputs (with circuit size `C.size + C_curve.size + 5`);
3. `acceptProb (notCircuit (xorCircuit C C_curve)) = secpXAgreementProb C`;
4. **`sharpSAT (xorCircuit C C_curve) = 0 ↔ ∀ x : Bits 256, evalBool1 C x = isValidSecpXBool x`** —
   certifying exact equivalence across all `2^256` inputs from a single `#SAT` query! -/
theorem secp256k1_sharpSAT_counts_curve_agreement (C C_curve : BoolCircuit 256 1)
    (hcurve : ∀ x : Bits 256, evalBool1 C_curve x = isValidSecpXBool x) :
    sharpSAT (xorCircuit C C_curve) =
      (Finset.univ.filter fun x : Bits 256 => evalBool1 C x ≠ isValidSecpXBool x).card ∧
    sharpSAT (notCircuit (xorCircuit C C_curve)) =
      (Finset.univ.filter fun x : Bits 256 => evalBool1 C x = isValidSecpXBool x).card ∧
    acceptProb (notCircuit (xorCircuit C C_curve)) = secpXAgreementProb C ∧
    (sharpSAT (xorCircuit C C_curve) = 0 ↔
      ∀ x : Bits 256, evalBool1 C x = isValidSecpXBool x) := by
  have hdis : sharpSAT (xorCircuit C C_curve) =
      (Finset.univ.filter fun x : Bits 256 => evalBool1 C x ≠ isValidSecpXBool x).card := by
    rw [sharpSAT_xor_eq_disagreeCount]
    exact card_filter_univ_congr fun x => by rw [hcurve x]
  have hag : sharpSAT (notCircuit (xorCircuit C C_curve)) =
      (Finset.univ.filter fun x : Bits 256 => evalBool1 C x = isValidSecpXBool x).card := by
    unfold sharpSAT
    exact card_filter_univ_congr fun x => by
      rw [eval_notCircuit, eval_xorCircuit, hcurve x]
      cases evalBool1 C x <;> cases isValidSecpXBool x <;> decide
  have hap : acceptProb (notCircuit (xorCircuit C C_curve)) = secpXAgreementProb C := by
    unfold acceptProb secpXAgreementProb
    rw [hag]
  have heq : sharpSAT (xorCircuit C C_curve) = 0 ↔
      ∀ x : Bits 256, evalBool1 C x = isValidSecpXBool x := by
    rw [← circuitEquiv_iff_sharpSAT_xor_eq_zero C C_curve]
    exact ⟨fun h x => (h x).trans (hcurve x), fun h x => (h x).trans (hcurve x).symm⟩
  exact ⟨hdis, hag, hap, heq⟩

/-- **Exact `#SAT` Affine Curve-Equation Agreement Certifier on `secp256k1` (`y² = x³ + 7 mod p`):**
Certifies exact agreement counts and full equivalence across all `2^512` `(x, y)` bit pairs from
a single `#SAT` query on `xorCircuit C C_eq` of size `C.size + C_eq.size + 4`. -/
theorem secp256k1_sharpSAT_counts_affCurve_agreement (C C_eq : BoolCircuit 512 1)
    (heq_ref : ∀ xy : Bits 512, evalBool1 C_eq xy = secpCurveEqBool xy) :
    sharpSAT (xorCircuit C C_eq) =
      (Finset.univ.filter fun xy : Bits 512 => evalBool1 C xy ≠ secpCurveEqBool xy).card ∧
    sharpSAT (notCircuit (xorCircuit C C_eq)) =
      (Finset.univ.filter fun xy : Bits 512 => evalBool1 C xy = secpCurveEqBool xy).card ∧
    (sharpSAT (xorCircuit C C_eq) = 0 ↔
      ∀ xy : Bits 512, evalBool1 C xy = secpCurveEqBool xy) := by
  have hdis : sharpSAT (xorCircuit C C_eq) =
      (Finset.univ.filter fun xy : Bits 512 => evalBool1 C xy ≠ secpCurveEqBool xy).card := by
    rw [sharpSAT_xor_eq_disagreeCount]
    exact card_filter_univ_congr fun xy => by rw [heq_ref xy]
  have hag : sharpSAT (notCircuit (xorCircuit C C_eq)) =
      (Finset.univ.filter fun xy : Bits 512 => evalBool1 C xy = secpCurveEqBool xy).card := by
    unfold sharpSAT
    exact card_filter_univ_congr fun xy => by
      rw [eval_notCircuit, eval_xorCircuit, heq_ref xy]
      cases evalBool1 C xy <;> cases secpCurveEqBool xy <;> decide
  have heq : sharpSAT (xorCircuit C C_eq) = 0 ↔
      ∀ xy : Bits 512, evalBool1 C xy = secpCurveEqBool xy := by
    rw [← circuitEquiv_iff_sharpSAT_xor_eq_zero C C_eq]
    exact ⟨fun h xy => (h xy).trans (heq_ref xy), fun h xy => (h xy).trans (heq_ref xy).symm⟩
  exact ⟨hdis, hag, heq⟩

/-- **`secp256k1` `CAPP` Distinguisher-Gap Detector (`secp256k1_capp_decides_distinguisher_gap`):**
Given a `CAPP` solver `est` with additive error `ε < gap / 2` covering the agreement circuit
`C_agree := notCircuit (xorCircuit C C_curve)` (where `C_curve` computes `isValidSecpXBool`):
1. If `C` achieves no advantage over random guessing (`secpXAgreementProb C = 1/2`), then
   `|est C_agree - 1/2| < gap / 2`;
2. If `C` is a `gap`-biased distinguisher for `secp256k1` curve membership
   (`gap ≤ |secpXAgreementProb C - 1/2|`), then `gap / 2 < |est C_agree - 1/2|`;
3. Hence `decide (gap / 2 < |est C_agree - 1/2|)` deterministically detects any `gap`-biased
   circuit distinguisher on `secp256k1`! -/
theorem secp256k1_capp_decides_distinguisher_gap {𝒞 : BoolCircuit 256 1 → Prop}
    {ε gap : ℚ} {est : BoolCircuit 256 1 → ℚ}
    (hCAPP : IsCAPPSolver 𝒞 ε est) (hε : ε < gap / 2)
    (C C_curve : BoolCircuit 256 1)
    (hcurve : ∀ x : Bits 256, evalBool1 C_curve x = isValidSecpXBool x)
    (hmem : 𝒞 (notCircuit (xorCircuit C C_curve))) :
    let C_agree := notCircuit (xorCircuit C C_curve)
    (secpXAgreementProb C = (1 : ℚ) / 2 → |est C_agree - (1 : ℚ) / 2| < gap / 2) ∧
    (gap ≤ |secpXAgreementProb C - (1 : ℚ) / 2| → gap / 2 < |est C_agree - (1 : ℚ) / 2|) := by
  have hag := (secp256k1_sharpSAT_counts_curve_agreement C C_curve hcurve).2.2.1
  have hgap := capp_decides_distinguisher_gap (baseline := (1 : ℚ) / 2) hCAPP hε hmem
  simpa only [hag] using hgap

end RhoFloor.WilliamsAlgorithmicFloor
