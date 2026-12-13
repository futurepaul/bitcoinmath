module

public import RhoFloor.RandomSelfRed
public import RhoFloor.GoldreichLevin
public import RhoFloor.ZeroKnowledgeSigmaFloor
public import Cslib.Computability.Circuit.Composition

/-!
# Randomness, Derandomization, Isolation & Interactive Proofs (`BPP ⊆ P/poly`, `BPP ⊆ Σ₂ ∩ Π₂`, Valiant–Vazirani & `AM`/`coAM` on `Secp256k1`)

This module seals four classic pure-symbolic pillars of randomness, derandomization, and
interactive proof complexity directly on `Cslib` De Morgan fan-in-2 Boolean circuits (`BoolCircuit`)
and Bitcoin's prime-order cyclic subgroup `Secp256k1.Subgroup`:

1. **Section 1 — General Adleman Theorem (`BPP ⊆ P/poly`) & Exact Majority Amplification:**
   * `RandomizedCircuit n r := BoolCircuit (n + r) 1` and exact integer error predicate
     `ComputesWithError C f errNum errDen` (`errDen * |badRandSet C f x| ≤ errNum * 2^r` for every
     input `x : Fin n → Bool`).
   * Zero-overhead constant-propagating input restriction `fixRightInputs` fixing `r` random bits
     of a `BoolCircuit (n + r) 1` to `y : Fin r → Bool`, yielding a deterministic `BoolCircuit n 1`
     of size `≤ C.size` whenever error `< 1/2` (or `1 ≤ C.size`).
   * **General Adleman Theorem (`adleman_good_random_string_exists`, `adleman_bpp_to_boolCircuit`):**
     whenever `errNum * 2^n < errDen`, a single hardcoded coin string `y*` derandomizes `C` into a
     deterministic `BoolCircuit n 1` of size `≤ C.size` computing `f` with `100%` accuracy on every
     `x : Fin n → Bool`.
   * **Constructive Majority Amplification (`thresholdCircuit`, `majAmpCircuit`,
     `majority_amplification_error_bound`)** & full **`bpp_subset_nonuniform_circuits`**:
     repeating any `1/3`-error randomized circuit `2t + 1` independent times and feeding into a
     constructive `O(t²)`-gate unary-counter `Cslib` majority circuit drives worst-case error to
     `≤ (2/3) · (8/9)^t` (pure-`ℕ` tilted-moment proof), so `t = 6n` (`k = 12n + 1`) drives error
     strictly `< 2⁻ⁿ` and yields a deterministic `BoolCircuit n 1` of size
     `≤ (12n + 1) · C.size + 2 · (12n + 1) · (6n + 1) + 2` computing `f` identically!

2. **Section 2 — Sipser–Gács–Lautemann Theorem (`BPP ⊆ Σ₂ ∩ Π₂`):**
   * **Lautemann XOR-Shift Covering Lemmas (`lautemann_large_set_covered`,
     `lautemann_small_set_uncovered`):** over `Fin r → Bool` with bitwise XOR (`GoldreichLevin.vecXor`),
     large sets (`2^r · (2^r - |A|)^k < (2^r)^k`) are covered by `k` XOR shifts while small sets
     (`k · |A| < 2^r`) leave an uncovered point for every `k`-tuple of shifts.
   * **Exact `Σ₂ ∩ Π₂` Characterization (`sipser_gacs_lautemann_sigma2`,
     `sipser_gacs_lautemann_pi2`, `bpp_subset_sigma2_inter_pi2`):** every `1/3`-error randomized
     circuit amplifies explicitly (via `t = 6(r + 5)`, `k = 13r + 1`) into simultaneous `Σ₂`
     (`∃ s ∀ y ∃ i`) and `Π₂` (`∀ s ∃ y ∀ i`) characterizations.

3. **Section 3 — Valiant–Vazirani Unique-Witness Isolation Lemma:**
   * Pairwise-independent `𝔽₂`-linear and affine hash families (`f2LinearHash`, `f2AffineHash`)
     built directly on `GoldreichLevin.innerProdMod2`, with exact Walsh-character proofs of
     uniformity and pairwise independence (`f2LinearHash_pairwise_indep`,
     `f2AffineHash_uniform_marginal`, `f2AffineHash_pairwise_indep`).
   * **Valiant–Vazirani Isolation Lemma (`valiant_vazirani_isolation`):** for every nonempty
     `S ⊆ {0, 1}^n` with `2^(k - 2) ≤ |S| ≤ 2^(k - 1)` (with `k ≥ 2`, or `k = 0` when `|S| = 1`),
     at least a `1/8` fraction of random affine subspaces `h_H(x) = b` isolate `S` to a unique
     witness (`|{x ∈ S : h_H(x) = b}| = 1`).
   * **Uniform-`k` Corollary (`valiant_vazirani_random_k_isolation`):** choosing `k ∈ {0, ..., n+1}`
     uniformly isolates ANY nonempty `S ⊆ {0, 1}^n` with probability `≥ 1 / (8 · (n + 2))`.

4. **Section 4 — Arthur–Merlin (`AM` / `coAM`) & `Secp256k1` in `NP ∩ coNP` and `AM ∩ coAM`:**
   * Formal 2-round public-coin `AMProtocol`, `NPVerifier`, `InNPInterCoNP`, `InAMInterCoAM`,
     direct bridge `sigmaProtocolToAM` from `ZeroKnowledgeSigmaFloor.SigmaProtocol` (completeness `1`,
     soundness `0`), plus Babai's quantifier-swap parallel-repetition collapse `babai_MAM_to_AM`.
   * **Concrete `Secp256k1` `NP ∩ coNP` Placement (`secp256k1_dlogBit_in_NP_inter_coNP`,
     `secp256k1_dleq_in_NP_inter_coNP`):** unique discrete logarithms certify both membership and
     non-membership with the exact same scalar witness `k : ZMod n`.
   * **Concrete Public-Coin Non-DLEQ `AM` Protocol (`secp256k1NonDLEQAM`, `secp256k1_nonDLEQ_am`,
     `secp256k1_nonDLEQ_in_AM`, `secp256k1_dleq_in_AM_inter_coAM`):** Arthur sends uniform public
     coins `(U, V) ∈ Subgroup × Subgroup` and Merlin replies `(r, s) ∈ (ZMod n)²` satisfying
     `r • G₁ + s • H₁ = U ∧ r • G₂ + s • H₂ = V` — achieving **completeness `1`** on every Non-DLEQ
     tuple (via Cramer's rule / `det ≠ 0` bijection) and **soundness `≤ 1 / Secp256k1.n < 2⁻²⁵⁵`**
     on every DLEQ tuple (rank-1 image of size `≤ n` out of `n²`), plus the dual private-coin
     inversion game `secp256k1_nonDLEQ_privateCoin_game`.
-/

@[expose] public section

namespace RhoFloor.DerandomizationBPPFloor

open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.GoldreichLevin
open RhoFloor.ZeroKnowledgeSigmaFloor
open scoped BigOperators

/-! ## Section 1 — General Adleman Theorem (`BPP ⊆ P/poly`) & Exact Majority Amplification -/

/-- A randomized Boolean circuit with `n` input bits, `r` random coin bits, and `1` output bit. -/
abbrev RandomizedCircuit (n r : ℕ) : Type :=
  BoolCircuit (n + r) 1

/-- Set of bad random coin strings `y : Fin r → Bool` where `C(x, y) ≠ f x`. -/
def badRandSet {n r : ℕ} (C : RandomizedCircuit n r) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : Finset (Fin r → Bool) :=
  Finset.univ.filter fun y : Fin r → Bool => evalBool C (Fin.append x y) 0 ≠ f x

/-- Worst-case randomized error bound: for EVERY input `x : Fin n → Bool`, the number of bad random
strings `y : Fin r → Bool` is at most `(errNum / errDen) · 2^r` (written division-free in `ℕ`). -/
def ComputesWithError {n r : ℕ} (C : RandomizedCircuit n r) (f : (Fin n → Bool) → Bool)
    (errNum errDen : ℕ) : Prop :=
  ∀ x : Fin n → Bool, errDen * (badRandSet C f x).card ≤ errNum * 2 ^ r

/-- **Adleman Good-Random-String Existence:**
Whenever the worst-case error `errNum / errDen` is strictly less than `2⁻ⁿ` (`errNum * 2^n < errDen`),
a single fixed coin string `y* : Fin r → Bool` simultaneously succeeds on ALL `2^n` inputs `x`. -/
theorem adleman_good_random_string_exists {n r : ℕ} (C : RandomizedCircuit n r)
    (f : (Fin n → Bool) → Bool) (errNum errDen : ℕ)
    (hC : ComputesWithError C f errNum errDen)
    (hthresh : errNum * 2 ^ n < errDen) :
    ∃ yStar : Fin r → Bool, ∀ x : Fin n → Bool, evalBool C (Fin.append x yStar) 0 = f x := by
  let allBad : Finset (Fin r → Bool) :=
    Finset.univ.biUnion fun x : Fin n → Bool => badRandSet C f x
  have hmul_lt : errDen * allBad.card < errDen * 2 ^ r := by
    calc errDen * allBad.card
        ≤ errDen * ∑ x : Fin n → Bool, (badRandSet C f x).card :=
            Nat.mul_le_mul_left errDen Finset.card_biUnion_le
      _ = ∑ x : Fin n → Bool, errDen * (badRandSet C f x).card := Finset.mul_sum ..
      _ ≤ ∑ _x : Fin n → Bool, errNum * 2 ^ r :=
            Finset.sum_le_sum fun x _ => hC x
      _ = 2 ^ n * (errNum * 2 ^ r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, smul_eq_mul]
      _ = (errNum * 2 ^ n) * 2 ^ r := by ring
      _ < errDen * 2 ^ r := Nat.mul_lt_mul_of_pos_right hthresh (Nat.pow_pos (by decide))
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin r → Bool)).card := by
    have hlt := Nat.lt_of_mul_lt_mul_left hmul_lt
    simpa [Fintype.card_bool, Fintype.card_fin] using hlt
  have hne : (Finset.univ \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨yStar, hy⟩ := hne
  rw [Finset.mem_sdiff] at hy
  refine ⟨yStar, fun x => ?_⟩
  by_contra hne_eval
  apply hy.2
  rw [Finset.mem_biUnion]
  exact ⟨x, Finset.mem_univ x, by simp [badRandSet, hne_eval]⟩

/-! ### Constant-Propagating Input Restriction on `Cslib` `BoolCircuit` -/

/-- Evaluate an input substitution `inMap : Fin N → Bool ⊕ Fin n` on `x : Fin n → Bool`. -/
def evalInMap {N n : ℕ} (inMap : Fin N → Bool ⊕ Fin n) (x : Fin n → Bool) : Fin N → Bool :=
  fun i => match inMap i with
    | .inl b => b
    | .inr j => x j

/-- Input map fixing the right `r` inputs of `Fin (n + r)` to `y : Fin r → Bool` while preserving
the left `n` inputs. -/
def fixRightInMap {n r : ℕ} (y : Fin r → Bool) : Fin (n + r) → Bool ⊕ Fin n :=
  Fin.addCases (fun i => .inr i) (fun j => .inl (y j))

theorem evalInMap_fixRightInMap {n r : ℕ} (y : Fin r → Bool) (x : Fin n → Bool) :
    evalInMap (fixRightInMap y) x = Fin.append x y := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [evalInMap, fixRightInMap, Fin.append_left]
  · simp [evalInMap, fixRightInMap, Fin.append_right]

/-- Evaluate a symbolic wire (either a known Boolean constant or a live wire in `p`). -/
def evalSymWire {n g : ℕ} (p : Program Boolean.signature n g) (x : Fin n → Bool) :
    Bool ⊕ Wire n g → Bool
  | .inl b => b
  | .inr w => p.trace Boolean.interpretation x w

/-- State maintained during single-pass constant propagation of a De Morgan `Program`. -/
structure PartialProgState (n N g : ℕ) where
  size : ℕ
  size_le : size ≤ g
  prog : Program Boolean.signature n size
  env : Wire N g → Bool ⊕ Wire n size

/-- Retain all existing gates while assigning `val` to the new gate wire. -/
def PartialProgState.keepStep {n N g : ℕ} (S : PartialProgState n N g)
    (val : Bool ⊕ Wire n S.size) : PartialProgState n N (g + 1) where
  size := S.size
  size_le := Nat.le_succ_of_le S.size_le
  prog := S.prog
  env := Wire.lastCases val S.env

/-- Append one new De Morgan gate `newLine` and assign it to the new gate wire. -/
def PartialProgState.addGateStep {n N g : ℕ} (S : PartialProgState n N g)
    (newLine : Line Boolean.signature n S.size) : PartialProgState n N (g + 1) where
  size := S.size + 1
  size_le := Nat.succ_le_succ S.size_le
  prog := S.prog.gate newLine
  env := Wire.lastCases (.inr (.gate (Fin.last S.size)))
    (fun w => Sum.map id Wire.castSucc (S.env w))

private theorem wire_lastCases_last {N g : ℕ} {α : Sort*} (a : α) (f : Wire N g → α) :
    Wire.lastCases (motive := fun _ => α) a f (.gate (Fin.last g)) = a := by
  simp [Wire.lastCases]

private theorem wire_lastCases_castSucc {N g : ℕ} {α : Sort*} (a : α) (f : Wire N g → α)
    (u : Wire N g) :
    Wire.lastCases (motive := fun _ => α) a f u.castSucc = f u := by
  cases u <;> simp [Wire.lastCases]

private theorem PartialProgState.eval_keepStep {n N g : ℕ} (S : PartialProgState n N g)
    (val : Bool ⊕ Wire n S.size) (x : Fin n → Bool) (w : Wire N (g + 1)) :
    evalSymWire (S.keepStep val).prog x ((S.keepStep val).env w) =
      Wire.lastCases (evalSymWire S.prog x val) (fun u => evalSymWire S.prog x (S.env u)) w := by
  induction w using Wire.lastCases with
  | last =>
      simp only [PartialProgState.keepStep, wire_lastCases_last]
  | castSucc u =>
      simp only [PartialProgState.keepStep, wire_lastCases_castSucc]

private theorem PartialProgState.eval_addGateStep {n N g : ℕ} (S : PartialProgState n N g)
    (newLine : Line Boolean.signature n S.size) (x : Fin n → Bool) (w : Wire N (g + 1)) :
    evalSymWire (S.addGateStep newLine).prog x ((S.addGateStep newLine).env w) =
      Wire.lastCases (newLine.eval Boolean.interpretation x (S.prog.eval Boolean.interpretation x))
        (fun u => evalSymWire S.prog x (S.env u)) w := by
  induction w using Wire.lastCases with
  | last =>
      simp only [PartialProgState.addGateStep, wire_lastCases_last, evalSymWire,
        Program.trace_gateWire, Program.gateFunction_gate_last]
  | castSucc u =>
      simp only [PartialProgState.addGateStep, wire_lastCases_castSucc]
      cases h : S.env u with
      | inl b => rfl
      | inr w' =>
          exact Program.trace_gate_castSucc S.prog newLine Boolean.interpretation x w'

/-- Single-gate transition for constant-propagating partial evaluation of a De Morgan `Program`. -/
def partialEvalStep {n N g : ℕ} (S : PartialProgState n N g)
    (line : Line Boolean.signature N g) : PartialProgState n N (g + 1) :=
  match line with
  | ⟨.const b, _⟩ => S.keepStep (.inl b)
  | ⟨.not, wires⟩ =>
      match S.env (wires 0) with
      | .inl b => S.keepStep (.inl (!b))
      | .inr w => S.addGateStep ⟨.not, fun _ => w⟩
  | ⟨.and, wires⟩ =>
      match S.env (wires 0), S.env (wires 1) with
      | .inl false, _ => S.keepStep (.inl false)
      | _, .inl false => S.keepStep (.inl false)
      | .inl true, v => S.keepStep v
      | v, .inl true => S.keepStep v
      | .inr w₁, .inr w₂ => S.addGateStep ⟨.and, ![w₁, w₂]⟩
  | ⟨.or, wires⟩ =>
      match S.env (wires 0), S.env (wires 1) with
      | .inl true, _ => S.keepStep (.inl true)
      | _, .inl true => S.keepStep (.inl true)
      | .inl false, v => S.keepStep v
      | v, .inl false => S.keepStep v
      | .inr w₁, .inr w₂ => S.addGateStep ⟨.or, ![w₁, w₂]⟩

/-- Single-pass De Morgan constant-propagating partial evaluation of a `Program`. Every gate either
collapses to a constant/existing wire (`0` gates added) or emits `1` gate, preserving `size ≤ g`. -/
def partialEvalProg {n N : ℕ} (inMap : Fin N → Bool ⊕ Fin n) :
    {g : ℕ} → Program Boolean.signature N g → PartialProgState n N g
  | 0, .empty =>
      { size := 0
        size_le := le_rfl
        prog := .empty
        env := fun w => match w with
          | .input i => match inMap i with
              | .inl b => .inl b
              | .inr j => .inr (.input j)
          | .gate k => k.elim0 }
  | _ + 1, .gate p line => partialEvalStep (partialEvalProg inMap p) line

theorem partialEvalProg_eval {n N g : ℕ} (inMap : Fin N → Bool ⊕ Fin n)
    (p : Program Boolean.signature N g) (x : Fin n → Bool) (w : Wire N g) :
    evalSymWire (partialEvalProg inMap p).prog x ((partialEvalProg inMap p).env w) =
      p.trace Boolean.interpretation (evalInMap inMap x) w := by
  induction p with
  | empty =>
      cases w with
      | input i =>
          simp only [partialEvalProg, Program.trace_input, evalInMap]
          cases inMap i <;> rfl
      | gate k => exact k.elim0
  | @gate g p line ih =>
      set S := partialEvalProg inMap p
      rcases line with ⟨op, wires⟩
      cases op with
      | const b =>
          change evalSymWire (S.keepStep (.inl b)).prog x ((S.keepStep (.inl b)).env w) = _
          rw [S.eval_keepStep]
          induction w using Wire.lastCases with
          | last =>
              simp only [wire_lastCases_last, evalSymWire, Program.trace_gateWire,
                Program.gateFunction_gate_last, Line.eval, Boolean.interpretation]
          | castSucc u =>
              rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]
              exact ih u
      | not =>
          have h0 := ih (wires 0)
          change evalSymWire (partialEvalStep S ⟨.not, wires⟩).prog x
            ((partialEvalStep S ⟨.not, wires⟩).env w) = _
          dsimp only [partialEvalStep]
          cases hv0 : S.env (wires 0) with
          | inl b =>
              dsimp only
              rw [S.eval_keepStep]
              induction w using Wire.lastCases with
              | last =>
                  simp only [wire_lastCases_last, evalSymWire, Program.trace_gateWire,
                    Program.gateFunction_gate_last, Line.eval, Boolean.interpretation,
                    Function.comp_apply]
                  congr 1
                  exact (h0.symm.trans (by rw [hv0]; rfl)).symm
              | castSucc u =>
                  rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
          | inr w0 =>
              dsimp only
              rw [S.eval_addGateStep]
              induction w using Wire.lastCases with
              | last =>
                  simp only [wire_lastCases_last, Program.trace_gateWire,
                    Program.gateFunction_gate_last, Line.eval, Boolean.interpretation,
                    Function.comp_apply]
                  congr 1
                  exact (h0.symm.trans (by rw [hv0]; rfl)).symm
              | castSucc u =>
                  rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
      | and =>
          have h0 := ih (wires 0)
          have h1 := ih (wires 1)
          have heval_last :
              (p.gate ⟨.and, wires⟩).trace Boolean.interpretation (evalInMap inMap x)
                  (.gate (Fin.last g)) =
                (p.trace Boolean.interpretation (evalInMap inMap x) (wires 0) &&
                 p.trace Boolean.interpretation (evalInMap inMap x) (wires 1)) := by
            simp only [Program.trace_gateWire, Program.gateFunction_gate_last, Line.eval,
              Boolean.interpretation, Function.comp_apply]; rfl
          change evalSymWire (partialEvalStep S ⟨.and, wires⟩).prog x
            ((partialEvalStep S ⟨.and, wires⟩).env w) = _
          dsimp only [partialEvalStep]
          cases hv0 : S.env (wires 0) with
          | inl b0 =>
              cases b0 with
              | false =>
                  dsimp only
                  rw [S.eval_keepStep]
                  induction w using Wire.lastCases with
                  | last => rw [wire_lastCases_last, heval_last, ← h0, hv0]; rfl
                  | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
              | true =>
                  cases hv1 : S.env (wires 1) with
                  | inl b1 =>
                      cases b1 with
                      | false =>
                          dsimp only
                          rw [S.eval_keepStep]
                          induction w using Wire.lastCases with
                          | last => rw [wire_lastCases_last, heval_last, ← h1, hv1]; simp [evalSymWire]
                          | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
                      | true =>
                          dsimp only
                          rw [S.eval_keepStep]
                          induction w using Wire.lastCases with
                          | last => rw [wire_lastCases_last, heval_last, ← h0, ← h1, hv0, hv1]; rfl
                          | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
                  | inr w1 =>
                      dsimp only
                      rw [S.eval_keepStep]
                      induction w using Wire.lastCases with
                      | last => rw [wire_lastCases_last, heval_last, ← h0, ← h1, hv0, hv1]; rfl
                      | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
          | inr w0 =>
              cases hv1 : S.env (wires 1) with
              | inl b1 =>
                  cases b1 with
                  | false =>
                      dsimp only
                      rw [S.eval_keepStep]
                      induction w using Wire.lastCases with
                      | last => rw [wire_lastCases_last, heval_last, ← h1, hv1]; simp [evalSymWire]
                      | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
                  | true =>
                      dsimp only
                      rw [S.eval_keepStep]
                      induction w using Wire.lastCases with
                      | last => rw [wire_lastCases_last, heval_last, ← h0, ← h1, hv0, hv1]; simp [evalSymWire]
                      | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
              | inr w1 =>
                  dsimp only
                  rw [S.eval_addGateStep]
                  induction w using Wire.lastCases with
                  | last =>
                      rw [wire_lastCases_last, heval_last, ← h0, ← h1, hv0, hv1]
                      rfl
                  | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
      | or =>
          have h0 := ih (wires 0)
          have h1 := ih (wires 1)
          have heval_last :
              (p.gate ⟨.or, wires⟩).trace Boolean.interpretation (evalInMap inMap x)
                  (.gate (Fin.last g)) =
                (p.trace Boolean.interpretation (evalInMap inMap x) (wires 0) ||
                 p.trace Boolean.interpretation (evalInMap inMap x) (wires 1)) := by
            simp only [Program.trace_gateWire, Program.gateFunction_gate_last, Line.eval,
              Boolean.interpretation, Function.comp_apply]; rfl
          change evalSymWire (partialEvalStep S ⟨.or, wires⟩).prog x
            ((partialEvalStep S ⟨.or, wires⟩).env w) = _
          dsimp only [partialEvalStep]
          cases hv0 : S.env (wires 0) with
          | inl b0 =>
              cases b0 with
              | true =>
                  dsimp only
                  rw [S.eval_keepStep]
                  induction w using Wire.lastCases with
                  | last => rw [wire_lastCases_last, heval_last, ← h0, hv0]; rfl
                  | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
              | false =>
                  cases hv1 : S.env (wires 1) with
                  | inl b1 =>
                      cases b1 with
                      | true =>
                          dsimp only
                          rw [S.eval_keepStep]
                          induction w using Wire.lastCases with
                          | last => rw [wire_lastCases_last, heval_last, ← h1, hv1]; simp [evalSymWire]
                          | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
                      | false =>
                          dsimp only
                          rw [S.eval_keepStep]
                          induction w using Wire.lastCases with
                          | last => rw [wire_lastCases_last, heval_last, ← h0, ← h1, hv0, hv1]; rfl
                          | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
                  | inr w1 =>
                      dsimp only
                      rw [S.eval_keepStep]
                      induction w using Wire.lastCases with
                      | last => rw [wire_lastCases_last, heval_last, ← h0, ← h1, hv0, hv1]; rfl
                      | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
          | inr w0 =>
              cases hv1 : S.env (wires 1) with
              | inl b1 =>
                  cases b1 with
                  | true =>
                      dsimp only
                      rw [S.eval_keepStep]
                      induction w using Wire.lastCases with
                      | last => rw [wire_lastCases_last, heval_last, ← h1, hv1]; simp [evalSymWire]
                      | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
                  | false =>
                      dsimp only
                      rw [S.eval_keepStep]
                      induction w using Wire.lastCases with
                      | last => rw [wire_lastCases_last, heval_last, ← h0, ← h1, hv0, hv1]; simp [evalSymWire]
                      | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u
              | inr w1 =>
                  dsimp only
                  rw [S.eval_addGateStep]
                  induction w using Wire.lastCases with
                  | last =>
                      rw [wire_lastCases_last, heval_last, ← h0, ← h1, hv0, hv1]
                      rfl
                  | castSucc u => rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]; exact ih u

/-- Fix the `r` random inputs of `C : BoolCircuit (n + r) 1` to `y : Fin r → Bool`, propagating
constants through every De Morgan gate (and emitting a single `1`-gate constant circuit if the
output collapses to a constant). -/
def fixRightInputs {n r : ℕ} (C : RandomizedCircuit n r) (y : Fin r → Bool) : BoolCircuit n 1 :=
  let S := partialEvalProg (fixRightInMap y) C.program
  match S.env (C.outputs 0) with
  | .inr w => ⟨S.prog, fun _ => w⟩
  | .inl b => ⟨Program.empty.gate ⟨.const b, Fin.elim0⟩, fun _ => .gate 0⟩

theorem eval_fixRightInputs {n r : ℕ} (C : RandomizedCircuit n r) (y : Fin r → Bool)
    (x : Fin n → Bool) :
    evalBool (fixRightInputs C y) x 0 = evalBool C (Fin.append x y) 0 := by
  unfold fixRightInputs
  dsimp only
  have h := partialEvalProg_eval (fixRightInMap y) C.program x (C.outputs 0)
  rw [evalInMap_fixRightInMap] at h
  cases he : (partialEvalProg (fixRightInMap y) C.program).env (C.outputs 0) with
  | inr w =>
      rw [he] at h
      exact h
  | inl b =>
      rw [he] at h
      exact h

theorem size_fixRightInputs_le_max {n r : ℕ} (C : RandomizedCircuit n r) (y : Fin r → Bool) :
    (fixRightInputs C y).size ≤ max C.size 1 := by
  unfold fixRightInputs
  dsimp only
  cases (partialEvalProg (fixRightInMap y) C.program).env (C.outputs 0) with
  | inr w =>
      exact (partialEvalProg (fixRightInMap y) C.program).size_le.trans (le_max_left _ _)
  | inl b =>
      exact le_max_right C.size 1

/-- Exact size preservation `(fixRightInputs C y).size ≤ C.size` whenever `C` has worst-case error
strictly less than `1/2` (`2 * errNum < errDen`): a `0`-gate circuit cannot depend on any random
coin bit (which would incur `1/2` error), so its output wire remains a live input wire! -/
theorem size_fixRightInputs_le_of_error_lt_half {n r : ℕ} (C : RandomizedCircuit n r)
    (f : (Fin n → Bool) → Bool) (errNum errDen : ℕ)
    (hC : ComputesWithError C f errNum errDen) (hHalf : 2 * errNum < errDen)
    (y : Fin r → Bool) :
    (fixRightInputs C y).size ≤ C.size := by
  by_cases hsz : 1 ≤ C.size
  · exact (size_fixRightInputs_le_max C y).trans (by omega)
  · have hsz0 : C.size = 0 := by omega
    cases C with
    | mk prog outputs =>
    dsimp only at hsz0
    subst hsz0
    cases prog
    cases hout : outputs 0 with
    | gate k => exact k.elim0
    | input idx =>
        induction idx using Fin.addCases with
        | left i =>
            unfold fixRightInputs
            simp only [partialEvalProg, hout, fixRightInMap, Fin.addCases_left]
            exact Nat.le_refl 0
        | right j =>
            exfalso
            let x0 : Fin n → Bool := fun _ => false
            let target : Bool := !(f x0)
            have hbad :
                badRandSet ⟨Program.empty, outputs⟩ f x0 =
                  Finset.univ.filter fun y' : Fin r → Bool => y' j = target := by
              ext y'
              simp only [badRandSet, Finset.mem_filter, Finset.mem_univ, true_and, evalBool,
                Circuit.eval, Function.comp_apply, hout, Program.trace_input, Fin.append_right,
                target]
              cases y' j <;> cases f x0 <;> decide
            let flip : (Fin r → Bool) → (Fin r → Bool) := fun y' => Function.update y' j (!(y' j))
            have hflip_inv : Function.Involutive flip := by
              intro y'
              funext t
              by_cases ht : t = j
              · subst ht; simp [flip]
              · simp [flip, Function.update_of_ne ht]
            have hcomp_card :
                (Finset.univ.filter fun y' : Fin r → Bool => y' j = !target).card =
                  (Finset.univ.filter fun y' : Fin r → Bool => y' j = target).card := by
              refine Finset.card_bij (fun y' _ => flip y') ?_ ?_ ?_
              · intro y' hy'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip,
                  Function.update_self] at hy' ⊢
                rw [hy', Bool.not_not]
              · intro y₁ _ y₂ _ heq
                exact hflip_inv.injective heq
              · intro y' hy'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
                refine ⟨flip y', ?_, hflip_inv y'⟩
                simp [flip, hy']
            have hsum_card :
                2 * (Finset.univ.filter fun y' : Fin r → Bool => y' j = target).card = 2 ^ r := by
              have hdisj : Disjoint
                  (Finset.univ.filter fun y' : Fin r → Bool => y' j = target)
                  (Finset.univ.filter fun y' : Fin r → Bool => y' j = !target) := by
                rw [Finset.disjoint_left]
                intro y' h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                rw [h1] at h2
                cases target <;> simp at h2
              have hunion :
                  (Finset.univ.filter fun y' : Fin r → Bool => y' j = target) ∪
                    (Finset.univ.filter fun y' : Fin r → Bool => y' j = !target) = Finset.univ := by
                ext y'
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                cases y' j <;> cases target <;> decide
              have htot := Finset.card_union_of_disjoint hdisj
              rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                hcomp_card] at htot
              omega
            have hbound := hC x0
            rw [hbad] at hbound
            have hmul : errDen * 2 ^ r ≤ (2 * errNum) * 2 ^ r := by
              calc errDen * 2 ^ r
                  = errDen * (2 * (Finset.univ.filter fun y' : Fin r → Bool => y' j = target).card) := by
                      rw [hsum_card]
                _ = 2 * (errDen * (Finset.univ.filter fun y' : Fin r → Bool => y' j = target).card) := by
                      ring
                _ ≤ 2 * (errNum * 2 ^ r) := Nat.mul_le_mul_left 2 hbound
                _ = (2 * errNum) * 2 ^ r := by ring
            have hle := Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide : 0 < 2))
            omega

/-- **General Adleman Theorem (`BPP ⊆ P/poly`, Exact Size Bound `≤ C.size`):**
Given any randomized `BoolCircuit (n + r) 1` computing `f` with error `< 2⁻ⁿ` (`errNum * 2^n < errDen`)
and `< 1/2` (`2 * errNum < errDen`), hardcoding a single good random string produces a deterministic
`Cslib` `BoolCircuit n 1` of size `≤ C.size` computing `f` with `100%` accuracy on every input. -/
theorem adleman_bpp_to_boolCircuit_of_lt_half {n r : ℕ} (C : RandomizedCircuit n r)
    (f : (Fin n → Bool) → Bool) (errNum errDen : ℕ)
    (hC : ComputesWithError C f errNum errDen)
    (hthresh : errNum * 2 ^ n < errDen) (hHalf : 2 * errNum < errDen) :
    ∃ D : BoolCircuit n 1, D.size ≤ C.size ∧ ∀ x : Fin n → Bool, evalBool D x 0 = f x := by
  obtain ⟨yStar, hy⟩ := adleman_good_random_string_exists C f errNum errDen hC hthresh
  refine ⟨fixRightInputs C yStar, size_fixRightInputs_le_of_error_lt_half C f errNum errDen hC hHalf yStar,
    fun x => (eval_fixRightInputs C yStar x).trans (hy x)⟩

/-- **General Adleman Theorem (`BPP ⊆ P/poly`, `1 ≤ n`):**
For any `n ≥ 1`, if `C : BoolCircuit (n + r) 1` computes `f` with worst-case error `< 2⁻ⁿ`
(`errNum * 2^n < errDen`), then there exists a deterministic `BoolCircuit n 1` of size `≤ C.size`
computing `f` identically on all `2^n` inputs. -/
theorem adleman_bpp_to_boolCircuit {n r : ℕ} (hn : 1 ≤ n) (C : RandomizedCircuit n r)
    (f : (Fin n → Bool) → Bool) (errNum errDen : ℕ)
    (hC : ComputesWithError C f errNum errDen)
    (hthresh : errNum * 2 ^ n < errDen) :
    ∃ D : BoolCircuit n 1, D.size ≤ C.size ∧ ∀ x : Fin n → Bool, evalBool D x 0 = f x := by
  have h2le : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hHalf : 2 * errNum < errDen :=
    lt_of_le_of_lt (by simpa [mul_comm] using Nat.mul_le_mul_left errNum h2le) hthresh
  exact adleman_bpp_to_boolCircuit_of_lt_half C f errNum errDen hC hthresh hHalf

/-! ### Constructive `Cslib` Threshold / Majority Circuit & Exact Exponential Amplification -/

/-- Stack `m` single-output `BoolCircuit N 1`s sharing `N` inputs into one `BoolCircuit N m`. -/
def stackCircuits {N : ℕ} : {m : ℕ} → (Fin m → BoolCircuit N 1) → BoolCircuit N m
  | 0, _ => Circuit.wiring Boolean.signature Fin.elim0
  | m + 1, cs =>
      let head : BoolCircuit N 1 := cs 0
      let tail : BoolCircuit N m := stackCircuits (fun i => cs i.succ)
      (head.append tail).comapOutputs (Fin.cases (Fin.castAdd m 0) (Fin.natAdd 1))

theorem eval_stackCircuits {N m : ℕ} (cs : Fin m → BoolCircuit N 1) (x : Fin N → Bool) (i : Fin m) :
    evalBool (stackCircuits cs) x i = evalBool (cs i) x 0 := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [stackCircuits, evalBool, Circuit.eval_comapOutputs, Circuit.eval_append,
          Function.comp_apply, Fin.cases_zero, Fin.append_left]
      · simp only [stackCircuits, evalBool, Circuit.eval_comapOutputs, Circuit.eval_append,
          Function.comp_apply, Fin.cases_succ, Fin.append_right]
        exact ih (fun t => cs t.succ) j

theorem size_stackCircuits {N m : ℕ} (cs : Fin m → BoolCircuit N 1) :
    (stackCircuits cs).size = ∑ i : Fin m, (cs i).size := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Fin.sum_univ_succ]
      change (cs 0).size + (stackCircuits (fun t => cs t.succ)).size = _
      rw [ih]

/-- Two-gate update for unary counter coordinate `j + 1`: computes `u_{j+1} ∨ (b ∧ u_j)`. -/
def unaryBitUpdate (θ : ℕ) (j : Fin θ) : BoolCircuit (1 + (θ + 1)) 1 :=
  let p1 : Program Boolean.signature (1 + (θ + 1)) 1 :=
    Program.empty.gate ⟨.and, ![Wire.input 0, Wire.input (Fin.natAdd 1 j.castSucc)]⟩
  let p2 : Program Boolean.signature (1 + (θ + 1)) 2 :=
    p1.gate ⟨.or, ![Wire.input (Fin.natAdd 1 j.succ), Wire.gate 0]⟩
  ⟨p2, fun _ => .gate 1⟩

theorem eval_unaryBitUpdate (θ : ℕ) (j : Fin θ) (v : Fin (1 + (θ + 1)) → Bool) :
    evalBool (unaryBitUpdate θ j) v 0 =
      (v (Fin.natAdd 1 j.succ) || (v 0 && v (Fin.natAdd 1 j.castSucc))) := rfl

theorem size_unaryBitUpdate (θ : ℕ) (j : Fin θ) : (unaryBitUpdate θ j).size = 2 := rfl

/-- Single-bit unary counter transition circuit `(b, u_0..u_θ) ↦ (u_0, u_1 ∨ (b ∧ u_0), ...)`
of exact size `2 * θ`. -/
def unaryUpdateCircuit (θ : ℕ) : BoolCircuit (1 + (θ + 1)) (θ + 1) :=
  stackCircuits (Fin.cases (Circuit.wiring Boolean.signature (fun _ => Fin.natAdd 1 0))
    (unaryBitUpdate θ))

theorem size_unaryUpdateCircuit (θ : ℕ) : (unaryUpdateCircuit θ).size = 2 * θ := by
  unfold unaryUpdateCircuit
  rw [size_stackCircuits, Fin.sum_univ_succ]
  simp [size_unaryBitUpdate, mul_comm]

theorem eval_unaryUpdateCircuit_zero (θ : ℕ) (v : Fin (1 + (θ + 1)) → Bool) :
    evalBool (unaryUpdateCircuit θ) v 0 = v (Fin.natAdd 1 0) := by
  unfold unaryUpdateCircuit
  rw [eval_stackCircuits]
  rfl

theorem eval_unaryUpdateCircuit_succ (θ : ℕ) (v : Fin (1 + (θ + 1)) → Bool) (j : Fin θ) :
    evalBool (unaryUpdateCircuit θ) v j.succ =
      (v (Fin.natAdd 1 j.succ) || (v 0 && v (Fin.natAdd 1 j.castSucc))) := by
  unfold unaryUpdateCircuit
  rw [eval_stackCircuits]
  rfl

/-- Two-gate initial unary counter circuit outputting `(true, false, ..., false)`. -/
def unaryInitCircuit (k θ : ℕ) : BoolCircuit k (θ + 1) :=
  let p1 : Program Boolean.signature k 1 := Program.empty.gate ⟨.const true, Fin.elim0⟩
  let p2 : Program Boolean.signature k 2 := p1.gate ⟨.const false, Fin.elim0⟩
  ⟨p2, Fin.cases (.gate 0) (fun _ => .gate 1)⟩

theorem size_unaryInitCircuit (k θ : ℕ) : (unaryInitCircuit k θ).size = 2 := rfl

theorem eval_unaryInitCircuit (k θ : ℕ) (x : Fin k → Bool) (j : Fin (θ + 1)) :
    evalBool (unaryInitCircuit k θ) x j = decide (j.val = 0) := by
  refine Fin.cases ?_ (fun i => ?_) j <;> rfl

/-- Prefix unary counter circuit over the first `m` inputs (`m ≤ k`), of exact size `2 + 2 * m * θ`. -/
def unaryPrefixCircuit (k θ : ℕ) : (m : ℕ) → m ≤ k → BoolCircuit k (θ + 1)
  | 0, _ => unaryInitCircuit k θ
  | m + 1, hm =>
      let prev := unaryPrefixCircuit k θ m (Nat.le_of_succ_le hm)
      let bitWire : BoolCircuit k 1 := Circuit.wiring Boolean.signature (fun _ => ⟨m, hm⟩)
      (unaryUpdateCircuit θ).comp (bitWire.append prev)

theorem size_unaryPrefixCircuit (k θ m : ℕ) (hm : m ≤ k) :
    (unaryPrefixCircuit k θ m hm).size = 2 + 2 * m * θ := by
  induction m with
  | zero => simp [unaryPrefixCircuit, size_unaryInitCircuit]
  | succ m ih =>
      simp only [unaryPrefixCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
        zero_add, size_unaryUpdateCircuit, ih (Nat.le_of_succ_le hm)]
      ring

theorem eval_unaryPrefixCircuit (k θ m : ℕ) (hm : m ≤ k) (x : Fin k → Bool) (j : Fin (θ + 1)) :
    evalBool (unaryPrefixCircuit k θ m hm) x j =
      decide (j.val ≤ (Finset.univ.filter fun i : Fin k => i.val < m ∧ x i = true).card) := by
  induction m generalizing j with
  | zero =>
      simp only [unaryPrefixCircuit, eval_unaryInitCircuit, Nat.not_lt_zero, false_and,
        Finset.filter_false, Finset.card_empty, Nat.le_zero]
  | succ m ih =>
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      let idx : Fin k := ⟨m, hm⟩
      let Sprev : Finset (Fin k) := Finset.univ.filter fun i : Fin k => i.val < m ∧ x i = true
      let Scur : Finset (Fin k) := Finset.univ.filter fun i : Fin k => i.val < m + 1 ∧ x i = true
      have hcard : Scur.card = Sprev.card + if x idx = true then 1 else 0 := by
        by_cases hxm : x idx = true
        · have hnot : idx ∉ Sprev := by simp [Sprev, idx]
          have hins : Scur = insert idx Sprev := by
            ext i
            simp only [Scur, Sprev, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hlt, hxi⟩
              by_cases him : i.val = m
              · left; exact Fin.ext him
              · right; exact ⟨by omega, hxi⟩
            · rintro (rfl | ⟨hlt, hxi⟩)
              · exact ⟨Nat.lt_succ_self m, hxm⟩
              · exact ⟨Nat.lt_succ_of_lt hlt, hxi⟩
          rw [hins, Finset.card_insert_of_notMem hnot, hxm]
          simp [Nat.add_comm]
        · have heq : Scur = Sprev := by
            ext i
            simp only [Scur, Sprev, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hxi⟩
              refine ⟨?_, hxi⟩
              by_cases him : i.val = m
              · have : i = idx := Fin.ext him
                subst this
                exact absurd hxi hxm
              · omega
            · rintro ⟨hlt, hxi⟩
              exact ⟨Nat.lt_succ_of_lt hlt, hxi⟩
          rw [heq]
          simp [hxm]
      change evalBool ((unaryUpdateCircuit θ).comp
        ((Circuit.wiring Boolean.signature (fun _ => idx)).append
          (unaryPrefixCircuit k θ m hm'))) x j = decide (j.val ≤ Scur.card)
      simp only [evalBool, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring]
      change evalBool (unaryUpdateCircuit θ)
        (Fin.append (fun _ : Fin 1 => x idx) (evalBool (unaryPrefixCircuit k θ m hm') x)) j = _
      refine Fin.cases ?_ (fun j' => ?_) j
      · rw [eval_unaryUpdateCircuit_zero, Fin.append_right]
        change evalBool (unaryPrefixCircuit k θ m hm') x 0 = decide (0 ≤ Scur.card)
        rw [ih hm' 0]
        simp
      · rw [eval_unaryUpdateCircuit_succ]
        have h0 : Fin.append (fun _ : Fin 1 => x idx)
            (evalBool (unaryPrefixCircuit k θ m hm') x) 0 = x idx :=
          Fin.append_left _ _ 0
        rw [h0, Fin.append_right, Fin.append_right, ih hm' j'.succ, ih hm' j'.castSucc, hcard]
        change (decide (j'.val + 1 ≤ Sprev.card) ||
            (x idx && decide (j'.val ≤ Sprev.card))) =
          decide (j'.val + 1 ≤ Sprev.card + if x idx = true then 1 else 0)
        cases hxb : x idx
        · simp
        · simp; omega

/-- Constructive `Cslib` threshold circuit `thresholdCircuit k θ : BoolCircuit k 1` of exact size
`2 + 2 * k * θ`, outputting `true` iff at least `θ` of the `k` input bits are `true`. -/
def thresholdCircuit (k θ : ℕ) : BoolCircuit k 1 :=
  (unaryPrefixCircuit k θ k le_rfl).comapOutputs (fun _ => Fin.last θ)

theorem size_thresholdCircuit (k θ : ℕ) : (thresholdCircuit k θ).size = 2 + 2 * k * θ :=
  size_unaryPrefixCircuit k θ k le_rfl

theorem eval_thresholdCircuit (k θ : ℕ) (x : Fin k → Bool) :
    evalBool (thresholdCircuit k θ) x 0 =
      decide (θ ≤ (Finset.univ.filter fun i : Fin k => x i = true).card) := by
  unfold thresholdCircuit
  change evalBool (unaryPrefixCircuit k θ k le_rfl) x (Fin.last θ) = _
  rw [eval_unaryPrefixCircuit]
  have hfilt : (Finset.univ.filter fun i : Fin k => i.val < k ∧ x i = true) =
      (Finset.univ.filter fun i : Fin k => x i = true) := by
    ext i
    simp
  rw [hfilt, Fin.val_last]

/-- Constructive `Cslib` majority circuit on `2 * t + 1` input bits (threshold `t + 1`),
of exact size `2 + 2 * (2 * t + 1) * (t + 1)`. -/
def majorityCircuit (t : ℕ) : BoolCircuit (2 * t + 1) 1 :=
  thresholdCircuit (2 * t + 1) (t + 1)

theorem size_majorityCircuit (t : ℕ) :
    (majorityCircuit t).size = 2 + 2 * (2 * t + 1) * (t + 1) :=
  size_thresholdCircuit (2 * t + 1) (t + 1)

/-- Input embedding feeding `(x, Y_i)` from `Fin (n + k * r)` into the `i`-th copy of `C`. -/
def embedCopyInput {n k r : ℕ} (i : Fin k) : Fin (n + r) → Fin (n + k * r) :=
  Fin.addCases (Fin.castAdd (k * r)) (fun j => Fin.natAdd n (finProdFinEquiv (i, j)))

/-- Extract the `i`-th `r`-bit coin block from `Y : Fin (k * r) → Bool`. -/
def randBlock {k r : ℕ} (Y : Fin (k * r) → Bool) (i : Fin k) : Fin r → Bool :=
  fun j => Y (finProdFinEquiv (i, j))

/-- Equivalence splitting `k * r` random bits into `k` independent `r`-bit coin strings. -/
def randTupleEquiv (k r : ℕ) : (Fin (k * r) → Bool) ≃ (Fin k → (Fin r → Bool)) where
  toFun := randBlock
  invFun Ys idx := Ys (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv Y := by
    funext idx
    change Y (finProdFinEquiv (finProdFinEquiv.symm idx)) = Y idx
    rw [finProdFinEquiv.apply_symm_apply]
  right_inv Ys := by
    funext i j
    simp [randBlock]

/-- **Constructive `(2t + 1)`-Fold Majority-Amplified Randomized `BoolCircuit`:**
Runs `2t + 1` independent copies of `C : BoolCircuit (n + r) 1` on shared input `x` and
independent coin blocks `Y_0, ..., Y_{2t}`, then outputs their majority vote. -/
def majAmpCircuit {n r : ℕ} (C : RandomizedCircuit n r) (t : ℕ) :
    RandomizedCircuit n ((2 * t + 1) * r) :=
  (majorityCircuit t).comp (stackCircuits fun i : Fin (2 * t + 1) => C.mapInputs (embedCopyInput i))

theorem size_majAmpCircuit {n r : ℕ} (C : RandomizedCircuit n r) (t : ℕ) :
    (majAmpCircuit C t).size = (2 * t + 1) * C.size + 2 * (2 * t + 1) * (t + 1) + 2 := by
  unfold majAmpCircuit
  rw [Circuit.size_comp, size_stackCircuits, size_majorityCircuit]
  simp only [Circuit.mapInputs_size, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

theorem eval_majAmpCircuit {n r : ℕ} (C : RandomizedCircuit n r) (t : ℕ)
    (x : Fin n → Bool) (Y : Fin ((2 * t + 1) * r) → Bool) :
    evalBool (majAmpCircuit C t) (Fin.append x Y) 0 =
      decide (t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) =>
        evalBool C (Fin.append x (randBlock Y i)) 0 = true).card) := by
  unfold majAmpCircuit
  simp only [evalBool, Circuit.eval_comp]
  change evalBool (majorityCircuit t)
    (evalBool (stackCircuits fun i : Fin (2 * t + 1) => C.mapInputs (embedCopyInput i))
      (Fin.append x Y)) 0 = _
  rw [majorityCircuit, eval_thresholdCircuit]
  have hfilt :
      (Finset.univ.filter fun i : Fin (2 * t + 1) =>
        evalBool (stackCircuits fun i : Fin (2 * t + 1) => C.mapInputs (embedCopyInput i))
          (Fin.append x Y) i = true) =
      (Finset.univ.filter fun i : Fin (2 * t + 1) =>
        evalBool C (Fin.append x (randBlock Y i)) 0 = true) := by
    refine Finset.filter_congr fun i _ => ?_
    rw [eval_stackCircuits]
    have hcomp : Fin.append x Y ∘ embedCopyInput i = Fin.append x (randBlock Y i) := by
      funext u
      refine Fin.addCases (fun a => ?_) (fun b => ?_) u
      · simp [embedCopyInput, Fin.append_left]
      · simp [embedCopyInput, Fin.append_right, randBlock]
    simp only [evalBool, Circuit.eval_mapInputs, hcomp]
  rw [hfilt]
  rfl

/-- On an odd number `2t + 1` of copies, majority errs iff at least `t + 1` copies err. -/
theorem majAmpCircuit_err_iff {n r : ℕ} (C : RandomizedCircuit n r)
    (f : (Fin n → Bool) → Bool) (t : ℕ) (x : Fin n → Bool) (Y : Fin ((2 * t + 1) * r) → Bool) :
    evalBool (majAmpCircuit C t) (Fin.append x Y) 0 ≠ f x ↔
      t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) =>
        evalBool C (Fin.append x (randBlock Y i)) 0 ≠ f x).card := by
  rw [eval_majAmpCircuit]
  let T : Finset (Fin (2 * t + 1)) :=
    Finset.univ.filter fun i => evalBool C (Fin.append x (randBlock Y i)) 0 = true
  let F : Finset (Fin (2 * t + 1)) :=
    Finset.univ.filter fun i => evalBool C (Fin.append x (randBlock Y i)) 0 = false
  have hdisj : Disjoint T F := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [T, F, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : T ∪ F = Finset.univ := by
    ext i
    simp only [T, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases evalBool C (Fin.append x (randBlock Y i)) 0 <;> simp
  have hsum : T.card + F.card = 2 * t + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  cases hfx : f x with
  | false =>
      have hfilt : (Finset.univ.filter fun i : Fin (2 * t + 1) =>
          evalBool C (Fin.append x (randBlock Y i)) 0 ≠ false) = T := by
        ext i; simp [T]
      rw [hfilt]
      simp [T]
  | true =>
      have hfilt : (Finset.univ.filter fun i : Fin (2 * t + 1) =>
          evalBool C (Fin.append x (randBlock Y i)) 0 ≠ true) = F := by
        ext i; simp [F]
      rw [hfilt]
      change decide (t + 1 ≤ T.card) ≠ true ↔ t + 1 ≤ F.card
      simp only [ne_eq, decide_eq_true_eq, not_le]
      omega

/-- **Pure-`ℕ` Tilted-Moment Exponential Majority Tail Bound (`≤ (2/3) · (8/9)^t`):**
For any finite coin space `Ω` of size `M` and bad subset `B ⊆ Ω` with `3 * B.card ≤ M` (`≤ 1/3`),
across `(2t + 1)` independent trials the number of tuples failing at least `t + 1` times satisfies
`3 * 9^t * |BadMaj| ≤ 2 * 8^t * M^(2t + 1)`. -/
theorem majority_tail_pure_nat {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Finset Ω) (t : ℕ) (hB : 3 * B.card ≤ Fintype.card Ω) :
    3 * 9 ^ t *
        (Finset.univ.filter fun Y : Fin (2 * t + 1) → Ω =>
          t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) => Y i ∈ B).card).card ≤
      2 * 8 ^ t * (Fintype.card Ω) ^ (2 * t + 1) := by
  let M : ℕ := Fintype.card Ω
  let BadMaj : Finset (Fin (2 * t + 1) → Ω) :=
    Finset.univ.filter fun Y => t + 1 ≤ (Finset.univ.filter fun i => Y i ∈ B).card
  have hweight_sum :
      ∑ Y : Fin (2 * t + 1) → Ω,
          2 ^ (Finset.univ.filter fun i : Fin (2 * t + 1) => Y i ∈ B).card =
        (M + B.card) ^ (2 * t + 1) := by
    have hprod_eq : ∀ Y : Fin (2 * t + 1) → Ω,
        2 ^ (Finset.univ.filter fun i : Fin (2 * t + 1) => Y i ∈ B).card =
          ∏ i : Fin (2 * t + 1), if Y i ∈ B then (2 : ℕ) else 1 := by
      intro Y
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum (fun (_ : Fin (2 * t + 1)) (y : Ω) => if y ∈ B then (2 : ℕ) else 1)]
    have hsingle : (∑ y : Ω, if y ∈ B then (2 : ℕ) else 1) = M + B.card := by
      have hterm : ∀ y : Ω, (if y ∈ B then (2 : ℕ) else 1) = 1 + (if y ∈ B then 1 else 0) := by
        intro y; split_ifs <;> rfl
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one, Finset.sum_boole, Nat.cast_id]
      have hfilt : (Finset.univ.filter fun y : Ω => y ∈ B) = B := by ext y; simp
      rw [hfilt]
    simp [hsingle]
  have hmarkov : 2 ^ (t + 1) * BadMaj.card ≤ (M + B.card) ^ (2 * t + 1) := by
    calc 2 ^ (t + 1) * BadMaj.card
        = ∑ _Y ∈ BadMaj, 2 ^ (t + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ Y ∈ BadMaj, 2 ^ (Finset.univ.filter fun i : Fin (2 * t + 1) => Y i ∈ B).card :=
            Finset.sum_le_sum fun Y hY => by
              simp only [BadMaj, Finset.mem_filter, Finset.mem_univ, true_and] at hY
              exact Nat.pow_le_pow_right (by decide) hY
      _ ≤ ∑ Y : Fin (2 * t + 1) → Ω,
            2 ^ (Finset.univ.filter fun i : Fin (2 * t + 1) => Y i ∈ B).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = (M + B.card) ^ (2 * t + 1) := hweight_sum
  have h3Mb : 3 * (M + B.card) ≤ 4 * M := by omega
  have hmul : 2 ^ (t + 1) * (3 * 9 ^ t * BadMaj.card) ≤
      2 ^ (t + 1) * (2 * 8 ^ t * M ^ (2 * t + 1)) := by
    have h3pow : 3 ^ (2 * t + 1) = 3 * 9 ^ t := by
      rw [pow_succ, pow_mul]; norm_num; ring
    have h4pow : 4 ^ (2 * t + 1) = 2 ^ (t + 1) * (2 * 8 ^ t) := by
      calc 4 ^ (2 * t + 1)
          = (2 ^ 2) ^ (2 * t + 1) := by norm_num
        _ = 2 ^ (4 * t + 2) := by rw [← pow_mul]; congr 1; ring
        _ = 2 ^ (t + 1) * (2 * (2 ^ 3) ^ t) := by
              rw [← pow_mul, ← pow_succ', ← pow_add]; congr 1; ring
        _ = 2 ^ (t + 1) * (2 * 8 ^ t) := by norm_num
    calc 2 ^ (t + 1) * (3 * 9 ^ t * BadMaj.card)
        = 3 ^ (2 * t + 1) * (2 ^ (t + 1) * BadMaj.card) := by rw [h3pow]; ring
      _ ≤ 3 ^ (2 * t + 1) * (M + B.card) ^ (2 * t + 1) := Nat.mul_le_mul_left _ hmarkov
      _ = (3 * (M + B.card)) ^ (2 * t + 1) := (mul_pow _ _ _).symm
      _ ≤ (4 * M) ^ (2 * t + 1) := Nat.pow_le_pow_left h3Mb _
      _ = 4 ^ (2 * t + 1) * M ^ (2 * t + 1) := mul_pow _ _ _
      _ = 2 ^ (t + 1) * (2 * 8 ^ t * M ^ (2 * t + 1)) := by rw [h4pow]; ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 2))

/-- **Exact Majority Amplification Error Bound on `Cslib` `BoolCircuit`:**
Repeating any `1/3`-error randomized `BoolCircuit (n + r) 1` `2t + 1` independent times via
`majAmpCircuit C t` drives worst-case error down to `≤ (2/3) · (8/9)^t` (`≤ (8/9)^t`). -/
theorem majority_amplification_error_bound {n r : ℕ} (C : RandomizedCircuit n r)
    (f : (Fin n → Bool) → Bool) (hC : ComputesWithError C f 1 3) (t : ℕ) :
    ComputesWithError (majAmpCircuit C t) f (2 * 8 ^ t) (3 * 9 ^ t) := by
  intro x
  have hB : 3 * (badRandSet C f x).card ≤ Fintype.card (Fin r → Bool) := by
    have hx := hC x
    simpa [Fintype.card_bool, Fintype.card_fin] using hx
  have hcard_eq :
      (badRandSet (majAmpCircuit C t) f x).card =
        (Finset.univ.filter fun Ys : Fin (2 * t + 1) → (Fin r → Bool) =>
          t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) =>
            Ys i ∈ badRandSet C f x).card).card := by
    refine Finset.card_bij (fun Y _ => randTupleEquiv (2 * t + 1) r Y) ?_ ?_ ?_
    · intro Y hY
      simp only [badRandSet, Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
      exact (majAmpCircuit_err_iff C f t x Y).mp hY
    · intro Y₁ _ Y₂ _ heq
      exact (randTupleEquiv (2 * t + 1) r).injective heq
    · intro Ys hYs
      refine ⟨(randTupleEquiv (2 * t + 1) r).symm Ys, ?_, (randTupleEquiv _ _).apply_symm_apply Ys⟩
      simp only [badRandSet, Finset.mem_filter, Finset.mem_univ, true_and] at hYs ⊢
      rw [majAmpCircuit_err_iff]
      have hblk : randBlock ((randTupleEquiv (2 * t + 1) r).symm Ys) = Ys :=
        (randTupleEquiv (2 * t + 1) r).apply_symm_apply Ys
      rw [hblk]
      exact hYs
  rw [hcard_eq]
  have htail := majority_tail_pure_nat (badRandSet C f x) t hB
  have hpow : (Fintype.card (Fin r → Bool)) ^ (2 * t + 1) = 2 ^ ((2 * t + 1) * r) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]
  rwa [hpow] at htail

/-- Corollary: `t = 6 * m` drives majority error strictly below `2⁻ᵐ` for EVERY `m : ℕ`. -/
theorem majority_amplification_lt_inv_pow2 (m : ℕ) :
    (2 * 8 ^ (6 * m)) * 2 ^ m < 3 * 9 ^ (6 * m) := by
  have h6 : 2 * 8 ^ 6 < 9 ^ 6 := by decide
  have hpow : (2 * 8 ^ 6) ^ m ≤ (9 ^ 6) ^ m := Nat.pow_le_pow_left (le_of_lt h6) m
  have hpos : 0 < (9 ^ 6) ^ m := Nat.pow_pos (by decide)
  calc (2 * 8 ^ (6 * m)) * 2 ^ m
      = 2 * (2 * 8 ^ 6) ^ m := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ 2 * (9 ^ 6) ^ m := Nat.mul_le_mul_left 2 hpow
    _ < 3 * (9 ^ 6) ^ m := by omega
    _ = 3 * 9 ^ (6 * m) := by rw [← pow_mul]

/-- **Full Adleman Theorem (`BPP ⊆ P/poly` directly on `Cslib` `BoolCircuit`):**
For EVERY `n, r : ℕ` and ANY Boolean function `f : (Fin n → Bool) → Bool` computed by a `1/3`-error
randomized circuit `C : BoolCircuit (n + r) 1`, there exists a deterministic `BoolCircuit n 1`
computing `f` with `100%` accuracy on all `2^n` inputs and explicit polynomial size
`≤ (12n + 1) · C.size + 2 · (12n + 1) · (6n + 1) + 2`. -/
theorem bpp_subset_nonuniform_circuits {n r : ℕ} (C : RandomizedCircuit n r)
    (f : (Fin n → Bool) → Bool) (hC : ComputesWithError C f 1 3) :
    ∃ D : BoolCircuit n 1,
      D.size ≤ (12 * n + 1) * C.size + 2 * (12 * n + 1) * (6 * n + 1) + 2 ∧
      ∀ x : Fin n → Bool, evalBool D x 0 = f x := by
  by_cases hn : n = 0
  · subst hn
    let b : Bool := f Fin.elim0
    let D0 : BoolCircuit 0 1 := ⟨Program.empty.gate ⟨.const b, Fin.elim0⟩, fun _ => .gate 0⟩
    have hD0 : D0.size = 1 := rfl
    refine ⟨D0, by rw [hD0]; omega, fun x => ?_⟩
    have hx : x = Fin.elim0 := funext fun i => i.elim0
    subst hx
    rfl
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hamp := majority_amplification_error_bound C f hC (6 * n)
    have hthresh := majority_amplification_lt_inv_pow2 n
    obtain ⟨D, hDsize, hDeval⟩ := adleman_bpp_to_boolCircuit hn1 (majAmpCircuit C (6 * n)) f
      (2 * 8 ^ (6 * n)) (3 * 9 ^ (6 * n)) hamp hthresh
    refine ⟨D, ?_, hDeval⟩
    rw [size_majAmpCircuit] at hDsize
    have h12 : 2 * (6 * n) + 1 = 12 * n + 1 := by ring
    rwa [h12] at hDsize

/-! ## Section 2 — Sipser–Gács–Lautemann Theorem (`BPP ⊆ Σ₂ ∩ Π₂`) -/

private theorem card_xor_shift_filter {r : ℕ} (A : Finset (Fin r → Bool)) (v : Fin r → Bool) :
    (Finset.univ.filter fun u : Fin r → Bool => vecXor u v ∈ A).card = A.card := by
  refine Finset.card_bij (fun u _ => vecXor u v) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact hu
  · intro u₁ _ u₂ _ h
    exact (vecXor_involutive_right v).injective h
  · intro w hw
    refine ⟨vecXor w v, ?_, vecXor_involutive_right v w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vecXor_involutive_right v w]
    exact hw

private theorem card_xor_shift_not_mem {r : ℕ} (A : Finset (Fin r → Bool)) (y : Fin r → Bool) :
    (Finset.univ.filter fun s : Fin r → Bool => vecXor y s ∉ A).card = 2 ^ r - A.card := by
  have hbij : (Finset.univ.filter fun s : Fin r → Bool => vecXor y s ∉ A).card =
      (Finset.univ \ A).card := by
    refine Finset.card_bij (fun s _ => vecXor y s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩
    · intro s₁ _ s₂ _ h
      rw [vecXor_comm y s₁, vecXor_comm y s₂] at h
      exact (vecXor_involutive_right y).injective h
    · intro w hw
      rw [Finset.mem_sdiff] at hw
      have hinv : vecXor y (vecXor w y) = w := by
        rw [vecXor_comm y (vecXor w y)]
        exact vecXor_involutive_right y w
      refine ⟨vecXor w y, ?_, hinv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv]
      exact hw.2
  rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- **Lautemann YES-Case (Cardinality Form):**
If `A ⊆ {0, 1}^r` is large enough that `2^r · (2^r - |A|)^k < (2^r)^k`, then there exists a
`k`-tuple of XOR shifts `s₁, ..., sₖ` whose translates cover ALL of `{0, 1}^r`. -/
theorem lautemann_large_set_covered_card {r k : ℕ} (A : Finset (Fin r → Bool))
    (hthresh : 2 ^ r * (2 ^ r - A.card) ^ k < (2 ^ r) ^ k) :
    ∃ s : Fin k → (Fin r → Bool), ∀ y : Fin r → Bool, ∃ i : Fin k, vecXor y (s i) ∈ A := by
  let uncovAt : (Fin r → Bool) → Finset (Fin k → (Fin r → Bool)) := fun y =>
    Finset.univ.filter fun s => ∀ i : Fin k, vecXor y (s i) ∉ A
  have huncov_card : ∀ y : Fin r → Bool, (uncovAt y).card = (2 ^ r - A.card) ^ k := by
    intro y
    let badS : Finset (Fin r → Bool) := Finset.univ.filter fun t => vecXor y t ∉ A
    have hpi : uncovAt y = Fintype.piFinset (fun _ : Fin k => badS) := by
      ext s
      simp [uncovAt, badS, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      card_xor_shift_not_mem]
  let allUncov : Finset (Fin k → (Fin r → Bool)) := Finset.univ.biUnion uncovAt
  have hall_lt : allUncov.card < (Finset.univ : Finset (Fin k → (Fin r → Bool))).card := by
    calc allUncov.card
        ≤ ∑ y : Fin r → Bool, (uncovAt y).card := Finset.card_biUnion_le
      _ = ∑ _y : Fin r → Bool, (2 ^ r - A.card) ^ k :=
            Finset.sum_congr rfl fun y _ => huncov_card y
      _ = 2 ^ r * (2 ^ r - A.card) ^ k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, smul_eq_mul]
      _ < (2 ^ r) ^ k := hthresh
      _ = (Finset.univ : Finset (Fin k → (Fin r → Bool))).card := by
            simp [Fintype.card_bool, Fintype.card_fin]
  have hne : (Finset.univ \ allUncov).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨s, hs⟩ := hne
  rw [Finset.mem_sdiff] at hs
  refine ⟨s, fun y => ?_⟩
  by_contra hno
  push Not at hno
  apply hs.2
  rw [Finset.mem_biUnion]
  exact ⟨y, Finset.mem_univ y, by simp [uncovAt, hno]⟩

/-- **Lautemann YES-Case (`ε = errNum / errDen` Form):**
If `|A| ≥ (1 - ε) · 2^r` (i.e. `errDen · (2^r - |A|) ≤ errNum · 2^r`) and `2^r · ε^k < 1`
(`2^r · errNum^k < errDen^k`), then `k` XOR shifts cover `{0, 1}^r`. -/
theorem lautemann_large_set_covered {r k errNum errDen : ℕ} (A : Finset (Fin r → Bool))
    (hlarge : errDen * (2 ^ r - A.card) ≤ errNum * 2 ^ r)
    (hthresh : 2 ^ r * errNum ^ k < errDen ^ k) :
    ∃ s : Fin k → (Fin r → Bool), ∀ y : Fin r → Bool, ∃ i : Fin k, vecXor y (s i) ∈ A := by
  apply lautemann_large_set_covered_card A
  have hmul : errDen ^ k * (2 ^ r * (2 ^ r - A.card) ^ k) < errDen ^ k * (2 ^ r) ^ k := by
    calc errDen ^ k * (2 ^ r * (2 ^ r - A.card) ^ k)
        = 2 ^ r * (errDen * (2 ^ r - A.card)) ^ k := by rw [mul_pow]; ring
      _ ≤ 2 ^ r * (errNum * 2 ^ r) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge k)
      _ = (2 ^ r * errNum ^ k) * (2 ^ r) ^ k := by rw [mul_pow]; ring
      _ < errDen ^ k * (2 ^ r) ^ k :=
            Nat.mul_lt_mul_of_pos_right hthresh (Nat.pow_pos (Nat.pow_pos (by decide)))
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Lautemann NO-Case (Cardinality Form):**
If `k * |A| < 2^r`, then NO `k`-tuple of XOR shifts can cover `{0, 1}^r`: for every `s`,
there exists `y` with `(y ⊕ sᵢ) ∉ A` for all `i`. -/
theorem lautemann_small_set_uncovered_card {r k : ℕ} (A : Finset (Fin r → Bool))
    (hsmall : k * A.card < 2 ^ r) :
    ∀ s : Fin k → (Fin r → Bool), ∃ y : Fin r → Bool, ∀ i : Fin k, vecXor y (s i) ∉ A := by
  intro s
  let covAt : Fin k → Finset (Fin r → Bool) := fun i =>
    Finset.univ.filter fun y => vecXor y (s i) ∈ A
  let allCov : Finset (Fin r → Bool) := Finset.univ.biUnion covAt
  have hall_lt : allCov.card < (Finset.univ : Finset (Fin r → Bool)).card := by
    calc allCov.card
        ≤ ∑ i : Fin k, (covAt i).card := Finset.card_biUnion_le
      _ = ∑ _i : Fin k, A.card := Finset.sum_congr rfl fun i _ => card_xor_shift_filter A (s i)
      _ = k * A.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ < 2 ^ r := hsmall
      _ = (Finset.univ : Finset (Fin r → Bool)).card := by simp [Fintype.card_bool, Fintype.card_fin]
  have hne : (Finset.univ \ allCov).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨y, hy⟩ := hne
  rw [Finset.mem_sdiff] at hy
  refine ⟨y, fun i hmem => hy.2 ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨i, Finset.mem_univ i, by simp [covAt, hmem]⟩

/-- **Lautemann NO-Case (`ε = errNum / errDen` Form):**
If `|A| ≤ ε · 2^r` and `k · ε < 1` (`k * errNum < errDen`), no `k` XOR shifts cover `{0, 1}^r`. -/
theorem lautemann_small_set_uncovered {r k errNum errDen : ℕ} (A : Finset (Fin r → Bool))
    (hsmall : errDen * A.card ≤ errNum * 2 ^ r) (hk : k * errNum < errDen) :
    ∀ s : Fin k → (Fin r → Bool), ∃ y : Fin r → Bool, ∀ i : Fin k, vecXor y (s i) ∉ A := by
  apply lautemann_small_set_uncovered_card A
  have hmul : errDen * (k * A.card) < errDen * 2 ^ r := by
    calc errDen * (k * A.card)
        = k * (errDen * A.card) := by ring
      _ ≤ k * (errNum * 2 ^ r) := Nat.mul_le_mul_left k hsmall
      _ = (k * errNum) * 2 ^ r := by ring
      _ < errDen * 2 ^ r := Nat.mul_lt_mul_of_pos_right hk (Nat.pow_pos (by decide))
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Sipser–Gács–Lautemann `Σ₂` Characterization:**
If `C : RandomizedCircuit n r` computes `f` with error `ε = errNum / errDen` satisfying
`k * ε < 1` and `2^r * ε^k < 1`, then `f x = true` holds iff `∃ s : Fin k → {0,1}^r,
∀ y : {0,1}^r, ∃ i, C(x, y ⊕ s_i) = true`. -/
theorem sipser_gacs_lautemann_sigma2 {n r k errNum errDen : ℕ}
    (C : RandomizedCircuit n r) (f : (Fin n → Bool) → Bool)
    (hC : ComputesWithError C f errNum errDen)
    (hk : k * errNum < errDen) (hpow : 2 ^ r * errNum ^ k < errDen ^ k)
    (x : Fin n → Bool) :
    f x = true ↔
      ∃ s : Fin k → (Fin r → Bool), ∀ y : Fin r → Bool, ∃ i : Fin k,
        evalBool C (Fin.append x (vecXor y (s i))) 0 = true := by
  let A : Finset (Fin r → Bool) :=
    Finset.univ.filter fun y : Fin r → Bool => evalBool C (Fin.append x y) 0 = true
  constructor
  · intro hfx
    have hcomp : 2 ^ r - A.card = (badRandSet C f x).card := by
      have hbad : badRandSet C f x = Finset.univ \ A := by
        ext y; simp [badRandSet, A, hfx]
      rw [hbad, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hlarge : errDen * (2 ^ r - A.card) ≤ errNum * 2 ^ r := by
      rw [hcomp]; exact hC x
    obtain ⟨s, hs⟩ := lautemann_large_set_covered A hlarge hpow
    refine ⟨s, fun y => ?_⟩
    obtain ⟨i, hi⟩ := hs y
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i, hi⟩
  · intro ⟨s, hs⟩
    by_contra hne
    have hfx : f x = false := by cases h : f x <;> simp_all
    have hbad : badRandSet C f x = A := by
      ext y; simp [badRandSet, A, hfx]
    have hsmall : errDen * A.card ≤ errNum * 2 ^ r := by
      rw [← hbad]; exact hC x
    obtain ⟨y, hy⟩ := lautemann_small_set_uncovered A hsmall hk s
    obtain ⟨i, hi⟩ := hs y
    exact hy i (by simp [A, hi])

/-- **Sipser–Gács–Lautemann `Π₂` Characterization:**
Under the same error hypotheses, `f x = true` holds iff `∀ s : Fin k → {0,1}^r,
∃ y : {0,1}^r, ∀ i, C(x, y ⊕ s_i) = true`. -/
theorem sipser_gacs_lautemann_pi2 {n r k errNum errDen : ℕ}
    (C : RandomizedCircuit n r) (f : (Fin n → Bool) → Bool)
    (hC : ComputesWithError C f errNum errDen)
    (hk : k * errNum < errDen) (hpow : 2 ^ r * errNum ^ k < errDen ^ k)
    (x : Fin n → Bool) :
    f x = true ↔
      ∀ s : Fin k → (Fin r → Bool), ∃ y : Fin r → Bool, ∀ i : Fin k,
        evalBool C (Fin.append x (vecXor y (s i))) 0 = true := by
  let notGate : BoolCircuit 1 1 :=
    ⟨Program.empty.gate ⟨.not, fun _ => Wire.input 0⟩, fun _ => .gate 0⟩
  let Cnot : RandomizedCircuit n r := notGate.comp C
  have heval_not : ∀ (u : Fin n → Bool) (v : Fin r → Bool),
      evalBool Cnot (Fin.append u v) 0 = !(evalBool C (Fin.append u v) 0) := by
    intro u v
    simp only [Cnot, evalBool, Circuit.eval_comp]
    rfl
  have hCnot : ComputesWithError Cnot (fun u => !(f u)) errNum errDen := by
    intro u
    have hfilt : badRandSet Cnot (fun u => !(f u)) u = badRandSet C f u := by
      ext v
      simp only [badRandSet, Finset.mem_filter, Finset.mem_univ, true_and, heval_not]
      cases evalBool C (Fin.append u v) 0 <;> cases f u <;> decide
    rw [hfilt]
    exact hC u
  have hsig := sipser_gacs_lautemann_sigma2 Cnot (fun u => !(f u)) hCnot hk hpow x
  have hiff : f x = true ↔ ¬((fun u => !(f u)) x = true) := by
    cases hfx : f x <;> simp [hfx]
  rw [hiff, hsig]
  simp only [heval_not, Bool.not_eq_true', not_exists, not_forall, Bool.not_eq_false]

private theorem linear_le_pow2_shift (r : ℕ) : 13 * r + 1 ≤ 2 ^ (r + 5) := by
  induction r with
  | zero => decide
  | succ r ih =>
      have hpow : 2 ^ (r + 1 + 5) = 2 * 2 ^ (r + 5) := by
        rw [show r + 1 + 5 = (r + 5) + 1 by omega, pow_succ']
      have h13 : 13 ≤ 2 ^ (r + 5) := by
        have : 2 ^ 5 ≤ 2 ^ (r + 5) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega

/-- **Full Sipser–Gács–Lautemann Theorem (`BPP ⊆ Σ₂ ∩ Π₂`):**
Any `1/3`-error randomized `BoolCircuit (n + r) 1` amplifies constructively to
`C' := majAmpCircuit C (6 * (r + 5))` (using `R = (12r + 61) · r` coins and `k = 13r + 1` shifts),
giving simultaneous `Σ₂` (`∃ s ∀ y ∃ i`) and `Π₂` (`∀ s ∃ y ∀ i`) characterizations of `f`. -/
theorem bpp_subset_sigma2_inter_pi2 {n r : ℕ} (C : RandomizedCircuit n r)
    (f : (Fin n → Bool) → Bool) (hC : ComputesWithError C f 1 3) :
    let t := 6 * (r + 5)
    let k := 13 * r + 1
    let C' := majAmpCircuit C t
    (∀ x : Fin n → Bool, f x = true ↔
      ∃ s : Fin k → (Fin ((2 * t + 1) * r) → Bool),
        ∀ y : Fin ((2 * t + 1) * r) → Bool, ∃ i : Fin k,
          evalBool C' (Fin.append x (vecXor y (s i))) 0 = true) ∧
    (∀ x : Fin n → Bool, f x = true ↔
      ∀ s : Fin k → (Fin ((2 * t + 1) * r) → Bool),
        ∃ y : Fin ((2 * t + 1) * r) → Bool, ∀ i : Fin k,
          evalBool C' (Fin.append x (vecXor y (s i))) 0 = true) := by
  intro t k C'
  set s := r + 5
  have hamp : ComputesWithError C' f (2 * 8 ^ (6 * s)) (3 * 9 ^ (6 * s)) :=
    majority_amplification_error_bound C f hC (6 * s)
  have hlt_s : (2 * 8 ^ (6 * s)) * 2 ^ s < 3 * 9 ^ (6 * s) :=
    majority_amplification_lt_inv_pow2 s
  have hk_le : k ≤ 2 ^ s := linear_le_pow2_shift r
  have hk_lt : k * (2 * 8 ^ (6 * s)) < 3 * 9 ^ (6 * s) :=
    lt_of_le_of_lt (by simpa [mul_comm] using Nat.mul_le_mul_left (2 * 8 ^ (6 * s)) hk_le) hlt_s
  have hR_le : (2 * t + 1) * r ≤ k * s := by
    change (2 * (6 * (r + 5)) + 1) * r ≤ (13 * r + 1) * (r + 5)
    nlinarith
  have hk_pos : 0 < k := by omega
  have hpow_lt : 2 ^ ((2 * t + 1) * r) * (2 * 8 ^ (6 * s)) ^ k < (3 * 9 ^ (6 * s)) ^ k := by
    calc 2 ^ ((2 * t + 1) * r) * (2 * 8 ^ (6 * s)) ^ k
        ≤ 2 ^ (k * s) * (2 * 8 ^ (6 * s)) ^ k :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hR_le)
      _ = ((2 * 8 ^ (6 * s)) * 2 ^ s) ^ k := by rw [mul_pow, ← pow_mul, mul_comm]; ring_nf
      _ < (3 * 9 ^ (6 * s)) ^ k := Nat.pow_lt_pow_left hlt_s (Nat.ne_of_gt hk_pos)
  exact ⟨fun x => sipser_gacs_lautemann_sigma2 C' f hamp hk_lt hpow_lt x,
         fun x => sipser_gacs_lautemann_pi2 C' f hamp hk_lt hpow_lt x⟩

/-! ## Section 3 — Valiant–Vazirani Unique-Witness Isolation Lemma -/

/-- `𝔽₂`-linear hash `h_H(x)_i = ⟨H_i, x⟩ mod 2` reusing `GoldreichLevin.innerProdMod2`. -/
def f2LinearHash {n k : ℕ} (H : Fin k → (Fin n → Bool)) (x : Fin n → Bool) : Fin k → Bool :=
  fun i => innerProdMod2 (H i) x

/-- Affine `𝔽₂`-linear hash `h_{H, b}(x) = h_H(x) ⊕ b` (universal & pairwise independent on ALL
distinct inputs, including `0`). -/
def f2AffineHash {n k : ℕ} (Hb : (Fin k → (Fin n → Bool)) × (Fin k → Bool))
    (x : Fin n → Bool) : Fin k → Bool :=
  vecXor (f2LinearHash Hb.1 x) Hb.2

private theorem card_innerProd_eq_of_ne_zero {n : ℕ} {z : Fin n → Bool}
    (hz : z ≠ fun _ => false) (c : Bool) :
    2 * (Finset.univ.filter fun r : Fin n → Bool => innerProdMod2 r z = c).card = 2 ^ n := by
  have hsum :
      ∑ r : Fin n → Bool, (1 + boolSign c * walshChar z r) = (2 : ℤ) ^ n := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_walshChar]
    simp only [hz, ↓reduceIte, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  have hterm : ∀ r : Fin n → Bool,
      (1 + boolSign c * walshChar z r : ℤ) = if innerProdMod2 r z = c then 2 else 0 := by
    intro r
    rw [walshChar_comm, walshChar_eq_boolSign]
    cases innerProdMod2 r z <;> cases c <;> decide
  have hcount :
      ∑ r : Fin n → Bool, (1 + boolSign c * walshChar z r) =
        2 * ((Finset.univ.filter fun r : Fin n → Bool => innerProdMod2 r z = c).card : ℤ) := by
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcount] at hsum
  exact Int.ofNat.inj (by simpa using hsum)

private theorem card_innerProd_pair_eq {n : ℕ} {x y : Fin n → Bool}
    (hx : x ≠ fun _ => false) (hy : y ≠ fun _ => false) (hxy : x ≠ y) (a b : Bool) :
    4 * (Finset.univ.filter fun r : Fin n → Bool =>
      innerProdMod2 r x = a ∧ innerProdMod2 r y = b).card = 2 ^ n := by
  have hxor_ne : (fun i => xor (x i) (y i)) ≠ fun _ => false := fun h =>
    hxy ((vecXor_eq_zero_iff x y).mp h)
  have hsum :
      ∑ r : Fin n → Bool,
          (1 + boolSign a * walshChar x r) * (1 + boolSign b * walshChar y r) =
        (2 : ℤ) ^ n := by
    have hexp : ∀ r : Fin n → Bool,
        (1 + boolSign a * walshChar x r) * (1 + boolSign b * walshChar y r) =
          1 + boolSign a * walshChar x r + boolSign b * walshChar y r +
            (boolSign a * boolSign b) * walshChar (fun i => xor (x i) (y i)) r := by
      intro r
      rw [← walshChar_mul_left]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_walshChar]
    simp only [hx, hy, hxor_ne, ↓reduceIte, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  have hterm : ∀ r : Fin n → Bool,
      (1 + boolSign a * walshChar x r) * (1 + boolSign b * walshChar y r) =
        if innerProdMod2 r x = a ∧ innerProdMod2 r y = b then (4 : ℤ) else 0 := by
    intro r
    rw [walshChar_comm x r, walshChar_comm y r, walshChar_eq_boolSign, walshChar_eq_boolSign]
    cases innerProdMod2 r x <;> cases innerProdMod2 r y <;> cases a <;> cases b <;> decide
  have hcount :
      ∑ r : Fin n → Bool,
          (1 + boolSign a * walshChar x r) * (1 + boolSign b * walshChar y r) =
        4 * ((Finset.univ.filter fun r : Fin n → Bool =>
          innerProdMod2 r x = a ∧ innerProdMod2 r y = b).card : ℤ) := by
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcount] at hsum
  exact Int.ofNat.inj (by simpa using hsum)

/-- **Exact Pairwise Independence of `𝔽₂`-Linear Hashes (`f2LinearHash`):**
For any two distinct nonzero vectors `x, y ∈ {0, 1}^n` and any outputs `u, v ∈ {0, 1}^k`,
`(f2LinearHash H x, f2LinearHash H y)` is exactly uniform on `({0, 1}^k)²`. -/
theorem f2LinearHash_pairwise_indep {n k : ℕ} {x y : Fin n → Bool}
    (hx : x ≠ fun _ => false) (hy : y ≠ fun _ => false) (hxy : x ≠ y)
    (u v : Fin k → Bool) :
    (2 ^ k) ^ 2 * (Finset.univ.filter fun H : Fin k → (Fin n → Bool) =>
      f2LinearHash H x = u ∧ f2LinearHash H y = v).card =
      Fintype.card (Fin k → (Fin n → Bool)) := by
  let fiber : Fin k → Finset (Fin n → Bool) := fun i =>
    Finset.univ.filter fun r : Fin n → Bool => innerProdMod2 r x = u i ∧ innerProdMod2 r y = v i
  have hpi : (Finset.univ.filter fun H : Fin k → (Fin n → Bool) =>
      f2LinearHash H x = u ∧ f2LinearHash H y = v) = Fintype.piFinset fiber := by
    ext H
    simp [fiber, f2LinearHash, Fintype.mem_piFinset, funext_iff, forall_and]
  rw [hpi, Fintype.card_piFinset]
  have hpow4 : (2 ^ k) ^ 2 = ∏ _i : Fin k, (4 : ℕ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hpow4, ← Finset.prod_mul_distrib]
  have hprod : (∏ i : Fin k, 4 * (fiber i).card) = ∏ _i : Fin k, 2 ^ n :=
    Finset.prod_congr rfl fun i _ => card_innerProd_pair_eq hx hy hxy (u i) (v i)
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [Fintype.card_bool, Fintype.card_fin]

/-- **Exact Uniform Marginal of Affine `𝔽₂`-Linear Hashes (`f2AffineHash`):**
For EVERY `x ∈ {0, 1}^n` (including `0`) and every `u ∈ {0, 1}^k`, `h_{H, b}(x) = u` holds for
exactly `1 / 2^k` of all seeds `(H, b)`. -/
theorem f2AffineHash_uniform_marginal {n k : ℕ} (x : Fin n → Bool) (u : Fin k → Bool) :
    2 ^ k * (Finset.univ.filter fun Hb : (Fin k → (Fin n → Bool)) × (Fin k → Bool) =>
      f2AffineHash Hb x = u).card =
      Fintype.card ((Fin k → (Fin n → Bool)) × (Fin k → Bool)) := by
  have hcard : (Finset.univ.filter fun Hb : (Fin k → (Fin n → Bool)) × (Fin k → Bool) =>
      f2AffineHash Hb x = u).card = Fintype.card (Fin k → (Fin n → Bool)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun Hb _ => Hb.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · rintro ⟨H₁, b₁⟩ h1 ⟨H₂, b₂⟩ h2 hH
      dsimp only at hH
      subst hH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      unfold f2AffineHash at h1 h2
      dsimp only at h1 h2
      have hb : b₁ = b₂ := by
        rw [vecXor_comm (f2LinearHash H₁ x) b₁] at h1
        rw [vecXor_comm (f2LinearHash H₁ x) b₂] at h2
        exact (vecXor_involutive_right (f2LinearHash H₁ x)).injective (h1.trans h2.symm)
      subst hb; rfl
    · intro H _
      refine ⟨(H, vecXor (f2LinearHash H x) u), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold f2AffineHash
      dsimp only
      rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]
  rw [hcard, Fintype.card_prod]
  simp [Fintype.card_bool, Fintype.card_fin, mul_comm]

/-- **Exact Pairwise Independence of Affine `𝔽₂`-Linear Hashes (`f2AffineHash`):**
For EVERY `x ≠ y` in `{0, 1}^n` (including `x = 0` or `y = 0`) and EVERY `u, v ∈ {0, 1}^k`,
`(f2AffineHash (H, b) x, f2AffineHash (H, b) y)` is exactly uniform on `({0, 1}^k)²`. -/
theorem f2AffineHash_pairwise_indep {n k : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y)
    (u v : Fin k → Bool) :
    (2 ^ k) ^ 2 * (Finset.univ.filter fun Hb : (Fin k → (Fin n → Bool)) × (Fin k → Bool) =>
      f2AffineHash Hb x = u ∧ f2AffineHash Hb y = v).card =
      Fintype.card ((Fin k → (Fin n → Bool)) × (Fin k → Bool)) := by
  let z : Fin n → Bool := vecXor x y
  have hz : z ≠ fun _ => false := fun h => hxy ((vecXor_eq_zero_iff x y).mp h)
  let w : Fin k → Bool := vecXor u v
  have hH_eq :
      (Finset.univ.filter fun Hb : (Fin k → (Fin n → Bool)) × (Fin k → Bool) =>
        f2AffineHash Hb x = u ∧ f2AffineHash Hb y = v).card =
      (Finset.univ.filter fun H : Fin k → (Fin n → Bool) => f2LinearHash H z = w).card := by
    refine Finset.card_bij (fun Hb _ => Hb.1) ?_ ?_ ?_
    · rintro ⟨H, b⟩ hHb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hHb ⊢
      unfold f2AffineHash at hHb
      dsimp only at hHb
      funext i
      have hx_i := congrFun hHb.1 i
      have hy_i := congrFun hHb.2 i
      have hlin : innerProdMod2 (H i) z = xor (innerProdMod2 (H i) x) (innerProdMod2 (H i) y) :=
        innerProdMod2_xor_right (H i) x y
      change innerProdMod2 (H i) z = xor (u i) (v i)
      rw [hlin]
      simp only [f2LinearHash, vecXor] at hx_i hy_i
      rw [← hx_i, ← hy_i]
      cases innerProdMod2 (H i) x <;> cases innerProdMod2 (H i) y <;> cases b i <;> rfl
    · rintro ⟨H₁, b₁⟩ h1 ⟨H₂, b₂⟩ h2 hH
      dsimp only at hH
      subst hH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      unfold f2AffineHash at h1 h2
      dsimp only at h1 h2
      have hb : b₁ = b₂ := by
        have h1' := h1.1
        have h2' := h2.1
        rw [vecXor_comm (f2LinearHash H₁ x) b₁] at h1'
        rw [vecXor_comm (f2LinearHash H₁ x) b₂] at h2'
        exact (vecXor_involutive_right (f2LinearHash H₁ x)).injective (h1'.trans h2'.symm)
      subst hb; rfl
    · intro H hH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
      refine ⟨(H, vecXor (f2LinearHash H x) u), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold f2AffineHash
      dsimp only
      refine ⟨by rw [← vecXor_assoc, vecXor_self, vecXor_zero_left], ?_⟩
      funext i
      have hzi : innerProdMod2 (H i) z = xor (u i) (v i) := congrFun hH i
      have hlin : innerProdMod2 (H i) z = xor (innerProdMod2 (H i) x) (innerProdMod2 (H i) y) :=
        innerProdMod2_xor_right (H i) x y
      rw [hlin] at hzi
      change xor (innerProdMod2 (H i) y) (xor (innerProdMod2 (H i) x) (u i)) = v i
      cases hx_i : innerProdMod2 (H i) x <;> cases hy_i : innerProdMod2 (H i) y <;>
        cases hu_i : u i <;> cases hv_i : v i <;> simp_all
  rw [hH_eq]
  let fiber : Fin k → Finset (Fin n → Bool) := fun i =>
    Finset.univ.filter fun r : Fin n → Bool => innerProdMod2 r z = w i
  have hpi : (Finset.univ.filter fun H : Fin k → (Fin n → Bool) => f2LinearHash H z = w) =
      Fintype.piFinset fiber := by
    ext H
    simp [fiber, f2LinearHash, Fintype.mem_piFinset, funext_iff]
  rw [hpi, Fintype.card_piFinset]
  have h2k : 2 ^ k * ∏ i : Fin k, (fiber i).card = Fintype.card (Fin k → (Fin n → Bool)) := by
    have hpow2 : (2 : ℕ) ^ k = ∏ _i : Fin k, (2 : ℕ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow2, ← Finset.prod_mul_distrib]
    have hprod : (∏ i : Fin k, 2 * (fiber i).card) = ∏ _i : Fin k, 2 ^ n :=
      Finset.prod_congr rfl fun i _ => card_innerProd_eq_of_ne_zero hz (w i)
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp [Fintype.card_bool, Fintype.card_fin]
  calc (2 ^ k) ^ 2 * ∏ i : Fin k, (fiber i).card
      = 2 ^ k * (2 ^ k * ∏ i : Fin k, (fiber i).card) := by ring
    _ = 2 ^ k * Fintype.card (Fin k → (Fin n → Bool)) := by rw [h2k]
    _ = Fintype.card ((Fin k → (Fin n → Bool)) × (Fin k → Bool)) := by
          rw [Fintype.card_prod]
          simp [Fintype.card_bool, Fintype.card_fin, mul_comm]

/-- Set of affine hashes `(H, b)` isolating `S ⊆ {0, 1}^n` to a unique witness
`|{x ∈ S : h_H(x) = b}| = 1`. -/
def isolatingHashes {n : ℕ} (S : Finset (Fin n → Bool)) (k : ℕ) :
    Finset ((Fin k → (Fin n → Bool)) × (Fin k → Bool)) :=
  Finset.univ.filter fun Hb => (S.filter fun x => f2LinearHash Hb.1 x = Hb.2).card = 1

private theorem f2LinearHash_eq_iff_affine_zero {n k : ℕ}
    (Hb : (Fin k → (Fin n → Bool)) × (Fin k → Bool)) (x : Fin n → Bool) :
    f2LinearHash Hb.1 x = Hb.2 ↔ f2AffineHash Hb x = fun _ => false := by
  unfold f2AffineHash
  exact (vecXor_eq_zero_iff (f2LinearHash Hb.1 x) Hb.2).symm

/-- **Valiant–Vazirani Isolation Core (`2^k ≤ 4 · |S|` and `2 · |S| ≤ 2^k`):**
Via the exact pairwise-independent second-order inclusion-exclusion identity
`1_{N = 1} ≥ N - N(N - 1)`, at least a `1/8` fraction of random affine subspaces `h_H(x) = b`
isolate `S` to a unique witness. -/
theorem valiant_vazirani_isolation_core {n k : ℕ} (S : Finset (Fin n → Bool))
    (hlo : 2 ^ k ≤ 4 * S.card) (hhi : 2 * S.card ≤ 2 ^ k) :
    Fintype.card ((Fin k → (Fin n → Bool)) × (Fin k → Bool)) ≤
      8 * (isolatingHashes S k).card := by
  let Ω := (Fin k → (Fin n → Bool)) × (Fin k → Bool)
  let N : Ω → ℕ := fun Hb => (S.filter fun x => f2AffineHash Hb x = fun _ => false).card
  have hiso_eq : (isolatingHashes S k).card = (Finset.univ.filter fun Hb : Ω => N Hb = 1).card := by
    congr 1
    ext Hb
    simp only [isolatingHashes, N, Finset.mem_filter, Finset.mem_univ, true_and]
    have hfilt : (S.filter fun x => f2LinearHash Hb.1 x = Hb.2) =
        (S.filter fun x => f2AffineHash Hb x = fun _ => false) :=
      Finset.filter_congr fun x _ => f2LinearHash_eq_iff_affine_zero Hb x
    rw [hfilt]
  rw [hiso_eq]
  have hpointwise : ∀ m : ℕ, (m : ℤ) - (m : ℤ) * ((m : ℤ) - 1) ≤ if m = 1 then 1 else 0 := by
    intro m
    rcases m with _ | _ | m
    · norm_num
    · norm_num
    · have hne : m + 2 ≠ 1 := by omega
      simp only [hne, ↓reduceIte]
      push_cast
      nlinarith
  have hsum_N : 2 ^ k * (∑ Hb : Ω, N Hb) = S.card * Fintype.card Ω := by
    have hswap : (∑ Hb : Ω, N Hb) =
        ∑ x ∈ S, (Finset.univ.filter fun Hb : Ω => f2AffineHash Hb x = fun _ => false).card := by
      simp_rw [N, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ x ∈ S,
        2 ^ k * (Finset.univ.filter fun Hb : Ω => f2AffineHash Hb x = fun _ => false).card =
          Fintype.card Ω := fun x _ => f2AffineHash_uniform_marginal x (fun _ => false)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hsum_N2 :
      (2 ^ k) ^ 2 * (∑ Hb : Ω, (N Hb * (N Hb - 1))) =
        S.offDiag.card * Fintype.card Ω := by
    have hoff : ∀ Hb : Ω,
        N Hb * (N Hb - 1) =
          (S.offDiag.filter fun p =>
            f2AffineHash Hb p.1 = (fun _ => false) ∧ f2AffineHash Hb p.2 = (fun _ => false)).card := by
      intro Hb
      let A := S.filter fun x => f2AffineHash Hb x = fun _ => false
      have hcard : A.card * (A.card - 1) = A.offDiag.card := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      have hfilt : A.offDiag = S.offDiag.filter fun p =>
          f2AffineHash Hb p.1 = (fun _ => false) ∧ f2AffineHash Hb p.2 = (fun _ => false) := by
        ext ⟨x, y⟩
        simp [A, Finset.mem_offDiag]
        tauto
      rw [← hfilt]
      exact hcard
    simp_rw [hoff]
    have hswap :
        (∑ Hb : Ω, (S.offDiag.filter fun p =>
            f2AffineHash Hb p.1 = (fun _ => false) ∧ f2AffineHash Hb p.2 = (fun _ => false)).card) =
          ∑ p ∈ S.offDiag, (Finset.univ.filter fun Hb : Ω =>
            f2AffineHash Hb p.1 = (fun _ => false) ∧ f2AffineHash Hb p.2 = (fun _ => false)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ p ∈ S.offDiag,
        (2 ^ k) ^ 2 * (Finset.univ.filter fun Hb : Ω =>
            f2AffineHash Hb p.1 = (fun _ => false) ∧ f2AffineHash Hb p.2 = (fun _ => false)).card =
          Fintype.card Ω := fun p hp =>
      f2AffineHash_pairwise_indep (Finset.mem_offDiag.mp hp).2.2 (fun _ => false) (fun _ => false)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hbonf_z :
      ∑ Hb : Ω, ((N Hb : ℤ) - (N Hb : ℤ) * ((N Hb : ℤ) - 1)) ≤
        ((Finset.univ.filter fun Hb : Ω => N Hb = 1).card : ℤ) := by
    calc ∑ Hb : Ω, ((N Hb : ℤ) - (N Hb : ℤ) * ((N Hb : ℤ) - 1))
        ≤ ∑ Hb : Ω, (if N Hb = 1 then (1 : ℤ) else 0) :=
            Finset.sum_le_sum fun Hb _ => hpointwise (N Hb)
      _ = ((Finset.univ.filter fun Hb : Ω => N Hb = 1).card : ℤ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_one]
  have hcast_prod : ∀ m : ℕ, ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    intro m
    cases m with
    | zero => simp
    | succ m => push_cast; ring
  have hsum_N_z : ((2 ^ k : ℕ) : ℤ) * (∑ Hb : Ω, (N Hb : ℤ)) =
      (S.card : ℤ) * (Fintype.card Ω : ℤ) := by
    exact_mod_cast hsum_N
  have hsum_N2_z : (((2 ^ k) ^ 2 : ℕ) : ℤ) * (∑ Hb : Ω, (N Hb : ℤ) * ((N Hb : ℤ) - 1)) =
      ((S.card * S.card - S.card : ℕ) : ℤ) * (Fintype.card Ω : ℤ) := by
    have h1 : (((2 ^ k) ^ 2 : ℕ) : ℤ) * (∑ Hb : Ω, ((N Hb * (N Hb - 1) : ℕ) : ℤ)) =
        (S.offDiag.card : ℤ) * (Fintype.card Ω : ℤ) := by exact_mod_cast hsum_N2
    simp_rw [hcast_prod] at h1
    rwa [Finset.offDiag_card] at h1
  have hS_sq_le : ((S.card * S.card - S.card : ℕ) : ℤ) ≤ (S.card : ℤ) * (S.card : ℤ) := by
    exact_mod_cast Nat.sub_le (S.card * S.card) S.card
  set K : ℤ := ((2 ^ k : ℕ) : ℤ)
  set s : ℤ := (S.card : ℤ)
  set W : ℤ := (Fintype.card Ω : ℤ)
  set U : ℤ := ((Finset.univ.filter fun Hb : Ω => N Hb = 1).card : ℤ)
  have hK2 : (((2 ^ k) ^ 2 : ℕ) : ℤ) = K ^ 2 := by push_cast [K]; rfl
  have hmain_z : (s * K - s * s) * W ≤ K ^ 2 * U := by
    have h1 : K ^ 2 * ∑ Hb : Ω, ((N Hb : ℤ) - (N Hb : ℤ) * ((N Hb : ℤ) - 1)) ≤ K ^ 2 * U :=
      mul_le_mul_of_nonneg_left hbonf_z (sq_nonneg K)
    rw [Finset.sum_sub_distrib, mul_sub] at h1
    have hterm1 : K ^ 2 * ∑ Hb : Ω, (N Hb : ℤ) = s * K * W := by
      calc K ^ 2 * ∑ Hb : Ω, (N Hb : ℤ)
          = K * (K * ∑ Hb : Ω, (N Hb : ℤ)) := by ring
        _ = K * (s * W) := by rw [hsum_N_z]
        _ = s * K * W := by ring
    have hterm2 : K ^ 2 * ∑ Hb : Ω, (N Hb : ℤ) * ((N Hb : ℤ) - 1) =
        ((S.card * S.card - S.card : ℕ) : ℤ) * W := by
      rw [← hK2]; exact hsum_N2_z
    rw [hterm1, hterm2] at h1
    have hW_nonneg : 0 ≤ W := Nat.cast_nonneg _
    have hle : ((S.card * S.card - S.card : ℕ) : ℤ) * W ≤ (s * s) * W :=
      mul_le_mul_of_nonneg_right hS_sq_le hW_nonneg
    linarith
  have hlo_z : K ≤ 4 * s := by dsimp only [K, s]; exact_mod_cast hlo
  have hhi_z : 2 * s ≤ K := by dsimp only [K, s]; exact_mod_cast hhi
  have h8 : K ^ 2 ≤ 8 * (s * K - s * s) := by
    have hfactor : 8 * (s * K - s * s) = (4 * s) * (2 * (K - s)) := by ring
    have hK_nonneg : 0 ≤ K := Nat.cast_nonneg _
    have hsub : K ≤ 2 * (K - s) := by linarith
    rw [hfactor]
    nlinarith
  have hW_nonneg : 0 ≤ W := Nat.cast_nonneg _
  have hK2_pos : 0 < K ^ 2 := by
    have hK_pos : 0 < K := by dsimp only [K]; exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
    positivity
  have hfinal_z : K ^ 2 * W ≤ K ^ 2 * (8 * U) := by
    calc K ^ 2 * W
        ≤ (8 * (s * K - s * s)) * W := mul_le_mul_of_nonneg_right h8 hW_nonneg
      _ = 8 * ((s * K - s * s) * W) := by ring
      _ ≤ 8 * (K ^ 2 * U) := mul_le_mul_of_nonneg_left hmain_z (by norm_num)
      _ = K ^ 2 * (8 * U) := by ring
  have hW_le_8U : W ≤ 8 * U := le_of_mul_le_mul_left hfinal_z hK2_pos
  dsimp only [W, U] at hW_le_8U
  exact_mod_cast hW_le_8U

/-- **Valiant–Vazirani Unique-Witness Isolation Lemma:**
For ANY nonempty subset `S ⊆ {0, 1}^n` with either:
- `k ≥ 2` and `2^(k - 2) ≤ |S| ≤ 2^(k - 1)`, OR
- `k = 0` and `|S| = 1`,
at least a `1/8` fraction of affine `𝔽₂`-linear hashes `(H, b)` isolate `S` to a unique witness
(`|{x ∈ S : h_H(x) = b}| = 1`). -/
theorem valiant_vazirani_isolation {n k : ℕ} (S : Finset (Fin n → Bool))
    (hS : (2 ≤ k ∧ 2 ^ (k - 2) ≤ S.card ∧ S.card ≤ 2 ^ (k - 1)) ∨ (k = 0 ∧ S.card = 1)) :
    Fintype.card ((Fin k → (Fin n → Bool)) × (Fin k → Bool)) ≤
      8 * (isolatingHashes S k).card := by
  rcases hS with ⟨hk2, hlo, hhi⟩ | ⟨rfl, hcard1⟩
  · apply valiant_vazirani_isolation_core S
    · have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
        have hk : k = (k - 2) + 2 := by omega
        conv_lhs => rw [hk, pow_add]
        ring
      rw [hpow]
      exact Nat.mul_le_mul_left 4 hlo
    · have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have hk : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk, pow_add]
        ring
      rw [hpow]
      exact Nat.mul_le_mul_left 2 hhi
  · have hall : isolatingHashes S 0 = Finset.univ := by
      ext Hb
      simp only [isolatingHashes, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hfilt : (S.filter fun x => f2LinearHash Hb.1 x = Hb.2) = S := by
        rw [Finset.filter_eq_self]
        intro x _
        funext i
        exact i.elim0
      rw [hfilt, hcard1]
    rw [hall, Finset.card_univ]
    omega

/-- Real-valued probability that a uniform affine hash `(H, b)` of dimension `k` isolates `S`. -/
noncomputable def isolationProb {n : ℕ} (S : Finset (Fin n → Bool)) (k : ℕ) : ℝ :=
  ((isolatingHashes S k).card : ℝ) /
    (Fintype.card ((Fin k → (Fin n → Bool)) × (Fin k → Bool)) : ℝ)

theorem isolationProb_nonneg {n : ℕ} (S : Finset (Fin n → Bool)) (k : ℕ) :
    0 ≤ isolationProb S k := by
  unfold isolationProb
  positivity

/-- **Valiant–Vazirani Uniform-`k` Isolation Corollary:**
For ANY nonempty subset `S ⊆ {0, 1}^n`, choosing `k ∈ {0, ..., n + 1}` uniformly at random and
then a uniform affine `𝔽₂`-linear hash `(H, b)` of dimension `k` isolates `S` to a unique witness
with probability at least `1 / (8 * (n + 2))`. -/
theorem valiant_vazirani_random_k_isolation {n : ℕ} (S : Finset (Fin n → Bool))
    (hS : S.Nonempty) :
    (1 : ℝ) / (8 * (n + 2 : ℝ)) ≤
      (∑ k : Fin (n + 2), isolationProb S k.val) / (n + 2 : ℝ) := by
  have hs_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hs_le : S.card ≤ 2 ^ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ S
      _ = 2 ^ n := by simp [Fintype.card_bool, Fintype.card_fin]
  have hex_k : ∃ k : Fin (n + 2), 2 ^ k.val ≤ 4 * S.card ∧ 2 * S.card ≤ 2 ^ k.val := by
    by_cases hfull : S.card = 2 ^ n
    · refine ⟨⟨n + 1, by omega⟩, ?_, ?_⟩
      · rw [hfull, pow_succ']; omega
      · rw [hfull, pow_succ']
    · have hs_lt : S.card < 2 ^ n := lt_of_le_of_ne hs_le hfull
      let m := Nat.log 2 S.card
      have hm_lt : m < n := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hs_lt
      refine ⟨⟨m + 2, by omega⟩, ?_, ?_⟩
      · have hle : 2 ^ m ≤ S.card := Nat.pow_log_le_self 2 (by omega)
        calc 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
          _ ≤ 4 * S.card := Nat.mul_le_mul_left 4 hle
      · have hlt : S.card < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) S.card
        calc 2 * S.card ≤ 2 * 2 ^ (m + 1) := Nat.mul_le_mul_left 2 (le_of_lt hlt)
          _ = 2 ^ (m + 2) := (pow_succ' 2 (m + 1)).symm
  obtain ⟨kStar, hlo, hhi⟩ := hex_k
  have hcore := valiant_vazirani_isolation_core S hlo hhi
  have hprob_kStar : (1 : ℝ) / 8 ≤ isolationProb S kStar.val := by
    unfold isolationProb
    have hpos : (0 : ℝ) <
        (Fintype.card ((Fin kStar.val → (Fin n → Bool)) × (Fin kStar.val → Bool)) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [div_le_div_iff₀ (by norm_num) hpos]
    have hcore_r :
        (Fintype.card ((Fin kStar.val → (Fin n → Bool)) × (Fin kStar.val → Bool)) : ℝ) ≤
          8 * ((isolatingHashes S kStar.val).card : ℝ) := by exact_mod_cast hcore
    linarith
  have hsum_ge : (1 : ℝ) / 8 ≤ ∑ k : Fin (n + 2), isolationProb S k.val :=
    hprob_kStar.trans (Finset.single_le_sum (fun k _ => isolationProb_nonneg S k.val)
      (Finset.mem_univ kStar))
  have hn2_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  calc (1 : ℝ) / (8 * (n + 2 : ℝ))
      = ((1 : ℝ) / 8) / (n + 2 : ℝ) := by rw [div_div]
    _ ≤ (∑ k : Fin (n + 2), isolationProb S k.val) / (n + 2 : ℝ) :=
        div_le_div_of_nonneg_right hsum_ge (le_of_lt hn2_pos)

/-! ## Section 4 — Arthur–Merlin (`AM` / `coAM`), `NP ∩ coNP` & `Secp256k1` Non-DLEQ Protocol -/

noncomputable section AMFramework

/-- A 2-round public-coin Arthur–Merlin (`AM`) protocol for a language `L : Stmt → Prop`.
Arthur samples uniform public coin `e : Coin`, Merlin sends proof `z : Proof`, and Arthur accepts
deterministically iff `verify x e z = true`. -/
structure AMProtocol (Stmt Coin Proof : Type) [Fintype Coin] [Nonempty Coin] where
  L : Stmt → Prop
  verify : Stmt → Coin → Proof → Bool

/-- Acceptance probability of a fixed Merlin strategy `prover : Coin → Proof` on statement `x`. -/
def AMProtocol.proverAcceptProb {Stmt Coin Proof : Type} [Fintype Coin] [Nonempty Coin]
    (P : AMProtocol Stmt Coin Proof) (x : Stmt) (prover : Coin → Proof) : ℝ :=
  open Classical in
  ((Finset.univ.filter fun e : Coin => P.verify x e (prover e) = true).card : ℝ) /
    (Fintype.card Coin : ℝ)

/-- Optimal Merlin acceptance probability on statement `x`: fraction of public coins `e : Coin`
admitting ANY accepting proof `z : Proof`. -/
def AMProtocol.maxAcceptProb {Stmt Coin Proof : Type} [Fintype Coin] [Nonempty Coin]
    (P : AMProtocol Stmt Coin Proof) (x : Stmt) : ℝ :=
  open Classical in
  ((Finset.univ.filter fun e : Coin => ∃ z : Proof, P.verify x e z = true).card : ℝ) /
    (Fintype.card Coin : ℝ)

theorem AMProtocol.proverAcceptProb_le_max {Stmt Coin Proof : Type} [Fintype Coin] [Nonempty Coin]
    (P : AMProtocol Stmt Coin Proof) (x : Stmt) (prover : Coin → Proof) :
    P.proverAcceptProb x prover ≤ P.maxAcceptProb x := by
  unfold AMProtocol.proverAcceptProb AMProtocol.maxAcceptProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  refine Finset.card_le_card fun e he => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact ⟨prover e, he⟩

theorem AMProtocol.proverAcceptProb_eq_one_of_forall {Stmt Coin Proof : Type}
    [Fintype Coin] [Nonempty Coin]
    (P : AMProtocol Stmt Coin Proof) (x : Stmt) (prover : Coin → Proof)
    (h : ∀ e : Coin, P.verify x e (prover e) = true) :
    P.proverAcceptProb x prover = 1 := by
  unfold AMProtocol.proverAcceptProb
  have hall : (Finset.univ.filter fun e : Coin => P.verify x e (prover e) = true) = Finset.univ := by
    ext e
    simp [h e]
  rw [hall, Finset.card_univ]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem AMProtocol.maxAcceptProb_eq_zero_of_forall {Stmt Coin Proof : Type}
    [Fintype Coin] [Nonempty Coin]
    (P : AMProtocol Stmt Coin Proof) (x : Stmt)
    (h : ∀ (e : Coin) (z : Proof), P.verify x e z ≠ true) :
    P.maxAcceptProb x = 0 := by
  classical
  unfold AMProtocol.maxAcceptProb
  have hemp : (Finset.univ.filter fun e : Coin => ∃ z : Proof, P.verify x e z = true) = ∅ := by
    ext e
    simp [h e]
  rw [hemp]
  simp

theorem AMProtocol.maxAcceptProb_le_of_subset {Stmt Coin Proof : Type}
    [Fintype Coin] [Nonempty Coin]
    (P : AMProtocol Stmt Coin Proof) (x : Stmt) (S : Finset Coin)
    (hsub : ∀ e : Coin, (∃ z : Proof, P.verify x e z = true) → e ∈ S) :
    P.maxAcceptProb x ≤ (S.card : ℝ) / (Fintype.card Coin : ℝ) := by
  unfold AMProtocol.maxAcceptProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  refine Finset.card_le_card fun e he => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact hsub e he

/-- Completeness `≥ c`: every `x ∈ L` admits a Merlin strategy accepting with probability `≥ c`. -/
def AMProtocol.HasCompleteness {Stmt Coin Proof : Type} [Fintype Coin] [Nonempty Coin]
    (P : AMProtocol Stmt Coin Proof) (c : ℝ) : Prop :=
  ∀ x : Stmt, P.L x → ∃ prover : Coin → Proof, c ≤ P.proverAcceptProb x prover

/-- Soundness `≤ s`: for every `x ∉ L`, even an unbounded Merlin succeeds with probability `≤ s`. -/
def AMProtocol.HasSoundness {Stmt Coin Proof : Type} [Fintype Coin] [Nonempty Coin]
    (P : AMProtocol Stmt Coin Proof) (s : ℝ) : Prop :=
  ∀ x : Stmt, ¬ P.L x → P.maxAcceptProb x ≤ s

/-- Standard 2-round `AM` criterion: completeness `≥ 2/3` and soundness `≤ 1/3`. -/
def AMProtocol.IsAM {Stmt Coin Proof : Type} [Fintype Coin] [Nonempty Coin]
    (P : AMProtocol Stmt Coin Proof) : Prop :=
  P.HasCompleteness (2 / 3 : ℝ) ∧ P.HasSoundness (1 / 3 : ℝ)

theorem AMProtocol.isAM_of_bounds {Stmt Coin Proof : Type} [Fintype Coin] [Nonempty Coin]
    {P : AMProtocol Stmt Coin Proof} {c s : ℝ}
    (hc : P.HasCompleteness c) (hs : P.HasSoundness s)
    (hc_ge : (2 / 3 : ℝ) ≤ c) (hs_le : s ≤ (1 / 3 : ℝ)) :
    P.IsAM := by
  refine ⟨fun x hx => ?_, fun x hx => (hs x hx).trans hs_le⟩
  obtain ⟨prover, hp⟩ := hc x hx
  exact ⟨prover, hc_ge.trans hp⟩

/-- Witness of `L ∈ AM ∩ coAM`: valid `AM` protocols for both `L` and `¬ L`. -/
structure InAMInterCoAM {Stmt CoinY ProofY CoinN ProofN : Type}
    [Fintype CoinY] [Nonempty CoinY] [Fintype CoinN] [Nonempty CoinN]
    (L : Stmt → Prop) where
  yesProto : AMProtocol Stmt CoinY ProofY
  noProto : AMProtocol Stmt CoinN ProofN
  yes_lang : yesProto.L = L
  no_lang : noProto.L = fun x => ¬ L x
  yes_am : yesProto.IsAM
  no_am : noProto.IsAM

/-- Deterministic `NP` witness verifier for a language `L : Stmt → Prop`. -/
structure NPVerifier (Stmt Wit : Type) where
  L : Stmt → Prop
  verify : Stmt → Wit → Bool
  sound_complete : ∀ x : Stmt, L x ↔ ∃ w : Wit, verify x w = true

/-- Witness of `L ∈ NP ∩ coNP`: deterministic verifiers for both `L` and `¬ L`. -/
structure InNPInterCoNP (Stmt WitY WitN : Type) (L : Stmt → Prop) where
  yesVerifier : NPVerifier Stmt WitY
  noVerifier : NPVerifier Stmt WitN
  yes_lang : yesVerifier.L = L
  no_lang : noVerifier.L = fun x => ¬ L x

/-- Every `NP` language trivially gives a 2-round `AMProtocol` with completeness `1`, soundness `0`. -/
def NPVerifier.toAM {Stmt Wit : Type} (V : NPVerifier Stmt Wit) :
    AMProtocol Stmt Unit Wit where
  L := V.L
  verify x _ w := V.verify x w

theorem NPVerifier.toAM_complete_sound {Stmt Wit : Type} (V : NPVerifier Stmt Wit) :
    V.toAM.HasCompleteness 1 ∧ V.toAM.HasSoundness 0 ∧ V.toAM.IsAM := by
  have hc : V.toAM.HasCompleteness 1 := by
    intro x hx
    obtain ⟨w, hw⟩ := (V.sound_complete x).mp hx
    refine ⟨fun _ => w, ?_⟩
    classical
    unfold AMProtocol.proverAcceptProb NPVerifier.toAM
    simp [hw]
  have hs : V.toAM.HasSoundness 0 := by
    intro x hx
    classical
    unfold AMProtocol.maxAcceptProb NPVerifier.toAM
    have hemp : (Finset.univ.filter fun _ : Unit => ∃ z : Wit, V.verify x z = true) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hex
      exact hx ((V.sound_complete x).mpr hex)
    rw [hemp]
    simp
  exact ⟨hc, hs, AMProtocol.isAM_of_bounds hc hs (by norm_num) (by norm_num)⟩

/-- `NP ∩ coNP ⊆ AM ∩ coAM`. -/
def inNPInterCoNP_to_inAMInterCoAM {Stmt WitY WitN : Type} {L : Stmt → Prop}
    (h : InNPInterCoNP Stmt WitY WitN L) :
    InAMInterCoAM (CoinY := Unit) (ProofY := WitY) (CoinN := Unit) (ProofN := WitN) L where
  yesProto := h.yesVerifier.toAM
  noProto := h.noVerifier.toAM
  yes_lang := h.yes_lang
  no_lang := h.no_lang
  yes_am := h.yesVerifier.toAM_complete_sound.2.2
  no_am := h.noVerifier.toAM_complete_sound.2.2

/-! ### Bridging `ZeroKnowledgeSigmaFloor.SigmaProtocol` to `AMProtocol` -/

/-- **Direct Bridge `SigmaProtocol → AMProtocol`:**
Given any complete, `2`-special-sound `SigmaProtocol` with `|Chal| ≥ 2`, Arthur sends a public
challenge `e : Chal` and Merlin replies with `(a, e', z₁, z₂)` verifying `e' ≠ e` and accepting
transcripts `(a, e, z₁)` and `(a, e', z₂)` — using ONLY `P.verify`! -/
def sigmaProtocolToAM {Stmt Wit Comm Chal Resp : Type} [Fintype Chal] [Nonempty Chal]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp) :
    AMProtocol Stmt Chal (Comm × Chal × Resp × Resp) where
  L x := ∃ w : Wit, P.R x w
  verify x e pf := by
    classical
    exact decide (pf.2.1 ≠ e ∧ P.verify x pf.1 e pf.2.2.1 = true ∧
      P.verify x pf.1 pf.2.1 pf.2.2.2 = true)

theorem sigmaProtocolToAM_complete_sound {Stmt Wit Comm Chal Resp : Type}
    [Fintype Chal] [Nonempty Chal]
    {P : SigmaProtocol Stmt Wit Comm Chal Resp}
    {extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit}
    (hcomp : IsComplete P) (hsound : HasSpecialSoundness P extract)
    (hchal : 2 ≤ Fintype.card Chal) :
    (sigmaProtocolToAM P).HasCompleteness 1 ∧
      (sigmaProtocolToAM P).HasSoundness 0 ∧
      (sigmaProtocolToAM P).IsAM := by
  have hc : (sigmaProtocolToAM P).HasCompleteness 1 := by
    rintro x ⟨w, hR⟩
    obtain ⟨r⟩ := P.nonemptyRand
    have hex_ne : ∀ e : Chal, ∃ e' : Chal, e' ≠ e := by
      intro e
      have hlt : 1 < (Finset.univ : Finset Chal).card := by
        rw [Finset.card_univ]; omega
      obtain ⟨e₁, _, e₂, _, h12⟩ := Finset.one_lt_card.mp hlt
      by_cases h1 : e₁ = e
      · exact ⟨e₂, (by rwa [h1] at h12 : e ≠ e₂).symm⟩
      · exact ⟨e₁, h1⟩
    classical
    let prover : Chal → Comm × Chal × Resp × Resp := fun e =>
      let e' := Classical.choose (hex_ne e)
      (P.commit x w r, e', P.respond x w r e, P.respond x w r e')
    refine ⟨prover, le_of_eq (AMProtocol.proverAcceptProb_eq_one_of_forall _ x prover fun e => ?_).symm⟩
    simp only [sigmaProtocolToAM, prover, decide_eq_true_eq]
    exact ⟨Classical.choose_spec (hex_ne e), hcomp x w hR r e,
      hcomp x w hR r (Classical.choose (hex_ne e))⟩
  have hs : (sigmaProtocolToAM P).HasSoundness 0 := by
    intro x hfalse
    refine le_of_eq (AMProtocol.maxAcceptProb_eq_zero_of_forall _ x fun e z hz => ?_)
    classical
    rcases z with ⟨a, e', z₁, z₂⟩
    simp only [sigmaProtocolToAM, decide_eq_true_eq] at hz
    exact hfalse ⟨extract x a e' z₂ e z₁, hsound x a e' z₂ e z₁ hz.1 hz.2.2 hz.2.1⟩
  exact ⟨hc, hs, AMProtocol.isAM_of_bounds hc hs (by norm_num) (by norm_num)⟩

/-- **Babai Quantifier-Swap Collapse (`MAM → AM` via `k`-Fold Parallel Repetition):**
Swapping the commitment `a : Comm` after `k` parallel public challenges `es : Fin k → Chal`
produces a 2-round public-coin `AMProtocol` with completeness `1` and union-bound soundness
`≤ |Comm| / |Chal|^k`! -/
def babaiParallelSigmaToAM {Stmt Wit Comm Chal Resp : Type} [Fintype Chal] [Nonempty Chal]
    (P : SigmaProtocol Stmt Wit Comm Chal Resp) (k : ℕ) :
    AMProtocol Stmt (Fin k → Chal) (Comm × (Fin k → Resp)) where
  L x := ∃ w : Wit, P.R x w
  verify x es pf := by
    classical
    exact decide (∀ i : Fin k, P.verify x pf.1 (es i) (pf.2 i) = true)

theorem babai_MAM_to_AM {Stmt Wit Comm Chal Resp : Type}
    [Fintype Comm] [Fintype Chal] [Nonempty Chal]
    {P : SigmaProtocol Stmt Wit Comm Chal Resp}
    {extract : Stmt → Comm → Chal → Resp → Chal → Resp → Wit}
    (hcomp : IsComplete P) (hsound : HasSpecialSoundness P extract) (k : ℕ) :
    (babaiParallelSigmaToAM P k).HasCompleteness 1 ∧
      (babaiParallelSigmaToAM P k).HasSoundness
        ((Fintype.card Comm : ℝ) / ((Fintype.card Chal : ℝ) ^ k)) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro x ⟨w, hR⟩
    obtain ⟨r⟩ := P.nonemptyRand
    let prover : (Fin k → Chal) → Comm × (Fin k → Resp) :=
      fun es => (P.commit x w r, fun i => P.respond x w r (es i))
    refine ⟨prover, le_of_eq (AMProtocol.proverAcceptProb_eq_one_of_forall _ x prover fun es => ?_).symm⟩
    simp only [babaiParallelSigmaToAM, prover, decide_eq_true_eq]
    exact fun i => hcomp x w hR r (es i)
  · intro x hfalse
    let badFor : Comm → Finset (Fin k → Chal) := fun a =>
      Fintype.piFinset fun _ : Fin k => acceptingChallenges P x a
    have hprob := AMProtocol.maxAcceptProb_le_of_subset (babaiParallelSigmaToAM P k) x
      (Finset.univ.biUnion badFor) (fun es hes => by
        rcases hes with ⟨⟨a, zs⟩, hacc⟩
        simp only [babaiParallelSigmaToAM, decide_eq_true_eq] at hacc
        rw [Finset.mem_biUnion]
        refine ⟨a, Finset.mem_univ a, ?_⟩
        simp only [badFor, Fintype.mem_piFinset, acceptingChallenges, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact fun i => ⟨zs i, hacc i⟩)
    have hcard_le : (Finset.univ.biUnion badFor).card ≤ Fintype.card Comm := by
      calc (Finset.univ.biUnion badFor).card
          ≤ ∑ a : Comm, (badFor a).card := Finset.card_biUnion_le
        _ ≤ ∑ _a : Comm, 1 := Finset.sum_le_sum fun a _ => by
              rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              have hle1 := sigma_false_stmt_at_most_one_challenge hsound hfalse a
              calc (acceptingChallenges P x a).card ^ k ≤ 1 ^ k := Nat.pow_le_pow_left hle1 k
                _ = 1 := one_pow k
        _ = Fintype.card Comm := by simp
    have hden : (Fintype.card (Fin k → Chal) : ℝ) = (Fintype.card Chal : ℝ) ^ k := by
      simp [Fintype.card_fin]
    rw [hden] at hprob
    exact hprob.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity))

/-! ### Concrete `Secp256k1` Membership in `NP ∩ coNP` -/

/-- The `j`-th bit of the unique discrete logarithm `k : ZMod n` of `Q ∈ Secp256k1.Subgroup`. -/
def secp256k1DlogBit (Q : Secp256k1.Subgroup) (j : Fin 256) : Bool :=
  (Secp256k1.scalarEquiv.symm Q).val.testBit j.val

/-- Decision language for the `j`-th discrete-log bit on `Secp256k1.Subgroup`. -/
def secp256k1DlogBitLang (stmt : Secp256k1.Subgroup × Fin 256) : Prop :=
  secp256k1DlogBit stmt.1 stmt.2 = true

/-- **Concrete `Secp256k1` Discrete-Log Bit in `NP ∩ coNP`:**
Because `x ↦ x • gen` is bijective (`Secp256k1.smul_gen_bijective`), the EXACT SAME scalar witness
`k : ZMod n` certifies BOTH `secp256k1DlogBit Q j = true` (`NP`) AND `secp256k1DlogBit Q j = false`
(`coNP`)! -/
def secp256k1_dlogBit_in_NP_inter_coNP :
    InNPInterCoNP (Secp256k1.Subgroup × Fin 256) (ZMod Secp256k1.n) (ZMod Secp256k1.n)
      secp256k1DlogBitLang where
  yesVerifier :=
    { L := secp256k1DlogBitLang
      verify := fun stmt k => by
        classical
        exact decide (k • gen = stmt.1 ∧ k.val.testBit stmt.2.val = true)
      sound_complete := by
        rintro ⟨Q, j⟩
        classical
        simp only [secp256k1DlogBitLang, secp256k1DlogBit, decide_eq_true_eq]
        constructor
        · intro hbit
          exact ⟨Secp256k1.scalarEquiv.symm Q, Secp256k1.scalarEquiv.apply_symm_apply Q, hbit⟩
        · rintro ⟨k, hk, hbit⟩
          have heq : k = Secp256k1.scalarEquiv.symm Q :=
            Secp256k1.smul_gen_bijective.1 (hk.trans (Secp256k1.scalarEquiv.apply_symm_apply Q).symm)
          rwa [← heq] }
  noVerifier :=
    { L := fun stmt => ¬ secp256k1DlogBitLang stmt
      verify := fun stmt k => by
        classical
        exact decide (k • gen = stmt.1 ∧ k.val.testBit stmt.2.val = false)
      sound_complete := by
        rintro ⟨Q, j⟩
        classical
        simp only [secp256k1DlogBitLang, secp256k1DlogBit, decide_eq_true_eq, Bool.not_eq_true]
        constructor
        · intro hbit
          exact ⟨Secp256k1.scalarEquiv.symm Q, Secp256k1.scalarEquiv.apply_symm_apply Q, hbit⟩
        · rintro ⟨k, hk, hbit⟩
          have heq : k = Secp256k1.scalarEquiv.symm Q :=
            Secp256k1.smul_gen_bijective.1 (hk.trans (Secp256k1.scalarEquiv.apply_symm_apply Q).symm)
          rwa [← heq] }
  yes_lang := rfl
  no_lang := rfl

/-- Decision language for Diffie–Hellman / DLEQ tuples `(G₁, H₁, G₂, H₂)` on `Secp256k1.Subgroup`. -/
def secp256k1DLEQLang (stmt : DLEQStmt) : Prop :=
  ∃ k : ZMod Secp256k1.n, dleqRel stmt k

/-- **Concrete `Secp256k1` DLEQ in `NP ∩ coNP` (Unrestricted across ALL `DLEQStmt`):**
On any non-degenerate tuple (`G₁ ≠ 0`), the unique scalar `k` with `k • G₁ = H₁` certifies BOTH
`DLEQ` (`k • G₂ = H₂`) and `Non-DLEQ` (`k • G₂ ≠ H₂`); degenerate `G₁ = 0` / `G₂ = 0` cases are
checked directly in `O(1)`. -/
def secp256k1_dleq_in_NP_inter_coNP :
    InNPInterCoNP DLEQStmt (ZMod Secp256k1.n) (ZMod Secp256k1.n) secp256k1DLEQLang where
  yesVerifier :=
    { L := secp256k1DLEQLang
      verify := fun stmt k => by
        classical
        exact decide (k • stmt.1 = stmt.2.1 ∧ k • stmt.2.2.1 = stmt.2.2.2)
      sound_complete := by
        intro stmt
        classical
        simp [secp256k1DLEQLang, dleqRel] }
  noVerifier :=
    { L := fun stmt => ¬ secp256k1DLEQLang stmt
      verify := fun stmt k => by
        classical
        exact decide ((stmt.1 = 0 ∧ stmt.2.1 ≠ 0) ∨ (stmt.2.2.1 = 0 ∧ stmt.2.2.2 ≠ 0) ∨
          (stmt.1 ≠ 0 ∧ k • stmt.1 = stmt.2.1 ∧ k • stmt.2.2.1 ≠ stmt.2.2.2))
      sound_complete := by
        rintro ⟨G₁, H₁, G₂, H₂⟩
        classical
        simp only [secp256k1DLEQLang, dleqRel, decide_eq_true_eq]
        constructor
        · intro hno
          by_cases hG₁ : G₁ = 0
          · by_cases hH₁ : H₁ = 0
            · by_cases hG₂ : G₂ = 0
              · by_cases hH₂ : H₂ = 0
                · exfalso
                  exact hno ⟨0, by simp [hG₁, hH₁, hG₂, hH₂]⟩
                · exact ⟨0, Or.inr (Or.inl ⟨hG₂, hH₂⟩)⟩
              · exfalso
                obtain ⟨k, hk⟩ := (subgroup_smul_bijective_of_ne_zero hG₂).2 H₂
                exact hno ⟨k, by simp [hG₁, hH₁], hk⟩
            · exact ⟨0, Or.inl ⟨hG₁, hH₁⟩⟩
          · obtain ⟨k, hk⟩ := (subgroup_smul_bijective_of_ne_zero hG₁).2 H₁
            refine ⟨k, Or.inr (Or.inr ⟨hG₁, hk, fun hk2 => hno ⟨k, hk, hk2⟩⟩)⟩
        · rintro ⟨k, ⟨hG₁, hH₁⟩ | ⟨hG₂, hH₂⟩ | ⟨hG₁, hk₁, hk₂⟩⟩ ⟨k', hk'₁, hk'₂⟩
          · rw [hG₁, smul_zero] at hk'₁; exact hH₁ hk'₁.symm
          · rw [hG₂, smul_zero] at hk'₂; exact hH₂ hk'₂.symm
          · have heq : k' = k := (subgroup_smul_bijective_of_ne_zero hG₁).1 (hk'₁.trans hk₁.symm)
            subst heq
            exact hk₂ hk'₂ }
  yes_lang := rfl
  no_lang := rfl

/-- Clean non-degenerate (`G₁ ≠ 0`) same-witness characterization: the unique `k` with `k • G₁ = H₁`
simultaneously decides `DLEQ` (`k • G₂ = H₂`) and `Non-DLEQ` (`k • G₂ ≠ H₂`). -/
theorem secp256k1_dleq_same_witness_of_ne_zero {G₁ H₁ G₂ H₂ : Secp256k1.Subgroup} (hG₁ : G₁ ≠ 0) :
    (secp256k1DLEQLang (G₁, H₁, G₂, H₂) ↔
      ∃ k : ZMod Secp256k1.n, k • G₁ = H₁ ∧ k • G₂ = H₂) ∧
    (¬ secp256k1DLEQLang (G₁, H₁, G₂, H₂) ↔
      ∃ k : ZMod Secp256k1.n, k • G₁ = H₁ ∧ k • G₂ ≠ H₂) := by
  refine ⟨Iff.rfl, ?_⟩
  constructor
  · intro hno
    obtain ⟨k, hk⟩ := (subgroup_smul_bijective_of_ne_zero hG₁).2 H₁
    exact ⟨k, hk, fun hk₂ => hno ⟨k, hk, hk₂⟩⟩
  · rintro ⟨k, hk₁, hk₂⟩ ⟨k', hk'₁, hk'₂⟩
    have heq : k' = k := (subgroup_smul_bijective_of_ne_zero hG₁).1 (hk'₁.trans hk₁.symm)
    subst heq
    exact hk₂ hk'₂

/-! ### Concrete Public-Coin Non-DLEQ `AM` Protocol & `DLEQ ∈ AM ∩ coAM` on `Secp256k1` -/

/-- Linear combination map `Φ_stmt(r, s) = (r • G₁ + s • H₁, r • G₂ + s • H₂)` underlying the
classic Non-DLEQ interactive proof on `Secp256k1.Subgroup`. -/
def nonDLEQMap (stmt : DLEQStmt) (rs : ZMod Secp256k1.n × ZMod Secp256k1.n) :
    Secp256k1.Subgroup × Secp256k1.Subgroup :=
  (rs.1 • stmt.1 + rs.2 • stmt.2.1, rs.1 • stmt.2.2.1 + rs.2 • stmt.2.2.2)

/-- Determinant `g₁ * h₂ - h₁ * g₂` of a `DLEQStmt` in the `gen` basis of `Secp256k1.Subgroup`. -/
def dleqDet (stmt : DLEQStmt) : ZMod Secp256k1.n :=
  let g₁ := Secp256k1.scalarEquiv.symm stmt.1
  let h₁ := Secp256k1.scalarEquiv.symm stmt.2.1
  let g₂ := Secp256k1.scalarEquiv.symm stmt.2.2.1
  let h₂ := Secp256k1.scalarEquiv.symm stmt.2.2.2
  g₁ * h₂ - h₁ * g₂

theorem dleqDet_ne_zero_of_nonDLEQ {stmt : DLEQStmt}
    (hnz : stmt.1 ≠ 0 ∨ stmt.2.2.1 ≠ 0) (hnon : ¬ secp256k1DLEQLang stmt) :
    dleqDet stmt ≠ 0 := by
  rcases stmt with ⟨G₁, H₁, G₂, H₂⟩
  dsimp only at hnz
  intro hdet0
  let g₁ := Secp256k1.scalarEquiv.symm G₁
  let h₁ := Secp256k1.scalarEquiv.symm H₁
  let g₂ := Secp256k1.scalarEquiv.symm G₂
  let h₂ := Secp256k1.scalarEquiv.symm H₂
  have hG₁ : g₁ • gen = G₁ := Secp256k1.scalarEquiv.apply_symm_apply G₁
  have hH₁ : h₁ • gen = H₁ := Secp256k1.scalarEquiv.apply_symm_apply H₁
  have hG₂ : g₂ • gen = G₂ := Secp256k1.scalarEquiv.apply_symm_apply G₂
  have hH₂ : h₂ • gen = H₂ := Secp256k1.scalarEquiv.apply_symm_apply H₂
  have heq_det : g₁ * h₂ = h₁ * g₂ := sub_eq_zero.mp hdet0
  rcases hnz with hG₁_ne | hG₂_ne
  · have hg₁_ne : g₁ ≠ 0 := fun h0 => hG₁_ne (by rw [← hG₁, h0, zero_smul])
    let k : ZMod Secp256k1.n := h₁ * g₁⁻¹
    apply hnon
    refine ⟨k, ?_, ?_⟩
    · calc k • G₁ = (k * g₁) • gen := by rw [← hG₁, ← mul_smul]
        _ = h₁ • gen := by congr 1; simp [k, mul_assoc, inv_mul_cancel₀ hg₁_ne]
        _ = H₁ := hH₁
    · calc k • G₂ = (k * g₂) • gen := by rw [← hG₂, ← mul_smul]
        _ = h₂ • gen := by
            congr 1
            calc h₁ * g₁⁻¹ * g₂ = g₁⁻¹ * (h₁ * g₂) := by ring
              _ = g₁⁻¹ * (g₁ * h₂) := by rw [heq_det]
              _ = (g₁⁻¹ * g₁) * h₂ := by ring
              _ = h₂ := by rw [inv_mul_cancel₀ hg₁_ne, one_mul]
        _ = H₂ := hH₂
  · have hg₂_ne : g₂ ≠ 0 := fun h0 => hG₂_ne (by rw [← hG₂, h0, zero_smul])
    let k : ZMod Secp256k1.n := h₂ * g₂⁻¹
    apply hnon
    refine ⟨k, ?_, ?_⟩
    · calc k • G₁ = (k * g₁) • gen := by rw [← hG₁, ← mul_smul]
        _ = h₁ • gen := by
            congr 1
            calc h₂ * g₂⁻¹ * g₁ = g₂⁻¹ * (g₁ * h₂) := by ring
              _ = g₂⁻¹ * (h₁ * g₂) := by rw [heq_det]
              _ = (g₂⁻¹ * g₂) * h₁ := by ring
              _ = h₁ := by rw [inv_mul_cancel₀ hg₂_ne, one_mul]
        _ = H₁ := hH₁
    · calc k • G₂ = (k * g₂) • gen := by rw [← hG₂, ← mul_smul]
        _ = h₂ • gen := by congr 1; simp [k, mul_assoc, inv_mul_cancel₀ hg₂_ne]
        _ = H₂ := hH₂

/-- Explicit Cramer's-rule inverse of `nonDLEQMap stmt` when `dleqDet stmt ≠ 0`. -/
def nonDLEQInv (stmt : DLEQStmt) (UV : Secp256k1.Subgroup × Secp256k1.Subgroup) :
    ZMod Secp256k1.n × ZMod Secp256k1.n :=
  let g₁ := Secp256k1.scalarEquiv.symm stmt.1
  let h₁ := Secp256k1.scalarEquiv.symm stmt.2.1
  let g₂ := Secp256k1.scalarEquiv.symm stmt.2.2.1
  let h₂ := Secp256k1.scalarEquiv.symm stmt.2.2.2
  let u := Secp256k1.scalarEquiv.symm UV.1
  let v := Secp256k1.scalarEquiv.symm UV.2
  let Δ := dleqDet stmt
  ((h₂ * u - h₁ * v) * Δ⁻¹, (-g₂ * u + g₁ * v) * Δ⁻¹)

/-- When `dleqDet stmt ≠ 0`, `nonDLEQMap stmt` is an explicit bijection
`(ZMod n)² ≃ Subgroup × Subgroup` with inverse `nonDLEQInv stmt`. -/
theorem nonDLEQMap_bijective_of_det_ne_zero {stmt : DLEQStmt} (hdet : dleqDet stmt ≠ 0) :
    (∀ UV, nonDLEQMap stmt (nonDLEQInv stmt UV) = UV) ∧
    (∀ rs, nonDLEQInv stmt (nonDLEQMap stmt rs) = rs) := by
  rcases stmt with ⟨G₁, H₁, G₂, H₂⟩
  let g₁ := Secp256k1.scalarEquiv.symm G₁
  let h₁ := Secp256k1.scalarEquiv.symm H₁
  let g₂ := Secp256k1.scalarEquiv.symm G₂
  let h₂ := Secp256k1.scalarEquiv.symm H₂
  have hG₁ : g₁ • gen = G₁ := Secp256k1.scalarEquiv.apply_symm_apply G₁
  have hH₁ : h₁ • gen = H₁ := Secp256k1.scalarEquiv.apply_symm_apply H₁
  have hG₂ : g₂ • gen = G₂ := Secp256k1.scalarEquiv.apply_symm_apply G₂
  have hH₂ : h₂ • gen = H₂ := Secp256k1.scalarEquiv.apply_symm_apply H₂
  let Δ : ZMod Secp256k1.n := g₁ * h₂ - h₁ * g₂
  have hΔ : Δ ≠ 0 := hdet
  constructor
  · rintro ⟨U, V⟩
    let u := Secp256k1.scalarEquiv.symm U
    let v := Secp256k1.scalarEquiv.symm V
    have hU : u • gen = U := Secp256k1.scalarEquiv.apply_symm_apply U
    have hV : v • gen = V := Secp256k1.scalarEquiv.apply_symm_apply V
    unfold nonDLEQMap nonDLEQInv
    refine Prod.ext ?_ ?_
    · change ((h₂ * u - h₁ * v) * Δ⁻¹) • G₁ + ((-g₂ * u + g₁ * v) * Δ⁻¹) • H₁ = U
      rw [← hG₁, ← hH₁, ← hU, ← mul_smul, ← mul_smul, ← add_smul]
      congr 1
      have hnum : (h₂ * u - h₁ * v) * Δ⁻¹ * g₁ + (-g₂ * u + g₁ * v) * Δ⁻¹ * h₁ =
          u * (Δ * Δ⁻¹) := by simp only [Δ]; ring
      rw [hnum, mul_inv_cancel₀ hΔ, mul_one]
    · change ((h₂ * u - h₁ * v) * Δ⁻¹) • G₂ + ((-g₂ * u + g₁ * v) * Δ⁻¹) • H₂ = V
      rw [← hG₂, ← hH₂, ← hV, ← mul_smul, ← mul_smul, ← add_smul]
      congr 1
      have hnum : (h₂ * u - h₁ * v) * Δ⁻¹ * g₂ + (-g₂ * u + g₁ * v) * Δ⁻¹ * h₂ =
          v * (Δ * Δ⁻¹) := by simp only [Δ]; ring
      rw [hnum, mul_inv_cancel₀ hΔ, mul_one]
  · rintro ⟨r, s⟩
    have hU_eq : Secp256k1.scalarEquiv.symm (r • G₁ + s • H₁) = r * g₁ + s * h₁ := by
      apply Secp256k1.scalarEquiv.injective
      rw [Secp256k1.scalarEquiv.apply_symm_apply]
      change r • G₁ + s • H₁ = (r * g₁ + s * h₁) • gen
      rw [add_smul, mul_smul, mul_smul, hG₁, hH₁]
    have hV_eq : Secp256k1.scalarEquiv.symm (r • G₂ + s • H₂) = r * g₂ + s * h₂ := by
      apply Secp256k1.scalarEquiv.injective
      rw [Secp256k1.scalarEquiv.apply_symm_apply]
      change r • G₂ + s • H₂ = (r * g₂ + s * h₂) • gen
      rw [add_smul, mul_smul, mul_smul, hG₂, hH₂]
    unfold nonDLEQInv nonDLEQMap
    refine Prod.ext ?_ ?_
    · change (h₂ * Secp256k1.scalarEquiv.symm (r • G₁ + s • H₁) -
        h₁ * Secp256k1.scalarEquiv.symm (r • G₂ + s • H₂)) * Δ⁻¹ = r
      rw [hU_eq, hV_eq]
      have hnum : (h₂ * (r * g₁ + s * h₁) - h₁ * (r * g₂ + s * h₂)) * Δ⁻¹ = r * (Δ * Δ⁻¹) := by
        simp only [Δ]; ring
      rw [hnum, mul_inv_cancel₀ hΔ, mul_one]
    · change (-g₂ * Secp256k1.scalarEquiv.symm (r • G₁ + s • H₁) +
        g₁ * Secp256k1.scalarEquiv.symm (r • G₂ + s • H₂)) * Δ⁻¹ = s
      rw [hU_eq, hV_eq]
      have hnum : (-g₂ * (r * g₁ + s * h₁) + g₁ * (r * g₂ + s * h₂)) * Δ⁻¹ = s * (Δ * Δ⁻¹) := by
        simp only [Δ]; ring
      rw [hnum, mul_inv_cancel₀ hΔ, mul_one]

/-- **Public-Coin Non-DLEQ `AM` Protocol on Bitcoin's `Secp256k1.Subgroup`:**
* **Arthur** sends uniform public coins `(U, V) ∈ Subgroup × Subgroup`.
* **Merlin** replies with `(r, s) ∈ (ZMod n)²`.
* **Verifier** accepts iff:
  - if `G₁ = 0 ∧ G₂ = 0`: `H₁ ≠ 0 ∨ H₂ ≠ 0`,
  - otherwise: `r • G₁ + s • H₁ = U ∧ r • G₂ + s • H₂ = V`. -/
def secp256k1NonDLEQAM :
    AMProtocol DLEQStmt (Secp256k1.Subgroup × Secp256k1.Subgroup)
      (ZMod Secp256k1.n × ZMod Secp256k1.n) where
  L stmt := ¬ secp256k1DLEQLang stmt
  verify stmt UV rs := by
    classical
    exact if stmt.1 = 0 ∧ stmt.2.2.1 = 0 then
      decide (stmt.2.1 ≠ 0 ∨ stmt.2.2.2 ≠ 0)
    else
      decide (nonDLEQMap stmt rs = UV)

/-- **Exact Completeness `1` and Soundness `≤ 1 / Secp256k1.n < 2⁻²⁵⁵` for `secp256k1NonDLEQAM`:**
1. On EVERY Non-DLEQ tuple, Merlin achieves **exact acceptance probability `1`** via Cramer's rule.
2. On EVERY DLEQ tuple, the linear map collapses to a rank-1 line of size `≤ n` inside `Subgroup²`
   (of size `n²`), bounding ANY cheating Merlin's acceptance probability by
   **`≤ 1 / Secp256k1.n < 2⁻²⁵⁵ < 1/3`**. -/
theorem secp256k1_nonDLEQ_am :
    secp256k1NonDLEQAM.HasCompleteness 1 ∧
    secp256k1NonDLEQAM.HasSoundness (1 / (Secp256k1.n : ℝ)) ∧
    (∀ stmt : DLEQStmt, secp256k1DLEQLang stmt →
      secp256k1NonDLEQAM.maxAcceptProb stmt < (2 : ℝ) ^ (-(255 : ℝ))) ∧
    secp256k1NonDLEQAM.IsAM := by
  classical
  have hc : secp256k1NonDLEQAM.HasCompleteness 1 := by
    intro stmt hnon
    by_cases h00 : stmt.1 = 0 ∧ stmt.2.2.1 = 0
    · have hHne : stmt.2.1 ≠ 0 ∨ stmt.2.2.2 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hnon ⟨0, by simp [dleqRel, h00.1, h00.2, hboth.1, hboth.2]⟩
      refine ⟨fun _ => (0, 0),
        le_of_eq (AMProtocol.proverAcceptProb_eq_one_of_forall _ stmt (fun _ => (0, 0)) fun _ => ?_).symm⟩
      simp [secp256k1NonDLEQAM, h00, hHne]
    · have hnz : stmt.1 ≠ 0 ∨ stmt.2.2.1 ≠ 0 := by
        by_contra h; push Not at h; exact h00 h
      have hdet : dleqDet stmt ≠ 0 := dleqDet_ne_zero_of_nonDLEQ hnz hnon
      have hinv := (nonDLEQMap_bijective_of_det_ne_zero hdet).1
      refine ⟨nonDLEQInv stmt,
        le_of_eq (AMProtocol.proverAcceptProb_eq_one_of_forall _ stmt (nonDLEQInv stmt) fun UV => ?_).symm⟩
      simp [secp256k1NonDLEQAM, h00, hinv UV]
  have hs : secp256k1NonDLEQAM.HasSoundness (1 / (Secp256k1.n : ℝ)) := by
    intro stmt hnotnon
    have hdleq : secp256k1DLEQLang stmt := Classical.not_not.mp hnotnon
    rcases hdleq with ⟨k, hk₁, hk₂⟩
    by_cases h00 : stmt.1 = 0 ∧ stmt.2.2.1 = 0
    · have hH₁ : stmt.2.1 = 0 := by rw [← hk₁, h00.1, smul_zero]
      have hH₂ : stmt.2.2.2 = 0 := by rw [← hk₂, h00.2, smul_zero]
      have h0 : secp256k1NonDLEQAM.maxAcceptProb stmt = 0 :=
        AMProtocol.maxAcceptProb_eq_zero_of_forall _ stmt fun _ _ => by
          simp [secp256k1NonDLEQAM, h00, hH₁, hH₂]
      rw [h0]
      positivity
    · let line : Finset (Secp256k1.Subgroup × Secp256k1.Subgroup) :=
        Finset.univ.image fun t : ZMod Secp256k1.n => (t • stmt.1, t • stmt.2.2.1)
      have hprob := AMProtocol.maxAcceptProb_le_of_subset secp256k1NonDLEQAM stmt line fun UV hUV => by
        rcases hUV with ⟨⟨r, s⟩, hacc⟩
        simp only [secp256k1NonDLEQAM, h00, ↓reduceIte, decide_eq_true_eq] at hacc
        rw [Finset.mem_image]
        refine ⟨r + s * k, Finset.mem_univ _, ?_⟩
        rw [← hacc]
        unfold nonDLEQMap
        refine Prod.ext ?_ ?_
        · dsimp only; rw [add_smul, mul_smul, hk₁]
        · dsimp only; rw [add_smul, mul_smul, hk₂]
      have hcard_le : line.card ≤ Secp256k1.n := by
        calc line.card
            ≤ (Finset.univ : Finset (ZMod Secp256k1.n)).card := Finset.card_image_le
          _ = Secp256k1.n := by rw [Finset.card_univ, ZMod.card]
      have htot : (Fintype.card (Secp256k1.Subgroup × Secp256k1.Subgroup) : ℝ) =
          (Secp256k1.n : ℝ) * (Secp256k1.n : ℝ) := by
        rw [Fintype.card_prod, Secp256k1.card_subgroup, Nat.cast_mul]
      rw [htot] at hprob
      have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := by exact_mod_cast Secp256k1.n_prime.pos
      calc secp256k1NonDLEQAM.maxAcceptProb stmt
          ≤ (line.card : ℝ) / ((Secp256k1.n : ℝ) * (Secp256k1.n : ℝ)) := hprob
        _ ≤ (Secp256k1.n : ℝ) / ((Secp256k1.n : ℝ) * (Secp256k1.n : ℝ)) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ = 1 / (Secp256k1.n : ℝ) := by field_simp [hn_pos.ne']
  have hlt255 : ∀ stmt : DLEQStmt, secp256k1DLEQLang stmt →
      secp256k1NonDLEQAM.maxAcceptProb stmt < (2 : ℝ) ^ (-(255 : ℝ)) := by
    intro stmt hdleq
    have hnot : ¬ secp256k1NonDLEQAM.L stmt := fun h => h hdleq
    exact lt_of_le_of_lt (hs stmt hnot) inv_secp256k1_n_lt_2pow_neg255
  have hinv_le_third : (1 : ℝ) / (Secp256k1.n : ℝ) ≤ 1 / 3 := by
    have h3 : (3 : ℝ) ≤ (Secp256k1.n : ℝ) := by
      have hnat : 3 ≤ Secp256k1.n := le_trans (by norm_num : 3 ≤ 2 ^ 255) Secp256k1.n_bit_bounds.1
      exact_mod_cast hnat
    exact one_div_le_one_div_of_le (by norm_num) h3
  exact ⟨hc, hs, hlt255, AMProtocol.isAM_of_bounds hc hs (by norm_num) hinv_le_third⟩

theorem secp256k1_nonDLEQ_in_AM : secp256k1NonDLEQAM.IsAM :=
  secp256k1_nonDLEQ_am.2.2.2

/-- **Concrete `Secp256k1` `DLEQ ∈ AM ∩ coAM`:**
Combines the Chaum–Pedersen Sigma protocol (`chaumPedersenSigma`, bridged via `sigmaProtocolToAM`
with completeness `1` and soundness `0`) for `DLEQ ∈ AM` with the public-coin linear-system
protocol `secp256k1NonDLEQAM` (completeness `1`, soundness `≤ 1 / n < 2⁻²⁵⁵`) for `Non-DLEQ ∈ AM`. -/
def secp256k1_dleq_in_AM_inter_coAM :
    InAMInterCoAM
      (CoinY := ZMod Secp256k1.n)
      (ProofY := (Secp256k1.Subgroup × Secp256k1.Subgroup) × ZMod Secp256k1.n ×
        ZMod Secp256k1.n × ZMod Secp256k1.n)
      (CoinN := Secp256k1.Subgroup × Secp256k1.Subgroup)
      (ProofN := ZMod Secp256k1.n × ZMod Secp256k1.n)
      secp256k1DLEQLang where
  yesProto := sigmaProtocolToAM chaumPedersenSigma
  noProto := secp256k1NonDLEQAM
  yes_lang := rfl
  no_lang := rfl
  yes_am := by
    have hcard : 2 ≤ Fintype.card (ZMod Secp256k1.n) := by
      rw [ZMod.card]
      exact Secp256k1.n_prime.two_le
    exact (sigmaProtocolToAM_complete_sound chaumPedersen_complete chaumPedersen_specialSound hcard).2.2
  no_am := secp256k1_nonDLEQ_in_AM

/-- Information-theoretic inversion ceiling: if `Φ : α → β` factors through `π : α → γ`
(`π a₁ = π a₂ → Φ a₁ = Φ a₂`), then ANY inversion strategy `guess : β → α` satisfies
`guess (Φ a) = a` on at most `|γ|` inputs `a ∈ α`. -/
theorem card_invert_le_of_factors {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ]
    (π : α → γ) (Φ : α → β) (hfac : ∀ a₁ a₂, π a₁ = π a₂ → Φ a₁ = Φ a₂) (guess : β → α) :
    (Finset.univ.filter fun a : α => guess (Φ a) = a).card ≤ Fintype.card γ := by
  let good : Finset α := Finset.univ.filter fun a => guess (Φ a) = a
  have hinj : Set.InjOn π (good : Set α) := by
    intro a₁ h1 a₂ h2 hπ
    simp only [Finset.mem_coe, good, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    calc a₁ = guess (Φ a₁) := h1.symm
      _ = guess (Φ a₂) := by rw [hfac a₁ a₂ hπ]
      _ = a₂ := h2
  calc good.card
      = (good.image π).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset γ).card := Finset.card_le_univ _
    _ = Fintype.card γ := Finset.card_univ

/-- Success probability of a Merlin inversion strategy `guess` in the private-coin Non-DLEQ game:
Arthur samples uniform `(r, s) ∈ (ZMod n)²`, sends `nonDLEQMap stmt (r, s)`, and accepts iff
`guess (nonDLEQMap stmt (r, s)) = (r, s)`. -/
def nonDLEQPrivateCoinWinProb (stmt : DLEQStmt)
    (guess : Secp256k1.Subgroup × Secp256k1.Subgroup → ZMod Secp256k1.n × ZMod Secp256k1.n) : ℝ :=
  ((Finset.univ.filter fun rs : ZMod Secp256k1.n × ZMod Secp256k1.n =>
      guess (nonDLEQMap stmt rs) = rs).card : ℝ) /
    (Fintype.card (ZMod Secp256k1.n × ZMod Secp256k1.n) : ℝ)

/-- **Dual Private-Coin Inversion Game for Non-DLEQ on `Secp256k1.Subgroup`:**
Arthur picks uniform `(r, s) ∈ (ZMod n)²` privately and sends `(U, V) = nonDLEQMap stmt (r, s)`;
Merlin replies `guess (U, V) : (ZMod n)²` trying to recover `(r, s)`:
1. On any non-degenerate Non-DLEQ tuple (`G₁ ≠ 0 ∨ G₂ ≠ 0`), `nonDLEQInv stmt` recovers `(r, s)`
   for **all `n²`** pairs (`100%` completeness).
2. On ANY DLEQ tuple (`∃ k, dleqRel stmt k`), `nonDLEQMap stmt (r, s)` depends only on `r + s * k`,
   so EVERY Merlin strategy `guess` succeeds on at most `n` out of `n²` pairs
   (exact soundness **`≤ 1 / Secp256k1.n < 2⁻²⁵⁵`**). -/
theorem secp256k1_nonDLEQ_privateCoin_game :
    (∀ stmt : DLEQStmt, (stmt.1 ≠ 0 ∨ stmt.2.2.1 ≠ 0) → ¬ secp256k1DLEQLang stmt →
      ∀ rs : ZMod Secp256k1.n × ZMod Secp256k1.n,
        nonDLEQInv stmt (nonDLEQMap stmt rs) = rs) ∧
    (∀ stmt : DLEQStmt, secp256k1DLEQLang stmt →
      ∀ guess : Secp256k1.Subgroup × Secp256k1.Subgroup → ZMod Secp256k1.n × ZMod Secp256k1.n,
        nonDLEQPrivateCoinWinProb stmt guess ≤ 1 / (Secp256k1.n : ℝ) ∧
        nonDLEQPrivateCoinWinProb stmt guess < (2 : ℝ) ^ (-(255 : ℝ))) := by
  refine ⟨fun stmt hnz hnon => (nonDLEQMap_bijective_of_det_ne_zero
      (dleqDet_ne_zero_of_nonDLEQ hnz hnon)).2, ?_⟩
  rintro stmt ⟨k, hk₁, hk₂⟩ guess
  have hfac : ∀ rs₁ rs₂ : ZMod Secp256k1.n × ZMod Secp256k1.n,
      rs₁.1 + rs₁.2 * k = rs₂.1 + rs₂.2 * k → nonDLEQMap stmt rs₁ = nonDLEQMap stmt rs₂ := by
    intro rs₁ rs₂ hsum
    unfold nonDLEQMap
    refine Prod.ext ?_ ?_
    · calc rs₁.1 • stmt.1 + rs₁.2 • stmt.2.1
          = (rs₁.1 + rs₁.2 * k) • stmt.1 := by rw [add_smul, mul_smul, hk₁]
        _ = (rs₂.1 + rs₂.2 * k) • stmt.1 := by rw [hsum]
        _ = rs₂.1 • stmt.1 + rs₂.2 • stmt.2.1 := by rw [add_smul, mul_smul, hk₁]
    · calc rs₁.1 • stmt.2.2.1 + rs₁.2 • stmt.2.2.2
          = (rs₁.1 + rs₁.2 * k) • stmt.2.2.1 := by rw [add_smul, mul_smul, hk₂]
        _ = (rs₂.1 + rs₂.2 * k) • stmt.2.2.1 := by rw [hsum]
        _ = rs₂.1 • stmt.2.2.1 + rs₂.2 • stmt.2.2.2 := by rw [add_smul, mul_smul, hk₂]
  have hcard_le :
      (Finset.univ.filter fun rs : ZMod Secp256k1.n × ZMod Secp256k1.n =>
          guess (nonDLEQMap stmt rs) = rs).card ≤ Secp256k1.n := by
    simpa only [ZMod.card] using
      card_invert_le_of_factors (fun rs : ZMod Secp256k1.n × ZMod Secp256k1.n => rs.1 + rs.2 * k)
        (nonDLEQMap stmt) hfac guess
  have htot : (Fintype.card (ZMod Secp256k1.n × ZMod Secp256k1.n) : ℝ) =
      (Secp256k1.n : ℝ) * (Secp256k1.n : ℝ) := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := by exact_mod_cast Secp256k1.n_prime.pos
  have hle : nonDLEQPrivateCoinWinProb stmt guess ≤ 1 / (Secp256k1.n : ℝ) := by
    unfold nonDLEQPrivateCoinWinProb
    rw [htot]
    calc ((Finset.univ.filter fun rs : ZMod Secp256k1.n × ZMod Secp256k1.n =>
            guess (nonDLEQMap stmt rs) = rs).card : ℝ) / ((Secp256k1.n : ℝ) * (Secp256k1.n : ℝ))
        ≤ (Secp256k1.n : ℝ) / ((Secp256k1.n : ℝ) * (Secp256k1.n : ℝ)) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ = 1 / (Secp256k1.n : ℝ) := by field_simp [hn_pos.ne']
  exact ⟨hle, lt_of_le_of_lt hle inv_secp256k1_n_lt_2pow_neg255⟩

end AMFramework

end RhoFloor.DerandomizationBPPFloor
