module

public import RhoFloor.CircuitDefs
public import Cslib.Computability.Circuit.Composition
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Monotone Circuit Lower Bounds: Erdős–Rado, Razborov–Alon–Boppana, and Berkowitz

This module develops four self-contained, axiom-clean pillars of pure computational circuit
hardness on top of `Cslib.Circuits`:

1. **Monotone Boolean Circuits (`MonotoneCircuit n`) & Linear Embedding into `Cslib` `BoolCircuit`:**
   * Defines the negation-free monotone signature `Monotone.signature` (`const false`, `const true`,
     `and`, `or` — zero `not` gates) and straight-line DAG circuits `MonotoneCircuit n` with total
     gate count `size`, binary gate count `binarySize ≤ size`, and exact evaluation `eval`.
   * Proves monotonicity (`monotoneCircuit_monotone`) and zero-overhead linear compilation into
     `Cslib` `BoolCircuit n 1` (`monotoneCircuit_to_boolCircuit`) with zero `.not` gates
     (`IsNotFree`) and exact size preservation (`toBoolCircuit.size = C.size`).

2. **Erdős–Rado Sunflower Lemma (`erdos_rado_sunflower_lemma`):**
   * Complete machine-checked proof of the classical 1960 Sunflower Lemma: every family `F` of
     sets of size `≤ ℓ` with `ℓ! * (p - 1)^ℓ < F.card` (`p ≥ 2`) contains a `p`-sunflower `S ⊆ F`.

3. **Razborov's Approximation Method & Alon–Boppana Exponential `k`-Clique Lower Bound:**
   * Formalizes the undirected `k`-Clique Boolean function `cliqueFn N k` on `Nat.choose N 2`
     edge bits, clean vertex-clique approximator families `ApproxGate N ℓ p`, and sunflower
     plucking (`pluck`, `approxOr`, `approxAnd`).
   * Proves exact positive-distribution (`k`-cliques) and negative-distribution (`(k-1)`-colorings)
     error bounds, yielding:
     - `razborov_clique_monotone_lower_bound` (general exact quantitative bound for `(N, k, ℓ, p)`),
     - `razborov_clique_exp_family_lower` (`2^(t * 2^t) ≤ C.binarySize` for `N = 2^(9t+2)`,
       `k = 2^(2t+2)`, `t ≥ 6`),
     - `razborov_clique_superpoly_monotone_lower` (unconditional super-polynomial lower bound in
       input length `(N.choose 2)^d < C.binarySize` and `N^d < C.size` for every `d : ℕ`),
     - `razborov_clique_concrete_128bit_floor` (explicit instance with `2^128 < C.binarySize`).

4. **Berkowitz's Slice-Function `NOT`-Gate Isolation Theorem (`berkowitz_slice_monotone_simulation`):**
   * Formalizes `t`-slice functions (`IsSliceFn t f`), proves every slice function is monotone
     (`isSliceFn_monotone`), constructs explicit monotone dynamic-programming threshold circuits
     for `Th_t(x \ {i})`, `Th_t(x)`, and `Th_{t+1}(x)`, and compiles any general `Cslib`
     `BoolCircuit n 1` via dual-rail De Morgan negation elimination into a `MonotoneCircuit n` of
     size `≤ 2 * C.size + 2 * n^3 + 2 * n^2 + 4 * n + 4`.
   * Formally proves (`berkowitz_monotone_lb_implies_general_lb`) why Razborov's exponential
     monotone lower bound does not immediately imply `NP ⊈ P/poly`, whereas any super-polynomial
     monotone lower bound on a slice function would.
-/

@[expose] public section

namespace RhoFloor.MonotoneCircuitFloor

open Cslib.Circuits
open RhoFloor.CircuitDefs

/-! ## Part 1: Monotone Boolean Circuits & Linear Embedding into `Cslib` `BoolCircuit` -/

namespace Monotone

/-- Operations of the monotone Boolean basis: constants, binary AND, and binary OR (no NOT). -/
inductive Op where
  | const (value : Bool)
  | and
  | or
  deriving DecidableEq

/-- The monotone Boolean signature (fan-in at most 2, negation-free). -/
abbrev signature : Signature where
  Op := Op
  Arity
    | .const _ => 0
    | .and | .or => 2

/-- Standard Boolean interpretation of monotone operations. -/
def interpretation : Interpretation signature Bool
  | .const b, _ => b
  | .and, x => x 0 && x 1
  | .or, x => x 0 || x 1

/-- Embed a monotone operation into `Cslib`'s full De Morgan `Boolean.Op` (never producing `.not`). -/
def Op.toBoolean : Op → Boolean.Op
  | .const b => .const b
  | .and => .and
  | .or => .or

theorem Op.toBoolean_ne_not (op : Op) : op.toBoolean ≠ Boolean.Op.not := by
  cases op <;> simp [Op.toBoolean]

/-- Arity preservation along `Op.toBoolean`. -/
def Op.arityCast (op : Op) :
    Fin (Boolean.signature.Arity op.toBoolean) → Fin (signature.Arity op) :=
  match op with
  | .const _ => id
  | .and => id
  | .or => id

/-- Translate a monotone line into a De Morgan `Boolean.signature` line. -/
def lineToBoolean {n g : ℕ} (line : Line signature n g) : Line Boolean.signature n g where
  op := line.op.toBoolean
  wires := line.wires ∘ Op.arityCast line.op

/-- Translate a monotone straight-line program into a De Morgan `Boolean.signature` program. -/
def programToBoolean {n g : ℕ} : Program signature n g → Program Boolean.signature n g
  | .empty => .empty
  | .gate p line => .gate (programToBoolean p) (lineToBoolean line)

/-- Number of binary (`and`/`or`) gates in a monotone straight-line program. -/
def programBinaryCount {n g : ℕ} : Program signature n g → ℕ
  | .empty => 0
  | .gate p line =>
    programBinaryCount p +
      match line.op with
      | .const _ => 0
      | .and | .or => 1

theorem programBinaryCount_le_size {n g : ℕ} (p : Program signature n g) :
    programBinaryCount p ≤ g := by
  induction p with
  | empty => exact Nat.le_refl 0
  | gate p line ih =>
    rcases line with ⟨op, wires⟩
    cases op <;> simp [programBinaryCount] <;> omega

/-- Predicate asserting that a `Cslib` De Morgan program contains zero `.not` gates. -/
def ProgramNotFree {n g : ℕ} : Program Boolean.signature n g → Prop
  | .empty => True
  | .gate p line => ProgramNotFree p ∧ line.op ≠ Boolean.Op.not

theorem programToBoolean_notFree {n g : ℕ} (p : Program signature n g) :
    ProgramNotFree (programToBoolean p) := by
  induction p with
  | empty => trivial
  | gate p line ih =>
    exact ⟨ih, Op.toBoolean_ne_not line.op⟩

theorem lineToBoolean_eval {n g : ℕ} (line : Line signature n g)
    (x : Fin n → Bool) (gates : Fin g → Bool) :
    (lineToBoolean line).eval Boolean.interpretation x gates =
      line.eval interpretation x gates := by
  rcases line with ⟨op, wires⟩
  cases op <;> rfl

theorem programToBoolean_eval {n g : ℕ} (p : Program signature n g) (x : Fin n → Bool) :
    (programToBoolean p).eval Boolean.interpretation x = p.eval interpretation x := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    funext k
    cases k using Fin.lastCases with
    | last =>
      simp only [programToBoolean, Program.eval_gate_last, ih]
      exact lineToBoolean_eval line x (p.eval interpretation x)
    | cast j =>
      simp [programToBoolean, ih]

theorem programToBoolean_trace {n g : ℕ} (p : Program signature n g) (x : Fin n → Bool)
    (w : Wire n g) :
    (programToBoolean p).trace Boolean.interpretation x w = p.trace interpretation x w := by
  cases w with
  | input i => rfl
  | gate j =>
    simp [Program.trace, programToBoolean_eval]

private theorem bool_and_mono {a₁ a₂ b₁ b₂ : Bool} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    (a₁ && a₂) ≤ (b₁ && b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

private theorem bool_or_mono {a₁ a₂ b₁ b₂ : Bool} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    (a₁ || a₂) ≤ (b₁ || b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

theorem program_trace_mono {n g : ℕ} (p : Program signature n g)
    {x y : Fin n → Bool} (hxy : x ≤ y) :
    ∀ w : Wire n g, p.trace interpretation x w ≤ p.trace interpretation y w := by
  induction p with
  | empty =>
    intro w
    cases w with
    | input i => exact hxy i
    | gate j => exact Fin.elim0 j
  | gate p line ih =>
    intro w
    cases w using Wire.lastCases with
    | last =>
      simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const b => exact le_rfl
      | and =>
        exact bool_and_mono (ih (wires 0)) (ih (wires 1))
      | or =>
        exact bool_or_mono (ih (wires 0)) (ih (wires 1))
    | castSucc w' =>
      simpa [Program.trace_gate_castSucc] using ih w'

end Monotone

/-- A single-output monotone Boolean circuit (straight-line DAG with `const`, `and`, `or` gates
and no `not` gates). -/
structure MonotoneCircuit (n : ℕ) where
  /-- Total number of gates (`const`, `and`, `or`) in the straight-line DAG. -/
  {size : ℕ}
  /-- Topologically ordered sequence of monotone gates. -/
  program : Program Monotone.signature n size
  /-- Designated output wire (an input or an internal gate). -/
  output : Wire n size

namespace MonotoneCircuit

/-- Evaluate a monotone circuit on an input assignment `x : Fin n → Bool`. -/
def eval {n : ℕ} (C : MonotoneCircuit n) (x : Fin n → Bool) : Bool :=
  C.program.trace Monotone.interpretation x C.output

/-- Number of binary (`and`/`or`) gates in `C`. -/
def binarySize {n : ℕ} (C : MonotoneCircuit n) : ℕ :=
  Monotone.programBinaryCount C.program

theorem binarySize_le_size {n : ℕ} (C : MonotoneCircuit n) :
    C.binarySize ≤ C.size :=
  Monotone.programBinaryCount_le_size C.program

/-- Compile a `MonotoneCircuit n` linearly into a `Cslib` `BoolCircuit n 1` with zero `.not`
gates and identical gate count. -/
def toBoolCircuit {n : ℕ} (C : MonotoneCircuit n) : BoolCircuit n 1 where
  size := C.size
  program := Monotone.programToBoolean C.program
  outputs := fun _ => C.output

/-- A `Cslib` `BoolCircuit` is negation-free if none of its internal gates uses `Boolean.Op.not`. -/
def IsNotFree {n o : ℕ} (C : BoolCircuit n o) : Prop :=
  Monotone.ProgramNotFree C.program

end MonotoneCircuit

/-- Every `MonotoneCircuit` computes a monotone Boolean function. -/
theorem monotoneCircuit_monotone {n : ℕ} (C : MonotoneCircuit n)
    {x y : Fin n → Bool} (hxy : x ≤ y) :
    C.eval x ≤ C.eval y :=
  Monotone.program_trace_mono C.program hxy C.output

/-- Linear, semantics-preserving, negation-free embedding of `MonotoneCircuit n` into
`Cslib` `BoolCircuit n 1`. -/
theorem monotoneCircuit_to_boolCircuit {n : ℕ} (C : MonotoneCircuit n) :
    (∀ x : Fin n → Bool, evalBool C.toBoolCircuit x 0 = C.eval x) ∧
    C.toBoolCircuit.size ≤ C.size ∧
    MonotoneCircuit.IsNotFree C.toBoolCircuit := by
  refine ⟨fun x => ?_, le_rfl, Monotone.programToBoolean_notFree C.program⟩
  exact Monotone.programToBoolean_trace C.program x C.output

/-! ## Part 2: Erdős–Rado Sunflower Lemma (1960) -/

/-- A family `S` of finite sets is a *sunflower* (Δ-system) if every two distinct sets in `S`
have the same pairwise intersection `core`. -/
def IsSunflower {α : Type*} [DecidableEq α] (S : Finset (Finset α)) : Prop :=
  ∃ core : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = core

/-- **Erdős–Rado Sunflower Lemma (1960):**
For every `ℓ : ℕ`, `p ≥ 2`, and family `F` of finite sets each of cardinality `≤ ℓ`, if
`ℓ! * (p - 1)^ℓ < F.card`, then `F` contains a `p`-sunflower `S ⊆ F` with `S.card = p`. -/
theorem erdos_rado_sunflower_lemma {α : Type*} [DecidableEq α] :
    ∀ (ℓ p : ℕ), 2 ≤ p →
      ∀ (F : Finset (Finset α)),
        (∀ A ∈ F, A.card ≤ ℓ) →
        ℓ.factorial * (p - 1) ^ ℓ < F.card →
        ∃ S ⊆ F, S.card = p ∧ IsSunflower S := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro p _ F hcard hF
    have hsub : F ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard A hA))
    have hle : F.card ≤ 1 := by
      calc F.card ≤ ({∅} : Finset (Finset α)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton ∅
    simp at hF
    omega
  | succ ℓ ih =>
    intro p hp F hcard hF
    let disjFamilies : Finset (Finset (Finset α)) :=
      F.powerset.filter fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B
    have hEmptyMem : (∅ : Finset (Finset α)) ∈ disjFamilies := by
      simp [disjFamilies]
    obtain ⟨D, hDmem, hDmax⟩ :=
      Finset.exists_max_image disjFamilies Finset.card ⟨∅, hEmptyMem⟩
    have hDsub : D ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hDmem).1
    have hDdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B :=
      (Finset.mem_filter.mp hDmem).2
    by_cases hDbig : p ≤ D.card
    · obtain ⟨S, hSD, hScard⟩ := Finset.exists_subset_card_eq hDbig
      refine ⟨S, Finset.Subset.trans hSD hDsub, hScard, ∅, ?_⟩
      intro A hA B hB hAB
      exact Finset.disjoint_iff_inter_eq_empty.mp (hDdisj A (hSD hA) B (hSD hB) hAB)
    · have hDlt : D.card ≤ p - 1 := by omega
      let U : Finset α := D.biUnion id
      have hHit : ∀ A ∈ F.erase ∅, ∃ x ∈ U, x ∈ A := by
        intro A hA
        have hAne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
        have hAF : A ∈ F := (Finset.mem_erase.mp hA).2
        by_cases hAD : A ∈ D
        · obtain ⟨x, hxA⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
          exact ⟨x, Finset.mem_biUnion.mpr ⟨A, hAD, hxA⟩, hxA⟩
        · by_contra hno
          push Not at hno
          have hDisjA : ∀ B ∈ D, Disjoint A B := by
            intro B hB
            rw [Finset.disjoint_left]
            intro x hxA hxB
            exact hno x (Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩) hxA
          have hinsMem : insert A D ∈ disjFamilies := by
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.insert_subset hAF hDsub, ?_⟩
            intro X hX Y hY hXY
            rcases Finset.mem_insert.mp hX with rfl | hXD <;>
            rcases Finset.mem_insert.mp hY with rfl | hYD
            · exact (hXY rfl).elim
            · exact hDisjA Y hYD
            · exact (hDisjA X hXD).symm
            · exact hDdisj X hXD Y hYD hXY
          have hle := hDmax (insert A D) hinsMem
          rw [Finset.card_insert_of_notMem hAD] at hle
          omega
      have hU_eq : U = (D.erase ∅).biUnion id := by
        ext x
        simp only [U, Finset.mem_biUnion, id_eq, Finset.mem_erase]
        constructor
        · rintro ⟨B, hBD, hxB⟩
          exact ⟨B, ⟨Finset.ne_empty_of_mem hxB, hBD⟩, hxB⟩
        · rintro ⟨B, ⟨_, hBD⟩, hxB⟩
          exact ⟨B, hBD, hxB⟩
      have hUcard : U.card ≤ (D.erase ∅).card * (ℓ + 1) := by
        rw [hU_eq]
        calc ((D.erase ∅).biUnion id).card
            ≤ ∑ B ∈ D.erase ∅, B.card := Finset.card_biUnion_le
          _ ≤ ∑ _B ∈ D.erase ∅, (ℓ + 1) :=
              Finset.sum_le_sum fun B hB => hcard B (hDsub (Finset.mem_of_mem_erase hB))
          _ = (D.erase ∅).card * (ℓ + 1) := by simp
      have hCover : (F.erase ∅).card ≤ ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card := by
        have hsub : F.erase ∅ ⊆ U.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
          intro A hA
          obtain ⟨x, hxU, hxA⟩ := hHit A hA
          exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hA, hxA⟩⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hStrict : U.card * (ℓ.factorial * (p - 1) ^ ℓ) < (F.erase ∅).card := by
        by_cases hEmptyF : (∅ : Finset α) ∈ F
        · have hEmptyD : (∅ : Finset α) ∈ D := by
            by_contra hnot
            have hinsMem : insert (∅ : Finset α) D ∈ disjFamilies := by
              rw [Finset.mem_filter, Finset.mem_powerset]
              refine ⟨Finset.insert_subset hEmptyF hDsub, ?_⟩
              intro X hX Y hY hXY
              rcases Finset.mem_insert.mp hX with rfl | hXD <;>
              rcases Finset.mem_insert.mp hY with rfl | hYD
              · exact (hXY rfl).elim
              · exact Finset.disjoint_empty_left Y
              · exact Finset.disjoint_empty_right X
              · exact hDdisj X hXD Y hYD hXY
            have hle := hDmax (insert ∅ D) hinsMem
            rw [Finset.card_insert_of_notMem hnot] at hle
            omega
          have hDerase : (D.erase ∅).card ≤ p - 2 := by
            rw [Finset.card_erase_of_mem hEmptyD]
            omega
          have hFerase : (ℓ + 1).factorial * (p - 1) ^ (ℓ + 1) ≤ (F.erase ∅).card := by
            rw [Finset.card_erase_of_mem hEmptyF]
            omega
          have hUle : U.card ≤ (p - 2) * (ℓ + 1) :=
            le_trans hUcard (Nat.mul_le_mul_right (ℓ + 1) hDerase)
          have hpos : 0 < (ℓ + 1).factorial * (p - 1) ^ ℓ :=
            Nat.mul_pos (Nat.factorial_pos (ℓ + 1)) (Nat.pow_pos (by omega))
          have hstep : U.card * (ℓ.factorial * (p - 1) ^ ℓ) ≤
              (p - 2) * ((ℓ + 1).factorial * (p - 1) ^ ℓ) := by
            calc U.card * (ℓ.factorial * (p - 1) ^ ℓ)
                ≤ ((p - 2) * (ℓ + 1)) * (ℓ.factorial * (p - 1) ^ ℓ) :=
                  Nat.mul_le_mul_right _ hUle
              _ = (p - 2) * ((ℓ + 1) * ℓ.factorial * (p - 1) ^ ℓ) := by ring
              _ = (p - 2) * ((ℓ + 1).factorial * (p - 1) ^ ℓ) := by
                  rw [Nat.factorial_succ]
          have hlt2 : (p - 2) * ((ℓ + 1).factorial * (p - 1) ^ ℓ) <
              (p - 1) * ((ℓ + 1).factorial * (p - 1) ^ ℓ) :=
            Nat.mul_lt_mul_of_pos_right (by omega) hpos
          have heq : (p - 1) * ((ℓ + 1).factorial * (p - 1) ^ ℓ) =
              (ℓ + 1).factorial * (p - 1) ^ (ℓ + 1) := by
            rw [pow_succ]; ring
          exact lt_of_le_of_lt hstep (lt_of_lt_of_le (heq ▸ hlt2) hFerase)
        · have hFerase : (F.erase ∅).card = F.card := by
            rw [Finset.erase_eq_of_notMem hEmptyF]
          have hUle : U.card ≤ (p - 1) * (ℓ + 1) :=
            le_trans hUcard (Nat.mul_le_mul_right (ℓ + 1) (le_trans (Finset.card_erase_le) hDlt))
          have hstep : U.card * (ℓ.factorial * (p - 1) ^ ℓ) ≤
              (ℓ + 1).factorial * (p - 1) ^ (ℓ + 1) := by
            calc U.card * (ℓ.factorial * (p - 1) ^ ℓ)
                ≤ ((p - 1) * (ℓ + 1)) * (ℓ.factorial * (p - 1) ^ ℓ) :=
                  Nat.mul_le_mul_right _ hUle
              _ = ((ℓ + 1) * ℓ.factorial) * ((p - 1) ^ ℓ * (p - 1)) := by ring
              _ = (ℓ + 1).factorial * (p - 1) ^ (ℓ + 1) := by
                  rw [Nat.factorial_succ, pow_succ]
          rw [hFerase]
          exact lt_of_le_of_lt hstep hF
      have hex : ∃ x ∈ U, ℓ.factorial * (p - 1) ^ ℓ < (F.filter (fun A => x ∈ A)).card := by
        by_contra hall
        push Not at hall
        have hsum : ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card ≤
            U.card * (ℓ.factorial * (p - 1) ^ ℓ) := by
          calc ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card
              ≤ ∑ _x ∈ U, (ℓ.factorial * (p - 1) ^ ℓ) := Finset.sum_le_sum hall
            _ = U.card * (ℓ.factorial * (p - 1) ^ ℓ) := by simp
        exact not_lt_of_ge (le_trans hCover hsum) hStrict
      obtain ⟨x, _, hxCard⟩ := hex
      let Fx : Finset (Finset α) := F.filter (fun A => x ∈ A)
      let G : Finset (Finset α) := Fx.image (fun A => A.erase x)
      have hinj : Set.InjOn (fun A : Finset α => A.erase x) (Fx : Set (Finset α)) := by
        intro A hA B hB hAB
        have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
        have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
        have h1 : insert x (A.erase x) = insert x (B.erase x) := congrArg (insert x) hAB
        rwa [Finset.insert_erase hxA, Finset.insert_erase hxB] at h1
      have hGcard : ℓ.factorial * (p - 1) ^ ℓ < G.card := by
        rwa [Finset.card_image_of_injOn hinj]
      have hGsize : ∀ B ∈ G, B.card ≤ ℓ := by
        intro B hB
        rcases Finset.mem_image.mp hB with ⟨A, hAFx, rfl⟩
        have hAF : A ∈ F := (Finset.mem_filter.mp hAFx).1
        have hxA : x ∈ A := (Finset.mem_filter.mp hAFx).2
        have hAcard := hcard A hAF
        rw [Finset.card_erase_of_mem hxA]
        omega
      obtain ⟨S', hS'G, hS'card, C', hS'sun⟩ := ih p hp G hGsize hGcard
      let S : Finset (Finset α) := S'.image (insert x)
      have hNotMem : ∀ B ∈ S', x ∉ B := by
        intro B hB
        rcases Finset.mem_image.mp (hS'G hB) with ⟨A, _, rfl⟩
        exact Finset.notMem_erase x A
      have hinjIns : Set.InjOn (insert x) (S' : Set (Finset α)) := by
        intro B₁ hB₁ B₂ hB₂ hEq
        have h1 : (insert x B₁).erase x = (insert x B₂).erase x := congrArg (fun s => s.erase x) hEq
        rwa [Finset.erase_insert (hNotMem B₁ hB₁), Finset.erase_insert (hNotMem B₂ hB₂)] at h1
      refine ⟨S, ?_, ?_, insert x C', ?_⟩
      · intro A hA
        rcases Finset.mem_image.mp hA with ⟨B, hBS', rfl⟩
        rcases Finset.mem_image.mp (hS'G hBS') with ⟨A₀, hA₀Fx, rfl⟩
        have hA₀F : A₀ ∈ F := (Finset.mem_filter.mp hA₀Fx).1
        have hxA₀ : x ∈ A₀ := (Finset.mem_filter.mp hA₀Fx).2
        rwa [Finset.insert_erase hxA₀]
      · rw [Finset.card_image_of_injOn hinjIns, hS'card]
      · intro A₁ hA₁ A₂ hA₂ hne
        rcases Finset.mem_image.mp hA₁ with ⟨B₁, hB₁, rfl⟩
        rcases Finset.mem_image.mp hA₂ with ⟨B₂, hB₂, rfl⟩
        have hBne : B₁ ≠ B₂ := fun h => hne (congrArg (insert x) h)
        have hInt : insert x B₁ ∩ insert x B₂ = insert x (B₁ ∩ B₂) := by
          ext y
          simp [or_and_left]
        rw [hInt, hS'sun B₁ hB₁ B₂ hB₂ hBne]

/-! ## Part 3: Razborov's Approximation Method & Alon–Boppana Exponential `k`-Clique Bound -/

/-- Strictly ordered vertex pairs `{ (u, v) : Fin N × Fin N // u < v }` representing undirected
edges of a graph on `Fin N`. -/
abbrev EdgePair (N : ℕ) : Type :=
  { p : Fin N × Fin N // p.1 < p.2 }

private def edgePairSuccEquiv (N : ℕ) : EdgePair (N + 1) ≃ EdgePair N ⊕ Fin N where
  toFun e :=
    if h : e.1.2.val < N then
      Sum.inl ⟨(⟨e.1.1.val, lt_trans e.2 h⟩, ⟨e.1.2.val, h⟩), e.2⟩
    else
      Sum.inr ⟨e.1.1.val, by have h1 := e.2; have h2 := e.1.2.isLt; omega⟩
  invFun
    | Sum.inl e => ⟨(e.1.1.castSucc, e.1.2.castSucc), e.2⟩
    | Sum.inr u => ⟨(u.castSucc, Fin.last N), u.isLt⟩
  left_inv e := by
    rcases e with ⟨⟨u, v⟩, huv⟩
    by_cases h : v.val < N
    · simp [h]
    · have hv : v = Fin.last N := Fin.ext (by have := v.isLt; simp only [Fin.val_last]; omega)
      subst hv
      simp [Fin.last]
  right_inv s := by
    cases s with
    | inl e =>
      rcases e with ⟨⟨u, v⟩, huv⟩
      simp [v.isLt]
    | inr u =>
      simp [Fin.last]

theorem card_edgePair (N : ℕ) : Fintype.card (EdgePair N) = N.choose 2 := by
  induction N with
  | zero =>
    rw [Nat.choose_zero_succ]
    refine Fintype.card_eq_zero_iff.mpr ⟨fun e => Fin.elim0 e.1.1⟩
  | succ N ih =>
    rw [Fintype.card_congr (edgePairSuccEquiv N), Fintype.card_sum, ih, Fintype.card_fin,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Canonical bijection between undirected edges on `Fin N` and input indices `Fin (N.choose 2)`. -/
noncomputable def edgeEquiv (N : ℕ) : EdgePair N ≃ Fin (N.choose 2) :=
  Fintype.equivFinOfCardEq (card_edgePair N)

/-- Symmetric, irreflexive adjacency lookup for an edge-bit vector `x : Fin (N.choose 2) → Bool`. -/
noncomputable def edgeBit {N : ℕ} (x : Fin (N.choose 2) → Bool) (u v : Fin N) : Bool :=
  if h : u < v then
    x (edgeEquiv N ⟨(u, v), h⟩)
  else if h' : v < u then
    x (edgeEquiv N ⟨(v, u), h'⟩)
  else
    false

theorem edgeBit_symm {N : ℕ} (x : Fin (N.choose 2) → Bool) (u v : Fin N) :
    edgeBit x u v = edgeBit x v u := by
  unfold edgeBit
  by_cases h : u < v
  · have h' : ¬ v < u := not_lt_of_gt h
    simp [h, h']
  · by_cases h' : v < u
    · simp [h, h']
    · simp [h, h']

theorem edgeBit_mono {N : ℕ} {x y : Fin (N.choose 2) → Bool} (hxy : x ≤ y) (u v : Fin N) :
    edgeBit x u v ≤ edgeBit y u v := by
  unfold edgeBit
  split_ifs
  · exact hxy _
  · exact hxy _
  · exact le_rfl

/-- The `k`-Clique Boolean function on `N`-vertex undirected graphs (`N.choose 2` edge bits):
returns `true` iff there exists a `k`-element vertex subset `S` whose pairs are all edges. -/
noncomputable def cliqueFn (N k : ℕ) (x : Fin (N.choose 2) → Bool) : Bool :=
  open Classical in
  decide (∃ S : Finset (Fin N), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → edgeBit x u v = true)

theorem cliqueFn_monotone (N k : ℕ) {x y : Fin (N.choose 2) → Bool} (hxy : x ≤ y) :
    cliqueFn N k x ≤ cliqueFn N k y := by
  classical
  unfold cliqueFn
  by_cases hx : ∃ S : Finset (Fin N), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → edgeBit x u v = true
  · rcases hx with ⟨S, hScard, hSedge⟩
    have hy : ∃ S : Finset (Fin N), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → edgeBit y u v = true :=
      ⟨S, hScard, fun u hu v hv hne =>
        Bool.eq_true_of_true_le (hSedge u hu v hv hne ▸ edgeBit_mono hxy u v)⟩
    simp [hy]
  · simp [hx]

/-- Positive test graph `posGraph S`: edges are precisely pairs inside `S`. -/
noncomputable def posGraph {N : ℕ} (S : Finset (Fin N)) : Fin (N.choose 2) → Bool :=
  open Classical in
  fun e =>
    let p := (edgeEquiv N).symm e
    decide (p.1.1 ∈ S ∧ p.1.2 ∈ S)

theorem edgeBit_posGraph {N : ℕ} (S : Finset (Fin N)) {u v : Fin N} (hne : u ≠ v) :
    edgeBit (posGraph S) u v = true ↔ u ∈ S ∧ v ∈ S := by
  classical
  unfold edgeBit posGraph
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h]
  · have hn : ¬ u < v := not_lt_of_gt h
    simp [hn, h, and_comm]

theorem cliqueFn_posGraph {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k) :
    cliqueFn N k (posGraph S) = true := by
  classical
  unfold cliqueFn
  rw [decide_eq_true_iff]
  refine ⟨S, hS, fun u hu v hv hne => ?_⟩
  exact (edgeBit_posGraph S hne).mpr ⟨hu, hv⟩

/-- Negative test graph `negGraph χ` for a `q`-coloring `χ : Fin N → Fin q`: complete
multipartite graph with edge `{u, v}` iff `χ u ≠ χ v`. -/
noncomputable def negGraph {N q : ℕ} (χ : Fin N → Fin q) : Fin (N.choose 2) → Bool :=
  fun e =>
    let p := (edgeEquiv N).symm e
    decide (χ p.1.1 ≠ χ p.1.2)

theorem edgeBit_negGraph {N q : ℕ} (χ : Fin N → Fin q) {u v : Fin N} (hne : u ≠ v) :
    edgeBit (negGraph χ) u v = true ↔ χ u ≠ χ v := by
  unfold edgeBit negGraph
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h]
  · have hn : ¬ u < v := not_lt_of_gt h
    simp [hn, h, ne_comm]

theorem cliqueFn_negGraph {N k : ℕ} (hk : 1 ≤ k) (χ : Fin N → Fin (k - 1)) :
    cliqueFn N k (negGraph χ) = false := by
  classical
  unfold cliqueFn
  rw [decide_eq_false_iff_not]
  rintro ⟨S, hScard, hSedge⟩
  have hinj : Set.InjOn χ (S : Set (Fin N)) := by
    intro u hu v hv hEq
    by_contra hne
    exact (edgeBit_negGraph χ hne).mp (hSedge u hu v hv hne) hEq
  have hle : S.card ≤ (Finset.univ : Finset (Fin (k - 1))).card := by
    calc S.card = (S.image χ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_le_card (Finset.subset_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Indicator of the vertex-clique on `A ⊆ Fin N` evaluated on edge vector `x`. -/
noncomputable def evalClique {N : ℕ} (A : Finset (Fin N)) (x : Fin (N.choose 2) → Bool) : Bool :=
  open Classical in
  decide (∀ u ∈ A, ∀ v ∈ A, u ≠ v → edgeBit x u v = true)

/-- Disjunction of vertex-clique indicators over a family `M` of vertex sets. -/
noncomputable def evalFamily {N : ℕ} (M : Finset (Finset (Fin N)))
    (x : Fin (N.choose 2) → Bool) : Bool :=
  open Classical in
  decide (∃ A ∈ M, evalClique A x = true)

/-- Cleanliness invariant for Razborov approximators: every set has cardinality `≤ ℓ` and is
never a singleton (singletons evaluate identically to `∅` on every graph). -/
def IsClean {N : ℕ} (ℓ : ℕ) (M : Finset (Finset (Fin N))) : Prop :=
  ∀ A ∈ M, (A = ∅ ∨ 2 ≤ A.card) ∧ A.card ≤ ℓ

theorem evalClique_posGraph_of_clean {N : ℕ} {A S : Finset (Fin N)}
    (hA : A = ∅ ∨ 2 ≤ A.card) :
    evalClique A (posGraph S) = true ↔ A ⊆ S := by
  classical
  unfold evalClique
  rw [decide_eq_true_iff]
  constructor
  · intro h u hu
    rcases hA with rfl | h2
    · exact (Finset.notMem_empty u hu).elim
    · have hne : (A.erase u).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hu]
        omega
      obtain ⟨v, hv⟩ := hne
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      have hvA : v ∈ A := (Finset.mem_erase.mp hv).2
      exact ((edgeBit_posGraph S hvu.symm).mp (h u hu v hvA hvu.symm)).1
  · intro hsub u hu v hv hne
    exact (edgeBit_posGraph S hne).mpr ⟨hsub hu, hsub hv⟩

theorem evalClique_negGraph {N q : ℕ} (A : Finset (Fin N)) (χ : Fin N → Fin q) :
    evalClique A (negGraph χ) = true ↔ Set.InjOn χ (A : Set (Fin N)) := by
  classical
  unfold evalClique
  rw [decide_eq_true_iff]
  constructor
  · intro h u hu v hv hEq
    by_contra hne
    exact (edgeBit_negGraph χ hne).mp (h u hu v hv hne) hEq
  · intro hinj u hu v hv hne
    exact (edgeBit_negGraph χ hne).mpr fun hEq => hne (hinj hu hv hEq)

theorem evalClique_cleanCore {N : ℕ} (C : Finset (Fin N)) (x : Fin (N.choose 2) → Bool) :
    evalClique (if C.card ≤ 1 then ∅ else C) x = evalClique C x := by
  classical
  split_ifs with h
  · simp only [evalClique, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, decide_true]
    symm
    rw [decide_eq_true_iff]
    intro u hu v hv hne
    have hcard : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, hne⟩
    omega
  · rfl

/-! ### Exact Counting Lemmas for Negative & Positive Plucking Errors -/

private theorem pow_sub_pow_mul_le (a b : ℕ) (hb : b ≤ a) :
    ∀ d : ℕ, a * (a ^ d - (a - b) ^ d) ≤ d * b * a ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : (a - b) ^ d ≤ a ^ d := Nat.pow_le_pow_left (Nat.sub_le a b) d
    have hsplit : a ^ (d + 1) - (a - b) ^ (d + 1) =
        b * (a - b) ^ d + a * (a ^ d - (a - b) ^ d) := by
      rw [pow_succ', pow_succ']
      have h1 : (a - b) * (a - b) ^ d ≤ a * (a - b) ^ d :=
        Nat.mul_le_mul_right _ (Nat.sub_le a b)
      have h2 : a * (a - b) ^ d ≤ a * a ^ d := Nat.mul_le_mul_left _ hle
      have h3 : (a - b) * (a - b) ^ d + b * (a - b) ^ d = a * (a - b) ^ d := by
        rw [← add_mul, Nat.sub_add_cancel hb]
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [hsplit, mul_add]
    have hterm1 : a * (b * (a - b) ^ d) ≤ b * a ^ (d + 1) := by
      calc a * (b * (a - b) ^ d) = b * (a * (a - b) ^ d) := by ring
        _ ≤ b * (a * a ^ d) := Nat.mul_le_mul_left b (Nat.mul_le_mul_left a hle)
        _ = b * a ^ (d + 1) := by rw [pow_succ']
    have hterm2 : a * (a * (a ^ d - (a - b) ^ d)) ≤ d * b * a ^ (d + 1) := by
      calc a * (a * (a ^ d - (a - b) ^ d))
          ≤ a * (d * b * a ^ d) := Nat.mul_le_mul_left a ih
        _ = d * b * (a * a ^ d) := by ring
        _ = d * b * a ^ (d + 1) := by rw [pow_succ']
    calc a * (b * (a - b) ^ d) + a * (a * (a ^ d - (a - b) ^ d))
        ≤ b * a ^ (d + 1) + d * b * a ^ (d + 1) := Nat.add_le_add hterm1 hterm2
      _ = (d + 1) * b * a ^ (d + 1) := by ring

private theorem pow_le_descFactorial {q ℓ c : ℕ} :
    ∀ d : ℕ, c + d ≤ ℓ → (q - ℓ) ^ d ≤ (q - c).descFactorial d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hcd
    rw [pow_succ', Nat.descFactorial_succ]
    refine Nat.mul_le_mul ?_ (ih (by omega))
    omega

private theorem card_agreesOutside {N q : ℕ} (U : Finset (Fin N)) (χ₀ : Fin N → Fin q) :
    (Finset.univ.filter fun χ : Fin N → Fin q => ∀ v : Fin N, v ∉ U → χ v = χ₀ v).card =
      q ^ U.card := by
  classical
  have hbij :
      (Finset.univ.filter fun χ : Fin N → Fin q => ∀ v : Fin N, v ∉ U → χ v = χ₀ v).card =
        (Finset.univ : Finset (U → Fin q)).card := by
    refine Finset.card_bij (fun χ _ => fun v : U => χ v.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro χ₁ h₁ χ₂ h₂ hEq
      have ha₁ := (Finset.mem_filter.mp h₁).2
      have ha₂ := (Finset.mem_filter.mp h₂).2
      funext v
      by_cases hv : v ∈ U
      · exact congrFun hEq ⟨v, hv⟩
      · rw [ha₁ v hv, ha₂ v hv]
    · intro f _
      refine ⟨fun v => if hv : v ∈ U then f ⟨v, hv⟩ else χ₀ v, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun v hv => by simp [hv]⟩
      · funext v
        simp [v.2]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

private theorem card_badPetal_bound {N q ℓ : ℕ} (hq : 1 ≤ q) (hℓq : 2 * ℓ ^ 2 ≤ q)
    (C P : Finset (Fin N)) (hdisj : Disjoint C P) (hsize : C.card + P.card ≤ ℓ)
    (χ₀ : Fin N → Fin q) (hInjC : Set.InjOn χ₀ (C : Set (Fin N))) :
    2 * (Finset.univ.filter fun g : P → Fin q =>
      ¬ Set.InjOn (fun v => if hv : v ∈ P then g ⟨v, hv⟩ else χ₀ v)
          ((C ∪ P : Finset (Fin N)) : Set (Fin N))).card ≤ q ^ P.card := by
  classical
  let extG : (P → Fin q) → (Fin N → Fin q) :=
    fun g v => if hv : v ∈ P then g ⟨v, hv⟩ else χ₀ v
  let BadP : Finset (P → Fin q) :=
    Finset.univ.filter fun g => ¬ Set.InjOn (extG g) ((C ∪ P : Finset (Fin N)) : Set (Fin N))
  let GoodP : Finset (P → Fin q) :=
    Finset.univ.filter fun g => Set.InjOn (extG g) ((C ∪ P : Finset (Fin N)) : Set (Fin N))
  have hTotal : GoodP.card + BadP.card = q ^ P.card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (P → Fin q)))
      (p := fun g => Set.InjOn (extG g) ((C ∪ P : Finset (Fin N)) : Set (Fin N)))
    simpa [GoodP, BadP, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using h1
  let Avail : Finset (Fin q) := Finset.univ \ C.image χ₀
  have hAvailCard : Fintype.card Avail = q - C.card := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_image_of_injOn hInjC, Finset.card_univ, Fintype.card_fin]
  have hGoodGe : (q - C.card).descFactorial P.card ≤ GoodP.card := by
    have hcardEmb : (Finset.univ : Finset (P ↪ Avail)).card = (q - C.card).descFactorial P.card := by
      rw [Finset.card_univ, Fintype.card_embedding_eq, hAvailCard, Fintype.card_coe]
    rw [← hcardEmb]
    refine Finset.card_le_card_of_injOn (fun e : P ↪ Avail => fun v : P => (e v).1) ?_ ?_
    · intro e _
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro u hu v hv hEq
      have hu' : u ∈ C ∨ u ∈ P := by simpa using hu
      have hv' : v ∈ C ∨ v ∈ P := by simpa using hv
      rcases hu' with huC | huP <;> rcases hv' with hvC | hvP
      · have huNP : u ∉ P := Finset.disjoint_left.mp hdisj huC
        have hvNP : v ∉ P := Finset.disjoint_left.mp hdisj hvC
        simp only [extG, huNP, hvNP, ↓reduceDIte] at hEq
        exact hInjC huC hvC hEq
      · have huNP : u ∉ P := Finset.disjoint_left.mp hdisj huC
        simp only [extG, huNP, hvP, ↓reduceDIte] at hEq
        have hmem : (e ⟨v, hvP⟩).1 ∈ Avail := (e ⟨v, hvP⟩).2
        have hnot : (e ⟨v, hvP⟩).1 ∉ C.image χ₀ := (Finset.mem_sdiff.mp hmem).2
        exact (hnot (Finset.mem_image.mpr ⟨u, huC, hEq⟩)).elim
      · have hvNP : v ∉ P := Finset.disjoint_left.mp hdisj hvC
        simp only [extG, huP, hvNP, ↓reduceDIte] at hEq
        have hmem : (e ⟨u, huP⟩).1 ∈ Avail := (e ⟨u, huP⟩).2
        have hnot : (e ⟨u, huP⟩).1 ∉ C.image χ₀ := (Finset.mem_sdiff.mp hmem).2
        exact (hnot (Finset.mem_image.mpr ⟨v, hvC, hEq.symm⟩)).elim
      · simp only [extG, huP, hvP, ↓reduceDIte] at hEq
        have hSub : e ⟨u, huP⟩ = e ⟨v, hvP⟩ := Subtype.ext hEq
        exact congrArg Subtype.val (e.injective hSub)
    · intro e₁ _ e₂ _ hEq
      ext v
      exact congrArg Fin.val (congrFun hEq v)
  have hPowLe : (q - ℓ) ^ P.card ≤ GoodP.card :=
    le_trans (pow_le_descFactorial P.card hsize) hGoodGe
  have hBadLe : BadP.card ≤ q ^ P.card - (q - ℓ) ^ P.card := by omega
  have hℓle : ℓ ≤ q := by nlinarith
  have hMul : q * BadP.card ≤ P.card * ℓ * q ^ P.card :=
    le_trans (Nat.mul_le_mul_left q hBadLe) (pow_sub_pow_mul_le q ℓ hℓle P.card)
  have hPℓ : P.card * ℓ ≤ ℓ ^ 2 := by
    have hPle : P.card ≤ ℓ := by omega
    calc P.card * ℓ ≤ ℓ * ℓ := Nat.mul_le_mul_right ℓ hPle
      _ = ℓ ^ 2 := by ring
  have h2q : q * (2 * BadP.card) ≤ q * q ^ P.card := by
    calc q * (2 * BadP.card) = 2 * (q * BadP.card) := by ring
      _ ≤ 2 * (P.card * ℓ * q ^ P.card) := Nat.mul_le_mul_left 2 hMul
      _ = (2 * (P.card * ℓ)) * q ^ P.card := by ring
      _ ≤ (2 * ℓ ^ 2) * q ^ P.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hPℓ)
      _ ≤ q * q ^ P.card := Nat.mul_le_mul_right _ hℓq
  exact Nat.le_of_mul_le_mul_left h2q (by omega)

private def extBadSet {N q : ℕ} (U : Finset (Fin N)) (χ₀ : Fin N → Fin q)
    (S : Finset (Finset (Fin N))) : Finset (Fin N → Fin q) :=
  open Classical in
  Finset.univ.filter fun χ =>
    (∀ v : Fin N, v ∉ U → χ v = χ₀ v) ∧ ∀ A ∈ S, ¬ Set.InjOn χ (A : Set (Fin N))

private theorem card_extBadSet_bound {N q ℓ : ℕ} (hq : 1 ≤ q) (hℓq : 2 * ℓ ^ 2 ≤ q)
    (C : Finset (Fin N)) :
    ∀ (S : Finset (Finset (Fin N))) (U : Finset (Fin N)) (χ₀ : Fin N → Fin q),
      Disjoint C U →
      Set.InjOn χ₀ (C : Set (Fin N)) →
      (∀ A ∈ S, C ⊆ A) →
      (∀ A ∈ S, A \ C ⊆ U) →
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = C) →
      (∀ A ∈ S, A.card ≤ ℓ) →
      2 ^ S.card * (extBadSet U χ₀ S).card ≤ q ^ U.card := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro U χ₀ _ _ _ _ _ _
    simp only [Finset.card_empty, pow_zero, one_mul, extBadSet, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true]
    exact le_of_eq (card_agreesOutside U χ₀)
  | @insert A S hAS ih =>
    intro U χ₀ hCU hInjC hCsub hPsub hSun hSize
    let P : Finset (Fin N) := A \ C
    have hAC : C ⊆ A := hCsub A (Finset.mem_insert_self A S)
    have hPU : P ⊆ U := hPsub A (Finset.mem_insert_self A S)
    have hCP : Disjoint C P := Finset.disjoint_sdiff
    have hCUP : C ∪ P = A := Finset.union_sdiff_of_subset hAC
    have hCPcard : C.card + P.card ≤ ℓ := by
      rw [← Finset.card_union_of_disjoint hCP, hCUP]
      exact hSize A (Finset.mem_insert_self A S)
    let extG : (P → Fin q) → (Fin N → Fin q) :=
      fun g v => if hv : v ∈ P then g ⟨v, hv⟩ else χ₀ v
    let BadP : Finset (P → Fin q) :=
      Finset.univ.filter fun g => ¬ Set.InjOn (extG g) ((C ∪ P : Finset (Fin N)) : Set (Fin N))
    let proj : (Fin N → Fin q) → (P → Fin q) := fun χ v => χ v.1
    have hMaps : ∀ χ ∈ extBadSet U χ₀ (insert A S), proj χ ∈ BadP := by
      intro χ hχ
      rcases Finset.mem_filter.mp hχ with ⟨_, hAgree, hBadAll⟩
      have hBadA : ¬ Set.InjOn χ (A : Set (Fin N)) := hBadAll A (Finset.mem_insert_self A S)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hInj => hBadA ?_⟩
      rw [← hCUP]
      intro u hu v hv hEq
      have heqU : extG (proj χ) u = χ u := by
        by_cases huP : u ∈ P
        · simp [extG, proj, huP]
        · have huC : u ∈ C := by
            rcases Finset.mem_union.mp hu with h | h
            · exact h
            · exact (huP h).elim
          have huNU : u ∉ U := Finset.disjoint_left.mp hCU huC
          simp [extG, huP, hAgree u huNU]
      have heqV : extG (proj χ) v = χ v := by
        by_cases hvP : v ∈ P
        · simp [extG, proj, hvP]
        · have hvC : v ∈ C := by
            rcases Finset.mem_union.mp hv with h | h
            · exact h
            · exact (hvP h).elim
          have hvNU : v ∉ U := Finset.disjoint_left.mp hCU hvC
          simp [extG, hvP, hAgree v hvNU]
      exact hInj hu hv (by rw [heqU, heqV, hEq])
    have hFiberSum := Finset.card_eq_sum_card_fiberwise hMaps
    have hStep : ∀ g ∈ BadP,
        2 ^ S.card * ((extBadSet U χ₀ (insert A S)).filter fun χ => proj χ = g).card ≤
          q ^ (U \ P).card := by
      intro g _
      have hSubExt : ((extBadSet U χ₀ (insert A S)).filter fun χ => proj χ = g) ⊆
          extBadSet (U \ P) (extG g) S := by
        intro χ hχ
        rcases Finset.mem_filter.mp hχ with ⟨hχMem, hProj⟩
        rcases Finset.mem_filter.mp hχMem with ⟨_, hAgree, hBadAll⟩
        rw [extBadSet, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, fun B hBS => hBadAll B (Finset.mem_insert_of_mem hBS)⟩
        intro v hv
        by_cases hvP : v ∈ P
        · have := congrFun hProj ⟨v, hvP⟩
          simpa [extG, proj, hvP] using this
        · have hvNU : v ∉ U := by
            intro hvU
            exact hv (Finset.mem_sdiff.mpr ⟨hvU, hvP⟩)
          simp [extG, hvP, hAgree v hvNU]
      have hInjCg : Set.InjOn (extG g) (C : Set (Fin N)) := by
        intro u hu v hv hEq
        have huNP : u ∉ P := Finset.disjoint_left.mp hCP hu
        have hvNP : v ∉ P := Finset.disjoint_left.mp hCP hv
        simp only [extG, huNP, hvNP, ↓reduceDIte] at hEq
        exact hInjC hu hv hEq
      have hSubU' : ∀ B ∈ S, B \ C ⊆ U \ P := by
        intro B hBS v hv
        have hvU : v ∈ U := hPsub B (Finset.mem_insert_of_mem hBS) hv
        refine Finset.mem_sdiff.mpr ⟨hvU, fun hvP => ?_⟩
        have hBA : B ≠ A := fun hEq => hAS (hEq ▸ hBS)
        have hInt := hSun B (Finset.mem_insert_of_mem hBS) A (Finset.mem_insert_self A S) hBA
        have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
        have hvNC : v ∉ C := (Finset.mem_sdiff.mp hv).2
        have hvA : v ∈ A := (Finset.mem_sdiff.mp hvP).1
        have hvC : v ∈ C := hInt ▸ Finset.mem_inter.mpr ⟨hvB, hvA⟩
        exact hvNC hvC
      have hIH := ih (U \ P) (extG g)
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hCU)
        hInjCg
        (fun B hBS => hCsub B (Finset.mem_insert_of_mem hBS))
        hSubU'
        (fun B₁ h₁ B₂ h₂ hne =>
          hSun B₁ (Finset.mem_insert_of_mem h₁) B₂ (Finset.mem_insert_of_mem h₂) hne)
        (fun B hBS => hSize B (Finset.mem_insert_of_mem hBS))
      exact le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hSubExt)) hIH
    have hBadPetal := card_badPetal_bound hq hℓq C P hCP hCPcard χ₀ hInjC
    have hCardSplit : P.card + (U \ P).card = U.card := by
      rw [Finset.card_sdiff_of_subset hPU]
      have hle := Finset.card_le_card hPU
      omega
    rw [Finset.card_insert_of_notMem hAS, pow_succ']
    calc 2 * 2 ^ S.card * (extBadSet U χ₀ (insert A S)).card
        = 2 * (∑ g ∈ BadP, 2 ^ S.card *
            ((extBadSet U χ₀ (insert A S)).filter fun χ => proj χ = g).card) := by
          rw [hFiberSum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => by ring
      _ ≤ 2 * (∑ _g ∈ BadP, q ^ (U \ P).card) :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum hStep)
      _ = (2 * BadP.card) * q ^ (U \ P).card := by simp [mul_assoc]
      _ ≤ q ^ P.card * q ^ (U \ P).card := Nat.mul_le_mul_right _ hBadPetal
      _ = q ^ U.card := by rw [← pow_add, hCardSplit]

/-- Bad `(k - 1)`-colorings introduced when plucking a `p`-sunflower `S` to its core `C`:
colorings rainbow on `C` yet non-rainbow on every petal `A ∈ S`. -/
noncomputable def badPluckSet (N q : ℕ) (S : Finset (Finset (Fin N))) (C : Finset (Fin N)) :
    Finset (Fin N → Fin q) :=
  open Classical in
  Finset.univ.filter fun χ =>
    Set.InjOn χ (C : Set (Fin N)) ∧ ∀ A ∈ S, ¬ Set.InjOn χ (A : Set (Fin N))

/-- **Single-Pluck Negative Error Bound:**
If `2 * ℓ^2 ≤ q` and `S` is a `p`-sunflower of sets of size `≤ ℓ` with core `C`, then at most a
`2^(-p)` fraction of all `q`-colorings of `Fin N` are rainbow on `C` yet non-rainbow on all `A ∈ S`. -/
theorem card_badPluckSet_bound {N q ℓ p : ℕ} (hq : 1 ≤ q) (hℓq : 2 * ℓ ^ 2 ≤ q)
    (S : Finset (Finset (Fin N))) (C : Finset (Fin N))
    (hcard : S.card = p) (hsub : ∀ A ∈ S, C ⊆ A)
    (hdisj : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = C)
    (hsize : ∀ A ∈ S, A.card ≤ ℓ) :
    2 ^ p * (badPluckSet N q S C).card ≤ q ^ N := by
  classical
  let InjC : Finset (C → Fin q) := Finset.univ.filter Function.Injective
  let projC : (Fin N → Fin q) → (C → Fin q) := fun χ v => χ v.1
  have hMaps : ∀ χ ∈ badPluckSet N q S C, projC χ ∈ InjC := by
    intro χ hχ
    have hInj := (Finset.mem_filter.mp hχ).2.1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun u v hEq => Subtype.ext (hInj u.2 v.2 hEq)⟩
  have hFiberSum := Finset.card_eq_sum_card_fiberwise hMaps
  let U : Finset (Fin N) := Finset.univ \ C
  have hStep : ∀ h ∈ InjC,
      2 ^ p * ((badPluckSet N q S C).filter fun χ => projC χ = h).card ≤ q ^ U.card := by
    intro h hh
    have hInjH : Function.Injective h := (Finset.mem_filter.mp hh).2
    let χh : Fin N → Fin q := fun v => if hv : v ∈ C then h ⟨v, hv⟩ else ⟨0, hq⟩
    have hSub : ((badPluckSet N q S C).filter fun χ => projC χ = h) ⊆ extBadSet U χh S := by
      intro χ hχ
      rcases Finset.mem_filter.mp hχ with ⟨hBad, hProj⟩
      have hAll := (Finset.mem_filter.mp hBad).2.2
      rw [extBadSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, hAll⟩
      intro v hv
      have hvC : v ∈ C := by
        by_contra hnot
        exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
      have := congrFun hProj ⟨v, hvC⟩
      simpa [χh, projC, hvC] using this
    have hInjCh : Set.InjOn χh (C : Set (Fin N)) := by
      intro u hu v hv hEq
      have hu' : u ∈ C := hu
      have hv' : v ∈ C := hv
      simp only [χh, hu', hv', ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hInjH hEq)
    have hBound := card_extBadSet_bound hq hℓq C S U χh Finset.disjoint_sdiff hInjCh
      hsub (fun A _ => Finset.sdiff_subset_sdiff (Finset.subset_univ A) (Finset.Subset.refl C))
      hdisj hsize
    rw [hcard] at hBound
    exact le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hSub)) hBound
  have hInjCard : InjC.card ≤ q ^ C.card := by
    calc InjC.card ≤ (Finset.univ : Finset (C → Fin q)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = q ^ C.card := by simp
  have hNsplit : C.card + U.card = N := by
    have hle : C.card ≤ N := by
      simpa using Finset.card_le_card (Finset.subset_univ C)
    have hUc : U.card = N - C.card := by
      simp [U, Finset.card_sdiff_of_subset (Finset.subset_univ C)]
    omega
  calc 2 ^ p * (badPluckSet N q S C).card
      = ∑ h ∈ InjC, 2 ^ p * ((badPluckSet N q S C).filter fun χ => projC χ = h).card := by
        rw [hFiberSum, Finset.mul_sum]
    _ ≤ ∑ _h ∈ InjC, q ^ U.card := Finset.sum_le_sum hStep
    _ = InjC.card * q ^ U.card := by simp
    _ ≤ q ^ C.card * q ^ U.card := Nat.mul_le_mul_right _ hInjCard
    _ = q ^ N := by rw [← pow_add, hNsplit]

/-- Every vertex set `A` of size `≤ ℓ` is rainbow on at least half of all `q`-colorings when
`2 * ℓ^2 ≤ q`. -/
theorem card_rainbow_ge_half {N q ℓ : ℕ} (hq : 1 ≤ q) (hℓq : 2 * ℓ ^ 2 ≤ q)
    (A : Finset (Fin N)) (hA : A.card ≤ ℓ) :
    q ^ N ≤ 2 * (Finset.univ.filter fun χ : Fin N → Fin q =>
      Set.InjOn χ (A : Set (Fin N))).card := by
  classical
  have hBad := card_badPluckSet_bound (N := N) (q := q) (ℓ := ℓ) (p := 1) hq hℓq {A} ∅
    (Finset.card_singleton A)
    (fun _ _ => Finset.empty_subset _)
    (fun B₁ h₁ B₂ h₂ hne => by
      rw [Finset.mem_singleton] at h₁ h₂
      exact (hne (h₁.trans h₂.symm)).elim)
    (fun B hB => by
      rw [Finset.mem_singleton] at hB
      exact hB ▸ hA)
  have hEq : badPluckSet N q {A} ∅ =
      Finset.univ.filter (fun χ : Fin N → Fin q => ¬ Set.InjOn χ (A : Set (Fin N))) := by
    ext χ
    simp [badPluckSet, Set.injOn_empty]
  rw [hEq, pow_one] at hBad
  have hSum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N → Fin q)))
    (p := fun χ => Set.InjOn χ (A : Set (Fin N)))
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hSum
  omega

/-- Positive test distribution: all `k`-element subsets of `Fin N`. -/
def posTestSet (N k : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard k

theorem card_posTestSet (N k : ℕ) : (posTestSet N k).card = N.choose k := by
  simp [posTestSet]

private theorem choose_sub_antitone {N k : ℕ} (hkN : k ≤ N) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ k → (N - b).choose (k - b) ≤ (N - a).choose (k - a) := by
  intro a b hab
  induction b with
  | zero =>
    intro _
    have ha : a = 0 := by omega
    subst ha
    exact le_rfl
  | succ b ih =>
    intro hb
    by_cases heq : a = b + 1
    · subst heq; exact le_rfl
    · have hab' : a ≤ b := by omega
      have hstep : (N - (b + 1)).choose (k - (b + 1)) ≤ (N - b).choose (k - b) := by
        have hN : N - b = (N - (b + 1)) + 1 := by omega
        have hk : k - b = (k - (b + 1)) + 1 := by omega
        rw [hN, hk, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
      exact le_trans hstep (ih hab' (by omega))

private theorem card_posTestSet_superset {N k : ℕ} (T : Finset (Fin N)) :
    ((posTestSet N k).filter fun S => T ⊆ S).card =
      if T.card ≤ k then (N - T.card).choose (k - T.card) else 0 := by
  classical
  split_ifs with hTk
  · have hbij :
        ((posTestSet N k).filter fun S => T ⊆ S).card =
          ((Finset.univ \ T).powersetCard (k - T.card)).card := by
      refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSpos, hTS⟩
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hSpos).2
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Finset.Subset.refl T), ?_⟩
        rw [Finset.card_sdiff_of_subset hTS, hScard]
      · intro S₁ h₁ S₂ h₂ hEq
        have hT₁ := (Finset.mem_filter.mp h₁).2
        have hT₂ := (Finset.mem_filter.mp h₂).2
        rw [← Finset.union_sdiff_of_subset hT₁, ← Finset.union_sdiff_of_subset hT₂, hEq]
      · intro R hR
        rcases Finset.mem_powersetCard.mp hR with ⟨hRsub, hRcard⟩
        have hDisj : Disjoint T R :=
          Finset.disjoint_of_subset_right hRsub Finset.disjoint_sdiff
        refine ⟨T ∪ R, ?_, Finset.union_sdiff_cancel_left hDisj⟩
        rw [Finset.mem_filter, posTestSet, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hDisj, hRcard]
        omega
    rw [hbij, Finset.card_powersetCard]
    have hle : T.card ≤ N := by simpa using Finset.card_le_card (Finset.subset_univ T)
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ T)]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hTS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have := Finset.card_le_card hTS
    omega

/-! ### Razborov Approximator Gate Algebra (`ApproxGate`, `pluck`, `approxOr`, `approxAnd`) -/

/-- An `(ℓ, p)`-approximator gate family of clean vertex-cliques on `Fin N`, bounded in size by
the Erdős–Rado threshold `m = ℓ! * (p - 1)^ℓ`. -/
structure ApproxGate (N ℓ p : ℕ) where
  family : Finset (Finset (Fin N))
  clean : IsClean ℓ family
  card_le : family.card ≤ ℓ.factorial * (p - 1) ^ ℓ

/-- Repeatedly pluck `p`-sunflowers from a clean family `F` until `F.card ≤ ℓ! * (p - 1)^ℓ`. -/
noncomputable def pluck {N : ℕ} (ℓ p : ℕ) (hp : 2 ≤ p)
    (F : Finset (Finset (Fin N))) (hF : IsClean ℓ F) : ApproxGate N ℓ p :=
  if hle : F.card ≤ ℓ.factorial * (p - 1) ^ ℓ then
    ⟨F, hF, hle⟩
  else
    let hlt : ℓ.factorial * (p - 1) ^ ℓ < F.card := Nat.lt_of_not_ge hle
    let hSun := erdos_rado_sunflower_lemma ℓ p hp F (fun A hA => (hF A hA).2) hlt
    let S := Classical.choose hSun
    let hSspec := Classical.choose_spec hSun
    let C := Classical.choose hSspec.2.2
    let C' := if C.card ≤ 1 then ∅ else C
    let F' := insert C' (F \ S)
    have hCsub : ∀ A ∈ S, C ⊆ A := by
      intro A hA
      have hne : (S.erase A).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hA, hSspec.2.1]
        omega
      obtain ⟨B, hB⟩ := hne
      have hBA : B ≠ A := (Finset.mem_erase.mp hB).1
      have hBS : B ∈ S := (Finset.mem_erase.mp hB).2
      have hInt := Classical.choose_spec hSspec.2.2 A hA B hBS hBA.symm
      change Classical.choose hSspec.2.2 ⊆ A
      rw [← hInt]
      exact Finset.inter_subset_left
    have hF'clean : IsClean ℓ F' := by
      intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hXrest
      · have hSne : S.Nonempty := by
          rw [← Finset.card_pos, hSspec.2.1]; omega
        obtain ⟨A, hA⟩ := hSne
        have hCle : C.card ≤ ℓ := le_trans (Finset.card_le_card (hCsub A hA)) (hF A (hSspec.1 hA)).2
        dsimp only [C']
        split_ifs with hC1
        · exact ⟨Or.inl rfl, by simp⟩
        · exact ⟨Or.inr (by omega), hCle⟩
      · exact hF X (Finset.mem_sdiff.mp hXrest).1
    have _hDec : F'.card < F.card := by
      have hSsub : S ⊆ F := hSspec.1
      have hScard : S.card = p := hSspec.2.1
      have hPle : p ≤ F.card := hScard ▸ Finset.card_le_card hSsub
      have h1 : F'.card ≤ (F \ S).card + 1 := Finset.card_insert_le _ _
      rw [Finset.card_sdiff_of_subset hSsub, hScard] at h1
      omega
    pluck ℓ p hp F' hF'clean
termination_by F.card

/-- Plucking never loses positive test instances (`k`-cliques). -/
theorem pluck_pos_sound {N : ℕ} (ℓ p : ℕ) (hp : 2 ≤ p) :
    ∀ (F : Finset (Finset (Fin N))) (hF : IsClean ℓ F) (S_pos : Finset (Fin N)),
      evalFamily F (posGraph S_pos) = true →
      evalFamily (pluck ℓ p hp F hF).family (posGraph S_pos) = true := by
  classical
  intro F
  induction hN : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    intro hF S_pos hEval
    rw [pluck]
    split_ifs with hle
    · exact hEval
    · set hlt : ℓ.factorial * (p - 1) ^ ℓ < F.card := Nat.lt_of_not_ge hle
      set hSun := erdos_rado_sunflower_lemma ℓ p hp F (fun A hA => (hF A hA).2) hlt
      set S := Classical.choose hSun
      set hSspec := Classical.choose_spec hSun
      set C := Classical.choose hSspec.2.2
      set C' := if C.card ≤ 1 then ∅ else C
      set F' := insert C' (F \ S)
      have hCsub : ∀ A ∈ S, C ⊆ A := by
        intro A hA
        have hne : (S.erase A).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hA, hSspec.2.1]; omega
        obtain ⟨B, hB⟩ := hne
        have hInt := Classical.choose_spec hSspec.2.2 A hA B
          (Finset.mem_erase.mp hB).2 (Finset.mem_erase.mp hB).1.symm
        change Classical.choose hSspec.2.2 ⊆ A
        rw [← hInt]
        exact Finset.inter_subset_left
      have hF'lt : F'.card < n := by
        have h1 : F'.card ≤ (F \ S).card + 1 := Finset.card_insert_le _ _
        have hPle : p ≤ F.card := hSspec.2.1 ▸ Finset.card_le_card hSspec.1
        rw [Finset.card_sdiff_of_subset hSspec.1, hSspec.2.1] at h1
        omega
      have hEval' : evalFamily F' (posGraph S_pos) = true := by
        unfold evalFamily at hEval ⊢
        rw [decide_eq_true_iff] at hEval ⊢
        rcases hEval with ⟨A, hAF, hAeval⟩
        by_cases hAS : A ∈ S
        · refine ⟨C', Finset.mem_insert_self C' (F \ S), ?_⟩
          have hASub : A ⊆ S_pos := (evalClique_posGraph_of_clean (hF A hAF).1).mp hAeval
          have hC'sub : C' ⊆ S_pos := by
            dsimp only [C']
            split_ifs
            · exact Finset.empty_subset S_pos
            · exact Finset.Subset.trans (hCsub A hAS) hASub
          have hC'clean : C' = ∅ ∨ 2 ≤ C'.card := by
            dsimp only [C']
            split_ifs with hC1
            · exact Or.inl rfl
            · exact Or.inr (by omega)
          exact (evalClique_posGraph_of_clean hC'clean).mpr hC'sub
        · exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hAF, hAS⟩), hAeval⟩
      exact ih F'.card hF'lt F' rfl _ S_pos hEval'

/-- Plucking adds at most `(F.card - m) * q^N / 2^p` false positives on `q`-colorings. -/
theorem pluck_neg_error {N q : ℕ} (ℓ p : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) (hℓq : 2 * ℓ ^ 2 ≤ q) :
    ∀ (F : Finset (Finset (Fin N))) (hF : IsClean ℓ F),
      ∃ E : Finset (Fin N → Fin q),
        2 ^ p * E.card ≤ (F.card - ℓ.factorial * (p - 1) ^ ℓ) * q ^ N ∧
        ∀ χ : Fin N → Fin q, χ ∉ E →
          evalFamily (pluck ℓ p hp F hF).family (negGraph χ) = true →
          evalFamily F (negGraph χ) = true := by
  classical
  intro F
  induction hN : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    intro hF
    rw [pluck]
    split_ifs with hle
    · exact ⟨∅, by simp, fun _ _ h => h⟩
    · set hlt : ℓ.factorial * (p - 1) ^ ℓ < F.card := Nat.lt_of_not_ge hle
      set hSun := erdos_rado_sunflower_lemma ℓ p hp F (fun A hA => (hF A hA).2) hlt
      set S := Classical.choose hSun
      set hSspec := Classical.choose_spec hSun
      set C := Classical.choose hSspec.2.2
      set C' := if C.card ≤ 1 then ∅ else C
      set F' := insert C' (F \ S)
      have hCsub : ∀ A ∈ S, C ⊆ A := by
        intro A hA
        have hne : (S.erase A).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hA, hSspec.2.1]; omega
        obtain ⟨B, hB⟩ := hne
        have hInt := Classical.choose_spec hSspec.2.2 A hA B
          (Finset.mem_erase.mp hB).2 (Finset.mem_erase.mp hB).1.symm
        change Classical.choose hSspec.2.2 ⊆ A
        rw [← hInt]
        exact Finset.inter_subset_left
      have hF'le : F'.card + 1 ≤ F.card := by
        have h1 : F'.card ≤ (F \ S).card + 1 := Finset.card_insert_le _ _
        have hPle : p ≤ F.card := hSspec.2.1 ▸ Finset.card_le_card hSspec.1
        rw [Finset.card_sdiff_of_subset hSspec.1, hSspec.2.1] at h1
        omega
      have hF'lt : F'.card < n := by omega
      obtain ⟨E₂, hE₂card, hE₂sound⟩ := ih F'.card hF'lt F' rfl _
      let E₁ : Finset (Fin N → Fin q) := badPluckSet N q S C
      have hE₁card : 2 ^ p * E₁.card ≤ q ^ N :=
        card_badPluckSet_bound hq hℓq S C hSspec.2.1 hCsub
          (Classical.choose_spec hSspec.2.2)
          (fun A hA => (hF A (hSspec.1 hA)).2)
      refine ⟨E₁ ∪ E₂, ?_, ?_⟩
      · have hSteps : (F'.card - ℓ.factorial * (p - 1) ^ ℓ) + 1 ≤
            n - ℓ.factorial * (p - 1) ^ ℓ := by omega
        calc 2 ^ p * (E₁ ∪ E₂).card
            ≤ 2 ^ p * (E₁.card + E₂.card) := Nat.mul_le_mul_left _ (Finset.card_union_le E₁ E₂)
          _ = 2 ^ p * E₁.card + 2 ^ p * E₂.card := by ring
          _ ≤ q ^ N + (F'.card - ℓ.factorial * (p - 1) ^ ℓ) * q ^ N :=
              Nat.add_le_add hE₁card hE₂card
          _ = ((F'.card - ℓ.factorial * (p - 1) ^ ℓ) + 1) * q ^ N := by ring
          _ ≤ (n - ℓ.factorial * (p - 1) ^ ℓ) * q ^ N :=
              Nat.mul_le_mul_right _ hSteps
      · intro χ hnotE hEvalOut
        have hnotE₁ : χ ∉ E₁ := fun h => hnotE (Finset.mem_union_left E₂ h)
        have hnotE₂ : χ ∉ E₂ := fun h => hnotE (Finset.mem_union_right E₁ h)
        have hEvalF' := hE₂sound χ hnotE₂ hEvalOut
        unfold evalFamily at hEvalF' ⊢
        rw [decide_eq_true_iff] at hEvalF' ⊢
        rcases hEvalF' with ⟨B, hBF', hBeval⟩
        rcases Finset.mem_insert.mp hBF' with rfl | hBrest
        · rw [evalClique_cleanCore, evalClique_negGraph] at hBeval
          have hNotAllBad : ¬ ∀ A ∈ S, ¬ Set.InjOn χ (A : Set (Fin N)) := by
            intro hall
            exact hnotE₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBeval, hall⟩)
          push Not at hNotAllBad
          obtain ⟨A, hAS, hAinj⟩ := hNotAllBad
          exact ⟨A, hSspec.1 hAS, (evalClique_negGraph A χ).mpr hAinj⟩
        · exact ⟨B, (Finset.mem_sdiff.mp hBrest).1, hBeval⟩

/-- Approximate OR gate: `pluck (M₁ ∪ M₂)`. -/
noncomputable def approxOr {N ℓ p : ℕ} (hp : 2 ≤ p)
    (G₁ G₂ : ApproxGate N ℓ p) : ApproxGate N ℓ p :=
  pluck ℓ p hp (G₁.family ∪ G₂.family) (fun A hA => by
    rcases Finset.mem_union.mp hA with h₁ | h₂
    · exact G₁.clean A h₁
    · exact G₂.clean A h₂)

/-- Raw AND product before plucking: `{ A ∪ B | A ∈ M₁, B ∈ M₂, |A ∪ B| ≤ ℓ }`. -/
noncomputable def rawAnd {N : ℕ} (ℓ : ℕ) (M₁ M₂ : Finset (Finset (Fin N))) :
    Finset (Finset (Fin N)) :=
  open Classical in
  ((M₁ ×ˢ M₂).image (fun p => p.1 ∪ p.2)).filter (fun A => A.card ≤ ℓ)

theorem rawAnd_clean {N ℓ : ℕ} {M₁ M₂ : Finset (Finset (Fin N))}
    (h₁ : IsClean ℓ M₁) (h₂ : IsClean ℓ M₂) :
    IsClean ℓ (rawAnd ℓ M₁ M₂) := by
  classical
  intro X hX
  rcases Finset.mem_filter.mp hX with ⟨hIm, hCard⟩
  rcases Finset.mem_image.mp hIm with ⟨⟨A, B⟩, hAB, rfl⟩
  rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
  refine ⟨?_, hCard⟩
  rcases (h₁ A hA).1 with rfl | hA2
  · rcases (h₂ B hB).1 with rfl | hB2
    · exact Or.inl (by simp)
    · exact Or.inr (by simpa using hB2)
  · exact Or.inr (le_trans hA2 (Finset.card_le_card Finset.subset_union_left))

/-- Approximate AND gate: `pluck (rawAnd ℓ M₁ M₂)`. -/
noncomputable def approxAnd {N ℓ p : ℕ} (hp : 2 ≤ p)
    (G₁ G₂ : ApproxGate N ℓ p) : ApproxGate N ℓ p :=
  pluck ℓ p hp (rawAnd ℓ G₁.family G₂.family) (rawAnd_clean G₁.clean G₂.clean)

theorem approxOr_pos_sound {N ℓ p : ℕ} (hp : 2 ≤ p)
    (G₁ G₂ : ApproxGate N ℓ p) (S : Finset (Fin N))
    (h : evalFamily G₁.family (posGraph S) = true ∨ evalFamily G₂.family (posGraph S) = true) :
    evalFamily (approxOr hp G₁ G₂).family (posGraph S) = true := by
  classical
  apply pluck_pos_sound ℓ p hp
  unfold evalFamily at h ⊢
  rw [decide_eq_true_iff]
  rcases h with h₁ | h₂
  · rw [decide_eq_true_iff] at h₁
    rcases h₁ with ⟨A, hA, hEv⟩
    exact ⟨A, Finset.mem_union_left _ hA, hEv⟩
  · rw [decide_eq_true_iff] at h₂
    rcases h₂ with ⟨A, hA, hEv⟩
    exact ⟨A, Finset.mem_union_right _ hA, hEv⟩

theorem approxOr_neg_error {N q ℓ p : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) (hℓq : 2 * ℓ ^ 2 ≤ q)
    (G₁ G₂ : ApproxGate N ℓ p) :
    ∃ E : Finset (Fin N → Fin q),
      2 ^ p * E.card ≤ (ℓ.factorial * (p - 1) ^ ℓ) ^ 2 * q ^ N ∧
      ∀ χ : Fin N → Fin q, χ ∉ E →
        evalFamily (approxOr hp G₁ G₂).family (negGraph χ) = true →
        evalFamily G₁.family (negGraph χ) = true ∨ evalFamily G₂.family (negGraph χ) = true := by
  classical
  set m := ℓ.factorial * (p - 1) ^ ℓ
  obtain ⟨E, hEcard, hEsound⟩ := pluck_neg_error (q := q) ℓ p hp hq hℓq (G₁.family ∪ G₂.family) _
  refine ⟨E, ?_, ?_⟩
  · have hUnion : (G₁.family ∪ G₂.family).card - m ≤ m ^ 2 := by
      have h1 : (G₁.family ∪ G₂.family).card ≤ G₁.family.card + G₂.family.card :=
        Finset.card_union_le _ _
      have h2 : (G₁.family ∪ G₂.family).card - m ≤ m := by
        have := G₁.card_le; have := G₂.card_le; omega
      have h3 : m ≤ m ^ 2 := by nlinarith
      exact le_trans h2 h3
    exact le_trans hEcard (Nat.mul_le_mul_right _ hUnion)
  · intro χ hnotE hEv
    have hU := hEsound χ hnotE hEv
    unfold evalFamily at hU ⊢
    rw [decide_eq_true_iff] at hU
    rcases hU with ⟨A, hAU, hAev⟩
    rcases Finset.mem_union.mp hAU with h₁ | h₂
    · exact Or.inl (decide_eq_true_iff.mpr ⟨A, h₁, hAev⟩)
    · exact Or.inr (decide_eq_true_iff.mpr ⟨A, h₂, hAev⟩)

theorem approxAnd_pos_error {N k ℓ p : ℕ} (hp : 2 ≤ p) (hkN : k ≤ N)
    (G₁ G₂ : ApproxGate N ℓ p) :
    ∃ E : Finset (Finset (Fin N)),
      E ⊆ posTestSet N k ∧
      E.card ≤ (ℓ.factorial * (p - 1) ^ ℓ) ^ 2 * (N - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
      ∀ S ∈ posTestSet N k, S ∉ E →
        evalFamily G₁.family (posGraph S) = true →
        evalFamily G₂.family (posGraph S) = true →
        evalFamily (approxAnd hp G₁ G₂).family (posGraph S) = true := by
  classical
  set m := ℓ.factorial * (p - 1) ^ ℓ
  let bigPairs : Finset (Finset (Fin N) × Finset (Fin N)) :=
    (G₁.family ×ˢ G₂.family).filter fun ab => ℓ + 1 ≤ (ab.1 ∪ ab.2).card
  let E : Finset (Finset (Fin N)) :=
    bigPairs.biUnion fun ab => (posTestSet N k).filter fun S => ab.1 ∪ ab.2 ⊆ S
  refine ⟨E, ?_, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_biUnion.mp hS with ⟨_, _, hSf⟩
    exact (Finset.mem_filter.mp hSf).1
  · have hEach : ∀ ab ∈ bigPairs,
        ((posTestSet N k).filter fun S => ab.1 ∪ ab.2 ⊆ S).card ≤
          (N - (ℓ + 1)).choose (k - (ℓ + 1)) := by
      intro ab hab
      have hge : ℓ + 1 ≤ (ab.1 ∪ ab.2).card := (Finset.mem_filter.mp hab).2
      rw [card_posTestSet_superset]
      split_ifs with hle
      · exact choose_sub_antitone hkN hge hle
      · exact Nat.zero_le _
    have hBigCard : bigPairs.card ≤ m ^ 2 := by
      calc bigPairs.card ≤ (G₁.family ×ˢ G₂.family).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = G₁.family.card * G₂.family.card := Finset.card_product _ _
        _ ≤ m * m := Nat.mul_le_mul G₁.card_le G₂.card_le
        _ = m ^ 2 := by ring
    calc E.card ≤ ∑ ab ∈ bigPairs, ((posTestSet N k).filter fun S => ab.1 ∪ ab.2 ⊆ S).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ab ∈ bigPairs, (N - (ℓ + 1)).choose (k - (ℓ + 1)) := Finset.sum_le_sum hEach
      _ = bigPairs.card * (N - (ℓ + 1)).choose (k - (ℓ + 1)) := by simp
      _ ≤ m ^ 2 * (N - (ℓ + 1)).choose (k - (ℓ + 1)) := Nat.mul_le_mul_right _ hBigCard
  · intro S hSpos hSnotE h₁ h₂
    apply pluck_pos_sound ℓ p hp
    unfold evalFamily at h₁ h₂ ⊢
    rw [decide_eq_true_iff] at h₁ h₂ ⊢
    rcases h₁ with ⟨A, hA, hAev⟩
    rcases h₂ with ⟨B, hB, hBev⟩
    have hAS : A ⊆ S := (evalClique_posGraph_of_clean (G₁.clean A hA).1).mp hAev
    have hBS : B ⊆ S := (evalClique_posGraph_of_clean (G₂.clean B hB).1).mp hBev
    have hABS : A ∪ B ⊆ S := Finset.union_subset hAS hBS
    have hABle : (A ∪ B).card ≤ ℓ := by
      by_contra hgt
      have hge : ℓ + 1 ≤ (A ∪ B).card := by omega
      have hMemE : S ∈ E := Finset.mem_biUnion.mpr
        ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hB⟩, hge⟩,
          Finset.mem_filter.mpr ⟨hSpos, hABS⟩⟩
      exact hSnotE hMemE
    have hABmem : A ∪ B ∈ rawAnd ℓ G₁.family G₂.family := by
      rw [rawAnd, Finset.mem_filter]
      exact ⟨Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, rfl⟩, hABle⟩
    have hABclean := (rawAnd_clean G₁.clean G₂.clean (A ∪ B) hABmem).1
    exact ⟨A ∪ B, hABmem, (evalClique_posGraph_of_clean hABclean).mpr hABS⟩

theorem approxAnd_neg_error {N q ℓ p : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) (hℓq : 2 * ℓ ^ 2 ≤ q)
    (G₁ G₂ : ApproxGate N ℓ p) :
    ∃ E : Finset (Fin N → Fin q),
      2 ^ p * E.card ≤ (ℓ.factorial * (p - 1) ^ ℓ) ^ 2 * q ^ N ∧
      ∀ χ : Fin N → Fin q, χ ∉ E →
        evalFamily (approxAnd hp G₁ G₂).family (negGraph χ) = true →
        evalFamily G₁.family (negGraph χ) = true ∧ evalFamily G₂.family (negGraph χ) = true := by
  classical
  set m := ℓ.factorial * (p - 1) ^ ℓ
  obtain ⟨E, hEcard, hEsound⟩ := pluck_neg_error (q := q) ℓ p hp hq hℓq
    (rawAnd ℓ G₁.family G₂.family) (rawAnd_clean G₁.clean G₂.clean)
  refine ⟨E, ?_, ?_⟩
  · have hRawCard : (rawAnd ℓ G₁.family G₂.family).card ≤ m ^ 2 := by
      calc (rawAnd ℓ G₁.family G₂.family).card
          ≤ ((G₁.family ×ˢ G₂.family).image (fun ab => ab.1 ∪ ab.2)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ (G₁.family ×ˢ G₂.family).card := Finset.card_image_le
        _ = G₁.family.card * G₂.family.card := Finset.card_product _ _
        _ ≤ m * m := Nat.mul_le_mul G₁.card_le G₂.card_le
        _ = m ^ 2 := by ring
    exact le_trans hEcard (Nat.mul_le_mul_right _ (le_trans (Nat.sub_le _ _) hRawCard))
  · intro χ hnotE hEv
    have hRaw := hEsound χ hnotE hEv
    unfold evalFamily at hRaw ⊢
    rw [decide_eq_true_iff] at hRaw
    rcases hRaw with ⟨X, hXraw, hXev⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hXraw).1 with ⟨⟨A, B⟩, hAB, rfl⟩
    rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    have hInjAB : Set.InjOn χ ((A ∪ B : Finset (Fin N)) : Set (Fin N)) :=
      (evalClique_negGraph (A ∪ B) χ).mp hXev
    have hInjA : Set.InjOn χ (A : Set (Fin N)) :=
      hInjAB.mono (by simp)
    have hInjB : Set.InjOn χ (B : Set (Fin N)) :=
      hInjAB.mono (by simp)
    exact ⟨decide_eq_true_iff.mpr ⟨A, hA, (evalClique_negGraph A χ).mpr hInjA⟩,
           decide_eq_true_iff.mpr ⟨B, hB, (evalClique_negGraph B χ).mpr hInjB⟩⟩

/-! ### Program-Level Approximation Induction & Razborov Lower Bound Theorems -/

private noncomputable def approxConst {N ℓ p : ℕ} (hp : 2 ≤ p) (b : Bool) : ApproxGate N ℓ p :=
  match b with
  | false => ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
  | true => ⟨{∅}, fun A hA => by
      rw [Finset.mem_singleton] at hA
      subst hA
      exact ⟨Or.inl rfl, Nat.zero_le _⟩, by
      rw [Finset.card_singleton]
      exact Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))⟩

private noncomputable def approxInput {N ℓ p : ℕ} (hℓ : 2 ≤ ℓ) (hp : 2 ≤ p)
    (e : Fin (N.choose 2)) : ApproxGate N ℓ p :=
  let ep := (edgeEquiv N).symm e
  let A : Finset (Fin N) := {ep.1.1, ep.1.2}
  ⟨{A}, fun X hX => by
    rw [Finset.mem_singleton] at hX
    subst hX
    have hne : ep.1.1 ≠ ep.1.2 := ne_of_lt ep.2
    have hcard : A.card = 2 := Finset.card_pair hne
    exact ⟨Or.inr (by omega), by omega⟩, by
    rw [Finset.card_singleton]
    exact Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))⟩

private theorem evalFamily_approxInput {N ℓ p : ℕ} (hℓ : 2 ≤ ℓ) (hp : 2 ≤ p)
    (e : Fin (N.choose 2)) (x : Fin (N.choose 2) → Bool) :
    evalFamily (approxInput hℓ hp e).family x = x e := by
  classical
  unfold evalFamily approxInput
  simp only [Finset.mem_singleton, exists_eq_left]
  set ep := (edgeEquiv N).symm e
  have hlt : ep.1.1 < ep.1.2 := ep.2
  have hne : ep.1.1 ≠ ep.1.2 := ne_of_lt hlt
  have hEq : evalClique {ep.1.1, ep.1.2} x = x e := by
    unfold evalClique
    cases hxe : x e
    · rw [decide_eq_false_iff_not]
      intro hall
      have h1 := hall ep.1.1 (by simp) ep.1.2 (by simp) hne
      unfold edgeBit at h1
      simp only [hlt, ↓reduceDIte] at h1
      have h2 : edgeEquiv N ⟨(ep.1.1, ep.1.2), hlt⟩ = e := by
        simp [ep]
      rw [h2, hxe] at h1
      cases h1
    · rw [decide_eq_true_iff]
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hBit : edgeBit x ep.1.1 ep.1.2 = true := by
        unfold edgeBit
        simp only [hlt, ↓reduceDIte]
        have h2 : edgeEquiv N ⟨(ep.1.1, ep.1.2), hlt⟩ = e := by
          simp [ep]
        rw [h2, hxe]
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hBit
      · rw [edgeBit_symm]; exact hBit
      · exact (huv rfl).elim
  rw [hEq]
  cases x e <;> rfl

private theorem wire_lastCases_last {α : Sort*} {n g : ℕ} (a : α) (f : Wire n g → α) :
    Wire.lastCases a f (.gate (Fin.last g)) = a := by
  simp [Wire.lastCases]

private theorem wire_lastCases_castSucc {α : Sort*} {n g : ℕ} (a : α) (f : Wire n g → α)
    (w : Wire n g) : Wire.lastCases a f w.castSucc = f w := by
  cases w <;> simp [Wire.lastCases]

private theorem program_approx_exists {N k ℓ p : ℕ}
    (hℓ : 2 ≤ ℓ) (hp : 2 ≤ p) (hkN : k ≤ N) (hℓq : 2 * ℓ ^ 2 ≤ k - 1) :
    ∀ {g : ℕ} (P : Program Monotone.signature (N.choose 2) g),
      ∃ (approx : Wire (N.choose 2) g → ApproxGate N ℓ p)
        (EPos : Finset (Finset (Fin N)))
        (ENeg : Finset (Fin N → Fin (k - 1))),
        EPos.card ≤ Monotone.programBinaryCount P *
          ((ℓ.factorial * (p - 1) ^ ℓ) ^ 2 * (N - (ℓ + 1)).choose (k - (ℓ + 1))) ∧
        2 ^ p * ENeg.card ≤ Monotone.programBinaryCount P *
          ((ℓ.factorial * (p - 1) ^ ℓ) ^ 2 * (k - 1) ^ N) ∧
        (∀ S ∈ posTestSet N k, S ∉ EPos → ∀ w : Wire (N.choose 2) g,
          P.trace Monotone.interpretation (posGraph S) w = true →
          evalFamily (approx w).family (posGraph S) = true) ∧
        (∀ χ : Fin N → Fin (k - 1), χ ∉ ENeg → ∀ w : Wire (N.choose 2) g,
          evalFamily (approx w).family (negGraph χ) = true →
          P.trace Monotone.interpretation (negGraph χ) w = true) := by
  classical
  have hq : 1 ≤ k - 1 := by nlinarith
  set m := ℓ.factorial * (p - 1) ^ ℓ
  intro g P
  induction P with
  | empty =>
    refine ⟨fun w => match w with | .input e => approxInput hℓ hp e | .gate j => Fin.elim0 j,
      ∅, ∅, by simp, by simp, ?_, ?_⟩
    · intro S _ _ w hw
      cases w with
      | input e =>
        simpa [evalFamily_approxInput] using hw
      | gate j => exact Fin.elim0 j
    · intro χ _ w hw
      cases w with
      | input e =>
        simpa [evalFamily_approxInput] using hw
      | gate j => exact Fin.elim0 j
  | @gate g P line ih =>
    obtain ⟨approx, EPos, ENeg, hEPosCard, hENegCard, hPosSound, hNegSound⟩ := ih
    rcases line with ⟨op, wires⟩
    cases op with
    | const b =>
      let approx' : Wire (N.choose 2) (g + 1) → ApproxGate N ℓ p :=
        Wire.lastCases (approxConst hp b) approx
      refine ⟨approx', EPos, ENeg, ?_, ?_, ?_, ?_⟩
      · simpa [Monotone.programBinaryCount] using hEPosCard
      · simpa [Monotone.programBinaryCount] using hENegCard
      · intro S hS hnotE w hw
        cases w using Wire.lastCases with
        | last =>
          simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval,
            Monotone.interpretation] at hw
          subst hw
          simp [approx', wire_lastCases_last, approxConst, evalFamily, evalClique]
        | castSucc w' =>
          simp only [Program.trace_gate_castSucc] at hw
          simpa [approx', wire_lastCases_castSucc] using hPosSound S hS hnotE w' hw
      · intro χ hnotE w hw
        cases w using Wire.lastCases with
        | last =>
          simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval,
            Monotone.interpretation]
          cases b
          · simp [approx', wire_lastCases_last, approxConst, evalFamily] at hw
          · rfl
        | castSucc w' =>
          simp only [Program.trace_gate_castSucc]
          exact hNegSound χ hnotE w' (by simpa [approx', wire_lastCases_castSucc] using hw)
    | or =>
      let G₁ := approx (wires 0)
      let G₂ := approx (wires 1)
      let Gnew := approxOr hp G₁ G₂
      obtain ⟨ENegStep, hENegStepCard, hENegStepSound⟩ :=
        approxOr_neg_error (q := k - 1) hp hq hℓq G₁ G₂
      let approx' : Wire (N.choose 2) (g + 1) → ApproxGate N ℓ p :=
        Wire.lastCases Gnew approx
      refine ⟨approx', EPos, ENeg ∪ ENegStep, ?_, ?_, ?_, ?_⟩
      · simp only [Monotone.programBinaryCount]
        calc EPos.card ≤ Monotone.programBinaryCount P * (m ^ 2 * (N - (ℓ + 1)).choose (k - (ℓ + 1))) :=
              hEPosCard
          _ ≤ (Monotone.programBinaryCount P + 1) * (m ^ 2 * (N - (ℓ + 1)).choose (k - (ℓ + 1))) :=
              Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)
      · simp only [Monotone.programBinaryCount]
        calc 2 ^ p * (ENeg ∪ ENegStep).card
            ≤ 2 ^ p * (ENeg.card + ENegStep.card) :=
              Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
          _ = 2 ^ p * ENeg.card + 2 ^ p * ENegStep.card := by ring
          _ ≤ Monotone.programBinaryCount P * (m ^ 2 * (k - 1) ^ N) + m ^ 2 * (k - 1) ^ N :=
              Nat.add_le_add hENegCard hENegStepCard
          _ = (Monotone.programBinaryCount P + 1) * (m ^ 2 * (k - 1) ^ N) := by ring
      · intro S hS hnotE w hw
        cases w using Wire.lastCases with
        | last =>
          simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval,
            Monotone.interpretation, Function.comp_apply, Bool.or_eq_true] at hw
          dsimp only [approx']
          rw [wire_lastCases_last]
          apply approxOr_pos_sound hp G₁ G₂ S
          rcases hw with h0 | h1
          · exact Or.inl (hPosSound S hS hnotE (wires 0) h0)
          · exact Or.inr (hPosSound S hS hnotE (wires 1) h1)
        | castSucc w' =>
          simp only [Program.trace_gate_castSucc] at hw
          simpa [approx', wire_lastCases_castSucc] using hPosSound S hS hnotE w' hw
      · intro χ hnotE w hw
        have hnot1 : χ ∉ ENeg := fun h => hnotE (Finset.mem_union_left _ h)
        have hnot2 : χ ∉ ENegStep := fun h => hnotE (Finset.mem_union_right _ h)
        cases w using Wire.lastCases with
        | last =>
          simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval,
            Monotone.interpretation, Function.comp_apply, Bool.or_eq_true]
          rcases hENegStepSound χ hnot2 (by simpa [approx', wire_lastCases_last] using hw) with h0 | h1
          · exact Or.inl (hNegSound χ hnot1 (wires 0) h0)
          · exact Or.inr (hNegSound χ hnot1 (wires 1) h1)
        | castSucc w' =>
          simp only [Program.trace_gate_castSucc]
          exact hNegSound χ hnot1 w' (by simpa [approx', wire_lastCases_castSucc] using hw)
    | and =>
      let G₁ := approx (wires 0)
      let G₂ := approx (wires 1)
      let Gnew := approxAnd hp G₁ G₂
      obtain ⟨EPosStep, _, hEPosStepCard, hEPosStepSound⟩ :=
        approxAnd_pos_error hp hkN G₁ G₂
      obtain ⟨ENegStep, hENegStepCard, hENegStepSound⟩ :=
        approxAnd_neg_error (q := k - 1) hp hq hℓq G₁ G₂
      let approx' : Wire (N.choose 2) (g + 1) → ApproxGate N ℓ p :=
        Wire.lastCases Gnew approx
      refine ⟨approx', EPos ∪ EPosStep, ENeg ∪ ENegStep, ?_, ?_, ?_, ?_⟩
      · simp only [Monotone.programBinaryCount]
        calc (EPos ∪ EPosStep).card
            ≤ EPos.card + EPosStep.card := Finset.card_union_le _ _
          _ ≤ Monotone.programBinaryCount P * (m ^ 2 * (N - (ℓ + 1)).choose (k - (ℓ + 1))) +
              m ^ 2 * (N - (ℓ + 1)).choose (k - (ℓ + 1)) :=
              Nat.add_le_add hEPosCard hEPosStepCard
          _ = (Monotone.programBinaryCount P + 1) *
              (m ^ 2 * (N - (ℓ + 1)).choose (k - (ℓ + 1))) := by ring
      · simp only [Monotone.programBinaryCount]
        calc 2 ^ p * (ENeg ∪ ENegStep).card
            ≤ 2 ^ p * (ENeg.card + ENegStep.card) :=
              Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
          _ = 2 ^ p * ENeg.card + 2 ^ p * ENegStep.card := by ring
          _ ≤ Monotone.programBinaryCount P * (m ^ 2 * (k - 1) ^ N) + m ^ 2 * (k - 1) ^ N :=
              Nat.add_le_add hENegCard hENegStepCard
          _ = (Monotone.programBinaryCount P + 1) * (m ^ 2 * (k - 1) ^ N) := by ring
      · intro S hS hnotE w hw
        have hnot1 : S ∉ EPos := fun h => hnotE (Finset.mem_union_left _ h)
        have hnot2 : S ∉ EPosStep := fun h => hnotE (Finset.mem_union_right _ h)
        cases w using Wire.lastCases with
        | last =>
          simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval,
            Monotone.interpretation, Function.comp_apply, Bool.and_eq_true] at hw
          dsimp only [approx']
          rw [wire_lastCases_last]
          exact hEPosStepSound S hS hnot2
            (hPosSound S hS hnot1 (wires 0) hw.1)
            (hPosSound S hS hnot1 (wires 1) hw.2)
        | castSucc w' =>
          simp only [Program.trace_gate_castSucc] at hw
          simpa [approx', wire_lastCases_castSucc] using hPosSound S hS hnot1 w' hw
      · intro χ hnotE w hw
        have hnot1 : χ ∉ ENeg := fun h => hnotE (Finset.mem_union_left _ h)
        have hnot2 : χ ∉ ENegStep := fun h => hnotE (Finset.mem_union_right _ h)
        cases w using Wire.lastCases with
        | last =>
          simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval,
            Monotone.interpretation, Function.comp_apply, Bool.and_eq_true]
          rcases hENegStepSound χ hnot2 (by simpa [approx', wire_lastCases_last] using hw) with ⟨h0, h1⟩
          exact ⟨hNegSound χ hnot1 (wires 0) h0, hNegSound χ hnot1 (wires 1) h1⟩
        | castSucc w' =>
          simp only [Program.trace_gate_castSucc]
          exact hNegSound χ hnot1 w' (by simpa [approx', wire_lastCases_castSucc] using hw)

private theorem pow_mul_choose_sub_le (N k : ℕ) (hkN : k ≤ N) :
    ∀ r : ℕ, r ≤ k → N ^ r * (N - r).choose (k - r) ≤ k ^ r * N.choose k := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hstep : (N - r) * (N - (r + 1)).choose (k - (r + 1)) =
        (k - r) * (N - r).choose (k - r) := by
      have hN : N - r = (N - (r + 1)) + 1 := by omega
      have hk : k - r = (k - (r + 1)) + 1 := by omega
      rw [hN, hk]
      have := Nat.add_one_mul_choose_eq (N - (r + 1)) (k - (r + 1))
      linarith
    have hcomp : N * (k - r) ≤ k * (N - r) := by
      have h1 : N * (k - r) + N * r = N * k := by
        rw [← mul_add, Nat.sub_add_cancel (by omega)]
      have h2 : k * (N - r) + k * r = k * N := by
        rw [← mul_add, Nat.sub_add_cancel (by omega)]
      have h3 : k * r ≤ N * r := Nat.mul_le_mul_right r hkN
      nlinarith
    have hkr_pos : 0 < k - r := by omega
    have hmain : (k - r) * (N ^ (r + 1) * (N - (r + 1)).choose (k - (r + 1))) ≤
        (k - r) * (k ^ (r + 1) * N.choose k) := by
      have hIH := ih (by omega)
      calc (k - r) * (N ^ (r + 1) * (N - (r + 1)).choose (k - (r + 1)))
          = N ^ r * (N * (k - r)) * (N - (r + 1)).choose (k - (r + 1)) := by
              rw [pow_succ]; ring
        _ ≤ N ^ r * (k * (N - r)) * (N - (r + 1)).choose (k - (r + 1)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcomp)
        _ = k * (N ^ r * ((N - r) * (N - (r + 1)).choose (k - (r + 1)))) := by ring
        _ = k * (N ^ r * ((k - r) * (N - r).choose (k - r))) := by rw [hstep]
        _ = (k - r) * (k * (N ^ r * (N - r).choose (k - r))) := by ring
        _ ≤ (k - r) * (k * (k ^ r * N.choose k)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hIH)
        _ = (k - r) * (k ^ (r + 1) * N.choose k) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmain hkr_pos

/-- **Razborov–Alon–Boppana Exact Monotone Circuit Lower Bound for `k`-Clique:**
For any parameters `N, k, ℓ, p` with `2 ≤ ℓ`, `2 ≤ p`, `ℓ + 1 ≤ k ≤ N`, and `2 * ℓ^2 ≤ k - 1`,
setting `m = ℓ! * (p - 1)^ℓ`, every monotone circuit `C` computing `cliqueFn N k` satisfies
either `N^(ℓ+1) ≤ C.binarySize * m^2 * k^(ℓ+1)` or `2^(p-1) ≤ C.binarySize * m^2`. -/
theorem razborov_clique_monotone_lower_bound {N k ℓ p : ℕ}
    (hℓ : 2 ≤ ℓ) (hp : 2 ≤ p) (hℓk : ℓ + 1 ≤ k) (hkN : k ≤ N) (hℓq : 2 * ℓ ^ 2 ≤ k - 1)
    (C : MonotoneCircuit (N.choose 2))
    (hC : ∀ x : Fin (N.choose 2) → Bool, C.eval x = cliqueFn N k x) :
    let m := ℓ.factorial * (p - 1) ^ ℓ
    N ^ (ℓ + 1) ≤ C.binarySize * m ^ 2 * k ^ (ℓ + 1) ∨
    2 ^ (p - 1) ≤ C.binarySize * m ^ 2 := by
  classical
  intro m
  have hq : 1 ≤ k - 1 := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨approx, EPos, ENeg, hEPosCard, hENegCard, hPosSound, hNegSound⟩ :=
    program_approx_exists hℓ hp hkN hℓq C.program
  let Mout := approx C.output
  by_cases hEmpty : Mout.family = ∅
  · left
    have hSub : posTestSet N k ⊆ EPos := by
      intro S hS
      by_contra hnotE
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hCtrue : C.program.trace Monotone.interpretation (posGraph S) C.output = true := by
        change C.eval (posGraph S) = true
        rw [hC, cliqueFn_posGraph S hScard]
      have hEv := hPosSound S hS hnotE C.output hCtrue
      simp [Mout, hEmpty, evalFamily] at hEv
    have hChooseLe : N.choose k ≤
        C.binarySize * (m ^ 2 * (N - (ℓ + 1)).choose (k - (ℓ + 1))) := by
      rw [← card_posTestSet]
      exact le_trans (Finset.card_le_card hSub) hEPosCard
    have hRatio := pow_mul_choose_sub_le N k hkN (ℓ + 1) hℓk
    have hPosChoose : 0 < (N - (ℓ + 1)).choose (k - (ℓ + 1)) :=
      Nat.choose_pos (by omega)
    have hMul : N ^ (ℓ + 1) * (N - (ℓ + 1)).choose (k - (ℓ + 1)) ≤
        (C.binarySize * m ^ 2 * k ^ (ℓ + 1)) * (N - (ℓ + 1)).choose (k - (ℓ + 1)) := by
      calc N ^ (ℓ + 1) * (N - (ℓ + 1)).choose (k - (ℓ + 1))
          ≤ k ^ (ℓ + 1) * N.choose k := hRatio
        _ ≤ k ^ (ℓ + 1) * (C.binarySize * (m ^ 2 * (N - (ℓ + 1)).choose (k - (ℓ + 1)))) :=
            Nat.mul_le_mul_left _ hChooseLe
        _ = (C.binarySize * m ^ 2 * k ^ (ℓ + 1)) * (N - (ℓ + 1)).choose (k - (ℓ + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hMul hPosChoose
  · right
    obtain ⟨A, hAM⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    let RainA : Finset (Fin N → Fin (k - 1)) :=
      Finset.univ.filter fun χ => Set.InjOn χ (A : Set (Fin N))
    have hRainSub : RainA ⊆ ENeg := by
      intro χ hχ
      by_contra hnotE
      have hInjA : Set.InjOn χ (A : Set (Fin N)) := (Finset.mem_filter.mp hχ).2
      have hEv : evalFamily Mout.family (negGraph χ) = true := by
        unfold evalFamily
        rw [decide_eq_true_iff]
        exact ⟨A, hAM, (evalClique_negGraph A χ).mpr hInjA⟩
      have hCtrue : C.eval (negGraph χ) = true := hNegSound χ hnotE C.output hEv
      rw [hC, cliqueFn_negGraph hk1 χ] at hCtrue
      cases hCtrue
    have hHalf := card_rainbow_ge_half hq hℓq A (Mout.clean A hAM).2
    have hENegGe : (k - 1) ^ N ≤ 2 * ENeg.card :=
      le_trans hHalf (Nat.mul_le_mul_left 2 (Finset.card_le_card hRainSub))
    have hPowSplit : 2 ^ p = 2 ^ (p - 1) * 2 := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    have hQpos : 0 < (k - 1) ^ N := Nat.pow_pos hq
    have hMul : 2 ^ (p - 1) * (k - 1) ^ N ≤ (C.binarySize * m ^ 2) * (k - 1) ^ N := by
      calc 2 ^ (p - 1) * (k - 1) ^ N
          ≤ 2 ^ (p - 1) * (2 * ENeg.card) := Nat.mul_le_mul_left _ hENegGe
        _ = 2 ^ p * ENeg.card := by rw [hPowSplit]; ring
        _ ≤ C.binarySize * (m ^ 2 * (k - 1) ^ N) := hENegCard
        _ = (C.binarySize * m ^ 2) * (k - 1) ^ N := by ring
    exact Nat.le_of_mul_le_mul_right hMul hQpos

private theorem factorial_le_pow_self : ∀ n : ℕ, n.factorial ≤ n ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (n + 1) (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ n) n))

private theorem linear_le_two_pow_from_six : ∀ t : ℕ, 6 ≤ t → 7 * t + 1 ≤ 2 ^ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h6 : t = 5
    · subst h6; norm_num
    · have ht6 : 6 ≤ t := by omega
      have h := ih ht6
      rw [pow_succ']
      omega

/-- **Exponential Monotone Circuit Lower Bound Family (`2^{Ω(N^{1/9} log N)}`):**
For every `t ≥ 6`, setting `N = 2^(9t+2)` and `k = 2^(2t+2)`, every monotone circuit computing
`cliqueFn N k` has at least `2^(t * 2^t)` binary gates (and hence total gates). -/
theorem razborov_clique_exp_family_lower (t : ℕ) (ht : 6 ≤ t)
    (C : MonotoneCircuit ((2 ^ (9 * t + 2)).choose 2))
    (hC : ∀ x, C.eval x = cliqueFn (2 ^ (9 * t + 2)) (2 ^ (2 * t + 2)) x) :
    2 ^ (t * 2 ^ t) ≤ C.binarySize ∧ 2 ^ (t * 2 ^ t) ≤ C.size := by
  let ℓ := 2 ^ t
  let p := 2 ^ (2 * t)
  let k := 2 ^ (2 * t + 2)
  let N := 2 ^ (9 * t + 2)
  have hℓ : 2 ≤ ℓ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp : 2 ≤ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hℓk : ℓ + 1 ≤ k := by
    have h1 : 2 ^ t < 2 ^ (2 * t + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hkN : k ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hℓq : 2 * ℓ ^ 2 ≤ k - 1 := by
    have h1 : 2 * ℓ ^ 2 = 2 ^ (2 * t + 1) := by
      dsimp only [ℓ]
      rw [← pow_mul, ← pow_succ']
      ring_nf
    have h2 : k = 2 * 2 ^ (2 * t + 1) := by
      dsimp only [k]
      rw [show 2 * t + 2 = (2 * t + 1) + 1 by omega, pow_succ']
    have h3 : 1 ≤ 2 ^ (2 * t + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hmLe : (ℓ.factorial * (p - 1) ^ ℓ) ^ 2 ≤ 2 ^ (6 * t * ℓ) := by
    have hfac : ℓ.factorial ≤ 2 ^ (t * ℓ) := by
      calc ℓ.factorial ≤ ℓ ^ ℓ := factorial_le_pow_self ℓ
        _ = (2 ^ t) ^ ℓ := rfl
        _ = 2 ^ (t * ℓ) := (pow_mul 2 t ℓ).symm
    have hpPow : (p - 1) ^ ℓ ≤ 2 ^ (2 * t * ℓ) := by
      calc (p - 1) ^ ℓ ≤ p ^ ℓ := Nat.pow_le_pow_left (Nat.sub_le p 1) ℓ
        _ = (2 ^ (2 * t)) ^ ℓ := rfl
        _ = 2 ^ (2 * t * ℓ) := (pow_mul 2 (2 * t) ℓ).symm
    have hprod : ℓ.factorial * (p - 1) ^ ℓ ≤ 2 ^ (3 * t * ℓ) := by
      calc ℓ.factorial * (p - 1) ^ ℓ
          ≤ 2 ^ (t * ℓ) * 2 ^ (2 * t * ℓ) := Nat.mul_le_mul hfac hpPow
        _ = 2 ^ (t * ℓ + 2 * t * ℓ) := (pow_add 2 _ _).symm
        _ = 2 ^ (3 * t * ℓ) := by ring_nf
    calc (ℓ.factorial * (p - 1) ^ ℓ) ^ 2
        ≤ (2 ^ (3 * t * ℓ)) ^ 2 := Nat.pow_le_pow_left hprod 2
      _ = 2 ^ (6 * t * ℓ) := by rw [← pow_mul]; ring_nf
  have hBin : 2 ^ (t * 2 ^ t) ≤ C.binarySize := by
    rcases razborov_clique_monotone_lower_bound (N := N) (k := k) (ℓ := ℓ) (p := p)
        hℓ hp hℓk hkN hℓq C hC with hCase1 | hCase2
    · have hNpow : N ^ (ℓ + 1) = (2 ^ (7 * t)) ^ (ℓ + 1) * k ^ (ℓ + 1) := by
        dsimp only [N, k]
        rw [← mul_pow, ← pow_add]
        ring_nf
      have hkPos : 0 < k ^ (ℓ + 1) := Nat.pow_pos (Nat.pow_pos (by norm_num))
      have hDiv : (2 ^ (7 * t)) ^ (ℓ + 1) ≤ C.binarySize * (ℓ.factorial * (p - 1) ^ ℓ) ^ 2 := by
        rw [hNpow] at hCase1
        exact Nat.le_of_mul_le_mul_right hCase1 hkPos
      have hPow2 : 2 ^ (6 * t * ℓ) * 2 ^ (t * ℓ) ≤ C.binarySize * 2 ^ (6 * t * ℓ) := by
        calc 2 ^ (6 * t * ℓ) * 2 ^ (t * ℓ)
            = 2 ^ (6 * t * ℓ + t * ℓ) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (7 * t * (ℓ + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
          _ = (2 ^ (7 * t)) ^ (ℓ + 1) := pow_mul 2 (7 * t) (ℓ + 1)
          _ ≤ C.binarySize * (ℓ.factorial * (p - 1) ^ ℓ) ^ 2 := hDiv
          _ ≤ C.binarySize * 2 ^ (6 * t * ℓ) := Nat.mul_le_mul_left _ hmLe
      rw [mul_comm (2 ^ (6 * t * ℓ))] at hPow2
      exact Nat.le_of_mul_le_mul_right hPow2 (Nat.pow_pos (by norm_num))
    · have hExp : 6 * t * ℓ + t * ℓ ≤ p - 1 := by
        have hLin := linear_le_two_pow_from_six t ht
        have hpEq : p = ℓ * ℓ := by
          dsimp only [p, ℓ]
          rw [← pow_add]
          ring_nf
        have h1 : 7 * t * ℓ + 1 ≤ ℓ * ℓ := by
          have hℓpos : 1 ≤ ℓ := by omega
          calc 7 * t * ℓ + 1 ≤ 7 * t * ℓ + ℓ := by omega
            _ = (7 * t + 1) * ℓ := by ring
            _ ≤ ℓ * ℓ := Nat.mul_le_mul_right ℓ hLin
        have h7 : 6 * t * ℓ + t * ℓ = 7 * t * ℓ := by ring
        omega
      have hPow2 : 2 ^ (t * ℓ) * 2 ^ (6 * t * ℓ) ≤ C.binarySize * 2 ^ (6 * t * ℓ) := by
        calc 2 ^ (t * ℓ) * 2 ^ (6 * t * ℓ)
            = 2 ^ (6 * t * ℓ + t * ℓ) := by rw [← pow_add, add_comm]
          _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) hExp
          _ ≤ C.binarySize * (ℓ.factorial * (p - 1) ^ ℓ) ^ 2 := hCase2
          _ ≤ C.binarySize * 2 ^ (6 * t * ℓ) := Nat.mul_le_mul_left _ hmLe
      exact Nat.le_of_mul_le_mul_right hPow2 (Nat.pow_pos (by norm_num))
  exact ⟨hBin, le_trans hBin C.binarySize_le_size⟩

/-- **Unconditional Super-Polynomial Monotone Circuit Lower Bound for `k`-Clique:**
For every polynomial degree `d : ℕ`, there exist `N` and `k` such that every monotone circuit
computing `cliqueFn N k` has size strictly exceeding both `N^d` and `(N.choose 2)^d`
(super-polynomial in the input bit-length `N.choose 2`). -/
theorem razborov_clique_superpoly_monotone_lower :
    ∀ d : ℕ, ∃ N k : ℕ, ∀ C : MonotoneCircuit (N.choose 2),
      (∀ x, C.eval x = cliqueFn N k x) →
      (N.choose 2) ^ d < C.binarySize ∧ N ^ d < C.size := by
  intro d
  let t : ℕ := max 6 (22 * d + 1)
  have ht6 : 6 ≤ t := le_max_left _ _
  have htd : 22 * d + 1 ≤ t := le_max_right _ _
  refine ⟨2 ^ (9 * t + 2), 2 ^ (2 * t + 2), fun C hC => ?_⟩
  obtain ⟨hBin, hSize⟩ := razborov_clique_exp_family_lower t ht6 C hC
  have htPow : t < 2 ^ t := Nat.lt_two_pow_self
  have hExpLt : (18 * t + 4) * d < t * 2 ^ t := by
    have h1 : 18 * t + 4 ≤ 22 * t := by omega
    calc (18 * t + 4) * d ≤ (22 * t) * d := Nat.mul_le_mul_right d h1
      _ = t * (22 * d) := by ring
      _ < t * 2 ^ t := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hChooseLe : (2 ^ (9 * t + 2)).choose 2 ≤ (2 ^ (9 * t + 2)) ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact Nat.div_le_self _ 2 |>.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have hInpLt : ((2 ^ (9 * t + 2)).choose 2) ^ d < C.binarySize := by
    calc ((2 ^ (9 * t + 2)).choose 2) ^ d
        ≤ ((2 ^ (9 * t + 2)) ^ 2) ^ d := Nat.pow_le_pow_left hChooseLe d
      _ = 2 ^ ((18 * t + 4) * d) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ < 2 ^ (t * 2 ^ t) := Nat.pow_lt_pow_right (by norm_num) hExpLt
      _ ≤ C.binarySize := hBin
  have hNLt : (2 ^ (9 * t + 2)) ^ d < C.size := by
    have hNexp : (9 * t + 2) * d < t * 2 ^ t := by nlinarith
    calc (2 ^ (9 * t + 2)) ^ d
        = 2 ^ ((9 * t + 2) * d) := (pow_mul 2 _ _).symm
      _ < 2 ^ (t * 2 ^ t) := Nat.pow_lt_pow_right (by norm_num) hNexp
      _ ≤ C.size := hSize
  exact ⟨hInpLt, hNLt⟩

/-- **Concrete Cryptographic-Scale Monotone Floor (`2^128 < C.binarySize`, in fact `2^384 ≤`):**
Every monotone Boolean circuit computing `2^14`-Clique on `2^56`-vertex graphs requires at least
`2^384` binary gates (strictly exceeding `2^128`). -/
theorem razborov_clique_concrete_128bit_floor
    (C : MonotoneCircuit ((2 ^ 56).choose 2))
    (hC : ∀ x, C.eval x = cliqueFn (2 ^ 56) (2 ^ 14) x) :
    2 ^ 128 < C.binarySize ∧ 2 ^ 384 ≤ C.binarySize ∧ 2 ^ 128 < C.size := by
  have h := razborov_clique_exp_family_lower 6 (le_refl 6) C hC
  have h384 : 2 ^ 384 ≤ C.binarySize := by
    have heq : 6 * 2 ^ 6 = 384 := by norm_num
    rw [heq] at h
    exact h.1
  have h128 : (2 : ℕ) ^ 128 < (2 : ℕ) ^ 384 :=
    pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) (by decide : 128 < 384)
  exact ⟨lt_of_lt_of_le h128 h384, h384, lt_of_lt_of_le (lt_of_lt_of_le h128 h384) C.binarySize_le_size⟩

/-! ## Part 4: Berkowitz's Slice-Function `NOT`-Gate Isolation Theorem (1982) -/

/-- Hamming weight of an `n`-bit Boolean vector `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- A Boolean function `f : (Fin n → Bool) → Bool` is a *`t`-slice function* if it evaluates to
`false` whenever `|x| < t` and to `true` whenever `|x| > t` (its behavior on the Hamming slice
`|x| = t` is completely arbitrary). -/
def IsSliceFn {n : ℕ} (t : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  (∀ x, hammingWeight x < t → f x = false) ∧
  (∀ x, t < hammingWeight x → f x = true)

/-- Every slice function is automatically monotone. -/
theorem isSliceFn_monotone {n t : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsSliceFn t f)
    {x y : Fin n → Bool} (hxy : x ≤ y) :
    f x ≤ f y := by
  by_cases heq : x = y
  · subst heq; exact le_rfl
  · have hSub : (Finset.univ.filter fun i : Fin n => x i = true) ⊂
        (Finset.univ.filter fun i : Fin n => y i = true) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun i hi => ?_, fun hEq => heq ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact Bool.eq_true_of_true_le (hi ▸ hxy i)
      · funext i
        have hiff : x i = true ↔ y i = true := by
          have := Finset.ext_iff.mp hEq i
          simpa using this
        cases hx : x i <;> cases hy : y i <;> simp_all
    have hlt : hammingWeight x < hammingWeight y := Finset.card_lt_card hSub
    by_cases hxt : hammingWeight x < t
    · rw [hf.1 x hxt]; exact Bool.false_le _
    · rw [hf.2 y (by omega)]; exact Bool.le_true _

/-- **Berkowitz's Slice Identity:** on the Hamming slice `|x| = t`, the negated input `!x i`
equals the monotone threshold function `Th_t(x \ {i})`. -/
theorem slice_not_eq_threshold {n t : ℕ} {x : Fin n → Bool} (hx : hammingWeight x = t)
    (i : Fin n) :
    (!x i) = decide (t ≤ (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true).card) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => x j = true
  have hEq : (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true) = S.erase i := by
    ext j
    simp [S]
  rw [hEq]
  cases hxi : x i
  · have hnot : i ∉ S := by simp [S, hxi]
    rw [Finset.erase_eq_of_notMem hnot]
    have hScard : S.card = t := hx
    simp [hScard]
  · have hmem : i ∈ S := by simp [S, hxi]
    rw [Finset.card_erase_of_mem hmem]
    have hScard : S.card = t := hx
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hmem⟩
    simp [hScard]
    omega

/-! ### Explicit Monotone Threshold DP Network & Dual-Rail De Morgan Compilation -/

private def binWires {n g : ℕ} (u v : Wire n g) : Fin 2 → Wire n g :=
  fun k => if k.val = 0 then u else v

private theorem trace_gate_const {n g : ℕ} (p : Program Monotone.signature n g) (b : Bool)
    (x : Fin n → Bool) :
    (p.gate ⟨.const b, Fin.elim0⟩).trace Monotone.interpretation x (.gate (Fin.last g)) = b := by
  simp [Program.trace, Program.eval_gate_last, Line.eval, Monotone.interpretation]

private theorem trace_gate_and {n g : ℕ} (p : Program Monotone.signature n g)
    (u v : Wire n g) (x : Fin n → Bool) :
    (p.gate ⟨.and, binWires u v⟩).trace Monotone.interpretation x (.gate (Fin.last g)) =
      (p.trace Monotone.interpretation x u && p.trace Monotone.interpretation x v) := by
  simp [Program.trace, Program.eval_gate_last, Line.eval, Monotone.interpretation, binWires]

private theorem trace_gate_or {n g : ℕ} (p : Program Monotone.signature n g)
    (u v : Wire n g) (x : Fin n → Bool) :
    (p.gate ⟨.or, binWires u v⟩).trace Monotone.interpretation x (.gate (Fin.last g)) =
      (p.trace Monotone.interpretation x u || p.trace Monotone.interpretation x v) := by
  simp [Program.trace, Program.eval_gate_last, Line.eval, Monotone.interpretation, binWires]

/-- One dynamic-programming row updating `dp[0..r]` for an additional input bit `i : Fin n`:
adds `2 * r` binary gates (`and`, `or`) to compute `dp_new[c+1] = dp[c+1] ∨ (dp[c] ∧ x_i)`. -/
private def thresholdRowStep {n g k : ℕ} (p : Program Monotone.signature n g)
    (dp : Fin (k + 1) → Wire n g) (i : Fin n) :
    (r : ℕ) → r ≤ k →
    Program Monotone.signature n (g + 2 * r) × (Fin (r + 1) → Wire n (g + 2 * r))
  | 0, _ => ⟨p, fun _ => dp 0⟩
  | r + 1, hr =>
    let ⟨p₁, prev⟩ := thresholdRowStep p dp i r (by omega)
    let wPrev : Wire n (g + 2 * r) := (dp ⟨r, by omega⟩).castAdd (2 * r)
    let wCurr : Wire n (g + 2 * r) := (dp ⟨r + 1, by omega⟩).castAdd (2 * r)
    let p₂ : Program Monotone.signature n (g + 2 * r + 1) :=
      p₁.gate ⟨.and, binWires wPrev (.input i)⟩
    let p₃ : Program Monotone.signature n (g + 2 * (r + 1)) :=
      p₂.gate ⟨.or, binWires wCurr.castSucc (.gate (Fin.last (g + 2 * r)))⟩
    let out : Fin (r + 2) → Wire n (g + 2 * (r + 1)) :=
      Fin.lastCases (.gate (Fin.last (g + 2 * r + 1))) (fun j => (prev j).castAdd 2)
    ⟨p₃, out⟩

private theorem thresholdRowStep_trace_old {n g k : ℕ} (p : Program Monotone.signature n g)
    (dp : Fin (k + 1) → Wire n g) (i : Fin n) (x : Fin n → Bool) :
    ∀ (r : ℕ) (hr : r ≤ k) (w : Wire n g),
      (thresholdRowStep p dp i r hr).1.trace Monotone.interpretation x (w.castAdd (2 * r)) =
        p.trace Monotone.interpretation x w := by
  intro r
  induction r with
  | zero =>
    intro _ w
    cases w <;> rfl
  | succ r ih =>
    intro hr w
    dsimp only [thresholdRowStep]
    have hcast : w.castAdd (2 * (r + 1)) = ((w.castAdd (2 * r)).castSucc).castSucc := by
      cases w <;> rfl
    rw [hcast, Program.trace_gate_castSucc, Program.trace_gate_castSucc]
    exact ih (by omega) w

private theorem thresholdRowStep_trace {n g k : ℕ} (p : Program Monotone.signature n g)
    (dp : Fin (k + 1) → Wire n g) (i : Fin n) (x : Fin n → Bool) (cnt : ℕ)
    (hdp : ∀ c : Fin (k + 1), p.trace Monotone.interpretation x (dp c) = decide (c.val ≤ cnt)) :
    ∀ (r : ℕ) (hr : r ≤ k) (c : Fin (r + 1)),
      (thresholdRowStep p dp i r hr).1.trace Monotone.interpretation x
        ((thresholdRowStep p dp i r hr).2 c) =
      decide (c.val ≤ (if x i then 1 else 0) + cnt) := by
  intro r
  induction r with
  | zero =>
    intro _ c
    simp [thresholdRowStep, hdp 0]
  | succ r ih =>
    intro hr c
    dsimp only [thresholdRowStep]
    cases c using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, Fin.val_last]
      rw [trace_gate_or, Program.trace_gate_castSucc, trace_gate_and, Program.trace_input]
      rw [thresholdRowStep_trace_old p dp i x r (by omega) (dp ⟨r + 1, by omega⟩),
        thresholdRowStep_trace_old p dp i x r (by omega) (dp ⟨r, by omega⟩)]
      rw [hdp ⟨r + 1, by omega⟩, hdp ⟨r, by omega⟩]
      cases hxi : x i
      · simp
      · by_cases h1 : r + 1 ≤ cnt
        · have h2 : r ≤ cnt := by omega
          simp [h1, h2]
          omega
        · by_cases h2 : r ≤ cnt
          · simp [h1, h2]
            omega
          · simp [h1, h2]
            omega
    | cast j =>
      simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
      have hcast : ((thresholdRowStep p dp i r (by omega)).2 j).castAdd 2 =
          (((thresholdRowStep p dp i r (by omega)).2 j).castSucc).castSucc := by
        cases (thresholdRowStep p dp i r (by omega)).2 j <;> rfl
      rw [hcast, Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact ih (by omega) j

/-- Monotone threshold dynamic-programming program for an arbitrary list of inputs `L : List (Fin n)`
and threshold ceiling `k : ℕ`: uses `2 + 2 * L.length * k` gates and outputs wires for every
threshold `c ∈ {0, ..., k}`. -/
private def thresholdProg {n : ℕ} (k : ℕ) :
    (L : List (Fin n)) →
    (g : ℕ) × Program Monotone.signature n g × (Fin (k + 1) → Wire n g)
  | [] =>
    let p₁ : Program Monotone.signature n 1 := Program.empty.gate ⟨.const true, Fin.elim0⟩
    let p₂ : Program Monotone.signature n 2 := p₁.gate ⟨.const false, Fin.elim0⟩
    let dp : Fin (k + 1) → Wire n 2 :=
      fun c => if c.val = 0 then .gate ⟨0, by omega⟩ else .gate ⟨1, by omega⟩
    ⟨2, p₂, dp⟩
  | i :: rest =>
    let ⟨g, p, dp⟩ := thresholdProg k rest
    let ⟨p', dp'⟩ := thresholdRowStep p dp i k (le_refl k)
    ⟨g + 2 * k, p', dp'⟩

private theorem thresholdProg_size {n : ℕ} (k : ℕ) (L : List (Fin n)) :
    (thresholdProg k L).1 = 2 + 2 * L.length * k := by
  induction L with
  | nil => simp [thresholdProg]
  | cons i rest ih =>
    simp only [thresholdProg, ih, List.length_cons]
    ring

private theorem thresholdProg_trace {n : ℕ} (k : ℕ) (L : List (Fin n)) (x : Fin n → Bool)
    (c : Fin (k + 1)) :
    (thresholdProg k L).2.1.trace Monotone.interpretation x ((thresholdProg k L).2.2 c) =
      decide (c.val ≤ L.countP (fun j => x j)) := by
  induction L generalizing c with
  | nil =>
    dsimp only [thresholdProg]
    by_cases hc : c.val = 0
    · simp only [hc, ↓reduceIte, List.countP_nil, Nat.le_refl, decide_true]
      let p₁ : Program Monotone.signature n 1 := Program.empty.gate ⟨Monotone.Op.const true, Fin.elim0⟩
      change (p₁.gate ⟨Monotone.Op.const false, Fin.elim0⟩).trace
        Monotone.interpretation x ((Wire.gate (Fin.last 0)).castSucc) = true
      rw [Program.trace_gate_castSucc, trace_gate_const]
    · have hgt : ¬ c.val ≤ 0 := by omega
      simp only [hc, ↓reduceIte, List.countP_nil, hgt, decide_false]
      exact trace_gate_const _ false x
  | cons i rest ih =>
    dsimp only [thresholdProg]
    have hstep := thresholdRowStep_trace (thresholdProg k rest).2.1 (thresholdProg k rest).2.2
      i x (rest.countP (fun j => x j)) ih k (le_refl k) c
    rw [hstep, List.countP_cons]
    cases x i <;> simp [add_comm]

private theorem list_countP_finRange {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = (Finset.univ.filter fun j : Fin n => p j = true).card := by
  rw [List.countP_eq_length_filter]
  have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext j
  simp

private theorem list_countP_finRange_ne {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    ((List.finRange n).filter (fun j => decide (j ≠ i))).countP (fun j => x j) =
      (Finset.univ.filter fun j : Fin n => j ≠ i ∧ x j = true).card := by
  rw [List.countP_eq_length_filter, List.filter_filter]
  have hnodup :
      ((List.finRange n).filter (fun a => x a && decide (a ≠ i))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext j
  simp [and_comm]

/-- Combine `Th_t(x \ {i})` for `i < r` into a single monotone program. -/
private def negInputNetwork {n : ℕ} (t : ℕ) :
    (r : ℕ) → r ≤ n →
    (g : ℕ) × Program Monotone.signature n g × (Fin r → Wire n g)
  | 0, _ => ⟨0, .empty, Fin.elim0⟩
  | r + 1, hr =>
    let ⟨g₁, p₁, ws₁⟩ := negInputNetwork t r (by omega)
    let i : Fin n := ⟨r, hr⟩
    let ⟨g₂, p₂, dp₂⟩ := thresholdProg t ((List.finRange n).filter (fun j => decide (j ≠ i)))
    let p : Program Monotone.signature n (g₁ + g₂) := p₁.append Wire.input p₂
    let wNew : Wire n (g₁ + g₂) := Program.appendedWire Wire.input (dp₂ ⟨t, by omega⟩)
    let ws : Fin (r + 1) → Wire n (g₁ + g₂) :=
      Fin.lastCases wNew (fun j => (ws₁ j).castAdd g₂)
    ⟨g₁ + g₂, p, ws⟩

private theorem negInputNetwork_size {n : ℕ} (t : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ n), (negInputNetwork (n := n) t r hr).1 ≤ r * (2 + 2 * n * t) := by
  intro r
  induction r with
  | zero => intro _; simp [negInputNetwork]
  | succ r ih =>
    intro hr
    dsimp only [negInputNetwork]
    have h1 := ih (by omega)
    have h2 : (thresholdProg t ((List.finRange n).filter (fun j => decide (j ≠ ⟨r, hr⟩)))).1 ≤
        2 + 2 * n * t := by
      rw [thresholdProg_size]
      have hlen : ((List.finRange n).filter (fun j => decide (j ≠ ⟨r, hr⟩))).length ≤ n := by
        calc ((List.finRange n).filter _).length ≤ (List.finRange n).length :=
              List.length_filter_le _ _
          _ = n := List.length_finRange
      nlinarith
    calc (negInputNetwork (n := n) t r (by omega)).1 +
          (thresholdProg t ((List.finRange n).filter (fun j => decide (j ≠ ⟨r, hr⟩)))).1
        ≤ r * (2 + 2 * n * t) + (2 + 2 * n * t) := Nat.add_le_add h1 h2
      _ = (r + 1) * (2 + 2 * n * t) := by ring

private theorem negInputNetwork_trace {n : ℕ} (t : ℕ) (x : Fin n → Bool) :
    ∀ (r : ℕ) (hr : r ≤ n) (j : Fin r),
      (negInputNetwork (n := n) t r hr).2.1.trace Monotone.interpretation x
        ((negInputNetwork (n := n) t r hr).2.2 j) =
      decide (t ≤ (Finset.univ.filter fun u : Fin n => u ≠ ⟨j.val, by omega⟩ ∧ x u = true).card) := by
  intro r
  induction r with
  | zero => intro _ j; exact Fin.elim0 j
  | succ r ih =>
    intro hr j
    dsimp only [negInputNetwork]
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, Fin.val_last]
      rw [Program.trace_append_appendedWire]
      have hInp : (fun a : Fin n =>
          (negInputNetwork (n := n) t r (by omega)).2.1.trace Monotone.interpretation x
            (Wire.input a)) = x := rfl
      rw [hInp, thresholdProg_trace, list_countP_finRange_ne]
    | cast j' =>
      simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
      rw [Program.trace_append_castAdd]
      exact ih (by omega) j'

/-- Dual-rail De Morgan compilation of an arbitrary `Cslib` `Program Boolean.signature n g` into
a negation-free `Program Monotone.signature n (g₀ + extra)` extending a monotone prefix `p₀` that
already computes negated inputs `negIn : Fin n → Wire n g₀`. -/
private def dualRailBuild {n g₀ : ℕ} (p₀ : Program Monotone.signature n g₀)
    (negIn : Fin n → Wire n g₀) :
    ∀ {g : ℕ}, Program Boolean.signature n g →
      (extra : ℕ) × Program Monotone.signature n (g₀ + extra) ×
        (Fin g → Wire n (g₀ + extra)) × (Fin g → Wire n (g₀ + extra))
  | 0, .empty => ⟨0, p₀, Fin.elim0, Fin.elim0⟩
  | _ + 1, .gate P line =>
    let prev := dualRailBuild p₀ negIn P
    let e := prev.1
    let M := prev.2.1
    let posG := prev.2.2.1
    let negG := prev.2.2.2
    let posW : Wire n _ → Wire n (g₀ + e)
      | .input i => .input i
      | .gate j => posG j
    let negW : Wire n _ → Wire n (g₀ + e)
      | .input i => (negIn i).castAdd e
      | .gate j => negG j
    match line with
    | ⟨.const b, _⟩ =>
      let M₁ : Program Monotone.signature n (g₀ + e + 1) :=
        M.gate ⟨.const b, Fin.elim0⟩
      let M₂ : Program Monotone.signature n (g₀ + (e + 2)) :=
        M₁.gate ⟨.const (!b), Fin.elim0⟩
      let posG' := Fin.lastCases (.gate (Fin.last (g₀ + e)).castSucc) (fun j => (posG j).castAdd 2)
      let negG' := Fin.lastCases (.gate (Fin.last (g₀ + e + 1))) (fun j => (negG j).castAdd 2)
      ⟨e + 2, M₂, posG', negG'⟩
    | ⟨.not, wires⟩ =>
      let posG' := Fin.lastCases (negW (wires 0)) posG
      let negG' := Fin.lastCases (posW (wires 0)) negG
      ⟨e, M, posG', negG'⟩
    | ⟨.and, wires⟩ =>
      let uP := posW (wires 0)
      let vP := posW (wires 1)
      let uN := negW (wires 0)
      let vN := negW (wires 1)
      let M₁ : Program Monotone.signature n (g₀ + e + 1) :=
        M.gate ⟨.and, binWires uP vP⟩
      let M₂ : Program Monotone.signature n (g₀ + (e + 2)) :=
        M₁.gate ⟨.or, binWires uN.castSucc vN.castSucc⟩
      let posG' := Fin.lastCases (.gate (Fin.last (g₀ + e)).castSucc) (fun j => (posG j).castAdd 2)
      let negG' := Fin.lastCases (.gate (Fin.last (g₀ + e + 1))) (fun j => (negG j).castAdd 2)
      ⟨e + 2, M₂, posG', negG'⟩
    | ⟨.or, wires⟩ =>
      let uP := posW (wires 0)
      let vP := posW (wires 1)
      let uN := negW (wires 0)
      let vN := negW (wires 1)
      let M₁ : Program Monotone.signature n (g₀ + e + 1) :=
        M.gate ⟨.or, binWires uP vP⟩
      let M₂ : Program Monotone.signature n (g₀ + (e + 2)) :=
        M₁.gate ⟨.and, binWires uN.castSucc vN.castSucc⟩
      let posG' := Fin.lastCases (.gate (Fin.last (g₀ + e)).castSucc) (fun j => (posG j).castAdd 2)
      let negG' := Fin.lastCases (.gate (Fin.last (g₀ + e + 1))) (fun j => (negG j).castAdd 2)
      ⟨e + 2, M₂, posG', negG'⟩

private theorem dualRailBuild_extra_le {n g₀ : ℕ} (p₀ : Program Monotone.signature n g₀)
    (negIn : Fin n → Wire n g₀) :
    ∀ {g : ℕ} (P : Program Boolean.signature n g),
      (dualRailBuild p₀ negIn P).1 ≤ 2 * g := by
  intro g P
  induction P with
  | empty => exact Nat.le_refl 0
  | gate P line ih =>
    rcases line with ⟨op, wires⟩
    cases op <;> simp only [dualRailBuild] <;> omega

private theorem dualRailBuild_preserves_old {n g₀ : ℕ} (p₀ : Program Monotone.signature n g₀)
    (negIn : Fin n → Wire n g₀) (x : Fin n → Bool) :
    ∀ {g : ℕ} (P : Program Boolean.signature n g) (w : Wire n g₀),
      (dualRailBuild p₀ negIn P).2.1.trace Monotone.interpretation x
        (w.castAdd (dualRailBuild p₀ negIn P).1) =
      p₀.trace Monotone.interpretation x w := by
  intro g P
  induction P with
  | empty =>
    intro w
    cases w <;> rfl
  | gate P line ih =>
    intro w
    rcases line with ⟨op, wires⟩
    cases op with
    | not =>
      exact ih w
    | const b =>
      change (((dualRailBuild p₀ negIn P).2.1.gate ⟨.const b, Fin.elim0⟩).gate
        ⟨.const (!b), Fin.elim0⟩).trace Monotone.interpretation x
        (w.castAdd ((dualRailBuild p₀ negIn P).1 + 2)) = _
      have hcast : w.castAdd ((dualRailBuild p₀ negIn P).1 + 2) =
          ((w.castAdd (dualRailBuild p₀ negIn P).1).castSucc).castSucc := by
        cases w <;> rfl
      rw [hcast, Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact ih w
    | and =>
      change (((dualRailBuild p₀ negIn P).2.1.gate _).gate _).trace Monotone.interpretation x
        (w.castAdd ((dualRailBuild p₀ negIn P).1 + 2)) = _
      have hcast : w.castAdd ((dualRailBuild p₀ negIn P).1 + 2) =
          ((w.castAdd (dualRailBuild p₀ negIn P).1).castSucc).castSucc := by
        cases w <;> rfl
      rw [hcast, Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact ih w
    | or =>
      change (((dualRailBuild p₀ negIn P).2.1.gate _).gate _).trace Monotone.interpretation x
        (w.castAdd ((dualRailBuild p₀ negIn P).1 + 2)) = _
      have hcast : w.castAdd ((dualRailBuild p₀ negIn P).1 + 2) =
          ((w.castAdd (dualRailBuild p₀ negIn P).1).castSucc).castSucc := by
        cases w <;> rfl
      rw [hcast, Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact ih w

private theorem wire_castAdd_two {n g : ℕ} (w : Wire n g) :
    w.castAdd 2 = (w.castSucc).castSucc := by
  cases w <;> rfl

private theorem dualRailBuild_sound {n g₀ : ℕ} (p₀ : Program Monotone.signature n g₀)
    (negIn : Fin n → Wire n g₀) (x : Fin n → Bool)
    (hNegIn : ∀ i : Fin n, p₀.trace Monotone.interpretation x (negIn i) = !x i) :
    ∀ {g : ℕ} (P : Program Boolean.signature n g) (j : Fin g),
      (dualRailBuild p₀ negIn P).2.1.trace Monotone.interpretation x
        ((dualRailBuild p₀ negIn P).2.2.1 j) = P.eval Boolean.interpretation x j ∧
      (dualRailBuild p₀ negIn P).2.1.trace Monotone.interpretation x
        ((dualRailBuild p₀ negIn P).2.2.2 j) = !(P.eval Boolean.interpretation x j) := by
  intro g P
  induction P with
  | empty => intro j; exact Fin.elim0 j
  | @gate g P line ih =>
    have hPosW : ∀ w : Wire n g,
        (dualRailBuild p₀ negIn P).2.1.trace Monotone.interpretation x
          (match w with | .input i => .input i | .gate j => (dualRailBuild p₀ negIn P).2.2.1 j) =
        P.trace Boolean.interpretation x w := by
      intro w
      cases w with
      | input i => rfl
      | gate j => exact (ih j).1
    have hNegW : ∀ w : Wire n g,
        (dualRailBuild p₀ negIn P).2.1.trace Monotone.interpretation x
          (match w with
            | .input i => (negIn i).castAdd (dualRailBuild p₀ negIn P).1
            | .gate j => (dualRailBuild p₀ negIn P).2.2.2 j) =
        !(P.trace Boolean.interpretation x w) := by
      intro w
      cases w with
      | input i =>
        rw [dualRailBuild_preserves_old p₀ negIn x P (negIn i), hNegIn i]
        rfl
      | gate j => exact (ih j).2
    intro j
    rcases line with ⟨op, wires⟩
    cases op with
    | const b =>
      let prev := dualRailBuild p₀ negIn P
      let M₂ := (prev.2.1.gate ⟨.const b, Fin.elim0⟩).gate ⟨.const (!b), Fin.elim0⟩
      let posG' : Fin (g + 1) → Wire n (g₀ + (prev.1 + 2)) :=
        Fin.lastCases (.gate (Fin.last (g₀ + prev.1)).castSucc) (fun k => (prev.2.2.1 k).castAdd 2)
      let negG' : Fin (g + 1) → Wire n (g₀ + (prev.1 + 2)) :=
        Fin.lastCases (.gate (Fin.last (g₀ + prev.1 + 1))) (fun k => (prev.2.2.2 k).castAdd 2)
      change M₂.trace Monotone.interpretation x (posG' j) = _ ∧
        M₂.trace Monotone.interpretation x (negG' j) = _
      cases j using Fin.lastCases with
      | last =>
        simp only [posG', negG', Fin.lastCases_last, Program.eval_gate_last, Line.eval,
          Boolean.interpretation]
        constructor
        · dsimp only [M₂]
          change ((prev.2.1.gate ⟨.const b, Fin.elim0⟩).gate ⟨.const (!b), Fin.elim0⟩).trace
            Monotone.interpretation x ((Wire.gate (Fin.last _)).castSucc) = b
          rw [Program.trace_gate_castSucc, trace_gate_const]
        · exact trace_gate_const _ (!b) x
      | cast j' =>
        simp only [posG', negG', Fin.lastCases_castSucc, Program.eval_gate_castSucc]
        dsimp only [M₂]
        rw [wire_castAdd_two, wire_castAdd_two,
          Program.trace_gate_castSucc, Program.trace_gate_castSucc,
          Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        exact ih j'
    | not =>
      let prev := dualRailBuild p₀ negIn P
      let posW : Wire n g → Wire n (g₀ + prev.1)
        | .input i => .input i
        | .gate k => prev.2.2.1 k
      let negW : Wire n g → Wire n (g₀ + prev.1)
        | .input i => (negIn i).castAdd prev.1
        | .gate k => prev.2.2.2 k
      let posG' : Fin (g + 1) → Wire n (g₀ + prev.1) := Fin.lastCases (negW (wires 0)) prev.2.2.1
      let negG' : Fin (g + 1) → Wire n (g₀ + prev.1) := Fin.lastCases (posW (wires 0)) prev.2.2.2
      change prev.2.1.trace Monotone.interpretation x (posG' j) = _ ∧
        prev.2.1.trace Monotone.interpretation x (negG' j) = _
      cases j using Fin.lastCases with
      | last =>
        simp only [posG', negG', Fin.lastCases_last, Program.eval_gate_last, Line.eval,
          Boolean.interpretation, Function.comp_apply]
        constructor
        · exact hNegW (wires 0)
        · rw [hPosW (wires 0), Bool.not_not]
          rfl
      | cast j' =>
        simp only [posG', negG', Fin.lastCases_castSucc, Program.eval_gate_castSucc]
        exact ih j'
    | and =>
      let prev := dualRailBuild p₀ negIn P
      let posW : Wire n g → Wire n (g₀ + prev.1)
        | .input i => .input i
        | .gate k => prev.2.2.1 k
      let negW : Wire n g → Wire n (g₀ + prev.1)
        | .input i => (negIn i).castAdd prev.1
        | .gate k => prev.2.2.2 k
      let M₁ := prev.2.1.gate ⟨.and, binWires (posW (wires 0)) (posW (wires 1))⟩
      let M₂ := M₁.gate ⟨.or, binWires (negW (wires 0)).castSucc (negW (wires 1)).castSucc⟩
      let posG' : Fin (g + 1) → Wire n (g₀ + (prev.1 + 2)) :=
        Fin.lastCases (.gate (Fin.last (g₀ + prev.1)).castSucc) (fun k => (prev.2.2.1 k).castAdd 2)
      let negG' : Fin (g + 1) → Wire n (g₀ + (prev.1 + 2)) :=
        Fin.lastCases (.gate (Fin.last (g₀ + prev.1 + 1))) (fun k => (prev.2.2.2 k).castAdd 2)
      change M₂.trace Monotone.interpretation x (posG' j) = _ ∧
        M₂.trace Monotone.interpretation x (negG' j) = _
      cases j using Fin.lastCases with
      | last =>
        simp only [posG', negG', Fin.lastCases_last, Program.eval_gate_last, Line.eval,
          Boolean.interpretation, Function.comp_apply]
        constructor
        · dsimp only [M₂, M₁]
          change ((prev.2.1.gate _).gate _).trace Monotone.interpretation x
            ((Wire.gate (Fin.last _)).castSucc) = _
          rw [Program.trace_gate_castSucc, trace_gate_and, hPosW (wires 0), hPosW (wires 1)]
          rfl
        · dsimp only [M₂, M₁]
          rw [trace_gate_or, Program.trace_gate_castSucc, Program.trace_gate_castSucc,
            hNegW (wires 0), hNegW (wires 1), Bool.not_and]
          rfl
      | cast j' =>
        simp only [posG', negG', Fin.lastCases_castSucc, Program.eval_gate_castSucc]
        dsimp only [M₂, M₁]
        rw [wire_castAdd_two, wire_castAdd_two,
          Program.trace_gate_castSucc, Program.trace_gate_castSucc,
          Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        exact ih j'
    | or =>
      let prev := dualRailBuild p₀ negIn P
      let posW : Wire n g → Wire n (g₀ + prev.1)
        | .input i => .input i
        | .gate k => prev.2.2.1 k
      let negW : Wire n g → Wire n (g₀ + prev.1)
        | .input i => (negIn i).castAdd prev.1
        | .gate k => prev.2.2.2 k
      let M₁ := prev.2.1.gate ⟨.or, binWires (posW (wires 0)) (posW (wires 1))⟩
      let M₂ := M₁.gate ⟨.and, binWires (negW (wires 0)).castSucc (negW (wires 1)).castSucc⟩
      let posG' : Fin (g + 1) → Wire n (g₀ + (prev.1 + 2)) :=
        Fin.lastCases (.gate (Fin.last (g₀ + prev.1)).castSucc) (fun k => (prev.2.2.1 k).castAdd 2)
      let negG' : Fin (g + 1) → Wire n (g₀ + (prev.1 + 2)) :=
        Fin.lastCases (.gate (Fin.last (g₀ + prev.1 + 1))) (fun k => (prev.2.2.2 k).castAdd 2)
      change M₂.trace Monotone.interpretation x (posG' j) = _ ∧
        M₂.trace Monotone.interpretation x (negG' j) = _
      cases j using Fin.lastCases with
      | last =>
        simp only [posG', negG', Fin.lastCases_last, Program.eval_gate_last, Line.eval,
          Boolean.interpretation, Function.comp_apply]
        constructor
        · dsimp only [M₂, M₁]
          change ((prev.2.1.gate _).gate _).trace Monotone.interpretation x
            ((Wire.gate (Fin.last _)).castSucc) = _
          rw [Program.trace_gate_castSucc, trace_gate_or, hPosW (wires 0), hPosW (wires 1)]
          rfl
        · dsimp only [M₂, M₁]
          rw [trace_gate_and, Program.trace_gate_castSucc, Program.trace_gate_castSucc,
            hNegW (wires 0), hNegW (wires 1), Bool.not_or]
          rfl
      | cast j' =>
        simp only [posG', negG', Fin.lastCases_castSucc, Program.eval_gate_castSucc]
        dsimp only [M₂, M₁]
        rw [wire_castAdd_two, wire_castAdd_two,
          Program.trace_gate_castSucc, Program.trace_gate_castSucc,
          Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        exact ih j'

/-- **Berkowitz's Slice-Function `NOT`-Gate Isolation Theorem (1982):**
Every `t`-slice function `f : (Fin n → Bool) → Bool` computed by a general `Cslib` De Morgan
`BoolCircuit n 1` of size `s` can be computed by a negation-free `MonotoneCircuit n` of size
at most `2 * s + 2 * n^3 + 2 * n^2 + 4 * n + 4`. -/
theorem berkowitz_slice_monotone_simulation {n t : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsSliceFn t f) (C : BoolCircuit n 1)
    (hC : ∀ x : Fin n → Bool, evalBool C x 0 = f x) :
    ∃ M : MonotoneCircuit n,
      (∀ x : Fin n → Bool, M.eval x = f x) ∧
      M.size ≤ 2 * C.size + 2 * n ^ 3 + 2 * n ^ 2 + 4 * n + 4 := by
  by_cases htn : n < t
  · -- When `t > n`, every input has Hamming weight `≤ n < t`, so `f` is identically `false`.
    let M : MonotoneCircuit n :=
      ⟨Program.empty.gate ⟨.const false, Fin.elim0⟩, .gate ⟨0, by omega⟩⟩
    refine ⟨M, fun x => ?_, show 1 ≤ _ by omega⟩
    have hlt : hammingWeight x < t := by
      have hle : hammingWeight x ≤ n := by
        calc hammingWeight x ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := by simp
      omega
    rw [hf.1 x hlt]
    exact trace_gate_const Program.empty false x
  · have htLe : t ≤ n := by omega
    -- Stage 1: build `Th_t(x \ {i})` for all `i : Fin n`, plus global `Th_t(x)` and `Th_{t+1}(x)`.
    let net1 := negInputNetwork (n := n) t n (le_refl n)
    let net2 := thresholdProg (t + 1) (List.finRange n)
    let p₀ : Program Monotone.signature n (net1.1 + net2.1) :=
      net1.2.1.append Wire.input net2.2.1
    let negIn : Fin n → Wire n (net1.1 + net2.1) := fun i => (net1.2.2 i).castAdd net2.1
    let wThT : Wire n (net1.1 + net2.1) :=
      Program.appendedWire Wire.input (net2.2.2 ⟨t, by omega⟩)
    let wThT1 : Wire n (net1.1 + net2.1) :=
      Program.appendedWire Wire.input (net2.2.2 ⟨t + 1, by omega⟩)
    -- Stage 2: dual-rail De Morgan compilation of `C.program`.
    let dr := dualRailBuild p₀ negIn C.program
    let wMid : Wire n (net1.1 + net2.1 + dr.1) :=
      match C.outputs 0 with
      | .input i => .input i
      | .gate j => dr.2.2.1 j
    -- Stage 3: clamp off-slice inputs via `(wMid ∧ Th_t(x)) ∨ Th_{t+1}(x)`.
    let M₁ : Program Monotone.signature n (net1.1 + net2.1 + dr.1 + 1) :=
      dr.2.1.gate ⟨.and, binWires wMid (wThT.castAdd dr.1)⟩
    let M₂ : Program Monotone.signature n (net1.1 + net2.1 + dr.1 + 2) :=
      M₁.gate ⟨.or, binWires (.gate (Fin.last (net1.1 + net2.1 + dr.1)))
        ((wThT1.castAdd dr.1).castSucc)⟩
    let M : MonotoneCircuit n := ⟨M₂, .gate (Fin.last (net1.1 + net2.1 + dr.1 + 1))⟩
    have hThT : ∀ x : Fin n → Bool,
        p₀.trace Monotone.interpretation x wThT = decide (t ≤ hammingWeight x) := by
      intro x
      dsimp only [p₀, wThT]
      rw [Program.trace_append_appendedWire]
      have hInp : (fun a : Fin n => net1.2.1.trace Monotone.interpretation x (Wire.input a)) = x :=
        rfl
      rw [hInp]
      dsimp only [net2]
      rw [thresholdProg_trace, list_countP_finRange]
      rfl
    have hThT1 : ∀ x : Fin n → Bool,
        p₀.trace Monotone.interpretation x wThT1 = decide (t + 1 ≤ hammingWeight x) := by
      intro x
      dsimp only [p₀, wThT1]
      rw [Program.trace_append_appendedWire]
      have hInp : (fun a : Fin n => net1.2.1.trace Monotone.interpretation x (Wire.input a)) = x :=
        rfl
      rw [hInp]
      dsimp only [net2]
      rw [thresholdProg_trace, list_countP_finRange]
      rfl
    refine ⟨M, ?_, ?_⟩
    · intro x
      dsimp only [MonotoneCircuit.eval, M, M₂, M₁]
      rw [trace_gate_or, trace_gate_and, Program.trace_gate_castSucc]
      dsimp only [dr]
      rw [dualRailBuild_preserves_old p₀ negIn x C.program wThT,
        dualRailBuild_preserves_old p₀ negIn x C.program wThT1,
        hThT x, hThT1 x]
      by_cases hlt : hammingWeight x < t
      · have h1 : ¬ (t ≤ hammingWeight x) := by omega
        have h2 : ¬ (t + 1 ≤ hammingWeight x) := by omega
        simp [h1, h2, hf.1 x hlt]
      · by_cases hgt : t < hammingWeight x
        · have h2 : t + 1 ≤ hammingWeight x := by omega
          simp [h2, hf.2 x hgt]
        · have heq : hammingWeight x = t := by omega
          have h1 : t ≤ hammingWeight x := by omega
          have h2 : ¬ (t + 1 ≤ hammingWeight x) := by omega
          simp only [h1, h2, decide_true, decide_false, Bool.and_true, Bool.or_false]
          have hNegOk : ∀ i : Fin n, p₀.trace Monotone.interpretation x (negIn i) = !x i := by
            intro i
            dsimp only [p₀, negIn]
            rw [Program.trace_append_castAdd]
            dsimp only [net1]
            rw [negInputNetwork_trace, slice_not_eq_threshold heq i]
          have hMidEq : (dualRailBuild p₀ negIn C.program).2.1.trace Monotone.interpretation x wMid =
              evalBool C x 0 := by
            dsimp only [wMid, dr, evalBool, Circuit.eval, Function.comp_apply]
            cases hout : C.outputs 0 with
            | input i => rfl
            | gate j =>
              exact (dualRailBuild_sound p₀ negIn x hNegOk C.program j).1
          rw [hMidEq, hC x]
    · show net1.1 + net2.1 + dr.1 + 2 ≤ 2 * C.size + 2 * n ^ 3 + 2 * n ^ 2 + 4 * n + 4
      have hg₁ : net1.1 ≤ n * (2 + 2 * n * t) := negInputNetwork_size t n (le_refl n)
      have hg₂ : net2.1 = 2 + 2 * n * (t + 1) := by
        dsimp only [net2]
        rw [thresholdProg_size, List.length_finRange]
      have he : dr.1 ≤ 2 * C.size := dualRailBuild_extra_le p₀ negIn C.program
      have hnt : n * t ≤ n ^ 2 := by
        calc n * t ≤ n * n := Nat.mul_le_mul_left n htLe
          _ = n ^ 2 := by ring
      have hn2t : n * (2 * n * t) ≤ 2 * n ^ 3 := by
        calc n * (2 * n * t) = 2 * n * (n * t) := by ring
          _ ≤ 2 * n * n ^ 2 := Nat.mul_le_mul_left (2 * n) hnt
          _ = 2 * n ^ 3 := by ring
      nlinarith

/-- **Honest-Scope Payoff of Berkowitz's Theorem:**
Any monotone circuit lower bound `B` on a `t`-slice function `f` immediately yields a general
De Morgan (`P/poly`) `BoolCircuit` lower bound `B ≤ 2 * C.size + 2 * n^3 + 2 * n^2 + 4 * n + 4`.
Consequently, Razborov's exponential lower bound on `cliqueFn` (which is *not* a slice function)
does not immediately separate `NP` from `P/poly`, whereas proving a super-polynomial monotone lower
bound for any slice function in `NP` would immediately prove `NP ⊈ P/poly`. -/
theorem berkowitz_monotone_lb_implies_general_lb {n t B : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsSliceFn t f)
    (hMonoLB : ∀ M : MonotoneCircuit n, (∀ x, M.eval x = f x) → B ≤ M.size)
    (C : BoolCircuit n 1) (hC : ∀ x, evalBool C x 0 = f x) :
    B ≤ 2 * C.size + 2 * n ^ 3 + 2 * n ^ 2 + 4 * n + 4 := by
  obtain ⟨M, hMeval, hMsize⟩ := berkowitz_slice_monotone_simulation hf C hC
  exact le_trans (hMonoLB M hMeval) hMsize

end RhoFloor.MonotoneCircuitFloor
