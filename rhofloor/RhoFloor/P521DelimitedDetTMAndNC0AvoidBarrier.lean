module

public import RhoFloor.P521ZeroHypKarpLiptonAndTMHierarchy
public import RhoFloor.P521NonNaturalWilliamsAvoidBridge

/-!
# Shield 53 — Delimited Single-Tape `DelDetTM`, the Formal Delimiter Barrier, and the `NC⁰`
Range-Avoidance ↔ PRG / Demi-Bits Cryptographic Shield

This 0-`sorry`, 0-`admit`, 0-`native_decide`, zero-custom-axiom Lean 4 module (every theorem
strictly within `[propext, Classical.choice, Quot.sound]`) closes the two parked
complexity-barrier runways left open by Shield 47, in the exact places where they were parked.

## Part A — Delimited single-tape machines (`DelDetTM`)

Shield 47 documented, honestly, *why* its concrete single-tape `DetTM` model blocked two
headline statements:

* the uniform Karp–Lipton collapse `SAT3 ∈ P/poly ⇒ Π₂^p_TM ⊆ Σ₂^p_TM` could only be obtained
  with the extra hypothesis `hCVP_compose`, because `DetTM.initConfig` writes the input with no
  end-of-input marker, so no `DetTM` can locate the boundary between input, guessed-circuit and
  `y` blocks; and
* the strict deterministic time hierarchy `InP_TM ⊊ InEXP_TM` was unavailable because
  `DetTM.decides T` reads the control state at the *exact* step `T` and is therefore not
  monotone in `T`.

Sections 1–6 introduce `DelDetTM` and settle the *model-level* half of both obstructions
unconditionally.

### Exact `DelDetTM` convention (stated once, used everywhere)

* **Tape alphabet** `DelSym := blank | zero | one` — a standard ternary alphabet with an
  explicit blank.
* **Control states** `HaltOr M.State := acc | rej | run q`.  The two halting states carry **no**
  outgoing transitions at all, so they are absorbing *by construction*, not by a side hypothesis.
* **Input convention.** `DelDetTM.initConfig x` for `x : Bits n` writes `zero`/`one` on cells
  `0, …, n-1` and `blank` on **every** other cell, with the head at cell `0` and the control in
  `M.start`.  The input block is therefore delimited by blanks on both sides.
* **Head movement** `DelMove := left | stay | right`, so `|head t| ≤ t` holds structurally with
  no `move_bound` proof field.
* **`inBits` is concrete.** Every uniform class below is stated for a *given* `inBits : ℕ → ℕ`;
  the headline instantiations use the computable `inBits = id` (`fun ℓ => ℓ`) or the constant
  `fun _ => 1043` of literal `NIST P-521`, never an abstract `PolyBounded` function.
* **Acceptance is clocked and halting.** `InP_DelTM` demands that the machine be *halted* at the
  clock, and `delDetTM_run_eq_of_halted` then makes the answer stable at every larger budget.
  Shield 47 had to *assume* this stability (`InPhalt_TM`); here it is a theorem.

### What Part A proves, and what it does not

**Proved unconditionally.**

1. `delDetTM_step_of_halted`, `delDetTM_run_eq_of_halted`, `delDetTM_accepts_mono`,
   `delDetTM_halted_mono` — halting is monotone in the step budget and the answer is stable
   beyond it.  This is exactly obstruction (ii) of Shield 47 removed at the model level.
2. `blankSeekDelTM_accepts` — one fixed single-work-state `DelDetTM` reads the end-of-input marker
   and so *decides the input length* at a fixed budget;
   `detTM_decides_blind_to_input_length` — **no** `DetTM` whatsoever can do this at a fixed
   budget, because `DetTM.initConfig (allFalse n)` is literally the *same* configuration for
   every `n`.  Packaged as `delimiter_separation`: Shield 47's obstruction (i) is a genuine
   model-level obstruction, not a proof gap, and the ternary delimited alphabet removes it.
3. `delDetTM_computableInSize` — an exact `O(T³ · Q²)`-gate `Cslib` De Morgan `BoolCircuit`
   tableau simulator for every `DelDetTM` (explicit budget `delCircuitBudget`), hence
   `del_inP_subset_Ppoly : InP_DelTM ⊆ P/poly` with a fully explicit polynomial.
4. `trieDelTM_decides` / `boolCircuit_to_delDetTM` — a constructive `BoolCircuit → DelDetTM`
   compiler **at each fixed input width**, running in `n + 1` steps, giving the per-length model
   equivalence `delDetTM_circuit_equivalence`.
5. `inP_DelTM_of_constant_width` — a family of one fixed input width that does not vary with the
   index `ℓ` is decided by a *single* uniform delimited machine, hence lies in `InP_DelTM`.
6. `inP_DelTM_closed_under_complement` / `inEXP_DelTM_closed_under_complement` and
   `delDetTM_retiming` — closure under complement and re-timing, the two ingredients Shield 47
   recorded as unavailable for `DetTM`.
7. `delDetTM_strict_resource_hierarchy` / `delDetTM_bounded_power_proper` — an unconditional
   **strict** diagonal separation at bounded resources.
8. `karp_lipton_zero_hyp_Pi2_DelTM_witness_collapse` / `karp_lipton_zero_hyp_DelTM` — the
   Karp–Lipton collapse on literal `3SAT` for `InPi2_DelTM`, with **zero** side hypotheses: no
   `hCVP_compose`, no `hV_P`, no auxiliary interface.  The verifier's circuit hypothesis is
   discharged automatically by `del_inP_subset_Ppoly`.
9. `inP_DelTM_subset_inEXP_DelTM` — `P_DelTM ⊆ EXP_DelTM`, obtained *directly* from monotone
   halting rather than through Shield 47's auxiliary stable class `InPhalt_TM`.
10. `p521_total_ecdlpBit_in_UP_inter_coUP_DelTM` — literal `NIST P-521`
    (`p521TotalECDLPBitLang j`, input length exactly `1043` bits) lies in
    `InUP_DelTM ∩ InCoUP_DelTM ∩ InNP_DelTM`, with zero hypotheses.

**Honest scope statement — what Part A does *not* claim.**

* The compiler of item 4 is a genuine **per-length** compiler: the reader `trieDelTM n f` has
  `(n + 1) * 2 ^ n` work states, i.e. its state count is exponential in `n` (only its running
  time, `n + 1`, is small).  It is *not* a polynomial-size uniform compiler; Shield 38's
  `compileCircuitToDetTM` is the polynomial construction, for the undelimited `DetTM` model.
  Every statement about it is scoped to one fixed width, except `inP_DelTM_of_constant_width`,
  which is scoped to families of one fixed width that do not vary with `ℓ`.
* The Karp–Lipton collapse of item 8 is delivered in the sharp *witness-circuit* form
  `L ℓ x = true ↔ ∃ a small circuit W, ∀ y, V ℓ (x, y, W (x, y)) = true`.  Repackaging it into
  the bit-string shape `InSigma2_Circ` additionally needs Shield 47's universal-circuit-evaluator
  plumbing (`universal_boolCircuit_eval_exists` composed with `evalEncodedCircuit`), which
  Shield 47 already carries out for `InPi2_TM`; repackaging it into the *uniform*
  `InSigma2_DelTM` needs a verified universal `DelDetTM`.  Neither repackaging is performed here,
  and neither is claimed.
* `InP_DelTM ⊊ InEXP_DelTM` is **not** proved.  Only the containment is (item 9).  A strict
  deterministic time hierarchy requires a verified universal `DelDetTM` simulator — a single
  delimited machine decoding an arbitrary machine description from its tape and simulating it
  with polynomial overhead — which is a multi-thousand-line construction and is not carried out
  here.  What *is* established is that the two obstacles Shield 47 named are gone: re-timing is
  available (`delDetTM_retiming`) and the diagonal flip exists
  (`inP_DelTM_closed_under_complement`).  No claim about `P` vs `NP`, `EXP ⊄ P/poly`, or any
  unconditional separation of uniform classes is made anywhere in this file.
* What *is* an unconditional strict separation, proved in Section 6C, is the resource-bounded
  diagonal `delDetTM_strict_resource_hierarchy`: for every work-state bound `Q` and every budget
  bound `Tmax` there is an input width `n` and an explicit `f : Bits n → Bool` that the reader
  `trieDelTM n f` decides in `n + 1` steps while **no** machine presented on `Fin Q` work states
  decides it at any budget `≤ Tmax`.  This is a counting theorem over a finite machine type; it
  is a separation at bounded resources, not a time hierarchy.

## Part B — `NC⁰` range avoidance as a cryptographic shield

Section 8 formalizes the range-avoidance ↔ pseudorandomness barrier and the white-box formula
bridge.

* `unifAcceptCount_inRange_le` / `exists_avoid_point`: for any `G : Bits n → Bits m` the range
  test accepts at most `2 ^ n` of the `2 ^ m` strings, so for `n < m` an explicit hole exists —
  `Avoid(G)` is total, and the hole is exhibited.
* `inRange_distinguishes`: the predicate "`y` is in the range of `G`" has perfect completeness on
  pseudorandom strings and accepts at most a `2 ^ n / 2 ^ m` fraction of uniform strings, i.e. it
  distinguishes with advantage at least `1 − 2 ^ −(m − n)`.  The statement is given with
  denominators cleared, over `ℕ`, so no rational arithmetic enters the kernel.  Instantiated at
  `NIST P-521` stretch (`m − n = 521`) this is `1 − 2 ^ −521` (`p521_stretch_avoid_barrier`).
* `nc0_avoid_breaks_every_prg`: if a size-`s` circuit family solves generic `NC⁰_d` range
  avoidance — i.e. decides range membership for *every* `NC⁰_d` generator — then every `NC⁰_d`
  stretching generator admits the above size-`s` distinguisher.  Contrapositively
  (`demi_bit_barrier`), security of a generator against size-`s` circuits at that advantage
  *forbids* the solver.  Because membership is witnessed by a seed, the induced distinguisher is
  one-sided/nondeterministic, which is precisely the demi-bit setting.
* `whitebox_evaluator_hole`: the counting half of Seam 18C's white-box formula/DAG avoidance —
  a supplied evaluator `E w x` with an `s`-bit common parameter realizes at most `2 ^ s` truth
  tables, so for `s < 2 ^ ℓ` an explicit hole exists, for De Morgan formulas, DAGs and arbitrary
  evaluators alike.  `whitebox_formula_explicit_hole` makes the hole *explicit* for De Morgan
  formulas: every formula computing the `AND` of all `ℓ` variables has at least `ℓ` leaves, so
  the truth-table map on formulas of fewer than `ℓ` leaves misses the named point `andAllFn ℓ`
  (`whitebox_formula_avoid_point`).  **Honest scope:** the near-cubic parameter
  `p < c ℓ³ / (log²ℓ log log ℓ)` of Seam 18C Theorem 1 depends on Tal's shrinkage theorem, which
  is *not* formalized here; only the counting half is, so the bound obtained is in terms of the
  description length `s` (resp. the leaf count), not of the public-occurrence count `p`.
* `p521_avoid_delTM_bridge` / `p521_avoid_formula_bridge`: wires the hole into Shield 34's
  `PolyReducesToTargetFamily` framework, so a single polynomial-size reduction from the
  `#SAT`-`Avoid` hard family to a `NIST P-521` target family `T` yields both `T ∉ P/poly` and —
  this conjunct is new — `T ∉ InP_DelTM`, via `del_inP_subset_Ppoly`.


## Section 10 — Master suite

`P521Shield53Suite` / `p521_shield53_suite`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 522

namespace RhoFloor.P521DelimitedDetTMAndNC0AvoidBarrier

open scoped BigOperators
open Cslib.Circuits
open Cslib.Circuits.Boolean
open RhoFloor.CircuitDefs
open RhoFloor.ComplexityBridge
open RhoFloor.RangeAvoidance
open RhoFloor.P521ConcretePvsNPBridge
open RhoFloor.P521UniformTMPvsNPBridge
open RhoFloor.P521CookLevinAndUniformUP
open RhoFloor.P521ZeroHypKarpLiptonAndTMHierarchy
open RhoFloor.P521ComplexityBarriers
open RhoFloor.SubexpCountingBridge
open RhoFloor.P521NonNaturalWilliamsAvoidBridge

/-! ## Section 1: The Delimited Single-Tape Machine `DelDetTM` -/

/-- Standard ternary tape alphabet with an explicit blank. -/
inductive DelSym where
  | blank : DelSym
  | zero : DelSym
  | one : DelSym
deriving DecidableEq, Repr

instance : Fintype DelSym :=
  ⟨{DelSym.blank, DelSym.zero, DelSym.one}, fun s => by cases s <;> decide⟩

/-- `DelSym.blank` is the end-of-input marker; `zero`/`one` are the two data symbols. -/
def DelSym.isBlank : DelSym → Bool
  | .blank => true
  | _ => false

@[simp] theorem DelSym.isBlank_blank : DelSym.blank.isBlank = true := rfl
@[simp] theorem DelSym.isBlank_zero : DelSym.zero.isBlank = false := rfl
@[simp] theorem DelSym.isBlank_one : DelSym.one.isBlank = false := rfl

/-- The Boolean value carried by a data symbol (`blank` reads as `false`). -/
def DelSym.toBool : DelSym → Bool
  | .one => true
  | _ => false

/-- Encode a Boolean as a data symbol. -/
def DelSym.ofBool (b : Bool) : DelSym := if b then .one else .zero

@[simp] theorem DelSym.ofBool_true : DelSym.ofBool true = DelSym.one := rfl

@[simp] theorem DelSym.ofBool_false : DelSym.ofBool false = DelSym.zero := rfl

@[simp] theorem DelSym.toBool_ofBool (b : Bool) : (DelSym.ofBool b).toBool = b := by
  cases b <;> rfl

@[simp] theorem DelSym.isBlank_ofBool (b : Bool) : (DelSym.ofBool b).isBlank = false := by
  cases b <;> rfl

/-- Head movement: exactly three options, so `|head t| ≤ t` is structural. -/
inductive DelMove where
  | left : DelMove
  | stay : DelMove
  | right : DelMove
deriving DecidableEq, Repr

/-- Integer displacement of a head move. -/
def DelMove.toInt : DelMove → Int
  | .left => -1
  | .stay => 0
  | .right => 1

theorem DelMove.toInt_bound (m : DelMove) : -1 ≤ m.toInt ∧ m.toInt ≤ 1 := by
  cases m <;> exact ⟨by decide, by decide⟩

/-- Control state of a delimited machine: the two **halting** states `acc` and `rej` carry no
outgoing transitions whatsoever, so they are absorbing by construction. -/
inductive HaltOr (S : Type) where
  | acc : HaltOr S
  | rej : HaltOr S
  | run (q : S) : HaltOr S
deriving DecidableEq, Repr

/-- `true` exactly on the accepting halting state. -/
def HaltOr.isAcc {S : Type} : HaltOr S → Bool
  | .acc => true
  | _ => false

/-- `true` exactly on the two halting states. -/
def HaltOr.isHalted {S : Type} : HaltOr S → Bool
  | .run _ => false
  | _ => true

@[simp] theorem HaltOr.isAcc_acc {S : Type} : (HaltOr.acc : HaltOr S).isAcc = true := rfl
@[simp] theorem HaltOr.isAcc_rej {S : Type} : (HaltOr.rej : HaltOr S).isAcc = false := rfl
@[simp] theorem HaltOr.isAcc_run {S : Type} (q : S) : (HaltOr.run q).isAcc = false := rfl
@[simp] theorem HaltOr.isHalted_acc {S : Type} : (HaltOr.acc : HaltOr S).isHalted = true := rfl
@[simp] theorem HaltOr.isHalted_rej {S : Type} : (HaltOr.rej : HaltOr S).isHalted = true := rfl
@[simp] theorem HaltOr.isHalted_run {S : Type} (q : S) : (HaltOr.run q).isHalted = false := rfl

/-- **Delimited deterministic single-tape Turing machine.**

Finitely many *work* states `State`, a two-way infinite ternary tape `ℤ → DelSym`, and two
absorbing halting states supplied by `HaltOr`.  There is no `move_bound` proof field (movement is
the three-element type `DelMove`) and no halting-state proof field (halting states simply have no
transition function entry). -/
structure DelDetTM where
  /-- Finite type of non-halting work states. -/
  State : Type
  /-- Decidable equality on work states. -/
  decEqState : DecidableEq State
  /-- Finiteness of the work-state type. -/
  fintypeState : Fintype State
  /-- Initial control state (may already be halting). -/
  start : HaltOr State
  /-- Transition function on work states only. -/
  delta : State → DelSym → HaltOr State × DelSym × DelMove

attribute [instance] DelDetTM.decEqState DelDetTM.fintypeState

/-- Number of work states of a delimited machine. -/
def DelDetTM.numStates (M : DelDetTM) : ℕ := Fintype.card M.State

/-- Instantaneous configuration of a delimited machine. -/
structure DelConfig (M : DelDetTM) where
  /-- Current control state. -/
  state : HaltOr M.State
  /-- Current head position. -/
  head : ℤ
  /-- Current tape contents. -/
  tape : ℤ → DelSym

/-- **The exact input convention.**  `x : Bits n` is written as data symbols on cells
`0, …, n - 1`; *every* other cell holds `blank`.  The head starts at cell `0`. -/
def DelDetTM.initConfig (M : DelDetTM) {n : ℕ} (x : Bits n) : DelConfig M where
  state := M.start
  head := 0
  tape := fun i => if h : 0 ≤ i ∧ i < (n : ℤ) then DelSym.ofBool (x ⟨i.toNat, by omega⟩) else .blank

/-- One deterministic step.  Halting states are absorbing: the configuration is returned
unchanged, tape and head included. -/
def DelDetTM.step (M : DelDetTM) (cfg : DelConfig M) : DelConfig M :=
  match cfg.state with
  | .acc => cfg
  | .rej => cfg
  | .run q =>
      let tr := M.delta q (cfg.tape cfg.head)
      { state := tr.1
        head := cfg.head + tr.2.2.toInt
        tape := fun i => if i = cfg.head then tr.2.1 else cfg.tape i }

/-- Run a delimited machine for `t` steps. -/
def DelDetTM.run (M : DelDetTM) : ℕ → DelConfig M → DelConfig M
  | 0, cfg => cfg
  | t + 1, cfg => M.step (M.run t cfg)

/-- `true` iff `M` is in its accepting halting state after exactly `T` steps on input `x`. -/
def DelDetTM.accepts (M : DelDetTM) (T : ℕ) {n : ℕ} (x : Bits n) : Bool :=
  (M.run T (M.initConfig x)).state.isAcc

/-- `true` iff `M` has halted (accepted or rejected) within `T` steps on input `x`. -/
def DelDetTM.halted (M : DelDetTM) (T : ℕ) {n : ℕ} (x : Bits n) : Bool :=
  (M.run T (M.initConfig x)).state.isHalted

/-- The decision output of a delimited machine, an alias of `accepts` kept for readability. -/
def DelDetTM.decides (M : DelDetTM) (T : ℕ) {n : ℕ} (x : Bits n) : Bool := M.accepts T x

@[simp] theorem DelDetTM.decides_eq_accepts (M : DelDetTM) (T : ℕ) {n : ℕ} (x : Bits n) :
    M.decides T x = M.accepts T x := rfl

/-! ## Section 2: Monotone Halting — Shield 47's Obstruction (ii), Removed -/

/-- Componentwise equality of configurations. -/
theorem delConfig_ext {M : DelDetTM} {c₁ c₂ : DelConfig M} (hs : c₁.state = c₂.state)
    (hh : c₁.head = c₂.head) (ht : c₁.tape = c₂.tape) : c₁ = c₂ := by
  cases c₁; cases c₂; simp_all

/-- Explicit single step out of a *work* state. -/
theorem delDetTM_step_run (M : DelDetTM) (q : M.State) (h : ℤ) (tp : ℤ → DelSym) :
    M.step { state := .run q, head := h, tape := tp } =
      { state := (M.delta q (tp h)).1
        head := h + (M.delta q (tp h)).2.2.toInt
        tape := fun i => if i = h then (M.delta q (tp h)).2.1 else tp i } := rfl

/-- Writing back the symbol just read leaves the tape unchanged. -/
theorem delTape_noop_write (tp : ℤ → DelSym) (h : ℤ) :
    (fun i : ℤ => if i = h then tp h else tp i) = tp := by
  funext i; by_cases hi : i = h <;> simp [hi]

/-- Halting states are absorbing: one step from a halted configuration changes nothing. -/
theorem delDetTM_step_of_halted (M : DelDetTM) (cfg : DelConfig M)
    (h : cfg.state.isHalted = true) : M.step cfg = cfg := by
  unfold DelDetTM.step
  cases hs : cfg.state with
  | acc => rfl
  | rej => rfl
  | run q => rw [hs] at h; exact absurd h (by simp)

/-- Splitting a run: `run (t₁ + t₂) = run t₂ ∘ run t₁`. -/
theorem delDetTM_run_add (M : DelDetTM) (t₁ t₂ : ℕ) (cfg : DelConfig M) :
    M.run (t₁ + t₂) cfg = M.run t₂ (M.run t₁ cfg) := by
  induction t₂ with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, DelDetTM.run, DelDetTM.run, ih]

/-- **Stability of a halted run.**  Once halted, the *entire* configuration is frozen, so every
larger step budget returns exactly the same configuration. -/
theorem delDetTM_run_eq_of_halted (M : DelDetTM) (cfg : DelConfig M) {T T' : ℕ} (hTT' : T ≤ T')
    (h : (M.run T cfg).state.isHalted = true) : M.run T' cfg = M.run T cfg := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hTT'
  rw [delDetTM_run_add]
  clear hTT'
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [DelDetTM.run, ih]
      exact delDetTM_step_of_halted M _ h

/-- **Monotone halting.**  Halting within `T` steps implies halting within every `T' ≥ T`. -/
theorem delDetTM_halted_mono (M : DelDetTM) {T T' : ℕ} (hTT' : T ≤ T') {n : ℕ} (x : Bits n)
    (h : M.halted T x = true) : M.halted T' x = true := by
  unfold DelDetTM.halted at *
  rw [delDetTM_run_eq_of_halted M _ hTT' h]
  exact h

/-- **Stable answers.**  Beyond the halting time the decision never changes. -/
theorem delDetTM_accepts_eq_of_halted (M : DelDetTM) {T T' : ℕ} (hTT' : T ≤ T') {n : ℕ}
    (x : Bits n) (h : M.halted T x = true) : M.accepts T' x = M.accepts T x := by
  unfold DelDetTM.accepts
  rw [delDetTM_run_eq_of_halted M _ hTT' h]

/-- **Monotone acceptance.**  Acceptance at a budget persists at every larger budget. -/
theorem delDetTM_accepts_mono (M : DelDetTM) {T T' : ℕ} (hTT' : T ≤ T') {n : ℕ} (x : Bits n)
    (h : M.accepts T x = true) : M.accepts T' x = true := by
  have hhalt : M.halted T x = true := by
    unfold DelDetTM.accepts at h
    unfold DelDetTM.halted
    cases hs : (M.run T (M.initConfig x)).state with
    | acc => rfl
    | rej => rfl
    | run q => rw [hs] at h; exact absurd h (by simp)
  rw [delDetTM_accepts_eq_of_halted M hTT' x hhalt]
  exact h

/-- **Re-timing is available for `DelDetTM`.**  This is the precise statement Shield 47 recorded
as unavailable for `DetTM`: for a machine halted by step `T₀`, the decision function is
*constant* on all budgets `≥ T₀`, so a diagonal construction may freely re-time its simulation. -/
theorem delDetTM_retiming (M : DelDetTM) {n : ℕ} (x : Bits n) (T₀ : ℕ)
    (h : M.halted T₀ x = true) :
    ∀ T₁ T₂ : ℕ, T₀ ≤ T₁ → T₀ ≤ T₂ → M.accepts T₁ x = M.accepts T₂ x := by
  intro T₁ T₂ h₁ h₂
  rw [delDetTM_accepts_eq_of_halted M h₁ x h, delDetTM_accepts_eq_of_halted M h₂ x h]

/-- Head displacement after `t` steps is at most `t` in absolute value. -/
theorem delDetTM_run_head_bound (M : DelDetTM) (cfg : DelConfig M) :
    ∀ t : ℕ, cfg.head - (t : ℤ) ≤ (M.run t cfg).head ∧ (M.run t cfg).head ≤ cfg.head + (t : ℤ)
  | 0 => by simp [DelDetTM.run]
  | t + 1 => by
      have ih := delDetTM_run_head_bound M cfg t
      rw [DelDetTM.run]
      unfold DelDetTM.step
      cases hs : (M.run t cfg).state with
      | acc => push_cast; omega
      | rej => push_cast; omega
      | run q =>
          have hm := (M.delta q ((M.run t cfg).tape (M.run t cfg).head)).2.2.toInt_bound
          dsimp only
          push_cast
          omega

/-- Head position of a run started from `initConfig` is within `[-t, t]`. -/
theorem delDetTM_init_head_bound (M : DelDetTM) {n : ℕ} (x : Bits n) (t : ℕ) :
    -(t : ℤ) ≤ (M.run t (M.initConfig x)).head ∧ (M.run t (M.initConfig x)).head ≤ (t : ℤ) := by
  have h := delDetTM_run_head_bound M (M.initConfig x) t
  have h0 : (M.initConfig x).head = 0 := rfl
  rw [h0] at h
  omega

/-! ## Section 3: The Delimiter Barrier — Shield 47's Obstruction (i), Made Formal -/

/-- The all-`false` input of length `n`. -/
def allFalse (n : ℕ) : Bits n := fun _ => false

/-- Transition function of the blank seeker: walk right over data symbols, accept on the first
blank. -/
def blankSeekDelta : Unit → DelSym → HaltOr Unit × DelSym × DelMove
  | _, .blank => (.acc, .blank, .stay)
  | _, .zero => (.run (), .zero, .right)
  | _, .one => (.run (), .one, .right)

/-- The single fixed one-work-state blank seeker. -/
def blankSeekDelTM : DelDetTM where
  State := Unit
  decEqState := inferInstance
  fintypeState := inferInstance
  start := .run ()
  delta := blankSeekDelta

/-- Reading the initial tape: cells `0, …, n - 1` are data, all others blank. -/
theorem delDetTM_initConfig_tape_isBlank (M : DelDetTM) {n : ℕ} (x : Bits n) (i : ℤ) :
    ((M.initConfig x).tape i).isBlank = decide (¬ (0 ≤ i ∧ i < (n : ℤ))) := by
  unfold DelDetTM.initConfig
  dsimp only
  by_cases h : 0 ≤ i ∧ i < (n : ℤ) <;> simp [h]

/-- Transition of `blankSeekDelTM` on a data symbol: step right, stay running. -/
private theorem blankSeek_delta_data (s : DelSym) (hs : s.isBlank = false) :
    blankSeekDelTM.delta () s = (HaltOr.run (), s, DelMove.right) := by
  show blankSeekDelta () s = _
  cases s with
  | blank => exact absurd hs (by simp)
  | zero => rfl
  | one => rfl

/-- Transition of `blankSeekDelTM` on the blank delimiter: accept. -/
private theorem blankSeek_delta_blank (s : DelSym) (hs : s.isBlank = true) :
    blankSeekDelTM.delta () s = (HaltOr.acc, s, DelMove.stay) := by
  show blankSeekDelta () s = _
  cases s with
  | blank => rfl
  | zero => exact absurd hs (by simp)
  | one => exact absurd hs (by simp)

/-- The exact run of `blankSeekDelTM` for every `t ≤ n`: head at cell `t`, tape untouched, still
in its single work state. -/
private theorem blankSeek_run_le {n : ℕ} (x : Bits n) :
    ∀ t : ℕ, t ≤ n → blankSeekDelTM.run t (blankSeekDelTM.initConfig x) =
      { state := .run (), head := (t : ℤ), tape := (blankSeekDelTM.initConfig x).tape } := by
  intro t
  induction t with
  | zero =>
      intro _
      refine delConfig_ext rfl ?_ rfl
      show (0 : ℤ) = ((0 : ℕ) : ℤ)
      norm_num
  | succ t ih =>
      intro hle
      rw [DelDetTM.run, ih (by omega),
        delDetTM_step_run blankSeekDelTM () (t : ℤ) (blankSeekDelTM.initConfig x).tape]
      have hnb : (((blankSeekDelTM.initConfig x).tape (t : ℤ))).isBlank = false := by
        rw [delDetTM_initConfig_tape_isBlank]
        have hlt : (0 : ℤ) ≤ (t : ℤ) ∧ (t : ℤ) < (n : ℤ) := by
          refine ⟨Int.natCast_nonneg t, ?_⟩
          exact_mod_cast (by omega : t < n)
        simp [hlt]
      rw [blankSeek_delta_data _ hnb]
      refine delConfig_ext rfl ?_ ?_
      · show (t : ℤ) + DelMove.right.toInt = ((t + 1 : ℕ) : ℤ)
        simp only [DelMove.toInt]
        push_cast
        ring
      · exact delTape_noop_write _ _

/-- `blankSeekDelTM` reaches `acc` at step `n + 1` and stays there. -/
private theorem blankSeek_run_gt {n : ℕ} (x : Bits n) :
    ∀ t : ℕ, n < t → (blankSeekDelTM.run t (blankSeekDelTM.initConfig x)).state = .acc := by
  have hsucc : (blankSeekDelTM.run (n + 1) (blankSeekDelTM.initConfig x)).state = .acc := by
    rw [DelDetTM.run, blankSeek_run_le x n le_rfl,
      delDetTM_step_run blankSeekDelTM () (n : ℤ) (blankSeekDelTM.initConfig x).tape]
    have hb : (((blankSeekDelTM.initConfig x).tape (n : ℤ))).isBlank = true := by
      rw [delDetTM_initConfig_tape_isBlank]
      simp
    rw [blankSeek_delta_blank _ hb]
  intro t ht
  rw [delDetTM_run_eq_of_halted blankSeekDelTM _ (by omega : n + 1 ≤ t) (by rw [hsucc]; simp)]
  exact hsucc

/-- **HEADLINE 53A — one fixed `DelDetTM` decides the input length.**
For every step budget `T` and every input `x : Bits n`, `blankSeekDelTM` accepts within `T` steps
exactly when `n < T`: the blank delimiter gives *positional* access to the input length. -/
theorem blankSeekDelTM_accepts (T : ℕ) {n : ℕ} (x : Bits n) :
    blankSeekDelTM.accepts T x = decide (n < T) := by
  unfold DelDetTM.accepts
  rcases Nat.lt_or_ge n T with h | h
  · rw [blankSeek_run_gt x T h]; simp [h]
  · rw [blankSeek_run_le x T (by omega)]
    exact (decide_eq_false (by omega)).symm

/-- `blankSeekDelTM` always halts within `n + 1` steps. -/
theorem blankSeekDelTM_halted {n : ℕ} (x : Bits n) (T : ℕ) (hT : n < T) :
    blankSeekDelTM.halted T x = true := by
  unfold DelDetTM.halted
  rw [blankSeek_run_gt x T hT]
  simp

/-- **HEADLINE 53B — no `DetTM` can see the input length at a fixed budget.**
For every Shield 47 `DetTM` `M`, every step budget `T`, and all lengths `n₁ n₂`, the decision on
the all-`false` inputs agrees, because `DetTM.initConfig (allFalse n)` is *literally the same*
configuration for every `n`: the marker-free binary convention writes `false` both on the input
block and on the surrounding tape. -/
theorem detTM_decides_blind_to_input_length (M : DetTM) (T : ℕ) (n₁ n₂ : ℕ) :
    M.decides T (allFalse n₁) = M.decides T (allFalse n₂) := by
  have hcfg : M.initConfig (allFalse n₁) = M.initConfig (allFalse n₂) := by
    unfold DetTM.initConfig
    refine congrArg _ ?_
    funext i
    by_cases h₁ : 0 ≤ i ∧ i < (n₁ : ℤ) <;> by_cases h₂ : 0 ≤ i ∧ i < (n₂ : ℤ) <;>
      simp [h₁, h₂, allFalse]
  unfold DetTM.decides
  rw [hcfg]

/-- **HEADLINE 53C — the delimiter separation.**
At every positive step budget `T`, the delimited machine `blankSeekDelTM` *distinguishes* the
all-`false` inputs of lengths `0` and `T`, while **no** `DetTM` distinguishes any two all-`false`
inputs at any fixed budget.  Shield 47's tape-delimiter obstruction is therefore a genuine
model-level obstruction, and the ternary delimited alphabet removes it. -/
theorem delimiter_separation (T : ℕ) (hT : 0 < T) :
    blankSeekDelTM.accepts T (allFalse 0) ≠ blankSeekDelTM.accepts T (allFalse T) ∧
    (∀ (M : DetTM) (n₁ n₂ : ℕ), M.decides T (allFalse n₁) = M.decides T (allFalse n₂)) := by
  refine ⟨?_, fun M n₁ n₂ => detTM_decides_blind_to_input_length M T n₁ n₂⟩
  rw [blankSeekDelTM_accepts T (allFalse 0), blankSeekDelTM_accepts T (allFalse T)]
  simp [hT]

/-! ## Section 4: Uniform Delimited Complexity Classes -/

/-- **Uniform polynomial time on delimited machines.**  A single fixed `DelDetTM` must be
*halted* at the polynomial clock `c * ℓ ^ d + c` and its accept flag must agree with `L`.  The
halting requirement is what makes the answer stable at every larger budget
(`inP_DelTM_stable`), a property Shield 47 had to postulate as `InPhalt_TM`. -/
def InP_DelTM (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool) : Prop :=
  ∃ (M : DelDetTM) (c d : ℕ), ∀ ℓ (x : Bits (inBits ℓ)),
    M.halted (c * ℓ ^ d + c) x = true ∧ M.accepts (c * ℓ ^ d + c) x = L ℓ x

/-- **Uniform deterministic exponential time on delimited machines.** -/
def InEXP_DelTM (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool) : Prop :=
  ∃ (M : DelDetTM) (c d : ℕ), ∀ ℓ (x : Bits (inBits ℓ)),
    M.halted (c * 2 ^ (ℓ ^ d) + c) x = true ∧ M.accepts (c * 2 ^ (ℓ ^ d) + c) x = L ℓ x

/-- **Uniform `NP` on delimited machines.** -/
def InNP_DelTM (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool) : Prop :=
  ∃ (c₁ d₁ : ℕ) (V : ∀ ℓ, Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁)) → Bool),
    InP_DelTM (fun ℓ => inBits ℓ + (c₁ * ℓ ^ d₁ + c₁)) V ∧
    ∀ ℓ (x : Bits (inBits ℓ)),
      L ℓ x = true ↔ ∃ w : Bits (c₁ * ℓ ^ d₁ + c₁), V ℓ (Fin.append x w) = true

/-- **Uniform `UP` on delimited machines.** -/
def InUP_DelTM (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool) : Prop :=
  ∃ (c₁ d₁ : ℕ) (V : ∀ ℓ, Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁)) → Bool),
    InP_DelTM (fun ℓ => inBits ℓ + (c₁ * ℓ ^ d₁ + c₁)) V ∧
    (∀ ℓ (x : Bits (inBits ℓ)),
      L ℓ x = true ↔ ∃ w : Bits (c₁ * ℓ ^ d₁ + c₁), V ℓ (Fin.append x w) = true) ∧
    (∀ ℓ x w₁ w₂, V ℓ (Fin.append x w₁) = true → V ℓ (Fin.append x w₂) = true → w₁ = w₂)

/-- **Uniform `coUP` on delimited machines.** -/
def InCoUP_DelTM (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool) : Prop :=
  InUP_DelTM inBits (fun ℓ x => !(L ℓ x))

/-- **Uniform `Σ₂^p` on delimited machines.** -/
def InSigma2_DelTM (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool) : Prop :=
  ∃ (c₁ d₁ c₂ d₂ : ℕ)
    (V : ∀ ℓ, Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) → Bool),
    InP_DelTM (fun ℓ => inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) V ∧
    ∀ ℓ (x : Bits (inBits ℓ)),
      L ℓ x = true ↔
        ∃ y : Bits (c₁ * ℓ ^ d₁ + c₁), ∀ z : Bits (c₂ * ℓ ^ d₂ + c₂),
          V ℓ (Fin.append (Fin.append x y) z) = true

/-- **Uniform `Π₂^p` on delimited machines.** -/
def InPi2_DelTM (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool) : Prop :=
  ∃ (c₁ d₁ c₂ d₂ : ℕ)
    (V : ∀ ℓ, Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) → Bool),
    InP_DelTM (fun ℓ => inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) V ∧
    ∀ ℓ (x : Bits (inBits ℓ)),
      L ℓ x = true ↔
        ∀ y : Bits (c₁ * ℓ ^ d₁ + c₁), ∃ z : Bits (c₂ * ℓ ^ d₂ + c₂),
          V ℓ (Fin.append (Fin.append x y) z) = true

/-- **Stability of `InP_DelTM`.**  A delimited polynomial-time machine answers correctly at
*every* budget at or beyond its clock — no `InPhalt`-style side condition needed. -/
theorem inP_DelTM_stable {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (h : InP_DelTM inBits L) :
    ∃ (M : DelDetTM) (c d : ℕ), ∀ ℓ (x : Bits (inBits ℓ)) (T : ℕ), c * ℓ ^ d + c ≤ T →
      M.halted T x = true ∧ M.accepts T x = L ℓ x := by
  obtain ⟨M, c, d, hM⟩ := h
  refine ⟨M, c, d, fun ℓ x T hT => ⟨delDetTM_halted_mono M hT x (hM ℓ x).1, ?_⟩⟩
  rw [delDetTM_accepts_eq_of_halted M hT x (hM ℓ x).1]
  exact (hM ℓ x).2

/-- **HEADLINE 53D — `P_DelTM ⊆ EXP_DelTM`, directly.**
Shield 47 could only prove `P_TM ⊆ EXP_TM` through the auxiliary *stable* class `InPhalt_TM`,
because `DetTM.decides` is not monotone.  For delimited machines the containment is immediate
from monotone halting. -/
theorem inP_DelTM_subset_inEXP_DelTM {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (h : InP_DelTM inBits L) : InEXP_DelTM inBits L := by
  obtain ⟨M, c, d, hstab⟩ := inP_DelTM_stable h
  refine ⟨M, c, d, fun ℓ x => hstab ℓ x _ ?_⟩
  have h1 : ℓ ^ d ≤ 2 ^ (ℓ ^ d) := nat_le_two_pow (ℓ ^ d)
  have h2 : c * ℓ ^ d ≤ c * 2 ^ (ℓ ^ d) := Nat.mul_le_mul_left c h1
  omega

/-- `UP_DelTM ⊆ NP_DelTM`. -/
theorem inUP_DelTM_subset_inNP_DelTM {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (h : InUP_DelTM inBits L) : InNP_DelTM inBits L :=
  let ⟨c₁, d₁, V, hV, hiff, _⟩ := h
  ⟨c₁, d₁, V, hV, hiff⟩

/-! ## Section 5: Exact `DelDetTM` → `Cslib` `BoolCircuit` Tableau (`InP_DelTM ⊆ P/poly`) -/

/-- `HaltOr S` is equivalent to `Option (Option S)`. -/
def haltOrEquivOption (S : Type) : HaltOr S ≃ Option (Option S) where
  toFun := fun r =>
    match r with
    | .acc => none
    | .rej => some none
    | .run q => some (some q)
  invFun := fun o =>
    match o with
    | none => .acc
    | some none => .rej
    | some (some q) => .run q
  left_inv := by intro r; cases r <;> rfl
  right_inv := by
    intro o
    match o with
    | none => rfl
    | some none => rfl
    | some (some q) => rfl

instance haltOrFintype (S : Type) [Fintype S] [DecidableEq S] : Fintype (HaltOr S) :=
  Fintype.ofSurjective (fun o : Option (Option S) => (haltOrEquivOption S).symm o)
    (haltOrEquivOption S).symm.surjective

/-- The accept flag as a decision. -/
theorem haltOr_isAcc_eq_decide {S : Type} [DecidableEq S] (r : HaltOr S) :
    r.isAcc = decide (r = HaltOr.acc) := by cases r <;> simp

/-! ### 5A. Uniform step description -/

/-- Next control state. -/
def DelDetTM.nextState (M : DelDetTM) : HaltOr M.State → DelSym → HaltOr M.State
  | .acc, _ => .acc
  | .rej, _ => .rej
  | .run q, a => (M.delta q a).1

/-- Symbol written by one step (halting states rewrite the symbol they read). -/
def DelDetTM.writeSym (M : DelDetTM) : HaltOr M.State → DelSym → DelSym
  | .acc, a => a
  | .rej, a => a
  | .run q, a => (M.delta q a).2.1

/-- Head move of one step (halting states do not move). -/
def DelDetTM.moveOf (M : DelDetTM) : HaltOr M.State → DelSym → DelMove
  | .acc, _ => .stay
  | .rej, _ => .stay
  | .run q, a => (M.delta q a).2.2

/-- **Uniform description of one step**, valid at halting states as well, which is what makes the
tableau below a single uniform construction. -/
theorem delDetTM_step_eq (M : DelDetTM) (cfg : DelConfig M) :
    M.step cfg =
      { state := M.nextState cfg.state (cfg.tape cfg.head)
        head := cfg.head + (M.moveOf cfg.state (cfg.tape cfg.head)).toInt
        tape := fun i =>
          if i = cfg.head then M.writeSym cfg.state (cfg.tape cfg.head) else cfg.tape i } := by
  obtain ⟨st, h, tp⟩ := cfg
  cases st with
  | acc =>
      refine delConfig_ext rfl ?_ ?_
      · show h = h + DelMove.stay.toInt
        simp [DelMove.toInt]
      · exact (delTape_noop_write tp h).symm
  | rej =>
      refine delConfig_ext rfl ?_ ?_
      · show h = h + DelMove.stay.toInt
        simp [DelMove.toInt]
      · exact (delTape_noop_write tp h).symm
  | run q => rfl

/-! ### 5B. Tableau window -/

/-- Cell index of window slot `p` in a `T`-step tableau: slots `0 … 2T` cover cells `-T … T`. -/
def delCell (T : ℕ) (p : Fin (2 * T + 1)) : ℤ := (p.val : ℤ) - (T : ℤ)

theorem delCell_inj (T : ℕ) {p q : Fin (2 * T + 1)} (h : delCell T p = delCell T q) : p = q := by
  apply Fin.ext
  unfold delCell at h
  omega

/-- **Window invariant.**  After `t ≤ T` steps the head lies in the tableau window. -/
theorem delDetTM_window (M : DelDetTM) {n : ℕ} (x : Bits n) {t T : ℕ} (ht : t ≤ T) :
    ∃ p : Fin (2 * T + 1), delCell T p = (M.run t (M.initConfig x)).head := by
  obtain ⟨hlo, hhi⟩ := delDetTM_init_head_bound M x t
  have htZ : (t : ℤ) ≤ (T : ℤ) := by exact_mod_cast ht
  refine ⟨⟨((M.run t (M.initConfig x)).head + (T : ℤ)).toNat, ?_⟩, ?_⟩
  · omega
  · show (((((M.run t (M.initConfig x)).head + (T : ℤ)).toNat : ℕ) : ℤ) - (T : ℤ)) =
      (M.run t (M.initConfig x)).head
    omega

/-! ### 5C. Tableau wires -/

/-- Tableau wire: "after `t` steps the head is at window slot `pr.1` and the control state is
`pr.2`". -/
def delA (M : DelDetTM) (T t n : ℕ) (pr : Fin (2 * T + 1) × HaltOr M.State) (x : Bits n) : Bool :=
  decide ((M.run t (M.initConfig x)).head = delCell T pr.1 ∧
    (M.run t (M.initConfig x)).state = pr.2)

/-- Tableau wire: "after `t` steps window slot `p` holds the symbol `a`". -/
def delTp (M : DelDetTM) (T t n : ℕ) (a : DelSym) (p : Fin (2 * T + 1)) (x : Bits n) : Bool :=
  decide ((M.run t (M.initConfig x)).tape (delCell T p) = a)

/-- Constant deciding whether one step from `(slot, state)` reading `a` lands on `(slot', state')`. -/
def delStepHit (M : DelDetTM) (T : ℕ) (pr : Fin (2 * T + 1) × HaltOr M.State) (a : DelSym)
    (pr' : Fin (2 * T + 1) × HaltOr M.State) : Bool :=
  decide (delCell T pr.1 + (M.moveOf pr.2 a).toInt = delCell T pr'.1 ∧
    M.nextState pr.2 a = pr'.2)

/-- Constant deciding whether one step from control state `r` reading `a` writes `target`. -/
def delWriteHit (M : DelDetTM) (r : HaltOr M.State) (a : DelSym) (target : DelSym) : Bool :=
  decide (M.writeSym r a = target)

/-- Head after one more step. -/
theorem delDetTM_run_succ_head (M : DelDetTM) {n : ℕ} (x : Bits n) (t : ℕ) :
    (M.run (t + 1) (M.initConfig x)).head =
      (M.run t (M.initConfig x)).head +
        (M.moveOf (M.run t (M.initConfig x)).state
          ((M.run t (M.initConfig x)).tape (M.run t (M.initConfig x)).head)).toInt := by
  show (M.step (M.run t (M.initConfig x))).head = _
  rw [delDetTM_step_eq]

/-- Control state after one more step. -/
theorem delDetTM_run_succ_state (M : DelDetTM) {n : ℕ} (x : Bits n) (t : ℕ) :
    (M.run (t + 1) (M.initConfig x)).state =
      M.nextState (M.run t (M.initConfig x)).state
        ((M.run t (M.initConfig x)).tape (M.run t (M.initConfig x)).head) := by
  show (M.step (M.run t (M.initConfig x))).state = _
  rw [delDetTM_step_eq]

/-- Tape after one more step. -/
theorem delDetTM_run_succ_tape (M : DelDetTM) {n : ℕ} (x : Bits n) (t : ℕ) (i : ℤ) :
    (M.run (t + 1) (M.initConfig x)).tape i =
      (if i = (M.run t (M.initConfig x)).head then
          M.writeSym (M.run t (M.initConfig x)).state
            ((M.run t (M.initConfig x)).tape (M.run t (M.initConfig x)).head)
        else (M.run t (M.initConfig x)).tape i) := by
  show (M.step (M.run t (M.initConfig x))).tape i = _
  rw [delDetTM_step_eq]

/-- **Symbol read-off.**  The two tape indicators of the slot under the head select, out of any
three supplied values, exactly the value belonging to the symbol actually scanned. -/
theorem del_select_eq {n T t : ℕ} (M : DelDetTM) (x : Bits n) (p : Fin (2 * T + 1))
    (hp : delCell T p = (M.run t (M.initConfig x)).head) (v : DelSym → Bool) :
    (if delTp M T t n DelSym.blank p x then v DelSym.blank
     else if delTp M T t n DelSym.one p x then v DelSym.one
     else v DelSym.zero) =
      v ((M.run t (M.initConfig x)).tape (M.run t (M.initConfig x)).head) := by
  unfold delTp
  rw [hp]
  cases h : (M.run t (M.initConfig x)).tape (M.run t (M.initConfig x)).head <;> simp

/-- **Transition of the control wires of the tableau.** -/
theorem delA_succ (M : DelDetTM) (T t n : ℕ) (ht : t ≤ T) (x : Bits n)
    (pr' : Fin (2 * T + 1) × HaltOr M.State) :
    delA M T (t + 1) n pr' x =
      decide (∃ pr : Fin (2 * T + 1) × HaltOr M.State,
        (delA M T t n pr x &&
          (if delTp M T t n DelSym.blank pr.1 x then delStepHit M T pr DelSym.blank pr'
           else if delTp M T t n DelSym.one pr.1 x then delStepHit M T pr DelSym.one pr'
           else delStepHit M T pr DelSym.zero pr')) = true) := by
  classical
  refine decide_eq_decide.mpr ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rw [delDetTM_run_succ_head] at h1
    rw [delDetTM_run_succ_state] at h2
    obtain ⟨p, hp⟩ := delDetTM_window M x ht
    refine ⟨(p, (M.run t (M.initConfig x)).state), ?_⟩
    dsimp only
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true ⟨hp.symm, rfl⟩, ?_⟩
    rw [del_select_eq M x p hp
      (fun s => delStepHit M T (p, (M.run t (M.initConfig x)).state) s pr')]
    refine decide_eq_true ⟨?_, ?_⟩
    · dsimp only
      rw [hp]
      exact h1
    · dsimp only
      exact h2
  · rintro ⟨⟨q, r⟩, hq⟩
    dsimp only at hq
    rw [Bool.and_eq_true] at hq
    obtain ⟨hA, hsel⟩ := hq
    obtain ⟨hhead, hstate⟩ := of_decide_eq_true hA
    rw [del_select_eq M x q hhead.symm (fun s => delStepHit M T (q, r) s pr')] at hsel
    obtain ⟨hmv, hnx⟩ := of_decide_eq_true hsel
    dsimp only at hmv hnx hhead hstate
    rw [← hstate] at hmv hnx
    rw [← hhead] at hmv
    rw [delDetTM_run_succ_head, delDetTM_run_succ_state]
    exact ⟨hmv, hnx⟩

/-- **Transition of the tape wires of the tableau.** -/
theorem delTp_succ (M : DelDetTM) (T t n : ℕ) (ht : t ≤ T) (x : Bits n)
    (target : DelSym) (p' : Fin (2 * T + 1)) :
    delTp M T (t + 1) n target p' x =
      decide (∃ pr : Fin (2 * T + 1) × HaltOr M.State,
        (delA M T t n pr x &&
          (if pr.1 = p' then
             (if delTp M T t n DelSym.blank pr.1 x then delWriteHit M pr.2 DelSym.blank target
              else if delTp M T t n DelSym.one pr.1 x then delWriteHit M pr.2 DelSym.one target
              else delWriteHit M pr.2 DelSym.zero target)
           else delTp M T t n target p' x)) = true) := by
  classical
  refine decide_eq_decide.mpr ⟨?_, ?_⟩
  · intro h1
    rw [delDetTM_run_succ_tape] at h1
    obtain ⟨p, hp⟩ := delDetTM_window M x ht
    refine ⟨(p, (M.run t (M.initConfig x)).state), ?_⟩
    dsimp only
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true ⟨hp.symm, rfl⟩, ?_⟩
    by_cases hpp : p = p'
    · subst hpp
      rw [ite_eq_left (rfl : p = p),
        del_select_eq M x p hp
          (fun s => delWriteHit M (M.run t (M.initConfig x)).state s target)]
      rw [ite_eq_left hp] at h1
      exact decide_eq_true h1
    · rw [ite_eq_right hpp]
      have hne : ¬ (delCell T p' = (M.run t (M.initConfig x)).head) := by
        intro hcon
        rw [← hp] at hcon
        exact hpp (delCell_inj T hcon).symm
      rw [ite_eq_right hne] at h1
      exact decide_eq_true h1
  · rintro ⟨⟨q, r⟩, hq⟩
    dsimp only at hq
    rw [Bool.and_eq_true] at hq
    obtain ⟨hA, hsel⟩ := hq
    obtain ⟨hhead, hstate⟩ := of_decide_eq_true hA
    dsimp only at hhead hstate
    rw [delDetTM_run_succ_tape]
    by_cases hqp : q = p'
    · subst hqp
      rw [ite_eq_left (rfl : q = q),
        del_select_eq M x q hhead.symm (fun s => delWriteHit M r s target)] at hsel
      rw [ite_eq_left hhead.symm, hstate]
      exact of_decide_eq_true hsel
    · rw [ite_eq_right hqp] at hsel
      have hne : ¬ (delCell T p' = (M.run t (M.initConfig x)).head) := by
        intro hcon
        rw [hhead] at hcon
        exact hqp (delCell_inj T hcon).symm
      rw [ite_eq_right hne]
      exact of_decide_eq_true hsel

/-- Acceptance as an existential over the tableau control wires. -/
theorem delAccepts_eq_exists (M : DelDetTM) (T n : ℕ) (x : Bits n) :
    M.accepts T x = decide (∃ p : Fin (2 * T + 1), delA M T T n (p, HaltOr.acc) x = true) := by
  classical
  unfold DelDetTM.accepts
  rw [haltOr_isAcc_eq_decide]
  refine decide_eq_decide.mpr ⟨?_, ?_⟩
  · intro h
    obtain ⟨p, hp⟩ := delDetTM_window M x (le_refl T)
    exact ⟨p, decide_eq_true ⟨hp.symm, h⟩⟩
  · rintro ⟨p, hp⟩
    exact (of_decide_eq_true hp).2

/-! ### 5D. Synthesis helpers -/

/-- `if-then-else` on an already-available condition. -/
theorem syn_ite_of_mem {n : ℕ} {s : Set (Bits n → Bool)} {c u v : Bits n → Bool} {b e : ℕ}
    (hc : c ∈ s) (hu : Synthesis Boolean.interpretation s {u} b)
    (hv : Synthesis Boolean.interpretation s {v} e) :
    Synthesis Boolean.interpretation s {fun x => if c x then u x else v x} (b + e + 4) := by
  have h3 := Synthesis.or (Synthesis.and (Synthesis.of_mem hc) hu)
    (Synthesis.and (Synthesis.not (Synthesis.of_mem hc)) hv)
  have heq : (fun x => (c x && u x) || ((!c x) && v x)) = fun x => if c x then u x else v x := by
    funext x
    rcases Bool.eq_false_or_eq_true (c x) with hcx | hcx <;> rw [hcx] <;> simp
  rw [heq] at h3
  exact h3.mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- The three-way constant selector driven by two available tape indicators. -/
theorem syn_select3 {n : ℕ} {s : Set (Bits n → Bool)} {cb co : Bits n → Bool}
    (hcb : cb ∈ s) (hco : co ∈ s) (vB vO vZ : Bool) :
    Synthesis Boolean.interpretation s
      {fun x => if cb x then vB else if co x then vO else vZ} 11 :=
  syn_ite_of_mem hcb (Synthesis.const (s := s) vB)
    (syn_ite_of_mem hco (Synthesis.const (s := s) vO) (Synthesis.const (s := s) vZ))

/-- One tableau summand of the "control wire" form. -/
theorem syn_and_select3 {n : ℕ} {s : Set (Bits n → Bool)} {a cb co : Bits n → Bool}
    (ha : a ∈ s) (hcb : cb ∈ s) (hco : co ∈ s) (vB vO vZ : Bool) :
    Synthesis Boolean.interpretation s
      {fun x => a x && (if cb x then vB else if co x then vO else vZ)} 12 :=
  Synthesis.and (Synthesis.of_mem ha) (syn_select3 hcb hco vB vO vZ)

/-- One tableau summand of the "copy a neighbouring tape wire" form. -/
theorem syn_and_mem2 {n : ℕ} {s : Set (Bits n → Bool)} {a b : Bits n → Bool}
    (ha : a ∈ s) (hb : b ∈ s) :
    Synthesis Boolean.interpretation s {fun x => a x && b x} 12 :=
  (Synthesis.and (Synthesis.of_mem ha) (Synthesis.of_mem hb)).mono Set.Subset.rfl Set.Subset.rfl
    (by omega)

/-- Disjoin a family of synthesizable functions indexed by a finite type. -/
theorem syn_exists_fintype {n : ℕ} {ι : Type} [Fintype ι] {s : Set (Bits n → Bool)}
    (f : ι → Bits n → Bool) (c : ℕ)
    (h : ∀ i, Synthesis Boolean.interpretation s {f i} c) :
    Synthesis Boolean.interpretation s {fun x => decide (∃ i : ι, f i x = true)}
      (Fintype.card ι * (c + 1) + 1) := by
  classical
  have hmem := Synthesis.exists_mem (Finset.univ : Finset ι) f (fun _ => c) (fun i _ => h i)
  have hcard : (∑ _i ∈ (Finset.univ : Finset ι), (c + 1)) = Fintype.card ι * (c + 1) := by
    rw [Finset.sum_const_nat (m := c + 1) (fun _ _ => rfl), Finset.card_univ]
  rw [hcard] at hmem
  refine hmem.mono Set.Subset.rfl ?_ le_rfl
  rintro g rfl
  refine Set.mem_singleton_iff.mpr ?_
  funext x
  simp

/-- Synthesize a whole indexed family at a uniform per-member cost. -/
theorem syn_family_const {n : ℕ} {ι : Type} [Fintype ι] {s : Set (Bits n → Bool)}
    (f : ι → Bits n → Bool) (k : ℕ) (h : ∀ i, Synthesis Boolean.interpretation s {f i} k) :
    Synthesis Boolean.interpretation s (Set.range f) (Fintype.card ι * k) := by
  have hfam := Synthesis.family f (fun _ => k) h
  have hc : (∑ _i : ι, k) = Fintype.card ι * k := by
    rw [Finset.sum_const_nat (m := k) (fun _ _ => rfl), Finset.card_univ]
  rwa [hc] at hfam

/-! ### 5E. Initial tableau layer -/

/-- The initial tape, spelled out. -/
theorem delDetTM_initConfig_tape (M : DelDetTM) {n : ℕ} (x : Bits n) (i : ℤ) :
    (M.initConfig x).tape i =
      if h : 0 ≤ i ∧ i < (n : ℤ) then DelSym.ofBool (x ⟨i.toNat, by omega⟩) else DelSym.blank :=
  rfl

/-- At time `0` the control wires are constants. -/
theorem delA_zero (M : DelDetTM) (T n : ℕ) (pr : Fin (2 * T + 1) × HaltOr M.State) :
    delA M T 0 n pr = fun _ => decide ((0 : ℤ) = delCell T pr.1 ∧ M.start = pr.2) := by
  funext x
  rfl

/-- At time `0` the blank indicators are constants. -/
theorem delTp_zero_blank (M : DelDetTM) (T n : ℕ) (p : Fin (2 * T + 1)) :
    delTp M T 0 n DelSym.blank p =
      fun _ => decide (¬ (0 ≤ delCell T p ∧ delCell T p < (n : ℤ))) := by
  funext x
  show decide ((M.initConfig x).tape (delCell T p) = DelSym.blank) = _
  rw [delDetTM_initConfig_tape]
  by_cases h : 0 ≤ delCell T p ∧ delCell T p < (n : ℤ)
  · rw [dite_eq_left h, decide_eq_false (not_not_intro h)]
    rcases Bool.eq_false_or_eq_true (x ⟨(delCell T p).toNat, by omega⟩) with hx | hx <;>
      rw [hx] <;> simp
  · rw [dite_eq_right h, decide_eq_true h]
    simp

/-- At time `0` the `one` indicator of an in-range slot is an input bit. -/
theorem delTp_zero_one_in (M : DelDetTM) (T n : ℕ) (p : Fin (2 * T + 1))
    (h : 0 ≤ delCell T p ∧ delCell T p < (n : ℤ)) :
    delTp M T 0 n DelSym.one p = fun x => x ⟨(delCell T p).toNat, by omega⟩ := by
  funext x
  show decide ((M.initConfig x).tape (delCell T p) = DelSym.one) = _
  rw [delDetTM_initConfig_tape, dite_eq_left h]
  rcases Bool.eq_false_or_eq_true (x ⟨(delCell T p).toNat, by omega⟩) with hx | hx <;>
    rw [hx] <;> simp

/-- At time `0` the `one` indicator of an out-of-range slot is the constant `false`. -/
theorem delTp_zero_one_out (M : DelDetTM) (T n : ℕ) (p : Fin (2 * T + 1))
    (h : ¬ (0 ≤ delCell T p ∧ delCell T p < (n : ℤ))) :
    delTp M T 0 n DelSym.one p = fun _ => false := by
  funext x
  show decide ((M.initConfig x).tape (delCell T p) = DelSym.one) = _
  rw [delDetTM_initConfig_tape, dite_eq_right h]
  simp

/-! ### 5F. The delimited tableau simulator -/

/-- Explicit per-step De Morgan gate budget of the delimited tableau: `QH` is the number of
control states (work states plus the two halting states) and `W` the window width. -/
def delStepCost (QH W : ℕ) : ℕ := (W * QH + 2 * W) * (W * QH * 13 + 1)

/-- Total explicit De Morgan gate budget of the `T`-step delimited tableau,
`O(T · (T · QH)²) = O(T³ · QH²)`. -/
def delCircuitBudget (QH T : ℕ) : ℕ :=
  2 + T * delStepCost QH (2 * T + 1) + (2 * T + 2)

/-- **HEADLINE 53H — exact `DelDetTM` → `Cslib` `BoolCircuit` tableau simulator.**
For EVERY delimited machine `M`, EVERY input width `n` and EVERY step budget `T` there is a
`Cslib` De Morgan `BoolCircuit n 1` of size at most `delCircuitBudget (card (HaltOr M.State)) T`
computing `M.accepts T` identically on all `2 ^ n` inputs. -/
theorem delDetTM_computableInSize (M : DelDetTM) (n T : ℕ) :
    ComputableInSize n (delCircuitBudget (Fintype.card (HaltOr M.State)) T)
      (fun x => M.accepts T x) := by
  classical
  let cfgSet : ℕ → Set (Bits n → Bool) := fun t =>
    (({fun _ => false} ∪ {fun _ => true}) ∪ Set.range (delA M T t n)) ∪
      (Set.range (delTp M T t n DelSym.blank) ∪ Set.range (delTp M T t n DelSym.one))
  have hmemF : ∀ t : ℕ, (fun _ : Bits n => false) ∈ cfgSet t :=
    fun _ => Or.inl (Or.inl (Or.inl rfl))
  have hmemT : ∀ t : ℕ, (fun _ : Bits n => true) ∈ cfgSet t :=
    fun _ => Or.inl (Or.inl (Or.inr rfl))
  have hmemA : ∀ (t : ℕ) (pr : Fin (2 * T + 1) × HaltOr M.State),
      delA M T t n pr ∈ cfgSet t := fun _ pr => Or.inl (Or.inr ⟨pr, rfl⟩)
  have hmemB : ∀ (t : ℕ) (p : Fin (2 * T + 1)),
      delTp M T t n DelSym.blank p ∈ cfgSet t := fun _ p => Or.inr (Or.inl ⟨p, rfl⟩)
  have hmemO : ∀ (t : ℕ) (p : Fin (2 * T + 1)),
      delTp M T t n DelSym.one p ∈ cfgSet t := fun _ p => Or.inr (Or.inr ⟨p, rfl⟩)
  have hcardP : Fintype.card (Fin (2 * T + 1) × HaltOr M.State) =
      (2 * T + 1) * Fintype.card (HaltOr M.State) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  -- Base layer: every time-`0` wire is a constant or an input bit.
  have hbase : Synthesis Boolean.interpretation (inputs n) (cfgSet 0) 2 := by
    have hc : Synthesis Boolean.interpretation (inputs n)
        ({fun _ : Bits n => false} ∪ {fun _ : Bits n => true}) 2 :=
      (Synthesis.const (s := inputs n) false).union (Synthesis.const (s := inputs n) true)
    have hft : Synthesis Boolean.interpretation (inputs n)
        (inputs n ∪ ({fun _ : Bits n => false} ∪ {fun _ : Bits n => true})) 2 :=
      ((Synthesis.of_subset Set.Subset.rfl).union hc).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    refine hft.mono Set.Subset.rfl ?_ le_rfl
    rintro f (((hf | hf) | ⟨pr, rfl⟩) | (⟨p, rfl⟩ | ⟨p, rfl⟩))
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr hf)
    · rw [delA_zero]
      by_cases hb : (0 : ℤ) = delCell T pr.1 ∧ M.start = pr.2
      · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr
          (funext fun _ => decide_eq_true hb)))
      · exact Or.inr (Or.inl (Set.mem_singleton_iff.mpr
          (funext fun _ => decide_eq_false hb)))
    · rw [delTp_zero_blank]
      by_cases hb : 0 ≤ delCell T p ∧ delCell T p < (n : ℤ)
      · exact Or.inr (Or.inl (Set.mem_singleton_iff.mpr
          (funext fun _ => decide_eq_false (not_not_intro hb))))
      · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr
          (funext fun _ => decide_eq_true hb)))
    · by_cases hb : 0 ≤ delCell T p ∧ delCell T p < (n : ℤ)
      · rw [delTp_zero_one_in M T n p hb]
        exact Or.inl ⟨⟨(delCell T p).toNat, by omega⟩, rfl⟩
      · rw [delTp_zero_one_out M T n p hb]
        exact Or.inr (Or.inl rfl)
  -- One tableau step.
  have hstep : ∀ t : ℕ, t ≤ T →
      Synthesis Boolean.interpretation (cfgSet t) (cfgSet (t + 1))
        (delStepCost (Fintype.card (HaltOr M.State)) (2 * T + 1)) := by
    intro t ht
    set k : ℕ := (2 * T + 1) * Fintype.card (HaltOr M.State) * 13 + 1 with hk
    have hAone : ∀ pr' : Fin (2 * T + 1) × HaltOr M.State,
        Synthesis Boolean.interpretation (cfgSet t) {delA M T (t + 1) n pr'} k := by
      intro pr'
      have hfun : delA M T (t + 1) n pr' =
          fun x => decide (∃ pr : Fin (2 * T + 1) × HaltOr M.State,
            (delA M T t n pr x &&
              (if delTp M T t n DelSym.blank pr.1 x then delStepHit M T pr DelSym.blank pr'
               else if delTp M T t n DelSym.one pr.1 x then delStepHit M T pr DelSym.one pr'
               else delStepHit M T pr DelSym.zero pr')) = true) :=
        funext fun x => delA_succ M T t n ht x pr'
      rw [hfun]
      have hsyn := syn_exists_fintype (s := cfgSet t)
        (fun pr : Fin (2 * T + 1) × HaltOr M.State => fun x =>
          delA M T t n pr x &&
            (if delTp M T t n DelSym.blank pr.1 x then delStepHit M T pr DelSym.blank pr'
             else if delTp M T t n DelSym.one pr.1 x then delStepHit M T pr DelSym.one pr'
             else delStepHit M T pr DelSym.zero pr')) 12
        (fun pr => syn_and_select3 (hmemA t pr) (hmemB t pr.1) (hmemO t pr.1) _ _ _)
      rw [hcardP] at hsyn
      exact hsyn
    have hTpone : ∀ (target : DelSym) (p' : Fin (2 * T + 1)),
        delTp M T t n target p' ∈ cfgSet t →
        Synthesis Boolean.interpretation (cfgSet t) {delTp M T (t + 1) n target p'} k := by
      intro target p' hmemTarget
      have hfun : delTp M T (t + 1) n target p' =
          fun x => decide (∃ pr : Fin (2 * T + 1) × HaltOr M.State,
            (delA M T t n pr x &&
              (if pr.1 = p' then
                 (if delTp M T t n DelSym.blank pr.1 x then delWriteHit M pr.2 DelSym.blank target
                  else if delTp M T t n DelSym.one pr.1 x then delWriteHit M pr.2 DelSym.one target
                  else delWriteHit M pr.2 DelSym.zero target)
               else delTp M T t n target p' x)) = true) :=
        funext fun x => delTp_succ M T t n ht x target p'
      rw [hfun]
      have hinner : ∀ pr : Fin (2 * T + 1) × HaltOr M.State,
          Synthesis Boolean.interpretation (cfgSet t)
            {fun x => delA M T t n pr x &&
              (if pr.1 = p' then
                 (if delTp M T t n DelSym.blank pr.1 x then delWriteHit M pr.2 DelSym.blank target
                  else if delTp M T t n DelSym.one pr.1 x then delWriteHit M pr.2 DelSym.one target
                  else delWriteHit M pr.2 DelSym.zero target)
               else delTp M T t n target p' x)} 12 := by
        intro pr
        by_cases hpp : pr.1 = p'
        · have heq : (fun x => delA M T t n pr x &&
                (if pr.1 = p' then
                   (if delTp M T t n DelSym.blank pr.1 x then delWriteHit M pr.2 DelSym.blank target
                    else if delTp M T t n DelSym.one pr.1 x then
                      delWriteHit M pr.2 DelSym.one target
                    else delWriteHit M pr.2 DelSym.zero target)
                 else delTp M T t n target p' x)) =
              (fun x => delA M T t n pr x &&
                 (if delTp M T t n DelSym.blank pr.1 x then delWriteHit M pr.2 DelSym.blank target
                  else if delTp M T t n DelSym.one pr.1 x then delWriteHit M pr.2 DelSym.one target
                  else delWriteHit M pr.2 DelSym.zero target)) :=
            funext fun x => by rw [ite_eq_left hpp]
          rw [heq]
          exact syn_and_select3 (hmemA t pr) (hmemB t pr.1) (hmemO t pr.1) _ _ _
        · have heq : (fun x => delA M T t n pr x &&
                (if pr.1 = p' then
                   (if delTp M T t n DelSym.blank pr.1 x then delWriteHit M pr.2 DelSym.blank target
                    else if delTp M T t n DelSym.one pr.1 x then
                      delWriteHit M pr.2 DelSym.one target
                    else delWriteHit M pr.2 DelSym.zero target)
                 else delTp M T t n target p' x)) =
              (fun x => delA M T t n pr x && delTp M T t n target p' x) :=
            funext fun x => by rw [ite_eq_right hpp]
          rw [heq]
          exact syn_and_mem2 (hmemA t pr) hmemTarget
      have hsyn := syn_exists_fintype (s := cfgSet t) _ 12 hinner
      rw [hcardP] at hsyn
      exact hsyn
    have hAfam : Synthesis Boolean.interpretation (cfgSet t) (Set.range (delA M T (t + 1) n))
        ((2 * T + 1) * Fintype.card (HaltOr M.State) * k) := by
      have h := syn_family_const (s := cfgSet t) (delA M T (t + 1) n) k hAone
      rwa [hcardP] at h
    have hBfam : Synthesis Boolean.interpretation (cfgSet t)
        (Set.range (delTp M T (t + 1) n DelSym.blank)) ((2 * T + 1) * k) := by
      have h := syn_family_const (s := cfgSet t) (delTp M T (t + 1) n DelSym.blank) k
        (fun p => hTpone DelSym.blank p (hmemB t p))
      rwa [Fintype.card_fin] at h
    have hOfam : Synthesis Boolean.interpretation (cfgSet t)
        (Set.range (delTp M T (t + 1) n DelSym.one)) ((2 * T + 1) * k) := by
      have h := syn_family_const (s := cfgSet t) (delTp M T (t + 1) n DelSym.one) k
        (fun p => hTpone DelSym.one p (hmemO t p))
      rwa [Fintype.card_fin] at h
    have hconst : Synthesis Boolean.interpretation (cfgSet t)
        ({fun _ : Bits n => false} ∪ {fun _ : Bits n => true}) 0 := by
      refine Synthesis.of_subset ?_
      rintro f (hf | hf)
      · rw [Set.mem_singleton_iff] at hf; subst hf; exact hmemF t
      · rw [Set.mem_singleton_iff] at hf; subst hf; exact hmemT t
    have htotal := ((hconst.union hAfam).union (hBfam.union hOfam))
    refine htotal.mono Set.Subset.rfl Set.Subset.rfl ?_
    unfold delStepCost
    rw [hk]
    ring_nf
    omega
  -- Chain the layers.
  have hchain : ∀ t : ℕ, t ≤ T →
      Synthesis Boolean.interpretation (inputs n) (cfgSet t)
        (2 + t * delStepCost (Fintype.card (HaltOr M.State)) (2 * T + 1)) := by
    intro t
    induction t with
    | zero => intro _; simpa using hbase
    | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 : Synthesis Boolean.interpretation (inputs n ∪ cfgSet t) (cfgSet (t + 1))
            (delStepCost (Fintype.card (HaltOr M.State)) (2 * T + 1)) :=
          (hstep t (by omega)).mono Set.subset_union_right Set.Subset.rfl le_rfl
        refine (h1.trans h2).mono Set.Subset.rfl Set.Subset.rfl ?_
        ring_nf
        omega
  have hfinal := hchain T le_rfl
  -- Extract the accept wire.
  have hacc : Synthesis Boolean.interpretation (cfgSet T) {fun x => M.accepts T x} (2 * T + 2) := by
    have hsyn := syn_exists_fintype (s := cfgSet T)
      (fun p : Fin (2 * T + 1) => delA M T T n (p, HaltOr.acc)) 0
      (fun p => Synthesis.of_mem (hmemA T (p, HaltOr.acc)))
    rw [Fintype.card_fin] at hsyn
    refine hsyn.mono Set.Subset.rfl ?_ (by omega)
    rintro g rfl
    refine Set.mem_singleton_iff.mpr (funext fun x => ?_)
    rw [delAccepts_eq_exists M T n x]
    exact decide_eq_decide.mpr Iff.rfl
  have hsingle : Synthesis Boolean.interpretation (inputs n) {fun x => M.accepts T x}
      (delCircuitBudget (Fintype.card (HaltOr M.State)) T) := by
    refine (hfinal.trans
      (hacc.mono Set.subset_union_right Set.Subset.rfl le_rfl)).mono
        Set.Subset.rfl Set.Subset.rfl ?_
    unfold delCircuitBudget
    omega
  obtain ⟨C, hC_eval, hC_size⟩ := hsingle.exists_circuit
  exact ⟨C, hC_size, fun x => congrFun (hC_eval x) 0⟩

/-! ### 5G. `InP_DelTM ⊆ P/poly` -/

/-- `(u + 1) ^ 3 ≤ 8 * u ^ 3 + 8` for every natural `u`. -/
theorem cube_succ_le (u : ℕ) : (u + 1) ^ 3 ≤ 8 * u ^ 3 + 8 := by
  rcases Nat.eq_zero_or_pos u with h | h
  · subst h; norm_num
  · have ha : u ≤ u ^ 3 := Nat.le_self_pow (by norm_num) u
    have hb : u ^ 2 ≤ u ^ 3 := Nat.pow_le_pow_right h (by norm_num)
    nlinarith [ha, hb]

/-- Closed cubic form of the delimited tableau budget. -/
theorem delCircuitBudget_le_cube (QH P : ℕ) :
    delCircuitBudget QH P ≤ ((QH + 2) * (QH * 13 + 1) + 4) * (2 * P + 1) ^ 3 := by
  have h2 : 2 * P + 1 ≤ (2 * P + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hb : (2 * P + 1) * QH * 13 + 1 ≤ (2 * P + 1) * (QH * 13 + 1) := by
    have he : (2 * P + 1) * (QH * 13 + 1) = (2 * P + 1) * QH * 13 + (2 * P + 1) := by ring
    rw [he]
    exact Nat.add_le_add_left (by omega) _
  have h1 : P * (((2 * P + 1) * QH + 2 * (2 * P + 1)) * ((2 * P + 1) * QH * 13 + 1))
      ≤ (QH + 2) * (QH * 13 + 1) * (2 * P + 1) ^ 3 := by
    calc P * (((2 * P + 1) * QH + 2 * (2 * P + 1)) * ((2 * P + 1) * QH * 13 + 1))
        = P * ((2 * P + 1) * (QH + 2) * ((2 * P + 1) * QH * 13 + 1)) := by ring
      _ ≤ (2 * P + 1) * ((2 * P + 1) * (QH + 2) * ((2 * P + 1) * (QH * 13 + 1))) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hb)
      _ = (QH + 2) * (QH * 13 + 1) * (2 * P + 1) ^ 3 := by ring
  have h3 : 4 + 2 * P ≤ 4 * (2 * P + 1) ^ 3 :=
    le_trans (by omega) (Nat.mul_le_mul_left 4 h2)
  unfold delCircuitBudget delStepCost
  calc 2 + P * (((2 * P + 1) * QH + 2 * (2 * P + 1)) * ((2 * P + 1) * QH * 13 + 1)) + (2 * P + 2)
      = (4 + 2 * P)
        + P * (((2 * P + 1) * QH + 2 * (2 * P + 1)) * ((2 * P + 1) * QH * 13 + 1)) := by ring
    _ ≤ 4 * (2 * P + 1) ^ 3 + (QH + 2) * (QH * 13 + 1) * (2 * P + 1) ^ 3 := Nat.add_le_add h3 h1
    _ = ((QH + 2) * (QH * 13 + 1) + 4) * (2 * P + 1) ^ 3 := by ring

/-- Cubic growth of the tableau budget in the step budget, in the shape `K * u ^ 3 + K`. -/
theorem delCircuitBudget_le_poly_aux (QH c u : ℕ) :
    delCircuitBudget QH (c * u + c)
      ≤ 8 * (((QH + 2) * (QH * 13 + 1) + 4) * (2 * c + 1) ^ 3) * u ^ 3
        + 8 * (((QH + 2) * (QH * 13 + 1) + 4) * (2 * c + 1) ^ 3) := by
  have hle : 2 * (c * u + c) + 1 ≤ (2 * c + 1) * (u + 1) := by
    have he : (2 * c + 1) * (u + 1) = 2 * (c * u + c) + 1 + u := by ring
    rw [he]
    exact Nat.le_add_right _ u
  calc delCircuitBudget QH (c * u + c)
      ≤ ((QH + 2) * (QH * 13 + 1) + 4) * (2 * (c * u + c) + 1) ^ 3 :=
        delCircuitBudget_le_cube QH (c * u + c)
    _ ≤ ((QH + 2) * (QH * 13 + 1) + 4) * ((2 * c + 1) * (u + 1)) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)
    _ = ((QH + 2) * (QH * 13 + 1) + 4) * (2 * c + 1) ^ 3 * (u + 1) ^ 3 := by ring
    _ ≤ ((QH + 2) * (QH * 13 + 1) + 4) * (2 * c + 1) ^ 3 * (8 * u ^ 3 + 8) :=
        Nat.mul_le_mul_left _ (cube_succ_le u)
    _ = 8 * (((QH + 2) * (QH * 13 + 1) + 4) * (2 * c + 1) ^ 3) * u ^ 3
        + 8 * (((QH + 2) * (QH * 13 + 1) + 4) * (2 * c + 1) ^ 3) := by ring

/-- The delimited tableau budget at a polynomial clock is polynomial of degree `3 * d`. -/
theorem delCircuitBudget_le_poly (QH c d ℓ : ℕ) :
    delCircuitBudget QH (c * ℓ ^ d + c)
      ≤ 8 * (((QH + 2) * (QH * 13 + 1) + 4) * (2 * c + 1) ^ 3) * ℓ ^ (3 * d)
        + 8 * (((QH + 2) * (QH * 13 + 1) + 4) * (2 * c + 1) ^ 3) := by
  have hpow : ℓ ^ (3 * d) = (ℓ ^ d) ^ 3 := by rw [Nat.mul_comm 3 d, pow_mul]
  rw [hpow]
  exact delCircuitBudget_le_poly_aux QH c (ℓ ^ d)

/-- **HEADLINE 53I — 100% unconditional `InP_DelTM ⊆ P/poly`.**
Every language family decided by a single uniform polynomial-time *delimited* machine has
polynomial-size `Cslib` De Morgan Boolean circuits.  Zero hypotheses, zero axioms beyond the
three Lean standard ones. -/
theorem del_inP_subset_Ppoly {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (hP : InP_DelTM inBits L) : ComplexityBridge.HasPolySizeCircuits inBits L := by
  obtain ⟨M, c, d, hM⟩ := hP
  refine ⟨8 * (((Fintype.card (HaltOr M.State) + 2) *
      (Fintype.card (HaltOr M.State) * 13 + 1) + 4) * (2 * c + 1) ^ 3), 3 * d, fun ℓ => ?_⟩
  obtain ⟨C, hC_size, hC_eval⟩ := delDetTM_computableInSize M (inBits ℓ) (c * ℓ ^ d + c)
  refine ⟨C, le_trans hC_size (delCircuitBudget_le_poly _ c d ℓ), fun x => ?_⟩
  rw [hC_eval x]
  exact (hM ℓ x).2

/-! ## Section 6: Complement Closure, Compilation and the Hierarchy -/

/-! ### 6A. Exchanging the two verdicts -/

/-- Exchange the two halting verdicts; work states are untouched. -/
def HaltOr.swap {S : Type} : HaltOr S → HaltOr S
  | .acc => .rej
  | .rej => .acc
  | .run q => .run q

@[simp] theorem HaltOr.swap_acc {S : Type} : (HaltOr.acc : HaltOr S).swap = HaltOr.rej := rfl
@[simp] theorem HaltOr.swap_rej {S : Type} : (HaltOr.rej : HaltOr S).swap = HaltOr.acc := rfl
@[simp] theorem HaltOr.swap_run {S : Type} (q : S) : (HaltOr.run q).swap = HaltOr.run q := rfl

@[simp] theorem HaltOr.isHalted_swap {S : Type} (s : HaltOr S) :
    s.swap.isHalted = s.isHalted := by cases s <;> rfl

theorem HaltOr.isAcc_swap_of_halted {S : Type} (s : HaltOr S) (h : s.isHalted = true) :
    s.swap.isAcc = !s.isAcc := by
  cases s with
  | acc => rfl
  | rej => rfl
  | run q => exact absurd h (by simp)

/-- **The complement machine.**  Identical tape behaviour with the two verdicts exchanged.
This is precisely the construction Shield 47 could *not* state for `DetTM`, whose exact-step
`decides` is not monotone in the budget. -/
def DelDetTM.flip (M : DelDetTM) : DelDetTM where
  State := M.State
  decEqState := M.decEqState
  fintypeState := M.fintypeState
  start := M.start.swap
  delta := fun q s => ((M.delta q s).1.swap, (M.delta q s).2.1, (M.delta q s).2.2)

@[simp] theorem DelDetTM.flip_numStates (M : DelDetTM) : M.flip.numStates = M.numStates := rfl

/-- Transport a configuration to the complement machine. -/
def DelDetTM.flipConfig (M : DelDetTM) (cfg : DelConfig M) : DelConfig M.flip where
  state := cfg.state.swap
  head := cfg.head
  tape := cfg.tape

theorem delDetTM_flip_step (M : DelDetTM) (cfg : DelConfig M) :
    M.flip.step (M.flipConfig cfg) = M.flipConfig (M.step cfg) := by
  obtain ⟨s, h, tp⟩ := cfg
  cases s <;> rfl

theorem delDetTM_flip_run (M : DelDetTM) (t : ℕ) (cfg : DelConfig M) :
    M.flip.run t (M.flipConfig cfg) = M.flipConfig (M.run t cfg) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [DelDetTM.run, DelDetTM.run, ih, delDetTM_flip_step]

theorem delDetTM_flip_initConfig (M : DelDetTM) {n : ℕ} (x : Bits n) :
    M.flip.initConfig x = M.flipConfig (M.initConfig x) := rfl

@[simp] theorem delDetTM_flip_halted (M : DelDetTM) (T : ℕ) {n : ℕ} (x : Bits n) :
    M.flip.halted T x = M.halted T x := by
  unfold DelDetTM.halted
  rw [delDetTM_flip_initConfig, delDetTM_flip_run]
  exact HaltOr.isHalted_swap _

theorem delDetTM_flip_accepts (M : DelDetTM) (T : ℕ) {n : ℕ} (x : Bits n)
    (h : M.halted T x = true) : M.flip.accepts T x = !(M.accepts T x) := by
  unfold DelDetTM.accepts
  rw [delDetTM_flip_initConfig, delDetTM_flip_run]
  exact HaltOr.isAcc_swap_of_halted _ h

/-- **HEADLINE 53J — `InP_DelTM` is closed under complement**, unconditionally. -/
theorem inP_DelTM_closed_under_complement {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (h : InP_DelTM inBits L) : InP_DelTM inBits (fun ℓ x => !(L ℓ x)) := by
  obtain ⟨M, c, d, hM⟩ := h
  refine ⟨M.flip, c, d, fun ℓ x => ⟨?_, ?_⟩⟩
  · rw [delDetTM_flip_halted]
    exact (hM ℓ x).1
  · rw [delDetTM_flip_accepts M _ x (hM ℓ x).1, (hM ℓ x).2]

/-- `InEXP_DelTM` is closed under complement too. -/
theorem inEXP_DelTM_closed_under_complement {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (h : InEXP_DelTM inBits L) : InEXP_DelTM inBits (fun ℓ x => !(L ℓ x)) := by
  obtain ⟨M, c, d, hM⟩ := h
  refine ⟨M.flip, c, d, fun ℓ x => ⟨?_, ?_⟩⟩
  · rw [delDetTM_flip_halted]
    exact (hM ℓ x).1
  · rw [delDetTM_flip_accepts M _ x (hM ℓ x).1, (hM ℓ x).2]

/-! ### 6B. The per-length `BoolCircuit → DelDetTM` compiler

The machine below is the exact converse of the Section 5 tableau simulator **at one input
width**: it reads the `n` data cells left to right, stops at the first `blank` delimiter — the
delimiter is what makes this possible at all — and halts in the verdict state dictated by `f`.

**Honest cost accounting.**  Its work-state count is `(n + 1) * 2 ^ n`, i.e. *exponential* in
`n`; only its running time, `n + 1`, is small.  It is therefore a genuine per-length compiler
and NOT a polynomial-size uniform one (Shield 47's `compileCircuitToDetTM` is the polynomial
construction, for the undelimited `DetTM` model).  Every statement below is scoped to a single
fixed width `n`, except `inP_DelTM_of_constant_width`, which is scoped to families of one fixed
width that do not vary with the index `ℓ`. -/

/-- Work states of the per-length reader: `(k, w)` records that `k` input cells have been read
and `w` holds the bits read so far (positions `≥ k` are padding). -/
abbrev TrieState (n : ℕ) : Type := Fin (n + 1) × Bits n

/-- The partial record of the first `t` input bits. -/
def trieW (n : ℕ) (x : Bits n) (t : ℕ) : Bits n := fun i => x i && decide (i.val < t)

theorem trieW_zero (n : ℕ) (x : Bits n) : trieW n x 0 = allFalse n := by
  funext i
  simp [trieW, allFalse]

theorem trieW_full (n : ℕ) (x : Bits n) : trieW n x n = x := by
  funext i
  simp [trieW, i.isLt]

theorem trieW_succ (n : ℕ) (x : Bits n) (t : ℕ) (ht : t < n) :
    Function.update (trieW n x t) ⟨t, ht⟩ (x ⟨t, ht⟩) = trieW n x (t + 1) := by
  funext i
  rw [Function.update_apply]
  rcases eq_or_ne i (⟨t, ht⟩ : Fin n) with hi | hi
  · subst hi
    simp [trieW]
  · have hne : (i : ℕ) ≠ t := fun h => hi (Fin.ext h)
    rw [ite_eq_right hi]
    simp only [trieW]
    rcases Nat.lt_or_ge (i : ℕ) t with h1 | h1
    · rw [decide_eq_true h1, decide_eq_true (show (i : ℕ) < t + 1 by omega)]
    · rw [decide_eq_false (show ¬ (i : ℕ) < t by omega),
        decide_eq_false (show ¬ (i : ℕ) < t + 1 by omega)]

/-- Next control state of the per-length reader. -/
def trieNext (n : ℕ) (f : Bits n → Bool) (kw : TrieState n) (s : DelSym) : HaltOr (TrieState n) :=
  if h : kw.1.val < n then
    HaltOr.run (⟨kw.1.val + 1, by omega⟩, Function.update kw.2 ⟨kw.1.val, h⟩ s.toBool)
  else (if f kw.2 then HaltOr.acc else HaltOr.rej)

/-- Head move of the per-length reader: right while input remains, then stay. -/
def trieMove (n : ℕ) (kw : TrieState n) : DelMove :=
  if kw.1.val < n then DelMove.right else DelMove.stay

/-- Transition function of the per-length reader.  It always writes back the symbol it read,
so the tape is never modified. -/
def trieDelta (n : ℕ) (f : Bits n → Bool) (kw : TrieState n) (s : DelSym) :
    HaltOr (TrieState n) × DelSym × DelMove := (trieNext n f kw s, s, trieMove n kw)

/-- The per-length reader machine for a Boolean function `f : Bits n → Bool`. -/
def trieDelTM (n : ℕ) (f : Bits n → Bool) : DelDetTM where
  State := TrieState n
  decEqState := inferInstance
  fintypeState := inferInstance
  start := HaltOr.run (⟨0, Nat.succ_pos n⟩, allFalse n)
  delta := trieDelta n f

theorem trieNext_lt (n : ℕ) (f : Bits n → Bool) (t : ℕ) (pf : t < n + 1) (w : Bits n) (s : DelSym)
    (h : t < n) :
    trieNext n f ((⟨t, pf⟩ : Fin (n + 1)), w) s =
      HaltOr.run ((⟨t + 1, by omega⟩ : Fin (n + 1)), Function.update w ⟨t, h⟩ s.toBool) :=
  dite_eq_left h

theorem trieNext_ge (n : ℕ) (f : Bits n → Bool) (pf : n < n + 1) (w : Bits n) (s : DelSym) :
    trieNext n f ((⟨n, pf⟩ : Fin (n + 1)), w) s = (if f w then HaltOr.acc else HaltOr.rej) :=
  dite_eq_right (Nat.lt_irrefl n)

theorem trieMove_lt (n : ℕ) (t : ℕ) (pf : t < n + 1) (w : Bits n) (h : t < n) :
    trieMove n ((⟨t, pf⟩ : Fin (n + 1)), w) = DelMove.right :=
  ite_eq_left h

/-- **The reader's invariant.**  After `t ≤ n` steps the head sits on cell `t`, the tape is
untouched, and the state records exactly the first `t` input bits. -/
theorem trieDelTM_run_aux (n : ℕ) (f : Bits n → Bool) (x : Bits n) :
    ∀ t : ℕ, (ht : t ≤ n) →
      ((trieDelTM n f).run t ((trieDelTM n f).initConfig x)).state
          = HaltOr.run ((⟨t, by omega⟩ : Fin (n + 1)), trieW n x t) ∧
        ((trieDelTM n f).run t ((trieDelTM n f).initConfig x)).head = (t : ℤ) ∧
        ((trieDelTM n f).run t ((trieDelTM n f).initConfig x)).tape
          = ((trieDelTM n f).initConfig x).tape := by
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨?_, rfl, rfl⟩
      show HaltOr.run ((⟨0, Nat.succ_pos n⟩ : Fin (n + 1)), allFalse n)
        = HaltOr.run ((⟨0, _⟩ : Fin (n + 1)), trieW n x 0)
      rw [trieW_zero]
  | succ t ih =>
      intro ht
      have htn : t < n := by omega
      obtain ⟨hs, hh, htp⟩ := ih (by omega)
      have hin : (0 : ℤ) ≤ (t : ℤ) ∧ (t : ℤ) < (n : ℤ) := by
        refine ⟨Int.natCast_nonneg t, ?_⟩
        exact_mod_cast htn
      have hread : ((trieDelTM n f).initConfig x).tape (t : ℤ) = DelSym.ofBool (x ⟨t, htn⟩) := by
        rw [delDetTM_initConfig_tape, dite_eq_left hin]
        simp
      refine ⟨?_, ?_, ?_⟩
      · rw [delDetTM_run_succ_state, hs, htp, hh, hread]
        show trieNext n f ((⟨t, _⟩ : Fin (n + 1)), trieW n x t)
          (DelSym.ofBool (x ⟨t, htn⟩)) = _
        rw [trieNext_lt n f t _ (trieW n x t) (DelSym.ofBool (x ⟨t, htn⟩)) htn,
          DelSym.toBool_ofBool, trieW_succ]
      · rw [delDetTM_run_succ_head, hs, htp, hh]
        show (t : ℤ) + (trieMove n ((⟨t, _⟩ : Fin (n + 1)), trieW n x t)).toInt = ((t + 1 : ℕ) : ℤ)
        rw [trieMove_lt n t _ (trieW n x t) htn]
        show (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ)
        omega
      · funext i
        rw [delDetTM_run_succ_tape, hs, htp, hh]
        show (if i = (t : ℤ) then ((trieDelTM n f).initConfig x).tape (t : ℤ)
          else ((trieDelTM n f).initConfig x).tape i) = ((trieDelTM n f).initConfig x).tape i
        exact congrFun (delTape_noop_write ((trieDelTM n f).initConfig x).tape (t : ℤ)) i

/-- The reader's final control state is exactly the verdict dictated by `f`. -/
theorem trieDelTM_final (n : ℕ) (f : Bits n → Bool) (x : Bits n) :
    ((trieDelTM n f).run (n + 1) ((trieDelTM n f).initConfig x)).state =
      (if f x then HaltOr.acc else HaltOr.rej) := by
  obtain ⟨hs, hh, htp⟩ := trieDelTM_run_aux n f x n le_rfl
  rw [delDetTM_run_succ_state, hs, htp, hh]
  show trieNext n f ((⟨n, _⟩ : Fin (n + 1)), trieW n x n)
    (((trieDelTM n f).initConfig x).tape (n : ℤ)) = _
  rw [trieNext_ge n f _ (trieW n x n) (((trieDelTM n f).initConfig x).tape (n : ℤ)), trieW_full]
  rfl

/-- **HEADLINE 53K — the per-length `DelDetTM` compiler is exactly correct.**
For every width `n` and every Boolean function `f : Bits n → Bool` the reader machine halts
within `n + 1` steps on every input and outputs exactly `f`. -/
theorem trieDelTM_decides (n : ℕ) (f : Bits n → Bool) (x : Bits n) :
    (trieDelTM n f).halted (n + 1) x = true ∧ (trieDelTM n f).accepts (n + 1) x = f x := by
  constructor
  · unfold DelDetTM.halted
    rw [trieDelTM_final]
    rcases Bool.eq_false_or_eq_true (f x) with hf | hf <;> rw [hf] <;> simp
  · unfold DelDetTM.accepts
    rw [trieDelTM_final]
    rcases Bool.eq_false_or_eq_true (f x) with hf | hf <;> rw [hf] <;> simp

/-- **HEADLINE 53L — `BoolCircuit n 1 → DelDetTM`, per length.** -/
theorem boolCircuit_to_delDetTM (n : ℕ) (C : BoolCircuit n 1) :
    ∃ (M : DelDetTM) (T : ℕ), ∀ x : Bits n,
      M.halted T x = true ∧ M.accepts T x = evalBool C x 0 :=
  ⟨trieDelTM n (fun x => evalBool C x 0), n + 1,
    fun x => trieDelTM_decides n (fun x => evalBool C x 0) x⟩

/-- **HEADLINE 53M — exact per-length equivalence `DelDetTM ↔ BoolCircuit`.**
At every fixed width `n` the delimited machines and the `Cslib` De Morgan circuits decide
*exactly* the same Boolean functions.  (This is an equivalence of expressive power at one
length; see the honesty note above for the per-length state-count cost of the `←` direction.) -/
theorem delDetTM_circuit_equivalence (n : ℕ) (g : Bits n → Bool) :
    (∃ (M : DelDetTM) (T : ℕ), ∀ x : Bits n, M.halted T x = true ∧ M.accepts T x = g x) ↔
      (∃ s : ℕ, ComputableInSize n s g) := by
  constructor
  · rintro ⟨M, T, hMT⟩
    refine ⟨delCircuitBudget (Fintype.card (HaltOr M.State)) T, ?_⟩
    obtain ⟨C, hC_size, hC_eval⟩ := delDetTM_computableInSize M n T
    refine ⟨C, hC_size, fun x => ?_⟩
    rw [hC_eval x]
    exact (hMT x).2
  · rintro ⟨_, _, _, _⟩
    exact ⟨trieDelTM n g, n + 1, fun x => trieDelTM_decides n g x⟩

/-- **Constant-width languages live in `InP_DelTM`.**  If the language family has one fixed
input width and does not vary with the index `ℓ`, the per-length reader is already a *single*
uniform delimited machine for the whole family. -/
theorem inP_DelTM_of_constant_width {w : ℕ} (f : Bits w → Bool) :
    InP_DelTM (fun _ => w) (fun _ => f) := by
  refine ⟨trieDelTM w f, w + 1, 0, fun ℓ x => ?_⟩
  have hclock : w + 1 ≤ (w + 1) * ℓ ^ 0 + (w + 1) := by
    rw [pow_zero]
    omega
  refine ⟨delDetTM_halted_mono _ hclock x (trieDelTM_decides w f x).1, ?_⟩
  rw [delDetTM_accepts_eq_of_halted _ hclock x (trieDelTM_decides w f x).1]
  exact (trieDelTM_decides w f x).2

/-! ### 6C. Unconditional strict resource-bounded diagonalization

**Scope statement (scientific honesty).**  The full strict deterministic time hierarchy
`InP_DelTM ⊊ InEXP_DelTM` requires a *verified universal `DelDetTM` simulator* — a single
delimited machine that decodes an arbitrary machine description from its tape and simulates it
with polynomial overhead.  That is a multi-thousand-line construction and is **not** carried out
here; `InP_DelTM ⊆ InEXP_DelTM` (`inP_DelTM_subset_inEXP_DelTM`) is proved, and the two
ingredients Shield 47 recorded as unavailable for `DetTM` — re-timing (`delDetTM_retiming`) and
closure under complement (`inP_DelTM_closed_under_complement`) — are now available.

What *is* proved unconditionally below is a strict separation at bounded resources: diagonalizing
over the **finite** type of machines presented on `Fin Q` work states with budgets `≤ Tmax`.  No
universal simulator is needed because the diagonalized class is finite at each input width. -/

instance : Fintype DelMove :=
  ⟨{DelMove.left, DelMove.stay, DelMove.right}, fun m => by cases m <;> decide⟩

/-- Finite data presenting a delimited machine on the work-state set `Fin Q`. -/
abbrev FinMachineData (Q : ℕ) : Type :=
  HaltOr (Fin Q) × (Fin Q → DelSym → HaltOr (Fin Q) × DelSym × DelMove)

/-- Every `FinMachineData` presents a genuine `DelDetTM` on `Q` work states. -/
def ofFinData (Q : ℕ) (data : FinMachineData Q) : DelDetTM where
  State := Fin Q
  decEqState := inferInstance
  fintypeState := inferInstance
  start := data.1
  delta := data.2

@[simp] theorem ofFinData_numStates (Q : ℕ) (data : FinMachineData Q) :
    (ofFinData Q data).numStates = Q := Fintype.card_fin Q

/-- A map out of a type strictly smaller than `2 ^ 2 ^ n` misses some Boolean function. -/
theorem exists_fn_not_in_range {n : ℕ} {ι : Type} [Fintype ι]
    (F : ι → (Bits n → Bool)) (h : Fintype.card ι < 2 ^ 2 ^ n) :
    ∃ f : Bits n → Bool, ∀ i : ι, F i ≠ f := by
  classical
  by_contra hcon
  have hsurj : Function.Surjective F := by
    intro f
    by_contra hf
    exact hcon ⟨f, fun i hi => hf ⟨i, hi⟩⟩
  have hcard := Fintype.card_le_of_surjective F hsurj
  have hb : Fintype.card (Bits n → Bool) = 2 ^ 2 ^ n := by simp
  omega

/-- `N < 2 ^ 2 ^ N` for every natural `N`. -/
theorem lt_two_pow_two_pow (N : ℕ) : N < 2 ^ 2 ^ N :=
  lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (le_of_lt Nat.lt_two_pow_self))

/-- **HEADLINE 53N — unconditional strict resource-bounded diagonalization for `DelDetTM`.**
For every work-state bound `Q` and every step-budget bound `Tmax` there is an input width `n`
and an explicit Boolean function `f : Bits n → Bool` such that

* **no** delimited machine presented on `Fin Q` work states decides `f` at any budget `≤ Tmax`,
* yet the explicit reader `trieDelTM n f` decides `f` and halts in exactly `n + 1` steps.

100% unconditional: no complexity hypothesis, and no axiom beyond `propext`,
`Classical.choice`, `Quot.sound`. -/
theorem delDetTM_strict_resource_hierarchy (Q Tmax : ℕ) :
    ∃ (n : ℕ) (f : Bits n → Bool),
      (∀ (data : FinMachineData Q) (T : ℕ), T ≤ Tmax →
        ∃ x : Bits n, (ofFinData Q data).accepts T x ≠ f x) ∧
      (∀ x : Bits n, (trieDelTM n f).halted (n + 1) x = true ∧
        (trieDelTM n f).accepts (n + 1) x = f x) := by
  classical
  refine ⟨Fintype.card (FinMachineData Q) * (Tmax + 1), ?_⟩
  set N : ℕ := Fintype.card (FinMachineData Q) * (Tmax + 1) with hN
  have hcard : Fintype.card (FinMachineData Q × Fin (Tmax + 1)) < 2 ^ 2 ^ N := by
    have h1 : Fintype.card (FinMachineData Q × Fin (Tmax + 1)) = N := by
      rw [hN, Fintype.card_prod, Fintype.card_fin]
    rw [h1]
    exact lt_two_pow_two_pow N
  obtain ⟨f, hf⟩ := exists_fn_not_in_range
    (fun p : FinMachineData Q × Fin (Tmax + 1) =>
      fun x : Bits N => (ofFinData Q p.1).accepts p.2.val x) hcard
  refine ⟨f, fun data T hT => ?_, fun x => trieDelTM_decides N f x⟩
  by_contra hcon
  have heq : (fun x : Bits N => (ofFinData Q data).accepts T x) = f := by
    funext x
    by_contra hx
    exact hcon ⟨x, hx⟩
  exact hf (data, ⟨T, by omega⟩) heq

/-- **The explicit diagonal witness beats every bounded presentation**, restated as a strict
inclusion of the *bounded* decision power into the full reader power at the witness width. -/
theorem delDetTM_bounded_power_proper (Q Tmax : ℕ) :
    ∃ (n : ℕ) (f : Bits n → Bool),
      (∃ (M : DelDetTM) (T : ℕ), ∀ x : Bits n,
        M.halted T x = true ∧ M.accepts T x = f x) ∧
      ¬ (∃ (data : FinMachineData Q) (T : ℕ), T ≤ Tmax ∧
        ∀ x : Bits n, (ofFinData Q data).accepts T x = f x) := by
  obtain ⟨n, f, hdiag, hread⟩ := delDetTM_strict_resource_hierarchy Q Tmax
  refine ⟨n, f, ⟨trieDelTM n f, n + 1, hread⟩, ?_⟩
  rintro ⟨data, T, hT, hall⟩
  obtain ⟨x, hx⟩ := hdiag data T hT
  exact hx (hall x)

/-! ## Section 7: Zero-Side-Hypothesis Karp–Lipton for the Delimited Model

**Scope statement (scientific honesty).**  `del_inP_subset_Ppoly` discharges, for the delimited
model, the circuit hypothesis that every Karp–Lipton chain needs on its `Π₂` verifier.  What is
proved below is therefore a **zero-side-hypothesis** collapse — the only hypotheses are
`3SAT ∈ P/poly` and a polynomial input-length bound; there is **no** `hCVP_compose`, no `hV_P`
and no auxiliary uniformity interface — delivering the sharp *witness-circuit* form of
Karp–Lipton:

> `L ℓ x = true  ↔  ∃ a small circuit W, ∀ y, V ℓ (x, y, W (x, y)) = true`.

Repackaging this into the bit-string shape `InSigma2_Circ` requires, in addition, Shield 47's
universal-circuit-evaluator plumbing (`universal_boolCircuit_eval_exists` composed with
`evalEncodedCircuit`), which Shield 47 already carries out for `InPi2_TM`; repackaging it into the
*uniform* `InSigma2_DelTM` requires a verified universal `DelDetTM`, which — as recorded in
Section 6C — is not constructed here. -/

/-! ### 7A. Re-derived circuit-composition helpers (Shield 38's copies are `private`) -/

/-- Local circuit-to-`Synthesis` composition lemma (re-derived: Shield 38's copy is `private`). -/
theorem syn_circuit_comp' {n p : ℕ} {s : Set (Bits n → Bool)}
    (g : Fin p → Bits n → Bool) (hg : ∀ i : Fin p, g i ∈ s) (C : BoolCircuit p 1) :
    Synthesis Boolean.interpretation s {fun x => evalBool C (fun i => g i x) 0} C.size := by
  have hprog : ∀ {sz : ℕ} (P : Program Boolean.signature p sz),
      Synthesis Boolean.interpretation s
        (Set.range fun w : Wire p sz => fun x => P.trace Boolean.interpretation (fun i => g i x) w) sz := by
    intro sz P
    induction P with
    | empty =>
      refine Synthesis.of_subset ?_
      rintro f ⟨w, rfl⟩
      cases w with
      | input i => exact hg i
      | gate u => exact Fin.elim0 u
    | @gate k P line ih =>
      let Sprev := Set.range fun w : Wire p k => fun x => P.trace Boolean.interpretation (fun i => g i x) w
      have hgate : Synthesis Boolean.interpretation (s ∪ Sprev)
          {fun x => Boolean.interpretation line.op
            (fun idx => P.trace Boolean.interpretation (fun i => g i x) (line.wires idx))} 1 :=
        Synthesis.gate line.op
          (fun idx x => P.trace Boolean.interpretation (fun i => g i x) (line.wires idx))
          (fun idx => Set.mem_union_right _ ⟨line.wires idx, rfl⟩)
      have hstep := ih.trans (hgate.union (Synthesis.of_subset Set.subset_union_right))
      refine hstep.mono Set.Subset.rfl ?_ (by omega)
      rintro f ⟨w, rfl⟩
      cases w with
      | input i =>
        right; refine ⟨Wire.input i, ?_⟩
        funext x; simp [Program.trace_input]
      | gate u =>
        cases u using Fin.lastCases with
        | last =>
          left
          show (fun x => (P.gate line).trace Boolean.interpretation (fun i => g i x) (Wire.gate (Fin.last k))) = _
          funext x; simp only [Program.trace, Wire.elim, Program.eval_gate_last, Line.eval]; rfl
        | cast u' =>
          right; refine ⟨Wire.gate u', ?_⟩
          funext x; simp [Program.trace, Program.eval_gate_castSucc]
  refine (hprog C.program).mono Set.Subset.rfl ?_ le_rfl
  rintro f rfl
  exact ⟨C.outputs 0, by funext x; rfl⟩

/-- Re-derived multi-output circuit composition into a single-output circuit:
composing `A : BoolCircuit n p` with `B : BoolCircuit p 1` costs `≤ A.size + B.size` gates. -/
theorem circuit_comp_exists' {n p : ℕ} (A : BoolCircuit n p) (B : BoolCircuit p 1) :
    ∃ C : BoolCircuit n 1,
      C.size ≤ A.size + B.size ∧
      ∀ x : Bits n, evalBool C x 0 = evalBool B (evalBool A x) 0 := by
  have hprog : ∀ {sz : ℕ} (P : Program Boolean.signature n sz),
      Synthesis Boolean.interpretation (inputs n)
        (Set.range fun w : Wire n sz => fun x => P.trace Boolean.interpretation x w) sz := by
    intro sz P
    induction P with
    | empty =>
      refine Synthesis.of_subset ?_
      rintro f ⟨w, rfl⟩
      cases w with
      | input i => exact ⟨i, rfl⟩
      | gate u => exact Fin.elim0 u
    | @gate k P line ih =>
      let Sprev := Set.range fun w : Wire n k => fun x => P.trace Boolean.interpretation x w
      have hgate : Synthesis Boolean.interpretation (inputs n ∪ Sprev)
          {fun x => Boolean.interpretation line.op
            (fun idx => P.trace Boolean.interpretation x (line.wires idx))} 1 :=
        Synthesis.gate line.op
          (fun idx x => P.trace Boolean.interpretation x (line.wires idx))
          (fun idx => Set.mem_union_right _ ⟨line.wires idx, rfl⟩)
      have hstep := ih.trans (hgate.union (Synthesis.of_subset Set.subset_union_right))
      refine hstep.mono Set.Subset.rfl ?_ (by omega)
      rintro f ⟨w, rfl⟩
      cases w with
      | input i =>
        right; refine ⟨Wire.input i, ?_⟩
        funext x; simp [Program.trace_input]
      | gate u =>
        cases u using Fin.lastCases with
        | last =>
          left
          show (fun x => (P.gate line).trace Boolean.interpretation x (Wire.gate (Fin.last k))) = _
          funext x; simp only [Program.trace, Wire.elim, Program.eval_gate_last, Line.eval]; rfl
        | cast u' =>
          right; refine ⟨Wire.gate u', ?_⟩
          funext x; simp [Program.trace, Program.eval_gate_castSucc]
  have hA := hprog A.program
  have hB := syn_circuit_comp'
    (s := inputs n ∪ Set.range fun w : Wire n A.size => fun x => A.program.trace Boolean.interpretation x w)
    (fun i x => evalBool A x i)
    (fun i => Set.mem_union_right _ ⟨A.outputs i, rfl⟩)
    B
  obtain ⟨C, hC_eval, hC_size⟩ := (hA.trans hB).exists_circuit
  exact ⟨C, hC_size, fun x => congrFun (hC_eval x) 0⟩

/-- Helper: build the polynomial-size prefix-SAT oracle circuits `O ℓ k hk` for ANY `Π₂^p_TM`
verifier `V` directly from a polynomial-size circuit family for literal `SAT3Lang`! -/
theorem del_prefix_sat_circuits_of_sat3_Ppoly {inBits : ℕ → ℕ}
    (hInPoly : PolyBounded inBits)
    (c₁ d₁ c₂ d₂ : ℕ)
    (V : ∀ ℓ, Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) → Bool)
    (hV_circ : HasPolySizeCircuits
      (fun ℓ => inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) V)
    (hSAT : HasPolySizeCircuits sat3EncBits SAT3Lang) :
    ∃ (cO dO : ℕ)
      (O : ∀ ℓ k, k ≤ c₂ * ℓ ^ d₂ + c₂ →
        BoolCircuit (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + k) 1),
      (∀ ℓ k (hk : k ≤ c₂ * ℓ ^ d₂ + c₂), (O ℓ k hk).size ≤ cO * ℓ ^ dO + cO) ∧
      (∀ ℓ k (hk : k ≤ c₂ * ℓ ^ d₂ + c₂)
        (xy : Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁)))
        (p : Bits k),
        evalBool (O ℓ k hk) (Fin.append xy p) 0 = true ↔
          ∃ z : Bits (c₂ * ℓ ^ d₂ + c₂),
            (∀ i : Fin k, z ⟨i.val, by omega⟩ = p i) ∧ V ℓ (Fin.append xy z) = true) := by
  obtain ⟨cS, dS, hS⟩ := hSAT
  obtain ⟨cV, dV, hV_circ⟩ := hV_circ
  let m₁ : ℕ → ℕ := fun ℓ => c₁ * ℓ ^ d₁ + c₁
  let m₂ : ℕ → ℕ := fun ℓ => c₂ * ℓ ^ d₂ + c₂
  let sV : ℕ → ℕ := fun ℓ => cV * ℓ ^ dV + cV
  let N : ℕ → ℕ := fun ℓ => inBits ℓ + m₁ ℓ + m₂ ℓ + 4 * sV ℓ + 1
  have hN_poly : PolyBounded N := by
    have hm1 : PolyBounded m₁ := ⟨c₁, d₁, fun _ => le_rfl⟩
    have hm2 : PolyBounded m₂ := ⟨c₂, d₂, fun _ => le_rfl⟩
    have hs : PolyBounded sV := ⟨cV, dV, fun _ => le_rfl⟩
    exact (((hInPoly.add hm1).add hm2).add ((PolyBounded.const 4).mul hs)).add (PolyBounded.const 1)
  obtain ⟨cO, dO, hO_poly⟩ := (hN_poly.comp_poly cS dS).add (PolyBounded.const 2)
  have hO_ex : ∀ ℓ k (hk : k ≤ m₂ ℓ),
      ∃ O : BoolCircuit (inBits ℓ + m₁ ℓ + k) 1,
        O.size ≤ cO * ℓ ^ dO + cO ∧
        ∀ (xy : Bits (inBits ℓ + m₁ ℓ)) (p : Bits k),
          evalBool O (Fin.append xy p) 0 = true ↔
            ∃ z : Bits (m₂ ℓ), (∀ i : Fin k, z ⟨i.val, by omega⟩ = p i) ∧ V ℓ (Fin.append xy z) = true := by
    intro ℓ k hk
    obtain ⟨C, hC_size, hC_eval⟩ := hV_circ ℓ
    -- Re-index `C : BoolCircuit (inBits ℓ + m₁ ℓ + m₂ ℓ) 1` as `C' : BoolCircuit ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k)) 1` in `≤ C.size` gates!
    have hC'_syn : Synthesis Boolean.interpretation (inputs ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k)))
        {fun u => evalBool C (fun i => u ⟨i.val, by have hi := i.isLt; dsimp only at hi; dsimp only [m₁, m₂] at hk ⊢; omega⟩) 0} C.size :=
      syn_circuit_comp' (s := inputs ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k)))
        (fun i u => u ⟨i.val, by have hi := i.isLt; dsimp only at hi; dsimp only [m₁, m₂] at hk ⊢; omega⟩)
        (fun i => ⟨⟨i.val, by have hi := i.isLt; dsimp only at hi; dsimp only [m₁, m₂] at hk ⊢; omega⟩, rfl⟩) C
    obtain ⟨C', hC'_ev, hC'_size_le⟩ := hC'_syn.exists_circuit
    have hC'_eval : ∀ u : Bits ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k)),
        evalBool C' u 0 = V ℓ (fun i => u ⟨i.val, by have hi := i.isLt; dsimp only [m₁, m₂] at hk ⊢; omega⟩) := fun u => by
      have h0 : evalBool C' u 0 = evalBool C (fun i => u ⟨i.val, by have hi := i.isLt; dsimp only at hi; dsimp only [m₁, m₂] at hk ⊢; omega⟩) 0 :=
        congrFun (hC'_ev u) 0
      rw [h0, hC_eval]
    have hV_le : (inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k) + C'.size ≤ N ℓ + 1 := by
      dsimp only [N, sV]; omega
    have hC_le : 3 * C'.size + 1 + (inBits ℓ + m₁ ℓ + k) ≤ N ℓ := by
      dsimp only [N, sV]; omega
    obtain ⟨R, hR_size, hR_eval⟩ := encodeCNF3_tseitinCircuitClamp_circuit C' hV_le hC_le
    obtain ⟨S, hS_size, hS_eval⟩ := hS (N ℓ)
    obtain ⟨O, hO_size, hO_eval⟩ := circuit_comp_exists' R S
    refine ⟨O, ?_, fun xy p => ?_⟩
    · have h1 := hO_poly ℓ; dsimp only at h1; omega
    · rw [hO_eval (Fin.append xy p), hS_eval (evalBool R (Fin.append xy p)),
        hR_eval (Fin.append xy p), sat3Lang_encodeCNF3_tseitinCircuitClamp_iff C' (Fin.append xy p) hV_le hC_le]
      constructor
      · rintro ⟨tail, htail⟩
        rw [hC'_eval] at htail
        let z : Bits (m₂ ℓ) := fun i =>
          if hi : i.val < k then p ⟨i.val, hi⟩ else tail ⟨i.val - k, by omega⟩
        refine ⟨z, fun i => by simp [z, i.isLt], ?_⟩
        have heq_in : (fun i : Fin (inBits ℓ + m₁ ℓ + m₂ ℓ) =>
            Fin.append (Fin.append xy p) tail ⟨i.val, by omega⟩) = Fin.append xy z := by
          funext i
          refine Fin.addCases (motive := fun i => Fin.append (Fin.append xy p) tail ⟨i.val, by omega⟩ = Fin.append xy z i)
            (fun a => by
              have h1 : (⟨(Fin.castAdd (m₂ ℓ) a).val, by omega⟩ :
                  Fin ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k))) =
                  Fin.castAdd (m₂ ℓ - k) (Fin.castAdd k a) := rfl
              rw [h1, Fin.append_left, Fin.append_left, Fin.append_left])
            (fun b => by
              rw [Fin.append_right]
              by_cases hb : b.val < k
              · have h1 : (⟨(Fin.natAdd (inBits ℓ + m₁ ℓ) b).val, by omega⟩ :
                    Fin ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k))) =
                    Fin.castAdd (m₂ ℓ - k) (Fin.natAdd (inBits ℓ + m₁ ℓ) ⟨b.val, hb⟩) := rfl
                rw [h1, Fin.append_left, Fin.append_right]
                simp [z, hb]
              · have h1 : (⟨(Fin.natAdd (inBits ℓ + m₁ ℓ) b).val, by omega⟩ :
                    Fin ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k))) =
                    Fin.natAdd (inBits ℓ + m₁ ℓ + k) ⟨b.val - k, by omega⟩ :=
                  Fin.ext (by simp only [Fin.val_natAdd]; omega)
                rw [h1, Fin.append_right]
                simp [z, hb]) i
        rwa [heq_in] at htail
      · rintro ⟨z, hz_pre, hz_ok⟩
        let tail : Bits (m₂ ℓ - k) := fun i => z ⟨k + i.val, by omega⟩
        refine ⟨tail, ?_⟩
        rw [hC'_eval]
        have heq_in : (fun i : Fin (inBits ℓ + m₁ ℓ + m₂ ℓ) =>
            Fin.append (Fin.append xy p) tail ⟨i.val, by omega⟩) = Fin.append xy z := by
          funext i
          refine Fin.addCases (motive := fun i => Fin.append (Fin.append xy p) tail ⟨i.val, by omega⟩ = Fin.append xy z i)
            (fun a => by
              have h1 : (⟨(Fin.castAdd (m₂ ℓ) a).val, by omega⟩ :
                  Fin ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k))) =
                  Fin.castAdd (m₂ ℓ - k) (Fin.castAdd k a) := rfl
              rw [h1, Fin.append_left, Fin.append_left, Fin.append_left])
            (fun b => by
              rw [Fin.append_right]
              by_cases hb : b.val < k
              · have h1 : (⟨(Fin.natAdd (inBits ℓ + m₁ ℓ) b).val, by omega⟩ :
                    Fin ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k))) =
                    Fin.castAdd (m₂ ℓ - k) (Fin.natAdd (inBits ℓ + m₁ ℓ) ⟨b.val, hb⟩) := rfl
                rw [h1, Fin.append_left, Fin.append_right]
                exact (hz_pre ⟨b.val, hb⟩).symm
              · have h1 : (⟨(Fin.natAdd (inBits ℓ + m₁ ℓ) b).val, by omega⟩ :
                    Fin ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k))) =
                    Fin.natAdd (inBits ℓ + m₁ ℓ + k) ⟨b.val - k, by omega⟩ :=
                  Fin.ext (by simp only [Fin.val_natAdd]; omega)
                rw [h1, Fin.append_right]
                dsimp only [tail]; congr 1; apply Fin.ext; dsimp only; omega) i
        rwa [heq_in]
  exact ⟨cO, dO, fun ℓ k hk => (hO_ex ℓ k hk).choose,
    fun ℓ k hk => (hO_ex ℓ k hk).choose_spec.1,
    fun ℓ k hk => (hO_ex ℓ k hk).choose_spec.2⟩

/-! ### 7B. The collapse -/

/-- **HEADLINE 53W — 100% zero-side-hypothesis Karp–Lipton collapse for the delimited model.**
If literal `3SAT` has polynomial-size `Cslib` De Morgan circuits, then EVERY language in the
uniform delimited class `InPi2_DelTM` (with polynomially bounded input length) collapses to the
explicit `Σ₂` *witness-circuit* form: on every input there is a polynomial-size circuit `W`
producing, from `(x, y)`, a witness `z` that satisfies the verifier for every `y`.

The `Π₂` verifier's circuit hypothesis is discharged **automatically** by
`del_inP_subset_Ppoly`; in particular there is no `hCVP_compose` and no `hV_P`.  This is exactly
the statement Shield 47 could not reach for `DetTM` without an auxiliary interface. -/
theorem karp_lipton_zero_hyp_Pi2_DelTM_witness_collapse {inBits : ℕ → ℕ}
    {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (hInPoly : PolyBounded inBits)
    (hSAT : HasPolySizeCircuits sat3EncBits SAT3Lang)
    (hPi2 : InPi2_DelTM inBits L) :
    ∃ (c₁ d₁ c₂ d₂ cO dO : ℕ)
      (V : ∀ ℓ, Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) → Bool),
      HasPolySizeCircuits (fun ℓ => inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) V ∧
      ∀ ℓ (x : Bits (inBits ℓ)),
        L ℓ x = true ↔
          ∃ W : BoolCircuit (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁)) (c₂ * ℓ ^ d₂ + c₂),
            W.size ≤ (c₂ * ℓ ^ d₂ + c₂) * ((cO * ℓ ^ dO + cO) + 1) ∧
            ∀ y : Bits (c₁ * ℓ ^ d₁ + c₁),
              V ℓ (Fin.append (Fin.append x y) (evalBool W (Fin.append x y))) = true := by
  obtain ⟨c₁, d₁, c₂, d₂, V, hV_P, hL_pi2⟩ := hPi2
  have hV_circ := del_inP_subset_Ppoly hV_P
  obtain ⟨cO, dO, O, hO_size, hO_sound⟩ :=
    del_prefix_sat_circuits_of_sat3_Ppoly hInPoly c₁ d₁ c₂ d₂ V hV_circ hSAT
  refine ⟨c₁, d₁, c₂, d₂, cO, dO, V, hV_circ, fun ℓ x => ?_⟩
  rw [hL_pi2 ℓ x]
  exact karp_lipton_witness_circuit_collapse (V ℓ) (fun k hk => O ℓ k hk)
    (fun k hk => hO_size ℓ k hk) (fun k hk xy p => hO_sound ℓ k hk xy p) x

/-- **HEADLINE 53X — the collapse, applied to literal `3SAT ∈ P/poly` alone.**  Re-statement of
`karp_lipton_zero_hyp_Pi2_DelTM_witness_collapse` as a class-level implication. -/
theorem karp_lipton_zero_hyp_DelTM (hSAT : HasPolySizeCircuits sat3EncBits SAT3Lang) :
    ∀ (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool),
      PolyBounded inBits → InPi2_DelTM inBits L →
      ∃ (c₁ d₁ c₂ d₂ cO dO : ℕ)
        (V : ∀ ℓ, Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) → Bool),
        HasPolySizeCircuits (fun ℓ => inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) V ∧
        ∀ ℓ (x : Bits (inBits ℓ)),
          L ℓ x = true ↔
            ∃ W : BoolCircuit (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁)) (c₂ * ℓ ^ d₂ + c₂),
              W.size ≤ (c₂ * ℓ ^ d₂ + c₂) * ((cO * ℓ ^ dO + cO) + 1) ∧
              ∀ y : Bits (c₁ * ℓ ^ d₁ + c₁),
                V ℓ (Fin.append (Fin.append x y) (evalBool W (Fin.append x y))) = true :=
  fun _ _ hInPoly hPi2 => karp_lipton_zero_hyp_Pi2_DelTM_witness_collapse hInPoly hSAT hPi2


/-! ## Section 8: Part B — `NC⁰` Range Avoidance ↔ Goldreich PRG / Demi-Bits Barrier -/

/-! ### 8A. Local generators, range avoidance and the distinguishing attack -/

/-- `G` is `NC⁰_d`: every one of the `m` output bits depends on at most `d` of the `n` seed
bits, i.e. it is determined by the restriction of the seed to a set of size `≤ d`. -/
def IsLocal (d : ℕ) {n m : ℕ} (G : Bits n → Bits m) : Prop :=
  ∀ j : Fin m, ∃ S : Finset (Fin n), S.card ≤ d ∧
    ∀ x y : Bits n, (∀ i ∈ S, x i = y i) → G x j = G y j

/-- The exact range-membership test of a generator: `true` on strings the generator can output. -/
def inRangePred {n m : ℕ} (G : Bits n → Bits m) : Bits m → Bool :=
  fun y => decide (∃ s : Bits n, G s = y)

/-- Number of seeds on which a test accepts the generator's output. -/
def prgAcceptCount {n m : ℕ} (D : Bits m → Bool) (G : Bits n → Bits m) : ℕ :=
  (Finset.univ.filter fun s : Bits n => D (G s) = true).card

/-- Number of uniform strings on which a test accepts. -/
def unifAcceptCount {m : ℕ} (D : Bits m → Bool) : ℕ :=
  (Finset.univ.filter fun y : Bits m => D y = true).card

theorem card_bits (k : ℕ) : Fintype.card (Bits k) = 2 ^ k := by simp

/-- The range test accepts on **every** seed: one-sided perfect completeness. -/
theorem prgAcceptCount_inRange {n m : ℕ} (G : Bits n → Bits m) :
    prgAcceptCount (inRangePred G) G = 2 ^ n := by
  unfold prgAcceptCount
  have hall : ∀ s ∈ (Finset.univ : Finset (Bits n)), inRangePred G (G s) = true :=
    fun s _ => decide_eq_true ⟨s, rfl⟩
  rw [Finset.filter_true_of_mem hall, Finset.card_univ, card_bits]

/-- The range test accepts at most `2 ^ n` of the `2 ^ m` uniform strings. -/
theorem unifAcceptCount_inRange_le {n m : ℕ} (G : Bits n → Bits m) :
    unifAcceptCount (inRangePred G) ≤ 2 ^ n := by
  classical
  unfold unifAcceptCount
  have hsub : (Finset.univ.filter fun y : Bits m => inRangePred G y = true)
      ⊆ Finset.image G Finset.univ := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨s, hs⟩ := of_decide_eq_true hy.2
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩
  calc (Finset.univ.filter fun y : Bits m => inRangePred G y = true).card
      ≤ (Finset.image G Finset.univ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Bits n)).card := Finset.card_image_le
    _ = 2 ^ n := by rw [Finset.card_univ, card_bits]

/-- **HEADLINE 53O — the range-membership test distinguishes EVERY stretching generator with
advantage `≥ 1 − 2 ^ −(m − n)`.**
Written with denominators cleared: perfect completeness `prgAcceptCount = 2 ^ n`, and
`2 ^ n * unifAcceptCount + 2 ^ n * (2 ^ m − 2 ^ n) ≤ 2 ^ m * prgAcceptCount`, which after dividing
by `2 ^ n * 2 ^ m` is exactly
`prgRate − unifRate ≥ 1 − 2 ^ n / 2 ^ m = 1 − 2 ^ −(m − n)`. -/
theorem inRange_distinguishes {n m : ℕ} (hnm : n ≤ m) (G : Bits n → Bits m) :
    prgAcceptCount (inRangePred G) G = 2 ^ n ∧
      2 ^ n * unifAcceptCount (inRangePred G) + 2 ^ n * (2 ^ m - 2 ^ n)
        ≤ 2 ^ m * prgAcceptCount (inRangePred G) G := by
  refine ⟨prgAcceptCount_inRange G, ?_⟩
  have h1 := unifAcceptCount_inRange_le G
  have hp : (2 : ℕ) ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hnm
  rw [prgAcceptCount_inRange G]
  calc 2 ^ n * unifAcceptCount (inRangePred G) + 2 ^ n * (2 ^ m - 2 ^ n)
      ≤ 2 ^ n * 2 ^ n + 2 ^ n * (2 ^ m - 2 ^ n) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _
    _ = 2 ^ n * (2 ^ n + (2 ^ m - 2 ^ n)) := by ring
    _ ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ m * 2 ^ n := Nat.mul_comm _ _

/-- A stretching generator always has an explicit avoided point, and the range test finds it. -/
theorem exists_avoid_point {n m : ℕ} (hnm : n < m) (G : Bits n → Bits m) :
    ∃ y : Bits m, inRangePred G y = false ∧ ∀ s : Bits n, G s ≠ y := by
  classical
  have hex : ∃ y : Bits m, inRangePred G y = false := by
    by_contra hcon
    have hall : ∀ y : Bits m, inRangePred G y = true := by
      intro y
      rcases Bool.eq_false_or_eq_true (inRangePred G y) with h | h
      · exact h
      · exact absurd ⟨y, h⟩ hcon
    have h1 : unifAcceptCount (inRangePred G) = 2 ^ m := by
      unfold unifAcceptCount
      have hall' : ∀ y ∈ (Finset.univ : Finset (Bits m)), inRangePred G y = true :=
        fun y _ => hall y
      rw [Finset.filter_true_of_mem hall', Finset.card_univ, card_bits]
    have h2 := unifAcceptCount_inRange_le G
    rw [h1] at h2
    exact absurd h2 (Nat.not_le.mpr (Nat.pow_lt_pow_right (by norm_num) hnm))
  obtain ⟨y, hy⟩ := hex
  refine ⟨y, hy, fun s hs => ?_⟩
  rw [show inRangePred G y = true from decide_eq_true ⟨s, hs⟩] at hy
  exact Bool.noConfusion hy

/-- **HEADLINE 53P — an efficient solver for *generic* `NC⁰_d` Range Avoidance breaks EVERY
`NC⁰_d` pseudorandom generator of the same stretch.**
From a size-`s` circuit family deciding range membership for every `NC⁰_d` generator
`G : Bits n → Bits m` one gets, for every such `G`, a single size-`s` circuit achieving
distinguishing advantage `≥ 1 − 2 ^ −(m − n)` against `G`. -/
theorem nc0_avoid_breaks_every_prg {d n m s : ℕ} (hnm : n ≤ m)
    (hsolve : ∀ G : Bits n → Bits m, IsLocal d G → ComputableInSize m s (inRangePred G)) :
    ∀ G : Bits n → Bits m, IsLocal d G →
      ∃ C : BoolCircuit m 1, C.size ≤ s ∧
        (∀ y : Bits m, evalBool C y 0 = inRangePred G y) ∧
        prgAcceptCount (fun y => evalBool C y 0) G = 2 ^ n ∧
        2 ^ n * unifAcceptCount (fun y => evalBool C y 0) + 2 ^ n * (2 ^ m - 2 ^ n)
          ≤ 2 ^ m * prgAcceptCount (fun y => evalBool C y 0) G := by
  intro G hG
  obtain ⟨C, hC_size, hC_eval⟩ := hsolve G hG
  have hfun : (fun y : Bits m => evalBool C y 0) = inRangePred G := funext hC_eval
  refine ⟨C, hC_size, hC_eval, ?_, ?_⟩
  · rw [hfun]
    exact prgAcceptCount_inRange G
  · rw [hfun]
    exact (inRange_distinguishes hnm G).2

/-- **HEADLINE 53Q — the demi-bits barrier.**  If `G` withstands every size-`s` circuit at
advantage `1 − 2 ^ −(m − n)`, then its range-membership test — i.e. `Range Avoidance` for `G` —
is NOT computable by size-`s` circuits.  Contrapositive of `inRange_distinguishes`; applies in
particular to every `NC⁰_d` Goldreich generator and to `P-521`-anchored generators. -/
theorem demi_bit_barrier {n m s : ℕ} (hnm : n ≤ m) (G : Bits n → Bits m)
    (hsecure : ∀ C : BoolCircuit m 1, C.size ≤ s →
      ¬ (2 ^ n * unifAcceptCount (fun y => evalBool C y 0) + 2 ^ n * (2 ^ m - 2 ^ n)
          ≤ 2 ^ m * prgAcceptCount (fun y => evalBool C y 0) G)) :
    ¬ ComputableInSize m s (inRangePred G) := by
  rintro ⟨C, hC_size, hC_eval⟩
  refine hsecure C hC_size ?_
  have hfun : (fun y : Bits m => evalBool C y 0) = inRangePred G := funext hC_eval
  rw [hfun]
  exact (inRange_distinguishes hnm G).2

/-- **HEADLINE 53R — the literal `NIST P-521` stretch instance.**  At stretch `m − n = 521` the
advantage of the attack is `≥ 1 − 2 ^ −521`. -/
theorem p521_stretch_avoid_barrier {d n s : ℕ}
    (hsolve : ∀ G : Bits n → Bits (n + 521), IsLocal d G →
      ComputableInSize (n + 521) s (inRangePred G)) :
    ∀ G : Bits n → Bits (n + 521), IsLocal d G →
      ∃ C : BoolCircuit (n + 521) 1, C.size ≤ s ∧
        prgAcceptCount (fun y => evalBool C y 0) G = 2 ^ n ∧
        2 ^ n * unifAcceptCount (fun y => evalBool C y 0)
            + 2 ^ n * (2 ^ (n + 521) - 2 ^ n)
          ≤ 2 ^ (n + 521) * prgAcceptCount (fun y => evalBool C y 0) G := by
  intro G hG
  obtain ⟨C, hC_size, _, h1, h2⟩ :=
    nc0_avoid_breaks_every_prg (d := d) (s := s) (by omega) hsolve G hG
  exact ⟨C, hC_size, h1, h2⟩

/-! ### 8B. White-box formula `AVOID` — the formalizable (counting) half of Seam 18C -/

/-- **HEADLINE 53S — the white-box evaluator hole.**  An evaluator `E w x` carrying an `s`-bit
common parameter `w` realizes at most `2 ^ s` truth tables, so whenever `s < 2 ^ ℓ` there is an
explicit `ℓ`-bit function outside its range. -/
theorem whitebox_evaluator_hole (sbits ℓ : ℕ) (E : Bits sbits → Bits ℓ → Bool)
    (hs : sbits < 2 ^ ℓ) : ∃ f : Bits ℓ → Bool, ∀ w : Bits sbits, E w ≠ f := by
  refine exists_fn_not_in_range E ?_
  rw [card_bits]
  exact Nat.pow_lt_pow_right (by norm_num) hs

/-- De Morgan formulas over `ℓ` variables: literals at the leaves, `∧`/`∨` at internal nodes. -/
inductive DMFormula (ℓ : ℕ) where
  | lit (i : Fin ℓ) (b : Bool) : DMFormula ℓ
  | and (a b : DMFormula ℓ) : DMFormula ℓ
  | or (a b : DMFormula ℓ) : DMFormula ℓ

/-- Value of a De Morgan formula. -/
def DMFormula.eval {ℓ : ℕ} : DMFormula ℓ → Bits ℓ → Bool
  | .lit i b, x => (x i == b)
  | .and a b, x => a.eval x && b.eval x
  | .or a b, x => a.eval x || b.eval x

/-- Leaf count (formula size) of a De Morgan formula. -/
def DMFormula.leaves {ℓ : ℕ} : DMFormula ℓ → ℕ
  | .lit _ _ => 1
  | .and a b => a.leaves + b.leaves
  | .or a b => a.leaves + b.leaves

/-- Variables occurring in a De Morgan formula. -/
def DMFormula.vars {ℓ : ℕ} : DMFormula ℓ → Finset (Fin ℓ)
  | .lit i _ => {i}
  | .and a b => a.vars ∪ b.vars
  | .or a b => a.vars ∪ b.vars

theorem DMFormula.card_vars_le_leaves {ℓ : ℕ} (F : DMFormula ℓ) : F.vars.card ≤ F.leaves := by
  induction F with
  | lit i b =>
      show ({i} : Finset (Fin ℓ)).card ≤ 1
      rw [Finset.card_singleton]
  | and a b iha ihb =>
      show (a.vars ∪ b.vars).card ≤ a.leaves + b.leaves
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add iha ihb)
  | or a b iha ihb =>
      show (a.vars ∪ b.vars).card ≤ a.leaves + b.leaves
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add iha ihb)

theorem DMFormula.eval_congr {ℓ : ℕ} (x y : Bits ℓ) :
    ∀ F : DMFormula ℓ, (∀ i ∈ F.vars, x i = y i) → F.eval x = F.eval y := by
  intro F
  induction F with
  | lit i b =>
      intro h
      show (x i == b) = (y i == b)
      rw [h i (Finset.mem_singleton_self i)]
  | and a b iha ihb =>
      intro h
      show (a.eval x && b.eval x) = (a.eval y && b.eval y)
      rw [iha (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihb (fun i hi => h i (Finset.mem_union_right _ hi))]
  | or a b iha ihb =>
      intro h
      show (a.eval x || b.eval x) = (a.eval y || b.eval y)
      rw [iha (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihb (fun i hi => h i (Finset.mem_union_right _ hi))]

/-- The explicit hard point: the `AND` of all `ℓ` variables. -/
def andAllFn (ℓ : ℕ) : Bits ℓ → Bool := fun x => decide (∀ i : Fin ℓ, x i = true)

/-- Every De Morgan formula computing `andAllFn` mentions every one of the `ℓ` variables. -/
theorem andAll_vars_univ {ℓ : ℕ} (F : DMFormula ℓ) (h : ∀ x, F.eval x = andAllFn ℓ x) :
    F.vars = Finset.univ := by
  classical
  refine Finset.eq_univ_of_forall fun i => ?_
  by_contra hi
  let y : Bits ℓ := fun k => decide (k ≠ i)
  have hyk : ∀ k, y k = decide (k ≠ i) := fun _ => rfl
  have hagree : ∀ k ∈ F.vars, (fun _ : Fin ℓ => true) k = y k := by
    intro k hk
    have hki : k ≠ i := fun hEq => hi (hEq ▸ hk)
    rw [hyk k]
    exact (decide_eq_true hki).symm
  have h1 := DMFormula.eval_congr (fun _ => true) y F hagree
  rw [h (fun _ : Fin ℓ => true), h y] at h1
  have ha : andAllFn ℓ (fun _ => true) = true := decide_eq_true (fun _ => rfl)
  have hb : andAllFn ℓ y = false := by
    refine decide_eq_false ?_
    intro hall
    have hi' := hall i
    rw [hyk i] at hi'
    exact absurd (of_decide_eq_true hi') (fun hne => hne rfl)
  rw [ha, hb] at h1
  exact Bool.noConfusion h1

/-- **HEADLINE 53T — explicit white-box formula hole.**  Every De Morgan formula computing the
`AND` of `ℓ` variables has at least `ℓ` leaves. -/
theorem whitebox_formula_explicit_hole {ℓ : ℕ} (F : DMFormula ℓ)
    (h : ∀ x, F.eval x = andAllFn ℓ x) : ℓ ≤ F.leaves := by
  have h1 := F.card_vars_le_leaves
  rw [andAll_vars_univ F h, Finset.card_univ, Fintype.card_fin] at h1
  exact h1

/-- The leaf-count hole read as `Range Avoidance`: the truth-table map on De Morgan formulas of
at most `p < ℓ` leaves misses the explicit point `andAllFn ℓ`. -/
theorem whitebox_formula_avoid_point {ℓ p : ℕ} (hp : p < ℓ) :
    ∀ F : DMFormula ℓ, F.leaves ≤ p → (fun x => F.eval x) ≠ andAllFn ℓ := by
  intro F hF hEq
  have h := whitebox_formula_explicit_hole F (congrFun hEq)
  omega

/-! ### 8C. The `P-521` `Avoid` bridge -/

/-- **HEADLINE 53U — Shield 34's `#SAT`-`Avoid` reduction now also excludes the *uniform*
delimited class.**  A single polynomial-size circuit reduction from the `#SAT`-`Avoid` hard
family to a `NIST P-521` target family `T` yields both `T ∉ P/poly` and `T ∉ InP_DelTM`; the
second conjunct is new and uses `del_inP_subset_Ppoly`. -/
theorem p521_avoid_delTM_bridge (A : SatCountAlgo) (inBits : ℕ → ℕ)
    (T : ∀ ℓ : ℕ, Bits (inBits ℓ) → Bool)
    (hRed : PolyReducesToTargetFamily inBits T (explicitHardFamily A)) :
    ¬ ComplexityBridge.HasPolySizeCircuits inBits T ∧ ¬ InP_DelTM inBits T := by
  have h := p521_target_not_Ppoly_of_explicitHardFamily_reduction A inBits T hRed
  exact ⟨h, fun hP => h (del_inP_subset_Ppoly hP)⟩

/-- **HEADLINE 53V — white-box formula `AVOID` wired into the `P-521` `Avoid` framework.** -/
theorem p521_avoid_formula_bridge (A : SatCountAlgo) (inBits : ℕ → ℕ)
    (T : ∀ ℓ : ℕ, Bits (inBits ℓ) → Bool)
    (hRed : PolyReducesToTargetFamily inBits T (explicitHardFamily A)) {ℓ p : ℕ} (hp : p < ℓ) :
    (¬ ComplexityBridge.HasPolySizeCircuits inBits T ∧ ¬ InP_DelTM inBits T) ∧
      (∀ F : DMFormula ℓ, F.leaves ≤ p → (fun x => F.eval x) ≠ andAllFn ℓ) :=
  ⟨p521_avoid_delTM_bridge A inBits T hRed, whitebox_formula_avoid_point hp⟩

/-! ## Section 9: Literal `NIST P-521` in the Delimited Uniform Classes

The padded `P-521` verifier has the **constant** input width `1043 + (521 * 1 + 521) = 2085` and
does not depend on the family index `ℓ`, so `inP_DelTM_of_constant_width` places it in
`InP_DelTM` with no further work: the per-length reader of Section 6B is already a *single*
uniform delimited machine for the whole family.  The number-theoretic content (exact witness
uniqueness for the `P-521` `ECDLP` bit) is Shield 31/38's, re-used verbatim; only the
`InP_DelTM` step is new. -/

/-- The delimited `P-521` verifier: evaluate Shield 31's concrete `(1043 + 521)`-bit circuit on
the first `1043 + 521` bits, and force the `521` padding bits to be `false` — which preserves
exact witness uniqueness. -/
def p521DelPadVerify (V : BoolCircuit (1043 + 521) 1)
    (x : Bits (1043 + (521 * 1 + 521))) : Bool :=
  evalBool V (fun i : Fin (1043 + 521) => x ⟨i.val, by omega⟩) 0 &&
    decide (∀ i : Fin 521, x ⟨1043 + 521 + i.val, by omega⟩ = false)

/-- Exact behaviour of the padded delimited verifier on an appended input/witness pair. -/
theorem p521DelPadVerify_append (V : BoolCircuit (1043 + 521) 1)
    (qBits : Bits 1043) (wPad : Bits (521 * 1 + 521)) :
    p521DelPadVerify V (Fin.append qBits wPad) = true ↔
      evalBool V (Fin.append qBits (fun i : Fin 521 => wPad ⟨i.val, by omega⟩)) 0 = true ∧
      ∀ i : Fin 521, wPad ⟨521 + i.val, by omega⟩ = false := by
  unfold p521DelPadVerify
  have hfeed_eq : (fun i : Fin (1043 + 521) =>
      Fin.append qBits wPad ⟨i.val, by omega⟩) =
      Fin.append qBits (fun i : Fin 521 => wPad ⟨i.val, by omega⟩) := by
    funext i
    refine Fin.addCases
      (motive := fun i => Fin.append qBits wPad ⟨i.val, by omega⟩ = _)
      (fun a => by
        have h1 : (⟨(Fin.castAdd 521 a).val, by omega⟩ : Fin (1043 + (521 * 1 + 521))) =
            Fin.castAdd (521 * 1 + 521) a := rfl
        rw [h1, Fin.append_left, Fin.append_left])
      (fun b => by
        have h1 : (⟨(Fin.natAdd 1043 b).val, by omega⟩ : Fin (1043 + (521 * 1 + 521))) =
            Fin.natAdd 1043 ⟨b.val, by omega⟩ := rfl
        rw [h1, Fin.append_right, Fin.append_right]) i
  have hpad_eq : ∀ i : Fin 521,
      Fin.append qBits wPad ⟨1043 + 521 + i.val, by omega⟩ =
        wPad ⟨521 + i.val, by omega⟩ := fun i => by
    have h1 : (⟨1043 + 521 + i.val, by omega⟩ : Fin (1043 + (521 * 1 + 521))) =
        Fin.natAdd 1043 ⟨521 + i.val, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    rw [h1, Fin.append_right]
  rw [hfeed_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hpad_eq]

/-- **HEADLINE 53Y — literal `NIST P-521` unconditionally lies in the uniform delimited classes
`InUP_DelTM ∩ InCoUP_DelTM ∩ InNP_DelTM`.** -/
theorem p521_total_ecdlpBit_in_UP_inter_coUP_DelTM (j : Fin 521) :
    InUP_DelTM (fun _ => 1043) (p521TotalECDLPBitLang j) ∧
    InCoUP_DelTM (fun _ => 1043) (p521TotalECDLPBitLang j) ∧
    InNP_DelTM (fun _ => 1043) (p521TotalECDLPBitLang j) := by
  classical
  obtain ⟨V_YES, _, hVY_iff⟩ := p521_concrete_UP_verifier_circuit j
  obtain ⟨V_NO, _, hVN_iff⟩ := p521_concrete_coUP_verifier_circuit j
  have hMY := p521DelPadVerify_append V_YES
  have hMN := p521DelPadVerify_append V_NO
  have hUP : InUP_DelTM (fun _ => 1043) (p521TotalECDLPBitLang j) := by
    refine ⟨521, 0, fun _ x => p521DelPadVerify V_YES x, ?_, ?_, ?_⟩
    · exact inP_DelTM_of_constant_width (w := 1043 + (521 * 1 + 521))
        (p521DelPadVerify V_YES)
    · intro ℓ qBits
      have huniq := (p521_ecdlp_unique_up_coup_tfnp qBits j).1
      unfold p521TotalECDLPBitLang
      simp only [decide_eq_true_eq]
      constructor
      · intro hT
        obtain ⟨w₀, hw₀, _⟩ := (huniq.1 hT).1
        let wPad : Bits (521 * ℓ ^ 0 + 521) := fun i =>
          if h : i.val < 521 then w₀ ⟨i.val, h⟩ else false
        refine ⟨wPad, (hMY qBits wPad).mpr ⟨?_, fun i => by simp [wPad]⟩⟩
        have hpre : (fun i : Fin 521 => wPad ⟨i.val, by omega⟩) = w₀ := by
          funext i; simp [wPad, i.isLt]
        rw [hpre]; exact (hVY_iff qBits w₀).mpr hw₀
      · rintro ⟨wPad, hwPad⟩
        obtain ⟨hV, _⟩ := (hMY qBits wPad).mp hwPad
        have hY := (hVY_iff qBits _).mp hV
        by_contra hF
        exact (huniq.2.1 hF).1 _ hY
    · intro ℓ qBits w₁ w₂ hw₁ hw₂
      obtain ⟨hV₁, hpad₁⟩ := (hMY qBits w₁).mp hw₁
      obtain ⟨hV₂, hpad₂⟩ := (hMY qBits w₂).mp hw₂
      have hY₁ := (hVY_iff qBits _).mp hV₁
      have hY₂ := (hVY_iff qBits _).mp hV₂
      have huniq := (p521_ecdlp_unique_up_coup_tfnp qBits j).1
      have hT : p521TotalECDLPBitProp qBits j := by
        by_contra hF; exact (huniq.2.1 hF).1 _ hY₁
      obtain ⟨w₀, _, hwu⟩ := (huniq.1 hT).1
      have hpre_eq : (fun i : Fin 521 => w₁ ⟨i.val, by omega⟩) =
          (fun i : Fin 521 => w₂ ⟨i.val, by omega⟩) :=
        (hwu _ hY₁).trans (hwu _ hY₂).symm
      funext i
      have hi_lt : i.val < 521 * 1 + 521 := by simpa using i.isLt
      by_cases hi : i.val < 521
      · exact congrFun hpre_eq ⟨i.val, hi⟩
      · have h1 := hpad₁ ⟨i.val - 521, by omega⟩
        have h2 := hpad₂ ⟨i.val - 521, by omega⟩
        dsimp only at h1 h2
        have hidx : (⟨521 + (i.val - 521), by omega⟩ : Fin (521 * 1 + 521)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at h1 h2
        exact h1.trans h2.symm
  have hCoUP : InCoUP_DelTM (fun _ => 1043) (p521TotalECDLPBitLang j) := by
    unfold InCoUP_DelTM
    refine ⟨521, 0, fun _ x => p521DelPadVerify V_NO x, ?_, ?_, ?_⟩
    · exact inP_DelTM_of_constant_width (w := 1043 + (521 * 1 + 521))
        (p521DelPadVerify V_NO)
    · intro ℓ qBits
      have huniq := (p521_ecdlp_unique_up_coup_tfnp qBits j).1
      unfold p521TotalECDLPBitLang
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · intro hF
        obtain ⟨w₀, hw₀, _⟩ := (huniq.2.1 hF).2
        let wPad : Bits (521 * ℓ ^ 0 + 521) := fun i =>
          if h : i.val < 521 then w₀ ⟨i.val, h⟩ else false
        refine ⟨wPad, (hMN qBits wPad).mpr ⟨?_, fun i => by simp [wPad]⟩⟩
        have hpre : (fun i : Fin 521 => wPad ⟨i.val, by omega⟩) = w₀ := by
          funext i; simp [wPad, i.isLt]
        rw [hpre]; exact (hVN_iff qBits w₀).mpr hw₀
      · rintro ⟨wPad, hwPad⟩
        obtain ⟨hV, _⟩ := (hMN qBits wPad).mp hwPad
        have hN := (hVN_iff qBits _).mp hV
        intro hT
        exact (huniq.1 hT).2 _ hN
    · intro ℓ qBits w₁ w₂ hw₁ hw₂
      obtain ⟨hV₁, hpad₁⟩ := (hMN qBits w₁).mp hw₁
      obtain ⟨hV₂, hpad₂⟩ := (hMN qBits w₂).mp hw₂
      have hN₁ := (hVN_iff qBits _).mp hV₁
      have hN₂ := (hVN_iff qBits _).mp hV₂
      have huniq := (p521_ecdlp_unique_up_coup_tfnp qBits j).1
      have hF : ¬ p521TotalECDLPBitProp qBits j := fun hT => (huniq.1 hT).2 _ hN₁
      obtain ⟨w₀, _, hwu⟩ := (huniq.2.1 hF).2
      have hpre_eq : (fun i : Fin 521 => w₁ ⟨i.val, by omega⟩) =
          (fun i : Fin 521 => w₂ ⟨i.val, by omega⟩) :=
        (hwu _ hN₁).trans (hwu _ hN₂).symm
      funext i
      have hi_lt : i.val < 521 * 1 + 521 := by simpa using i.isLt
      by_cases hi : i.val < 521
      · exact congrFun hpre_eq ⟨i.val, hi⟩
      · have h1 := hpad₁ ⟨i.val - 521, by omega⟩
        have h2 := hpad₂ ⟨i.val - 521, by omega⟩
        dsimp only at h1 h2
        have hidx : (⟨521 + (i.val - 521), by omega⟩ : Fin (521 * 1 + 521)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at h1 h2
        exact h1.trans h2.symm
  exact ⟨hUP, hCoUP, inUP_DelTM_subset_inNP_DelTM hUP⟩

/-! ## Section 10: Master Shield 53 Suite Bundle -/

/-- Unified `Prop` bundle for **Shield 53** (Delimited single-tape `DelDetTM` with an explicit
blank delimiter and absorbing verdict states; monotone halting and re-timing; the formal
delimiter separation against Shield 47's marker-free `DetTM`; the exact `DelDetTM → Cslib
BoolCircuit` tableau and `InP_DelTM ⊆ P/poly`; closure of `InP_DelTM` under complement; the
per-length `BoolCircuit → DelDetTM` compiler and the per-length model equivalence; unconditional
strict resource-bounded diagonalization; the zero-side-hypothesis Karp–Lipton witness-circuit
collapse for `InPi2_DelTM`; the `NC⁰` Range-Avoidance ↔ Goldreich-PRG / demi-bits barrier with
advantage `1 − 2 ^ −(m − n)`; the white-box evaluator and De Morgan formula holes; the Shield 34
`#SAT`-`Avoid` bridge extended to `InP_DelTM`; and literal `NIST P-521` in
`InUP_DelTM ∩ InCoUP_DelTM ∩ InNP_DelTM`). -/
def P521Shield53Suite : Prop :=
  -- A1. Monotone halting and stable answers (Shield 47's obstruction (ii) removed).
  (∀ (M : DelDetTM) (T T' n : ℕ) (x : Bits n), T ≤ T' → M.halted T x = true →
    M.halted T' x = true ∧ M.accepts T' x = M.accepts T x) ∧
  -- A2. The blank-seeking machine reads the input length exactly.
  (∀ (T n : ℕ) (x : Bits n), blankSeekDelTM.accepts T x = decide (n < T)) ∧
  -- A3. The formal delimiter separation against Shield 47's `DetTM`.
  (∀ T : ℕ, 0 < T →
    blankSeekDelTM.accepts T (allFalse 0) ≠ blankSeekDelTM.accepts T (allFalse T) ∧
    (∀ (M : DetTM) (n₁ n₂ : ℕ), M.decides T (allFalse n₁) = M.decides T (allFalse n₂))) ∧
  -- A4. The exact `DelDetTM → Cslib BoolCircuit` tableau.
  (∀ (M : DelDetTM) (n T : ℕ),
    ComputableInSize n (delCircuitBudget (Fintype.card (HaltOr M.State)) T)
      (fun x => M.accepts T x)) ∧
  -- A5. `InP_DelTM ⊆ P/poly`, unconditionally.
  (∀ (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool),
    InP_DelTM inBits L → ComplexityBridge.HasPolySizeCircuits inBits L) ∧
  -- A6. `InP_DelTM ⊆ InEXP_DelTM`, and both are closed under complement.
  (∀ (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool),
    (InP_DelTM inBits L → InEXP_DelTM inBits L) ∧
    (InP_DelTM inBits L → InP_DelTM inBits (fun ℓ x => !(L ℓ x))) ∧
    (InEXP_DelTM inBits L → InEXP_DelTM inBits (fun ℓ x => !(L ℓ x)))) ∧
  -- A7. The per-length `BoolCircuit → DelDetTM` compiler and the model equivalence.
  (∀ (n : ℕ) (g : Bits n → Bool),
    (∃ (M : DelDetTM) (T : ℕ), ∀ x : Bits n, M.halted T x = true ∧ M.accepts T x = g x) ↔
      (∃ s : ℕ, ComputableInSize n s g)) ∧
  -- A8. Unconditional strict resource-bounded diagonalization.
  (∀ Q Tmax : ℕ, ∃ (n : ℕ) (f : Bits n → Bool),
    (∃ (M : DelDetTM) (T : ℕ), ∀ x : Bits n, M.halted T x = true ∧ M.accepts T x = f x) ∧
    ¬ (∃ (data : FinMachineData Q) (T : ℕ), T ≤ Tmax ∧
      ∀ x : Bits n, (ofFinData Q data).accepts T x = f x)) ∧
  -- A9. Zero-side-hypothesis Karp–Lipton witness-circuit collapse for `InPi2_DelTM`.
  (HasPolySizeCircuits sat3EncBits SAT3Lang →
    ∀ (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool),
      PolyBounded inBits → InPi2_DelTM inBits L →
      ∃ (c₁ d₁ c₂ d₂ cO dO : ℕ)
        (V : ∀ ℓ, Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) → Bool),
        HasPolySizeCircuits (fun ℓ => inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) V ∧
        ∀ ℓ (x : Bits (inBits ℓ)),
          L ℓ x = true ↔
            ∃ W : BoolCircuit (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁)) (c₂ * ℓ ^ d₂ + c₂),
              W.size ≤ (c₂ * ℓ ^ d₂ + c₂) * ((cO * ℓ ^ dO + cO) + 1) ∧
              ∀ y : Bits (c₁ * ℓ ^ d₁ + c₁),
                V ℓ (Fin.append (Fin.append x y) (evalBool W (Fin.append x y))) = true) ∧
  -- A10. Literal `NIST P-521` in the delimited uniform classes.
  (∀ j : Fin 521,
    InUP_DelTM (fun _ => 1043) (p521TotalECDLPBitLang j) ∧
    InCoUP_DelTM (fun _ => 1043) (p521TotalECDLPBitLang j) ∧
    InNP_DelTM (fun _ => 1043) (p521TotalECDLPBitLang j)) ∧
  -- B1. The `NC⁰` Range-Avoidance ↔ PRG / demi-bits barrier.
  (∀ (n m : ℕ), n ≤ m → ∀ G : Bits n → Bits m,
    prgAcceptCount (inRangePred G) G = 2 ^ n ∧
    2 ^ n * unifAcceptCount (inRangePred G) + 2 ^ n * (2 ^ m - 2 ^ n)
      ≤ 2 ^ m * prgAcceptCount (inRangePred G) G) ∧
  (∀ (d n m s : ℕ), n ≤ m →
    (∀ G : Bits n → Bits m, IsLocal d G → ComputableInSize m s (inRangePred G)) →
    ∀ G : Bits n → Bits m, IsLocal d G →
      ∃ C : BoolCircuit m 1, C.size ≤ s ∧
        (∀ y : Bits m, evalBool C y 0 = inRangePred G y) ∧
        prgAcceptCount (fun y => evalBool C y 0) G = 2 ^ n ∧
        2 ^ n * unifAcceptCount (fun y => evalBool C y 0) + 2 ^ n * (2 ^ m - 2 ^ n)
          ≤ 2 ^ m * prgAcceptCount (fun y => evalBool C y 0) G) ∧
  -- B2. Every stretching generator has an explicit avoided point.
  (∀ (n m : ℕ), n < m → ∀ G : Bits n → Bits m,
    ∃ y : Bits m, inRangePred G y = false ∧ ∀ s : Bits n, G s ≠ y) ∧
  -- B3. The white-box evaluator hole and the explicit De Morgan formula hole.
  (∀ (sbits ℓ : ℕ) (E : Bits sbits → Bits ℓ → Bool), sbits < 2 ^ ℓ →
    ∃ f : Bits ℓ → Bool, ∀ w : Bits sbits, E w ≠ f) ∧
  (∀ (ℓ : ℕ) (F : DMFormula ℓ), (∀ x, F.eval x = andAllFn ℓ x) → ℓ ≤ F.leaves) ∧
  -- B4. Shield 34's `#SAT`-`Avoid` bridge, extended to the uniform delimited class.
  (∀ (A : SatCountAlgo) (inBits : ℕ → ℕ) (T : ∀ ℓ : ℕ, Bits (inBits ℓ) → Bool),
    PolyReducesToTargetFamily inBits T (explicitHardFamily A) →
    ¬ ComplexityBridge.HasPolySizeCircuits inBits T ∧ ¬ InP_DelTM inBits T)

/-- **Shield 53 master theorem.**  Every component of `P521Shield53Suite` holds, with
0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms — strictly within
`[propext, Classical.choice, Quot.sound]`. -/
theorem p521_shield53_suite : P521Shield53Suite := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun M T T' n x hTT' h =>
      ⟨delDetTM_halted_mono M hTT' x h, delDetTM_accepts_eq_of_halted M hTT' x h⟩
  · exact fun T n x => blankSeekDelTM_accepts T x
  · exact fun T hT => delimiter_separation T hT
  · exact fun M n T => delDetTM_computableInSize M n T
  · exact fun _ _ hP => del_inP_subset_Ppoly hP
  · exact fun _ _ => ⟨inP_DelTM_subset_inEXP_DelTM, inP_DelTM_closed_under_complement,
      inEXP_DelTM_closed_under_complement⟩
  · exact fun n g => delDetTM_circuit_equivalence n g
  · exact fun Q Tmax => delDetTM_bounded_power_proper Q Tmax
  · exact fun hSAT => karp_lipton_zero_hyp_DelTM hSAT
  · exact fun j => p521_total_ecdlpBit_in_UP_inter_coUP_DelTM j
  · exact fun n m hnm G => inRange_distinguishes hnm G
  · exact fun d n m s hnm hsolve G hG =>
      nc0_avoid_breaks_every_prg (d := d) (s := s) hnm hsolve G hG
  · exact fun n m hnm G => exists_avoid_point hnm G
  · exact fun sbits ℓ E hs => whitebox_evaluator_hole sbits ℓ E hs
  · exact fun ℓ F h => whitebox_formula_explicit_hole F h
  · exact fun A inBits T hRed => p521_avoid_delTM_bridge A inBits T hRed

end RhoFloor.P521DelimitedDetTMAndNC0AvoidBarrier
