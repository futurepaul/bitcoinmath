module

public import RhoFloor.P521CookLevinAndUniformUP

/-!
# Shield 47 — Zero-Side-Hypothesis Textbook Karp–Lipton, Universal `DetTM` Simulation, Concrete `DetTM` Exponential Time, & Unconditional Fixed-Polynomial `Cslib` Circuit Lower Bounds

This 0-`sorry`, 0-`admit`, 0-`native_decide`, zero-custom-axiom Lean 4 module (all theorems
strictly within `[propext, Classical.choice, Quot.sound]`) builds a compositional single-tape
deterministic-Turing-machine compiler, a universal `DetTM` simulator, and unconditional
circuit-size lower bounds, directly on concrete single-tape `DetTM`s and `Cslib` De Morgan
`BoolCircuit`s:

1. **Section 1 — Compositional Single-Tape `DetTM` Compiler (`SubTM`, `TestTM`, Multi-Track Register-RAM):**
   * Formalizes composable single-tape `DetTM` subroutines (`SubTM`, `TestTM`, `seq`, `ite`,
     `whileLoop`) and compiles `K`-register + unbounded Boolean-RAM + lossless positive-input
     programs directly to concrete single-tape `DetTM`s (`tape : ℤ → Bool`).
2. **Section 2 — Explicit Polynomial-Time Single-Tape `DetTM` Universal `BoolCircuit` Evaluator (`evalCircuitDetTM`) & Universal `DetTM` Simulator:**
   * Constructs a single fixed finite-state `DetTM` `evalCircuitDetTM` evaluating any encoded
     `Cslib` `BoolCircuit` (`encodeBoolCircuit` / `evalEncodedCircuit` from Shield 35) in explicit
     polynomial steps, together with composable `SubTM` circuit-evaluation and `DetTM`-simulation
     blocks (`simFixedDetTMTestTM`, `simDecodedDetTMTestTM`).
3. **Section 3 — Zero-Side-Hypothesis Universal `DetTM` Simulation, Stable Polynomial Time, Textbook Karp–Lipton, & `NIST P-521`:**
   * `universal_detTM_simulation`: the single fixed `TestTM` `simDecodedDetTMTestTM` simulates
     EVERY concrete `DetTM` from its canonically table-encoded transition function, with no side
     hypotheses beyond register-initialization and track-disjointness bookkeeping.
   * `InPhalt_TM` (stable "answer correctly at every budget beyond the clock" polynomial time),
     `inPhalt_TM_subset_inP_TM`, and `cvpTotalLang_in_Phalt_TM`.
   * `karp_lipton_zero_hyp_Pi2_TM_subset_Sigma2_Circ`: the textbook Karp–Lipton collapse on
     literal `3SAT` with **zero** auxiliary hypotheses — `3SAT ∈ P/poly` implies every
     polynomially-length-bounded `InPi2_TM` language lies in `InSigma2_Circ`.
   * **Honest scope statement.** The collapse lands in the *non-uniform* second level
     `InSigma2_Circ`, not in the uniform `InSigma2_TM`. Shield 38's uniform collapse
     `karp_lipton_SAT3_Ppoly_Pi2_TM_to_Sigma2_TM` still carries the hypothesis `hCVP_compose`
     (re-exported here as `karp_lipton_uniform_Pi2_TM_to_Sigma2_TM_of_composable`), and that
     hypothesis is **not** discharged in this file. The obstruction is structural, not a proof
     gap: `DetTM.initConfig` writes the input with no end-of-input marker, `InP_TM` supplies the
     machine with no representation of `ℓ`, and `inBits` is constrained only by
     `PolyBounded inBits` and is therefore in general not computable — so no `DetTM` can locate
     the boundary between the input block, the guessed-circuit block and the `y`-block.
   * `p521_nist_total_ecdlpBit_in_UP_inter_coUP_TM`: literal `NIST P-521`
     (`p521TotalECDLPBitLang j`, input length exactly `1043` bits) unconditionally lies in the
     concrete `DetTM` classes `InUP_TM`, `InCoUP_TM` and `InNP_TM`.
4. **Section 4 — Concrete `DetTM` Exponential Time & Unconditional Fixed-Polynomial `Cslib` Circuit Lower Bounds:**
   * `InEXP_TM` on concrete `DetTM`s, with `inPhalt_TM_subset_inEXP_TM` (`P_TM ⊆ EXP_TM`).
   * `not_inP_TM_of_no_poly_size`: uniform lower-bound transfer through `P_TM ⊆ P/poly`.
   * `exists_lang_not_hasSizeLe_poly`: for EVERY exponent `k : ℕ` an explicit language family with
     NO `Cslib` De Morgan `BoolCircuit` family of size `ℓ ^ k + k`, unconditionally, via the
     Shannon counting bound `shannon_boolCircuit_lower_bound`; instantiated at `k = 10, 100, 521`.
   * **Honest scope statement.** Two things the section headline deliberately does **not** claim.
     (i) *Strictness* `InP_TM ⊊ InEXP_TM` is not proved: only the containment is. Separating the
     two would require a diagonal language inside `InEXP_TM`, and `DetTM.decides T` reads the
     state at the *exact* step `T` and is not monotone in `T`, so the usual re-timing argument is
     unavailable here (this is exactly why the stable classes `InPhalt_TM` / `InEXP_TM` are used).
     (ii) Kannan's *definability* half is not proved: the fixed-polynomial lower bound above is
     the **counting half only**, and no membership of the hard family in
     `InSigma2_TM ∩ InPi2_TM` is claimed. Nothing in this file bears on `P` vs `NP`.
5. **Section 5 — Master Shield 47 Suite (`P521Shield47Suite`, `p521_shield47_suite`).**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 522

namespace RhoFloor.P521ZeroHypKarpLiptonAndTMHierarchy

open scoped BigOperators
open Cslib.Circuits
open Cslib.Circuits.Boolean
open RhoFloor.CircuitDefs
open RhoFloor.ComplexityBridge
open RhoFloor.RangeAvoidance
open RhoFloor.P521ConcretePvsNPBridge
open RhoFloor.P521NonNaturalWilliamsAvoidBridge
open RhoFloor.P521UniformTMPvsNPBridge
open RhoFloor.P521CookLevinAndUniformUP
open RhoFloor.SubexpCountingBridge

/-! ## Section 1: Compositional Single-Tape `DetTM` Compiler (`SubTM` & Register-RAM) -/

private theorem detTM_run_add' (M : DetTM) (t₁ t₂ : ℕ) (cfg : TMConfig M) :
    M.run (t₁ + t₂) cfg = M.run t₂ (M.run t₁ cfg) := by
  induction t₂ with
  | zero => rfl
  | succ t₂ ih => rw [← Nat.add_assoc, DetTM.run, DetTM.run, ih]

private theorem detTM_step_eq (M : DetTM) (q : Fin M.numStates) (h : ℤ) (tp : ℤ → Bool) :
    M.run 1 { state := q, head := h, tape := tp } =
      { state := (M.delta q (tp h)).1,
        head := h + (M.delta q (tp h)).2.2,
        tape := fun i => if i = h then (M.delta q (tp h)).2.1 else tp i } :=
  rfl

private theorem tm_tr_eq {Q : ℕ} {q₁ q₂ : Fin Q} {b₁ b₂ : Bool} {m₁ m₂ : Int}
    (hq : q₁ = q₂) (hb : b₁ = b₂) (hm : m₁ = m₂) :
    (q₁, b₁, m₁) = (q₂, b₂, m₂) := by
  subst hq; subst hb; subst hm; rfl

private theorem tm_cfg_eq {M : DetTM} {q₁ q₂ : Fin M.numStates} {h₁ h₂ : ℤ} {t₁ t₂ : ℤ → Bool}
    (hq : q₁ = q₂) (hh : h₁ = h₂) (ht : t₁ = t₂) :
    ({ state := q₁, head := h₁, tape := t₁ } : TMConfig M) =
      { state := q₂, head := h₂, tape := t₂ } := by
  subst hq; subst hh; subst ht; rfl

private theorem tape_noop_write (tp : ℤ → Bool) (h : ℤ) :
    (fun i : ℤ => if i = h then tp h else tp i) = tp := by
  funext i; by_cases hi : i = h <;> simp [hi]

/-- Single-tape `DetTM` subroutine with `numStates` internal control states `0 .. numStates - 1`
and one distinguished exit port `Fin.last numStates : Fin (numStates + 1)`. -/
structure SubTM where
  numStates : ℕ
  delta : Fin numStates → Bool → Fin (numStates + 1) × Bool × Int
  move_bound : ∀ q b, -1 ≤ (delta q b).2.2 ∧ (delta q b).2.2 ≤ 1

/-- Single-tape `DetTM` branching test with `numStates > 0` internal states `0 .. numStates - 1`
and two exit ports: `numStates` (`true` exit) and `numStates + 1` (`false` exit). -/
structure TestTM where
  numStates : ℕ
  hStates : 0 < numStates
  delta : Fin numStates → Bool → Fin (numStates + 2) × Bool × Int
  move_bound : ∀ q b, -1 ≤ (delta q b).2.2 ∧ (delta q b).2.2 ≤ 1

/-- Exit port index of `TestTM` for Boolean outcome `res`. -/
def TestTM.exitFin (T : TestTM) (res : Bool) : Fin (T.numStates + 2) :=
  if res then ⟨T.numStates, by omega⟩ else ⟨T.numStates + 1, by omega⟩

/-- Universal-embedding execution predicate for `SubTM`. -/
def SubTM.RunsIn (S : SubTM) (t : ℕ) (h₀ : ℤ) (tp₀ : ℤ → Bool) (h₁ : ℤ) (tp₁ : ℤ → Bool) : Prop :=
  ∀ (M : DetTM) (emb : Fin (S.numStates + 1) → Fin M.numStates),
    (∀ (q : Fin S.numStates) (b : Bool),
      M.delta (emb ⟨q.val, by omega⟩) b = (emb (S.delta q b).1, (S.delta q b).2.1, (S.delta q b).2.2)) →
    M.run t { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := h₀, tape := tp₀ } =
      { state := emb (Fin.last S.numStates), head := h₁, tape := tp₁ }

/-- Bounded-time execution predicate for `SubTM` (`∃ t ≤ B, S.RunsIn t ...`). -/
def SubTM.RunsWithin (S : SubTM) (B : ℕ) (h₀ : ℤ) (tp₀ : ℤ → Bool) (h₁ : ℤ) (tp₁ : ℤ → Bool) : Prop :=
  ∃ t ≤ B, S.RunsIn t h₀ tp₀ h₁ tp₁

/-- Universal-embedding execution predicate for `TestTM` with Boolean branch outcome `res`. -/
def TestTM.RunsIn (T : TestTM) (t : ℕ) (h₀ : ℤ) (tp₀ : ℤ → Bool)
    (res : Bool) (h₁ : ℤ) (tp₁ : ℤ → Bool) : Prop :=
  ∀ (M : DetTM) (emb : Fin (T.numStates + 2) → Fin M.numStates),
    (∀ (q : Fin T.numStates) (b : Bool),
      M.delta (emb ⟨q.val, by omega⟩) b = (emb (T.delta q b).1, (T.delta q b).2.1, (T.delta q b).2.2)) →
    M.run t { state := emb ⟨0, by omega⟩, head := h₀, tape := tp₀ } =
      { state := emb (T.exitFin res), head := h₁, tape := tp₁ }

/-- Bounded-time execution predicate for `TestTM`. -/
def TestTM.RunsWithin (T : TestTM) (B : ℕ) (h₀ : ℤ) (tp₀ : ℤ → Bool)
    (res : Bool) (h₁ : ℤ) (tp₁ : ℤ → Bool) : Prop :=
  ∃ t ≤ B, T.RunsIn t h₀ tp₀ res h₁ tp₁

theorem SubTM.RunsWithin.mono {S : SubTM} {B₁ B₂ : ℕ} {h₀ h₁ : ℤ} {tp₀ tp₁ : ℤ → Bool}
    (h : S.RunsWithin B₁ h₀ tp₀ h₁ tp₁) (hle : B₁ ≤ B₂) :
    S.RunsWithin B₂ h₀ tp₀ h₁ tp₁ := by
  obtain ⟨t, ht, hr⟩ := h
  exact ⟨t, le_trans ht hle, hr⟩

theorem TestTM.RunsWithin.mono {T : TestTM} {B₁ B₂ : ℕ} {h₀ h₁ : ℤ} {tp₀ tp₁ : ℤ → Bool} {res : Bool}
    (h : T.RunsWithin B₁ h₀ tp₀ res h₁ tp₁) (hle : B₁ ≤ B₂) :
    T.RunsWithin B₂ h₀ tp₀ res h₁ tp₁ := by
  obtain ⟨t, ht, hr⟩ := h
  exact ⟨t, le_trans ht hle, hr⟩

/-- Zero-state no-op `SubTM`. -/
def SubTM.skip : SubTM where
  numStates := 0
  delta := fun q _ => Fin.elim0 q
  move_bound := fun q _ => Fin.elim0 q

theorem SubTM.skip_runsIn (h : ℤ) (tp : ℤ → Bool) :
    SubTM.skip.RunsIn 0 h tp h tp := fun _ _ _ => rfl

theorem SubTM.skip_runsWithin (h : ℤ) (tp : ℤ → Bool) :
    SubTM.skip.RunsWithin 0 h tp h tp := ⟨0, le_rfl, SubTM.skip_runsIn h tp⟩

/-! ### Pure `ℕ → ℕ` State-Remapping Helpers (Zero Dependent `dite` Motives) -/

def notMap (nT u : ℕ) : ℕ :=
  if u < nT then u else if u = nT then nT + 1 else nT

theorem notMap_lt (nT u : ℕ) (_ : u < nT + 2) : notMap nT u < nT + 2 := by
  unfold notMap; split_ifs <;> omega

def iteMapT (nT nSt nSf u : ℕ) : ℕ :=
  if u < nT then u
  else if u = nT then (if 0 < nSt then nT else nT + nSt + nSf)
  else nT + nSt

theorem iteMapT_lt (nT nSt nSf u : ℕ) (_ : u < nT + 2) :
    iteMapT nT nSt nSf u < nT + nSt + nSf + 1 := by
  unfold iteMapT; split_ifs <;> omega

def iteMapSt (nT nSt nSf u : ℕ) : ℕ :=
  if u < nSt then nT + u else nT + nSt + nSf

theorem iteMapSt_lt (nT nSt nSf u : ℕ) (_ : u < nSt + 1) :
    iteMapSt nT nSt nSf u < nT + nSt + nSf + 1 := by
  unfold iteMapSt; split_ifs <;> omega

def iteMapSf (nT nSt nSf u : ℕ) : ℕ :=
  if u < nSf then nT + nSt + u else nT + nSt + nSf

theorem iteMapSf_lt (nT nSt nSf u : ℕ) (_ : u < nSf + 1) :
    iteMapSf nT nSt nSf u < nT + nSt + nSf + 1 := by
  unfold iteMapSf; split_ifs <;> omega

def whileMapT (nT nB u : ℕ) : ℕ :=
  if u < nT then u
  else if u = nT then (if 0 < nB then nT else 0)
  else nT + nB

theorem whileMapT_lt (nT nB u : ℕ) (_ : u < nT + 2) :
    whileMapT nT nB u < nT + nB + 1 := by
  unfold whileMapT; split_ifs <;> omega

def whileMapB (nT nB u : ℕ) : ℕ :=
  if u < nB then nT + u else 0

theorem whileMapB_lt (nT nB u : ℕ) (_ : u < nB + 1) :
    whileMapB nT nB u < nT + nB + 1 := by
  unfold whileMapB; split_ifs <;> omega

/-- Sequential composition `S₁.seq S₂` of two `SubTM`s. -/
def SubTM.seq (S₁ S₂ : SubTM) : SubTM where
  numStates := S₁.numStates + S₂.numStates
  delta := fun q b =>
    if h : q.val < S₁.numStates then
      let tr := S₁.delta ⟨q.val, h⟩ b
      (⟨tr.1.val, by have := tr.1.isLt; omega⟩, tr.2.1, tr.2.2)
    else
      let tr := S₂.delta ⟨q.val - S₁.numStates, by omega⟩ b
      (⟨S₁.numStates + tr.1.val, by have := tr.1.isLt; omega⟩, tr.2.1, tr.2.2)
  move_bound := fun q b => by
    by_cases h : q.val < S₁.numStates
    · simp only [h, ↓reduceDIte]; exact S₁.move_bound ⟨q.val, h⟩ b
    · simp only [h, ↓reduceDIte]; exact S₂.move_bound ⟨q.val - S₁.numStates, by omega⟩ b

@[simp] theorem SubTM.seq_numStates (S₁ S₂ : SubTM) :
    (S₁.seq S₂).numStates = S₁.numStates + S₂.numStates := rfl

theorem SubTM.seq_runsIn {S₁ S₂ : SubTM} {t₁ t₂ : ℕ} {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (hr₁ : S₁.RunsIn t₁ h₀ tp₀ h₁ tp₁) (hr₂ : S₂.RunsIn t₂ h₁ tp₁ h₂ tp₂) :
    (S₁.seq S₂).RunsIn (t₁ + t₂) h₀ tp₀ h₂ tp₂ := by
  intro M emb hemb
  let emb₁ : Fin (S₁.numStates + 1) → Fin M.numStates :=
    fun i => emb ⟨i.val, by have := i.isLt; dsimp only [SubTM.seq]; omega⟩
  let emb₂ : Fin (S₂.numStates + 1) → Fin M.numStates :=
    fun j => emb ⟨S₁.numStates + j.val, by have := j.isLt; dsimp only [SubTM.seq]; omega⟩
  have h1 := hr₁ M emb₁ fun q b => by
    have hq : q.val < S₁.numStates := q.isLt
    have he := hemb ⟨q.val, by dsimp only [SubTM.seq]; omega⟩ b
    rw [show emb₁ ⟨q.val, by omega⟩ = emb ⟨q.val, by dsimp only [SubTM.seq]; omega⟩ from rfl, he]
    dsimp only [SubTM.seq]
    simp only [hq, ↓reduceDIte]
    exact tm_tr_eq rfl rfl rfl
  have h2 := hr₂ M emb₂ fun q b => by
    have hnot : ¬ (S₁.numStates + q.val < S₁.numStates) := by omega
    have he := hemb ⟨S₁.numStates + q.val, by have := q.isLt; dsimp only [SubTM.seq]; omega⟩ b
    rw [show emb₂ ⟨q.val, by omega⟩ = emb ⟨S₁.numStates + q.val, by have := q.isLt; dsimp only [SubTM.seq]; omega⟩ from rfl, he]
    dsimp only [SubTM.seq]
    simp only [hnot, ↓reduceDIte]
    have hq_eq : (⟨S₁.numStates + q.val - S₁.numStates, by omega⟩ : Fin S₂.numStates) = q :=
      Fin.ext (by dsimp only; omega)
    refine tm_tr_eq (congrArg emb (Fin.ext ?_)) ?_ ?_
    · change S₁.numStates + (S₂.delta _ b).1.val = S₁.numStates + (S₂.delta q b).1.val
      rw [hq_eq]
    · rw [hq_eq]
    · rw [hq_eq]
  rw [detTM_run_add']
  have hstart : emb ⟨0, Nat.zero_lt_succ _⟩ = emb₁ ⟨0, Nat.zero_lt_succ _⟩ := rfl
  have hmid : emb₁ (Fin.last S₁.numStates) = emb₂ ⟨0, Nat.zero_lt_succ _⟩ :=
    congrArg emb (Fin.ext (by simp))
  have hend : emb₂ (Fin.last S₂.numStates) = emb (Fin.last (S₁.seq S₂).numStates) :=
    congrArg emb (Fin.ext (by simp))
  rw [hstart, h1, hmid, h2, hend]

theorem SubTM.seq_runsWithin {S₁ S₂ : SubTM} {B₁ B₂ : ℕ} {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (hr₁ : S₁.RunsWithin B₁ h₀ tp₀ h₁ tp₁) (hr₂ : S₂.RunsWithin B₂ h₁ tp₁ h₂ tp₂) :
    (S₁.seq S₂).RunsWithin (B₁ + B₂) h₀ tp₀ h₂ tp₂ := by
  obtain ⟨t₁, ht₁, h₁⟩ := hr₁
  obtain ⟨t₂, ht₂, h₂⟩ := hr₂
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, SubTM.seq_runsIn h₁ h₂⟩

/-- Sequential pre-composition `S.seqTest T : TestTM` running `S` then `T`. -/
def SubTM.seqTest (S : SubTM) (T : TestTM) : TestTM where
  numStates := S.numStates + T.numStates
  hStates := by have := T.hStates; omega
  delta := fun q b =>
    if h : q.val < S.numStates then
      let tr := S.delta ⟨q.val, h⟩ b
      (⟨tr.1.val, by have := tr.1.isLt; have := T.hStates; omega⟩, tr.2.1, tr.2.2)
    else
      let tr := T.delta ⟨q.val - S.numStates, by omega⟩ b
      (⟨S.numStates + tr.1.val, by have := tr.1.isLt; omega⟩, tr.2.1, tr.2.2)
  move_bound := fun q b => by
    by_cases h : q.val < S.numStates
    · simp only [h, ↓reduceDIte]; exact S.move_bound ⟨q.val, h⟩ b
    · simp only [h, ↓reduceDIte]; exact T.move_bound ⟨q.val - S.numStates, by omega⟩ b

@[simp] theorem SubTM.seqTest_numStates (S : SubTM) (T : TestTM) :
    (S.seqTest T).numStates = S.numStates + T.numStates := rfl

theorem SubTM.seqTest_runsIn {S : SubTM} {T : TestTM} {t₁ t₂ : ℕ} {res : Bool}
    {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (hS : S.RunsIn t₁ h₀ tp₀ h₁ tp₁) (hT : T.RunsIn t₂ h₁ tp₁ res h₂ tp₂) :
    (S.seqTest T).RunsIn (t₁ + t₂) h₀ tp₀ res h₂ tp₂ := by
  intro M emb hemb
  let embS : Fin (S.numStates + 1) → Fin M.numStates :=
    fun i => emb ⟨i.val, by have := i.isLt; have := T.hStates; dsimp only [SubTM.seqTest]; omega⟩
  let embT : Fin (T.numStates + 2) → Fin M.numStates :=
    fun j => emb ⟨S.numStates + j.val, by have := j.isLt; dsimp only [SubTM.seqTest]; omega⟩
  have h1 := hS M embS fun q b => by
    have hq := q.isLt
    have he := hemb ⟨q.val, by dsimp only [SubTM.seqTest]; omega⟩ b
    rw [show embS ⟨q.val, by omega⟩ = emb ⟨q.val, by have := T.hStates; dsimp only [SubTM.seqTest]; omega⟩ from rfl, he]
    dsimp only [SubTM.seqTest]
    simp only [hq, ↓reduceDIte]
    exact tm_tr_eq rfl rfl rfl
  have h2 := hT M embT fun q b => by
    have hnot : ¬ (S.numStates + q.val < S.numStates) := by omega
    have he := hemb ⟨S.numStates + q.val, by have := q.isLt; dsimp only [SubTM.seqTest]; omega⟩ b
    rw [show embT ⟨q.val, by omega⟩ = emb ⟨S.numStates + q.val, by have := q.isLt; dsimp only [SubTM.seqTest]; omega⟩ from rfl, he]
    dsimp only [SubTM.seqTest]
    simp only [hnot, ↓reduceDIte]
    have hq_eq : (⟨S.numStates + q.val - S.numStates, by omega⟩ : Fin T.numStates) = q :=
      Fin.ext (by dsimp only; omega)
    refine tm_tr_eq (congrArg emb (Fin.ext ?_)) ?_ ?_
    · change S.numStates + (T.delta _ b).1.val = S.numStates + (T.delta q b).1.val
      rw [hq_eq]
    · rw [hq_eq]
    · rw [hq_eq]
  rw [detTM_run_add']
  have hstart : emb ⟨0, by omega⟩ = embS ⟨0, Nat.zero_lt_succ _⟩ := rfl
  have hmid : embS (Fin.last S.numStates) = embT ⟨0, by omega⟩ :=
    congrArg emb (Fin.ext (by simp))
  have hend : embT (T.exitFin res) = emb ((S.seqTest T).exitFin res) := by
    apply congrArg emb; apply Fin.ext
    dsimp only [embT, TestTM.exitFin]
    cases res
    · simp; omega
    · simp
  rw [hstart, h1, hmid, h2, hend]

theorem SubTM.seqTest_runsWithin {S : SubTM} {T : TestTM} {B₁ B₂ : ℕ} {res : Bool}
    {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (hS : S.RunsWithin B₁ h₀ tp₀ h₁ tp₁) (hT : T.RunsWithin B₂ h₁ tp₁ res h₂ tp₂) :
    (S.seqTest T).RunsWithin (B₁ + B₂) h₀ tp₀ res h₂ tp₂ := by
  obtain ⟨t₁, ht₁, r₁⟩ := hS
  obtain ⟨t₂, ht₂, r₂⟩ := hT
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, SubTM.seqTest_runsIn r₁ r₂⟩

/-- Negate the Boolean branch outcome of a `TestTM` (swapping its `true` and `false` exits). -/
def TestTM.not (T : TestTM) : TestTM where
  numStates := T.numStates
  hStates := T.hStates
  delta := fun q b =>
    let tr := T.delta q b
    (⟨notMap T.numStates tr.1.val, notMap_lt T.numStates tr.1.val tr.1.isLt⟩, tr.2.1, tr.2.2)
  move_bound := fun q b => T.move_bound q b

@[simp] theorem TestTM.not_numStates (T : TestTM) : T.not.numStates = T.numStates := rfl

theorem TestTM.not_runsIn {T : TestTM} {t : ℕ} {res : Bool} {h₀ h₁ : ℤ} {tp₀ tp₁ : ℤ → Bool}
    (hT : T.RunsIn t h₀ tp₀ res h₁ tp₁) :
    T.not.RunsIn t h₀ tp₀ (!res) h₁ tp₁ := by
  intro M emb hemb
  let emb' : Fin (T.numStates + 2) → Fin M.numStates :=
    fun i => emb ⟨notMap T.numStates i.val, notMap_lt T.numStates i.val i.isLt⟩
  have h1 := hT M emb' fun q b => by
    have he := hemb ⟨q.val, q.isLt⟩ b
    have h_lhs : emb' ⟨q.val, by omega⟩ = emb ⟨q.val, by dsimp only [TestTM.not]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [notMap]; rw [ite_eq_left q.isLt]))
    rw [h_lhs, he]
    exact tm_tr_eq (congrArg emb (Fin.ext rfl)) rfl rfl
  have h0 : emb ⟨0, by omega⟩ = emb' ⟨0, by omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only [notMap]; rw [ite_eq_left T.hStates]))
  have hend : emb' (T.exitFin res) = emb (T.not.exitFin (!res)) := by
    apply congrArg emb; apply Fin.ext
    dsimp only [TestTM.exitFin, notMap, TestTM.not]
    cases res <;> simp
  rw [h0, h1, hend]

theorem TestTM.not_runsWithin {T : TestTM} {B : ℕ} {res : Bool} {h₀ h₁ : ℤ} {tp₀ tp₁ : ℤ → Bool}
    (hT : T.RunsWithin B h₀ tp₀ res h₁ tp₁) :
    T.not.RunsWithin B h₀ tp₀ (!res) h₁ tp₁ := by
  obtain ⟨t, ht, hr⟩ := hT
  exact ⟨t, ht, TestTM.not_runsIn hr⟩

/-- Conditional branching `SubTM.ite T St Sf` (`if T then St else Sf`). -/
def SubTM.ite (T : TestTM) (St Sf : SubTM) : SubTM where
  numStates := T.numStates + St.numStates + Sf.numStates
  delta := fun q b =>
    if h1 : q.val < T.numStates then
      let tr := T.delta ⟨q.val, h1⟩ b
      (⟨iteMapT T.numStates St.numStates Sf.numStates tr.1.val,
        iteMapT_lt _ _ _ _ tr.1.isLt⟩, tr.2.1, tr.2.2)
    else if h2 : q.val < T.numStates + St.numStates then
      let tr := St.delta ⟨q.val - T.numStates, by omega⟩ b
      (⟨iteMapSt T.numStates St.numStates Sf.numStates tr.1.val,
        iteMapSt_lt _ _ _ _ tr.1.isLt⟩, tr.2.1, tr.2.2)
    else
      let tr := Sf.delta ⟨q.val - (T.numStates + St.numStates), by omega⟩ b
      (⟨iteMapSf T.numStates St.numStates Sf.numStates tr.1.val,
        iteMapSf_lt _ _ _ _ tr.1.isLt⟩, tr.2.1, tr.2.2)
  move_bound := fun q b => by
    by_cases h1 : q.val < T.numStates
    · simp only [h1, ↓reduceDIte]; exact T.move_bound ⟨q.val, h1⟩ b
    · by_cases h2 : q.val < T.numStates + St.numStates
      · simp only [h1, h2, ↓reduceDIte]; exact St.move_bound ⟨q.val - T.numStates, by omega⟩ b
      · simp only [h1, h2, ↓reduceDIte]
        exact Sf.move_bound ⟨q.val - (T.numStates + St.numStates), by omega⟩ b

@[simp] theorem SubTM.ite_numStates (T : TestTM) (St Sf : SubTM) :
    (SubTM.ite T St Sf).numStates = T.numStates + St.numStates + Sf.numStates := rfl

theorem SubTM.ite_runsIn_true {T : TestTM} {St Sf : SubTM} {t₁ t₂ : ℕ}
    {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (hT : T.RunsIn t₁ h₀ tp₀ true h₁ tp₁) (hSt : St.RunsIn t₂ h₁ tp₁ h₂ tp₂) :
    (SubTM.ite T St Sf).RunsIn (t₁ + t₂) h₀ tp₀ h₂ tp₂ := by
  intro M emb hemb
  let embT : Fin (T.numStates + 2) → Fin M.numStates := fun i =>
    emb ⟨iteMapT T.numStates St.numStates Sf.numStates i.val, iteMapT_lt _ _ _ _ i.isLt⟩
  let embSt : Fin (St.numStates + 1) → Fin M.numStates := fun i =>
    emb ⟨iteMapSt T.numStates St.numStates Sf.numStates i.val, iteMapSt_lt _ _ _ _ i.isLt⟩
  have h1 := hT M embT fun q b => by
    have hq := q.isLt
    have he := hemb ⟨q.val, by dsimp only [SubTM.ite]; omega⟩ b
    have hlhs : embT ⟨q.val, by omega⟩ =
        emb ⟨q.val, by dsimp only [SubTM.ite]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [iteMapT]; rw [ite_eq_left hq]))
    rw [hlhs, he]
    dsimp only [SubTM.ite]; simp only [hq, ↓reduceDIte]
    exact tm_tr_eq rfl rfl rfl
  have h2 := hSt M embSt fun q b => by
    have hq := q.isLt
    have hnot1 : ¬ (T.numStates + q.val < T.numStates) := by omega
    have hlt2 : T.numStates + q.val < T.numStates + St.numStates := by omega
    have he := hemb ⟨T.numStates + q.val, by dsimp only [SubTM.ite]; omega⟩ b
    have hlhs : embSt ⟨q.val, by omega⟩ =
        emb ⟨T.numStates + q.val, by dsimp only [SubTM.ite]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [iteMapSt]; rw [ite_eq_left hq]))
    rw [hlhs, he]
    dsimp only [SubTM.ite]; simp only [hnot1, hlt2, ↓reduceDIte]
    have hq_eq : (⟨T.numStates + q.val - T.numStates, by omega⟩ : Fin St.numStates) = q :=
      Fin.ext (by dsimp only; omega)
    refine tm_tr_eq (congrArg emb (Fin.ext ?_)) ?_ ?_
    · change iteMapSt _ _ _ (St.delta _ b).1.val = iteMapSt _ _ _ (St.delta q b).1.val
      rw [hq_eq]
    · rw [hq_eq]
    · rw [hq_eq]
  rw [detTM_run_add']
  have hstart : emb ⟨0, Nat.zero_lt_succ _⟩ = embT ⟨0, by omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only [iteMapT]; rw [ite_eq_left T.hStates]))
  have hmid : embT (T.exitFin true) = embSt ⟨0, Nat.zero_lt_succ _⟩ := by
    apply congrArg emb; apply Fin.ext
    dsimp only [TestTM.exitFin, iteMapT, iteMapSt]
    simp
  have hend : embSt (Fin.last St.numStates) = emb (Fin.last (SubTM.ite T St Sf).numStates) :=
    congrArg emb (Fin.ext (by dsimp only [iteMapSt, Fin.last]; simp))
  rw [hstart, h1, hmid, h2, hend]

theorem SubTM.ite_runsIn_false {T : TestTM} {St Sf : SubTM} {t₁ t₂ : ℕ}
    {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (hT : T.RunsIn t₁ h₀ tp₀ false h₁ tp₁) (hSf : Sf.RunsIn t₂ h₁ tp₁ h₂ tp₂) :
    (SubTM.ite T St Sf).RunsIn (t₁ + t₂) h₀ tp₀ h₂ tp₂ := by
  intro M emb hemb
  let embT : Fin (T.numStates + 2) → Fin M.numStates := fun i =>
    emb ⟨iteMapT T.numStates St.numStates Sf.numStates i.val, iteMapT_lt _ _ _ _ i.isLt⟩
  let embSf : Fin (Sf.numStates + 1) → Fin M.numStates := fun i =>
    emb ⟨iteMapSf T.numStates St.numStates Sf.numStates i.val, iteMapSf_lt _ _ _ _ i.isLt⟩
  have h1 := hT M embT fun q b => by
    have hq := q.isLt
    have he := hemb ⟨q.val, by dsimp only [SubTM.ite]; omega⟩ b
    have hlhs : embT ⟨q.val, by omega⟩ =
        emb ⟨q.val, by dsimp only [SubTM.ite]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [iteMapT]; rw [ite_eq_left hq]))
    rw [hlhs, he]
    dsimp only [SubTM.ite]; simp only [hq, ↓reduceDIte]
    exact tm_tr_eq rfl rfl rfl
  have h2 := hSf M embSf fun q b => by
    have hq := q.isLt
    have hnot1 : ¬ (T.numStates + St.numStates + q.val < T.numStates) := by omega
    have hnot2 : ¬ (T.numStates + St.numStates + q.val < T.numStates + St.numStates) := by omega
    have he := hemb ⟨T.numStates + St.numStates + q.val, by dsimp only [SubTM.ite]; omega⟩ b
    have hlhs : embSf ⟨q.val, by omega⟩ =
        emb ⟨T.numStates + St.numStates + q.val, by dsimp only [SubTM.ite]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [iteMapSf]; rw [ite_eq_left hq]))
    rw [hlhs, he]
    dsimp only [SubTM.ite]; simp only [hnot1, hnot2, ↓reduceDIte]
    have hq_eq : (⟨T.numStates + St.numStates + q.val - (T.numStates + St.numStates), by omega⟩ :
        Fin Sf.numStates) = q := Fin.ext (by dsimp only; omega)
    refine tm_tr_eq (congrArg emb (Fin.ext ?_)) ?_ ?_
    · change iteMapSf _ _ _ (Sf.delta _ b).1.val = iteMapSf _ _ _ (Sf.delta q b).1.val
      rw [hq_eq]
    · rw [hq_eq]
    · rw [hq_eq]
  rw [detTM_run_add']
  have hstart : emb ⟨0, Nat.zero_lt_succ _⟩ = embT ⟨0, by omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only [iteMapT]; rw [ite_eq_left T.hStates]))
  have hmid : embT (T.exitFin false) = embSf ⟨0, Nat.zero_lt_succ _⟩ := by
    apply congrArg emb; apply Fin.ext
    dsimp only [TestTM.exitFin, iteMapT, iteMapSf]
    simp
  have hend : embSf (Fin.last Sf.numStates) = emb (Fin.last (SubTM.ite T St Sf).numStates) :=
    congrArg emb (Fin.ext (by dsimp only [iteMapSf, Fin.last]; simp))
  rw [hstart, h1, hmid, h2, hend]

theorem SubTM.ite_runsWithin_true {T : TestTM} {St Sf : SubTM} {B₁ B₂ : ℕ}
    {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (hT : T.RunsWithin B₁ h₀ tp₀ true h₁ tp₁) (hSt : St.RunsWithin B₂ h₁ tp₁ h₂ tp₂) :
    (SubTM.ite T St Sf).RunsWithin (B₁ + B₂) h₀ tp₀ h₂ tp₂ := by
  obtain ⟨t₁, ht₁, r₁⟩ := hT; obtain ⟨t₂, ht₂, r₂⟩ := hSt
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, SubTM.ite_runsIn_true r₁ r₂⟩

theorem SubTM.ite_runsWithin_false {T : TestTM} {St Sf : SubTM} {B₁ B₂ : ℕ}
    {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (hT : T.RunsWithin B₁ h₀ tp₀ false h₁ tp₁) (hSf : Sf.RunsWithin B₂ h₁ tp₁ h₂ tp₂) :
    (SubTM.ite T St Sf).RunsWithin (B₁ + B₂) h₀ tp₀ h₂ tp₂ := by
  obtain ⟨t₁, ht₁, r₁⟩ := hT; obtain ⟨t₂, ht₂, r₂⟩ := hSf
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, SubTM.ite_runsIn_false r₁ r₂⟩

/-- Structured `while T do Body` loop (`T.numStates + Body.numStates` states). -/
def SubTM.whileLoop (T : TestTM) (Body : SubTM) : SubTM where
  numStates := T.numStates + Body.numStates
  delta := fun q b =>
    if h1 : q.val < T.numStates then
      let tr := T.delta ⟨q.val, h1⟩ b
      (⟨whileMapT T.numStates Body.numStates tr.1.val,
        whileMapT_lt _ _ _ tr.1.isLt⟩, tr.2.1, tr.2.2)
    else
      let tr := Body.delta ⟨q.val - T.numStates, by omega⟩ b
      (⟨whileMapB T.numStates Body.numStates tr.1.val,
        whileMapB_lt _ _ _ tr.1.isLt⟩, tr.2.1, tr.2.2)
  move_bound := fun q b => by
    by_cases h1 : q.val < T.numStates
    · simp only [h1, ↓reduceDIte]; exact T.move_bound ⟨q.val, h1⟩ b
    · simp only [h1, ↓reduceDIte]; exact Body.move_bound ⟨q.val - T.numStates, by omega⟩ b

@[simp] theorem SubTM.whileLoop_numStates (T : TestTM) (Body : SubTM) :
    (SubTM.whileLoop T Body).numStates = T.numStates + Body.numStates := rfl

theorem SubTM.whileLoop_runsIn_false {T : TestTM} {Body : SubTM} {t : ℕ}
    {h₀ h₁ : ℤ} {tp₀ tp₁ : ℤ → Bool}
    (hT : T.RunsIn t h₀ tp₀ false h₁ tp₁) :
    (SubTM.whileLoop T Body).RunsIn t h₀ tp₀ h₁ tp₁ := by
  intro M emb hemb
  let embT : Fin (T.numStates + 2) → Fin M.numStates := fun i =>
    emb ⟨whileMapT T.numStates Body.numStates i.val, whileMapT_lt _ _ _ i.isLt⟩
  have h1 := hT M embT fun q b => by
    have hq := q.isLt
    have he := hemb ⟨q.val, by dsimp only [SubTM.whileLoop]; omega⟩ b
    have hlhs : embT ⟨q.val, by omega⟩ =
        emb ⟨q.val, by dsimp only [SubTM.whileLoop]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [whileMapT]; rw [ite_eq_left hq]))
    rw [hlhs, he]
    dsimp only [SubTM.whileLoop]; simp only [hq, ↓reduceDIte]
    exact tm_tr_eq rfl rfl rfl
  have hstart : emb ⟨0, Nat.zero_lt_succ _⟩ = embT ⟨0, by omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only [whileMapT]; rw [ite_eq_left T.hStates]))
  have hend : embT (T.exitFin false) = emb (Fin.last (SubTM.whileLoop T Body).numStates) := by
    apply congrArg emb; apply Fin.ext
    dsimp only [TestTM.exitFin, whileMapT, Fin.last]; simp
  rw [hstart, h1, hend]

theorem SubTM.whileLoop_runsIn_step {T : TestTM} {Body : SubTM} {t₁ t₂ t₃ : ℕ}
    {h₀ h₁ h₂ h₃ : ℤ} {tp₀ tp₁ tp₂ tp₃ : ℤ → Bool}
    (hT : T.RunsIn t₁ h₀ tp₀ true h₁ tp₁)
    (hB : Body.RunsIn t₂ h₁ tp₁ h₂ tp₂)
    (hRest : (SubTM.whileLoop T Body).RunsIn t₃ h₂ tp₂ h₃ tp₃) :
    (SubTM.whileLoop T Body).RunsIn (t₁ + t₂ + t₃) h₀ tp₀ h₃ tp₃ := by
  intro M emb hemb
  let embT : Fin (T.numStates + 2) → Fin M.numStates := fun i =>
    emb ⟨whileMapT T.numStates Body.numStates i.val, whileMapT_lt _ _ _ i.isLt⟩
  let embB : Fin (Body.numStates + 1) → Fin M.numStates := fun i =>
    emb ⟨whileMapB T.numStates Body.numStates i.val, whileMapB_lt _ _ _ i.isLt⟩
  have h1 := hT M embT fun q b => by
    have hq := q.isLt
    have he := hemb ⟨q.val, by dsimp only [SubTM.whileLoop]; omega⟩ b
    have hlhs : embT ⟨q.val, by omega⟩ =
        emb ⟨q.val, by dsimp only [SubTM.whileLoop]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [whileMapT]; rw [ite_eq_left hq]))
    rw [hlhs, he]
    dsimp only [SubTM.whileLoop]; simp only [hq, ↓reduceDIte]
    exact tm_tr_eq rfl rfl rfl
  have h2 := hB M embB fun q b => by
    have hq := q.isLt
    have hnot1 : ¬ (T.numStates + q.val < T.numStates) := by omega
    have he := hemb ⟨T.numStates + q.val, by dsimp only [SubTM.whileLoop]; omega⟩ b
    have hlhs : embB ⟨q.val, by omega⟩ =
        emb ⟨T.numStates + q.val, by dsimp only [SubTM.whileLoop]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [whileMapB]; rw [ite_eq_left hq]))
    rw [hlhs, he]
    dsimp only [SubTM.whileLoop]; simp only [hnot1, ↓reduceDIte]
    have hq_eq : (⟨T.numStates + q.val - T.numStates, by omega⟩ : Fin Body.numStates) = q :=
      Fin.ext (by dsimp only; omega)
    refine tm_tr_eq (congrArg emb (Fin.ext ?_)) ?_ ?_
    · change whileMapB _ _ (Body.delta _ b).1.val = whileMapB _ _ (Body.delta q b).1.val
      rw [hq_eq]
    · rw [hq_eq]
    · rw [hq_eq]
  have h3 := hRest M emb hemb
  rw [detTM_run_add', detTM_run_add']
  have hstart : emb ⟨0, Nat.zero_lt_succ _⟩ = embT ⟨0, by omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only [whileMapT]; rw [ite_eq_left T.hStates]))
  have hmid1 : embT (T.exitFin true) = embB ⟨0, Nat.zero_lt_succ _⟩ := by
    apply congrArg emb; apply Fin.ext
    dsimp only [TestTM.exitFin, whileMapT, whileMapB]
    simp
  have hmid2 : embB (Fin.last Body.numStates) = emb ⟨0, Nat.zero_lt_succ _⟩ :=
    congrArg emb (Fin.ext (by dsimp only [whileMapB, Fin.last]; simp))
  rw [hstart, h1, hmid1, h2, hmid2, h3]

theorem SubTM.whileLoop_runsWithin_false {T : TestTM} {Body : SubTM} {B : ℕ}
    {h₀ h₁ : ℤ} {tp₀ tp₁ : ℤ → Bool}
    (hT : T.RunsWithin B h₀ tp₀ false h₁ tp₁) :
    (SubTM.whileLoop T Body).RunsWithin B h₀ tp₀ h₁ tp₁ := by
  obtain ⟨t, ht, hr⟩ := hT
  exact ⟨t, ht, SubTM.whileLoop_runsIn_false hr⟩

theorem SubTM.whileLoop_runsWithin_step {T : TestTM} {Body : SubTM} {B₁ B₂ B₃ : ℕ}
    {h₀ h₁ h₂ h₃ : ℤ} {tp₀ tp₁ tp₂ tp₃ : ℤ → Bool}
    (hT : T.RunsWithin B₁ h₀ tp₀ true h₁ tp₁)
    (hB : Body.RunsWithin B₂ h₁ tp₁ h₂ tp₂)
    (hRest : (SubTM.whileLoop T Body).RunsWithin B₃ h₂ tp₂ h₃ tp₃) :
    (SubTM.whileLoop T Body).RunsWithin (B₁ + B₂ + B₃) h₀ tp₀ h₃ tp₃ := by
  obtain ⟨t₁, ht₁, r₁⟩ := hT
  obtain ⟨t₂, ht₂, r₂⟩ := hB
  obtain ⟨t₃, ht₃, r₃⟩ := hRest
  exact ⟨t₁ + t₂ + t₃, by omega, SubTM.whileLoop_runsIn_step r₁ r₂ r₃⟩

/-- Close a `TestTM` directly into a complete absorbing-halting `DetTM`. -/
def TestTM.toHaltingDetTM (T : TestTM) : DetTM where
  numStates := T.numStates + 2
  hStates := by omega
  startState := ⟨0, by omega⟩
  acceptState := ⟨T.numStates, by omega⟩
  delta := fun q b =>
    if h : q.val < T.numStates then
      T.delta ⟨q.val, h⟩ b
    else
      (q, b, 0)
  move_bound := fun q b => by
    by_cases h : q.val < T.numStates
    · simp only [h, ↓reduceDIte]; exact T.move_bound ⟨q.val, h⟩ b
    · simp only [h, ↓reduceDIte]; omega

theorem TestTM.toHaltingDetTM_decides {T : TestTM} {B : ℕ} {n : ℕ} (x : Bits n)
    {res : Bool} {h₁ : ℤ} {tp₁ : ℤ → Bool}
    (hr : T.RunsWithin B 0 ((T.toHaltingDetTM.initConfig x).tape) res h₁ tp₁) :
    ∀ T_steps ≥ B, T.toHaltingDetTM.decides T_steps x = res := by
  obtain ⟨t₀, ht₀, hrun⟩ := hr
  let M := T.toHaltingDetTM
  have h0 : M.run t₀ (M.initConfig x) = { state := T.exitFin res, head := h₁, tape := tp₁ } := by
    refine hrun M id fun q b => ?_
    dsimp only [M, TestTM.toHaltingDetTM, id]
    simp only [q.isLt, ↓reduceDIte]
  have habsorb : ∀ (k : ℕ) (q : Fin M.numStates), ¬ (q.val < T.numStates) →
      ∀ (h : ℤ) (tp : ℤ → Bool),
      M.run k { state := q, head := h, tape := tp } = { state := q, head := h, tape := tp } := by
    intro k q hq h tp
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [DetTM.run, ih]
      dsimp only [DetTM.step, M, TestTM.toHaltingDetTM]
      simp only [hq, ↓reduceDIte, add_zero, tape_noop_write]
  intro T_steps hT
  have hsplit : T_steps = t₀ + (T_steps - t₀) := by omega
  unfold DetTM.decides
  change decide ((M.run T_steps (M.initConfig x)).state = M.acceptState) = res
  rw [hsplit, detTM_run_add', h0]
  have hnot_lt : ¬ ((T.exitFin res).val < T.numStates) := by
    dsimp only [TestTM.exitFin]; cases res <;> simp
  rw [habsorb (T_steps - t₀) (T.exitFin res) hnot_lt h₁ tp₁]
  dsimp only [TestTM.exitFin, M, TestTM.toHaltingDetTM]
  cases res
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  · simp

/-! ### Multi-Track Negative-Tape Register-RAM Encoding (`rmTape`) -/

/-- Negative tape cell address `negCell idx = -1 - idx` (`idx = 0` is cell `-1`). -/
def negCell (idx : ℕ) : ℤ := -1 - (idx : ℤ)

private theorem negCell_zero : negCell 0 = -1 := rfl
private theorem negCell_lt_zero (idx : ℕ) : negCell idx < 0 := by unfold negCell; omega
private theorem negCell_sub_one (idx : ℕ) : negCell idx + -1 = negCell (idx + 1) := by
  unfold negCell; omega
private theorem negCell_succ_add_one (idx : ℕ) : negCell (idx + 1) + 1 = negCell idx := by
  unfold negCell; omega
private theorem negCell_zero_add_one : negCell 0 + 1 = 0 := rfl
private theorem negCell_inj {a b : ℕ} : negCell a = negCell b ↔ a = b := by
  unfold negCell; omega
private theorem toNat_neg_negCell (idx : ℕ) : (-1 - negCell idx).toNat = idx := by
  unfold negCell; omega

/-- Read-only view of an `n`-bit input `x : Bits n` padded with `false` on `j ≥ n`. -/
def inputBits {n : ℕ} (x : Bits n) (j : ℕ) : Bool :=
  if h : j < n then x ⟨j, h⟩ else false

private theorem initConfig_tape_eq_inputBits (M : DetTM) {n : ℕ} (x : Bits n) (i : ℤ) :
    (M.initConfig x).tape i = (if 0 ≤ i then inputBits x i.toNat else false) := by
  dsimp only [DetTM.initConfig, inputBits]
  by_cases hi : 0 ≤ i
  · rw [ite_eq_left hi]
    by_cases hlt : i < (n : ℤ)
    · have h2 : i.toNat < n := by omega
      rw [dite_eq_left ⟨hi, hlt⟩, dite_eq_left h2]
    · have h1 : ¬ (0 ≤ i ∧ i < (n : ℤ)) := by omega
      have h2 : ¬ (i.toNat < n) := by omega
      rw [dite_eq_right h1, dite_eq_right h2]
  · have h1 : ¬ (0 ≤ i ∧ i < (n : ℤ)) := by omega
    rw [dite_eq_right h1, ite_eq_right hi]

/-- Pure `ℕ`-indexed register lookup at track `tr` (`tr = r.val + 1`), avoiding dependent `dite`. -/
def regAtTrack {K : ℕ} (regs : Fin K → ℕ) (tr : ℕ) : ℕ :=
  if h : tr - 1 < K then regs ⟨tr - 1, h⟩ else 0

@[simp] theorem regAtTrack_succ {K : ℕ} (regs : Fin K → ℕ) (r : Fin K) :
    regAtTrack regs (r.val + 1) = regs r := by
  unfold regAtTrack
  have h : r.val + 1 - 1 < K := by omega
  rw [dite_eq_left h]
  exact congrArg regs (Fin.ext (by dsimp only; omega))

/-- Raw negative-track + positive-tape configuration with stride `K + 4`. -/
def rmRawTape {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool)
    (save : ℕ → Bool) (scratch : Option ℕ) (pos : ℕ → Bool) (i : ℤ) : Bool :=
  if 0 ≤ i then
    pos i.toNat
  else
    let slot := (-1 - i).toNat / (K + 4)
    let tr := (-1 - i).toNat % (K + 4)
    if tr = 0 then
      decide (slot = 0)
    else if tr ≤ K then
      decide (slot = regAtTrack regs tr)
    else if tr = K + 1 then
      mem slot
    else if tr = K + 2 then
      save slot
    else
      match scratch with
      | none => false
      | some k => decide (slot = k)

/-- Resting `K`-register + Boolean-RAM + positive-input tape (`save = false`, `scratch = none`). -/
def rmTape {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) : ℤ → Bool :=
  rmRawTape regs mem (fun _ => false) none pos

private theorem rmRawTape_pos {K : ℕ} (regs : Fin K → ℕ) (mem save : ℕ → Bool)
    (scratch : Option ℕ) (pos : ℕ → Bool) (j : ℕ) :
    rmRawTape regs mem save scratch pos (j : ℤ) = pos j := by
  unfold rmRawTape
  have h : 0 ≤ (j : ℤ) := by omega
  simp [h]

private theorem rmRawTape_neg {K : ℕ} (regs : Fin K → ℕ) (mem save : ℕ → Bool)
    (scratch : Option ℕ) (pos : ℕ → Bool) (slot tr : ℕ) (htr : tr < K + 4) :
    rmRawTape regs mem save scratch pos (negCell (slot * (K + 4) + tr)) =
      (if tr = 0 then decide (slot = 0)
       else if tr ≤ K then decide (slot = regAtTrack regs tr)
       else if tr = K + 1 then mem slot
       else if tr = K + 2 then save slot
       else match scratch with | none => false | some k => decide (slot = k)) := by
  unfold rmRawTape
  have hneg : ¬ (0 ≤ negCell (slot * (K + 4) + tr)) := by
    have := negCell_lt_zero (slot * (K + 4) + tr); omega
  rw [ite_eq_right hneg]
  dsimp only
  rw [toNat_neg_negCell]
  have hS : 0 < K + 4 := by omega
  have hdiv : (slot * (K + 4) + tr) / (K + 4) = slot := by
    rw [add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt htr, zero_add]
  have hmod : (slot * (K + 4) + tr) % (K + 4) = tr := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htr]
  rw [hdiv, hmod]

private theorem negCell_slot_tr_eq_iff {K : ℕ} (s₁ t₁ s₂ t₂ : ℕ)
    (ht₁ : t₁ < K + 4) (ht₂ : t₂ < K + 4) :
    negCell (s₁ * (K + 4) + t₁) = negCell (s₂ * (K + 4) + t₂) ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  rw [negCell_inj]
  have hS : 0 < K + 4 := by omega
  constructor
  · intro heq
    have hd : (s₁ * (K + 4) + t₁) / (K + 4) = (s₂ * (K + 4) + t₂) / (K + 4) :=
      congrArg (· / (K + 4)) heq
    have hm : (s₁ * (K + 4) + t₁) % (K + 4) = (s₂ * (K + 4) + t₂) % (K + 4) :=
      congrArg (· % (K + 4)) heq
    rw [add_comm (s₁ * _), Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt ht₁, zero_add,
        add_comm (s₂ * _), Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt ht₂, zero_add] at hd
    rw [add_comm (s₁ * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht₁,
        add_comm (s₂ * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht₂] at hm
    exact ⟨hd, hm⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Functional register update `regs[r := v]`. -/
def updateReg {K : ℕ} (regs : Fin K → ℕ) (r : Fin K) (v : ℕ) : Fin K → ℕ :=
  fun r' => if r' = r then v else regs r'

/-- Functional memory update `mem[a := b]`. -/
def updateMem (mem : ℕ → Bool) (a : ℕ) (b : Bool) : ℕ → Bool :=
  fun a' => if a' = a then b else mem a'

@[simp] theorem updateReg_self {K : ℕ} (regs : Fin K → ℕ) (r : Fin K) (v : ℕ) :
    updateReg regs r v r = v := by simp [updateReg]

@[simp] theorem updateReg_other {K : ℕ} (regs : Fin K → ℕ) (r r' : Fin K) (v : ℕ) (h : r' ≠ r) :
    updateReg regs r v r' = regs r' := by simp [updateReg, h]

@[simp] theorem updateMem_self (mem : ℕ → Bool) (a : ℕ) (b : Bool) :
    updateMem mem a b a = b := by simp [updateMem]

@[simp] theorem updateMem_other (mem : ℕ → Bool) (a a' : ℕ) (b : Bool) (h : a' ≠ a) :
    updateMem mem a b a' = mem a' := by simp [updateMem, h]

theorem regAtTrack_updateReg {K : ℕ} (regs : Fin K → ℕ) (r : Fin K) (v' tr : ℕ)
    (h0 : tr ≠ 0) (hle : tr ≤ K) :
    regAtTrack (updateReg regs r v') tr =
      if tr = r.val + 1 then v' else regAtTrack regs tr := by
  unfold regAtTrack
  have hlt : tr - 1 < K := by omega
  rw [dite_eq_left hlt, dite_eq_left hlt]
  by_cases htr : tr = r.val + 1
  · rw [ite_eq_left htr]
    have hr : (⟨tr - 1, hlt⟩ : Fin K) = r := Fin.ext (by dsimp only; omega)
    rw [hr, updateReg_self]
  · rw [ite_eq_right htr]
    have hne : (⟨tr - 1, hlt⟩ : Fin K) ≠ r := by
      intro heq; apply htr; have := congrArg Fin.val heq; dsimp only at this; omega
    rw [updateReg_other _ _ _ _ hne]

private theorem rmRawTape_write_mem {K : ℕ} (regs : Fin K → ℕ) (mem save : ℕ → Bool)
    (scratch : Option ℕ) (pos : ℕ → Bool) (v : ℕ) (b : Bool) :
    (fun i : ℤ => if i = negCell (v * (K + 4) + (K + 1)) then b
      else rmRawTape regs mem save scratch pos i) =
    rmRawTape regs (updateMem mem v b) save scratch pos := by
  funext i
  by_cases hp : 0 ≤ i
  · have hne : i ≠ negCell (v * (K + 4) + (K + 1)) := by
      have := negCell_lt_zero (v * (K + 4) + (K + 1)); omega
    simp [rmRawTape, hp, hne]
  · have hi_eq : i = negCell (-1 - i).toNat := by unfold negCell; omega
    set u := (-1 - i).toNat
    have hS : 0 < K + 4 := by omega
    have hu_eq : u = (u / (K + 4)) * (K + 4) + (u % (K + 4)) := by
      have := (Nat.div_add_mod u (K + 4)).symm; linarith
    rw [hi_eq, hu_eq]
    set sl := u / (K + 4)
    set tr := u % (K + 4)
    have htr : tr < K + 4 := Nat.mod_lt u hS
    have hK1 : K + 1 < K + 4 := by omega
    have heq_iff := negCell_slot_tr_eq_iff sl tr v (K + 1) htr hK1
    rw [rmRawTape_neg _ _ _ _ _ sl tr htr, rmRawTape_neg _ _ _ _ _ sl tr htr]
    by_cases hhit : sl = v ∧ tr = K + 1
    · rw [ite_eq_left (heq_iff.mpr hhit), hhit.1, hhit.2]
      have hnotle : ¬ (K + 1 ≤ K) := by omega
      simp [hnotle]
    · rw [ite_eq_right (fun h => hhit (heq_iff.mp h))]
      by_cases htrK : tr = K + 1
      · have hsl : sl ≠ v := fun h => hhit ⟨h, htrK⟩
        have hnotle : ¬ (K + 1 ≤ K) := by omega
        rw [htrK]
        simp [hnotle, hsl]
      · by_cases h0 : tr = 0
        · simp [h0]
        · by_cases hle : tr ≤ K <;> simp [h0, hle, htrK]

private theorem rmRawTape_move_reg {K : ℕ} (regs : Fin K → ℕ) (r : Fin K)
    (mem save : ℕ → Bool) (scratch : Option ℕ) (pos : ℕ → Bool) (v' : ℕ) :
    let idx_old := regs r * (K + 4) + (r.val + 1)
    let idx_new := v' * (K + 4) + (r.val + 1)
    (fun i : ℤ => if i = negCell idx_new then true
      else if i = negCell idx_old then false
      else rmRawTape regs mem save scratch pos i) =
    rmRawTape (updateReg regs r v') mem save scratch pos := by
  intro idx_old idx_new
  funext i
  by_cases hp : 0 ≤ i
  · have h1 : i ≠ negCell idx_new := by have := negCell_lt_zero idx_new; omega
    have h2 : i ≠ negCell idx_old := by have := negCell_lt_zero idx_old; omega
    simp [rmRawTape, hp, h1, h2]
  · have hi_eq : i = negCell (-1 - i).toNat := by unfold negCell; omega
    set u := (-1 - i).toNat
    have hS : 0 < K + 4 := by omega
    have hu_eq : u = (u / (K + 4)) * (K + 4) + (u % (K + 4)) := by
      have := (Nat.div_add_mod u (K + 4)).symm; linarith
    rw [hi_eq, hu_eq]
    set sl := u / (K + 4)
    set tr := u % (K + 4)
    have htr : tr < K + 4 := Nat.mod_lt u hS
    have hr_lt : r.val + 1 < K + 4 := by omega
    have hnew_iff := negCell_slot_tr_eq_iff sl tr v' (r.val + 1) htr hr_lt
    have hold_iff := negCell_slot_tr_eq_iff sl tr (regs r) (r.val + 1) htr hr_lt
    rw [rmRawTape_neg _ _ _ _ _ sl tr htr, rmRawTape_neg _ _ _ _ _ sl tr htr]
    by_cases hnew : sl = v' ∧ tr = r.val + 1
    · rw [ite_eq_left (hnew_iff.mpr hnew), hnew.1, hnew.2]
      have hle : r.val + 1 ≤ K := by omega
      simp [hle]
    · rw [ite_eq_right (fun h => hnew (hnew_iff.mp h))]
      by_cases hold : sl = regs r ∧ tr = r.val + 1
      · rw [ite_eq_left (hold_iff.mpr hold), hold.1, hold.2]
        have hle : r.val + 1 ≤ K := by omega
        have hne_v : regs r ≠ v' := fun h => hnew ⟨hold.1.trans h, hold.2⟩
        simp [hle, hne_v]
      · rw [ite_eq_right (fun h => hold (hold_iff.mp h))]
        by_cases h0 : tr = 0
        · simp [h0]
        · by_cases hle : tr ≤ K
          · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left hle, ite_eq_left hle,
              regAtTrack_updateReg regs r v' tr h0 hle]
            by_cases htr_eq : tr = r.val + 1
            · rw [ite_eq_left htr_eq, htr_eq, regAtTrack_succ]
              have h1 : sl ≠ regs r := fun h => hold ⟨h, htr_eq⟩
              have h2 : sl ≠ v' := fun h => hnew ⟨h, htr_eq⟩
              simp [h1, h2]
            · rw [ite_eq_right htr_eq]
          · simp [h0, hle]

/-! ### Reusable Negative-Tape `goHome` & `seekLeft` Simulation Lemmas -/

private theorem goHome_run {S : ℕ} (hS : 0 < S) (M : DetTM)
    (g : Fin S → Fin M.numStates) (qDone : Fin M.numStates)
    (hg : ∀ (j : Fin S) (ch : Bool),
      M.delta (g j) ch =
        if j.val = 0 then
          if ch then (qDone, ch, 0) else (g ⟨S - 1, by omega⟩, ch, 1)
        else
          (g ⟨j.val - 1, by omega⟩, ch, 1))
    (tp : ℤ → Bool)
    (htrack0 : ∀ slot : ℕ, tp (negCell (slot * S)) = decide (slot = 0)) :
    ∀ idx : ℕ,
      M.run (idx + 1) { state := g ⟨idx % S, Nat.mod_lt idx hS⟩, head := negCell idx, tape := tp } =
        { state := qDone, head := -1, tape := tp } := by
  intro idx
  induction idx with
  | zero =>
    rw [detTM_step_eq]
    have h0 : 0 % S = 0 := Nat.zero_mod S
    have htp0 : tp (negCell 0) = true := by simpa using htrack0 0
    rw [hg ⟨0 % S, Nat.mod_lt 0 hS⟩ (tp (negCell 0))]
    have htp_noop : (fun i => if i = negCell 0 then tp (negCell 0) else tp i) = tp :=
      tape_noop_write tp (negCell 0)
    rw [htp0, negCell_zero] at htp_noop
    rw [htp0]
    simp only [h0, ↓reduceIte, add_zero, negCell_zero, htp_noop]
  | succ k ih =>
    rw [show k + 1 + 1 = 1 + (k + 1) by omega, detTM_run_add', detTM_step_eq]
    rw [hg ⟨(k + 1) % S, Nat.mod_lt _ hS⟩ (tp (negCell (k + 1)))]
    by_cases hmod0 : (k + 1) % S = 0
    · simp only [hmod0, ↓reduceIte]
      have hdiv_eq : ((k + 1) / S) * S = k + 1 := by
        have h1 := Nat.div_add_mod (k + 1) S
        rw [hmod0, add_zero, mul_comm] at h1; exact h1
      have hslot_pos : 0 < (k + 1) / S := by
        by_contra h0
        have : (k + 1) / S = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, zero_mul] at hdiv_eq; omega
      have htp_f : tp (negCell (k + 1)) = false := by
        rw [← hdiv_eq, htrack0 ((k + 1) / S)]
        simp [show (k + 1) / S ≠ 0 by omega]
      have htp_noop : (fun i => if i = negCell (k + 1) then tp (negCell (k + 1)) else tp i) = tp :=
        tape_noop_write tp (negCell (k + 1))
      rw [htp_f] at htp_noop ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, negCell_succ_add_one, htp_noop]
      have hk_mod : k % S = S - 1 := by
        have hk_eq : k = ((k + 1) / S - 1) * S + (S - 1) := by
          have hmul : ((k + 1) / S - 1 + 1) * S = ((k + 1) / S - 1) * S + S := by ring
          have h1 : (k + 1) / S - 1 + 1 = (k + 1) / S := by omega
          rw [h1] at hmul; omega
        rw [hk_eq, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hfin : (⟨S - 1, by omega⟩ : Fin S) = ⟨k % S, Nat.mod_lt k hS⟩ :=
        Fin.ext hk_mod.symm
      rw [hfin]
      exact ih
    · simp only [hmod0, ↓reduceIte, negCell_succ_add_one, tape_noop_write]
      have hrem_lt : (k + 1) % S < S := Nat.mod_lt _ hS
      have hsub_lt : (k + 1) % S - 1 < S := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrem_lt
      have hk_mod : (k + 1) % S - 1 = k % S := by
        have h1 := (Nat.div_add_mod (k + 1) S).symm
        have hrem_pos : 0 < (k + 1) % S := by omega
        have hk_eq : k = ((k + 1) % S - 1) + S * ((k + 1) / S) := by omega
        conv_rhs => rw [hk_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]
      have hfin : (⟨(k + 1) % S - 1, hsub_lt⟩ : Fin S) = ⟨k % S, Nat.mod_lt k hS⟩ :=
        Fin.ext hk_mod
      rw [hfin]
      exact ih

private theorem rmRawTape_track0 {K : ℕ} (regs : Fin K → ℕ) (mem save : ℕ → Bool)
    (scratch : Option ℕ) (pos : ℕ → Bool) (slot : ℕ) :
    rmRawTape regs mem save scratch pos (negCell (slot * (K + 4))) = decide (slot = 0) := by
  have h := rmRawTape_neg regs mem save scratch pos slot 0 (by omega)
  simpa using h

private theorem seekLeft_run {S : ℕ} (hS : 0 < S) (M : DetTM)
    (w : Fin S → Fin M.numStates) (tp : ℤ → Bool) (idx₀ : ℕ) :
    ∀ (d : ℕ),
      (∀ u < d, M.delta (w ⟨(idx₀ + u) % S, Nat.mod_lt _ hS⟩) (tp (negCell (idx₀ + u))) =
        (w ⟨(idx₀ + u + 1) % S, Nat.mod_lt _ hS⟩, tp (negCell (idx₀ + u)), -1)) →
      M.run d { state := w ⟨idx₀ % S, Nat.mod_lt _ hS⟩, head := negCell idx₀, tape := tp } =
        { state := w ⟨(idx₀ + d) % S, Nat.mod_lt _ hS⟩, head := negCell (idx₀ + d), tape := tp } := by
  intro d
  induction d with
  | zero => intro _; simp [DetTM.run]
  | succ d ih =>
    intro hstep
    rw [detTM_run_add' M d 1, ih (fun u hu => hstep u (by omega)), detTM_step_eq]
    rw [hstep d (Nat.lt_succ_self d)]
    dsimp only
    have hhd : negCell (idx₀ + d) + -1 = negCell (idx₀ + (d + 1)) := by unfold negCell; omega
    have hst : (⟨(idx₀ + d + 1) % S, Nat.mod_lt _ hS⟩ : Fin S) =
        ⟨(idx₀ + (d + 1)) % S, Nat.mod_lt _ hS⟩ := Fin.ext (by rw [Nat.add_assoc])
    rw [hhd, hst, tape_noop_write]

/-! ### Core Primitive 1: `primInit K` -/

def primInit (K : ℕ) : SubTM where
  numStates := 2 * K + 2
  delta := fun q ch =>
    if q.val = 0 then
      (⟨1, by omega⟩, ch, -1)
    else if q.val ≤ K + 1 then
      if q.val < K + 1 then
        (⟨q.val + 1, by omega⟩, true, -1)
      else if K = 0 then
        (⟨2 * K + 2, by omega⟩, true, 0)
      else
        (⟨K + 2, by omega⟩, true, 1)
    else if q.val < 2 * K + 1 then
      (⟨q.val + 1, by omega⟩, ch, 1)
    else
      (⟨2 * K + 2, by omega⟩, ch, 0)
  move_bound := fun q _ => by
    by_cases h0 : q.val = 0
    · simp [h0]
    · by_cases h1 : q.val ≤ K + 1
      · by_cases h2 : q.val < K + 1
        · simp [h0, h1, h2]
        · by_cases h3 : K = 0
          · subst h3; simp [h0, h1, h2]
          · simp [h0, h1, h2, h3]
      · by_cases h4 : q.val < 2 * K + 1 <;> simp [h0, h1, h4]

@[simp] theorem primInit_numStates (K : ℕ) : (primInit K).numStates = 2 * K + 2 := rfl

theorem primInit_runsIn (K : ℕ) (pos : ℕ → Bool) :
    let initTp : ℤ → Bool := fun i => if 0 ≤ i then pos i.toNat else false
    (primInit K).RunsIn (2 * K + 2) 0 initTp (-1) (rmTape (K := K) (fun _ => 0) (fun _ => false) pos) := by
  intro initTp M emb hemb
  have hNS : (primInit K).numStates = 2 * K + 2 := rfl
  let tpAfterWrite : ℕ → ℤ → Bool := fun m i =>
    if 0 ≤ i then pos i.toNat
    else if (-1 - i).toNat < m then true
    else false
  have htarget_eq : tpAfterWrite (K + 1) = rmTape (K := K) (fun _ => 0) (fun _ => false) pos := by
    funext i
    by_cases hi : 0 ≤ i
    · simp [tpAfterWrite, rmTape, rmRawTape, hi]
    · have hi_eq : i = negCell (-1 - i).toNat := by unfold negCell; omega
      set idx := (-1 - i).toNat
      have hidx_eq : idx = (idx / (K + 4)) * (K + 4) + (idx % (K + 4)) := by
        have := (Nat.div_add_mod idx (K + 4)).symm; linarith
      dsimp only [tpAfterWrite]
      rw [ite_eq_right hi]
      conv_rhs =>
        rw [hi_eq, hidx_eq]
        dsimp only [rmTape]
        rw [rmRawTape_neg _ _ _ _ _ (idx / (K + 4)) (idx % (K + 4)) (Nat.mod_lt idx (by omega))]
      by_cases hlt : idx < K + 1
      · rw [ite_eq_left hlt]
        have hdiv : idx / (K + 4) = 0 := Nat.div_eq_of_lt (by omega)
        have hmod : idx % (K + 4) = idx := Nat.mod_eq_of_lt (by omega)
        rw [hdiv, hmod]
        by_cases h0 : idx = 0
        · simp [h0]
        · have hle : idx ≤ K := by omega
          have hltK : idx - 1 < K := by omega
          simp [h0, hle, regAtTrack, hltK]
      · rw [ite_eq_right hlt]
        by_cases hslot : idx < K + 4
        · have hdiv : idx / (K + 4) = 0 := Nat.div_eq_of_lt hslot
          have hmod : idx % (K + 4) = idx := Nat.mod_eq_of_lt hslot
          have h0 : idx ≠ 0 := by omega
          have hnotle : ¬ (idx ≤ K) := by omega
          rw [hdiv, hmod, ite_eq_right h0, ite_eq_right hnotle]
          split_ifs <;> rfl
        · have hge : K + 4 ≤ idx := by omega
          have hdiv_pos : 0 < idx / (K + 4) := Nat.div_pos hge (by omega)
          have hne0 : idx / (K + 4) ≠ 0 := by omega
          by_cases h0 : idx % (K + 4) = 0
          · simp [h0, hne0]
          · rw [ite_eq_right h0]
            by_cases hle : idx % (K + 4) ≤ K
            · have hltK : idx % (K + 4) - 1 < K := by omega
              simp [hle, regAtTrack, hltK, hne0]
            · rw [ite_eq_right hle]
              split_ifs <;> rfl
  have hstep0 : M.run 1 { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := 0, tape := initTp } =
      { state := emb ⟨1, by omega⟩, head := negCell 0, tape := tpAfterWrite 0 } := by
    rw [detTM_step_eq]
    have he := hemb ⟨0, by omega⟩ (initTp 0)
    rw [he]
    dsimp only [primInit, ↓reduceIte, negCell]
    congr 1; funext i
    by_cases hi0 : i = 0
    · subst hi0; simp [initTp, tpAfterWrite]
    · simp only [hi0, ↓reduceIte, initTp, tpAfterWrite]
      by_cases hp : 0 ≤ i <;> simp [hp]
  have hleft : ∀ j (hj : j ≤ K),
      M.run j { state := emb ⟨1, by omega⟩, head := negCell 0, tape := tpAfterWrite 0 } =
        { state := emb ⟨1 + j, by omega⟩, head := negCell j, tape := tpAfterWrite j } := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [detTM_run_add' M j 1, ih (by omega), detTM_step_eq]
      have he := hemb ⟨1 + j, by omega⟩ (tpAfterWrite j (negCell j))
      rw [he]
      have hne0 : 1 + j ≠ 0 := by omega
      have hleK : 1 + j ≤ K + 1 := by omega
      have hltK : 1 + j < K + 1 := by omega
      dsimp only [primInit]
      simp only [hne0, hleK, hltK, ↓reduceIte]
      refine tm_cfg_eq (congrArg emb (Fin.ext (by dsimp only; omega))) (negCell_sub_one j) ?_
      funext i
      by_cases hi : i = negCell j
      · subst hi
        simp only [↓reduceIte, tpAfterWrite]
        have hn : ¬ (0 ≤ negCell j) := by have := negCell_lt_zero j; omega
        rw [ite_eq_right hn, toNat_neg_negCell, ite_eq_left (Nat.lt_succ_self j)]
      · simp only [hi, ↓reduceIte, tpAfterWrite]
        by_cases hp : 0 ≤ i
        · simp [hp]
        · rw [ite_eq_right hp, ite_eq_right hp]
          have hne_idx : (-1 - i).toNat ≠ j := by intro heq; apply hi; unfold negCell; omega
          by_cases hlt1 : (-1 - i).toNat < j
          · have hlt2 : (-1 - i).toNat < j + 1 := by omega
            simp [hlt1, hlt2]
          · have hnot2 : ¬ ((-1 - i).toNat < j + 1) := by omega
            simp [hlt1, hnot2]
  by_cases hK0 : K = 0
  · subst hK0
    change M.run 2 _ = _
    rw [show (2 : ℕ) = 1 + 1 from rfl, detTM_run_add', hstep0, detTM_step_eq]
    have he := hemb ⟨1, by omega⟩ (tpAfterWrite 0 (negCell 0))
    rw [he]
    dsimp only [primInit]
    simp only [one_ne_zero, le_refl, lt_self_iff_false, ↓reduceIte, negCell_zero, add_zero]
    rw [← htarget_eq]
    refine tm_cfg_eq (congrArg emb (Fin.ext rfl)) rfl ?_
    funext i
    by_cases hi : i = -1
    · subst hi; simp [tpAfterWrite]
    · rw [ite_eq_right hi]
      dsimp only [tpAfterWrite]
      by_cases hp : 0 ≤ i
      · simp [hp]
      · have hgt : ¬ ((-1 - i).toNat < 1) := by omega
        have hgt0 : ¬ ((-1 - i).toNat < 0) := by omega
        simp [hp, hgt, hgt0]
  · have hturn : M.run 1
        { state := emb ⟨1 + K, by omega⟩, head := negCell K, tape := tpAfterWrite K } =
        { state := emb ⟨K + 2, by omega⟩,
          head := negCell (K - 1), tape := tpAfterWrite (K + 1) } := by
      rw [detTM_step_eq]
      have he := hemb ⟨1 + K, by omega⟩ (tpAfterWrite K (negCell K))
      rw [he]
      have hne0 : 1 + K ≠ 0 := by omega
      have hle : 1 + K ≤ K + 1 := by omega
      have hnotlt : ¬ (1 + K < K + 1) := by omega
      dsimp only [primInit]
      simp only [hne0, hle, hnotlt, hK0, ↓reduceIte]
      have hhd : negCell K + 1 = negCell (K - 1) := by unfold negCell; omega
      refine tm_cfg_eq (congrArg emb (Fin.ext rfl)) hhd ?_
      funext i
      by_cases hi : i = negCell K
      · subst hi
        simp only [↓reduceIte, tpAfterWrite]
        have hn : ¬ (0 ≤ negCell K) := by have := negCell_lt_zero K; omega
        rw [ite_eq_right hn, toNat_neg_negCell, ite_eq_left (Nat.lt_succ_self K)]
      · simp only [hi, ↓reduceIte, tpAfterWrite]
        by_cases hp : 0 ≤ i
        · simp [hp]
        · rw [ite_eq_right hp, ite_eq_right hp]
          have hne_idx : (-1 - i).toNat ≠ K := by intro heq; apply hi; unfold negCell; omega
          by_cases hlt1 : (-1 - i).toNat < K
          · have hlt2 : (-1 - i).toNat < K + 1 := by omega
            simp [hlt1, hlt2]
          · have hnot2 : ¬ ((-1 - i).toNat < K + 1) := by omega
            simp [hlt1, hnot2]
    have hright : ∀ r (hr : r ≤ K - 1),
        M.run r { state := emb ⟨K + 2, by omega⟩,
                  head := negCell (K - 1), tape := tpAfterWrite (K + 1) } =
          { state := emb ⟨K + 2 + r, by omega⟩,
            head := negCell (K - 1 - r), tape := tpAfterWrite (K + 1) } := by
      intro r
      induction r with
      | zero =>
        intro _
        rw [Nat.sub_zero]; rfl
      | succ r ih =>
        intro hr
        rw [detTM_run_add' M r 1, ih (by omega), detTM_step_eq]
        have he := hemb ⟨K + 2 + r, by omega⟩
          (tpAfterWrite (K + 1) (negCell (K - 1 - r)))
        rw [he]
        have hne0 : K + 2 + r ≠ 0 := by omega
        have hnotle : ¬ (K + 2 + r ≤ K + 1) := by omega
        have hlt2 : K + 2 + r < 2 * K + 1 := by omega
        dsimp only [primInit]
        simp only [hne0, hnotle, hlt2, ↓reduceIte, tape_noop_write]
        have hhd : negCell (K - 1 - r) + 1 = negCell (K - 1 - (r + 1)) := by
          unfold negCell; omega
        exact tm_cfg_eq (congrArg emb (Fin.ext (by dsimp only; omega))) hhd rfl
    have hend : M.run 1
        { state := emb ⟨2 * K + 1, by omega⟩,
          head := negCell 0, tape := tpAfterWrite (K + 1) } =
        { state := emb (Fin.last (primInit K).numStates),
          head := -1, tape := tpAfterWrite (K + 1) } := by
      rw [detTM_step_eq]
      have he := hemb ⟨2 * K + 1, by omega⟩ (tpAfterWrite (K + 1) (negCell 0))
      rw [he]
      have hne0 : 2 * K + 1 ≠ 0 := by omega
      have hnotle : ¬ (2 * K + 1 ≤ K + 1) := by omega
      have hnotlt : ¬ (2 * K + 1 < 2 * K + 1) := by omega
      dsimp only [primInit]
      simp only [hne0, hnotle, hnotlt, ↓reduceIte, add_zero, tape_noop_write]
      rfl
    have htot_eq : 2 * K + 2 = 1 + K + 1 + (K - 1) + 1 := by omega
    rw [htot_eq, detTM_run_add', detTM_run_add', detTM_run_add', detTM_run_add',
      hstep0, hleft K le_rfl, hturn, hright (K - 1) le_rfl]
    have hst_eq : (⟨K + 2 + (K - 1), by omega⟩ : Fin ((primInit K).numStates + 1)) =
        ⟨2 * K + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hsub0 : K - 1 - (K - 1) = 0 := by omega
    rw [hst_eq, hsub0, hend, htarget_eq]

theorem primInit_runsWithin (K : ℕ) {n : ℕ} (M_any : DetTM) (x : Bits n) :
    (primInit K).RunsWithin (2 * K + 2) 0 ((M_any.initConfig x).tape) (-1)
      (rmTape (K := K) (fun _ => 0) (fun _ => false) (inputBits x)) := by
  have htp : (M_any.initConfig x).tape = (fun i => if 0 ≤ i then inputBits x i.toNat else false) := by
    funext i; exact initConfig_tape_eq_inputBits M_any x i
  rw [htp]
  exact ⟨2 * K + 2, le_rfl, primInit_runsIn K (inputBits x)⟩

/-! ### Core Primitive 2: `primInc` (`regs[r] := regs[r] + 1`) -/

def primInc {K : ℕ} (r : Fin K) : SubTM where
  numStates := 3 * (K + 4)
  delta := fun q ch =>
    if q.val < K + 4 then
      let j := q.val
      if j = r.val + 1 && ch then
        (⟨K + 4, by omega⟩, false, -1)
      else
        (⟨(j + 1) % (K + 4), by have := Nat.mod_lt (j + 1) (by omega : 0 < K + 4); omega⟩, ch, -1)
    else if q.val < 2 * (K + 4) then
      let c := q.val - (K + 4)
      if c + 1 < K + 4 then
        (⟨(K + 4) + (c + 1), by omega⟩, ch, -1)
      else
        (⟨2 * (K + 4) + r.val, by omega⟩, true, 1)
    else
      let j := q.val - 2 * (K + 4)
      if j = 0 then
        if ch then (⟨3 * (K + 4), by omega⟩, ch, 0)
        else (⟨2 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨2 * (K + 4) + (j - 1), by omega⟩, ch, 1)
  move_bound := fun q ch => by
    dsimp only
    by_cases h1 : q.val < K + 4
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (q.val = r.val + 1 && ch) = true <;> simp [h2]
    · by_cases h2 : q.val < 2 * (K + 4)
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : q.val - (K + 4) + 1 < K + 4 <;> simp [h3]
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : q.val - 2 * (K + 4) = 0
        · cases ch <;> simp [h3]
        · simp [h3]

@[simp] theorem primInc_numStates {K : ℕ} (r : Fin K) :
    (primInc r).numStates = 3 * (K + 4) := rfl

theorem primInc_runsWithin {K : ℕ} (r : Fin K) (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (primInc r).RunsWithin (6 * (K + 4) * (regs r + 1))
      (-1) (rmTape regs mem pos) (-1) (rmTape (updateReg regs r (regs r + 1)) mem pos) := by
  have hS : 0 < K + 4 := by omega
  have hNS : (primInc r).numStates = 3 * (K + 4) := rfl
  let tp₀ := rmTape regs mem pos
  let idx_hit := regs r * (K + 4) + (r.val + 1)
  let tp_mid : ℤ → Bool := fun i => if i = negCell idx_hit then false else tp₀ i
  let idx_new := (regs r + 1) * (K + 4) + (r.val + 1)
  let tp₁ := rmTape (updateReg regs r (regs r + 1)) mem pos
  have htp_eq : (fun i : ℤ => if i = negCell idx_new then true else tp_mid i) = tp₁ :=
    rmRawTape_move_reg regs r mem (fun _ => false) none pos (regs r + 1)
  let t1 := idx_hit + 1 + (K + 3) + 1
  let t2 := (regs r + 1) * (K + 4) + r.val + 1
  have hbound : t1 + t2 ≤ 6 * (K + 4) * (regs r + 1) := by
    dsimp only [t1, t2, idx_hit]; nlinarith [r.isLt]
  refine ⟨t1 + t2, hbound, fun M emb hemb => ?_⟩
  let w : Fin (K + 4) → Fin M.numStates :=
    fun j => emb ⟨j.val, by have := j.isLt; omega⟩
  have hseek := seekLeft_run hS M w tp₀ 0 idx_hit fun u hu => by
    simp only [zero_add]
    have hmod_lt : u % (K + 4) < K + 4 := Nat.mod_lt u hS
    have he := hemb ⟨u % (K + 4), by omega⟩ (tp₀ (negCell u))
    dsimp only [w]
    rw [he]
    dsimp only [primInc]
    simp only [hmod_lt, ↓reduceIte]
    have hnot_hit : ¬ (u % (K + 4) = r.val + 1 && tp₀ (negCell u)) = true := by
      intro hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hu_eq : u = (u / (K + 4)) * (K + 4) + (r.val + 1) := by
        linarith [Nat.div_add_mod u (K + 4), hcond.1]
      have htp_u : tp₀ (negCell u) = true := hcond.2
      rw [hu_eq] at htp_u
      dsimp only [tp₀, rmTape] at htp_u
      rw [rmRawTape_neg _ _ _ _ _ (u / (K + 4)) (r.val + 1) (by have := r.isLt; omega)] at htp_u
      have hne0 : r.val + 1 ≠ 0 := by omega
      have hleK : r.val + 1 ≤ K := by have := r.isLt; omega
      simp only [hne0, hleK, ↓reduceIte, regAtTrack_succ, decide_eq_true_eq] at htp_u
      have : u = idx_hit := by dsimp only [idx_hit]; rw [hu_eq, htp_u]
      omega
    simp only [hnot_hit, Bool.false_eq_true, ↓reduceIte]
    have hmod_add : (u % (K + 4) + 1) % (K + 4) = (u + 1) % (K + 4) := by simp [Nat.add_mod]
    exact tm_tr_eq (congrArg emb (Fin.ext hmod_add)) rfl rfl
  simp only [zero_add] at hseek
  have hhit_mod : idx_hit % (K + 4) = r.val + 1 := by
    dsimp only [idx_hit]
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := r.isLt; omega)]
  have hhit_tp : tp₀ (negCell idx_hit) = true := by
    dsimp only [tp₀, rmTape, idx_hit]
    rw [rmRawTape_neg _ _ _ _ _ (regs r) (r.val + 1) (by have := r.isLt; omega)]
    have hleK : r.val + 1 ≤ K := by have := r.isLt; omega
    simp [hleK]
  have hstep_hit : M.run 1
      { state := w ⟨idx_hit % (K + 4), Nat.mod_lt _ hS⟩, head := negCell idx_hit, tape := tp₀ } =
      { state := emb ⟨K + 4, by omega⟩, head := negCell (idx_hit + 1), tape := tp_mid } := by
    rw [detTM_step_eq]
    dsimp only [w]
    have hr_lt : r.val + 1 < K + 4 := by have := r.isLt; omega
    have he := hemb ⟨idx_hit % (K + 4), by have := Nat.mod_lt idx_hit hS; omega⟩ (tp₀ (negCell idx_hit))
    rw [he]
    dsimp only [primInc]
    simp only [hhit_mod, hr_lt, hhit_tp, decide_true, Bool.and_self, ↓reduceIte]
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (negCell_sub_one idx_hit) rfl
  have hshift : ∀ c (hc : c ≤ K + 3),
      M.run c { state := emb ⟨K + 4, by omega⟩, head := negCell (idx_hit + 1), tape := tp_mid } =
        { state := emb ⟨(K + 4) + c, by omega⟩, head := negCell (idx_hit + 1 + c), tape := tp_mid } := by
    intro c
    induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro hc
      rw [detTM_run_add' M c 1, ih (by omega), detTM_step_eq]
      have he := hemb ⟨(K + 4) + c, by omega⟩ (tp_mid (negCell (idx_hit + 1 + c)))
      rw [he]
      have hnot1 : ¬ ((K + 4) + c < K + 4) := by omega
      have hlt2 : (K + 4) + c < 2 * (K + 4) := by omega
      have hltc : (K + 4) + c - (K + 4) + 1 < K + 4 := by omega
      dsimp only [primInc]
      simp only [hnot1, hlt2, hltc, ↓reduceIte, tape_noop_write]
      have hhd : negCell (idx_hit + 1 + c) + -1 = negCell (idx_hit + 1 + (c + 1)) := by
        unfold negCell; omega
      exact tm_cfg_eq (congrArg emb (Fin.ext (by dsimp only; omega))) hhd rfl
  have hidx_new_eq : idx_hit + 1 + (K + 3) = idx_new := by
    dsimp only [idx_hit, idx_new]; ring
  have hwrite_new : M.run 1
      { state := emb ⟨(K + 4) + (K + 3), by omega⟩, head := negCell idx_new, tape := tp_mid } =
      { state := emb ⟨2 * (K + 4) + r.val, by have := r.isLt; omega⟩,
        head := negCell ((regs r + 1) * (K + 4) + r.val), tape := tp₁ } := by
    rw [detTM_step_eq]
    have he := hemb ⟨(K + 4) + (K + 3), by omega⟩ (tp_mid (negCell idx_new))
    rw [he]
    have hnot1 : ¬ ((K + 4) + (K + 3) < K + 4) := by omega
    have hlt2 : (K + 4) + (K + 3) < 2 * (K + 4) := by omega
    have hnotc : ¬ ((K + 4) + (K + 3) - (K + 4) + 1 < K + 4) := by omega
    dsimp only [primInc]
    simp only [hnot1, hlt2, hnotc, ↓reduceIte]
    have hhd : negCell idx_new + 1 = negCell ((regs r + 1) * (K + 4) + r.val) := by
      dsimp only [idx_new]; unfold negCell; omega
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) hhd htp_eq
  let g : Fin (K + 4) → Fin M.numStates :=
    fun j => emb ⟨2 * (K + 4) + j.val, by have := j.isLt; omega⟩
  have hhome := goHome_run hS M g (emb (Fin.last (primInc r).numStates))
    (fun j ch => by
      dsimp only [g]
      have he := hemb ⟨2 * (K + 4) + j.val, by have := j.isLt; omega⟩ ch
      rw [he]
      have hnot1 : ¬ (2 * (K + 4) + j.val < K + 4) := by omega
      have hnot2 : ¬ (2 * (K + 4) + j.val < 2 * (K + 4)) := by omega
      dsimp only [primInc]
      simp only [hnot1, hnot2, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · have hsub0 : 2 * (K + 4) + j.val - 2 * (K + 4) = 0 := by omega
        rw [ite_eq_left hsub0, ite_eq_left hj0]
        cases ch
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
        · simp only [↓reduceIte]
          exact tm_tr_eq (congrArg emb (Fin.ext (by simp [Fin.last]))) rfl rfl
      · have hsub_ne : 2 * (K + 4) + j.val - 2 * (K + 4) ≠ 0 := by omega
        rw [ite_eq_right hsub_ne, ite_eq_right hj0]
        exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
    tp₁ (fun slot => rmRawTape_track0 _ _ _ _ _ slot) ((regs r + 1) * (K + 4) + r.val)
  have hmod_r : ((regs r + 1) * (K + 4) + r.val) % (K + 4) = r.val := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hg_eq : g ⟨((regs r + 1) * (K + 4) + r.val) % (K + 4), Nat.mod_lt _ hS⟩ =
      emb ⟨2 * (K + 4) + r.val, by omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only; rw [hmod_r]))
  rw [hg_eq] at hhome
  rw [detTM_run_add' M t1 t2]
  dsimp only [t1, t2]
  rw [detTM_run_add' M (idx_hit + 1 + (K + 3)) 1,
      detTM_run_add' M (idx_hit + 1) (K + 3),
      detTM_run_add' M idx_hit 1]
  have hinit_cfg : ({ state := emb ⟨0, Nat.zero_lt_succ _⟩, head := -1, tape := tp₀ } : TMConfig M) =
      { state := w ⟨0 % (K + 4), Nat.mod_lt 0 hS⟩, head := negCell 0, tape := tp₀ } := by
    simp [w, negCell_zero]
  rw [hinit_cfg, hseek, hstep_hit, hshift (K + 3) le_rfl, hidx_new_eq, hwrite_new, hhome]

/-! ### Core Primitive 3: `primDecTest` (`if regs[r] > 0 then regs[r]-- & true else false`) -/

def primDecTest {K : ℕ} (r : Fin K) : TestTM where
  numStates := 5 * (K + 4)
  hStates := by omega
  delta := fun q ch =>
    if q.val < K + 4 then
      let j := q.val
      if j = r.val + 1 && ch then
        (⟨4 * (K + 4) + r.val, by omega⟩, ch, 1)
      else if j + 1 < K + 4 then
        (⟨j + 1, by omega⟩, ch, -1)
      else
        (⟨K + 4, by omega⟩, ch, -1)
    else if q.val < 2 * (K + 4) then
      let j := q.val - (K + 4)
      if j = r.val + 1 && ch then
        (⟨2 * (K + 4), by omega⟩, false, 1)
      else
        (⟨(K + 4) + (j + 1) % (K + 4),
          by have := Nat.mod_lt (j + 1) (by omega : 0 < K + 4); omega⟩, ch, -1)
    else if q.val < 3 * (K + 4) then
      let c := q.val - 2 * (K + 4)
      if c + 1 < K + 4 then
        (⟨2 * (K + 4) + (c + 1), by omega⟩, ch, 1)
      else
        (⟨3 * (K + 4) + r.val, by omega⟩, true, 1)
    else if q.val < 4 * (K + 4) then
      let j := q.val - 3 * (K + 4)
      if j = 0 then
        if ch then (⟨5 * (K + 4), by omega⟩, ch, 0)
        else (⟨3 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨3 * (K + 4) + (j - 1), by omega⟩, ch, 1)
    else
      let j := q.val - 4 * (K + 4)
      if j = 0 then
        if ch then (⟨5 * (K + 4) + 1, by omega⟩, ch, 0)
        else (⟨4 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨4 * (K + 4) + (j - 1), by omega⟩, ch, 1)
  move_bound := fun q ch => by
    dsimp only
    by_cases h1 : q.val < K + 4
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (q.val = r.val + 1 && ch) = true
      · simp [h2]
      · by_cases h3 : q.val + 1 < K + 4 <;> simp [h2, h3]
    · by_cases h2 : q.val < 2 * (K + 4)
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : (q.val - (K + 4) = r.val + 1 && ch) = true <;> simp [h3]
      · by_cases h3 : q.val < 3 * (K + 4)
        · simp only [h1, h2, h3, ↓reduceIte]
          by_cases h4 : q.val - 2 * (K + 4) + 1 < K + 4 <;> simp [h4]
        · by_cases h4 : q.val < 4 * (K + 4)
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            by_cases h5 : q.val - 3 * (K + 4) = 0
            · cases ch <;> simp [h5]
            · simp [h5]
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            by_cases h5 : q.val - 4 * (K + 4) = 0
            · cases ch <;> simp [h5]
            · simp [h5]

@[simp] theorem primDecTest_numStates {K : ℕ} (r : Fin K) :
    (primDecTest r).numStates = 5 * (K + 4) := rfl

theorem primDecTest_runsWithin_zero {K : ℕ} (r : Fin K) (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) (hz : regs r = 0) :
    (primDecTest r).RunsWithin (6 * (K + 4))
      (-1) (rmTape regs mem pos) false (-1) (rmTape regs mem pos) := by
  have hS : 0 < K + 4 := by omega
  have hNS : (primDecTest r).numStates = 5 * (K + 4) := rfl
  let tp₀ := rmTape regs mem pos
  let total := (r.val + 1) + 1 + (r.val + 1)
  have hbound : total ≤ 6 * (K + 4) := by dsimp only [total]; omega
  refine ⟨total, hbound, fun M emb hemb => ?_⟩
  have hwalk0 : ∀ j (hj : j ≤ r.val + 1),
      M.run j { state := emb ⟨0, by omega⟩, head := negCell 0, tape := tp₀ } =
        { state := emb ⟨j, by have := r.isLt; omega⟩, head := negCell j, tape := tp₀ } := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [detTM_run_add' M j 1, ih (by omega), detTM_step_eq]
      have he := hemb ⟨j, by have := r.isLt; omega⟩ (tp₀ (negCell j))
      rw [he]
      have hltS : j < K + 4 := by have := r.isLt; omega
      have hne_r : j ≠ r.val + 1 := by omega
      have hltS1 : j + 1 < K + 4 := by have := r.isLt; omega
      dsimp only [primDecTest]
      simp only [hltS, hne_r, decide_false, Bool.false_and, Bool.false_eq_true, hltS1,
        ↓reduceIte, negCell_sub_one, tape_noop_write]
  have htp_hit : tp₀ (negCell (r.val + 1)) = true := by
    dsimp only [tp₀, rmTape]
    have h0 : r.val + 1 = 0 * (K + 4) + (r.val + 1) := by simp
    rw [h0, rmRawTape_neg _ _ _ _ _ 0 (r.val + 1) (by have := r.isLt; omega)]
    have hleK : r.val + 1 ≤ K := by have := r.isLt; omega
    simp [hleK, hz]
  have hhit : M.run 1
      { state := emb ⟨r.val + 1, by have := r.isLt; omega⟩,
        head := negCell (r.val + 1), tape := tp₀ } =
      { state := emb ⟨4 * (K + 4) + r.val, by have := r.isLt; omega⟩,
        head := negCell r.val, tape := tp₀ } := by
    rw [detTM_step_eq]
    have he := hemb ⟨r.val + 1, by have := r.isLt; omega⟩ (tp₀ (negCell (r.val + 1)))
    rw [he]
    have hltS : r.val + 1 < K + 4 := by have := r.isLt; omega
    dsimp only [primDecTest]
    simp only [hltS, htp_hit, decide_true, Bool.and_self, ↓reduceIte, negCell_succ_add_one]
    have htp_same : (fun i : ℤ => if i = negCell (r.val + 1) then true else tp₀ i) = tp₀ := by
      funext i; by_cases hi : i = negCell (r.val + 1) <;> simp [hi, htp_hit]
    rw [htp_same]
  let g : Fin (K + 4) → Fin M.numStates :=
    fun j => emb ⟨4 * (K + 4) + j.val, by have := j.isLt; omega⟩
  have hhome := goHome_run hS M g (emb ((primDecTest r).exitFin false))
    (fun j ch => by
      dsimp only [g]
      have he := hemb ⟨4 * (K + 4) + j.val, by have := j.isLt; omega⟩ ch
      rw [he]
      have h1 : ¬ (4 * (K + 4) + j.val < K + 4) := by omega
      have h2 : ¬ (4 * (K + 4) + j.val < 2 * (K + 4)) := by omega
      have h3 : ¬ (4 * (K + 4) + j.val < 3 * (K + 4)) := by omega
      have h4 : ¬ (4 * (K + 4) + j.val < 4 * (K + 4)) := by omega
      dsimp only [primDecTest]
      simp only [h1, h2, h3, h4, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · have hsub0 : 4 * (K + 4) + j.val - 4 * (K + 4) = 0 := by omega
        rw [ite_eq_left hsub0, ite_eq_left hj0]
        cases ch
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
        · simp only [↓reduceIte]
          exact tm_tr_eq (congrArg emb (Fin.ext (by simp [TestTM.exitFin]))) rfl rfl
      · have hsub_ne : 4 * (K + 4) + j.val - 4 * (K + 4) ≠ 0 := by omega
        rw [ite_eq_right hsub_ne, ite_eq_right hj0]
        exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
    tp₀ (fun slot => rmRawTape_track0 _ _ _ _ _ slot) r.val
  have hr_mod : r.val % (K + 4) = r.val := Nat.mod_eq_of_lt (by omega)
  have hg_eq : g ⟨r.val % (K + 4), Nat.mod_lt _ hS⟩ =
      emb ⟨4 * (K + 4) + r.val, by have := r.isLt; omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only; rw [hr_mod]))
  rw [hg_eq] at hhome
  dsimp only [total]
  rw [detTM_run_add' M ((r.val + 1) + 1) (r.val + 1),
      detTM_run_add' M (r.val + 1) 1]
  have hinit_cfg : ({ state := emb ⟨0, by omega⟩, head := -1, tape := tp₀ } : TMConfig M) =
      { state := emb ⟨0, by omega⟩, head := negCell 0, tape := tp₀ } := rfl
  rw [hinit_cfg, hwalk0 (r.val + 1) le_rfl, hhit, hhome]

theorem primDecTest_runsWithin_pos {K : ℕ} (r : Fin K) (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) (hpos : 0 < regs r) :
    (primDecTest r).RunsWithin (6 * (K + 4) * (regs r + 1))
      (-1) (rmTape regs mem pos) true (-1) (rmTape (updateReg regs r (regs r - 1)) mem pos) := by
  have hS : 0 < K + 4 := by omega
  have hNS : (primDecTest r).numStates = 5 * (K + 4) := rfl
  let tp₀ := rmTape regs mem pos
  let idx_hit := regs r * (K + 4) + (r.val + 1)
  let tp_mid : ℤ → Bool := fun i => if i = negCell idx_hit then false else tp₀ i
  let idx_new := (regs r - 1) * (K + 4) + (r.val + 1)
  let tp₁ := rmTape (updateReg regs r (regs r - 1)) mem pos
  have htp_eq : (fun i : ℤ => if i = negCell idx_new then true else tp_mid i) = tp₁ :=
    rmRawTape_move_reg regs r mem (fun _ => false) none pos (regs r - 1)
  have hidx_ge : K + 4 ≤ idx_hit := by
    dsimp only [idx_hit]; have := Nat.le_mul_of_pos_left (K + 4) hpos; omega
  let t1 := (K + 3) + 1 + (idx_hit - (K + 4)) + 1 + (K + 3) + 1
  let t2 := (regs r - 1) * (K + 4) + r.val + 1
  have hbound : t1 + t2 ≤ 6 * (K + 4) * (regs r + 1) := by
    have ht1_le : t1 ≤ regs r * (K + 4) + 2 * K + 10 := by
      dsimp only [t1, idx_hit]; omega
    have ht2_le : t2 ≤ regs r * (K + 4) + K + 2 := by
      have : (regs r - 1) * (K + 4) ≤ regs r * (K + 4) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [t2]; omega
    nlinarith [r.isLt]
  refine ⟨t1 + t2, hbound, fun M emb hemb => ?_⟩
  have htp_r0_false : tp₀ (negCell (r.val + 1)) = false := by
    dsimp only [tp₀, rmTape]
    have h0 : r.val + 1 = 0 * (K + 4) + (r.val + 1) := by simp
    rw [h0, rmRawTape_neg _ _ _ _ _ 0 (r.val + 1) (by have := r.isLt; omega)]
    have hleK : r.val + 1 ≤ K := by have := r.isLt; omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hleK, regAtTrack_succ,
      decide_eq_false_iff_not]
    omega
  have hpass0 : ∀ j (hj : j ≤ K + 3),
      M.run j { state := emb ⟨0, by omega⟩, head := negCell 0, tape := tp₀ } =
        { state := emb ⟨j, by omega⟩, head := negCell j, tape := tp₀ } := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [detTM_run_add' M j 1, ih (by omega), detTM_step_eq]
      have he := hemb ⟨j, by omega⟩ (tp₀ (negCell j))
      rw [he]
      have hltS : j < K + 4 := by omega
      have hnot_hit : ¬ (j = r.val + 1 && tp₀ (negCell j)) = true := by
        by_cases hjr : j = r.val + 1
        · subst hjr; simp [htp_r0_false]
        · simp [hjr]
      have hltS1 : j + 1 < K + 4 := by omega
      dsimp only [primDecTest]
      simp only [hltS, hnot_hit, Bool.false_eq_true, hltS1, ↓reduceIte,
        negCell_sub_one, tape_noop_write]
  have hstep_to_pos : M.run 1
      { state := emb ⟨K + 3, by omega⟩, head := negCell (K + 3), tape := tp₀ } =
      { state := emb ⟨K + 4, by omega⟩, head := negCell (K + 4), tape := tp₀ } := by
    rw [detTM_step_eq]
    have he := hemb ⟨K + 3, by omega⟩ (tp₀ (negCell (K + 3)))
    rw [he]
    have hltS : K + 3 < K + 4 := by omega
    have hne_r : K + 3 ≠ r.val + 1 := by have := r.isLt; omega
    have hnot_lt1 : ¬ (K + 3 + 1 < K + 4) := by omega
    dsimp only [primDecTest]
    simp only [hltS, hne_r, decide_false, Bool.false_and, Bool.false_eq_true, hnot_lt1,
      ↓reduceIte, tape_noop_write, negCell_sub_one]
  let w : Fin (K + 4) → Fin M.numStates :=
    fun j => emb ⟨(K + 4) + j.val, by have := j.isLt; omega⟩
  have hseek := seekLeft_run hS M w tp₀ (K + 4) (idx_hit - (K + 4)) fun u hu => by
    dsimp only [w]
    have hmod_lt : ((K + 4) + u) % (K + 4) < K + 4 := Nat.mod_lt _ hS
    have he := hemb ⟨(K + 4) + ((K + 4) + u) % (K + 4), by omega⟩
      (tp₀ (negCell ((K + 4) + u)))
    rw [he]
    have hnot0 : ¬ ((K + 4) + ((K + 4) + u) % (K + 4) < K + 4) := by omega
    have hlt2 : (K + 4) + ((K + 4) + u) % (K + 4) < 2 * (K + 4) := by omega
    have hsub : (K + 4) + ((K + 4) + u) % (K + 4) - (K + 4) = ((K + 4) + u) % (K + 4) := by omega
    dsimp only [primDecTest]
    simp only [hnot0, hlt2, ↓reduceIte, hsub]
    have hnot_hit : ¬ (((K + 4) + u) % (K + 4) = r.val + 1 &&
        tp₀ (negCell ((K + 4) + u))) = true := by
      intro hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      set z := (K + 4) + u
      have hz_eq : z = (z / (K + 4)) * (K + 4) + (r.val + 1) := by
        linarith [Nat.div_add_mod z (K + 4), hcond.1]
      have htp_z : tp₀ (negCell z) = true := hcond.2
      rw [hz_eq] at htp_z
      dsimp only [tp₀, rmTape] at htp_z
      rw [rmRawTape_neg _ _ _ _ _ (z / (K + 4)) (r.val + 1) (by have := r.isLt; omega)] at htp_z
      have hne0 : r.val + 1 ≠ 0 := by omega
      have hleK : r.val + 1 ≤ K := by have := r.isLt; omega
      simp only [hne0, hleK, ↓reduceIte, regAtTrack_succ, decide_eq_true_eq] at htp_z
      have : z = idx_hit := by dsimp only [idx_hit]; rw [hz_eq, htp_z]
      omega
    simp only [hnot_hit, Bool.false_eq_true, ↓reduceIte]
    have hmod_add : (((K + 4) + u) % (K + 4) + 1) % (K + 4) = ((K + 4) + u + 1) % (K + 4) := by
      simp [Nat.add_mod]
    exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; rw [hmod_add]))) rfl rfl
  have hadd_hit : (K + 4) + (idx_hit - (K + 4)) = idx_hit := by omega
  rw [hadd_hit] at hseek
  have hw0 : w ⟨(K + 4) % (K + 4), Nat.mod_lt _ hS⟩ =
      emb ⟨K + 4, by omega⟩ :=
    congrArg emb (Fin.ext (by simp))
  rw [hw0] at hseek
  have hhit_mod : idx_hit % (K + 4) = r.val + 1 := by
    dsimp only [idx_hit]
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := r.isLt; omega)]
  have hhit_tp : tp₀ (negCell idx_hit) = true := by
    dsimp only [tp₀, rmTape, idx_hit]
    rw [rmRawTape_neg _ _ _ _ _ (regs r) (r.val + 1) (by have := r.isLt; omega)]
    have hleK : r.val + 1 ≤ K := by have := r.isLt; omega
    simp [hleK]
  have hstep_hit : M.run 1
      { state := w ⟨idx_hit % (K + 4), Nat.mod_lt _ hS⟩, head := negCell idx_hit, tape := tp₀ } =
      { state := emb ⟨2 * (K + 4), by omega⟩,
        head := negCell (idx_hit - 1), tape := tp_mid } := by
    rw [detTM_step_eq]
    dsimp only [w]
    have he := hemb ⟨(K + 4) + idx_hit % (K + 4), by have := Nat.mod_lt idx_hit hS; omega⟩
      (tp₀ (negCell idx_hit))
    rw [he]
    have hnot1 : ¬ ((K + 4) + (r.val + 1) < K + 4) := by omega
    have hlt2 : (K + 4) + (r.val + 1) < 2 * (K + 4) := by have := r.isLt; omega
    dsimp only [primDecTest]
    simp only [hhit_mod, hnot1, hlt2, Nat.add_sub_cancel_left, hhit_tp, decide_true, Bool.and_self,
      ↓reduceIte]
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (by unfold negCell; omega) rfl
  have hshift : ∀ c (hc : c ≤ K + 3),
      M.run c { state := emb ⟨2 * (K + 4), by omega⟩,
                head := negCell (idx_hit - 1), tape := tp_mid } =
        { state := emb ⟨2 * (K + 4) + c, by omega⟩,
          head := negCell (idx_hit - 1 - c), tape := tp_mid } := by
    intro c
    induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro hc
      rw [detTM_run_add' M c 1, ih (by omega), detTM_step_eq]
      have he := hemb ⟨2 * (K + 4) + c, by omega⟩
        (tp_mid (negCell (idx_hit - 1 - c)))
      rw [he]
      have hnot1 : ¬ (2 * (K + 4) + c < K + 4) := by omega
      have hnot2 : ¬ (2 * (K + 4) + c < 2 * (K + 4)) := by omega
      have hlt3 : 2 * (K + 4) + c < 3 * (K + 4) := by omega
      have hltc : 2 * (K + 4) + c - 2 * (K + 4) + 1 < K + 4 := by omega
      dsimp only [primDecTest]
      simp only [hnot1, hnot2, hlt3, hltc, ↓reduceIte, tape_noop_write]
      have hge1 : c + 2 ≤ idx_hit := by
        have : (K + 4) + 1 ≤ idx_hit := by
          dsimp only [idx_hit]; have := Nat.le_mul_of_pos_left (K + 4) hpos; omega
        omega
      have hhd : negCell (idx_hit - 1 - c) + 1 = negCell (idx_hit - 1 - (c + 1)) := by
        unfold negCell; omega
      exact tm_cfg_eq (congrArg emb (Fin.ext (by dsimp only; omega))) hhd rfl
  have hidx_new_eq : idx_hit - 1 - (K + 3) = idx_new := by
    dsimp only [idx_hit, idx_new]
    have hmul : regs r * (K + 4) = (regs r - 1) * (K + 4) + (K + 4) := by
      have : (regs r - 1 + 1) * (K + 4) = (regs r - 1) * (K + 4) + (K + 4) := by ring
      have hv1 : regs r - 1 + 1 = regs r := by omega
      rw [hv1] at this; exact this
    omega
  have hwrite_new : M.run 1
      { state := emb ⟨2 * (K + 4) + (K + 3), by omega⟩,
        head := negCell idx_new, tape := tp_mid } =
      { state := emb ⟨3 * (K + 4) + r.val, by have := r.isLt; omega⟩,
        head := negCell ((regs r - 1) * (K + 4) + r.val), tape := tp₁ } := by
    rw [detTM_step_eq]
    have he := hemb ⟨2 * (K + 4) + (K + 3), by omega⟩
      (tp_mid (negCell idx_new))
    rw [he]
    have hnot1 : ¬ (2 * (K + 4) + (K + 3) < K + 4) := by omega
    have hnot2 : ¬ (2 * (K + 4) + (K + 3) < 2 * (K + 4)) := by omega
    have hlt3 : 2 * (K + 4) + (K + 3) < 3 * (K + 4) := by omega
    have hnotc : ¬ (2 * (K + 4) + (K + 3) - 2 * (K + 4) + 1 < K + 4) := by omega
    dsimp only [primDecTest]
    simp only [hnot1, hnot2, hlt3, hnotc, ↓reduceIte]
    have hhd : negCell idx_new + 1 = negCell ((regs r - 1) * (K + 4) + r.val) := by
      dsimp only [idx_new]; unfold negCell; omega
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) hhd htp_eq
  let g : Fin (K + 4) → Fin M.numStates :=
    fun j => emb ⟨3 * (K + 4) + j.val, by have := j.isLt; omega⟩
  have hhome := goHome_run hS M g (emb ((primDecTest r).exitFin true))
    (fun j ch => by
      dsimp only [g]
      have he := hemb ⟨3 * (K + 4) + j.val, by have := j.isLt; omega⟩ ch
      rw [he]
      have h1 : ¬ (3 * (K + 4) + j.val < K + 4) := by omega
      have h2 : ¬ (3 * (K + 4) + j.val < 2 * (K + 4)) := by omega
      have h3 : ¬ (3 * (K + 4) + j.val < 3 * (K + 4)) := by omega
      have h4 : 3 * (K + 4) + j.val < 4 * (K + 4) := by omega
      dsimp only [primDecTest]
      simp only [h1, h2, h3, h4, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · have hsub0 : 3 * (K + 4) + j.val - 3 * (K + 4) = 0 := by omega
        rw [ite_eq_left hsub0, ite_eq_left hj0]
        cases ch
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
        · simp only [↓reduceIte]
          exact tm_tr_eq (congrArg emb (Fin.ext (by simp [TestTM.exitFin]))) rfl rfl
      · have hsub_ne : 3 * (K + 4) + j.val - 3 * (K + 4) ≠ 0 := by omega
        rw [ite_eq_right hsub_ne, ite_eq_right hj0]
        exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
    tp₁ (fun slot => rmRawTape_track0 _ _ _ _ _ slot) ((regs r - 1) * (K + 4) + r.val)
  have hmod_r : ((regs r - 1) * (K + 4) + r.val) % (K + 4) = r.val := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hg_eq : g ⟨((regs r - 1) * (K + 4) + r.val) % (K + 4), Nat.mod_lt _ hS⟩ =
      emb ⟨3 * (K + 4) + r.val, by have := r.isLt; omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only; rw [hmod_r]))
  rw [hg_eq] at hhome
  rw [detTM_run_add' M t1 t2]
  dsimp only [t1, t2]
  rw [detTM_run_add' M ((K + 3) + 1 + (idx_hit - (K + 4)) + 1 + (K + 3)) 1,
      detTM_run_add' M ((K + 3) + 1 + (idx_hit - (K + 4)) + 1) (K + 3),
      detTM_run_add' M ((K + 3) + 1 + (idx_hit - (K + 4))) 1,
      detTM_run_add' M ((K + 3) + 1) (idx_hit - (K + 4)),
      detTM_run_add' M (K + 3) 1]
  have hinit_cfg : ({ state := emb ⟨0, by omega⟩, head := -1, tape := tp₀ } : TMConfig M) =
      { state := emb ⟨0, by omega⟩, head := negCell 0, tape := tp₀ } := rfl
  rw [hinit_cfg, hpass0 (K + 3) le_rfl, hstep_to_pos, hseek,
      hstep_hit, hshift (K + 3) le_rfl, hidx_new_eq, hwrite_new, hhome]

/-! ### Core Primitives 4 & 5: `primSetMem` & `primTestMem` -/

def primSetMem {K : ℕ} (rAddr : Fin K) (val : Bool) : SubTM where
  numStates := 3 * (K + 4)
  delta := fun q ch =>
    if q.val < K + 4 then
      let j := q.val
      if j = rAddr.val + 1 && ch then
        (⟨(K + 4) + (rAddr.val + 2), by omega⟩, ch, -1)
      else
        (⟨(j + 1) % (K + 4),
          by have := Nat.mod_lt (j + 1) (by omega : 0 < K + 4); omega⟩, ch, -1)
    else if q.val < 2 * (K + 4) then
      let j := q.val - (K + 4)
      if j < K + 1 then
        (⟨(K + 4) + (j + 1), by omega⟩, ch, -1)
      else
        (⟨2 * (K + 4) + K, by omega⟩, val, 1)
    else
      let j := q.val - 2 * (K + 4)
      if j = 0 then
        if ch then (⟨3 * (K + 4), by omega⟩, ch, 0)
        else (⟨2 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨2 * (K + 4) + (j - 1), by omega⟩, ch, 1)
  move_bound := fun q ch => by
    dsimp only
    by_cases h1 : q.val < K + 4
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (q.val = rAddr.val + 1 && ch) = true <;> simp [h2]
    · by_cases h2 : q.val < 2 * (K + 4)
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : q.val - (K + 4) < K + 1 <;> simp [h3]
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : q.val - 2 * (K + 4) = 0
        · cases ch <;> simp [h3]
        · simp [h3]

@[simp] theorem primSetMem_numStates {K : ℕ} (rAddr : Fin K) (val : Bool) :
    (primSetMem rAddr val).numStates = 3 * (K + 4) := rfl

theorem primSetMem_runsWithin {K : ℕ} (rAddr : Fin K) (val : Bool)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (primSetMem rAddr val).RunsWithin (6 * (K + 4) * (regs rAddr + 1))
      (-1) (rmTape regs mem pos) (-1) (rmTape regs (updateMem mem (regs rAddr) val) pos) := by
  have hS : 0 < K + 4 := by omega
  have hNS : (primSetMem rAddr val).numStates = 3 * (K + 4) := rfl
  let tp₀ := rmTape regs mem pos
  let idx_hit := regs rAddr * (K + 4) + (rAddr.val + 1)
  let idx_mem := regs rAddr * (K + 4) + (K + 1)
  let tp₁ := rmTape regs (updateMem mem (regs rAddr) val) pos
  let d_to_mem := K - 1 - rAddr.val
  let t1 := idx_hit + 1 + d_to_mem + 1
  let t2 := regs rAddr * (K + 4) + K + 1
  have hbound : t1 + t2 ≤ 6 * (K + 4) * (regs rAddr + 1) := by
    have ht1 : t1 ≤ regs rAddr * (K + 4) + (K + 4) := by
      dsimp only [t1, idx_hit, d_to_mem]; have := rAddr.isLt; omega
    dsimp only [t2]; nlinarith
  refine ⟨t1 + t2, hbound, fun M emb hemb => ?_⟩
  let w : Fin (K + 4) → Fin M.numStates :=
    fun j => emb ⟨j.val, by have := j.isLt; omega⟩
  have hseek := seekLeft_run hS M w tp₀ 0 idx_hit fun u hu => by
    simp only [zero_add]
    dsimp only [w]
    have hmod_lt : u % (K + 4) < K + 4 := Nat.mod_lt u hS
    have he := hemb ⟨u % (K + 4), by omega⟩ (tp₀ (negCell u))
    rw [he]
    dsimp only [primSetMem]
    simp only [hmod_lt, ↓reduceIte]
    have hnot_hit : ¬ (u % (K + 4) = rAddr.val + 1 && tp₀ (negCell u)) = true := by
      intro hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hu_eq : u = (u / (K + 4)) * (K + 4) + (rAddr.val + 1) := by
        linarith [Nat.div_add_mod u (K + 4), hcond.1]
      have htp_u : tp₀ (negCell u) = true := hcond.2
      rw [hu_eq] at htp_u
      dsimp only [tp₀, rmTape] at htp_u
      rw [rmRawTape_neg _ _ _ _ _ (u / (K + 4)) (rAddr.val + 1) (by have := rAddr.isLt; omega)] at htp_u
      have hne0 : rAddr.val + 1 ≠ 0 := by omega
      have hleK : rAddr.val + 1 ≤ K := by have := rAddr.isLt; omega
      simp only [hne0, hleK, ↓reduceIte, regAtTrack_succ, decide_eq_true_eq] at htp_u
      have : u = idx_hit := by dsimp only [idx_hit]; rw [hu_eq, htp_u]
      omega
    simp only [hnot_hit, Bool.false_eq_true, ↓reduceIte]
    have hmod_add : (u % (K + 4) + 1) % (K + 4) = (u + 1) % (K + 4) := by simp [Nat.add_mod]
    exact tm_tr_eq (congrArg emb (Fin.ext hmod_add)) rfl rfl
  simp only [zero_add] at hseek
  have hhit_mod : idx_hit % (K + 4) = rAddr.val + 1 := by
    dsimp only [idx_hit]
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := rAddr.isLt; omega)]
  have hhit_tp : tp₀ (negCell idx_hit) = true := by
    dsimp only [tp₀, rmTape, idx_hit]
    rw [rmRawTape_neg _ _ _ _ _ (regs rAddr) (rAddr.val + 1) (by have := rAddr.isLt; omega)]
    have hleK : rAddr.val + 1 ≤ K := by have := rAddr.isLt; omega
    simp [hleK]
  have hstep_hit : M.run 1
      { state := w ⟨idx_hit % (K + 4), Nat.mod_lt _ hS⟩, head := negCell idx_hit, tape := tp₀ } =
      { state := emb ⟨(K + 4) + (rAddr.val + 2), by have := rAddr.isLt; omega⟩,
        head := negCell (idx_hit + 1), tape := tp₀ } := by
    rw [detTM_step_eq]
    dsimp only [w]
    have hr_lt : rAddr.val + 1 < K + 4 := by have := rAddr.isLt; omega
    have he := hemb ⟨idx_hit % (K + 4), by have := Nat.mod_lt idx_hit hS; omega⟩ (tp₀ (negCell idx_hit))
    rw [he]
    dsimp only [primSetMem]
    simp only [hhit_mod, hr_lt, hhit_tp, decide_true, Bool.and_self, ↓reduceIte]
    have htp_same : (fun i : ℤ => if i = negCell idx_hit then true else tp₀ i) = tp₀ := by
      funext i; by_cases hi : i = negCell idx_hit <;> simp [hi, hhit_tp]
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (negCell_sub_one idx_hit) htp_same
  have hd_bound : rAddr.val + 2 + d_to_mem = K + 1 := by
    dsimp only [d_to_mem]; have := rAddr.isLt; omega
  have htomem : ∀ c (hc : c ≤ d_to_mem),
      M.run c { state := emb ⟨(K + 4) + (rAddr.val + 2), by have := rAddr.isLt; omega⟩,
                head := negCell (idx_hit + 1), tape := tp₀ } =
        { state := emb ⟨(K + 4) + (rAddr.val + 2 + c), by omega⟩,
          head := negCell (idx_hit + 1 + c), tape := tp₀ } := by
    intro c
    induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro hc
      rw [detTM_run_add' M c 1, ih (by omega), detTM_step_eq]
      have he := hemb ⟨(K + 4) + (rAddr.val + 2 + c), by omega⟩
        (tp₀ (negCell (idx_hit + 1 + c)))
      rw [he]
      have hnot1 : ¬ ((K + 4) + (rAddr.val + 2 + c) < K + 4) := by omega
      have hlt2 : (K + 4) + (rAddr.val + 2 + c) < 2 * (K + 4) := by omega
      have hltK1 : (K + 4) + (rAddr.val + 2 + c) - (K + 4) < K + 1 := by omega
      dsimp only [primSetMem]
      simp only [hnot1, hlt2, hltK1, ↓reduceIte, tape_noop_write]
      have hhd : negCell (idx_hit + 1 + c) + -1 = negCell (idx_hit + 1 + (c + 1)) := by
        unfold negCell; omega
      exact tm_cfg_eq (congrArg emb (Fin.ext (by dsimp only; omega))) hhd rfl
  have hmem_idx_eq : idx_hit + 1 + d_to_mem = idx_mem := by
    dsimp only [idx_hit, idx_mem, d_to_mem]; have := rAddr.isLt; omega
  have hwrite : M.run 1
      { state := emb ⟨(K + 4) + (K + 1), by omega⟩,
        head := negCell idx_mem, tape := tp₀ } =
      { state := emb ⟨2 * (K + 4) + K, by omega⟩,
        head := negCell (regs rAddr * (K + 4) + K), tape := tp₁ } := by
    rw [detTM_step_eq]
    have he := hemb ⟨(K + 4) + (K + 1), by omega⟩ (tp₀ (negCell idx_mem))
    rw [he]
    have hnot1 : ¬ ((K + 4) + (K + 1) < K + 4) := by omega
    have hlt2 : (K + 4) + (K + 1) < 2 * (K + 4) := by omega
    have hnotK1 : ¬ ((K + 4) + (K + 1) - (K + 4) < K + 1) := by omega
    dsimp only [primSetMem]
    simp only [hnot1, hlt2, hnotK1, ↓reduceIte]
    have hhd : negCell idx_mem + 1 = negCell (regs rAddr * (K + 4) + K) := by
      dsimp only [idx_mem]; unfold negCell; omega
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) hhd
      (rmRawTape_write_mem regs mem (fun _ => false) none pos (regs rAddr) val)
  let g : Fin (K + 4) → Fin M.numStates :=
    fun j => emb ⟨2 * (K + 4) + j.val, by have := j.isLt; omega⟩
  have hhome := goHome_run hS M g (emb (Fin.last (primSetMem rAddr val).numStates))
    (fun j ch => by
      dsimp only [g]
      have he := hemb ⟨2 * (K + 4) + j.val, by have := j.isLt; omega⟩ ch
      rw [he]
      have h1 : ¬ (2 * (K + 4) + j.val < K + 4) := by omega
      have h2 : ¬ (2 * (K + 4) + j.val < 2 * (K + 4)) := by omega
      dsimp only [primSetMem]
      simp only [h1, h2, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · have hsub0 : 2 * (K + 4) + j.val - 2 * (K + 4) = 0 := by omega
        rw [ite_eq_left hsub0, ite_eq_left hj0]
        cases ch
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
        · simp only [↓reduceIte]
          exact tm_tr_eq (congrArg emb (Fin.ext (by simp [Fin.last]))) rfl rfl
      · have hsub_ne : 2 * (K + 4) + j.val - 2 * (K + 4) ≠ 0 := by omega
        rw [ite_eq_right hsub_ne, ite_eq_right hj0]
        exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
    tp₁ (fun slot => rmRawTape_track0 _ _ _ _ _ slot) (regs rAddr * (K + 4) + K)
  have hmod_K : (regs rAddr * (K + 4) + K) % (K + 4) = K := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hg_eq : g ⟨(regs rAddr * (K + 4) + K) % (K + 4), Nat.mod_lt _ hS⟩ =
      emb ⟨2 * (K + 4) + K, by omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only; rw [hmod_K]))
  rw [hg_eq] at hhome
  rw [detTM_run_add' M t1 t2]
  dsimp only [t1, t2]
  rw [detTM_run_add' M (idx_hit + 1 + d_to_mem) 1,
      detTM_run_add' M (idx_hit + 1) d_to_mem,
      detTM_run_add' M idx_hit 1]
  have hinit_cfg : ({ state := emb ⟨0, Nat.zero_lt_succ _⟩, head := -1, tape := tp₀ } : TMConfig M) =
      { state := w ⟨0 % (K + 4), Nat.mod_lt 0 hS⟩, head := negCell 0, tape := tp₀ } := by
    simp [w, negCell_zero]
  rw [hinit_cfg, hseek, hstep_hit, htomem d_to_mem le_rfl]
  have hst_mem : (⟨(K + 4) + (rAddr.val + 2 + d_to_mem), by omega⟩ :
      Fin ((primSetMem rAddr val).numStates + 1)) =
      ⟨(K + 4) + (K + 1), by omega⟩ :=
    Fin.ext (by dsimp only; rw [hd_bound])
  rw [hst_mem, hmem_idx_eq, hwrite, hhome]

/-- Read and branch on `mem[regs rAddr]` (`4 * (K + 4)` states). -/
def primTestMem {K : ℕ} (rAddr : Fin K) : TestTM where
  numStates := 4 * (K + 4)
  hStates := by omega
  delta := fun q ch =>
    if q.val < K + 4 then
      let j := q.val
      if j = rAddr.val + 1 && ch then
        (⟨(K + 4) + (rAddr.val + 2), by omega⟩, ch, -1)
      else
        (⟨(j + 1) % (K + 4),
          by have := Nat.mod_lt (j + 1) (by omega : 0 < K + 4); omega⟩, ch, -1)
    else if q.val < 2 * (K + 4) then
      let j := q.val - (K + 4)
      if j < K + 1 then
        (⟨(K + 4) + (j + 1), by omega⟩, ch, -1)
      else if ch then
        (⟨2 * (K + 4) + K, by omega⟩, ch, 1)
      else
        (⟨3 * (K + 4) + K, by omega⟩, ch, 1)
    else if q.val < 3 * (K + 4) then
      let j := q.val - 2 * (K + 4)
      if j = 0 then
        if ch then (⟨4 * (K + 4), by omega⟩, ch, 0)
        else (⟨2 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨2 * (K + 4) + (j - 1), by omega⟩, ch, 1)
    else
      let j := q.val - 3 * (K + 4)
      if j = 0 then
        if ch then (⟨4 * (K + 4) + 1, by omega⟩, ch, 0)
        else (⟨3 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨3 * (K + 4) + (j - 1), by omega⟩, ch, 1)
  move_bound := fun q ch => by
    dsimp only
    by_cases h1 : q.val < K + 4
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (q.val = rAddr.val + 1 && ch) = true <;> simp [h2]
    · by_cases h2 : q.val < 2 * (K + 4)
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : q.val - (K + 4) < K + 1
        · simp [h3]
        · cases ch <;> simp [h3]
      · by_cases h3 : q.val < 3 * (K + 4)
        · simp only [h1, h2, h3, ↓reduceIte]
          by_cases h4 : q.val - 2 * (K + 4) = 0
          · cases ch <;> simp [h4]
          · simp [h4]
        · simp only [h1, h2, h3, ↓reduceIte]
          by_cases h4 : q.val - 3 * (K + 4) = 0
          · cases ch <;> simp [h4]
          · simp [h4]

@[simp] theorem primTestMem_numStates {K : ℕ} (rAddr : Fin K) :
    (primTestMem rAddr).numStates = 4 * (K + 4) := rfl

theorem primTestMem_runsWithin {K : ℕ} (rAddr : Fin K)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (primTestMem rAddr).RunsWithin (6 * (K + 4) * (regs rAddr + 1))
      (-1) (rmTape regs mem pos) (mem (regs rAddr)) (-1) (rmTape regs mem pos) := by
  have hS : 0 < K + 4 := by omega
  have hNS : (primTestMem rAddr).numStates = 4 * (K + 4) := rfl
  let tp₀ := rmTape regs mem pos
  let idx_hit := regs rAddr * (K + 4) + (rAddr.val + 1)
  let idx_mem := regs rAddr * (K + 4) + (K + 1)
  let d_to_mem := K - 1 - rAddr.val
  let t1 := idx_hit + 1 + d_to_mem + 1
  let t2 := regs rAddr * (K + 4) + K + 1
  have hbound : t1 + t2 ≤ 6 * (K + 4) * (regs rAddr + 1) := by
    have ht1 : t1 ≤ regs rAddr * (K + 4) + (K + 4) := by
      dsimp only [t1, idx_hit, d_to_mem]; have := rAddr.isLt; omega
    dsimp only [t2]; nlinarith
  refine ⟨t1 + t2, hbound, fun M emb hemb => ?_⟩
  let w : Fin (K + 4) → Fin M.numStates :=
    fun j => emb ⟨j.val, by have := j.isLt; omega⟩
  have hseek := seekLeft_run hS M w tp₀ 0 idx_hit fun u hu => by
    simp only [zero_add]
    dsimp only [w]
    have hmod_lt : u % (K + 4) < K + 4 := Nat.mod_lt u hS
    have he := hemb ⟨u % (K + 4), by omega⟩ (tp₀ (negCell u))
    rw [he]
    dsimp only [primTestMem]
    simp only [hmod_lt, ↓reduceIte]
    have hnot_hit : ¬ (u % (K + 4) = rAddr.val + 1 && tp₀ (negCell u)) = true := by
      intro hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hu_eq : u = (u / (K + 4)) * (K + 4) + (rAddr.val + 1) := by
        linarith [Nat.div_add_mod u (K + 4), hcond.1]
      have htp_u : tp₀ (negCell u) = true := hcond.2
      rw [hu_eq] at htp_u
      dsimp only [tp₀, rmTape] at htp_u
      rw [rmRawTape_neg _ _ _ _ _ (u / (K + 4)) (rAddr.val + 1) (by have := rAddr.isLt; omega)] at htp_u
      have hne0 : rAddr.val + 1 ≠ 0 := by omega
      have hleK : rAddr.val + 1 ≤ K := by have := rAddr.isLt; omega
      simp only [hne0, hleK, ↓reduceIte, regAtTrack_succ, decide_eq_true_eq] at htp_u
      have : u = idx_hit := by dsimp only [idx_hit]; rw [hu_eq, htp_u]
      omega
    simp only [hnot_hit, Bool.false_eq_true, ↓reduceIte]
    have hmod_add : (u % (K + 4) + 1) % (K + 4) = (u + 1) % (K + 4) := by simp [Nat.add_mod]
    exact tm_tr_eq (congrArg emb (Fin.ext hmod_add)) rfl rfl
  simp only [zero_add] at hseek
  have hhit_mod : idx_hit % (K + 4) = rAddr.val + 1 := by
    dsimp only [idx_hit]
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := rAddr.isLt; omega)]
  have hhit_tp : tp₀ (negCell idx_hit) = true := by
    dsimp only [tp₀, rmTape, idx_hit]
    rw [rmRawTape_neg _ _ _ _ _ (regs rAddr) (rAddr.val + 1) (by have := rAddr.isLt; omega)]
    have hleK : rAddr.val + 1 ≤ K := by have := rAddr.isLt; omega
    simp [hleK]
  have hstep_hit : M.run 1
      { state := w ⟨idx_hit % (K + 4), Nat.mod_lt _ hS⟩, head := negCell idx_hit, tape := tp₀ } =
      { state := emb ⟨(K + 4) + (rAddr.val + 2), by have := rAddr.isLt; omega⟩,
        head := negCell (idx_hit + 1), tape := tp₀ } := by
    rw [detTM_step_eq]
    dsimp only [w]
    have hr_lt : rAddr.val + 1 < K + 4 := by have := rAddr.isLt; omega
    have he := hemb ⟨idx_hit % (K + 4), by have := Nat.mod_lt idx_hit hS; omega⟩ (tp₀ (negCell idx_hit))
    rw [he]
    dsimp only [primTestMem]
    simp only [hhit_mod, hr_lt, hhit_tp, decide_true, Bool.and_self, ↓reduceIte]
    have htp_same : (fun i : ℤ => if i = negCell idx_hit then true else tp₀ i) = tp₀ := by
      funext i; by_cases hi : i = negCell idx_hit <;> simp [hi, hhit_tp]
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (negCell_sub_one idx_hit) htp_same
  have hd_bound : rAddr.val + 2 + d_to_mem = K + 1 := by
    dsimp only [d_to_mem]; have := rAddr.isLt; omega
  have htomem : ∀ c (hc : c ≤ d_to_mem),
      M.run c { state := emb ⟨(K + 4) + (rAddr.val + 2), by have := rAddr.isLt; omega⟩,
                head := negCell (idx_hit + 1), tape := tp₀ } =
        { state := emb ⟨(K + 4) + (rAddr.val + 2 + c), by omega⟩,
          head := negCell (idx_hit + 1 + c), tape := tp₀ } := by
    intro c
    induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro hc
      rw [detTM_run_add' M c 1, ih (by omega), detTM_step_eq]
      have he := hemb ⟨(K + 4) + (rAddr.val + 2 + c), by omega⟩
        (tp₀ (negCell (idx_hit + 1 + c)))
      rw [he]
      have hnot1 : ¬ ((K + 4) + (rAddr.val + 2 + c) < K + 4) := by omega
      have hlt2 : (K + 4) + (rAddr.val + 2 + c) < 2 * (K + 4) := by omega
      have hltK1 : (K + 4) + (rAddr.val + 2 + c) - (K + 4) < K + 1 := by omega
      dsimp only [primTestMem]
      simp only [hnot1, hlt2, hltK1, ↓reduceIte, tape_noop_write]
      have hhd : negCell (idx_hit + 1 + c) + -1 = negCell (idx_hit + 1 + (c + 1)) := by
        unfold negCell; omega
      exact tm_cfg_eq (congrArg emb (Fin.ext (by dsimp only; omega))) hhd rfl
  have hmem_idx_eq : idx_hit + 1 + d_to_mem = idx_mem := by
    dsimp only [idx_hit, idx_mem, d_to_mem]; have := rAddr.isLt; omega
  have htp_mem : tp₀ (negCell idx_mem) = mem (regs rAddr) := by
    dsimp only [tp₀, rmTape, idx_mem]
    rw [rmRawTape_neg _ _ _ _ _ (regs rAddr) (K + 1) (by omega)]
    have hnotle : ¬ (K + 1 ≤ K) := by omega
    simp [hnotle]
  have hmod_K : (regs rAddr * (K + 4) + K) % (K + 4) = K := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hinit_cfg : ({ state := emb ⟨0, by omega⟩, head := -1, tape := tp₀ } : TMConfig M) =
      { state := w ⟨0 % (K + 4), Nat.mod_lt 0 hS⟩, head := negCell 0, tape := tp₀ } := by
    simp [w, negCell_zero]
  have hst_mem : (⟨(K + 4) + (rAddr.val + 2 + d_to_mem), by omega⟩ :
      Fin ((primTestMem rAddr).numStates + 2)) =
      ⟨(K + 4) + (K + 1), by omega⟩ :=
    Fin.ext (by dsimp only; rw [hd_bound])
  cases hmv : mem (regs rAddr)
  · have hread : M.run 1
        { state := emb ⟨(K + 4) + (K + 1), by omega⟩, head := negCell idx_mem, tape := tp₀ } =
        { state := emb ⟨3 * (K + 4) + K, by omega⟩,
          head := negCell (regs rAddr * (K + 4) + K), tape := tp₀ } := by
      rw [detTM_step_eq]
      have he := hemb ⟨(K + 4) + (K + 1), by omega⟩ (tp₀ (negCell idx_mem))
      rw [he]
      have hnot1 : ¬ ((K + 4) + (K + 1) < K + 4) := by omega
      have hlt2 : (K + 4) + (K + 1) < 2 * (K + 4) := by omega
      have hnotK1 : ¬ ((K + 4) + (K + 1) - (K + 4) < K + 1) := by omega
      dsimp only [primTestMem]
      simp only [hnot1, hlt2, hnotK1, htp_mem, hmv, Bool.false_eq_true, ↓reduceIte]
      have hhd : negCell idx_mem + 1 = negCell (regs rAddr * (K + 4) + K) := by
        dsimp only [idx_mem]; unfold negCell; omega
      have htp_same : (fun i : ℤ => if i = negCell idx_mem then false else tp₀ i) = tp₀ := by
        funext i; by_cases hi : i = negCell idx_mem <;> simp [hi, htp_mem, hmv]
      rw [hhd, htp_same]
    let g : Fin (K + 4) → Fin M.numStates :=
      fun j => emb ⟨3 * (K + 4) + j.val, by have := j.isLt; omega⟩
    have hhome := goHome_run hS M g (emb ((primTestMem rAddr).exitFin false))
      (fun j ch => by
        dsimp only [g]
        have he := hemb ⟨3 * (K + 4) + j.val, by have := j.isLt; omega⟩ ch
        rw [he]
        have h1 : ¬ (3 * (K + 4) + j.val < K + 4) := by omega
        have h2 : ¬ (3 * (K + 4) + j.val < 2 * (K + 4)) := by omega
        have h3 : ¬ (3 * (K + 4) + j.val < 3 * (K + 4)) := by omega
        dsimp only [primTestMem]
        simp only [h1, h2, h3, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hsub0 : 3 * (K + 4) + j.val - 3 * (K + 4) = 0 := by omega
          rw [ite_eq_left hsub0, ite_eq_left hj0]
          cases ch
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
          · simp only [↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by simp [TestTM.exitFin]))) rfl rfl
        · have hsub_ne : 3 * (K + 4) + j.val - 3 * (K + 4) ≠ 0 := by omega
          rw [ite_eq_right hsub_ne, ite_eq_right hj0]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
      tp₀ (fun slot => rmRawTape_track0 _ _ _ _ _ slot) (regs rAddr * (K + 4) + K)
    have hg_eq : g ⟨(regs rAddr * (K + 4) + K) % (K + 4), Nat.mod_lt _ hS⟩ =
        emb ⟨3 * (K + 4) + K, by omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only; rw [hmod_K]))
    rw [hg_eq] at hhome
    rw [detTM_run_add' M t1 t2]
    dsimp only [t1, t2]
    rw [detTM_run_add' M (idx_hit + 1 + d_to_mem) 1,
        detTM_run_add' M (idx_hit + 1) d_to_mem,
        detTM_run_add' M idx_hit 1,
        hinit_cfg, hseek, hstep_hit, htomem d_to_mem le_rfl, hst_mem, hmem_idx_eq, hread, hhome]
  · have hread : M.run 1
        { state := emb ⟨(K + 4) + (K + 1), by omega⟩, head := negCell idx_mem, tape := tp₀ } =
        { state := emb ⟨2 * (K + 4) + K, by omega⟩,
          head := negCell (regs rAddr * (K + 4) + K), tape := tp₀ } := by
      rw [detTM_step_eq]
      have he := hemb ⟨(K + 4) + (K + 1), by omega⟩ (tp₀ (negCell idx_mem))
      rw [he]
      have hnot1 : ¬ ((K + 4) + (K + 1) < K + 4) := by omega
      have hlt2 : (K + 4) + (K + 1) < 2 * (K + 4) := by omega
      have hnotK1 : ¬ ((K + 4) + (K + 1) - (K + 4) < K + 1) := by omega
      dsimp only [primTestMem]
      simp only [hnot1, hlt2, hnotK1, htp_mem, hmv, ↓reduceIte]
      have hhd : negCell idx_mem + 1 = negCell (regs rAddr * (K + 4) + K) := by
        dsimp only [idx_mem]; unfold negCell; omega
      have htp_same : (fun i : ℤ => if i = negCell idx_mem then true else tp₀ i) = tp₀ := by
        funext i; by_cases hi : i = negCell idx_mem <;> simp [hi, htp_mem, hmv]
      rw [hhd, htp_same]
    let g : Fin (K + 4) → Fin M.numStates :=
      fun j => emb ⟨2 * (K + 4) + j.val, by have := j.isLt; omega⟩
    have hhome := goHome_run hS M g (emb ((primTestMem rAddr).exitFin true))
      (fun j ch => by
        dsimp only [g]
        have he := hemb ⟨2 * (K + 4) + j.val, by have := j.isLt; omega⟩ ch
        rw [he]
        have h1 : ¬ (2 * (K + 4) + j.val < K + 4) := by omega
        have h2 : ¬ (2 * (K + 4) + j.val < 2 * (K + 4)) := by omega
        have h3 : 2 * (K + 4) + j.val < 3 * (K + 4) := by omega
        dsimp only [primTestMem]
        simp only [h1, h2, h3, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hsub0 : 2 * (K + 4) + j.val - 2 * (K + 4) = 0 := by omega
          rw [ite_eq_left hsub0, ite_eq_left hj0]
          cases ch
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
          · simp only [↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by simp [TestTM.exitFin]))) rfl rfl
        · have hsub_ne : 2 * (K + 4) + j.val - 2 * (K + 4) ≠ 0 := by omega
          rw [ite_eq_right hsub_ne, ite_eq_right hj0]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
      tp₀ (fun slot => rmRawTape_track0 _ _ _ _ _ slot) (regs rAddr * (K + 4) + K)
    have hg_eq : g ⟨(regs rAddr * (K + 4) + K) % (K + 4), Nat.mod_lt _ hS⟩ =
        emb ⟨2 * (K + 4) + K, by omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only; rw [hmod_K]))
    rw [hg_eq] at hhome
    rw [detTM_run_add' M t1 t2]
    dsimp only [t1, t2]
    rw [detTM_run_add' M (idx_hit + 1 + d_to_mem) 1,
        detTM_run_add' M (idx_hit + 1) d_to_mem,
        detTM_run_add' M idx_hit 1,
        hinit_cfg, hseek, hstep_hit, htomem d_to_mem le_rfl, hst_mem, hmem_idx_eq, hread, hhome]

/-! ## Section 1D: Trace Confinement, `primTestInput`, Reversible `walkAccept`, & Register Macros -/

/-- Canonical absorbing-exit `DetTM` wrapper for a `SubTM`. -/
def SubTM.toHaltingDetTM (S : SubTM) : DetTM where
  numStates := S.numStates + 1
  hStates := Nat.zero_lt_succ _
  startState := ⟨0, Nat.zero_lt_succ _⟩
  acceptState := Fin.last S.numStates
  delta := fun q b =>
    if h : q.val < S.numStates then
      S.delta ⟨q.val, h⟩ b
    else
      (q, b, 0)
  move_bound := fun q b => by
    by_cases h : q.val < S.numStates
    · simp only [h, ↓reduceDIte]; exact S.move_bound ⟨q.val, h⟩ b
    · simp only [h, ↓reduceDIte]; omega

/-- Universal trace-confinement theorem for `SubTM.RunsWithin`: instantiating `RunsIn` on
`S.toHaltingDetTM` proves there is a first-arrival time `t₀ ≤ B` during which every intermediate
step `u < t₀` visits strictly internal states `emb ⟨q.val, _⟩` (`q : Fin S.numStates`). -/
theorem SubTM.runsWithin_trace {S : SubTM} {B : ℕ} {h₀ h₁ : ℤ} {tp₀ tp₁ : ℤ → Bool}
    (hr : S.RunsWithin B h₀ tp₀ h₁ tp₁)
    (M : DetTM) (emb : Fin (S.numStates + 1) → Fin M.numStates)
    (hemb : ∀ (q : Fin S.numStates) (b : Bool),
      M.delta (emb ⟨q.val, by omega⟩) b = (emb (S.delta q b).1, (S.delta q b).2.1, (S.delta q b).2.2)) :
    ∃ t₀ ≤ B,
      (0 < S.numStates → 0 < t₀) ∧
      M.run t₀ { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := h₀, tape := tp₀ } =
        { state := emb (Fin.last S.numStates), head := h₁, tape := tp₁ } ∧
      ∀ u < t₀, ∃ q : Fin S.numStates,
        (M.run u { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := h₀, tape := tp₀ }).state =
          emb ⟨q.val, by omega⟩ := by
  classical
  obtain ⟨t, ht, hrun⟩ := hr
  let W := S.toHaltingDetTM
  let cfg₀ : TMConfig W := { state := ⟨0, Nat.zero_lt_succ _⟩, head := h₀, tape := tp₀ }
  have hW_t : W.run t cfg₀ = { state := Fin.last S.numStates, head := h₁, tape := tp₁ } := by
    refine hrun W id fun q b => ?_
    dsimp only [W, SubTM.toHaltingDetTM, id]
    simp only [q.isLt, ↓reduceDIte]
  have hex : ∃ u, (W.run u cfg₀).state = Fin.last S.numStates := ⟨t, by rw [hW_t]⟩
  let t₀ := Nat.find hex
  have ht₀_spec : (W.run t₀ cfg₀).state = Fin.last S.numStates := Nat.find_spec hex
  have ht₀_le_t : t₀ ≤ t := Nat.find_le (by rw [hW_t])
  have habsorb : ∀ (k : ℕ) (h : ℤ) (tp : ℤ → Bool),
      W.run k { state := Fin.last S.numStates, head := h, tape := tp } =
        { state := Fin.last S.numStates, head := h, tape := tp } := by
    intro k h tp
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [DetTM.run, ih]
      dsimp only [DetTM.step, W, SubTM.toHaltingDetTM]
      have hnot : ¬ ((Fin.last S.numStates).val < S.numStates) := by simp [Fin.last]
      simp only [hnot, ↓reduceDIte, add_zero, tape_noop_write]
  have hW_t₀ : W.run t₀ cfg₀ = { state := Fin.last S.numStates, head := h₁, tape := tp₁ } := by
    have hsplit : t = t₀ + (t - t₀) := by omega
    rw [hsplit, detTM_run_add'] at hW_t
    have hcfg_eq : W.run t₀ cfg₀ =
        { state := Fin.last S.numStates, head := (W.run t₀ cfg₀).head, tape := (W.run t₀ cfg₀).tape } := by
      cases hc : W.run t₀ cfg₀
      rw [hc] at ht₀_spec; dsimp only at ht₀_spec ⊢; subst ht₀_spec; rfl
    rw [hcfg_eq, habsorb] at hW_t
    rw [hcfg_eq, hW_t]
  have hlt_before : ∀ u < t₀, ((W.run u cfg₀).state).val < S.numStates := by
    intro u hu
    have hne : (W.run u cfg₀).state ≠ Fin.last S.numStates := Nat.find_min hex hu
    have hlt1 : ((W.run u cfg₀).state).val < S.numStates + 1 := (W.run u cfg₀).state.isLt
    by_contra hge
    apply hne
    exact Fin.ext (by simp only [Fin.last]; omega)
  have hW_step : ∀ (c : TMConfig W) (hlt : c.state.val < S.numStates),
      W.step c =
        { state := (S.delta ⟨c.state.val, hlt⟩ (c.tape c.head)).1,
          head := c.head + (S.delta ⟨c.state.val, hlt⟩ (c.tape c.head)).2.2,
          tape := fun i =>
            if i = c.head then (S.delta ⟨c.state.val, hlt⟩ (c.tape c.head)).2.1 else c.tape i } := by
    intro c hlt
    dsimp only [DetTM.step, W, SubTM.toHaltingDetTM]
    simp only [hlt, ↓reduceDIte]
  have hsim : ∀ u ≤ t₀,
      M.run u { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := h₀, tape := tp₀ } =
        { state := emb (W.run u cfg₀).state, head := (W.run u cfg₀).head, tape := (W.run u cfg₀).tape } := by
    intro u
    induction u with
    | zero => intro _; rfl
    | succ u ih =>
      intro hu
      have hlt_u : ((W.run u cfg₀).state).val < S.numStates := hlt_before u (by omega)
      rw [detTM_run_add' M u 1, ih (by omega), detTM_step_eq]
      have hWu : W.run (u + 1) cfg₀ = W.step (W.run u cfg₀) := rfl
      rw [hWu, hW_step (W.run u cfg₀) hlt_u]
      have he := hemb ⟨((W.run u cfg₀).state).val, hlt_u⟩ ((W.run u cfg₀).tape (W.run u cfg₀).head)
      have hst_eq : (⟨((W.run u cfg₀).state).val, by omega⟩ : Fin (S.numStates + 1)) =
          (W.run u cfg₀).state := Fin.ext rfl
      rw [hst_eq] at he
      rw [he]
  refine ⟨t₀, le_trans ht₀_le_t ht, ?_, ?_, ?_⟩
  · intro hpos
    by_contra h0
    have ht0 : t₀ = 0 := by omega
    rw [ht0] at ht₀_spec
    have hval : ((W.run 0 cfg₀).state).val = (Fin.last S.numStates).val :=
      congrArg Fin.val ht₀_spec
    dsimp only [DetTM.run, cfg₀, Fin.last] at hval
    omega
  · rw [hsim t₀ le_rfl, hW_t₀]
  · intro u hu
    rw [hsim u (by omega)]
    refine ⟨⟨((W.run u cfg₀).state).val, hlt_before u hu⟩, ?_⟩
    exact congrArg emb (Fin.ext rfl)

/-- Universal trace-confinement theorem for `TestTM.RunsWithin`. -/
theorem TestTM.runsWithin_trace {T : TestTM} {B : ℕ} {res : Bool} {h₀ h₁ : ℤ} {tp₀ tp₁ : ℤ → Bool}
    (hr : T.RunsWithin B h₀ tp₀ res h₁ tp₁)
    (M : DetTM) (emb : Fin (T.numStates + 2) → Fin M.numStates)
    (hemb : ∀ (q : Fin T.numStates) (b : Bool),
      M.delta (emb ⟨q.val, by omega⟩) b = (emb (T.delta q b).1, (T.delta q b).2.1, (T.delta q b).2.2)) :
    ∃ t₀ ≤ B,
      0 < t₀ ∧
      M.run t₀ { state := emb ⟨0, by omega⟩, head := h₀, tape := tp₀ } =
        { state := emb (T.exitFin res), head := h₁, tape := tp₁ } ∧
      ∀ u < t₀, ∃ q : Fin T.numStates,
        (M.run u { state := emb ⟨0, by omega⟩, head := h₀, tape := tp₀ }).state =
          emb ⟨q.val, by omega⟩ := by
  classical
  obtain ⟨t, ht, hrun⟩ := hr
  let W := T.toHaltingDetTM
  let cfg₀ : TMConfig W := { state := ⟨0, W.hStates⟩, head := h₀, tape := tp₀ }
  have hW_t : W.run t cfg₀ = { state := T.exitFin res, head := h₁, tape := tp₁ } := by
    refine hrun W id fun q b => ?_
    dsimp only [W, TestTM.toHaltingDetTM, id]
    simp only [q.isLt, ↓reduceDIte]
  have hex : ∃ u, ¬ (((W.run u cfg₀).state).val < T.numStates) := ⟨t, by
    rw [hW_t]; dsimp only [TestTM.exitFin]; cases res <;> simp⟩
  let t₀ := Nat.find hex
  have ht₀_spec : ¬ (((W.run t₀ cfg₀).state).val < T.numStates) := Nat.find_spec hex
  have ht₀_le_t : t₀ ≤ t := Nat.find_le (by
    rw [hW_t]; dsimp only [TestTM.exitFin]; cases res <;> simp)
  have habsorb : ∀ (k : ℕ) (q : Fin W.numStates), ¬ (q.val < T.numStates) →
      ∀ (h : ℤ) (tp : ℤ → Bool),
      W.run k { state := q, head := h, tape := tp } = { state := q, head := h, tape := tp } := by
    intro k q hq h tp
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [DetTM.run, ih]
      dsimp only [DetTM.step, W, TestTM.toHaltingDetTM]
      simp only [hq, ↓reduceDIte, add_zero, tape_noop_write]
  have hW_t₀ : W.run t₀ cfg₀ = { state := T.exitFin res, head := h₁, tape := tp₁ } := by
    have hsplit : t = t₀ + (t - t₀) := by omega
    rw [hsplit, detTM_run_add'] at hW_t
    have hcfg_eq : W.run t₀ cfg₀ =
        { state := (W.run t₀ cfg₀).state, head := (W.run t₀ cfg₀).head, tape := (W.run t₀ cfg₀).tape } := by
      cases W.run t₀ cfg₀; rfl
    rw [hcfg_eq, habsorb (t - t₀) (W.run t₀ cfg₀).state ht₀_spec] at hW_t
    exact hcfg_eq.trans hW_t
  have hlt_before : ∀ u < t₀, ((W.run u cfg₀).state).val < T.numStates := by
    intro u hu
    have h := Nat.find_min hex hu
    omega
  have hW_step : ∀ (c : TMConfig W) (hlt : c.state.val < T.numStates),
      W.step c =
        { state := (T.delta ⟨c.state.val, hlt⟩ (c.tape c.head)).1,
          head := c.head + (T.delta ⟨c.state.val, hlt⟩ (c.tape c.head)).2.2,
          tape := fun i =>
            if i = c.head then (T.delta ⟨c.state.val, hlt⟩ (c.tape c.head)).2.1 else c.tape i } := by
    intro c hlt
    dsimp only [DetTM.step, W, TestTM.toHaltingDetTM]
    simp only [hlt, ↓reduceDIte]
  have hsim : ∀ u ≤ t₀,
      M.run u { state := emb ⟨0, by omega⟩, head := h₀, tape := tp₀ } =
        { state := emb (W.run u cfg₀).state, head := (W.run u cfg₀).head, tape := (W.run u cfg₀).tape } := by
    intro u
    induction u with
    | zero => intro _; exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) rfl rfl
    | succ u ih =>
      intro hu
      have hlt_u : ((W.run u cfg₀).state).val < T.numStates := hlt_before u (by omega)
      rw [detTM_run_add' M u 1, ih (by omega), detTM_step_eq]
      have hWu : W.run (u + 1) cfg₀ = W.step (W.run u cfg₀) := rfl
      rw [hWu, hW_step (W.run u cfg₀) hlt_u]
      have he := hemb ⟨((W.run u cfg₀).state).val, hlt_u⟩ ((W.run u cfg₀).tape (W.run u cfg₀).head)
      have hst_eq : (⟨((W.run u cfg₀).state).val, by omega⟩ : Fin (T.numStates + 2)) =
          (W.run u cfg₀).state := Fin.ext rfl
      rw [hst_eq] at he
      rw [he]
  refine ⟨t₀, le_trans ht₀_le_t ht, ?_, ?_, ?_⟩
  · by_contra h0
    have ht0 : t₀ = 0 := by omega
    rw [ht0] at ht₀_spec
    have h0_lt : ((W.run 0 cfg₀).state).val < T.numStates := by
      dsimp only [DetTM.run, cfg₀]; exact T.hStates
    exact ht₀_spec h0_lt
  · rw [hsim t₀ le_rfl, hW_t₀]
  · intro u hu
    rw [hsim u (by omega)]
    refine ⟨⟨((W.run u cfg₀).state).val, hlt_before u hu⟩, ?_⟩
    exact congrArg emb (Fin.ext rfl)

/-! ### `TestTM.andThen`, `TestTM.cleanup`, and `TestTM.onTrue` Combinators -/

def andThenMapT (nT nRt nRf u : ℕ) : ℕ :=
  if u < nT then u
  else if u = nT then (if 0 < nRt then nT else nT + nRt + nRf)
  else (if 0 < nRf then nT + nRt else nT + nRt + nRf + 1)

theorem andThenMapT_lt (nT nRt nRf u : ℕ) (_ : u < nT + 2) :
    andThenMapT nT nRt nRf u < nT + nRt + nRf + 2 := by
  unfold andThenMapT; split_ifs <;> omega

def andThenMapRt (nT nRt nRf u : ℕ) : ℕ :=
  if u < nRt then nT + u else nT + nRt + nRf

theorem andThenMapRt_lt (nT nRt nRf u : ℕ) (_ : u < nRt + 1) :
    andThenMapRt nT nRt nRf u < nT + nRt + nRf + 2 := by
  unfold andThenMapRt; split_ifs <;> omega

def andThenMapRf (nT nRt nRf u : ℕ) : ℕ :=
  if u < nRf then nT + nRt + u else nT + nRt + nRf + 1

theorem andThenMapRf_lt (nT nRt nRf u : ℕ) (_ : u < nRf + 1) :
    andThenMapRf nT nRt nRf u < nT + nRt + nRf + 2 := by
  unfold andThenMapRf; split_ifs <;> omega

/-- Run `T : TestTM`, then run `Rt` on `true` (exiting `true`) or `Rf` on `false` (exiting `false`). -/
def TestTM.andThen (T : TestTM) (Rt Rf : SubTM) : TestTM where
  numStates := T.numStates + Rt.numStates + Rf.numStates
  hStates := by have := T.hStates; omega
  delta := fun q b =>
    if h1 : q.val < T.numStates then
      let tr := T.delta ⟨q.val, h1⟩ b
      (⟨andThenMapT T.numStates Rt.numStates Rf.numStates tr.1.val,
        andThenMapT_lt _ _ _ _ tr.1.isLt⟩, tr.2.1, tr.2.2)
    else if h2 : q.val < T.numStates + Rt.numStates then
      let tr := Rt.delta ⟨q.val - T.numStates, by omega⟩ b
      (⟨andThenMapRt T.numStates Rt.numStates Rf.numStates tr.1.val,
        andThenMapRt_lt _ _ _ _ tr.1.isLt⟩, tr.2.1, tr.2.2)
    else
      let tr := Rf.delta ⟨q.val - (T.numStates + Rt.numStates), by omega⟩ b
      (⟨andThenMapRf T.numStates Rt.numStates Rf.numStates tr.1.val,
        andThenMapRf_lt _ _ _ _ tr.1.isLt⟩, tr.2.1, tr.2.2)
  move_bound := fun q b => by
    by_cases h1 : q.val < T.numStates
    · simp only [h1, ↓reduceDIte]; exact T.move_bound ⟨q.val, h1⟩ b
    · by_cases h2 : q.val < T.numStates + Rt.numStates
      · simp only [h1, h2, ↓reduceDIte]; exact Rt.move_bound ⟨q.val - T.numStates, by omega⟩ b
      · simp only [h1, h2, ↓reduceDIte]
        exact Rf.move_bound ⟨q.val - (T.numStates + Rt.numStates), by omega⟩ b

@[simp] theorem TestTM.andThen_numStates (T : TestTM) (Rt Rf : SubTM) :
    (T.andThen Rt Rf).numStates = T.numStates + Rt.numStates + Rf.numStates := rfl

theorem TestTM.andThen_runsIn_true {T : TestTM} {Rt Rf : SubTM} {t₁ t₂ : ℕ}
    {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (hT : T.RunsIn t₁ h₀ tp₀ true h₁ tp₁) (hRt : Rt.RunsIn t₂ h₁ tp₁ h₂ tp₂) :
    (T.andThen Rt Rf).RunsIn (t₁ + t₂) h₀ tp₀ true h₂ tp₂ := by
  intro M emb hemb
  let embT : Fin (T.numStates + 2) → Fin M.numStates := fun i =>
    emb ⟨andThenMapT T.numStates Rt.numStates Rf.numStates i.val, andThenMapT_lt _ _ _ _ i.isLt⟩
  let embRt : Fin (Rt.numStates + 1) → Fin M.numStates := fun i =>
    emb ⟨andThenMapRt T.numStates Rt.numStates Rf.numStates i.val, andThenMapRt_lt _ _ _ _ i.isLt⟩
  have h1 := hT M embT fun q b => by
    have hq := q.isLt
    have he := hemb ⟨q.val, by dsimp only [TestTM.andThen]; omega⟩ b
    have hlhs : embT ⟨q.val, by omega⟩ =
        emb ⟨q.val, by dsimp only [TestTM.andThen]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [andThenMapT]; rw [ite_eq_left hq]))
    rw [hlhs, he]
    dsimp only [TestTM.andThen]; simp only [hq, ↓reduceDIte]
    exact tm_tr_eq rfl rfl rfl
  have h2 := hRt M embRt fun q b => by
    have hq := q.isLt
    have hnot1 : ¬ (T.numStates + q.val < T.numStates) := by omega
    have hlt2 : T.numStates + q.val < T.numStates + Rt.numStates := by omega
    have he := hemb ⟨T.numStates + q.val, by dsimp only [TestTM.andThen]; omega⟩ b
    have hlhs : embRt ⟨q.val, by omega⟩ =
        emb ⟨T.numStates + q.val, by dsimp only [TestTM.andThen]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [andThenMapRt]; rw [ite_eq_left hq]))
    rw [hlhs, he]
    dsimp only [TestTM.andThen]; simp only [hnot1, hlt2, ↓reduceDIte]
    have hq_eq : (⟨T.numStates + q.val - T.numStates, by omega⟩ : Fin Rt.numStates) = q :=
      Fin.ext (by dsimp only; omega)
    refine tm_tr_eq (congrArg emb (Fin.ext ?_)) ?_ ?_
    · change andThenMapRt _ _ _ (Rt.delta _ b).1.val = andThenMapRt _ _ _ (Rt.delta q b).1.val
      rw [hq_eq]
    · rw [hq_eq]
    · rw [hq_eq]
  rw [detTM_run_add']
  have hstart : emb ⟨0, by omega⟩ = embT ⟨0, by omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only [andThenMapT]; rw [ite_eq_left T.hStates]))
  have hmid : embT (T.exitFin true) = embRt ⟨0, Nat.zero_lt_succ _⟩ := by
    apply congrArg emb; apply Fin.ext
    dsimp only [TestTM.exitFin, andThenMapT, andThenMapRt]
    simp
  have hend : embRt (Fin.last Rt.numStates) = emb ((T.andThen Rt Rf).exitFin true) :=
    congrArg emb (Fin.ext (by dsimp only [andThenMapRt, Fin.last, TestTM.exitFin]; simp))
  rw [hstart, h1, hmid, h2, hend]

theorem TestTM.andThen_runsIn_false {T : TestTM} {Rt Rf : SubTM} {t₁ t₂ : ℕ}
    {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (hT : T.RunsIn t₁ h₀ tp₀ false h₁ tp₁) (hRf : Rf.RunsIn t₂ h₁ tp₁ h₂ tp₂) :
    (T.andThen Rt Rf).RunsIn (t₁ + t₂) h₀ tp₀ false h₂ tp₂ := by
  intro M emb hemb
  let embT : Fin (T.numStates + 2) → Fin M.numStates := fun i =>
    emb ⟨andThenMapT T.numStates Rt.numStates Rf.numStates i.val, andThenMapT_lt _ _ _ _ i.isLt⟩
  let embRf : Fin (Rf.numStates + 1) → Fin M.numStates := fun i =>
    emb ⟨andThenMapRf T.numStates Rt.numStates Rf.numStates i.val, andThenMapRf_lt _ _ _ _ i.isLt⟩
  have h1 := hT M embT fun q b => by
    have hq := q.isLt
    have he := hemb ⟨q.val, by dsimp only [TestTM.andThen]; omega⟩ b
    have hlhs : embT ⟨q.val, by omega⟩ =
        emb ⟨q.val, by dsimp only [TestTM.andThen]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [andThenMapT]; rw [ite_eq_left hq]))
    rw [hlhs, he]
    dsimp only [TestTM.andThen]; simp only [hq, ↓reduceDIte]
    exact tm_tr_eq rfl rfl rfl
  have h2 := hRf M embRf fun q b => by
    have hq := q.isLt
    have hnot1 : ¬ (T.numStates + Rt.numStates + q.val < T.numStates) := by omega
    have hnot2 : ¬ (T.numStates + Rt.numStates + q.val < T.numStates + Rt.numStates) := by omega
    have he := hemb ⟨T.numStates + Rt.numStates + q.val, by dsimp only [TestTM.andThen]; omega⟩ b
    have hlhs : embRf ⟨q.val, by omega⟩ =
        emb ⟨T.numStates + Rt.numStates + q.val, by dsimp only [TestTM.andThen]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [andThenMapRf]; rw [ite_eq_left hq]))
    rw [hlhs, he]
    dsimp only [TestTM.andThen]; simp only [hnot1, hnot2, ↓reduceDIte]
    have hq_eq : (⟨T.numStates + Rt.numStates + q.val - (T.numStates + Rt.numStates), by omega⟩ :
        Fin Rf.numStates) = q := Fin.ext (by dsimp only; omega)
    refine tm_tr_eq (congrArg emb (Fin.ext ?_)) ?_ ?_
    · change andThenMapRf _ _ _ (Rf.delta _ b).1.val = andThenMapRf _ _ _ (Rf.delta q b).1.val
      rw [hq_eq]
    · rw [hq_eq]
    · rw [hq_eq]
  rw [detTM_run_add']
  have hstart : emb ⟨0, by omega⟩ = embT ⟨0, by omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only [andThenMapT]; rw [ite_eq_left T.hStates]))
  have hmid : embT (T.exitFin false) = embRf ⟨0, Nat.zero_lt_succ _⟩ := by
    apply congrArg emb; apply Fin.ext
    dsimp only [TestTM.exitFin, andThenMapT, andThenMapRf]
    simp
  have hend : embRf (Fin.last Rf.numStates) = emb ((T.andThen Rt Rf).exitFin false) :=
    congrArg emb (Fin.ext (by dsimp only [andThenMapRf, Fin.last, TestTM.exitFin]; simp))
  rw [hstart, h1, hmid, h2, hend]

theorem TestTM.andThen_runsWithin_true {T : TestTM} {Rt Rf : SubTM} {B₁ B₂ : ℕ}
    {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (hT : T.RunsWithin B₁ h₀ tp₀ true h₁ tp₁) (hRt : Rt.RunsWithin B₂ h₁ tp₁ h₂ tp₂) :
    (T.andThen Rt Rf).RunsWithin (B₁ + B₂) h₀ tp₀ true h₂ tp₂ := by
  obtain ⟨t₁, ht₁, r₁⟩ := hT; obtain ⟨t₂, ht₂, r₂⟩ := hRt
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, TestTM.andThen_runsIn_true r₁ r₂⟩

theorem TestTM.andThen_runsWithin_false {T : TestTM} {Rt Rf : SubTM} {B₁ B₂ : ℕ}
    {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (hT : T.RunsWithin B₁ h₀ tp₀ false h₁ tp₁) (hRf : Rf.RunsWithin B₂ h₁ tp₁ h₂ tp₂) :
    (T.andThen Rt Rf).RunsWithin (B₁ + B₂) h₀ tp₀ false h₂ tp₂ := by
  obtain ⟨t₁, ht₁, r₁⟩ := hT; obtain ⟨t₂, ht₂, r₂⟩ := hRf
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, TestTM.andThen_runsIn_false r₁ r₂⟩

/-- Run cleanup `SubTM` `R` after `T` on both `true` and `false` exits, preserving `T`'s outcome. -/
def TestTM.cleanup (T : TestTM) (R : SubTM) : TestTM :=
  T.andThen R R

theorem TestTM.cleanup_runsWithin {T : TestTM} {R : SubTM} {B₁ B₂ : ℕ} {res : Bool}
    {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (hT : T.RunsWithin B₁ h₀ tp₀ res h₁ tp₁) (hR : R.RunsWithin B₂ h₁ tp₁ h₂ tp₂) :
    (T.cleanup R).RunsWithin (B₁ + B₂) h₀ tp₀ res h₂ tp₂ := by
  cases res
  · exact TestTM.andThen_runsWithin_false hT hR
  · exact TestTM.andThen_runsWithin_true hT hR

/-- Logical conjunction `T₁ && T₂` (`if T₁ then T₂ else false`) via `andThen`? Even simpler:
run `R` only on the `true` exit of `T`. -/
def TestTM.onTrue (T : TestTM) (R : SubTM) : TestTM :=
  T.andThen R SubTM.skip

/-! ### Lossless Positive-Tape Peeling (`peelTape`), `primTestInput`, & `walkAcceptSub` -/

/-- Positive-tape profile peeled to depth `k`: `0 .. k-1` are `true`, `k` is `false`, `> k` is `pos`. -/
def peelPos (pos : ℕ → Bool) (k : ℕ) (j : ℕ) : Bool :=
  if j < k then true else if j = k then false else pos j

/-- Negative `save`-track profile storing `pos 0 .. pos k` during a peel of depth `k`. -/
def peelSave (pos : ℕ → Bool) (k : ℕ) (slot : ℕ) : Bool :=
  if slot ≤ k then pos slot else false

/-- Full multi-track tape configuration peeled to positive index `k`. -/
def peelTape {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) (k : ℕ) : ℤ → Bool :=
  rmRawTape regs mem (peelSave pos k) (some k) (peelPos pos k)

private theorem walkRightOnes_run (M : DetTM) (qW : Fin M.numStates) (tp : ℤ → Bool)
    (hq : M.delta qW true = (qW, true, 1)) (z₀ : ℤ) :
    ∀ (d : ℕ), (∀ u < d, tp (z₀ + (u : ℤ)) = true) →
      M.run d { state := qW, head := z₀, tape := tp } =
        { state := qW, head := z₀ + (d : ℤ), tape := tp } := by
  intro d
  induction d with
  | zero => intro _; simp [DetTM.run]
  | succ d ih =>
    intro hones
    rw [detTM_run_add' M d 1, ih (fun u hu => hones u (by omega)), detTM_step_eq]
    have htp_d : tp (z₀ + (d : ℤ)) = true := hones d (Nat.lt_succ_self d)
    have hnoop : (fun i => if i = z₀ + (d : ℤ) then true else tp i) = tp := by
      have h1 := tape_noop_write tp (z₀ + (d : ℤ))
      rw [htp_d] at h1; exact h1
    rw [htp_d, hq]; dsimp only
    exact tm_cfg_eq rfl (by omega) hnoop

private theorem walkLeftOnes_run (M : DetTM) (qW : Fin M.numStates) (tp : ℤ → Bool)
    (hq : M.delta qW true = (qW, true, -1)) (z₀ : ℤ) :
    ∀ (d : ℕ), (∀ u < d, tp (z₀ - (u : ℤ)) = true) →
      M.run d { state := qW, head := z₀, tape := tp } =
        { state := qW, head := z₀ - (d : ℤ), tape := tp } := by
  intro d
  induction d with
  | zero => intro _; simp [DetTM.run]
  | succ d ih =>
    intro hones
    rw [detTM_run_add' M d 1, ih (fun u hu => hones u (by omega)), detTM_step_eq]
    have htp_d : tp (z₀ - (d : ℤ)) = true := hones d (Nat.lt_succ_self d)
    have hnoop : (fun i => if i = z₀ - (d : ℤ) then true else tp i) = tp := by
      have h1 := tape_noop_write tp (z₀ - (d : ℤ))
      rw [htp_d] at h1; exact h1
    rw [htp_d, hq]; dsimp only
    exact tm_cfg_eq rfl (by omega) hnoop

/-- 2-state positive excursion initializing `peelPos pos 0` and returning `pos 0`. -/
def posPeelInitTest : TestTM where
  numStates := 2
  hStates := by decide
  delta := fun q ch =>
    if q.val = 0 then
      (⟨1, by decide⟩, ch, 1)
    else
      if ch then (⟨2, by decide⟩, false, -1) else (⟨3, by decide⟩, false, -1)
  move_bound := fun q ch => by
    by_cases h0 : q.val = 0
    · simp [h0]
    · cases ch <;> simp [h0]

private theorem posPeelInitTest_runsIn {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    posPeelInitTest.RunsIn 2 (-1) (rmTape regs mem pos) (pos 0) (-1)
      (rmTape regs mem (peelPos pos 0)) := by
  intro M emb hemb
  have hs1 : M.run 1 { state := emb ⟨0, by decide⟩, head := -1, tape := rmTape regs mem pos } =
      { state := emb ⟨1, by decide⟩, head := 0, tape := rmTape regs mem pos } := by
    rw [detTM_step_eq]
    have he0 := hemb ⟨0, by decide⟩ (rmTape regs mem pos (-1))
    rw [he0]
    dsimp only [posPeelInitTest]
    simp only [↓reduceIte, tape_noop_write]
    rfl
  change M.run (1 + 1) _ = _
  rw [detTM_run_add', hs1, detTM_step_eq]
  have htp0 : rmTape regs mem pos 0 = pos 0 := rmRawTape_pos regs mem _ _ pos 0
  have he1 := hemb ⟨1, by decide⟩ (rmTape regs mem pos 0)
  rw [he1]
  dsimp only [posPeelInitTest]
  simp only [one_ne_zero, ↓reduceIte, htp0]
  have htp_eq : (fun i : ℤ => if i = 0 then false else rmTape regs mem pos i) =
      rmTape regs mem (peelPos pos 0) := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [rmTape, rmRawTape, peelPos]
    · rw [ite_eq_right hi]
      by_cases hp : 0 ≤ i
      · have hne0 : i.toNat ≠ 0 := by omega
        have hnotlt : ¬ (i.toNat < 0) := by omega
        simp [rmTape, rmRawTape, hp, peelPos, hnotlt, hne0]
      · simp [rmTape, rmRawTape, hp]
  cases hp0 : pos 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (by omega) htp_eq
  · simp only [↓reduceIte]
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (by omega) htp_eq

/-- Negative-tape initialization writing `save[0] := b₀` and `scratch := some 0`. -/
def negPeelInit (K : ℕ) (b₀ : Bool) : SubTM where
  numStates := 2 * (K + 4)
  delta := fun q ch =>
    if q.val < K + 2 then
      (⟨q.val + 1, by omega⟩, ch, -1)
    else if q.val = K + 2 then
      (⟨K + 3, by omega⟩, b₀, -1)
    else if q.val = K + 3 then
      (⟨(K + 4) + (K + 2), by omega⟩, true, 1)
    else
      let j := q.val - (K + 4)
      if j = 0 then
        if ch then (⟨2 * (K + 4), by omega⟩, ch, 0)
        else (⟨(K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨(K + 4) + (j - 1), by omega⟩, ch, 1)
  move_bound := fun q ch => by
    dsimp only
    by_cases h1 : q.val < K + 2
    · simp [h1]
    · by_cases h2 : q.val = K + 2
      · simp [h2]
      · by_cases h3 : q.val = K + 3
        · simp [h3]
        · by_cases h4 : q.val - (K + 4) = 0
          · cases ch <;> simp [h1, h2, h3, h4]
          · simp [h1, h2, h3, h4]

private theorem negPeelInit_runsWithin {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (negPeelInit K (pos 0)).RunsWithin (3 * (K + 4))
      (-1) (rmTape regs mem (peelPos pos 0)) (-1) (peelTape regs mem pos 0) := by
  have hS : 0 < K + 4 := by omega
  have hNS : (negPeelInit K (pos 0)).numStates = 2 * (K + 4) := rfl
  let tp₀ := rmTape regs mem (peelPos pos 0)
  let total := (K + 2) + 1 + 1 + (K + 3)
  refine ⟨total, by dsimp only [total]; omega, fun M emb hemb => ?_⟩
  have hwalk : ∀ j (hj : j ≤ K + 2),
      M.run j { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := negCell 0, tape := tp₀ } =
        { state := emb ⟨j, by omega⟩, head := negCell j, tape := tp₀ } := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [detTM_run_add' M j 1, ih (by omega), detTM_step_eq]
      have he := hemb ⟨j, by omega⟩ (tp₀ (negCell j))
      rw [he]
      have hlt : j < K + 2 := by omega
      dsimp only [negPeelInit]
      simp only [hlt, ↓reduceIte, tape_noop_write, negCell_sub_one]
  let tp₁ : ℤ → Bool := fun i => if i = negCell (K + 2) then pos 0 else tp₀ i
  have hw1 : M.run 1 { state := emb ⟨K + 2, by omega⟩, head := negCell (K + 2), tape := tp₀ } =
      { state := emb ⟨K + 3, by omega⟩, head := negCell (K + 3), tape := tp₁ } := by
    rw [detTM_step_eq]
    have he := hemb ⟨K + 2, by omega⟩ (tp₀ (negCell (K + 2)))
    rw [he]
    have hnot1 : ¬ (K + 2 < K + 2) := by omega
    dsimp only [negPeelInit]
    simp only [hnot1, ↓reduceIte]
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (negCell_sub_one (K + 2)) rfl
  have htp_final : (fun i => if i = negCell (K + 3) then true else tp₁ i) = peelTape regs mem pos 0 := by
    funext i
    by_cases hp : 0 ≤ i
    · have h1 : i ≠ negCell (K + 3) := by have := negCell_lt_zero (K + 3); omega
      have h2 : i ≠ negCell (K + 2) := by have := negCell_lt_zero (K + 2); omega
      simp [tp₁, tp₀, peelTape, rmTape, rmRawTape, hp, h1, h2]
    · have hi_eq : i = negCell (-1 - i).toNat := by unfold negCell; omega
      set u := (-1 - i).toNat
      have hu_eq : u = (u / (K + 4)) * (K + 4) + (u % (K + 4)) := by
        have := (Nat.div_add_mod u (K + 4)).symm; linarith
      dsimp only [tp₁, tp₀, peelTape, rmTape]
      rw [hi_eq, hu_eq]
      set sl := u / (K + 4)
      set tr := u % (K + 4)
      have htr : tr < K + 4 := Nat.mod_lt u hS
      have h3_iff : negCell (sl * (K + 4) + tr) = negCell (K + 3) ↔ sl = 0 ∧ tr = K + 3 := by
        simpa using negCell_slot_tr_eq_iff sl tr 0 (K + 3) htr (by omega)
      have h2_iff : negCell (sl * (K + 4) + tr) = negCell (K + 2) ↔ sl = 0 ∧ tr = K + 2 := by
        simpa using negCell_slot_tr_eq_iff sl tr 0 (K + 2) htr (by omega)
      rw [rmRawTape_neg _ _ _ _ _ sl tr htr, rmRawTape_neg _ _ _ _ _ sl tr htr]
      by_cases hh3 : sl = 0 ∧ tr = K + 3
      · rw [ite_eq_left (h3_iff.mpr hh3), hh3.1, hh3.2]
        have hnotle : ¬ (K + 3 ≤ K) := by omega
        simp [hnotle]
      · rw [ite_eq_right (fun h => hh3 (h3_iff.mp h))]
        by_cases hh2 : sl = 0 ∧ tr = K + 2
        · rw [ite_eq_left (h2_iff.mpr hh2), hh2.1, hh2.2]
          have hnotle : ¬ (K + 2 ≤ K) := by omega
          simp [hnotle, peelSave]
        · rw [ite_eq_right (fun h => hh2 (h2_iff.mp h))]
          by_cases h0 : tr = 0
          · simp [h0]
          · by_cases hle : tr ≤ K
            · simp [h0, hle]
            · by_cases h1 : tr = K + 1
              · simp [h1]
              · by_cases h2 : tr = K + 2
                · have hsl : sl ≠ 0 := fun h => hh2 ⟨h, h2⟩
                  simp [h2, peelSave, hsl]
                · have htr3 : tr = K + 3 := by omega
                  have hsl : sl ≠ 0 := fun h => hh3 ⟨h, htr3⟩
                  simp [h0, hle, h1, h2, hsl]
  have hw2 : M.run 1 { state := emb ⟨K + 3, by omega⟩, head := negCell (K + 3), tape := tp₁ } =
      { state := emb ⟨(K + 4) + (K + 2), by omega⟩, head := negCell (K + 2),
        tape := peelTape regs mem pos 0 } := by
    rw [detTM_step_eq]
    have he := hemb ⟨K + 3, by omega⟩ (tp₁ (negCell (K + 3)))
    rw [he]
    have hnot1 : ¬ (K + 3 < K + 2) := by omega
    have hne2 : K + 3 ≠ K + 2 := by omega
    dsimp only [negPeelInit]
    simp only [hnot1, hne2, ↓reduceIte]
    have hhd : negCell (K + 3) + 1 = negCell (K + 2) := by unfold negCell; omega
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) hhd htp_final
  let g : Fin (K + 4) → Fin M.numStates :=
    fun j => emb ⟨(K + 4) + j.val, by have := j.isLt; omega⟩
  have hhome := goHome_run hS M g (emb (Fin.last (negPeelInit K (pos 0)).numStates))
    (fun j ch => by
      dsimp only [g]
      have he := hemb ⟨(K + 4) + j.val, by have := j.isLt; omega⟩ ch
      rw [he]
      have h1 : ¬ ((K + 4) + j.val < K + 2) := by omega
      have h2 : (K + 4) + j.val ≠ K + 2 := by omega
      have h3 : (K + 4) + j.val ≠ K + 3 := by omega
      dsimp only [negPeelInit]
      simp only [h1, h2, h3, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · have hsub0 : (K + 4) + j.val - (K + 4) = 0 := by omega
        rw [ite_eq_left hsub0, ite_eq_left hj0]
        cases ch
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
        · simp only [↓reduceIte]
          exact tm_tr_eq (congrArg emb (Fin.ext (by simp [Fin.last]))) rfl rfl
      · have hsub_ne : (K + 4) + j.val - (K + 4) ≠ 0 := by omega
        rw [ite_eq_right hsub_ne, ite_eq_right hj0]
        exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
    (peelTape regs mem pos 0) (fun slot => rmRawTape_track0 _ _ _ _ _ slot) (K + 2)
  have hmod2 : (K + 2) % (K + 4) = K + 2 := Nat.mod_eq_of_lt (by omega)
  have hg_eq : g ⟨(K + 2) % (K + 4), Nat.mod_lt _ hS⟩ = emb ⟨(K + 4) + (K + 2), by omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only; rw [hmod2]))
  rw [hg_eq] at hhome
  have hinit : ({ state := emb ⟨0, Nat.zero_lt_succ _⟩, head := -1, tape := tp₀ } : TMConfig M) =
      { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := negCell 0, tape := tp₀ } := rfl
  have hs1 : M.run ((K + 2) + 1) { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := -1, tape := tp₀ } =
      { state := emb ⟨K + 3, by omega⟩, head := negCell (K + 3), tape := tp₁ } := by
    rw [detTM_run_add', hinit, hwalk (K + 2) le_rfl, hw1]
  have hs2 : M.run (((K + 2) + 1) + 1) { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := -1, tape := tp₀ } =
      { state := emb ⟨(K + 4) + (K + 2), by omega⟩, head := negCell (K + 2),
        tape := peelTape regs mem pos 0 } := by
    rw [detTM_run_add', hs1, hw2]
  dsimp only [total]
  rw [detTM_run_add', hs2, hhome]

/-- Initialize positive-tape peel to depth `0` (`rmTape regs mem pos ↦ peelTape regs mem pos 0`). -/
def microPeelInit (K : ℕ) : SubTM :=
  SubTM.ite posPeelInitTest (negPeelInit K true) (negPeelInit K false)

theorem microPeelInit_runsWithin {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (microPeelInit K).RunsWithin (4 * (K + 4))
      (-1) (rmTape regs mem pos) (-1) (peelTape regs mem pos 0) := by
  have hp : posPeelInitTest.RunsWithin 2 (-1) (rmTape regs mem pos) (pos 0) (-1)
      (rmTape regs mem (peelPos pos 0)) := ⟨2, le_rfl, posPeelInitTest_runsIn regs mem pos⟩
  have hn := negPeelInit_runsWithin regs mem pos
  have hbound : 2 + 3 * (K + 4) ≤ 4 * (K + 4) := by omega
  cases hb : pos 0
  · rw [hb] at hp hn
    exact (SubTM.ite_runsWithin_false hp hn).mono hbound
  · rw [hb] at hp hn
    exact (SubTM.ite_runsWithin_true hp hn).mono hbound

/-- Non-destructively test `k < regs rAddr` on `peelTape regs mem pos k`. -/
def microScratchLtReg {K : ℕ} (rAddr : Fin K) : TestTM where
  numStates := 3 * (K + 4)
  hStates := by omega
  delta := fun q ch =>
    if q.val < K + 4 then
      let j := q.val
      if j = rAddr.val + 1 && ch then
        (⟨2 * (K + 4) + rAddr.val, by have := rAddr.isLt; omega⟩, ch, 1)
      else if j = K + 3 && ch then
        (⟨(K + 4) + (K + 2), by omega⟩, ch, 1)
      else
        (⟨(j + 1) % (K + 4), by have := Nat.mod_lt (j + 1) (by omega : 0 < K + 4); omega⟩, ch, -1)
    else if q.val < 2 * (K + 4) then
      let j := q.val - (K + 4)
      if j = 0 then
        if ch then (⟨3 * (K + 4), by omega⟩, ch, 0)
        else (⟨(K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨(K + 4) + (j - 1), by omega⟩, ch, 1)
    else
      let j := q.val - 2 * (K + 4)
      if j = 0 then
        if ch then (⟨3 * (K + 4) + 1, by omega⟩, ch, 0)
        else (⟨2 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨2 * (K + 4) + (j - 1), by omega⟩, ch, 1)
  move_bound := fun q ch => by
    dsimp only
    by_cases h1 : q.val < K + 4
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (q.val = rAddr.val + 1 && ch) = true
      · simp [h2]
      · by_cases h3 : (q.val = K + 3 && ch) = true <;> simp [h2, h3]
    · by_cases h2 : q.val < 2 * (K + 4)
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : q.val - (K + 4) = 0
        · cases ch <;> simp [h3]
        · simp [h3]
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : q.val - 2 * (K + 4) = 0
        · cases ch <;> simp [h3]
        · simp [h3]

theorem microScratchLtReg_runsWithin {K : ℕ} (rAddr : Fin K)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) (k : ℕ) :
    (microScratchLtReg rAddr).RunsWithin (6 * (K + 4) * (k + 1))
      (-1) (peelTape regs mem pos k) (decide (k < regs rAddr)) (-1) (peelTape regs mem pos k) := by
  have hS : 0 < K + 4 := by omega
  have hNS : (microScratchLtReg rAddr).numStates = 3 * (K + 4) := rfl
  let tp₀ := peelTape regs mem pos k
  by_cases hlt : k < regs rAddr
  · rw [decide_eq_true hlt]
    let idx_hit := k * (K + 4) + (K + 3)
    let t1 := idx_hit + 1
    let t2 := k * (K + 4) + (K + 2) + 1
    have hbound : t1 + t2 ≤ 6 * (K + 4) * (k + 1) := by dsimp only [t1, t2, idx_hit]; nlinarith
    refine ⟨t1 + t2, hbound, fun M emb hemb => ?_⟩
    let w : Fin (K + 4) → Fin M.numStates :=
      fun j => emb ⟨j.val, by have := j.isLt; omega⟩
    have hseek := seekLeft_run hS M w tp₀ 0 idx_hit fun u hu => by
      simp only [zero_add]; dsimp only [w]
      have hmod_lt : u % (K + 4) < K + 4 := Nat.mod_lt u hS
      have he := hemb ⟨u % (K + 4), by omega⟩ (tp₀ (negCell u))
      rw [he]
      dsimp only [microScratchLtReg]; simp only [hmod_lt, ↓reduceIte]
      have hnot_r : ¬ (u % (K + 4) = rAddr.val + 1 && tp₀ (negCell u)) = true := by
        intro hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hu_eq : u = (u / (K + 4)) * (K + 4) + (rAddr.val + 1) := by
          linarith [Nat.div_add_mod u (K + 4), hcond.1]
        have htp_u := hcond.2
        rw [hu_eq] at htp_u; dsimp only [tp₀, peelTape] at htp_u
        rw [rmRawTape_neg _ _ _ _ _ (u / (K + 4)) (rAddr.val + 1) (by have := rAddr.isLt; omega)] at htp_u
        have hne0 : rAddr.val + 1 ≠ 0 := by omega
        have hleK : rAddr.val + 1 ≤ K := by have := rAddr.isLt; omega
        simp only [hne0, hleK, ↓reduceIte, regAtTrack_succ, decide_eq_true_eq] at htp_u
        have : idx_hit < u := by
          dsimp only [idx_hit]; rw [hu_eq, htp_u]
          have : k + 1 ≤ regs rAddr := hlt
          nlinarith
        omega
      have hnot_s : ¬ (u % (K + 4) = K + 3 && tp₀ (negCell u)) = true := by
        intro hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hu_eq : u = (u / (K + 4)) * (K + 4) + (K + 3) := by
          linarith [Nat.div_add_mod u (K + 4), hcond.1]
        have htp_u := hcond.2
        rw [hu_eq] at htp_u; dsimp only [tp₀, peelTape] at htp_u
        rw [rmRawTape_neg _ _ _ _ _ (u / (K + 4)) (K + 3) (by omega)] at htp_u
        have hnotle : ¬ (K + 3 ≤ K) := by omega
        have hne1 : K + 3 ≠ K + 1 := by omega
        have hne2 : K + 3 ≠ K + 2 := by omega
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, hnotle, hne1, hne2,
          ↓reduceIte, decide_eq_true_eq] at htp_u
        have : u = idx_hit := by dsimp only [idx_hit]; rw [hu_eq, htp_u]
        omega
      simp only [hnot_r, hnot_s, Bool.false_eq_true, ↓reduceIte]
      have hmod_add : (u % (K + 4) + 1) % (K + 4) = (u + 1) % (K + 4) := by simp [Nat.add_mod]
      exact tm_tr_eq (congrArg emb (Fin.ext hmod_add)) rfl rfl
    simp only [zero_add] at hseek
    have hhit_mod : idx_hit % (K + 4) = K + 3 := by
      dsimp only [idx_hit]; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hhit_tp : tp₀ (negCell idx_hit) = true := by
      dsimp only [tp₀, peelTape, idx_hit]
      rw [rmRawTape_neg _ _ _ _ _ k (K + 3) (by omega)]
      have hnotle : ¬ (K + 3 ≤ K) := by omega
      simp [hnotle]
    have hstep_hit : M.run 1
        { state := w ⟨idx_hit % (K + 4), Nat.mod_lt _ hS⟩, head := negCell idx_hit, tape := tp₀ } =
        { state := emb ⟨(K + 4) + (K + 2), by omega⟩,
          head := negCell (k * (K + 4) + (K + 2)), tape := tp₀ } := by
      rw [detTM_step_eq]; dsimp only [w]
      have he := hemb ⟨idx_hit % (K + 4), by have := Nat.mod_lt idx_hit hS; omega⟩ (tp₀ (negCell idx_hit))
      rw [he]
      have hltS : K + 3 < K + 4 := by omega
      have hne_r : K + 3 ≠ rAddr.val + 1 := by have := rAddr.isLt; omega
      dsimp only [microScratchLtReg]
      simp only [hhit_mod, hltS, hne_r, decide_false, Bool.false_and, Bool.false_eq_true,
        hhit_tp, decide_true, Bool.and_self, ↓reduceIte]
      have htp_same : (fun i => if i = negCell idx_hit then true else tp₀ i) = tp₀ := by
        funext i; by_cases hi : i = negCell idx_hit <;> simp [hi, hhit_tp]
      exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (by dsimp only [idx_hit]; unfold negCell; omega) htp_same
    let g : Fin (K + 4) → Fin M.numStates := fun j => emb ⟨(K + 4) + j.val, by have := j.isLt; omega⟩
    have hhome := goHome_run hS M g (emb ((microScratchLtReg rAddr).exitFin true))
      (fun j ch => by
        dsimp only [g]
        have he := hemb ⟨(K + 4) + j.val, by have := j.isLt; omega⟩ ch
        rw [he]
        have h1 : ¬ ((K + 4) + j.val < K + 4) := by omega
        have h2 : (K + 4) + j.val < 2 * (K + 4) := by omega
        dsimp only [microScratchLtReg]; simp only [h1, h2, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hsub0 : (K + 4) + j.val - (K + 4) = 0 := by omega
          rw [ite_eq_left hsub0, ite_eq_left hj0]
          cases ch
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
          · simp only [↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by simp [TestTM.exitFin]))) rfl rfl
        · have hsub_ne : (K + 4) + j.val - (K + 4) ≠ 0 := by omega
          rw [ite_eq_right hsub_ne, ite_eq_right hj0]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
      tp₀ (fun slot => rmRawTape_track0 _ _ _ _ _ slot) (k * (K + 4) + (K + 2))
    have hmod2 : (k * (K + 4) + (K + 2)) % (K + 4) = K + 2 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hg_eq : g ⟨(k * (K + 4) + (K + 2)) % (K + 4), Nat.mod_lt _ hS⟩ =
        emb ⟨(K + 4) + (K + 2), by omega⟩ := congrArg emb (Fin.ext (by dsimp only; rw [hmod2]))
    rw [hg_eq] at hhome
    rw [detTM_run_add' M t1 t2]; dsimp only [t1, t2]; rw [detTM_run_add' M idx_hit 1]
    have hinit : ({ state := emb ⟨0, by omega⟩, head := -1, tape := tp₀ } : TMConfig M) =
        { state := w ⟨0 % (K + 4), Nat.mod_lt 0 hS⟩, head := negCell 0, tape := tp₀ } := by
      simp [w, negCell_zero]
    rw [hinit, hseek, hstep_hit, hhome]
  · rw [decide_eq_false hlt]
    have hle_rk : regs rAddr ≤ k := by omega
    let idx_hit := regs rAddr * (K + 4) + (rAddr.val + 1)
    let t1 := idx_hit + 1
    let t2 := regs rAddr * (K + 4) + rAddr.val + 1
    have hbound : t1 + t2 ≤ 6 * (K + 4) * (k + 1) := by
      dsimp only [t1, t2, idx_hit]
      have : regs rAddr * (K + 4) ≤ k * (K + 4) := Nat.mul_le_mul_right _ hle_rk
      nlinarith [rAddr.isLt]
    refine ⟨t1 + t2, hbound, fun M emb hemb => ?_⟩
    let w : Fin (K + 4) → Fin M.numStates :=
      fun j => emb ⟨j.val, by have := j.isLt; omega⟩
    have hseek := seekLeft_run hS M w tp₀ 0 idx_hit fun u hu => by
      simp only [zero_add]; dsimp only [w]
      have hmod_lt : u % (K + 4) < K + 4 := Nat.mod_lt u hS
      have he := hemb ⟨u % (K + 4), by omega⟩ (tp₀ (negCell u))
      rw [he]
      dsimp only [microScratchLtReg]; simp only [hmod_lt, ↓reduceIte]
      have hnot_r : ¬ (u % (K + 4) = rAddr.val + 1 && tp₀ (negCell u)) = true := by
        intro hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hu_eq : u = (u / (K + 4)) * (K + 4) + (rAddr.val + 1) := by
          linarith [Nat.div_add_mod u (K + 4), hcond.1]
        have htp_u := hcond.2
        rw [hu_eq] at htp_u; dsimp only [tp₀, peelTape] at htp_u
        rw [rmRawTape_neg _ _ _ _ _ (u / (K + 4)) (rAddr.val + 1) (by have := rAddr.isLt; omega)] at htp_u
        have hne0 : rAddr.val + 1 ≠ 0 := by omega
        have hleK : rAddr.val + 1 ≤ K := by have := rAddr.isLt; omega
        simp only [hne0, hleK, ↓reduceIte, regAtTrack_succ, decide_eq_true_eq] at htp_u
        have : u = idx_hit := by dsimp only [idx_hit]; rw [hu_eq, htp_u]
        omega
      have hnot_s : ¬ (u % (K + 4) = K + 3 && tp₀ (negCell u)) = true := by
        intro hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hu_eq : u = (u / (K + 4)) * (K + 4) + (K + 3) := by
          linarith [Nat.div_add_mod u (K + 4), hcond.1]
        have htp_u := hcond.2
        rw [hu_eq] at htp_u; dsimp only [tp₀, peelTape] at htp_u
        rw [rmRawTape_neg _ _ _ _ _ (u / (K + 4)) (K + 3) (by omega)] at htp_u
        have hnotle : ¬ (K + 3 ≤ K) := by omega
        have hne1 : K + 3 ≠ K + 1 := by omega
        have hne2 : K + 3 ≠ K + 2 := by omega
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, hnotle, hne1, hne2,
          ↓reduceIte, decide_eq_true_eq] at htp_u
        have : idx_hit < u := by
          dsimp only [idx_hit]; rw [hu_eq, htp_u]
          have : regs rAddr * (K + 4) ≤ k * (K + 4) := Nat.mul_le_mul_right _ hle_rk
          have := rAddr.isLt; omega
        omega
      simp only [hnot_r, hnot_s, Bool.false_eq_true, ↓reduceIte]
      have hmod_add : (u % (K + 4) + 1) % (K + 4) = (u + 1) % (K + 4) := by simp [Nat.add_mod]
      exact tm_tr_eq (congrArg emb (Fin.ext hmod_add)) rfl rfl
    simp only [zero_add] at hseek
    have hhit_mod : idx_hit % (K + 4) = rAddr.val + 1 := by
      dsimp only [idx_hit]
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := rAddr.isLt; omega)]
    have hhit_tp : tp₀ (negCell idx_hit) = true := by
      dsimp only [tp₀, peelTape, idx_hit]
      rw [rmRawTape_neg _ _ _ _ _ (regs rAddr) (rAddr.val + 1) (by have := rAddr.isLt; omega)]
      have hleK : rAddr.val + 1 ≤ K := by have := rAddr.isLt; omega
      simp [hleK]
    have hstep_hit : M.run 1
        { state := w ⟨idx_hit % (K + 4), Nat.mod_lt _ hS⟩, head := negCell idx_hit, tape := tp₀ } =
        { state := emb ⟨2 * (K + 4) + rAddr.val, by have := rAddr.isLt; omega⟩,
          head := negCell (regs rAddr * (K + 4) + rAddr.val), tape := tp₀ } := by
      rw [detTM_step_eq]; dsimp only [w]
      have he := hemb ⟨idx_hit % (K + 4), by have := Nat.mod_lt idx_hit hS; omega⟩ (tp₀ (negCell idx_hit))
      rw [he]
      have hr_lt : rAddr.val + 1 < K + 4 := by have := rAddr.isLt; omega
      dsimp only [microScratchLtReg]
      simp only [hhit_mod, hr_lt, hhit_tp, decide_true, Bool.and_self, ↓reduceIte]
      have htp_same : (fun i => if i = negCell idx_hit then true else tp₀ i) = tp₀ := by
        funext i; by_cases hi : i = negCell idx_hit <;> simp [hi, hhit_tp]
      exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (by dsimp only [idx_hit]; unfold negCell; omega) htp_same
    let g : Fin (K + 4) → Fin M.numStates := fun j => emb ⟨2 * (K + 4) + j.val, by have := j.isLt; omega⟩
    have hhome := goHome_run hS M g (emb ((microScratchLtReg rAddr).exitFin false))
      (fun j ch => by
        dsimp only [g]
        have he := hemb ⟨2 * (K + 4) + j.val, by have := j.isLt; omega⟩ ch
        rw [he]
        have h1 : ¬ (2 * (K + 4) + j.val < K + 4) := by omega
        have h2 : ¬ (2 * (K + 4) + j.val < 2 * (K + 4)) := by omega
        dsimp only [microScratchLtReg]; simp only [h1, h2, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hsub0 : 2 * (K + 4) + j.val - 2 * (K + 4) = 0 := by omega
          rw [ite_eq_left hsub0, ite_eq_left hj0]
          cases ch
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
          · simp only [↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by simp [TestTM.exitFin]))) rfl rfl
        · have hsub_ne : 2 * (K + 4) + j.val - 2 * (K + 4) ≠ 0 := by omega
          rw [ite_eq_right hsub_ne, ite_eq_right hj0]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
      tp₀ (fun slot => rmRawTape_track0 _ _ _ _ _ slot) (regs rAddr * (K + 4) + rAddr.val)
    have hmod_r : (regs rAddr * (K + 4) + rAddr.val) % (K + 4) = rAddr.val := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := rAddr.isLt; omega)]
    have hg_eq : g ⟨(regs rAddr * (K + 4) + rAddr.val) % (K + 4), Nat.mod_lt _ hS⟩ =
        emb ⟨2 * (K + 4) + rAddr.val, by have := rAddr.isLt; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only; rw [hmod_r]))
    rw [hg_eq] at hhome
    rw [detTM_run_add' M t1 t2]; dsimp only [t1, t2]; rw [detTM_run_add' M idx_hit 1]
    have hinit : ({ state := emb ⟨0, by omega⟩, head := -1, tape := tp₀ } : TMConfig M) =
        { state := w ⟨0 % (K + 4), Nat.mod_lt 0 hS⟩, head := negCell 0, tape := tp₀ } := by
      simp [w, negCell_zero]
    rw [hinit, hseek, hstep_hit, hhome]

/-- 5-state positive excursion advancing `peelPos pos k ↦ peelPos pos (k + 1)` and returning `pos (k + 1)`. -/
def posPeelAdvanceTest : TestTM where
  numStates := 5
  hStates := by decide
  delta := fun q ch =>
    if q.val = 0 then
      (⟨1, by decide⟩, false, 1)
    else if q.val = 1 then
      if ch then (⟨1, by decide⟩, true, 1) else (⟨2, by decide⟩, true, 1)
    else if q.val = 2 then
      if ch then (⟨3, by decide⟩, false, -1) else (⟨4, by decide⟩, false, -1)
    else if q.val = 3 then
      if ch then (⟨3, by decide⟩, true, -1) else (⟨5, by decide⟩, true, 0)
    else
      if ch then (⟨4, by decide⟩, true, -1) else (⟨6, by decide⟩, true, 0)
  move_bound := fun q ch => by
    by_cases h0 : q.val = 0
    · simp [h0]
    · by_cases h1 : q.val = 1
      · cases ch <;> simp [h1]
      · by_cases h2 : q.val = 2
        · cases ch <;> simp [h2]
        · by_cases h3 : q.val = 3 <;> cases ch <;> simp [h0, h1, h2, h3]

private theorem posPeelAdvanceTest_runsIn {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool)
    (pos : ℕ → Bool) (k : ℕ) :
    posPeelAdvanceTest.RunsIn (2 * k + 5) (-1) (peelTape regs mem pos k) (pos (k + 1)) (-1)
      (rmRawTape regs mem (peelSave pos k) (some k) (peelPos pos (k + 1))) := by
  intro M emb hemb
  let tp₀ := peelTape regs mem pos k
  let tp₁ : ℤ → Bool := fun i => if i = -1 then false else tp₀ i
  have hs0 : M.run 1 { state := emb ⟨0, by decide⟩, head := -1, tape := tp₀ } =
      { state := emb ⟨1, by decide⟩, head := 0, tape := tp₁ } := by
    rw [detTM_step_eq]
    have he := hemb ⟨0, by decide⟩ (tp₀ (-1))
    rw [he]; dsimp only [posPeelAdvanceTest]; simp only [↓reduceIte]
    exact tm_cfg_eq rfl (by omega) rfl
  have hwalkR := walkRightOnes_run M (emb ⟨1, by decide⟩) tp₁
    (by
      have he := hemb ⟨1, by decide⟩ true
      rw [he]; dsimp only [posPeelAdvanceTest]; simp)
    0 k (fun u hu => by
      simp only [zero_add]
      have hne : ((u : ℕ) : ℤ) ≠ -1 := by omega
      dsimp only [tp₁, tp₀, peelTape]
      rw [ite_eq_right hne, rmRawTape_pos]
      simp [peelPos, hu])
  simp only [zero_add] at hwalkR
  let tp₂ : ℤ → Bool := fun i => if i = (k : ℤ) then true else tp₁ i
  have hs_at_k : M.run 1 { state := emb ⟨1, by decide⟩, head := (k : ℤ), tape := tp₁ } =
      { state := emb ⟨2, by decide⟩, head := ((k + 1 : ℕ) : ℤ), tape := tp₂ } := by
    rw [detTM_step_eq]
    have htpk : tp₁ (k : ℤ) = false := by
      have hne : (k : ℤ) ≠ -1 := by omega
      dsimp only [tp₁, tp₀, peelTape]; rw [ite_eq_right hne, rmRawTape_pos]; simp [peelPos]
    have he := hemb ⟨1, by decide⟩ (tp₁ (k : ℤ))
    rw [he, htpk]; dsimp only [posPeelAdvanceTest]; simp only [one_ne_zero, Bool.false_eq_true, ↓reduceIte]
    exact tm_cfg_eq rfl (by omega) rfl
  let tp₃ : ℤ → Bool := fun i => if i = ((k + 1 : ℕ) : ℤ) then false else tp₂ i
  have htp_kp1 : tp₂ ((k + 1 : ℕ) : ℤ) = pos (k + 1) := by
    have h1 : ((k + 1 : ℕ) : ℤ) ≠ (k : ℤ) := by omega
    have h2 : ((k + 1 : ℕ) : ℤ) ≠ -1 := by omega
    dsimp only [tp₂, tp₁, tp₀, peelTape]
    rw [ite_eq_right h1, ite_eq_right h2, rmRawTape_pos]
    have hnot1 : ¬ (k + 1 < k) := by omega
    simp [peelPos, hnot1]
  have honesL : ∀ u < k + 1, tp₃ ((k : ℤ) - (u : ℤ)) = true := by
    intro u hu
    have hne_kp1 : (k : ℤ) - (u : ℤ) ≠ ((k + 1 : ℕ) : ℤ) := by omega
    dsimp only [tp₃, tp₂]
    rw [ite_eq_right hne_kp1]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hne_k : (k : ℤ) - (u : ℤ) ≠ (k : ℤ) := by omega
      have hne_m1 : (k : ℤ) - (u : ℤ) ≠ -1 := by omega
      rw [ite_eq_right hne_k]
      dsimp only [tp₁, tp₀, peelTape]
      rw [ite_eq_right hne_m1]
      have hge0 : 0 ≤ (k : ℤ) - (u : ℤ) := by omega
      have h_eq : ((k - u : ℕ) : ℤ) = (k : ℤ) - (u : ℤ) := by omega
      rw [← h_eq, rmRawTape_pos]
      have hlt_k : k - u < k := by omega
      simp [peelPos, hlt_k]
  have htp_m1 : tp₃ (-1) = false := by
    have h1 : (-1 : ℤ) ≠ ((k + 1 : ℕ) : ℤ) := by omega
    have h2 : (-1 : ℤ) ≠ (k : ℤ) := by omega
    dsimp only [tp₃, tp₂, tp₁]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
  have htp_restore : (fun i => if i = -1 then true else tp₃ i) =
      rmRawTape regs mem (peelSave pos k) (some k) (peelPos pos (k + 1)) := by
    funext i
    by_cases hi_m1 : i = -1
    · subst hi_m1
      simp only [↓reduceIte]
      have htr0 := rmRawTape_track0 regs mem (peelSave pos k) (some k) (peelPos pos (k + 1)) 0
      simpa [negCell_zero] using htr0.symm
    · rw [ite_eq_right hi_m1]
      dsimp only [tp₃, tp₂, tp₁, tp₀, peelTape]
      by_cases hp : 0 ≤ i
      · have hn : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg hp
        have hnm1 : ((i.toNat : ℕ) : ℤ) ≠ -1 := by omega
        rw [← hn, rmRawTape_pos, rmRawTape_pos]
        by_cases h_kp1 : i.toNat = k + 1
        · have hz : ((i.toNat : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by omega
          rw [ite_eq_left hz, h_kp1]
          simp [peelPos]
        · have h_kp1_z : ((i.toNat : ℕ) : ℤ) ≠ ((k + 1 : ℕ) : ℤ) := by omega
          rw [ite_eq_right h_kp1_z]
          by_cases h_k : i.toNat = k
          · have hz : ((i.toNat : ℕ) : ℤ) = (k : ℤ) := by omega
            rw [ite_eq_left hz, h_k]
            simp [peelPos]
          · have h_k_z : ((i.toNat : ℕ) : ℤ) ≠ (k : ℤ) := by omega
            rw [ite_eq_right h_k_z, ite_eq_right hnm1]
            by_cases hlt : i.toNat < k
            · have hlt2 : i.toNat < k + 1 := by omega
              simp [peelPos, hlt, hlt2]
            · have hnotlt2 : ¬ (i.toNat < k + 1) := by omega
              simp [peelPos, hlt, hnotlt2, h_kp1, h_k]
      · have h1 : i ≠ ((k + 1 : ℕ) : ℤ) := by omega
        have h2 : i ≠ (k : ℤ) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hi_m1]
        simp [rmRawTape, hp]
  have h12 : M.run (1 + k) { state := emb ⟨0, by decide⟩, head := -1, tape := tp₀ } =
      { state := emb ⟨1, by decide⟩, head := (k : ℤ), tape := tp₁ } := by
    rw [detTM_run_add', hs0, hwalkR]
  have h123 : M.run (1 + k + 1) { state := emb ⟨0, by decide⟩, head := -1, tape := tp₀ } =
      { state := emb ⟨2, by decide⟩, head := ((k + 1 : ℕ) : ℤ), tape := tp₂ } := by
    rw [detTM_run_add', h12, hs_at_k]
  have htot : 2 * k + 5 = 1 + k + 1 + 1 + (k + 1) + 1 := by omega
  cases hb : pos (k + 1)
  · have hs_grab : M.run 1 { state := emb ⟨2, by decide⟩, head := ((k + 1 : ℕ) : ℤ), tape := tp₂ } =
        { state := emb ⟨4, by decide⟩, head := (k : ℤ), tape := tp₃ } := by
      rw [detTM_step_eq]
      have he := hemb ⟨2, by decide⟩ (tp₂ ((k + 1 : ℕ) : ℤ))
      rw [he, htp_kp1, hb]; dsimp only [posPeelAdvanceTest]
      simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte]
      exact tm_cfg_eq rfl (by omega) rfl
    have hwalkL := walkLeftOnes_run M (emb ⟨4, by decide⟩) tp₃
      (by have he := hemb ⟨4, by decide⟩ true; rw [he]; dsimp only [posPeelAdvanceTest]; simp)
      (k : ℤ) (k + 1) honesL
    have hhd_m1 : (k : ℤ) - ((k + 1 : ℕ) : ℤ) = -1 := by omega
    rw [hhd_m1] at hwalkL
    have h1234 : M.run (1 + k + 1 + 1) { state := emb ⟨0, by decide⟩, head := -1, tape := tp₀ } =
        { state := emb ⟨4, by decide⟩, head := (k : ℤ), tape := tp₃ } := by
      rw [detTM_run_add', h123, hs_grab]
    have h12345 : M.run (1 + k + 1 + 1 + (k + 1))
        { state := emb ⟨0, by decide⟩, head := -1, tape := tp₀ } =
        { state := emb ⟨4, by decide⟩, head := -1, tape := tp₃ } := by
      rw [detTM_run_add', h1234, hwalkL]
    rw [htot, detTM_run_add', h12345, detTM_step_eq]
    have he4 := hemb ⟨4, by decide⟩ (tp₃ (-1))
    rw [he4, htp_m1]; dsimp only [posPeelAdvanceTest, TestTM.exitFin]
    simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact tm_cfg_eq rfl rfl htp_restore
  · have hs_grab : M.run 1 { state := emb ⟨2, by decide⟩, head := ((k + 1 : ℕ) : ℤ), tape := tp₂ } =
        { state := emb ⟨3, by decide⟩, head := (k : ℤ), tape := tp₃ } := by
      rw [detTM_step_eq]
      have he := hemb ⟨2, by decide⟩ (tp₂ ((k + 1 : ℕ) : ℤ))
      rw [he, htp_kp1, hb]; dsimp only [posPeelAdvanceTest]
      simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
      exact tm_cfg_eq rfl (by omega) rfl
    have hwalkL := walkLeftOnes_run M (emb ⟨3, by decide⟩) tp₃
      (by have he := hemb ⟨3, by decide⟩ true; rw [he]; dsimp only [posPeelAdvanceTest]; simp)
      (k : ℤ) (k + 1) honesL
    have hhd_m1 : (k : ℤ) - ((k + 1 : ℕ) : ℤ) = -1 := by omega
    rw [hhd_m1] at hwalkL
    have h1234 : M.run (1 + k + 1 + 1) { state := emb ⟨0, by decide⟩, head := -1, tape := tp₀ } =
        { state := emb ⟨3, by decide⟩, head := (k : ℤ), tape := tp₃ } := by
      rw [detTM_run_add', h123, hs_grab]
    have h12345 : M.run (1 + k + 1 + 1 + (k + 1))
        { state := emb ⟨0, by decide⟩, head := -1, tape := tp₀ } =
        { state := emb ⟨3, by decide⟩, head := -1, tape := tp₃ } := by
      rw [detTM_run_add', h1234, hwalkL]
    rw [htot, detTM_run_add', h12345, detTM_step_eq]
    have he3 := hemb ⟨3, by decide⟩ (tp₃ (-1))
    rw [he3, htp_m1]; dsimp only [posPeelAdvanceTest, TestTM.exitFin]
    simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact tm_cfg_eq rfl rfl htp_restore

/-- Negative-tape update moving `scratch` from `k` to `k + 1` and writing `save[k + 1] := b`. -/
def negPeelAdvance (K : ℕ) (b : Bool) : SubTM where
  numStates := 3 * (K + 4)
  delta := fun q ch =>
    if q.val < K + 4 then
      let j := q.val
      if j = K + 3 && ch then
        (⟨K + 4, by omega⟩, false, -1)
      else
        (⟨(j + 1) % (K + 4), by have := Nat.mod_lt (j + 1) (by omega : 0 < K + 4); omega⟩, ch, -1)
    else if q.val < 2 * (K + 4) then
      let c := q.val - (K + 4)
      if c < K + 2 then
        (⟨(K + 4) + (c + 1), by omega⟩, ch, -1)
      else if c = K + 2 then
        (⟨(K + 4) + (K + 3), by omega⟩, b, -1)
      else
        (⟨2 * (K + 4) + (K + 2), by omega⟩, true, 1)
    else
      let j := q.val - 2 * (K + 4)
      if j = 0 then
        if ch then (⟨3 * (K + 4), by omega⟩, ch, 0)
        else (⟨2 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨2 * (K + 4) + (j - 1), by omega⟩, ch, 1)
  move_bound := fun q ch => by
    dsimp only
    by_cases h1 : q.val < K + 4
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (q.val = K + 3 && ch) = true <;> simp [h2]
    · by_cases h2 : q.val < 2 * (K + 4)
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : q.val - (K + 4) < K + 2
        · simp [h3]
        · by_cases h4 : q.val - (K + 4) = K + 2 <;> simp [h3, h4]
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : q.val - 2 * (K + 4) = 0
        · cases ch <;> simp [h3]
        · simp [h3]

private theorem negPeelAdvance_runsWithin {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool)
    (pos : ℕ → Bool) (k : ℕ) :
    (negPeelAdvance K (pos (k + 1))).RunsWithin (6 * (K + 4) * (k + 2))
      (-1) (rmRawTape regs mem (peelSave pos k) (some k) (peelPos pos (k + 1)))
      (-1) (peelTape regs mem pos (k + 1)) := by
  have hS : 0 < K + 4 := by omega
  have hNS : (negPeelAdvance K (pos (k + 1))).numStates = 3 * (K + 4) := rfl
  let tp₀ := rmRawTape regs mem (peelSave pos k) (some k) (peelPos pos (k + 1))
  let idx_hit := k * (K + 4) + (K + 3)
  let tp₁ : ℤ → Bool := fun i => if i = negCell idx_hit then false else tp₀ i
  let idx_save := (k + 1) * (K + 4) + (K + 2)
  let tp₂ : ℤ → Bool := fun i => if i = negCell idx_save then pos (k + 1) else tp₁ i
  let idx_new := (k + 1) * (K + 4) + (K + 3)
  have htp_final : (fun i => if i = negCell idx_new then true else tp₂ i) =
      peelTape regs mem pos (k + 1) := by
    funext i
    by_cases hp : 0 ≤ i
    · have h1 : i ≠ negCell idx_new := by have := negCell_lt_zero idx_new; omega
      have h2 : i ≠ negCell idx_save := by have := negCell_lt_zero idx_save; omega
      have h3 : i ≠ negCell idx_hit := by have := negCell_lt_zero idx_hit; omega
      simp [tp₂, tp₁, tp₀, peelTape, rmRawTape, hp, h1, h2, h3]
    · have hi_eq : i = negCell (-1 - i).toNat := by unfold negCell; omega
      set u := (-1 - i).toNat
      have hu_eq : u = (u / (K + 4)) * (K + 4) + (u % (K + 4)) := by
        have := (Nat.div_add_mod u (K + 4)).symm; linarith
      dsimp only [tp₂, tp₁, tp₀, peelTape]
      rw [hi_eq, hu_eq]
      set sl := u / (K + 4)
      set tr := u % (K + 4)
      have htr : tr < K + 4 := Nat.mod_lt u hS
      have hnew_iff := negCell_slot_tr_eq_iff sl tr (k + 1) (K + 3) htr (by omega)
      have hsave_iff := negCell_slot_tr_eq_iff sl tr (k + 1) (K + 2) htr (by omega)
      have hhit_iff := negCell_slot_tr_eq_iff sl tr k (K + 3) htr (by omega)
      rw [rmRawTape_neg _ _ _ _ _ sl tr htr, rmRawTape_neg _ _ _ _ _ sl tr htr]
      by_cases hn : sl = k + 1 ∧ tr = K + 3
      · rw [ite_eq_left (hnew_iff.mpr hn), hn.1, hn.2]
        have hnotle : ¬ (K + 3 ≤ K) := by omega
        simp [hnotle]
      · rw [ite_eq_right (fun h => hn (hnew_iff.mp h))]
        by_cases hs : sl = k + 1 ∧ tr = K + 2
        · rw [ite_eq_left (hsave_iff.mpr hs), hs.1, hs.2]
          have hnotle : ¬ (K + 2 ≤ K) := by omega
          simp [hnotle, peelSave]
        · rw [ite_eq_right (fun h => hs (hsave_iff.mp h))]
          by_cases hh : sl = k ∧ tr = K + 3
          · rw [ite_eq_left (hhit_iff.mpr hh), hh.1, hh.2]
            have hnotle : ¬ (K + 3 ≤ K) := by omega
            simp [hnotle]
          · rw [ite_eq_right (fun h => hh (hhit_iff.mp h))]
            by_cases h0 : tr = 0
            · simp [h0]
            · by_cases hle : tr ≤ K
              · simp [h0, hle]
              · by_cases h1 : tr = K + 1
                · simp [h1]
                · by_cases h2 : tr = K + 2
                  · have hsl : sl ≠ k + 1 := fun h => hs ⟨h, h2⟩
                    by_cases hle_k : sl ≤ k
                    · have hle_k1 : sl ≤ k + 1 := by omega
                      simp [h2, peelSave, hle_k, hle_k1]
                    · have hnot_k1 : ¬ (sl ≤ k + 1) := by omega
                      simp [h2, peelSave, hle_k, hnot_k1]
                  · have htr3 : tr = K + 3 := by omega
                    have hsl1 : sl ≠ k + 1 := fun h => hn ⟨h, htr3⟩
                    have hsl0 : sl ≠ k := fun h => hh ⟨h, htr3⟩
                    simp [h0, hle, h1, h2, hsl0, hsl1]
  let t1 := idx_hit + 1 + (K + 2) + 1 + 1
  let t2 := (k + 1) * (K + 4) + (K + 2) + 1
  have hbound : t1 + t2 ≤ 6 * (K + 4) * (k + 2) := by dsimp only [t1, t2, idx_hit]; nlinarith
  refine ⟨t1 + t2, hbound, fun M emb hemb => ?_⟩
  let w : Fin (K + 4) → Fin M.numStates :=
    fun j => emb ⟨j.val, by have := j.isLt; omega⟩
  have hseek := seekLeft_run hS M w tp₀ 0 idx_hit fun u hu => by
    simp only [zero_add]; dsimp only [w]
    have hmod_lt : u % (K + 4) < K + 4 := Nat.mod_lt u hS
    have he := hemb ⟨u % (K + 4), by omega⟩ (tp₀ (negCell u))
    rw [he]
    dsimp only [negPeelAdvance]; simp only [hmod_lt, ↓reduceIte]
    have hnot_hit : ¬ (u % (K + 4) = K + 3 && tp₀ (negCell u)) = true := by
      intro hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hu_eq : u = (u / (K + 4)) * (K + 4) + (K + 3) := by
        linarith [Nat.div_add_mod u (K + 4), hcond.1]
      have htp_u := hcond.2
      rw [hu_eq] at htp_u; dsimp only [tp₀] at htp_u
      rw [rmRawTape_neg _ _ _ _ _ (u / (K + 4)) (K + 3) (by omega)] at htp_u
      have hnotle : ¬ (K + 3 ≤ K) := by omega
      have hne1 : K + 3 ≠ K + 1 := by omega
      have hne2 : K + 3 ≠ K + 2 := by omega
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, hnotle, hne1, hne2,
        ↓reduceIte, decide_eq_true_eq] at htp_u
      have : u = idx_hit := by dsimp only [idx_hit]; rw [hu_eq, htp_u]
      omega
    simp only [hnot_hit, Bool.false_eq_true, ↓reduceIte]
    have hmod_add : (u % (K + 4) + 1) % (K + 4) = (u + 1) % (K + 4) := by simp [Nat.add_mod]
    exact tm_tr_eq (congrArg emb (Fin.ext hmod_add)) rfl rfl
  simp only [zero_add] at hseek
  have hhit_mod : idx_hit % (K + 4) = K + 3 := by
    dsimp only [idx_hit]; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hhit_tp : tp₀ (negCell idx_hit) = true := by
    dsimp only [tp₀, idx_hit]; rw [rmRawTape_neg _ _ _ _ _ k (K + 3) (by omega)]
    have hnotle : ¬ (K + 3 ≤ K) := by omega
    simp [hnotle]
  have hstep_hit : M.run 1
      { state := w ⟨idx_hit % (K + 4), Nat.mod_lt _ hS⟩, head := negCell idx_hit, tape := tp₀ } =
      { state := emb ⟨K + 4, by omega⟩, head := negCell (idx_hit + 1), tape := tp₁ } := by
    rw [detTM_step_eq]; dsimp only [w]
    have he := hemb ⟨idx_hit % (K + 4), by have := Nat.mod_lt idx_hit hS; omega⟩ (tp₀ (negCell idx_hit))
    rw [he]
    have hltS : K + 3 < K + 4 := by omega
    dsimp only [negPeelAdvance]
    simp only [hhit_mod, hltS, hhit_tp, decide_true, Bool.and_self, ↓reduceIte]
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (negCell_sub_one idx_hit) rfl
  have hshift : ∀ c (hc : c ≤ K + 2),
      M.run c { state := emb ⟨K + 4, by omega⟩, head := negCell (idx_hit + 1), tape := tp₁ } =
        { state := emb ⟨(K + 4) + c, by omega⟩, head := negCell (idx_hit + 1 + c), tape := tp₁ } := by
    intro c
    induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro hc
      rw [detTM_run_add' M c 1, ih (by omega), detTM_step_eq]
      have he := hemb ⟨(K + 4) + c, by omega⟩ (tp₁ (negCell (idx_hit + 1 + c)))
      rw [he]
      have h1 : ¬ ((K + 4) + c < K + 4) := by omega
      have h2 : (K + 4) + c < 2 * (K + 4) := by omega
      have h3 : (K + 4) + c - (K + 4) < K + 2 := by omega
      dsimp only [negPeelAdvance]; simp only [h1, h2, h3, ↓reduceIte, tape_noop_write]
      exact tm_cfg_eq (congrArg emb (Fin.ext (by dsimp only; omega)))
        (by unfold negCell; omega) rfl
  have hidx_save_eq : idx_hit + 1 + (K + 2) = idx_save := by dsimp only [idx_hit, idx_save]; ring
  have hwrite_save : M.run 1
      { state := emb ⟨(K + 4) + (K + 2), by omega⟩, head := negCell idx_save, tape := tp₁ } =
      { state := emb ⟨(K + 4) + (K + 3), by omega⟩, head := negCell idx_new, tape := tp₂ } := by
    rw [detTM_step_eq]
    have he := hemb ⟨(K + 4) + (K + 2), by omega⟩ (tp₁ (negCell idx_save))
    rw [he]
    have h1 : ¬ ((K + 4) + (K + 2) < K + 4) := by omega
    have h2 : (K + 4) + (K + 2) < 2 * (K + 4) := by omega
    have h4 : (K + 4) + (K + 2) - (K + 4) = K + 2 := by omega
    dsimp only [negPeelAdvance]; simp only [h1, h2, h4, lt_self_iff_false, ↓reduceIte]
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (by dsimp only [idx_save, idx_new]; unfold negCell; omega) rfl
  have hwrite_new : M.run 1
      { state := emb ⟨(K + 4) + (K + 3), by omega⟩, head := negCell idx_new, tape := tp₂ } =
      { state := emb ⟨2 * (K + 4) + (K + 2), by omega⟩,
        head := negCell ((k + 1) * (K + 4) + (K + 2)), tape := peelTape regs mem pos (k + 1) } := by
    rw [detTM_step_eq]
    have he := hemb ⟨(K + 4) + (K + 3), by omega⟩ (tp₂ (negCell idx_new))
    rw [he]
    have h1 : ¬ ((K + 4) + (K + 3) < K + 4) := by omega
    have h2 : (K + 4) + (K + 3) < 2 * (K + 4) := by omega
    have h3 : ¬ ((K + 4) + (K + 3) - (K + 4) < K + 2) := by omega
    have h4 : (K + 4) + (K + 3) - (K + 4) ≠ K + 2 := by omega
    dsimp only [negPeelAdvance]; simp only [h1, h2, h3, h4, ↓reduceIte]
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl))
      (by dsimp only [idx_new]; unfold negCell; omega) htp_final
  let g : Fin (K + 4) → Fin M.numStates := fun j => emb ⟨2 * (K + 4) + j.val, by have := j.isLt; omega⟩
  have hhome := goHome_run hS M g (emb (Fin.last (negPeelAdvance K (pos (k + 1))).numStates))
    (fun j ch => by
      dsimp only [g]
      have he := hemb ⟨2 * (K + 4) + j.val, by have := j.isLt; omega⟩ ch
      rw [he]
      have h1 : ¬ (2 * (K + 4) + j.val < K + 4) := by omega
      have h2 : ¬ (2 * (K + 4) + j.val < 2 * (K + 4)) := by omega
      dsimp only [negPeelAdvance]; simp only [h1, h2, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · have hsub0 : 2 * (K + 4) + j.val - 2 * (K + 4) = 0 := by omega
        rw [ite_eq_left hsub0, ite_eq_left hj0]
        cases ch
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
        · simp only [↓reduceIte]
          exact tm_tr_eq (congrArg emb (Fin.ext (by simp [Fin.last]))) rfl rfl
      · have hsub_ne : 2 * (K + 4) + j.val - 2 * (K + 4) ≠ 0 := by omega
        rw [ite_eq_right hsub_ne, ite_eq_right hj0]
        exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
    (peelTape regs mem pos (k + 1)) (fun slot => rmRawTape_track0 _ _ _ _ _ slot)
    ((k + 1) * (K + 4) + (K + 2))
  have hmod2 : ((k + 1) * (K + 4) + (K + 2)) % (K + 4) = K + 2 := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hg_eq : g ⟨((k + 1) * (K + 4) + (K + 2)) % (K + 4), Nat.mod_lt _ hS⟩ =
      emb ⟨2 * (K + 4) + (K + 2), by omega⟩ := congrArg emb (Fin.ext (by dsimp only; rw [hmod2]))
  rw [hg_eq] at hhome
  rw [detTM_run_add' M t1 t2]; dsimp only [t1, t2]
  rw [detTM_run_add' M (idx_hit + 1 + (K + 2) + 1) 1,
      detTM_run_add' M (idx_hit + 1 + (K + 2)) 1,
      detTM_run_add' M (idx_hit + 1) (K + 2),
      detTM_run_add' M idx_hit 1]
  have hinit : ({ state := emb ⟨0, Nat.zero_lt_succ _⟩, head := -1, tape := tp₀ } : TMConfig M) =
      { state := w ⟨0 % (K + 4), Nat.mod_lt 0 hS⟩, head := negCell 0, tape := tp₀ } := by
    simp [w, negCell_zero]
  rw [hinit, hseek, hstep_hit, hshift (K + 2) le_rfl, hidx_save_eq, hwrite_save, hwrite_new, hhome]

/-- Advance peel depth `k ↦ k + 1` (`peelTape regs mem pos k ↦ peelTape regs mem pos (k + 1)`). -/
def microPeelAdvance (K : ℕ) : SubTM :=
  SubTM.ite posPeelAdvanceTest (negPeelAdvance K true) (negPeelAdvance K false)

theorem microPeelAdvance_runsWithin {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool)
    (pos : ℕ → Bool) (k : ℕ) :
    (microPeelAdvance K).RunsWithin (8 * (K + 4) * (k + 2))
      (-1) (peelTape regs mem pos k) (-1) (peelTape regs mem pos (k + 1)) := by
  have hp : posPeelAdvanceTest.RunsWithin (2 * k + 5) (-1) (peelTape regs mem pos k)
      (pos (k + 1)) (-1) (rmRawTape regs mem (peelSave pos k) (some k) (peelPos pos (k + 1))) :=
    ⟨2 * k + 5, le_rfl, posPeelAdvanceTest_runsIn regs mem pos k⟩
  have hn := negPeelAdvance_runsWithin regs mem pos k
  have hbound : (2 * k + 5) + 6 * (K + 4) * (k + 2) ≤ 8 * (K + 4) * (k + 2) := by nlinarith
  cases hb : pos (k + 1)
  · rw [hb] at hp hn; exact (SubTM.ite_runsWithin_false hp hn).mono hbound
  · rw [hb] at hp hn; exact (SubTM.ite_runsWithin_true hp hn).mono hbound

/-- Peel positive tape to `regs rAddr` (`rmTape regs mem pos ↦ peelTape regs mem pos (regs rAddr)`). -/
def peelToReg {K : ℕ} (rAddr : Fin K) : SubTM :=
  (microPeelInit K).seq (SubTM.whileLoop (microScratchLtReg rAddr) (microPeelAdvance K))

private theorem peelWhile_runsWithin {K : ℕ} (rAddr : Fin K) (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) :
    ∀ (rem k : ℕ), k + rem = regs rAddr →
      (SubTM.whileLoop (microScratchLtReg rAddr) (microPeelAdvance K)).RunsWithin
        (14 * (K + 4) * (regs rAddr + 2) * (rem + 1))
        (-1) (peelTape regs mem pos k) (-1) (peelTape regs mem pos (regs rAddr)) := by
  intro rem
  induction rem with
  | zero =>
    intro k hk
    have hk_eq : k = regs rAddr := by omega
    subst hk_eq
    have ht := microScratchLtReg_runsWithin rAddr regs mem pos (regs rAddr)
    simp only [lt_self_iff_false, decide_false] at ht
    refine (SubTM.whileLoop_runsWithin_false ht).mono ?_
    nlinarith
  | succ rem ih =>
    intro k hk
    have hlt : k < regs rAddr := by omega
    have ht := microScratchLtReg_runsWithin rAddr regs mem pos k
    rw [decide_eq_true hlt] at ht
    have hb := microPeelAdvance_runsWithin regs mem pos k
    have hrest := ih (k + 1) (by omega)
    refine (SubTM.whileLoop_runsWithin_step ht hb hrest).mono ?_
    have hk_le : k ≤ regs rAddr := by omega
    nlinarith

theorem peelToReg_runsWithin {K : ℕ} (rAddr : Fin K) (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (peelToReg rAddr).RunsWithin (15 * (K + 4) * (regs rAddr + 2) ^ 2)
      (-1) (rmTape regs mem pos) (-1) (peelTape regs mem pos (regs rAddr)) := by
  have h1 := microPeelInit_runsWithin regs mem pos
  have h2 := peelWhile_runsWithin rAddr regs mem pos (regs rAddr) 0 (by omega)
  refine (SubTM.seq_runsWithin h1 h2).mono ?_
  nlinarith

/-- Non-destructively read `save[k] = pos k` at the `scratch` slot on `peelTape regs mem pos k`. -/
def microReadSaveAtScratch (K : ℕ) : TestTM where
  numStates := 3 * (K + 4) + 1
  hStates := by omega
  delta := fun q ch =>
    if q.val < K + 4 then
      let j := q.val
      if j = K + 3 && ch then
        (⟨3 * (K + 4), by omega⟩, ch, 1)
      else
        (⟨(j + 1) % (K + 4), by have := Nat.mod_lt (j + 1) (by omega : 0 < K + 4); omega⟩, ch, -1)
    else if q.val < 2 * (K + 4) then
      let j := q.val - (K + 4)
      if j = 0 then
        if ch then (⟨3 * (K + 4) + 1, by omega⟩, ch, 0)
        else (⟨(K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨(K + 4) + (j - 1), by omega⟩, ch, 1)
    else if q.val < 3 * (K + 4) then
      let j := q.val - 2 * (K + 4)
      if j = 0 then
        if ch then (⟨3 * (K + 4) + 2, by omega⟩, ch, 0)
        else (⟨2 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨2 * (K + 4) + (j - 1), by omega⟩, ch, 1)
    else
      if ch then
        (⟨(K + 4) + (K + 1), by omega⟩, ch, 1)
      else
        (⟨2 * (K + 4) + (K + 1), by omega⟩, ch, 1)
  move_bound := fun q ch => by
    dsimp only
    by_cases h1 : q.val < K + 4
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (q.val = K + 3 && ch) = true <;> simp [h2]
    · by_cases h2 : q.val < 2 * (K + 4)
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : q.val - (K + 4) = 0
        · cases ch <;> simp [h3]
        · simp [h3]
      · by_cases h3 : q.val < 3 * (K + 4)
        · simp only [h1, h2, h3, ↓reduceIte]
          by_cases h4 : q.val - 2 * (K + 4) = 0
          · cases ch <;> simp [h4]
          · simp [h4]
        · cases ch <;> simp [h1, h2, h3]

theorem microReadSaveAtScratch_runsWithin {K : ℕ} (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) (k : ℕ) :
    (microReadSaveAtScratch K).RunsWithin (6 * (K + 4) * (k + 1))
      (-1) (peelTape regs mem pos k) (pos k) (-1) (peelTape regs mem pos k) := by
  have hS : 0 < K + 4 := by omega
  let tp₀ := peelTape regs mem pos k
  let idx_hit := k * (K + 4) + (K + 3)
  let idx_save := k * (K + 4) + (K + 2)
  let t1 := idx_hit + 1 + 1
  let t2 := k * (K + 4) + (K + 1) + 1
  have hbound : t1 + t2 ≤ 6 * (K + 4) * (k + 1) := by dsimp only [t1, t2, idx_hit]; nlinarith
  refine ⟨t1 + t2, hbound, fun M emb hemb => ?_⟩
  let w : Fin (K + 4) → Fin M.numStates :=
    fun j => emb ⟨j.val, by have := j.isLt; dsimp only [microReadSaveAtScratch]; omega⟩
  have hseek := seekLeft_run hS M w tp₀ 0 idx_hit fun u hu => by
    simp only [zero_add]; dsimp only [w]
    have hmod_lt : u % (K + 4) < K + 4 := Nat.mod_lt u hS
    have he := hemb ⟨u % (K + 4), by dsimp only [microReadSaveAtScratch]; omega⟩ (tp₀ (negCell u))
    rw [he]; dsimp only [microReadSaveAtScratch]; simp only [hmod_lt, ↓reduceIte]
    have hnot_hit : ¬ (u % (K + 4) = K + 3 && tp₀ (negCell u)) = true := by
      intro hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hu_eq : u = (u / (K + 4)) * (K + 4) + (K + 3) := by
        linarith [Nat.div_add_mod u (K + 4), hcond.1]
      have htp_u := hcond.2
      rw [hu_eq] at htp_u; dsimp only [tp₀, peelTape] at htp_u
      rw [rmRawTape_neg _ _ _ _ _ (u / (K + 4)) (K + 3) (by omega)] at htp_u
      have hnotle : ¬ (K + 3 ≤ K) := by omega
      have hne1 : K + 3 ≠ K + 1 := by omega
      have hne2 : K + 3 ≠ K + 2 := by omega
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, hnotle, hne1, hne2,
        ↓reduceIte, decide_eq_true_eq] at htp_u
      have : u = idx_hit := by dsimp only [idx_hit]; rw [hu_eq, htp_u]
      omega
    simp only [hnot_hit, Bool.false_eq_true, ↓reduceIte]
    have hmod_add : (u % (K + 4) + 1) % (K + 4) = (u + 1) % (K + 4) := by simp [Nat.add_mod]
    exact tm_tr_eq (congrArg emb (Fin.ext hmod_add)) rfl rfl
  simp only [zero_add] at hseek
  have hhit_mod : idx_hit % (K + 4) = K + 3 := by
    dsimp only [idx_hit]; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hhit_tp : tp₀ (negCell idx_hit) = true := by
    dsimp only [tp₀, peelTape, idx_hit]; rw [rmRawTape_neg _ _ _ _ _ k (K + 3) (by omega)]
    have hnotle : ¬ (K + 3 ≤ K) := by omega
    simp [hnotle]
  have hstep_hit : M.run 1
      { state := w ⟨idx_hit % (K + 4), Nat.mod_lt _ hS⟩, head := negCell idx_hit, tape := tp₀ } =
      { state := emb ⟨3 * (K + 4), by dsimp only [microReadSaveAtScratch]; omega⟩,
        head := negCell idx_save, tape := tp₀ } := by
    rw [detTM_step_eq]; dsimp only [w]
    have he := hemb ⟨idx_hit % (K + 4),
      by have := Nat.mod_lt idx_hit hS; dsimp only [microReadSaveAtScratch]; omega⟩ (tp₀ (negCell idx_hit))
    rw [he]
    have hltS : K + 3 < K + 4 := by omega
    dsimp only [microReadSaveAtScratch]
    simp only [hhit_mod, hltS, hhit_tp, decide_true, Bool.and_self, ↓reduceIte]
    have htp_same : (fun i => if i = negCell idx_hit then true else tp₀ i) = tp₀ := by
      funext i; by_cases hi : i = negCell idx_hit <;> simp [hi, hhit_tp]
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl))
      (by dsimp only [idx_hit, idx_save]; unfold negCell; omega) htp_same
  have htp_save : tp₀ (negCell idx_save) = pos k := by
    dsimp only [tp₀, peelTape, idx_save]; rw [rmRawTape_neg _ _ _ _ _ k (K + 2) (by omega)]
    have hnotle : ¬ (K + 2 ≤ K) := by omega
    simp [hnotle, peelSave]
  have hmod1 : (k * (K + 4) + (K + 1)) % (K + 4) = K + 1 := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hinit : ({ state := emb ⟨0, by omega⟩, head := -1, tape := tp₀ } : TMConfig M) =
      { state := w ⟨0 % (K + 4), Nat.mod_lt 0 hS⟩, head := negCell 0, tape := tp₀ } := by
    simp [w, negCell_zero]
  cases hpk : pos k
  · have hread : M.run 1
        { state := emb ⟨3 * (K + 4), by dsimp only [microReadSaveAtScratch]; omega⟩,
          head := negCell idx_save, tape := tp₀ } =
        { state := emb ⟨2 * (K + 4) + (K + 1), by dsimp only [microReadSaveAtScratch]; omega⟩,
          head := negCell (k * (K + 4) + (K + 1)), tape := tp₀ } := by
      rw [detTM_step_eq]
      have he := hemb ⟨3 * (K + 4), by dsimp only [microReadSaveAtScratch]; omega⟩ (tp₀ (negCell idx_save))
      rw [he]
      have h1 : ¬ (3 * (K + 4) < K + 4) := by omega
      have h2 : ¬ (3 * (K + 4) < 2 * (K + 4)) := by omega
      have h3 : ¬ (3 * (K + 4) < 3 * (K + 4)) := by omega
      dsimp only [microReadSaveAtScratch]
      simp only [h1, h2, h3, htp_save, hpk, Bool.false_eq_true, ↓reduceIte]
      have htp_same : (fun i => if i = negCell idx_save then false else tp₀ i) = tp₀ := by
        funext i; by_cases hi : i = negCell idx_save <;> simp [hi, htp_save, hpk]
      exact tm_cfg_eq (congrArg emb (Fin.ext rfl))
        (by dsimp only [idx_save]; unfold negCell; omega) htp_same
    let g : Fin (K + 4) → Fin M.numStates :=
      fun j => emb ⟨2 * (K + 4) + j.val, by have := j.isLt; dsimp only [microReadSaveAtScratch]; omega⟩
    have hhome := goHome_run hS M g (emb ((microReadSaveAtScratch K).exitFin false))
      (fun j ch => by
        dsimp only [g]
        have he := hemb ⟨2 * (K + 4) + j.val,
          by have := j.isLt; dsimp only [microReadSaveAtScratch]; omega⟩ ch
        rw [he]
        have h1 : ¬ (2 * (K + 4) + j.val < K + 4) := by omega
        have h2 : ¬ (2 * (K + 4) + j.val < 2 * (K + 4)) := by omega
        have h3 : 2 * (K + 4) + j.val < 3 * (K + 4) := by omega
        dsimp only [microReadSaveAtScratch]; simp only [h1, h2, h3, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hsub0 : 2 * (K + 4) + j.val - 2 * (K + 4) = 0 := by omega
          rw [ite_eq_left hsub0, ite_eq_left hj0]
          cases ch
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
          · simp only [↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only [TestTM.exitFin, microReadSaveAtScratch]; simp))) rfl rfl
        · have hsub_ne : 2 * (K + 4) + j.val - 2 * (K + 4) ≠ 0 := by omega
          rw [ite_eq_right hsub_ne, ite_eq_right hj0]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
      tp₀ (fun slot => rmRawTape_track0 _ _ _ _ _ slot) (k * (K + 4) + (K + 1))
    have hg_eq : g ⟨(k * (K + 4) + (K + 1)) % (K + 4), Nat.mod_lt _ hS⟩ =
        emb ⟨2 * (K + 4) + (K + 1), by dsimp only [microReadSaveAtScratch]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only; rw [hmod1]))
    rw [hg_eq] at hhome
    rw [detTM_run_add' M t1 t2]; dsimp only [t1, t2]
    rw [detTM_run_add' M (idx_hit + 1) 1, detTM_run_add' M idx_hit 1,
        hinit, hseek, hstep_hit, hread, hhome]
  · have hread : M.run 1
        { state := emb ⟨3 * (K + 4), by dsimp only [microReadSaveAtScratch]; omega⟩,
          head := negCell idx_save, tape := tp₀ } =
        { state := emb ⟨(K + 4) + (K + 1), by dsimp only [microReadSaveAtScratch]; omega⟩,
          head := negCell (k * (K + 4) + (K + 1)), tape := tp₀ } := by
      rw [detTM_step_eq]
      have he := hemb ⟨3 * (K + 4), by dsimp only [microReadSaveAtScratch]; omega⟩ (tp₀ (negCell idx_save))
      rw [he]
      have h1 : ¬ (3 * (K + 4) < K + 4) := by omega
      have h2 : ¬ (3 * (K + 4) < 2 * (K + 4)) := by omega
      have h3 : ¬ (3 * (K + 4) < 3 * (K + 4)) := by omega
      dsimp only [microReadSaveAtScratch]
      simp only [h1, h2, h3, htp_save, hpk, ↓reduceIte]
      have htp_same : (fun i => if i = negCell idx_save then true else tp₀ i) = tp₀ := by
        funext i; by_cases hi : i = negCell idx_save <;> simp [hi, htp_save, hpk]
      exact tm_cfg_eq (congrArg emb (Fin.ext rfl))
        (by dsimp only [idx_save]; unfold negCell; omega) htp_same
    let g : Fin (K + 4) → Fin M.numStates :=
      fun j => emb ⟨(K + 4) + j.val, by have := j.isLt; dsimp only [microReadSaveAtScratch]; omega⟩
    have hhome := goHome_run hS M g (emb ((microReadSaveAtScratch K).exitFin true))
      (fun j ch => by
        dsimp only [g]
        have he := hemb ⟨(K + 4) + j.val,
          by have := j.isLt; dsimp only [microReadSaveAtScratch]; omega⟩ ch
        rw [he]
        have h1 : ¬ ((K + 4) + j.val < K + 4) := by omega
        have h2 : (K + 4) + j.val < 2 * (K + 4) := by omega
        dsimp only [microReadSaveAtScratch]; simp only [h1, h2, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hsub0 : (K + 4) + j.val - (K + 4) = 0 := by omega
          rw [ite_eq_left hsub0, ite_eq_left hj0]
          cases ch
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
          · simp only [↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only [TestTM.exitFin, microReadSaveAtScratch]; simp))) rfl rfl
        · have hsub_ne : (K + 4) + j.val - (K + 4) ≠ 0 := by omega
          rw [ite_eq_right hsub_ne, ite_eq_right hj0]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
      tp₀ (fun slot => rmRawTape_track0 _ _ _ _ _ slot) (k * (K + 4) + (K + 1))
    have hg_eq : g ⟨(k * (K + 4) + (K + 1)) % (K + 4), Nat.mod_lt _ hS⟩ =
        emb ⟨(K + 4) + (K + 1), by dsimp only [microReadSaveAtScratch]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only; rw [hmod1]))
    rw [hg_eq] at hhome
    rw [detTM_run_add' M t1 t2]; dsimp only [t1, t2]
    rw [detTM_run_add' M (idx_hit + 1) 1, detTM_run_add' M idx_hit 1,
        hinit, hseek, hstep_hit, hread, hhome]

/-- Non-destructively test `0 < k` on `peelTape regs mem pos k`. -/
def microScratchPosTest (K : ℕ) : TestTM where
  numStates := 3 * (K + 4)
  hStates := by omega
  delta := fun q ch =>
    if q.val < K + 3 then
      (⟨q.val + 1, by omega⟩, ch, -1)
    else if q.val = K + 3 then
      if ch then
        (⟨2 * (K + 4) + (K + 2), by omega⟩, ch, 1)
      else
        (⟨(K + 4) + (K + 2), by omega⟩, ch, 1)
    else if q.val < 2 * (K + 4) then
      let j := q.val - (K + 4)
      if j = 0 then
        if ch then (⟨3 * (K + 4), by omega⟩, ch, 0)
        else (⟨(K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨(K + 4) + (j - 1), by omega⟩, ch, 1)
    else
      let j := q.val - 2 * (K + 4)
      if j = 0 then
        if ch then (⟨3 * (K + 4) + 1, by omega⟩, ch, 0)
        else (⟨2 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨2 * (K + 4) + (j - 1), by omega⟩, ch, 1)
  move_bound := fun q ch => by
    dsimp only
    by_cases h1 : q.val < K + 3
    · simp [h1]
    · by_cases h2 : q.val = K + 3
      · cases ch <;> simp [h2]
      · by_cases h3 : q.val < 2 * (K + 4)
        · simp only [h1, h2, h3, ↓reduceIte]
          by_cases h4 : q.val - (K + 4) = 0
          · cases ch <;> simp [h4]
          · simp [h4]
        · simp only [h1, h2, h3, ↓reduceIte]
          by_cases h4 : q.val - 2 * (K + 4) = 0
          · cases ch <;> simp [h4]
          · simp [h4]

theorem microScratchPosTest_runsWithin {K : ℕ} (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) (k : ℕ) :
    (microScratchPosTest K).RunsWithin (3 * (K + 4))
      (-1) (peelTape regs mem pos k) (decide (0 < k)) (-1) (peelTape regs mem pos k) := by
  have hS : 0 < K + 4 := by omega
  let tp₀ := peelTape regs mem pos k
  let total := (K + 3) + 1 + (K + 3)
  refine ⟨total, by dsimp only [total]; omega, fun M emb hemb => ?_⟩
  have hwalk : ∀ j (hj : j ≤ K + 3),
      M.run j { state := emb ⟨0, by omega⟩, head := negCell 0, tape := tp₀ } =
        { state := emb ⟨j, by dsimp only [microScratchPosTest]; omega⟩, head := negCell j, tape := tp₀ } := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [detTM_run_add' M j 1, ih (by omega), detTM_step_eq]
      have he := hemb ⟨j, by dsimp only [microScratchPosTest]; omega⟩ (tp₀ (negCell j))
      rw [he]
      have hlt : j < K + 3 := by omega
      dsimp only [microScratchPosTest]
      simp only [hlt, ↓reduceIte, tape_noop_write, negCell_sub_one]
  have htp_s0 : tp₀ (negCell (K + 3)) = decide (0 = k) := by
    dsimp only [tp₀, peelTape]
    have h0 : K + 3 = 0 * (K + 4) + (K + 3) := by simp
    rw [h0, rmRawTape_neg _ _ _ _ _ 0 (K + 3) (by omega)]
    have hnotle : ¬ (K + 3 ≤ K) := by omega
    simp [hnotle]
  have hmod2 : (K + 2) % (K + 4) = K + 2 := Nat.mod_eq_of_lt (by omega)
  have hinit : ({ state := emb ⟨0, by omega⟩, head := -1, tape := tp₀ } : TMConfig M) =
      { state := emb ⟨0, by omega⟩, head := negCell 0, tape := tp₀ } := rfl
  by_cases hk : 0 < k
  · rw [decide_eq_true hk]
    have h0k : decide (0 = k) = false := by simp [show 0 ≠ k by omega]
    have hhit : M.run 1
        { state := emb ⟨K + 3, by dsimp only [microScratchPosTest]; omega⟩,
          head := negCell (K + 3), tape := tp₀ } =
        { state := emb ⟨(K + 4) + (K + 2), by dsimp only [microScratchPosTest]; omega⟩,
          head := negCell (K + 2), tape := tp₀ } := by
      rw [detTM_step_eq]
      have he := hemb ⟨K + 3, by dsimp only [microScratchPosTest]; omega⟩ (tp₀ (negCell (K + 3)))
      rw [he]
      have hnot1 : ¬ (K + 3 < K + 3) := by omega
      dsimp only [microScratchPosTest]
      simp only [hnot1, htp_s0, h0k, Bool.false_eq_true, ↓reduceIte]
      have htp_same : (fun i => if i = negCell (K + 3) then false else tp₀ i) = tp₀ := by
        funext i; by_cases hi : i = negCell (K + 3) <;> simp [hi, htp_s0, h0k]
      exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (by unfold negCell; omega) htp_same
    let g : Fin (K + 4) → Fin M.numStates :=
      fun j => emb ⟨(K + 4) + j.val, by have := j.isLt; dsimp only [microScratchPosTest]; omega⟩
    have hhome := goHome_run hS M g (emb ((microScratchPosTest K).exitFin true))
      (fun j ch => by
        dsimp only [g]
        have he := hemb ⟨(K + 4) + j.val, by have := j.isLt; dsimp only [microScratchPosTest]; omega⟩ ch
        rw [he]
        have h1 : ¬ ((K + 4) + j.val < K + 3) := by omega
        have h2 : (K + 4) + j.val ≠ K + 3 := by omega
        have h3 : (K + 4) + j.val < 2 * (K + 4) := by omega
        dsimp only [microScratchPosTest]; simp only [h1, h2, h3, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hsub0 : (K + 4) + j.val - (K + 4) = 0 := by omega
          rw [ite_eq_left hsub0, ite_eq_left hj0]
          cases ch
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
          · simp only [↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only [TestTM.exitFin, microScratchPosTest]; simp))) rfl rfl
        · have hsub_ne : (K + 4) + j.val - (K + 4) ≠ 0 := by omega
          rw [ite_eq_right hsub_ne, ite_eq_right hj0]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
      tp₀ (fun slot => rmRawTape_track0 _ _ _ _ _ slot) (K + 2)
    have hg_eq : g ⟨(K + 2) % (K + 4), Nat.mod_lt _ hS⟩ =
        emb ⟨(K + 4) + (K + 2), by dsimp only [microScratchPosTest]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only; rw [hmod2]))
    rw [hg_eq] at hhome
    dsimp only [total]
    rw [detTM_run_add' M ((K + 3) + 1) (K + 3), detTM_run_add' M (K + 3) 1,
        hinit, hwalk (K + 3) le_rfl, hhit, hhome]
  · rw [decide_eq_false hk]
    have h0k : decide (0 = k) = true := by simp [show k = 0 by omega]
    have hhit : M.run 1
        { state := emb ⟨K + 3, by dsimp only [microScratchPosTest]; omega⟩,
          head := negCell (K + 3), tape := tp₀ } =
        { state := emb ⟨2 * (K + 4) + (K + 2), by dsimp only [microScratchPosTest]; omega⟩,
          head := negCell (K + 2), tape := tp₀ } := by
      rw [detTM_step_eq]
      have he := hemb ⟨K + 3, by dsimp only [microScratchPosTest]; omega⟩ (tp₀ (negCell (K + 3)))
      rw [he]
      have hnot1 : ¬ (K + 3 < K + 3) := by omega
      dsimp only [microScratchPosTest]
      simp only [hnot1, htp_s0, h0k, ↓reduceIte]
      have htp_same : (fun i => if i = negCell (K + 3) then true else tp₀ i) = tp₀ := by
        funext i; by_cases hi : i = negCell (K + 3) <;> simp [hi, htp_s0, h0k]
      exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (by unfold negCell; omega) htp_same
    let g : Fin (K + 4) → Fin M.numStates :=
      fun j => emb ⟨2 * (K + 4) + j.val, by have := j.isLt; dsimp only [microScratchPosTest]; omega⟩
    have hhome := goHome_run hS M g (emb ((microScratchPosTest K).exitFin false))
      (fun j ch => by
        dsimp only [g]
        have he := hemb ⟨2 * (K + 4) + j.val, by have := j.isLt; dsimp only [microScratchPosTest]; omega⟩ ch
        rw [he]
        have h1 : ¬ (2 * (K + 4) + j.val < K + 3) := by omega
        have h2 : 2 * (K + 4) + j.val ≠ K + 3 := by omega
        have h3 : ¬ (2 * (K + 4) + j.val < 2 * (K + 4)) := by omega
        dsimp only [microScratchPosTest]; simp only [h1, h2, h3, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hsub0 : 2 * (K + 4) + j.val - 2 * (K + 4) = 0 := by omega
          rw [ite_eq_left hsub0, ite_eq_left hj0]
          cases ch
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
          · simp only [↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only [TestTM.exitFin, microScratchPosTest]; simp))) rfl rfl
        · have hsub_ne : 2 * (K + 4) + j.val - 2 * (K + 4) ≠ 0 := by omega
          rw [ite_eq_right hsub_ne, ite_eq_right hj0]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
      tp₀ (fun slot => rmRawTape_track0 _ _ _ _ _ slot) (K + 2)
    have hg_eq : g ⟨(K + 2) % (K + 4), Nat.mod_lt _ hS⟩ =
        emb ⟨2 * (K + 4) + (K + 2), by dsimp only [microScratchPosTest]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only; rw [hmod2]))
    rw [hg_eq] at hhome
    dsimp only [total]
    rw [detTM_run_add' M ((K + 3) + 1) (K + 3), detTM_run_add' M (K + 3) 1,
        hinit, hwalk (K + 3) le_rfl, hhit, hhome]

/-- Negative-tape unstep for `0 < k`: clears `scratch[k]` and `save[k]`, sets `scratch[k-1] := true`,
and returns `pos k`. -/
def negPeelUnstepTest (K : ℕ) : TestTM where
  numStates := 5 * (K + 4)
  hStates := by omega
  delta := fun q ch =>
    if q.val < K + 4 then
      let j := q.val
      if j = K + 3 && ch then
        (⟨K + 4, by omega⟩, false, 1)
      else
        (⟨(j + 1) % (K + 4), by have := Nat.mod_lt (j + 1) (by omega : 0 < K + 4); omega⟩, ch, -1)
    else if q.val = K + 4 then
      if ch then
        (⟨(K + 4) + 1, by omega⟩, false, 1)
      else
        (⟨2 * (K + 4) + 1, by omega⟩, false, 1)
    else if q.val < 2 * (K + 4) then
      let c := q.val - (K + 4)
      if c < K + 3 then
        (⟨(K + 4) + (c + 1), by omega⟩, ch, 1)
      else
        (⟨3 * (K + 4) + (K + 2), by omega⟩, true, 1)
    else if q.val < 3 * (K + 4) then
      let c := q.val - 2 * (K + 4)
      if c < K + 3 then
        (⟨2 * (K + 4) + (c + 1), by omega⟩, ch, 1)
      else
        (⟨4 * (K + 4) + (K + 2), by omega⟩, true, 1)
    else if q.val < 4 * (K + 4) then
      let j := q.val - 3 * (K + 4)
      if j = 0 then
        if ch then (⟨5 * (K + 4), by omega⟩, ch, 0)
        else (⟨3 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨3 * (K + 4) + (j - 1), by omega⟩, ch, 1)
    else
      let j := q.val - 4 * (K + 4)
      if j = 0 then
        if ch then (⟨5 * (K + 4) + 1, by omega⟩, ch, 0)
        else (⟨4 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨4 * (K + 4) + (j - 1), by omega⟩, ch, 1)
  move_bound := fun q ch => by
    dsimp only
    by_cases h1 : q.val < K + 4
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (q.val = K + 3 && ch) = true <;> simp [h2]
    · by_cases h2 : q.val = K + 4
      · cases ch <;> simp [h2]
      · by_cases h3 : q.val < 2 * (K + 4)
        · simp only [h1, h2, h3, ↓reduceIte]
          by_cases h4 : q.val - (K + 4) < K + 3 <;> simp [h4]
        · by_cases h4 : q.val < 3 * (K + 4)
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            by_cases h5 : q.val - 2 * (K + 4) < K + 3 <;> simp [h5]
          · by_cases h5 : q.val < 4 * (K + 4)
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
              by_cases h6 : q.val - 3 * (K + 4) = 0
              · cases ch <;> simp [h6]
              · simp [h6]
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
              by_cases h6 : q.val - 4 * (K + 4) = 0
              · cases ch <;> simp [h6]
              · simp [h6]

private theorem negPeelUnstepTest_runsWithin {K : ℕ} (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) (k : ℕ) (hk : 0 < k) :
    (negPeelUnstepTest K).RunsWithin (6 * (K + 4) * (k + 1))
      (-1) (peelTape regs mem pos k) (pos k)
      (-1) (rmRawTape regs mem (peelSave pos (k - 1)) (some (k - 1)) (peelPos pos k)) := by
  have hS : 0 < K + 4 := by omega
  let tp₀ := peelTape regs mem pos k
  let idx_hit := k * (K + 4) + (K + 3)
  let tp₁ : ℤ → Bool := fun i => if i = negCell idx_hit then false else tp₀ i
  let idx_save := k * (K + 4) + (K + 2)
  let tp₂ : ℤ → Bool := fun i => if i = negCell idx_save then false else tp₁ i
  let idx_new := (k - 1) * (K + 4) + (K + 3)
  let tp_target := rmRawTape regs mem (peelSave pos (k - 1)) (some (k - 1)) (peelPos pos k)
  have htp_final : (fun i => if i = negCell idx_new then true else tp₂ i) = tp_target := by
    funext i
    by_cases hp : 0 ≤ i
    · have h1 : i ≠ negCell idx_new := by have := negCell_lt_zero idx_new; omega
      have h2 : i ≠ negCell idx_save := by have := negCell_lt_zero idx_save; omega
      have h3 : i ≠ negCell idx_hit := by have := negCell_lt_zero idx_hit; omega
      simp [tp₂, tp₁, tp₀, tp_target, peelTape, rmRawTape, hp, h1, h2, h3]
    · have hi_eq : i = negCell (-1 - i).toNat := by unfold negCell; omega
      set u := (-1 - i).toNat
      have hu_eq : u = (u / (K + 4)) * (K + 4) + (u % (K + 4)) := by
        have := (Nat.div_add_mod u (K + 4)).symm; linarith
      dsimp only [tp₂, tp₁, tp₀, tp_target, peelTape]
      rw [hi_eq, hu_eq]
      set sl := u / (K + 4)
      set tr := u % (K + 4)
      have htr : tr < K + 4 := Nat.mod_lt u hS
      have hnew_iff := negCell_slot_tr_eq_iff sl tr (k - 1) (K + 3) htr (by omega)
      have hsave_iff := negCell_slot_tr_eq_iff sl tr k (K + 2) htr (by omega)
      have hhit_iff := negCell_slot_tr_eq_iff sl tr k (K + 3) htr (by omega)
      rw [rmRawTape_neg _ _ _ _ _ sl tr htr, rmRawTape_neg _ _ _ _ _ sl tr htr]
      by_cases hn : sl = k - 1 ∧ tr = K + 3
      · rw [ite_eq_left (hnew_iff.mpr hn), hn.1, hn.2]
        have hnotle : ¬ (K + 3 ≤ K) := by omega
        simp [hnotle]
      · rw [ite_eq_right (fun h => hn (hnew_iff.mp h))]
        by_cases hs : sl = k ∧ tr = K + 2
        · rw [ite_eq_left (hsave_iff.mpr hs), hs.1, hs.2]
          have hnotle : ¬ (K + 2 ≤ K) := by omega
          have hnot_k1 : ¬ (k ≤ k - 1) := by omega
          simp [hnotle, peelSave, hnot_k1]
        · rw [ite_eq_right (fun h => hs (hsave_iff.mp h))]
          by_cases hh : sl = k ∧ tr = K + 3
          · rw [ite_eq_left (hhit_iff.mpr hh), hh.1, hh.2]
            have hnotle : ¬ (K + 3 ≤ K) := by omega
            have hne_km1 : k ≠ k - 1 := by omega
            simp [hnotle, hne_km1]
          · rw [ite_eq_right (fun h => hh (hhit_iff.mp h))]
            by_cases h0 : tr = 0
            · simp [h0]
            · by_cases hle : tr ≤ K
              · simp [h0, hle]
              · by_cases h1 : tr = K + 1
                · simp [h1]
                · by_cases h2 : tr = K + 2
                  · have hsl : sl ≠ k := fun h => hs ⟨h, h2⟩
                    by_cases hle_km1 : sl ≤ k - 1
                    · have hle_k : sl ≤ k := by omega
                      simp [h2, peelSave, hle_km1, hle_k]
                    · have hnot_k : ¬ (sl ≤ k) := by omega
                      simp [h2, peelSave, hle_km1, hnot_k]
                  · have htr3 : tr = K + 3 := by omega
                    have hsl1 : sl ≠ k - 1 := fun h => hn ⟨h, htr3⟩
                    have hsl0 : sl ≠ k := fun h => hh ⟨h, htr3⟩
                    simp [h0, hle, h1, h2, hsl0, hsl1]
  let t1 := idx_hit + 1 + 1 + (K + 2) + 1
  let t2 := (k - 1) * (K + 4) + (K + 2) + 1
  have hbound : t1 + t2 ≤ 6 * (K + 4) * (k + 1) := by
    dsimp only [t1, t2, idx_hit]
    have : (k - 1) * (K + 4) ≤ k * (K + 4) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  refine ⟨t1 + t2, hbound, fun M emb hemb => ?_⟩
  let w : Fin (K + 4) → Fin M.numStates :=
    fun j => emb ⟨j.val, by have := j.isLt; dsimp only [negPeelUnstepTest]; omega⟩
  have hseek := seekLeft_run hS M w tp₀ 0 idx_hit fun u hu => by
    simp only [zero_add]; dsimp only [w]
    have hmod_lt : u % (K + 4) < K + 4 := Nat.mod_lt u hS
    have he := hemb ⟨u % (K + 4), by dsimp only [negPeelUnstepTest]; omega⟩ (tp₀ (negCell u))
    rw [he]; dsimp only [negPeelUnstepTest]; simp only [hmod_lt, ↓reduceIte]
    have hnot_hit : ¬ (u % (K + 4) = K + 3 && tp₀ (negCell u)) = true := by
      intro hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hu_eq : u = (u / (K + 4)) * (K + 4) + (K + 3) := by
        linarith [Nat.div_add_mod u (K + 4), hcond.1]
      have htp_u := hcond.2
      rw [hu_eq] at htp_u; dsimp only [tp₀, peelTape] at htp_u
      rw [rmRawTape_neg _ _ _ _ _ (u / (K + 4)) (K + 3) (by omega)] at htp_u
      have hnotle : ¬ (K + 3 ≤ K) := by omega
      have hne1 : K + 3 ≠ K + 1 := by omega
      have hne2 : K + 3 ≠ K + 2 := by omega
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, hnotle, hne1, hne2,
        ↓reduceIte, decide_eq_true_eq] at htp_u
      have : u = idx_hit := by dsimp only [idx_hit]; rw [hu_eq, htp_u]
      omega
    simp only [hnot_hit, Bool.false_eq_true, ↓reduceIte]
    have hmod_add : (u % (K + 4) + 1) % (K + 4) = (u + 1) % (K + 4) := by simp [Nat.add_mod]
    exact tm_tr_eq (congrArg emb (Fin.ext hmod_add)) rfl rfl
  simp only [zero_add] at hseek
  have hhit_mod : idx_hit % (K + 4) = K + 3 := by
    dsimp only [idx_hit]; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hhit_tp : tp₀ (negCell idx_hit) = true := by
    dsimp only [tp₀, peelTape, idx_hit]; rw [rmRawTape_neg _ _ _ _ _ k (K + 3) (by omega)]
    have hnotle : ¬ (K + 3 ≤ K) := by omega
    simp [hnotle]
  have hstep_hit : M.run 1
      { state := w ⟨idx_hit % (K + 4), Nat.mod_lt _ hS⟩, head := negCell idx_hit, tape := tp₀ } =
      { state := emb ⟨K + 4, by dsimp only [negPeelUnstepTest]; omega⟩,
        head := negCell idx_save, tape := tp₁ } := by
    rw [detTM_step_eq]; dsimp only [w]
    have he := hemb ⟨idx_hit % (K + 4),
      by have := Nat.mod_lt idx_hit hS; dsimp only [negPeelUnstepTest]; omega⟩ (tp₀ (negCell idx_hit))
    rw [he]
    have hltS : K + 3 < K + 4 := by omega
    dsimp only [negPeelUnstepTest]
    simp only [hhit_mod, hltS, hhit_tp, decide_true, Bool.and_self, ↓reduceIte]
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl))
      (by dsimp only [idx_hit, idx_save]; unfold negCell; omega) rfl
  have htp_save : tp₁ (negCell idx_save) = pos k := by
    have hne : negCell idx_save ≠ negCell idx_hit := by
      dsimp only [idx_save, idx_hit]; unfold negCell; omega
    dsimp only [tp₁, tp₀, peelTape]
    rw [ite_eq_right hne]
    dsimp only [idx_save]; rw [rmRawTape_neg _ _ _ _ _ k (K + 2) (by omega)]
    have hnotle : ¬ (K + 2 ≤ K) := by omega
    simp [hnotle, peelSave]
  have hidx_new_eq : (k * (K + 4) + (K + 1)) - (K + 2) = idx_new := by
    dsimp only [idx_new]
    have hmul : k * (K + 4) = (k - 1) * (K + 4) + (K + 4) := by
      have : (k - 1 + 1) * (K + 4) = (k - 1) * (K + 4) + (K + 4) := by ring
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1] at this; exact this
    omega
  have hge_base : K + 4 ≤ k * (K + 4) := Nat.le_mul_of_pos_left (K + 4) hk
  have hmod2 : ((k - 1) * (K + 4) + (K + 2)) % (K + 4) = K + 2 := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hinit : ({ state := emb ⟨0, by omega⟩, head := -1, tape := tp₀ } : TMConfig M) =
      { state := w ⟨0 % (K + 4), Nat.mod_lt 0 hS⟩, head := negCell 0, tape := tp₀ } := by
    simp [w, negCell_zero]
  cases hpk : pos k
  · have hs_save : M.run 1
        { state := emb ⟨K + 4, by dsimp only [negPeelUnstepTest]; omega⟩,
          head := negCell idx_save, tape := tp₁ } =
        { state := emb ⟨2 * (K + 4) + 1, by dsimp only [negPeelUnstepTest]; omega⟩,
          head := negCell (k * (K + 4) + (K + 1)), tape := tp₂ } := by
      rw [detTM_step_eq]
      have he := hemb ⟨K + 4, by dsimp only [negPeelUnstepTest]; omega⟩ (tp₁ (negCell idx_save))
      rw [he]
      have hnot1 : ¬ (K + 4 < K + 4) := by omega
      dsimp only [negPeelUnstepTest]
      simp only [hnot1, htp_save, hpk, Bool.false_eq_true, ↓reduceIte]
      exact tm_cfg_eq (congrArg emb (Fin.ext rfl))
        (by dsimp only [idx_save]; unfold negCell; omega) rfl
    have hshift : ∀ d (hd : d ≤ K + 2),
        M.run d { state := emb ⟨2 * (K + 4) + 1, by dsimp only [negPeelUnstepTest]; omega⟩,
                  head := negCell (k * (K + 4) + (K + 1)), tape := tp₂ } =
          { state := emb ⟨2 * (K + 4) + 1 + d, by dsimp only [negPeelUnstepTest]; omega⟩,
            head := negCell ((k * (K + 4) + (K + 1)) - d), tape := tp₂ } := by
      intro d
      induction d with
      | zero => intro _; rw [Nat.sub_zero]; rfl
      | succ d ih =>
        intro hd
        rw [detTM_run_add' M d 1, ih (by omega), detTM_step_eq]
        have he := hemb ⟨2 * (K + 4) + 1 + d, by dsimp only [negPeelUnstepTest]; omega⟩
          (tp₂ (negCell ((k * (K + 4) + (K + 1)) - d)))
        rw [he]
        have h1 : ¬ (2 * (K + 4) + 1 + d < K + 4) := by omega
        have h2 : 2 * (K + 4) + 1 + d ≠ K + 4 := by omega
        have h3 : ¬ (2 * (K + 4) + 1 + d < 2 * (K + 4)) := by omega
        have h4 : 2 * (K + 4) + 1 + d < 3 * (K + 4) := by omega
        have h5 : 2 * (K + 4) + 1 + d - 2 * (K + 4) < K + 3 := by omega
        dsimp only [negPeelUnstepTest]
        simp only [h1, h2, h3, h4, h5, ↓reduceIte, tape_noop_write]
        exact tm_cfg_eq (congrArg emb (Fin.ext (by dsimp only; omega)))
          (by unfold negCell; omega) rfl
    have hw_new : M.run 1
        { state := emb ⟨2 * (K + 4) + 1 + (K + 2), by dsimp only [negPeelUnstepTest]; omega⟩,
          head := negCell idx_new, tape := tp₂ } =
        { state := emb ⟨4 * (K + 4) + (K + 2), by dsimp only [negPeelUnstepTest]; omega⟩,
          head := negCell ((k - 1) * (K + 4) + (K + 2)), tape := tp_target } := by
      rw [detTM_step_eq]
      have he := hemb ⟨2 * (K + 4) + 1 + (K + 2), by dsimp only [negPeelUnstepTest]; omega⟩
        (tp₂ (negCell idx_new))
      rw [he]
      have h1 : ¬ (2 * (K + 4) + 1 + (K + 2) < K + 4) := by omega
      have h2 : 2 * (K + 4) + 1 + (K + 2) ≠ K + 4 := by omega
      have h3 : ¬ (2 * (K + 4) + 1 + (K + 2) < 2 * (K + 4)) := by omega
      have h4 : 2 * (K + 4) + 1 + (K + 2) < 3 * (K + 4) := by omega
      have h5 : ¬ (2 * (K + 4) + 1 + (K + 2) - 2 * (K + 4) < K + 3) := by omega
      dsimp only [negPeelUnstepTest]; simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      exact tm_cfg_eq (congrArg emb (Fin.ext rfl))
        (by dsimp only [idx_new]; unfold negCell; omega) htp_final
    let g : Fin (K + 4) → Fin M.numStates :=
      fun j => emb ⟨4 * (K + 4) + j.val, by have := j.isLt; dsimp only [negPeelUnstepTest]; omega⟩
    have hhome := goHome_run hS M g (emb ((negPeelUnstepTest K).exitFin false))
      (fun j ch => by
        dsimp only [g]
        have he := hemb ⟨4 * (K + 4) + j.val,
          by have := j.isLt; dsimp only [negPeelUnstepTest]; omega⟩ ch
        rw [he]
        have h1 : ¬ (4 * (K + 4) + j.val < K + 4) := by omega
        have h2 : 4 * (K + 4) + j.val ≠ K + 4 := by omega
        have h3 : ¬ (4 * (K + 4) + j.val < 2 * (K + 4)) := by omega
        have h4 : ¬ (4 * (K + 4) + j.val < 3 * (K + 4)) := by omega
        have h5 : ¬ (4 * (K + 4) + j.val < 4 * (K + 4)) := by omega
        dsimp only [negPeelUnstepTest]; simp only [h1, h2, h3, h4, h5, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hsub0 : 4 * (K + 4) + j.val - 4 * (K + 4) = 0 := by omega
          rw [ite_eq_left hsub0, ite_eq_left hj0]
          cases ch
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
          · simp only [↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only [TestTM.exitFin, negPeelUnstepTest]; simp))) rfl rfl
        · have hsub_ne : 4 * (K + 4) + j.val - 4 * (K + 4) ≠ 0 := by omega
          rw [ite_eq_right hsub_ne, ite_eq_right hj0]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
      tp_target (fun slot => rmRawTape_track0 _ _ _ _ _ slot) ((k - 1) * (K + 4) + (K + 2))
    have hg_eq : g ⟨((k - 1) * (K + 4) + (K + 2)) % (K + 4), Nat.mod_lt _ hS⟩ =
        emb ⟨4 * (K + 4) + (K + 2), by dsimp only [negPeelUnstepTest]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only; rw [hmod2]))
    rw [hg_eq] at hhome
    rw [detTM_run_add' M t1 t2]; dsimp only [t1, t2]
    rw [detTM_run_add' M (idx_hit + 1 + 1 + (K + 2)) 1,
        detTM_run_add' M (idx_hit + 1 + 1) (K + 2),
        detTM_run_add' M (idx_hit + 1) 1,
        detTM_run_add' M idx_hit 1,
        hinit, hseek, hstep_hit, hs_save, hshift (K + 2) le_rfl, hidx_new_eq, hw_new, hhome]
  · have hs_save : M.run 1
        { state := emb ⟨K + 4, by dsimp only [negPeelUnstepTest]; omega⟩,
          head := negCell idx_save, tape := tp₁ } =
        { state := emb ⟨(K + 4) + 1, by dsimp only [negPeelUnstepTest]; omega⟩,
          head := negCell (k * (K + 4) + (K + 1)), tape := tp₂ } := by
      rw [detTM_step_eq]
      have he := hemb ⟨K + 4, by dsimp only [negPeelUnstepTest]; omega⟩ (tp₁ (negCell idx_save))
      rw [he]
      have hnot1 : ¬ (K + 4 < K + 4) := by omega
      dsimp only [negPeelUnstepTest]
      simp only [hnot1, htp_save, hpk, ↓reduceIte]
      exact tm_cfg_eq (congrArg emb (Fin.ext rfl))
        (by dsimp only [idx_save]; unfold negCell; omega) rfl
    have hshift : ∀ d (hd : d ≤ K + 2),
        M.run d { state := emb ⟨(K + 4) + 1, by dsimp only [negPeelUnstepTest]; omega⟩,
                  head := negCell (k * (K + 4) + (K + 1)), tape := tp₂ } =
          { state := emb ⟨(K + 4) + 1 + d, by dsimp only [negPeelUnstepTest]; omega⟩,
            head := negCell ((k * (K + 4) + (K + 1)) - d), tape := tp₂ } := by
      intro d
      induction d with
      | zero => intro _; rw [Nat.sub_zero]; rfl
      | succ d ih =>
        intro hd
        rw [detTM_run_add' M d 1, ih (by omega), detTM_step_eq]
        have he := hemb ⟨(K + 4) + 1 + d, by dsimp only [negPeelUnstepTest]; omega⟩
          (tp₂ (negCell ((k * (K + 4) + (K + 1)) - d)))
        rw [he]
        have h1 : ¬ ((K + 4) + 1 + d < K + 4) := by omega
        have h2 : (K + 4) + 1 + d ≠ K + 4 := by omega
        have h3 : (K + 4) + 1 + d < 2 * (K + 4) := by omega
        have h4 : (K + 4) + 1 + d - (K + 4) < K + 3 := by omega
        dsimp only [negPeelUnstepTest]
        simp only [h1, h2, h3, h4, ↓reduceIte, tape_noop_write]
        exact tm_cfg_eq (congrArg emb (Fin.ext (by dsimp only; omega)))
          (by unfold negCell; omega) rfl
    have hw_new : M.run 1
        { state := emb ⟨(K + 4) + 1 + (K + 2), by dsimp only [negPeelUnstepTest]; omega⟩,
          head := negCell idx_new, tape := tp₂ } =
        { state := emb ⟨3 * (K + 4) + (K + 2), by dsimp only [negPeelUnstepTest]; omega⟩,
          head := negCell ((k - 1) * (K + 4) + (K + 2)), tape := tp_target } := by
      rw [detTM_step_eq]
      have he := hemb ⟨(K + 4) + 1 + (K + 2), by dsimp only [negPeelUnstepTest]; omega⟩
        (tp₂ (negCell idx_new))
      rw [he]
      have h1 : ¬ ((K + 4) + 1 + (K + 2) < K + 4) := by omega
      have h2 : (K + 4) + 1 + (K + 2) ≠ K + 4 := by omega
      have h3 : (K + 4) + 1 + (K + 2) < 2 * (K + 4) := by omega
      have h4 : ¬ ((K + 4) + 1 + (K + 2) - (K + 4) < K + 3) := by omega
      dsimp only [negPeelUnstepTest]; simp only [h1, h2, h3, h4, ↓reduceIte]
      exact tm_cfg_eq (congrArg emb (Fin.ext rfl))
        (by dsimp only [idx_new]; unfold negCell; omega) htp_final
    let g : Fin (K + 4) → Fin M.numStates :=
      fun j => emb ⟨3 * (K + 4) + j.val, by have := j.isLt; dsimp only [negPeelUnstepTest]; omega⟩
    have hhome := goHome_run hS M g (emb ((negPeelUnstepTest K).exitFin true))
      (fun j ch => by
        dsimp only [g]
        have he := hemb ⟨3 * (K + 4) + j.val,
          by have := j.isLt; dsimp only [negPeelUnstepTest]; omega⟩ ch
        rw [he]
        have h1 : ¬ (3 * (K + 4) + j.val < K + 4) := by omega
        have h2 : 3 * (K + 4) + j.val ≠ K + 4 := by omega
        have h3 : ¬ (3 * (K + 4) + j.val < 2 * (K + 4)) := by omega
        have h4 : ¬ (3 * (K + 4) + j.val < 3 * (K + 4)) := by omega
        have h5 : 3 * (K + 4) + j.val < 4 * (K + 4) := by omega
        dsimp only [negPeelUnstepTest]; simp only [h1, h2, h3, h4, h5, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hsub0 : 3 * (K + 4) + j.val - 3 * (K + 4) = 0 := by omega
          rw [ite_eq_left hsub0, ite_eq_left hj0]
          cases ch
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
          · simp only [↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only [TestTM.exitFin, negPeelUnstepTest]; simp))) rfl rfl
        · have hsub_ne : 3 * (K + 4) + j.val - 3 * (K + 4) ≠ 0 := by omega
          rw [ite_eq_right hsub_ne, ite_eq_right hj0]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
      tp_target (fun slot => rmRawTape_track0 _ _ _ _ _ slot) ((k - 1) * (K + 4) + (K + 2))
    have hg_eq : g ⟨((k - 1) * (K + 4) + (K + 2)) % (K + 4), Nat.mod_lt _ hS⟩ =
        emb ⟨3 * (K + 4) + (K + 2), by dsimp only [negPeelUnstepTest]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only; rw [hmod2]))
    rw [hg_eq] at hhome
    rw [detTM_run_add' M t1 t2]; dsimp only [t1, t2]
    rw [detTM_run_add' M (idx_hit + 1 + 1 + (K + 2)) 1,
        detTM_run_add' M (idx_hit + 1 + 1) (K + 2),
        detTM_run_add' M (idx_hit + 1) 1,
        detTM_run_add' M idx_hit 1,
        hinit, hseek, hstep_hit, hs_save, hshift (K + 2) le_rfl, hidx_new_eq, hw_new, hhome]

/-- 4-state positive unstep restoring `pos k = b` at `+k` and moving `false` delimiter to `+(k - 1)`. -/
def posPeelUnstep (b : Bool) : SubTM where
  numStates := 4
  delta := fun q ch =>
    if q.val = 0 then
      (⟨1, by decide⟩, false, 1)
    else if q.val = 1 then
      if ch then (⟨1, by decide⟩, true, 1) else (⟨2, by decide⟩, b, -1)
    else if q.val = 2 then
      (⟨3, by decide⟩, false, -1)
    else
      if ch then (⟨3, by decide⟩, true, -1) else (⟨4, by decide⟩, true, 0)
  move_bound := fun q ch => by
    by_cases h0 : q.val = 0
    · simp [h0]
    · by_cases h1 : q.val = 1
      · cases ch <;> simp [h1]
      · by_cases h2 : q.val = 2
        · simp [h2]
        · cases ch <;> simp [h0, h1, h2]

private theorem posPeelUnstep_runsIn {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool)
    (pos : ℕ → Bool) (k : ℕ) (hk : 0 < k) :
    (posPeelUnstep (pos k)).RunsIn (2 * k + 3)
      (-1) (rmRawTape regs mem (peelSave pos (k - 1)) (some (k - 1)) (peelPos pos k))
      (-1) (peelTape regs mem pos (k - 1)) := by
  intro M emb hemb
  let tp₀ := rmRawTape regs mem (peelSave pos (k - 1)) (some (k - 1)) (peelPos pos k)
  let tp₁ : ℤ → Bool := fun i => if i = -1 then false else tp₀ i
  have hs0 : M.run 1 { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := -1, tape := tp₀ } =
      { state := emb ⟨1, by dsimp only [posPeelUnstep]; omega⟩, head := 0, tape := tp₁ } := by
    rw [detTM_step_eq]
    have he := hemb ⟨0, by dsimp only [posPeelUnstep]; omega⟩ (tp₀ (-1))
    rw [he]; dsimp only [posPeelUnstep]; simp only [↓reduceIte]
    exact tm_cfg_eq rfl (by omega) rfl
  have hwalkR := walkRightOnes_run M (emb ⟨1, by dsimp only [posPeelUnstep]; omega⟩) tp₁
    (by
      have he := hemb ⟨1, by dsimp only [posPeelUnstep]; omega⟩ true
      rw [he]; dsimp only [posPeelUnstep]; simp)
    0 k (fun u hu => by
      simp only [zero_add]
      have hne : ((u : ℕ) : ℤ) ≠ -1 := by omega
      dsimp only [tp₁, tp₀]; rw [ite_eq_right hne, rmRawTape_pos]; simp [peelPos, hu])
  simp only [zero_add] at hwalkR
  let tp₂ : ℤ → Bool := fun i => if i = (k : ℤ) then pos k else tp₁ i
  have hs_at_k : M.run 1 { state := emb ⟨1, by dsimp only [posPeelUnstep]; omega⟩, head := (k : ℤ), tape := tp₁ } =
      { state := emb ⟨2, by dsimp only [posPeelUnstep]; omega⟩, head := ((k - 1 : ℕ) : ℤ), tape := tp₂ } := by
    rw [detTM_step_eq]
    have htpk : tp₁ (k : ℤ) = false := by
      have hne : (k : ℤ) ≠ -1 := by omega
      dsimp only [tp₁, tp₀]; rw [ite_eq_right hne, rmRawTape_pos]; simp [peelPos]
    have he := hemb ⟨1, by dsimp only [posPeelUnstep]; omega⟩ (tp₁ (k : ℤ))
    rw [he, htpk]; dsimp only [posPeelUnstep]; simp only [one_ne_zero, Bool.false_eq_true, ↓reduceIte]
    exact tm_cfg_eq rfl (by omega) rfl
  let tp₃ : ℤ → Bool := fun i => if i = ((k - 1 : ℕ) : ℤ) then false else tp₂ i
  have hs_at_km1 : M.run 1
      { state := emb ⟨2, by dsimp only [posPeelUnstep]; omega⟩, head := ((k - 1 : ℕ) : ℤ), tape := tp₂ } =
      { state := emb ⟨3, by dsimp only [posPeelUnstep]; omega⟩, head := ((k - 1 : ℕ) : ℤ) - 1, tape := tp₃ } := by
    rw [detTM_step_eq]
    have he := hemb ⟨2, by dsimp only [posPeelUnstep]; omega⟩ (tp₂ ((k - 1 : ℕ) : ℤ))
    rw [he]; dsimp only [posPeelUnstep]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    exact tm_cfg_eq rfl (by omega) rfl
  have honesL : ∀ u < k - 1, tp₃ ((((k - 1 : ℕ) : ℤ) - 1) - (u : ℤ)) = true := by
    intro u hu
    set z := (((k - 1 : ℕ) : ℤ) - 1) - (u : ℤ)
    have hne1 : z ≠ ((k - 1 : ℕ) : ℤ) := by omega
    have hne2 : z ≠ (k : ℤ) := by omega
    have hne3 : z ≠ -1 := by omega
    dsimp only [tp₃, tp₂, tp₁, tp₀]
    rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3]
    have hz_eq : ((k - 2 - u : ℕ) : ℤ) = z := by omega
    rw [← hz_eq, rmRawTape_pos]
    have hlt_k : k - 2 - u < k := by omega
    simp [peelPos, hlt_k]
  have hwalkL := walkLeftOnes_run M (emb ⟨3, by dsimp only [posPeelUnstep]; omega⟩) tp₃
    (by
      have he := hemb ⟨3, by dsimp only [posPeelUnstep]; omega⟩ true
      rw [he]; dsimp only [posPeelUnstep]; simp)
    (((k - 1 : ℕ) : ℤ) - 1) (k - 1) honesL
  have hhd_m1 : (((k - 1 : ℕ) : ℤ) - 1) - ((k - 1 : ℕ) : ℤ) = -1 := by omega
  rw [hhd_m1] at hwalkL
  have htp_m1 : tp₃ (-1) = false := by
    have h1 : (-1 : ℤ) ≠ ((k - 1 : ℕ) : ℤ) := by omega
    have h2 : (-1 : ℤ) ≠ (k : ℤ) := by omega
    dsimp only [tp₃, tp₂, tp₁]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
  have htp_restore : (fun i => if i = -1 then true else tp₃ i) = peelTape regs mem pos (k - 1) := by
    funext i
    by_cases hi_m1 : i = -1
    · subst hi_m1
      simp only [↓reduceIte, peelTape]
      have htr0 := rmRawTape_track0 regs mem (peelSave pos (k - 1)) (some (k - 1)) (peelPos pos (k - 1)) 0
      simpa [negCell_zero] using htr0.symm
    · rw [ite_eq_right hi_m1]
      dsimp only [tp₃, tp₂, tp₁, tp₀, peelTape]
      by_cases hp : 0 ≤ i
      · have hn : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg hp
        have hnm1 : ((i.toNat : ℕ) : ℤ) ≠ -1 := by omega
        rw [← hn, rmRawTape_pos, rmRawTape_pos]
        by_cases h_km1 : i.toNat = k - 1
        · have hz : ((i.toNat : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) := by omega
          rw [ite_eq_left hz, h_km1]
          simp [peelPos]
        · have h_km1_z : ((i.toNat : ℕ) : ℤ) ≠ ((k - 1 : ℕ) : ℤ) := by omega
          rw [ite_eq_right h_km1_z]
          by_cases h_k : i.toNat = k
          · have hz : ((i.toNat : ℕ) : ℤ) = (k : ℤ) := by omega
            have hnot1 : ¬ (k < k - 1) := by omega
            have hne1 : k ≠ k - 1 := by omega
            rw [ite_eq_left hz, h_k]
            simp [peelPos, hnot1, hne1]
          · have h_k_z : ((i.toNat : ℕ) : ℤ) ≠ (k : ℤ) := by omega
            rw [ite_eq_right h_k_z, ite_eq_right hnm1]
            by_cases hlt : i.toNat < k - 1
            · have hlt2 : i.toNat < k := by omega
              simp [peelPos, hlt, hlt2]
            · have hnotlt2 : ¬ (i.toNat < k) := by omega
              simp [peelPos, hlt, hnotlt2, h_km1, h_k]
      · have h1 : i ≠ ((k - 1 : ℕ) : ℤ) := by omega
        have h2 : i ≠ (k : ℤ) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hi_m1]
        simp [rmRawTape, hp]
  have h12 : M.run (1 + k) { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := -1, tape := tp₀ } =
      { state := emb ⟨1, by dsimp only [posPeelUnstep]; omega⟩, head := (k : ℤ), tape := tp₁ } := by
    rw [detTM_run_add', hs0, hwalkR]
  have h123 : M.run (1 + k + 1) { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := -1, tape := tp₀ } =
      { state := emb ⟨2, by dsimp only [posPeelUnstep]; omega⟩, head := ((k - 1 : ℕ) : ℤ), tape := tp₂ } := by
    rw [detTM_run_add', h12, hs_at_k]
  have h1234 : M.run (1 + k + 1 + 1) { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := -1, tape := tp₀ } =
      { state := emb ⟨3, by dsimp only [posPeelUnstep]; omega⟩, head := ((k - 1 : ℕ) : ℤ) - 1, tape := tp₃ } := by
    rw [detTM_run_add', h123, hs_at_km1]
  have h12345 : M.run (1 + k + 1 + 1 + (k - 1))
      { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := -1, tape := tp₀ } =
      { state := emb ⟨3, by dsimp only [posPeelUnstep]; omega⟩, head := -1, tape := tp₃ } := by
    rw [detTM_run_add', h1234, hwalkL]
  have htot : 2 * k + 3 = 1 + k + 1 + 1 + (k - 1) + 1 := by omega
  rw [htot, detTM_run_add', h12345, detTM_step_eq]
  have he3 := hemb ⟨3, by dsimp only [posPeelUnstep]; omega⟩ (tp₃ (-1))
  rw [he3, htp_m1]; dsimp only [posPeelUnstep, Fin.last]
  simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte, add_zero]
  exact tm_cfg_eq rfl rfl htp_restore

/-- Unstep peel depth `k ↦ k - 1` for `0 < k`. -/
def microPeelUnstep (K : ℕ) : SubTM :=
  SubTM.ite (negPeelUnstepTest K) (posPeelUnstep true) (posPeelUnstep false)

theorem microPeelUnstep_runsWithin {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool)
    (pos : ℕ → Bool) (k : ℕ) (hk : 0 < k) :
    (microPeelUnstep K).RunsWithin (8 * (K + 4) * (k + 1))
      (-1) (peelTape regs mem pos k) (-1) (peelTape regs mem pos (k - 1)) := by
  have hn := negPeelUnstepTest_runsWithin regs mem pos k hk
  have hp : (posPeelUnstep (pos k)).RunsWithin (2 * k + 3)
      (-1) (rmRawTape regs mem (peelSave pos (k - 1)) (some (k - 1)) (peelPos pos k))
      (-1) (peelTape regs mem pos (k - 1)) := ⟨2 * k + 3, le_rfl, posPeelUnstep_runsIn regs mem pos k hk⟩
  have hbound : 6 * (K + 4) * (k + 1) + (2 * k + 3) ≤ 8 * (K + 4) * (k + 1) := by nlinarith
  cases hb : pos k
  · rw [hb] at hn hp; exact (SubTM.ite_runsWithin_false hn hp).mono hbound
  · rw [hb] at hn hp; exact (SubTM.ite_runsWithin_true hn hp).mono hbound

/-- Negative-tape final unpeel at `k = 0`: clears `scratch[0]` and `save[0]` and returns `pos 0`. -/
def negPeelFinish0Test (K : ℕ) : TestTM where
  numStates := 4 * (K + 4)
  hStates := by omega
  delta := fun q ch =>
    if q.val < K + 3 then
      (⟨q.val + 1, by omega⟩, ch, -1)
    else if q.val = K + 3 then
      (⟨K + 4, by omega⟩, false, 1)
    else if q.val = K + 4 then
      if ch then
        (⟨2 * (K + 4) + (K + 1), by omega⟩, false, 1)
      else
        (⟨3 * (K + 4) + (K + 1), by omega⟩, false, 1)
    else if q.val < 3 * (K + 4) then
      let j := q.val - 2 * (K + 4)
      if j = 0 then
        if ch then (⟨4 * (K + 4), by omega⟩, ch, 0)
        else (⟨2 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨2 * (K + 4) + (j - 1), by omega⟩, ch, 1)
    else
      let j := q.val - 3 * (K + 4)
      if j = 0 then
        if ch then (⟨4 * (K + 4) + 1, by omega⟩, ch, 0)
        else (⟨3 * (K + 4) + (K + 3), by omega⟩, ch, 1)
      else
        (⟨3 * (K + 4) + (j - 1), by omega⟩, ch, 1)
  move_bound := fun q ch => by
    dsimp only
    by_cases h1 : q.val < K + 3
    · simp [h1]
    · by_cases h2 : q.val = K + 3
      · simp [h2]
      · by_cases h3 : q.val = K + 4
        · cases ch <;> simp [h3]
        · by_cases h4 : q.val < 3 * (K + 4)
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            by_cases h5 : q.val - 2 * (K + 4) = 0
            · cases ch <;> simp [h5]
            · simp [h5]
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            by_cases h5 : q.val - 3 * (K + 4) = 0
            · cases ch <;> simp [h5]
            · simp [h5]

private theorem negPeelFinish0Test_runsWithin {K : ℕ} (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (negPeelFinish0Test K).RunsWithin (3 * (K + 4))
      (-1) (peelTape regs mem pos 0) (pos 0) (-1) (rmTape regs mem (peelPos pos 0)) := by
  have hS : 0 < K + 4 := by omega
  let tp₀ := peelTape regs mem pos 0
  let total := (K + 3) + 1 + 1 + (K + 2)
  refine ⟨total, by dsimp only [total]; omega, fun M emb hemb => ?_⟩
  have hwalk : ∀ j (hj : j ≤ K + 3),
      M.run j { state := emb ⟨0, by omega⟩, head := negCell 0, tape := tp₀ } =
        { state := emb ⟨j, by dsimp only [negPeelFinish0Test]; omega⟩, head := negCell j, tape := tp₀ } := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [detTM_run_add' M j 1, ih (by omega), detTM_step_eq]
      have he := hemb ⟨j, by dsimp only [negPeelFinish0Test]; omega⟩ (tp₀ (negCell j))
      rw [he]
      have hlt : j < K + 3 := by omega
      dsimp only [negPeelFinish0Test]
      simp only [hlt, ↓reduceIte, tape_noop_write, negCell_sub_one]
  let tp₁ : ℤ → Bool := fun i => if i = negCell (K + 3) then false else tp₀ i
  have hw1 : M.run 1
      { state := emb ⟨K + 3, by dsimp only [negPeelFinish0Test]; omega⟩,
        head := negCell (K + 3), tape := tp₀ } =
      { state := emb ⟨K + 4, by dsimp only [negPeelFinish0Test]; omega⟩,
        head := negCell (K + 2), tape := tp₁ } := by
    rw [detTM_step_eq]
    have he := hemb ⟨K + 3, by dsimp only [negPeelFinish0Test]; omega⟩ (tp₀ (negCell (K + 3)))
    rw [he]
    have hnot1 : ¬ (K + 3 < K + 3) := by omega
    dsimp only [negPeelFinish0Test]; simp only [hnot1, ↓reduceIte]
    exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (by unfold negCell; omega) rfl
  have htp_save0 : tp₁ (negCell (K + 2)) = pos 0 := by
    have hne : negCell (K + 2) ≠ negCell (K + 3) := by unfold negCell; omega
    dsimp only [tp₁, tp₀, peelTape]; rw [ite_eq_right hne]
    have h0 : K + 2 = 0 * (K + 4) + (K + 2) := by simp
    rw [h0, rmRawTape_neg _ _ _ _ _ 0 (K + 2) (by omega)]
    have hnotle : ¬ (K + 2 ≤ K) := by omega
    simp [hnotle, peelSave]
  have htp_final : (fun i => if i = negCell (K + 2) then false else tp₁ i) =
      rmTape regs mem (peelPos pos 0) := by
    funext i
    by_cases hp : 0 ≤ i
    · have h1 : i ≠ negCell (K + 2) := by have := negCell_lt_zero (K + 2); omega
      have h2 : i ≠ negCell (K + 3) := by have := negCell_lt_zero (K + 3); omega
      simp [tp₁, tp₀, peelTape, rmTape, rmRawTape, hp, h1, h2]
    · have hi_eq : i = negCell (-1 - i).toNat := by unfold negCell; omega
      set u := (-1 - i).toNat
      have hu_eq : u = (u / (K + 4)) * (K + 4) + (u % (K + 4)) := by
        have := (Nat.div_add_mod u (K + 4)).symm; linarith
      dsimp only [tp₁, tp₀, peelTape, rmTape]
      rw [hi_eq, hu_eq]
      set sl := u / (K + 4)
      set tr := u % (K + 4)
      have htr : tr < K + 4 := Nat.mod_lt u hS
      have h2_iff : negCell (sl * (K + 4) + tr) = negCell (K + 2) ↔ sl = 0 ∧ tr = K + 2 := by
        simpa using negCell_slot_tr_eq_iff sl tr 0 (K + 2) htr (by omega)
      have h3_iff : negCell (sl * (K + 4) + tr) = negCell (K + 3) ↔ sl = 0 ∧ tr = K + 3 := by
        simpa using negCell_slot_tr_eq_iff sl tr 0 (K + 3) htr (by omega)
      rw [rmRawTape_neg _ _ _ _ _ sl tr htr, rmRawTape_neg _ _ _ _ _ sl tr htr]
      by_cases hh2 : sl = 0 ∧ tr = K + 2
      · rw [ite_eq_left (h2_iff.mpr hh2), hh2.1, hh2.2]
        have hnotle : ¬ (K + 2 ≤ K) := by omega
        simp [hnotle]
      · rw [ite_eq_right (fun h => hh2 (h2_iff.mp h))]
        by_cases hh3 : sl = 0 ∧ tr = K + 3
        · rw [ite_eq_left (h3_iff.mpr hh3), hh3.1, hh3.2]
          have hnotle : ¬ (K + 3 ≤ K) := by omega
          simp [hnotle]
        · rw [ite_eq_right (fun h => hh3 (h3_iff.mp h))]
          by_cases h0 : tr = 0
          · simp [h0]
          · by_cases hle : tr ≤ K
            · simp [h0, hle]
            · by_cases h1 : tr = K + 1
              · simp [h1]
              · by_cases h2 : tr = K + 2
                · have hsl : sl ≠ 0 := fun h => hh2 ⟨h, h2⟩
                  simp [h2, peelSave, hsl]
                · have htr3 : tr = K + 3 := by omega
                  have hsl : sl ≠ 0 := fun h => hh3 ⟨h, htr3⟩
                  simp [h0, hle, h1, h2, hsl]
  have hmod1 : (K + 1) % (K + 4) = K + 1 := Nat.mod_eq_of_lt (by omega)
  have hinit : ({ state := emb ⟨0, by omega⟩, head := -1, tape := tp₀ } : TMConfig M) =
      { state := emb ⟨0, by omega⟩, head := negCell 0, tape := tp₀ } := rfl
  cases hp0 : pos 0
  · have hw2 : M.run 1
        { state := emb ⟨K + 4, by dsimp only [negPeelFinish0Test]; omega⟩,
          head := negCell (K + 2), tape := tp₁ } =
        { state := emb ⟨3 * (K + 4) + (K + 1), by dsimp only [negPeelFinish0Test]; omega⟩,
          head := negCell (K + 1), tape := rmTape regs mem (peelPos pos 0) } := by
      rw [detTM_step_eq]
      have he := hemb ⟨K + 4, by dsimp only [negPeelFinish0Test]; omega⟩ (tp₁ (negCell (K + 2)))
      rw [he]
      have h1 : ¬ (K + 4 < K + 3) := by omega
      have h2 : K + 4 ≠ K + 3 := by omega
      dsimp only [negPeelFinish0Test]
      simp only [h1, h2, htp_save0, hp0, Bool.false_eq_true, ↓reduceIte]
      exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (by unfold negCell; omega) htp_final
    let g : Fin (K + 4) → Fin M.numStates :=
      fun j => emb ⟨3 * (K + 4) + j.val, by have := j.isLt; dsimp only [negPeelFinish0Test]; omega⟩
    have hhome := goHome_run hS M g (emb ((negPeelFinish0Test K).exitFin false))
      (fun j ch => by
        dsimp only [g]
        have he := hemb ⟨3 * (K + 4) + j.val, by have := j.isLt; dsimp only [negPeelFinish0Test]; omega⟩ ch
        rw [he]
        have h1 : ¬ (3 * (K + 4) + j.val < K + 3) := by omega
        have h2 : 3 * (K + 4) + j.val ≠ K + 3 := by omega
        have h3 : 3 * (K + 4) + j.val ≠ K + 4 := by omega
        have h4 : ¬ (3 * (K + 4) + j.val < 3 * (K + 4)) := by omega
        dsimp only [negPeelFinish0Test]; simp only [h1, h2, h3, h4, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hsub0 : 3 * (K + 4) + j.val - 3 * (K + 4) = 0 := by omega
          rw [ite_eq_left hsub0, ite_eq_left hj0]
          cases ch
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
          · simp only [↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only [TestTM.exitFin, negPeelFinish0Test]; simp))) rfl rfl
        · have hsub_ne : 3 * (K + 4) + j.val - 3 * (K + 4) ≠ 0 := by omega
          rw [ite_eq_right hsub_ne, ite_eq_right hj0]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
      (rmTape regs mem (peelPos pos 0)) (fun slot => rmRawTape_track0 _ _ _ _ _ slot) (K + 1)
    have hg_eq : g ⟨(K + 1) % (K + 4), Nat.mod_lt _ hS⟩ =
        emb ⟨3 * (K + 4) + (K + 1), by dsimp only [negPeelFinish0Test]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only; rw [hmod1]))
    rw [hg_eq] at hhome
    dsimp only [total]
    rw [detTM_run_add' M ((K + 3) + 1 + 1) (K + 2),
        detTM_run_add' M ((K + 3) + 1) 1,
        detTM_run_add' M (K + 3) 1,
        hinit, hwalk (K + 3) le_rfl, hw1, hw2, hhome]
  · have hw2 : M.run 1
        { state := emb ⟨K + 4, by dsimp only [negPeelFinish0Test]; omega⟩,
          head := negCell (K + 2), tape := tp₁ } =
        { state := emb ⟨2 * (K + 4) + (K + 1), by dsimp only [negPeelFinish0Test]; omega⟩,
          head := negCell (K + 1), tape := rmTape regs mem (peelPos pos 0) } := by
      rw [detTM_step_eq]
      have he := hemb ⟨K + 4, by dsimp only [negPeelFinish0Test]; omega⟩ (tp₁ (negCell (K + 2)))
      rw [he]
      have h1 : ¬ (K + 4 < K + 3) := by omega
      have h2 : K + 4 ≠ K + 3 := by omega
      dsimp only [negPeelFinish0Test]
      simp only [h1, h2, htp_save0, hp0, ↓reduceIte]
      exact tm_cfg_eq (congrArg emb (Fin.ext rfl)) (by unfold negCell; omega) htp_final
    let g : Fin (K + 4) → Fin M.numStates :=
      fun j => emb ⟨2 * (K + 4) + j.val, by have := j.isLt; dsimp only [negPeelFinish0Test]; omega⟩
    have hhome := goHome_run hS M g (emb ((negPeelFinish0Test K).exitFin true))
      (fun j ch => by
        dsimp only [g]
        have he := hemb ⟨2 * (K + 4) + j.val, by have := j.isLt; dsimp only [negPeelFinish0Test]; omega⟩ ch
        rw [he]
        have h1 : ¬ (2 * (K + 4) + j.val < K + 3) := by omega
        have h2 : 2 * (K + 4) + j.val ≠ K + 3 := by omega
        have h3 : 2 * (K + 4) + j.val ≠ K + 4 := by omega
        have h4 : 2 * (K + 4) + j.val < 3 * (K + 4) := by omega
        dsimp only [negPeelFinish0Test]; simp only [h1, h2, h3, h4, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hsub0 : 2 * (K + 4) + j.val - 2 * (K + 4) = 0 := by omega
          rw [ite_eq_left hsub0, ite_eq_left hj0]
          cases ch
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl
          · simp only [↓reduceIte]
            exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only [TestTM.exitFin, negPeelFinish0Test]; simp))) rfl rfl
        · have hsub_ne : 2 * (K + 4) + j.val - 2 * (K + 4) ≠ 0 := by omega
          rw [ite_eq_right hsub_ne, ite_eq_right hj0]
          exact tm_tr_eq (congrArg emb (Fin.ext (by dsimp only; omega))) rfl rfl)
      (rmTape regs mem (peelPos pos 0)) (fun slot => rmRawTape_track0 _ _ _ _ _ slot) (K + 1)
    have hg_eq : g ⟨(K + 1) % (K + 4), Nat.mod_lt _ hS⟩ =
        emb ⟨2 * (K + 4) + (K + 1), by dsimp only [negPeelFinish0Test]; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only; rw [hmod1]))
    rw [hg_eq] at hhome
    dsimp only [total]
    rw [detTM_run_add' M ((K + 3) + 1 + 1) (K + 2),
        detTM_run_add' M ((K + 3) + 1) 1,
        detTM_run_add' M (K + 3) 1,
        hinit, hwalk (K + 3) le_rfl, hw1, hw2, hhome]

/-- 2-state positive unpeel restoring `pos 0 = b₀` at cell `0`. -/
def posPeelFinish0 (b₀ : Bool) : SubTM where
  numStates := 2
  delta := fun q ch =>
    if q.val = 0 then
      (⟨1, by decide⟩, ch, 1)
    else
      (⟨2, by decide⟩, b₀, -1)
  move_bound := fun q _ => by
    by_cases h0 : q.val = 0 <;> simp [h0]

private theorem posPeelFinish0_runsIn {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (posPeelFinish0 (pos 0)).RunsIn 2 (-1) (rmTape regs mem (peelPos pos 0))
      (-1) (rmTape regs mem pos) := by
  intro M emb hemb
  have hs1 : M.run 1
      { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := -1, tape := rmTape regs mem (peelPos pos 0) } =
      { state := emb ⟨1, by dsimp only [posPeelFinish0]; omega⟩, head := 0,
        tape := rmTape regs mem (peelPos pos 0) } := by
    rw [detTM_step_eq]
    have he0 := hemb ⟨0, by dsimp only [posPeelFinish0]; omega⟩ (rmTape regs mem (peelPos pos 0) (-1))
    rw [he0]; dsimp only [posPeelFinish0]; simp only [↓reduceIte, tape_noop_write]
    rfl
  change M.run (1 + 1) _ = _
  rw [detTM_run_add', hs1, detTM_step_eq]
  have he1 := hemb ⟨1, by dsimp only [posPeelFinish0]; omega⟩ (rmTape regs mem (peelPos pos 0) 0)
  rw [he1]; dsimp only [posPeelFinish0, Fin.last]; simp only [one_ne_zero, ↓reduceIte]
  refine tm_cfg_eq rfl (by omega) ?_
  funext i
  by_cases hi : i = 0
  · subst hi; simp [rmTape, rmRawTape]
  · rw [ite_eq_right hi]
    by_cases hp : 0 ≤ i
    · have hne0 : i.toNat ≠ 0 := by omega
      have hnotlt : ¬ (i.toNat < 0) := by omega
      simp [rmTape, rmRawTape, hp, peelPos, hnotlt, hne0]
    · simp [rmTape, rmRawTape, hp]

/-- Finish unpeeling at depth `0` (`peelTape regs mem pos 0 ↦ rmTape regs mem pos`). -/
def microPeelFinish0 (K : ℕ) : SubTM :=
  SubTM.ite (negPeelFinish0Test K) (posPeelFinish0 true) (posPeelFinish0 false)

theorem microPeelFinish0_runsWithin {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (microPeelFinish0 K).RunsWithin (4 * (K + 4))
      (-1) (peelTape regs mem pos 0) (-1) (rmTape regs mem pos) := by
  have hn := negPeelFinish0Test_runsWithin regs mem pos
  have hp : (posPeelFinish0 (pos 0)).RunsWithin 2 (-1) (rmTape regs mem (peelPos pos 0))
      (-1) (rmTape regs mem pos) := ⟨2, le_rfl, posPeelFinish0_runsIn regs mem pos⟩
  have hbound : 3 * (K + 4) + 2 ≤ 4 * (K + 4) := by omega
  cases hb : pos 0
  · rw [hb] at hn hp; exact (SubTM.ite_runsWithin_false hn hp).mono hbound
  · rw [hb] at hn hp; exact (SubTM.ite_runsWithin_true hn hp).mono hbound

/-- Restore `peelTape regs mem pos k` completely back to `rmTape regs mem pos`. -/
def primPeelRestoreAll (K : ℕ) : SubTM :=
  (SubTM.whileLoop (microScratchPosTest K) (microPeelUnstep K)).seq (microPeelFinish0 K)

private theorem unpeelWhile_runsWithin {K : ℕ} (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) :
    ∀ (k : ℕ),
      (SubTM.whileLoop (microScratchPosTest K) (microPeelUnstep K)).RunsWithin
        (11 * (K + 4) * (k + 1) ^ 2)
        (-1) (peelTape regs mem pos k) (-1) (peelTape regs mem pos 0) := by
  intro k
  induction k with
  | zero =>
    have ht := microScratchPosTest_runsWithin regs mem pos 0
    simp only [lt_self_iff_false, decide_false] at ht
    exact (SubTM.whileLoop_runsWithin_false ht).mono (by nlinarith)
  | succ k ih =>
    have ht := microScratchPosTest_runsWithin regs mem pos (k + 1)
    simp only [Nat.zero_lt_succ, decide_true] at ht
    have hb := microPeelUnstep_runsWithin regs mem pos (k + 1) (Nat.zero_lt_succ k)
    simp only [Nat.add_sub_cancel] at hb
    refine (SubTM.whileLoop_runsWithin_step ht hb ih).mono ?_
    nlinarith

theorem primPeelRestoreAll_runsWithin {K : ℕ} (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) (k : ℕ) :
    (primPeelRestoreAll K).RunsWithin (15 * (K + 4) * (k + 2) ^ 2)
      (-1) (peelTape regs mem pos k) (-1) (rmTape regs mem pos) := by
  have h1 := unpeelWhile_runsWithin regs mem pos k
  have h2 := microPeelFinish0_runsWithin regs mem pos
  have hquad : 11 * (k + 1) ^ 2 + 4 ≤ 15 * (k + 2) ^ 2 := by
    have hpow : (k + 1) ^ 2 ≤ (k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hpos : 1 ≤ (k + 2) ^ 2 := Nat.one_le_pow 2 (k + 2) (by omega)
    omega
  have hbound : 11 * (K + 4) * (k + 1) ^ 2 + 4 * (K + 4) ≤ 15 * (K + 4) * (k + 2) ^ 2 :=
    calc 11 * (K + 4) * (k + 1) ^ 2 + 4 * (K + 4)
        = (K + 4) * (11 * (k + 1) ^ 2 + 4) := by ring
      _ ≤ (K + 4) * (15 * (k + 2) ^ 2) := Nat.mul_le_mul_left _ hquad
      _ = 15 * (K + 4) * (k + 2) ^ 2 := by ring
  exact (SubTM.seq_runsWithin h1 h2).mono hbound

/-- Core Primitive 6: Lossless random-access read of `pos (regs rAddr)` on the positive input tape! -/
def primTestInput {K : ℕ} (rAddr : Fin K) : TestTM :=
  ((peelToReg rAddr).seqTest (microReadSaveAtScratch K)).cleanup (primPeelRestoreAll K)

theorem primTestInput_runsWithin {K : ℕ} (rAddr : Fin K)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (primTestInput rAddr).RunsWithin (36 * (K + 4) * (regs rAddr + 2) ^ 2)
      (-1) (rmTape regs mem pos) (pos (regs rAddr)) (-1) (rmTape regs mem pos) := by
  have h1 := peelToReg_runsWithin rAddr regs mem pos
  have h2 := microReadSaveAtScratch_runsWithin regs mem pos (regs rAddr)
  have h3 := primPeelRestoreAll_runsWithin regs mem pos (regs rAddr)
  set r := regs rAddr
  have hbound :
      15 * (K + 4) * (r + 2) ^ 2 + 6 * (K + 4) * (r + 1) + 15 * (K + 4) * (r + 2) ^ 2 ≤
        36 * (K + 4) * (r + 2) ^ 2 :=
    calc 15 * (K + 4) * (r + 2) ^ 2 + 6 * (K + 4) * (r + 1) + 15 * (K + 4) * (r + 2) ^ 2
        = (K + 4) * (30 * (r + 2) ^ 2 + 6 * (r + 1)) := by ring
      _ ≤ (K + 4) * (36 * (r + 2) ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = 36 * (K + 4) * (r + 2) ^ 2 := by ring
  exact (TestTM.cleanup_runsWithin (SubTM.seqTest_runsWithin h1 h2) h3).mono hbound

/-! ### Reversible `walkAcceptSub` & `buildSearchWalkDetTM` (for Zero-Hypothesis Karp–Lipton) -/

/-- 5-state reversible positive-tail verifier on `peelTape regs mem pos N`:
state `2` (`q_walkAccept`) walks right across `j > N` staying in state `2` forever if
`∀ j > N, pos j = false`, or bounces off the first `j₀ > N` with `pos j₀ = true`, erases its
trail back to the `+N` `false` backstop, and returns to `-1` leaving `peelTape` untouched. -/
def walkAcceptSub : SubTM where
  numStates := 5
  delta := fun q ch =>
    if q.val = 0 then
      (⟨1, by decide⟩, false, 1)
    else if q.val = 1 then
      if ch then (⟨1, by decide⟩, true, 1) else (⟨2, by decide⟩, false, 1)
    else if q.val = 2 then
      if ch then (⟨3, by decide⟩, true, -1) else (⟨2, by decide⟩, true, 1)
    else if q.val = 3 then
      if ch then (⟨3, by decide⟩, false, -1) else (⟨4, by decide⟩, false, -1)
    else
      if ch then (⟨4, by decide⟩, true, -1) else (⟨5, by decide⟩, true, 0)
  move_bound := fun q ch => by
    by_cases h0 : q.val = 0
    · simp [h0]
    · by_cases h1 : q.val = 1
      · cases ch <;> simp [h1]
      · by_cases h2 : q.val = 2
        · cases ch <;> simp [h2]
        · by_cases h3 : q.val = 3 <;> cases ch <;> simp [h0, h1, h2, h3]

@[simp] theorem walkAcceptSub_numStates : walkAcceptSub.numStates = 5 := rfl

theorem walkAcceptSub_forever {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool)
    (pos : ℕ → Bool) (N : ℕ) (hTail : ∀ j > N, pos j = false)
    (M : DetTM) (emb : Fin (walkAcceptSub.numStates + 1) → Fin M.numStates)
    (hemb : ∀ (q : Fin walkAcceptSub.numStates) (b : Bool),
      M.delta (emb ⟨q.val, by omega⟩) b =
        (emb (walkAcceptSub.delta q b).1, (walkAcceptSub.delta q b).2.1, (walkAcceptSub.delta q b).2.2)) :
    ∀ t ≥ N + 2,
      (M.run t { state := emb ⟨0, by decide⟩, head := -1, tape := peelTape regs mem pos N }).state =
        emb ⟨2, by decide⟩ := by
  let tp₀ := peelTape regs mem pos N
  let tp₁ : ℤ → Bool := fun i => if i = -1 then false else tp₀ i
  have hs0 : M.run 1 { state := emb ⟨0, by decide⟩, head := -1, tape := tp₀ } =
      { state := emb ⟨1, by decide⟩, head := 0, tape := tp₁ } := by
    rw [detTM_step_eq]; have he := hemb ⟨0, by decide⟩ (tp₀ (-1))
    rw [he]; dsimp only [walkAcceptSub]; simp only [↓reduceIte]
    exact tm_cfg_eq rfl (by omega) rfl
  have hwalk1 := walkRightOnes_run M (emb ⟨1, by decide⟩) tp₁
    (by have he := hemb ⟨1, by decide⟩ true; rw [he]; dsimp only [walkAcceptSub]; simp)
    0 N (fun u hu => by
      simp only [zero_add]; have hne : ((u : ℕ) : ℤ) ≠ -1 := by omega
      dsimp only [tp₁, tp₀, peelTape]; rw [ite_eq_right hne, rmRawTape_pos]; simp [peelPos, hu])
  simp only [zero_add] at hwalk1
  have htpN : tp₁ (N : ℤ) = false := by
    have hne : (N : ℤ) ≠ -1 := by omega
    dsimp only [tp₁, tp₀, peelTape]; rw [ite_eq_right hne, rmRawTape_pos]; simp [peelPos]
  have hsN : M.run 1 { state := emb ⟨1, by decide⟩, head := (N : ℤ), tape := tp₁ } =
      { state := emb ⟨2, by decide⟩, head := ((N + 1 : ℕ) : ℤ), tape := tp₁ } := by
    rw [detTM_step_eq]; have he := hemb ⟨1, by decide⟩ (tp₁ (N : ℤ))
    rw [he, htpN]; dsimp only [walkAcceptSub]
    simp only [one_ne_zero, Bool.false_eq_true, ↓reduceIte]
    have hnoop : (fun i => if i = (N : ℤ) then false else tp₁ i) = tp₁ := by
      have h := tape_noop_write tp₁ (N : ℤ); rw [htpN] at h; exact h
    exact tm_cfg_eq rfl (by omega) hnoop
  let tpTrail : ℕ → ℤ → Bool := fun d i =>
    if ((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + d : ℕ) : ℤ) then true else tp₁ i
  have htrail_step : ∀ d : ℕ,
      M.run d { state := emb ⟨2, by decide⟩, head := ((N + 1 : ℕ) : ℤ), tape := tp₁ } =
        { state := emb ⟨2, by decide⟩, head := ((N + 1 + d : ℕ) : ℤ), tape := tpTrail d } := by
    intro d
    induction d with
    | zero =>
      have h0 : tpTrail 0 = tp₁ := by
        funext i; dsimp only [tpTrail]
        have hnot : ¬ (((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + 0 : ℕ) : ℤ)) := by omega
        rw [ite_eq_right hnot]
      rw [h0]; rfl
    | succ d ih =>
      rw [detTM_run_add' M d 1, ih, detTM_step_eq]
      have htp_cur : tpTrail d ((N + 1 + d : ℕ) : ℤ) = false := by
        dsimp only [tpTrail]
        have hnot : ¬ (((N + 1 : ℕ) : ℤ) ≤ ((N + 1 + d : ℕ) : ℤ) ∧
            ((N + 1 + d : ℕ) : ℤ) < ((N + 1 + d : ℕ) : ℤ)) := by omega
        rw [ite_eq_right hnot]
        have hne : ((N + 1 + d : ℕ) : ℤ) ≠ -1 := by omega
        dsimp only [tp₁, tp₀, peelTape]; rw [ite_eq_right hne, rmRawTape_pos]
        have hgt : N + 1 + d > N := by omega
        have hnot1 : ¬ (N + 1 + d < N) := by omega
        have hnot2 : N + 1 + d ≠ N := by omega
        simp only [peelPos, hnot1, hnot2, ↓reduceIte]
        exact hTail (N + 1 + d) hgt
      have he := hemb ⟨2, by decide⟩ (tpTrail d ((N + 1 + d : ℕ) : ℤ))
      rw [he, htp_cur]; dsimp only [walkAcceptSub]
      simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte]
      refine tm_cfg_eq rfl (by omega) ?_
      funext i; dsimp only [tpTrail]
      by_cases hi : i = ((N + 1 + d : ℕ) : ℤ)
      · subst hi
        simp only [↓reduceIte]
        have hcond : ((N + 1 : ℕ) : ℤ) ≤ ((N + 1 + d : ℕ) : ℤ) ∧
            ((N + 1 + d : ℕ) : ℤ) < ((N + 1 + (d + 1) : ℕ) : ℤ) := by omega
        rw [ite_eq_left hcond]
      · rw [ite_eq_right hi]
        by_cases h1 : ((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + d : ℕ) : ℤ)
        · have h2 : ((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + (d + 1) : ℕ) : ℤ) := by omega
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h2 : ¬ (((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + (d + 1) : ℕ) : ℤ)) := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
  intro t ht
  have hsplit : t = 1 + N + 1 + (t - (N + 2)) := by omega
  rw [hsplit, detTM_run_add', detTM_run_add', detTM_run_add', hs0, hwalk1, hsN,
    htrail_step (t - (N + 2))]

theorem walkAcceptSub_bounce {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool)
    (pos : ℕ → Bool) (N M_max : ℕ) (hex : ∃ j > N, j ≤ M_max ∧ pos j = true) :
    walkAcceptSub.RunsWithin (2 * M_max + 6)
      (-1) (peelTape regs mem pos N) (-1) (peelTape regs mem pos N) := by
  classical
  have hex' : ∃ j, j > N ∧ pos j = true := by
    obtain ⟨j, hj1, _, hj2⟩ := hex; exact ⟨j, hj1, hj2⟩
  let j₀ := Nat.find hex'
  obtain ⟨hj₀_gt, hj₀_true⟩ := Nat.find_spec hex'
  have hj₀_le : j₀ ≤ M_max := by
    obtain ⟨j, hj1, hj_le, hj2⟩ := hex
    exact le_trans (Nat.find_le ⟨hj1, hj2⟩) hj_le
  have hj₀_min : ∀ u, N < u → u < j₀ → pos u = false := by
    intro u hu1 hu2
    have hnot := Nat.find_min hex' hu2
    cases hpu : pos u
    · rfl
    · exfalso; exact hnot ⟨hu1, hpu⟩
  let d₀ := j₀ - (N + 1)
  have hj₀_eq : N + 1 + d₀ = j₀ := by omega
  let total := 1 + N + 1 + d₀ + 1 + d₀ + 1 + N + 1
  have hbound : total ≤ 2 * M_max + 6 := by dsimp only [total]; omega
  refine ⟨total, hbound, fun M emb hemb => ?_⟩
  let tp₀ := peelTape regs mem pos N
  let tp₁ : ℤ → Bool := fun i => if i = -1 then false else tp₀ i
  have hs0 : M.run 1 { state := emb ⟨0, Nat.zero_lt_succ _⟩, head := -1, tape := tp₀ } =
      { state := emb ⟨1, by decide⟩, head := 0, tape := tp₁ } := by
    rw [detTM_step_eq]; have he := hemb ⟨0, by decide⟩ (tp₀ (-1))
    rw [he]; dsimp only [walkAcceptSub]; simp only [↓reduceIte]
    exact tm_cfg_eq rfl (by omega) rfl
  have hwalk1 := walkRightOnes_run M (emb ⟨1, by decide⟩) tp₁
    (by have he := hemb ⟨1, by decide⟩ true; rw [he]; dsimp only [walkAcceptSub]; simp)
    0 N (fun u hu => by
      simp only [zero_add]; have hne : ((u : ℕ) : ℤ) ≠ -1 := by omega
      dsimp only [tp₁, tp₀, peelTape]; rw [ite_eq_right hne, rmRawTape_pos]; simp [peelPos, hu])
  simp only [zero_add] at hwalk1
  have htpN : tp₁ (N : ℤ) = false := by
    have hne : (N : ℤ) ≠ -1 := by omega
    dsimp only [tp₁, tp₀, peelTape]; rw [ite_eq_right hne, rmRawTape_pos]; simp [peelPos]
  have hsN : M.run 1 { state := emb ⟨1, by decide⟩, head := (N : ℤ), tape := tp₁ } =
      { state := emb ⟨2, by decide⟩, head := ((N + 1 : ℕ) : ℤ), tape := tp₁ } := by
    rw [detTM_step_eq]; have he := hemb ⟨1, by decide⟩ (tp₁ (N : ℤ))
    rw [he, htpN]; dsimp only [walkAcceptSub]
    simp only [one_ne_zero, Bool.false_eq_true, ↓reduceIte]
    have hnoop : (fun i => if i = (N : ℤ) then false else tp₁ i) = tp₁ := by
      have h := tape_noop_write tp₁ (N : ℤ); rw [htpN] at h; exact h
    exact tm_cfg_eq rfl (by omega) hnoop
  let tpTrail : ℕ → ℤ → Bool := fun d i =>
    if ((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + d : ℕ) : ℤ) then true else tp₁ i
  have htrail : ∀ d (hd : d ≤ d₀),
      M.run d { state := emb ⟨2, by decide⟩, head := ((N + 1 : ℕ) : ℤ), tape := tp₁ } =
        { state := emb ⟨2, by decide⟩, head := ((N + 1 + d : ℕ) : ℤ), tape := tpTrail d } := by
    intro d
    induction d with
    | zero =>
      intro _
      have h0 : tpTrail 0 = tp₁ := by
        funext i; dsimp only [tpTrail]
        have hnot : ¬ (((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + 0 : ℕ) : ℤ)) := by omega
        rw [ite_eq_right hnot]
      rw [h0]; rfl
    | succ d ih =>
      intro hd
      rw [detTM_run_add' M d 1, ih (by omega), detTM_step_eq]
      have htp_cur : tpTrail d ((N + 1 + d : ℕ) : ℤ) = false := by
        dsimp only [tpTrail]
        have hnot : ¬ (((N + 1 : ℕ) : ℤ) ≤ ((N + 1 + d : ℕ) : ℤ) ∧
            ((N + 1 + d : ℕ) : ℤ) < ((N + 1 + d : ℕ) : ℤ)) := by omega
        rw [ite_eq_right hnot]
        have hne : ((N + 1 + d : ℕ) : ℤ) ≠ -1 := by omega
        dsimp only [tp₁, tp₀, peelTape]; rw [ite_eq_right hne, rmRawTape_pos]
        have hgt : N < N + 1 + d := by omega
        have hlt_j0 : N + 1 + d < j₀ := by omega
        have hnot1 : ¬ (N + 1 + d < N) := by omega
        have hnot2 : N + 1 + d ≠ N := by omega
        simp only [peelPos, hnot1, hnot2, ↓reduceIte]
        exact hj₀_min (N + 1 + d) hgt hlt_j0
      have he := hemb ⟨2, by decide⟩ (tpTrail d ((N + 1 + d : ℕ) : ℤ))
      rw [he, htp_cur]; dsimp only [walkAcceptSub]
      simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte]
      refine tm_cfg_eq rfl (by omega) ?_
      funext i; dsimp only [tpTrail]
      by_cases hi : i = ((N + 1 + d : ℕ) : ℤ)
      · subst hi
        simp only [↓reduceIte]
        have hcond : ((N + 1 : ℕ) : ℤ) ≤ ((N + 1 + d : ℕ) : ℤ) ∧
            ((N + 1 + d : ℕ) : ℤ) < ((N + 1 + (d + 1) : ℕ) : ℤ) := by omega
        rw [ite_eq_left hcond]
      · rw [ite_eq_right hi]
        by_cases h1 : ((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + d : ℕ) : ℤ)
        · have h2 : ((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + (d + 1) : ℕ) : ℤ) := by omega
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h2 : ¬ (((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + (d + 1) : ℕ) : ℤ)) := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
  have htp_j0 : tpTrail d₀ (j₀ : ℤ) = true := by
    dsimp only [tpTrail]
    have hnot : ¬ (((N + 1 : ℕ) : ℤ) ≤ (j₀ : ℤ) ∧ (j₀ : ℤ) < ((N + 1 + d₀ : ℕ) : ℤ)) := by omega
    rw [ite_eq_right hnot]
    have hne : (j₀ : ℤ) ≠ -1 := by omega
    dsimp only [tp₁, tp₀, peelTape]; rw [ite_eq_right hne, rmRawTape_pos]
    have hnot1 : ¬ (j₀ < N) := by omega
    have hnot2 : j₀ ≠ N := by omega
    simp only [peelPos, hnot1, hnot2, ↓reduceIte]
    exact hj₀_true
  have hbounce : M.run 1
      { state := emb ⟨2, by decide⟩, head := (j₀ : ℤ), tape := tpTrail d₀ } =
      { state := emb ⟨3, by decide⟩, head := ((N + d₀ : ℕ) : ℤ), tape := tpTrail d₀ } := by
    rw [detTM_step_eq]; have he := hemb ⟨2, by decide⟩ (tpTrail d₀ (j₀ : ℤ))
    rw [he, htp_j0]; dsimp only [walkAcceptSub]
    simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    have hnoop : (fun i => if i = (j₀ : ℤ) then true else tpTrail d₀ i) = tpTrail d₀ := by
      have h := tape_noop_write (tpTrail d₀) (j₀ : ℤ); rw [htp_j0] at h; exact h
    exact tm_cfg_eq rfl (by omega) hnoop
  have herase : ∀ c (hc : c ≤ d₀),
      M.run c { state := emb ⟨3, by decide⟩, head := ((N + d₀ : ℕ) : ℤ), tape := tpTrail d₀ } =
        { state := emb ⟨3, by decide⟩, head := ((N + (d₀ - c) : ℕ) : ℤ), tape := tpTrail (d₀ - c) } := by
    intro c
    induction c with
    | zero => intro _; simp [DetTM.run]
    | succ c ih =>
      intro hc
      rw [detTM_run_add' M c 1, ih (by omega), detTM_step_eq]
      have hcur_true : tpTrail (d₀ - c) ((N + (d₀ - c) : ℕ) : ℤ) = true := by
        dsimp only [tpTrail]
        have hcond : ((N + 1 : ℕ) : ℤ) ≤ ((N + (d₀ - c) : ℕ) : ℤ) ∧
            ((N + (d₀ - c) : ℕ) : ℤ) < ((N + 1 + (d₀ - c) : ℕ) : ℤ) := by omega
        rw [ite_eq_left hcond]
      have he := hemb ⟨3, by decide⟩ (tpTrail (d₀ - c) ((N + (d₀ - c) : ℕ) : ℤ))
      rw [he, hcur_true]; dsimp only [walkAcceptSub]
      simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
      refine tm_cfg_eq rfl (by omega) ?_
      funext i; dsimp only [tpTrail]
      by_cases hi : i = ((N + (d₀ - c) : ℕ) : ℤ)
      · subst hi
        simp only [↓reduceIte]
        have hnot : ¬ (((N + 1 : ℕ) : ℤ) ≤ ((N + (d₀ - c) : ℕ) : ℤ) ∧
            ((N + (d₀ - c) : ℕ) : ℤ) < ((N + 1 + (d₀ - (c + 1)) : ℕ) : ℤ)) := by omega
        rw [ite_eq_right hnot]
        have hne : ((N + (d₀ - c) : ℕ) : ℤ) ≠ -1 := by omega
        dsimp only [tp₁, tp₀, peelTape]; rw [ite_eq_right hne, rmRawTape_pos]
        have hgt : N < N + (d₀ - c) := by omega
        have hlt_j : N + (d₀ - c) < j₀ := by omega
        have hnot1 : ¬ (N + (d₀ - c) < N) := by omega
        have hnot2 : N + (d₀ - c) ≠ N := by omega
        simp only [peelPos, hnot1, hnot2, ↓reduceIte]
        exact (hj₀_min (N + (d₀ - c)) hgt hlt_j).symm
      · rw [ite_eq_right hi]
        by_cases h1 : ((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + (d₀ - c) : ℕ) : ℤ)
        · have h2 : ((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + (d₀ - (c + 1)) : ℕ) : ℤ) := by omega
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h2 : ¬ (((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + (d₀ - (c + 1)) : ℕ) : ℤ)) := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
  have htrail0 : tpTrail 0 = tp₁ := by
    funext i; dsimp only [tpTrail]
    have hnot : ¬ (((N + 1 : ℕ) : ℤ) ≤ i ∧ i < ((N + 1 + 0 : ℕ) : ℤ)) := by omega
    rw [ite_eq_right hnot]
  have hs_backstop : M.run 1
      { state := emb ⟨3, by decide⟩, head := (N : ℤ), tape := tp₁ } =
      { state := emb ⟨4, by decide⟩, head := (N : ℤ) - 1, tape := tp₁ } := by
    rw [detTM_step_eq]; have he := hemb ⟨3, by decide⟩ (tp₁ (N : ℤ))
    rw [he, htpN]; dsimp only [walkAcceptSub]
    simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte]
    have hnoop : (fun i => if i = (N : ℤ) then false else tp₁ i) = tp₁ := by
      have h := tape_noop_write tp₁ (N : ℤ); rw [htpN] at h; exact h
    exact tm_cfg_eq rfl rfl hnoop
  have hwalk4 := walkLeftOnes_run M (emb ⟨4, by decide⟩) tp₁
    (by have he := hemb ⟨4, by decide⟩ true; rw [he]; dsimp only [walkAcceptSub]; simp)
    ((N : ℤ) - 1) N (fun u hu => by
      have hne : ((N : ℤ) - 1) - (u : ℤ) ≠ -1 := by omega
      dsimp only [tp₁, tp₀, peelTape]; rw [ite_eq_right hne]
      have hz : ((N - 1 - u : ℕ) : ℤ) = ((N : ℤ) - 1) - (u : ℤ) := by omega
      rw [← hz, rmRawTape_pos]
      have hlt : N - 1 - u < N := by omega
      simp [peelPos, hlt])
  have hhd_m1 : ((N : ℤ) - 1) - (N : ℤ) = -1 := by omega
  rw [hhd_m1] at hwalk4
  have htp1_m1 : tp₁ (-1) = false := by simp [tp₁]
  have htp1_restore : (fun i => if i = -1 then true else tp₁ i) = tp₀ := by
    funext i
    by_cases hi : i = -1
    · subst hi; simp only [↓reduceIte, tp₀, peelTape]
      have htr0 := rmRawTape_track0 regs mem (peelSave pos N) (some N) (peelPos pos N) 0
      simpa [negCell_zero] using htr0.symm
    · simp [tp₁, hi]
  dsimp only [total]
  rw [detTM_run_add' M (1 + N + 1 + d₀ + 1 + d₀ + 1 + N) 1,
      detTM_run_add' M (1 + N + 1 + d₀ + 1 + d₀ + 1) N,
      detTM_run_add' M (1 + N + 1 + d₀ + 1 + d₀) 1,
      detTM_run_add' M (1 + N + 1 + d₀ + 1) d₀,
      detTM_run_add' M (1 + N + 1 + d₀) 1,
      detTM_run_add' M (1 + N + 1) d₀,
      detTM_run_add' M (1 + N) 1,
      detTM_run_add' M 1 N,
      hs0, hwalk1, hsN, htrail d₀ le_rfl]
  have hcast_j0 : ((N + 1 + d₀ : ℕ) : ℤ) = (j₀ : ℤ) := by rw [hj₀_eq]
  rw [hcast_j0, hbounce, herase d₀ le_rfl]
  simp only [Nat.sub_self, Nat.add_zero, htrail0]
  rw [hs_backstop, hwalk4, detTM_step_eq]
  have he4 := hemb ⟨4, by decide⟩ (tp₁ (-1))
  rw [he4, htp1_m1]; dsimp only [walkAcceptSub, Fin.last]
  simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte, add_zero]
  exact tm_cfg_eq rfl rfl htp1_restore

/-! ### Reusable `buildSearchWalkDetTM` Outer-Loop Machine Builder -/

def swMapInit (nI _nC _nP _nR _nN u : ℕ) : ℕ :=
  if u < nI then u else nI

def swMapCheck (nI nC nP nR nN u : ℕ) : ℕ :=
  if u < nC then nI + u
  else if u = nC then (if 0 < nP then nI + nC else nI + nC + nP)
  else (if 0 < nN then nI + nC + nP + 5 + nR else nI)

def swMapPeel (nI nC nP _nR _nN u : ℕ) : ℕ :=
  if u < nP then nI + nC + u else nI + nC + nP

def swMapWalk (nI nC nP nR _nN u : ℕ) : ℕ :=
  if u < 5 then nI + nC + nP + u
  else (if 0 < nR then nI + nC + nP + 5 else nI)

def swMapRestore (nI nC nP nR _nN u : ℕ) : ℕ :=
  if u < nR then nI + nC + nP + 5 + u else nI

def swMapNext (nI nC nP nR nN u : ℕ) : ℕ :=
  if u < nN then nI + nC + nP + 5 + nR + u else nI

theorem swMapInit_lt (nI nC nP nR nN u : ℕ) (_ : u < nI + 1) :
    swMapInit nI nC nP nR nN u < nI + nC + nP + 5 + nR + nN := by
  unfold swMapInit; split_ifs <;> omega

theorem swMapCheck_lt (nI nC nP nR nN u : ℕ) (_ : u < nC + 2) :
    swMapCheck nI nC nP nR nN u < nI + nC + nP + 5 + nR + nN := by
  unfold swMapCheck; split_ifs <;> omega

theorem swMapPeel_lt (nI nC nP nR nN u : ℕ) (_ : u < nP + 1) :
    swMapPeel nI nC nP nR nN u < nI + nC + nP + 5 + nR + nN := by
  unfold swMapPeel; split_ifs <;> omega

theorem swMapWalk_lt (nI nC nP nR nN u : ℕ) (_ : u < 6) :
    swMapWalk nI nC nP nR nN u < nI + nC + nP + 5 + nR + nN := by
  unfold swMapWalk; split_ifs <;> omega

theorem swMapRestore_lt (nI nC nP nR nN u : ℕ) (_ : u < nR + 1) :
    swMapRestore nI nC nP nR nN u < nI + nC + nP + 5 + nR + nN := by
  unfold swMapRestore; split_ifs <;> omega

theorem swMapNext_lt (nI nC nP nR nN u : ℕ) (_ : u < nN + 1) :
    swMapNext nI nC nP nR nN u < nI + nC + nP + 5 + nR + nN := by
  unfold swMapNext; split_ifs <;> omega

/-- Assemble an outer search loop `DetTM` whose `acceptState` is state `2` (`q_walkAccept`) of
`walkAcceptSub`: runs `Init`, then loops `Check` -> (if `true`: `Peel`, `walkAcceptSub`,
`RestoreAndNext`; if `false`: `NextOnly`). -/
def buildSearchWalkDetTM (Init : SubTM) (Check : TestTM) (Peel : SubTM)
    (RestoreAndNext : SubTM) (NextOnly : SubTM) : DetTM where
  numStates := Init.numStates + Check.numStates + Peel.numStates + 5 +
    RestoreAndNext.numStates + NextOnly.numStates
  hStates := by omega
  startState := ⟨0, by omega⟩
  acceptState := ⟨Init.numStates + Check.numStates + Peel.numStates + 2, by omega⟩
  delta := fun q b =>
    let nI := Init.numStates
    let nC := Check.numStates
    let nP := Peel.numStates
    let nR := RestoreAndNext.numStates
    let nN := NextOnly.numStates
    if h1 : q.val < nI then
      let tr := Init.delta ⟨q.val, h1⟩ b
      (⟨swMapInit nI nC nP nR nN tr.1.val, swMapInit_lt nI nC nP nR nN tr.1.val tr.1.isLt⟩,
        tr.2.1, tr.2.2)
    else if h2 : q.val < nI + nC then
      let tr := Check.delta ⟨q.val - nI, by omega⟩ b
      (⟨swMapCheck nI nC nP nR nN tr.1.val, swMapCheck_lt nI nC nP nR nN tr.1.val tr.1.isLt⟩,
        tr.2.1, tr.2.2)
    else if h3 : q.val < nI + nC + nP then
      let tr := Peel.delta ⟨q.val - (nI + nC), by omega⟩ b
      (⟨swMapPeel nI nC nP nR nN tr.1.val, swMapPeel_lt nI nC nP nR nN tr.1.val tr.1.isLt⟩,
        tr.2.1, tr.2.2)
    else if h4 : q.val < nI + nC + nP + 5 then
      let tr := walkAcceptSub.delta ⟨q.val - (nI + nC + nP), by dsimp only [walkAcceptSub]; omega⟩ b
      (⟨swMapWalk nI nC nP nR nN tr.1.val,
          swMapWalk_lt nI nC nP nR nN tr.1.val (by dsimp only [walkAcceptSub] at tr; exact tr.1.isLt)⟩,
        tr.2.1, tr.2.2)
    else if h5 : q.val < nI + nC + nP + 5 + nR then
      let tr := RestoreAndNext.delta ⟨q.val - (nI + nC + nP + 5), by omega⟩ b
      (⟨swMapRestore nI nC nP nR nN tr.1.val, swMapRestore_lt nI nC nP nR nN tr.1.val tr.1.isLt⟩,
        tr.2.1, tr.2.2)
    else
      let tr := NextOnly.delta ⟨q.val - (nI + nC + nP + 5 + nR), by omega⟩ b
      (⟨swMapNext nI nC nP nR nN tr.1.val, swMapNext_lt nI nC nP nR nN tr.1.val tr.1.isLt⟩,
        tr.2.1, tr.2.2)
  move_bound := fun q b => by
    dsimp only
    by_cases h1 : q.val < Init.numStates
    · simp only [h1, ↓reduceDIte]; exact Init.move_bound _ b
    · by_cases h2 : q.val < Init.numStates + Check.numStates
      · simp only [h1, h2, ↓reduceDIte]; exact Check.move_bound _ b
      · by_cases h3 : q.val < Init.numStates + Check.numStates + Peel.numStates
        · simp only [h1, h2, h3, ↓reduceDIte]; exact Peel.move_bound _ b
        · by_cases h4 : q.val < Init.numStates + Check.numStates + Peel.numStates + 5
          · simp only [h1, h2, h3, h4, ↓reduceDIte]; exact walkAcceptSub.move_bound _ b
          · by_cases h5 : q.val < Init.numStates + Check.numStates + Peel.numStates + 5 + RestoreAndNext.numStates
            · simp only [h1, h2, h3, h4, h5, ↓reduceDIte]; exact RestoreAndNext.move_bound _ b
            · simp only [h1, h2, h3, h4, h5, ↓reduceDIte]; exact NextOnly.move_bound _ b

/-- One non-halting search iteration of `buildSearchWalkDetTM`: either `Check` returns `false`
and `NextOnly` advances, OR `Check` returns `true`, `Peel` runs, `walkAcceptSub` bounces, and
`RestoreAndNext` restores and advances. -/
def SearchWalkIter (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM)
    (B : ℕ) (tp_in tp_out : ℤ → Bool) : Prop :=
  (∃ (B₁ B₂ : ℕ) (tp_mid : ℤ → Bool),
    B₁ + B₂ ≤ B ∧
    Check.RunsWithin B₁ (-1) tp_in false (-1) tp_mid ∧
    NextOnly.RunsWithin B₂ (-1) tp_mid (-1) tp_out) ∨
  (∃ (B₁ B₂ B₃ B₄ : ℕ) (tp₁ tp₂ tp₃ : ℤ → Bool),
    B₁ + B₂ + B₃ + B₄ ≤ B ∧
    Check.RunsWithin B₁ (-1) tp_in true (-1) tp₁ ∧
    Peel.RunsWithin B₂ (-1) tp₁ (-1) tp₂ ∧
    walkAcceptSub.RunsWithin B₃ (-1) tp₂ (-1) tp₃ ∧
    RestoreAndNext.RunsWithin B₄ (-1) tp₃ (-1) tp_out)

def swQLoop (Init : SubTM) (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM) :
    Fin (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).numStates :=
  ⟨Init.numStates, by dsimp only [buildSearchWalkDetTM]; omega⟩

def swEmbInit (Init : SubTM) (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM)
    (i : Fin (Init.numStates + 1)) :
    Fin (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).numStates :=
  ⟨swMapInit Init.numStates Check.numStates Peel.numStates RestoreAndNext.numStates NextOnly.numStates i.val,
    swMapInit_lt _ _ _ _ _ _ i.isLt⟩

def swEmbCheck (Init : SubTM) (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM)
    (i : Fin (Check.numStates + 2)) :
    Fin (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).numStates :=
  ⟨swMapCheck Init.numStates Check.numStates Peel.numStates RestoreAndNext.numStates NextOnly.numStates i.val,
    swMapCheck_lt _ _ _ _ _ _ i.isLt⟩

def swEmbPeel (Init : SubTM) (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM)
    (i : Fin (Peel.numStates + 1)) :
    Fin (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).numStates :=
  ⟨swMapPeel Init.numStates Check.numStates Peel.numStates RestoreAndNext.numStates NextOnly.numStates i.val,
    swMapPeel_lt _ _ _ _ _ _ i.isLt⟩

def swEmbWalk (Init : SubTM) (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM)
    (i : Fin (walkAcceptSub.numStates + 1)) :
    Fin (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).numStates :=
  ⟨swMapWalk Init.numStates Check.numStates Peel.numStates RestoreAndNext.numStates NextOnly.numStates i.val,
    swMapWalk_lt _ _ _ _ _ _ (by dsimp only [walkAcceptSub] at i; exact i.isLt)⟩

def swEmbRestore (Init : SubTM) (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM)
    (i : Fin (RestoreAndNext.numStates + 1)) :
    Fin (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).numStates :=
  ⟨swMapRestore Init.numStates Check.numStates Peel.numStates RestoreAndNext.numStates NextOnly.numStates i.val,
    swMapRestore_lt _ _ _ _ _ _ i.isLt⟩

def swEmbNext (Init : SubTM) (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM)
    (i : Fin (NextOnly.numStates + 1)) :
    Fin (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).numStates :=
  ⟨swMapNext Init.numStates Check.numStates Peel.numStates RestoreAndNext.numStates NextOnly.numStates i.val,
    swMapNext_lt _ _ _ _ _ _ i.isLt⟩

private theorem swEmbInit_delta (Init : SubTM) (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM)
    (q : Fin Init.numStates) (b : Bool) :
    (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).delta
      (swEmbInit Init Check Peel RestoreAndNext NextOnly ⟨q.val, by omega⟩) b =
      (swEmbInit Init Check Peel RestoreAndNext NextOnly (Init.delta q b).1,
        (Init.delta q b).2.1, (Init.delta q b).2.2) := by
  dsimp only [buildSearchWalkDetTM, swEmbInit]
  have h1 : swMapInit Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val < Init.numStates := by
    dsimp only [swMapInit]; rw [ite_eq_left q.isLt]; exact q.isLt
  rw [dite_eq_left h1]
  have hq_eq : (⟨swMapInit Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val, h1⟩ : Fin Init.numStates) = q := by
    apply Fin.ext; dsimp only [swMapInit]; rw [ite_eq_left q.isLt]
  refine tm_tr_eq (Fin.ext ?_) ?_ ?_
  · dsimp only; rw [hq_eq]
  · rw [hq_eq]
  · rw [hq_eq]

private theorem swEmbCheck_delta (Init : SubTM) (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM)
    (q : Fin Check.numStates) (b : Bool) :
    (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).delta
      (swEmbCheck Init Check Peel RestoreAndNext NextOnly ⟨q.val, by omega⟩) b =
      (swEmbCheck Init Check Peel RestoreAndNext NextOnly (Check.delta q b).1,
        (Check.delta q b).2.1, (Check.delta q b).2.2) := by
  dsimp only [buildSearchWalkDetTM, swEmbCheck]
  have hq : swMapCheck Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val = Init.numStates + q.val := by
    dsimp only [swMapCheck]; rw [ite_eq_left q.isLt]
  have h1 : ¬ (swMapCheck Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val < Init.numStates) := by rw [hq]; omega
  have h2 : swMapCheck Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val < Init.numStates + Check.numStates := by
    rw [hq]; omega
  rw [dite_eq_right h1, dite_eq_left h2]
  have hq_eq : (⟨swMapCheck Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val - Init.numStates, by omega⟩ :
      Fin Check.numStates) = q := Fin.ext (by dsimp only; rw [hq]; omega)
  refine tm_tr_eq (Fin.ext ?_) ?_ ?_
  · dsimp only; rw [hq_eq]
  · rw [hq_eq]
  · rw [hq_eq]

private theorem swEmbPeel_delta (Init : SubTM) (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM)
    (q : Fin Peel.numStates) (b : Bool) :
    (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).delta
      (swEmbPeel Init Check Peel RestoreAndNext NextOnly ⟨q.val, by omega⟩) b =
      (swEmbPeel Init Check Peel RestoreAndNext NextOnly (Peel.delta q b).1,
        (Peel.delta q b).2.1, (Peel.delta q b).2.2) := by
  dsimp only [buildSearchWalkDetTM, swEmbPeel]
  have hq : swMapPeel Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val =
      Init.numStates + Check.numStates + q.val := by
    dsimp only [swMapPeel]; rw [ite_eq_left q.isLt]
  have h1 : ¬ (swMapPeel Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val < Init.numStates) := by rw [hq]; omega
  have h2 : ¬ (swMapPeel Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val < Init.numStates + Check.numStates) := by
    rw [hq]; omega
  have h3 : swMapPeel Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val <
      Init.numStates + Check.numStates + Peel.numStates := by rw [hq]; omega
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
  have hq_eq : (⟨swMapPeel Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val - (Init.numStates + Check.numStates),
      by omega⟩ : Fin Peel.numStates) = q := Fin.ext (by dsimp only; rw [hq]; omega)
  refine tm_tr_eq (Fin.ext ?_) ?_ ?_
  · dsimp only; rw [hq_eq]
  · rw [hq_eq]
  · rw [hq_eq]

private theorem swEmbWalk_delta (Init : SubTM) (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM)
    (q : Fin walkAcceptSub.numStates) (b : Bool) :
    (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).delta
      (swEmbWalk Init Check Peel RestoreAndNext NextOnly ⟨q.val, by omega⟩) b =
      (swEmbWalk Init Check Peel RestoreAndNext NextOnly (walkAcceptSub.delta q b).1,
        (walkAcceptSub.delta q b).2.1, (walkAcceptSub.delta q b).2.2) := by
  dsimp only [buildSearchWalkDetTM, swEmbWalk]
  have hqlt5 : q.val < 5 := by dsimp only [walkAcceptSub] at q; exact q.isLt
  have hq : swMapWalk Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val =
      Init.numStates + Check.numStates + Peel.numStates + q.val := by
    dsimp only [swMapWalk]; rw [ite_eq_left hqlt5]
  have h1 : ¬ (swMapWalk Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val < Init.numStates) := by rw [hq]; omega
  have h2 : ¬ (swMapWalk Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val < Init.numStates + Check.numStates) := by
    rw [hq]; omega
  have h3 : ¬ (swMapWalk Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val <
      Init.numStates + Check.numStates + Peel.numStates) := by rw [hq]; omega
  have h4 : swMapWalk Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val <
      Init.numStates + Check.numStates + Peel.numStates + 5 := by rw [hq]; omega
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
  have hq_eq : (⟨swMapWalk Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val -
      (Init.numStates + Check.numStates + Peel.numStates),
      by dsimp only [walkAcceptSub]; omega⟩ : Fin walkAcceptSub.numStates) = q :=
    Fin.ext (by dsimp only; rw [hq]; omega)
  refine tm_tr_eq (Fin.ext ?_) ?_ ?_
  · dsimp only; rw [hq_eq]
  · rw [hq_eq]
  · rw [hq_eq]

private theorem swEmbRestore_delta (Init : SubTM) (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM)
    (q : Fin RestoreAndNext.numStates) (b : Bool) :
    (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).delta
      (swEmbRestore Init Check Peel RestoreAndNext NextOnly ⟨q.val, by omega⟩) b =
      (swEmbRestore Init Check Peel RestoreAndNext NextOnly (RestoreAndNext.delta q b).1,
        (RestoreAndNext.delta q b).2.1, (RestoreAndNext.delta q b).2.2) := by
  dsimp only [buildSearchWalkDetTM, swEmbRestore]
  have hq : swMapRestore Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val =
      Init.numStates + Check.numStates + Peel.numStates + 5 + q.val := by
    dsimp only [swMapRestore]; rw [ite_eq_left q.isLt]
  have h1 : ¬ (swMapRestore Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val < Init.numStates) := by rw [hq]; omega
  have h2 : ¬ (swMapRestore Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val < Init.numStates + Check.numStates) := by
    rw [hq]; omega
  have h3 : ¬ (swMapRestore Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val <
      Init.numStates + Check.numStates + Peel.numStates) := by rw [hq]; omega
  have h4 : ¬ (swMapRestore Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val <
      Init.numStates + Check.numStates + Peel.numStates + 5) := by rw [hq]; omega
  have h5 : swMapRestore Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val <
      Init.numStates + Check.numStates + Peel.numStates + 5 + RestoreAndNext.numStates := by
    rw [hq]; omega
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_left h5]
  have hq_eq : (⟨swMapRestore Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val -
      (Init.numStates + Check.numStates + Peel.numStates + 5),
      by omega⟩ : Fin RestoreAndNext.numStates) = q :=
    Fin.ext (by dsimp only; rw [hq]; omega)
  refine tm_tr_eq (Fin.ext ?_) ?_ ?_
  · dsimp only; rw [hq_eq]
  · rw [hq_eq]
  · rw [hq_eq]

private theorem swEmbNext_delta (Init : SubTM) (Check : TestTM) (Peel RestoreAndNext NextOnly : SubTM)
    (q : Fin NextOnly.numStates) (b : Bool) :
    (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).delta
      (swEmbNext Init Check Peel RestoreAndNext NextOnly ⟨q.val, by omega⟩) b =
      (swEmbNext Init Check Peel RestoreAndNext NextOnly (NextOnly.delta q b).1,
        (NextOnly.delta q b).2.1, (NextOnly.delta q b).2.2) := by
  dsimp only [buildSearchWalkDetTM, swEmbNext]
  have hq : swMapNext Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val =
      Init.numStates + Check.numStates + Peel.numStates + 5 + RestoreAndNext.numStates + q.val := by
    dsimp only [swMapNext]; rw [ite_eq_left q.isLt]
  have h1 : ¬ (swMapNext Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val < Init.numStates) := by rw [hq]; omega
  have h2 : ¬ (swMapNext Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val < Init.numStates + Check.numStates) := by
    rw [hq]; omega
  have h3 : ¬ (swMapNext Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val <
      Init.numStates + Check.numStates + Peel.numStates) := by rw [hq]; omega
  have h4 : ¬ (swMapNext Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val <
      Init.numStates + Check.numStates + Peel.numStates + 5) := by rw [hq]; omega
  have h5 : ¬ (swMapNext Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val <
      Init.numStates + Check.numStates + Peel.numStates + 5 + RestoreAndNext.numStates) := by
    rw [hq]; omega
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_right h5]
  have hq_eq : (⟨swMapNext Init.numStates Check.numStates Peel.numStates
      RestoreAndNext.numStates NextOnly.numStates q.val -
      (Init.numStates + Check.numStates + Peel.numStates + 5 + RestoreAndNext.numStates),
      by omega⟩ : Fin NextOnly.numStates) = q :=
    Fin.ext (by dsimp only; rw [hq]; omega)
  refine tm_tr_eq (Fin.ext ?_) ?_ ?_
  · dsimp only; rw [hq_eq]
  · rw [hq_eq]
  · rw [hq_eq]

private theorem swIter_step (Init : SubTM) (Check : TestTM)
    (Peel RestoreAndNext NextOnly : SubTM) {B : ℕ} {tp_in tp_out : ℤ → Bool}
    (hIter : SearchWalkIter Check Peel RestoreAndNext NextOnly B tp_in tp_out) :
    ∃ t ≤ B,
      (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).run t
        { state := swQLoop Init Check Peel RestoreAndNext NextOnly, head := -1, tape := tp_in } =
        { state := swQLoop Init Check Peel RestoreAndNext NextOnly, head := -1, tape := tp_out } := by
  have hCheck0 : swQLoop Init Check Peel RestoreAndNext NextOnly =
      swEmbCheck Init Check Peel RestoreAndNext NextOnly ⟨0, by omega⟩ :=
    Fin.ext (by dsimp only [swQLoop, swEmbCheck, swMapCheck]; rw [ite_eq_left Check.hStates]; omega)
  rcases hIter with ⟨B₁, B₂, tp_mid, hB_le, hChk, hNxt⟩ |
    ⟨B₁, B₂, B₃, B₄, tp₁, tp₂, tp₃, hB_le, hChk, hPl, hWk, hRst⟩
  · obtain ⟨t₁, ht₁, r₁⟩ := hChk; obtain ⟨t₂, ht₂, r₂⟩ := hNxt
    refine ⟨t₁ + t₂, by omega, ?_⟩
    have hs1 := r₁ _ (swEmbCheck Init Check Peel RestoreAndNext NextOnly)
      (swEmbCheck_delta Init Check Peel RestoreAndNext NextOnly)
    rw [← hCheck0] at hs1
    have hmid : swEmbCheck Init Check Peel RestoreAndNext NextOnly (Check.exitFin false) =
        swEmbNext Init Check Peel RestoreAndNext NextOnly ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (by dsimp only [swEmbCheck, swMapCheck, TestTM.exitFin, swEmbNext, swMapNext]; simp)
    have hend : swEmbNext Init Check Peel RestoreAndNext NextOnly (Fin.last NextOnly.numStates) =
        swQLoop Init Check Peel RestoreAndNext NextOnly :=
      Fin.ext (by dsimp only [swEmbNext, swMapNext, Fin.last, swQLoop]; simp)
    rw [detTM_run_add', hs1, hmid,
        r₂ _ (swEmbNext Init Check Peel RestoreAndNext NextOnly)
          (swEmbNext_delta Init Check Peel RestoreAndNext NextOnly), hend]
  · obtain ⟨t₁, ht₁, r₁⟩ := hChk; obtain ⟨t₂, ht₂, r₂⟩ := hPl
    obtain ⟨t₃, ht₃, r₃⟩ := hWk; obtain ⟨t₄, ht₄, r₄⟩ := hRst
    refine ⟨t₁ + t₂ + t₃ + t₄, by omega, ?_⟩
    have hs1 := r₁ _ (swEmbCheck Init Check Peel RestoreAndNext NextOnly)
      (swEmbCheck_delta Init Check Peel RestoreAndNext NextOnly)
    rw [← hCheck0] at hs1
    have hm1 : swEmbCheck Init Check Peel RestoreAndNext NextOnly (Check.exitFin true) =
        swEmbPeel Init Check Peel RestoreAndNext NextOnly ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (by dsimp only [swEmbCheck, swMapCheck, TestTM.exitFin, swEmbPeel, swMapPeel]; simp)
    have hm2 : swEmbPeel Init Check Peel RestoreAndNext NextOnly (Fin.last Peel.numStates) =
        swEmbWalk Init Check Peel RestoreAndNext NextOnly ⟨0, by decide⟩ :=
      Fin.ext (by dsimp only [swEmbPeel, swMapPeel, Fin.last, swEmbWalk, swMapWalk]; simp)
    have hm3 : swEmbWalk Init Check Peel RestoreAndNext NextOnly (Fin.last walkAcceptSub.numStates) =
        swEmbRestore Init Check Peel RestoreAndNext NextOnly ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (by dsimp only [swEmbWalk, swMapWalk, Fin.last, walkAcceptSub, swEmbRestore, swMapRestore]; simp)
    have hm4 : swEmbRestore Init Check Peel RestoreAndNext NextOnly (Fin.last RestoreAndNext.numStates) =
        swQLoop Init Check Peel RestoreAndNext NextOnly :=
      Fin.ext (by dsimp only [swEmbRestore, swMapRestore, Fin.last, swQLoop]; simp)
    rw [detTM_run_add', detTM_run_add', detTM_run_add', hs1, hm1,
        r₂ _ (swEmbPeel Init Check Peel RestoreAndNext NextOnly)
          (swEmbPeel_delta Init Check Peel RestoreAndNext NextOnly), hm2,
        r₃ _ (swEmbWalk Init Check Peel RestoreAndNext NextOnly)
          (swEmbWalk_delta Init Check Peel RestoreAndNext NextOnly), hm3,
        r₄ _ (swEmbRestore Init Check Peel RestoreAndNext NextOnly)
          (swEmbRestore_delta Init Check Peel RestoreAndNext NextOnly), hm4]

theorem buildSearchWalkDetTM_accepts (Init : SubTM) (Check : TestTM)
    (Peel RestoreAndNext NextOnly : SubTM)
    {n : ℕ} (z : Bits n)
    (tp_iter : ℕ → ℤ → Bool) (B_init : ℕ) (B_iter : ℕ → ℕ)
    (m_star : ℕ) (B_chk B_peel : ℕ) (tp_chk : ℤ → Bool)
    {K : ℕ} (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) (N : ℕ)
    (hInit : Init.RunsWithin B_init 0 (((buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).initConfig z).tape) (-1) (tp_iter 0))
    (hIters : ∀ m < m_star, SearchWalkIter Check Peel RestoreAndNext NextOnly (B_iter m) (tp_iter m) (tp_iter (m + 1)))
    (hStarChk : Check.RunsWithin B_chk (-1) (tp_iter m_star) true (-1) tp_chk)
    (hStarPeel : Peel.RunsWithin B_peel (-1) tp_chk (-1) (peelTape regs mem pos N))
    (hTail : ∀ j > N, pos j = false) :
    ∀ T ≥ B_init + (∑ m ∈ Finset.range m_star, B_iter m) + B_chk + B_peel + (N + 2),
      (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).decides T z = true := by
  obtain ⟨t_init, ht_init_le, hr_init⟩ := hInit
  have hrun_init : (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).run t_init
      ((buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).initConfig z) =
      { state := swQLoop Init Check Peel RestoreAndNext NextOnly, head := -1, tape := tp_iter 0 } := by
    have h0 : (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).startState =
        swEmbInit Init Check Peel RestoreAndNext NextOnly ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (by dsimp only [buildSearchWalkDetTM, swEmbInit, swMapInit]; split_ifs <;> omega)
    have hlast : swEmbInit Init Check Peel RestoreAndNext NextOnly (Fin.last Init.numStates) =
        swQLoop Init Check Peel RestoreAndNext NextOnly :=
      Fin.ext (by dsimp only [swEmbInit, swMapInit, Fin.last, swQLoop]; simp)
    have hcfg : (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).initConfig z =
        { state := swEmbInit Init Check Peel RestoreAndNext NextOnly ⟨0, Nat.zero_lt_succ _⟩,
          head := 0,
          tape := ((buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).initConfig z).tape } := by
      unfold DetTM.initConfig; rw [h0]
    rw [hcfg, hr_init _ (swEmbInit Init Check Peel RestoreAndNext NextOnly)
      (swEmbInit_delta Init Check Peel RestoreAndNext NextOnly), hlast]
  have hrun_prefix : ∀ k ≤ m_star, ∃ t_pre ≤ ∑ m ∈ Finset.range k, B_iter m,
      (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).run t_pre
        { state := swQLoop Init Check Peel RestoreAndNext NextOnly, head := -1, tape := tp_iter 0 } =
        { state := swQLoop Init Check Peel RestoreAndNext NextOnly, head := -1, tape := tp_iter k } := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, by simp, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨t_pre, ht_pre, hr_pre⟩ := ih (by omega)
      obtain ⟨t_k, ht_k, hr_k⟩ := swIter_step Init Check Peel RestoreAndNext NextOnly (hIters k (by omega))
      refine ⟨t_pre + t_k, ?_, ?_⟩
      · rw [Finset.sum_range_succ]; exact Nat.add_le_add ht_pre ht_k
      · rw [detTM_run_add', hr_pre, hr_k]
  obtain ⟨t_pre, ht_pre_le, hr_pre⟩ := hrun_prefix m_star le_rfl
  obtain ⟨t_chk, ht_chk_le, hr_chk⟩ := hStarChk
  obtain ⟨t_pl, ht_pl_le, hr_pl⟩ := hStarPeel
  have hforever := walkAcceptSub_forever regs mem pos N hTail
    (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly)
    (swEmbWalk Init Check Peel RestoreAndNext NextOnly)
    (swEmbWalk_delta Init Check Peel RestoreAndNext NextOnly)
  have hCheck0 : swQLoop Init Check Peel RestoreAndNext NextOnly =
      swEmbCheck Init Check Peel RestoreAndNext NextOnly ⟨0, by omega⟩ :=
    Fin.ext (by dsimp only [swQLoop, swEmbCheck, swMapCheck]; rw [ite_eq_left Check.hStates]; omega)
  have hm1 : swEmbCheck Init Check Peel RestoreAndNext NextOnly (Check.exitFin true) =
      swEmbPeel Init Check Peel RestoreAndNext NextOnly ⟨0, Nat.zero_lt_succ _⟩ :=
    Fin.ext (by dsimp only [swEmbCheck, swMapCheck, TestTM.exitFin, swEmbPeel, swMapPeel]; simp)
  have hm2 : swEmbPeel Init Check Peel RestoreAndNext NextOnly (Fin.last Peel.numStates) =
      swEmbWalk Init Check Peel RestoreAndNext NextOnly ⟨0, by decide⟩ :=
    Fin.ext (by dsimp only [swEmbPeel, swMapPeel, Fin.last, swEmbWalk, swMapWalk]; simp)
  intro T hT
  let t_before := t_init + t_pre + t_chk + t_pl
  have hsplit : T = t_before + (T - t_before) := by dsimp only [t_before]; omega
  have hrem_ge : T - t_before ≥ N + 2 := by dsimp only [t_before]; omega
  unfold DetTM.decides
  rw [decide_eq_true_eq, hsplit, detTM_run_add']
  dsimp only [t_before]
  rw [detTM_run_add', detTM_run_add', detTM_run_add', hrun_init, hr_pre, hCheck0,
      hr_chk _ (swEmbCheck Init Check Peel RestoreAndNext NextOnly)
        (swEmbCheck_delta Init Check Peel RestoreAndNext NextOnly),
      hm1,
      hr_pl _ (swEmbPeel Init Check Peel RestoreAndNext NextOnly)
        (swEmbPeel_delta Init Check Peel RestoreAndNext NextOnly),
      hm2, hforever (T - (t_init + t_pre + t_chk + t_pl)) hrem_ge]
  rfl

theorem buildSearchWalkDetTM_rejects (Init : SubTM) (Check : TestTM)
    (Peel RestoreAndNext NextOnly : SubTM)
    (hNextPos : 0 < NextOnly.numStates)
    {n : ℕ} (z : Bits n)
    (tp_iter : ℕ → ℤ → Bool) (B_init : ℕ) (B_iter : ℕ → ℕ)
    (m_max : ℕ)
    (hInit : Init.RunsWithin B_init 0 (((buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).initConfig z).tape) (-1) (tp_iter 0))
    (hIters : ∀ m ≤ m_max, SearchWalkIter Check Peel RestoreAndNext NextOnly (B_iter m) (tp_iter m) (tp_iter (m + 1)))
    (hAfter : ∀ m > m_max, ∃ (B₁ B₂ : ℕ) (tp_mid : ℤ → Bool),
      Check.RunsWithin B₁ (-1) (tp_iter m) false (-1) tp_mid ∧
      NextOnly.RunsWithin B₂ (-1) tp_mid (-1) (tp_iter (m + 1))) :
    ∀ T ≥ B_init + ∑ m ∈ Finset.range (m_max + 1), B_iter m,
      (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).decides T z = false := by
  obtain ⟨t_init, ht_init_le, hr_init⟩ := hInit
  have hrun_init : (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).run t_init
      ((buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).initConfig z) =
      { state := swQLoop Init Check Peel RestoreAndNext NextOnly, head := -1, tape := tp_iter 0 } := by
    have h0 : (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).startState =
        swEmbInit Init Check Peel RestoreAndNext NextOnly ⟨0, Nat.zero_lt_succ _⟩ :=
      Fin.ext (by dsimp only [buildSearchWalkDetTM, swEmbInit, swMapInit]; split_ifs <;> omega)
    have hlast : swEmbInit Init Check Peel RestoreAndNext NextOnly (Fin.last Init.numStates) =
        swQLoop Init Check Peel RestoreAndNext NextOnly :=
      Fin.ext (by dsimp only [swEmbInit, swMapInit, Fin.last, swQLoop]; simp)
    have hcfg : (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).initConfig z =
        { state := swEmbInit Init Check Peel RestoreAndNext NextOnly ⟨0, Nat.zero_lt_succ _⟩,
          head := 0,
          tape := ((buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).initConfig z).tape } := by
      unfold DetTM.initConfig; rw [h0]
    rw [hcfg, hr_init _ (swEmbInit Init Check Peel RestoreAndNext NextOnly)
      (swEmbInit_delta Init Check Peel RestoreAndNext NextOnly), hlast]
  have hrun_prefix : ∀ k ≤ m_max + 1, ∃ t_pre ≤ ∑ m ∈ Finset.range k, B_iter m,
      (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).run t_pre
        { state := swQLoop Init Check Peel RestoreAndNext NextOnly, head := -1, tape := tp_iter 0 } =
        { state := swQLoop Init Check Peel RestoreAndNext NextOnly, head := -1, tape := tp_iter k } := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, by simp, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨t_pre, ht_pre, hr_pre⟩ := ih (by omega)
      obtain ⟨t_k, ht_k, hr_k⟩ := swIter_step Init Check Peel RestoreAndNext NextOnly (hIters k (by omega))
      refine ⟨t_pre + t_k, ?_, ?_⟩
      · rw [Finset.sum_range_succ]; exact Nat.add_le_add ht_pre ht_k
      · rw [detTM_run_add', hr_pre, hr_k]
  obtain ⟨t_pre, ht_pre_le, hr_pre⟩ := hrun_prefix (m_max + 1) le_rfl
  have hCheck0 : swQLoop Init Check Peel RestoreAndNext NextOnly =
      swEmbCheck Init Check Peel RestoreAndNext NextOnly ⟨0, by omega⟩ :=
    Fin.ext (by dsimp only [swQLoop, swEmbCheck, swMapCheck]; rw [ite_eq_left Check.hStates]; omega)
  have hmid : swEmbCheck Init Check Peel RestoreAndNext NextOnly (Check.exitFin false) =
      swEmbNext Init Check Peel RestoreAndNext NextOnly ⟨0, Nat.zero_lt_succ _⟩ :=
    Fin.ext (by dsimp only [swEmbCheck, swMapCheck, TestTM.exitFin, swEmbNext, swMapNext]; simp)
  have hend : swEmbNext Init Check Peel RestoreAndNext NextOnly (Fin.last NextOnly.numStates) =
      swQLoop Init Check Peel RestoreAndNext NextOnly :=
    Fin.ext (by dsimp only [swEmbNext, swMapNext, Fin.last, swQLoop]; simp)
  have htail_avoid : ∀ (rem : ℕ) (m : ℕ), m > m_max →
      ((buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).run rem
        { state := swQLoop Init Check Peel RestoreAndNext NextOnly, head := -1, tape := tp_iter m }).state ≠
        (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).acceptState := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro m hm
      obtain ⟨B₁, B₂, tp_mid, hChk, hNxt⟩ := hAfter m hm
      obtain ⟨t₁, _, ht₁_pos, hr₁, htr₁⟩ := TestTM.runsWithin_trace hChk
        (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly)
        (swEmbCheck Init Check Peel RestoreAndNext NextOnly)
        (swEmbCheck_delta Init Check Peel RestoreAndNext NextOnly)
      obtain ⟨t₂, _, ht₂_pos_fn, hr₂, htr₂⟩ := SubTM.runsWithin_trace hNxt
        (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly)
        (swEmbNext Init Check Peel RestoreAndNext NextOnly)
        (swEmbNext_delta Init Check Peel RestoreAndNext NextOnly)
      have ht₂_pos : 0 < t₂ := ht₂_pos_fn hNextPos
      by_cases hlt1 : rem < t₁
      · rw [hCheck0]
        obtain ⟨q, hq_st⟩ := htr₁ rem hlt1
        rw [hq_st]
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [swEmbCheck, swMapCheck, buildSearchWalkDetTM] at hval
        rw [ite_eq_left q.isLt] at hval
        have := q.isLt; omega
      · by_cases hlt2 : rem < t₁ + t₂
        · have hsplit1 : rem = t₁ + (rem - t₁) := by omega
          rw [hsplit1, detTM_run_add', hCheck0, hr₁, hmid]
          obtain ⟨q, hq_st⟩ := htr₂ (rem - t₁) (by omega)
          rw [hq_st]
          intro heq
          have hval := congrArg Fin.val heq
          dsimp only [swEmbNext, swMapNext, buildSearchWalkDetTM] at hval
          rw [ite_eq_left q.isLt] at hval
          omega
        · have hsplit2 : rem = t₁ + t₂ + (rem - (t₁ + t₂)) := by omega
          have hstep12 :
              (buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).run (t₁ + t₂)
                { state := swQLoop Init Check Peel RestoreAndNext NextOnly, head := -1, tape := tp_iter m } =
                { state := swQLoop Init Check Peel RestoreAndNext NextOnly, head := -1, tape := tp_iter (m + 1) } := by
            rw [detTM_run_add']
            rw [← hCheck0] at hr₁
            rw [hr₁, hmid, hr₂, hend]
          rw [hsplit2, detTM_run_add', hstep12]
          exact ih (rem - (t₁ + t₂)) (by omega) (m + 1) (by omega)
  intro T hT
  have hsplit : T = t_init + t_pre + (T - (t_init + t_pre)) := by omega
  unfold DetTM.decides
  rw [decide_eq_false_iff_not]
  change ((buildSearchWalkDetTM Init Check Peel RestoreAndNext NextOnly).run T _).state ≠ _
  rw [hsplit, detTM_run_add', detTM_run_add', hrun_init, hr_pre]
  exact htail_avoid (T - (t_init + t_pre)) (m_max + 1) (Nat.lt_succ_self m_max)

/-! ### Compositional Register Arithmetic, Comparisons, & Slice-Copy Macros (Section 1D Part 2) -/

def andMap1 (n₁ n₂ u : ℕ) : ℕ :=
  if u ≤ n₁ then u else n₁ + n₂ + 1

theorem andMap1_lt (n₁ n₂ u : ℕ) (h₂ : 0 < n₂) (_ : u < n₁ + 2) :
    andMap1 n₁ n₂ u < n₁ + n₂ + 2 := by
  unfold andMap1; split_ifs <;> omega

/-- Short-circuit logical conjunction `T₁.and T₂ : TestTM` (`if T₁ then T₂ else false`). -/
def TestTM.and (T₁ T₂ : TestTM) : TestTM where
  numStates := T₁.numStates + T₂.numStates
  hStates := by have := T₁.hStates; omega
  delta := fun q b =>
    if h : q.val < T₁.numStates then
      let tr := T₁.delta ⟨q.val, h⟩ b
      (⟨andMap1 T₁.numStates T₂.numStates tr.1.val,
          andMap1_lt T₁.numStates T₂.numStates tr.1.val T₂.hStates tr.1.isLt⟩,
        tr.2.1, tr.2.2)
    else
      let tr := T₂.delta ⟨q.val - T₁.numStates, by omega⟩ b
      (⟨T₁.numStates + tr.1.val, by have := tr.1.isLt; omega⟩, tr.2.1, tr.2.2)
  move_bound := fun q b => by
    dsimp only
    by_cases h : q.val < T₁.numStates
    · simp only [h, ↓reduceDIte]; exact T₁.move_bound _ b
    · simp only [h, ↓reduceDIte]; exact T₂.move_bound _ b

/-- Short-circuit logical disjunction `T₁.or T₂ : TestTM` (`if T₁ then true else T₂`). -/
def TestTM.or (T₁ T₂ : TestTM) : TestTM :=
  (T₁.not.and T₂.not).not

theorem TestTM.and_runsIn_false {T₁ T₂ : TestTM} {t₁ : ℕ} {h₀ h₁ : ℤ} {tp₀ tp₁ : ℤ → Bool}
    (h1 : T₁.RunsIn t₁ h₀ tp₀ false h₁ tp₁) :
    (T₁.and T₂).RunsIn t₁ h₀ tp₀ false h₁ tp₁ := by
  intro M emb hemb
  let emb1 : Fin (T₁.numStates + 2) → Fin M.numStates :=
    fun i => emb ⟨andMap1 T₁.numStates T₂.numStates i.val,
      by dsimp only [TestTM.and]; exact andMap1_lt _ _ _ T₂.hStates i.isLt⟩
  have hr1 := h1 M emb1 fun q b => by
    have hle : q.val ≤ T₁.numStates := Nat.le_of_lt q.isLt
    have hq_emb : emb1 ⟨q.val, by omega⟩ =
        emb ⟨q.val, by dsimp only [TestTM.and]; have := q.isLt; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [andMap1]; rw [ite_eq_left hle]))
    have he := hemb ⟨q.val, by dsimp only [TestTM.and]; have := q.isLt; omega⟩ b
    rw [hq_emb, he]
    dsimp only [TestTM.and]
    rw [dite_eq_left q.isLt]
    exact tm_tr_eq rfl rfl rfl
  have hstart : emb ⟨0, by omega⟩ = emb1 ⟨0, by omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only [andMap1]; simp))
  have hend : emb1 (T₁.exitFin false) = emb ((T₁.and T₂).exitFin false) :=
    congrArg emb (Fin.ext (by dsimp only [TestTM.exitFin, andMap1, TestTM.and]; simp))
  rw [hstart, hr1, hend]

theorem TestTM.and_runsIn_true {T₁ T₂ : TestTM} {t₁ t₂ : ℕ} {res : Bool}
    {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (h1 : T₁.RunsIn t₁ h₀ tp₀ true h₁ tp₁) (h2 : T₂.RunsIn t₂ h₁ tp₁ res h₂ tp₂) :
    (T₁.and T₂).RunsIn (t₁ + t₂) h₀ tp₀ res h₂ tp₂ := by
  intro M emb hemb
  let emb1 : Fin (T₁.numStates + 2) → Fin M.numStates :=
    fun i => emb ⟨andMap1 T₁.numStates T₂.numStates i.val,
      by dsimp only [TestTM.and]; exact andMap1_lt _ _ _ T₂.hStates i.isLt⟩
  let emb2 : Fin (T₂.numStates + 2) → Fin M.numStates :=
    fun i => emb ⟨T₁.numStates + i.val, by dsimp only [TestTM.and]; have := i.isLt; omega⟩
  have hr1 := h1 M emb1 fun q b => by
    have hle : q.val ≤ T₁.numStates := Nat.le_of_lt q.isLt
    have hq_emb : emb1 ⟨q.val, by omega⟩ =
        emb ⟨q.val, by dsimp only [TestTM.and]; have := q.isLt; omega⟩ :=
      congrArg emb (Fin.ext (by dsimp only [andMap1]; rw [ite_eq_left hle]))
    have he := hemb ⟨q.val, by dsimp only [TestTM.and]; have := q.isLt; omega⟩ b
    rw [hq_emb, he]
    dsimp only [TestTM.and]
    rw [dite_eq_left q.isLt]
    exact tm_tr_eq rfl rfl rfl
  have hr2 := h2 M emb2 fun q b => by
    have hnot : ¬ (T₁.numStates + q.val < T₁.numStates) := by omega
    have he := hemb ⟨T₁.numStates + q.val, by dsimp only [TestTM.and]; have := q.isLt; omega⟩ b
    have hq_emb : emb2 ⟨q.val, by omega⟩ =
        emb ⟨T₁.numStates + q.val, by dsimp only [TestTM.and]; have := q.isLt; omega⟩ := rfl
    rw [hq_emb, he]
    dsimp only [TestTM.and]
    rw [dite_eq_right hnot]
    have hq_eq : (⟨T₁.numStates + q.val - T₁.numStates, by omega⟩ : Fin T₂.numStates) = q :=
      Fin.ext (by dsimp only; omega)
    refine tm_tr_eq (congrArg emb (Fin.ext ?_)) ?_ ?_
    · dsimp only; rw [hq_eq]
    · change (T₂.delta ⟨T₁.numStates + q.val - T₁.numStates, _⟩ b).2.1 = _; rw [hq_eq]
    · change (T₂.delta ⟨T₁.numStates + q.val - T₁.numStates, _⟩ b).2.2 = _; rw [hq_eq]
  have hstart : emb ⟨0, by omega⟩ = emb1 ⟨0, by omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only [andMap1]; simp))
  have hmid : emb1 (T₁.exitFin true) = emb2 ⟨0, by omega⟩ :=
    congrArg emb (Fin.ext (by dsimp only [TestTM.exitFin, andMap1]; simp))
  have hend : emb2 (T₂.exitFin res) = emb ((T₁.and T₂).exitFin res) := by
    apply congrArg emb; apply Fin.ext
    dsimp only [TestTM.exitFin, TestTM.and]
    cases res
    · simp; omega
    · simp
  rw [detTM_run_add', hstart, hr1, hmid, hr2, hend]

theorem TestTM.and_runsWithin_false {T₁ T₂ : TestTM} {B₁ : ℕ} {h₀ h₁ : ℤ} {tp₀ tp₁ : ℤ → Bool}
    (h1 : T₁.RunsWithin B₁ h₀ tp₀ false h₁ tp₁) :
    (T₁.and T₂).RunsWithin B₁ h₀ tp₀ false h₁ tp₁ := by
  obtain ⟨t₁, ht₁, r₁⟩ := h1
  exact ⟨t₁, ht₁, TestTM.and_runsIn_false r₁⟩

theorem TestTM.and_runsWithin_true {T₁ T₂ : TestTM} {B₁ B₂ : ℕ} {res : Bool}
    {h₀ h₁ h₂ : ℤ} {tp₀ tp₁ tp₂ : ℤ → Bool}
    (h1 : T₁.RunsWithin B₁ h₀ tp₀ true h₁ tp₁) (h2 : T₂.RunsWithin B₂ h₁ tp₁ res h₂ tp₂) :
    (T₁.and T₂).RunsWithin (B₁ + B₂) h₀ tp₀ res h₂ tp₂ := by
  obtain ⟨t₁, ht₁, r₁⟩ := h1; obtain ⟨t₂, ht₂, r₂⟩ := h2
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, TestTM.and_runsIn_true r₁ r₂⟩

theorem TestTM.and_runsWithin_pure {T₁ T₂ : TestTM} {B₁ B₂ : ℕ} {b₁ b₂ : Bool}
    {h : ℤ} {tp : ℤ → Bool}
    (h1 : T₁.RunsWithin B₁ h tp b₁ h tp) (h2 : T₂.RunsWithin B₂ h tp b₂ h tp) :
    (T₁.and T₂).RunsWithin (B₁ + B₂) h tp (b₁ && b₂) h tp := by
  cases b₁
  · exact (TestTM.and_runsWithin_false h1).mono (by omega)
  · exact TestTM.and_runsWithin_true h1 h2

theorem TestTM.or_runsWithin_pure {T₁ T₂ : TestTM} {B₁ B₂ : ℕ} {b₁ b₂ : Bool}
    {h : ℤ} {tp : ℤ → Bool}
    (h1 : T₁.RunsWithin B₁ h tp b₁ h tp) (h2 : T₂.RunsWithin B₂ h tp b₂ h tp) :
    (T₁.or T₂).RunsWithin (B₁ + B₂) h tp (b₁ || b₂) h tp := by
  have hn := TestTM.not_runsWithin (TestTM.and_runsWithin_pure (TestTM.not_runsWithin h1)
    (TestTM.not_runsWithin h2))
  have hb : (!((!b₁) && (!b₂))) = (b₁ || b₂) := by cases b₁ <;> cases b₂ <;> rfl
  rwa [hb] at hn

@[simp] theorem updateReg_overwrite {K : ℕ} (regs : Fin K → ℕ) (r : Fin K) (v₁ v₂ : ℕ) :
    updateReg (updateReg regs r v₁) r v₂ = updateReg regs r v₂ := by
  funext i; by_cases h : i = r <;> simp [updateReg, h]

@[simp] theorem updateReg_noop {K : ℕ} (regs : Fin K → ℕ) (r : Fin K) :
    updateReg regs r (regs r) = regs := by
  funext i; by_cases h : i = r
  · subst h; simp [updateReg]
  · simp [updateReg, h]

theorem updateReg_comm {K : ℕ} (regs : Fin K → ℕ) {r₁ r₂ : Fin K} (hne : r₁ ≠ r₂) (v₁ v₂ : ℕ) :
    updateReg (updateReg regs r₁ v₁) r₂ v₂ = updateReg (updateReg regs r₂ v₂) r₁ v₁ := by
  funext i
  by_cases h2 : i = r₂
  · subst h2; simp [updateReg, Ne.symm hne]
  · by_cases h1 : i = r₁
    · subst h1; simp [updateReg, h2]
    · simp [updateReg, h1, h2]

@[simp] theorem updateMem_overwrite (mem : ℕ → Bool) (a : ℕ) (b₁ b₂ : Bool) :
    updateMem (updateMem mem a b₁) a b₂ = updateMem mem a b₂ := by
  funext i; by_cases h : i = a <;> simp [updateMem, h]

@[simp] theorem updateMem_noop (mem : ℕ → Bool) (a : ℕ) :
    updateMem mem a (mem a) = mem := by
  funext i; by_cases h : i = a
  · subst h; simp [updateMem]
  · simp [updateMem, h]

/-- Clear register `r` to `0`, preserving all other registers, `mem`, and `pos`. -/
def clearReg {K : ℕ} (r : Fin K) : SubTM :=
  SubTM.whileLoop (primDecTest r) SubTM.skip

theorem clearReg_runsWithin {K : ℕ} (r : Fin K) (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (clearReg r).RunsWithin (6 * (K + 4) * (regs r + 1) ^ 2)
      (-1) (rmTape regs mem pos) (-1) (rmTape (updateReg regs r 0) mem pos) := by
  suffices h : ∀ (n : ℕ) (regs : Fin K → ℕ), regs r = n →
      (clearReg r).RunsWithin (6 * (K + 4) * (n + 1) ^ 2)
        (-1) (rmTape regs mem pos) (-1) (rmTape (updateReg regs r 0) mem pos) from
    h (regs r) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs hr0
    have hd := primDecTest_runsWithin_zero r regs mem pos hr0
    have hw := SubTM.whileLoop_runsWithin_false (Body := SubTM.skip) hd
    have hreg : updateReg regs r 0 = regs := by rw [← hr0, updateReg_noop]
    rw [hreg]
    exact hw.mono (by simp)
  | succ n ih =>
    intro regs hrn
    have hd := primDecTest_runsWithin_pos r regs mem pos (by omega)
    rw [hrn, Nat.add_sub_cancel] at hd
    have hs := SubTM.skip_runsWithin (-1) (rmTape (updateReg regs r n) mem pos)
    have hrec := ih (updateReg regs r n) (by simp)
    rw [updateReg_overwrite] at hrec
    have hcomb := SubTM.whileLoop_runsWithin_step hd hs hrec
    refine hcomb.mono ?_
    have hq : 6 * (n + 2) + 0 + 6 * (n + 1) ^ 2 ≤ 6 * (n + 2) ^ 2 := by
      have : 6 * (n + 2) ^ 2 = 6 * (n + 1) ^ 2 + 12 * n + 18 := by ring
      omega
    calc 6 * (K + 4) * (n + 1 + 1) + 0 + 6 * (K + 4) * (n + 1) ^ 2
        = (K + 4) * (6 * (n + 2) + 0 + 6 * (n + 1) ^ 2) := by ring
      _ ≤ (K + 4) * (6 * (n + 2) ^ 2) := Nat.mul_le_mul_left _ hq
      _ = 6 * (K + 4) * (n + 1 + 1) ^ 2 := by ring

/-- Increment register `r` by compile-time constant `c : ℕ`. -/
def incConst {K : ℕ} (r : Fin K) : ℕ → SubTM
  | 0 => SubTM.skip
  | c + 1 => (incConst r c).seq (primInc r)

theorem incConst_runsWithin {K : ℕ} (r : Fin K) (c : ℕ) (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (incConst r c).RunsWithin (6 * (K + 4) * (c + 1) * (regs r + c + 1))
      (-1) (rmTape regs mem pos) (-1) (rmTape (updateReg regs r (regs r + c)) mem pos) := by
  induction c with
  | zero =>
    simp only [incConst, Nat.add_zero]
    rw [updateReg_noop]
    exact (SubTM.skip_runsWithin (-1) _).mono (by positivity)
  | succ c ih =>
    have hinc := primInc_runsWithin r (updateReg regs r (regs r + c)) mem pos
    simp only [updateReg_self, updateReg_overwrite] at hinc
    have hseq := SubTM.seq_runsWithin ih hinc
    have hadd : regs r + c + 1 = regs r + (c + 1) := by omega
    rw [← hadd]
    refine hseq.mono ?_
    have hle : (c + 1) * (regs r + c + 1) + (regs r + c + 1) ≤
        (c + 2) * (regs r + c + 2) := by
      calc (c + 1) * (regs r + c + 1) + (regs r + c + 1)
          = (c + 2) * (regs r + c + 1) := by ring
        _ ≤ (c + 2) * (regs r + c + 2) := Nat.mul_le_mul_left _ (by omega)
    calc 6 * (K + 4) * (c + 1) * (regs r + c + 1) + 6 * (K + 4) * (regs r + c + 1)
        = 6 * (K + 4) * ((c + 1) * (regs r + c + 1) + (regs r + c + 1)) := by ring
      _ ≤ 6 * (K + 4) * ((c + 2) * (regs r + c + 2)) := Nat.mul_le_mul_left _ hle
      _ = 6 * (K + 4) * (c + 1 + 1) * (regs r + (c + 1) + 1) := by ring

/-- Set register `r` to compile-time constant `c : ℕ`. -/
def setConst {K : ℕ} (r : Fin K) (c : ℕ) : SubTM :=
  (clearReg r).seq (incConst r c)

theorem setConst_runsWithin {K : ℕ} (r : Fin K) (c : ℕ) (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (setConst r c).RunsWithin (6 * (K + 4) * ((regs r + 1) ^ 2 + (c + 1) ^ 2))
      (-1) (rmTape regs mem pos) (-1) (rmTape (updateReg regs r c) mem pos) := by
  have h1 := clearReg_runsWithin r regs mem pos
  have h2 := incConst_runsWithin r c (updateReg regs r 0) mem pos
  simp only [updateReg_self, zero_add, updateReg_overwrite] at h2
  exact (SubTM.seq_runsWithin h1 h2).mono (by
    have : 6 * (K + 4) * (regs r + 1) ^ 2 + 6 * (K + 4) * (c + 1) * (c + 1) =
        6 * (K + 4) * ((regs r + 1) ^ 2 + (c + 1) ^ 2) := by ring
    omega)

/-- Total saturating decrement `r := r - 1` (`0 ↦ 0`, `n + 1 ↦ n`). -/
def predReg {K : ℕ} (r : Fin K) : SubTM :=
  SubTM.ite (primDecTest r) SubTM.skip SubTM.skip

theorem predReg_runsWithin {K : ℕ} (r : Fin K) (regs : Fin K → ℕ)
    (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (predReg r).RunsWithin (6 * (K + 4) * (regs r + 1))
      (-1) (rmTape regs mem pos) (-1) (rmTape (updateReg regs r (regs r - 1)) mem pos) := by
  by_cases hz : regs r = 0
  · have hd := primDecTest_runsWithin_zero r regs mem pos hz
    have hs := SubTM.skip_runsWithin (-1) (rmTape regs mem pos)
    have hreg : updateReg regs r (regs r - 1) = regs := by
      rw [hz, Nat.zero_sub]; rw [← hz, updateReg_noop]
    rw [hreg]
    exact (SubTM.ite_runsWithin_false hd hs).mono (by
      have : 1 ≤ regs r + 1 := by omega
      exact le_trans (by omega) (Nat.mul_le_mul_left (6 * (K + 4)) this))
  · have hd := primDecTest_runsWithin_pos r regs mem pos (Nat.pos_of_ne_zero hz)
    have hs := SubTM.skip_runsWithin (-1) (rmTape (updateReg regs r (regs r - 1)) mem pos)
    exact (SubTM.ite_runsWithin_true hd hs).mono (by omega)

/-- Drain `rSrc` into `rDst` (`rSrc ≠ rDst`): `rSrc ↦ 0`, `rDst ↦ rDst + rSrc`. -/
def drainAdd {K : ℕ} (rSrc rDst : Fin K) : SubTM :=
  SubTM.whileLoop (primDecTest rSrc) (primInc rDst)

theorem drainAdd_runsWithin {K : ℕ} {rSrc rDst : Fin K} (hne : rSrc ≠ rDst)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (drainAdd rSrc rDst).RunsWithin
      (12 * (K + 4) * (regs rSrc + 1) * (regs rSrc + regs rDst + 2))
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg regs rSrc 0) rDst (regs rDst + regs rSrc)) mem pos) := by
  suffices h : ∀ (n : ℕ) (regs : Fin K → ℕ), regs rSrc = n →
      (drainAdd rSrc rDst).RunsWithin
        (12 * (K + 4) * (n + 1) * (n + regs rDst + 2))
        (-1) (rmTape regs mem pos) (-1)
        (rmTape (updateReg (updateReg regs rSrc 0) rDst (regs rDst + n)) mem pos) from
    h (regs rSrc) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs hr0
    have hd := primDecTest_runsWithin_zero rSrc regs mem pos hr0
    have hw := SubTM.whileLoop_runsWithin_false (Body := primInc rDst) hd
    have hreg : updateReg (updateReg regs rSrc 0) rDst (regs rDst + 0) = regs := by
      funext i
      by_cases h1 : i = rDst
      · subst h1; simp [updateReg]
      · by_cases h2 : i = rSrc
        · subst h2; simp [updateReg, h1, hr0]
        · simp [updateReg, h1, h2]
    rw [hreg]
    refine hw.mono ?_
    have : 1 ≤ (0 + 1) * (0 + regs rDst + 2) := by omega
    calc 6 * (K + 4) ≤ 12 * (K + 4) * 1 := by omega
      _ ≤ 12 * (K + 4) * ((0 + 1) * (0 + regs rDst + 2)) := Nat.mul_le_mul_left _ this
      _ = 12 * (K + 4) * (0 + 1) * (0 + regs rDst + 2) := by ring
  | succ n ih =>
    intro regs hrn
    let regs₁ := updateReg regs rSrc n
    let regs₂ := updateReg regs₁ rDst (regs rDst + 1)
    have hd := primDecTest_runsWithin_pos rSrc regs mem pos (by omega)
    rw [hrn, Nat.add_sub_cancel] at hd
    have hi := primInc_runsWithin rDst regs₁ mem pos
    have h_dst1 : regs₁ rDst = regs rDst := by dsimp only [regs₁]; simp [Ne.symm hne]
    rw [h_dst1] at hi
    have hrec := ih regs₂ (by dsimp only [regs₂, regs₁]; simp [hne])
    have h_dst2 : regs₂ rDst = regs rDst + 1 := by dsimp only [regs₂]; simp
    rw [h_dst2] at hrec
    have hreg_eq : updateReg (updateReg regs₂ rSrc 0) rDst (regs rDst + 1 + n) =
        updateReg (updateReg regs rSrc 0) rDst (regs rDst + (n + 1)) := by
      funext i
      by_cases h1 : i = rDst
      · subst h1; simp [updateReg]; omega
      · by_cases h2 : i = rSrc
        · subst h2; simp [updateReg, h1]
        · simp [regs₂, regs₁, updateReg, h1, h2]
    rw [hreg_eq] at hrec
    have hinv : n + (regs rDst + 1) + 2 = n + 1 + regs rDst + 2 := by omega
    rw [hinv] at hrec
    refine (SubTM.whileLoop_runsWithin_step hd hi hrec).mono ?_
    set S := n + 1 + regs rDst + 2
    have hstep : 6 * (n + 2) + 6 * (regs rDst + 1) + 12 * (n + 1) * S ≤ 12 * (n + 2) * S := by
      have h1 : 6 * (n + 2) + 6 * (regs rDst + 1) ≤ 12 * S := by dsimp only [S]; omega
      have h2 : 12 * S + 12 * (n + 1) * S = 12 * (n + 2) * S := by ring
      omega
    calc 6 * (K + 4) * (n + 1 + 1) + 6 * (K + 4) * (regs rDst + 1) +
            12 * (K + 4) * (n + 1) * S
        = (K + 4) * (6 * (n + 2) + 6 * (regs rDst + 1) + 12 * (n + 1) * S) := by ring
      _ ≤ (K + 4) * (12 * (n + 2) * S) := Nat.mul_le_mul_left _ hstep
      _ = 12 * (K + 4) * (n + 1 + 1) * S := by ring

/-- Drain `rSrc` simultaneously into `rDst1` and `rDst2` (pairwise distinct). -/
def drainAdd2 {K : ℕ} (rSrc rDst1 rDst2 : Fin K) : SubTM :=
  SubTM.whileLoop (primDecTest rSrc) ((primInc rDst1).seq (primInc rDst2))

theorem drainAdd2_runsWithin {K : ℕ} {rSrc rDst1 rDst2 : Fin K}
    (h01 : rSrc ≠ rDst1) (h02 : rSrc ≠ rDst2) (h12 : rDst1 ≠ rDst2)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (drainAdd2 rSrc rDst1 rDst2).RunsWithin
      (18 * (K + 4) * (regs rSrc + 1) * (2 * regs rSrc + regs rDst1 + regs rDst2 + 2))
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg (updateReg regs rSrc 0)
        rDst1 (regs rDst1 + regs rSrc)) rDst2 (regs rDst2 + regs rSrc)) mem pos) := by
  suffices h : ∀ (n : ℕ) (regs : Fin K → ℕ), regs rSrc = n →
      (drainAdd2 rSrc rDst1 rDst2).RunsWithin
        (18 * (K + 4) * (n + 1) * (2 * n + regs rDst1 + regs rDst2 + 2))
        (-1) (rmTape regs mem pos) (-1)
        (rmTape (updateReg (updateReg (updateReg regs rSrc 0)
          rDst1 (regs rDst1 + n)) rDst2 (regs rDst2 + n)) mem pos) from
    h (regs rSrc) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs hr0
    have hd := primDecTest_runsWithin_zero rSrc regs mem pos hr0
    have hw := SubTM.whileLoop_runsWithin_false (Body := (primInc rDst1).seq (primInc rDst2)) hd
    have hreg : updateReg (updateReg (updateReg regs rSrc 0)
        rDst1 (regs rDst1 + 0)) rDst2 (regs rDst2 + 0) = regs := by
      funext i
      by_cases h2 : i = rDst2
      · subst h2; simp [updateReg]
      · by_cases h1 : i = rDst1
        · subst h1; simp [updateReg, h2]
        · by_cases h0 : i = rSrc
          · subst h0; simp [updateReg, h1, h2, hr0]
          · simp [updateReg, h0, h1, h2]
    rw [hreg]
    refine hw.mono ?_
    have : 1 ≤ (0 + 1) * (2 * 0 + regs rDst1 + regs rDst2 + 2) := by omega
    calc 6 * (K + 4) ≤ 18 * (K + 4) * 1 := by omega
      _ ≤ 18 * (K + 4) * ((0 + 1) * (2 * 0 + regs rDst1 + regs rDst2 + 2)) :=
          Nat.mul_le_mul_left _ this
      _ = 18 * (K + 4) * (0 + 1) * (2 * 0 + regs rDst1 + regs rDst2 + 2) := by ring
  | succ n ih =>
    intro regs hrn
    let regs₁ := updateReg regs rSrc n
    let regs₂ := updateReg regs₁ rDst1 (regs rDst1 + 1)
    let regs₃ := updateReg regs₂ rDst2 (regs rDst2 + 1)
    have hd := primDecTest_runsWithin_pos rSrc regs mem pos (by omega)
    rw [hrn, Nat.add_sub_cancel] at hd
    have hi1 := primInc_runsWithin rDst1 regs₁ mem pos
    have hd1 : regs₁ rDst1 = regs rDst1 := by dsimp only [regs₁]; simp [Ne.symm h01]
    rw [hd1] at hi1
    have hi2 := primInc_runsWithin rDst2 regs₂ mem pos
    have hd2 : regs₂ rDst2 = regs rDst2 := by
      dsimp only [regs₂, regs₁]; simp [Ne.symm h12, Ne.symm h02]
    rw [hd2] at hi2
    have hbody := SubTM.seq_runsWithin hi1 hi2
    have hrec := ih regs₃ (by dsimp only [regs₃, regs₂, regs₁]; simp [h01, h02])
    have h3_d1 : regs₃ rDst1 = regs rDst1 + 1 := by dsimp only [regs₃, regs₂]; simp [h12]
    have h3_d2 : regs₃ rDst2 = regs rDst2 + 1 := by dsimp only [regs₃]; simp
    rw [h3_d1, h3_d2] at hrec
    have hreg_eq : updateReg (updateReg (updateReg regs₃ rSrc 0)
        rDst1 (regs rDst1 + 1 + n)) rDst2 (regs rDst2 + 1 + n) =
        updateReg (updateReg (updateReg regs rSrc 0)
        rDst1 (regs rDst1 + (n + 1))) rDst2 (regs rDst2 + (n + 1)) := by
      funext i
      by_cases h2 : i = rDst2
      · subst h2; simp [updateReg]; omega
      · by_cases h1 : i = rDst1
        · subst h1; simp [updateReg, h2]; omega
        · by_cases h0 : i = rSrc
          · subst h0; simp [updateReg, h1, h2]
          · simp [regs₃, regs₂, regs₁, updateReg, h0, h1, h2]
    rw [hreg_eq] at hrec
    have hinv : 2 * n + (regs rDst1 + 1) + (regs rDst2 + 1) + 2 =
        2 * (n + 1) + regs rDst1 + regs rDst2 + 2 := by omega
    rw [hinv] at hrec
    refine (SubTM.whileLoop_runsWithin_step hd hbody hrec).mono ?_
    set S := 2 * (n + 1) + regs rDst1 + regs rDst2 + 2
    have hstep : 6 * (n + 2) + (6 * (regs rDst1 + 1) + 6 * (regs rDst2 + 1)) +
        18 * (n + 1) * S ≤ 18 * (n + 2) * S := by
      have h1 : 6 * (n + 2) + (6 * (regs rDst1 + 1) + 6 * (regs rDst2 + 1)) ≤ 18 * S := by
        dsimp only [S]; omega
      have h2 : 18 * S + 18 * (n + 1) * S = 18 * (n + 2) * S := by ring
      omega
    calc 6 * (K + 4) * (n + 1 + 1) +
          (6 * (K + 4) * (regs rDst1 + 1) + 6 * (K + 4) * (regs rDst2 + 1)) +
          18 * (K + 4) * (n + 1) * S
        = (K + 4) * (6 * (n + 2) + (6 * (regs rDst1 + 1) + 6 * (regs rDst2 + 1)) +
            18 * (n + 1) * S) := by ring
      _ ≤ (K + 4) * (18 * (n + 2) * S) := Nat.mul_le_mul_left _ hstep
      _ = 18 * (K + 4) * (n + 1 + 1) * S := by ring

/-- Non-destructive addition `rDst := rDst + rSrc` (`rTmp := 0`), preserving `rSrc`. -/
def addIntoReg {K : ℕ} (rSrc rDst rTmp : Fin K) : SubTM :=
  (clearReg rTmp).seq ((drainAdd2 rSrc rDst rTmp).seq (drainAdd rTmp rSrc))

theorem addIntoReg_runsWithin {K : ℕ} {rSrc rDst rTmp : Fin K}
    (hSD : rSrc ≠ rDst) (hST : rSrc ≠ rTmp) (hDT : rDst ≠ rTmp)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (addIntoReg rSrc rDst rTmp).RunsWithin
      (60 * (K + 4) * (regs rSrc + regs rDst + regs rTmp + 2) ^ 2)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg regs rDst (regs rDst + regs rSrc)) rTmp 0) mem pos) := by
  let regs₁ := updateReg regs rTmp 0
  have h1 := clearReg_runsWithin rTmp regs mem pos
  have h2 := drainAdd2_runsWithin hSD hST hDT regs₁ mem pos
  have h_s1 : regs₁ rSrc = regs rSrc := by dsimp only [regs₁]; simp [hST]
  have h_d1 : regs₁ rDst = regs rDst := by dsimp only [regs₁]; simp [hDT]
  have h_t1 : regs₁ rTmp = 0 := by dsimp only [regs₁]; simp
  rw [h_s1, h_d1, h_t1, zero_add] at h2
  let regs₂ := updateReg (updateReg (updateReg regs₁ rSrc 0) rDst (regs rDst + regs rSrc))
    rTmp (regs rSrc)
  have h3 := drainAdd_runsWithin (Ne.symm hST) regs₂ mem pos
  have h_t2 : regs₂ rTmp = regs rSrc := by dsimp only [regs₂]; simp
  have h_s2 : regs₂ rSrc = 0 := by
    dsimp only [regs₂]; simp [hST, hSD]
  rw [h_t2, h_s2, zero_add] at h3
  have hreg_eq : updateReg (updateReg regs₂ rTmp 0) rSrc (regs rSrc) =
      updateReg (updateReg regs rDst (regs rDst + regs rSrc)) rTmp 0 := by
    funext i
    by_cases ht : i = rTmp
    · subst ht; simp [updateReg, Ne.symm hST]
    · by_cases hd : i = rDst
      · subst hd; simp [regs₂, regs₁, updateReg, ht, Ne.symm hSD]
      · by_cases hs : i = rSrc
        · subst hs; simp [updateReg, ht, hd]
        · simp [regs₂, regs₁, updateReg, ht, hd, hs]
  rw [hreg_eq] at h3
  refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2 h3)).mono ?_
  set M := regs rSrc + regs rDst + regs rTmp + 2
  have hq : 6 * (regs rTmp + 1) ^ 2 +
      (18 * (regs rSrc + 1) * (2 * regs rSrc + regs rDst + 0 + 2) +
       12 * (regs rSrc + 1) * (regs rSrc + 0 + 2)) ≤ 60 * M ^ 2 := by
    have hA : (regs rTmp + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hB : 18 * (regs rSrc + 1) * (2 * regs rSrc + regs rDst + 0 + 2) ≤ 18 * (2 * M ^ 2) := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left 18 ?_
      have : (regs rSrc + 1) * (2 * regs rSrc + regs rDst + 0 + 2) ≤ M * (2 * M) :=
        Nat.mul_le_mul (by dsimp only [M]; omega) (by dsimp only [M]; omega)
      have h2m : M * (2 * M) = 2 * M ^ 2 := by ring
      omega
    have hC : 12 * (regs rSrc + 1) * (regs rSrc + 0 + 2) ≤ 12 * M ^ 2 := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left 12 ?_
      have : (regs rSrc + 1) * (regs rSrc + 0 + 2) ≤ M * M :=
        Nat.mul_le_mul (by dsimp only [M]; omega) (by dsimp only [M]; omega)
      have hm : M * M = M ^ 2 := by ring
      omega
    omega
  calc 6 * (K + 4) * (regs rTmp + 1) ^ 2 +
        (18 * (K + 4) * (regs rSrc + 1) * (2 * regs rSrc + regs rDst + 0 + 2) +
         12 * (K + 4) * (regs rSrc + 1) * (regs rSrc + 0 + 2))
      = (K + 4) * (6 * (regs rTmp + 1) ^ 2 +
          (18 * (regs rSrc + 1) * (2 * regs rSrc + regs rDst + 0 + 2) +
           12 * (regs rSrc + 1) * (regs rSrc + 0 + 2))) := by ring
    _ ≤ (K + 4) * (60 * M ^ 2) := Nat.mul_le_mul_left _ hq
    _ = 60 * (K + 4) * M ^ 2 := by ring

/-- Non-destructive register copy `rDst := rSrc` (`rTmp := 0`), preserving `rSrc`. -/
def copyReg {K : ℕ} (rSrc rDst rTmp : Fin K) : SubTM :=
  (clearReg rDst).seq (addIntoReg rSrc rDst rTmp)

theorem copyReg_runsWithin {K : ℕ} {rSrc rDst rTmp : Fin K}
    (hSD : rSrc ≠ rDst) (hST : rSrc ≠ rTmp) (hDT : rDst ≠ rTmp)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (copyReg rSrc rDst rTmp).RunsWithin
      (66 * (K + 4) * (regs rSrc + regs rDst + regs rTmp + 2) ^ 2)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg regs rDst (regs rSrc)) rTmp 0) mem pos) := by
  have h1 := clearReg_runsWithin rDst regs mem pos
  have h2 := addIntoReg_runsWithin hSD hST hDT (updateReg regs rDst 0) mem pos
  have hs : updateReg regs rDst 0 rSrc = regs rSrc := by simp [hSD]
  have hd : updateReg regs rDst 0 rDst = 0 := by simp
  have ht : updateReg regs rDst 0 rTmp = regs rTmp := by simp [Ne.symm hDT]
  rw [hs, hd, ht, zero_add] at h2
  have hreg_eq : updateReg (updateReg (updateReg regs rDst 0) rDst (regs rSrc)) rTmp 0 =
      updateReg (updateReg regs rDst (regs rSrc)) rTmp 0 := by
    rw [updateReg_overwrite]
  rw [hreg_eq] at h2
  refine (SubTM.seq_runsWithin h1 h2).mono ?_
  set M := regs rSrc + regs rDst + regs rTmp + 2
  have hq : 6 * (regs rDst + 1) ^ 2 + 60 * (regs rSrc + 0 + regs rTmp + 2) ^ 2 ≤ 66 * M ^ 2 := by
    have hA : (regs rDst + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hB : (regs rSrc + 0 + regs rTmp + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    omega
  calc 6 * (K + 4) * (regs rDst + 1) ^ 2 + 60 * (K + 4) * (regs rSrc + 0 + regs rTmp + 2) ^ 2
      = (K + 4) * (6 * (regs rDst + 1) ^ 2 + 60 * (regs rSrc + 0 + regs rTmp + 2) ^ 2) := by ring
    _ ≤ (K + 4) * (66 * M ^ 2) := Nat.mul_le_mul_left _ hq
    _ = 66 * (K + 4) * M ^ 2 := by ring

/-- Non-destructive binary addition `rDst := rA + rB` (`rTmp := 0`); `rA = rB` IS allowed! -/
def addReg {K : ℕ} (rA rB rDst rTmp : Fin K) : SubTM :=
  (copyReg rA rDst rTmp).seq (addIntoReg rB rDst rTmp)

theorem addReg_runsWithin {K : ℕ} {rA rB rDst rTmp : Fin K}
    (hAD : rA ≠ rDst) (hAT : rA ≠ rTmp) (hBD : rB ≠ rDst) (hBT : rB ≠ rTmp) (hDT : rDst ≠ rTmp)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (addReg rA rB rDst rTmp).RunsWithin
      (310 * (K + 4) * (regs rA + regs rB + regs rDst + regs rTmp + 2) ^ 2)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg regs rDst (regs rA + regs rB)) rTmp 0) mem pos) := by
  have h1 := copyReg_runsWithin hAD hAT hDT regs mem pos
  let regs₁ := updateReg (updateReg regs rDst (regs rA)) rTmp 0
  have h2 := addIntoReg_runsWithin hBD hBT hDT regs₁ mem pos
  have hb1 : regs₁ rB = regs rB := by dsimp only [regs₁]; simp [hBT, hBD]
  have hd1 : regs₁ rDst = regs rA := by dsimp only [regs₁]; simp [hDT]
  have ht1 : regs₁ rTmp = 0 := by dsimp only [regs₁]; simp
  rw [hb1, hd1, ht1] at h2
  have hreg_eq : updateReg (updateReg regs₁ rDst (regs rA + regs rB)) rTmp 0 =
      updateReg (updateReg regs rDst (regs rA + regs rB)) rTmp 0 := by
    funext i
    by_cases ht : i = rTmp
    · subst ht; simp [updateReg]
    · by_cases hd : i = rDst
      · subst hd; simp [updateReg, ht]
      · simp [regs₁, updateReg, ht, hd]
  rw [hreg_eq] at h2
  refine (SubTM.seq_runsWithin h1 h2).mono ?_
  set M := regs rA + regs rB + regs rDst + regs rTmp + 2
  have hq : 66 * (regs rA + regs rDst + regs rTmp + 2) ^ 2 +
      60 * (regs rB + regs rA + 0 + 2) ^ 2 ≤ 310 * M ^ 2 := by
    have hA : (regs rA + regs rDst + regs rTmp + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hB : (regs rB + regs rA + 0 + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    omega
  calc 66 * (K + 4) * (regs rA + regs rDst + regs rTmp + 2) ^ 2 +
        60 * (K + 4) * (regs rB + regs rA + 0 + 2) ^ 2
      = (K + 4) * (66 * (regs rA + regs rDst + regs rTmp + 2) ^ 2 +
          60 * (regs rB + regs rA + 0 + 2) ^ 2) := by ring
    _ ≤ (K + 4) * (310 * M ^ 2) := Nat.mul_le_mul_left _ hq
    _ = 310 * (K + 4) * M ^ 2 := by ring

/-- In-place doubling `r := 2 * r` (`rTmp1 = rTmp2 := 0`). -/
def doubleReg {K : ℕ} (r rTmp1 rTmp2 : Fin K) : SubTM :=
  ((copyReg r rTmp1 rTmp2).seq (addIntoReg rTmp1 r rTmp2)).seq (clearReg rTmp1)

theorem doubleReg_runsWithin {K : ℕ} {r rTmp1 rTmp2 : Fin K}
    (h01 : r ≠ rTmp1) (h02 : r ≠ rTmp2) (h12 : rTmp1 ≠ rTmp2)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (doubleReg r rTmp1 rTmp2).RunsWithin
      (320 * (K + 4) * (2 * regs r + regs rTmp1 + regs rTmp2 + 2) ^ 2)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg (updateReg regs r (2 * regs r)) rTmp1 0) rTmp2 0) mem pos) := by
  have h1 := copyReg_runsWithin h01 h02 h12 regs mem pos
  let regs₁ := updateReg (updateReg regs rTmp1 (regs r)) rTmp2 0
  have h2 := addIntoReg_runsWithin (Ne.symm h01) h12 h02 regs₁ mem pos
  have hr1 : regs₁ r = regs r := by dsimp only [regs₁]; simp [h02, h01]
  have ht1 : regs₁ rTmp1 = regs r := by dsimp only [regs₁]; simp [h12]
  have ht2 : regs₁ rTmp2 = 0 := by dsimp only [regs₁]; simp
  rw [hr1, ht1, ht2] at h2
  let regs₂ := updateReg (updateReg regs₁ r (regs r + regs r)) rTmp2 0
  have h3 := clearReg_runsWithin rTmp1 regs₂ mem pos
  have h2t1 : regs₂ rTmp1 = regs r := by dsimp only [regs₂, regs₁]; simp [h12, Ne.symm h01]
  rw [h2t1] at h3
  have hreg_eq : updateReg regs₂ rTmp1 0 =
      updateReg (updateReg (updateReg regs r (2 * regs r)) rTmp1 0) rTmp2 0 := by
    funext i
    by_cases h_2 : i = rTmp2
    · subst h_2; simp [regs₂, updateReg, Ne.symm h12]
    · by_cases h_1 : i = rTmp1
      · subst h_1; simp [updateReg, h_2]
      · by_cases h_0 : i = r
        · subst h_0; simp [regs₂, updateReg, h_1, h_2]; omega
        · simp [regs₂, regs₁, updateReg, h_0, h_1, h_2]
  rw [hreg_eq] at h3
  refine (SubTM.seq_runsWithin (SubTM.seq_runsWithin h1 h2) h3).mono ?_
  set M := 2 * regs r + regs rTmp1 + regs rTmp2 + 2
  have hq : 66 * (regs r + regs rTmp1 + regs rTmp2 + 2) ^ 2 +
      60 * (regs r + regs r + 0 + 2) ^ 2 + 6 * (regs r + 1) ^ 2 ≤ 320 * M ^ 2 := by
    have hA : (regs r + regs rTmp1 + regs rTmp2 + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hB : (regs r + regs r + 0 + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hC : (regs r + 1) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    omega
  calc (66 * (K + 4) * (regs r + regs rTmp1 + regs rTmp2 + 2) ^ 2 +
        60 * (K + 4) * (regs r + regs r + 0 + 2) ^ 2) +
        6 * (K + 4) * (regs r + 1) ^ 2
      = (K + 4) * (66 * (regs r + regs rTmp1 + regs rTmp2 + 2) ^ 2 +
          60 * (regs r + regs r + 0 + 2) ^ 2 + 6 * (regs r + 1) ^ 2) := by ring
    _ ≤ (K + 4) * (320 * M ^ 2) := Nat.mul_le_mul_left _ hq
    _ = 320 * (K + 4) * M ^ 2 := by ring

/-- Non-destructive saturating subtraction `rDst := rA - rB` (`rCnt = rTmp := 0`); `rA = rB` allowed! -/
def subReg {K : ℕ} (rA rB rDst rCnt rTmp : Fin K) : SubTM :=
  (copyReg rA rDst rTmp).seq
    ((copyReg rB rCnt rTmp).seq
      (SubTM.whileLoop (primDecTest rCnt) (predReg rDst)))

theorem subReg_runsWithin {K : ℕ} {rA rB rDst rCnt rTmp : Fin K}
    (hAD : rA ≠ rDst) (hAT : rA ≠ rTmp)
    (hBD : rB ≠ rDst) (hBC : rB ≠ rCnt) (hBT : rB ≠ rTmp)
    (hDC : rDst ≠ rCnt) (hDT : rDst ≠ rTmp) (hCT : rCnt ≠ rTmp)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (subReg rA rB rDst rCnt rTmp).RunsWithin
      (150 * (K + 4) * (regs rA + regs rB + regs rDst + regs rCnt + regs rTmp + 2) ^ 2)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg (updateReg regs rDst (regs rA - regs rB)) rCnt 0) rTmp 0)
        mem pos) := by
  have h1 := copyReg_runsWithin hAD hAT hDT regs mem pos
  let regs₁ := updateReg (updateReg regs rDst (regs rA)) rTmp 0
  have h2 := copyReg_runsWithin hBC hBT hCT regs₁ mem pos
  have hb1 : regs₁ rB = regs rB := by dsimp only [regs₁]; simp [hBT, hBD]
  have hc1 : regs₁ rCnt = regs rCnt := by dsimp only [regs₁]; simp [hCT, Ne.symm hDC]
  have ht1 : regs₁ rTmp = 0 := by dsimp only [regs₁]; simp
  rw [hb1, hc1, ht1] at h2
  let regs₂ := updateReg (updateReg regs₁ rCnt (regs rB)) rTmp 0
  have hloop : ∀ (n : ℕ) (rg : Fin K → ℕ), rg rCnt = n →
      (SubTM.whileLoop (primDecTest rCnt) (predReg rDst)).RunsWithin
        (12 * (K + 4) * (n + 1) * (n + rg rDst + 2))
        (-1) (rmTape rg mem pos) (-1)
        (rmTape (updateReg (updateReg rg rCnt 0) rDst (rg rDst - n)) mem pos) := by
    intro n
    induction n with
    | zero =>
      intro rg hr0
      have hd := primDecTest_runsWithin_zero rCnt rg mem pos hr0
      have hw := SubTM.whileLoop_runsWithin_false (Body := predReg rDst) hd
      have hreg : updateReg (updateReg rg rCnt 0) rDst (rg rDst - 0) = rg := by
        funext i
        by_cases h_d : i = rDst
        · subst h_d; simp [updateReg]
        · by_cases h_c : i = rCnt
          · subst h_c; simp [updateReg, h_d, hr0]
          · simp [updateReg, h_d, h_c]
      rw [hreg]
      refine hw.mono ?_
      have : 1 ≤ (0 + 1) * (0 + rg rDst + 2) := by omega
      calc 6 * (K + 4) ≤ 12 * (K + 4) * 1 := by omega
        _ ≤ 12 * (K + 4) * ((0 + 1) * (0 + rg rDst + 2)) := Nat.mul_le_mul_left _ this
        _ = 12 * (K + 4) * (0 + 1) * (0 + rg rDst + 2) := by ring
    | succ n ih =>
      intro rg hrn
      have hd := primDecTest_runsWithin_pos rCnt rg mem pos (by omega)
      rw [hrn, Nat.add_sub_cancel] at hd
      let rg₁ := updateReg rg rCnt n
      have hp := predReg_runsWithin rDst rg₁ mem pos
      have hd_rg1 : rg₁ rDst = rg rDst := by dsimp only [rg₁]; simp [hDC]
      rw [hd_rg1] at hp
      let rg₂ := updateReg rg₁ rDst (rg rDst - 1)
      have hrec := ih rg₂ (by dsimp only [rg₂, rg₁]; simp [Ne.symm hDC])
      have hd_rg2 : rg₂ rDst = rg rDst - 1 := by dsimp only [rg₂]; simp
      rw [hd_rg2] at hrec
      have hreg_eq : updateReg (updateReg rg₂ rCnt 0) rDst (rg rDst - 1 - n) =
          updateReg (updateReg rg rCnt 0) rDst (rg rDst - (n + 1)) := by
        funext i
        by_cases h_d : i = rDst
        · subst h_d; simp [updateReg]; omega
        · by_cases h_c : i = rCnt
          · subst h_c; simp [updateReg, h_d]
          · simp [rg₂, rg₁, updateReg, h_d, h_c]
      rw [hreg_eq] at hrec
      refine (SubTM.whileLoop_runsWithin_step hd hp hrec).mono ?_
      set S := n + 1 + rg rDst + 2
      have hstep : 6 * (n + 2) + 6 * (rg rDst + 1) +
          12 * (n + 1) * (n + (rg rDst - 1) + 2) ≤ 12 * (n + 2) * S := by
        have hle_s : n + (rg rDst - 1) + 2 ≤ S := by dsimp only [S]; omega
        have hm1 : 12 * (n + 1) * (n + (rg rDst - 1) + 2) ≤ 12 * (n + 1) * S :=
          Nat.mul_le_mul_left _ hle_s
        have hm2 : 6 * (n + 2) + 6 * (rg rDst + 1) ≤ 12 * S := by dsimp only [S]; omega
        have hm3 : 12 * S + 12 * (n + 1) * S = 12 * (n + 2) * S := by ring
        omega
      calc 6 * (K + 4) * (n + 1 + 1) + 6 * (K + 4) * (rg rDst + 1) +
            12 * (K + 4) * (n + 1) * (n + (rg rDst - 1) + 2)
          = (K + 4) * (6 * (n + 2) + 6 * (rg rDst + 1) +
              12 * (n + 1) * (n + (rg rDst - 1) + 2)) := by ring
        _ ≤ (K + 4) * (12 * (n + 2) * S) := Nat.mul_le_mul_left _ hstep
        _ = 12 * (K + 4) * (n + 1 + 1) * S := by ring
  have h3 := hloop (regs rB) regs₂ (by dsimp only [regs₂]; simp [hCT])
  have hd2 : regs₂ rDst = regs rA := by
    dsimp only [regs₂, regs₁]; simp [hDT, hDC]
  rw [hd2] at h3
  have hreg_final : updateReg (updateReg regs₂ rCnt 0) rDst (regs rA - regs rB) =
      updateReg (updateReg (updateReg regs rDst (regs rA - regs rB)) rCnt 0) rTmp 0 := by
    funext i
    by_cases ht : i = rTmp
    · subst ht; simp [regs₂, updateReg, Ne.symm hDT, Ne.symm hCT]
    · by_cases hc : i = rCnt
      · subst hc; simp [updateReg, ht, Ne.symm hDC]
      · by_cases hd : i = rDst
        · subst hd; simp [updateReg, ht, hc]
        · simp [regs₂, regs₁, updateReg, ht, hc, hd]
  rw [hreg_final] at h3
  refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2 h3)).mono ?_
  set M := regs rA + regs rB + regs rDst + regs rCnt + regs rTmp + 2
  have hq : 66 * (regs rA + regs rDst + regs rTmp + 2) ^ 2 +
      (66 * (regs rB + regs rCnt + 0 + 2) ^ 2 +
       12 * (regs rB + 1) * (regs rB + regs rA + 2)) ≤ 150 * M ^ 2 := by
    have hA : (regs rA + regs rDst + regs rTmp + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hB : (regs rB + regs rCnt + 0 + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hC : 12 * (regs rB + 1) * (regs rB + regs rA + 2) ≤ 12 * M ^ 2 := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left 12 ?_
      have : (regs rB + 1) * (regs rB + regs rA + 2) ≤ M * M :=
        Nat.mul_le_mul (by dsimp only [M]; omega) (by dsimp only [M]; omega)
      have hm : M * M = M ^ 2 := by ring
      omega
    omega
  calc 66 * (K + 4) * (regs rA + regs rDst + regs rTmp + 2) ^ 2 +
        (66 * (K + 4) * (regs rB + regs rCnt + 0 + 2) ^ 2 +
         12 * (K + 4) * (regs rB + 1) * (regs rB + regs rA + 2))
      = (K + 4) * (66 * (regs rA + regs rDst + regs rTmp + 2) ^ 2 +
          (66 * (regs rB + regs rCnt + 0 + 2) ^ 2 +
           12 * (regs rB + 1) * (regs rB + regs rA + 2))) := by ring
    _ ≤ (K + 4) * (150 * M ^ 2) := Nat.mul_le_mul_left _ hq
    _ = 150 * (K + 4) * M ^ 2 := by ring

/-- Non-destructive comparison `decide (regs rA ≤ regs rB)` (zeros scratch `rTmp1, rTmp2, rTmp3`). -/
def testRegLe {K : ℕ} (rA rB rTmp1 rTmp2 rTmp3 : Fin K) : TestTM :=
  ((subReg rA rB rTmp1 rTmp2 rTmp3).seqTest (primDecTest rTmp1).not).cleanup (clearReg rTmp1)

theorem testRegLe_runsWithin {K : ℕ} {rA rB rTmp1 rTmp2 rTmp3 : Fin K}
    (hA1 : rA ≠ rTmp1) (hA3 : rA ≠ rTmp3)
    (hB1 : rB ≠ rTmp1) (hB2 : rB ≠ rTmp2) (hB3 : rB ≠ rTmp3)
    (h12 : rTmp1 ≠ rTmp2) (h13 : rTmp1 ≠ rTmp3) (h23 : rTmp2 ≠ rTmp3)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (testRegLe rA rB rTmp1 rTmp2 rTmp3).RunsWithin
      (162 * (K + 4) * (regs rA + regs rB + regs rTmp1 + regs rTmp2 + regs rTmp3 + 2) ^ 2)
      (-1) (rmTape regs mem pos) (decide (regs rA ≤ regs rB)) (-1)
      (rmTape (updateReg (updateReg (updateReg regs rTmp1 0) rTmp2 0) rTmp3 0) mem pos) := by
  have hsub := subReg_runsWithin hA1 hA3 hB1 hB2 hB3 h12 h13 h23 regs mem pos
  let regs₁ := updateReg (updateReg (updateReg regs rTmp1 (regs rA - regs rB)) rTmp2 0) rTmp3 0
  have ht1_val : regs₁ rTmp1 = regs rA - regs rB := by
    dsimp only [regs₁]; simp [h13, h12]
  set M := regs rA + regs rB + regs rTmp1 + regs rTmp2 + regs rTmp3 + 2
  by_cases hle : regs rA ≤ regs rB
  · rw [decide_eq_true hle]
    have hdiff0 : regs rA - regs rB = 0 := Nat.sub_eq_zero_of_le hle
    have hdec := primDecTest_runsWithin_zero rTmp1 regs₁ mem pos (by rw [ht1_val, hdiff0])
    have hnot := TestTM.not_runsWithin hdec
    simp only [Bool.not_false] at hnot
    have hclr := clearReg_runsWithin rTmp1 regs₁ mem pos
    rw [ht1_val, hdiff0] at hclr
    have hreg_eq : updateReg regs₁ rTmp1 0 =
        updateReg (updateReg (updateReg regs rTmp1 0) rTmp2 0) rTmp3 0 := by
      funext i
      by_cases h3 : i = rTmp3
      · subst h3; simp [regs₁, updateReg, Ne.symm h13]
      · by_cases h2 : i = rTmp2
        · subst h2; simp [regs₁, updateReg, h3, Ne.symm h12]
        · by_cases h1 : i = rTmp1
          · subst h1; simp [updateReg, h3, h2]
          · simp [regs₁, updateReg, h3, h2, h1]
    rw [hreg_eq] at hclr
    refine (TestTM.cleanup_runsWithin (SubTM.seqTest_runsWithin hsub hnot) hclr).mono ?_
    have h1_le : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (by dsimp only [M]; omega)
    calc (150 * (K + 4) * M ^ 2 + 6 * (K + 4)) + 6 * (K + 4) * (0 + 1) ^ 2
        = (K + 4) * (150 * M ^ 2 + 12) := by ring
      _ ≤ (K + 4) * (162 * M ^ 2) := Nat.mul_le_mul_left _ (by omega)
      _ = 162 * (K + 4) * M ^ 2 := by ring
  · rw [decide_eq_false hle]
    have hdiff_pos : 0 < regs rA - regs rB := by omega
    have hdec := primDecTest_runsWithin_pos rTmp1 regs₁ mem pos (by rw [ht1_val]; exact hdiff_pos)
    rw [ht1_val] at hdec
    have hnot := TestTM.not_runsWithin hdec
    simp only [Bool.not_true] at hnot
    let regs₂ := updateReg regs₁ rTmp1 (regs rA - regs rB - 1)
    have hclr := clearReg_runsWithin rTmp1 regs₂ mem pos
    have ht2_val : regs₂ rTmp1 = regs rA - regs rB - 1 := by dsimp only [regs₂]; simp
    rw [ht2_val] at hclr
    have hreg_eq : updateReg regs₂ rTmp1 0 =
        updateReg (updateReg (updateReg regs rTmp1 0) rTmp2 0) rTmp3 0 := by
      funext i
      by_cases h3 : i = rTmp3
      · subst h3; simp [regs₂, regs₁, updateReg, Ne.symm h13]
      · by_cases h2 : i = rTmp2
        · subst h2; simp [regs₂, regs₁, updateReg, h3, Ne.symm h12]
        · by_cases h1 : i = rTmp1
          · subst h1; simp [updateReg, h3, h2]
          · simp [regs₂, regs₁, updateReg, h3, h2, h1]
    rw [hreg_eq] at hclr
    refine (TestTM.cleanup_runsWithin (SubTM.seqTest_runsWithin hsub hnot) hclr).mono ?_
    have hq : 150 * M ^ 2 + 6 * (regs rA - regs rB + 1) +
        6 * (regs rA - regs rB - 1 + 1) ^ 2 ≤ 162 * M ^ 2 := by
      have hA : regs rA - regs rB + 1 ≤ M ^ 2 := by
        have h1 : regs rA - regs rB + 1 ≤ M := by dsimp only [M]; omega
        have h2 : M ≤ M ^ 2 := by
          have : M * 1 ≤ M * M := Nat.mul_le_mul_left M (by dsimp only [M]; omega)
          have hm : M * M = M ^ 2 := by ring
          omega
        omega
      have hB : (regs rA - regs rB - 1 + 1) ^ 2 ≤ M ^ 2 :=
        Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
      omega
    calc (150 * (K + 4) * M ^ 2 + 6 * (K + 4) * (regs rA - regs rB + 1)) +
          6 * (K + 4) * (regs rA - regs rB - 1 + 1) ^ 2
        = (K + 4) * (150 * M ^ 2 + 6 * (regs rA - regs rB + 1) +
            6 * (regs rA - regs rB - 1 + 1) ^ 2) := by ring
      _ ≤ (K + 4) * (162 * M ^ 2) := Nat.mul_le_mul_left _ hq
      _ = 162 * (K + 4) * M ^ 2 := by ring

/-- Non-destructive strict comparison `decide (regs rA < regs rB)`. -/
def testRegLt {K : ℕ} (rA rB rTmp1 rTmp2 rTmp3 : Fin K) : TestTM :=
  (testRegLe rB rA rTmp1 rTmp2 rTmp3).not

theorem testRegLt_runsWithin {K : ℕ} {rA rB rTmp1 rTmp2 rTmp3 : Fin K}
    (hA1 : rA ≠ rTmp1) (hA2 : rA ≠ rTmp2) (hA3 : rA ≠ rTmp3)
    (hB1 : rB ≠ rTmp1) (hB3 : rB ≠ rTmp3)
    (h12 : rTmp1 ≠ rTmp2) (h13 : rTmp1 ≠ rTmp3) (h23 : rTmp2 ≠ rTmp3)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (testRegLt rA rB rTmp1 rTmp2 rTmp3).RunsWithin
      (162 * (K + 4) * (regs rA + regs rB + regs rTmp1 + regs rTmp2 + regs rTmp3 + 2) ^ 2)
      (-1) (rmTape regs mem pos) (decide (regs rA < regs rB)) (-1)
      (rmTape (updateReg (updateReg (updateReg regs rTmp1 0) rTmp2 0) rTmp3 0) mem pos) := by
  have h := TestTM.not_runsWithin (testRegLe_runsWithin hB1 hB3 hA1 hA2 hA3 h12 h13 h23 regs mem pos)
  have hbool : (!(decide (regs rB ≤ regs rA))) = decide (regs rA < regs rB) := by
    by_cases hlt : regs rA < regs rB
    · have hnot : ¬ (regs rB ≤ regs rA) := by omega
      simp [hlt, hnot]
    · have hle : regs rB ≤ regs rA := by omega
      simp [hlt, hle]
  rw [hbool] at h
  have hcomm : regs rB + regs rA + regs rTmp1 + regs rTmp2 + regs rTmp3 + 2 =
      regs rA + regs rB + regs rTmp1 + regs rTmp2 + regs rTmp3 + 2 := by omega
  rwa [hcomm] at h

/-- Non-destructive equality test `decide (regs rA = regs rB)`. -/
def testRegEq {K : ℕ} (rA rB rTmp1 rTmp2 rTmp3 : Fin K) : TestTM :=
  (testRegLe rA rB rTmp1 rTmp2 rTmp3).and (testRegLe rB rA rTmp1 rTmp2 rTmp3)

theorem testRegEq_runsWithin {K : ℕ} {rA rB rTmp1 rTmp2 rTmp3 : Fin K}
    (hA1 : rA ≠ rTmp1) (hA2 : rA ≠ rTmp2) (hA3 : rA ≠ rTmp3)
    (hB1 : rB ≠ rTmp1) (hB2 : rB ≠ rTmp2) (hB3 : rB ≠ rTmp3)
    (h12 : rTmp1 ≠ rTmp2) (h13 : rTmp1 ≠ rTmp3) (h23 : rTmp2 ≠ rTmp3)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (testRegEq rA rB rTmp1 rTmp2 rTmp3).RunsWithin
      (324 * (K + 4) * (regs rA + regs rB + regs rTmp1 + regs rTmp2 + regs rTmp3 + 2) ^ 2)
      (-1) (rmTape regs mem pos) (decide (regs rA = regs rB)) (-1)
      (rmTape (updateReg (updateReg (updateReg regs rTmp1 0) rTmp2 0) rTmp3 0) mem pos) := by
  have h1 := testRegLe_runsWithin hA1 hA3 hB1 hB2 hB3 h12 h13 h23 regs mem pos
  let regs₁ := updateReg (updateReg (updateReg regs rTmp1 0) rTmp2 0) rTmp3 0
  have h2 := testRegLe_runsWithin hB1 hB3 hA1 hA2 hA3 h12 h13 h23 regs₁ mem pos
  have ha1 : regs₁ rA = regs rA := by dsimp only [regs₁]; simp [hA3, hA2, hA1]
  have hb1 : regs₁ rB = regs rB := by dsimp only [regs₁]; simp [hB3, hB2, hB1]
  have ht1 : regs₁ rTmp1 = 0 := by dsimp only [regs₁]; simp [h13, h12]
  have ht2 : regs₁ rTmp2 = 0 := by dsimp only [regs₁]; simp [h23]
  have ht3 : regs₁ rTmp3 = 0 := by dsimp only [regs₁]; simp
  rw [ha1, hb1, ht1, ht2, ht3] at h2
  have hreg_idem : updateReg (updateReg (updateReg regs₁ rTmp1 0) rTmp2 0) rTmp3 0 = regs₁ := by
    funext i
    by_cases i3 : i = rTmp3
    · subst i3; simp [regs₁, updateReg]
    · by_cases i2 : i = rTmp2
      · subst i2; simp [regs₁, updateReg, i3]
      · by_cases i1 : i = rTmp1
        · subst i1; simp [regs₁, updateReg, i3, i2]
        · simp [regs₁, updateReg, i3, i2, i1]
  rw [hreg_idem] at h2
  set M := regs rA + regs rB + regs rTmp1 + regs rTmp2 + regs rTmp3 + 2
  have h2' : (testRegLe rB rA rTmp1 rTmp2 rTmp3).RunsWithin (162 * (K + 4) * M ^ 2)
      (-1) (rmTape regs₁ mem pos) (decide (regs rB ≤ regs rA)) (-1) (rmTape regs₁ mem pos) := by
    refine h2.mono ?_
    have hpow : (regs rB + regs rA + 0 + 0 + 0 + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    exact Nat.mul_le_mul_left _ hpow
  have hdouble_bound : 162 * (K + 4) * M ^ 2 + 162 * (K + 4) * M ^ 2 =
      324 * (K + 4) * M ^ 2 := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  by_cases hle1 : regs rA ≤ regs rB
  · rw [decide_eq_true hle1] at h1
    have hand := TestTM.and_runsWithin_true h1 h2'
    have hbool : decide (regs rB ≤ regs rA) = decide (regs rA = regs rB) := by
      by_cases heq : regs rA = regs rB
      · simp [heq]
      · have : ¬ (regs rB ≤ regs rA) := by omega
        simp [heq, this]
    rw [hbool] at hand
    exact hand.mono (by omega)
  · rw [decide_eq_false hle1] at h1
    have hand := TestTM.and_runsWithin_false (T₂ := testRegLe rB rA rTmp1 rTmp2 rTmp3) h1
    have hneq : regs rA ≠ regs rB := by omega
    rw [decide_eq_false hneq]
    exact hand.mono (by omega)

/-- Non-destructive multiplication `rDst := rA * rB` (`rCnt = rTmp := 0`); `rA = rB` IS allowed! -/
def mulReg {K : ℕ} (rA rB rDst rCnt rTmp : Fin K) : SubTM :=
  (clearReg rDst).seq
    ((copyReg rA rCnt rTmp).seq
      (SubTM.whileLoop (primDecTest rCnt) (addIntoReg rB rDst rTmp)))

theorem mulReg_runsWithin {K : ℕ} {rA rB rDst rCnt rTmp : Fin K}
    (hAD : rA ≠ rDst) (hAC : rA ≠ rCnt) (hAT : rA ≠ rTmp)
    (hBD : rB ≠ rDst) (hBC : rB ≠ rCnt) (hBT : rB ≠ rTmp)
    (hDC : rDst ≠ rCnt) (hDT : rDst ≠ rTmp) (hCT : rCnt ≠ rTmp)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (mulReg rA rB rDst rCnt rTmp).RunsWithin
      (200 * (K + 4) * ((regs rA + 1) * (regs rB + 1) + regs rDst + regs rCnt + regs rTmp + 2) ^ 3)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg (updateReg regs rDst (regs rA * regs rB)) rCnt 0) rTmp 0)
        mem pos) := by
  have h1 := clearReg_runsWithin rDst regs mem pos
  let regs₁ := updateReg regs rDst 0
  have h2 := copyReg_runsWithin hAC hAT hCT regs₁ mem pos
  have ha1 : regs₁ rA = regs rA := by dsimp only [regs₁]; simp [hAD]
  have hc1 : regs₁ rCnt = regs rCnt := by dsimp only [regs₁]; simp [Ne.symm hDC]
  have ht1 : regs₁ rTmp = regs rTmp := by dsimp only [regs₁]; simp [Ne.symm hDT]
  rw [ha1, hc1, ht1] at h2
  let regs₂ := updateReg (updateReg regs₁ rCnt (regs rA)) rTmp 0
  set P := (regs rA + 1) * (regs rB + 1) + 2
  have hloop : ∀ (n : ℕ) (rg : Fin K → ℕ),
      rg rCnt = n → rg rB = regs rB → rg rTmp = 0 →
      n * regs rB + rg rDst = regs rA * regs rB → n ≤ regs rA →
      (SubTM.whileLoop (primDecTest rCnt) (addIntoReg rB rDst rTmp)).RunsWithin
        (66 * (K + 4) * (n + 1) * P ^ 2)
        (-1) (rmTape rg mem pos) (-1)
        (rmTape (updateReg (updateReg (updateReg rg rDst (regs rA * regs rB)) rCnt 0) rTmp 0)
          mem pos) := by
    intro n
    induction n with
    | zero =>
      intro rg hcnt hb htmp hinv _
      simp only [zero_mul, zero_add] at hinv
      have hd := primDecTest_runsWithin_zero rCnt rg mem pos hcnt
      have hw := SubTM.whileLoop_runsWithin_false (Body := addIntoReg rB rDst rTmp) hd
      have hreg : updateReg (updateReg (updateReg rg rDst (regs rA * regs rB)) rCnt 0) rTmp 0 = rg := by
        funext i
        by_cases it : i = rTmp
        · subst it; simp [updateReg, htmp]
        · by_cases ic : i = rCnt
          · subst ic; simp [updateReg, it, hcnt]
          · by_cases id : i = rDst
            · subst id; simp [updateReg, it, ic, hinv]
            · simp [updateReg, it, ic, id]
      rw [hreg]
      refine hw.mono ?_
      have : 1 ≤ (0 + 1) * P ^ 2 := by
        simp only [zero_add, one_mul]; exact Nat.one_le_pow 2 P (by dsimp only [P]; omega)
      calc 6 * (K + 4) ≤ 66 * (K + 4) * 1 := by omega
        _ ≤ 66 * (K + 4) * ((0 + 1) * P ^ 2) := Nat.mul_le_mul_left _ this
        _ = 66 * (K + 4) * (0 + 1) * P ^ 2 := by ring
    | succ n ih =>
      intro rg hcnt hb htmp hinv hn_le
      have hd := primDecTest_runsWithin_pos rCnt rg mem pos (by omega)
      rw [hcnt, Nat.add_sub_cancel] at hd
      let rg₁ := updateReg rg rCnt n
      have hadd := addIntoReg_runsWithin hBD hBT hDT rg₁ mem pos
      have hb_rg1 : rg₁ rB = regs rB := by dsimp only [rg₁]; simp [hBC, hb]
      have hd_rg1 : rg₁ rDst = rg rDst := by dsimp only [rg₁]; simp [hDC]
      have ht_rg1 : rg₁ rTmp = 0 := by dsimp only [rg₁]; simp [Ne.symm hCT, htmp]
      rw [hb_rg1, hd_rg1, ht_rg1] at hadd
      let rg₂ := updateReg (updateReg rg₁ rDst (rg rDst + regs rB)) rTmp 0
      have hinv2 : n * regs rB + rg₂ rDst = regs rA * regs rB := by
        have hd2 : rg₂ rDst = rg rDst + regs rB := by dsimp only [rg₂]; simp [hDT]
        rw [hd2]
        have : (n + 1) * regs rB + rg rDst = n * regs rB + (rg rDst + regs rB) := by ring
        omega
      have hrec := ih rg₂
        (by dsimp only [rg₂, rg₁]; simp [updateReg, hCT, hDC.symm])
        (by dsimp only [rg₂, rg₁]; simp [updateReg, hBT, hBD, hBC, hb])
        (by dsimp only [rg₂]; simp)
        hinv2 (by omega)
      have hreg_eq : updateReg (updateReg (updateReg rg₂ rDst (regs rA * regs rB)) rCnt 0) rTmp 0 =
          updateReg (updateReg (updateReg rg rDst (regs rA * regs rB)) rCnt 0) rTmp 0 := by
        funext i
        by_cases it : i = rTmp
        · subst it; simp [updateReg]
        · by_cases ic : i = rCnt
          · subst ic; simp [updateReg, it]
          · by_cases id : i = rDst
            · subst id; simp [updateReg, it, ic]
            · simp [rg₂, rg₁, updateReg, it, ic, id]
      rw [hreg_eq] at hrec
      refine (SubTM.whileLoop_runsWithin_step hd hadd hrec).mono ?_
      have hdst_le : rg rDst + regs rB ≤ regs rA * regs rB := by
        have : (n + 1) * regs rB = n * regs rB + regs rB := by ring
        omega
      have hstep : 6 * (n + 2) + 60 * (regs rB + rg rDst + 0 + 2) ^ 2 +
          66 * (n + 1) * P ^ 2 ≤ 66 * (n + 2) * P ^ 2 := by
        have hP_ge : regs rB + rg rDst + 0 + 2 ≤ P := by
          dsimp only [P]
          have : (regs rA + 1) * (regs rB + 1) =
              regs rA * regs rB + regs rA + regs rB + 1 := by ring
          omega
        have hB : (regs rB + rg rDst + 0 + 2) ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hP_ge 2
        have hA : n + 2 ≤ P ^ 2 := by
          have h1 : n + 2 ≤ P := by
            dsimp only [P]
            have : regs rA + 1 ≤ (regs rA + 1) * (regs rB + 1) :=
              Nat.le_mul_of_pos_right _ (by omega)
            omega
          have h2 : P ≤ P ^ 2 := by
            have : P * 1 ≤ P * P := Nat.mul_le_mul_left P (by dsimp only [P]; omega)
            have hp : P * P = P ^ 2 := by ring
            omega
          omega
        have hdist : 66 * P ^ 2 + 66 * (n + 1) * P ^ 2 = 66 * (n + 2) * P ^ 2 := by ring
        omega
      calc 6 * (K + 4) * (n + 1 + 1) + 60 * (K + 4) * (regs rB + rg rDst + 0 + 2) ^ 2 +
            66 * (K + 4) * (n + 1) * P ^ 2
          = (K + 4) * (6 * (n + 2) + 60 * (regs rB + rg rDst + 0 + 2) ^ 2 +
              66 * (n + 1) * P ^ 2) := by ring
        _ ≤ (K + 4) * (66 * (n + 2) * P ^ 2) := Nat.mul_le_mul_left _ hstep
        _ = 66 * (K + 4) * (n + 1 + 1) * P ^ 2 := by ring
  have h3 := hloop (regs rA) regs₂
    (by dsimp only [regs₂]; simp [hCT])
    (by dsimp only [regs₂, regs₁]; simp [hBT, hBC, hBD])
    (by dsimp only [regs₂]; simp)
    (by dsimp only [regs₂, regs₁]; simp [hDT, hDC])
    le_rfl
  have hreg_final : updateReg (updateReg (updateReg regs₂ rDst (regs rA * regs rB)) rCnt 0) rTmp 0 =
      updateReg (updateReg (updateReg regs rDst (regs rA * regs rB)) rCnt 0) rTmp 0 := by
    funext i
    by_cases it : i = rTmp
    · subst it; simp [updateReg]
    · by_cases ic : i = rCnt
      · subst ic; simp [updateReg, it]
      · by_cases id : i = rDst
        · subst id; simp [updateReg, it, ic]
        · simp [regs₂, regs₁, updateReg, it, ic, id]
  rw [hreg_final] at h3
  refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2 h3)).mono ?_
  set M := (regs rA + 1) * (regs rB + 1) + regs rDst + regs rCnt + regs rTmp + 2
  have hM_pos : 1 ≤ M := by dsimp only [M]; omega
  have hM2_le_M3 : M ^ 2 ≤ M ^ 3 := by
    have : M ^ 2 * 1 ≤ M ^ 2 * M := Nat.mul_le_mul_left (M ^ 2) hM_pos
    have hm : M ^ 2 * M = M ^ 3 := by ring
    omega
  have hq : 6 * (regs rDst + 1) ^ 2 +
      (66 * (regs rA + regs rCnt + regs rTmp + 2) ^ 2 +
       66 * (regs rA + 1) * P ^ 2) ≤ 200 * M ^ 3 := by
    have hA : (regs rDst + 1) ^ 2 ≤ M ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM2_le_M3
    have hB : (regs rA + regs rCnt + regs rTmp + 2) ^ 2 ≤ M ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by
        dsimp only [M]
        have : regs rA + 1 ≤ (regs rA + 1) * (regs rB + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega) 2) hM2_le_M3
    have hC : 66 * (regs rA + 1) * P ^ 2 ≤ 66 * M ^ 3 := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left 66 ?_
      have h1 : regs rA + 1 ≤ M := by
        dsimp only [M]
        have : regs rA + 1 ≤ (regs rA + 1) * (regs rB + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      have h2 : P ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [P, M]; omega) 2
      have h3 : (regs rA + 1) * P ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul h1 h2
      have hm : M * M ^ 2 = M ^ 3 := by ring
      omega
    omega
  calc 6 * (K + 4) * (regs rDst + 1) ^ 2 +
        (66 * (K + 4) * (regs rA + regs rCnt + regs rTmp + 2) ^ 2 +
         66 * (K + 4) * (regs rA + 1) * P ^ 2)
      = (K + 4) * (6 * (regs rDst + 1) ^ 2 +
          (66 * (regs rA + regs rCnt + regs rTmp + 2) ^ 2 +
           66 * (regs rA + 1) * P ^ 2)) := by ring
    _ ≤ (K + 4) * (200 * M ^ 3) := Nat.mul_le_mul_left _ hq
    _ = 200 * (K + 4) * M ^ 3 := by ring

/-- Fixed-exponent power `rDst := (regs rBase) ^ d` (`rTmp1 = rTmp2 = rTmp3 := 0`). -/
def powConstReg {K : ℕ} (rBase : Fin K) : ℕ → (rDst rTmp1 rTmp2 rTmp3 : Fin K) → SubTM
  | 0, rDst, rTmp1, rTmp2, rTmp3 =>
      (setConst rDst 1).seq ((clearReg rTmp1).seq ((clearReg rTmp2).seq (clearReg rTmp3)))
  | d + 1, rDst, rTmp1, rTmp2, rTmp3 =>
      (powConstReg rBase d rDst rTmp1 rTmp2 rTmp3).seq
        ((copyReg rDst rTmp1 rTmp2).seq
          ((mulReg rTmp1 rBase rDst rTmp2 rTmp3).seq (clearReg rTmp1)))

theorem powConstReg_runsWithin {K : ℕ} {rBase rDst rTmp1 rTmp2 rTmp3 : Fin K}
    (hBD : rBase ≠ rDst) (hB1 : rBase ≠ rTmp1) (hB2 : rBase ≠ rTmp2) (hB3 : rBase ≠ rTmp3)
    (hD1 : rDst ≠ rTmp1) (hD2 : rDst ≠ rTmp2) (hD3 : rDst ≠ rTmp3)
    (h12 : rTmp1 ≠ rTmp2) (h13 : rTmp1 ≠ rTmp3) (h23 : rTmp2 ≠ rTmp3)
    (d : ℕ) (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (powConstReg rBase d rDst rTmp1 rTmp2 rTmp3).RunsWithin
      (500 * (K + 4) * (d + 1) *
        ((regs rBase + 2) ^ (d + 1) + regs rDst + regs rTmp1 + regs rTmp2 + regs rTmp3 + 4) ^ 3)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg (updateReg (updateReg regs rDst (regs rBase ^ d))
        rTmp1 0) rTmp2 0) rTmp3 0) mem pos) := by
  induction d with
  | zero =>
    simp only [powConstReg, pow_zero]
    have h1 := setConst_runsWithin rDst 1 regs mem pos
    let rg1 := updateReg regs rDst 1
    have h2 := clearReg_runsWithin rTmp1 rg1 mem pos
    have hv1 : rg1 rTmp1 = regs rTmp1 := by dsimp only [rg1]; simp [Ne.symm hD1]
    rw [hv1] at h2
    let rg2 := updateReg rg1 rTmp1 0
    have h3 := clearReg_runsWithin rTmp2 rg2 mem pos
    have hv2 : rg2 rTmp2 = regs rTmp2 := by dsimp only [rg2, rg1]; simp [Ne.symm h12, Ne.symm hD2]
    rw [hv2] at h3
    let rg3 := updateReg rg2 rTmp2 0
    have h4 := clearReg_runsWithin rTmp3 rg3 mem pos
    have hv3 : rg3 rTmp3 = regs rTmp3 := by
      dsimp only [rg3, rg2, rg1]; simp [Ne.symm h23, Ne.symm h13, Ne.symm hD3]
    rw [hv3] at h4
    refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2 (SubTM.seq_runsWithin h3 h4))).mono ?_
    set M := (regs rBase + 2) ^ 1 + regs rDst + regs rTmp1 + regs rTmp2 + regs rTmp3 + 4
    have hM2_le : M ^ 2 ≤ M ^ 3 := by
      have : M ^ 2 * 1 ≤ M ^ 2 * M := Nat.mul_le_mul_left (M ^ 2) (by dsimp only [M]; omega)
      have hm : M ^ 2 * M = M ^ 3 := by ring
      omega
    have hq : 6 * ((regs rDst + 1) ^ 2 + (1 + 1) ^ 2) +
        (6 * (regs rTmp1 + 1) ^ 2 + (6 * (regs rTmp2 + 1) ^ 2 + 6 * (regs rTmp3 + 1) ^ 2)) ≤
        500 * M ^ 3 := by
      have hD : (regs rDst + 1) ^ 2 ≤ M ^ 3 :=
        le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM2_le
      have hC : (1 + 1) ^ 2 ≤ M ^ 3 :=
        le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM2_le
      have hT1 : (regs rTmp1 + 1) ^ 2 ≤ M ^ 3 :=
        le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM2_le
      have hT2 : (regs rTmp2 + 1) ^ 2 ≤ M ^ 3 :=
        le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM2_le
      have hT3 : (regs rTmp3 + 1) ^ 2 ≤ M ^ 3 :=
        le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM2_le
      omega
    calc 6 * (K + 4) * ((regs rDst + 1) ^ 2 + (1 + 1) ^ 2) +
          (6 * (K + 4) * (regs rTmp1 + 1) ^ 2 +
           (6 * (K + 4) * (regs rTmp2 + 1) ^ 2 + 6 * (K + 4) * (regs rTmp3 + 1) ^ 2))
        = (K + 4) * (6 * ((regs rDst + 1) ^ 2 + (1 + 1) ^ 2) +
            (6 * (regs rTmp1 + 1) ^ 2 + (6 * (regs rTmp2 + 1) ^ 2 + 6 * (regs rTmp3 + 1) ^ 2))) := by ring
      _ ≤ (K + 4) * (500 * M ^ 3) := Nat.mul_le_mul_left _ hq
      _ = 500 * (K + 4) * (0 + 1) * M ^ 3 := by ring
  | succ d ih =>
    let rg1 := updateReg (updateReg (updateReg (updateReg regs rDst (regs rBase ^ d))
      rTmp1 0) rTmp2 0) rTmp3 0
    have hcp := copyReg_runsWithin hD1 hD2 h12 rg1 mem pos
    have h1_d : rg1 rDst = regs rBase ^ d := by dsimp only [rg1]; simp [hD3, hD2, hD1]
    have h1_t1 : rg1 rTmp1 = 0 := by dsimp only [rg1]; simp [h13, h12]
    have h1_t2 : rg1 rTmp2 = 0 := by dsimp only [rg1]; simp [h23]
    rw [h1_d, h1_t1, h1_t2] at hcp
    let rg2 := updateReg (updateReg rg1 rTmp1 (regs rBase ^ d)) rTmp2 0
    have hmul := mulReg_runsWithin (Ne.symm hD1) h12 h13 hBD hB2 hB3 hD2 hD3 h23 rg2 mem pos
    have h2_t1 : rg2 rTmp1 = regs rBase ^ d := by dsimp only [rg2]; simp [h12]
    have h2_b : rg2 rBase = regs rBase := by
      dsimp only [rg2, rg1]; simp [hB2, hB1, hB3, hBD]
    have h2_d : rg2 rDst = regs rBase ^ d := by dsimp only [rg2]; simp [hD2, hD1, h1_d]
    have h2_t2 : rg2 rTmp2 = 0 := by dsimp only [rg2]; simp
    have h2_t3 : rg2 rTmp3 = 0 := by dsimp only [rg2, rg1]; simp [Ne.symm h23, Ne.symm h13]
    rw [h2_t1, h2_b, h2_d, h2_t2, h2_t3] at hmul
    let rg3 := updateReg (updateReg (updateReg rg2 rDst (regs rBase ^ d * regs rBase))
      rTmp2 0) rTmp3 0
    have hclr := clearReg_runsWithin rTmp1 rg3 mem pos
    have h3_t1 : rg3 rTmp1 = regs rBase ^ d := by
      dsimp only [rg3, rg2]; simp [updateReg, h13, h12, hD1.symm]
    rw [h3_t1] at hclr
    have hreg_eq : updateReg rg3 rTmp1 0 =
        updateReg (updateReg (updateReg (updateReg regs rDst (regs rBase ^ (d + 1)))
          rTmp1 0) rTmp2 0) rTmp3 0 := by
      funext i
      by_cases i1 : i = rTmp1
      · subst i1; simp [updateReg, h13, h12]
      · by_cases i3 : i = rTmp3
        · subst i3; simp [rg3, updateReg, i1]
        · by_cases i2 : i = rTmp2
          · subst i2; simp [rg3, updateReg, i1, i3]
          · by_cases id : i = rDst
            · subst id; simp [rg3, updateReg, i1, i3, i2, pow_succ]
            · simp [rg3, rg2, rg1, updateReg, i1, i3, i2, id]
    rw [hreg_eq] at hclr
    refine (SubTM.seq_runsWithin ih
      (SubTM.seq_runsWithin hcp (SubTM.seq_runsWithin hmul hclr))).mono ?_
    set M₀ := (regs rBase + 2) ^ (d + 1) + regs rDst + regs rTmp1 + regs rTmp2 + regs rTmp3 + 4
    set M₁ := (regs rBase + 2) ^ (d + 2) + regs rDst + regs rTmp1 + regs rTmp2 + regs rTmp3 + 4
    have hpow_le : (regs rBase + 2) ^ (d + 1) ≤ (regs rBase + 2) ^ (d + 2) := by
      rw [pow_succ (regs rBase + 2) (d + 1)]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hbd_le : regs rBase ^ d + 1 ≤ (regs rBase + 2) ^ (d + 1) := by
      have h1 : regs rBase ^ d ≤ (regs rBase + 2) ^ d := Nat.pow_le_pow_left (by omega) d
      have h2 : (regs rBase + 2) ^ (d + 1) =
          (regs rBase + 2) ^ d * regs rBase + 2 * (regs rBase + 2) ^ d := by
        rw [pow_succ]; ring
      have h3 : 1 ≤ (regs rBase + 2) ^ d := Nat.one_le_pow d (regs rBase + 2) (by omega)
      omega
    have hprod_le : (regs rBase ^ d + 1) * (regs rBase + 1) + regs rBase ^ d + 0 + 0 + 2 ≤ M₁ := by
      have h1 : (regs rBase ^ d + 1) * (regs rBase + 1) + regs rBase ^ d =
          (regs rBase ^ d + 1) * (regs rBase + 2) - 1 := by
        have : (regs rBase ^ d + 1) * (regs rBase + 2) =
            (regs rBase ^ d + 1) * (regs rBase + 1) + regs rBase ^ d + 1 := by ring
        omega
      have h2 : (regs rBase ^ d + 1) * (regs rBase + 2) ≤ (regs rBase + 2) ^ (d + 2) := by
        rw [pow_succ (regs rBase + 2) (d + 1)]
        exact Nat.mul_le_mul_right _ hbd_le
      dsimp only [M₁]; omega
    have hM1_23 : M₁ ^ 2 ≤ M₁ ^ 3 := by
      have : M₁ ^ 2 * 1 ≤ M₁ ^ 2 * M₁ := Nat.mul_le_mul_left (M₁ ^ 2) (by dsimp only [M₁]; omega)
      have hm : M₁ ^ 2 * M₁ = M₁ ^ 3 := by ring
      omega
    have hstep : 500 * (d + 1) * M₀ ^ 3 +
        (66 * (regs rBase ^ d + 0 + 0 + 2) ^ 2 +
         (200 * ((regs rBase ^ d + 1) * (regs rBase + 1) + regs rBase ^ d + 0 + 0 + 2) ^ 3 +
          6 * (regs rBase ^ d + 1) ^ 2)) ≤ 500 * (d + 2) * M₁ ^ 3 := by
      have h0 : M₀ ^ 3 ≤ M₁ ^ 3 := Nat.pow_le_pow_left (by dsimp only [M₀, M₁]; omega) 3
      have h0m : 500 * (d + 1) * M₀ ^ 3 ≤ 500 * (d + 1) * M₁ ^ 3 := Nat.mul_le_mul_left _ h0
      have hA : (regs rBase ^ d + 0 + 0 + 2) ^ 2 ≤ M₁ ^ 3 :=
        le_trans (Nat.pow_le_pow_left (by dsimp only [M₁]; omega) 2) hM1_23
      have hB : ((regs rBase ^ d + 1) * (regs rBase + 1) + regs rBase ^ d + 0 + 0 + 2) ^ 3 ≤ M₁ ^ 3 :=
        Nat.pow_le_pow_left hprod_le 3
      have hC : (regs rBase ^ d + 1) ^ 2 ≤ M₁ ^ 3 :=
        le_trans (Nat.pow_le_pow_left (by dsimp only [M₁]; omega) 2) hM1_23
      have hdist : 500 * (d + 1) * M₁ ^ 3 + 500 * M₁ ^ 3 = 500 * (d + 2) * M₁ ^ 3 := by ring
      omega
    calc 500 * (K + 4) * (d + 1) * M₀ ^ 3 +
          (66 * (K + 4) * (regs rBase ^ d + 0 + 0 + 2) ^ 2 +
           (200 * (K + 4) *
             ((regs rBase ^ d + 1) * (regs rBase + 1) + regs rBase ^ d + 0 + 0 + 2) ^ 3 +
            6 * (K + 4) * (regs rBase ^ d + 1) ^ 2))
        = (K + 4) * (500 * (d + 1) * M₀ ^ 3 +
            (66 * (regs rBase ^ d + 0 + 0 + 2) ^ 2 +
             (200 * ((regs rBase ^ d + 1) * (regs rBase + 1) + regs rBase ^ d + 0 + 0 + 2) ^ 3 +
              6 * (regs rBase ^ d + 1) ^ 2))) := by ring
      _ ≤ (K + 4) * (500 * (d + 2) * M₁ ^ 3) := Nat.mul_le_mul_left _ hstep
      _ = 500 * (K + 4) * (d + 1 + 1) * M₁ ^ 3 := by ring

/-- Set `rDst := c * regs rSrc + b` (`rTmp := 0`), preserving `rSrc`, for compile-time constants `c, b : ℕ`. -/
def scaleAddConst {K : ℕ} : ℕ → ℕ → (rSrc rDst rTmp : Fin K) → SubTM
  | 0, b, _, rDst, rTmp => ((setConst rDst b).seq (clearReg rTmp))
  | c + 1, b, rSrc, rDst, rTmp => (scaleAddConst c b rSrc rDst rTmp).seq (addIntoReg rSrc rDst rTmp)

theorem scaleAddConst_runsWithin {K : ℕ} {rSrc rDst rTmp : Fin K}
    (hSD : rSrc ≠ rDst) (hST : rSrc ≠ rTmp) (hDT : rDst ≠ rTmp)
    (c b : ℕ) (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (scaleAddConst c b rSrc rDst rTmp).RunsWithin
      (70 * (K + 4) * (c + 1) * ((c + 1) * regs rSrc + b + regs rDst + regs rTmp + 2) ^ 2)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg regs rDst (c * regs rSrc + b)) rTmp 0) mem pos) := by
  induction c with
  | zero =>
    simp only [scaleAddConst, zero_mul, zero_add]
    have h1 := setConst_runsWithin rDst b regs mem pos
    have h2 := clearReg_runsWithin rTmp (updateReg regs rDst b) mem pos
    have ht : updateReg regs rDst b rTmp = regs rTmp := by simp [Ne.symm hDT]
    rw [ht] at h2
    refine (SubTM.seq_runsWithin h1 h2).mono ?_
    set M := 1 * regs rSrc + b + regs rDst + regs rTmp + 2
    have hq : 6 * ((regs rDst + 1) ^ 2 + (b + 1) ^ 2) + 6 * (regs rTmp + 1) ^ 2 ≤ 70 * M ^ 2 := by
      have hA : (regs rDst + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
      have hB : (b + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
      have hC : (regs rTmp + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
      omega
    calc 6 * (K + 4) * ((regs rDst + 1) ^ 2 + (b + 1) ^ 2) + 6 * (K + 4) * (regs rTmp + 1) ^ 2
        = (K + 4) * (6 * ((regs rDst + 1) ^ 2 + (b + 1) ^ 2) + 6 * (regs rTmp + 1) ^ 2) := by ring
      _ ≤ (K + 4) * (70 * M ^ 2) := Nat.mul_le_mul_left _ hq
      _ = 70 * (K + 4) * 1 * M ^ 2 := by ring
  | succ c ih =>
    let rg1 := updateReg (updateReg regs rDst (c * regs rSrc + b)) rTmp 0
    have h2 := addIntoReg_runsWithin hSD hST hDT rg1 mem pos
    have hs1 : rg1 rSrc = regs rSrc := by dsimp only [rg1]; simp [hST, hSD]
    have hd1 : rg1 rDst = c * regs rSrc + b := by dsimp only [rg1]; simp [hDT]
    have ht1 : rg1 rTmp = 0 := by dsimp only [rg1]; simp
    rw [hs1, hd1, ht1] at h2
    have hreg_eq : updateReg (updateReg rg1 rDst (c * regs rSrc + b + regs rSrc)) rTmp 0 =
        updateReg (updateReg regs rDst ((c + 1) * regs rSrc + b)) rTmp 0 := by
      funext i
      by_cases it : i = rTmp
      · subst it; simp [updateReg]
      · by_cases id : i = rDst
        · subst id; simp [updateReg, it]; ring
        · simp [rg1, updateReg, it, id]
    rw [hreg_eq] at h2
    refine (SubTM.seq_runsWithin ih h2).mono ?_
    set M₀ := (c + 1) * regs rSrc + b + regs rDst + regs rTmp + 2
    set M₁ := (c + 1 + 1) * regs rSrc + b + regs rDst + regs rTmp + 2
    have hM01 : M₀ ≤ M₁ := by
      dsimp only [M₀, M₁]
      have : (c + 1 + 1) * regs rSrc = (c + 1) * regs rSrc + regs rSrc := by ring
      omega
    have hstep : 70 * (c + 1) * M₀ ^ 2 +
        60 * (regs rSrc + (c * regs rSrc + b) + 0 + 2) ^ 2 ≤ 70 * (c + 2) * M₁ ^ 2 := by
      have h1 : 70 * (c + 1) * M₀ ^ 2 ≤ 70 * (c + 1) * M₁ ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM01 2)
      have h2 : (regs rSrc + (c * regs rSrc + b) + 0 + 2) ^ 2 ≤ M₁ ^ 2 := by
        refine Nat.pow_le_pow_left ?_ 2
        dsimp only [M₁]
        have : (c + 1 + 1) * regs rSrc = c * regs rSrc + regs rSrc + regs rSrc := by ring
        omega
      have hdist : 70 * (c + 1) * M₁ ^ 2 + 70 * M₁ ^ 2 = 70 * (c + 2) * M₁ ^ 2 := by ring
      omega
    calc 70 * (K + 4) * (c + 1) * M₀ ^ 2 +
          60 * (K + 4) * (regs rSrc + (c * regs rSrc + b) + 0 + 2) ^ 2
        = (K + 4) * (70 * (c + 1) * M₀ ^ 2 +
            60 * (regs rSrc + (c * regs rSrc + b) + 0 + 2) ^ 2) := by ring
      _ ≤ (K + 4) * (70 * (c + 2) * M₁ ^ 2) := Nat.mul_le_mul_left _ hstep
      _ = 70 * (K + 4) * (c + 1 + 1) * M₁ ^ 2 := by ring

/-- Evaluate `rDst := c * (regs rEll) ^ d + c` (`rTmp1 = rTmp2 = rTmp3 := 0`), preserving `rEll`. -/
def evalPolyStepBound {K : ℕ} (c d : ℕ) (rEll rDst rTmp1 rTmp2 rTmp3 : Fin K) : SubTM :=
  ((powConstReg rEll d rTmp1 rDst rTmp2 rTmp3).seq
    (scaleAddConst c c rTmp1 rDst rTmp2)).seq (clearReg rTmp1)

theorem evalPolyStepBound_runsWithin {K : ℕ} (c d : ℕ)
    {rEll rDst rTmp1 rTmp2 rTmp3 : Fin K}
    (hED : rEll ≠ rDst) (hE1 : rEll ≠ rTmp1) (hE2 : rEll ≠ rTmp2) (hE3 : rEll ≠ rTmp3)
    (hD1 : rDst ≠ rTmp1) (hD2 : rDst ≠ rTmp2) (hD3 : rDst ≠ rTmp3)
    (h12 : rTmp1 ≠ rTmp2) (h13 : rTmp1 ≠ rTmp3) (h23 : rTmp2 ≠ rTmp3)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (evalPolyStepBound c d rEll rDst rTmp1 rTmp2 rTmp3).RunsWithin
      (600 * (K + 4) * (c + d + 2) *
        ((c + 1) * (regs rEll + 2) ^ (d + 1) + regs rDst + regs rTmp1 + regs rTmp2 + regs rTmp3 + 4) ^ 3)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg (updateReg (updateReg regs rDst (c * regs rEll ^ d + c))
        rTmp1 0) rTmp2 0) rTmp3 0) mem pos) := by
  have h1 := powConstReg_runsWithin hE1 hED hE2 hE3 (Ne.symm hD1) h12 h13 hD2 hD3 h23
    d regs mem pos
  let rg1 := updateReg (updateReg (updateReg (updateReg regs rTmp1 (regs rEll ^ d))
    rDst 0) rTmp2 0) rTmp3 0
  have h2 := scaleAddConst_runsWithin (Ne.symm hD1) h12 hD2 c c rg1 mem pos
  have h1_t1 : rg1 rTmp1 = regs rEll ^ d := by dsimp only [rg1]; simp [h13, h12, Ne.symm hD1]
  have h1_d : rg1 rDst = 0 := by dsimp only [rg1]; simp [hD3, hD2]
  have h1_t2 : rg1 rTmp2 = 0 := by dsimp only [rg1]; simp [h23]
  rw [h1_t1, h1_d, h1_t2] at h2
  let rg2 := updateReg (updateReg rg1 rDst (c * regs rEll ^ d + c)) rTmp2 0
  have h3 := clearReg_runsWithin rTmp1 rg2 mem pos
  have h2_t1 : rg2 rTmp1 = regs rEll ^ d := by
    dsimp only [rg2]; simp [h12, Ne.symm hD1, h1_t1]
  rw [h2_t1] at h3
  have hreg_eq : updateReg rg2 rTmp1 0 =
      updateReg (updateReg (updateReg (updateReg regs rDst (c * regs rEll ^ d + c))
        rTmp1 0) rTmp2 0) rTmp3 0 := by
    funext i
    by_cases i1 : i = rTmp1
    · subst i1; simp [updateReg, h13, h12]
    · by_cases i3 : i = rTmp3
      · subst i3; simp [rg2, rg1, updateReg, i1, Ne.symm h23, Ne.symm hD3]
      · by_cases i2 : i = rTmp2
        · subst i2; simp [rg2, updateReg, i1, i3]
        · by_cases id : i = rDst
          · subst id; simp [rg2, updateReg, i1, i3, i2]
          · simp [rg2, rg1, updateReg, i1, i3, i2, id]
  rw [hreg_eq] at h3
  refine (SubTM.seq_runsWithin (SubTM.seq_runsWithin h1 h2) h3).mono ?_
  set M := (c + 1) * (regs rEll + 2) ^ (d + 1) + regs rDst + regs rTmp1 + regs rTmp2 + regs rTmp3 + 4
  have h1le : (regs rEll + 2) ^ (d + 1) ≤ (c + 1) * (regs rEll + 2) ^ (d + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hpow_pos : 1 ≤ (regs rEll + 2) ^ (d + 1) := Nat.one_le_pow (d + 1) _ (by omega)
  have hM23 : M ^ 2 ≤ M ^ 3 := by
    have : M ^ 2 * 1 ≤ M ^ 2 * M := Nat.mul_le_mul_left (M ^ 2) (by dsimp only [M]; omega)
    have hm : M ^ 2 * M = M ^ 3 := by ring
    omega
  have hq : 500 * (d + 1) *
      ((regs rEll + 2) ^ (d + 1) + regs rTmp1 + regs rDst + regs rTmp2 + regs rTmp3 + 4) ^ 3 +
      70 * (c + 1) * ((c + 1) * regs rEll ^ d + c + 0 + 0 + 2) ^ 2 +
      6 * (regs rEll ^ d + 1) ^ 2 ≤ 600 * (c + d + 2) * M ^ 3 := by
    have hA : ((regs rEll + 2) ^ (d + 1) + regs rTmp1 + regs rDst + regs rTmp2 + regs rTmp3 + 4) ^ 3 ≤
        M ^ 3 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 3
    have hA_m : 500 * (d + 1) *
        ((regs rEll + 2) ^ (d + 1) + regs rTmp1 + regs rDst + regs rTmp2 + regs rTmp3 + 4) ^ 3 ≤
        500 * (d + 1) * M ^ 3 := Nat.mul_le_mul_left _ hA
    have hed_le : regs rEll ^ d + 1 ≤ (regs rEll + 2) ^ (d + 1) := by
      have hp1 : regs rEll ^ d ≤ (regs rEll + 2) ^ d := Nat.pow_le_pow_left (by omega) d
      have hp2 : 1 ≤ (regs rEll + 2) ^ d := Nat.one_le_pow d _ (by omega)
      have hp3 : (regs rEll + 2) ^ (d + 1) = (regs rEll + 2) ^ d * regs rEll + 2 * (regs rEll + 2) ^ d := by
        rw [pow_succ]; ring
      omega
    have hB : ((c + 1) * regs rEll ^ d + c + 0 + 0 + 2) ^ 2 ≤ M ^ 3 := by
      refine le_trans (Nat.pow_le_pow_left ?_ 2) hM23
      have hm1 : (c + 1) * (regs rEll ^ d + 1) ≤ (c + 1) * (regs rEll + 2) ^ (d + 1) :=
        Nat.mul_le_mul_left _ hed_le
      have hm2 : (c + 1) * (regs rEll ^ d + 1) = (c + 1) * regs rEll ^ d + c + 1 := by ring
      dsimp only [M]; omega
    have hB_m : 70 * (c + 1) * ((c + 1) * regs rEll ^ d + c + 0 + 0 + 2) ^ 2 ≤
        70 * (c + 1) * M ^ 3 := Nat.mul_le_mul_left _ hB
    have hC : (regs rEll ^ d + 1) ^ 2 ≤ M ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM23
    have hdist : 500 * (d + 1) * M ^ 3 + 70 * (c + 1) * M ^ 3 + 6 * M ^ 3 ≤
        600 * (c + d + 2) * M ^ 3 := by
      have hcoef : 500 * (d + 1) + 70 * (c + 1) + 6 ≤ 600 * (c + d + 2) := by omega
      calc 500 * (d + 1) * M ^ 3 + 70 * (c + 1) * M ^ 3 + 6 * M ^ 3
          = (500 * (d + 1) + 70 * (c + 1) + 6) * M ^ 3 := by ring
        _ ≤ (600 * (c + d + 2)) * M ^ 3 := Nat.mul_le_mul_right _ hcoef
    omega
  calc (500 * (K + 4) * (d + 1) *
          ((regs rEll + 2) ^ (d + 1) + regs rTmp1 + regs rDst + regs rTmp2 + regs rTmp3 + 4) ^ 3 +
        70 * (K + 4) * (c + 1) * ((c + 1) * regs rEll ^ d + c + 0 + 0 + 2) ^ 2) +
        6 * (K + 4) * (regs rEll ^ d + 1) ^ 2
      = (K + 4) * (500 * (d + 1) *
          ((regs rEll + 2) ^ (d + 1) + regs rTmp1 + regs rDst + regs rTmp2 + regs rTmp3 + 4) ^ 3 +
          70 * (c + 1) * ((c + 1) * regs rEll ^ d + c + 0 + 0 + 2) ^ 2 +
          6 * (regs rEll ^ d + 1) ^ 2) := by ring
    _ ≤ (K + 4) * (600 * (c + d + 2) * M ^ 3) := Nat.mul_le_mul_left _ hq
    _ = 600 * (K + 4) * (c + d + 2) * M ^ 3 := by ring

/-- Dynamic power of two `rDst := 2 ^ (regs rExp)` (`rCnt = rTmp1 = rTmp2 := 0`), preserving `rExp`. -/
def powTwoReg {K : ℕ} (rExp rDst rCnt rTmp1 rTmp2 : Fin K) : SubTM :=
  (setConst rDst 1).seq
    ((copyReg rExp rCnt rTmp1).seq
      ((clearReg rTmp2).seq
        (SubTM.whileLoop (primDecTest rCnt) (doubleReg rDst rTmp1 rTmp2))))

theorem powTwoReg_runsWithin {K : ℕ} {rExp rDst rCnt rTmp1 rTmp2 : Fin K}
    (hED : rExp ≠ rDst) (hEC : rExp ≠ rCnt) (hE1 : rExp ≠ rTmp1) (hE2 : rExp ≠ rTmp2)
    (hDC : rDst ≠ rCnt) (hD1 : rDst ≠ rTmp1) (hD2 : rDst ≠ rTmp2)
    (hC1 : rCnt ≠ rTmp1) (hC2 : rCnt ≠ rTmp2) (h12 : rTmp1 ≠ rTmp2)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (powTwoReg rExp rDst rCnt rTmp1 rTmp2).RunsWithin
      (450 * (K + 4) *
        (2 ^ (regs rExp + 1) + regs rExp + regs rDst + regs rCnt + regs rTmp1 + regs rTmp2 + 4) ^ 3)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg (updateReg (updateReg regs rDst (2 ^ regs rExp))
        rCnt 0) rTmp1 0) rTmp2 0) mem pos) := by
  have h1 := setConst_runsWithin rDst 1 regs mem pos
  let rg1 := updateReg regs rDst 1
  have h2 := copyReg_runsWithin hEC hE1 hC1 rg1 mem pos
  have h1_e : rg1 rExp = regs rExp := by dsimp only [rg1]; simp [hED]
  have h1_c : rg1 rCnt = regs rCnt := by dsimp only [rg1]; simp [Ne.symm hDC]
  have h1_t1 : rg1 rTmp1 = regs rTmp1 := by dsimp only [rg1]; simp [Ne.symm hD1]
  rw [h1_e, h1_c, h1_t1] at h2
  let rg2 := updateReg (updateReg rg1 rCnt (regs rExp)) rTmp1 0
  have h3 := clearReg_runsWithin rTmp2 rg2 mem pos
  have h2_t2 : rg2 rTmp2 = regs rTmp2 := by
    dsimp only [rg2, rg1]; simp [Ne.symm h12, Ne.symm hC2, Ne.symm hD2]
  rw [h2_t2] at h3
  let rg3 := updateReg rg2 rTmp2 0
  set P := 2 ^ (regs rExp + 1) + regs rExp + 4
  have hloop : ∀ (n : ℕ) (rg : Fin K → ℕ),
      rg rCnt = n → rg rTmp1 = 0 → rg rTmp2 = 0 →
      rg rDst * 2 ^ n = 2 ^ regs rExp → n ≤ regs rExp →
      (SubTM.whileLoop (primDecTest rCnt) (doubleReg rDst rTmp1 rTmp2)).RunsWithin
        (330 * (K + 4) * (n + 1) * P ^ 2)
        (-1) (rmTape rg mem pos) (-1)
        (rmTape (updateReg (updateReg (updateReg (updateReg rg rDst (2 ^ regs rExp))
          rCnt 0) rTmp1 0) rTmp2 0) mem pos) := by
    intro n
    induction n with
    | zero =>
      intro rg hcnt ht1 ht2 hinv _
      simp only [pow_zero, mul_one] at hinv
      have hd := primDecTest_runsWithin_zero rCnt rg mem pos hcnt
      have hw := SubTM.whileLoop_runsWithin_false (Body := doubleReg rDst rTmp1 rTmp2) hd
      have hreg : updateReg (updateReg (updateReg (updateReg rg rDst (2 ^ regs rExp))
          rCnt 0) rTmp1 0) rTmp2 0 = rg := by
        funext i
        by_cases i2 : i = rTmp2
        · subst i2; simp [updateReg, ht2]
        · by_cases i1 : i = rTmp1
          · subst i1; simp [updateReg, i2, ht1]
          · by_cases ic : i = rCnt
            · subst ic; simp [updateReg, i2, i1, hcnt]
            · by_cases id : i = rDst
              · subst id; simp [updateReg, i2, i1, ic, hinv]
              · simp [updateReg, i2, i1, ic, id]
      rw [hreg]
      refine hw.mono ?_
      have : 1 ≤ (0 + 1) * P ^ 2 := by
        simp only [zero_add, one_mul]; exact Nat.one_le_pow 2 P (by dsimp only [P]; omega)
      calc 6 * (K + 4) ≤ 330 * (K + 4) * 1 := by omega
        _ ≤ 330 * (K + 4) * ((0 + 1) * P ^ 2) := Nat.mul_le_mul_left _ this
        _ = 330 * (K + 4) * (0 + 1) * P ^ 2 := by ring
    | succ n ih =>
      intro rg hcnt ht1 ht2 hinv hn_le
      have hd := primDecTest_runsWithin_pos rCnt rg mem pos (by omega)
      rw [hcnt, Nat.add_sub_cancel] at hd
      let rga := updateReg rg rCnt n
      have hdbl := doubleReg_runsWithin hD1 hD2 h12 rga mem pos
      have ha_d : rga rDst = rg rDst := by dsimp only [rga]; simp [hDC]
      have ha_t1 : rga rTmp1 = 0 := by dsimp only [rga]; simp [Ne.symm hC1, ht1]
      have ha_t2 : rga rTmp2 = 0 := by dsimp only [rga]; simp [Ne.symm hC2, ht2]
      rw [ha_d, ha_t1, ha_t2] at hdbl
      let rgb := updateReg (updateReg (updateReg rga rDst (2 * rg rDst)) rTmp1 0) rTmp2 0
      have hinv_b : rgb rDst * 2 ^ n = 2 ^ regs rExp := by
        have hbd : rgb rDst = 2 * rg rDst := by dsimp only [rgb]; simp [hD2, hD1]
        rw [hbd, ← hinv, pow_succ]; ring
      have hrec := ih rgb
        (by dsimp only [rgb, rga]; simp [updateReg, hC2, hC1, hDC.symm])
        (by dsimp only [rgb]; simp [h12])
        (by dsimp only [rgb]; simp)
        hinv_b (by omega)
      have hreg_eq : updateReg (updateReg (updateReg (updateReg rgb rDst (2 ^ regs rExp))
          rCnt 0) rTmp1 0) rTmp2 0 =
          updateReg (updateReg (updateReg (updateReg rg rDst (2 ^ regs rExp))
          rCnt 0) rTmp1 0) rTmp2 0 := by
        funext i
        by_cases i2 : i = rTmp2
        · subst i2; simp [updateReg]
        · by_cases i1 : i = rTmp1
          · subst i1; simp [updateReg, i2]
          · by_cases ic : i = rCnt
            · subst ic; simp [updateReg, i2, i1]
            · by_cases id : i = rDst
              · subst id; simp [updateReg, i2, i1, ic]
              · simp [rgb, rga, updateReg, i2, i1, ic, id]
      rw [hreg_eq] at hrec
      refine (SubTM.whileLoop_runsWithin_step hd hdbl hrec).mono ?_
      have h2dst_le : 2 * rg rDst ≤ 2 ^ regs rExp := by
        have hp_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
        have h1 : (2 * rg rDst) * 1 ≤ (2 * rg rDst) * 2 ^ n := Nat.mul_le_mul_left _ hp_pos
        have h2 : (2 * rg rDst) * 2 ^ n = rg rDst * 2 ^ (n + 1) := by rw [pow_succ]; ring
        omega
      have hstep : 6 * (n + 2) + 320 * (2 * rg rDst + 0 + 0 + 2) ^ 2 +
          330 * (n + 1) * P ^ 2 ≤ 330 * (n + 2) * P ^ 2 := by
        have hB : (2 * rg rDst + 0 + 0 + 2) ^ 2 ≤ P ^ 2 := by
          refine Nat.pow_le_pow_left ?_ 2
          dsimp only [P]
          have : 2 ^ regs rExp ≤ 2 ^ (regs rExp + 1) := by rw [pow_succ]; omega
          omega
        have hA : n + 2 ≤ P ^ 2 := by
          have h1 : n + 2 ≤ P := by dsimp only [P]; omega
          have h2 : P ≤ P ^ 2 := by
            have : P * 1 ≤ P * P := Nat.mul_le_mul_left P (by dsimp only [P]; omega)
            have hp : P * P = P ^ 2 := by ring
            omega
          omega
        have hdist : 330 * P ^ 2 + 330 * (n + 1) * P ^ 2 = 330 * (n + 2) * P ^ 2 := by ring
        omega
      calc 6 * (K + 4) * (n + 1 + 1) + 320 * (K + 4) * (2 * rg rDst + 0 + 0 + 2) ^ 2 +
            330 * (K + 4) * (n + 1) * P ^ 2
          = (K + 4) * (6 * (n + 2) + 320 * (2 * rg rDst + 0 + 0 + 2) ^ 2 +
              330 * (n + 1) * P ^ 2) := by ring
        _ ≤ (K + 4) * (330 * (n + 2) * P ^ 2) := Nat.mul_le_mul_left _ hstep
        _ = 330 * (K + 4) * (n + 1 + 1) * P ^ 2 := by ring
  have h4 := hloop (regs rExp) rg3
    (by dsimp only [rg3, rg2]; simp [hC2, hC1])
    (by dsimp only [rg3, rg2]; simp [h12])
    (by dsimp only [rg3]; simp)
    (by
      have : rg3 rDst = 1 := by dsimp only [rg3, rg2, rg1]; simp [hD2, hD1, hDC]
      rw [this, one_mul])
    le_rfl
  have hreg_final : updateReg (updateReg (updateReg (updateReg rg3 rDst (2 ^ regs rExp))
      rCnt 0) rTmp1 0) rTmp2 0 =
      updateReg (updateReg (updateReg (updateReg regs rDst (2 ^ regs rExp))
      rCnt 0) rTmp1 0) rTmp2 0 := by
    funext i
    by_cases i2 : i = rTmp2
    · subst i2; simp [updateReg]
    · by_cases i1 : i = rTmp1
      · subst i1; simp [updateReg, i2]
      · by_cases ic : i = rCnt
        · subst ic; simp [updateReg, i2, i1]
        · by_cases id : i = rDst
          · subst id; simp [updateReg, i2, i1, ic]
          · simp [rg3, rg2, rg1, updateReg, i2, i1, ic, id]
  rw [hreg_final] at h4
  refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2 (SubTM.seq_runsWithin h3 h4))).mono ?_
  have hP_def : P = 2 ^ (regs rExp + 1) + regs rExp + 4 := rfl
  rw [hP_def]
  generalize 2 ^ (regs rExp + 1) = E
  set P' := E + regs rExp + 4
  set M := E + regs rExp + regs rDst + regs rCnt + regs rTmp1 + regs rTmp2 + 4
  have hM23 : M ^ 2 ≤ M ^ 3 := by
    have : M ^ 2 * 1 ≤ M ^ 2 * M := Nat.mul_le_mul_left (M ^ 2) (by dsimp only [M]; omega)
    have hm : M ^ 2 * M = M ^ 3 := by ring
    omega
  have hq : 6 * ((regs rDst + 1) ^ 2 + (1 + 1) ^ 2) +
      (66 * (regs rExp + regs rCnt + regs rTmp1 + 2) ^ 2 +
       (6 * (regs rTmp2 + 1) ^ 2 + 330 * (regs rExp + 1) * P' ^ 2)) ≤ 450 * M ^ 3 := by
    have hA : (regs rDst + 1) ^ 2 ≤ M ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM23
    have hA2 : (1 + 1) ^ 2 ≤ M ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM23
    have hB : (regs rExp + regs rCnt + regs rTmp1 + 2) ^ 2 ≤ M ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM23
    have hC : (regs rTmp2 + 1) ^ 2 ≤ M ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM23
    have hD : 330 * (regs rExp + 1) * P' ^ 2 ≤ 330 * M ^ 3 := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left 330 ?_
      have h1 : regs rExp + 1 ≤ M := by dsimp only [M]; omega
      have h2 : P' ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [P', M]; omega) 2
      have h3 : (regs rExp + 1) * P' ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul h1 h2
      have hm : M * M ^ 2 = M ^ 3 := by ring
      omega
    omega
  calc 6 * (K + 4) * ((regs rDst + 1) ^ 2 + (1 + 1) ^ 2) +
        (66 * (K + 4) * (regs rExp + regs rCnt + regs rTmp1 + 2) ^ 2 +
         (6 * (K + 4) * (regs rTmp2 + 1) ^ 2 + 330 * (K + 4) * (regs rExp + 1) * P' ^ 2))
      = (K + 4) * (6 * ((regs rDst + 1) ^ 2 + (1 + 1) ^ 2) +
          (66 * (regs rExp + regs rCnt + regs rTmp1 + 2) ^ 2 +
           (6 * (regs rTmp2 + 1) ^ 2 + 330 * (regs rExp + 1) * P' ^ 2))) := by ring
    _ ≤ (K + 4) * (450 * M ^ 3) := Nat.mul_le_mul_left _ hq
    _ = 450 * (K + 4) * M ^ 3 := by ring

/-- Dynamic power `rDst := (regs rBase) ^ (regs rExp)` (`rCnt = rTmp1 = rTmp2 = rTmp3 := 0`),
preserving `rBase` and `rExp` (even if `rBase = rExp`!). -/
def powDynReg {K : ℕ} (rBase rExp rDst rCnt rTmp1 rTmp2 rTmp3 : Fin K) : SubTM :=
  (setConst rDst 1).seq
    ((copyReg rExp rCnt rTmp1).seq
      ((clearReg rTmp2).seq
        ((clearReg rTmp3).seq
          (SubTM.whileLoop (primDecTest rCnt)
            ((copyReg rDst rTmp1 rTmp2).seq
              ((mulReg rTmp1 rBase rDst rTmp2 rTmp3).seq (clearReg rTmp1)))))))

private theorem powDynLoop_runsWithin {K : ℕ} {rBase rDst rCnt rTmp1 rTmp2 rTmp3 : Fin K}
    (hBD : rBase ≠ rDst) (hBC : rBase ≠ rCnt)
    (hB1 : rBase ≠ rTmp1) (hB2 : rBase ≠ rTmp2) (hB3 : rBase ≠ rTmp3)
    (hDC : rDst ≠ rCnt) (hD1 : rDst ≠ rTmp1) (hD2 : rDst ≠ rTmp2) (hD3 : rDst ≠ rTmp3)
    (hC1 : rCnt ≠ rTmp1) (hC2 : rCnt ≠ rTmp2) (hC3 : rCnt ≠ rTmp3)
    (h12 : rTmp1 ≠ rTmp2) (h13 : rTmp1 ≠ rTmp3) (h23 : rTmp2 ≠ rTmp3)
    (bVal eVal : ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    let P := (bVal + 2) ^ (eVal + 2) + eVal + 4
    ∀ (n : ℕ) (rg : Fin K → ℕ),
      rg rCnt = n → rg rBase = bVal →
      rg rTmp1 = 0 → rg rTmp2 = 0 → rg rTmp3 = 0 →
      rg rDst = bVal ^ (eVal - n) → n ≤ eVal →
      (SubTM.whileLoop (primDecTest rCnt)
        ((copyReg rDst rTmp1 rTmp2).seq
          ((mulReg rTmp1 rBase rDst rTmp2 rTmp3).seq (clearReg rTmp1)))).RunsWithin
        (300 * (K + 4) * (n + 1) * P ^ 3)
        (-1) (rmTape rg mem pos) (-1)
        (rmTape (updateReg (updateReg (updateReg (updateReg (updateReg rg
          rDst (bVal ^ eVal)) rCnt 0) rTmp1 0) rTmp2 0) rTmp3 0) mem pos) := by
  intro P n
  induction n with
  | zero =>
    intro rg hcnt _ ht1 ht2 ht3 hdst _
    rw [Nat.sub_zero] at hdst
    have hd := primDecTest_runsWithin_zero rCnt rg mem pos hcnt
    have hw := SubTM.whileLoop_runsWithin_false
      (Body := (copyReg rDst rTmp1 rTmp2).seq
        ((mulReg rTmp1 rBase rDst rTmp2 rTmp3).seq (clearReg rTmp1))) hd
    have hreg : updateReg (updateReg (updateReg (updateReg (updateReg rg
        rDst (bVal ^ eVal)) rCnt 0) rTmp1 0) rTmp2 0) rTmp3 0 = rg := by
      funext i
      by_cases i3 : i = rTmp3
      · subst i3; simp [updateReg, ht3]
      · by_cases i2 : i = rTmp2
        · subst i2; simp [updateReg, i3, ht2]
        · by_cases i1 : i = rTmp1
          · subst i1; simp [updateReg, i3, i2, ht1]
          · by_cases ic : i = rCnt
            · subst ic; simp [updateReg, i3, i2, i1, hcnt]
            · by_cases id : i = rDst
              · subst id; simp [updateReg, i3, i2, i1, ic, hdst]
              · simp [updateReg, i3, i2, i1, ic, id]
    rw [hreg]
    refine hw.mono ?_
    have : 1 ≤ (0 + 1) * P ^ 3 := by
      simp only [zero_add, one_mul]; exact Nat.one_le_pow 3 P (by dsimp only [P]; omega)
    calc 6 * (K + 4) ≤ 300 * (K + 4) * 1 := by omega
      _ ≤ 300 * (K + 4) * ((0 + 1) * P ^ 3) := Nat.mul_le_mul_left _ this
      _ = 300 * (K + 4) * (0 + 1) * P ^ 3 := by generalize P ^ 3 = Q; ring
  | succ n ih =>
    intro rg hcnt hb ht1 ht2 ht3 hdst hn_le
    set k := eVal - (n + 1)
    have hsub_n : eVal - n = k + 1 := by dsimp only [k]; omega
    have hd := primDecTest_runsWithin_pos rCnt rg mem pos (by omega)
    rw [hcnt, Nat.add_sub_cancel] at hd
    let rga := updateReg rg rCnt n
    have hcp := copyReg_runsWithin hD1 hD2 h12 rga mem pos
    have ha_d : rga rDst = bVal ^ k := by dsimp only [rga]; simp [hDC, hdst]
    have ha_t1 : rga rTmp1 = 0 := by dsimp only [rga]; simp [updateReg, hC1.symm, ht1]
    have ha_t2 : rga rTmp2 = 0 := by dsimp only [rga]; simp [updateReg, hC2.symm, ht2]
    rw [ha_d, ha_t1, ha_t2] at hcp
    let rgb := updateReg (updateReg rga rTmp1 (bVal ^ k)) rTmp2 0
    have hmul := mulReg_runsWithin (Ne.symm hD1) h12 h13 hBD hB2 hB3 hD2 hD3 h23 rgb mem pos
    have hb_t1 : rgb rTmp1 = bVal ^ k := by dsimp only [rgb]; simp [h12]
    have hb_b : rgb rBase = bVal := by dsimp only [rgb, rga]; simp [updateReg, hB2, hB1, hBC, hb]
    have hb_d : rgb rDst = bVal ^ k := by dsimp only [rgb]; simp [updateReg, hD2, hD1, ha_d]
    have hb_t2 : rgb rTmp2 = 0 := by dsimp only [rgb]; simp
    have hb_t3 : rgb rTmp3 = 0 := by
      dsimp only [rgb, rga]; simp [updateReg, h23.symm, h13.symm, hC3.symm, ht3]
    rw [hb_t1, hb_b, hb_d, hb_t2, hb_t3] at hmul
    let rgc := updateReg (updateReg (updateReg rgb rDst (bVal ^ k * bVal))
      rTmp2 0) rTmp3 0
    have hclr := clearReg_runsWithin rTmp1 rgc mem pos
    have hc_t1 : rgc rTmp1 = bVal ^ k := by
      dsimp only [rgc, rgb]; simp [updateReg, h13, h12, hD1.symm]
    rw [hc_t1] at hclr
    let rgd := updateReg rgc rTmp1 0
    have hrec := ih rgd
      (by dsimp only [rgd, rgc, rgb, rga]; simp [updateReg, hC1, hC3, hC2, hDC.symm])
      (by dsimp only [rgd, rgc, rgb, rga]; simp [updateReg, hB1, hB3, hB2, hBD, hBC, hb])
      (by dsimp only [rgd]; simp)
      (by dsimp only [rgd, rgc]; simp [updateReg, h12.symm, h23])
      (by dsimp only [rgd, rgc]; simp [updateReg, h13.symm])
      (by rw [hsub_n, pow_succ]; dsimp only [rgd, rgc]; simp [updateReg, hD1, hD3, hD2])
      (by omega)
    have hreg_eq : updateReg (updateReg (updateReg (updateReg (updateReg rgd
        rDst (bVal ^ eVal)) rCnt 0) rTmp1 0) rTmp2 0) rTmp3 0 =
        updateReg (updateReg (updateReg (updateReg (updateReg rg
        rDst (bVal ^ eVal)) rCnt 0) rTmp1 0) rTmp2 0) rTmp3 0 := by
      funext i
      by_cases i3 : i = rTmp3
      · subst i3; simp [updateReg]
      · by_cases i2 : i = rTmp2
        · subst i2; simp [updateReg, i3]
        · by_cases i1 : i = rTmp1
          · subst i1; simp [updateReg, i3, i2]
          · by_cases ic : i = rCnt
            · subst ic; simp [updateReg, i3, i2, i1]
            · by_cases id : i = rDst
              · subst id; simp [updateReg, i3, i2, i1, ic]
              · simp [rgd, rgc, rgb, rga, updateReg, i3, i2, i1, ic, id]
    rw [hreg_eq] at hrec
    have hbody := SubTM.seq_runsWithin hcp (SubTM.seq_runsWithin hmul hclr)
    refine (SubTM.whileLoop_runsWithin_step hd hbody hrec).mono ?_
    have hbk_le : bVal ^ k + 1 ≤ (bVal + 2) ^ (k + 1) := by
      have h1 : bVal ^ k ≤ (bVal + 2) ^ k := Nat.pow_le_pow_left (by omega) k
      have h2 : 1 ≤ (bVal + 2) ^ k := Nat.one_le_pow k _ (by omega)
      have h3 : (bVal + 2) ^ (k + 1) =
          (bVal + 2) ^ k * bVal + 2 * (bVal + 2) ^ k := by rw [pow_succ]; ring
      omega
    have hprod_le : (bVal ^ k + 1) * (bVal + 1) + bVal ^ k + 0 + 0 + 2 ≤ P := by
      have h1 : (bVal ^ k + 1) * (bVal + 2) =
          (bVal ^ k + 1) * (bVal + 1) + bVal ^ k + 1 := by ring
      have h2 : (bVal ^ k + 1) * (bVal + 2) ≤ (bVal + 2) ^ (k + 2) := by
        rw [pow_succ (bVal + 2) (k + 1)]
        exact Nat.mul_le_mul_right _ hbk_le
      have h3 : (bVal + 2) ^ (k + 2) ≤ (bVal + 2) ^ (eVal + 2) :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [k]; omega)
      dsimp only [P]; omega
    have hP23 : P ^ 2 ≤ P ^ 3 := by
      have : P ^ 2 * 1 ≤ P ^ 2 * P := Nat.mul_le_mul_left (P ^ 2) (by dsimp only [P]; omega)
      have hp : P ^ 2 * P = P ^ 3 := by generalize P = X; ring
      omega
    have hstep : (K + 4) * (6 * (n + 2) +
        (66 * (bVal ^ k + 0 + 0 + 2) ^ 2 +
         (200 * ((bVal ^ k + 1) * (bVal + 1) + bVal ^ k + 0 + 0 + 2) ^ 3 +
          6 * (bVal ^ k + 1) ^ 2)) +
        300 * (n + 1) * P ^ 3) ≤ (K + 4) * (300 * (n + 2) * P ^ 3) := by
      refine Nat.mul_le_mul_left _ ?_
      have hA : n + 2 ≤ P ^ 3 := by
        have hp1 : n + 2 ≤ P := by dsimp only [P]; omega
        have hp2 : P ≤ P ^ 2 := by
          have : P * 1 ≤ P * P := Nat.mul_le_mul_left P (by dsimp only [P]; omega)
          have hp : P * P = P ^ 2 := by rw [sq]
          omega
        omega
      have hB : (bVal ^ k + 0 + 0 + 2) ^ 2 ≤ P ^ 3 :=
        le_trans (Nat.pow_le_pow_left (by omega) 2) hP23
      have hC : ((bVal ^ k + 1) * (bVal + 1) + bVal ^ k + 0 + 0 + 2) ^ 3 ≤
          P ^ 3 := Nat.pow_le_pow_left hprod_le 3
      have hD : (bVal ^ k + 1) ^ 2 ≤ P ^ 3 :=
        le_trans (Nat.pow_le_pow_left (by omega) 2) hP23
      have hdist : 300 * P ^ 3 + 300 * (n + 1) * P ^ 3 = 300 * (n + 2) * P ^ 3 := by
        generalize P ^ 3 = Q; ring
      omega
    have hL : 6 * (K + 4) * (n + 1 + 1) +
        (66 * (K + 4) * (bVal ^ k + 0 + 0 + 2) ^ 2 +
         (200 * (K + 4) *
           ((bVal ^ k + 1) * (bVal + 1) + bVal ^ k + 0 + 0 + 2) ^ 3 +
          6 * (K + 4) * (bVal ^ k + 1) ^ 2)) +
        300 * (K + 4) * (n + 1) * P ^ 3 =
        (K + 4) * (6 * (n + 2) +
          (66 * (bVal ^ k + 0 + 0 + 2) ^ 2 +
           (200 * ((bVal ^ k + 1) * (bVal + 1) + bVal ^ k + 0 + 0 + 2) ^ 3 +
            6 * (bVal ^ k + 1) ^ 2)) +
          300 * (n + 1) * P ^ 3) := by
      generalize P ^ 3 = Q
      generalize ((bVal ^ k + 1) * (bVal + 1) + bVal ^ k + 0 + 0 + 2) ^ 3 = R
      ring
    have hR : (K + 4) * (300 * (n + 2) * P ^ 3) = 300 * (K + 4) * (n + 1 + 1) * P ^ 3 := by
      generalize P ^ 3 = Q; ring
    omega

theorem powDynReg_runsWithin {K : ℕ} {rBase rExp rDst rCnt rTmp1 rTmp2 rTmp3 : Fin K}
    (hBD : rBase ≠ rDst) (hBC : rBase ≠ rCnt)
    (hB1 : rBase ≠ rTmp1) (hB2 : rBase ≠ rTmp2) (hB3 : rBase ≠ rTmp3)
    (hED : rExp ≠ rDst) (hEC : rExp ≠ rCnt) (hE1 : rExp ≠ rTmp1)
    (hDC : rDst ≠ rCnt) (hD1 : rDst ≠ rTmp1) (hD2 : rDst ≠ rTmp2) (hD3 : rDst ≠ rTmp3)
    (hC1 : rCnt ≠ rTmp1) (hC2 : rCnt ≠ rTmp2) (hC3 : rCnt ≠ rTmp3)
    (h12 : rTmp1 ≠ rTmp2) (h13 : rTmp1 ≠ rTmp3) (h23 : rTmp2 ≠ rTmp3)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (powDynReg rBase rExp rDst rCnt rTmp1 rTmp2 rTmp3).RunsWithin
      (500 * (K + 4) *
        ((regs rBase + 2) ^ (regs rExp + 2) + regs rExp + regs rDst + regs rCnt +
          regs rTmp1 + regs rTmp2 + regs rTmp3 + 4) ^ 4)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg (updateReg (updateReg (updateReg regs
        rDst (regs rBase ^ regs rExp)) rCnt 0) rTmp1 0) rTmp2 0) rTmp3 0) mem pos) := by
  have h1 := setConst_runsWithin rDst 1 regs mem pos
  let rg1 := updateReg regs rDst 1
  have h2 := copyReg_runsWithin hEC hE1 hC1 rg1 mem pos
  have h1_e : rg1 rExp = regs rExp := by dsimp only [rg1]; simp [hED]
  have h1_c : rg1 rCnt = regs rCnt := by dsimp only [rg1]; simp [Ne.symm hDC]
  have h1_t1 : rg1 rTmp1 = regs rTmp1 := by dsimp only [rg1]; simp [Ne.symm hD1]
  rw [h1_e, h1_c, h1_t1] at h2
  let rg2 := updateReg (updateReg rg1 rCnt (regs rExp)) rTmp1 0
  have h3 := clearReg_runsWithin rTmp2 rg2 mem pos
  have h2_t2 : rg2 rTmp2 = regs rTmp2 := by
    dsimp only [rg2, rg1]; simp [updateReg, h12.symm, hC2.symm, hD2.symm]
  rw [h2_t2] at h3
  let rg3 := updateReg rg2 rTmp2 0
  have h4 := clearReg_runsWithin rTmp3 rg3 mem pos
  have h3_t3 : rg3 rTmp3 = regs rTmp3 := by
    dsimp only [rg3, rg2, rg1]; simp [updateReg, h23.symm, h13.symm, hC3.symm, hD3.symm]
  rw [h3_t3] at h4
  let rg4 := updateReg rg3 rTmp3 0
  have h5 := powDynLoop_runsWithin hBD hBC hB1 hB2 hB3 hDC hD1 hD2 hD3 hC1 hC2 hC3 h12 h13 h23
    (regs rBase) (regs rExp) mem pos (regs rExp) rg4
    (by dsimp only [rg4, rg3, rg2]; simp [updateReg, hC3, hC2, hC1])
    (by dsimp only [rg4, rg3, rg2, rg1]; simp [updateReg, hB3, hB2, hB1, hBC, hBD])
    (by dsimp only [rg4, rg3, rg2]; simp [updateReg, h13, h12])
    (by dsimp only [rg4, rg3]; simp [updateReg, h23])
    (by dsimp only [rg4]; simp)
    (by rw [Nat.sub_self, pow_zero]; dsimp only [rg4, rg3, rg2, rg1]; simp [updateReg, hD3, hD2, hD1, hDC])
    le_rfl
  have hreg_final : updateReg (updateReg (updateReg (updateReg (updateReg rg4
      rDst (regs rBase ^ regs rExp)) rCnt 0) rTmp1 0) rTmp2 0) rTmp3 0 =
      updateReg (updateReg (updateReg (updateReg (updateReg regs
      rDst (regs rBase ^ regs rExp)) rCnt 0) rTmp1 0) rTmp2 0) rTmp3 0 := by
    funext i
    by_cases i3 : i = rTmp3
    · subst i3; simp [updateReg]
    · by_cases i2 : i = rTmp2
      · subst i2; simp [updateReg, i3]
      · by_cases i1 : i = rTmp1
        · subst i1; simp [updateReg, i3, i2]
        · by_cases ic : i = rCnt
          · subst ic; simp [updateReg, i3, i2, i1]
          · by_cases id : i = rDst
            · subst id; simp [updateReg, i3, i2, i1, ic]
            · simp [rg4, rg3, rg2, rg1, updateReg, i3, i2, i1, ic, id]
  rw [hreg_final] at h5
  refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2
    (SubTM.seq_runsWithin h3 (SubTM.seq_runsWithin h4 h5)))).mono ?_
  set E := (regs rBase + 2) ^ (regs rExp + 2)
  set P := E + regs rExp + 4
  set M := E + regs rExp + regs rDst + regs rCnt +
    regs rTmp1 + regs rTmp2 + regs rTmp3 + 4
  have hM24 : M ^ 2 ≤ M ^ 4 := by
    have h1 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (by dsimp only [M]; omega)
    have h2 : M ^ 2 * 1 ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_left (M ^ 2) h1
    have hm : M ^ 2 * M ^ 2 = M ^ 4 := by generalize M = X; ring
    omega
  have hq : 6 * ((regs rDst + 1) ^ 2 + (1 + 1) ^ 2) +
      (66 * (regs rExp + regs rCnt + regs rTmp1 + 2) ^ 2 +
       (6 * (regs rTmp2 + 1) ^ 2 +
        (6 * (regs rTmp3 + 1) ^ 2 + 300 * (regs rExp + 1) * P ^ 3))) ≤ 500 * M ^ 4 := by
    have hA : (regs rDst + 1) ^ 2 ≤ M ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM24
    have hA2 : (1 + 1) ^ 2 ≤ M ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM24
    have hB : (regs rExp + regs rCnt + regs rTmp1 + 2) ^ 2 ≤ M ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM24
    have hC : (regs rTmp2 + 1) ^ 2 ≤ M ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM24
    have hD : (regs rTmp3 + 1) ^ 2 ≤ M ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM24
    have hE : 300 * (regs rExp + 1) * P ^ 3 ≤ 300 * M ^ 4 := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left 300 ?_
      have h1 : regs rExp + 1 ≤ M := by dsimp only [M]; omega
      have h2 : P ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left (by dsimp only [P, M]; omega) 3
      have h3 : (regs rExp + 1) * P ^ 3 ≤ M * M ^ 3 := Nat.mul_le_mul h1 h2
      have hm : M * M ^ 3 = M ^ 4 := by generalize M = X; ring
      omega
    omega
  have hmulK := Nat.mul_le_mul_left (K + 4) hq
  have hL : 6 * (K + 4) * ((regs rDst + 1) ^ 2 + (1 + 1) ^ 2) +
      (66 * (K + 4) * (regs rExp + regs rCnt + regs rTmp1 + 2) ^ 2 +
       (6 * (K + 4) * (regs rTmp2 + 1) ^ 2 +
        (6 * (K + 4) * (regs rTmp3 + 1) ^ 2 + 300 * (K + 4) * (regs rExp + 1) * P ^ 3))) =
      (K + 4) * (6 * ((regs rDst + 1) ^ 2 + (1 + 1) ^ 2) +
        (66 * (regs rExp + regs rCnt + regs rTmp1 + 2) ^ 2 +
         (6 * (regs rTmp2 + 1) ^ 2 +
          (6 * (regs rTmp3 + 1) ^ 2 + 300 * (regs rExp + 1) * P ^ 3)))) := by
    generalize P ^ 3 = Q; ring
  have hR : (K + 4) * (500 * M ^ 4) = 500 * (K + 4) * M ^ 4 := by
    generalize M ^ 4 = Q; ring
  omega

/-- Functional specification of copying `len` bits from `pos[inOff + i]` into `mem[memOff + i]`. -/
def sliceCopyMem (mem : ℕ → Bool) (pos : ℕ → Bool) (inOff memOff len : ℕ) : ℕ → Bool :=
  fun a => if memOff ≤ a ∧ a < memOff + len then pos (inOff + (a - memOff)) else mem a

theorem sliceCopyMem_zero (mem : ℕ → Bool) (pos : ℕ → Bool) (inOff memOff : ℕ) :
    sliceCopyMem mem pos inOff memOff 0 = mem := by
  funext a; unfold sliceCopyMem
  have h : ¬ (memOff ≤ a ∧ a < memOff + 0) := by omega
  rw [ite_eq_right h]

theorem sliceCopyMem_step (mem : ℕ → Bool) (pos : ℕ → Bool) (inOff memOff c : ℕ) :
    sliceCopyMem (updateMem mem memOff (pos inOff)) pos (inOff + 1) (memOff + 1) c =
      sliceCopyMem mem pos inOff memOff (c + 1) := by
  funext a
  unfold sliceCopyMem updateMem
  by_cases ha : a = memOff
  · subst a
    have h1 : ¬ (memOff + 1 ≤ memOff ∧ memOff < memOff + 1 + c) := by omega
    have h2 : memOff ≤ memOff ∧ memOff < memOff + (c + 1) := by omega
    rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left h2, Nat.sub_self, add_zero]
  · by_cases hin : memOff + 1 ≤ a ∧ a < memOff + 1 + c
    · have hin2 : memOff ≤ a ∧ a < memOff + (c + 1) := by omega
      rw [ite_eq_left hin, ite_eq_left hin2]
      congr 1; omega
    · have hout2 : ¬ (memOff ≤ a ∧ a < memOff + (c + 1)) := by omega
      rw [ite_eq_right hin, ite_eq_right ha, ite_eq_right hout2]

theorem sliceCopyMem_inside (mem : ℕ → Bool) (pos : ℕ → Bool)
    (inOff memOff len i : ℕ) (hi : i < len) :
    sliceCopyMem mem pos inOff memOff len (memOff + i) = pos (inOff + i) := by
  unfold sliceCopyMem
  have h : memOff ≤ memOff + i ∧ memOff + i < memOff + len := by omega
  rw [ite_eq_left h, Nat.add_sub_cancel_left]

theorem sliceCopyMem_outside (mem : ℕ → Bool) (pos : ℕ → Bool)
    (inOff memOff len a : ℕ) (hout : a < memOff ∨ memOff + len ≤ a) :
    sliceCopyMem mem pos inOff memOff len a = mem a := by
  unfold sliceCopyMem
  have h : ¬ (memOff ≤ a ∧ a < memOff + len) := by omega
  rw [ite_eq_right h]

/-- Copy `regs rLen` bits from positive input tape `pos[regs rInOff + i]` into
`mem[regs rMemOff + i]` (`0 ≤ i < regs rLen`), zeroing `rCnt, rInCur, rMemCur, rTmp`
and preserving `rInOff, rMemOff, rLen` and the positive tape `pos`! -/
def copyInputSliceToMem {K : ℕ}
    (rInOff rMemOff rLen rCnt rInCur rMemCur rTmp : Fin K) : SubTM :=
  (copyReg rInOff rInCur rTmp).seq
    ((copyReg rMemOff rMemCur rTmp).seq
      ((copyReg rLen rCnt rTmp).seq
        ((SubTM.whileLoop (primDecTest rCnt)
          ((SubTM.ite (primTestInput rInCur)
              (primSetMem rMemCur true)
              (primSetMem rMemCur false)).seq
            ((primInc rInCur).seq (primInc rMemCur)))).seq
          ((clearReg rInCur).seq (clearReg rMemCur)))))

theorem copyInputSliceToMem_runsWithin {K : ℕ}
    {rInOff rMemOff rLen rCnt rInCur rMemCur rTmp : Fin K}
    (hI_IC : rInOff ≠ rInCur) (hI_T : rInOff ≠ rTmp)
    (hM_IC : rMemOff ≠ rInCur) (hM_MC : rMemOff ≠ rMemCur) (hM_T : rMemOff ≠ rTmp)
    (hL_C : rLen ≠ rCnt) (hL_IC : rLen ≠ rInCur) (hL_MC : rLen ≠ rMemCur) (hL_T : rLen ≠ rTmp)
    (hC_IC : rCnt ≠ rInCur) (hC_MC : rCnt ≠ rMemCur) (hC_T : rCnt ≠ rTmp)
    (hIC_MC : rInCur ≠ rMemCur) (hIC_T : rInCur ≠ rTmp) (hMC_T : rMemCur ≠ rTmp)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (copyInputSliceToMem rInOff rMemOff rLen rCnt rInCur rMemCur rTmp).RunsWithin
      (300 * (K + 4) *
        (regs rInOff + regs rMemOff + regs rLen + regs rCnt +
          regs rInCur + regs rMemCur + regs rTmp + 4) ^ 3)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape
        (updateReg (updateReg (updateReg (updateReg regs rCnt 0) rInCur 0) rMemCur 0) rTmp 0)
        (sliceCopyMem mem pos (regs rInOff) (regs rMemOff) (regs rLen))
        pos) := by
  have h1 := copyReg_runsWithin hI_IC hI_T hIC_T regs mem pos
  let rg1 := updateReg (updateReg regs rInCur (regs rInOff)) rTmp 0
  have h2 := copyReg_runsWithin hM_MC hM_T hMC_T rg1 mem pos
  have h1_m : rg1 rMemOff = regs rMemOff := by dsimp only [rg1]; simp [hM_T, hM_IC]
  have h1_mc : rg1 rMemCur = regs rMemCur := by dsimp only [rg1]; simp [hMC_T, Ne.symm hIC_MC]
  have h1_t : rg1 rTmp = 0 := by dsimp only [rg1]; simp
  rw [h1_m, h1_mc, h1_t] at h2
  let rg2 := updateReg (updateReg rg1 rMemCur (regs rMemOff)) rTmp 0
  have h3 := copyReg_runsWithin hL_C hL_T hC_T rg2 mem pos
  have h2_l : rg2 rLen = regs rLen := by dsimp only [rg2, rg1]; simp [hL_T, hL_MC, hL_IC]
  have h2_c : rg2 rCnt = regs rCnt := by dsimp only [rg2, rg1]; simp [hC_T, hC_MC, hC_IC]
  have h2_t : rg2 rTmp = 0 := by dsimp only [rg2]; simp
  rw [h2_l, h2_c, h2_t] at h3
  let rg3 := updateReg (updateReg rg2 rCnt (regs rLen)) rTmp 0
  set P := regs rInOff + regs rMemOff + regs rLen + 4
  have hloop : ∀ (c : ℕ) (rg : Fin K → ℕ) (mm : ℕ → Bool),
      rg rCnt = c → c ≤ regs rLen →
      rg rInCur + c = regs rInOff + regs rLen →
      rg rMemCur + c = regs rMemOff + regs rLen →
      (SubTM.whileLoop (primDecTest rCnt)
        ((SubTM.ite (primTestInput rInCur)
            (primSetMem rMemCur true)
            (primSetMem rMemCur false)).seq
          ((primInc rInCur).seq (primInc rMemCur)))).RunsWithin
        (60 * (K + 4) * (c + 1) * P ^ 2)
        (-1) (rmTape rg mm pos) (-1)
        (rmTape
          (updateReg (updateReg (updateReg rg rCnt 0)
            rInCur (regs rInOff + regs rLen)) rMemCur (regs rMemOff + regs rLen))
          (sliceCopyMem mm pos (rg rInCur) (rg rMemCur) c)
          pos) := by
    intro c
    induction c with
    | zero =>
      intro rg mm hcnt _ hic hmc
      simp only [add_zero] at hic hmc
      rw [sliceCopyMem_zero]
      have hd := primDecTest_runsWithin_zero rCnt rg mm pos hcnt
      have hw := SubTM.whileLoop_runsWithin_false
        (Body := (SubTM.ite (primTestInput rInCur)
            (primSetMem rMemCur true)
            (primSetMem rMemCur false)).seq
          ((primInc rInCur).seq (primInc rMemCur))) hd
      have hreg : updateReg (updateReg (updateReg rg rCnt 0)
          rInCur (regs rInOff + regs rLen)) rMemCur (regs rMemOff + regs rLen) = rg := by
        funext i
        by_cases imc : i = rMemCur
        · subst imc; simp [updateReg, hmc]
        · by_cases iic : i = rInCur
          · subst iic; simp [updateReg, imc, hic]
          · by_cases ic : i = rCnt
            · subst ic; simp [updateReg, imc, iic, hcnt]
            · simp [updateReg, imc, iic, ic]
      rw [hreg]
      refine hw.mono ?_
      have : 1 ≤ (0 + 1) * P ^ 2 := by
        simp only [zero_add, one_mul]; exact Nat.one_le_pow 2 P (by dsimp only [P]; omega)
      calc 6 * (K + 4) ≤ 60 * (K + 4) * 1 := by omega
        _ ≤ 60 * (K + 4) * ((0 + 1) * P ^ 2) := Nat.mul_le_mul_left _ this
        _ = 60 * (K + 4) * (0 + 1) * P ^ 2 := by ring
    | succ c ih =>
      intro rg mm hcnt hc_le hic hmc
      have hd := primDecTest_runsWithin_pos rCnt rg mm pos (by omega)
      rw [hcnt, Nat.add_sub_cancel] at hd
      let rga := updateReg rg rCnt c
      have ha_ic : rga rInCur = rg rInCur := by dsimp only [rga]; simp [Ne.symm hC_IC]
      have ha_mc : rga rMemCur = rg rMemCur := by dsimp only [rga]; simp [Ne.symm hC_MC]
      have htest := primTestInput_runsWithin rInCur rga mm pos
      rw [ha_ic] at htest
      have hwrite : (SubTM.ite (primTestInput rInCur)
          (primSetMem rMemCur true) (primSetMem rMemCur false)).RunsWithin
          (36 * (K + 4) * (rg rInCur + 2) ^ 2 + 6 * (K + 4) * (rg rMemCur + 1))
          (-1) (rmTape rga mm pos) (-1)
          (rmTape rga (updateMem mm (rg rMemCur) (pos (rg rInCur))) pos) := by
        cases hbit : pos (rg rInCur)
        · rw [hbit] at htest
          have hset := primSetMem_runsWithin rMemCur false rga mm pos
          rw [ha_mc] at hset
          exact SubTM.ite_runsWithin_false htest hset
        · rw [hbit] at htest
          have hset := primSetMem_runsWithin rMemCur true rga mm pos
          rw [ha_mc] at hset
          exact SubTM.ite_runsWithin_true htest hset
      let mm1 := updateMem mm (rg rMemCur) (pos (rg rInCur))
      have hinc1 := primInc_runsWithin rInCur rga mm1 pos
      rw [ha_ic] at hinc1
      let rgb := updateReg rga rInCur (rg rInCur + 1)
      have hb_mc : rgb rMemCur = rg rMemCur := by dsimp only [rgb]; simp [Ne.symm hIC_MC, ha_mc]
      have hinc2 := primInc_runsWithin rMemCur rgb mm1 pos
      rw [hb_mc] at hinc2
      let rgc := updateReg rgb rMemCur (rg rMemCur + 1)
      have hbody := SubTM.seq_runsWithin hwrite (SubTM.seq_runsWithin hinc1 hinc2)
      have hrec := ih rgc mm1
        (by dsimp only [rgc, rgb, rga]; simp [hC_MC, hC_IC])
        (by omega)
        (by dsimp only [rgc, rgb]; simp [hIC_MC]; omega)
        (by dsimp only [rgc]; simp; omega)
      have hc_ic : rgc rInCur = rg rInCur + 1 := by dsimp only [rgc, rgb]; simp [hIC_MC]
      have hc_mc : rgc rMemCur = rg rMemCur + 1 := by dsimp only [rgc]; simp
      rw [hc_ic, hc_mc, sliceCopyMem_step] at hrec
      have hreg_eq : updateReg (updateReg (updateReg rgc rCnt 0)
          rInCur (regs rInOff + regs rLen)) rMemCur (regs rMemOff + regs rLen) =
          updateReg (updateReg (updateReg rg rCnt 0)
          rInCur (regs rInOff + regs rLen)) rMemCur (regs rMemOff + regs rLen) := by
        funext i
        by_cases imc : i = rMemCur
        · subst imc; simp [updateReg]
        · by_cases iic : i = rInCur
          · subst iic; simp [updateReg, imc]
          · by_cases ic : i = rCnt
            · subst ic; simp [updateReg, imc, iic]
            · simp [rgc, rgb, rga, updateReg, imc, iic, ic]
      rw [hreg_eq] at hrec
      refine (SubTM.whileLoop_runsWithin_step hd hbody hrec).mono ?_
      have hstep : 6 * (c + 2) +
          ((36 * (rg rInCur + 2) ^ 2 + 6 * (rg rMemCur + 1)) +
           (6 * (rg rInCur + 1) + 6 * (rg rMemCur + 1))) +
          60 * (c + 1) * P ^ 2 ≤ 60 * (c + 2) * P ^ 2 := by
        have hP2 : P ≤ P ^ 2 := by
          have : P * 1 ≤ P * P := Nat.mul_le_mul_left P (by dsimp only [P]; omega)
          have hp : P * P = P ^ 2 := by ring
          omega
        have hA : c + 2 ≤ P ^ 2 := le_trans (by dsimp only [P]; omega) hP2
        have hB : (rg rInCur + 2) ^ 2 ≤ P ^ 2 :=
          Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
        have hC : rg rMemCur + 1 ≤ P ^ 2 := le_trans (by dsimp only [P]; omega) hP2
        have hD : rg rInCur + 1 ≤ P ^ 2 := le_trans (by dsimp only [P]; omega) hP2
        have hdist : 60 * P ^ 2 + 60 * (c + 1) * P ^ 2 = 60 * (c + 2) * P ^ 2 := by ring
        omega
      calc 6 * (K + 4) * (c + 1 + 1) +
            ((36 * (K + 4) * (rg rInCur + 2) ^ 2 + 6 * (K + 4) * (rg rMemCur + 1)) +
             (6 * (K + 4) * (rg rInCur + 1) + 6 * (K + 4) * (rg rMemCur + 1))) +
            60 * (K + 4) * (c + 1) * P ^ 2
          = (K + 4) * (6 * (c + 2) +
              ((36 * (rg rInCur + 2) ^ 2 + 6 * (rg rMemCur + 1)) +
               (6 * (rg rInCur + 1) + 6 * (rg rMemCur + 1))) +
              60 * (c + 1) * P ^ 2) := by ring
        _ ≤ (K + 4) * (60 * (c + 2) * P ^ 2) := Nat.mul_le_mul_left _ hstep
        _ = 60 * (K + 4) * (c + 1 + 1) * P ^ 2 := by ring
  have h3_ic : rg3 rInCur = regs rInOff := by
    dsimp only [rg3, rg2, rg1]; simp [updateReg, hIC_T, hC_IC.symm, hIC_MC]
  have h3_mc : rg3 rMemCur = regs rMemOff := by
    dsimp only [rg3, rg2]; simp [updateReg, hMC_T, hC_MC.symm]
  have h4 := hloop (regs rLen) rg3 mem
    (by dsimp only [rg3]; simp [hC_T])
    le_rfl
    (by rw [h3_ic])
    (by rw [h3_mc])
  rw [h3_ic, h3_mc] at h4
  let rg4 := updateReg (updateReg (updateReg rg3 rCnt 0)
    rInCur (regs rInOff + regs rLen)) rMemCur (regs rMemOff + regs rLen)
  let mem_out := sliceCopyMem mem pos (regs rInOff) (regs rMemOff) (regs rLen)
  have h5 := clearReg_runsWithin rInCur rg4 mem_out pos
  have h4_ic : rg4 rInCur = regs rInOff + regs rLen := by dsimp only [rg4]; simp [hIC_MC]
  rw [h4_ic] at h5
  let rg5 := updateReg rg4 rInCur 0
  have h6 := clearReg_runsWithin rMemCur rg5 mem_out pos
  have h5_mc : rg5 rMemCur = regs rMemOff + regs rLen := by
    dsimp only [rg5, rg4]; simp [Ne.symm hIC_MC]
  rw [h5_mc] at h6
  have hreg_final : updateReg rg5 rMemCur 0 =
      updateReg (updateReg (updateReg (updateReg regs rCnt 0) rInCur 0) rMemCur 0) rTmp 0 := by
    funext i
    by_cases it : i = rTmp
    · subst it; simp [rg5, rg4, rg3, updateReg, Ne.symm hMC_T, Ne.symm hIC_T, Ne.symm hC_T]
    · by_cases imc : i = rMemCur
      · subst imc; simp [updateReg, it]
      · by_cases iic : i = rInCur
        · subst iic; simp [rg5, updateReg, it, imc]
        · by_cases ic : i = rCnt
          · subst ic; simp [rg5, rg4, updateReg, it, imc, iic]
          · simp [rg5, rg4, rg3, rg2, rg1, updateReg, it, imc, iic, ic]
  rw [hreg_final] at h6
  refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2
    (SubTM.seq_runsWithin h3 (SubTM.seq_runsWithin h4 (SubTM.seq_runsWithin h5 h6))))).mono ?_
  set M := regs rInOff + regs rMemOff + regs rLen + regs rCnt +
    regs rInCur + regs rMemCur + regs rTmp + 4
  have hM23 : M ^ 2 ≤ M ^ 3 := by
    have : M ^ 2 * 1 ≤ M ^ 2 * M := Nat.mul_le_mul_left (M ^ 2) (by dsimp only [M]; omega)
    have hm : M ^ 2 * M = M ^ 3 := by ring
    omega
  have hq : 66 * (regs rInOff + regs rInCur + regs rTmp + 2) ^ 2 +
      (66 * (regs rMemOff + regs rMemCur + 0 + 2) ^ 2 +
       (66 * (regs rLen + regs rCnt + 0 + 2) ^ 2 +
        (60 * (regs rLen + 1) * P ^ 2 +
         (6 * (regs rInOff + regs rLen + 1) ^ 2 +
          6 * (regs rMemOff + regs rLen + 1) ^ 2)))) ≤ 300 * M ^ 3 := by
    have hA : (regs rInOff + regs rInCur + regs rTmp + 2) ^ 2 ≤ M ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM23
    have hB : (regs rMemOff + regs rMemCur + 0 + 2) ^ 2 ≤ M ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM23
    have hC : (regs rLen + regs rCnt + 0 + 2) ^ 2 ≤ M ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM23
    have hD : 60 * (regs rLen + 1) * P ^ 2 ≤ 60 * M ^ 3 := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left 60 ?_
      have h1 : regs rLen + 1 ≤ M := by dsimp only [M]; omega
      have h2 : P ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [P, M]; omega) 2
      have h3 : (regs rLen + 1) * P ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul h1 h2
      have hm : M * M ^ 2 = M ^ 3 := by ring
      omega
    have hE : (regs rInOff + regs rLen + 1) ^ 2 ≤ M ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM23
    have hF : (regs rMemOff + regs rLen + 1) ^ 2 ≤ M ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM23
    omega
  calc 66 * (K + 4) * (regs rInOff + regs rInCur + regs rTmp + 2) ^ 2 +
        (66 * (K + 4) * (regs rMemOff + regs rMemCur + 0 + 2) ^ 2 +
         (66 * (K + 4) * (regs rLen + regs rCnt + 0 + 2) ^ 2 +
          (60 * (K + 4) * (regs rLen + 1) * P ^ 2 +
           (6 * (K + 4) * (regs rInOff + regs rLen + 1) ^ 2 +
            6 * (K + 4) * (regs rMemOff + regs rLen + 1) ^ 2))))
      = (K + 4) * (66 * (regs rInOff + regs rInCur + regs rTmp + 2) ^ 2 +
          (66 * (regs rMemOff + regs rMemCur + 0 + 2) ^ 2 +
           (66 * (regs rLen + regs rCnt + 0 + 2) ^ 2 +
            (60 * (regs rLen + 1) * P ^ 2 +
             (6 * (regs rInOff + regs rLen + 1) ^ 2 +
              6 * (regs rMemOff + regs rLen + 1) ^ 2))))) := by ring
    _ ≤ (K + 4) * (300 * M ^ 3) := Nat.mul_le_mul_left _ hq
    _ = 300 * (K + 4) * M ^ 3 := by ring

/-! ## Section 2: Composable Polynomial-Time `DetTM` Universal `BoolCircuit` Evaluator & `DetTM` Simulators -/

/-! ### 2A. Composable `evalCircuitSubTM` on Canonical One-Hot `Cslib` `BoolCircuit` Encodings -/

theorem SubTM.RunsWithin.monoTo {M : SubTM} {T₁ : ℕ} {h₀ : ℤ} {t₀ : ℤ → Bool}
    {h₁ : ℤ} {t₁ : ℤ → Bool} (h : M.RunsWithin T₁ h₀ t₀ h₁ t₁) (T₂ : ℕ) (hle : T₁ ≤ T₂) :
    M.RunsWithin T₂ h₀ t₀ h₁ t₁ :=
  h.mono hle

theorem TestTM.RunsWithin.monoTo {M : TestTM} {T₁ : ℕ} {h₀ : ℤ} {t₀ : ℤ → Bool}
    {b : Bool} {h₁ : ℤ} {t₁ : ℤ → Bool} (h : M.RunsWithin T₁ h₀ t₀ b h₁ t₁) (T₂ : ℕ)
    (hle : T₁ ≤ T₂) :
    M.RunsWithin T₂ h₀ t₀ b h₁ t₁ :=
  h.mono hle

theorem updateReg_eq_self_of_eq {K : ℕ} {rg : Fin K → ℕ} {r : Fin K} {v : ℕ}
    (h : rg r = v) : updateReg rg r v = rg := by
  rw [← h, updateReg_noop]

/-- Non-destructive test `decide (0 < regs r)`: decrements and immediately restores `r` if positive. -/
def testRegNonzero {K : ℕ} (r : Fin K) : TestTM :=
  (primDecTest r).andThen (primInc r) SubTM.skip

theorem testRegNonzero_runsWithin {K : ℕ} (r : Fin K)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (testRegNonzero r).RunsWithin (12 * (K + 4) * (regs r + 1))
      (-1) (rmTape regs mem pos) (decide (0 < regs r)) (-1) (rmTape regs mem pos) := by
  by_cases h0 : regs r = 0
  · have hnot : ¬ (0 < regs r) := by omega
    rw [decide_eq_false hnot]
    have hd := primDecTest_runsWithin_zero r regs mem pos h0
    have hs := SubTM.skip_runsWithin (-1) (rmTape regs mem pos)
    exact (TestTM.andThen_runsWithin_false hd hs).mono (by
      have : 1 ≤ regs r + 1 := by omega
      calc 6 * (K + 4) + 0 ≤ 12 * (K + 4) * 1 := by omega
        _ ≤ 12 * (K + 4) * (regs r + 1) := Nat.mul_le_mul_left _ this)
  · have hpos : 0 < regs r := Nat.pos_of_ne_zero h0
    rw [decide_eq_true hpos]
    have hd := primDecTest_runsWithin_pos r regs mem pos hpos
    have hi := primInc_runsWithin r (updateReg regs r (regs r - 1)) mem pos
    simp only [updateReg_self, updateReg_overwrite] at hi
    have hsub : regs r - 1 + 1 = regs r := by omega
    rw [hsub, updateReg_noop] at hi
    refine (TestTM.andThen_runsWithin_true hd hi).mono ?_
    calc 6 * (K + 4) * (regs r + 1) + 6 * (K + 4) * regs r
        ≤ 6 * (K + 4) * (regs r + 1) + 6 * (K + 4) * (regs r + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = 12 * (K + 4) * (regs r + 1) := by ring

/-- Pure Boolean `if Tc then Tt else Tf` test combinator (`(Tc && Tt) || (!Tc && Tf)`). -/
def TestTM.iteTest (Tc Tt Tf : TestTM) : TestTM :=
  (Tc.and Tt).or (Tc.not.and Tf)

theorem TestTM.iteTest_runsWithin_pure {Tc Tt Tf : TestTM} {Bc Bt Bf : ℕ} {bc bt bf : Bool}
    {h : ℤ} {tp : ℤ → Bool}
    (hc : Tc.RunsWithin Bc h tp bc h tp)
    (ht : Tt.RunsWithin Bt h tp bt h tp)
    (hf : Tf.RunsWithin Bf h tp bf h tp) :
    (TestTM.iteTest Tc Tt Tf).RunsWithin (2 * Bc + Bt + Bf) h tp
      (if bc then bt else bf) h tp := by
  have h1 := TestTM.and_runsWithin_pure hc ht
  have h2 := TestTM.and_runsWithin_pure (TestTM.not_runsWithin hc) hf
  have hor := TestTM.or_runsWithin_pure h1 h2
  have hb : ((bc && bt) || ((!bc) && bf)) = (if bc then bt else bf) := by
    cases bc <;> cases bt <;> cases bf <;> rfl
  rw [hb] at hor
  exact hor.mono (by omega)

/-- Pure `TestTM` evaluator for Shield 35's 3-bit De Morgan gate opcode `decodeGateOp`. -/
def decodeGateOpTest (Tt0 Tt1 Tt2 Ta Tb : TestTM) : TestTM :=
  TestTM.iteTest Tt2
    (TestTM.iteTest Tt0 (Ta.or Tb) (Ta.and Tb))
    (TestTM.iteTest Tt1 Ta.not Tt0)

theorem decodeGateOpTest_runsWithin_pure {Tt0 Tt1 Tt2 Ta Tb : TestTM}
    {B0 B1 B2 Ba Bb : ℕ} {t0 t1 t2 a b : Bool} {h : ℤ} {tp : ℤ → Bool}
    (h0 : Tt0.RunsWithin B0 h tp t0 h tp)
    (h1 : Tt1.RunsWithin B1 h tp t1 h tp)
    (h2 : Tt2.RunsWithin B2 h tp t2 h tp)
    (ha : Ta.RunsWithin Ba h tp a h tp)
    (hb : Tb.RunsWithin Bb h tp b h tp) :
    (decodeGateOpTest Tt0 Tt1 Tt2 Ta Tb).RunsWithin
      (3 * B0 + 2 * B1 + 2 * B2 + 3 * Ba + 2 * Bb) h tp
      (P521UniformTMPvsNPBridge.decodeGateOp t0 t1 t2 a b) h tp := by
  have h_then := TestTM.iteTest_runsWithin_pure h0
    (TestTM.or_runsWithin_pure ha hb)
    (TestTM.and_runsWithin_pure ha hb)
  have h_else := TestTM.iteTest_runsWithin_pure h1 (TestTM.not_runsWithin ha) h0
  have h_all := TestTM.iteTest_runsWithin_pure h2 h_then h_else
  exact h_all.mono (by omega)

/-- Bounded unary run-length of consecutive `true` bits on `pos` starting at `p₀`. -/
def unaryLenAt (pos : ℕ → Bool) (p₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => if pos p₀ then 1 + unaryLenAt pos (p₀ + 1) b else 0

theorem unaryLenAt_spec (pos : ℕ → Bool) :
    ∀ (bound p₀ : ℕ), (∃ d ≤ bound, pos (p₀ + d) = false) →
      let m := unaryLenAt pos p₀ bound
      m ≤ bound ∧ (∀ u < m, pos (p₀ + u) = true) ∧ pos (p₀ + m) = false := by
  intro bound
  induction bound with
  | zero =>
    intro p₀ ⟨d, hd, hfalse⟩
    have hd0 : d = 0 := by omega
    subst hd0; rw [add_zero] at hfalse
    dsimp only [unaryLenAt]
    refine ⟨le_rfl, fun _ hu => by omega, ?_⟩
    rwa [add_zero]
  | succ b ih =>
    intro p₀ ⟨d, hd, hfalse⟩
    dsimp only [unaryLenAt]
    cases hp : pos p₀
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, fun u hu => by omega, ?_⟩
      rwa [add_zero]
    · simp only [↓reduceIte]
      have hd_pos : 0 < d := by
        by_contra h0
        have : d = 0 := by omega
        subst this; rw [add_zero, hp] at hfalse; exact absurd hfalse (by decide)
      have hex' : ∃ d' ≤ b, pos (p₀ + 1 + d') = false :=
        ⟨d - 1, by omega, by
          have : p₀ + 1 + (d - 1) = p₀ + d := by omega
          rwa [this]⟩
      obtain ⟨hm_le, hones, hstop⟩ := ih (p₀ + 1) hex'
      refine ⟨by omega, fun u hu => ?_, ?_⟩
      · by_cases hu0 : u = 0
        · subst hu0; rwa [add_zero]
        · have h1 := hones (u - 1) (by omega)
          have : p₀ + 1 + (u - 1) = p₀ + u := by omega
          rwa [← this]
      · have : p₀ + (1 + unaryLenAt pos (p₀ + 1) b) = p₀ + 1 + unaryLenAt pos (p₀ + 1) b := by
          omega
        rwa [this]

theorem unaryLenAt_eq_of_delim (pos : ℕ → Bool) :
    ∀ (bound p₀ m : ℕ), m ≤ bound →
      (∀ u < m, pos (p₀ + u) = true) → pos (p₀ + m) = false →
      unaryLenAt pos p₀ bound = m := by
  intro bound
  induction bound with
  | zero =>
    intro p₀ m hm _ _
    have : m = 0 := by omega
    subst this; rfl
  | succ b ih =>
    intro p₀ m hm hones hstop
    dsimp only [unaryLenAt]
    by_cases hm0 : m = 0
    · subst hm0; rw [add_zero] at hstop; simp [hstop]
    · have hp0 : pos p₀ = true := by
        have h := hones 0 (by omega); rwa [add_zero] at h
      rw [hp0]; simp only [↓reduceIte]
      have hrec := ih (p₀ + 1) (m - 1) (by omega)
        (fun u hu => by
          have h := hones (u + 1) (by omega)
          have : p₀ + (u + 1) = p₀ + 1 + u := by omega
          rwa [← this])
        (by
          have : p₀ + 1 + (m - 1) = p₀ + m := by omega
          rwa [this])
      omega

/-- Scan consecutive `true` bits on `pos` starting at `rInCur`, storing the run length in `rOut`
and advancing `rInCur` past the terminating `false` bit (`rInCur ↦ p₀ + m + 1`). -/
def scanUnaryOnesSubTM {K : ℕ} (rInCur rOut : Fin K) : SubTM :=
  (clearReg rOut).seq
    ((SubTM.whileLoop (primTestInput rInCur)
      ((primInc rOut).seq (primInc rInCur))).seq
      (primInc rInCur))

theorem scanUnaryOnesSubTM_runsWithin {K : ℕ} {rInCur rOut : Fin K} (hne : rInCur ≠ rOut)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool)
    (m : ℕ) (hones : ∀ u < m, pos (regs rInCur + u) = true) (hstop : pos (regs rInCur + m) = false) :
    (scanUnaryOnesSubTM rInCur rOut).RunsWithin
      (64 * (K + 4) * (regs rInCur + regs rOut + m + 4) ^ 3)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg regs rOut m) rInCur (regs rInCur + m + 1)) mem pos) := by
  have h1 := clearReg_runsWithin rOut regs mem pos
  let rg1 := updateReg regs rOut 0
  let p₀ := regs rInCur
  let P := p₀ + m + 4
  have hloop : ∀ (c : ℕ) (rg : Fin K → ℕ),
      c ≤ m → rg rOut = m - c → rg rInCur = p₀ + (m - c) →
      (SubTM.whileLoop (primTestInput rInCur)
        ((primInc rOut).seq (primInc rInCur))).RunsWithin
        (50 * (K + 4) * (c + 1) * P ^ 2)
        (-1) (rmTape rg mem pos) (-1)
        (rmTape (updateReg (updateReg rg rOut m) rInCur (p₀ + m)) mem pos) := by
    intro c
    induction c with
    | zero =>
      intro rg _ hout hin
      rw [Nat.sub_zero] at hout hin
      have ht := primTestInput_runsWithin rInCur rg mem pos
      rw [hin, hstop] at ht
      have hw := SubTM.whileLoop_runsWithin_false
        (Body := (primInc rOut).seq (primInc rInCur)) ht
      have hreg : updateReg (updateReg rg rOut m) rInCur (p₀ + m) = rg := by
        rw [updateReg_eq_self_of_eq hout, updateReg_eq_self_of_eq hin]
      rw [hreg]
      refine hw.mono ?_
      have hpow : (p₀ + m + 2) ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
      calc 36 * (K + 4) * (p₀ + m + 2) ^ 2
          ≤ 36 * (K + 4) * P ^ 2 := Nat.mul_le_mul_left _ hpow
        _ ≤ 50 * (K + 4) * (0 + 1) * P ^ 2 := by
            have : 36 * (K + 4) * P ^ 2 ≤ 50 * (K + 4) * P ^ 2 :=
              Nat.mul_le_mul_right _ (by omega)
            simpa using this
    | succ c ih =>
      intro rg hc_le hout hin
      set k := m - (c + 1)
      have hk_lt : k < m := by dsimp only [k]; omega
      have hsub_c : m - c = k + 1 := by dsimp only [k]; omega
      have ht := primTestInput_runsWithin rInCur rg mem pos
      rw [hin, hones k hk_lt] at ht
      have hi1 := primInc_runsWithin rOut rg mem pos
      rw [hout] at hi1
      let rga := updateReg rg rOut (k + 1)
      have ha_in : rga rInCur = p₀ + k := by dsimp only [rga]; simp [hne, hin]
      have hi2 := primInc_runsWithin rInCur rga mem pos
      rw [ha_in] at hi2
      let rgb := updateReg rga rInCur (p₀ + k + 1)
      have hbody := SubTM.seq_runsWithin hi1 hi2
      have hrec := ih rgb (by omega)
        (by rw [hsub_c]; dsimp only [rgb, rga]; simp [Ne.symm hne])
        (by rw [hsub_c]; dsimp only [rgb]; simp; omega)
      have hreg_eq : updateReg (updateReg rgb rOut m) rInCur (p₀ + m) =
          updateReg (updateReg rg rOut m) rInCur (p₀ + m) := by
        funext r
        by_cases h_in : r = rInCur
        · subst h_in; simp
        · by_cases h_out : r = rOut
          · subst h_out; simp [h_in]
          · simp [rgb, rga, h_in, h_out]
      rw [hreg_eq] at hrec
      refine (SubTM.whileLoop_runsWithin_step ht hbody hrec).mono ?_
      have hP2 : P ≤ P ^ 2 := by
        have : P * 1 ≤ P * P := Nat.mul_le_mul_left P (by dsimp only [P]; omega)
        have hp : P * P = P ^ 2 := by generalize P = X; ring
        omega
      have hstep : 36 * (p₀ + k + 2) ^ 2 + (6 * (k + 1) + 6 * (p₀ + k + 1)) +
          50 * (c + 1) * P ^ 2 ≤ 50 * (c + 2) * P ^ 2 := by
        have hA : (p₀ + k + 2) ^ 2 ≤ P ^ 2 :=
          Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
        have hB : k + 1 ≤ P ^ 2 := le_trans (by dsimp only [P]; omega) hP2
        have hC : p₀ + k + 1 ≤ P ^ 2 := le_trans (by dsimp only [P]; omega) hP2
        have hdist : 50 * P ^ 2 + 50 * (c + 1) * P ^ 2 = 50 * (c + 2) * P ^ 2 := by
          generalize P ^ 2 = Q; ring
        omega
      calc 36 * (K + 4) * (p₀ + k + 2) ^ 2 +
            (6 * (K + 4) * (k + 1) + 6 * (K + 4) * (p₀ + k + 1)) +
            50 * (K + 4) * (c + 1) * P ^ 2
          = (K + 4) * (36 * (p₀ + k + 2) ^ 2 + (6 * (k + 1) + 6 * (p₀ + k + 1)) +
              50 * (c + 1) * P ^ 2) := by generalize P ^ 2 = Q; ring
        _ ≤ (K + 4) * (50 * (c + 2) * P ^ 2) := Nat.mul_le_mul_left _ hstep
        _ = 50 * (K + 4) * (c + 1 + 1) * P ^ 2 := by generalize P ^ 2 = Q; ring
  have h2 := hloop m rg1 le_rfl
    (by rw [Nat.sub_self]; dsimp only [rg1]; simp)
    (by rw [Nat.sub_self, add_zero]; dsimp only [rg1, p₀]; simp [hne])
  let rg2 := updateReg (updateReg rg1 rOut m) rInCur (p₀ + m)
  have h3 := primInc_runsWithin rInCur rg2 mem pos
  have h2_in : rg2 rInCur = p₀ + m := by dsimp only [rg2]; simp
  rw [h2_in] at h3
  have hreg_final : updateReg rg2 rInCur (p₀ + m + 1) =
      updateReg (updateReg regs rOut m) rInCur (p₀ + m + 1) := by
    funext r
    by_cases h_in : r = rInCur
    · subst h_in; simp
    · by_cases h_out : r = rOut
      · subst h_out; simp [rg2, h_in]
      · simp [rg2, rg1, h_in, h_out]
  rw [hreg_final] at h3
  refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2 h3)).mono ?_
  let M := p₀ + regs rOut + m + 4
  have hM12 : M ≤ M ^ 2 := by
    have : M * 1 ≤ M * M := Nat.mul_le_mul_left M (by dsimp only [M]; omega)
    have hm : M * M = M ^ 2 := by generalize M = X; ring
    omega
  have hM23 : M ^ 2 ≤ M ^ 3 := by
    have : M ^ 2 * 1 ≤ M ^ 2 * M := Nat.mul_le_mul_left (M ^ 2) (by dsimp only [M]; omega)
    have hm : M ^ 2 * M = M ^ 3 := by generalize M = X; ring
    omega
  have hq : 6 * (regs rOut + 1) ^ 2 + (50 * (m + 1) * P ^ 2 + 6 * (p₀ + m + 1)) ≤ 64 * M ^ 3 := by
    have hA : (regs rOut + 1) ^ 2 ≤ M ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [M]; omega) 2) hM23
    have hB : 50 * (m + 1) * P ^ 2 ≤ 50 * M ^ 3 := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left 50 ?_
      have h_m1 : m + 1 ≤ M := by dsimp only [M]; omega
      have h_P2 : P ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [P, M]; omega) 2
      have h_pr : (m + 1) * P ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul h_m1 h_P2
      have hm : M * M ^ 2 = M ^ 3 := by generalize M = X; ring
      omega
    have hC : p₀ + m + 1 ≤ M ^ 3 :=
      le_trans (by dsimp only [M]; omega) (le_trans hM12 hM23)
    omega
  calc 6 * (K + 4) * (regs rOut + 1) ^ 2 +
        (50 * (K + 4) * (m + 1) * P ^ 2 + 6 * (K + 4) * (p₀ + m + 1))
      = (K + 4) * (6 * (regs rOut + 1) ^ 2 + (50 * (m + 1) * P ^ 2 + 6 * (p₀ + m + 1))) := by
          generalize P ^ 2 = Q; ring
    _ ≤ (K + 4) * (64 * M ^ 3) := Nat.mul_le_mul_left _ hq
    _ = 64 * (K + 4) * M ^ 3 := by generalize M ^ 3 = Q; ring

/-- Pure Boolean dot-product count `|{u < len : mem (selCur + u) && mem (wireCur + u)}|`. -/
def orAndCount (mem : ℕ → Bool) (selCur wireCur : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 =>
      (if (mem selCur && mem wireCur) then 1 else 0) +
        orAndCount mem (selCur + 1) (wireCur + 1) c

theorem orAndCount_le (mem : ℕ → Bool) :
    ∀ (c selCur wireCur : ℕ), orAndCount mem selCur wireCur c ≤ c := by
  intro c
  induction c with
  | zero => intro _ _; exact le_rfl
  | succ c ih =>
    intro s w; dsimp only [orAndCount]
    have := ih (s + 1) (w + 1)
    split_ifs <;> omega

theorem orAndCount_pos_iff (mem : ℕ → Bool) :
    ∀ (len selBase wireBase : ℕ),
      0 < orAndCount mem selBase wireBase len ↔
        ∃ u < len, mem (selBase + u) = true ∧ mem (wireBase + u) = true := by
  intro len
  induction len with
  | zero =>
    intro _ _; dsimp only [orAndCount]
    constructor
    · intro h; omega
    · rintro ⟨u, hu, _⟩; omega
  | succ c ih =>
    intro s w; dsimp only [orAndCount]
    by_cases h0 : (mem s && mem w) = true
    · rw [ite_eq_left h0]
      simp only [Bool.and_eq_true] at h0
      constructor
      · intro _; exact ⟨0, Nat.zero_lt_succ c, by simpa using h0.1, by simpa using h0.2⟩
      · intro _; omega
    · rw [ite_eq_right h0, zero_add, ih (s + 1) (w + 1)]
      constructor
      · rintro ⟨u, hu, h1, h2⟩
        refine ⟨u + 1, by omega, ?_, ?_⟩
        · have : s + (u + 1) = s + 1 + u := by omega
          rwa [this]
        · have : w + (u + 1) = w + 1 + u := by omega
          rwa [this]
      · rintro ⟨u, hu, h1, h2⟩
        by_cases hu0 : u = 0
        · subst hu0; rw [add_zero] at h1 h2
          exfalso; apply h0; simp [h1, h2]
        · refine ⟨u - 1, by omega, ?_, ?_⟩
          · have : s + 1 + (u - 1) = s + u := by omega
            rwa [this]
          · have : w + 1 + (u - 1) = w + u := by omega
            rwa [this]

/-- One-hot wire-selector dot-product scan in `mem`, accumulating matches into `rAcc`
while leaving `mem` and `pos` completely unchanged and zeroing `rCnt, rSelCur, rWireCur, rTmp`. -/
def orAndScanSubTM {K : ℕ}
    (rSelBase rWireBase rLen rAcc rCnt rSelCur rWireCur rTmp : Fin K) : SubTM :=
  (clearReg rAcc).seq
    ((copyReg rSelBase rSelCur rTmp).seq
      ((copyReg rWireBase rWireCur rTmp).seq
        ((copyReg rLen rCnt rTmp).seq
          ((SubTM.whileLoop (primDecTest rCnt)
            ((SubTM.ite ((primTestMem rSelCur).and (primTestMem rWireCur))
                (primInc rAcc)
                SubTM.skip).seq
              ((primInc rSelCur).seq (primInc rWireCur)))).seq
            ((clearReg rSelCur).seq (clearReg rWireCur))))))

theorem orAndScanSubTM_runsWithin {K : ℕ}
    {rSelBase rWireBase rLen rAcc rCnt rSelCur rWireCur rTmp : Fin K}
    (hS_A : rSelBase ≠ rAcc) (hS_SC : rSelBase ≠ rSelCur) (hS_T : rSelBase ≠ rTmp)
    (hW_A : rWireBase ≠ rAcc) (hW_SC : rWireBase ≠ rSelCur)
    (hW_WC : rWireBase ≠ rWireCur) (hW_T : rWireBase ≠ rTmp)
    (hL_A : rLen ≠ rAcc) (hL_C : rLen ≠ rCnt) (hL_SC : rLen ≠ rSelCur)
    (hL_WC : rLen ≠ rWireCur) (hL_T : rLen ≠ rTmp)
    (hA_C : rAcc ≠ rCnt) (hA_SC : rAcc ≠ rSelCur) (hA_WC : rAcc ≠ rWireCur) (hA_T : rAcc ≠ rTmp)
    (hC_SC : rCnt ≠ rSelCur) (hC_WC : rCnt ≠ rWireCur) (hC_T : rCnt ≠ rTmp)
    (hSC_WC : rSelCur ≠ rWireCur) (hSC_T : rSelCur ≠ rTmp) (hWC_T : rWireCur ≠ rTmp)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (orAndScanSubTM rSelBase rWireBase rLen rAcc rCnt rSelCur rWireCur rTmp).RunsWithin
      (300 * (K + 4) *
        (regs rSelBase + regs rWireBase + regs rLen + regs rAcc +
          regs rCnt + regs rSelCur + regs rWireCur + regs rTmp + 4) ^ 2)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape
        (updateReg (updateReg (updateReg (updateReg (updateReg regs
          rAcc (orAndCount mem (regs rSelBase) (regs rWireBase) (regs rLen)))
          rCnt 0) rSelCur 0) rWireCur 0) rTmp 0)
        mem pos) := by
  have h0 := clearReg_runsWithin rAcc regs mem pos
  let rg0 := updateReg regs rAcc 0
  have h1 := copyReg_runsWithin hS_SC hS_T hSC_T rg0 mem pos
  have h0_s : rg0 rSelBase = regs rSelBase := by dsimp only [rg0]; simp [hS_A]
  have h0_sc : rg0 rSelCur = regs rSelCur := by dsimp only [rg0]; simp [Ne.symm hA_SC]
  have h0_t : rg0 rTmp = regs rTmp := by dsimp only [rg0]; simp [Ne.symm hA_T]
  rw [h0_s, h0_sc, h0_t] at h1
  let rg1 := updateReg (updateReg rg0 rSelCur (regs rSelBase)) rTmp 0
  have h2 := copyReg_runsWithin hW_WC hW_T hWC_T rg1 mem pos
  have h1_w : rg1 rWireBase = regs rWireBase := by dsimp only [rg1, rg0]; simp [hW_T, hW_SC, hW_A]
  have h1_wc : rg1 rWireCur = regs rWireCur := by
    dsimp only [rg1, rg0]; simp [hWC_T, Ne.symm hSC_WC, Ne.symm hA_WC]
  have h1_t : rg1 rTmp = 0 := by dsimp only [rg1]; simp
  rw [h1_w, h1_wc, h1_t] at h2
  let rg2 := updateReg (updateReg rg1 rWireCur (regs rWireBase)) rTmp 0
  have h3 := copyReg_runsWithin hL_C hL_T hC_T rg2 mem pos
  have h2_l : rg2 rLen = regs rLen := by
    dsimp only [rg2, rg1, rg0]; simp [hL_T, hL_WC, hL_SC, hL_A]
  have h2_c : rg2 rCnt = regs rCnt := by
    dsimp only [rg2, rg1, rg0]; simp [hC_T, hC_WC, hC_SC, Ne.symm hA_C]
  have h2_t : rg2 rTmp = 0 := by dsimp only [rg2]; simp
  rw [h2_l, h2_c, h2_t] at h3
  let rg3 := updateReg (updateReg rg2 rCnt (regs rLen)) rTmp 0
  set totalMatch := orAndCount mem (regs rSelBase) (regs rWireBase) (regs rLen)
  have htm_le : totalMatch ≤ regs rLen := orAndCount_le mem (regs rLen) _ _
  set P := regs rSelBase + regs rWireBase + regs rLen + 4
  have hloop : ∀ (c : ℕ) (rg : Fin K → ℕ),
      rg rCnt = c → c ≤ regs rLen →
      rg rSelCur + c = regs rSelBase + regs rLen →
      rg rWireCur + c = regs rWireBase + regs rLen →
      rg rAcc + orAndCount mem (rg rSelCur) (rg rWireCur) c = totalMatch →
      (SubTM.whileLoop (primDecTest rCnt)
        ((SubTM.ite ((primTestMem rSelCur).and (primTestMem rWireCur))
            (primInc rAcc)
            SubTM.skip).seq
          ((primInc rSelCur).seq (primInc rWireCur)))).RunsWithin
        (36 * (K + 4) * (c + 1) * P)
        (-1) (rmTape rg mem pos) (-1)
        (rmTape
          (updateReg (updateReg (updateReg (updateReg rg
            rAcc totalMatch) rCnt 0)
            rSelCur (regs rSelBase + regs rLen))
            rWireCur (regs rWireBase + regs rLen))
          mem pos) := by
    intro c
    induction c with
    | zero =>
      intro rg hcnt _ hsc hwc hacc
      dsimp only [orAndCount] at hacc
      simp only [add_zero] at hsc hwc hacc
      have hd := primDecTest_runsWithin_zero rCnt rg mem pos hcnt
      have hw := SubTM.whileLoop_runsWithin_false
        (Body := (SubTM.ite ((primTestMem rSelCur).and (primTestMem rWireCur))
            (primInc rAcc)
            SubTM.skip).seq
          ((primInc rSelCur).seq (primInc rWireCur))) hd
      have hreg : updateReg (updateReg (updateReg (updateReg rg
          rAcc totalMatch) rCnt 0)
          rSelCur (regs rSelBase + regs rLen))
          rWireCur (regs rWireBase + regs rLen) = rg := by
        rw [updateReg_eq_self_of_eq hacc, updateReg_eq_self_of_eq hcnt,
            updateReg_eq_self_of_eq hsc, updateReg_eq_self_of_eq hwc]
      rw [hreg]
      refine hw.mono ?_
      have : 1 ≤ (0 + 1) * P := by dsimp only [P]; omega
      calc 6 * (K + 4) ≤ 36 * (K + 4) * 1 := by omega
        _ ≤ 36 * (K + 4) * ((0 + 1) * P) := Nat.mul_le_mul_left _ this
        _ = 36 * (K + 4) * (0 + 1) * P := by ring
    | succ c ih =>
      intro rg hcnt hc_le hsc hwc hacc
      have hd := primDecTest_runsWithin_pos rCnt rg mem pos (by omega)
      rw [hcnt, Nat.add_sub_cancel] at hd
      let rga := updateReg rg rCnt c
      have ha_sc : rga rSelCur = rg rSelCur := by dsimp only [rga]; simp [Ne.symm hC_SC]
      have ha_wc : rga rWireCur = rg rWireCur := by dsimp only [rga]; simp [Ne.symm hC_WC]
      have ha_acc : rga rAcc = rg rAcc := by dsimp only [rga]; simp [hA_C]
      have htm1 := primTestMem_runsWithin rSelCur rga mem pos
      have htm2 := primTestMem_runsWithin rWireCur rga mem pos
      rw [ha_sc] at htm1; rw [ha_wc] at htm2
      have hand := TestTM.and_runsWithin_pure htm1 htm2
      let acc' := rg rAcc + (if (mem (rg rSelCur) && mem (rg rWireCur)) then 1 else 0)
      have hite : (SubTM.ite ((primTestMem rSelCur).and (primTestMem rWireCur))
          (primInc rAcc) SubTM.skip).RunsWithin
          ((6 * (K + 4) * (rg rSelCur + 1) + 6 * (K + 4) * (rg rWireCur + 1)) +
            6 * (K + 4) * (rg rAcc + 1))
          (-1) (rmTape rga mem pos) (-1)
          (rmTape (updateReg rga rAcc acc') mem pos) := by
        dsimp only [acc']
        cases hbit : mem (rg rSelCur) && mem (rg rWireCur)
        · rw [hbit] at hand
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [updateReg_eq_self_of_eq ha_acc]
          exact (SubTM.ite_runsWithin_false hand (SubTM.skip_runsWithin (-1) _)).mono (by omega)
        · rw [hbit] at hand
          simp only [↓reduceIte]
          have hinc_a := primInc_runsWithin rAcc rga mem pos
          rw [ha_acc] at hinc_a
          exact SubTM.ite_runsWithin_true hand hinc_a
      let rgb := updateReg rga rAcc acc'
      have hb_sc : rgb rSelCur = rg rSelCur := by dsimp only [rgb]; simp [Ne.symm hA_SC, ha_sc]
      have hi1 := primInc_runsWithin rSelCur rgb mem pos
      rw [hb_sc] at hi1
      let rgc := updateReg rgb rSelCur (rg rSelCur + 1)
      have hc_wc : rgc rWireCur = rg rWireCur := by
        dsimp only [rgc, rgb]; simp [Ne.symm hSC_WC, Ne.symm hA_WC, ha_wc]
      have hi2 := primInc_runsWithin rWireCur rgc mem pos
      rw [hc_wc] at hi2
      let rgd := updateReg rgc rWireCur (rg rWireCur + 1)
      have hbody := SubTM.seq_runsWithin hite (SubTM.seq_runsWithin hi1 hi2)
      have hrec := ih rgd
        (by dsimp only [rgd, rgc, rgb, rga]; simp [hC_WC, hC_SC, Ne.symm hA_C])
        (by omega)
        (by dsimp only [rgd, rgc]; simp [hSC_WC]; omega)
        (by dsimp only [rgd]; simp; omega)
        (by
          have hd_acc : rgd rAcc = acc' := by dsimp only [rgd, rgc, rgb]; simp [hA_WC, hA_SC]
          have hd_sc : rgd rSelCur = rg rSelCur + 1 := by dsimp only [rgd, rgc]; simp [hSC_WC]
          have hd_wc : rgd rWireCur = rg rWireCur + 1 := by dsimp only [rgd]; simp
          rw [hd_acc, hd_sc, hd_wc]
          dsimp only [orAndCount] at hacc
          dsimp only [acc']; omega)
      have hreg_eq : updateReg (updateReg (updateReg (updateReg rgd
          rAcc totalMatch) rCnt 0)
          rSelCur (regs rSelBase + regs rLen))
          rWireCur (regs rWireBase + regs rLen) =
          updateReg (updateReg (updateReg (updateReg rg
          rAcc totalMatch) rCnt 0)
          rSelCur (regs rSelBase + regs rLen))
          rWireCur (regs rWireBase + regs rLen) := by
        funext r
        by_cases iwc : r = rWireCur
        · subst iwc; simp [updateReg]
        · by_cases isc : r = rSelCur
          · subst isc; simp [updateReg, iwc]
          · by_cases ic : r = rCnt
            · subst ic; simp [updateReg, iwc, isc]
            · by_cases ia : r = rAcc
              · subst ia; simp [updateReg, iwc, isc, ic]
              · simp [rgd, rgc, rgb, rga, updateReg, iwc, isc, ic, ia]
      rw [hreg_eq] at hrec
      refine (SubTM.whileLoop_runsWithin_step hd hbody hrec).mono ?_
      have hacc_le : rg rAcc ≤ regs rLen := by omega
      have hstep : 6 * (c + 2) +
          (((6 * (rg rSelCur + 1) + 6 * (rg rWireCur + 1)) + 6 * (rg rAcc + 1)) +
           (6 * (rg rSelCur + 1) + 6 * (rg rWireCur + 1))) +
          36 * (c + 1) * P ≤ 36 * (c + 2) * P := by
        have h1 : 6 * (c + 2) +
            (((6 * (rg rSelCur + 1) + 6 * (rg rWireCur + 1)) + 6 * (rg rAcc + 1)) +
             (6 * (rg rSelCur + 1) + 6 * (rg rWireCur + 1))) ≤ 36 * P := by
          dsimp only [P]; omega
        have hdist : 36 * P + 36 * (c + 1) * P = 36 * (c + 2) * P := by ring
        omega
      calc 6 * (K + 4) * (c + 1 + 1) +
            (((6 * (K + 4) * (rg rSelCur + 1) + 6 * (K + 4) * (rg rWireCur + 1)) +
              6 * (K + 4) * (rg rAcc + 1)) +
             (6 * (K + 4) * (rg rSelCur + 1) + 6 * (K + 4) * (rg rWireCur + 1))) +
            36 * (K + 4) * (c + 1) * P
          = (K + 4) * (6 * (c + 2) +
              (((6 * (rg rSelCur + 1) + 6 * (rg rWireCur + 1)) + 6 * (rg rAcc + 1)) +
               (6 * (rg rSelCur + 1) + 6 * (rg rWireCur + 1))) +
              36 * (c + 1) * P) := by ring
        _ ≤ (K + 4) * (36 * (c + 2) * P) := Nat.mul_le_mul_left _ hstep
        _ = 36 * (K + 4) * (c + 1 + 1) * P := by ring
  have h3_sc : rg3 rSelCur = regs rSelBase := by
    dsimp only [rg3, rg2, rg1]; simp [updateReg, hSC_T, hC_SC.symm, hSC_WC]
  have h3_wc : rg3 rWireCur = regs rWireBase := by
    dsimp only [rg3, rg2]; simp [updateReg, hWC_T, hC_WC.symm]
  have h3_acc : rg3 rAcc = 0 := by
    dsimp only [rg3, rg2, rg1, rg0]; simp [updateReg, hA_T, hA_C, hA_WC, hA_SC]
  have h4 := hloop (regs rLen) rg3
    (by dsimp only [rg3]; simp [hC_T])
    le_rfl
    (by rw [h3_sc])
    (by rw [h3_wc])
    (by rw [h3_acc, h3_sc, h3_wc, zero_add])
  let rg4 := updateReg (updateReg (updateReg (updateReg rg3
    rAcc totalMatch) rCnt 0)
    rSelCur (regs rSelBase + regs rLen))
    rWireCur (regs rWireBase + regs rLen)
  have h5 := clearReg_runsWithin rSelCur rg4 mem pos
  have h4_sc : rg4 rSelCur = regs rSelBase + regs rLen := by dsimp only [rg4]; simp [hSC_WC]
  rw [h4_sc] at h5
  let rg5 := updateReg rg4 rSelCur 0
  have h6 := clearReg_runsWithin rWireCur rg5 mem pos
  have h5_wc : rg5 rWireCur = regs rWireBase + regs rLen := by
    dsimp only [rg5, rg4]; simp [Ne.symm hSC_WC]
  rw [h5_wc] at h6
  have hreg_final : updateReg rg5 rWireCur 0 =
      updateReg (updateReg (updateReg (updateReg (updateReg regs
        rAcc totalMatch) rCnt 0) rSelCur 0) rWireCur 0) rTmp 0 := by
    funext r
    by_cases it : r = rTmp
    · subst it
      simp [rg5, rg4, rg3, updateReg, Ne.symm hWC_T, Ne.symm hSC_T, Ne.symm hC_T, Ne.symm hA_T]
    · by_cases iwc : r = rWireCur
      · subst iwc; simp [updateReg, it]
      · by_cases isc : r = rSelCur
        · subst isc; simp [rg5, updateReg, it, iwc]
        · by_cases ic : r = rCnt
          · subst ic; simp [rg5, rg4, updateReg, it, iwc, isc]
          · by_cases ia : r = rAcc
            · subst ia; simp [rg5, rg4, updateReg, it, iwc, isc, ic]
            · simp [rg5, rg4, rg3, rg2, rg1, rg0, updateReg, it, iwc, isc, ic, ia]
  rw [hreg_final] at h6
  refine (SubTM.seq_runsWithin h0 (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2
    (SubTM.seq_runsWithin h3 (SubTM.seq_runsWithin h4 (SubTM.seq_runsWithin h5 h6)))))).mono ?_
  set M := regs rSelBase + regs rWireBase + regs rLen + regs rAcc +
    regs rCnt + regs rSelCur + regs rWireCur + regs rTmp + 4
  have hq : 6 * (regs rAcc + 1) ^ 2 +
      (66 * (regs rSelBase + regs rSelCur + regs rTmp + 2) ^ 2 +
       (66 * (regs rWireBase + regs rWireCur + 0 + 2) ^ 2 +
        (66 * (regs rLen + regs rCnt + 0 + 2) ^ 2 +
         (36 * (regs rLen + 1) * P +
          (6 * (regs rSelBase + regs rLen + 1) ^ 2 +
           6 * (regs rWireBase + regs rLen + 1) ^ 2))))) ≤ 300 * M ^ 2 := by
    have hA : (regs rAcc + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hB : (regs rSelBase + regs rSelCur + regs rTmp + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hC : (regs rWireBase + regs rWireCur + 0 + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hD : (regs rLen + regs rCnt + 0 + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hE : 36 * (regs rLen + 1) * P ≤ 36 * M ^ 2 := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left 36 ?_
      have : (regs rLen + 1) * P ≤ M * M :=
        Nat.mul_le_mul (by dsimp only [M]; omega) (by dsimp only [P, M]; omega)
      have hm : M * M = M ^ 2 := by ring
      omega
    have hF : (regs rSelBase + regs rLen + 1) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hG : (regs rWireBase + regs rLen + 1) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    omega
  calc 6 * (K + 4) * (regs rAcc + 1) ^ 2 +
        (66 * (K + 4) * (regs rSelBase + regs rSelCur + regs rTmp + 2) ^ 2 +
         (66 * (K + 4) * (regs rWireBase + regs rWireCur + 0 + 2) ^ 2 +
          (66 * (K + 4) * (regs rLen + regs rCnt + 0 + 2) ^ 2 +
           (36 * (K + 4) * (regs rLen + 1) * P +
            (6 * (K + 4) * (regs rSelBase + regs rLen + 1) ^ 2 +
             6 * (K + 4) * (regs rWireBase + regs rLen + 1) ^ 2)))))
      = (K + 4) * (6 * (regs rAcc + 1) ^ 2 +
          (66 * (regs rSelBase + regs rSelCur + regs rTmp + 2) ^ 2 +
           (66 * (regs rWireBase + regs rWireCur + 0 + 2) ^ 2 +
            (66 * (regs rLen + regs rCnt + 0 + 2) ^ 2 +
             (36 * (regs rLen + 1) * P +
              (6 * (regs rSelBase + regs rLen + 1) ^ 2 +
               6 * (regs rWireBase + regs rLen + 1) ^ 2)))))) := by ring
    _ ≤ (K + 4) * (300 * M ^ 2) := Nat.mul_le_mul_left _ hq
    _ = 300 * (K + 4) * M ^ 2 := by ring

/-- Prefix stability of Shield 35's `evalEncodedWire` across gate prefixes `k₁ ≤ k₂ ≤ s`. -/
theorem evalEncodedWire_prefix' (n m s : ℕ)
    (enc : Bits (P521UniformTMPvsNPBridge.circEncBits n m s)) (x : Bits n) :
    ∀ {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ s) (w : Fin (n + k₁)),
      P521UniformTMPvsNPBridge.evalEncodedWire n m s enc x k₂ hk₂ ⟨w.val, by omega⟩ =
        P521UniformTMPvsNPBridge.evalEncodedWire n m s enc x k₁ (le_trans h12 hk₂) w
  | k₁, k₂, h12, hk₂, w => by
      induction k₂ with
      | zero =>
        have hk1 : k₁ = 0 := by omega
        subst hk1; rfl
      | succ k₂ ih =>
        by_cases heq : k₁ = k₂ + 1
        · subst heq; rfl
        · have hle : k₁ ≤ k₂ := by omega
          simp only [P521UniformTMPvsNPBridge.evalEncodedWire, show w.val < n + k₂ by omega,
            ↓reduceDIte]
          exact ih hle (by omega)

/-- Exact post-evaluation memory profile of `evalCircuitSubTM`:
writes `evalEncodedCircuit n m s enc x j` into `mem[outOff + j]` (`j < m`),
writes `evalEncodedWire n m s enc x s le_rfl ⟨n + g, _⟩` into `mem[wireOff + n + g]` (`g < s`),
and preserves every other cell of `mem` untouched! -/
def evalCircuitMemOut (n m s wireOff outOff : ℕ)
    (enc : Bits (P521UniformTMPvsNPBridge.circEncBits n m s)) (x : Bits n)
    (mem : ℕ → Bool) : ℕ → Bool :=
  fun a =>
    if h1 : outOff ≤ a ∧ a < outOff + m then
      P521UniformTMPvsNPBridge.evalEncodedCircuit n m s enc x ⟨a - outOff, by omega⟩
    else if h2 : wireOff + n ≤ a ∧ a < wireOff + n + s then
      P521UniformTMPvsNPBridge.evalEncodedWire n m s enc x s le_rfl ⟨a - wireOff, by omega⟩
    else
      mem a

theorem evalCircuitMemOut_out (n m s wireOff outOff : ℕ)
    (enc : Bits (P521UniformTMPvsNPBridge.circEncBits n m s)) (x : Bits n)
    (mem : ℕ → Bool) (j : Fin m) :
    evalCircuitMemOut n m s wireOff outOff enc x mem (outOff + j.val) =
      P521UniformTMPvsNPBridge.evalEncodedCircuit n m s enc x j := by
  unfold evalCircuitMemOut
  have h1 : outOff ≤ outOff + j.val ∧ outOff + j.val < outOff + m := by omega
  rw [dite_eq_left h1]
  exact congrArg (P521UniformTMPvsNPBridge.evalEncodedCircuit n m s enc x)
    (Fin.ext (Nat.add_sub_cancel_left outOff j.val))

theorem evalCircuitMemOut_other (n m s wireOff outOff : ℕ)
    (enc : Bits (P521UniformTMPvsNPBridge.circEncBits n m s)) (x : Bits n)
    (mem : ℕ → Bool) (a : ℕ)
    (hOut : a < outOff ∨ outOff + m ≤ a)
    (hWire : a < wireOff + n ∨ wireOff + n + s ≤ a) :
    evalCircuitMemOut n m s wireOff outOff enc x mem a = mem a := by
  unfold evalCircuitMemOut
  have h1 : ¬ (outOff ≤ a ∧ a < outOff + m) := by omega
  have h2 : ¬ (wireOff + n ≤ a ∧ a < wireOff + n + s) := by omega
  rw [dite_eq_right h1, dite_eq_right h2]

/-- Structured 20-register bank view preserving `reg 0..5` and `reg 16..19` from `regs₀`
while tracking working registers `reg 6..15`. -/
def mkBank20 {K : ℕ} (reg : Fin 20 → Fin K) (regs₀ : Fin K → ℕ)
    (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) : Fin K → ℕ :=
  updateReg (updateReg (updateReg (updateReg (updateReg
    (updateReg (updateReg (updateReg (updateReg (updateReg regs₀
      (reg 6) v6) (reg 7) v7) (reg 8) v8) (reg 9) v9) (reg 10) v10)
      (reg 11) v11) (reg 12) v12) (reg 13) v13) (reg 14) v14) (reg 15) v15

private theorem mkBank20_apply_fin {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) (i : Fin 20) :
    mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 (reg i) =
      if i = 6 then v6
      else if i = 7 then v7
      else if i = 8 then v8
      else if i = 9 then v9
      else if i = 10 then v10
      else if i = 11 then v11
      else if i = 12 then v12
      else if i = 13 then v13
      else if i = 14 then v14
      else if i = 15 then v15
      else regs₀ (reg i) := by
  have hne : ∀ (a b : Fin 20), a ≠ b → reg a ≠ reg b := fun _ _ h heq => h (hInj heq)
  fin_cases i <;> simp [mkBank20, hne]

private theorem mkBank20_in {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ)
    (i : Fin 20) (hi : i.val < 6) :
    mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 (reg i) = regs₀ (reg i) := by
  rw [mkBank20_apply_fin hInj]
  fin_cases i
  all_goals dsimp only at hi; try omega
  all_goals simp

private theorem mkBank20_z {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    {regs₀ : Fin K → ℕ} (hZero : ∀ i : Fin 20, 6 ≤ i.val → regs₀ (reg i) = 0)
    (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) (i : Fin 20) (hi : 16 ≤ i.val) :
    mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 (reg i) = 0 := by
  rw [mkBank20_apply_fin hInj]
  have hz := hZero i (by omega)
  fin_cases i
  all_goals dsimp only at hi; try omega
  all_goals simpa using hz

private theorem mkBank20_get6 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) :
    mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 (reg 6) = v6 := by
  simpa using mkBank20_apply_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 6

private theorem mkBank20_get7 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) :
    mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 (reg 7) = v7 := by
  simpa using mkBank20_apply_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 7

private theorem mkBank20_get8 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) :
    mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 (reg 8) = v8 := by
  simpa using mkBank20_apply_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 8

private theorem mkBank20_get9 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) :
    mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 (reg 9) = v9 := by
  simpa using mkBank20_apply_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 9

private theorem mkBank20_get10 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) :
    mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 (reg 10) = v10 := by
  simpa using mkBank20_apply_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 10

private theorem mkBank20_get11 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) :
    mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 (reg 11) = v11 := by
  simpa using mkBank20_apply_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 11

private theorem mkBank20_get12 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) :
    mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 (reg 12) = v12 := by
  simpa using mkBank20_apply_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 12

private theorem mkBank20_get13 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) :
    mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 (reg 13) = v13 := by
  simpa using mkBank20_apply_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 13

private theorem mkBank20_get14 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) :
    mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 (reg 14) = v14 := by
  simpa using mkBank20_apply_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 14

private theorem mkBank20_get15 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) :
    mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 (reg 15) = v15 := by
  simpa using mkBank20_apply_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 15

private theorem mkBank20_zero {K : ℕ} {reg : Fin 20 → Fin K}
    (regs₀ : Fin K → ℕ) (hZero : ∀ i : Fin 20, 6 ≤ i.val → regs₀ (reg i) = 0) :
    mkBank20 reg regs₀ 0 0 0 0 0 0 0 0 0 0 = regs₀ := by
  unfold mkBank20
  repeat rw [updateReg_eq_self_of_eq (hZero _ (by decide))]

private theorem mkBank20_upd_fin {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ)
    (j : Fin 20) (hj6 : 6 ≤ j.val) (hj15 : j.val ≤ 15) (w : ℕ) :
    updateReg (mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (reg j) w =
      mkBank20 reg regs₀
        (if j = 6 then w else v6)
        (if j = 7 then w else v7)
        (if j = 8 then w else v8)
        (if j = 9 then w else v9)
        (if j = 10 then w else v10)
        (if j = 11 then w else v11)
        (if j = 12 then w else v12)
        (if j = 13 then w else v13)
        (if j = 14 then w else v14)
        (if j = 15 then w else v15) := by
  have hne : ∀ (a b : Fin 20), a ≠ b → reg a ≠ reg b := fun _ _ h heq => h (hInj heq)
  funext r
  fin_cases j
  all_goals dsimp only at hj6 hj15; try omega
  all_goals
    by_cases h15 : r = reg 15
    · subst h15; simp [mkBank20, hne]
    · by_cases h14 : r = reg 14
      · subst h14; simp [mkBank20, hne]
      · by_cases h13 : r = reg 13
        · subst h13; simp [mkBank20, hne]
        · by_cases h12 : r = reg 12
          · subst h12; simp [mkBank20, hne]
          · by_cases h11 : r = reg 11
            · subst h11; simp [mkBank20, hne]
            · by_cases h10 : r = reg 10
              · subst h10; simp [mkBank20, hne]
              · by_cases h9 : r = reg 9
                · subst h9; simp [mkBank20, hne]
                · by_cases h8 : r = reg 8
                  · subst h8; simp [mkBank20, hne]
                  · by_cases h7 : r = reg 7
                    · subst h7; simp [mkBank20, hne]
                    · by_cases h6 : r = reg 6
                      · subst h6; simp [mkBank20, hne]
                      · simp [mkBank20, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6]

private theorem mkBank20_set6 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 w : ℕ) :
    updateReg (mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (reg 6) w =
      mkBank20 reg regs₀ w v7 v8 v9 v10 v11 v12 v13 v14 v15 := by
  simpa using mkBank20_upd_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 6 (by decide) (by decide) w

private theorem mkBank20_set7 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 w : ℕ) :
    updateReg (mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (reg 7) w =
      mkBank20 reg regs₀ v6 w v8 v9 v10 v11 v12 v13 v14 v15 := by
  simpa using mkBank20_upd_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 7 (by decide) (by decide) w

private theorem mkBank20_set8 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 w : ℕ) :
    updateReg (mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (reg 8) w =
      mkBank20 reg regs₀ v6 v7 w v9 v10 v11 v12 v13 v14 v15 := by
  simpa using mkBank20_upd_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 8 (by decide) (by decide) w

private theorem mkBank20_set9 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 w : ℕ) :
    updateReg (mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (reg 9) w =
      mkBank20 reg regs₀ v6 v7 v8 w v10 v11 v12 v13 v14 v15 := by
  simpa using mkBank20_upd_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 9 (by decide) (by decide) w

private theorem mkBank20_set10 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 w : ℕ) :
    updateReg (mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (reg 10) w =
      mkBank20 reg regs₀ v6 v7 v8 v9 w v11 v12 v13 v14 v15 := by
  simpa using mkBank20_upd_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 10 (by decide) (by decide) w

private theorem mkBank20_set11 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 w : ℕ) :
    updateReg (mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (reg 11) w =
      mkBank20 reg regs₀ v6 v7 v8 v9 v10 w v12 v13 v14 v15 := by
  simpa using mkBank20_upd_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 11 (by decide) (by decide) w

private theorem mkBank20_set12 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 w : ℕ) :
    updateReg (mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (reg 12) w =
      mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 w v13 v14 v15 := by
  simpa using mkBank20_upd_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 12 (by decide) (by decide) w

private theorem mkBank20_set13 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 w : ℕ) :
    updateReg (mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (reg 13) w =
      mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 w v14 v15 := by
  simpa using mkBank20_upd_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 13 (by decide) (by decide) w

private theorem mkBank20_set14 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 w : ℕ) :
    updateReg (mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (reg 14) w =
      mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 w v15 := by
  simpa using mkBank20_upd_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 14 (by decide) (by decide) w

private theorem mkBank20_set15 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 w : ℕ) :
    updateReg (mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (reg 15) w =
      mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 w := by
  simpa using mkBank20_upd_fin hInj regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 15 (by decide) (by decide) w

private theorem mkBank20_noop_ge16 {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    {regs₀ : Fin K → ℕ} (hZero : ∀ i : Fin 20, 6 ≤ i.val → regs₀ (reg i) = 0)
    (v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) (i : Fin 20) (hi : 16 ≤ i.val) :
    updateReg (mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (reg i) 0 =
      mkBank20 reg regs₀ v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 :=
  updateReg_eq_self_of_eq (mkBank20_z hInj hZero v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 i hi)

private theorem regNe {K : ℕ} {reg : Fin 20 → Fin K} (hInj : Function.Injective reg)
    (a b : Fin 20) (h : a ≠ b := by decide) : reg a ≠ reg b :=
  fun e => h (hInj e)

/-- Setup sub-program for `evalCircuitSubTM` (initializes `reg 6..11`). -/
def evalCircuitSetup {K : ℕ} (reg : Fin 20 → Fin K) : SubTM :=
  (addReg (reg 0) (reg 2) (reg 6) (reg 19)).seq
    ((copyReg (reg 6) (reg 7) (reg 19)).seq
      ((doubleReg (reg 7) (reg 18) (reg 19)).seq
        ((incConst (reg 7) 3).seq
          ((copyReg (reg 2) (reg 8) (reg 19)).seq
            ((copyReg (reg 3) (reg 9) (reg 19)).seq
              ((copyReg (reg 0) (reg 10) (reg 19)).seq
                (addReg (reg 4) (reg 0) (reg 11) (reg 19))))))))

/-- Single-gate evaluation body for `evalCircuitSubTM`. -/
def evalCircuitGateBody {K : ℕ} (reg : Fin 20 → Fin K) : SubTM :=
  (copyReg (reg 9) (reg 12) (reg 19)).seq
    ((incConst (reg 12) 3).seq
      ((addReg (reg 12) (reg 6) (reg 13) (reg 19)).seq
        ((orAndScanSubTM (reg 12) (reg 4) (reg 10) (reg 14)
            (reg 16) (reg 17) (reg 18) (reg 19)).seq
          ((orAndScanSubTM (reg 13) (reg 4) (reg 10) (reg 15)
              (reg 16) (reg 17) (reg 18) (reg 19)).seq
            ((copyReg (reg 9) (reg 12) (reg 19)).seq
              ((primInc (reg 12)).seq
                ((copyReg (reg 12) (reg 13) (reg 19)).seq
                  ((primInc (reg 13)).seq
                    ((SubTM.ite
                        (decodeGateOpTest
                          (primTestMem (reg 9))
                          (primTestMem (reg 12))
                          (primTestMem (reg 13))
                          (testRegNonzero (reg 14))
                          (testRegNonzero (reg 15)))
                        (primSetMem (reg 11) true)
                        (primSetMem (reg 11) false)).seq
                      ((addIntoReg (reg 7) (reg 9) (reg 19)).seq
                        ((primInc (reg 10)).seq
                          ((primInc (reg 11)).seq
                            ((clearReg (reg 12)).seq
                              ((clearReg (reg 13)).seq
                                ((clearReg (reg 14)).seq (clearReg (reg 15)))))))))))))))))

/-- Single-output evaluation body for `evalCircuitSubTM`. -/
def evalCircuitOutBody {K : ℕ} (reg : Fin 20 → Fin K) : SubTM :=
  (orAndScanSubTM (reg 9) (reg 4) (reg 6) (reg 14)
      (reg 16) (reg 17) (reg 18) (reg 19)).seq
    ((SubTM.ite (testRegNonzero (reg 14))
        (primSetMem (reg 11) true)
        (primSetMem (reg 11) false)).seq
      ((addIntoReg (reg 6) (reg 9) (reg 19)).seq
        ((primInc (reg 11)).seq (clearReg (reg 14)))))

/-- Final register-cleanup sub-program for `evalCircuitSubTM`. -/
def evalCircuitCleanup {K : ℕ} (reg : Fin 20 → Fin K) : SubTM :=
  (clearReg (reg 6)).seq
    ((clearReg (reg 7)).seq
      ((clearReg (reg 9)).seq
        ((clearReg (reg 10)).seq (clearReg (reg 11)))))

/-- Composable polynomial-time `SubTM` evaluator for Shield 35's canonical one-hot `BoolCircuit`
encoding (`evalEncodedCircuit n m s enc x`), parameterized over any 20 injective registers
`reg : Fin 20 → Fin K`:
- `reg 0 = n`, `reg 1 = m`, `reg 2 = s`, `reg 3 = encOff`, `reg 4 = wireOff`, `reg 5 = outOff`
  (all preserved!),
- `reg 6..19` are working registers (cleared to `0` on exit!). -/
def evalCircuitSubTM {K : ℕ} (reg : Fin 20 → Fin K) : SubTM :=
  (evalCircuitSetup reg).seq
    ((SubTM.whileLoop (primDecTest (reg 8)) (evalCircuitGateBody reg)).seq
      (((copyReg (reg 1) (reg 8) (reg 19)).seq (copyReg (reg 5) (reg 11) (reg 19))).seq
        ((SubTM.whileLoop (primDecTest (reg 8)) (evalCircuitOutBody reg)).seq
          (evalCircuitCleanup reg))))

private theorem evalCircuitSetup_runsWithin {K : ℕ} {reg : Fin 20 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool)
    (n m s encOff wireOff outOff : ℕ)
    (hN : regs (reg 0) = n) (hS : regs (reg 2) = s)
    (hEncOff : regs (reg 3) = encOff) (hWireOff : regs (reg 4) = wireOff)
    (hZero : ∀ i : Fin 20, 6 ≤ i.val → regs (reg i) = 0) :
    let P := n + m + s + encOff + wireOff + outOff + 10
    let gw := P521UniformTMPvsNPBridge.gateEncBits n s
    (evalCircuitSetup reg).RunsWithin
      (10000 * (K + 4) * P ^ 4) (-1) (rmTape regs mem pos) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw s encOff n (wireOff + n) 0 0 0 0) mem pos) := by
  intro P gw
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  have hP12 : P ≤ P ^ 2 := by
    have : P * 1 ≤ P * P := Nat.mul_le_mul_left P hP1
    have hp : P * P = P ^ 2 := by generalize P = X; ring
    omega
  have hP24 : P ^ 2 ≤ P ^ 4 := by
    have h1 : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP1
    have : P ^ 2 * 1 ≤ P ^ 2 * P ^ 2 := Nat.mul_le_mul_left (P ^ 2) h1
    have hp : P ^ 2 * P ^ 2 = P ^ 4 := by generalize P = X; ring
    omega
  have hgw_def : 2 * (n + s) + 3 = gw := by
    dsimp only [gw, P521UniformTMPvsNPBridge.gateEncBits]; omega
  have hinit_bk : regs = mkBank20 reg regs 0 0 0 0 0 0 0 0 0 0 := (mkBank20_zero regs hZero).symm
  have hs1 : (addReg (reg 0) (reg 2) (reg 6) (reg 19)).RunsWithin
      (1000 * (K + 4) * P ^ 4) (-1) (rmTape regs mem pos) (-1)
      (rmTape (mkBank20 reg regs (n + s) 0 0 0 0 0 0 0 0 0) mem pos) := by
    have h := addReg_runsWithin
      (regNe hInj 0 6) (regNe hInj 0 19) (regNe hInj 2 6) (regNe hInj 2 19) (regNe hInj 6 19)
      (mkBank20 reg regs 0 0 0 0 0 0 0 0 0 0) mem pos
    rw [mkBank20_in hInj _ _ _ _ _ _ _ _ _ _ _ 0 (by decide), hN,
        mkBank20_in hInj _ _ _ _ _ _ _ _ _ _ _ 2 (by decide), hS,
        mkBank20_get6 hInj, mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
        mkBank20_set6 hInj, mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
        ← hinit_bk] at h
    refine h.mono ?_
    have : (n + s + 0 + 0 + 2) ^ 2 ≤ P ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2) hP24
    calc 310 * (K + 4) * (n + s + 0 + 0 + 2) ^ 2 ≤ 310 * (K + 4) * P ^ 4 :=
          Nat.mul_le_mul_left _ this
      _ ≤ 1000 * (K + 4) * P ^ 4 := Nat.mul_le_mul_right _ (by omega)
  have hs2 : (copyReg (reg 6) (reg 7) (reg 19)).RunsWithin
      (1000 * (K + 4) * P ^ 4) (-1)
      (rmTape (mkBank20 reg regs (n + s) 0 0 0 0 0 0 0 0 0) mem pos) (-1)
      (rmTape (mkBank20 reg regs (n + s) (n + s) 0 0 0 0 0 0 0 0) mem pos) := by
    have h := copyReg_runsWithin (regNe hInj 6 7) (regNe hInj 6 19) (regNe hInj 7 19)
      (mkBank20 reg regs (n + s) 0 0 0 0 0 0 0 0 0) mem pos
    rw [mkBank20_get6 hInj, mkBank20_get7 hInj,
        mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
        mkBank20_set7 hInj, mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at h
    refine h.mono ?_
    have : (n + s + 0 + 0 + 2) ^ 2 ≤ P ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2) hP24
    calc 66 * (K + 4) * (n + s + 0 + 0 + 2) ^ 2 ≤ 66 * (K + 4) * P ^ 4 :=
          Nat.mul_le_mul_left _ this
      _ ≤ 1000 * (K + 4) * P ^ 4 := Nat.mul_le_mul_right _ (by omega)
  have hs3 : (doubleReg (reg 7) (reg 18) (reg 19)).RunsWithin
      (2000 * (K + 4) * P ^ 4) (-1)
      (rmTape (mkBank20 reg regs (n + s) (n + s) 0 0 0 0 0 0 0 0) mem pos) (-1)
      (rmTape (mkBank20 reg regs (n + s) (2 * (n + s)) 0 0 0 0 0 0 0 0) mem pos) := by
    have h := doubleReg_runsWithin (regNe hInj 7 18) (regNe hInj 7 19) (regNe hInj 18 19)
      (mkBank20 reg regs (n + s) (n + s) 0 0 0 0 0 0 0 0) mem pos
    rw [mkBank20_get7 hInj,
        mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 18 (by decide),
        mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
        mkBank20_set7 hInj,
        mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 18 (by decide),
        mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at h
    refine h.mono ?_
    have h1 : (2 * (n + s) + 0 + 0 + 2) ^ 2 ≤ (2 * P) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    have h2 : (2 * P) ^ 2 ≤ 4 * P ^ 4 := by
      have hp : (2 * P) ^ 2 = 4 * P ^ 2 := by generalize P = X; ring
      rw [hp]; exact Nat.mul_le_mul_left 4 hP24
    calc 320 * (K + 4) * (2 * (n + s) + 0 + 0 + 2) ^ 2
        ≤ 320 * (K + 4) * (4 * P ^ 4) := Nat.mul_le_mul_left _ (le_trans h1 h2)
      _ = 1280 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring
      _ ≤ 2000 * (K + 4) * P ^ 4 := Nat.mul_le_mul_right _ (by omega)
  have hs4 : (incConst (reg 7) 3).RunsWithin
      (1000 * (K + 4) * P ^ 4) (-1)
      (rmTape (mkBank20 reg regs (n + s) (2 * (n + s)) 0 0 0 0 0 0 0 0) mem pos) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw 0 0 0 0 0 0 0 0) mem pos) := by
    have h := incConst_runsWithin (reg 7) 3
      (mkBank20 reg regs (n + s) (2 * (n + s)) 0 0 0 0 0 0 0 0) mem pos
    rw [mkBank20_get7 hInj, hgw_def, mkBank20_set7 hInj] at h
    refine h.mono ?_
    have hle : gw + 1 ≤ 2 * P ^ 4 := by
      have : gw + 1 ≤ 2 * P := by rw [← hgw_def]; dsimp only [P]; omega
      have : 2 * P ≤ 2 * P ^ 4 := Nat.mul_le_mul_left 2 (le_trans hP12 hP24)
      omega
    calc 6 * (K + 4) * (3 + 1) * (gw + 1)
        = 24 * (K + 4) * (gw + 1) := by ring
      _ ≤ 24 * (K + 4) * (2 * P ^ 4) := Nat.mul_le_mul_left _ hle
      _ = 48 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring
      _ ≤ 1000 * (K + 4) * P ^ 4 := Nat.mul_le_mul_right _ (by omega)
  have hs5 : (copyReg (reg 2) (reg 8) (reg 19)).RunsWithin
      (1000 * (K + 4) * P ^ 4) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw 0 0 0 0 0 0 0 0) mem pos) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw s 0 0 0 0 0 0 0) mem pos) := by
    have h := copyReg_runsWithin (regNe hInj 2 8) (regNe hInj 2 19) (regNe hInj 8 19)
      (mkBank20 reg regs (n + s) gw 0 0 0 0 0 0 0 0) mem pos
    rw [mkBank20_in hInj _ _ _ _ _ _ _ _ _ _ _ 2 (by decide), hS,
        mkBank20_get8 hInj, mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
        mkBank20_set8 hInj, mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at h
    refine h.mono ?_
    have : (s + 0 + 0 + 2) ^ 2 ≤ P ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2) hP24
    calc 66 * (K + 4) * (s + 0 + 0 + 2) ^ 2 ≤ 66 * (K + 4) * P ^ 4 := Nat.mul_le_mul_left _ this
      _ ≤ 1000 * (K + 4) * P ^ 4 := Nat.mul_le_mul_right _ (by omega)
  have hs6 : (copyReg (reg 3) (reg 9) (reg 19)).RunsWithin
      (1000 * (K + 4) * P ^ 4) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw s 0 0 0 0 0 0 0) mem pos) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw s encOff 0 0 0 0 0 0) mem pos) := by
    have h := copyReg_runsWithin (regNe hInj 3 9) (regNe hInj 3 19) (regNe hInj 9 19)
      (mkBank20 reg regs (n + s) gw s 0 0 0 0 0 0 0) mem pos
    rw [mkBank20_in hInj _ _ _ _ _ _ _ _ _ _ _ 3 (by decide), hEncOff,
        mkBank20_get9 hInj, mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
        mkBank20_set9 hInj, mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at h
    refine h.mono ?_
    have : (encOff + 0 + 0 + 2) ^ 2 ≤ P ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2) hP24
    calc 66 * (K + 4) * (encOff + 0 + 0 + 2) ^ 2 ≤ 66 * (K + 4) * P ^ 4 :=
          Nat.mul_le_mul_left _ this
      _ ≤ 1000 * (K + 4) * P ^ 4 := Nat.mul_le_mul_right _ (by omega)
  have hs7 : (copyReg (reg 0) (reg 10) (reg 19)).RunsWithin
      (1000 * (K + 4) * P ^ 4) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw s encOff 0 0 0 0 0 0) mem pos) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw s encOff n 0 0 0 0 0) mem pos) := by
    have h := copyReg_runsWithin (regNe hInj 0 10) (regNe hInj 0 19) (regNe hInj 10 19)
      (mkBank20 reg regs (n + s) gw s encOff 0 0 0 0 0 0) mem pos
    rw [mkBank20_in hInj _ _ _ _ _ _ _ _ _ _ _ 0 (by decide), hN,
        mkBank20_get10 hInj, mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
        mkBank20_set10 hInj, mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at h
    refine h.mono ?_
    have : (n + 0 + 0 + 2) ^ 2 ≤ P ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2) hP24
    calc 66 * (K + 4) * (n + 0 + 0 + 2) ^ 2 ≤ 66 * (K + 4) * P ^ 4 := Nat.mul_le_mul_left _ this
      _ ≤ 1000 * (K + 4) * P ^ 4 := Nat.mul_le_mul_right _ (by omega)
  have hs8 : (addReg (reg 4) (reg 0) (reg 11) (reg 19)).RunsWithin
      (1000 * (K + 4) * P ^ 4) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw s encOff n 0 0 0 0 0) mem pos) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw s encOff n (wireOff + n) 0 0 0 0) mem pos) := by
    have h := addReg_runsWithin
      (regNe hInj 4 11) (regNe hInj 4 19) (regNe hInj 0 11) (regNe hInj 0 19) (regNe hInj 11 19)
      (mkBank20 reg regs (n + s) gw s encOff n 0 0 0 0 0) mem pos
    rw [mkBank20_in hInj _ _ _ _ _ _ _ _ _ _ _ 4 (by decide), hWireOff,
        mkBank20_in hInj _ _ _ _ _ _ _ _ _ _ _ 0 (by decide), hN,
        mkBank20_get11 hInj, mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
        mkBank20_set11 hInj, mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at h
    refine h.mono ?_
    have : (wireOff + n + 0 + 0 + 2) ^ 2 ≤ P ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2) hP24
    calc 310 * (K + 4) * (wireOff + n + 0 + 0 + 2) ^ 2 ≤ 310 * (K + 4) * P ^ 4 :=
          Nat.mul_le_mul_left _ this
      _ ≤ 1000 * (K + 4) * P ^ 4 := Nat.mul_le_mul_right _ (by omega)
  refine (SubTM.seq_runsWithin hs1 (SubTM.seq_runsWithin hs2 (SubTM.seq_runsWithin hs3
    (SubTM.seq_runsWithin hs4 (SubTM.seq_runsWithin hs5 (SubTM.seq_runsWithin hs6
    (SubTM.seq_runsWithin hs7 hs8))))))).mono ?_
  generalize (K + 4) * P ^ 4 = Z
  have h1 : 1000 * (K + 4) * P ^ 4 = 1000 * ((K + 4) * P ^ 4) := by ring
  have h2 : 2000 * (K + 4) * P ^ 4 = 2000 * ((K + 4) * P ^ 4) := by ring
  have h10 : 10000 * (K + 4) * P ^ 4 = 10000 * ((K + 4) * P ^ 4) := by ring
  omega

def evalCircuitMemGate (n m s wireOff : ℕ)
    (enc : Bits (P521UniformTMPvsNPBridge.circEncBits n m s)) (x : Bits n)
    (mem : ℕ → Bool) (k : ℕ) (a : ℕ) : Bool :=
  if h : wireOff + n ≤ a ∧ a < wireOff + n + k ∧ a < wireOff + n + s then
    P521UniformTMPvsNPBridge.evalEncodedWire n m s enc x s le_rfl ⟨a - wireOff, by omega⟩
  else
    mem a

private theorem evalCircuitGateBody_runsWithin {K : ℕ} {reg : Fin 20 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool)
    (n m s encOff wireOff outOff : ℕ)
    (hWireOff : regs (reg 4) = wireOff)
    (hZero : ∀ i : Fin 20, 6 ≤ i.val → regs (reg i) = 0)
    (enc : Bits (P521UniformTMPvsNPBridge.circEncBits n m s)) (x : Bits n)
    (k rem : ℕ) (hk_lt : k < s)
    (hmemGate_enc : ∀ i : Fin (P521UniformTMPvsNPBridge.circEncBits n m s),
      evalCircuitMemGate n m s wireOff enc x mem k (encOff + i.val) = enc i)
    (hmemGate_wire : ∀ u : Fin (n + k),
      evalCircuitMemGate n m s wireOff enc x mem k (wireOff + u.val) =
        P521UniformTMPvsNPBridge.evalEncodedWire n m s enc x k (by omega) u) :
    let P := n + m + s + encOff + wireOff + outOff + 10
    let gw := P521UniformTMPvsNPBridge.gateEncBits n s
    (evalCircuitGateBody reg).RunsWithin
      (100000 * (K + 4) * P ^ 4) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw rem (encOff + k * gw) (n + k) (wireOff + n + k)
        0 0 0 0) (evalCircuitMemGate n m s wireOff enc x mem k) pos)
      (-1)
      (rmTape (mkBank20 reg regs (n + s) gw rem (encOff + (k + 1) * gw) (n + (k + 1))
        (wireOff + n + (k + 1)) 0 0 0 0) (evalCircuitMemGate n m s wireOff enc x mem (k + 1))
        pos) := by
  intro P gw
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  have hP12 : P ≤ P ^ 2 := by
    have : P * 1 ≤ P * P := Nat.mul_le_mul_left P hP1
    have hp : P * P = P ^ 2 := by generalize P = X; ring
    omega
  have hP24 : P ^ 2 ≤ P ^ 4 := by
    have h1 : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP1
    have : P ^ 2 * 1 ≤ P ^ 2 * P ^ 2 := Nat.mul_le_mul_left (P ^ 2) h1
    have hp : P ^ 2 * P ^ 2 = P ^ 4 := by generalize P = X; ring
    omega
  have hcirc_le : encOff + P521UniformTMPvsNPBridge.circEncBits n m s ≤ 4 * P ^ 2 := by
    unfold P521UniformTMPvsNPBridge.circEncBits P521UniformTMPvsNPBridge.gateEncBits
    have h1 : s * (3 + 2 * (n + s)) ≤ P * (2 * P) :=
      Nat.mul_le_mul (by dsimp only [P]; omega) (by dsimp only [P]; omega)
    have h2 : m * (n + s) ≤ P * P :=
      Nat.mul_le_mul (by dsimp only [P]; omega) (by dsimp only [P]; omega)
    have h3 : encOff ≤ P ^ 2 := le_trans (by dsimp only [P]; omega) hP12
    have h4 : P * (2 * P) + P * P = 3 * P ^ 2 := by generalize P = X; ring
    omega
  let base := encOff + k * gw
  let mmk := evalCircuitMemGate n m s wireOff enc x mem k
  let mmk1 := evalCircuitMemGate n m s wireOff enc x mem (k + 1)
  have hbase_gw_le : (k + 1) * gw ≤ P521UniformTMPvsNPBridge.circEncBits n m s := by
    dsimp only [gw]; unfold P521UniformTMPvsNPBridge.circEncBits
    have : (k + 1) * P521UniformTMPvsNPBridge.gateEncBits n s ≤
        s * P521UniformTMPvsNPBridge.gateEncBits n s :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hbase_le : base + gw ≤ 4 * P ^ 2 := by
    have : encOff + k * gw + gw = encOff + (k + 1) * gw := by ring
    dsimp only [base]; omega
  have hgw_val : gw = 3 + 2 * (n + s) := rfl
  -- Step 1: `reg 12 := base`
  have hb1 := copyReg_runsWithin (regNe hInj 9 12) (regNe hInj 9 19) (regNe hInj 12 19)
    (mkBank20 reg regs (n + s) gw rem base (n + k) (wireOff + n + k) 0 0 0 0) mmk pos
  rw [mkBank20_get9 hInj, mkBank20_get12 hInj,
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
      mkBank20_set12 hInj, mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at hb1
  -- Step 2: `reg 12 := base + 3`
  have hb2 := incConst_runsWithin (reg 12) 3
    (mkBank20 reg regs (n + s) gw rem base (n + k) (wireOff + n + k) base 0 0 0) mmk pos
  rw [mkBank20_get12 hInj, mkBank20_set12 hInj] at hb2
  -- Step 3: `reg 13 := base + 3 + (n + s)`
  have hb3 := addReg_runsWithin
    (regNe hInj 12 13) (regNe hInj 12 19) (regNe hInj 6 13) (regNe hInj 6 19) (regNe hInj 13 19)
    (mkBank20 reg regs (n + s) gw rem base (n + k) (wireOff + n + k) (base + 3) 0 0 0) mmk pos
  rw [mkBank20_get12 hInj, mkBank20_get6 hInj, mkBank20_get13 hInj,
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
      mkBank20_set13 hInj, mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at hb3
  -- Step 4: left `orAndScanSubTM`
  let cntA := orAndCount mmk (base + 3) wireOff (n + k)
  have hcntA_le : cntA ≤ n + k := orAndCount_le _ _ _ _
  have hb4 := orAndScanSubTM_runsWithin
    (regNe hInj 12 14) (regNe hInj 12 17) (regNe hInj 12 19)
    (regNe hInj 4 14) (regNe hInj 4 17) (regNe hInj 4 18) (regNe hInj 4 19)
    (regNe hInj 10 14) (regNe hInj 10 16) (regNe hInj 10 17) (regNe hInj 10 18) (regNe hInj 10 19)
    (regNe hInj 14 16) (regNe hInj 14 17) (regNe hInj 14 18) (regNe hInj 14 19)
    (regNe hInj 16 17) (regNe hInj 16 18) (regNe hInj 16 19)
    (regNe hInj 17 18) (regNe hInj 17 19) (regNe hInj 18 19)
    (mkBank20 reg regs (n + s) gw rem base (n + k) (wireOff + n + k)
      (base + 3) (base + 3 + (n + s)) 0 0) mmk pos
  rw [mkBank20_get12 hInj, mkBank20_in hInj _ _ _ _ _ _ _ _ _ _ _ 4 (by decide), hWireOff,
      mkBank20_get10 hInj, mkBank20_get14 hInj,
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 16 (by decide),
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 17 (by decide),
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 18 (by decide),
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
      mkBank20_set14 hInj,
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 16 (by decide),
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 17 (by decide),
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 18 (by decide),
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at hb4
  -- Step 5: right `orAndScanSubTM`
  let cntB := orAndCount mmk (base + 3 + (n + s)) wireOff (n + k)
  have hcntB_le : cntB ≤ n + k := orAndCount_le _ _ _ _
  have hb5 := orAndScanSubTM_runsWithin
    (regNe hInj 13 15) (regNe hInj 13 17) (regNe hInj 13 19)
    (regNe hInj 4 15) (regNe hInj 4 17) (regNe hInj 4 18) (regNe hInj 4 19)
    (regNe hInj 10 15) (regNe hInj 10 16) (regNe hInj 10 17) (regNe hInj 10 18) (regNe hInj 10 19)
    (regNe hInj 15 16) (regNe hInj 15 17) (regNe hInj 15 18) (regNe hInj 15 19)
    (regNe hInj 16 17) (regNe hInj 16 18) (regNe hInj 16 19)
    (regNe hInj 17 18) (regNe hInj 17 19) (regNe hInj 18 19)
    (mkBank20 reg regs (n + s) gw rem base (n + k) (wireOff + n + k)
      (base + 3) (base + 3 + (n + s)) cntA 0) mmk pos
  rw [mkBank20_get13 hInj, mkBank20_in hInj _ _ _ _ _ _ _ _ _ _ _ 4 (by decide), hWireOff,
      mkBank20_get10 hInj, mkBank20_get15 hInj,
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 16 (by decide),
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 17 (by decide),
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 18 (by decide),
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
      mkBank20_set15 hInj,
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 16 (by decide),
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 17 (by decide),
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 18 (by decide),
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at hb5
  -- Steps 6-9: `reg 12 := base + 1`, `reg 13 := base + 2`
  have hb6 := copyReg_runsWithin (regNe hInj 9 12) (regNe hInj 9 19) (regNe hInj 12 19)
    (mkBank20 reg regs (n + s) gw rem base (n + k) (wireOff + n + k)
      (base + 3) (base + 3 + (n + s)) cntA cntB) mmk pos
  rw [mkBank20_get9 hInj, mkBank20_get12 hInj,
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
      mkBank20_set12 hInj, mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at hb6
  have hb7 := primInc_runsWithin (reg 12)
    (mkBank20 reg regs (n + s) gw rem base (n + k) (wireOff + n + k)
      base (base + 3 + (n + s)) cntA cntB) mmk pos
  rw [mkBank20_get12 hInj, mkBank20_set12 hInj] at hb7
  have hb8 := copyReg_runsWithin (regNe hInj 12 13) (regNe hInj 12 19) (regNe hInj 13 19)
    (mkBank20 reg regs (n + s) gw rem base (n + k) (wireOff + n + k)
      (base + 1) (base + 3 + (n + s)) cntA cntB) mmk pos
  rw [mkBank20_get12 hInj, mkBank20_get13 hInj,
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
      mkBank20_set13 hInj, mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at hb8
  have hb9 := primInc_runsWithin (reg 13)
    (mkBank20 reg regs (n + s) gw rem base (n + k) (wireOff + n + k)
      (base + 1) (base + 1) cntA cntB) mmk pos
  rw [mkBank20_get13 hInj, mkBank20_set13 hInj] at hb9
  have h112 : base + 1 + 1 = base + 2 := by omega
  -- Step 10: `decodeGateOpTest` & write `mmk1`!
  let rgEval := mkBank20 reg regs (n + s) gw rem base (n + k) (wireOff + n + k)
    (base + 1) (base + 2) cntA cntB
  have ht0 := primTestMem_runsWithin (reg 9) rgEval mmk pos
  have ht1 := primTestMem_runsWithin (reg 12) rgEval mmk pos
  have ht2 := primTestMem_runsWithin (reg 13) rgEval mmk pos
  have hta := testRegNonzero_runsWithin (reg 14) rgEval mmk pos
  have htb := testRegNonzero_runsWithin (reg 15) rgEval mmk pos
  dsimp only [rgEval] at ht0 ht1 ht2 hta htb
  rw [mkBank20_get9 hInj] at ht0
  rw [mkBank20_get12 hInj] at ht1
  rw [mkBank20_get13 hInj] at ht2
  simp only [mkBank20_get14 hInj] at hta
  simp only [mkBank20_get15 hInj] at htb
  have hdec := decodeGateOpTest_runsWithin_pure ht0 ht1 ht2 hta htb
  have hgval_eq : P521UniformTMPvsNPBridge.decodeGateOp
      (mmk base) (mmk (base + 1)) (mmk (base + 2))
      (decide (0 < cntA)) (decide (0 < cntB)) =
      P521UniformTMPvsNPBridge.evalEncodedWire n m s enc x s le_rfl ⟨n + k, by omega⟩ := by
    have hpre := evalEncodedWire_prefix' n m s enc x (by omega : k + 1 ≤ s) le_rfl
      ⟨n + k, by omega⟩
    rw [hpre]
    dsimp only [P521UniformTMPvsNPBridge.evalEncodedWire]
    have hnotlt : ¬ (n + k < n + k) := by omega
    simp only [hnotlt, ↓reduceDIte]
    have hlt_c : ∀ d < gw, k * gw + d < P521UniformTMPvsNPBridge.circEncBits n m s := by
      intro d hd
      have : (k + 1) * gw = k * gw + gw := by ring
      omega
    have hm0 : mmk base = enc ⟨k * gw + 0, hlt_c 0 (by omega)⟩ := by
      have := hmemGate_enc ⟨k * gw + 0, hlt_c 0 (by omega)⟩
      dsimp only [base, mmk]; simpa [add_assoc] using this
    have hm1 : mmk (base + 1) = enc ⟨k * gw + 1, hlt_c 1 (by omega)⟩ := by
      have := hmemGate_enc ⟨k * gw + 1, hlt_c 1 (by omega)⟩
      dsimp only [base, mmk]; simpa [add_assoc] using this
    have hm2 : mmk (base + 2) = enc ⟨k * gw + 2, hlt_c 2 (by omega)⟩ := by
      have := hmemGate_enc ⟨k * gw + 2, hlt_c 2 (by omega)⟩
      dsimp only [base, mmk]; simpa [add_assoc] using this
    have ha_eq : decide (0 < cntA) = decide (∃ u : Fin (n + k),
        enc ⟨k * gw + (3 + u.val), hlt_c (3 + u.val) (by omega)⟩ = true ∧
        P521UniformTMPvsNPBridge.evalEncodedWire n m s enc x k (by omega) u = true) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [orAndCount_pos_iff]
      constructor
      · rintro ⟨u, hu, hsel, hw⟩
        refine ⟨⟨u, hu⟩, ?_, ?_⟩
        · have he := hmemGate_enc ⟨k * gw + (3 + u), hlt_c (3 + u) (by omega)⟩
          have haddr : base + 3 + u = encOff + (k * gw + (3 + u)) := by dsimp only [base]; omega
          dsimp only [mmk] at hsel
          rw [← haddr, hsel] at he
          exact he.symm
        · rw [← hmemGate_wire ⟨u, hu⟩]; exact hw
      · rintro ⟨u, hsel, hw⟩
        refine ⟨u.val, u.isLt, ?_, ?_⟩
        · have he := hmemGate_enc ⟨k * gw + (3 + u.val), hlt_c (3 + u.val) (by omega)⟩
          have haddr : base + 3 + u.val = encOff + (k * gw + (3 + u.val)) := by
            dsimp only [base]; omega
          dsimp only [mmk]; rw [haddr, he]; exact hsel
        · rw [← hw]; exact hmemGate_wire u
    have hb_eq : decide (0 < cntB) = decide (∃ u : Fin (n + k),
        enc ⟨k * gw + (3 + (n + s) + u.val), hlt_c (3 + (n + s) + u.val) (by omega)⟩ = true ∧
        P521UniformTMPvsNPBridge.evalEncodedWire n m s enc x k (by omega) u = true) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [orAndCount_pos_iff]
      constructor
      · rintro ⟨u, hu, hsel, hw⟩
        refine ⟨⟨u, hu⟩, ?_, ?_⟩
        · have he := hmemGate_enc
            ⟨k * gw + (3 + (n + s) + u), hlt_c (3 + (n + s) + u) (by omega)⟩
          have haddr : base + 3 + (n + s) + u = encOff + (k * gw + (3 + (n + s) + u)) := by
            dsimp only [base]; omega
          dsimp only [mmk] at hsel
          rw [← haddr, hsel] at he
          exact he.symm
        · rw [← hmemGate_wire ⟨u, hu⟩]; exact hw
      · rintro ⟨u, hsel, hw⟩
        refine ⟨u.val, u.isLt, ?_, ?_⟩
        · have he := hmemGate_enc
            ⟨k * gw + (3 + (n + s) + u.val), hlt_c (3 + (n + s) + u.val) (by omega)⟩
          have haddr : base + 3 + (n + s) + u.val =
              encOff + (k * gw + (3 + (n + s) + u.val)) := by
            dsimp only [base]; omega
          dsimp only [mmk]; rw [haddr, he]; exact hsel
        · rw [← hw]; exact hmemGate_wire u
    rw [hm0, hm1, hm2, ha_eq, hb_eq]
  rw [hgval_eq] at hdec
  let gval := P521UniformTMPvsNPBridge.evalEncodedWire n m s enc x s le_rfl ⟨n + k, by omega⟩
  have hmem_step : updateMem mmk (wireOff + n + k) gval = mmk1 := by
    funext a; unfold updateMem; dsimp only [mmk, mmk1, evalCircuitMemGate]
    by_cases ha : a = wireOff + n + k
    · subst ha
      have hin : wireOff + n ≤ wireOff + n + k ∧ wireOff + n + k < wireOff + n + (k + 1) ∧
          wireOff + n + k < wireOff + n + s := by
        omega
      rw [ite_eq_left rfl, dite_eq_left hin]
      exact congrArg (P521UniformTMPvsNPBridge.evalEncodedWire n m s enc x s le_rfl)
        (Fin.ext (by dsimp only; omega))
    · rw [ite_eq_right ha]
      by_cases h1 : wireOff + n ≤ a ∧ a < wireOff + n + k ∧ a < wireOff + n + s
      · have h2 : wireOff + n ≤ a ∧ a < wireOff + n + (k + 1) ∧ a < wireOff + n + s := by omega
        rw [dite_eq_left h1, dite_eq_left h2]
      · have h2 : ¬ (wireOff + n ≤ a ∧ a < wireOff + n + (k + 1) ∧ a < wireOff + n + s) := by
          omega
        rw [dite_eq_right h1, dite_eq_right h2]
  have hb10 : (SubTM.ite
      (decodeGateOpTest (primTestMem (reg 9)) (primTestMem (reg 12)) (primTestMem (reg 13))
        (testRegNonzero (reg 14)) (testRegNonzero (reg 15)))
      (primSetMem (reg 11) true) (primSetMem (reg 11) false)).RunsWithin
      ((3 * (6 * (K + 4) * (base + 1)) + 2 * (6 * (K + 4) * (base + 1 + 1)) +
        2 * (6 * (K + 4) * (base + 2 + 1)) + 3 * (12 * (K + 4) * (cntA + 1)) +
        2 * (12 * (K + 4) * (cntB + 1))) + 6 * (K + 4) * (wireOff + n + k + 1))
      (-1) (rmTape rgEval mmk pos) (-1)
      (rmTape rgEval mmk1 pos) := by
    cases hgv : gval
    · dsimp only [gval] at hgv hmem_step; rw [hgv] at hdec hmem_step
      have hw := primSetMem_runsWithin (reg 11) false rgEval mmk pos
      dsimp only [rgEval] at hw; rw [mkBank20_get11 hInj, hmem_step] at hw
      exact SubTM.ite_runsWithin_false hdec hw
    · dsimp only [gval] at hgv hmem_step; rw [hgv] at hdec hmem_step
      have hw := primSetMem_runsWithin (reg 11) true rgEval mmk pos
      dsimp only [rgEval] at hw; rw [mkBank20_get11 hInj, hmem_step] at hw
      exact SubTM.ite_runsWithin_true hdec hw
  -- Steps 11-17: advance `reg 9, 10, 11` and clear `reg 12..15`
  have hb11 := addIntoReg_runsWithin (regNe hInj 7 9) (regNe hInj 7 19) (regNe hInj 9 19)
    rgEval mmk1 pos
  dsimp only [rgEval] at hb11
  have hbase_next : base + gw = encOff + (k + 1) * gw := by dsimp only [base]; ring
  rw [mkBank20_get7 hInj, mkBank20_get9 hInj,
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
      hbase_next, mkBank20_set9 hInj,
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at hb11
  have hb12 := primInc_runsWithin (reg 10)
    (mkBank20 reg regs (n + s) gw rem (encOff + (k + 1) * gw) (n + k) (wireOff + n + k)
      (base + 1) (base + 2) cntA cntB) mmk1 pos
  rw [mkBank20_get10 hInj, mkBank20_set10 hInj] at hb12
  have hnk1 : n + k + 1 = n + (k + 1) := by omega
  have hb13 := primInc_runsWithin (reg 11)
    (mkBank20 reg regs (n + s) gw rem (encOff + (k + 1) * gw) (n + (k + 1)) (wireOff + n + k)
      (base + 1) (base + 2) cntA cntB) mmk1 pos
  rw [mkBank20_get11 hInj, mkBank20_set11 hInj] at hb13
  have hwnk1 : wireOff + n + k + 1 = wireOff + n + (k + 1) := by omega
  have hb14 := clearReg_runsWithin (reg 12)
    (mkBank20 reg regs (n + s) gw rem (encOff + (k + 1) * gw) (n + (k + 1))
      (wireOff + n + (k + 1)) (base + 1) (base + 2) cntA cntB) mmk1 pos
  rw [mkBank20_get12 hInj, mkBank20_set12 hInj] at hb14
  have hb15 := clearReg_runsWithin (reg 13)
    (mkBank20 reg regs (n + s) gw rem (encOff + (k + 1) * gw) (n + (k + 1))
      (wireOff + n + (k + 1)) 0 (base + 2) cntA cntB) mmk1 pos
  rw [mkBank20_get13 hInj, mkBank20_set13 hInj] at hb15
  have hb16 := clearReg_runsWithin (reg 14)
    (mkBank20 reg regs (n + s) gw rem (encOff + (k + 1) * gw) (n + (k + 1))
      (wireOff + n + (k + 1)) 0 0 cntA cntB) mmk1 pos
  rw [mkBank20_get14 hInj, mkBank20_set14 hInj] at hb16
  have hb17 := clearReg_runsWithin (reg 15)
    (mkBank20 reg regs (n + s) gw rem (encOff + (k + 1) * gw) (n + (k + 1))
      (wireOff + n + (k + 1)) 0 0 0 cntB) mmk1 pos
  rw [mkBank20_get15 hInj, mkBank20_set15 hInj] at hb17
  -- Bound each step against `* (K + 4) * P ^ 4`
  have hsq_le : ∀ {X c : ℕ}, X ≤ c * P ^ 2 → X ^ 2 ≤ c ^ 2 * P ^ 4 := by
    intro X c hX
    have h1 : X ^ 2 ≤ (c * P ^ 2) ^ 2 := Nat.pow_le_pow_left hX 2
    have h2 : (c * P ^ 2) ^ 2 = c ^ 2 * P ^ 4 := by generalize P = Y; ring
    omega
  have hgw_le : gw ≤ 2 * P ^ 2 := by
    have : gw ≤ 2 * P := by rw [hgw_val]; dsimp only [P]; omega
    have : 2 * P ≤ 2 * P ^ 2 := Nat.mul_le_mul_left 2 hP12
    omega
  have hb1' : _ := hb1.mono (by
    have h := hsq_le (X := base + 0 + 0 + 2) (c := 5) (by omega)
    calc 66 * (K + 4) * (base + 0 + 0 + 2) ^ 2 ≤ 66 * (K + 4) * (5 ^ 2 * P ^ 4) :=
          Nat.mul_le_mul_left _ h
      _ = 1650 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring)
  have hb2' : _ := hb2.mono (by
    have h : base + 3 + 1 ≤ 5 * P ^ 4 := by
      have : 5 * P ^ 2 ≤ 5 * P ^ 4 := Nat.mul_le_mul_left 5 hP24; omega
    calc 6 * (K + 4) * (3 + 1) * (base + 3 + 1) = 24 * (K + 4) * (base + 3 + 1) := by ring
      _ ≤ 24 * (K + 4) * (5 * P ^ 4) := Nat.mul_le_mul_left _ h
      _ = 120 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring)
  have hb3' : _ := hb3.mono (by
    have h := hsq_le (X := base + 3 + (n + s) + 0 + 0 + 2) (c := 6) (by
      have : n + s + 5 ≤ P ^ 2 := le_trans (by dsimp only [P]; omega) hP12; omega)
    calc 310 * (K + 4) * (base + 3 + (n + s) + 0 + 0 + 2) ^ 2
        ≤ 310 * (K + 4) * (6 ^ 2 * P ^ 4) := Nat.mul_le_mul_left _ h
      _ = 11160 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring)
  have hb4' : _ := hb4.mono (by
    have h := hsq_le (X := base + 3 + wireOff + (n + k) + 0 + 0 + 0 + 0 + 0 + 4) (c := 8) (by
      have : wireOff + (n + k) + 7 ≤ 2 * P := by dsimp only [P]; omega
      have : 2 * P ≤ 2 * P ^ 2 := Nat.mul_le_mul_left 2 hP12; omega)
    calc 300 * (K + 4) * (base + 3 + wireOff + (n + k) + 0 + 0 + 0 + 0 + 0 + 4) ^ 2
        ≤ 300 * (K + 4) * (8 ^ 2 * P ^ 4) := Nat.mul_le_mul_left _ h
      _ = 19200 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring)
  have hb5' : _ := hb5.mono (by
    have h := hsq_le (X := base + 3 + (n + s) + wireOff + (n + k) + 0 + 0 + 0 + 0 + 0 + 4)
      (c := 9) (by
        have : (n + s) + wireOff + (n + k) + 7 ≤ 3 * P := by dsimp only [P]; omega
        have : 3 * P ≤ 3 * P ^ 2 := Nat.mul_le_mul_left 3 hP12; omega)
    calc 300 * (K + 4) * (base + 3 + (n + s) + wireOff + (n + k) + 0 + 0 + 0 + 0 + 0 + 4) ^ 2
        ≤ 300 * (K + 4) * (9 ^ 2 * P ^ 4) := Nat.mul_le_mul_left _ h
      _ = 24300 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring)
  have hb6' : _ := hb6.mono (by
    have h := hsq_le (X := base + (base + 3) + 0 + 2) (c := 9) (by omega)
    calc 66 * (K + 4) * (base + (base + 3) + 0 + 2) ^ 2
        ≤ 66 * (K + 4) * (9 ^ 2 * P ^ 4) := Nat.mul_le_mul_left _ h
      _ = 5346 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring)
  have hb7' : _ := hb7.mono (by
    have h : base + 1 ≤ 5 * P ^ 4 := by
      have : 5 * P ^ 2 ≤ 5 * P ^ 4 := Nat.mul_le_mul_left 5 hP24; omega
    calc 6 * (K + 4) * (base + 1) ≤ 6 * (K + 4) * (5 * P ^ 4) := Nat.mul_le_mul_left _ h
      _ = 30 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring)
  have hb8' : _ := hb8.mono (by
    have h := hsq_le (X := base + 1 + (base + 3 + (n + s)) + 0 + 2) (c := 10) (by
      have : n + s + 6 ≤ P ^ 2 := le_trans (by dsimp only [P]; omega) hP12; omega)
    calc 66 * (K + 4) * (base + 1 + (base + 3 + (n + s)) + 0 + 2) ^ 2
        ≤ 66 * (K + 4) * (10 ^ 2 * P ^ 4) := Nat.mul_le_mul_left _ h
      _ = 6600 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring)
  have hb9' : _ := hb9.mono (by
    have h : base + 1 + 1 ≤ 5 * P ^ 4 := by
      have : 5 * P ^ 2 ≤ 5 * P ^ 4 := Nat.mul_le_mul_left 5 hP24; omega
    calc 6 * (K + 4) * (base + 1 + 1) ≤ 6 * (K + 4) * (5 * P ^ 4) := Nat.mul_le_mul_left _ h
      _ = 30 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring)
  rw [h112] at hb9'
  have hb10' : _ := hb10.mono (by
    have hlin : 3 * (6 * (base + 1)) + 2 * (6 * (base + 2)) + 2 * (6 * (base + 3)) +
        3 * (12 * (cntA + 1)) + 2 * (12 * (cntB + 1)) + 6 * (wireOff + n + k + 1) ≤
        500 * P ^ 4 := by
      have h5P : 5 * P ^ 2 ≤ 5 * P ^ 4 := Nat.mul_le_mul_left 5 hP24
      have h1P : P ≤ P ^ 4 := le_trans hP12 hP24
      have : cntA + cntB + wireOff + n + k ≤ 4 * P := by dsimp only [P]; omega
      omega
    calc (3 * (6 * (K + 4) * (base + 1)) + 2 * (6 * (K + 4) * (base + 1 + 1)) +
          2 * (6 * (K + 4) * (base + 2 + 1)) + 3 * (12 * (K + 4) * (cntA + 1)) +
          2 * (12 * (K + 4) * (cntB + 1))) + 6 * (K + 4) * (wireOff + n + k + 1)
        = (K + 4) * (3 * (6 * (base + 1)) + 2 * (6 * (base + 2)) + 2 * (6 * (base + 3)) +
            3 * (12 * (cntA + 1)) + 2 * (12 * (cntB + 1)) + 6 * (wireOff + n + k + 1)) := by ring
      _ ≤ (K + 4) * (500 * P ^ 4) := Nat.mul_le_mul_left _ hlin
      _ = 500 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring)
  have hb11' : _ := hb11.mono (by
    have h := hsq_le (X := gw + base + 0 + 2) (c := 7) (by omega)
    calc 60 * (K + 4) * (gw + base + 0 + 2) ^ 2
        ≤ 60 * (K + 4) * (7 ^ 2 * P ^ 4) := Nat.mul_le_mul_left _ h
      _ = 2940 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring)
  have hb12' : _ := hb12.mono (by
    have h : n + k + 1 ≤ P ^ 4 := le_trans (by dsimp only [P]; omega) (le_trans hP12 hP24)
    exact Nat.mul_le_mul_left (6 * (K + 4)) h)
  rw [hnk1] at hb12'
  have hb13' : _ := hb13.mono (by
    have h : wireOff + n + k + 1 ≤ P ^ 4 :=
      le_trans (by dsimp only [P]; omega) (le_trans hP12 hP24)
    exact Nat.mul_le_mul_left (6 * (K + 4)) h)
  rw [hwnk1] at hb13'
  have hb14' : _ := hb14.mono (by
    have h := hsq_le (X := base + 1 + 1) (c := 5) (by omega)
    calc 6 * (K + 4) * (base + 1 + 1) ^ 2 ≤ 6 * (K + 4) * (5 ^ 2 * P ^ 4) :=
          Nat.mul_le_mul_left _ h
      _ = 150 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring)
  have hb15' : _ := hb15.mono (by
    have h := hsq_le (X := base + 2 + 1) (c := 5) (by omega)
    calc 6 * (K + 4) * (base + 2 + 1) ^ 2 ≤ 6 * (K + 4) * (5 ^ 2 * P ^ 4) :=
          Nat.mul_le_mul_left _ h
      _ = 150 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring)
  have hb16' : _ := hb16.mono (by
    have h : (cntA + 1) ^ 2 ≤ P ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2) hP24
    exact Nat.mul_le_mul_left (6 * (K + 4)) h)
  have hb17' : _ := hb17.mono (by
    have h : (cntB + 1) ^ 2 ≤ P ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2) hP24
    exact Nat.mul_le_mul_left (6 * (K + 4)) h)
  refine (SubTM.seq_runsWithin hb1' (SubTM.seq_runsWithin hb2' (SubTM.seq_runsWithin hb3'
    (SubTM.seq_runsWithin hb4' (SubTM.seq_runsWithin hb5' (SubTM.seq_runsWithin hb6'
    (SubTM.seq_runsWithin hb7' (SubTM.seq_runsWithin hb8' (SubTM.seq_runsWithin hb9'
    (SubTM.seq_runsWithin hb10' (SubTM.seq_runsWithin hb11' (SubTM.seq_runsWithin hb12'
    (SubTM.seq_runsWithin hb13' (SubTM.seq_runsWithin hb14' (SubTM.seq_runsWithin hb15'
    (SubTM.seq_runsWithin hb16' hb17')))))))))))))))).mono ?_
  have hsum : 1650 * (K + 4) * P ^ 4 + (120 * (K + 4) * P ^ 4 + (11160 * (K + 4) * P ^ 4 +
      (19200 * (K + 4) * P ^ 4 + (24300 * (K + 4) * P ^ 4 + (5346 * (K + 4) * P ^ 4 +
      (30 * (K + 4) * P ^ 4 + (6600 * (K + 4) * P ^ 4 + (30 * (K + 4) * P ^ 4 +
      (500 * (K + 4) * P ^ 4 + (2940 * (K + 4) * P ^ 4 + (6 * (K + 4) * P ^ 4 +
      (6 * (K + 4) * P ^ 4 + (150 * (K + 4) * P ^ 4 + (150 * (K + 4) * P ^ 4 +
      (6 * (K + 4) * P ^ 4 + 6 * (K + 4) * P ^ 4))))))))))))))) =
      72200 * (K + 4) * P ^ 4 := by
    generalize P ^ 4 = Q; ring
  rw [hsum]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

def evalCircuitMemOutStep (n m s wireOff outOff : ℕ)
    (enc : Bits (P521UniformTMPvsNPBridge.circEncBits n m s)) (x : Bits n)
    (mem : ℕ → Bool) (j : ℕ) (a : ℕ) : Bool :=
  if h1 : outOff ≤ a ∧ a < outOff + j ∧ a < outOff + m then
    P521UniformTMPvsNPBridge.evalEncodedCircuit n m s enc x ⟨a - outOff, by omega⟩
  else
    evalCircuitMemGate n m s wireOff enc x mem s a

private theorem evalCircuitOutBody_runsWithin {K : ℕ} {reg : Fin 20 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool)
    (n m s encOff wireOff outOff : ℕ)
    (hWireOff : regs (reg 4) = wireOff)
    (hZero : ∀ i : Fin 20, 6 ≤ i.val → regs (reg i) = 0)
    (enc : Bits (P521UniformTMPvsNPBridge.circEncBits n m s)) (x : Bits n)
    (j rem : ℕ) (hj_lt : j < m)
    (hmemOut_enc : ∀ i : Fin (P521UniformTMPvsNPBridge.circEncBits n m s),
      evalCircuitMemOutStep n m s wireOff outOff enc x mem j (encOff + i.val) = enc i)
    (hmemOut_wire : ∀ u : Fin (n + s),
      evalCircuitMemOutStep n m s wireOff outOff enc x mem j (wireOff + u.val) =
        P521UniformTMPvsNPBridge.evalEncodedWire n m s enc x s le_rfl u) :
    let P := n + m + s + encOff + wireOff + outOff + 10
    let gw := P521UniformTMPvsNPBridge.gateEncBits n s
    (evalCircuitOutBody reg).RunsWithin
      (50000 * (K + 4) * P ^ 4) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw rem (encOff + s * gw + j * (n + s)) (n + s)
        (outOff + j) 0 0 0 0) (evalCircuitMemOutStep n m s wireOff outOff enc x mem j) pos)
      (-1)
      (rmTape (mkBank20 reg regs (n + s) gw rem (encOff + s * gw + (j + 1) * (n + s)) (n + s)
        (outOff + (j + 1)) 0 0 0 0)
        (evalCircuitMemOutStep n m s wireOff outOff enc x mem (j + 1)) pos) := by
  intro P gw
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  have hP12 : P ≤ P ^ 2 := by
    have : P * 1 ≤ P * P := Nat.mul_le_mul_left P hP1
    have hp : P * P = P ^ 2 := by generalize P = X; ring
    omega
  have hP24 : P ^ 2 ≤ P ^ 4 := by
    have h1 : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP1
    have : P ^ 2 * 1 ≤ P ^ 2 * P ^ 2 := Nat.mul_le_mul_left (P ^ 2) h1
    have hp : P ^ 2 * P ^ 2 = P ^ 4 := by generalize P = X; ring
    omega
  have hcirc_le : encOff + P521UniformTMPvsNPBridge.circEncBits n m s ≤ 4 * P ^ 2 := by
    unfold P521UniformTMPvsNPBridge.circEncBits P521UniformTMPvsNPBridge.gateEncBits
    have h1 : s * (3 + 2 * (n + s)) ≤ P * (2 * P) :=
      Nat.mul_le_mul (by dsimp only [P]; omega) (by dsimp only [P]; omega)
    have h2 : m * (n + s) ≤ P * P :=
      Nat.mul_le_mul (by dsimp only [P]; omega) (by dsimp only [P]; omega)
    have h3 : encOff ≤ P ^ 2 := le_trans (by dsimp only [P]; omega) hP12
    have h4 : P * (2 * P) + P * P = 3 * P ^ 2 := by generalize P = X; ring
    omega
  let obase := encOff + s * gw + j * (n + s)
  let mmo := evalCircuitMemOutStep n m s wireOff outOff enc x mem j
  let mmo1 := evalCircuitMemOutStep n m s wireOff outOff enc x mem (j + 1)
  have hobase_le : obase + (n + s) ≤ 4 * P ^ 2 := by
    have h1 : s * gw + (j + 1) * (n + s) ≤ P521UniformTMPvsNPBridge.circEncBits n m s := by
      dsimp only [gw]; unfold P521UniformTMPvsNPBridge.circEncBits
      have : (j + 1) * (n + s) ≤ m * (n + s) := Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : obase + (n + s) = encOff + (s * gw + (j + 1) * (n + s)) := by
      dsimp only [obase]; ring
    omega
  let cntO := orAndCount mmo obase wireOff (n + s)
  have hcntO_le : cntO ≤ n + s := orAndCount_le _ _ _ _
  have ho1 := orAndScanSubTM_runsWithin
    (regNe hInj 9 14) (regNe hInj 9 17) (regNe hInj 9 19)
    (regNe hInj 4 14) (regNe hInj 4 17) (regNe hInj 4 18) (regNe hInj 4 19)
    (regNe hInj 6 14) (regNe hInj 6 16) (regNe hInj 6 17) (regNe hInj 6 18) (regNe hInj 6 19)
    (regNe hInj 14 16) (regNe hInj 14 17) (regNe hInj 14 18) (regNe hInj 14 19)
    (regNe hInj 16 17) (regNe hInj 16 18) (regNe hInj 16 19)
    (regNe hInj 17 18) (regNe hInj 17 19) (regNe hInj 18 19)
    (mkBank20 reg regs (n + s) gw rem obase (n + s) (outOff + j) 0 0 0 0) mmo pos
  rw [mkBank20_get9 hInj, mkBank20_in hInj _ _ _ _ _ _ _ _ _ _ _ 4 (by decide), hWireOff,
      mkBank20_get6 hInj, mkBank20_get14 hInj,
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 16 (by decide),
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 17 (by decide),
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 18 (by decide),
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
      mkBank20_set14 hInj,
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 16 (by decide),
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 17 (by decide),
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 18 (by decide),
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at ho1
  let rgOut := mkBank20 reg regs (n + s) gw rem obase (n + s) (outOff + j) 0 0 cntO 0
  have htnz := testRegNonzero_runsWithin (reg 14) rgOut mmo pos
  dsimp only [rgOut] at htnz; simp only [mkBank20_get14 hInj] at htnz
  have hoval_eq : decide (0 < cntO) =
      P521UniformTMPvsNPBridge.evalEncodedCircuit n m s enc x ⟨j, hj_lt⟩ := by
    unfold P521UniformTMPvsNPBridge.evalEncodedCircuit
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [orAndCount_pos_iff]
    have hlt_o : ∀ u < n + s,
        s * gw + j * (n + s) + u < P521UniformTMPvsNPBridge.circEncBits n m s := by
      intro u hu
      unfold P521UniformTMPvsNPBridge.circEncBits
      have h1 : (j + 1) * (n + s) ≤ m * (n + s) := Nat.mul_le_mul_right _ hj_lt
      have h2 : j * (n + s) + (n + s) = (j + 1) * (n + s) := by ring
      dsimp only [gw]; omega
    constructor
    · rintro ⟨u, hu, hsel, hw⟩
      refine ⟨⟨u, hu⟩, ?_, ?_⟩
      · have he := hmemOut_enc ⟨s * gw + j * (n + s) + u, hlt_o u hu⟩
        have haddr : obase + u = encOff + (s * gw + j * (n + s) + u) := by
          dsimp only [obase]; omega
        dsimp only [mmo] at hsel
        rw [← haddr, hsel] at he
        exact he.symm
      · rw [← hmemOut_wire ⟨u, hu⟩]; exact hw
    · rintro ⟨u, hsel, hw⟩
      refine ⟨u.val, u.isLt, ?_, ?_⟩
      · have he := hmemOut_enc ⟨s * gw + j * (n + s) + u.val, hlt_o u.val u.isLt⟩
        have haddr : obase + u.val = encOff + (s * gw + j * (n + s) + u.val) := by
          dsimp only [obase]; omega
        dsimp only [mmo]; rw [haddr, he]; exact hsel
      · rw [← hw]; exact hmemOut_wire u
  rw [hoval_eq] at htnz
  let oval := P521UniformTMPvsNPBridge.evalEncodedCircuit n m s enc x ⟨j, hj_lt⟩
  have hmemOut_step : updateMem mmo (outOff + j) oval = mmo1 := by
    funext a; unfold updateMem; dsimp only [mmo, mmo1, evalCircuitMemOutStep]
    by_cases ha : a = outOff + j
    · subst ha
      have hin : outOff ≤ outOff + j ∧ outOff + j < outOff + (j + 1) ∧ outOff + j < outOff + m := by
        omega
      rw [ite_eq_left rfl, dite_eq_left hin]
      exact congrArg (P521UniformTMPvsNPBridge.evalEncodedCircuit n m s enc x)
        (Fin.ext (by dsimp only; omega))
    · rw [ite_eq_right ha]
      by_cases h1 : outOff ≤ a ∧ a < outOff + j ∧ a < outOff + m
      · have h2 : outOff ≤ a ∧ a < outOff + (j + 1) ∧ a < outOff + m := by omega
        rw [dite_eq_left h1, dite_eq_left h2]
      · have h2 : ¬ (outOff ≤ a ∧ a < outOff + (j + 1) ∧ a < outOff + m) := by omega
        rw [dite_eq_right h1, dite_eq_right h2]
  have ho2 : (SubTM.ite (testRegNonzero (reg 14))
      (primSetMem (reg 11) true) (primSetMem (reg 11) false)).RunsWithin
      (12 * (K + 4) * (cntO + 1) + 6 * (K + 4) * (outOff + j + 1))
      (-1) (rmTape rgOut mmo pos) (-1)
      (rmTape rgOut mmo1 pos) := by
    cases hov : oval
    · dsimp only [oval] at hov hmemOut_step; rw [hov] at htnz hmemOut_step
      have hw := primSetMem_runsWithin (reg 11) false rgOut mmo pos
      dsimp only [rgOut] at hw; rw [mkBank20_get11 hInj, hmemOut_step] at hw
      exact SubTM.ite_runsWithin_false htnz hw
    · dsimp only [oval] at hov hmemOut_step; rw [hov] at htnz hmemOut_step
      have hw := primSetMem_runsWithin (reg 11) true rgOut mmo pos
      dsimp only [rgOut] at hw; rw [mkBank20_get11 hInj, hmemOut_step] at hw
      exact SubTM.ite_runsWithin_true htnz hw
  have ho3 := addIntoReg_runsWithin (regNe hInj 6 9) (regNe hInj 6 19) (regNe hInj 9 19)
    rgOut mmo1 pos
  dsimp only [rgOut] at ho3
  have hobase_next : obase + (n + s) = encOff + s * gw + (j + 1) * (n + s) := by
    dsimp only [obase]; ring
  rw [mkBank20_get6 hInj, mkBank20_get9 hInj,
      mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
      hobase_next, mkBank20_set9 hInj,
      mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at ho3
  have ho4 := primInc_runsWithin (reg 11)
    (mkBank20 reg regs (n + s) gw rem (encOff + s * gw + (j + 1) * (n + s)) (n + s)
      (outOff + j) 0 0 cntO 0) mmo1 pos
  rw [mkBank20_get11 hInj, mkBank20_set11 hInj] at ho4
  have houtj1 : outOff + j + 1 = outOff + (j + 1) := by omega
  have ho5 := clearReg_runsWithin (reg 14)
    (mkBank20 reg regs (n + s) gw rem (encOff + s * gw + (j + 1) * (n + s)) (n + s)
      (outOff + (j + 1)) 0 0 cntO 0) mmo1 pos
  rw [mkBank20_get14 hInj, mkBank20_set14 hInj] at ho5
  have ho1' := ho1.monoTo (19200 * (K + 4) * P ^ 4) (by
    have h1 : (obase + wireOff + (n + s) + 0 + 0 + 0 + 0 + 0 + 4) ^ 2 ≤ (8 * P ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (by
        have : wireOff + (n + s) + 4 ≤ 2 * P := by dsimp only [P]; omega
        have : 2 * P ≤ 2 * P ^ 2 := Nat.mul_le_mul_left 2 hP12; omega) 2
    have h2 : (8 * P ^ 2) ^ 2 = 64 * P ^ 4 := by generalize P = X; ring
    have h1' : (obase + wireOff + (n + s) + 0 + 0 + 0 + 0 + 0 + 4) ^ 2 ≤ 64 * P ^ 4 := h2 ▸ h1
    have h3 : 300 * (K + 4) * (obase + wireOff + (n + s) + 0 + 0 + 0 + 0 + 0 + 4) ^ 2 ≤
        300 * (K + 4) * (64 * P ^ 4) := Nat.mul_le_mul_left _ h1'
    have h4 : 300 * (K + 4) * (64 * P ^ 4) = 19200 * (K + 4) * P ^ 4 := by
      generalize P ^ 4 = Q; ring
    omega)
  have ho2' := ho2.monoTo (30 * (K + 4) * P ^ 4) (by
    have hlin : 12 * (cntO + 1) + 6 * (outOff + j + 1) ≤ 30 * P ^ 4 := by
      have : cntO + outOff + j + 2 ≤ 2 * P := by dsimp only [P]; omega
      have : P ≤ P ^ 4 := le_trans hP12 hP24; omega
    have h1 : 12 * (K + 4) * (cntO + 1) + 6 * (K + 4) * (outOff + j + 1) =
        (K + 4) * (12 * (cntO + 1) + 6 * (outOff + j + 1)) := by ring
    have h2 : (K + 4) * (12 * (cntO + 1) + 6 * (outOff + j + 1)) ≤ (K + 4) * (30 * P ^ 4) :=
      Nat.mul_le_mul_left _ hlin
    have h3 : (K + 4) * (30 * P ^ 4) = 30 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring
    omega)
  have ho3' := ho3.monoTo (2160 * (K + 4) * P ^ 4) (by
    have h1 : (n + s + obase + 0 + 2) ^ 2 ≤ (6 * P ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 : (6 * P ^ 2) ^ 2 = 36 * P ^ 4 := by generalize P = X; ring
    have h1' : (n + s + obase + 0 + 2) ^ 2 ≤ 36 * P ^ 4 := h2 ▸ h1
    have h3 : 60 * (K + 4) * (n + s + obase + 0 + 2) ^ 2 ≤ 60 * (K + 4) * (36 * P ^ 4) :=
      Nat.mul_le_mul_left _ h1'
    have h4 : 60 * (K + 4) * (36 * P ^ 4) = 2160 * (K + 4) * P ^ 4 := by
      generalize P ^ 4 = Q; ring
    omega)
  have ho4' : _ := ho4.mono (by
    have : outOff + j + 1 ≤ P ^ 4 :=
      le_trans (by dsimp only [P]; omega) (le_trans hP12 hP24)
    exact Nat.mul_le_mul_left (6 * (K + 4)) this)
  rw [houtj1] at ho4'
  have ho5' : _ := ho5.mono (by
    have : (cntO + 1) ^ 2 ≤ P ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2) hP24
    exact Nat.mul_le_mul_left (6 * (K + 4)) this)
  refine (SubTM.seq_runsWithin ho1' (SubTM.seq_runsWithin ho2'
    (SubTM.seq_runsWithin ho3' (SubTM.seq_runsWithin ho4' ho5')))).mono ?_
  have hsum : 19200 * (K + 4) * P ^ 4 + (30 * (K + 4) * P ^ 4 +
      (2160 * (K + 4) * P ^ 4 + (6 * (K + 4) * P ^ 4 + 6 * (K + 4) * P ^ 4))) =
      21402 * (K + 4) * P ^ 4 := by
    generalize P ^ 4 = Q; ring
  rw [hsum]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private theorem evalCircuitCleanup_runsWithin {K : ℕ} {reg : Fin 20 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (memFinal : ℕ → Bool) (pos : ℕ → Bool)
    (n m s encOff wireOff outOff : ℕ)
    (hZero : ∀ i : Fin 20, 6 ≤ i.val → regs (reg i) = 0) :
    let P := n + m + s + encOff + wireOff + outOff + 10
    let gw := P521UniformTMPvsNPBridge.gateEncBits n s
    (evalCircuitCleanup reg).RunsWithin
      (5000 * (K + 4) * P ^ 4) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw 0 (encOff + s * gw + m * (n + s)) (n + s)
        (outOff + m) 0 0 0 0) memFinal pos)
      (-1)
      (rmTape regs memFinal pos) := by
  intro P gw
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  have hP12 : P ≤ P ^ 2 := by
    have : P * 1 ≤ P * P := Nat.mul_le_mul_left P hP1
    have hp : P * P = P ^ 2 := by generalize P = X; ring
    omega
  have hP24 : P ^ 2 ≤ P ^ 4 := by
    have h1 : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP1
    have : P ^ 2 * 1 ≤ P ^ 2 * P ^ 2 := Nat.mul_le_mul_left (P ^ 2) h1
    have hp : P ^ 2 * P ^ 2 = P ^ 4 := by generalize P = X; ring
    omega
  have hcirc_le : encOff + s * gw + m * (n + s) ≤ 4 * P ^ 2 := by
    dsimp only [gw, P521UniformTMPvsNPBridge.gateEncBits]
    have h1 : s * (3 + 2 * (n + s)) ≤ P * (2 * P) :=
      Nat.mul_le_mul (by dsimp only [P]; omega) (by dsimp only [P]; omega)
    have h2 : m * (n + s) ≤ P * P :=
      Nat.mul_le_mul (by dsimp only [P]; omega) (by dsimp only [P]; omega)
    have h3 : encOff ≤ P ^ 2 := le_trans (by dsimp only [P]; omega) hP12
    have h4 : P * (2 * P) + P * P = 3 * P ^ 2 := by generalize P = X; ring
    omega
  have hc6 := clearReg_runsWithin (reg 6)
    (mkBank20 reg regs (n + s) gw 0 (encOff + s * gw + m * (n + s)) (n + s) (outOff + m) 0 0 0 0)
    memFinal pos
  rw [mkBank20_get6 hInj, mkBank20_set6 hInj] at hc6
  have hc6' : _ := hc6.mono (by
    have : (n + s + 1) ^ 2 ≤ P ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2) hP24
    exact le_trans (Nat.mul_le_mul_left (6 * (K + 4)) this)
      (Nat.mul_le_mul_right _ (by omega : 6 * (K + 4) ≤ 1000 * (K + 4))))
  have hc7 := clearReg_runsWithin (reg 7)
    (mkBank20 reg regs 0 gw 0 (encOff + s * gw + m * (n + s)) (n + s) (outOff + m) 0 0 0 0)
    memFinal pos
  rw [mkBank20_get7 hInj, mkBank20_set7 hInj] at hc7
  have hc7' : _ := hc7.mono (by
    have h1 : (gw + 1) ^ 2 ≤ (3 * P) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [gw, P521UniformTMPvsNPBridge.gateEncBits, P]; omega) 2
    have h2 : (3 * P) ^ 2 ≤ 9 * P ^ 4 := by
      have : (3 * P) ^ 2 = 9 * P ^ 2 := by generalize P = X; ring
      rw [this]; exact Nat.mul_le_mul_left 9 hP24
    calc 6 * (K + 4) * (gw + 1) ^ 2 ≤ 6 * (K + 4) * (9 * P ^ 4) :=
          Nat.mul_le_mul_left _ (le_trans h1 h2)
      _ = 54 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring
      _ ≤ 1000 * (K + 4) * P ^ 4 := Nat.mul_le_mul_right _ (by omega))
  have hc9 := clearReg_runsWithin (reg 9)
    (mkBank20 reg regs 0 0 0 (encOff + s * gw + m * (n + s)) (n + s) (outOff + m) 0 0 0 0)
    memFinal pos
  rw [mkBank20_get9 hInj, mkBank20_set9 hInj] at hc9
  have hc9' := hc9.monoTo (1000 * (K + 4) * P ^ 4) (by
    have h1 : (encOff + s * gw + m * (n + s) + 1) ^ 2 ≤ (5 * P ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 : (5 * P ^ 2) ^ 2 = 25 * P ^ 4 := by generalize P = X; ring
    have h1' : (encOff + s * gw + m * (n + s) + 1) ^ 2 ≤ 25 * P ^ 4 := h2 ▸ h1
    have h3 : 6 * (K + 4) * (encOff + s * gw + m * (n + s) + 1) ^ 2 ≤
        6 * (K + 4) * (25 * P ^ 4) := Nat.mul_le_mul_left _ h1'
    have h4 : 6 * (K + 4) * (25 * P ^ 4) = 150 * (K + 4) * P ^ 4 := by
      generalize P ^ 4 = Q; ring
    have h5 : 150 * (K + 4) * P ^ 4 ≤ 1000 * (K + 4) * P ^ 4 :=
      Nat.mul_le_mul_right _ (by omega)
    omega)
  have hc10 := clearReg_runsWithin (reg 10)
    (mkBank20 reg regs 0 0 0 0 (n + s) (outOff + m) 0 0 0 0) memFinal pos
  rw [mkBank20_get10 hInj, mkBank20_set10 hInj] at hc10
  have hc10' : _ := hc10.mono (by
    have : (n + s + 1) ^ 2 ≤ P ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2) hP24
    exact le_trans (Nat.mul_le_mul_left (6 * (K + 4)) this)
      (Nat.mul_le_mul_right _ (by omega : 6 * (K + 4) ≤ 1000 * (K + 4))))
  have hc11 := clearReg_runsWithin (reg 11)
    (mkBank20 reg regs 0 0 0 0 0 (outOff + m) 0 0 0 0) memFinal pos
  rw [mkBank20_get11 hInj, mkBank20_set11 hInj, mkBank20_zero regs hZero] at hc11
  have hc11' : _ := hc11.mono (by
    have : (outOff + m + 1) ^ 2 ≤ P ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2) hP24
    exact le_trans (Nat.mul_le_mul_left (6 * (K + 4)) this)
      (Nat.mul_le_mul_right _ (by omega : 6 * (K + 4) ≤ 1000 * (K + 4))))
  refine (SubTM.seq_runsWithin hc6' (SubTM.seq_runsWithin hc7'
    (SubTM.seq_runsWithin hc9' (SubTM.seq_runsWithin hc10' hc11')))).mono ?_
  have : 1000 * (K + 4) * P ^ 4 + (1000 * (K + 4) * P ^ 4 +
      (1000 * (K + 4) * P ^ 4 + (1000 * (K + 4) * P ^ 4 + 1000 * (K + 4) * P ^ 4))) =
      5000 * (K + 4) * P ^ 4 := by
    generalize P ^ 4 = Q; ring
  rw [this]

attribute [irreducible] evalCircuitSetup evalCircuitGateBody evalCircuitOutBody evalCircuitCleanup

theorem evalCircuitSubTM_runsWithin {K : ℕ} {reg : Fin 20 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool)
    (n m s encOff wireOff outOff : ℕ)
    (hN : regs (reg 0) = n) (hM : regs (reg 1) = m) (hS : regs (reg 2) = s)
    (hEncOff : regs (reg 3) = encOff) (hWireOff : regs (reg 4) = wireOff)
    (hOutOff : regs (reg 5) = outOff)
    (hZero : ∀ i : Fin 20, 6 ≤ i.val → regs (reg i) = 0)
    (hDisjEncWire : encOff + P521UniformTMPvsNPBridge.circEncBits n m s ≤ wireOff + n ∨
      wireOff + n + s ≤ encOff)
    (hDisjEncOut : encOff + P521UniformTMPvsNPBridge.circEncBits n m s ≤ outOff ∨
      outOff + m ≤ encOff)
    (hDisjWireOut : wireOff + n + s ≤ outOff ∨ outOff + m ≤ wireOff)
    (enc : Bits (P521UniformTMPvsNPBridge.circEncBits n m s)) (x : Bits n)
    (hMemEnc : ∀ i : Fin (P521UniformTMPvsNPBridge.circEncBits n m s),
      mem (encOff + i.val) = enc i)
    (hMemIn : ∀ i : Fin n, mem (wireOff + i.val) = x i) :
    (evalCircuitSubTM reg).RunsWithin
      (600000 * (K + 4) * (n + m + s + encOff + wireOff + outOff + 10) ^ 5)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape regs (evalCircuitMemOut n m s wireOff outOff enc x mem) pos) := by
  let P := n + m + s + encOff + wireOff + outOff + 10
  let gw := P521UniformTMPvsNPBridge.gateEncBits n s
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  have hP12 : P ≤ P ^ 2 := by
    have : P * 1 ≤ P * P := Nat.mul_le_mul_left P hP1
    have hp : P * P = P ^ 2 := by generalize P = X; ring
    omega
  have hP24 : P ^ 2 ≤ P ^ 4 := by
    have h1 : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP1
    have : P ^ 2 * 1 ≤ P ^ 2 * P ^ 2 := Nat.mul_le_mul_left (P ^ 2) h1
    have hp : P ^ 2 * P ^ 2 = P ^ 4 := by generalize P = X; ring
    omega
  have hP45 : P ^ 4 ≤ P ^ 5 := by
    have : P ^ 4 * 1 ≤ P ^ 4 * P := Nat.mul_le_mul_left (P ^ 4) hP1
    have hp : P ^ 4 * P = P ^ 5 := by generalize P = X; ring
    omega
  have hsetup : (evalCircuitSetup reg).RunsWithin (10000 * (K + 4) * P ^ 4) (-1)
      (rmTape regs mem pos) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw s encOff n (wireOff + n) 0 0 0 0) mem pos) :=
    evalCircuitSetup_runsWithin hInj regs mem pos n m s encOff wireOff outOff
      hN hS hEncOff hWireOff hZero
  have hmemGate0 : evalCircuitMemGate n m s wireOff enc x mem 0 = mem := by
    funext a; unfold evalCircuitMemGate
    have hnot : ¬ (wireOff + n ≤ a ∧ a < wireOff + n + 0 ∧ a < wireOff + n + s) := by omega
    rw [dite_eq_right hnot]
  have hmemGate_enc : ∀ k ≤ s, ∀ i : Fin (P521UniformTMPvsNPBridge.circEncBits n m s),
      evalCircuitMemGate n m s wireOff enc x mem k (encOff + i.val) = enc i := by
    intro k hk i; unfold evalCircuitMemGate
    have hnot : ¬ (wireOff + n ≤ encOff + i.val ∧ encOff + i.val < wireOff + n + k ∧
        encOff + i.val < wireOff + n + s) := by
      rcases hDisjEncWire with hdisj | hdisj <;> (have := i.isLt; omega)
    rw [dite_eq_right hnot]; exact hMemEnc i
  have hmemGate_wire : ∀ k (hk : k ≤ s) (u : Fin (n + k)),
      evalCircuitMemGate n m s wireOff enc x mem k (wireOff + u.val) =
        P521UniformTMPvsNPBridge.evalEncodedWire n m s enc x k hk u := by
    intro k hk u; unfold evalCircuitMemGate
    by_cases hlt : u.val < n
    · have hnot : ¬ (wireOff + n ≤ wireOff + u.val ∧ wireOff + u.val < wireOff + n + k ∧
          wireOff + u.val < wireOff + n + s) := by
        omega
      rw [dite_eq_right hnot, hMemIn ⟨u.val, hlt⟩]
      have hpre := evalEncodedWire_prefix' n m s enc x (Nat.zero_le k) hk ⟨u.val, hlt⟩
      dsimp only [P521UniformTMPvsNPBridge.evalEncodedWire] at hpre
      exact hpre.symm
    · have hin : wireOff + n ≤ wireOff + u.val ∧ wireOff + u.val < wireOff + n + k ∧
          wireOff + u.val < wireOff + n + s := by omega
      rw [dite_eq_left hin]
      have hpre := evalEncodedWire_prefix' n m s enc x hk le_rfl u
      have hfin : (⟨wireOff + u.val - wireOff, by omega⟩ : Fin (n + s)) = ⟨u.val, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel_left wireOff u.val)
      rw [hfin, hpre]
  have hgate_loop : ∀ (rem : ℕ), rem ≤ s →
      let k := s - rem
      (SubTM.whileLoop (primDecTest (reg 8)) (evalCircuitGateBody reg)).RunsWithin
        (300000 * (K + 4) * (rem + 1) * P ^ 4)
        (-1)
        (rmTape (mkBank20 reg regs (n + s) gw rem (encOff + k * gw) (n + k) (wireOff + n + k)
          0 0 0 0) (evalCircuitMemGate n m s wireOff enc x mem k) pos)
        (-1)
        (rmTape (mkBank20 reg regs (n + s) gw 0 (encOff + s * gw) (n + s) (wireOff + n + s)
          0 0 0 0) (evalCircuitMemGate n m s wireOff enc x mem s) pos) := by
    intro rem
    induction rem with
    | zero =>
      intro _; dsimp only; rw [Nat.sub_zero]
      have hd := primDecTest_runsWithin_zero (reg 8)
        (mkBank20 reg regs (n + s) gw 0 (encOff + s * gw) (n + s) (wireOff + n + s) 0 0 0 0)
        (evalCircuitMemGate n m s wireOff enc x mem s) pos (mkBank20_get8 hInj _ _ _ _ _ _ _ _ _ _ _)
      refine (SubTM.whileLoop_runsWithin_false (Body := evalCircuitGateBody reg) hd).mono ?_
      have h1 : 1 ≤ (0 + 1) * P ^ 4 := by
        simp only [zero_add, one_mul]; exact Nat.one_le_pow 4 P hP1
      calc 6 * (K + 4) ≤ 300000 * (K + 4) * 1 := by omega
        _ ≤ 300000 * (K + 4) * ((0 + 1) * P ^ 4) := Nat.mul_le_mul_left _ h1
        _ = 300000 * (K + 4) * (0 + 1) * P ^ 4 := by generalize P ^ 4 = Q; ring
    | succ rem ih =>
      intro hrem_le
      let k := s - (rem + 1)
      have hk_lt : k < s := by dsimp only [k]; omega
      have hk_succ : s - rem = k + 1 := by dsimp only [k]; omega
      have hd := primDecTest_runsWithin_pos (reg 8)
        (mkBank20 reg regs (n + s) gw (rem + 1) (encOff + k * gw) (n + k) (wireOff + n + k)
          0 0 0 0)
        (evalCircuitMemGate n m s wireOff enc x mem k) pos
        (by rw [mkBank20_get8 hInj]; omega)
      rw [mkBank20_get8 hInj, Nat.add_sub_cancel, mkBank20_set8 hInj] at hd
      have hd' : _ := hd.mono (by
        have : rem + 1 + 1 ≤ P ^ 4 :=
          le_trans (by dsimp only [P]; omega) (le_trans hP12 hP24)
        exact Nat.mul_le_mul_left (6 * (K + 4)) this)
      have hbody : (evalCircuitGateBody reg).RunsWithin (100000 * (K + 4) * P ^ 4) (-1)
          (rmTape (mkBank20 reg regs (n + s) gw rem (encOff + k * gw) (n + k) (wireOff + n + k)
            0 0 0 0) (evalCircuitMemGate n m s wireOff enc x mem k) pos) (-1)
          (rmTape (mkBank20 reg regs (n + s) gw rem (encOff + (k + 1) * gw) (n + (k + 1))
            (wireOff + n + (k + 1)) 0 0 0 0)
            (evalCircuitMemGate n m s wireOff enc x mem (k + 1)) pos) :=
        evalCircuitGateBody_runsWithin hInj regs mem pos n m s encOff wireOff outOff
          hWireOff hZero enc x k rem hk_lt (hmemGate_enc k (by omega)) (hmemGate_wire k (by omega))
      have hrec := ih (by omega)
      dsimp only at hrec; rw [hk_succ] at hrec
      refine (SubTM.whileLoop_runsWithin_step hd' hbody hrec).mono ?_
      have h1 : 300000 * (K + 4) * (rem + 1 + 1) * P ^ 4 =
          300000 * (K + 4) * P ^ 4 + 300000 * (K + 4) * (rem + 1) * P ^ 4 := by
        generalize P ^ 4 = Q; ring
      have h2 : 6 * (K + 4) * P ^ 4 + 100000 * (K + 4) * P ^ 4 ≤
          300000 * (K + 4) * P ^ 4 := by
        have : 6 * (K + 4) * P ^ 4 + 100000 * (K + 4) * P ^ 4 =
            100006 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring
        rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      omega
  have hg_all := hgate_loop s le_rfl
  dsimp only at hg_all
  simp only [Nat.sub_self, Nat.zero_mul, add_zero, hmemGate0] at hg_all
  have hg_all' := hg_all.monoTo (300000 * (K + 4) * P ^ 5) (by
    have hsP : (s + 1) * P ^ 4 ≤ P * P ^ 4 :=
      Nat.mul_le_mul_right (P ^ 4) (by dsimp only [P]; omega)
    have hp5 : P * P ^ 4 = P ^ 5 := by generalize P = X; ring
    rw [Nat.mul_assoc]; refine Nat.mul_le_mul_left (300000 * (K + 4)) ?_; omega)
  -- Transition to output loop
  have htr1 : (copyReg (reg 1) (reg 8) (reg 19)).RunsWithin
      (1000 * (K + 4) * P ^ 4) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw 0 (encOff + s * gw) (n + s) (wireOff + n + s)
        0 0 0 0) (evalCircuitMemGate n m s wireOff enc x mem s) pos)
      (-1)
      (rmTape (mkBank20 reg regs (n + s) gw m (encOff + s * gw) (n + s) (wireOff + n + s)
        0 0 0 0) (evalCircuitMemGate n m s wireOff enc x mem s) pos) := by
    have h := copyReg_runsWithin (regNe hInj 1 8) (regNe hInj 1 19) (regNe hInj 8 19)
      (mkBank20 reg regs (n + s) gw 0 (encOff + s * gw) (n + s) (wireOff + n + s) 0 0 0 0)
      (evalCircuitMemGate n m s wireOff enc x mem s) pos
    rw [mkBank20_in hInj _ _ _ _ _ _ _ _ _ _ _ 1 (by decide), hM,
        mkBank20_get8 hInj, mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
        mkBank20_set8 hInj, mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at h
    refine h.mono ?_
    have : (m + 0 + 0 + 2) ^ 2 ≤ P ^ 4 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2) hP24
    calc 66 * (K + 4) * (m + 0 + 0 + 2) ^ 2 ≤ 66 * (K + 4) * P ^ 4 := Nat.mul_le_mul_left _ this
      _ ≤ 1000 * (K + 4) * P ^ 4 := Nat.mul_le_mul_right _ (by omega)
  have htr2 : (copyReg (reg 5) (reg 11) (reg 19)).RunsWithin
      (1000 * (K + 4) * P ^ 4) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw m (encOff + s * gw) (n + s) (wireOff + n + s)
        0 0 0 0) (evalCircuitMemGate n m s wireOff enc x mem s) pos)
      (-1)
      (rmTape (mkBank20 reg regs (n + s) gw m (encOff + s * gw) (n + s) outOff
        0 0 0 0) (evalCircuitMemGate n m s wireOff enc x mem s) pos) := by
    have h := copyReg_runsWithin (regNe hInj 5 11) (regNe hInj 5 19) (regNe hInj 11 19)
      (mkBank20 reg regs (n + s) gw m (encOff + s * gw) (n + s) (wireOff + n + s) 0 0 0 0)
      (evalCircuitMemGate n m s wireOff enc x mem s) pos
    rw [mkBank20_in hInj _ _ _ _ _ _ _ _ _ _ _ 5 (by decide), hOutOff,
        mkBank20_get11 hInj, mkBank20_z hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide),
        mkBank20_set11 hInj, mkBank20_noop_ge16 hInj hZero _ _ _ _ _ _ _ _ _ _ 19 (by decide)] at h
    refine h.mono ?_
    have h1 : (outOff + (wireOff + n + s) + 0 + 2) ^ 2 ≤ (2 * P) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    have h2 : (2 * P) ^ 2 ≤ 4 * P ^ 4 := by
      have : (2 * P) ^ 2 = 4 * P ^ 2 := by generalize P = X; ring
      rw [this]; exact Nat.mul_le_mul_left 4 hP24
    calc 66 * (K + 4) * (outOff + (wireOff + n + s) + 0 + 2) ^ 2
        ≤ 66 * (K + 4) * (4 * P ^ 4) := Nat.mul_le_mul_left _ (le_trans h1 h2)
      _ = 264 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring
      _ ≤ 1000 * (K + 4) * P ^ 4 := Nat.mul_le_mul_right _ (by omega)
  have htr := SubTM.seq_runsWithin htr1 htr2
  -- Output loop
  have hmemOut0 : evalCircuitMemOutStep n m s wireOff outOff enc x mem 0 =
      evalCircuitMemGate n m s wireOff enc x mem s := by
    funext a; unfold evalCircuitMemOutStep
    have hnot : ¬ (outOff ≤ a ∧ a < outOff + 0 ∧ a < outOff + m) := by omega
    rw [dite_eq_right hnot]
  have hmemOut_m : evalCircuitMemOutStep n m s wireOff outOff enc x mem m =
      evalCircuitMemOut n m s wireOff outOff enc x mem := by
    funext a; unfold evalCircuitMemOutStep evalCircuitMemOut evalCircuitMemGate
    by_cases h1 : outOff ≤ a ∧ a < outOff + m
    · have h1' : outOff ≤ a ∧ a < outOff + m ∧ a < outOff + m := ⟨h1.1, h1.2, h1.2⟩
      rw [dite_eq_left h1', dite_eq_left h1]
    · have h1' : ¬ (outOff ≤ a ∧ a < outOff + m ∧ a < outOff + m) := by omega
      rw [dite_eq_right h1', dite_eq_right h1]
      by_cases h2 : wireOff + n ≤ a ∧ a < wireOff + n + s
      · have h2' : wireOff + n ≤ a ∧ a < wireOff + n + s ∧ a < wireOff + n + s :=
          ⟨h2.1, h2.2, h2.2⟩
        rw [dite_eq_left h2', dite_eq_left h2]
      · have h2' : ¬ (wireOff + n ≤ a ∧ a < wireOff + n + s ∧ a < wireOff + n + s) := by omega
        rw [dite_eq_right h2', dite_eq_right h2]
  have hmemOut_enc : ∀ j ≤ m, ∀ i : Fin (P521UniformTMPvsNPBridge.circEncBits n m s),
      evalCircuitMemOutStep n m s wireOff outOff enc x mem j (encOff + i.val) = enc i := by
    intro j hj i; unfold evalCircuitMemOutStep
    have hnot : ¬ (outOff ≤ encOff + i.val ∧ encOff + i.val < outOff + j ∧
        encOff + i.val < outOff + m) := by
      rcases hDisjEncOut with hdisj | hdisj <;> (have := i.isLt; omega)
    rw [dite_eq_right hnot]; exact hmemGate_enc s le_rfl i
  have hmemOut_wire : ∀ j ≤ m, ∀ u : Fin (n + s),
      evalCircuitMemOutStep n m s wireOff outOff enc x mem j (wireOff + u.val) =
        P521UniformTMPvsNPBridge.evalEncodedWire n m s enc x s le_rfl u := by
    intro j hj u; unfold evalCircuitMemOutStep
    have hnot : ¬ (outOff ≤ wireOff + u.val ∧ wireOff + u.val < outOff + j ∧
        wireOff + u.val < outOff + m) := by
      rcases hDisjWireOut with hdisj | hdisj <;> (have := u.isLt; omega)
    rw [dite_eq_right hnot]; exact hmemGate_wire s le_rfl u
  have hout_loop : ∀ (rem : ℕ), rem ≤ m →
      let j := m - rem
      (SubTM.whileLoop (primDecTest (reg 8)) (evalCircuitOutBody reg)).RunsWithin
        (200000 * (K + 4) * (rem + 1) * P ^ 4)
        (-1)
        (rmTape (mkBank20 reg regs (n + s) gw rem (encOff + s * gw + j * (n + s)) (n + s)
          (outOff + j) 0 0 0 0) (evalCircuitMemOutStep n m s wireOff outOff enc x mem j) pos)
        (-1)
        (rmTape (mkBank20 reg regs (n + s) gw 0 (encOff + s * gw + m * (n + s)) (n + s)
          (outOff + m) 0 0 0 0) (evalCircuitMemOutStep n m s wireOff outOff enc x mem m) pos) := by
    intro rem
    induction rem with
    | zero =>
      intro _; dsimp only; rw [Nat.sub_zero]
      have hd := primDecTest_runsWithin_zero (reg 8)
        (mkBank20 reg regs (n + s) gw 0 (encOff + s * gw + m * (n + s)) (n + s) (outOff + m)
          0 0 0 0)
        (evalCircuitMemOutStep n m s wireOff outOff enc x mem m) pos
        (mkBank20_get8 hInj _ _ _ _ _ _ _ _ _ _ _)
      refine (SubTM.whileLoop_runsWithin_false (Body := evalCircuitOutBody reg) hd).mono ?_
      have h1 : 1 ≤ (0 + 1) * P ^ 4 := by
        simp only [zero_add, one_mul]; exact Nat.one_le_pow 4 P hP1
      calc 6 * (K + 4) ≤ 200000 * (K + 4) * 1 := by omega
        _ ≤ 200000 * (K + 4) * ((0 + 1) * P ^ 4) := Nat.mul_le_mul_left _ h1
        _ = 200000 * (K + 4) * (0 + 1) * P ^ 4 := by generalize P ^ 4 = Q; ring
    | succ rem ih =>
      intro hrem_le
      let j := m - (rem + 1)
      have hj_lt : j < m := by dsimp only [j]; omega
      have hj_succ : m - rem = j + 1 := by dsimp only [j]; omega
      have hd := primDecTest_runsWithin_pos (reg 8)
        (mkBank20 reg regs (n + s) gw (rem + 1) (encOff + s * gw + j * (n + s)) (n + s)
          (outOff + j) 0 0 0 0)
        (evalCircuitMemOutStep n m s wireOff outOff enc x mem j) pos
        (by rw [mkBank20_get8 hInj]; omega)
      rw [mkBank20_get8 hInj, Nat.add_sub_cancel, mkBank20_set8 hInj] at hd
      have hd' : _ := hd.mono (by
        have : rem + 1 + 1 ≤ P ^ 4 :=
          le_trans (by dsimp only [P]; omega) (le_trans hP12 hP24)
        exact Nat.mul_le_mul_left (6 * (K + 4)) this)
      have hobody : (evalCircuitOutBody reg).RunsWithin (50000 * (K + 4) * P ^ 4) (-1)
          (rmTape (mkBank20 reg regs (n + s) gw rem (encOff + s * gw + j * (n + s)) (n + s)
            (outOff + j) 0 0 0 0) (evalCircuitMemOutStep n m s wireOff outOff enc x mem j) pos)
          (-1)
          (rmTape (mkBank20 reg regs (n + s) gw rem (encOff + s * gw + (j + 1) * (n + s)) (n + s)
            (outOff + (j + 1)) 0 0 0 0)
            (evalCircuitMemOutStep n m s wireOff outOff enc x mem (j + 1)) pos) :=
        evalCircuitOutBody_runsWithin hInj regs mem pos n m s encOff wireOff outOff
          hWireOff hZero enc x j rem hj_lt (hmemOut_enc j (by omega)) (hmemOut_wire j (by omega))
      have hrec := ih (by omega)
      dsimp only at hrec; rw [hj_succ] at hrec
      refine (SubTM.whileLoop_runsWithin_step hd' hobody hrec).mono ?_
      have h1 : 200000 * (K + 4) * (rem + 1 + 1) * P ^ 4 =
          200000 * (K + 4) * P ^ 4 + 200000 * (K + 4) * (rem + 1) * P ^ 4 := by
        generalize P ^ 4 = Q; ring
      have h2 : 6 * (K + 4) * P ^ 4 + 50000 * (K + 4) * P ^ 4 ≤
          200000 * (K + 4) * P ^ 4 := by
        have : 6 * (K + 4) * P ^ 4 + 50000 * (K + 4) * P ^ 4 =
            50006 * (K + 4) * P ^ 4 := by generalize P ^ 4 = Q; ring
        rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      omega
  have ho_all := hout_loop m le_rfl
  dsimp only at ho_all
  simp only [Nat.sub_self, Nat.zero_mul, add_zero, hmemOut0, hmemOut_m] at ho_all
  have ho_all' := ho_all.monoTo (200000 * (K + 4) * P ^ 5) (by
    have hmP : (m + 1) * P ^ 4 ≤ P * P ^ 4 :=
      Nat.mul_le_mul_right (P ^ 4) (by dsimp only [P]; omega)
    have hp5 : P * P ^ 4 = P ^ 5 := by generalize P = X; ring
    rw [Nat.mul_assoc]; refine Nat.mul_le_mul_left (200000 * (K + 4)) ?_; omega)
  have hclean : (evalCircuitCleanup reg).RunsWithin (5000 * (K + 4) * P ^ 4) (-1)
      (rmTape (mkBank20 reg regs (n + s) gw 0 (encOff + s * gw + m * (n + s)) (n + s)
        (outOff + m) 0 0 0 0) (evalCircuitMemOut n m s wireOff outOff enc x mem) pos)
      (-1) (rmTape regs (evalCircuitMemOut n m s wireOff outOff enc x mem) pos) :=
    evalCircuitCleanup_runsWithin hInj regs
      (evalCircuitMemOut n m s wireOff outOff enc x mem) pos n m s encOff wireOff outOff hZero
  refine (SubTM.seq_runsWithin hsetup (SubTM.seq_runsWithin hg_all'
    (SubTM.seq_runsWithin htr (SubTM.seq_runsWithin ho_all' hclean)))).monoTo
    (600000 * (K + 4) * P ^ 5) ?_
  have h17k : 17000 * (K + 4) * P ^ 4 ≤ 17000 * (K + 4) * P ^ 5 :=
    Nat.mul_le_mul_left (17000 * (K + 4)) hP45
  have hsum : 10000 * (K + 4) * P ^ 4 + (300000 * (K + 4) * P ^ 5 +
      ((1000 * (K + 4) * P ^ 4 + 1000 * (K + 4) * P ^ 4) +
       (200000 * (K + 4) * P ^ 5 + 5000 * (K + 4) * P ^ 4))) =
      17000 * (K + 4) * P ^ 4 + 500000 * (K + 4) * P ^ 5 := by
    generalize P ^ 4 = Q4; generalize P ^ 5 = Q5; ring
  have h517 : 17000 * (K + 4) * P ^ 5 + 500000 * (K + 4) * P ^ 5 ≤
      600000 * (K + 4) * P ^ 5 := by
    have : 17000 * (K + 4) * P ^ 5 + 500000 * (K + 4) * P ^ 5 = 517000 * (K + 4) * P ^ 5 := by
      generalize P ^ 5 = Q5; ring
    rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  omega

/-! ### 2B. Standalone Polynomial-Time Universal `BoolCircuit` Evaluator `evalCircuitDetTM` (`cvpTotalLang ∈ InP_TM`) -/

/-- Exact self-delimiting input bit-length `1^n 0 ++ 1^s 0 ++ enc ++ x` for standalone CVP. -/
def cvpInputBits (n s : ℕ) : ℕ :=
  (n + 1) + (s + 1) + P521UniformTMPvsNPBridge.circEncBits n 1 s + n

/-- Canonical self-delimiting bitstring `1^n 0 ++ 1^s 0 ++ enc ++ x` for a 1-output circuit
encoding `enc : Bits (circEncBits n 1 s)` and input `x : Bits n`. -/
def encodeCVPInput (n s : ℕ) (enc : Bits (P521UniformTMPvsNPBridge.circEncBits n 1 s))
    (x : Bits n) : Bits (cvpInputBits n s) := fun i =>
  if _ : i.val < n then true
  else if _ : i.val = n then false
  else if _ : i.val < (n + 1) + s then true
  else if _ : i.val = (n + 1) + s then false
  else if _ : i.val < (n + 1) + (s + 1) + P521UniformTMPvsNPBridge.circEncBits n 1 s then
    enc ⟨i.val - ((n + 1) + (s + 1)), by omega⟩
  else
    x ⟨i.val - ((n + 1) + (s + 1) + P521UniformTMPvsNPBridge.circEncBits n 1 s), by
      have hi : i.val < (n + 1) + (s + 1) + P521UniformTMPvsNPBridge.circEncBits n 1 s + n :=
        i.isLt
      omega⟩

/-- Total Boolean Circuit Value Problem language on ALL bit-lengths `N` and ALL `z : Bits N`. -/
def cvpTotalLang (N : ℕ) (z : Bits N) : Bool :=
  let pos := inputBits z
  let n := unaryLenAt pos 0 N
  let s := unaryLenAt pos (n + 1) N
  let enc : Bits (P521UniformTMPvsNPBridge.circEncBits n 1 s) :=
    fun i => pos ((n + 1) + (s + 1) + i.val)
  let x : Bits n :=
    fun i => pos ((n + 1) + (s + 1) + P521UniformTMPvsNPBridge.circEncBits n 1 s + i.val)
  P521UniformTMPvsNPBridge.evalEncodedCircuit n 1 s enc x ⟨0, by decide⟩

theorem cvpTotalLang_encodeCVPInput (n s : ℕ)
    (enc : Bits (P521UniformTMPvsNPBridge.circEncBits n 1 s)) (x : Bits n) :
    cvpTotalLang (cvpInputBits n s) (encodeCVPInput n s enc x) =
      P521UniformTMPvsNPBridge.evalEncodedCircuit n 1 s enc x ⟨0, by decide⟩ := by
  let N := cvpInputBits n s
  let z := encodeCVPInput n s enc x
  have hn_lt : n < N := by dsimp only [N, cvpInputBits]; omega
  have hs_lt : (n + 1) + s < N := by dsimp only [N, cvpInputBits]; omega
  have hn_parse : unaryLenAt (inputBits z) 0 N = n := by
    refine unaryLenAt_eq_of_delim (inputBits z) N 0 n (by omega)
      (fun u hu => ?_) ?_
    · rw [zero_add]; unfold inputBits
      rw [dite_eq_left (by omega : u < N)]
      dsimp only [z, encodeCVPInput]; simp [hu]
    · rw [zero_add]; unfold inputBits
      rw [dite_eq_left hn_lt]
      dsimp only [z, encodeCVPInput]; simp
  have hs_parse : unaryLenAt (inputBits z) (n + 1) N = s := by
    refine unaryLenAt_eq_of_delim (inputBits z) N (n + 1) s (by omega)
      (fun u hu => ?_) ?_
    · unfold inputBits
      rw [dite_eq_left (by omega : n + 1 + u < N)]
      dsimp only [z, encodeCVPInput]
      have h1 : ¬ (n + 1 + u < n) := by omega
      have h2 : n + 1 + u ≠ n := by omega
      have h3 : n + 1 + u < (n + 1) + s := by omega
      simp [h1, h2, h3]
    · unfold inputBits
      rw [dite_eq_left hs_lt]
      dsimp only [z, encodeCVPInput]
      have h1 : ¬ (n + 1 + s < n) := by omega
      have h2 : n + 1 + s ≠ n := by omega
      simp [h1, h2]
  unfold cvpTotalLang
  dsimp only
  change (let n' := unaryLenAt (inputBits z) 0 N
    let s' := unaryLenAt (inputBits z) (n' + 1) N
    P521UniformTMPvsNPBridge.evalEncodedCircuit n' 1 s'
      (fun i => inputBits z ((n' + 1) + (s' + 1) + i.val))
      (fun i => inputBits z ((n' + 1) + (s' + 1) +
        P521UniformTMPvsNPBridge.circEncBits n' 1 s' + i.val))
      ⟨0, by decide⟩) = _
  rw [hn_parse]
  dsimp only
  rw [hs_parse]
  have henc_eq : (fun i : Fin (P521UniformTMPvsNPBridge.circEncBits n 1 s) =>
      inputBits z ((n + 1) + (s + 1) + i.val)) = enc := by
    funext i
    unfold inputBits
    have hltN : (n + 1) + (s + 1) + i.val < N := by
      have hi : i.val < P521UniformTMPvsNPBridge.circEncBits n 1 s := i.isLt
      dsimp only [N, cvpInputBits]; omega
    rw [dite_eq_left hltN]
    dsimp only [z, encodeCVPInput]
    have h1 : ¬ ((n + 1) + (s + 1) + i.val < n) := by omega
    have h2 : (n + 1) + (s + 1) + i.val ≠ n := by omega
    have h3 : ¬ ((n + 1) + (s + 1) + i.val < (n + 1) + s) := by omega
    have h4 : (n + 1) + (s + 1) + i.val ≠ (n + 1) + s := by omega
    have h5 : (n + 1) + (s + 1) + i.val <
        (n + 1) + (s + 1) + P521UniformTMPvsNPBridge.circEncBits n 1 s := by
      have := i.isLt; omega
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_left h5]
    exact congrArg enc (Fin.ext (Nat.add_sub_cancel_left _ _))
  have hx_eq : (fun i : Fin n =>
      inputBits z ((n + 1) + (s + 1) +
        P521UniformTMPvsNPBridge.circEncBits n 1 s + i.val)) = x := by
    funext i
    unfold inputBits
    have hltN : (n + 1) + (s + 1) + P521UniformTMPvsNPBridge.circEncBits n 1 s + i.val < N := by
      have hi : i.val < n := i.isLt
      dsimp only [N, cvpInputBits]; omega
    rw [dite_eq_left hltN]
    dsimp only [z, encodeCVPInput]
    have h1 : ¬ ((n + 1) + (s + 1) + P521UniformTMPvsNPBridge.circEncBits n 1 s + i.val < n) := by
      omega
    have h2 : (n + 1) + (s + 1) + P521UniformTMPvsNPBridge.circEncBits n 1 s + i.val ≠ n := by
      omega
    have h3 : ¬ ((n + 1) + (s + 1) + P521UniformTMPvsNPBridge.circEncBits n 1 s + i.val <
        (n + 1) + s) := by omega
    have h4 : (n + 1) + (s + 1) + P521UniformTMPvsNPBridge.circEncBits n 1 s + i.val ≠
        (n + 1) + s := by omega
    have h5 : ¬ ((n + 1) + (s + 1) + P521UniformTMPvsNPBridge.circEncBits n 1 s + i.val <
        (n + 1) + (s + 1) + P521UniformTMPvsNPBridge.circEncBits n 1 s) := by omega
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_right h5]
    exact congrArg x (Fin.ext (Nat.add_sub_cancel_left _ _))
  rw [henc_eq, hx_eq]

theorem cvpTotalLang_encodeBoolCircuit (n s : ℕ) (C : BoolCircuit n 1) (hC : C.size ≤ s)
    (x : Bits n) :
    cvpTotalLang (cvpInputBits n s)
      (encodeCVPInput n s (P521UniformTMPvsNPBridge.encodeBoolCircuit n 1 s C hC) x) =
      evalBool C x ⟨0, by decide⟩ := by
  rw [cvpTotalLang_encodeCVPInput,
      P521UniformTMPvsNPBridge.evalEncodedCircuit_encodeBoolCircuit]

/-- Sub-phase 1 of `evalCircuitTestTM`: initialize `K = 20` registers, parse `(n, s)` in unary,
and compute `circEncBits n 1 s` into `reg 9`. -/
def evalCircuitParseSubTM : SubTM :=
  (primInit 20).seq
    ((scanUnaryOnesSubTM (6 : Fin 20) 0).seq
      ((scanUnaryOnesSubTM (6 : Fin 20) 2).seq
        ((setConst (1 : Fin 20) 1).seq
          ((setConst (3 : Fin 20) 1).seq
            ((setConst (5 : Fin 20) 0).seq
              ((addReg (0 : Fin 20) 2 7 19).seq
                ((copyReg (7 : Fin 20) 8 19).seq
                  ((doubleReg (8 : Fin 20) 18 19).seq
                    ((incConst (8 : Fin 20) 3).seq
                      ((mulReg (2 : Fin 20) 8 9 18 19).seq
                        (addIntoReg (7 : Fin 20) 9 19)))))))))))

/-- Sub-phase 2 of `evalCircuitTestTM`: copy `enc` and `x` slices from positive input tape into `mem`
and clear temporary setup registers `reg 6..9`. -/
def evalCircuitLoadSubTM : SubTM :=
  (copyInputSliceToMem (6 : Fin 20) 3 9 15 16 17 19).seq
    ((addIntoReg (9 : Fin 20) 6 19).seq
      ((addReg (3 : Fin 20) 9 4 19).seq
        ((copyInputSliceToMem (6 : Fin 20) 4 0 15 16 17 19).seq
          ((clearReg (6 : Fin 20)).seq
            ((clearReg (7 : Fin 20)).seq
              ((clearReg (8 : Fin 20)).seq (clearReg (9 : Fin 20))))))))

/-- Complete `TestTM` body of the standalone universal `BoolCircuit` evaluator (`K = 20` registers). -/
def evalCircuitTestTM : TestTM :=
  (evalCircuitParseSubTM.seq
    (evalCircuitLoadSubTM.seq (evalCircuitSubTM (id : Fin 20 → Fin 20)))).seqTest
    (primTestMem (5 : Fin 20))

/-- Explicit polynomial-time single-tape `DetTM` Universal `BoolCircuit` Evaluator! -/
def evalCircuitDetTM : DetTM :=
  evalCircuitTestTM.toHaltingDetTM

private def cvpParsedRegs (n s circLen : ℕ) : Fin 20 → ℕ :=
  fun r =>
    if r = 0 then n
    else if r = 1 then 1
    else if r = 2 then s
    else if r = 3 then 1
    else if r = 6 then n + 1 + s + 1
    else if r = 7 then n + s
    else if r = 8 then 2 * (n + s) + 3
    else if r = 9 then circLen
    else 0

private def cvpReadyRegs (n s circLen : ℕ) : Fin 20 → ℕ :=
  fun r =>
    if r = 0 then n
    else if r = 1 then 1
    else if r = 2 then s
    else if r = 3 then 1
    else if r = 4 then 1 + circLen
    else 0

private theorem evalCircuitParseSubTM_runsWithin (N : ℕ) (pos : ℕ → Bool)
    (n s : ℕ) (hn_le : n ≤ N) (hs_le : s ≤ N)
    (hn_ones : ∀ u < n, pos (0 + u) = true) (hn_stop : pos (0 + n) = false)
    (hs_ones : ∀ u < s, pos (n + 1 + u) = true) (hs_stop : pos (n + 1 + s) = false) :
    let circLen := P521UniformTMPvsNPBridge.circEncBits n 1 s
    let Q := N + 12
    evalCircuitParseSubTM.RunsWithin (4000000 * Q ^ 10)
      0 (fun i : ℤ => if 0 ≤ i then pos i.toNat else false) (-1)
      (rmTape (cvpParsedRegs n s circLen) (fun _ => false) pos) := by
  intro circLen Q
  have hQ1 : 1 ≤ Q := by dsimp only [Q]; omega
  have hQ_pow : ∀ {a b : ℕ}, a ≤ b → Q ^ a ≤ Q ^ b := fun hab => Nat.pow_le_pow_right hQ1 hab
  have hQ12 : Q ≤ Q ^ 2 := by simpa using hQ_pow (a := 1) (b := 2) (by omega)
  have hcirc_eq : s * (2 * (n + s) + 3) + (n + s) = circLen := by
    dsimp only [circLen, P521UniformTMPvsNPBridge.circEncBits,
      P521UniformTMPvsNPBridge.gateEncBits]
    ring
  have hp0 : (primInit 20).RunsWithin (1000 * Q ^ 10)
      0 (fun i : ℤ => if 0 ≤ i then pos i.toNat else false) (-1)
      (rmTape (K := 20) (fun _ => 0) (fun _ => false) pos) := by
    refine ⟨2 * 20 + 2, ?_, primInit_runsIn 20 pos⟩
    have : 1 ≤ Q ^ 10 := Nat.one_le_pow 10 Q hQ1
    omega
  let rg0 : Fin 20 → ℕ := fun _ => 0
  let mm0 : ℕ → Bool := fun _ => false
  have hp1 := scanUnaryOnesSubTM_runsWithin (K := 20) (rInCur := 6) (rOut := 0) (by decide)
    rg0 mm0 pos n (by simpa [rg0] using hn_ones) (by simpa [rg0] using hn_stop)
  dsimp only [rg0] at hp1; simp only [zero_add] at hp1
  let rg1 := updateReg (updateReg rg0 0 n) 6 (n + 1)
  have hp2 := scanUnaryOnesSubTM_runsWithin (K := 20) (rInCur := 6) (rOut := 2) (by decide)
    rg1 mm0 pos s (by simpa [rg1] using hs_ones) (by simpa [rg1] using hs_stop)
  have h1_6 : rg1 6 = n + 1 := by simp [rg1]
  have h1_2 : rg1 2 = 0 := by simp [rg1, rg0]
  rw [h1_6, h1_2] at hp2
  let rg2 := updateReg (updateReg rg1 2 s) 6 (n + 1 + s + 1)
  have hp3 := setConst_runsWithin (1 : Fin 20) 1 rg2 mm0 pos
  let rg3 := updateReg rg2 1 1
  have hp4 := setConst_runsWithin (3 : Fin 20) 1 rg3 mm0 pos
  let rg4 := updateReg rg3 3 1
  have hp5 := setConst_runsWithin (5 : Fin 20) 0 rg4 mm0 pos
  let rg5 := updateReg rg4 5 0
  have hp6 := addReg_runsWithin (rA := (0 : Fin 20)) (rB := 2) (rDst := 7) (rTmp := 19)
    (by decide) (by decide) (by decide) (by decide) (by decide) rg5 mm0 pos
  have h5_0 : rg5 0 = n := by simp [rg5, rg4, rg3, rg2, rg1]
  have h5_2 : rg5 2 = s := by simp [rg5, rg4, rg3, rg2]
  have h5_7 : rg5 7 = 0 := by simp [rg5, rg4, rg3, rg2, rg1, rg0]
  have h5_19 : rg5 19 = 0 := by simp [rg5, rg4, rg3, rg2, rg1, rg0]
  rw [h5_0, h5_2, h5_7, h5_19] at hp6
  let rg6 := updateReg (updateReg rg5 7 (n + s)) 19 0
  have hp7 := copyReg_runsWithin (rSrc := (7 : Fin 20)) (rDst := 8) (rTmp := 19)
    (by decide) (by decide) (by decide) rg6 mm0 pos
  have h6_7 : rg6 7 = n + s := by simp [rg6]
  have h6_8 : rg6 8 = 0 := by simp [rg6, rg5, rg4, rg3, rg2, rg1, rg0]
  have h6_19 : rg6 19 = 0 := by simp [rg6]
  rw [h6_7, h6_8, h6_19] at hp7
  let rg7 := updateReg (updateReg rg6 8 (n + s)) 19 0
  have hp8 := doubleReg_runsWithin (r := (8 : Fin 20)) (rTmp1 := 18) (rTmp2 := 19)
    (by decide) (by decide) (by decide) rg7 mm0 pos
  have h7_8 : rg7 8 = n + s := by simp [rg7]
  have h7_18 : rg7 18 = 0 := by simp [rg7, rg6, rg5, rg4, rg3, rg2, rg1, rg0]
  have h7_19 : rg7 19 = 0 := by simp [rg7]
  rw [h7_8, h7_18, h7_19] at hp8
  let rg8 := updateReg (updateReg (updateReg rg7 8 (2 * (n + s))) 18 0) 19 0
  have hp9 := incConst_runsWithin (8 : Fin 20) 3 rg8 mm0 pos
  have h8_8 : rg8 8 = 2 * (n + s) := by simp [rg8]
  rw [h8_8] at hp9
  let rg9 := updateReg rg8 8 (2 * (n + s) + 3)
  have hp10 := mulReg_runsWithin (rA := (2 : Fin 20)) (rB := 8) (rDst := 9) (rCnt := 18)
    (rTmp := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rg9 mm0 pos
  have h9_2 : rg9 2 = s := by simp [rg9, rg8, rg7, rg6, rg5, rg4, rg3, rg2]
  have h9_8 : rg9 8 = 2 * (n + s) + 3 := by simp [rg9]
  have h9_9 : rg9 9 = 0 := by simp [rg9, rg8, rg7, rg6, rg5, rg4, rg3, rg2, rg1, rg0]
  have h9_18 : rg9 18 = 0 := by simp [rg9, rg8]
  have h9_19 : rg9 19 = 0 := by simp [rg9, rg8]
  rw [h9_2, h9_8, h9_9, h9_18, h9_19] at hp10
  let rg10 := updateReg (updateReg (updateReg rg9 9 (s * (2 * (n + s) + 3))) 18 0) 19 0
  have hp11 := addIntoReg_runsWithin (rSrc := (7 : Fin 20)) (rDst := 9) (rTmp := 19)
    (by decide) (by decide) (by decide) rg10 mm0 pos
  have h10_7 : rg10 7 = n + s := by simp [rg10, rg9, rg8, rg7, rg6]
  have h10_9 : rg10 9 = s * (2 * (n + s) + 3) := by simp [rg10]
  have h10_19 : rg10 19 = 0 := by simp [rg10]
  rw [h10_7, h10_9, h10_19, hcirc_eq] at hp11
  have hrg11_eq : updateReg (updateReg rg10 9 circLen) 19 0 = cvpParsedRegs n s circLen := by
    funext r; fin_cases r <;>
      simp [cvpParsedRegs, rg10, rg9, rg8, rg7, rg6, rg5, rg4, rg3, rg2, rg1, rg0]
  rw [hrg11_eq] at hp11
  have hp1' : _ := hp1.mono (by
    have : (n + 4) ^ 3 ≤ Q ^ 10 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [Q]; omega) 3) (hQ_pow (by omega))
    calc 64 * (20 + 4) * (n + 4) ^ 3 ≤ 1536 * Q ^ 10 := by
          have h1 := Nat.mul_le_mul_left 1536 this; simpa using h1
      _ ≤ 100000 * Q ^ 10 := Nat.mul_le_mul_right _ (by omega))
  have hp2' : _ := hp2.mono (by
    have : (n + 1 + 0 + s + 4) ^ 3 ≤ (2 * Q) ^ 3 :=
      Nat.pow_le_pow_left (by dsimp only [Q]; omega) 3
    have h2 : (2 * Q) ^ 3 ≤ 8 * Q ^ 10 := by
      have : (2 * Q) ^ 3 = 8 * Q ^ 3 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 8 (hQ_pow (by omega))
    calc 64 * (20 + 4) * (n + 1 + 0 + s + 4) ^ 3 ≤ 1536 * (8 * Q ^ 10) :=
          Nat.mul_le_mul_left 1536 (le_trans this h2)
      _ ≤ 100000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  have hp3' := hp3.monoTo (1000 * Q ^ 10) (by
    have h2_1 : rg2 1 = 0 := by simp [rg2, rg1, rg0]
    rw [h2_1]; have : 1 ≤ Q ^ 10 := Nat.one_le_pow 10 Q hQ1; omega)
  have hp4' := hp4.monoTo (1000 * Q ^ 10) (by
    have h3_3 : rg3 3 = 0 := by simp [rg3, rg2, rg1, rg0]
    rw [h3_3]; have : 1 ≤ Q ^ 10 := Nat.one_le_pow 10 Q hQ1; omega)
  have hp5' := hp5.monoTo (1000 * Q ^ 10) (by
    have h4_5 : rg4 5 = 0 := by simp [rg4, rg3, rg2, rg1, rg0]
    rw [h4_5]; have : 1 ≤ Q ^ 10 := Nat.one_le_pow 10 Q hQ1; omega)
  have hp6' : _ := hp6.mono (by
    have h1 : (n + s + 0 + 0 + 2) ^ 2 ≤ (2 * Q) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [Q]; omega) 2
    have h2 : (2 * Q) ^ 2 ≤ 4 * Q ^ 10 := by
      have : (2 * Q) ^ 2 = 4 * Q ^ 2 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 4 (hQ_pow (by omega))
    calc 310 * (20 + 4) * (n + s + 0 + 0 + 2) ^ 2 ≤ 7440 * (4 * Q ^ 10) :=
          Nat.mul_le_mul_left 7440 (le_trans h1 h2)
      _ ≤ 100000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  have hp7' : _ := hp7.mono (by
    have h1 : (n + s + 0 + 0 + 2) ^ 2 ≤ (2 * Q) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [Q]; omega) 2
    have h2 : (2 * Q) ^ 2 ≤ 4 * Q ^ 10 := by
      have : (2 * Q) ^ 2 = 4 * Q ^ 2 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 4 (hQ_pow (by omega))
    calc 66 * (20 + 4) * (n + s + 0 + 0 + 2) ^ 2 ≤ 1584 * (4 * Q ^ 10) :=
          Nat.mul_le_mul_left 1584 (le_trans h1 h2)
      _ ≤ 100000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  have hp8' : _ := hp8.mono (by
    have h1 : (2 * (n + s) + 0 + 0 + 2) ^ 2 ≤ (4 * Q) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [Q]; omega) 2
    have h2 : (4 * Q) ^ 2 ≤ 16 * Q ^ 10 := by
      have : (4 * Q) ^ 2 = 16 * Q ^ 2 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 16 (hQ_pow (by omega))
    calc 320 * (20 + 4) * (2 * (n + s) + 0 + 0 + 2) ^ 2 ≤ 7680 * (16 * Q ^ 10) :=
          Nat.mul_le_mul_left 7680 (le_trans h1 h2)
      _ ≤ 200000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  have hp9' : _ := hp9.mono (by
    have h1 : 2 * (n + s) + 3 + 1 ≤ 4 * Q ^ 10 := by
      have : 2 * (n + s) + 4 ≤ 4 * Q := by dsimp only [Q]; omega
      have hQ110 : Q ≤ Q ^ 10 := by simpa using hQ_pow (a := 1) (b := 10) (by omega)
      have : 4 * Q ≤ 4 * Q ^ 10 := Nat.mul_le_mul_left 4 hQ110
      omega
    calc 6 * (20 + 4) * (3 + 1) * (2 * (n + s) + 3 + 1)
        = 576 * (2 * (n + s) + 3 + 1) := by ring
      _ ≤ 576 * (4 * Q ^ 10) := Nat.mul_le_mul_left 576 h1
      _ ≤ 100000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  have hp10' := hp10.monoTo (2000000 * Q ^ 10) (by
    have h1 : ((s + 1) * (2 * (n + s) + 3 + 1) + 0 + 0 + 0 + 2) ^ 3 ≤ (6 * Q ^ 2) ^ 3 :=
      Nat.pow_le_pow_left (by
        have h31 : 2 * (n + s) + 3 + 1 = 2 * (n + s) + 4 := by omega
        rw [h31]
        have ha : (s + 1) * (2 * (n + s) + 4) ≤ Q * (5 * Q) :=
          Nat.mul_le_mul (by dsimp only [Q]; omega) (by dsimp only [Q]; omega)
        have hb : Q * (5 * Q) = 5 * Q ^ 2 := by generalize Q = X; ring
        have hc : 2 ≤ Q ^ 2 := le_trans (by dsimp only [Q]; omega) hQ12
        omega) 3
    have h2 : (6 * Q ^ 2) ^ 3 ≤ 216 * Q ^ 10 := by
      have : (6 * Q ^ 2) ^ 3 = 216 * Q ^ 6 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 216 (hQ_pow (by omega))
    have h3 : 200 * (20 + 4) * ((s + 1) * (2 * (n + s) + 3 + 1) + 0 + 0 + 0 + 2) ^ 3 ≤
        4800 * (216 * Q ^ 10) := Nat.mul_le_mul_left 4800 (le_trans h1 h2)
    generalize Q ^ 10 = Z at h3 ⊢
    omega)
  have hp11' : _ := hp11.mono (by
    have h1 : (n + s + s * (2 * (n + s) + 3) + 0 + 2) ^ 2 ≤ (6 * Q ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (by
        have ha : s * (2 * (n + s) + 3) ≤ Q * (4 * Q) :=
          Nat.mul_le_mul (by dsimp only [Q]; omega) (by dsimp only [Q]; omega)
        have hb : Q * (4 * Q) = 4 * Q ^ 2 := by generalize Q = X; ring
        have hc : n + s + 2 ≤ 2 * Q ^ 2 := by
          have : n + s + 2 ≤ 2 * Q := by dsimp only [Q]; omega
          have : 2 * Q ≤ 2 * Q ^ 2 := Nat.mul_le_mul_left 2 hQ12; omega
        omega) 2
    have h2 : (6 * Q ^ 2) ^ 2 ≤ 36 * Q ^ 10 := by
      have : (6 * Q ^ 2) ^ 2 = 36 * Q ^ 4 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 36 (hQ_pow (by omega))
    calc 60 * (20 + 4) * (n + s + s * (2 * (n + s) + 3) + 0 + 2) ^ 2
        ≤ 1440 * (36 * Q ^ 10) := Nat.mul_le_mul_left 1440 (le_trans h1 h2)
      _ ≤ 100000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  refine (SubTM.seq_runsWithin hp0 (SubTM.seq_runsWithin hp1' (SubTM.seq_runsWithin hp2'
    (SubTM.seq_runsWithin hp3' (SubTM.seq_runsWithin hp4' (SubTM.seq_runsWithin hp5'
    (SubTM.seq_runsWithin hp6' (SubTM.seq_runsWithin hp7' (SubTM.seq_runsWithin hp8'
    (SubTM.seq_runsWithin hp9' (SubTM.seq_runsWithin hp10' hp11'))))))))))).mono ?_
  generalize Q ^ 10 = Z
  omega

private theorem evalCircuitLoadSubTM_runsWithin (N : ℕ) (pos : ℕ → Bool)
    (n s : ℕ) (hn_le : n ≤ N) (hs_le : s ≤ N) :
    let circLen := P521UniformTMPvsNPBridge.circEncBits n 1 s
    let inEnc := n + 1 + s + 1
    let Q := N + 12
    let mm1 := sliceCopyMem (fun _ => false) pos inEnc 1 circLen
    let mm2 := sliceCopyMem mm1 pos (inEnc + circLen) (1 + circLen) n
    evalCircuitLoadSubTM.RunsWithin (25000000 * Q ^ 10)
      (-1) (rmTape (cvpParsedRegs n s circLen) (fun _ => false) pos) (-1)
      (rmTape (cvpReadyRegs n s circLen) mm2 pos) := by
  intro circLen inEnc Q mm1 mm2
  have hQ1 : 1 ≤ Q := by dsimp only [Q]; omega
  have hQ_pow : ∀ {a b : ℕ}, a ≤ b → Q ^ a ≤ Q ^ b := fun hab => Nat.pow_le_pow_right hQ1 hab
  have hQ12 : Q ≤ Q ^ 2 := by simpa using hQ_pow (a := 1) (b := 2) (by omega)
  have hcirc_Q : circLen ≤ 5 * Q ^ 2 := by
    dsimp only [circLen, P521UniformTMPvsNPBridge.circEncBits,
      P521UniformTMPvsNPBridge.gateEncBits]
    have h1 : s * (3 + 2 * (n + s)) ≤ Q * (4 * Q) :=
      Nat.mul_le_mul (by dsimp only [Q]; omega) (by dsimp only [Q]; omega)
    have h2 : 1 * (n + s) ≤ Q ^ 2 := by
      have : n + s ≤ 2 * Q := by dsimp only [Q]; omega
      have h2Q : 2 * Q ≤ Q * Q := Nat.mul_le_mul_right Q (by dsimp only [Q]; omega)
      have hQQ : Q * Q = Q ^ 2 := by generalize Q = X; ring
      omega
    have h3 : Q * (4 * Q) = 4 * Q ^ 2 := by generalize Q = X; ring
    omega
  let rg11 := cvpParsedRegs n s circLen
  let mm0 : ℕ → Bool := fun _ => false
  have hp12 := copyInputSliceToMem_runsWithin (rInOff := (6 : Fin 20)) (rMemOff := 3) (rLen := 9)
    (rCnt := 15) (rInCur := 16) (rMemCur := 17) (rTmp := 19)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) rg11 mm0 pos
  have h11_6 : rg11 6 = inEnc := rfl
  have h11_3 : rg11 3 = 1 := rfl
  have h11_9 : rg11 9 = circLen := rfl
  have h11_15 : rg11 15 = 0 := rfl
  have h11_16 : rg11 16 = 0 := rfl
  have h11_17 : rg11 17 = 0 := rfl
  have h11_19 : rg11 19 = 0 := rfl
  rw [h11_6, h11_3, h11_9, h11_15, h11_16, h11_17, h11_19] at hp12
  let rg12 := updateReg (updateReg (updateReg (updateReg rg11 15 0) 16 0) 17 0) 19 0
  have hp13 := addIntoReg_runsWithin (rSrc := (9 : Fin 20)) (rDst := 6) (rTmp := 19)
    (by decide) (by decide) (by decide) rg12 mm1 pos
  have h12_9 : rg12 9 = circLen := rfl
  have h12_6 : rg12 6 = inEnc := rfl
  have h12_19 : rg12 19 = 0 := rfl
  rw [h12_9, h12_6, h12_19] at hp13
  let rg13 := updateReg (updateReg rg12 6 (inEnc + circLen)) 19 0
  have hp14 := addReg_runsWithin (rA := (3 : Fin 20)) (rB := 9) (rDst := 4) (rTmp := 19)
    (by decide) (by decide) (by decide) (by decide) (by decide) rg13 mm1 pos
  have h13_3 : rg13 3 = 1 := rfl
  have h13_9 : rg13 9 = circLen := rfl
  have h13_4 : rg13 4 = 0 := rfl
  have h13_19 : rg13 19 = 0 := rfl
  rw [h13_3, h13_9, h13_4, h13_19] at hp14
  let rg14 := updateReg (updateReg rg13 4 (1 + circLen)) 19 0
  have hp15 := copyInputSliceToMem_runsWithin (rInOff := (6 : Fin 20)) (rMemOff := 4) (rLen := 0)
    (rCnt := 15) (rInCur := 16) (rMemCur := 17) (rTmp := 19)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) rg14 mm1 pos
  have h14_6 : rg14 6 = inEnc + circLen := rfl
  have h14_4 : rg14 4 = 1 + circLen := rfl
  have h14_0 : rg14 0 = n := rfl
  have h14_15 : rg14 15 = 0 := rfl
  have h14_16 : rg14 16 = 0 := rfl
  have h14_17 : rg14 17 = 0 := rfl
  have h14_19 : rg14 19 = 0 := rfl
  rw [h14_6, h14_4, h14_0, h14_15, h14_16, h14_17, h14_19] at hp15
  let rg15 := updateReg (updateReg (updateReg (updateReg rg14 15 0) 16 0) 17 0) 19 0
  have hp16 := clearReg_runsWithin (6 : Fin 20) rg15 mm2 pos
  have h15_6 : rg15 6 = inEnc + circLen := rfl
  rw [h15_6] at hp16
  let rg16 := updateReg rg15 6 0
  have hp17 := clearReg_runsWithin (7 : Fin 20) rg16 mm2 pos
  have h16_7 : rg16 7 = n + s := rfl
  rw [h16_7] at hp17
  let rg17 := updateReg rg16 7 0
  have hp18 := clearReg_runsWithin (8 : Fin 20) rg17 mm2 pos
  have h17_8 : rg17 8 = 2 * (n + s) + 3 := rfl
  rw [h17_8] at hp18
  let rg18 := updateReg rg17 8 0
  have hp19 := clearReg_runsWithin (9 : Fin 20) rg18 mm2 pos
  have h18_9 : rg18 9 = circLen := rfl
  rw [h18_9] at hp19
  have hrg_ready : updateReg rg18 9 0 = cvpReadyRegs n s circLen := by
    funext r; fin_cases r <;>
      simp [cvpReadyRegs, rg18, rg17, rg16, rg15, rg14, rg13, rg12, rg11, cvpParsedRegs]
  rw [hrg_ready] at hp19
  have hp12' : _ := hp12.mono (by
    have h1 : (inEnc + 1 + circLen + 0 + 0 + 0 + 0 + 4) ^ 3 ≤ (7 * Q ^ 2) ^ 3 :=
      Nat.pow_le_pow_left (by
        have : inEnc + 5 ≤ 2 * Q := by dsimp only [inEnc, Q]; omega
        have : 2 * Q ≤ 2 * Q ^ 2 := Nat.mul_le_mul_left 2 hQ12; omega) 3
    have h2 : (7 * Q ^ 2) ^ 3 ≤ 343 * Q ^ 10 := by
      have : (7 * Q ^ 2) ^ 3 = 343 * Q ^ 6 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 343 (hQ_pow (by omega))
    calc 300 * (20 + 4) * (inEnc + 1 + circLen + 0 + 0 + 0 + 0 + 4) ^ 3
        ≤ 7200 * (343 * Q ^ 10) := Nat.mul_le_mul_left 7200 (le_trans h1 h2)
      _ ≤ 3000000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  have hp13' : _ := hp13.mono (by
    have h1 : (circLen + inEnc + 0 + 2) ^ 2 ≤ (7 * Q ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (by
        have : inEnc + 2 ≤ 2 * Q := by dsimp only [inEnc, Q]; omega
        have : 2 * Q ≤ 2 * Q ^ 2 := Nat.mul_le_mul_left 2 hQ12; omega) 2
    have h2 : (7 * Q ^ 2) ^ 2 ≤ 49 * Q ^ 10 := by
      have : (7 * Q ^ 2) ^ 2 = 49 * Q ^ 4 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 49 (hQ_pow (by omega))
    calc 60 * (20 + 4) * (circLen + inEnc + 0 + 2) ^ 2
        ≤ 1440 * (49 * Q ^ 10) := Nat.mul_le_mul_left 1440 (le_trans h1 h2)
      _ ≤ 100000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  have hp14' : _ := hp14.mono (by
    have h1 : (1 + circLen + 0 + 0 + 2) ^ 2 ≤ (6 * Q ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (by
        have : 3 ≤ Q ^ 2 := le_trans (by dsimp only [Q]; omega) hQ12; omega) 2
    have h2 : (6 * Q ^ 2) ^ 2 ≤ 36 * Q ^ 10 := by
      have : (6 * Q ^ 2) ^ 2 = 36 * Q ^ 4 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 36 (hQ_pow (by omega))
    calc 310 * (20 + 4) * (1 + circLen + 0 + 0 + 2) ^ 2
        ≤ 7440 * (36 * Q ^ 10) := Nat.mul_le_mul_left 7440 (le_trans h1 h2)
      _ ≤ 300000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  have hp15' : _ := hp15.mono (by
    have h1 : (inEnc + circLen + (1 + circLen) + n + 0 + 0 + 0 + 0 + 4) ^ 3 ≤ (13 * Q ^ 2) ^ 3 :=
      Nat.pow_le_pow_left (by
        have : inEnc + n + 5 ≤ 3 * Q := by dsimp only [inEnc, Q]; omega
        have : 3 * Q ≤ 3 * Q ^ 2 := Nat.mul_le_mul_left 3 hQ12; omega) 3
    have h2 : (13 * Q ^ 2) ^ 3 ≤ 2197 * Q ^ 10 := by
      have : (13 * Q ^ 2) ^ 3 = 2197 * Q ^ 6 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 2197 (hQ_pow (by omega))
    calc 300 * (20 + 4) * (inEnc + circLen + (1 + circLen) + n + 0 + 0 + 0 + 0 + 4) ^ 3
        ≤ 7200 * (2197 * Q ^ 10) := Nat.mul_le_mul_left 7200 (le_trans h1 h2)
      _ ≤ 16000000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  have hp16' : _ := hp16.mono (by
    have h1 : (inEnc + circLen + 1) ^ 2 ≤ (7 * Q ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (by
        have : inEnc + 1 ≤ 2 * Q := by dsimp only [inEnc, Q]; omega
        have : 2 * Q ≤ 2 * Q ^ 2 := Nat.mul_le_mul_left 2 hQ12; omega) 2
    have h2 : (7 * Q ^ 2) ^ 2 ≤ 49 * Q ^ 10 := by
      have : (7 * Q ^ 2) ^ 2 = 49 * Q ^ 4 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 49 (hQ_pow (by omega))
    calc 6 * (20 + 4) * (inEnc + circLen + 1) ^ 2
        ≤ 144 * (49 * Q ^ 10) := Nat.mul_le_mul_left 144 (le_trans h1 h2)
      _ ≤ 100000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  have hp17' : _ := hp17.mono (by
    have h1 : (n + s + 1) ^ 2 ≤ (2 * Q) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [Q]; omega) 2
    have h2 : (2 * Q) ^ 2 ≤ 4 * Q ^ 10 := by
      have : (2 * Q) ^ 2 = 4 * Q ^ 2 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 4 (hQ_pow (by omega))
    calc 6 * (20 + 4) * (n + s + 1) ^ 2 ≤ 144 * (4 * Q ^ 10) :=
          Nat.mul_le_mul_left 144 (le_trans h1 h2)
      _ ≤ 100000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  have hp18' : _ := hp18.mono (by
    have h1 : (2 * (n + s) + 3 + 1) ^ 2 ≤ (4 * Q) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [Q]; omega) 2
    have h2 : (4 * Q) ^ 2 ≤ 16 * Q ^ 10 := by
      have : (4 * Q) ^ 2 = 16 * Q ^ 2 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 16 (hQ_pow (by omega))
    calc 6 * (20 + 4) * (2 * (n + s) + 3 + 1) ^ 2 ≤ 144 * (16 * Q ^ 10) :=
          Nat.mul_le_mul_left 144 (le_trans h1 h2)
      _ ≤ 100000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  have hp19' : _ := hp19.mono (by
    have h1 : (circLen + 1) ^ 2 ≤ (6 * Q ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (by
        have : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q hQ1; omega) 2
    have h2 : (6 * Q ^ 2) ^ 2 ≤ 36 * Q ^ 10 := by
      have : (6 * Q ^ 2) ^ 2 = 36 * Q ^ 4 := by generalize Q = X; ring
      rw [this]; exact Nat.mul_le_mul_left 36 (hQ_pow (by omega))
    calc 6 * (20 + 4) * (circLen + 1) ^ 2 ≤ 144 * (36 * Q ^ 10) :=
          Nat.mul_le_mul_left 144 (le_trans h1 h2)
      _ ≤ 100000 * Q ^ 10 := by generalize Q ^ 10 = Z; omega)
  refine (SubTM.seq_runsWithin hp12' (SubTM.seq_runsWithin hp13' (SubTM.seq_runsWithin hp14'
    (SubTM.seq_runsWithin hp15' (SubTM.seq_runsWithin hp16' (SubTM.seq_runsWithin hp17'
    (SubTM.seq_runsWithin hp18' hp19'))))))).mono ?_
  generalize Q ^ 10 = Z
  omega

attribute [irreducible] evalCircuitSubTM evalCircuitParseSubTM evalCircuitLoadSubTM

theorem evalCircuitDetTM_decides_cvpTotalLang (N : ℕ) (z : Bits N) :
    ∀ T ≥ 500000000000 * (N + 12) ^ 10,
      evalCircuitDetTM.decides T z = cvpTotalLang N z := by
  let pos := inputBits z
  have hpos_ge : ∀ j ≥ N, pos j = false := fun j hj => by
    dsimp only [pos, inputBits]; rw [dite_eq_right (by omega)]
  obtain ⟨hn_le, hn_ones, hn_stop⟩ := unaryLenAt_spec pos N 0
    ⟨N, le_rfl, by rw [zero_add]; exact hpos_ge N le_rfl⟩
  let n := unaryLenAt pos 0 N
  obtain ⟨hs_le, hs_ones, hs_stop⟩ := unaryLenAt_spec pos N (n + 1)
    ⟨N, le_rfl, hpos_ge (n + 1 + N) (by omega)⟩
  let s := unaryLenAt pos (n + 1) N
  let circLen := P521UniformTMPvsNPBridge.circEncBits n 1 s
  let inEnc := n + 1 + s + 1
  let Q := N + 12
  have hQ1 : 1 ≤ Q := by dsimp only [Q]; omega
  have hQ_pow : ∀ {a b : ℕ}, a ≤ b → Q ^ a ≤ Q ^ b := fun hab => Nat.pow_le_pow_right hQ1 hab
  have hQ12 : Q ≤ Q ^ 2 := by simpa using hQ_pow (a := 1) (b := 2) (by omega)
  have hcirc_Q : circLen ≤ 5 * Q ^ 2 := by
    dsimp only [circLen, P521UniformTMPvsNPBridge.circEncBits,
      P521UniformTMPvsNPBridge.gateEncBits]
    have h1 : s * (3 + 2 * (n + s)) ≤ Q * (4 * Q) :=
      Nat.mul_le_mul (by dsimp only [Q]; omega) (by dsimp only [Q]; omega)
    have h2 : 1 * (n + s) ≤ Q ^ 2 := by
      have : n + s ≤ 2 * Q := by dsimp only [Q]; omega
      have h2Q : 2 * Q ≤ Q * Q := Nat.mul_le_mul_right Q (by dsimp only [Q]; omega)
      have hQQ : Q * Q = Q ^ 2 := by generalize Q = X; ring
      omega
    have h3 : Q * (4 * Q) = 4 * Q ^ 2 := by generalize Q = X; ring
    omega
  have htp_init : (evalCircuitDetTM.initConfig z).tape =
      (fun i : ℤ => if 0 ≤ i then pos i.toNat else false) := by
    funext i; exact initConfig_tape_eq_inputBits evalCircuitDetTM z i
  have hparse := evalCircuitParseSubTM_runsWithin N pos n s hn_le hs_le
    hn_ones hn_stop hs_ones hs_stop
  rw [← htp_init] at hparse
  have hload := evalCircuitLoadSubTM_runsWithin N pos n s hn_le hs_le
  let mm1 := sliceCopyMem (fun _ => false) pos inEnc 1 circLen
  let mm2 := sliceCopyMem mm1 pos (inEnc + circLen) (1 + circLen) n
  let rgReady := cvpReadyRegs n s circLen
  let encParsed : Bits circLen := fun i => pos ((n + 1) + (s + 1) + i.val)
  let xParsed : Bits n := fun i => pos ((n + 1) + (s + 1) + circLen + i.val)
  have hReady_zero : ∀ i : Fin 20, 6 ≤ i.val → rgReady i = 0 := by
    intro i hi
    fin_cases i
    all_goals dsimp only at hi; try omega
    all_goals rfl
  have hp20 := evalCircuitSubTM_runsWithin (reg := id) Function.injective_id
    rgReady mm2 pos n 1 s 1 (1 + circLen) 0
    rfl rfl rfl rfl rfl rfl hReady_zero
    (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    encParsed xParsed
    (fun i => by
      dsimp only [mm2, mm1]
      rw [sliceCopyMem_outside _ _ _ _ _ _ (Or.inl (by have := i.isLt; omega)),
          sliceCopyMem_inside _ _ _ _ _ i.val i.isLt]
      dsimp only [encParsed, inEnc]; exact congrArg pos (by omega))
    (fun i => by
      dsimp only [mm2]
      rw [sliceCopyMem_inside _ _ _ _ _ i.val i.isLt]
      dsimp only [xParsed, inEnc]; exact congrArg pos (by omega))
  have hp20' := hp20.monoTo (480000000000 * Q ^ 10) (by
    have h1 : (n + 1 + s + 1 + (1 + circLen) + 0 + 10) ^ 5 ≤ (8 * Q ^ 2) ^ 5 :=
      Nat.pow_le_pow_left (by
        have : n + s + 13 ≤ 3 * Q := by dsimp only [Q]; omega
        have : 3 * Q ≤ 3 * Q ^ 2 := Nat.mul_le_mul_left 3 hQ12; omega) 5
    have h2 : (8 * Q ^ 2) ^ 5 = 32768 * Q ^ 10 := by generalize Q = X; ring
    have h1' : (n + 1 + s + 1 + (1 + circLen) + 0 + 10) ^ 5 ≤ 32768 * Q ^ 10 := h2 ▸ h1
    have h3 : 600000 * (20 + 4) * (n + 1 + s + 1 + (1 + circLen) + 0 + 10) ^ 5 ≤
        14400000 * (32768 * Q ^ 10) := Nat.mul_le_mul_left 14400000 h1'
    generalize Q ^ 10 = Z at h3 ⊢
    omega)
  let mmOut := evalCircuitMemOut n 1 s (1 + circLen) 0 encParsed xParsed mm2
  have hp21 := primTestMem_runsWithin (5 : Fin 20) rgReady mmOut pos
  have hReady_5 : rgReady 5 = 0 := rfl
  rw [hReady_5] at hp21
  have hmmOut0 : mmOut 0 = cvpTotalLang N z := by
    have h := evalCircuitMemOut_out n 1 s (1 + circLen) 0 encParsed xParsed mm2 ⟨0, by decide⟩
    rw [zero_add] at h
    exact h
  rw [hmmOut0] at hp21
  have hp21' := hp21.monoTo (1000 * Q ^ 10) (by
    have : 1 ≤ Q ^ 10 := Nat.one_le_pow 10 Q hQ1
    omega)
  have hall : evalCircuitTestTM.RunsWithin (500000000000 * Q ^ 10)
      0 ((evalCircuitDetTM.initConfig z).tape) (cvpTotalLang N z) (-1)
      (rmTape rgReady mmOut pos) := by
    refine (SubTM.seqTest_runsWithin
      (SubTM.seq_runsWithin hparse (SubTM.seq_runsWithin hload hp20')) hp21').mono ?_
    generalize Q ^ 10 = Z
    omega
  exact TestTM.toHaltingDetTM_decides z hall

/-- Helper bounding `(N + C) ^ D ≤ (C + 2) ^ D * N ^ D + (C + 2) ^ D` for `InP_TM` polynomial form `c * N ^ d + c`! -/
theorem add_const_pow_le_poly (N C D : ℕ) :
    (N + C) ^ D ≤ (C + 2) ^ D * N ^ D + (C + 2) ^ D := by
  by_cases hN : N = 0
  · subst hN
    simp only [zero_add]
    exact le_trans (Nat.pow_le_pow_left (by omega : C ≤ C + 2) D) (Nat.le_add_left _ _)
  · have h1 : N + C ≤ (C + 2) * N := by
      calc N + C = 1 * N + C * 1 := by ring
        _ ≤ 2 * N + C * N :=
            Nat.add_le_add (Nat.mul_le_mul_right N (by omega))
              (Nat.mul_le_mul_left C (by omega))
        _ = (C + 2) * N := by ring
    calc (N + C) ^ D ≤ ((C + 2) * N) ^ D := Nat.pow_le_pow_left h1 D
      _ = (C + 2) ^ D * N ^ D := Nat.mul_pow (C + 2) N D
      _ ≤ (C + 2) ^ D * N ^ D + (C + 2) ^ D := Nat.le_add_right _ _

/-- **DELIVERABLE 1A — Standalone Polynomial-Time Universal `BoolCircuit` Evaluator (`cvpTotalLang ∈ InP_TM`):**
`evalCircuitDetTM` decides `cvpTotalLang` on ALL bit-lengths `N` in uniform polynomial `DetTM` time! -/
theorem cvpTotalLang_in_P_TM :
    P521UniformTMPvsNPBridge.InP_TM (fun N => N) cvpTotalLang := by
  let c := 500000000000 * 14 ^ 10
  refine ⟨evalCircuitDetTM, c, 10, fun N z => ?_⟩
  refine evalCircuitDetTM_decides_cvpTotalLang N z (c * N ^ 10 + c) ?_
  have h1 := add_const_pow_le_poly N 12 10
  dsimp only [c]
  calc 500000000000 * (N + 12) ^ 10
      ≤ 500000000000 * (14 ^ 10 * N ^ 10 + 14 ^ 10) := Nat.mul_le_mul_left _ h1
    _ = 500000000000 * 14 ^ 10 * N ^ 10 + 500000000000 * 14 ^ 10 := by
        generalize N ^ 10 = X; ring

/-- **DELIVERABLE 1B — Exact Polynomial-Time Evaluation of Any Canonical Encoded `BoolCircuit`:** -/
theorem evalCircuitDetTM_decides_encoded (n s : ℕ)
    (enc : Bits (P521UniformTMPvsNPBridge.circEncBits n 1 s)) (x : Bits n)
    (T : ℕ) (hT : 500000000000 * (cvpInputBits n s + 12) ^ 10 ≤ T) :
    evalCircuitDetTM.decides T (encodeCVPInput n s enc x) =
      P521UniformTMPvsNPBridge.evalEncodedCircuit n 1 s enc x ⟨0, by decide⟩ := by
  rw [evalCircuitDetTM_decides_cvpTotalLang (cvpInputBits n s) (encodeCVPInput n s enc x) T hT,
      cvpTotalLang_encodeCVPInput]

/-- **DELIVERABLE 1C — Exact Polynomial-Time Evaluation of Any `Cslib` `BoolCircuit n 1`:** -/
theorem evalCircuitDetTM_decides_boolCircuit (n s : ℕ)
    (C : BoolCircuit n 1) (hC : C.size ≤ s) (x : Bits n)
    (T : ℕ) (hT : 500000000000 * (cvpInputBits n s + 12) ^ 10 ≤ T) :
    evalCircuitDetTM.decides T
      (encodeCVPInput n s (P521UniformTMPvsNPBridge.encodeBoolCircuit n 1 s C hC) x) =
      evalBool C x ⟨0, by decide⟩ := by
  rw [evalCircuitDetTM_decides_encoded n s _ x T hT,
      P521UniformTMPvsNPBridge.evalEncodedCircuit_encodeBoolCircuit]

/-! ### 2C. Composable `DetTM` Simulators (`simFixedDetTMTestTM` & `simDecodedDetTMTestTM`) -/

/-- Functional specification of zeroing `mem[off .. off + len - 1]`. -/
def clearSliceMem (mem : ℕ → Bool) (off len : ℕ) : ℕ → Bool :=
  fun a => if off ≤ a ∧ a < off + len then false else mem a

theorem clearSliceMem_zero (mem : ℕ → Bool) (off : ℕ) :
    clearSliceMem mem off 0 = mem := by
  funext a; unfold clearSliceMem
  have h : ¬ (off ≤ a ∧ a < off + 0) := by omega
  rw [ite_eq_right h]

theorem clearSliceMem_step (mem : ℕ → Bool) (off c : ℕ) :
    clearSliceMem (updateMem mem off false) (off + 1) c =
      clearSliceMem mem off (c + 1) := by
  funext a; unfold clearSliceMem updateMem
  by_cases ha : a = off
  · subst a
    have h1 : ¬ (off + 1 ≤ off ∧ off < off + 1 + c) := by omega
    have h2 : off ≤ off ∧ off < off + (c + 1) := by omega
    rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left h2]
  · by_cases hin : off + 1 ≤ a ∧ a < off + 1 + c
    · have hin2 : off ≤ a ∧ a < off + (c + 1) := by omega
      rw [ite_eq_left hin, ite_eq_left hin2]
    · have hout2 : ¬ (off ≤ a ∧ a < off + (c + 1)) := by omega
      rw [ite_eq_right hin, ite_eq_right ha, ite_eq_right hout2]

theorem clearSliceMem_inside (mem : ℕ → Bool) (off len i : ℕ) (hi : i < len) :
    clearSliceMem mem off len (off + i) = false := by
  unfold clearSliceMem
  have h : off ≤ off + i ∧ off + i < off + len := by omega
  rw [ite_eq_left h]

theorem clearSliceMem_outside (mem : ℕ → Bool) (off len a : ℕ)
    (hout : a < off ∨ off + len ≤ a) :
    clearSliceMem mem off len a = mem a := by
  unfold clearSliceMem
  have h : ¬ (off ≤ a ∧ a < off + len) := by omega
  rw [ite_eq_right h]

/-- Zero `mem[regs rOff .. regs rOff + regs rLen - 1]`, preserving `rOff, rLen` and zeroing
`rCur, rRem, rTmp` (`rOff = rLen` allowed!). -/
def clearMemSliceSubTM {K : ℕ} (rOff rLen rCur rRem rTmp : Fin K) : SubTM :=
  (copyReg rOff rCur rTmp).seq
    ((copyReg rLen rRem rTmp).seq
      ((SubTM.whileLoop (primDecTest rRem)
        ((primSetMem rCur false).seq (primInc rCur))).seq
        (clearReg rCur)))

theorem clearMemSliceSubTM_runsWithin {K : ℕ} {rOff rLen rCur rRem rTmp : Fin K}
    (hOC : rOff ≠ rCur) (hOT : rOff ≠ rTmp)
    (hLC : rLen ≠ rCur) (hLR : rLen ≠ rRem) (hLT : rLen ≠ rTmp)
    (hCR : rCur ≠ rRem) (hCT : rCur ≠ rTmp) (hRT : rRem ≠ rTmp)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (clearMemSliceSubTM rOff rLen rCur rRem rTmp).RunsWithin
      (200 * (K + 4) *
        (regs rOff + regs rLen + regs rCur + regs rRem + regs rTmp + 4) ^ 2)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape (updateReg (updateReg (updateReg regs rCur 0) rRem 0) rTmp 0)
        (clearSliceMem mem (regs rOff) (regs rLen)) pos) := by
  have h1 := copyReg_runsWithin hOC hOT hCT regs mem pos
  let rg1 := updateReg (updateReg regs rCur (regs rOff)) rTmp 0
  have h2 := copyReg_runsWithin hLR hLT hRT rg1 mem pos
  have h1_l : rg1 rLen = regs rLen := by dsimp only [rg1]; simp [hLT, hLC]
  have h1_r : rg1 rRem = regs rRem := by dsimp only [rg1]; simp [hRT, Ne.symm hCR]
  have h1_t : rg1 rTmp = 0 := by dsimp only [rg1]; simp
  rw [h1_l, h1_r, h1_t] at h2
  let rg2 := updateReg (updateReg rg1 rRem (regs rLen)) rTmp 0
  let P := regs rOff + regs rLen + 4
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  have hloop : ∀ (c : ℕ) (rg : Fin K → ℕ) (mm : ℕ → Bool),
      rg rRem = c → c ≤ regs rLen → rg rCur + c = regs rOff + regs rLen →
      (SubTM.whileLoop (primDecTest rRem)
        ((primSetMem rCur false).seq (primInc rCur))).RunsWithin
        (20 * (K + 4) * (c + 1) * P)
        (-1) (rmTape rg mm pos) (-1)
        (rmTape (updateReg (updateReg rg rRem 0) rCur (regs rOff + regs rLen))
          (clearSliceMem mm (rg rCur) c) pos) := by
    intro c
    induction c with
    | zero =>
      intro rg mm hr _ hc
      rw [add_zero] at hc; rw [clearSliceMem_zero]
      have hd := primDecTest_runsWithin_zero rRem rg mm pos hr
      have hw := SubTM.whileLoop_runsWithin_false
        (Body := (primSetMem rCur false).seq (primInc rCur)) hd
      have hreg : updateReg (updateReg rg rRem 0) rCur (regs rOff + regs rLen) = rg := by
        funext i
        by_cases ic : i = rCur
        · subst ic; simp [updateReg, hc]
        · by_cases ir : i = rRem
          · subst ir; simp [updateReg, ic, hr]
          · simp [updateReg, ic, ir]
      rw [hreg]
      refine hw.monoTo (20 * (K + 4) * (0 + 1) * P) ?_
      have : 1 ≤ (0 + 1) * P := by simp only [zero_add, one_mul]; exact hP1
      calc 6 * (K + 4) ≤ 20 * (K + 4) * 1 := by omega
        _ ≤ 20 * (K + 4) * ((0 + 1) * P) := Nat.mul_le_mul_left _ this
        _ = 20 * (K + 4) * (0 + 1) * P := by ring
    | succ c ih =>
      intro rg mm hr hc_le hc
      have hd := primDecTest_runsWithin_pos rRem rg mm pos (by omega)
      rw [hr, Nat.add_sub_cancel] at hd
      let rga := updateReg rg rRem c
      have ha_c : rga rCur = rg rCur := by dsimp only [rga]; simp [hCR]
      have hset := primSetMem_runsWithin rCur false rga mm pos
      rw [ha_c] at hset
      let mm1 := updateMem mm (rg rCur) false
      have hinc := primInc_runsWithin rCur rga mm1 pos
      rw [ha_c] at hinc
      let rgb := updateReg rga rCur (rg rCur + 1)
      have hbody := SubTM.seq_runsWithin hset hinc
      have hrec := ih rgb mm1
        (by dsimp only [rgb, rga]; simp [Ne.symm hCR])
        (by omega)
        (by dsimp only [rgb]; simp; omega)
      have hb_c : rgb rCur = rg rCur + 1 := by dsimp only [rgb]; simp
      rw [hb_c, clearSliceMem_step] at hrec
      have hreg_eq : updateReg (updateReg rgb rRem 0) rCur (regs rOff + regs rLen) =
          updateReg (updateReg rg rRem 0) rCur (regs rOff + regs rLen) := by
        funext i
        by_cases ic : i = rCur
        · subst ic; simp [updateReg]
        · by_cases ir : i = rRem
          · subst ir; simp [updateReg, ic]
          · simp [rgb, rga, updateReg, ic, ir]
      rw [hreg_eq] at hrec
      refine (SubTM.whileLoop_runsWithin_step hd hbody hrec).monoTo
        (20 * (K + 4) * (c + 1 + 1) * P) ?_
      have hstep : 6 * (c + 2) + (6 * (rg rCur + 1) + 6 * (rg rCur + 1)) +
          20 * (c + 1) * P ≤ 20 * (c + 2) * P := by
        have h1 : c + 2 ≤ P := by dsimp only [P]; omega
        have h2 : rg rCur + 1 ≤ P := by dsimp only [P]; omega
        have h3 : 20 * P + 20 * (c + 1) * P = 20 * (c + 2) * P := by ring
        omega
      have hL : 6 * (K + 4) * (c + 1 + 1) +
          (6 * (K + 4) * (rg rCur + 1) + 6 * (K + 4) * (rg rCur + 1)) +
          20 * (K + 4) * (c + 1) * P =
          (K + 4) * (6 * (c + 2) + (6 * (rg rCur + 1) + 6 * (rg rCur + 1)) +
            20 * (c + 1) * P) := by ring
      have hR : (K + 4) * (20 * (c + 2) * P) = 20 * (K + 4) * (c + 1 + 1) * P := by ring
      have hm := Nat.mul_le_mul_left (K + 4) hstep
      omega
  have h2_c : rg2 rCur = regs rOff := by
    dsimp only [rg2, rg1]; simp [hCT, hCR]
  have h3 := hloop (regs rLen) rg2 mem
    (by dsimp only [rg2]; simp [hRT]) le_rfl (by rw [h2_c])
  rw [h2_c] at h3
  let rg3 := updateReg (updateReg rg2 rRem 0) rCur (regs rOff + regs rLen)
  let mmOut := clearSliceMem mem (regs rOff) (regs rLen)
  have h4 := clearReg_runsWithin rCur rg3 mmOut pos
  have h3_c : rg3 rCur = regs rOff + regs rLen := by dsimp only [rg3]; simp
  rw [h3_c] at h4
  have hreg_final : updateReg rg3 rCur 0 =
      updateReg (updateReg (updateReg regs rCur 0) rRem 0) rTmp 0 := by
    funext i
    by_cases it : i = rTmp
    · subst it; simp [rg3, rg2, updateReg, Ne.symm hCT, Ne.symm hRT]
    · by_cases ir : i = rRem
      · subst ir; simp [rg3, updateReg, it, Ne.symm hCR]
      · by_cases ic : i = rCur
        · subst ic; simp [updateReg, it, ir]
        · simp [rg3, rg2, rg1, updateReg, it, ir, ic]
  rw [hreg_final] at h4
  refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2
    (SubTM.seq_runsWithin h3 h4))).monoTo
    (200 * (K + 4) * (regs rOff + regs rLen + regs rCur + regs rRem + regs rTmp + 4) ^ 2) ?_
  set M := regs rOff + regs rLen + regs rCur + regs rRem + regs rTmp + 4
  have hq : 66 * (regs rOff + regs rCur + regs rTmp + 2) ^ 2 +
      (66 * (regs rLen + regs rRem + 0 + 2) ^ 2 +
       (20 * (regs rLen + 1) * P + 6 * (regs rOff + regs rLen + 1) ^ 2)) ≤ 200 * M ^ 2 := by
    have hA : (regs rOff + regs rCur + regs rTmp + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hB : (regs rLen + regs rRem + 0 + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hC : 20 * (regs rLen + 1) * P ≤ 20 * M ^ 2 := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left 20 ?_
      have : (regs rLen + 1) * P ≤ M * M :=
        Nat.mul_le_mul (by dsimp only [M]; omega) (by dsimp only [P, M]; omega)
      have hm : M * M = M ^ 2 := by ring
      omega
    have hD : (regs rOff + regs rLen + 1) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    omega
  have hm := Nat.mul_le_mul_left (K + 4) hq
  have hL : 66 * (K + 4) * (regs rOff + regs rCur + regs rTmp + 2) ^ 2 +
      (66 * (K + 4) * (regs rLen + regs rRem + 0 + 2) ^ 2 +
       (20 * (K + 4) * (regs rLen + 1) * P +
        6 * (K + 4) * (regs rOff + regs rLen + 1) ^ 2)) =
      (K + 4) * (66 * (regs rOff + regs rCur + regs rTmp + 2) ^ 2 +
        (66 * (regs rLen + regs rRem + 0 + 2) ^ 2 +
         (20 * (regs rLen + 1) * P + 6 * (regs rOff + regs rLen + 1) ^ 2))) := by ring
  have hR : (K + 4) * (200 * M ^ 2) = 200 * (K + 4) * M ^ 2 := by ring
  omega

attribute [irreducible] clearMemSliceSubTM

/-- Functional specification of copying `len` bits within `mem` from `srcOff` to `dstOff`. -/
def memCopySlice (mem : ℕ → Bool) (srcOff dstOff len : ℕ) : ℕ → Bool :=
  fun a => if dstOff ≤ a ∧ a < dstOff + len then mem (srcOff + (a - dstOff)) else mem a

theorem memCopySlice_zero (mem : ℕ → Bool) (srcOff dstOff : ℕ) :
    memCopySlice mem srcOff dstOff 0 = mem := by
  funext a; unfold memCopySlice
  have h : ¬ (dstOff ≤ a ∧ a < dstOff + 0) := by omega
  rw [ite_eq_right h]

theorem memCopySlice_step (mem : ℕ → Bool) (srcOff dstOff c : ℕ)
    (hDisj : srcOff + (c + 1) ≤ dstOff ∨ dstOff + (c + 1) ≤ srcOff) :
    memCopySlice (updateMem mem dstOff (mem srcOff)) (srcOff + 1) (dstOff + 1) c =
      memCopySlice mem srcOff dstOff (c + 1) := by
  funext a; unfold memCopySlice updateMem
  by_cases ha : a = dstOff
  · subst a
    have h1 : ¬ (dstOff + 1 ≤ dstOff ∧ dstOff < dstOff + 1 + c) := by omega
    have h2 : dstOff ≤ dstOff ∧ dstOff < dstOff + (c + 1) := by omega
    rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left h2, Nat.sub_self, add_zero]
  · by_cases hin : dstOff + 1 ≤ a ∧ a < dstOff + 1 + c
    · have hin2 : dstOff ≤ a ∧ a < dstOff + (c + 1) := by omega
      have hne : srcOff + 1 + (a - (dstOff + 1)) ≠ dstOff := by
        rcases hDisj with h | h <;> omega
      rw [ite_eq_left hin, ite_eq_right hne, ite_eq_left hin2]
      exact congrArg mem (by omega)
    · have hout2 : ¬ (dstOff ≤ a ∧ a < dstOff + (c + 1)) := by omega
      rw [ite_eq_right hin, ite_eq_right ha, ite_eq_right hout2]

theorem memCopySlice_inside (mem : ℕ → Bool) (srcOff dstOff len i : ℕ) (hi : i < len) :
    memCopySlice mem srcOff dstOff len (dstOff + i) = mem (srcOff + i) := by
  unfold memCopySlice
  have h : dstOff ≤ dstOff + i ∧ dstOff + i < dstOff + len := by omega
  rw [ite_eq_left h, Nat.add_sub_cancel_left]

theorem memCopySlice_outside (mem : ℕ → Bool) (srcOff dstOff len a : ℕ)
    (hout : a < dstOff ∨ dstOff + len ≤ a) :
    memCopySlice mem srcOff dstOff len a = mem a := by
  unfold memCopySlice
  have h : ¬ (dstOff ≤ a ∧ a < dstOff + len) := by omega
  rw [ite_eq_right h]

/-- Copy `regs rLen` bits inside `mem` from `regs rSrc` to `regs rDst` (disjoint slices),
preserving `rSrc, rDst, rLen` and zeroing `rSrcCur, rDstCur, rRem, rTmp`. -/
def copyMemSliceSubTM {K : ℕ}
    (rSrc rDst rLen rSrcCur rDstCur rRem rTmp : Fin K) : SubTM :=
  (copyReg rSrc rSrcCur rTmp).seq
    ((copyReg rDst rDstCur rTmp).seq
      ((copyReg rLen rRem rTmp).seq
        ((SubTM.whileLoop (primDecTest rRem)
          ((SubTM.ite (primTestMem rSrcCur)
              (primSetMem rDstCur true)
              (primSetMem rDstCur false)).seq
            ((primInc rSrcCur).seq (primInc rDstCur)))).seq
          ((clearReg rSrcCur).seq (clearReg rDstCur)))))

theorem copyMemSliceSubTM_runsWithin {K : ℕ}
    {rSrc rDst rLen rSrcCur rDstCur rRem rTmp : Fin K}
    (hS_SC : rSrc ≠ rSrcCur) (hS_T : rSrc ≠ rTmp)
    (hD_SC : rDst ≠ rSrcCur) (hD_DC : rDst ≠ rDstCur) (hD_T : rDst ≠ rTmp)
    (hL_SC : rLen ≠ rSrcCur) (hL_DC : rLen ≠ rDstCur) (hL_R : rLen ≠ rRem) (hL_T : rLen ≠ rTmp)
    (hSC_DC : rSrcCur ≠ rDstCur) (hSC_R : rSrcCur ≠ rRem) (hSC_T : rSrcCur ≠ rTmp)
    (hDC_R : rDstCur ≠ rRem) (hDC_T : rDstCur ≠ rTmp) (hR_T : rRem ≠ rTmp)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool)
    (hDisj : regs rSrc + regs rLen ≤ regs rDst ∨ regs rDst + regs rLen ≤ regs rSrc) :
    (copyMemSliceSubTM rSrc rDst rLen rSrcCur rDstCur rRem rTmp).RunsWithin
      (300 * (K + 4) *
        (regs rSrc + regs rDst + regs rLen + regs rSrcCur +
          regs rDstCur + regs rRem + regs rTmp + 4) ^ 2)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape
        (updateReg (updateReg (updateReg (updateReg regs rSrcCur 0) rDstCur 0) rRem 0) rTmp 0)
        (memCopySlice mem (regs rSrc) (regs rDst) (regs rLen)) pos) := by
  have h1 := copyReg_runsWithin hS_SC hS_T hSC_T regs mem pos
  let rg1 := updateReg (updateReg regs rSrcCur (regs rSrc)) rTmp 0
  have h2 := copyReg_runsWithin hD_DC hD_T hDC_T rg1 mem pos
  have h1_d : rg1 rDst = regs rDst := by dsimp only [rg1]; simp [hD_T, hD_SC]
  have h1_dc : rg1 rDstCur = regs rDstCur := by dsimp only [rg1]; simp [hDC_T, Ne.symm hSC_DC]
  have h1_t : rg1 rTmp = 0 := by dsimp only [rg1]; simp
  rw [h1_d, h1_dc, h1_t] at h2
  let rg2 := updateReg (updateReg rg1 rDstCur (regs rDst)) rTmp 0
  have h3 := copyReg_runsWithin hL_R hL_T hR_T rg2 mem pos
  have h2_l : rg2 rLen = regs rLen := by dsimp only [rg2, rg1]; simp [hL_T, hL_DC, hL_SC]
  have h2_r : rg2 rRem = regs rRem := by
    dsimp only [rg2, rg1]; simp [hR_T, Ne.symm hDC_R, Ne.symm hSC_R]
  have h2_t : rg2 rTmp = 0 := by dsimp only [rg2]; simp
  rw [h2_l, h2_r, h2_t] at h3
  let rg3 := updateReg (updateReg rg2 rRem (regs rLen)) rTmp 0
  let P := regs rSrc + regs rDst + regs rLen + 4
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  have hloop : ∀ (c : ℕ) (rg : Fin K → ℕ) (mm : ℕ → Bool),
      rg rRem = c → c ≤ regs rLen →
      rg rSrcCur + c = regs rSrc + regs rLen →
      rg rDstCur + c = regs rDst + regs rLen →
      (SubTM.whileLoop (primDecTest rRem)
        ((SubTM.ite (primTestMem rSrcCur)
            (primSetMem rDstCur true)
            (primSetMem rDstCur false)).seq
          ((primInc rSrcCur).seq (primInc rDstCur)))).RunsWithin
        (36 * (K + 4) * (c + 1) * P)
        (-1) (rmTape rg mm pos) (-1)
        (rmTape
          (updateReg (updateReg (updateReg rg rRem 0)
            rSrcCur (regs rSrc + regs rLen)) rDstCur (regs rDst + regs rLen))
          (memCopySlice mm (rg rSrcCur) (rg rDstCur) c) pos) := by
    intro c
    induction c with
    | zero =>
      intro rg mm hr _ hsc hdc
      rw [add_zero] at hsc hdc; rw [memCopySlice_zero]
      have hd := primDecTest_runsWithin_zero rRem rg mm pos hr
      have hw := SubTM.whileLoop_runsWithin_false
        (Body := (SubTM.ite (primTestMem rSrcCur)
            (primSetMem rDstCur true) (primSetMem rDstCur false)).seq
          ((primInc rSrcCur).seq (primInc rDstCur))) hd
      have hreg : updateReg (updateReg (updateReg rg rRem 0)
          rSrcCur (regs rSrc + regs rLen)) rDstCur (regs rDst + regs rLen) = rg := by
        funext i
        by_cases idc : i = rDstCur
        · subst idc; simp [updateReg, hdc]
        · by_cases isc : i = rSrcCur
          · subst isc; simp [updateReg, idc, hsc]
          · by_cases ir : i = rRem
            · subst ir; simp [updateReg, idc, isc, hr]
            · simp [updateReg, idc, isc, ir]
      rw [hreg]
      refine hw.monoTo (36 * (K + 4) * (0 + 1) * P) ?_
      have : 1 ≤ (0 + 1) * P := by simp only [zero_add, one_mul]; exact hP1
      calc 6 * (K + 4) ≤ 36 * (K + 4) * 1 := by omega
        _ ≤ 36 * (K + 4) * ((0 + 1) * P) := Nat.mul_le_mul_left _ this
        _ = 36 * (K + 4) * (0 + 1) * P := by ring
    | succ c ih =>
      intro rg mm hr hc_le hsc hdc
      have hd := primDecTest_runsWithin_pos rRem rg mm pos (by omega)
      rw [hr, Nat.add_sub_cancel] at hd
      let rga := updateReg rg rRem c
      have ha_sc : rga rSrcCur = rg rSrcCur := by dsimp only [rga]; simp [hSC_R]
      have ha_dc : rga rDstCur = rg rDstCur := by dsimp only [rga]; simp [hDC_R]
      have htest := primTestMem_runsWithin rSrcCur rga mm pos
      rw [ha_sc] at htest
      have hwrite : (SubTM.ite (primTestMem rSrcCur)
          (primSetMem rDstCur true) (primSetMem rDstCur false)).RunsWithin
          (6 * (K + 4) * (rg rSrcCur + 1) + 6 * (K + 4) * (rg rDstCur + 1))
          (-1) (rmTape rga mm pos) (-1)
          (rmTape rga (updateMem mm (rg rDstCur) (mm (rg rSrcCur))) pos) := by
        cases hbit : mm (rg rSrcCur)
        · rw [hbit] at htest
          have hset := primSetMem_runsWithin rDstCur false rga mm pos
          rw [ha_dc] at hset
          exact SubTM.ite_runsWithin_false htest hset
        · rw [hbit] at htest
          have hset := primSetMem_runsWithin rDstCur true rga mm pos
          rw [ha_dc] at hset
          exact SubTM.ite_runsWithin_true htest hset
      let mm1 := updateMem mm (rg rDstCur) (mm (rg rSrcCur))
      have hinc1 := primInc_runsWithin rSrcCur rga mm1 pos
      rw [ha_sc] at hinc1
      let rgb := updateReg rga rSrcCur (rg rSrcCur + 1)
      have hb_dc : rgb rDstCur = rg rDstCur := by dsimp only [rgb]; simp [Ne.symm hSC_DC, ha_dc]
      have hinc2 := primInc_runsWithin rDstCur rgb mm1 pos
      rw [hb_dc] at hinc2
      let rgc := updateReg rgb rDstCur (rg rDstCur + 1)
      have hbody := SubTM.seq_runsWithin hwrite (SubTM.seq_runsWithin hinc1 hinc2)
      have hrec := ih rgc mm1
        (by dsimp only [rgc, rgb, rga]; simp [Ne.symm hDC_R, Ne.symm hSC_R])
        (by omega)
        (by dsimp only [rgc, rgb]; simp [hSC_DC]; omega)
        (by dsimp only [rgc]; simp; omega)
      have hc_sc : rgc rSrcCur = rg rSrcCur + 1 := by dsimp only [rgc, rgb]; simp [hSC_DC]
      have hc_dc : rgc rDstCur = rg rDstCur + 1 := by dsimp only [rgc]; simp
      have hdisj_step : rg rSrcCur + (c + 1) ≤ rg rDstCur ∨ rg rDstCur + (c + 1) ≤ rg rSrcCur := by
        rcases hDisj with h | h <;> omega
      rw [hc_sc, hc_dc, memCopySlice_step mm (rg rSrcCur) (rg rDstCur) c hdisj_step] at hrec
      have hreg_eq : updateReg (updateReg (updateReg rgc rRem 0)
          rSrcCur (regs rSrc + regs rLen)) rDstCur (regs rDst + regs rLen) =
          updateReg (updateReg (updateReg rg rRem 0)
          rSrcCur (regs rSrc + regs rLen)) rDstCur (regs rDst + regs rLen) := by
        funext i
        by_cases idc : i = rDstCur
        · subst idc; simp [updateReg]
        · by_cases isc : i = rSrcCur
          · subst isc; simp [updateReg, idc]
          · by_cases ir : i = rRem
            · subst ir; simp [updateReg, idc, isc]
            · simp [rgc, rgb, rga, updateReg, idc, isc, ir]
      rw [hreg_eq] at hrec
      refine (SubTM.whileLoop_runsWithin_step hd hbody hrec).monoTo
        (36 * (K + 4) * (c + 1 + 1) * P) ?_
      have hstep : 6 * (c + 2) +
          ((6 * (rg rSrcCur + 1) + 6 * (rg rDstCur + 1)) +
           (6 * (rg rSrcCur + 1) + 6 * (rg rDstCur + 1))) +
          36 * (c + 1) * P ≤ 36 * (c + 2) * P := by
        have h1 : c + 2 ≤ P := by dsimp only [P]; omega
        have h2 : rg rSrcCur + 1 ≤ P := by dsimp only [P]; omega
        have h3 : rg rDstCur + 1 ≤ P := by dsimp only [P]; omega
        have h4 : 36 * P + 36 * (c + 1) * P = 36 * (c + 2) * P := by ring
        omega
      have hm := Nat.mul_le_mul_left (K + 4) hstep
      have hL : 6 * (K + 4) * (c + 1 + 1) +
          ((6 * (K + 4) * (rg rSrcCur + 1) + 6 * (K + 4) * (rg rDstCur + 1)) +
           (6 * (K + 4) * (rg rSrcCur + 1) + 6 * (K + 4) * (rg rDstCur + 1))) +
          36 * (K + 4) * (c + 1) * P =
          (K + 4) * (6 * (c + 2) +
            ((6 * (rg rSrcCur + 1) + 6 * (rg rDstCur + 1)) +
             (6 * (rg rSrcCur + 1) + 6 * (rg rDstCur + 1))) +
            36 * (c + 1) * P) := by ring
      have hR : (K + 4) * (36 * (c + 2) * P) = 36 * (K + 4) * (c + 1 + 1) * P := by ring
      omega
  have h3_sc : rg3 rSrcCur = regs rSrc := by
    dsimp only [rg3, rg2, rg1]; simp [hSC_T, hSC_R, hSC_DC]
  have h3_dc : rg3 rDstCur = regs rDst := by
    dsimp only [rg3, rg2]; simp [hDC_T, hDC_R]
  have h4 := hloop (regs rLen) rg3 mem
    (by dsimp only [rg3]; simp [hR_T]) le_rfl (by rw [h3_sc]) (by rw [h3_dc])
  rw [h3_sc, h3_dc] at h4
  let rg4 := updateReg (updateReg (updateReg rg3 rRem 0)
    rSrcCur (regs rSrc + regs rLen)) rDstCur (regs rDst + regs rLen)
  let mmOut := memCopySlice mem (regs rSrc) (regs rDst) (regs rLen)
  have h5 := clearReg_runsWithin rSrcCur rg4 mmOut pos
  have h4_sc : rg4 rSrcCur = regs rSrc + regs rLen := by dsimp only [rg4]; simp [hSC_DC]
  rw [h4_sc] at h5
  let rg5 := updateReg rg4 rSrcCur 0
  have h6 := clearReg_runsWithin rDstCur rg5 mmOut pos
  have h5_dc : rg5 rDstCur = regs rDst + regs rLen := by
    dsimp only [rg5, rg4]; simp [Ne.symm hSC_DC]
  rw [h5_dc] at h6
  have hreg_final : updateReg rg5 rDstCur 0 =
      updateReg (updateReg (updateReg (updateReg regs rSrcCur 0) rDstCur 0) rRem 0) rTmp 0 := by
    funext i
    by_cases it : i = rTmp
    · subst it; simp [rg5, rg4, rg3, updateReg, Ne.symm hDC_T, Ne.symm hSC_T, Ne.symm hR_T]
    · by_cases ir : i = rRem
      · subst ir; simp [rg5, rg4, updateReg, it, Ne.symm hDC_R, Ne.symm hSC_R]
      · by_cases idc : i = rDstCur
        · subst idc; simp [updateReg, it, ir]
        · by_cases isc : i = rSrcCur
          · subst isc; simp [rg5, updateReg, it, ir, idc]
          · simp [rg5, rg4, rg3, rg2, rg1, updateReg, it, ir, idc, isc]
  rw [hreg_final] at h6
  refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2
    (SubTM.seq_runsWithin h3 (SubTM.seq_runsWithin h4 (SubTM.seq_runsWithin h5 h6))))).monoTo
    (300 * (K + 4) *
      (regs rSrc + regs rDst + regs rLen + regs rSrcCur +
        regs rDstCur + regs rRem + regs rTmp + 4) ^ 2) ?_
  set M := regs rSrc + regs rDst + regs rLen + regs rSrcCur +
    regs rDstCur + regs rRem + regs rTmp + 4
  have hq : 66 * (regs rSrc + regs rSrcCur + regs rTmp + 2) ^ 2 +
      (66 * (regs rDst + regs rDstCur + 0 + 2) ^ 2 +
       (66 * (regs rLen + regs rRem + 0 + 2) ^ 2 +
        (36 * (regs rLen + 1) * P +
         (6 * (regs rSrc + regs rLen + 1) ^ 2 +
          6 * (regs rDst + regs rLen + 1) ^ 2)))) ≤ 300 * M ^ 2 := by
    have hA : (regs rSrc + regs rSrcCur + regs rTmp + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hB : (regs rDst + regs rDstCur + 0 + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hC : (regs rLen + regs rRem + 0 + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hD : 36 * (regs rLen + 1) * P ≤ 36 * M ^ 2 := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left 36 ?_
      have : (regs rLen + 1) * P ≤ M * M :=
        Nat.mul_le_mul (by dsimp only [M]; omega) (by dsimp only [P, M]; omega)
      have hm : M * M = M ^ 2 := by ring
      omega
    have hE : (regs rSrc + regs rLen + 1) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hF : (regs rDst + regs rLen + 1) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    omega
  have hm := Nat.mul_le_mul_left (K + 4) hq
  have hL : 66 * (K + 4) * (regs rSrc + regs rSrcCur + regs rTmp + 2) ^ 2 +
      (66 * (K + 4) * (regs rDst + regs rDstCur + 0 + 2) ^ 2 +
       (66 * (K + 4) * (regs rLen + regs rRem + 0 + 2) ^ 2 +
        (36 * (K + 4) * (regs rLen + 1) * P +
         (6 * (K + 4) * (regs rSrc + regs rLen + 1) ^ 2 +
          6 * (K + 4) * (regs rDst + regs rLen + 1) ^ 2)))) =
      (K + 4) * (66 * (regs rSrc + regs rSrcCur + regs rTmp + 2) ^ 2 +
        (66 * (regs rDst + regs rDstCur + 0 + 2) ^ 2 +
         (66 * (regs rLen + regs rRem + 0 + 2) ^ 2 +
          (36 * (regs rLen + 1) * P +
           (6 * (regs rSrc + regs rLen + 1) ^ 2 +
            6 * (regs rDst + regs rLen + 1) ^ 2))))) := by ring
  have hR : (K + 4) * (300 * M ^ 2) = 300 * (K + 4) * M ^ 2 := by ring
  omega

attribute [irreducible] copyMemSliceSubTM

/-- Non-destructive test `decide (regs rVal = c)` against compile-time constant `c : ℕ`
(zeroing scratch registers `rC, rTmp1, rTmp2, rTmp3`). -/
def testRegEqConst {K : ℕ} (rVal : Fin K) (c : ℕ) (rC rTmp1 rTmp2 rTmp3 : Fin K) : TestTM :=
  ((setConst rC c).seqTest (testRegEq rVal rC rTmp1 rTmp2 rTmp3)).cleanup (clearReg rC)

theorem testRegEqConst_runsWithin {K : ℕ} {rVal rC rTmp1 rTmp2 rTmp3 : Fin K}
    (hVC : rVal ≠ rC) (hV1 : rVal ≠ rTmp1) (hV2 : rVal ≠ rTmp2) (hV3 : rVal ≠ rTmp3)
    (hC1 : rC ≠ rTmp1) (hC2 : rC ≠ rTmp2) (hC3 : rC ≠ rTmp3)
    (h12 : rTmp1 ≠ rTmp2) (h13 : rTmp1 ≠ rTmp3) (h23 : rTmp2 ≠ rTmp3)
    (c : ℕ) (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (testRegEqConst rVal c rC rTmp1 rTmp2 rTmp3).RunsWithin
      (400 * (K + 4) *
        (regs rVal + c + regs rC + regs rTmp1 + regs rTmp2 + regs rTmp3 + 4) ^ 2)
      (-1) (rmTape regs mem pos) (decide (regs rVal = c)) (-1)
      (rmTape (updateReg (updateReg (updateReg (updateReg regs rC 0) rTmp1 0) rTmp2 0) rTmp3 0)
        mem pos) := by
  have h1 := setConst_runsWithin rC c regs mem pos
  let rg1 := updateReg regs rC c
  have h2 := testRegEq_runsWithin hV1 hV2 hV3 hC1 hC2 hC3 h12 h13 h23 rg1 mem pos
  have h1_v : rg1 rVal = regs rVal := by dsimp only [rg1]; simp [hVC]
  have h1_c : rg1 rC = c := by dsimp only [rg1]; simp
  have h1_t1 : rg1 rTmp1 = regs rTmp1 := by dsimp only [rg1]; simp [Ne.symm hC1]
  have h1_t2 : rg1 rTmp2 = regs rTmp2 := by dsimp only [rg1]; simp [Ne.symm hC2]
  have h1_t3 : rg1 rTmp3 = regs rTmp3 := by dsimp only [rg1]; simp [Ne.symm hC3]
  rw [h1_v, h1_c, h1_t1, h1_t2, h1_t3] at h2
  let rg2 := updateReg (updateReg (updateReg rg1 rTmp1 0) rTmp2 0) rTmp3 0
  have h3 := clearReg_runsWithin rC rg2 mem pos
  have h2_c : rg2 rC = c := by dsimp only [rg2, rg1]; simp [hC3, hC2, hC1]
  rw [h2_c] at h3
  have hreg_final : updateReg rg2 rC 0 =
      updateReg (updateReg (updateReg (updateReg regs rC 0) rTmp1 0) rTmp2 0) rTmp3 0 := by
    funext i
    by_cases i3 : i = rTmp3
    · subst i3; simp [rg2, updateReg, Ne.symm hC3]
    · by_cases i2 : i = rTmp2
      · subst i2; simp [rg2, updateReg, i3, Ne.symm hC2]
      · by_cases i1 : i = rTmp1
        · subst i1; simp [rg2, updateReg, i3, i2, Ne.symm hC1]
        · by_cases ic : i = rC
          · subst ic; simp [updateReg, i3, i2, i1]
          · simp [rg2, rg1, updateReg, i3, i2, i1, ic]
  rw [hreg_final] at h3
  refine (TestTM.cleanup_runsWithin (SubTM.seqTest_runsWithin h1 h2) h3).monoTo
    (400 * (K + 4) *
      (regs rVal + c + regs rC + regs rTmp1 + regs rTmp2 + regs rTmp3 + 4) ^ 2) ?_
  set M := regs rVal + c + regs rC + regs rTmp1 + regs rTmp2 + regs rTmp3 + 4
  have hq : (6 * ((regs rC + 1) ^ 2 + (c + 1) ^ 2) +
      324 * (regs rVal + c + regs rTmp1 + regs rTmp2 + regs rTmp3 + 2) ^ 2) +
      6 * (c + 1) ^ 2 ≤ 400 * M ^ 2 := by
    have hA : (regs rC + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hB : (c + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    have hC : (regs rVal + c + regs rTmp1 + regs rTmp2 + regs rTmp3 + 2) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
    omega
  have hm := Nat.mul_le_mul_left (K + 4) hq
  have hL : (6 * (K + 4) * ((regs rC + 1) ^ 2 + (c + 1) ^ 2) +
      324 * (K + 4) * (regs rVal + c + regs rTmp1 + regs rTmp2 + regs rTmp3 + 2) ^ 2) +
      6 * (K + 4) * (c + 1) ^ 2 =
      (K + 4) * ((6 * ((regs rC + 1) ^ 2 + (c + 1) ^ 2) +
        324 * (regs rVal + c + regs rTmp1 + regs rTmp2 + regs rTmp3 + 2) ^ 2) +
        6 * (c + 1) ^ 2) := by ring
  have hR : (K + 4) * (400 * M ^ 2) = 400 * (K + 4) * M ^ 2 := by ring
  omega

attribute [irreducible] testRegEqConst

/-- Initial simulated tape memory in `[simOff, simOff + 2 * T_sim + n + 2)`. -/
def simInitMem (mem₀ : ℕ → Bool) (inOff n simOff T_sim : ℕ) : ℕ → Bool :=
  memCopySlice (clearSliceMem mem₀ simOff (2 * T_sim + n + 2)) inOff (simOff + T_sim) n

/-- Closed-form memory state after `t` simulated steps of `M` on `x : Bits n` inside
`[simOff, simOff + 2 * T_sim + n + 2)`. -/
def simMemAt (M : DetTM) {n : ℕ} (x : Bits n) (mem₀ : ℕ → Bool)
    (simOff T_sim t : ℕ) (a : ℕ) : Bool :=
  if simOff ≤ a ∧ a < simOff + (2 * T_sim + n + 2) then
    (M.run t (M.initConfig x)).tape (((a - simOff : ℕ) : ℤ) - (T_sim : ℤ))
  else
    mem₀ a

theorem simMemAt_outside (M : DetTM) {n : ℕ} (x : Bits n) (mem₀ : ℕ → Bool)
    (simOff T_sim t a : ℕ) (hout : a < simOff ∨ simOff + (2 * T_sim + n + 2) ≤ a) :
    simMemAt M x mem₀ simOff T_sim t a = mem₀ a := by
  unfold simMemAt
  have h : ¬ (simOff ≤ a ∧ a < simOff + (2 * T_sim + n + 2)) := by omega
  rw [ite_eq_right h]

theorem simInitMem_eq_simMemAt_zero (M : DetTM) {n : ℕ} (x : Bits n)
    (mem₀ : ℕ → Bool) (inOff simOff T_sim : ℕ)
    (hDisj : inOff + n ≤ simOff ∨ simOff + (2 * T_sim + n + 2) ≤ inOff)
    (hIn : ∀ i : Fin n, mem₀ (inOff + i.val) = x i) :
    simInitMem mem₀ inOff n simOff T_sim = simMemAt M x mem₀ simOff T_sim 0 := by
  funext a
  unfold simInitMem simMemAt memCopySlice clearSliceMem DetTM.run DetTM.initConfig
  by_cases hwin : simOff ≤ a ∧ a < simOff + (2 * T_sim + n + 2)
  · simp only [hwin, and_self, ↓reduceIte]
    by_cases hin : simOff + T_sim ≤ a ∧ a < simOff + T_sim + n
    · rw [ite_eq_left hin]
      have hout : ¬ (simOff ≤ inOff + (a - (simOff + T_sim)) ∧
          inOff + (a - (simOff + T_sim)) < simOff + (2 * T_sim + n + 2)) := by
        rcases hDisj with h | h <;> omega
      rw [ite_eq_right hout]
      have hlt_n : a - (simOff + T_sim) < n := by omega
      rw [hIn ⟨a - (simOff + T_sim), hlt_n⟩]
      have hz : 0 ≤ (((a - simOff : ℕ) : ℤ) - (T_sim : ℤ)) ∧
          (((a - simOff : ℕ) : ℤ) - (T_sim : ℤ)) < (n : ℤ) := by omega
      rw [dite_eq_left hz]
      exact congrArg x (Fin.ext (by dsimp only; omega))
    · rw [ite_eq_right hin]
      have hz : ¬ (0 ≤ (((a - simOff : ℕ) : ℤ) - (T_sim : ℤ)) ∧
          (((a - simOff : ℕ) : ℤ) - (T_sim : ℤ)) < (n : ℤ)) := by omega
      rw [dite_eq_right hz]
  · have hnot_in : ¬ (simOff + T_sim ≤ a ∧ a < simOff + T_sim + n) := by omega
    rw [ite_eq_right hnot_in, ite_eq_right hwin, ite_eq_right hwin]

theorem simMemAt_read_head (M : DetTM) {n : ℕ} (x : Bits n) (mem₀ : ℕ → Bool)
    (simOff T_sim t : ℕ) (ht : t < T_sim) :
    let cfg := M.run t (M.initConfig x)
    simMemAt M x mem₀ simOff T_sim t (simOff + ((T_sim : ℤ) + cfg.head).toNat) =
      cfg.tape cfg.head := by
  intro cfg
  have hhb := M.run_head_bound x t
  dsimp only [cfg] at *
  unfold simMemAt
  have hwin : simOff ≤ simOff + ((T_sim : ℤ) + (M.run t (M.initConfig x)).head).toNat ∧
      simOff + ((T_sim : ℤ) + (M.run t (M.initConfig x)).head).toNat <
        simOff + (2 * T_sim + n + 2) := by omega
  rw [ite_eq_left hwin]
  exact congrArg (M.run t (M.initConfig x)).tape (by omega)

theorem simMemAt_step (M : DetTM) {n : ℕ} (x : Bits n) (mem₀ : ℕ → Bool)
    (simOff T_sim t : ℕ) (ht : t < T_sim) :
    let cfg := M.run t (M.initConfig x)
    let tr := M.delta cfg.state (cfg.tape cfg.head)
    updateMem (simMemAt M x mem₀ simOff T_sim t)
      (simOff + ((T_sim : ℤ) + cfg.head).toNat) tr.2.1 =
      simMemAt M x mem₀ simOff T_sim (t + 1) := by
  intro cfg tr
  have hhb := M.run_head_bound x t
  funext a
  unfold updateMem simMemAt
  dsimp only [cfg, tr, DetTM.run, DetTM.step] at *
  by_cases ha : a = simOff + ((T_sim : ℤ) + (M.run t (M.initConfig x)).head).toNat
  · subst ha
    have hwin : simOff ≤ simOff + ((T_sim : ℤ) + (M.run t (M.initConfig x)).head).toNat ∧
        simOff + ((T_sim : ℤ) + (M.run t (M.initConfig x)).head).toNat <
          simOff + (2 * T_sim + n + 2) := by omega
    have hz : (((simOff + ((T_sim : ℤ) + (M.run t (M.initConfig x)).head).toNat - simOff : ℕ) : ℤ) -
        (T_sim : ℤ)) = (M.run t (M.initConfig x)).head := by omega
    rw [ite_eq_left rfl, ite_eq_left hwin, ite_eq_left hz]
  · rw [ite_eq_right ha]
    by_cases hwin : simOff ≤ a ∧ a < simOff + (2 * T_sim + n + 2)
    · rw [ite_eq_left hwin, ite_eq_left hwin]
      have hne : (((a - simOff : ℕ) : ℤ) - (T_sim : ℤ)) ≠
          (M.run t (M.initConfig x)).head := by omega
      rw [ite_eq_right hne]
    · rw [ite_eq_right hwin, ite_eq_right hwin]

theorem simHeadIdx_pos (M : DetTM) {n : ℕ} (x : Bits n) (simOff T_sim t : ℕ) (ht : t < T_sim) :
    0 < simOff + ((T_sim : ℤ) + (M.run t (M.initConfig x)).head).toNat := by
  have hhb := M.run_head_bound x t
  omega

theorem simHeadIdx_le (M : DetTM) {n : ℕ} (x : Bits n) (simOff T_sim t : ℕ) (ht : t ≤ T_sim) :
    simOff + ((T_sim : ℤ) + (M.run t (M.initConfig x)).head).toNat ≤ simOff + 2 * T_sim := by
  have hhb := M.run_head_bound x t
  omega

/-- 12-register bank helper for `simFixedDetTMTestTM` (`reg 0..3` inputs, `reg 4..7` state,
`reg 8..11` scratch). -/
def mkBank12 {K : ℕ} (reg : Fin 12 → Fin K) (regs₀ : Fin K → ℕ)
    (v4 v5 v6 v7 : ℕ) : Fin K → ℕ :=
  updateReg (updateReg (updateReg (updateReg regs₀
    (reg 4) v4) (reg 5) v5) (reg 6) v6) (reg 7) v7

private theorem mkBank12_zero {K : ℕ} {reg : Fin 12 → Fin K} (regs₀ : Fin K → ℕ)
    (hZero : ∀ i : Fin 12, 4 ≤ i.val → regs₀ (reg i) = 0) :
    mkBank12 reg regs₀ 0 0 0 0 = regs₀ := by
  unfold mkBank12
  rw [updateReg_eq_self_of_eq (hZero 4 (by decide)),
      updateReg_eq_self_of_eq (hZero 5 (by decide)),
      updateReg_eq_self_of_eq (hZero 6 (by decide)),
      updateReg_eq_self_of_eq (hZero 7 (by decide))]

private theorem mkBank12_in {K : ℕ} {reg : Fin 12 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v4 v5 v6 v7 : ℕ) (i : Fin 12) (hi : i.val < 4) :
    mkBank12 reg regs₀ v4 v5 v6 v7 (reg i) = regs₀ (reg i) := by
  have hne : ∀ (j : Fin 12), 4 ≤ j.val → reg i ≠ reg j :=
    fun j hj h => absurd (hInj h) (by omega)
  unfold mkBank12
  simp only [updateReg, hne 7 (by decide), hne 6 (by decide),
    hne 5 (by decide), hne 4 (by decide), ↓reduceIte]

private theorem mkBank12_z {K : ℕ} {reg : Fin 12 → Fin K} (hInj : Function.Injective reg)
    {regs₀ : Fin K → ℕ} (hZero : ∀ i : Fin 12, 4 ≤ i.val → regs₀ (reg i) = 0)
    (v4 v5 v6 v7 : ℕ) (i : Fin 12) (hi : 8 ≤ i.val) :
    mkBank12 reg regs₀ v4 v5 v6 v7 (reg i) = 0 := by
  have hne : ∀ (j : Fin 12), j.val < 8 → reg i ≠ reg j :=
    fun j hj h => absurd (hInj h) (by omega)
  unfold mkBank12
  simp only [updateReg, hne 7 (by decide), hne 6 (by decide),
    hne 5 (by decide), hne 4 (by decide), ↓reduceIte]
  exact hZero i (by omega)

private theorem mkBank12_get4 {K : ℕ} {reg : Fin 12 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v4 v5 v6 v7 : ℕ) :
    mkBank12 reg regs₀ v4 v5 v6 v7 (reg 4) = v4 := by
  have hne : ∀ (j : Fin 12), (4 : Fin 12) ≠ j → reg 4 ≠ reg j := fun j hj h => hj (hInj h)
  unfold mkBank12
  simp only [updateReg, hne 7 (by decide), hne 6 (by decide), hne 5 (by decide), ↓reduceIte]

private theorem mkBank12_get5 {K : ℕ} {reg : Fin 12 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v4 v5 v6 v7 : ℕ) :
    mkBank12 reg regs₀ v4 v5 v6 v7 (reg 5) = v5 := by
  have hne : ∀ (j : Fin 12), (5 : Fin 12) ≠ j → reg 5 ≠ reg j := fun j hj h => hj (hInj h)
  unfold mkBank12
  simp only [updateReg, hne 7 (by decide), hne 6 (by decide), ↓reduceIte]

private theorem mkBank12_get6 {K : ℕ} {reg : Fin 12 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v4 v5 v6 v7 : ℕ) :
    mkBank12 reg regs₀ v4 v5 v6 v7 (reg 6) = v6 := by
  have hne : ∀ (j : Fin 12), (6 : Fin 12) ≠ j → reg 6 ≠ reg j := fun j hj h => hj (hInj h)
  unfold mkBank12
  simp only [updateReg, hne 7 (by decide), ↓reduceIte]

private theorem mkBank12_get7 {K : ℕ} {reg : Fin 12 → Fin K} (_hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v4 v5 v6 v7 : ℕ) :
    mkBank12 reg regs₀ v4 v5 v6 v7 (reg 7) = v7 := by
  unfold mkBank12; simp [updateReg]

private theorem mkBank12_upd_fin {K : ℕ} {reg : Fin 12 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v4 v5 v6 v7 : ℕ)
    (idx : Fin 12) (hlo : 4 ≤ idx.val) (hhi : idx.val ≤ 7) (w : ℕ) :
    updateReg (mkBank12 reg regs₀ v4 v5 v6 v7) (reg idx) w =
      mkBank12 reg regs₀
        (if idx.val = 4 then w else v4)
        (if idx.val = 5 then w else v5)
        (if idx.val = 6 then w else v6)
        (if idx.val = 7 then w else v7) := by
  have hne : ∀ (a b : Fin 12), a ≠ b → reg a ≠ reg b := fun _ _ h heq => h (hInj heq)
  funext r
  fin_cases idx
  all_goals dsimp only at hlo hhi; try omega
  all_goals
    by_cases h7 : r = reg 7
    · subst h7; simp [mkBank12, updateReg, hne]
    · by_cases h6 : r = reg 6
      · subst h6; simp [mkBank12, updateReg, hne]
      · by_cases h5 : r = reg 5
        · subst h5; simp [mkBank12, updateReg, hne]
        · by_cases h4 : r = reg 4
          · subst h4; simp [mkBank12, updateReg, hne]
          · simp [mkBank12, updateReg, h7, h6, h5, h4]

private theorem mkBank12_set4 {K : ℕ} {reg : Fin 12 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v4 v5 v6 v7 w : ℕ) :
    updateReg (mkBank12 reg regs₀ v4 v5 v6 v7) (reg 4) w = mkBank12 reg regs₀ w v5 v6 v7 := by
  simpa using mkBank12_upd_fin hInj regs₀ v4 v5 v6 v7 4 (by decide) (by decide) w

private theorem mkBank12_set5 {K : ℕ} {reg : Fin 12 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v4 v5 v6 v7 w : ℕ) :
    updateReg (mkBank12 reg regs₀ v4 v5 v6 v7) (reg 5) w = mkBank12 reg regs₀ v4 w v6 v7 := by
  simpa using mkBank12_upd_fin hInj regs₀ v4 v5 v6 v7 5 (by decide) (by decide) w

private theorem mkBank12_set6 {K : ℕ} {reg : Fin 12 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v4 v5 v6 v7 w : ℕ) :
    updateReg (mkBank12 reg regs₀ v4 v5 v6 v7) (reg 6) w = mkBank12 reg regs₀ v4 v5 w v7 := by
  simpa using mkBank12_upd_fin hInj regs₀ v4 v5 v6 v7 6 (by decide) (by decide) w

private theorem mkBank12_set7 {K : ℕ} {reg : Fin 12 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v4 v5 v6 v7 w : ℕ) :
    updateReg (mkBank12 reg regs₀ v4 v5 v6 v7) (reg 7) w = mkBank12 reg regs₀ v4 v5 v6 w := by
  simpa using mkBank12_upd_fin hInj regs₀ v4 v5 v6 v7 7 (by decide) (by decide) w

private theorem mkBank12_noop_ge8 {K : ℕ} {reg : Fin 12 → Fin K} (hInj : Function.Injective reg)
    {regs₀ : Fin K → ℕ} (hZero : ∀ i : Fin 12, 4 ≤ i.val → regs₀ (reg i) = 0)
    (v4 v5 v6 v7 : ℕ) (i : Fin 12) (hi : 8 ≤ i.val) :
    updateReg (mkBank12 reg regs₀ v4 v5 v6 v7) (reg i) 0 = mkBank12 reg regs₀ v4 v5 v6 v7 :=
  updateReg_eq_self_of_eq (mkBank12_z hInj hZero v4 v5 v6 v7 i hi)

private theorem regNe12 {K : ℕ} {reg : Fin 12 → Fin K} (hInj : Function.Injective reg)
    (a b : Fin 12) (h : a ≠ b := by decide) : reg a ≠ reg b :=
  fun e => h (hInj e)

attribute [irreducible] mkBank12

/-- Execute a single compiled `(qNext, wBit, mv)` action of a fixed `DetTM`. -/
def applyFixedActionSubTM {K : ℕ} (rState rHead : Fin K)
    (qNext : ℕ) (wBit : Bool) (mv : ℤ) : SubTM :=
  (primSetMem rHead wBit).seq
    ((setConst rState qNext).seq
      (if mv = 1 then primInc rHead
       else if mv = -1 then predReg rHead
       else SubTM.skip))

private theorem applyFixedActionSubTM_runsWithin {K : ℕ} {rState rHead : Fin K}
    (hSH : rState ≠ rHead) (qNext : ℕ) (wBit : Bool) (mv : ℤ)
    (_hmv : -1 ≤ mv ∧ mv ≤ 1)
    (regs : Fin K → ℕ) (mem : ℕ → Bool) (pos : ℕ → Bool) :
    (applyFixedActionSubTM rState rHead qNext wBit mv).RunsWithin
      (30 * (K + 4) * (regs rState + qNext + regs rHead + 4) ^ 2)
      (-1) (rmTape regs mem pos) (-1)
      (rmTape
        (updateReg (updateReg regs rState qNext) rHead
          (if mv = 1 then regs rHead + 1
           else if mv = -1 then regs rHead - 1
           else regs rHead))
        (updateMem mem (regs rHead) wBit) pos) := by
  have h1 := primSetMem_runsWithin rHead wBit regs mem pos
  let mm1 := updateMem mem (regs rHead) wBit
  have h2 := setConst_runsWithin rState qNext regs mm1 pos
  let rg1 := updateReg regs rState qNext
  have h1_h : rg1 rHead = regs rHead := by dsimp only [rg1]; simp [Ne.symm hSH]
  set M := regs rState + qNext + regs rHead + 4
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hM12 : M ≤ M ^ 2 := by
    have : M * 1 ≤ M * M := Nat.mul_le_mul_left M hM1
    have hm : M * M = M ^ 2 := by ring
    omega
  by_cases hm1 : mv = 1
  · unfold applyFixedActionSubTM; simp only [hm1, ↓reduceIte]
    have h3 := primInc_runsWithin rHead rg1 mm1 pos
    rw [h1_h] at h3
    refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2 h3)).monoTo
      (30 * (K + 4) * M ^ 2) ?_
    have hq : 6 * (regs rHead + 1) +
        (6 * ((regs rState + 1) ^ 2 + (qNext + 1) ^ 2) + 6 * (regs rHead + 1)) ≤ 30 * M ^ 2 := by
      have hA : regs rHead + 1 ≤ M ^ 2 := le_trans (by dsimp only [M]; omega) hM12
      have hB : (regs rState + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
      have hC : (qNext + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
      omega
    have hm := Nat.mul_le_mul_left (K + 4) hq
    have hL : 6 * (K + 4) * (regs rHead + 1) +
        (6 * (K + 4) * ((regs rState + 1) ^ 2 + (qNext + 1) ^ 2) +
         6 * (K + 4) * (regs rHead + 1)) =
        (K + 4) * (6 * (regs rHead + 1) +
          (6 * ((regs rState + 1) ^ 2 + (qNext + 1) ^ 2) + 6 * (regs rHead + 1))) := by ring
    have hR : (K + 4) * (30 * M ^ 2) = 30 * (K + 4) * M ^ 2 := by ring
    omega
  · by_cases hmm1 : mv = -1
    · unfold applyFixedActionSubTM; simp only [hmm1, ↓reduceIte]
      have h3 := predReg_runsWithin rHead rg1 mm1 pos
      rw [h1_h] at h3
      refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2 h3)).monoTo
        (30 * (K + 4) * M ^ 2) ?_
      have hq : 6 * (regs rHead + 1) +
          (6 * ((regs rState + 1) ^ 2 + (qNext + 1) ^ 2) + 6 * (regs rHead + 1)) ≤ 30 * M ^ 2 := by
        have hA : regs rHead + 1 ≤ M ^ 2 := le_trans (by dsimp only [M]; omega) hM12
        have hB : (regs rState + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
        have hC : (qNext + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
        omega
      have hm := Nat.mul_le_mul_left (K + 4) hq
      have hL : 6 * (K + 4) * (regs rHead + 1) +
          (6 * (K + 4) * ((regs rState + 1) ^ 2 + (qNext + 1) ^ 2) +
           6 * (K + 4) * (regs rHead + 1)) =
          (K + 4) * (6 * (regs rHead + 1) +
            (6 * ((regs rState + 1) ^ 2 + (qNext + 1) ^ 2) + 6 * (regs rHead + 1))) := by ring
      have hR : (K + 4) * (30 * M ^ 2) = 30 * (K + 4) * M ^ 2 := by ring
      omega
    · unfold applyFixedActionSubTM; simp only [hm1, hmm1, ↓reduceIte]
      have hnoop : updateReg rg1 rHead (regs rHead) = rg1 := updateReg_eq_self_of_eq h1_h
      have h3 : SubTM.skip.RunsWithin 0 (-1) (rmTape rg1 mm1 pos) (-1)
          (rmTape (updateReg rg1 rHead (regs rHead)) mm1 pos) := by
        rw [hnoop]; exact SubTM.skip_runsWithin (-1) (rmTape rg1 mm1 pos)
      refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2 h3)).monoTo
        (30 * (K + 4) * M ^ 2) ?_
      have hq : 6 * (regs rHead + 1) +
          (6 * ((regs rState + 1) ^ 2 + (qNext + 1) ^ 2) + 0) ≤ 30 * M ^ 2 := by
        have hA : regs rHead + 1 ≤ M ^ 2 := le_trans (by dsimp only [M]; omega) hM12
        have hB : (regs rState + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
        have hC : (qNext + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
        omega
      have hm := Nat.mul_le_mul_left (K + 4) hq
      have hL : 6 * (K + 4) * (regs rHead + 1) +
          (6 * (K + 4) * ((regs rState + 1) ^ 2 + (qNext + 1) ^ 2) + 0) =
          (K + 4) * (6 * (regs rHead + 1) +
            (6 * ((regs rState + 1) ^ 2 + (qNext + 1) ^ 2) + 0)) := by ring
      have hR : (K + 4) * (30 * M ^ 2) = 30 * (K + 4) * M ^ 2 := by ring
      omega

attribute [irreducible] applyFixedActionSubTM

/-- Compile states `0 .. k - 1` of fixed `M : DetTM` into a `SubTM` state dispatcher. -/
def simFixedDispatch (M : DetTM) {K : ℕ} (reg : Fin 12 → Fin K) :
    (k : ℕ) → k ≤ M.numStates → SubTM
  | 0, _ => SubTM.skip
  | k + 1, hk =>
      let trT := M.delta ⟨k, hk⟩ true
      let trF := M.delta ⟨k, hk⟩ false
      SubTM.ite (testRegEqConst (reg 6) k (reg 8) (reg 9) (reg 10) (reg 11))
        (SubTM.ite (primTestMem (reg 5))
          (applyFixedActionSubTM (reg 6) (reg 5) trT.1.val trT.2.1 trT.2.2)
          (applyFixedActionSubTM (reg 6) (reg 5) trF.1.val trF.2.1 trF.2.2))
        (simFixedDispatch M reg k (Nat.le_of_succ_le hk))

private theorem simFixedDispatch_runsWithin (M : DetTM) {K : ℕ} {reg : Fin 12 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mem₀ : ℕ → Bool) (pos : ℕ → Bool)
    (hZero : ∀ i : Fin 12, 4 ≤ i.val → regs (reg i) = 0)
    {n : ℕ} (x : Bits n) (simOff T_sim t rem : ℕ) (ht : t < T_sim) :
    let cfg := M.run t (M.initConfig x)
    let cfg1 := M.run (t + 1) (M.initConfig x)
    let P := simOff + 2 * T_sim + 2 * M.numStates + 8
    ∀ (k : ℕ) (hk : k ≤ M.numStates), cfg.state.val < k →
      (simFixedDispatch M reg k hk).RunsWithin
        (500 * (K + 4) * (k + 1) * P ^ 2)
        (-1)
        (rmTape (mkBank12 reg regs 0 (simOff + ((T_sim : ℤ) + cfg.head).toNat) cfg.state.val rem)
          (simMemAt M x mem₀ simOff T_sim t) pos)
        (-1)
        (rmTape (mkBank12 reg regs 0 (simOff + ((T_sim : ℤ) + cfg1.head).toNat) cfg1.state.val rem)
          (simMemAt M x mem₀ simOff T_sim (t + 1)) pos) := by
  intro cfg cfg1 P k
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  have hP12 : P ≤ P ^ 2 := by
    have : P * 1 ≤ P * P := Nat.mul_le_mul_left P hP1
    have hp : P * P = P ^ 2 := by generalize P = X; ring
    omega
  have hHead_le : simOff + ((T_sim : ℤ) + cfg.head).toNat ≤ simOff + 2 * T_sim :=
    simHeadIdx_le M x simOff T_sim t (by omega)
  have hHead_pos : 0 < simOff + ((T_sim : ℤ) + cfg.head).toNat :=
    simHeadIdx_pos M x simOff T_sim t ht
  induction k with
  | zero => intro _ hlt; omega
  | succ k ih =>
    intro hk hlt
    let mm := simMemAt M x mem₀ simOff T_sim t
    let hIdx := simOff + ((T_sim : ℤ) + cfg.head).toNat
    let rg := mkBank12 reg regs 0 hIdx cfg.state.val rem
    have heqTest := testRegEqConst_runsWithin
      (regNe12 hInj 6 8) (regNe12 hInj 6 9) (regNe12 hInj 6 10) (regNe12 hInj 6 11)
      (regNe12 hInj 8 9) (regNe12 hInj 8 10) (regNe12 hInj 8 11)
      (regNe12 hInj 9 10) (regNe12 hInj 9 11) (regNe12 hInj 10 11)
      k rg mm pos
    dsimp only [rg] at heqTest
    simp only [mkBank12_get6 hInj,
        mkBank12_z hInj hZero _ _ _ _ 8 (by decide),
        mkBank12_z hInj hZero _ _ _ _ 9 (by decide),
        mkBank12_z hInj hZero _ _ _ _ 10 (by decide),
        mkBank12_z hInj hZero _ _ _ _ 11 (by decide),
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 8 (by decide),
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 9 (by decide),
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 10 (by decide),
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 11 (by decide)] at heqTest
    have heqTest' := heqTest.monoTo (400 * (K + 4) * P ^ 2) (by
      have h1 : (cfg.state.val + k + 0 + 0 + 0 + 0 + 4) ^ 2 ≤ P ^ 2 :=
        Nat.pow_le_pow_left (by
          have hs0 := cfg.state.isLt
          have hkle : k + 1 ≤ M.numStates := hk
          dsimp only [P]; omega) 2
      exact Nat.mul_le_mul_left (400 * (K + 4)) h1)
    by_cases hqk : cfg.state.val = k
    · rw [decide_eq_true hqk] at heqTest'
      have hst_eq : (⟨k, hk⟩ : Fin M.numStates) = cfg.state := Fin.ext hqk.symm
      have hmread := primTestMem_runsWithin (reg 5) rg mm pos
      dsimp only [rg] at hmread
      rw [mkBank12_get5 hInj] at hmread
      have hcell : mm hIdx = cfg.tape cfg.head := simMemAt_read_head M x mem₀ simOff T_sim t ht
      rw [hcell] at hmread
      have hmread' := hmread.monoTo (6 * (K + 4) * P ^ 2) (by
        have : hIdx + 1 ≤ P ^ 2 := le_trans (by dsimp only [P]; omega) hP12
        exact Nat.mul_le_mul_left (6 * (K + 4)) this)
      let tr := M.delta cfg.state (cfg.tape cfg.head)
      have hmv_b := M.move_bound cfg.state (cfg.tape cfg.head)
      have hact := applyFixedActionSubTM_runsWithin (regNe12 hInj 6 5)
        tr.1.val tr.2.1 tr.2.2 hmv_b rg mm pos
      dsimp only [rg] at hact
      rw [mkBank12_get6 hInj, mkBank12_get5 hInj, mkBank12_set6 hInj, mkBank12_set5 hInj] at hact
      have hhead_next : (if tr.2.2 = 1 then hIdx + 1 else if tr.2.2 = -1 then hIdx - 1 else hIdx) =
          simOff + ((T_sim : ℤ) + cfg1.head).toNat := by
        have hhb := M.run_head_bound x t
        dsimp only [cfg1, cfg, tr, hIdx, DetTM.run, DetTM.step] at *
        split_ifs <;> omega
      have hst_next : tr.1.val = cfg1.state.val := rfl
      have hmem_next : updateMem mm hIdx tr.2.1 = simMemAt M x mem₀ simOff T_sim (t + 1) :=
        simMemAt_step M x mem₀ simOff T_sim t ht
      rw [hhead_next, hst_next, hmem_next] at hact
      have hact' := hact.monoTo (30 * (K + 4) * P ^ 2) (by
        have h1 : (cfg.state.val + cfg1.state.val + hIdx + 4) ^ 2 ≤ P ^ 2 :=
          Nat.pow_le_pow_left (by
            have hs0 := cfg.state.isLt
            have hs1 := cfg1.state.isLt
            have hhle : hIdx ≤ simOff + 2 * T_sim := hHead_le
            dsimp only [P]; omega) 2
        exact Nat.mul_le_mul_left (30 * (K + 4)) h1)
      unfold simFixedDispatch
      have hinner : (SubTM.ite (primTestMem (reg 5))
          (applyFixedActionSubTM (reg 6) (reg 5) (M.delta ⟨k, hk⟩ true).1.val
            (M.delta ⟨k, hk⟩ true).2.1 (M.delta ⟨k, hk⟩ true).2.2)
          (applyFixedActionSubTM (reg 6) (reg 5) (M.delta ⟨k, hk⟩ false).1.val
            (M.delta ⟨k, hk⟩ false).2.1 (M.delta ⟨k, hk⟩ false).2.2)).RunsWithin
          (36 * (K + 4) * P ^ 2) (-1) (rmTape rg mm pos) (-1)
          (rmTape (mkBank12 reg regs 0 (simOff + ((T_sim : ℤ) + cfg1.head).toNat) cfg1.state.val rem)
            (simMemAt M x mem₀ simOff T_sim (t + 1)) pos) := by
        rw [hst_eq]
        have hsplit : 6 * (K + 4) * P ^ 2 + 30 * (K + 4) * P ^ 2 = 36 * (K + 4) * P ^ 2 := by
          generalize P ^ 2 = Z; ring
        cases hsym : cfg.tape cfg.head
        · rw [hsym] at hmread'
          have hqF : (M.delta cfg.state false).1.val = cfg1.state.val := by
            rw [← hsym]; rfl
          rw [hqF]
          have haF : (applyFixedActionSubTM (reg 6) (reg 5) cfg1.state.val
              (M.delta cfg.state false).2.1 (M.delta cfg.state false).2.2).RunsWithin
              (30 * (K + 4) * P ^ 2) (-1) (rmTape rg mm pos) (-1)
              (rmTape (mkBank12 reg regs 0 (simOff + ((T_sim : ℤ) + cfg1.head).toNat)
                cfg1.state.val rem) (simMemAt M x mem₀ simOff T_sim (t + 1)) pos) := by
            dsimp only [tr] at hact'; rwa [hsym] at hact'
          exact (SubTM.ite_runsWithin_false hmread' haF).monoTo (36 * (K + 4) * P ^ 2)
            (le_of_eq hsplit)
        · rw [hsym] at hmread'
          have hqT : (M.delta cfg.state true).1.val = cfg1.state.val := by
            rw [← hsym]; rfl
          rw [hqT]
          have haT : (applyFixedActionSubTM (reg 6) (reg 5) cfg1.state.val
              (M.delta cfg.state true).2.1 (M.delta cfg.state true).2.2).RunsWithin
              (30 * (K + 4) * P ^ 2) (-1) (rmTape rg mm pos) (-1)
              (rmTape (mkBank12 reg regs 0 (simOff + ((T_sim : ℤ) + cfg1.head).toNat)
                cfg1.state.val rem) (simMemAt M x mem₀ simOff T_sim (t + 1)) pos) := by
            dsimp only [tr] at hact'; rwa [hsym] at hact'
          exact (SubTM.ite_runsWithin_true hmread' haT).monoTo (36 * (K + 4) * P ^ 2)
            (le_of_eq hsplit)
      refine (SubTM.ite_runsWithin_true heqTest' hinner).monoTo
        (500 * (K + 4) * (k + 1 + 1) * P ^ 2) ?_
      have hsum : 400 * (K + 4) * P ^ 2 + 36 * (K + 4) * P ^ 2 = 436 * (K + 4) * P ^ 2 := by
        generalize P ^ 2 = Q; ring
      have h2 : 436 * (K + 4) * P ^ 2 ≤ 500 * (K + 4) * (k + 1 + 1) * P ^ 2 := by
        have hb : 436 * P ^ 2 ≤ 500 * (k + 1 + 1) * P ^ 2 :=
          Nat.mul_le_mul_right (P ^ 2) (by omega)
        have hm := Nat.mul_le_mul_left (K + 4) hb
        have hL : (K + 4) * (436 * P ^ 2) = 436 * (K + 4) * P ^ 2 := by
          generalize P ^ 2 = Q; ring
        have hR : (K + 4) * (500 * (k + 1 + 1) * P ^ 2) =
            500 * (K + 4) * (k + 1 + 1) * P ^ 2 := by
          generalize P ^ 2 = Q; ring
        omega
      omega
    · rw [decide_eq_false hqk] at heqTest'
      have hrec := ih (Nat.le_of_succ_le hk) (by omega)
      unfold simFixedDispatch
      refine (SubTM.ite_runsWithin_false heqTest' hrec).monoTo
        (500 * (K + 4) * (k + 1 + 1) * P ^ 2) ?_
      have h1 : 500 * (K + 4) * (k + 1 + 1) * P ^ 2 =
          500 * (K + 4) * P ^ 2 + 500 * (K + 4) * (k + 1) * P ^ 2 := by
        generalize P ^ 2 = Q; ring
      have h4 : 400 * (K + 4) * P ^ 2 ≤ 500 * (K + 4) * P ^ 2 :=
        Nat.mul_le_mul_right (P ^ 2) (by omega)
      omega

/-- Setup sub-program for `simFixedDetTMTestTM`. -/
def simFixedSetup (M : DetTM) {K : ℕ} (reg : Fin 12 → Fin K) : SubTM :=
  (copyReg (reg 3) (reg 4) (reg 11)).seq
    ((doubleReg (reg 4) (reg 10) (reg 11)).seq
      ((addIntoReg (reg 1) (reg 4) (reg 11)).seq
        ((incConst (reg 4) 2).seq
          ((clearMemSliceSubTM (reg 2) (reg 4) (reg 8) (reg 9) (reg 11)).seq
            ((clearReg (reg 4)).seq
              ((addReg (reg 2) (reg 3) (reg 5) (reg 11)).seq
                ((copyMemSliceSubTM (reg 0) (reg 5) (reg 1)
                    (reg 8) (reg 9) (reg 10) (reg 11)).seq
                  ((setConst (reg 6) M.startState.val).seq
                    (copyReg (reg 3) (reg 7) (reg 11))))))))))

private theorem simFixedSetup_runsWithin (M : DetTM) {K : ℕ} {reg : Fin 12 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mem₀ : ℕ → Bool) (pos : ℕ → Bool)
    (inOff n simOff T_sim : ℕ)
    (h0 : regs (reg 0) = inOff) (h1 : regs (reg 1) = n)
    (h2 : regs (reg 2) = simOff) (h3 : regs (reg 3) = T_sim)
    (hZero : ∀ i : Fin 12, 4 ≤ i.val → regs (reg i) = 0)
    (hDisj : inOff + n ≤ simOff ∨ simOff + (2 * T_sim + n + 2) ≤ inOff)
    (x : Bits n) (hIn : ∀ i : Fin n, mem₀ (inOff + i.val) = x i) :
    (simFixedSetup M reg).RunsWithin
      (3000 * (K + 4) * (inOff + n + simOff + 2 * T_sim + M.numStates + 10) ^ 2)
      (-1) (rmTape regs mem₀ pos) (-1)
      (rmTape (mkBank12 reg regs 0 (simOff + T_sim) M.startState.val T_sim)
        (simMemAt M x mem₀ simOff T_sim 0) pos) := by
  let P := inOff + n + simOff + 2 * T_sim + M.numStates + 10
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  have hP12 : P ≤ P ^ 2 := by
    have : P * 1 ≤ P * P := Nat.mul_le_mul_left P hP1
    have hp : P * P = P ^ 2 := by generalize P = X; ring
    omega
  have hinit_bk : regs = mkBank12 reg regs 0 0 0 0 := (mkBank12_zero regs hZero).symm
  have hs1 : (copyReg (reg 3) (reg 4) (reg 11)).RunsWithin (100 * (K + 4) * P ^ 2)
      (-1) (rmTape regs mem₀ pos) (-1) (rmTape (mkBank12 reg regs T_sim 0 0 0) mem₀ pos) := by
    have h := copyReg_runsWithin (regNe12 hInj 3 4) (regNe12 hInj 3 11) (regNe12 hInj 4 11)
      (mkBank12 reg regs 0 0 0 0) mem₀ pos
    rw [mkBank12_in hInj _ _ _ _ _ 3 (by decide), h3, mkBank12_get4 hInj,
        mkBank12_z hInj hZero _ _ _ _ 11 (by decide), mkBank12_set4 hInj,
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 11 (by decide), ← hinit_bk] at h
    refine h.monoTo (100 * (K + 4) * P ^ 2) ?_
    have hle : (T_sim + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs2 : (doubleReg (reg 4) (reg 10) (reg 11)).RunsWithin (400 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank12 reg regs T_sim 0 0 0) mem₀ pos) (-1)
      (rmTape (mkBank12 reg regs (2 * T_sim) 0 0 0) mem₀ pos) := by
    have h := doubleReg_runsWithin (regNe12 hInj 4 10) (regNe12 hInj 4 11) (regNe12 hInj 10 11)
      (mkBank12 reg regs T_sim 0 0 0) mem₀ pos
    rw [mkBank12_get4 hInj, mkBank12_z hInj hZero _ _ _ _ 10 (by decide),
        mkBank12_z hInj hZero _ _ _ _ 11 (by decide), mkBank12_set4 hInj,
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 10 (by decide),
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 11 (by decide)] at h
    refine h.monoTo (400 * (K + 4) * P ^ 2) ?_
    have hle : (2 * T_sim + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs3 : (addIntoReg (reg 1) (reg 4) (reg 11)).RunsWithin (100 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank12 reg regs (2 * T_sim) 0 0 0) mem₀ pos) (-1)
      (rmTape (mkBank12 reg regs (2 * T_sim + n) 0 0 0) mem₀ pos) := by
    have h := addIntoReg_runsWithin (regNe12 hInj 1 4) (regNe12 hInj 1 11) (regNe12 hInj 4 11)
      (mkBank12 reg regs (2 * T_sim) 0 0 0) mem₀ pos
    rw [mkBank12_in hInj _ _ _ _ _ 1 (by decide), h1, mkBank12_get4 hInj,
        mkBank12_z hInj hZero _ _ _ _ 11 (by decide), mkBank12_set4 hInj,
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 11 (by decide)] at h
    refine h.monoTo (100 * (K + 4) * P ^ 2) ?_
    have hle : (n + 2 * T_sim + 0 + 2) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs4 : (incConst (reg 4) 2).RunsWithin (100 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank12 reg regs (2 * T_sim + n) 0 0 0) mem₀ pos) (-1)
      (rmTape (mkBank12 reg regs (2 * T_sim + n + 2) 0 0 0) mem₀ pos) := by
    have h := incConst_runsWithin (reg 4) 2 (mkBank12 reg regs (2 * T_sim + n) 0 0 0) mem₀ pos
    rw [mkBank12_get4 hInj, mkBank12_set4 hInj] at h
    refine h.monoTo (100 * (K + 4) * P ^ 2) ?_
    have hle : 2 * T_sim + n + 2 + 1 ≤ P ^ 2 := le_trans (by dsimp only [P]; omega) hP12
    have h18 : 6 * (K + 4) * (2 + 1) * (2 * T_sim + n + 2 + 1) =
        18 * (K + 4) * (2 * T_sim + n + 2 + 1) := by ring
    rw [h18]
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  let mm1 := clearSliceMem mem₀ simOff (2 * T_sim + n + 2)
  have hs5 : (clearMemSliceSubTM (reg 2) (reg 4) (reg 8) (reg 9) (reg 11)).RunsWithin
      (300 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank12 reg regs (2 * T_sim + n + 2) 0 0 0) mem₀ pos) (-1)
      (rmTape (mkBank12 reg regs (2 * T_sim + n + 2) 0 0 0) mm1 pos) := by
    have h := clearMemSliceSubTM_runsWithin
      (regNe12 hInj 2 8) (regNe12 hInj 2 11)
      (regNe12 hInj 4 8) (regNe12 hInj 4 9) (regNe12 hInj 4 11)
      (regNe12 hInj 8 9) (regNe12 hInj 8 11) (regNe12 hInj 9 11)
      (mkBank12 reg regs (2 * T_sim + n + 2) 0 0 0) mem₀ pos
    rw [mkBank12_in hInj _ _ _ _ _ 2 (by decide), h2, mkBank12_get4 hInj,
        mkBank12_z hInj hZero _ _ _ _ 8 (by decide),
        mkBank12_z hInj hZero _ _ _ _ 9 (by decide),
        mkBank12_z hInj hZero _ _ _ _ 11 (by decide),
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 8 (by decide),
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 9 (by decide),
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 11 (by decide)] at h
    refine h.monoTo (300 * (K + 4) * P ^ 2) ?_
    have hle : (simOff + (2 * T_sim + n + 2) + 0 + 0 + 0 + 4) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs6 : (clearReg (reg 4)).RunsWithin (100 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank12 reg regs (2 * T_sim + n + 2) 0 0 0) mm1 pos) (-1)
      (rmTape (mkBank12 reg regs 0 0 0 0) mm1 pos) := by
    have h := clearReg_runsWithin (reg 4) (mkBank12 reg regs (2 * T_sim + n + 2) 0 0 0) mm1 pos
    rw [mkBank12_get4 hInj, mkBank12_set4 hInj] at h
    refine h.monoTo (100 * (K + 4) * P ^ 2) ?_
    have hle : (2 * T_sim + n + 2 + 1) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs7 : (addReg (reg 2) (reg 3) (reg 5) (reg 11)).RunsWithin (400 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank12 reg regs 0 0 0 0) mm1 pos) (-1)
      (rmTape (mkBank12 reg regs 0 (simOff + T_sim) 0 0) mm1 pos) := by
    have h := addReg_runsWithin
      (regNe12 hInj 2 5) (regNe12 hInj 2 11) (regNe12 hInj 3 5) (regNe12 hInj 3 11)
      (regNe12 hInj 5 11) (mkBank12 reg regs 0 0 0 0) mm1 pos
    rw [mkBank12_in hInj _ _ _ _ _ 2 (by decide), h2,
        mkBank12_in hInj _ _ _ _ _ 3 (by decide), h3,
        mkBank12_get5 hInj, mkBank12_z hInj hZero _ _ _ _ 11 (by decide),
        mkBank12_set5 hInj, mkBank12_noop_ge8 hInj hZero _ _ _ _ 11 (by decide)] at h
    refine h.monoTo (400 * (K + 4) * P ^ 2) ?_
    have hle : (simOff + T_sim + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs8 : (copyMemSliceSubTM (reg 0) (reg 5) (reg 1)
      (reg 8) (reg 9) (reg 10) (reg 11)).RunsWithin (400 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank12 reg regs 0 (simOff + T_sim) 0 0) mm1 pos) (-1)
      (rmTape (mkBank12 reg regs 0 (simOff + T_sim) 0 0)
        (simMemAt M x mem₀ simOff T_sim 0) pos) := by
    have h := copyMemSliceSubTM_runsWithin
      (regNe12 hInj 0 8) (regNe12 hInj 0 11)
      (regNe12 hInj 5 8) (regNe12 hInj 5 9) (regNe12 hInj 5 11)
      (regNe12 hInj 1 8) (regNe12 hInj 1 9) (regNe12 hInj 1 10) (regNe12 hInj 1 11)
      (regNe12 hInj 8 9) (regNe12 hInj 8 10) (regNe12 hInj 8 11)
      (regNe12 hInj 9 10) (regNe12 hInj 9 11) (regNe12 hInj 10 11)
      (mkBank12 reg regs 0 (simOff + T_sim) 0 0) mm1 pos
      (by
        rw [mkBank12_in hInj _ _ _ _ _ 0 (by decide), h0,
            mkBank12_in hInj _ _ _ _ _ 1 (by decide), h1, mkBank12_get5 hInj]
        rcases hDisj with hd | hd <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    rw [mkBank12_in hInj _ _ _ _ _ 0 (by decide), h0,
        mkBank12_in hInj _ _ _ _ _ 1 (by decide), h1,
        mkBank12_get5 hInj,
        mkBank12_z hInj hZero _ _ _ _ 8 (by decide),
        mkBank12_z hInj hZero _ _ _ _ 9 (by decide),
        mkBank12_z hInj hZero _ _ _ _ 10 (by decide),
        mkBank12_z hInj hZero _ _ _ _ 11 (by decide),
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 8 (by decide),
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 9 (by decide),
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 10 (by decide),
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 11 (by decide)] at h
    have hmem0 : memCopySlice mm1 inOff (simOff + T_sim) n =
        simMemAt M x mem₀ simOff T_sim 0 :=
      simInitMem_eq_simMemAt_zero M x mem₀ inOff simOff T_sim hDisj hIn
    rw [hmem0] at h
    refine h.monoTo (400 * (K + 4) * P ^ 2) ?_
    have hle : (inOff + (simOff + T_sim) + n + 0 + 0 + 0 + 0 + 4) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs9 : (setConst (reg 6) M.startState.val).RunsWithin (100 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank12 reg regs 0 (simOff + T_sim) 0 0)
        (simMemAt M x mem₀ simOff T_sim 0) pos) (-1)
      (rmTape (mkBank12 reg regs 0 (simOff + T_sim) M.startState.val 0)
        (simMemAt M x mem₀ simOff T_sim 0) pos) := by
    have h := setConst_runsWithin (reg 6) M.startState.val
      (mkBank12 reg regs 0 (simOff + T_sim) 0 0) (simMemAt M x mem₀ simOff T_sim 0) pos
    rw [mkBank12_get6 hInj, mkBank12_set6 hInj] at h
    refine h.monoTo (100 * (K + 4) * P ^ 2) ?_
    have hA : (0 + 1) ^ 2 + (M.startState.val + 1) ^ 2 ≤ 2 * P ^ 2 := by
      have hst := M.startState.isLt
      have h1 : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP1
      have h2 : (M.startState.val + 1) ^ 2 ≤ P ^ 2 :=
        Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
      omega
    have hm := Nat.mul_le_mul_left (6 * (K + 4)) hA
    have hR : 6 * (K + 4) * (2 * P ^ 2) = 12 * (K + 4) * P ^ 2 := by
      generalize P ^ 2 = Q; ring
    exact le_trans hm (by rw [hR]; exact Nat.mul_le_mul_right _ (by omega))
  have hs10 : (copyReg (reg 3) (reg 7) (reg 11)).RunsWithin (100 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank12 reg regs 0 (simOff + T_sim) M.startState.val 0)
        (simMemAt M x mem₀ simOff T_sim 0) pos) (-1)
      (rmTape (mkBank12 reg regs 0 (simOff + T_sim) M.startState.val T_sim)
        (simMemAt M x mem₀ simOff T_sim 0) pos) := by
    have h := copyReg_runsWithin (regNe12 hInj 3 7) (regNe12 hInj 3 11) (regNe12 hInj 7 11)
      (mkBank12 reg regs 0 (simOff + T_sim) M.startState.val 0)
      (simMemAt M x mem₀ simOff T_sim 0) pos
    rw [mkBank12_in hInj _ _ _ _ _ 3 (by decide), h3, mkBank12_get7 hInj,
        mkBank12_z hInj hZero _ _ _ _ 11 (by decide), mkBank12_set7 hInj,
        mkBank12_noop_ge8 hInj hZero _ _ _ _ 11 (by decide)] at h
    refine h.monoTo (100 * (K + 4) * P ^ 2) ?_
    have hle : (T_sim + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  refine (SubTM.seq_runsWithin hs1 (SubTM.seq_runsWithin hs2 (SubTM.seq_runsWithin hs3
    (SubTM.seq_runsWithin hs4 (SubTM.seq_runsWithin hs5 (SubTM.seq_runsWithin hs6
    (SubTM.seq_runsWithin hs7 (SubTM.seq_runsWithin hs8
    (SubTM.seq_runsWithin hs9 hs10))))))))).monoTo (3000 * (K + 4) * P ^ 2) ?_
  generalize (K + 4) * P ^ 2 = Z
  have h100 : ∀ c : ℕ, c * (K + 4) * P ^ 2 = c * ((K + 4) * P ^ 2) := fun c => by ring
  simp only [h100]
  omega

attribute [irreducible] simFixedSetup simFixedDispatch

/-- Composable `TestTM` simulating a fixed `M : DetTM` for `T_sim = regs (reg 3)` steps on
`inLen = regs (reg 1)` bits at `mem[regs (reg 0) ..]` using simulated tape workspace
`mem[regs (reg 2) .. regs (reg 2) + 2 * T_sim + inLen + 1]` (`reg 4..11` zeroed on exit!). -/
def simFixedDetTMTestTM (M : DetTM) {K : ℕ} (reg : Fin 12 → Fin K) : TestTM :=
  ((simFixedSetup M reg).seq
    (SubTM.whileLoop (primDecTest (reg 7))
      (simFixedDispatch M reg M.numStates le_rfl))).seqTest
    ((testRegEqConst (reg 6) M.acceptState.val (reg 8) (reg 9) (reg 10) (reg 11)).cleanup
      ((clearReg (reg 5)).seq (clearReg (reg 6))))

theorem simFixedDetTMTestTM_runsWithin (M : DetTM) {K : ℕ} {reg : Fin 12 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mem₀ : ℕ → Bool) (pos : ℕ → Bool)
    (inOff n simOff T_sim : ℕ)
    (h0 : regs (reg 0) = inOff) (h1 : regs (reg 1) = n)
    (h2 : regs (reg 2) = simOff) (h3 : regs (reg 3) = T_sim)
    (hZero : ∀ i : Fin 12, 4 ≤ i.val → regs (reg i) = 0)
    (hDisj : inOff + n ≤ simOff ∨ simOff + (2 * T_sim + n + 2) ≤ inOff)
    (x : Bits n) (hIn : ∀ i : Fin n, mem₀ (inOff + i.val) = x i) :
    (simFixedDetTMTestTM M reg).RunsWithin
      (5000 * (K + 4) * (M.numStates + 2) *
        (inOff + n + simOff + 2 * T_sim + 2 * M.numStates + 10) ^ 3)
      (-1) (rmTape regs mem₀ pos) (M.decides T_sim x) (-1)
      (rmTape regs (simMemAt M x mem₀ simOff T_sim T_sim) pos) := by
  let Q := inOff + n + simOff + 2 * T_sim + 2 * M.numStates + 10
  let P := simOff + 2 * T_sim + 2 * M.numStates + 8
  have hQ1 : 1 ≤ Q := by dsimp only [Q]; omega
  have hQ12 : Q ≤ Q ^ 2 := by
    have : Q * 1 ≤ Q * Q := Nat.mul_le_mul_left Q hQ1
    have hp : Q * Q = Q ^ 2 := by generalize Q = X; ring
    omega
  have hQ23 : Q ^ 2 ≤ Q ^ 3 := by
    have : Q ^ 2 * 1 ≤ Q ^ 2 * Q := Nat.mul_le_mul_left (Q ^ 2) hQ1
    have hp : Q ^ 2 * Q = Q ^ 3 := by generalize Q = X; ring
    omega
  have hPQ : P ≤ Q := by dsimp only [P, Q]; omega
  have hsetup : (simFixedSetup M reg).RunsWithin (3000 * (K + 4) * Q ^ 2)
      (-1) (rmTape regs mem₀ pos) (-1)
      (rmTape (mkBank12 reg regs 0 (simOff + T_sim) M.startState.val T_sim)
        (simMemAt M x mem₀ simOff T_sim 0) pos) :=
    (simFixedSetup_runsWithin M hInj regs mem₀ pos inOff n simOff T_sim
      h0 h1 h2 h3 hZero hDisj x hIn).monoTo (3000 * (K + 4) * Q ^ 2)
      (Nat.mul_le_mul_left (3000 * (K + 4))
        (Nat.pow_le_pow_left (by dsimp only [Q]; omega) 2))
  have hloop : ∀ (rem : ℕ), rem ≤ T_sim →
      let t := T_sim - rem
      let cfg := M.run t (M.initConfig x)
      let cfgF := M.run T_sim (M.initConfig x)
      (SubTM.whileLoop (primDecTest (reg 7))
        (simFixedDispatch M reg M.numStates le_rfl)).RunsWithin
        (600 * (K + 4) * (M.numStates + 1) * (rem + 1) * Q ^ 2)
        (-1)
        (rmTape (mkBank12 reg regs 0 (simOff + ((T_sim : ℤ) + cfg.head).toNat) cfg.state.val rem)
          (simMemAt M x mem₀ simOff T_sim t) pos)
        (-1)
        (rmTape (mkBank12 reg regs 0 (simOff + ((T_sim : ℤ) + cfgF.head).toNat) cfgF.state.val 0)
          (simMemAt M x mem₀ simOff T_sim T_sim) pos) := by
    intro rem
    induction rem with
    | zero =>
      intro _; dsimp only; simp only [Nat.sub_zero]
      let cfgF := M.run T_sim (M.initConfig x)
      have hd := primDecTest_runsWithin_zero (reg 7)
        (mkBank12 reg regs 0 (simOff + ((T_sim : ℤ) + cfgF.head).toNat) cfgF.state.val 0)
        (simMemAt M x mem₀ simOff T_sim T_sim) pos (mkBank12_get7 hInj _ _ _ _ _)
      refine (SubTM.whileLoop_runsWithin_false
        (Body := simFixedDispatch M reg M.numStates le_rfl) hd).monoTo
        (600 * (K + 4) * (M.numStates + 1) * (0 + 1) * Q ^ 2) ?_
      have h1 : 1 ≤ (M.numStates + 1) * (0 + 1) * Q ^ 2 := by
        have hq : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q hQ1
        have hm : 1 ≤ (M.numStates + 1) * 1 := by omega
        have := Nat.mul_le_mul hm hq
        simpa using this
      calc 6 * (K + 4) ≤ 600 * (K + 4) * 1 := by omega
        _ ≤ 600 * (K + 4) * ((M.numStates + 1) * (0 + 1) * Q ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 600 * (K + 4) * (M.numStates + 1) * (0 + 1) * Q ^ 2 := by
            generalize Q ^ 2 = Z; ring
    | succ rem ih =>
      intro hrem_le
      let t := T_sim - (rem + 1)
      have ht_lt : t < T_sim := by dsimp only [t]; omega
      have ht_succ : T_sim - rem = t + 1 := by dsimp only [t]; omega
      let cfg := M.run t (M.initConfig x)
      have hd := primDecTest_runsWithin_pos (reg 7)
        (mkBank12 reg regs 0 (simOff + ((T_sim : ℤ) + cfg.head).toNat) cfg.state.val (rem + 1))
        (simMemAt M x mem₀ simOff T_sim t) pos
        (by rw [mkBank12_get7 hInj]; omega)
      rw [mkBank12_get7 hInj, Nat.add_sub_cancel, mkBank12_set7 hInj] at hd
      have hd' := hd.monoTo (10 * (K + 4) * (M.numStates + 1) * Q ^ 2) (by
        have h1 : rem + 1 + 1 ≤ Q ^ 2 := le_trans (by dsimp only [Q]; omega) hQ12
        have h2 : Q ^ 2 ≤ (M.numStates + 1) * Q ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
        exact le_trans (Nat.mul_le_mul_left (6 * (K + 4)) (le_trans h1 h2))
          (by
            have : 6 * (K + 4) * ((M.numStates + 1) * Q ^ 2) =
                6 * (K + 4) * (M.numStates + 1) * Q ^ 2 := by generalize Q ^ 2 = Z; ring
            rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
      have hbody := (simFixedDispatch_runsWithin M hInj regs mem₀ pos hZero x simOff T_sim t rem
        ht_lt M.numStates le_rfl cfg.state.isLt).monoTo
        (500 * (K + 4) * (M.numStates + 1) * Q ^ 2) (by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPQ 2))
      have hrec := ih (by omega)
      dsimp only at hrec; rw [ht_succ] at hrec
      refine (SubTM.whileLoop_runsWithin_step hd' hbody hrec).monoTo
        (600 * (K + 4) * (M.numStates + 1) * (rem + 1 + 1) * Q ^ 2) ?_
      have hdist : 600 * (K + 4) * (M.numStates + 1) * (rem + 1 + 1) * Q ^ 2 =
          600 * (K + 4) * (M.numStates + 1) * Q ^ 2 +
            600 * (K + 4) * (M.numStates + 1) * (rem + 1) * Q ^ 2 := by
        generalize Q ^ 2 = Z; ring
      have hstep : 10 * (K + 4) * (M.numStates + 1) * Q ^ 2 +
          500 * (K + 4) * (M.numStates + 1) * Q ^ 2 ≤
          600 * (K + 4) * (M.numStates + 1) * Q ^ 2 := by
        have : 10 * (K + 4) * (M.numStates + 1) * Q ^ 2 +
            500 * (K + 4) * (M.numStates + 1) * Q ^ 2 =
            510 * (K + 4) * (M.numStates + 1) * Q ^ 2 := by generalize Q ^ 2 = Z; ring
        rw [this]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      omega
  have hl_all := hloop T_sim le_rfl
  dsimp only at hl_all
  have hhead0 : simOff + ((T_sim : ℤ) + (M.run (T_sim - T_sim) (M.initConfig x)).head).toNat =
      simOff + T_sim := by
    rw [Nat.sub_self]; dsimp only [DetTM.run, DetTM.initConfig]; omega
  have hst0 : (M.run (T_sim - T_sim) (M.initConfig x)).state.val = M.startState.val := by
    rw [Nat.sub_self]; rfl
  rw [hhead0, hst0, Nat.sub_self] at hl_all
  let cfgF := M.run T_sim (M.initConfig x)
  let mmF := simMemAt M x mem₀ simOff T_sim T_sim
  let hIdxF := simOff + ((T_sim : ℤ) + cfgF.head).toNat
  have hl_all' := hl_all.monoTo (600 * (K + 4) * (M.numStates + 2) * Q ^ 3) (by
    have h1 : (M.numStates + 1) * (T_sim + 1) ≤ (M.numStates + 2) * Q :=
      Nat.mul_le_mul (by omega) (by dsimp only [Q]; omega)
    have h2 := Nat.mul_le_mul_right (Q ^ 2) (Nat.mul_le_mul_left (600 * (K + 4)) h1)
    have hL : 600 * (K + 4) * ((M.numStates + 1) * (T_sim + 1)) * Q ^ 2 =
        600 * (K + 4) * (M.numStates + 1) * (T_sim + 1) * Q ^ 2 := by
      generalize Q ^ 2 = Z; ring
    have hR : 600 * (K + 4) * ((M.numStates + 2) * Q) * Q ^ 2 =
        600 * (K + 4) * (M.numStates + 2) * Q ^ 3 := by
      generalize Q = X; ring
    omega)
  have htest := testRegEqConst_runsWithin
    (regNe12 hInj 6 8) (regNe12 hInj 6 9) (regNe12 hInj 6 10) (regNe12 hInj 6 11)
    (regNe12 hInj 8 9) (regNe12 hInj 8 10) (regNe12 hInj 8 11)
    (regNe12 hInj 9 10) (regNe12 hInj 9 11) (regNe12 hInj 10 11)
    M.acceptState.val (mkBank12 reg regs 0 hIdxF cfgF.state.val 0) mmF pos
  simp only [mkBank12_get6 hInj,
      mkBank12_z hInj hZero _ _ _ _ 8 (by decide),
      mkBank12_z hInj hZero _ _ _ _ 9 (by decide),
      mkBank12_z hInj hZero _ _ _ _ 10 (by decide),
      mkBank12_z hInj hZero _ _ _ _ 11 (by decide),
      mkBank12_noop_ge8 hInj hZero _ _ _ _ 8 (by decide),
      mkBank12_noop_ge8 hInj hZero _ _ _ _ 9 (by decide),
      mkBank12_noop_ge8 hInj hZero _ _ _ _ 10 (by decide),
      mkBank12_noop_ge8 hInj hZero _ _ _ _ 11 (by decide)] at htest
  have hdec_eq : decide (cfgF.state.val = M.acceptState.val) = M.decides T_sim x := by
    unfold DetTM.decides; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Fin.ext_iff]; rfl
  rw [hdec_eq] at htest
  have htest' := htest.monoTo (400 * (K + 4) * Q ^ 2) (by
    have h1 : (cfgF.state.val + M.acceptState.val + 0 + 0 + 0 + 0 + 4) ^ 2 ≤ Q ^ 2 :=
      Nat.pow_le_pow_left (by
        have := cfgF.state.isLt; have := M.acceptState.isLt; dsimp only [Q]; omega) 2
    exact Nat.mul_le_mul_left (400 * (K + 4)) h1)
  have hc5 := clearReg_runsWithin (reg 5) (mkBank12 reg regs 0 hIdxF cfgF.state.val 0) mmF pos
  rw [mkBank12_get5 hInj, mkBank12_set5 hInj] at hc5
  have hc5' := hc5.monoTo (100 * (K + 4) * Q ^ 2) (by
    have hhb : hIdxF ≤ simOff + 2 * T_sim := simHeadIdx_le M x simOff T_sim T_sim le_rfl
    have h1 : (hIdxF + 1) ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left (by dsimp only [Q]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_right _ (by omega)))
  have hc6 := clearReg_runsWithin (reg 6) (mkBank12 reg regs 0 0 cfgF.state.val 0) mmF pos
  rw [mkBank12_get6 hInj, mkBank12_set6 hInj, mkBank12_zero regs hZero] at hc6
  have hc6' := hc6.monoTo (100 * (K + 4) * Q ^ 2) (by
    have h1 : (cfgF.state.val + 1) ^ 2 ≤ Q ^ 2 :=
      Nat.pow_le_pow_left (by have := cfgF.state.isLt; dsimp only [Q]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_right _ (by omega)))
  have hfin := TestTM.cleanup_runsWithin htest' (SubTM.seq_runsWithin hc5' hc6')
  refine (SubTM.seqTest_runsWithin (SubTM.seq_runsWithin hsetup hl_all') hfin).monoTo
    (5000 * (K + 4) * (M.numStates + 2) * Q ^ 3) ?_
  have h3600 : 3600 * (K + 4) * Q ^ 2 ≤ 3600 * (K + 4) * (M.numStates + 2) * Q ^ 3 := by
    have h1 : Q ^ 2 ≤ (M.numStates + 2) * Q ^ 3 :=
      le_trans hQ23 (Nat.le_mul_of_pos_left _ (by omega))
    have hm := Nat.mul_le_mul_left (3600 * (K + 4)) h1
    have hR : 3600 * (K + 4) * ((M.numStates + 2) * Q ^ 3) =
        3600 * (K + 4) * (M.numStates + 2) * Q ^ 3 := by generalize Q ^ 3 = Z; ring
    omega
  have hsum : (3000 * (K + 4) * Q ^ 2 + 600 * (K + 4) * (M.numStates + 2) * Q ^ 3) +
      (400 * (K + 4) * Q ^ 2 + (100 * (K + 4) * Q ^ 2 + 100 * (K + 4) * Q ^ 2)) =
      3600 * (K + 4) * Q ^ 2 + 600 * (K + 4) * (M.numStates + 2) * Q ^ 3 := by
    generalize Q ^ 2 = Z2; generalize Q ^ 3 = Z3; ring
  have h4200 : 3600 * (K + 4) * (M.numStates + 2) * Q ^ 3 +
      600 * (K + 4) * (M.numStates + 2) * Q ^ 3 ≤
      5000 * (K + 4) * (M.numStates + 2) * Q ^ 3 := by
    have : 3600 * (K + 4) * (M.numStates + 2) * Q ^ 3 +
        600 * (K + 4) * (M.numStates + 2) * Q ^ 3 =
        4200 * (K + 4) * (M.numStates + 2) * Q ^ 3 := by generalize Q ^ 3 = Z3; ring
    rw [this]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  omega

attribute [irreducible] simFixedDetTMTestTM

/-! #### Table-Decoded Universal `DetTM` Simulator (`decodedDetTM` & `simDecodedDetTMTestTM`) -/

/-- Decode a one-hot `Q`-bit next-state field `mem[entryOff .. entryOff + Q - 1]` by returning the
highest index `u < Q` with `mem (entryOff + u) = true` (defaulting to `0`). -/
def decodedNextState (mem : ℕ → Bool) (entryOff : ℕ) : ℕ → ℕ
  | 0 => 0
  | u + 1 => if mem (entryOff + u) then u else decodedNextState mem entryOff u

theorem decodedNextState_lt (mem : ℕ → Bool) (entryOff Q : ℕ) (hQ : 0 < Q) :
    ∀ u ≤ Q, decodedNextState mem entryOff u < Q
  | 0, _ => hQ
  | u + 1, hu => by
      dsimp only [decodedNextState]
      split_ifs
      · omega
      · exact decodedNextState_lt mem entryOff Q hQ u (by omega)

theorem decodedNextState_oneHot (mem : ℕ → Bool) (entryOff target : ℕ) :
    ∀ (u : ℕ), target < u →
      (∀ i < u, mem (entryOff + i) = decide (i = target)) →
      decodedNextState mem entryOff u = target
  | 0, hlt, _ => by omega
  | u + 1, hlt, hbits => by
      dsimp only [decodedNextState]
      rw [hbits u (by omega)]
      by_cases hut : u = target
      · simp [hut]
      · simp only [hut, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact decodedNextState_oneHot mem entryOff target u (by omega)
          (fun i hi => hbits i (by omega))

/-- Total `DetTM` decoded from `mem[tabOff .. tabOff + 2 * Q * (Q + 3) - 1]` for any `0 < Q`. -/
def decodedDetTM (Q : ℕ) (hQ : 0 < Q) (qStart qAcc : ℕ)
    (mem : ℕ → Bool) (tabOff : ℕ) : DetTM where
  numStates := Q
  hStates := hQ
  startState := ⟨if qStart < Q then qStart else 0, by split_ifs with h <;> [exact h; exact hQ]⟩
  acceptState := ⟨if qAcc < Q then qAcc else 0, by split_ifs with h <;> [exact h; exact hQ]⟩
  delta := fun q b =>
    let e := 2 * q.val + (if b then 1 else 0)
    let entryOff := tabOff + e * (Q + 3)
    let q' := decodedNextState mem entryOff Q
    let wBit := mem (entryOff + Q)
    let mv : ℤ := if mem (entryOff + Q + 1) then 1 else if mem (entryOff + Q + 2) then -1 else 0
    (⟨q', decodedNextState_lt mem entryOff Q hQ Q le_rfl⟩, wBit, mv)
  move_bound := fun _ _ => by dsimp only; split_ifs <;> omega

theorem decodedDetTM_congr (Q : ℕ) (hQ : 0 < Q) (qStart qAcc : ℕ)
    (mem₁ mem₂ : ℕ → Bool) (tabOff : ℕ)
    (hEq : ∀ i < 2 * Q * (Q + 3), mem₁ (tabOff + i) = mem₂ (tabOff + i)) :
    decodedDetTM Q hQ qStart qAcc mem₁ tabOff = decodedDetTM Q hQ qStart qAcc mem₂ tabOff := by
  have hnext : ∀ (e : ℕ), e < 2 * Q → ∀ u ≤ Q,
      decodedNextState mem₁ (tabOff + e * (Q + 3)) u =
        decodedNextState mem₂ (tabOff + e * (Q + 3)) u := by
    intro e he u
    induction u with
    | zero => intro _; rfl
    | succ u ih =>
      intro hu
      dsimp only [decodedNextState]
      have hbit : mem₁ (tabOff + e * (Q + 3) + u) = mem₂ (tabOff + e * (Q + 3) + u) := by
        have hlt : e * (Q + 3) + u < 2 * Q * (Q + 3) := by
          have : (e + 1) * (Q + 3) ≤ (2 * Q) * (Q + 3) := Nat.mul_le_mul_right _ he
          have hm : (e + 1) * (Q + 3) = e * (Q + 3) + Q + 3 := by ring
          omega
        simpa [Nat.add_assoc] using hEq (e * (Q + 3) + u) hlt
      rw [hbit, ih (by omega)]
  unfold decodedDetTM
  congr 1; funext q b
  let e := 2 * q.val + (if b then 1 else 0)
  have he : e < 2 * Q := by dsimp only [e]; split_ifs <;> omega
  have hlt_d : ∀ d < 3, e * (Q + 3) + (Q + d) < 2 * Q * (Q + 3) := by
    intro d hd
    have : (e + 1) * (Q + 3) ≤ (2 * Q) * (Q + 3) := Nat.mul_le_mul_right _ he
    have hm : (e + 1) * (Q + 3) = e * (Q + 3) + Q + 3 := by ring
    omega
  have hw0 : mem₁ (tabOff + e * (Q + 3) + Q) = mem₂ (tabOff + e * (Q + 3) + Q) := by
    simpa [Nat.add_assoc] using hEq (e * (Q + 3) + (Q + 0)) (hlt_d 0 (by omega))
  have hw1 : mem₁ (tabOff + e * (Q + 3) + Q + 1) = mem₂ (tabOff + e * (Q + 3) + Q + 1) := by
    simpa [Nat.add_assoc] using hEq (e * (Q + 3) + (Q + 1)) (hlt_d 1 (by omega))
  have hw2 : mem₁ (tabOff + e * (Q + 3) + Q + 2) = mem₂ (tabOff + e * (Q + 3) + Q + 2) := by
    simpa [Nat.add_assoc] using hEq (e * (Q + 3) + (Q + 2)) (hlt_d 2 (by omega))
  exact tm_tr_eq (Fin.ext (hnext e he Q le_rfl)) hw0 (by rw [hw1, hw2])

/-- Canonical `2 * M.numStates * (M.numStates + 3)`-bit transition-table encoding of `M : DetTM`. -/
def encodeDetTMTableBit (M : DetTM) (i : ℕ) : Bool :=
  let Q := M.numStates
  let e := i / (Q + 3)
  let r := i % (Q + 3)
  if hq : e / 2 < Q then
    let tr := M.delta ⟨e / 2, hq⟩ (decide (e % 2 = 1))
    if r < Q then decide (r = tr.1.val)
    else if r = Q then tr.2.1
    else if r = Q + 1 then decide (tr.2.2 = 1)
    else decide (tr.2.2 = -1)
  else false

theorem decodedDetTM_eq_of_encode (M : DetTM) (mem : ℕ → Bool) (tabOff : ℕ)
    (hTab : ∀ i < 2 * M.numStates * (M.numStates + 3),
      mem (tabOff + i) = encodeDetTMTableBit M i) :
    decodedDetTM M.numStates M.hStates M.startState.val M.acceptState.val mem tabOff = M := by
  cases M with
  | mk Q hQ startSt accSt deltaFn mvBound =>
    unfold decodedDetTM
    dsimp only at hTab ⊢
    have hst : (⟨if startSt.val < Q then startSt.val else 0,
        by split_ifs with h <;> [exact h; exact hQ]⟩ : Fin Q) = startSt :=
      Fin.ext (by dsimp only; rw [ite_eq_left startSt.isLt])
    have hacc : (⟨if accSt.val < Q then accSt.val else 0,
        by split_ifs with h <;> [exact h; exact hQ]⟩ : Fin Q) = accSt :=
      Fin.ext (by dsimp only; rw [ite_eq_left accSt.isLt])
    have hdel : (fun (q : Fin Q) (b : Bool) =>
        let e := 2 * q.val + (if b then 1 else 0)
        let entryOff := tabOff + e * (Q + 3)
        let q' := decodedNextState mem entryOff Q
        let wBit := mem (entryOff + Q)
        let mv : ℤ := if mem (entryOff + Q + 1) then 1 else if mem (entryOff + Q + 2) then -1 else 0
        ((⟨q', decodedNextState_lt mem entryOff Q hQ Q le_rfl⟩ : Fin Q), wBit, mv)) = deltaFn := by
      funext q b
      let e := 2 * q.val + (if b then 1 else 0)
      have he : e < 2 * Q := by dsimp only [e]; split_ifs <;> omega
      have he_div : e / 2 = q.val := by dsimp only [e]; split_ifs <;> omega
      have he_mod : decide (e % 2 = 1) = b := by
        dsimp only [e]; cases b <;> simp
      have hread : ∀ r < Q + 3,
          mem (tabOff + e * (Q + 3) + r) =
            let tr := deltaFn q b
            if r < Q then decide (r = tr.1.val)
            else if r = Q then tr.2.1
            else if r = Q + 1 then decide (tr.2.2 = 1)
            else decide (tr.2.2 = -1) := by
        intro r hr
        have hlt : e * (Q + 3) + r < 2 * Q * (Q + 3) := by
          have : (e + 1) * (Q + 3) ≤ (2 * Q) * (Q + 3) := Nat.mul_le_mul_right _ he
          have hm : (e + 1) * (Q + 3) = e * (Q + 3) + Q + 3 := by ring
          omega
        have h1 := hTab (e * (Q + 3) + r) hlt
        rw [← Nat.add_assoc] at h1
        rw [h1]; unfold encodeDetTMTableBit; dsimp only
        have hdiv : (e * (Q + 3) + r) / (Q + 3) = e := by
          rw [mul_comm e (Q + 3), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
        have hmod : (e * (Q + 3) + r) % (Q + 3) = r := by
          rw [mul_comm e (Q + 3), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        rw [hdiv, hmod]
        have hq_lt : e / 2 < Q := by rw [he_div]; exact q.isLt
        rw [dite_eq_left hq_lt]
        have hq_fin : (⟨e / 2, hq_lt⟩ : Fin Q) = q := Fin.ext he_div
        rw [hq_fin, he_mod]
      have hqn : decodedNextState mem (tabOff + e * (Q + 3)) Q = (deltaFn q b).1.val := by
        refine decodedNextState_oneHot mem (tabOff + e * (Q + 3)) (deltaFn q b).1.val Q
          (deltaFn q b).1.isLt (fun u hu => ?_)
        rw [hread u (by omega)]; simp [hu]
      have hw : mem (tabOff + e * (Q + 3) + Q) = (deltaFn q b).2.1 := by
        have h := hread Q (by omega)
        simp at h; exact h
      have hmv1 : mem (tabOff + e * (Q + 3) + Q + 1) = decide ((deltaFn q b).2.2 = 1) := by
        have h := hread (Q + 1) (by omega)
        have hnot1 : ¬ (Q + 1 < Q) := by omega
        have hne1 : Q + 1 ≠ Q := by omega
        simpa [Nat.add_assoc, hnot1, hne1] using h
      have hmv2 : mem (tabOff + e * (Q + 3) + Q + 2) = decide ((deltaFn q b).2.2 = -1) := by
        have h := hread (Q + 2) (by omega)
        have hnot1 : ¬ (Q + 2 < Q) := by omega
        have hne1 : Q + 2 ≠ Q := by omega
        have hne2 : Q + 2 ≠ Q + 1 := by omega
        simpa [Nat.add_assoc, hnot1, hne1, hne2] using h
      have hmb := mvBound q b
      refine tm_tr_eq (Fin.ext hqn) hw ?_
      rw [hmv1, hmv2]
      by_cases h1 : (deltaFn q b).2.2 = 1
      · simp [h1]
      · by_cases h2 : (deltaFn q b).2.2 = -1
        · simp [h2]
        · have h0 : (deltaFn q b).2.2 = 0 := by omega
          simp [h0]
    subst hdel
    congr 1

/-- 18-register bank helper for `simDecodedDetTMTestTM` (`reg 0..7` preserved inputs,
`reg 8..13` active state, `reg 14..17` scratch). -/
def mkBank18 {K : ℕ} (reg : Fin 18 → Fin K) (regs₀ : Fin K → ℕ)
    (v8 v9 v10 v11 v12 v13 : ℕ) : Fin K → ℕ :=
  updateReg (updateReg (updateReg (updateReg (updateReg (updateReg regs₀
    (reg 8) v8) (reg 9) v9) (reg 10) v10) (reg 11) v11) (reg 12) v12) (reg 13) v13

private theorem mkBank18_zero {K : ℕ} {reg : Fin 18 → Fin K} (regs₀ : Fin K → ℕ)
    (hZero : ∀ i : Fin 18, 8 ≤ i.val → regs₀ (reg i) = 0) :
    mkBank18 reg regs₀ 0 0 0 0 0 0 = regs₀ := by
  unfold mkBank18
  rw [updateReg_eq_self_of_eq (hZero 8 (by decide)),
      updateReg_eq_self_of_eq (hZero 9 (by decide)),
      updateReg_eq_self_of_eq (hZero 10 (by decide)),
      updateReg_eq_self_of_eq (hZero 11 (by decide)),
      updateReg_eq_self_of_eq (hZero 12 (by decide)),
      updateReg_eq_self_of_eq (hZero 13 (by decide))]

private theorem mkBank18_in {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 : ℕ) (i : Fin 18) (hi : i.val < 8) :
    mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13 (reg i) = regs₀ (reg i) := by
  have hne : ∀ (j : Fin 18), 8 ≤ j.val → reg i ≠ reg j :=
    fun j hj h => absurd (hInj h) (by omega)
  unfold mkBank18
  simp only [updateReg, hne 13 (by decide), hne 12 (by decide), hne 11 (by decide),
    hne 10 (by decide), hne 9 (by decide), hne 8 (by decide), ↓reduceIte]

private theorem mkBank18_z {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    {regs₀ : Fin K → ℕ} (hZero : ∀ i : Fin 18, 8 ≤ i.val → regs₀ (reg i) = 0)
    (v8 v9 v10 v11 v12 v13 : ℕ) (i : Fin 18) (hi : 14 ≤ i.val) :
    mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13 (reg i) = 0 := by
  have hne : ∀ (j : Fin 18), j.val < 14 → reg i ≠ reg j :=
    fun j hj h => absurd (hInj h) (by omega)
  unfold mkBank18
  simp only [updateReg, hne 13 (by decide), hne 12 (by decide), hne 11 (by decide),
    hne 10 (by decide), hne 9 (by decide), hne 8 (by decide), ↓reduceIte]
  exact hZero i (by omega)

private theorem mkBank18_get8 {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 : ℕ) :
    mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13 (reg 8) = v8 := by
  have hne : ∀ (j : Fin 18), (8 : Fin 18) ≠ j → reg 8 ≠ reg j := fun j hj h => hj (hInj h)
  unfold mkBank18
  simp only [updateReg, hne 13 (by decide), hne 12 (by decide), hne 11 (by decide),
    hne 10 (by decide), hne 9 (by decide), ↓reduceIte]

private theorem mkBank18_get9 {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 : ℕ) :
    mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13 (reg 9) = v9 := by
  have hne : ∀ (j : Fin 18), (9 : Fin 18) ≠ j → reg 9 ≠ reg j := fun j hj h => hj (hInj h)
  unfold mkBank18
  simp only [updateReg, hne 13 (by decide), hne 12 (by decide), hne 11 (by decide),
    hne 10 (by decide), ↓reduceIte]

private theorem mkBank18_get10 {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 : ℕ) :
    mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13 (reg 10) = v10 := by
  have hne : ∀ (j : Fin 18), (10 : Fin 18) ≠ j → reg 10 ≠ reg j := fun j hj h => hj (hInj h)
  unfold mkBank18
  simp only [updateReg, hne 13 (by decide), hne 12 (by decide), hne 11 (by decide), ↓reduceIte]

private theorem mkBank18_get11 {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 : ℕ) :
    mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13 (reg 11) = v11 := by
  have hne : ∀ (j : Fin 18), (11 : Fin 18) ≠ j → reg 11 ≠ reg j := fun j hj h => hj (hInj h)
  unfold mkBank18
  simp only [updateReg, hne 13 (by decide), hne 12 (by decide), ↓reduceIte]

private theorem mkBank18_get12 {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 : ℕ) :
    mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13 (reg 12) = v12 := by
  have hne : ∀ (j : Fin 18), (12 : Fin 18) ≠ j → reg 12 ≠ reg j := fun j hj h => hj (hInj h)
  unfold mkBank18
  simp only [updateReg, hne 13 (by decide), ↓reduceIte]

private theorem mkBank18_get13 {K : ℕ} {reg : Fin 18 → Fin K} (_hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 : ℕ) :
    mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13 (reg 13) = v13 := by
  unfold mkBank18; simp [updateReg]

private theorem mkBank18_upd_fin {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 : ℕ)
    (idx : Fin 18) (hlo : 8 ≤ idx.val) (hhi : idx.val ≤ 13) (w : ℕ) :
    updateReg (mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13) (reg idx) w =
      mkBank18 reg regs₀
        (if idx.val = 8 then w else v8)
        (if idx.val = 9 then w else v9)
        (if idx.val = 10 then w else v10)
        (if idx.val = 11 then w else v11)
        (if idx.val = 12 then w else v12)
        (if idx.val = 13 then w else v13) := by
  have hne : ∀ (a b : Fin 18), a ≠ b → reg a ≠ reg b := fun _ _ h heq => h (hInj heq)
  funext r
  fin_cases idx
  all_goals dsimp only at hlo hhi; try omega
  all_goals
    by_cases h13 : r = reg 13
    · subst h13; simp [mkBank18, updateReg, hne]
    · by_cases h12 : r = reg 12
      · subst h12; simp [mkBank18, updateReg, hne]
      · by_cases h11 : r = reg 11
        · subst h11; simp [mkBank18, updateReg, hne]
        · by_cases h10 : r = reg 10
          · subst h10; simp [mkBank18, updateReg, hne]
          · by_cases h9 : r = reg 9
            · subst h9; simp [mkBank18, updateReg, hne]
            · by_cases h8 : r = reg 8
              · subst h8; simp [mkBank18, updateReg, hne]
              · simp [mkBank18, updateReg, h13, h12, h11, h10, h9, h8]

private theorem mkBank18_set8 {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 w : ℕ) :
    updateReg (mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13) (reg 8) w =
      mkBank18 reg regs₀ w v9 v10 v11 v12 v13 := by
  simpa using mkBank18_upd_fin hInj regs₀ v8 v9 v10 v11 v12 v13 8 (by decide) (by decide) w

private theorem mkBank18_set9 {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 w : ℕ) :
    updateReg (mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13) (reg 9) w =
      mkBank18 reg regs₀ v8 w v10 v11 v12 v13 := by
  simpa using mkBank18_upd_fin hInj regs₀ v8 v9 v10 v11 v12 v13 9 (by decide) (by decide) w

private theorem mkBank18_set10 {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 w : ℕ) :
    updateReg (mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13) (reg 10) w =
      mkBank18 reg regs₀ v8 v9 w v11 v12 v13 := by
  simpa using mkBank18_upd_fin hInj regs₀ v8 v9 v10 v11 v12 v13 10 (by decide) (by decide) w

private theorem mkBank18_set11 {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 w : ℕ) :
    updateReg (mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13) (reg 11) w =
      mkBank18 reg regs₀ v8 v9 v10 w v12 v13 := by
  simpa using mkBank18_upd_fin hInj regs₀ v8 v9 v10 v11 v12 v13 11 (by decide) (by decide) w

private theorem mkBank18_set12 {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 w : ℕ) :
    updateReg (mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13) (reg 12) w =
      mkBank18 reg regs₀ v8 v9 v10 v11 w v13 := by
  simpa using mkBank18_upd_fin hInj regs₀ v8 v9 v10 v11 v12 v13 12 (by decide) (by decide) w

private theorem mkBank18_set13 {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (regs₀ : Fin K → ℕ) (v8 v9 v10 v11 v12 v13 w : ℕ) :
    updateReg (mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13) (reg 13) w =
      mkBank18 reg regs₀ v8 v9 v10 v11 v12 w := by
  simpa using mkBank18_upd_fin hInj regs₀ v8 v9 v10 v11 v12 v13 13 (by decide) (by decide) w

private theorem mkBank18_noop_ge14 {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    {regs₀ : Fin K → ℕ} (hZero : ∀ i : Fin 18, 8 ≤ i.val → regs₀ (reg i) = 0)
    (v8 v9 v10 v11 v12 v13 : ℕ) (i : Fin 18) (hi : 14 ≤ i.val) :
    updateReg (mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13) (reg i) 0 =
      mkBank18 reg regs₀ v8 v9 v10 v11 v12 v13 :=
  updateReg_eq_self_of_eq (mkBank18_z hInj hZero v8 v9 v10 v11 v12 v13 i hi)

private theorem regNe18 {K : ℕ} {reg : Fin 18 → Fin K} (hInj : Function.Injective reg)
    (a b : Fin 18) (h : a ≠ b := by decide) : reg a ≠ reg b :=
  fun e => h (hInj e)

attribute [irreducible] mkBank18

/-- Sub-phase A of 1 decoded `DetTM` step: compute `entryOff = tabOff + (2 * q + b) * (Q + 3)`
into `reg 11` (`reg 12 = reg 13 = 0`). -/
def simDecodedAddrSubTM {K : ℕ} (reg : Fin 18 → Fin K) : SubTM :=
  (copyReg (reg 9) (reg 12) (reg 17)).seq
    ((doubleReg (reg 12) (reg 16) (reg 17)).seq
      ((SubTM.ite (primTestMem (reg 8)) (primInc (reg 12)) SubTM.skip).seq
        ((copyReg (reg 5) (reg 13) (reg 17)).seq
          ((incConst (reg 13) 3).seq
            ((mulReg (reg 12) (reg 13) (reg 11) (reg 16) (reg 17)).seq
              ((addIntoReg (reg 4) (reg 11) (reg 17)).seq
                ((clearReg (reg 12)).seq (clearReg (reg 13)))))))))

private theorem simDecodedAddrSubTM_runsWithin {K : ℕ} {reg : Fin 18 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mm : ℕ → Bool) (pos : ℕ → Bool)
    (tabOff Q hIdx q rem : ℕ) (hq_lt : q < Q)
    (h4 : regs (reg 4) = tabOff) (h5 : regs (reg 5) = Q)
    (hZero : ∀ i : Fin 18, 8 ≤ i.val → regs (reg i) = 0) :
    let e := 2 * q + (if mm hIdx then 1 else 0)
    (simDecodedAddrSubTM reg).RunsWithin
      (4000 * (K + 4) * (tabOff + 3 * Q ^ 2 + hIdx + 80) ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx q rem 0 0 0) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx q rem (tabOff + e * (Q + 3)) 0 0) mm pos) := by
  intro e
  let S := tabOff + 3 * Q ^ 2 + hIdx + 80
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS12 : S ≤ S ^ 2 := by
    have : S * 1 ≤ S * S := Nat.mul_le_mul_left S hS1
    have hp : S * S = S ^ 2 := by generalize S = X; ring
    omega
  have hS23 : S ^ 2 ≤ S ^ 3 := by
    have : S ^ 2 * 1 ≤ S ^ 2 * S := Nat.mul_le_mul_left (S ^ 2) hS1
    have hp : S ^ 2 * S = S ^ 3 := by generalize S = X; ring
    omega
  have hQ_le_S : Q ≤ S := by
    have : Q * 1 ≤ Q * Q := Nat.mul_le_mul_left Q (by omega : 1 ≤ Q)
    have hq2 : Q * Q = Q ^ 2 := by generalize Q = X; ring
    dsimp only [S]; omega
  have he_le : e < 2 * Q := by dsimp only [e]; split_ifs <;> omega
  have heQ_le : (e + 1) * (Q + 4) ≤ 3 * Q ^ 2 + 8 * Q := by
    have h1 : (e + 1) * (Q + 4) ≤ (2 * Q) * (Q + 4) := Nat.mul_le_mul_right _ he_le
    have h2 : (2 * Q) * (Q + 4) = 2 * Q ^ 2 + 8 * Q := by generalize Q = X; ring
    omega
  have h8Q : 8 * Q ≤ Q ^ 2 + 64 := by
    by_cases hQ8 : Q ≤ 8
    · omega
    · have : 8 * Q ≤ Q * Q := Nat.mul_le_mul_right Q (by omega)
      have hq2 : Q * Q = Q ^ 2 := by generalize Q = X; ring
      omega
  have ha1 : (copyReg (reg 9) (reg 12) (reg 17)).RunsWithin (100 * (K + 4) * S ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx q rem 0 0 0) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx q rem 0 q 0) mm pos) := by
    have h := copyReg_runsWithin (regNe18 hInj 9 12) (regNe18 hInj 9 17) (regNe18 hInj 12 17)
      (mkBank18 reg regs hIdx q rem 0 0 0) mm pos
    rw [mkBank18_get9 hInj, mkBank18_get12 hInj,
        mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide),
        mkBank18_set12 hInj, mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at h
    refine h.monoTo (100 * (K + 4) * S ^ 3) ?_
    have hle : (q + 0 + 0 + 2) ^ 2 ≤ S ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2) hS23
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have ha2 : (doubleReg (reg 12) (reg 16) (reg 17)).RunsWithin (400 * (K + 4) * S ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx q rem 0 q 0) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx q rem 0 (2 * q) 0) mm pos) := by
    have h := doubleReg_runsWithin (regNe18 hInj 12 16) (regNe18 hInj 12 17) (regNe18 hInj 16 17)
      (mkBank18 reg regs hIdx q rem 0 q 0) mm pos
    rw [mkBank18_get12 hInj, mkBank18_z hInj hZero _ _ _ _ _ _ 16 (by decide),
        mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide), mkBank18_set12 hInj,
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 16 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at h
    refine h.monoTo (400 * (K + 4) * S ^ 3) ?_
    have hle : (2 * q + 0 + 0 + 2) ^ 2 ≤ S ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2) hS23
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have ha3 : (SubTM.ite (primTestMem (reg 8)) (primInc (reg 12)) SubTM.skip).RunsWithin
      (50 * (K + 4) * S ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx q rem 0 (2 * q) 0) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx q rem 0 e 0) mm pos) := by
    have ht := primTestMem_runsWithin (reg 8) (mkBank18 reg regs hIdx q rem 0 (2 * q) 0) mm pos
    rw [mkBank18_get8 hInj] at ht
    cases hb : mm hIdx
    · rw [hb] at ht
      have hs := SubTM.skip_runsWithin (-1) (rmTape (mkBank18 reg regs hIdx q rem 0 (2 * q) 0) mm pos)
      have he_eq : e = 2 * q := by dsimp only [e]; rw [hb]; simp
      rw [he_eq]
      refine (SubTM.ite_runsWithin_false ht hs).monoTo (50 * (K + 4) * S ^ 3) ?_
      have hle : hIdx + 1 ≤ S ^ 3 := le_trans (by dsimp only [S]; omega) (le_trans hS12 hS23)
      rw [add_zero]
      exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
    · rw [hb] at ht
      have hi := primInc_runsWithin (reg 12) (mkBank18 reg regs hIdx q rem 0 (2 * q) 0) mm pos
      rw [mkBank18_get12 hInj, mkBank18_set12 hInj] at hi
      have he_eq : e = 2 * q + 1 := by dsimp only [e]; rw [hb]; simp
      rw [he_eq]
      refine (SubTM.ite_runsWithin_true ht hi).monoTo (50 * (K + 4) * S ^ 3) ?_
      have h1 : 6 * (hIdx + 1) + 6 * (2 * q + 1) ≤ 50 * S ^ 3 := by
        have : hIdx + 2 * q + 2 ≤ 2 * S := by dsimp only [S]; omega
        have : S ≤ S ^ 3 := le_trans hS12 hS23
        omega
      have hm := Nat.mul_le_mul_left (K + 4) h1
      have hL : 6 * (K + 4) * (hIdx + 1) + 6 * (K + 4) * (2 * q + 1) =
          (K + 4) * (6 * (hIdx + 1) + 6 * (2 * q + 1)) := by ring
      have hR : (K + 4) * (50 * S ^ 3) = 50 * (K + 4) * S ^ 3 := by generalize S ^ 3 = Z; ring
      omega
  have ha4 : (copyReg (reg 5) (reg 13) (reg 17)).RunsWithin (100 * (K + 4) * S ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx q rem 0 e 0) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx q rem 0 e Q) mm pos) := by
    have h := copyReg_runsWithin (regNe18 hInj 5 13) (regNe18 hInj 5 17) (regNe18 hInj 13 17)
      (mkBank18 reg regs hIdx q rem 0 e 0) mm pos
    rw [mkBank18_in hInj _ _ _ _ _ _ _ 5 (by decide), h5, mkBank18_get13 hInj,
        mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide),
        mkBank18_set13 hInj, mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at h
    refine h.monoTo (100 * (K + 4) * S ^ 3) ?_
    have hle : (Q + 0 + 0 + 2) ^ 2 ≤ S ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2) hS23
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have ha5 : (incConst (reg 13) 3).RunsWithin (100 * (K + 4) * S ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx q rem 0 e Q) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx q rem 0 e (Q + 3)) mm pos) := by
    have h := incConst_runsWithin (reg 13) 3 (mkBank18 reg regs hIdx q rem 0 e Q) mm pos
    rw [mkBank18_get13 hInj, mkBank18_set13 hInj] at h
    refine h.monoTo (100 * (K + 4) * S ^ 3) ?_
    have hle : Q + 3 + 1 ≤ S ^ 3 := le_trans (by dsimp only [S]; omega) (le_trans hS12 hS23)
    have h24 : 6 * (K + 4) * (3 + 1) * (Q + 3 + 1) = 24 * (K + 4) * (Q + 3 + 1) := by ring
    rw [h24]
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have ha6 : (mulReg (reg 12) (reg 13) (reg 11) (reg 16) (reg 17)).RunsWithin
      (2000 * (K + 4) * S ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx q rem 0 e (Q + 3)) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx q rem (e * (Q + 3)) e (Q + 3)) mm pos) := by
    have h := mulReg_runsWithin
      (regNe18 hInj 12 11) (regNe18 hInj 12 16) (regNe18 hInj 12 17)
      (regNe18 hInj 13 11) (regNe18 hInj 13 16) (regNe18 hInj 13 17)
      (regNe18 hInj 11 16) (regNe18 hInj 11 17) (regNe18 hInj 16 17)
      (mkBank18 reg regs hIdx q rem 0 e (Q + 3)) mm pos
    rw [mkBank18_get12 hInj, mkBank18_get13 hInj, mkBank18_get11 hInj,
        mkBank18_z hInj hZero _ _ _ _ _ _ 16 (by decide),
        mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide),
        mkBank18_set11 hInj,
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 16 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at h
    refine h.monoTo (2000 * (K + 4) * S ^ 3) ?_
    have h1 : ((e + 1) * (Q + 3 + 1) + 0 + 0 + 0 + 2) ^ 3 ≤ (2 * S) ^ 3 :=
      Nat.pow_le_pow_left (by
        have h31 : Q + 3 + 1 = Q + 4 := by omega
        rw [h31]; dsimp only [S]; omega) 3
    have h2 : (2 * S) ^ 3 = 8 * S ^ 3 := by generalize S = X; ring
    have h1' : ((e + 1) * (Q + 3 + 1) + 0 + 0 + 0 + 2) ^ 3 ≤ 8 * S ^ 3 := h2 ▸ h1
    have h3 := Nat.mul_le_mul_left (200 * (K + 4)) h1'
    have hR : 200 * (K + 4) * (8 * S ^ 3) = 1600 * (K + 4) * S ^ 3 := by
      generalize S ^ 3 = Z; ring
    exact le_trans h3 (by rw [hR]; exact Nat.mul_le_mul_right _ (by omega))
  have ha7 : (addIntoReg (reg 4) (reg 11) (reg 17)).RunsWithin (300 * (K + 4) * S ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx q rem (e * (Q + 3)) e (Q + 3)) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx q rem (tabOff + e * (Q + 3)) e (Q + 3)) mm pos) := by
    have h := addIntoReg_runsWithin (regNe18 hInj 4 11) (regNe18 hInj 4 17) (regNe18 hInj 11 17)
      (mkBank18 reg regs hIdx q rem (e * (Q + 3)) e (Q + 3)) mm pos
    have hcomm : e * (Q + 3) + tabOff = tabOff + e * (Q + 3) := by omega
    rw [mkBank18_in hInj _ _ _ _ _ _ _ 4 (by decide), h4, mkBank18_get11 hInj,
        mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide), hcomm,
        mkBank18_set11 hInj, mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at h
    refine h.monoTo (300 * (K + 4) * S ^ 3) ?_
    have he3 : e * (Q + 3) ≤ (e + 1) * (Q + 4) := Nat.mul_le_mul (by omega) (by omega)
    have h1 : (tabOff + e * (Q + 3) + 0 + 2) ^ 2 ≤ (2 * S) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [S]; omega) 2
    have h2 : (2 * S) ^ 2 ≤ 4 * S ^ 3 := by
      have : (2 * S) ^ 2 = 4 * S ^ 2 := by generalize S = X; ring
      rw [this]; exact Nat.mul_le_mul_left 4 hS23
    have h3 := Nat.mul_le_mul_left (60 * (K + 4)) (le_trans h1 h2)
    have hR : 60 * (K + 4) * (4 * S ^ 3) = 240 * (K + 4) * S ^ 3 := by
      generalize S ^ 3 = Z; ring
    exact le_trans h3 (by rw [hR]; exact Nat.mul_le_mul_right _ (by omega))
  have ha8 : (clearReg (reg 12)).RunsWithin (100 * (K + 4) * S ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx q rem (tabOff + e * (Q + 3)) e (Q + 3)) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx q rem (tabOff + e * (Q + 3)) 0 (Q + 3)) mm pos) := by
    have h := clearReg_runsWithin (reg 12)
      (mkBank18 reg regs hIdx q rem (tabOff + e * (Q + 3)) e (Q + 3)) mm pos
    rw [mkBank18_get12 hInj, mkBank18_set12 hInj] at h
    refine h.monoTo (100 * (K + 4) * S ^ 3) ?_
    have hle : (e + 1) ^ 2 ≤ S ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2) hS23
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have ha9 : (clearReg (reg 13)).RunsWithin (100 * (K + 4) * S ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx q rem (tabOff + e * (Q + 3)) 0 (Q + 3)) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx q rem (tabOff + e * (Q + 3)) 0 0) mm pos) := by
    have h := clearReg_runsWithin (reg 13)
      (mkBank18 reg regs hIdx q rem (tabOff + e * (Q + 3)) 0 (Q + 3)) mm pos
    rw [mkBank18_get13 hInj, mkBank18_set13 hInj] at h
    refine h.monoTo (100 * (K + 4) * S ^ 3) ?_
    have hle : (Q + 3 + 1) ^ 2 ≤ S ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2) hS23
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  refine (SubTM.seq_runsWithin ha1 (SubTM.seq_runsWithin ha2 (SubTM.seq_runsWithin ha3
    (SubTM.seq_runsWithin ha4 (SubTM.seq_runsWithin ha5 (SubTM.seq_runsWithin ha6
    (SubTM.seq_runsWithin ha7 (SubTM.seq_runsWithin ha8 ha9)))))))).monoTo
    (4000 * (K + 4) * S ^ 3) ?_
  have hc : ∀ c : ℕ, c * (K + 4) * S ^ 3 = c * ((K + 4) * S ^ 3) := fun c => by
    generalize S ^ 3 = Z; ring
  simp only [hc]
  generalize (K + 4) * S ^ 3 = Z
  omega

attribute [irreducible] simDecodedAddrSubTM

/-- Sub-phase B of 1 decoded `DetTM` step: scan `Q` one-hot next-state bits starting at
`reg 11 = entryOff`, updating `reg 9 := decodedNextState mm entryOff Q` and advancing
`reg 11 := entryOff + Q` (`reg 12 = reg 13 = 0`). -/
def simDecodedScanStateSubTM {K : ℕ} (reg : Fin 18 → Fin K) : SubTM :=
  (copyReg (reg 5) (reg 14) (reg 17)).seq
    ((SubTM.whileLoop (primDecTest (reg 14))
      ((SubTM.ite (primTestMem (reg 11))
          (copyReg (reg 12) (reg 13) (reg 17))
          SubTM.skip).seq
        ((primInc (reg 11)).seq (primInc (reg 12))))).seq
      ((copyReg (reg 13) (reg 9) (reg 17)).seq
        ((clearReg (reg 12)).seq (clearReg (reg 13)))))

private theorem simDecodedScanStateSubTM_runsWithin {K : ℕ} {reg : Fin 18 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mm : ℕ → Bool) (pos : ℕ → Bool)
    (Q hIdx q rem entryOff : ℕ) (hQ : 0 < Q) (hq_lt : q < Q)
    (h5 : regs (reg 5) = Q)
    (hZero : ∀ i : Fin 18, 8 ≤ i.val → regs (reg i) = 0) :
    (simDecodedScanStateSubTM reg).RunsWithin
      (1000 * (K + 4) * (entryOff + Q + 6) ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx q rem entryOff 0 0) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx (decodedNextState mm entryOff Q) rem (entryOff + Q) 0 0)
        mm pos) := by
  let S := entryOff + Q + 6
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS12 : S ≤ S ^ 2 := by
    have : S * 1 ≤ S * S := Nat.mul_le_mul_left S hS1
    have hp : S * S = S ^ 2 := by generalize S = X; ring
    omega
  have hS23 : S ^ 2 ≤ S ^ 3 := by
    have : S ^ 2 * 1 ≤ S ^ 2 * S := Nat.mul_le_mul_left (S ^ 2) hS1
    have hp : S ^ 2 * S = S ^ 3 := by generalize S = X; ring
    omega
  have hs1 := copyReg_runsWithin (regNe18 hInj 5 14) (regNe18 hInj 5 17) (regNe18 hInj 14 17)
    (mkBank18 reg regs hIdx q rem entryOff 0 0) mm pos
  rw [mkBank18_in hInj _ _ _ _ _ _ _ 5 (by decide), h5,
      mkBank18_z hInj hZero _ _ _ _ _ _ 14 (by decide),
      mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide),
      updateReg_comm _ (regNe18 hInj 14 17),
      mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at hs1
  have hs1' := hs1.monoTo (100 * (K + 4) * S ^ 3) (by
    have hle : (Q + 0 + 0 + 2) ^ 2 ≤ S ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2) hS23
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega)))
  have hloop : ∀ (c : ℕ), c ≤ Q →
      let u := Q - c
      (SubTM.whileLoop (primDecTest (reg 14))
        ((SubTM.ite (primTestMem (reg 11))
            (copyReg (reg 12) (reg 13) (reg 17)) SubTM.skip).seq
          ((primInc (reg 11)).seq (primInc (reg 12))))).RunsWithin
        (330 * (K + 4) * (c + 1) * S ^ 2)
        (-1)
        (rmTape (updateReg (mkBank18 reg regs hIdx q rem (entryOff + u) u
          (decodedNextState mm entryOff u)) (reg 14) c) mm pos)
        (-1)
        (rmTape (mkBank18 reg regs hIdx q rem (entryOff + Q) Q
          (decodedNextState mm entryOff Q)) mm pos) := by
    intro c
    induction c with
    | zero =>
      intro _; dsimp only; simp only [Nat.sub_zero]
      rw [mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 14 (by decide)]
      have hd := primDecTest_runsWithin_zero (reg 14)
        (mkBank18 reg regs hIdx q rem (entryOff + Q) Q (decodedNextState mm entryOff Q)) mm pos
        (mkBank18_z hInj hZero _ _ _ _ _ _ 14 (by decide))
      refine (SubTM.whileLoop_runsWithin_false
        (Body := (SubTM.ite (primTestMem (reg 11))
            (copyReg (reg 12) (reg 13) (reg 17)) SubTM.skip).seq
          ((primInc (reg 11)).seq (primInc (reg 12)))) hd).monoTo
        (330 * (K + 4) * (0 + 1) * S ^ 2) ?_
      have h1 : 1 ≤ (0 + 1) * S ^ 2 := by
        simp only [zero_add, one_mul]; exact Nat.one_le_pow 2 S hS1
      calc 6 * (K + 4) ≤ 330 * (K + 4) * 1 := by omega
        _ ≤ 330 * (K + 4) * ((0 + 1) * S ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 330 * (K + 4) * (0 + 1) * S ^ 2 := by generalize S ^ 2 = Z; ring
    | succ c ih =>
      intro hc_le
      let u := Q - (c + 1)
      have hu_lt : u < Q := by dsimp only [u]; omega
      have hu_succ : Q - c = u + 1 := by dsimp only [u]; omega
      let qCur := decodedNextState mm entryOff u
      have hqCur_lt : qCur < Q := decodedNextState_lt mm entryOff Q hQ u (by omega)
      let bk0 := mkBank18 reg regs hIdx q rem (entryOff + u) u qCur
      have hd := primDecTest_runsWithin_pos (reg 14)
        (updateReg bk0 (reg 14) (c + 1)) mm pos (by simp)
      simp only [updateReg_self, updateReg_overwrite, Nat.add_sub_cancel] at hd
      let rga := updateReg bk0 (reg 14) c
      have ht := primTestMem_runsWithin (reg 11) rga mm pos
      have ha_11 : rga (reg 11) = entryOff + u := by
        dsimp only [rga, bk0]; rw [updateReg_other _ _ _ _ (regNe18 hInj 11 14), mkBank18_get11 hInj]
      rw [ha_11] at ht
      let qNext1 := decodedNextState mm entryOff (u + 1)
      let bk1 := mkBank18 reg regs hIdx q rem (entryOff + u) u qNext1
      have hite : (SubTM.ite (primTestMem (reg 11))
          (copyReg (reg 12) (reg 13) (reg 17)) SubTM.skip).RunsWithin
          (300 * (K + 4) * S ^ 2)
          (-1) (rmTape rga mm pos) (-1) (rmTape (updateReg bk1 (reg 14) c) mm pos) := by
        cases hb : mm (entryOff + u)
        · rw [hb] at ht
          have hskip := SubTM.skip_runsWithin (-1) (rmTape rga mm pos)
          have hq1 : qNext1 = qCur := by dsimp only [qNext1, decodedNextState]; rw [hb]; simp [qCur]
          have hbk : updateReg bk1 (reg 14) c = rga := by dsimp only [bk1, rga, bk0]; rw [hq1]
          rw [hbk]
          refine (SubTM.ite_runsWithin_false ht hskip).monoTo (300 * (K + 4) * S ^ 2) ?_
          rw [add_zero]
          have hle : entryOff + u + 1 ≤ S ^ 2 := le_trans (by dsimp only [S]; omega) hS12
          exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
        · rw [hb] at ht
          have hcp := copyReg_runsWithin
            (regNe18 hInj 12 13) (regNe18 hInj 12 17) (regNe18 hInj 13 17) rga mm pos
          have ha_12 : rga (reg 12) = u := by
            dsimp only [rga, bk0]; rw [updateReg_other _ _ _ _ (regNe18 hInj 12 14), mkBank18_get12 hInj]
          have ha_13 : rga (reg 13) = qCur := by
            dsimp only [rga, bk0]; rw [updateReg_other _ _ _ _ (regNe18 hInj 13 14), mkBank18_get13 hInj]
          have ha_17 : rga (reg 17) = 0 := by
            dsimp only [rga, bk0]
            rw [updateReg_other _ _ _ _ (regNe18 hInj 17 14),
                mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide)]
          rw [ha_12, ha_13, ha_17] at hcp
          have hq1 : qNext1 = u := by dsimp only [qNext1, decodedNextState]; rw [hb]; simp
          have hreg_cp : updateReg (updateReg rga (reg 13) u) (reg 17) 0 =
              updateReg bk1 (reg 14) c := by
            dsimp only [rga, bk1, bk0]; rw [hq1]
            rw [updateReg_comm _ (regNe18 hInj 14 13),
                mkBank18_set13 hInj,
                updateReg_comm _ (regNe18 hInj 14 17),
                mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)]
          rw [hreg_cp] at hcp
          refine (SubTM.ite_runsWithin_true ht hcp).monoTo (300 * (K + 4) * S ^ 2) ?_
          have h1 : 6 * (entryOff + u + 1) + 66 * (u + qCur + 0 + 2) ^ 2 ≤ 300 * S ^ 2 := by
            have hA : entryOff + u + 1 ≤ S ^ 2 := le_trans (by dsimp only [S]; omega) hS12
            have hB : (u + qCur + 0 + 2) ^ 2 ≤ 4 * S ^ 2 := by
              have hb1 : (u + qCur + 0 + 2) ^ 2 ≤ (2 * S) ^ 2 :=
                Nat.pow_le_pow_left (by dsimp only [S]; omega) 2
              have hb2 : (2 * S) ^ 2 = 4 * S ^ 2 := by generalize S = X; ring
              omega
            omega
          have hm := Nat.mul_le_mul_left (K + 4) h1
          have hL : 6 * (K + 4) * (entryOff + u + 1) + 66 * (K + 4) * (u + qCur + 0 + 2) ^ 2 =
              (K + 4) * (6 * (entryOff + u + 1) + 66 * (u + qCur + 0 + 2) ^ 2) := by ring
          have hR : (K + 4) * (300 * S ^ 2) = 300 * (K + 4) * S ^ 2 := by
            generalize S ^ 2 = Z; ring
          omega
      have hi11 := primInc_runsWithin (reg 11) (updateReg bk1 (reg 14) c) mm pos
      have hb1_11 : updateReg bk1 (reg 14) c (reg 11) = entryOff + u := by
        dsimp only [bk1]; rw [updateReg_other _ _ _ _ (regNe18 hInj 11 14), mkBank18_get11 hInj]
      have hreg_11 : updateReg (updateReg bk1 (reg 14) c) (reg 11) (entryOff + u + 1) =
          updateReg (mkBank18 reg regs hIdx q rem (entryOff + (u + 1)) u qNext1) (reg 14) c := by
        dsimp only [bk1]
        rw [updateReg_comm _ (regNe18 hInj 14 11),
            show entryOff + u + 1 = entryOff + (u + 1) by omega, mkBank18_set11 hInj]
      rw [hb1_11, hreg_11] at hi11
      let bk2 := mkBank18 reg regs hIdx q rem (entryOff + (u + 1)) u qNext1
      have hi12 := primInc_runsWithin (reg 12) (updateReg bk2 (reg 14) c) mm pos
      have hb2_12 : updateReg bk2 (reg 14) c (reg 12) = u := by
        dsimp only [bk2]; rw [updateReg_other _ _ _ _ (regNe18 hInj 12 14), mkBank18_get12 hInj]
      have hreg_12 : updateReg (updateReg bk2 (reg 14) c) (reg 12) (u + 1) =
          updateReg (mkBank18 reg regs hIdx q rem (entryOff + (u + 1)) (u + 1) qNext1) (reg 14) c := by
        dsimp only [bk2]
        rw [updateReg_comm _ (regNe18 hInj 14 12), mkBank18_set12 hInj]
      rw [hb2_12, hreg_12] at hi12
      have hbody := (SubTM.seq_runsWithin hite (SubTM.seq_runsWithin hi11 hi12)).monoTo
        (320 * (K + 4) * S ^ 2) (by
          have h1 : 6 * (entryOff + u + 1) + 6 * (u + 1) ≤ 14 * S ^ 2 := by
            have hq1 : entryOff + 2 * u + 2 ≤ 2 * S := by dsimp only [S]; omega
            have hq2 : S ≤ S ^ 2 := hS12
            omega
          have hm := Nat.mul_le_mul_left (K + 4) h1
          have hL : 300 * (K + 4) * S ^ 2 +
              (6 * (K + 4) * (entryOff + u + 1) + 6 * (K + 4) * (u + 1)) =
              300 * (K + 4) * S ^ 2 + (K + 4) * (6 * (entryOff + u + 1) + 6 * (u + 1)) := by
            generalize S ^ 2 = Z; ring
          have hR : (K + 4) * (14 * S ^ 2) = 14 * (K + 4) * S ^ 2 := by generalize S ^ 2 = Z; ring
          have hT : 300 * (K + 4) * S ^ 2 + 14 * (K + 4) * S ^ 2 ≤ 320 * (K + 4) * S ^ 2 := by
            have he : 300 * (K + 4) * S ^ 2 + 14 * (K + 4) * S ^ 2 = 314 * (K + 4) * S ^ 2 := by
              generalize S ^ 2 = Z; ring
            rw [he]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          generalize S ^ 2 = Z at hm hL hR hT ⊢
          omega)
      have hd' := hd.monoTo (6 * (K + 4) * S ^ 2) (by
        have hle : c + 1 + 1 ≤ S ^ 2 := le_trans (by dsimp only [S]; omega) hS12
        exact Nat.mul_le_mul_left (6 * (K + 4)) hle)
      have hrec := ih (by omega)
      dsimp only at hrec; rw [hu_succ] at hrec
      refine (SubTM.whileLoop_runsWithin_step hd' hbody hrec).monoTo
        (330 * (K + 4) * (c + 1 + 1) * S ^ 2) ?_
      have hdist : 330 * (K + 4) * (c + 1 + 1) * S ^ 2 =
          330 * (K + 4) * S ^ 2 + 330 * (K + 4) * (c + 1) * S ^ 2 := by
        generalize S ^ 2 = Z; ring
      have hsum : 6 * (K + 4) * S ^ 2 + 320 * (K + 4) * S ^ 2 ≤ 330 * (K + 4) * S ^ 2 := by
        have he : 6 * (K + 4) * S ^ 2 + 320 * (K + 4) * S ^ 2 = 326 * (K + 4) * S ^ 2 := by
          generalize S ^ 2 = Z; ring
        rw [he]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      generalize S ^ 2 = Z at hdist hsum ⊢
      omega
  have hl_all := hloop Q le_rfl
  dsimp only at hl_all
  simp only [Nat.sub_self, add_zero] at hl_all
  have hl_all' := hl_all.monoTo (330 * (K + 4) * S ^ 3) (by
    have h1 : (Q + 1) * S ^ 2 ≤ S * S ^ 2 :=
      Nat.mul_le_mul_right (S ^ 2) (by dsimp only [S]; omega)
    have h2 : S * S ^ 2 = S ^ 3 := by generalize S = X; ring
    rw [Nat.mul_assoc]; refine Nat.mul_le_mul_left (330 * (K + 4)) ?_; omega)
  let qN := decodedNextState mm entryOff Q
  have hqN_lt : qN < Q := decodedNextState_lt mm entryOff Q hQ Q le_rfl
  have hs3 : (copyReg (reg 13) (reg 9) (reg 17)).RunsWithin (300 * (K + 4) * S ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx q rem (entryOff + Q) Q qN) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx qN rem (entryOff + Q) Q qN) mm pos) := by
    have h := copyReg_runsWithin (regNe18 hInj 13 9) (regNe18 hInj 13 17) (regNe18 hInj 9 17)
      (mkBank18 reg regs hIdx q rem (entryOff + Q) Q qN) mm pos
    rw [mkBank18_get13 hInj, mkBank18_get9 hInj,
        mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide),
        mkBank18_set9 hInj, mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at h
    refine h.monoTo (300 * (K + 4) * S ^ 3) ?_
    have hle : (qN + q + 0 + 2) ^ 2 ≤ (2 * S) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [S]; omega) 2
    have h2 : (2 * S) ^ 2 ≤ 4 * S ^ 3 := by
      have : (2 * S) ^ 2 = 4 * S ^ 2 := by generalize S = X; ring
      rw [this]; exact Nat.mul_le_mul_left 4 hS23
    have hm := Nat.mul_le_mul_left (66 * (K + 4)) (le_trans hle h2)
    have hR : 66 * (K + 4) * (4 * S ^ 3) = 264 * (K + 4) * S ^ 3 := by
      generalize S ^ 3 = Z; ring
    exact le_trans hm (by rw [hR]; exact Nat.mul_le_mul_right _ (by omega))
  have hs4 : (clearReg (reg 12)).RunsWithin (100 * (K + 4) * S ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx qN rem (entryOff + Q) Q qN) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx qN rem (entryOff + Q) 0 qN) mm pos) := by
    have h := clearReg_runsWithin (reg 12)
      (mkBank18 reg regs hIdx qN rem (entryOff + Q) Q qN) mm pos
    rw [mkBank18_get12 hInj, mkBank18_set12 hInj] at h
    refine h.monoTo (100 * (K + 4) * S ^ 3) ?_
    have hle : (Q + 1) ^ 2 ≤ S ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2) hS23
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs5 : (clearReg (reg 13)).RunsWithin (100 * (K + 4) * S ^ 3)
      (-1) (rmTape (mkBank18 reg regs hIdx qN rem (entryOff + Q) 0 qN) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx qN rem (entryOff + Q) 0 0) mm pos) := by
    have h := clearReg_runsWithin (reg 13)
      (mkBank18 reg regs hIdx qN rem (entryOff + Q) 0 qN) mm pos
    rw [mkBank18_get13 hInj, mkBank18_set13 hInj] at h
    refine h.monoTo (100 * (K + 4) * S ^ 3) ?_
    have hle : (qN + 1) ^ 2 ≤ S ^ 3 :=
      le_trans (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2) hS23
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  refine (SubTM.seq_runsWithin hs1' (SubTM.seq_runsWithin hl_all'
    (SubTM.seq_runsWithin hs3 (SubTM.seq_runsWithin hs4 hs5)))).monoTo
    (1000 * (K + 4) * S ^ 3) ?_
  have hc : ∀ c : ℕ, c * (K + 4) * S ^ 3 = c * ((K + 4) * S ^ 3) := fun c => by
    generalize S ^ 3 = Z; ring
  simp only [hc]
  generalize (K + 4) * S ^ 3 = Z
  omega

attribute [irreducible] simDecodedScanStateSubTM

/-- Sub-phase C of 1 decoded `DetTM` step: read write-bit at `reg 11 = entryOff + Q` and move-bits
at `entryOff + Q + 1`, `entryOff + Q + 2`, updating `mem[rHead]` and `rHead` and clearing `reg 11`. -/
def simDecodedWriteMoveSubTM {K : ℕ} (reg : Fin 18 → Fin K) : SubTM :=
  (SubTM.ite (primTestMem (reg 11))
      (primSetMem (reg 8) true)
      (primSetMem (reg 8) false)).seq
    ((primInc (reg 11)).seq
      ((SubTM.ite (primTestMem (reg 11))
          (primInc (reg 8))
          ((primInc (reg 11)).seq
            (SubTM.ite (primTestMem (reg 11)) (predReg (reg 8)) SubTM.skip))).seq
        (clearReg (reg 11))))

private theorem simDecodedWriteMoveSubTM_runsWithin {K : ℕ} {reg : Fin 18 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mm : ℕ → Bool) (pos : ℕ → Bool)
    (hIdx qN rem p0 : ℕ)
    (hNe1 : hIdx ≠ p0 + 1) (hNe2 : hIdx ≠ p0 + 2) :
    let mm1 := updateMem mm hIdx (mm p0)
    let hIdx1 := if mm (p0 + 1) then hIdx + 1 else if mm (p0 + 2) then hIdx - 1 else hIdx
    (simDecodedWriteMoveSubTM reg).RunsWithin
      (100 * (K + 4) * (p0 + hIdx + 6) ^ 2)
      (-1) (rmTape (mkBank18 reg regs hIdx qN rem p0 0 0) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx1 qN rem 0 0 0) mm1 pos) := by
  intro mm1 hIdx1
  let S := p0 + hIdx + 6
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS12 : S ≤ S ^ 2 := by
    have : S * 1 ≤ S * S := Nat.mul_le_mul_left S hS1
    have hp : S * S = S ^ 2 := by generalize S = X; ring
    omega
  have hw1 : (SubTM.ite (primTestMem (reg 11))
      (primSetMem (reg 8) true) (primSetMem (reg 8) false)).RunsWithin
      (20 * (K + 4) * S ^ 2)
      (-1) (rmTape (mkBank18 reg regs hIdx qN rem p0 0 0) mm pos) (-1)
      (rmTape (mkBank18 reg regs hIdx qN rem p0 0 0) mm1 pos) := by
    have ht := primTestMem_runsWithin (reg 11) (mkBank18 reg regs hIdx qN rem p0 0 0) mm pos
    rw [mkBank18_get11 hInj] at ht
    cases hb : mm p0
    · rw [hb] at ht
      have hs := primSetMem_runsWithin (reg 8) false (mkBank18 reg regs hIdx qN rem p0 0 0) mm pos
      rw [mkBank18_get8 hInj] at hs
      have hmm1 : mm1 = updateMem mm hIdx false := by dsimp only [mm1]; rw [hb]
      rw [hmm1]
      refine (SubTM.ite_runsWithin_false ht hs).monoTo (20 * (K + 4) * S ^ 2) ?_
      have h1 : 6 * (p0 + 1) + 6 * (hIdx + 1) ≤ 20 * S ^ 2 := by
        have : p0 + hIdx + 2 ≤ S := by dsimp only [S]; omega
        omega
      have hm := Nat.mul_le_mul_left (K + 4) h1
      have hL : 6 * (K + 4) * (p0 + 1) + 6 * (K + 4) * (hIdx + 1) =
          (K + 4) * (6 * (p0 + 1) + 6 * (hIdx + 1)) := by ring
      have hR : (K + 4) * (20 * S ^ 2) = 20 * (K + 4) * S ^ 2 := by generalize S ^ 2 = Z; ring
      omega
    · rw [hb] at ht
      have hs := primSetMem_runsWithin (reg 8) true (mkBank18 reg regs hIdx qN rem p0 0 0) mm pos
      rw [mkBank18_get8 hInj] at hs
      have hmm1 : mm1 = updateMem mm hIdx true := by dsimp only [mm1]; rw [hb]
      rw [hmm1]
      refine (SubTM.ite_runsWithin_true ht hs).monoTo (20 * (K + 4) * S ^ 2) ?_
      have h1 : 6 * (p0 + 1) + 6 * (hIdx + 1) ≤ 20 * S ^ 2 := by
        have : p0 + hIdx + 2 ≤ S := by dsimp only [S]; omega
        omega
      have hm := Nat.mul_le_mul_left (K + 4) h1
      have hL : 6 * (K + 4) * (p0 + 1) + 6 * (K + 4) * (hIdx + 1) =
          (K + 4) * (6 * (p0 + 1) + 6 * (hIdx + 1)) := by ring
      have hR : (K + 4) * (20 * S ^ 2) = 20 * (K + 4) * S ^ 2 := by generalize S ^ 2 = Z; ring
      omega
  have hw2 : (primInc (reg 11)).RunsWithin (10 * (K + 4) * S ^ 2)
      (-1) (rmTape (mkBank18 reg regs hIdx qN rem p0 0 0) mm1 pos) (-1)
      (rmTape (mkBank18 reg regs hIdx qN rem (p0 + 1) 0 0) mm1 pos) := by
    have h := primInc_runsWithin (reg 11) (mkBank18 reg regs hIdx qN rem p0 0 0) mm1 pos
    rw [mkBank18_get11 hInj, mkBank18_set11 hInj] at h
    refine h.monoTo (10 * (K + 4) * S ^ 2) ?_
    have hle : p0 + 1 ≤ S ^ 2 := le_trans (by dsimp only [S]; omega) hS12
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hmm1_p1 : mm1 (p0 + 1) = mm (p0 + 1) := by
    dsimp only [mm1]; unfold updateMem; rw [ite_eq_right (Ne.symm hNe1)]
  have hmm1_p2 : mm1 (p0 + 2) = mm (p0 + 2) := by
    dsimp only [mm1]; unfold updateMem; rw [ite_eq_right (Ne.symm hNe2)]
  have hw34 : ((SubTM.ite (primTestMem (reg 11))
        (primInc (reg 8))
        ((primInc (reg 11)).seq
          (SubTM.ite (primTestMem (reg 11)) (predReg (reg 8)) SubTM.skip))).seq
      (clearReg (reg 11))).RunsWithin (70 * (K + 4) * S ^ 2)
      (-1) (rmTape (mkBank18 reg regs hIdx qN rem (p0 + 1) 0 0) mm1 pos) (-1)
      (rmTape (mkBank18 reg regs hIdx1 qN rem 0 0 0) mm1 pos) := by
    have ht1 := primTestMem_runsWithin (reg 11)
      (mkBank18 reg regs hIdx qN rem (p0 + 1) 0 0) mm1 pos
    rw [mkBank18_get11 hInj, hmm1_p1] at ht1
    cases hb1 : mm (p0 + 1)
    · rw [hb1] at ht1
      have hi2 := primInc_runsWithin (reg 11)
        (mkBank18 reg regs hIdx qN rem (p0 + 1) 0 0) mm1 pos
      rw [mkBank18_get11 hInj, show p0 + 1 + 1 = p0 + 2 by omega, mkBank18_set11 hInj] at hi2
      have ht2 := primTestMem_runsWithin (reg 11)
        (mkBank18 reg regs hIdx qN rem (p0 + 2) 0 0) mm1 pos
      rw [mkBank18_get11 hInj, hmm1_p2] at ht2
      have helse : (SubTM.ite (primTestMem (reg 11)) (predReg (reg 8)) SubTM.skip).RunsWithin
          (20 * (K + 4) * S ^ 2)
          (-1) (rmTape (mkBank18 reg regs hIdx qN rem (p0 + 2) 0 0) mm1 pos) (-1)
          (rmTape (mkBank18 reg regs hIdx1 qN rem (p0 + 2) 0 0) mm1 pos) := by
        cases hb2 : mm (p0 + 2)
        · rw [hb2] at ht2
          have hsk := SubTM.skip_runsWithin (-1)
            (rmTape (mkBank18 reg regs hIdx qN rem (p0 + 2) 0 0) mm1 pos)
          have hh : hIdx1 = hIdx := by dsimp only [hIdx1]; rw [hb1, hb2]; simp
          rw [hh]
          refine (SubTM.ite_runsWithin_false ht2 hsk).monoTo (20 * (K + 4) * S ^ 2) ?_
          rw [add_zero]
          have hle : p0 + 2 + 1 ≤ S ^ 2 := le_trans (by dsimp only [S]; omega) hS12
          exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
        · rw [hb2] at ht2
          have hpr := predReg_runsWithin (reg 8)
            (mkBank18 reg regs hIdx qN rem (p0 + 2) 0 0) mm1 pos
          rw [mkBank18_get8 hInj, mkBank18_set8 hInj] at hpr
          have hh : hIdx1 = hIdx - 1 := by dsimp only [hIdx1]; rw [hb1, hb2]; simp
          rw [hh]
          refine (SubTM.ite_runsWithin_true ht2 hpr).monoTo (20 * (K + 4) * S ^ 2) ?_
          have h1 : 6 * (p0 + 2 + 1) + 6 * (hIdx + 1) ≤ 20 * S ^ 2 := by
            have : p0 + hIdx + 4 ≤ S := by dsimp only [S]; omega
            omega
          have hm := Nat.mul_le_mul_left (K + 4) h1
          have hL : 6 * (K + 4) * (p0 + 2 + 1) + 6 * (K + 4) * (hIdx + 1) =
              (K + 4) * (6 * (p0 + 2 + 1) + 6 * (hIdx + 1)) := by ring
          have hR : (K + 4) * (20 * S ^ 2) = 20 * (K + 4) * S ^ 2 := by generalize S ^ 2 = Z; ring
          omega
      have hbr := SubTM.ite_runsWithin_false (St := primInc (reg 8)) ht1
        (SubTM.seq_runsWithin hi2 helse)
      have hclr := clearReg_runsWithin (reg 11)
        (mkBank18 reg regs hIdx1 qN rem (p0 + 2) 0 0) mm1 pos
      rw [mkBank18_get11 hInj, mkBank18_set11 hInj] at hclr
      refine (SubTM.seq_runsWithin hbr hclr).monoTo (70 * (K + 4) * S ^ 2) ?_
      have h1 : (6 * (p0 + 1 + 1) + (6 * (p0 + 2) + 20 * S ^ 2)) +
          6 * (p0 + 2 + 1) ^ 2 ≤ 70 * S ^ 2 := by
        have hA : p0 + 2 ≤ S ^ 2 := le_trans (by dsimp only [S]; omega) hS12
        have hB : (p0 + 2 + 1) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by dsimp only [S]; omega) 2
        omega
      have hm := Nat.mul_le_mul_left (K + 4) h1
      have hL : (6 * (K + 4) * (p0 + 1 + 1) +
          (6 * (K + 4) * (p0 + 2) + 20 * (K + 4) * S ^ 2)) +
          6 * (K + 4) * (p0 + 2 + 1) ^ 2 =
          (K + 4) * ((6 * (p0 + 1 + 1) + (6 * (p0 + 2) + 20 * S ^ 2)) +
            6 * (p0 + 2 + 1) ^ 2) := by generalize S ^ 2 = Z; ring
      have hR : (K + 4) * (70 * S ^ 2) = 70 * (K + 4) * S ^ 2 := by generalize S ^ 2 = Z; ring
      omega
    · rw [hb1] at ht1
      have hi8 := primInc_runsWithin (reg 8)
        (mkBank18 reg regs hIdx qN rem (p0 + 1) 0 0) mm1 pos
      rw [mkBank18_get8 hInj, mkBank18_set8 hInj] at hi8
      have hh : hIdx1 = hIdx + 1 := by dsimp only [hIdx1]; rw [hb1]; simp
      rw [hh]
      have hbr := SubTM.ite_runsWithin_true
        (Sf := (primInc (reg 11)).seq
          (SubTM.ite (primTestMem (reg 11)) (predReg (reg 8)) SubTM.skip)) ht1 hi8
      have hclr := clearReg_runsWithin (reg 11)
        (mkBank18 reg regs (hIdx + 1) qN rem (p0 + 1) 0 0) mm1 pos
      rw [mkBank18_get11 hInj, mkBank18_set11 hInj] at hclr
      refine (SubTM.seq_runsWithin hbr hclr).monoTo (70 * (K + 4) * S ^ 2) ?_
      have h1 : (6 * (p0 + 1 + 1) + 6 * (hIdx + 1)) + 6 * (p0 + 1 + 1) ^ 2 ≤ 70 * S ^ 2 := by
        have hA : p0 + hIdx + 3 ≤ S ^ 2 := le_trans (by dsimp only [S]; omega) hS12
        have hB : (p0 + 1 + 1) ^ 2 ≤ S ^ 2 :=
          Nat.pow_le_pow_left (by dsimp only [S]; omega) 2
        omega
      have hm := Nat.mul_le_mul_left (K + 4) h1
      have hL : (6 * (K + 4) * (p0 + 1 + 1) + 6 * (K + 4) * (hIdx + 1)) +
          6 * (K + 4) * (p0 + 1 + 1) ^ 2 =
          (K + 4) * ((6 * (p0 + 1 + 1) + 6 * (hIdx + 1)) + 6 * (p0 + 1 + 1) ^ 2) := by ring
      have hR : (K + 4) * (70 * S ^ 2) = 70 * (K + 4) * S ^ 2 := by generalize S ^ 2 = Z; ring
      omega
  refine (SubTM.seq_runsWithin hw1 (SubTM.seq_runsWithin hw2 hw34)).monoTo
    (100 * (K + 4) * S ^ 2) ?_
  have hc : ∀ c : ℕ, c * (K + 4) * S ^ 2 = c * ((K + 4) * S ^ 2) := fun c => by
    generalize S ^ 2 = Z; ring
  simp only [hc]
  generalize (K + 4) * S ^ 2 = Z
  omega

attribute [irreducible] simDecodedWriteMoveSubTM

/-- Complete single simulated step of `decodedDetTM Q hQ qStart qAcc mem₀ tabOff`. -/
def simDecodedStepSubTM {K : ℕ} (reg : Fin 18 → Fin K) : SubTM :=
  (simDecodedAddrSubTM reg).seq
    ((simDecodedScanStateSubTM reg).seq (simDecodedWriteMoveSubTM reg))

private theorem simDecodedStepSubTM_runsWithin {K : ℕ} {reg : Fin 18 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mem₀ : ℕ → Bool) (pos : ℕ → Bool)
    (n simOff T_sim tabOff Q qStart qAcc t rem : ℕ) (hQ : 0 < Q) (ht : t < T_sim)
    (h4 : regs (reg 4) = tabOff) (h5 : regs (reg 5) = Q)
    (hZero : ∀ i : Fin 18, 8 ≤ i.val → regs (reg i) = 0)
    (hDisjTab : tabOff + 2 * Q * (Q + 3) ≤ simOff ∨
      simOff + (2 * T_sim + n + 2) ≤ tabOff)
    (x : Bits n) :
    let M := decodedDetTM Q hQ qStart qAcc mem₀ tabOff
    let cfg := M.run t (M.initConfig x)
    let cfg1 := M.run (t + 1) (M.initConfig x)
    (simDecodedStepSubTM reg).RunsWithin
      (8000 * (K + 4) * (simOff + 2 * T_sim + tabOff + 3 * Q ^ 2 + 100) ^ 3)
      (-1)
      (rmTape (mkBank18 reg regs (simOff + ((T_sim : ℤ) + cfg.head).toNat)
        cfg.state.val rem 0 0 0) (simMemAt M x mem₀ simOff T_sim t) pos)
      (-1)
      (rmTape (mkBank18 reg regs (simOff + ((T_sim : ℤ) + cfg1.head).toNat)
        cfg1.state.val rem 0 0 0) (simMemAt M x mem₀ simOff T_sim (t + 1)) pos) := by
  intro M cfg cfg1
  let B := simOff + 2 * T_sim + tabOff + 3 * Q ^ 2 + 100
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hB23 : B ^ 2 ≤ B ^ 3 := by
    have : B ^ 2 * 1 ≤ B ^ 2 * B := Nat.mul_le_mul_left (B ^ 2) hB1
    have hp : B ^ 2 * B = B ^ 3 := by generalize B = X; ring
    omega
  let mm := simMemAt M x mem₀ simOff T_sim t
  let hIdx := simOff + ((T_sim : ℤ) + cfg.head).toNat
  have hhIdx_le : hIdx ≤ simOff + 2 * T_sim := simHeadIdx_le M x simOff T_sim t (by omega)
  have hhIdx_pos : 0 < hIdx := simHeadIdx_pos M x simOff T_sim t ht
  have hcell : mm hIdx = cfg.tape cfg.head := simMemAt_read_head M x mem₀ simOff T_sim t ht
  let e := 2 * cfg.state.val + (if mm hIdx then 1 else 0)
  have hq_lt : cfg.state.val < Q := cfg.state.isLt
  have he_lt : e < 2 * Q := by
    dsimp only [e]; split_ifs <;> omega
  let entryOff := tabOff + e * (Q + 3)
  have hentry_bound : e * (Q + 3) + (Q + 3) ≤ 2 * Q * (Q + 3) := by
    have h1 : (e + 1) * (Q + 3) ≤ (2 * Q) * (Q + 3) := Nat.mul_le_mul_right _ he_lt
    have h2 : (e + 1) * (Q + 3) = e * (Q + 3) + (Q + 3) := by ring
    omega
  have hQ2_bound : 2 * Q * (Q + 3) ≤ 3 * Q ^ 2 + 36 := by
    have hm : 2 * Q * (Q + 3) = 2 * (Q * Q) + 6 * Q := by ring
    have hqq : Q * Q = Q ^ 2 := by generalize Q = X; ring
    by_cases hQ6 : Q ≤ 6
    · omega
    · have h6Q : 6 * Q ≤ Q * Q := Nat.mul_le_mul_right Q (by omega)
      omega
  have hmm_tab : ∀ i < 2 * Q * (Q + 3), mm (tabOff + i) = mem₀ (tabOff + i) := by
    intro i hi
    exact simMemAt_outside M x mem₀ simOff T_sim t (tabOff + i) (by
      rcases hDisjTab with hd | hd <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
  have h1 := (simDecodedAddrSubTM_runsWithin hInj regs mm pos tabOff Q hIdx cfg.state.val rem
    cfg.state.isLt h4 h5 hZero).monoTo (4000 * (K + 4) * B ^ 3) (by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [B]; omega) 3))
  have h2 := (simDecodedScanStateSubTM_runsWithin hInj regs mm pos Q hIdx cfg.state.val rem
    entryOff hQ cfg.state.isLt h5 hZero).monoTo (1000 * (K + 4) * B ^ 3) (by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [entryOff, B]; omega) 3))
  have hentry_eq : entryOff =
      tabOff + (2 * cfg.state.val + (if cfg.tape cfg.head then 1 else 0)) * (Q + 3) := by
    dsimp only [entryOff, e]; simp only [hcell]
  have hqN_eq : decodedNextState mm entryOff Q = cfg1.state.val := by
    have hcongr : ∀ u ≤ Q, decodedNextState mm entryOff u = decodedNextState mem₀ entryOff u := by
      intro u
      induction u with
      | zero => intro _; rfl
      | succ u ih =>
        intro hu
        dsimp only [decodedNextState]
        have hbit : mm (entryOff + u) = mem₀ (entryOff + u) := by
          have : entryOff + u = tabOff + (e * (Q + 3) + u) := by dsimp only [entryOff]; omega
          rw [this]; exact hmm_tab _ (by omega)
        rw [hbit, ih (by omega)]
    rw [hcongr Q le_rfl, hentry_eq]; rfl
  rw [hqN_eq] at h2
  have hNe1 : hIdx ≠ entryOff + Q + 1 := by
    have hhb := M.run_head_bound x t
    have : simOff ≤ hIdx ∧ hIdx < simOff + (2 * T_sim + n + 2) := by dsimp only [hIdx]; omega
    rcases hDisjTab with hd | hd <;> (dsimp only [entryOff]; omega)
  have hNe2 : hIdx ≠ entryOff + Q + 2 := by
    have hhb := M.run_head_bound x t
    have : simOff ≤ hIdx ∧ hIdx < simOff + (2 * T_sim + n + 2) := by dsimp only [hIdx]; omega
    rcases hDisjTab with hd | hd <;> (dsimp only [entryOff]; omega)
  have h3 := (simDecodedWriteMoveSubTM_runsWithin hInj regs mm pos hIdx cfg1.state.val rem
    (entryOff + Q) hNe1 hNe2).monoTo (100 * (K + 4) * B ^ 3) (by
      have hle : (entryOff + Q + hIdx + 6) ^ 2 ≤ B ^ 3 :=
        le_trans (Nat.pow_le_pow_left (by dsimp only [entryOff, B]; omega) 2) hB23
      exact Nat.mul_le_mul_left _ hle)
  have hw_bit : mm (entryOff + Q) =
      (M.delta cfg.state (cfg.tape cfg.head)).2.1 := by
    have : entryOff + Q = tabOff + (e * (Q + 3) + Q) := by dsimp only [entryOff]; omega
    rw [this, hmm_tab _ (by omega)]
    dsimp only [M, decodedDetTM, e]; rw [hcell, Nat.add_assoc]
  have hm1_bit : mm (entryOff + Q + 1) = mem₀ (entryOff + Q + 1) := by
    have : entryOff + Q + 1 = tabOff + (e * (Q + 3) + (Q + 1)) := by dsimp only [entryOff]; omega
    rw [this]; exact hmm_tab _ (by omega)
  have hm2_bit : mm (entryOff + Q + 2) = mem₀ (entryOff + Q + 2) := by
    have : entryOff + Q + 2 = tabOff + (e * (Q + 3) + (Q + 2)) := by dsimp only [entryOff]; omega
    rw [this]; exact hmm_tab _ (by omega)
  have hmem_step : updateMem mm hIdx (mm (entryOff + Q)) =
      simMemAt M x mem₀ simOff T_sim (t + 1) := by
    rw [hw_bit]; exact simMemAt_step M x mem₀ simOff T_sim t ht
  have hmv_eq : (M.delta cfg.state (cfg.tape cfg.head)).2.2 =
      (if mem₀ (entryOff + Q + 1) then (1 : ℤ) else if mem₀ (entryOff + Q + 2) then -1 else 0) := by
    rw [hentry_eq]; rfl
  have hhead_step : (if mm (entryOff + Q + 1) then hIdx + 1
      else if mm (entryOff + Q + 2) then hIdx - 1 else hIdx) =
      simOff + ((T_sim : ℤ) + cfg1.head).toNat := by
    rw [hm1_bit, hm2_bit]
    have hhb : -(t : ℤ) ≤ cfg.head ∧ cfg.head ≤ (t : ℤ) := M.run_head_bound x t
    have hc1 : cfg1.head = cfg.head + (M.delta cfg.state (cfg.tape cfg.head)).2.2 := rfl
    rw [hc1, hmv_eq]
    dsimp only [hIdx]
    by_cases b1 : mem₀ (entryOff + Q + 1)
    · simp only [b1, ↓reduceIte]; omega
    · by_cases b2 : mem₀ (entryOff + Q + 2)
      · simp only [b1, b2, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [b1, b2, Bool.false_eq_true, ↓reduceIte]; omega
  rw [hmem_step, hhead_step] at h3
  refine (SubTM.seq_runsWithin h1 (SubTM.seq_runsWithin h2 h3)).monoTo
    (8000 * (K + 4) * B ^ 3) ?_
  have hc : ∀ c : ℕ, c * (K + 4) * B ^ 3 = c * ((K + 4) * B ^ 3) := fun c => by
    generalize B ^ 3 = Z; ring
  simp only [hc]
  generalize (K + 4) * B ^ 3 = Z
  omega

attribute [irreducible] simDecodedStepSubTM

/-- Setup sub-program for `simDecodedDetTMTestTM`. -/
def simDecodedSetupSubTM {K : ℕ} (reg : Fin 18 → Fin K) : SubTM :=
  (copyReg (reg 3) (reg 11) (reg 17)).seq
    ((doubleReg (reg 11) (reg 16) (reg 17)).seq
      ((addIntoReg (reg 1) (reg 11) (reg 17)).seq
        ((incConst (reg 11) 2).seq
          ((clearMemSliceSubTM (reg 2) (reg 11) (reg 14) (reg 15) (reg 17)).seq
            ((clearReg (reg 11)).seq
              ((addReg (reg 2) (reg 3) (reg 8) (reg 17)).seq
                ((copyMemSliceSubTM (reg 0) (reg 8) (reg 1)
                    (reg 14) (reg 15) (reg 16) (reg 17)).seq
                  ((SubTM.ite (testRegLt (reg 6) (reg 5) (reg 14) (reg 15) (reg 16))
                      (copyReg (reg 6) (reg 9) (reg 17))
                      (clearReg (reg 9))).seq
                    (copyReg (reg 3) (reg 10) (reg 17))))))))))

private theorem simDecodedSetupSubTM_runsWithin {K : ℕ} {reg : Fin 18 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mem₀ : ℕ → Bool) (pos : ℕ → Bool)
    (inOff n simOff T_sim Q qStart qAcc tabOff : ℕ) (hQ : 0 < Q)
    (h0 : regs (reg 0) = inOff) (h1 : regs (reg 1) = n)
    (h2 : regs (reg 2) = simOff) (h3 : regs (reg 3) = T_sim)
    (h5 : regs (reg 5) = Q) (h6 : regs (reg 6) = qStart)
    (hZero : ∀ i : Fin 18, 8 ≤ i.val → regs (reg i) = 0)
    (hDisjIn : inOff + n ≤ simOff ∨ simOff + (2 * T_sim + n + 2) ≤ inOff)
    (x : Bits n) (hIn : ∀ i : Fin n, mem₀ (inOff + i.val) = x i) :
    let M := decodedDetTM Q hQ qStart qAcc mem₀ tabOff
    (simDecodedSetupSubTM reg).RunsWithin
      (4000 * (K + 4) * (inOff + n + simOff + 2 * T_sim + Q + qStart + 10) ^ 2)
      (-1) (rmTape regs mem₀ pos) (-1)
      (rmTape (mkBank18 reg regs (simOff + T_sim) M.startState.val T_sim 0 0 0)
        (simMemAt M x mem₀ simOff T_sim 0) pos) := by
  intro M
  let P := inOff + n + simOff + 2 * T_sim + Q + qStart + 10
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  have hP12 : P ≤ P ^ 2 := by
    have : P * 1 ≤ P * P := Nat.mul_le_mul_left P hP1
    have hp : P * P = P ^ 2 := by generalize P = X; ring
    omega
  have hinit_bk : regs = mkBank18 reg regs 0 0 0 0 0 0 := (mkBank18_zero regs hZero).symm
  have hs1 : (copyReg (reg 3) (reg 11) (reg 17)).RunsWithin (100 * (K + 4) * P ^ 2)
      (-1) (rmTape regs mem₀ pos) (-1)
      (rmTape (mkBank18 reg regs 0 0 0 T_sim 0 0) mem₀ pos) := by
    have h := copyReg_runsWithin (regNe18 hInj 3 11) (regNe18 hInj 3 17) (regNe18 hInj 11 17)
      (mkBank18 reg regs 0 0 0 0 0 0) mem₀ pos
    rw [mkBank18_in hInj _ _ _ _ _ _ _ 3 (by decide), h3, mkBank18_get11 hInj,
        mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide), mkBank18_set11 hInj,
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide), ← hinit_bk] at h
    refine h.monoTo (100 * (K + 4) * P ^ 2) ?_
    have hle : (T_sim + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs2 : (doubleReg (reg 11) (reg 16) (reg 17)).RunsWithin (400 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank18 reg regs 0 0 0 T_sim 0 0) mem₀ pos) (-1)
      (rmTape (mkBank18 reg regs 0 0 0 (2 * T_sim) 0 0) mem₀ pos) := by
    have h := doubleReg_runsWithin (regNe18 hInj 11 16) (regNe18 hInj 11 17) (regNe18 hInj 16 17)
      (mkBank18 reg regs 0 0 0 T_sim 0 0) mem₀ pos
    rw [mkBank18_get11 hInj, mkBank18_z hInj hZero _ _ _ _ _ _ 16 (by decide),
        mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide), mkBank18_set11 hInj,
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 16 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at h
    refine h.monoTo (400 * (K + 4) * P ^ 2) ?_
    have hle : (2 * T_sim + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs3 : (addIntoReg (reg 1) (reg 11) (reg 17)).RunsWithin (100 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank18 reg regs 0 0 0 (2 * T_sim) 0 0) mem₀ pos) (-1)
      (rmTape (mkBank18 reg regs 0 0 0 (2 * T_sim + n) 0 0) mem₀ pos) := by
    have h := addIntoReg_runsWithin (regNe18 hInj 1 11) (regNe18 hInj 1 17) (regNe18 hInj 11 17)
      (mkBank18 reg regs 0 0 0 (2 * T_sim) 0 0) mem₀ pos
    rw [mkBank18_in hInj _ _ _ _ _ _ _ 1 (by decide), h1, mkBank18_get11 hInj,
        mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide), mkBank18_set11 hInj,
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at h
    refine h.monoTo (100 * (K + 4) * P ^ 2) ?_
    have hle : (n + 2 * T_sim + 0 + 2) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs4 : (incConst (reg 11) 2).RunsWithin (100 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank18 reg regs 0 0 0 (2 * T_sim + n) 0 0) mem₀ pos) (-1)
      (rmTape (mkBank18 reg regs 0 0 0 (2 * T_sim + n + 2) 0 0) mem₀ pos) := by
    have h := incConst_runsWithin (reg 11) 2
      (mkBank18 reg regs 0 0 0 (2 * T_sim + n) 0 0) mem₀ pos
    rw [mkBank18_get11 hInj, mkBank18_set11 hInj] at h
    refine h.monoTo (100 * (K + 4) * P ^ 2) ?_
    have hle : 2 * T_sim + n + 2 + 1 ≤ P ^ 2 := le_trans (by dsimp only [P]; omega) hP12
    have h18 : 6 * (K + 4) * (2 + 1) * (2 * T_sim + n + 2 + 1) =
        18 * (K + 4) * (2 * T_sim + n + 2 + 1) := by ring
    rw [h18]
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  let mm1 := clearSliceMem mem₀ simOff (2 * T_sim + n + 2)
  have hs5 : (clearMemSliceSubTM (reg 2) (reg 11) (reg 14) (reg 15) (reg 17)).RunsWithin
      (300 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank18 reg regs 0 0 0 (2 * T_sim + n + 2) 0 0) mem₀ pos) (-1)
      (rmTape (mkBank18 reg regs 0 0 0 (2 * T_sim + n + 2) 0 0) mm1 pos) := by
    have h := clearMemSliceSubTM_runsWithin
      (regNe18 hInj 2 14) (regNe18 hInj 2 17)
      (regNe18 hInj 11 14) (regNe18 hInj 11 15) (regNe18 hInj 11 17)
      (regNe18 hInj 14 15) (regNe18 hInj 14 17) (regNe18 hInj 15 17)
      (mkBank18 reg regs 0 0 0 (2 * T_sim + n + 2) 0 0) mem₀ pos
    rw [mkBank18_in hInj _ _ _ _ _ _ _ 2 (by decide), h2, mkBank18_get11 hInj,
        mkBank18_z hInj hZero _ _ _ _ _ _ 14 (by decide),
        mkBank18_z hInj hZero _ _ _ _ _ _ 15 (by decide),
        mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 14 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 15 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at h
    refine h.monoTo (300 * (K + 4) * P ^ 2) ?_
    have hle : (simOff + (2 * T_sim + n + 2) + 0 + 0 + 0 + 4) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs6 : (clearReg (reg 11)).RunsWithin (100 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank18 reg regs 0 0 0 (2 * T_sim + n + 2) 0 0) mm1 pos) (-1)
      (rmTape (mkBank18 reg regs 0 0 0 0 0 0) mm1 pos) := by
    have h := clearReg_runsWithin (reg 11)
      (mkBank18 reg regs 0 0 0 (2 * T_sim + n + 2) 0 0) mm1 pos
    rw [mkBank18_get11 hInj, mkBank18_set11 hInj] at h
    refine h.monoTo (100 * (K + 4) * P ^ 2) ?_
    have hle : (2 * T_sim + n + 2 + 1) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs7 : (addReg (reg 2) (reg 3) (reg 8) (reg 17)).RunsWithin (400 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank18 reg regs 0 0 0 0 0 0) mm1 pos) (-1)
      (rmTape (mkBank18 reg regs (simOff + T_sim) 0 0 0 0 0) mm1 pos) := by
    have h := addReg_runsWithin
      (regNe18 hInj 2 8) (regNe18 hInj 2 17) (regNe18 hInj 3 8) (regNe18 hInj 3 17)
      (regNe18 hInj 8 17) (mkBank18 reg regs 0 0 0 0 0 0) mm1 pos
    rw [mkBank18_in hInj _ _ _ _ _ _ _ 2 (by decide), h2,
        mkBank18_in hInj _ _ _ _ _ _ _ 3 (by decide), h3,
        mkBank18_get8 hInj, mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide),
        mkBank18_set8 hInj, mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at h
    refine h.monoTo (400 * (K + 4) * P ^ 2) ?_
    have hle : (simOff + T_sim + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  have hs8 : (copyMemSliceSubTM (reg 0) (reg 8) (reg 1)
      (reg 14) (reg 15) (reg 16) (reg 17)).RunsWithin (400 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank18 reg regs (simOff + T_sim) 0 0 0 0 0) mm1 pos) (-1)
      (rmTape (mkBank18 reg regs (simOff + T_sim) 0 0 0 0 0)
        (simMemAt M x mem₀ simOff T_sim 0) pos) := by
    have h := copyMemSliceSubTM_runsWithin
      (regNe18 hInj 0 14) (regNe18 hInj 0 17)
      (regNe18 hInj 8 14) (regNe18 hInj 8 15) (regNe18 hInj 8 17)
      (regNe18 hInj 1 14) (regNe18 hInj 1 15) (regNe18 hInj 1 16) (regNe18 hInj 1 17)
      (regNe18 hInj 14 15) (regNe18 hInj 14 16) (regNe18 hInj 14 17)
      (regNe18 hInj 15 16) (regNe18 hInj 15 17) (regNe18 hInj 16 17)
      (mkBank18 reg regs (simOff + T_sim) 0 0 0 0 0) mm1 pos
      (by
        rw [mkBank18_in hInj _ _ _ _ _ _ _ 0 (by decide), h0,
            mkBank18_in hInj _ _ _ _ _ _ _ 1 (by decide), h1, mkBank18_get8 hInj]
        rcases hDisjIn with hd | hd <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    rw [mkBank18_in hInj _ _ _ _ _ _ _ 0 (by decide), h0,
        mkBank18_in hInj _ _ _ _ _ _ _ 1 (by decide), h1,
        mkBank18_get8 hInj,
        mkBank18_z hInj hZero _ _ _ _ _ _ 14 (by decide),
        mkBank18_z hInj hZero _ _ _ _ _ _ 15 (by decide),
        mkBank18_z hInj hZero _ _ _ _ _ _ 16 (by decide),
        mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 14 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 15 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 16 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at h
    have hmem0 : memCopySlice mm1 inOff (simOff + T_sim) n =
        simMemAt M x mem₀ simOff T_sim 0 :=
      simInitMem_eq_simMemAt_zero M x mem₀ inOff simOff T_sim hDisjIn hIn
    rw [hmem0] at h
    refine h.monoTo (400 * (K + 4) * P ^ 2) ?_
    have hle : (inOff + (simOff + T_sim) + n + 0 + 0 + 0 + 0 + 4) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  let mm0' := simMemAt M x mem₀ simOff T_sim 0
  have hs9 : (SubTM.ite (testRegLt (reg 6) (reg 5) (reg 14) (reg 15) (reg 16))
      (copyReg (reg 6) (reg 9) (reg 17)) (clearReg (reg 9))).RunsWithin
      (400 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank18 reg regs (simOff + T_sim) 0 0 0 0 0) mm0' pos) (-1)
      (rmTape (mkBank18 reg regs (simOff + T_sim) M.startState.val 0 0 0 0) mm0' pos) := by
    have ht := testRegLt_runsWithin
      (regNe18 hInj 6 14) (regNe18 hInj 6 15) (regNe18 hInj 6 16)
      (regNe18 hInj 5 14) (regNe18 hInj 5 16)
      (regNe18 hInj 14 15) (regNe18 hInj 14 16) (regNe18 hInj 15 16)
      (mkBank18 reg regs (simOff + T_sim) 0 0 0 0 0) mm0' pos
    rw [mkBank18_in hInj _ _ _ _ _ _ _ 6 (by decide), h6,
        mkBank18_in hInj _ _ _ _ _ _ _ 5 (by decide), h5,
        mkBank18_z hInj hZero _ _ _ _ _ _ 14 (by decide),
        mkBank18_z hInj hZero _ _ _ _ _ _ 15 (by decide),
        mkBank18_z hInj hZero _ _ _ _ _ _ 16 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 14 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 15 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 16 (by decide)] at ht
    by_cases hlt : qStart < Q
    · rw [decide_eq_true hlt] at ht
      have hcp := copyReg_runsWithin (regNe18 hInj 6 9) (regNe18 hInj 6 17) (regNe18 hInj 9 17)
        (mkBank18 reg regs (simOff + T_sim) 0 0 0 0 0) mm0' pos
      rw [mkBank18_in hInj _ _ _ _ _ _ _ 6 (by decide), h6, mkBank18_get9 hInj,
          mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide), mkBank18_set9 hInj,
          mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at hcp
      have hst : M.startState.val = qStart := by dsimp only [M, decodedDetTM]; simp [hlt]
      rw [hst]
      refine (SubTM.ite_runsWithin_true ht hcp).monoTo (400 * (K + 4) * P ^ 2) ?_
      have h1 : 162 * (qStart + Q + 0 + 0 + 0 + 2) ^ 2 + 66 * (qStart + 0 + 0 + 2) ^ 2 ≤
          400 * P ^ 2 := by
        have hA : (qStart + Q + 0 + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
          Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
        have hB : (qStart + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
          Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
        omega
      have hm := Nat.mul_le_mul_left (K + 4) h1
      have hL : 162 * (K + 4) * (qStart + Q + 0 + 0 + 0 + 2) ^ 2 +
          66 * (K + 4) * (qStart + 0 + 0 + 2) ^ 2 =
          (K + 4) * (162 * (qStart + Q + 0 + 0 + 0 + 2) ^ 2 +
            66 * (qStart + 0 + 0 + 2) ^ 2) := by ring
      have hR : (K + 4) * (400 * P ^ 2) = 400 * (K + 4) * P ^ 2 := by generalize P ^ 2 = Z; ring
      omega
    · rw [decide_eq_false hlt] at ht
      have hclr := clearReg_runsWithin (reg 9)
        (mkBank18 reg regs (simOff + T_sim) 0 0 0 0 0) mm0' pos
      rw [mkBank18_get9 hInj, mkBank18_set9 hInj] at hclr
      have hst : M.startState.val = 0 := by dsimp only [M, decodedDetTM]; simp [hlt]
      rw [hst]
      refine (SubTM.ite_runsWithin_false ht hclr).monoTo (400 * (K + 4) * P ^ 2) ?_
      have h1 : 162 * (qStart + Q + 0 + 0 + 0 + 2) ^ 2 + 6 * (0 + 1) ^ 2 ≤ 400 * P ^ 2 := by
        have hA : (qStart + Q + 0 + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
          Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
        have hB : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP1
        omega
      have hm := Nat.mul_le_mul_left (K + 4) h1
      have hL : 162 * (K + 4) * (qStart + Q + 0 + 0 + 0 + 2) ^ 2 +
          6 * (K + 4) * (0 + 1) ^ 2 =
          (K + 4) * (162 * (qStart + Q + 0 + 0 + 0 + 2) ^ 2 + 6 * (0 + 1) ^ 2) := by ring
      have hR : (K + 4) * (400 * P ^ 2) = 400 * (K + 4) * P ^ 2 := by generalize P ^ 2 = Z; ring
      omega
  have hs10 : (copyReg (reg 3) (reg 10) (reg 17)).RunsWithin (100 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank18 reg regs (simOff + T_sim) M.startState.val 0 0 0 0) mm0' pos) (-1)
      (rmTape (mkBank18 reg regs (simOff + T_sim) M.startState.val T_sim 0 0 0) mm0' pos) := by
    have h := copyReg_runsWithin (regNe18 hInj 3 10) (regNe18 hInj 3 17) (regNe18 hInj 10 17)
      (mkBank18 reg regs (simOff + T_sim) M.startState.val 0 0 0 0) mm0' pos
    rw [mkBank18_in hInj _ _ _ _ _ _ _ 3 (by decide), h3, mkBank18_get10 hInj,
        mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide), mkBank18_set10 hInj,
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at h
    refine h.monoTo (100 * (K + 4) * P ^ 2) ?_
    have hle : (T_sim + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega))
  refine (SubTM.seq_runsWithin hs1 (SubTM.seq_runsWithin hs2 (SubTM.seq_runsWithin hs3
    (SubTM.seq_runsWithin hs4 (SubTM.seq_runsWithin hs5 (SubTM.seq_runsWithin hs6
    (SubTM.seq_runsWithin hs7 (SubTM.seq_runsWithin hs8
    (SubTM.seq_runsWithin hs9 hs10))))))))).monoTo (4000 * (K + 4) * P ^ 2) ?_
  have hc : ∀ c : ℕ, c * (K + 4) * P ^ 2 = c * ((K + 4) * P ^ 2) := fun c => by
    generalize P ^ 2 = Z; ring
  simp only [hc]
  generalize (K + 4) * P ^ 2 = Z
  omega

attribute [irreducible] simDecodedSetupSubTM

/-- Final accept-check & register-cleanup `TestTM` for `simDecodedDetTMTestTM`. -/
def simDecodedFinishTestTM {K : ℕ} (reg : Fin 18 → Fin K) : TestTM :=
  ((SubTM.ite (testRegLt (reg 7) (reg 5) (reg 14) (reg 15) (reg 16))
      (copyReg (reg 7) (reg 11) (reg 17))
      (clearReg (reg 11))).seqTest
    (testRegEq (reg 9) (reg 11) (reg 14) (reg 15) (reg 16))).cleanup
    ((clearReg (reg 8)).seq ((clearReg (reg 9)).seq (clearReg (reg 11))))

private theorem simDecodedFinishTestTM_runsWithin {K : ℕ} {reg : Fin 18 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mmF : ℕ → Bool) (pos : ℕ → Bool)
    (hIdxF qF Q qAcc : ℕ) (hqF : qF < Q)
    (h5 : regs (reg 5) = Q) (h7 : regs (reg 7) = qAcc)
    (hZero : ∀ i : Fin 18, 8 ≤ i.val → regs (reg i) = 0) :
    let accVal := if qAcc < Q then qAcc else 0
    (simDecodedFinishTestTM reg).RunsWithin
      (1000 * (K + 4) * (hIdxF + Q + qAcc + 10) ^ 2)
      (-1) (rmTape (mkBank18 reg regs hIdxF qF 0 0 0 0) mmF pos)
      (decide (qF = accVal)) (-1) (rmTape regs mmF pos) := by
  intro accVal
  let P := hIdxF + Q + qAcc + 10
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  have ha1 : (SubTM.ite (testRegLt (reg 7) (reg 5) (reg 14) (reg 15) (reg 16))
      (copyReg (reg 7) (reg 11) (reg 17)) (clearReg (reg 11))).RunsWithin
      (400 * (K + 4) * P ^ 2)
      (-1) (rmTape (mkBank18 reg regs hIdxF qF 0 0 0 0) mmF pos) (-1)
      (rmTape (mkBank18 reg regs hIdxF qF 0 accVal 0 0) mmF pos) := by
    have ht := testRegLt_runsWithin
      (regNe18 hInj 7 14) (regNe18 hInj 7 15) (regNe18 hInj 7 16)
      (regNe18 hInj 5 14) (regNe18 hInj 5 16)
      (regNe18 hInj 14 15) (regNe18 hInj 14 16) (regNe18 hInj 15 16)
      (mkBank18 reg regs hIdxF qF 0 0 0 0) mmF pos
    rw [mkBank18_in hInj _ _ _ _ _ _ _ 7 (by decide), h7,
        mkBank18_in hInj _ _ _ _ _ _ _ 5 (by decide), h5,
        mkBank18_z hInj hZero _ _ _ _ _ _ 14 (by decide),
        mkBank18_z hInj hZero _ _ _ _ _ _ 15 (by decide),
        mkBank18_z hInj hZero _ _ _ _ _ _ 16 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 14 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 15 (by decide),
        mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 16 (by decide)] at ht
    by_cases hlt : qAcc < Q
    · rw [decide_eq_true hlt] at ht
      have hcp := copyReg_runsWithin (regNe18 hInj 7 11) (regNe18 hInj 7 17) (regNe18 hInj 11 17)
        (mkBank18 reg regs hIdxF qF 0 0 0 0) mmF pos
      rw [mkBank18_in hInj _ _ _ _ _ _ _ 7 (by decide), h7, mkBank18_get11 hInj,
          mkBank18_z hInj hZero _ _ _ _ _ _ 17 (by decide), mkBank18_set11 hInj,
          mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 17 (by decide)] at hcp
      have hac : accVal = qAcc := by dsimp only [accVal]; simp [hlt]
      rw [hac]
      refine (SubTM.ite_runsWithin_true ht hcp).monoTo (400 * (K + 4) * P ^ 2) ?_
      have h1 : 162 * (qAcc + Q + 0 + 0 + 0 + 2) ^ 2 + 66 * (qAcc + 0 + 0 + 2) ^ 2 ≤
          400 * P ^ 2 := by
        have hA : (qAcc + Q + 0 + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
          Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
        have hB : (qAcc + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
          Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
        omega
      have hm := Nat.mul_le_mul_left (K + 4) h1
      have hL : 162 * (K + 4) * (qAcc + Q + 0 + 0 + 0 + 2) ^ 2 +
          66 * (K + 4) * (qAcc + 0 + 0 + 2) ^ 2 =
          (K + 4) * (162 * (qAcc + Q + 0 + 0 + 0 + 2) ^ 2 +
            66 * (qAcc + 0 + 0 + 2) ^ 2) := by ring
      have hR : (K + 4) * (400 * P ^ 2) = 400 * (K + 4) * P ^ 2 := by generalize P ^ 2 = Z; ring
      omega
    · rw [decide_eq_false hlt] at ht
      have hclr := clearReg_runsWithin (reg 11)
        (mkBank18 reg regs hIdxF qF 0 0 0 0) mmF pos
      rw [mkBank18_get11 hInj, mkBank18_set11 hInj] at hclr
      have hac : accVal = 0 := by dsimp only [accVal]; simp [hlt]
      rw [hac]
      refine (SubTM.ite_runsWithin_false ht hclr).monoTo (400 * (K + 4) * P ^ 2) ?_
      have h1 : 162 * (qAcc + Q + 0 + 0 + 0 + 2) ^ 2 + 6 * (0 + 1) ^ 2 ≤ 400 * P ^ 2 := by
        have hA : (qAcc + Q + 0 + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
          Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
        have hB : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP1
        omega
      have hm := Nat.mul_le_mul_left (K + 4) h1
      have hL : 162 * (K + 4) * (qAcc + Q + 0 + 0 + 0 + 2) ^ 2 +
          6 * (K + 4) * (0 + 1) ^ 2 =
          (K + 4) * (162 * (qAcc + Q + 0 + 0 + 0 + 2) ^ 2 + 6 * (0 + 1) ^ 2) := by ring
      have hR : (K + 4) * (400 * P ^ 2) = 400 * (K + 4) * P ^ 2 := by generalize P ^ 2 = Z; ring
      omega
  have hac_le : accVal ≤ qAcc := by dsimp only [accVal]; split_ifs <;> omega
  have ha2 := testRegEq_runsWithin
    (regNe18 hInj 9 14) (regNe18 hInj 9 15) (regNe18 hInj 9 16)
    (regNe18 hInj 11 14) (regNe18 hInj 11 15) (regNe18 hInj 11 16)
    (regNe18 hInj 14 15) (regNe18 hInj 14 16) (regNe18 hInj 15 16)
    (mkBank18 reg regs hIdxF qF 0 accVal 0 0) mmF pos
  rw [mkBank18_get9 hInj, mkBank18_get11 hInj,
      mkBank18_z hInj hZero _ _ _ _ _ _ 14 (by decide),
      mkBank18_z hInj hZero _ _ _ _ _ _ 15 (by decide),
      mkBank18_z hInj hZero _ _ _ _ _ _ 16 (by decide),
      mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 14 (by decide),
      mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 15 (by decide),
      mkBank18_noop_ge14 hInj hZero _ _ _ _ _ _ 16 (by decide)] at ha2
  have ha2' := ha2.monoTo (350 * (K + 4) * P ^ 2) (by
    have hle : (qF + accVal + 0 + 0 + 0 + 2) ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega)))
  have hc8 := clearReg_runsWithin (reg 8) (mkBank18 reg regs hIdxF qF 0 accVal 0 0) mmF pos
  rw [mkBank18_get8 hInj, mkBank18_set8 hInj] at hc8
  have hc8' := hc8.monoTo (50 * (K + 4) * P ^ 2) (by
    have hle : (hIdxF + 1) ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega)))
  have hc9 := clearReg_runsWithin (reg 9) (mkBank18 reg regs 0 qF 0 accVal 0 0) mmF pos
  rw [mkBank18_get9 hInj, mkBank18_set9 hInj] at hc9
  have hc9' := hc9.monoTo (50 * (K + 4) * P ^ 2) (by
    have hle : (qF + 1) ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega)))
  have hc11 := clearReg_runsWithin (reg 11) (mkBank18 reg regs 0 0 0 accVal 0 0) mmF pos
  rw [mkBank18_get11 hInj, mkBank18_set11 hInj, mkBank18_zero regs hZero] at hc11
  have hc11' := hc11.monoTo (50 * (K + 4) * P ^ 2) (by
    have hle : (accVal + 1) ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
    exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega)))
  refine (TestTM.cleanup_runsWithin (SubTM.seqTest_runsWithin ha1 ha2')
    (SubTM.seq_runsWithin hc8' (SubTM.seq_runsWithin hc9' hc11'))).monoTo
    (1000 * (K + 4) * P ^ 2) ?_
  have hc : ∀ c : ℕ, c * (K + 4) * P ^ 2 = c * ((K + 4) * P ^ 2) := fun c => by
    generalize P ^ 2 = Z; ring
  simp only [hc]
  generalize (K + 4) * P ^ 2 = Z
  omega

attribute [irreducible] simDecodedFinishTestTM

/-- Composable Universal Table-Decoded `DetTM` Simulator (`TestTM`):
simulates `decodedDetTM Q hQ qStart qAcc mem₀ tabOff` for `T_sim = regs (reg 3)` steps on
`inLen = regs (reg 1)` bits at `mem[regs (reg 0) ..]`, preserving `reg 0..7` and zeroing `reg 8..17`! -/
def simDecodedDetTMTestTM {K : ℕ} (reg : Fin 18 → Fin K) : TestTM :=
  ((simDecodedSetupSubTM reg).seq
    (SubTM.whileLoop (primDecTest (reg 10)) (simDecodedStepSubTM reg))).seqTest
    (simDecodedFinishTestTM reg)

theorem simDecodedDetTMTestTM_runsWithin {K : ℕ} {reg : Fin 18 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mem₀ : ℕ → Bool) (pos : ℕ → Bool)
    (inOff n simOff T_sim tabOff Q qStart qAcc : ℕ) (hQ : 0 < Q)
    (h0 : regs (reg 0) = inOff) (h1 : regs (reg 1) = n)
    (h2 : regs (reg 2) = simOff) (h3 : regs (reg 3) = T_sim)
    (h4 : regs (reg 4) = tabOff) (h5 : regs (reg 5) = Q)
    (h6 : regs (reg 6) = qStart) (h7 : regs (reg 7) = qAcc)
    (hZero : ∀ i : Fin 18, 8 ≤ i.val → regs (reg i) = 0)
    (hDisjIn : inOff + n ≤ simOff ∨ simOff + (2 * T_sim + n + 2) ≤ inOff)
    (hDisjTab : tabOff + 2 * Q * (Q + 3) ≤ simOff ∨
      simOff + (2 * T_sim + n + 2) ≤ tabOff)
    (x : Bits n) (hIn : ∀ i : Fin n, mem₀ (inOff + i.val) = x i) :
    let M := decodedDetTM Q hQ qStart qAcc mem₀ tabOff
    (simDecodedDetTMTestTM reg).RunsWithin
      (20000 * (K + 4) *
        (inOff + n + simOff + 2 * T_sim + tabOff + 3 * Q ^ 2 + qStart + qAcc + 120) ^ 4)
      (-1) (rmTape regs mem₀ pos) (M.decides T_sim x) (-1)
      (rmTape regs (simMemAt M x mem₀ simOff T_sim T_sim) pos) := by
  intro M
  let W := inOff + n + simOff + 2 * T_sim + tabOff + 3 * Q ^ 2 + qStart + qAcc + 120
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hW12 : W ≤ W ^ 2 := by
    have : W * 1 ≤ W * W := Nat.mul_le_mul_left W hW1
    have hp : W * W = W ^ 2 := by generalize W = X; ring
    omega
  have hW23 : W ^ 2 ≤ W ^ 3 := by
    have : W ^ 2 * 1 ≤ W ^ 2 * W := Nat.mul_le_mul_left (W ^ 2) hW1
    have hp : W ^ 2 * W = W ^ 3 := by generalize W = X; ring
    omega
  have hW34 : W ^ 3 ≤ W ^ 4 := by
    have : W ^ 3 * 1 ≤ W ^ 3 * W := Nat.mul_le_mul_left (W ^ 3) hW1
    have hp : W ^ 3 * W = W ^ 4 := by generalize W = X; ring
    omega
  have hQ_le_Q2 : Q ≤ 3 * Q ^ 2 := by
    have : Q * 1 ≤ Q * Q := Nat.mul_le_mul_left Q hQ
    have hq2 : Q * Q = Q ^ 2 := by generalize Q = X; ring
    omega
  have hsetup := (simDecodedSetupSubTM_runsWithin hInj regs mem₀ pos
    inOff n simOff T_sim Q qStart qAcc tabOff hQ h0 h1 h2 h3 h5 h6 hZero hDisjIn x hIn).monoTo
    (4000 * (K + 4) * W ^ 4) (by
      have h1 : (inOff + n + simOff + 2 * T_sim + Q + qStart + 10) ^ 2 ≤ W ^ 4 :=
        le_trans (Nat.pow_le_pow_left (by dsimp only [W]; omega) 2) (le_trans hW23 hW34)
      exact Nat.mul_le_mul_left _ h1)
  have hloop : ∀ (rem : ℕ), rem ≤ T_sim →
      let t := T_sim - rem
      let cfg := M.run t (M.initConfig x)
      let cfgF := M.run T_sim (M.initConfig x)
      (SubTM.whileLoop (primDecTest (reg 10)) (simDecodedStepSubTM reg)).RunsWithin
        (9000 * (K + 4) * (rem + 1) * W ^ 3)
        (-1)
        (rmTape (mkBank18 reg regs (simOff + ((T_sim : ℤ) + cfg.head).toNat)
          cfg.state.val rem 0 0 0) (simMemAt M x mem₀ simOff T_sim t) pos)
        (-1)
        (rmTape (mkBank18 reg regs (simOff + ((T_sim : ℤ) + cfgF.head).toNat)
          cfgF.state.val 0 0 0 0) (simMemAt M x mem₀ simOff T_sim T_sim) pos) := by
    intro rem
    induction rem with
    | zero =>
      intro _; dsimp only; simp only [Nat.sub_zero]
      let cfgF := M.run T_sim (M.initConfig x)
      have hd := primDecTest_runsWithin_zero (reg 10)
        (mkBank18 reg regs (simOff + ((T_sim : ℤ) + cfgF.head).toNat) cfgF.state.val 0 0 0 0)
        (simMemAt M x mem₀ simOff T_sim T_sim) pos (mkBank18_get10 hInj _ _ _ _ _ _ _)
      refine (SubTM.whileLoop_runsWithin_false (Body := simDecodedStepSubTM reg) hd).monoTo
        (9000 * (K + 4) * (0 + 1) * W ^ 3) ?_
      have h1 : 1 ≤ (0 + 1) * W ^ 3 := by
        simp only [zero_add, one_mul]; exact Nat.one_le_pow 3 W hW1
      calc 6 * (K + 4) ≤ 9000 * (K + 4) * 1 := by omega
        _ ≤ 9000 * (K + 4) * ((0 + 1) * W ^ 3) := Nat.mul_le_mul_left _ h1
        _ = 9000 * (K + 4) * (0 + 1) * W ^ 3 := by generalize W ^ 3 = Z; ring
    | succ rem ih =>
      intro hrem_le
      let t := T_sim - (rem + 1)
      have ht_lt : t < T_sim := by dsimp only [t]; omega
      have ht_succ : T_sim - rem = t + 1 := by dsimp only [t]; omega
      let cfg := M.run t (M.initConfig x)
      have hd := primDecTest_runsWithin_pos (reg 10)
        (mkBank18 reg regs (simOff + ((T_sim : ℤ) + cfg.head).toNat)
          cfg.state.val (rem + 1) 0 0 0)
        (simMemAt M x mem₀ simOff T_sim t) pos
        (by rw [mkBank18_get10 hInj]; omega)
      rw [mkBank18_get10 hInj, Nat.add_sub_cancel, mkBank18_set10 hInj] at hd
      have hd' := hd.monoTo (100 * (K + 4) * W ^ 3) (by
        have hle : rem + 1 + 1 ≤ W ^ 3 :=
          le_trans (by dsimp only [W]; omega) (le_trans hW12 hW23)
        exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_le_mul_right _ (by omega)))
      have hstep := (simDecodedStepSubTM_runsWithin hInj regs mem₀ pos
        n simOff T_sim tabOff Q qStart qAcc t rem hQ ht_lt h4 h5 hZero hDisjTab x).monoTo
        (8000 * (K + 4) * W ^ 3) (by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [W]; omega) 3))
      have hrec := ih (by omega)
      dsimp only at hrec; rw [ht_succ] at hrec
      refine (SubTM.whileLoop_runsWithin_step hd' hstep hrec).monoTo
        (9000 * (K + 4) * (rem + 1 + 1) * W ^ 3) ?_
      have hdist : 9000 * (K + 4) * (rem + 1 + 1) * W ^ 3 =
          9000 * (K + 4) * W ^ 3 + 9000 * (K + 4) * (rem + 1) * W ^ 3 := by
        generalize W ^ 3 = Z; ring
      have h8100 : 100 * (K + 4) * W ^ 3 + 8000 * (K + 4) * W ^ 3 ≤ 9000 * (K + 4) * W ^ 3 := by
        have : 100 * (K + 4) * W ^ 3 + 8000 * (K + 4) * W ^ 3 = 8100 * (K + 4) * W ^ 3 := by
          generalize W ^ 3 = Z; ring
        rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      omega
  have hl_all := hloop T_sim le_rfl
  dsimp only at hl_all
  have hhead0 : simOff + ((T_sim : ℤ) + (M.run (T_sim - T_sim) (M.initConfig x)).head).toNat =
      simOff + T_sim := by
    rw [Nat.sub_self]; dsimp only [DetTM.run, DetTM.initConfig]; omega
  have hst0 : (M.run (T_sim - T_sim) (M.initConfig x)).state.val = M.startState.val := by
    rw [Nat.sub_self]; rfl
  rw [hhead0, hst0, Nat.sub_self] at hl_all
  have hl_all' := hl_all.monoTo (9000 * (K + 4) * W ^ 4) (by
    have h1 : (T_sim + 1) * W ^ 3 ≤ W * W ^ 3 :=
      Nat.mul_le_mul_right (W ^ 3) (by dsimp only [W]; omega)
    have h2 : W * W ^ 3 = W ^ 4 := by generalize W = X; ring
    rw [Nat.mul_assoc]; refine Nat.mul_le_mul_left (9000 * (K + 4)) ?_; omega)
  let cfgF := M.run T_sim (M.initConfig x)
  let mmF := simMemAt M x mem₀ simOff T_sim T_sim
  let hIdxF := simOff + ((T_sim : ℤ) + cfgF.head).toNat
  have hhIdxF_le : hIdxF ≤ simOff + 2 * T_sim := simHeadIdx_le M x simOff T_sim T_sim le_rfl
  have hfin := (simDecodedFinishTestTM_runsWithin hInj regs mmF pos
    hIdxF cfgF.state.val Q qAcc cfgF.state.isLt h5 h7 hZero).monoTo
    (1000 * (K + 4) * W ^ 4) (by
      have h1 : (hIdxF + Q + qAcc + 10) ^ 2 ≤ W ^ 4 :=
        le_trans (Nat.pow_le_pow_left (by dsimp only [W]; omega) 2) (le_trans hW23 hW34)
      exact Nat.mul_le_mul_left _ h1)
  have hdec_eq : decide (cfgF.state.val = if qAcc < Q then qAcc else 0) = M.decides T_sim x := by
    unfold DetTM.decides; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Fin.ext_iff]; rfl
  rw [hdec_eq] at hfin
  refine (SubTM.seqTest_runsWithin (SubTM.seq_runsWithin hsetup hl_all') hfin).monoTo
    (20000 * (K + 4) * W ^ 4) ?_
  have hc : ∀ c : ℕ, c * (K + 4) * W ^ 4 = c * ((K + 4) * W ^ 4) := fun c => by
    generalize W ^ 4 = Z; ring
  simp only [hc]
  generalize (K + 4) * W ^ 4 = Z
  omega

attribute [irreducible] simDecodedDetTMTestTM


/-! ## Section 3: Zero-Hypothesis Universal `DetTM` Simulation, Stable Polynomial Time, Textbook
Karp–Lipton, and the Literal `NIST P-521` `UP ∩ coUP` Export -/

/-! ### 3A. Zero-Hypothesis Universal Single-Tape `DetTM` Simulation

Section 2C built the table-decoded simulator `simDecodedDetTMTestTM`, a **single fixed**
`TestTM` over an `18`-register multi-track tape.  Combining `simDecodedDetTMTestTM_runsWithin`
with `decodedDetTM_eq_of_encode` gives the genuinely universal statement: the one fixed machine
simulates *every* concrete `DetTM` `M`, for *every* input `x` and *every* exact step budget
`T_sim`, whenever `M`'s transition table is written on the memory track in the canonical
`encodeDetTMTableBit` format.  There are **no** side hypotheses beyond the (purely syntactic)
register-initialization and track-disjointness bookkeeping. -/

/-- **HEADLINE 47A — Zero-Hypothesis Universal Single-Tape `DetTM` Simulation:**
The single fixed `TestTM` `simDecodedDetTMTestTM` simulates ANY concrete single-tape `DetTM` `M`
on ANY input `x : Bits n` for ANY exact step budget `T_sim`, reproducing `M.decides T_sim x`
in `O((inOff + n + simOff + T_sim + tabOff + M.numStates ^ 2) ^ 4)` of its own steps, provided
`M`'s transition table is laid out on the memory track in canonical `encodeDetTMTableBit` form. -/
theorem universal_detTM_simulation (M : DetTM) {K : ℕ} {reg : Fin 18 → Fin K}
    (hInj : Function.Injective reg)
    (regs : Fin K → ℕ) (mem₀ : ℕ → Bool) (pos : ℕ → Bool)
    (inOff n simOff T_sim tabOff : ℕ)
    (h0 : regs (reg 0) = inOff) (h1 : regs (reg 1) = n)
    (h2 : regs (reg 2) = simOff) (h3 : regs (reg 3) = T_sim)
    (h4 : regs (reg 4) = tabOff) (h5 : regs (reg 5) = M.numStates)
    (h6 : regs (reg 6) = M.startState.val) (h7 : regs (reg 7) = M.acceptState.val)
    (hZero : ∀ i : Fin 18, 8 ≤ i.val → regs (reg i) = 0)
    (hDisjIn : inOff + n ≤ simOff ∨ simOff + (2 * T_sim + n + 2) ≤ inOff)
    (hDisjTab : tabOff + 2 * M.numStates * (M.numStates + 3) ≤ simOff ∨
      simOff + (2 * T_sim + n + 2) ≤ tabOff)
    (x : Bits n) (hIn : ∀ i : Fin n, mem₀ (inOff + i.val) = x i)
    (hTab : ∀ i < 2 * M.numStates * (M.numStates + 3),
      mem₀ (tabOff + i) = encodeDetTMTableBit M i) :
    (simDecodedDetTMTestTM reg).RunsWithin
      (20000 * (K + 4) *
        (inOff + n + simOff + 2 * T_sim + tabOff + 3 * M.numStates ^ 2 +
          M.startState.val + M.acceptState.val + 120) ^ 4)
      (-1) (rmTape regs mem₀ pos) (M.decides T_sim x) (-1)
      (rmTape regs (simMemAt M x mem₀ simOff T_sim T_sim) pos) := by
  have hbase := simDecodedDetTMTestTM_runsWithin hInj regs mem₀ pos inOff n simOff T_sim
    tabOff M.numStates M.startState.val M.acceptState.val M.hStates
    h0 h1 h2 h3 h4 h5 h6 h7 hZero hDisjIn hDisjTab x hIn
  rw [decodedDetTM_eq_of_encode M mem₀ tabOff hTab] at hbase
  exact hbase

/-! ### 3B. Stable (Halt-and-Hold) Uniform Polynomial Time `InPhalt_TM`

`P521UniformTMPvsNPBridge.InP_TM` reads the simulated state at the *exact* step count
`c * ℓ ^ d + c`.  Because `DetTM.decides` is an exact-time predicate it is **not** monotone in the
budget, so `InP_TM` is not literally closed under re-timing.  `InPhalt_TM` is the natural
"halt-and-hold" strengthening: the machine must give the right answer at *every* budget at or
beyond the clock.  Every machine actually built in Sections 1–2 of this file satisfies it, and
`InPhalt_TM ⊆ InP_TM` is immediate. -/

/-- **Stable Uniform Polynomial Time over `DetTM`:** `M` answers correctly at *every* step budget
`T` at or beyond its polynomial clock, not merely at the single exact step `c * ℓ ^ d + c`. -/
def InPhalt_TM (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool) : Prop :=
  ∃ (M : DetTM) (c d : ℕ), ∀ ℓ (x : Bits (inBits ℓ)) (T : ℕ),
    c * ℓ ^ d + c ≤ T → M.decides T x = L ℓ x

/-- `InPhalt_TM ⊆ InP_TM`: a stably-polynomial-time machine is in particular an exact-time
polynomial machine. -/
theorem inPhalt_TM_subset_inP_TM {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (h : InPhalt_TM inBits L) : P521UniformTMPvsNPBridge.InP_TM inBits L := by
  obtain ⟨M, c, d, hM⟩ := h
  exact ⟨M, c, d, fun ℓ x => hM ℓ x (c * ℓ ^ d + c) le_rfl⟩

/-- **DELIVERABLE 47B — The Universal `BoolCircuit` Evaluator Is Stably Polynomial-Time:**
`evalCircuitDetTM` decides `cvpTotalLang` at EVERY step budget beyond its polynomial clock. -/
theorem cvpTotalLang_in_Phalt_TM : InPhalt_TM (fun N => N) cvpTotalLang := by
  let c := 500000000000 * 14 ^ 10
  refine ⟨evalCircuitDetTM, c, 10, fun N z T hT => ?_⟩
  refine evalCircuitDetTM_decides_cvpTotalLang N z T (le_trans ?_ hT)
  have h1 := add_const_pow_le_poly N 12 10
  dsimp only [c]
  calc 500000000000 * (N + 12) ^ 10
      ≤ 500000000000 * (14 ^ 10 * N ^ 10 + 14 ^ 10) := Nat.mul_le_mul_left _ h1
    _ = 500000000000 * 14 ^ 10 * N ^ 10 + 500000000000 * 14 ^ 10 := by
        generalize N ^ 10 = X; ring

/-! ### 3C. Textbook Karp–Lipton on Literal `3SAT` With Zero Side Hypotheses

Shield 38's `karp_lipton_SAT3_Ppoly_Pi2_TM_to_Sigma2_TM` lands in the *uniform* class
`InSigma2_TM`, but needs the extra hypothesis `hCVP_compose` asserting that the composed
"evaluate the guessed witness circuit, then run `V`" predicate is itself uniformly
polynomial-time.  That hypothesis is **not** removable under this development's `DetTM` input
convention, and the reason is structural rather than a gap in the proof:

* `DetTM.initConfig x` writes `x` on cells `0, …, n-1` and `false` everywhere else, with **no
  end-of-input marker**, so a `DetTM` cannot recover its own input length from the tape;
* `InP_TM` hands the machine no representation of `ℓ` either — only an `ℓ`-dependent *clock*;
* `inBits` is an arbitrary function constrained only by `PolyBounded inBits`, hence in general
  **not computable**, so even an `ℓ`-aware machine could not locate the boundary between the
  `inBits ℓ` input bits, the guessed-circuit block and the `y`-block.

Consequently the honest zero-side-hypothesis textbook Karp–Lipton collapse proved here lands in
the *non-uniform* second level `InSigma2_Circ` (Shield 38's `HEADLINE 38G`), which is exactly the
classical Karp–Lipton conclusion "`NP ⊆ P/poly ⇒ PH` collapses to the second level" read with
`P/poly`-size verifiers.  No `P ≠ NP`, `NP ⊄ P/poly` or unconditional collapse is claimed. -/

/-- **HEADLINE 47C — 100% Zero-Side-Hypothesis Textbook Karp–Lipton on Literal `3SAT`:**
If literal `3SAT` has polynomial-size `Cslib` De Morgan circuits, then EVERY language with
polynomially bounded input length in the uniform `DetTM` class `InPi2_TM` collapses into the
second level `InSigma2_Circ` of the `P/poly`-verifier polynomial hierarchy — with **no**
`hCVP_compose` or any other auxiliary hypothesis. -/
theorem karp_lipton_zero_hyp_Pi2_TM_subset_Sigma2_Circ
    (hSAT : HasPolySizeCircuits sat3EncBits SAT3Lang) :
    ∀ (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool),
      PolyBounded inBits → InPi2_TM inBits L → InSigma2_Circ inBits L :=
  fun _ _ hInPoly hPi2 => karp_lipton_SAT3_Ppoly_Pi2_TM_to_Sigma2_Circ hInPoly hSAT hPi2

/-- **HEADLINE 47D — Uniform `Π₂^p_TM ⊆ Σ₂^p_TM` Karp–Lipton, With the Single Remaining
Uniformity Interface Made Explicit:**
A direct re-export of Shield 38's uniform collapse.  The hypothesis `hCVP_compose` is precisely
the statement that the composed circuit-evaluation verifier is uniformly polynomial-time; see the
discussion above for why it cannot be discharged under the marker-free `DetTM` input convention. -/
theorem karp_lipton_uniform_Pi2_TM_to_Sigma2_TM_of_composable {inBits : ℕ → ℕ}
    {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (hInPoly : PolyBounded inBits)
    (hSAT : HasPolySizeCircuits sat3EncBits SAT3Lang)
    (c₁ d₁ c₂ d₂ : ℕ)
    (V : ∀ ℓ, Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) → Bool)
    (hV_P : P521UniformTMPvsNPBridge.InP_TM
      (fun ℓ => inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) V)
    (hL_pi2 : ∀ ℓ (x : Bits (inBits ℓ)),
      L ℓ x = true ↔
        ∀ y : Bits (c₁ * ℓ ^ d₁ + c₁),
          ∃ z : Bits (c₂ * ℓ ^ d₂ + c₂),
            V ℓ (Fin.append (Fin.append x y) z) = true)
    (hCVP_compose : ∀ (sW : ℕ → ℕ) (cW dW : ℕ)
      (hEncLe : ∀ ℓ,
        P521UniformTMPvsNPBridge.circEncBits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁))
          (c₂ * ℓ ^ d₂ + c₂) (sW ℓ) ≤ cW * ℓ ^ dW + cW),
      PolyBounded sW →
      P521UniformTMPvsNPBridge.InP_TM
        (fun ℓ => inBits ℓ + (cW * ℓ ^ dW + cW) + (c₁ * ℓ ^ d₁ + c₁))
        (fun ℓ xwy =>
          let m₁ := c₁ * ℓ ^ d₁ + c₁
          let m₂ := c₂ * ℓ ^ d₂ + c₂
          let wLen := cW * ℓ ^ dW + cW
          let x : Bits (inBits ℓ) := fun i => xwy ⟨i.val, by omega⟩
          let encW : Bits (P521UniformTMPvsNPBridge.circEncBits (inBits ℓ + m₁) m₂ (sW ℓ)) :=
            fun i => xwy ⟨inBits ℓ + i.val, by have := hEncLe ℓ; dsimp only [m₁, m₂, wLen]; omega⟩
          let y : Bits m₁ := fun i => xwy ⟨inBits ℓ + wLen + i.val, by omega⟩
          V ℓ (Fin.append (Fin.append x y)
            (P521UniformTMPvsNPBridge.evalEncodedCircuit (inBits ℓ + m₁) m₂ (sW ℓ) encW
              (Fin.append x y))))) :
    InSigma2_TM inBits L :=
  karp_lipton_SAT3_Ppoly_Pi2_TM_to_Sigma2_TM hInPoly hSAT c₁ d₁ c₂ d₂ V hV_P hL_pi2 hCVP_compose

/-! ### 3D. Literal `NIST P-521` Export -/

/-- **HEADLINE 47E — Literal `NIST P-521` Unconditionally Lies in `InUP_TM ∩ InCoUP_TM`:**
For every output bit `j : Fin 521` of the literal `NIST P-521` total `ECDLP` bit language, the
language lies in the concrete single-tape `DetTM` classes `InUP_TM`, `InCoUP_TM` and `InNP_TM`,
with input length exactly `1043` bits.  Zero hypotheses. -/
theorem p521_nist_total_ecdlpBit_in_UP_inter_coUP_TM (j : Fin 521) :
    InUP_TM (fun _ => 1043) (p521TotalECDLPBitLang j) ∧
    InCoUP_TM (fun _ => 1043) (p521TotalECDLPBitLang j) ∧
    InNP_TM (fun _ => 1043) (p521TotalECDLPBitLang j) :=
  p521_total_ecdlpBit_in_UP_inter_coUP_TM j

/-! ## Section 4: Concrete `DetTM` Exponential Time and Unconditional Fixed-Polynomial
`Cslib` Circuit Lower Bounds -/

/-! ### 4A. Elementary `2 ^ n` facts (self-contained, no Mathlib-name fragility) -/

/-- `1 ≤ 2 ^ m` for every `m`. -/
theorem one_le_two_pow_nat (m : ℕ) : 1 ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ p ih =>
    have h2 : (2 : ℕ) ^ (p + 1) = 2 ^ p * 2 := pow_succ 2 p
    omega

/-- `m ≤ 2 ^ m` for every `m`. -/
theorem nat_le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ p ih =>
    have h1 : (1 : ℕ) ≤ 2 ^ p := one_le_two_pow_nat p
    have h2 : (2 : ℕ) ^ (p + 1) = 2 ^ p * 2 := pow_succ 2 p
    omega

/-! ### 4B. Uniform `DetTM` Exponential Time `InEXP_TM`

As with `InPhalt_TM`, `InEXP_TM` is stated in the stable "answer correctly at every budget beyond
the clock" form.  Stating it instead with an existentially quantified *arbitrary* time function
`T ℓ ≤ 2 ^ (ℓ ^ d)` would be vacuous (for `inBits = fun _ => 0` every language would then be
"exponential time"), so the explicit clock is kept. -/

/-- **Uniform Deterministic Exponential Time over `DetTM`:** -/
def InEXP_TM (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool) : Prop :=
  ∃ (M : DetTM) (c d : ℕ), ∀ ℓ (x : Bits (inBits ℓ)) (T : ℕ),
    c * 2 ^ (ℓ ^ d) + c ≤ T → M.decides T x = L ℓ x

/-- **HEADLINE 47F — `P_TM ⊆ EXP_TM` on Concrete Single-Tape `DetTM`s:**
Every stably-polynomial-time `DetTM` language is a `DetTM` exponential-time language. -/
theorem inPhalt_TM_subset_inEXP_TM {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (h : InPhalt_TM inBits L) : InEXP_TM inBits L := by
  obtain ⟨M, c, d, hM⟩ := h
  refine ⟨M, c, d, fun ℓ x T hT => hM ℓ x T ?_⟩
  have h1 : ℓ ^ d ≤ 2 ^ (ℓ ^ d) := nat_le_two_pow (ℓ ^ d)
  have h2 : c * ℓ ^ d ≤ c * 2 ^ (ℓ ^ d) := Nat.mul_le_mul_left c h1
  omega

/-- The universal `BoolCircuit` evaluator is in `InEXP_TM`. -/
theorem cvpTotalLang_in_EXP_TM : InEXP_TM (fun N => N) cvpTotalLang :=
  inPhalt_TM_subset_inEXP_TM cvpTotalLang_in_Phalt_TM

/-! ### 4C. Non-Uniform `Cslib` De Morgan Circuit-Size Classes -/

/-- `L` has `Cslib` De Morgan `BoolCircuit`s of size at most `sz ℓ` at every input length. -/
def HasSizeLe (sz : ℕ → ℕ) (inBits : ℕ → ℕ)
    (L : ∀ ℓ, Bits (inBits ℓ) → Bool) : Prop :=
  ∀ ℓ : ℕ, ∃ C : BoolCircuit (inBits ℓ) 1,
    C.size ≤ sz ℓ ∧ ∀ x : Bits (inBits ℓ), evalBool C x 0 = L ℓ x

/-- `HasPolySizeCircuits` is exactly `HasSizeLe` for some polynomial budget. -/
theorem hasPolySizeCircuits_iff_exists_hasSizeLe (inBits : ℕ → ℕ)
    (L : ∀ ℓ, Bits (inBits ℓ) → Bool) :
    HasPolySizeCircuits inBits L ↔
      ∃ c d : ℕ, HasSizeLe (fun ℓ => c * ℓ ^ d + c) inBits L := by
  constructor
  · rintro ⟨c, d, h⟩; exact ⟨c, d, h⟩
  · rintro ⟨c, d, h⟩; exact ⟨c, d, h⟩

/-- **HEADLINE 47G — Uniform Lower Bound Transfer (`DetTM` Version of `P ⊆ P/poly`):**
A language with NO polynomial-size `Cslib` circuit family at any fixed polynomial budget is
decided by NO uniform polynomial-time `DetTM`. -/
theorem not_inP_TM_of_no_poly_size {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (h : ∀ c d : ℕ, ¬ HasSizeLe (fun ℓ => c * ℓ ^ d + c) inBits L) :
    ¬ P521UniformTMPvsNPBridge.InP_TM inBits L := by
  intro hP
  obtain ⟨c, d, hcd⟩ := tm_inP_subset_Ppoly hP
  exact h c d hcd

/-! ### 4D. Unconditional Fixed-Polynomial `Cslib` Circuit Lower Bounds (Kannan Counting Half)

Kannan's theorem has two halves: a counting half producing, for every fixed `k`, a Boolean
function with no size-`n ^ k` circuits, and a definability half placing a canonical such function
in `Σ₂^p ∩ Π₂^p` via a lexicographically-least-hard-truth-table search.  The definability half
needs a `Σ₂`-definable truth-table search that is not available in this development, so what is
proved below is precisely and only the **unconditional counting half**, on concrete `Cslib`
De Morgan `BoolCircuit`s: for every `k` there is a language family with no `Cslib` circuits of
size `ℓ ^ k + k`.  No membership in `InSigma2_TM ∩ InPi2_TM` is claimed for it. -/

/-- Abstract form of the Shannon counting gap: three explicit numeric bounds suffice. -/
theorem shannon_counting_gap_of_bounds (ℓ s a : ℕ)
    (hs : s + 1 ≤ 2 ^ a) (hA : ℓ + s + 1 ≤ 2 ^ a)
    (hexp : a + a + (a + a + 3) * s < 2 ^ ℓ) :
    (s + 1) * (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s < 2 ^ 2 ^ ℓ := by
  have h5A : 5 * (ℓ + s + 1) ^ 2 ≤ 2 ^ (a + a + 3) := by
    have hp1 : (ℓ + s + 1) ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left hA 2
    have hp2 : ((2 : ℕ) ^ a) ^ 2 = 2 ^ (a + a) := by rw [pow_add]; ring
    have hp3 : (2 : ℕ) ^ (a + a + 3) = 2 ^ (a + a) * 8 := by rw [pow_add]; norm_num
    have hp4 : 5 * (ℓ + s + 1) ^ 2 ≤ 5 * (2 ^ a) ^ 2 := Nat.mul_le_mul_left 5 hp1
    omega
  have hpow : (5 * (ℓ + s + 1) ^ 2) ^ s ≤ 2 ^ ((a + a + 3) * s) := by
    have hq1 : (5 * (ℓ + s + 1) ^ 2) ^ s ≤ ((2 : ℕ) ^ (a + a + 3)) ^ s :=
      Nat.pow_le_pow_left h5A s
    have hq2 : ((2 : ℕ) ^ (a + a + 3)) ^ s = 2 ^ ((a + a + 3) * s) :=
      (pow_mul 2 (a + a + 3) s).symm
    omega
  have hmul : (s + 1) * (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s
      ≤ 2 ^ a * 2 ^ a * 2 ^ ((a + a + 3) * s) :=
    Nat.mul_le_mul (Nat.mul_le_mul hs hA) hpow
  have heq : (2 : ℕ) ^ a * 2 ^ a * 2 ^ ((a + a + 3) * s) = 2 ^ (a + a + (a + a + 3) * s) := by
    rw [pow_add, pow_add]
  have hlt : (2 : ℕ) ^ (a + a + (a + a + 3) * s) < 2 ^ 2 ^ ℓ := by
    exact Nat.pow_lt_pow_right (by norm_num) hexp
  omega

/-- **For every exponent `k` there is an input length at which the Shannon counting bound beats
size `ℓ ^ k + k`.** -/
theorem shannon_counting_gap_poly (k : ℕ) :
    ∃ ℓ : ℕ, (ℓ ^ k + k + 1) * (ℓ + (ℓ ^ k + k) + 1) *
      (5 * (ℓ + (ℓ ^ k + k) + 1) ^ 2) ^ (ℓ ^ k + k) < 2 ^ 2 ^ ℓ := by
  obtain ⟨N₀, hN₀⟩ := pow_lt_two_pow_of_ge (k + 2)
  refine ⟨max N₀ (12 * k + 30), ?_⟩
  set ℓ := max N₀ (12 * k + 30) with hℓdef
  have hℓN : N₀ ≤ ℓ := le_max_left _ _
  have hℓk : 12 * k + 30 ≤ ℓ := le_max_right _ _
  have hL2 : 2 ≤ ℓ := by omega
  have hl2l : ℓ ≤ 2 ^ ℓ := nat_le_two_pow ℓ
  have hk_le_l : k ≤ ℓ := by omega
  have hk2 : k ≤ 2 ^ ℓ := le_trans hk_le_l hl2l
  have hpk : ℓ ^ k ≤ 2 ^ (ℓ * k) := by
    calc ℓ ^ k ≤ (2 ^ ℓ) ^ k := Nat.pow_le_pow_left hl2l k
      _ = 2 ^ (ℓ * k) := (pow_mul 2 ℓ k).symm
  have hks : k ≤ ℓ ^ k := le_trans (nat_le_two_pow k) (Nat.pow_le_pow_left hL2 k)
  have hP1 : 1 ≤ (2 : ℕ) ^ (ℓ * k) := one_le_two_pow_nat (ℓ * k)
  have hQ1 : 1 ≤ (2 : ℕ) ^ ℓ := one_le_two_pow_nat ℓ
  have hPQ1 : (2 : ℕ) ^ (ℓ * k) ≤ 2 ^ (ℓ * k) * 2 ^ ℓ := by
    have hh := Nat.mul_le_mul_left ((2 : ℕ) ^ (ℓ * k)) hQ1
    simpa using hh
  have hPQ2 : (2 : ℕ) ^ ℓ ≤ 2 ^ (ℓ * k) * 2 ^ ℓ := by
    have hh := Nat.mul_le_mul_right ((2 : ℕ) ^ ℓ) hP1
    simpa using hh
  have ha_eq : (2 : ℕ) ^ (ℓ * k + ℓ + 3) = 2 ^ (ℓ * k) * 2 ^ ℓ * 8 := by
    rw [pow_add, pow_add]; norm_num
  have hA_le : ℓ + (ℓ ^ k + k) + 1 ≤ 2 ^ (ℓ * k + ℓ + 3) := by omega
  refine shannon_counting_gap_of_bounds ℓ (ℓ ^ k + k) (ℓ * k + ℓ + 3) (by omega) hA_le ?_
  -- the exponent bound `2a + (2a+3) s < 2 ^ ℓ`
  have hlY : ℓ ≤ ℓ ^ (k + 1) := by
    have hone : 1 ≤ ℓ ^ k := Nat.one_le_pow k ℓ (by omega)
    have hmm : 1 * ℓ ≤ ℓ ^ k * ℓ := Nat.mul_le_mul_right ℓ hone
    have hsucc : ℓ ^ (k + 1) = ℓ ^ k * ℓ := pow_succ ℓ k
    omega
  have hA1 : (ℓ * k + ℓ + 3) + (ℓ * k + ℓ + 3) ≤ 2 * (k + 2) * ℓ ^ (k + 1) := by
    have hstep : 2 * (k + 2) * ℓ ≤ 2 * (k + 2) * ℓ ^ (k + 1) := Nat.mul_le_mul_left _ hlY
    have hexpand : 2 * (k + 2) * ℓ = 2 * (ℓ * k) + 4 * ℓ := by ring
    omega
  have hA2 : ((ℓ * k + ℓ + 3) + (ℓ * k + ℓ + 3) + 3) * (ℓ ^ k + k)
      ≤ 6 * (k + 2) * ℓ ^ (k + 1) := by
    have hc : (ℓ * k + ℓ + 3) + (ℓ * k + ℓ + 3) + 3 ≤ 3 * (ℓ * (k + 2)) := by
      have hh : ℓ * (k + 2) = ℓ * k + 2 * ℓ := by ring
      omega
    have hs2 : ℓ ^ k + k ≤ 2 * ℓ ^ k := by omega
    have hm := Nat.mul_le_mul hc hs2
    have he : 3 * (ℓ * (k + 2)) * (2 * ℓ ^ k) = 6 * (k + 2) * ℓ ^ (k + 1) := by ring
    omega
  have hA3 : 2 * (k + 2) * ℓ ^ (k + 1) + 6 * (k + 2) * ℓ ^ (k + 1)
      = 8 * (k + 2) * ℓ ^ (k + 1) := by
    generalize ℓ ^ (k + 1) = Z; ring
  have hA4 : 8 * (k + 2) * ℓ ^ (k + 1) ≤ ℓ ^ (k + 2) := by
    have hh := Nat.mul_le_mul_right (ℓ ^ (k + 1)) (show 8 * (k + 2) ≤ ℓ by omega)
    have he : ℓ * ℓ ^ (k + 1) = ℓ ^ (k + 2) := by ring
    omega
  have hA5 : ℓ ^ (k + 2) < 2 ^ ℓ := hN₀ ℓ hℓN
  omega

/-- The padded "hard at one length" language built from a Shannon-hard Boolean function. -/
def padHardLang (ℓstar : ℕ) (f : (Fin ℓstar → Bool) → Bool) : ∀ ℓ, Bits ℓ → Bool :=
  fun ℓ x => if h : ℓstar ≤ ℓ then f (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt h⟩) else false

@[simp] theorem padHardLang_self (ℓstar : ℕ) (f : (Fin ℓstar → Bool) → Bool)
    (x : Bits ℓstar) : padHardLang ℓstar f ℓstar x = f x := by
  unfold padHardLang
  split
  · rfl
  · rename_i h
    exact absurd (le_refl ℓstar) h

/-- **HEADLINE 47H — Unconditional Fixed-Polynomial `Cslib` De Morgan Circuit Lower Bound
(Kannan Counting Half):**
For EVERY exponent `k : ℕ` there is an explicit language family over `Bits ℓ` admitting NO
`Cslib` De Morgan `BoolCircuit` family of size `ℓ ^ k + k`.  Unconditional; no complexity
hypothesis whatsoever. -/
theorem exists_lang_not_hasSizeLe_poly (k : ℕ) :
    ∃ L : ∀ ℓ, Bits ℓ → Bool, ¬ HasSizeLe (fun ℓ => ℓ ^ k + k) (fun ℓ => ℓ) L := by
  classical
  obtain ⟨ℓstar, hgap⟩ := shannon_counting_gap_poly k
  obtain ⟨f, hf_nc, _hf_size⟩ := shannon_boolCircuit_lower_bound hgap
  refine ⟨padHardLang ℓstar f, ?_⟩
  intro hsz
  obtain ⟨C, hCsize, hCeval⟩ := hsz ℓstar
  exact hf_nc ⟨C, hCsize, fun x => by rw [hCeval x, padHardLang_self]⟩

/-- **HEADLINE 47I — The Fixed-Polynomial Lower Bound Instantiated at `k = 10`, `k = 100`
and `k = 521`.** -/
theorem exists_lang_not_hasSizeLe_p521 :
    (∃ L : ∀ ℓ, Bits ℓ → Bool, ¬ HasSizeLe (fun ℓ => ℓ ^ 10 + 10) (fun ℓ => ℓ) L) ∧
    (∃ L : ∀ ℓ, Bits ℓ → Bool, ¬ HasSizeLe (fun ℓ => ℓ ^ 100 + 100) (fun ℓ => ℓ) L) ∧
    (∃ L : ∀ ℓ, Bits ℓ → Bool, ¬ HasSizeLe (fun ℓ => ℓ ^ 521 + 521) (fun ℓ => ℓ) L) :=
  ⟨exists_lang_not_hasSizeLe_poly 10, exists_lang_not_hasSizeLe_poly 100,
    exists_lang_not_hasSizeLe_poly 521⟩

/-! ## Section 5: Master Shield 47 Suite -/

/-- **Master Shield 47 statement.**  Every conjunct below is proved unconditionally in this file
except the fourth, which is the textbook Karp–Lipton implication with `3SAT ∈ P/poly` as its
explicit antecedent. -/
def P521Shield47Suite : Prop :=
  -- (1) Zero-hypothesis universal single-tape `DetTM` simulation.
  (∀ (M : DetTM) (K : ℕ) (reg : Fin 18 → Fin K), Function.Injective reg →
    ∀ (regs : Fin K → ℕ) (mem₀ pos : ℕ → Bool) (inOff n simOff T_sim tabOff : ℕ),
      regs (reg 0) = inOff → regs (reg 1) = n → regs (reg 2) = simOff →
      regs (reg 3) = T_sim → regs (reg 4) = tabOff → regs (reg 5) = M.numStates →
      regs (reg 6) = M.startState.val → regs (reg 7) = M.acceptState.val →
      (∀ i : Fin 18, 8 ≤ i.val → regs (reg i) = 0) →
      (inOff + n ≤ simOff ∨ simOff + (2 * T_sim + n + 2) ≤ inOff) →
      (tabOff + 2 * M.numStates * (M.numStates + 3) ≤ simOff ∨
        simOff + (2 * T_sim + n + 2) ≤ tabOff) →
      ∀ (x : Bits n), (∀ i : Fin n, mem₀ (inOff + i.val) = x i) →
      (∀ i < 2 * M.numStates * (M.numStates + 3),
        mem₀ (tabOff + i) = encodeDetTMTableBit M i) →
      (simDecodedDetTMTestTM reg).RunsWithin
        (20000 * (K + 4) *
          (inOff + n + simOff + 2 * T_sim + tabOff + 3 * M.numStates ^ 2 +
            M.startState.val + M.acceptState.val + 120) ^ 4)
        (-1) (rmTape regs mem₀ pos) (M.decides T_sim x) (-1)
        (rmTape regs (simMemAt M x mem₀ simOff T_sim T_sim) pos)) ∧
  -- (2) Stable polynomial time for the universal `BoolCircuit` evaluator, and `Phalt ⊆ P`.
  (InPhalt_TM (fun N => N) cvpTotalLang ∧
    ∀ (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool),
      InPhalt_TM inBits L → P521UniformTMPvsNPBridge.InP_TM inBits L) ∧
  -- (3) `P_TM ⊆ EXP_TM` on concrete `DetTM`s.
  (InEXP_TM (fun N => N) cvpTotalLang ∧
    ∀ (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool),
      InPhalt_TM inBits L → InEXP_TM inBits L) ∧
  -- (4) Zero-side-hypothesis textbook Karp–Lipton on literal `3SAT`.
  (HasPolySizeCircuits sat3EncBits SAT3Lang →
    ∀ (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool),
      PolyBounded inBits → InPi2_TM inBits L → InSigma2_Circ inBits L) ∧
  -- (5) Unconditional fixed-polynomial `Cslib` circuit lower bound, every exponent `k`.
  (∀ k : ℕ, ∃ L : ∀ ℓ, Bits ℓ → Bool,
    ¬ HasSizeLe (fun ℓ => ℓ ^ k + k) (fun ℓ => ℓ) L) ∧
  -- (6) Uniform lower-bound transfer `P_TM ⊆ P/poly`.
  (∀ (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool),
    (∀ c d : ℕ, ¬ HasSizeLe (fun ℓ => c * ℓ ^ d + c) inBits L) →
    ¬ P521UniformTMPvsNPBridge.InP_TM inBits L) ∧
  -- (7) Literal `NIST P-521` in `InUP_TM ∩ InCoUP_TM ∩ InNP_TM`.
  (∀ j : Fin 521,
    InUP_TM (fun _ => 1043) (p521TotalECDLPBitLang j) ∧
    InCoUP_TM (fun _ => 1043) (p521TotalECDLPBitLang j) ∧
    InNP_TM (fun _ => 1043) (p521TotalECDLPBitLang j))

/-- **HEADLINE 47 — Master Shield 47 Suite.** -/
theorem p521_shield47_suite : P521Shield47Suite := by
  refine ⟨?_, ⟨cvpTotalLang_in_Phalt_TM, fun _ _ h => inPhalt_TM_subset_inP_TM h⟩,
    ⟨cvpTotalLang_in_EXP_TM, fun _ _ h => inPhalt_TM_subset_inEXP_TM h⟩,
    karp_lipton_zero_hyp_Pi2_TM_subset_Sigma2_Circ,
    exists_lang_not_hasSizeLe_poly,
    fun _ _ h => not_inP_TM_of_no_poly_size h,
    p521_nist_total_ecdlpBit_in_UP_inter_coUP_TM⟩
  intro M K reg hInj regs mem₀ pos inOff n simOff T_sim tabOff h0 h1 h2 h3 h4 h5 h6 h7
    hZero hDisjIn hDisjTab x hIn hTab
  exact universal_detTM_simulation M hInj regs mem₀ pos inOff n simOff T_sim tabOff
    h0 h1 h2 h3 h4 h5 h6 h7 hZero hDisjIn hDisjTab x hIn hTab

end RhoFloor.P521ZeroHypKarpLiptonAndTMHierarchy
