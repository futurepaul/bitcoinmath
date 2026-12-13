module

public import RhoFloor.TC0FunnelFloor
public import RhoFloor.RangeAvoidanceDeepFloor
public import RhoFloor.BranchingProgramFloor

/-!
# Adaptive Cell-Probe Data Structures, Bulk `K`-Key Attacks, Hint-Table + Short-Circuit Hybrids, and the `NC⁰ Avoid ↔ Cell-Probe` Bridge

This module formalizes **Crack #4 ("The Cheat-Sheet Library Wall")** across four compounding
pillars wired directly into `RhoFloor.LayerSliceMCFloor`, `RhoFloor.TC0FunnelFloor`,
`RhoFloor.ShadowDimensionFloor`, `RhoFloor.ForsterSignRankFloor`, `RhoFloor.CommunicationFloor`,
`RhoFloor.MetaComplexityOWFFloor`, `RhoFloor.Compression`, and `RhoFloor.RangeAvoidanceDeepFloor`:

1. **Section 1 — Adaptive "Treasure-Hunt" Static Cell-Probe Model (`ProbeTree`,
   `AdaptiveCellProbe`, `AdaptiveCellProbeDataStruct`), Non-Adaptive Embedding, & MNSW
   Communication/Rank Master Theorems:**
   * Formalizes completely general, non-generic static cell-probe data structures with `S` memory
     cells of width `w` bits (`table : Fin S → Bits w`) and adaptive `t`-probe decision trees
     `ProbeTree S w Out t`, where probe `i + 1`'s memory address depends arbitrarily on the `w`-bit
     word read at probe `i`.
   * Proves exact embedding of `NonAdaptiveCellProbeScheme` into `AdaptiveCellProbeDataStruct`,
     exact transcript cardinality `2 ^ (t * w)` and `(S * 2 ^ w) ^ t`, fixed-query output entropy
     floor `adaptive_cellprobe_distinct_outputs_le`, and exact database-table incompressibility
     `cellProbe_database_incompressibility` / `cellProbe_table_size_floor` (`|DB| ≤ 2 ^ (S * w)`,
     plus fractional recovery bounds).
   * Proves the Miltersen–Nisan–Safra–Wigderson (MNSW) two-party communication reduction
     `cellProbe_to_commProtocol` (`depth ≤ t * (Nat.clog 2 S + w) + 1`), AND the zero-slack exact
     transcript-rectangle matrix-rank, nonnegative shadow-rank, and Forster sign-rank master
     theorem `cellProbe_comm_lower_bound`:
     `nonnegRank, signRank, realRank ≤ (S * 2 ^ w) ^ t ≤ 2 ^ (t * (Nat.clog 2 S + w))`.

2. **Section 2 — Bulk / Batch `K`-Key Cell-Probe Attacks (`BulkCellProbe`) & Zero Amortization
   Discount on `secp256k1` and `secp384k1`:**
   * Proves unconditional bulk output-entropy and table-size floors (`bulk_cellProbe_entropy_floor`,
     `secp256k1_bulk_key_entropy_floor`): even with an unbounded hard drive `S`, extracting `K`
     independent target bits requires `K ≤ T_tot * w`, extracting `K` `secp256k1` private keys
     requires `255 * K ≤ T_tot * w`, and even restricting to `K` pairwise-distinct keys
     (`K ≤ 2 ^ 254`) requires `254 * K ≤ T_tot * w`.
   * Proves single-key and bulk `K`-key split-key tensor-rank cell-probe walls:
     - Single-key `secp256k1`: `255 ≤ t * (Nat.clog 2 S + w)` on split-key inner product and
       point-sum LSB, and `256 ≤ t * (Nat.clog 2 S + w)` on public-key equality;
     - Single-key `secp384k1` (all five `allSecp384k1Candidates`): `383 ≤ t * (Nat.clog 2 S + w)`;
     - Bulk `K`-key `secp256k1` (`secp256k1_bulk_cellProbe_floor`): exact rank `2 ^ (255 * K)`,
       forcing **`255 * K ≤ T_tot * (Nat.clog 2 S + w)`** (zero bulk amortization discount!);
     - Bulk `K`-key `secp384k1` (`secp384k1_bulk_cellProbe_floor`): **`383 * K ≤ T_tot * (Nat.clog 2 S + w)`**;
     - Bulk `K`-key `secp256k1` disjointness / distinctness cell-probe floor
       (`secp256k1_bulk_distinctness_cellProbe_floor`).

3. **Section 3 — Hint-Table + Short-Circuit Hybrids ("Storing the Distortion Function in Those
   Bits"):**
   * Models three concrete hybrid architectures pairing an adaptive `t`-probe `(S, w)` hard-drive
     hint stage (`L_tr := t * (Nat.clog 2 S + w)`, arbitrary hint width `L`) with a post-processing
     decoder combining the live inputs and precomputed hints:
     - `HybridTableMC`: multiplicative-complexity `MCCircuit` decoder of `m_dec` `AND` gates with
       unlimited free `XOR`/`XNOR`/`NOT` (`hybrid_table_mc_shadow_bound`,
       `hybrid_table_distortion_tradeoff`), proving **`255 ≤ L_tr + 2 * m_dec`** on `secp256k1`,
       **`383 ≤ L_tr + 2 * m_dec`** on all five `secp384k1` candidates, and bulk `K`-key tradeoffs
       **`255 * K ≤ T_tot * (Nat.clog 2 S + w) + 2 * m_dec`** and
       **`383 * K ≤ T_tot * (Nat.clog 2 S + w) + 2 * m_dec`**;
     - `HybridTableFunnel`: gauge-invariant `GF(2)`-affine rank-`r_dec` funnel decoder
       (`hybrid_table_funnel_shadow_bound`, `secp256k1_hybrid_table_funnel_floor`), proving
       **`255 ≤ L_tr + 2 * m_dec + f2LayerRank h`** on `secp256k1` and
       **`383 ≤ L_tr + 2 * m_dec + f2LayerRank h`** on `secp384k1`, invariant under EVERY
       `GF2AffineGauge W`;
     - `HybridTableB2`: depth-`d_dec` full-16-gate `B2Circuit` decoder
       (`hybrid_table_b2_depth_bound`, `secp256k1_hybrid_table_b2_depth_floor`), proving
       **`255 ≤ L_tr + 2 ^ d_dec / 2`** on `secp256k1` and **`383 ≤ L_tr + 2 ^ d_dec / 2`** on
       `secp384k1`.
   * Proves the **Hamming-Ball Lossy Phonebook Distortion Theorem**
     (`lossy_phonebook_single_key_distortion_floor`, `lossy_phonebook_distortion_floor`,
     `lossy_phonebook_circuit_collapses_to_exact_ecdlp`) directly via `MetaComplexityOWFFloor` and
     `Compression`: a compressed `S_bits`-bit phonebook + `s_dec`-gate `Cslib` decoder recovering
     `M` Bitcoin `secp256k1` keys within Hamming radius `r` pays the exact rate-distortion floor
     `M * (log₂ n - log₂ |Ball(256, r)|) ≤ S_bits + log₂ (multiCircuitCodeCount ...)` (with
     concrete Chernoff floors `170 * M`, `117 * M`, `49 * M` at `r = 16, 32, 64`), and any
     public-key lossy phonebook decoder collapses constructively into a `100%`-exact `secp256k1`
     ECDLP circuit.

4. **Section 4 — The 2025 Korten–Pitassi–Impagliazzo `NC⁰ Avoid ↔ Cell-Probe` Bridge:**
   * Defines `LocalPrinter m N k` (`NC⁰_k` truth-table printers), proves exact `k`-locality and
     linear-size `Cslib` `BoolCircuit` compilation (`LocalPrinter.exists_boolCircuit`).
   * Constructs the exact bidirectional equivalence `cellProbeAsNC0Printer` / `nc0PrinterAsCellProbe`
     identifying every `t`-probe `(S, w)` non-adaptive static cell-probe scheme on `N` queries with
     an `NC⁰_{t * w}` truth-table printer `Bits (S * w) → Bits N`.
   * Proves `avoid_witness_refutes_cellProbe_table` and `avoid_family_generator_refutes_all_cellProbe`:
     every `Avoid` witness `y*` avoiding `cellProbeAsNC0Printer P` is an explicit hard query-answer
     function that NO `S`-cell `w`-bit static table can represent.
   * Proves hub-cell locality collapse (`hub_cellProbe_residual_locality_drop`), hub-saturation
     refutation (`hub_cellProbe_saturated_refutable`), and the SplitBranch hub-peeling refutation
     theorem (`hub_cellProbe_printer_refutable`), including an explicit `2`-bit witness refutation
     whenever hub peeling drops residual probe locality to `1` (`t' = 1`, `w = 1`).
-/

@[expose] public section

set_option exponentiation.threshold 512

namespace RhoFloor.CellProbeHybridFloor

open scoped BigOperators Matrix
open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.Compression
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
open RhoFloor.LayerSliceMCFloor
open RhoFloor.TC0FunnelFloor
open RhoFloor.RangeAvoidance
open RhoFloor.RandomSelfRed
open RhoFloor.RandomSelfRedCircuit
open RhoFloor.MetaComplexityOWFFloor
open RhoFloor.RangeAvoidanceDeepFloor

/-! ## Section 1: Adaptive Static Cell-Probe Model, Non-Adaptive Embedding & MNSW Master Theorems -/

/-! ### 1.1 Adaptive Decision Trees (`ProbeTree`), Static Cell-Probe Structures & Non-Adaptive Embedding -/

/-- An adaptive `t`-probe decision tree over a static memory table of `S` cells, each holding a
`w`-bit word (`Bits w`), returning an answer of type `Out`. Probe `i + 1`'s cell address `addr`
may depend arbitrarily on all `w`-bit words read in probes `1, ..., i`, and a query may halt early
at any `.leaf`. -/
inductive ProbeTree (S w : ℕ) (Out : Type*) : ℕ → Type _ where
  | leaf {t : ℕ} (out : Out) : ProbeTree S w Out t
  | probe {t : ℕ} (addr : Fin S) (next : Bits w → ProbeTree S w Out t) : ProbeTree S w Out (t + 1)

namespace ProbeTree

/-- Evaluate a `ProbeTree` against a precomputed static table `tbl : Fin S → Bits w`. -/
def eval {S w : ℕ} {Out : Type*} : ∀ {t : ℕ}, ProbeTree S w Out t → (Fin S → Bits w) → Out
  | _, .leaf out, _ => out
  | _ + 1, .probe addr next, tbl => (next (tbl addr)).eval tbl

/-- Post-process the leaf outputs of a `ProbeTree` with `f : Out → Out'` using zero extra probes. -/
def map {S w : ℕ} {Out Out' : Type*} (f : Out → Out') :
    ∀ {t : ℕ}, ProbeTree S w Out t → ProbeTree S w Out' t
  | _, .leaf out => .leaf (f out)
  | _ + 1, .probe addr next => .probe addr (fun word => (next word).map f)

@[simp] theorem eval_map {S w : ℕ} {Out Out' : Type*} (f : Out → Out') :
    ∀ {t : ℕ} (T : ProbeTree S w Out t) (tbl : Fin S → Bits w),
      (T.map f).eval tbl = f (T.eval tbl)
  | _, .leaf _, _ => rfl
  | _ + 1, .probe addr next, tbl => eval_map f (next (tbl addr)) tbl

/-- Sequence of `t` `w`-bit words read along the adaptive root-to-leaf path (padded with all-zero
words if the tree terminates early at a `.leaf`). -/
def wordTranscript {S w : ℕ} {Out : Type*} :
    ∀ {t : ℕ}, ProbeTree S w Out t → (Fin S → Bits w) → (Fin t → Bits w)
  | _, .leaf _, _ => fun _ _ => false
  | _ + 1, .probe addr next, tbl => Fin.cons (tbl addr) ((next (tbl addr)).wordTranscript tbl)

/-- Deterministic replay of a fixed `ProbeTree` purely from its `t`-word transcript, without
accessing the table `tbl`. -/
def decodeWordTranscript {S w : ℕ} {Out : Type*} :
    ∀ {t : ℕ}, ProbeTree S w Out t → (Fin t → Bits w) → Out
  | _, .leaf out, _ => out
  | _ + 1, .probe _ next, tr => (next (tr 0)).decodeWordTranscript (Fin.tail tr)

theorem decodeWordTranscript_wordTranscript {S w : ℕ} {Out : Type*} :
    ∀ {t : ℕ} (T : ProbeTree S w Out t) (tbl : Fin S → Bits w),
      T.decodeWordTranscript (T.wordTranscript tbl) = T.eval tbl
  | _, .leaf _, _ => rfl
  | _ + 1, .probe addr next, tbl => by
      simp only [wordTranscript, decodeWordTranscript, eval, Fin.cons_zero, Fin.tail_cons]
      exact decodeWordTranscript_wordTranscript (next (tbl addr)) tbl

/-- Full `(address, word)` trace of length `t` for a nonempty table (`0 < S`), padding early leaves
with dummy probes to cell `0`. -/
def fullTrace {S w : ℕ} {Out : Type*} (hS : 0 < S) :
    ∀ {t : ℕ}, ProbeTree S w Out t → (Fin S → Bits w) → (Fin t → Fin S × Bits w)
  | 0, .leaf _, _ => Fin.elim0
  | _ + 1, .leaf _, tbl => fun _ => (⟨0, hS⟩, tbl ⟨0, hS⟩)
  | _ + 1, .probe addr next, tbl =>
      Fin.cons (addr, tbl addr) ((next (tbl addr)).fullTrace hS tbl)

/-- Query-side compatibility predicate: running `T` while feeding the words in `τ` visits the exact
cell addresses listed in `τ` (and cell `0` after any early leaf). -/
def matchesTrace {S w : ℕ} {Out : Type*} (hS : 0 < S) :
    ∀ {t : ℕ}, ProbeTree S w Out t → (Fin t → Fin S × Bits w) → Prop
  | 0, .leaf _, _ => True
  | _ + 1, .leaf _, τ => ∀ i, (τ i).1 = ⟨0, hS⟩
  | _ + 1, .probe addr next, τ => (τ 0).1 = addr ∧ (next (τ 0).2).matchesTrace hS (Fin.tail τ)

/-- Table-side compatibility predicate: every `(addr, word)` pair recorded in `τ` agrees with
`tbl addr = word`. -/
def tableMatchesTrace {S w t : ℕ} (tbl : Fin S → Bits w) (τ : Fin t → Fin S × Bits w) : Prop :=
  ∀ i : Fin t, tbl (τ i).1 = (τ i).2

/-- Output determined solely by the query tree `T` and a candidate trace `τ` (independent of `tbl`). -/
def evalTrace {S w : ℕ} {Out : Type*} :
    ∀ {t : ℕ}, ProbeTree S w Out t → (Fin t → Fin S × Bits w) → Out
  | _, .leaf out, _ => out
  | _ + 1, .probe _ next, τ => (next (τ 0).2).evalTrace (Fin.tail τ)

/-- Exact combinatorial rectangle characterization of adaptive cell-probe traces:
`(T, tbl)` produces trace `τ` iff `T` matches `τ` on the query side AND `tbl` matches `τ` on the
table side. -/
theorem matchesTrace_and_tableMatchesTrace_iff {S w : ℕ} {Out : Type*} (hS : 0 < S) :
    ∀ {t : ℕ} (T : ProbeTree S w Out t) (tbl : Fin S → Bits w) (τ : Fin t → Fin S × Bits w),
      (T.matchesTrace hS τ ∧ tableMatchesTrace tbl τ) ↔ T.fullTrace hS tbl = τ
  | 0, .leaf _, _, τ => by
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · intro _; exact ⟨trivial, fun i => Fin.elim0 i⟩
  | t + 1, .leaf _, tbl, τ => by
      constructor
      · rintro ⟨hA, hB⟩
        funext i
        have h1 := hA i
        have h2 := hB i
        rw [h1] at h2
        exact Prod.ext h1.symm h2
      · intro hEq
        subst hEq
        exact ⟨fun _ => rfl, fun _ => rfl⟩
  | t + 1, .probe addr next, tbl, τ => by
      constructor
      · rintro ⟨⟨haddr, htailA⟩, hB⟩
        have hword : tbl addr = (τ 0).2 := by
          have h0 := hB 0
          rwa [haddr] at h0
        have htailB : tableMatchesTrace tbl (Fin.tail τ) := fun i => hB i.succ
        have hrec := (matchesTrace_and_tableMatchesTrace_iff hS (next (tbl addr)) tbl (Fin.tail τ)).mp
          ⟨hword.symm ▸ htailA, htailB⟩
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [fullTrace, Fin.cons_zero]
          exact Prod.ext haddr.symm hword
        · simp only [fullTrace, Fin.cons_succ]
          exact congrFun hrec j
      · intro hEq
        subst hEq
        have hih := (matchesTrace_and_tableMatchesTrace_iff hS (next (tbl addr)) tbl
          ((next (tbl addr)).fullTrace hS tbl)).mpr rfl
        refine ⟨⟨rfl, ?_⟩, fun i => ?_⟩
        · simpa [fullTrace] using hih.1
        · refine Fin.cases ?_ (fun j => ?_) i
          · simp [fullTrace]
          · simpa [fullTrace] using hih.2 j

theorem evalTrace_fullTrace {S w : ℕ} {Out : Type*} (hS : 0 < S) :
    ∀ {t : ℕ} (T : ProbeTree S w Out t) (tbl : Fin S → Bits w),
      T.evalTrace (T.fullTrace hS tbl) = T.eval tbl
  | 0, .leaf _, _ => rfl
  | _ + 1, .leaf _, _ => rfl
  | _ + 1, .probe addr next, tbl => by
      simp only [fullTrace, evalTrace, eval, Fin.cons_zero, Fin.tail_cons]
      exact evalTrace_fullTrace hS (next (tbl addr)) tbl

/-- On a zero-cell table (`S = 0`), every `ProbeTree` must be a `.leaf`, so its value is constant
across all tables. -/
def zeroCellVal {w : ℕ} {Out : Type*} : ∀ {t : ℕ}, ProbeTree 0 w Out t → Out
  | _, .leaf out => out
  | _ + 1, .probe addr _ => Fin.elim0 addr

theorem eval_zeroCell {w : ℕ} {Out : Type*} :
    ∀ {t : ℕ} (T : ProbeTree 0 w Out t) (tbl : Fin 0 → Bits w),
      T.eval tbl = T.zeroCellVal
  | _, .leaf _, _ => rfl
  | _ + 1, .probe addr _, _ => Fin.elim0 addr

/-- Extract the next cell address at the root (or cell `0` for an early `.leaf`). -/
def headAddr {S w : ℕ} {Out : Type*} (hS : 0 < S) {t : ℕ} :
    ProbeTree S w Out (t + 1) → Fin S
  | .leaf _ => ⟨0, hS⟩
  | .probe addr _ => addr

/-- Advance one step along a `ProbeTree` given the `w`-bit word returned by memory. -/
def stepTree {S w : ℕ} {Out : Type*} {t : ℕ} :
    ProbeTree S w Out (t + 1) → Bits w → ProbeTree S w Out t
  | .leaf out, _ => .leaf out
  | .probe _ next, word => next word

theorem eval_stepTree {S w : ℕ} {Out : Type*} (hS : 0 < S) {t : ℕ}
    (T : ProbeTree S w Out (t + 1)) (tbl : Fin S → Bits w) :
    (T.stepTree (tbl (T.headAddr hS))).eval tbl = T.eval tbl := by
  cases T with
  | leaf out => rfl
  | probe addr next => rfl

/-- Extract the leaf value at depth `0`. -/
def leafVal {S w : ℕ} {Out : Type*} : ProbeTree S w Out 0 → Out
  | .leaf out => out

theorem eval_zero {S w : ℕ} {Out : Type*} (T : ProbeTree S w Out 0) (tbl : Fin S → Bits w) :
    T.eval tbl = T.leafVal := by
  cases T with
  | leaf out => rfl

end ProbeTree

/-- A static adaptive cell-probe data structure with a fixed precomputed table `table : Fin S → Bits w`
and adaptive `t`-probe query family `query : Q → ProbeTree S w Out t`. -/
structure AdaptiveCellProbe (Q : Type*) (S w : ℕ) (Out : Type*) (t : ℕ) : Type _ where
  query : Q → ProbeTree S w Out t
  table : Fin S → Bits w

/-- Evaluate an `AdaptiveCellProbe` on query `q : Q`. -/
def AdaptiveCellProbe.eval {Q : Type*} {S w : ℕ} {Out : Type*} {t : ℕ}
    (D : AdaptiveCellProbe Q S w Out t) (q : Q) : Out :=
  (D.query q).eval D.table

/-- A parametric static adaptive cell-probe data-structure scheme solving a bipartite problem
`Q × DB → Out`: preprocessing maps each database `db : DB` to a static `S`-cell table of `w`-bit
words, and each query `q : Q` runs an adaptive `t`-probe tree on `prep db`. -/
structure AdaptiveCellProbeDataStruct (Q DB : Type*) (S w : ℕ) (Out : Type*) (t : ℕ) : Type _ where
  query : Q → ProbeTree S w Out t
  prep : DB → (Fin S → Bits w)

/-- Evaluate an `AdaptiveCellProbeDataStruct` on query `q` and database `db`. -/
def AdaptiveCellProbeDataStruct.eval {Q DB : Type*} {S w : ℕ} {Out : Type*} {t : ℕ}
    (D : AdaptiveCellProbeDataStruct Q DB S w Out t) (q : Q) (db : DB) : Out :=
  (D.query q).eval (D.prep db)

/-- Fix a database `db` to specialize an `AdaptiveCellProbeDataStruct` to an `AdaptiveCellProbe`. -/
def AdaptiveCellProbeDataStruct.forDB {Q DB : Type*} {S w : ℕ} {Out : Type*} {t : ℕ}
    (D : AdaptiveCellProbeDataStruct Q DB S w Out t) (db : DB) : AdaptiveCellProbe Q S w Out t where
  query := D.query
  table := D.prep db

/-- Post-process outputs of an `AdaptiveCellProbeDataStruct` with zero additional probes. -/
def AdaptiveCellProbeDataStruct.mapOut {Q DB : Type*} {S w : ℕ} {Out Out' : Type*} {t : ℕ}
    (D : AdaptiveCellProbeDataStruct Q DB S w Out t) (f : Out → Out') :
    AdaptiveCellProbeDataStruct Q DB S w Out' t where
  query q := (D.query q).map f
  prep := D.prep

@[simp] theorem AdaptiveCellProbeDataStruct.eval_mapOut {Q DB : Type*} {S w : ℕ}
    {Out Out' : Type*} {t : ℕ} (D : AdaptiveCellProbeDataStruct Q DB S w Out t)
    (f : Out → Out') (q : Q) (db : DB) :
    (D.mapOut f).eval q db = f (D.eval q db) :=
  ProbeTree.eval_map f (D.query q) (D.prep db)

/-- A non-adaptive `t`-probe static cell-probe scheme: all `t` cell addresses `addrs q : Fin t → Fin S`
are chosen solely from `q` before reading the table, and `decode q` combines the `t` read words. -/
structure NonAdaptiveCellProbeScheme (Q : Type*) (S w : ℕ) (Out : Type*) (t : ℕ) : Type _ where
  addrs : Q → Fin t → Fin S
  decode : Q → (Fin t → Bits w) → Out

/-- Evaluate a `NonAdaptiveCellProbeScheme` on table `tbl` and query `q`. -/
def NonAdaptiveCellProbeScheme.eval {Q : Type*} {S w : ℕ} {Out : Type*} {t : ℕ}
    (P : NonAdaptiveCellProbeScheme Q S w Out t) (tbl : Fin S → Bits w) (q : Q) : Out :=
  P.decode q (fun p => tbl (P.addrs q p))

/-- A non-adaptive `t`-probe cell-probe data structure with a concrete table. -/
structure NonAdaptiveCellProbe (Q : Type*) (S w : ℕ) (Out : Type*) (t : ℕ) : Type _ where
  scheme : NonAdaptiveCellProbeScheme Q S w Out t
  table : Fin S → Bits w

/-- Evaluate a `NonAdaptiveCellProbe` on query `q`. -/
def NonAdaptiveCellProbe.eval {Q : Type*} {S w : ℕ} {Out : Type*} {t : ℕ}
    (D : NonAdaptiveCellProbe Q S w Out t) (q : Q) : Out :=
  D.scheme.eval D.table q

/-- Helper compiling a non-adaptive probe schedule into an equivalent `ProbeTree`. -/
def nonAdaptiveToProbeTree {S w : ℕ} {Out : Type*} :
    ∀ {t : ℕ}, (Fin t → Fin S) → ((Fin t → Bits w) → Out) → ProbeTree S w Out t
  | 0, _, dec => .leaf (dec Fin.elim0)
  | _ + 1, addrs, dec =>
      .probe (addrs 0) fun word =>
        nonAdaptiveToProbeTree (fun i => addrs i.succ) (fun rest => dec (Fin.cons word rest))

theorem nonAdaptiveToProbeTree_eval {S w : ℕ} {Out : Type*} :
    ∀ {t : ℕ} (addrs : Fin t → Fin S) (dec : (Fin t → Bits w) → Out) (tbl : Fin S → Bits w),
      (nonAdaptiveToProbeTree addrs dec).eval tbl = dec (fun p => tbl (addrs p))
  | 0, _, dec, _ => by
      simp only [nonAdaptiveToProbeTree, ProbeTree.eval]
      congr 1; funext i; exact Fin.elim0 i
  | _ + 1, addrs, dec, tbl => by
      simp only [nonAdaptiveToProbeTree, ProbeTree.eval]
      rw [nonAdaptiveToProbeTree_eval]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Exact embedding of any non-adaptive cell-probe data structure into `AdaptiveCellProbe` with
identical `S, w, t` and identical evaluation. -/
def NonAdaptiveCellProbe.toAdaptive {Q : Type*} {S w : ℕ} {Out : Type*} {t : ℕ}
    (D : NonAdaptiveCellProbe Q S w Out t) : AdaptiveCellProbe Q S w Out t where
  query q := nonAdaptiveToProbeTree (D.scheme.addrs q) (D.scheme.decode q)
  table := D.table

theorem NonAdaptiveCellProbe.toAdaptive_eval {Q : Type*} {S w : ℕ} {Out : Type*} {t : ℕ}
    (D : NonAdaptiveCellProbe Q S w Out t) (q : Q) :
    D.toAdaptive.eval q = D.eval q :=
  nonAdaptiveToProbeTree_eval (D.scheme.addrs q) (D.scheme.decode q) D.table

/-! ### 1.2 Exact Adaptive Transcript Cardinality, Output-Entropy, & Database-Incompressibility Bounds -/

/-- Exact cardinality of the `t`-probe `w`-bit word-transcript space: `2 ^ (t * w)`. -/
theorem adaptive_cellprobe_transcript_card (t w : ℕ) :
    Fintype.card (Fin t → Bits w) = 2 ^ (t * w) := by
  simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]

/-- Exact cardinality of the full `(address, word)` trace space: `(S * 2 ^ w) ^ t`. -/
theorem adaptive_cellprobe_fullTrace_card (S w t : ℕ) :
    Fintype.card (Fin t → Fin S × Bits w) = (S * 2 ^ w) ^ t := by
  simp only [Bits, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- Exact upper bound linking `(S * 2 ^ w) ^ t` to `2 ^ (t * (Nat.clog 2 S + w))`. -/
theorem traceCard_le_two_pow_clog (S w t : ℕ) :
    (S * 2 ^ w) ^ t ≤ 2 ^ (t * (Nat.clog 2 S + w)) := by
  have hS : S ≤ 2 ^ Nat.clog 2 S := Nat.le_pow_clog (by decide : 1 < 2) S
  calc (S * 2 ^ w) ^ t
      ≤ (2 ^ Nat.clog 2 S * 2 ^ w) ^ t := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hS) t
    _ = (2 ^ (Nat.clog 2 S + w)) ^ t := by rw [← pow_add]
    _ = 2 ^ ((Nat.clog 2 S + w) * t) := (pow_mul 2 _ t).symm
    _ = 2 ^ (t * (Nat.clog 2 S + w)) := by rw [mul_comm]

/-- **Adaptive Cell-Probe Distinct-Outputs Bound (`adaptive_cellprobe_distinct_outputs_le`):**
For ANY fixed adaptive `t`-probe tree `T : ProbeTree S w Out t`, as the memory table ranges over
ALL `2 ^ (S * w)` possible hard drives (even with arbitrarily large `S`!), `T` can produce at most
`2 ^ (t * w)` distinct outputs. -/
theorem adaptive_cellprobe_distinct_outputs_le {S w t : ℕ} {Out : Type*} [DecidableEq Out]
    (T : ProbeTree S w Out t) :
    (Finset.univ.image fun tbl : Fin S → Bits w => T.eval tbl).card ≤ 2 ^ (t * w) := by
  have hsub :
      (Finset.univ.image fun tbl : Fin S → Bits w => T.eval tbl) ⊆
      (Finset.univ : Finset (Fin t → Bits w)).image T.decodeWordTranscript := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨tbl, _, rfl⟩
    exact Finset.mem_image.mpr ⟨T.wordTranscript tbl, Finset.mem_univ _,
      T.decodeWordTranscript_wordTranscript tbl⟩
  calc (Finset.univ.image fun tbl : Fin S → Bits w => T.eval tbl).card
      ≤ ((Finset.univ : Finset (Fin t → Bits w)).image T.decodeWordTranscript).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin t → Bits w)).card := Finset.card_image_le
    _ = Fintype.card (Fin t → Bits w) := Finset.card_univ
    _ = 2 ^ (t * w) := adaptive_cellprobe_transcript_card t w

/-- **Fixed-Query Output-Entropy Probe Floor (`cellProbe_single_query_probe_floor`):**
Even with an unbounded hard drive `S`, if a single adaptive query `q` must emit a set of `M_out`
distinct answers across databases `db : DB`, then `M_out ≤ 2 ^ (t * w)`. -/
theorem cellProbe_single_query_probe_floor {Q DB Out : Type*} [Fintype DB] [DecidableEq Out]
    {S w t : ℕ} (D : AdaptiveCellProbeDataStruct Q DB S w Out t) (q : Q) :
    (Finset.univ.image fun db : DB => D.eval q db).card ≤ 2 ^ (t * w) := by
  have hsub :
      (Finset.univ.image fun db : DB => D.eval q db) ⊆
      (Finset.univ.image fun tbl : Fin S → Bits w => (D.query q).eval tbl) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨db, _, rfl⟩
    exact Finset.mem_image.mpr ⟨D.prep db, Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card hsub).trans (adaptive_cellprobe_distinct_outputs_le (D.query q))

/-- **Static Cell-Probe Database Incompressibility (`cellProbe_database_incompressibility`):**
If a single adaptive `t`-probe query family answers a space `DB` of distinguishable databases
(`db₁ ≠ db₂ → ∃ q, D.eval q db₁ ≠ D.eval q db₂`), then the hard-drive size `S * w` satisfies
`|DB| ≤ 2 ^ (S * w)`. -/
theorem cellProbe_database_incompressibility {Q DB Out : Type*} [Fintype DB] {S w t : ℕ}
    (D : AdaptiveCellProbeDataStruct Q DB S w Out t)
    (hsep : Function.Injective fun db : DB => fun q : Q => D.eval q db) :
    Fintype.card DB ≤ 2 ^ (S * w) := by
  have hinj : Function.Injective D.prep := fun db₁ db₂ hEq => by
    apply hsep
    funext q
    change (D.query q).eval (D.prep db₁) = (D.query q).eval (D.prep db₂)
    rw [hEq]
  have hcard := Fintype.card_le_of_injective D.prep hinj
  simpa only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]
    using hcard

/-- **Cell-Probe Table-Size Bit Floor (`cellProbe_table_size_floor`):**
1. Exact lossless bit floor: if `2 ^ B ≤ |DB|` distinguishable databases are represented by a single
   `t`-probe query family over `(S, w)` tables, then `B ≤ S * w`.
2. Fractional recovery floor: if an extractor `dec : (Fin S → Bits w) → DB` recovers at least a
   `pNum / pDen` fraction of databases from `D.prep db`, then `pNum * |DB| ≤ pDen * 2 ^ (S * w)`. -/
theorem cellProbe_table_size_floor {Q DB Out : Type*} [Fintype DB] [DecidableEq DB]
    {S w t : ℕ} (D : AdaptiveCellProbeDataStruct Q DB S w Out t) :
    (∀ B : ℕ, 2 ^ B ≤ Fintype.card DB →
      Function.Injective (fun db : DB => fun q : Q => D.eval q db) →
      B ≤ S * w) ∧
    (∀ (dec : (Fin S → Bits w) → DB) (pNum pDen : ℕ),
      pNum * Fintype.card DB ≤
        pDen * (Finset.univ.filter fun db : DB => dec (D.prep db) = db).card →
      pNum * Fintype.card DB ≤ pDen * 2 ^ (S * w)) := by
  constructor
  · intro B hB hsep
    have hle := hB.trans (cellProbe_database_incompressibility D hsep)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  · intro dec pNum pDen hfrac
    have hlossy := lossy_incompressibility D.prep dec pNum pDen hfrac
    simpa only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]
      using hlossy

/-! ### 1.3 MNSW Adaptive Communication Reduction (`cellProbe_to_commProtocol`) -/

/-- Helper: Alice transmits a `k`-bit message `msg x` bit-by-bit in a `CommProtocol`. -/
def commAliceBits {X Y Z : Type*} :
    ∀ (k : ℕ), (X → Bits k) → (Bits k → CommProtocol X Y Z) → CommProtocol X Y Z
  | 0, _, cont => cont Fin.elim0
  | k + 1, msg, cont =>
      .alice (fun x => msg x 0)
        (commAliceBits k (fun x => Fin.tail (msg x)) (fun tail => cont (Fin.cons true tail)))
        (commAliceBits k (fun x => Fin.tail (msg x)) (fun tail => cont (Fin.cons false tail)))

/-- Helper: Bob transmits a `k`-bit message `msg y` bit-by-bit in a `CommProtocol`. -/
def commBobBits {X Y Z : Type*} :
    ∀ (k : ℕ), (Y → Bits k) → (Bits k → CommProtocol X Y Z) → CommProtocol X Y Z
  | 0, _, cont => cont Fin.elim0
  | k + 1, msg, cont =>
      .bob (fun y => msg y 0)
        (commBobBits k (fun y => Fin.tail (msg y)) (fun tail => cont (Fin.cons true tail)))
        (commBobBits k (fun y => Fin.tail (msg y)) (fun tail => cont (Fin.cons false tail)))

private theorem commAliceBits_eval {X Y Z : Type*} :
    ∀ (k : ℕ) (msg : X → Bits k) (cont : Bits k → CommProtocol X Y Z) (x : X) (y : Y),
      (commAliceBits k msg cont).eval x y = (cont (msg x)).eval x y
  | 0, msg, cont, x, y => by
      have h0 : msg x = Fin.elim0 := funext fun i => Fin.elim0 i
      simp [commAliceBits, h0]
  | k + 1, msg, cont, x, y => by
      simp only [commAliceBits, CommProtocol.eval]
      cases h0 : msg x 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [commAliceBits_eval]
        have heq : Fin.cons false (Fin.tail (msg x)) = msg x := by
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [h0, Fin.tail]
        rw [heq]
      · simp only [↓reduceIte]
        rw [commAliceBits_eval]
        have heq : Fin.cons true (Fin.tail (msg x)) = msg x := by
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [h0, Fin.tail]
        rw [heq]

private theorem commBobBits_eval {X Y Z : Type*} :
    ∀ (k : ℕ) (msg : Y → Bits k) (cont : Bits k → CommProtocol X Y Z) (x : X) (y : Y),
      (commBobBits k msg cont).eval x y = (cont (msg y)).eval x y
  | 0, msg, cont, x, y => by
      have h0 : msg y = Fin.elim0 := funext fun i => Fin.elim0 i
      simp [commBobBits, h0]
  | k + 1, msg, cont, x, y => by
      simp only [commBobBits, CommProtocol.eval]
      cases h0 : msg y 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [commBobBits_eval]
        have heq : Fin.cons false (Fin.tail (msg y)) = msg y := by
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [h0, Fin.tail]
        rw [heq]
      · simp only [↓reduceIte]
        rw [commBobBits_eval]
        have heq : Fin.cons true (Fin.tail (msg y)) = msg y := by
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [h0, Fin.tail]
        rw [heq]

private theorem commAliceBits_depth_le {X Y Z : Type*} :
    ∀ (k d : ℕ) (msg : X → Bits k) (cont : Bits k → CommProtocol X Y Z),
      (∀ b, (cont b).depth ≤ d) → (commAliceBits k msg cont).depth ≤ k + d
  | 0, _, _, cont, hd => by simpa [commAliceBits] using hd Fin.elim0
  | k + 1, d, msg, cont, hd => by
      simp only [commAliceBits, CommProtocol.depth]
      have hT := commAliceBits_depth_le k d (fun x => Fin.tail (msg x))
        (fun tail => cont (Fin.cons true tail)) (fun tail => hd _)
      have hF := commAliceBits_depth_le k d (fun x => Fin.tail (msg x))
        (fun tail => cont (Fin.cons false tail)) (fun tail => hd _)
      omega

private theorem commBobBits_depth_le {X Y Z : Type*} :
    ∀ (k d : ℕ) (msg : Y → Bits k) (cont : Bits k → CommProtocol X Y Z),
      (∀ b, (cont b).depth ≤ d) → (commBobBits k msg cont).depth ≤ k + d
  | 0, _, _, cont, hd => by simpa [commBobBits] using hd Fin.elim0
  | k + 1, d, msg, cont, hd => by
      simp only [commBobBits, CommProtocol.depth]
      have hT := commBobBits_depth_le k d (fun y => Fin.tail (msg y))
        (fun tail => cont (Fin.cons true tail)) (fun tail => hd _)
      have hF := commBobBits_depth_le k d (fun y => Fin.tail (msg y))
        (fun tail => cont (Fin.cons false tail)) (fun tail => hd _)
      omega

/-- Core recursive MNSW compiler from a family of `t`-probe decision trees over a nonempty table
(`0 < S`) into a deterministic `CommProtocol` between Alice (holding `q`) and Bob (holding `tbl`). -/
def probeTreesToComm {Q : Type*} {S w : ℕ} (hS : 0 < S) :
    ∀ {t : ℕ}, (Q → ProbeTree S w Bool t) → CommProtocol Q (Fin S → Bits w) Bool
  | 0, query =>
      .alice (fun q => (query q).leafVal) (.leaf true) (.leaf false)
  | _ + 1, query =>
      let c := Nat.clog 2 S
      commAliceBits c (fun q => encodeNat c ((query q).headAddr hS).val) fun aBits =>
        let addr : Fin S := if h : decodeNat aBits < S then ⟨decodeNat aBits, h⟩ else ⟨0, hS⟩
        commBobBits w (fun tbl => tbl addr) fun word =>
          probeTreesToComm hS (fun q => (query q).stepTree word)

private theorem probeTreesToComm_eval {Q : Type*} {S w : ℕ} (hS : 0 < S) :
    ∀ {t : ℕ} (query : Q → ProbeTree S w Bool t) (q : Q) (tbl : Fin S → Bits w),
      (probeTreesToComm hS query).eval q tbl = (query q).eval tbl
  | 0, query, q, tbl => by
      rw [ProbeTree.eval_zero]
      cases h : (query q).leafVal <;> simp [probeTreesToComm, CommProtocol.eval, h]
  | t + 1, query, q, tbl => by
      unfold probeTreesToComm
      rw [commAliceBits_eval, commBobBits_eval, probeTreesToComm_eval hS]
      have hlt : ((query q).headAddr hS).val < 2 ^ Nat.clog 2 S :=
        lt_of_lt_of_le ((query q).headAddr hS).isLt (Nat.le_pow_clog (by decide : 1 < 2) S)
      have hdec : decodeNat (encodeNat (Nat.clog 2 S) ((query q).headAddr hS).val) =
          ((query q).headAddr hS).val := decodeNat_encodeNat _ _ hlt
      have haddr :
          (if h : decodeNat (encodeNat (Nat.clog 2 S) ((query q).headAddr hS).val) < S then
            (⟨decodeNat (encodeNat (Nat.clog 2 S) ((query q).headAddr hS).val), h⟩ : Fin S)
           else ⟨0, hS⟩) = (query q).headAddr hS := by
        simp only [hdec, Fin.is_lt, ↓reduceDIte, Fin.eta]
      rw [haddr, ProbeTree.eval_stepTree]

private theorem probeTreesToComm_depth_le {Q : Type*} {S w : ℕ} (hS : 0 < S) :
    ∀ {t : ℕ} (query : Q → ProbeTree S w Bool t),
      (probeTreesToComm hS query).depth ≤ t * (Nat.clog 2 S + w) + 1
  | 0, _ => by simp [probeTreesToComm, CommProtocol.depth]
  | t + 1, query => by
      unfold probeTreesToComm
      refine le_trans (commAliceBits_depth_le (Nat.clog 2 S) (w + (t * (Nat.clog 2 S + w) + 1)) _ _
        fun aBits => commBobBits_depth_le w (t * (Nat.clog 2 S + w) + 1) _ _ fun word =>
          probeTreesToComm_depth_le hS (fun q => (query q).stepTree word)) ?_
      exact le_of_eq (by ring)

/-- **Miltersen–Nisan–Safra–Wigderson (MNSW) Adaptive Cell-Probe to Communication Reduction
(`cellProbe_to_commProtocol`):**
Every adaptive `t`-probe static cell-probe data structure `D` with `S` cells of width `w` bits
compiles into an exact deterministic two-party `CommProtocol Q DB Bool` of depth at most
`t * (Nat.clog 2 S + w) + 1` (each adaptive probe costs `⌈log₂ S⌉` Alice address bits plus `w` Bob
word bits, plus `1` final answer bit from Alice). -/
def cellProbe_to_commProtocol {Q DB : Type*} {S w t : ℕ}
    (D : AdaptiveCellProbeDataStruct Q DB S w Bool t) : CommProtocol Q DB Bool :=
  match S, D with
  | 0, D => .alice (fun q => (D.query q).zeroCellVal) (.leaf true) (.leaf false)
  | _ + 1, D => (probeTreesToComm (Nat.succ_pos _) D.query).comap id D.prep

theorem cellProbe_to_commProtocol_spec {Q DB : Type*} {S w t : ℕ}
    (D : AdaptiveCellProbeDataStruct Q DB S w Bool t) :
    (∀ q db, (cellProbe_to_commProtocol D).eval q db = D.eval q db) ∧
    (cellProbe_to_commProtocol D).depth ≤ t * (Nat.clog 2 S + w) + 1 ∧
    (cellProbe_to_commProtocol D).leafCount ≤ 2 ^ (t * (Nat.clog 2 S + w) + 1) := by
  cases S with
  | zero =>
      refine ⟨fun q db => ?_, ?_, ?_⟩
      · unfold cellProbe_to_commProtocol AdaptiveCellProbeDataStruct.eval
        rw [ProbeTree.eval_zeroCell]
        cases h : (D.query q).zeroCellVal <;> simp [CommProtocol.eval, h]
      · simp [cellProbe_to_commProtocol, CommProtocol.depth]
      · have h2 : 2 ^ 1 ≤ 2 ^ (t * (Nat.clog 2 0 + w) + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        simpa [cellProbe_to_commProtocol, CommProtocol.leafCount] using h2
  | succ S' =>
      have hev : ∀ q db, (cellProbe_to_commProtocol D).eval q db = D.eval q db := fun q db => by
        unfold cellProbe_to_commProtocol
        rw [CommProtocol.eval_comap]
        exact probeTreesToComm_eval (Nat.succ_pos S') D.query q (D.prep db)
      have hdep : (cellProbe_to_commProtocol D).depth ≤ t * (Nat.clog 2 (S' + 1) + w) + 1 := by
        unfold cellProbe_to_commProtocol
        rw [CommProtocol.depth_comap]
        exact probeTreesToComm_depth_le (Nat.succ_pos S') D.query
      have hleaf : (cellProbe_to_commProtocol D).leafCount ≤ 2 ^ (t * (Nat.clog 2 (S' + 1) + w) + 1) :=
        (cellProbe_to_commProtocol D).leafCount_le_two_pow_depth.trans
          (Nat.pow_le_pow_right (by decide) hdep)
      exact ⟨hev, hdep, hleaf⟩

/-! ### 1.4 Zero-Slack Exact Trace-Rectangle Rank, Shadow-Rank, Sign-Rank & Communication Master Theorem -/

/-- Monotonicity helper for `HasRealFact`. -/
theorem hasRealFact_mono_dim {X Y : Type*} {r₁ r₂ : ℕ} {M : Matrix X Y ℝ}
    (hr : r₁ ≤ r₂) (h : HasRealFact r₁ M) : HasRealFact r₂ M := by
  rcases h with ⟨A, B, rfl⟩
  refine ⟨Matrix.of fun i k => if hk : k.val < r₁ then A i ⟨k.val, hk⟩ else 0,
    Matrix.of fun k j => if hk : k.val < r₁ then B ⟨k.val, hk⟩ j else 0, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  symm
  have hsplit :
      (∑ k : Fin r₂, (if hk : k.val < r₁ then A i ⟨k.val, hk⟩ else 0) *
        (if hk : k.val < r₁ then B ⟨k.val, hk⟩ j else 0)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin r₂ => k.val < r₁),
        (if hk : k.val < r₁ then A i ⟨k.val, hk⟩ * B ⟨k.val, hk⟩ j else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < r₁ <;> simp [hk]
  rw [hsplit]
  refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val (n := r₁)) heq))
    (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.isLt hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
    (fun k hk => by simp [(Finset.mem_filter.mp hk).2])

/-- **Zero-Slack Exact Trace-Rectangle Nonnegative Shadow Factorization (`cellProbe_hasNonnegFact_exact`):**
For any `0 < S`, every adaptive `t`-probe cell-probe data structure `D` yields an exact
nonnegative factorization of `boolZeroOneMatrix D.eval` of dimension `(S * 2 ^ w) ^ t` (one
rank-`1` trace rectangle per full `(addr, word)` trace `τ`, with ZERO `+1` overhead). -/
theorem cellProbe_hasNonnegFact_exact {Q DB : Type*} {S w t : ℕ} (hS : 0 < S)
    (D : AdaptiveCellProbeDataStruct Q DB S w Bool t) :
    HasNonnegFact ((S * 2 ^ w) ^ t) (boolZeroOneMatrix D.eval) := by
  classical
  let e : (Fin t → Fin S × Bits w) ≃ Fin ((S * 2 ^ w) ^ t) :=
    Fintype.equivFinOfCardEq (adaptive_cellprobe_fullTrace_card S w t)
  refine ⟨Matrix.of fun q k =>
      if (D.query q).matchesTrace hS (e.symm k) ∧ (D.query q).evalTrace (e.symm k) = true
      then (1 : ℝ) else 0,
    Matrix.of fun k db =>
      if ProbeTree.tableMatchesTrace (D.prep db) (e.symm k) then (1 : ℝ) else 0,
    fun q k => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num,
    fun k db => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num, ?_⟩
  ext q db
  simp only [boolZeroOneMatrix, Matrix.of_apply, Matrix.mul_apply]
  set τ₀ := (D.query q).fullTrace hS (D.prep db)
  have hterm : ∀ k : Fin ((S * 2 ^ w) ^ t),
      (if (D.query q).matchesTrace hS (e.symm k) ∧ (D.query q).evalTrace (e.symm k) = true
       then (1 : ℝ) else 0) *
      (if ProbeTree.tableMatchesTrace (D.prep db) (e.symm k) then (1 : ℝ) else 0) =
      if k = e τ₀ then (if D.eval q db then (1 : ℝ) else 0) else 0 := fun k => by
    by_cases hk : k = e τ₀
    · subst hk
      have hsymm : e.symm (e τ₀) = τ₀ := e.symm_apply_apply τ₀
      have hmatch := (ProbeTree.matchesTrace_and_tableMatchesTrace_iff hS (D.query q) (D.prep db) τ₀).mpr rfl
      have hev : (D.query q).evalTrace τ₀ = D.eval q db :=
        ProbeTree.evalTrace_fullTrace hS (D.query q) (D.prep db)
      simp only [hsymm, hmatch.1, hmatch.2, true_and, hev, ↓reduceIte, mul_one]
    · have hne : τ₀ ≠ e.symm k := fun h => hk (by rw [h, e.apply_symm_apply])
      have hnot : ¬ ((D.query q).matchesTrace hS (e.symm k) ∧
          ProbeTree.tableMatchesTrace (D.prep db) (e.symm k)) :=
        fun h => hne ((ProbeTree.matchesTrace_and_tableMatchesTrace_iff hS _ _ _).mp h)
      simp only [hk, ↓reduceIte]
      by_cases hA : (D.query q).matchesTrace hS (e.symm k)
      · have hB : ¬ ProbeTree.tableMatchesTrace (D.prep db) (e.symm k) := fun hb => hnot ⟨hA, hb⟩
        simp [hB]
      · simp [hA]
  simp_rw [hterm]
  simp [Finset.sum_ite_eq']

/-- **Zero-Slack Exact Trace-Rectangle Real Factorization (`cellProbe_hasRealFact_exact`):**
For any `0 < S`, every adaptive `t`-probe cell-probe data structure `D` yields an exact real
factorization of `boolSignMatrix D.eval` of dimension `(S * 2 ^ w) ^ t`. -/
theorem cellProbe_hasRealFact_exact {Q DB : Type*} {S w t : ℕ} (hS : 0 < S)
    (D : AdaptiveCellProbeDataStruct Q DB S w Bool t) :
    HasRealFact ((S * 2 ^ w) ^ t) (boolSignMatrix D.eval) := by
  classical
  let e : (Fin t → Fin S × Bits w) ≃ Fin ((S * 2 ^ w) ^ t) :=
    Fintype.equivFinOfCardEq (adaptive_cellprobe_fullTrace_card S w t)
  refine ⟨Matrix.of fun q k =>
      if (D.query q).matchesTrace hS (e.symm k)
      then (boolSign ((D.query q).evalTrace (e.symm k)) : ℝ) else 0,
    Matrix.of fun k db =>
      if ProbeTree.tableMatchesTrace (D.prep db) (e.symm k) then (1 : ℝ) else 0, ?_⟩
  ext q db
  simp only [boolSignMatrix, Matrix.of_apply, Matrix.mul_apply]
  set τ₀ := (D.query q).fullTrace hS (D.prep db)
  have hterm : ∀ k : Fin ((S * 2 ^ w) ^ t),
      (if (D.query q).matchesTrace hS (e.symm k)
       then (boolSign ((D.query q).evalTrace (e.symm k)) : ℝ) else 0) *
      (if ProbeTree.tableMatchesTrace (D.prep db) (e.symm k) then (1 : ℝ) else 0) =
      if k = e τ₀ then (boolSign (D.eval q db) : ℝ) else 0 := fun k => by
    by_cases hk : k = e τ₀
    · subst hk
      have hsymm : e.symm (e τ₀) = τ₀ := e.symm_apply_apply τ₀
      have hmatch := (ProbeTree.matchesTrace_and_tableMatchesTrace_iff hS (D.query q) (D.prep db) τ₀).mpr rfl
      have hev : (D.query q).evalTrace τ₀ = D.eval q db :=
        ProbeTree.evalTrace_fullTrace hS (D.query q) (D.prep db)
      simp only [hsymm, hmatch.1, hmatch.2, hev, ↓reduceIte, mul_one]
    · have hne : τ₀ ≠ e.symm k := fun h => hk (by rw [h, e.apply_symm_apply])
      have hnot : ¬ ((D.query q).matchesTrace hS (e.symm k) ∧
          ProbeTree.tableMatchesTrace (D.prep db) (e.symm k)) :=
        fun h => hne ((ProbeTree.matchesTrace_and_tableMatchesTrace_iff hS _ _ _).mp h)
      simp only [hk, ↓reduceIte]
      by_cases hA : (D.query q).matchesTrace hS (e.symm k)
      · have hB : ¬ ProbeTree.tableMatchesTrace (D.prep db) (e.symm k) := fun hb => hnot ⟨hA, hb⟩
        simp [hB]
      · simp [hA]
  simp_rw [hterm]
  simp [Finset.sum_ite_eq']

/-- Unconditional (valid for ALL `S`, including `S = 0`!) nonnegative shadow-rank, real-rank, and
Forster sign-rank upper bounds for any adaptive `t`-probe cell-probe data structure. -/
theorem cellProbe_rank_ceilings {Q DB : Type*} {S w t : ℕ}
    (D : AdaptiveCellProbeDataStruct Q DB S w Bool t) :
    HasNonnegFact (2 ^ (t * (Nat.clog 2 S + w))) (boolZeroOneMatrix D.eval) ∧
    nonnegRank (boolZeroOneMatrix D.eval) ≤ 2 ^ (t * (Nat.clog 2 S + w)) ∧
    HasRealFact (2 ^ (t * (Nat.clog 2 S + w))) (boolSignMatrix D.eval) ∧
    signRank (boolSignMatrix D.eval) ≤ 2 ^ (t * (Nat.clog 2 S + w)) := by
  cases S with
  | zero =>
      have h1 : 1 ≤ 2 ^ (t * (Nat.clog 2 0 + w)) := Nat.one_le_two_pow
      have hN1 : HasNonnegFact 1 (boolZeroOneMatrix D.eval) := by
        refine ⟨Matrix.of fun q _ => if (D.query q).zeroCellVal then (1 : ℝ) else 0,
          Matrix.of fun _ _ => (1 : ℝ),
          fun q _ => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num,
          fun _ _ => by dsimp only [Matrix.of_apply]; norm_num, ?_⟩
        ext q db
        simp only [boolZeroOneMatrix, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one, mul_one,
          AdaptiveCellProbeDataStruct.eval, ProbeTree.eval_zeroCell]
      have hR1 : HasRealFact 1 (boolSignMatrix D.eval) := by
        refine ⟨Matrix.of fun q _ => (boolSign (D.query q).zeroCellVal : ℝ),
          Matrix.of fun _ _ => (1 : ℝ), ?_⟩
        ext q db
        simp only [boolSignMatrix, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one, mul_one,
          AdaptiveCellProbeDataStruct.eval, ProbeTree.eval_zeroCell]
      have hN := hasNonnegFact_mono h1 hN1
      have hR := hasRealFact_mono_dim h1 hR1
      exact ⟨hN, nonnegRank_le_of_hasNonnegFact hN, hR,
        hasRealFact_implies_signRank_le (isSignMatrix_boolSignMatrix D.eval) hR⟩
  | succ S' =>
      have hle := traceCard_le_two_pow_clog (S' + 1) w t
      have hN := hasNonnegFact_mono hle (cellProbe_hasNonnegFact_exact (Nat.succ_pos S') D)
      have hR := hasRealFact_mono_dim hle (cellProbe_hasRealFact_exact (Nat.succ_pos S') D)
      exact ⟨hN, nonnegRank_le_of_hasNonnegFact hN, hR,
        hasRealFact_implies_signRank_le (isSignMatrix_boolSignMatrix D.eval) hR⟩

/-- **Communication & Rank to Cell-Probe Master Lower Bound (`cellProbe_comm_lower_bound`):**
For ANY bipartite function `F : Q → DB → Bool` solved by an adaptive `t`-probe `(S, w)` static
cell-probe data structure `D`:
1. `nonnegRank (boolZeroOneMatrix F) ≤ 2 ^ (t * (Nat.clog 2 S + w))`,
2. `signRank (boolSignMatrix F) ≤ 2 ^ (t * (Nat.clog 2 S + w))`,
3. `[Fintype DB] → (boolSignMatrix F).rank ≤ 2 ^ (t * (Nat.clog 2 S + w))`,
4. For ANY exponent `C`, if `2 ^ C ≤ nonnegRank (boolZeroOneMatrix F)`, OR
   `2 ^ C ≤ signRank (boolSignMatrix F)`, OR `2 ^ C ≤ (boolSignMatrix F).rank`, then
   **`C ≤ t * (Nat.clog 2 S + w)`**!
5. If every deterministic `CommProtocol Q DB Bool` computing `F` requires depth `≥ C`, then
   `C ≤ t * (Nat.clog 2 S + w) + 1`. -/
theorem cellProbe_comm_lower_bound {Q DB : Type*} [Fintype DB] {S w t : ℕ}
    (F : Q → DB → Bool) (D : AdaptiveCellProbeDataStruct Q DB S w Bool t)
    (hD : ∀ q db, D.eval q db = F q db) :
    nonnegRank (boolZeroOneMatrix F) ≤ 2 ^ (t * (Nat.clog 2 S + w)) ∧
    signRank (boolSignMatrix F) ≤ 2 ^ (t * (Nat.clog 2 S + w)) ∧
    (boolSignMatrix F).rank ≤ 2 ^ (t * (Nat.clog 2 S + w)) ∧
    (∀ C : ℕ,
      (2 ^ C ≤ nonnegRank (boolZeroOneMatrix F) ∨
       2 ^ C ≤ signRank (boolSignMatrix F) ∨
       2 ^ C ≤ (boolSignMatrix F).rank) →
      C ≤ t * (Nat.clog 2 S + w)) ∧
    (∀ C : ℕ,
      (∀ P : CommProtocol Q DB Bool, (∀ q db, P.eval q db = F q db) → C ≤ P.depth) →
      C ≤ t * (Nat.clog 2 S + w) + 1) := by
  have hfeq : D.eval = F := funext fun q => funext fun db => hD q db
  obtain ⟨_, hnn, hR, hsr⟩ := cellProbe_rank_ceilings D
  rw [hfeq] at hnn hR hsr
  have hrk : (boolSignMatrix F).rank ≤ 2 ^ (t * (Nat.clog 2 S + w)) :=
    hasRealFact_implies_rank_le hR
  refine ⟨hnn, hsr, hrk, ?_, ?_⟩
  · intro C hC
    have hpow : 2 ^ C ≤ 2 ^ (t * (Nat.clog 2 S + w)) := by
      rcases hC with h | h | h
      · exact h.trans hnn
      · exact h.trans hsr
      · exact h.trans hrk
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  · intro C hcomm
    obtain ⟨hev, hdep, _⟩ := cellProbe_to_commProtocol_spec D
    exact (hcomm (cellProbe_to_commProtocol D) (fun q db => (hev q db).trans (hD q db))).trans hdep

/-! ## Section 2: Bulk / Batch `K`-Key Cell-Probe Attacks & Zero Amortization on `secp256k1` & `secp384k1` -/

/-! ### 2.1 Bulk `K`-Key Cell-Probe Model & Unconditional Output-Entropy Tradeoffs -/

/-- A bulk / batch `K`-key static cell-probe attack: receives `K` queries simultaneously, performs
`T_tot` total adaptive `w`-bit probes into an `S`-cell hard drive, and emits `K` answers. -/
abbrev BulkCellProbe (K : ℕ) (Q : Type*) (S w : ℕ) (Out : Type*) (T_tot : ℕ) : Type _ :=
  AdaptiveCellProbe (Fin K → Q) S w (Fin K → Out) T_tot

/-- Parametric bulk / batch `K`-key static cell-probe data structure across a database space `DB`. -/
abbrev BulkCellProbeDataStruct (K : ℕ) (Q DB : Type*) (S w : ℕ) (Out : Type*) (T_tot : ℕ) : Type _ :=
  AdaptiveCellProbeDataStruct (Fin K → Q) DB S w (Fin K → Out) T_tot

/-- **Unconditional Bulk Output-Entropy & Memory-Probe Tradeoff (`bulk_cellProbe_entropy_floor`):**
For ANY `K`-key batch adaptive cell-probe structure making `T_tot` `w`-bit probes into an `S`-cell
hard drive:
1. Even with an arbitrarily large hard drive `S`, at any fixed batch query `qs : Fin K → Q`, the
   number of distinct `K`-tuple outputs produced across databases `db : DB` is at most
   `2 ^ (T_tot * w)`. In particular, if `M_out` distinct `K`-tuples must be produced,
   `M_out ≤ 2 ^ (T_tot * w)` (and `2 ^ B ≤ M_out → B ≤ T_tot * w`).
2. Simultaneously, if distinct databases differ on at least one batch query, `|DB| ≤ 2 ^ (S * w)`. -/
theorem bulk_cellProbe_entropy_floor {K S w T_tot : ℕ} {Q DB Out : Type*}
    [Fintype DB] [DecidableEq Out]
    (D : BulkCellProbeDataStruct K Q DB S w Out T_tot) :
    (∀ qs : Fin K → Q,
      (Finset.univ.image fun db : DB => D.eval qs db).card ≤ 2 ^ (T_tot * w)) ∧
    (∀ (qs : Fin K → Q) (B : ℕ),
      2 ^ B ≤ (Finset.univ.image fun db : DB => D.eval qs db).card →
      B ≤ T_tot * w) ∧
    (Function.Injective (fun db : DB => fun qs : Fin K → Q => D.eval qs db) →
      Fintype.card DB ≤ 2 ^ (S * w)) := by
  refine ⟨fun qs => cellProbe_single_query_probe_floor D qs,
    fun qs B hB => (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (hB.trans (cellProbe_single_query_probe_floor D qs)),
    fun hsep => cellProbe_database_incompressibility D hsep⟩

/-- Exact pure-`ℕ` lower bound on descending factorials: `(N - K) ^ K ≤ Nat.descFactorial N K`. -/
private theorem sub_pow_le_descFactorial (N : ℕ) :
    ∀ K : ℕ, (N - K) ^ K ≤ Nat.descFactorial N K
  | 0 => by simp
  | K + 1 => by
      rw [Nat.descFactorial_succ, pow_succ']
      have h1 : N - (K + 1) ≤ N - K := by omega
      have hpow : (N - (K + 1)) ^ K ≤ (N - K) ^ K := Nat.pow_le_pow_left h1 K
      exact Nat.mul_le_mul h1 (hpow.trans (sub_pow_le_descFactorial N K))

/-- Exact cardinality of pairwise-distinct `K`-tuples in a finite type `α`:
`Fintype.card {f : Fin K → α // Function.Injective f} = Nat.descFactorial (Fintype.card α) K`. -/
private theorem card_injective_fin_tuples (α : Type*) [Fintype α] [DecidableEq α] (K : ℕ) :
    Fintype.card {f : Fin K → α // Function.Injective f} = Nat.descFactorial (Fintype.card α) K := by
  let e : {f : Fin K → α // Function.Injective f} ≃ (Fin K ↪ α) :=
    { toFun := fun f => ⟨f.1, f.2⟩
      invFun := fun f => ⟨f.1, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin]

/-- **Concrete `secp256k1` Bulk `K`-Key Shift-Oracle / Batch-Recovery Entropy Floor
(`secp256k1_bulk_key_entropy_floor`):**
1. Recovering `K` independent target bits (`2 ^ K` bit patterns) at a fixed query batch forces
   **`K ≤ T_tot * w`** (even with infinite table size `S`!).
2. Recovering all `K` private keys of a `secp256k1` key batch (surjecting onto `Fin K → ZMod n`,
   e.g. via a key-shift oracle `db = s : Fin K → ZMod n` returning `i ↦ dlog(P_i) + s_i`):
   **`Secp256k1.n ^ K ≤ 2 ^ (T_tot * w)`** and **`255 * K ≤ T_tot * w`**, AND
   **`255 * K ≤ S * w`**!
3. Even when restricted to **`K` pairwise-distinct `secp256k1` keys** (`K ≤ 2 ^ 254`):
   `2 ^ (254 * K) ≤ Nat.descFactorial Secp256k1.n K ≤ 2 ^ (T_tot * w)`, forcing
   **`254 * K ≤ T_tot * w`**! -/
theorem secp256k1_bulk_key_entropy_floor {K S w T_tot : ℕ} :
    (∀ (Q DB : Type*) [Fintype DB] (D : BulkCellProbeDataStruct K Q DB S w Bool T_tot)
      (qs : Fin K → Q),
      Function.Surjective (fun db : DB => D.eval qs db) →
      K ≤ T_tot * w) ∧
    (∀ (Q : Type*) (D : BulkCellProbeDataStruct K Q (Fin K → ZMod Secp256k1.n) S w
      (ZMod Secp256k1.n) T_tot) (qs : Fin K → Q),
      Function.Injective (fun db : Fin K → ZMod Secp256k1.n => D.eval qs db) →
      Secp256k1.n ^ K ≤ 2 ^ (T_tot * w) ∧ 255 * K ≤ T_tot * w ∧ 255 * K ≤ S * w) ∧
    (∀ (Q : Type*), K ≤ 2 ^ 254 →
      ∀ (D : BulkCellProbeDataStruct K Q {ks : Fin K → ZMod Secp256k1.n // Function.Injective ks}
        S w (ZMod Secp256k1.n) T_tot) (qs : Fin K → Q),
      Function.Injective (fun db => D.eval qs db) →
      254 * K ≤ T_tot * w ∧ 254 * K ≤ S * w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q DB _ D qs hsurj
    have hcard : (Finset.univ.image fun db : DB => D.eval qs db).card = 2 ^ K := by
      have huniv : (Finset.univ.image fun db : DB => D.eval qs db) = Finset.univ := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact hsurj v
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact (bulk_cellProbe_entropy_floor D).2.1 qs K (le_of_eq hcard.symm)
  · intro Q D qs hinj
    have himg : (Finset.univ.image fun db : Fin K → ZMod Secp256k1.n => D.eval qs db).card =
        Secp256k1.n ^ K := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
    have hTpow : Secp256k1.n ^ K ≤ 2 ^ (T_tot * w) :=
      himg ▸ (bulk_cellProbe_entropy_floor D).1 qs
    have hn255 : 2 ^ (255 * K) ≤ Secp256k1.n ^ K := by
      calc 2 ^ (255 * K) = (2 ^ 255) ^ K := by rw [pow_mul]
        _ ≤ Secp256k1.n ^ K := Nat.pow_le_pow_left Secp256k1.n_bit_bounds.1 K
    have hTw : 255 * K ≤ T_tot * w :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hn255.trans hTpow)
    have hsep : Function.Injective (fun db => fun qs' => D.eval qs' db) := fun db₁ db₂ hEq =>
      hinj (congrFun hEq qs)
    have hSw_pow : Secp256k1.n ^ K ≤ 2 ^ (S * w) := by
      have hc := (bulk_cellProbe_entropy_floor D).2.2 hsep
      simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using hc
    have hSw : 255 * K ≤ S * w :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hn255.trans hSw_pow)
    exact ⟨hTpow, hTw, hSw⟩
  · intro Q hK D qs hinj
    have hcard_inj : Fintype.card {ks : Fin K → ZMod Secp256k1.n // Function.Injective ks} =
        Nat.descFactorial Secp256k1.n K := by
      simpa only [ZMod.card] using card_injective_fin_tuples (ZMod Secp256k1.n) K
    have h254_base : 2 ^ 254 ≤ Secp256k1.n - K := by
      have hn := Secp256k1.n_bit_bounds.1
      have h255 : 2 ^ 255 = 2 ^ 254 + 2 ^ 254 := by
        rw [show (255 : ℕ) = 254 + 1 by decide, pow_succ]; ring
      omega
    have h254 : 2 ^ (254 * K) ≤ Nat.descFactorial Secp256k1.n K := by
      calc 2 ^ (254 * K) = (2 ^ 254) ^ K := by rw [pow_mul]
        _ ≤ (Secp256k1.n - K) ^ K := Nat.pow_le_pow_left h254_base K
        _ ≤ Nat.descFactorial Secp256k1.n K := sub_pow_le_descFactorial Secp256k1.n K
    have himg : (Finset.univ.image fun db => D.eval qs db).card =
        Nat.descFactorial Secp256k1.n K := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard_inj]
    have hTw : 254 * K ≤ T_tot * w :=
      (bulk_cellProbe_entropy_floor D).2.1 qs (254 * K) (himg ▸ h254)
    have hsep : Function.Injective (fun db => fun qs' => D.eval qs' db) := fun db₁ db₂ hEq =>
      hinj (congrFun hEq qs)
    have hSw_pow : Nat.descFactorial Secp256k1.n K ≤ 2 ^ (S * w) := by
      have hc := (bulk_cellProbe_entropy_floor D).2.2 hsep
      rwa [hcard_inj] at hc
    have hSw : 254 * K ≤ S * w :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h254.trans hSw_pow)
    exact ⟨hTw, hSw⟩

/-! ### 2.2 Bulk `K`-Key Split-Key Tensor-Rank Cell-Probe Walls on `secp256k1` & `secp384k1` -/

/-- Exact bijection packing `K` bit-vectors of length `b` into a flat `(K * b)`-bit vector. -/
def cubeBlocksEquiv (K b : ℕ) : (Fin K → Cube b) ≃ Cube (K * b) where
  toFun xs idx := xs (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  invFun v i j := v (finProdFinEquiv (i, j))
  left_inv xs := by funext i j; simp
  right_inv v := by
    funext idx
    change v (finProdFinEquiv (finProdFinEquiv.symm idx)) = v idx
    rw [Equiv.apply_symm_apply]

/-- XOR parity of a `K`-bit vector `v : Fin K → Bool` (`true` iff the count of `true` bits is odd). -/
def xorParity {K : ℕ} (v : Fin K → Bool) : Bool :=
  (Finset.univ.filter fun i : Fin K => v i = true).card % 2 == 1

theorem innerProdMod2_cubeBlocksEquiv {K b : ℕ} (xs ys : Fin K → Cube b) :
    innerProdMod2 (cubeBlocksEquiv K b xs) (cubeBlocksEquiv K b ys) =
      xorParity (fun i : Fin K => innerProdMod2 (xs i) (ys i)) := by
  unfold innerProdMod2 xorParity
  have hcard :
      (Finset.univ.filter fun idx : Fin (K * b) =>
        cubeBlocksEquiv K b xs idx && cubeBlocksEquiv K b ys idx).card =
      ∑ i : Fin K, (Finset.univ.filter fun j : Fin b => xs i j && ys i j).card := by
    have hbij :
        (Finset.univ.filter fun idx : Fin (K * b) =>
          cubeBlocksEquiv K b xs idx && cubeBlocksEquiv K b ys idx).card =
        (Finset.univ.filter fun p : Fin K × Fin b => xs p.1 p.2 && ys p.1 p.2).card := by
      refine Finset.card_bij (fun idx _ => finProdFinEquiv.symm idx) ?_ ?_ ?_
      · intro idx hidx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩
      · intro idx₁ _ idx₂ _ hEq
        exact finProdFinEquiv.symm.injective hEq
      · intro p hp
        refine ⟨finProdFinEquiv p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          finProdFinEquiv.symm_apply_apply p⟩
        have hp' := (Finset.mem_filter.mp hp).2
        dsimp only [cubeBlocksEquiv, Equiv.coe_fn_mk]
        rwa [finProdFinEquiv.symm_apply_apply]
    rw [hbij]
    have hpart :
        (Finset.univ.filter fun p : Fin K × Fin b => xs p.1 p.2 && ys p.1 p.2) =
        Finset.univ.biUnion fun i : Fin K =>
          (Finset.univ.filter fun j : Fin b => xs i j && ys i j).image (fun j => (i, j)) := by
      ext ⟨i, j⟩
      simp
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
      exact hne (congrArg Prod.fst hEq).symm
  rw [hcard]
  have hmod :
      (∑ i : Fin K, (Finset.univ.filter fun j : Fin b => xs i j && ys i j).card) % 2 =
      (Finset.univ.filter fun i : Fin K =>
        ((Finset.univ.filter fun j : Fin b => xs i j && ys i j).card % 2 == 1) = true).card % 2 := by
    let g : Fin K → ℕ := fun i => (Finset.univ.filter fun j : Fin b => xs i j && ys i j).card
    have hsum_mod : ∀ s : Finset (Fin K),
        (∑ i ∈ s, g i) % 2 = (s.filter fun i => (g i % 2 == 1) = true).card % 2 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.filter_insert]
          by_cases hodd : (g a % 2 == 1) = true
          · rw [ite_eq_left hodd,
              Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
            have hga : g a % 2 = 1 := by simpa using hodd
            omega
          · rw [ite_eq_right hodd]
            have hga : g a % 2 = 0 := by
              rcases Nat.mod_two_eq_zero_or_one (g a) with h0 | h1
              · exact h0
              · exfalso; apply hodd; simp [h1]
            omega
    exact hsum_mod Finset.univ
  rw [hmod]

/-- Helper simplifying `encodeNat 383 (shortScalarEquiv hN x).val.val = x`. -/
private theorem encodeNat_shortScalarEquiv {N : ℕ} (hN : 2 ^ 383 < N) (x : Cube 383) :
    encodeNat 383 (shortScalarEquiv hN x).val.val = x :=
  (shortScalarEquiv hN).left_inv x

/-- Bulk `K`-key `secp256k1` split-key inner-product parity: XOR of `K` independent `secp256k1`
split-key inner products `secpSplitInnerProd (Ps i) (Qs i)`. -/
noncomputable def bulkSecpSplitInnerProd (K : ℕ) (Ps Qs : Fin K → ShortKeys) : Bool :=
  xorParity (fun i : Fin K => secpSplitInnerProd (Ps i) (Qs i))

/-- Bulk `K`-key `secp384k1` split-key inner-product parity for any 384-bit candidate `c`. -/
def bulkSecp384k1SplitInnerProd (c : J0CurveParams) (K : ℕ)
    (xs ys : Fin K → ShortScalars c.n 383) : Bool :=
  xorParity (fun i : Fin K => secp384k1SplitInnerProd c (xs i) (ys i))

/-- Exact equivalence `(Fin K → ShortKeys) ≃ Cube (K * 255)`. -/
noncomputable def bulkShortKeyEquiv (K : ℕ) : Cube (K * 255) ≃ (Fin K → ShortKeys) :=
  (cubeBlocksEquiv K 255).symm.trans (Equiv.piCongrRight fun _ => shortKeyEquiv)

/-- Exact equivalence `(Fin K → ShortScalars c.n 383) ≃ Cube (K * 383)` whenever `2^383 < c.n`. -/
def bulkShortScalarEquiv {c : J0CurveParams} (hN : 2 ^ 383 < c.n) (K : ℕ) :
    Cube (K * 383) ≃ (Fin K → ShortScalars c.n 383) :=
  (cubeBlocksEquiv K 383).symm.trans (Equiv.piCongrRight fun _ => shortScalarEquiv hN)

theorem bulkSecpSplitInnerProd_equiv (K : ℕ) (u v : Cube (K * 255)) :
    bulkSecpSplitInnerProd K (bulkShortKeyEquiv K u) (bulkShortKeyEquiv K v) =
      innerProdMod2 u v := by
  unfold bulkSecpSplitInnerProd bulkShortKeyEquiv
  simp only [Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    secpSplitInnerProd_shortKeyEquiv]
  rw [← innerProdMod2_cubeBlocksEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem bulkSecp384k1SplitInnerProd_equiv {c : J0CurveParams} (hN : 2 ^ 383 < c.n)
    (K : ℕ) (u v : Cube (K * 383)) :
    bulkSecp384k1SplitInnerProd c K (bulkShortScalarEquiv hN K u) (bulkShortScalarEquiv hN K v) =
      innerProdMod2 u v := by
  unfold bulkSecp384k1SplitInnerProd bulkShortScalarEquiv secp384k1SplitInnerProd
  simp only [Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    encodeNat_shortScalarEquiv]
  rw [← innerProdMod2_cubeBlocksEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Exact real rank of the `K`-key bulk `secp256k1` split-key sign matrix: **`2 ^ (255 * K)`**! -/
theorem bulkSecpSplitInnerProd_realRank (K : ℕ) :
    (boolSignMatrix (bulkSecpSplitInnerProd K)).rank = 2 ^ (255 * K) := by
  have hsub : (boolSignMatrix (bulkSecpSplitInnerProd K)).submatrix
      (bulkShortKeyEquiv K) (bulkShortKeyEquiv K) = ipMatrix (K * 255) := by
    ext u v
    simp [ipMatrix, boolSignMatrix, bulkSecpSplitInnerProd_equiv]
  have hrk : ((boolSignMatrix (bulkSecpSplitInnerProd K)).submatrix
      (bulkShortKeyEquiv K) (bulkShortKeyEquiv K)).rank =
      (boolSignMatrix (bulkSecpSplitInnerProd K)).rank := by
    have hle1 : ((boolSignMatrix (bulkSecpSplitInnerProd K)).submatrix
        (bulkShortKeyEquiv K) (bulkShortKeyEquiv K)).rank ≤
        (boolSignMatrix (bulkSecpSplitInnerProd K)).rank := by
      have h1 : (boolSignMatrix (bulkSecpSplitInnerProd K)).submatrix
          (bulkShortKeyEquiv K) (bulkShortKeyEquiv K) =
          (Matrix.of fun u P => if bulkShortKeyEquiv K u = P then (1 : ℝ) else 0) *
          boolSignMatrix (bulkSecpSplitInnerProd K) *
          (Matrix.of fun Q v => if Q = bulkShortKeyEquiv K v then (1 : ℝ) else 0) := by
        ext u v
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply]
        have hinner : ∀ Q : Fin K → ShortKeys,
            (∑ P : Fin K → ShortKeys, (if bulkShortKeyEquiv K u = P then (1 : ℝ) else 0) *
              boolSignMatrix (bulkSecpSplitInnerProd K) P Q) =
            boolSignMatrix (bulkSecpSplitInnerProd K) (bulkShortKeyEquiv K u) Q := fun Q => by
          have hrew : ∀ P, (if bulkShortKeyEquiv K u = P then (1 : ℝ) else 0) *
              boolSignMatrix (bulkSecpSplitInnerProd K) P Q =
              if P = bulkShortKeyEquiv K u then
                boolSignMatrix (bulkSecpSplitInnerProd K) (bulkShortKeyEquiv K u) Q
              else 0 := fun P => by
            by_cases h : P = bulkShortKeyEquiv K u
            · subst h; simp
            · have h' : bulkShortKeyEquiv K u ≠ P := Ne.symm h
              simp [h, h']
          simp_rw [hrew]; simp [Finset.sum_ite_eq']
        simp_rw [hinner]
        have houter : ∀ Q, boolSignMatrix (bulkSecpSplitInnerProd K) (bulkShortKeyEquiv K u) Q *
            (if Q = bulkShortKeyEquiv K v then (1 : ℝ) else 0) =
            if Q = bulkShortKeyEquiv K v then
              boolSignMatrix (bulkSecpSplitInnerProd K) (bulkShortKeyEquiv K u) (bulkShortKeyEquiv K v)
            else 0 := fun Q => by
          by_cases h : Q = bulkShortKeyEquiv K v <;> simp [h]
        simp_rw [houter]; simp [Finset.sum_ite_eq']
      rw [h1]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have hle2 : (boolSignMatrix (bulkSecpSplitInnerProd K)).rank ≤
        ((boolSignMatrix (bulkSecpSplitInnerProd K)).submatrix
          (bulkShortKeyEquiv K) (bulkShortKeyEquiv K)).rank := by
      have h2 : boolSignMatrix (bulkSecpSplitInnerProd K) =
          (Matrix.of fun P u => if (bulkShortKeyEquiv K).symm P = u then (1 : ℝ) else 0) *
          ((boolSignMatrix (bulkSecpSplitInnerProd K)).submatrix
            (bulkShortKeyEquiv K) (bulkShortKeyEquiv K)) *
          (Matrix.of fun v Q => if v = (bulkShortKeyEquiv K).symm Q then (1 : ℝ) else 0) := by
        ext P Q
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply]
        have hinner : ∀ v : Cube (K * 255),
            (∑ u : Cube (K * 255), (if (bulkShortKeyEquiv K).symm P = u then (1 : ℝ) else 0) *
              boolSignMatrix (bulkSecpSplitInnerProd K) (bulkShortKeyEquiv K u)
                (bulkShortKeyEquiv K v)) =
            boolSignMatrix (bulkSecpSplitInnerProd K) P (bulkShortKeyEquiv K v) := fun v => by
          have hrew : ∀ u, (if (bulkShortKeyEquiv K).symm P = u then (1 : ℝ) else 0) *
              boolSignMatrix (bulkSecpSplitInnerProd K) (bulkShortKeyEquiv K u)
                (bulkShortKeyEquiv K v) =
              if u = (bulkShortKeyEquiv K).symm P then
                boolSignMatrix (bulkSecpSplitInnerProd K) P (bulkShortKeyEquiv K v)
              else 0 := fun u => by
            by_cases h : u = (bulkShortKeyEquiv K).symm P
            · subst h; simp
            · have h' : (bulkShortKeyEquiv K).symm P ≠ u := Ne.symm h
              simp [h, h']
          simp_rw [hrew]; simp [Finset.sum_ite_eq']
        simp_rw [hinner]
        have houter : ∀ v, boolSignMatrix (bulkSecpSplitInnerProd K) P (bulkShortKeyEquiv K v) *
            (if v = (bulkShortKeyEquiv K).symm Q then (1 : ℝ) else 0) =
            if v = (bulkShortKeyEquiv K).symm Q then
              boolSignMatrix (bulkSecpSplitInnerProd K) P Q
            else 0 := fun v => by
          by_cases h : v = (bulkShortKeyEquiv K).symm Q
          · subst h; simp
          · simp [h]
        simp_rw [houter]; simp [Finset.sum_ite_eq']
      conv_lhs => rw [h2]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    exact le_antisymm hle1 hle2
  rw [← hrk, hsub, ipMatrix_realRank (K * 255), mul_comm]

/-- Helper: any `HasRealFact r` for `bulkSecpSplitInnerProd K` implies `2 ^ (255 * K) ≤ r`. -/
theorem bulkSecpSplitInnerProd_hasRealFact_ge {K r : ℕ}
    (hR : HasRealFact r (boolSignMatrix (bulkSecpSplitInnerProd K))) :
    2 ^ (255 * K) ≤ r := by
  have hsub : (boolSignMatrix (bulkSecpSplitInnerProd K)).submatrix
      (bulkShortKeyEquiv K) (bulkShortKeyEquiv K) = ipMatrix (K * 255) := by
    ext u v; simp [ipMatrix, boolSignMatrix, bulkSecpSplitInnerProd_equiv]
  have hRip : HasRealFact r (ipMatrix (K * 255)) := by
    rw [← hsub]
    exact hasRealFact_comap (bulkShortKeyEquiv K) (bulkShortKeyEquiv K) hR
  have hle : 2 ^ (K * 255) ≤ r := by
    rw [← ipMatrix_realRank (K * 255)]
    exact hasRealFact_implies_rank_le hRip
  rwa [mul_comm] at hle

/-- Helper: any `HasRealFact r` for `bulkSecp384k1SplitInnerProd c384 K` implies `2 ^ (383 * K) ≤ r`. -/
theorem bulkSecp384k1SplitInnerProd_hasRealFact_ge
    (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates) {K r : ℕ}
    (hR : HasRealFact r (boolSignMatrix (bulkSecp384k1SplitInnerProd c384 K))) :
    2 ^ (383 * K) ≤ r := by
  have h383 : 2 ^ 383 < c384.n := all_secp384k1_n_gt_2pow383 c384 hc
  let e := bulkShortScalarEquiv h383 K
  have hsub : (boolSignMatrix (bulkSecp384k1SplitInnerProd c384 K)).submatrix e e =
      ipMatrix (K * 383) := by
    ext u v; simp [e, ipMatrix, boolSignMatrix, bulkSecp384k1SplitInnerProd_equiv]
  have hRip : HasRealFact r (ipMatrix (K * 383)) := by
    rw [← hsub]
    exact hasRealFact_comap e e hR
  have hle : 2 ^ (K * 383) ≤ r := by
    rw [← ipMatrix_realRank (K * 383)]
    exact hasRealFact_implies_rank_le hRip
  rwa [mul_comm] at hle

/-- **Single-Key `secp256k1` Static Cell-Probe Walls (`secp256k1_cellProbe_floor`):**
For ANY hard-drive cell count `S`, word width `w`, and adaptive probe budget `t`:
1. Split-key inner product `secpSplitInnerProd`: **`255 ≤ t * (Nat.clog 2 S + w)`** (and
   `2 ^ 255 ≤ (S * 2 ^ w) ^ t` for `0 < S`).
2. Public-key equality `decide (P = Q)`: **`Secp256k1.n ≤ 2 ^ (t * (Nat.clog 2 S + w))`** and
   **`256 ≤ t * (Nat.clog 2 S + w)`**.
3. Split-key point-sum LSB `decide (secpDlog (P + Q) % 2 = 1)`: **`255 ≤ t * (Nat.clog 2 S + w)`**. -/
theorem secp256k1_cellProbe_floor {S w t : ℕ} :
    (∀ D : AdaptiveCellProbeDataStruct ShortKeys ShortKeys S w Bool t,
      (∀ P Q, D.eval P Q = secpSplitInnerProd P Q) →
      255 ≤ t * (Nat.clog 2 S + w) ∧ (0 < S → 2 ^ 255 ≤ (S * 2 ^ w) ^ t)) ∧
    (∀ D : AdaptiveCellProbeDataStruct Secp256k1.Subgroup Secp256k1.Subgroup S w Bool t,
      (∀ P Q, D.eval P Q = decide (P = Q)) →
      Secp256k1.n ≤ 2 ^ (t * (Nat.clog 2 S + w)) ∧ 256 ≤ t * (Nat.clog 2 S + w)) ∧
    (∀ D : AdaptiveCellProbeDataStruct Secp256k1.Subgroup Secp256k1.Subgroup S w Bool t,
      (∀ P Q, D.eval P Q = decide (secpDlog (P + Q) % 2 = 1)) →
      255 ≤ t * (Nat.clog 2 S + w)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D hD
    have hfeq : D.eval = secpSplitInnerProd := funext fun P => funext fun Q => hD P Q
    have hR := (cellProbe_rank_ceilings D).2.2.1
    rw [hfeq] at hR
    have hsub : secpSplitInnerProdMatrix.submatrix shortKeyEquiv shortKeyEquiv = ipMatrix 255 := by
      ext x y
      simp [secpSplitInnerProdMatrix, ipMatrix, boolSignMatrix, secpSplitInnerProd_shortKeyEquiv]
    have hRip : HasRealFact (2 ^ (t * (Nat.clog 2 S + w))) (ipMatrix 255) := by
      rw [← hsub]
      exact hasRealFact_comap shortKeyEquiv shortKeyEquiv hR
    have hpow : 2 ^ 255 ≤ 2 ^ (t * (Nat.clog 2 S + w)) := by
      rw [← ipMatrix_realRank 255]
      exact hasRealFact_implies_rank_le hRip
    refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow, fun hS => ?_⟩
    have hRex := cellProbe_hasRealFact_exact hS D
    rw [hfeq] at hRex
    have hRipEx : HasRealFact ((S * 2 ^ w) ^ t) (ipMatrix 255) := by
      rw [← hsub]
      exact hasRealFact_comap shortKeyEquiv shortKeyEquiv hRex
    rw [← ipMatrix_realRank 255]
    exact hasRealFact_implies_rank_le hRipEx
  · intro D hD
    have hfeq : D.eval = fun P Q => decide (P = Q) := funext fun P => funext fun Q => hD P Q
    have hN := (cellProbe_rank_ceilings D).1
    rw [hfeq] at hN
    have hid : boolZeroOneMatrix (fun P Q : Secp256k1.Subgroup => decide (P = Q)) =
        (1 : Matrix Secp256k1.Subgroup Secp256k1.Subgroup ℝ) := by
      ext P Q
      by_cases h : P = Q <;> simp [boolZeroOneMatrix, Matrix.one_apply, h]
    rw [hid] at hN
    have hrk : (1 : Matrix Secp256k1.Subgroup Secp256k1.Subgroup ℝ).rank = Secp256k1.n := by
      have hdet : (1 : Matrix Secp256k1.Subgroup Secp256k1.Subgroup ℝ).det ≠ 0 := by simp
      rw [Matrix.rank_of_det_ne_zero hdet, Secp256k1.card_subgroup]
    have hnle : Secp256k1.n ≤ 2 ^ (t * (Nat.clog 2 S + w)) := by
      rw [← hrk]
      exact hasNonnegFact_implies_rank_le hN
    have hlt255 : 2 ^ 255 < 2 ^ (t * (Nat.clog 2 S + w)) :=
      lt_of_lt_of_le (by decide : 2 ^ 255 < Secp256k1.n) hnle
    have h256 : 256 ≤ t * (Nat.clog 2 S + w) := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt255
      omega
    exact ⟨hnle, h256⟩
  · intro D hD
    have hcomm := (cellProbe_comm_lower_bound (fun P Q => decide (secpDlog (P + Q) % 2 = 1)) D hD).2.2.2.2
      256 (fun P hP => (secp256k1_split_key_sum_lsb_comm_ge_256 P hP).2)
    omega

/-- **Single-Key `secp384k1` Static Cell-Probe Wall Across All Five Audited Candidates
(`secp384k1_cellProbe_floor`):**
For EVERY `c384 ∈ allSecp384k1Candidates`, every adaptive `t`-probe `(S, w)` cell-probe data
structure computing `secp384k1SplitInnerProd c384` satisfies **`383 ≤ t * (Nat.clog 2 S + w)`**
(and `2 ^ 383 ≤ (S * 2 ^ w) ^ t` for `0 < S`). -/
theorem secp384k1_cellProbe_floor (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates)
    {S w t : ℕ}
    (D : AdaptiveCellProbeDataStruct (ShortScalars c384.n 383) (ShortScalars c384.n 383) S w Bool t)
    (hD : ∀ x y, D.eval x y = secp384k1SplitInnerProd c384 x y) :
    383 ≤ t * (Nat.clog 2 S + w) ∧ (0 < S → 2 ^ 383 ≤ (S * 2 ^ w) ^ t) := by
  have h383 : 2 ^ 383 < c384.n := all_secp384k1_n_gt_2pow383 c384 hc
  let e := shortScalarEquiv h383
  have hfeq : D.eval = secp384k1SplitInnerProd c384 := funext fun x => funext fun y => hD x y
  have hsub : (secp384k1SplitInnerProdMatrix c384).submatrix e e = ipMatrix 383 := by
    ext x y
    simp only [secp384k1SplitInnerProdMatrix, ipMatrix, boolSignMatrix, Matrix.submatrix_apply,
      Matrix.of_apply, secp384k1SplitInnerProd, e, encodeNat_shortScalarEquiv]
  have hR := (cellProbe_rank_ceilings D).2.2.1
  rw [hfeq] at hR
  have hRip : HasRealFact (2 ^ (t * (Nat.clog 2 S + w))) (ipMatrix 383) := by
    rw [← hsub]
    exact hasRealFact_comap e e hR
  have hpow : 2 ^ 383 ≤ 2 ^ (t * (Nat.clog 2 S + w)) := by
    rw [← ipMatrix_realRank 383]
    exact hasRealFact_implies_rank_le hRip
  refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow, fun hS => ?_⟩
  have hRex := cellProbe_hasRealFact_exact hS D
  rw [hfeq] at hRex
  have hRipEx : HasRealFact ((S * 2 ^ w) ^ t) (ipMatrix 383) := by
    rw [← hsub]
    exact hasRealFact_comap e e hRex
  rw [← ipMatrix_realRank 383]
  exact hasRealFact_implies_rank_le hRipEx

/-- **Bulk `K`-Key `secp256k1` Cell-Probe Wall — ZERO Bulk Amortization Discount
(`secp256k1_bulk_cellProbe_floor`):**
For EVERY batch size `K`, hard-drive cell count `S`, word width `w`, and total adaptive probe
budget `T_tot`:
1. Computing even the single XOR bit `bulkSecpSplitInnerProd K Ps Qs` forces
   **`255 * K ≤ T_tot * (Nat.clog 2 S + w)`** (and `2 ^ (255 * K) ≤ (S * 2 ^ w) ^ T_tot` for `0 < S`).
2. Computing all `K` individual split-key inner products `i ↦ secpSplitInnerProd (Ps i) (Qs i)`
   via a `BulkCellProbeDataStruct` forces the EXACT SAME **`255 * K ≤ T_tot * (Nat.clog 2 S + w)`**!
   Hence `K` simultaneous independent keys cost at least `K ×` the single-key cell-probe work! -/
theorem secp256k1_bulk_cellProbe_floor {K S w T_tot : ℕ} :
    (∀ D : AdaptiveCellProbeDataStruct (Fin K → ShortKeys) (Fin K → ShortKeys) S w Bool T_tot,
      (∀ Ps Qs, D.eval Ps Qs = bulkSecpSplitInnerProd K Ps Qs) →
      255 * K ≤ T_tot * (Nat.clog 2 S + w) ∧ (0 < S → 2 ^ (255 * K) ≤ (S * 2 ^ w) ^ T_tot)) ∧
    (∀ D : BulkCellProbeDataStruct K ShortKeys (Fin K → ShortKeys) S w Bool T_tot,
      (∀ Ps Qs i, D.eval Ps Qs i = secpSplitInnerProd (Ps i) (Qs i)) →
      255 * K ≤ T_tot * (Nat.clog 2 S + w) ∧ (0 < S → 2 ^ (255 * K) ≤ (S * 2 ^ w) ^ T_tot)) := by
  have hsingle :
      ∀ D : AdaptiveCellProbeDataStruct (Fin K → ShortKeys) (Fin K → ShortKeys) S w Bool T_tot,
        (∀ Ps Qs, D.eval Ps Qs = bulkSecpSplitInnerProd K Ps Qs) →
        255 * K ≤ T_tot * (Nat.clog 2 S + w) ∧ (0 < S → 2 ^ (255 * K) ≤ (S * 2 ^ w) ^ T_tot) := by
    intro D hD
    have hfeq : D.eval = bulkSecpSplitInnerProd K := funext fun Ps => funext fun Qs => hD Ps Qs
    have hR := (cellProbe_rank_ceilings D).2.2.1
    rw [hfeq] at hR
    have hpow := bulkSecpSplitInnerProd_hasRealFact_ge hR
    refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow, fun hS => ?_⟩
    have hRex := cellProbe_hasRealFact_exact hS D
    rw [hfeq] at hRex
    exact bulkSecpSplitInnerProd_hasRealFact_ge hRex
  refine ⟨hsingle, fun D hD => ?_⟩
  apply hsingle (D.mapOut xorParity)
  intro Ps Qs
  rw [AdaptiveCellProbeDataStruct.eval_mapOut]
  unfold bulkSecpSplitInnerProd
  congr 1
  funext i
  exact hD Ps Qs i

/-- **Bulk `K`-Key `secp384k1` Cell-Probe Wall Across All Five Audited Candidates
(`secp384k1_bulk_cellProbe_floor`):**
For EVERY `c384 ∈ allSecp384k1Candidates` and EVERY batch size `K`, computing either
`bulkSecp384k1SplitInnerProd c384 K` or the `K`-bit vector `i ↦ secp384k1SplitInnerProd c384 (xs i) (ys i)`
forces **`383 * K ≤ T_tot * (Nat.clog 2 S + w)`** (and `2 ^ (383 * K) ≤ (S * 2 ^ w) ^ T_tot` for `0 < S`)! -/
theorem secp384k1_bulk_cellProbe_floor (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates)
    {K S w T_tot : ℕ} :
    (∀ D : AdaptiveCellProbeDataStruct (Fin K → ShortScalars c384.n 383)
        (Fin K → ShortScalars c384.n 383) S w Bool T_tot,
      (∀ xs ys, D.eval xs ys = bulkSecp384k1SplitInnerProd c384 K xs ys) →
      383 * K ≤ T_tot * (Nat.clog 2 S + w) ∧ (0 < S → 2 ^ (383 * K) ≤ (S * 2 ^ w) ^ T_tot)) ∧
    (∀ D : BulkCellProbeDataStruct K (ShortScalars c384.n 383)
        (Fin K → ShortScalars c384.n 383) S w Bool T_tot,
      (∀ xs ys i, D.eval xs ys i = secp384k1SplitInnerProd c384 (xs i) (ys i)) →
      383 * K ≤ T_tot * (Nat.clog 2 S + w) ∧ (0 < S → 2 ^ (383 * K) ≤ (S * 2 ^ w) ^ T_tot)) := by
  have hsingle :
      ∀ D : AdaptiveCellProbeDataStruct (Fin K → ShortScalars c384.n 383)
          (Fin K → ShortScalars c384.n 383) S w Bool T_tot,
        (∀ xs ys, D.eval xs ys = bulkSecp384k1SplitInnerProd c384 K xs ys) →
        383 * K ≤ T_tot * (Nat.clog 2 S + w) ∧ (0 < S → 2 ^ (383 * K) ≤ (S * 2 ^ w) ^ T_tot) := by
    intro D hD
    have hfeq : D.eval = bulkSecp384k1SplitInnerProd c384 K :=
      funext fun xs => funext fun ys => hD xs ys
    have hR := (cellProbe_rank_ceilings D).2.2.1
    rw [hfeq] at hR
    have hpow := bulkSecp384k1SplitInnerProd_hasRealFact_ge c384 hc hR
    refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow, fun hS => ?_⟩
    have hRex := cellProbe_hasRealFact_exact hS D
    rw [hfeq] at hRex
    exact bulkSecp384k1SplitInnerProd_hasRealFact_ge c384 hc hRex
  refine ⟨hsingle, fun D hD => ?_⟩
  apply hsingle (D.mapOut xorParity)
  intro xs ys
  rw [AdaptiveCellProbeDataStruct.eval_mapOut]
  unfold bulkSecp384k1SplitInnerProd
  congr 1
  funext i
  exact hD xs ys i

/-- **Bulk `K`-Key `secp256k1` Pairwise-Distinctness Cell-Probe Floor
(`secp256k1_bulk_distinctness_cellProbe_floor`):**
Suppose Alice holds `K` `secp256k1` public keys (`Ps : Fin K → Secp256k1.Subgroup`) and Bob holds
a preprocessed hard drive of `K` `secp256k1` public keys (`Qs`), and an adaptive `T_tot`-probe
cell-probe data structure tests whether Alice's set and Bob's set coincide (`Set.range Ps = Set.range Qs`,
or whether `Ps` and `Qs` are pairwise disjoint via a `K`-subset fooling set!). Using the
`Finset.powersetCard K` identity fooling set of size `Secp256k1.n.choose K`, any adaptive
`T_tot`-probe `(S, w)` cell-probe structure deciding whether two `K`-element sets of `secp256k1`
keys are equal (or testing `∀ x ∈ A, x ∈ B`) requires:
1. `Secp256k1.n.choose K ≤ 2 ^ (T_tot * (Nat.clog 2 S + w))`,
2. Whenever `K ≤ 2 ^ 127`: **`128 * K ≤ T_tot * (Nat.clog 2 S + w)`**! -/
theorem secp256k1_bulk_distinctness_cellProbe_floor {K S w T_tot : ℕ}
    (D : AdaptiveCellProbeDataStruct
      (Finset.powersetCard K (Finset.univ : Finset Secp256k1.Subgroup))
      (Finset.powersetCard K (Finset.univ : Finset Secp256k1.Subgroup)) S w Bool T_tot)
    (hD : ∀ A B, D.eval A B = decide (A = B)) :
    Secp256k1.n.choose K ≤ 2 ^ (T_tot * (Nat.clog 2 S + w)) ∧
    (K ≤ 2 ^ 127 → 128 * K ≤ T_tot * (Nat.clog 2 S + w)) := by
  let α := Finset.powersetCard K (Finset.univ : Finset Secp256k1.Subgroup)
  have hcard : Fintype.card α = Secp256k1.n.choose K := by
    simp only [α, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Secp256k1.card_subgroup]
  have hfeq : D.eval = fun A B => decide (A = B) := funext fun A => funext fun B => hD A B
  have hN := (cellProbe_rank_ceilings D).1
  rw [hfeq] at hN
  have hid : boolZeroOneMatrix (fun A B : α => decide (A = B)) = (1 : Matrix α α ℝ) := by
    ext A B; by_cases h : A = B <;> simp [boolZeroOneMatrix, Matrix.one_apply, h]
  rw [hid] at hN
  have hrk : (1 : Matrix α α ℝ).rank = Secp256k1.n.choose K := by
    have hdet : (1 : Matrix α α ℝ).det ≠ 0 := by simp
    rw [Matrix.rank_of_det_ne_zero hdet, hcard]
  have hch : Secp256k1.n.choose K ≤ 2 ^ (T_tot * (Nat.clog 2 S + w)) := by
    rw [← hrk]
    exact hasNonnegFact_implies_rank_le hN
  refine ⟨hch, fun hK => ?_⟩
  have hgroup : (2 ^ 128) ^ K ≤ Secp256k1.n.choose K := by
    have hmul : K * 2 ^ 128 ≤ Secp256k1.n := by
      have h255 : 2 ^ 127 * 2 ^ 128 = 2 ^ 255 := by rw [← pow_add]
      have h1 : K * 2 ^ 128 ≤ 2 ^ 127 * 2 ^ 128 := Nat.mul_le_mul_right _ hK
      exact (h1.trans_eq h255).trans Secp256k1.n_bit_bounds.1
    have hpow_le_choose : ∀ (q r : ℕ), q ^ r ≤ (r * q).choose r := fun q r => by
      classical
      let graph (a : Fin r → Fin q) := Finset.univ.image fun i => (i, a i)
      let sets := (Finset.univ : Finset (Fin r × Fin q)).powersetCard r
      have hg : ∀ a : Fin r → Fin q, graph a ∈ sets := fun a => by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
        simp
      have hinj : Function.Injective fun a => (⟨graph a, hg a⟩ : sets) := fun a b h => by
        have he : graph a = graph b := congrArg Subtype.val h
        funext i
        have hx : (i, a i) ∈ graph b := he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rcases Finset.mem_image.mp hx with ⟨j, _, hj⟩
        obtain rfl : j = i := congrArg Prod.fst hj
        exact (congrArg Prod.snd hj).symm
      simpa [sets, Finset.card_powersetCard, Fintype.card_prod] using
        Fintype.card_le_of_injective _ hinj
    exact (hpow_le_choose (2 ^ 128) K).trans (Nat.choose_le_choose K hmul)
  have hpow : 2 ^ (128 * K) ≤ 2 ^ (T_tot * (Nat.clog 2 S + w)) := by
    rw [pow_mul]
    exact hgroup.trans hch
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

/-! ## Section 3: Hint-Table + Short-Circuit Hybrids ("Storing the Distortion Function in Those Bits") -/

/-! ### 3.1 Adaptive Cell-Probe Hard Drive + Tricksy `MCCircuit` Decoder (`HybridTableMC`) -/

/-- **Hybrid Cell-Probe + Multiplicative-Complexity Circuit (`HybridTableMC`):**
Pairs a massive precomputed hard drive (`prep : Y → (Fin S → Bits w)`) queried adaptively by `t`
cell probes returning an `L`-bit hint `(probeTree x).eval (prep y)` with an unbounded-depth
free-`XOR` post-processing `MCCircuit (L + nA + nB) 1` (`m_dec = decoder.mcSize` `AND` gates)
combining the hints with live encoded inputs `(encA x, encB y)`. -/
structure HybridTableMC (X Y : Type*) (S w t L nA nB : ℕ) : Type _ where
  probeTree : X → ProbeTree S w (Bits L) t
  prep : Y → (Fin S → Bits w)
  encA : X → Cube nA
  encB : Y → Cube nB
  decoder : MCCircuit (L + nA + nB) 1

/-- Evaluate a `HybridTableMC` on bipartite input `(x, y)`. -/
def HybridTableMC.eval {X Y : Type*} {S w t L nA nB : ℕ}
    (H : HybridTableMC X Y S w t L nA nB) (x : X) (y : Y) : Bool :=
  H.decoder.eval (Fin.append (Fin.append ((H.probeTree x).eval (H.prep y)) (H.encA x)) (H.encB y)) 0

/-- Alias exporting `HybridTableMC` as `HybridTableCircuit` (adaptive cell-probe hard drive paired
with an unbounded-depth free-`XOR` `MCCircuit` decoder). -/
abbrev HybridTableCircuit := HybridTableMC

/-- Generic trace-sum decomposition helper: if a bipartite matrix `M : Matrix X Y ℝ` agrees on each
adaptive trace rectangle `(matchesTrace hS τ, tableMatchesTrace (prep y) τ)` with a matrix
`M_τ` having `HasRealFact R_dec`, then `M` has `HasRealFact ((S * 2 ^ w) ^ t * R_dec)`! -/
theorem trace_rect_sum_hasRealFact {X Y : Type*} {Out : Type*} {S w t R_dec : ℕ} (hS : 0 < S)
    (probeTree : X → ProbeTree S w Out t) (prep : Y → (Fin S → Bits w))
    (M : Matrix X Y ℝ) (Mτ : (Fin t → Fin S × Bits w) → Matrix X Y ℝ)
    (hAgree : ∀ x y, M x y = Mτ ((probeTree x).fullTrace hS (prep y)) x y)
    (hFact : ∀ τ, HasRealFact R_dec (Mτ τ)) :
    HasRealFact ((S * 2 ^ w) ^ t * R_dec) M := by
  classical
  let e : (Fin t → Fin S × Bits w) ≃ Fin ((S * 2 ^ w) ^ t) :=
    Fintype.equivFinOfCardEq (adaptive_cellprobe_fullTrace_card S w t)
  let block : Fin ((S * 2 ^ w) ^ t) → Matrix X Y ℝ := fun k =>
    Matrix.of fun x y =>
      if decide ((probeTree x).matchesTrace hS (e.symm k)) &&
         decide (ProbeTree.tableMatchesTrace (prep y) (e.symm k))
      then Mτ (e.symm k) x y else 0
  have hblocks : ∀ k : Fin ((S * 2 ^ w) ^ t), HasRealFact R_dec (block k) := fun k =>
    hasRealFact_blockMask _ _ (hFact (e.symm k))
  have hsum := hasRealFact_sum_fin block hblocks
  have hmat : M = ∑ k : Fin ((S * 2 ^ w) ^ t), block k := by
    ext x y
    rw [Matrix.sum_apply, hAgree x y]
    set τ₀ := (probeTree x).fullTrace hS (prep y)
    have hterm : ∀ k : Fin ((S * 2 ^ w) ^ t), block k x y =
        if k = e τ₀ then Mτ τ₀ x y else 0 := fun k => by
      by_cases hk : k = e τ₀
      · subst hk
        have hsymm : e.symm (e τ₀) = τ₀ := e.symm_apply_apply τ₀
        have hm := (ProbeTree.matchesTrace_and_tableMatchesTrace_iff hS (probeTree x) (prep y) τ₀).mpr rfl
        simp [block, hsymm, hm.1, hm.2]
      · have hne : τ₀ ≠ e.symm k := fun h => hk (by rw [h, e.apply_symm_apply])
        have hnot : ¬ ((probeTree x).matchesTrace hS (e.symm k) ∧
            ProbeTree.tableMatchesTrace (prep y) (e.symm k)) :=
          fun h => hne ((ProbeTree.matchesTrace_and_tableMatchesTrace_iff hS _ _ _).mp h)
        simp only [block, Matrix.of_apply, hk, ↓reduceIte]
        by_cases hA : (probeTree x).matchesTrace hS (e.symm k)
        · have hB : ¬ ProbeTree.tableMatchesTrace (prep y) (e.symm k) := fun hb => hnot ⟨hA, hb⟩
          simp [hA, hB]
        · simp [hA]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq']
  rwa [hmat]

/-- Matching nonnegative trace-sum decomposition helper: `HasNonnegFact ((S * 2 ^ w) ^ t * R_dec)`. -/
theorem trace_rect_sum_hasNonnegFact {X Y : Type*} {Out : Type*} {S w t R_dec : ℕ} (hS : 0 < S)
    (probeTree : X → ProbeTree S w Out t) (prep : Y → (Fin S → Bits w))
    (M : Matrix X Y ℝ) (Mτ : (Fin t → Fin S × Bits w) → Matrix X Y ℝ)
    (hAgree : ∀ x y, M x y = Mτ ((probeTree x).fullTrace hS (prep y)) x y)
    (hFact : ∀ τ, HasNonnegFact R_dec (Mτ τ)) :
    HasNonnegFact ((S * 2 ^ w) ^ t * R_dec) M := by
  classical
  let e : (Fin t → Fin S × Bits w) ≃ Fin ((S * 2 ^ w) ^ t) :=
    Fintype.equivFinOfCardEq (adaptive_cellprobe_fullTrace_card S w t)
  let block : Fin ((S * 2 ^ w) ^ t) → Matrix X Y ℝ := fun k =>
    Matrix.of fun x y =>
      if decide ((probeTree x).matchesTrace hS (e.symm k)) &&
         decide (ProbeTree.tableMatchesTrace (prep y) (e.symm k))
      then Mτ (e.symm k) x y else 0
  have hblocks : ∀ k : Fin ((S * 2 ^ w) ^ t), HasNonnegFact R_dec (block k) := fun k =>
    hasNonnegFact_blockMask _ _ (hFact (e.symm k))
  have hsum := hasNonnegFact_sum_fin block hblocks
  have hmat : M = ∑ k : Fin ((S * 2 ^ w) ^ t), block k := by
    ext x y
    rw [Matrix.sum_apply, hAgree x y]
    set τ₀ := (probeTree x).fullTrace hS (prep y)
    have hterm : ∀ k : Fin ((S * 2 ^ w) ^ t), block k x y =
        if k = e τ₀ then Mτ τ₀ x y else 0 := fun k => by
      by_cases hk : k = e τ₀
      · subst hk
        have hsymm : e.symm (e τ₀) = τ₀ := e.symm_apply_apply τ₀
        have hm := (ProbeTree.matchesTrace_and_tableMatchesTrace_iff hS (probeTree x) (prep y) τ₀).mpr rfl
        simp [block, hsymm, hm.1, hm.2]
      · have hne : τ₀ ≠ e.symm k := fun h => hk (by rw [h, e.apply_symm_apply])
        have hnot : ¬ ((probeTree x).matchesTrace hS (e.symm k) ∧
            ProbeTree.tableMatchesTrace (prep y) (e.symm k)) :=
          fun h => hne ((ProbeTree.matchesTrace_and_tableMatchesTrace_iff hS _ _ _).mp h)
        simp only [block, Matrix.of_apply, hk, ↓reduceIte]
        by_cases hA : (probeTree x).matchesTrace hS (e.symm k)
        · have hB : ¬ ProbeTree.tableMatchesTrace (prep y) (e.symm k) := fun hb => hnot ⟨hA, hb⟩
          simp [hA, hB]
        · simp [hA]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq']
  rwa [hmat]

/-- **Distortion-Bit Accounting Ceiling (`hybrid_table_mc_shadow_bound`):**
For EVERY `HybridTableMC X Y S w t L nA nB` (with arbitrary hint width `L`, adaptive transcript
bit cost `L_tr := t * (Nat.clog 2 S + w)`, and decoder multiplicative complexity
`m_dec := H.decoder.mcSize` with unlimited free `XOR`):
1. `HasRealFact (2 ^ (L_tr + 2 * m_dec)) (boolSignMatrix H.eval)` and
   `signRank (boolSignMatrix H.eval) ≤ 2 ^ (L_tr + 2 * m_dec)`,
2. `HasNonnegFact (2 ^ (L_tr + 2 * m_dec + 1)) (boolZeroOneMatrix H.eval)`,
   `nonnegRank (boolZeroOneMatrix H.eval) ≤ 2 ^ (L_tr + 2 * m_dec + 1)`, and
   `psdRank (boolZeroOneMatrix H.eval) ≤ 2 ^ (L_tr + 2 * m_dec + 1)`!
Notice the bound is COMPLETELY INDEPENDENT of the hint width `L`! -/
theorem hybrid_table_mc_shadow_bound {X Y : Type*} {S w t L nA nB : ℕ}
    (H : HybridTableMC X Y S w t L nA nB) :
    let L_tr := t * (Nat.clog 2 S + w)
    let m_dec := H.decoder.mcSize
    HasRealFact (2 ^ (L_tr + 2 * m_dec)) (boolSignMatrix H.eval) ∧
    signRank (boolSignMatrix H.eval) ≤ 2 ^ (L_tr + 2 * m_dec) ∧
    HasNonnegFact (2 ^ (L_tr + 2 * m_dec + 1)) (boolZeroOneMatrix H.eval) ∧
    nonnegRank (boolZeroOneMatrix H.eval) ≤ 2 ^ (L_tr + 2 * m_dec + 1) ∧
    psdRank (boolZeroOneMatrix H.eval) ≤ 2 ^ (L_tr + 2 * m_dec + 1) := by
  dsimp only
  set L_tr := t * (Nat.clog 2 S + w)
  set m_dec := H.decoder.mcSize
  have h4 : 4 ^ m_dec = 2 ^ (2 * m_dec) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have h24 : 2 * 4 ^ m_dec = 2 ^ (2 * m_dec + 1) := by
    rw [h4, pow_succ, mul_comm]
  have hR_main : HasRealFact (2 ^ (L_tr + 2 * m_dec)) (boolSignMatrix H.eval) := by
    cases S with
    | zero =>
        let encA0 : X → Cube (L + nA) := fun x =>
          Fin.append (H.probeTree x).zeroCellVal (H.encA x)
        have hbase := (signRank_le_four_pow_mc encA0 H.encB H.eval H.decoder (fun x y => by
          unfold HybridTableMC.eval
          rw [ProbeTree.eval_zeroCell])).1
        have hle : 4 ^ m_dec ≤ 2 ^ (L_tr + 2 * m_dec) := by
          rw [h4]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact hasRealFact_mono_dim hle hbase
    | succ S' =>
        have hS : 0 < S' + 1 := Nat.succ_pos S'
        let Mτ : (Fin t → Fin (S' + 1) × Bits w) → Matrix X Y ℝ := fun τ =>
          boolSignMatrix fun x y =>
            H.decoder.eval
              (Fin.append (Fin.append ((H.probeTree x).evalTrace τ) (H.encA x)) (H.encB y)) 0
        have hsum := trace_rect_sum_hasRealFact hS H.probeTree H.prep (boolSignMatrix H.eval) Mτ
          (fun x y => by
            simp only [Mτ, boolSignMatrix, Matrix.of_apply, HybridTableMC.eval,
              ProbeTree.evalTrace_fullTrace])
          (fun τ => (signRank_le_four_pow_mc
            (fun x => Fin.append ((H.probeTree x).evalTrace τ) (H.encA x))
            H.encB _ H.decoder (fun _ _ => rfl)).1)
        have hle : (S' + 1) ^ t * (2 ^ w) ^ t * 4 ^ m_dec ≤ 2 ^ (L_tr + 2 * m_dec) := by
          rw [← mul_pow, pow_add, ← h4]
          exact Nat.mul_le_mul_right _ (traceCard_le_two_pow_clog (S' + 1) w t)
        have hle' : ((S' + 1) * 2 ^ w) ^ t * 4 ^ m_dec ≤ 2 ^ (L_tr + 2 * m_dec) := by
          rwa [mul_pow]
        exact hasRealFact_mono_dim hle' hsum
  have hN_main : HasNonnegFact (2 ^ (L_tr + 2 * m_dec + 1)) (boolZeroOneMatrix H.eval) := by
    cases S with
    | zero =>
        let encA0 : X → Cube (L + nA) := fun x =>
          Fin.append (H.probeTree x).zeroCellVal (H.encA x)
        have hbase := (nonnegRank_le_two_mul_four_pow_mc encA0 H.encB H.eval H.decoder (fun x y => by
          unfold HybridTableMC.eval
          rw [ProbeTree.eval_zeroCell])).1
        have hle : 2 * 4 ^ m_dec ≤ 2 ^ (L_tr + 2 * m_dec + 1) := by
          rw [h24]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact hasNonnegFact_mono hle hbase
    | succ S' =>
        have hS : 0 < S' + 1 := Nat.succ_pos S'
        let Mτ : (Fin t → Fin (S' + 1) × Bits w) → Matrix X Y ℝ := fun τ =>
          boolZeroOneMatrix fun x y =>
            H.decoder.eval
              (Fin.append (Fin.append ((H.probeTree x).evalTrace τ) (H.encA x)) (H.encB y)) 0
        have hsum := trace_rect_sum_hasNonnegFact hS H.probeTree H.prep (boolZeroOneMatrix H.eval) Mτ
          (fun x y => by
            simp only [Mτ, boolZeroOneMatrix, Matrix.of_apply, HybridTableMC.eval,
              ProbeTree.evalTrace_fullTrace]
            rfl)
          (fun τ => (nonnegRank_le_two_mul_four_pow_mc
            (fun x => Fin.append ((H.probeTree x).evalTrace τ) (H.encA x))
            H.encB _ H.decoder (fun _ _ => rfl)).1)
        have hle : ((S' + 1) * 2 ^ w) ^ t * (2 * 4 ^ m_dec) ≤ 2 ^ (L_tr + 2 * m_dec + 1) := by
          rw [h24]
          conv_rhs => rw [show L_tr + 2 * m_dec + 1 = L_tr + (2 * m_dec + 1) by omega, pow_add]
          exact Nat.mul_le_mul_right _ (traceCard_le_two_pow_clog (S' + 1) w t)
        exact hasNonnegFact_mono hle hsum
  exact ⟨hR_main,
    hasRealFact_implies_signRank_le (isSignMatrix_boolSignMatrix H.eval) hR_main,
    hN_main,
    nonnegRank_le_of_hasNonnegFact hN_main,
    psdRank_le_of_hasPSDFact (hasNonnegFact_implies_hasPSDFact hN_main)⟩

/-- **Distortion-Bit Accounting Tradeoff on Bitcoin `secp256k1` & All Five `secp384k1` Candidates
(`hybrid_table_distortion_tradeoff`):**
For ANY hard-drive cell count `S`, word width `w`, adaptive probe count `t`, arbitrary hint width
`L`, arbitrary input encodings `encA, encB`, and ANY unbounded-depth free-`XOR` post-processing
`MCCircuit` decoder of `m_dec` `AND` gates (`L_tr := t * (Nat.clog 2 S + w)`):
1. **Single-key `secp256k1`:** **`255 ≤ L_tr + 2 * m_dec`** (equivalently
   **`(255 - L_tr + 1) / 2 ≤ m_dec`** and **`255 - 2 * m_dec ≤ L_tr`**), plus Forster
   `128 ≤ L_tr + 2 * m_dec` and shadow `253 ≤ L_tr + 2 * m_dec`.
2. **Single-key `secp384k1` (all 5 candidates):** **`383 ≤ L_tr + 2 * m_dec`** (equivalently
   **`(383 - L_tr + 1) / 2 ≤ m_dec`**).
3. **Bulk `K`-key `secp256k1`:** **`255 * K ≤ T_tot * (Nat.clog 2 S + w) + 2 * m_dec`**.
4. **Bulk `K`-key `secp384k1` (all 5 candidates):** **`383 * K ≤ T_tot * (Nat.clog 2 S + w) + 2 * m_dec`**. -/
theorem hybrid_table_distortion_tradeoff {S w t L nA nB : ℕ} :
    (∀ H : HybridTableMC ShortKeys ShortKeys S w t L nA nB,
      (∀ P Q, H.eval P Q = secpSplitInnerProd P Q) →
      let L_tr := t * (Nat.clog 2 S + w)
      255 ≤ L_tr + 2 * H.decoder.mcSize ∧
      (255 - L_tr + 1) / 2 ≤ H.decoder.mcSize ∧
      128 ≤ L_tr + 2 * H.decoder.mcSize ∧
      253 ≤ L_tr + 2 * H.decoder.mcSize) ∧
    (∀ c384 ∈ allSecp384k1Candidates,
      ∀ H : HybridTableMC (ShortScalars c384.n 383) (ShortScalars c384.n 383) S w t L nA nB,
        (∀ x y, H.eval x y = secp384k1SplitInnerProd c384 x y) →
        let L_tr := t * (Nat.clog 2 S + w)
        383 ≤ L_tr + 2 * H.decoder.mcSize ∧
        (383 - L_tr + 1) / 2 ≤ H.decoder.mcSize) ∧
    (∀ (K : ℕ) (H : HybridTableMC (Fin K → ShortKeys) (Fin K → ShortKeys) S w t L nA nB),
      (∀ Ps Qs, H.eval Ps Qs = bulkSecpSplitInnerProd K Ps Qs) →
      255 * K ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.mcSize) ∧
    (∀ (K : ℕ), ∀ c384 ∈ allSecp384k1Candidates,
      ∀ H : HybridTableMC (Fin K → ShortScalars c384.n 383)
          (Fin K → ShortScalars c384.n 383) S w t L nA nB,
        (∀ xs ys, H.eval xs ys = bulkSecp384k1SplitInnerProd c384 K xs ys) →
        383 * K ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.mcSize) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H hH
    dsimp only
    have hfeq : H.eval = secpSplitInnerProd := funext fun P => funext fun Q => hH P Q
    obtain ⟨hR, hsr, hN, _, _⟩ := hybrid_table_mc_shadow_bound H
    rw [hfeq] at hR hsr hN
    have hsub : secpSplitInnerProdMatrix.submatrix shortKeyEquiv shortKeyEquiv = ipMatrix 255 := by
      ext x y
      simp [secpSplitInnerProdMatrix, ipMatrix, boolSignMatrix, secpSplitInnerProd_shortKeyEquiv]
    have hRip : HasRealFact (2 ^ (t * (Nat.clog 2 S + w) + 2 * H.decoder.mcSize)) (ipMatrix 255) := by
      rw [← hsub]
      exact hasRealFact_comap shortKeyEquiv shortKeyEquiv hR
    have h255_pow : 2 ^ 255 ≤ 2 ^ (t * (Nat.clog 2 S + w) + 2 * H.decoder.mcSize) := by
      rw [← ipMatrix_realRank 255]
      exact hasRealFact_implies_rank_le hRip
    have h255 : 255 ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.mcSize :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h255_pow
    have h128 : 128 ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.mcSize := by
      have hlt := lt_of_lt_of_le secp256k1_split_innerProd_signRank_ge_2pow127.1 hsr
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      omega
    have h253 : 253 ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.mcSize := by
      have hle := (secp256k1_lp_shadow_dimension_ge_2_pow_126.1 _ hN).2.2
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
      omega
    exact ⟨h255, by omega, h128, h253⟩
  · intro c384 hc H hH
    dsimp only
    have h383 : 2 ^ 383 < c384.n := all_secp384k1_n_gt_2pow383 c384 hc
    let e := shortScalarEquiv h383
    have hfeq : H.eval = secp384k1SplitInnerProd c384 := funext fun x => funext fun y => hH x y
    obtain ⟨hR, _, _, _, _⟩ := hybrid_table_mc_shadow_bound H
    rw [hfeq] at hR
    have hsub : (secp384k1SplitInnerProdMatrix c384).submatrix e e = ipMatrix 383 := by
      ext x y
      simp only [secp384k1SplitInnerProdMatrix, ipMatrix, boolSignMatrix, Matrix.submatrix_apply,
        Matrix.of_apply, secp384k1SplitInnerProd, e, encodeNat_shortScalarEquiv]
    have hRip : HasRealFact (2 ^ (t * (Nat.clog 2 S + w) + 2 * H.decoder.mcSize)) (ipMatrix 383) := by
      rw [← hsub]
      exact hasRealFact_comap e e hR
    have h383_pow : 2 ^ 383 ≤ 2 ^ (t * (Nat.clog 2 S + w) + 2 * H.decoder.mcSize) := by
      rw [← ipMatrix_realRank 383]
      exact hasRealFact_implies_rank_le hRip
    have h383_le : 383 ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.mcSize :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h383_pow
    exact ⟨h383_le, by omega⟩
  · intro K H hH
    have hfeq : H.eval = bulkSecpSplitInnerProd K := funext fun Ps => funext fun Qs => hH Ps Qs
    obtain ⟨hR, _, _, _, _⟩ := hybrid_table_mc_shadow_bound H
    rw [hfeq] at hR
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (bulkSecpSplitInnerProd_hasRealFact_ge hR)
  · intro K c384 hc H hH
    have hfeq : H.eval = bulkSecp384k1SplitInnerProd c384 K :=
      funext fun xs => funext fun ys => hH xs ys
    obtain ⟨hR, _, _, _, _⟩ := hybrid_table_mc_shadow_bound H
    rw [hfeq] at hR
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (bulkSecp384k1SplitInnerProd_hasRealFact_ge c384 hc hR)

/-! ### 3.2 Gauge-Invariant `GF(2)`-Rank Funnel Hybrid (`HybridTableFunnel`) -/

/-- **Hybrid Cell-Probe + Gauge-Invariant `GF(2)`-Rank Funnel Decoder (`HybridTableFunnel`):**
An adaptive `t`-probe `(S, w)` hard drive delivers `L`-bit hints into a `W`-wire bottom `MCCircuit`
(`m_dec = bot.mcSize` `AND` gates), which then feeds an arbitrary unbounded top combiner `top`. -/
structure HybridTableFunnel (X Y : Type*) (S w t L nA nB W : ℕ) : Type _ where
  probeTree : X → ProbeTree S w (Bits L) t
  prep : Y → (Fin S → Bits w)
  encA : X → Cube nA
  encB : Y → Cube nB
  bot : MCCircuit (L + nA + nB) W
  top : Cube W → Bool

/-- The `W`-wire intermediate layer computed by `HybridTableFunnel`. -/
def HybridTableFunnel.midLayer {X Y : Type*} {S w t L nA nB W : ℕ}
    (H : HybridTableFunnel X Y S w t L nA nB W) : Fin W → (X × Y → Bool) :=
  fun i p =>
    H.bot.eval (Fin.append (Fin.append ((H.probeTree p.1).eval (H.prep p.2)) (H.encA p.1))
      (H.encB p.2)) i

/-- Evaluate a `HybridTableFunnel` on bipartite input `(x, y)`. -/
def HybridTableFunnel.eval {X Y : Type*} {S w t L nA nB W : ℕ}
    (H : HybridTableFunnel X Y S w t L nA nB W) (x : X) (y : Y) : Bool :=
  H.top (fun i => H.midLayer i (x, y))

/-- **Triple-Hybrid Gauge-Invariant Funnel Capacity Theorem (`hybrid_table_funnel_shadow_bound`):**
For ANY physical width `W` (even `W = 10,000` scrambled wires!) and ANY `HybridTableFunnel`, letting
`L_tr := t * (Nat.clog 2 S + w)`, `m_dec := H.bot.mcSize`, and `r_dec := f2LayerRank H.midLayer`:
1. `HasRealFact (2 ^ (L_tr + 2 * m_dec + r_dec)) (boolSignMatrix H.eval)`,
2. `HasNonnegFact (2 ^ (L_tr + 2 * m_dec + r_dec)) (boolZeroOneMatrix H.eval)`!
Every invertible `GF2AffineGauge W` preserves `r_dec` identically! -/
theorem hybrid_table_funnel_shadow_bound {X Y : Type*} [Nonempty X] [Nonempty Y]
    {S w t L nA nB W : ℕ} (H : HybridTableFunnel X Y S w t L nA nB W) :
    let L_tr := t * (Nat.clog 2 S + w)
    let m_dec := H.bot.mcSize
    let r_dec := f2LayerRank H.midLayer
    HasRealFact (2 ^ (L_tr + 2 * m_dec + r_dec)) (boolSignMatrix H.eval) ∧
    HasNonnegFact (2 ^ (L_tr + 2 * m_dec + r_dec)) (boolZeroOneMatrix H.eval) := by
  dsimp only
  set L_tr := t * (Nat.clog 2 S + w)
  set m_dec := H.bot.mcSize
  set r_dec := f2LayerRank H.midLayer
  obtain ⟨_, idx, recAff, hrec⟩ := exists_wire_basis_of_f2LayerRank H.midLayer
  let botComp : MCCircuit (L + nA + nB) r_dec :=
    ⟨H.bot.mcSize, H.bot.program, fun k => H.bot.outputs (idx k)⟩
  let topComp : Cube r_dec → Bool := fun z => H.top (fun i => (recAff i).eval z)
  have hcomp : ∀ x y,
      topComp (botComp.eval (Fin.append (Fin.append ((H.probeTree x).eval (H.prep y))
        (H.encA x)) (H.encB y))) = H.eval x y := fun x y => by
    have hvec : (fun i => (recAff i).eval (botComp.eval (Fin.append
        (Fin.append ((H.probeTree x).eval (H.prep y)) (H.encA x)) (H.encB y)))) =
        fun i => H.midLayer i (x, y) := by
      funext i
      exact (hrec i (x, y)).symm
    dsimp only [topComp, HybridTableFunnel.eval]
    rw [hvec]
  have hpow2 : 4 ^ m_dec * 2 ^ r_dec = 2 ^ (2 * m_dec + r_dec) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
  have hR_main : HasRealFact (2 ^ (L_tr + 2 * m_dec + r_dec)) (boolSignMatrix H.eval) := by
    cases S with
    | zero =>
        let encA0 : X → Cube (L + nA) := fun x =>
          Fin.append (H.probeTree x).zeroCellVal (H.encA x)
        have hbase := sliced_pure_mc_hasRealFact topComp botComp.mcSize botComp.program botComp.outputs
        have hsub : (boolSignMatrix fun u v => topComp (botComp.eval (Fin.append u v))).submatrix
            encA0 H.encB = boolSignMatrix H.eval := by
          ext x y
          simp only [boolSignMatrix, Matrix.submatrix_apply, Matrix.of_apply, encA0,
            ← hcomp x y, ProbeTree.eval_zeroCell]
        have hR0 : HasRealFact (4 ^ m_dec * 2 ^ r_dec) (boolSignMatrix H.eval) := by
          rw [← hsub]; exact hasRealFact_comap encA0 H.encB hbase
        have hle : 4 ^ m_dec * 2 ^ r_dec ≤ 2 ^ (L_tr + 2 * m_dec + r_dec) := by
          rw [hpow2]; exact Nat.pow_le_pow_right (by decide) (by omega)
        exact hasRealFact_mono_dim hle hR0
    | succ S' =>
        have hS : 0 < S' + 1 := Nat.succ_pos S'
        let Mτ : (Fin t → Fin (S' + 1) × Bits w) → Matrix X Y ℝ := fun τ =>
          boolSignMatrix fun x y =>
            topComp (botComp.eval (Fin.append
              (Fin.append ((H.probeTree x).evalTrace τ) (H.encA x)) (H.encB y)))
        have hsum := trace_rect_sum_hasRealFact hS H.probeTree H.prep (boolSignMatrix H.eval) Mτ
          (fun x y => by
            simp only [Mτ, boolSignMatrix, Matrix.of_apply, ProbeTree.evalTrace_fullTrace, hcomp x y])
          (fun τ => by
            have hbase := sliced_pure_mc_hasRealFact topComp botComp.mcSize botComp.program botComp.outputs
            have hsub : (boolSignMatrix fun u v => topComp (botComp.eval (Fin.append u v))).submatrix
                (fun x => Fin.append ((H.probeTree x).evalTrace τ) (H.encA x)) H.encB = Mτ τ := by
              ext x y; rfl
            rw [← hsub]
            exact hasRealFact_comap _ _ hbase)
        have hle : ((S' + 1) * 2 ^ w) ^ t * (4 ^ m_dec * 2 ^ r_dec) ≤
            2 ^ (L_tr + 2 * m_dec + r_dec) := by
          rw [hpow2]
          conv_rhs => rw [show L_tr + 2 * m_dec + r_dec = L_tr + (2 * m_dec + r_dec) by omega, pow_add]
          exact Nat.mul_le_mul_right _ (traceCard_le_two_pow_clog (S' + 1) w t)
        exact hasRealFact_mono_dim hle hsum
  have hN_main : HasNonnegFact (2 ^ (L_tr + 2 * m_dec + r_dec)) (boolZeroOneMatrix H.eval) := by
    cases S with
    | zero =>
        let encA0 : X → Cube (L + nA) := fun x =>
          Fin.append (H.probeTree x).zeroCellVal (H.encA x)
        have hbase := sliced_pure_mc_hasNonnegFact topComp botComp.mcSize botComp.program botComp.outputs
        have hsub : (boolZeroOneMatrix fun u v => topComp (botComp.eval (Fin.append u v))).submatrix
            encA0 H.encB = boolZeroOneMatrix H.eval := by
          ext x y
          simp only [boolZeroOneMatrix, Matrix.submatrix_apply, Matrix.of_apply, encA0,
            ← hcomp x y, ProbeTree.eval_zeroCell]
        have hN0 : HasNonnegFact (4 ^ m_dec * 2 ^ r_dec) (boolZeroOneMatrix H.eval) := by
          rw [← hsub]; exact hasNonnegFact_comap encA0 H.encB hbase
        have hle : 4 ^ m_dec * 2 ^ r_dec ≤ 2 ^ (L_tr + 2 * m_dec + r_dec) := by
          rw [hpow2]; exact Nat.pow_le_pow_right (by decide) (by omega)
        exact hasNonnegFact_mono hle hN0
    | succ S' =>
        have hS : 0 < S' + 1 := Nat.succ_pos S'
        let Mτ : (Fin t → Fin (S' + 1) × Bits w) → Matrix X Y ℝ := fun τ =>
          boolZeroOneMatrix fun x y =>
            topComp (botComp.eval (Fin.append
              (Fin.append ((H.probeTree x).evalTrace τ) (H.encA x)) (H.encB y)))
        have hsum := trace_rect_sum_hasNonnegFact hS H.probeTree H.prep (boolZeroOneMatrix H.eval) Mτ
          (fun x y => by
            simp only [Mτ, boolZeroOneMatrix, Matrix.of_apply, ProbeTree.evalTrace_fullTrace, hcomp x y])
          (fun τ => by
            have hbase := sliced_pure_mc_hasNonnegFact topComp botComp.mcSize botComp.program botComp.outputs
            have hsub : (boolZeroOneMatrix fun u v => topComp (botComp.eval (Fin.append u v))).submatrix
                (fun x => Fin.append ((H.probeTree x).evalTrace τ) (H.encA x)) H.encB = Mτ τ := by
              ext x y; rfl
            rw [← hsub]
            exact hasNonnegFact_comap _ _ hbase)
        have hle : ((S' + 1) * 2 ^ w) ^ t * (4 ^ m_dec * 2 ^ r_dec) ≤
            2 ^ (L_tr + 2 * m_dec + r_dec) := by
          rw [hpow2]
          conv_rhs => rw [show L_tr + 2 * m_dec + r_dec = L_tr + (2 * m_dec + r_dec) by omega, pow_add]
          exact Nat.mul_le_mul_right _ (traceCard_le_two_pow_clog (S' + 1) w t)
        exact hasNonnegFact_mono hle hsum
  exact ⟨hR_main, hN_main⟩

/-- **Concrete `secp256k1` & `secp384k1` Triple-Hybrid Gauge-Invariant Funnel Wall
(`secp256k1_hybrid_table_funnel_floor`):**
For ANY `HybridTableFunnel` on `secp256k1` (`secpSplitInnerProd`) or any of the five `secp384k1`
candidates (`secp384k1SplitInnerProd c384`), and EVERY `GF2AffineGauge W` wire-scrambling gauge `g`:
* `secp256k1`: **`255 ≤ L_tr + 2 * H.bot.mcSize + f2LayerRank (g.apply H.midLayer)`**!
* `secp384k1`: **`383 ≤ L_tr + 2 * H.bot.mcSize + f2LayerRank (g.apply H.midLayer)`**! -/
theorem secp256k1_hybrid_table_funnel_floor {S w t L nA nB W : ℕ} :
    (∀ H : HybridTableFunnel ShortKeys ShortKeys S w t L nA nB W,
      (∀ P Q, H.eval P Q = secpSplitInnerProd P Q) →
      255 ≤ t * (Nat.clog 2 S + w) + 2 * H.bot.mcSize + f2LayerRank H.midLayer ∧
      ∀ g : GF2AffineGauge W,
        255 ≤ t * (Nat.clog 2 S + w) + 2 * H.bot.mcSize + f2LayerRank (g.apply H.midLayer)) ∧
    (∀ c384 ∈ allSecp384k1Candidates,
      ∀ H : HybridTableFunnel (ShortScalars c384.n 383) (ShortScalars c384.n 383) S w t L nA nB W,
        (∀ x y, H.eval x y = secp384k1SplitInnerProd c384 x y) →
        383 ≤ t * (Nat.clog 2 S + w) + 2 * H.bot.mcSize + f2LayerRank H.midLayer ∧
        ∀ g : GF2AffineGauge W,
          383 ≤ t * (Nat.clog 2 S + w) + 2 * H.bot.mcSize + f2LayerRank (g.apply H.midLayer)) := by
  constructor
  · intro H hH
    have : Nonempty ShortKeys := ⟨shortKeyEquiv (fun _ => false)⟩
    have hfeq : H.eval = secpSplitInnerProd := funext fun P => funext fun Q => hH P Q
    have hR := (hybrid_table_funnel_shadow_bound H).1
    rw [hfeq] at hR
    have hsub : secpSplitInnerProdMatrix.submatrix shortKeyEquiv shortKeyEquiv = ipMatrix 255 := by
      ext x y
      simp [secpSplitInnerProdMatrix, ipMatrix, boolSignMatrix, secpSplitInnerProd_shortKeyEquiv]
    have hRip : HasRealFact (2 ^ (t * (Nat.clog 2 S + w) + 2 * H.bot.mcSize + f2LayerRank H.midLayer))
        (ipMatrix 255) := by
      rw [← hsub]; exact hasRealFact_comap shortKeyEquiv shortKeyEquiv hR
    have h255 : 255 ≤ t * (Nat.clog 2 S + w) + 2 * H.bot.mcSize + f2LayerRank H.midLayer := by
      have hpow : 2 ^ 255 ≤ 2 ^ (t * (Nat.clog 2 S + w) + 2 * H.bot.mcSize + f2LayerRank H.midLayer) := by
        rw [← ipMatrix_realRank 255]; exact hasRealFact_implies_rank_le hRip
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    exact ⟨h255, fun g => by rw [f2LayerRank_apply]; exact h255⟩
  · intro c384 hc H hH
    have h383 : 2 ^ 383 < c384.n := all_secp384k1_n_gt_2pow383 c384 hc
    let e := shortScalarEquiv h383
    have : Nonempty (ShortScalars c384.n 383) := ⟨e (fun _ => false)⟩
    have hfeq : H.eval = secp384k1SplitInnerProd c384 := funext fun x => funext fun y => hH x y
    have hR := (hybrid_table_funnel_shadow_bound H).1
    rw [hfeq] at hR
    have hsub : (secp384k1SplitInnerProdMatrix c384).submatrix e e = ipMatrix 383 := by
      ext x y
      simp only [secp384k1SplitInnerProdMatrix, ipMatrix, boolSignMatrix, Matrix.submatrix_apply,
        Matrix.of_apply, secp384k1SplitInnerProd, e, encodeNat_shortScalarEquiv]
    have hRip : HasRealFact (2 ^ (t * (Nat.clog 2 S + w) + 2 * H.bot.mcSize + f2LayerRank H.midLayer))
        (ipMatrix 383) := by
      rw [← hsub]; exact hasRealFact_comap e e hR
    have h383_le : 383 ≤ t * (Nat.clog 2 S + w) + 2 * H.bot.mcSize + f2LayerRank H.midLayer := by
      have hpow : 2 ^ 383 ≤ 2 ^ (t * (Nat.clog 2 S + w) + 2 * H.bot.mcSize + f2LayerRank H.midLayer) := by
        rw [← ipMatrix_realRank 383]; exact hasRealFact_implies_rank_le hRip
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    exact ⟨h383_le, fun g => by rw [f2LayerRank_apply]; exact h383_le⟩

/-! ### 3.3 Adaptive Cell-Probe Hard Drive + Depth-`d` `B2Circuit` Decoder (`HybridTableB2`) -/

/-- **Hybrid Cell-Probe + Full-16-Gate `B2Circuit` Decoder (`HybridTableB2`):**
Pairs an adaptive `t`-probe `(S, w)` hard drive with a full-16-gate `B2Circuit (L + nA + nB) 1`
decoder (measured either by its depth `d_dec = decoder.depth` or by `decoder.nonlinearGateCount`). -/
structure HybridTableB2 (X Y : Type*) (S w t L nA nB : ℕ) : Type _ where
  probeTree : X → ProbeTree S w (Bits L) t
  prep : Y → (Fin S → Bits w)
  encA : X → Cube nA
  encB : Y → Cube nB
  decoder : B2Circuit (L + nA + nB) 1

/-- Evaluate a `HybridTableB2` on bipartite input `(x, y)`. -/
def HybridTableB2.eval {X Y : Type*} {S w t L nA nB : ℕ}
    (H : HybridTableB2 X Y S w t L nA nB) (x : X) (y : Y) : Bool :=
  H.decoder.eval (Fin.append (Fin.append ((H.probeTree x).eval (H.prep y)) (H.encA x)) (H.encB y)) 0

/-- **Sharp Bipartite Depth-Rank Lemma for `B2Circuit` (`b2Circuit_depth_rank_bounds`):**
Every single-output `B2Circuit (nA + nB) 1` of depth `d := C.depth` depends on at most `2 ^ d`
primary inputs, so at least one side (Alice's `nA` wires or Bob's `nB` wires) contributes at most
`2 ^ d / 2` active inputs in `C.inputSupport` — giving **`HasRealFact (2 ^ (2 ^ d / 2))`** AND
**`HasNonnegFact (2 ^ (2 ^ d / 2))`**! -/
theorem b2Circuit_depth_rank_bounds {nA nB : ℕ} (C : B2Circuit (nA + nB) 1) :
    HasRealFact (2 ^ (2 ^ C.depth / 2)) (boolSignMatrix fun u v => C.eval (Fin.append u v) 0) ∧
    HasNonnegFact (2 ^ (2 ^ C.depth / 2)) (boolZeroOneMatrix fun u v => C.eval (Fin.append u v) 0) := by
  classical
  let supp := C.inputSupport
  have hsupp_card : supp.card ≤ 2 ^ C.depth := by
    have h1 : supp = C.program.wireSupport (C.outputs 0) := by
      unfold supp B2Circuit.inputSupport
      ext i; simp
    rw [h1]
    have h2 := C.program.wireSupport_card_le_pow_depth (C.outputs 0)
    have h3 : C.program.wireDepths (C.outputs 0) ≤ C.depth := C.outputDepths_le_depth 0
    exact h2.trans (Nat.pow_le_pow_right (by decide) h3)
  let sA : Finset (Fin nA) := Finset.univ.filter fun i : Fin nA => Fin.castAdd nB i ∈ supp
  let sB : Finset (Fin nB) := Finset.univ.filter fun j : Fin nB => Fin.natAdd nA j ∈ supp
  have hsum_card : sA.card + sB.card = supp.card := by
    have hdisj : Disjoint (sA.image (Fin.castAdd nB)) (sB.image (Fin.natAdd nA)) := by
      rw [Finset.disjoint_left]
      intro idx h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, hEq⟩
      have hval := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    have hunion : sA.image (Fin.castAdd nB) ∪ sB.image (Fin.natAdd nA) = supp := by
      ext idx
      simp only [Finset.mem_union, Finset.mem_image, sA, sB, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
      · intro hidx
        by_cases hlt : idx.val < nA
        · left
          refine ⟨⟨idx.val, hlt⟩, ?_, Fin.ext rfl⟩
          convert hidx using 1
          exact Fin.ext rfl
        · right
          refine ⟨⟨idx.val - nA, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
          convert hidx using 1
          exact Fin.ext (by simp; omega)
    have hcardA : (sA.image (Fin.castAdd nB)).card = sA.card :=
      Finset.card_image_of_injective _ (Fin.castAdd_injective nA nB)
    have hcardB : (sB.image (Fin.natAdd nA)).card = sB.card :=
      Finset.card_image_of_injective _ (Fin.natAdd_injective nB nA)
    rw [← hcardA, ← hcardB, ← Finset.card_union_of_disjoint hdisj, hunion]
  rcases le_total sA.card sB.card with hAB | hBA
  · have ha_le : sA.card ≤ 2 ^ C.depth / 2 := by omega
    let eA : (sA → Bool) ≃ Fin (2 ^ sA.card) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_bool])
    let projA : Cube nA → (sA → Bool) := fun u i => u i.1
    let liftA : (sA → Bool) → Cube nA := fun a i => if hi : i ∈ sA then a ⟨i, hi⟩ else false
    have hdepA : ∀ u v, C.eval (Fin.append u v) 0 = C.eval (Fin.append (liftA (projA u)) v) 0 :=
      fun u v => congrFun (C.dependsOn_eval fun idx hidx => by
        by_cases hlt : idx.val < nA
        · have hcast : idx = Fin.castAdd nB ⟨idx.val, hlt⟩ := Fin.ext rfl
          rw [hcast, Fin.append_left, Fin.append_left]
          have hmem : (⟨idx.val, hlt⟩ : Fin nA) ∈ sA := by
            simp only [sA, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [← hcast]
          simp [liftA, projA, hmem]
        · have hcast : idx = Fin.natAdd nA ⟨idx.val - nA, by omega⟩ := Fin.ext (by simp; omega)
          rw [hcast, Fin.append_right, Fin.append_right]) 0
    have hpow : 2 ^ sA.card ≤ 2 ^ (2 ^ C.depth / 2) := Nat.pow_le_pow_right (by decide) ha_le
    have hR0 : HasRealFact (2 ^ sA.card) (boolSignMatrix fun u v => C.eval (Fin.append u v) 0) := by
      refine ⟨Matrix.of fun u k => if projA u = eA.symm k then (1 : ℝ) else 0,
        Matrix.of fun k v => (boolSign (C.eval (Fin.append (liftA (eA.symm k)) v) 0) : ℝ), ?_⟩
      ext u v
      simp only [boolSignMatrix, Matrix.of_apply, Matrix.mul_apply]
      have hterm : ∀ k : Fin (2 ^ sA.card),
          (if projA u = eA.symm k then (1 : ℝ) else 0) *
          (boolSign (C.eval (Fin.append (liftA (eA.symm k)) v) 0) : ℝ) =
          if k = eA (projA u) then
            (boolSign (C.eval (Fin.append (liftA (projA u)) v) 0) : ℝ)
          else 0 := fun k => by
        by_cases hk : k = eA (projA u)
        · subst hk; simp [Equiv.symm_apply_apply]
        · have hne : projA u ≠ eA.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
          simp [hk, hne]
      simp_rw [hterm]
      simp [Finset.sum_ite_eq', hdepA u v]
    have hN0 : HasNonnegFact (2 ^ sA.card)
        (boolZeroOneMatrix fun u v => C.eval (Fin.append u v) 0) := by
      refine ⟨Matrix.of fun u k => if projA u = eA.symm k then (1 : ℝ) else 0,
        Matrix.of fun k v => if C.eval (Fin.append (liftA (eA.symm k)) v) 0 then (1 : ℝ) else 0,
        fun u k => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num,
        fun k v => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num, ?_⟩
      ext u v
      simp only [boolZeroOneMatrix, Matrix.of_apply, Matrix.mul_apply]
      have hterm : ∀ k : Fin (2 ^ sA.card),
          (if projA u = eA.symm k then (1 : ℝ) else 0) *
          (if C.eval (Fin.append (liftA (eA.symm k)) v) 0 then (1 : ℝ) else 0) =
          if k = eA (projA u) then
            (if C.eval (Fin.append (liftA (projA u)) v) 0 then (1 : ℝ) else 0)
          else 0 := fun k => by
        by_cases hk : k = eA (projA u)
        · subst hk; simp [Equiv.symm_apply_apply]
        · have hne : projA u ≠ eA.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
          simp [hk, hne]
      simp_rw [hterm]
      simp [Finset.sum_ite_eq', hdepA u v]
    exact ⟨hasRealFact_mono_dim hpow hR0, hasNonnegFact_mono hpow hN0⟩
  · have hb_le : sB.card ≤ 2 ^ C.depth / 2 := by omega
    let eB : (sB → Bool) ≃ Fin (2 ^ sB.card) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_bool])
    let projB : Cube nB → (sB → Bool) := fun v j => v j.1
    let liftB : (sB → Bool) → Cube nB := fun b j => if hj : j ∈ sB then b ⟨j, hj⟩ else false
    have hdepB : ∀ u v, C.eval (Fin.append u v) 0 = C.eval (Fin.append u (liftB (projB v))) 0 :=
      fun u v => congrFun (C.dependsOn_eval fun idx hidx => by
        by_cases hlt : idx.val < nA
        · have hcast : idx = Fin.castAdd nB ⟨idx.val, hlt⟩ := Fin.ext rfl
          rw [hcast, Fin.append_left, Fin.append_left]
        · have hcast : idx = Fin.natAdd nA ⟨idx.val - nA, by omega⟩ := Fin.ext (by simp; omega)
          rw [hcast, Fin.append_right, Fin.append_right]
          have hmem : (⟨idx.val - nA, by omega⟩ : Fin nB) ∈ sB := by
            simp only [sB, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [← hcast]
          simp [liftB, projB, hmem]) 0
    have hpow : 2 ^ sB.card ≤ 2 ^ (2 ^ C.depth / 2) := Nat.pow_le_pow_right (by decide) hb_le
    have hR0 : HasRealFact (2 ^ sB.card) (boolSignMatrix fun u v => C.eval (Fin.append u v) 0) := by
      refine ⟨Matrix.of fun u k => (boolSign (C.eval (Fin.append u (liftB (eB.symm k))) 0) : ℝ),
        Matrix.of fun k v => if projB v = eB.symm k then (1 : ℝ) else 0, ?_⟩
      ext u v
      simp only [boolSignMatrix, Matrix.of_apply, Matrix.mul_apply]
      have hterm : ∀ k : Fin (2 ^ sB.card),
          (boolSign (C.eval (Fin.append u (liftB (eB.symm k))) 0) : ℝ) *
          (if projB v = eB.symm k then (1 : ℝ) else 0) =
          if k = eB (projB v) then
            (boolSign (C.eval (Fin.append u (liftB (projB v))) 0) : ℝ)
          else 0 := fun k => by
        by_cases hk : k = eB (projB v)
        · subst hk; simp [Equiv.symm_apply_apply]
        · have hne : projB v ≠ eB.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
          simp [hk, hne]
      simp_rw [hterm]
      simp [Finset.sum_ite_eq', hdepB u v]
    have hN0 : HasNonnegFact (2 ^ sB.card)
        (boolZeroOneMatrix fun u v => C.eval (Fin.append u v) 0) := by
      refine ⟨Matrix.of fun u k => if C.eval (Fin.append u (liftB (eB.symm k))) 0 then (1 : ℝ) else 0,
        Matrix.of fun k v => if projB v = eB.symm k then (1 : ℝ) else 0,
        fun u k => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num,
        fun k v => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num, ?_⟩
      ext u v
      simp only [boolZeroOneMatrix, Matrix.of_apply, Matrix.mul_apply]
      have hterm : ∀ k : Fin (2 ^ sB.card),
          (if C.eval (Fin.append u (liftB (eB.symm k))) 0 then (1 : ℝ) else 0) *
          (if projB v = eB.symm k then (1 : ℝ) else 0) =
          if k = eB (projB v) then
            (if C.eval (Fin.append u (liftB (projB v))) 0 then (1 : ℝ) else 0)
          else 0 := fun k => by
        by_cases hk : k = eB (projB v)
        · subst hk; simp [Equiv.symm_apply_apply]
        · have hne : projB v ≠ eB.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
          simp [hk, hne]
      simp_rw [hterm]
      simp [Finset.sum_ite_eq', hdepB u v]
    exact ⟨hasRealFact_mono_dim hpow hR0, hasNonnegFact_mono hpow hN0⟩

/-- **Hybrid Cell-Probe + Depth-`d` `B2Circuit` Capacity Bound (`hybrid_table_b2_depth_bound`):**
Every `HybridTableB2` satisfies simultaneously:
1. Depth ceiling: `HasRealFact (2 ^ (L_tr + 2 ^ d_dec / 2))` and
   `HasNonnegFact (2 ^ (L_tr + 2 ^ d_dec / 2))`,
2. Multiplicative-complexity ceiling: `HasRealFact (2 ^ (L_tr + 2 * H.decoder.nonlinearGateCount))`! -/
theorem hybrid_table_b2_depth_bound {X Y : Type*} {S w t L nA nB : ℕ}
    (H : HybridTableB2 X Y S w t L nA nB) :
    let L_tr := t * (Nat.clog 2 S + w)
    HasRealFact (2 ^ (L_tr + 2 ^ H.decoder.depth / 2)) (boolSignMatrix H.eval) ∧
    HasNonnegFact (2 ^ (L_tr + 2 ^ H.decoder.depth / 2)) (boolZeroOneMatrix H.eval) ∧
    HasRealFact (2 ^ (L_tr + 2 * H.decoder.nonlinearGateCount)) (boolSignMatrix H.eval) := by
  dsimp only
  set L_tr := t * (Nat.clog 2 S + w)
  obtain ⟨hR_dec, hN_dec⟩ := b2Circuit_depth_rank_bounds H.decoder
  have hR_depth : HasRealFact (2 ^ (L_tr + 2 ^ H.decoder.depth / 2)) (boolSignMatrix H.eval) := by
    cases S with
    | zero =>
        let encA0 : X → Cube (L + nA) := fun x =>
          Fin.append (H.probeTree x).zeroCellVal (H.encA x)
        have hsub : (boolSignMatrix fun u v => H.decoder.eval (Fin.append u v) 0).submatrix
            encA0 H.encB = boolSignMatrix H.eval := by
          ext x y
          simp only [boolSignMatrix, Matrix.submatrix_apply, Matrix.of_apply, encA0,
            HybridTableB2.eval, ProbeTree.eval_zeroCell]
        have h0 : HasRealFact (2 ^ (2 ^ H.decoder.depth / 2)) (boolSignMatrix H.eval) := by
          rw [← hsub]; exact hasRealFact_comap encA0 H.encB hR_dec
        exact hasRealFact_mono_dim (Nat.pow_le_pow_right (by decide) (by omega)) h0
    | succ S' =>
        have hS : 0 < S' + 1 := Nat.succ_pos S'
        let Mτ : (Fin t → Fin (S' + 1) × Bits w) → Matrix X Y ℝ := fun τ =>
          boolSignMatrix fun x y =>
            H.decoder.eval
              (Fin.append (Fin.append ((H.probeTree x).evalTrace τ) (H.encA x)) (H.encB y)) 0
        have hsum := trace_rect_sum_hasRealFact hS H.probeTree H.prep (boolSignMatrix H.eval) Mτ
          (fun x y => by
            simp only [Mτ, boolSignMatrix, Matrix.of_apply, HybridTableB2.eval,
              ProbeTree.evalTrace_fullTrace])
          (fun τ => by
            have hsub : (boolSignMatrix fun u v => H.decoder.eval (Fin.append u v) 0).submatrix
                (fun x => Fin.append ((H.probeTree x).evalTrace τ) (H.encA x)) H.encB = Mτ τ := by
              ext x y; rfl
            rw [← hsub]; exact hasRealFact_comap _ _ hR_dec)
        have hle : ((S' + 1) * 2 ^ w) ^ t * 2 ^ (2 ^ H.decoder.depth / 2) ≤
            2 ^ (L_tr + 2 ^ H.decoder.depth / 2) := by
          rw [pow_add]
          exact Nat.mul_le_mul_right _ (traceCard_le_two_pow_clog (S' + 1) w t)
        exact hasRealFact_mono_dim hle hsum
  have hN_depth : HasNonnegFact (2 ^ (L_tr + 2 ^ H.decoder.depth / 2)) (boolZeroOneMatrix H.eval) := by
    cases S with
    | zero =>
        let encA0 : X → Cube (L + nA) := fun x =>
          Fin.append (H.probeTree x).zeroCellVal (H.encA x)
        have hsub : (boolZeroOneMatrix fun u v => H.decoder.eval (Fin.append u v) 0).submatrix
            encA0 H.encB = boolZeroOneMatrix H.eval := by
          ext x y
          simp only [boolZeroOneMatrix, Matrix.submatrix_apply, Matrix.of_apply, encA0,
            HybridTableB2.eval, ProbeTree.eval_zeroCell]
        have h0 : HasNonnegFact (2 ^ (2 ^ H.decoder.depth / 2)) (boolZeroOneMatrix H.eval) := by
          rw [← hsub]; exact hasNonnegFact_comap encA0 H.encB hN_dec
        exact hasNonnegFact_mono (Nat.pow_le_pow_right (by decide) (by omega)) h0
    | succ S' =>
        have hS : 0 < S' + 1 := Nat.succ_pos S'
        let Mτ : (Fin t → Fin (S' + 1) × Bits w) → Matrix X Y ℝ := fun τ =>
          boolZeroOneMatrix fun x y =>
            H.decoder.eval
              (Fin.append (Fin.append ((H.probeTree x).evalTrace τ) (H.encA x)) (H.encB y)) 0
        have hsum := trace_rect_sum_hasNonnegFact hS H.probeTree H.prep (boolZeroOneMatrix H.eval) Mτ
          (fun x y => by
            simp only [Mτ, boolZeroOneMatrix, Matrix.of_apply, HybridTableB2.eval,
              ProbeTree.evalTrace_fullTrace]
            rfl)
          (fun τ => by
            have hsub : (boolZeroOneMatrix fun u v => H.decoder.eval (Fin.append u v) 0).submatrix
                (fun x => Fin.append ((H.probeTree x).evalTrace τ) (H.encA x)) H.encB = Mτ τ := by
              ext x y; rfl
            rw [← hsub]; exact hasNonnegFact_comap _ _ hN_dec)
        have hle : ((S' + 1) * 2 ^ w) ^ t * 2 ^ (2 ^ H.decoder.depth / 2) ≤
            2 ^ (L_tr + 2 ^ H.decoder.depth / 2) := by
          rw [pow_add]
          exact Nat.mul_le_mul_right _ (traceCard_le_two_pow_clog (S' + 1) w t)
        exact hasNonnegFact_mono hle hsum
  let Hmc : HybridTableMC X Y S w t L nA nB :=
    ⟨H.probeTree, H.prep, H.encA, H.encB, b2Circuit_to_mcCircuit H.decoder⟩
  have hmc_eval : Hmc.eval = H.eval := by
    funext x y
    unfold HybridTableMC.eval HybridTableB2.eval Hmc
    exact congrFun (b2Circuit_to_mcCircuit_eval H.decoder _) 0
  have hR_mc := (hybrid_table_mc_shadow_bound Hmc).1
  rw [hmc_eval, show Hmc.decoder.mcSize = H.decoder.nonlinearGateCount from
    b2Circuit_to_mcCircuit_mcSize H.decoder] at hR_mc
  exact ⟨hR_depth, hN_depth, hR_mc⟩

/-- **Concrete `secp256k1` & `secp384k1` Depth-`d` `B2Circuit` Hybrid Walls
(`secp256k1_hybrid_table_b2_depth_floor`):**
* `secp256k1`: **`255 ≤ L_tr + 2 ^ H.decoder.depth / 2`** AND
  **`255 ≤ L_tr + 2 * H.decoder.nonlinearGateCount`** (e.g., even a depth-`8` `B2Circuit` decoder
  leaves `127 ≤ L_tr` hard-drive transcript bits!).
* `secp384k1` (all 5 candidates): **`383 ≤ L_tr + 2 ^ H.decoder.depth / 2`** AND
  **`383 ≤ L_tr + 2 * H.decoder.nonlinearGateCount`**! -/
theorem secp256k1_hybrid_table_b2_depth_floor {S w t L nA nB : ℕ} :
    (∀ H : HybridTableB2 ShortKeys ShortKeys S w t L nA nB,
      (∀ P Q, H.eval P Q = secpSplitInnerProd P Q) →
      255 ≤ t * (Nat.clog 2 S + w) + 2 ^ H.decoder.depth / 2 ∧
      255 ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.nonlinearGateCount) ∧
    (∀ c384 ∈ allSecp384k1Candidates,
      ∀ H : HybridTableB2 (ShortScalars c384.n 383) (ShortScalars c384.n 383) S w t L nA nB,
        (∀ x y, H.eval x y = secp384k1SplitInnerProd c384 x y) →
        383 ≤ t * (Nat.clog 2 S + w) + 2 ^ H.decoder.depth / 2 ∧
        383 ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.nonlinearGateCount) := by
  constructor
  · intro H hH
    have hfeq : H.eval = secpSplitInnerProd := funext fun P => funext fun Q => hH P Q
    obtain ⟨hRd, _, hRm⟩ := hybrid_table_b2_depth_bound H
    rw [hfeq] at hRd hRm
    have hsub : secpSplitInnerProdMatrix.submatrix shortKeyEquiv shortKeyEquiv = ipMatrix 255 := by
      ext x y
      simp [secpSplitInnerProdMatrix, ipMatrix, boolSignMatrix, secpSplitInnerProd_shortKeyEquiv]
    have hd : 255 ≤ t * (Nat.clog 2 S + w) + 2 ^ H.decoder.depth / 2 := by
      have hRip : HasRealFact (2 ^ (t * (Nat.clog 2 S + w) + 2 ^ H.decoder.depth / 2))
          (ipMatrix 255) := by
        rw [← hsub]; exact hasRealFact_comap shortKeyEquiv shortKeyEquiv hRd
      have hpow : 2 ^ 255 ≤ 2 ^ (t * (Nat.clog 2 S + w) + 2 ^ H.decoder.depth / 2) := by
        rw [← ipMatrix_realRank 255]; exact hasRealFact_implies_rank_le hRip
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    have hm : 255 ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.nonlinearGateCount := by
      have hRip : HasRealFact (2 ^ (t * (Nat.clog 2 S + w) + 2 * H.decoder.nonlinearGateCount))
          (ipMatrix 255) := by
        rw [← hsub]; exact hasRealFact_comap shortKeyEquiv shortKeyEquiv hRm
      have hpow : 2 ^ 255 ≤ 2 ^ (t * (Nat.clog 2 S + w) + 2 * H.decoder.nonlinearGateCount) := by
        rw [← ipMatrix_realRank 255]; exact hasRealFact_implies_rank_le hRip
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    exact ⟨hd, hm⟩
  · intro c384 hc H hH
    have h383 : 2 ^ 383 < c384.n := all_secp384k1_n_gt_2pow383 c384 hc
    let e := shortScalarEquiv h383
    have hfeq : H.eval = secp384k1SplitInnerProd c384 := funext fun x => funext fun y => hH x y
    obtain ⟨hRd, _, hRm⟩ := hybrid_table_b2_depth_bound H
    rw [hfeq] at hRd hRm
    have hsub : (secp384k1SplitInnerProdMatrix c384).submatrix e e = ipMatrix 383 := by
      ext x y
      simp only [secp384k1SplitInnerProdMatrix, ipMatrix, boolSignMatrix, Matrix.submatrix_apply,
        Matrix.of_apply, secp384k1SplitInnerProd, e, encodeNat_shortScalarEquiv]
    have hd : 383 ≤ t * (Nat.clog 2 S + w) + 2 ^ H.decoder.depth / 2 := by
      have hRip : HasRealFact (2 ^ (t * (Nat.clog 2 S + w) + 2 ^ H.decoder.depth / 2))
          (ipMatrix 383) := by
        rw [← hsub]; exact hasRealFact_comap e e hRd
      have hpow : 2 ^ 383 ≤ 2 ^ (t * (Nat.clog 2 S + w) + 2 ^ H.decoder.depth / 2) := by
        rw [← ipMatrix_realRank 383]; exact hasRealFact_implies_rank_le hRip
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    have hm : 383 ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.nonlinearGateCount := by
      have hRip : HasRealFact (2 ^ (t * (Nat.clog 2 S + w) + 2 * H.decoder.nonlinearGateCount))
          (ipMatrix 383) := by
        rw [← hsub]; exact hasRealFact_comap e e hRm
      have hpow : 2 ^ 383 ≤ 2 ^ (t * (Nat.clog 2 S + w) + 2 * H.decoder.nonlinearGateCount) := by
        rw [← ipMatrix_realRank 383]; exact hasRealFact_implies_rank_le hRip
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    exact ⟨hd, hm⟩

/-- **Hybrid Cell-Probe + De Morgan `Cslib` `BoolCircuit` Decoder (`HybridTableBoolCircuit`):**
Pairs an adaptive `t`-probe `w`-bit hard drive with a standard De Morgan `BoolCircuit (L + nA + nB) 1`
decoder (`AND` / `OR` / `NOT` / constants). -/
structure HybridTableBoolCircuit (X Y : Type*) (S w t L nA nB : ℕ) : Type _ where
  probeTree : X → ProbeTree S w (Bits L) t
  prep : Y → (Fin S → Bits w)
  encA : X → Cube nA
  encB : Y → Cube nB
  decoder : BoolCircuit (L + nA + nB) 1

/-- Evaluate a `HybridTableBoolCircuit` on bipartite input `(x, y)`. -/
def HybridTableBoolCircuit.eval {X Y : Type*} {S w t L nA nB : ℕ}
    (H : HybridTableBoolCircuit X Y S w t L nA nB) (x : X) (y : Y) : Bool :=
  evalBool H.decoder
    (Fin.append (Fin.append ((H.probeTree x).eval (H.prep y)) (H.encA x)) (H.encB y)) 0

/-- Compile any `HybridTableBoolCircuit` into an equivalent `HybridTableMC` with exact
`mcSize = binaryGateCount H.decoder ≤ H.decoder.size`. -/
def HybridTableBoolCircuit.toMC {X Y : Type*} {S w t L nA nB : ℕ}
    (H : HybridTableBoolCircuit X Y S w t L nA nB) : HybridTableMC X Y S w t L nA nB where
  probeTree := H.probeTree
  prep := H.prep
  encA := H.encA
  encB := H.encB
  decoder := boolCircuit_to_mcCircuit H.decoder

theorem HybridTableBoolCircuit.toMC_eval {X Y : Type*} {S w t L nA nB : ℕ}
    (H : HybridTableBoolCircuit X Y S w t L nA nB) (x : X) (y : Y) :
    H.toMC.eval x y = H.eval x y := by
  unfold HybridTableMC.eval HybridTableBoolCircuit.eval HybridTableBoolCircuit.toMC
  exact congrFun (boolCircuit_to_mcCircuit_eval H.decoder _) 0

/-- **Hybrid Cell-Probe + `Cslib` `BoolCircuit` Floor on `secp256k1` & `secp384k1`
(`secp256k1_hybrid_table_boolCircuit_floor`):**
Every adaptive `t`-probe `w`-bit hard drive paired with a `Cslib` De Morgan `BoolCircuit` decoder
(for ANY hint width `L`) obeys:
* On `secp256k1`: `255 ≤ t * (Nat.clog 2 S + w) + 2 * binaryGateCount H.decoder` and
  `255 ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.size`,
* On every candidate in `allSecp384k1Candidates`:
  `383 ≤ t * (Nat.clog 2 S + w) + 2 * binaryGateCount H.decoder` and
  `383 ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.size`! -/
theorem secp256k1_hybrid_table_boolCircuit_floor {S w t L nA nB : ℕ} :
    (∀ H : HybridTableBoolCircuit ShortKeys ShortKeys S w t L nA nB,
      (∀ P Q : ShortKeys, H.eval P Q = secpSplitInnerProd P Q) →
      255 ≤ t * (Nat.clog 2 S + w) + 2 * binaryGateCount H.decoder ∧
      255 ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.size) ∧
    (∀ c384 ∈ allSecp384k1Candidates,
      ∀ H : HybridTableBoolCircuit (ShortScalars c384.n 383) (ShortScalars c384.n 383) S w t L nA nB,
        (∀ x y : ShortScalars c384.n 383, H.eval x y = secp384k1SplitInnerProd c384 x y) →
        383 ≤ t * (Nat.clog 2 S + w) + 2 * binaryGateCount H.decoder ∧
        383 ≤ t * (Nat.clog 2 S + w) + 2 * H.decoder.size) := by
  constructor
  · intro H hH
    have hmc := ((hybrid_table_distortion_tradeoff (S := S) (w := w) (t := t) (L := L)
      (nA := nA) (nB := nB)).1 H.toMC (fun P Q => by rw [H.toMC_eval]; exact hH P Q)).1
    change 255 ≤ t * (Nat.clog 2 S + w) + 2 * (boolCircuit_to_mcCircuit H.decoder).mcSize at hmc
    rw [boolCircuit_to_mcCircuit_mcSize] at hmc
    have hle := binaryGateCount_le_size H.decoder
    exact ⟨hmc, by omega⟩
  · intro c384 hc H hH
    have hmc := ((hybrid_table_distortion_tradeoff (S := S) (w := w) (t := t) (L := L)
      (nA := nA) (nB := nB)).2.1 c384 hc H.toMC (fun x y => by rw [H.toMC_eval]; exact hH x y)).1
    change 383 ≤ t * (Nat.clog 2 S + w) + 2 * (boolCircuit_to_mcCircuit H.decoder).mcSize at hmc
    rw [boolCircuit_to_mcCircuit_mcSize] at hmc
    have hle := binaryGateCount_le_size H.decoder
    exact ⟨hmc, by omega⟩

/-! ### 3.4 Hamming-Ball Lossy Phonebook Distortion Floor & Computational Collapse to Exact ECDLP -/

/-- **Single-Key Compressed Phonebook / Cell-Probe Lossy Distortion Floor
(`lossy_phonebook_single_key_distortion_floor`):**
If a `t`-probe `w`-bit adaptive cell-probe lookup (with fixed query tree `T` over an arbitrary
table `prep k : Fin S → Bits w`) recovers a distorted 256-bit estimate of Bitcoin's `secp256k1`
private key `k` within Hamming radius `r`, then:
1. Exact integer rate-distortion bound:
   `Secp256k1.n ≤ 2 ^ (t * w) * hammingBallVolume 2 256 r`,
2. Exact real `log₂` rate-distortion bound:
   `Real.logb 2 Secp256k1.n - Real.logb 2 (hammingBallVolume 2 256 r) ≤ (t * w : ℝ)`,
3. Concrete kernel-verified distortion floors: `170 ≤ t * w` (`r = 16`), `117 ≤ t * w` (`r = 32`),
   `49 ≤ t * w` (`r = 64`)! -/
theorem lossy_phonebook_single_key_distortion_floor {S w t r : ℕ}
    (T : ProbeTree S w (Bits 256) t) (prep : ZMod Secp256k1.n → (Fin S → Bits w))
    (hrec : ∀ k : ZMod Secp256k1.n,
      Compression.hammingDist (encodeNat 256 k.val) (T.eval (prep k)) ≤ r) :
    Secp256k1.n ≤ 2 ^ (t * w) * hammingBallVolume 2 256 r ∧
    Real.logb 2 Secp256k1.n - Real.logb 2 (hammingBallVolume 2 256 r) ≤ ((t * w : ℕ) : ℝ) ∧
    (r = 16 → 170 ≤ t * w) ∧
    (r = 32 → 117 ≤ t * w) ∧
    (r = 64 → 49 ≤ t * w) := by
  let enc : ZMod Secp256k1.n → Bits (t * w) :=
    fun k => cubeBlocksEquiv t w (T.wordTranscript (prep k))
  let dec : Bits (t * w) → Bits 256 :=
    fun bits => T.decodeWordTranscript ((cubeBlocksEquiv t w).symm bits)
  have hdec_rec : ∀ k : ZMod Secp256k1.n,
      Compression.hammingDist (encodeNat 256 k.val) (dec (enc k)) ≤ r := by
    intro k
    dsimp only [dec, enc]
    rw [Equiv.symm_apply_apply, ProbeTree.decodeWordTranscript_wordTranscript]
    exact hrec k
  have hbit := secp256k1_rate_distortion_bit_floor (t * w) r enc dec hdec_rec
  have hvol_pos : 0 < hammingBallVolume 2 256 r := by
    unfold hammingBallVolume
    have h0 : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
    exact lt_of_lt_of_le (by simp : 0 < Nat.choose 256 0 * (2 - 1) ^ 0)
      (Finset.single_le_sum (f := fun k => Nat.choose 256 k * (2 - 1) ^ k)
        (fun _ _ => Nat.zero_le _) h0)
  have hlog :
      Real.logb 2 Secp256k1.n - Real.logb 2 (hammingBallVolume 2 256 r) ≤ ((t * w : ℕ) : ℝ) := by
    have hR : (Secp256k1.n : ℝ) ≤ ((2 : ℝ) ^ (t * w)) * (hammingBallVolume 2 256 r : ℝ) := by
      exact_mod_cast hbit
    have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := Nat.cast_pos.mpr Secp256k1.n_prime.pos
    have hv_pos : (0 : ℝ) < (hammingBallVolume 2 256 r : ℝ) := Nat.cast_pos.mpr hvol_pos
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (t * w) := by positivity
    have hle_log : Real.logb 2 (Secp256k1.n : ℝ) ≤
        Real.logb 2 ((2 : ℝ) ^ (t * w) * (hammingBallVolume 2 256 r : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) hn_pos hR
    rw [Real.logb_mul (ne_of_gt h2_pos) (ne_of_gt hv_pos),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle_log
    linarith
  refine ⟨hbit, hlog, ?_, ?_, ?_⟩
  · rintro rfl; exact secp256k1_rate_distortion_d16_floor (t * w) enc dec hdec_rec
  · rintro rfl; exact secp256k1_rate_distortion_d32_floor (t * w) enc dec hdec_rec
  · rintro rfl; exact secp256k1_rate_distortion_d64_floor (t * w) enc dec hdec_rec

/-- An `M`-entry `secp256k1` private-key table `T : Fin M → ZMod n` is lossily memorized within
Hamming radius `r` by an `S_bits`-bit compressed phonebook `book` plus a `Cslib` circuit decoder
`D : BoolCircuit (S_bits + b) 256` of size `≤ s_dec`. -/
def LossyPhonebookMemorizable (S_bits b M s_dec r : ℕ) (T : Fin M → ZMod Secp256k1.n) : Prop :=
  ∃ (book : Bits S_bits) (D : BoolCircuit (S_bits + b) 256),
    D.size ≤ s_dec ∧
    ∀ i : Fin M,
      Compression.hammingDist (encodeNat 256 (T i).val)
        (evalBool D (Fin.append book (encodeNat b i.val))) ≤ r

/-- Set of all `M`-entry `secp256k1` key tables with a `(S_bits, s_dec)` lossy phonebook
representation within Hamming radius `r`. -/
noncomputable def lossyPhonebookSet (S_bits b M s_dec r : ℕ) :
    Finset (Fin M → ZMod Secp256k1.n) :=
  open Classical in
  Finset.univ.filter fun T => LossyPhonebookMemorizable S_bits b M s_dec r T

/-- Exact cardinality bound on lossy phonebook-memorizable `M`-key `secp256k1` tables. -/
theorem card_lossyPhonebookSet_le (S_bits b M s_dec r : ℕ) :
    (lossyPhonebookSet S_bits b M s_dec r).card ≤
      2 ^ S_bits * multiCircuitCodeCount (S_bits + b) 256 s_dec *
        hammingBallVolume 2 256 r ^ M := by
  classical
  let Code := Bits S_bits × MultiCircuitCode (S_bits + b) 256 s_dec
  let center : Code → Fin M → Bits 256 := fun c i =>
    decodeMultiCircuit c.2 (Fin.append c.1 (encodeNat b i.val))
  let ballTuple : Code → Finset (Fin M → Bits 256) := fun c =>
    Fintype.piFinset fun i : Fin M => hammingBall (center c i) r
  let encodeTable : (Fin M → ZMod Secp256k1.n) → (Fin M → Bits 256) :=
    fun T i => encodeNat 256 (T i).val
  have hinj : Function.Injective encodeTable := fun T₁ T₂ hEq => by
    funext i
    exact encodeNat_secp_injective (congrFun hEq i)
  have hsub : (lossyPhonebookSet S_bits b M s_dec r).image encodeTable ⊆
      Finset.univ.biUnion ballTuple := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨T, hT, rfl⟩
    simp only [lossyPhonebookSet, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rcases hT with ⟨book, D, hsz, hdist⟩
    refine Finset.mem_biUnion.mpr ⟨(book, encodeMultiCircuit D hsz), Finset.mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, center,
      decodeMultiCircuit_encodeMultiCircuit, encodeTable]
    exact hdist i
  have hballCard : ∀ c : Code, (ballTuple c).card = hammingBallVolume 2 256 r ^ M := fun c => by
    rw [Fintype.card_piFinset]
    have hterm : ∀ i : Fin M, (hammingBall (center c i) r).card = hammingBallVolume 2 256 r := fun i => by
      simpa only [Fintype.card_bool] using card_hammingBall (center c i) r
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hCodeCard : Fintype.card Code =
      2 ^ S_bits * multiCircuitCodeCount (S_bits + b) 256 s_dec := by
    dsimp only [Code]
    rw [Fintype.card_prod, card_multiCircuitCode]
    simp [Bits]
  calc (lossyPhonebookSet S_bits b M s_dec r).card
      = ((lossyPhonebookSet S_bits b M s_dec r).image encodeTable).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.biUnion ballTuple).card := Finset.card_le_card hsub
    _ ≤ ∑ c : Code, (ballTuple c).card := Finset.card_biUnion_le
    _ = ∑ _c : Code, hammingBallVolume 2 256 r ^ M :=
          Finset.sum_congr rfl fun c _ => hballCard c
    _ = Fintype.card Code * hammingBallVolume 2 256 r ^ M := by
          simp [Finset.sum_const, Finset.card_univ]
    _ = 2 ^ S_bits * multiCircuitCodeCount (S_bits + b) 256 s_dec *
          hammingBallVolume 2 256 r ^ M := by rw [hCodeCard]

private theorem multiCircuitCodeCount_le_two_pow (m s L : ℕ) (hL : m + s + 1 ≤ 2 ^ L) :
    multiCircuitCodeCount m 256 s ≤ 2 ^ (256 * L + (2 * L + 3) * s) := by
  unfold multiCircuitCodeCount
  have hpow256 : (m + s + 1) ^ 256 ≤ 2 ^ (256 * L) := by
    calc (m + s + 1) ^ 256 ≤ (2 ^ L) ^ 256 := Nat.pow_le_pow_left hL 256
      _ = 2 ^ (256 * L) := by rw [← pow_mul, mul_comm]
  have hgate : 5 * (m + s + 1) ^ 2 ≤ 2 ^ (2 * L + 3) := by
    calc 5 * (m + s + 1) ^ 2
        ≤ 8 * (2 ^ L) ^ 2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hL 2)
      _ = 2 ^ 3 * 2 ^ (2 * L) := by rw [← pow_mul, mul_comm L 2]; norm_num
      _ = 2 ^ (2 * L + 3) := by rw [← pow_add, add_comm]
  have hgates : (5 * (m + s + 1) ^ 2) ^ s ≤ 2 ^ ((2 * L + 3) * s) := by
    calc (5 * (m + s + 1) ^ 2) ^ s ≤ (2 ^ (2 * L + 3)) ^ s := Nat.pow_le_pow_left hgate s
      _ = 2 ^ ((2 * L + 3) * s) := by rw [← pow_mul]
  calc (m + s + 1) ^ 256 * (5 * (m + s + 1) ^ 2) ^ s
      ≤ 2 ^ (256 * L) * 2 ^ ((2 * L + 3) * s) := Nat.mul_le_mul hpow256 hgates
    _ = 2 ^ (256 * L + (2 * L + 3) * s) := (pow_add 2 _ _).symm

/-- Per-key rate Chernoff bound: if `2 ^ R * b ^ 256 ≤ Secp256k1.n * (a ^ r * (b - a) ^ (256 - r))`,
then `R * M ≤ B` for EVERY `M : ℕ`! -/
private theorem lossy_phonebook_chernoff_rate (B M r a b R : ℕ) (hr : r ≤ 256) (hab : 2 * a ≤ b)
    (hb : 0 < b)
    (hnum : 2 ^ R * b ^ 256 ≤ Secp256k1.n * (a ^ r * (b - a) ^ (256 - r)))
    (hfloor : Secp256k1.n ^ M ≤ 2 ^ B * hammingBallVolume 2 256 r ^ M) :
    R * M ≤ B := by
  have hch := hammingBallVolume_binary_chernoff 256 r a b hr hab
  have hpow_le : (2 ^ R * b ^ 256) ^ M ≤ (Secp256k1.n * (a ^ r * (b - a) ^ (256 - r))) ^ M :=
    Nat.pow_le_pow_left hnum M
  have hupper : (Secp256k1.n * (a ^ r * (b - a) ^ (256 - r))) ^ M ≤ 2 ^ B * (b ^ 256) ^ M := by
    calc (Secp256k1.n * (a ^ r * (b - a) ^ (256 - r))) ^ M
        = Secp256k1.n ^ M * (a ^ r * (b - a) ^ (256 - r)) ^ M := mul_pow _ _ M
      _ ≤ (2 ^ B * hammingBallVolume 2 256 r ^ M) * (a ^ r * (b - a) ^ (256 - r)) ^ M :=
            Nat.mul_le_mul_right _ hfloor
      _ = 2 ^ B * (a ^ r * (b - a) ^ (256 - r) * hammingBallVolume 2 256 r) ^ M := by
            rw [mul_assoc, ← mul_pow]; ring_nf
      _ ≤ 2 ^ B * (b ^ 256) ^ M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hch M)
  have hle : 2 ^ (R * M) * (b ^ 256) ^ M ≤ 2 ^ B * (b ^ 256) ^ M := by
    rw [pow_mul, ← mul_pow]
    exact hpow_le.trans hupper
  have hb_pos : 0 < (b ^ 256) ^ M := by positivity
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_mul_le_mul_right hle hb_pos)

/-- **Hamming-Ball Lossy Phonebook Distortion Theorem (`lossy_phonebook_distortion_floor`):**
Suppose an `S_bits`-bit compressed phonebook plus a `Cslib` `BoolCircuit (S_bits + b) 256` decoder
of size `≤ s_dec` lossily memorizes every `M`-key `secp256k1` table within Hamming radius `r`
(literally storing the distortion function in `S_bits + decoder_bits`!). Then:
1. Exact counting bound:
   `Secp256k1.n ^ M ≤ 2 ^ S_bits * multiCircuitCodeCount (S_bits + b) 256 s_dec * hammingBallVolume 2 256 r ^ M`.
2. Exact real Shannon rate-distortion inequality:
   `(M : ℝ) * (Real.logb 2 Secp256k1.n - Real.logb 2 (hammingBallVolume 2 256 r)) ≤ (S_bits : ℝ) + Real.logb 2 (multiCircuitCodeCount (S_bits + b) 256 s_dec)`.
3. Concrete pure-`ℕ` Chernoff bit floors (for any wire-index width `L` with
   `S_bits + b + s_dec + 1 ≤ 2 ^ L`, setting `decoderBits := 256 * L + (2 * L + 3) * s_dec`):
   - `r = 0` (exact): **`255 * M ≤ S_bits + decoderBits`**,
   - `r = 16` (`6.25%` error): **`169 * M ≤ S_bits + decoderBits`** (and `170 ≤` at `M = 1`),
   - `r = 32` (`12.5%` error): **`116 * M ≤ S_bits + decoderBits`** (and `117 ≤` at `M = 1`),
   - `r = 64` (`25%` error): **`48 * M ≤ S_bits + decoderBits`** (and `49 ≤` at `M = 1`)! -/
theorem lossy_phonebook_distortion_floor (S_bits b M s_dec r : ℕ)
    (hcover : ∀ T : Fin M → ZMod Secp256k1.n, LossyPhonebookMemorizable S_bits b M s_dec r T) :
    Secp256k1.n ^ M ≤
      2 ^ S_bits * multiCircuitCodeCount (S_bits + b) 256 s_dec *
        hammingBallVolume 2 256 r ^ M ∧
    (M : ℝ) * (Real.logb 2 Secp256k1.n - Real.logb 2 (hammingBallVolume 2 256 r)) ≤
      (S_bits : ℝ) + Real.logb 2 (multiCircuitCodeCount (S_bits + b) 256 s_dec) ∧
    ∀ L : ℕ, S_bits + b + s_dec + 1 ≤ 2 ^ L →
      let decoderBits := 256 * L + (2 * L + 3) * s_dec
      (r = 0 → 255 * M ≤ S_bits + decoderBits) ∧
      (r = 16 → 169 * M ≤ S_bits + decoderBits) ∧
      (r = 32 → 116 * M ≤ S_bits + decoderBits) ∧
      (r = 64 → 48 * M ≤ S_bits + decoderBits) := by
  have hall : (lossyPhonebookSet S_bits b M s_dec r).card = Secp256k1.n ^ M := by
    have huniv : lossyPhonebookSet S_bits b M s_dec r = Finset.univ := by
      ext T
      simp only [lossyPhonebookSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hcover T
    rw [huniv, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcount : Secp256k1.n ^ M ≤
      2 ^ S_bits * multiCircuitCodeCount (S_bits + b) 256 s_dec *
        hammingBallVolume 2 256 r ^ M := by
    rw [← hall]
    exact card_lossyPhonebookSet_le S_bits b M s_dec r
  have hvol_pos : 0 < hammingBallVolume 2 256 r := by
    unfold hammingBallVolume
    have h0 : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
    exact lt_of_lt_of_le (by simp : 0 < Nat.choose 256 0 * (2 - 1) ^ 0)
      (Finset.single_le_sum (f := fun k => Nat.choose 256 k * (2 - 1) ^ k)
        (fun _ _ => Nat.zero_le _) h0)
  have hcode_pos : 0 < multiCircuitCodeCount (S_bits + b) 256 s_dec := by
    unfold multiCircuitCodeCount; positivity
  have hlog :
      (M : ℝ) * (Real.logb 2 Secp256k1.n - Real.logb 2 (hammingBallVolume 2 256 r)) ≤
      (S_bits : ℝ) + Real.logb 2 (multiCircuitCodeCount (S_bits + b) 256 s_dec) := by
    have hR : (Secp256k1.n : ℝ) ^ M ≤
        ((2 : ℝ) ^ S_bits * (multiCircuitCodeCount (S_bits + b) 256 s_dec : ℝ)) *
          (hammingBallVolume 2 256 r : ℝ) ^ M := by
      exact_mod_cast hcount
    have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := Nat.cast_pos.mpr Secp256k1.n_prime.pos
    have hv_pos : (0 : ℝ) < (hammingBallVolume 2 256 r : ℝ) := Nat.cast_pos.mpr hvol_pos
    have hc_pos : (0 : ℝ) < (multiCircuitCodeCount (S_bits + b) 256 s_dec : ℝ) :=
      Nat.cast_pos.mpr hcode_pos
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ S_bits := by positivity
    have hle_log := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hn_pos M) hR
    rw [Real.logb_pow, Real.logb_mul (ne_of_gt (mul_pos h2_pos hc_pos)) (ne_of_gt (pow_pos hv_pos M)),
      Real.logb_mul (ne_of_gt h2_pos) (ne_of_gt hc_pos),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle_log
    linarith
  refine ⟨hcount, hlog, fun L hL => ?_⟩
  dsimp only
  set decoderBits := 256 * L + (2 * L + 3) * s_dec
  have hfloor : Secp256k1.n ^ M ≤ 2 ^ (S_bits + decoderBits) * hammingBallVolume 2 256 r ^ M := by
    have hmc := multiCircuitCodeCount_le_two_pow (S_bits + b) s_dec L hL
    calc Secp256k1.n ^ M
        ≤ 2 ^ S_bits * multiCircuitCodeCount (S_bits + b) 256 s_dec *
            hammingBallVolume 2 256 r ^ M := hcount
      _ ≤ 2 ^ S_bits * 2 ^ decoderBits * hammingBallVolume 2 256 r ^ M :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmc)
      _ = 2 ^ (S_bits + decoderBits) * hammingBallVolume 2 256 r ^ M := by rw [← pow_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    have hvol0 : hammingBallVolume 2 256 0 = 1 := by decide
    rw [hvol0, one_pow, mul_one] at hfloor
    have hn255 : 2 ^ (255 * M) ≤ Secp256k1.n ^ M := by
      rw [pow_mul]; exact Nat.pow_le_pow_left Secp256k1.n_bit_bounds.1 M
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hn255.trans hfloor)
  · rintro rfl
    exact lossy_phonebook_chernoff_rate (S_bits + decoderBits) M 16 1 16 169
      (by decide) (by decide) (by decide) (by norm_num [Secp256k1.n]) hfloor
  · rintro rfl
    exact lossy_phonebook_chernoff_rate (S_bits + decoderBits) M 32 1 8 116
      (by decide) (by decide) (by decide) (by norm_num [Secp256k1.n]) hfloor
  · rintro rfl
    exact lossy_phonebook_chernoff_rate (S_bits + decoderBits) M 64 1 4 48
      (by decide) (by decide) (by decide) (by norm_num [Secp256k1.n]) hfloor

/-- Helper: constant `BoolCircuit m S_bits` emitting a fixed `S_bits`-bit phonebook `book` in
exact gate count `2` (`const false` + `const true`). -/
def constBitsCircuit (m S_bits : ℕ) (book : Bits S_bits) : BoolCircuit m S_bits where
  size := 2
  program :=
    let p0 : Program Boolean.signature m 1 :=
      .gate .empty ⟨.const false, Fin.elim0⟩
    .gate p0 ⟨.const true, Fin.elim0⟩
  outputs j := if book j then .gate ⟨1, by decide⟩ else .gate ⟨0, by decide⟩

private theorem constBitsCircuit_eval (m S_bits : ℕ) (book : Bits S_bits) (x : Bits m) :
    evalBool (constBitsCircuit m S_bits book) x = book := by
  funext j
  unfold constBitsCircuit evalBool
  cases hb : book j
  · simp only [Circuit.eval, Function.comp_apply, hb, Bool.false_eq_true, ↓reduceIte,
      Program.trace, Program.eval]
    change Fin.lastCases _ _ (Fin.castSucc (0 : Fin 1)) = false
    rw [Fin.lastCases_castSucc]
    change Fin.lastCases _ _ (Fin.last 0) = false
    rw [Fin.lastCases_last]
    rfl
  · simp only [Circuit.eval, Function.comp_apply, hb, ↓reduceIte, Program.trace, Program.eval]
    change Fin.lastCases _ _ (Fin.last 1) = true
    rw [Fin.lastCases_last]
    rfl

/-- Hardwire a fixed `S_bits`-bit compressed phonebook `book` into the first `S_bits` inputs of a
`Cslib` decoder `D : BoolCircuit (S_bits + m) k`, producing a `BoolCircuit m k` of size `D.size + 2`. -/
def hardwirePhonebookCircuit {S_bits m k : ℕ} (book : Bits S_bits)
    (D : BoolCircuit (S_bits + m) k) : BoolCircuit m k :=
  D.comp ((constBitsCircuit m S_bits book).append (Circuit.id Boolean.signature m))

theorem hardwirePhonebookCircuit_spec {S_bits m k : ℕ} (book : Bits S_bits)
    (D : BoolCircuit (S_bits + m) k) :
    (hardwirePhonebookCircuit book D).size = D.size + 2 ∧
    ∀ x : Bits m, evalBool (hardwirePhonebookCircuit book D) x = evalBool D (Fin.append book x) := by
  constructor
  · simp [hardwirePhonebookCircuit, constBitsCircuit, Circuit.size_comp, Circuit.size_append]
    omega
  · intro x
    simp only [hardwirePhonebookCircuit, evalBool, Circuit.eval_comp, Circuit.eval_append,
      Circuit.id, Circuit.eval_wiring]
    have hconst : (constBitsCircuit m S_bits book).eval Boolean.interpretation x = book :=
      constBitsCircuit_eval m S_bits book x
    rw [hconst]
    rfl

/-- **Computational Collapse of Lossy Compressed Phonebook + Decoder into `100%`-Exact `secp256k1`
ECDLP (`lossy_phonebook_circuit_collapses_to_exact_ecdlp`):**
If a compressed `S_bits`-bit phonebook `book` paired with a `Cslib` decoder
`D : BoolCircuit (S_bits + 513) 256` recovers a `pNum / pDen` fraction of Bitcoin `secp256k1`
private keys within Hamming distortion `≤ r` from their public keys `k • G`, then wiring straight
into `MetaComplexityOWFFloor.secp256k1_hamming_ball_circuit_recovery` constructively yields a
**`100%`-exact `BoolCircuit 513 256`** solving EVERY `secp256k1` key! -/
theorem lossy_phonebook_circuit_collapses_to_exact_ecdlp {S_bits : ℕ}
    (book : Bits S_bits) (D : BoolCircuit (S_bits + 513) 256) (r pNum pDen : ℕ)
    (hp : 0 < pNum)
    (hlossy : pNum * Secp256k1.n ≤
      pDen * (Finset.univ.filter fun k : ZMod Secp256k1.n =>
        Compression.hammingDist (encodeNat 256 k.val)
          (evalBool D (Fin.append book (encodeSecpPoint (k • Secp256k1.gen)))) ≤ r).card) :
    ∃ Cexact : BoolCircuit 513 256,
      SolvesSecpExact Cexact ∧
      Cexact.size ≤ (256 * pDen) *
        (D.size + 2 + hammingBallVolume 2 256 r * maskBranchOverhead + muxOverhead) +
        (256 * pDen) * branchOverhead + muxOverhead := by
  let D' : BoolCircuit 513 256 := hardwirePhonebookCircuit book D
  obtain ⟨hsz, hev⟩ := hardwirePhonebookCircuit_spec book D
  have hfilt :
      (Finset.univ.filter fun k : ZMod Secp256k1.n =>
        Compression.hammingDist (encodeNat 256 k.val)
          (evalBool D (Fin.append book (encodeSecpPoint (k • Secp256k1.gen)))) ≤ r) =
      (Finset.univ.filter fun k : ZMod Secp256k1.n =>
        Compression.hammingDist (encodeNat 256 k.val)
          (evalBool D' (encodeSecpPoint (k • Secp256k1.gen))) ≤ r) := by
    congr 1; funext k; rw [hev]
  have hlossy' : pNum * Secp256k1.n ≤
      pDen * (Finset.univ.filter fun k : ZMod Secp256k1.n =>
        Compression.hammingDist (encodeNat 256 k.val)
          (evalBool D' (encodeSecpPoint (k • Secp256k1.gen))) ≤ r).card :=
    hfilt ▸ hlossy
  obtain ⟨_, _, Cexact, hexact, hCsz⟩ := secp256k1_hamming_ball_circuit_recovery D' r pNum pDen hp hlossy'
  rw [hsz] at hCsz
  exact ⟨Cexact, hexact, hCsz⟩

/-! ## Section 4: The 2025 Korten–Pitassi–Impagliazzo `NC⁰ Avoid ↔ Cell-Probe` Bridge -/

/-! ### 4.1 `NC⁰_k` Local Truth-Table Printers (`LocalPrinter`) & Linear-Size `BoolCircuit` Compilation -/

/-- An **`NC⁰_k` (`k`-local) truth-table printer** mapping `m` input dials (`Bits m`) to an `N`-bit
poster (`Bits N`), where every output bit `j : Fin N` depends on at most `k` input dials
`deps j : Fin k → Fin m` combined by an arbitrary local truth table `localFn j : Bits k → Bool`. -/
structure LocalPrinter (m N k : ℕ) : Type where
  deps : Fin N → Fin k → Fin m
  localFn : Fin N → Bits k → Bool

namespace LocalPrinter

/-- Evaluate a `LocalPrinter m N k` on input dials `x : Bits m`. -/
def eval {m N k : ℕ} (G : LocalPrinter m N k) (x : Bits m) : Bits N :=
  fun j => G.localFn j (fun r => x (G.deps j r))

/-- Output poster `y : Bits N` avoids the range of `LocalPrinter` `G`. -/
def Avoids {m N k : ℕ} (G : LocalPrinter m N k) (y : Bits N) : Prop :=
  ∀ x : Bits m, G.eval x ≠ y

/-- Exact `k`-locality certificate: output coordinate `j` depends solely on the `≤ k` input dials
in `Finset.univ.image (G.deps j)`. -/
theorem depends_only_on_deps {m N k : ℕ} (G : LocalPrinter m N k) (j : Fin N) :
    (Finset.univ.image (G.deps j)).card ≤ k ∧
    ∀ x₁ x₂ : Bits m,
      (∀ i ∈ Finset.univ.image (G.deps j), x₁ i = x₂ i) →
      G.eval x₁ j = G.eval x₂ j := by
  refine ⟨by
    calc (Finset.univ.image (G.deps j)).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp,
    fun x₁ x₂ h => ?_⟩
  unfold eval
  congr 1
  funext r
  exact h (G.deps j r) (Finset.mem_image_of_mem _ (Finset.mem_univ r))

/-- **Exact `Cslib` `BoolCircuit` Compilation (`LocalPrinter.exists_boolCircuit`):**
Every `k`-local printer `G : LocalPrinter m N k` compiles into a `Cslib` `BoolCircuit m N` of size
at most `N * lookupTableSizeBound k` (strictly linear in `N` for constant locality `k`!) such that
`AvoidsRange C y ↔ G.Avoids y`. -/
theorem exists_boolCircuit {m N k : ℕ} (G : LocalPrinter m N k) :
    ∃ C : BoolCircuit m N,
      C.size ≤ N * HardnessRandomnessFloor.lookupTableSizeBound k ∧
      (∀ x : Bits m, evalBool C x = G.eval x) ∧
      (∀ y : Bits N, AvoidsRange C y ↔ G.Avoids y) := by
  have hrec : ∀ n : ℕ, ∀ (deps : Fin n → Fin k → Fin m) (fns : Fin n → Bits k → Bool),
      ∃ C : BoolCircuit m n,
        C.size ≤ n * HardnessRandomnessFloor.lookupTableSizeBound k ∧
        ∀ x : Bits m, evalBool C x = fun j => fns j (fun r => x (deps j r)) := by
    intro n
    induction n with
    | zero =>
        intro _ _
        refine ⟨Circuit.wiring Boolean.signature Fin.elim0, by simp, fun _ => funext fun j => j.elim0⟩
    | succ n' ih =>
        intro deps fns
        obtain ⟨C0, hC0_sz, hC0_ev⟩ := ih (fun j => deps j.castSucc) (fun j => fns j.castSucc)
        obtain ⟨Cl0, hCl0_ev, hCl0_sz⟩ :=
          HardnessRandomnessFloor.exists_lookupTableCircuit (fns (Fin.last n'))
        let Cl : BoolCircuit m 1 := Cl0.mapInputs (deps (Fin.last n'))
        refine ⟨C0.append Cl, ?_, fun x => ?_⟩
        · simp only [Circuit.size_append, Cl, Circuit.mapInputs_size, Nat.succ_mul]
          omega
        · funext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · have h1 := congrFun (hCl0_ev (x ∘ deps (Fin.last n'))) 0
            simp only [evalBool, Cl, Circuit.eval_append, Circuit.eval_mapInputs,
              Fin.append_right_eq_snoc, Fin.snoc_last]
            exact h1
          · simpa [evalBool, Circuit.eval_append, Fin.append_right_eq_snoc] using
              congrFun (hC0_ev x) i
  obtain ⟨C, hsz, hev⟩ := hrec N G.deps G.localFn
  refine ⟨C, hsz, hev, fun y => ?_⟩
  constructor
  · intro hA x hx; exact hA x ((hev x).trans hx)
  · intro hA x hx; exact hA x ((hev x).symm.trans hx)

/-- Counting lower bound on avoiding posters of any `LocalPrinter m N k`:
at least `2 ^ N - 2 ^ m` posters in `Bits N` avoid `G` (and whenever `m < N`, an avoiding poster
unconditionally exists). -/
theorem card_avoiding_ge_localPrinter {m N k : ℕ} (G : LocalPrinter m N k) :
    open Classical in
    2 ^ N - 2 ^ m ≤ (Finset.univ.filter fun y : Bits N => G.Avoids y).card ∧
    (m < N → ∃ y : Bits N, G.Avoids y) := by
  classical
  obtain ⟨C, _, _, hav⟩ := G.exists_boolCircuit
  have heq : (Finset.univ.filter fun y : Bits N => G.Avoids y) = avoidingSet C := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_avoidingSet, hav y]
  refine ⟨by rw [heq]; exact card_avoiding_ge C, fun hlt => ?_⟩
  obtain ⟨y, hy⟩ := rangeAvoidance_exists hlt C
  exact ⟨y, (hav y).mp hy⟩

end LocalPrinter

/-! ### 4.2 Exact Bidirectional Equivalence `NonAdaptiveCellProbe ↔ NC⁰` Printer -/

/-- Exact bijection unpacking a flat `(S * w)`-bit dial vector into an `S`-cell `w`-bit table. -/
def tableEquivBits (S w : ℕ) : (Fin S → Bits w) ≃ Bits (S * w) :=
  cubeBlocksEquiv S w

/-- **Cell-Probe Data Structure as `NC⁰_{t * w}` Truth-Table Printer (`cellProbeAsNC0Printer`):**
Given ANY `t`-probe non-adaptive static cell-probe scheme on `S` cells of width `w` bits answering
`N` Boolean queries, mapping the `S * w` unpacked table dials to the `N` query answers is literally
a `(t * w)`-local `NC⁰` printer `LocalPrinter (S * w) N (t * w)`! -/
def cellProbeAsNC0Printer {N S w t : ℕ}
    (P : NonAdaptiveCellProbeScheme (Fin N) S w Bool t) : LocalPrinter (S * w) N (t * w) where
  deps j idx :=
    finProdFinEquiv (P.addrs j (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)
  localFn j bits :=
    P.decode j (fun p b => bits (finProdFinEquiv (p, b)))

/-- Exact evaluation equivalence between `cellProbeAsNC0Printer P` and `P.eval`. -/
theorem cellProbeAsNC0Printer_eval {N S w t : ℕ}
    (P : NonAdaptiveCellProbeScheme (Fin N) S w Bool t) (tbl : Fin S → Bits w) :
    (cellProbeAsNC0Printer P).eval (tableEquivBits S w tbl) = P.eval tbl := by
  funext j
  simp only [LocalPrinter.eval, cellProbeAsNC0Printer, NonAdaptiveCellProbeScheme.eval]
  congr 1
  funext p b
  dsimp only [tableEquivBits, cubeBlocksEquiv, Equiv.coe_fn_mk]
  rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

theorem cellProbeAsNC0Printer_eval_bits {N S w t : ℕ}
    (P : NonAdaptiveCellProbeScheme (Fin N) S w Bool t) (x : Bits (S * w)) :
    (cellProbeAsNC0Printer P).eval x = P.eval ((tableEquivBits S w).symm x) := by
  have h := cellProbeAsNC0Printer_eval P ((tableEquivBits S w).symm x)
  rwa [Equiv.apply_symm_apply] at h

/-- **Converse Bridge (`nc0PrinterAsCellProbe`):**
Every `k`-local `NC⁰_k` truth-table printer `G : LocalPrinter S N k` is literally a `k`-probe
non-adaptive `1`-bit-cell static cell-probe scheme on `S` cells answering `N` Boolean queries! -/
def nc0PrinterAsCellProbe {S N k : ℕ} (G : LocalPrinter S N k) :
    NonAdaptiveCellProbeScheme (Fin N) S 1 Bool k where
  addrs := G.deps
  decode j words := G.localFn j (fun p => words p 0)

theorem nc0PrinterAsCellProbe_eval {S N k : ℕ} (G : LocalPrinter S N k) (x : Bits S) :
    (nc0PrinterAsCellProbe G).eval (fun cell _ => x cell) = G.eval x := by
  funext j
  rfl

/-- **Exact Bidirectional Korten–Pitassi–Impagliazzo Equivalence (`cellProbe_iff_nc0Printer`):**
A query-answer function `y : Bits N` is representable by `P : NonAdaptiveCellProbeScheme (Fin N) S w Bool t`
with some `S`-cell `w`-bit static table `tbl` IF AND ONLY IF `y` lies in the range of the `NC⁰_{t * w}`
printer `cellProbeAsNC0Printer P`. -/
theorem cellProbe_iff_nc0Printer {N S w t : ℕ}
    (P : NonAdaptiveCellProbeScheme (Fin N) S w Bool t) (y : Bits N) :
    (∃ tbl : Fin S → Bits w, P.eval tbl = y) ↔
    (∃ x : Bits (S * w), (cellProbeAsNC0Printer P).eval x = y) := by
  constructor
  · rintro ⟨tbl, htbl⟩
    exact ⟨tableEquivBits S w tbl, (cellProbeAsNC0Printer_eval P tbl).trans htbl⟩
  · rintro ⟨x, hx⟩
    exact ⟨(tableEquivBits S w).symm x, (cellProbeAsNC0Printer_eval_bits P x).symm.trans hx⟩

/-! ### 4.3 Explicit Refutation of Static Cell-Probe Tables from `Avoid` Witnesses -/

/-- **Unprintable `NC⁰` Poster Refutes Every Static Cell-Probe Table (`avoid_witness_refutes_cellProbe_table`):**
1. ANY poster `y : Bits N` avoiding `cellProbeAsNC0Printer P` (equivalently, avoiding ANY `Cslib`
   `BoolCircuit (S * w) N` implementing `cellProbeAsNC0Printer P`, including from an
   `AvoidSolver (S * w) N`!) is an EXPLICIT query-answer function that **NO `S`-cell `w`-bit table
   can represent under `P`**.
2. Whenever `S * w < N`, at least `2 ^ N - 2 ^ (S * w)` query-answer functions in `Bits N` are
   unrepresentable by `P` (and every `AvoidSolver (S * w) N` produces one constructively!). -/
theorem avoid_witness_refutes_cellProbe_table {N S w t : ℕ}
    (P : NonAdaptiveCellProbeScheme (Fin N) S w Bool t) :
    (∀ y : Bits N, (cellProbeAsNC0Printer P).Avoids y →
      ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y) ∧
    (∀ (C : BoolCircuit (S * w) N) (y : Bits N),
      (∀ x, evalBool C x = (cellProbeAsNC0Printer P).eval x) →
      AvoidsRange C y →
      ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y) ∧
    (AvoidSolver (S * w) N →
      ∃ y : Bits N, ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y) ∧
    (open Classical in
      2 ^ N - 2 ^ (S * w) ≤
        (Finset.univ.filter fun y : Bits N => ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y).card) := by
  classical
  have hiff : ∀ y : Bits N,
      (cellProbeAsNC0Printer P).Avoids y ↔ ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y := fun y => by
    rw [cellProbe_iff_nc0Printer]
    unfold LocalPrinter.Avoids
    push Not
    rfl
  refine ⟨fun y hy => (hiff y).mp hy,
    fun C y hC hAvoid => (hiff y).mp (fun x hx => hAvoid x ((hC x).trans hx)),
    fun O => ?_, ?_⟩
  · obtain ⟨C, _, hC_ev, hC_av⟩ := (cellProbeAsNC0Printer P).exists_boolCircuit
    exact ⟨O.solve C, (hiff _).mp ((hC_av _).mp (O.avoids C))⟩
  · have hfilt :
        (Finset.univ.filter fun y : Bits N => ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y) =
        (Finset.univ.filter fun y : Bits N => (cellProbeAsNC0Printer P).Avoids y) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff y]
    rw [hfilt]
    exact (LocalPrinter.card_avoiding_ge_localPrinter (cellProbeAsNC0Printer P)).1

/-- **Universal Scheme-Class Refutation from `Avoid` (`avoid_family_generator_refutes_all_cellProbe`):**
If a `Cslib` generator `G : BoolCircuit m N` covers every query-answer function representable by
any scheme `P ∈ ℱ` (adaptive OR non-adaptive!) across all `S`-cell `w`-bit tables, then ANY single
`Avoid` witness `y` (`AvoidsRange G y`) refutes EVERY scheme `P ∈ ℱ` across EVERY possible hard
drive simultaneously! -/
theorem avoid_family_generator_refutes_all_cellProbe {m N S w t : ℕ}
    (ℱ : Set (Fin N → ProbeTree S w Bool t)) (G : BoolCircuit m N)
    (hGen : ∀ query ∈ ℱ, ∀ tbl : Fin S → Bits w,
      ∃ seed : Bits m, evalBool G seed = fun j => (query j).eval tbl)
    (y : Bits N) (hAvoid : AvoidsRange G y) :
    ∀ D : AdaptiveCellProbe (Fin N) S w Bool t, D.query ∈ ℱ → D.eval ≠ y := by
  intro D hD hEq
  obtain ⟨seed, hseed⟩ := hGen D.query hD D.table
  exact hAvoid seed (hseed.trans hEq)

/-! ### 4.4 Hub-Cell Locality Collapse & SplitBranch Refutation (`hub_cellProbe_printer_refutable`) -/

/-- Queries of a `t`-probe scheme `P` whose `t` probed cells ALL lie inside the hub set `H`. -/
def hubCoveredQueries {N S w t : ℕ}
    (P : NonAdaptiveCellProbeScheme (Fin N) S w Bool t) (H : Finset (Fin S)) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N => ∀ p : Fin t, P.addrs j p ∈ H

/-- Combine a hub-cell assignment `α : H → Bits w` and a remaining-cell assignment `β` indexed by
`Fin (S - H.card)` into a full table `Fin S → Bits w`. -/
noncomputable def combineHubTable {S w : ℕ} (H : Finset (Fin S))
    (eRem : Fin (S - H.card) ≃ (Finset.univ \ H : Finset (Fin S)))
    (α : H → Bits w) (β : Fin (S - H.card) → Bits w) : Fin S → Bits w :=
  fun cell =>
    if h : cell ∈ H then α ⟨cell, h⟩
    else β (eRem.symm ⟨cell, Finset.mem_sdiff.mpr ⟨Finset.mem_univ cell, h⟩⟩)

/-- Canonical equivalence indexing the `S - H.card` non-hub cells by `Fin (S - H.card)`. -/
noncomputable def nonHubCellEquiv {S : ℕ} (H : Finset (Fin S)) :
    Fin (S - H.card) ≃ (Finset.univ \ H : Finset (Fin S)) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin])).symm

/-- **Hub-Peeling Locality-Collapse Theorem (`hub_cellProbe_residual_locality_drop`):**
Let `H : Finset (Fin S)` be ANY set of `s = H.card` popular "hub" memory cells such that every
query `j : Fin N` probes at most `t'` cells outside `H` (`(Finset.univ.filter fun p => P.addrs j p ∉ H).card ≤ t'`).
Then fixing the contents of the `s` hub cells to ANY assignment `α : H → Bits w` collapses `P`
EXACTLY to a residual **`t'`-probe scheme** on the remaining `S - s` cells — and therefore to a
**`LocalPrinter ((S - s) * w) N (t' * w)`** of strictly lower locality `t' * w`! -/
theorem hub_cellProbe_residual_locality_drop {N S w t t' : ℕ}
    (P : NonAdaptiveCellProbeScheme (Fin N) S w Bool t) (H : Finset (Fin S))
    (hdrop : ∀ j : Fin N, (Finset.univ.filter fun p : Fin t => P.addrs j p ∉ H).card ≤ t')
    (hne : t' = 0 ∨ H.card < S)
    (α : H → Bits w) :
    ∃ G_res : LocalPrinter ((S - H.card) * w) N (t' * w),
      ∀ β : Fin (S - H.card) → Bits w,
        G_res.eval (tableEquivBits (S - H.card) w β) =
          P.eval (combineHubTable H (nonHubCellEquiv H) α β) := by
  classical
  let eRem := nonHubCellEquiv H
  let nonHubProbes (j : Fin N) : Finset (Fin t) :=
    Finset.univ.filter fun p : Fin t => P.addrs j p ∉ H
  rcases hne with rfl | hlt
  · let P_res : NonAdaptiveCellProbeScheme (Fin N) (S - H.card) w Bool 0 :=
      { addrs := fun _ p => Fin.elim0 p
        decode := fun j _ =>
          P.decode j fun p =>
            if h : P.addrs j p ∈ H then α ⟨P.addrs j p, h⟩
            else False.elim (by
              have hmem : p ∈ nonHubProbes j :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩
              have hpos : 0 < (nonHubProbes j).card := Finset.card_pos.mpr ⟨p, hmem⟩
              have hle : (nonHubProbes j).card ≤ 0 := hdrop j
              omega) }
    refine ⟨cellProbeAsNC0Printer P_res, fun β => ?_⟩
    rw [cellProbeAsNC0Printer_eval]
    funext j
    simp only [P_res, NonAdaptiveCellProbeScheme.eval, combineHubTable]
    congr 1
    funext p
    by_cases h : P.addrs j p ∈ H
    · simp [h]
    · exfalso
      have hmem : p ∈ nonHubProbes j := Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩
      have hpos : 0 < (nonHubProbes j).card := Finset.card_pos.mpr ⟨p, hmem⟩
      have hle : (nonHubProbes j).card ≤ 0 := hdrop j
      omega
  · let defCell : Fin (S - H.card) := ⟨0, by omega⟩
    let enumNH (j : Fin N) : Fin (nonHubProbes j).card ≃ nonHubProbes j :=
      (nonHubProbes j).equivFin.symm
    let resAddrs (j : Fin N) (q : Fin t') : Fin (S - H.card) :=
      if hq : q.val < (nonHubProbes j).card then
        let p := (enumNH j ⟨q.val, hq⟩).1
        have hp : P.addrs j p ∉ H := (Finset.mem_filter.mp (enumNH j ⟨q.val, hq⟩).2).2
        eRem.symm ⟨P.addrs j p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩⟩
      else defCell
    let resDecode (j : Fin N) (words : Fin t' → Bits w) : Bool :=
      P.decode j fun p =>
        if h : P.addrs j p ∈ H then α ⟨P.addrs j p, h⟩
        else
          let idx := (enumNH j).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩⟩
          words ⟨idx.val, lt_of_lt_of_le idx.isLt (hdrop j)⟩
    let P_res : NonAdaptiveCellProbeScheme (Fin N) (S - H.card) w Bool t' :=
      { addrs := resAddrs, decode := resDecode }
    refine ⟨cellProbeAsNC0Printer P_res, fun β => ?_⟩
    rw [cellProbeAsNC0Printer_eval]
    funext j
    simp only [P_res, resDecode, resAddrs, NonAdaptiveCellProbeScheme.eval, combineHubTable]
    congr 1
    funext p
    by_cases h : P.addrs j p ∈ H
    · simp [h]
    · simp only [h, ↓reduceDIte]
      split_ifs with hlt_idx
      · have hback : (enumNH j ⟨((enumNH j).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩⟩).val,
            hlt_idx⟩).1 = p := by
          have h1 : (⟨((enumNH j).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩⟩).val,
              hlt_idx⟩ : Fin (nonHubProbes j).card) =
              (enumNH j).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩⟩ := Fin.eta _ _
          rw [h1]
          exact congrArg Subtype.val ((enumNH j).apply_symm_apply _)
        congr 1
        apply eRem.symm.congr_arg
        exact Subtype.ext (congrArg (P.addrs j) hback)
      · exact absurd (Fin.isLt _) hlt_idx

/-- **Hub-Saturation Refutation (`hub_cellProbe_saturated_refutable`):**
If a subset `H : Finset (Fin S)` of `s` hub cells saturates strictly more than `s * w` queries
(`H.card * w < (hubCoveredQueries P H).card`), then:
1. Every query in `hubCoveredQueries P H` depends ONLY on the `s` hub cells (completely ignoring
   the remaining `S - s` cells!),
2. There exists an explicit poster `y : Bits N` avoiding `cellProbeAsNC0Printer P` (unrepresentable
   by ANY `S`-cell `w`-bit table!),
3. At least `2 ^ N - 2 ^ (N - (hubCoveredQueries P H).card + H.card * w)` posters avoid `P`! -/
theorem hub_cellProbe_saturated_refutable {N S w t : ℕ}
    (P : NonAdaptiveCellProbeScheme (Fin N) S w Bool t) (H : Finset (Fin S))
    (hsat : H.card * w < (hubCoveredQueries P H).card) :
    (∀ (tbl₁ tbl₂ : Fin S → Bits w), (∀ c ∈ H, tbl₁ c = tbl₂ c) →
      ∀ j ∈ hubCoveredQueries P H, P.eval tbl₁ j = P.eval tbl₂ j) ∧
    (∃ y : Bits N, ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y) ∧
    (open Classical in
      2 ^ N - 2 ^ (N - (hubCoveredQueries P H).card + H.card * w) ≤
        (Finset.univ.filter fun y : Bits N => ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y).card) := by
  classical
  have hinv : ∀ (tbl₁ tbl₂ : Fin S → Bits w), (∀ c ∈ H, tbl₁ c = tbl₂ c) →
      ∀ j ∈ hubCoveredQueries P H, P.eval tbl₁ j = P.eval tbl₂ j := by
    intro tbl₁ tbl₂ hH j hj
    have hcov : ∀ p : Fin t, P.addrs j p ∈ H := (Finset.mem_filter.mp hj).2
    unfold NonAdaptiveCellProbeScheme.eval
    congr 1
    funext p
    exact hH (P.addrs j p) (hcov p)
  refine ⟨hinv, ?_, ?_⟩
  · let Q_H := hubCoveredQueries P H
    let evalOnHub : (H → Bits w) → (Q_H → Bool) := fun α j =>
      P.decode j.1 fun p => α ⟨P.addrs j.1 p, (Finset.mem_filter.mp j.2).2 p⟩
    have hcard_lt : Fintype.card (H → Bits w) < Fintype.card (Q_H → Bool) := by
      simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe,
        ← pow_mul]
      rw [mul_comm]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) hsat
    have hnot_surj : ¬ Function.Surjective evalOnHub := fun hsurj => by
      have hle := Fintype.card_le_of_surjective evalOnHub hsurj
      omega
    unfold Function.Surjective at hnot_surj
    push Not at hnot_surj
    obtain ⟨y_sub, hy_sub⟩ := hnot_surj
    let y : Bits N := fun j => if hj : j ∈ Q_H then y_sub ⟨j, hj⟩ else false
    refine ⟨y, ?_⟩
    rintro ⟨tbl, htbl⟩
    apply hy_sub (fun h : H => tbl h.1)
    funext j
    have hj := congrFun htbl j.1
    have hyj : y j.1 = y_sub j := by simp [y, j.2]
    rw [hyj] at hj
    exact hj
  · let Q_H := hubCoveredQueries P H
    let img : Finset (Bits N) := Finset.univ.image (fun tbl : Fin S → Bits w => P.eval tbl)
    let φ : (H → Bits w) × ((Finset.univ \ Q_H : Finset (Fin N)) → Bool) → Bits N :=
      fun ⟨α, rest⟩ j =>
        if hj : j ∈ Q_H then
          P.decode j fun p => α ⟨P.addrs j p, (Finset.mem_filter.mp hj).2 p⟩
        else
          rest ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hsub : img ⊆ Finset.univ.image φ := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨tbl, _, rfl⟩
      refine Finset.mem_image.mpr ⟨(fun h => tbl h.1, fun j => P.eval tbl j.1),
        Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j ∈ Q_H
      · simp [φ, hj, NonAdaptiveCellProbeScheme.eval]
      · simp [φ, hj]
    have himg_le : img.card ≤ 2 ^ (N - Q_H.card + H.card * w) := by
      calc
        img.card ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
        _ ≤ Fintype.card ((H → Bits w) × ((Finset.univ \ Q_H : Finset (Fin N)) → Bool)) := by
            simpa using Finset.card_image_le (f := φ) (s := Finset.univ)
        _ = 2 ^ (N - Q_H.card + H.card * w) := by
            rw [Fintype.card_prod]
            simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
              ← pow_mul]
            rw [mul_comm w H.card, mul_comm (2 ^ (H.card * w)), ← pow_add]
    have hfilt :
        (Finset.univ.filter fun y : Bits N => ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y) =
        Finset.univ \ img := by
      ext y
      simp [img]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hcard_all : Fintype.card (Bits N) = 2 ^ N := by
      simp [Bits]
    rw [hcard_all]
    exact Nat.sub_le_sub_left himg_le (2 ^ N)

/-- **Constructive 2-Bit Anti-Printer for Any Stretching `1`-Local Printer (`oneLocal_explicit_two_bit_avoid`):**
For ANY stretching `1`-local (`NC⁰_1`) printer `G : LocalPrinter m N 1` (`m < N`), pigeonhole
identifies two distinct outputs `j₁ ≠ j₂` reading the exact same input dial `u` — yielding a
2-bit explicit witness refuting `G` across all `2 ^ m` inputs! -/
theorem oneLocal_explicit_two_bit_avoid {m N : ℕ} (hmn : m < N) (G : LocalPrinter m N 1) :
    ∃ (j₁ j₂ : Fin N) (b₁ b₂ : Bool),
      j₁ ≠ j₂ ∧
      ∀ y : Bits N, y j₁ = b₁ → y j₂ = b₂ → G.Avoids y := by
  have hlt : Fintype.card (Fin m) < Fintype.card (Fin N) := by simpa using hmn
  obtain ⟨j₁, j₂, hne, hsame⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin N => G.deps j 0) hlt
  let a₀ := G.localFn j₁ (fun _ => false)
  let a₁ := G.localFn j₁ (fun _ => true)
  let b₀ := G.localFn j₂ (fun _ => false)
  have hfun_eq : ∀ (x : Bits m) (j : Fin N),
      (fun r : Fin 1 => x (G.deps j r)) = fun _ => x (G.deps j 0) := fun x j => by
    funext r; fin_cases r; rfl
  by_cases ha : a₀ = a₁
  · refine ⟨j₁, j₂, !a₀, false, hne, fun y hy₁ _ x hx => ?_⟩
    have h1 := congrFun hx j₁
    rw [hy₁] at h1
    unfold LocalPrinter.eval at h1
    rw [hfun_eq x j₁] at h1
    cases hxu : x (G.deps j₁ 0)
    · rw [hxu] at h1; change a₀ = !a₀ at h1; cases a₀ <;> simp at h1
    · rw [hxu] at h1; change a₁ = !a₀ at h1; rw [← ha] at h1; cases a₀ <;> simp at h1
  · refine ⟨j₁, j₂, a₀, !b₀, hne, fun y hy₁ hy₂ x hx => ?_⟩
    have h1 := congrFun hx j₁
    have h2 := congrFun hx j₂
    rw [hy₁] at h1
    rw [hy₂] at h2
    unfold LocalPrinter.eval at h1 h2
    rw [hfun_eq x j₁] at h1
    rw [hfun_eq x j₂, ← hsame] at h2
    cases hxu : x (G.deps j₁ 0)
    · rw [hxu] at h2; change b₀ = !b₀ at h2; cases b₀ <;> simp at h2
    · rw [hxu] at h1; change a₁ = a₀ at h1; exact ha h1.symm

/-- **SplitBranch Hub-Peeling Cell-Probe Refutation Theorem (`hub_cellProbe_printer_refutable`):**
Let `P : NonAdaptiveCellProbeScheme (Fin N) S w Bool t` be ANY `t`-probe static cell-probe cheat
sheet, and let `H : Finset (Fin S)` be ANY subset of `s = H.card` popular hub memory cells.
1. **Stitched Block-Avoidance Refutation:** Given ANY pairwise-disjoint family of query blocks
   `B : (H → Bits w) → Finset (Fin N)` (one block per hub assignment `α : H → Bits w`) such that
   on each block `B α` there exists a sub-poster `y_α : B α → Bool` avoiding the hub-restricted
   scheme `P|_α` on `B α` (for instance produced by a lower-locality anti-printer after
   `hub_cellProbe_residual_locality_drop`!), stitching `{y_α}` produces a **SINGLE EXPLICIT POSTER
   `y* : Bits N` THAT NO `S`-CELL `w`-BIT HARD DRIVE CAN REPRESENT UNDER `P`**!
2. **Automatic Block-Stretch Instantiation:** Whenever every block satisfies
   `(S - H.card) * w < (B α).card`, such a stitched refutation `y* : Bits N` unconditionally exists
   and refutes EVERY table `tbl : Fin S → Bits w`!
3. **Explicit `1`-Local (`t' = 1`, `w = 1`) Hub-Peeling Instantiation:** When `w = 1`, `H.card < S`,
   every query probes at most `1` non-hub cell, and each block satisfies `S - H.card < (B α).card`,
   every block is refuted by an explicit `2`-bit pigeonhole witness (`oneLocal_explicit_two_bit_avoid`),
   stitching directly into a single global refutation `y* : Bits N`! -/
theorem hub_cellProbe_printer_refutable {N S w t : ℕ}
    (P : NonAdaptiveCellProbeScheme (Fin N) S w Bool t) (H : Finset (Fin S))
    (B : (H → Bits w) → Finset (Fin N))
    (hdisj : Pairwise fun α₁ α₂ => Disjoint (B α₁) (B α₂)) :
    ((∀ α : H → Bits w, ∃ yα : B α → Bool,
        ∀ β : Fin (S - H.card) → Bits w,
          (fun j : B α => P.eval (combineHubTable H (nonHubCellEquiv H) α β) j.1) ≠ yα) →
      ∃ y : Bits N,
        (cellProbeAsNC0Printer P).Avoids y ∧
        ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y) ∧
    ((∀ α : H → Bits w, (S - H.card) * w < (B α).card) →
      ∃ y : Bits N,
        (cellProbeAsNC0Printer P).Avoids y ∧
        ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y) ∧
    (w = 1 → H.card < S →
      (∀ j : Fin N, (Finset.univ.filter fun p : Fin t => P.addrs j p ∉ H).card ≤ 1) →
      (∀ α : H → Bits w, S - H.card < (B α).card) →
      ∃ y : Bits N,
        (cellProbeAsNC0Printer P).Avoids y ∧
        ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y) := by
  classical
  have hstitch :
      (∀ α : H → Bits w, ∃ yα : B α → Bool,
        ∀ β : Fin (S - H.card) → Bits w,
          (fun j : B α => P.eval (combineHubTable H (nonHubCellEquiv H) α β) j.1) ≠ yα) →
      ∃ y : Bits N,
        (cellProbeAsNC0Printer P).Avoids y ∧
        ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y := by
    intro hblocks
    choose yα hyα using hblocks
    let y : Bits N := fun j =>
      if h : ∃ α : H → Bits w, j ∈ B α then yα (Classical.choose h) ⟨j, Classical.choose_spec h⟩
      else false
    have hy_on : ∀ (α : H → Bits w) (j : B α), y j.1 = yα α j := fun α j => by
      have hex : ∃ α' : H → Bits w, j.1 ∈ B α' := ⟨α, j.2⟩
      simp only [y, hex, ↓reduceDIte]
      have heq : Classical.choose hex = α := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) j.2
      have hcast : ∀ (α₁ α₂ : H → Bits w) (_h : α₁ = α₂) (h1 : j.1 ∈ B α₁) (h2 : j.1 ∈ B α₂),
          yα α₁ ⟨j.1, h1⟩ = yα α₂ ⟨j.1, h2⟩ := by
        rintro α₁ _ rfl _ _; rfl
      exact hcast _ _ heq _ j.2
    have hno : ¬ ∃ tbl : Fin S → Bits w, P.eval tbl = y := by
      rintro ⟨tbl, htbl⟩
      let α : H → Bits w := fun h => tbl h.1
      let β : Fin (S - H.card) → Bits w := fun idx => tbl (nonHubCellEquiv H idx).1
      have hcomb : combineHubTable H (nonHubCellEquiv H) α β = tbl := by
        funext c
        unfold combineHubTable
        by_cases hc : c ∈ H
        · simp [hc, α]
        · simp only [hc, ↓reduceDIte, β]
          have hmem : c ∈ (Finset.univ \ H : Finset (Fin S)) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩
          have hback := (nonHubCellEquiv H).apply_symm_apply ⟨c, hmem⟩
          exact congrArg tbl (congrArg Subtype.val hback)
      apply hyα α β
      funext j
      rw [hcomb, ← hy_on α j]
      exact congrFun htbl j.1
    refine ⟨y, ?_, hno⟩
    intro x hx
    exact hno ((cellProbe_iff_nc0Printer P y).mpr ⟨x, hx⟩)
  refine ⟨hstitch, fun hstretch => hstitch fun α => ?_, fun hw1 hHlt hdrop hstretch => hstitch fun α => ?_⟩
  · let evalBlk : (Fin (S - H.card) → Bits w) → (B α → Bool) :=
      fun β j => P.eval (combineHubTable H (nonHubCellEquiv H) α β) j.1
    have hlt : Fintype.card (Fin (S - H.card) → Bits w) < Fintype.card (B α → Bool) := by
      simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe,
        ← pow_mul]
      rw [mul_comm]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (hstretch α)
    have hnot_surj : ¬ Function.Surjective evalBlk := fun hsurj => by
      have hle := Fintype.card_le_of_surjective evalBlk hsurj
      omega
    unfold Function.Surjective at hnot_surj
    push Not at hnot_surj
    exact hnot_surj
  · subst hw1
    obtain ⟨G_res, hG_res⟩ := hub_cellProbe_residual_locality_drop P H hdrop (Or.inr hHlt) α
    let eB : Fin (B α).card ≃ B α := (B α).equivFin.symm
    let eM : Fin ((S - H.card) * 1) ≃ Fin (S - H.card) := Fin.castOrderIso (Nat.mul_one _) |>.toEquiv
    let G_blk : LocalPrinter (S - H.card) (B α).card 1 :=
      { deps := fun j _ => eM (G_res.deps (eB j).1 ⟨0, by decide⟩)
        localFn := fun j bits => G_res.localFn (eB j).1 (fun r => bits ⟨0, by decide⟩) }
    obtain ⟨j₁, j₂, b₁, b₂, hne, hav⟩ := oneLocal_explicit_two_bit_avoid (hstretch α) G_blk
    let yFin : Bits (B α).card := fun j => if j = j₁ then b₁ else if j = j₂ then b₂ else false
    have hyFin_av : G_blk.Avoids yFin := hav yFin (by simp [yFin]) (by simp [yFin, hne.symm])
    refine ⟨fun j => yFin (eB.symm j), fun β hEq => ?_⟩
    let x1 : Bits (S - H.card) := fun c => β c ⟨0, by decide⟩
    apply hyFin_av x1
    funext j
    have htbl_eq : tableEquivBits (S - H.card) 1 β = fun idx => x1 (eM idx) := by
      funext idx
      simp only [tableEquivBits, cubeBlocksEquiv, x1, eM, Equiv.coe_fn_mk]
      have hfst : (finProdFinEquiv.symm idx).1 =
          Fin.cast (Nat.mul_one (S - H.card)) idx := by
        ext
        simp [finProdFinEquiv]
      have hsnd : (finProdFinEquiv.symm idx).2 = ⟨0, by decide⟩ := Fin.ext (by omega)
      rw [hfst, hsnd]
      rfl
    have hev_j := congrFun (hG_res β) (eB j).1
    have hEq_j := congrFun hEq (eB j)
    rw [Equiv.symm_apply_apply] at hEq_j
    rw [← hEq_j, ← hev_j, htbl_eq]
    unfold LocalPrinter.eval G_blk
    dsimp only
    congr 1
    funext r
    have hr0 : r = ⟨0, by decide⟩ := Fin.ext (by omega)
    rw [hr0]

end RhoFloor.CellProbeHybridFloor
