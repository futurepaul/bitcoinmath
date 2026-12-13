module

public import RhoFloor.NaturalProofs
public import RhoFloor.CuttingPlanesFloor
public import RhoFloor.MetaComplexityOWFFloor
public import RhoFloor.EFCookDagSeparation
public import RhoFloor.ForsterSignRankFloor
public import RhoFloor.Depth5ArithFloor

/-!
# Proof Complexity of Circuit Lower Bounds: Razborov (1995) / Krajíček–Pich Unprovability Barriers on `Cslib` & `secp256k1`

This module formalizes four meta-mathematical pillars explaining why **proving strong circuit lower
bounds inside weak or feasible propositional proof systems is itself provably hard**, bridging
`ResolutionProofFloor`, `CuttingPlanesFloor`, `ResKAndFregeFloor`, `EFCookDagSeparation`,
`NaturalProofs`, `MetaComplexityOWFFloor`, `HardnessRandomnessFloor`, `ForsterSignRankFloor`,
and `Depth5ArithFloor` purely symbolically over `Cslib` De Morgan Boolean circuits (`BoolCircuit`):

1. **Section 1 — Truth-Table Circuit-Size Encodings & Proof-of-Circuit-Lower-Bound Soundness:**
   * Defines `CircuitLowerBoundStmt n s f` and `IsHardTruthTable n s tt`, proving exact equivalences
     with `NaturalProofs.ComputableInSize`, `RangeAvoidance.ComputableInSize`, and
     `MetaComplexityOWFFloor.circuitKAt`.
   * Constructs an explicit propositional CNF encoding `circuitEvalCNF n s tt` of circuit
     evaluation on all `2 ^ n` inputs and proves exact soundness and completeness:
     `circuitEvalCNF_unsat_iff : Unsat (circuitEvalCNF n s tt) ↔ IsHardTruthTable n s tt`.
   * Defines `CircuitLBProofSystem n s` and instantiates it concretely (sound and complete) on
     `Resolution` (`ResProof`), `CuttingPlanes` (`CPProof`), `Frege` (`FregeProof`), and
     `Extended Frege` (`EFProof`).
   * Proves the **Symbolic-vs-Case-Check Verification Separation**:
     - `oracle_verify_exact_requires_two_pow_queries`: any adaptive black-box query tree certifying
       a function on `{0, 1}^n` against arbitrary point perturbations requires `2 ^ n ≤ q` queries.
     - `oracle_certify_circuit_lb_requires_many_queries`: any sound black-box query certifier for
       `IsHardTruthTable n s` requires `s < q * (2 * n + 2) + 1` queries.
     - `symbolic_vs_bruteforce_secp256k1_separation`: contrasts symbolic verification of
       `RandomSelfRedCircuit.scalarMulGCircuit` across all `2 ^ 256` keys and symbolic `2 ^ 119` /
       `2 ^ 126` lower bounds (`ForsterSignRankFloor`, `Depth5ArithFloor`) against the `2 ^ 256`
       query floor for brute-force inspection.

2. **Section 2 — Razborov (1995) & Krajíček–Pich PRG-vs-Proof-Complexity Unprovability:**
   * Formalizes proof-naturality (`HasShortLBProof`, `HasShortProofRecognizer`, `IsProofNatural`)
     and proves `prg_refutes_short_natural_lb_proofs` directly via
     `NaturalProofs.razborov_rudich_natural_proofs_barrier` and `NaturalProofs.no_natural_proof_of_prf`.
   * Proves the **Direct PRG Range-Avoidance Obstruction (`razborov_prg_unprovability_theorem`)**:
     for every bit-indexed `Cslib` PRG `E : BoolCircuit (k + n) 1` (with `s_G = E.size + k` via
     `MetaComplexityOWFFloor.bitPRG_output_compressible`) and every `s_G`-compressible multi-output
     PRG `G : BoolCircuit k (2 ^ n)`, NO sound proof system can prove `IsHardTruthTable n s` on any
     PRG output when `s ≥ s_G`; hence every size-`S` sound short-proof recognizer covering a `≥ δ`
     fraction of truth tables distinguishes the PRG from uniform with advantage `≥ δ`.
   * Wires directly into Bitcoin's `secp256k1` Goldreich–Levin PRG
     (`secp256k1_gl_prg_unprovability_barrier`): instantiating `PRGAvoidProofSystem` onto
     `MetaComplexityOWFFloor.secp256k1GLPRGCircuit`, any efficient `Cslib` short-proof recognizer
     certifying a `num / den` fraction of structured triples `(k • G, r, b)` breaks `secp256k1`
     ECDLP via `HardnessRandomnessFloor.secp256k1_gl_prg_security_implies_ecdlp_recovery` (and an
     exact recognizer compiles into a `100%`-exact `BoolCircuit 513 256` ECDLP solver).

3. **Section 3 — Feasible Interpolation Unprovability (Krajíček 1997 / Razborov 1995):**
   * Formalizes split-formula feasible interpolation (`HasFeasibleInterpolation`) and instantiates
     it directly onto `CuttingPlanesFloor.krajicek_resolution_monotone_interpolation` (Resolution →
     `MonotoneCircuit`, bound `2 * π.size`) and `CuttingPlanesFloor.cp_monotone_real_interpolation`
     (Cutting Planes → `MonotoneRealCircuit`, bound `(nx + 1) * π.size`).
   * Proves **Krajíček's General (Non-Monotone) Boolean Feasible Interpolation for Resolution**
     (`krajicek_resolution_bool_interpolation`, Resolution → `Cslib` `BoolCircuit nx 1` of size
     `≤ 4 * π.size`).
   * Proves `feasible_interpolation_rules_out_short_proofs` (for any disjoint pair inseparable by
     circuits of size `≤ B`, every refutation satisfies `B < bound nx π.size` and `B / c < π.size`),
     instantiating it on Razborov's Clique–Coloring pair (`cliqueColoring_unprovability_via_interpolation`)
     AND Bitcoin's `secp256k1` Goldreich–Levin hard-core disjoint-image pair
     (`secp256k1_owf_disjoint_pair_unprovability`, `secp256k1_owf_disjoint_pair_resolution_lower`).

4. **Section 4 — Cook–Reckhow Optimality & `NP = coNP` Proof-System Collapse:**
   * Formalizes `PropositionalProofSystem`, `PSimulates` (preorder: reflexive & transitive),
     `IsOptimalProofSystem`, and circuit-verifiable Cook–Reckhow proof systems (`CRProofSystem`,
     `IsPolyBoundedCR`, `InCircuitNP`).
   * Proves `cook_reckhow_theorem`: a polynomially-bounded `Cslib`-verifiable proof system for a
     language `L` (e.g., `UNSAT`) exists if and only if `L` admits polynomially-sized `Cslib`
     witnesses (`InCircuitNP L`).
   * Instantiates the propositional hierarchy (`Resolution`, `CuttingPlanes`, `Res(k)`, `Frege`,
     `Extended Frege`) and proves the unconditional strict separation
     `ef_strictly_pSimulates_res : PSimulates resProofSystem efProofSystem ∧ ¬ PSimulates efProofSystem resProofSystem`
     directly from `ResKAndFregeFloor` and `EFCookDagSeparation`.
-/

@[expose] public section

namespace RhoFloor.RazborovPichUnprovabilityFloor

open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.NaturalProofs
open RhoFloor.RangeAvoidance
open RhoFloor.RandomSelfRedCircuit
open RhoFloor.GoldreichLevin
open RhoFloor.HardnessRandomnessFloor
open RhoFloor.MetaComplexityOWFFloor
open RhoFloor.ResolutionProofFloor
open RhoFloor.CuttingPlanesFloor
open RhoFloor.ResKAndFregeFloor
open RhoFloor.EFCookDagSeparation
open RhoFloor.MonotoneCircuitFloor
open scoped BigOperators

/-! ## Section 1 — Truth-Table Circuit-Size Encodings & Proof-of-Circuit-Lower-Bound Soundness -/

/-- Propositional / logical statement asserting that `f : (Fin n → Bool) → Bool` cannot be computed
by any `Cslib` De Morgan `BoolCircuit n 1` of size at most `s`. -/
def CircuitLowerBoundStmt (n s : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ C : BoolCircuit n 1, C.size ≤ s → ∃ x : Fin n → Bool, evalBool C x 0 ≠ f x

/-- Finite truth-table circuit-lower-bound predicate: the unpacked truth table `tt : Fin (2 ^ n) → Bool`
requires `Cslib` `BoolCircuit n 1` size strictly greater than `s`. -/
def IsHardTruthTable (n s : ℕ) (tt : Fin (2 ^ n) → Bool) : Prop :=
  CircuitLowerBoundStmt n s (unpackTruthTable tt)

theorem unpackTruthTable_packTruthTable {n : ℕ} (f : TruthTable n) :
    unpackTruthTable (packTruthTable f) = f := by
  funext x
  unfold unpackTruthTable packTruthTable
  change f (finPowEquivBits n ((finPowEquivBits n).symm x)) = f x
  rw [(finPowEquivBits n).apply_symm_apply x]

theorem packTruthTable_unpackTruthTable {n : ℕ} (tt : Fin (2 ^ n) → Bool) :
    packTruthTable (unpackTruthTable tt) = tt := by
  funext i
  unfold packTruthTable unpackTruthTable
  change tt ((finPowEquivBits n).symm (finPowEquivBits n i)) = tt i
  rw [(finPowEquivBits n).symm_apply_apply i]

theorem circuitLowerBoundStmt_iff_not_computableInSize {n s : ℕ} (f : TruthTable n) :
    CircuitLowerBoundStmt n s f ↔ ¬ NaturalProofs.ComputableInSize s f := by
  unfold CircuitLowerBoundStmt NaturalProofs.ComputableInSize
  constructor
  · rintro h ⟨C, hsz, hev⟩
    obtain ⟨x, hx⟩ := h C hsz
    exact hx (hev x)
  · intro h C hsz
    by_contra hall
    push Not at hall
    exact h ⟨C, hsz, hall⟩

theorem circuitLowerBoundStmt_iff_size_gt {n s : ℕ} (f : TruthTable n) :
    CircuitLowerBoundStmt n s f ↔
      ∀ C : BoolCircuit n 1, (∀ x : Fin n → Bool, evalBool C x 0 = f x) → s < C.size := by
  rw [circuitLowerBoundStmt_iff_not_computableInSize]
  unfold NaturalProofs.ComputableInSize
  constructor
  · intro h C hev
    by_contra hle
    exact h ⟨C, Nat.le_of_not_lt hle, hev⟩
  · rintro h ⟨C, hsz, hev⟩
    exact Nat.not_lt.mpr hsz (h C hev)

theorem isHardTruthTable_packTruthTable_iff {n s : ℕ} (f : TruthTable n) :
    IsHardTruthTable n s (packTruthTable f) ↔ CircuitLowerBoundStmt n s f := by
  unfold IsHardTruthTable
  rw [unpackTruthTable_packTruthTable]

theorem generatesString_iff_eval_unpack {n : ℕ} (C : BoolCircuit n 1) (tt : Fin (2 ^ n) → Bool) :
    GeneratesString n C tt ↔
      ∀ x : Fin n → Bool, evalBool C x 0 = unpackTruthTable tt x := by
  constructor
  · intro h x
    have hi := h ⟨decodeNat x, decodeNat_lt_two_pow x⟩
    have heq : encodeNat n (⟨decodeNat x, decodeNat_lt_two_pow x⟩ : Fin (2 ^ n)).val = x :=
      (finPowEquivBits n).apply_symm_apply x
    simpa only [heq, unpackTruthTable] using hi
  · intro h i
    have hx := h (encodeNat n i.val)
    have hidx : (⟨decodeNat (encodeNat n i.val), decodeNat_lt_two_pow (encodeNat n i.val)⟩ :
        Fin (2 ^ n)) = i := Fin.ext (decodeNat_encodeNat n i.val i.isLt)
    simpa only [unpackTruthTable, hidx] using hx

/-- Exact equivalence between `IsHardTruthTable n s tt` and bit-indexed circuit Kolmogorov
complexity `circuitKAt n (le_refl _) tt > s` from `MetaComplexityOWFFloor`. -/
theorem isHardTruthTable_iff_circuitKAt_gt {n s : ℕ} (tt : Fin (2 ^ n) → Bool) :
    IsHardTruthTable n s tt ↔ s < circuitKAt n (le_refl (2 ^ n)) tt := by
  rw [IsHardTruthTable, circuitLowerBoundStmt_iff_not_computableInSize, ← not_le,
    circuitKAt_le_iff]
  apply not_congr
  unfold NaturalProofs.ComputableInSize
  constructor
  · rintro ⟨C, hsz, hev⟩
    exact ⟨C, hsz, (generatesString_iff_eval_unpack C tt).mpr hev⟩
  · rintro ⟨C, hsz, hgen⟩
    exact ⟨C, hsz, (generatesString_iff_eval_unpack C tt).mp hgen⟩

/-! ### Explicit Propositional CNF Encoding `circuitEvalCNF` of `IsHardTruthTable n s tt` -/

/-- Structured propositional variables encoding a size-`s` `Cslib` `BoolCircuit n 1` and its wire
evaluation trace on all `2 ^ n` inputs:
* `op` gate-type indicators `(g, op)`
* `left` / `right` incoming wire selectors `(g, u)`
* `out` output wire selector `w`
* `val` wire evaluation bits `(x, w)` for each truth-table row `x : Fin (2 ^ n)` -/
abbrev CircuitCNFVar (n s : ℕ) : Type :=
  (Fin s × Boolean.Op) ⊕
  ((Fin s × Fin (n + s)) ⊕
   ((Fin s × Fin (n + s)) ⊕
    (Fin (n + s) ⊕ (Fin (2 ^ n) × Fin (n + s)))))

/-- Total number of propositional variables in `circuitEvalCNF n s tt`. -/
def circuitCNFVars (n s : ℕ) : ℕ := Fintype.card (CircuitCNFVar n s)

noncomputable def circuitCNFVarEquiv (n s : ℕ) :
    CircuitCNFVar n s ≃ Fin (circuitCNFVars n s) :=
  Fintype.equivFin (CircuitCNFVar n s)

noncomputable def opV {n s : ℕ} (g : Fin s) (op : Boolean.Op) : Fin (circuitCNFVars n s) :=
  circuitCNFVarEquiv n s (.inl (g, op))

noncomputable def leftV {n s : ℕ} (g : Fin s) (u : Fin (n + s)) : Fin (circuitCNFVars n s) :=
  circuitCNFVarEquiv n s (.inr (.inl (g, u)))

noncomputable def rightV {n s : ℕ} (g : Fin s) (v : Fin (n + s)) : Fin (circuitCNFVars n s) :=
  circuitCNFVarEquiv n s (.inr (.inr (.inl (g, v))))

noncomputable def outV {n s : ℕ} (w : Fin (n + s)) : Fin (circuitCNFVars n s) :=
  circuitCNFVarEquiv n s (.inr (.inr (.inr (.inl w))))

noncomputable def valV {n s : ℕ} (x : Fin (2 ^ n)) (w : Fin (n + s)) :
    Fin (circuitCNFVars n s) :=
  circuitCNFVarEquiv n s (.inr (.inr (.inr (.inr (x, w)))))

def gateWire {n s : ℕ} (g : Fin s) : Fin (n + s) := ⟨n + g.val, by omega⟩

private def wireToFin {n g s : ℕ} (hg : g ≤ s) : Wire n g → Fin (n + s)
  | .input i => ⟨i.val, by omega⟩
  | .gate j => ⟨n + j.val, by omega⟩

private def finToWire {n g s : ℕ} (u : Fin (n + s)) (hu : u.val < n + g) : Wire n g :=
  if h : u.val < n then .input ⟨u.val, h⟩
  else .gate ⟨u.val - n, by omega⟩

private theorem wireToFin_finToWire {n g s : ℕ} (hg : g ≤ s) (u : Fin (n + s))
    (hu : u.val < n + g) :
    wireToFin hg (finToWire u hu) = u := by
  unfold finToWire
  split_ifs with h
  · ext; rfl
  · ext; simp only [wireToFin]; omega

private theorem wireToFin_val_lt {n g s : ℕ} (hg : g ≤ s) (w : Wire n g) :
    (wireToFin hg w).val < n + g := by
  cases w with
  | input i => simp only [wireToFin]; omega
  | gate j => simp only [wireToFin]; omega

private theorem wireToFin_castSucc {n g s : ℕ} (hg : g + 1 ≤ s) (w : Wire n g) :
    wireToFin hg w.castSucc = wireToFin (by omega : g ≤ s) w := by
  cases w <;> rfl

private def pairWires {n g : ℕ} (u v : Wire n g) : Fin 2 → Wire n g :=
  fun i => if i.val = 0 then u else v

private theorem trace_gate_last {n g : ℕ} (P : Program Boolean.signature n g)
    (L : Line Boolean.signature n g) (x : Fin n → Bool) :
    (P.gate L).trace Boolean.interpretation x (.gate (Fin.last g)) =
      Boolean.interpretation L.op fun i => P.trace Boolean.interpretation x (L.wires i) := by
  simp [Program.trace, Program.eval_gate_last, Line.eval, Function.comp_def]

noncomputable def opExistsClause (n s : ℕ) (g : Fin s) : Clause (circuitCNFVars n s) :=
  Finset.univ.image fun op : Boolean.Op => (opV (n := n) (s := s) g op, true)

noncomputable def leftExistsClause (n s : ℕ) (g : Fin s) (op : Boolean.Op) :
    Clause (circuitCNFVars n s) :=
  insert (opV (n := n) (s := s) g op, false)
    ((Finset.univ.filter fun u : Fin (n + s) => u.val < n + g.val).image
      fun u => (leftV (n := n) (s := s) g u, true))

noncomputable def rightExistsClause (n s : ℕ) (g : Fin s) (op : Boolean.Op) :
    Clause (circuitCNFVars n s) :=
  insert (opV (n := n) (s := s) g op, false)
    ((Finset.univ.filter fun v : Fin (n + s) => v.val < n + g.val).image
      fun v => (rightV (n := n) (s := s) g v, true))

noncomputable def outExistsClause (n s : ℕ) : Clause (circuitCNFVars n s) :=
  Finset.univ.image fun w : Fin (n + s) => (outV (n := n) (s := s) w, true)

noncomputable def inputValClause (n s : ℕ) (x : Fin (2 ^ n)) (i : Fin n) :
    Clause (circuitCNFVars n s) :=
  {(valV (n := n) (s := s) x ⟨i.val, by omega⟩, encodeNat n x.val i)}

noncomputable def constGateClause (n s : ℕ) (g : Fin s) (b : Bool) (x : Fin (2 ^ n)) :
    Clause (circuitCNFVars n s) :=
  {(opV (n := n) (s := s) g (.const b), false), (valV (n := n) (s := s) x (gateWire g), b)}

noncomputable def notGateClause (n s : ℕ) (g : Fin s) (u : Fin (n + s))
    (x : Fin (2 ^ n)) (b : Bool) : Clause (circuitCNFVars n s) :=
  {(opV (n := n) (s := s) g .not, false), (leftV (n := n) (s := s) g u, false),
   (valV (n := n) (s := s) x u, !b), (valV (n := n) (s := s) x (gateWire g), !b)}

noncomputable def andGateClause (n s : ℕ) (g : Fin s) (u v : Fin (n + s))
    (x : Fin (2 ^ n)) (b₁ b₂ : Bool) : Clause (circuitCNFVars n s) :=
  {(opV (n := n) (s := s) g .and, false), (leftV (n := n) (s := s) g u, false),
   (rightV (n := n) (s := s) g v, false), (valV (n := n) (s := s) x u, !b₁),
   (valV (n := n) (s := s) x v, !b₂), (valV (n := n) (s := s) x (gateWire g), b₁ && b₂)}

noncomputable def orGateClause (n s : ℕ) (g : Fin s) (u v : Fin (n + s))
    (x : Fin (2 ^ n)) (b₁ b₂ : Bool) : Clause (circuitCNFVars n s) :=
  {(opV (n := n) (s := s) g .or, false), (leftV (n := n) (s := s) g u, false),
   (rightV (n := n) (s := s) g v, false), (valV (n := n) (s := s) x u, !b₁),
   (valV (n := n) (s := s) x v, !b₂), (valV (n := n) (s := s) x (gateWire g), b₁ || b₂)}

noncomputable def outAgreeClause (n s : ℕ) (tt : Fin (2 ^ n) → Bool)
    (x : Fin (2 ^ n)) (w : Fin (n + s)) : Clause (circuitCNFVars n s) :=
  {(outV (n := n) (s := s) w, false), (valV (n := n) (s := s) x w, tt x)}

/-- **Explicit Propositional CNF Encoding `circuitEvalCNF n s tt` (Razborov–Krajíček–Pich `tt(f, s)`):**
satisfiable if and only if there exists a `Cslib` De Morgan `BoolCircuit n 1` of size `≤ s`
computing `unpackTruthTable tt` (hence unsatisfiable iff `IsHardTruthTable n s tt`). -/
noncomputable def circuitEvalCNF (n s : ℕ) (tt : Fin (2 ^ n) → Bool) :
    CNF (circuitCNFVars n s) :=
  (Finset.univ.image fun g : Fin s => opExistsClause n s g) ∪
  (Finset.univ.image fun p : Fin s × Fin 3 =>
    match p.2.val with
    | 0 => leftExistsClause n s p.1 .not
    | 1 => leftExistsClause n s p.1 .and
    | _ => leftExistsClause n s p.1 .or) ∪
  (Finset.univ.image fun p : Fin s × Bool =>
    rightExistsClause n s p.1 (if p.2 then .and else .or)) ∪
  {outExistsClause n s} ∪
  (Finset.univ.image fun p : Fin (2 ^ n) × Fin n => inputValClause n s p.1 p.2) ∪
  (Finset.univ.image fun p : Fin s × Bool × Fin (2 ^ n) =>
    constGateClause n s p.1 p.2.1 p.2.2) ∪
  (Finset.univ.image fun p : Fin s × Fin (n + s) × Fin (2 ^ n) × Bool =>
    notGateClause n s p.1 p.2.1 p.2.2.1 p.2.2.2) ∪
  (Finset.univ.image fun p : Fin s × Fin (n + s) × Fin (n + s) × Fin (2 ^ n) × Bool × Bool =>
    andGateClause n s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∪
  (Finset.univ.image fun p : Fin s × Fin (n + s) × Fin (n + s) × Fin (2 ^ n) × Bool × Bool =>
    orGateClause n s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∪
  (Finset.univ.image fun p : Fin (2 ^ n) × Fin (n + s) =>
    outAgreeClause n s tt p.1 p.2)

private theorem pad_boolProgram {n g s : ℕ} (hgs : g ≤ s)
    (P : Program Boolean.signature n g) (w : Wire n g) :
    ∃ (P' : Program Boolean.signature n s) (w' : Wire n s),
      ∀ x : Fin n → Bool,
        P'.trace Boolean.interpretation x w' = P.trace Boolean.interpretation x w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgs
  clear hgs
  induction k with
  | zero => exact ⟨P, w, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨Q, u, hu⟩ := ih
    refine ⟨Q.gate ⟨.const false, Fin.elim0⟩, u.castSucc, fun x => ?_⟩
    rw [Program.trace_gate_castSucc, hu x]

private def programGateLine {n : ℕ} :
    ∀ {g : ℕ}, Program Boolean.signature n g → (j : Fin g) → Line Boolean.signature n j.val
  | 0, .empty, j => Fin.elim0 j
  | _ + 1, .gate p line, j =>
    Fin.lastCases line (fun k => programGateLine p k) j

private def wireCast {n a b : ℕ} (h : a ≤ b) : Wire n a → Wire n b
  | .input i => .input i
  | .gate j => .gate ⟨j.val, lt_of_lt_of_le j.isLt h⟩

private def evalLineAt {n g : ℕ} (P : Program Boolean.signature n g) (x : Fin n → Bool)
    {k : ℕ} (hk : k ≤ g) (L : Line Boolean.signature n k) : Bool :=
  Boolean.interpretation L.op fun i => P.trace Boolean.interpretation x (wireCast hk (L.wires i))

private theorem program_trace_at_gate {n g : ℕ} (P : Program Boolean.signature n g)
    (x : Fin n → Bool) (j : Fin g) :
    P.trace Boolean.interpretation x (.gate j) =
      evalLineAt P x (Nat.le_of_lt j.isLt) (programGateLine P j) := by
  induction P with
  | empty => exact Fin.elim0 j
  | @gate r p line ih =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have hline : programGateLine (p.gate line) (Fin.last r) = line :=
        Fin.lastCases_last
      rw [hline, trace_gate_last]
      unfold evalLineAt
      congr 1
      funext i
      have hcast : ∀ (u : Wire n r),
          (p.gate line).trace Boolean.interpretation x
            (wireCast (Nat.le_of_lt (Fin.last r).isLt) u) =
          p.trace Boolean.interpretation x u := by
        intro u
        cases u with
        | input a => rfl
        | gate a =>
          change (p.gate line).trace Boolean.interpretation x (Wire.gate a).castSucc = _
          exact Program.trace_gate_castSucc p line Boolean.interpretation x (.gate a)
      exact (hcast (line.wires i)).symm
    · have hline : programGateLine (p.gate line) k.castSucc = programGateLine p k :=
        Fin.lastCases_castSucc k
      rw [hline]
      change (p.gate line).trace Boolean.interpretation x (Wire.gate k).castSucc = _
      rw [Program.trace_gate_castSucc, ih k]
      unfold evalLineAt
      congr 1
      funext i
      have hcast : ∀ (u : Wire n k.val),
          (p.gate line).trace Boolean.interpretation x
            (wireCast (Nat.le_of_lt k.castSucc.isLt) u) =
          p.trace Boolean.interpretation x (wireCast (Nat.le_of_lt k.isLt) u) := by
        intro u
        cases u with
        | input a => rfl
        | gate a =>
          change (p.gate line).trace Boolean.interpretation x
            (Wire.gate ⟨a.val, lt_trans a.isLt k.isLt⟩).castSucc = _
          exact Program.trace_gate_castSucc p line Boolean.interpretation x
            (.gate ⟨a.val, lt_trans a.isLt k.isLt⟩)
      exact (hcast ((programGateLine p k).wires i)).symm

private theorem circuitEvalCNF_sat_implies_small {n s : ℕ} {tt : Fin (2 ^ n) → Bool}
    {a : Fin (circuitCNFVars n s) → Bool} (ha : evalCNF a (circuitEvalCNF n s tt)) :
    ¬ IsHardTruthTable n s tt := by
  have hmem : ∀ C, C ∈ circuitEvalCNF n s tt → evalClause a C := ha
  have hop : ∀ g : Fin s, ∃ op : Boolean.Op, a (opV g op) = true := by
    intro g
    have hc : opExistsClause n s g ∈ circuitEvalCNF n s tt := by
      unfold circuitEvalCNF
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Finset.mem_image_of_mem _ (Finset.mem_univ g))))))))))
    obtain ⟨l, hl, hev⟩ := hmem _ hc
    obtain ⟨op, _, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨op, hev⟩
  have hleft : ∀ (g : Fin s) (op : Boolean.Op),
      (op = .not ∨ op = .and ∨ op = .or) → a (opV g op) = true →
      ∃ u : Fin (n + s), u.val < n + g.val ∧ a (leftV g u) = true := by
    intro g op hopk htrue
    have hc : leftExistsClause n s g op ∈ circuitEvalCNF n s tt := by
      unfold circuitEvalCNF
      simp only [Finset.mem_union]
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))))))
      rcases hopk with rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨(g, ⟨0, by decide⟩), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨(g, ⟨1, by decide⟩), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨(g, ⟨2, by decide⟩), Finset.mem_univ _, rfl⟩
    obtain ⟨l, hl, hev⟩ := hmem _ hc
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · simp [evalLit, htrue] at hev
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl'
      exact ⟨u, (Finset.mem_filter.mp hu).2, hev⟩
  have hright : ∀ (g : Fin s) (op : Boolean.Op),
      (op = .and ∨ op = .or) → a (opV g op) = true →
      ∃ v : Fin (n + s), v.val < n + g.val ∧ a (rightV g v) = true := by
    intro g op hopk htrue
    have hc : rightExistsClause n s g op ∈ circuitEvalCNF n s tt := by
      unfold circuitEvalCNF
      simp only [Finset.mem_union]
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))))
      rcases hopk with rfl | rfl
      · exact Finset.mem_image.mpr ⟨(g, true), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨(g, false), Finset.mem_univ _, rfl⟩
    obtain ⟨l, hl, hev⟩ := hmem _ hc
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · simp [evalLit, htrue] at hev
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl'
      exact ⟨v, (Finset.mem_filter.mp hv).2, hev⟩
  have hinp : ∀ (x : Fin (2 ^ n)) (i : Fin n),
      a (valV x ⟨i.val, by omega⟩) = encodeNat n x.val i := by
    intro x i
    have hc : inputValClause n s x i ∈ circuitEvalCNF n s tt := by
      unfold circuitEvalCNF
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, rfl⟩))))))
    obtain ⟨l, hl, hev⟩ := hmem _ hc
    rcases Finset.mem_singleton.mp hl with rfl
    exact hev
  have hconst : ∀ (g : Fin s) (b : Bool) (x : Fin (2 ^ n)),
      a (opV g (.const b)) = true → a (valV x (gateWire g)) = b := by
    intro g b x htrue
    have hc : constGateClause n s g b x ∈ circuitEvalCNF n s tt := by
      unfold circuitEvalCNF
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (Finset.mem_image.mpr ⟨(g, b, x), Finset.mem_univ _, rfl⟩)))))
    obtain ⟨l, hl, hev⟩ := hmem _ hc
    simp only [constGateClause, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · simp [evalLit, htrue] at hev
    · exact hev
  have hnot : ∀ (g : Fin s) (u : Fin (n + s)) (x : Fin (2 ^ n)),
      a (opV g .not) = true → a (leftV g u) = true →
      a (valV x (gateWire g)) = !(a (valV x u)) := by
    intro g u x h1 h2
    have hc : notGateClause n s g u x (a (valV x u)) ∈ circuitEvalCNF n s tt := by
      unfold circuitEvalCNF
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr
        (Finset.mem_image.mpr ⟨(g, u, x, a (valV x u)), Finset.mem_univ _, rfl⟩))))
    obtain ⟨l, hl, hev⟩ := hmem _ hc
    simp only [notGateClause, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · simp [evalLit, h1] at hev
    · simp [evalLit, h2] at hev
    · simp [evalLit] at hev
    · exact hev
  have hand : ∀ (g : Fin s) (u v : Fin (n + s)) (x : Fin (2 ^ n)),
      a (opV g .and) = true → a (leftV g u) = true → a (rightV g v) = true →
      a (valV x (gateWire g)) = (a (valV x u) && a (valV x v)) := by
    intro g u v x h1 h2 h3
    have hc : andGateClause n s g u v x (a (valV x u)) (a (valV x v)) ∈ circuitEvalCNF n s tt := by
      unfold circuitEvalCNF
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr
        (Finset.mem_image.mpr ⟨(g, u, v, x, a (valV x u), a (valV x v)), Finset.mem_univ _, rfl⟩)))
    obtain ⟨l, hl, hev⟩ := hmem _ hc
    simp only [andGateClause, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [evalLit, h1] at hev
    · simp [evalLit, h2] at hev
    · simp [evalLit, h3] at hev
    · simp [evalLit] at hev
    · simp [evalLit] at hev
    · exact hev
  have hor : ∀ (g : Fin s) (u v : Fin (n + s)) (x : Fin (2 ^ n)),
      a (opV g .or) = true → a (leftV g u) = true → a (rightV g v) = true →
      a (valV x (gateWire g)) = (a (valV x u) || a (valV x v)) := by
    intro g u v x h1 h2 h3
    have hc : orGateClause n s g u v x (a (valV x u)) (a (valV x v)) ∈ circuitEvalCNF n s tt := by
      unfold circuitEvalCNF
      simp only [Finset.mem_union]
      exact Or.inl (Or.inr
        (Finset.mem_image.mpr ⟨(g, u, v, x, a (valV x u), a (valV x v)), Finset.mem_univ _, rfl⟩))
    obtain ⟨l, hl, hev⟩ := hmem _ hc
    simp only [orGateClause, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [evalLit, h1] at hev
    · simp [evalLit, h2] at hev
    · simp [evalLit, h3] at hev
    · simp [evalLit] at hev
    · simp [evalLit] at hev
    · exact hev
  have hbuild : ∀ (m : ℕ) (hm : m ≤ s),
      ∃ P : Program Boolean.signature n m,
        ∀ (x : Fin (2 ^ n)) (w : Wire n m),
          P.trace Boolean.interpretation (encodeNat n x.val) w =
            a (valV x (wireToFin hm w)) := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨.empty, fun x w => ?_⟩
      cases w with
      | input i => exact (hinp x i).symm
      | gate j => exact Fin.elim0 j
    | succ m ih =>
      intro hm
      obtain ⟨P, hP⟩ := ih (by omega)
      let g : Fin s := ⟨m, hm⟩
      obtain ⟨op, hop_true⟩ := hop g
      cases op with
      | const b =>
        refine ⟨P.gate ⟨.const b, Fin.elim0⟩, fun x w => ?_⟩
        induction w using Wire.lastCases with
        | castSucc w' =>
          rw [Program.trace_gate_castSucc, wireToFin_castSucc hm w', hP x w']
        | last =>
          rw [trace_gate_last]
          exact (hconst g b x hop_true).symm
      | not =>
        obtain ⟨u, hu_lt, hu_true⟩ := hleft g .not (Or.inl rfl) hop_true
        let wu : Wire n m := finToWire u hu_lt
        refine ⟨P.gate ⟨.not, fun _ => wu⟩, fun x w => ?_⟩
        induction w using Wire.lastCases with
        | castSucc w' =>
          rw [Program.trace_gate_castSucc, wireToFin_castSucc hm w', hP x w']
        | last =>
          rw [trace_gate_last]
          change (!(P.trace Boolean.interpretation (encodeNat n x.val) wu)) = a (valV x (gateWire g))
          rw [hP x wu, wireToFin_finToWire (by omega) u hu_lt]
          exact (hnot g u x hop_true hu_true).symm
      | and =>
        obtain ⟨u, hu_lt, hu_true⟩ := hleft g .and (Or.inr (Or.inl rfl)) hop_true
        obtain ⟨v, hv_lt, hv_true⟩ := hright g .and (Or.inl rfl) hop_true
        let wu : Wire n m := finToWire u hu_lt
        let wv : Wire n m := finToWire v hv_lt
        refine ⟨P.gate ⟨.and, pairWires wu wv⟩, fun x w => ?_⟩
        induction w using Wire.lastCases with
        | castSucc w' =>
          rw [Program.trace_gate_castSucc, wireToFin_castSucc hm w', hP x w']
        | last =>
          rw [trace_gate_last]
          change (P.trace Boolean.interpretation (encodeNat n x.val) wu &&
            P.trace Boolean.interpretation (encodeNat n x.val) wv) = a (valV x (gateWire g))
          rw [hP x wu, hP x wv, wireToFin_finToWire (by omega) u hu_lt,
            wireToFin_finToWire (by omega) v hv_lt]
          exact (hand g u v x hop_true hu_true hv_true).symm
      | or =>
        obtain ⟨u, hu_lt, hu_true⟩ := hleft g .or (Or.inr (Or.inr rfl)) hop_true
        obtain ⟨v, hv_lt, hv_true⟩ := hright g .or (Or.inr rfl) hop_true
        let wu : Wire n m := finToWire u hu_lt
        let wv : Wire n m := finToWire v hv_lt
        refine ⟨P.gate ⟨.or, pairWires wu wv⟩, fun x w => ?_⟩
        induction w using Wire.lastCases with
        | castSucc w' =>
          rw [Program.trace_gate_castSucc, wireToFin_castSucc hm w', hP x w']
        | last =>
          rw [trace_gate_last]
          change (P.trace Boolean.interpretation (encodeNat n x.val) wu ||
            P.trace Boolean.interpretation (encodeNat n x.val) wv) = a (valV x (gateWire g))
          rw [hP x wu, hP x wv, wireToFin_finToWire (by omega) u hu_lt,
            wireToFin_finToWire (by omega) v hv_lt]
          exact (hor g u v x hop_true hu_true hv_true).symm
  obtain ⟨P, hP⟩ := hbuild s (le_refl s)
  have hout : ∃ wOut : Fin (n + s), a (outV wOut) = true := by
    have hc : outExistsClause n s ∈ circuitEvalCNF n s tt := by
      unfold circuitEvalCNF
      simp only [Finset.mem_union, Finset.mem_singleton]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr trivial))))))
    obtain ⟨l, hl, hev⟩ := hmem _ hc
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨w, hev⟩
  obtain ⟨wOut, hwOut⟩ := hout
  let C : BoolCircuit n 1 := ⟨P, fun _ => finToWire wOut wOut.isLt⟩
  rw [isHardTruthTable_iff_circuitKAt_gt, not_lt, circuitKAt_le_iff]
  refine ⟨C, le_refl s, fun x => ?_⟩
  change P.trace Boolean.interpretation (encodeNat n x.val) (finToWire wOut wOut.isLt) = tt x
  rw [hP x (finToWire wOut wOut.isLt), wireToFin_finToWire (le_refl s) wOut wOut.isLt]
  have hc : outAgreeClause n s tt x wOut ∈ circuitEvalCNF n s tt := by
    unfold circuitEvalCNF
    simp only [Finset.mem_union]
    exact Or.inr (Finset.mem_image.mpr ⟨(x, wOut), Finset.mem_univ _, rfl⟩)
  obtain ⟨l, hl, hev⟩ := hmem _ hc
  simp only [outAgreeClause, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · simp [evalLit, hwOut] at hev
  · exact hev

private theorem bool_eq_not_of_ne {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> first | rfl | exact (h rfl).elim

private theorem mem_pair_left {α : Type*} [DecidableEq α] (a b : α) : a ∈ ({a, b} : Finset α) :=
  Finset.mem_insert_self _ _

private theorem mem_pair_right {α : Type*} [DecidableEq α] (a b : α) : b ∈ ({a, b} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private theorem mem_quad_0 {α : Type*} [DecidableEq α] (a b c d : α) :
    a ∈ ({a, b, c, d} : Finset α) := Finset.mem_insert_self _ _
private theorem mem_quad_1 {α : Type*} [DecidableEq α] (a b c d : α) :
    b ∈ ({a, b, c, d} : Finset α) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
private theorem mem_quad_2 {α : Type*} [DecidableEq α] (a b c d : α) :
    c ∈ ({a, b, c, d} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
private theorem mem_quad_3 {α : Type*} [DecidableEq α] (a b c d : α) :
    d ∈ ({a, b, c, d} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

private theorem mem_hex_0 {α : Type*} [DecidableEq α] (a b c d e f : α) :
    a ∈ ({a, b, c, d, e, f} : Finset α) := Finset.mem_insert_self _ _
private theorem mem_hex_1 {α : Type*} [DecidableEq α] (a b c d e f : α) :
    b ∈ ({a, b, c, d, e, f} : Finset α) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
private theorem mem_hex_2 {α : Type*} [DecidableEq α] (a b c d e f : α) :
    c ∈ ({a, b, c, d, e, f} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
private theorem mem_hex_3 {α : Type*} [DecidableEq α] (a b c d e f : α) :
    d ∈ ({a, b, c, d, e, f} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
private theorem mem_hex_4 {α : Type*} [DecidableEq α] (a b c d e f : α) :
    e ∈ ({a, b, c, d, e, f} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
private theorem mem_hex_5 {α : Type*} [DecidableEq α] (a b c d e f : α) :
    f ∈ ({a, b, c, d, e, f} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))

private theorem small_implies_circuitEvalCNF_sat {n s : ℕ} {tt : Fin (2 ^ n) → Bool}
    (h : ¬ IsHardTruthTable n s tt) :
    ∃ a : Fin (circuitCNFVars n s) → Bool, evalCNF a (circuitEvalCNF n s tt) := by
  rw [isHardTruthTable_iff_circuitKAt_gt, not_lt, circuitKAt_le_iff] at h
  obtain ⟨C, hC_sz, hC_gen⟩ := h
  obtain ⟨P, wOut, hP_eq⟩ := pad_boolProgram hC_sz C.program (C.outputs 0)
  let lineOf (g : Fin s) : Line Boolean.signature n g.val := programGateLine P g
  let wOutFin : Fin (n + s) := wireToFin (le_refl s) wOut
  let aVar : CircuitCNFVar n s → Bool
    | .inl (g, op) => decide ((lineOf g).op = op)
    | .inr (.inl (g, u)) =>
        match lineOf g with
        | ⟨.const _, _⟩ => false
        | ⟨.not, ws⟩ => decide (wireToFin (Nat.le_of_lt g.isLt) (ws 0) = u)
        | ⟨.and, ws⟩ => decide (wireToFin (Nat.le_of_lt g.isLt) (ws 0) = u)
        | ⟨.or, ws⟩ => decide (wireToFin (Nat.le_of_lt g.isLt) (ws 0) = u)
    | .inr (.inr (.inl (g, v))) =>
        match lineOf g with
        | ⟨.const _, _⟩ => false
        | ⟨.not, _⟩ => false
        | ⟨.and, ws⟩ => decide (wireToFin (Nat.le_of_lt g.isLt) (ws 1) = v)
        | ⟨.or, ws⟩ => decide (wireToFin (Nat.le_of_lt g.isLt) (ws 1) = v)
    | .inr (.inr (.inr (.inl w))) => decide (w = wOutFin)
    | .inr (.inr (.inr (.inr (x, w)))) =>
        P.trace Boolean.interpretation (encodeNat n x.val) (finToWire w w.isLt)
  let a : Fin (circuitCNFVars n s) → Bool := fun idx => aVar ((circuitCNFVarEquiv n s).symm idx)
  have ha_op (g : Fin s) (op : Boolean.Op) : a (opV g op) = decide ((lineOf g).op = op) := by
    simp only [a, opV, Equiv.symm_apply_apply, aVar]
  have ha_left (g : Fin s) (u : Fin (n + s)) : a (leftV g u) = aVar (.inr (.inl (g, u))) := by
    simp only [a, leftV, Equiv.symm_apply_apply]
  have ha_right (g : Fin s) (v : Fin (n + s)) :
      a (rightV g v) = aVar (.inr (.inr (.inl (g, v)))) := by
    simp only [a, rightV, Equiv.symm_apply_apply]
  have ha_out (w : Fin (n + s)) : a (outV w) = decide (w = wOutFin) := by
    simp only [a, outV, Equiv.symm_apply_apply, aVar]
  have ha_val (x : Fin (2 ^ n)) (w : Fin (n + s)) :
      a (valV x w) = P.trace Boolean.interpretation (encodeNat n x.val) (finToWire w w.isLt) := by
    simp only [a, valV, Equiv.symm_apply_apply, aVar]
  have hcast_eq : ∀ {g : Fin s} (u : Wire n g.val),
      finToWire (wireToFin (Nat.le_of_lt g.isLt) u) (wireToFin (Nat.le_of_lt g.isLt) u).isLt =
        wireCast (Nat.le_of_lt g.isLt) u := by
    intro g u
    cases u with
    | input i => simp only [finToWire, wireToFin, wireCast, i.isLt, ↓reduceDIte]
    | gate j =>
      have hnot : ¬ (n + j.val < n) := by omega
      simp only [finToWire, wireToFin, wireCast, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hgate_fin (g : Fin s) :
      finToWire (n := n) (g := s) (s := s) (gateWire (n := n) g) (gateWire (n := n) g).isLt =
        .gate g := by
    have hnot : ¬ (n + g.val < n) := by omega
    simp only [finToWire, gateWire, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  refine ⟨a, fun C hC => ?_⟩
  unfold circuitEvalCNF at hC
  simp only [Finset.mem_union, Finset.mem_singleton] at hC
  rcases hC with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10)
  · obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp h1
    exact ⟨(opV g (lineOf g).op, true),
      Finset.mem_image_of_mem _ (Finset.mem_univ _),
      by simp only [evalLit, ha_op, decide_true]⟩
  · obtain ⟨⟨g, idx⟩, _, rfl⟩ := Finset.mem_image.mp h2
    have handle (op : Boolean.Op) (hneed : ∀ w, lineOf g = ⟨op, w⟩ →
        ∃ u : Fin (n + s), u.val < n + g.val ∧ a (leftV g u) = true) :
        evalClause a (leftExistsClause n s g op) := by
      by_cases he : (lineOf g).op = op
      · cases hlg : lineOf g with
        | mk op' ws =>
          simp only [hlg] at he
          subst he
          obtain ⟨u, hu_lt, hu_tr⟩ := hneed ws hlg
          exact ⟨(leftV g u, true),
            Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lt⟩, rfl⟩), hu_tr⟩
      · exact ⟨(opV g op, false), Finset.mem_insert_self _ _,
          by simp only [evalLit, ha_op, decide_eq_false_iff_not]; exact he⟩
    fin_cases idx
    · exact handle .not fun ws hlg =>
        ⟨wireToFin (Nat.le_of_lt g.isLt) (ws 0), wireToFin_val_lt _ _, by
          rw [ha_left]; simp only [aVar, hlg, decide_true]⟩
    · exact handle .and fun ws hlg =>
        ⟨wireToFin (Nat.le_of_lt g.isLt) (ws 0), wireToFin_val_lt _ _, by
          rw [ha_left]; simp only [aVar, hlg, decide_true]⟩
    · exact handle .or fun ws hlg =>
        ⟨wireToFin (Nat.le_of_lt g.isLt) (ws 0), wireToFin_val_lt _ _, by
          rw [ha_left]; simp only [aVar, hlg, decide_true]⟩
  · obtain ⟨⟨g, fl⟩, _, rfl⟩ := Finset.mem_image.mp h3
    cases fl with
    | true =>
      by_cases he : (lineOf g).op = .and
      · cases hlg : lineOf g with
        | mk op' ws =>
          simp only [hlg] at he; subst he
          refine ⟨(rightV g (wireToFin (Nat.le_of_lt g.isLt) (ws 1)), true),
            Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, wireToFin_val_lt _ _⟩, rfl⟩), ?_⟩
          rw [evalLit, ha_right]; simp only [aVar, hlg, decide_true]
      · exact ⟨(opV g .and, false), Finset.mem_insert_self _ _,
          by simp only [evalLit, ha_op, decide_eq_false_iff_not]; exact he⟩
    | false =>
      by_cases he : (lineOf g).op = .or
      · cases hlg : lineOf g with
        | mk op' ws =>
          simp only [hlg] at he; subst he
          refine ⟨(rightV g (wireToFin (Nat.le_of_lt g.isLt) (ws 1)), true),
            Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, wireToFin_val_lt _ _⟩, rfl⟩), ?_⟩
          rw [evalLit, ha_right]; simp only [aVar, hlg, decide_true]
      · exact ⟨(opV g .or, false), Finset.mem_insert_self _ _,
          by simp only [evalLit, ha_op, decide_eq_false_iff_not]; exact he⟩
  · subst h4
    exact ⟨(outV wOutFin, true), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      by simp only [evalLit, ha_out, decide_true]⟩
  · obtain ⟨⟨x, i⟩, _, rfl⟩ := Finset.mem_image.mp h5
    refine ⟨(valV x ⟨i.val, by omega⟩, encodeNat n x.val i), Finset.mem_singleton_self _, ?_⟩
    rw [evalLit, ha_val]
    have hfi : finToWire (n := n) (g := s) (s := s) ⟨i.val, by omega⟩ (by omega) = .input i := by
      simp only [finToWire, i.isLt, ↓reduceDIte]
    rw [hfi, Program.trace_input]
  · obtain ⟨⟨g, b, x⟩, _, rfl⟩ := Finset.mem_image.mp h6
    by_cases he : (lineOf g).op = .const b
    · refine ⟨(valV x (gateWire g), b), mem_pair_right _ _, ?_⟩
      rw [evalLit, ha_val, hgate_fin g, program_trace_at_gate P (encodeNat n x.val) g]
      change evalLineAt P (encodeNat n x.val) (Nat.le_of_lt g.isLt) (lineOf g) = b
      cases hlg : lineOf g with
      | mk op' ws =>
        simp only [hlg] at he; subst he; rfl
    · exact ⟨(opV g (.const b), false), mem_pair_left _ _,
        by simp only [evalLit, ha_op, decide_eq_false_iff_not]; exact he⟩
  · obtain ⟨⟨g, u, x, b⟩, _, rfl⟩ := Finset.mem_image.mp h7
    by_cases he : (lineOf g).op = .not
    · cases hlg : lineOf g with
      | mk op' ws =>
        simp only [hlg] at he; subst he
        by_cases hu : wireToFin (Nat.le_of_lt g.isLt) (ws 0) = u
        · subst hu
          by_cases hb : a (valV x (wireToFin (Nat.le_of_lt g.isLt) (ws 0))) = b
          · refine ⟨(valV x (gateWire g), !b), mem_quad_3 _ _ _ _, ?_⟩
            rw [evalLit, ha_val, hgate_fin g, program_trace_at_gate P (encodeNat n x.val) g]
            change evalLineAt P (encodeNat n x.val) (Nat.le_of_lt g.isLt) (lineOf g) = !b
            rw [hlg]
            change (!(P.trace Boolean.interpretation (encodeNat n x.val)
              (wireCast (Nat.le_of_lt g.isLt) (ws 0)))) = !b
            rw [← hcast_eq (ws 0), ← ha_val, hb]
          · exact ⟨(valV x (wireToFin (Nat.le_of_lt g.isLt) (ws 0)), !b), mem_quad_2 _ _ _ _,
              bool_eq_not_of_ne hb⟩
        · exact ⟨(leftV g u, false), mem_quad_1 _ _ _ _,
            by rw [evalLit, ha_left]; simp only [aVar, hlg, decide_eq_false_iff_not]; exact hu⟩
    · exact ⟨(opV g .not, false), mem_quad_0 _ _ _ _,
        by simp only [evalLit, ha_op, decide_eq_false_iff_not]; exact he⟩
  · obtain ⟨⟨g, u, v, x, b₁, b₂⟩, _, rfl⟩ := Finset.mem_image.mp h8
    by_cases he : (lineOf g).op = .and
    · cases hlg : lineOf g with
      | mk op' ws =>
        simp only [hlg] at he; subst he
        by_cases hu : wireToFin (Nat.le_of_lt g.isLt) (ws 0) = u
        · subst hu
          by_cases hv : wireToFin (Nat.le_of_lt g.isLt) (ws 1) = v
          · subst hv
            by_cases hb1 : a (valV x (wireToFin (Nat.le_of_lt g.isLt) (ws 0))) = b₁
            · by_cases hb2 : a (valV x (wireToFin (Nat.le_of_lt g.isLt) (ws 1))) = b₂
              · refine ⟨(valV x (gateWire g), b₁ && b₂), mem_hex_5 _ _ _ _ _ _, ?_⟩
                rw [evalLit, ha_val, hgate_fin g, program_trace_at_gate P (encodeNat n x.val) g]
                change evalLineAt P (encodeNat n x.val) (Nat.le_of_lt g.isLt) (lineOf g) = (b₁ && b₂)
                rw [hlg]
                change (P.trace Boolean.interpretation (encodeNat n x.val)
                    (wireCast (Nat.le_of_lt g.isLt) (ws 0)) &&
                  P.trace Boolean.interpretation (encodeNat n x.val)
                    (wireCast (Nat.le_of_lt g.isLt) (ws 1))) = (b₁ && b₂)
                rw [← hcast_eq (ws 0), ← hcast_eq (ws 1), ← ha_val, ← ha_val, hb1, hb2]
              · exact ⟨(valV x (wireToFin (Nat.le_of_lt g.isLt) (ws 1)), !b₂), mem_hex_4 _ _ _ _ _ _,
                  bool_eq_not_of_ne hb2⟩
            · exact ⟨(valV x (wireToFin (Nat.le_of_lt g.isLt) (ws 0)), !b₁), mem_hex_3 _ _ _ _ _ _,
                bool_eq_not_of_ne hb1⟩
          · exact ⟨(rightV g v, false), mem_hex_2 _ _ _ _ _ _,
              by rw [evalLit, ha_right]; simp only [aVar, hlg, decide_eq_false_iff_not]; exact hv⟩
        · exact ⟨(leftV g u, false), mem_hex_1 _ _ _ _ _ _,
            by rw [evalLit, ha_left]; simp only [aVar, hlg, decide_eq_false_iff_not]; exact hu⟩
    · exact ⟨(opV g .and, false), mem_hex_0 _ _ _ _ _ _,
        by simp only [evalLit, ha_op, decide_eq_false_iff_not]; exact he⟩
  · obtain ⟨⟨g, u, v, x, b₁, b₂⟩, _, rfl⟩ := Finset.mem_image.mp h9
    by_cases he : (lineOf g).op = .or
    · cases hlg : lineOf g with
      | mk op' ws =>
        simp only [hlg] at he; subst he
        by_cases hu : wireToFin (Nat.le_of_lt g.isLt) (ws 0) = u
        · subst hu
          by_cases hv : wireToFin (Nat.le_of_lt g.isLt) (ws 1) = v
          · subst hv
            by_cases hb1 : a (valV x (wireToFin (Nat.le_of_lt g.isLt) (ws 0))) = b₁
            · by_cases hb2 : a (valV x (wireToFin (Nat.le_of_lt g.isLt) (ws 1))) = b₂
              · refine ⟨(valV x (gateWire g), b₁ || b₂), mem_hex_5 _ _ _ _ _ _, ?_⟩
                rw [evalLit, ha_val, hgate_fin g, program_trace_at_gate P (encodeNat n x.val) g]
                change evalLineAt P (encodeNat n x.val) (Nat.le_of_lt g.isLt) (lineOf g) = (b₁ || b₂)
                rw [hlg]
                change (P.trace Boolean.interpretation (encodeNat n x.val)
                    (wireCast (Nat.le_of_lt g.isLt) (ws 0)) ||
                  P.trace Boolean.interpretation (encodeNat n x.val)
                    (wireCast (Nat.le_of_lt g.isLt) (ws 1))) = (b₁ || b₂)
                rw [← hcast_eq (ws 0), ← hcast_eq (ws 1), ← ha_val, ← ha_val, hb1, hb2]
              · exact ⟨(valV x (wireToFin (Nat.le_of_lt g.isLt) (ws 1)), !b₂), mem_hex_4 _ _ _ _ _ _,
                  bool_eq_not_of_ne hb2⟩
            · exact ⟨(valV x (wireToFin (Nat.le_of_lt g.isLt) (ws 0)), !b₁), mem_hex_3 _ _ _ _ _ _,
                bool_eq_not_of_ne hb1⟩
          · exact ⟨(rightV g v, false), mem_hex_2 _ _ _ _ _ _,
              by rw [evalLit, ha_right]; simp only [aVar, hlg, decide_eq_false_iff_not]; exact hv⟩
        · exact ⟨(leftV g u, false), mem_hex_1 _ _ _ _ _ _,
            by rw [evalLit, ha_left]; simp only [aVar, hlg, decide_eq_false_iff_not]; exact hu⟩
    · exact ⟨(opV g .or, false), mem_hex_0 _ _ _ _ _ _,
        by simp only [evalLit, ha_op, decide_eq_false_iff_not]; exact he⟩
  · obtain ⟨⟨x, w⟩, _, rfl⟩ := Finset.mem_image.mp h10
    by_cases hw : w = wOutFin
    · subst hw
      refine ⟨(valV x wOutFin, tt x), mem_pair_right _ _, ?_⟩
      rw [evalLit, ha_val]
      have hwf : finToWire wOutFin wOutFin.isLt = wOut := by
        cases wOut with
        | input i => simp only [wOutFin, finToWire, wireToFin, i.isLt, ↓reduceDIte]
        | gate j =>
          have hnot : ¬ (n + j.val < n) := by omega
          simp only [wOutFin, finToWire, wireToFin, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [hwf, hP_eq (encodeNat n x.val)]
      exact hC_gen x
    · exact ⟨(outV w, false), mem_pair_left _ _,
        by simp only [evalLit, ha_out, decide_eq_false_iff_not]; exact hw⟩

/-- **Exact Soundness and Completeness of `circuitEvalCNF`:**
`circuitEvalCNF n s tt` is unsatisfiable if and only if `IsHardTruthTable n s tt`. -/
theorem circuitEvalCNF_unsat_iff (n s : ℕ) (tt : Fin (2 ^ n) → Bool) :
    Unsat (circuitEvalCNF n s tt) ↔ IsHardTruthTable n s tt := by
  constructor
  · intro hunsat
    by_contra hnot
    obtain ⟨a, ha⟩ := small_implies_circuitEvalCNF_sat hnot
    exact hunsat a ha
  · intro hhard a ha
    exact circuitEvalCNF_sat_implies_small ha hhard

/-! ### Abstract Truth-Table Circuit-Size Refutation Systems & Concrete Instantiations -/

/-- An abstract proof system certifying `IsHardTruthTable n s tt` (circuit lower bounds `> s` on
`n`-variable truth tables). -/
structure CircuitLBProofSystem (n s : ℕ) where
  Proof : (Fin (2 ^ n) → Bool) → Type
  size : ∀ {tt : Fin (2 ^ n) → Bool}, Proof tt → ℕ
  sound : ∀ {tt : Fin (2 ^ n) → Bool}, Proof tt → IsHardTruthTable n s tt

/-- Sound and complete **Resolution** proof system for `IsHardTruthTable n s` via `circuitEvalCNF`. -/
noncomputable def resolutionCircuitLBSystem (n s : ℕ) : CircuitLBProofSystem n s where
  Proof tt := ResProof (circuitEvalCNF n s tt)
  size π := π.size
  sound π := (circuitEvalCNF_unsat_iff n s _).mp (resProof_sound π)

theorem resolutionCircuitLBSystem_complete (n s : ℕ) (tt : Fin (2 ^ n) → Bool)
    (h : IsHardTruthTable n s tt) :
    Nonempty ((resolutionCircuitLBSystem n s).Proof tt) := by
  obtain ⟨t⟩ := resolution_complete ((circuitEvalCNF_unsat_iff n s tt).mpr h)
  exact ⟨treeToDAG t⟩

/-- Sound and complete **Cutting Planes** proof system for `IsHardTruthTable n s` via `circuitEvalCNF`. -/
noncomputable def cpCircuitLBSystem (n s : ℕ) : CircuitLBProofSystem n s where
  Proof tt := CPProof (cnfToIneqs (circuitEvalCNF n s tt))
  size π := π.size
  sound π := (circuitEvalCNF_unsat_iff n s _).mp fun a ha =>
    cpProof_sound π a (satisfies_cnfToIneqs_iff.mpr ha)

theorem cpCircuitLBSystem_complete (n s : ℕ) (tt : Fin (2 ^ n) → Bool)
    (h : IsHardTruthTable n s tt) :
    Nonempty ((cpCircuitLBSystem n s).Proof tt) := by
  obtain ⟨p⟩ := resolutionCircuitLBSystem_complete n s tt h
  obtain ⟨q, _⟩ := resProof_to_cpProof p
  exact ⟨q⟩

/-- Sound and complete **Frege** proof system for `IsHardTruthTable n s` via `circuitEvalCNF`. -/
noncomputable def fregeCircuitLBSystem (n s : ℕ) : CircuitLBProofSystem n s where
  Proof tt := FregeProof (cnfForm (circuitEvalCNF n s tt))
  size π := π.size
  sound π := (circuitEvalCNF_unsat_iff n s _).mp fun a ha =>
    fregeProof_sound π a (fun _ ⟨C, hC, hEq⟩ => hEq ▸ (eval_clauseForm a C).mpr (ha C hC))

theorem fregeCircuitLBSystem_complete (n s : ℕ) (tt : Fin (2 ^ n) → Bool)
    (h : IsHardTruthTable n s tt) :
    Nonempty ((fregeCircuitLBSystem n s).Proof tt) := by
  obtain ⟨p⟩ := resolutionCircuitLBSystem_complete n s tt h
  obtain ⟨q, _⟩ := resProof_to_fregeProof p
  exact ⟨q⟩

/-- Sound and complete **Extended Frege** proof system for `IsHardTruthTable n s` via `circuitEvalCNF`. -/
noncomputable def efCircuitLBSystem (n s : ℕ) : CircuitLBProofSystem n s where
  Proof tt := EFProof (cnfForm (circuitEvalCNF n s tt))
  size π := π.size
  sound π := (circuitEvalCNF_unsat_iff n s _).mp fun a ha =>
    efProof_sound π a (fun _ ⟨C, hC, hEq⟩ => hEq ▸ (eval_clauseForm a C).mpr (ha C hC))

theorem efCircuitLBSystem_complete (n s : ℕ) (tt : Fin (2 ^ n) → Bool)
    (h : IsHardTruthTable n s tt) :
    Nonempty ((efCircuitLBSystem n s).Proof tt) := by
  obtain ⟨p⟩ := fregeCircuitLBSystem_complete n s tt h
  obtain ⟨q, _⟩ := fregeProof_to_efProof p
  exact ⟨q⟩

/-! ### Symbolic-vs-Case-Check Verification Separation -/

/-- Set of inputs queried by an adaptive deterministic `OracleTree` when run against oracle `O`. -/
def oracleQueriedSet {QIn QOut Out : Type} [DecidableEq QIn] (O : QIn → QOut) :
    ∀ {q : ℕ}, OracleTree QIn QOut Out q → Finset QIn
  | 0, .done _ => ∅
  | _ + 1, .query arg next => insert arg (oracleQueriedSet O (next (O arg)))

theorem card_oracleQueriedSet_le {QIn QOut Out : Type} [DecidableEq QIn] (O : QIn → QOut) :
    ∀ {q : ℕ} (T : OracleTree QIn QOut Out q), (oracleQueriedSet O T).card ≤ q
  | 0, .done _ => le_refl 0
  | _ + 1, .query arg next =>
    le_trans (Finset.card_insert_le arg _)
      (Nat.add_le_add_right (card_oracleQueriedSet_le O (next (O arg))) 1)

theorem oracleTree_eval_congr_on_queried {QIn QOut Out : Type} [DecidableEq QIn]
    {O₁ O₂ : QIn → QOut} :
    ∀ {q : ℕ} (T : OracleTree QIn QOut Out q),
      (∀ x ∈ oracleQueriedSet O₁ T, O₁ x = O₂ x) →
      T.eval O₁ = T.eval O₂
  | 0, .done _, _ => rfl
  | _ + 1, .query arg next, h => by
    have harg : O₁ arg = O₂ arg := h arg (Finset.mem_insert_self _ _)
    simp only [OracleTree.eval, ← harg]
    exact oracleTree_eval_congr_on_queried (next (O₁ arg)) fun x hx =>
      h x (Finset.mem_insert_of_mem hx)

/-- **Black-Box Verification Query Floor (`oracle_verify_exact_requires_two_pow_queries`):**
Any adaptive deterministic oracle tree `T` making `q` queries to an `n`-bit function `f` that
accepts `f` and rejects every function `g ≠ f` must query ALL `2 ^ n` inputs (`2 ^ n ≤ q`). -/
theorem oracle_verify_exact_requires_two_pow_queries {n q : ℕ} {Out : Type}
    (T : OracleTree (Fin n → Bool) Bool Out q) (f : (Fin n → Bool) → Bool)
    (hdist : ∀ g : (Fin n → Bool) → Bool, T.eval g = T.eval f → g = f) :
    2 ^ n ≤ q := by
  by_contra hlt
  have hcard : (oracleQueriedSet f T).card < Fintype.card (Fin n → Bool) := by
    have hdom : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    have hle := card_oracleQueriedSet_le f T
    omega
  have hne : oracleQueriedSet f T ≠ Finset.univ := fun heq => by
    rw [heq, Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin n → Bool, x₀ ∉ oracleQueriedSet f T := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_of_forall hall)
  let g : (Fin n → Bool) → Bool := fun x => if x = x₀ then !f x₀ else f x
  have heq_eval : T.eval g = T.eval f :=
    (oracleTree_eval_congr_on_queried T fun x hx => by
      have hne_x : x ≠ x₀ := fun h => hx₀ (h ▸ hx)
      simp [g, hne_x]).symm
  have hgf := hdist g heq_eval
  have hbad := congrFun hgf x₀
  simp [g] at hbad

/-- A Boolean function supported on a finite set `Q` of at most `q` inputs is computed by a `Cslib`
`BoolCircuit n 1` of size at most `q * (2 * n + 2) + 1` (disjunction of at most `q` minterms). -/
theorem exists_sparse_minterm_circuit {n q : ℕ} (Q : Finset (Fin n → Bool)) (hQ : Q.card ≤ q)
    (f : (Fin n → Bool) → Bool) (hsupp : ∀ x : Fin n → Bool, f x = true → x ∈ Q) :
    ∃ C : BoolCircuit n 1, C.size ≤ q * (2 * n + 2) + 1 ∧
      ∀ x : Fin n → Bool, evalBool C x 0 = f x := by
  classical
  let rows := Q.filter fun v => f v = true
  have hsyn := Synthesis.exists_mem rows (fun v x => decide (x = v))
    (fun _ => 2 * n + 1) (fun v _ => Boolean.synthesis_minterm id v)
  have he : (fun x : Fin n → Bool => decide (∃ v ∈ rows, decide (x = v) = true)) = f := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, rows, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hfv⟩, rfl⟩
      exact hfv
    · intro hfx
      exact ⟨x, ⟨hsupp x hfx, hfx⟩, rfl⟩
  rw [he] at hsyn
  have hcard : rows.card ≤ q := le_trans (Finset.card_filter_le _ _) hQ
  have hsyn' : Synthesis Boolean.interpretation (inputs n) {f} (q * (2 * n + 2) + 1) :=
    hsyn.mono Set.Subset.rfl Set.Subset.rfl (by
      simp only [Finset.sum_const, smul_eq_mul]
      have hmul : rows.card * (2 * n + 1 + 1) ≤ q * (2 * n + 2) :=
        Nat.mul_le_mul hcard (by omega)
      omega)
  obtain ⟨C, hcomp, hsz⟩ := hsyn'.exists_circuit
  exact ⟨C, hsz, fun x => congrFun (hcomp x) 0⟩

/-- **Black-Box Circuit-LB Certification Query Floor (`oracle_certify_circuit_lb_requires_many_queries`):**
Any sound adaptive `q`-query black-box certifier for `CircuitLowerBoundStmt n s` that accepts at
least one truth table `f` MUST satisfy **`s < q * (2 * n + 2) + 1`** (otherwise the `≤ q` queried
points extend to a sparse minterm circuit of size `≤ s` that fools the certifier!). -/
theorem oracle_certify_circuit_lb_requires_many_queries {n s q : ℕ}
    (T : OracleTree (Fin n → Bool) Bool Bool q)
    (hsound : ∀ f : TruthTable n, T.eval f = true → CircuitLowerBoundStmt n s f)
    (f : TruthTable n) (hf : T.eval f = true) :
    s < q * (2 * n + 2) + 1 := by
  let Q := oracleQueriedSet f T
  let g : TruthTable n := fun x => if x ∈ Q then f x else false
  have hg_eval : T.eval g = true := by
    rw [← hf]
    exact (oracleTree_eval_congr_on_queried T fun x hx => by simp [g, Q, hx]).symm
  have hg_hard : CircuitLowerBoundStmt n s g := hsound g hg_eval
  obtain ⟨C, hC_sz, hC_ev⟩ := exists_sparse_minterm_circuit Q (card_oracleQueriedSet_le f T) g
    (fun x hx => by
      by_contra hnot
      simp [g, hnot] at hx)
  have hgt := (circuitLowerBoundStmt_iff_size_gt g).mp hg_hard C hC_ev
  omega

/-- **Symbolic-vs-Case-Check Verification Separation on Bitcoin's `secp256k1`:**
Contrasts three symbolic `rhofloor` theorems against black-box truth-table inspection:
1. `scalarMulGCircuit` (`size ≤ scalarMulGBudget < 2 ^ 40`) is **symbolically verified across all
   `2 ^ 256` keys** simultaneously (`RandomSelfRedCircuit.scalarMulGCircuit_eval`), whereas any
   black-box query verifier for any single output bit of `scalarMulGCircuit` requires **`2 ^ 256 ≤ q`**
   queries!
2. `ForsterSignRankFloor.secp256k1_split_innerProd_maj_ltf_gt_2pow119` symbolically proves a
   **`2 ^ 119 < s`** lower bound for depth-2 `MAJ_s ∘ LTF` circuits on Bitcoin's split-key inner product.
3. `Depth5ArithFloor.InhomDepth5Circuit.secp256k1_ecdlp_exact` symbolically proves a
   **`2 ^ 126 < C.totalSize`** lower bound for inhomogeneous depth-5 arithmetic circuits computing
   `secp256k1` ECDLP. -/
theorem symbolic_vs_bruteforce_secp256k1_separation :
    (scalarMulGCircuit.size ≤ scalarMulGBudget ∧
     ∀ bits : Fin 256 → Bool,
       evalBool scalarMulGCircuit bits = encodeSecpPoint ((decodeNat bits : ZMod Secp256k1.n) • Secp256k1.gen)) ∧
    (∀ (j : Fin 513) (q : ℕ) (T : OracleTree (Fin 256 → Bool) Bool Bool q),
      (∀ g : (Fin 256 → Bool) → Bool,
        T.eval g = T.eval (fun bits => evalBool scalarMulGCircuit bits j) →
        g = fun bits => evalBool scalarMulGCircuit bits j) →
      2 ^ 256 ≤ q) ∧
    (∀ (s : ℕ) (C : ForsterSignRankFloor.MajOfLTF s CommunicationFloor.ShortKeys CommunicationFloor.ShortKeys),
      (∀ P Q, C.eval P Q = ForsterSignRankFloor.secpSplitInnerProd P Q) → 2 ^ 119 < s) ∧
    (∀ C : Depth5ArithFloor.InhomDepth5Circuit (ZMod Secp256k1.p) (Fin 2),
      (∀ k, 1 ≤ k → k < Secp256k1.n → AlgebraicFloor.PolyMatchesAt C.eval k) →
      2 ^ 126 < C.totalSize) := by
  refine ⟨⟨scalarMulGCircuit_size_le, scalarMulGCircuit_eval⟩, ?_, ?_, ?_⟩
  · intro j q T hdist
    exact oracle_verify_exact_requires_two_pow_queries T
      (fun bits => evalBool scalarMulGCircuit bits j) hdist
  · intro s C hC
    exact ForsterSignRankFloor.secp256k1_split_innerProd_maj_ltf_gt_2pow119 C hC
  · intro C hC
    exact (Depth5ArithFloor.InhomDepth5Circuit.secp256k1_ecdlp_exact C hC).2.2


/-! ## Section 2 — Razborov (1995) & Krajíček–Pich PRG-vs-Proof-Complexity Unprovability -/

/-- Truth table `f : TruthTable n` has a `PS`-proof of `IsHardTruthTable n s (packTruthTable f)` of
size at most `p`. -/
def HasShortLBProof {n s : ℕ} (PS : CircuitLBProofSystem n s) (p : ℕ) (f : TruthTable n) : Prop :=
  ∃ π : PS.Proof (packTruthTable f), PS.size π ≤ p

/-- Packed-vector variant of `HasShortLBProof`. -/
def HasShortLBProofTT {n s : ℕ} (PS : CircuitLBProofSystem n s) (p : ℕ)
    (tt : Fin (2 ^ n) → Bool) : Prop :=
  ∃ π : PS.Proof tt, PS.size π ≤ p

/-- **Automatic Usefulness of Short Lower-Bound Proofs:**
By soundness of `PS`, no function computable by a size-`s` circuit has a `PS`-proof (of any size). -/
theorem hasShortLBProof_isUseful {n s : ℕ} (PS : CircuitLBProofSystem n s) (p : ℕ) :
    NaturalProofs.IsUseful (HasShortLBProof PS p) s := by
  rintro f hcomp ⟨π, _⟩
  have hhard : CircuitLowerBoundStmt n s f :=
    (isHardTruthTable_packTruthTable_iff f).mp (PS.sound π)
  exact (circuitLowerBoundStmt_iff_not_computableInSize f).mp hhard hcomp

/-- **Razborov's Proof-Naturality Property:**
`PS` is `(p, pNum, pDen, S)`-proof-natural if `HasShortLBProof PS p` holds on at least a `pNum / pDen`
fraction of all `2^(2^n)` truth tables AND is decided by a size-`≤ S` `Cslib` `BoolCircuit (2^n) 1`. -/
def IsProofNatural {n s : ℕ} (PS : CircuitLBProofSystem n s) (p pNum pDen S : ℕ) : Prop :=
  NaturalProofs.IsLarge (HasShortLBProof PS p) pNum pDen ∧
  NaturalProofs.IsConstructive (HasShortLBProof PS p) S

/-- **One-Sided Constructive Short-Proof Recognizer / Finder-Checker:**
Generalizes `IsProofNatural`: a `Cslib` circuit `D : BoolCircuit (2^n) 1` of size `≤ S` that only
accepts truth tables possessing a size-`≤ p` `PS`-proof (e.g., `f ↦ check(f, find(f))`), and accepts
at least a `pNum / pDen` fraction of all `2^(2^n)` truth tables. -/
def HasShortProofRecognizer {n s : ℕ} (PS : CircuitLBProofSystem n s)
    (p pNum pDen S : ℕ) (D : BoolCircuit (2 ^ n) 1) : Prop :=
  D.size ≤ S ∧
  (∀ tt : Fin (2 ^ n) → Bool, evalBool D tt 0 = true → HasShortLBProofTT PS p tt) ∧
  pNum * Fintype.card (Fin (2 ^ n) → Bool) ≤
    pDen * (Finset.univ.filter fun tt : Fin (2 ^ n) → Bool => evalBool D tt 0 = true).card

/-- Every proof-natural system yields a Razborov–Rudich natural property (`NaturalProofs.IsNaturalProperty`). -/
theorem short_lb_proofs_yield_natural_property {n s p pNum pDen S : ℕ}
    (PS : CircuitLBProofSystem n s) (hNat : IsProofNatural PS p pNum pDen S) :
    NaturalProofs.IsNaturalProperty (HasShortLBProof PS p) pNum pDen S s :=
  ⟨hNat.1, hNat.2, hasShortLBProof_isUseful PS p⟩

/-- Even a one-sided sound short-proof recognizer `D` induces a Razborov–Rudich natural property. -/
theorem short_proof_recognizer_yields_natural_property {n s p pNum pDen S : ℕ}
    (PS : CircuitLBProofSystem n s) (D : BoolCircuit (2 ^ n) 1)
    (hRec : HasShortProofRecognizer PS p pNum pDen S D) :
    NaturalProofs.IsNaturalProperty
      (fun f : TruthTable n => evalBool D (packTruthTable f) 0 = true) pNum pDen S s := by
  classical
  rcases hRec with ⟨hDsz, hDsound, hDlarge⟩
  let e : TruthTable n ≃ (Fin (2 ^ n) → Bool) :=
    { toFun := packTruthTable
      invFun := unpackTruthTable
      left_inv := unpackTruthTable_packTruthTable
      right_inv := packTruthTable_unpackTruthTable }
  have hcard_dom : Fintype.card (TruthTable n) = Fintype.card (Fin (2 ^ n) → Bool) :=
    Fintype.card_congr e
  refine ⟨?_, ⟨D, hDsz, fun _ => Iff.rfl⟩, ?_⟩
  · unfold NaturalProofs.IsLarge
    rw [hcard_dom]
    convert hDlarge using 2
    refine Finset.card_bij (fun f _ => packTruthTable f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact hf
    · intro f₁ _ f₂ _ hEq
      exact e.injective hEq
    · intro tt htt
      refine ⟨unpackTruthTable tt, ?_, packTruthTable_unpackTruthTable tt⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htt ⊢
      simpa only [packTruthTable_unpackTruthTable] using htt
  · intro f hcomp hacc
    obtain ⟨π, _⟩ := hDsound (packTruthTable f) hacc
    have hhard : CircuitLowerBoundStmt n s f :=
      (isHardTruthTable_packTruthTable_iff f).mp (PS.sound π)
    exact (circuitLowerBoundStmt_iff_not_computableInSize f).mp hhard hcomp

/-- **Razborov (1995) / Krajíček–Pich Natural-Proofs Unprovability Barrier (`prg_refutes_short_natural_lb_proofs`):**
1. Any sound proof system `PS` for `IsHardTruthTable n s` that is `(p, pNum, pDen, S)`-proof-natural
   (or admits a size-`≤ S` sound short-proof recognizer covering `≥ pNum / pDen` truth tables)
   **breaks EVERY size-`s` PRF family `F : Fin K → TruthTable n`** with advantage `≥ pNum / pDen`
   (wired directly through `NaturalProofs.razborov_rudich_natural_proofs_barrier`).
2. Contrapositively, if a `(S, pNum / pDen)`-secure size-`s` PRF family exists, then NO sound
   proof system for `IsHardTruthTable n s` can be `(p, pNum, pDen, S)`-proof-natural (wired
   directly through `NaturalProofs.no_natural_proof_of_prf`). -/
theorem prg_refutes_short_natural_lb_proofs {n K p pNum pDen S s : ℕ}
    (F : Fin K → TruthTable n) (hF_small : ∀ k : Fin K, NaturalProofs.ComputableInSize s (F k)) :
    (∀ (PS : CircuitLBProofSystem n s), IsProofNatural PS p pNum pDen S →
      ∃ D : BoolCircuit (2 ^ n) 1,
        D.size ≤ S ∧
        prfAcceptCount D F = 0 ∧
        pNum * Fintype.card (TruthTable n) ≤ pDen * randAcceptCount D ∧
        BreaksPRF D F pNum pDen) ∧
    (IsSecurePRF F S pNum pDen →
      ¬ ∃ PS : CircuitLBProofSystem n s, IsProofNatural PS p pNum pDen S) := by
  constructor
  · intro PS hNat
    exact razborov_rudich_natural_proofs_barrier (HasShortLBProof PS p)
      (short_lb_proofs_yield_natural_property PS hNat) F hF_small
  · intro hSec ⟨PS, hNat⟩
    exact no_natural_proof_of_prf F hF_small hSec
      ⟨HasShortLBProof PS p, short_lb_proofs_yield_natural_property PS hNat⟩

/-! ### Direct PRG Range-Avoidance Obstruction (`razborov_prg_unprovability_theorem`) -/

/-- Abstract proof system certifying `RangeAvoidance.AvoidsRange G y` (that `y : Fin m → Bool` lies
outside the range of generator circuit `G : BoolCircuit k m`). -/
structure PRGAvoidProofSystem {k m : ℕ} (G : BoolCircuit k m) where
  Proof : (Fin m → Bool) → Type
  size : ∀ {y : Fin m → Bool}, Proof y → ℕ
  sound : ∀ {y : Fin m → Bool}, Proof y → AvoidsRange G y

/-- Any sound `CircuitLBProofSystem n s` canonically induces a `PRGAvoidProofSystem G` for EVERY
generator `G : BoolCircuit k (2 ^ n)` whose outputs have circuit complexity `≤ s`. -/
def CircuitLBProofSystem.toPRGAvoid {n s k : ℕ} (PS : CircuitLBProofSystem n s)
    (G : BoolCircuit k (2 ^ n))
    (hG : ∀ seed : Fin k → Bool, IsCircuitCompressibleAt n (le_refl (2 ^ n)) s (evalBool G seed)) :
    PRGAvoidProofSystem G where
  Proof tt := PS.Proof tt
  size π := PS.size π
  sound {tt} π seed hEq := by
    have hgt : s < circuitKAt n (le_refl (2 ^ n)) tt :=
      (isHardTruthTable_iff_circuitKAt_gt tt).mp (PS.sound π)
    have hle : circuitKAt n (le_refl (2 ^ n)) tt ≤ s := hEq ▸ hG seed
    omega

/-- **Razborov (1995) Direct PRG Range-Avoidance Obstruction (`razborov_prg_unprovability_theorem`):**
For ANY `Cslib` generator `G : (Fin k → Bool) → (Fin (2 ^ n) → Bool)` whose outputs are computable
by size-`s_G` circuits (in particular: **every** bit-indexed `Cslib` PRG `E : BoolCircuit (k + n) 1`
with `s_G = E.size + k` via `MetaComplexityOWFFloor.bitPRG_output_compressible`, and every
`s_G`-compressible multi-output `BoolCircuit k (2 ^ n)`):
1. **Unprovability on Every PRG Output:** whenever `s_G ≤ s`, NO sound proof system
   `PS : CircuitLBProofSystem n s` can prove `IsHardTruthTable n s (G seed)` for ANY seed `seed`.
2. **Distinguisher Extraction:** for ANY size-`≤ S` circuit `D : BoolCircuit (2 ^ n) 1` soundly
   recognizing short `PS`-proofs on at least a `δ` fraction of uniform truth tables
   (`δ ≤ 𝔼 tt, indicator (evalBool D tt 0)`), `D` distinguishes `G(U_k)` from `U_{2^n}` with
   advantage **`δ ≤ distAdv G (fun tt => evalBool D tt 0)`**! -/
theorem razborov_prg_unprovability_theorem {n k s_G s : ℕ} (hs : s_G ≤ s)
    (G : (Fin k → Bool) → (Fin (2 ^ n) → Bool))
    (hG : ∀ seed : Fin k → Bool, IsCircuitCompressibleAt n (le_refl (2 ^ n)) s_G (G seed))
    (PS : CircuitLBProofSystem n s) :
    (∀ seed : Fin k → Bool, ¬ IsHardTruthTable n s (G seed) ∧ IsEmpty (PS.Proof (G seed))) ∧
    (∀ (p : ℕ) (D : BoolCircuit (2 ^ n) 1) (δ : ℝ),
      (∀ tt : Fin (2 ^ n) → Bool, evalBool D tt 0 = true → HasShortLBProofTT PS p tt) →
      δ ≤ (𝔼 tt : Fin (2 ^ n) → Bool, indicator (evalBool D tt 0)) →
      δ ≤ distAdv G (fun tt => evalBool D tt 0)) := by
  have hno : ∀ seed : Fin k → Bool, ¬ IsHardTruthTable n s (G seed) := by
    intro seed hhard
    have hgt : s < circuitKAt n (le_refl (2 ^ n)) (G seed) :=
      (isHardTruthTable_iff_circuitKAt_gt (G seed)).mp hhard
    have hle : circuitKAt n (le_refl (2 ^ n)) (G seed) ≤ s_G := hG seed
    omega
  refine ⟨fun seed => ⟨hno seed, ⟨fun π => hno seed (PS.sound π)⟩⟩, ?_⟩
  intro p D δ hDsound hδ
  have hGzero : (𝔼 seed : Fin k → Bool, indicator (evalBool D (G seed) 0)) = 0 := by
    have hz : ∀ seed : Fin k → Bool, indicator (evalBool D (G seed) 0) = 0 := by
      intro seed
      cases hD : evalBool D (G seed) 0 with
      | false => rfl
      | true =>
        obtain ⟨π, _⟩ := hDsound (G seed) hD
        exact (hno seed (PS.sound π)).elim
    simp_rw [hz]
    exact Fintype.expect_const (0 : ℝ)
  unfold distAdv
  rw [hGzero, zero_sub, abs_neg]
  have hnn : 0 ≤ (𝔼 tt : Fin (2 ^ n) → Bool, indicator (evalBool D tt 0)) :=
    Finset.expect_nonneg fun tt _ => by cases evalBool D tt 0 <;> norm_num [indicator]
  rw [abs_of_nonneg hnn]
  exact hδ

/-- **Unconditional Bit-Indexed `Cslib` PRG Specialization (`razborov_bitPRG_unprovability`):**
Directly wires `MetaComplexityOWFFloor.bitPRG_output_compressible` into
`razborov_prg_unprovability_theorem`: for EVERY bit-indexed `Cslib` PRG `E : BoolCircuit (k + n) 1`
and EVERY `s ≥ E.size + k`, NO sound `CircuitLBProofSystem n s` can prove hardness on any
`evalBitPRG E (2 ^ n) seed`, and every sound short-proof recognizer covering a `≥ δ` fraction of
truth tables breaks `evalBitPRG E (2 ^ n)` with advantage **`≥ δ`**. -/
theorem razborov_bitPRG_unprovability {n k s : ℕ}
    (E : BoolCircuit (k + n) 1) (hs : E.size + k ≤ s)
    (PS : CircuitLBProofSystem n s) :
    (∀ seed : Fin k → Bool,
      ¬ IsHardTruthTable n s (evalBitPRG E (2 ^ n) seed) ∧
      IsEmpty (PS.Proof (evalBitPRG E (2 ^ n) seed))) ∧
    (∀ (p : ℕ) (D : BoolCircuit (2 ^ n) 1) (δ : ℝ),
      (∀ tt : Fin (2 ^ n) → Bool, evalBool D tt 0 = true → HasShortLBProofTT PS p tt) →
      δ ≤ (𝔼 tt : Fin (2 ^ n) → Bool, indicator (evalBool D tt 0)) →
      δ ≤ distAdv (evalBitPRG E (2 ^ n)) (fun tt => evalBool D tt 0)) :=
  razborov_prg_unprovability_theorem hs (evalBitPRG E (2 ^ n))
    (fun seed => bitPRG_output_compressible (le_refl (2 ^ n)) E seed) PS

/-- **Contrapositive PRG Security ⇒ Unprovability of Short Recognizable Lower-Bound Proofs:**
If bit-indexed PRG `E : BoolCircuit (k + n) 1` is `(S, δ)`-pseudorandom against all `BoolCircuit (2^n) 1`
of size `≤ S`, then NO sound `CircuitLBProofSystem n s` (with `E.size + k ≤ s`) admits a size-`≤ S`
short-proof recognizer covering a `≥ δ` fraction of truth tables! -/
theorem prg_security_rules_out_short_lb_recognizer {n k s S : ℕ}
    (E : BoolCircuit (k + n) 1) (hs : E.size + k ≤ s) {δ : ℝ}
    (hPRG : ∀ D : BoolCircuit (2 ^ n) 1, D.size ≤ S →
      distAdv (evalBitPRG E (2 ^ n)) (fun tt => evalBool D tt 0) < δ)
    (PS : CircuitLBProofSystem n s) (p : ℕ)
    (D : BoolCircuit (2 ^ n) 1) (hDsz : D.size ≤ S)
    (hDsound : ∀ tt : Fin (2 ^ n) → Bool, evalBool D tt 0 = true → HasShortLBProofTT PS p tt) :
    (𝔼 tt : Fin (2 ^ n) → Bool, indicator (evalBool D tt 0)) < δ := by
  by_contra hge
  have hadv := (razborov_bitPRG_unprovability E hs PS).2 p D δ hDsound (not_lt.mp hge)
  exact (not_le.mpr (hPRG D hDsz)) hadv

/-! ### Wired Directly Into Bitcoin's `secp256k1` Goldreich–Levin PRG -/

/-- Acceptance density of a `BoolCircuit 770 1` short-proof recognizer `T` over the structured
Bitcoin `secp256k1` Goldreich–Levin experiment `(k • G, r, b)`. -/
noncomputable def secpGLStructuredDensity (T : BoolCircuit 770 1) : ℝ :=
  𝔼 k : ZMod Secp256k1.n, 𝔼 r : Fin 256 → Bool, 𝔼 b : Bool,
    indicator (evalBool T (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) 0)

/-- **Bitcoin `secp256k1` GL-PRG Unprovability Barrier (`secp256k1_gl_prg_unprovability_barrier`):**
Instantiates `PRGAvoidProofSystem` directly onto `MetaComplexityOWFFloor.secp256k1GLPRGCircuit`
(`size ≤ secp256k1GLPRGBudget < 2 ^ 40`):
1. **Unprovability on Every Valid Bitcoin GL-PRG Output:** NO sound proof system `PS` certifying
   `AvoidsRange secp256k1GLPRGCircuit y` can prove range avoidance on
   `flattenSecpGL (secp256k1GLPRG (k, r))` for ANY `(k, r)`.
2. **Exact Distinguishing Identity & ECDLP Break:** For ANY size-`T.size` `Cslib` circuit
   `T : BoolCircuit 770 1` soundly recognizing short `PS`-proofs
   (`evalBool T y 0 = true → ∃ π : PS.Proof y, PS.size π ≤ p`) with structured acceptance density
   `num / den ≤ secpGLStructuredDensity T` (`0 < num`, `0 < den`):
   * `secpGLAdv T = secpGLStructuredDensity T ≥ num / den`;
   * at least a `num / (2 * den)` fraction of Bitcoin private keys `k : ZMod Secp256k1.n` have
     fixed-key gap `|secpKeyGap T k| ≥ num / (2 * den)`;
   * for EVERY such key `k` and subspace dimension `t ≥ 1` with
     `2 * 256 * (2 * den)² ≤ 4 * num² * (2 ^ t - 1)`, we constructively obtain a `Cslib` predictor
     `D : BoolCircuit (513 + 256) 1` of size **`≤ T.size + 2`** whose verified Goldreich–Levin
     subspace candidate list (`≤ 2 ^ t` entries) uniquely recovers `{encodeNat 256 k.val}` on at
     least `1 / 2` of random `t`-vector seeds (wired directly through
     `HardnessRandomnessFloor.secp256k1_gl_prg_security_implies_ecdlp_recovery`)! -/
theorem secp256k1_gl_prg_unprovability_barrier
    (PS : PRGAvoidProofSystem secp256k1GLPRGCircuit) :
    (∀ (k : ZMod Secp256k1.n) (r : Fin 256 → Bool),
      IsEmpty (PS.Proof (flattenSecpGL (secp256k1GLPRG (k, r))))) ∧
    (∀ (p num den t : ℕ) (T : BoolCircuit 770 1),
      0 < num → 0 < den → 1 ≤ t →
      (∀ y : Fin 770 → Bool, evalBool T y 0 = true → ∃ π : PS.Proof y, PS.size π ≤ p) →
      (num : ℝ) / (den : ℝ) ≤ secpGLStructuredDensity T →
      2 * 256 * (2 * den) ^ 2 ≤ 4 * num ^ 2 * (2 ^ t - 1) →
      secpGLAdv T = secpGLStructuredDensity T ∧
      (num : ℝ) / (den : ℝ) ≤ secpGLAdv T ∧
      ((num : ℝ) / (den : ℝ)) / 2 ≤
        (𝔼 k : ZMod Secp256k1.n,
          indicator (decide (((num : ℝ) / (den : ℝ)) / 2 ≤ |secpKeyGap T k|))) ∧
      ∀ k : ZMod Secp256k1.n,
        ((num : ℝ) / (den : ℝ)) / 2 ≤ |secpKeyGap T k| →
          ∃ D : BoolCircuit (513 + 256) 1, D.size ≤ T.size + 2 ∧
            (∀ v : Fin t → Fin 256 → Bool,
              (glSubspaceCandidates D (k • Secp256k1.gen) v).card ≤ 2 ^ t) ∧
            Fintype.card (Fin t → Fin 256 → Bool) ≤
              2 * (Finset.univ.filter fun v : Fin t → Fin 256 → Bool =>
                secpVerifyFilter (k • Secp256k1.gen)
                  (glSubspaceCandidates D (k • Secp256k1.gen) v) =
                    {encodeNat 256 k.val}).card) := by
  have hno : ∀ (k : ZMod Secp256k1.n) (r : Fin 256 → Bool),
      IsEmpty (PS.Proof (flattenSecpGL (secp256k1GLPRG (k, r)))) := by
    intro k r
    refine ⟨fun π => ?_⟩
    exact PS.sound π (Fin.append (encodeNat 256 k.val) r) (secp256k1GLPRGCircuit_eval_key k r)
  refine ⟨hno, fun p num den t T hnum hden ht hTsound hdens hsamples => ?_⟩
  have hreal0 :
      (𝔼 k : ZMod Secp256k1.n, 𝔼 r : Fin 256 → Bool,
        indicator (evalBool T (flattenSecpGL (secp256k1GLPRG (k, r))) 0)) = 0 := by
    have hz : ∀ (k : ZMod Secp256k1.n) (r : Fin 256 → Bool),
        indicator (evalBool T (flattenSecpGL (secp256k1GLPRG (k, r))) 0) = 0 := by
      intro k r
      cases hTv : evalBool T (flattenSecpGL (secp256k1GLPRG (k, r))) 0 with
      | false => rfl
      | true =>
        obtain ⟨π, _⟩ := hTsound _ hTv
        exact ((hno k r).false π).elim
    simp_rw [hz]
    simp
  have hdens_nn : 0 ≤ secpGLStructuredDensity T :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
      Finset.expect_nonneg fun _ _ => by cases evalBool T _ 0 <;> norm_num [indicator]
  have hadv_eq : secpGLAdv T = secpGLStructuredDensity T := by
    rw [secpGLAdv_eq_experiments T, hreal0, zero_sub, abs_neg]
    exact abs_of_nonneg hdens_nn
  have hadv_ge : (num : ℝ) / (den : ℝ) ≤ secpGLAdv T := hadv_eq.symm ▸ hdens
  have hε_pos : (0 : ℝ) < (num : ℝ) / (den : ℝ) :=
    div_pos (Nat.cast_pos.mpr hnum) (Nat.cast_pos.mpr hden)
  have hdist := secp256k1_gl_prg_distinguisher_to_predictor T hε_pos hadv_ge
  refine ⟨hadv_eq, hadv_ge, hdist.1, fun k hk => ?_⟩
  have hk' : (num : ℝ) / ((2 * den : ℕ) : ℝ) ≤ |secpKeyGap T k| := by
    push_cast
    linarith [show ((num : ℝ) / (den : ℝ)) / 2 = (num : ℝ) / (2 * (den : ℝ)) by ring]
  exact secp256k1_gl_prg_security_implies_ecdlp_recovery T k t num (2 * den) ht (by omega)
    hk' hsamples

/-- **Exact Short-Proof Recognizer Compiles Directly to a 100%-Exact `secp256k1` ECDLP Circuit:**
If a proof system `PS : PRGAvoidProofSystem secp256k1GLPRGCircuit` admits a `BoolCircuit 770 1`
short-proof decider `T` accepting every structured non-PRG triple `(k • G, r, !⟨k, r⟩)`, then
negating `T` yields an exact `IsPRGCompressible` decider and compiles (via
`MetaComplexityOWFFloor.secp256k1_exact_mcsp_builds_exact_ecdlp_circuit`) into a 100%-exact
`BoolCircuit 513 256` ECDLP solver of size **`≤ 256 * (T.size + 258)`**! -/
theorem secp256k1_gl_exact_recognizer_solves_ecdlp
    (PS : PRGAvoidProofSystem secp256k1GLPRGCircuit) (p : ℕ) (T : BoolCircuit 770 1)
    (hTsound : ∀ y : Fin 770 → Bool, evalBool T y 0 = true → ∃ π : PS.Proof y, PS.size π ≤ p)
    (hTcomp : ∀ (k : ZMod Secp256k1.n) (r : Fin 256 → Bool) (b : Bool),
      AvoidsRange secp256k1GLPRGCircuit
        (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) →
      evalBool T (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) 0 = true) :
    ∃ C : BoolCircuit 513 256, SolvesSecpExact C ∧ C.size ≤ 256 * (T.size + 258) := by
  let Tneg : BoolCircuit 770 1 := (polarityCircuit true).comp T
  have hTneg_sz : Tneg.size ≤ T.size + 1 := by
    simp [Tneg, polarityCircuit, Circuit.size_comp]
  have hTneg_ev : ∀ y : Fin 770 → Bool, evalBool Tneg y 0 = !(evalBool T y 0) := fun y => by
    have hcomp : evalBool Tneg y 0 = evalBool (polarityCircuit true) (evalBool T y) 0 := by
      simp only [Tneg, evalBool, Circuit.eval_comp]
    rw [hcomp]
    change (Program.empty.gate (σ := Boolean.signature)
      ⟨Boolean.Op.not, fun _ => .input 0⟩).trace
        Boolean.interpretation (evalBool T y) (.gate (Fin.last 0)) = _
    rw [trace_gate_last]
    rfl
  obtain ⟨C, hexact, hCsz⟩ := secp256k1_exact_mcsp_builds_exact_ecdlp_circuit Tneg (fun k r b => by
    rw [hTneg_ev, isPRGCompressible_iff_not_avoidsRange]
    constructor
    · intro hnot
      refine ⟨secp256k1GLPRGCircuit_size_le, fun hav => ?_⟩
      have hTtrue := hTcomp k r b hav
      rw [hTtrue] at hnot
      simp at hnot
    · rintro ⟨_, hnotav⟩
      cases hTv : evalBool T (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) 0 with
      | false => rfl
      | true =>
        obtain ⟨π, _⟩ := hTsound _ hTv
        exact (hnotav (PS.sound π)).elim)
  exact ⟨C, hexact, le_trans hCsz (Nat.mul_le_mul_left 256 (by omega))⟩


/-! ## Section 3 — Feasible Interpolation Unprovability (Krajíček 1997 / Razborov 1995) -/

/-- A Boolean function `f : (Fin nx → Bool) → Bool` separates disjoint subsets `(U, V)` of `{0, 1}^nx`. -/
def SeparatesBool {nx : ℕ} (f : (Fin nx → Bool) → Bool)
    (U V : (Fin nx → Bool) → Prop) : Prop :=
  (∀ x, U x → f x = true) ∧ (∀ x, V x → f x = false)

/-- A real-valued function `f : (Fin nx → Bool) → ℝ` separates `(U, V)` with unit margin (`≥ 1` vs `≤ 0`). -/
def SeparatesReal {nx : ℕ} (f : (Fin nx → Bool) → ℝ)
    (U V : (Fin nx → Bool) → Prop) : Prop :=
  (∀ x, U x → 1 ≤ f x) ∧ (∀ x, V x → f x ≤ 0)

/-- **Abstract Feasible Interpolation (`HasFeasibleInterpolation`):**
Every refutation `π` of a split instance `S` extracts a separating circuit `C` for
`(LeftProj S, RightProj S)` of size at most `bound nx (psize π)`. -/
def HasFeasibleInterpolation
    (Inst : ℕ → ℕ → ℕ → Type)
    (LeftProj RightProj : ∀ {nx ny nz : ℕ}, Inst nx ny nz → (Fin nx → Bool) → Prop)
    (Proof : ∀ {nx ny nz : ℕ}, Inst nx ny nz → Type)
    (psize : ∀ {nx ny nz : ℕ} {S : Inst nx ny nz}, Proof S → ℕ)
    (Circ : ℕ → Type)
    (csize : ∀ {nx : ℕ}, Circ nx → ℕ)
    (Sep : ∀ {nx : ℕ}, Circ nx → ((Fin nx → Bool) → Prop) → ((Fin nx → Bool) → Prop) → Prop)
    (bound : ℕ → ℕ → ℕ) : Prop :=
  ∀ {nx ny nz : ℕ} (S : Inst nx ny nz) (π : Proof S),
    ∃ C : Circ nx, csize C ≤ bound nx (psize π) ∧ Sep C (LeftProj S) (RightProj S)

/-- Left/right projections of a `SplitCNF` onto shared variables `Fin nx → Bool`. -/
def splitCNFLeftProj {nx ny nz : ℕ} (S : SplitCNF nx ny nz) (x : Fin nx → Bool) : Prop :=
  ∃ a, Extends (ny := ny) (nz := nz) x a ∧ evalCNF a S.A

def splitCNFRightProj {nx ny nz : ℕ} (S : SplitCNF nx ny nz) (x : Fin nx → Bool) : Prop :=
  ∃ a, Extends (ny := ny) (nz := nz) x a ∧ evalCNF a S.B

/-- Left/right projections of a `SplitIneqs` onto shared variables `Fin nx → Bool`. -/
def splitIneqsLeftProj {nx ny nz : ℕ} (S : SplitIneqs nx ny nz) (x : Fin nx → Bool) : Prop :=
  ∃ a, Extends (ny := ny) (nz := nz) x a ∧ Satisfies S.A a

def splitIneqsRightProj {nx ny nz : ℕ} (S : SplitIneqs nx ny nz) (x : Fin nx → Bool) : Prop :=
  ∃ a, Extends (ny := ny) (nz := nz) x a ∧ Satisfies S.B a

/-- **Resolution Monotone Feasible Interpolation** (`CuttingPlanesFloor.krajicek_resolution_monotone_interpolation`,
size `≤ 2 * π.size` into `MonotoneCircuit`). -/
theorem resolution_has_monotone_feasible_interpolation :
    HasFeasibleInterpolation
      SplitCNF
      (fun S => splitCNFLeftProj S) (fun S => splitCNFRightProj S)
      (fun S => ResProof (S.A ∪ S.B)) (fun π => π.size)
      MonotoneCircuit (fun C => C.binarySize)
      (fun C U V => SeparatesBool C.eval U V)
      (fun _ p => 2 * p) := by
  intro nx ny nz S π
  obtain ⟨C, hsz, hA, hB⟩ := krajicek_resolution_monotone_interpolation S π
  exact ⟨C, hsz, ⟨hA, hB⟩⟩

/-- **Cutting Planes Monotone Real Feasible Interpolation** (`CuttingPlanesFloor.cp_monotone_real_interpolation`,
size `≤ (nx + 1) * π.size` into `MonotoneRealCircuit`). -/
theorem cp_has_monotone_real_feasible_interpolation :
    HasFeasibleInterpolation
      SplitIneqs
      (fun S => splitIneqsLeftProj S) (fun S => splitIneqsRightProj S)
      (fun S => CPProof (S.A ++ S.B)) (fun π => π.size)
      MonotoneRealCircuit (fun C => C.size)
      (fun C U V => SeparatesReal C.eval U V)
      (fun nx p => (nx + 1) * p) := by
  intro nx ny nz S π
  obtain ⟨C, hsz, hA, hB⟩ := cp_monotone_real_interpolation S π
  exact ⟨C, hsz, ⟨hA, hB⟩⟩

/-! ### Krajíček (1997) General (Non-Monotone) Boolean Feasible Interpolation for Resolution -/

/-- A literal uses only shared `X` variables (either polarity) or left `Y` variables (no `Z` vars). -/
def genLeftLit {nx ny nz : ℕ} (l : Lit (SplitVars nx ny nz)) : Prop :=
  match (splitEquiv nx ny nz).symm l.1 with
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr _) => False

/-- A literal uses only shared `X` variables (either polarity) or right `Z` variables (no `Y` vars). -/
def genRightLit {nx ny nz : ℕ} (l : Lit (SplitVars nx ny nz)) : Prop :=
  match (splitEquiv nx ny nz).symm l.1 with
  | .inl _ => True
  | .inr (.inl _) => False
  | .inr (.inr _) => True

/-- General (non-monotone) split CNF `A(x, y) ∪ B(x, z)`: shared `x` variables may appear with
arbitrary polarity in both `A` and `B`, while `y` appears only in `A` and `z` only in `B`. -/
structure GeneralSplitCNF (nx ny nz : ℕ) where
  A : CNF (SplitVars nx ny nz)
  B : CNF (SplitVars nx ny nz)
  left_supported : ∀ C ∈ A, ∀ l ∈ C, genLeftLit (nx := nx) (ny := ny) (nz := nz) l
  right_supported : ∀ C ∈ B, ∀ l ∈ C, genRightLit (nx := nx) (ny := ny) (nz := nz) l

def GeneralSplitCNF.LeftProj {nx ny nz : ℕ} (S : GeneralSplitCNF nx ny nz)
    (x : Fin nx → Bool) : Prop :=
  ∃ a, Extends (ny := ny) (nz := nz) x a ∧ evalCNF a S.A

def GeneralSplitCNF.RightProj {nx ny nz : ℕ} (S : GeneralSplitCNF nx ny nz)
    (x : Fin nx → Bool) : Prop :=
  ∃ a, Extends (ny := ny) (nz := nz) x a ∧ evalCNF a S.B

private def GenProjFalse {nx ny nz : ℕ} (P : Lit (SplitVars nx ny nz) → Prop)
    (a : Fin (SplitVars nx ny nz) → Bool) (C : Clause (SplitVars nx ny nz)) : Prop :=
  ∀ l ∈ C, P l → ¬ evalLit a l

private def GenInterpLine {nx ny nz : ℕ} (S : GeneralSplitCNF nx ny nz)
    (C : Clause (SplitVars nx ny nz)) (f : (Fin nx → Bool) → Bool) : Prop :=
  (∀ x a, Extends (ny := ny) (nz := nz) x a → evalCNF a S.A →
    GenProjFalse (genLeftLit (nx := nx) (ny := ny) (nz := nz)) a C → f x = true) ∧
  (∀ x a, Extends (ny := ny) (nz := nz) x a → evalCNF a S.B →
    GenProjFalse (genRightLit (nx := nx) (ny := ny) (nz := nz)) a C → f x = false)

private theorem genProj_parent {nx ny nz : ℕ} {P : Lit (SplitVars nx ny nz) → Prop}
    {a : Fin (SplitVars nx ny nz) → Bool} {C D : Clause (SplitVars nx ny nz)}
    {l : Lit (SplitVars nx ny nz)}
    (h : GenProjFalse P a D) (sub : C.erase l ⊆ D) (pivot : P l → ¬ evalLit a l) :
    GenProjFalse P a C := by
  intro j hj hp
  by_cases e : j = l
  · subst j; exact pivot hp
  · exact h j (sub (Finset.mem_erase.mpr ⟨e, hj⟩)) hp

private theorem genInterp_resolve {nx ny nz : ℕ} (S : GeneralSplitCNF nx ny nz)
    {A B : Clause (SplitVars nx ny nz)} (v : Fin (SplitVars nx ny nz))
    {f g : (Fin nx → Bool) → Bool}
    (hf : GenInterpLine S A f) (hg : GenInterpLine S B g) :
    GenInterpLine S (A.erase (v, true) ∪ B.erase (v, false))
      (match (splitEquiv nx ny nz).symm v with
        | .inl i => fun x => ((x i && g x) || (!(x i) && f x))
        | .inr (.inl _) => fun x => f x || g x
        | .inr (.inr _) => fun x => f x && g x) := by
  have leftSub : A.erase (v, true) ⊆ A.erase (v, true) ∪ B.erase (v, false) :=
    Finset.subset_union_left
  have rightSub : B.erase (v, false) ⊆ A.erase (v, true) ∪ B.erase (v, false) :=
    Finset.subset_union_right
  generalize htag : (splitEquiv nx ny nz).symm v = tag
  rcases tag with i | (j | k)
  · have hv : v = sharedVar (ny := ny) (nz := nz) i :=
      (splitEquiv nx ny nz).symm.injective (htag.trans
        ((splitEquiv nx ny nz).symm_apply_apply _).symm)
    constructor
    · intro x a hx ha hp
      have he : a v = x i := hv ▸ hx i
      cases hi : x i with
      | false =>
        have hf' := hf.1 x a hx ha (genProj_parent hp leftSub (by simp [evalLit, he, hi]))
        simp [hi, hf']
      | true =>
        have hg' := hg.1 x a hx ha (genProj_parent hp rightSub (by simp [evalLit, he, hi]))
        simp [hi, hg']
    · intro x a hx ha hp
      have he : a v = x i := hv ▸ hx i
      cases hi : x i with
      | false =>
        have hf' := hf.2 x a hx ha (genProj_parent hp leftSub (by simp [evalLit, he, hi]))
        simp [hi, hf']
      | true =>
        have hg' := hg.2 x a hx ha (genProj_parent hp rightSub (by simp [evalLit, he, hi]))
        simp [hi, hg']
  · constructor
    · intro x a hx ha hp
      cases hv : a v with
      | false =>
        have h := hf.1 x a hx ha (genProj_parent hp leftSub (by simp [evalLit, hv]))
        simp [h]
      | true =>
        have h := hg.1 x a hx ha (genProj_parent hp rightSub (by simp [evalLit, hv]))
        simp [h]
    · intro x a hx ha hp
      have h₁ := hf.2 x a hx ha (genProj_parent hp leftSub (by simp [genRightLit, htag]))
      have h₂ := hg.2 x a hx ha (genProj_parent hp rightSub (by simp [genRightLit, htag]))
      simp [h₁, h₂]
  · constructor
    · intro x a hx ha hp
      have h₁ := hf.1 x a hx ha (genProj_parent hp leftSub (by simp [genLeftLit, htag]))
      have h₂ := hg.1 x a hx ha (genProj_parent hp rightSub (by simp [genLeftLit, htag]))
      simp [h₁, h₂]
    · intro x a hx ha hp
      cases hv : a v with
      | false =>
        have h := hf.2 x a hx ha (genProj_parent hp leftSub (by simp [evalLit, hv]))
        simp [h]
      | true =>
        have h := hg.2 x a hx ha (genProj_parent hp rightSub (by simp [evalLit, hv]))
        simp [h]

private theorem genInterp_trace {nx ny nz : ℕ} (S : GeneralSplitCNF nx ny nz)
    {s : List (Clause (SplitVars nx ny nz))} (t : Trace (S.A ∪ S.B) s) :
    ∃ (g : ℕ) (P : Program Boolean.signature nx g),
      g ≤ 4 * s.length ∧
      ∀ C ∈ s, ∃ w : Wire nx g,
        GenInterpLine S C (fun x => P.trace Boolean.interpretation x w) := by
  induction t with
  | nil => exact ⟨0, .empty, by simp, by simp⟩
  | @cons s C _ rule ih =>
    obtain ⟨g, P, hsize, hw⟩ := ih
    have extend (Q : Line Boolean.signature nx g) :
        ∀ D ∈ s, ∃ w : Wire nx (g + 1),
          GenInterpLine S D (fun x => (P.gate Q).trace Boolean.interpretation x w) := by
      intro D hD
      obtain ⟨w, hwD⟩ := hw D hD
      exact ⟨w.castSucc, by simpa only [Program.trace_gate_castSucc] using hwD⟩
    cases rule with
    | input h =>
      have seed : ∃ b : Bool, GenInterpLine S C (fun _ => b) := by
        rcases Finset.mem_union.mp h with hA | hB
        · refine ⟨false, ?_, by simp⟩
          intro x a _ ha hf
          obtain ⟨l, hl, he⟩ := ha C hA
          exact (hf l hl (S.left_supported C hA l hl) he).elim
        · refine ⟨true, by simp, ?_⟩
          intro x a _ ha hf
          obtain ⟨l, hl, he⟩ := ha C hB
          exact (hf l hl (S.right_supported C hB l hl) he).elim
      obtain ⟨b, hb⟩ := seed
      refine ⟨g + 1, P.gate ⟨.const b, Fin.elim0⟩, by simp only [List.length_cons]; omega, ?_⟩
      intro D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · refine ⟨.gate (Fin.last g), ?_⟩
        have hfn : (fun x : Fin nx → Bool =>
            (P.gate ⟨.const b, Fin.elim0⟩).trace Boolean.interpretation x (.gate (Fin.last g))) =
            fun _ => b := by
          funext x; rw [trace_gate_last]; rfl
        rw [hfn]; exact hb
      · exact extend _ D hD
    | weaken h sub =>
      obtain ⟨w, hwA, hwB⟩ := hw _ h
      refine ⟨g, P, by simp only [List.length_cons]; omega, ?_⟩
      intro D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · exact ⟨w, (fun x a hx ha hf => hwA x a hx ha fun l hl => hf l (sub hl)),
          (fun x a hx ha hf => hwB x a hx ha fun l hl => hf l (sub hl))⟩
      · exact hw D hD
    | resolve hA hB hR =>
      obtain ⟨v, _, _, rfl⟩ := hR
      obtain ⟨u, hu⟩ := hw _ hA
      obtain ⟨w, hw'⟩ := hw _ hB
      have hi := genInterp_resolve S v hu hw'
      cases ht : (splitEquiv nx ny nz).symm v with
      | inl i =>
        let P1 := P.gate ⟨.not, fun _ => .input i⟩
        let wNot : Wire nx (g + 1) := .gate (Fin.last g)
        let P2 := P1.gate ⟨.and, pairWires (.input i) w.castSucc⟩
        let wPos : Wire nx (g + 2) := .gate (Fin.last (g + 1))
        let P3 := P2.gate ⟨.and, pairWires wNot.castSucc u.castSucc.castSucc⟩
        let wNeg : Wire nx (g + 3) := .gate (Fin.last (g + 2))
        let P4 := P3.gate ⟨.or, pairWires wPos.castSucc wNeg⟩
        refine ⟨g + 4, P4, by simp only [List.length_cons]; omega, ?_⟩
        intro D hD
        rcases List.mem_cons.mp hD with rfl | hD
        · refine ⟨.gate (Fin.last (g + 3)), ?_⟩
          have hfn : (fun x : Fin nx → Bool => P4.trace Boolean.interpretation x (.gate (Fin.last (g + 3)))) =
              (fun x : Fin nx → Bool =>
                (x i && P.trace Boolean.interpretation x w) ||
                (!(x i) && P.trace Boolean.interpretation x u)) := by
            funext x
            have h1 : P1.trace Boolean.interpretation x wNot = !(x i) := by
              rw [show wNot = .gate (Fin.last g) from rfl, trace_gate_last]
              change (!(P.trace Boolean.interpretation x (.input i))) = !(x i)
              rw [Program.trace_input]
            have h2 : P2.trace Boolean.interpretation x wPos =
                (x i && P.trace Boolean.interpretation x w) := by
              rw [show wPos = .gate (Fin.last (g + 1)) from rfl, trace_gate_last]
              change (P1.trace Boolean.interpretation x (.input i) &&
                P1.trace Boolean.interpretation x w.castSucc) = _
              rw [Program.trace_input, Program.trace_gate_castSucc]
            have h3 : P3.trace Boolean.interpretation x wNeg =
                (!(x i) && P.trace Boolean.interpretation x u) := by
              rw [show wNeg = .gate (Fin.last (g + 2)) from rfl, trace_gate_last]
              change (P2.trace Boolean.interpretation x wNot.castSucc &&
                P2.trace Boolean.interpretation x u.castSucc.castSucc) = _
              rw [Program.trace_gate_castSucc, h1, Program.trace_gate_castSucc,
                Program.trace_gate_castSucc]
            rw [trace_gate_last]
            change (P3.trace Boolean.interpretation x wPos.castSucc ||
              P3.trace Boolean.interpretation x wNeg) = _
            rw [Program.trace_gate_castSucc, h2, h3]
          rw [hfn]
          simpa only [ht] using hi
        · obtain ⟨wD, hwD⟩ := hw D hD
          refine ⟨wD.castSucc.castSucc.castSucc.castSucc, ?_⟩
          simpa only [P4, P3, P2, P1, Program.trace_gate_castSucc] using hwD
      | inr j =>
        cases j with
        | inl _ =>
          refine ⟨g + 1, P.gate ⟨.or, pairWires u w⟩, by simp only [List.length_cons]; omega, ?_⟩
          intro D hD
          rcases List.mem_cons.mp hD with rfl | hD
          · refine ⟨.gate (Fin.last g), ?_⟩
            have hfn : (fun x : Fin nx → Bool =>
                (P.gate ⟨.or, pairWires u w⟩).trace Boolean.interpretation x (.gate (Fin.last g))) =
                fun x => P.trace Boolean.interpretation x u || P.trace Boolean.interpretation x w := by
              funext x; rw [trace_gate_last]; rfl
            rw [hfn]; simpa only [ht] using hi
          · exact extend _ D hD
        | inr _ =>
          refine ⟨g + 1, P.gate ⟨.and, pairWires u w⟩, by simp only [List.length_cons]; omega, ?_⟩
          intro D hD
          rcases List.mem_cons.mp hD with rfl | hD
          · refine ⟨.gate (Fin.last g), ?_⟩
            have hfn : (fun x : Fin nx → Bool =>
                (P.gate ⟨.and, pairWires u w⟩).trace Boolean.interpretation x (.gate (Fin.last g))) =
                fun x => P.trace Boolean.interpretation x u && P.trace Boolean.interpretation x w := by
              funext x; rw [trace_gate_last]; rfl
            rw [hfn]; simpa only [ht] using hi
          · exact extend _ D hD

/-- **Krajíček (1997) General Boolean Feasible Interpolation for Resolution:**
Every general-DAG Resolution refutation `p : ResProof (S.A ∪ S.B)` of a `GeneralSplitCNF nx ny nz`
extracts a `Cslib` De Morgan `BoolCircuit nx 1` of size **`≤ 4 * p.size`** separating
`(S.LeftProj, S.RightProj)`. -/
theorem krajicek_resolution_bool_interpolation {nx ny nz : ℕ} (S : GeneralSplitCNF nx ny nz)
    (p : ResProof (S.A ∪ S.B)) :
    ∃ C : BoolCircuit nx 1, C.size ≤ 4 * p.size ∧
      SeparatesBool (fun x => evalBool C x 0) S.LeftProj S.RightProj := by
  obtain ⟨g, P, hsize, hw⟩ := genInterp_trace S p.valid
  obtain ⟨w, hl, hr⟩ := hw ∅ (headMem p.ends)
  exact ⟨⟨P, fun _ => w⟩, hsize,
    ⟨fun x ⟨a, ha, hA⟩ => hl x a ha hA (by simp [GenProjFalse]),
     fun x ⟨a, ha, hB⟩ => hr x a ha hB (by simp [GenProjFalse])⟩⟩

/-- Resolution satisfies `HasFeasibleInterpolation` into `Cslib` `BoolCircuit nx 1` with overhead `4 * p`. -/
theorem resolution_has_bool_feasible_interpolation :
    HasFeasibleInterpolation
      GeneralSplitCNF
      (fun S => S.LeftProj) (fun S => S.RightProj)
      (fun S => ResProof (S.A ∪ S.B)) (fun π => π.size)
      (fun nx => BoolCircuit nx 1) (fun C => C.size)
      (fun C U V => SeparatesBool (fun x => evalBool C x 0) U V)
      (fun _ p => 4 * p) :=
  fun S π => krajicek_resolution_bool_interpolation S π

/-! ### General Interpolation-to-Unprovability Theorem & Concrete Instantiations -/

/-- **General Interpolation-to-Unprovability Theorem (`feasible_interpolation_rules_out_short_proofs`):**
For ANY proof system with feasible interpolation (`HasFeasibleInterpolation ... bound`), ANY
disjoint pair `(U, V)` embedded in a split instance `S` (`U ⊆ LeftProj S`, `V ⊆ RightProj S`),
and ANY circuit lower bound `B` (no circuit of size `≤ B` separates `(U, V)`):
1. Every refutation `π : Proof S` satisfies **`B < bound nx (psize π)`**;
2. When `bound nx p = c * p` (`0 < c`), every refutation satisfies **`B / c < psize π`**! -/
theorem feasible_interpolation_rules_out_short_proofs
    {Inst : ℕ → ℕ → ℕ → Type}
    {LeftProj RightProj : ∀ {nx ny nz : ℕ}, Inst nx ny nz → (Fin nx → Bool) → Prop}
    {Proof : ∀ {nx ny nz : ℕ}, Inst nx ny nz → Type}
    {psize : ∀ {nx ny nz : ℕ} {S : Inst nx ny nz}, Proof S → ℕ}
    {Circ : ℕ → Type}
    {csize : ∀ {nx : ℕ}, Circ nx → ℕ}
    {Sep : ∀ {nx : ℕ}, Circ nx → ((Fin nx → Bool) → Prop) → ((Fin nx → Bool) → Prop) → Prop}
    {bound : ℕ → ℕ → ℕ}
    (hInterp : HasFeasibleInterpolation Inst LeftProj RightProj Proof psize Circ csize Sep bound)
    (hSepMono : ∀ {nx : ℕ} (C : Circ nx) {U₁ U₂ V₁ V₂ : (Fin nx → Bool) → Prop},
      (∀ x, U₁ x → U₂ x) → (∀ x, V₁ x → V₂ x) → Sep C U₂ V₂ → Sep C U₁ V₁)
    {nx ny nz B : ℕ} (S : Inst nx ny nz)
    (U V : (Fin nx → Bool) → Prop)
    (hU : ∀ x, U x → LeftProj S x) (hV : ∀ x, V x → RightProj S x)
    (hInsep : ∀ C : Circ nx, Sep C U V → B < csize C)
    (π : Proof S) :
    B < bound nx (psize π) := by
  obtain ⟨C, hCsz, hCsep⟩ := hInterp S π
  have hUV : Sep C U V := hSepMono C hU hV hCsep
  exact lt_of_lt_of_le (hInsep C hUV) hCsz

/-- Multiplicative-overhead corollary: when `bound nx p = c * p` (`0 < c`), every refutation `π`
satisfies `B / c < psize π` and `B < c * psize π`. -/
theorem feasible_interpolation_div_lower
    {Inst : ℕ → ℕ → ℕ → Type}
    {LeftProj RightProj : ∀ {nx ny nz : ℕ}, Inst nx ny nz → (Fin nx → Bool) → Prop}
    {Proof : ∀ {nx ny nz : ℕ}, Inst nx ny nz → Type}
    {psize : ∀ {nx ny nz : ℕ} {S : Inst nx ny nz}, Proof S → ℕ}
    {Circ : ℕ → Type}
    {csize : ∀ {nx : ℕ}, Circ nx → ℕ}
    {Sep : ∀ {nx : ℕ}, Circ nx → ((Fin nx → Bool) → Prop) → ((Fin nx → Bool) → Prop) → Prop}
    {c : ℕ} (hc : 0 < c)
    (hInterp : HasFeasibleInterpolation Inst LeftProj RightProj Proof psize Circ csize Sep (fun _ p => c * p))
    (hSepMono : ∀ {nx : ℕ} (C : Circ nx) {U₁ U₂ V₁ V₂ : (Fin nx → Bool) → Prop},
      (∀ x, U₁ x → U₂ x) → (∀ x, V₁ x → V₂ x) → Sep C U₂ V₂ → Sep C U₁ V₁)
    {nx ny nz B : ℕ} (S : Inst nx ny nz)
    (U V : (Fin nx → Bool) → Prop)
    (hU : ∀ x, U x → LeftProj S x) (hV : ∀ x, V x → RightProj S x)
    (hInsep : ∀ C : Circ nx, Sep C U V → B < csize C)
    (π : Proof S) :
    B < c * psize π ∧ B / c < psize π := by
  have h1 : B < c * psize π :=
    feasible_interpolation_rules_out_short_proofs hInterp hSepMono S U V hU hV hInsep π
  refine ⟨h1, ?_⟩
  have hdiv : c * (B / c) ≤ B := Nat.mul_div_le B c
  by_contra hle
  have hmul : c * psize π ≤ c * (B / c) := Nat.mul_le_mul_left c (Nat.le_of_not_lt hle)
  have _ := hc
  omega

/-- **Clique–Coloring Unprovability via General Feasible Interpolation:**
Instantiating `feasible_interpolation_div_lower` onto Razborov's Clique/Coloring disjoint NP pair
from `MonotoneCircuitFloor` / `CuttingPlanesFloor` recovers the exponential Resolution lower bound
`2 ^ (t * 2 ^ t) ≤ π.size` for every `t ≥ 6` directly from `resolution_has_monotone_feasible_interpolation`. -/
theorem cliqueColoring_unprovability_via_interpolation (t : ℕ) (ht : 6 ≤ t)
    (π : ResProof (CliqueColoringCNF (2 ^ (9 * t + 2)) (2 ^ (2 * t + 2)))) :
    2 ^ (t * 2 ^ t) ≤ π.size := by
  let N := 2 ^ (9 * t + 2)
  let k := 2 ^ (2 * t + 2)
  let U : (Fin (N.choose 2) → Bool) → Prop :=
    fun x => ∃ S : Finset (Fin N), S.card = k ∧ x = posGraph S
  let V : (Fin (N.choose 2) → Bool) → Prop :=
    fun x => ∃ χ : Fin N → Fin (k - 1), x = negGraph χ
  have h := feasible_interpolation_div_lower (c := 2) (by decide)
    resolution_has_monotone_feasible_interpolation
    (by
      intro _ _ _ _ _ _ hU hV hSep
      exact ⟨fun x hx => hSep.1 x (hU x hx), fun x hx => hSep.2 x (hV x hx)⟩)
    (B := 2 ^ (t * 2 ^ t + 1) - 1) (cliqueColoringSplit N k) U V
    (by rintro _ ⟨S, hS, rfl⟩; exact posGraph_satisfies_cliqueSide S hS)
    (by rintro _ ⟨χ, rfl⟩; exact negGraph_satisfies_colorSide χ)
    (fun C ⟨hpos, hneg⟩ => by
      have hlb := (razborov_separating_monotone_exp_family_lower t ht C
        (fun S hS => hpos _ ⟨S, hS, rfl⟩) (fun χ => hneg _ ⟨χ, rfl⟩)).1
      have hpos_pow : 1 ≤ 2 ^ (t * 2 ^ t + 1) := Nat.one_le_pow _ 2 (by decide)
      omega)
    π
  have h1 : 2 ^ (t * 2 ^ t + 1) ≤ 2 * π.size := by
    have hpos_pow : 1 ≤ 2 ^ (t * 2 ^ t + 1) := Nat.one_le_pow _ 2 (by decide)
    have hlt : 2 ^ (t * 2 ^ t + 1) - 1 < 2 * π.size := h.1
    omega
  rw [pow_succ'] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by decide)

/-! ### `secp256k1` Hard-Core Bit / OWF Disjoint-Image Pair Unprovability -/

/-- `secp256k1` Goldreich–Levin hard-core zero-image set: pairs `(encodeSecpPoint (k • G), r)`
whose inner product `⟨k, r⟩ = false`. -/
def SecpHardCoreZero (x : Fin (513 + 256) → Bool) : Prop :=
  ∃ k : ZMod Secp256k1.n,
    left (a := 513) (b := 256) x = encodeSecpPoint (k • Secp256k1.gen) ∧
    innerProdMod2 (encodeNat 256 k.val) (right (a := 513) (b := 256) x) = false

/-- `secp256k1` Goldreich–Levin hard-core one-image set: pairs `(encodeSecpPoint (k • G), r)`
whose inner product `⟨k, r⟩ = true`. -/
def SecpHardCoreOne (x : Fin (513 + 256) → Bool) : Prop :=
  ∃ k : ZMod Secp256k1.n,
    left (a := 513) (b := 256) x = encodeSecpPoint (k • Secp256k1.gen) ∧
    innerProdMod2 (encodeNat 256 k.val) (right (a := 513) (b := 256) x) = true

/-- `SecpHardCoreOne` and `SecpHardCoreZero` are disjoint (reflecting injectivity of `k ↦ k • G`). -/
theorem secpHardCore_disjoint (x : Fin (513 + 256) → Bool) :
    ¬ (SecpHardCoreOne x ∧ SecpHardCoreZero x) := by
  rintro ⟨⟨k₁, hpt₁, hb₁⟩, ⟨k₂, hpt₂, hb₂⟩⟩
  have hk : k₁ = k₂ :=
    Secp256k1.smul_gen_bijective.injective (encodeSecpPoint_injective (hpt₁.symm.trans hpt₂))
  subst hk
  rw [hb₁] at hb₂
  cases hb₂

/-- **Separating `(SecpHardCoreOne, SecpHardCoreZero)` Compiles Directly Into a 100%-Exact
`secp256k1` ECDLP Circuit (`secpHardCore_separator_solves_ecdlp`):**
Any `Cslib` circuit `C : BoolCircuit 769 1` separating `SecpHardCoreOne` from `SecpHardCoreZero`
compiles constructively (by querying the 256 standard basis masks `r = basisVec j`) into a
100%-exact `BoolCircuit 513 256` ECDLP solver `E` of size **`≤ 256 * (C.size + 256)`**. -/
theorem secpHardCore_separator_solves_ecdlp (C : BoolCircuit (513 + 256) 1)
    (hSep : SeparatesBool (fun x => evalBool C x 0) SecpHardCoreOne SecpHardCoreZero) :
    ∃ E : BoolCircuit 513 256, SolvesSecpExact E ∧ E.size ≤ 256 * (C.size + 256) := by
  let bitBuilt (j : Fin 256) : Built 513 1
      (fun qBits => word (evalBool C (Fin.append qBits (basisVec j)) 0))
      (C.size + 256) :=
    ((((Built.wire id).pair (constant (m := 513) (basisVec j))).seq
      ⟨C, fun _ => rfl, Nat.le_refl _⟩).spec (fun qBits => by
        funext i; fin_cases i; rfl)).budget (by omega)
  let solverBuilt := gather (C.size + 256) 256
    (fun qBits j => evalBool C (Fin.append qBits (basisVec j)) 0)
    bitBuilt
  refine ⟨solverBuilt.circuit, fun k => ?_, solverBuilt.size_le⟩
  unfold solvesSecpAt
  have hev : evalBool solverBuilt.circuit (encodeSecpPoint (k • Secp256k1.gen)) =
      encodeNat 256 k.val := by
    rw [solverBuilt.eval_eq]
    funext j
    have hbit := innerProdMod2_basisVec (encodeNat 256 k.val) j
    cases hkj : (encodeNat 256 k.val) j with
    | true =>
      exact hSep.1 (Fin.append (encodeSecpPoint (k • Secp256k1.gen)) (basisVec j))
        ⟨k, left_append _ _, by rw [right_append, hbit, hkj]⟩
    | false =>
      exact hSep.2 (Fin.append (encodeSecpPoint (k • Secp256k1.gen)) (basisVec j))
        ⟨k, left_append _ _, by rw [right_append, hbit, hkj]⟩
  rw [hev, decodeNat_encodeNat 256 k.val (lt_trans (ZMod.val_lt k) Secp256k1.n_bit_bounds.2),
    ZMod.natCast_zmod_val]

/-- **`secp256k1` OWF / Hard-Core Disjoint-Image Pair Unprovability (`secp256k1_owf_disjoint_pair_unprovability`):**
For ANY proof system `PS` having `Cslib` `BoolCircuit` feasible interpolation with multiplicative
overhead `c * psize π` (`0 < c`) and ANY split encoding `S` of the `secp256k1` hard-core disjoint
pair `(SecpHardCoreOne, SecpHardCoreZero)`:
1. If no `BoolCircuit 769 1` of size `≤ B` separates `(SecpHardCoreOne, SecpHardCoreZero)`, then
   every refutation `π : Proof S` satisfies **`B < c * psize π`** and **`B / c < psize π`**!
2. Under ANY `ConcreteSecp256k1ExactCircuitFloor M` (or `ConcreteSecp256k1CircuitFloor M`),
   every refutation `π : Proof S` satisfies **`M ≤ 256 * (c * psize π + 256)`**! -/
theorem secp256k1_owf_disjoint_pair_unprovability
    {Inst : ℕ → ℕ → ℕ → Type}
    {LeftProj RightProj : ∀ {nx ny nz : ℕ}, Inst nx ny nz → (Fin nx → Bool) → Prop}
    {Proof : ∀ {nx ny nz : ℕ}, Inst nx ny nz → Type}
    {psize : ∀ {nx ny nz : ℕ} {S : Inst nx ny nz}, Proof S → ℕ}
    {c : ℕ} (hc : 0 < c)
    (hInterp : HasFeasibleInterpolation Inst LeftProj RightProj Proof psize
      (fun nx => BoolCircuit nx 1) (fun C => C.size)
      (fun C U V => SeparatesBool (fun x => evalBool C x 0) U V)
      (fun _ p => c * p))
    {ny nz : ℕ} (S : Inst (513 + 256) ny nz)
    (hOne : ∀ x, SecpHardCoreOne x → LeftProj S x)
    (hZero : ∀ x, SecpHardCoreZero x → RightProj S x) :
    (∀ B : ℕ,
      (∀ C : BoolCircuit (513 + 256) 1,
        SeparatesBool (fun x => evalBool C x 0) SecpHardCoreOne SecpHardCoreZero → B < C.size) →
      ∀ π : Proof S, B < c * psize π ∧ B / c < psize π) ∧
    (∀ M : ℕ, ConcreteSecp256k1ExactCircuitFloor M →
      ∀ π : Proof S, M ≤ 256 * (c * psize π + 256)) ∧
    (∀ M : ℕ, ConcreteSecp256k1CircuitFloor M →
      ∀ π : Proof S, M ≤ 256 * (c * psize π + 256)) := by
  have hmono : ∀ {nx : ℕ} (C : BoolCircuit nx 1) {U₁ U₂ V₁ V₂ : (Fin nx → Bool) → Prop},
      (∀ x, U₁ x → U₂ x) → (∀ x, V₁ x → V₂ x) →
      SeparatesBool (fun x => evalBool C x 0) U₂ V₂ →
      SeparatesBool (fun x => evalBool C x 0) U₁ V₁ := by
    intro _ _ _ _ _ _ hU hV hSep
    exact ⟨fun x hx => hSep.1 x (hU x hx), fun x hx => hSep.2 x (hV x hx)⟩
  refine ⟨fun B hInsep π => feasible_interpolation_div_lower hc hInterp hmono S
      SecpHardCoreOne SecpHardCoreZero hOne hZero hInsep π, ?_, ?_⟩
  · intro M hFloor π
    obtain ⟨C, hCsz, hCsep⟩ := hInterp S π
    obtain ⟨E, hExact, hEsz⟩ :=
      secpHardCore_separator_solves_ecdlp C (hmono C hOne hZero hCsep)
    calc M ≤ E.size := hFloor E hExact
      _ ≤ 256 * (C.size + 256) := hEsz
      _ ≤ 256 * (c * psize π + 256) := Nat.mul_le_mul_left 256 (Nat.add_le_add_right hCsz 256)
  · intro M hFloor π
    obtain ⟨C, hCsz, hCsep⟩ := hInterp S π
    obtain ⟨E, hExact, hEsz⟩ :=
      secpHardCore_separator_solves_ecdlp C (hmono C hOne hZero hCsep)
    calc M ≤ E.size := hFloor E hExact.withHalfProb
      _ ≤ 256 * (C.size + 256) := hEsz
      _ ≤ 256 * (c * psize π + 256) := Nat.mul_le_mul_left 256 (Nat.add_le_add_right hCsz 256)

/-- **Concrete Resolution Corollary on `secp256k1` Hard-Core Disjointness (`secp256k1_owf_disjoint_pair_resolution_lower`):**
Unconditionally instantiating `secp256k1_owf_disjoint_pair_unprovability` onto our proved
`resolution_has_bool_feasible_interpolation` (`c = 4`): for EVERY `GeneralSplitCNF 769 ny nz`
encoding `(SecpHardCoreOne, SecpHardCoreZero)` and EVERY general-DAG Resolution refutation
`π : ResProof (S.A ∪ S.B)`:
* under any `B`-gate separation lower bound, `B / 4 < π.size` (and `B < 4 * π.size`);
* under any `ConcreteSecp256k1CircuitFloor M`, `M ≤ 256 * (4 * π.size + 256)`! -/
theorem secp256k1_owf_disjoint_pair_resolution_lower {ny nz : ℕ}
    (S : GeneralSplitCNF (513 + 256) ny nz)
    (hOne : ∀ x, SecpHardCoreOne x → S.LeftProj x)
    (hZero : ∀ x, SecpHardCoreZero x → S.RightProj x) :
    (∀ B : ℕ,
      (∀ C : BoolCircuit (513 + 256) 1,
        SeparatesBool (fun x => evalBool C x 0) SecpHardCoreOne SecpHardCoreZero → B < C.size) →
      ∀ π : ResProof (S.A ∪ S.B), B < 4 * π.size ∧ B / 4 < π.size) ∧
    (∀ M : ℕ, ConcreteSecp256k1CircuitFloor M →
      ∀ π : ResProof (S.A ∪ S.B), M ≤ 256 * (4 * π.size + 256)) := by
  have h := secp256k1_owf_disjoint_pair_unprovability (Inst := GeneralSplitCNF)
    (c := 4) (by decide) resolution_has_bool_feasible_interpolation (ny := ny) (nz := nz) S hOne hZero
  exact ⟨h.1, h.2.2⟩


/-! ## Section 4 — Cook–Reckhow Optimality & `NP = coNP` Proof-System Collapse -/

/-- Natural formula size of a CNF `F : CNF n` (always `≥ 1`, accounting for variables and clauses). -/
def cnfSize {n : ℕ} (F : CNF n) : ℕ := n + F.card + 1

/-- Abstract propositional proof system for `UNSAT` over finite CNFs (sound and complete). -/
structure PropositionalProofSystem where
  Proof : ∀ {n : ℕ}, CNF n → Type
  size : ∀ {n : ℕ} {F : CNF n}, Proof F → ℕ
  sound : ∀ {n : ℕ} {F : CNF n}, Proof F → Unsat F
  complete : ∀ {n : ℕ} {F : CNF n}, Unsat F → Nonempty (Proof F)

/-- Polynomial simulation (`PSimulates PS₁ PS₂`, written `PS₁ ≤_p PS₂`): every `PS₁`-refutation of `F`
translates to a `PS₂`-refutation of size polynomially bounded in `PS₁.size π + cnfSize F`. -/
def PSimulates (PS₁ PS₂ : PropositionalProofSystem) : Prop :=
  ∃ c d : ℕ, ∀ {n : ℕ} (F : CNF n) (π₁ : PS₁.Proof F),
    ∃ π₂ : PS₂.Proof F, PS₂.size π₂ ≤ c * (PS₁.size π₁ + cnfSize F) ^ d

theorem pSimulates_refl (PS : PropositionalProofSystem) : PSimulates PS PS :=
  ⟨1, 1, fun _ π => ⟨π, by simp⟩⟩

theorem pSimulates_trans {PS₁ PS₂ PS₃ : PropositionalProofSystem}
    (h12 : PSimulates PS₁ PS₂) (h23 : PSimulates PS₂ PS₃) :
    PSimulates PS₁ PS₃ := by
  rcases h12 with ⟨c₁, d₁, h12⟩
  rcases h23 with ⟨c₂, d₂, h23⟩
  refine ⟨c₂ * (c₁ + 1) ^ d₂, (d₁ + 1) * d₂, fun {n} F π₁ => ?_⟩
  obtain ⟨π₂, hπ₂⟩ := h12 F π₁
  obtain ⟨π₃, hπ₃⟩ := h23 F π₂
  refine ⟨π₃, le_trans hπ₃ ?_⟩
  set M := PS₁.size π₁ + cnfSize F
  have hM : 1 ≤ M := by simp only [M, cnfSize]; omega
  have hpow1 : M ≤ M ^ (d₁ + 1) := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ (d₁ + 1) := Nat.pow_le_pow_right hM (by omega)
  have hpowd : M ^ d₁ ≤ M ^ (d₁ + 1) := Nat.pow_le_pow_right hM (by omega)
  have hinner : PS₂.size π₂ + cnfSize F ≤ (c₁ + 1) * M ^ (d₁ + 1) := by
    have hcnf : cnfSize F ≤ M := Nat.le_add_left _ _
    calc PS₂.size π₂ + cnfSize F
        ≤ c₁ * M ^ d₁ + M := Nat.add_le_add hπ₂ hcnf
      _ ≤ c₁ * M ^ (d₁ + 1) + 1 * M ^ (d₁ + 1) := by
          rw [one_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left c₁ hpowd) hpow1
      _ = (c₁ + 1) * M ^ (d₁ + 1) := (Nat.add_mul c₁ 1 _).symm
  calc c₂ * (PS₂.size π₂ + cnfSize F) ^ d₂
      ≤ c₂ * ((c₁ + 1) * M ^ (d₁ + 1)) ^ d₂ :=
        Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hinner d₂)
    _ = c₂ * ((c₁ + 1) ^ d₂ * (M ^ (d₁ + 1)) ^ d₂) := by rw [mul_pow]
    _ = (c₂ * (c₁ + 1) ^ d₂) * M ^ ((d₁ + 1) * d₂) := by rw [← pow_mul, mul_assoc]

/-- A propositional proof system `PS` is **polynomially bounded** if every unsatisfiable CNF `F`
admits a `PS`-refutation of size `≤ c * (cnfSize F) ^ d`. -/
def IsPolyBoundedPropSystem (PS : PropositionalProofSystem) : Prop :=
  ∃ c d : ℕ, ∀ {n : ℕ} (F : CNF n), Unsat F →
    ∃ π : PS.Proof F, PS.size π ≤ c * (cnfSize F) ^ d

/-- A propositional proof system `PS` is **Cook–Reckhow optimal** if it polynomially simulates EVERY
propositional proof system `PS'`. -/
def IsOptimalProofSystem (PS : PropositionalProofSystem) : Prop :=
  ∀ PS' : PropositionalProofSystem, PSimulates PS' PS

/-- **Optimality Transfers Polynomial Boundedness:**
If `PS` is Cook–Reckhow optimal, then `PS` is polynomially bounded IF AND ONLY IF *some*
propositional proof system is polynomially bounded. -/
theorem optimal_prop_system_polyBounded_iff {PS : PropositionalProofSystem}
    (hOpt : IsOptimalProofSystem PS) :
    IsPolyBoundedPropSystem PS ↔ ∃ PS' : PropositionalProofSystem, IsPolyBoundedPropSystem PS' := by
  constructor
  · intro h; exact ⟨PS, h⟩
  · rintro ⟨PS', c₁, d₁, hPoly⟩
    obtain ⟨c₂, d₂, hSim⟩ := hOpt PS'
    refine ⟨c₂ * (c₁ + 1) ^ d₂, (d₁ + 1) * d₂, fun {n} F hUnsat => ?_⟩
    obtain ⟨π', hπ'⟩ := hPoly F hUnsat
    obtain ⟨π, hπ⟩ := hSim F π'
    refine ⟨π, le_trans hπ ?_⟩
    set M := cnfSize F
    have hM : 1 ≤ M := by simp only [M, cnfSize]; omega
    have hpow1 : M ≤ M ^ (d₁ + 1) := by
      calc M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ (d₁ + 1) := Nat.pow_le_pow_right hM (by omega)
    have hpowd : M ^ d₁ ≤ M ^ (d₁ + 1) := Nat.pow_le_pow_right hM (by omega)
    have hinner : PS'.size π' + M ≤ (c₁ + 1) * M ^ (d₁ + 1) := by
      calc PS'.size π' + M
          ≤ c₁ * M ^ d₁ + M := Nat.add_le_add_right hπ' M
        _ ≤ c₁ * M ^ (d₁ + 1) + 1 * M ^ (d₁ + 1) := by
            rw [one_mul]
            exact Nat.add_le_add (Nat.mul_le_mul_left c₁ hpowd) hpow1
        _ = (c₁ + 1) * M ^ (d₁ + 1) := (Nat.add_mul c₁ 1 _).symm
    calc c₂ * (PS'.size π' + M) ^ d₂
        ≤ c₂ * ((c₁ + 1) * M ^ (d₁ + 1)) ^ d₂ :=
          Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hinner d₂)
      _ = c₂ * ((c₁ + 1) ^ d₂ * (M ^ (d₁ + 1)) ^ d₂) := by rw [mul_pow]
      _ = (c₂ * (c₁ + 1) ^ d₂) * M ^ ((d₁ + 1) * d₂) := by rw [← pow_mul, mul_assoc]

/-! ### Cook–Reckhow (1979) `NP = coNP` Proof-System Collapse on `Cslib` -/

/-- **Circuit-Verifiable Cook–Reckhow Proof System (`CRProofSystem L`)** for any family of Boolean
languages `L : ∀ N, (Fin N → Bool) → Prop` (e.g. bit-encoded `UNSAT`):
proofs of any length `k` are verified by `Cslib` `BoolCircuit (N + k) 1` circuits of size
polynomially bounded in `N + k`, satisfying exact soundness and completeness. -/
structure CRProofSystem (L : ∀ N : ℕ, (Fin N → Bool) → Prop) where
  cV : ℕ
  dV : ℕ
  verif : ∀ (N k : ℕ), BoolCircuit (N + k) 1
  verif_size_le : ∀ (N k : ℕ), (verif N k).size ≤ cV * (N + k + 1) ^ dV
  sound : ∀ (N k : ℕ) (x : Fin N → Bool) (w : Fin k → Bool),
    evalBool (verif N k) (Fin.append x w) 0 = true → L N x
  complete : ∀ (N : ℕ) (x : Fin N → Bool),
    L N x → ∃ (k : ℕ) (w : Fin k → Bool), evalBool (verif N k) (Fin.append x w) 0 = true

/-- A `CRProofSystem` is **polynomially bounded** if every `x ∈ L N` admits a verified proof of
length `k ≤ cP * (N + 1) ^ dP`. -/
def IsPolyBoundedCR {L : ∀ N : ℕ, (Fin N → Bool) → Prop} (PS : CRProofSystem L) : Prop :=
  ∃ cP dP : ℕ, ∀ (N : ℕ) (x : Fin N → Bool),
    L N x → ∃ (k : ℕ), k ≤ cP * (N + 1) ^ dP ∧
      ∃ (w : Fin k → Bool), evalBool (PS.verif N k) (Fin.append x w) 0 = true

/-- **Non-Uniform `NP` (`InCircuitNP L`):**
`L` admits fixed-width `poly(N)`-bit certificates verifiable by `poly(N)`-size `Cslib` circuits
(when `L` is `UNSAT`, `InCircuitNP L` is the circuit-complexity `coNP ⊆ NP/poly` collapse!). -/
def InCircuitNP (L : ∀ N : ℕ, (Fin N → Bool) → Prop) : Prop :=
  ∃ (cW dW cV dV : ℕ), ∀ N : ℕ,
    ∃ V : BoolCircuit (N + cW * (N + 1) ^ dW) 1,
      V.size ≤ cV * (N + 1) ^ dV ∧
      ∀ x : Fin N → Bool,
        L N x ↔ ∃ w : Fin (cW * (N + 1) ^ dW) → Bool,
          evalBool V (Fin.append x w) 0 = true

private def prefixProj {N M k : ℕ} (hk : k ≤ M) : Fin (N + k) → Fin (N + M) :=
  fun i => ⟨i.val, by omega⟩

private theorem append_comp_prefixProj {N M k : ℕ} (hk : k ≤ M)
    (x : Fin N → Bool) (w : Fin M → Bool) :
    (Fin.append x w) ∘ prefixProj hk = Fin.append x (fun j : Fin k => w ⟨j.val, by omega⟩) := by
  funext i
  refine Fin.addCases (m := N) (n := k) (fun a => ?_) (fun b => ?_) i
  · change Fin.append x w ⟨a.val, by omega⟩ = Fin.append x _ (Fin.castAdd k a)
    have hL : (⟨a.val, by omega⟩ : Fin (N + M)) = Fin.castAdd M a := rfl
    rw [hL, Fin.append_left, Fin.append_left]
  · change Fin.append x w ⟨N + b.val, by omega⟩ = Fin.append x _ (Fin.natAdd N b)
    have hR : (⟨N + b.val, by omega⟩ : Fin (N + M)) = Fin.natAdd N ⟨b.val, by omega⟩ := rfl
    rw [hR, Fin.append_right, Fin.append_right]

private theorem evalBool_constantCircuit {m : ℕ} (b : Bool) (z : Fin m → Bool) :
    evalBool (constantCircuit m b) z 0 = b := by
  change (Program.empty.gate (σ := Boolean.signature)
    ⟨Boolean.Op.const b, Fin.elim0⟩).trace Boolean.interpretation z
    (.gate (Fin.last 0)) = b
  rw [trace_gate_last]
  rfl

private theorem or_range_circuits {m B : ℕ} (r : ℕ)
    (cs : ∀ j : ℕ, j < r → BoolCircuit m 1)
    (hsz : ∀ (j : ℕ) (hj : j < r), (cs j hj).size ≤ B) :
    ∃ C : BoolCircuit m 1, C.size ≤ r * (B + 1) + 1 ∧
      ∀ z : Fin m → Bool,
        evalBool C z 0 = true ↔ ∃ (j : ℕ) (hj : j < r), evalBool (cs j hj) z 0 = true := by
  induction r with
  | zero =>
    refine ⟨constantCircuit m false, by simp [constantCircuit], fun z => ?_⟩
    simp [evalBool_constantCircuit]
  | succ r ih =>
    obtain ⟨Cprev, hprev_sz, hprev_ev⟩ :=
      ih (fun j hj => cs j (Nat.lt_succ_of_lt hj)) (fun j hj => hsz j (Nat.lt_succ_of_lt hj))
    let Clast : BoolCircuit m 1 := cs r (Nat.lt_succ_self r)
    let orGate : BoolCircuit 2 1 := (gateOr (m := 2) 0 1).circuit
    let Cnew : BoolCircuit m 1 := orGate.comp (Cprev.append Clast)
    refine ⟨Cnew, ?_, fun z => ?_⟩
    · have hor_sz : orGate.size ≤ 1 := (gateOr (m := 2) 0 1).size_le
      have hlast_sz : Clast.size ≤ B := hsz r (Nat.lt_succ_self r)
      simp only [Cnew, Circuit.size_comp, Circuit.size_append, Nat.succ_mul]
      omega
    · have hev : evalBool Cnew z 0 = (evalBool Cprev z 0 || evalBool Clast z 0) := by
        have hor_ev := congrFun ((gateOr (m := 2) 0 1).eval_eq (evalBool (Cprev.append Clast) z)) 0
        have hcomp : evalBool Cnew z 0 = evalBool orGate (evalBool (Cprev.append Clast) z) 0 := by
          simp only [Cnew, evalBool, Circuit.eval_comp]
        rw [hcomp, hor_ev]
        simp only [word, evalBool, Circuit.eval_append]
        rfl
      rw [hev, Bool.or_eq_true, hprev_ev z]
      constructor
      · rintro (⟨j, hj, htrue⟩ | hlast)
        · exact ⟨j, Nat.lt_succ_of_lt hj, htrue⟩
        · exact ⟨r, Nat.lt_succ_self r, hlast⟩
      · rintro ⟨j, hj, htrue⟩
        by_cases hlt : j < r
        · exact Or.inl ⟨j, hlt, htrue⟩
        · have heq : j = r := by omega
          subst heq
          exact Or.inr htrue

/-- **Cook–Reckhow Theorem (`cook_reckhow_theorem`):**
For ANY language family `L : ∀ N, (Fin N → Bool) → Prop` (in particular bit-encoded `UNSAT`),
there exists a polynomially-bounded `Cslib`-verifiable proof system for `L` **if and only if**
`L` lies in `InCircuitNP` (admits `poly(N)`-bit certificates verifiable by `poly(N)`-size `Cslib`
circuits — the `coNP = NP` collapse when `L = UNSAT`)! -/
theorem cook_reckhow_theorem (L : ∀ N : ℕ, (Fin N → Bool) → Prop) :
    (∃ PS : CRProofSystem L, IsPolyBoundedCR PS) ↔ InCircuitNP L := by
  constructor
  · rintro ⟨PS, cP, dP, hPoly⟩
    refine ⟨cP, dP, (cP + 1) * ((PS.cV * (cP + 2) ^ PS.dV) + 1) + 1,
      dP + (dP + 1) * PS.dV, fun N => ?_⟩
    let M := cP * (N + 1) ^ dP
    let B := PS.cV * (N + M + 1) ^ PS.dV
    let cs : ∀ j : ℕ, j < M + 1 → BoolCircuit (N + M) 1 := fun j hj =>
      (PS.verif N j).mapInputs (prefixProj (Nat.le_of_lt_succ hj))
    have hcs_sz : ∀ (j : ℕ) (hj : j < M + 1), (cs j hj).size ≤ B := by
      intro j hj
      have hjle : j ≤ M := Nat.le_of_lt_succ hj
      change (PS.verif N j).size ≤ PS.cV * (N + M + 1) ^ PS.dV
      exact le_trans (PS.verif_size_le N j)
        (Nat.mul_le_mul_left PS.cV (Nat.pow_le_pow_left (by omega) PS.dV))
    obtain ⟨V, hVsz, hVev⟩ := or_range_circuits (M + 1) cs hcs_sz
    have hN1 : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
    have hNM : N + M + 1 ≤ (cP + 2) * (N + 1) ^ (dP + 1) := by
      have hpow1 : N + 1 ≤ (N + 1) ^ (dP + 1) := by
        calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
          _ ≤ (N + 1) ^ (dP + 1) := Nat.pow_le_pow_right hN1 (by omega)
      have hpowd : (N + 1) ^ dP ≤ (N + 1) ^ (dP + 1) :=
        Nat.pow_le_pow_right hN1 (by omega)
      calc N + M + 1
          = (N + 1) + cP * (N + 1) ^ dP := by simp only [M]; ring
        _ ≤ 1 * (N + 1) ^ (dP + 1) + cP * (N + 1) ^ (dP + 1) := by
            rw [one_mul]
            exact Nat.add_le_add hpow1 (Nat.mul_le_mul_left cP hpowd)
        _ = (cP + 1) * (N + 1) ^ (dP + 1) := by ring
        _ ≤ (cP + 2) * (N + 1) ^ (dP + 1) := Nat.mul_le_mul_right _ (by omega)
    have hB_le : B + 1 ≤ (PS.cV * (cP + 2) ^ PS.dV + 1) * (N + 1) ^ ((dP + 1) * PS.dV) := by
      have hpow_pos : 1 ≤ (N + 1) ^ ((dP + 1) * PS.dV) := Nat.one_le_pow _ _ hN1
      have hB : B ≤ (PS.cV * (cP + 2) ^ PS.dV) * (N + 1) ^ ((dP + 1) * PS.dV) := by
        calc B = PS.cV * (N + M + 1) ^ PS.dV := rfl
          _ ≤ PS.cV * ((cP + 2) * (N + 1) ^ (dP + 1)) ^ PS.dV :=
              Nat.mul_le_mul_left PS.cV (Nat.pow_le_pow_left hNM PS.dV)
          _ = PS.cV * ((cP + 2) ^ PS.dV * ((N + 1) ^ (dP + 1)) ^ PS.dV) := by rw [mul_pow]
          _ = (PS.cV * (cP + 2) ^ PS.dV) * (N + 1) ^ ((dP + 1) * PS.dV) := by
              rw [← pow_mul, mul_assoc]
      calc B + 1
          ≤ (PS.cV * (cP + 2) ^ PS.dV) * (N + 1) ^ ((dP + 1) * PS.dV) +
              1 * (N + 1) ^ ((dP + 1) * PS.dV) := by
            rw [one_mul]; exact Nat.add_le_add hB hpow_pos
        _ = (PS.cV * (cP + 2) ^ PS.dV + 1) * (N + 1) ^ ((dP + 1) * PS.dV) := by ring
    have hM1 : M + 1 ≤ (cP + 1) * (N + 1) ^ dP := by
      have hpow_pos : 1 ≤ (N + 1) ^ dP := Nat.one_le_pow _ _ hN1
      calc M + 1 = cP * (N + 1) ^ dP + 1 := rfl
        _ ≤ cP * (N + 1) ^ dP + 1 * (N + 1) ^ dP := by rw [one_mul]; omega
        _ = (cP + 1) * (N + 1) ^ dP := by ring
    have hV_poly : V.size ≤ ((cP + 1) * (PS.cV * (cP + 2) ^ PS.dV + 1) + 1) *
        (N + 1) ^ (dP + (dP + 1) * PS.dV) := by
      have hpow_pos : 1 ≤ (N + 1) ^ (dP + (dP + 1) * PS.dV) := Nat.one_le_pow _ _ hN1
      calc V.size ≤ (M + 1) * (B + 1) + 1 := hVsz
        _ ≤ ((cP + 1) * (N + 1) ^ dP) *
              ((PS.cV * (cP + 2) ^ PS.dV + 1) * (N + 1) ^ ((dP + 1) * PS.dV)) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul hM1 hB_le) 1
        _ = ((cP + 1) * (PS.cV * (cP + 2) ^ PS.dV + 1)) *
              (N + 1) ^ (dP + (dP + 1) * PS.dV) + 1 := by
            rw [pow_add]; ring
        _ ≤ ((cP + 1) * (PS.cV * (cP + 2) ^ PS.dV + 1)) *
              (N + 1) ^ (dP + (dP + 1) * PS.dV) + 1 * (N + 1) ^ (dP + (dP + 1) * PS.dV) := by
            rw [one_mul]; omega
        _ = ((cP + 1) * (PS.cV * (cP + 2) ^ PS.dV + 1) + 1) *
              (N + 1) ^ (dP + (dP + 1) * PS.dV) := by ring
    refine ⟨V, hV_poly, fun x => ?_⟩
    constructor
    · intro hL
      obtain ⟨k, hk, w₀, hw₀⟩ := hPoly N x hL
      let w : Fin M → Bool := fun i => if h : i.val < k then w₀ ⟨i.val, h⟩ else false
      refine ⟨w, (hVev (Fin.append x w)).mpr ⟨k, Nat.lt_succ_of_le hk, ?_⟩⟩
      change evalBool ((PS.verif N k).mapInputs (prefixProj hk)) (Fin.append x w) 0 = true
      simp only [evalBool, Circuit.eval_mapInputs, append_comp_prefixProj]
      have hw_eq : (fun j : Fin k => w ⟨j.val, by omega⟩) = w₀ := by
        funext j; simp [w, j.isLt]
      rw [hw_eq]
      exact hw₀
    · rintro ⟨w, hacc⟩
      obtain ⟨k, hk, htrue⟩ := (hVev (Fin.append x w)).mp hacc
      have hk' : k ≤ M := Nat.le_of_lt_succ hk
      change evalBool ((PS.verif N k).mapInputs (prefixProj hk')) (Fin.append x w) 0 = true at htrue
      simp only [evalBool, Circuit.eval_mapInputs, append_comp_prefixProj] at htrue
      exact PS.sound N k x (fun j : Fin k => w ⟨j.val, by omega⟩) htrue
  · rintro ⟨cW, dW, cV, dV, hNP⟩
    choose V hVsz hViff using hNP
    refine ⟨{
      cV := cV + 1
      dV := dV
      verif := fun N k =>
        if h : k = cW * (N + 1) ^ dW then h ▸ V N
        else constantCircuit (N + k) false
      verif_size_le := fun N k => by
        split_ifs with h
        · subst h
          have h1 : (V N).size ≤ cV * (N + 1) ^ dV := hVsz N
          have h2 : (N + 1) ^ dV ≤ (N + cW * (N + 1) ^ dW + 1) ^ dV :=
            Nat.pow_le_pow_left (by omega) dV
          calc (V N).size ≤ cV * (N + 1) ^ dV := h1
            _ ≤ (cV + 1) * (N + cW * (N + 1) ^ dW + 1) ^ dV :=
                Nat.mul_le_mul (by omega) h2
        · have hpow : 1 ≤ (N + k + 1) ^ dV := Nat.one_le_pow _ _ (by omega)
          have hsz1 : (constantCircuit (N + k) false).size = 1 := rfl
          rw [hsz1]
          calc 1 ≤ 1 * (N + k + 1) ^ dV := by rw [one_mul]; exact hpow
            _ ≤ (cV + 1) * (N + k + 1) ^ dV := Nat.mul_le_mul_right _ (by omega)
      sound := fun N k x w hacc => by
        split_ifs at hacc with h
        · subst h
          exact (hViff N x).mpr ⟨w, hacc⟩
        · rw [evalBool_constantCircuit] at hacc
          cases hacc
      complete := fun N x hL => by
        obtain ⟨w, hw⟩ := (hViff N x).mp hL
        refine ⟨cW * (N + 1) ^ dW, w, ?_⟩
        simp only [↓reduceDIte]
        exact hw
    }, cW, dW, fun N x hL => by
      obtain ⟨w, hw⟩ := (hViff N x).mp hL
      refine ⟨cW * (N + 1) ^ dW, le_refl _, w, ?_⟩
      simp only [↓reduceDIte]
      exact hw⟩

/-! ### Propositional Proof-System Hierarchy & Unconditional `Resolution <_{exp} EF` Separation -/

/-- General-DAG Resolution as a `PropositionalProofSystem`. -/
def resProofSystem : PropositionalProofSystem where
  Proof F := ResProof F
  size π := π.size
  sound π := resProof_sound π
  complete h := let ⟨t⟩ := resolution_complete h; ⟨treeToDAG t⟩

/-- Cutting Planes as a `PropositionalProofSystem`. -/
noncomputable def cpProofSystem : PropositionalProofSystem where
  Proof F := CPProof (cnfToIneqs F)
  size π := π.size
  sound π a ha := cpProof_sound π a (satisfies_cnfToIneqs_iff.mpr ha)
  complete h :=
    let ⟨p⟩ := resProofSystem.complete h
    let ⟨q, _⟩ := resProof_to_cpProof p
    ⟨q⟩

/-- `Res(k)` (`1 ≤ k`) as a `PropositionalProofSystem`. -/
def resKProofSystem (k : ℕ) (hk : 1 ≤ k) : PropositionalProofSystem where
  Proof F := ResKProof k F
  size π := π.size
  sound π := resKProof_sound π
  complete h :=
    let ⟨p⟩ := resProofSystem.complete h
    ⟨resProof_to_resKProof hk p⟩

/-- Frege as a `PropositionalProofSystem`. -/
noncomputable def fregeProofSystem : PropositionalProofSystem where
  Proof F := FregeProof (cnfForm F)
  size π := π.size
  sound π a ha :=
    fregeProof_sound π a (fun _ ⟨C, hC, hEq⟩ => hEq ▸ (eval_clauseForm a C).mpr (ha C hC))
  complete h :=
    let ⟨p⟩ := resProofSystem.complete h
    let ⟨q, _⟩ := resProof_to_fregeProof p
    ⟨q⟩

/-- Extended Frege as a `PropositionalProofSystem`. -/
noncomputable def efProofSystem : PropositionalProofSystem where
  Proof F := EFProof (cnfForm F)
  size π := π.size
  sound π a ha :=
    efProof_sound π a (fun _ ⟨C, hC, hEq⟩ => hEq ▸ (eval_clauseForm a C).mpr (ha C hC))
  complete h :=
    let ⟨p⟩ := fregeProofSystem.complete h
    let ⟨q, _⟩ := fregeProof_to_efProof p
    ⟨q⟩

theorem pSimulates_res_cp : PSimulates resProofSystem cpProofSystem := by
  refine ⟨5, 2, fun {n} F p => ?_⟩
  obtain ⟨q, hq⟩ := resProof_to_cpProof p
  refine ⟨q, le_trans hq ?_⟩
  set M := p.size + cnfSize F
  have hn : n + 1 ≤ M := by simp only [M, cnfSize]; omega
  have hp : p.size ≤ M := Nat.le_add_right _ _
  have h1 : 4 * n + 2 ≤ 4 * M := by omega
  have hM : 1 ≤ M := by omega
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM
  calc (4 * n + 2) * p.size + 1
      ≤ (4 * M) * M + 1 := Nat.add_le_add_right (Nat.mul_le_mul h1 hp) 1
    _ = 4 * M ^ 2 + 1 := by ring
    _ ≤ 4 * M ^ 2 + M ^ 2 := by omega
    _ = 5 * M ^ 2 := by ring

theorem pSimulates_res_resK (k : ℕ) (hk : 1 ≤ k) :
    PSimulates resProofSystem (resKProofSystem k hk) := by
  refine ⟨1, 1, fun _ p => ⟨resProof_to_resKProof hk p, ?_⟩⟩
  change (resProof_to_resKProof hk p).size ≤ _
  rw [resProof_to_resKProof_size hk p]
  simp only [one_mul, pow_one, resProofSystem]
  omega

theorem pSimulates_res_frege : PSimulates resProofSystem fregeProofSystem := by
  refine ⟨21, 3, fun {n} F p => ?_⟩
  obtain ⟨q, hq⟩ := resProof_to_fregeProof p
  refine ⟨q, le_trans hq ?_⟩
  set M := p.size + cnfSize F
  have hn : n + 1 ≤ M := by simp only [M, cnfSize]; omega
  have hp : p.size ≤ M := Nat.le_add_right _ _
  have hM : 1 ≤ M := by omega
  have hcost : fregeResolutionCost n ≤ 19 * M ^ 2 := by
    unfold fregeResolutionCost
    nlinarith
  have hM3 : 2 ≤ 2 * M ^ 3 := by
    have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM
    omega
  calc p.size * fregeResolutionCost n + 2
      ≤ M * (19 * M ^ 2) + 2 := Nat.add_le_add_right (Nat.mul_le_mul hp hcost) 2
    _ = 19 * M ^ 3 + 2 := by ring
    _ ≤ 19 * M ^ 3 + 2 * M ^ 3 := by omega
    _ = 21 * M ^ 3 := by ring

theorem pSimulates_frege_ef : PSimulates fregeProofSystem efProofSystem := by
  refine ⟨1, 1, fun _ p => ?_⟩
  obtain ⟨q, hq⟩ := fregeProof_to_efProof p
  refine ⟨q, ?_⟩
  change q.size ≤ _
  rw [hq]
  simp only [one_mul, pow_one, fregeProofSystem]
  omega

theorem pSimulates_res_ef : PSimulates resProofSystem efProofSystem :=
  pSimulates_trans pSimulates_res_frege pSimulates_frege_ef

private theorem cnfSize_binaryPHP_le (r : ℕ) (hr : 2 ≤ r) :
    cnfSize (binaryPHP r) ≤ 2 * (2 ^ r + 1) ^ 3 := by
  unfold cnfSize
  rw [binaryPHP_card r (by omega)]
  have hr_le : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
  have h2r : 2 ^ (2 * r - 1) ≤ (2 ^ r + 1) ^ 2 := by
    calc 2 ^ (2 * r - 1) ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ r) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ r + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h1 : (2 ^ r + 1) * r ≤ (2 ^ r + 1) ^ 2 := by
    calc (2 ^ r + 1) * r ≤ (2 ^ r + 1) * (2 ^ r + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 ^ r + 1) ^ 2 := (pow_two _).symm
  have h2 : (2 ^ r + 1) * 2 ^ (2 * r - 1) ≤ (2 ^ r + 1) ^ 3 := by
    calc (2 ^ r + 1) * 2 ^ (2 * r - 1) ≤ (2 ^ r + 1) * (2 ^ r + 1) ^ 2 :=
          Nat.mul_le_mul_left _ h2r
      _ = (2 ^ r + 1) ^ 3 := by ring
  have hsq : (2 ^ r + 1) ^ 2 + 1 ≤ (2 ^ r + 1) ^ 3 := by
    have hge : 2 ≤ 2 ^ r + 1 := by
      have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      omega
    nlinarith
  omega

private theorem cube_le_two_pow_from_ten (r : ℕ) (hr : 10 ≤ r) : r ^ 3 ≤ 2 ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : (10 + (k + 1)) ^ 3 ≤ 2 * (10 + k) ^ 3 := by
      have hd : 2 * (10 + k) ^ 3 =
          (10 + (k + 1)) ^ 3 + (k ^ 3 + 27 * k ^ 2 + 237 * k + 669) := by ring
      omega
    rw [show 10 + (k + 1) = (10 + k) + 1 by omega, pow_succ' 2 (10 + k)]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

private theorem ef_plus_cnf_lt_pow (r : ℕ) :
    12202 * (2 ^ r + 1) ^ 4 < 2 ^ (4 * r + 18) := by
  have h1 : 2 ^ r + 1 ≤ 2 ^ (r + 1) := by
    have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rw [pow_succ']; omega
  have h2 : (2 ^ r + 1) ^ 4 ≤ 2 ^ (4 * r + 4) := by
    calc (2 ^ r + 1) ^ 4 ≤ (2 ^ (r + 1)) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 2 ^ (4 * r + 4) := by rw [← pow_mul]; congr 1; omega
  have h3 : 12202 < 2 ^ 14 := by decide
  calc 12202 * (2 ^ r + 1) ^ 4
      ≤ 12202 * 2 ^ (4 * r + 4) := Nat.mul_le_mul_left _ h2
    _ < 2 ^ 14 * 2 ^ (4 * r + 4) :=
        Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos (by decide))
    _ = 2 ^ (4 * r + 18) := by rw [← pow_add]; congr 1; omega

/-- **Unconditional Strict Separation `Resolution <_{exp} EF` (`ef_strictly_pSimulates_res`):**
Extended Frege polynomially simulates general-DAG Resolution (`PSimulates resProofSystem efProofSystem`),
whereas general-DAG Resolution CANNOT polynomially simulate Extended Frege
(`¬ PSimulates efProofSystem resProofSystem`), witnessed directly by `EFCookDagSeparation` on
`binaryPHP r`! -/
theorem ef_strictly_pSimulates_res :
    PSimulates resProofSystem efProofSystem ∧ ¬ PSimulates efProofSystem resProofSystem := by
  refine ⟨pSimulates_res_ef, ?_⟩
  rintro ⟨c, d, hSim⟩
  let r := max 10 (64 * (c + 7 * d + 2))
  have hr10 : 10 ≤ r := le_max_left _ _
  have hrB : 64 * (c + 7 * d + 2) ≤ r := le_max_right _ _
  obtain ⟨p, hp⟩ := binaryPHP_ef_poly_size r
  obtain ⟨q, hq⟩ := hSim (binaryPHP r) p
  have hcnf : cnfSize (binaryPHP r) ≤ 2 * (2 ^ r + 1) ^ 4 := by
    have h3 := cnfSize_binaryPHP_le r (by omega)
    have hge : 1 ≤ 2 ^ r + 1 := Nat.le_add_left 1 (2 ^ r)
    have h34 : (2 ^ r + 1) ^ 3 ≤ (2 ^ r + 1) ^ 4 := by
      calc (2 ^ r + 1) ^ 3 = (2 ^ r + 1) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (2 ^ r + 1) ^ 3 * (2 ^ r + 1) := Nat.mul_le_mul_left _ hge
        _ = (2 ^ r + 1) ^ 4 := by ring
    omega
  have hsum : p.size + cnfSize (binaryPHP r) < 2 ^ (4 * r + 18) :=
    lt_of_le_of_lt (by omega : p.size + cnfSize (binaryPHP r) ≤ 12202 * (2 ^ r + 1) ^ 4)
      (ef_plus_cnf_lt_pow r)
  have hc_lt : c < 2 ^ c := Nat.lt_two_pow_self
  have hq_lt : q.size < 2 ^ (c + d * (4 * r + 18) + 1) := by
    have hpow : (p.size + cnfSize (binaryPHP r)) ^ d ≤ (2 ^ (4 * r + 18)) ^ d :=
      Nat.pow_le_pow_left (Nat.le_of_lt hsum) d
    calc q.size ≤ c * (p.size + cnfSize (binaryPHP r)) ^ d := hq
      _ ≤ c * (2 ^ (4 * r + 18)) ^ d := Nat.mul_le_mul_left c hpow
      _ < 2 ^ c * (2 ^ (4 * r + 18)) ^ d :=
          Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ = 2 ^ (c + d * (4 * r + 18)) := by rw [← pow_mul, mul_comm (4 * r + 18) d, ← pow_add]
      _ ≤ 2 ^ (c + d * (4 * r + 18) + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : (c + d * (4 * r + 18) + 1) * (64 * r) ≤ 2 ^ r := by
    have h1 : c + d * (4 * r + 18) + 1 ≤ (c + 7 * d + 2) * r := by
      have h18 : 4 * r + 18 ≤ 7 * r := by omega
      have hdm : d * (4 * r + 18) ≤ d * (7 * r) := Nat.mul_le_mul_left d h18
      have hcr : c ≤ c * r := Nat.le_mul_of_pos_right c (by omega)
      calc c + d * (4 * r + 18) + 1
          ≤ c * r + d * (7 * r) + 2 * r := by omega
        _ = (c + 7 * d + 2) * r := by ring
    calc (c + d * (4 * r + 18) + 1) * (64 * r)
        ≤ ((c + 7 * d + 2) * r) * (64 * r) := Nat.mul_le_mul_right _ h1
      _ = (64 * (c + 7 * d + 2)) * r ^ 2 := by ring
      _ ≤ r * r ^ 2 := Nat.mul_le_mul_right _ hrB
      _ = r ^ 3 := by ring
      _ ≤ 2 ^ r := cube_le_two_pow_from_ten r hr10
  have hdiv : c + d * (4 * r + 18) + 1 ≤ 2 ^ r / (64 * r) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have hlow : 2 ^ (c + d * (4 * r + 18) + 1) ≤ q.size :=
    le_trans (Nat.pow_le_pow_right (by decide) hdiv) (binaryPHP_dag_size_lower (by omega) q)
  omega

/-- General-DAG Resolution is unconditionally NOT polynomially bounded (directly from
`binaryPHP_dag_size_lower` and `binaryPHP_unsat`). -/
theorem resProofSystem_not_polyBounded : ¬ IsPolyBoundedPropSystem resProofSystem := by
  rintro ⟨c, d, hPoly⟩
  let r := max 10 (64 * (c + 7 * d + 2))
  have hr10 : 10 ≤ r := le_max_left _ _
  have hrB : 64 * (c + 7 * d + 2) ≤ r := le_max_right _ _
  obtain ⟨q, hq⟩ := hPoly (binaryPHP r) (binaryPHP_unsat r)
  have hcnf : cnfSize (binaryPHP r) < 2 ^ (4 * r + 18) := by
    have h3 := cnfSize_binaryPHP_le r (by omega)
    have h34 : (2 ^ r + 1) ^ 3 ≤ (2 ^ r + 1) ^ 4 := by
      have hge : 1 ≤ 2 ^ r + 1 := Nat.le_add_left 1 (2 ^ r)
      calc (2 ^ r + 1) ^ 3 = (2 ^ r + 1) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (2 ^ r + 1) ^ 3 * (2 ^ r + 1) := Nat.mul_le_mul_left _ hge
        _ = (2 ^ r + 1) ^ 4 := by ring
    exact lt_of_le_of_lt (by omega : cnfSize (binaryPHP r) ≤ 12202 * (2 ^ r + 1) ^ 4)
      (ef_plus_cnf_lt_pow r)
  have hc_lt : c < 2 ^ c := Nat.lt_two_pow_self
  have hq_lt : q.size < 2 ^ (c + d * (4 * r + 18) + 1) := by
    have hpow : (cnfSize (binaryPHP r)) ^ d ≤ (2 ^ (4 * r + 18)) ^ d :=
      Nat.pow_le_pow_left (Nat.le_of_lt hcnf) d
    calc q.size ≤ c * (cnfSize (binaryPHP r)) ^ d := hq
      _ ≤ c * (2 ^ (4 * r + 18)) ^ d := Nat.mul_le_mul_left c hpow
      _ < 2 ^ c * (2 ^ (4 * r + 18)) ^ d :=
          Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ = 2 ^ (c + d * (4 * r + 18)) := by rw [← pow_mul, mul_comm (4 * r + 18) d, ← pow_add]
      _ ≤ 2 ^ (c + d * (4 * r + 18) + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : (c + d * (4 * r + 18) + 1) * (64 * r) ≤ 2 ^ r := by
    have h1 : c + d * (4 * r + 18) + 1 ≤ (c + 7 * d + 2) * r := by
      have h18 : 4 * r + 18 ≤ 7 * r := by omega
      have hdm : d * (4 * r + 18) ≤ d * (7 * r) := Nat.mul_le_mul_left d h18
      have hcr : c ≤ c * r := Nat.le_mul_of_pos_right c (by omega)
      calc c + d * (4 * r + 18) + 1
          ≤ c * r + d * (7 * r) + 2 * r := by omega
        _ = (c + 7 * d + 2) * r := by ring
    calc (c + d * (4 * r + 18) + 1) * (64 * r)
        ≤ ((c + 7 * d + 2) * r) * (64 * r) := Nat.mul_le_mul_right _ h1
      _ = (64 * (c + 7 * d + 2)) * r ^ 2 := by ring
      _ ≤ r * r ^ 2 := Nat.mul_le_mul_right _ hrB
      _ = r ^ 3 := by ring
      _ ≤ 2 ^ r := cube_le_two_pow_from_ten r hr10
  have hdiv : c + d * (4 * r + 18) + 1 ≤ 2 ^ r / (64 * r) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have hlow : 2 ^ (c + d * (4 * r + 18) + 1) ≤ q.size :=
    le_trans (Nat.pow_le_pow_right (by decide) hdiv) (binaryPHP_dag_size_lower (by omega) q)
  omega

end RhoFloor.RazborovPichUnprovabilityFloor
