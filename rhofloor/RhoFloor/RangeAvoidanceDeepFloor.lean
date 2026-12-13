module

public import RhoFloor.RazborovPichUnprovabilityFloor
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Deep Range Avoidance (`Avoid`), Korten Stretch Amplification, `dWPHP`, Explicit Constructions, and Bitcoin `secp256k1` Sparse-Image Avoidance

This module deepens `RhoFloor.RangeAvoidance` into a full pure-symbolic theory of Range Avoidance
(`Avoid`) directly over `Cslib` De Morgan fan-in-2 Boolean circuits (`BoolCircuit`) and Bitcoin's
elliptic curve `secp256k1`:

1. **Section 1 — Korten's Tree-Composition Stretch Amplification (`Avoid` `m → 2m` / `m → m + 1` ↔
   Arbitrary Stretch `Avoid` `m → 2 ^ k * m`):**
   * Formalizes stretching circuit instances (`StretchCircuit m N`), non-uniform avoidance solvers
     (`AvoidSolver m N`), and oracle reductions (`OracleAvoid`).
   * Constructively builds Korten's depth-`k` binary composition tree circuit
     `composeTreeCircuit f k : BoolCircuit m (2 ^ k * m)` of exact gate count `(2 ^ k - 1) * f.size`
     and its constructive bottom-up witness extractor `evalTreeAvoid`, proving
     **Korten's Binary Tree Stretch-Amplification Theorem (`korten_tree_stretch_amplification`)**:
     any `2 ^ k * m`-stretch `Avoid` oracle together with a sound-and-complete preimage oracle for
     `f : BoolCircuit m (2 * m)` constructs an explicit string avoiding `f` using `1` `Avoid` query
     (on a circuit of size `(2 ^ k - 1) * f.size`) and at most `2 ^ k - 1` preimage queries.
   * Constructively builds the single-bit iterated chain circuit
     `composeChainCircuit g t : BoolCircuit m (m + t)` of exact gate count `t * g.size` and
     `evalChainAvoid`, proving `korten_single_bit_to_exp_amplification` (reducing single-bit
     `m → m + 1` `Avoid` to exponential `m → 2 ^ k * m` `Avoid` with circuit size
     `(2 ^ k - 1) * m * g.size` and at most `(2 ^ k - 1) * m` preimage queries).
   * Proves the converse prefix-projection weakening (`avoid_prefix_projection`,
     `avoid_from_doubling_solver`, `avoid_from_single_bit_solver`): any `2 * m`-stretch or
     `(m + 1)`-stretch `Avoid` solver immediately avoids ANY exponentially stretching generator
     `G : BoolCircuit m (2 ^ k * m)` in `1` query and `0` extra gates.
   * Proves the empty-range cardinality and density lower bounds (`card_avoiding_ge`,
     `avoiding_density_ge`): every `BoolCircuit m N` leaves at least `2 ^ N - 2 ^ m` avoiding
     strings (density `≥ 1 - 2 ^ m / 2 ^ N`).

2. **Section 2 — Dual Weak Pigeonhole Principle (`dWPHP`) ↔ `Avoid` & Propositional Proof Complexity:**
   * Formalizes `DualWeakPHP m N` and proves the exact characterization
     `dWPHP_iff_lt : DualWeakPHP m N ↔ m < N` (with unconditional `dWPHP_holds`).
   * Constructs the explicit propositional Tseitin CNF encodings `preimageCNF C y` (for a single
     target `y`) and `dWPHPCNF C` (asserting surjectivity of `C : BoolCircuit m N` onto `{0, 1}^N`),
     proving `preimageCNF_unsat_iff_avoidsRange` and `dWPHPCNF_unsat_iff_exists_avoid`.
   * Proves `resProof_mapVars` (size-preserving variable relabeling of `Resolution` proofs) and
     `avoid_witness_refutes_surjectivity`: any `Avoid` witness `y` gives an explicit semantic
     refutation of `dWPHPCNF C` and lifts any `Resolution` refutation of `preimageCNF C y` with
     identical size into a `Resolution` refutation of `dWPHPCNF C`. Also connects directly to
     `RazborovPichUnprovabilityFloor.circuitEvalCNF` and `PRGAvoidProofSystem`.
   * Proves the **Non-Naturality Bridge (`singleton_avoid_useful_constructive_not_large`,
     `avoid_does_not_require_largeness`)**: the singleton witness property `f = unpackTruthTable y`
     extracted from a single `Avoid` witness `y` is Useful against size `s` and Constructive in
     size `2 * 2 ^ ℓ + 1`, yet has support cardinality `1` (density `2 ^ -(2 ^ ℓ)`), strictly
     failing Razborov–Rudich Largeness and evading the PRF distinguisher barrier even when secure
     PRFs rule out every `NaturalProofs.IsNaturalProperty` and `IsProofNatural` system.

3. **Section 3 — Korten's Unified Explicit Constructions (`APEPP`): Hard Truth Tables, Valiant
   Matrix Rigidity & Bipartite Ramsey Matrices from `Avoid`:**
   * **(3a) Explicit Hard Truth Tables (`exists_universal_truthTableGen_shannon`,
     `avoid_universal_gen_beats_shannon`):** constructs stretching truth-table generators from
     `RangeAvoidance.CircuitCode` and `MetaComplexityOWFFloor.MultiCircuitCode`, proving that
     avoiding any size-`(2 ^ ℓ / (4 * ℓ))` truth-table generator yields an explicit Boolean function
     requiring strictly more than `2 ^ ℓ / (4 * ℓ)` `Cslib` De Morgan gates (and `> 1024` at `ℓ = 16`).
   * **(3b) Valiant's Matrix Rigidity over `𝔽₂` (`HasRankLe`, `hasRankLe_iff_rank_le`,
     `matrixHammingDist`, `IsRigidMatrix`, `exists_rigid_matrix_f2`,
     `exists_linear_rank_quadratic_rigid_matrix_f2`, `avoid_rigidity_gen_yields_rigid_matrix`,
     `exists_stretching_rigidity_gen`):** proves the exact equivalence between low-rank outer-product
     factorizations and Mathlib's `Matrix.rank`, proves Valiant's counting existence theorem via
     `Compression.card_recovered_le` (including an unconditional `(N / 4, N ^ 2 / 16)` linear-rank,
     quadratic-sparsity rigid matrix over `𝔽₂` for every `N ≥ 1`), and proves Korten's `Avoid` →
     explicit rigid matrix reduction.
   * **(3c) Bipartite Ramsey Matrices (`HasMonoSubmatrix`, `IsBipartiteRamsey`,
     `card_nonRamsey_le`, `exists_bipartite_ramsey`, `exists_erdos_bipartite_ramsey`,
     `avoid_ramsey_gen_yields_ramsey`, `exists_stretching_ramsey_gen`):** proves exact counting
     existence (including the Erdős `k = 2 * t + 1` logarithmic bound at `N = 2 ^ t`) and Korten's
     `Avoid` → explicit bipartite Ramsey reduction.

4. **Section 4 — Bitcoin `secp256k1` Concrete Sparse-Image Avoidance & Goldreich–Levin PRG Duality:**
   * Proves `secp256k1_scalarMulG_sparse_range`: `RandomSelfRedCircuit.scalarMulGCircuit` covers
     exactly `Secp256k1.n < 2 ^ 256` out of `2 ^ 513` bitstrings (`< 2 ^ -257` density), leaving
     `2 ^ 513 - Secp256k1.n ≥ 2 ^ 513 - 2 ^ 256` avoiding strings, and exhibits the concrete
     symbolically certified off-curve witness `secp256k1OffCurveZeroBits` (`x = 0, y = 0`, where
     `0 ^ 2 ≠ 0 ^ 3 + 7 mod p`).
   * Proves `secp256k1_gl_prg_sparse_range`: `MetaComplexityOWFFloor.secp256k1GLPRGCircuit` covers
     exactly `Secp256k1.n * 2 ^ 256 < 2 ^ 512` out of `2 ^ 770` bitstrings (`< 2 ^ -258` density),
     with concrete avoiding witness `secp256k1GLOffCurveBits`.
   * Proves **Structured `secp256k1` PRG Avoidance = PRG Distinguishing
     (`secp256k1_gl_prg_avoidance_duality`, `secp256k1_exact_avoidance_certifier_solves_ecdlp`)**:
     any `BoolCircuit 770 1` certifying avoidance of `secp256k1GLPRGCircuit` on a `num / den`
     fraction of structured `(k • G, r, b)` triples breaks Bitcoin's Goldreich–Levin PRG with
     exact gap `secpGLAdv T = secpGLStructuredDensity T` and triggers ECDLP key recovery via
     `MetaComplexityOWFFloor` and `HardnessRandomnessFloor`.
   * Proves **Algebraic-Skeleton Range-Avoidance Duality
     (`algebraic_skeleton_avoidance_iff_circuit_lb`, `exists_exact_skeletonEvalGen`,
     `secp256k1_skeleton_avoidance_gives_ecdlp_bit_floor`)**: for any fixed witness skeleton
     `S : Fin N → Bits m` and target `f : Bits m → Bool`, avoiding a skeleton evaluation generator
     `G_{S, s}` implies `CircuitLowerBoundStmt m s f`, and on surjective skeletons (including full
     truth tables) is an exact equivalence.
-/

@[expose] public section

namespace RhoFloor.RangeAvoidanceDeepFloor

open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.Compression
open RhoFloor.NaturalProofs
open RhoFloor.RangeAvoidance
open RhoFloor.RandomSelfRed
open RhoFloor.RandomSelfRedCircuit
open RhoFloor.GoldreichLevin
open RhoFloor.HardnessRandomnessFloor hiding Bits
open RhoFloor.MetaComplexityOWFFloor
open RhoFloor.ResolutionProofFloor
open RhoFloor.RazborovPichUnprovabilityFloor
open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Shared Circuit-Synthesis & Vector-Slicing Helpers -/

/-- Zero-gate output-width cast along a propositional equality `a = b`. -/
def castOutputs {m a b : ℕ} (h : a = b) (C : BoolCircuit m a) : BoolCircuit m b :=
  C.comapOutputs (Fin.cast h.symm)

@[simp] theorem castOutputs_size {m a b : ℕ} (h : a = b) (C : BoolCircuit m a) :
    (castOutputs h C).size = C.size := rfl

@[simp] theorem castOutputs_eval {m a b : ℕ} (h : a = b) (C : BoolCircuit m a)
    (x : Bits m) (i : Fin b) :
    evalBool (castOutputs h C) x i = evalBool C x (Fin.cast h.symm i) := rfl

/-- Left `N`-bit half of a `2 * N`-bit vector. -/
def halfLeft {N : ℕ} (z : Bits (2 * N)) : Bits N :=
  fun i => z ⟨i.val, by omega⟩

/-- Right `N`-bit half of a `2 * N`-bit vector. -/
def halfRight {N : ℕ} (z : Bits (2 * N)) : Bits N :=
  fun i => z ⟨N + i.val, by omega⟩

/-- Join two `N`-bit halves into a `2 * N`-bit vector. -/
def joinHalves {N : ℕ} (a b : Bits N) : Bits (2 * N) :=
  fun i => if h : i.val < N then a ⟨i.val, h⟩ else b ⟨i.val - N, by omega⟩

@[simp] theorem halfLeft_joinHalves {N : ℕ} (a b : Bits N) :
    halfLeft (joinHalves a b) = a := by
  funext i
  simp [halfLeft, joinHalves, i.isLt]

@[simp] theorem halfRight_joinHalves {N : ℕ} (a b : Bits N) :
    halfRight (joinHalves a b) = b := by
  funext i
  have hnot : ¬ (N + i.val < N) := by omega
  simp [halfRight, joinHalves, hnot]

@[simp] theorem joinHalves_halfLeft_halfRight {N : ℕ} (z : Bits (2 * N)) :
    joinHalves (halfLeft z) (halfRight z) = z := by
  funext i
  unfold joinHalves halfLeft halfRight
  split_ifs with h
  · rfl
  · congr 1
    ext
    dsimp
    omega

/-- Extract the `i`-th `m`-bit block of an `(n * m)`-bit vector. -/
def getBlock {n m : ℕ} (y : Bits (n * m)) (i : Fin n) : Bits m :=
  fun j => y ⟨i.val * m + j.val, by
    have hi : i.val + 1 ≤ n := i.isLt
    have hj : j.val < m := j.isLt
    nlinarith⟩

/-- Pack `n` blocks of width `m` into an `(n * m)`-bit vector. -/
def packBlocks {n m : ℕ} (bs : Fin n → Bits m) : Bits (n * m) :=
  fun idx =>
    if hm : 0 < m then
      bs ⟨idx.val / m, Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ idx.isLt)⟩
        ⟨idx.val % m, Nat.mod_lt _ hm⟩
    else
      False.elim (by
        have hlt := idx.isLt
        have hm0 : m = 0 := by omega
        subst hm0
        simp at hlt)

theorem getBlock_packBlocks {n m : ℕ} (bs : Fin n → Bits m) :
    getBlock (packBlocks bs) = bs := by
  funext i j
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 => by have := j.isLt; omega)
  unfold getBlock packBlocks
  simp only [hm, ↓reduceDIte]
  have hdiv : (i.val * m + j.val) / m = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * m + j.val) % m = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1 <;> ext <;> assumption

theorem packBlocks_getBlock {n m : ℕ} (y : Bits (n * m)) :
    packBlocks (getBlock y) = y := by
  funext idx
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hlt := idx.isLt
    subst hm0
    simp at hlt
  unfold packBlocks getBlock
  simp only [hm, ↓reduceDIte]
  congr 1
  ext
  dsimp
  have h := Nat.div_add_mod idx.val m
  linarith

theorem getBlock_injective {n m : ℕ} : Function.Injective (@getBlock n m) := by
  intro y₁ y₂ h
  calc y₁ = packBlocks (getBlock y₁) := (packBlocks_getBlock y₁).symm
    _ = packBlocks (getBlock y₂) := by rw [h]
    _ = y₂ := packBlocks_getBlock y₂

/-- Synthesize a `Cslib` multi-output `BoolCircuit m n` computing any finite function
`f : Bits m → Bits n`, with gate count at most `n * lookupTableSizeBound m`. -/
private theorem exists_multi_boolCircuit {m n : ℕ} (f : Bits m → Bits n) :
    ∃ C : BoolCircuit m n, C.size ≤ n * lookupTableSizeBound m ∧ ∀ x : Bits m, evalBool C x = f x := by
  induction n with
  | zero =>
    refine ⟨Circuit.wiring Boolean.signature Fin.elim0, by simp, fun _ => funext fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨C0, hC0_sz, hC0_ev⟩ := ih (fun x i => f x i.castSucc)
    obtain ⟨Cl, hCl_ev, hCl_sz⟩ := exists_lookupTableCircuit (fun x => f x (Fin.last k))
    refine ⟨C0.append Cl, ?_, fun x => ?_⟩
    · simp only [Circuit.size_append, Nat.succ_mul]
      omega
    · funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [evalBool, Circuit.eval_append, Fin.append_right_eq_snoc] using congrFun (hCl_ev x) 0
      · simpa [evalBool, Circuit.eval_append, Fin.append_right_eq_snoc] using congrFun (hC0_ev x) i


/-! ## Section 1 — Korten's Tree-Composition Stretch Amplification & Density Lower Bounds -/

/-- A stretching `Cslib` Boolean circuit instance for `Avoid`: maps `m` input bits to `N` output
bits with `m < N`. -/
structure StretchCircuit (m N : ℕ) where
  circuit : BoolCircuit m N
  stretches : m < N

/-- A deterministic solver for `(m → N)` Range Avoidance: given any `BoolCircuit m N`, outputs a
string in `{0, 1}^N` avoiding its range. -/
structure AvoidSolver (m N : ℕ) where
  solve : BoolCircuit m N → Bits N
  avoids : ∀ G : BoolCircuit m N, AvoidsRange G (solve G)

/-- A sound-and-complete preimage oracle (NP witness finder) for a circuit `f : BoolCircuit m k`:
returning `some x` certifies `evalBool f x = z`; returning `none` certifies `AvoidsRange f z`. -/
structure PreimageOracle {m k : ℕ} (f : BoolCircuit m k) where
  invert : Bits k → Option (Bits m)
  sound : ∀ z x, invert z = some x → evalBool f x = z
  complete : ∀ z, invert z = none → AvoidsRange f z

/-- Oracle-based reduction to `Avoid`: packages a verified avoiding output string together with
the exact query-cost and maximum-queried-circuit-size telemetry reported by the constructive
reduction that produced it (e.g. `avoidFromShorterSolver`, `korten_tree_stretch_amplification`,
and `korten_single_bit_to_exp_amplification`). -/
structure OracleAvoid (m N : ℕ) (G : BoolCircuit m N) where
  witness : Bits N
  avoids : AvoidsRange G witness
  avoidQueries : ℕ
  preimageQueries : ℕ
  maxQueriedCircuitSize : ℕ

/-! ### 1A. Prefix-Projection Weakening & Cardinality / Density Lower Bounds -/

/-- **Prefix-Projection Weakening (`avoid_prefix_projection`):**
If `N₁ ≤ N₂` and `y₁ : Bits N₁` avoids the `N₁`-bit prefix projection
`G.comapOutputs (Fin.castLE h)` of `G : BoolCircuit m N₂`, then **every** `N₂`-bit extension `y₂`
agreeing with `y₁` on its first `N₁` bits avoids `G`. -/
theorem avoid_prefix_projection {m N₁ N₂ : ℕ} (h : N₁ ≤ N₂)
    (G : BoolCircuit m N₂) (y₁ : Bits N₁) (y₂ : Bits N₂)
    (hpref : ∀ i : Fin N₁, y₂ (Fin.castLE h i) = y₁ i)
    (hAvoid : AvoidsRange (G.comapOutputs (Fin.castLE h)) y₁) :
    AvoidsRange G y₂ := by
  intro x hx
  apply hAvoid x
  funext i
  change evalBool G x (Fin.castLE h i) = y₁ i
  rw [hx, hpref i]

/-- Zero-pad an `N₁`-bit string to length `N₂` (`N₁ ≤ N₂`). -/
def padZeros {N₁ N₂ : ℕ} (y₁ : Bits N₁) : Bits N₂ :=
  fun i => if hi : i.val < N₁ then y₁ ⟨i.val, hi⟩ else false

/-- Any `AvoidSolver m N₁` solves `Avoid` for every longer-stretch `G : BoolCircuit m N₂`
(`N₁ ≤ N₂`) in `1` oracle query, `0` preimage queries, and `0` additional gates. -/
def avoidFromShorterSolver {m N₁ N₂ : ℕ} (h : N₁ ≤ N₂)
    (O : AvoidSolver m N₁) (G : BoolCircuit m N₂) : OracleAvoid m N₂ G where
  witness := padZeros (O.solve (G.comapOutputs (Fin.castLE h)))
  avoids := by
    apply avoid_prefix_projection h G (O.solve (G.comapOutputs (Fin.castLE h)))
    · intro i
      simp [padZeros, i.isLt]
    · exact O.avoids _
  avoidQueries := 1
  preimageQueries := 0
  maxQueriedCircuitSize := G.size

/-- Any doubling-stretch `AvoidSolver m (2 * m)` immediately produces an explicit string avoiding
ANY exponentially stretching generator `G : BoolCircuit m (2 ^ k * m)` (`1 ≤ k`) in `1` query and
`0` extra gates. -/
theorem avoid_from_doubling_solver {m k : ℕ} (hk : 1 ≤ k)
    (O : AvoidSolver m (2 * m)) (G : BoolCircuit m (2 ^ k * m)) :
    ∃ res : OracleAvoid m (2 ^ k * m) G,
      res.avoidQueries = 1 ∧ res.preimageQueries = 0 ∧ res.maxQueriedCircuitSize = G.size := by
  have hle : 2 * m ≤ 2 ^ k * m := by
    have hpow : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact Nat.mul_le_mul_right m hpow
  exact ⟨avoidFromShorterSolver hle O G, rfl, rfl, rfl⟩

/-- Any single-bit-stretch `AvoidSolver m (m + 1)` immediately produces an explicit string avoiding
ANY stretching generator `G : BoolCircuit m N` (`m < N`) in `1` query and `0` extra gates. -/
theorem avoid_from_single_bit_solver {m N : ℕ} (h : m < N)
    (O : AvoidSolver m (m + 1)) (G : BoolCircuit m N) :
    ∃ res : OracleAvoid m N G,
      res.avoidQueries = 1 ∧ res.preimageQueries = 0 ∧ res.maxQueriedCircuitSize = G.size :=
  ⟨avoidFromShorterSolver h O G, rfl, rfl, rfl⟩

/-- Set of all `N`-bit strings avoiding the range of `G : BoolCircuit m N`. -/
noncomputable def avoidingSet {m N : ℕ} (G : BoolCircuit m N) : Finset (Bits N) :=
  open Classical in
  Finset.univ.filter fun y : Bits N => AvoidsRange G y

theorem mem_avoidingSet {m N : ℕ} (G : BoolCircuit m N) (y : Bits N) :
    y ∈ avoidingSet G ↔ AvoidsRange G y := by
  unfold avoidingSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Exact Partition of `{0, 1}^N` into Range and Avoiding Set:**
`(avoidingSet G).card + (Finset.univ.image (evalBool G)).card = 2 ^ N`. -/
theorem card_avoidingSet_add_card_range {m N : ℕ} (G : BoolCircuit m N) :
    (avoidingSet G).card + (Finset.univ.image (evalBool G)).card = 2 ^ N := by
  classical
  have hunion : avoidingSet G ∪ Finset.univ.image (evalBool G) = Finset.univ := by
    ext y
    simp only [Finset.mem_union, Finset.mem_univ, mem_avoidingSet, Finset.mem_image, true_and,
      iff_true]
    by_cases h : ∃ x : Bits m, evalBool G x = y
    · exact Or.inr h
    · left
      intro x hx
      exact h ⟨x, hx⟩
  have hdisj : Disjoint (avoidingSet G) (Finset.univ.image (evalBool G)) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [mem_avoidingSet] at hy₁
    rcases Finset.mem_image.mp hy₂ with ⟨x, _, hx⟩
    exact hy₁ x hx
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- **Empty-Range / Cardinality Lower Bound (`card_avoiding_ge`):**
Any `BoolCircuit m N` leaves at least `2 ^ N - 2 ^ m` avoiding strings in `{0, 1}^N`. -/
theorem card_avoiding_ge {m N : ℕ} (G : BoolCircuit m N) :
    2 ^ N - 2 ^ m ≤ (avoidingSet G).card := by
  have hpart := card_avoidingSet_add_card_range G
  have himg : (Finset.univ.image (evalBool G)).card ≤ 2 ^ m := by
    calc (Finset.univ.image (evalBool G)).card
        ≤ (Finset.univ : Finset (Bits m)).card := Finset.card_image_le
      _ = 2 ^ m := by simp [Fintype.card_bool, Fintype.card_fin]
  omega

/-- **Density Lower Bound (`avoiding_density_ge`):**
The fraction of strings avoiding `G : BoolCircuit m N` is at least `1 - 2 ^ m / 2 ^ N`
(equivalently `1 - 2 ^ -(N - m)` when `m ≤ N`). -/
theorem avoiding_density_ge {m N : ℕ} (G : BoolCircuit m N) :
    (1 : ℝ) - (2 ^ m : ℝ) / (2 ^ N : ℝ) ≤ ((avoidingSet G).card : ℝ) / (2 ^ N : ℝ) := by
  have hpos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  have hpart : ((avoidingSet G).card : ℝ) + ((Finset.univ.image (evalBool G)).card : ℝ) =
      (2 ^ N : ℝ) := by
    exact_mod_cast card_avoidingSet_add_card_range G
  have himg : ((Finset.univ.image (evalBool G)).card : ℝ) ≤ (2 ^ m : ℝ) := by
    have hnat : (Finset.univ.image (evalBool G)).card ≤ 2 ^ m := by
      calc (Finset.univ.image (evalBool G)).card
          ≤ (Finset.univ : Finset (Bits m)).card := Finset.card_image_le
        _ = 2 ^ m := by simp [Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast hnat
  rw [sub_le_iff_le_add]
  have hnum : (2 ^ N : ℝ) ≤ ((avoidingSet G).card : ℝ) + (2 ^ m : ℝ) := by linarith
  calc (1 : ℝ) = (2 ^ N : ℝ) / (2 ^ N : ℝ) := (div_self (ne_of_gt hpos)).symm
    _ ≤ (((avoidingSet G).card : ℝ) + (2 ^ m : ℝ)) / (2 ^ N : ℝ) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hpos)
    _ = ((avoidingSet G).card : ℝ) / (2 ^ N : ℝ) + (2 ^ m : ℝ) / (2 ^ N : ℝ) :=
          add_div _ _ _

/-! ### 1B. Korten's Depth-`k` Binary Tree Composition (`composeTreeCircuit` & `evalTreeAvoid`) -/

/-- **Korten's Binary Composition Tree Circuit (`composeTreeCircuit`):**
Given a doubling-stretch circuit `f : BoolCircuit m (2 * m)`, builds the complete depth-`k`
binary composition tree `BoolCircuit m (2 ^ k * m)` applying `f` at every internal node.
Its exact gate count is `(2 ^ k - 1) * f.size`. -/
def composeTreeCircuit {m : ℕ} (f : BoolCircuit m (2 * m)) :
    (k : ℕ) → BoolCircuit m (2 ^ k * m)
  | 0 => castOutputs (by simp) (Circuit.id Boolean.signature m)
  | k + 1 =>
    let sub := composeTreeCircuit f k
    let subL : BoolCircuit (2 * m) (2 ^ k * m) := sub.mapInputs fun i => ⟨i.val, by omega⟩
    let subR : BoolCircuit (2 * m) (2 ^ k * m) := sub.mapInputs fun i => ⟨m + i.val, by omega⟩
    castOutputs (by ring) ((subL.append subR).comp f)

/-- Exact gate count of `composeTreeCircuit f k`: `(2 ^ k - 1) * f.size`. -/
theorem composeTreeCircuit_size {m : ℕ} (f : BoolCircuit m (2 * m)) (k : ℕ) :
    (composeTreeCircuit f k).size = (2 ^ k - 1) * f.size := by
  induction k with
  | zero => simp [composeTreeCircuit]
  | succ k ih =>
    simp only [composeTreeCircuit, castOutputs_size, Circuit.size_comp, Circuit.size_append,
      Circuit.mapInputs_size, ih]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hpow
    have hr' : 2 ^ k = r + 1 := by omega
    rw [pow_succ', hr']
    simp only [Nat.add_sub_cancel]
    have h2 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    rw [h2]
    ring

/-- Functional leaf specification of the depth-`k` binary composition tree on input `x : Bits m`. -/
def treeEvalBlocks {m : ℕ} (f : Bits m → Bits (2 * m)) :
    (k : ℕ) → Bits m → Fin (2 ^ k) → Bits m
  | 0, x, _ => x
  | k + 1, x, idx =>
    if h : idx.val < 2 ^ k then
      treeEvalBlocks f k (halfLeft (f x)) ⟨idx.val, h⟩
    else
      treeEvalBlocks f k (halfRight (f x)) ⟨idx.val - 2 ^ k, by
        have hlt : idx.val < 2 * 2 ^ k := by simpa only [pow_succ'] using idx.isLt
        omega⟩

/-- Exact block-wise evaluation of `composeTreeCircuit f k`. -/
theorem composeTreeCircuit_eval_blocks {m : ℕ} (f : BoolCircuit m (2 * m)) :
    ∀ (k : ℕ) (x : Bits m),
      getBlock (evalBool (composeTreeCircuit f k) x) = treeEvalBlocks (evalBool f) k x
  | 0, x => by
    funext idx j
    simp [getBlock, composeTreeCircuit, castOutputs, evalBool, treeEvalBlocks]
  | k + 1, x => by
    funext idx j
    have hj : j.val < m := j.isLt
    have hprevL := composeTreeCircuit_eval_blocks f k (halfLeft (evalBool f x))
    have hprevR := composeTreeCircuit_eval_blocks f k (halfRight (evalBool f x))
    unfold getBlock composeTreeCircuit treeEvalBlocks
    dsimp only
    rw [castOutputs_eval]
    simp only [evalBool, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs]
    split_ifs with hidx
    · have hlt : idx.val * m + j.val < 2 ^ k * m := by
        have h1 : idx.val + 1 ≤ 2 ^ k := hidx
        nlinarith
      have hcast :
          (Fin.cast (by ring : 2 ^ (k + 1) * m = 2 ^ k * m + 2 ^ k * m)
            ⟨idx.val * m + j.val, by
              have h1 : idx.val + 1 ≤ 2 ^ (k + 1) := idx.isLt
              nlinarith⟩) =
          Fin.castAdd (2 ^ k * m) ⟨idx.val * m + j.val, hlt⟩ := by
        ext; rfl
      rw [hcast, Fin.append_left]
      have harg : (evalBool f x ∘ fun i : Fin m => (⟨i.val, by omega⟩ : Fin (2 * m))) =
          halfLeft (evalBool f x) := rfl
      change evalBool (composeTreeCircuit f k)
          (evalBool f x ∘ fun i : Fin m => (⟨i.val, by omega⟩ : Fin (2 * m)))
          ⟨idx.val * m + j.val, hlt⟩ = _
      rw [harg]
      exact congrFun (congrFun hprevL ⟨idx.val, hidx⟩) j
    · have hge : 2 ^ k * m ≤ idx.val * m + j.val := by
        have h1 : 2 ^ k ≤ idx.val := Nat.le_of_not_lt hidx
        nlinarith
      have hsublt : (idx.val - 2 ^ k) * m + j.val < 2 ^ k * m := by
        have h1 : idx.val < 2 * 2 ^ k := by simpa only [pow_succ'] using idx.isLt
        have h2 : idx.val - 2 ^ k + 1 ≤ 2 ^ k := by omega
        nlinarith
      have hsubeq : 2 ^ k * m + ((idx.val - 2 ^ k) * m + j.val) = idx.val * m + j.val := by
        have h1 : 2 ^ k ≤ idx.val := Nat.le_of_not_lt hidx
        have hmul : 2 ^ k * m + (idx.val - 2 ^ k) * m = idx.val * m := by
          rw [← Nat.add_mul, Nat.add_sub_of_le h1]
        omega
      have hcast :
          (Fin.cast (by ring : 2 ^ (k + 1) * m = 2 ^ k * m + 2 ^ k * m)
            ⟨idx.val * m + j.val, by
              have h1 : idx.val + 1 ≤ 2 ^ (k + 1) := idx.isLt
              nlinarith⟩) =
          Fin.natAdd (2 ^ k * m) ⟨(idx.val - 2 ^ k) * m + j.val, hsublt⟩ := by
        ext
        simp only [Fin.val_cast, Fin.val_natAdd]
        exact hsubeq.symm
      rw [hcast, Fin.append_right]
      have harg : (evalBool f x ∘ fun i : Fin m => (⟨m + i.val, by omega⟩ : Fin (2 * m))) =
          halfRight (evalBool f x) := rfl
      change evalBool (composeTreeCircuit f k)
          (evalBool f x ∘ fun i : Fin m => (⟨m + i.val, by omega⟩ : Fin (2 * m)))
          ⟨(idx.val - 2 ^ k) * m + j.val, hsublt⟩ = _
      rw [harg]
      exact congrFun (congrFun hprevR ⟨idx.val - 2 ^ k, by
        have hlt : idx.val < 2 * 2 ^ k := by simpa only [pow_succ'] using idx.isLt
        omega⟩) j

/-- **Bottom-Up Tree-Pairing Invariant:**
Every adjacent leaf pair `(2 * i, 2 * i + 1)` at depth `k + 1` equals `f` evaluated on the `i`-th
leaf at depth `k`. -/
theorem treeEvalBlocks_bottom_up {m : ℕ} (f : Bits m → Bits (2 * m)) :
    ∀ (k : ℕ) (x : Bits m) (i : Fin (2 ^ k)),
      joinHalves
        (treeEvalBlocks f (k + 1) x ⟨2 * i.val, by rw [pow_succ']; omega⟩)
        (treeEvalBlocks f (k + 1) x ⟨2 * i.val + 1, by rw [pow_succ']; omega⟩) =
      f (treeEvalBlocks f k x i)
  | 0, x, i => by
    simp [treeEvalBlocks]
  | k + 1, x, i => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hi_lt : i.val < 2 * 2 ^ k := hpow ▸ i.isLt
    unfold treeEvalBlocks
    by_cases hi : i.val < 2 ^ k
    · have h2l : 2 * i.val < 2 ^ (k + 1) := by omega
      have h2r : 2 * i.val + 1 < 2 ^ (k + 1) := by omega
      simp only [hi, h2l, h2r, ↓reduceDIte]
      exact treeEvalBlocks_bottom_up f k (halfLeft (f x)) ⟨i.val, hi⟩
    · have h2l : ¬ (2 * i.val < 2 ^ (k + 1)) := by omega
      have h2r : ¬ (2 * i.val + 1 < 2 ^ (k + 1)) := by omega
      simp only [hi, h2l, h2r, ↓reduceDIte]
      have hl_eq : (⟨2 * i.val - 2 ^ (k + 1), by omega⟩ : Fin (2 ^ (k + 1))) =
        ⟨2 * (i.val - 2 ^ k), by omega⟩ := by
        ext; dsimp; omega
      have hr_eq : (⟨2 * i.val + 1 - 2 ^ (k + 1), by omega⟩ : Fin (2 ^ (k + 1))) =
        ⟨2 * (i.val - 2 ^ k) + 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hl_eq, hr_eq]
      exact treeEvalBlocks_bottom_up f k (halfRight (f x)) ⟨i.val - 2 ^ k, by omega⟩

/-- Adjacent pair `(bs (2 * i), bs (2 * i + 1))` at level `k + 1`. -/
def adjacentPair {k m : ℕ} (bs : Fin (2 ^ (k + 1)) → Bits m) (i : Fin (2 ^ k)) : Bits (2 * m) :=
  joinHalves
    (bs ⟨2 * i.val, by rw [pow_succ']; omega⟩)
    (bs ⟨2 * i.val + 1, by rw [pow_succ']; omega⟩)

/-- Scan the `2 ^ k` adjacent sibling pairs at level `k + 1` for the first pair with no preimage
under `inv`. -/
def findMissingPair {k m : ℕ} (inv : Bits (2 * m) → Option (Bits m))
    (bs : Fin (2 ^ (k + 1)) → Bits m) : Option (Fin (2 ^ k)) :=
  (List.finRange (2 ^ k)).find? fun i => (inv (adjacentPair bs i)).isNone

/-- Constructive bottom-up tree-climbing witness extractor (`evalTreeAvoidBlocks`):
returns `(some z, queriesUsed)` where `z : Bits (2 * m)` avoids `f` whenever `bs` avoids the
depth-`k` binary composition tree. -/
def evalTreeAvoidBlocks {m : ℕ} (inv : Bits (2 * m) → Option (Bits m)) :
    (k : ℕ) → (Fin (2 ^ k) → Bits m) → Option (Bits (2 * m)) × ℕ
  | 0, _ => (none, 0)
  | k + 1, bs =>
    match findMissingPair inv bs with
    | some i => (some (adjacentPair bs i), 2 ^ k)
    | none =>
      let parents : Fin (2 ^ k) → Bits m := fun i =>
        match inv (adjacentPair bs i) with
        | some u => u
        | none => fun _ => false
      let recRes := evalTreeAvoidBlocks inv k parents
      (recRes.1, 2 ^ k + recRes.2)

/-- Top-level tree-avoidance witness extractor taking a flat `(2 ^ k * m)`-bit string `y`. -/
def evalTreeAvoid {m : ℕ} (inv : Bits (2 * m) → Option (Bits m)) (k : ℕ)
    (y : Bits (2 ^ k * m)) : Option (Bits (2 * m)) × ℕ :=
  evalTreeAvoidBlocks inv k (getBlock y)

theorem evalTreeAvoidBlocks_queries_le {m : ℕ} (inv : Bits (2 * m) → Option (Bits m)) :
    ∀ (k : ℕ) (bs : Fin (2 ^ k) → Bits m), (evalTreeAvoidBlocks inv k bs).2 ≤ 2 ^ k - 1
  | 0, _ => by simp [evalTreeAvoidBlocks]
  | k + 1, bs => by
    unfold evalTreeAvoidBlocks
    cases hfind : findMissingPair inv bs with
    | some i =>
      dsimp only
      rw [pow_succ']
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    | none =>
      dsimp only
      have ih := evalTreeAvoidBlocks_queries_le inv k (fun i =>
        match inv (adjacentPair bs i) with
        | some u => u
        | none => fun _ => false)
      rw [pow_succ']
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

theorem evalTreeAvoidBlocks_sound {m : ℕ} (f : BoolCircuit m (2 * m))
    (Oinv : PreimageOracle f) :
    ∀ (k : ℕ) (bs : Fin (2 ^ k) → Bits m),
      (∀ x : Bits m, treeEvalBlocks (evalBool f) k x ≠ bs) →
      ∃ z : Bits (2 * m),
        (evalTreeAvoidBlocks Oinv.invert k bs).1 = some z ∧ AvoidsRange f z
  | 0, bs, havoid => by
    exfalso
    apply havoid (bs ⟨0, by decide⟩)
    funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    rw [hi]
    rfl
  | k + 1, bs, havoid => by
    unfold evalTreeAvoidBlocks
    cases hfind : findMissingPair Oinv.invert bs with
    | some i =>
      refine ⟨adjacentPair bs i, rfl, ?_⟩
      have hpred := List.find?_some hfind
      have hnone : Oinv.invert (adjacentPair bs i) = none := Option.isNone_iff_eq_none.mp hpred
      exact Oinv.complete _ hnone
    | none =>
      have hall : ∀ i : Fin (2 ^ k), ∃ u : Bits m,
          Oinv.invert (adjacentPair bs i) = some u ∧ evalBool f u = adjacentPair bs i := by
        intro i
        have hnot : (Oinv.invert (adjacentPair bs i)).isNone = false := by
          have hmem : i ∈ List.finRange (2 ^ k) := List.mem_finRange i
          have hf := List.find?_eq_none.mp hfind i hmem
          cases hb : (Oinv.invert (adjacentPair bs i)).isNone with
          | false => rfl
          | true => exact (hf hb).elim
        cases hopt : Oinv.invert (adjacentPair bs i) with
        | none => simp [hopt] at hnot
        | some u => exact ⟨u, rfl, Oinv.sound _ _ hopt⟩
      let parents : Fin (2 ^ k) → Bits m := fun i =>
        match Oinv.invert (adjacentPair bs i) with
        | some u => u
        | none => fun _ => false
      have hpar_eval : ∀ i : Fin (2 ^ k), evalBool f (parents i) = adjacentPair bs i := by
        intro i
        obtain ⟨u, hu_eq, hu_ev⟩ := hall i
        simp only [parents, hu_eq]
        exact hu_ev
      have hpar_avoid : ∀ x : Bits m, treeEvalBlocks (evalBool f) k x ≠ parents := by
        intro x hx
        apply havoid x
        funext idx
        let i : Fin (2 ^ k) := ⟨idx.val / 2, by
          have hlt : idx.val < 2 * 2 ^ k := by simpa only [pow_succ'] using idx.isLt
          omega⟩
        have hpair : adjacentPair (treeEvalBlocks (evalBool f) (k + 1) x) i = adjacentPair bs i := by
          unfold adjacentPair
          rw [treeEvalBlocks_bottom_up (evalBool f) k x i, hx]
          exact hpar_eval i
        by_cases heven : idx.val % 2 = 0
        · have hidx_eq : idx = ⟨2 * i.val, by rw [pow_succ']; omega⟩ := by
            ext; dsimp [i]; omega
          rw [hidx_eq]
          have hL := congrArg halfLeft hpair
          simpa [adjacentPair] using hL
        · have hidx_eq : idx = ⟨2 * i.val + 1, by rw [pow_succ']; omega⟩ := by
            ext; dsimp [i]; omega
          rw [hidx_eq]
          have hR := congrArg halfRight hpair
          simpa [adjacentPair] using hR
      obtain ⟨z, hz_eq, hz_av⟩ := evalTreeAvoidBlocks_sound f Oinv k parents hpar_avoid
      exact ⟨z, hz_eq, hz_av⟩

/-- **Korten's Binary Tree Stretch-Amplification Theorem (`korten_tree_stretch_amplification`):**
Given ANY doubling-stretch circuit `f : BoolCircuit m (2 * m)`, depth `k`, exponential-stretch
oracle `Oexp : AvoidSolver m (2 ^ k * m)`, and preimage oracle `Oinv : PreimageOracle f`:
1. `composeTreeCircuit f k : BoolCircuit m (2 ^ k * m)` has exact size `(2 ^ k - 1) * f.size`.
2. Feeding `y := Oexp.solve (composeTreeCircuit f k)` into `evalTreeAvoid Oinv.invert k y`
   constructively produces an explicit `z : Bits (2 * m)` avoiding `f` using `1` call to `Oexp`
   and at most `2 ^ k - 1` preimage queries to `Oinv`! -/
theorem korten_tree_stretch_amplification {m k : ℕ}
    (f : BoolCircuit m (2 * m))
    (Oexp : AvoidSolver m (2 ^ k * m))
    (Oinv : PreimageOracle f) :
    let y := Oexp.solve (composeTreeCircuit f k)
    ∃ z : Bits (2 * m),
      (evalTreeAvoid Oinv.invert k y).1 = some z ∧
      AvoidsRange f z ∧
      (composeTreeCircuit f k).size = (2 ^ k - 1) * f.size ∧
      (evalTreeAvoid Oinv.invert k y).2 ≤ 2 ^ k - 1 := by
  intro y
  have hav_blocks : ∀ x : Bits m, treeEvalBlocks (evalBool f) k x ≠ getBlock y := by
    intro x hx
    apply Oexp.avoids (composeTreeCircuit f k) x
    apply getBlock_injective
    rw [composeTreeCircuit_eval_blocks, hx]
  obtain ⟨z, hz_eq, hz_av⟩ := evalTreeAvoidBlocks_sound f Oinv k (getBlock y) hav_blocks
  exact ⟨z, hz_eq, hz_av, composeTreeCircuit_size f k, evalTreeAvoidBlocks_queries_le Oinv.invert k _⟩

/-! ### 1C. Single-Bit Chain Composition (`m → m + 1` ⇒ `m → m + t` ⇒ `m → 2 ^ k * m`) -/

/-- Prefix of `m + 1` bits inside a `(m + (t + 1))`-bit vector. -/
def chainHead {m t : ℕ} (y : Bits (m + (t + 1))) : Bits (m + 1) :=
  fun i => y ⟨i.val, by omega⟩

/-- Suffix of `t` emitted bits inside a `(m + (t + 1))`-bit vector. -/
def chainTail {m t : ℕ} (y : Bits (m + (t + 1))) : Bits t :=
  fun j => y ⟨m + 1 + j.val, by omega⟩

/-- Join an `m`-bit state and a `t`-bit emitted suffix into a `(m + t)`-bit vector. -/
def joinStateTail {m t : ℕ} (u : Bits m) (r : Bits t) : Bits (m + t) :=
  fun i => if h : i.val < m then u ⟨i.val, h⟩ else r ⟨i.val - m, by omega⟩

/-- **Iterated Single-Bit Chain Circuit (`composeChainCircuit`):**
Given a single-bit stretching circuit `g : BoolCircuit m (m + 1)`, iterates `g` on the `m`-bit
head `t` times, producing `BoolCircuit m (m + t)` of exact gate count `t * g.size`. -/
def composeChainCircuit {m : ℕ} (g : BoolCircuit m (m + 1)) :
    (t : ℕ) → BoolCircuit m (m + t)
  | 0 => Circuit.id Boolean.signature m
  | t + 1 =>
    let prev := composeChainCircuit g t
    let stepHead : BoolCircuit (m + t) (m + 1) := g.mapInputs (Fin.castAdd t)
    let stepTail : BoolCircuit (m + t) t := Circuit.wiring Boolean.signature (Fin.natAdd m)
    castOutputs (by omega) ((stepHead.append stepTail).comp prev)

theorem composeChainCircuit_size {m : ℕ} (g : BoolCircuit m (m + 1)) (t : ℕ) :
    (composeChainCircuit g t).size = t * g.size := by
  induction t with
  | zero => simp [composeChainCircuit]
  | succ t ih =>
    simp only [composeChainCircuit, castOutputs_size, Circuit.size_comp, Circuit.size_append,
      Circuit.mapInputs_size, Circuit.size_wiring, add_zero, ih, Nat.succ_mul]

/-- Constructive chain-climbing witness extractor for `composeChainCircuit g t`:
returns `(some z, queriesUsed)` with `AvoidsRange g z` and `queriesUsed ≤ t`. -/
def evalChainAvoid {m : ℕ} (inv : Bits (m + 1) → Option (Bits m)) :
    (t : ℕ) → Bits (m + t) → Option (Bits (m + 1)) × ℕ
  | 0, _ => (none, 0)
  | t + 1, y =>
    match inv (chainHead y) with
    | none => (some (chainHead y), 1)
    | some u =>
      let recRes := evalChainAvoid inv t (joinStateTail u (chainTail y))
      (recRes.1, 1 + recRes.2)

theorem evalChainAvoid_queries_le {m : ℕ} (inv : Bits (m + 1) → Option (Bits m)) :
    ∀ (t : ℕ) (y : Bits (m + t)), (evalChainAvoid inv t y).2 ≤ t
  | 0, _ => le_refl 0
  | t + 1, y => by
    unfold evalChainAvoid
    cases inv (chainHead y) with
    | none => dsimp only; omega
    | some u =>
      dsimp only
      have ih := evalChainAvoid_queries_le inv t (joinStateTail u (chainTail y))
      omega

theorem evalChainAvoid_sound {m : ℕ} (g : BoolCircuit m (m + 1))
    (Oinv : PreimageOracle g) :
    ∀ (t : ℕ) (y : Bits (m + t)),
      AvoidsRange (composeChainCircuit g t) y →
      ∃ z : Bits (m + 1), (evalChainAvoid Oinv.invert t y).1 = some z ∧ AvoidsRange g z
  | 0, y, hav => by
    exfalso
    exact hav y rfl
  | t + 1, y, hav => by
    unfold evalChainAvoid
    cases hopt : Oinv.invert (chainHead y) with
    | none =>
      exact ⟨chainHead y, rfl, Oinv.complete _ hopt⟩
    | some u =>
      have hu : evalBool g u = chainHead y := Oinv.sound _ _ hopt
      have hav_prev : AvoidsRange (composeChainCircuit g t) (joinStateTail u (chainTail y)) := by
        intro x hx
        apply hav x
        funext i
        change evalBool (castOutputs (by omega : (m + 1) + t = m + (t + 1))
          (((g.mapInputs (Fin.castAdd t)).append
            (Circuit.wiring Boolean.signature (Fin.natAdd m))).comp
            (composeChainCircuit g t))) x i = y i
        rw [castOutputs_eval]
        simp only [evalBool, Circuit.eval_comp, Circuit.eval_append,
          Circuit.eval_mapInputs, Circuit.eval_wiring]
        by_cases hi : i.val < m + 1
        · have hcast :
              Fin.cast (by omega : (m + 1) + t = m + (t + 1)).symm i =
                Fin.castAdd t ⟨i.val, hi⟩ := by ext; rfl
          rw [hcast, Fin.append_left]
          have harg : (evalBool (composeChainCircuit g t) x ∘ Fin.castAdd t) = u := by
            funext j
            change evalBool (composeChainCircuit g t) x (Fin.castAdd t j) = u j
            rw [hx]
            simp [joinStateTail, j.isLt]
          change evalBool g (evalBool (composeChainCircuit g t) x ∘ Fin.castAdd t) ⟨i.val, hi⟩ = y i
          rw [harg, hu]
          rfl
        · have hcast :
              Fin.cast (by omega : (m + 1) + t = m + (t + 1)).symm i =
                Fin.natAdd (m + 1) ⟨i.val - (m + 1), by omega⟩ := by
            ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega
          rw [hcast, Fin.append_right]
          change evalBool (composeChainCircuit g t) x (Fin.natAdd m ⟨i.val - (m + 1), by omega⟩) = y i
          rw [hx]
          have hnot : ¬ (m + (i.val - (m + 1)) < m) := by omega
          simp only [joinStateTail, Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left,
            chainTail]
          congr 1
          ext
          dsimp
          omega
      exact evalChainAvoid_sound g Oinv t (joinStateTail u (chainTail y)) hav_prev

/-- Constructive chain inverter-or-avoider for `composeChainCircuit g t`:
using at most `t` calls to `inv : Bits (m + 1) → Option (Bits m)`, returns EITHER
- `Sum.inl x` with a verified preimage `evalBool (composeChainCircuit g t) x = y`, OR
- `Sum.inr z` with an explicit `z : Bits (m + 1)` on which `inv z = none` (hence `AvoidsRange g z`).
Never requires `g` to be injective and uses zero `Classical.choice`. -/
def evalChainInvertOrAvoid {m : ℕ} (inv : Bits (m + 1) → Option (Bits m)) :
    (t : ℕ) → Bits (m + t) → Sum (Bits m) (Bits (m + 1)) × ℕ
  | 0, y => (Sum.inl y, 0)
  | t + 1, y =>
    match inv (chainHead y) with
    | none => (Sum.inr (chainHead y), 1)
    | some u =>
      let recRes := evalChainInvertOrAvoid inv t (joinStateTail u (chainTail y))
      (recRes.1, 1 + recRes.2)

theorem evalChainInvertOrAvoid_queries_le {m : ℕ} (inv : Bits (m + 1) → Option (Bits m)) :
    ∀ (t : ℕ) (y : Bits (m + t)), (evalChainInvertOrAvoid inv t y).2 ≤ t
  | 0, _ => le_refl 0
  | t + 1, y => by
    unfold evalChainInvertOrAvoid
    cases inv (chainHead y) with
    | none => dsimp only; omega
    | some u =>
      dsimp only
      have ih := evalChainInvertOrAvoid_queries_le inv t (joinStateTail u (chainTail y))
      omega

theorem evalChainInvertOrAvoid_spec {m : ℕ} (g : BoolCircuit m (m + 1))
    (Oinv : PreimageOracle g) :
    ∀ (t : ℕ) (y : Bits (m + t)),
      (∀ x : Bits m, (evalChainInvertOrAvoid Oinv.invert t y).1 = Sum.inl x →
        evalBool (composeChainCircuit g t) x = y) ∧
      (∀ z : Bits (m + 1), (evalChainInvertOrAvoid Oinv.invert t y).1 = Sum.inr z →
        AvoidsRange g z)
  | 0, y => by
    constructor
    · intro x hx
      simp only [evalChainInvertOrAvoid, Sum.inl.injEq] at hx
      subst hx
      rfl
    · intro z hz
      simp only [evalChainInvertOrAvoid, reduceCtorEq] at hz
  | t + 1, y => by
    unfold evalChainInvertOrAvoid
    cases hopt : Oinv.invert (chainHead y) with
    | none =>
      constructor
      · intro x hx; simp at hx
      · intro z hz
        simp only [Sum.inr.injEq] at hz
        subst hz
        exact Oinv.complete _ hopt
    | some u =>
      have hu : evalBool g u = chainHead y := Oinv.sound _ _ hopt
      have ih := evalChainInvertOrAvoid_spec g Oinv t (joinStateTail u (chainTail y))
      constructor
      · intro x hx
        have hx_prev : evalBool (composeChainCircuit g t) x = joinStateTail u (chainTail y) :=
          ih.1 x hx
        funext i
        change evalBool (castOutputs (by omega : (m + 1) + t = m + (t + 1))
          (((g.mapInputs (Fin.castAdd t)).append
            (Circuit.wiring Boolean.signature (Fin.natAdd m))).comp
            (composeChainCircuit g t))) x i = y i
        rw [castOutputs_eval]
        simp only [evalBool, Circuit.eval_comp, Circuit.eval_append,
          Circuit.eval_mapInputs, Circuit.eval_wiring]
        by_cases hi : i.val < m + 1
        · have hcast :
              Fin.cast (by omega : (m + 1) + t = m + (t + 1)).symm i =
                Fin.castAdd t ⟨i.val, hi⟩ := by ext; rfl
          rw [hcast, Fin.append_left]
          have harg : (evalBool (composeChainCircuit g t) x ∘ Fin.castAdd t) = u := by
            funext j
            change evalBool (composeChainCircuit g t) x (Fin.castAdd t j) = u j
            rw [hx_prev]
            simp [joinStateTail, j.isLt]
          change evalBool g (evalBool (composeChainCircuit g t) x ∘ Fin.castAdd t) ⟨i.val, hi⟩ = y i
          rw [harg, hu]
          rfl
        · have hcast :
              Fin.cast (by omega : (m + 1) + t = m + (t + 1)).symm i =
                Fin.natAdd (m + 1) ⟨i.val - (m + 1), by omega⟩ := by
            ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega
          rw [hcast, Fin.append_right]
          change evalBool (composeChainCircuit g t) x (Fin.natAdd m ⟨i.val - (m + 1), by omega⟩) = y i
          rw [hx_prev]
          have hnot : ¬ (m + (i.val - (m + 1)) < m) := by omega
          simp only [joinStateTail, Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left,
            chainTail]
          congr 1
          ext
          dsimp
          omega
      · intro z hz
        exact ih.2 z hz

theorem evalTreeAvoidBlocks_finds_none {m : ℕ} (f : BoolCircuit m (2 * m))
    (inv : Bits (2 * m) → Option (Bits m))
    (hsound : ∀ z x, inv z = some x → evalBool f x = z) :
    ∀ (k : ℕ) (bs : Fin (2 ^ k) → Bits m),
      (∀ x : Bits m, treeEvalBlocks (evalBool f) k x ≠ bs) →
      ∃ z : Bits (2 * m),
        (evalTreeAvoidBlocks inv k bs).1 = some z ∧ inv z = none
  | 0, bs, havoid => by
    exfalso
    apply havoid (bs ⟨0, by decide⟩)
    funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    rw [hi]
    rfl
  | k + 1, bs, havoid => by
    unfold evalTreeAvoidBlocks
    cases hfind : findMissingPair inv bs with
    | some i =>
      refine ⟨adjacentPair bs i, rfl, ?_⟩
      have hpred := List.find?_some hfind
      exact Option.isNone_iff_eq_none.mp hpred
    | none =>
      have hall : ∀ i : Fin (2 ^ k), ∃ u : Bits m,
          inv (adjacentPair bs i) = some u ∧ evalBool f u = adjacentPair bs i := by
        intro i
        have hnot : (inv (adjacentPair bs i)).isNone = false := by
          have hmem : i ∈ List.finRange (2 ^ k) := List.mem_finRange i
          have hf := List.find?_eq_none.mp hfind i hmem
          cases hb : (inv (adjacentPair bs i)).isNone with
          | false => rfl
          | true => exact (hf hb).elim
        cases hopt : inv (adjacentPair bs i) with
        | none => simp [hopt] at hnot
        | some u => exact ⟨u, rfl, hsound _ _ hopt⟩
      let parents : Fin (2 ^ k) → Bits m := fun i =>
        match inv (adjacentPair bs i) with
        | some u => u
        | none => fun _ => false
      have hpar_eval : ∀ i : Fin (2 ^ k), evalBool f (parents i) = adjacentPair bs i := by
        intro i
        obtain ⟨u, hu_eq, hu_ev⟩ := hall i
        simp only [parents, hu_eq]
        exact hu_ev
      have hpar_avoid : ∀ x : Bits m, treeEvalBlocks (evalBool f) k x ≠ parents := by
        intro x hx
        apply havoid x
        funext idx
        let i : Fin (2 ^ k) := ⟨idx.val / 2, by
          have hlt : idx.val < 2 * 2 ^ k := by simpa only [pow_succ'] using idx.isLt
          omega⟩
        have hpair : adjacentPair (treeEvalBlocks (evalBool f) (k + 1) x) i = adjacentPair bs i := by
          unfold adjacentPair
          rw [treeEvalBlocks_bottom_up (evalBool f) k x i, hx]
          exact hpar_eval i
        by_cases heven : idx.val % 2 = 0
        · have hidx_eq : idx = ⟨2 * i.val, by rw [pow_succ']; omega⟩ := by
            ext; dsimp [i]; omega
          rw [hidx_eq]
          have hL := congrArg halfLeft hpair
          simpa [adjacentPair] using hL
        · have hidx_eq : idx = ⟨2 * i.val + 1, by rw [pow_succ']; omega⟩ := by
            ext; dsimp [i]; omega
          rw [hidx_eq]
          have hR := congrArg halfRight hpair
          simpa [adjacentPair] using hR
      exact evalTreeAvoidBlocks_finds_none f inv hsound k parents hpar_avoid

/-- **Single-Bit-to-Exponential Stretch Amplification (`korten_single_bit_to_exp_amplification`):**
Composing `composeChainCircuit g m : BoolCircuit m (2 * m)` with `composeTreeCircuit · k`
constructively reduces single-bit-stretch `Avoid` (`m → m + 1`) to exponential-stretch `Avoid`
(`m → 2 ^ k * m`) via a circuit of exact size `(2 ^ k - 1) * (m * g.size)`, `1` call to `Oexp`,
and at most `(2 ^ k - 1) * m` constructive queries to `Oinv` — using zero `Classical.choice`
(every tree-node inversion either returns a verified preimage of `dbl` or directly halts with a
verified `g`-avoiding witness inside the same `≤ m` `Oinv` queries)! -/
theorem korten_single_bit_to_exp_amplification {m k : ℕ}
    (g : BoolCircuit m (m + 1))
    (Oexp : AvoidSolver m (2 ^ k * m))
    (Oinv : PreimageOracle g) :
    let dbl : BoolCircuit m (2 * m) := castOutputs (by omega) (composeChainCircuit g m)
    let tree : BoolCircuit m (2 ^ k * m) := composeTreeCircuit dbl k
    ∃ res : OracleAvoid m (m + 1) g,
      tree.size = (2 ^ k - 1) * (m * g.size) ∧
      res.avoidQueries = 1 ∧
      res.preimageQueries ≤ (2 ^ k - 1) * m ∧
      res.maxQueriedCircuitSize = tree.size := by
  intro dbl tree
  have htree_sz : tree.size = (2 ^ k - 1) * (m * g.size) := by
    simp only [tree, dbl, composeTreeCircuit_size, castOutputs_size, composeChainCircuit_size]
  let castToChain : Bits (2 * m) → Bits (m + m) :=
    fun y i => y (Fin.cast (by omega : m + m = 2 * m) i)
  let dblInv : Bits (2 * m) → Option (Bits m) := fun y =>
    match (evalChainInvertOrAvoid Oinv.invert m (castToChain y)).1 with
    | Sum.inl x => some x
    | Sum.inr _ => none
  have hdblInv_sound : ∀ z x, dblInv z = some x → evalBool dbl x = z := by
    intro z x hx
    dsimp only [dblInv] at hx
    cases hres : (evalChainInvertOrAvoid Oinv.invert m (castToChain z)).1 with
    | inr w => simp [hres] at hx
    | inl u =>
      simp only [hres, Option.some.injEq] at hx
      subst hx
      have hchain := (evalChainInvertOrAvoid_spec g Oinv m (castToChain z)).1 u hres
      funext i
      dsimp only [dbl]
      rw [castOutputs_eval]
      have hi := congrFun hchain (Fin.cast (by omega : 2 * m = m + m) i)
      have hcast : Fin.cast (by omega : m + m = 2 * m) (Fin.cast (by omega : 2 * m = m + m) i) = i := by
        ext; rfl
      dsimp only [castToChain] at hi
      rw [hcast] at hi
      exact hi
  have hav_blocks : ∀ x : Bits m, treeEvalBlocks (evalBool dbl) k x ≠ getBlock (Oexp.solve tree) := by
    intro x hx
    apply Oexp.avoids tree x
    apply getBlock_injective
    rw [composeTreeCircuit_eval_blocks, hx]
  obtain ⟨zDbl, _, hzDbl_none⟩ :=
    evalTreeAvoidBlocks_finds_none dbl dblInv hdblInv_sound k (getBlock (Oexp.solve tree)) hav_blocks
  have hqTree : (evalTreeAvoid dblInv k (Oexp.solve tree)).2 ≤ 2 ^ k - 1 :=
    evalTreeAvoidBlocks_queries_le dblInv k _
  cases hchainRes : (evalChainInvertOrAvoid Oinv.invert m (castToChain zDbl)).1 with
  | inl u =>
    exfalso
    dsimp only [dblInv] at hzDbl_none
    simp [hchainRes] at hzDbl_none
  | inr z =>
    have hz_av : AvoidsRange g z :=
      (evalChainInvertOrAvoid_spec g Oinv m (castToChain zDbl)).2 z hchainRes
    refine ⟨⟨z, hz_av, 1, (evalTreeAvoid dblInv k (Oexp.solve tree)).2 * m, tree.size⟩,
      htree_sz, rfl, ?_, rfl⟩
    exact Nat.mul_le_mul_right m hqTree


/-! ## Section 2 — Dual Weak Pigeonhole Principle (`dWPHP`) ↔ `Avoid` & Propositional Proof Complexity -/

/-- **Dual Weak Pigeonhole Principle (`DualWeakPHP m N`):**
No `Cslib` Boolean circuit `C : BoolCircuit m N` is surjective onto `{0, 1}^N`: every `C` leaves
at least one avoiding string `y : Bits N`. -/
def DualWeakPHP (m N : ℕ) : Prop :=
  ∀ C : BoolCircuit m N, ∃ y : Bits N, AvoidsRange C y

/-- `DualWeakPHP m N` holds unconditionally for every stretching dimension pair `m < N`. -/
theorem dWPHP_holds {m N : ℕ} (h : m < N) : DualWeakPHP m N :=
  fun C => rangeAvoidance_exists h C

/-- `DualWeakPHP m N` is equivalent to non-surjectivity of every `BoolCircuit m N`. -/
theorem dWPHP_iff_not_surjective (m N : ℕ) :
    DualWeakPHP m N ↔ ∀ C : BoolCircuit m N, ¬ Function.Surjective (evalBool C) := by
  unfold DualWeakPHP AvoidsRange Function.Surjective
  constructor
  · intro h C hsurj
    obtain ⟨y, hy⟩ := h C
    obtain ⟨x, hx⟩ := hsurj y
    exact hy x hx
  · intro h C
    by_contra hno
    push Not at hno
    exact h C hno

/-- Exact characterization `DualWeakPHP m N ↔ m < N`: when `N ≤ m`, the zero-gate prefix projection
`Circuit.wiring Boolean.signature (Fin.castLE h)` is surjective onto `{0, 1}^N`. -/
theorem dWPHP_iff_lt (m N : ℕ) : DualWeakPHP m N ↔ m < N := by
  constructor
  · intro h
    by_contra hle
    have hNm : N ≤ m := Nat.le_of_not_lt hle
    let proj : BoolCircuit m N := Circuit.wiring Boolean.signature (Fin.castLE hNm)
    obtain ⟨y, hy⟩ := h proj
    let x : Bits m := padZeros y
    apply hy x
    funext i
    simp [proj, evalBool, x, padZeros, i.isLt]
  · exact dWPHP_holds

/-! ### 2A. Propositional CNF Encodings `preimageCNF` and `dWPHPCNF` + Variable-Relabeling Lift -/

/-- Map a literal through a variable relabeling `φ : Fin n₁ → Fin n₂`. -/
def mapLit {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) (l : Lit n₁) : Lit n₂ :=
  (φ l.1, l.2)

/-- Map a clause through a variable relabeling `φ : Fin n₁ → Fin n₂`. -/
def mapClause {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) (C : Clause n₁) : Clause n₂ :=
  C.image (mapLit φ)

/-- Map a CNF formula through a variable relabeling `φ : Fin n₁ → Fin n₂`. -/
def mapCNF {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) (F : CNF n₁) : CNF n₂ :=
  F.image (mapClause φ)

theorem evalClause_mapClause {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
    (a : Fin n₂ → Bool) (C : Clause n₁) :
    evalClause a (mapClause φ C) ↔ evalClause (a ∘ φ) C := by
  unfold evalClause mapClause mapLit evalLit
  constructor
  · rintro ⟨l, hl, hev⟩
    rcases Finset.mem_image.mp hl with ⟨l₀, hl₀, rfl⟩
    exact ⟨l₀, hl₀, hev⟩
  · rintro ⟨l₀, hl₀, hev⟩
    exact ⟨(φ l₀.1, l₀.2), Finset.mem_image.mpr ⟨l₀, hl₀, rfl⟩, hev⟩

theorem evalCNF_mapCNF {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
    (a : Fin n₂ → Bool) (F : CNF n₁) :
    evalCNF a (mapCNF φ F) ↔ evalCNF (a ∘ φ) F := by
  unfold evalCNF mapCNF
  constructor
  · intro h C hC
    exact (evalClause_mapClause φ a C).mp (h _ (Finset.mem_image.mpr ⟨C, hC, rfl⟩))
  · intro h C' hC'
    rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
    exact (evalClause_mapClause φ a C).mpr (h C hC)

/-- **Size-Preserving Resolution Variable Relabeling (`resProof_mapVars`):**
Any injective variable embedding `φ : Fin n₁ → Fin n₂` lifts any `ResProof F` into a valid
`ResProof G` (whenever `mapCNF φ F ⊆ G`) with the **exact same size**. -/
theorem resProof_mapVars {n₁ n₂ : ℕ} {F : CNF n₁} {G : CNF n₂}
    (φ : Fin n₁ → Fin n₂) (hφ : Function.Injective φ) (hsub : mapCNF φ F ⊆ G)
    (π : ResProof F) :
    ∃ π' : ResProof G, π'.size = π.size := by
  have hlit_inj : Function.Injective (mapLit φ) := by
    rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h
    simp only [mapLit, Prod.mk.injEq] at h
    exact Prod.ext (hφ h.1) h.2
  have htrace : ∀ {s : List (Clause n₁)}, Trace F s → Trace G (s.map (mapClause φ)) := by
    intro s hs
    induction hs with
    | nil => exact .nil
    | cons _ hrule ih =>
      refine .cons ih ?_
      cases hrule with
      | input hC =>
        exact .input (hsub (Finset.mem_image.mpr ⟨_, hC, rfl⟩))
      | weaken hA hAC =>
        exact .weaken (List.mem_map_of_mem hA) (Finset.image_subset_image hAC)
      | resolve hA hB hres =>
        rcases hres with ⟨v, hvA, hvB, hCeq⟩
        refine .resolve (List.mem_map_of_mem hA) (List.mem_map_of_mem hB) ⟨φ v, ?_, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨(v, true), hvA, rfl⟩
        · exact Finset.mem_image.mpr ⟨(v, false), hvB, rfl⟩
        · unfold mapClause
          rw [hCeq, Finset.image_union, Finset.image_erase hlit_inj, Finset.image_erase hlit_inj]
          rfl
  refine ⟨⟨π.steps.map (mapClause φ), htrace π.valid, ?_⟩, List.length_map _⟩
  have hends := π.ends
  cases hst : π.steps with
  | nil => rw [hst] at hends; cases hends
  | cons C rest =>
    rw [hst] at hends
    simp only [List.head?_cons, Option.some.injEq] at hends
    subst hends
    simp [mapClause]

/-- Map a `Cslib` `Wire m g` to a propositional variable index in `Fin (m + g)`. -/
def wireToVar {m g : ℕ} : Wire m g → Fin (m + g)
  | .input i => ⟨i.val, by omega⟩
  | .gate j => ⟨m + j.val, by omega⟩

/-- Tseitin clauses enforcing one De Morgan gate at output variable `outVar : Fin (m + (g + 1))`. -/
def lineTseitinClauses {m g : ℕ} (line : Line Boolean.signature m g) : CNF (m + (g + 1)) :=
  let outV : Fin (m + (g + 1)) := ⟨m + g, by omega⟩
  let liftW (w : Wire m g) : Fin (m + (g + 1)) := (wireToVar w).castSucc
  match line with
  | ⟨.const b, _⟩ => {{(outV, b)}}
  | ⟨.not, ws⟩ =>
    let u := liftW (ws 0)
    {{(u, true), (outV, true)}, {(u, false), (outV, false)}}
  | ⟨.and, ws⟩ =>
    let u := liftW (ws 0)
    let v := liftW (ws 1)
    {{(u, true), (v, true), (outV, false)},
     {(u, true), (v, false), (outV, false)},
     {(u, false), (v, true), (outV, false)},
     {(u, false), (v, false), (outV, true)}}
  | ⟨.or, ws⟩ =>
    let u := liftW (ws 0)
    let v := liftW (ws 1)
    {{(u, true), (v, true), (outV, false)},
     {(u, true), (v, false), (outV, true)},
     {(u, false), (v, true), (outV, true)},
     {(u, false), (v, false), (outV, true)}}

private theorem evalClause_singleton {n : ℕ} (a : Fin n → Bool) (l : Lit n) :
    evalClause a {l} ↔ a l.1 = l.2 := by
  simp [evalClause, evalLit]

private theorem evalClause_insert {n : ℕ} (a : Fin n → Bool) (l : Lit n) (C : Clause n) :
    evalClause a (insert l C) ↔ a l.1 = l.2 ∨ evalClause a C := by
  simp [evalClause, evalLit]

private theorem evalCNF_lineTseitinClauses_iff {m g : ℕ}
    (line : Line Boolean.signature m g) (a : Fin (m + (g + 1)) → Bool) :
    evalCNF a (lineTseitinClauses line) ↔
      a ⟨m + g, by omega⟩ =
        Boolean.interpretation line.op (fun i => a (wireToVar (line.wires i)).castSucc) := by
  rcases line with ⟨op, ws⟩
  cases op with
  | const b =>
    simp only [lineTseitinClauses, evalCNF, Finset.mem_singleton, forall_eq, evalClause_singleton]
    rfl
  | not =>
    simp only [lineTseitinClauses, evalCNF, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, evalClause_insert, evalClause_singleton]
    change (a (wireToVar (ws 0)).castSucc = true ∨ a ⟨m + g, by omega⟩ = true) ∧
      (a (wireToVar (ws 0)).castSucc = false ∨ a ⟨m + g, by omega⟩ = false) ↔
      a ⟨m + g, by omega⟩ = !(a (wireToVar (ws 0)).castSucc)
    cases a (wireToVar (ws 0)).castSucc <;> cases a ⟨m + g, by omega⟩ <;> decide
  | and =>
    simp only [lineTseitinClauses, evalCNF, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, evalClause_insert, evalClause_singleton]
    change ((a (wireToVar (ws 0)).castSucc = true ∨ a (wireToVar (ws 1)).castSucc = true ∨
        a ⟨m + g, by omega⟩ = false) ∧
      (a (wireToVar (ws 0)).castSucc = true ∨ a (wireToVar (ws 1)).castSucc = false ∨
        a ⟨m + g, by omega⟩ = false) ∧
      (a (wireToVar (ws 0)).castSucc = false ∨ a (wireToVar (ws 1)).castSucc = true ∨
        a ⟨m + g, by omega⟩ = false) ∧
      (a (wireToVar (ws 0)).castSucc = false ∨ a (wireToVar (ws 1)).castSucc = false ∨
        a ⟨m + g, by omega⟩ = true)) ↔
      a ⟨m + g, by omega⟩ = (a (wireToVar (ws 0)).castSucc && a (wireToVar (ws 1)).castSucc)
    cases a (wireToVar (ws 0)).castSucc <;> cases a (wireToVar (ws 1)).castSucc <;>
      cases a ⟨m + g, by omega⟩ <;> decide
  | or =>
    simp only [lineTseitinClauses, evalCNF, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, evalClause_insert, evalClause_singleton]
    change ((a (wireToVar (ws 0)).castSucc = true ∨ a (wireToVar (ws 1)).castSucc = true ∨
        a ⟨m + g, by omega⟩ = false) ∧
      (a (wireToVar (ws 0)).castSucc = true ∨ a (wireToVar (ws 1)).castSucc = false ∨
        a ⟨m + g, by omega⟩ = true) ∧
      (a (wireToVar (ws 0)).castSucc = false ∨ a (wireToVar (ws 1)).castSucc = true ∨
        a ⟨m + g, by omega⟩ = true) ∧
      (a (wireToVar (ws 0)).castSucc = false ∨ a (wireToVar (ws 1)).castSucc = false ∨
        a ⟨m + g, by omega⟩ = true)) ↔
      a ⟨m + g, by omega⟩ = (a (wireToVar (ws 0)).castSucc || a (wireToVar (ws 1)).castSucc)
    cases a (wireToVar (ws 0)).castSucc <;> cases a (wireToVar (ws 1)).castSucc <;>
      cases a ⟨m + g, by omega⟩ <;> decide

/-- Tseitin CNF encoding of all gates of a `Cslib` De Morgan `Program Boolean.signature m g`. -/
def programTseitinCNF {m : ℕ} : ∀ {g : ℕ}, Program Boolean.signature m g → CNF (m + g)
  | 0, .empty => ∅
  | _ + 1, .gate p line =>
    mapCNF Fin.castSucc (programTseitinCNF p) ∪ lineTseitinClauses line

private theorem evalCNF_programTseitinCNF_iff {m : ℕ} :
    ∀ {g : ℕ} (P : Program Boolean.signature m g) (a : Fin (m + g) → Bool),
      evalCNF a (programTseitinCNF P) ↔
        ∀ w : Wire m g,
          a (wireToVar w) = P.trace Boolean.interpretation (fun i => a ⟨i.val, by omega⟩) w
  | 0, .empty, a => by
    constructor
    · intro _ w
      cases w with
      | input i => rfl
      | gate j => exact j.elim0
    · intro _ C hC
      simp [programTseitinCNF] at hC
  | g + 1, .gate p line, a => by
    have ih := evalCNF_programTseitinCNF_iff p (a ∘ Fin.castSucc)
    have hunion :
        evalCNF a (programTseitinCNF (p.gate line)) ↔
          evalCNF (a ∘ Fin.castSucc) (programTseitinCNF p) ∧
          evalCNF a (lineTseitinClauses line) := by
      change evalCNF a (mapCNF Fin.castSucc (programTseitinCNF p) ∪ lineTseitinClauses line) ↔ _
      rw [← evalCNF_mapCNF Fin.castSucc a (programTseitinCNF p)]
      unfold evalCNF
      constructor
      · intro h
        exact ⟨fun C hC => h C (Finset.mem_union_left _ hC),
          fun C hC => h C (Finset.mem_union_right _ hC)⟩
      · rintro ⟨h1, h2⟩ C hC
        rcases Finset.mem_union.mp hC with hC1 | hC2
        · exact h1 C hC1
        · exact h2 C hC2
    rw [hunion, ih, evalCNF_lineTseitinClauses_iff]
    constructor
    · rintro ⟨hp, hl⟩ w
      induction w using Wire.lastCases with
      | castSucc w' =>
        have hw' : wireToVar w'.castSucc = (wireToVar w').castSucc := by cases w' <;> rfl
        rw [hw', Program.trace_gate_castSucc]
        exact hp w'
      | last =>
        have hlast : (p.gate line).trace Boolean.interpretation (fun i => a ⟨i.val, by omega⟩)
            (.gate (Fin.last g)) =
            Boolean.interpretation line.op (fun i =>
              p.trace Boolean.interpretation (fun j => a ⟨j.val, by omega⟩) (line.wires i)) := by
          simp [Program.trace, Program.eval_gate_last, Line.eval, Function.comp_def]
        rw [hlast]
        change a ⟨m + g, by omega⟩ = _
        rw [hl]
        congr 1
        funext i
        exact hp (line.wires i)
    · intro hall
      have hp : ∀ w' : Wire m g,
          (a ∘ Fin.castSucc) (wireToVar w') =
            p.trace Boolean.interpretation
              (fun i : Fin m => (a ∘ Fin.castSucc) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m g)⟩)
              w' := by
        intro w'
        have h1 := hall w'.castSucc
        have hw' : wireToVar w'.castSucc = (wireToVar w').castSucc := by cases w' <;> rfl
        rw [hw', Program.trace_gate_castSucc] at h1
        exact h1
      refine ⟨hp, ?_⟩
      have hlast := hall (.gate (Fin.last g))
      have htr : (p.gate line).trace Boolean.interpretation (fun i => a ⟨i.val, by omega⟩)
          (.gate (Fin.last g)) =
          Boolean.interpretation line.op (fun i =>
            p.trace Boolean.interpretation (fun j => a ⟨j.val, by omega⟩) (line.wires i)) := by
        simp [Program.trace, Program.eval_gate_last, Line.eval, Function.comp_def]
      rw [htr] at hlast
      change a ⟨m + g, by omega⟩ = _ at hlast
      rw [hlast]
      congr 1
      funext i
      exact (hp (line.wires i)).symm

/-- **Single-Target Preimage CNF (`preimageCNF C y`):**
Satisfiable if and only if there exists `x : Bits m` with `evalBool C x = y`
(hence unsatisfiable if and only if `AvoidsRange C y`). -/
def preimageCNF {m N : ℕ} (C : BoolCircuit m N) (y : Bits N) : CNF (m + C.size) :=
  programTseitinCNF C.program ∪
    (Finset.univ.image fun o : Fin N => {(wireToVar (C.outputs o), y o)})

/-- **Exact Soundness and Completeness of `preimageCNF`:**
`Unsat (preimageCNF C y) ↔ AvoidsRange C y`. -/
theorem preimageCNF_unsat_iff_avoidsRange {m N : ℕ} (C : BoolCircuit m N) (y : Bits N) :
    Unsat (preimageCNF C y) ↔ AvoidsRange C y := by
  have hsat : (∃ a : Fin (m + C.size) → Bool, evalCNF a (preimageCNF C y)) ↔
      ∃ x : Bits m, evalBool C x = y := by
    constructor
    · rintro ⟨a, ha⟩
      have hprog : evalCNF a (programTseitinCNF C.program) := fun cl hcl =>
        ha cl (Finset.mem_union_left _ hcl)
      have htr := (evalCNF_programTseitinCNF_iff C.program a).mp hprog
      refine ⟨fun i => a ⟨i.val, by omega⟩, funext fun o => ?_⟩
      have hout : evalClause a {(wireToVar (C.outputs o), y o)} :=
        ha _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ o, rfl⟩))
      rcases hout with ⟨l, hl, hev⟩
      rcases Finset.mem_singleton.mp hl with rfl
      change C.program.trace Boolean.interpretation (fun i => a ⟨i.val, by omega⟩) (C.outputs o) = y o
      rw [← htr (C.outputs o)]
      exact hev
    · rintro ⟨x, hx⟩
      let a : Fin (m + C.size) → Bool := fun idx =>
        if h : idx.val < m then
          C.program.trace Boolean.interpretation x (.input ⟨idx.val, h⟩)
        else
          C.program.trace Boolean.interpretation x (.gate ⟨idx.val - m, by omega⟩)
      have ha_wire : ∀ w : Wire m C.size,
          a (wireToVar w) = C.program.trace Boolean.interpretation x w := by
        intro w
        cases w with
        | input i => simp [a, wireToVar, i.isLt]
        | gate j =>
          have hnot : ¬ (m + j.val < m) := by omega
          simp [a, wireToVar, hnot]
      have ha_inp : (fun i : Fin m => a ⟨i.val, by omega⟩) = x := by
        funext i
        simpa [wireToVar, Program.trace_input] using ha_wire (.input i)
      refine ⟨a, fun cl hcl => ?_⟩
      rcases Finset.mem_union.mp hcl with hp | ho
      · exact ((evalCNF_programTseitinCNF_iff C.program a).mpr (fun w => by
          rw [ha_inp]; exact ha_wire w)) cl hp
      · rcases Finset.mem_image.mp ho with ⟨o, _, rfl⟩
        refine ⟨(wireToVar (C.outputs o), y o), Finset.mem_singleton_self _, ?_⟩
        rw [evalLit, ha_wire (C.outputs o)]
        exact congrFun hx o
  constructor
  · intro hunsat x hx
    obtain ⟨a, ha⟩ := hsat.mpr ⟨x, hx⟩
    exact hunsat a ha
  · intro hav a ha
    obtain ⟨x, hx⟩ := hsat.mp ⟨a, ha⟩
    exact hav x hx

/-- Variable embedding for target block `yIdx : Fin (2 ^ N)` inside `dWPHPCNF C`. -/
def dWPHPVarEmb (m g N : ℕ) (yIdx : Fin (2 ^ N)) (v : Fin (m + g)) :
    Fin (2 ^ N * (m + g)) :=
  finProdFinEquiv (yIdx, v)

theorem dWPHPVarEmb_injective (m g N : ℕ) (yIdx : Fin (2 ^ N)) :
    Function.Injective (dWPHPVarEmb m g N yIdx) := fun _ _ h =>
  congrArg Prod.snd (finProdFinEquiv.injective h)

/-- **Propositional Dual Weak Pigeonhole CNF (`dWPHPCNF C`):**
Asserts that `C : BoolCircuit m N` is surjective onto all `2 ^ N` target strings in `{0, 1}^N`,
formed as the disjoint union of `preimageCNF C (encodeNat N y.val)` over all `y : Fin (2 ^ N)`. -/
def dWPHPCNF {m N : ℕ} (C : BoolCircuit m N) : CNF (2 ^ N * (m + C.size)) :=
  Finset.univ.biUnion fun yIdx : Fin (2 ^ N) =>
    mapCNF (dWPHPVarEmb m C.size N yIdx) (preimageCNF C (encodeNat N yIdx.val))

/-- **Exact Equivalence between `dWPHPCNF` Unsatisfiability and Non-Emptiness of `Avoid(C)`:**
`Unsat (dWPHPCNF C) ↔ ∃ y : Bits N, AvoidsRange C y`. -/
theorem dWPHPCNF_unsat_iff_exists_avoid {m N : ℕ} (C : BoolCircuit m N) :
    Unsat (dWPHPCNF C) ↔ ∃ y : Bits N, AvoidsRange C y := by
  have hsat : (∃ a : Fin (2 ^ N * (m + C.size)) → Bool, evalCNF a (dWPHPCNF C)) ↔
      ∀ y : Bits N, ¬ AvoidsRange C y := by
    constructor
    · rintro ⟨a, ha⟩ y
      let yIdx : Fin (2 ^ N) := (finPowEquivBits N).symm y
      have hy_eq : encodeNat N yIdx.val = y := (finPowEquivBits N).apply_symm_apply y
      have hblock : evalCNF (a ∘ dWPHPVarEmb m C.size N yIdx) (preimageCNF C y) := by
        rw [← hy_eq, ← evalCNF_mapCNF]
        intro cl hcl
        exact ha cl (Finset.mem_biUnion.mpr ⟨yIdx, Finset.mem_univ yIdx, hcl⟩)
      intro hav
      exact ((preimageCNF_unsat_iff_avoidsRange C y).mpr hav) _ hblock
    · intro hall
      have hblocks : ∀ yIdx : Fin (2 ^ N),
          ∃ b : Fin (m + C.size) → Bool, evalCNF b (preimageCNF C (encodeNat N yIdx.val)) := by
        intro yIdx
        by_contra hno
        push Not at hno
        exact hall (encodeNat N yIdx.val) ((preimageCNF_unsat_iff_avoidsRange C _).mp hno)
      classical
      let blockSol : Fin (2 ^ N) → Fin (m + C.size) → Bool := fun yIdx =>
        Classical.choose (hblocks yIdx)
      let a : Fin (2 ^ N * (m + C.size)) → Bool := fun idx =>
        blockSol (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      refine ⟨a, fun cl hcl => ?_⟩
      rcases Finset.mem_biUnion.mp hcl with ⟨yIdx, _, hcl'⟩
      have heq : a ∘ dWPHPVarEmb m C.size N yIdx = blockSol yIdx := by
        funext v
        simp only [Function.comp_apply, a, dWPHPVarEmb, Equiv.symm_apply_apply]
      exact ((evalCNF_mapCNF (dWPHPVarEmb m C.size N yIdx) a _).mpr
        (heq.symm ▸ Classical.choose_spec (hblocks yIdx))) cl hcl'
  constructor
  · intro hunsat
    by_contra hno
    push Not at hno
    obtain ⟨a, ha⟩ := hsat.mpr hno
    exact hunsat a ha
  · rintro ⟨y, hy⟩ a ha
    exact hsat.mp ⟨a, ha⟩ y hy

/-- **`Avoid` Witness Refutes Surjectivity (`avoid_witness_refutes_surjectivity`):**
Any single avoiding string `y` (`AvoidsRange C y`) yields:
1. Unsatisfiability of both `preimageCNF C y` and `dWPHPCNF C` (semantic refutation of surjectivity);
2. Size-preserving lift of EVERY `Resolution` refutation of `preimageCNF C y` into a `Resolution`
   refutation of `dWPHPCNF C`;
3. Unconditional existence of a `Resolution` refutation of `dWPHPCNF C`. -/
theorem avoid_witness_refutes_surjectivity {m N : ℕ} (C : BoolCircuit m N) (y : Bits N)
    (hAvoid : AvoidsRange C y) :
    Unsat (preimageCNF C y) ∧
    Unsat (dWPHPCNF C) ∧
    (∀ π : ResProof (preimageCNF C y), ∃ π' : ResProof (dWPHPCNF C), π'.size = π.size) ∧
    Nonempty (ResProof (dWPHPCNF C)) := by
  have hpre : Unsat (preimageCNF C y) := (preimageCNF_unsat_iff_avoidsRange C y).mpr hAvoid
  have hdw : Unsat (dWPHPCNF C) := (dWPHPCNF_unsat_iff_exists_avoid C).mpr ⟨y, hAvoid⟩
  refine ⟨hpre, hdw, ?_, ?_⟩
  · intro π
    let yIdx : Fin (2 ^ N) := (finPowEquivBits N).symm y
    have hy_eq : encodeNat N yIdx.val = y := (finPowEquivBits N).apply_symm_apply y
    have hsub : mapCNF (dWPHPVarEmb m C.size N yIdx) (preimageCNF C y) ⊆ dWPHPCNF C := by
      intro cl hcl
      refine Finset.mem_biUnion.mpr ⟨yIdx, Finset.mem_univ yIdx, ?_⟩
      simpa only [hy_eq] using hcl
    exact resProof_mapVars (dWPHPVarEmb m C.size N yIdx) (dWPHPVarEmb_injective m C.size N yIdx)
      hsub π
  · obtain ⟨t⟩ := resolution_complete hdw
    exact ⟨treeToDAG t⟩

/-- Direct bridge to `RazborovPichUnprovabilityFloor.circuitEvalCNF`: any string `y` avoiding a
truth-table generator `G : BoolCircuit m (2 ^ ℓ)` for size-`s` circuits makes `circuitEvalCNF ℓ s y`
unsatisfiable and yields a valid `Resolution` refutation of `"unpackTruthTable y has size ≤ s"`. -/
theorem avoid_truthTableGen_refutes_circuitEvalCNF {ℓ s m : ℕ}
    (G : BoolCircuit m (2 ^ ℓ)) (y : Bits (2 ^ ℓ))
    (hGen : IsTruthTableGen ℓ s m G) (hAvoid : AvoidsRange G y) :
    IsHardTruthTable ℓ s y ∧
    Unsat (circuitEvalCNF ℓ s y) ∧
    Nonempty ((resolutionCircuitLBSystem ℓ s).Proof y) := by
  have hnot := (avoid_truthTableGen_gives_circuit_floor G y hGen hAvoid).1
  have hhard : IsHardTruthTable ℓ s y := by
    unfold IsHardTruthTable
    rw [circuitLowerBoundStmt_iff_not_computableInSize]
    exact hnot
  exact ⟨hhard, (circuitEvalCNF_unsat_iff ℓ s y).mpr hhard,
    resolutionCircuitLBSystem_complete ℓ s y hhard⟩

/-! ### 2B. Non-Naturality Bridge: `Avoid` Does Not Require Razborov–Rudich Largeness -/

/-- Singleton truth-table property picked out by a single `Avoid` witness `y : Bits (2 ^ ℓ)`. -/
def SingletonAvoidProp {ℓ : ℕ} (y : Bits (2 ^ ℓ)) : TruthTable ℓ → Prop :=
  fun f => f = unpackTruthTable y

/-- **Non-Naturality of a Single `Avoid` Witness (`singleton_avoid_useful_constructive_not_large`):**
For ANY truth-table generator `G : BoolCircuit m (2 ^ ℓ)` covering size-`s` circuits and ANY single
avoiding witness `y` (`AvoidsRange G y`):
1. **Useful:** `SingletonAvoidProp y` satisfies `NaturalProofs.IsUseful (SingletonAvoidProp y) s`.
2. **Constructive:** `SingletonAvoidProp y` is decided by a `Cslib` `BoolCircuit (2 ^ ℓ) 1` of
   linear size `≤ 2 * 2 ^ ℓ + 1` (`NaturalProofs.IsConstructive`).
3. **NOT Large:** its support cardinality is **exactly `1`** (density `1 / 2 ^ (2 ^ ℓ)`), so
   `¬ NaturalProofs.IsLarge (SingletonAvoidProp y) pNum pDen` whenever `pDen < pNum * 2 ^ (2 ^ ℓ)`.
4. **Evades the PRF Distinguisher Barrier:** its constructivity circuit `D` does NOT break ANY
   size-`s` PRF family `F : Fin K → TruthTable ℓ` (`K ≥ 1`) with advantage `≥ pNum / pDen` whenever
   `pDen < pNum * 2 ^ (2 ^ ℓ)`! -/
theorem singleton_avoid_useful_constructive_not_large {ℓ s m : ℕ}
    (G : BoolCircuit m (2 ^ ℓ)) (y : Bits (2 ^ ℓ))
    (hGen : IsTruthTableGen ℓ s m G) (hAvoid : AvoidsRange G y) :
    NaturalProofs.IsUseful (SingletonAvoidProp y) s ∧
    NaturalProofs.IsConstructive (SingletonAvoidProp y) (2 * 2 ^ ℓ + 1) ∧
    (open Classical in (Finset.univ.filter (SingletonAvoidProp y)).card = 1) ∧
    (∀ pNum pDen : ℕ, pDen < pNum * 2 ^ (2 ^ ℓ) →
      ¬ NaturalProofs.IsLarge (SingletonAvoidProp y) pNum pDen) ∧
    (∃ D : BoolCircuit (2 ^ ℓ) 1,
      D.size ≤ 2 * 2 ^ ℓ + 1 ∧
      (∀ f : TruthTable ℓ, evalBool D (packTruthTable f) 0 = true ↔ SingletonAvoidProp y f) ∧
      ∀ (K pNum pDen : ℕ) (F : Fin K → TruthTable ℓ),
        0 < K →
        (∀ k : Fin K, NaturalProofs.ComputableInSize s (F k)) →
        pDen < pNum * 2 ^ (2 ^ ℓ) →
        ¬ BreaksPRF D F pNum pDen) := by
  classical
  have hnot := (avoid_truthTableGen_gives_circuit_floor G y hGen hAvoid).1
  have hUseful : NaturalProofs.IsUseful (SingletonAvoidProp y) s := by
    intro f hcomp hEq
    exact hnot (hEq ▸ hcomp)
  have hsyn := Boolean.synthesis_minterm (n := 2 ^ ℓ) id y
  obtain ⟨D, hD_comp, hD_sz⟩ := hsyn.exists_circuit
  have hD_dec : ∀ f : TruthTable ℓ,
      evalBool D (packTruthTable f) 0 = true ↔ SingletonAvoidProp y f := by
    intro f
    have hev : evalBool D (packTruthTable f) 0 = decide (packTruthTable f = y) :=
      congrFun (hD_comp (packTruthTable f)) 0
    rw [hev, decide_eq_true_eq]
    unfold SingletonAvoidProp
    constructor
    · intro hEq
      rw [← hEq, unpackTruthTable_packTruthTable]
    · intro hEq
      rw [hEq, packTruthTable_unpackTruthTable]
  have hcard1 : (Finset.univ.filter (SingletonAvoidProp y)).card = 1 := by
    have heq : (Finset.univ.filter (SingletonAvoidProp y)) = {unpackTruthTable y} := by
      ext f
      simp [SingletonAvoidProp]
    rw [heq, Finset.card_singleton]
  have hcard_tt : Fintype.card (TruthTable ℓ) = 2 ^ (2 ^ ℓ) := by
    simp [TruthTable, Fintype.card_bool, Fintype.card_fin]
  have hnotLarge : ∀ pNum pDen : ℕ, pDen < pNum * 2 ^ (2 ^ ℓ) →
      ¬ NaturalProofs.IsLarge (SingletonAvoidProp y) pNum pDen := by
    intro pNum pDen hlt hL
    unfold NaturalProofs.IsLarge at hL
    rw [hcard1, hcard_tt, mul_one] at hL
    omega
  refine ⟨hUseful, ⟨D, hD_sz, hD_dec⟩, hcard1, hnotLarge, D, hD_sz, hD_dec, ?_⟩
  intro K pNum pDen F hK hF_small hlt hBreak
  have hprf0 : prfAcceptCount D F = 0 := by
    unfold prfAcceptCount
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [Finset.mem_filter] at hk
    exact hUseful (F k) (hF_small k) ((hD_dec (F k)).mp hk.2)
  have hrand1 : randAcceptCount D = 1 := by
    unfold randAcceptCount
    have hfilt : (Finset.univ.filter fun f : TruthTable ℓ =>
        evalBool D (packTruthTable f) ⟨0, by decide⟩ = true) =
        Finset.univ.filter (SingletonAvoidProp y) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hD_dec f
    rw [hfilt, hcard1]
  unfold BreaksPRF at hBreak
  rw [hprf0, hrand1, hcard_tt] at hBreak
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero, mul_one, Int.natAbs_natCast] at hBreak
  have hmul : K * (pNum * 2 ^ (2 ^ ℓ)) ≤ K * pDen := by
    calc K * (pNum * 2 ^ (2 ^ ℓ)) = pNum * (K * 2 ^ (2 ^ ℓ)) := by ring
      _ ≤ pDen * K := hBreak
      _ = K * pDen := by ring
  have hle : pNum * 2 ^ (2 ^ ℓ) ≤ pDen := Nat.le_of_mul_le_mul_left hmul hK
  omega

/-- **Korten's Non-Naturality Bridge (`avoid_does_not_require_largeness`):**
Even in a cryptographic world containing a `(t, pNum / pDen)`-secure size-`s` PRF family `F`
(which simultaneously forbids EVERY Razborov–Rudich `NaturalProofs.IsNaturalProperty` and EVERY
Razborov–Pich `IsProofNatural` system), any stretching truth-table generator
`G : BoolCircuit m (2 ^ ℓ)` (`m < 2 ^ ℓ`) STILL has an `Avoid` witness `y` certifying
`CircuitLowerBoundStmt ℓ s (unpackTruthTable y)` via a Useful + Constructive singleton property of
density `2 ^ -(2 ^ ℓ)` that strictly violates Largeness! -/
theorem avoid_does_not_require_largeness {ℓ s m K p pNum pDen t : ℕ}
    (hm : m < 2 ^ ℓ)
    (G : BoolCircuit m (2 ^ ℓ)) (hGen : IsTruthTableGen ℓ s m G)
    (F : Fin K → TruthTable ℓ)
    (hF_small : ∀ k : Fin K, NaturalProofs.ComputableInSize s (F k))
    (hF_sec : IsSecurePRF F t pNum pDen)
    (hThresh : pDen < pNum * 2 ^ (2 ^ ℓ)) :
    (¬ ∃ P : TruthTable ℓ → Prop, IsNaturalProperty P pNum pDen t s) ∧
    (¬ ∃ PS : CircuitLBProofSystem ℓ s, IsProofNatural PS p pNum pDen t) ∧
    ∃ y : Bits (2 ^ ℓ),
      AvoidsRange G y ∧
      CircuitLowerBoundStmt ℓ s (unpackTruthTable y) ∧
      NaturalProofs.IsUseful (SingletonAvoidProp y) s ∧
      NaturalProofs.IsConstructive (SingletonAvoidProp y) (2 * 2 ^ ℓ + 1) ∧
      ¬ NaturalProofs.IsLarge (SingletonAvoidProp y) pNum pDen := by
  obtain ⟨y, hy⟩ := rangeAvoidance_exists hm G
  have hsing := singleton_avoid_useful_constructive_not_large G y hGen hy
  have hclb : CircuitLowerBoundStmt ℓ s (unpackTruthTable y) :=
    (circuitLowerBoundStmt_iff_not_computableInSize _).mpr
      (avoid_truthTableGen_gives_circuit_floor G y hGen hy).1
  exact ⟨no_natural_proof_of_prf F hF_small hF_sec,
    (prg_refutes_short_natural_lb_proofs (p := p) F hF_small).2 hF_sec,
    y, hy, hclb, hsing.1, hsing.2.1, hsing.2.2.2.1 pNum pDen hThresh⟩


/-! ## Section 3 — Korten's Unified Explicit Constructions (`APEPP`): Hard Truth Tables, Matrix Rigidity & Bipartite Ramsey -/

/-! ### 3A. Explicit Hard Truth Tables Beyond Shannon's `2 ^ ℓ / (4 * ℓ)` Bound from `Avoid` -/

/-- Helper: whenever a finite set `S ⊆ Finset.univ` of `N`-bit strings has cardinality `≤ 2 ^ m`,
there exists a `Cslib` `BoolCircuit m N` whose range contains every `y ∈ S` (and if `S` is
nonempty, whose range is **exactly** `S`). -/
private theorem exists_circuit_covering_finset {m N : ℕ}
    (S : Finset (Bits N)) (hcard : S.card ≤ 2 ^ m) :
    ∃ G : BoolCircuit m N,
      (∀ y ∈ S, ∃ seed : Bits m, evalBool G seed = y) ∧
      (S.Nonempty → ∀ seed : Bits m, evalBool G seed ∈ S) := by
  classical
  let eS : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    let dec : Bits m → Bits N := fun seed =>
      if h : decodeNat seed < S.card then (eS.symm ⟨decodeNat seed, h⟩).1 else y₀
    obtain ⟨G, _, hG_ev⟩ := exists_multi_boolCircuit dec
    refine ⟨G, ?_, ?_⟩
    · intro y hy
      let idx : Fin S.card := eS ⟨y, hy⟩
      have hidx_lt : idx.val < 2 ^ m := lt_of_lt_of_le idx.isLt hcard
      refine ⟨encodeNat m idx.val, ?_⟩
      rw [hG_ev]
      simp only [dec, decodeNat_encodeNat m idx.val hidx_lt, idx.isLt, ↓reduceDIte]
      have hback : eS.symm ⟨idx.val, idx.isLt⟩ = ⟨y, hy⟩ := by
        change eS.symm (eS ⟨y, hy⟩) = ⟨y, hy⟩
        exact eS.symm_apply_apply _
      exact congrArg Subtype.val hback
    · intro _ seed
      rw [hG_ev]
      dsimp only [dec]
      split_ifs with h
      · exact (eS.symm ⟨decodeNat seed, h⟩).2
      · exact hy₀
  · let dec : Bits m → Bits N := fun _ => fun _ => false
    obtain ⟨G, _, hG_ev⟩ := exists_multi_boolCircuit dec
    refine ⟨G, ?_, fun h => (hne h).elim⟩
    intro y hy
    exact (hne ⟨y, hy⟩).elim

/-- Whenever `circuitCodeCount ℓ s ≤ 2 ^ m`, there exists a universal `Cslib` truth-table generator
`G : BoolCircuit m (2 ^ ℓ)` covering every Boolean function computable in size `≤ s`. -/
theorem exists_truthTableGen_of_circuitCode_bound (ℓ s m : ℕ)
    (hcard : circuitCodeCount ℓ s ≤ 2 ^ m) :
    ∃ G : BoolCircuit m (2 ^ ℓ), IsTruthTableGen ℓ s m G := by
  classical
  let S : Finset (Bits (2 ^ ℓ)) :=
    (Finset.univ.filter fun f : TruthTable ℓ => RangeAvoidance.ComputableInSize ℓ s f).image
      packTruthTable
  have hS_card : S.card ≤ 2 ^ m := by
    calc S.card
        ≤ (Finset.univ.filter fun f : TruthTable ℓ => RangeAvoidance.ComputableInSize ℓ s f).card :=
          Finset.card_image_le
      _ ≤ circuitCodeCount ℓ s := card_boolCircuit_truthTables_le ℓ s
      _ ≤ 2 ^ m := hcard
  obtain ⟨G, hG_cov, _⟩ := exists_circuit_covering_finset S hS_card
  refine ⟨G, fun f hf => ?_⟩
  have hmem : packTruthTable f ∈ S :=
    Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩
  obtain ⟨seed, hseed⟩ := hG_cov (packTruthTable f) hmem
  refine ⟨seed, fun x => ?_⟩
  rw [hseed]
  change unpackTruthTable (packTruthTable f) x = f x
  rw [unpackTruthTable_packTruthTable]

/-- Helper from `RangeAvoidance`: `8 * ℓ < 2 ^ ℓ` for all `ℓ ≥ 6`. -/
private theorem eight_mul_lt_pow_two : ∀ ℓ : ℕ, 6 ≤ ℓ → 8 * ℓ < 2 ^ ℓ
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, _ => by decide
  | k + 7, _ => by
    have ih := eight_mul_lt_pow_two (k + 6) (by omega)
    rw [pow_succ']
    omega

/-- **Existence of Stretching Universal Shannon Truth-Table Generator (`exists_universal_truthTableGen_shannon`):**
For EVERY `ℓ ≥ 6`, letting `s = 2 ^ ℓ / (4 * ℓ)` and `m = ℓ + (2 * ℓ + 3) * s`, we have `m < 2 ^ ℓ`
and there exists a stretching `Cslib` truth-table generator `G_tt : BoolCircuit m (2 ^ ℓ)` for
size-`s` circuits (built from `RangeAvoidance.CircuitCode`). -/
theorem exists_universal_truthTableGen_shannon (ℓ : ℕ) (hℓ : 6 ≤ ℓ) :
    let s := 2 ^ ℓ / (4 * ℓ)
    let m := ℓ + (2 * ℓ + 3) * s
    m < 2 ^ ℓ ∧ ∃ G : BoolCircuit m (2 ^ ℓ), IsTruthTableGen ℓ s m G := by
  intro s m
  have h8 : 8 * ℓ < 2 ^ ℓ := eight_mul_lt_pow_two ℓ hℓ
  have hmul : 4 * ℓ * s ≤ 2 ^ ℓ := Nat.mul_div_le (2 ^ ℓ) (4 * ℓ)
  have h2s : 2 * s ≤ 2 ^ ℓ := le_trans (Nat.mul_le_mul_right s (by omega)) hmul
  have hls : ℓ + s + 1 ≤ 2 ^ ℓ := by omega
  have h5 : 5 * (ℓ + s + 1) ^ 2 ≤ 2 ^ (2 * ℓ + 3) := by
    calc 5 * (ℓ + s + 1) ^ 2
        ≤ 8 * (2 ^ ℓ) ^ 2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hls 2)
      _ = 2 ^ 3 * 2 ^ (2 * ℓ) := by rw [← pow_mul, mul_comm ℓ 2]; norm_num
      _ = 2 ^ (2 * ℓ + 3) := by rw [← pow_add, add_comm]
  have hcard : circuitCodeCount ℓ s ≤ 2 ^ m := by
    unfold circuitCodeCount
    calc (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s
        ≤ 2 ^ ℓ * (2 ^ (2 * ℓ + 3)) ^ s := Nat.mul_le_mul hls (Nat.pow_le_pow_left h5 s)
      _ = 2 ^ m := by rw [← pow_mul, ← pow_add]
  have hm_lt : m < 2 ^ ℓ := by
    have h12 : (8 * ℓ + 12) * s ≤ 12 * ℓ * s := Nat.mul_le_mul_right s (by omega)
    have h4 : 4 * m < 4 * 2 ^ ℓ := by dsimp only [m]; linarith
    omega
  exact ⟨hm_lt, exists_truthTableGen_of_circuitCode_bound ℓ s m hcard⟩

/-- **Explicit Hard Truth Tables Beating Shannon's Bound from `Avoid`
(`avoid_universal_gen_beats_shannon`):**
1. For EVERY `ℓ ≥ 6`, ANY string `y` avoiding ANY truth-table generator `G : BoolCircuit m (2 ^ ℓ)`
   for size `s = 2 ^ ℓ / (4 * ℓ)` yields an explicit Boolean function `unpackTruthTable y` requiring
   strictly more than `2 ^ ℓ / (4 * ℓ)` `Cslib` De Morgan gates.
2. In particular, feeding the universal `CircuitCode` generator `G_tt` to ANY `AvoidSolver` produces
   an explicit Boolean function beating `2 ^ ℓ / (4 * ℓ)` gates (and `> 1024` gates at `ℓ = 16`). -/
theorem avoid_universal_gen_beats_shannon (ℓ : ℕ) (hℓ : 6 ≤ ℓ) :
    (∀ (m : ℕ) (G : BoolCircuit m (2 ^ ℓ)) (y : Bits (2 ^ ℓ)),
      IsTruthTableGen ℓ (2 ^ ℓ / (4 * ℓ)) m G →
      AvoidsRange G y →
      CircuitLowerBoundStmt ℓ (2 ^ ℓ / (4 * ℓ)) (unpackTruthTable y) ∧
      ∀ C : BoolCircuit ℓ 1,
        (∀ x : Bits ℓ, evalBool C x 0 = unpackTruthTable y x) → 2 ^ ℓ / (4 * ℓ) < C.size) ∧
    (∃ (m : ℕ) (G : BoolCircuit m (2 ^ ℓ)),
      m < 2 ^ ℓ ∧
      IsTruthTableGen ℓ (2 ^ ℓ / (4 * ℓ)) m G ∧
      ∀ O : AvoidSolver m (2 ^ ℓ),
        CircuitLowerBoundStmt ℓ (2 ^ ℓ / (4 * ℓ)) (unpackTruthTable (O.solve G)) ∧
        ∀ C : BoolCircuit ℓ 1,
          (∀ x : Bits ℓ, evalBool C x 0 = unpackTruthTable (O.solve G) x) →
            2 ^ ℓ / (4 * ℓ) < C.size) := by
  have hstep : ∀ (m : ℕ) (G : BoolCircuit m (2 ^ ℓ)) (y : Bits (2 ^ ℓ)),
      IsTruthTableGen ℓ (2 ^ ℓ / (4 * ℓ)) m G →
      AvoidsRange G y →
      CircuitLowerBoundStmt ℓ (2 ^ ℓ / (4 * ℓ)) (unpackTruthTable y) ∧
      ∀ C : BoolCircuit ℓ 1,
        (∀ x : Bits ℓ, evalBool C x 0 = unpackTruthTable y x) → 2 ^ ℓ / (4 * ℓ) < C.size := by
    intro m G y hGen hAv
    obtain ⟨hnot, hgt⟩ := avoid_truthTableGen_gives_circuit_floor G y hGen hAv
    exact ⟨(circuitLowerBoundStmt_iff_not_computableInSize _).mpr hnot, hgt⟩
  obtain ⟨hm_lt, G, hGen⟩ := exists_universal_truthTableGen_shannon ℓ hℓ
  exact ⟨hstep, _, G, hm_lt, hGen, fun O => hstep _ G (O.solve G) hGen (O.avoids G)⟩

/-- Multi-output `MultiCircuitCode` generator existence: whenever `multiCircuitCodeCount ℓ k s ≤ 2 ^ m`,
there exists a `Cslib` generator `G : BoolCircuit m (2 ^ ℓ * k)` covering the flattened output
tables of ALL `BoolCircuit ℓ k` circuits of size `≤ s`. -/
theorem exists_multiCircuit_table_gen (ℓ k s m : ℕ)
    (hcard : multiCircuitCodeCount ℓ k s ≤ 2 ^ m) :
    ∃ G : BoolCircuit m (2 ^ ℓ * k),
      ∀ C : BoolCircuit ℓ k, C.size ≤ s →
        ∃ seed : Bits m,
          ∀ (i : Fin (2 ^ ℓ)) (j : Fin k),
            getBlock (evalBool G seed) i j = evalBool C (encodeNat ℓ i.val) j := by
  classical
  let packFn : (Bits ℓ → Bits k) → Bits (2 ^ ℓ * k) :=
    fun f => packBlocks fun i => f (encodeNat ℓ i.val)
  let S : Finset (Bits (2 ^ ℓ * k)) :=
    (Finset.univ.filter fun f : Bits ℓ → Bits k => MultiComputableInSize ℓ k s f).image packFn
  have hS_card : S.card ≤ 2 ^ m := by
    calc S.card
        ≤ (Finset.univ.filter fun f : Bits ℓ → Bits k => MultiComputableInSize ℓ k s f).card :=
          Finset.card_image_le
      _ ≤ multiCircuitCodeCount ℓ k s := card_multiCircuit_functions_le ℓ k s
      _ ≤ 2 ^ m := hcard
  obtain ⟨G, hG_cov, _⟩ := exists_circuit_covering_finset S hS_card
  refine ⟨G, fun C hCsz => ?_⟩
  have hmem : packFn (evalBool C) ∈ S :=
    Finset.mem_image.mpr ⟨evalBool C,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨C, hCsz, fun _ => rfl⟩⟩, rfl⟩
  obtain ⟨seed, hseed⟩ := hG_cov _ hmem
  refine ⟨seed, fun i j => ?_⟩
  rw [hseed]
  simp only [packFn, getBlock_packBlocks]

/-! ### 3B. Valiant's Matrix Rigidity over `𝔽₂` from `Avoid` -/

/-- Canonical map `Bool → 𝔽₂ = ZMod 2`. -/
def boolToF2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Canonical map `𝔽₂ = ZMod 2 → Bool`. -/
def f2ToBool (x : ZMod 2) : Bool := decide (x = 1)

@[simp] theorem f2ToBool_boolToF2 (b : Bool) : f2ToBool (boolToF2 b) = b := by
  cases b <;> decide

@[simp] theorem boolToF2_f2ToBool (x : ZMod 2) : boolToF2 (f2ToBool x) = x := by
  fin_cases x <;> rfl

/-- Unpack an `(N * N)`-bit vector into an `N × N` matrix over `𝔽₂ = ZMod 2`. -/
def unpackMatrix {N : ℕ} (y : Bits (N * N)) : Matrix (Fin N) (Fin N) (ZMod 2) :=
  Matrix.of fun i j => boolToF2 (y (finProdFinEquiv (i, j)))

/-- Pack an `N × N` matrix over `𝔽₂ = ZMod 2` into an `(N * N)`-bit vector. -/
def packMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod 2)) : Bits (N * N) :=
  fun idx => f2ToBool (M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)

@[simp] theorem packMatrix_unpackMatrix {N : ℕ} (y : Bits (N * N)) :
    packMatrix (unpackMatrix y) = y := by
  funext idx
  simp only [packMatrix, unpackMatrix, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply,
    f2ToBool_boolToF2]

@[simp] theorem unpackMatrix_packMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod 2)) :
    unpackMatrix (packMatrix M) = M := by
  ext i j
  simp only [unpackMatrix, packMatrix, Matrix.of_apply, Equiv.symm_apply_apply, boolToF2_f2ToBool]

/-- Explicit outer-product rank-`≤ r` predicate over `𝔽₂`: `A = U * V` with inner dimension `r`. -/
def HasRankLe {N : ℕ} (r : ℕ) (A : Matrix (Fin N) (Fin N) (ZMod 2)) : Prop :=
  ∃ (U : Matrix (Fin N) (Fin r) (ZMod 2)) (V : Matrix (Fin r) (Fin N) (ZMod 2)), A = U * V

/-- **Exact Equivalence between `HasRankLe` and Mathlib's `Matrix.rank` over `𝔽₂`:**
`HasRankLe r A ↔ A.rank ≤ r`. -/
theorem hasRankLe_iff_rank_le {N : ℕ} (r : ℕ) (A : Matrix (Fin N) (Fin N) (ZMod 2)) :
    HasRankLe r A ↔ A.rank ≤ r := by
  constructor
  · rintro ⟨U, V, rfl⟩
    calc (U * V).rank ≤ U.rank := Matrix.rank_mul_le_left U V
      _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width U
      _ = r := Fintype.card_fin r
  · intro hr
    let f := A.mulVecLin
    let e : LinearMap.range f ≃ₗ[ZMod 2] (Fin A.rank → ZMod 2) :=
      (Module.finBasis (ZMod 2) (LinearMap.range f)).equivFun
    let b := (LinearMap.range f).subtype.comp e.symm.toLinearMap
    let c := e.toLinearMap.comp f.rangeRestrict
    have hbc : b.comp c = f := by
      apply LinearMap.ext
      intro x
      change (e.symm (e (f.rangeRestrict x))).val = f x
      rw [e.symm_apply_apply]
      rfl
    have hA : A = b.toMatrix' * c.toMatrix' := by
      rw [← LinearMap.toMatrix'_comp, hbc]
      exact (LinearMap.toMatrix'_toLin' A).symm
    let U : Matrix (Fin N) (Fin r) (ZMod 2) := Matrix.of fun i k =>
      if hk : k.val < A.rank then b.toMatrix' i ⟨k.val, hk⟩ else 0
    let V : Matrix (Fin r) (Fin N) (ZMod 2) := Matrix.of fun k j =>
      if hk : k.val < A.rank then c.toMatrix' ⟨k.val, hk⟩ j else 0
    refine ⟨U, V, ?_⟩
    rw [hA]
    ext i j
    simp only [Matrix.mul_apply, U, V, Matrix.of_apply]
    symm
    calc ∑ k : Fin r, (if hk : k.val < A.rank then b.toMatrix' i ⟨k.val, hk⟩ else 0) *
            (if hk : k.val < A.rank then c.toMatrix' ⟨k.val, hk⟩ j else 0)
        = ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.val < A.rank),
            (if hk : k.val < A.rank then b.toMatrix' i ⟨k.val, hk⟩ else 0) *
            (if hk : k.val < A.rank then c.toMatrix' ⟨k.val, hk⟩ j else 0) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro k _ hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp [hk]
      _ = ∑ t : Fin A.rank, b.toMatrix' i t * c.toMatrix' t j := by
          refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ _ k₂ _ hEq
            exact Fin.ext (by simpa using congrArg Fin.val hEq)
          · intro t _
            refine ⟨⟨t.val, lt_of_lt_of_le t.isLt hr⟩, ?_, by ext; rfl⟩
            simp [t.isLt]
          · intro k hk
            have hklt : k.val < A.rank := (Finset.mem_filter.mp hk).2
            simp [hklt]

/-- Entrywise Hamming distance between two `N × N` matrices over `𝔽₂`. -/
def matrixHammingDist {N : ℕ} (A B : Matrix (Fin N) (Fin N) (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin N => A p.1 p.2 ≠ B p.1 p.2).card

/-- Sparsity (number of nonzero entries) of an `N × N` matrix over `𝔽₂`. -/
def matrixSparsity {N : ℕ} (S : Matrix (Fin N) (Fin N) (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin N => S p.1 p.2 ≠ 0).card

theorem matrixHammingDist_eq_sparsity_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) (ZMod 2)) :
    matrixHammingDist A B = matrixSparsity (A - B) := by
  unfold matrixHammingDist matrixSparsity
  congr 1
  ext p
  simp [sub_ne_zero]

/-- **Valiant Matrix Rigidity over `𝔽₂` (`IsRigidMatrix N r s M`):**
Matrix `M` cannot be reduced to rank `≤ r` over `𝔽₂` by modifying `≤ s` entries
(`∀ L, HasRankLe r L → s < matrixHammingDist M L`). -/
def IsRigidMatrix (N r s : ℕ) (M : Matrix (Fin N) (Fin N) (ZMod 2)) : Prop :=
  ∀ L : Matrix (Fin N) (Fin N) (ZMod 2), HasRankLe r L → s < matrixHammingDist M L

theorem isRigidMatrix_iff_no_decomp {N r s : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod 2)) :
    IsRigidMatrix N r s M ↔
      ∀ (L S : Matrix (Fin N) (Fin N) (ZMod 2)),
        HasRankLe r L → matrixSparsity S ≤ s → M ≠ L + S := by
  constructor
  · intro hRig L S hL hS hEq
    have hgt := hRig L hL
    have hdist : matrixHammingDist M L = matrixSparsity S := by
      rw [matrixHammingDist_eq_sparsity_sub, hEq, add_sub_cancel_left]
    omega
  · intro hno L hL
    by_contra hle
    have hsp : matrixSparsity (M - L) ≤ s := by
      rw [← matrixHammingDist_eq_sparsity_sub]
      omega
    exact hno L (M - L) hL hsp (by abel)

/-- Finite subtype of `s`-sparse `N × N` matrices over `𝔽₂`. -/
abbrev SparseF2Matrix (N s : ℕ) : Type :=
  { S : Matrix (Fin N) (Fin N) (ZMod 2) // matrixSparsity S ≤ s }

private theorem hammingDist_packMatrix_zero {N : ℕ} (S : Matrix (Fin N) (Fin N) (ZMod 2)) :
    hammingDist (packMatrix S) (fun _ : Fin (N * N) => false) = matrixSparsity S := by
  unfold hammingDist matrixSparsity
  refine Finset.card_bij (fun idx _ => finProdFinEquiv.symm idx) ?_ ?_ ?_
  · intro idx hidx
    rw [Finset.mem_filter] at hidx ⊢
    refine ⟨Finset.mem_univ _, fun hzero => hidx.2 ?_⟩
    unfold packMatrix
    rw [hzero]
    rfl
  · intro a _ b _ hEq
    exact finProdFinEquiv.symm.injective hEq
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨finProdFinEquiv p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      finProdFinEquiv.symm_apply_apply p⟩
    simp only [packMatrix, Equiv.symm_apply_apply]
    have hne : S p.1 p.2 ≠ 0 := hp.2
    generalize S p.1 p.2 = v at hne ⊢
    fin_cases v
    · exact (hne rfl).elim
    · decide

/-- Exact cardinality of `SparseF2Matrix N s`: `hammingBallVolume 2 (N * N) s`. -/
theorem card_sparseF2Matrix (N s : ℕ) :
    Fintype.card (SparseF2Matrix N s) = hammingBallVolume 2 (N * N) s := by
  have hbij : Fintype.card (SparseF2Matrix N s) =
      (hammingBall (fun _ : Fin (N * N) => false) s).card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun S _ => packMatrix S) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and,
        hammingDist_packMatrix_zero]
      exact hS
    · intro S₁ _ S₂ _ hEq
      have := congrArg unpackMatrix hEq
      simpa using this
    · intro y hy
      simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨unpackMatrix y, ?_, packMatrix_unpackMatrix y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsp : matrixSparsity (unpackMatrix y) = hammingDist y (fun _ : Fin (N * N) => false) := by
        simpa only [packMatrix_unpackMatrix] using (hammingDist_packMatrix_zero (unpackMatrix y)).symm
      omega
  rw [hbij, card_hammingBall]
  simp [Fintype.card_bool]

/-- Explicit finite code space for non-`(r, s)`-rigid `N × N` matrices over `𝔽₂`:
factorization `(U, V)` plus sparse perturbation `S`. -/
abbrev RigidityCode (N r s : ℕ) : Type :=
  Matrix (Fin N) (Fin r) (ZMod 2) × Matrix (Fin r) (Fin N) (ZMod 2) × SparseF2Matrix N s

/-- Decode `(U, V, S)` to `U * V + S`. -/
def decodeRigidityCode {N r s : ℕ} (code : RigidityCode N r s) : Matrix (Fin N) (Fin N) (ZMod 2) :=
  code.1 * code.2.1 + code.2.2.1

private theorem card_f2_matrix (a b : ℕ) :
    Fintype.card (Matrix (Fin a) (Fin b) (ZMod 2)) = 2 ^ (a * b) := by
  have h : Fintype.card (Matrix (Fin a) (Fin b) (ZMod 2)) =
      Fintype.card (Fin a → Fin b → ZMod 2) := rfl
  rw [h]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm b a]

theorem card_rigidityCode (N r s : ℕ) :
    Fintype.card (RigidityCode N r s) = 2 ^ (2 * N * r) * hammingBallVolume 2 (N * N) s := by
  simp only [RigidityCode, Fintype.card_prod, card_sparseF2Matrix, card_f2_matrix]
  rw [← mul_assoc, ← pow_add]
  congr 2
  ring

/-- **Exact Counting Bound on Non-Rigid `𝔽₂` Matrices (`card_nonRigid_f2_le`):**
Proved directly via `Compression.card_recovered_le` over `RigidityCode N r s`. -/
theorem card_nonRigid_f2_le (N r s : ℕ) :
    open Classical in
    (Finset.univ.filter fun M : Matrix (Fin N) (Fin N) (ZMod 2) => ¬ IsRigidMatrix N r s M).card ≤
      2 ^ (2 * N * r) * hammingBallVolume 2 (N * N) s := by
  classical
  let defaultCode : RigidityCode N r s := (0, 0, ⟨0, by simp [matrixSparsity]⟩)
  let enc : Matrix (Fin N) (Fin N) (ZMod 2) → RigidityCode N r s := fun M =>
    if h : ∃ code : RigidityCode N r s, decodeRigidityCode code = M then Classical.choose h
    else defaultCode
  have hsub :
      (Finset.univ.filter fun M : Matrix (Fin N) (Fin N) (ZMod 2) => ¬ IsRigidMatrix N r s M) ⊆
      (Finset.univ.filter fun M : Matrix (Fin N) (Fin N) (ZMod 2) => decodeRigidityCode (enc M) = M) := by
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    rw [isRigidMatrix_iff_no_decomp] at hM
    push Not at hM
    rcases hM with ⟨L, S, ⟨U, V, rfl⟩, hS, hEq⟩
    have hex : ∃ code : RigidityCode N r s, decodeRigidityCode code = M :=
      ⟨(U, V, ⟨S, hS⟩), hEq.symm⟩
    simp only [enc, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  calc (Finset.univ.filter fun M : Matrix (Fin N) (Fin N) (ZMod 2) => ¬ IsRigidMatrix N r s M).card
      ≤ (Finset.univ.filter fun M : Matrix (Fin N) (Fin N) (ZMod 2) =>
          decodeRigidityCode (enc M) = M).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (RigidityCode N r s) := card_recovered_le enc decodeRigidityCode
    _ = 2 ^ (2 * N * r) * hammingBallVolume 2 (N * N) s := card_rigidityCode N r s

/-- **Valiant's Matrix Rigidity Existence Theorem over `𝔽₂` (`exists_rigid_matrix_f2`):**
Whenever `2 ^ (2 * N * r) * hammingBallVolume 2 (N * N) s < 2 ^ (N * N)`, there unconditionally
exists an `(r, s)`-rigid `N × N` matrix over `𝔽₂`. -/
theorem exists_rigid_matrix_f2 {N r s : ℕ}
    (hcount : 2 ^ (2 * N * r) * hammingBallVolume 2 (N * N) s < 2 ^ (N * N)) :
    ∃ M : Matrix (Fin N) (Fin N) (ZMod 2), IsRigidMatrix N r s M := by
  classical
  by_contra hno
  push Not at hno
  have hfilt :
      (Finset.univ.filter fun M : Matrix (Fin N) (Fin N) (ZMod 2) => ¬ IsRigidMatrix N r s M) =
        Finset.univ := Finset.filter_true_of_mem fun M _ => hno M
  have hle := card_nonRigid_f2_le N r s
  rw [hfilt, Finset.card_univ, card_f2_matrix] at hle
  omega

/-- **Unconditional Linear-Rank, Quadratic-Sparsity Rigidity over `𝔽₂`
(`exists_linear_rank_quadratic_rigid_matrix_f2`):**
For EVERY `N ≥ 1`, there exists an `N × N` matrix over `𝔽₂` that is `(N / 4, N ^ 2 / 16)`-rigid
(cannot be reduced to rank `≤ N / 4` by altering `≤ N ^ 2 / 16` entries). Proved purely symbolically
via `MetaComplexityOWFFloor.hammingBallVolume_binary_chernoff`! -/
theorem exists_linear_rank_quadratic_rigid_matrix_f2 (N : ℕ) (hN : 1 ≤ N) :
    ∃ M : Matrix (Fin N) (Fin N) (ZMod 2), IsRigidMatrix N (N / 4) (N * N / 16) M := by
  set M := N * N
  set r := N / 4
  set s := M / 16
  have hM_pos : 0 < M := Nat.mul_pos hN hN
  have hs_le : 16 * s ≤ M := Nat.mul_div_le M 16
  have hr_le : 4 * r ≤ N := Nat.mul_div_le N 4
  have h2Nr : 2 * (2 * N * r) ≤ M := by
    have h1 : 4 * r * N ≤ M := Nat.mul_le_mul_right N hr_le
    have h2 : 2 * (2 * N * r) = 4 * r * N := by ring
    omega
  have hchern := hammingBallVolume_binary_chernoff M s 1 16 (by omega) (by decide)
  simp only [one_pow, one_mul, show 16 - 1 = 15 from rfl] at hchern
  have hchern16 : (15 ^ (M - s)) ^ 16 * (hammingBallVolume 2 M s) ^ 16 ≤ (16 ^ M) ^ 16 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hchern 16
  have h15_exp : 15 * M ≤ 16 * (M - s) := by omega
  have h15_le : (15 ^ 15) ^ M ≤ (15 ^ (M - s)) ^ 16 := by
    rw [← pow_mul, ← pow_mul, mul_comm (M - s) 16]
    exact Nat.pow_le_pow_right (by decide) h15_exp
  have h16_const : 16 ^ 16 < 2 ^ 6 * 15 ^ 15 := by decide
  have h16_pow : (16 ^ M) ^ 16 < (2 ^ 6 * 15 ^ 15) ^ M := by
    rw [← pow_mul, mul_comm M 16, pow_mul]
    exact Nat.pow_lt_pow_left h16_const (Nat.ne_of_gt hM_pos)
  have hV16 : (hammingBallVolume 2 M s) ^ 16 < (2 ^ 6) ^ M := by
    have hmul : (15 ^ 15) ^ M * (hammingBallVolume 2 M s) ^ 16 < (15 ^ 15) ^ M * (2 ^ 6) ^ M := by
      calc (15 ^ 15) ^ M * (hammingBallVolume 2 M s) ^ 16
          ≤ (15 ^ (M - s)) ^ 16 * (hammingBallVolume 2 M s) ^ 16 :=
            Nat.mul_le_mul_right _ h15_le
        _ ≤ (16 ^ M) ^ 16 := hchern16
        _ < (2 ^ 6 * 15 ^ 15) ^ M := h16_pow
        _ = (15 ^ 15) ^ M * (2 ^ 6) ^ M := by rw [mul_pow, mul_comm]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have htot16 : (2 ^ (2 * N * r) * hammingBallVolume 2 M s) ^ 16 < (2 ^ M) ^ 16 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have hpowL : 2 ^ (2 * N * r * 16) ≤ 2 ^ (8 * M) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpowV : (hammingBallVolume 2 M s) ^ 16 < 2 ^ (6 * M) := by
      simpa only [← pow_mul] using hV16
    calc 2 ^ (2 * N * r * 16) * (hammingBallVolume 2 M s) ^ 16
        < 2 ^ (8 * M) * 2 ^ (6 * M) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ hpowL)
            (Nat.mul_lt_mul_of_pos_left hpowV (Nat.pow_pos (by decide)))
      _ = 2 ^ (14 * M) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (M * 16) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : 2 ^ (2 * N * r) * hammingBallVolume 2 M s < 2 ^ M :=
    (Nat.pow_lt_pow_iff_left (by decide : 16 ≠ 0)).mp htot16
  exact exists_rigid_matrix_f2 hlt

/-- A `Cslib` circuit `G : BoolCircuit m (N * N)` is a **Matrix-Rigidity Generator** for `(N, r, s)`
if every non-`(r, s)`-rigid `N × N` matrix over `𝔽₂` (every `L + S` with `HasRankLe r L` and
`matrixSparsity S ≤ s`) is generated by some `m`-bit seed. -/
def IsRigidityGen (N r s m : ℕ) (G : BoolCircuit m (N * N)) : Prop :=
  ∀ (L S : Matrix (Fin N) (Fin N) (ZMod 2)),
    HasRankLe r L → matrixSparsity S ≤ s →
    ∃ seed : Bits m, unpackMatrix (evalBool G seed) = L + S

/-- **Korten's `Avoid` → Explicit Rigid Matrix Theorem (`avoid_rigidity_gen_yields_rigid_matrix`):**
Any string `y : Bits (N * N)` avoiding a `(N, r, s)` matrix-rigidity generator `G` unconditionally
unpacks to an `(r, s)`-rigid `N × N` matrix over `𝔽₂`! -/
theorem avoid_rigidity_gen_yields_rigid_matrix {N r s m : ℕ}
    (G : BoolCircuit m (N * N)) (y : Bits (N * N))
    (hGen : IsRigidityGen N r s m G) (hAvoid : AvoidsRange G y) :
    IsRigidMatrix N r s (unpackMatrix y) := by
  rw [isRigidMatrix_iff_no_decomp]
  intro L S hL hS hEq
  obtain ⟨seed, hseed⟩ := hGen L S hL hS
  apply hAvoid seed
  have := congrArg packMatrix (hseed.trans hEq.symm)
  simpa using this

/-- Existence of a stretching `Cslib` rigidity generator whenever
`2 ^ (2 * N * r) * hammingBallVolume 2 (N * N) s ≤ 2 ^ m` and `m < N * N`. -/
theorem exists_stretching_rigidity_gen {N r s m : ℕ}
    (hcard : 2 ^ (2 * N * r) * hammingBallVolume 2 (N * N) s ≤ 2 ^ m) (hm : m < N * N) :
    ∃ G : StretchCircuit m (N * N), IsRigidityGen N r s m G.circuit := by
  classical
  let nonRig : Finset (Bits (N * N)) :=
    (Finset.univ.filter fun M : Matrix (Fin N) (Fin N) (ZMod 2) =>
      ¬ IsRigidMatrix N r s M).image packMatrix
  have hS_card : nonRig.card ≤ 2 ^ m := by
    calc nonRig.card
        ≤ (Finset.univ.filter fun M : Matrix (Fin N) (Fin N) (ZMod 2) =>
            ¬ IsRigidMatrix N r s M).card := Finset.card_image_le
      _ ≤ 2 ^ (2 * N * r) * hammingBallVolume 2 (N * N) s := card_nonRigid_f2_le N r s
      _ ≤ 2 ^ m := hcard
  obtain ⟨G, hG_cov, _⟩ := exists_circuit_covering_finset nonRig hS_card
  refine ⟨⟨G, hm⟩, fun L S hL hS => ?_⟩
  have hnot : ¬ IsRigidMatrix N r s (L + S) := by
    rw [isRigidMatrix_iff_no_decomp]
    push Not
    exact ⟨L, S, hL, hS, rfl⟩
  have hmem : packMatrix (L + S) ∈ nonRig :=
    Finset.mem_image.mpr ⟨L + S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩
  obtain ⟨seed, hseed⟩ := hG_cov _ hmem
  exact ⟨seed, by rw [hseed, unpackMatrix_packMatrix]⟩

/-! ### 3C. Explicit Bipartite Ramsey Matrices from `Avoid` -/

/-- Unpack an `(N * N)`-bit vector into an `N × N` Boolean bipartite adjacency matrix. -/
def unpackBoolMatrix {N : ℕ} (y : Bits (N * N)) : Fin N → Fin N → Bool :=
  fun i j => y (finProdFinEquiv (i, j))

/-- Pack an `N × N` Boolean bipartite adjacency matrix into an `(N * N)`-bit vector. -/
def packBoolMatrix {N : ℕ} (M : Fin N → Fin N → Bool) : Bits (N * N) :=
  fun idx => M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

@[simp] theorem packBoolMatrix_unpackBoolMatrix {N : ℕ} (y : Bits (N * N)) :
    packBoolMatrix (unpackBoolMatrix y) = y := by
  funext idx
  simp only [packBoolMatrix, unpackBoolMatrix, Prod.mk.eta, Equiv.apply_symm_apply]

@[simp] theorem unpackBoolMatrix_packBoolMatrix {N : ℕ} (M : Fin N → Fin N → Bool) :
    unpackBoolMatrix (packBoolMatrix M) = M := by
  funext i j
  simp only [unpackBoolMatrix, packBoolMatrix, Equiv.symm_apply_apply]

/-- An `N × N` Boolean matrix `M` contains a `k × k` monochromatic combinatorial rectangle. -/
def HasMonoSubmatrix (N k : ℕ) (M : Fin N → Fin N → Bool) : Prop :=
  ∃ (A B : Finset (Fin N)) (c : Bool),
    A.card = k ∧ B.card = k ∧ ∀ i ∈ A, ∀ j ∈ B, M i j = c

/-- **Bipartite Ramsey Matrix (`IsBipartiteRamsey N k M`):**
`M` has NO `k × k` all-`true` or all-`false` combinatorial rectangle. -/
def IsBipartiteRamsey (N k : ℕ) (M : Fin N → Fin N → Bool) : Prop :=
  ¬ HasMonoSubmatrix N k M

/-- Exact number of `N × N` Boolean matrices constant with value `c` on a fixed `k × k` rectangle
`A × B` is `2 ^ (N * N - k * k)`. -/
private theorem card_mono_rect_matrices {N k : ℕ}
    (A B : Finset (Fin N)) (hA : A.card = k) (hB : B.card = k) (c : Bool) :
    (Finset.univ.filter fun M : Fin N → Fin N → Bool => ∀ i ∈ A, ∀ j ∈ B, M i j = c).card =
      2 ^ (N * N - k * k) := by
  let rect : Finset (Fin N × Fin N) := A ×ˢ B
  let F : (Fin N × Fin N) → Finset Bool := fun p => if p ∈ rect then {c} else Finset.univ
  have hbij :
      (Finset.univ.filter fun M : Fin N → Fin N → Bool => ∀ i ∈ A, ∀ j ∈ B, M i j = c).card =
        (Fintype.piFinset F).card := by
    refine Finset.card_bij (fun M _ p => M p.1 p.2) ?_ ?_ ?_
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
      rw [Fintype.mem_piFinset]
      intro p
      dsimp only [F, rect]
      split_ifs with hp
      · rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
        simp [hM p.1 hi p.2 hj]
      · exact Finset.mem_univ _
    · intro M₁ _ M₂ _ hEq
      funext i j
      exact congrFun hEq (i, j)
    · intro g hg
      rw [Fintype.mem_piFinset] at hg
      refine ⟨fun i j => g (i, j), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi j hj
      have hgp := hg (i, j)
      have hmem : (i, j) ∈ rect := Finset.mem_product.mpr ⟨hi, hj⟩
      simp only [F, hmem, ↓reduceIte, Finset.mem_singleton] at hgp
      exact hgp
  rw [hbij, Fintype.card_piFinset]
  have hcardF : ∀ p : Fin N × Fin N, (F p).card = if p ∈ rect then 1 else 2 := by
    intro p
    dsimp only [F]
    split_ifs <;> simp
  simp_rw [hcardF]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hrect_card : rect.card = k * k := by
    simp [rect, Finset.card_product, hA, hB]
  have hcompl : (Finset.univ.filter fun p : Fin N × Fin N => p ∉ rect).card + rect.card =
      Fintype.card (Fin N × Fin N) := by
    have hunion : (Finset.univ.filter fun p : Fin N × Fin N => p ∉ rect) ∪ rect = Finset.univ := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint (Finset.univ.filter fun p : Fin N × Fin N => p ∉ rect) rect := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1
      exact hp1 hp2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin] at hcompl
  omega

/-- **Exact Counting Bound on Non-Ramsey `N × N` Boolean Matrices (`card_nonRamsey_le`):**
At most `2 * (N.choose k) ^ 2 * 2 ^ (N * N - k * k)` Boolean matrices of size `N × N` contain a
`k × k` monochromatic submatrix. -/
theorem card_nonRamsey_le (N k : ℕ) :
    open Classical in
    (Finset.univ.filter fun M : Fin N → Fin N → Bool => HasMonoSubmatrix N k M).card ≤
      2 * (N.choose k) ^ 2 * 2 ^ (N * N - k * k) := by
  classical
  let choices : Finset (Finset (Fin N) × Finset (Fin N) × Bool) :=
    (Finset.powersetCard k (Finset.univ : Finset (Fin N))) ×ˢ
      ((Finset.powersetCard k (Finset.univ : Finset (Fin N))) ×ˢ (Finset.univ : Finset Bool))
  let badFor (q : Finset (Fin N) × Finset (Fin N) × Bool) : Finset (Fin N → Fin N → Bool) :=
    Finset.univ.filter fun M => ∀ i ∈ q.1, ∀ j ∈ q.2.1, M i j = q.2.2
  have hsub :
      (Finset.univ.filter fun M : Fin N → Fin N → Bool => HasMonoSubmatrix N k M) ⊆
        choices.biUnion badFor := by
    intro M hM
    rcases (Finset.mem_filter.mp hM).2 with ⟨A, B, c, hA, hB, hmono⟩
    refine Finset.mem_biUnion.mpr ⟨(A, B, c), ?_, ?_⟩
    · simp only [choices, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ,
        Finset.mem_univ, true_and, and_true]
      exact ⟨hA, hB⟩
    · simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmono
  have hterm : ∀ q ∈ choices, (badFor q).card = 2 ^ (N * N - k * k) := by
    intro q hq
    simp only [choices, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ,
      Finset.mem_univ, true_and, and_true] at hq
    exact card_mono_rect_matrices q.1 q.2.1 hq.1 hq.2 q.2.2
  calc (Finset.univ.filter fun M : Fin N → Fin N → Bool => HasMonoSubmatrix N k M).card
      ≤ (choices.biUnion badFor).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ choices, (badFor q).card := Finset.card_biUnion_le
    _ = ∑ _q ∈ choices, 2 ^ (N * N - k * k) := Finset.sum_congr rfl hterm
    _ = choices.card * 2 ^ (N * N - k * k) := by simp [Finset.sum_const]
    _ = 2 * (N.choose k) ^ 2 * 2 ^ (N * N - k * k) := by
        simp only [choices, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, Fintype.card_bool]
        ring

/-- **Bipartite Ramsey Existence Theorem (`exists_bipartite_ramsey`):**
Whenever `k ≤ N` and `2 * (N.choose k) ^ 2 < 2 ^ (k * k)`, there unconditionally exists an
`N × N` bipartite Ramsey matrix avoiding every `k × k` monochromatic submatrix. -/
theorem exists_bipartite_ramsey {N k : ℕ} (hkN : k ≤ N)
    (hcount : 2 * (N.choose k) ^ 2 < 2 ^ (k * k)) :
    ∃ M : Fin N → Fin N → Bool, IsBipartiteRamsey N k M := by
  classical
  have hk2 : k * k ≤ N * N := Nat.mul_le_mul hkN hkN
  have hlt : 2 * (N.choose k) ^ 2 * 2 ^ (N * N - k * k) < 2 ^ (N * N) := by
    calc 2 * (N.choose k) ^ 2 * 2 ^ (N * N - k * k)
        < 2 ^ (k * k) * 2 ^ (N * N - k * k) :=
          Nat.mul_lt_mul_of_pos_right hcount (Nat.pow_pos (by decide))
      _ = 2 ^ (N * N) := by rw [← pow_add, Nat.add_sub_of_le hk2]
  by_contra hno
  push Not at hno
  have hfilt :
      (Finset.univ.filter fun M : Fin N → Fin N → Bool => HasMonoSubmatrix N k M) =
        Finset.univ := Finset.filter_true_of_mem fun M _ => by
    have hM := hno M
    unfold IsBipartiteRamsey at hM
    exact Classical.not_not.mp hM
  have hle := card_nonRamsey_le N k
  rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ← pow_mul] at hle
  omega

/-- **Erdős Logarithmic Bipartite Ramsey Corollary (`exists_erdos_bipartite_ramsey`):**
For EVERY `t ≥ 3`, setting `N = 2 ^ t` and `k = 2 * t + 1` (i.e. `k = 2 log₂ N + 1`), there exists
an `N × N` bipartite Ramsey matrix with NO `k × k` monochromatic submatrix. -/
theorem exists_erdos_bipartite_ramsey (t : ℕ) (ht : 3 ≤ t) :
    ∃ M : Fin (2 ^ t) → Fin (2 ^ t) → Bool, IsBipartiteRamsey (2 ^ t) (2 * t + 1) M := by
  have hkN : 2 * t + 1 ≤ 2 ^ t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ r _ ih => rw [pow_succ']; omega
  have hchoose : (2 ^ t).choose (2 * t + 1) ≤ (2 ^ t) ^ (2 * t + 1) := by
    have h1 : (2 * t + 1).factorial * (2 ^ t).choose (2 * t + 1) ≤ (2 ^ t) ^ (2 * t + 1) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow _ _
    have hfac : 1 ≤ (2 * t + 1).factorial := Nat.factorial_pos _
    calc (2 ^ t).choose (2 * t + 1)
        = 1 * (2 ^ t).choose (2 * t + 1) := (one_mul _).symm
      _ ≤ (2 * t + 1).factorial * (2 ^ t).choose (2 * t + 1) := Nat.mul_le_mul_right _ hfac
      _ ≤ (2 ^ t) ^ (2 * t + 1) := h1
  have hcount : 2 * ((2 ^ t).choose (2 * t + 1)) ^ 2 < 2 ^ ((2 * t + 1) * (2 * t + 1)) := by
    calc 2 * ((2 ^ t).choose (2 * t + 1)) ^ 2
        ≤ 2 * ((2 ^ t) ^ (2 * t + 1)) ^ 2 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hchoose 2)
      _ = 2 ^ (1 + t * (2 * t + 1) * 2) := by
          rw [← pow_mul, ← pow_mul, ← pow_succ']
          ring_nf
      _ < 2 ^ ((2 * t + 1) * (2 * t + 1)) :=
          Nat.pow_lt_pow_right (by decide) (by nlinarith)
  exact exists_bipartite_ramsey hkN hcount

/-- A `Cslib` circuit `G : BoolCircuit m (N * N)` is a **Bipartite Ramsey Generator** for `(N, k)`
if every `N × N` Boolean matrix containing a `k × k` monochromatic submatrix lies in its range. -/
def IsRamseyGen (N k m : ℕ) (G : BoolCircuit m (N * N)) : Prop :=
  ∀ M : Fin N → Fin N → Bool, HasMonoSubmatrix N k M →
    ∃ seed : Bits m, unpackBoolMatrix (evalBool G seed) = M

/-- **Korten's `Avoid` → Explicit Bipartite Ramsey Theorem (`avoid_ramsey_gen_yields_ramsey`):**
Any string `y : Bits (N * N)` avoiding an `(N, k)` Ramsey generator `G` unconditionally unpacks to
an `(N, k)` bipartite Ramsey matrix! -/
theorem avoid_ramsey_gen_yields_ramsey {N k m : ℕ}
    (G : BoolCircuit m (N * N)) (y : Bits (N * N))
    (hGen : IsRamseyGen N k m G) (hAvoid : AvoidsRange G y) :
    IsBipartiteRamsey N k (unpackBoolMatrix y) := by
  intro hmono
  obtain ⟨seed, hseed⟩ := hGen (unpackBoolMatrix y) hmono
  apply hAvoid seed
  have := congrArg packBoolMatrix hseed
  simpa using this

/-- Existence of a stretching `Cslib` bipartite Ramsey generator whenever
`2 * (N.choose k) ^ 2 * 2 ^ (N * N - k * k) ≤ 2 ^ m` and `m < N * N`. -/
theorem exists_stretching_ramsey_gen {N k m : ℕ}
    (hcard : 2 * (N.choose k) ^ 2 * 2 ^ (N * N - k * k) ≤ 2 ^ m) (hm : m < N * N) :
    ∃ G : StretchCircuit m (N * N), IsRamseyGen N k m G.circuit := by
  classical
  let bad : Finset (Bits (N * N)) :=
    (Finset.univ.filter fun M : Fin N → Fin N → Bool => HasMonoSubmatrix N k M).image
      packBoolMatrix
  have hS_card : bad.card ≤ 2 ^ m := by
    calc bad.card
        ≤ (Finset.univ.filter fun M : Fin N → Fin N → Bool => HasMonoSubmatrix N k M).card :=
          Finset.card_image_le
      _ ≤ 2 * (N.choose k) ^ 2 * 2 ^ (N * N - k * k) := card_nonRamsey_le N k
      _ ≤ 2 ^ m := hcard
  obtain ⟨G, hG_cov, _⟩ := exists_circuit_covering_finset bad hS_card
  refine ⟨⟨G, hm⟩, fun M hM => ?_⟩
  have hmem : packBoolMatrix M ∈ bad :=
    Finset.mem_image.mpr ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩, rfl⟩
  obtain ⟨seed, hseed⟩ := hG_cov _ hmem
  exact ⟨seed, by rw [hseed, unpackBoolMatrix_packBoolMatrix]⟩


/-! ## Section 4 — Bitcoin `secp256k1` Concrete Sparse-Image Avoidance & Goldreich–Levin PRG Duality -/

/-! ### 4A. Concrete Off-Curve Witness & Sparse-Image Avoidance for `scalarMulGCircuit` and `secp256k1GLPRGCircuit` -/

/-- Explicit concrete 513-bit string representing affine coordinates `(x = 0, y = 0)` with flag bit
`true`: lies off Bitcoin's `secp256k1` curve because `0 ^ 2 ≠ 0 ^ 3 + 7 (mod p)`. -/
def secp256k1OffCurveZeroBits : Bits 513 :=
  fun i => decide (i.val = 0)

/-- Symbolic certificate that `(0, 0)` does NOT satisfy Bitcoin's `secp256k1` equation
`y ^ 2 = x ^ 3 + 7 (mod p)`. -/
theorem secp256k1_zero_zero_not_on_curve :
    ¬ Secp256k1.affCurve.Equation (0 : ZMod Secp256k1.p) (0 : ZMod Secp256k1.p) := by
  intro heq
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  change (0 : ZMod Secp256k1.p) ^ 2 + 0 * 0 * 0 + 0 * 0 =
    0 ^ 3 + 0 * 0 ^ 2 + 0 * 0 + 7 at heq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    zero_add] at heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_zero] at hval
  have h7 : ((7 : ZMod Secp256k1.p)).val = 7 := ZMod.val_natCast_of_lt (by decide)
  rw [h7] at hval
  omega

/-- No `Secp256k1.Subgroup` point encodes to `secp256k1OffCurveZeroBits`. -/
theorem encodeSecpPoint_ne_offCurveZeroBits (P : Secp256k1.Subgroup) :
    encodeSecpPoint P ≠ secp256k1OffCurveZeroBits := by
  intro hEq
  unfold encodeSecpPoint encodeAffinePoint at hEq
  cases hP : P.1 with
  | zero =>
    have h0 := congrFun hEq ⟨0, by decide⟩
    simp [hP, secp256k1OffCurveZeroBits] at h0
  | some x y hns =>
    have hx0 : x = 0 := by
      apply ZMod.val_injective Secp256k1.p
      rw [ZMod.val_zero]
      apply encodeNat_injective_on (w := 256)
        (lt_trans (ZMod.val_lt x) Secp256k1.p_bit_bounds.2) (by decide)
      funext j
      have hj := congrFun hEq ⟨j.val + 1, by omega⟩
      have hne0 : j.val + 1 ≠ 0 := by omega
      have hle256 : j.val + 1 ≤ 256 := by omega
      simpa [hP, secp256k1OffCurveZeroBits, encodeNat, hne0, hle256] using hj
    have hy0 : y = 0 := by
      apply ZMod.val_injective Secp256k1.p
      rw [ZMod.val_zero]
      apply encodeNat_injective_on (w := 256)
        (lt_trans (ZMod.val_lt y) Secp256k1.p_bit_bounds.2) (by decide)
      funext j
      have hj := congrFun hEq ⟨j.val + 257, by omega⟩
      have hne0 : j.val + 257 ≠ 0 := by omega
      have hgt256 : ¬ (j.val + 257 ≤ 256) := by omega
      have hsub : j.val + 257 - 1 - 256 = j.val := by omega
      simpa [hP, secp256k1OffCurveZeroBits, encodeNat, hne0, hgt256, hsub] using hj
    subst hx0; subst hy0
    exact secp256k1_zero_zero_not_on_curve hns.1

/-- `secp256k1OffCurveZeroBits` unconditionally avoids `RandomSelfRedCircuit.scalarMulGCircuit`. -/
theorem secp256k1OffCurveZeroBits_avoids_scalarMulG :
    AvoidsRange scalarMulGCircuit secp256k1OffCurveZeroBits := by
  intro bits hEq
  rw [scalarMulGCircuit_eval] at hEq
  exact encodeSecpPoint_ne_offCurveZeroBits _ hEq

/-- **Bitcoin `secp256k1` `scalarMulGCircuit` Sparse-Range Theorem (`secp256k1_scalarMulG_sparse_range`):**
`RandomSelfRedCircuit.scalarMulGCircuit : BoolCircuit 256 513` covers:
1. Exactly `Secp256k1.n` strings (`< 2 ^ 256`) out of `2 ^ 513` possible outputs;
2. Strictly less than a `2 ^ -257` fraction of `{0, 1}^513` (`2 ^ 257 * rangeCard < 2 ^ 513`, hence
   `< 2 ^ -256` as well);
3. Leaves exactly `2 ^ 513 - Secp256k1.n` avoiding strings (`≥ 2 ^ 513 - 2 ^ 256`);
4. Is explicitly avoided by the concrete bitstring `secp256k1OffCurveZeroBits`. -/
theorem secp256k1_scalarMulG_sparse_range :
    (Finset.univ.image (evalBool scalarMulGCircuit)).card = Secp256k1.n ∧
    (Finset.univ.image (evalBool scalarMulGCircuit)).card < 2 ^ 256 ∧
    2 ^ 257 * (Finset.univ.image (evalBool scalarMulGCircuit)).card < 2 ^ 513 ∧
    2 ^ 513 - 2 ^ 256 ≤ (avoidingSet scalarMulGCircuit).card ∧
    (avoidingSet scalarMulGCircuit).card = 2 ^ 513 - Secp256k1.n ∧
    AvoidsRange scalarMulGCircuit secp256k1OffCurveZeroBits := by
  have himg_eq : Finset.univ.image (evalBool scalarMulGCircuit) =
      Finset.univ.image (fun k : ZMod Secp256k1.n => encodeSecpPoint (k • Secp256k1.gen)) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨bits, hbits⟩
      exact ⟨(decodeNat bits : ZMod Secp256k1.n), by rw [← scalarMulGCircuit_eval]; exact hbits⟩
    · rintro ⟨k, hk⟩
      refine ⟨encodeNat 256 k.val, ?_⟩
      rw [scalarMulGCircuit_eval,
        decodeNat_encodeNat 256 k.val (lt_trans (ZMod.val_lt k) Secp256k1.n_bit_bounds.2),
        ZMod.natCast_zmod_val, hk]
  have hcard_eq : (Finset.univ.image (evalBool scalarMulGCircuit)).card = Secp256k1.n := by
    have hinj : Function.Injective (fun k : ZMod Secp256k1.n => encodeSecpPoint (k • Secp256k1.gen)) :=
      fun _ _ h => Secp256k1.smul_gen_bijective.injective (encodeSecpPoint_injective h)
    rw [himg_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  have hn_lt : Secp256k1.n < 2 ^ 256 := Secp256k1.n_bit_bounds.2
  have h513 : 2 ^ 257 * 2 ^ 256 = 2 ^ 513 :=
    (pow_add 2 257 256).symm.trans (congrArg (fun e => (2 : ℕ) ^ e) (by decide : 257 + 256 = 513))
  have hfrac : 2 ^ 257 * Secp256k1.n < 2 ^ 513 := by
    rw [← h513]
    exact Nat.mul_lt_mul_of_pos_left hn_lt (pow_pos (by decide : 0 < 2) 257)
  have hpart := card_avoidingSet_add_card_range scalarMulGCircuit
  rw [hcard_eq] at hpart
  exact ⟨hcard_eq, by rw [hcard_eq]; exact hn_lt, by rw [hcard_eq]; exact hfrac,
    card_avoiding_ge scalarMulGCircuit, Nat.eq_sub_of_add_eq hpart,
    secp256k1OffCurveZeroBits_avoids_scalarMulG⟩

/-- Explicit concrete 770-bit string avoiding `MetaComplexityOWFFloor.secp256k1GLPRGCircuit`,
built from the off-curve `(0, 0)` witness. -/
def secp256k1GLOffCurveBits : Bits 770 :=
  flattenSecpGL (secp256k1OffCurveZeroBits, fun _ => false, false)

theorem secp256k1GLOffCurveBits_avoids_gl_prg :
    AvoidsRange secp256k1GLPRGCircuit secp256k1GLOffCurveBits := by
  intro seed hEq
  let sL : Bits 256 := left (a := 256) (b := 256) seed
  let sR : Bits 256 := right (a := 256) (b := 256) seed
  have hsplit : seed = Fin.append sL sR := by
    funext i
    refine Fin.addCases (m := 256) (n := 256) (fun j => ?_) (fun j => ?_) i
    · simp [sL, left]
    · rw [Fin.append_right]; rfl
  rw [hsplit, secp256k1GLPRGCircuit_eval] at hEq
  have hpt : encodeSecpPoint ((decodeNat sL : ZMod Secp256k1.n) • Secp256k1.gen) =
      secp256k1OffCurveZeroBits := by
    funext i
    have hi := congrFun hEq (Fin.castAdd 1 (Fin.castAdd 256 i))
    simp only [flattenSecpGL, secp256k1GLPRG, secp256k1GLOffCurveBits, Fin.append_left] at hi
    exact hi
  exact encodeSecpPoint_ne_offCurveZeroBits _ hpt

/-- **Bitcoin `secp256k1` Goldreich–Levin PRG Sparse-Range Theorem (`secp256k1_gl_prg_sparse_range`):**
`MetaComplexityOWFFloor.secp256k1GLPRGCircuit : BoolCircuit 512 770` covers:
1. Exactly `Secp256k1.n * 2 ^ 256` strings (`< 2 ^ 512`) out of `2 ^ 770` outputs;
2. Strictly less than a `2 ^ -258` fraction of `{0, 1}^770` (`2 ^ 258 * rangeCard < 2 ^ 770`, hence
   `< 2 ^ -257` as well);
3. Leaves `2 ^ 770 - Secp256k1.n * 2 ^ 256 ≥ 2 ^ 770 - 2 ^ 512` avoiding strings;
4. Is explicitly avoided by `secp256k1GLOffCurveBits`. -/
theorem secp256k1_gl_prg_sparse_range :
    (Finset.univ.image (evalBool secp256k1GLPRGCircuit)).card = Secp256k1.n * 2 ^ 256 ∧
    (Finset.univ.image (evalBool secp256k1GLPRGCircuit)).card < 2 ^ 512 ∧
    2 ^ 258 * (Finset.univ.image (evalBool secp256k1GLPRGCircuit)).card < 2 ^ 770 ∧
    2 ^ 770 - 2 ^ 512 ≤ (avoidingSet secp256k1GLPRGCircuit).card ∧
    (avoidingSet secp256k1GLPRGCircuit).card = 2 ^ 770 - Secp256k1.n * 2 ^ 256 ∧
    AvoidsRange secp256k1GLPRGCircuit secp256k1GLOffCurveBits := by
  let genMap : ZMod Secp256k1.n × Bits 256 → Bits 770 :=
    fun p => flattenSecpGL (secp256k1GLPRG p)
  have hgen_inj : Function.Injective genMap := by
    rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ hEq
    have hpt : encodeSecpPoint (k₁ • Secp256k1.gen) = encodeSecpPoint (k₂ • Secp256k1.gen) := by
      funext i
      have hi := congrFun hEq (Fin.castAdd 1 (Fin.castAdd 256 i))
      simp only [genMap, flattenSecpGL, secp256k1GLPRG, Fin.append_left] at hi
      exact hi
    have hr : r₁ = r₂ := by
      funext i
      have hi := congrFun hEq (Fin.castAdd 1 (Fin.natAdd 513 i))
      simp only [genMap, flattenSecpGL, secp256k1GLPRG, Fin.append_left, Fin.append_right] at hi
      exact hi
    have hk : k₁ = k₂ := Secp256k1.smul_gen_bijective.injective (encodeSecpPoint_injective hpt)
    exact Prod.ext hk hr
  have himg_eq : Finset.univ.image (evalBool secp256k1GLPRGCircuit) = Finset.univ.image genMap := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨seed, hseed⟩
      let sL : Bits 256 := left (a := 256) (b := 256) seed
      let sR : Bits 256 := right (a := 256) (b := 256) seed
      have hsplit : seed = Fin.append sL sR := by
        funext i
        refine Fin.addCases (m := 256) (n := 256) (fun j => ?_) (fun j => ?_) i
        · simp [sL, left]
        · rw [Fin.append_right]; rfl
      rw [hsplit, secp256k1GLPRGCircuit_eval] at hseed
      exact ⟨((decodeNat sL : ZMod Secp256k1.n), sR), hseed⟩
    · rintro ⟨⟨k, r⟩, hkr⟩
      exact ⟨Fin.append (encodeNat 256 k.val) r, by rw [secp256k1GLPRGCircuit_eval_key]; exact hkr⟩
  have hcard_eq : (Finset.univ.image (evalBool secp256k1GLPRGCircuit)).card =
      Secp256k1.n * 2 ^ 256 := by
    calc (Finset.univ.image (evalBool secp256k1GLPRGCircuit)).card
        = (Finset.univ.image genMap).card := congrArg Finset.card himg_eq
      _ = (Finset.univ : Finset (ZMod Secp256k1.n × Bits 256)).card :=
            Finset.card_image_of_injective _ hgen_inj
      _ = Fintype.card (ZMod Secp256k1.n × Bits 256) := Finset.card_univ
      _ = Fintype.card (ZMod Secp256k1.n) * Fintype.card (Bits 256) := Fintype.card_prod _ _
      _ = Secp256k1.n * 2 ^ 256 :=
            congrArg₂ (· * ·) (ZMod.card Secp256k1.n)
              (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
  have h512 : 2 ^ 256 * 2 ^ 256 = 2 ^ 512 :=
    (pow_add 2 256 256).symm.trans (congrArg (fun e => (2 : ℕ) ^ e) (by decide : 256 + 256 = 512))
  have hlt512 : Secp256k1.n * 2 ^ 256 < 2 ^ 512 := by
    rw [← h512]
    exact Nat.mul_lt_mul_of_pos_right Secp256k1.n_bit_bounds.2 (pow_pos (by decide : 0 < 2) 256)
  have h770 : 2 ^ 258 * 2 ^ 512 = 2 ^ 770 :=
    (pow_add 2 258 512).symm.trans (congrArg (fun e => (2 : ℕ) ^ e) (by decide : 258 + 512 = 770))
  have hfrac : 2 ^ 258 * (Secp256k1.n * 2 ^ 256) < 2 ^ 770 := by
    rw [← h770]
    exact Nat.mul_lt_mul_of_pos_left hlt512 (pow_pos (by decide : 0 < 2) 258)
  have hpart := card_avoidingSet_add_card_range secp256k1GLPRGCircuit
  rw [hcard_eq] at hpart
  exact ⟨hcard_eq, by rw [hcard_eq]; exact hlt512, by rw [hcard_eq]; exact hfrac,
    card_avoiding_ge secp256k1GLPRGCircuit, Nat.eq_sub_of_add_eq hpart,
    secp256k1GLOffCurveBits_avoids_gl_prg⟩

/-! ### 4B. Structured `secp256k1` PRG Avoidance = PRG Distinguishing & ECDLP Recovery -/

/-- Exact characterization of `AvoidsRange secp256k1GLPRGCircuit` on structured Bitcoin
Goldreich–Levin triples `(encodeSecpPoint (k • G), r, b)`: avoids the PRG range if and only if
`b ≠ innerProdMod2 (encodeNat 256 k.val) r`. -/
theorem secp256k1_gl_prg_structured_avoids_iff
    (k : ZMod Secp256k1.n) (r : Bits 256) (b : Bool) :
    AvoidsRange secp256k1GLPRGCircuit
      (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) ↔
      b ≠ innerProdMod2 (encodeNat 256 k.val) r := by
  have h1 := secp256k1_gl_prg_compressible.2 k r b
  have h2 := isPRGCompressible_iff_not_avoidsRange secp256k1GLPRGCircuit secp256k1GLPRGBudget
    (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b))
  rw [h2] at h1
  constructor
  · intro hav heq
    exact (h1.mpr heq).2 hav
  · intro hne
    by_contra hnot
    exact hne (h1.mp ⟨secp256k1GLPRGCircuit_size_le, hnot⟩)

/-- **Structured `secp256k1` PRG Avoidance = PRG Distinguishing (`secp256k1_gl_prg_avoidance_duality`):**
Any `Cslib` circuit `T : BoolCircuit 770 1` that soundly certifies avoidance
(`evalBool T y 0 = true → AvoidsRange secp256k1GLPRGCircuit y`) on at least a `num / den` fraction
of structured Bitcoin triples `(k • G, r, b)` (`num / den ≤ secpGLStructuredDensity T`):
1. Achieves exact Goldreich–Levin PRG distinguishing advantage
   `secpGLAdv T = secpGLStructuredDensity T ≥ num / den`;
2. Produces a `≥ num / (2 * den)` fraction of Bitcoin private keys `k : ZMod Secp256k1.n` with
   fixed-key gap `|secpKeyGap T k| ≥ num / (2 * den)`;
3. For EVERY such key `k` and subspace dimension `t ≥ 1` satisfying
   `2 * 256 * (2 * den) ^ 2 ≤ 4 * num ^ 2 * (2 ^ t - 1)`, constructively yields a verified `Cslib`
   Goldreich–Levin predictor `D : BoolCircuit (513 + 256) 1` of size `≤ T.size + 2` whose
   `≤ 2 ^ t`-candidate subspace list filtered by `secpVerifyFilter (k • G)` uniquely recovers
   `{encodeNat 256 k.val}` on at least `1 / 2` of all random `t`-vector seeds! -/
theorem secp256k1_gl_prg_avoidance_duality
    (T : BoolCircuit 770 1) (num den t : ℕ)
    (hnum : 0 < num) (hden : 0 < den) (ht : 1 ≤ t)
    (hCert : ∀ y : Bits 770, evalBool T y 0 = true → AvoidsRange secp256k1GLPRGCircuit y)
    (hdens : (num : ℝ) / (den : ℝ) ≤ secpGLStructuredDensity T)
    (hsamples : 2 * 256 * (2 * den) ^ 2 ≤ 4 * num ^ 2 * (2 ^ t - 1)) :
    secpGLAdv T = secpGLStructuredDensity T ∧
    (num : ℝ) / (den : ℝ) ≤ secpGLAdv T ∧
    ((num : ℝ) / (den : ℝ)) / 2 ≤
      (𝔼 k : ZMod Secp256k1.n,
        indicator (decide (((num : ℝ) / (den : ℝ)) / 2 ≤ |secpKeyGap T k|))) ∧
    ∀ k : ZMod Secp256k1.n,
      ((num : ℝ) / (den : ℝ)) / 2 ≤ |secpKeyGap T k| →
        ∃ D : BoolCircuit (513 + 256) 1, D.size ≤ T.size + 2 ∧
          (∀ v : Fin t → Bits 256,
            (glSubspaceCandidates D (k • Secp256k1.gen) v).card ≤ 2 ^ t) ∧
          Fintype.card (Fin t → Bits 256) ≤
            2 * (Finset.univ.filter fun v : Fin t → Bits 256 =>
              secpVerifyFilter (k • Secp256k1.gen)
                (glSubspaceCandidates D (k • Secp256k1.gen) v) =
                  {encodeNat 256 k.val}).card := by
  let PS : PRGAvoidProofSystem secp256k1GLPRGCircuit :=
    { Proof := fun y => PLift (AvoidsRange secp256k1GLPRGCircuit y)
      size := fun _ => 0
      sound := fun π => π.down }
  exact (secp256k1_gl_prg_unprovability_barrier PS).2 0 num den t T hnum hden ht
    (fun y hy => ⟨⟨hCert y hy⟩, le_refl 0⟩) hdens hsamples

/-- **Exact Avoidance Certifier Compiles Directly to a 100%-Exact `secp256k1` ECDLP Circuit:**
Any `BoolCircuit 770 1` deciding `AvoidsRange secp256k1GLPRGCircuit` on all structured triples
`(k • G, r, b)` compiles constructively into a `100%`-exact `BoolCircuit 513 256` ECDLP solver of
size `≤ 256 * (T.size + 258)`! -/
theorem secp256k1_exact_avoidance_certifier_solves_ecdlp (T : BoolCircuit 770 1)
    (hCert : ∀ y : Bits 770, evalBool T y 0 = true → AvoidsRange secp256k1GLPRGCircuit y)
    (hComp : ∀ (k : ZMod Secp256k1.n) (r : Bits 256) (b : Bool),
      AvoidsRange secp256k1GLPRGCircuit
        (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) →
      evalBool T (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) 0 = true) :
    ∃ C : BoolCircuit 513 256, SolvesSecpExact C ∧ C.size ≤ 256 * (T.size + 258) := by
  let PS : PRGAvoidProofSystem secp256k1GLPRGCircuit :=
    { Proof := fun y => PLift (AvoidsRange secp256k1GLPRGCircuit y)
      size := fun _ => 0
      sound := fun π => π.down }
  exact secp256k1_gl_exact_recognizer_solves_ecdlp PS 0 T
    (fun y hy => ⟨⟨hCert y hy⟩, le_refl 0⟩) hComp

/-! ### 4C. Algebraic-Skeleton Range-Avoidance Duality -/

/-- Evaluation vector `i ↦ f (S i)` of a Boolean target `f : Bits m → Bool` along a fixed
`N`-point witness skeleton `S : Fin N → Bits m`. -/
def skeletonEval {m N : ℕ} (S : Fin N → Bits m) (f : Bits m → Bool) : Bits N :=
  fun i => f (S i)

/-- A `Cslib` generator `G : BoolCircuit k N` is a **Skeleton Evaluation Generator** for `(S, s)` if
every `BoolCircuit m 1` of size `≤ s` has its evaluation vector along `S` in the range of `G`. -/
def IsSkeletonEvalGen {m N k : ℕ} (S : Fin N → Bits m) (s : ℕ) (G : BoolCircuit k N) : Prop :=
  ∀ C : BoolCircuit m 1, C.size ≤ s →
    ∃ seed : Bits k, evalBool G seed = skeletonEval S (fun x => evalBool C x 0)

/-- An **Exact Skeleton Evaluation Generator** for `(S, s)`: the range of `G` equals **precisely**
the set of evaluation vectors `{ skeletonEval S (fun x => evalBool C x 0) | C.size ≤ s }`. -/
def IsExactSkeletonEvalGen {m N k : ℕ} (S : Fin N → Bits m) (s : ℕ) (G : BoolCircuit k N) : Prop :=
  IsSkeletonEvalGen S s G ∧
  ∀ seed : Bits k, ∃ C : BoolCircuit m 1, C.size ≤ s ∧
    evalBool G seed = skeletonEval S (fun x => evalBool C x 0)

/-- **Algebraic-Skeleton Range-Avoidance Duality (`algebraic_skeleton_avoidance_iff_circuit_lb`):**
For ANY fixed witness skeleton `S : Fin N → Bits m`, circuit-size bound `s`, and target
`f : Bits m → Bool`:
1. **Soundness on Any Skeleton:** if `G` is a skeleton evaluation generator (`IsSkeletonEvalGen S s G`)
   and `skeletonEval S f` avoids the range of `G`, then NO `BoolCircuit m 1` of size `≤ s` agrees
   with `f` on `S`, and in particular **`CircuitLowerBoundStmt m s f`** (`¬ ComputableInSize m s f`)!
2. **Exact Equivalence on `S`:** if `IsExactSkeletonEvalGen S s G`, then `AvoidsRange G (skeletonEval S f)`
   holds IF AND ONLY IF every `BoolCircuit m 1` of size `≤ s` disagrees with `f` on some skeleton
   point `S i`.
3. **Full-Truth-Table / Surjective-Skeleton IFF:** if `IsExactSkeletonEvalGen S s G` and
   `Function.Surjective S` (in particular on the canonical full truth-table skeleton
   `S = finPowEquivBits m`), then **`AvoidsRange G (skeletonEval S f) ↔ CircuitLowerBoundStmt m s f`**! -/
theorem algebraic_skeleton_avoidance_iff_circuit_lb {m N k s : ℕ}
    (S : Fin N → Bits m) (f : Bits m → Bool) (G : BoolCircuit k N) :
    (IsSkeletonEvalGen S s G →
      AvoidsRange G (skeletonEval S f) →
      (∀ C : BoolCircuit m 1, C.size ≤ s → ∃ i : Fin N, evalBool C (S i) 0 ≠ f (S i)) ∧
      CircuitLowerBoundStmt m s f) ∧
    (IsExactSkeletonEvalGen S s G →
      (AvoidsRange G (skeletonEval S f) ↔
        ∀ C : BoolCircuit m 1, C.size ≤ s → ∃ i : Fin N, evalBool C (S i) 0 ≠ f (S i))) ∧
    (IsExactSkeletonEvalGen S s G →
      Function.Surjective S →
      (AvoidsRange G (skeletonEval S f) ↔ CircuitLowerBoundStmt m s f)) := by
  have hsound : IsSkeletonEvalGen S s G → AvoidsRange G (skeletonEval S f) →
      ∀ C : BoolCircuit m 1, C.size ≤ s → ∃ i : Fin N, evalBool C (S i) 0 ≠ f (S i) := by
    intro hGen hAv C hCsz
    by_contra hall
    push Not at hall
    obtain ⟨seed, hseed⟩ := hGen C hCsz
    apply hAv seed
    rw [hseed]
    funext i
    exact hall i
  refine ⟨fun hGen hAv => ?_, fun hExact => ?_, fun hExact hSurj => ?_⟩
  · have hpts := hsound hGen hAv
    refine ⟨hpts, fun C hCsz => ?_⟩
    obtain ⟨i, hi⟩ := hpts C hCsz
    exact ⟨S i, hi⟩
  · constructor
    · exact hsound hExact.1
    · intro hdis seed hEq
      obtain ⟨C, hCsz, hCeq⟩ := hExact.2 seed
      obtain ⟨i, hi⟩ := hdis C hCsz
      have hagree := congrFun (hCeq.symm.trans hEq) i
      exact hi hagree
  · constructor
    · intro hAv C hCsz
      obtain ⟨i, hi⟩ := hsound hExact.1 hAv C hCsz
      exact ⟨S i, hi⟩
    · intro hlb seed hEq
      obtain ⟨C, hCsz, hCeq⟩ := hExact.2 seed
      obtain ⟨x, hx⟩ := hlb C hCsz
      obtain ⟨i, rfl⟩ := hSurj x
      have hagree := congrFun (hCeq.symm.trans hEq) i
      exact hx hagree

/-- **Existence of an Exact Skeleton Evaluation Generator (`exists_exact_skeletonEvalGen`):**
Whenever `0 < m ∨ 0 < s` (so at least one size-`≤ s` circuit exists) and
`circuitCodeCount m s ≤ 2 ^ k`, there exists a `Cslib` `BoolCircuit k N` satisfying
`IsExactSkeletonEvalGen S s G` for ANY witness skeleton `S : Fin N → Bits m`. -/
theorem exists_exact_skeletonEvalGen {m N k s : ℕ}
    (hne : 0 < m ∨ 0 < s) (hcard : circuitCodeCount m s ≤ 2 ^ k) (S : Fin N → Bits m) :
    ∃ G : BoolCircuit k N, IsExactSkeletonEvalGen S s G := by
  classical
  let compFns : Finset (TruthTable m) :=
    Finset.univ.filter fun f : TruthTable m => RangeAvoidance.ComputableInSize m s f
  let evalSet : Finset (Bits N) := compFns.image (skeletonEval S)
  have hcomp_ne : compFns.Nonempty := by
    rcases hne with hm | hs
    · refine ⟨fun x => x ⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact ⟨Circuit.wiring Boolean.signature (fun _ => ⟨0, hm⟩), Nat.zero_le s, fun _ => rfl⟩
    · refine ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact ⟨(bitConst false).circuit, le_trans (bitConst false).size_le hs, fun _ => rfl⟩
  have heval_ne : evalSet.Nonempty := hcomp_ne.image _
  have hcard_eval : evalSet.card ≤ 2 ^ k := by
    calc evalSet.card ≤ compFns.card := Finset.card_image_le
      _ ≤ circuitCodeCount m s := card_boolCircuit_truthTables_le m s
      _ ≤ 2 ^ k := hcard
  obtain ⟨G, hG_cov, hG_in⟩ := exists_circuit_covering_finset evalSet hcard_eval
  refine ⟨G, ?_, ?_⟩
  · intro C hCsz
    have hmem : skeletonEval S (fun x => evalBool C x 0) ∈ evalSet :=
      Finset.mem_image.mpr ⟨fun x => evalBool C x 0,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨C, hCsz, fun _ => rfl⟩⟩, rfl⟩
    exact hG_cov _ hmem
  · intro seed
    have hmem := hG_in heval_ne seed
    rcases Finset.mem_image.mp hmem with ⟨f, hf, hEq⟩
    simp only [compFns, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases hf with ⟨C, hCsz, hCev⟩
    refine ⟨C, hCsz, ?_⟩
    rw [← hEq]
    funext i
    exact (hCev (S i)).symm

private theorem canonicalize_bit_proj_floor {s B : ℕ} (j : Fin 256)
    (hbit : ∀ D : BoolCircuit 513 1,
      (∀ x : ZMod Secp256k1.n,
        evalBool D (encodeSecpPoint (x • Secp256k1.gen)) 0 = (encodeNat 256 x.val) j) →
      s < D.size)
    (R : Checked (raw 256) scalarBits (fun u => (decodeNat u : ZMod Secp256k1.n)) B)
    (C : BoolCircuit 513 256) (hExact : SolvesSecpExact C) :
    s < C.size + B := by
  let D : BoolCircuit 513 1 := (R.circuit.comp C).comapOutputs fun _ : Fin 1 => j
  have hD_ev : ∀ x : ZMod Secp256k1.n,
      evalBool D (encodeSecpPoint (x • Secp256k1.gen)) 0 = (encodeNat 256 x.val) j := by
    intro x
    change evalBool (R.circuit.comp C) (encodeSecpPoint (x • Secp256k1.gen)) j =
      (encodeNat 256 x.val) j
    have hcomp : evalBool (R.circuit.comp C) (encodeSecpPoint (x • Secp256k1.gen)) =
        evalBool R.circuit (evalBool C (encodeSecpPoint (x • Secp256k1.gen))) := by
      simp only [evalBool, Circuit.eval_comp]
    rw [hcomp]
    have hR := R.eval_eq (evalBool C (encodeSecpPoint (x • Secp256k1.gen)))
    change evalBool R.circuit (evalBool C (encodeSecpPoint (x • Secp256k1.gen))) =
      encodeNat 256 (decodeNat (evalBool C (encodeSecpPoint (x • Secp256k1.gen))) : ZMod Secp256k1.n).val at hR
    rw [hR, hExact x]
  have hgt : s < D.size := hbit D hD_ev
  have hsz : D.size ≤ C.size + B := by
    change C.size + R.circuit.size ≤ C.size + B
    exact Nat.add_le_add_left R.size_le C.size
  exact lt_of_lt_of_le hgt hsz

/-- **Bitcoin `secp256k1` Witness-Skeleton Avoidance ⇒ ECDLP Key-Bit & Full-Key Circuit Floor
(`secp256k1_skeleton_avoidance_gives_ecdlp_bit_floor`):**
For ANY finite skeleton of `N` Bitcoin keys `ks : Fin N → ZMod Secp256k1.n`
(`S i := encodeSecpPoint (ks i • G)`) and ANY key bit `j : Fin 256`:
if the `N`-bit vector `i ↦ (encodeNat 256 (ks i).val) j` avoids ANY skeleton evaluation generator
`G` for `(S, s)`, then:
1. NO `Cslib` `BoolCircuit 513 1` of size `≤ s` computes the `j`-th key bit of `secp256k1` ECDLP;
2. NO canonical `BoolCircuit 513 256` of size `≤ s` outputs `encodeNat 256 x.val` on every `x • G`;
3. Every `SolvesSecpExact` circuit `C : BoolCircuit 513 256` satisfies `s < C.size + reduceModNBudget`
   (after canonicalizing via `RandomSelfRedCircuit.reduceModN`, `4,624` gates)! -/
theorem secp256k1_skeleton_avoidance_gives_ecdlp_bit_floor {N k s : ℕ}
    (ks : Fin N → ZMod Secp256k1.n) (j : Fin 256) (G : BoolCircuit k N)
    (hGen : IsSkeletonEvalGen (fun i => encodeSecpPoint (ks i • Secp256k1.gen)) s G)
    (hAvoid : AvoidsRange G (fun i => (encodeNat 256 (ks i).val) j)) :
    (∀ B : BoolCircuit 513 1,
      (∀ x : ZMod Secp256k1.n,
        evalBool B (encodeSecpPoint (x • Secp256k1.gen)) 0 = (encodeNat 256 x.val) j) →
      s < B.size) ∧
    (∀ C : BoolCircuit 513 256,
      (∀ x : ZMod Secp256k1.n,
        evalBool C (encodeSecpPoint (x • Secp256k1.gen)) = encodeNat 256 x.val) →
      s < C.size) ∧
    (∀ C : BoolCircuit 513 256, SolvesSecpExact C → s < C.size + reduceModNBudget) := by
  have hbit : ∀ B : BoolCircuit 513 1,
      (∀ x : ZMod Secp256k1.n,
        evalBool B (encodeSecpPoint (x • Secp256k1.gen)) 0 = (encodeNat 256 x.val) j) →
      s < B.size := by
    intro B hB
    by_contra hle
    obtain ⟨seed, hseed⟩ := hGen B (Nat.le_of_not_lt hle)
    apply hAvoid seed
    rw [hseed]
    funext i
    exact hB (ks i)
  refine ⟨hbit, ?_, ?_⟩
  · intro C hC
    exact hbit (C.comapOutputs fun _ => j) fun x => congrFun (hC x) j
  · intro C hExact
    exact canonicalize_bit_proj_floor j hbit reduceModN C hExact

end RhoFloor.RangeAvoidanceDeepFloor
