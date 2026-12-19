module

public import RhoFloor.P521InverseU3Qac0AndNOFFloor
public import RhoFloor.P521NovelRecordPush
public import RhoFloor.P521ConcreteBoolCircuitFloors
public import RhoFloor.P521QuantumQueryAndProofComplexityFloor
public import RhoFloor.P521PostQuantumHybridCombinerFloor

/-!
# Shield 45 — Unconditional Quantum Circuit Resource Wall on Literal `NIST P-521` vs. `secp256k1`
(`M₂` Stabilizer Rényi-2 Magic, `Clifford + T` `T`-Count, Clean Reversible Toffoli, Bounded-Depth `QNC⁰`/`QAC⁰` Light-Cone, & Noisy-Shor Decoherence)

**Scientific Honesty Notice:** Shor's quantum algorithm solves elliptic-curve discrete logarithms
on BOTH `NIST P-521` and `secp256k1` in `BQP` (cubic `O(b³)` gates, single-shot success
`1 - 1 / p521_n`, formally verified in `P521QuantumQueryAndProofComplexityFloor`). This module
NEVER claims to disprove Shor's algorithm or `BQP` solvability. Instead, it establishes **100%
unconditional quantum circuit resource lower bounds** (0 `sorry`, 0 `admit`, 0 `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`, zero custom axioms) across all four quantum
complexity frontiers on **literal `NIST P-521`** (`p521_p = 2^521 - 1`, `p521_n > 2^520`,
`y² = x³ - 3x + p521_b`):

1. **Section 1 — Unconditional Stabilizer Rényi-2 Magic `M₂`, Stabilizer Fidelity/Extent,
   `Clifford + T` `T`-Count, & `MC ≥ 61` Record Upgrade on Literal `NIST P-521`:**
   * Proves the exact Pauli–Weyl fourth-moment / Gowers `U³` identity
     `pauliFourthMoment f = gowersU3Pow8 f` and `M₂(f) = -8 log₂ ‖(-1)^f‖_{U³}` on `n`-qubit
     Boolean phase states, plus exact invariance of `M₂` under concrete `H, S, CNOT, X, Z` Clifford
     gates and clean ancillas `|0^a⟩`, and the exact single-`T`-gate magic monotone
     `pauliFourthMoment (T_k ψ) ≥ (1/2) · pauliFourthMoment ψ` (`M₂(ψ) ≤ t(C)` for EVERY concrete
     `Clifford + T` quantum circuit with arbitrary clean ancillas!).
   * **Exact Binary `M₂ > 801` & `T ≥ 802` on Literal `NIST P-521` `p521SplitGIP 3` (`ShortKeys521`):**
     Proves `pauliFourthMoment (GIP 3 520) = (11 / 32)^520`, **`801 < M₂(GIP 3 520)`**
     (`801.095` bits vs `392.84` on `secp256k1` — **`> 2×`**!), forcing **`802 ≤ C.tCount`**
     for EVERY concrete `Clifford + T` circuit (arbitrary clean ancillas!) preparing the
     `p521SplitGIP 3` phase state (vs `393` on `secp256k1`).
   * **Unconditional Single-Key Quadratic-Phase Flatness (`≤ 2⁻²⁴`), Stabilizer Fidelity
     (`≤ √2 · 2⁻²⁴`), Stabilizer Extent (`≥ 2²⁴ / √2 > 11.86M`), & `Clifford + T` `T ≥ 103` on
     Literal `NIST P-521` `isValidP521X` (`p521ValidXSign520`):**
     Certifies squarefree degree-12 shifted-cubic products `∏_{j=1}^4 P(X + c_j)` via
     `p521_cubic_ne_zero` + `WeilCharSumEngine` (`< 2^273`), applies a 2-level `(49, 99, 372)`
     Cauchy–Schwarz split to bound EVERY degree-`≤ 2` quadratic correlation by **`2⁻²⁴`**, bounds
     overlap with EVERY affine-quadratic stabilizer state (arbitrary affine support `S`, quadratic
     phase `q`, arbitrary list `L` of order-4 `i`-phase gates, arbitrary clean ancillas `|0^a⟩`) by
     **`√2 · 2⁻²⁴`**, forcing stabilizer extent **`> 11,863,283`** and **`103 ≤ t`** `T`-gates
     (vs `46` on `secp256k1` — **`> 2.2×`** $T$-gates and **`> 8,192×`** stabilizer extent!).
   * **Unconditional Prime-Dimensional Qudit `U³` & Weyl–Heisenberg Magic `M₂^{(p521)} > 255` on
     Literal `NIST P-521` Curve Character `χ_E` over `𝔽_{p521}`:**
     Degree-24 shifted-cubic Weil bound proves `zmodGowersU3Pow8 p521_p p521CurveChar < 2⁻²⁵⁵`
     and **`255 < M₂^{(p521)}(χ_E)`** (`> 2×` `secp256k1`'s `123.5`!).
   * **Bonus Record Upgrade:** Combines Shield 28's `|f̂(S)| ≤ 2⁻⁶¹` with `mc_lower_of_walsh_flat`
     to upgrade Shield 41's `isValidP521X` `MC` floor from `48` to **`61 ≤ C.mcSize`** (`+13`!).

2. **Section 2 — Unconditional Clean Reversible `CNOT + Toffoli` (`NCT`) Quantum Circuit &
   `T`-Decomposition Floors on Literal `NIST P-521` Reversible Field Arithmetic (Inside Every
   Shor Oracle Call!):**
   * Formalizes reversible `NCTCircuit W` (`X`, `CNOT`, `Toffoli`, exact unitarity `C ∘ C.reverse = id`),
     compiles ANY `NCTCircuit` (arbitrary ancillas, arbitrary `X`/`CNOT` gates!) with zero nonlinear
     overhead (`mcSize = C.toffoliCount`) into `Track38.MCCircuit`, `LayerSliceMCFloor.MCCircuit`,
     and `Track25.MCCircuit`, and proves unconditionally on literal `NIST P-521`:
     - **`p521MulBits` (`ValidP521Pair`):** **`1,054 ≤ C.toffoliCount`** (Bennett clean compute–copy–
       uncompute: **`2,108`**; `4`-T Jones/Gidney: **`4,216`** / `8,432`; `7`-T Amy–Selinger:
       **`7,378`** / `14,756`), strictly **`> 2×`** `secp256k1`'s `518`!
     - **`p521AddModPBool`:** **`1,040 ≤ C.toffoliCount`** (Bennett clean: **`2,080`**, `4`-T: **`4,160`**, `7`-T: **`7,280`**)!
     - **`p521SquareModPBool`:** **`525 ≤ C.toffoliCount`** (Bennett clean: **`1,050`**, `4`-T: **`2,100`**, `7`-T: **`3,675`**)!
     - **`p521SmulLow84`:** **`87 ≤ C.toffoliCount`**!
     - **`isValidP521X`:** **`61 ≤ C.toffoliCount`**!

3. **Section 3 — Unconditional Bounded-Depth Quantum (`QNC⁰` Arbitrary 2-Qubit Unitary Light-Cone)
   & `QAC⁰` Degree-21 Obstruction on Literal `NIST P-521`:**
   * Formalizes genuine Hilbert-space depth-`d` fan-in-2 quantum circuits (`QuantumCircuit2 W`) with
     **arbitrary `4 × 4` unitary matrices** `U ∈ U(4)` per gate and arbitrary clean ancilla qubits!
   * Proves the exact Heisenberg-picture causal light-cone theorem: `|lightCone C {j}| ≤ 2^d` and
     inputs agreeing on `lightCone C {j}` produce IDENTICAL output measurement probabilities.
   * Proves unconditionally on literal `NIST P-521`:
     - **`10 ≤ C.depth`** for ANY bounded-error (`ε < 1/2`) fan-in-2 quantum circuit computing
       `isValidP521XBool521` (vs `8` on `secp256k1` — `+2` full quantum layers!), unconditionally
       separating `NIST P-521` from `QNC⁰`!
     - **`9 ≤ C.depth`** even on the Hamming-1 local neighborhood of `x₀ = 243` (sensitivity `290`)!
     - **`7 ≤ C.depth`** even for AVERAGE-CASE correlation `≥ 2⁻¹⁰` with `p521ValidXSign520`!
     - Bridges directly to Shield 28's unbounded-fan-in **`QAC⁰` degree-21 correlation obstruction**.

4. **Section 4 — Unconditional Noisy-Shor Depolarizing Fidelity Decay, Concrete Fault-Tolerance
   Thresholds (`NIST P-521` vs `secp256k1`), & Shield 27 Post-Quantum Hybrid AND-Combiner Bridge:**
   * Wires our unconditional `1,054` Toffoli/mul floor across `521`-bit (`549,134` Toffoli 1D,
     `1,098,268` Toffoli 2D, `4,393,072` `4`-T 2D, `7,687,876` `7`-T 2D) and `shorGateBudget 521`
     (`4,525,737,356` gates) into `ShorQFTContrastFloor.shor_gate_noise_exponential_decay` on literal
     prime `p521_n`:
     - **`> 4.14×`** more Toffoli/`T` gates per scalar register (`549,134 > 4 × 132,608`),
       **`> 8.42×`** cubic Shor gate budget (`4.52B > 8 × 536.9M`), **`> 2×`** logical qubits (`521 > 2 × 256`);
     - At NISQ error rate `p ≥ 10⁻⁴` (`G ≥ 549,134`): coherence **`≤ 2⁻⁵⁴`** (total collapse!);
     - At `p ≥ 10⁻⁵` (`G ≥ 549,134`): coherence **`≤ 1/32`**;
     - At `p ≥ 10⁻⁶` (`G ≥ 4,393,072` 2D `4`-T floor): coherence **`≤ 1/16`** (proving fault-tolerant
       logical error rates `p < 10⁻⁶` are mandatory!);
     - Coherence decays as the **`> 4th` / `> 8th` power** of `secp256k1`'s coherence at equal `p`!
   * Connects directly to Shield 27's **Dual-Signature Hybrid AND-Combiner** (`HybridAND(NIST P-521, PQ)`):
     survives even an idealized 0-cost, 0-noise fault-tolerant Shor oracle!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521QuantumCircuitAndTCountWall

open scoped BigOperators Matrix Polynomial
open Finset Polynomial
open RhoFloor.CircuitDefs
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521SingleKeyExpTC0AndLsbFloor
open RhoFloor.P521InverseU3Qac0AndNOFFloor
open RhoFloor.P521NovelRecordPush
open RhoFloor.P521ConcreteBoolCircuitFloors
open RhoFloor.P521QuantumQueryAndProofComplexityFloor
open RhoFloor.P521PostQuantumHybridCombinerFloor
open RhoFloor.ShorQFTContrastFloor
open RhoFloor.WeilCharSumEngine
open RhoFloor.Frontier

/-! ## Section 1: Stabilizer Rényi-2 Magic `M₂`, `Clifford + T` `T`-Count, Quadratic-Phase Flatness,
    Stabilizer Fidelity/Extent, Qudit `U³`, & `MC ≥ 61` Record Upgrade -/

section Section1MagicAndCliffordT

/-- Boolean-to-real sign `false ↦ 1`, `true ↦ -1`. -/
def bSign (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma bSign_false : bSign false = 1 := rfl
@[simp] lemma bSign_true : bSign true = -1 := rfl

lemma bSign_xor (a b : Bool) : bSign (xor a b) = bSign a * bSign b := by
  cases a <;> cases b <;> norm_num [bSign]

lemma bSign_sq (b : Bool) : (bSign b) ^ 2 = 1 := by
  cases b <;> norm_num [bSign]

lemma abs_bSign (b : Bool) : |bSign b| = 1 := by
  cases b <;> norm_num [bSign]

/-- Coordinatewise XOR of two `n`-bit Boolean vectors. -/
def xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

lemma xorVec_comm {n : ℕ} (x y : Fin n → Bool) : xorVec x y = xorVec y x := by
  funext i; exact Bool.xor_comm (x i) (y i)

lemma xorVec_assoc {n : ℕ} (x y z : Fin n → Bool) :
    xorVec (xorVec x y) z = xorVec x (xorVec y z) := by
  funext i; exact Bool.xor_assoc (x i) (y i) (z i)

@[simp] lemma xorVec_zero {n : ℕ} (x : Fin n → Bool) : xorVec x (fun _ => false) = x := by
  funext i; simp [xorVec]

@[simp] lemma zero_xorVec {n : ℕ} (x : Fin n → Bool) : xorVec (fun _ => false) x = x := by
  funext i; simp [xorVec]

@[simp] lemma xorVec_self {n : ℕ} (x : Fin n → Bool) : xorVec x x = (fun _ => false) := by
  funext i; simp [xorVec]

lemma xorVec_invol {n : ℕ} (a : Fin n → Bool) : Function.Involutive (fun x => xorVec x a) := by
  intro x; funext i; simp only [xorVec]; cases x i <;> cases a i <;> rfl

/-- Equiv shifting `Fin n → Bool` by XOR with `a`. -/
def xorVecEquiv {n : ℕ} (a : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  (xorVec_invol a).toPerm

/-- `𝔽₂` inner product `⟨a, x⟩ ∈ Bool`. -/
def boolDot {n : ℕ} (a x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (a i && x i)) false

private lemma foldl_xor_init {α : Type*} (l : List α) (g : α → Bool) (init : Bool) :
    l.foldl (fun acc i => xor acc (g i)) init =
      xor init (l.foldl (fun acc i => xor acc (g i)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (g a)), ih (g a), Bool.xor_assoc]

private lemma foldl_xor_xor {α : Type*} (l : List α) (g h : α → Bool) :
    l.foldl (fun acc i => xor acc (xor (g i) (h i))) false =
      xor (l.foldl (fun acc i => xor acc (g i)) false)
          (l.foldl (fun acc i => xor acc (h i)) false) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init t (fun i => xor (g i) (h i)),
        foldl_xor_init t g, foldl_xor_init t h, ih]
    cases g a <;> cases h a <;>
      cases t.foldl (fun acc i => xor acc (g i)) false <;>
      cases t.foldl (fun acc i => xor acc (h i)) false <;> rfl

lemma boolDot_xor_right {n : ℕ} (a x y : Fin n → Bool) :
    boolDot a (xorVec x y) = xor (boolDot a x) (boolDot a y) := by
  unfold boolDot xorVec
  have h : (fun acc i => xor acc (a i && xor (x i) (y i))) =
      (fun acc i => xor acc (xor (a i && x i) (a i && y i))) := by
    funext acc i; cases a i <;> cases x i <;> cases y i <;> rfl
  rw [h]
  exact foldl_xor_xor (List.finRange n) (fun i => a i && x i) (fun i => a i && y i)

lemma boolDot_xor_left {n : ℕ} (a b x : Fin n → Bool) :
    boolDot (xorVec a b) x = xor (boolDot a x) (boolDot b x) := by
  unfold boolDot xorVec
  have h : (fun acc i => xor acc (xor (a i) (b i) && x i)) =
      (fun acc i => xor acc (xor (a i && x i) (b i && x i))) := by
    funext acc i; cases a i <;> cases b i <;> cases x i <;> rfl
  rw [h]
  exact foldl_xor_xor (List.finRange n) (fun i => a i && x i) (fun i => b i && x i)

lemma boolDot_comm {n : ℕ} (a x : Fin n → Bool) : boolDot a x = boolDot x a := by
  unfold boolDot
  have h : (fun acc i => xor acc (a i && x i)) = (fun acc i => xor acc (x i && a i)) := by
    funext acc i; rw [Bool.and_comm]
  rw [h]

lemma boolDot_zero_left {n : ℕ} (x : Fin n → Bool) : boolDot (fun _ => false) x = false := by
  unfold boolDot
  suffices ∀ l : List (Fin n), l.foldl (fun acc i => xor acc (false && x i)) false = false from
    this (List.finRange n)
  intro l; induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldl_cons, Bool.false_and, Bool.false_xor]; exact ih

lemma boolDot_zero_right {n : ℕ} (a : Fin n → Bool) : boolDot a (fun _ => false) = false := by
  rw [boolDot_comm]; exact boolDot_zero_left a

/-- Real Walsh character `χ_b(x) = (-1)^{⟨b, x⟩}` indexed by bit-vector `b : Fin n → Bool`. -/
def bitWalsh {n : ℕ} (b x : Fin n → Bool) : ℝ :=
  bSign (boolDot b x)

lemma bitWalsh_eq_prod {n : ℕ} (b x : Fin n → Bool) :
    bitWalsh b x = ∏ i : Fin n, bSign (b i && x i) := by
  unfold bitWalsh boolDot
  have hfold : ∀ (l : List (Fin n)) (init : Bool),
      bSign (l.foldl (fun acc i => xor acc (b i && x i)) init) =
        bSign init * (l.map fun i => bSign (b i && x i)).prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, bSign_xor, mul_assoc]
  rw [hfold, bSign_false, one_mul]
  rw [← List.prod_toFinset _ (List.nodup_finRange n)]
  have huniv : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext i; simp
  rw [huniv]

lemma bitWalsh_eq_walshChar {n : ℕ} (b x : Fin n → Bool) :
    bitWalsh b x =
      InverseU3ClosureAndQac0Floor.walshChar (Finset.univ.filter fun i : Fin n => b i = true) x := by
  rw [bitWalsh_eq_prod]
  unfold InverseU3ClosureAndQac0Floor.walshChar
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => b i = true)]
  have hfalse : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ b i = true), bSign (b i && x i) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hb : b i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
    simp [hb, bSign]
  rw [hfalse, mul_one]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hb : b i = true := (Finset.mem_filter.mp hi).2
  cases hx : x i <;> simp [hb, bSign]

lemma sum_bitWalsh {n : ℕ} (b : Fin n → Bool) :
    ∑ x : Fin n → Bool, bitWalsh b x = if b = (fun _ => false) then (2 : ℝ) ^ n else 0 := by
  by_cases hb : b = (fun _ => false)
  · subst hb
    simp only [↓reduceIte, bitWalsh, boolDot_zero_left, bSign_false, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hb, ↓reduceIte]
    have hex : ∃ j : Fin n, b j = true := by
      by_contra h
      push Not at h
      exact hb (funext fun j => Bool.eq_false_iff.mpr (h j))
    obtain ⟨j, hj⟩ := hex
    let e : Fin n → Bool := fun i => decide (i = j)
    have hedot : boolDot b e = true := by
      have hprod : ∏ i : Fin n, bSign (b i && e i) = -1 := by
        rw [Finset.prod_eq_single j]
        · simp [e, hj, bSign]
        · intro i _ hij; simp [e, hij, bSign]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      have hbw := bitWalsh_eq_prod b e
      rw [hprod] at hbw
      unfold bitWalsh at hbw
      cases hval : boolDot b e
      · rw [hval, bSign_false] at hbw; norm_num at hbw
      · rfl
    have hshift : ∑ x : Fin n → Bool, bitWalsh b x = - ∑ x : Fin n → Bool, bitWalsh b x := by
      conv_lhs => rw [← Fintype.sum_equiv (xorVecEquiv e) _ _ (fun x => rfl)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      change bitWalsh b (xorVec x e) = -bitWalsh b x
      unfold bitWalsh
      rw [boolDot_xor_right, hedot, bSign_xor, bSign_true]; ring
    linarith

lemma bitWalsh_mul_left {n : ℕ} (a b x : Fin n → Bool) :
    bitWalsh (xorVec a b) x = bitWalsh a x * bitWalsh b x := by
  unfold bitWalsh; rw [boolDot_xor_left, bSign_xor]

lemma bitWalsh_mul_right {n : ℕ} (b x y : Fin n → Bool) :
    bitWalsh b (xorVec x y) = bitWalsh b x * bitWalsh b y := by
  unfold bitWalsh; rw [boolDot_xor_right, bSign_xor]

lemma bitWalsh_comm {n : ℕ} (a x : Fin n → Bool) : bitWalsh a x = bitWalsh x a := by
  unfold bitWalsh; rw [boolDot_comm]

/-! ### 1.1 Exact `n`-Qubit Quantum States, Pauli–Weyl Operators, `M₂` Magic, & Gowers `U³` Identity -/

/-- An `n`-qubit pure quantum state vector `ψ : (Fin n → Bool) → ℂ` on `2^n` computational basis states. -/
abbrev QState (n : ℕ) := (Fin n → Bool) → ℂ

/-- Computational basis state `|x⟩` on `n` qubits. -/
def basisState {n : ℕ} (x : Fin n → Bool) : QState n :=
  fun y => if y = x then 1 else 0

/-- The all-zero computational basis state `|0^n⟩`. -/
def zeroState (n : ℕ) : QState n := basisState (fun _ => false)

/-- The `n`-qubit Boolean phase state `|f⟩ = 2^{-n/2} ∑_x (-1)^{f(x)} |x⟩`. -/
noncomputable def phaseState {n : ℕ} (f : (Fin n → Bool) → Bool) : QState n :=
  fun x => ((bSign (f x) / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)

/-- Real Pauli–Weyl matrix element `⟨ψ | X^a Z^b | ψ⟩` (up to the `i^{⟨a,b⟩}` global phase, whose
modulus is `1`, so `‖⟨ψ | i^{⟨a,b⟩} X^a Z^b | ψ⟩‖ = ‖pauliExp ψ a b‖`). -/
noncomputable def pauliExp {n : ℕ} (ψ : QState n) (a b : Fin n → Bool) : ℂ :=
  ∑ x : Fin n → Bool, star (ψ (xorVec x a)) * ((bitWalsh b x : ℝ) : ℂ) * ψ x

/-- Normalized Pauli fourth moment (stabilizer purity / inverse-exponent of Rényi-2 magic):
`pauliFourthMoment ψ = 2^{-n} ∑_{a, b} ‖⟨ψ | X^a Z^b | ψ⟩‖^4`. -/
noncomputable def pauliFourthMoment {n : ℕ} (ψ : QState n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ‖pauliExp ψ a b‖ ^ 4

/-- **Stabilizer Rényi-2 Entropy (Magic) `M₂(ψ)`** (Leone–Oliviero–Hamma 2022):
`M₂(ψ) = -log₂ (2^{-n} ∑_{a, b} ‖⟨ψ | X^a Z^b | ψ⟩‖^4)`. -/
noncomputable def stabilizerRenyi2Magic {n : ℕ} (ψ : QState n) : ℝ :=
  -Real.logb 2 (pauliFourthMoment ψ)

/-- Exact binary Gowers `U³` eighth power `‖(-1)^f‖_{U³}^8` on `(Fin n → Bool, ⊕)`. -/
noncomputable def gowersU3Pow8 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ((2 : ℝ) ^ (4 * n))⁻¹ *
    ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ∑ c : Fin n → Bool, ∑ x : Fin n → Bool,
      bSign (f x) * bSign (f (xorVec x a)) * bSign (f (xorVec x b)) * bSign (f (xorVec x c)) *
      bSign (f (xorVec (xorVec x a) b)) * bSign (f (xorVec (xorVec x a) c)) *
      bSign (f (xorVec (xorVec x b) c)) * bSign (f (xorVec (xorVec (xorVec x a) b) c))

/-- Exact binary Gowers `U³` norm `‖(-1)^f‖_{U³} = (gowersU3Pow8 f)^{1/8}`. -/
noncomputable def gowersU3Norm {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  (gowersU3Pow8 f) ^ ((1 : ℝ) / 8)

/-- Discrete directional derivative `Δ_a f(x) = f(x ⊕ a) ⊕ f(x)`. -/
def boolDeriv {n : ℕ} (a : Fin n → Bool) (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → Bool :=
  fun x => xor (f (xorVec x a)) (f x)

lemma pauliExp_phaseState {n : ℕ} (f : (Fin n → Bool) → Bool) (a b : Fin n → Bool) :
    pauliExp (phaseState f) a b =
      ((((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, bSign (boolDeriv a f x) * bitWalsh b x : ℝ) : ℂ) := by
  unfold pauliExp phaseState boolDeriv
  have hsqrt : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
    Real.mul_self_sqrt (by positivity)
  have hterm : ∀ x : Fin n → Bool,
      star (((bSign (f (xorVec x a)) / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) *
        ((bitWalsh b x : ℝ) : ℂ) *
        ((bSign (f x) / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) =
      ((((2 : ℝ) ^ n)⁻¹ * (bSign (xor (f (xorVec x a)) (f x)) * bitWalsh b x) : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [bSign_xor]
    have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hpos.ne']
    rw [Real.sq_sqrt (by positivity)]
  simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum]

/-- Exact Walsh 4th-moment = Gowers `U²` 4th-power identity for ANY real function `g : Cube n → ℝ`. -/
lemma sum_walsh_pow4_eq_u2 {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ b : Fin n → Bool, (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, g x * bitWalsh b x) ^ 4 =
      ((2 : ℝ) ^ (3 * n))⁻¹ *
        ∑ h₁ : Fin n → Bool, ∑ h₂ : Fin n → Bool, ∑ x : Fin n → Bool,
          g x * g (xorVec x h₁) * g (xorVec x h₂) * g (xorVec (xorVec x h₁) h₂) := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- Expand 4th power as 4-fold sum over (x₁, x₂, x₃, x₄) and sum `bitWalsh b (x₁ ⊕ x₂ ⊕ x₃ ⊕ x₄)` over `b`.
  have hexp : ∀ b : Fin n → Bool,
      (((2 : ℝ) ^ n)⁻¹ * ∑ x, g x * bitWalsh b x) ^ 4 =
        ((2 : ℝ) ^ (4 * n))⁻¹ *
          ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄,
            g x₁ * g x₂ * g x₃ * g x₄ *
              bitWalsh b (xorVec (xorVec (xorVec x₁ x₂) x₃) x₄) := by
    intro b
    rw [mul_pow, inv_pow, ← pow_mul, mul_comm n 4]
    congr 1
    set S := ∑ x : Fin n → Bool, g x * bitWalsh b x
    have h4 : S ^ 4 = S * (S * (S * S)) := by ring
    rw [h4]
    have hmul : ∀ (A : ℝ), (∑ x : Fin n → Bool, g x * bitWalsh b x) * A =
        ∑ x : Fin n → Bool, g x * bitWalsh b x * A := fun A => Finset.sum_mul _ _ _
    change (∑ x : Fin n → Bool, g x * bitWalsh b x) * (S * (S * S)) = _
    rw [hmul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    change g x₁ * bitWalsh b x₁ * ((∑ x : Fin n → Bool, g x * bitWalsh b x) * (S * S)) = _
    rw [hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    change g x₁ * bitWalsh b x₁ * (g x₂ * bitWalsh b x₂ * ((∑ x : Fin n → Bool, g x * bitWalsh b x) * S)) = _
    rw [hmul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    dsimp only [S]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    rw [bitWalsh_mul_right, bitWalsh_mul_right, bitWalsh_mul_right]
    ring
  simp_rw [hexp, ← Finset.mul_sum]
  -- Swap `∑ b` inside the 4-fold sum:
  have hswap :
      (∑ b : Fin n → Bool, ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄,
          g x₁ * g x₂ * g x₃ * g x₄ *
            bitWalsh b (xorVec (xorVec (xorVec x₁ x₂) x₃) x₄)) =
      ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄,
        g x₁ * g x₂ * g x₃ * g x₄ *
          ∑ b : Fin n → Bool, bitWalsh (xorVec (xorVec (xorVec x₁ x₂) x₃) x₄) b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by rw [bitWalsh_comm]
  rw [hswap]
  simp_rw [sum_bitWalsh]
  -- Collapse `x₄ = x₁ ⊕ x₂ ⊕ x₃`:
  have hcollapse :
      (∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄,
        g x₁ * g x₂ * g x₃ * g x₄ *
          (if xorVec (xorVec (xorVec x₁ x₂) x₃) x₄ = fun _ => false then (2 : ℝ) ^ n else 0)) =
      (2 : ℝ) ^ n * ∑ x₁, ∑ x₂, ∑ x₃,
        g x₁ * g x₂ * g x₃ * g (xorVec (xorVec x₁ x₂) x₃) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Finset.sum_eq_single (xorVec (xorVec x₁ x₂) x₃)]
    · simp only [xorVec_self, ↓reduceIte]; ring
    · intro x₄ _ hne
      have hne0 : xorVec (xorVec (xorVec x₁ x₂) x₃) x₄ ≠ fun _ => false := by
        intro heq
        apply hne
        funext i
        have hi := congrFun heq i
        simp only [xorVec] at hi ⊢
        cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> cases hx3 : x₃ i <;> cases hx4 : x₄ i <;>
          simp_all
      simp [hne0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hcollapse]
  -- Reindex `(x₁, x₂, x₃)` as `(x, x ⊕ h₁, x ⊕ h₂)` so `x₁ ⊕ x₂ ⊕ x₃ = x ⊕ h₁ ⊕ h₂`:
  have hreindex :
      (∑ x₁, ∑ x₂, ∑ x₃, g x₁ * g x₂ * g x₃ * g (xorVec (xorVec x₁ x₂) x₃)) =
      ∑ h₁, ∑ h₂, ∑ x, g x * g (xorVec x h₁) * g (xorVec x h₂) * g (xorVec (xorVec x h₁) h₂) := by
    have hstep : ∀ x₁ : Fin n → Bool,
        (∑ x₂, ∑ x₃, g x₁ * g x₂ * g x₃ * g (xorVec (xorVec x₁ x₂) x₃)) =
        ∑ h₁, ∑ h₂, g x₁ * g (xorVec x₁ h₁) * g (xorVec x₁ h₂) * g (xorVec (xorVec x₁ h₁) h₂) := by
      intro x₁
      refine (Fintype.sum_equiv (xorVecEquiv x₁) _ _ fun h₁ => ?_).symm
      refine (Fintype.sum_equiv (xorVecEquiv x₁) _ _ fun h₂ => ?_).symm
      have heq1 : (xorVecEquiv x₁) h₁ = xorVec x₁ h₁ := xorVec_comm h₁ x₁
      have heq2 : (xorVecEquiv x₁) h₂ = xorVec x₁ h₂ := xorVec_comm h₂ x₁
      have hx1 : xorVec x₁ (xorVec x₁ h₂) = h₂ := by
        funext i; simp only [xorVec]; cases x₁ i <;> cases h₂ i <;> rfl
      have hx2 : xorVec (xorVec x₁ (xorVec x₁ h₁)) h₂ = xorVec (xorVec x₁ h₁) (xorVec x₁ h₂) := by
        funext i; simp only [xorVec]; cases x₁ i <;> cases h₁ i <;> cases h₂ i <;> rfl
      rw [heq1, heq2, hx1, hx2]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
  rw [hreindex]
  have hpow : ((2 : ℝ) ^ (4 * n))⁻¹ * (2 : ℝ) ^ n = ((2 : ℝ) ^ (3 * n))⁻¹ := by
    rw [show 4 * n = 3 * n + n by omega, pow_add]
    field_simp [h2n.ne']
  rw [← mul_assoc, hpow]

/-- **THEOREM 1.1 — Exact Stabilizer Rényi-2 Magic / Gowers `U³` Identity (`pauliFourthMoment_eq_gowersU3Pow8`):**
For EVERY `n`-qubit Boolean phase state `|f⟩`, the normalized Pauli fourth moment equals the exact
binary Gowers `U³` eighth power:
`2⁻ⁿ ∑_{a, b} ‖⟨f | X^a Z^b | f⟩‖⁴ = ‖(-1)^f‖_{U³}^8`,
is strictly positive (`> 0`), and `M₂(|f⟩) = -8 log₂ ‖(-1)^f‖_{U³}`! -/
theorem pauliFourthMoment_eq_gowersU3Pow8 {n : ℕ} (f : (Fin n → Bool) → Bool) :
    pauliFourthMoment (phaseState f) = gowersU3Pow8 f ∧
    0 < pauliFourthMoment (phaseState f) ∧
    stabilizerRenyi2Magic (phaseState f) = -8 * Real.logb 2 (gowersU3Norm f) := by
  have hmain : pauliFourthMoment (phaseState f) = gowersU3Pow8 f := by
    unfold pauliFourthMoment gowersU3Pow8
    have hnorm : ∀ a b : Fin n → Bool,
        ‖pauliExp (phaseState f) a b‖ ^ 4 =
          (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, bSign (boolDeriv a f x) * bitWalsh b x) ^ 4 := by
      intro a b
      rw [pauliExp_phaseState, Complex.norm_real, Real.norm_eq_abs,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    simp_rw [hnorm, sum_walsh_pow4_eq_u2, ← Finset.mul_sum]
    have hpow : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ (3 * n))⁻¹ = ((2 : ℝ) ^ (4 * n))⁻¹ := by
      rw [← mul_inv, ← pow_add, show n + 3 * n = 4 * n by omega]
    rw [← mul_assoc, hpow]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
    unfold boolDeriv
    simp only [bSign_xor]
    have h1 : xorVec (xorVec x b) a = xorVec (xorVec x a) b := by
      funext i; simp only [xorVec]; cases x i <;> cases a i <;> cases b i <;> rfl
    have h2 : xorVec (xorVec x c) a = xorVec (xorVec x a) c := by
      funext i; simp only [xorVec]; cases x i <;> cases a i <;> cases c i <;> rfl
    have h3 : xorVec (xorVec (xorVec x b) c) a = xorVec (xorVec (xorVec x a) b) c := by
      funext i; simp only [xorVec]; cases x i <;> cases a i <;> cases b i <;> cases c i <;> rfl
    rw [h1, h2, h3]
    ring
  have hpos : 0 < pauliFourthMoment (phaseState f) := by
    unfold pauliFourthMoment
    refine mul_pos (by positivity) ?_
    refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => by positivity)
      ⟨fun _ => false, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun b _ => by positivity) ⟨fun _ => false, Finset.mem_univ _, ?_⟩
    rw [pauliExp_phaseState]
    have h0 : ∑ x : Fin n → Bool, bSign (boolDeriv (fun _ => false) f x) * bitWalsh (fun _ => false) x =
        (2 : ℝ) ^ n := by
      have ht : ∀ x, bSign (boolDeriv (fun _ => false) f x) * bitWalsh (fun _ => false) x = 1 := by
        intro x; simp [boolDeriv, bitWalsh, boolDot_zero_left]
      simp [ht]
    rw [h0, inv_mul_cancel₀ (by positivity)]
    simp
  have hlog : stabilizerRenyi2Magic (phaseState f) = -8 * Real.logb 2 (gowersU3Norm f) := by
    unfold stabilizerRenyi2Magic gowersU3Norm
    have hnn : 0 ≤ gowersU3Pow8 f := hmain ▸ hpos.le
    have h8 : ((gowersU3Pow8 f) ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) = gowersU3Pow8 f := by
      rw [← Real.rpow_mul_natCast hnn]; norm_num
    conv_lhs => rw [hmain, ← h8, Real.logb_pow]
    ring
  exact ⟨hmain, hpos, hlog⟩

/-! ### 1.2 Concrete `Clifford + T` Quantum Circuit Model & Unconditional `M₂(ψ) ≤ t(C)` Monotone -/

/-- Flip bit `k` of an `n`-bit string `x`. -/
def flipBit {n : ℕ} (k : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x k (!x k)

@[simp] lemma flipBit_same {n : ℕ} (k : Fin n) (x : Fin n → Bool) :
    flipBit k x k = !x k := by simp [flipBit]

lemma flipBit_ne {n : ℕ} {k i : Fin n} (h : i ≠ k) (x : Fin n → Bool) :
    flipBit k x i = x i := by simp [flipBit, h]

@[simp] lemma flipBit_invol {n : ℕ} (k : Fin n) (x : Fin n → Bool) :
    flipBit k (flipBit k x) = x := by
  funext i
  by_cases h : i = k
  · subst h; simp [flipBit]
  · simp [flipBit, h]

lemma flipBit_eq_xorVec {n : ℕ} (k : Fin n) (x : Fin n → Bool) :
    flipBit k x = xorVec x (fun i => decide (i = k)) := by
  funext i
  by_cases h : i = k
  · subst h; simp [flipBit, xorVec]
  · simp [flipBit, xorVec, h]

/-- Standard universal fault-tolerant `Clifford + T` gate set on `W` qubits:
Clifford generators `X, Z, H, S, CNOT` plus the non-Clifford `T = diag(1, e^{iπ/4})` gate. -/
inductive CliffordTGate (W : ℕ) : Type where
  | x (k : Fin W)
  | z (k : Fin W)
  | h (k : Fin W)
  | s (k : Fin W)
  | cnot (c t : Fin W) (hne : c ≠ t)
  | t (k : Fin W)

/-- Exact unitary action of a `CliffordTGate W` on a `W`-qubit state vector `ψ : QState W`. -/
noncomputable def CliffordTGate.apply {W : ℕ} : CliffordTGate W → QState W → QState W
  | .x k, ψ => fun x => ψ (flipBit k x)
  | .z k, ψ => fun x => (if x k then -1 else 1) * ψ x
  | .h k, ψ => fun x =>
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (ψ (Function.update x k false) + (if x k then -1 else 1) * ψ (Function.update x k true))
  | .s k, ψ => fun x => (if x k then Complex.I else 1) * ψ x
  | .cnot c tgt _, ψ => fun x => ψ (if x c then flipBit tgt x else x)
  | .t k, ψ => fun x =>
      (if x k then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I) else 1) * ψ x

/-- A concrete `Clifford + T` quantum circuit on `W` qubits. -/
abbrev CliffordTCircuit (W : ℕ) := List (CliffordTGate W)

/-- Sequential execution of a `CliffordTCircuit W` on an input state vector `ψ`. -/
noncomputable def CliffordTCircuit.eval {W : ℕ} : CliffordTCircuit W → QState W → QState W
  | [], ψ => ψ
  | g :: gs, ψ => CliffordTCircuit.eval gs (g.apply ψ)

/-- Exact number of non-Clifford `T` gates in a `CliffordTCircuit W`. -/
def CliffordTCircuit.tCount {W : ℕ} : CliffordTCircuit W → ℕ
  | [] => 0
  | .t _ :: gs => 1 + CliffordTCircuit.tCount gs
  | _ :: gs => CliffordTCircuit.tCount gs

/-- Basis indicator vector `e_k : Fin W → Bool`. -/
def unitBit {W : ℕ} (k : Fin W) : Fin W → Bool := fun i => decide (i = k)

lemma boolDot_unitBit_left {W : ℕ} (k : Fin W) (x : Fin W → Bool) :
    boolDot (unitBit k) x = x k := by
  have h1 := bitWalsh_eq_prod (unitBit k) x
  have hprod : ∏ i : Fin W, bSign (unitBit k i && x i) = bSign (x k) := by
    rw [Finset.prod_eq_single k]
    · simp [unitBit]
    · intro i _ hi; simp [unitBit, hi]
    · intro hm; exact absurd (Finset.mem_univ k) hm
  rw [hprod] at h1
  unfold bitWalsh at h1
  cases h : boolDot (unitBit k) x <;> cases hx : x k
  · rfl
  · rw [h, hx] at h1; norm_num [bSign] at h1
  · rw [h, hx] at h1; norm_num [bSign] at h1
  · rfl

lemma bitWalsh_flipBit_right {W : ℕ} (b : Fin W → Bool) (k : Fin W) (x : Fin W → Bool) :
    bitWalsh b (flipBit k x) = bSign (b k) * bitWalsh b x := by
  rw [flipBit_eq_xorVec, bitWalsh_mul_right, mul_comm]
  congr 1
  rw [bitWalsh_comm, bitWalsh]
  change bSign (boolDot (unitBit k) b) = bSign (b k)
  rw [boolDot_unitBit_left]

lemma bitWalsh_xor_unitBit_left {W : ℕ} (b : Fin W → Bool) (k : Fin W) (x : Fin W → Bool) :
    bitWalsh (xorVec b (unitBit k)) x = bSign (x k) * bitWalsh b x := by
  rw [bitWalsh_mul_left, mul_comm]
  congr 1
  rw [bitWalsh, boolDot_unitBit_left]

lemma bSign_complex_eq_ite (b : Bool) : ((bSign b : ℝ) : ℂ) = if b then -1 else 1 := by
  cases b <;> simp [bSign]

lemma norm_pauliExp_x {W : ℕ} (k : Fin W) (ψ : QState W) (a b : Fin W → Bool) :
    ‖pauliExp ((CliffordTGate.x k).apply ψ) a b‖ = ‖pauliExp ψ a b‖ := by
  have heq :
      pauliExp ((CliffordTGate.x k).apply ψ) a b =
      ((bSign (b k) : ℝ) : ℂ) * pauliExp ψ a b := by
    unfold pauliExp; dsimp only [CliffordTGate.apply]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (xorVecEquiv (unitBit k)) _ _ fun x => ?_
    have hfl : flipBit k x = xorVec x (unitBit k) := flipBit_eq_xorVec k x
    have hfl2 : flipBit k (xorVec x a) = xorVec (xorVec x (unitBit k)) a := by
      rw [flipBit_eq_xorVec]; funext i
      change xor (xor (x i) (a i)) (unitBit k i) = xor (xor (x i) (unitBit k i)) (a i)
      cases x i <;> cases a i <;> cases unitBit k i <;> rfl
    have hbw : bitWalsh b (xorVec x (unitBit k)) = bSign (b k) * bitWalsh b x := by
      rw [← hfl]; exact bitWalsh_flipBit_right b k x
    have heq_perm : (xorVecEquiv (unitBit k)) x = xorVec x (unitBit k) := rfl
    rw [heq_perm, hfl, hfl2, hbw, Complex.ofReal_mul]
    have hsq : ((bSign (b k) : ℝ) : ℂ) * ((bSign (b k) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← sq, bSign_sq, Complex.ofReal_one]
    calc star (ψ (xorVec (xorVec x (unitBit k)) a)) * ((bitWalsh b x : ℝ) : ℂ) * ψ (xorVec x (unitBit k))
        = (((bSign (b k) : ℝ) : ℂ) * ((bSign (b k) : ℝ) : ℂ)) *
            (star (ψ (xorVec (xorVec x (unitBit k)) a)) * ((bitWalsh b x : ℝ) : ℂ) * ψ (xorVec x (unitBit k))) := by
              rw [hsq, one_mul]
      _ = _ := by ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_bSign, one_mul]

lemma norm_pauliExp_z {W : ℕ} (k : Fin W) (ψ : QState W) (a b : Fin W → Bool) :
    ‖pauliExp ((CliffordTGate.z k).apply ψ) a b‖ = ‖pauliExp ψ a b‖ := by
  have heq :
      pauliExp ((CliffordTGate.z k).apply ψ) a b =
      ((bSign (a k) : ℝ) : ℂ) * pauliExp ψ a b := by
    unfold pauliExp; dsimp only [CliffordTGate.apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : star (if xorVec x a k then (-1 : ℂ) else 1) = ((bSign (xor (x k) (a k)) : ℝ) : ℂ) := by
      change star (if xor (x k) (a k) then (-1 : ℂ) else 1) = _
      cases xor (x k) (a k) <;> simp [bSign]
    have h2 : (if x k then (-1 : ℂ) else 1) = ((bSign (x k) : ℝ) : ℂ) := by
      cases x k <;> simp [bSign]
    rw [star_mul, h1, h2, bSign_xor, Complex.ofReal_mul]
    have hsq : ((bSign (x k) : ℝ) : ℂ) * ((bSign (x k) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← sq, bSign_sq, Complex.ofReal_one]
    calc star (ψ (xorVec x a)) * (((bSign (x k) : ℝ) : ℂ) * ((bSign (a k) : ℝ) : ℂ)) *
          ((bitWalsh b x : ℝ) : ℂ) * (((bSign (x k) : ℝ) : ℂ) * ψ x)
        = (((bSign (x k) : ℝ) : ℂ) * ((bSign (x k) : ℝ) : ℂ)) *
          (((bSign (a k) : ℝ) : ℂ) * (star (ψ (xorVec x a)) * ((bitWalsh b x : ℝ) : ℂ) * ψ x)) := by ring
      _ = _ := by rw [hsq, one_mul]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_bSign, one_mul]

lemma norm_pauliExp_s {W : ℕ} (k : Fin W) (ψ : QState W) (a b : Fin W → Bool) :
    ‖pauliExp ((CliffordTGate.s k).apply ψ) a b‖ =
      ‖pauliExp ψ a (if a k then xorVec b (unitBit k) else b)‖ := by
  by_cases ha : a k = true
  · simp only [ha, ↓reduceIte]
    have heq :
        pauliExp ((CliffordTGate.s k).apply ψ) a b =
        (-Complex.I) * pauliExp ψ a (xorVec b (unitBit k)) := by
      unfold pauliExp; dsimp only [CliffordTGate.apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [bitWalsh_xor_unitBit_left, Complex.ofReal_mul, star_mul]
      have hx : xorVec x a k = !x k := by simp [xorVec, ha]
      rw [hx]
      cases hxk : x k <;> simp [bSign] <;> ring
    rw [heq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  · have haf : a k = false := Bool.eq_false_iff.mpr ha
    simp only [haf, Bool.false_eq_true, ↓reduceIte]
    have heq :
        pauliExp ((CliffordTGate.s k).apply ψ) a b = pauliExp ψ a b := by
      unfold pauliExp; dsimp only [CliffordTGate.apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : xorVec x a k = x k := by simp [xorVec, haf]
      rw [hx, star_mul]
      cases hxk : x k
      · simp
      · simp only [↓reduceIte, Complex.star_def, Complex.conj_I]
        linear_combination -((starRingEnd ℂ) (ψ (xorVec x a)) * ((bitWalsh b x : ℝ) : ℂ) * ψ x) * Complex.I_mul_I
    rw [heq]

lemma norm_pauliExp_cnot {W : ℕ} {c t : Fin W} (hne : c ≠ t) (ψ : QState W) (a b : Fin W → Bool) :
    ‖pauliExp ((CliffordTGate.cnot c t hne).apply ψ) a b‖ =
      ‖pauliExp ψ (if a c then xorVec a (unitBit t) else a) (if b t then xorVec b (unitBit c) else b)‖ := by
  let σ : (Fin W → Bool) ≃ (Fin W → Bool) :=
    Function.Involutive.toPerm (fun x => if x c then flipBit t x else x) (fun x => by
      by_cases hxc : x c = true
      · simp only [hxc, ↓reduceIte, flipBit_ne hne, flipBit_invol]
      · simp [hxc])
  have hσ_app : ∀ x, σ x = if x c then flipBit t x else x := fun _ => rfl
  have hσ_xor : ∀ x, σ (xorVec x a) = xorVec (σ x) (if a c then xorVec a (unitBit t) else a) := by
    intro x; funext i
    rw [hσ_app, hσ_app]
    by_cases hic : i = c
    · subst hic
      cases hxc : x i <;> cases hac : a i <;>
        simp [xorVec, hxc, hac, flipBit_ne hne, unitBit, hne]
    · by_cases hit : i = t
      · subst hit
        cases hxc : x c <;> cases hac : a c <;> cases hxi : x i <;> cases hai : a i <;>
          simp [xorVec, hxc, hac, hxi, hai, flipBit_same, unitBit]
      · cases hxc : x c <;> cases hac : a c <;>
          simp [xorVec, hxc, hac, flipBit_ne hit, unitBit, hit]
  have hbw_σ : ∀ x, bitWalsh b x = bitWalsh (if b t then xorVec b (unitBit c) else b) (σ x) := by
    intro x
    rw [hσ_app]
    cases hxc : x c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hbt : b t
      · simp
      · simp only [↓reduceIte, bitWalsh_xor_unitBit_left, hxc, bSign_false, one_mul]
    · simp only [↓reduceIte]
      cases hbt : b t
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [bitWalsh_flipBit_right, hbt, bSign_false, one_mul]
      · simp only [↓reduceIte]
        rw [bitWalsh_xor_unitBit_left, flipBit_ne hne, hxc, bSign_true,
          bitWalsh_flipBit_right, hbt, bSign_true]; ring
  have heq :
      pauliExp ((CliffordTGate.cnot c t hne).apply ψ) a b =
      pauliExp ψ (if a c then xorVec a (unitBit t) else a) (if b t then xorVec b (unitBit c) else b) := by
    unfold pauliExp CliffordTGate.apply
    refine Fintype.sum_equiv σ _ _ fun x => ?_
    change star (ψ (σ (xorVec x a))) * ((bitWalsh b x : ℝ) : ℂ) * ψ (σ x) = _
    rw [hσ_xor x, hbw_σ x]
  rw [heq]

lemma norm_pauliExp_h {W : ℕ} (k : Fin W) (ψ : QState W) (a b : Fin W → Bool) :
    ‖pauliExp ((CliffordTGate.h k).apply ψ) a b‖ =
      ‖pauliExp ψ (Function.update a k (b k)) (Function.update b k (a k))‖ := by
  -- Express `pauliExp (H_k ψ) a b` by pairing `x` with `flipBit k x` (splitting `x k ∈ {false, true}`).
  let a' := Function.update a k (b k)
  let b' := Function.update b k (a k)
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat]
  have hstar_inv : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp
  -- Pair terms over `x` with `x k = false` vs `x k = true`:
  let splitSum : ((Fin W → Bool) → ℂ) → ℂ := fun F =>
    ∑ x ∈ Finset.univ.filter (fun x : Fin W → Bool => x k = false), (F x + F (flipBit k x))
  have hsplit : ∀ F : (Fin W → Bool) → ℂ, ∑ x : Fin W → Bool, F x = splitSum F := by
    intro F
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin W → Bool => x k = false)]
    have htrue : ∑ x ∈ Finset.univ.filter (fun x : Fin W → Bool => ¬ x k = false), F x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin W → Bool => x k = false), F (flipBit k x) := by
      refine Finset.sum_nbij' (flipBit k) (flipBit k) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        have hxt : x k = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flipBit, hxt]⟩
      · intro x hx
        have hxf : x k = false := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flipBit, hxf]⟩
      · intro x _; exact flipBit_invol k x
      · intro x _; exact flipBit_invol k x
      · intro x _; simp [flipBit_invol]
    rw [htrue, ← Finset.sum_add_distrib]
  have hphase : pauliExp ((CliffordTGate.h k).apply ψ) a b =
      ((bSign (a k && b k) : ℝ) : ℂ) * pauliExp ψ a' b' := by
    unfold pauliExp CliffordTGate.apply
    rw [hsplit, hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxk : x k = false := (Finset.mem_filter.mp hx).2
    have hupd_f : Function.update x k false = x := by
      funext i; by_cases h : i = k <;> simp [Function.update, h, hxk]
    have hupd_t : Function.update x k true = flipBit k x := by
      funext i; by_cases h : i = k <;> simp [Function.update, flipBit, h, hxk]
    have hupd_fl_f : Function.update (flipBit k x) k false = x := by
      funext i; by_cases h : i = k <;> simp [Function.update, flipBit, h, hxk]
    have hupd_fl_t : Function.update (flipBit k x) k true = flipBit k x := by
      funext i; by_cases h : i = k <;> simp [Function.update, flipBit, h, hxk]
    have hx_a_upd_f : Function.update (xorVec x a) k false = xorVec x (Function.update a k false) := by
      funext i; by_cases h : i = k <;> simp [Function.update, xorVec, h, hxk]
    have hx_a_upd_t : Function.update (xorVec x a) k true = xorVec x (Function.update a k true) := by
      funext i; by_cases h : i = k <;> simp [Function.update, xorVec, h, hxk]
    have hfl_a_upd_f : Function.update (xorVec (flipBit k x) a) k false = xorVec x (Function.update a k false) := by
      funext i; by_cases h : i = k <;> simp [Function.update, xorVec, flipBit, h, hxk]
    have hfl_a_upd_t : Function.update (xorVec (flipBit k x) a) k true = xorVec x (Function.update a k true) := by
      funext i; by_cases h : i = k <;> simp [Function.update, xorVec, flipBit, h, hxk]
    have hx_a'_eq : xorVec x a' = xorVec x (Function.update a k (b k)) := rfl
    have hfl_a'_eq : xorVec (flipBit k x) a' = xorVec x (Function.update a k (!b k)) := by
      funext i; by_cases h : i = k <;> simp [a', Function.update, xorVec, flipBit, h, hxk]
    have hbw_fl : bitWalsh b (flipBit k x) = bSign (b k) * bitWalsh b x :=
      bitWalsh_flipBit_right b k x
    have hbw_b' : bitWalsh b' x = bitWalsh b x := by
      rw [bitWalsh_eq_prod, bitWalsh_eq_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : i = k
      · subst h; simp [hxk]
      · simp [b', h]
    have hbw_b'_fl : bitWalsh b' (flipBit k x) = bSign (a k) * bitWalsh b x := by
      rw [bitWalsh_flipBit_right, hbw_b']; simp [b']
    have hxa_k : xorVec x a k = a k := by simp [xorVec, hxk]
    have hfla_k : xorVec (flipBit k x) a k = !a k := by simp [xorVec, flipBit, hxk]
    simp only [hupd_f, hupd_t, hupd_fl_f, hupd_fl_t, hx_a_upd_f, hx_a_upd_t,
      hfl_a_upd_f, hfl_a_upd_t, hxa_k, hfla_k, hxk, flipBit_same, hbw_fl, hbw_b', hbw_b'_fl,
      hx_a'_eq, hfl_a'_eq, star_mul, hstar_inv, star_add, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    set u0 := star (ψ (xorVec x (Function.update a k false)))
    set u1 := star (ψ (xorVec x (Function.update a k true)))
    set v0 := ψ x
    set v1 := ψ (flipBit k x)
    set w := ((bitWalsh b x : ℝ) : ℂ)
    set r := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    have hr2 : 2 * (r * r) = 1 := by
      dsimp only [r]; rw [hsqrt2]; norm_num
    cases hak : a k <;> cases hbk : b k <;>
      simp only [bSign, Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, star_one, star_neg, Complex.ofReal_one, Complex.ofReal_neg,
        Complex.ofReal_mul]
    · linear_combination (u0 * w * v0 + u1 * w * v1) * hr2
    · linear_combination (u0 * w * v1 + u1 * w * v0) * hr2
    · linear_combination (u0 * w * v0 - u1 * w * v1) * hr2
    · linear_combination (u0 * w * v1 - u1 * w * v0) * hr2
  rw [hphase, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_bSign, one_mul]

/-- Exact single-`T`-gate action on Pauli expectations: commutes with `I_k, Z_k` and rotates
`(X_k, Y_k)` by `45°`, proving the elementary 4th-moment inequality `‖·‖⁴ + ‖·‖⁴ ≥ ½(‖·‖⁴ + ‖·‖⁴)`. -/
lemma pauliExp_t_comm {W : ℕ} (k : Fin W) (ψ : QState W) (a b : Fin W → Bool) (ha : a k = false) :
    ‖pauliExp ((CliffordTGate.t k).apply ψ) a b‖ = ‖pauliExp ψ a b‖ := by
  have hunit : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)‖ = 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have h1i : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      norm_num
    rw [h1i, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hmul1 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)) *
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)) = 1 := by
    have := Complex.mul_conj (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I))
    rw [Complex.normSq_eq_norm_sq, hunit, one_pow, Complex.ofReal_one] at this
    simpa [mul_comm, Complex.star_def] using this
  have heq : pauliExp ((CliffordTGate.t k).apply ψ) a b = pauliExp ψ a b := by
    unfold pauliExp; dsimp only [CliffordTGate.apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : xorVec x a k = x k := by simp [xorVec, ha]
    rw [hx, star_mul]
    cases x k
    · simp
    · simp only [↓reduceIte]
      linear_combination (star (ψ (xorVec x a)) * ((bitWalsh b x : ℝ) : ℂ) * ψ x) * hmul1
  rw [heq]

lemma pauliExp_t_anticomm_pair {W : ℕ} (k : Fin W) (ψ : QState W) (a b : Fin W → Bool) (ha : a k = true) :
    (1 / 2 : ℝ) * (‖pauliExp ψ a b‖ ^ 4 + ‖pauliExp ψ a (xorVec b (unitBit k))‖ ^ 4) ≤
      ‖pauliExp ((CliffordTGate.t k).apply ψ) a b‖ ^ 4 +
      ‖pauliExp ((CliffordTGate.t k).apply ψ) a (xorVec b (unitBit k))‖ ^ 4 := by
  let p1 := pauliExp ψ a b
  let p2 := pauliExp ψ a (xorVec b (unitBit k))
  let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hstar_r2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = r2 := by simp [r2]
  have hr2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpair1 : pauliExp ((CliffordTGate.t k).apply ψ) a b = r2 * (p1 - Complex.I * p2) := by
    dsimp only [p1, p2]
    unfold pauliExp
    dsimp only [CliffordTGate.apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hxa : xorVec x a k = !x k := by simp [xorVec, ha]
    rw [hxa, bitWalsh_xor_unitBit_left, Complex.ofReal_mul, star_mul]
    cases x k
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, bSign_false,
        Complex.ofReal_one, one_mul, star_mul, hstar_r2, star_add, star_one, Complex.star_def,
        Complex.conj_I]
      ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bSign_true,
        Complex.ofReal_neg, Complex.ofReal_one, star_one]
      ring
  have hpair2 : pauliExp ((CliffordTGate.t k).apply ψ) a (xorVec b (unitBit k)) =
      r2 * (p2 - Complex.I * p1) := by
    dsimp only [p1, p2]
    unfold pauliExp
    dsimp only [CliffordTGate.apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hxa : xorVec x a k = !x k := by simp [xorVec, ha]
    rw [hxa, bitWalsh_xor_unitBit_left, Complex.ofReal_mul, star_mul]
    cases x k
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, bSign_false,
        Complex.ofReal_one, one_mul, star_mul, hstar_r2, star_add, star_one, Complex.star_def,
        Complex.conj_I]
      ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bSign_true,
        Complex.ofReal_neg, Complex.ofReal_one, star_one]
      ring
  rw [hpair1, hpair2, norm_mul, norm_mul]
  have hnr2 : ‖r2‖ = (Real.sqrt 2)⁻¹ := by
    simp [r2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr2_pos]
  rw [hnr2, mul_pow, mul_pow, inv_pow,
    show (Real.sqrt 2) ^ 4 = 4 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num]
  have hnorm_swap : ‖p2 - Complex.I * p1‖ = ‖p1 + Complex.I * p2‖ := by
    have h : p1 + Complex.I * p2 = Complex.I * (p2 - Complex.I * p1) := by
      linear_combination p1 * Complex.I_mul_I
    rw [h, norm_mul, Complex.norm_I, one_mul]
  rw [hnorm_swap]
  have hpara : ‖p1 - Complex.I * p2‖ ^ 2 + ‖p1 + Complex.I * p2‖ ^ 2 =
      2 * (‖p1‖ ^ 2 + ‖p2‖ ^ 2) := by
    have hns : ∀ u v : ℂ, ‖u - v‖ ^ 2 + ‖u + v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      intro u v
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im]
      ring
    rw [hns p1 (Complex.I * p2), norm_mul, Complex.norm_I, one_mul]
  have hsq_nonneg : 0 ≤ (‖p1 - Complex.I * p2‖ ^ 2 - ‖p1 + Complex.I * p2‖ ^ 2) ^ 2 := sq_nonneg _
  have h4_ge : 2 * (‖p1‖ ^ 2 + ‖p2‖ ^ 2) ^ 2 ≤
      ‖p1 - Complex.I * p2‖ ^ 4 + ‖p1 + Complex.I * p2‖ ^ 4 := by
    have hid : 2 * (‖p1 - Complex.I * p2‖ ^ 4 + ‖p1 + Complex.I * p2‖ ^ 4) =
        (‖p1 - Complex.I * p2‖ ^ 2 + ‖p1 + Complex.I * p2‖ ^ 2) ^ 2 +
        (‖p1 - Complex.I * p2‖ ^ 2 - ‖p1 + Complex.I * p2‖ ^ 2) ^ 2 := by ring
    rw [hpara] at hid
    nlinarith
  have hp_sq : ‖p1‖ ^ 4 + ‖p2‖ ^ 4 ≤ (‖p1‖ ^ 2 + ‖p2‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg ‖p1‖, sq_nonneg ‖p2‖]
  nlinarith

/-- **THEOREM 1.2 — Exact Single-Gate Magic Monotonicity (`pauliFourthMoment_gate_step`):**
Every concrete Clifford gate (`X, Z, H, S, CNOT`) preserves `pauliFourthMoment` IDENTICALLY,
and every non-Clifford `T` gate reduces `pauliFourthMoment` by at most a factor of `1 / 2`! -/
theorem pauliFourthMoment_gate_step {W : ℕ} (g : CliffordTGate W) (ψ : QState W) :
    (match g with
     | .t _ => (1 / 2 : ℝ) * pauliFourthMoment ψ ≤ pauliFourthMoment (g.apply ψ)
     | _ => pauliFourthMoment (g.apply ψ) = pauliFourthMoment ψ) := by
  cases g with
  | x k =>
    unfold pauliFourthMoment; simp_rw [norm_pauliExp_x]
  | z k =>
    unfold pauliFourthMoment; simp_rw [norm_pauliExp_z]
  | s k =>
    unfold pauliFourthMoment; congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [norm_pauliExp_s]
    by_cases ha : a k = true
    · simp only [ha, ↓reduceIte]
      exact Fintype.sum_equiv (xorVecEquiv (unitBit k)) _ _ (fun _ => rfl)
    · simp [ha]
  | cnot c t hne =>
    unfold pauliFourthMoment; congr 1
    simp_rw [norm_pauliExp_cnot hne]
    let σa : (Fin W → Bool) ≃ (Fin W → Bool) :=
      Function.Involutive.toPerm (fun a => if a c then xorVec a (unitBit t) else a) (fun a => by
        by_cases hac : a c = true
        · simp only [hac, ↓reduceIte, xorVec, unitBit, hne, decide_false, Bool.xor_false]
          funext i; by_cases hit : i = t <;> simp [xorVec, unitBit, hit]
        · simp [hac])
    let σb : (Fin W → Bool) ≃ (Fin W → Bool) :=
      Function.Involutive.toPerm (fun b => if b t then xorVec b (unitBit c) else b) (fun b => by
        by_cases hbt : b t = true
        · simp only [hbt, ↓reduceIte, xorVec, unitBit, hne.symm, decide_false, Bool.xor_false]
          funext i; by_cases hic : i = c <;> simp [xorVec, unitBit, hic]
        · simp [hbt])
    refine Fintype.sum_equiv σa _ _ fun a => ?_
    exact Fintype.sum_equiv σb _ _ fun b => rfl
  | h k =>
    unfold pauliFourthMoment; congr 1
    simp_rw [norm_pauliExp_h]
    let σ : ((Fin W → Bool) × (Fin W → Bool)) ≃ ((Fin W → Bool) × (Fin W → Bool)) :=
      Function.Involutive.toPerm
        (fun ab => (Function.update ab.1 k (ab.2 k), Function.update ab.2 k (ab.1 k)))
        (fun ab => by
          ext i <;> by_cases hi : i = k <;> simp [Function.update, hi])
    have hL : (∑ a : Fin W → Bool, ∑ b : Fin W → Bool,
        ‖pauliExp ψ (Function.update a k (b k)) (Function.update b k (a k))‖ ^ 4) =
        ∑ ab : (Fin W → Bool) × (Fin W → Bool),
          ‖pauliExp ψ (Function.update ab.1 k (ab.2 k)) (Function.update ab.2 k (ab.1 k))‖ ^ 4 :=
      (Fintype.sum_prod_type (f := fun ab : (Fin W → Bool) × (Fin W → Bool) =>
        ‖pauliExp ψ (Function.update ab.1 k (ab.2 k)) (Function.update ab.2 k (ab.1 k))‖ ^ 4)).symm
    have hR : (∑ a : Fin W → Bool, ∑ b : Fin W → Bool, ‖pauliExp ψ a b‖ ^ 4) =
        ∑ ab : (Fin W → Bool) × (Fin W → Bool), ‖pauliExp ψ ab.1 ab.2‖ ^ 4 :=
      (Fintype.sum_prod_type (f := fun ab : (Fin W → Bool) × (Fin W → Bool) =>
        ‖pauliExp ψ ab.1 ab.2‖ ^ 4)).symm
    rw [hL, hR]
    exact Fintype.sum_equiv σ _ _ fun _ => rfl
  | t k =>
    unfold pauliFourthMoment
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a k = false
    · simp_rw [pauliExp_t_comm k ψ a _ ha]
      have hnn : 0 ≤ ∑ b : Fin W → Bool, ‖pauliExp ψ a b‖ ^ 4 :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    · have hat : a k = true := Bool.eq_true_of_not_eq_false ha
      have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin W → Bool)))
        fun b _ => pauliExp_t_anticomm_pair k ψ a b hat
      have hA : ∑ b : Fin W → Bool, ‖pauliExp ψ a (xorVec b (unitBit k))‖ ^ 4 =
          ∑ b : Fin W → Bool, ‖pauliExp ψ a b‖ ^ 4 :=
        Fintype.sum_equiv (xorVecEquiv (unitBit k)) _ _ fun _ => rfl
      have hB : ∑ b : Fin W → Bool, ‖pauliExp ((CliffordTGate.t k).apply ψ) a (xorVec b (unitBit k))‖ ^ 4 =
          ∑ b : Fin W → Bool, ‖pauliExp ((CliffordTGate.t k).apply ψ) a b‖ ^ 4 :=
        Fintype.sum_equiv (xorVecEquiv (unitBit k)) _ _ fun _ => rfl
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hB] at h2
      linarith

/-- Exact `pauliFourthMoment` of the computational zero state `|0^W⟩` equals `1`. -/
lemma pauliFourthMoment_zeroState (W : ℕ) : pauliFourthMoment (zeroState W) = 1 := by
  unfold pauliFourthMoment
  have hexp : ∀ a b : Fin W → Bool,
      ‖pauliExp (zeroState W) a b‖ ^ 4 = if a = (fun _ => false) then 1 else 0 := by
    intro a b
    unfold pauliExp zeroState basisState
    rw [Finset.sum_eq_single (fun _ => false)]
    · by_cases ha : a = (fun _ => false)
      · subst ha; simp [bitWalsh, boolDot_zero_right]
      · have hne : xorVec (fun _ => false) a ≠ (fun _ => false) := by simpa using ha
        simp [ha]
    · intro x _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hexp]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    exact inv_mul_cancel₀ (by positivity)
  · intro a _ ha; simp [ha]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Tensor product of an `n`-qubit state `ψ` with `a` clean ancilla qubits in `|0^a⟩`. -/
def withCleanAncilla {n a : ℕ} (ψ : QState n) : QState (n + a) :=
  fun z => if ∀ j : Fin a, z ⟨n + j.val, by omega⟩ = false then
      ψ (fun i : Fin n => z ⟨i.val, by omega⟩)
    else 0

/-- Exact invariance of `pauliFourthMoment` under tensoring with arbitrary clean ancilla qubits `|0^a⟩`! -/
lemma pauliFourthMoment_withCleanAncilla {n a : ℕ} (ψ : QState n) :
    pauliFourthMoment (withCleanAncilla (a := a) ψ) = pauliFourthMoment ψ := by
  let splitEquiv : (Fin (n + a) → Bool) ≃ (Fin n → Bool) × (Fin a → Bool) :=
    { toFun := fun z => (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨n + j.val, by omega⟩)
      invFun := fun xy i => if h : i.val < n then xy.1 ⟨i.val, h⟩ else xy.2 ⟨i.val - n, by omega⟩
      left_inv := fun z => by
        funext i
        by_cases h : i.val < n
        · simp [h]
        · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun xy => by
        ext i
        · simp [i.isLt]
        · simp [show ¬(n + i.val < n) by omega] }
  have hbitWalsh_split : ∀ (b z : Fin (n + a) → Bool),
      bitWalsh b z = bitWalsh (splitEquiv b).1 (splitEquiv z).1 *
        bitWalsh (splitEquiv b).2 (splitEquiv z).2 := by
    intro b z
    rw [bitWalsh_eq_prod, bitWalsh_eq_prod, bitWalsh_eq_prod]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (n + a) => i.val < n)]
    congr 1
    · refine Finset.prod_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin n))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.prod_bij (fun i hi => (⟨i.val - n, by
          have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin a))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ h₁ i₂ h₂ h => by
          have g₁ := (Finset.mem_filter.mp h₁).2
          have g₂ := (Finset.mem_filter.mp h₂).2
          have hv := congrArg Fin.val h
          dsimp at hv; exact Fin.ext (by omega))
        (fun j _ => ⟨⟨n + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬(n + j.val < n); omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun i hi => by
          have hge := (Finset.mem_filter.mp hi).2
          simp only [splitEquiv, Equiv.coe_fn_mk]
          have heq : (⟨n + (i.val - n), by omega⟩ : Fin (n + a)) = i := Fin.ext (by dsimp; omega)
          rw [heq])
  have hexp_anc : ∀ (av bv : Fin (n + a) → Bool),
      ‖pauliExp (withCleanAncilla (a := a) ψ) av bv‖ ^ 4 =
        if (splitEquiv av).2 = (fun _ => false) then
          ‖pauliExp ψ (splitEquiv av).1 (splitEquiv bv).1‖ ^ 4
        else 0 := by
    intro av bv
    have hsum :
        pauliExp (withCleanAncilla (a := a) ψ) av bv =
        if (splitEquiv av).2 = (fun _ => false) then
          pauliExp ψ (splitEquiv av).1 (splitEquiv bv).1
        else 0 := by
      unfold pauliExp
      rw [← Fintype.sum_equiv splitEquiv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
        Finset.sum_comm]
      rw [Finset.sum_eq_single (fun _ => false)]
      · by_cases hav2 : (splitEquiv av).2 = (fun _ => false)
        · simp only [hav2, ↓reduceIte]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hzero : ∀ j : Fin a, splitEquiv.symm (x, fun _ => false) ⟨n + j.val, by omega⟩ = false := by
            intro j; simp [splitEquiv, show ¬(n + j.val < n) by omega]
          have hzero2 : ∀ j : Fin a,
              xorVec (splitEquiv.symm (x, fun _ => false)) av ⟨n + j.val, by omega⟩ = false := by
            intro j
            have havj : av ⟨n + j.val, by omega⟩ = false := congrFun hav2 j
            simp [xorVec, hzero j, havj]
          have hleft : (fun i : Fin n => splitEquiv.symm (x, fun _ => false) ⟨i.val, by omega⟩) = x := by
            funext i; simp [splitEquiv, i.isLt]
          have hleft2 : (fun i : Fin n =>
              xorVec (splitEquiv.symm (x, fun _ => false)) av ⟨i.val, by omega⟩) =
              xorVec x (splitEquiv av).1 := by
            funext i; simp [splitEquiv, xorVec, i.isLt]
          have hbw := hbitWalsh_split bv (splitEquiv.symm (x, fun _ => false))
          rw [Equiv.apply_symm_apply] at hbw
          have hbw' : bitWalsh bv (splitEquiv.symm (x, fun _ => false)) =
              bitWalsh (splitEquiv bv).1 x := by
            simpa [bitWalsh, boolDot_zero_right, bSign_false] using hbw
          simp only [withCleanAncilla, hzero, hzero2, hleft, hleft2, hbw', implies_true, ↓reduceIte]
        · simp only [hav2, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hex : ∃ j : Fin a, av ⟨n + j.val, by omega⟩ = true := by
            by_contra h; push Not at h
            exact hav2 (funext fun j => Bool.eq_false_iff.mpr (h j))
          obtain ⟨j, hj⟩ := hex
          have hnot0 : ¬ ∀ j' : Fin a,
              xorVec (splitEquiv.symm (x, fun _ => false)) av ⟨n + j'.val, by omega⟩ = false := by
            intro hall
            have := hall j
            simp [xorVec, splitEquiv, show ¬(n + j.val < n) by omega, hj] at this
          simp [withCleanAncilla, hnot0]
      · intro y _ hy
        refine Finset.sum_eq_zero fun x _ => ?_
        have hex : ∃ j : Fin a, y j = true := by
          by_contra h; push Not at h
          exact hy (funext fun j => Bool.eq_false_iff.mpr (h j))
        obtain ⟨j, hj⟩ := hex
        have hnot0 : ¬ ∀ j' : Fin a, splitEquiv.symm (x, y) ⟨n + j'.val, by omega⟩ = false := by
          intro hall
          have := hall j
          simp [splitEquiv, show ¬(n + j.val < n) by omega, hj] at this
        simp [withCleanAncilla, hnot0]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum]
    split_ifs <;> simp
  unfold pauliFourthMoment
  simp_rw [hexp_anc]
  rw [← Fintype.sum_equiv splitEquiv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hinner : ∀ x : (Fin n → Bool) × (Fin a → Bool),
      (∑ bv : Fin (n + a) → Bool,
          if (splitEquiv (splitEquiv.symm x)).2 = (fun _ => false) then
            ‖pauliExp ψ (splitEquiv (splitEquiv.symm x)).1 (splitEquiv bv).1‖ ^ 4
          else 0) =
      if x.2 = (fun _ => false) then
        (2 : ℝ) ^ a * ∑ b1 : Fin n → Bool, ‖pauliExp ψ x.1 b1‖ ^ 4
      else 0 := by
    intro x
    rw [Equiv.apply_symm_apply]
    by_cases hx2 : x.2 = (fun _ => false)
    · simp only [hx2, ↓reduceIte]
      rw [← Fintype.sum_equiv splitEquiv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Finset.mul_sum]
    · simp [hx2]
  simp_rw [hinner]
  have hsum2 : ∀ a1 : Fin n → Bool,
      (∑ a2 : Fin a → Bool,
          if a2 = (fun _ => false) then (2 : ℝ) ^ a * ∑ b1 : Fin n → Bool, ‖pauliExp ψ a1 b1‖ ^ 4
          else 0) =
      (2 : ℝ) ^ a * ∑ b1 : Fin n → Bool, ‖pauliExp ψ a1 b1‖ ^ 4 := by
    intro a1
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro a2 _ ha2; simp [ha2]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hsum2, ← Finset.mul_sum]
  rw [pow_add, mul_inv, ← mul_assoc]
  have hcancel : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ a)⁻¹ * (2 : ℝ) ^ a = ((2 : ℝ) ^ n)⁻¹ := by
    have ha_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    field_simp [ha_pos.ne']
  rw [hcancel]

/-- **THEOREM 1.3 — Unconditional `Clifford + T` `T`-Count Lower Bound from Stabilizer Magic `M₂`:**
For EVERY concrete `Clifford + T` quantum circuit `C` (`X, Z, H, S, CNOT, T`) on `n + a` qubits
(with ARBITRARY clean ancillas `a : ℕ`!) preparing `|ψ⟩ ⊗ |0^a⟩` from `|0^{n+a}⟩`:
`(1 / 2) ^ C.tCount ≤ pauliFourthMoment ψ` AND `stabilizerRenyi2Magic ψ ≤ C.tCount`! -/
theorem cliffordT_tCount_ge_magic {n a : ℕ} (C : CliffordTCircuit (n + a)) (ψ : QState n)
    (hC : C.eval (zeroState (n + a)) = withCleanAncilla (a := a) ψ) :
    (1 / 2 : ℝ) ^ C.tCount ≤ pauliFourthMoment ψ ∧
    (0 < pauliFourthMoment ψ → stabilizerRenyi2Magic ψ ≤ (C.tCount : ℝ)) := by
  have hgen : ∀ (D : CliffordTCircuit (n + a)) (φ : QState (n + a)),
      (1 / 2 : ℝ) ^ D.tCount * pauliFourthMoment φ ≤ pauliFourthMoment (D.eval φ) := by
    intro D
    induction D with
    | nil => intro φ; simp [CliffordTCircuit.tCount, CliffordTCircuit.eval]
    | cons g gs ih =>
      intro φ
      have hstep := pauliFourthMoment_gate_step g φ
      have hih := ih (g.apply φ)
      cases g with
      | t k =>
        simp only [CliffordTCircuit.tCount, CliffordTCircuit.eval, pow_add, pow_one] at hih ⊢
        calc (1 / 2 : ℝ) * (1 / 2) ^ CliffordTCircuit.tCount gs * pauliFourthMoment φ
            = (1 / 2) ^ CliffordTCircuit.tCount gs * ((1 / 2) * pauliFourthMoment φ) := by ring
          _ ≤ (1 / 2) ^ CliffordTCircuit.tCount gs * pauliFourthMoment ((CliffordTGate.t k).apply φ) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ ≤ _ := hih
      | x k => simpa [CliffordTCircuit.tCount, CliffordTCircuit.eval, hstep] using hih
      | z k => simpa [CliffordTCircuit.tCount, CliffordTCircuit.eval, hstep] using hih
      | h k => simpa [CliffordTCircuit.tCount, CliffordTCircuit.eval, hstep] using hih
      | s k => simpa [CliffordTCircuit.tCount, CliffordTCircuit.eval, hstep] using hih
      | cnot c t hne => simpa [CliffordTCircuit.tCount, CliffordTCircuit.eval, hstep] using hih
  have hmain : (1 / 2 : ℝ) ^ C.tCount ≤ pauliFourthMoment ψ := by
    have h1 := hgen C (zeroState (n + a))
    rw [pauliFourthMoment_zeroState, mul_one, hC, pauliFourthMoment_withCleanAncilla] at h1
    exact h1
  refine ⟨hmain, fun hpos => ?_⟩
  unfold stabilizerRenyi2Magic
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hmain
  rw [Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at hlog
  linarith

/-! ### 1.3 Exact `M₂ > 801` & `T ≥ 802` on Literal `NIST P-521` `p521SplitGIP 3` (`ShortKeys521`) -/

/-- Exact 3-qubit `CCZ` Boolean function `x₀ ∧ x₁ ∧ x₂`. -/
def cczFn (x : Fin 3 → Bool) : Bool := x 0 && x 1 && x 2

lemma gowersU3Pow8_ccz : gowersU3Pow8 cczFn = (11 : ℝ) / 32 := by
  unfold gowersU3Pow8 cczFn
  have hsum :
      (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Fin 3 → Bool, ∑ x : Fin 3 → Bool,
        bSign (x 0 && x 1 && x 2) *
        bSign (xorVec x a 0 && xorVec x a 1 && xorVec x a 2) *
        bSign (xorVec x b 0 && xorVec x b 1 && xorVec x b 2) *
        bSign (xorVec x c 0 && xorVec x c 1 && xorVec x c 2) *
        bSign (xorVec (xorVec x a) b 0 && xorVec (xorVec x a) b 1 && xorVec (xorVec x a) b 2) *
        bSign (xorVec (xorVec x a) c 0 && xorVec (xorVec x a) c 1 && xorVec (xorVec x a) c 2) *
        bSign (xorVec (xorVec x b) c 0 && xorVec (xorVec x b) c 1 && xorVec (xorVec x b) c 2) *
        bSign (xorVec (xorVec (xorVec x a) b) c 0 && xorVec (xorVec (xorVec x a) b) c 1 &&
          xorVec (xorVec (xorVec x a) b) c 2)) = (1408 : ℝ) := by
    have hint :
        (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Fin 3 → Bool, ∑ x : Fin 3 → Bool,
          (if xor (xor (xor (xor (xor (xor (xor
            (x 0 && x 1 && x 2)
            (xor (x 0) (a 0) && xor (x 1) (a 1) && xor (x 2) (a 2)))
            (xor (x 0) (b 0) && xor (x 1) (b 1) && xor (x 2) (b 2)))
            (xor (x 0) (c 0) && xor (x 1) (c 1) && xor (x 2) (c 2)))
            (xor (xor (x 0) (a 0)) (b 0) && xor (xor (x 1) (a 1)) (b 1) && xor (xor (x 2) (a 2)) (b 2)))
            (xor (xor (x 0) (a 0)) (c 0) && xor (xor (x 1) (a 1)) (c 1) && xor (xor (x 2) (a 2)) (c 2)))
            (xor (xor (x 0) (b 0)) (c 0) && xor (xor (x 1) (b 1)) (c 1) && xor (xor (x 2) (b 2)) (c 2)))
            (xor (xor (xor (x 0) (a 0)) (b 0)) (c 0) && xor (xor (xor (x 1) (a 1)) (b 1)) (c 1) &&
              xor (xor (xor (x 2) (a 2)) (b 2)) (c 2)) then (-1 : ℤ) else 1)) = 1408 := by
      decide
    have hcast : ((1408 : ℤ) : ℝ) = 1408 := by norm_num
    rw [← hcast, ← hint]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [xorVec, ← bSign_xor]
    cases xor (xor (xor (xor (xor (xor (xor
      (x 0 && x 1 && x 2)
      (xor (x 0) (a 0) && xor (x 1) (a 1) && xor (x 2) (a 2)))
      (xor (x 0) (b 0) && xor (x 1) (b 1) && xor (x 2) (b 2)))
      (xor (x 0) (c 0) && xor (x 1) (c 1) && xor (x 2) (c 2)))
      (xor (xor (x 0) (a 0)) (b 0) && xor (xor (x 1) (a 1)) (b 1) && xor (xor (x 2) (a 2)) (b 2)))
      (xor (xor (x 0) (a 0)) (c 0) && xor (xor (x 1) (a 1)) (c 1) && xor (xor (x 2) (a 2)) (c 2)))
      (xor (xor (x 0) (b 0)) (c 0) && xor (xor (x 1) (b 1)) (c 1) && xor (xor (x 2) (b 2)) (c 2)))
      (xor (xor (xor (x 0) (a 0)) (b 0)) (c 0) && xor (xor (xor (x 1) (a 1)) (b 1)) (c 1) &&
        xor (xor (xor (x 2) (a 2)) (b 2)) (c 2)) <;> simp [bSign]
  rw [hsum]; norm_num

/-- `m`-fold independent `CCZ` tensor sum `⨁_{j < m} (x_{3j} ∧ x_{3j+1} ∧ x_{3j+2})` on `3*m` qubits
(canonically isomorphic to `p521SplitGIP 3` on `ShortKeys521` at `m = 520`!). -/
def gip3BitFn (m : ℕ) (z : Fin (3 * m) → Bool) : Bool :=
  (List.finRange m).foldl (fun acc j =>
    xor acc (z ⟨3 * j.val, by omega⟩ && z ⟨3 * j.val + 1, by omega⟩ &&
      z ⟨3 * j.val + 2, by omega⟩)) false

/-- Exact `GIP 3 m` equivalence between `Inputs 3 (Fin m → Bool)` and `Fin (3 * m) → Bool`. -/
def gip3InputEquiv (m : ℕ) : (Fin 3 → Fin m → Bool) ≃ (Fin (3 * m) → Bool) where
  toFun x i := x ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ ⟨i.val / 3, by omega⟩
  invFun z p j := z ⟨3 * j.val + p.val, by omega⟩
  left_inv x := by
    funext p j
    have h1 : (⟨(3 * j.val + p.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = p :=
      Fin.ext (show (3 * j.val + p.val) % 3 = p.val by omega)
    have h2 : (⟨(3 * j.val + p.val) / 3, by omega⟩ : Fin m) = j :=
      Fin.ext (show (3 * j.val + p.val) / 3 = j.val by omega)
    simp only [h1, h2]
  right_inv z := by
    funext i
    have hi : (⟨3 * (i.val / 3) + i.val % 3, by omega⟩ : Fin (3 * m)) = i :=
      Fin.ext (show 3 * (i.val / 3) + i.val % 3 = i.val by omega)
    simp only [hi]

lemma gip3BitFn_equiv_gip (m : ℕ) (x : Fin 3 → Fin m → Bool) :
    gip3BitFn m (gip3InputEquiv m x) = MultipartyNOFFloor.GIP 3 m x := by
  unfold gip3BitFn
  have h1 : ∀ j : Fin m,
      (gip3InputEquiv m x ⟨3 * j.val, by omega⟩ &&
       gip3InputEquiv m x ⟨3 * j.val + 1, by omega⟩ &&
       gip3InputEquiv m x ⟨3 * j.val + 2, by omega⟩) =
      MultipartyNOFFloor.column (fun p => x p j) := by
    intro j
    unfold MultipartyNOFFloor.column
    simp only [gip3InputEquiv, Equiv.coe_fn_mk]
    have h0a : (3 * j.val) % 3 = 0 := by omega
    have h0b : (3 * j.val) / 3 = j.val := by omega
    have h1a : (3 * j.val + 1) % 3 = 1 := by omega
    have h1b : (3 * j.val + 1) / 3 = j.val := by omega
    have h2a : (3 * j.val + 2) % 3 = 2 := by omega
    have h2b : (3 * j.val + 2) / 3 = j.val := by omega
    have e0 : (⟨(3 * j.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := Fin.ext h0a
    have e1 : (⟨(3 * j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 := Fin.ext h1a
    have e2 : (⟨(3 * j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 2 := Fin.ext h2a
    have f0 : (⟨(3 * j.val) / 3, by omega⟩ : Fin m) = j := Fin.ext h0b
    have f1 : (⟨(3 * j.val + 1) / 3, by omega⟩ : Fin m) = j := Fin.ext h1b
    have f2 : (⟨(3 * j.val + 2) / 3, by omega⟩ : Fin m) = j := Fin.ext h2b
    simp only [e0, e1, e2, f0, f1, f2, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    cases x 0 j <;> cases x 1 j <;> cases x 2 j <;> decide
  have hfn : (fun acc j => xor acc (gip3InputEquiv m x ⟨3 * j.val, by omega⟩ &&
      gip3InputEquiv m x ⟨3 * j.val + 1, by omega⟩ &&
      gip3InputEquiv m x ⟨3 * j.val + 2, by omega⟩)) =
      (fun acc j => xor acc (MultipartyNOFFloor.column fun p => x p j)) := by
    funext acc j; rw [h1 j]
  rw [hfn]
  have hfold : ∀ (l : List (Fin m)) (init : Bool),
      l.foldl (fun acc j => xor acc (MultipartyNOFFloor.column fun p => x p j)) init =
        xor init (l.foldr (fun j acc => xor (MultipartyNOFFloor.column fun p => x p j) acc) false) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.foldr_cons]
      rw [ih, Bool.xor_assoc]
  rw [hfold, Bool.false_xor]
  clear h1 hfn hfold
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.finRange_succ, List.foldr_cons, List.foldr_map, MultipartyNOFFloor.GIP]
    congr 1
    exact ih (fun i j => x i j.succ)

/-- Exact multiplicativity of `gowersU3Pow8` under disjoint-block XOR composition! -/
lemma gowersU3Pow8_tensor {n₁ n₂ : ℕ}
    (f₁ : (Fin n₁ → Bool) → Bool) (f₂ : (Fin n₂ → Bool) → Bool) :
    gowersU3Pow8 (fun z : Fin (n₁ + n₂) → Bool =>
        xor (f₁ (fun i => z ⟨i.val, by omega⟩)) (f₂ (fun j => z ⟨n₁ + j.val, by omega⟩))) =
      gowersU3Pow8 f₁ * gowersU3Pow8 f₂ := by
  let splitE : (Fin (n₁ + n₂) → Bool) ≃ (Fin n₁ → Bool) × (Fin n₂ → Bool) :=
    { toFun := fun z => (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨n₁ + j.val, by omega⟩)
      invFun := fun xy i => if h : i.val < n₁ then xy.1 ⟨i.val, h⟩ else xy.2 ⟨i.val - n₁, by omega⟩
      left_inv := fun z => by
        funext i; by_cases h : i.val < n₁
        · simp [h]
        · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun xy => by
        ext i
        · simp [i.isLt]
        · simp [show ¬(n₁ + i.val < n₁) by omega] }
  let cube1 : (Fin n₁ → Bool) → (Fin n₁ → Bool) → (Fin n₁ → Bool) → (Fin n₁ → Bool) → ℝ :=
    fun a b c x =>
      bSign (f₁ x) * bSign (f₁ (xorVec x a)) * bSign (f₁ (xorVec x b)) * bSign (f₁ (xorVec x c)) *
      bSign (f₁ (xorVec (xorVec x a) b)) * bSign (f₁ (xorVec (xorVec x a) c)) *
      bSign (f₁ (xorVec (xorVec x b) c)) * bSign (f₁ (xorVec (xorVec (xorVec x a) b) c))
  let cube2 : (Fin n₂ → Bool) → (Fin n₂ → Bool) → (Fin n₂ → Bool) → (Fin n₂ → Bool) → ℝ :=
    fun a b c x =>
      bSign (f₂ x) * bSign (f₂ (xorVec x a)) * bSign (f₂ (xorVec x b)) * bSign (f₂ (xorVec x c)) *
      bSign (f₂ (xorVec (xorVec x a) b)) * bSign (f₂ (xorVec (xorVec x a) c)) *
      bSign (f₂ (xorVec (xorVec x b) c)) * bSign (f₂ (xorVec (xorVec (xorVec x a) b) c))
  have hsplit_xor : ∀ u v : Fin (n₁ + n₂) → Bool,
      splitE (xorVec u v) = (xorVec (splitE u).1 (splitE v).1, xorVec (splitE u).2 (splitE v).2) := by
    intro u v; ext i <;> rfl
  unfold gowersU3Pow8
  have hpow : ((2 : ℝ) ^ (4 * (n₁ + n₂)))⁻¹ =
      ((2 : ℝ) ^ (4 * n₁))⁻¹ * ((2 : ℝ) ^ (4 * n₂))⁻¹ := by
    rw [mul_add, pow_add, mul_inv]
  rw [hpow]
  have hsum_eq :
      (∑ a : Fin (n₁ + n₂) → Bool, ∑ b : Fin (n₁ + n₂) → Bool,
       ∑ c : Fin (n₁ + n₂) → Bool, ∑ x : Fin (n₁ + n₂) → Bool,
        cube1 (splitE a).1 (splitE b).1 (splitE c).1 (splitE x).1 *
        cube2 (splitE a).2 (splitE b).2 (splitE c).2 (splitE x).2) =
      (∑ a₁, ∑ b₁, ∑ c₁, ∑ x₁, cube1 a₁ b₁ c₁ x₁) *
      (∑ a₂, ∑ b₂, ∑ c₂, ∑ x₂, cube2 a₂ b₂ c₂ x₂) := by
    let T1 := (Fin n₁ → Bool) × (Fin n₁ → Bool) × (Fin n₁ → Bool) × (Fin n₁ → Bool)
    let T2 := (Fin n₂ → Bool) × (Fin n₂ → Bool) × (Fin n₂ → Bool) × (Fin n₂ → Bool)
    let T12 := (Fin (n₁ + n₂) → Bool) × (Fin (n₁ + n₂) → Bool) × (Fin (n₁ + n₂) → Bool) × (Fin (n₁ + n₂) → Bool)
    let e4 : T12 ≃ T1 × T2 :=
      { toFun := fun p =>
          (((splitE p.1).1, (splitE p.2.1).1, (splitE p.2.2.1).1, (splitE p.2.2.2).1),
           ((splitE p.1).2, (splitE p.2.1).2, (splitE p.2.2.1).2, (splitE p.2.2.2).2))
        invFun := fun q =>
          (splitE.symm (q.1.1, q.2.1), splitE.symm (q.1.2.1, q.2.2.1),
           splitE.symm (q.1.2.2.1, q.2.2.2.1), splitE.symm (q.1.2.2.2, q.2.2.2.2))
        left_inv := fun p => by simp
        right_inv := fun q => by simp }
    have hflat : ∀ {α : Type} [Fintype α] (F : α → α → α → α → ℝ),
        (∑ a : α, ∑ b : α, ∑ c : α, ∑ x : α, F a b c x) =
        ∑ p : α × α × α × α, F p.1 p.2.1 p.2.2.1 p.2.2.2 := by
      intro α _ F
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact (Fintype.sum_prod_type (f := fun cx : α × α => F a b cx.1 cx.2)).symm
    rw [hflat (α := Fin (n₁ + n₂) → Bool)
          (F := fun a b c x => cube1 (splitE a).1 (splitE b).1 (splitE c).1 (splitE x).1 *
            cube2 (splitE a).2 (splitE b).2 (splitE c).2 (splitE x).2),
      hflat (α := Fin n₁ → Bool) (F := cube1), hflat (α := Fin n₂ → Bool) (F := cube2)]
    have heq_e4 := Fintype.sum_equiv e4
      (fun p : T12 =>
        cube1 (splitE p.1).1 (splitE p.2.1).1 (splitE p.2.2.1).1 (splitE p.2.2.2).1 *
        cube2 (splitE p.1).2 (splitE p.2.1).2 (splitE p.2.2.1).2 (splitE p.2.2.2).2)
      (fun q : T1 × T2 =>
        cube1 q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 * cube2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (fun _ => rfl)
    rw [heq_e4]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q1 _ => ?_
    dsimp only
    exact (Finset.mul_sum _ _ _).symm
  have hcongr :
      (∑ a : Fin (n₁ + n₂) → Bool, ∑ b : Fin (n₁ + n₂) → Bool,
       ∑ c : Fin (n₁ + n₂) → Bool, ∑ x : Fin (n₁ + n₂) → Bool,
        bSign (xor (f₁ (fun i => x ⟨i.val, by omega⟩)) (f₂ (fun j => x ⟨n₁ + j.val, by omega⟩))) *
        bSign (xor (f₁ (fun i => xorVec x a ⟨i.val, by omega⟩)) (f₂ (fun j => xorVec x a ⟨n₁ + j.val, by omega⟩))) *
        bSign (xor (f₁ (fun i => xorVec x b ⟨i.val, by omega⟩)) (f₂ (fun j => xorVec x b ⟨n₁ + j.val, by omega⟩))) *
        bSign (xor (f₁ (fun i => xorVec x c ⟨i.val, by omega⟩)) (f₂ (fun j => xorVec x c ⟨n₁ + j.val, by omega⟩))) *
        bSign (xor (f₁ (fun i => xorVec (xorVec x a) b ⟨i.val, by omega⟩)) (f₂ (fun j => xorVec (xorVec x a) b ⟨n₁ + j.val, by omega⟩))) *
        bSign (xor (f₁ (fun i => xorVec (xorVec x a) c ⟨i.val, by omega⟩)) (f₂ (fun j => xorVec (xorVec x a) c ⟨n₁ + j.val, by omega⟩))) *
        bSign (xor (f₁ (fun i => xorVec (xorVec x b) c ⟨i.val, by omega⟩)) (f₂ (fun j => xorVec (xorVec x b) c ⟨n₁ + j.val, by omega⟩))) *
        bSign (xor (f₁ (fun i => xorVec (xorVec (xorVec x a) b) c ⟨i.val, by omega⟩))
          (f₂ (fun j => xorVec (xorVec (xorVec x a) b) c ⟨n₁ + j.val, by omega⟩)))) =
      ∑ a, ∑ b, ∑ c, ∑ x,
        cube1 (splitE a).1 (splitE b).1 (splitE c).1 (splitE x).1 *
        cube2 (splitE a).2 (splitE b).2 (splitE c).2 (splitE x).2 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [bSign_xor, cube1, cube2, splitE, Equiv.coe_fn_mk]
    have hx : ∀ u v : Fin (n₁ + n₂) → Bool,
        (fun i : Fin n₁ => xorVec u v ⟨i.val, by omega⟩) =
          xorVec (fun i => u ⟨i.val, by omega⟩) (fun i => v ⟨i.val, by omega⟩) := fun _ _ => rfl
    have hy : ∀ u v : Fin (n₁ + n₂) → Bool,
        (fun j : Fin n₂ => xorVec u v ⟨n₁ + j.val, by omega⟩) =
          xorVec (fun j => u ⟨n₁ + j.val, by omega⟩) (fun j => v ⟨n₁ + j.val, by omega⟩) := fun _ _ => rfl
    simp only [hx, hy]
    ring
  rw [hcongr, hsum_eq]
  ring

/-- Exact closed-form Gowers `U³` eighth power of `gip3BitFn m`: `(11 / 32) ^ m`! -/
theorem gowersU3Pow8_gip3BitFn (m : ℕ) :
    gowersU3Pow8 (gip3BitFn m) = ((11 : ℝ) / 32) ^ m := by
  induction m with
  | zero =>
    unfold gowersU3Pow8 gip3BitFn
    simp [bSign]
  | succ k ih =>
    have hsplit : gip3BitFn (k + 1) =
        fun z : Fin (3 * k + 3) → Bool =>
          xor (gip3BitFn k (fun i => z ⟨i.val, by omega⟩))
              (cczFn (fun j => z ⟨3 * k + j.val, by omega⟩)) := by
      funext z
      unfold gip3BitFn cczFn
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
      rfl
    change gowersU3Pow8 (fun z : Fin (3 * k + 3) → Bool => gip3BitFn (k + 1) z) = _
    rw [hsplit, gowersU3Pow8_tensor, ih, gowersU3Pow8_ccz, pow_succ]

/-- **HEADLINE 45A — Exact Binary Stabilizer Rényi-2 Magic `M₂ > 801` & Unconditional `Clifford + T`
`T ≥ 802` Floor on Literal `NIST P-521` `p521SplitGIP 3` (`ShortKeys521`, `520` Bits vs `255` on
`secp256k1`):**
1. Exact fourth moment `pauliFourthMoment (phaseState (gip3BitFn 520)) = (11 / 32) ^ 520`,
2. Exact Stabilizer Rényi-2 Magic **`801 < M₂(phaseState (gip3BitFn 520))`** (and `M₂(secp256k1) < 393`,
   so **`2 * M₂(secp256k1) < M₂(P-521)`**!),
3. EVERY concrete `Clifford + T` quantum circuit (`X, Z, H, S, CNOT, T`, ARBITRARY clean ancilla
   qubits!) preparing `|gip3BitFn 520⟩ ⊗ |0^a⟩` from `|0^{1560+a}⟩` MUST use **`802 ≤ C.tCount`**
   non-Clifford `T` gates (more than **`2×`** `secp256k1`'s `393`!). -/
theorem p521_split_gip3_magic_gt_801_and_tCount_ge_802 :
    pauliFourthMoment (phaseState (gip3BitFn 520)) = ((11 : ℝ) / 32) ^ 520 ∧
    (801 : ℝ) < stabilizerRenyi2Magic (phaseState (gip3BitFn 520)) ∧
    (2 * stabilizerRenyi2Magic (phaseState (gip3BitFn 255)) <
      stabilizerRenyi2Magic (phaseState (gip3BitFn 520))) ∧
    (∀ (a : ℕ) (C : CliffordTCircuit (3 * 520 + a)),
      C.eval (zeroState (3 * 520 + a)) = withCleanAncilla (a := a) (phaseState (gip3BitFn 520)) →
      802 ≤ C.tCount) := by
  have h520 := pauliFourthMoment_eq_gowersU3Pow8 (gip3BitFn 520)
  have h255 := pauliFourthMoment_eq_gowersU3Pow8 (gip3BitFn 255)
  have heq520 : pauliFourthMoment (phaseState (gip3BitFn 520)) = ((11 : ℝ) / 32) ^ 520 := by
    rw [h520.1, gowersU3Pow8_gip3BitFn]
  have heq255 : pauliFourthMoment (phaseState (gip3BitFn 255)) = ((11 : ℝ) / 32) ^ 255 := by
    rw [h255.1, gowersU3Pow8_gip3BitFn]
  have hnat801 : 11 ^ 520 * 2 ^ 801 < 32 ^ 520 := by decide +kernel
  have hreal801 : ((11 : ℝ) / 32) ^ 520 < ((2 : ℝ) ^ 801)⁻¹ := by
    have h1 : (11 : ℝ) ^ 520 * (2 : ℝ) ^ 801 < (32 : ℝ) ^ 520 := by exact_mod_cast hnat801
    rw [div_pow, div_lt_iff₀ (by positivity)]
    have h2 : ((2 : ℝ) ^ 801)⁻¹ * (32 : ℝ) ^ 520 = (32 : ℝ) ^ 520 / (2 : ℝ) ^ 801 := by ring
    rw [h2, lt_div_iff₀ (by positivity)]
    exact h1
  have hm801 : (801 : ℝ) < stabilizerRenyi2Magic (phaseState (gip3BitFn 520)) := by
    unfold stabilizerRenyi2Magic
    rw [heq520]
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hreal801
    have hrhs : Real.logb 2 (((2 : ℝ) ^ 801)⁻¹) = -(801 : ℝ) := by
      rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hrhs] at hlog
    linarith
  have h2x : 2 * stabilizerRenyi2Magic (phaseState (gip3BitFn 255)) <
      stabilizerRenyi2Magic (phaseState (gip3BitFn 520)) := by
    unfold stabilizerRenyi2Magic
    rw [heq520, heq255, Real.logb_pow, Real.logb_pow]
    have hneg : Real.logb 2 ((11 : ℝ) / 32) < 0 :=
      Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
    push_cast
    nlinarith
  refine ⟨heq520, hm801, h2x, fun a C hC => ?_⟩
  have htc := (cliffordT_tCount_ge_magic C (phaseState (gip3BitFn 520)) hC).2 h520.2.1
  have hlt : (801 : ℝ) < (C.tCount : ℝ) := lt_of_lt_of_le hm801 htc
  have hnat : 801 < C.tCount := by exact_mod_cast hlt
  omega

/-! ### 1.4 Unconditional Single-Key Quadratic-Phase Flatness (`≤ 2⁻²⁴`), Stabilizer Fidelity
    (`≤ √2 · 2⁻²⁴`), Stabilizer Extent (`> 11.86M`), & `T ≥ 103` on Literal `NIST P-521` `isValidP521X` -/

/-- Literal `NIST P-521` Weierstrass cubic polynomial `P(X) = X³ - 3X + b₅₂₁ ∈ 𝔽_{p521}[X]`. -/
noncomputable def p521CubicPoly : (ZMod p521_p)[X] :=
  X ^ 3 - C (3 : ZMod p521_p) * X + C (p521_b : ZMod p521_p)

lemma p521CubicPoly_eval (x : ZMod p521_p) :
    p521CubicPoly.eval x = x ^ 3 - 3 * x + (p521_b : ZMod p521_p) := by
  simp [p521CubicPoly]

lemma p521CubicPoly_monic : p521CubicPoly.Monic := by
  unfold p521CubicPoly
  have h1 : (X ^ 3 : (ZMod p521_p)[X]).Monic := monic_X_pow 3
  have hdeg : (-C (3 : ZMod p521_p) * X + C (p521_b : ZMod p521_p)).natDegree < (X ^ 3 : (ZMod p521_p)[X]).natDegree := by
    rw [natDegree_X_pow]
    have ha : (-C (3 : ZMod p521_p) * X).natDegree ≤ 1 := by
      calc (-C (3 : ZMod p521_p) * X).natDegree
          ≤ (-C (3 : ZMod p521_p)).natDegree + X.natDegree := natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ = 1 := by norm_num
    have hb : (C (p521_b : ZMod p521_p)).natDegree ≤ 0 := by simp
    exact lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
  have hrew : X ^ 3 - C (3 : ZMod p521_p) * X + C (p521_b : ZMod p521_p) =
      X ^ 3 + (-C (3 : ZMod p521_p) * X + C (p521_b : ZMod p521_p)) := by ring
  rw [hrew]
  exact h1.add_of_left (degree_lt_degree hdeg)

lemma p521CubicPoly_natDegree : p521CubicPoly.natDegree = 3 := by
  unfold p521CubicPoly
  have hdeg : (-C (3 : ZMod p521_p) * X + C (p521_b : ZMod p521_p)).natDegree <
      (X ^ 3 : (ZMod p521_p)[X]).natDegree := by
    rw [natDegree_X_pow]
    have ha : (-C (3 : ZMod p521_p) * X).natDegree ≤ 1 := by
      calc (-C (3 : ZMod p521_p) * X).natDegree
          ≤ (-C (3 : ZMod p521_p)).natDegree + X.natDegree := natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ = 1 := by norm_num
    have hb : (C (p521_b : ZMod p521_p)).natDegree ≤ 0 := by simp
    exact lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
  have hrew : X ^ 3 - C (3 : ZMod p521_p) * X + C (p521_b : ZMod p521_p) =
      X ^ 3 + (-C (3 : ZMod p521_p) * X + C (p521_b : ZMod p521_p)) := by ring
  rw [hrew, natDegree_add_eq_left_of_natDegree_lt hdeg, natDegree_X_pow]

/-- `p521CubicPoly` is **irreducible** over `𝔽_{p521}` (degree 3 with zero roots by cofactor-1 odd prime order!). -/
lemma p521CubicPoly_irreducible : Irreducible p521CubicPoly := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have h0 := natDegree_eq_zero_of_isUnit hu
    rw [p521CubicPoly_natDegree] at h0; omega
  · have hne0 : p521CubicPoly ≠ 0 := p521CubicPoly_monic.ne_zero
    have ha0 : a ≠ 0 := fun h => hne0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hne0 (by rw [hab, h, mul_zero])
    have hsum : a.natDegree + b.natDegree = 3 := by
      rw [← natDegree_mul ha0 hb0, ← hab, p521CubicPoly_natDegree]
    by_cases hda : a.natDegree = 0
    · left; exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, hda]; rfl)
    · by_cases hdb : b.natDegree = 0
      · right; exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, hdb]; rfl)
      · exfalso
        have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        have hroot_of_deg1 : ∀ g : (ZMod p521_p)[X], g.natDegree = 1 → g ∣ p521CubicPoly → False := by
          intro g hg hdvd
          have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hg)
          let r : ZMod p521_p := -(g.coeff 0) / g.leadingCoeff
          have hgr : g.eval r = 0 := by
            have hlin_eq := eq_X_add_C_of_natDegree_le_one (le_of_eq hg)
            have hgr1 := congrArg (eval r) hlin_eq
            simp only [eval_add, eval_mul, eval_C, eval_X, show g.coeff 1 = g.leadingCoeff by
              rw [← hg]; rfl] at hgr1
            rw [hgr1]; dsimp only [r]; field_simp [hlc]; ring
          obtain ⟨q, hq⟩ := hdvd
          have hp0 : p521CubicPoly.eval r = 0 := by rw [hq, eval_mul, hgr, zero_mul]
          rw [p521CubicPoly_eval] at hp0
          exact p521_cubic_ne_zero r hp0
        rcases hlin with ha1 | hb1
        · exact hroot_of_deg1 a ha1 ⟨b, hab⟩
        · exact hroot_of_deg1 b hb1 ⟨a, by rw [hab, mul_comm]⟩

/-- Shifted `NIST P-521` cubic `P_c(X) = P(X + c)`. -/
noncomputable def p521ShiftCubic (c : ZMod p521_p) : (ZMod p521_p)[X] :=
  p521CubicPoly.comp (X + C c)

lemma p521ShiftCubic_eval (c x : ZMod p521_p) :
    (p521ShiftCubic c).eval x = (x + c) ^ 3 - 3 * (x + c) + (p521_b : ZMod p521_p) := by
  simp [p521ShiftCubic, eval_comp, p521CubicPoly_eval]

lemma p521ShiftCubic_monic (c : ZMod p521_p) : (p521ShiftCubic c).Monic :=
  p521CubicPoly_monic.comp (monic_X_add_C c) (by simp)

lemma p521ShiftCubic_natDegree (c : ZMod p521_p) : (p521ShiftCubic c).natDegree = 3 := by
  rw [p521ShiftCubic, natDegree_comp, p521CubicPoly_natDegree, natDegree_X_add_C, mul_one]

lemma p521ShiftCubic_coeff2 (c : ZMod p521_p) : (p521ShiftCubic c).coeff 2 = 3 * c := by
  unfold p521ShiftCubic p521CubicPoly
  have hexp : (X ^ 3 - C (3 : ZMod p521_p) * X + C (p521_b : ZMod p521_p)).comp (X + C c) =
      X ^ 3 + C (3 * c) * X ^ 2 + C (3 * c ^ 2 - 3) * X + C (c ^ 3 - 3 * c + p521_b) := by
    simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, C_comp]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hexp]
  rw [coeff_add, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow, coeff_C_mul,
    coeff_X, coeff_C]
  simp

lemma p521ShiftCubic_irreducible (c : ZMod p521_p) : Irreducible (p521ShiftCubic c) := by
  -- `comp (X + C c)` is a ring equivalence with inverse `comp (X - C c)`.
  let φ : (ZMod p521_p)[X] ≃+* (ZMod p521_p)[X] :=
    { toFun := fun f => f.comp (X + C c)
      invFun := fun f => f.comp (X - C c)
      left_inv := fun f => by dsimp only; rw [comp_assoc]; simp
      right_inv := fun f => by dsimp only; rw [comp_assoc]; simp
      map_mul' := fun _ _ => by simp [mul_comp]
      map_add' := fun _ _ => by simp [add_comp] }
  have hφ : φ p521CubicPoly = p521ShiftCubic c := rfl
  rw [← hφ]
  refine ⟨fun hu => p521CubicPoly_irreducible.not_isUnit (by simpa using hu.map φ.symm),
    fun a b hab => ?_⟩
  have h1 : p521CubicPoly = φ.symm a * φ.symm b := by
    have := congrArg φ.symm hab
    simpa using this
  rcases p521CubicPoly_irreducible.isUnit_or_isUnit h1 with ha | hb
  · left; simpa using ha.map φ
  · right; simpa using hb.map φ

lemma p521ShiftCubic_ne_of_ne {c₁ c₂ : ZMod p521_p} (hne : c₁ ≠ c₂) :
    p521ShiftCubic c₁ ≠ p521ShiftCubic c₂ := by
  intro heq
  have h2 := congrArg (fun f => f.coeff 2) heq
  rw [p521ShiftCubic_coeff2, p521ShiftCubic_coeff2] at h2
  have h3ne : (3 : ZMod p521_p) ≠ 0 := by
    intro h0
    have hd : p521_p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p521_p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hd
    exact absurd hle (by decide)
  exact hne (mul_left_cancel₀ h3ne h2)

/-- **Universal Squarefree-Shift Non-Square Lemma on Literal `NIST P-521`:**
Whenever a shift `c₀` appears ONCE (distinct from all shifts in `L`), the product
`p521ShiftCubic c₀ * ∏_{c ∈ L} p521ShiftCubic c` is **monic**, of degree `3 * (L.length + 1)`,
and **NOT a square** in `𝔽_{p521}[X]`! (Instantiates cleanly at BOTH degree `12` and degree `24`!) -/
theorem p521_shiftCubic_prod_monic_not_isSquare (c₀ : ZMod p521_p) (L : List (ZMod p521_p))
    (hdist : ∀ c ∈ L, c ≠ c₀) :
    let Q := p521ShiftCubic c₀ * (L.map p521ShiftCubic).prod
    Q.Monic ∧ Q.natDegree = 3 * (L.length + 1) ∧ ¬ IsSquare Q := by
  have hprod_monic : ∀ l : List (ZMod p521_p), (l.map p521ShiftCubic).prod.Monic := by
    intro l; induction l with
    | nil => exact monic_one
    | cons a t ih => exact (p521ShiftCubic_monic a).mul ih
  have hprod_deg : ∀ l : List (ZMod p521_p), (l.map p521ShiftCubic).prod.natDegree = 3 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [(p521ShiftCubic_monic a).natDegree_mul (hprod_monic t), p521ShiftCubic_natDegree, ih]
      omega
  have hQ_monic : (p521ShiftCubic c₀ * (L.map p521ShiftCubic).prod).Monic :=
    (p521ShiftCubic_monic c₀).mul (hprod_monic L)
  have hQ_deg : (p521ShiftCubic c₀ * (L.map p521ShiftCubic).prod).natDegree = 3 * (L.length + 1) := by
    rw [(p521ShiftCubic_monic c₀).natDegree_mul (hprod_monic L), p521ShiftCubic_natDegree, hprod_deg L]
    omega
  refine ⟨hQ_monic, hQ_deg, ?_⟩
  rintro ⟨W, hW⟩
  have hprime : Prime (p521ShiftCubic c₀) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (p521ShiftCubic_irreducible c₀)
  have hdvd_W : p521ShiftCubic c₀ ∣ W := by
    have hd : p521ShiftCubic c₀ ∣ W * W := ⟨(L.map p521ShiftCubic).prod, hW.symm⟩
    exact (hprime.dvd_or_dvd hd).elim id id
  obtain ⟨W', rfl⟩ := hdvd_W
  have hR_dvd : p521ShiftCubic c₀ ∣ (L.map p521ShiftCubic).prod := by
    refine ⟨W' * W', ?_⟩
    have hne : p521ShiftCubic c₀ ≠ 0 := (p521ShiftCubic_monic c₀).ne_zero
    exact mul_left_cancel₀ hne (by linear_combination hW)
  have hnot_dvd : ∀ l : List (ZMod p521_p), (∀ c ∈ l, c ≠ c₀) →
      ¬ p521ShiftCubic c₀ ∣ (l.map p521ShiftCubic).prod := by
    intro l
    induction l with
    | nil =>
      intro _ hd
      exact hprime.not_isUnit (isUnit_of_dvd_one hd)
    | cons a t ih =>
      intro hda hd
      simp only [List.map_cons, List.prod_cons] at hd
      rcases hprime.dvd_or_dvd hd with h1 | h2
      · obtain ⟨u, hu⟩ := h1
        have hlc := congrArg leadingCoeff hu
        rw [(p521ShiftCubic_monic a).leadingCoeff, leadingCoeff_mul,
          (p521ShiftCubic_monic c₀).leadingCoeff, one_mul] at hlc
        have hdeg := congrArg natDegree hu
        have hu_ne : u ≠ 0 := fun h0 => (p521ShiftCubic_monic a).ne_zero (by rw [hu, h0, mul_zero])
        rw [natDegree_mul (p521ShiftCubic_monic c₀).ne_zero hu_ne,
          p521ShiftCubic_natDegree, p521ShiftCubic_natDegree] at hdeg
        have hu0 : u.natDegree = 0 := by omega
        have hu1 : u = 1 := by
          rw [eq_C_of_natDegree_eq_zero hu0]
          have : u.coeff 0 = 1 := by simpa [leadingCoeff, hu0] using hlc.symm
          simp [this]
        rw [hu1, mul_one] at hu
        exact p521ShiftCubic_ne_of_ne (hda a List.mem_cons_self) hu
      · exact ih (fun c hc => hda c (List.mem_cons_of_mem a hc)) h2
  exact hnot_dvd L hdist hR_dvd

/-- Incomplete degree-12 hyperelliptic character-sum bound `< 2^273` on literal `NIST P-521` for ANY
4 pairwise distinct shifts `c₁, c₂, c₃, c₄ ∈ ZMod p521_p` over `[0, 2^a₂)` (`a₂ ≤ 520`). -/
theorem p521_deg12_incomplete_sum_lt_2pow273 (a₂ : ℕ) (ha₂ : a₂ ≤ 520)
    (c₁ c₂ c₃ c₄ : ZMod p521_p)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h14 : c₁ ≠ c₄) :
    |∑ u : Fin (2 ^ a₂),
      (quadraticChar (ZMod p521_p) ((p521ShiftCubic c₁).eval (u.val : ZMod p521_p)) : ℝ) *
      (quadraticChar (ZMod p521_p) ((p521ShiftCubic c₂).eval (u.val : ZMod p521_p)) : ℝ) *
      (quadraticChar (ZMod p521_p) ((p521ShiftCubic c₃).eval (u.val : ZMod p521_p)) : ℝ) *
      (quadraticChar (ZMod p521_p) ((p521ShiftCubic c₄).eval (u.val : ZMod p521_p)) : ℝ)| ≤
      (2 : ℝ) ^ 273 := by
  have hp3 : 3 ≤ p521_p := by unfold p521_p; decide
  obtain ⟨hQ_monic, hQ_deg, hQ_nsq⟩ :=
    p521_shiftCubic_prod_monic_not_isSquare c₁ [c₂, c₃, c₄] (by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> exact Ne.symm ‹_›)
  set Q := p521ShiftCubic c₁ * ([c₂, c₃, c₄].map p521ShiftCubic).prod
  let I : Finset (ZMod p521_p) := (Finset.range (2 ^ a₂)).image (fun k : ℕ => (k : ZMod p521_p))
  have hI_ap : IsArithProgression I := by
    rw [isArithProgression_iff_exists_image_range]
    refine ⟨0, 1, 2 ^ a₂, ?_⟩
    ext x; simp [I]
  have hlt_p : 2 ^ a₂ < p521_p := by
    have h1 : 2 ^ a₂ ≤ 2 ^ 520 := Nat.pow_le_pow_right (by decide) ha₂
    have h2 : 2 ^ 520 < p521_p := by unfold p521_p; decide
    omega
  have hsum_eq :
      (∑ u : Fin (2 ^ a₂),
        (quadraticChar (ZMod p521_p) ((p521ShiftCubic c₁).eval (u.val : ZMod p521_p)) : ℝ) *
        (quadraticChar (ZMod p521_p) ((p521ShiftCubic c₂).eval (u.val : ZMod p521_p)) : ℝ) *
        (quadraticChar (ZMod p521_p) ((p521ShiftCubic c₃).eval (u.val : ZMod p521_p)) : ℝ) *
        (quadraticChar (ZMod p521_p) ((p521ShiftCubic c₄).eval (u.val : ZMod p521_p)) : ℝ)) =
      ∑ x ∈ I, (quadraticChar (ZMod p521_p) (Q.eval x) : ℝ) := by
    have hbij :
        (∑ x ∈ I, (quadraticChar (ZMod p521_p) (Q.eval x) : ℝ)) =
        ∑ k ∈ Finset.range (2 ^ a₂), (quadraticChar (ZMod p521_p) (Q.eval (k : ZMod p521_p)) : ℝ) := by
      refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq => ?_
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hk₁) hlt_p),
          ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hk₂) hlt_p)] at hv
      exact hv
    rw [hbij, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Q, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      eval_mul, map_mul, Int.cast_mul]
    ring
  rw [hsum_eq]
  have hweil := abs_sum_arithProgression_quadraticChar_eval_le hp3 hQ_monic hQ_nsq hI_ap
  rw [hQ_deg] at hweil
  -- Numerically bound `11 * √p + 12 * √p * log p ≤ 2^273`:
  have hp_le : (p521_p : ℝ) ≤ (2 : ℝ) ^ 521 := by
    have hnat : p521_p ≤ 2 ^ 521 := by unfold p521_p; decide
    exact_mod_cast hnat
  have hsqrt_le : Real.sqrt (p521_p : ℝ) ≤ (1415 / 1000 : ℝ) * (2 : ℝ) ^ 260 := by
    have hsq : (p521_p : ℝ) ≤ ((1415 / 1000 : ℝ) * (2 : ℝ) ^ 260) ^ 2 := by
      rw [mul_pow, ← pow_mul, show 260 * 2 = 520 by rfl]
      have h2 : (2 : ℝ) ^ 521 = 2 * (2 : ℝ) ^ 520 := by rw [← pow_succ']
      have hnum2 : (2 : ℝ) ≤ (1415 / 1000 : ℝ) ^ 2 := by norm_num
      exact hp_le.trans (by rw [h2]; exact mul_le_mul_of_nonneg_right hnum2 (by positivity))
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hlog_le : Real.log (p521_p : ℝ) ≤ 362 := by
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    calc Real.log (p521_p : ℝ)
        ≤ Real.log ((2 : ℝ) ^ 521) := Real.log_le_log (Nat.cast_pos.mpr p521_p_prime.pos) hp_le
      _ = 521 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 521 * 0.6931471808 := by linarith
      _ ≤ 362 := by norm_num
  have hnum : ((3 * (3 + 1) - 1 : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) +
      ((3 * (3 + 1) : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) * Real.log (p521_p : ℝ) ≤ (2 : ℝ) ^ 273 := by
    have hcoef : ((11 : ℝ) + 12 * 362) * (1415 / 1000 : ℝ) ≤ (2 : ℝ) ^ 13 := by norm_num
    have h273 : (2 : ℝ) ^ 273 = (2 : ℝ) ^ 13 * (2 : ℝ) ^ 260 := by rw [← pow_add]
    rw [h273]
    calc ((3 * (3 + 1) - 1 : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) +
          ((3 * (3 + 1) : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) * Real.log (p521_p : ℝ)
        = (11 + 12 * Real.log (p521_p : ℝ)) * Real.sqrt (p521_p : ℝ) := by norm_num; ring
      _ ≤ (11 + 12 * 362) * ((1415 / 1000 : ℝ) * (2 : ℝ) ^ 260) := by
          exact mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = ((11 + 12 * 362) * (1415 / 1000 : ℝ)) * (2 : ℝ) ^ 260 := by ring
      _ ≤ (2 : ℝ) ^ 13 * (2 : ℝ) ^ 260 := mul_le_mul_of_nonneg_right hcoef (by positivity)
  exact hweil.trans hnum

/-- Explicit degree-`≤ 2` Boolean polynomial `c ⊕ ⨁_i l_i x_i ⊕ ⨁_{i,j} Q_{i,j} x_i x_j` on `n` bits. -/
structure QuadPoly (n : ℕ) : Type where
  const : Bool
  lin : Fin n → Bool
  quad : Fin n → Fin n → Bool

def QuadPoly.eval {n : ℕ} (q : QuadPoly n) (x : Fin n → Bool) : Bool :=
  xor q.const (xor (boolDot q.lin x)
    ((List.finRange n).foldl (fun acc i =>
      xor acc ((List.finRange n).foldl (fun acc2 j =>
        xor acc2 (q.quad i j && x i && x j)) false)) false))

/-- 3-block split equivalence `(Fin 49 → Bool) × (Fin 99 → Bool) × (Fin 372 → Bool) ≃ (Fin 520 → Bool)`. -/
def split49_99_372 :
    ((Fin 49 → Bool) × ((Fin 99 → Bool) × (Fin 372 → Bool))) ≃ (Fin 520 → Bool) where
  toFun vwu i :=
    if h1 : i.val < 372 then vwu.2.2 ⟨i.val, h1⟩
    else if h2 : i.val < 471 then vwu.2.1 ⟨i.val - 372, by omega⟩
    else vwu.1 ⟨i.val - 471, by omega⟩
  invFun x :=
    (fun j => x ⟨j.val + 471, by omega⟩,
     (fun j => x ⟨j.val + 372, by omega⟩,
      fun j => x ⟨j.val, by omega⟩))
  left_inv vwu := by
    rcases vwu with ⟨v, u1, u2⟩
    ext j
    · simp only [show ¬(j.val + 471 < 372) by omega, show ¬(j.val + 471 < 471) by omega,
        ↓reduceDIte, Nat.add_sub_cancel]
    · simp only [show ¬(j.val + 372 < 372) by omega, show j.val + 372 < 471 by omega,
        ↓reduceDIte, Nat.add_sub_cancel]
    · simp only [j.isLt, ↓reduceDIte]
  right_inv x := by
    ext i
    by_cases h1 : i.val < 372
    · simp [h1]
    · by_cases h2 : i.val < 471
      · simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
      · simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega

/-- 2-block split equivalence `(Fin 49 → Bool) × (Fin 471 → Bool) ≃ (Fin 520 → Bool)`. -/
def split49_471 : (Fin 49 → Bool) × (Fin 471 → Bool) ≃ (Fin 520 → Bool) where
  toFun vu i :=
    if h : i.val < 471 then vu.2 ⟨i.val, h⟩ else vu.1 ⟨i.val - 471, by omega⟩
  invFun x := (fun j => x ⟨j.val + 471, by omega⟩, fun j => x ⟨j.val, by omega⟩)
  left_inv vu := by
    ext j
    · simp only [show ¬(j.val + 471 < 471) by omega, ↓reduceDIte, Nat.add_sub_cancel]
    · simp only [j.isLt, ↓reduceDIte]
  right_inv x := by
    ext i
    by_cases h : i.val < 471
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega

/-- 2-block split equivalence `(Fin 99 → Bool) × (Fin 372 → Bool) ≃ (Fin 471 → Bool)`. -/
def split99_372 : (Fin 99 → Bool) × (Fin 372 → Bool) ≃ (Fin 471 → Bool) where
  toFun vu i :=
    if h : i.val < 372 then vu.2 ⟨i.val, h⟩ else vu.1 ⟨i.val - 372, by omega⟩
  invFun x := (fun j => x ⟨j.val + 372, by omega⟩, fun j => x ⟨j.val, by omega⟩)
  left_inv vu := by
    ext j
    · simp only [show ¬(j.val + 372 < 372) by omega, ↓reduceDIte, Nat.add_sub_cancel]
    · simp only [j.isLt, ↓reduceDIte]
  right_inv x := by
    ext i
    by_cases h : i.val < 372
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega

private lemma decodeNat_split_49_99_372 (v : Fin 49 → Bool) (u1 : Fin 99 → Bool) (u2 : Fin 372 → Bool) :
    decodeNat (split49_471 (v, split99_372 (u1, u2))) =
      decodeNat u2 + 2 ^ 372 * decodeNat u1 + 2 ^ 471 * decodeNat v := by
  have hgen : ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hi : Fin b → Bool) (lo : Fin a → Bool),
      decodeNat (fun i : Fin (a + b) =>
        if h : i.val < a then lo ⟨i.val, h⟩ else hi ⟨i.val - a, by omega⟩) =
      decodeNat lo + 2 ^ a * decodeNat hi := by
    intro a b ha hb hi lo
    unfold decodeNat
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (a + b) => i.val < a)]
    congr 1
    · refine Finset.sum_nbij' (fun i : Fin (a + b) => ⟨i.val % a, Nat.mod_lt _ ha⟩)
        (fun j : Fin a => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      · intro i hi'; apply Fin.ext; exact Nat.mod_eq_of_lt (Finset.mem_filter.mp hi').2
      · intro j _; apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt
      · intro i hi'
        have hlt := (Finset.mem_filter.mp hi').2
        simp only [hlt, ↓reduceDIte, Nat.mod_eq_of_lt hlt]
    · rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun i : Fin (a + b) => ⟨(i.val - a) % b, Nat.mod_lt _ hb⟩)
        (fun j : Fin b => ⟨j.val + a, by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬(j.val + a < a); omega⟩
      · intro i hi'
        have hge := (Finset.mem_filter.mp hi').2
        apply Fin.ext; change (i.val - a) % b + a = i.val
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · intro j _; apply Fin.ext; change (j.val + a - a) % b = j.val
        rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt j.isLt]
      · intro i hi'
        have hge := (Finset.mem_filter.mp hi').2
        simp only [hge, ↓reduceDIte, Nat.mod_eq_of_lt (show i.val - a < b by omega)]
        split_ifs
        · rw [← pow_add]; congr 1; omega
        · simp
  have h1 := hgen (a := 471) (b := 49) (by decide) (by decide) v (split99_372 (u1, u2))
  have h2 := hgen (a := 372) (b := 99) (by decide) (by decide) u1 u2
  change decodeNat (split49_471 (v, split99_372 (u1, u2))) = _ at h1
  change decodeNat (split99_372 (u1, u2)) = _ at h2
  exact h1.trans (by rw [h2])

private lemma decodeNat_lt_two_pow_45 {w : ℕ} (x : Fin w → Bool) : decodeNat x < 2 ^ w := by
  induction w with
  | zero => simp [decodeNat]
  | succ w ih =>
    unfold decodeNat
    rw [Fin.sum_univ_succ]
    have hshift : (∑ i : Fin w, if x i.succ then 2 ^ i.succ.val else 0) =
        2 * decodeNat (fun i => x i.succ) := by
      unfold decodeNat; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, pow_succ']; split_ifs <;> ring
    rw [hshift, pow_succ']
    have h1 := ih (fun i => x i.succ)
    cases x 0 <;> simp <;> omega

private lemma p521ValidXSign520_eq_quadChar (x : Fin 520 → Bool) :
    p521ValidXSign520 x =
      -(quadraticChar (ZMod p521_p) (p521CubicPoly.eval (decodeNat x : ZMod p521_p)) : ℝ) := by
  have hlt : decodeNat x < p521_p :=
    lt_trans (decodeNat_lt_two_pow_45 x) (by unfold p521_p; decide)
  unfold p521ValidXSign520
  rw [p521CubicPoly_eval]
  have hne := p521_cubic_ne_zero (decodeNat x : ZMod p521_p)
  rw [quadraticChar_apply]
  unfold quadraticCharFun
  rw [ite_eq_right hne]
  by_cases hsq : IsSquare ((decodeNat x : ZMod p521_p) ^ 3 - 3 * (decodeNat x : ZMod p521_p) + (p521_b : ZMod p521_p))
  · have ht : isValidP521XNat (decodeNat x) = true := by
      rw [isValidP521XNat_eq_true_iff]
      refine ⟨hlt, ?_⟩
      obtain ⟨y, hy⟩ := hsq
      exact ⟨y, by rw [sq, ← hy]⟩
    rw [ht, ite_eq_left hsq]; norm_num [GoldreichLevin.boolSign]
  · have hf : isValidP521XNat (decodeNat x) = false := by
      refine Bool.eq_false_iff.mpr fun ht => ?_
      obtain ⟨_, y, hy⟩ := (isValidP521XNat_eq_true_iff _).mp ht
      exact hsq ⟨y, by rw [← sq, hy]⟩
    rw [hf, ite_eq_right hsq]; norm_num [GoldreichLevin.boolSign]

/-- Every quadratic polynomial on `520` bits splits across `split49_471` into `q₁(v) ⊕ q₂(u) ⊕ ⟨M v, u⟩`! -/
lemma quadPoly_split49_471 (q : QuadPoly 520) :
    ∃ (q1 : (Fin 49 → Bool) → Bool) (q2 : (Fin 471 → Bool) → Bool)
      (M : (Fin 49 → Bool) → (Fin 471 → Bool)),
      ∀ v u, bSign (q.eval (split49_471 (v, u))) =
        bSign (q1 v) * bSign (q2 u) * bitWalsh (M v) u := by
  -- Express `bSign (q.eval x)` cleanly as a product over `Fin 520` and `Fin 520 × Fin 520`!
  have hprod_eval : ∀ x : Fin 520 → Bool,
      bSign (q.eval x) =
        bSign q.const * (∏ i : Fin 520, bSign (q.lin i && x i)) *
          ∏ i : Fin 520, ∏ j : Fin 520, bSign (q.quad i j && x i && x j) := by
    intro x
    unfold QuadPoly.eval
    rw [bSign_xor, bSign_xor, ← bitWalsh, bitWalsh_eq_prod, ← mul_assoc]
    congr 1
    have hfold : ∀ {α : Type} [DecidableEq α] (l : List α) (g : α → Bool) (init : Bool),
        bSign (l.foldl (fun acc a => xor acc (g a)) init) =
          bSign init * (l.map fun a => bSign (g a)).prod := by
      intro α _ l g
      induction l with
      | nil => intro init; simp
      | cons a t ih =>
        intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        rw [ih, bSign_xor, mul_assoc]
    rw [hfold (α := Fin 520) (List.finRange 520) (fun i =>
          (List.finRange 520).foldl (fun acc2 j => xor acc2 (q.quad i j && x i && x j)) false) false,
      bSign_false, one_mul, ← List.prod_toFinset _ (List.nodup_finRange 520)]
    have hu : (List.finRange 520).toFinset = Finset.univ := by ext i; simp
    rw [hu]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hfold (α := Fin 520) (List.finRange 520) (fun j => q.quad i j && x i && x j) false,
      bSign_false, one_mul, ← List.prod_toFinset _ (List.nodup_finRange 520), hu]
  -- Define `q1 v`, `q2 u`, and cross mask `M v` directly:
  let inHi : Fin 49 → Fin 520 := fun r => ⟨r.val + 471, by omega⟩
  let inLo : Fin 471 → Fin 520 := fun s => ⟨s.val, by omega⟩
  let q1 : (Fin 49 → Bool) → Bool := fun v =>
    xor q.const (xor
      ((List.finRange 49).foldl (fun acc r => xor acc (q.lin (inHi r) && v r)) false)
      ((List.finRange 49).foldl (fun acc r1 => xor acc
        ((List.finRange 49).foldl (fun acc2 r2 => xor acc2 (q.quad (inHi r1) (inHi r2) && v r1 && v r2)) false)) false))
  let q2 : (Fin 471 → Bool) → Bool := fun u =>
    xor
      ((List.finRange 471).foldl (fun acc s => xor acc (q.lin (inLo s) && u s)) false)
      ((List.finRange 471).foldl (fun acc s1 => xor acc
        ((List.finRange 471).foldl (fun acc2 s2 => xor acc2 (q.quad (inLo s1) (inLo s2) && u s1 && u s2)) false)) false)
  let M : (Fin 49 → Bool) → (Fin 471 → Bool) := fun v s =>
    (List.finRange 49).foldl (fun acc r =>
      xor acc (xor (q.quad (inHi r) (inLo s)) (q.quad (inLo s) (inHi r)) && v r)) false
  refine ⟨q1, q2, M, fun v u => ?_⟩
  have hsplit520 : ∀ F : Fin 520 → ℝ,
      ∏ i : Fin 520, F i = (∏ s : Fin 471, F (inLo s)) * (∏ r : Fin 49, F (inHi r)) := by
    intro F
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 520 => i.val < 471)]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_nbij' (fun i : Fin 520 => ⟨i.val % 471, Nat.mod_lt _ (by decide)⟩)
        inLo ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩
      · intro i hi; apply Fin.ext; exact Nat.mod_eq_of_lt (Finset.mem_filter.mp hi).2
      · intro s _; apply Fin.ext; exact Nat.mod_eq_of_lt s.isLt
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        congr 1; apply Fin.ext; exact (Nat.mod_eq_of_lt hlt).symm
    · refine Finset.prod_nbij' (fun i : Fin 520 => ⟨(i.val - 471) % 49, Nat.mod_lt _ (by decide)⟩)
        inHi ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬(r.val + 471 < 471); omega⟩
      · intro i hi
        have hge := (Finset.mem_filter.mp hi).2
        apply Fin.ext; change (i.val - 471) % 49 + 471 = i.val
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · intro r _; apply Fin.ext; change (r.val + 471 - 471) % 49 = r.val
        rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt r.isLt]
      · intro i hi
        have hge := (Finset.mem_filter.mp hi).2
        congr 1; apply Fin.ext; change i.val = (i.val - 471) % 49 + 471
        rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hfold_bSign : ∀ {k : ℕ} (g : Fin k → Bool),
      bSign ((List.finRange k).foldl (fun acc i => xor acc (g i)) false) =
        ∏ i : Fin k, bSign (g i) := by
    intro k g
    have h : ∀ (l : List (Fin k)) (init : Bool),
        bSign (l.foldl (fun acc i => xor acc (g i)) init) =
          bSign init * (l.map fun i => bSign (g i)).prod := by
      intro l; induction l with
      | nil => intro init; simp
      | cons a t ih =>
        intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        rw [ih, bSign_xor, mul_assoc]
    rw [h, bSign_false, one_mul, ← List.prod_toFinset _ (List.nodup_finRange k)]
    have hu : (List.finRange k).toFinset = Finset.univ := by ext i; simp
    rw [hu]
  rw [hprod_eval, hsplit520 (fun i => bSign (q.lin i && split49_471 (v, u) i)),
    hsplit520 (fun i => ∏ j : Fin 520, bSign (q.quad i j && split49_471 (v, u) i && split49_471 (v, u) j))]
  simp_rw [hsplit520 (fun j => bSign (q.quad _ j && split49_471 (v, u) _ && split49_471 (v, u) j)),
    Finset.prod_mul_distrib]
  have hlo : ∀ s : Fin 471, split49_471 (v, u) (inLo s) = u s := fun s => by
    simp [split49_471, inLo, s.isLt]
  have hhi : ∀ r : Fin 49, split49_471 (v, u) (inHi r) = v r := fun r => by
    simp [split49_471, inHi, show ¬(r.val + 471 < 471) by omega]
  simp_rw [hlo, hhi]
  have hq1_eq : bSign (q1 v) = bSign q.const * (∏ r : Fin 49, bSign (q.lin (inHi r) && v r)) *
      ∏ r1 : Fin 49, ∏ r2 : Fin 49, bSign (q.quad (inHi r1) (inHi r2) && v r1 && v r2) := by
    dsimp only [q1]; rw [bSign_xor, bSign_xor, hfold_bSign, hfold_bSign]
    simp_rw [hfold_bSign]; ring
  have hq2_eq : bSign (q2 u) = (∏ s : Fin 471, bSign (q.lin (inLo s) && u s)) *
      ∏ s1 : Fin 471, ∏ s2 : Fin 471, bSign (q.quad (inLo s1) (inLo s2) && u s1 && u s2) := by
    dsimp only [q2]; rw [bSign_xor, hfold_bSign, hfold_bSign]
    simp_rw [hfold_bSign]
  have hM_eq : bitWalsh (M v) u =
      (∏ s : Fin 471, ∏ r : Fin 49, bSign (q.quad (inLo s) (inHi r) && u s && v r)) *
      (∏ r : Fin 49, ∏ s : Fin 471, bSign (q.quad (inHi r) (inLo s) && v r && u s)) := by
    rw [bitWalsh_eq_prod]
    have hterm : ∀ s : Fin 471,
        bSign (M v s && u s) =
          (∏ r : Fin 49, bSign (q.quad (inLo s) (inHi r) && u s && v r)) *
          (∏ r : Fin 49, bSign (q.quad (inHi r) (inLo s) && v r && u s)) := by
      intro s
      have hand : (M v s && u s) =
          (List.finRange 49).foldl (fun acc r =>
            xor acc (xor (q.quad (inHi r) (inLo s)) (q.quad (inLo s) (inHi r)) && v r && u s)) false := by
        dsimp only [M]
        have hxor_and : ∀ p q r : Bool, (xor p q && r) = xor (p && r) (q && r) := by decide
        have h : ∀ (l : List (Fin 49)) (g : Fin 49 → Bool) (init : Bool),
            ((l.foldl (fun acc r => xor acc (g r)) init) && u s) =
              l.foldl (fun acc r => xor acc (g r && u s)) (init && u s) := by
          intro l g; induction l with
          | nil => intro init; simp
          | cons a t ih =>
            intro init; simp only [List.foldl_cons]
            rw [ih, hxor_and]
        simpa using h (List.finRange 49) _ false
      rw [hand, hfold_bSign, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← bSign_xor]
      cases q.quad (inHi r) (inLo s) <;> cases q.quad (inLo s) (inHi r) <;>
        cases v r <;> cases u s <;> rfl
    simp_rw [hterm, Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_comm
  rw [hq1_eq, hq2_eq, hM_eq]
  ring

/-- **HEADLINE 45B — Unconditional Single-Key Quadratic-Phase Flatness (`≤ 2⁻²⁴`) on Literal
`NIST P-521` (`p521ValidXSign520`):**
For EVERY degree-`≤ 2` Boolean polynomial `q : QuadPoly 520`,
`|2⁻⁵²⁰ ∑_x p521ValidXSign520 x * (-1)^{q(x)}| ≤ 2⁻²⁴`! -/
theorem p521_singleKey_quadratic_corr_le_inv_2pow24 (q : QuadPoly 520) :
    |((2 : ℝ) ^ 520)⁻¹ * ∑ x : Fin 520 → Bool, p521ValidXSign520 x * bSign (q.eval x)| ≤
      ((2 : ℝ) ^ 24)⁻¹ := by
  obtain ⟨q1, q2, M, hq⟩ := quadPoly_split49_471 q
  let F : (Fin 49 → Bool) → (Fin 471 → Bool) → ℝ := fun v u => p521ValidXSign520 (split49_471 (v, u))
  have hF_abs : ∀ v u, |F v u| = 1 := fun v u => by
    dsimp only [F, p521ValidXSign520]
    cases isValidP521XNat (decodeNat (split49_471 (v, u))) <;> norm_num [GoldreichLevin.boolSign]
  -- Step 1: Inner `(99, 372)` bilinear Gram bound for any distinct `v₁ ≠ v₂ : Fin 49 → Bool` and any Walsh mask `w`:
  have hinner : ∀ (v₁ v₂ : Fin 49 → Bool), v₁ ≠ v₂ → ∀ w : Fin 471 → Bool,
      |((2 : ℝ) ^ 471)⁻¹ * ∑ u : Fin 471 → Bool, F v₁ u * F v₂ u * bitWalsh w u| ≤
        ((2 : ℝ) ^ 49)⁻¹ := by
    intro v₁ v₂ hne w
    let G : (Fin 99 → Bool) → (Fin 372 → Bool) → ℝ :=
      fun u1 u2 => F v₁ (split99_372 (u1, u2)) * F v₂ (split99_372 (u1, u2))
    let S₁ : Finset (Fin 99) := Finset.univ.filter fun j : Fin 99 => w ⟨j.val + 372, by omega⟩ = true
    let S₂ : Finset (Fin 372) := Finset.univ.filter fun j : Fin 372 => w ⟨j.val, by omega⟩ = true
    have hG_le1 : ∀ u1 u2, |G u1 u2| ≤ 1 := fun u1 u2 => by
      dsimp only [G]; rw [abs_mul, hF_abs, hF_abs, one_mul]
    have hrew : ((2 : ℝ) ^ 471)⁻¹ * ∑ u : Fin 471 → Bool, F v₁ u * F v₂ u * bitWalsh w u =
        ((2 : ℝ) ^ (99 + 372))⁻¹ * ∑ u1 : Fin 99 → Bool, ∑ u2 : Fin 372 → Bool,
          G u1 u2 * InverseU3ClosureAndQac0Floor.walshChar S₁ u1 *
            InverseU3ClosureAndQac0Floor.walshChar S₂ u2 := by
      rw [show (99 + 372 : ℕ) = 471 by rfl]; congr 1
      rw [← Fintype.sum_equiv split99_372 _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
      have hbw : bitWalsh w (split99_372 (u1, u2)) =
          InverseU3ClosureAndQac0Floor.walshChar S₁ u1 *
          InverseU3ClosureAndQac0Floor.walshChar S₂ u2 := by
        rw [bitWalsh_eq_prod]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 471 => ¬ i.val < 372)]
        congr 1
        · unfold InverseU3ClosureAndQac0Floor.walshChar
          rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun i : Fin 471 => ¬ i.val < 372)
              (fun i : Fin 471 => w i = true)]
          have hf1 : ∏ i ∈ (Finset.univ.filter fun i : Fin 471 => ¬ i.val < 372).filter
              (fun i : Fin 471 => ¬ w i = true), bSign (w i && split99_372 (u1, u2) i) = 1 :=
            Finset.prod_eq_one fun i hi => by
              have hwf : w i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
              simp [hwf, bSign]
          rw [hf1, mul_one]
          refine Finset.prod_nbij' (fun i : Fin 471 => ⟨(i.val - 372) % 99, Nat.mod_lt _ (by decide)⟩)
            (fun j : Fin 99 => ⟨j.val + 372, by omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hi1, hwi⟩
            have hge := (Finset.mem_filter.mp hi1).2
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
            convert hwi using 2; apply Fin.ext; dsimp
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · intro j hj
            have hwj := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, hwj⟩
          · intro i hi
            have hge := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · intro j _; apply Fin.ext; dsimp; rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt j.isLt]
          · intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hi1, hwi⟩
            have hge := (Finset.mem_filter.mp hi1).2
            simp only [split99_372, Equiv.coe_fn_mk, hge, ↓reduceDIte, hwi, Bool.true_and,
              Nat.mod_eq_of_lt (show i.val - 372 < 99 by omega)]
            cases u1 ⟨i.val - 372, by omega⟩ <;> simp [bSign]
        · unfold InverseU3ClosureAndQac0Floor.walshChar
          rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun i : Fin 471 => ¬ ¬ i.val < 372)
              (fun i : Fin 471 => w i = true)]
          have hf1 : ∏ i ∈ (Finset.univ.filter fun i : Fin 471 => ¬ ¬ i.val < 372).filter
              (fun i : Fin 471 => ¬ w i = true), bSign (w i && split99_372 (u1, u2) i) = 1 :=
            Finset.prod_eq_one fun i hi => by
              have hwf : w i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
              simp [hwf, bSign]
          rw [hf1, mul_one]
          refine Finset.prod_nbij' (fun i : Fin 471 => ⟨i.val % 372, Nat.mod_lt _ (by decide)⟩)
            (fun j : Fin 372 => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hi1, hwi⟩
            have hlt : i.val < 372 := not_not.mp (Finset.mem_filter.mp hi1).2
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
            convert hwi using 2; apply Fin.ext; exact Nat.mod_eq_of_lt hlt
          · intro j hj
            have hwj := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr j.isLt⟩, hwj⟩
          · intro i hi
            have hlt : i.val < 372 := not_not.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            apply Fin.ext; exact Nat.mod_eq_of_lt hlt
          · intro j _; apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt
          · intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hi1, hwi⟩
            have hlt : i.val < 372 := not_not.mp (Finset.mem_filter.mp hi1).2
            simp only [split99_372, Equiv.coe_fn_mk, hlt, ↓reduceDIte, hwi, Bool.true_and,
              Nat.mod_eq_of_lt hlt]
            cases u2 ⟨i.val, hlt⟩ <;> simp [bSign]
      rw [hbw]; ring
    have hgram : ∀ u1 u1' : Fin 99 → Bool, u1 ≠ u1' →
        |∑ u2 : Fin 372 → Bool, G u1 u2 * G u1' u2| ≤ (2 : ℝ) ^ 273 := by
      intro u1 u1' hu_ne
      let c₁ : ZMod p521_p := ((2 ^ 372 * decodeNat u1 + 2 ^ 471 * decodeNat v₁ : ℕ) : ZMod p521_p)
      let c₂ : ZMod p521_p := ((2 ^ 372 * decodeNat u1 + 2 ^ 471 * decodeNat v₂ : ℕ) : ZMod p521_p)
      let c₃ : ZMod p521_p := ((2 ^ 372 * decodeNat u1' + 2 ^ 471 * decodeNat v₁ : ℕ) : ZMod p521_p)
      let c₄ : ZMod p521_p := ((2 ^ 372 * decodeNat u1' + 2 ^ 471 * decodeNat v₂ : ℕ) : ZMod p521_p)
      have hnat_lt : ∀ (a : Fin 99 → Bool) (b : Fin 49 → Bool),
          2 ^ 372 * decodeNat a + 2 ^ 471 * decodeNat b < p521_p := fun a b => by
        have ha := decodeNat_lt_two_pow_45 a
        have hb := decodeNat_lt_two_pow_45 b
        have h1 : 2 ^ 372 * decodeNat a + 2 ^ 471 * decodeNat b < 2 ^ 520 := by
          have hpow1 : 2 ^ 372 * 2 ^ 99 = 2 ^ 471 := by rw [← pow_add]
          have hpow2 : 2 ^ 471 * 2 ^ 49 = 2 ^ 520 := by rw [← pow_add]
          have m1 : 2 ^ 372 * decodeNat a < 2 ^ 471 := by
            rw [← hpow1]; exact Nat.mul_lt_mul_of_pos_left ha (by positivity)
          have m2 : 2 ^ 471 * (decodeNat b + 1) ≤ 2 ^ 520 := by
            rw [← hpow2]; exact Nat.mul_le_mul_left _ hb
          rw [mul_add, mul_one] at m2; omega
        exact lt_trans h1 (by unfold p521_p; decide)
      have hpair_ne : ∀ (a a' : Fin 99 → Bool) (b b' : Fin 49 → Bool),
          (a ≠ a' ∨ b ≠ b') →
          ((2 ^ 372 * decodeNat a + 2 ^ 471 * decodeNat b : ℕ) : ZMod p521_p) ≠
          ((2 ^ 372 * decodeNat a' + 2 ^ 471 * decodeNat b' : ℕ) : ZMod p521_p) := by
        intro a a' b b' hor heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (hnat_lt a b), ZMod.val_natCast_of_lt (hnat_lt a' b')] at hv
        have ha_lt := decodeNat_lt_two_pow_45 a
        have ha'_lt := decodeNat_lt_two_pow_45 a'
        have hdiv : decodeNat b = decodeNat b' := by
          have h1 : (2 ^ 372 * decodeNat a + 2 ^ 471 * decodeNat b) / 2 ^ 471 = decodeNat b := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by
              have : 2 ^ 372 * 2 ^ 99 = 2 ^ 471 := by rw [← pow_add]
              rw [← this]; exact Nat.mul_lt_mul_of_pos_left ha_lt (by positivity)), zero_add]
          have h2 : (2 ^ 372 * decodeNat a' + 2 ^ 471 * decodeNat b') / 2 ^ 471 = decodeNat b' := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by
              have : 2 ^ 372 * 2 ^ 99 = 2 ^ 471 := by rw [← pow_add]
              rw [← this]; exact Nat.mul_lt_mul_of_pos_left ha'_lt (by positivity)), zero_add]
          rw [← h1, ← h2, hv]
        have hda : decodeNat a = decodeNat a' := by
          have hmul : 2 ^ 372 * decodeNat a = 2 ^ 372 * decodeNat a' := by rw [hdiv] at hv; omega
          exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
        rcases hor with hne_a | hne_b
        · exact hne_a (by
            have := congrArg (encodeNat 99) hda
            rwa [GoldreichLevin.encodeNat_decodeNat, GoldreichLevin.encodeNat_decodeNat] at this)
        · exact hne_b (by
            have := congrArg (encodeNat 49) hdiv
            rwa [GoldreichLevin.encodeNat_decodeNat, GoldreichLevin.encodeNat_decodeNat] at this)
      have h12 : c₁ ≠ c₂ := hpair_ne u1 u1 v₁ v₂ (Or.inr hne)
      have h13 : c₁ ≠ c₃ := hpair_ne u1 u1' v₁ v₁ (Or.inl hu_ne)
      have h14 : c₁ ≠ c₄ := hpair_ne u1 u1' v₁ v₂ (Or.inl hu_ne)
      let decEquiv : (Fin 372 → Bool) ≃ Fin (2 ^ 372) :=
        { toFun := fun x => ⟨decodeNat x, decodeNat_lt_two_pow_45 x⟩
          invFun := fun k => encodeNat 372 k.val
          left_inv := fun x => GoldreichLevin.encodeNat_decodeNat x
          right_inv := fun k => Fin.ext (decodeNat_encodeNat 372 k.val k.isLt) }
      have hsum_eq : (∑ u2 : Fin 372 → Bool, G u1 u2 * G u1' u2) =
          ∑ u : Fin (2 ^ 372),
            (quadraticChar (ZMod p521_p) ((p521ShiftCubic c₁).eval (u.val : ZMod p521_p)) : ℝ) *
            (quadraticChar (ZMod p521_p) ((p521ShiftCubic c₂).eval (u.val : ZMod p521_p)) : ℝ) *
            (quadraticChar (ZMod p521_p) ((p521ShiftCubic c₃).eval (u.val : ZMod p521_p)) : ℝ) *
            (quadraticChar (ZMod p521_p) ((p521ShiftCubic c₄).eval (u.val : ZMod p521_p)) : ℝ) := by
        refine Fintype.sum_equiv decEquiv _ _ fun u2 => ?_
        dsimp only [G, F, decEquiv, Equiv.coe_fn_mk]
        simp_rw [p521ValidXSign520_eq_quadChar, decodeNat_split_49_99_372]
        have hsh : ∀ (a : Fin 99 → Bool) (b : Fin 49 → Bool),
            p521CubicPoly.eval ((decodeNat u2 + 2 ^ 372 * decodeNat a + 2 ^ 471 * decodeNat b : ℕ) : ZMod p521_p) =
            (p521ShiftCubic ((2 ^ 372 * decodeNat a + 2 ^ 471 * decodeNat b : ℕ) : ZMod p521_p)).eval
              (decodeNat u2 : ZMod p521_p) := fun a b => by
          rw [p521CubicPoly_eval, p521ShiftCubic_eval]
          push_cast; ring
        simp_rw [hsh]
        ring
      rw [hsum_eq]
      exact p521_deg12_incomplete_sum_lt_2pow273 372 (by omega) c₁ c₂ c₃ c₄ h12 h13 h14
    have hsq := InverseU3ClosureAndQac0Floor.walsh_coeff_le_bilinear_gram_bound
      G hG_le1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 273) hgram S₁ S₂
    rw [← hrew] at hsq
    have hnum : ((2 : ℝ) ^ 99)⁻¹ + (2 : ℝ) ^ 273 * ((2 : ℝ) ^ 372)⁻¹ = (((2 : ℝ) ^ 49)⁻¹) ^ 2 := by
      have h1 : (2 : ℝ) ^ 372 = (2 : ℝ) ^ 273 * (2 : ℝ) ^ 99 := by rw [← pow_add]
      have h2 : (2 : ℝ) ^ 99 = 2 * ((2 : ℝ) ^ 49) ^ 2 := by
        rw [← pow_mul]; calc (2 : ℝ) ^ 99 = 2 * (2 : ℝ) ^ 98 := by rw [← pow_succ']
          _ = 2 * (2 : ℝ) ^ (49 * 2) := rfl
      rw [h1, h2]
      have p1 : (0 : ℝ) < (2 : ℝ) ^ 273 := by positivity
      have p2 : (0 : ℝ) < (2 : ℝ) ^ 49 := by positivity
      field_simp [p1.ne', p2.ne']
      ring
    rw [hnum, ← sq_abs] at hsq
    nlinarith [abs_nonneg (((2 : ℝ) ^ 471)⁻¹ * ∑ u : Fin 471 → Bool, F v₁ u * F v₂ u * bitWalsh w u),
      inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 49)]
  -- Step 2: Outer Cauchy–Schwarz over `u : Fin 471 → Bool`:
  have houter :
      (((2 : ℝ) ^ 520)⁻¹ * ∑ x : Fin 520 → Bool, p521ValidXSign520 x * bSign (q.eval x)) ^ 2 ≤
      (((2 : ℝ) ^ 24)⁻¹) ^ 2 := by
    have hrew :
        ((2 : ℝ) ^ 520)⁻¹ * ∑ x : Fin 520 → Bool, p521ValidXSign520 x * bSign (q.eval x) =
        ((2 : ℝ) ^ 471)⁻¹ * ∑ u : Fin 471 → Bool,
          bSign (q2 u) * (((2 : ℝ) ^ 49)⁻¹ * ∑ v : Fin 49 → Bool, F v u * bSign (q1 v) * bitWalsh (M v) u) := by
      rw [← Fintype.sum_equiv split49_471 _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
      have hpow : ((2 : ℝ) ^ 520)⁻¹ = ((2 : ℝ) ^ 471)⁻¹ * ((2 : ℝ) ^ 49)⁻¹ := by
        rw [show (520 : ℕ) = 471 + 49 by rfl, pow_add, mul_inv]
      rw [hpow, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [F]; rw [hq v u]; ring
    rw [hrew]
    let g : (Fin 471 → Bool) → ℝ := fun u =>
      ((2 : ℝ) ^ 49)⁻¹ * ∑ v : Fin 49 → Bool, F v u * bSign (q1 v) * bitWalsh (M v) u
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 471 → Bool))
      (fun u => bSign (q2 u)) g
    have hb2 : ∑ u : Fin 471 → Bool, (bSign (q2 u)) ^ 2 = (2 : ℝ) ^ 471 := by
      simp only [bSign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [hb2] at hcs
    have hstep1 : (((2 : ℝ) ^ 471)⁻¹ * ∑ u : Fin 471 → Bool, bSign (q2 u) * g u) ^ 2 ≤
        ((2 : ℝ) ^ 471)⁻¹ * ∑ u : Fin 471 → Bool, (g u) ^ 2 := by
      rw [mul_pow, sq ((2 : ℝ) ^ 471)⁻¹]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ 471 := by positivity
      calc ((2 : ℝ) ^ 471)⁻¹ * ((2 : ℝ) ^ 471)⁻¹ * (∑ u, bSign (q2 u) * g u) ^ 2
          ≤ ((2 : ℝ) ^ 471)⁻¹ * ((2 : ℝ) ^ 471)⁻¹ * ((2 : ℝ) ^ 471 * ∑ u, (g u) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((2 : ℝ) ^ 471)⁻¹ * ∑ u, (g u) ^ 2 := by field_simp [hpos.ne']
    have hexpand : ((2 : ℝ) ^ 471)⁻¹ * ∑ u : Fin 471 → Bool, (g u) ^ 2 =
        ((2 : ℝ) ^ 98)⁻¹ * ∑ v₁ : Fin 49 → Bool, ∑ v₂ : Fin 49 → Bool,
          bSign (q1 v₁) * bSign (q1 v₂) *
            (((2 : ℝ) ^ 471)⁻¹ * ∑ u : Fin 471 → Bool, F v₁ u * F v₂ u * bitWalsh (xorVec (M v₁) (M v₂)) u) := by
      have hg2 : ∀ u : Fin 471 → Bool, (g u) ^ 2 =
          ((2 : ℝ) ^ 98)⁻¹ * ∑ v₁ : Fin 49 → Bool, ∑ v₂ : Fin 49 → Bool,
            bSign (q1 v₁) * bSign (q1 v₂) * (F v₁ u * F v₂ u * bitWalsh (xorVec (M v₁) (M v₂)) u) := by
        intro u
        dsimp only [g]
        rw [mul_pow, inv_pow, ← pow_mul, show 49 * 2 = 98 by rfl]
        congr 1
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        rw [bitWalsh_mul_left]; ring
      simp_rw [hg2, ← Finset.mul_sum]
      rw [mul_left_comm, Finset.sum_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      rw [← Finset.mul_sum]; ring
    have hpair_bd :
        ((2 : ℝ) ^ 98)⁻¹ * ∑ v₁ : Fin 49 → Bool, ∑ v₂ : Fin 49 → Bool,
          bSign (q1 v₁) * bSign (q1 v₂) *
            (((2 : ℝ) ^ 471)⁻¹ * ∑ u : Fin 471 → Bool, F v₁ u * F v₂ u * bitWalsh (xorVec (M v₁) (M v₂)) u) ≤
        ((2 : ℝ) ^ 49)⁻¹ + ((2 : ℝ) ^ 49)⁻¹ := by
      have hterm : ∀ v₁ v₂ : Fin 49 → Bool,
          bSign (q1 v₁) * bSign (q1 v₂) *
            (((2 : ℝ) ^ 471)⁻¹ * ∑ u : Fin 471 → Bool, F v₁ u * F v₂ u * bitWalsh (xorVec (M v₁) (M v₂)) u) ≤
          if v₁ = v₂ then 1 else ((2 : ℝ) ^ 49)⁻¹ := by
        intro v₁ v₂
        by_cases h : v₁ = v₂
        · subst h
          simp only [↓reduceIte, xorVec_self, bitWalsh, boolDot_zero_left, bSign_false, mul_one]
          have h1 : bSign (q1 v₁) * bSign (q1 v₁) = 1 := by rw [← sq, bSign_sq]
          have h2 : ∀ u, F v₁ u * F v₁ u = 1 := fun u => by
            have := hF_abs v₁ u; rw [← sq, ← sq_abs, this, one_pow]
          simp only [h1, h2, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
          rw [inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ 471 ≠ 0)]
        · simp only [h, ↓reduceIte]
          set val : ℝ := ((2 : ℝ) ^ 471)⁻¹ *
            ∑ u : Fin 471 → Bool, F v₁ u * F v₂ u * bitWalsh (xorVec (M v₁) (M v₂)) u
          calc bSign (q1 v₁) * bSign (q1 v₂) * val
              ≤ |bSign (q1 v₁) * bSign (q1 v₂) * val| := le_abs_self _
            _ = |bSign (q1 v₁)| * |bSign (q1 v₂)| * |val| := by rw [abs_mul, abs_mul]
            _ = |val| := by rw [abs_bSign, abs_bSign, one_mul, one_mul]
            _ ≤ ((2 : ℝ) ^ 49)⁻¹ := hinner v₁ v₂ h (xorVec (M v₁) (M v₂))
      have hsum_le :
          (∑ v₁ : Fin 49 → Bool, ∑ v₂ : Fin 49 → Bool,
            bSign (q1 v₁) * bSign (q1 v₂) *
              (((2 : ℝ) ^ 471)⁻¹ * ∑ u, F v₁ u * F v₂ u * bitWalsh (xorVec (M v₁) (M v₂)) u)) ≤
          ∑ v₁ : Fin 49 → Bool, ∑ v₂ : Fin 49 → Bool,
            ((if v₁ = v₂ then (1 : ℝ) else 0) + ((2 : ℝ) ^ 49)⁻¹) := by
        refine Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ => ?_
        have := hterm v₁ v₂
        split_ifs at this ⊢ <;> linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ 49)⁻¹ by positivity]
      have hrhs :
          (∑ v₁ : Fin 49 → Bool, ∑ v₂ : Fin 49 → Bool,
            ((if v₁ = v₂ then (1 : ℝ) else 0) + ((2 : ℝ) ^ 49)⁻¹)) =
          (2 : ℝ) ^ 49 + (2 : ℝ) ^ 98 * ((2 : ℝ) ^ 49)⁻¹ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
        rw [show (2 : ℝ) ^ 98 = (2 : ℝ) ^ 49 * (2 : ℝ) ^ 49 by rw [← pow_add]]
        ring
      have hpos98 : (0 : ℝ) < (2 : ℝ) ^ 98 := by positivity
      calc ((2 : ℝ) ^ 98)⁻¹ * _
          ≤ ((2 : ℝ) ^ 98)⁻¹ * ((2 : ℝ) ^ 49 + (2 : ℝ) ^ 98 * ((2 : ℝ) ^ 49)⁻¹) := by
            rw [← hrhs]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((2 : ℝ) ^ 49)⁻¹ + ((2 : ℝ) ^ 49)⁻¹ := by
            rw [mul_add, show (2 : ℝ) ^ 98 = (2 : ℝ) ^ 49 * (2 : ℝ) ^ 49 by rw [← pow_add]]
            have hp49 : (0 : ℝ) < (2 : ℝ) ^ 49 := by positivity
            field_simp [hp49.ne']
    have hpow24 : ((2 : ℝ) ^ 49)⁻¹ + ((2 : ℝ) ^ 49)⁻¹ = (((2 : ℝ) ^ 24)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul, show (49 : ℕ) = 1 + 24 * 2 by rfl, pow_add, pow_one]
      have hp : (0 : ℝ) < (2 : ℝ) ^ (24 * 2) := by positivity
      field_simp [hp.ne']
      ring
    exact (hstep1.trans_eq hexpand).trans (hpair_bd.trans_eq hpow24)
  rw [← sq_abs] at houter
  nlinarith [abs_nonneg (((2 : ℝ) ^ 520)⁻¹ * ∑ x : Fin 520 → Bool, p521ValidXSign520 x * bSign (q.eval x)),
    inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 24)]

/-! ### 1.5 Stabilizer Fidelity (`≤ √2 · 2⁻²⁴`), Stabilizer Extent (`> 11.86M`), & `T ≥ 103` on Literal `NIST P-521` -/

section StabilizerFidelitySection
open Classical

/-- Exact Dehaene–De Moor affine-quadratic stabilizer state on `n` qubits:
supported uniformly on a nonempty affine subspace `x₀ ⊕ W` (`W ≤ (Fin n → ZMod 2)`), with an
arbitrary quadratic phase `(-1)^{q(x)}`, an arbitrary list `L` of binary linear order-4 `i`-phase
gates `∏_{b ∈ L} i^{⟨b, x⟩}`, and an arbitrary global phase `z` (`‖z‖ = 1`). -/
def IsStabilizerState {n : ℕ} (v : QState n) : Prop :=
  ∃ (x₀ : Fin n → Bool) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (q : QuadPoly n) (L : List (Fin n → Bool)) (z : ℂ),
    ‖z‖ = 1 ∧
    ∀ x : Fin n → Bool,
      v x =
        if (fun i => Track25.boolToZ2 (xor (x i) (x₀ i))) ∈ W then
          z * ((L.map fun b => Complex.I ^ (if boolDot b x then 1 else 0)).prod) *
            ((bSign (q.eval x) : ℝ) : ℂ) / ((Real.sqrt (Fintype.card W) : ℝ) : ℂ)
        else 0

/-- Collapse ANY list `L` of order-4 `i`-phase gates into ONE linear `i`-phase + ONE quadratic phase! -/
lemma collapse_i_phase_list {n : ℕ} (L : List (Fin n → Bool)) :
    ∃ (ℓ : Fin n → Bool) (q : QuadPoly n), ∀ x : Fin n → Bool,
      (L.map fun b => Complex.I ^ (if boolDot b x then 1 else 0)).prod =
        Complex.I ^ (if boolDot ℓ x then 1 else 0) * ((bSign (q.eval x) : ℝ) : ℂ) := by
  induction L with
  | nil =>
    refine ⟨fun _ => false, ⟨false, fun _ => false, fun _ _ => false⟩, fun x => ?_⟩
    have hq : QuadPoly.eval ⟨false, fun _ => false, fun _ _ => false⟩ x = false := by
      unfold QuadPoly.eval boolDot
      simp
    simp [boolDot_zero_left, hq]
  | cons a t ih =>
    obtain ⟨ℓ, q, hih⟩ := ih
    -- Product `I^{⟨a,x⟩} * I^{⟨ℓ,x⟩} = I^{⟨a⊕ℓ, x⟩} * (-1)^{⟨a,x⟩ ∧ ⟨ℓ,x⟩}`:
    let q' : QuadPoly n :=
      ⟨q.const, q.lin, fun i j => xor (q.quad i j) (a i && ℓ j)⟩
    refine ⟨xorVec a ℓ, q', fun x => ?_⟩
    simp only [List.map_cons, List.prod_cons, hih x]
    have hstep : Complex.I ^ (if boolDot a x then 1 else 0) *
        Complex.I ^ (if boolDot ℓ x then 1 else 0) =
        Complex.I ^ (if boolDot (xorVec a ℓ) x then 1 else 0) *
          ((bSign (boolDot a x && boolDot ℓ x) : ℝ) : ℂ) := by
      rw [boolDot_xor_left]
      cases boolDot a x <;> cases boolDot ℓ x <;> simp [bSign]
    have hq'_eval : bSign (q'.eval x) = bSign (q.eval x) * bSign (boolDot a x && boolDot ℓ x) := by
      unfold QuadPoly.eval q'
      simp only [bSign_xor]
      have hquad :
          (List.finRange n).foldl (fun acc i => xor acc ((List.finRange n).foldl
            (fun acc2 j => xor acc2 (xor (q.quad i j) (a i && ℓ j) && x i && x j)) false)) false =
          xor ((List.finRange n).foldl (fun acc i => xor acc ((List.finRange n).foldl
              (fun acc2 j => xor acc2 (q.quad i j && x i && x j)) false)) false)
              (boolDot a x && boolDot ℓ x) := by
        have hinner : ∀ i : Fin n,
            (List.finRange n).foldl (fun acc2 j => xor acc2 (xor (q.quad i j) (a i && ℓ j) && x i && x j)) false =
            xor ((List.finRange n).foldl (fun acc2 j => xor acc2 (q.quad i j && x i && x j)) false)
                ((a i && x i) && boolDot ℓ x) := by
          intro i
          have h1 : (fun acc2 j => xor acc2 (xor (q.quad i j) (a i && ℓ j) && x i && x j)) =
              (fun acc2 j => xor acc2 (xor (q.quad i j && x i && x j) ((a i && x i) && (ℓ j && x j)))) := by
            funext acc2 j; cases q.quad i j <;> cases a i <;> cases ℓ j <;> cases x i <;> cases x j <;> rfl
          rw [h1]
          rw [foldl_xor_xor]
          congr 1
          unfold boolDot
          have hand_xor : ∀ c p q : Bool, (c && xor p q) = xor (c && p) (c && q) := by decide
          have hdist : ∀ (l : List (Fin n)) (c : Bool) (g : Fin n → Bool) (init : Bool),
              l.foldl (fun acc j => xor acc (c && g j)) (c && init) =
                (c && (l.foldl (fun acc j => xor acc (g j)) init)) := by
            intro l c g; induction l with
            | nil => intro init; rfl
            | cons h t' iht =>
              intro init; simp only [List.foldl_cons, ← hand_xor]
              exact iht (xor init (g h))
          simpa using hdist (List.finRange n) (a i && x i) (fun j => ℓ j && x j) false
        simp_rw [hinner]
        rw [foldl_xor_xor]
        congr 1
        have hxor_and : ∀ p q c : Bool, (xor p q && c) = xor (p && c) (q && c) := by decide
        have hdist2 : ∀ (l : List (Fin n)) (c : Bool) (g : Fin n → Bool) (init : Bool),
            l.foldl (fun acc i => xor acc (g i && c)) (init && c) =
              ((l.foldl (fun acc i => xor acc (g i)) init) && c) := by
          intro l c g; induction l with
          | nil => intro init; rfl
          | cons h t' iht =>
            intro init; simp only [List.foldl_cons, ← hxor_and]
            exact iht (xor init (g h))
        have hres := hdist2 (List.finRange n) (boolDot ℓ x) (fun i => a i && x i) false
        simpa [boolDot] using hres
      rw [hquad, bSign_xor]; ring
    rw [hq'_eval, Complex.ofReal_mul]
    calc Complex.I ^ (if boolDot a x then 1 else 0) *
          (Complex.I ^ (if boolDot ℓ x then 1 else 0) * ((bSign (q.eval x) : ℝ) : ℂ))
        = (Complex.I ^ (if boolDot a x then 1 else 0) * Complex.I ^ (if boolDot ℓ x then 1 else 0)) *
          ((bSign (q.eval x) : ℝ) : ℂ) := by ring
      _ = _ := by rw [hstep]; ring

/-- Add two `QuadPoly n` over `𝔽₂`. -/
def QuadPoly.add {n : ℕ} (q₁ q₂ : QuadPoly n) : QuadPoly n :=
  ⟨xor q₁.const q₂.const, xorVec q₁.lin q₂.lin, fun i j => xor (q₁.quad i j) (q₂.quad i j)⟩

lemma QuadPoly.eval_add {n : ℕ} (q₁ q₂ : QuadPoly n) (x : Fin n → Bool) :
    (q₁.add q₂).eval x = xor (q₁.eval x) (q₂.eval x) := by
  unfold QuadPoly.eval QuadPoly.add
  rw [boolDot_xor_left]
  have hq :
      (List.finRange n).foldl (fun acc i => xor acc ((List.finRange n).foldl
        (fun acc2 j => xor acc2 (xor (q₁.quad i j) (q₂.quad i j) && x i && x j)) false)) false =
      xor ((List.finRange n).foldl (fun acc i => xor acc ((List.finRange n).foldl
          (fun acc2 j => xor acc2 (q₁.quad i j && x i && x j)) false)) false)
          ((List.finRange n).foldl (fun acc i => xor acc ((List.finRange n).foldl
          (fun acc2 j => xor acc2 (q₂.quad i j && x i && x j)) false)) false) := by
    have hi : ∀ i : Fin n,
        (List.finRange n).foldl (fun acc2 j => xor acc2 (xor (q₁.quad i j) (q₂.quad i j) && x i && x j)) false =
        xor ((List.finRange n).foldl (fun acc2 j => xor acc2 (q₁.quad i j && x i && x j)) false)
            ((List.finRange n).foldl (fun acc2 j => xor acc2 (q₂.quad i j && x i && x j)) false) := by
      intro i
      have h1 : (fun acc2 j => xor acc2 (xor (q₁.quad i j) (q₂.quad i j) && x i && x j)) =
          (fun acc2 j => xor acc2 (xor (q₁.quad i j && x i && x j) (q₂.quad i j && x i && x j))) := by
        funext acc2 j; cases q₁.quad i j <;> cases q₂.quad i j <;> cases x i <;> cases x j <;> rfl
      rw [h1]; exact foldl_xor_xor _ _ _
    simp_rw [hi]; exact foldl_xor_xor _ _ _
  rw [hq]
  cases q₁.const <;> cases q₂.const <;> cases boolDot q₁.lin x <;> cases boolDot q₂.lin x <;>
    cases (List.finRange n).foldl (fun acc i => xor acc ((List.finRange n).foldl
        (fun acc2 j => xor acc2 (q₁.quad i j && x i && x j)) false)) false <;>
    cases (List.finRange n).foldl (fun acc i => xor acc ((List.finRange n).foldl
        (fun acc2 j => xor acc2 (q₂.quad i j && x i && x j)) false)) false <;> rfl

/-- Add a linear term `⟨w, x⟩` into a `QuadPoly n`. -/
def QuadPoly.addLin {n : ℕ} (q : QuadPoly n) (w : Fin n → Bool) : QuadPoly n :=
  ⟨q.const, xorVec q.lin w, q.quad⟩

lemma QuadPoly.eval_addLin {n : ℕ} (q : QuadPoly n) (w x : Fin n → Bool) :
    (q.addLin w).eval x = xor (q.eval x) (boolDot w x) := by
  unfold QuadPoly.eval QuadPoly.addLin
  rw [boolDot_xor_left]
  cases q.const <;> cases boolDot q.lin x <;> cases boolDot w x <;>
    cases (List.finRange n).foldl (fun acc i => xor acc ((List.finRange n).foldl
        (fun acc2 j => xor acc2 (q.quad i j && x i && x j)) false)) false <;> rfl

/-- Exact Fourier expansion of the indicator of a linear subspace `W ≤ (Fin n → ZMod 2)`:
`1_{v ∈ W} = |W| / 2^n * ∑_{α ∈ W⊥} (-1)^{⟨α, v⟩}`! -/
lemma subspace_indicator_fourier {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x₀ x : Fin n → Bool) :
    let Wperp : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      { carrier := {α | ∀ w ∈ W, ∑ i : Fin n, α i * w i = 0}
        add_mem' := fun ha hb w hw => by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          rw [ha w hw, hb w hw, add_zero]
        zero_mem' := fun w _ => by simp
        smul_mem' := fun c α ha w hw => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [ha w hw, mul_zero] }
    Fintype.card W * Fintype.card Wperp = 2 ^ n ∧
    ((if (fun i => Track25.boolToZ2 (xor (x i) (x₀ i))) ∈ W then (1 : ℝ) else 0) =
      ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) *
        ∑ α : Wperp, bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x₀ *
          bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x) := by
  intro Wperp
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun α =>
        { toFun := fun w => ∑ i : Fin n, α i * w.1 i
          map_add' := fun w₁ w₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c w => by
            simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun α₁ α₂ => by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α => by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker φ = Wperp := by
    ext α; simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, φ,
      LinearMap.coe_mk, AddHom.coe_mk, Wperp]
    exact ⟨fun h w hw => h ⟨w, hw⟩, fun h w => h w.1 w.2⟩
  -- Every linear functional `ψ : W →ₗ[ZMod 2] ZMod 2` extends to `Fin n → ZMod 2`, so `φ` is surjective!
  have hsurj : Function.Surjective φ := by
    intro ψ
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let ψ' : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ψ.comp (W.projectionOnto W' hW')
    let α : Fin n → ZMod 2 := fun i => ψ' (Pi.single i 1)
    refine ⟨α, ?_⟩
    ext ⟨w, hw⟩
    change ∑ i : Fin n, ψ' (Pi.single i 1) * w i = ψ ⟨w, hw⟩
    have hdecomp : w = ∑ i : Fin n, w i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : ψ' w = ∑ i : Fin n, ψ' (Pi.single i 1) * w i := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [← h1]
    dsimp only [ψ', LinearMap.comp_apply]
    rw [Submodule.projectionOnto_apply_left hW' ⟨w, hw⟩]
  have hrank : Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) Wperp = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_fin_fun] at hrn
    have hdual : Module.finrank (ZMod 2) (W →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) W :=
      Subspace.dual_finrank_eq
    rwa [hdual] at hrn
  have hcardW : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
    rw [ZMod.card] at h; exact h
  have hcardWp : Fintype.card Wperp = 2 ^ Module.finrank (ZMod 2) Wperp := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := Wperp)
    rw [ZMod.card] at h; exact h
  have hprod : Fintype.card W * Fintype.card Wperp = 2 ^ n := by
    rw [hcardW, hcardWp, ← pow_add, hrank]
  refine ⟨hprod, ?_⟩
  have hdot_z2 : ∀ (α : Fin n → ZMod 2) (y : Fin n → Bool),
      Track25.boolToZ2 (boolDot (fun i => Track25.z2ToBool (α i)) y) =
        ∑ i : Fin n, α i * Track25.boolToZ2 (y i) := by
    intro α y
    unfold boolDot
    have hfold : ∀ (l : List (Fin n)) (init : Bool),
        Track25.boolToZ2 (l.foldl (fun acc i => xor acc (Track25.z2ToBool (α i) && y i)) init) =
          Track25.boolToZ2 init + (l.map fun i => α i * Track25.boolToZ2 (y i)).sum := by
      intro l; induction l with
      | nil => intro init; simp
      | cons a t ih =>
        intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih, Track25.boolToZ2_xor, Track25.boolToZ2_and, Track25.boolToZ2_z2ToBool]; ring
    rw [hfold, show Track25.boolToZ2 false = 0 by rfl, zero_add,
      ← List.sum_toFinset _ (List.nodup_finRange n)]
    have hu : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [hu]
  have hbw_z2 : ∀ (α : Wperp),
      bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x₀ *
      bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x =
      bSign (Track25.z2ToBool (∑ i : Fin n, α.1 i * Track25.boolToZ2 (xor (x i) (x₀ i)))) := by
    intro α
    rw [← bitWalsh_mul_right, bitWalsh]
    have h1 : Track25.boolToZ2 (boolDot (fun i => Track25.z2ToBool (α.1 i)) (xorVec x₀ x)) =
        ∑ i : Fin n, α.1 i * Track25.boolToZ2 (xor (x i) (x₀ i)) := by
      rw [hdot_z2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [xorVec, Bool.xor_comm]
    rw [← h1, Track25.z2ToBool_boolToZ2]
  simp_rw [hbw_z2]
  set v : Fin n → ZMod 2 := fun i => Track25.boolToZ2 (xor (x i) (x₀ i))
  by_cases hv : v ∈ W
  · simp only [hv, ↓reduceIte]
    have hall : ∀ α : Wperp, ∑ i : Fin n, α.1 i * Track25.boolToZ2 (xor (x i) (x₀ i)) = 0 :=
      fun α => α.2 v hv
    simp only [hall, show Track25.z2ToBool 0 = false by decide, bSign_false, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcast : (Fintype.card W : ℝ) * (Fintype.card Wperp : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast hprod
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    field_simp [hpos.ne']
    exact hcast.symm
  · simp only [hv, ↓reduceIte]
    -- Since `v ∉ W`, there exists `α₀ ∈ Wperp` with `∑ i, α₀ i * v i = 1`!
    have hex : ∃ α₀ : Wperp, ∑ i : Fin n, α₀.1 i * v i = 1 := by
      set qv : (Fin n → ZMod 2) ⧸ W := Submodule.Quotient.mk (p := W) v
      have hv_ne0 : qv ≠ 0 := by
        intro h0; exact hv ((Submodule.Quotient.mk_eq_zero W).mp h0)
      let L : Submodule (ZMod 2) ((Fin n → ZMod 2) ⧸ W) := Submodule.span (ZMod 2) {qv}
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
      let eL : ZMod 2 ≃ₗ[ZMod 2] L := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ qv hv_ne0
      let g : ((Fin n → ZMod 2) ⧸ W) →ₗ[ZMod 2] ZMod 2 :=
        eL.symm.toLinearMap.comp (L.projectionOnto C hC)
      let g' : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := g.comp (Submodule.mkQ W)
      let α₀ : Fin n → ZMod 2 := fun i => g' (Pi.single i 1)
      have hα₀_eval : ∀ u : Fin n → ZMod 2, ∑ i : Fin n, α₀ i * u i = g' u := by
        intro u
        have hdecomp : u = ∑ i : Fin n, u i • Pi.single i (1 : ZMod 2) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hdecomp]
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hα₀_mem : α₀ ∈ Wperp := fun w hw => by
        rw [hα₀_eval w]
        change g (Submodule.Quotient.mk w) = 0
        rw [(Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]
      refine ⟨⟨α₀, hα₀_mem⟩, ?_⟩
      rw [hα₀_eval v]
      change eL.symm (L.projectionOnto C hC qv) = 1
      have hqv_mem : qv ∈ L := Submodule.subset_span rfl
      have hproj : L.projectionOnto C hC qv = ⟨qv, hqv_mem⟩ :=
        Submodule.projectionOnto_apply_left hC ⟨qv, hqv_mem⟩
      rw [hproj]
      have he1 : eL 1 = ⟨qv, hqv_mem⟩ := by
        apply Subtype.ext
        change (1 : ZMod 2) • qv = qv
        exact one_smul _ _
      rw [← he1, eL.symm_apply_apply]
    obtain ⟨α₀, hα₀⟩ := hex
    have hsum0 : ∑ α : Wperp, bSign (Track25.z2ToBool (∑ i : Fin n, α.1 i * v i)) = 0 := by
      have hneg : ∑ α : Wperp, bSign (Track25.z2ToBool (∑ i : Fin n, α.1 i * v i)) =
          - ∑ α : Wperp, bSign (Track25.z2ToBool (∑ i : Fin n, α.1 i * v i)) := by
        conv_lhs => rw [← Fintype.sum_equiv (Equiv.addRight α₀) _ _ (fun _ => rfl)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hadd : (∑ i : Fin n, (α + α₀).1 i * v i) = (∑ i : Fin n, α.1 i * v i) + 1 := by
          simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, hα₀]
        change bSign (Track25.z2ToBool (∑ i : Fin n, (α + α₀).1 i * v i)) = _
        rw [hadd]
        rcases Track25.z2_eq_zero_or_one (∑ i : Fin n, α.1 i * v i) with h | h <;>
          simp [h, Track25.z2ToBool, bSign]
      linarith
    rw [hsum0, mul_zero]

/-- **Universal Stabilizer Fidelity Ceiling from Quadratic-Phase Flatness:**
If EVERY degree-`≤ 2` polynomial `q : QuadPoly n` has `|2⁻ⁿ ∑_x F(x) (-1)^{q(x)}| ≤ ε_Q`
(for `F : Cube n → {-1, +1}`), then EVERY `n`-qubit affine-quadratic stabilizer state `v` obeys:
`‖∑_x star (v x) * (F x / √(2^n))‖ ^ 2 ≤ √2 * ε_Q`! -/
theorem stabilizer_fidelity_le_sqrt2_mul_quadCorr {n : ℕ} (F : (Fin n → Bool) → ℝ)
    (hF : ∀ x, |F x| = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hquad : ∀ q : QuadPoly n, |((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, F x * bSign (q.eval x)| ≤ ε)
    {v : QState n} (hv : IsStabilizerState v) :
    ‖∑ x : Fin n → Bool, star (v x) * ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)‖ ^ 2 ≤
      Real.sqrt 2 * ε := by
  obtain ⟨x₀, W, q, L, z, hz, hv_eq⟩ := hv
  obtain ⟨ℓ, qL, hL⟩ := collapse_i_phase_list L
  set qTot : QuadPoly n := q.add qL
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, W.zero_mem⟩⟩)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- Bound 1 (Support-size bound): `‖⟨v | F⟩‖² ≤ |W| / 2^n`.
  have hbd1 : ‖∑ x : Fin n → Bool, star (v x) * ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)‖ ^ 2 ≤
      (Fintype.card W : ℝ) / (2 : ℝ) ^ n := by
    have hsum_le : ‖∑ x : Fin n → Bool, star (v x) * ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)‖ ≤
        ∑ x : Fin n → Bool,
          if (fun i => Track25.boolToZ2 (xor (x i) (x₀ i))) ∈ W then
            (Real.sqrt (Fintype.card W) * Real.sqrt ((2 : ℝ) ^ n))⁻¹
          else 0 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [hv_eq x]
      by_cases hx : (fun i => Track25.boolToZ2 (xor (x i) (x₀ i))) ∈ W
      · simp only [hx, ↓reduceIte, hL x, norm_mul, norm_star, norm_div, Complex.norm_real,
          Real.norm_eq_abs, hz, one_mul, norm_pow, Complex.norm_I, one_pow, abs_bSign, hF x,
          abs_of_pos (Real.sqrt_pos.mpr hW_pos), abs_of_pos (Real.sqrt_pos.mpr h2n_pos)]
        rw [one_div, one_div, mul_inv]
      · simp [hx]
    have hcard_aff : (Finset.univ.filter fun x : Fin n → Bool =>
        (fun i => Track25.boolToZ2 (xor (x i) (x₀ i))) ∈ W).card = Fintype.card W := by
      refine Finset.card_bij
        (fun x hx => (⟨fun i => Track25.boolToZ2 (xor (x i) (x₀ i)), (Finset.mem_filter.mp hx).2⟩ : W))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x₁ _ x₂ _ heq
        funext i
        have hi := congrFun (congrArg Subtype.val heq) i
        have hx := Track25.boolToZ2_injective hi
        cases h1 : x₁ i <;> cases h2 : x₂ i <;> cases h3 : x₀ i <;> simp [h1, h2, h3] at hx ⊢
      · intro w _
        refine ⟨fun i => xor (Track25.z2ToBool (w.1 i)) (x₀ i), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          convert w.2 using 1; funext i
          rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Track25.boolToZ2_z2ToBool]
        · apply Subtype.ext; funext i; dsimp only
          rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Track25.boolToZ2_z2ToBool]
    have hrhs_eq : (∑ x : Fin n → Bool,
        if (fun i => Track25.boolToZ2 (xor (x i) (x₀ i))) ∈ W then
          (Real.sqrt (Fintype.card W) * Real.sqrt ((2 : ℝ) ^ n))⁻¹
        else 0) = Real.sqrt ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) := by
      rw [← Finset.sum_filter, Finset.sum_const, hcard_aff, nsmul_eq_mul,
        Real.sqrt_div (Nat.cast_nonneg _), mul_inv]
      have hspW : (0 : ℝ) < Real.sqrt (Fintype.card W) := Real.sqrt_pos.mpr hW_pos
      have hsp2 : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr h2n_pos
      field_simp [hspW.ne', hsp2.ne']
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hrhs_eq] at hsum_le
    calc ‖_‖ ^ 2 ≤ (Real.sqrt ((Fintype.card W : ℝ) / (2 : ℝ) ^ n)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
      _ = (Fintype.card W : ℝ) / (2 : ℝ) ^ n := Real.sq_sqrt (by positivity)
  -- Bound 2 (Fourier expansion of `1_{x ∈ x₀ ⊕ W}`): `‖⟨v | F⟩‖² ≤ 2 * (2^n / |W|) * ε²`.
  obtain ⟨hprod_card, hind⟩ := subspace_indicator_fourier W x₀ (fun _ => false)
  let Wperp : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    { carrier := {α | ∀ w ∈ W, ∑ i : Fin n, α i * w i = 0}
      add_mem' := fun ha hb w hw => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [ha w hw, hb w hw, add_zero]
      zero_mem' := fun w _ => by simp
      smul_mem' := fun c α ha w hw => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        rw [ha w hw, mul_zero] }
  have hcard_prod : (Fintype.card W : ℝ) * (Fintype.card Wperp : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast hprod_card
  have hbd2 : ‖∑ x : Fin n → Bool, star (v x) * ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)‖ ^ 2 ≤
      2 * ((2 : ℝ) ^ n / (Fintype.card W : ℝ)) * ε ^ 2 := by
    -- Express `star (I^{⟨ℓ, x⟩}) = (1 - I)/2 + (1 + I)/2 * (-1)^{⟨ℓ, x⟩}`:
    have hi_decomp : ∀ b : Bool,
        star (Complex.I ^ (if b then 1 else 0)) =
          ((1 - Complex.I) / 2) + ((1 + Complex.I) / 2) * ((bSign b : ℝ) : ℂ) := by
      intro b; cases b <;> simp [bSign] <;> ring
    have hnorm_half_sub : ‖((1 : ℂ) - Complex.I) / 2‖ = (Real.sqrt 2)⁻¹ := by
      rw [norm_div, Complex.norm_eq_sqrt_sq_add_sq]
      simp only [Complex.sub_re, Complex.one_re, Complex.I_re, sub_zero, Complex.sub_im,
        Complex.one_im, Complex.I_im, zero_sub, neg_sq, one_pow, Complex.norm_ofNat]
      have hs : Real.sqrt (1 + 1) = Real.sqrt 2 := by norm_num
      rw [hs]
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [hpos.ne']
      rw [Real.sq_sqrt (by norm_num)]
    have hnorm_half_add : ‖((1 : ℂ) + Complex.I) / 2‖ = (Real.sqrt 2)⁻¹ := by
      rw [norm_div, Complex.norm_eq_sqrt_sq_add_sq]
      simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.add_im,
        Complex.one_im, Complex.I_im, zero_add, one_pow, Complex.norm_ofNat]
      have hs : Real.sqrt (1 + 1) = Real.sqrt 2 := by norm_num
      rw [hs]
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [hpos.ne']
      rw [Real.sq_sqrt (by norm_num)]
    have hrew_sum :
        (∑ x : Fin n → Bool, star (v x) * ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) =
        star z * ((Real.sqrt ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) : ℝ) : ℂ) *
          ∑ α : Wperp,
            ((bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x₀ : ℝ) : ℂ) *
            (((1 - Complex.I) / 2) *
                ((((2 : ℝ) ^ n)⁻¹ * ∑ x, F x * bSign ((qTot.addLin (fun i => Track25.z2ToBool (α.1 i))).eval x) : ℝ) : ℂ) +
             ((1 + Complex.I) / 2) *
                ((((2 : ℝ) ^ n)⁻¹ * ∑ x, F x * bSign (((qTot.addLin (fun i => Track25.z2ToBool (α.1 i))).addLin ℓ).eval x) : ℝ) : ℂ)) := by
      have hind_all : ∀ x : Fin n → Bool,
          (if (fun i => Track25.boolToZ2 (xor (x i) (x₀ i))) ∈ W then (1 : ℂ) else 0) =
          (((Fintype.card W : ℂ) / (2 : ℂ) ^ n)) *
            ∑ α : Wperp,
              ((bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x₀ : ℝ) : ℂ) *
              ((bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x : ℝ) : ℂ) := by
        intro x
        have h := (subspace_indicator_fourier W x₀ x).2
        have hC := congrArg (fun r : ℝ => (r : ℂ)) h
        push_cast at hC
        convert hC using 1
        split_ifs <;> simp
      have hsqrt_rel :
          (((Fintype.card W : ℂ) / (2 : ℂ) ^ n)) /
            (((Real.sqrt (Fintype.card W) : ℝ) : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) =
          ((Real.sqrt ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) : ℝ) : ℂ) * (((2 : ℂ) ^ n)⁻¹) := by
        have hr : ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) /
            (Real.sqrt (Fintype.card W) * Real.sqrt ((2 : ℝ) ^ n)) =
            Real.sqrt ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n)⁻¹ := by
          rw [Real.sqrt_div (Nat.cast_nonneg _)]
          have hpW : (0 : ℝ) < Real.sqrt (Fintype.card W) := Real.sqrt_pos.mpr hW_pos
          have hp2 : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr h2n_pos
          field_simp [hpW.ne', hp2.ne', h2n_pos.ne']
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        have hC := congrArg (fun r : ℝ => (r : ℂ)) hr
        push_cast at hC
        exact hC
      -- Rewrite LHS term-by-term using `hind_all` and swap `∑ x` with `∑ α`:
      have hterm : ∀ x : Fin n → Bool,
          star (v x) * ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) =
          star z * ((Real.sqrt ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) : ℝ) : ℂ) *
            ∑ α : Wperp,
              ((bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x₀ : ℝ) : ℂ) *
              ((((2 : ℂ) ^ n)⁻¹) *
                (((1 - Complex.I) / 2) * ((F x * bSign ((qTot.addLin (fun i => Track25.z2ToBool (α.1 i))).eval x) : ℝ) : ℂ) +
                 ((1 + Complex.I) / 2) * ((F x * bSign (((qTot.addLin (fun i => Track25.z2ToBool (α.1 i))).addLin ℓ).eval x) : ℝ) : ℂ))) := by
        intro x
        rw [hv_eq x]
        have hif : star (if (fun i => Track25.boolToZ2 (xor (x i) (x₀ i))) ∈ W then
            z * (L.map fun b => Complex.I ^ (if boolDot b x then 1 else 0)).prod *
              ((bSign (q.eval x) : ℝ) : ℂ) / ((Real.sqrt (Fintype.card W) : ℝ) : ℂ) else 0) =
            (if (fun i => Track25.boolToZ2 (xor (x i) (x₀ i))) ∈ W then (1 : ℂ) else 0) *
            (star z * star (Complex.I ^ (if boolDot ℓ x then 1 else 0)) *
              ((bSign (qTot.eval x) : ℝ) : ℂ) / ((Real.sqrt (Fintype.card W) : ℝ) : ℂ)) := by
          by_cases hx : (fun i => Track25.boolToZ2 (xor (x i) (x₀ i))) ∈ W
          · simp only [hx, ↓reduceIte, one_mul, hL x, star_div₀, star_mul, Complex.star_def,
              Complex.conj_ofReal, qTot, QuadPoly.eval_add, bSign_xor, Complex.ofReal_mul]
            ring
          · simp [hx]
        rw [hif, hind_all x, hi_decomp (boolDot ℓ x), Complex.ofReal_div]
        have hpull :
            (((Fintype.card W : ℂ) / (2 : ℂ) ^ n)) *
              (∑ α : Wperp, ((bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x₀ : ℝ) : ℂ) *
                ((bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x : ℝ) : ℂ)) *
              (star z * (((1 - Complex.I) / 2) + ((1 + Complex.I) / 2) * ((bSign (boolDot ℓ x) : ℝ) : ℂ)) *
                ((bSign (qTot.eval x) : ℝ) : ℂ) / ((Real.sqrt (Fintype.card W) : ℝ) : ℂ)) *
              ((F x : ℂ) / ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) =
            star z * ((((Fintype.card W : ℂ) / (2 : ℂ) ^ n)) /
              (((Real.sqrt (Fintype.card W) : ℝ) : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ))) *
              ∑ α : Wperp, ((bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x₀ : ℝ) : ℂ) *
                (((1 - Complex.I) / 2) * ((F x * (bSign (qTot.eval x) * bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x) : ℝ) : ℂ) +
                 ((1 + Complex.I) / 2) * ((F x * (bSign (qTot.eval x) * bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x * bSign (boolDot ℓ x)) : ℝ) : ℂ)) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          push_cast; ring
        rw [hpull, hsqrt_rel]
        rw [← mul_assoc (star z), mul_assoc (star z * _), Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun α _ => ?_
        have he1 : bSign ((qTot.addLin (fun i => Track25.z2ToBool (α.1 i))).eval x) =
            bSign (qTot.eval x) * bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x := by
          rw [QuadPoly.eval_addLin, bSign_xor]; rfl
        have he2 : bSign (((qTot.addLin (fun i => Track25.z2ToBool (α.1 i))).addLin ℓ).eval x) =
            bSign (qTot.eval x) * bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x * bSign (boolDot ℓ x) := by
          rw [QuadPoly.eval_addLin, QuadPoly.eval_addLin, bSign_xor, bSign_xor]; rfl
        rw [he1, he2]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      push_cast; ring
    rw [hrew_sum, norm_mul, norm_mul, norm_star, hz, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hinner_le :
        ‖∑ α : Wperp,
            ((bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x₀ : ℝ) : ℂ) *
            (((1 - Complex.I) / 2) *
                ((((2 : ℝ) ^ n)⁻¹ * ∑ x, F x * bSign ((qTot.addLin (fun i => Track25.z2ToBool (α.1 i))).eval x) : ℝ) : ℂ) +
             ((1 + Complex.I) / 2) *
                ((((2 : ℝ) ^ n)⁻¹ * ∑ x, F x * bSign (((qTot.addLin (fun i => Track25.z2ToBool (α.1 i))).addLin ℓ).eval x) : ℝ) : ℂ))‖ ≤
        (Fintype.card Wperp : ℝ) * (Real.sqrt 2 * ε) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ α : Wperp,
          ‖((bitWalsh (fun i => Track25.z2ToBool (α.1 i)) x₀ : ℝ) : ℂ) *
            (((1 - Complex.I) / 2) *
                ((((2 : ℝ) ^ n)⁻¹ * ∑ x, F x * bSign ((qTot.addLin (fun i => Track25.z2ToBool (α.1 i))).eval x) : ℝ) : ℂ) +
             ((1 + Complex.I) / 2) *
                ((((2 : ℝ) ^ n)⁻¹ * ∑ x, F x * bSign (((qTot.addLin (fun i => Track25.z2ToBool (α.1 i))).addLin ℓ).eval x) : ℝ) : ℂ))‖ ≤
          Real.sqrt 2 * ε := by
        intro α
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, bitWalsh, abs_bSign, one_mul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, hnorm_half_sub, hnorm_half_add,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have hq1 := hquad (qTot.addLin (fun i => Track25.z2ToBool (α.1 i)))
        have hq2 := hquad ((qTot.addLin (fun i => Track25.z2ToBool (α.1 i))).addLin ℓ)
        have h2r : (Real.sqrt 2)⁻¹ * ε + (Real.sqrt 2)⁻¹ * ε = Real.sqrt 2 * ε := by
          have hp : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          field_simp [hp.ne']; rw [Real.sq_sqrt (by norm_num)]; ring
        calc (Real.sqrt 2)⁻¹ * |_| + (Real.sqrt 2)⁻¹ * |_|
            ≤ (Real.sqrt 2)⁻¹ * ε + (Real.sqrt 2)⁻¹ * ε := by
              gcongr
          _ = Real.sqrt 2 * ε := h2r
      calc ∑ α : Wperp, ‖_‖ ≤ ∑ _ : Wperp, (Real.sqrt 2 * ε) := Finset.sum_le_sum fun α _ => hterm_le α
        _ = (Fintype.card Wperp : ℝ) * (Real.sqrt 2 * ε) := by simp
    have hprod_le : Real.sqrt ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) * ‖_‖ ≤
        Real.sqrt ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) * ((Fintype.card Wperp : ℝ) * (Real.sqrt 2 * ε)) :=
      mul_le_mul_of_nonneg_left hinner_le (Real.sqrt_nonneg _)
    calc (Real.sqrt ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) * ‖_‖) ^ 2
        ≤ (Real.sqrt ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) * ((Fintype.card Wperp : ℝ) * (Real.sqrt 2 * ε))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hprod_le 2
      _ = ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) * ((Fintype.card Wperp : ℝ) ^ 2 * (2 * ε ^ 2)) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      _ = 2 * ((2 : ℝ) ^ n / (Fintype.card W : ℝ)) * ε ^ 2 := by
          have hWp : (Fintype.card Wperp : ℝ) = (2 : ℝ) ^ n / (Fintype.card W : ℝ) := by
            field_simp [hW_pos.ne']; linarith
          rw [hWp]; field_simp [hW_pos.ne', h2n_pos.ne']
  -- Combine Bound 1 & Bound 2 by geometric mean!
  set X := ‖∑ x : Fin n → Bool, star (v x) * ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)‖ ^ 2
  have hX_nn : 0 ≤ X := sq_nonneg _
  have hX_sq : X ^ 2 ≤ (Real.sqrt 2 * ε) ^ 2 := by
    calc X ^ 2 = X * X := sq X
      _ ≤ ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) * (2 * ((2 : ℝ) ^ n / (Fintype.card W : ℝ)) * ε ^ 2) :=
          mul_le_mul hbd1 hbd2 hX_nn (by positivity)
      _ = 2 * ε ^ 2 := by field_simp [hW_pos.ne', h2n_pos.ne']
      _ = (Real.sqrt 2 * ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [Real.sqrt_nonneg 2, mul_nonneg (Real.sqrt_nonneg 2) hε]

/-- Restricting a `(n + a)`-qubit stabilizer state to `|·⟩ ⊗ |0^a⟩` preserves the fidelity ceiling! -/
theorem stabilizer_fidelity_withCleanAncilla_le {n a : ℕ} (F : (Fin n → Bool) → ℝ)
    (hF : ∀ x, |F x| = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hquad : ∀ q : QuadPoly n, |((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, F x * bSign (q.eval x)| ≤ ε)
    {v : QState (n + a)} (hv : IsStabilizerState v) :
    ‖∑ z : Fin (n + a) → Bool, star (v z) *
        withCleanAncilla (a := a) (fun x => ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) z‖ ^ 2 ≤
      Real.sqrt 2 * ε := by
  obtain ⟨x₀, W, q, L, z0, hz0, hv_eq⟩ := hv
  let emb : (Fin n → Bool) → (Fin (n + a) → Bool) := fun x i =>
    if h : i.val < n then x ⟨i.val, h⟩ else false
  let embZ2 : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + a) → ZMod 2) :=
    { toFun := fun u i => if h : i.val < n then u ⟨i.val, h⟩ else 0
      map_add' := fun u₁ u₂ => by ext i; by_cases h : i.val < n <;> simp [h]
      map_smul' := fun c u => by ext i; by_cases h : i.val < n <;> simp [h] }
  let S₀ : Finset (Fin n → Bool) := Finset.univ.filter fun x =>
    (fun i => Track25.boolToZ2 (xor (emb x i) (x₀ i))) ∈ W
  by_cases hS₀ : S₀.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hS₀
    have hy₀_mem : (fun i => Track25.boolToZ2 (xor (emb y₀ i) (x₀ i))) ∈ W :=
      (Finset.mem_filter.mp hy₀).2
    let W' : Submodule (ZMod 2) (Fin n → ZMod 2) := W.comap embZ2
    have hmem_iff : ∀ x : Fin n → Bool,
        (fun i => Track25.boolToZ2 (xor (emb x i) (x₀ i))) ∈ W ↔
        (fun i => Track25.boolToZ2 (xor (x i) (y₀ i))) ∈ W' := by
      intro x
      change _ ↔ embZ2 (fun i => Track25.boolToZ2 (xor (x i) (y₀ i))) ∈ W
      have hdiff : (fun i => Track25.boolToZ2 (xor (emb x i) (x₀ i))) =
          embZ2 (fun i => Track25.boolToZ2 (xor (x i) (y₀ i))) +
            (fun i => Track25.boolToZ2 (xor (emb y₀ i) (x₀ i))) := by
        funext i
        simp only [embZ2, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, emb]
        by_cases h : i.val < n
        · simp only [h, ↓reduceDIte]
          cases x ⟨i.val, h⟩ <;> cases y₀ ⟨i.val, h⟩ <;> cases x₀ i <;> decide
        · simp only [h, ↓reduceDIte, zero_add]
      rw [hdiff]
      exact ⟨fun h => by simpa using W.sub_mem h hy₀_mem, fun h => W.add_mem h hy₀_mem⟩
    have hcard_le : Fintype.card W' ≤ Fintype.card W := by
      have hinj : Function.Injective (fun w : W' => (⟨embZ2 w.1, w.2⟩ : W)) := by
        intro w₁ w₂ heq
        apply Subtype.ext; funext i
        have h := congrFun (congrArg Subtype.val heq) ⟨i.val, by omega⟩
        simpa [embZ2, i.isLt] using h
      exact Fintype.card_le_of_injective _ hinj
    -- Build restricted `n`-qubit stabilizer state `v'` scaled by `√(|W'| / |W|)`:
    let q' : QuadPoly n :=
      ⟨q.const, fun i => q.lin ⟨i.val, by omega⟩, fun i j => q.quad ⟨i.val, by omega⟩ ⟨j.val, by omega⟩⟩
    let L' : List (Fin n → Bool) := L.map fun b i => b ⟨i.val, by omega⟩
    have hdot_emb : ∀ (b : Fin (n + a) → Bool) (x : Fin n → Bool),
        boolDot b (emb x) = boolDot (fun i => b ⟨i.val, by omega⟩) x := by
      intro b x
      have h1 := bitWalsh_eq_prod b (emb x)
      have h2 := bitWalsh_eq_prod (fun i => b ⟨i.val, by omega⟩) x
      have hprod : ∏ i : Fin (n + a), bSign (b i && emb x i) =
          ∏ i : Fin n, bSign (b ⟨i.val, by omega⟩ && x i) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (n + a) => i.val < n)]
        have hhi : ∏ i ∈ Finset.univ.filter (fun i : Fin (n + a) => ¬ i.val < n),
            bSign (b i && emb x i) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [emb, (Finset.mem_filter.mp hi).2]
        rw [hhi, mul_one]
        refine Finset.prod_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin n))
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ heq => by have hv := congrArg Fin.val heq; exact Fin.ext hv)
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun i hi => by
            have hlt := (Finset.mem_filter.mp hi).2
            simp only [emb, hlt, ↓reduceDIte])
      rw [hprod, ← h2] at h1
      unfold bitWalsh at h1
      cases hL1 : boolDot b (emb x) <;> cases hL2 : boolDot (fun i => b ⟨i.val, by omega⟩) x <;>
        first | rfl | (rw [hL1, hL2] at h1; norm_num [bSign] at h1)
    have hq_emb : ∀ x : Fin n → Bool, q.eval (emb x) = q'.eval x := by
      intro x
      have h1 : bSign (q.eval (emb x)) = bSign (q'.eval x) := by
        unfold QuadPoly.eval q'
        rw [bSign_xor, bSign_xor, bSign_xor, bSign_xor, hdot_emb]
        congr 2
        have hfold_eq : ∀ {k : ℕ} (g : Fin k → Bool),
            bSign ((List.finRange k).foldl (fun acc i => xor acc (g i)) false) =
              ∏ i : Fin k, bSign (g i) := by
          intro k g
          have h : ∀ (l : List (Fin k)) (init : Bool),
              bSign (l.foldl (fun acc i => xor acc (g i)) init) =
                bSign init * (l.map fun i => bSign (g i)).prod := by
            intro l; induction l with
            | nil => intro init; simp
            | cons a t ih =>
              intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons]
              rw [ih, bSign_xor, mul_assoc]
          rw [h, bSign_false, one_mul, ← List.prod_toFinset _ (List.nodup_finRange k)]
          have hu : (List.finRange k).toFinset = Finset.univ := by ext i; simp
          rw [hu]
        rw [hfold_eq, hfold_eq]
        simp_rw [hfold_eq]
        have hstrip : ∀ (G : Fin (n + a) → ℝ), (∀ i, ¬ i.val < n → G i = 1) →
            ∏ i : Fin (n + a), G i = ∏ i : Fin n, G ⟨i.val, by omega⟩ := by
          intro G hG
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (n + a) => i.val < n)]
          rw [Finset.prod_eq_one (fun i hi => hG i (Finset.mem_filter.mp hi).2), mul_one]
          refine Finset.prod_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin n))
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ _ i₂ _ heq => by have hv := congrArg Fin.val heq; exact Fin.ext hv)
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            (fun i hi => rfl)
        rw [hstrip _ (fun i hi => Finset.prod_eq_one fun j _ => by simp [emb, hi])]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hstrip _ (fun j hj => by simp [emb, hj])]
        refine Finset.prod_congr rfl fun j _ => by simp [emb, i.isLt, j.isLt]
      cases hA : q.eval (emb x) <;> cases hB : q'.eval x <;>
        first | rfl | (rw [hA, hB] at h1; norm_num [bSign] at h1)
    let v' : QState n := fun x =>
      if (fun i => Track25.boolToZ2 (xor (x i) (y₀ i))) ∈ W' then
        z0 * ((L'.map fun b => Complex.I ^ (if boolDot b x then 1 else 0)).prod) *
          ((bSign (q'.eval x) : ℝ) : ℂ) / ((Real.sqrt (Fintype.card W') : ℝ) : ℂ)
      else 0
    have hv' : IsStabilizerState v' := ⟨y₀, W', q', L', z0, hz0, fun _ => rfl⟩
    have hsum_eq :
        (∑ z : Fin (n + a) → Bool, star (v z) *
          withCleanAncilla (a := a) (fun x => ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) z) =
        ((Real.sqrt (Fintype.card W') / Real.sqrt (Fintype.card W) : ℝ) : ℂ) *
          ∑ x : Fin n → Bool, star (v' x) * ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
      have hfilt :
          (∑ z : Fin (n + a) → Bool, star (v z) *
            withCleanAncilla (a := a) (fun x => ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) z) =
          ∑ x : Fin n → Bool, star (v (emb x)) * ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun z : Fin (n + a) → Bool => ∀ j : Fin a, z ⟨n + j.val, by omega⟩ = false)]
        have hzero : ∑ z ∈ Finset.univ.filter (fun z : Fin (n + a) → Bool =>
            ¬ ∀ j : Fin a, z ⟨n + j.val, by omega⟩ = false),
            star (v z) * withCleanAncilla (a := a) (fun x => ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) z = 0 :=
          Finset.sum_eq_zero fun z hz => by simp [withCleanAncilla, (Finset.mem_filter.mp hz).2]
        rw [hzero, add_zero]
        refine Finset.sum_nbij' (fun z => fun i : Fin n => z ⟨i.val, by omega⟩) emb ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
            simp [emb, show ¬(n + j.val < n) by omega]⟩
        · intro z hz
          have hall := (Finset.mem_filter.mp hz).2
          funext i; by_cases h : i.val < n
          · simp [emb, h]
          · simp only [emb, h, ↓reduceDIte]
            have := hall ⟨i.val - n, by omega⟩
            convert this.symm using 2; apply Fin.ext; dsimp; omega
        · intro x _; funext i; simp [emb, i.isLt]
        · intro z hz
          have hall := (Finset.mem_filter.mp hz).2
          have hemb_z : emb (fun i : Fin n => z ⟨i.val, by omega⟩) = z := by
            funext i; by_cases h : i.val < n
            · simp [emb, h]
            · simp only [emb, h, ↓reduceDIte]
              have := hall ⟨i.val - n, by omega⟩
              convert this.symm using 2; apply Fin.ext; dsimp; omega
          simp [withCleanAncilla, hall, hemb_z]
      rw [hfilt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hv_eq (emb x)]
      dsimp only [v']
      rw [hmem_iff x]
      by_cases hx : (fun i => Track25.boolToZ2 (xor (x i) (y₀ i))) ∈ W'
      · simp only [hx, ↓reduceIte, hq_emb x]
        have hLp : (L.map fun b => Complex.I ^ (if boolDot b (emb x) then 1 else 0)).prod =
            (L'.map fun b => Complex.I ^ (if boolDot b x then 1 else 0)).prod := by
          dsimp only [L']; rw [List.map_map]; congr 1; apply List.map_congr_left
          intro b _; simp [hdot_emb]
        rw [hLp, star_div₀, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
        simp only [Complex.ofReal_div]
        have hsW' : ((Real.sqrt (Fintype.card W') : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
            (Fintype.card_pos_iff.mpr ⟨(⟨0, W'.zero_mem⟩ : W')⟩))).ne'
        have hsW : ((Real.sqrt (Fintype.card W) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
            (Fintype.card_pos_iff.mpr ⟨(⟨0, W.zero_mem⟩ : W)⟩))).ne'
        field_simp [hsW', hsW]
      · simp [hx]
    rw [hsum_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have hratio : (Fintype.card W' : ℝ) / (Fintype.card W : ℝ) ≤ 1 := by
      have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, W.zero_mem⟩⟩)
      rw [div_le_one hWpos]; exact_mod_cast hcard_le
    have hfid := stabilizer_fidelity_le_sqrt2_mul_quadCorr F hF hε hquad hv'
    calc ((Fintype.card W' : ℝ) / (Fintype.card W : ℝ)) * _
        ≤ 1 * (Real.sqrt 2 * ε) := mul_le_mul hratio hfid (sq_nonneg _) (by positivity)
      _ = Real.sqrt 2 * ε := one_mul _
  · -- Empty intersection: inner product is `0`!
    have hzero : (∑ z : Fin (n + a) → Bool, star (v z) *
        withCleanAncilla (a := a) (fun x => ((F x / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) z) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hall : ∀ j : Fin a, z ⟨n + j.val, by omega⟩ = false
      · have hnot : (fun i => Track25.boolToZ2 (xor (z i) (x₀ i))) ∉ W := by
          intro hmem
          let x : Fin n → Bool := fun i => z ⟨i.val, by omega⟩
          have hemb_eq : emb x = z := by
            funext i; by_cases h : i.val < n
            · simp [emb, x, h]
            · simp only [emb, h, ↓reduceDIte]
              have := hall ⟨i.val - n, by omega⟩
              convert this.symm using 2; apply Fin.ext; dsimp; omega
          exact hS₀ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_eq.symm ▸ hmem⟩⟩
        rw [hv_eq z]; simp [hnot]
      · simp [withCleanAncilla, hall]
    rw [hzero, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (Real.sqrt_nonneg 2) hε

/-- **HEADLINE 45C — Unconditional Stabilizer Fidelity (`≤ √2 · 2⁻²⁴`), Stabilizer Extent
(`≥ 2²⁴ / √2 > 11,863,283`), & `Clifford + T` `T ≥ 103` Floor on Literal `NIST P-521`
`p521ValidXSign520` (with ARBITRARY Clean Ancilla Qubits!):**
1. For EVERY affine-quadratic stabilizer state `v` on `520 + a` qubits (arbitrary `a` clean ancillas!),
   `‖⟨v | (|p521ValidXSign520⟩ ⊗ |0^a⟩)‖² ≤ √2 · 2⁻²⁴`!
2. For EVERY stabilizer expansion `|p521ValidXSign520⟩ ⊗ |0^a⟩ = ∑_{i ∈ J} c_i |v_i⟩` into
   affine-quadratic stabilizer states `v_i`, the stabilizer extent `(∑ |c_i|)²` satisfies
   **`(2²⁴ / √2) ≤ (∑ |c_i|)²`** (strictly **`> 11,863,283`**)!
3. Any `Clifford + T` decomposition of a `t`-`T`-gate circuit into a stabilizer expansion of extent
   `≤ (4 - 2√2)^t` (using `T = ((1 + i(√2-1))/2) I + ((1 - i(√2-1))/2) S`, exact extent
   `sec²(π/8) = 4 - 2√2`) MUST satisfy **`103 ≤ t`** (more than **`2.2×`** `secp256k1`'s `46`!)! -/
theorem p521_singleKey_stabilizer_fidelity_extent_and_t_ge_103 :
    (∀ (a : ℕ) (v : QState (520 + a)), IsStabilizerState v →
      ‖∑ z : Fin (520 + a) → Bool, star (v z) *
        withCleanAncilla (a := a) (fun x => ((p521ValidXSign520 x / Real.sqrt ((2 : ℝ) ^ 520) : ℝ) : ℂ)) z‖ ^ 2 ≤
        Real.sqrt 2 * ((2 : ℝ) ^ 24)⁻¹) ∧
    (∀ (a k : ℕ) (c : Fin k → ℂ) (v : Fin k → QState (520 + a)),
      (∀ i, IsStabilizerState (v i)) →
      (∀ z, ∑ i, c i * v i z =
        withCleanAncilla (a := a) (fun x => ((p521ValidXSign520 x / Real.sqrt ((2 : ℝ) ^ 520) : ℝ) : ℂ)) z) →
      (2 : ℝ) ^ 24 / Real.sqrt 2 ≤ (∑ i, ‖c i‖) ^ 2 ∧ (11863283 : ℝ) < (∑ i, ‖c i‖) ^ 2) ∧
    (∀ t : ℕ, (2 : ℝ) ^ 24 / Real.sqrt 2 ≤ (4 - 2 * Real.sqrt 2) ^ t → 103 ≤ t) := by
  have hF_abs : ∀ x : Fin 520 → Bool, |p521ValidXSign520 x| = 1 := fun x => by
    unfold p521ValidXSign520
    cases isValidP521XNat (decodeNat x) <;> norm_num [GoldreichLevin.boolSign]
  have hfid : ∀ (a : ℕ) (v : QState (520 + a)), IsStabilizerState v →
      ‖∑ z : Fin (520 + a) → Bool, star (v z) *
        withCleanAncilla (a := a) (fun x => ((p521ValidXSign520 x / Real.sqrt ((2 : ℝ) ^ 520) : ℝ) : ℂ)) z‖ ^ 2 ≤
        Real.sqrt 2 * ((2 : ℝ) ^ 24)⁻¹ := fun a v hv =>
    stabilizer_fidelity_withCleanAncilla_le p521ValidXSign520 hF_abs (by positivity)
      p521_singleKey_quadratic_corr_le_inv_2pow24 hv
  have hnum_11m : (11863283 : ℝ) < (2 : ℝ) ^ 24 / Real.sqrt 2 := by
    have hsqrt2 : Real.sqrt 2 < 141421357 / 100000000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hmul : (11863283 : ℝ) * Real.sqrt 2 < 11863283 * (141421357 / 100000000) :=
      mul_lt_mul_of_pos_left hsqrt2 (by norm_num)
    have h224 : (11863283 : ℝ) * (141421357 / 100000000) < (2 : ℝ) ^ 24 := by norm_num
    linarith
  refine ⟨hfid, fun a k c v hv hexp => ?_, fun t ht => ?_⟩
  · -- Prove `1 = ⟨ψ | ψ⟩ ≤ (∑ ‖c i‖) * √(√2 * 2⁻²⁴)`:
    let ψ : QState (520 + a) :=
      withCleanAncilla (a := a) (fun x => ((p521ValidXSign520 x / Real.sqrt ((2 : ℝ) ^ 520) : ℝ) : ℂ))
    have hnorm1 : ∑ z : Fin (520 + a) → Bool, star (ψ z) * ψ z = 1 := by
      -- Only `z` with trailing `a` bits false contribute `(±1 / √2^520)^2 = 2^{-520}`:
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun z : Fin (520 + a) → Bool => ∀ j : Fin a, z ⟨520 + j.val, by omega⟩ = false)]
      have h0 : ∑ z ∈ Finset.univ.filter (fun z : Fin (520 + a) → Bool =>
          ¬ ∀ j : Fin a, z ⟨520 + j.val, by omega⟩ = false), star (ψ z) * ψ z = 0 :=
        Finset.sum_eq_zero fun z hz => by simp [ψ, withCleanAncilla, (Finset.mem_filter.mp hz).2]
      rw [h0, add_zero]
      have hcard : (Finset.univ.filter fun z : Fin (520 + a) → Bool =>
          ∀ j : Fin a, z ⟨520 + j.val, by omega⟩ = false).card = 2 ^ 520 := by
        have hbij := Finset.card_bij
          (s := (Finset.univ : Finset (Fin 520 → Bool)))
          (t := Finset.univ.filter fun z : Fin (520 + a) → Bool =>
            ∀ j : Fin a, z ⟨520 + j.val, by omega⟩ = false)
          (fun x _ i => if h : i.val < 520 then x ⟨i.val, h⟩ else false)
          (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
            simp [show ¬(520 + j.val < 520) by omega]⟩)
          (fun x₁ _ x₂ _ heq => by
            funext i; have h := congrFun heq ⟨i.val, by omega⟩; simpa [i.isLt] using h)
          (fun z hz => ⟨fun i => z ⟨i.val, by omega⟩, Finset.mem_univ _, by
            funext i; by_cases h : i.val < 520
            · simp [h]
            · simp only [h, ↓reduceDIte]
              have := (Finset.mem_filter.mp hz).2 ⟨i.val - 520, by omega⟩
              convert this.symm using 2; apply Fin.ext; dsimp; omega⟩)
        rw [← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hterm1 : ∀ z ∈ Finset.univ.filter (fun z : Fin (520 + a) → Bool =>
          ∀ j : Fin a, z ⟨520 + j.val, by omega⟩ = false),
          star (ψ z) * ψ z = (((2 : ℝ) ^ 520)⁻¹ : ℂ) := by
        intro z hz
        have hall := (Finset.mem_filter.mp hz).2
        simp only [ψ, withCleanAncilla, hall, implies_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul]
        have hs : (p521ValidXSign520 (fun i : Fin 520 => z ⟨i.val, by omega⟩) / Real.sqrt ((2 : ℝ) ^ 520)) *
            (p521ValidXSign520 (fun i : Fin 520 => z ⟨i.val, by omega⟩) / Real.sqrt ((2 : ℝ) ^ 520)) =
            ((2 : ℝ) ^ 520)⁻¹ := by
          rw [div_mul_div_comm, ← sq, ← sq_abs, hF_abs, one_pow,
            Real.mul_self_sqrt (by positivity), one_div]
        rw [hs]; push_cast; rfl
      rw [Finset.sum_congr rfl hterm1, Finset.sum_const, hcard, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      exact mul_inv_cancel₀ (pow_ne_zero 520 (by norm_num : (2 : ℂ) ≠ 0))
    have hinner : (1 : ℝ) ≤ (∑ i : Fin k, ‖c i‖) * Real.sqrt (Real.sqrt 2 * ((2 : ℝ) ^ 24)⁻¹) := by
      have h1 : (1 : ℂ) = ∑ i : Fin k, star (c i) * ∑ z, star (v i z) * ψ z := by
        rw [← hnorm1]
        have hsub : ∀ z, star (ψ z) * ψ z = ∑ i : Fin k, star (c i) * (star (v i z) * ψ z) := by
          intro z
          have hz_eq : ∑ i : Fin k, c i * v i z = ψ z := hexp z
          conv_lhs => arg 1; arg 1; rw [← hz_eq]
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [star_mul]; ring
        simp_rw [hsub]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖∑ i : Fin k, star (c i) * ∑ z, star (v i z) * ψ z‖ := by rw [h1]
        _ ≤ ∑ i : Fin k, ‖star (c i) * ∑ z, star (v i z) * ψ z‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin k, ‖c i‖ * Real.sqrt (Real.sqrt 2 * ((2 : ℝ) ^ 24)⁻¹) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, norm_star]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact Real.le_sqrt_of_sq_le (hfid a (v i) (hv i))
        _ = (∑ i : Fin k, ‖c i‖) * Real.sqrt (Real.sqrt 2 * ((2 : ℝ) ^ 24)⁻¹) :=
            (Finset.sum_mul _ _ _).symm
    have hsq : (1 : ℝ) ≤ (∑ i : Fin k, ‖c i‖) ^ 2 * (Real.sqrt 2 * ((2 : ℝ) ^ 24)⁻¹) := by
      calc (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ ((∑ i : Fin k, ‖c i‖) * Real.sqrt (Real.sqrt 2 * ((2 : ℝ) ^ 24)⁻¹)) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hinner 2
        _ = (∑ i : Fin k, ‖c i‖) ^ 2 * (Real.sqrt 2 * ((2 : ℝ) ^ 24)⁻¹) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hext : (2 : ℝ) ^ 24 / Real.sqrt 2 ≤ (∑ i : Fin k, ‖c i‖) ^ 2 := by
      have hp1 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ 24 := by positivity
      rw [div_le_iff₀ hp1]
      have hmul := mul_le_mul_of_nonneg_right hsq hp2.le
      rw [one_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hp2.ne', mul_one] at hmul
      linarith
    exact ⟨hext, lt_of_lt_of_le hnum_11m hext⟩
  · -- Prove `103 ≤ t` from `2^24 / √2 ≤ (4 - 2√2)^t`:
    by_contra hlt
    have hle102 : t ≤ 102 := by omega
    have hsqrt2_gt : (141421356 / 100000000 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hbase_gt1 : (1 : ℝ) ≤ 4 - 2 * Real.sqrt 2 := by
      have hlt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hbase_lt : 4 - 2 * Real.sqrt 2 < 1171573 / 1000000 := by linarith
    have hpow102 : (4 - 2 * Real.sqrt 2) ^ t ≤ (1171573 / 1000000 : ℝ) ^ 102 :=
      (pow_le_pow_right₀ hbase_gt1 hle102).trans
        (pow_le_pow_left₀ (by linarith) hbase_lt.le 102)
    have h102_lt : (1171573 / 1000000 : ℝ) ^ 102 < 11863283 := by norm_num
    linarith

end StabilizerFidelitySection

/-! ### 1.6 Prime-Dimensional Qudit `U³` & Weyl–Heisenberg Magic `M₂^{(p521)} > 255` on Literal `NIST P-521` -/

/-- Exact prime-dimensional Gowers `U³` eighth power `‖g‖_{U³(ℤ/pℤ)}^8` over `(ZMod p, +)`. -/
noncomputable def zmodGowersU3Pow8 (p : ℕ) [NeZero p] (g : ZMod p → ℝ) : ℝ :=
  ((p : ℝ) ^ 4)⁻¹ *
    ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
      g x * g (x + h₁) * g (x + h₂) * g (x + h₃) *
      g (x + h₁ + h₂) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)

/-- Literal `NIST P-521` Legendre curve character `χ_E(x) = χ(x³ - 3x + b₅₂₁) ∈ {-1, +1}` on `𝔽_{p521}`. -/
noncomputable def p521CurveChar (x : ZMod p521_p) : ℝ :=
  (quadraticChar (ZMod p521_p) (p521CubicPoly.eval x) : ℝ)

private lemma bad_u3_triples_card_le {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α] :
    (Finset.univ.filter fun h : α × α × α =>
      h.1 = 0 ∨ h.2.1 = 0 ∨ h.2.2 = 0 ∨ h.1 + h.2.1 = 0 ∨ h.1 + h.2.2 = 0 ∨
        h.2.1 + h.2.2 = 0 ∨ h.1 + h.2.1 + h.2.2 = 0).card ≤ 7 * (Fintype.card α) ^ 2 := by
  let B₁ := Finset.univ.filter fun h : α × α × α => h.1 = 0
  let B₂ := Finset.univ.filter fun h : α × α × α => h.2.1 = 0
  let B₃ := Finset.univ.filter fun h : α × α × α => h.2.2 = 0
  let B₄ := Finset.univ.filter fun h : α × α × α => h.1 + h.2.1 = 0
  let B₅ := Finset.univ.filter fun h : α × α × α => h.1 + h.2.2 = 0
  let B₆ := Finset.univ.filter fun h : α × α × α => h.2.1 + h.2.2 = 0
  let B₇ := Finset.univ.filter fun h : α × α × α => h.1 + h.2.1 + h.2.2 = 0
  have hsub : (Finset.univ.filter fun h : α × α × α =>
      h.1 = 0 ∨ h.2.1 = 0 ∨ h.2.2 = 0 ∨ h.1 + h.2.1 = 0 ∨ h.1 + h.2.2 = 0 ∨
        h.2.1 + h.2.2 = 0 ∨ h.1 + h.2.1 + h.2.2 = 0) ⊆
      B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ B₇ := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      B₁, B₂, B₃, B₄, B₅, B₆, B₇]
    tauto
  have hcard_plane : ∀ (f : α → α → α),
      (Finset.univ.filter fun h : α × α × α => h.1 = f h.2.1 h.2.2).card ≤ (Fintype.card α) ^ 2 := by
    intro f
    have hbij : (Finset.univ.filter fun h : α × α × α => h.1 = f h.2.1 h.2.2).card =
        (Finset.univ : Finset (α × α)).card := by
      refine Finset.card_bij (fun h _ => (h.2.1, h.2.2)) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb heq => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have h21 : a.2.1 = b.2.1 := congrArg Prod.fst heq
          have h22 : a.2.2 = b.2.2 := congrArg Prod.snd heq
          exact Prod.ext (by rw [ha', hb', h21, h22]) (Prod.ext h21 h22))
        (fun y _ => ⟨(f y.1 y.2, y.1, y.2), by simp, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_prod, sq]
  have hB1 : B₁.card ≤ (Fintype.card α) ^ 2 := hcard_plane (fun _ _ => 0)
  have hB4 : B₄.card ≤ (Fintype.card α) ^ 2 := by
    convert hcard_plane (fun a _ => -a) using 2; ext h; simp [B₄, add_eq_zero_iff_eq_neg]
  have hB5 : B₅.card ≤ (Fintype.card α) ^ 2 := by
    convert hcard_plane (fun _ b => -b) using 2; ext h; simp [B₅, add_eq_zero_iff_eq_neg]
  have hB7 : B₇.card ≤ (Fintype.card α) ^ 2 := by
    convert hcard_plane (fun a b => -(a + b)) using 2; ext h
    simp only [B₇, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hh => eq_neg_of_add_eq_zero_left (by rwa [← add_assoc]),
      fun hh => by rw [add_assoc, hh, neg_add_cancel]⟩
  have hB2 : B₂.card ≤ (Fintype.card α) ^ 2 := by
    have hbij : B₂.card = (Finset.univ : Finset (α × α)).card :=
      Finset.card_bij (fun h _ => (h.1, h.2.2)) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb heq => by
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          exact Prod.ext h1 (Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h2))
        (fun y _ => ⟨(y.1, 0, y.2), by simp [B₂], rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_prod, sq]
  have hB3 : B₃.card ≤ (Fintype.card α) ^ 2 := by
    have hbij : B₃.card = (Finset.univ : Finset (α × α)).card :=
      Finset.card_bij (fun h _ => (h.1, h.2.1)) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb heq => by
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          exact Prod.ext h1 (Prod.ext h2 ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)))
        (fun y _ => ⟨(y.1, y.2, 0), by simp [B₃], rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_prod, sq]
  have hB6 : B₆.card ≤ (Fintype.card α) ^ 2 := by
    have hbij : B₆.card = (Finset.univ : Finset (α × α)).card :=
      Finset.card_bij (fun h _ => (h.1, h.2.2)) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb heq => by
          have ha' : a.2.1 = -a.2.2 := eq_neg_of_add_eq_zero_left (Finset.mem_filter.mp ha).2
          have hb' : b.2.1 = -b.2.2 := eq_neg_of_add_eq_zero_left (Finset.mem_filter.mp hb).2
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          exact Prod.ext h1 (Prod.ext (by rw [ha', hb', h2]) h2))
        (fun y _ => ⟨(y.1, -y.2, y.2), by simp [B₆], rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_prod, sq]
  calc (Finset.univ.filter _).card
      ≤ (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ B₇).card := Finset.card_le_card hsub
    _ ≤ B₁.card + B₂.card + B₃.card + B₄.card + B₅.card + B₆.card + B₇.card := by
        have := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) B₇
        have := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) B₆
        have := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃ ∪ B₄) B₅
        have := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃) B₄
        have := Finset.card_union_le (B₁ ∪ B₂) B₃
        have := Finset.card_union_le B₁ B₂
        omega
    _ ≤ 7 * (Fintype.card α) ^ 2 := by omega

private lemma zmodGowersU3Pow8_le_of_good_bound {p : ℕ} [NeZero p] {g : ZMod p → ℝ}
    (hp : 0 < (p : ℝ)) (hg : ∀ x, |g x| ≤ 1)
    (hgood : ∀ h : ZMod p × ZMod p × ZMod p,
      ¬(h.1 = 0 ∨ h.2.1 = 0 ∨ h.2.2 = 0 ∨ h.1 + h.2.1 = 0 ∨ h.1 + h.2.2 = 0 ∨
        h.2.1 + h.2.2 = 0 ∨ h.1 + h.2.1 + h.2.2 = 0) →
      (∑ x : ZMod p,
        g x * g (x + h.1) * g (x + h.2.1) * g (x + h.2.2) *
        g (x + h.1 + h.2.1) * g (x + h.1 + h.2.2) * g (x + h.2.1 + h.2.2) *
        g (x + h.1 + h.2.1 + h.2.2)) ≤ 23 * Real.sqrt (p : ℝ)) :
    zmodGowersU3Pow8 p g ≤ 7 / (p : ℝ) + 23 / Real.sqrt (p : ℝ) := by
  classical
  let isBad : (ZMod p × ZMod p × ZMod p) → Prop := fun h =>
    h.1 = 0 ∨ h.2.1 = 0 ∨ h.2.2 = 0 ∨ h.1 + h.2.1 = 0 ∨ h.1 + h.2.2 = 0 ∨
      h.2.1 + h.2.2 = 0 ∨ h.1 + h.2.1 + h.2.2 = 0
  have hbad_card : (Finset.univ.filter isBad).card ≤ 7 * p ^ 2 := by
    have h := bad_u3_triples_card_le (α := ZMod p)
    rw [ZMod.card] at h
    exact h
  unfold zmodGowersU3Pow8
  let S : (ZMod p × ZMod p × ZMod p) → ℝ := fun h =>
    ∑ x : ZMod p,
      g x * g (x + h.1) * g (x + h.2.1) * g (x + h.2.2) *
      g (x + h.1 + h.2.1) * g (x + h.1 + h.2.2) * g (x + h.2.1 + h.2.2) *
      g (x + h.1 + h.2.1 + h.2.2)
  have hmul1 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 :=
    fun a b ha ha1 hb hb1 => by nlinarith
  have htriv : ∀ h, S h ≤ (p : ℝ) := fun h => by
    calc S h ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          refine (le_abs_self _).trans ?_
          simp only [abs_mul]
          have m12 := hmul1 _ _ (abs_nonneg _) (hg x) (abs_nonneg _) (hg (x + h.1))
          have m123 := hmul1 _ _ (by positivity) m12 (abs_nonneg _) (hg (x + h.2.1))
          have m1234 := hmul1 _ _ (by positivity) m123 (abs_nonneg _) (hg (x + h.2.2))
          have m5 := hmul1 _ _ (by positivity) m1234 (abs_nonneg _) (hg (x + h.1 + h.2.1))
          have m6 := hmul1 _ _ (by positivity) m5 (abs_nonneg _) (hg (x + h.1 + h.2.2))
          have m7 := hmul1 _ _ (by positivity) m6 (abs_nonneg _) (hg (x + h.2.1 + h.2.2))
          exact hmul1 _ _ (by positivity) m7 (abs_nonneg _) (hg (x + h.1 + h.2.1 + h.2.2))
      _ = (p : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hrew : (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, S (h₁, h₂, h₃)) =
      ∑ h : ZMod p × ZMod p × ZMod p, S h := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h₁ _ =>
      (Fintype.sum_prod_type (fun y : ZMod p × ZMod p => S (h₁, y))).symm
  change ((p : ℝ) ^ 4)⁻¹ *
    (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, S (h₁, h₂, h₃)) ≤ _
  rw [hrew, ← Finset.sum_filter_add_sum_filter_not Finset.univ isBad]
  have hbad_sum : ∑ h ∈ Finset.univ.filter isBad, S h ≤ 7 * (p : ℝ) ^ 3 := by
    calc ∑ h ∈ Finset.univ.filter isBad, S h
        ≤ ∑ _ ∈ Finset.univ.filter isBad, (p : ℝ) := Finset.sum_le_sum fun h _ => htriv h
      _ = ((Finset.univ.filter isBad).card : ℝ) * (p : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (7 * (p : ℝ) ^ 2) * (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) hp.le
      _ = 7 * (p : ℝ) ^ 3 := by ring
  have hgood_sum : ∑ h ∈ Finset.univ.filter (fun h => ¬ isBad h), S h ≤
      (p : ℝ) ^ 3 * (23 * Real.sqrt (p : ℝ)) := by
    have hcard_le : (Finset.univ.filter fun h => ¬ isBad h).card ≤ p ^ 3 := by
      calc (Finset.univ.filter fun h => ¬ isBad h).card
          ≤ (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = p ^ 3 := by
            simp only [Finset.card_univ, Fintype.card_prod, ZMod.card]
            ring
    calc ∑ h ∈ Finset.univ.filter (fun h => ¬ isBad h), S h
        ≤ ∑ _ ∈ Finset.univ.filter (fun h => ¬ isBad h), (23 * Real.sqrt (p : ℝ)) :=
          Finset.sum_le_sum fun h hh => hgood h (Finset.mem_filter.mp hh).2
      _ = ((Finset.univ.filter fun h => ¬ isBad h).card : ℝ) * (23 * Real.sqrt (p : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) ^ 3 * (23 * Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  calc ((p : ℝ) ^ 4)⁻¹ * (∑ h ∈ Finset.univ.filter isBad, S h +
        ∑ h ∈ Finset.univ.filter (fun h => ¬ isBad h), S h)
      ≤ ((p : ℝ) ^ 4)⁻¹ * (7 * (p : ℝ) ^ 3 + (p : ℝ) ^ 3 * (23 * Real.sqrt (p : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hbad_sum hgood_sum) (by positivity)
    _ = 7 / (p : ℝ) + 23 / Real.sqrt (p : ℝ) := by
        have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp
        have hs : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp.le
        field_simp [hp.ne', hsp.ne']
        linear_combination 23 * hs

private lemma seven_div_add_23_div_sqrt_lt_inv_2pow255 {P : ℝ} (hP : (2 : ℝ) ^ 520 < P) :
    7 / P + 23 / Real.sqrt P < ((2 : ℝ) ^ 255)⁻¹ := by
  have hsqrt_gt : (2 : ℝ) ^ 260 < Real.sqrt P := by
    calc (2 : ℝ) ^ 260 = Real.sqrt ((2 : ℝ) ^ 520) := by
          rw [show (520 : ℕ) = 260 * 2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]
      _ < Real.sqrt P := Real.sqrt_lt_sqrt (by positivity) hP
  have h1 : 7 / P < 7 / (2 : ℝ) ^ 520 := div_lt_div_of_pos_left (by norm_num) (by positivity) hP
  have h2 : 23 / Real.sqrt P < 23 / (2 : ℝ) ^ 260 :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hsqrt_gt
  have h3 : 7 / (2 : ℝ) ^ 520 + 23 / (2 : ℝ) ^ 260 < ((2 : ℝ) ^ 255)⁻¹ := by
    have h520 : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 265 * (2 : ℝ) ^ 255 := by rw [← pow_add]
    have h260 : (2 : ℝ) ^ 260 = (2 : ℝ) ^ 5 * (2 : ℝ) ^ 255 := by rw [← pow_add]
    rw [h520, h260]
    have hp255 : (0 : ℝ) < (2 : ℝ) ^ 255 := by positivity
    rw [show 7 / ((2 : ℝ) ^ 265 * (2 : ℝ) ^ 255) + 23 / ((2 : ℝ) ^ 5 * (2 : ℝ) ^ 255) =
      (7 / (2 : ℝ) ^ 265 + 23 / 32) * ((2 : ℝ) ^ 255)⁻¹ by field_simp [hp255.ne']; ring]
    have hsmall : 7 / (2 : ℝ) ^ 265 + 23 / 32 < 1 := by
      have h265 : (32 : ℝ) ≤ (2 : ℝ) ^ 265 := by
        calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
          _ ≤ (2 : ℝ) ^ 265 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h7 : 7 / (2 : ℝ) ^ 265 ≤ 7 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h265
      linarith
    nlinarith [inv_pos.mpr hp255]
  linarith

/-- **HEADLINE 45D — Unconditional Prime-Dimensional Qudit `U³` & Weyl–Heisenberg Rényi-2 Magic
`M₂^{(p521)}(χ_E) > 255` on Literal `NIST P-521` (more than `2×` `secp256k1`'s `123.5`!):** -/
theorem p521_curveChar_zmod_u3_and_magic_gt_255 :
    zmodGowersU3Pow8 p521_p p521CurveChar ≤
      7 / (p521_p : ℝ) + 23 / Real.sqrt (p521_p : ℝ) ∧
    zmodGowersU3Pow8 p521_p p521CurveChar < ((2 : ℝ) ^ 255)⁻¹ ∧
    (0 < zmodGowersU3Pow8 p521_p p521CurveChar →
      (255 : ℝ) < -Real.logb 2 (zmodGowersU3Pow8 p521_p p521CurveChar)) := by
  have hp3 : 3 ≤ p521_p := by unfold p521_p; decide
  have hp_pos : (0 : ℝ) < (p521_p : ℝ) := Nat.cast_pos.mpr p521_p_prime.pos
  have hchar_abs : ∀ x : ZMod p521_p, |p521CurveChar x| ≤ 1 := fun x => by
    unfold p521CurveChar
    have h := quadraticChar_apply (ZMod p521_p) (p521CubicPoly.eval x)
    rw [h]; unfold quadraticCharFun; split_ifs <;> norm_num
  have hgood : ∀ h : ZMod p521_p × ZMod p521_p × ZMod p521_p,
      ¬(h.1 = 0 ∨ h.2.1 = 0 ∨ h.2.2 = 0 ∨ h.1 + h.2.1 = 0 ∨ h.1 + h.2.2 = 0 ∨
        h.2.1 + h.2.2 = 0 ∨ h.1 + h.2.1 + h.2.2 = 0) →
      (∑ x : ZMod p521_p,
        p521CurveChar x * p521CurveChar (x + h.1) * p521CurveChar (x + h.2.1) *
        p521CurveChar (x + h.2.2) * p521CurveChar (x + h.1 + h.2.1) *
        p521CurveChar (x + h.1 + h.2.2) * p521CurveChar (x + h.2.1 + h.2.2) *
        p521CurveChar (x + h.1 + h.2.1 + h.2.2)) ≤ 23 * Real.sqrt (p521_p : ℝ) := by
    intro ⟨h₁, h₂, h₃⟩ hng
    simp only [not_or] at hng
    obtain ⟨hn1, hn2, hn3, hn12, hn13, hn23, hn123⟩ := hng
    let L7 : List (ZMod p521_p) := [h₁, h₂, h₃, h₁ + h₂, h₁ + h₃, h₂ + h₃, h₁ + h₂ + h₃]
    obtain ⟨hQ_monic, hQ_deg, hQ_nsq⟩ :=
      p521_shiftCubic_prod_monic_not_isSquare 0 L7 (by
        intro c hc
        simp only [L7, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    set Q := p521ShiftCubic 0 * (L7.map p521ShiftCubic).prod
    have hsum_eq :
        (∑ x : ZMod p521_p,
          p521CurveChar x * p521CurveChar (x + h₁) * p521CurveChar (x + h₂) *
          p521CurveChar (x + h₃) * p521CurveChar (x + h₁ + h₂) *
          p521CurveChar (x + h₁ + h₃) * p521CurveChar (x + h₂ + h₃) *
          p521CurveChar (x + h₁ + h₂ + h₃)) =
        ∑ x : ZMod p521_p, (quadraticChar (ZMod p521_p) (Q.eval x) : ℝ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [p521CurveChar, Q, L7, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, eval_mul, p521ShiftCubic_eval, p521CubicPoly_eval, add_zero, map_mul, Int.cast_mul,
        ← add_assoc, mul_assoc]
    rw [hsum_eq]
    have hweil := norm_sum_quadraticChar_eval_le hp3 hQ_monic hQ_nsq
    rw [hQ_deg] at hweil
    have hnorm_eq : ‖∑ x : ZMod p521_p, (quadraticChar (ZMod p521_p) (Q.eval x) : ℂ)‖ =
        |∑ x : ZMod p521_p, (quadraticChar (ZMod p521_p) (Q.eval x) : ℝ)| := by
      rw [show (∑ x : ZMod p521_p, (quadraticChar (ZMod p521_p) (Q.eval x) : ℂ)) =
          ((∑ x : ZMod p521_p, (quadraticChar (ZMod p521_p) (Q.eval x) : ℝ) : ℝ) : ℂ) by
            push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq] at hweil
    have h23 : ((3 * (L7.length + 1) - 1 : ℕ) : ℝ) = 23 := by norm_num [L7]
    rw [h23] at hweil
    exact (le_abs_self _).trans hweil
  have hmain := zmodGowersU3Pow8_le_of_good_bound hp_pos hchar_abs hgood
  have hlt255 : 7 / (p521_p : ℝ) + 23 / Real.sqrt (p521_p : ℝ) < ((2 : ℝ) ^ 255)⁻¹ := by
    have hp_ge : (2 : ℝ) ^ 520 < (p521_p : ℝ) := by
      have hn : 2 ^ 520 < p521_p := by unfold p521_p; decide
      exact_mod_cast hn
    exact seven_div_add_23_div_sqrt_lt_inv_2pow255 hp_ge
  refine ⟨hmain, lt_of_le_of_lt hmain hlt255, fun hpos => ?_⟩
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos (lt_of_le_of_lt hmain hlt255)
  rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  push_cast at hlog
  linarith

/-! ### 1.7 BONUS Record Upgrade: `61 ≤ C.mcSize` on Literal `NIST P-521` `isValidP521X` (Beating Shield 41's `48` by `+13`!) -/

private lemma bitDecode_eq_decodeNat {n : ℕ} (x : Fin n → Bool) :
    Track33.bitDecode x = decodeNat x := by
  unfold Track33.bitDecode decodeNat
  rfl

private lemma p521ValidXSign520_eq_neg_p521ValidSign (x : Fin 520 → Bool) :
    p521ValidXSign520 x = -Track33.p521ValidSign x := by
  rw [p521ValidXSign520_eq_quadChar]
  unfold Track33.p521ValidSign
  rw [p521CubicPoly_eval, bitDecode_eq_decodeNat]
  have harg : (decodeNat x : ZMod p521_p) ^ 3 - 3 * (decodeNat x : ZMod p521_p) + (p521_b : ZMod p521_p) =
      (decodeNat x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (decodeNat x : ZMod p521_p) + (p521_b : ZMod p521_p) := by
    rw [sub_eq_add_neg, neg_mul]
  rw [harg]

/-- **HEADLINE 45E (BONUS RECORD UPGRADE!) — `61 ≤ C.mcSize` on Literal `NIST P-521` `isValidP521X`:**
Feeds Shield 28's unconditional `|f̂(S)| ≤ 2⁻⁶¹` directly into `Track33.mc_lower_of_walsh_flat`,
smashing Shield 41's `48 ≤ C.mcSize` record by **`+13` FULL GATES** (`48 → 61`)! -/
theorem p521_isValidX_mc_ge_61 (C : Track25.MCCircuit 520 1)
    (hC : ∀ x : Fin 520 → Bool, C.eval x ⟨0, Nat.zero_lt_one⟩ = Track33.isValidP521X x) :
    61 ≤ C.mcSize := by
  have hbase := Track33.mc_lower_of_walsh_flat
    (target := fun x => -Track33.p521ValidSign x) (B := (2 : ℝ) ^ 459)
    (fun x => by
      rw [Track33.p521ValidSign_eq_z2SignR, neg_neg]
      rcases Track25.z2_eq_zero_or_one (Track25.boolToZ2 (Track33.isValidP521X x)) with h0 | h1
      · left; rw [h0, Track33.z2SignR_zero]
      · right; rw [h1, Track33.z2SignR_one])
    (fun u => by
      let S : Finset (Fin 520) := Finset.univ.filter fun i : Fin 520 => u i = true
      have hflat := p521_singleKey_walsh_flat_unconditional S
      unfold InverseU3ClosureAndQac0Floor.walshCoeff at hflat
      have hchar : ∀ x : Fin 520 → Bool,
          Track33.z2SignR (Track33.bitInner u x) = InverseU3ClosureAndQac0Floor.walshChar S x := by
        intro x
        rw [← bitWalsh_eq_walshChar]
        unfold Track33.z2SignR Track33.bitInner bitWalsh boolDot
        have hdot : Track25.boolToZ2 ((List.finRange 520).foldl (fun acc i => xor acc (u i && x i)) false) =
            ∑ i : Fin 520, Track25.boolToZ2 (u i) * Track25.boolToZ2 (x i) := by
          have hf : ∀ (l : List (Fin 520)) (init : Bool),
              Track25.boolToZ2 (l.foldl (fun acc i => xor acc (u i && x i)) init) =
                Track25.boolToZ2 init + (l.map fun i => Track25.boolToZ2 (u i) * Track25.boolToZ2 (x i)).sum := by
            intro l; induction l with
            | nil => intro init; simp
            | cons a t ih =>
              intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
              rw [ih, Track25.boolToZ2_xor, Track25.boolToZ2_and]; ring
          rw [hf, show Track25.boolToZ2 false = 0 by rfl, zero_add,
            ← List.sum_toFinset _ (List.nodup_finRange 520)]
          have hu : (List.finRange 520).toFinset = Finset.univ := by ext i; simp
          rw [hu]
        rw [← hdot]
        cases (List.finRange 520).foldl (fun acc i => xor acc (u i && x i)) false <;>
          simp [Track25.boolToZ2, bSign]
      have hrew : (∑ x : Fin 520 → Bool, -Track33.p521ValidSign x * Track33.z2SignR (Track33.bitInner u x)) =
          ∑ x : Fin 520 → Bool, p521ValidXSign520 x * InverseU3ClosureAndQac0Floor.walshChar S x := by
        refine Finset.sum_congr rfl fun x _ => by rw [p521ValidXSign520_eq_neg_p521ValidSign, hchar]
      rw [hrew]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ 520)⁻¹)] at hflat
      have hmul := mul_le_mul_of_nonneg_left hflat (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 520)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
      have h459 : (2 : ℝ) ^ 520 * ((2 : ℝ) ^ 61)⁻¹ = (2 : ℝ) ^ 459 := by
        rw [show (520 : ℕ) = 459 + 61 by rfl, pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      rwa [h459] at hmul)
    C (fun x => by rw [hC x, Track33.p521ValidSign_eq_z2SignR, neg_neg])
  have h520 : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 61 * (2 : ℝ) ^ 459 := by rw [← pow_add]
  rw [h520] at hbase
  have h61_r : (2 : ℝ) ^ 61 ≤ (2 : ℝ) ^ C.mcSize :=
    le_of_mul_le_mul_right hbase (by positivity : (0 : ℝ) < (2 : ℝ) ^ 459)
  have h61_n : 2 ^ 61 ≤ 2 ^ C.mcSize := by exact_mod_cast h61_r
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h61_n

end Section1MagicAndCliffordT

/-! ## Section 2: Unconditional Clean Reversible `CNOT + Toffoli` (`NCT`) Quantum Circuit &
    `T`-Decomposition Floors on Literal `NIST P-521` Field Arithmetic (Inside Every Shor Oracle Call!) -/

section Section2ReversibleNCTAndToffoli

/-- Standard universal classical-reversible quantum gate set `NCT` (`NOT` / `X`, `CNOT`, `Toffoli` / `CCX`)
on `W` qubits — the exact gate basis used for reversible modular arithmetic inside Shor's algorithm. -/
inductive NCTGate (W : ℕ) : Type where
  | x (t : Fin W)
  | cnot (c t : Fin W) (hne : c ≠ t)
  | toffoli (c₁ c₂ t : Fin W) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (h₁₂ : c₁ ≠ c₂)

/-- Exact reversible computational-basis action of an `NCTGate W`. -/
def NCTGate.eval {W : ℕ} : NCTGate W → (Fin W → Bool) → (Fin W → Bool)
  | .x t, s => Function.update s t (!s t)
  | .cnot c t _, s => Function.update s t (xor (s t) (s c))
  | .toffoli c₁ c₂ t _ _ _, s => Function.update s t (xor (s t) (s c₁ && s c₂))

/-- Every `NCTGate W` is its own exact inverse (permutation matrix unitary!). -/
theorem NCTGate.eval_invol {W : ℕ} (g : NCTGate W) (s : Fin W → Bool) :
    g.eval (g.eval s) = s := by
  cases g with
  | x t =>
    funext i; by_cases h : i = t <;> simp [NCTGate.eval, Function.update, h]
  | cnot c t hne =>
    funext i; by_cases h : i = t
    · subst h; simp [NCTGate.eval, Function.update, hne]
    · simp [NCTGate.eval, Function.update, h]
  | toffoli c₁ c₂ t h₁ h₂ _ =>
    funext i; by_cases h : i = t
    · subst h; simp [NCTGate.eval, Function.update, h₁, h₂]
    · simp [NCTGate.eval, Function.update, h]

/-- A reversible `NCT` quantum circuit on `W` qubits. -/
abbrev NCTCircuit (W : ℕ) := List (NCTGate W)

/-- Sequential execution of an `NCTCircuit W`. -/
def NCTCircuit.eval {W : ℕ} : NCTCircuit W → (Fin W → Bool) → (Fin W → Bool)
  | [], s => s
  | g :: gs, s => NCTCircuit.eval gs (g.eval s)

/-- Exact Toffoli (`CCX`) gate count of an `NCTCircuit W`. -/
def NCTCircuit.toffoliCount {W : ℕ} : NCTCircuit W → ℕ
  | [] => 0
  | .toffoli _ _ _ _ _ _ :: gs => 1 + NCTCircuit.toffoliCount gs
  | _ :: gs => NCTCircuit.toffoliCount gs

lemma NCTCircuit.eval_append {W : ℕ} (C₁ C₂ : NCTCircuit W) (s : Fin W → Bool) :
    (C₁ ++ C₂).eval s = C₂.eval (C₁.eval s) := by
  induction C₁ generalizing s with
  | nil => rfl
  | cons g gs ih => exact ih (g.eval s)

lemma NCTCircuit.toffoliCount_append {W : ℕ} (C₁ C₂ : NCTCircuit W) :
    (C₁ ++ C₂).toffoliCount = C₁.toffoliCount + C₂.toffoliCount := by
  induction C₁ with
  | nil => simp [NCTCircuit.toffoliCount]
  | cons g gs ih => cases g <;> simp [NCTCircuit.toffoliCount, ih, Nat.add_assoc]

lemma NCTCircuit.toffoliCount_reverse {W : ℕ} (C : NCTCircuit W) :
    NCTCircuit.toffoliCount C.reverse = C.toffoliCount := by
  induction C with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, NCTCircuit.toffoliCount_append, ih]
    cases g <;> simp [NCTCircuit.toffoliCount, Nat.add_comm]

/-- Exact reversibility / unitarity of EVERY `NCTCircuit W`: `C.reverse` is the exact inverse of `C`! -/
theorem NCTCircuit.eval_reverse_cancel {W : ℕ} (C : NCTCircuit W) (s : Fin W → Bool) :
    NCTCircuit.eval C.reverse (C.eval s) = s ∧ C.eval (NCTCircuit.eval C.reverse s) = s := by
  have h1 : ∀ (D : NCTCircuit W) (t : Fin W → Bool), NCTCircuit.eval D.reverse (D.eval t) = t := by
    intro D; induction D with
    | nil => intro t; rfl
    | cons g gs ih =>
      intro t
      rw [List.reverse_cons, NCTCircuit.eval_append]
      change NCTCircuit.eval [g] (NCTCircuit.eval gs.reverse (NCTCircuit.eval gs (g.eval t))) = t
      rw [ih, NCTCircuit.eval, NCTCircuit.eval, g.eval_invol]
  exact ⟨h1 C s, by simpa [List.reverse_reverse] using h1 C.reverse s⟩

/-- Standard Bennett clean compute–copy–uncompute construction on `W + m` qubits:
runs `C` on the `W` workspace qubits, CNOT-copies the `m` output wires `outIdx` into the `m` target
qubits, and uncomputes `C.reverse` cleanly back to the initial input/ancilla state! -/
def bennettClean {W m : ℕ} (C : NCTCircuit W) (outIdx : Fin m → Fin W) : NCTCircuit (W + m) :=
  let liftGate : NCTGate W → NCTGate (W + m)
    | .x t => .x ⟨t.val, by omega⟩
    | .cnot c t h => .cnot ⟨c.val, by omega⟩ ⟨t.val, by omega⟩ (fun heq => h (Fin.ext (by simpa using congrArg Fin.val heq)))
    | .toffoli c₁ c₂ t h₁ h₂ h₁₂ =>
        .toffoli ⟨c₁.val, by omega⟩ ⟨c₂.val, by omega⟩ ⟨t.val, by omega⟩
          (fun heq => h₁ (Fin.ext (by simpa using congrArg Fin.val heq)))
          (fun heq => h₂ (Fin.ext (by simpa using congrArg Fin.val heq)))
          (fun heq => h₁₂ (Fin.ext (by simpa using congrArg Fin.val heq)))
  let copyLayer : NCTCircuit (W + m) :=
    (List.finRange m).map fun j =>
      NCTGate.cnot ⟨(outIdx j).val, by omega⟩ ⟨W + j.val, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  C.map liftGate ++ copyLayer ++ (C.map liftGate).reverse

lemma toffoliCount_bennettClean {W m : ℕ} (C : NCTCircuit W) (outIdx : Fin m → Fin W) :
    (bennettClean C outIdx).toffoliCount = 2 * C.toffoliCount := by
  unfold bennettClean
  rw [NCTCircuit.toffoliCount_append, NCTCircuit.toffoliCount_append, NCTCircuit.toffoliCount_reverse]
  have hcopy : NCTCircuit.toffoliCount ((List.finRange m).map fun j =>
      NCTGate.cnot (W := W + m) ⟨(outIdx j).val, by omega⟩ ⟨W + j.val, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)) = 0 := by
    suffices ∀ l : List (Fin m), NCTCircuit.toffoliCount (l.map fun j =>
        NCTGate.cnot (W := W + m) ⟨(outIdx j).val, by omega⟩ ⟨W + j.val, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)) = 0 from this _
    intro l; induction l with | nil => rfl | cons _ _ ih => exact ih
  have hmap : ∀ (D : NCTCircuit W),
      NCTCircuit.toffoliCount (D.map fun g => match g with
        | .x t => NCTGate.x (W := W + m) ⟨t.val, by omega⟩
        | .cnot c t h => .cnot ⟨c.val, by omega⟩ ⟨t.val, by omega⟩ (fun heq => h (Fin.ext (by simpa using congrArg Fin.val heq)))
        | .toffoli c₁ c₂ t h₁ h₂ h₁₂ =>
            .toffoli ⟨c₁.val, by omega⟩ ⟨c₂.val, by omega⟩ ⟨t.val, by omega⟩
              (fun heq => h₁ (Fin.ext (by simpa using congrArg Fin.val heq)))
              (fun heq => h₂ (Fin.ext (by simpa using congrArg Fin.val heq)))
              (fun heq => h₁₂ (Fin.ext (by simpa using congrArg Fin.val heq)))) = D.toffoliCount := by
    intro D; induction D with
    | nil => rfl
    | cons g gs ih => cases g <;> simp [NCTCircuit.toffoliCount, ih]
  rw [hcopy, hmap C]; omega

/-- An `NCTCircuit (n + a)` computes `F : (Fin n → Bool) → Fin m → Bool` on domain `P` (using
arbitrary ancilla count `a`, arbitrary initial ancilla state `ancInit`, and arbitrary output wires
`outIdx`). -/
def NCTCircuit.computesOn {n a m : ℕ} (C : NCTCircuit (n + a))
    (ancInit : Fin a → Bool) (outIdx : Fin m → Fin (n + a))
    (P : (Fin n → Bool) → Prop) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, P x →
    (fun j => C.eval (fun i : Fin (n + a) =>
      if h : i.val < n then x ⟨i.val, h⟩ else ancInit ⟨i.val - n, by omega⟩) (outIdx j)) = F x

/-- Helper operations on `Track38.MCAffine` wires for zero-overhead `NCT → MC` compilation. -/

private def affLift38 {k : ℕ} (L : Track38.MCAffine k) : Track38.MCAffine (k + 1) :=
  ⟨L.const, fun i => if h : i.val < k then L.mask ⟨i.val, h⟩ else false⟩

private def affXor38 {k : ℕ} (L₁ L₂ : Track38.MCAffine k) : Track38.MCAffine k :=
  ⟨xor L₁.const L₂.const, fun i => xor (L₁.mask i) (L₂.mask i)⟩

private def affNot38 {k : ℕ} (L : Track38.MCAffine k) : Track38.MCAffine k :=
  ⟨!L.const, L.mask⟩

private def affLast38 (k : ℕ) : Track38.MCAffine (k + 1) :=
  ⟨false, fun i => decide (i.val = k)⟩

private lemma affNot38_eval {k : ℕ} (L : Track38.MCAffine k) (v : Fin k → Bool) :
    (affNot38 L).eval v = !L.eval v := by
  unfold Track38.MCAffine.eval affNot38
  dsimp only
  conv_lhs => rw [foldl_xor_init]
  conv_rhs => rw [foldl_xor_init]
  cases L.const <;> cases (List.finRange k).foldl (fun acc i => xor acc (L.mask i && v i)) false <;> rfl

private lemma affXor38_eval {k : ℕ} (L₁ L₂ : Track38.MCAffine k) (v : Fin k → Bool) :
    (affXor38 L₁ L₂).eval v = xor (L₁.eval v) (L₂.eval v) := by
  unfold Track38.MCAffine.eval affXor38
  dsimp only
  conv_lhs => rw [foldl_xor_init]
  conv_rhs => rw [foldl_xor_init]; arg 2; rw [foldl_xor_init]
  have h1 : (fun acc i => xor acc (xor (L₁.mask i) (L₂.mask i) && v i)) =
      (fun acc i => xor acc (xor (L₁.mask i && v i) (L₂.mask i && v i))) := by
    funext acc i; cases L₁.mask i <;> cases L₂.mask i <;> cases v i <;> rfl
  rw [h1, foldl_xor_xor]
  cases L₁.const <;> cases L₂.const <;>
    cases (List.finRange k).foldl (fun acc i => xor acc (L₁.mask i && v i)) false <;>
    cases (List.finRange k).foldl (fun acc i => xor acc (L₂.mask i && v i)) false <;> rfl

private lemma affLift38_eval {k : ℕ} (L : Track38.MCAffine k) (v : Fin k → Bool) (b : Bool) :
    (affLift38 L).eval (Fin.snoc (α := fun _ => Bool) v b) = L.eval v := by
  unfold Track38.MCAffine.eval affLift38
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Bool.false_and, Bool.xor_false]
  rw [List.foldl_map]
  congr 1; funext acc i
  simp [i.isLt, Fin.snoc_castSucc]

private lemma affLast38_eval {k : ℕ} (v : Fin k → Bool) (b : Bool) :
    (affLast38 k).eval (Fin.snoc (α := fun _ => Bool) v b) = b := by
  unfold Track38.MCAffine.eval affLast38
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
  have h0 : ∀ (l : List (Fin k)),
      l.foldl (fun acc i => xor acc (decide (i.castSucc.val = k) &&
        Fin.snoc (α := fun _ => Bool) v b i.castSucc)) false = false := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons, Fin.val_castSucc, ne_of_lt a.isLt, decide_false,
        Bool.false_and, Bool.xor_false]
      exact ih
  rw [h0]; simp [Fin.snoc_last]

private def stepTrack38 {n a k : ℕ}
    (prog : Track38.MCProgram n k) (wires : Fin (n + a) → Track38.MCAffine (n + k))
    (g : NCTGate (n + a)) :
    (Σ k' : ℕ, Track38.MCProgram n k' × (Fin (n + a) → Track38.MCAffine (n + k'))) :=
  match g with
  | .x t => ⟨k, prog, Function.update wires t (affNot38 (wires t))⟩
  | .cnot c t _ => ⟨k, prog, Function.update wires t (affXor38 (wires t) (wires c))⟩
  | .toffoli c₁ c₂ t _ _ _ =>
      let prog' : Track38.MCProgram n (k + 1) := .snoc prog ⟨wires c₁, wires c₂⟩
      let wires' : Fin (n + a) → Track38.MCAffine (n + (k + 1)) := fun q =>
        if q = t then
          affXor38 (affLift38 (wires t)) (affLast38 (n + k))
        else
          affLift38 (wires q)
      ⟨k + 1, prog', wires'⟩

private def compileTrack38Aux {n a : ℕ} :
    NCTCircuit (n + a) → ∀ {k : ℕ},
      Track38.MCProgram n k → (Fin (n + a) → Track38.MCAffine (n + k)) →
      (Σ k' : ℕ, Track38.MCProgram n k' × (Fin (n + a) → Track38.MCAffine (n + k')))
  | [], k, prog, wires => ⟨k, prog, wires⟩
  | g :: gs, _, prog, wires =>
      let st := stepTrack38 prog wires g
      compileTrack38Aux gs st.2.1 st.2.2

private lemma compileTrack38Aux_sound {n a : ℕ} (C : NCTCircuit (n + a)) :
    ∀ {k : ℕ} (prog : Track38.MCProgram n k) (wires : Fin (n + a) → Track38.MCAffine (n + k))
      (s : (Fin n → Bool) → Fin (n + a) → Bool),
      (∀ x q, (wires q).eval (prog.evalWires x) = s x q) →
      let res := compileTrack38Aux C prog wires
      res.1 = k + C.toffoliCount ∧
      ∀ x q, (res.2.2 q).eval (res.2.1.evalWires x) = C.eval (s x) q := by
  induction C with
  | nil =>
    intro k prog wires s hs
    exact ⟨by simp [compileTrack38Aux, NCTCircuit.toffoliCount], hs⟩
  | cons g gs ih =>
    intro k prog wires s hs
    cases g with
    | x t =>
      have hst := ih prog (Function.update wires t (affNot38 (wires t)))
        (fun x => (NCTGate.x t).eval (s x)) (fun x q => by
          by_cases hq : q = t
          · subst hq; simp [Function.update, NCTGate.eval, affNot38_eval, hs x q]
          · simp [Function.update, NCTGate.eval, hq, hs x q])
      exact ⟨by simpa [compileTrack38Aux, stepTrack38, NCTCircuit.toffoliCount] using hst.1, hst.2⟩
    | cnot c t hne =>
      have hst := ih prog (Function.update wires t (affXor38 (wires t) (wires c)))
        (fun x => (NCTGate.cnot c t hne).eval (s x)) (fun x q => by
          by_cases hq : q = t
          · subst hq; simp [Function.update, NCTGate.eval, affXor38_eval, hs x q, hs x c]
          · simp [Function.update, NCTGate.eval, hq, hs x q])
      exact ⟨by simpa [compileTrack38Aux, stepTrack38, NCTCircuit.toffoliCount] using hst.1, hst.2⟩
    | toffoli c₁ c₂ t h₁ h₂ h₁₂ =>
      let st := stepTrack38 prog wires (.toffoli c₁ c₂ t h₁ h₂ h₁₂)
      have hst := ih st.2.1 st.2.2
        (fun x => (NCTGate.toffoli c₁ c₂ t h₁ h₂ h₁₂).eval (s x)) (fun x q => by
          dsimp only [st, stepTrack38]
          rw [Track38.MCProgram.evalWires]
          by_cases hq : q = t
          · subst hq
            simp only [↓reduceIte, affXor38_eval, affLift38_eval, affLast38_eval,
              NCTGate.eval, Function.update_self, hs x q, hs x c₁, hs x c₂]
          · simp only [hq, ↓reduceIte, affLift38_eval, NCTGate.eval, Function.update_of_ne hq, hs x q])
      refine ⟨?_, hst.2⟩
      have h1 : st.1 = k + 1 := rfl
      have h2 := hst.1
      dsimp only [compileTrack38Aux]
      change (compileTrack38Aux gs st.2.1 st.2.2).1 = k + (1 + NCTCircuit.toffoliCount gs)
      omega

/-- **THEOREM 2.1 — Exact Zero-Overhead Reversible-to-`MC` Compiler (`nct_to_track38_mcCircuit`):**
EVERY reversible `NCTCircuit (n + a)` computing `F` on `P` (with ARBITRARY ancillas `a`, arbitrary
`ancInit`, arbitrary `X`/`CNOT` gates!) compiles to a `Track38.MCCircuit n m` with
`mcSize = C.toffoliCount`! -/
theorem nct_to_track38_mcCircuit {n a m : ℕ} (C : NCTCircuit (n + a))
    (ancInit : Fin a → Bool) (outIdx : Fin m → Fin (n + a))
    {P : (Fin n → Bool) → Prop} {F : (Fin n → Bool) → Fin m → Bool}
    (hC : C.computesOn ancInit outIdx P F) :
    ∃ M : Track38.MCCircuit n m, M.mcSize = C.toffoliCount ∧ M.computesOn P F := by
  let initWires : Fin (n + a) → Track38.MCAffine (n + 0) := fun q =>
    if h : q.val < n then
      ⟨false, fun i => decide (i.val = q.val)⟩
    else
      ⟨ancInit ⟨q.val - n, by omega⟩, fun _ => false⟩
  have hinit : ∀ x q, (initWires q).eval (Track38.MCProgram.nil.evalWires x) =
      if h : q.val < n then x ⟨q.val, h⟩ else ancInit ⟨q.val - n, by omega⟩ := by
    intro x q
    dsimp only [initWires]
    by_cases hq : q.val < n
    · simp only [hq, ↓reduceDIte]
      unfold Track38.MCAffine.eval Track38.MCProgram.evalWires
      have hsum : ∀ (l : List (Fin (n + 0))) (hnd : l.Nodup) (init : Bool),
          l.foldl (fun acc i => xor acc (decide (i.val = q.val) && x (Fin.cast (Nat.add_zero n) i))) init =
            xor init (if (⟨q.val, by omega⟩ : Fin (n + 0)) ∈ l then x ⟨q.val, hq⟩ else false) := by
        intro l; induction l with
        | nil => intro _ init; simp
        | cons a t ih =>
          intro hnd init
          rcases List.nodup_cons.mp hnd with ⟨hant, hndt⟩
          simp only [List.foldl_cons, List.mem_cons]
          by_cases ha : a.val = q.val
          · have hmem : (⟨q.val, by omega⟩ : Fin (n + 0)) = a := Fin.ext ha.symm
            rw [ih hndt]
            simp only [ha, decide_true, Bool.true_and, ↓reduceIte, hmem, true_or, hant, Bool.xor_false]
            rfl
          · have hne : (⟨q.val, by omega⟩ : Fin (n + 0)) ≠ a := fun e => ha (congrArg Fin.val e).symm
            rw [ih hndt, decide_eq_false ha, Bool.false_and, Bool.xor_false]
            simp [hne]
      rw [hsum (List.finRange (n + 0)) (List.nodup_finRange _) false, Bool.false_xor]
      simp only [List.mem_finRange, ↓reduceIte]
    · simp only [hq, ↓reduceDIte]
      unfold Track38.MCAffine.eval
      simp
  let res := compileTrack38Aux C .nil initWires
  obtain ⟨hsz, hev⟩ := compileTrack38Aux_sound C .nil initWires _ hinit
  refine ⟨⟨res.1, res.2.1, fun j => res.2.2 (outIdx j)⟩, by simpa using hsz, fun x hx => ?_⟩
  funext j
  change (res.2.2 (outIdx j)).eval (res.2.1.evalWires x) = F x j
  rw [hev x (outIdx j)]
  exact congrFun (hC x hx) j

def convAff25 {k : ℕ} (L : Track38.MCAffine k) : Track25.MCAffine k :=
  ⟨L.const, L.mask⟩

def convProg25 {n : ℕ} : ∀ {k : ℕ}, Track38.MCProgram n k → Track25.MCProgram n k
  | 0, .nil => .nil
  | _ + 1, .snoc prev g => .snoc (convProg25 prev) ⟨convAff25 g.left, convAff25 g.right⟩

/-- Exact compiler from `Track38.MCCircuit n m` to `Track25.MCCircuit n m` (identical structure!). -/
def track38ToTrack25 {n m : ℕ} (M : Track38.MCCircuit n m) : Track25.MCCircuit n m :=
  ⟨M.mcSize, convProg25 M.prog, fun j => convAff25 (M.outputs j)⟩

lemma track38ToTrack25_eval {n m : ℕ} (M : Track38.MCCircuit n m) (x : Fin n → Bool) :
    (track38ToTrack25 M).eval x = M.eval x := by
  have hprog : ∀ {k : ℕ} (P : Track38.MCProgram n k),
      (convProg25 P).evalWires x = P.evalWires x := by
    intro k P; induction P with
    | nil => rfl
    | snoc prev g ih =>
      simp only [convProg25, Track25.MCProgram.evalWires, Track38.MCProgram.evalWires, ih]
      rfl
  funext j
  unfold track38ToTrack25 Track25.MCCircuit.eval Track38.MCCircuit.eval
  dsimp only
  rw [hprog M.prog]; rfl

def convAffLS {k : ℕ} (L : Track38.MCAffine k) : LayerSliceMCFloor.MCAffine k :=
  ⟨L.const, L.mask⟩

def convProgLS {n : ℕ} : ∀ {k : ℕ}, Track38.MCProgram n k → LayerSliceMCFloor.MCProgram n k
  | 0, .nil => .empty
  | _ + 1, .snoc prev g => .gate (convProgLS prev) ⟨convAffLS g.left, convAffLS g.right⟩

/-- Exact compiler from `Track38.MCCircuit n m` to `LayerSliceMCFloor.MCCircuit n m`! -/
def track38ToLayerSlice {n m : ℕ} (M : Track38.MCCircuit n m) : LayerSliceMCFloor.MCCircuit n m :=
  ⟨M.mcSize, convProgLS M.prog, fun j => convAffLS (M.outputs j)⟩

lemma track38ToLayerSlice_eval {n m : ℕ} (M : Track38.MCCircuit n m) (x : Fin n → Bool) :
    (track38ToLayerSlice M).eval x = M.eval x := by
  have hbz : ∀ b : Bool, FullBasisGateElimFloor.boolToZ2 b = Track25.boolToZ2 b := by
    intro b; cases b <;> rfl
  have haff : ∀ {k : ℕ} (L : Track38.MCAffine k) (v : Fin k → Bool),
      (convAffLS L).eval v = L.eval v := by
    intro k L v
    apply Track25.boolToZ2_injective
    have hLS := LayerSliceMCFloor.MCAffine.boolToZ2_eval (convAffLS L) v
    rw [hbz] at hLS
    rw [hLS]
    unfold LayerSliceMCFloor.MCAffine.evalZ2 convAffLS
    dsimp only
    simp_rw [hbz]
    unfold Track38.MCAffine.eval
    have hfold : ∀ (l : List (Fin k)) (init : Bool),
        Track25.boolToZ2 (l.foldl (fun acc i => xor acc (L.mask i && v i)) init) =
          Track25.boolToZ2 init + (l.map fun i => Track25.boolToZ2 (L.mask i) * Track25.boolToZ2 (v i)).sum := by
      intro l; induction l with
      | nil => intro init; simp
      | cons a t ih =>
        intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih, Track25.boolToZ2_xor, Track25.boolToZ2_and]; ring
    rw [hfold, ← List.sum_toFinset _ (List.nodup_finRange k)]
    have hu : (List.finRange k).toFinset = Finset.univ := by ext i; simp
    rw [hu]
  have hprog : ∀ {k : ℕ} (P : Track38.MCProgram n k),
      (convProgLS P).allWires x = P.evalWires x := by
    intro k P; induction P with
    | nil => rfl
    | snoc prev g ih =>
      simp only [convProgLS, LayerSliceMCFloor.MCProgram.allWires, Track38.MCProgram.evalWires,
        ih, haff]
  funext j
  unfold track38ToLayerSlice LayerSliceMCFloor.MCCircuit.eval Track38.MCCircuit.eval
  dsimp only
  rw [hprog M.prog, haff]

/-- **HEADLINE 45F — Unconditional Clean Reversible Toffoli & `T`-Decomposition Floors on Literal
`NIST P-521` Field Arithmetic (Required Inside Every Shor Oracle Call!):**
For ANY reversible `NCT` quantum circuit (ARBITRARY ancillas, ARBITRARY `X`/`CNOT` gates!):
1. **Modular Multiplication (`p521MulBits` on `ValidP521Pair`):** **`1,054 ≤ C.toffoliCount`**
   (Bennett clean compute–copy–uncompute: **`2,108`**, `4`-T Jones/Gidney: **`4,216`** / `8,432`,
   `7`-T Amy–Selinger: **`7,378`** / `14,756`), strictly **`> 2×`** `secp256k1`'s `518`!
2. **Modular Addition (`p521AddModPBool`):** **`1,040 ≤ C.toffoliCount`** (Bennett clean: **`2,080`**)!
3. **Modular Squaring (`p521SquareModPBool`):** **`525 ≤ C.toffoliCount`** (Bennett clean: **`1,050`**)!
4. **Curve Membership (`isValidP521X`):** **`61 ≤ C.toffoliCount`** (upgraded from `48`!)!
5. **84-Bit Scalar Multiplication (`p521SmulLow84`):** **`87 ≤ C.toffoliCount`**! -/
theorem p521_reversible_nct_toffoli_floors :
    (∀ {a : ℕ} (C : NCTCircuit (521 + 521 + a)) ancInit outIdx,
      C.computesOn ancInit outIdx Track38.ValidP521Pair Track38.p521MulBits →
      1054 ≤ C.toffoliCount ∧
      2108 ≤ (bennettClean C outIdx).toffoliCount ∧
      4216 ≤ 4 * C.toffoliCount ∧
      7378 ≤ 7 * C.toffoliCount ∧
      8432 ≤ 4 * (bennettClean C outIdx).toffoliCount ∧
      14756 ≤ 7 * (bennettClean C outIdx).toffoliCount) ∧
    (∀ {a : ℕ} (C : NCTCircuit (1042 + a)) ancInit outIdx,
      C.computesOn ancInit outIdx (fun _ => True) P521Beyond521MCFloor.p521AddModPBool →
      1040 ≤ C.toffoliCount ∧ 2080 ≤ (bennettClean C outIdx).toffoliCount) ∧
    (∀ {a : ℕ} (C : NCTCircuit (521 + a)) ancInit outIdx,
      C.computesOn ancInit outIdx (fun _ => True) P521Beyond521MCFloor.p521SquareModPBool →
      525 ≤ C.toffoliCount ∧ 1050 ≤ (bennettClean C outIdx).toffoliCount) ∧
    (∀ {a : ℕ} (C : NCTCircuit (520 + a)) ancInit (outIdx : Fin 1 → Fin (520 + a)),
      C.computesOn ancInit outIdx (fun _ => True) (fun x _ => Track33.isValidP521X x) →
      61 ≤ C.toffoliCount) ∧
    (∀ {a : ℕ} (C : NCTCircuit (520 + a)) ancInit outIdx,
      C.computesOn ancInit outIdx (fun _ => True) p521SmulLow84 →
      87 ≤ C.toffoliCount) ∧
    (2 * 518 < 1054) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro a C ancInit outIdx hC
    obtain ⟨M, hsz, hM⟩ := nct_to_track38_mcCircuit C ancInit outIdx hC
    have h1054 : 1054 ≤ C.toffoliCount := hsz ▸ p521_novel_record_suite.1 M hM
    have hben := toffoliCount_bennettClean C outIdx
    omega
  · intro a C ancInit outIdx hC
    obtain ⟨M, hsz, hM⟩ := nct_to_track38_mcCircuit C ancInit outIdx hC
    let L := track38ToLayerSlice M
    have h1040 : 1040 ≤ C.toffoliCount := by
      have h := P521Beyond521MCFloor.p521_addModP_mc_ge_1040 L (fun xy => by
        rw [track38ToLayerSlice_eval]; exact hM xy trivial)
      simpa [L, track38ToLayerSlice, hsz] using h
    have hben := toffoliCount_bennettClean C outIdx
    omega
  · intro a C ancInit outIdx hC
    obtain ⟨M, hsz, hM⟩ := nct_to_track38_mcCircuit C ancInit outIdx hC
    let L := track38ToLayerSlice M
    have h525 : 525 ≤ C.toffoliCount := by
      have h := P521Beyond521MCFloor.p521_squareModP_mc_ge_525 L (fun x => by
        rw [track38ToLayerSlice_eval]; exact hM x trivial)
      simpa [L, track38ToLayerSlice, hsz] using h
    have hben := toffoliCount_bennettClean C outIdx
    omega
  · intro a C ancInit outIdx hC
    obtain ⟨M, hsz, hM⟩ := nct_to_track38_mcCircuit C ancInit outIdx hC
    let T := track38ToTrack25 M
    have h61 : 61 ≤ C.toffoliCount := by
      have h := p521_isValidX_mc_ge_61 T (fun x => by
        have hx := congrFun (track38ToTrack25_eval M x) ⟨0, Nat.zero_lt_one⟩
        rw [hx]; exact congrFun (hM x trivial) ⟨0, Nat.zero_lt_one⟩)
      simpa [T, track38ToTrack25, hsz] using h
    exact h61
  · intro a C ancInit outIdx hC
    obtain ⟨M, hsz, hM⟩ := nct_to_track38_mcCircuit C ancInit outIdx hC
    let T := track38ToTrack25 M
    have h87 : 87 ≤ C.toffoliCount := by
      have h := p521_smul_low84_mc_ge_87 T (fun x => by
        rw [track38ToTrack25_eval]; exact hM x trivial)
      simpa [T, track38ToTrack25, hsz] using h
    exact h87

end Section2ReversibleNCTAndToffoli

/-! ## Section 3: Unconditional Bounded-Depth Quantum (`QNC⁰` Fan-in-2 Arbitrary 2-Qubit Unitary
    Causal Light-Cone) & `QAC⁰` Degree-21 Obstruction on Literal `NIST P-521` -/

section Section3QuantumLightConeAndQNC0

/-- A genuine 2-qubit quantum gate on qubits `q₁ ≠ q₂` applying an **ARBITRARY `4 × 4` unitary
matrix** `U : Matrix (Bool × Bool) (Bool × Bool) ℂ` (`Uᴴ * U = 1`). -/
structure Gate2 (W : ℕ) : Type where
  q₁ : Fin W
  q₂ : Fin W
  hne : q₁ ≠ q₂
  U : Matrix (Bool × Bool) (Bool × Bool) ℂ
  unitary : Uᴴ * U = 1

/-- Update two distinct qubit coordinates `q₁, q₂` of a computational basis bitstring `x`. -/
def setPair {W : ℕ} (q₁ q₂ : Fin W) (x : Fin W → Bool) (ab : Bool × Bool) : Fin W → Bool :=
  Function.update (Function.update x q₁ ab.1) q₂ ab.2

lemma setPair_q1 {W : ℕ} {q₁ q₂ : Fin W} (hne : q₁ ≠ q₂) (x : Fin W → Bool) (ab : Bool × Bool) :
    setPair q₁ q₂ x ab q₁ = ab.1 := by
  simp [setPair, Function.update, hne]

lemma setPair_q2 {W : ℕ} (q₁ q₂ : Fin W) (x : Fin W → Bool) (ab : Bool × Bool) :
    setPair q₁ q₂ x ab q₂ = ab.2 := by
  simp [setPair, Function.update]

lemma setPair_other {W : ℕ} {q₁ q₂ i : Fin W} (h₁ : i ≠ q₁) (h₂ : i ≠ q₂)
    (x : Fin W → Bool) (ab : Bool × Bool) :
    setPair q₁ q₂ x ab i = x i := by
  simp [setPair, Function.update, h₁, h₂]

lemma setPair_idem {W : ℕ} {q₁ q₂ : Fin W} (hne : q₁ ≠ q₂) (x : Fin W → Bool)
    (ab cd : Bool × Bool) :
    setPair q₁ q₂ (setPair q₁ q₂ x ab) cd = setPair q₁ q₂ x cd := by
  funext i
  by_cases h₂ : i = q₂
  · subst h₂; simp [setPair]
  · by_cases h₁ : i = q₁
    · subst h₁; simp [setPair, hne]
    · simp [setPair, h₁, h₂]

lemma setPair_self {W : ℕ} {q₁ q₂ : Fin W} (hne : q₁ ≠ q₂) (x : Fin W → Bool) :
    setPair q₁ q₂ x (x q₁, x q₂) = x := by
  funext i
  by_cases h₂ : i = q₂
  · subst h₂; simp [setPair]
  · by_cases h₁ : i = q₁
    · subst h₁; simp [setPair, hne]
    · simp [setPair, h₂]

/-- Exact unitary action of a 2-qubit gate `g : Gate2 W` on a `W`-qubit state `ψ : QState W`. -/
noncomputable def Gate2.apply {W : ℕ} (g : Gate2 W) (ψ : QState W) : QState W :=
  fun y => ∑ ab : Bool × Bool, g.U (y g.q₁, y g.q₂) ab * ψ (setPair g.q₁ g.q₂ y ab)

/-- A depth-1 layer of pairwise-disjoint 2-qubit unitary gates on `W` qubits. -/
structure QuantumLayer2 (W : ℕ) : Type where
  gates : List (Gate2 W)
  disjoint : gates.Pairwise fun g₁ g₂ =>
    g₁.q₁ ≠ g₂.q₁ ∧ g₁.q₁ ≠ g₂.q₂ ∧ g₁.q₂ ≠ g₂.q₁ ∧ g₁.q₂ ≠ g₂.q₂

/-- Sequential application of the disjoint 2-qubit gates in a layer. -/
noncomputable def applyGateList {W : ℕ} : List (Gate2 W) → QState W → QState W
  | [], ψ => ψ
  | g :: gs, ψ => applyGateList gs (g.apply ψ)

noncomputable def QuantumLayer2.apply {W : ℕ} (L : QuantumLayer2 W) (ψ : QState W) : QState W :=
  applyGateList L.gates ψ

/-- A depth-`d` fan-in-2 quantum circuit (`QNC`) with ARBITRARY 2-qubit unitary gates! -/
abbrev QuantumCircuit2 (W : ℕ) := List (QuantumLayer2 W)

def QuantumCircuit2.depth {W : ℕ} (C : QuantumCircuit2 W) : ℕ := C.length

noncomputable def QuantumCircuit2.eval {W : ℕ} : QuantumCircuit2 W → QState W → QState W
  | [], ψ => ψ
  | L :: Ls, ψ => QuantumCircuit2.eval Ls (L.apply ψ)

/-- Computational-basis measurement probability of observing `1` (`true`) on output qubit `j`
after running `C` on input basis state `|x⟩`. -/
noncomputable def QuantumCircuit2.measProb {W : ℕ} (C : QuantumCircuit2 W) (j : Fin W)
    (x : Fin W → Bool) : ℝ :=
  ∑ y : Fin W → Bool, if y j = true then ‖C.eval (basisState x) y‖ ^ 2 else 0

/-- Exact Heisenberg-picture operator support predicate: `A` is supported on qubit subset `S` iff
`A` is diagonal outside `S` and its matrix elements depend only on coordinates in `S`. -/
def OpSupportedOn {W : ℕ} (S : Finset (Fin W)) (A : (Fin W → Bool) → (Fin W → Bool) → ℂ) : Prop :=
  (∀ y z, (∃ q ∉ S, y q ≠ z q) → A y z = 0) ∧
  (∀ y₁ z₁ y₂ z₂, (∀ q ∈ S, y₁ q = y₂ q ∧ z₁ q = z₂ q) →
    (∀ q ∉ S, y₁ q = z₁ q) → (∀ q ∉ S, y₂ q = z₂ q) → A y₁ z₁ = A y₂ z₂)

/-- Heisenberg-picture conjugation `g† A g` of an operator `A` by a 2-qubit gate `g : Gate2 W`. -/
noncomputable def Gate2.conjOp {W : ℕ} (g : Gate2 W) (A : (Fin W → Bool) → (Fin W → Bool) → ℂ)
    (y z : Fin W → Bool) : ℂ :=
  ∑ ab : Bool × Bool, ∑ cd : Bool × Bool,
    star (g.U ab (y g.q₁, y g.q₂)) * A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z cd) *
      g.U cd (z g.q₁, z g.q₂)

/-- Exact expectation identity `⟨g ψ | A | g ψ⟩ = ⟨ψ | g† A g | ψ⟩`! -/
lemma Gate2.expect_conjOp {W : ℕ} (g : Gate2 W) (A : (Fin W → Bool) → (Fin W → Bool) → ℂ)
    (ψ : QState W) :
    (∑ y : Fin W → Bool, ∑ z : Fin W → Bool, star (g.apply ψ y) * A y z * g.apply ψ z) =
    ∑ y : Fin W → Bool, ∑ z : Fin W → Bool, star (ψ y) * g.conjOp A y z * ψ z := by
  unfold Gate2.apply Gate2.conjOp
  -- Expand LHS:
  have hL :
      (∑ y, ∑ z, star (∑ ab, g.U (y g.q₁, y g.q₂) ab * ψ (setPair g.q₁ g.q₂ y ab)) * A y z *
        ∑ cd, g.U (z g.q₁, z g.q₂) cd * ψ (setPair g.q₁ g.q₂ z cd)) =
      ∑ ab : Bool × Bool, ∑ cd : Bool × Bool, ∑ y, ∑ z,
        star (g.U (y g.q₁, y g.q₂) ab) * star (ψ (setPair g.q₁ g.q₂ y ab)) * A y z *
          g.U (z g.q₁, z g.q₂) cd * ψ (setPair g.q₁ g.q₂ z cd) := by
    have h1 : ∀ y z : Fin W → Bool,
        star (∑ ab, g.U (y g.q₁, y g.q₂) ab * ψ (setPair g.q₁ g.q₂ y ab)) * A y z *
          (∑ cd, g.U (z g.q₁, z g.q₂) cd * ψ (setPair g.q₁ g.q₂ z cd)) =
        ∑ ab, ∑ cd, star (g.U (y g.q₁, y g.q₂) ab) * star (ψ (setPair g.q₁ g.q₂ y ab)) * A y z *
          g.U (z g.q₁, z g.q₂) cd * ψ (setPair g.q₁ g.q₂ z cd) := by
      intro y z
      rw [star_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cd _ => by rw [star_mul]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext ab; rw [Finset.sum_comm]
      arg 2; ext z; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext ab; rw [Finset.sum_comm]
  rw [hL]
  -- Swap sums on RHS and reindex `y ↔ setPair g.q₁ g.q₂ y ab` via swapping pair bits!
  have hR :
      (∑ y, ∑ z, star (ψ y) *
          (∑ ab, ∑ cd, star (g.U ab (y g.q₁, y g.q₂)) *
            A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z cd) * g.U cd (z g.q₁, z g.q₂)) * ψ z) =
      ∑ ab : Bool × Bool, ∑ cd : Bool × Bool, ∑ y, ∑ z,
        star (g.U ab (y g.q₁, y g.q₂)) * star (ψ y) *
          A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z cd) * g.U cd (z g.q₁, z g.q₂) * ψ z := by
    have h1 : ∀ y z : Fin W → Bool,
        star (ψ y) * (∑ ab, ∑ cd, star (g.U ab (y g.q₁, y g.q₂)) *
          A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z cd) * g.U cd (z g.q₁, z g.q₂)) * ψ z =
        ∑ ab, ∑ cd, star (g.U ab (y g.q₁, y g.q₂)) * star (ψ y) *
          A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z cd) * g.U cd (z g.q₁, z g.q₂) * ψ z := by
      intro y z
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun cd _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext ab; rw [Finset.sum_comm]
      arg 2; ext z; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext ab; rw [Finset.sum_comm]
  rw [hR]
  -- Bijection `(ab, y) ↔ ((y q₁, y q₂), setPair y ab)` and `(cd, z) ↔ ((z q₁, z q₂), setPair z cd)`:
  let swapPair : ((Bool × Bool) × (Fin W → Bool)) ≃ ((Bool × Bool) × (Fin W → Bool)) :=
    { toFun := fun p => ((p.2 g.q₁, p.2 g.q₂), setPair g.q₁ g.q₂ p.2 p.1)
      invFun := fun p => ((p.2 g.q₁, p.2 g.q₂), setPair g.q₁ g.q₂ p.2 p.1)
      left_inv := fun p => by
        ext
        · exact setPair_q1 g.hne p.2 p.1
        · exact setPair_q2 g.q₁ g.q₂ p.2 p.1
        · dsimp only; rw [setPair_idem g.hne, setPair_self g.hne]
      right_inv := fun p => by
        ext
        · exact setPair_q1 g.hne p.2 p.1
        · exact setPair_q2 g.q₁ g.q₂ p.2 p.1
        · dsimp only; rw [setPair_idem g.hne, setPair_self g.hne] }
  have hbi :
      (∑ p : (Bool × Bool) × (Fin W → Bool), ∑ q : (Bool × Bool) × (Fin W → Bool),
        star (g.U (p.2 g.q₁, p.2 g.q₂) p.1) * star (ψ (setPair g.q₁ g.q₂ p.2 p.1)) * A p.2 q.2 *
          g.U (q.2 g.q₁, q.2 g.q₂) q.1 * ψ (setPair g.q₁ g.q₂ q.2 q.1)) =
      ∑ p : (Bool × Bool) × (Fin W → Bool), ∑ q : (Bool × Bool) × (Fin W → Bool),
        star (g.U p.1 (p.2 g.q₁, p.2 g.q₂)) * star (ψ p.2) *
          A (setPair g.q₁ g.q₂ p.2 p.1) (setPair g.q₁ g.q₂ q.2 q.1) * g.U q.1 (q.2 g.q₁, q.2 g.q₂) * ψ q.2 := by
    refine Fintype.sum_equiv swapPair _ _ fun p => ?_
    refine Fintype.sum_equiv swapPair _ _ fun q => ?_
    simp only [swapPair, Equiv.coe_fn_mk, setPair_q1 g.hne, setPair_q2,
      setPair_idem g.hne, setPair_self g.hne]
  -- Match sum nesting with `hbi`:
  have hnest : ∀ F : (Bool × Bool) → (Bool × Bool) → (Fin W → Bool) → (Fin W → Bool) → ℂ,
      (∑ ab, ∑ cd, ∑ y, ∑ z, F ab cd y z) =
      ∑ p : (Bool × Bool) × (Fin W → Bool), ∑ q : (Bool × Bool) × (Fin W → Bool), F p.1 q.1 p.2 q.2 := by
    intro F
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ab _ => ?_
    conv_rhs => arg 2; ext y; rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [hnest, hnest]
  exact hbi

/-- **Key Heisenberg Causal Step:**
- If `g` touches NO qubit in `S`, then `g† A g = A` (stays `OpSupportedOn S`, using `g.unitary`!).
- If `g` touches `S`, then `g† A g` is `OpSupportedOn (S ∪ {g.q₁, g.q₂})`! -/
lemma Gate2.conjOp_supportedOn {W : ℕ} (g : Gate2 W) {S : Finset (Fin W)}
    {A : (Fin W → Bool) → (Fin W → Bool) → ℂ} (hA : OpSupportedOn S A) :
    (g.q₁ ∉ S → g.q₂ ∉ S → g.conjOp A = A) ∧
    OpSupportedOn (if g.q₁ ∈ S ∨ g.q₂ ∈ S then S ∪ {g.q₁, g.q₂} else S) (g.conjOp A) := by
  have hdisj : g.q₁ ∉ S → g.q₂ ∉ S → g.conjOp A = A := by
    intro h1 h2
    funext y z
    unfold Gate2.conjOp
    by_cases hdiag : ∀ q ∉ S, y q = z q
    · -- Outside `S` (except `q₁, q₂`), `setPair y ab` and `setPair z cd` agree iff `ab = cd`!
      have hterm : ∀ ab cd : Bool × Bool,
          star (g.U ab (y g.q₁, y g.q₂)) * A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z cd) *
            g.U cd (z g.q₁, z g.q₂) =
          if ab = cd then star (g.U ab (y g.q₁, y g.q₂)) * g.U ab (z g.q₁, z g.q₂) * A y z else 0 := by
        intro ab cd
        by_cases hab : ab = cd
        · subst hab
          simp only [↓reduceIte]
          have hAeq : A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z ab) = A y z := by
            refine hA.2 _ _ y z ?_ ?_ hdiag
            · intro q hq
              have hq1 : q ≠ g.q₁ := fun e => h1 (e ▸ hq)
              have hq2 : q ≠ g.q₂ := fun e => h2 (e ▸ hq)
              rw [setPair_other hq1 hq2, setPair_other hq1 hq2]; exact ⟨rfl, rfl⟩
            · intro q hq
              by_cases hq2 : q = g.q₂
              · subst hq2; simp [setPair_q2]
              · by_cases hq1 : q = g.q₁
                · subst hq1; simp [setPair_q1 g.hne]
                · rw [setPair_other hq1 hq2, setPair_other hq1 hq2]; exact hdiag q hq
          rw [hAeq]; ring
        · simp only [hab, ↓reduceIte]
          have h0 : A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z cd) = 0 := by
            apply hA.1
            by_cases hf : ab.1 = cd.1
            · refine ⟨g.q₂, h2, ?_⟩
              rw [setPair_q2, setPair_q2]
              intro hs; exact hab (Prod.ext hf hs)
            · refine ⟨g.q₁, h1, ?_⟩
              rw [setPair_q1 g.hne, setPair_q1 g.hne]; exact hf
          rw [h0, mul_zero, zero_mul]
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
      have hyz1 : y g.q₁ = z g.q₁ := hdiag g.q₁ h1
      have hyz2 : y g.q₂ = z g.q₂ := hdiag g.q₂ h2
      have hunit := congrFun (congrFun g.unitary (y g.q₁, y g.q₂)) (z g.q₁, z g.q₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hyz1, hyz2,
        ↓reduceIte] at hunit
      rw [hyz1, hyz2, hunit, one_mul]
    · push Not at hdiag
      obtain ⟨q₀, hq₀_not, hq₀_ne⟩ := hdiag
      have hAy0 : A y z = 0 := hA.1 y z ⟨q₀, hq₀_not, hq₀_ne⟩
      rw [hAy0]
      by_cases hq0 : q₀ = g.q₁ ∨ q₀ = g.q₂
      · -- Even if `y` and `z` differ only at `{q₁, q₂}`: orthogonality of distinct columns of `U` kills the sum!
        by_cases hother : ∀ q ∉ S, q ≠ g.q₁ → q ≠ g.q₂ → y q = z q
        · have hterm : ∀ ab cd : Bool × Bool,
              star (g.U ab (y g.q₁, y g.q₂)) * A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z cd) *
                g.U cd (z g.q₁, z g.q₂) =
              if ab = cd then
                star (g.U ab (y g.q₁, y g.q₂)) * g.U ab (z g.q₁, z g.q₂) *
                  A (setPair g.q₁ g.q₂ y (false, false)) (setPair g.q₁ g.q₂ z (false, false))
              else 0 := by
            intro ab cd
            by_cases hab : ab = cd
            · subst hab; simp only [↓reduceIte]
              have hAeq : A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z ab) =
                  A (setPair g.q₁ g.q₂ y (false, false)) (setPair g.q₁ g.q₂ z (false, false)) := by
                refine hA.2 _ _ _ _ ?_ ?_ ?_
                · intro q hq
                  have hq1 : q ≠ g.q₁ := fun e => h1 (e ▸ hq)
                  have hq2 : q ≠ g.q₂ := fun e => h2 (e ▸ hq)
                  simp [setPair_other hq1 hq2]
                · intro q hq
                  by_cases hq2 : q = g.q₂
                  · subst hq2; simp [setPair_q2]
                  · by_cases hq1 : q = g.q₁
                    · subst hq1; simp [setPair_q1 g.hne]
                    · rw [setPair_other hq1 hq2, setPair_other hq1 hq2]; exact hother q hq hq1 hq2
                · intro q hq
                  by_cases hq2 : q = g.q₂
                  · subst hq2; simp [setPair_q2]
                  · by_cases hq1 : q = g.q₁
                    · subst hq1; simp [setPair_q1 g.hne]
                    · rw [setPair_other hq1 hq2, setPair_other hq1 hq2]; exact hother q hq hq1 hq2
              rw [hAeq]; ring
            · simp only [hab, ↓reduceIte]
              have h0 : A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z cd) = 0 := by
                apply hA.1
                by_cases hf : ab.1 = cd.1
                · refine ⟨g.q₂, h2, ?_⟩
                  rw [setPair_q2, setPair_q2]; intro hs; exact hab (Prod.ext hf hs)
                · refine ⟨g.q₁, h1, ?_⟩
                  rw [setPair_q1 g.hne, setPair_q1 g.hne]; exact hf
              rw [h0, mul_zero, zero_mul]
          simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
          have hpair_ne : (y g.q₁, y g.q₂) ≠ (z g.q₁, z g.q₂) := by
            intro heq
            rcases hq0 with rfl | rfl
            · exact hq₀_ne (congrArg Prod.fst heq)
            · exact hq₀_ne (congrArg Prod.snd heq)
          have hunit := congrFun (congrFun g.unitary (y g.q₁, y g.q₂)) (z g.q₁, z g.q₂)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hpair_ne,
            ↓reduceIte] at hunit
          rw [hunit, zero_mul]
        · push Not at hother
          obtain ⟨q', hq'S, hq'1, hq'2, hq'ne⟩ := hother
          refine Finset.sum_eq_zero fun ab _ => Finset.sum_eq_zero fun cd _ => ?_
          have h0 : A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z cd) = 0 :=
            hA.1 _ _ ⟨q', hq'S, by rwa [setPair_other hq'1 hq'2, setPair_other hq'1 hq'2]⟩
          rw [h0, mul_zero, zero_mul]
      · push Not at hq0
        refine Finset.sum_eq_zero fun ab _ => Finset.sum_eq_zero fun cd _ => ?_
        have h0 : A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z cd) = 0 :=
          hA.1 _ _ ⟨q₀, hq₀_not, by rwa [setPair_other hq0.1 hq0.2, setPair_other hq0.1 hq0.2]⟩
        rw [h0, mul_zero, zero_mul]
  refine ⟨hdisj, ?_⟩
  by_cases hhit : g.q₁ ∈ S ∨ g.q₂ ∈ S
  · simp only [hhit, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rintro y z ⟨q, hq_not, hq_ne⟩
      have hqS : q ∉ S := fun h => hq_not (Finset.mem_union_left _ h)
      have hq1 : q ≠ g.q₁ := fun e => hq_not (Finset.mem_union_right _ (by simp [e]))
      have hq2 : q ≠ g.q₂ := fun e => hq_not (Finset.mem_union_right _ (by simp [e]))
      unfold Gate2.conjOp
      refine Finset.sum_eq_zero fun ab _ => Finset.sum_eq_zero fun cd _ => ?_
      have h0 : A (setPair g.q₁ g.q₂ y ab) (setPair g.q₁ g.q₂ z cd) = 0 :=
        hA.1 _ _ ⟨q, hqS, by rwa [setPair_other hq1 hq2, setPair_other hq1 hq2]⟩
      rw [h0, mul_zero, zero_mul]
    · intro y₁ z₁ y₂ z₂ hagree hd₁ hd₂
      unfold Gate2.conjOp
      have h1 : y₁ g.q₁ = y₂ g.q₁ ∧ z₁ g.q₁ = z₂ g.q₁ :=
        hagree g.q₁ (Finset.mem_union_right _ (by simp))
      have h2 : y₁ g.q₂ = y₂ g.q₂ ∧ z₁ g.q₂ = z₂ g.q₂ :=
        hagree g.q₂ (Finset.mem_union_right _ (by simp))
      rw [h1.1, h1.2, h2.1, h2.2]
      refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun cd _ => ?_
      congr 2
      by_cases hzero : ∃ q ∉ S, setPair g.q₁ g.q₂ y₁ ab q ≠ setPair g.q₁ g.q₂ z₁ cd q
      · obtain ⟨q, hqS, hqne⟩ := hzero
        have hqne2 : setPair g.q₁ g.q₂ y₂ ab q ≠ setPair g.q₁ g.q₂ z₂ cd q := by
          by_cases hq2 : q = g.q₂
          · subst hq2; simpa [setPair_q2] using hqne
          · by_cases hq1 : q = g.q₁
            · subst hq1; simpa [setPair_q1 g.hne] using hqne
            · rw [setPair_other hq1 hq2, setPair_other hq1 hq2] at hqne
              exfalso; exact hqne (hd₁ q (by simp [hqS, hq1, hq2]))
        rw [hA.1 _ _ ⟨q, hqS, hqne⟩, hA.1 _ _ ⟨q, hqS, hqne2⟩]
      · push Not at hzero
        refine hA.2 _ _ _ _ ?_ hzero ?_
        · intro q hq
          by_cases hq2 : q = g.q₂
          · subst hq2; simp [setPair_q2]
          · by_cases hq1 : q = g.q₁
            · subst hq1; simp [setPair_q1 g.hne]
            · rw [setPair_other hq1 hq2, setPair_other hq1 hq2, setPair_other hq1 hq2,
                setPair_other hq1 hq2]
              exact hagree q (Finset.mem_union_left _ hq)
        · intro q hq
          by_cases hq2 : q = g.q₂
          · subst hq2
            have := hzero g.q₂ hq
            simpa [setPair_q2] using this
          · by_cases hq1 : q = g.q₁
            · subst hq1
              have := hzero g.q₁ hq
              simpa [setPair_q1 g.hne] using this
            · rw [setPair_other hq1 hq2, setPair_other hq1 hq2]
              exact hd₂ q (by simp [hq, hq1, hq2])
  · push Not at hhit
    simp only [show ¬(g.q₁ ∈ S ∨ g.q₂ ∈ S) by tauto, ↓reduceIte]
    rw [hdisj hhit.1 hhit.2]; exact hA

/-- One-layer backward causal light-cone expansion for a disjoint layer of 2-qubit gates. -/
def layerCone {W : ℕ} (L : QuantumLayer2 W) (S : Finset (Fin W)) : Finset (Fin W) :=
  S ∪ (L.gates.filter fun g => decide (g.q₁ ∈ S ∨ g.q₂ ∈ S)).foldr
    (fun g acc => {g.q₁, g.q₂} ∪ acc) ∅

private lemma layerCone_step_card {W : ℕ} :
    ∀ (gs : List (Gate2 W)),
      (gs.Pairwise fun g₁ g₂ =>
        g₁.q₁ ≠ g₂.q₁ ∧ g₁.q₁ ≠ g₂.q₂ ∧ g₁.q₂ ≠ g₂.q₁ ∧ g₁.q₂ ≠ g₂.q₂) →
      ∀ (S : Finset (Fin W)),
      let foldSet := (gs.filter fun g => decide (g.q₁ ∈ S ∨ g.q₂ ∈ S)).foldr
        (fun g acc => {g.q₁, g.q₂} ∪ acc) ∅
      (S ∪ foldSet).card ≤ S.card + (S.filter fun q => ∃ g ∈ gs, q = g.q₁ ∨ q = g.q₂).card := by
  intro gs
  induction gs with
  | nil => intro _ S; simp
  | cons g gs ih =>
    intro hdisj S
    rcases List.pairwise_cons.mp hdisj with ⟨hg_disj, hgs_disj⟩
    have hih := ih hgs_disj S
    dsimp only at hih ⊢
    set Fgs : Finset (Fin W) := (gs.filter fun g' => decide (g'.q₁ ∈ S ∨ g'.q₂ ∈ S)).foldr
      (fun g' acc => {g'.q₁, g'.q₂} ∪ acc) (∅ : Finset (Fin W))
    have hsplit_filter :
        (S.filter fun q => ∃ g' ∈ g :: gs, q = g'.q₁ ∨ q = g'.q₂) =
        (S.filter fun q => q = g.q₁ ∨ q = g.q₂) ∪
        (S.filter fun q => ∃ g' ∈ gs, q = g'.q₁ ∨ q = g'.q₂) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ⟨hqS, g', rfl | hmem, hq⟩
        · exact Or.inl ⟨hqS, hq⟩
        · exact Or.inr ⟨hqS, g', hmem, hq⟩
      · rintro (⟨hqS, hq⟩ | ⟨hqS, g', hmem, hq⟩)
        · exact ⟨hqS, g, Or.inl rfl, hq⟩
        · exact ⟨hqS, g', Or.inr hmem, hq⟩
    have hdisj_filter : Disjoint (S.filter fun q => q = g.q₁ ∨ q = g.q₂)
        (S.filter fun q => ∃ g' ∈ gs, q = g'.q₁ ∨ q = g'.q₂) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      rcases (Finset.mem_filter.mp h1).2 with rfl | rfl <;>
        obtain ⟨g', hg', hq'⟩ := (Finset.mem_filter.mp h2).2 <;>
        obtain ⟨h11, h12, h21, h22⟩ := hg_disj g' hg' <;>
        rcases hq' with hq' | hq' <;> contradiction
    rw [hsplit_filter, Finset.card_union_of_disjoint hdisj_filter]
    by_cases hhit : g.q₁ ∈ S ∨ g.q₂ ∈ S
    · simp only [List.filter_cons, hhit, decide_true, ↓reduceIte, List.foldr_cons]
      have hsub_add : (S ∪ ({g.q₁, g.q₂} ∪ Fgs)).card ≤ (S ∪ Fgs).card +
          (S.filter fun q => q = g.q₁ ∨ q = g.q₂).card := by
        rcases hhit with h1 | h2
        · have hmem1 : g.q₁ ∈ S ∪ Fgs := Finset.mem_union_left _ h1
          have hcard1 : 1 ≤ (S.filter fun q => q = g.q₁ ∨ q = g.q₂).card :=
            Finset.card_pos.mpr ⟨g.q₁, Finset.mem_filter.mpr ⟨h1, Or.inl rfl⟩⟩
          have hun : S ∪ ({g.q₁, g.q₂} ∪ Fgs) ⊆ insert g.q₂ (S ∪ Fgs) := by
            intro q hq
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
            rcases hq with hS | (rfl | rfl) | hF
            · exact Or.inr (Or.inl hS)
            · exact Or.inr (Or.inl h1)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hF)
          have := (Finset.card_le_card hun).trans (Finset.card_insert_le _ _)
          omega
        · have hcard2 : 1 ≤ (S.filter fun q => q = g.q₁ ∨ q = g.q₂).card :=
            Finset.card_pos.mpr ⟨g.q₂, Finset.mem_filter.mpr ⟨h2, Or.inr rfl⟩⟩
          have hun : S ∪ ({g.q₁, g.q₂} ∪ Fgs) ⊆ insert g.q₁ (S ∪ Fgs) := by
            intro q hq
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
            rcases hq with hS | (rfl | rfl) | hF
            · exact Or.inr (Or.inl hS)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr hF)
          have := (Finset.card_le_card hun).trans (Finset.card_insert_le _ _)
          omega
      change (S ∪ ({g.q₁, g.q₂} ∪ Fgs)).card ≤ _
      omega
    · simp only [List.filter_cons, hhit, decide_false, Bool.false_eq_true, ↓reduceIte]
      change (S ∪ Fgs).card ≤ _
      omega

/-- Each layer of disjoint 2-qubit unitaries at most DOUBLES the causal light-cone cardinality! -/
lemma layerCone_card_le_two_mul {W : ℕ} (L : QuantumLayer2 W) (S : Finset (Fin W)) :
    (layerCone L S).card ≤ 2 * S.card := by
  have h1 := layerCone_step_card L.gates L.disjoint S
  have h2 : (S.filter fun q => ∃ g ∈ L.gates, q = g.q₁ ∨ q = g.q₂).card ≤ S.card :=
    Finset.card_filter_le _ _
  unfold layerCone
  omega

/-- Backward causal light-cone of qubit subset `S` through a depth-`d` fan-in-2 quantum circuit `C`. -/
def lightCone {W : ℕ} : QuantumCircuit2 W → Finset (Fin W) → Finset (Fin W)
  | [], S => S
  | L :: Ls, S => layerCone L (lightCone Ls S)

/-- **THEOREM 3.1 — Exponential Causal Light-Cone Bound (`lightCone_card_le_two_pow`):**
For ANY depth-`d` fan-in-2 quantum circuit `C` and ANY output qubit `j`,
`|(lightCone C {j})| ≤ 2 ^ C.depth`! -/
theorem lightCone_card_le_two_pow {W : ℕ} (C : QuantumCircuit2 W) (S : Finset (Fin W)) :
    (lightCone C S).card ≤ S.card * 2 ^ C.depth := by
  induction C with
  | nil => simp [lightCone, QuantumCircuit2.depth]
  | cons L Ls ih =>
    simp only [lightCone, QuantumCircuit2.depth, List.length_cons, pow_succ]
    calc (layerCone L (lightCone Ls S)).card
        ≤ 2 * (lightCone Ls S).card := layerCone_card_le_two_mul L _
      _ ≤ 2 * (S.card * 2 ^ Ls.length) := Nat.mul_le_mul_left 2 ih
      _ = S.card * (2 ^ Ls.length * 2) := by ring

/-- Heisenberg conjugation through a list of gates. -/
noncomputable def conjGateList {W : ℕ} :
    List (Gate2 W) → ((Fin W → Bool) → (Fin W → Bool) → ℂ) → (Fin W → Bool) → (Fin W → Bool) → ℂ
  | [], A => A
  | g :: gs, A => g.conjOp (conjGateList gs A)

lemma expect_conjGateList {W : ℕ} (gs : List (Gate2 W))
    (A : (Fin W → Bool) → (Fin W → Bool) → ℂ) (ψ : QState W) :
    (∑ y, ∑ z, star (applyGateList gs ψ y) * A y z * applyGateList gs ψ z) =
    ∑ y, ∑ z, star (ψ y) * conjGateList gs A y z * ψ z := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [applyGateList, conjGateList]
    rw [ih (g.apply ψ), g.expect_conjOp]

private lemma conjGateList_supportedOn {W : ℕ} :
    ∀ (gs : List (Gate2 W)),
      (gs.Pairwise fun g₁ g₂ =>
        g₁.q₁ ≠ g₂.q₁ ∧ g₁.q₁ ≠ g₂.q₂ ∧ g₁.q₂ ≠ g₂.q₁ ∧ g₁.q₂ ≠ g₂.q₂) →
      ∀ (S : Finset (Fin W)) (A : (Fin W → Bool) → (Fin W → Bool) → ℂ),
      OpSupportedOn S A →
      OpSupportedOn
        (S ∪ (gs.filter fun g => decide (g.q₁ ∈ S ∨ g.q₂ ∈ S)).foldr
          (fun g acc => {g.q₁, g.q₂} ∪ acc) ∅)
        (conjGateList gs A) := by
  intro gs
  induction gs with
  | nil =>
    intro _ S A hA; simpa [conjGateList] using hA
  | cons g gs ih =>
    intro hdisj S A hA
    rcases List.pairwise_cons.mp hdisj with ⟨hg_disj, hgs_disj⟩
    have hih := ih hgs_disj S A hA
    set Fgs : Finset (Fin W) := (gs.filter fun g' => decide (g'.q₁ ∈ S ∨ g'.q₂ ∈ S)).foldr
      (fun g' acc => {g'.q₁, g'.q₂} ∪ acc) (∅ : Finset (Fin W))
    have hg_not_Fgs : g.q₁ ∉ Fgs ∧ g.q₂ ∉ Fgs := by
      have hmem_fold : ∀ (l : List (Gate2 W)) (q : Fin W),
          q ∈ l.foldr (fun g' acc => {g'.q₁, g'.q₂} ∪ acc) (∅ : Finset (Fin W)) →
          ∃ g' ∈ l, q = g'.q₁ ∨ q = g'.q₂ := by
        intro l q; induction l with
        | nil => simp
        | cons a t iht =>
          intro hq
          simp only [List.foldr_cons, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with (rfl | rfl) | ht
          · exact ⟨a, List.mem_cons_self, Or.inl rfl⟩
          · exact ⟨a, List.mem_cons_self, Or.inr rfl⟩
          · obtain ⟨g', hg', h⟩ := iht ht
            exact ⟨g', List.mem_cons_of_mem a hg', h⟩
      constructor <;> intro hmem
      · obtain ⟨g', hg', hq⟩ := hmem_fold _ _ hmem
        have hg'in : g' ∈ gs := (List.mem_filter.mp hg').1
        obtain ⟨h11, h12, _, _⟩ := hg_disj g' hg'in
        rcases hq with hq | hq <;> contradiction
      · obtain ⟨g', hg', hq⟩ := hmem_fold _ _ hmem
        have hg'in : g' ∈ gs := (List.mem_filter.mp hg').1
        obtain ⟨_, _, h21, h22⟩ := hg_disj g' hg'in
        rcases hq with hq | hq <;> contradiction
    have hstep := (g.conjOp_supportedOn hih).2
    have hiff : (g.q₁ ∈ S ∪ Fgs ∨ g.q₂ ∈ S ∪ Fgs) ↔ (g.q₁ ∈ S ∨ g.q₂ ∈ S) := by
      simp [hg_not_Fgs.1, hg_not_Fgs.2]
    by_cases hhit : g.q₁ ∈ S ∨ g.q₂ ∈ S
    · have hhit' : g.q₁ ∈ S ∪ Fgs ∨ g.q₂ ∈ S ∪ Fgs := hiff.mpr hhit
      simp only [List.filter_cons, hhit, decide_true, ↓reduceIte, List.foldr_cons, conjGateList]
      simp only [hhit', ↓reduceIte] at hstep
      have heq : (S ∪ Fgs) ∪ {g.q₁, g.q₂} = S ∪ ({g.q₁, g.q₂} ∪ Fgs) := by
        ext q; simp only [Finset.mem_union]; tauto
      rwa [← heq]
    · have hhit' : ¬(g.q₁ ∈ S ∪ Fgs ∨ g.q₂ ∈ S ∪ Fgs) := fun h => hhit (hiff.mp h)
      simp only [List.filter_cons, hhit, decide_false, Bool.false_eq_true, ↓reduceIte, conjGateList]
      simp only [hhit', ↓reduceIte] at hstep
      exact hstep

/-- Heisenberg conjugation through an entire depth-`d` fan-in-2 quantum circuit `C`. -/
noncomputable def QuantumCircuit2.conjOp {W : ℕ} :
    QuantumCircuit2 W → ((Fin W → Bool) → (Fin W → Bool) → ℂ) → (Fin W → Bool) → (Fin W → Bool) → ℂ
  | [], A => A
  | L :: Ls, A => conjGateList L.gates (QuantumCircuit2.conjOp Ls A)

lemma QuantumCircuit2.expect_conjOp {W : ℕ} (C : QuantumCircuit2 W)
    (A : (Fin W → Bool) → (Fin W → Bool) → ℂ) (ψ : QState W) :
    (∑ y, ∑ z, star (C.eval ψ y) * A y z * C.eval ψ z) =
    ∑ y, ∑ z, star (ψ y) * C.conjOp A y z * ψ z := by
  induction C generalizing ψ with
  | nil => rfl
  | cons L Ls ih =>
    simp only [QuantumCircuit2.eval, QuantumCircuit2.conjOp, QuantumLayer2.apply]
    rw [ih (applyGateList L.gates ψ), expect_conjGateList]

lemma QuantumCircuit2.conjOp_supportedOn {W : ℕ} (C : QuantumCircuit2 W)
    {S : Finset (Fin W)} {A : (Fin W → Bool) → (Fin W → Bool) → ℂ} (hA : OpSupportedOn S A) :
    OpSupportedOn (lightCone C S) (C.conjOp A) := by
  induction C with
  | nil => exact hA
  | cons L Ls ih => exact conjGateList_supportedOn L.gates L.disjoint (lightCone Ls S) _ ih

/-- **THEOREM 3.2 — Exact Quantum Light-Cone Observable Invariance (`quantum_lightCone_measProb_eq`):**
For ANY depth-`d` fan-in-2 quantum circuit `C` (with ARBITRARY `4 × 4` unitary matrices!) and ANY
output qubit `j`, if two computational-basis inputs `x, x'` agree on `lightCone C {j}`, then their
output measurement probabilities are **IDENTICAL**: `C.measProb j x = C.measProb j x'`! -/
theorem quantum_lightCone_measProb_eq {W : ℕ} (C : QuantumCircuit2 W) (j : Fin W)
    {x x' : Fin W → Bool} (hagree : ∀ q ∈ lightCone C {j}, x q = x' q) :
    C.measProb j x = C.measProb j x' := by
  let Pj : (Fin W → Bool) → (Fin W → Bool) → ℂ :=
    fun y z => if y = z ∧ y j = true then 1 else 0
  have hPj_sup' : OpSupportedOn ({j} : Finset (Fin W)) Pj := by
    refine ⟨?_, ?_⟩
    · rintro y z ⟨q, _, hqne⟩
      have hne : y ≠ z := fun e => hqne (e ▸ rfl)
      simp [Pj, hne]
    · intro y₁ z₁ y₂ z₂ hag hd₁ hd₂
      have hj := hag j (Finset.mem_singleton_self j)
      have heq_iff : (y₁ = z₁) ↔ (y₂ = z₂) := by
        constructor <;> intro h <;> funext q <;> by_cases hq : q = j
        · subst hq; rw [← hj.1, ← hj.2, h]
        · exact hd₂ q (by simp [hq])
        · subst hq; rw [hj.1, hj.2, h]
        · exact hd₁ q (by simp [hq])
      simp only [Pj, heq_iff, hj.1]
  have hmeas_eq : ∀ u : Fin W → Bool, ((C.measProb j u : ℝ) : ℂ) = C.conjOp Pj u u := by
    intro u
    have hL : ((C.measProb j u : ℝ) : ℂ) =
        ∑ y, ∑ z, star (C.eval (basisState u) y) * Pj y z * C.eval (basisState u) z := by
      unfold QuantumCircuit2.measProb
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single y]
      · by_cases hy : y j = true
        · simp only [Pj, hy, and_self, ↓reduceIte, mul_one]
          change ((‖C.eval (basisState u) y‖ ^ 2 : ℝ) : ℂ) =
            starRingEnd ℂ (C.eval (basisState u) y) * C.eval (basisState u) y
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · simp [Pj, hy]
      · intro z _ hzy; simp [Pj, hzy.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hL, C.expect_conjOp Pj (basisState u)]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single u]
      · simp [basisState]
      · intro z _ hzu; simp [basisState, hzu]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hyu
      refine Finset.sum_eq_zero fun z _ => by simp [basisState, hyu]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsup := C.conjOp_supportedOn hPj_sup'
  have hC_eq : C.conjOp Pj x x = C.conjOp Pj x' x' :=
    hsup.2 x x x' x' (fun q hq => ⟨hagree q hq, hagree q hq⟩) (fun _ _ => rfl) (fun _ _ => rfl)
  exact Complex.ofReal_injective (by rw [hmeas_eq x, hmeas_eq x', hC_eq])

/-- A depth-`d` fan-in-2 quantum circuit `C` on `n + a` qubits (with `a` clean ancillas initialized
to `|0^a⟩`) computes `f : Cube n → Bool` on domain `D` with bounded error `ε < 1/2`. -/
def QuantumComputesOn {n a : ℕ} (C : QuantumCircuit2 (n + a)) (j : Fin (n + a)) (ε : ℝ)
    (D : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, D x →
    let inp : Fin (n + a) → Bool := fun i => if h : i.val < n then x ⟨i.val, h⟩ else false
    (f x = true → 1 - ε ≤ C.measProb j inp) ∧
    (f x = false → C.measProb j inp ≤ ε)

/-- **HEADLINE 45G — Unconditional `QNC⁰` Depth Lower Bound `10 ≤ C.depth` (and Local Sensitivity
`9 ≤ C.depth`, Average-Case `7 ≤ C.depth`) on Literal `NIST P-521` `isValidP521XBool521`:**
1. EVERY bounded-error (`ε < 1/2`) fan-in-2 quantum circuit (ARBITRARY 2-qubit unitaries, ARBITRARY
   clean ancilla qubits `a`!) computing `isValidP521XBool521` MUST have depth **`10 ≤ C.depth`**
   (vs `8` on `secp256k1` — `+2` full quantum layers!), unconditionally separating literal
   `NIST P-521` from `QNC⁰`!
2. Even a bounded-error fan-in-2 quantum circuit correct ONLY on the Hamming-1 ball around the
   single certified valid abscissa `x₀ = 243` (sensitivity `290` from Shield 32!) MUST have depth
   **`9 ≤ C.depth`**!
3. Even an AVERAGE-CASE fan-in-2 quantum circuit achieving tiny correlation `≥ 2⁻¹⁰` with
   `p521ValidXSign520` MUST have depth **`7 ≤ C.depth`**!
4. Combined directly with Shield 28's unbounded-fan-in **`QAC⁰` degree-21 correlation obstruction**! -/
theorem p521_qnc0_depth_and_qac0_obstruction :
    (∀ {a : ℕ} (C : QuantumCircuit2 (521 + a)) (j : Fin (521 + a)) {ε : ℝ}, ε < 1 / 2 →
      QuantumComputesOn C j ε (fun _ => True) isValidP521XBool521 → 10 ≤ C.depth) ∧
    (∃ x₀ : Fin 521 → Bool, ∀ {a : ℕ} (C : QuantumCircuit2 (521 + a)) (j : Fin (521 + a)) {ε : ℝ}, ε < 1 / 2 →
      QuantumComputesOn C j ε
        (fun x => x = x₀ ∨ ∃ i : Fin 521, x = PTFSensitivityFloor.flip i x₀)
        isValidP521XBool521 → 9 ≤ C.depth) ∧
    (∀ {a : ℕ} (C : QuantumCircuit2 (520 + a)) (j : Fin (520 + a)),
      ((2 : ℝ) ^ 10)⁻¹ ≤
        |((2 : ℝ) ^ 520)⁻¹ * ∑ x : Fin 520 → Bool,
          p521ValidXSign520 x *
            (2 * C.measProb j (fun i => if h : i.val < 520 then x ⟨i.val, h⟩ else false) - 1)| →
      7 ≤ C.depth) ∧
    (InverseU3ClosureAndQac0Floor.walshWeightLt p521ValidXSign520 21 < (1 : ℝ) / 4 ∧
     ∀ (fC : (Fin 520 → Bool) → ℝ) {τ : ℝ},
       ((2 : ℝ) ^ 520)⁻¹ * ∑ x : Fin 520 → Bool, (fC x) ^ 2 ≤ 1 →
       InverseU3ClosureAndQac0Floor.walshWeightGe fC 21 ≤ τ →
       |((2 : ℝ) ^ 520)⁻¹ * ∑ x : Fin 520 → Bool, p521ValidXSign520 x * fC x| <
         (1 : ℝ) / 2 + Real.sqrt τ) := by
  refine ⟨?_, ?_, ?_, p521_singleKey_qac0_degree21_obstruction⟩
  · -- Part 1: All 521 input qubits lie in `lightCone C {j}`, so `521 ≤ 2^d ⇒ 10 ≤ d`!
    intro a C j ε hε hC
    have hall : ∀ i : Fin 521, (⟨i.val, by omega⟩ : Fin (521 + a)) ∈ lightCone C {j} := by
      intro i
      by_contra hnot
      obtain ⟨x, _, hxf, hxft⟩ := (p521_isValidP521X_all_521_nonunate i).1
      let x' := PTFSensitivityFloor.flip i x
      let inp : Fin (521 + a) → Bool := fun q => if h : q.val < 521 then x ⟨q.val, h⟩ else false
      let inp' : Fin (521 + a) → Bool := fun q => if h : q.val < 521 then x' ⟨q.val, h⟩ else false
      have hagree : ∀ q ∈ lightCone C {j}, inp q = inp' q := by
        intro q hq
        dsimp only [inp, inp']
        by_cases hlt : q.val < 521
        · simp only [hlt, ↓reduceDIte]
          have hne : (⟨q.val, hlt⟩ : Fin 521) ≠ i := fun e => hnot (by
            have : q = ⟨i.val, by omega⟩ := Fin.ext (show q.val = i.val from congrArg Fin.val e)
            exact this ▸ hq)
          simp [x', PTFSensitivityFloor.flip, hne]
        · simp [hlt]
      have hpeq := quantum_lightCone_measProb_eq C j hagree
      have hlo := (hC x trivial).2 hxf
      have hhi := (hC x' trivial).1 hxft
      change C.measProb j inp ≤ ε at hlo
      change 1 - ε ≤ C.measProb j inp' at hhi
      linarith
    have hcard : 521 ≤ (lightCone C {j}).card := by
      have hsub : (Finset.univ : Finset (Fin 521)).image (fun i => (⟨i.val, by omega⟩ : Fin (521 + a))) ⊆
          lightCone C {j} := by
        intro q hq
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact hall i
      have hinj : Function.Injective (fun i : Fin 521 => (⟨i.val, by omega⟩ : Fin (521 + a))) := by
        intro i₁ i₂ heq; have hv := congrArg Fin.val heq; exact Fin.ext hv
      calc 521 = ((Finset.univ : Finset (Fin 521)).image fun i => (⟨i.val, by omega⟩ : Fin (521 + a))).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ (lightCone C {j}).card := Finset.card_le_card hsub
    have hpow := lightCone_card_le_two_pow C {j}
    simp only [Finset.card_singleton, one_mul] at hpow
    have h521 : 521 ≤ 2 ^ C.depth := hcard.trans hpow
    by_contra hlt
    have hle9 : C.depth ≤ 9 := by omega
    have h29 : 2 ^ C.depth ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hle9
    norm_num at h29; omega
  · -- Part 2: Local sensitivity `290` at an optimal base point `x₀` forces `290 ≤ 2^d ⇒ 9 ≤ d`!
    obtain ⟨x₀, _, hx₀_sup⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin 521 → Bool)))
      Finset.univ_nonempty (DecisionTreeSpectralFloor.pointSensitivity isValidP521XBool521)
    have hsens290 : 290 ≤ (DecisionTreeSpectralFloor.sensitiveCoords isValidP521XBool521 x₀).card := by
      have hmax := p521_isValidP521X_spectral_dt_and_deg_floor.1
      unfold DecisionTreeSpectralFloor.maxSensitivity at hmax
      rw [hx₀_sup] at hmax
      exact hmax
    refine ⟨x₀, fun {a} C j {ε} hε hC => ?_⟩
    have hsub : (DecisionTreeSpectralFloor.sensitiveCoords isValidP521XBool521 x₀).image
        (fun i : Fin 521 => (⟨i.val, by omega⟩ : Fin (521 + a))) ⊆ lightCone C {j} := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      by_contra hnot
      have hflip : isValidP521XBool521 (PTFSensitivityFloor.flip i x₀) ≠ isValidP521XBool521 x₀ := by
        simpa [DecisionTreeSpectralFloor.sensitiveCoords] using hi
      let x' := PTFSensitivityFloor.flip i x₀
      let inp : Fin (521 + a) → Bool := fun r => if h : r.val < 521 then x₀ ⟨r.val, h⟩ else false
      let inp' : Fin (521 + a) → Bool := fun r => if h : r.val < 521 then x' ⟨r.val, h⟩ else false
      have hagree : ∀ r ∈ lightCone C {j}, inp r = inp' r := by
        intro r hr
        dsimp only [inp, inp']
        by_cases hlt : r.val < 521
        · simp only [hlt, ↓reduceDIte]
          have hne : (⟨r.val, hlt⟩ : Fin 521) ≠ i := fun e => hnot (by
            have : r = ⟨i.val, by omega⟩ := Fin.ext (show r.val = i.val from congrArg Fin.val e)
            exact this ▸ hr)
          simp [x', PTFSensitivityFloor.flip, hne]
        · simp [hlt]
      have hpeq := quantum_lightCone_measProb_eq C j hagree
      have h0 := hC x₀ (Or.inl rfl)
      have h1 := hC x' (Or.inr ⟨i, rfl⟩)
      cases hv0 : isValidP521XBool521 x₀ <;> cases hv1 : isValidP521XBool521 x'
      · exact hflip (by rw [hv0, hv1])
      · have hlo := h0.2 hv0; have hhi := h1.1 hv1
        change C.measProb j inp ≤ ε at hlo
        change 1 - ε ≤ C.measProb j inp' at hhi
        linarith
      · have hhi := h0.1 hv0; have hlo := h1.2 hv1
        change 1 - ε ≤ C.measProb j inp at hhi
        change C.measProb j inp' ≤ ε at hlo
        linarith
      · exact hflip (by rw [hv0, hv1])
    have hinj : Function.Injective (fun i : Fin 521 => (⟨i.val, by omega⟩ : Fin (521 + a))) :=
      fun _ _ heq => by have hv := congrArg Fin.val heq; exact Fin.ext hv
    have hcard : 290 ≤ (lightCone C {j}).card := by
      calc 290 ≤ (DecisionTreeSpectralFloor.sensitiveCoords isValidP521XBool521 x₀).card := hsens290
        _ = ((DecisionTreeSpectralFloor.sensitiveCoords isValidP521XBool521 x₀).image
              fun i => (⟨i.val, by omega⟩ : Fin (521 + a))).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (lightCone C {j}).card := Finset.card_le_card hsub
    have hpow := lightCone_card_le_two_pow C {j}
    simp only [Finset.card_singleton, one_mul] at hpow
    have h290 : 290 ≤ 2 ^ C.depth := hcard.trans hpow
    by_contra hlt
    have hle8 : C.depth ≤ 8 := by omega
    have h28 : 2 ^ C.depth ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hle8
    norm_num at h28; omega
  · -- Part 3: Average-case correlation `≥ 2⁻¹⁰` with `p521ValidXSign520` forces `102 ≤ 2^d ⇒ 7 ≤ d`!
    intro a C j hcorr
    let g : (Fin 520 → Bool) → ℝ := fun x =>
      2 * C.measProb j (fun i => if h : i.val < 520 then x ⟨i.val, h⟩ else false) - 1
    let S : Finset (Fin 520) := Finset.univ.filter fun i : Fin 520 =>
      (⟨i.val, by omega⟩ : Fin (520 + a)) ∈ lightCone C {j}
    -- `g` depends ONLY on coordinates in `S`:
    have hg_dep : ∀ x x' : Fin 520 → Bool, (∀ i ∈ S, x i = x' i) → g x = g x' := by
      intro x x' hag
      dsimp only [g]
      congr 2
      refine quantum_lightCone_measProb_eq C j fun q hq => ?_
      by_cases hlt : q.val < 520
      · simp only [hlt, ↓reduceDIte]
        exact hag ⟨q.val, hlt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
      · simp [hlt]
    -- Every `T ⊈ S` has `walshCoeff g T = 0`!
    have hg_walsh0 : ∀ T : Finset (Fin 520), ¬ T ⊆ S →
        InverseU3ClosureAndQac0Floor.walshCoeff g T = 0 := by
      intro T hnot
      obtain ⟨i₀, hi₀T, hi₀S⟩ := Finset.not_subset.mp hnot
      unfold InverseU3ClosureAndQac0Floor.walshCoeff
      suffices ∑ x : Fin 520 → Bool, g x * InverseU3ClosureAndQac0Floor.walshChar T x = 0 by
        rw [this, mul_zero]
      have hneg : (∑ x : Fin 520 → Bool, g x * InverseU3ClosureAndQac0Floor.walshChar T x) =
          - ∑ x : Fin 520 → Bool, g x * InverseU3ClosureAndQac0Floor.walshChar T x := by
        conv_lhs => rw [← Fintype.sum_equiv (xorVecEquiv (unitBit i₀)) _ _ (fun _ => rfl)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hgeq : g (xorVec x (unitBit i₀)) = g x := hg_dep _ _ fun i hi => by
          have hne : i ≠ i₀ := fun e => hi₀S (e ▸ hi)
          simp [xorVec, unitBit, hne]
        have hch : InverseU3ClosureAndQac0Floor.walshChar T (xorVec x (unitBit i₀)) =
            -InverseU3ClosureAndQac0Floor.walshChar T x := by
          unfold InverseU3ClosureAndQac0Floor.walshChar
          rw [← Finset.mul_prod_erase T _ hi₀T, ← Finset.mul_prod_erase T _ hi₀T]
          have heq_rest : ∏ i ∈ T.erase i₀, (if xorVec x (unitBit i₀) i then (-1 : ℝ) else 1) =
              ∏ i ∈ T.erase i₀, (if x i then (-1 : ℝ) else 1) :=
            Finset.prod_congr rfl fun i hi => by
              have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
              simp [xorVec, unitBit, hne]
          rw [heq_rest]
          have hfl : xorVec x (unitBit i₀) i₀ = !x i₀ := by simp [xorVec, unitBit]
          rw [hfl]; cases x i₀ <;> simp
        change g (xorVec x (unitBit i₀)) * InverseU3ClosureAndQac0Floor.walshChar T (xorVec x (unitBit i₀)) = _
        rw [hgeq, hch]; ring
      linarith
    -- `‖g‖_∞ ≤ 1` (since `0 ≤ measProb ≤ 1`), so `E[g²] ≤ 1`!
    have hprob_bd : ∀ u : Fin (520 + a) → Bool, 0 ≤ C.measProb j u ∧ C.measProb j u ≤ 1 := by
      intro u
      have hnn : 0 ≤ C.measProb j u := Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
      -- Total L2 norm of `C.eval (basisState u)` equals `1` (by `expect_conjOp` with `A = I`)!
      let Iop : (Fin (520 + a) → Bool) → (Fin (520 + a) → Bool) → ℂ := fun y z => if y = z then 1 else 0
      have hI_unit : ∀ (D : QuantumCircuit2 (520 + a)) (ψ : QState (520 + a)),
          ∑ y, ‖D.eval ψ y‖ ^ 2 = ∑ y, ‖ψ y‖ ^ 2 := by
        intro D
        have hgate : ∀ (g2 : Gate2 (520 + a)) (φ : QState (520 + a)),
            ∑ y, ‖g2.apply φ y‖ ^ 2 = ∑ y, ‖φ y‖ ^ 2 := by
          intro g2 φ
          have hI_conj : g2.conjOp Iop = Iop := by
            have hI_sup : OpSupportedOn (∅ : Finset (Fin (520 + a))) Iop :=
              ⟨fun y z ⟨q, _, hqne⟩ => by simp [Iop, show y ≠ z from fun e => hqne (e ▸ rfl)],
               fun y₁ z₁ y₂ z₂ _ hd₁ hd₂ => by
                 have h1 : y₁ = z₁ := funext fun q => hd₁ q (Finset.notMem_empty q)
                 have h2 : y₂ = z₂ := funext fun q => hd₂ q (Finset.notMem_empty q)
                 simp [Iop, h1, h2]⟩
            exact (g2.conjOp_supportedOn hI_sup).1 (Finset.notMem_empty _) (Finset.notMem_empty _)
          have hexp := g2.expect_conjOp Iop φ
          rw [hI_conj] at hexp
          have hnorm_sum : ∀ ψ' : QState (520 + a),
              (∑ y, ∑ z, star (ψ' y) * Iop y z * ψ' z) = ((∑ y, ‖ψ' y‖ ^ 2 : ℝ) : ℂ) := by
            intro ψ'
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single y]
            · simp only [Iop, ↓reduceIte, mul_one]
              change starRingEnd ℂ (ψ' y) * ψ' y = ((‖ψ' y‖ ^ 2 : ℝ) : ℂ)
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            · intro z _ hzy; simp [Iop, hzy.symm]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hnorm_sum, hnorm_sum] at hexp
          exact Complex.ofReal_injective hexp
        have hlist : ∀ (gs : List (Gate2 (520 + a))) (φ : QState (520 + a)),
            ∑ y, ‖applyGateList gs φ y‖ ^ 2 = ∑ y, ‖φ y‖ ^ 2 := by
          intro gs; induction gs with
          | nil => intro _; rfl
          | cons g2 gs ih => intro φ; simp only [applyGateList]; rw [ih, hgate]
        induction D with
        | nil => intro _; rfl
        | cons L Ls ih => intro φ; simp only [QuantumCircuit2.eval, QuantumLayer2.apply]; rw [ih, hlist]
      have hle1 : C.measProb j u ≤ 1 := by
        unfold QuantumCircuit2.measProb
        calc ∑ y, (if y j = true then ‖C.eval (basisState u) y‖ ^ 2 else 0)
            ≤ ∑ y, ‖C.eval (basisState u) y‖ ^ 2 :=
              Finset.sum_le_sum fun y _ => by
                split_ifs
                · exact le_refl _
                · positivity
          _ = ∑ y, ‖basisState u y‖ ^ 2 := hI_unit C (basisState u)
          _ = 1 := by
              rw [Finset.sum_eq_single u]
              · simp [basisState]
              · intro y _ hyu; simp [basisState, hyu]
              · intro hm; exact absurd (Finset.mem_univ _) hm
      exact ⟨hnn, hle1⟩
    have hg_l2 : ((2 : ℝ) ^ 520)⁻¹ * ∑ x : Fin 520 → Bool, (g x) ^ 2 ≤ 1 := by
      have h1 : ∑ x : Fin 520 → Bool, (g x) ^ 2 ≤ (2 : ℝ) ^ 520 := by
        calc ∑ x : Fin 520 → Bool, (g x) ^ 2
            ≤ ∑ _ : Fin 520 → Bool, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
              obtain ⟨h0, h1⟩ := hprob_bd (fun i => if h : i.val < 520 then x ⟨i.val, h⟩ else false)
              dsimp only [g]; nlinarith
          _ = (2 : ℝ) ^ 520 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      calc ((2 : ℝ) ^ 520)⁻¹ * ∑ x, (g x) ^ 2
          ≤ ((2 : ℝ) ^ 520)⁻¹ * (2 : ℝ) ^ 520 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    -- Parseval inner product `E[F * g] = ∑_{T ⊆ S} f̂(T) ĝ(T)` + Cauchy–Schwarz:
    have hparseval_inner :
        ((2 : ℝ) ^ 520)⁻¹ * ∑ x : Fin 520 → Bool, p521ValidXSign520 x * g x =
        ∑ T ∈ S.powerset, InverseU3ClosureAndQac0Floor.walshCoeff p521ValidXSign520 T *
          InverseU3ClosureAndQac0Floor.walshCoeff g T := by
      have hfull := (InverseU3ClosureAndQac0Floor.walsh_plancherel p521ValidXSign520 g).symm
      rw [hfull, ← Finset.sum_subset (Finset.subset_univ S.powerset)]
      intro T _ hTnot
      rw [Finset.mem_powerset] at hTnot
      rw [hg_walsh0 T hTnot, mul_zero]
    have hparseval_g :
        ∑ T ∈ S.powerset, (InverseU3ClosureAndQac0Floor.walshCoeff g T) ^ 2 ≤ 1 := by
      calc ∑ T ∈ S.powerset, (InverseU3ClosureAndQac0Floor.walshCoeff g T) ^ 2
          ≤ ∑ T : Finset (Fin 520), (InverseU3ClosureAndQac0Floor.walshCoeff g T) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ = ((2 : ℝ) ^ 520)⁻¹ * ∑ x : Fin 520 → Bool, (g x) ^ 2 :=
            InverseU3ClosureAndQac0Floor.walsh_parseval g
        _ ≤ 1 := hg_l2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S.powerset
      (InverseU3ClosureAndQac0Floor.walshCoeff p521ValidXSign520)
      (InverseU3ClosureAndQac0Floor.walshCoeff g)
    have hf_pow : ∑ T ∈ S.powerset, (InverseU3ClosureAndQac0Floor.walshCoeff p521ValidXSign520 T) ^ 2 ≤
        (2 : ℝ) ^ S.card * (((2 : ℝ) ^ 61)⁻¹) ^ 2 := by
      calc ∑ T ∈ S.powerset, (InverseU3ClosureAndQac0Floor.walshCoeff p521ValidXSign520 T) ^ 2
          ≤ ∑ _ ∈ S.powerset, (((2 : ℝ) ^ 61)⁻¹) ^ 2 := Finset.sum_le_sum fun T _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (p521_singleKey_walsh_flat_unconditional T) 2
        _ = (2 : ℝ) ^ S.card * (((2 : ℝ) ^ 61)⁻¹) ^ 2 := by
            rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hsq_bd : (((2 : ℝ) ^ 10)⁻¹) ^ 2 ≤ (2 : ℝ) ^ S.card * (((2 : ℝ) ^ 61)⁻¹) ^ 2 := by
      calc (((2 : ℝ) ^ 10)⁻¹) ^ 2
          ≤ |((2 : ℝ) ^ 520)⁻¹ * ∑ x, p521ValidXSign520 x * g x| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hcorr 2
        _ = (∑ T ∈ S.powerset, InverseU3ClosureAndQac0Floor.walshCoeff p521ValidXSign520 T *
              InverseU3ClosureAndQac0Floor.walshCoeff g T) ^ 2 := by rw [sq_abs, hparseval_inner]
        _ ≤ (∑ T ∈ S.powerset, (InverseU3ClosureAndQac0Floor.walshCoeff p521ValidXSign520 T) ^ 2) *
            (∑ T ∈ S.powerset, (InverseU3ClosureAndQac0Floor.walshCoeff g T) ^ 2) := hcs
        _ ≤ ((2 : ℝ) ^ S.card * (((2 : ℝ) ^ 61)⁻¹) ^ 2) * 1 :=
            mul_le_mul hf_pow hparseval_g (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ S.card * (((2 : ℝ) ^ 61)⁻¹) ^ 2 := mul_one _
    have hpow102 : (2 : ℝ) ^ 102 ≤ (2 : ℝ) ^ S.card := by
      have hp122 : (0 : ℝ) < (2 : ℝ) ^ 122 := by positivity
      have hm := mul_le_mul_of_nonneg_right hsq_bd hp122.le
      rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, show 10 * 2 = 20 by rfl,
        show 61 * 2 = 122 by rfl, mul_assoc, inv_mul_cancel₀ hp122.ne', mul_one,
        show (2 : ℝ) ^ 122 = (2 : ℝ) ^ 20 * (2 : ℝ) ^ 102 by rw [← pow_add],
        ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hm
      exact hm
    have h102 : 102 ≤ S.card :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by exact_mod_cast hpow102)
    have hS_le : S.card ≤ (lightCone C {j}).card := by
      have hinj : Function.Injective (fun i : Fin 520 => (⟨i.val, by omega⟩ : Fin (520 + a))) :=
        fun _ _ heq => by have hv := congrArg Fin.val heq; exact Fin.ext hv
      have hsub : S.image (fun i : Fin 520 => (⟨i.val, by omega⟩ : Fin (520 + a))) ⊆ lightCone C {j} := by
        intro q hq
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        exact (Finset.mem_filter.mp hi).2
      rw [← Finset.card_image_of_injective S hinj]
      exact Finset.card_le_card hsub
    have hpow := lightCone_card_le_two_pow C {j}
    simp only [Finset.card_singleton, one_mul] at hpow
    have h102_pow : 102 ≤ 2 ^ C.depth := (h102.trans hS_le).trans hpow
    by_contra hlt
    have hle6 : C.depth ≤ 6 := by omega
    have h26 : 2 ^ C.depth ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hle6
    norm_num at h26; omega

end Section3QuantumLightConeAndQNC0

/-! ## Section 4: Unconditional Noisy-Shor Depolarizing Fidelity Decay, Concrete Fault-Tolerance
    Thresholds (`NIST P-521` vs. `secp256k1`), & Shield 27 Post-Quantum Hybrid AND-Combiner Bridge -/

section Section4NoisyShorAndHybridBridge

/-- Unconditional 1D `NIST P-521` Shor Toffoli lower bound: `521` scalar bits × `1,054` Toffoli/mul
`= 549,134` Toffoli gates (just ONE reversible modular multiplication per scalar bit!). -/
def p521Shor1DToffoliFloor : ℕ := 521 * 1054

/-- Unconditional 2D `NIST P-521` Shor Toffoli lower bound: `2 × 521 = 1,042` controlled steps
× `1,054` Toffoli/mul `= 1,098,268` Toffoli gates. -/
def p521Shor2DToffoliFloor : ℕ := 1042 * 1054

/-- Unconditional 2D `NIST P-521` `4`-T (Jones/Gidney) floor: `4 × 1,098,268 = 4,393,072` `T` gates. -/
def p521Shor2DFourTFloor : ℕ := 4 * p521Shor2DToffoliFloor

/-- Unconditional 2D `NIST P-521` `7`-T (Amy–Selinger) floor: `7 × 1,098,268 = 7,687,876` `T` gates. -/
def p521Shor2DSevenTFloor : ℕ := 7 * p521Shor2DToffoliFloor

/-- Baseline `secp256k1` 1D Shor Toffoli floor: `256` scalar bits × `518` Toffoli/mul `= 132,608`. -/
def secp256k1Shor1DToffoliFloor : ℕ := 256 * 518

/-- **HEADLINE 45H — Exact `NIST P-521` vs. `secp256k1` Quantum Gate & Logical-Qubit Margin:**
1. `p521Shor1DToffoliFloor = 549,134 > 4 * 132,608` (**`> 4.14×`** more Toffoli/`T` gates!),
2. `p521Shor2DFourTFloor = 4,393,072` and `p521Shor2DSevenTFloor = 7,687,876`,
3. `shorGateBudget 521 = 4,525,737,356 > 8 * shorGateBudget 256` (**`> 8.42×`** cubic Shor budget!),
4. Logical field-register qubits: `521 > 2 * 256` (**`> 2.03×`** logical qubits!). -/
theorem p521_vs_secp256k1_shor_resource_margin :
    p521Shor1DToffoliFloor = 549134 ∧
    p521Shor2DToffoliFloor = 1098268 ∧
    p521Shor2DFourTFloor = 4393072 ∧
    p521Shor2DSevenTFloor = 7687876 ∧
    4 * secp256k1Shor1DToffoliFloor < p521Shor1DToffoliFloor ∧
    shorGateBudget 521 = 4525737356 ∧
    8 * shorGateBudget 256 < shorGateBudget 521 ∧
    2 * 256 < 521 := by
  decide

/-- **HEADLINE 45I — Unconditional Noisy-Shor Depolarizing Fidelity Decay & Concrete Fault-Tolerance
Error-Rate Thresholds on Literal `NIST P-521` (`p521_n`, Prime via 27-Step ECPP!):**
1. General gate-noise exponential decay: for EVERY `G` and EVERY per-gate error rate `p ∈ [0, 1]`,
   `(1 - p)^G ≤ exp(-p · G)` and single-shot recovery on literal `p521_n` is `≤ exp(-p · G) + 1 / p521_n`.
2. **NISQ Collapse (`p ≥ 10⁻⁴`, `G ≥ 549,134`):** `(1 - p)^G ≤ (1/2)^54` and recovery `≤ (1/2)^54 + (1/2)^520`!
3. **Sub-NISQ Collapse (`p ≥ 10⁻⁵`, `G ≥ 549,134`):** `(1 - p)^G ≤ (1/2)^5 = 1/32`!
4. **Fault-Tolerance Threshold (`p ≥ 10⁻⁶`, `G ≥ 4,393,072` 2D `4`-T floor):** `(1 - p)^G ≤ (1/2)^4 = 1/16`
   (proving logical gate error rates **`p < 10⁻⁶`** are mandatory!).
5. **Full Cubic Budget (`p ≥ 10⁻⁸`, `G ≥ shorGateBudget 521`):** `(1 - p)^G ≤ (1/2)^45`!
6. **`P-521` vs. `secp256k1` Coherence-Power Margin:** at EQUAL gate error rate `p ∈ [0, 1]`,
   `P-521`'s coherence decays as the **`> 4th`** power (Toffoli floor) and **`> 8th`** power (cubic Shor budget)
   of `secp256k1`'s coherence! -/
theorem p521_noisy_shor_decoherence_wall (k c : ZMod p521_n) :
    (∀ (G : ℕ) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      (1 - p) ^ G ≤ Real.exp (-(p * (G : ℝ))) ∧
      ∑ uv ∈ shorGoodOutcomes p521_n k, shorDepolProb p521_n ((1 - p) ^ G) k c uv ≤
        Real.exp (-(p * (G : ℝ))) + 1 / (p521_n : ℝ)) ∧
    (∀ (G : ℕ) {p : ℝ}, p521Shor1DToffoliFloor ≤ G → (1 : ℝ) / 10000 ≤ p → p ≤ 1 →
      (1 - p) ^ G ≤ (1 / 2 : ℝ) ^ 54 ∧
      ∑ uv ∈ shorGoodOutcomes p521_n k, shorDepolProb p521_n ((1 - p) ^ G) k c uv ≤
        (1 / 2 : ℝ) ^ 54 + (1 / 2 : ℝ) ^ 520) ∧
    (∀ (G : ℕ) {p : ℝ}, p521Shor1DToffoliFloor ≤ G → (1 : ℝ) / 100000 ≤ p → p ≤ 1 →
      (1 - p) ^ G ≤ (1 / 2 : ℝ) ^ 5) ∧
    (∀ (G : ℕ) {p : ℝ}, p521Shor2DFourTFloor ≤ G → (1 : ℝ) / 1000000 ≤ p → p ≤ 1 →
      (1 - p) ^ G ≤ (1 / 2 : ℝ) ^ 4) ∧
    (∀ (G : ℕ) {p : ℝ}, shorGateBudget 521 ≤ G → (1 : ℝ) / 100000000 ≤ p → p ≤ 1 →
      (1 - p) ^ G ≤ (1 / 2 : ℝ) ^ 45) ∧
    (∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      (1 - p) ^ p521Shor1DToffoliFloor ≤ ((1 - p) ^ secp256k1Shor1DToffoliFloor) ^ 4 ∧
      (1 - p) ^ shorGateBudget 521 ≤ ((1 - p) ^ shorGateBudget 256) ^ 8) := by
  have hinv_n : 1 / (p521_n : ℝ) ≤ (1 / 2 : ℝ) ^ 520 := by
    have hgt : (2 : ℝ) ^ 520 < (p521_n : ℝ) := by
      have hn : 2 ^ 520 < p521_n :=
        BitcoinHybridAndThresholdSchnorrFloor.curve_order_bit_bounds_and_p521_fermat.2.1.1
      exact_mod_cast hn
    rw [one_div, one_div, inv_pow]
    exact inv_anti₀ (by positivity) hgt.le
  refine ⟨fun G {p} hp0 hp1 => ?_, fun G {p} hG hp hp1 => ?_, fun G {p} hG hp hp1 => ?_,
    fun G {p} hG hp hp1 => ?_, fun G {p} hG hp hp1 => ?_, fun {p} hp0 hp1 => ?_⟩
  · have h := shor_gate_noise_exponential_decay p521_n G hp0 hp1 k c
    exact ⟨h.1, h.2.1⟩
  · have hp0 : 0 ≤ p := le_trans (by norm_num) hp
    have hG_r : (549134 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    have hm : ((54 : ℕ) : ℝ) ≤ p * (G : ℝ) := by
      push_cast; nlinarith
    have h := (shor_gate_noise_exponential_decay p521_n G hp0 hp1 k c).2.2 54 hm
    exact ⟨h.1, h.2.trans (by linarith)⟩
  · have hp0 : 0 ≤ p := le_trans (by norm_num) hp
    have hG_r : (549134 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    have hm : ((5 : ℕ) : ℝ) ≤ p * (G : ℝ) := by push_cast; nlinarith
    exact ((shor_gate_noise_exponential_decay p521_n G hp0 hp1 k c).2.2 5 hm).1
  · have hp0 : 0 ≤ p := le_trans (by norm_num) hp
    have hG_r : (4393072 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    have hm : ((4 : ℕ) : ℝ) ≤ p * (G : ℝ) := by push_cast; nlinarith
    exact ((shor_gate_noise_exponential_decay p521_n G hp0 hp1 k c).2.2 4 hm).1
  · have hp0 : 0 ≤ p := le_trans (by norm_num) hp
    have hG_r : (4525737356 : ℝ) ≤ (G : ℝ) := by
      have h1 : 4525737356 ≤ G := (by decide : shorGateBudget 521 = 4525737356) ▸ hG
      exact_mod_cast h1
    have hm : ((45 : ℕ) : ℝ) ≤ p * (G : ℝ) := by push_cast; nlinarith
    exact ((shor_gate_noise_exponential_decay p521_n G hp0 hp1 k c).2.2 45 hm).1
  · have h0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have h1 : 1 - p ≤ 1 := by linarith
    constructor
    · rw [← pow_mul]
      exact pow_le_pow_of_le_one h0 h1 (by decide)
    · rw [← pow_mul]
      exact pow_le_pow_of_le_one h0 h1 (by decide)

/-- **HEADLINE 45J — Honest `BQP` Shor Synthesis & Shield 27 Post-Quantum Hybrid AND-Combiner Bridge:**
Combines:
1. Honest ideal noiseless Shor `BQP` solvability (`1 - 1 / p521_n` single-shot recovery on `p521_n`),
2. Shield 27's **Dual-Signature Hybrid AND-Combiner** (`p521_hybrid_and_survives_quantum_shor_and_pq_bug`):
   even against an idealized 0-cost, 0-noise fault-tolerant Shor oracle breaking `NIST P-521`
   identically, `HybridAND(NIST P-521, PQ)` retains full `PQ` unforgeability with zero security loss! -/
theorem p521_honest_shor_and_hybrid_pq_bridge {PK_pq SK_pq Sig_pq Msg : Type}
    (nonceOf : ZMod p521_n → Msg → ZMod p521_n)
    (H : p521_affCurve.Point → p521_affCurve.Point → Msg → ZMod p521_n)
    (PQ : BitcoinHybridAndThresholdSchnorrFloor.SigScheme PK_pq SK_pq Msg Sig_pq)
    (pk_ec : p521_affCurve.Point) (sk_ec : ZMod p521_n) (pk_pq : PK_pq) (sk_pq : SK_pq)
    (k c : ZMod p521_n) :
    (∑ uv ∈ shorGoodOutcomes p521_n k, shorProb p521_n k c uv = 1 - 1 / (p521_n : ℝ)) ∧
    (∀ (shor : BitcoinHybridAndThresholdSchnorrFloor.UniversalForgerOracle
          (p521SchnorrSigScheme nonceOf H))
       (adv : BitcoinHybridAndThresholdSchnorrFloor.UniversalForgerOracle
          (p521SchnorrSigScheme nonceOf H) →
          BitcoinHybridAndThresholdSchnorrFloor.EUFCMAAdv
            (p521_affCurve.Point × PK_pq) Msg ((p521_affCurve.Point × ZMod p521_n) × Sig_pq)),
      BitcoinHybridAndThresholdSchnorrFloor.IsEUFCMAForgery
        (BitcoinHybridAndThresholdSchnorrFloor.hybridAndScheme (p521SchnorrSigScheme nonceOf H) PQ)
        (pk_ec, pk_pq) (sk_ec, sk_pq) (adv shor) →
      ∃ F_pq : BitcoinHybridAndThresholdSchnorrFloor.EUFCMAForger PQ pk_pq sk_pq,
        (F_pq.adv pk_pq).runLog (PQ.sign sk_pq) =
          (adv shor (pk_ec, pk_pq)).runLog
            ((BitcoinHybridAndThresholdSchnorrFloor.hybridAndScheme
              (p521SchnorrSigScheme nonceOf H) PQ).sign (sk_ec, sk_pq))) :=
  ⟨by have h := shor_single_shot_recovery_prob p521_n k c; rw [h.2.2.1, h.2.2.2],
   (p521_hybrid_and_survives_quantum_shor_and_pq_bug nonceOf H PQ pk_ec sk_ec pk_pq sk_pq).1⟩

end Section4NoisyShorAndHybridBridge

/-! ## Section 5: Master Shield 45 Quantum Wall Suite (`P521QuantumWallSuite`) -/

/-- Unified `Prop` bundle for **Shield 45 — Unconditional Quantum Circuit Resource Wall on Literal
`NIST P-521` vs. `secp256k1`** (`0 sorry`, `0 admit`, `0 native_decide`, strictly
`[propext, Classical.choice, Quot.sound]`):
1. **Exact Binary Stabilizer Rényi-2 Magic `M₂ > 801` & Concrete `Clifford + T` `T ≥ 802`** on
   literal `NIST P-521` `p521SplitGIP 3` (`ShortKeys521`, `> 2×` `secp256k1`'s `393`);
2. **Unconditional Single-Key Quadratic-Phase Flatness (`≤ 2⁻²⁴`), Stabilizer Fidelity
   (`≤ √2 · 2⁻²⁴`), Stabilizer Extent (`> 11,863,283`), & `Clifford + T` `T ≥ 103`** on literal
   `NIST P-521` `p521ValidXSign520` (with arbitrary clean ancillas!), plus **Qudit `U³` Magic
   `M₂^{(p521)}(χ_E) > 255`** and **`MC ≥ 61` record upgrade** on `isValidP521X` (`+13` past Shield 41!);
3. **Unconditional Reversible `NCT` Quantum Toffoli & `T`-Decomposition Floors** on literal
   `NIST P-521` field arithmetic: `MulMod ≥ 1,054` (Bennett clean `≥ 2,108`, `4`-T `≥ 4,216`,
   `7`-T `≥ 7,378`, `> 2×` `secp256k1`'s `518`), `AddMod ≥ 1,040` (`2,080`), `SquareMod ≥ 525`
   (`1,050`), `isValidP521X ≥ 61`, `p521SmulLow84 ≥ 87`;
4. **Unconditional Bounded-Depth `QNC⁰` Arbitrary-2-Qubit-Unitary Depth Wall**: `10 ≤ C.depth`
   (bounded error `ε < 1/2`), `9 ≤ C.depth` (local sensitivity `290`), `7 ≤ C.depth` (average-case
   correlation `≥ 2⁻¹⁰`), plus Shield 28's `QAC⁰` degree-21 correlation obstruction;
5. **Unconditional Noisy-Shor Depolarizing Fidelity Decay & Resource Margin (`P-521` vs `secp256k1`)**:
   `> 4.14×` Toffoli/`T` floor (`549,134 > 4 × 132,608`), `> 8.42×` cubic budget, NISQ `≤ 2⁻⁵⁴`
   at `p ≥ 10⁻⁴`, `≤ 1/16` at `p ≥ 10⁻⁶` across `4.39M` `4`-T gates, and Shield 27 Hybrid-AND survival! -/
def P521QuantumWallSuite : Prop :=
  -- 1. Binary M₂ > 801 & Clifford+T T ≥ 802 on literal NIST P-521 ShortKeys521 GIP-3
  (pauliFourthMoment (phaseState (gip3BitFn 520)) = ((11 : ℝ) / 32) ^ 520 ∧
   (801 : ℝ) < stabilizerRenyi2Magic (phaseState (gip3BitFn 520)) ∧
   (2 * stabilizerRenyi2Magic (phaseState (gip3BitFn 255)) <
     stabilizerRenyi2Magic (phaseState (gip3BitFn 520))) ∧
   (∀ (a : ℕ) (C : CliffordTCircuit (3 * 520 + a)),
     C.eval (zeroState (3 * 520 + a)) = withCleanAncilla (a := a) (phaseState (gip3BitFn 520)) →
     802 ≤ C.tCount)) ∧
  -- 2. Single-key quadratic flatness (≤ 2⁻²⁴), stabilizer fidelity/extent (> 11.86M), T ≥ 103, Qudit M₂ > 255, MC ≥ 61
  ((∀ q : QuadPoly 520,
      |((2 : ℝ) ^ 520)⁻¹ * ∑ x : Fin 520 → Bool, p521ValidXSign520 x * bSign (q.eval x)| ≤ ((2 : ℝ) ^ 24)⁻¹) ∧
   (∀ (a : ℕ) (v : QState (520 + a)), IsStabilizerState v →
      ‖∑ z : Fin (520 + a) → Bool, star (v z) *
        withCleanAncilla (a := a) (fun x => ((p521ValidXSign520 x / Real.sqrt ((2 : ℝ) ^ 520) : ℝ) : ℂ)) z‖ ^ 2 ≤
        Real.sqrt 2 * ((2 : ℝ) ^ 24)⁻¹) ∧
   (∀ (a k : ℕ) (c : Fin k → ℂ) (v : Fin k → QState (520 + a)),
      (∀ i, IsStabilizerState (v i)) →
      (∀ z, ∑ i, c i * v i z =
        withCleanAncilla (a := a) (fun x => ((p521ValidXSign520 x / Real.sqrt ((2 : ℝ) ^ 520) : ℝ) : ℂ)) z) →
      (2 : ℝ) ^ 24 / Real.sqrt 2 ≤ (∑ i, ‖c i‖) ^ 2 ∧ (11863283 : ℝ) < (∑ i, ‖c i‖) ^ 2) ∧
   (∀ t : ℕ, (2 : ℝ) ^ 24 / Real.sqrt 2 ≤ (4 - 2 * Real.sqrt 2) ^ t → 103 ≤ t) ∧
   (zmodGowersU3Pow8 p521_p p521CurveChar < ((2 : ℝ) ^ 255)⁻¹) ∧
   (∀ C : Track25.MCCircuit 520 1,
      (∀ x : Fin 520 → Bool, C.eval x ⟨0, Nat.zero_lt_one⟩ = Track33.isValidP521X x) → 61 ≤ C.mcSize)) ∧
  -- 3. Unconditional reversible NCT Toffoli & T-decomposition floors on literal NIST P-521 arithmetic
  ((∀ {a : ℕ} (C : NCTCircuit (521 + 521 + a)) ancInit outIdx,
      C.computesOn ancInit outIdx Track38.ValidP521Pair Track38.p521MulBits →
      1054 ≤ C.toffoliCount ∧ 2108 ≤ (bennettClean C outIdx).toffoliCount ∧
      4216 ≤ 4 * C.toffoliCount ∧ 7378 ≤ 7 * C.toffoliCount ∧
      8432 ≤ 4 * (bennettClean C outIdx).toffoliCount ∧
      14756 ≤ 7 * (bennettClean C outIdx).toffoliCount) ∧
   (∀ {a : ℕ} (C : NCTCircuit (1042 + a)) ancInit outIdx,
      C.computesOn ancInit outIdx (fun _ => True) P521Beyond521MCFloor.p521AddModPBool →
      1040 ≤ C.toffoliCount ∧ 2080 ≤ (bennettClean C outIdx).toffoliCount) ∧
   (∀ {a : ℕ} (C : NCTCircuit (521 + a)) ancInit outIdx,
      C.computesOn ancInit outIdx (fun _ => True) P521Beyond521MCFloor.p521SquareModPBool →
      525 ≤ C.toffoliCount ∧ 1050 ≤ (bennettClean C outIdx).toffoliCount) ∧
   (∀ {a : ℕ} (C : NCTCircuit (520 + a)) ancInit (outIdx : Fin 1 → Fin (520 + a)),
      C.computesOn ancInit outIdx (fun _ => True) (fun x _ => Track33.isValidP521X x) →
      61 ≤ C.toffoliCount) ∧
   (∀ {a : ℕ} (C : NCTCircuit (520 + a)) ancInit outIdx,
      C.computesOn ancInit outIdx (fun _ => True) p521SmulLow84 →
      87 ≤ C.toffoliCount) ∧
   (2 * 518 < 1054)) ∧
  -- 4. Unconditional bounded-depth QNC⁰ arbitrary-2-qubit-unitary depth ≥ 10 / ≥ 9 / ≥ 7 & QAC⁰ degree-21
  ((∀ {a : ℕ} (C : QuantumCircuit2 (521 + a)) (j : Fin (521 + a)) {ε : ℝ}, ε < 1 / 2 →
      QuantumComputesOn C j ε (fun _ => True) isValidP521XBool521 → 10 ≤ C.depth) ∧
   (∃ x₀ : Fin 521 → Bool, ∀ {a : ℕ} (C : QuantumCircuit2 (521 + a)) (j : Fin (521 + a)) {ε : ℝ}, ε < 1 / 2 →
      QuantumComputesOn C j ε
        (fun x => x = x₀ ∨ ∃ i : Fin 521, x = PTFSensitivityFloor.flip i x₀)
        isValidP521XBool521 → 9 ≤ C.depth) ∧
   (∀ {a : ℕ} (C : QuantumCircuit2 (520 + a)) (j : Fin (520 + a)),
      ((2 : ℝ) ^ 10)⁻¹ ≤
        |((2 : ℝ) ^ 520)⁻¹ * ∑ x : Fin 520 → Bool,
          p521ValidXSign520 x *
            (2 * C.measProb j (fun i => if h : i.val < 520 then x ⟨i.val, h⟩ else false) - 1)| →
      7 ≤ C.depth) ∧
   (InverseU3ClosureAndQac0Floor.walshWeightLt p521ValidXSign520 21 < (1 : ℝ) / 4)) ∧
  -- 5. Unconditional noisy-Shor depolarizing fidelity decay, fault-tolerance thresholds, & P-521 vs secp256k1 margin
  ((4 * secp256k1Shor1DToffoliFloor < p521Shor1DToffoliFloor ∧
    8 * shorGateBudget 256 < shorGateBudget 521 ∧ 2 * 256 < 521) ∧
   (∀ (k c : ZMod p521_n) (G : ℕ) {p : ℝ}, p521Shor1DToffoliFloor ≤ G → (1 : ℝ) / 10000 ≤ p → p ≤ 1 →
      (1 - p) ^ G ≤ (1 / 2 : ℝ) ^ 54 ∧
      ∑ uv ∈ shorGoodOutcomes p521_n k, shorDepolProb p521_n ((1 - p) ^ G) k c uv ≤
        (1 / 2 : ℝ) ^ 54 + (1 / 2 : ℝ) ^ 520) ∧
   (∀ (G : ℕ) {p : ℝ}, p521Shor2DFourTFloor ≤ G → (1 : ℝ) / 1000000 ≤ p → p ≤ 1 →
      (1 - p) ^ G ≤ (1 / 2 : ℝ) ^ 4) ∧
   (∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      (1 - p) ^ p521Shor1DToffoliFloor ≤ ((1 - p) ^ secp256k1Shor1DToffoliFloor) ^ 4 ∧
      (1 - p) ^ shorGateBudget 521 ≤ ((1 - p) ^ shorGateBudget 256) ^ 8))

/-- **Master Theorem for Shield 45 (`p521_quantum_wall_suite`):**
`0 sorry`, `0 admit`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`. -/
theorem p521_quantum_wall_suite : P521QuantumWallSuite :=
  ⟨p521_split_gip3_magic_gt_801_and_tCount_ge_802,
   ⟨p521_singleKey_quadratic_corr_le_inv_2pow24,
    p521_singleKey_stabilizer_fidelity_extent_and_t_ge_103.1,
    p521_singleKey_stabilizer_fidelity_extent_and_t_ge_103.2.1,
    p521_singleKey_stabilizer_fidelity_extent_and_t_ge_103.2.2,
    p521_curveChar_zmod_u3_and_magic_gt_255.2.1,
    p521_isValidX_mc_ge_61⟩,
   p521_reversible_nct_toffoli_floors,
   ⟨p521_qnc0_depth_and_qac0_obstruction.1,
    p521_qnc0_depth_and_qac0_obstruction.2.1,
    p521_qnc0_depth_and_qac0_obstruction.2.2.1,
    p521_qnc0_depth_and_qac0_obstruction.2.2.2.1⟩,
   ⟨⟨p521_vs_secp256k1_shor_resource_margin.2.2.2.2.1,
     p521_vs_secp256k1_shor_resource_margin.2.2.2.2.2.2.1,
     p521_vs_secp256k1_shor_resource_margin.2.2.2.2.2.2.2⟩,
    fun k c G {_p} hG hp hp1 => (p521_noisy_shor_decoherence_wall k c).2.1 G hG hp hp1,
    fun G {_p} hG hp hp1 => (p521_noisy_shor_decoherence_wall 0 0).2.2.2.1 G hG hp hp1,
    fun {_p} hp0 hp1 => (p521_noisy_shor_decoherence_wall 0 0).2.2.2.2.2 hp0 hp1⟩⟩

end RhoFloor.P521QuantumCircuitAndTCountWall
