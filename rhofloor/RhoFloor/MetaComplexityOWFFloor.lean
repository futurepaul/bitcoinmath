module

public import RhoFloor.Compression
public import RhoFloor.RandomSelfRedCircuit
public import RhoFloor.HardnessRandomnessFloor
public import RhoFloor.SubmodularEntropyFloor
public import RhoFloor.RangeAvoidance
public import Mathlib.Data.Nat.Log

/-!
# Compression, Rate-Distortion Decompression, One-Way Functions, and Meta-Complexity (`K_circuit` / `MCSP`) on Bitcoin's `secp256k1`

This module unifies four pillars of `rhofloor` directly over `Cslib`'s De Morgan fan-in-2 Boolean
circuits (`BoolCircuit`) and Bitcoin's prime-order elliptic curve `secp256k1`:

1. **Section 1 — Circuit Kolmogorov Complexity (`circuitK`, `circuitKCond`, `circuitDecompSet`) &
   Counting Incompressibility:**
   * Defines bit-indexed circuit Kolmogorov complexity `circuitKAt ℓ hn x` / `circuitK x` as the
     minimum gate count of a single-output `Cslib` `BoolCircuit ℓ 1` computing `i ↦ x i`
     (matching standard `MCSP` / `K_circuit` truth-table complexity; note that multi-output
     `Cslib` `BoolCircuit 0 n` does not charge gates for its `n` output wires, so single-output
     bit-indexed circuits are the mathematically faithful complexity measure for single strings).
   * Defines conditional circuit complexity `circuitKCond` (single-output conditioned on `y`) and
     batch conditional decompression cost `circuitDecompSet S` (minimum gate count of a
     multi-output `BoolCircuit m n` computing `y ↦ x` across a functional set `S` of pairs).
   * Extends `RangeAvoidance`'s circuit-code counting machinery to both single-output strings and
     multi-output `BoolCircuit m n` (`MultiCircuitCode`, `card_multiCircuit_functions_le`),
     proving `circuitK_incompressible_fraction` (strictly more than a `1 - 2^(-k)` fraction of
     strings and of Bitcoin `secp256k1` private keys are incompressible: `> 1 - 2^(-65)` of keys
     have `circuitK > 16`, `> 1 - 2^(-10)` have `circuitK > 20`) and the lookup-table memorization
     floor `secp256k1_lookup_table_size_floor` (`255 * M ≤ k + 256 * L + (2 * L + 3) * s`).

2. **Section 2 — "Public Key as Lossily Compressed Private Key": Information-Theoretic Losslessness
   vs. Shannon Rate-Distortion & Computational Lossy-Decompression Collapse:**
   * Proves exact information-theoretic losslessness of the `secp256k1` public-key map
     (`secp256k1_pubkey_lossless_bijection`, `secp256k1_cond_entropy_zero_given_pubkey`:
     `H(k | k·G) = 0`, `I(k; k·G) = log₂ n`), contrasting with BIP340 `x`-only compression
     (`H(k | x(k·G)) = (n - 1) / n > 0` from `SubmodularEntropyFloor`).
   * Proves a pure-`ℕ` Chernoff binary-entropy upper bound on Hamming ball volumes
     (`hammingBallVolume_binary_chernoff`) and wires directly into `Compression.card_hammingBall`
     to prove the Shannon rate-distortion decompression floor on `secp256k1` keys
     (`secp256k1_rate_distortion_decompression_floor`), with kernel-verified concrete bit floors:
     reconstructing `secp256k1` keys within Hamming distortion `d = 16`, `32`, or `64` requires
     at least `170`, `117`, or `49` bottleneck bits, respectively.
   * Proves that computationally, even **lossy** decompression collapses to full ECDLP / hardcore
     prediction: small-Hamming-ball lossy circuits compile constructively (via `secpVerifyCircuit`)
     into exact ECDLP and Goldreich–Levin solvers (`secp256k1_hamming_ball_circuit_recovery`,
     `secp256k1_lossy_decompressor_breaks_gl`), average Hamming advantage extracts a biased
     single-bit predictor (`secp256k1_lossy_decompressor_yields_biased_bit`), an exact 1-bit LSB
     oracle recovers all 256 bits via halving (`secp256k1_lsb_oracle_recovers_full_key`), and a
     biased Goldreich–Levin predictor uniquely recovers the key
     (`secp256k1_biased_bit_predictor_to_key_recovery`).

3. **Section 3 — Constructive `Cslib` One-Way Functions (`IsOneWayCircuit`, `IsOneWaySecpCircuit`)
   & Forward-vs-Inverse Asymmetry on `secp256k1`:**
   * Instantiates `secpForwardCircuit := RandomSelfRedCircuit.scalarMulGCircuit` (`size < 2^40`),
     proving `secp256k1_forward_easy`, the exact equivalence
     `secp256k1_owf_iff_average_inversion_hard`, worst-case-to-average-case Adleman amplification
     `secp256k1_owf_amplified_by_adleman` (and general-`ε` amplification), and the exact OWF ↔
     conditional-decompression equivalence `secp256k1_owf_iff_conditional_decompression_hard`.

4. **Section 4 — Modern Meta-Complexity (`MCSP` / `K_s` / `IsPRGCompressible`) ↔ PRGs & Bitcoin's
   `secp256k1` Goldreich–Levin PRG:**
   * Formalizes `IsCircuitCompressible` (`MCSP` / bounded `circuitK`) and `IsPRGCompressible`
     (`K^G` / generator range membership, dual to `RangeAvoidance.AvoidsRange`).
   * Proves unconditionally on `Cslib` `BoolCircuit` that any exact or average-case `MCSP` decider
     distinguishes any stretching bit-indexed PRG from uniform (`mcsp_distinguishes_prg`,
     `prg_security_implies_mcsp_hard`).
   * Constructively builds and verifies the `Cslib` Bitcoin Goldreich–Levin PRG circuit
     `secp256k1GLPRGCircuit : BoolCircuit 512 770` (`size ≤ 563,853,580,562 < 2^40`, with
     canonical `reduceModN`), proving `secp256k1_gl_prg_compressible`, the exact gap identity
     `secpGLAdv T = |1/2 - secpGLCompressErr T|`, and end-to-end key recovery
     `secp256k1_mcsp_breaks_ecdlp_gl_prg` (wired directly through
     `HardnessRandomnessFloor.secp256k1_gl_prg_security_implies_ecdlp_recovery`), plus the exact
     256-query circuit compilation `secp256k1_exact_mcsp_builds_exact_ecdlp_circuit`.

### Honest Scope
* We prove the **OWF / PRG → average-case `K_s` / `MCSP` hardness** direction unconditionally on
  `Cslib` `BoolCircuit` (Impagliazzo–Luby / Razborov–Rudich / Kabanets–Cai direction), and on
  single-shot 770-bit `secp256k1GLPRG` outputs (`scalarMulGBudget ≈ 5.6 × 10¹¹ ≫ 770`) we use the
  exact generator-compressibility language `IsPRGCompressible secp256k1GLPRGCircuit` (`K^G` / range
  membership on the structured `(k • G, r, b)` experiment) while proving universal bit-indexed
  `MCSP` (`IsCircuitCompressibleAt`) hardness for every stretching bit-indexed PRG whose output
  length `m` exceeds `O(s log s)`.
* The converse Liu–Pass (2020) theorem (`average-case K^t hard ⇒ OWF exists`) relies on universal
  Turing-machine time-bounded Kolmogorov complexity `K^t` and uniform polynomial-time reductions
  rather than non-uniform fixed-size `Cslib` circuits, and is outside the scope of this module.
-/

@[expose] public section

namespace RhoFloor.MetaComplexityOWFFloor

open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.Compression
open RhoFloor.RandomSelfRed
open RhoFloor.RandomSelfRedCircuit
open RhoFloor.GoldreichLevin
open RhoFloor.HardnessRandomnessFloor
open RhoFloor.SubmodularEntropyFloor
open RhoFloor.RangeAvoidance
open scoped BigOperators

/-! ## Section 1 — Circuit Kolmogorov Complexity (`circuitK`, `circuitKCond`, `circuitDecompSet`) & Counting Incompressibility -/

/-- Cardinality of `RangeAvoidance.CircuitCode ℓ s`: upper bound on distinct functions computed by
`Cslib` `BoolCircuit ℓ 1` circuits of size `≤ s`. -/
def circuitCodeCount (ℓ s : ℕ) : ℕ :=
  (ℓ + s + 1) * (5 * (ℓ + s + 1) ^ 2) ^ s

/-- Cardinality of `MultiCircuitCode m n s`: upper bound on distinct functions computed by
multi-output `Cslib` `BoolCircuit m n` circuits of size `≤ s`. -/
def multiCircuitCodeCount (m n s : ℕ) : ℕ :=
  (m + s + 1) ^ n * (5 * (m + s + 1) ^ 2) ^ s

/-- Finite code space representing any multi-output `Cslib` `BoolCircuit m n` of size `≤ s`:
`n` output wire indices in `Fin (m + s + 1)` plus `s` De Morgan gate codes from `RangeAvoidance`. -/
abbrev MultiCircuitCode (m n s : ℕ) : Type :=
  (Fin n → Fin (m + s + 1)) × (Fin s → GateCode m s)

/-- Exact cardinality of `MultiCircuitCode m n s`. -/
theorem card_multiCircuitCode (m n s : ℕ) :
    Fintype.card (MultiCircuitCode m n s) = multiCircuitCodeCount m n s := by
  simp only [MultiCircuitCode, GateCode, multiCircuitCodeCount, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Boolean.Op.card]
  ring

/-- Encode a multi-output `Cslib` `BoolCircuit m n` of size `≤ s` into `MultiCircuitCode m n s`,
directly reusing `RangeAvoidance.encodeWire` and `RangeAvoidance.encodeProgram`. -/
def encodeMultiCircuit {m n s : ℕ} (C : BoolCircuit m n) (hC : C.size ≤ s) :
    MultiCircuitCode m n s :=
  (fun j => encodeWire hC (C.outputs j), encodeProgram hC C.program)

/-- Decode a `MultiCircuitCode m n s` into the multi-output Boolean function it computes,
directly reusing `RangeAvoidance.evalCodeWire`. -/
def decodeMultiCircuit {m n s : ℕ} (code : MultiCircuitCode m n s) :
    (Fin m → Bool) → (Fin n → Bool) :=
  fun x j => evalCodeWire m s code.2 x (code.1 j).val

/-- Exact round-trip soundness of `encodeMultiCircuit` / `decodeMultiCircuit`, proved by
projecting each output wire onto `RangeAvoidance.decodeCircuit_encodeCircuit`. -/
theorem decodeMultiCircuit_encodeMultiCircuit {m n s : ℕ} (C : BoolCircuit m n) (hC : C.size ≤ s) :
    decodeMultiCircuit (encodeMultiCircuit C hC) = evalBool C := by
  funext x j
  let Cj : BoolCircuit m 1 := C.comapOutputs (fun _ : Fin 1 => j)
  have hCj : Cj.size ≤ s := hC
  exact congrFun (decodeCircuit_encodeCircuit Cj hCj) x

/-- A multi-output Boolean function `f : (Fin m → Bool) → (Fin n → Bool)` is computable by a
`Cslib` `BoolCircuit m n` of size at most `s`. -/
def MultiComputableInSize (m n s : ℕ) (f : (Fin m → Bool) → (Fin n → Bool)) : Prop :=
  ∃ C : BoolCircuit m n, C.size ≤ s ∧ ∀ x : Fin m → Bool, evalBool C x = f x

/-- **Multi-Output Circuit Counting Bound (`card_multiCircuit_functions_le`):**
At most `(m + s + 1) ^ n * (5 * (m + s + 1) ^ 2) ^ s` distinct functions
`(Fin m → Bool) → (Fin n → Bool)` are computable by `Cslib` `BoolCircuit m n` circuits of size
`≤ s`. -/
theorem card_multiCircuit_functions_le (m n s : ℕ) :
    open Classical in
    (Finset.univ.filter fun f : (Fin m → Bool) → (Fin n → Bool) =>
      MultiComputableInSize m n s f).card ≤ multiCircuitCodeCount m n s := by
  classical
  let defaultCode : MultiCircuitCode m n s :=
    (fun _ => ⟨0, by omega⟩, fun _ => (.const false, ⟨0, by omega⟩, ⟨0, by omega⟩))
  let enc : ((Fin m → Bool) → (Fin n → Bool)) → MultiCircuitCode m n s := fun f =>
    if h : MultiComputableInSize m n s f then
      encodeMultiCircuit (Classical.choose h) (Classical.choose_spec h).1
    else defaultCode
  have hsub :
      (Finset.univ.filter fun f : (Fin m → Bool) → (Fin n → Bool) =>
        MultiComputableInSize m n s f) ⊆
      (Finset.univ.filter fun f : (Fin m → Bool) → (Fin n → Bool) =>
        decodeMultiCircuit (enc f) = f) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    simp only [enc, hf, ↓reduceDIte, decodeMultiCircuit_encodeMultiCircuit]
    funext x
    exact (Classical.choose_spec hf).2 x
  calc (Finset.univ.filter fun f : (Fin m → Bool) → (Fin n → Bool) =>
          MultiComputableInSize m n s f).card
      ≤ (Finset.univ.filter fun f : (Fin m → Bool) → (Fin n → Bool) =>
          decodeMultiCircuit (enc f) = f).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (MultiCircuitCode m n s) := card_recovered_le enc decodeMultiCircuit
    _ = multiCircuitCodeCount m n s := card_multiCircuitCode m n s

/-! ### Bit-Indexed Circuit Kolmogorov Complexity (`circuitKAt`, `circuitK`) and Conditional Complexity (`circuitKCond`) -/

/-- A single-output `Cslib` circuit `C : BoolCircuit ℓ 1` **generates** an `n`-bit string `x` if
querying `C` on the `ℓ`-bit index `encodeNat ℓ i.val` outputs `x i` for every `i : Fin n`. -/
def GeneratesString (ℓ : ℕ) {n : ℕ} (C : BoolCircuit ℓ 1) (x : Fin n → Bool) : Prop :=
  ∀ i : Fin n, evalBool C (encodeNat ℓ i.val) 0 = x i

/-- Every `n`-bit string with `n ≤ 2 ^ ℓ` is generated by a `Cslib` lookup-table circuit of size
at most `lookupTableSizeBound ℓ`. -/
theorem exists_generatesString_circuit {ℓ n : ℕ} (hn : n ≤ 2 ^ ℓ) (x : Fin n → Bool) :
    ∃ s : ℕ, ∃ C : BoolCircuit ℓ 1, C.size = s ∧ GeneratesString ℓ C x := by
  let f : (Fin ℓ → Bool) → Bool := fun u =>
    if h : decodeNat u < n then x ⟨decodeNat u, h⟩ else false
  obtain ⟨C, hcomp, _⟩ := exists_lookupTableCircuit f
  refine ⟨C.size, C, rfl, fun i => ?_⟩
  have hev : evalBool C (encodeNat ℓ i.val) 0 = f (encodeNat ℓ i.val) :=
    congrFun (hcomp (encodeNat ℓ i.val)) 0
  rw [hev]
  have hdec : decodeNat (encodeNat ℓ i.val) = i.val :=
    decodeNat_encodeNat ℓ i.val (lt_of_lt_of_le i.isLt hn)
  simp only [f, hdec, i.isLt, ↓reduceDIte]

/-- **Bit-indexed Circuit Kolmogorov Complexity (`circuitKAt`):**
minimum gate count `C.size` of a single-output `Cslib` `BoolCircuit ℓ 1` generating `x : Fin n → Bool`
(where `n ≤ 2 ^ ℓ`). -/
noncomputable def circuitKAt (ℓ : ℕ) {n : ℕ} (hn : n ≤ 2 ^ ℓ) (x : Fin n → Bool) : ℕ :=
  open Classical in
  Nat.find (exists_generatesString_circuit hn x)

/-- **Canonical Circuit Kolmogorov Complexity (`circuitK`):**
`circuitKAt` at the minimal binary index width `ℓ = Nat.clog 2 n`. -/
noncomputable def circuitK {n : ℕ} (x : Fin n → Bool) : ℕ :=
  circuitKAt (Nat.clog 2 n) (Nat.le_pow_clog (by decide : 1 < 2) n) x

theorem circuitKAt_le_iff {ℓ n : ℕ} (hn : n ≤ 2 ^ ℓ) (x : Fin n → Bool) (s : ℕ) :
    circuitKAt ℓ hn x ≤ s ↔ ∃ C : BoolCircuit ℓ 1, C.size ≤ s ∧ GeneratesString ℓ C x := by
  classical
  constructor
  · intro hle
    obtain ⟨C, hsz, hgen⟩ := Nat.find_spec (exists_generatesString_circuit hn x)
    exact ⟨C, hsz.symm ▸ hle, hgen⟩
  · rintro ⟨C, hsz, hgen⟩
    exact le_trans (Nat.find_min' (exists_generatesString_circuit hn x) ⟨C, rfl, hgen⟩) hsz

theorem circuitK_le_iff {n : ℕ} (x : Fin n → Bool) (s : ℕ) :
    circuitK x ≤ s ↔
      ∃ C : BoolCircuit (Nat.clog 2 n) 1, C.size ≤ s ∧ GeneratesString (Nat.clog 2 n) C x :=
  circuitKAt_le_iff (Nat.le_pow_clog (by decide : 1 < 2) n) x s

theorem circuitKAt_le_lookupTable {ℓ n : ℕ} (hn : n ≤ 2 ^ ℓ) (x : Fin n → Bool) :
    circuitKAt ℓ hn x ≤ lookupTableSizeBound ℓ := by
  let f : (Fin ℓ → Bool) → Bool := fun u =>
    if h : decodeNat u < n then x ⟨decodeNat u, h⟩ else false
  obtain ⟨C, hcomp, hsz⟩ := exists_lookupTableCircuit f
  rw [circuitKAt_le_iff]
  refine ⟨C, hsz, fun i => ?_⟩
  have hev : evalBool C (encodeNat ℓ i.val) 0 = f (encodeNat ℓ i.val) :=
    congrFun (hcomp (encodeNat ℓ i.val)) 0
  rw [hev]
  have hdec : decodeNat (encodeNat ℓ i.val) = i.val :=
    decodeNat_encodeNat ℓ i.val (lt_of_lt_of_le i.isLt hn)
  simp only [f, hdec, i.isLt, ↓reduceDIte]

/-- Conditional single-output generation: `C : BoolCircuit (m + ℓ) 1` generates `x` given side
information `y : Fin m → Bool`. -/
def GeneratesStringCond (ℓ : ℕ) {m n : ℕ} (C : BoolCircuit (m + ℓ) 1)
    (x : Fin n → Bool) (y : Fin m → Bool) : Prop :=
  ∀ i : Fin n, evalBool C (Fin.append y (encodeNat ℓ i.val)) 0 = x i

theorem exists_generatesStringCond_circuit {ℓ m n : ℕ} (hn : n ≤ 2 ^ ℓ)
    (x : Fin n → Bool) (y : Fin m → Bool) :
    ∃ s : ℕ, ∃ C : BoolCircuit (m + ℓ) 1, C.size = s ∧ GeneratesStringCond ℓ C x y := by
  obtain ⟨s, C, hsz, hgen⟩ := exists_generatesString_circuit hn x
  let C' : BoolCircuit (m + ℓ) 1 := C.mapInputs (Fin.natAdd m)
  refine ⟨s, C', hsz, fun i => ?_⟩
  have hmap : evalBool C' (Fin.append y (encodeNat ℓ i.val)) =
      evalBool C (encodeNat ℓ i.val) := by
    simp only [C', evalBool, Circuit.eval_mapInputs, Fin.append_comp_natAdd]
  rw [hmap]
  exact hgen i

/-- **Conditional Circuit Kolmogorov Complexity (`circuitKCondAt`):**
minimum gate count of a `BoolCircuit (m + ℓ) 1` generating `x : Fin n → Bool` given `y : Fin m → Bool`. -/
noncomputable def circuitKCondAt (ℓ : ℕ) {m n : ℕ} (hn : n ≤ 2 ^ ℓ)
    (x : Fin n → Bool) (y : Fin m → Bool) : ℕ :=
  open Classical in
  Nat.find (exists_generatesStringCond_circuit hn x y)

/-- **Canonical Conditional Circuit Kolmogorov Complexity (`circuitKCond`):**
`circuitKCondAt` at `ℓ = Nat.clog 2 n`. -/
noncomputable def circuitKCond {m n : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) : ℕ :=
  circuitKCondAt (Nat.clog 2 n) (Nat.le_pow_clog (by decide : 1 < 2) n) x y

theorem circuitKCondAt_le_iff {ℓ m n : ℕ} (hn : n ≤ 2 ^ ℓ)
    (x : Fin n → Bool) (y : Fin m → Bool) (s : ℕ) :
    circuitKCondAt ℓ hn x y ≤ s ↔
      ∃ C : BoolCircuit (m + ℓ) 1, C.size ≤ s ∧ GeneratesStringCond ℓ C x y := by
  classical
  constructor
  · intro hle
    obtain ⟨C, hsz, hgen⟩ := Nat.find_spec (exists_generatesStringCond_circuit hn x y)
    exact ⟨C, hsz.symm ▸ hle, hgen⟩
  · rintro ⟨C, hsz, hgen⟩
    exact le_trans (Nat.find_min' (exists_generatesStringCond_circuit hn x y) ⟨C, rfl, hgen⟩) hsz

/-- Conditioning on side information `y` never increases circuit Kolmogorov complexity (zero
overhead via `Circuit.mapInputs`). -/
theorem circuitKCond_le_circuitK {m n : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    circuitKCond x y ≤ circuitK x := by
  classical
  obtain ⟨C, hsz, hgen⟩ :=
    Nat.find_spec (exists_generatesString_circuit (Nat.le_pow_clog (by decide : 1 < 2) n) x)
  rw [circuitKCond, circuitKCondAt_le_iff]
  refine ⟨C.mapInputs (Fin.natAdd m), ?_, fun i => ?_⟩
  · change C.size ≤ circuitK x
    exact le_of_eq hsz
  · have hmap : evalBool (C.mapInputs (Fin.natAdd m)) (Fin.append y (encodeNat (Nat.clog 2 n) i.val)) =
        evalBool C (encodeNat (Nat.clog 2 n) i.val) := by
      simp only [evalBool, Circuit.eval_mapInputs, Fin.append_comp_natAdd]
    rw [hmap]
    exact hgen i

/-! ### Batch Conditional Circuit Decompression Cost (`circuitDecompSet`) -/

/-- A finite relation `S` of `(input, output)` pairs is functional if every input determines at most
one output. -/
def IsFunctionalSet {m n : ℕ} (S : Finset ((Fin m → Bool) × (Fin n → Bool))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2

/-- A multi-output circuit `C : BoolCircuit m n` decompresses every `(y, x) ∈ S`. -/
def DecompressesSet {m n : ℕ} (C : BoolCircuit m n)
    (S : Finset ((Fin m → Bool) × (Fin n → Bool))) : Prop :=
  ∀ p ∈ S, evalBool C p.1 = p.2

/-- Helper: gather `n` single-output circuits into a single `BoolCircuit m n`. -/
private theorem gather_boolCircuits {m n b : ℕ} (f : (Fin m → Bool) → (Fin n → Bool))
    (hf : ∀ j : Fin n, ∃ C : BoolCircuit m 1, C.size ≤ b ∧ ∀ x, evalBool C x 0 = f x j) :
    ∃ C : BoolCircuit m n, C.size ≤ n * b ∧ ∀ x, evalBool C x = f x := by
  induction n with
  | zero =>
    refine ⟨Circuit.wiring _ Fin.elim0, by simp, fun x => funext fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨C0, hC0_sz, hC0_ev⟩ := ih (fun x j => f x j.castSucc) (fun j => hf j.castSucc)
    obtain ⟨Cl, hCl_sz, hCl_ev⟩ := hf (Fin.last k)
    refine ⟨C0.append Cl, ?_, ?_⟩
    · simp only [Circuit.size_append, Nat.succ_mul]
      omega
    · intro x
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [evalBool, Circuit.eval_append, Fin.append_right_eq_snoc] using hCl_ev x
      · simpa [evalBool, Circuit.eval_append, Fin.append_right_eq_snoc] using congrFun (hC0_ev x) i

/-- Every functional finite set `S` of `(y, x)` pairs is decompressed by some `BoolCircuit m n`. -/
theorem exists_decompressesSet {m n : ℕ} {S : Finset ((Fin m → Bool) × (Fin n → Bool))}
    (hfun : IsFunctionalSet S) :
    ∃ s : ℕ, ∃ C : BoolCircuit m n, C.size = s ∧ DecompressesSet C S := by
  classical
  let f : (Fin m → Bool) → (Fin n → Bool) := fun y =>
    if h : ∃ p ∈ S, p.1 = y then (Classical.choose h).2 else fun _ => false
  have hf_eq : ∀ p ∈ S, f p.1 = p.2 := by
    intro p hp
    have hex : ∃ q ∈ S, q.1 = p.1 := ⟨p, hp, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    exact hfun (Classical.choose hex) (Classical.choose_spec hex).1 p hp (Classical.choose_spec hex).2
  obtain ⟨C, _, hC_ev⟩ := gather_boolCircuits (b := lookupTableSizeBound m) f fun j => by
    obtain ⟨Cj, hcomp, hsz⟩ := exists_lookupTableCircuit (fun y => f y j)
    exact ⟨Cj, hsz, fun y => congrFun (hcomp y) 0⟩
  exact ⟨C.size, C, rfl, fun p hp => (hC_ev p.1).trans (hf_eq p hp)⟩

/-- **Batch Conditional Circuit Decompression Cost (`circuitDecompSet`):**
minimum gate count `C.size` of a `Cslib` `BoolCircuit m n` decompressing `y ↦ x` on every pair
`(y, x) ∈ S`. -/
noncomputable def circuitDecompSet {m n : ℕ}
    (S : Finset ((Fin m → Bool) × (Fin n → Bool))) (hfun : IsFunctionalSet S) : ℕ :=
  open Classical in
  Nat.find (exists_decompressesSet hfun)

theorem circuitDecompSet_le_iff {m n : ℕ}
    (S : Finset ((Fin m → Bool) × (Fin n → Bool))) (hfun : IsFunctionalSet S) (s : ℕ) :
    circuitDecompSet S hfun ≤ s ↔ ∃ C : BoolCircuit m n, C.size ≤ s ∧ DecompressesSet C S := by
  classical
  constructor
  · intro hle
    obtain ⟨C, hsz, hdec⟩ := Nat.find_spec (exists_decompressesSet hfun)
    exact ⟨C, hsz.symm ▸ hle, hdec⟩
  · rintro ⟨C, hsz, hdec⟩
    exact le_trans (Nat.find_min' (exists_decompressesSet hfun) ⟨C, rfl, hdec⟩) hsz

/-! ### Circuit Counting / Incompressibility Theorems -/

/-- Set of `n`-bit strings with `circuitKAt ℓ hn x ≤ s`. -/
noncomputable def circuitKAtLeSet (ℓ : ℕ) {n : ℕ} (hn : n ≤ 2 ^ ℓ) (s : ℕ) :
    Finset (Fin n → Bool) :=
  open Classical in
  Finset.univ.filter fun x => circuitKAt ℓ hn x ≤ s

/-- Set of `n`-bit strings with `s < circuitK x` (incompressible at threshold `s`). -/
noncomputable def incompressibleSet (n s : ℕ) : Finset (Fin n → Bool) :=
  open Classical in
  Finset.univ.filter fun x : Fin n → Bool => s < circuitK x

theorem mem_circuitKAtLeSet {ℓ n : ℕ} (hn : n ≤ 2 ^ ℓ) (s : ℕ) (x : Fin n → Bool) :
    x ∈ circuitKAtLeSet ℓ hn s ↔ circuitKAt ℓ hn x ≤ s := by
  unfold circuitKAtLeSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_incompressibleSet {n s : ℕ} (x : Fin n → Bool) :
    x ∈ incompressibleSet n s ↔ s < circuitK x := by
  unfold incompressibleSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Exact Counting Bound on `circuitKAt`-Compressible Strings (`card_circuitKAt_le`):**
For any `n ≤ 2 ^ ℓ` and size bound `s`, at most `circuitCodeCount ℓ s` strings in `{0, 1}^n` have
`circuitKAt ℓ hn x ≤ s`. Directly reuses `RangeAvoidance.card_boolCircuit_truthTables_le`. -/
theorem card_circuitKAt_le {ℓ n : ℕ} (hn : n ≤ 2 ^ ℓ) (s : ℕ) :
    (circuitKAtLeSet ℓ hn s).card ≤ circuitCodeCount ℓ s := by
  classical
  let restrictStr : ((Fin ℓ → Bool) → Bool) → (Fin n → Bool) :=
    fun f i => f (encodeNat ℓ i.val)
  have hsub : circuitKAtLeSet ℓ hn s ⊆
      (Finset.univ.filter fun f : (Fin ℓ → Bool) → Bool => ComputableInSize ℓ s f).image
        restrictStr := by
    intro x hx
    simp only [circuitKAtLeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [circuitKAt_le_iff] at hx
    obtain ⟨C, hsz, hgen⟩ := hx
    refine Finset.mem_image.mpr ⟨fun u => evalBool C u 0, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨C, hsz, fun _ => rfl⟩
    · funext i
      exact hgen i
  calc (circuitKAtLeSet ℓ hn s).card
      ≤ ((Finset.univ.filter fun f : (Fin ℓ → Bool) → Bool => ComputableInSize ℓ s f).image
          restrictStr).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun f : (Fin ℓ → Bool) → Bool => ComputableInSize ℓ s f).card :=
          Finset.card_image_le
    _ ≤ circuitCodeCount ℓ s := card_boolCircuit_truthTables_le ℓ s

/-- **Circuit Counting / Incompressibility Fraction Theorem (`circuitK_incompressible_fraction`):**
For EVERY string length `n`, circuit-size bound `s`, and deficit `k : ℕ`, whenever
`2 ^ k * circuitCodeCount (Nat.clog 2 n) s < 2 ^ n`, strictly more than a **`1 - 2^(-k)`** fraction
of all strings in `{0, 1}^n` are incompressible (`s < circuitK x`), expressed in exact pure-`ℕ`
form as `(2 ^ k - 1) * 2 ^ n < 2 ^ k * (incompressibleSet n s).card`. -/
theorem circuitK_incompressible_fraction (n s k : ℕ)
    (hcount : 2 ^ k * circuitCodeCount (Nat.clog 2 n) s < 2 ^ n) :
    (2 ^ k - 1) * 2 ^ n < 2 ^ k * (incompressibleSet n s).card := by
  classical
  have hn : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
  let comp := circuitKAtLeSet (Nat.clog 2 n) hn s
  have hpart : (incompressibleSet n s).card + comp.card = 2 ^ n := by
    have hunion : incompressibleSet n s ∪ comp = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, mem_incompressibleSet, comp,
        mem_circuitKAtLeSet, circuitK]
      exact iff_true_intro (lt_or_ge s (circuitKAt (Nat.clog 2 n) hn x))
    have hdisj : Disjoint (incompressibleSet n s) comp := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rw [mem_incompressibleSet, circuitK] at h1
      rw [mem_circuitKAtLeSet] at h2
      exact Nat.not_lt.mpr h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hcomp_le : comp.card ≤ circuitCodeCount (Nat.clog 2 n) s := card_circuitKAt_le hn s
  have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hmul : 2 ^ k * (incompressibleSet n s).card + 2 ^ k * comp.card = 2 ^ k * 2 ^ n := by
    rw [← Nat.mul_add, hpart]
  have hcomp_lt : 2 ^ k * comp.card < 2 ^ n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (2 ^ k) hcomp_le) hcount
  have hsub : (2 ^ k - 1) * 2 ^ n + 2 ^ n = 2 ^ k * 2 ^ n := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (2 ^ n) hpow_pos)]
  omega

/-- Set of Bitcoin `secp256k1` private keys `x : ZMod Secp256k1.n` with `s < circuitK (encodeNat 256 x.val)`. -/
noncomputable def secpIncompressibleKeys (s : ℕ) : Finset (ZMod Secp256k1.n) :=
  open Classical in
  Finset.univ.filter fun x : ZMod Secp256k1.n => s < circuitK (encodeNat 256 x.val)

theorem encodeNat_secp_injective :
    Function.Injective (fun x : ZMod Secp256k1.n => encodeNat 256 x.val) := by
  intro x y hxy
  apply ZMod.val_injective Secp256k1.n
  exact encodeNat_injective_on (lt_trans (ZMod.val_lt x) Secp256k1.n_bit_bounds.2)
    (lt_trans (ZMod.val_lt y) Secp256k1.n_bit_bounds.2) hxy

theorem clog_two_256 : Nat.clog 2 256 = 8 := by
  simpa using Nat.clog_pow 2 8 (by decide : 1 < 2)

/-- **Incompressibility of Bitcoin `secp256k1` Private Keys (`secp256k1_keys_circuitK_incompressible`):**
Whenever `2 ^ k * circuitCodeCount 8 s < Secp256k1.n`, strictly more than a `1 - 2^(-k)` fraction
of all `n` Bitcoin private keys have `s < circuitK (encodeNat 256 x.val)`. -/
theorem secp256k1_keys_circuitK_incompressible (s k : ℕ)
    (hcount : 2 ^ k * circuitCodeCount 8 s < Secp256k1.n) :
    (2 ^ k - 1) * Secp256k1.n < 2 ^ k * (secpIncompressibleKeys s).card := by
  classical
  have hn : 256 ≤ 2 ^ Nat.clog 2 256 := Nat.le_pow_clog (by decide : 1 < 2) 256
  let compKeys : Finset (ZMod Secp256k1.n) :=
    Finset.univ.filter fun x : ZMod Secp256k1.n => circuitK (encodeNat 256 x.val) ≤ s
  have hpart : (secpIncompressibleKeys s).card + compKeys.card = Secp256k1.n := by
    have hunion : secpIncompressibleKeys s ∪ compKeys = Finset.univ := by
      ext x
      simp only [secpIncompressibleKeys, compKeys, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact iff_true_intro (lt_or_ge s (circuitK (encodeNat 256 x.val)))
    have hdisj : Disjoint (secpIncompressibleKeys s) compKeys := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [secpIncompressibleKeys, compKeys, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      exact Nat.not_lt.mpr h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  have hcomp_le : compKeys.card ≤ circuitCodeCount 8 s := by
    have hcard_inj : compKeys.card ≤ (circuitKAtLeSet (Nat.clog 2 256) hn s).card := by
      refine Finset.card_le_card_of_injOn (fun x : ZMod Secp256k1.n => encodeNat 256 x.val) ?_ ?_
      · intro x hx
        simp only [compKeys, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Finset.mem_coe, mem_circuitKAtLeSet]
        exact hx
      · intro x _ y _ hxy
        exact encodeNat_secp_injective hxy
    calc compKeys.card
        ≤ (circuitKAtLeSet (Nat.clog 2 256) hn s).card := hcard_inj
      _ ≤ circuitCodeCount (Nat.clog 2 256) s := card_circuitKAt_le hn s
      _ = circuitCodeCount 8 s := by rw [clog_two_256]
  have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hmul : 2 ^ k * (secpIncompressibleKeys s).card + 2 ^ k * compKeys.card =
      2 ^ k * Secp256k1.n := by
    rw [← Nat.mul_add, hpart]
  have hcomp_lt : 2 ^ k * compKeys.card < Secp256k1.n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (2 ^ k) hcomp_le) hcount
  have hsub : (2 ^ k - 1) * Secp256k1.n + Secp256k1.n = 2 ^ k * Secp256k1.n := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hpow_pos)]
  omega

/-- Concrete Bitcoin corollary: strictly more than **`1 - 2^(-65)`** of all `secp256k1` private
keys have bit-indexed circuit Kolmogorov complexity strictly greater than `16` gates. -/
theorem secp256k1_keys_circuitK_gt_16 :
    (2 ^ 65 - 1) * Secp256k1.n < 2 ^ 65 * (secpIncompressibleKeys 16).card :=
  secp256k1_keys_circuitK_incompressible 16 65 (by norm_num [circuitCodeCount, Secp256k1.n])

/-- Concrete Bitcoin corollary: strictly more than **`1 - 2^(-10)`** of all `secp256k1` private
keys have bit-indexed circuit Kolmogorov complexity strictly greater than `20` gates. -/
theorem secp256k1_keys_circuitK_gt_20 :
    (2 ^ 10 - 1) * Secp256k1.n < 2 ^ 10 * (secpIncompressibleKeys 20).card :=
  secp256k1_keys_circuitK_incompressible 20 10 (by norm_num [circuitCodeCount, Secp256k1.n])

/-! ### Lookup-Table Circuit Size Floor on `secp256k1` Keys -/

/-- A `b`-bit indexed `BoolCircuit b 256` memorizes an `M`-entry table `T : Fin M → ZMod n` of
`secp256k1` private keys (`M ≤ 2 ^ b`). -/
def MemorizesSecpTable (b M : ℕ) (C : BoolCircuit b 256) (T : Fin M → ZMod Secp256k1.n) : Prop :=
  ∀ i : Fin M, (decodeNat (evalBool C (encodeNat b i.val)) : ZMod Secp256k1.n) = T i

/-- Set of `M`-entry `secp256k1` key tables memorizable by some `BoolCircuit b 256` of size `≤ s`. -/
noncomputable def memorizableSecpTables (b M s : ℕ) : Finset (Fin M → ZMod Secp256k1.n) :=
  open Classical in
  Finset.univ.filter fun T : Fin M → ZMod Secp256k1.n =>
    ∃ C : BoolCircuit b 256, C.size ≤ s ∧ MemorizesSecpTable b M C T

/-- At most `multiCircuitCodeCount b 256 s` distinct `M`-entry `secp256k1` key tables can be
memorized by `BoolCircuit b 256` circuits of size `≤ s`. -/
theorem card_memorizableSecpTables_le (b M s : ℕ) :
    (memorizableSecpTables b M s).card ≤ multiCircuitCodeCount b 256 s := by
  classical
  let extract : ((Fin b → Bool) → (Fin 256 → Bool)) → (Fin M → ZMod Secp256k1.n) :=
    fun f i => (decodeNat (f (encodeNat b i.val)) : ZMod Secp256k1.n)
  have hsub : memorizableSecpTables b M s ⊆
      (Finset.univ.filter fun f : (Fin b → Bool) → (Fin 256 → Bool) =>
        MultiComputableInSize b 256 s f).image extract := by
    intro T hT
    simp only [memorizableSecpTables, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨C, hsz, hmem⟩ := hT
    refine Finset.mem_image.mpr ⟨evalBool C, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨C, hsz, fun _ => rfl⟩
    · funext i
      exact hmem i
  calc (memorizableSecpTables b M s).card
      ≤ ((Finset.univ.filter fun f : (Fin b → Bool) → (Fin 256 → Bool) =>
          MultiComputableInSize b 256 s f).image extract).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun f : (Fin b → Bool) → (Fin 256 → Bool) =>
          MultiComputableInSize b 256 s f).card := Finset.card_image_le
    _ ≤ multiCircuitCodeCount b 256 s := card_multiCircuit_functions_le b 256 s

/-- **Lookup-Table Circuit Size Floor on `secp256k1` (`secp256k1_lookup_table_size_floor`):**
If `BoolCircuit b 256` circuits of size `≤ s` can memorize at least a `pNum / pDen` fraction of all
`n ^ M` tables of `M` `secp256k1` private keys, then:
1. Exact pure-`ℕ` counting inequality:
   `pNum * Secp256k1.n ^ M ≤ pDen * ((b + s + 1) ^ 256 * (5 * (b + s + 1) ^ 2) ^ s)`.
2. Explicit `Ω(255 · M / log(b + s))` gate lower bound: for any wire-index bit-width `L` with
   `b + s + 1 ≤ 2 ^ L` and deficit `k` with `pDen ≤ 2 ^ k * pNum` (`0 < pNum`),
   `255 * M ≤ k + 256 * L + (2 * L + 3) * s`. -/
theorem secp256k1_lookup_table_size_floor (b M s pNum pDen : ℕ)
    (hfrac : pNum * Secp256k1.n ^ M ≤ pDen * (memorizableSecpTables b M s).card) :
    pNum * Secp256k1.n ^ M ≤ pDen * multiCircuitCodeCount b 256 s ∧
      ∀ (L k : ℕ), b + s + 1 ≤ 2 ^ L → 0 < pNum → pDen ≤ 2 ^ k * pNum →
        255 * M ≤ k + 256 * L + (2 * L + 3) * s := by
  have h1 : pNum * Secp256k1.n ^ M ≤ pDen * multiCircuitCodeCount b 256 s :=
    le_trans hfrac (Nat.mul_le_mul_left pDen (card_memorizableSecpTables_le b M s))
  refine ⟨h1, fun L k hL hpNum hk => ?_⟩
  have hcode : multiCircuitCodeCount b 256 s ≤ 2 ^ (256 * L + (2 * L + 3) * s) := by
    unfold multiCircuitCodeCount
    have hpow256 : (b + s + 1) ^ 256 ≤ 2 ^ (256 * L) := by
      calc (b + s + 1) ^ 256 ≤ (2 ^ L) ^ 256 := Nat.pow_le_pow_left hL 256
        _ = 2 ^ (256 * L) := by rw [← pow_mul, mul_comm]
    have hgate : 5 * (b + s + 1) ^ 2 ≤ 2 ^ (2 * L + 3) := by
      calc 5 * (b + s + 1) ^ 2
          ≤ 8 * (2 ^ L) ^ 2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hL 2)
        _ = 2 ^ 3 * 2 ^ (2 * L) := by rw [← pow_mul, mul_comm L 2]; norm_num
        _ = 2 ^ (2 * L + 3) := by rw [← pow_add, add_comm]
    have hgates : (5 * (b + s + 1) ^ 2) ^ s ≤ 2 ^ ((2 * L + 3) * s) := by
      calc (5 * (b + s + 1) ^ 2) ^ s ≤ (2 ^ (2 * L + 3)) ^ s := Nat.pow_le_pow_left hgate s
        _ = 2 ^ ((2 * L + 3) * s) := by rw [← pow_mul]
    calc (b + s + 1) ^ 256 * (5 * (b + s + 1) ^ 2) ^ s
        ≤ 2 ^ (256 * L) * 2 ^ ((2 * L + 3) * s) := Nat.mul_le_mul hpow256 hgates
      _ = 2 ^ (256 * L + (2 * L + 3) * s) := (pow_add 2 _ _).symm
  have hn_pow : 2 ^ (255 * M) ≤ Secp256k1.n ^ M := by
    calc 2 ^ (255 * M) = (2 ^ 255) ^ M := by rw [pow_mul]
      _ ≤ Secp256k1.n ^ M := Nat.pow_le_pow_left Secp256k1.n_bit_bounds.1 M
  have hmul : pNum * 2 ^ (255 * M) ≤ pNum * 2 ^ (k + 256 * L + (2 * L + 3) * s) := by
    calc pNum * 2 ^ (255 * M)
        ≤ pNum * Secp256k1.n ^ M := Nat.mul_le_mul_left pNum hn_pow
      _ ≤ pDen * multiCircuitCodeCount b 256 s := h1
      _ ≤ (2 ^ k * pNum) * 2 ^ (256 * L + (2 * L + 3) * s) := Nat.mul_le_mul hk hcode
      _ = pNum * (2 ^ k * 2 ^ (256 * L + (2 * L + 3) * s)) := by ring
      _ = pNum * 2 ^ (k + 256 * L + (2 * L + 3) * s) := by rw [← pow_add, Nat.add_assoc]
  have hle_pow : 2 ^ (255 * M) ≤ 2 ^ (k + 256 * L + (2 * L + 3) * s) :=
    Nat.le_of_mul_le_mul_left hmul hpNum
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle_pow


/-! ## Section 2 — "Public Key as Lossily Compressed Private Key": Information-Theoretic Losslessness vs. Rate-Distortion Decompression Floor -/

/-! ### 2A. Information-Theoretic Losslessness (`H(k | k·G) = 0`) vs. `x`-Only Compression -/

/-- **Information-Theoretic Losslessness of `secp256k1` Public Keys (`secp256k1_pubkey_lossless_bijection`):**
The public-key map `k ↦ k • G` is an exact bijection onto `Secp256k1.Subgroup`, its 513-bit
encoding `k ↦ encodeSecpPoint (k • G)` is injective, and there exists an exact mathematical
left-inverse decoder `dec : (Fin 513 → Bool) → ZMod Secp256k1.n` recovering every private key. -/
theorem secp256k1_pubkey_lossless_bijection :
    Function.Bijective (fun k : ZMod Secp256k1.n => k • Secp256k1.gen) ∧
    Function.Injective (fun k : ZMod Secp256k1.n => encodeSecpPoint (k • Secp256k1.gen)) ∧
    ∃ dec : (Fin 513 → Bool) → ZMod Secp256k1.n,
      ∀ k : ZMod Secp256k1.n, dec (encodeSecpPoint (k • Secp256k1.gen)) = k := by
  have hinj : Function.Injective (fun k : ZMod Secp256k1.n => encodeSecpPoint (k • Secp256k1.gen)) :=
    encodeSecpPoint_injective.comp Secp256k1.smul_gen_bijective.injective
  refine ⟨Secp256k1.smul_gen_bijective, hinj, ?_⟩
  classical
  refine ⟨fun bits => if h : ∃ k : ZMod Secp256k1.n, encodeSecpPoint (k • Secp256k1.gen) = bits
      then Classical.choose h else 0, fun k => ?_⟩
  have hex : ∃ k' : ZMod Secp256k1.n,
      encodeSecpPoint (k' • Secp256k1.gen) = encodeSecpPoint (k • Secp256k1.gen) := ⟨k, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact hinj (Classical.choose_spec hex)

/-- Helper: Shannon entropy of an injective function of a uniform finite random variable equals
`log₂ |Ω|`. -/
private theorem H_uniform_of_injective {Ω α : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α]
    {f : Ω → α} (hf : Function.Injective f) :
    H (uniform Ω) f = Real.logb 2 (Fintype.card Ω) := by
  classical
  unfold H shannonEntropy
  have hsupp : ∀ x : α, x ∉ Finset.univ.image f → entTerm (((uniform Ω).map f).p x) = 0 := by
    intro x hx
    have hp0 : ((uniform Ω).map f).p x = 0 := by
      simp only [FinDist.map]
      apply Finset.sum_eq_zero
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact absurd (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩) hx
    simp [entTerm, hp0]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun x _ hx => hsupp x hx)]
  rw [Finset.sum_image (fun a _ b _ h => hf h)]
  have hval : ∀ w : Ω, ((uniform Ω).map f).p (f w) = (Fintype.card Ω : ℝ)⁻¹ := by
    intro w
    simp only [FinDist.map, uniform]
    have hfilt : (Finset.univ.filter fun v : Ω => f v = f w) = {w} := by
      ext v; simp [hf.eq_iff]
    rw [hfilt, Finset.sum_singleton]
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  simp_rw [hval, entTerm, ite_eq_right (not_le.mpr hpos)]
  simp [Real.logb_inv, Fintype.card_ne_zero]

/-- **Zero Conditional Entropy Given Full Public Key vs. `x`-Only Compression
(`secp256k1_cond_entropy_zero_given_pubkey`):**
Information-theoretically, the full `secp256k1` public key loses **zero** bits of entropy about
the private key (`H(k | k·G) = 0`, `H(k | encode(k·G)) = 0`, `I(k; encode(k·G)) = log₂ n`),
in sharp contrast to BIP340 `x`-only compression where `H(k | x(k·G)) = (n - 1) / n > 0`. -/
theorem secp256k1_cond_entropy_zero_given_pubkey :
    condEntropy secpUniform id secpPublicKey = 0 ∧
    condEntropy secpUniform id encodedKey = 0 ∧
    mutualInfo secpUniform id encodedKey = Real.logb 2 Secp256k1.n ∧
    condEntropy secpUniform id keyX = ((Secp256k1.n - 1 : ℕ) : ℝ) / Secp256k1.n ∧
    0 < condEntropy secpUniform id keyX := by
  have hpair1 : H secpUniform (fun k : ZMod Secp256k1.n => (id k, secpPublicKey k)) =
      Real.logb 2 Secp256k1.n := by
    simpa [secpUniform, ZMod.card] using
      H_uniform_of_injective (Ω := ZMod Secp256k1.n)
        (f := fun k => (id k, secpPublicKey k)) (fun _ _ h => congrArg Prod.fst h)
  have hpair2 : H secpUniform (fun k : ZMod Secp256k1.n => (id k, encodedKey k)) =
      Real.logb 2 Secp256k1.n := by
    simpa [secpUniform, ZMod.card] using
      H_uniform_of_injective (Ω := ZMod Secp256k1.n)
        (f := fun k => (id k, encodedKey k)) (fun _ _ h => congrArg Prod.fst h)
  have hpk : H secpUniform secpPublicKey = Real.logb 2 Secp256k1.n :=
    secp256k1_pubkey_entropy_eq_log2_n
  have henc : H secpUniform encodedKey = Real.logb 2 Secp256k1.n := by
    have hinj : Function.Injective encodedKey :=
      encodeSecpPoint_injective.comp Secp256k1.smul_gen_bijective.injective
    simpa [secpUniform, ZMod.card] using H_uniform_of_injective (Ω := ZMod Secp256k1.n) hinj
  have hid : H secpUniform (id : ZMod Secp256k1.n → ZMod Secp256k1.n) = Real.logb 2 Secp256k1.n := by
    simpa [secpUniform, ZMod.card] using
      H_uniform_of_injective (Ω := ZMod Secp256k1.n) (f := id) Function.injective_id
  have hcond1 : condEntropy secpUniform id secpPublicKey = 0 := by
    unfold condEntropy; rw [hpair1, hpk, sub_self]
  have hcond2 : condEntropy secpUniform id encodedKey = 0 := by
    unfold condEntropy; rw [hpair2, henc, sub_self]
  have hmi : mutualInfo secpUniform id encodedKey = Real.logb 2 Secp256k1.n := by
    unfold mutualInfo; rw [hid, hcond2, sub_zero]
  have hx : condEntropy secpUniform id keyX = ((Secp256k1.n - 1 : ℕ) : ℝ) / Secp256k1.n :=
    secp256k1_cond_entropy_given_xCoord
  have hx_pos : 0 < condEntropy secpUniform id keyX := by
    rw [hx]
    have h1 : (0 : ℝ) < ((Secp256k1.n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < Secp256k1.n - 1 by decide)
    have h2 : (0 : ℝ) < (Secp256k1.n : ℝ) := Nat.cast_pos.mpr Secp256k1.n_prime.pos
    exact div_pos h1 h2
  exact ⟨hcond1, hcond2, hmi, hx, hx_pos⟩

/-! ### 2B. Shannon Rate-Distortion Decompression Floor on `secp256k1` Private Keys -/

/-- **Pure-`ℕ` Chernoff Binary-Entropy Bound on Hamming Ball Volume (`hammingBallVolume_binary_chernoff`):**
For any `d ≤ m` and integers `a, b` with `2 * a ≤ b` (so `a / b ≤ 1/2`),
`a ^ d * (b - a) ^ (m - d) * hammingBallVolume 2 m d ≤ b ^ m`.
Choosing `a / b = d / m` yields the exact binary-entropy bound `V(m, d) ≤ 2 ^ (m · H₂(d / m))`
without any binomial recursion in the kernel. -/
theorem hammingBallVolume_binary_chernoff (m d a b : ℕ) (hd : d ≤ m) (hab : 2 * a ≤ b) :
    a ^ d * (b - a) ^ (m - d) * hammingBallVolume 2 m d ≤ b ^ m := by
  unfold hammingBallVolume
  have hsimp : (∑ k ∈ Finset.range (d + 1), m.choose k * (2 - 1) ^ k) =
      ∑ k ∈ Finset.range (d + 1), m.choose k := by
    refine Finset.sum_congr rfl fun k _ => by simp
  rw [hsimp, Finset.mul_sum]
  have hle_ba : a ≤ b - a := by omega
  have hterm : ∀ k ∈ Finset.range (d + 1),
      a ^ d * (b - a) ^ (m - d) * m.choose k ≤ a ^ k * (b - a) ^ (m - k) * m.choose k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkd : k ≤ d := by omega
    have hpow : a ^ d * (b - a) ^ (m - d) ≤ a ^ k * (b - a) ^ (m - k) := by
      calc a ^ d * (b - a) ^ (m - d)
          = a ^ k * a ^ (d - k) * (b - a) ^ (m - d) := by
              rw [← pow_add, Nat.add_sub_of_le hkd]
        _ ≤ a ^ k * (b - a) ^ (d - k) * (b - a) ^ (m - d) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle_ba (d - k)))
        _ = a ^ k * (b - a) ^ ((d - k) + (m - d)) := by rw [mul_assoc, ← pow_add]
        _ = a ^ k * (b - a) ^ (m - k) := by
              congr 2; omega
    exact Nat.mul_le_mul_right (m.choose k) hpow
  have hsub : Finset.range (d + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_mono (by omega)
  calc ∑ k ∈ Finset.range (d + 1), a ^ d * (b - a) ^ (m - d) * m.choose k
      ≤ ∑ k ∈ Finset.range (d + 1), a ^ k * (b - a) ^ (m - k) * m.choose k :=
          Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.range (m + 1), a ^ k * (b - a) ^ (m - k) * m.choose k :=
          Finset.sum_le_sum_of_subset hsub
    _ = (a + (b - a)) ^ m := (add_pow a (b - a) m).symm
    _ = b ^ m := by rw [Nat.add_sub_of_le (by omega : a ≤ b)]

/-- **Shannon Rate-Distortion Decompression Floor on `secp256k1` Keys
(`secp256k1_rate_distortion_decompression_floor`):**
Any bounded-rate compressor–decompressor `(enc, dec)` passing through a finite bottleneck `β`
that reconstructs at least a `pNum / pDen` fraction of Bitcoin `secp256k1` private keys within
Hamming distortion `≤ d` bits MUST satisfy
`pNum * Secp256k1.n ≤ pDen * (Fintype.card β * hammingBallVolume 2 256 d)`. -/
theorem secp256k1_rate_distortion_decompression_floor {β : Type*} [Fintype β]
    (enc : ZMod Secp256k1.n → β) (dec : β → (Fin 256 → Bool)) (d pNum pDen : ℕ)
    (hfrac : pNum * Secp256k1.n ≤
      pDen * (Finset.univ.filter fun k : ZMod Secp256k1.n =>
        hammingDist (encodeNat 256 k.val) (dec (enc k)) ≤ d).card) :
    pNum * Secp256k1.n ≤ pDen * (Fintype.card β * hammingBallVolume 2 256 d) := by
  classical
  let good : Finset (ZMod Secp256k1.n) :=
    Finset.univ.filter fun k : ZMod Secp256k1.n =>
      hammingDist (encodeNat 256 k.val) (dec (enc k)) ≤ d
  have hsub : good.image (fun k : ZMod Secp256k1.n => encodeNat 256 k.val) ⊆
      Finset.univ.biUnion fun b : β => hammingBall (dec b) d := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hammingBall, Finset.mem_filter]
    exact ⟨enc k, hk⟩
  have hcard : good.card ≤ Fintype.card β * hammingBallVolume 2 256 d := by
    calc good.card
        = (good.image (fun k : ZMod Secp256k1.n => encodeNat 256 k.val)).card :=
            (Finset.card_image_of_injective good encodeNat_secp_injective).symm
      _ ≤ (Finset.univ.biUnion fun b : β => hammingBall (dec b) d).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ b : β, (hammingBall (dec b) d).card := Finset.card_biUnion_le
      _ = ∑ _b : β, hammingBallVolume 2 256 d := by
            refine Finset.sum_congr rfl fun b _ => ?_
            simpa only [Fintype.card_bool] using card_hammingBall (dec b) d
      _ = Fintype.card β * hammingBallVolume 2 256 d := by
            simp [Finset.sum_const, Finset.card_univ]
  exact le_trans hfrac (Nat.mul_le_mul_left pDen hcard)

/-- Bit-budget specialization: any `B`-bit bottleneck reconstructing 100% of `secp256k1` keys
within Hamming distortion `≤ d` must satisfy `Secp256k1.n ≤ 2 ^ B * hammingBallVolume 2 256 d`. -/
theorem secp256k1_rate_distortion_bit_floor (B d : ℕ)
    (enc : ZMod Secp256k1.n → (Fin B → Bool)) (dec : (Fin B → Bool) → (Fin 256 → Bool))
    (hrec : ∀ k : ZMod Secp256k1.n, hammingDist (encodeNat 256 k.val) (dec (enc k)) ≤ d) :
    Secp256k1.n ≤ 2 ^ B * hammingBallVolume 2 256 d := by
  have hfrac : 1 * Secp256k1.n ≤
      1 * (Finset.univ.filter fun k : ZMod Secp256k1.n =>
        hammingDist (encodeNat 256 k.val) (dec (enc k)) ≤ d).card := by
    rw [Finset.filter_true_of_mem (fun k _ => hrec k), Finset.card_univ, ZMod.card]
  have h := secp256k1_rate_distortion_decompression_floor enc dec d 1 1 hfrac
  simpa only [one_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

private theorem secp256k1_rate_distortion_bits_ge_of_chernoff
    (B d a b Bmin : ℕ) (hd : d ≤ 256) (hab : 2 * a ≤ b)
    (hnum : 2 ^ Bmin * b ^ 256 < Secp256k1.n * (a ^ d * (b - a) ^ (256 - d)))
    (hfloor : Secp256k1.n ≤ 2 ^ B * hammingBallVolume 2 256 d) :
    Bmin + 1 ≤ B := by
  by_contra hlt
  have hB_le : B ≤ Bmin := by omega
  have hch := hammingBallVolume_binary_chernoff 256 d a b hd hab
  have h1 : Secp256k1.n * (a ^ d * (b - a) ^ (256 - d)) ≤ 2 ^ Bmin * b ^ 256 := by
    calc Secp256k1.n * (a ^ d * (b - a) ^ (256 - d))
        ≤ (2 ^ B * hammingBallVolume 2 256 d) * (a ^ d * (b - a) ^ (256 - d)) :=
            Nat.mul_le_mul_right _ hfloor
      _ = 2 ^ B * (a ^ d * (b - a) ^ (256 - d) * hammingBallVolume 2 256 d) := by ring
      _ ≤ 2 ^ Bmin * b ^ 256 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hB_le) hch
  omega

/-- Concrete rate-distortion floor (`d = 16`, 6.25% bit error): reconstructing `secp256k1` keys
within Hamming distortion `≤ 16` bits requires at least **`170` bottleneck bits**. -/
theorem secp256k1_rate_distortion_d16_floor (B : ℕ)
    (enc : ZMod Secp256k1.n → (Fin B → Bool)) (dec : (Fin B → Bool) → (Fin 256 → Bool))
    (hrec : ∀ k : ZMod Secp256k1.n, hammingDist (encodeNat 256 k.val) (dec (enc k)) ≤ 16) :
    170 ≤ B :=
  secp256k1_rate_distortion_bits_ge_of_chernoff B 16 1 16 169 (by decide) (by decide)
    (by norm_num [Secp256k1.n]) (secp256k1_rate_distortion_bit_floor B 16 enc dec hrec)

/-- Concrete rate-distortion floor (`d = 32`, 12.5% bit error): reconstructing `secp256k1` keys
within Hamming distortion `≤ 32` bits requires at least **`117` bottleneck bits**. -/
theorem secp256k1_rate_distortion_d32_floor (B : ℕ)
    (enc : ZMod Secp256k1.n → (Fin B → Bool)) (dec : (Fin B → Bool) → (Fin 256 → Bool))
    (hrec : ∀ k : ZMod Secp256k1.n, hammingDist (encodeNat 256 k.val) (dec (enc k)) ≤ 32) :
    117 ≤ B :=
  secp256k1_rate_distortion_bits_ge_of_chernoff B 32 1 8 116 (by decide) (by decide)
    (by norm_num [Secp256k1.n]) (secp256k1_rate_distortion_bit_floor B 32 enc dec hrec)

/-- Concrete rate-distortion floor (`d = 64`, 25% bit error): reconstructing `secp256k1` keys
within Hamming distortion `≤ 64` bits requires at least **`49` bottleneck bits**. -/
theorem secp256k1_rate_distortion_d64_floor (B : ℕ)
    (enc : ZMod Secp256k1.n → (Fin B → Bool)) (dec : (Fin B → Bool) → (Fin 256 → Bool))
    (hrec : ∀ k : ZMod Secp256k1.n, hammingDist (encodeNat 256 k.val) (dec (enc k)) ≤ 64) :
    49 ≤ B :=
  secp256k1_rate_distortion_bits_ge_of_chernoff B 64 1 4 48 (by decide) (by decide)
    (by norm_num [Secp256k1.n]) (secp256k1_rate_distortion_bit_floor B 64 enc dec hrec)

/-! ### 2C. Computational Lossy-Decompression → Hardcore / Exact Key-Recovery Collapse -/

/-- Verified circuit computing bitwise XOR with a constant `w`-bit mask `e` (`≤ w` gates). -/
def xorConstBuilt (w : ℕ) (e : Fin w → Bool) : Built w w (fun x => vecXor x e) w :=
  (gather 1 w (fun x => vecXor x e) fun i =>
    if he : e i then
      (gateNot i).spec fun x => by
        funext j; fin_cases j; simp [word, vecXor, he]
    else
      ((Built.wire fun (_ : Fin 1) => i).budget (by omega)).spec fun x => by
        funext j; fin_cases j
        have hf : e i = false := Bool.eq_false_iff.mpr he
        simp [word, vecXor, hf]).budget (by simp)

/-- Candidate `secp256k1` scalar obtained by XORing lossy estimate `xhat` with error mask `e`. -/
def maskSolve (xhat e : Fin 256 → Bool) : ZMod Secp256k1.n :=
  (decodeNat (vecXor xhat e) : ZMod Secp256k1.n)

def maskSingleBranchOverhead : ℕ := 256 + reduceModNBudget + secpVerifyBudget
def maskBranchOverhead : ℕ := maskSingleBranchOverhead + mergeBranchBudget

def maskCand (e : Fin 256 → Bool) :
    Checked (raw 256) scalarBits (fun x => maskSolve x e) (256 + reduceModNBudget) :=
  ((Checked.ofBuilt (a := raw 256) (b := raw 256) (f := fun x => vecXor x e)
    (xorConstBuilt 256 e) (fun _ => rfl)).seq reduceModN).spec (fun _ => rfl)

noncomputable def maskBranch (e : Fin 256 → Bool) :
    Checked (prodEnc (raw 256) encodeSecpPoint) (prodEnc word scalarBits)
      (fun p => (decide (maskSolve p.1 e • Secp256k1.gen = p.2), maskSolve p.1 e))
      maskSingleBranchOverhead :=
  (((Checked.fst.seq (maskCand e)).keep).seq
    ((((Checked.snd.seq Checked.snd).pair Checked.fst).seq secpVerify).pair Checked.fst)).spec
    (fun _ => rfl) |>.cost (by unfold maskSingleBranchOverhead; omega)

def maskLoopSpec :
    (k : ℕ) → (Fin k → Fin 256 → Bool) → (Fin 256 → Bool) × Secp256k1.Subgroup →
      Bool × ZMod Secp256k1.n
  | 0, _, _ => (false, 0)
  | k + 1, masks, p =>
    let c := maskSolve p.1 (masks 0)
    if decide (c • Secp256k1.gen = p.2) then (true, c)
    else maskLoopSpec k (masks ∘ Fin.succ) p

noncomputable def maskLoop :
    (k : ℕ) → (masks : Fin k → Fin 256 → Bool) →
    Checked (prodEnc (raw 256) encodeSecpPoint) (prodEnc word scalarBits)
      (maskLoopSpec k masks) (k * maskBranchOverhead + muxOverhead)
  | 0, _ =>
    (Checked.const (a := prodEnc (raw 256) encodeSecpPoint) (prodEnc word scalarBits)
      (false, (0 : ZMod Secp256k1.n))).cost (by simp [muxOverhead])
  | k + 1, masks =>
    (((maskBranch (masks 0)).pair (maskLoop k (masks ∘ Fin.succ))).seq mergeBranch).spec
      (fun p => by
        simp only [maskLoopSpec]
        by_cases h : maskSolve p.1 (masks 0) • Secp256k1.gen = p.2
        · simp [h]
        · simp [h])
    |>.cost (by simp only [maskBranchOverhead, Nat.succ_mul]; omega)

theorem maskLoopSpec_sound :
    ∀ (k : ℕ) (masks : Fin k → Fin 256 → Bool) (xhat : Fin 256 → Bool) (Q : Secp256k1.Subgroup),
      (maskLoopSpec k masks (xhat, Q)).1 = true →
        (maskLoopSpec k masks (xhat, Q)).2 • Secp256k1.gen = Q
  | 0, _, _, _, h => by simp [maskLoopSpec] at h
  | k + 1, masks, xhat, Q, h => by
    simp only [maskLoopSpec] at h ⊢
    by_cases h0 : maskSolve xhat (masks 0) • Secp256k1.gen = Q
    · simp [h0]
    · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact maskLoopSpec_sound k (masks ∘ Fin.succ) xhat Q h

theorem maskLoopSpec_complete :
    ∀ (k : ℕ) (masks : Fin k → Fin 256 → Bool) (xhat : Fin 256 → Bool) (Q : Secp256k1.Subgroup),
      (∃ i : Fin k, maskSolve xhat (masks i) • Secp256k1.gen = Q) →
        (maskLoopSpec k masks (xhat, Q)).1 = true
  | 0, _, _, _, ⟨i, _⟩ => i.elim0
  | k + 1, masks, xhat, Q, ⟨i, hi⟩ => by
    simp only [maskLoopSpec]
    by_cases h0 : maskSolve xhat (masks 0) • Secp256k1.gen = Q
    · simp [h0]
    · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
      refine Fin.cases ?_ (fun j => ?_) i hi
      · intro hzero; exact absurd hzero h0
      · intro hj; exact maskLoopSpec_complete k (masks ∘ Fin.succ) xhat Q ⟨j, hj⟩

/-- Verified `Checked` wrapper for `hammingMaskSolverCircuit` with explicit left-associated budget. -/
noncomputable def hammingMaskSolverChecked (D : BoolCircuit 513 256) (k : ℕ)
    (masks : Fin k → Fin 256 → Bool) :
    Checked encodeSecpPoint scalarBits
      (fun Q => (maskLoopSpec k masks (evalBool D (encodeSecpPoint Q), Q)).2)
      (D.size + k * maskBranchOverhead + muxOverhead) :=
  (((((oracleChecked D).keep).seq (maskLoop k masks)).seq Checked.snd).spec
    (fun _ => rfl)).cost (by omega)

/-- Constructive `Cslib` verified mask-list solver circuit (`513 → 256`): runs `D` ONCE, tests
every mask `masks i` via `secpVerifyCircuit`, and outputs the unique verified scalar. -/
noncomputable def hammingMaskSolverCircuit (D : BoolCircuit 513 256) (k : ℕ)
    (masks : Fin k → Fin 256 → Bool) : BoolCircuit 513 256 :=
  (hammingMaskSolverChecked D k masks).circuit

theorem hammingMaskSolverCircuit_size_le (D : BoolCircuit 513 256) (k : ℕ)
    (masks : Fin k → Fin 256 → Bool) :
    (hammingMaskSolverCircuit D k masks).size ≤
      D.size + k * maskBranchOverhead + muxOverhead :=
  (hammingMaskSolverChecked D k masks).size_le

theorem hammingMaskSolverCircuit_solves_of_exists (D : BoolCircuit 513 256) (k : ℕ)
    (masks : Fin k → Fin 256 → Bool) (x : ZMod Secp256k1.n)
    (hcov : ∃ i : Fin k,
      maskSolve (evalBool D (encodeSecpPoint (x • Secp256k1.gen))) (masks i) • Secp256k1.gen =
        x • Secp256k1.gen) :
    solvesSecpAt (hammingMaskSolverCircuit D k masks) x := by
  have hev : evalBool (hammingMaskSolverCircuit D k masks) (encodeSecpPoint (x • Secp256k1.gen)) =
      scalarBits (maskLoopSpec k masks
        (evalBool D (encodeSecpPoint (x • Secp256k1.gen)), x • Secp256k1.gen)).2 :=
    (hammingMaskSolverChecked D k masks).eval_eq (x • Secp256k1.gen)
  unfold solvesSecpAt
  rw [hev, decode_zbits scalarBound, ZMod.natCast_zmod_val]
  have hok := maskLoopSpec_complete k masks _ (x • Secp256k1.gen) hcov
  have hsmul := maskLoopSpec_sound k masks _ (x • Secp256k1.gen) hok
  exact Secp256k1.smul_gen_bijective.1 hsmul

/-- The closed Hamming ball of radius `d` around `0` in `{0, 1}^256`. -/
def zeroHammingBall (d : ℕ) : Finset (Fin 256 → Bool) :=
  hammingBall (fun _ : Fin 256 => false) d

theorem zeroHammingBall_eq (d : ℕ) :
    zeroHammingBall d = hammingBall (fun _ : Fin 256 => false) d := rfl

attribute [irreducible] zeroHammingBall

theorem card_zeroHammingBall (d : ℕ) :
    (zeroHammingBall d).card = hammingBallVolume 2 256 d := by
  rw [zeroHammingBall_eq]
  simpa only [Fintype.card_bool] using card_hammingBall (fun _ : Fin 256 => false) d

/-- Enumeration of all masks in `zeroHammingBall d`. -/
noncomputable def hammingBallMasks (d : ℕ) : Fin (zeroHammingBall d).card → Fin 256 → Bool :=
  fun i => ((zeroHammingBall d).equivFin.symm i).1

theorem exists_hammingBallMasks_eq (d : ℕ) (e : Fin 256 → Bool) (he : e ∈ zeroHammingBall d) :
    ∃ i : Fin (zeroHammingBall d).card, hammingBallMasks d i = e :=
  ⟨(zeroHammingBall d).equivFin ⟨e, he⟩, by simp only [hammingBallMasks, Equiv.symm_apply_apply]⟩

/-- Constructive `Cslib` verified Hamming-ball solver circuit (`513 → 256`): runs a lossy
decompressor `D` ONCE, tests every mask in `hammingBall 0 d` via `secpVerifyCircuit`, and outputs
the unique verified canonical private key whenever `D(k • G)` lands within Hamming distance `≤ d`. -/
noncomputable def hammingBallSolverCircuit (D : BoolCircuit 513 256) (d : ℕ) :
    BoolCircuit 513 256 :=
  hammingMaskSolverCircuit D (zeroHammingBall d).card (hammingBallMasks d)

theorem hammingBallSolverCircuit_size_le (D : BoolCircuit 513 256) (d : ℕ) :
    (hammingBallSolverCircuit D d).size ≤
      D.size + hammingBallVolume 2 256 d * maskBranchOverhead + muxOverhead := by
  calc (hammingBallSolverCircuit D d).size
      ≤ D.size + (zeroHammingBall d).card * maskBranchOverhead + muxOverhead :=
          hammingMaskSolverCircuit_size_le D (zeroHammingBall d).card (hammingBallMasks d)
    _ = D.size + hammingBallVolume 2 256 d * maskBranchOverhead + muxOverhead := by
          rw [card_zeroHammingBall d]

theorem hammingBallSolverCircuit_solves_of_dist (D : BoolCircuit 513 256) (d : ℕ)
    (k : ZMod Secp256k1.n)
    (hdist : hammingDist (encodeNat 256 k.val) (evalBool D (encodeSecpPoint (k • Secp256k1.gen))) ≤ d) :
    solvesSecpAt (hammingBallSolverCircuit D d) k := by
  let xhat := evalBool D (encodeSecpPoint (k • Secp256k1.gen))
  let diff : Fin 256 → Bool := vecXor (encodeNat 256 k.val) xhat
  have hdiff_mem : diff ∈ zeroHammingBall d := by
    rw [zeroHammingBall_eq]
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
    have hEq : hammingDist diff (fun _ => false) = hammingDist (encodeNat 256 k.val) xhat := by
      unfold hammingDist
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, diff, vecXor]
      cases encodeNat 256 k.val j <;> cases xhat j <;> decide
    rw [hEq]
    exact hdist
  have hxor_rec : vecXor xhat diff = encodeNat 256 k.val := by
    funext j
    simp only [diff, vecXor]
    cases encodeNat 256 k.val j <;> cases xhat j <;> rfl
  obtain ⟨i, hi⟩ := exists_hammingBallMasks_eq d diff hdiff_mem
  refine hammingMaskSolverCircuit_solves_of_exists D (zeroHammingBall d).card (hammingBallMasks d) k
    ⟨i, ?_⟩
  rw [hi]
  unfold maskSolve
  change (decodeNat (vecXor xhat diff) : ZMod Secp256k1.n) • Secp256k1.gen = k • Secp256k1.gen
  rw [hxor_rec, decodeNat_encodeNat 256 k.val (lt_trans (ZMod.val_lt k) Secp256k1.n_bit_bounds.2),
    ZMod.natCast_zmod_val]

/-- **Lossy Hamming-Ball Decompressor → Exact `Cslib` Key-Recovery Circuit
(`secp256k1_hamming_ball_circuit_recovery`):**
If a lossy `Cslib` circuit `D : BoolCircuit 513 256` reconstructs at least a `pNum / pDen` fraction
of `secp256k1` keys (`0 < pNum`) within Hamming distortion `≤ d` bits, then:
1. `hammingBallSolverCircuit D d` solves `secp256k1` **exactly** on that `pNum / pDen` fraction
   in size `≤ D.size + hammingBallVolume 2 256 d * maskBranchOverhead + muxOverhead`;
2. Composing with Adleman derandomization (`RandomSelfRedCircuit.secp256k1_adleman_exact_circuit_of_any_prob`)
   produces a **`100%`-exact `BoolCircuit 513 256`** solving EVERY `secp256k1` key! -/
theorem secp256k1_hamming_ball_circuit_recovery (D : BoolCircuit 513 256) (d pNum pDen : ℕ)
    (hp : 0 < pNum)
    (hlossy : pNum * Secp256k1.n ≤
      pDen * (Finset.univ.filter fun k : ZMod Secp256k1.n =>
        hammingDist (encodeNat 256 k.val)
          (evalBool D (encodeSecpPoint (k • Secp256k1.gen))) ≤ d).card) :
    SolvesSecpWithProb (hammingBallSolverCircuit D d) pNum pDen ∧
    (hammingBallSolverCircuit D d).size ≤
      D.size + hammingBallVolume 2 256 d * maskBranchOverhead + muxOverhead ∧
    ∃ Cexact : BoolCircuit 513 256,
      SolvesSecpExact Cexact ∧
      Cexact.size ≤ (256 * pDen) *
        (D.size + hammingBallVolume 2 256 d * maskBranchOverhead + muxOverhead) +
        (256 * pDen) * branchOverhead + muxOverhead := by
  classical
  have hsub : (Finset.univ.filter fun k : ZMod Secp256k1.n =>
      hammingDist (encodeNat 256 k.val) (evalBool D (encodeSecpPoint (k • Secp256k1.gen))) ≤ d) ⊆
      secpSuccessSet (hammingBallSolverCircuit D d) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [secpSuccessSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hammingBallSolverCircuit_solves_of_dist D d k hk
  have hprob : SolvesSecpWithProb (hammingBallSolverCircuit D d) pNum pDen :=
    le_trans hlossy (Nat.mul_le_mul_left pDen (Finset.card_le_card hsub))
  have hsz := hammingBallSolverCircuit_size_le D d
  obtain ⟨Cexact, hexact, hCsz⟩ :=
    secp256k1_adleman_exact_circuit_of_any_prob (hammingBallSolverCircuit D d) pNum pDen hp hprob
  refine ⟨hprob, hsz, Cexact, hexact, ?_⟩
  calc Cexact.size
      ≤ (256 * pDen) * (hammingBallSolverCircuit D d).size +
          (256 * pDen) * branchOverhead + muxOverhead := hCsz
    _ ≤ (256 * pDen) * (D.size + hammingBallVolume 2 256 d * maskBranchOverhead + muxOverhead) +
          (256 * pDen) * branchOverhead + muxOverhead := by
          gcongr

/-! ### Verified Binary Inner-Product Circuit (`innerProdCircuit`) -/

/-- Exact recursive splitting of `GoldreichLevin.innerProdMod2` on `Fin (w + 1)`. -/
private theorem innerProdMod2_succ {w : ℕ} (x r : Fin (w + 1) → Bool) :
    innerProdMod2 x r = xor (x 0 && r 0) (innerProdMod2 (x ∘ Fin.succ) (r ∘ Fin.succ)) := by
  unfold innerProdMod2
  have hsplit : (Finset.univ.filter fun i : Fin (w + 1) => x i && r i).card =
      (if x 0 && r 0 then 1 else 0) +
        (Finset.univ.filter fun i : Fin w => x i.succ && r i.succ).card := by
    let sTail : Finset (Fin (w + 1)) :=
      (Finset.univ.filter fun i : Fin w => x i.succ && r i.succ).image Fin.succ
    have hcard_tail : sTail.card =
        (Finset.univ.filter fun i : Fin w => x i.succ && r i.succ).card :=
      Finset.card_image_of_injective _ (Fin.succ_injective w)
    have hzero_not_mem : (0 : Fin (w + 1)) ∉ sTail := by
      simp [sTail]
    by_cases h0 : (x 0 && r 0) = true
    · have heq : (Finset.univ.filter fun i : Fin (w + 1) => x i && r i) = insert 0 sTail := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, Finset.mem_insert, true_or]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.succ_ne_zero, false_or, sTail, Finset.mem_image]
          exact ⟨fun hj => ⟨j, hj, rfl⟩, fun ⟨j', hj', heq⟩ => Fin.succ_injective w heq ▸ hj'⟩
      rw [heq, Finset.card_insert_of_notMem hzero_not_mem, hcard_tail, h0]
      simp [Nat.add_comm]
    · have hf : (x 0 && r 0) = false := Bool.eq_false_iff.mpr h0
      have heq : (Finset.univ.filter fun i : Fin (w + 1) => x i && r i) = sTail := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf, Bool.false_eq_true,
            false_iff]
          exact hzero_not_mem
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sTail, Finset.mem_image]
          exact ⟨fun hj => ⟨j, hj, rfl⟩, fun ⟨j', hj', heq⟩ => Fin.succ_injective w heq ▸ hj'⟩
      rw [heq, hcard_tail, hf]
      simp
  rw [hsplit]
  set c := (Finset.univ.filter fun i : Fin w => x i.succ && r i.succ).card
  change (((if x 0 && r 0 then 1 else 0) + c) % 2 == 1) = xor (x 0 && r 0) (c % 2 == 1)
  cases hb : (x 0 && r 0) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Bool.false_xor]
  | true =>
    simp only [↓reduceIte, Bool.true_xor]
    rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
    · have h1' : (1 + c) % 2 = 1 := by omega
      simp only [h0, h1']; decide
    · have h0' : (1 + c) % 2 = 0 := by omega
      simp only [h1, h0']; decide

/-- Gate upper bound for `innerProdCircuit w` (`5 * w + 1` De Morgan gates). -/
def innerProdBudget (w : ℕ) : ℕ := 1 + 5 * w

/-- Verified `Cslib` De Morgan circuit computing `GoldreichLevin.innerProdMod2 x r` on
`Fin (w + w) → Bool` (`Fin.append x r`) in `≤ 1 + 5 * w` gates. -/
def innerProdBuilt : (w : ℕ) →
    Built (w + w) 1 (fun u => word (innerProdMod2 (left u) (right u))) (innerProdBudget w)
  | 0 =>
    (bitConst false).spec (fun u => by
      funext j; fin_cases j; simp [word, innerProdMod2])
    |>.budget (by simp [innerProdBudget])
  | w + 1 =>
    let x0 := (take (a := w + 1) (b := w + 1)).seq (Built.wire fun (_ : Fin 1) => (0 : Fin (w + 1)))
    let r0 := (drop (a := w + 1) (b := w + 1)).seq (Built.wire fun (_ : Fin 1) => (0 : Fin (w + 1)))
    let xTail := (take (a := w + 1) (b := w + 1)).seq (Built.wire Fin.succ)
    let rTail := (drop (a := w + 1) (b := w + 1)).seq (Built.wire Fin.succ)
    let headAnd := (x0.pair r0).seq (gateAnd 0 1)
    let tailIP := (xTail.pair rTail).seq (innerProdBuilt w)
    ((headAnd.pair tailIP).seq (gateXor 0 1)).spec (fun u => by
      funext j; fin_cases j
      simp only [word, left_append, right_append, Function.comp_apply,
        show (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) from rfl,
        show (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) from rfl,
        Fin.append_left, Fin.append_right]
      exact (innerProdMod2_succ (left u) (right u)).symm)
    |>.budget (by unfold innerProdBudget; omega)

def innerProdCircuit (w : ℕ) : BoolCircuit (w + w) 1 := (innerProdBuilt w).circuit

theorem innerProdCircuit_eval {w : ℕ} (x r : Fin w → Bool) :
    evalBool (innerProdCircuit w) (Fin.append x r) 0 = innerProdMod2 x r := by
  have h := congrFun ((innerProdBuilt w).eval_eq (Fin.append x r)) 0
  simpa only [innerProdCircuit, left_append, right_append, word] using h

theorem innerProdCircuit_size_le (w : ℕ) : (innerProdCircuit w).size ≤ innerProdBudget w :=
  (innerProdBuilt w).size_le

/-- Helper: exact agreement count of `⟨z, r⟩ = ⟨x, r⟩` over uniform `r : Fin 256 → Bool`. -/
private theorem card_innerProd_eq (z x : Fin 256 → Bool) :
    (Finset.univ.filter fun r : Fin 256 → Bool =>
      innerProdMod2 z r = innerProdMod2 x r).card =
      if z = x then 2 ^ 256 else 2 ^ 255 := by
  have hsum : ∑ r : Fin 256 → Bool, walshChar z r * walshChar x r =
      if z = x then (2 : ℤ) ^ 256 else 0 := walshChar_orthogonality z x
  have hterm : ∀ r : Fin 256 → Bool,
      walshChar z r * walshChar x r =
        (if innerProdMod2 z r = innerProdMod2 x r then (2 : ℤ) else 0) - 1 := by
    intro r
    rw [walshChar_eq_boolSign, walshChar_eq_boolSign, boolSign_mul_eq_ite]
    split_ifs <;> norm_num
  have hrew : (∑ r : Fin 256 → Bool, walshChar z r * walshChar x r) =
      2 * ((Finset.univ.filter fun r : Fin 256 → Bool =>
        innerProdMod2 z r = innerProdMod2 x r).card : ℤ) - (2 : ℤ) ^ 256 := by
    calc ∑ r : Fin 256 → Bool, walshChar z r * walshChar x r
        = ∑ r : Fin 256 → Bool,
            ((if innerProdMod2 z r = innerProdMod2 x r then (2 : ℤ) else 0) - 1) :=
            Finset.sum_congr rfl fun r _ => hterm r
      _ = (∑ r : Fin 256 → Bool,
            if innerProdMod2 z r = innerProdMod2 x r then (2 : ℤ) else 0) -
            ∑ _r : Fin 256 → Bool, (1 : ℤ) := Finset.sum_sub_distrib _ _
      _ = 2 * ((Finset.univ.filter fun r : Fin 256 → Bool =>
            innerProdMod2 z r = innerProdMod2 x r).card : ℤ) - (2 : ℤ) ^ 256 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [hrew] at hsum
  split_ifs at hsum ⊢ with hzx
  · omega
  · omega

/-- Helper: compose any `BoolCircuit 513 256` with `reduceModN` to canonicalize its 256-bit
scalar output modulo `Secp256k1.n`. -/
def canonCircuitBuilt (C : BoolCircuit 513 256) :
    Built 513 256 (fun qBits => scalarBits (decodeNat (evalBool C qBits) : ZMod Secp256k1.n))
      (C.size + reduceModNBudget) :=
  ⟨reduceModN.circuit.comp C, fun qBits => by
    have hcomp : evalBool (reduceModN.circuit.comp C) qBits =
        evalBool reduceModN.circuit (evalBool C qBits) := Circuit.eval_comp ..
    rw [hcomp]
    exact reduceModN.eval_eq (evalBool C qBits),
    Nat.add_le_add_left reduceModN.size_le C.size⟩

/-- **Lossy Decompressor Breaks Goldreich–Levin Hard-Core Bit (`secp256k1_lossy_decompressor_breaks_gl`):**
Any lossy `Cslib` circuit `D : BoolCircuit 513 256` recovering at least a `pNum / pDen` fraction of
`secp256k1` keys within Hamming distance `≤ d` compiles constructively into a single-output
Goldreich–Levin predictor `P : BoolCircuit (513 + 256) 1` achieving overall hard-core bit accuracy
`≥ 1/2 + pNum / (2 * pDen)` across uniform `(k, r) ∈ ZMod n × {0, 1}^256` (written without
division as `(pDen + pNum) * (Secp256k1.n * 2 ^ 255) ≤ pDen * totalAgreements`). -/
theorem secp256k1_lossy_decompressor_breaks_gl (D : BoolCircuit 513 256) (d pNum pDen : ℕ)
    (hlossy : pNum * Secp256k1.n ≤
      pDen * (Finset.univ.filter fun k : ZMod Secp256k1.n =>
        hammingDist (encodeNat 256 k.val)
          (evalBool D (encodeSecpPoint (k • Secp256k1.gen))) ≤ d).card) :
    ∃ P : BoolCircuit (513 + 256) 1,
      P.size ≤ D.size + hammingBallVolume 2 256 d * maskBranchOverhead + muxOverhead +
        reduceModNBudget + innerProdBudget 256 ∧
      (pDen + pNum) * (Secp256k1.n * 2 ^ 255) ≤
        pDen * ∑ k : ZMod Secp256k1.n,
          (Finset.univ.filter fun r : Fin 256 → Bool =>
            evalBool P (Fin.append (encodeSecpPoint (k • Secp256k1.gen)) r) 0 =
              innerProdMod2 (encodeNat 256 k.val) r).card := by
  classical
  let solver := hammingBallSolverCircuit D d
  let predBuilt : Built (513 + 256) 1 (fun u =>
      word (innerProdMod2 (scalarBits (decodeNat (evalBool solver (left u)) : ZMod Secp256k1.n))
        (right u)))
      (solver.size + reduceModNBudget + innerProdBudget 256) :=
    (((take (a := 513) (b := 256)).seq (canonCircuitBuilt solver)).pair (drop (a := 513) (b := 256))).seq
      (innerProdBuilt 256)
    |>.spec (fun u => by simp only [left_append, right_append])
    |>.budget (by omega)
  refine ⟨predBuilt.circuit, ?_, ?_⟩
  · have h1 := predBuilt.size_le
    have h2 : solver.size ≤ D.size + hammingBallVolume 2 256 d * maskBranchOverhead + muxOverhead :=
      hammingBallSolverCircuit_size_le D d
    omega
  · have hperKey : ∀ k : ZMod Secp256k1.n,
        (Finset.univ.filter fun r : Fin 256 → Bool =>
          evalBool predBuilt.circuit (Fin.append (encodeSecpPoint (k • Secp256k1.gen)) r) 0 =
            innerProdMod2 (encodeNat 256 k.val) r).card =
        if solvesSecpAt solver k then 2 ^ 256 else 2 ^ 255 := by
      intro k
      let z := scalarBits (decodeNat (evalBool solver (encodeSecpPoint (k • Secp256k1.gen))) :
        ZMod Secp256k1.n)
      have hfilt : (Finset.univ.filter fun r : Fin 256 → Bool =>
            evalBool predBuilt.circuit (Fin.append (encodeSecpPoint (k • Secp256k1.gen)) r) 0 =
              innerProdMod2 (encodeNat 256 k.val) r) =
          (Finset.univ.filter fun r : Fin 256 → Bool =>
            innerProdMod2 z r = innerProdMod2 (encodeNat 256 k.val) r) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hev := congrFun (predBuilt.eval_eq (Fin.append (encodeSecpPoint (k • Secp256k1.gen)) r)) 0
        simp only [left_append, right_append, word] at hev
        change evalBool predBuilt.circuit (Fin.append (encodeSecpPoint (k • Secp256k1.gen)) r) 0 =
          innerProdMod2 z r at hev
        rw [hev]
      rw [hfilt, card_innerProd_eq]
      have hiff : z = encodeNat 256 k.val ↔ solvesSecpAt solver k := by
        unfold solvesSecpAt
        change scalarBits (decodeNat (evalBool solver (encodeSecpPoint (k • Secp256k1.gen))) :
          ZMod Secp256k1.n) = scalarBits k ↔ _
        exact (zbits_injective scalarBound).eq_iff
      by_cases hs : solvesSecpAt solver k
      · simp [hs, hiff.mpr hs]
      · simp [hs, mt hiff.mp hs]
    have hsum_eq : (∑ k : ZMod Secp256k1.n,
        (Finset.univ.filter fun r : Fin 256 → Bool =>
          evalBool predBuilt.circuit (Fin.append (encodeSecpPoint (k • Secp256k1.gen)) r) 0 =
            innerProdMod2 (encodeNat 256 k.val) r).card) =
        Secp256k1.n * 2 ^ 255 + secpSuccessCount solver * 2 ^ 255 := by
      simp_rw [hperKey]
      have hterm : ∀ k : ZMod Secp256k1.n,
          (if solvesSecpAt solver k then 2 ^ 256 else 2 ^ 255) =
            2 ^ 255 + if solvesSecpAt solver k then 2 ^ 255 else 0 := by
        intro k
        split_ifs <;> norm_num
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        smul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      have hcard_eq : (Finset.univ.filter fun k : ZMod Secp256k1.n => solvesSecpAt solver k).card =
          secpSuccessCount solver := by
        unfold secpSuccessCount secpSuccessSet
        apply congrArg Finset.card
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcard_eq]
    have hsub : (Finset.univ.filter fun k : ZMod Secp256k1.n =>
        hammingDist (encodeNat 256 k.val) (evalBool D (encodeSecpPoint (k • Secp256k1.gen))) ≤ d) ⊆
        secpSuccessSet solver := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [secpSuccessSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hammingBallSolverCircuit_solves_of_dist D d k hk
    have hcnt : pNum * Secp256k1.n ≤ pDen * secpSuccessCount solver :=
      le_trans hlossy (Nat.mul_le_mul_left pDen (Finset.card_le_card hsub))
    rw [hsum_eq]
    calc (pDen + pNum) * (Secp256k1.n * 2 ^ 255)
        = pDen * (Secp256k1.n * 2 ^ 255) + (pNum * Secp256k1.n) * 2 ^ 255 := by ring
      _ ≤ pDen * (Secp256k1.n * 2 ^ 255) + (pDen * secpSuccessCount solver) * 2 ^ 255 :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hcnt) _
      _ = pDen * (Secp256k1.n * 2 ^ 255 + secpSuccessCount solver * 2 ^ 255) := by ring

/-- **Average-Hamming-Accuracy Extraction (`secp256k1_lossy_decompressor_yields_biased_bit`):**
If a lossy `Cslib` circuit `D : BoolCircuit 513 256` achieves average per-bit accuracy at least
`1/2 + epsNum / epsDen` over uniform `secp256k1` keys (written without division as
`(epsDen + 2 * epsNum) * (256 * Secp256k1.n) ≤ 2 * epsDen * ∑ k, (256 - hammingDist ...)`),
then there exists a single coordinate `j : Fin 256` whose 1-bit projection
`B := D.comapOutputs (fun _ => j)` (`B.size = D.size`) predicts `k.val.testBit j` with accuracy
at least `1/2 + epsNum / epsDen`. -/
theorem secp256k1_lossy_decompressor_yields_biased_bit (D : BoolCircuit 513 256)
    (epsNum epsDen : ℕ)
    (havg : (epsDen + 2 * epsNum) * (256 * Secp256k1.n) ≤
      2 * epsDen * ∑ k : ZMod Secp256k1.n,
        (256 - hammingDist (encodeNat 256 k.val)
          (evalBool D (encodeSecpPoint (k • Secp256k1.gen))))) :
    ∃ (j : Fin 256) (B : BoolCircuit 513 1),
      B.size = D.size ∧
      (epsDen + 2 * epsNum) * Secp256k1.n ≤
        2 * epsDen * (Finset.univ.filter fun k : ZMod Secp256k1.n =>
          evalBool B (encodeSecpPoint (k • Secp256k1.gen)) 0 = (encodeNat 256 k.val) j).card := by
  have hmatch : ∀ k : ZMod Secp256k1.n,
      256 - hammingDist (encodeNat 256 k.val)
          (evalBool D (encodeSecpPoint (k • Secp256k1.gen))) =
        (Finset.univ.filter fun j : Fin 256 =>
          evalBool D (encodeSecpPoint (k • Secp256k1.gen)) j = (encodeNat 256 k.val) j).card := by
    intro k
    unfold hammingDist
    have hunion :
        (Finset.univ.filter fun j : Fin 256 =>
            (encodeNat 256 k.val) j ≠ evalBool D (encodeSecpPoint (k • Secp256k1.gen)) j) ∪
          (Finset.univ.filter fun j : Fin 256 =>
            evalBool D (encodeSecpPoint (k • Secp256k1.gen)) j = (encodeNat 256 k.val) j) =
          Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : evalBool D (encodeSecpPoint (k • Secp256k1.gen)) j = (encodeNat 256 k.val) j
      · exact iff_true_intro (Or.inr h)
      · exact iff_true_intro (Or.inl (Ne.symm h))
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin 256 =>
          (encodeNat 256 k.val) j ≠ evalBool D (encodeSecpPoint (k • Secp256k1.gen)) j)
        (Finset.univ.filter fun j : Fin 256 =>
          evalBool D (encodeSecpPoint (k • Secp256k1.gen)) j = (encodeNat 256 k.val) j) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1 h2.symm
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hswap : (∑ k : ZMod Secp256k1.n,
      (256 - hammingDist (encodeNat 256 k.val)
        (evalBool D (encodeSecpPoint (k • Secp256k1.gen))))) =
      ∑ j : Fin 256,
        (Finset.univ.filter fun k : ZMod Secp256k1.n =>
          evalBool D (encodeSecpPoint (k • Secp256k1.gen)) j = (encodeNat 256 k.val) j).card := by
    simp_rw [hmatch, Finset.card_filter]
    exact Finset.sum_comm
  obtain ⟨j, hj⟩ := exists_good_seed (fun j : Fin 256 =>
    (Finset.univ.filter fun k : ZMod Secp256k1.n =>
      evalBool D (encodeSecpPoint (k • Secp256k1.gen)) j = (encodeNat 256 k.val) j).card)
  rw [Fintype.card_fin] at hj
  let B : BoolCircuit 513 1 := D.comapOutputs (fun _ => j)
  refine ⟨j, B, rfl, ?_⟩
  have hmul : 256 * ((epsDen + 2 * epsNum) * Secp256k1.n) ≤
      256 * (2 * epsDen * (Finset.univ.filter fun k : ZMod Secp256k1.n =>
        evalBool B (encodeSecpPoint (k • Secp256k1.gen)) 0 = (encodeNat 256 k.val) j).card) := by
    calc 256 * ((epsDen + 2 * epsNum) * Secp256k1.n)
        = (epsDen + 2 * epsNum) * (256 * Secp256k1.n) := by ring
      _ ≤ 2 * epsDen * ∑ k : ZMod Secp256k1.n,
            (256 - hammingDist (encodeNat 256 k.val)
              (evalBool D (encodeSecpPoint (k • Secp256k1.gen)))) := havg
      _ = 2 * epsDen * ∑ j' : Fin 256,
            (Finset.univ.filter fun k : ZMod Secp256k1.n =>
              evalBool D (encodeSecpPoint (k • Secp256k1.gen)) j' =
                (encodeNat 256 k.val) j').card := by rw [hswap]
      _ ≤ 2 * epsDen * (256 * (Finset.univ.filter fun k : ZMod Secp256k1.n =>
            evalBool D (encodeSecpPoint (k • Secp256k1.gen)) j = (encodeNat 256 k.val) j).card) :=
            Nat.mul_le_mul_left _ hj
      _ = 256 * (2 * epsDen * (Finset.univ.filter fun k : ZMod Secp256k1.n =>
            evalBool B (encodeSecpPoint (k • Secp256k1.gen)) 0 = (encodeNat 256 k.val) j).card) := by
            have hB_eq : ∀ k : ZMod Secp256k1.n,
                evalBool B (encodeSecpPoint (k • Secp256k1.gen)) 0 =
                  evalBool D (encodeSecpPoint (k • Secp256k1.gen)) j := fun _ => rfl
            simp_rw [hB_eq]
            ring
  exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 256)

/-- Modular inverse of `2` modulo the odd prime `Secp256k1.n`. -/
def invTwoN : ZMod Secp256k1.n := (2 : ZMod Secp256k1.n)⁻¹

/-- 256-step halving recursion recovering a full 256-bit `secp256k1` scalar from any 1-bit LSB
oracle `O(k • G) = k.val.testBit 0`. -/
def lsbRecoverAux (O : Secp256k1.Subgroup → Bool) : ℕ → Secp256k1.Subgroup → ℕ
  | 0, _ => 0
  | steps + 1, Q =>
    let b := O Q
    let Q' := invTwoN • (if b then Q - Secp256k1.gen else Q)
    (if b then 1 else 0) + 2 * lsbRecoverAux O steps Q'

private theorem invTwoN_mul_two : invTwoN * (2 : ZMod Secp256k1.n) = 1 := by
  have h2 : (2 : ZMod Secp256k1.n) ≠ 0 := by decide
  exact inv_mul_cancel₀ h2

private theorem lsbRecoverAux_correct (O : Secp256k1.Subgroup → Bool)
    (hO : ∀ k : ZMod Secp256k1.n, O (k • Secp256k1.gen) = k.val.testBit 0) :
    ∀ (steps m : ℕ), m < 2 ^ steps → m < Secp256k1.n →
      lsbRecoverAux O steps ((m : ZMod Secp256k1.n) • Secp256k1.gen) = m
  | 0, m, hm, _ => by
      have hm0 : m = 0 := by simpa using hm
      subst hm0; rfl
  | steps + 1, m, hm, hmn => by
      simp only [lsbRecoverAux]
      have hbit : O ((m : ZMod Secp256k1.n) • Secp256k1.gen) = m.testBit 0 := by
        rw [hO, ZMod.val_natCast_of_lt hmn]
      rw [hbit]
      have hm_div : m / 2 < 2 ^ steps := by rw [pow_succ'] at hm; omega
      have hm_div_n : m / 2 < Secp256k1.n := lt_of_le_of_lt (Nat.div_le_self m 2) hmn
      have htest0 : m.testBit 0 = (m % 2 == 1) := by
        rw [Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
        · simp [h0]
        · simp [h1]
      have hdecomp : m = (if m.testBit 0 then 1 else 0) + 2 * (m / 2) := by
        rw [htest0]
        rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
        · simp [h0]; omega
        · simp [h1]; omega
      have hQ' : invTwoN • (if m.testBit 0 then
          (m : ZMod Secp256k1.n) • Secp256k1.gen - Secp256k1.gen
          else (m : ZMod Secp256k1.n) • Secp256k1.gen) =
          ((m / 2 : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen := by
        have hsub : (if m.testBit 0 then
            (m : ZMod Secp256k1.n) • Secp256k1.gen - Secp256k1.gen
            else (m : ZMod Secp256k1.n) • Secp256k1.gen) =
            ((2 : ZMod Secp256k1.n) * ((m / 2 : ℕ) : ZMod Secp256k1.n)) • Secp256k1.gen := by
          have hm_cast : (m : ZMod Secp256k1.n) =
              ((if m.testBit 0 then (1 : ℕ) else 0) : ZMod Secp256k1.n) +
                (2 : ZMod Secp256k1.n) * ((m / 2 : ℕ) : ZMod Secp256k1.n) := by
            conv_lhs => rw [hdecomp]
            push_cast
            rfl
          cases hb : m.testBit 0
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_add] at hm_cast ⊢
            rw [hm_cast]
          · simp only [hb, ↓reduceIte, Nat.cast_one] at hm_cast ⊢
            calc (m : ZMod Secp256k1.n) • Secp256k1.gen - Secp256k1.gen
                = (m : ZMod Secp256k1.n) • Secp256k1.gen - (1 : ZMod Secp256k1.n) • Secp256k1.gen := by
                    simp
              _ = ((m : ZMod Secp256k1.n) - 1) • Secp256k1.gen := (sub_smul _ _ _).symm
              _ = ((2 : ZMod Secp256k1.n) * ((m / 2 : ℕ) : ZMod Secp256k1.n)) • Secp256k1.gen := by
                    rw [hm_cast, add_sub_cancel_left]
        rw [hsub, smul_smul, ← mul_assoc, invTwoN_mul_two, one_mul]
      rw [hQ', lsbRecoverAux_correct O hO steps (m / 2) hm_div hm_div_n]
      exact hdecomp.symm

/-- **1-Bit Lossy LSB Decompression Recovers All 256 Bits (`secp256k1_lsb_oracle_recovers_full_key`):**
Even an exact 1-bit lossy decompressor `C : BoolCircuit 513 1` outputting ONLY the single least
significant bit `k.val.testBit 0` of a `secp256k1` private key from `k • G` recovers ALL 256 bits
of EVERY key `k : ZMod Secp256k1.n` in 256 halving queries. -/
theorem secp256k1_lsb_oracle_recovers_full_key (C : BoolCircuit 513 1)
    (hlsb : ∀ k : ZMod Secp256k1.n,
      evalBool C (encodeSecpPoint (k • Secp256k1.gen)) 0 = k.val.testBit 0) :
    ∀ k : ZMod Secp256k1.n,
      (lsbRecoverAux (fun Q => evalBool C (encodeSecpPoint Q) 0) 256 (k • Secp256k1.gen) :
        ZMod Secp256k1.n) = k := by
  intro k
  have hrec := lsbRecoverAux_correct (fun Q => evalBool C (encodeSecpPoint Q) 0) hlsb 256 k.val
    (lt_trans (ZMod.val_lt k) Secp256k1.n_bit_bounds.2) (ZMod.val_lt k)
  rw [ZMod.natCast_zmod_val] at hrec
  rw [hrec, ZMod.natCast_zmod_val]

/-- **Biased 1-Bit Predictor → Unique Private-Key Recovery (`secp256k1_biased_bit_predictor_to_key_recovery`):**
Wires directly into `GoldreichLevin.secp256k1_gl_subspace_unique_recovery`: any single-bit circuit
`D : BoolCircuit (513 + 256) 1` achieving one-sided advantage `≥ epsNum / epsDen` predicting the
lossy 1-bit projection `⟨encodeNat 256 k.val, r⟩` recovers the unique singleton
`{encodeNat 256 k.val}` on at least half of all `t`-vector seeds (with list size `≤ 2 ^ t`)
whenever `512 * epsDen² ≤ 4 * epsNum² * (2 ^ t - 1)`. -/
theorem secp256k1_biased_bit_predictor_to_key_recovery
    (D : BoolCircuit (513 + 256) 1) (k : ZMod Secp256k1.n)
    (t epsNum epsDen : ℕ) (ht : 1 ≤ t) (hden : 0 < epsDen)
    (hadv : (epsDen + 2 * epsNum) * 2 ^ 255 ≤
      epsDen * (Finset.univ.filter fun r : Fin 256 → Bool =>
        evalBool D (Fin.append (encodeSecpPoint (k • Secp256k1.gen)) r) 0 =
          innerProdMod2 (encodeNat 256 k.val) r).card)
    (hsamples : 2 * 256 * epsDen ^ 2 ≤ 4 * epsNum ^ 2 * (2 ^ t - 1)) :
    (∀ v : Fin t → Fin 256 → Bool,
      (glSubspaceCandidates D (k • Secp256k1.gen) v).card ≤ 2 ^ t) ∧
    Fintype.card (Fin t → Fin 256 → Bool) ≤
      2 * (Finset.univ.filter fun v : Fin t → Fin 256 → Bool =>
        secpVerifyFilter (k • Secp256k1.gen)
          (glSubspaceCandidates D (k • Secp256k1.gen) v) = {encodeNat 256 k.val}).card :=
  ⟨fun v => card_glSubspaceCandidates_le D (k • Secp256k1.gen) v,
    secp256k1_gl_subspace_unique_recovery D k t epsNum epsDen ht hden hadv hsamples⟩


/-! ## Section 3 — Constructive `Cslib` One-Way Functions (`IsOneWayCircuit`) & Forward-vs-Inverse Asymmetry on `secp256k1` -/

/-- Number of `n`-bit inputs `x` on which inverter `A : BoolCircuit m n` finds a valid preimage
under `F : BoolCircuit n m` (`F(A(F(x))) = F(x)`). -/
def invSuccessCount {n m : ℕ} (F : BoolCircuit n m) (A : BoolCircuit m n) : ℕ :=
  (Finset.univ.filter fun x : Fin n → Bool =>
    evalBool F (evalBool A (evalBool F x)) = evalBool F x).card

/-- **`Cslib` One-Way Circuit (`IsOneWayCircuit`):**
Every inverter `A : BoolCircuit m n` of size `≤ s` succeeds on strictly less than an `εNum / εDen`
fraction of uniform inputs `x : Fin n → Bool`. -/
def IsOneWayCircuit {n m : ℕ} (F : BoolCircuit n m) (s εNum εDen : ℕ) : Prop :=
  ∀ A : BoolCircuit m n, A.size ≤ s → εDen * invSuccessCount F A < εNum * 2 ^ n

/-- Number of `secp256k1` scalars `k : ZMod n` on which `A : BoolCircuit 513 256` inverts
`F : BoolCircuit 256 513` (`F(A(F(encode k))) = F(encode k)`). -/
noncomputable def secpInvSuccessCount (F : BoolCircuit 256 513) (A : BoolCircuit 513 256) : ℕ :=
  open Classical in
  (Finset.univ.filter fun k : ZMod Secp256k1.n =>
    evalBool F (evalBool A (evalBool F (encodeNat 256 k.val))) =
      evalBool F (encodeNat 256 k.val)).card

/-- **`secp256k1`-Domain One-Way Circuit (`IsOneWaySecpCircuit`):**
Every inverter `A : BoolCircuit 513 256` of size `≤ s` inverts `F` on strictly less than an
`εNum / εDen` fraction of uniform private keys `k : ZMod Secp256k1.n`. -/
def IsOneWaySecpCircuit (F : BoolCircuit 256 513) (s εNum εDen : ℕ) : Prop :=
  ∀ A : BoolCircuit 513 256, A.size ≤ s → εDen * secpInvSuccessCount F A < εNum * Secp256k1.n

/-- **The Actual Verified `secp256k1` Forward OWF Circuit:**
directly instantiating `RandomSelfRedCircuit.scalarMulGCircuit : BoolCircuit 256 513`. -/
noncomputable def secpForwardCircuit : BoolCircuit 256 513 :=
  RandomSelfRedCircuit.scalarMulGCircuit

theorem secpForwardCircuit_eval (bits : Fin 256 → Bool) :
    evalBool secpForwardCircuit bits = encodeSecpPoint ((decodeNat bits : ZMod Secp256k1.n) • Secp256k1.gen) :=
  scalarMulGCircuit_eval bits

/-- **Forward Direction Is Easy (`secp256k1_forward_easy`):**
`secpForwardCircuit` computes `k ↦ encodeSecpPoint (k • G)` exactly on every `k : ZMod Secp256k1.n`
in at most `scalarMulGBudget = 563,853,574,657 < 2 ^ 40` De Morgan gates. -/
theorem secp256k1_forward_easy :
    (∀ k : ZMod Secp256k1.n,
      evalBool secpForwardCircuit (encodeNat 256 k.val) =
        encodeSecpPoint (k • Secp256k1.gen)) ∧
    secpForwardCircuit.size ≤ scalarMulGBudget ∧
    secpForwardCircuit.size < 2 ^ 40 := by
  refine ⟨fun k => ?_, scalarMulGCircuit_size_le, scalarMulGCircuit_size_lt⟩
  rw [secpForwardCircuit_eval,
    decodeNat_encodeNat 256 k.val (lt_trans (ZMod.val_lt k) Secp256k1.n_bit_bounds.2),
    ZMod.natCast_zmod_val]

/-- Exact identity: inverting `secpForwardCircuit` on `k : ZMod n` is equivalent to `solvesSecpAt`. -/
theorem secpInvSuccessCount_forward_eq (A : BoolCircuit 513 256) :
    secpInvSuccessCount secpForwardCircuit A = secpSuccessCount A := by
  unfold secpInvSuccessCount secpSuccessCount secpSuccessSet
  apply congrArg Finset.card
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, solvesSecpAt]
  have hf : evalBool secpForwardCircuit (encodeNat 256 k.val) =
      encodeSecpPoint (k • Secp256k1.gen) := secp256k1_forward_easy.1 k
  rw [hf, secpForwardCircuit_eval, encodeSecpPoint_injective.eq_iff,
    Secp256k1.smul_gen_bijective.injective.eq_iff]

/-- **Exact OWF ↔ Average-Case ECDLP Hardness Equivalence
(`secp256k1_owf_iff_average_inversion_hard`):**
`secpForwardCircuit` is `(s, εNum / εDen)`-one-way on `ZMod Secp256k1.n` IF AND ONLY IF no
`BoolCircuit 513 256` of size `≤ s` solves `secp256k1` ECDLP with probability `≥ εNum / εDen`. -/
theorem secp256k1_owf_iff_average_inversion_hard (s εNum εDen : ℕ) :
    IsOneWaySecpCircuit secpForwardCircuit s εNum εDen ↔
      ¬ ∃ C : BoolCircuit 513 256, C.size ≤ s ∧ SolvesSecpWithProb C εNum εDen := by
  unfold IsOneWaySecpCircuit SolvesSecpWithProb
  constructor
  · rintro hOWF ⟨C, hsz, hprob⟩
    have hlt := hOWF C hsz
    rw [secpInvSuccessCount_forward_eq] at hlt
    omega
  · intro hno A hsz
    rw [secpInvSuccessCount_forward_eq]
    by_contra hge
    exact hno ⟨A, hsz, by omega⟩

/-- Fiber of 256-bit strings reducing to scalar `k : ZMod Secp256k1.n`. -/
def secpScalarFiber (k : ZMod Secp256k1.n) : Finset (Fin 256 → Bool) :=
  Finset.univ.filter fun x : Fin 256 → Bool => (decodeNat x : ZMod Secp256k1.n) = k

theorem secpScalarFiber_eq (k : ZMod Secp256k1.n) :
    secpScalarFiber k =
      Finset.univ.filter fun x : Fin 256 → Bool => (decodeNat x : ZMod Secp256k1.n) = k := rfl

attribute [irreducible] secpScalarFiber

/-- Factor-2 bridge between bitstring-domain `IsOneWayCircuit` on `{0, 1}^256` and scalar-domain
`IsOneWaySecpCircuit` on `ZMod Secp256k1.n` (every scalar has 1 or 2 256-bit preimages). -/
theorem secp256k1_owf_bits_vs_scalar (s εNum εDen : ℕ) :
    (IsOneWaySecpCircuit secpForwardCircuit s εNum εDen →
      IsOneWayCircuit secpForwardCircuit s (2 * εNum) εDen) ∧
    (IsOneWayCircuit secpForwardCircuit s εNum εDen →
      IsOneWaySecpCircuit secpForwardCircuit s (2 * εNum) εDen) := by
  have hbounds : ∀ A : BoolCircuit 513 256,
      secpInvSuccessCount secpForwardCircuit A ≤ invSuccessCount secpForwardCircuit A ∧
      invSuccessCount secpForwardCircuit A ≤ 2 * secpInvSuccessCount secpForwardCircuit A := by
    intro A
    classical
    rw [secpInvSuccessCount_forward_eq]
    have hmem_iff : ∀ x : Fin 256 → Bool,
        evalBool secpForwardCircuit (evalBool A (evalBool secpForwardCircuit x)) =
          evalBool secpForwardCircuit x ↔
        solvesSecpAt A (decodeNat x : ZMod Secp256k1.n) := by
      intro x
      simp only [secpForwardCircuit_eval, encodeSecpPoint_injective.eq_iff,
        Secp256k1.smul_gen_bijective.injective.eq_iff, solvesSecpAt]
    have hcard_eq : invSuccessCount secpForwardCircuit A =
        ∑ k ∈ secpSuccessSet A, (secpScalarFiber k).card := by
      unfold invSuccessCount
      have hset : (Finset.univ.filter fun x : Fin 256 → Bool =>
            evalBool secpForwardCircuit (evalBool A (evalBool secpForwardCircuit x)) =
              evalBool secpForwardCircuit x) =
          (secpSuccessSet A).biUnion secpScalarFiber := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff, Finset.mem_biUnion,
          secpSuccessSet, secpScalarFiber_eq]
        constructor
        · intro hx; exact ⟨(decodeNat x : ZMod Secp256k1.n), hx, rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact hk
      rw [hset, Finset.card_biUnion]
      intro k₁ _ k₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      rw [secpScalarFiber_eq] at h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
    have hfib_ge : ∀ k : ZMod Secp256k1.n, 1 ≤ (secpScalarFiber k).card := by
      intro k
      refine Finset.card_pos.mpr ⟨encodeNat 256 k.val, ?_⟩
      rw [secpScalarFiber_eq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [decodeNat_encodeNat 256 k.val (lt_trans (ZMod.val_lt k) Secp256k1.n_bit_bounds.2),
        ZMod.natCast_zmod_val]
    have hfib_le : ∀ k : ZMod Secp256k1.n, (secpScalarFiber k).card ≤ 2 := by
      intro k
      have hcard_le : (secpScalarFiber k).card ≤ (Finset.range 2).card := by
        refine Finset.card_le_card_of_injOn (fun x : Fin 256 → Bool => decodeNat x / Secp256k1.n)
          ?_ ?_
        · intro x _
          rw [Finset.mem_coe, Finset.mem_range]
          have hlt256 : decodeNat x < 2 ^ 256 := decode_lt x
          have hn2 : 2 ^ 256 ≤ 2 * Secp256k1.n := by
            have := Secp256k1.n_bit_bounds.1; omega
          exact Nat.div_lt_of_lt_mul (show decodeNat x < Secp256k1.n * 2 by omega)
        · intro x hx y hy hdiv_eq
          rw [Finset.mem_coe, secpScalarFiber_eq] at hx hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          dsimp only at hdiv_eq
          have hmx : decodeNat x % Secp256k1.n = k.val := by
            have := congrArg ZMod.val hx; rwa [ZMod.val_natCast] at this
          have hmy : decodeNat y % Secp256k1.n = k.val := by
            have := congrArg ZMod.val hy; rwa [ZMod.val_natCast] at this
          have hdx := Nat.div_add_mod (decodeNat x) Secp256k1.n
          have hdy := Nat.div_add_mod (decodeNat y) Secp256k1.n
          apply decode_injective
          rw [← hdx, ← hdy, hdiv_eq, hmx, hmy]
      simpa only [Finset.card_range] using hcard_le
    rw [hcard_eq]
    constructor
    · calc secpSuccessCount A
          = ∑ _k ∈ secpSuccessSet A, 1 := by simp [secpSuccessCount]
        _ ≤ ∑ k ∈ secpSuccessSet A, (secpScalarFiber k).card :=
            Finset.sum_le_sum fun k _ => hfib_ge k
    · calc (∑ k ∈ secpSuccessSet A, (secpScalarFiber k).card)
          ≤ ∑ _k ∈ secpSuccessSet A, 2 := Finset.sum_le_sum fun k _ => hfib_le k
        _ = 2 * secpSuccessCount A := by simp [secpSuccessCount, mul_comm]
  constructor
  · intro hS A hsz
    have hlt := hS A hsz
    have hle := (hbounds A).2
    have hn_lt : Secp256k1.n < 2 ^ 256 := Secp256k1.n_bit_bounds.2
    calc εDen * invSuccessCount secpForwardCircuit A
        ≤ εDen * (2 * secpInvSuccessCount secpForwardCircuit A) := Nat.mul_le_mul_left _ hle
      _ = 2 * (εDen * secpInvSuccessCount secpForwardCircuit A) := by ring
      _ < 2 * (εNum * Secp256k1.n) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ ≤ 2 * (εNum * 2 ^ 256) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_of_lt hn_lt))
      _ = (2 * εNum) * 2 ^ 256 := by ring
  · intro hB A hsz
    have hlt := hB A hsz
    have hle := (hbounds A).1
    have h2n : 2 ^ 256 ≤ 2 * Secp256k1.n := by
      have := Secp256k1.n_bit_bounds.1; omega
    calc εDen * secpInvSuccessCount secpForwardCircuit A
        ≤ εDen * invSuccessCount secpForwardCircuit A := Nat.mul_le_mul_left _ hle
      _ < εNum * 2 ^ 256 := hlt
      _ ≤ εNum * (2 * Secp256k1.n) := Nat.mul_le_mul_left _ h2n
      _ = (2 * εNum) * Secp256k1.n := by ring

/-- **Adleman Worst-Case-to-Average-Case OWF Amplification (`secp256k1_owf_amplified_by_adleman`):**
Wires directly into `RandomSelfRedCircuit.secp256k1_adleman_exact_circuit`: if
`secpForwardCircuit` is worst-case hard (no exact `BoolCircuit 513 256` inverter of size
`≤ 256 * s + adlemanOverhead`), then it is automatically **`1/2`-average-case one-way** against
every `BoolCircuit 513 256` of size `≤ s`. -/
theorem secp256k1_owf_amplified_by_adleman (s : ℕ)
    (hworst : ¬ ∃ C : BoolCircuit 513 256,
      C.size ≤ 256 * s + adlemanOverhead ∧ SolvesSecpExact C) :
    IsOneWaySecpCircuit secpForwardCircuit s 1 2 := by
  rw [secp256k1_owf_iff_average_inversion_hard]
  rintro ⟨A, hAsz, hAhalf⟩
  obtain ⟨C', hExact, hCsz⟩ := secp256k1_adleman_exact_circuit A hAhalf
  exact hworst ⟨C', le_trans hCsz (Nat.add_le_add_right (Nat.mul_le_mul_left 256 hAsz) _), hExact⟩

/-- General-`ε` Adleman OWF amplification: worst-case hardness at size
`(256 * εDen) * s + (256 * εDen) * branchOverhead + muxOverhead` automatically establishes
`IsOneWaySecpCircuit secpForwardCircuit s εNum εDen` for every `0 < εNum`. -/
theorem secp256k1_owf_amplified_by_adleman_any_prob (s εNum εDen : ℕ) (hε : 0 < εNum)
    (hworst : ¬ ∃ C : BoolCircuit 513 256,
      C.size ≤ (256 * εDen) * s + (256 * εDen) * branchOverhead + muxOverhead ∧ SolvesSecpExact C) :
    IsOneWaySecpCircuit secpForwardCircuit s εNum εDen := by
  rw [secp256k1_owf_iff_average_inversion_hard]
  rintro ⟨A, hAsz, hAprob⟩
  obtain ⟨C', hExact, hCsz⟩ :=
    secp256k1_adleman_exact_circuit_of_any_prob A εNum εDen hε hAprob
  refine hworst ⟨C', ?_, hExact⟩
  calc C'.size
      ≤ (256 * εDen) * A.size + (256 * εDen) * branchOverhead + muxOverhead := hCsz
    _ ≤ (256 * εDen) * s + (256 * εDen) * branchOverhead + muxOverhead := by gcongr

/-! ### OWF ↔ Average-Case Conditional Circuit-Decompression Hardness -/

/-- A circuit `C : BoolCircuit 513 256` conditionally decompresses `k • G ↦ k` on every key in `T`. -/
def DecompressesSecpSet (C : BoolCircuit 513 256) (T : Finset (ZMod Secp256k1.n)) : Prop :=
  ∀ k ∈ T, solvesSecpAt C k

/-- The canonical bitstring graph `{(encodeSecpPoint (k • G), encodeNat 256 k.val) | k ∈ T}`. -/
def secpKeyGraph (T : Finset (ZMod Secp256k1.n)) :
    Finset ((Fin 513 → Bool) × (Fin 256 → Bool)) :=
  T.image fun k => (encodeSecpPoint (k • Secp256k1.gen), encodeNat 256 k.val)

theorem secpKeyGraph_functional (T : Finset (ZMod Secp256k1.n)) :
    IsFunctionalSet (secpKeyGraph T) := by
  intro p hp q hq heq
  rcases Finset.mem_image.mp hp with ⟨k₁, _, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨k₂, _, rfl⟩
  have hk : k₁ = k₂ :=
    Secp256k1.smul_gen_bijective.injective (encodeSecpPoint_injective heq)
  rw [hk]

theorem exists_decompressesSecpSet (T : Finset (ZMod Secp256k1.n)) :
    ∃ s : ℕ, ∃ C : BoolCircuit 513 256, C.size = s ∧ DecompressesSecpSet C T := by
  obtain ⟨s, C, hsz, hdec⟩ := exists_decompressesSet (secpKeyGraph_functional T)
  refine ⟨s, C, hsz, fun k hk => ?_⟩
  unfold solvesSecpAt
  have hp : (encodeSecpPoint (k • Secp256k1.gen), encodeNat 256 k.val) ∈ secpKeyGraph T :=
    Finset.mem_image.mpr ⟨k, hk, rfl⟩
  rw [hdec _ hp, decodeNat_encodeNat 256 k.val (lt_trans (ZMod.val_lt k) Secp256k1.n_bit_bounds.2),
    ZMod.natCast_zmod_val]

/-- Minimum gate count of a `BoolCircuit 513 256` conditionally decompressing `k • G ↦ k` across
every key `k ∈ T`. -/
noncomputable def secpDecompCost (T : Finset (ZMod Secp256k1.n)) : ℕ :=
  open Classical in
  Nat.find (exists_decompressesSecpSet T)

theorem secpDecompCost_le_iff (T : Finset (ZMod Secp256k1.n)) (s : ℕ) :
    secpDecompCost T ≤ s ↔ ∃ C : BoolCircuit 513 256, C.size ≤ s ∧ DecompressesSecpSet C T := by
  classical
  constructor
  · intro hle
    obtain ⟨C, hsz, hdec⟩ := Nat.find_spec (exists_decompressesSecpSet T)
    exact ⟨C, hsz.symm ▸ hle, hdec⟩
  · rintro ⟨C, hsz, hdec⟩
    exact le_trans (Nat.find_min' (exists_decompressesSecpSet T) ⟨C, rfl, hdec⟩) hsz

/-- Exact canonicalization sandwich: `secpDecompCost T` and canonical bitstring decompression
`circuitDecompSet (secpKeyGraph T)` agree up to `reduceModNBudget = 4,624` gates. -/
theorem secpDecompCost_vs_circuitDecompSet (T : Finset (ZMod Secp256k1.n)) :
    secpDecompCost T ≤ circuitDecompSet (secpKeyGraph T) (secpKeyGraph_functional T) ∧
    circuitDecompSet (secpKeyGraph T) (secpKeyGraph_functional T) ≤
      secpDecompCost T + reduceModNBudget := by
  constructor
  · rw [secpDecompCost_le_iff]
    obtain ⟨C, hsz, hdec⟩ :=
      (circuitDecompSet_le_iff (secpKeyGraph T) (secpKeyGraph_functional T) _).mp (le_refl _)
    refine ⟨C, hsz, fun k hk => ?_⟩
    unfold solvesSecpAt
    have hp : (encodeSecpPoint (k • Secp256k1.gen), encodeNat 256 k.val) ∈ secpKeyGraph T :=
      Finset.mem_image.mpr ⟨k, hk, rfl⟩
    rw [hdec _ hp, decodeNat_encodeNat 256 k.val (lt_trans (ZMod.val_lt k) Secp256k1.n_bit_bounds.2),
      ZMod.natCast_zmod_val]
  · rw [circuitDecompSet_le_iff]
    obtain ⟨C, hsz, hdec⟩ := (secpDecompCost_le_iff T _).mp (le_refl _)
    refine ⟨reduceModN.circuit.comp C, ?_, fun p hp => ?_⟩
    · simp only [Circuit.size_comp]
      exact Nat.add_le_add hsz reduceModN.size_le
    · rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      simp only [evalBool, Circuit.eval_comp]
      change evalBool reduceModN.circuit (evalBool C (encodeSecpPoint (k • Secp256k1.gen))) =
        encodeNat 256 k.val
      have hev := reduceModN.eval_eq (evalBool C (encodeSecpPoint (k • Secp256k1.gen)))
      simp only [raw, id_eq] at hev
      rw [hev, hdec k hk]
      rfl

/-- **Exact OWF ↔ Conditional Circuit-Decompression Hardness Equivalence
(`secp256k1_owf_iff_conditional_decompression_hard`):**
`secpForwardCircuit` is `(s, εNum / εDen)`-one-way IF AND ONLY IF every subset `T` of at least an
`εNum / εDen` fraction of `secp256k1` keys has conditional circuit-decompression cost strictly
greater than `s` given `k • G`. -/
theorem secp256k1_owf_iff_conditional_decompression_hard (s εNum εDen : ℕ) :
    IsOneWaySecpCircuit secpForwardCircuit s εNum εDen ↔
      ∀ T : Finset (ZMod Secp256k1.n), εNum * Secp256k1.n ≤ εDen * T.card →
        s < secpDecompCost T := by
  rw [secp256k1_owf_iff_average_inversion_hard]
  constructor
  · intro hno T hT
    by_contra hle
    obtain ⟨C, hCsz, hdec⟩ := (secpDecompCost_le_iff T s).mp (by omega)
    have hsub : T ⊆ secpSuccessSet C := by
      intro k hk
      classical
      simp only [secpSuccessSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdec k hk
    have hprob : SolvesSecpWithProb C εNum εDen :=
      le_trans hT (Nat.mul_le_mul_left εDen (Finset.card_le_card hsub))
    exact hno ⟨C, hCsz, hprob⟩
  · rintro hhard ⟨C, hCsz, hprob⟩
    have hgt := hhard (secpSuccessSet C) hprob
    have hdec : secpDecompCost (secpSuccessSet C) ≤ s := by
      rw [secpDecompCost_le_iff]
      refine ⟨C, hCsz, fun k hk => ?_⟩
      classical
      simp only [secpSuccessSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact hk
    omega


/-! ## Section 4 — Modern Meta-Complexity (`MCSP` / `K_s` / `IsPRGCompressible`) ↔ PRGs & Bitcoin's `secp256k1` GL-PRG -/

/-- **Bounded Circuit-Kolmogorov / `MCSP` Language (`IsCircuitCompressibleAt`):**
`y : Fin m → Bool` has bit-indexed circuit Kolmogorov complexity at most `s` at index width `ℓ`. -/
def IsCircuitCompressibleAt (ℓ : ℕ) {m : ℕ} (hm : m ≤ 2 ^ ℓ) (s : ℕ) (y : Fin m → Bool) : Prop :=
  circuitKAt ℓ hm y ≤ s

/-- Canonical `MCSP` / `K_s` language at minimal index width `ℓ = Nat.clog 2 m`. -/
def IsCircuitCompressible {m : ℕ} (s : ℕ) (y : Fin m → Bool) : Prop :=
  circuitK y ≤ s

/-- **Generator-Bounded PRG-Compressibility Language (`IsPRGCompressible`):**
`y` lies in the range of a fixed `Cslib` generator circuit `G : BoolCircuit n m` of size `≤ s`
(dual to `RangeAvoidance.AvoidsRange G y`). -/
def IsPRGCompressible {n m : ℕ} (G : BoolCircuit n m) (s : ℕ) (y : Fin m → Bool) : Prop :=
  G.size ≤ s ∧ ∃ x : Fin n → Bool, evalBool G x = y

/-- Existential small-generator compressibility: `y` is output by some `BoolCircuit seedLen m` of
size `≤ s` on some `seedLen`-bit seed. -/
def HasSmallGenerator {m : ℕ} (seedLen s : ℕ) (y : Fin m → Bool) : Prop :=
  ∃ (G : BoolCircuit seedLen m) (x : Fin seedLen → Bool), G.size ≤ s ∧ evalBool G x = y

theorem isPRGCompressible_iff_not_avoidsRange {n m : ℕ} (G : BoolCircuit n m) (s : ℕ)
    (y : Fin m → Bool) :
    IsPRGCompressible G s y ↔ G.size ≤ s ∧ ¬ AvoidsRange G y := by
  unfold IsPRGCompressible AvoidsRange
  push Not
  rfl

/-! ### 4A. Universal `MCSP` / `K_s` Distinguishes Every Stretching Bit-Indexed PRG -/

/-- Evaluate a bit-indexed PRG `E : BoolCircuit (n + ℓ) 1` on seed `x : Fin n → Bool` to obtain
an `m`-bit pseudorandom string (`m ≤ 2 ^ ℓ`). -/
def evalBitPRG {n ℓ : ℕ} (E : BoolCircuit (n + ℓ) 1) (m : ℕ) (x : Fin n → Bool) :
    Fin m → Bool :=
  fun i => evalBool E (Fin.append x (encodeNat ℓ i.val)) 0

/-- Every output of a bit-indexed PRG `E : BoolCircuit (n + ℓ) 1` has bit-indexed circuit
Kolmogorov complexity at most `E.size + n` (by hardwiring the `n`-bit seed with `n` constant gates). -/
theorem bitPRG_output_compressible {n ℓ m : ℕ} (hm : m ≤ 2 ^ ℓ)
    (E : BoolCircuit (n + ℓ) 1) (x : Fin n → Bool) :
    IsCircuitCompressibleAt ℓ hm (E.size + n) (evalBitPRG E m x) := by
  unfold IsCircuitCompressibleAt
  rw [circuitKAt_le_iff]
  let C : BoolCircuit ℓ 1 := E.comp ((constant (m := ℓ) x).circuit.append (Circuit.id _ ℓ))
  refine ⟨C, ?_, fun i => ?_⟩
  · have hconst : (constant (m := ℓ) x).circuit.size ≤ n := (constant (m := ℓ) x).size_le
    simp only [C, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, add_zero]
    omega
  · simp only [C, evalBool, Circuit.eval_comp, Circuit.eval_append, evalBitPRG]
    change evalBool E (Fin.append (evalBool (constant (m := ℓ) x).circuit (encodeNat ℓ i.val))
      (encodeNat ℓ i.val)) 0 = _
    rw [(constant (m := ℓ) x).eval_eq]
    rfl

private theorem expect_indicator_eq_card_div {X : Type*} [Fintype X]
    (p : X → Prop) [DecidablePred p] :
    (𝔼 x : X, indicator (decide (p x))) =
      ((Finset.univ.filter p).card : ℝ) / (Fintype.card X : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  simpa only [indicator, decide_eq_true_eq] using (Finset.sum_boole (R := ℝ) p Finset.univ)

/-- Average-case error of a `Cslib` decider `T : BoolCircuit m 1` for `IsCircuitCompressibleAt ℓ hm s`
on PRG outputs `evalBitPRG E m x`. -/
noncomputable def mcspRealErr {n ℓ m : ℕ} (E : BoolCircuit (n + ℓ) 1) (T : BoolCircuit m 1) : ℝ :=
  𝔼 x : Fin n → Bool, indicator (decide (evalBool T (evalBitPRG E m x) 0 = false))

/-- Average-case error of `T : BoolCircuit m 1` against `IsCircuitCompressibleAt ℓ hm s` on
uniform `m`-bit strings. -/
noncomputable def mcspUnifErr (ℓ : ℕ) {m : ℕ} (hm : m ≤ 2 ^ ℓ) (s : ℕ)
    (T : BoolCircuit m 1) : ℝ :=
  open Classical in
  𝔼 y : Fin m → Bool,
    indicator (decide (evalBool T y 0 ≠ decide (IsCircuitCompressibleAt ℓ hm s y)))

/-- **OWF / PRG ⇒ `MCSP` Distinguisher Theorem (`mcsp_distinguishes_prg`):**
For ANY bit-indexed `Cslib` PRG `E : BoolCircuit (n + ℓ) 1` outputting `m ≤ 2 ^ ℓ` bits, ANY
circuit `T : BoolCircuit m 1` solving `IsCircuitCompressibleAt ℓ hm (E.size + n)` (even with
average-case errors `mcspRealErr` on PRG outputs and `mcspUnifErr` on uniform strings) achieves
distinguishing advantage
`1 - circuitCodeCount ℓ (E.size + n) / 2 ^ m - mcspRealErr E T - mcspUnifErr ℓ hm (E.size + n) T ≤ distAdv (evalBitPRG E m) (fun y => evalBool T y 0)`. -/
theorem mcsp_distinguishes_prg {n ℓ m : ℕ} (hm : m ≤ 2 ^ ℓ)
    (E : BoolCircuit (n + ℓ) 1) (T : BoolCircuit m 1) :
    1 - (circuitCodeCount ℓ (E.size + n) : ℝ) / (2 ^ m : ℝ) -
        mcspRealErr E T - mcspUnifErr ℓ hm (E.size + n) T ≤
      distAdv (evalBitPRG E m) (fun y => evalBool T y 0) := by
  classical
  let s := E.size + n
  have hreal : (𝔼 x : Fin n → Bool, indicator (evalBool T (evalBitPRG E m x) 0)) =
      1 - mcspRealErr E T := by
    unfold mcspRealErr
    have hsum : (𝔼 x : Fin n → Bool, indicator (evalBool T (evalBitPRG E m x) 0)) +
        (𝔼 x : Fin n → Bool, indicator (decide (evalBool T (evalBitPRG E m x) 0 = false))) = 1 := by
      rw [← Finset.expect_add_distrib]
      have h1 : ∀ x : Fin n → Bool,
          indicator (evalBool T (evalBitPRG E m x) 0) +
            indicator (decide (evalBool T (evalBitPRG E m x) 0 = false)) = 1 := by
        intro x
        cases evalBool T (evalBitPRG E m x) 0 <;> norm_num [indicator]
      simp_rw [h1]
      exact Fintype.expect_const (1 : ℝ)
    linarith
  have hunif_le : (𝔼 y : Fin m → Bool, indicator (evalBool T y 0)) ≤
      (circuitCodeCount ℓ s : ℝ) / (2 ^ m : ℝ) + mcspUnifErr ℓ hm s T := by
    have hpt : ∀ y : Fin m → Bool,
        indicator (evalBool T y 0) ≤
          indicator (decide (IsCircuitCompressibleAt ℓ hm s y)) +
            indicator (decide (evalBool T y 0 ≠ decide (IsCircuitCompressibleAt ℓ hm s y))) := by
      intro y
      cases evalBool T y 0 <;> cases decide (IsCircuitCompressibleAt ℓ hm s y) <;>
        norm_num [indicator]
    have hexp : (𝔼 y : Fin m → Bool, indicator (evalBool T y 0)) ≤
        (𝔼 y : Fin m → Bool, indicator (decide (IsCircuitCompressibleAt ℓ hm s y))) +
          mcspUnifErr ℓ hm s T := by
      unfold mcspUnifErr
      rw [← Finset.expect_add_distrib]
      exact Finset.expect_le_expect fun y _ => hpt y
    have hcomp_prob : (𝔼 y : Fin m → Bool, indicator (decide (IsCircuitCompressibleAt ℓ hm s y))) ≤
        (circuitCodeCount ℓ s : ℝ) / (2 ^ m : ℝ) := by
      rw [expect_indicator_eq_card_div]
      have hcard_dom : (Fintype.card (Fin m → Bool) : ℝ) = (2 ^ m : ℝ) := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [hcard_dom]
      have hfilt : (Finset.univ.filter fun y : Fin m → Bool => IsCircuitCompressibleAt ℓ hm s y) =
          circuitKAtLeSet ℓ hm s := by
        ext y
        rw [Finset.mem_filter, mem_circuitKAtLeSet]
        simp only [Finset.mem_univ, true_and, IsCircuitCompressibleAt]
      rw [hfilt]
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_circuitKAt_le hm s) (by positivity)
    linarith
  unfold distAdv
  have hdiff : 1 - (circuitCodeCount ℓ s : ℝ) / (2 ^ m : ℝ) -
      mcspRealErr E T - mcspUnifErr ℓ hm s T ≤
      (𝔼 x : Fin n → Bool, indicator (evalBool T (evalBitPRG E m x) 0)) -
        (𝔼 y : Fin m → Bool, indicator (evalBool T y 0)) := by
    linarith
  exact le_trans hdiff (le_abs_self _)

/-- Exact-decider specialization of `mcsp_distinguishes_prg`: any exact `MCSP` decider for
`IsCircuitCompressibleAt ℓ hm (E.size + n)` distinguishes `E` from uniform with advantage at least
`1 - circuitCodeCount ℓ (E.size + n) / 2 ^ m`. -/
theorem exact_mcsp_distinguishes_prg {n ℓ m : ℕ} (hm : m ≤ 2 ^ ℓ)
    (E : BoolCircuit (n + ℓ) 1) (T : BoolCircuit m 1)
    (hdec : ∀ y : Fin m → Bool, evalBool T y 0 = true ↔ IsCircuitCompressibleAt ℓ hm (E.size + n) y) :
    1 - (circuitCodeCount ℓ (E.size + n) : ℝ) / (2 ^ m : ℝ) ≤
      distAdv (evalBitPRG E m) (fun y => evalBool T y 0) := by
  classical
  have hreal0 : mcspRealErr E T = 0 := by
    unfold mcspRealErr
    have hz : ∀ x : Fin n → Bool,
        indicator (decide (evalBool T (evalBitPRG E m x) 0 = false)) = 0 := by
      intro x
      have ht : evalBool T (evalBitPRG E m x) 0 = true :=
        (hdec _).mpr (bitPRG_output_compressible hm E x)
      simp [ht, indicator]
    simp_rw [hz]
    exact Fintype.expect_const (0 : ℝ)
  have hunif0 : mcspUnifErr ℓ hm (E.size + n) T = 0 := by
    unfold mcspUnifErr
    have hz : ∀ y : Fin m → Bool,
        indicator (decide (evalBool T y 0 ≠ decide (IsCircuitCompressibleAt ℓ hm (E.size + n) y))) =
          0 := by
      intro y
      have heq : evalBool T y 0 = decide (IsCircuitCompressibleAt ℓ hm (E.size + n) y) := by
        apply Bool.eq_iff_iff.mpr
        rw [hdec y, decide_eq_true_eq]
      simp [heq, indicator]
    simp_rw [hz]
    exact Fintype.expect_const (0 : ℝ)
  have h := mcsp_distinguishes_prg hm E T
  rw [hreal0, hunif0, sub_zero, sub_zero] at h
  exact h

/-- **PRG Security ⇒ Average-Case Hardness of `MCSP` / `K_s` (`prg_security_implies_mcsp_hard`):**
Contrapositive of `mcsp_distinguishes_prg`: if `E : BoolCircuit (n + ℓ) 1` is `(S, ε)`-pseudorandom
against all `BoolCircuit m 1` of size `≤ S`, then NO `BoolCircuit m 1` of size `≤ S` can solve
`IsCircuitCompressibleAt ℓ hm (E.size + n)` with total error
`mcspRealErr E T + mcspUnifErr ℓ hm (E.size + n) T ≤ 1 - ε - circuitCodeCount ℓ (E.size + n) / 2 ^ m`. -/
theorem prg_security_implies_mcsp_hard {n ℓ m S : ℕ} (hm : m ≤ 2 ^ ℓ)
    (E : BoolCircuit (n + ℓ) 1) {ε : ℝ}
    (hPRG : ∀ T : BoolCircuit m 1, T.size ≤ S →
      distAdv (evalBitPRG E m) (fun y => evalBool T y 0) < ε)
    (T : BoolCircuit m 1) (hT : T.size ≤ S) :
    1 - ε - (circuitCodeCount ℓ (E.size + n) : ℝ) / (2 ^ m : ℝ) <
      mcspRealErr E T + mcspUnifErr ℓ hm (E.size + n) T := by
  have h1 := mcsp_distinguishes_prg hm E T
  have h2 := hPRG T hT
  linarith

/-- General `IsPRGCompressible` distinguisher for ANY stretching multi-output circuit
`G : BoolCircuit n m` (`G.size ≤ s`): every output is `IsPRGCompressible G s`, while at most
`2 ^ n` out of `2 ^ m` uniform strings are. -/
theorem prgCompressible_distinguishes_prg {n m s : ℕ}
    (G : BoolCircuit n m) (hG : G.size ≤ s) (T : BoolCircuit m 1) :
    open Classical in
    1 - (2 ^ n : ℝ) / (2 ^ m : ℝ) -
        (𝔼 x : Fin n → Bool, indicator (decide (evalBool T (evalBool G x) 0 = false))) -
        (𝔼 y : Fin m → Bool, indicator (decide (evalBool T y 0 ≠ decide (IsPRGCompressible G s y)))) ≤
      distAdv (evalBool G) (fun y => evalBool T y 0) := by
  classical
  have hreal : (𝔼 x : Fin n → Bool, indicator (evalBool T (evalBool G x) 0)) =
      1 - (𝔼 x : Fin n → Bool, indicator (decide (evalBool T (evalBool G x) 0 = false))) := by
    have hsum : (𝔼 x : Fin n → Bool, indicator (evalBool T (evalBool G x) 0)) +
        (𝔼 x : Fin n → Bool, indicator (decide (evalBool T (evalBool G x) 0 = false))) = 1 := by
      rw [← Finset.expect_add_distrib]
      have h1 : ∀ x : Fin n → Bool,
          indicator (evalBool T (evalBool G x) 0) +
            indicator (decide (evalBool T (evalBool G x) 0 = false)) = 1 := by
        intro x; cases evalBool T (evalBool G x) 0 <;> norm_num [indicator]
      simp_rw [h1]
      exact Fintype.expect_const (1 : ℝ)
    linarith
  have hrange_card : (Finset.univ.filter fun y : Fin m → Bool => IsPRGCompressible G s y).card ≤
      2 ^ n := by
    have hsub : (Finset.univ.filter fun y : Fin m → Bool => IsPRGCompressible G s y) ⊆
        Finset.univ.image (evalBool G) := by
      intro y hy
      have hy' : IsPRGCompressible G s y := (Finset.mem_filter.mp hy).2
      exact Finset.mem_image.mpr ⟨hy'.2.choose, Finset.mem_univ _, hy'.2.choose_spec⟩
    calc (Finset.univ.filter fun y : Fin m → Bool => IsPRGCompressible G s y).card
        ≤ (Finset.univ.image (evalBool G)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
      _ = 2 ^ n := by simp [Fintype.card_bool, Fintype.card_fin]
  have hunif_le : (𝔼 y : Fin m → Bool, indicator (evalBool T y 0)) ≤
      (2 ^ n : ℝ) / (2 ^ m : ℝ) +
        (𝔼 y : Fin m → Bool,
          indicator (decide (evalBool T y 0 ≠ decide (IsPRGCompressible G s y)))) := by
    have hpt : ∀ y : Fin m → Bool,
        indicator (evalBool T y 0) ≤
          indicator (decide (IsPRGCompressible G s y)) +
            indicator (decide (evalBool T y 0 ≠ decide (IsPRGCompressible G s y))) := by
      intro y
      cases evalBool T y 0 <;> cases decide (IsPRGCompressible G s y) <;> norm_num [indicator]
    have hexp : (𝔼 y : Fin m → Bool, indicator (evalBool T y 0)) ≤
        (𝔼 y : Fin m → Bool, indicator (decide (IsPRGCompressible G s y))) +
          (𝔼 y : Fin m → Bool,
            indicator (decide (evalBool T y 0 ≠ decide (IsPRGCompressible G s y)))) := by
      rw [← Finset.expect_add_distrib]
      exact Finset.expect_le_expect fun y _ => hpt y
    have hcomp_prob : (𝔼 y : Fin m → Bool, indicator (decide (IsPRGCompressible G s y))) ≤
        (2 ^ n : ℝ) / (2 ^ m : ℝ) := by
      rw [expect_indicator_eq_card_div]
      have hcard_dom : (Fintype.card (Fin m → Bool) : ℝ) = (2 ^ m : ℝ) := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [hcard_dom]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hrange_card) (by positivity)
    linarith
  have _ := hG
  unfold distAdv
  exact le_trans (by linarith) (le_abs_self _)

/-! ### 4B. Verified Bitcoin `secp256k1` Goldreich–Levin PRG Circuit & Meta-Complexity Collapse of ECDLP -/

/-- Exact concrete gate upper bound for `secp256k1GLPRGCircuit : BoolCircuit 512 770`. -/
def secp256k1GLPRGBudget : ℕ :=
  reduceModNBudget + scalarMulGBudget + innerProdBudget 256

theorem secp256k1GLPRGBudget_eq : secp256k1GLPRGBudget = 563853580562 := by decide
theorem secp256k1GLPRGBudget_lt : secp256k1GLPRGBudget < 2 ^ 40 := by decide

/-- Constructively verified `Cslib` circuit (`512 → 770`) computing Bitcoin's `secp256k1`
Goldreich–Levin PRG `(kBits, r) ↦ (encodeSecpPoint (k • G), r, ⟨encodeNat 256 k.val, r⟩)` where
`k = (decodeNat kBits : ZMod n)` is canonicalized via `reduceModN` so every output bit-triple
uniquely determines its hard-core bit. -/
noncomputable def secp256k1GLPRGBuilt :
    Built (256 + 256) 770
      (fun u =>
        flattenSecpGL (secp256k1GLPRG ((decodeNat (left u) : ZMod Secp256k1.n), right u)))
      secp256k1GLPRGBudget :=
  let reducePair : Built (256 + 256) (256 + 256)
      (fun u => Fin.append (scalarBits (decodeNat (left u) : ZMod Secp256k1.n)) (right u))
      reduceModNBudget :=
    ((take (a := 256) (b := 256)).seq
      ⟨reduceModN.circuit, reduceModN.eval_eq, reduceModN.size_le⟩).pair
        (drop (a := 256) (b := 256))
    |>.budget (by omega)
  let stage2 : Built (256 + 256) (513 + 256 + 1)
      (fun v => Fin.append
        (Fin.append (encodeSecpPoint ((decodeNat (left v) : ZMod Secp256k1.n) • Secp256k1.gen))
          (right v))
        (word (innerProdMod2 (left v) (right v))))
      (scalarMulGBudget + innerProdBudget 256) :=
    ((((take (a := 256) (b := 256)).seq scalarMulGBuilt).pair (drop (a := 256) (b := 256))).pair
      (innerProdBuilt 256))
    |>.budget (by omega)
  (reducePair.seq stage2).spec (fun u => by
    simp only [left_append, right_append, flattenSecpGL, secp256k1GLPRG]
    rw [decode_zbits scalarBound, ZMod.natCast_zmod_val]
    rfl)
  |>.budget (by unfold secp256k1GLPRGBudget; omega)

/-- Verified Bitcoin `secp256k1` Goldreich–Levin PRG circuit (`512 → 770`, `< 2^40` gates). -/
noncomputable def secp256k1GLPRGCircuit : BoolCircuit 512 770 :=
  secp256k1GLPRGBuilt.circuit

theorem secp256k1GLPRGCircuit_size_le :
    secp256k1GLPRGCircuit.size ≤ secp256k1GLPRGBudget :=
  secp256k1GLPRGBuilt.size_le

theorem secp256k1GLPRGCircuit_size_lt : secp256k1GLPRGCircuit.size < 2 ^ 40 :=
  lt_of_le_of_lt secp256k1GLPRGCircuit_size_le secp256k1GLPRGBudget_lt

theorem secp256k1GLPRGCircuit_eval (kBits r : Fin 256 → Bool) :
    evalBool secp256k1GLPRGCircuit (Fin.append kBits r) =
      flattenSecpGL (secp256k1GLPRG ((decodeNat kBits : ZMod Secp256k1.n), r)) := by
  simpa only [secp256k1GLPRGCircuit, left_append, right_append] using
    secp256k1GLPRGBuilt.eval_eq (Fin.append kBits r)

theorem secp256k1GLPRGCircuit_eval_key (k : ZMod Secp256k1.n) (r : Fin 256 → Bool) :
    evalBool secp256k1GLPRGCircuit (Fin.append (encodeNat 256 k.val) r) =
      flattenSecpGL (secp256k1GLPRG (k, r)) := by
  rw [secp256k1GLPRGCircuit_eval,
    decodeNat_encodeNat 256 k.val (lt_trans (ZMod.val_lt k) Secp256k1.n_bit_bounds.2),
    ZMod.natCast_zmod_val]

private theorem flattenSecpGL_injective : Function.Injective flattenSecpGL := by
  rintro ⟨p₁, r₁, b₁⟩ ⟨p₂, r₂, b₂⟩ h
  have hleft : Fin.append p₁ r₁ = Fin.append p₂ r₂ := by
    funext i
    have hi := congrFun h (Fin.castAdd 1 i)
    simpa [flattenSecpGL] using hi
  have hb : b₁ = b₂ := by
    have hi := congrFun h (Fin.natAdd (513 + 256) (0 : Fin 1))
    simp only [flattenSecpGL, Fin.append_right] at hi
    exact hi
  have hp : p₁ = p₂ := by
    funext i
    have hi := congrFun hleft (Fin.castAdd 256 i)
    simpa using hi
  have hr : r₁ = r₂ := by
    funext i
    have hi := congrFun hleft (Fin.natAdd 513 i)
    simpa using hi
  subst hp; subst hr; subst hb; rfl

/-- **Bitcoin `secp256k1` GL-PRG Outputs Are Compressible & Uniquely Characterized
(`secp256k1_gl_prg_compressible`):**
1. Every valid Bitcoin GL-PRG output `y = flattenSecpGL (secp256k1GLPRG (k, r))` is compressible
   by `secp256k1GLPRGCircuit` within `secp256k1GLPRGBudget = 563,853,580,562 < 2 ^ 40` gates
   (and satisfies `HasSmallGenerator 512 secp256k1GLPRGBudget y`).
2. Across ALL structured tuples `(encodeSecpPoint (k • G), r, b)` (for EVERY `k : ZMod n`,
   `r : Fin 256 → Bool`, `b : Bool`), `y` is `secp256k1GLPRGCircuit`-compressible IF AND ONLY IF
   `b = innerProdMod2 (encodeNat 256 k.val) r`. -/
theorem secp256k1_gl_prg_compressible :
    (∀ (k : ZMod Secp256k1.n) (r : Fin 256 → Bool),
      IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget
        (flattenSecpGL (secp256k1GLPRG (k, r))) ∧
      HasSmallGenerator 512 secp256k1GLPRGBudget
        (flattenSecpGL (secp256k1GLPRG (k, r)))) ∧
    (∀ (k : ZMod Secp256k1.n) (r : Fin 256 → Bool) (b : Bool),
      IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget
        (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) ↔
        b = innerProdMod2 (encodeNat 256 k.val) r) := by
  constructor
  · intro k r
    have hcomp : IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget
        (flattenSecpGL (secp256k1GLPRG (k, r))) :=
      ⟨secp256k1GLPRGCircuit_size_le, Fin.append (encodeNat 256 k.val) r,
        secp256k1GLPRGCircuit_eval_key k r⟩
    exact ⟨hcomp, ⟨secp256k1GLPRGCircuit, Fin.append (encodeNat 256 k.val) r,
      secp256k1GLPRGCircuit_size_le, secp256k1GLPRGCircuit_eval_key k r⟩⟩
  · intro k r b
    constructor
    · rintro ⟨_, seed, hseed⟩
      let sL : Fin 256 → Bool := left (a := 256) (b := 256) seed
      let sR : Fin 256 → Bool := right (a := 256) (b := 256) seed
      have hsplit : seed = Fin.append sL sR := by
        funext i
        refine Fin.addCases (m := 256) (n := 256) (fun j => ?_) (fun j => ?_) i
        · simp [sL, left]
        · rw [Fin.append_right]
          rfl
      rw [hsplit, secp256k1GLPRGCircuit_eval] at hseed
      have hpair := flattenSecpGL_injective hseed
      simp only [secp256k1GLPRG, Prod.mk.injEq] at hpair
      rcases hpair with ⟨hpt, hr, hb⟩
      have hk : (decodeNat sL : ZMod Secp256k1.n) = k :=
        Secp256k1.smul_gen_bijective.injective (encodeSecpPoint_injective hpt)
      rw [← hb, hk, hr]
    · rintro rfl
      exact ⟨secp256k1GLPRGCircuit_size_le, Fin.append (encodeNat 256 k.val) r,
        secp256k1GLPRGCircuit_eval_key k r⟩

/-- Average-case error of a `BoolCircuit 770 1` decider `T` for
`IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget` over the structured `secp256k1`
Goldreich–Levin experiment `(k • G, r, b)`. -/
noncomputable def secpGLCompressErr (T : BoolCircuit 770 1) : ℝ :=
  open Classical in
  𝔼 k : ZMod Secp256k1.n, 𝔼 r : Fin 256 → Bool, 𝔼 b : Bool,
    indicator (decide (evalBool T (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) 0 ≠
      decide (IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget
        (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)))))

/-- **Exact Meta-Complexity / GL-Distinguisher Gap Identity (`secpGLAdv_eq_half_sub_mcsp_err`):**
For EVERY `T : BoolCircuit 770 1`, its Goldreich–Levin distinguishing advantage equals
`|1 / 2 - secpGLCompressErr T|` identically! -/
theorem secpGLAdv_eq_half_sub_mcsp_err (T : BoolCircuit 770 1) :
    secpGLAdv T = |1 / 2 - secpGLCompressErr T| := by
  classical
  have hpt : ∀ (k : ZMod Secp256k1.n) (r : Fin 256 → Bool),
      indicator (secpTest T k r (innerProdMod2 (encodeNat 256 k.val) r)) -
        (indicator (secpTest T k r false) + indicator (secpTest T k r true)) / 2 =
      1 / 2 - (𝔼 b : Bool, indicator (decide (
        evalBool T (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) 0 ≠
        decide (IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget
          (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)))))) := by
    intro k r
    have hcoin : ∀ f : Bool → ℝ, (𝔼 b : Bool, f b) = (f false + f true) / 2 := fun f => by
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
      simp [add_comm]
    rw [hcoin]
    have hiff := secp256k1_gl_prg_compressible.2 k r
    have hF : decide (IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget
        (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, false))) =
        decide (false = innerProdMod2 (encodeNat 256 k.val) r) :=
      decide_eq_decide.mpr (hiff false)
    have hT : decide (IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget
        (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, true))) =
        decide (true = innerProdMod2 (encodeNat 256 k.val) r) :=
      decide_eq_decide.mpr (hiff true)
    rw [hF, hT]
    change indicator (secpTest T k r (innerProdMod2 (encodeNat 256 k.val) r)) -
        (indicator (secpTest T k r false) + indicator (secpTest T k r true)) / 2 =
      1 / 2 - (indicator (decide (secpTest T k r false ≠
          decide (false = innerProdMod2 (encodeNat 256 k.val) r))) +
        indicator (decide (secpTest T k r true ≠
          decide (true = innerProdMod2 (encodeNat 256 k.val) r)))) / 2
    cases innerProdMod2 (encodeNat 256 k.val) r <;>
      cases secpTest T k r false <;> cases secpTest T k r true <;>
      norm_num [indicator]
  unfold secpGLAdv secpKeyGap bitGap secpGLCompressErr
  congr 1
  calc (𝔼 k : ZMod Secp256k1.n, 𝔼 r : Fin 256 → Bool,
        (indicator (secpTest T k r (secp256k1GLPRG (k, r)).2.2) -
          (indicator (secpTest T k r false) + indicator (secpTest T k r true)) / 2))
      = 𝔼 k : ZMod Secp256k1.n, 𝔼 r : Fin 256 → Bool,
          (1 / 2 - 𝔼 b : Bool, indicator (decide (
            evalBool T (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) 0 ≠
            decide (IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget
              (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)))))) := by
        refine Finset.expect_congr rfl fun k _ => Finset.expect_congr rfl fun r _ => hpt k r
    _ = 𝔼 k : ZMod Secp256k1.n,
          (1 / 2 - 𝔼 r : Fin 256 → Bool, 𝔼 b : Bool, indicator (decide (
            evalBool T (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) 0 ≠
            decide (IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget
              (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)))))) := by
        refine Finset.expect_congr rfl fun k _ => ?_
        rw [Finset.expect_sub_distrib, Fintype.expect_const]
    _ = 1 / 2 - 𝔼 k : ZMod Secp256k1.n, 𝔼 r : Fin 256 → Bool, 𝔼 b : Bool,
          indicator (decide (
            evalBool T (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) 0 ≠
            decide (IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget
              (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b))))) := by
        rw [Finset.expect_sub_distrib, Fintype.expect_const]

/-- **Meta-Complexity Solver Breaks Bitcoin's `secp256k1` ECDLP via Goldreich–Levin PRG
(`secp256k1_mcsp_breaks_ecdlp_gl_prg`):**
Any `Cslib` circuit `T : BoolCircuit 770 1` solving average-case `secp256k1GLPRG`-compressibility
(`IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget`) with error
`secpGLCompressErr T ≤ 1 / 2 - num / den` (`0 < num`, `0 < den`):
1. Achieves Goldreich–Levin distinguishing advantage `secpGLAdv T ≥ num / den`;
2. Produces a `≥ num / (2 * den)` fraction of Bitcoin private keys `k : ZMod Secp256k1.n` with
   fixed-key advantage `|secpKeyGap T k| ≥ num / (2 * den)`;
3. For EVERY such key `k` and subspace dimension `t ≥ 1` satisfying
   `2 * 256 * (2 * den)² ≤ 4 * num² * (2 ^ t - 1)`, yields a verified `Cslib` predictor
   `D : BoolCircuit (513 + 256) 1` of size **`≤ T.size + 2`** whose constructive `≤ 2 ^ t`-entry
   candidate list filtered by `secpVerifyFilter (k • G)` uniquely recovers `{encodeNat 256 k.val}`
   on at least `1 / 2` of all random `t`-vector seeds (wired directly through
   `HardnessRandomnessFloor.secp256k1_gl_prg_security_implies_ecdlp_recovery`)! -/
theorem secp256k1_mcsp_breaks_ecdlp_gl_prg (T : BoolCircuit 770 1)
    (num den t : ℕ) (hnum : 0 < num) (hden : 0 < den) (ht : 1 ≤ t)
    (herr : secpGLCompressErr T ≤ 1 / 2 - (num : ℝ) / (den : ℝ))
    (hsamples : 2 * 256 * (2 * den) ^ 2 ≤ 4 * num ^ 2 * (2 ^ t - 1)) :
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
                  {encodeNat 256 k.val}).card := by
  have hε_pos : (0 : ℝ) < (num : ℝ) / (den : ℝ) :=
    div_pos (Nat.cast_pos.mpr hnum) (Nat.cast_pos.mpr hden)
  have hadv : (num : ℝ) / (den : ℝ) ≤ secpGLAdv T := by
    rw [secpGLAdv_eq_half_sub_mcsp_err]
    exact le_trans (by linarith) (le_abs_self _)
  have hdist := secp256k1_gl_prg_distinguisher_to_predictor T hε_pos hadv
  refine ⟨hadv, hdist.1, fun k hk => ?_⟩
  have hk' : (num : ℝ) / ((2 * den : ℕ) : ℝ) ≤ |secpKeyGap T k| := by
    push_cast
    linarith [show ((num : ℝ) / (den : ℝ)) / 2 = (num : ℝ) / (2 * (den : ℝ)) by ring]
  exact secp256k1_gl_prg_security_implies_ecdlp_recovery T k t num (2 * den) ht (by omega)
    hk' hsamples

/-- **Exact Meta-Complexity Solver Compiles Directly into a 100%-Exact `secp256k1` ECDLP Circuit
(`secp256k1_exact_mcsp_builds_exact_ecdlp_circuit`):**
Any `BoolCircuit 770 1` deciding `IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget`
on all structured `(k • G, r, b)` tuples compiles constructively (by querying `r = basisVec j`,
`b = true` for `j = 0, ..., 255`) into a `100%`-exact `BoolCircuit 513 256` ECDLP solver of size
at most `256 * (T.size + 257)`. -/
theorem secp256k1_exact_mcsp_builds_exact_ecdlp_circuit (T : BoolCircuit 770 1)
    (hdec : ∀ (k : ZMod Secp256k1.n) (r : Fin 256 → Bool) (b : Bool),
      evalBool T (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) 0 = true ↔
        IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget
          (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b))) :
    ∃ C : BoolCircuit 513 256,
      SolvesSecpExact C ∧ C.size ≤ 256 * (T.size + 257) := by
  let bitBuilt (j : Fin 256) : Built 513 1
      (fun qBits => word (evalBool T
        (Fin.append (Fin.append qBits (basisVec j)) (word true)) 0))
      (T.size + 257) :=
    (((((Built.wire id).pair (constant (m := 513) (basisVec j))).pair
      (constant (m := 513) (word true))).seq
      ⟨T, fun _ => rfl, Nat.le_refl _⟩).spec (fun qBits => by
        funext i; fin_cases i; rfl)).budget (by omega)
  let solverBuilt := gather (T.size + 257) 256
    (fun qBits j => evalBool T (Fin.append (Fin.append qBits (basisVec j)) (word true)) 0)
    bitBuilt
  refine ⟨solverBuilt.circuit, fun k => ?_, solverBuilt.size_le⟩
  unfold solvesSecpAt
  have hev : evalBool solverBuilt.circuit (encodeSecpPoint (k • Secp256k1.gen)) =
      encodeNat 256 k.val := by
    rw [solverBuilt.eval_eq]
    funext j
    apply Bool.eq_iff_iff.mpr
    have h1 := hdec k (basisVec j) true
    have h2 := (secp256k1_gl_prg_compressible.2 k (basisVec j) true)
    have h3 : innerProdMod2 (encodeNat 256 k.val) (basisVec j) = (encodeNat 256 k.val) j :=
      innerProdMod2_basisVec (encodeNat 256 k.val) j
    change evalBool T (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), basisVec j, true)) 0 =
        true ↔ (encodeNat 256 k.val) j = true
    rw [h1, h2, h3, eq_comm]
  rw [hev, decodeNat_encodeNat 256 k.val (lt_trans (ZMod.val_lt k) Secp256k1.n_bit_bounds.2),
    ZMod.natCast_zmod_val]

/-- **Contrapositive Circuit Floor Transfer (`secp256k1_exact_ecdlp_floor_implies_mcsp_circuit_floor`):**
Any exact `secp256k1` circuit lower bound `B` immediately rules out exact
`secp256k1GLPRG`-compressibility circuits `T : BoolCircuit 770 1` with `256 * (T.size + 257) < B`. -/
theorem secp256k1_exact_ecdlp_floor_implies_mcsp_circuit_floor (B : ℕ)
    (hFloor : ConcreteSecp256k1ExactCircuitFloor B)
    (T : BoolCircuit 770 1)
    (hdec : ∀ (k : ZMod Secp256k1.n) (r : Fin 256 → Bool) (b : Bool),
      evalBool T (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b)) 0 = true ↔
        IsPRGCompressible secp256k1GLPRGCircuit secp256k1GLPRGBudget
          (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen), r, b))) :
    B ≤ 256 * (T.size + 257) := by
  obtain ⟨C, hexact, hCsz⟩ := secp256k1_exact_mcsp_builds_exact_ecdlp_circuit T hdec
  exact le_trans (hFloor C hexact) hCsz

end RhoFloor.MetaComplexityOWFFloor
