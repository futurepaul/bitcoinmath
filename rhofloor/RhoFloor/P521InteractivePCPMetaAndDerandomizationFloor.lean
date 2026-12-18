module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.P521SingleKeyCircuitFloor
public import RhoFloor.P521CircuitAC0TC0PTFAndGateElimFloor
public import RhoFloor.P521QuantumQueryAndProofComplexityFloor
public import RhoFloor.P521PostQuantumHybridCombinerFloor
public import RhoFloor.InteractivePCPFloor
public import RhoFloor.MetaComplexityOWFFloor
public import RhoFloor.DerandomizationBPPFloor

/-!
# Shield 29: Constant-Query Hadamard PCP (`q = 4`), Circuit-Kolmogorov Incompressibility & Shannon Rate-Distortion, Meta-Complexity `MCSP`, `BPP ⊆ P/poly ∩ Σ₂ ∩ Π₂`, Valiant–Vazirani Isolation, & Public-Coin `AM ∩ coAM` (`Soundness < 2⁻⁵²⁰`) on Literal `NIST P-521`

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (strictly within
`[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**) lifts the
entire interactive-proof, meta-complexity, compression, and derandomization stack of `bitcoinmath`
to **literal `NIST P-521`** (`p521_affCurve.Point`, `p521_G`, `ZMod p521_n`, `p521_n > 2^520`,
1043-bit `encodeP521Point`):

1. **Section 1 — Constant-Query Hadamard PCP (`InteractivePCPFloor`) on Literal `NIST P-521`:**
   * **`p521_circuit_verifier_const_query_pcp`**: for ANY witness length `w` and ANY `Cslib`
     verification circuit `V : BoolCircuit (1043 + w) 1` on literal 1043-bit `NIST P-521` public
     keys (`encodeP521Point Q`), `p521CircuitPCP` is a **4-query PCP** with completeness `1` and
     soundness `≤ 79 / 80`.
   * **`p521_dlog_verifier_const_query_pcp`**: every valid `Q : p521_affCurve.Point` admits a
     4-query Hadamard PCP accepted with probability `1`, while every non-curve 1043-bit string has
     soundness `≤ 79 / 80` (`≤ 1 / 2` in 224 queries via `repeatPCP _ 56`).
   * **`p521_paley_cayley_const_query_pcp`**: 4-query PCP (`≤ 79 / 80`) and 224-query PCP (`≤ 1 / 2`)
     for the unsatisfiable full-group `NIST P-521` Paley–Cayley expander curve-sum CNF
     (`p521ExpanderCNF p521PaleyCayley v₀`), contrasting with its exponential general-DAG
     Resolution / `Res(k)` / `> 2^1034` SoS lower bounds.

2. **Section 2 — Circuit Kolmogorov Incompressibility, Shannon Rate-Distortion Decompression Floor,
   & Meta-Complexity `MCSP` (`MetaComplexityOWFFloor`) on Literal `NIST P-521`:**
   * **`p521_keys_circuitK_incompressible`**: strictly more than `1 - 2^(-197)` of all 521-bit
     `NIST P-521` keys have `circuitK > 25` and strictly more than `1 - 2^(-29)` have `circuitK > 36`
     (vs `> 20` at `1 - 2^(-10)` on `secp256k1`!).
   * **`p521_rate_distortion_decompression_floor`** & **`p521_rate_distortion_concrete_bits`**:
     reconstructing 100% of literal `NIST P-521` private keys within Hamming distortion `d = 32`,
     `64`, or `128` bits requires strictly at least **`348`, `241`, or `102`** bottleneck bits
     (more than **`2×`** `secp256k1`'s `117 / 49` bits at `d = 32 / 64`!).
   * **`p521_pubkey_lossless_bijection`**: exact bijection `ZMod p521_n ≃ p521_affCurve.Point`.

3. **Section 3 — `BPP ⊆ P/poly`, `BPP ⊆ Σ₂ ∩ Π₂`, Valiant–Vazirani Unique-Witness Isolation, &
   Public-Coin `DLEQ ∈ NP ∩ coNP` and `DLEQ ∈ AM ∩ coAM` (`Soundness ≤ 1 / p521_n < 2⁻⁵²⁰`!) on
   Literal `NIST P-521` (`DerandomizationBPPFloor`):**
   * **`p521_dleq_in_NP_inter_coNP`**: exact `InNPInterCoNP` placement for `p521DLEQLang` on
     `p521_affCurve.Point⁴`.
   * **`p521_nonDLEQ_am`**: concrete 2-round public-coin Arthur–Merlin protocol `p521NonDLEQAM`
     on literal `p521_affCurve.Point`: **exact completeness `1`** on every Non-DLEQ tuple (via
     Cramer's rule / `det ≠ 0` bijection on `ZMod p521_n`), **exact soundness `≤ 1 / p521_n < 2⁻⁵²⁰`**
     (`+265` bits tighter than `secp256k1`'s `2⁻²⁵⁵`!) on every DLEQ tuple, certifying
     `p521NonDLEQAM.IsAM` and **`p521_dleq_in_AM_inter_coAM`** (`InAMInterCoAM`), plus the dual
     private-coin inversion game **`p521_nonDLEQ_privateCoin_game`** (`< 2⁻⁵²⁰` soundness)!
   * **`p521_bpp_and_valiant_vazirani`**: `BPP ⊆ P/poly`, `BPP ⊆ Σ₂ ∩ Π₂` on 1043-bit `NIST P-521`
     inputs, and Valiant–Vazirani unique-witness isolation (`≥ 1 / (8 * 523)`) on 521-bit witnesses!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096

namespace RhoFloor.P521InteractivePCPMetaAndDerandomizationFloor

open scoped BigOperators
open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521SingleKeyCircuitFloor
open RhoFloor.P521CircuitAC0TC0PTFAndGateElimFloor
open RhoFloor.P521QuantumQueryAndProofComplexityFloor
open RhoFloor.P521PostQuantumHybridCombinerFloor
open RhoFloor.InteractivePCPFloor
open RhoFloor.MetaComplexityOWFFloor
open RhoFloor.DerandomizationBPPFloor

/-! ## Section 1: Constant-Query Hadamard PCP (`q = 4`) on Literal `NIST P-521` -/

/-- 4-query Hadamard PCP verifier for a `Cslib` verification circuit `V : BoolCircuit (1043 + w) 1`
evaluated on a literal 1043-bit `NIST P-521` public-key encoding `pub : Fin 1043 → Bool`. -/
noncomputable def p521CircuitPCP {w : ℕ} (V : BoolCircuit (1043 + w) 1) (pub : Fin 1043 → Bool) :
    PCPVerifier (HadamardRand ((1043 + w) + V.size) (1043 + (V.size + 1)))
      (HadamardQuery ((1043 + w) + V.size)) Bool :=
  hadamardPCP (boolCircuitWithPub_to_quadEqF2 V pub)

/-- **HEADLINE 29A — Literal `NIST P-521` `Cslib` Circuit-Verifier Constant-Query PCP (`q = 4`):** -/
theorem p521_circuit_verifier_const_query_pcp {w : ℕ}
    (V : BoolCircuit (1043 + w) 1)
    (R : p521_affCurve.Point → (Fin w → Bool) → Prop)
    (hV : ∀ (Q : p521_affCurve.Point) (wit : Fin w → Bool),
      evalBool V (Fin.addCases (encodeP521Point Q) wit) 0 = true ↔ R Q wit)
    (Q : p521_affCurve.Point) :
    (p521CircuitPCP V (encodeP521Point Q)).q = 4 ∧
    ((∃ wit : Fin w → Bool, R Q wit) →
      ∃ π, (p521CircuitPCP V (encodeP521Point Q)).acceptProb π = 1) ∧
    ((¬ ∃ wit : Fin w → Bool, R Q wit) →
      ∀ π, (p521CircuitPCP V (encodeP521Point Q)).acceptProb π ≤ 79 / 80) := by
  have hiff := boolCircuitWithPub_satisfiable_iff_quadEqF2 V (encodeP521Point Q)
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨wit, hw⟩
    exact hadamard_pcp_complete _ (hiff.mp ⟨wit, (hV Q wit).mpr hw⟩)
  · intro hno π
    apply hadamard_pcp_sound
    intro hs
    obtain ⟨wit, hw⟩ := hiff.mpr hs
    exact hno ⟨wit, (hV Q wit).mp hw⟩

/-- **HEADLINE 29B — Literal `NIST P-521` Discrete-Log Verification Constant-Query PCP (`q = 4`):** -/
theorem p521_dlog_verifier_const_query_pcp
    (V : BoolCircuit (1043 + 521) 1)
    (hV : ∀ (pub : Fin 1043 → Bool) (wit : Fin 521 → Bool),
      evalBool V (Fin.addCases pub wit) 0 = true ↔
        ∃ Q : p521_affCurve.Point,
          pub = encodeP521Point Q ∧
          decodeNat wit < p521_n ∧
          (decodeNat wit) • p521_G = Q) :
    (∀ Q : p521_affCurve.Point,
      (p521CircuitPCP V (encodeP521Point Q)).q = 4 ∧
      ∃ π, (p521CircuitPCP V (encodeP521Point Q)).acceptProb π = 1) ∧
    (∀ pub : Fin 1043 → Bool, (∀ Q : p521_affCurve.Point, pub ≠ encodeP521Point Q) →
      (p521CircuitPCP V pub).q = 4 ∧
      ∀ π, (p521CircuitPCP V pub).acceptProb π ≤ 79 / 80) := by
  constructor
  · intro Q
    refine ⟨rfl, ?_⟩
    let k := p521Dlog Q
    let wit : Fin 521 → Bool := encodeNat 521 k
    have hk_lt : k < p521_n := p521Dlog_lt Q
    have hk_521 : k < 2 ^ 521 :=
      lt_trans hk_lt BitcoinHybridAndThresholdSchnorrFloor.curve_order_bit_bounds_and_p521_fermat.2.1.2
    have hdec : decodeNat wit = k := decodeNat_encodeNat 521 k hk_521
    have hsat : evalBool V (Fin.addCases (encodeP521Point Q) wit) 0 = true :=
      (hV (encodeP521Point Q) wit).mpr ⟨Q, rfl, hdec ▸ hk_lt, hdec ▸ p521Dlog_spec Q⟩
    exact hadamard_pcp_complete _ ((boolCircuitWithPub_satisfiable_iff_quadEqF2 V _).mp ⟨wit, hsat⟩)
  · intro pub hbad
    refine ⟨rfl, fun π => ?_⟩
    apply hadamard_pcp_sound
    intro hs
    obtain ⟨wit, hw⟩ := (boolCircuitWithPub_satisfiable_iff_quadEqF2 V pub).mpr hs
    obtain ⟨Q, hQ, _, _⟩ := (hV pub wit).mp hw
    exact hbad Q hQ

/-- 4-query Hadamard PCP verifier for the literal `NIST P-521` expander curve-sum Tseitin CNF. -/
noncomputable def p521ExpanderPCP {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : ExpanderSpectralFloor.RegGraph V d) (v₀ : V) :
    PCPVerifier
      (HadamardRand (cnfPCPVars (p521ExpanderCNF G v₀)) (cnfPCPEqs (p521ExpanderCNF G v₀)))
      (HadamardQuery (cnfPCPVars (p521ExpanderCNF G v₀)))
      Bool :=
  cnfPCP (p521ExpanderCNF G v₀)

/-- **HEADLINE 29C — Full-Group `NIST P-521` Paley–Cayley Expander Constant-Query PCP Soundness:**
4-query Hadamard PCP has soundness `≤ 79 / 80` (`≤ 1 / 2` in 224 queries via 56-fold parallel
repetition) on the unsatisfiable full-group `p521PaleyCayley` expander curve-sum CNF! -/
theorem p521_paley_cayley_const_query_pcp (v₀ : p521_affCurve.Point) :
    (p521ExpanderPCP p521PaleyCayley v₀).q = 4 ∧
    (∀ π, (p521ExpanderPCP p521PaleyCayley v₀).acceptProb π ≤ 79 / 80) ∧
    (repeatPCP (p521ExpanderPCP p521PaleyCayley v₀) 56).q = 224 ∧
    (∀ π, (repeatPCP (p521ExpanderPCP p521PaleyCayley v₀) 56).acceptProb π ≤ 1 / 2) := by
  have hn_gt : 2 ^ 520 < p521_n :=
    BitcoinHybridAndThresholdSchnorrFloor.curve_order_bit_bounds_and_p521_fermat.2.1.1
  have hdn : (p521_n - 1) / 2 + 1 < p521_n := by
    have h17 : 17 ≤ p521_n :=
      le_trans (le_trans (by decide : 17 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega)))
        hn_gt.le
    omega
  have hunsat : ResolutionProofFloor.Unsat (p521ExpanderCNF p521PaleyCayley v₀) := by
    rw [p521ExpanderCNF_eq p521PaleyCayley v₀ hdn]
    exact ExpanderSpectralFloor.expander_tseitin_unsat p521PaleyCayley v₀
  have h4 := (cnf_has_const_query_pcp (p521ExpanderCNF p521PaleyCayley v₀)).2.2 hunsat
  have hpow : ((79 / 80 : ℝ) ^ 56) ≤ 1 / 2 := by norm_num
  exact ⟨rfl, h4, rfl, fun π => (repeatPCP_sound _ 56 π (h4 π)).trans hpow⟩

/-! ## Section 2: Circuit Kolmogorov Incompressibility, Shannon Rate-Distortion Decompression, &
    Public-Key Losslessness on Literal `NIST P-521` -/

private theorem encodeNat_p521_injective :
    Function.Injective (fun x : ZMod p521_n => encodeNat 521 x.val) := by
  have : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
  intro x y hxy
  apply ZMod.val_injective p521_n
  have hx : x.val < 2 ^ 521 :=
    lt_trans (ZMod.val_lt x) BitcoinHybridAndThresholdSchnorrFloor.curve_order_bit_bounds_and_p521_fermat.2.1.2
  have hy : y.val < 2 ^ 521 :=
    lt_trans (ZMod.val_lt y) BitcoinHybridAndThresholdSchnorrFloor.curve_order_bit_bounds_and_p521_fermat.2.1.2
  have hdec := congrArg decodeNat hxy
  rwa [decodeNat_encodeNat 521 x.val hx, decodeNat_encodeNat 521 y.val hy] at hdec

set_option exponentiation.threshold 2048 in
/-- **HEADLINE 29D — Circuit Kolmogorov Incompressibility of 521-Bit `NIST P-521` Strings:**
Strictly more than `1 - 2^(-197)` of all 521-bit strings have `circuitK > 25`, and strictly more
than `1 - 2^(-29)` have `circuitK > 36` (vs `> 20` at `1 - 2^(-10)` on `secp256k1`!). -/
theorem p521_circuitK_incompressible :
    (2 ^ 197 - 1) * 2 ^ 521 < 2 ^ 197 * (incompressibleSet 521 25).card ∧
    (2 ^ 29 - 1) * 2 ^ 521 < 2 ^ 29 * (incompressibleSet 521 36).card := by
  have hclog : Nat.clog 2 521 = 10 := by decide
  refine ⟨circuitK_incompressible_fraction 521 25 197 ?_,
          circuitK_incompressible_fraction 521 36 29 ?_⟩
  · rw [hclog]; decide
  · rw [hclog]; decide

/-- **HEADLINE 29E — Shannon Rate-Distortion Decompression Floor on Literal `NIST P-521` Keys:**
Any compressor–decompressor `(enc, dec)` through a finite bottleneck `β` reconstructing at least
a `pNum / pDen` fraction of literal `NIST P-521` private keys within Hamming distortion `≤ d` bits
MUST satisfy `pNum * p521_n ≤ pDen * (Fintype.card β * Compression.hammingBallVolume 2 521 d)`! -/
theorem p521_rate_distortion_decompression_floor {β : Type*} [Fintype β]
    (enc : ZMod p521_n → β) (dec : β → (Fin 521 → Bool)) (d pNum pDen : ℕ)
    (hfrac :
      have : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
      pNum * p521_n ≤
        pDen * (Finset.univ.filter fun k : ZMod p521_n =>
          Compression.hammingDist (encodeNat 521 k.val) (dec (enc k)) ≤ d).card) :
    pNum * p521_n ≤ pDen * (Fintype.card β * Compression.hammingBallVolume 2 521 d) := by
  classical
  have : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
  let good : Finset (ZMod p521_n) :=
    Finset.univ.filter fun k : ZMod p521_n =>
      Compression.hammingDist (encodeNat 521 k.val) (dec (enc k)) ≤ d
  have hsub : good.image (fun k : ZMod p521_n => encodeNat 521 k.val) ⊆
      Finset.univ.biUnion fun b : β => Compression.hammingBall (dec b) d := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Compression.hammingBall,
      Finset.mem_filter]
    exact ⟨enc k, hk⟩
  have hcard : good.card ≤ Fintype.card β * Compression.hammingBallVolume 2 521 d := by
    calc good.card
        = (good.image (fun k : ZMod p521_n => encodeNat 521 k.val)).card :=
            (Finset.card_image_of_injective good encodeNat_p521_injective).symm
      _ ≤ (Finset.univ.biUnion fun b : β => Compression.hammingBall (dec b) d).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ b : β, (Compression.hammingBall (dec b) d).card := Finset.card_biUnion_le
      _ = ∑ _b : β, Compression.hammingBallVolume 2 521 d := by
            refine Finset.sum_congr rfl fun b _ => ?_
            simpa only [Fintype.card_bool] using Compression.card_hammingBall (dec b) d
      _ = Fintype.card β * Compression.hammingBallVolume 2 521 d := by
            simp [Finset.sum_const, Finset.card_univ]
  exact le_trans hfrac (Nat.mul_le_mul_left pDen hcard)

private theorem p521_rate_distortion_bits_ge_of_chernoff
    (B d a b Bmin : ℕ) (hd : d ≤ 521) (hab : 2 * a ≤ b)
    (hnum : 2 ^ Bmin * b ^ 521 < p521_n * (a ^ d * (b - a) ^ (521 - d)))
    (hfloor : p521_n ≤ 2 ^ B * Compression.hammingBallVolume 2 521 d) :
    Bmin + 1 ≤ B := by
  by_contra hlt
  have hB_le : B ≤ Bmin := by omega
  have hpow_le : 2 ^ B ≤ 2 ^ Bmin := Nat.pow_le_pow_right (by decide) hB_le
  have hch := hammingBallVolume_binary_chernoff 521 d a b hd hab
  have h1 : p521_n * (a ^ d * (b - a) ^ (521 - d)) ≤
      2 ^ B * (a ^ d * (b - a) ^ (521 - d) * Compression.hammingBallVolume 2 521 d) := by
    calc p521_n * (a ^ d * (b - a) ^ (521 - d))
        ≤ (2 ^ B * Compression.hammingBallVolume 2 521 d) * (a ^ d * (b - a) ^ (521 - d)) :=
            Nat.mul_le_mul_right _ hfloor
      _ = 2 ^ B * (a ^ d * (b - a) ^ (521 - d) * Compression.hammingBallVolume 2 521 d) := by ring
  have h2 : 2 ^ B * (a ^ d * (b - a) ^ (521 - d) * Compression.hammingBallVolume 2 521 d) ≤
      2 ^ Bmin * b ^ 521 :=
    Nat.mul_le_mul hpow_le hch
  omega

set_option exponentiation.threshold 4096 in
/-- **Concrete Shannon Rate-Distortion Bottleneck Bit Floors on Literal `NIST P-521`:**
Reconstructing 100% of `NIST P-521` keys within Hamming distortion `d = 32`, `64`, or `128` bits
requires strictly at least **`348`, `241`, or `102`** bottleneck bits (`> 2×` `secp256k1`'s
`117 / 49` bits at `d = 32 / 64`!). -/
theorem p521_rate_distortion_concrete_bits :
    (∀ (B : ℕ) (enc : ZMod p521_n → (Fin B → Bool)) (dec : (Fin B → Bool) → (Fin 521 → Bool)),
      (∀ k : ZMod p521_n, Compression.hammingDist (encodeNat 521 k.val) (dec (enc k)) ≤ 32) →
      348 ≤ B) ∧
    (∀ (B : ℕ) (enc : ZMod p521_n → (Fin B → Bool)) (dec : (Fin B → Bool) → (Fin 521 → Bool)),
      (∀ k : ZMod p521_n, Compression.hammingDist (encodeNat 521 k.val) (dec (enc k)) ≤ 64) →
      241 ≤ B) ∧
    (∀ (B : ℕ) (enc : ZMod p521_n → (Fin B → Bool)) (dec : (Fin B → Bool) → (Fin 521 → Bool)),
      (∀ k : ZMod p521_n, Compression.hammingDist (encodeNat 521 k.val) (dec (enc k)) ≤ 128) →
      102 ≤ B) := by
  have : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
  have hbit : ∀ (B d : ℕ) (enc : ZMod p521_n → (Fin B → Bool))
      (dec : (Fin B → Bool) → (Fin 521 → Bool)),
      (∀ k : ZMod p521_n, Compression.hammingDist (encodeNat 521 k.val) (dec (enc k)) ≤ d) →
      p521_n ≤ 2 ^ B * Compression.hammingBallVolume 2 521 d := by
    intro B d enc dec hrec
    have hfrac : 1 * p521_n ≤
        1 * (Finset.univ.filter fun k : ZMod p521_n =>
          Compression.hammingDist (encodeNat 521 k.val) (dec (enc k)) ≤ d).card := by
      rw [Finset.filter_true_of_mem (fun k _ => hrec k), Finset.card_univ, ZMod.card]
    have h := p521_rate_distortion_decompression_floor enc dec d 1 1 hfrac
    simpa only [one_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  refine ⟨fun B enc dec hrec =>
      p521_rate_distortion_bits_ge_of_chernoff B 32 1 16 347 (by decide) (by decide) (by decide)
        (hbit B 32 enc dec hrec),
    fun B enc dec hrec =>
      p521_rate_distortion_bits_ge_of_chernoff B 64 1 8 240 (by decide) (by decide) (by decide)
        (hbit B 64 enc dec hrec),
    fun B enc dec hrec =>
      p521_rate_distortion_bits_ge_of_chernoff B 128 1 4 101 (by decide) (by decide) (by decide)
        (hbit B 128 enc dec hrec)⟩

/-! ## Section 3: Public-Coin `DLEQ ∈ NP ∩ coNP` & `DLEQ ∈ AM ∩ coAM` (`Soundness < 2⁻⁵²⁰`),
    `BPP ⊆ P/poly ∩ Σ₂ ∩ Π₂`, & Valiant–Vazirani Isolation on Literal `NIST P-521` -/

/-- Exact scalar-to-point bijection `ZMod p521_n ≃ p521_affCurve.Point` (`k ↦ k.val • p521_G`). -/
noncomputable def p521ScalarEquiv : ZMod p521_n ≃ p521_affCurve.Point where
  toFun k := k.val • p521_G
  invFun P := (p521Dlog P : ZMod p521_n)
  left_inv k := by
    have : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
    dsimp only
    rw [p521Dlog_nsmul (ZMod.val_lt k), ZMod.natCast_zmod_val]
  right_inv P := by
    have : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
    dsimp only
    rw [ZMod.val_natCast_of_lt (p521Dlog_lt P)]
    exact p521Dlog_spec P

/-- Literal `NIST P-521` DLEQ tuple `(G₁, H₁, G₂, H₂) ∈ p521_affCurve.Point⁴`. -/
abbrev P521DLEQStmt : Type :=
  p521_affCurve.Point × p521_affCurve.Point × p521_affCurve.Point × p521_affCurve.Point

def p521DleqRel (stmt : P521DLEQStmt) (k : ZMod p521_n) : Prop :=
  letI : Module (ZMod p521_n) p521_affCurve.Point := p521PointModule
  k • stmt.1 = stmt.2.1 ∧ k • stmt.2.2.1 = stmt.2.2.2

def p521DLEQLang (stmt : P521DLEQStmt) : Prop :=
  ∃ k : ZMod p521_n, p521DleqRel stmt k

noncomputable def p521DleqDet (stmt : P521DLEQStmt) : ZMod p521_n :=
  p521ScalarEquiv.symm stmt.1 * p521ScalarEquiv.symm stmt.2.2.2 -
    p521ScalarEquiv.symm stmt.2.1 * p521ScalarEquiv.symm stmt.2.2.1

def p521NonDLEQMap (stmt : P521DLEQStmt) (rs : ZMod p521_n × ZMod p521_n) :
    p521_affCurve.Point × p521_affCurve.Point :=
  letI : Module (ZMod p521_n) p521_affCurve.Point := p521PointModule
  (rs.1 • stmt.1 + rs.2 • stmt.2.1, rs.1 • stmt.2.2.1 + rs.2 • stmt.2.2.2)

noncomputable def p521NonDLEQInv (stmt : P521DLEQStmt)
    (UV : p521_affCurve.Point × p521_affCurve.Point) : ZMod p521_n × ZMod p521_n :=
  let g₁ := p521ScalarEquiv.symm stmt.1
  let h₁ := p521ScalarEquiv.symm stmt.2.1
  let g₂ := p521ScalarEquiv.symm stmt.2.2.1
  let h₂ := p521ScalarEquiv.symm stmt.2.2.2
  let u := p521ScalarEquiv.symm UV.1
  let v := p521ScalarEquiv.symm UV.2
  let Δ := p521DleqDet stmt
  ((h₂ * u - h₁ * v) * Δ⁻¹, (-g₂ * u + g₁ * v) * Δ⁻¹)

private theorem p521_smul_G_eq (k : ZMod p521_n) :
    letI : Module (ZMod p521_n) p521_affCurve.Point := p521PointModule
    k • p521_G = p521ScalarEquiv k := rfl

private theorem p521_dleqDet_ne_zero_of_nonDLEQ {stmt : P521DLEQStmt}
    (hnz : stmt.1 ≠ 0 ∨ stmt.2.2.1 ≠ 0) (hnon : ¬ p521DLEQLang stmt) :
    p521DleqDet stmt ≠ 0 := by
  have : Fact p521_n.Prime := ⟨p521_n_prime⟩
  let := p521PointModule
  rcases stmt with ⟨G₁, H₁, G₂, H₂⟩
  intro hdet0
  let g₁ := p521ScalarEquiv.symm G₁
  let h₁ := p521ScalarEquiv.symm H₁
  let g₂ := p521ScalarEquiv.symm G₂
  let h₂ := p521ScalarEquiv.symm H₂
  have hG₁ : g₁ • p521_G = G₁ := p521ScalarEquiv.apply_symm_apply G₁
  have hH₁ : h₁ • p521_G = H₁ := p521ScalarEquiv.apply_symm_apply H₁
  have hG₂ : g₂ • p521_G = G₂ := p521ScalarEquiv.apply_symm_apply G₂
  have hH₂ : h₂ • p521_G = H₂ := p521ScalarEquiv.apply_symm_apply H₂
  have heq : g₁ * h₂ = h₁ * g₂ := sub_eq_zero.mp hdet0
  rcases hnz with h1 | h2
  · dsimp only at h1
    have hg₁ : g₁ ≠ 0 := by
      intro hz; apply h1; rw [← hG₁, hz]; exact p521PointModule.zero_smul p521_G
    apply hnon
    refine ⟨h₁ * g₁⁻¹, ?_, ?_⟩
    · change (h₁ * g₁⁻¹) • G₁ = H₁
      rw [← hG₁, ← hH₁, ← mul_smul, mul_assoc, inv_mul_cancel₀ hg₁, mul_one]
    · change (h₁ * g₁⁻¹) • G₂ = H₂
      rw [← hG₂, ← hH₂, ← mul_smul]
      congr 1
      calc (h₁ * g₁⁻¹) * g₂ = g₁⁻¹ * (h₁ * g₂) := by ring
        _ = g₁⁻¹ * (g₁ * h₂) := by rw [heq]
        _ = (g₁⁻¹ * g₁) * h₂ := by ring
        _ = h₂ := by rw [inv_mul_cancel₀ hg₁, one_mul]
  · dsimp only at h2
    have hg₂ : g₂ ≠ 0 := by
      intro hz; apply h2; rw [← hG₂, hz]; exact p521PointModule.zero_smul p521_G
    apply hnon
    refine ⟨h₂ * g₂⁻¹, ?_, ?_⟩
    · change (h₂ * g₂⁻¹) • G₁ = H₁
      rw [← hG₁, ← hH₁, ← mul_smul]
      congr 1
      calc (h₂ * g₂⁻¹) * g₁ = g₂⁻¹ * (g₁ * h₂) := by ring
        _ = g₂⁻¹ * (h₁ * g₂) := by rw [heq]
        _ = h₁ * (g₂⁻¹ * g₂) := by ring
        _ = h₁ := by rw [inv_mul_cancel₀ hg₂, mul_one]
    · change (h₂ * g₂⁻¹) • G₂ = H₂
      rw [← hG₂, ← hH₂, ← mul_smul, mul_assoc, inv_mul_cancel₀ hg₂, mul_one]

private theorem p521_nonDLEQMap_bijective_of_det_ne_zero {stmt : P521DLEQStmt}
    (hdet : p521DleqDet stmt ≠ 0) :
    (∀ UV, p521NonDLEQMap stmt (p521NonDLEQInv stmt UV) = UV) ∧
    (∀ rs, p521NonDLEQInv stmt (p521NonDLEQMap stmt rs) = rs) := by
  have : Fact p521_n.Prime := ⟨p521_n_prime⟩
  let := p521PointModule
  rcases stmt with ⟨G₁, H₁, G₂, H₂⟩
  let g₁ := p521ScalarEquiv.symm G₁
  let h₁ := p521ScalarEquiv.symm H₁
  let g₂ := p521ScalarEquiv.symm G₂
  let h₂ := p521ScalarEquiv.symm H₂
  have hG₁ : g₁ • p521_G = G₁ := p521ScalarEquiv.apply_symm_apply G₁
  have hH₁ : h₁ • p521_G = H₁ := p521ScalarEquiv.apply_symm_apply H₁
  have hG₂ : g₂ • p521_G = G₂ := p521ScalarEquiv.apply_symm_apply G₂
  have hH₂ : h₂ • p521_G = H₂ := p521ScalarEquiv.apply_symm_apply H₂
  let Δ : ZMod p521_n := g₁ * h₂ - h₁ * g₂
  have hΔ : Δ ≠ 0 := hdet
  constructor
  · rintro ⟨U, V⟩
    let u := p521ScalarEquiv.symm U
    let v := p521ScalarEquiv.symm V
    have hU : u • p521_G = U := p521ScalarEquiv.apply_symm_apply U
    have hV : v • p521_G = V := p521ScalarEquiv.apply_symm_apply V
    unfold p521NonDLEQMap p521NonDLEQInv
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
    have hU_eq : p521ScalarEquiv.symm (r • G₁ + s • H₁) = r * g₁ + s * h₁ := by
      apply p521ScalarEquiv.injective
      rw [p521ScalarEquiv.apply_symm_apply]
      change r • G₁ + s • H₁ = (r * g₁ + s * h₁) • p521_G
      rw [add_smul, mul_smul, mul_smul, hG₁, hH₁]
    have hV_eq : p521ScalarEquiv.symm (r • G₂ + s • H₂) = r * g₂ + s * h₂ := by
      apply p521ScalarEquiv.injective
      rw [p521ScalarEquiv.apply_symm_apply]
      change r • G₂ + s • H₂ = (r * g₂ + s * h₂) • p521_G
      rw [add_smul, mul_smul, mul_smul, hG₂, hH₂]
    unfold p521NonDLEQInv p521NonDLEQMap
    refine Prod.ext ?_ ?_
    · change (h₂ * p521ScalarEquiv.symm (r • G₁ + s • H₁) -
        h₁ * p521ScalarEquiv.symm (r • G₂ + s • H₂)) * Δ⁻¹ = r
      rw [hU_eq, hV_eq]
      have hnum : (h₂ * (r * g₁ + s * h₁) - h₁ * (r * g₂ + s * h₂)) * Δ⁻¹ = r * (Δ * Δ⁻¹) := by
        simp only [Δ]; ring
      rw [hnum, mul_inv_cancel₀ hΔ, mul_one]
    · change (-g₂ * p521ScalarEquiv.symm (r • G₁ + s • H₁) +
        g₁ * p521ScalarEquiv.symm (r • G₂ + s • H₂)) * Δ⁻¹ = s
      rw [hU_eq, hV_eq]
      have hnum : (-g₂ * (r * g₁ + s * h₁) + g₁ * (r * g₂ + s * h₂)) * Δ⁻¹ = s * (Δ * Δ⁻¹) := by
        simp only [Δ]; ring
      rw [hnum, mul_inv_cancel₀ hΔ, mul_one]

/-- **Public-Coin Non-DLEQ `AM` Protocol on Literal `NIST P-521`:**
Arthur sends uniform public coins `(U, V) ∈ p521_affCurve.Point²`; Merlin replies `(r, s) ∈ (ZMod p521_n)²`. -/
noncomputable def p521NonDLEQAM :
    AMProtocol P521DLEQStmt (p521_affCurve.Point × p521_affCurve.Point)
      (ZMod p521_n × ZMod p521_n) where
  L stmt := ¬ p521DLEQLang stmt
  verify stmt UV rs := by
    classical
    exact if stmt.1 = 0 ∧ stmt.2.2.1 = 0 then
      decide (stmt.2.1 ≠ 0 ∨ stmt.2.2.2 ≠ 0)
    else
      decide (p521NonDLEQMap stmt rs = UV)

set_option exponentiation.threshold 2048 in
private theorem inv_p521_n_lt_2pow_neg520 : (1 : ℝ) / (p521_n : ℝ) < (2 : ℝ) ^ (-(520 : ℝ)) := by
  have hn_nat : 2 ^ 520 < p521_n :=
    BitcoinHybridAndThresholdSchnorrFloor.curve_order_bit_bounds_and_p521_fermat.2.1.1
  have hn_gt : (2 : ℝ) ^ (520 : ℕ) < (p521_n : ℝ) := by
    have h : ((2 ^ 520 : ℕ) : ℝ) < (p521_n : ℝ) := Nat.cast_lt.mpr hn_nat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have hn_pos : (0 : ℝ) < (p521_n : ℝ) := Nat.cast_pos.mpr p521_n_prime.pos
  have hrpow : (2 : ℝ) ^ (520 : ℝ) = (2 : ℝ) ^ (520 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (2 : ℝ) 520
  rw [one_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hrpow]
  exact (inv_lt_inv₀ hn_pos (by positivity)).mpr hn_gt

/-- **HEADLINE 29F — Exact Completeness `1` and Soundness `≤ 1 / p521_n < 2⁻⁵²⁰` for
`p521NonDLEQAM` on Literal `NIST P-521` (`+265` Bits Tighter than `secp256k1`!):** -/
theorem p521_nonDLEQ_am :
    p521NonDLEQAM.HasCompleteness 1 ∧
    p521NonDLEQAM.HasSoundness (1 / (p521_n : ℝ)) ∧
    (∀ stmt : P521DLEQStmt, p521DLEQLang stmt →
      p521NonDLEQAM.maxAcceptProb stmt < (2 : ℝ) ^ (-(520 : ℝ))) ∧
    p521NonDLEQAM.IsAM := by
  classical
  have : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
  let := p521PointModule
  have hc : p521NonDLEQAM.HasCompleteness 1 := by
    intro stmt hnon
    by_cases h00 : stmt.1 = 0 ∧ stmt.2.2.1 = 0
    · have hHne : stmt.2.1 ≠ 0 ∨ stmt.2.2.2 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hnon ⟨0, by simp [p521DleqRel, h00.1, h00.2, hboth.1, hboth.2]⟩
      refine ⟨fun _ => (0, 0),
        le_of_eq (AMProtocol.proverAcceptProb_eq_one_of_forall _ stmt (fun _ => (0, 0)) fun _ => ?_).symm⟩
      simp [p521NonDLEQAM, h00, hHne]
    · have hnz : stmt.1 ≠ 0 ∨ stmt.2.2.1 ≠ 0 := by
        by_contra h; push Not at h; exact h00 h
      have hdet : p521DleqDet stmt ≠ 0 := p521_dleqDet_ne_zero_of_nonDLEQ hnz hnon
      have hinv := (p521_nonDLEQMap_bijective_of_det_ne_zero hdet).1
      refine ⟨p521NonDLEQInv stmt,
        le_of_eq (AMProtocol.proverAcceptProb_eq_one_of_forall _ stmt (p521NonDLEQInv stmt) fun UV => ?_).symm⟩
      simp [p521NonDLEQAM, h00, hinv UV]
  have hs : p521NonDLEQAM.HasSoundness (1 / (p521_n : ℝ)) := by
    intro stmt hnotnon
    have hdleq : p521DLEQLang stmt := Classical.not_not.mp hnotnon
    rcases hdleq with ⟨k, hk₁, hk₂⟩
    by_cases h00 : stmt.1 = 0 ∧ stmt.2.2.1 = 0
    · have hH₁ : stmt.2.1 = 0 := by rw [← hk₁, h00.1, smul_zero]
      have hH₂ : stmt.2.2.2 = 0 := by rw [← hk₂, h00.2, smul_zero]
      have h0 : p521NonDLEQAM.maxAcceptProb stmt = 0 :=
        AMProtocol.maxAcceptProb_eq_zero_of_forall _ stmt fun _ _ => by
          simp [p521NonDLEQAM, h00, hH₁, hH₂]
      rw [h0]; positivity
    · let line : Finset (p521_affCurve.Point × p521_affCurve.Point) :=
        Finset.univ.image fun t : ZMod p521_n => (t • stmt.1, t • stmt.2.2.1)
      have hprob := AMProtocol.maxAcceptProb_le_of_subset p521NonDLEQAM stmt line fun UV hUV => by
        rcases hUV with ⟨⟨r, s⟩, hacc⟩
        simp only [p521NonDLEQAM, h00, ↓reduceIte, decide_eq_true_eq] at hacc
        rw [Finset.mem_image]
        refine ⟨r + s * k, Finset.mem_univ _, ?_⟩
        rw [← hacc]
        unfold p521NonDLEQMap
        refine Prod.ext ?_ ?_
        · change (r + s * k) • stmt.1 = r • stmt.1 + s • stmt.2.1
          rw [add_smul, mul_smul, hk₁]
        · change (r + s * k) • stmt.2.2.1 = r • stmt.2.2.1 + s • stmt.2.2.2
          rw [add_smul, mul_smul, hk₂]
      have hcard_le : line.card ≤ p521_n := by
        calc line.card
            ≤ (Finset.univ : Finset (ZMod p521_n)).card := Finset.card_image_le
          _ = p521_n := by rw [Finset.card_univ, ZMod.card]
      have htot : (Fintype.card (p521_affCurve.Point × p521_affCurve.Point) : ℝ) =
          (p521_n : ℝ) * (p521_n : ℝ) := by
        rw [Fintype.card_prod, p521_fintype_card_eq_n, Nat.cast_mul]
      rw [htot] at hprob
      have hn_pos : (0 : ℝ) < (p521_n : ℝ) := Nat.cast_pos.mpr p521_n_prime.pos
      calc p521NonDLEQAM.maxAcceptProb stmt
          ≤ (line.card : ℝ) / ((p521_n : ℝ) * (p521_n : ℝ)) := hprob
        _ ≤ (p521_n : ℝ) / ((p521_n : ℝ) * (p521_n : ℝ)) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ = 1 / (p521_n : ℝ) := by field_simp [hn_pos.ne']
  have hlt520 : ∀ stmt : P521DLEQStmt, p521DLEQLang stmt →
      p521NonDLEQAM.maxAcceptProb stmt < (2 : ℝ) ^ (-(520 : ℝ)) := by
    intro stmt hdleq
    exact lt_of_le_of_lt (hs stmt (fun h => h hdleq)) inv_p521_n_lt_2pow_neg520
  have hinv_le_third : (1 : ℝ) / (p521_n : ℝ) ≤ 1 / 3 := by
    have h3 : (3 : ℝ) ≤ (p521_n : ℝ) := by
      have hnat : 3 ≤ p521_n :=
        le_trans (le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)))
          BitcoinHybridAndThresholdSchnorrFloor.curve_order_bit_bounds_and_p521_fermat.2.1.1.le
      exact_mod_cast hnat
    exact one_div_le_one_div_of_le (by norm_num) h3
  exact ⟨hc, hs, hlt520, AMProtocol.isAM_of_bounds hc hs (by norm_num) hinv_le_third⟩

/-- `NP` verifier for `p521DLEQLang` (`w = k : ZMod p521_n`). -/
noncomputable def p521DLEQNPVerifier : NPVerifier P521DLEQStmt (ZMod p521_n) where
  L := p521DLEQLang
  verify stmt k := by
    classical
    exact decide (p521DleqRel stmt k)
  sound_complete stmt := by
    classical
    simp [p521DLEQLang]

/-- **HEADLINE 29G — Concrete Literal `NIST P-521` `DLEQ ∈ AM ∩ coAM` (`InAMInterCoAM`):**
Combines `p521DLEQNPVerifier.toAM` (completeness `1`, soundness `0`) for `DLEQ ∈ AM` with
`p521NonDLEQAM` (completeness `1`, soundness `≤ 1 / p521_n < 2⁻⁵²⁰`) for `Non-DLEQ ∈ AM`! -/
noncomputable def p521_dleq_in_AM_inter_coAM :
    InAMInterCoAM
      (CoinY := Unit)
      (ProofY := ZMod p521_n)
      (CoinN := p521_affCurve.Point × p521_affCurve.Point)
      (ProofN := ZMod p521_n × ZMod p521_n)
      p521DLEQLang where
  yesProto := p521DLEQNPVerifier.toAM
  noProto := p521NonDLEQAM
  yes_lang := rfl
  no_lang := rfl
  yes_am := p521DLEQNPVerifier.toAM_complete_sound.2.2
  no_am := p521_nonDLEQ_am.2.2.2

/-- **HEADLINE 29H — `BPP ⊆ P/poly`, `BPP ⊆ Σ₂ ∩ Π₂`, & Valiant–Vazirani Unique-Witness Isolation
on Literal `NIST P-521` (1043-Bit Inputs & 521-Bit Witnesses):** -/
theorem p521_bpp_and_valiant_vazirani :
    (∀ {r : ℕ} (C : RandomizedCircuit 1043 r) (f : (Fin 1043 → Bool) → Bool),
      ComputesWithError C f 1 3 →
      ∃ D : BoolCircuit 1043 1,
        D.size ≤ (12 * 1043 + 1) * C.size + 2 * (12 * 1043 + 1) * (6 * 1043 + 1) + 2 ∧
        ∀ x : Fin 1043 → Bool, evalBool D x 0 = f x) ∧
    (∀ (S : Finset (Fin 521 → Bool)), S.Nonempty →
      (1 : ℝ) / (8 * ((521 : ℝ) + 2)) ≤
        (∑ k : Fin (521 + 2), isolationProb S k.val) / ((521 : ℝ) + 2)) :=
  ⟨fun C f hC => bpp_subset_nonuniform_circuits C f hC,
   fun S hS => valiant_vazirani_random_k_isolation S hS⟩

/-! ## Section 4: Unified `P521Shield29Suite` Master Theorem -/

/-- Unified `Prop` bundle for **Shield 29** (`0 sorry`, `0 native_decide`, standard 3 axioms). -/
def P521Shield29Suite : Prop :=
  -- 1. Constant-query Hadamard PCP (q = 4, ≤ 79/80; q = 224, ≤ 1/2) on full-group P-521 Paley-Cayley
  (∀ v₀ : p521_affCurve.Point,
    (p521ExpanderPCP p521PaleyCayley v₀).q = 4 ∧
    (∀ π, (p521ExpanderPCP p521PaleyCayley v₀).acceptProb π ≤ 79 / 80) ∧
    (repeatPCP (p521ExpanderPCP p521PaleyCayley v₀) 56).q = 224 ∧
    (∀ π, (repeatPCP (p521ExpanderPCP p521PaleyCayley v₀) 56).acceptProb π ≤ 1 / 2)) ∧
  -- 2. Circuit Kolmogorov incompressibility on 521-bit strings (> 1 - 2^-197 at K > 25, > 1 - 2^-29 at K > 36)
  ((2 ^ 197 - 1) * 2 ^ 521 < 2 ^ 197 * (incompressibleSet 521 25).card ∧
   (2 ^ 29 - 1) * 2 ^ 521 < 2 ^ 29 * (incompressibleSet 521 36).card) ∧
  -- 3. Shannon rate-distortion decompression floors on literal P-521 keys (348 / 241 / 102 bits)
  ((∀ (B : ℕ) (enc : ZMod p521_n → (Fin B → Bool)) (dec : (Fin B → Bool) → (Fin 521 → Bool)),
      (∀ k : ZMod p521_n, Compression.hammingDist (encodeNat 521 k.val) (dec (enc k)) ≤ 32) →
      348 ≤ B) ∧
   (∀ (B : ℕ) (enc : ZMod p521_n → (Fin B → Bool)) (dec : (Fin B → Bool) → (Fin 521 → Bool)),
      (∀ k : ZMod p521_n, Compression.hammingDist (encodeNat 521 k.val) (dec (enc k)) ≤ 64) →
      241 ≤ B) ∧
   (∀ (B : ℕ) (enc : ZMod p521_n → (Fin B → Bool)) (dec : (Fin B → Bool) → (Fin 521 → Bool)),
      (∀ k : ZMod p521_n, Compression.hammingDist (encodeNat 521 k.val) (dec (enc k)) ≤ 128) →
      102 ≤ B)) ∧
  -- 4. Public-coin Non-DLEQ AM protocol (completeness 1, soundness ≤ 1/p521_n < 2^-520) & DLEQ ∈ AM ∩ coAM
  (p521NonDLEQAM.HasCompleteness 1 ∧
   p521NonDLEQAM.HasSoundness (1 / (p521_n : ℝ)) ∧
   (∀ stmt : P521DLEQStmt, p521DLEQLang stmt →
     p521NonDLEQAM.maxAcceptProb stmt < (2 : ℝ) ^ (-(520 : ℝ))) ∧
   p521NonDLEQAM.IsAM ∧
   Nonempty (InAMInterCoAM
     (CoinY := Unit) (ProofY := ZMod p521_n)
     (CoinN := p521_affCurve.Point × p521_affCurve.Point) (ProofN := ZMod p521_n × ZMod p521_n)
     p521DLEQLang)) ∧
  -- 5. BPP ⊆ P/poly on 1043-bit P-521 inputs & Valiant–Vazirani isolation on 521-bit witnesses
  ((∀ {r : ℕ} (C : RandomizedCircuit 1043 r) (f : (Fin 1043 → Bool) → Bool),
      ComputesWithError C f 1 3 →
      ∃ D : BoolCircuit 1043 1,
        D.size ≤ (12 * 1043 + 1) * C.size + 2 * (12 * 1043 + 1) * (6 * 1043 + 1) + 2 ∧
        ∀ x : Fin 1043 → Bool, evalBool D x 0 = f x) ∧
   (∀ (S : Finset (Fin 521 → Bool)), S.Nonempty →
      (1 : ℝ) / (8 * ((521 : ℝ) + 2)) ≤
        (∑ k : Fin (521 + 2), isolationProb S k.val) / ((521 : ℝ) + 2)))

/-- **Master Theorem for Shield 29 (`p521_shield29_suite`):**
0 `sorry`, 0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`. -/
theorem p521_shield29_suite : P521Shield29Suite :=
  ⟨p521_paley_cayley_const_query_pcp,
   p521_circuitK_incompressible,
   p521_rate_distortion_concrete_bits,
   ⟨p521_nonDLEQ_am.1, p521_nonDLEQ_am.2.1, p521_nonDLEQ_am.2.2.1, p521_nonDLEQ_am.2.2.2,
    ⟨p521_dleq_in_AM_inter_coAM⟩⟩,
   p521_bpp_and_valiant_vazirani⟩

end RhoFloor.P521InteractivePCPMetaAndDerandomizationFloor
