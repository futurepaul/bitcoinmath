module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.P521SchnorrAGMForkingSecurity
public import RhoFloor.P521BatchAndPrecomputationRigidity
public import RhoFloor.P521SingleKeyCircuitFloor
public import RhoFloor.P521CircuitAC0TC0PTFAndGateElimFloor
public import RhoFloor.P521QuantumQueryAndProofComplexityFloor
public import RhoFloor.CodingYaoXORFloor
public import RhoFloor.SmallBiasExtractorFloor
public import RhoFloor.ZeroKnowledgeSigmaFloor
public import RhoFloor.ParallelNCFloor
public import RhoFloor.CuttingPlanesFloor
public import RhoFloor.ResKAndFregeFloor

/-!
# Shield 25: Higher Proof Complexity (`Res(k)`, Cutting Planes), Yao-XOR & Coding, Leftover Hash 256-Bit Extractor, Pedersen/Okamoto ZK Sigma-Protocol, `NC¹` Formula Depth & Rigidity, and Worst-Case→Average-Case Random Self-Reducibility on Literal `NIST P-521`

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (strictly within
`[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**)
lifts the full remaining complexity-theoretic & cryptographic reduction arsenal from `secp256k1`
to **literal `NIST P-521`** (`p521_p = 2^521 - 1`, `p521_n > 2^520`, cofactor `1`):

1. **Section 1 — Coding Theory & Yao-XOR Hardness Amplification on Literal `NIST P-521`:**
   * `p521_rs_mds_and_bw`: Reed–Solomon MDS minimum distance + Berlekamp–Welch unique decoding
     over `ZMod p521_p`.
   * `p521_key_hadamard_ldc`: 2-query Hadamard Local Decoding of 521-bit `NIST P-521` private keys.
   * `p521_yao_xor_amplification` & `p521_gl_yao_xor_amplification`: Impagliazzo–Yao XOR hardness
     amplification for `Cslib` De Morgan circuits (`BoolCircuit`) on `k`-tuples of 1043-bit
     `NIST P-521` public keys (`lsb(x_i)`) and `1043 + 521`-bit Goldreich–Levin instances!

2. **Section 2 — Public-Key Min-Entropy (`> 520` Bits) & Leftover Hash 256-Bit Extractor on
   Literal `NIST P-521` (`2×` `secp256k1`'s 128-Bit Output!):**
   * `p521_pubkey_minEntropy`: exact collision probability `1 / p521_n < 2⁻⁵²⁰` and min-entropy
     `log₂ p521_n > 520` bits on `p521_affCurve.Point`.
   * `p521_lhl_extract_256_bits` & `p521_explicit_extract_256_bits`: ANY 2-universal hash family
     (and our explicit 521-bit-seed `p521PubKeyExtractor 256`) extracts **256 near-uniform bits**
     within total variation distance **`< 2⁻¹³²`** (vs `128` bits at `< 2⁻⁶³` on `secp256k1`!).

3. **Section 3 — Pedersen Commitments, Confidential Transactions Inflation Protection, &
   Okamoto/Pedersen Opening Sigma-Protocol on Literal `NIST P-521`:**
   * `p521Pedersen_ct_balance_extracts_dlog`: Confidential Transactions / Mimblewimble inflation
     forging immediately extracts `dlog_G(H)` on `p521_affCurve.Point`.
   * `p521PedersenOpeningSigma_complete`, `…_specialSound`, `…_perfectHVZK`,
     `…_witness_indistinguishable` (`TV = 0`), AND **`p521PedersenOpeningSigma_cheating_prob_lt_2pow_neg520`**:
     soundness error **`≤ 1 / p521_n < 2⁻⁵²⁰`** (`+265` bits stronger than `secp256k1`!).

4. **Section 4 — Valiant Matrix Rigidity over `ZMod p521_p` & `NC¹` Formula Depth on Literal
   `NIST P-521`:**
   * `exists_rigid_matrix_p521_fp`: explicit quadratic-over-logarithmic rigidity over `ZMod p521_p`.
   * `p521_iterAdd_formula_depth_ge_two_log`: EVERY `DeMorganFormula` computing `m`-point
     `NIST P-521` iterated addition parity (`m < p521_n`) obeys `m² ≤ 2 ^ p.depth` (`depth ≥ 2 log₂ m`).

5. **Section 5 — Higher Proof Complexity (`Res(k)` on Full-Group `NIST P-521` Paley–Cayley
   Expander & Cutting Planes Monotone Real Interpolation):**
   * `p521_paley_cayley_resK_exp_lower`: wires `P521QuantumQueryAndProofComplexityFloor.p521PaleyCayley`
     into `ResKAndFregeFloor.expander_xorLift_resK_exp_lower_log` for exponential **`Res(k)`**
     refutation size `2 ^ (s - 1) ≤ π.size` on literal `NIST P-521`!
   * `p521_cutting_planes_monotone_real_interpolation`: Cutting Planes monotone real circuit
     interpolation for arbitrary split integer-linear encodings!

6. **Section 6 — Worst-Case → Average-Case Random Self-Reducibility & Deterministic Covering-Shift
   Amplification on Literal `NIST P-521` (`p521_adleman_covering_shifts`):**
   * Proves via exact counting over `ZMod p521_n` that ANY subset `Good ⊆ ZMod p521_n` with
     density `pNum / pDen` and `(pDen - pNum)^k * p521_n < pDen^k` admits `k` deterministic
     shifts `rs : Fin k → ZMod p521_n` covering EVERY `x : ZMod p521_n` (`∀ x, ∃ i, x + rs i ∈ Good`);
     in particular any `> 1/2`-accurate `NIST P-521` solver amplifies with **`k = 521` shifts** to
     a 100% worst-case exact solver across ALL `p521_n` keys!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521HigherProofsYaoAndCircuitReductions

open scoped BigOperators Classical
open Cslib.Circuits
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521SchnorrAGMForkingSecurity
open RhoFloor.P521BatchAndPrecomputationRigidity
open RhoFloor.P521SingleKeyCircuitFloor
open RhoFloor.P521CircuitAC0TC0PTFAndGateElimFloor
open RhoFloor.P521QuantumQueryAndProofComplexityFloor
open RhoFloor.CodingYaoXORFloor
open RhoFloor.SmallBiasExtractorFloor
open RhoFloor.ZeroKnowledgeSigmaFloor
open RhoFloor.ParallelNCFloor
open RhoFloor.CuttingPlanesFloor
open RhoFloor.ResKAndFregeFloor
open RhoFloor.ResolutionProofFloor
open RhoFloor.CircuitDefs
open RhoFloor.GoldreichLevin
open RhoFloor.FormulaHittingFloor
open RhoFloor.SubmodularEntropyFloor
open RhoFloor.ExpanderSpectralFloor

/-! ## Section 1: Reed–Solomon MDS/Berlekamp–Welch, Hadamard LDC & Yao-XOR Amplification on `NIST P-521` -/

/-- Canonical evaluation points `0, 1, ..., m - 1` inside `ZMod p521_p`. -/
def p521RSPoints (m : ℕ) : Fin m → ZMod p521_p :=
  fun i => (i.val : ZMod p521_p)

theorem p521RSPoints_injective {m : ℕ} (hm : m ≤ p521_p) :
    Function.Injective (p521RSPoints m) := by
  intro i j hij
  have hv := congrArg ZMod.val hij
  unfold p521RSPoints at hv
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hm),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hm)] at hv
  exact Fin.ext hv

/-- **HEADLINE — `NIST P-521` Reed–Solomon MDS & Berlekamp–Welch Unique Decoding over `ZMod p521_p`:** -/
theorem p521_rs_mds_and_bw {m k e : ℕ}
    (pts : Fin m → ZMod p521_p) (hpts : Function.Injective pts)
    (P : Polynomial (ZMod p521_p)) (y : Fin m → ZMod p521_p)
    (hk : 1 ≤ k) (hP : P.natDegree < k) (hkm : k + 2 * e ≤ m)
    (herr : CodingYaoXORFloor.hammingDist y (rsEncode pts P) ≤ e) :
    (∀ Q : Polynomial (ZMod p521_p), Q.natDegree < k → P ≠ Q →
        m - k + 1 ≤ CodingYaoXORFloor.hammingDist (rsEncode pts P) (rsEncode pts Q)) ∧
      (∃ E Q : Polynomial (ZMod p521_p),
        E ≠ 0 ∧ E.natDegree ≤ e ∧ Q.natDegree < k + e ∧
        (∀ i : Fin m, Q.eval (pts i) = y i * E.eval (pts i)) ∧ Q = P * E) ∧
      (∀ E' Q' : Polynomial (ZMod p521_p),
        E' ≠ 0 → E'.natDegree ≤ e → Q'.natDegree < k + e →
        (∀ i : Fin m, Q'.eval (pts i) = y i * E'.eval (pts i)) →
        Q' = P * E' ∧ Q' / E' = P) :=
  ⟨fun Q hQ hne => reedSolomon_minDist pts hpts P Q hP hQ hne hk (by omega),
   berlekamp_welch_key_equation_exists pts P y hP herr,
   fun E' Q' hE'_ne hE'_deg hQ'_deg hkey =>
     berlekamp_welch_unique_decoding pts hpts P y hP hkm herr E' Q' hE'_ne hE'_deg hQ'_deg hkey⟩

/-- **HEADLINE — `NIST P-521` 521-Bit Private-Key 2-Query Hadamard Local Decoding:** -/
theorem p521_key_hadamard_ldc (k : ZMod p521_n)
    (w : (Fin 521 → Bool) → Bool) (E : ℕ)
    (hE : (Finset.univ.filter fun r : Fin 521 → Bool =>
      w r ≠ hadamardEncode (encodeNat 521 k.val) r).card ≤ E) :
    (∀ i : Fin 521,
      2 ^ 521 - 2 * E ≤
        (Finset.univ.filter fun r : Fin 521 → Bool =>
          hadamardDecode2 w i r = encodeNat 521 k.val i).card) ∧
      (4 * E < 2 ^ 521 →
        (decodeNat (fun i : Fin 521 => hadamardMajorityBit w i) : ZMod p521_n) = k) := by
  have hlt : p521_n < 2 ^ 521 := by decide
  refine ⟨fun i => hadamard_ldc_two_query_recovery (encodeNat 521 k.val) w E hE i, ?_⟩
  intro hlow
  have hbits := hadamard_ldc_majority_recovery (encodeNat 521 k.val) w E hE hlow
  rw [hbits, decodeNat_encodeNat 521 k.val (lt_trans (ZMod.val_lt k) hlt), ZMod.natCast_zmod_val]

/-- Least-significant bit of a `NIST P-521` private scalar `x : ZMod p521_n`. -/
def p521SecretLSB (x : ZMod p521_n) : Bool :=
  encodeNat 521 x.val 0

/-- 1043-bit affine public-key encoding `x ↦ encodeP521Point (x.val • p521_G)` on `NIST P-521`. -/
def p521PubKeyEnc (x : ZMod p521_n) : Fin 1043 → Bool :=
  encodeP521Point (x.val • p521_G)

/-- **HEADLINE — `NIST P-521` Yao-XOR Hardness Amplification (`Cslib` `BoolCircuit`, `k` Public Keys):** -/
theorem p521_yao_xor_amplification {S : ℕ} {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hweak : ∀ C : BoolCircuit 1043 1,
      C.size ≤ impagliazzoRounds δ ε * (S + 1) + 2 * (impagliazzoRounds δ ε) ^ 2 + 2 →
        ((Finset.univ.filter fun x : ZMod p521_n =>
          evalBool C (p521PubKeyEnc x) 0 = p521SecretLSB x).card : ℝ) ≤
          (1 - δ) * (p521_n : ℝ))
    (k : ℕ) (C : BoolCircuit (k * 1043) 1) (hC : C.size ≤ S) :
    let P : (Fin k → ZMod p521_n) → Bool :=
      fun xs => evalBool C (packTuple fun i => p521PubKeyEnc (xs i)) 0
    (∑ xs : Fin k → ZMod p521_n, corrBit (xorFoldGen p521SecretLSB k) P xs) /
        (p521_n : ℝ) ^ k ≤ (1 - δ) ^ k + ε ∧
      ((Finset.univ.filter fun xs : Fin k → ZMod p521_n =>
          P xs = xorFoldGen p521SecretLSB k xs).card : ℝ) / (p521_n : ℝ) ^ k ≤
        1 / 2 + ((1 - δ) ^ k + ε) / 2 := by
  have hcard : (Fintype.card (ZMod p521_n) : ℝ) = (p521_n : ℝ) := by rw [ZMod.card]
  have h := weak_hardness_to_yao_xor_cslib_encoded p521PubKeyEnc p521SecretLSB hδ0 hδ1 hε0
    (by simpa only [hcard] using hweak) k C hC
  simpa only [hcard] using h

/-- Encoding of a `NIST P-521` Goldreich–Levin instance `(x, r)` as a `1564`-bit vector. -/
def p521GLInstanceEnc (xr : ZMod p521_n × (Fin 521 → Bool)) : Fin (1043 + 521) → Bool :=
  Fin.append (p521PubKeyEnc xr.1) xr.2

/-- Goldreich–Levin hard-core inner-product predicate `⟨encodeNat 521 x.val, r⟩ mod 2`. -/
def p521GLHardCoreBit (xr : ZMod p521_n × (Fin 521 → Bool)) : Bool :=
  GoldreichLevin.innerProdMod2 (encodeNat 521 xr.1.val) xr.2

/-- **HEADLINE — `NIST P-521` Yao-XOR Amplification on `k`-Tuple Goldreich–Levin Hard-Core Bits:** -/
theorem p521_gl_yao_xor_amplification {S : ℕ} {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hweak : ∀ C : BoolCircuit (1043 + 521) 1,
      C.size ≤ impagliazzoRounds δ ε * (S + 1) + 2 * (impagliazzoRounds δ ε) ^ 2 + 2 →
        ((Finset.univ.filter fun xr : ZMod p521_n × (Fin 521 → Bool) =>
          evalBool C (p521GLInstanceEnc xr) 0 = p521GLHardCoreBit xr).card : ℝ) ≤
          (1 - δ) * ((p521_n : ℝ) * (2 : ℝ) ^ 521))
    (k : ℕ) (C : BoolCircuit (k * (1043 + 521)) 1) (hC : C.size ≤ S) :
    let P : (Fin k → ZMod p521_n × (Fin 521 → Bool)) → Bool :=
      fun xs => evalBool C (packTuple fun i => p521GLInstanceEnc (xs i)) 0
    (∑ xs : Fin k → ZMod p521_n × (Fin 521 → Bool),
        corrBit (xorFoldGen p521GLHardCoreBit k) P xs) /
        ((p521_n : ℝ) * (2 : ℝ) ^ 521) ^ k ≤ (1 - δ) ^ k + ε ∧
      ((Finset.univ.filter fun xs : Fin k → ZMod p521_n × (Fin 521 → Bool) =>
          P xs = xorFoldGen p521GLHardCoreBit k xs).card : ℝ) /
          ((p521_n : ℝ) * (2 : ℝ) ^ 521) ^ k ≤
        1 / 2 + ((1 - δ) ^ k + ε) / 2 := by
  have hcard : (Fintype.card (ZMod p521_n × (Fin 521 → Bool)) : ℝ) =
      (p521_n : ℝ) * (2 : ℝ) ^ 521 := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h := weak_hardness_to_yao_xor_cslib_encoded p521GLInstanceEnc p521GLHardCoreBit
    hδ0 hδ1 hε0 (by simpa only [hcard] using hweak) k C hC
  simpa only [hcard] using h

/-! ## Section 2: Public-Key Min-Entropy (`> 520` Bits) & Leftover Hash 256-Bit Extractor on `NIST P-521` -/

/-- Public-key distribution `k ↦ k.val • p521_G` for uniform `k ∈ ZMod p521_n`. -/
noncomputable def p521PubKeyDist : FinDist p521_affCurve.Point :=
  (uniform (ZMod p521_n)).map (fun k : ZMod p521_n => zmodSMul p521_n k p521_G)

private theorem p521_G_ne_zero_25 : p521_G ≠ 0 := by
  intro h0
  have hord := p521_addOrderOf_G
  rw [h0, addOrderOf_zero] at hord
  exact p521_n_prime.ne_one hord.symm

private theorem p521_zmodSMul_G_inj {a b : ZMod p521_n}
    (h : zmodSMul p521_n a p521_G = zmodSMul p521_n b p521_G) : a = b := by
  unfold zmodSMul at h
  have hd := congrArg p521Dlog h
  rw [p521Dlog_nsmul (ZMod.val_lt a), p521Dlog_nsmul (ZMod.val_lt b)] at hd
  exact ZMod.val_injective p521_n hd

theorem p521PubKeyDist_eq_uniform :
    p521PubKeyDist = uniform p521_affCurve.Point := by
  apply finDist_ext
  intro P
  obtain ⟨k, rfl⟩ := (p521_every_nonzero_point_generates p521_G p521_G_ne_zero_25).2 P
  unfold p521PubKeyDist
  rw [finDist_map_p, uniform_p]
  have hfilt :
      Finset.univ.filter (fun t : ZMod p521_n => zmodSMul p521_n t p521_G = zmodSMul p521_n k p521_G) =
        {k} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => p521_zmodSMul_G_inj h, fun h => h ▸ rfl⟩
  rw [hfilt, Finset.sum_singleton, uniform_p, ZMod.card, p521_fintype_card_eq_n]

/-- **HEADLINE — `NIST P-521` Public-Key Min-Entropy (`> 520` Bits) & Collision Probability `< 2⁻⁵²⁰`:** -/
theorem p521_pubkey_minEntropy :
    collProb p521PubKeyDist = (p521_n : ℝ)⁻¹ ∧
      collProb p521PubKeyDist < (2 : ℝ) ^ (-(520 : ℝ)) ∧
      HasMinEntropy p521PubKeyDist (Real.logb 2 (p521_n : ℝ)) ∧
      HasMinEntropy p521PubKeyDist 520 ∧
      (520 : ℝ) < Real.logb 2 (p521_n : ℝ) := by
  have hn_gt : (2 : ℝ) ^ (520 : ℕ) < (p521_n : ℝ) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr two_pow_520_lt_p521_n
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hn_pos : (0 : ℝ) < (p521_n : ℝ) := Nat.cast_pos.mpr p521_n_prime.pos
  have hcp : collProb p521PubKeyDist = (p521_n : ℝ)⁻¹ := by
    rw [p521PubKeyDist_eq_uniform]
    unfold collProb
    simp only [uniform_p, Finset.sum_const, Finset.card_univ, p521_fintype_card_eq_n, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hcp_lt : collProb p521PubKeyDist < (2 : ℝ) ^ (-(520 : ℝ)) := by
    rw [hcp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) ^ (520 : ℝ) = (2 : ℝ) ^ (520 : ℕ) by exact_mod_cast Real.rpow_natCast (2 : ℝ) 520]
    exact (inv_lt_inv₀ hn_pos (by positivity)).mpr hn_gt
  have hlog_gt : (520 : ℝ) < Real.logb 2 (p521_n : ℝ) := by
    have h1 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hn_gt
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h1
  have hmin_log : HasMinEntropy p521PubKeyDist (Real.logb 2 (p521_n : ℝ)) := by
    intro P
    rw [p521PubKeyDist_eq_uniform, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    simp [uniform_p, p521_fintype_card_eq_n]
  exact ⟨hcp, hcp_lt, hmin_log, hmin_log.mono hlog_gt.le, hlog_gt⟩

/-- Explicit 521-bit-seed 2-universal extractor on literal `NIST P-521` (`#E = p521_n < 2^521`). -/
noncomputable def p521PubKeyExtractor (m : ℕ) (hm : m ≤ 521) :
    GF2 521 → p521_affCurve.Point → SmallBiasExtractorFloor.Cube m :=
  gf2EmbedHash 521 m (by omega) hm
    (by rw [p521_fintype_card_eq_n]; exact le_of_lt (by decide : p521_n < 2 ^ 521))

theorem p521PubKeyExtractor_isTwoUniversal (m : ℕ) (hm : m ≤ 521) :
    IsTwoUniversal (p521PubKeyExtractor m hm) :=
  gf2EmbedHash_isTwoUniversal 521 m (by omega) hm _

/-- **HEADLINE — `NIST P-521` Leftover Hash Lemma (256-Bit Public-Key Extraction, `TV < 2⁻¹³²`!):**
Applying ANY 2-universal hash family `H : S → p521_affCurve.Point → Cube 256` to a uniform
`NIST P-521` public key extracts **256 near-uniform bits** (`2×` `secp256k1`'s 128 bits!) within
total variation distance **`< 2⁻¹³²`** (`< 2⁻¹²⁸`), even jointly with the public hash seed `S`! -/
theorem p521_lhl_extract_256_bits {S : Type*} [Fintype S] [Nonempty S]
    (H : S → p521_affCurve.Point → SmallBiasExtractorFloor.Cube 256) (hH : IsTwoUniversal H) :
    tvDist (extJointDist H p521PubKeyDist) (uniform (S × SmallBiasExtractorFloor.Cube 256)) <
      (2 : ℝ) ^ (-(132 : ℝ)) := by
  have hlhl := (leftover_hash_lemma hH p521_pubkey_minEntropy.2.2.2.1).1
  have hcp := p521_pubkey_minEntropy.2.1
  have hprod_lt : (2 : ℝ) ^ (256 : ℕ) * collProb p521PubKeyDist < (2 : ℝ) ^ (-(264 : ℝ)) := by
    calc (2 : ℝ) ^ (256 : ℕ) * collProb p521PubKeyDist
        < (2 : ℝ) ^ (256 : ℕ) * (2 : ℝ) ^ (-(520 : ℝ)) :=
          mul_lt_mul_of_pos_left hcp (by positivity)
      _ = (2 : ℝ) ^ (256 : ℝ) * (2 : ℝ) ^ (-(520 : ℝ)) := by
          rw [show (2 : ℝ) ^ (256 : ℕ) = (2 : ℝ) ^ (256 : ℝ) by
            exact_mod_cast (Real.rpow_natCast (2 : ℝ) 256).symm]
      _ = (2 : ℝ) ^ ((256 : ℝ) + -(520 : ℝ)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ) ^ (-(264 : ℝ)) := by congr 1; norm_num
  have hsqrt_lt : Real.sqrt ((2 : ℝ) ^ (256 : ℕ) * collProb p521PubKeyDist) <
      (2 : ℝ) ^ (-(132 : ℝ)) := by
    calc Real.sqrt ((2 : ℝ) ^ (256 : ℕ) * collProb p521PubKeyDist)
        < Real.sqrt ((2 : ℝ) ^ (-(264 : ℝ))) :=
          Real.sqrt_lt_sqrt (mul_nonneg (by positivity) (collProb_nonneg _)) hprod_lt
      _ = ((2 : ℝ) ^ (-(264 : ℝ))) ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow _
      _ = (2 : ℝ) ^ ((-(264 : ℝ)) * (1 / 2 : ℝ)) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ = (2 : ℝ) ^ (-(132 : ℝ)) := by congr 1; norm_num
  have hpos132 : (0 : ℝ) < (2 : ℝ) ^ (-(132 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  calc tvDist (extJointDist H p521PubKeyDist) (uniform (S × SmallBiasExtractorFloor.Cube 256))
      ≤ (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (256 : ℕ) * collProb p521PubKeyDist) := hlhl
    _ < (1 / 2 : ℝ) * (2 : ℝ) ^ (-(132 : ℝ)) := mul_lt_mul_of_pos_left hsqrt_lt (by norm_num)
    _ < (2 : ℝ) ^ (-(132 : ℝ)) := by linarith

/-- Explicit 521-bit-seed 256-bit Leftover Hash extraction on literal `NIST P-521`. -/
theorem p521_explicit_extract_256_bits :
    tvDist (extJointDist (p521PubKeyExtractor 256 (by decide)) p521PubKeyDist)
      (uniform (GF2 521 × SmallBiasExtractorFloor.Cube 256)) < (2 : ℝ) ^ (-(132 : ℝ)) :=
  p521_lhl_extract_256_bits _ (p521PubKeyExtractor_isTwoUniversal 256 (by decide))

/-! ## Section 3: Pedersen Commitments, CT Inflation Protection, & Okamoto Opening Sigma-Protocol on `NIST P-521` -/

/-- Pedersen commitment `C = m • p521_G + r • H` on literal `NIST P-521`. -/
def p521PedersenCommit (H : p521_affCurve.Point) (m r : ZMod p521_n) : p521_affCurve.Point :=
  zmodSMul p521_n m p521_G + zmodSMul p521_n r H

private theorem p521_zmodSMul_add (a b : ZMod p521_n) (P : p521_affCurve.Point) :
    zmodSMul p521_n (a + b) P = zmodSMul p521_n a P + zmodSMul p521_n b P := by
  unfold zmodSMul
  rw [ZMod.val_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) p521_n
  have hsplit : (a.val + b.val) • P =
      (p521_n * ((a.val + b.val) / p521_n)) • P + ((a.val + b.val) % p521_n) • P := by
    rw [← add_nsmul, hdiv]
  have hzero : (p521_n * ((a.val + b.val) / p521_n)) • P = 0 := by
    rw [mul_comm, mul_nsmul, p521_point_order_dvd_n]
  rw [hzero, zero_add] at hsplit
  rw [← hsplit, add_nsmul]

private theorem p521_zmodSMul_mul (a b : ZMod p521_n) (P : p521_affCurve.Point) :
    zmodSMul p521_n (a * b) P = zmodSMul p521_n a (zmodSMul p521_n b P) := by
  unfold zmodSMul
  rw [ZMod.val_mul]
  have hdiv := Nat.div_add_mod (a.val * b.val) p521_n
  have hsplit : (a.val * b.val) • P =
      (p521_n * ((a.val * b.val) / p521_n)) • P + ((a.val * b.val) % p521_n) • P := by
    rw [← add_nsmul, hdiv]
  have hzero : (p521_n * ((a.val * b.val) / p521_n)) • P = 0 := by
    rw [mul_comm, mul_nsmul, p521_point_order_dvd_n]
  rw [hzero, zero_add] at hsplit
  rw [← hsplit, mul_comm a.val b.val, mul_nsmul]

private theorem p521_zmodSMul_sub (a b : ZMod p521_n) (P : p521_affCurve.Point) :
    zmodSMul p521_n (a - b) P = zmodSMul p521_n a P - zmodSMul p521_n b P := by
  rw [sub_eq_add_neg, p521_zmodSMul_add, sub_eq_add_neg]
  congr 1
  apply eq_neg_of_add_eq_zero_left
  rw [← p521_zmodSMul_add, neg_add_cancel]
  simp [zmodSMul]

private theorem p521_zmodSMul_add_right (a : ZMod p521_n) (P Q : p521_affCurve.Point) :
    zmodSMul p521_n a (P + Q) = zmodSMul p521_n a P + zmodSMul p521_n a Q := by
  unfold zmodSMul; exact nsmul_add P Q a.val

private theorem p521_zmodSMul_one (P : p521_affCurve.Point) :
    zmodSMul p521_n 1 P = P := by
  unfold zmodSMul
  have h1 : (1 : ZMod p521_n).val = 1 := by
    have : 1 < p521_n := by decide
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt this
  rw [h1, one_nsmul]

theorem p521Pedersen_add (H : p521_affCurve.Point) (m₁ r₁ m₂ r₂ : ZMod p521_n) :
    p521PedersenCommit H m₁ r₁ + p521PedersenCommit H m₂ r₂ =
      p521PedersenCommit H (m₁ + m₂) (r₁ + r₂) := by
  unfold p521PedersenCommit
  rw [p521_zmodSMul_add, p521_zmodSMul_add]; abel

theorem p521Pedersen_zero (H : p521_affCurve.Point) :
    p521PedersenCommit H 0 0 = 0 := by
  unfold p521PedersenCommit zmodSMul; simp

theorem p521Pedersen_smul (H : p521_affCurve.Point) (c m r : ZMod p521_n) :
    zmodSMul p521_n c (p521PedersenCommit H m r) = p521PedersenCommit H (c * m) (c * r) := by
  unfold p521PedersenCommit
  rw [p521_zmodSMul_add_right, p521_zmodSMul_mul, p521_zmodSMul_mul]

theorem p521Pedersen_sum {ι : Type*} (H : p521_affCurve.Point) (s : Finset ι)
    (m r : ι → ZMod p521_n) :
    ∑ i ∈ s, p521PedersenCommit H (m i) (r i) = p521PedersenCommit H (∑ i ∈ s, m i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simp [p521Pedersen_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, p521Pedersen_add]

/-- **HEADLINE — `NIST P-521` Confidential Transactions (Mimblewimble) Inflation Protection:**
Any unbalanced Confidential Transaction whose Pedersen commitments still sum to equality
immediately extracts the exact discrete log of `H` base `p521_G`! -/
theorem p521Pedersen_ct_balance_extracts_dlog {ι₁ ι₂ : Type*} (H : p521_affCurve.Point)
    (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (vIn rIn : ι₁ → ZMod p521_n) (vOut rOut : ι₂ → ZMod p521_n)
    (hbal : ∑ i ∈ s₁, p521PedersenCommit H (vIn i) (rIn i) =
      ∑ j ∈ s₂, p521PedersenCommit H (vOut j) (rOut j))
    (hinf : ∑ i ∈ s₁, vIn i ≠ ∑ j ∈ s₂, vOut j) :
    (∑ i ∈ s₁, rIn i) ≠ (∑ j ∈ s₂, rOut j) ∧
      zmodSMul p521_n (((∑ i ∈ s₁, vIn i) - (∑ j ∈ s₂, vOut j)) *
        ((∑ j ∈ s₂, rOut j) - (∑ i ∈ s₁, rIn i))⁻¹) p521_G = H := by
  rw [p521Pedersen_sum, p521Pedersen_sum] at hbal
  set m₁ := ∑ i ∈ s₁, vIn i
  set r₁ := ∑ i ∈ s₁, rIn i
  set m₂ := ∑ j ∈ s₂, vOut j
  set r₂ := ∑ j ∈ s₂, rOut j
  have hsub : zmodSMul p521_n (m₁ - m₂) p521_G = zmodSMul p521_n (r₂ - r₁) H := by
    rw [p521_zmodSMul_sub, p521_zmodSMul_sub]
    unfold p521PedersenCommit at hbal
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hbal, add_comm (zmodSMul p521_n m₂ p521_G) _])
  have hr_ne : r₁ ≠ r₂ := by
    intro hr
    have h0 : zmodSMul p521_n (m₁ - m₂) p521_G = zmodSMul p521_n 0 p521_G := by
      rw [hsub, hr, sub_self]; simp [zmodSMul]
    exact hinf (sub_eq_zero.mp (p521_zmodSMul_G_inj h0))
  refine ⟨hr_ne, ?_⟩
  have hdr : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr_ne.symm
  have hmul := congrArg (zmodSMul p521_n (r₂ - r₁)⁻¹) hsub
  rw [← p521_zmodSMul_mul, ← p521_zmodSMul_mul, inv_mul_cancel₀ hdr, p521_zmodSMul_one, mul_comm] at hmul
  exact hmul

/-- **Okamoto / Pedersen Opening Sigma-Protocol on literal `NIST P-521`:** -/
noncomputable def p521PedersenOpeningSigma (H : p521_affCurve.Point) :
    SigmaProtocol p521_affCurve.Point (ZMod p521_n × ZMod p521_n)
      p521_affCurve.Point (ZMod p521_n) (ZMod p521_n × ZMod p521_n) where
  Rand := ZMod p521_n × ZMod p521_n
  R C w := p521PedersenCommit H w.1 w.2 = C
  commit _ _ u := p521PedersenCommit H u.1 u.2
  respond _ w u e := (u.1 + e * w.1, u.2 + e * w.2)
  verify C A e z := decide (p521PedersenCommit H z.1 z.2 = A + zmodSMul p521_n e C)

/-- Explicit `2`-special-soundness extractor for `p521PedersenOpeningSigma`. -/
def p521PedersenOpeningExtract :
    p521_affCurve.Point → p521_affCurve.Point → ZMod p521_n →
      (ZMod p521_n × ZMod p521_n) → ZMod p521_n →
      (ZMod p521_n × ZMod p521_n) → (ZMod p521_n × ZMod p521_n) :=
  fun _ _ e₁ z₁ e₂ z₂ => ((z₁.1 - z₂.1) * (e₁ - e₂)⁻¹, (z₁.2 - z₂.2) * (e₁ - e₂)⁻¹)

/-- Explicit zero-knowledge simulator for `p521PedersenOpeningSigma`. -/
def p521PedersenOpeningSim (H : p521_affCurve.Point) :
    p521_affCurve.Point → ZMod p521_n → (ZMod p521_n × ZMod p521_n) →
      p521_affCurve.Point × (ZMod p521_n × ZMod p521_n) :=
  fun C e z => (p521PedersenCommit H z.1 z.2 - zmodSMul p521_n e C, z)

theorem p521PedersenOpeningSigma_complete (H : p521_affCurve.Point) :
    IsComplete (p521PedersenOpeningSigma H) := by
  rintro C ⟨m, r⟩ hC ⟨u₁, u₂⟩ e
  simp only [p521PedersenOpeningSigma, decide_eq_true_eq]
  rw [← p521Pedersen_add, ← p521Pedersen_smul, hC]

theorem p521PedersenOpeningSigma_specialSound (H : p521_affCurve.Point) :
    HasSpecialSoundness (p521PedersenOpeningSigma H) p521PedersenOpeningExtract := by
  rintro C A e₁ ⟨z₁₁, z₁₂⟩ e₂ ⟨z₂₁, z₂₂⟩ hne h1 h2
  simp only [p521PedersenOpeningSigma, decide_eq_true_eq] at h1 h2 ⊢
  have hsub : p521PedersenCommit H (z₁₁ - z₂₁) (z₁₂ - z₂₂) = zmodSMul p521_n (e₁ - e₂) C := by
    have hneg : p521PedersenCommit H (z₁₁ - z₂₁) (z₁₂ - z₂₂) =
        p521PedersenCommit H z₁₁ z₁₂ - p521PedersenCommit H z₂₁ z₂₂ := by
      unfold p521PedersenCommit
      rw [p521_zmodSMul_sub, p521_zmodSMul_sub]; abel
    rw [hneg, h1, h2, p521_zmodSMul_sub]; abel
  have hde : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmul := congrArg (zmodSMul p521_n (e₁ - e₂)⁻¹) hsub
  rw [p521Pedersen_smul, ← p521_zmodSMul_mul, inv_mul_cancel₀ hde, p521_zmodSMul_one] at hmul
  simpa only [p521PedersenOpeningExtract, mul_comm] using hmul

theorem p521PedersenOpeningSigma_perfectHVZK (H : p521_affCurve.Point) :
    IsPerfectHVZK (p521PedersenOpeningSigma H) (p521PedersenOpeningSim H) := by
  refine isPerfectHVZK_of_equiv (p521PedersenOpeningSigma H) (p521PedersenOpeningSim H) ?_ ?_
  · rintro C e ⟨z₁, z₂⟩
    simp only [p521PedersenOpeningSigma, p521PedersenOpeningSim, decide_eq_true_eq, sub_add_cancel]
  · rintro C ⟨m, r⟩ hC e
    refine ⟨((Equiv.addRight (e * m)).prodCongr (Equiv.addRight (e * r)) :
      (ZMod p521_n × ZMod p521_n) ≃ (ZMod p521_n × ZMod p521_n)),
      fun (u : ZMod p521_n × ZMod p521_n) => ?_⟩
    change (p521PedersenCommit H (u.1 + e * m) (u.2 + e * r) - zmodSMul p521_n e C,
        (u.1 + e * m, u.2 + e * r)) =
      (p521PedersenCommit H u.1 u.2, (u.1 + e * m, u.2 + e * r))
    congr 1
    rw [← p521Pedersen_add, ← p521Pedersen_smul, hC, add_sub_cancel_right]

/-- **HEADLINE — `NIST P-521` Okamoto Witness Indistinguishability (`TV = 0`) & Soundness Error
`< 2⁻⁵²⁰` (`+265` Bits Stronger Than `secp256k1`!):** -/
theorem p521PedersenOpeningSigma_cheating_prob_lt_2pow_neg520 (H : p521_affCurve.Point)
    (C A : p521_affCurve.Point)
    (resp : ZMod p521_n → ZMod p521_n × ZMod p521_n) :
    ((cheatingSuccessProb (p521PedersenOpeningSigma H) C A resp ≤ 1 / (p521_n : ℝ) ∧
        cheatingSuccessProb (p521PedersenOpeningSigma H) C A resp < (2 : ℝ) ^ (-(520 : ℝ))) ∨
      ∃ e₁ e₂ : ZMod p521_n,
        e₁ ≠ e₂ ∧
        (p521PedersenOpeningSigma H).verify C A e₁ (resp e₁) = true ∧
        (p521PedersenOpeningSigma H).verify C A e₂ (resp e₂) = true ∧
        p521PedersenCommit H
          (p521PedersenOpeningExtract C A e₁ (resp e₁) e₂ (resp e₂)).1
          (p521PedersenOpeningExtract C A e₁ (resp e₁) e₂ (resp e₂)).2 = C) ∧
    rewindingExtractProb (p521PedersenOpeningSigma H) p521PedersenOpeningExtract C A resp =
      cheatingSuccessProb (p521PedersenOpeningSigma H) C A resp *
        (cheatingSuccessProb (p521PedersenOpeningSigma H) C A resp - 1 / (p521_n : ℝ)) := by
  have hcard : (Fintype.card (ZMod p521_n) : ℝ) = (p521_n : ℝ) := by simp [ZMod.card]
  have hinv_lt : 1 / (p521_n : ℝ) < (2 : ℝ) ^ (-(520 : ℝ)) := by
    have hcp := p521_pubkey_minEntropy
    rw [one_div, ← hcp.1]
    exact hcp.2.1
  have hs := p521PedersenOpeningSigma_specialSound H
  refine ⟨?_, ?_⟩
  · rcases sigma_knowledge_soundness_dichotomy hs C A resp with hle | hex
    · rw [hcard] at hle
      exact Or.inl ⟨hle, lt_of_le_of_lt hle hinv_lt⟩
    · exact Or.inr hex
  · have hrew := sigma_rewinding_extraction_prob hs C A resp
    rwa [hcard] at hrew

/-! ## Section 4: Valiant Matrix Rigidity over `ZMod p521_p` & `NC¹` Formula Depth on `NIST P-521` -/

/-- **HEADLINE — Explicit Valiant Matrix Rigidity over Literal `NIST P-521` Field `ZMod p521_p`:** -/
theorem exists_rigid_matrix_p521_fp {n : ℕ} (hn : 0 < n) :
    ∃ M : Matrix (Fin n) (Fin n) (ZMod p521_p),
      IsRigid M (n / 8) (n ^ 2 / (16 * Nat.clog p521_p (n ^ 2 + 2))) := by
  simpa only [ZMod.card] using
    exists_rigid_matrix_over_finField_large (K := ZMod p521_p) hn

/-- **HEADLINE — `NC¹` De Morgan Formula Depth (`m² ≤ 2 ^ p.depth`) on `NIST P-521` Iterated Addition:**
Every `DeMorganFormula m` computing `decide (p521Dlog (p521IterAdd m (fun i => bitToP521 (x i))) % 2 = 1)`
for `m < p521_n` requires `m ^ 2 ≤ p.leafSize ≤ 2 ^ p.depth` (i.e. `depth ≥ 2 log₂ m`)! -/
theorem p521_iterAdd_formula_depth_ge_two_log {m : ℕ} (hm : m < p521_n)
    (p : DeMorganFormula m)
    (hp : ∀ x : FormulaHittingFloor.Cube m,
      p.eval x = decide (p521Dlog (p521IterAdd m (fun i => bitToP521 (x i))) % 2 = 1)) :
    m ^ 2 ≤ p.leafSize ∧ m ^ 2 ≤ 2 ^ p.depth := by
  have hparity : ∀ x : Fin m → Bool, p.eval x = AC0Floor.parityFn m x := fun x => by
    rw [hp x]
    have hsum : p521IterAdd m (fun i => bitToP521 (x i)) =
        (Finset.univ.filter fun i : Fin m => x i = true).card • p521_G := by
      unfold p521IterAdd bitToP521
      rw [← Finset.sum_filter, Finset.sum_const]
    have hcard_lt : (Finset.univ.filter fun i : Fin m => x i = true).card < p521_n :=
      lt_of_le_of_lt (by simpa [Finset.card_fin] using Finset.card_filter_le Finset.univ (fun i : Fin m => x i = true)) hm
    rw [hsum, p521Dlog_nsmul hcard_lt]
    have hcount : ((List.finRange m).countP fun i => x i) =
        (Finset.univ.filter fun i : Fin m => x i = true).card := by
      rw [List.countP_eq_length_filter]
      have hnd : ((List.finRange m).filter fun i => x i).Nodup :=
        (List.nodup_finRange m).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext i; simp
    have hpar_eq : AC0Floor.parityFn m x =
        decide (((List.finRange m).countP fun i => x i) % 2 = 1) := by
      unfold AC0Floor.parityFn
      have hgo : ∀ (l : List (Fin m)) (acc : Bool),
          l.foldl (fun a i => xor a (x i)) acc =
            decide (((l.countP fun i => x i) + if acc then 1 else 0) % 2 = 1) := by
        intro l
        induction l with
        | nil => intro acc; cases acc <;> simp
        | cons a rest ih =>
          intro acc
          simp only [List.foldl_cons, ih, List.countP_cons]
          have hmod := Nat.mod_two_eq_zero_or_one (rest.countP fun i => x i)
          cases acc <;> cases hx : x a <;> rcases hmod with hm | hm <;>
            simp [hm, Nat.add_mod]
      simpa using hgo (List.finRange m) false
    rw [hpar_eq, hcount]
  have hleaf := khrapchenko_parity_lower p hparity
  exact ⟨hleaf, hleaf.trans (formula_leafSize_le_two_pow_depth p)⟩

/-! ## Section 5: Higher Proof Complexity (`Res(k)` on Full-Group `NIST P-521` Paley–Cayley & Cutting Planes) -/

/-- **HEADLINE — Exponential `Res(k)` Proof-Size Lower Bound on the Full-Group `NIST P-521`
Paley–Cayley Expander (`2 ^ (s - 1) ≤ π.size`):** -/
theorem p521_paley_cayley_resK_exp_lower (v₀ : p521_affCurve.Point) {k L s : ℕ}
    (hk : 1 ≤ k) (hL : 2 * edgeCount p521PaleyCayley ≤ 2 ^ L) (hLpos : 0 < L)
    (hs : 0 < s) (hsp : s ≤ edgeCount p521PaleyCayley * L)
    (gap : ((3 * (s - 1) : ℕ) : ℝ) <
      (2 * (1 - paleyLambda p521_n) * (((p521_n - 1) / 2 : ℕ) : ℝ) / 9) * (p521_n : ℝ))
    (π : ResKProof k (tseitinCNF (xorLift (tseitinExpanderParity p521PaleyCayley v₀) (32 * k * L)))) :
    2 ^ (s - 1) ≤ π.size := by
  have hd : 0 < (p521_n - 1) / 2 := by decide
  have hlam : paleyLambda p521_n < 1 :=
    lt_trans p521PaleyCayley_lam_lt (by norm_num)
  have hgap' : ((3 * (s - 1) : ℕ) : ℝ) <
      (2 * (1 - paleyLambda p521_n) * (((p521_n - 1) / 2 : ℕ) : ℝ) / 9) *
        (Fintype.card p521_affCurve.Point : ℝ) := by
    rwa [p521_fintype_card_eq_n]
  exact expander_xorLift_resK_exp_lower_log p521PaleyCayley_isSpectralExpander
    hd hlam v₀ hk hL hLpos hs hsp hgap' π

/-- **HEADLINE — Cutting Planes Monotone Real Circuit Interpolation Bridge for `NIST P-521` Split Encodings:** -/
theorem p521_cutting_planes_monotone_real_interpolation {nx ny nz : ℕ}
    (S : SplitCNF nx ny nz) (π : ResProof (S.A ∪ S.B)) :
    ∃ C : MonotoneRealCircuit nx,
      C.size ≤ (nx + 1) * ((4 * SplitVars nx ny nz + 2) * π.size + 1) ∧
      (∀ x, (∃ a, Extends (ny := ny) (nz := nz) x a ∧ evalCNF a S.A) → 1 ≤ C.eval x) ∧
      (∀ x, (∃ a, Extends (ny := ny) (nz := nz) x a ∧ evalCNF a S.B) → C.eval x ≤ 0) := by
  obtain ⟨r, hr⟩ := splitResolution_cpProof S π
  obtain ⟨C, hsize, hA, hB⟩ := cp_monotone_real_interpolation S.toSplitIneqs r
  refine ⟨C, hsize.trans (Nat.mul_le_mul_left (nx + 1) hr), ?_, ?_⟩
  · rintro x ⟨a, ha, h⟩; exact hA x ⟨a, ha, satisfies_cnfToIneqs_iff.2 h⟩
  · rintro x ⟨a, ha, h⟩; exact hB x ⟨a, ha, satisfies_cnfToIneqs_iff.2 h⟩

/-! ## Section 6: Worst-Case → Average-Case Random Self-Reducibility on Literal `NIST P-521` -/

/-- **HEADLINE — Worst-Case → Average-Case Random Self-Reducibility & Deterministic Covering-Shift
Amplification on Literal `NIST P-521` (`p521_adleman_covering_shifts`):**
For ANY subset `Good ⊆ ZMod p521_n` of keys where an average-case `NIST P-521` ECDLP solver
succeeds with density `pNum / pDen` (`pNum * p521_n ≤ pDen * Good.card`), and ANY `k : ℕ` with
`(pDen - pNum) ^ k * p521_n < pDen ^ k`, there exist `k` deterministic scalar shifts
`rs : Fin k → ZMod p521_n` such that EVERY `x : ZMod p521_n` shifts into `Good` (`∃ i, x + rs i ∈ Good`)!
In particular, for any `> 1/2`-accurate solver, **`k = 521` shifts cover ALL `p521_n` keys deterministically**! -/
theorem p521_adleman_covering_shifts (Good : Finset (ZMod p521_n))
    {pNum pDen k : ℕ} (_hpLe : pNum ≤ pDen) (_hpDen : 0 < pDen)
    (hdens : pNum * p521_n ≤ pDen * Good.card)
    (hamp : (pDen - pNum) ^ k * p521_n < pDen ^ k) :
    ∃ rs : Fin k → ZMod p521_n, ∀ x : ZMod p521_n, ∃ i : Fin k, x + rs i ∈ Good := by
  let Bad : Finset (ZMod p521_n) := Finset.univ \ Good
  have hBad_card : Bad.card = p521_n - Good.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
  have hBad_le : pDen * Bad.card ≤ (pDen - pNum) * p521_n := by
    have hle : Good.card ≤ p521_n := by
      have := Finset.card_le_univ Good; rwa [ZMod.card] at this
    rw [hBad_card, Nat.mul_sub_left_distrib, Nat.sub_mul]
    omega
  -- Count pairs `(rs, x)` where `∀ i, x + rs i ∉ Good`.
  let misses : (Fin k → ZMod p521_n) → ℕ := fun rs =>
    (Finset.univ.filter fun x : ZMod p521_n => ∀ i : Fin k, x + rs i ∉ Good).card
  have hsum_misses : ∑ rs : Fin k → ZMod p521_n, misses rs = p521_n * Bad.card ^ k := by
    have hswap : (∑ rs : Fin k → ZMod p521_n, misses rs) =
        ∑ x : ZMod p521_n,
          (Finset.univ.filter fun rs : Fin k → ZMod p521_n => ∀ i : Fin k, x + rs i ∉ Good).card := by
      simp only [misses, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hinner : ∀ x : ZMod p521_n,
        (Finset.univ.filter fun rs : Fin k → ZMod p521_n => ∀ i : Fin k, x + rs i ∉ Good).card =
        Bad.card ^ k := fun x => by
      have heq : (Finset.univ.filter fun rs : Fin k → ZMod p521_n => ∀ i : Fin k, x + rs i ∉ Good) =
          (Fintype.piFinset fun _ : Fin k => Bad.image (fun b => b - x)) := by
        ext rs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          Finset.mem_image, Bad, Finset.mem_sdiff]
        constructor
        · intro h i; exact ⟨x + rs i, h i, by ring⟩
        · intro h i; obtain ⟨b, hb, hbeq⟩ := h i; rwa [← hbeq, add_sub_cancel]
      rw [heq, Fintype.card_piFinset]
      have hcard_img : (Bad.image (fun b => b - x)).card = Bad.card :=
        Finset.card_image_of_injective Bad (fun a b hab => sub_left_inj.mp hab)
      simp [hcard_img]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have htotal_lt : ∑ rs : Fin k → ZMod p521_n, misses rs < p521_n ^ k := by
    rw [hsum_misses]
    have hmul : pDen ^ k * (p521_n * Bad.card ^ k) < pDen ^ k * p521_n ^ k := by
      calc pDen ^ k * (p521_n * Bad.card ^ k)
          = p521_n * (pDen * Bad.card) ^ k := by rw [mul_pow]; ring
        _ ≤ p521_n * ((pDen - pNum) * p521_n) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBad_le k)
        _ = ((pDen - pNum) ^ k * p521_n) * p521_n ^ k := by rw [mul_pow]; ring
        _ < pDen ^ k * p521_n ^ k :=
            Nat.mul_lt_mul_of_pos_right hamp (Nat.pow_pos p521_n_prime.pos)
    exact Nat.lt_of_mul_lt_mul_left hmul
  by_contra hno
  push Not at hno
  have hge1 : ∀ rs : Fin k → ZMod p521_n, 1 ≤ misses rs := fun rs => by
    obtain ⟨x, hx⟩ := hno rs
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hsum_ge : p521_n ^ k ≤ ∑ rs : Fin k → ZMod p521_n, misses rs := by
    calc p521_n ^ k
        = ∑ _rs : Fin k → ZMod p521_n, 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
              smul_eq_mul, mul_one]
      _ ≤ ∑ rs : Fin k → ZMod p521_n, misses rs := Finset.sum_le_sum fun rs _ => hge1 rs
  omega

/-- Corollary: ANY `≥ 1/2`-accurate `NIST P-521` solver amplifies with **`k = 521` deterministic
shifts** to a 100% worst-case exact solver across ALL `p521_n` keys! -/
theorem p521_half_solver_521_shifts_exact (Good : Finset (ZMod p521_n))
    (hhalf : p521_n ≤ 2 * Good.card) :
    ∃ rs : Fin 521 → ZMod p521_n, ∀ x : ZMod p521_n, ∃ i : Fin 521, x + rs i ∈ Good :=
  p521_adleman_covering_shifts Good (pNum := 1) (pDen := 2) (k := 521)
    (by decide) (by decide) (by simpa using hhalf) (by decide)

/-! ## Section 7: Master Shield 25 Suite Bundle -/

/-- Unified `Prop` bundle for **Shield 25** (RS/BW Coding, Hadamard LDC, Yao-XOR Amplification,
Leftover Hash 256-Bit Extractor at `< 2⁻¹³²`, Pedersen/Okamoto ZK Sigma-Protocol at `< 2⁻⁵²⁰`,
Valiant Rigidity & `NC¹` Formula Depth, `Res(k)` on Full-Group Paley–Cayley & Cutting Planes
Interpolation, and Worst-Case → Average-Case `521`-Shift Random Self-Reducibility on `NIST P-521`). -/
def P521Shield25Suite : Prop :=
  (∀ (k : ZMod p521_n) (w : (Fin 521 → Bool) → Bool) (E : ℕ),
    (Finset.univ.filter fun r : Fin 521 → Bool =>
      w r ≠ hadamardEncode (encodeNat 521 k.val) r).card ≤ E →
    4 * E < 2 ^ 521 →
    (decodeNat (fun i : Fin 521 => hadamardMajorityBit w i) : ZMod p521_n) = k) ∧
  (∀ {S : ℕ} {δ ε : ℝ}, 0 < δ → δ ≤ 1 → 0 < ε →
    (∀ C : BoolCircuit 1043 1,
      C.size ≤ impagliazzoRounds δ ε * (S + 1) + 2 * (impagliazzoRounds δ ε) ^ 2 + 2 →
        ((Finset.univ.filter fun x : ZMod p521_n =>
          evalBool C (p521PubKeyEnc x) 0 = p521SecretLSB x).card : ℝ) ≤
          (1 - δ) * (p521_n : ℝ)) →
    ∀ (k : ℕ) (C : BoolCircuit (k * 1043) 1), C.size ≤ S →
      let P : (Fin k → ZMod p521_n) → Bool :=
        fun xs => evalBool C (packTuple fun i => p521PubKeyEnc (xs i)) 0
      (∑ xs : Fin k → ZMod p521_n, corrBit (xorFoldGen p521SecretLSB k) P xs) /
          (p521_n : ℝ) ^ k ≤ (1 - δ) ^ k + ε) ∧
  (collProb p521PubKeyDist = (p521_n : ℝ)⁻¹ ∧
    HasMinEntropy p521PubKeyDist 520 ∧
    tvDist (extJointDist (p521PubKeyExtractor 256 (by decide)) p521PubKeyDist)
      (uniform (GF2 521 × SmallBiasExtractorFloor.Cube 256)) < (2 : ℝ) ^ (-(132 : ℝ))) ∧
  (∀ (H : p521_affCurve.Point),
    IsComplete (p521PedersenOpeningSigma H) ∧
    HasSpecialSoundness (p521PedersenOpeningSigma H) p521PedersenOpeningExtract ∧
    IsPerfectHVZK (p521PedersenOpeningSigma H) (p521PedersenOpeningSim H) ∧
    (∀ (C A : p521_affCurve.Point) (resp : ZMod p521_n → ZMod p521_n × ZMod p521_n),
      (cheatingSuccessProb (p521PedersenOpeningSigma H) C A resp ≤ 1 / (p521_n : ℝ) ∧
        cheatingSuccessProb (p521PedersenOpeningSigma H) C A resp < (2 : ℝ) ^ (-(520 : ℝ))) ∨
      ∃ e₁ e₂ : ZMod p521_n,
        e₁ ≠ e₂ ∧
        (p521PedersenOpeningSigma H).verify C A e₁ (resp e₁) = true ∧
        (p521PedersenOpeningSigma H).verify C A e₂ (resp e₂) = true ∧
        p521PedersenCommit H
          (p521PedersenOpeningExtract C A e₁ (resp e₁) e₂ (resp e₂)).1
          (p521PedersenOpeningExtract C A e₁ (resp e₁) e₂ (resp e₂)).2 = C)) ∧
  (∀ {n : ℕ}, 0 < n →
    ∃ M : Matrix (Fin n) (Fin n) (ZMod p521_p),
      IsRigid M (n / 8) (n ^ 2 / (16 * Nat.clog p521_p (n ^ 2 + 2)))) ∧
  (∀ {m : ℕ}, m < p521_n → ∀ (p : DeMorganFormula m),
    (∀ x : FormulaHittingFloor.Cube m,
      p.eval x = decide (p521Dlog (p521IterAdd m (fun i => bitToP521 (x i))) % 2 = 1)) →
    m ^ 2 ≤ p.leafSize ∧ m ^ 2 ≤ 2 ^ p.depth) ∧
  (∀ (Good : Finset (ZMod p521_n)), p521_n ≤ 2 * Good.card →
    ∃ rs : Fin 521 → ZMod p521_n, ∀ x : ZMod p521_n, ∃ i : Fin 521, x + rs i ∈ Good)

/-- **Master Theorem for Shield 25 (`0 sorry`, `0 native_decide`, standard 3 axioms):** -/
theorem p521_shield25_suite : P521Shield25Suite :=
  ⟨fun k w E hE hlow => (p521_key_hadamard_ldc k w E hE).2 hlow,
   fun hδ0 hδ1 hε0 hweak k C hC => (p521_yao_xor_amplification hδ0 hδ1 hε0 hweak k C hC).1,
   ⟨p521_pubkey_minEntropy.1, p521_pubkey_minEntropy.2.2.2.1, p521_explicit_extract_256_bits⟩,
   fun H => ⟨p521PedersenOpeningSigma_complete H, p521PedersenOpeningSigma_specialSound H,
     p521PedersenOpeningSigma_perfectHVZK H,
     fun C A resp => (p521PedersenOpeningSigma_cheating_prob_lt_2pow_neg520 H C A resp).1⟩,
   fun hn => exists_rigid_matrix_p521_fp hn,
   fun hm p hp => p521_iterAdd_formula_depth_ge_two_log hm p hp,
   p521_half_solver_521_shifts_exact⟩

end RhoFloor.P521HigherProofsYaoAndCircuitReductions
