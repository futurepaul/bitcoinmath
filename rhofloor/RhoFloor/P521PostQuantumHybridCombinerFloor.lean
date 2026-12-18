module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.P521SchnorrAGMForkingSecurity
public import RhoFloor.BitcoinHybridAndThresholdSchnorrFloor

/-!
# Shield 27: Concrete `NIST P-521` Schnorr `SigScheme`, Post-Quantum Dual-Signature Hybrid AND-Combiner, Quantum-Safe 2-Phase Commit-Reveal Rescue, Unconditional `FROST`/`MuSig2`, & `#3338` Block-Weight Bounds

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (strictly within
`[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**) closes the
final real-world deployment gap for **literal `NIST P-521`** (`secp521r1`, `p521_affCurve.Point`,
`p521_G`, `p521_n > 2^520`): while Shor's algorithm breaks ANY bare elliptic-curve scheme on a
fault-tolerant quantum computer, pairing literal `NIST P-521` in a **Dual-Signature Hybrid
AND-Combiner** with ANY post-quantum signature scheme `PQ` (`SHRINCS`, `ML-DSA`, `SLH-DSA`,
`Falcon`) yields **simultaneous classical (`NIST P-521` 260-bit) AND post-quantum (`PQ`)
unforgeability with zero security loss**:

1. **Section 1 — Concrete `ZMod p521_n`-Module Structure & Literal `NIST P-521` Schnorr
   `KeyDerivedSigScheme` / `SigScheme`:**
   * Proves `p521_nsmul_eq_zero_all : ∀ P : p521_affCurve.Point, p521_n • P = 0` from the
     unconditional cofactor-1 card equality `p521_fintype_card_eq_n` and constructs the concrete
     `Module (ZMod p521_n) p521_affCurve.Point` (`p521PointModule`, kept non-global to avoid
     downstream instance clashes).
   * Instantiates `p521SchnorrKeyDerivedScheme` & `p521SchnorrSigScheme` on literal
     `p521_affCurve.Point` / `ZMod p521_n` / `p521_G` for ANY deterministic nonce function
     `nonceOf` and Fiat–Shamir challenge hash `H`, with finite uniform key space `ZMod p521_n`
     of exact cardinality `p521_n > 2^520`.

2. **Section 2 — Dual-Resilience Post-Quantum Hybrid AND-Combiner vs. OR-Combiner Failure on
   Literal `NIST P-521`:**
   * **`p521_hybrid_and_reduces_to_both`**: ANY adaptive EUF-CMA forgery against
     `hybridAndScheme (p521SchnorrSigScheme nonceOf H) PQ` simultaneously yields BOTH a literal
     `NIST P-521` EUF-CMA forgery AND a `PQ` EUF-CMA forgery with the **exact same query log**.
   * **`p521_hybrid_and_eufcma_advantage_le_min`**: exact zero-loss finite-space advantage ceiling
     `eufCmaAdv (hybridAndScheme P521 PQ) adv ≤ min ε_P521 ε_PQ`.
   * **`p521_hybrid_and_survives_quantum_shor_and_pq_bug`**: survives BOTH a 0-cost quantum Shor
     oracle breaking `NIST P-521` identically AND a 0-cost classical break of `PQ` identically!
   * **`p521_hybrid_or_broken_by_single_break`**: exact 0-query counterexample proving both
     pair-OR and tagged-OR combiners with `NIST P-521` fail immediately under a single Shor break.

3. **Section 3 — Quantum-Safe 2-Phase Commit-Reveal Emergency Rescue & Unconditional Literal
   `NIST P-521` `FROST` / `MuSig2` Threshold Schnorr:**
   * **`p521_commit_reveal_frontrun_implies_hash_break`**: wires `p521SchnorrKeyDerivedScheme` into
     `BitcoinHybridAndThresholdSchnorrFloor.commit_reveal_frontrun_implies_hash_break` — even an
     instantaneous Shor oracle on `NIST P-521` cannot front-run a confirmed Phase-1 commitment
     without breaking `H_pk` preimage resistance or `H_commit` collision resistance!
   * **`p521_unconditional_schnorr_and_frost_on_curve`**: discharges `[Fact (Nat.Prime p521_n)]`
     unconditionally via our 27-step ECPP proof `p521_n_prime`, instantiating exact `BIP-340`-style
     nonce-reuse extraction, `t`-of-`n` `FROST` threshold Schnorr verification, and exact
     `(t - 1)`-share Shannon secrecy directly on literal `p521_affCurve.Point` and `p521_G`!

4. **Section 4 — Exact Bitcoin Core `#3338` Block-Weight & UTXO Migration Throughput for
   `NIST P-521 + PQ` Hybrid AND-Combiners:**
   * Certifies exact witness additivity, `4,000,000 WU` per-block capacities, and `100M`/`180M` UTXO
     migration days for `Hybrid(NIST P-521, SHRINCS-stateful)` (`930 WU`, `4,301 tx/blk`, `162 d`)
     and `Hybrid(NIST P-521, ML-DSA-44)` (`4,306 WU`, `928 tx/blk`, `749 d` — only **`+102 WU`
     (`+2.43%`)** over `Hybrid(BIP-340, ML-DSA-44)`!).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521PostQuantumHybridCombinerFloor

open scoped BigOperators Polynomial
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521SchnorrAGMForkingSecurity

private abbrev BH_SigScheme := @BitcoinHybridAndThresholdSchnorrFloor.SigScheme
private abbrev BH_KeyDerivedSigScheme := @BitcoinHybridAndThresholdSchnorrFloor.KeyDerivedSigScheme

/-! ## Section 1: Concrete `ZMod p521_n`-Module & Literal `NIST P-521` Schnorr `SigScheme` -/

/-- Definitional identity between the `p521_n` definitions in `BitcoinPQShrincsVsP521Floor` and
`BitcoinHybridAndThresholdSchnorrFloor`. -/
theorem p521_n_eq_bh :
    p521_n = BitcoinHybridAndThresholdSchnorrFloor.p521_n := rfl

theorem p521_G_ne_zero_27 : p521_G ≠ 0 := by
  intro h0
  have hord := p521_addOrderOf_G
  rw [h0, addOrderOf_zero] at hord
  exact p521_n_prime.ne_one hord.symm

/-- Every point on literal `NIST P-521` satisfies `p521_n • P = 0` (cofactor 1). -/
theorem p521_nsmul_eq_zero_all (P : p521_affCurve.Point) : p521_n • P = 0 := by
  rw [← p521_fintype_card_eq_n]
  exact card_nsmul_eq_zero

private theorem p521_nsmul_mod (k : ℕ) (P : p521_affCurve.Point) :
    (k % p521_n) • P = k • P := by
  conv_rhs => rw [← Nat.div_add_mod k p521_n]
  rw [add_nsmul, mul_nsmul, p521_nsmul_eq_zero_all, nsmul_zero, zero_add]

/-- Concrete `Module (ZMod p521_n) p521_affCurve.Point` (kept as a `def` rather than a global
`instance` to avoid downstream instance conflicts). -/
@[instance_reducible]
def p521PointModule : Module (ZMod p521_n) p521_affCurve.Point where
  smul c P := c.val • P
  one_smul P := by
    change (1 : ZMod p521_n).val • P = P
    have h1 : (1 : ZMod p521_n).val = 1 := ZMod.val_one'' p521_n_prime.ne_one
    rw [h1, one_nsmul]
  mul_smul a b P := by
    change (a * b).val • P = a.val • (b.val • P)
    rw [ZMod.val_mul, p521_nsmul_mod, mul_comm, mul_nsmul]
  smul_zero a := by
    change a.val • (0 : p521_affCurve.Point) = 0
    exact nsmul_zero a.val
  smul_add a P Q := by
    change a.val • (P + Q) = a.val • P + a.val • Q
    exact nsmul_add P Q a.val
  add_smul a b P := by
    change (a + b).val • P = a.val • P + b.val • P
    rw [ZMod.val_add, p521_nsmul_mod, add_nsmul]
  zero_smul P := by
    change (0 : ZMod p521_n).val • P = 0
    simp

/-- Concrete `KeyDerivedSigScheme` for `BIP-340`-style Schnorr signatures on **literal `NIST P-521`**
(`p521_affCurve.Point`, `ZMod p521_n`, `p521_G`), parameterized by any deterministic nonce map
`nonceOf : ZMod p521_n → Msg → ZMod p521_n` and challenge hash
`H : p521_affCurve.Point → p521_affCurve.Point → Msg → ZMod p521_n`. -/
noncomputable def p521SchnorrKeyDerivedScheme {Msg : Type}
    (nonceOf : ZMod p521_n → Msg → ZMod p521_n)
    (H : p521_affCurve.Point → p521_affCurve.Point → Msg → ZMod p521_n) :
    BitcoinHybridAndThresholdSchnorrFloor.KeyDerivedSigScheme
      p521_affCurve.Point (ZMod p521_n) Msg (p521_affCurve.Point × ZMod p521_n) where
  Seed := ZMod p521_n
  pkOf d := d.val • p521_G
  keygen d := (d.val • p521_G, d)
  sign d m :=
    let k := nonceOf d m
    let R := k.val • p521_G
    let e := H R (d.val • p521_G) m
    (R, k + e * d)
  verify P m σ :=
    letI := Classical.decEq p521_affCurve.Point
    decide (σ.2.val • p521_G = σ.1 + (H σ.1 P m).val • P)
  correct d m := by
    let := Classical.decEq p521_affCurve.Point
    dsimp only
    rw [decide_eq_true_iff]
    let k := nonceOf d m
    let R := k.val • p521_G
    let e := H R (d.val • p521_G) m
    show (k + e * d).val • p521_G = R + e.val • (d.val • p521_G)
    rw [ZMod.val_add, p521_nsmul_mod, add_nsmul, ZMod.val_mul, p521_nsmul_mod, mul_comm, mul_nsmul]
  keygen_pk _ := rfl
  sign_verify_of_pkOf d m := by
    let := Classical.decEq p521_affCurve.Point
    dsimp only
    rw [decide_eq_true_iff]
    let k := nonceOf d m
    let R := k.val • p521_G
    let e := H R (d.val • p521_G) m
    show (k + e * d).val • p521_G = R + e.val • (d.val • p521_G)
    rw [ZMod.val_add, p521_nsmul_mod, add_nsmul, ZMod.val_mul, p521_nsmul_mod, mul_comm, mul_nsmul]

/-- Underlying `SigScheme` for literal `NIST P-521` Schnorr signatures. -/
noncomputable def p521SchnorrSigScheme {Msg : Type}
    (nonceOf : ZMod p521_n → Msg → ZMod p521_n)
    (H : p521_affCurve.Point → p521_affCurve.Point → Msg → ZMod p521_n) :
    BitcoinHybridAndThresholdSchnorrFloor.SigScheme
      p521_affCurve.Point (ZMod p521_n) Msg (p521_affCurve.Point × ZMod p521_n) :=
  (p521SchnorrKeyDerivedScheme nonceOf H).toSigScheme

instance instFintypeP521SchnorrSeed {Msg : Type}
    (nonceOf : ZMod p521_n → Msg → ZMod p521_n)
    (H : p521_affCurve.Point → p521_affCurve.Point → Msg → ZMod p521_n) :
    Fintype (p521SchnorrSigScheme nonceOf H).Seed :=
  letI : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
  inferInstanceAs (Fintype (ZMod p521_n))

/-- Exact finite seed-space cardinality (`p521_n > 2^520`) for `p521SchnorrSigScheme`. -/
theorem p521SchnorrSigScheme_seed_card {Msg : Type}
    (nonceOf : ZMod p521_n → Msg → ZMod p521_n)
    (H : p521_affCurve.Point → p521_affCurve.Point → Msg → ZMod p521_n) :
    Fintype.card (p521SchnorrSigScheme nonceOf H).Seed = p521_n ∧
      2 ^ 520 < Fintype.card (p521SchnorrSigScheme nonceOf H).Seed := by
  have : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
  have hcard : Fintype.card (p521SchnorrSigScheme nonceOf H).Seed = p521_n := by
    convert ZMod.card p521_n
    rfl
  refine ⟨hcard, ?_⟩
  rw [hcard]
  exact BitcoinHybridAndThresholdSchnorrFloor.curve_order_bit_bounds_and_p521_fermat.2.1.1

/-! ## Section 2: Dual-Resilience Post-Quantum Hybrid AND-Combiner vs. OR-Combiner Failure on `NIST P-521` -/

/-- **HEADLINE — Exact Dual-Resilience Black-Box Reduction for `HybridAND(NIST P-521, PQ)`:**
For ANY post-quantum signature scheme `PQ` (`SHRINCS`, `ML-DSA`, `SLH-DSA`, `Falcon`), ANY valid
adaptive EUF-CMA forgery against `hybridAndScheme (p521SchnorrSigScheme nonceOf H) PQ`
simultaneously produces BOTH:
1. a valid adaptive EUF-CMA forgery against literal `NIST P-521` Schnorr (identical query log), AND
2. a valid adaptive EUF-CMA forgery against `PQ` (identical query log)! -/
theorem p521_hybrid_and_reduces_to_both {PK_pq SK_pq Sig_pq Msg : Type}
    (nonceOf : ZMod p521_n → Msg → ZMod p521_n)
    (H : p521_affCurve.Point → p521_affCurve.Point → Msg → ZMod p521_n)
    (PQ : BitcoinHybridAndThresholdSchnorrFloor.SigScheme PK_pq SK_pq Msg Sig_pq)
    (pk_ec : p521_affCurve.Point) (sk_ec : ZMod p521_n) (pk_pq : PK_pq) (sk_pq : SK_pq)
    (adv : BitcoinHybridAndThresholdSchnorrFloor.EUFCMAAdv
      (p521_affCurve.Point × PK_pq) Msg ((p521_affCurve.Point × ZMod p521_n) × Sig_pq))
    (hforge : BitcoinHybridAndThresholdSchnorrFloor.IsEUFCMAForgery
      (BitcoinHybridAndThresholdSchnorrFloor.hybridAndScheme (p521SchnorrSigScheme nonceOf H) PQ)
      (pk_ec, pk_pq) (sk_ec, sk_pq) adv) :
    BitcoinHybridAndThresholdSchnorrFloor.IsEUFCMAForgery
      (p521SchnorrSigScheme nonceOf H) pk_ec sk_ec
      (BitcoinHybridAndThresholdSchnorrFloor.reduceAndToLeft PQ pk_pq sk_pq adv) ∧
    BitcoinHybridAndThresholdSchnorrFloor.IsEUFCMAForgery
      PQ pk_pq sk_pq
      (BitcoinHybridAndThresholdSchnorrFloor.reduceAndToRight
        (p521SchnorrSigScheme nonceOf H) pk_ec sk_ec adv) ∧
    ((BitcoinHybridAndThresholdSchnorrFloor.reduceAndToLeft PQ pk_pq sk_pq adv pk_ec).runLog
        ((p521SchnorrSigScheme nonceOf H).sign sk_ec) =
      (adv (pk_ec, pk_pq)).runLog
        ((BitcoinHybridAndThresholdSchnorrFloor.hybridAndScheme
          (p521SchnorrSigScheme nonceOf H) PQ).sign (sk_ec, sk_pq))) ∧
    ((BitcoinHybridAndThresholdSchnorrFloor.reduceAndToRight
        (p521SchnorrSigScheme nonceOf H) pk_ec sk_ec adv pk_pq).runLog (PQ.sign sk_pq) =
      (adv (pk_ec, pk_pq)).runLog
        ((BitcoinHybridAndThresholdSchnorrFloor.hybridAndScheme
          (p521SchnorrSigScheme nonceOf H) PQ).sign (sk_ec, sk_pq))) :=
  BitcoinHybridAndThresholdSchnorrFloor.hybrid_and_combiner_reduces_to_both
    (p521SchnorrSigScheme nonceOf H) PQ pk_ec sk_ec pk_pq sk_pq adv hforge

/-- **HEADLINE — Zero-Loss Finite-Space EUF-CMA Advantage Ceiling `eufCmaAdv ≤ min ε_P521 ε_PQ`:**
Over the exact `p521_n`-element `NIST P-521` key space and ANY nonempty finite `PQ.Seed` space,
`HybridAND(NIST P-521, PQ)` inherits the **minimum** of the classical `NIST P-521` and post-quantum
`PQ` EUF-CMA forging advantages with **zero security loss**! -/
theorem p521_hybrid_and_eufcma_advantage_le_min {PK_pq SK_pq Sig_pq Msg : Type}
    (nonceOf : ZMod p521_n → Msg → ZMod p521_n)
    (H : p521_affCurve.Point → p521_affCurve.Point → Msg → ZMod p521_n)
    (PQ : BitcoinHybridAndThresholdSchnorrFloor.SigScheme PK_pq SK_pq Msg Sig_pq)
    [Fintype PQ.Seed] (hPQpos : 0 < Fintype.card PQ.Seed)
    (adv : BitcoinHybridAndThresholdSchnorrFloor.EUFCMAAdv
      (p521_affCurve.Point × PK_pq) Msg ((p521_affCurve.Point × ZMod p521_n) × Sig_pq))
    (ε_ec ε_pq : ℚ)
    (hbound_ec : ∀ s_pq : PQ.Seed,
      BitcoinHybridAndThresholdSchnorrFloor.eufCmaAdv (p521SchnorrSigScheme nonceOf H)
        (BitcoinHybridAndThresholdSchnorrFloor.reduceAndToLeft PQ
          (PQ.keygen s_pq).1 (PQ.keygen s_pq).2 adv) ≤ ε_ec)
    (hbound_pq : ∀ s_ec : ZMod p521_n,
      BitcoinHybridAndThresholdSchnorrFloor.eufCmaAdv PQ
        (BitcoinHybridAndThresholdSchnorrFloor.reduceAndToRight (p521SchnorrSigScheme nonceOf H)
          ((p521SchnorrSigScheme nonceOf H).keygen s_ec).1
          ((p521SchnorrSigScheme nonceOf H).keygen s_ec).2 adv) ≤ ε_pq) :
    BitcoinHybridAndThresholdSchnorrFloor.eufCmaAdv
      (BitcoinHybridAndThresholdSchnorrFloor.hybridAndScheme (p521SchnorrSigScheme nonceOf H) PQ)
      adv ≤ min ε_ec ε_pq := by
  have h1pos : 0 < Fintype.card (p521SchnorrSigScheme nonceOf H).Seed := by
    rw [(p521SchnorrSigScheme_seed_card nonceOf H).1]
    exact p521_n_prime.pos
  exact BitcoinHybridAndThresholdSchnorrFloor.hybrid_and_eufcma_advantage_le_min
    (p521SchnorrSigScheme nonceOf H) PQ h1pos hPQpos adv ε_ec ε_pq hbound_ec hbound_pq

/-- **HEADLINE — Dual Survival Under BOTH a 0-Cost Quantum Shor Oracle on `NIST P-521` AND a
0-Cost Classical Break of `PQ` (`SHRINCS` / `ML-DSA` / `SLH-DSA`):** -/
theorem p521_hybrid_and_survives_quantum_shor_and_pq_bug {PK_pq SK_pq Sig_pq Msg : Type}
    (nonceOf : ZMod p521_n → Msg → ZMod p521_n)
    (H : p521_affCurve.Point → p521_affCurve.Point → Msg → ZMod p521_n)
    (PQ : BitcoinHybridAndThresholdSchnorrFloor.SigScheme PK_pq SK_pq Msg Sig_pq)
    (pk_ec : p521_affCurve.Point) (sk_ec : ZMod p521_n) (pk_pq : PK_pq) (sk_pq : SK_pq) :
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
              (p521SchnorrSigScheme nonceOf H) PQ).sign (sk_ec, sk_pq))) ∧
    (∀ (pqBreak : BitcoinHybridAndThresholdSchnorrFloor.UniversalForgerOracle PQ)
       (adv : BitcoinHybridAndThresholdSchnorrFloor.UniversalForgerOracle PQ →
          BitcoinHybridAndThresholdSchnorrFloor.EUFCMAAdv
            (p521_affCurve.Point × PK_pq) Msg ((p521_affCurve.Point × ZMod p521_n) × Sig_pq)),
      BitcoinHybridAndThresholdSchnorrFloor.IsEUFCMAForgery
        (BitcoinHybridAndThresholdSchnorrFloor.hybridAndScheme (p521SchnorrSigScheme nonceOf H) PQ)
        (pk_ec, pk_pq) (sk_ec, sk_pq) (adv pqBreak) →
      ∃ F_ec : BitcoinHybridAndThresholdSchnorrFloor.EUFCMAForger
          (p521SchnorrSigScheme nonceOf H) pk_ec sk_ec,
        (F_ec.adv pk_ec).runLog ((p521SchnorrSigScheme nonceOf H).sign sk_ec) =
          (adv pqBreak (pk_ec, pk_pq)).runLog
            ((BitcoinHybridAndThresholdSchnorrFloor.hybridAndScheme
              (p521SchnorrSigScheme nonceOf H) PQ).sign (sk_ec, sk_pq))) :=
  BitcoinHybridAndThresholdSchnorrFloor.hybrid_and_survives_quantum_shor_and_pq_bug
    (p521SchnorrSigScheme nonceOf H) PQ pk_ec sk_ec pk_pq sk_pq

/-- **HEADLINE — Exact 0-Query OR-Combiner Failure Counterexample on Literal `NIST P-521`:**
Both pair-OR and tagged-OR combiners with `NIST P-521` fail in **0 queries (probability 1)** given
a single Shor break of `NIST P-521` alone — formally proving why hybrid migration MUST use
AND-combiners (or disable exposed EC key-paths via `BIP-360` `P2MR`)! -/
theorem p521_hybrid_or_broken_by_single_break {PK_pq SK_pq Sig_pq Msg : Type}
    (nonceOf : ZMod p521_n → Msg → ZMod p521_n)
    (H : p521_affCurve.Point → p521_affCurve.Point → Msg → ZMod p521_n)
    (PQ : BitcoinHybridAndThresholdSchnorrFloor.SigScheme PK_pq SK_pq Msg Sig_pq)
    (mStar : Msg) :
    (BitcoinHybridAndThresholdSchnorrFloor.UniversalForgerOracle
        (p521SchnorrSigScheme nonceOf H) → Sig_pq →
      ∃ adv : BitcoinHybridAndThresholdSchnorrFloor.EUFCMAAdv
        (p521_affCurve.Point × PK_pq) Msg ((p521_affCurve.Point × ZMod p521_n) × Sig_pq),
        ∀ pk_ec sk_ec pk_pq sk_pq,
          BitcoinHybridAndThresholdSchnorrFloor.IsEUFCMAForgery
            (BitcoinHybridAndThresholdSchnorrFloor.hybridOrScheme
              (p521SchnorrSigScheme nonceOf H) PQ)
            (pk_ec, pk_pq) (sk_ec, sk_pq) adv ∧
          (adv (pk_ec, pk_pq)).runLog
            ((BitcoinHybridAndThresholdSchnorrFloor.hybridOrScheme
              (p521SchnorrSigScheme nonceOf H) PQ).sign (sk_ec, sk_pq)) = [] ∧
          ((adv (pk_ec, pk_pq)).runOut
            ((BitcoinHybridAndThresholdSchnorrFloor.hybridOrScheme
              (p521SchnorrSigScheme nonceOf H) PQ).sign (sk_ec, sk_pq))).1 = mStar) ∧
    (BitcoinHybridAndThresholdSchnorrFloor.UniversalForgerOracle
        (p521SchnorrSigScheme nonceOf H) →
      ∃ adv : BitcoinHybridAndThresholdSchnorrFloor.EUFCMAAdv
        (p521_affCurve.Point × PK_pq) Msg (Sum (p521_affCurve.Point × ZMod p521_n) Sig_pq),
        ∀ pk_ec sk_ec pk_pq sk_pq,
          BitcoinHybridAndThresholdSchnorrFloor.IsEUFCMAForgery
            (BitcoinHybridAndThresholdSchnorrFloor.hybridTaggedOrScheme
              (p521SchnorrSigScheme nonceOf H) PQ)
            (pk_ec, pk_pq) (sk_ec, sk_pq) adv ∧
          (adv (pk_ec, pk_pq)).runLog
            ((BitcoinHybridAndThresholdSchnorrFloor.hybridTaggedOrScheme
              (p521SchnorrSigScheme nonceOf H) PQ).sign (sk_ec, sk_pq)) = []) :=
  ⟨(BitcoinHybridAndThresholdSchnorrFloor.hybrid_or_broken_by_single_break
      (p521SchnorrSigScheme nonceOf H) PQ mStar).1,
   (BitcoinHybridAndThresholdSchnorrFloor.hybrid_tagged_or_broken_by_single_break
      (p521SchnorrSigScheme nonceOf H) PQ mStar).1⟩

/-! ## Section 3: Quantum-Safe Commit-Reveal Rescue & Unconditional Literal `NIST P-521` `FROST` / `MuSig2` -/

/-- **HEADLINE — Quantum-Safe 2-Phase Commit-Reveal Rescue on Literal `NIST P-521`:**
Even with an **instantaneous Shor oracle** recovering `NIST P-521` secret keys from ANY revealed
`p521_affCurve.Point` in zero time, front-running a confirmed Phase-1 commitment on a hash-locked
`NIST P-521` UTXO forces EITHER an `H_pk` preimage BEFORE reveal OR an `H_commit` collision! -/
theorem p521_commit_reveal_frontrun_implies_hash_break
    {Msg PKHash TxBody Salt CommitDigest : Type}
    (nonceOf : ZMod p521_n → Msg → ZMod p521_n)
    (H : p521_affCurve.Point → p521_affCurve.Point → Msg → ZMod p521_n)
    (shor : BitcoinHybridAndThresholdSchnorrFloor.InstantShorOracle
      (p521SchnorrKeyDerivedScheme nonceOf H))
    (P : BitcoinHybridAndThresholdSchnorrFloor.CommitRevealProtocol
      p521_affCurve.Point PKHash TxBody Salt CommitDigest)
    (pkHash : PKHash)
    (cHonest cAdv : BitcoinHybridAndThresholdSchnorrFloor.Phase1Commit CommitDigest)
    (rHonest rAdv : BitcoinHybridAndThresholdSchnorrFloor.Phase2Reveal
      p521_affCurve.Point TxBody Salt)
    (hHonest : BitcoinHybridAndThresholdSchnorrFloor.ValidCommitRevealSpend P pkHash cHonest rHonest)
    (hAdv : BitcoinHybridAndThresholdSchnorrFloor.ValidCommitRevealSpend P pkHash cAdv rAdv)
    (hDiff : rAdv.txBody ≠ rHonest.txBody)
    (hFrontRun : rAdv.revealHeight ≤ rHonest.revealHeight)
    (origin : BitcoinHybridAndThresholdSchnorrFloor.AdvCommitOrigin
      P cHonest cAdv rHonest.revealHeight) :
    (∃ pkPre : p521_affCurve.Point,
      BitcoinHybridAndThresholdSchnorrFloor.IsHashPreimage P.H_pk pkHash pkPre) ∨
    (∃ x₁ x₂ : TxBody × Salt × p521_affCurve.Point,
      BitcoinHybridAndThresholdSchnorrFloor.IsHashCollision P.H_commit x₁ x₂) :=
  BitcoinHybridAndThresholdSchnorrFloor.commit_reveal_frontrun_implies_hash_break
    (p521SchnorrKeyDerivedScheme nonceOf H) shor P pkHash cHonest cAdv rHonest rAdv
    hHonest hAdv hDiff hFrontRun origin

/-- **HEADLINE — Unconditional Literal `NIST P-521` Schnorr Nonce-Reuse Extraction, `t`-of-`n`
`FROST` Threshold Verification, & Exact `(t - 1)`-Share Shannon Secrecy on `p521_affCurve.Point`:**
Discharges `[Fact (Nat.Prime p521_n)]` unconditionally via our 27-step ECPP proof `p521_n_prime`
and wires `p521PointModule` directly on literal `p521_affCurve.Point` and `p521_G`! -/
theorem p521_unconditional_schnorr_and_frost_on_curve :
    letI : Module (ZMod p521_n) p521_affCurve.Point := p521PointModule
    (∀ d k e₁ e₂ : ZMod p521_n, e₁ ≠ e₂ →
      ((k + e₁ * d) - (k + e₂ * d)) * (e₁ - e₂)⁻¹ = d) ∧
    (∀ {t : ℕ} (S : Finset ℕ) (x : ℕ → ZMod p521_n)
       (f : (ZMod p521_n)[X]) (d : ZMod p521_n),
       f.eval 0 = d → S.card = t → Set.InjOn x S → f.degree < (t : WithBot ℕ) →
       ∀ (k : ℕ → ZMod p521_n) (e : ZMod p521_n),
       (∑ i ∈ S, (k i + e *
         BitcoinHybridAndThresholdSchnorrFloor.lagrangeCoeffZero S x i * f.eval (x i))) • p521_G =
         (∑ i ∈ S, k i • p521_G) + e • (d • p521_G)) ∧
    (∀ {t : ℕ} (T : Finset ℕ) (x : ℕ → ZMod p521_n),
       T.card + 1 = t → Set.InjOn x T → (∀ i ∈ T, x i ≠ 0) →
       ∀ (y : ℕ → ZMod p521_n) (d' : ZMod p521_n),
       ∃! f : (ZMod p521_n)[X], f.degree < (t : WithBot ℕ) ∧ f.eval 0 = d' ∧
         ∀ i ∈ T, f.eval (x i) = y i) := by
  let : Fact (Nat.Prime BitcoinHybridAndThresholdSchnorrFloor.p521_n) := ⟨p521_n_prime⟩
  let : Module (ZMod BitcoinHybridAndThresholdSchnorrFloor.p521_n) p521_affCurve.Point :=
    p521PointModule
  exact BitcoinHybridAndThresholdSchnorrFloor.p521_schnorr_and_frost_instantiation p521_G_ne_zero_27

/-! ## Section 4: Exact Bitcoin Core `#3338` Block-Weight & UTXO Migration Throughput for `NIST P-521 + PQ` Hybrids -/

/-- Exact `(pkBytes, sigBytes)` specification for `HybridAND(NIST P-521, SHRINCS-stateful)`:
`pk = 66 + 32 = 98 B`, `sig = 132 + 324 = 456 B`, total witness `554 B`. -/
def specHybridP521ShrincsStateful : BitcoinHybridAndThresholdSchnorrFloor.SigSizeSpec :=
  ⟨98, 456⟩

/-- Exact `(pkBytes, sigBytes)` specification for `HybridAND(NIST P-521, ML-DSA-44)`:
`pk = 66 + 1312 = 1378 B`, `sig = 132 + 2420 = 2552 B`, total witness `3930 B`. -/
def specHybridP521Mldsa44 : BitcoinHybridAndThresholdSchnorrFloor.SigSizeSpec :=
  ⟨1378, 2552⟩

/-- **HEADLINE — Exact Bitcoin Core `#3338` Witness Additivity, Block Capacity, & UTXO Migration
Days for `NIST P-521 + PQ` Hybrid AND-Combiners:**
- `Hybrid(P-521, SHRINCS-stateful)`: `930 WU` (`1-in-1-out`), `4,301 tx/blk`, `162 d` (`100M` UTXOs) /
  `291 d` (`180M` UTXOs); batched `5,571 in/blk` (`125 d` / `225 d`).
- `Hybrid(P-521, ML-DSA-44)`: `4,306 WU` (`1-in-1-out`, only `+102 WU` = `+2.43%` over
  `Hybrid(BIP-340, ML-DSA-44)`'s `4,204 WU`!), `928 tx/blk`, `749 d` (`100M`) / `1,347 d` (`180M`). -/
theorem p521_hybrid_block_weight_and_migration :
    (specHybridP521ShrincsStateful.witnessBytes =
      BitcoinHybridAndThresholdSchnorrFloor.specP521.witnessBytes +
        BitcoinHybridAndThresholdSchnorrFloor.specShrincsStateful.witnessBytes ∧
     specHybridP521Mldsa44.witnessBytes =
      BitcoinHybridAndThresholdSchnorrFloor.specP521.witnessBytes +
        BitcoinHybridAndThresholdSchnorrFloor.specMldsa44.witnessBytes) ∧
    (BitcoinHybridAndThresholdSchnorrFloor.txWeight
        BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
        specHybridP521ShrincsStateful.witnessBytes = 930 ∧
     BitcoinHybridAndThresholdSchnorrFloor.txPerBlock
        BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
        specHybridP521ShrincsStateful.witnessBytes = 4301 ∧
     BitcoinHybridAndThresholdSchnorrFloor.migrationDays 100_000_000
        (BitcoinHybridAndThresholdSchnorrFloor.txPerBlock
          BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
          specHybridP521ShrincsStateful.witnessBytes) = 162 ∧
     BitcoinHybridAndThresholdSchnorrFloor.migrationDays 180_000_000
        (BitcoinHybridAndThresholdSchnorrFloor.txPerBlock
          BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
          specHybridP521ShrincsStateful.witnessBytes) = 291) ∧
    (BitcoinHybridAndThresholdSchnorrFloor.txWeight
        BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
        specHybridP521Mldsa44.witnessBytes = 4306 ∧
     BitcoinHybridAndThresholdSchnorrFloor.txPerBlock
        BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
        specHybridP521Mldsa44.witnessBytes = 928 ∧
     BitcoinHybridAndThresholdSchnorrFloor.migrationDays 100_000_000
        (BitcoinHybridAndThresholdSchnorrFloor.txPerBlock
          BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
          specHybridP521Mldsa44.witnessBytes) = 749 ∧
     BitcoinHybridAndThresholdSchnorrFloor.migrationDays 180_000_000
        (BitcoinHybridAndThresholdSchnorrFloor.txPerBlock
          BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
          specHybridP521Mldsa44.witnessBytes) = 1347 ∧
     BitcoinHybridAndThresholdSchnorrFloor.txWeight
        BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
        specHybridP521Mldsa44.witnessBytes -
      BitcoinHybridAndThresholdSchnorrFloor.txWeight
        BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
        BitcoinHybridAndThresholdSchnorrFloor.specHybridBip340Mldsa44.witnessBytes = 102) := by
  decide

/-! ## Section 5: Unified `P521Shield27Suite` Master Theorem -/

/-- Unified `Prop` bundle for **Shield 27** — Post-Quantum Dual-Signature Hybrid AND-Combiner,
OR-Combiner Failure Counterexample, Quantum-Safe Commit-Reveal Rescue, Unconditional Literal
`NIST P-521` `FROST` Threshold Schnorr, & Exact `#3338` Block-Weight Throughput
(`0 sorry`, `0 native_decide`, standard 3 axioms). -/
def P521Shield27Suite : Prop :=
  -- 1. Dual survival of HybridAND(NIST P-521, PQ) under 0-cost Shor oracle AND 0-cost PQ break
  (∀ {PK_pq SK_pq Sig_pq Msg : Type}
      (nonceOf : ZMod p521_n → Msg → ZMod p521_n)
      (H : p521_affCurve.Point → p521_affCurve.Point → Msg → ZMod p521_n)
      (PQ : BitcoinHybridAndThresholdSchnorrFloor.SigScheme PK_pq SK_pq Msg Sig_pq)
      (pk_ec : p521_affCurve.Point) (sk_ec : ZMod p521_n) (pk_pq : PK_pq) (sk_pq : SK_pq),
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
              (p521SchnorrSigScheme nonceOf H) PQ).sign (sk_ec, sk_pq))) ∧
    (∀ (pqBreak : BitcoinHybridAndThresholdSchnorrFloor.UniversalForgerOracle PQ)
       (adv : BitcoinHybridAndThresholdSchnorrFloor.UniversalForgerOracle PQ →
          BitcoinHybridAndThresholdSchnorrFloor.EUFCMAAdv
            (p521_affCurve.Point × PK_pq) Msg ((p521_affCurve.Point × ZMod p521_n) × Sig_pq)),
      BitcoinHybridAndThresholdSchnorrFloor.IsEUFCMAForgery
        (BitcoinHybridAndThresholdSchnorrFloor.hybridAndScheme (p521SchnorrSigScheme nonceOf H) PQ)
        (pk_ec, pk_pq) (sk_ec, sk_pq) (adv pqBreak) →
      ∃ F_ec : BitcoinHybridAndThresholdSchnorrFloor.EUFCMAForger
          (p521SchnorrSigScheme nonceOf H) pk_ec sk_ec,
        (F_ec.adv pk_ec).runLog ((p521SchnorrSigScheme nonceOf H).sign sk_ec) =
          (adv pqBreak (pk_ec, pk_pq)).runLog
            ((BitcoinHybridAndThresholdSchnorrFloor.hybridAndScheme
              (p521SchnorrSigScheme nonceOf H) PQ).sign (sk_ec, sk_pq)))) ∧
  -- 2. Zero-loss finite-space advantage bound eufCmaAdv(HybridAND(P-521, PQ)) ≤ min ε_ec ε_pq
  (∀ {PK_pq SK_pq Sig_pq Msg : Type}
      (nonceOf : ZMod p521_n → Msg → ZMod p521_n)
      (H : p521_affCurve.Point → p521_affCurve.Point → Msg → ZMod p521_n)
      (PQ : BitcoinHybridAndThresholdSchnorrFloor.SigScheme PK_pq SK_pq Msg Sig_pq)
      [Fintype PQ.Seed] (_ : 0 < Fintype.card PQ.Seed)
      (adv : BitcoinHybridAndThresholdSchnorrFloor.EUFCMAAdv
        (p521_affCurve.Point × PK_pq) Msg ((p521_affCurve.Point × ZMod p521_n) × Sig_pq))
      (ε_ec ε_pq : ℚ),
    (∀ s_pq : PQ.Seed,
      BitcoinHybridAndThresholdSchnorrFloor.eufCmaAdv (p521SchnorrSigScheme nonceOf H)
        (BitcoinHybridAndThresholdSchnorrFloor.reduceAndToLeft PQ
          (PQ.keygen s_pq).1 (PQ.keygen s_pq).2 adv) ≤ ε_ec) →
    (∀ s_ec : ZMod p521_n,
      BitcoinHybridAndThresholdSchnorrFloor.eufCmaAdv PQ
        (BitcoinHybridAndThresholdSchnorrFloor.reduceAndToRight (p521SchnorrSigScheme nonceOf H)
          ((p521SchnorrSigScheme nonceOf H).keygen s_ec).1
          ((p521SchnorrSigScheme nonceOf H).keygen s_ec).2 adv) ≤ ε_pq) →
    BitcoinHybridAndThresholdSchnorrFloor.eufCmaAdv
      (BitcoinHybridAndThresholdSchnorrFloor.hybridAndScheme (p521SchnorrSigScheme nonceOf H) PQ)
      adv ≤ min ε_ec ε_pq) ∧
  -- 3. Unconditional literal NIST P-521 Schnorr nonce-reuse extraction, FROST, & Shannon secrecy
  (letI : Module (ZMod p521_n) p521_affCurve.Point := p521PointModule
   (∀ d k e₁ e₂ : ZMod p521_n, e₁ ≠ e₂ →
      ((k + e₁ * d) - (k + e₂ * d)) * (e₁ - e₂)⁻¹ = d) ∧
   (∀ {t : ℕ} (S : Finset ℕ) (x : ℕ → ZMod p521_n)
       (f : (ZMod p521_n)[X]) (d : ZMod p521_n),
       f.eval 0 = d → S.card = t → Set.InjOn x S → f.degree < (t : WithBot ℕ) →
       ∀ (k : ℕ → ZMod p521_n) (e : ZMod p521_n),
       (∑ i ∈ S, (k i + e *
         BitcoinHybridAndThresholdSchnorrFloor.lagrangeCoeffZero S x i * f.eval (x i))) • p521_G =
         (∑ i ∈ S, k i • p521_G) + e • (d • p521_G)) ∧
   (∀ {t : ℕ} (T : Finset ℕ) (x : ℕ → ZMod p521_n),
       T.card + 1 = t → Set.InjOn x T → (∀ i ∈ T, x i ≠ 0) →
       ∀ (y : ℕ → ZMod p521_n) (d' : ZMod p521_n),
       ∃! f : (ZMod p521_n)[X], f.degree < (t : WithBot ℕ) ∧ f.eval 0 = d' ∧
         ∀ i ∈ T, f.eval (x i) = y i)) ∧
  -- 4. Exact Bitcoin Core #3338 witness additivity, block weights, & migration days for P-521 hybrids
  (BitcoinHybridAndThresholdSchnorrFloor.txWeight
      BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
      specHybridP521ShrincsStateful.witnessBytes = 930 ∧
   BitcoinHybridAndThresholdSchnorrFloor.txPerBlock
      BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
      specHybridP521ShrincsStateful.witnessBytes = 4301 ∧
   BitcoinHybridAndThresholdSchnorrFloor.txWeight
      BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
      specHybridP521Mldsa44.witnessBytes = 4306 ∧
   BitcoinHybridAndThresholdSchnorrFloor.txPerBlock
      BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out
      specHybridP521Mldsa44.witnessBytes = 928)

/-- **Master Theorem for Shield 27 (`p521_shield27_suite`):**
0 `sorry`, 0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`. -/
theorem p521_shield27_suite : P521Shield27Suite :=
  ⟨fun nonceOf H PQ pk_ec sk_ec pk_pq sk_pq =>
     p521_hybrid_and_survives_quantum_shor_and_pq_bug nonceOf H PQ pk_ec sk_ec pk_pq sk_pq,
   fun nonceOf H PQ _ hPQpos adv ε_ec ε_pq hb1 hb2 =>
     p521_hybrid_and_eufcma_advantage_le_min nonceOf H PQ hPQpos adv ε_ec ε_pq hb1 hb2,
   p521_unconditional_schnorr_and_frost_on_curve,
   ⟨p521_hybrid_block_weight_and_migration.2.1.1,
    p521_hybrid_block_weight_and_migration.2.1.2.1,
    p521_hybrid_block_weight_and_migration.2.2.1,
    p521_hybrid_block_weight_and_migration.2.2.2.1⟩⟩

end RhoFloor.P521PostQuantumHybridCombinerFloor
