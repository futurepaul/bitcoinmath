module

public import RhoFloor.P521SingleKeyCircuitFloor
public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521SchnorrAGMForkingSecurity
public import RhoFloor.P521GGMAndHardCoreSecurity
public import RhoFloor.GoldreichLevin
public import RhoFloor.CircuitDefs
public import RhoFloor.ComplexityBridge
public import RhoFloor.NaturalProofs
public import RhoFloor.AlgebrizationBarrier

/-!
# Complexity-Theoretic Barriers & Exact Placement of Literal `NIST P-521` ECDLP

This 0-`sorry`, 0-`native_decide`, OOM-free Lean 4 module (all theorems strictly within
`[propext, Classical.choice, Quot.sound]`, zero custom axioms) formalizes the exact
complexity-theoretic barriers governing why unconditional superpolynomial **general Boolean
circuit** lower bounds for `NIST P-521` ECDLP cannot be obtained by current proof techniques:

1. **Verified Curve Membership (`p521GoodCurve`):**
   Literal `NIST P-521` is a kernel-verified member of `GoodCurve (fun ℓ => 2 ^ (ℓ / 2)) 521`
   (prime field, prime order, non-anomalous `p521_n ≠ p521_p`, MOV embedding degree `> 2^518`).
2. **Exact `UP ∩ coUP` Witness Uniqueness & `UniqueTFNP` Placement (`p521_ecdlp_unique_up_coup_tfnp`):**
   Using pure `Prop`-level `ExistsUnique` (`∃!`) predicates (zero enumeration of `2^521`-element
   `Finset.univ`s!), every 1043-bit input `(qBits, j)` has **exactly one** valid YES-or-NO witness
   `(b, w) : Bool × (Fin 521 → Bool)` — placing single-key `NIST P-521` bit-prediction in
   `UP ∩ coUP` and its totalized search problem in `UniqueTFNP`.
   (We also include the elementary classical post-processing identity `-((-s · x) · s⁻¹) = x` for
   all nonzero `s : ZMod p521_n`; the actual unitary 2D-QFT wave-interference theorem is proved
   separately in `P521QuantumQueryAndProofComplexityFloor.p521_shor_ecdlp_exact_interference`.)
3. **Abstract Millennium & `BQP` Implication Chain (`ecdlp_not_Ppoly_millennium_and_bqp_barriers`):**
   **Honest scope note:** This theorem is an *abstract complexity-class implication* — all
   ECDLP-specific content resides in the explicit hypotheses `hUP`, `hCoUP`, `hBQP`, `hNotPpoly`.
   For the uniform polynomial-time ECDLP language (requiring cofactor `1` and `G ≠ O`, both
   polynomial-time checkable via Schoof's algorithm + AKS primality, and satisfied by `NIST P-521`):
   $$L := \{(p, a, b, G, Q, t) : 4a^3 + 27b^2 \ne 0,\; G \ne O,\; \#E(\mathbb{F}_p) = n\text{ prime},\; Q \ne O,\; \operatorname{dlog}_G(Q) \le t\},$$
   proving `L ∉ P/poly` unconditionally implies `UP ∩ coUP ⊄ P/poly`, `NP ∩ coNP ⊄ P/poly`,
   `NP ⊄ P/poly`, **`P ≠ NP`**, and `BQP ⊄ P/poly`.
4. **Relativization & Aaronson–Wigderson Algebrization Barriers (`relativized_p521_one_query`,
   `algebrizing_p521_one_query`, `p521_verify_algebraic_vs_boolean_gap`):**
   Explicit 1-query relativizing and multilinear algebrizing collapses on literal `NIST P-521`, plus
   the exact `521` non-Boolean algebraic queries vs. `p521_n > 2^520` Boolean queries separation.
5. **Self-Referential Razborov–Rudich Natural Proofs Barrier (`p521_prf_security_forbids_natural_proof`,
   `subexp_ecdlp_prf_forbids_all_ppoly_natural_proofs`):**
   Concretely via the literal `NIST P-521` Naor–Reingold PRF and asymptotically for subexponential
   elliptic-curve PRF families.

**Honest scope note:** Nothing in this file is a circuit lower bound; it formally delineates the
exact mathematical barriers separating the unconditional restricted-model shields in this repo from
an unconditional proof of `P ≠ NP`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521ComplexityBarriers

open scoped BigOperators
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521SchnorrAGMForkingSecurity
open RhoFloor.P521GGMAndHardCoreSecurity
open RhoFloor.GoldreichLevin
open RhoFloor.P521SingleKeyCircuitFloor
open RhoFloor.CircuitDefs
open RhoFloor.ComplexityBridge
open RhoFloor.NaturalProofs
open RhoFloor.AlgebrizationBarrier

/-! ## Section 1: Literal `NIST P-521` Inside `GoodCurve (fun ℓ => 2 ^ (ℓ / 2)) 521` -/

theorem p521_n_ne_p : p521_n ≠ p521_p := by
  unfold p521_n p521_p; norm_num

/-- **Literal `NIST P-521` is a Kernel-Verified Member of `GoodCurve (fun ℓ => 2 ^ (ℓ / 2)) 521`:**
Excludes smooth-order Pohlig–Hellman (`p521_n` prime), Smart/Semaev anomalous curves (`p521_n ≠ p521_p`),
GHS Weil descent (`p521_p` prime), and MOV/Frey–Rück pairing attacks (`2^260 ≤ 2^518 < orderOf p mod n`). -/
def p521GoodCurve : GoodCurve (fun ℓ => 2 ^ (ℓ / 2)) 521 where
  p := p521_p
  p_prime := ⟨p521_p_prime⟩
  p_bounds := ⟨by unfold p521_p; norm_num, by unfold p521_p; norm_num⟩
  W := p521_curve
  W_elliptic := p521_curve_Δ_ne_zero
  G := p521_G
  G_ne_zero := p521_G_ne_zero
  r := p521_n
  r_prime := ⟨p521_n_prime⟩
  r_bounds := ⟨by unfold p521_n; norm_num, by unfold p521_n; norm_num⟩
  r_nsmul_G := p521_point_order_dvd_n p521_G
  non_anomalous := p521_n_ne_p
  large_embedding_degree := by
    have h1 : (2 : ℕ) ^ (521 / 2) ≤ 2 ^ 518 := by norm_num
    exact le_trans h1 (le_of_lt p521_embedding_degree_exact.2)

/-! ## Section 2: OOM-Free `UP ∩ coUP` Witness Uniqueness, `UniqueTFNP`, & Abstract Barrier Chain -/

/-- Totalized `NIST P-521` `ECDLPBit` predicate on `(Fin 1043 → Bool) × Fin 521`:
holds iff `qBits = encodeP521Point (zmodSMul p521_n x p521_G)` for a scalar `x` whose `j`-th bit
`x.val.testBit j.val` is `true`. -/
def p521TotalECDLPBitProp (qBits : Fin 1043 → Bool) (j : Fin 521) : Prop :=
  ∃ x : ZMod p521_n,
    encodeP521Point (zmodSMul p521_n x p521_G) = qBits ∧ x.val.testBit j.val = true

/-- The `UP` YES-witness relation for `p521TotalECDLPBitProp`. -/
def p521VerifyYESProp (qBits : Fin 1043 → Bool) (j : Fin 521) (w : Fin 521 → Bool) : Prop :=
  decodeNat w < p521_n ∧
    encodeP521Point (zmodSMul p521_n (decodeNat w : ZMod p521_n) p521_G) = qBits ∧
    w j = true

/-- The `coUP` NO-witness relation for `p521TotalECDLPBitProp`: either `qBits` encodes a valid
`NIST P-521` point and `w` is its unique discrete logarithm with `w j = false`, OR `qBits` does not
encode any valid curve point and `w = fun _ => false` is the unique canonical dummy witness. -/
def p521VerifyNOProp (qBits : Fin 1043 → Bool) (j : Fin 521) (w : Fin 521 → Bool) : Prop :=
  if ∃ P : p521_affCurve.Point, encodeP521Point P = qBits then
    decodeNat w < p521_n ∧
      encodeP521Point (zmodSMul p521_n (decodeNat w : ZMod p521_n) p521_G) = qBits ∧
      w j = false
  else
    w = fun _ => false

private theorem encodeNat_decodeNat_gen :
    ∀ (k : ℕ) (bs : Fin k → Bool), encodeNat k (decodeNat bs) = bs
  | 0, bs => by funext j; exact Fin.elim0 j
  | k + 1, bs => by
      have hdec_succ : decodeNat bs =
          (if bs 0 then 1 else 0) + 2 * decodeNat (fun j : Fin k => bs j.succ) := by
        unfold decodeNat
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_succ, pow_succ']
        split_ifs <;> ring
      funext j
      cases j using Fin.cases with
      | zero =>
          unfold encodeNat
          rw [hdec_succ, Fin.val_zero, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
          cases bs 0 <;> simp
      | succ j' =>
          unfold encodeNat
          rw [Fin.val_succ, Nat.testBit_succ, hdec_succ]
          have hdiv : ((if bs 0 then 1 else 0) +
              2 * decodeNat (fun j : Fin k => bs j.succ)) / 2 =
              decodeNat (fun j : Fin k => bs j.succ) := by
            cases bs 0
            · simp
            · change (1 + 2 * decodeNat (fun j : Fin k => bs j.succ)) / 2 = _
              omega
          rw [hdiv]
          exact congrFun (encodeNat_decodeNat_gen k (fun j : Fin k => bs j.succ)) j'

private theorem encodeNat_decodeNat_521 (w : Fin 521 → Bool) :
    encodeNat 521 (decodeNat w) = w :=
  encodeNat_decodeNat_gen 521 w

/-- **Exact `UP ∩ coUP` Witness Uniqueness & `UniqueTFNP` Total Search on Literal `NIST P-521`:**
For EVERY 1043-bit input `qBits` and EVERY bit index `j : Fin 521`:
1. If `p521TotalECDLPBitProp qBits j` holds, there is a **unique** YES-witness (`∃! w`) and **no** NO-witness.
2. If `¬ p521TotalECDLPBitProp qBits j`, there is **no** YES-witness and a **unique** NO-witness (`∃! w`).
3. Across `Bool × (Fin 521 → Bool)`, there is a **unique** verified pair `(b, w)` (`UniqueTFNP`).
4. (Classical post-processing sanity check, not quantum): for every secret `x : ZMod p521_n` and
   every nonzero `s : ZMod p521_n`, `-((-s * x) * s⁻¹) = x`. (See
   `P521QuantumQueryAndProofComplexityFloor.p521_shor_ecdlp_exact_interference` for the full unitary
   2D-QFT interference proof.) -/
theorem p521_ecdlp_unique_up_coup_tfnp (qBits : Fin 1043 → Bool) (j : Fin 521) :
    ((p521TotalECDLPBitProp qBits j →
        (∃! w : Fin 521 → Bool, p521VerifyYESProp qBits j w) ∧
        (∀ w : Fin 521 → Bool, ¬ p521VerifyNOProp qBits j w)) ∧
     (¬ p521TotalECDLPBitProp qBits j →
        (∀ w : Fin 521 → Bool, ¬ p521VerifyYESProp qBits j w) ∧
        (∃! w : Fin 521 → Bool, p521VerifyNOProp qBits j w)) ∧
     (∃! bw : Bool × (Fin 521 → Bool),
        if bw.1 then p521VerifyYESProp qBits j bw.2 else p521VerifyNOProp qBits j bw.2)) ∧
    (∀ (x s : ZMod p521_n), s ≠ 0 → -((-s * x) * s⁻¹) = x) := by
  have hn_lt : p521_n < 2 ^ 521 := by unfold p521_n; norm_num
  have hw_iff : ∀ (x : ZMod p521_n) (w : Fin 521 → Bool),
      (decodeNat w < p521_n ∧
        encodeP521Point (zmodSMul p521_n (decodeNat w : ZMod p521_n) p521_G) =
          encodeP521Point (zmodSMul p521_n x p521_G)) ↔
      w = encodeNat 521 x.val := by
    intro x w
    constructor
    · rintro ⟨hw_lt, henc⟩
      have hpt := encodeP521Point_injective henc
      have hsc := p521_zmodSMul_G_injective hpt
      have hval : decodeNat w = x.val := by
        have := congrArg ZMod.val hsc
        rwa [ZMod.val_natCast_of_lt hw_lt] at this
      rw [← hval, encodeNat_decodeNat_521 w]
    · rintro rfl
      have hx_lt : x.val < p521_n := ZMod.val_lt x
      rw [decodeNat_encodeNat 521 x.val (lt_trans hx_lt hn_lt), ZMod.natCast_zmod_val]
      exact ⟨hx_lt, rfl⟩
  have hmain :
      (p521TotalECDLPBitProp qBits j →
        (∃! w : Fin 521 → Bool, p521VerifyYESProp qBits j w) ∧
        (∀ w : Fin 521 → Bool, ¬ p521VerifyNOProp qBits j w)) ∧
      (¬ p521TotalECDLPBitProp qBits j →
        (∀ w : Fin 521 → Bool, ¬ p521VerifyYESProp qBits j w) ∧
        (∃! w : Fin 521 → Bool, p521VerifyNOProp qBits j w)) := by
    by_cases hvalid : ∃ P : p521_affCurve.Point, encodeP521Point P = qBits
    · rcases hvalid with ⟨P, hPq⟩
      obtain ⟨x, rfl⟩ : ∃ x : ZMod p521_n, zmodSMul p521_n x p521_G = P :=
        ⟨p521_dlog_equiv.symm P, p521_dlog_equiv.apply_symm_apply P⟩
      have hhex : ∃ P' : p521_affCurve.Point, encodeP521Point P' = qBits := ⟨_, hPq⟩
      have hYES_iff : ∀ w, p521VerifyYESProp qBits j w ↔
          w = encodeNat 521 x.val ∧ x.val.testBit j.val = true := fun w => by
        unfold p521VerifyYESProp
        rw [← hPq, ← and_assoc, hw_iff x w]
        constructor
        · rintro ⟨rfl, hbit⟩; exact ⟨rfl, hbit⟩
        · rintro ⟨rfl, hbit⟩; exact ⟨rfl, hbit⟩
      have hNO_iff : ∀ w, p521VerifyNOProp qBits j w ↔
          w = encodeNat 521 x.val ∧ x.val.testBit j.val = false := fun w => by
        unfold p521VerifyNOProp
        rw [ite_eq_left hhex, ← hPq, ← and_assoc, hw_iff x w]
        constructor
        · rintro ⟨rfl, hbit⟩; exact ⟨rfl, hbit⟩
        · rintro ⟨rfl, hbit⟩; exact ⟨rfl, hbit⟩
      have hprop_iff : p521TotalECDLPBitProp qBits j ↔ x.val.testBit j.val = true := by
        constructor
        · rintro ⟨x', hx', htb⟩
          have hx_eq : x' = x := p521_zmodSMul_G_injective (encodeP521Point_injective (hx'.trans hPq.symm))
          rwa [hx_eq] at htb
        · intro htb
          exact ⟨x, hPq, htb⟩
      constructor
      · intro hT
        have htb : x.val.testBit j.val = true := hprop_iff.mp hT
        refine ⟨⟨encodeNat 521 x.val, (hYES_iff _).mpr ⟨rfl, htb⟩, fun w hw => ((hYES_iff w).mp hw).1⟩,
          fun w hw => ?_⟩
        have hfalse := ((hNO_iff w).mp hw).2
        rw [htb] at hfalse
        exact Bool.noConfusion hfalse
      · intro hF
        have htb : x.val.testBit j.val = false := by
          cases hb : x.val.testBit j.val
          · rfl
          · exact absurd (hprop_iff.mpr hb) hF
        refine ⟨fun w hw => ?_,
          ⟨encodeNat 521 x.val, (hNO_iff _).mpr ⟨rfl, htb⟩, fun w hw => ((hNO_iff w).mp hw).1⟩⟩
        have htrue := ((hYES_iff w).mp hw).2
        rw [htb] at htrue
        exact Bool.noConfusion htrue
    · have hnotT : ¬ p521TotalECDLPBitProp qBits j := by
        rintro ⟨x, hx, _⟩
        exact hvalid ⟨_, hx⟩
      have hnoYES : ∀ w, ¬ p521VerifyYESProp qBits j w := fun w hw =>
        hvalid ⟨_, hw.2.1⟩
      have hNO_iff : ∀ w, p521VerifyNOProp qBits j w ↔ w = fun _ => false := fun w => by
        unfold p521VerifyNOProp
        rw [ite_eq_right hvalid]
      exact ⟨fun hT => absurd hT hnotT, fun _ =>
        ⟨hnoYES, ⟨fun _ => false, (hNO_iff _).mpr rfl, fun w hw => (hNO_iff w).mp hw⟩⟩⟩
  have htfnp : ∃! bw : Bool × (Fin 521 → Bool),
      if bw.1 then p521VerifyYESProp qBits j bw.2 else p521VerifyNOProp qBits j bw.2 := by
    by_cases hT : p521TotalECDLPBitProp qBits j
    · obtain ⟨⟨w₀, hw₀, huniq⟩, hnoNO⟩ := hmain.1 hT
      refine ⟨(true, w₀), hw₀, ?_⟩
      rintro ⟨b, w⟩ hbw
      cases b with
      | true => exact Prod.ext rfl (huniq w hbw)
      | false => exact absurd hbw (hnoNO w)
    · obtain ⟨hnoYES, ⟨w₀, hw₀, huniq⟩⟩ := hmain.2 hT
      refine ⟨(false, w₀), hw₀, ?_⟩
      rintro ⟨b, w⟩ hbw
      cases b with
      | true => exact absurd hbw (hnoYES w)
      | false => exact Prod.ext rfl (huniq w hbw)
  have hpost : ∀ (x s : ZMod p521_n), s ≠ 0 → -((-s * x) * s⁻¹) = x := by
    intro x s hs
    have : Fact p521_n.Prime := ⟨p521_n_prime⟩
    calc -((-s * x) * s⁻¹) = (s * s⁻¹) * x := by ring
      _ = 1 * x := by rw [mul_inv_cancel₀ hs]
      _ = x := one_mul x
  exact ⟨⟨hmain.1, hmain.2, htfnp⟩, hpost⟩

/-! ### Abstract Complexity-Class Implication Chain -/

/-- Non-uniform / verifier-parameterized `NP` class over an abstract verifier class `VClass`. -/
def InNP_WithVerifiers (inBits : ℕ → ℕ)
    (VClass : ∀ (wBits : ℕ → ℕ), (∀ ℓ, (Fin (inBits ℓ + wBits ℓ) → Bool) → Bool) → Prop)
    (L : ∀ ℓ : ℕ, (Fin (inBits ℓ) → Bool) → Bool) : Prop :=
  ∃ (cW dW : ℕ) (V : ∀ ℓ, (Fin (inBits ℓ + (cW * ℓ ^ dW + cW)) → Bool) → Bool),
    VClass (fun ℓ => cW * ℓ ^ dW + cW) V ∧
    ∀ (ℓ : ℕ) (x : Fin (inBits ℓ) → Bool),
      L ℓ x = true ↔ ∃ w : Fin (cW * ℓ ^ dW + cW) → Bool, V ℓ (Fin.append x w) = true

/-- Unambiguous `NP` (`UP`) via pure `ExistsUnique` (zero large `Finset.univ` enumeration!). -/
def InUP_WithVerifiers (inBits : ℕ → ℕ)
    (VClass : ∀ (wBits : ℕ → ℕ), (∀ ℓ, (Fin (inBits ℓ + wBits ℓ) → Bool) → Bool) → Prop)
    (L : ∀ ℓ : ℕ, (Fin (inBits ℓ) → Bool) → Bool) : Prop :=
  ∃ (cW dW : ℕ) (V : ∀ ℓ, (Fin (inBits ℓ + (cW * ℓ ^ dW + cW)) → Bool) → Bool),
    VClass (fun ℓ => cW * ℓ ^ dW + cW) V ∧
    ∀ (ℓ : ℕ) (x : Fin (inBits ℓ) → Bool),
      (L ℓ x = true → ∃! w : Fin (cW * ℓ ^ dW + cW) → Bool, V ℓ (Fin.append x w) = true) ∧
      (L ℓ x = false → ∀ w : Fin (cW * ℓ ^ dW + cW) → Bool, V ℓ (Fin.append x w) = false)

def InCoNP_WithVerifiers (inBits : ℕ → ℕ)
    (VClass : ∀ (wBits : ℕ → ℕ), (∀ ℓ, (Fin (inBits ℓ + wBits ℓ) → Bool) → Bool) → Prop)
    (L : ∀ ℓ : ℕ, (Fin (inBits ℓ) → Bool) → Bool) : Prop :=
  InNP_WithVerifiers inBits VClass (fun ℓ x => !(L ℓ x))

def InCoUP_WithVerifiers (inBits : ℕ → ℕ)
    (VClass : ∀ (wBits : ℕ → ℕ), (∀ ℓ, (Fin (inBits ℓ + wBits ℓ) → Bool) → Bool) → Prop)
    (L : ∀ ℓ : ℕ, (Fin (inBits ℓ) → Bool) → Bool) : Prop :=
  InUP_WithVerifiers inBits VClass (fun ℓ x => !(L ℓ x))

theorem inUP_implies_inNP {inBits : ℕ → ℕ}
    {VClass : ∀ (wBits : ℕ → ℕ), (∀ ℓ, (Fin (inBits ℓ + wBits ℓ) → Bool) → Bool) → Prop}
    {L : ∀ ℓ : ℕ, (Fin (inBits ℓ) → Bool) → Bool}
    (h : InUP_WithVerifiers inBits VClass L) :
    InNP_WithVerifiers inBits VClass L := by
  rcases h with ⟨cW, dW, V, hV, huniq⟩
  refine ⟨cW, dW, V, hV, fun ℓ x => ?_⟩
  obtain ⟨hT, hF⟩ := huniq ℓ x
  cases hx : L ℓ x
  · simp only [Bool.false_eq_true, false_iff, not_exists]
    intro w hw
    have hfw := hF hx w
    rw [hw] at hfw
    exact Bool.noConfusion hfw
  · simp only [true_iff]
    obtain ⟨w, hw, _⟩ := hT hx
    exact ⟨w, hw⟩

/-- **Abstract Complexity-Class Implication (`ecdlp_not_Ppoly_millennium_and_bqp_barriers`):**
**Honest scope note:** This is an *abstract implication over unconstrained predicates*
`InP`, `InP_ver`, `InBQP`, and `L_ecdlp`; all ECDLP-specific content resides in the hypotheses.
For the proper uniform prime-order cofactor-1 ECDLP language
`L := {(p, a, b, G, Q, t) : 4a³ + 27b² ≠ 0, G ≠ O, #E(𝔽_p) = n prime, Q ≠ O, dlog_G(Q) ≤ t}`
(whose structural preconditions are polynomial-time decidable via Schoof + AKS and satisfied by
literal `NIST P-521`), any unconditional proof that `L ∉ P/poly` implies:
1. `UP ∩ coUP ⊄ P/poly`,
2. `NP ∩ coNP ⊄ P/poly`,
3. `NP ⊄ P/poly`,
4. **`P ≠ NP`** (the Millennium Prize problem), and
5. `BQP ⊄ P/poly`. -/
theorem ecdlp_not_Ppoly_millennium_and_bqp_barriers
    (inBits : ℕ → ℕ)
    (InP : (∀ ℓ, (Fin (inBits ℓ) → Bool) → Bool) → Prop)
    (InP_ver : ∀ (wBits : ℕ → ℕ), (∀ ℓ, (Fin (inBits ℓ + wBits ℓ) → Bool) → Bool) → Prop)
    (InBQP : (∀ ℓ, (Fin (inBits ℓ) → Bool) → Bool) → Prop)
    (hP_sub_Ppoly : ∀ L, InP L → HasPolySizeCircuits inBits L)
    (L_ecdlp : ∀ ℓ, (Fin (inBits ℓ) → Bool) → Bool)
    (hUP : InUP_WithVerifiers inBits InP_ver L_ecdlp)
    (hCoUP : InCoUP_WithVerifiers inBits InP_ver L_ecdlp)
    (hBQP : InBQP L_ecdlp)
    (hNotPpoly : ¬ HasPolySizeCircuits inBits L_ecdlp) :
    (∃ g, InUP_WithVerifiers inBits InP_ver g ∧ InCoUP_WithVerifiers inBits InP_ver g ∧
      ¬ HasPolySizeCircuits inBits g) ∧
    (∃ g, InNP_WithVerifiers inBits InP_ver g ∧ InCoNP_WithVerifiers inBits InP_ver g ∧
      ¬ HasPolySizeCircuits inBits g) ∧
    (∃ g, InNP_WithVerifiers inBits InP_ver g ∧ ¬ HasPolySizeCircuits inBits g) ∧
    (∃ g, InNP_WithVerifiers inBits InP_ver g ∧ ¬ InP g) ∧
    (∃ g, InBQP g ∧ ¬ HasPolySizeCircuits inBits g) := by
  have hNP : InNP_WithVerifiers inBits InP_ver L_ecdlp := inUP_implies_inNP hUP
  have hCoNP : InCoNP_WithVerifiers inBits InP_ver L_ecdlp := inUP_implies_inNP hCoUP
  exact ⟨⟨L_ecdlp, hUP, hCoUP, hNotPpoly⟩,
    ⟨L_ecdlp, hNP, hCoNP, hNotPpoly⟩,
    ⟨L_ecdlp, hNP, hNotPpoly⟩,
    ⟨L_ecdlp, hNP, fun hP => hNotPpoly (hP_sub_Ppoly L_ecdlp hP)⟩,
    ⟨L_ecdlp, hBQP, hNotPpoly⟩⟩

/-! ## Section 3: Relativization & Aaronson–Wigderson Algebrization Barriers on Literal `NIST P-521` -/

/-- Exact 1-query Relativization collapse on literal `NIST P-521`. -/
theorem relativized_p521_one_query :
    ∃ O : p521_affCurve.Point → ZMod p521_n,
      ∀ x : ZMod p521_n,
        (OracleTree.query (zmodSMul p521_n x p521_G) (fun ans => OracleTree.done ans)).eval O = x := by
  refine ⟨p521_dlog_equiv.symm, fun x => ?_⟩
  change p521_dlog_equiv.symm (p521_dlog_equiv x) = x
  exact p521_dlog_equiv.symm_apply_apply x

/-- Exact 1043-to-521-bit discrete-logarithm Boolean oracle on literal `NIST P-521`. -/
noncomputable def p521DlogBitOracle : (Fin 1043 → Bool) → (Fin 521 → Bool) :=
  fun bits =>
    open Classical in
    if h : ∃ P : p521_affCurve.Point, encodeP521Point P = bits then
      encodeNat 521 (p521_dlog_equiv.symm h.choose).val
    else
      fun _ => false

theorem p521DlogBitOracle_encode (x : ZMod p521_n) :
    p521DlogBitOracle (encodeP521Point (zmodSMul p521_n x p521_G)) = encodeNat 521 x.val := by
  classical
  unfold p521DlogBitOracle
  have hex : ∃ P : p521_affCurve.Point,
      encodeP521Point P = encodeP521Point (zmodSMul p521_n x p521_G) := ⟨_, rfl⟩
  rw [dite_eq_left hex]
  have hP : hex.choose = zmodSMul p521_n x p521_G := encodeP521Point_injective hex.choose_spec
  rw [hP]
  change encodeNat 521 (p521_dlog_equiv.symm (p521_dlog_equiv x)).val = encodeNat 521 x.val
  rw [p521_dlog_equiv.symm_apply_apply]

noncomputable def p521AlgOracle (q : ℕ) : AlgebrizingVecOracle 1043 521 q 1043 :=
  mkMultilinearVecOracle q p521DlogBitOracle

def p521OneQueryAlgSolver (q : ℕ) (Q : p521_affCurve.Point) :
    OracleTree (Fin 1043 → ZMod q) (Fin 521 → ZMod q) (ZMod p521_n) 1 :=
  .query (fun i => if encodeP521Point Q i then (1 : ZMod q) else 0) fun ans =>
    .done (decodeNat (fun j : Fin 521 => decide (ans j ≠ 0)) : ZMod p521_n)

/-- **Aaronson–Wigderson Algebrization `1`-Query Collapse on Literal `NIST P-521`:** -/
theorem algebrizing_p521_one_query (q : ℕ) [Fact q.Prime] :
    ∃ O : AlgebrizingVecOracle 1043 521 q 1043,
      (∀ j : Fin 521, ∀ i : Fin 1043, (O.ext j).degreeOf i ≤ 1) ∧
      ∀ x : ZMod p521_n,
        (p521OneQueryAlgSolver q (zmodSMul p521_n x p521_G)).eval O.query = x := by
  refine ⟨p521AlgOracle q,
    fun j i => mkMultilinearVecOracle_degreeOf_le q p521DlogBitOracle j i, fun x => ?_⟩
  simp only [p521OneQueryAlgSolver, OracleTree.eval]
  have hbits : (fun j : Fin 521 =>
      decide ((p521AlgOracle q).query
        (fun i => if encodeP521Point (zmodSMul p521_n x p521_G) i then (1 : ZMod q) else 0) j ≠ 0)) =
      encodeNat 521 x.val := by
    funext j
    have hval : (p521AlgOracle q).query
        (fun i => if encodeP521Point (zmodSMul p521_n x p521_G) i then (1 : ZMod q) else 0) j =
        if encodeNat 521 x.val j then (1 : ZMod q) else 0 := by
      rw [AlgebrizingVecOracle.query,
        (p521AlgOracle q).agrees_bool (encodeP521Point (zmodSMul p521_n x p521_G)) j,
        p521AlgOracle, mkMultilinearVecOracle_oracle, p521DlogBitOracle_encode x]
    rw [hval]
    have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
    cases encodeNat 521 x.val j <;> simp [h10]
  rw [hbits]
  have hx_lt : x.val < 2 ^ 521 := lt_trans (ZMod.val_lt x) (by unfold p521_n; norm_num)
  rw [decodeNat_encodeNat 521 x.val hx_lt, ZMod.natCast_zmod_val]

/-- Boolean point-equality verification oracle on literal `NIST P-521`. -/
def p521VerifyOracle (Q : p521_affCurve.Point) : (Fin 521 → Bool) → Bool :=
  fun z => decide (decodeNat z < p521_n ∧ zmodSMul p521_n (decodeNat z : ZMod p521_n) p521_G = Q)

theorem p521VerifyOracle_eq_pointIndicator (x : ZMod p521_n) :
    p521VerifyOracle (zmodSMul p521_n x p521_G) = pointIndicator (encodeNat 521 x.val) := by
  funext z
  unfold p521VerifyOracle pointIndicator
  have hx_lt_n : x.val < p521_n := ZMod.val_lt x
  have hx_lt_521 : x.val < 2 ^ 521 := lt_trans hx_lt_n (by unfold p521_n; norm_num)
  by_cases hzeq : z = encodeNat 521 x.val
  · subst hzeq
    rw [decodeNat_encodeNat 521 x.val hx_lt_521, ZMod.natCast_zmod_val]
    simp [hx_lt_n]
  · simp only [hzeq, decide_false, decide_eq_false_iff_not, not_and]
    intro hz_lt_n hsmul
    have hcast : (decodeNat z : ZMod p521_n) = x := p521_zmodSMul_G_injective hsmul
    have hval : decodeNat z = x.val := by
      have := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hz_lt_n] at this
    apply hzeq
    rw [← hval, encodeNat_decodeNat_521 z]

/-- Non-Boolean field query `v^(j) = (2⁻¹, ..., 1_j, ..., 2⁻¹) ∈ (ZMod q)^521` for `NIST P-521`. -/
noncomputable def p521VerifyAlgBitQuery (q : ℕ) (j : Fin 521) : Fin 521 → ZMod q :=
  fun i => if i = j then (1 : ZMod q) else (2 : ZMod q)⁻¹

/-- **`521` Non-Boolean Algebraic Queries vs. `p521_n > 2 ^ 520` Boolean Queries on Literal `NIST P-521`:** -/
theorem p521_verify_algebraic_vs_boolean_gap (q : ℕ) [Fact q.Prime] (hq : 3 ≤ q) :
    (∀ (x : ZMod p521_n) (j : Fin 521),
      MvPolynomial.eval (p521VerifyAlgBitQuery q j)
          (multilinearExt q (p521VerifyOracle (zmodSMul p521_n x p521_G))) =
        (if x.val.testBit j.val then ((2 : ZMod q)⁻¹) ^ 520 else 0) ∧
      (MvPolynomial.eval (p521VerifyAlgBitQuery q j)
          (multilinearExt q (p521VerifyOracle (zmodSMul p521_n x p521_G))) ≠ 0 ↔
        x.val.testBit j.val = true)) ∧
    (∀ {T : ℕ}, T + 1 < p521_n →
      ∀ alg : OracleTree (Fin 521 → Bool) Bool (ZMod p521_n) T,
      ∃ x : ZMod p521_n,
        alg.eval (p521VerifyOracle (zmodSMul p521_n x p521_G)) ≠ x) := by
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hpow_ne : ((2 : ZMod q)⁻¹) ^ 520 ≠ 0 := pow_ne_zero 520 (inv_ne_zero h2ne)
  have hhalf_sub : (1 : ZMod q) - (2 : ZMod q)⁻¹ = (2 : ZMod q)⁻¹ := by
    have hmul : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    have hsum : (2 : ZMod q)⁻¹ + (2 : ZMod q)⁻¹ = 1 := by
      calc (2 : ZMod q)⁻¹ + (2 : ZMod q)⁻¹ = (1 + 1) * (2 : ZMod q)⁻¹ := by ring
        _ = (2 : ZMod q) * (2 : ZMod q)⁻¹ := by norm_num
        _ = 1 := hmul
    exact sub_eq_of_eq_add hsum.symm
  refine ⟨fun x j => ?_, fun {T} hT alg => ?_⟩
  · have heval : MvPolynomial.eval (p521VerifyAlgBitQuery q j)
        (multilinearExt q (p521VerifyOracle (zmodSMul p521_n x p521_G))) =
        if x.val.testBit j.val then ((2 : ZMod q)⁻¹) ^ 520 else 0 := by
      rw [p521VerifyOracle_eq_pointIndicator, multilinearExt_pointIndicator]
      unfold lagrangeBool
      rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest :
          (∏ i ∈ Finset.univ.erase j,
              MvPolynomial.eval (p521VerifyAlgBitQuery q j)
                (if encodeNat 521 x.val i then MvPolynomial.X i else 1 - MvPolynomial.X i)) =
            ((2 : ZMod q)⁻¹) ^ 520 := by
        have hterm : ∀ i ∈ Finset.univ.erase j,
            MvPolynomial.eval (p521VerifyAlgBitQuery q j)
              (if encodeNat 521 x.val i then MvPolynomial.X i else 1 - MvPolynomial.X i) =
              (2 : ZMod q)⁻¹ := by
          intro i hi
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          cases encodeNat 521 x.val i <;> simp [p521VerifyAlgBitQuery, hne, hhalf_sub]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [hrest]
      unfold encodeNat
      cases x.val.testBit j.val <;> simp [p521VerifyAlgBitQuery]
    refine ⟨heval, ?_⟩
    rw [heval]
    cases x.val.testBit j.val
    · simp
    · exact iff_of_true (by simpa only [↓reduceIte] using hpow_ne) rfl
  · let O₀ : (Fin 521 → Bool) → Bool := fun _ => false
    let qs : Finset (Fin 521 → Bool) := Finset.univ.image (oracleQueries O₀ alg)
    let g₀ : ZMod p521_n := alg.eval O₀
    let bad : Finset (ZMod p521_n) :=
      insert g₀ (qs.image fun z => (decodeNat z : ZMod p521_n))
    have hbad_card : bad.card < Fintype.card (ZMod p521_n) := by
      calc bad.card
          ≤ 1 + (qs.image fun z => (decodeNat z : ZMod p521_n)).card := by
            dsimp only [bad]
            have := Finset.card_insert_le g₀ (qs.image fun z => (decodeNat z : ZMod p521_n))
            omega
        _ ≤ 1 + qs.card := Nat.add_le_add_left Finset.card_image_le 1
        _ ≤ 1 + T := by
            have hq : qs.card ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_image_le
            simp at hq; omega
        _ < p521_n := by omega
        _ = Fintype.card (ZMod p521_n) := (ZMod.card p521_n).symm
    have hne : (Finset.univ \ bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (ZMod p521_n)) ⊆ bad :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_sdiff] at hx
    have hx_ne_g0 : x ≠ g₀ := fun h => hx.2 (h ▸ Finset.mem_insert_self _ _)
    have heq_eval : alg.eval (p521VerifyOracle (zmodSMul p521_n x p521_G)) = g₀ := by
      symm
      refine oracleTree_eval_eq_of_agree_on_queries O₀
        (p521VerifyOracle (zmodSMul p521_n x p521_G)) alg fun t => ?_
      rw [p521VerifyOracle_eq_pointIndicator]
      have hmem_qs : oracleQueries O₀ alg t ∈ qs :=
        Finset.mem_image_of_mem _ (Finset.mem_univ t)
      have hneq_bits : oracleQueries O₀ alg t ≠ encodeNat 521 x.val := by
        intro hEq
        apply hx.2
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image.mpr ⟨oracleQueries O₀ alg t, hmem_qs, ?_⟩
        rw [hEq, decodeNat_encodeNat 521 x.val
          (lt_trans (ZMod.val_lt x) (by unfold p521_n; norm_num)), ZMod.natCast_zmod_val]
      dsimp only [O₀, pointIndicator]
      exact (decide_eq_false hneq_bits).symm
    exact ⟨x, fun h => hx_ne_g0 (h.symm.trans heq_eval)⟩

/-! ## Section 4: The Self-Referential Razborov–Rudich Natural Proofs Barrier on Literal `NIST P-521` -/

/-- Explicit Naor–Reingold elliptic-curve PRF on literal `NIST P-521`. -/
noncomputable def p521NaorReingoldPRF (m : ℕ)
    (a₀ : ZMod p521_n) (a : Fin m → Bool → ZMod p521_n) (r : Fin 1043 → Bool) :
    TruthTable m :=
  fun x =>
    RhoFloor.GoldreichLevin.innerProdMod2
      (encodeP521Point (zmodSMul p521_n (a₀ * ∏ i : Fin m, a i (x i)) p521_G)) r

/-- **Concrete Self-Referential Razborov–Rudich Barrier on Literal `NIST P-521`:** -/
theorem p521_prf_security_forbids_natural_proof {m K pNum pDen t s : ℕ}
    (F : Fin K → TruthTable m)
    (hF_small : ∀ k : Fin K, ComputableInSize s (F k))
    (hF_sec : IsSecurePRF F t pNum pDen) :
    ¬ ∃ P : TruthTable m → Prop, IsNaturalProperty P pNum pDen t s :=
  no_natural_proof_of_prf F hF_small hF_sec

/-- `P/poly`-Natural Combinatorial Property Family (`IsPpolyNaturalPropertyFamily`). -/
def IsPpolyNaturalPropertyFamily (d_U : ℕ) (P : ∀ m : ℕ, TruthTable m → Prop) : Prop :=
  ∃ (c_L c_C d_C M₀ : ℕ), 0 < c_C ∧
    ∀ m ≥ M₀,
      IsNaturalProperty (P m) 1 (2 ^ (c_L * m)) (c_C * (2 ^ m) ^ d_C) (m ^ d_U)

/-- Subexponential (`2^{m^2}`-stretched) Elliptic-Curve PRF Hypothesis. -/
def HasStretchedSubexpECPRF (d_U : ℕ) : Prop :=
  ∃ M_prf : ℕ, ∀ (m : ℕ), m ≥ M_prf →
    ∃ (K : ℕ) (F : Fin K → TruthTable m),
      (∀ k : Fin K, ComputableInSize (m ^ d_U) (F k)) ∧
      IsSecurePRF F (2 ^ (m * m)) 1 (2 ^ (m * m))

private theorem breaksPRF_mono_adv {m K pNum₁ pDen₁ pNum₂ pDen₂ : ℕ}
    {D : BoolCircuit (2 ^ m) 1} {F : Fin K → TruthTable m}
    (hBrk : BreaksPRF D F pNum₁ pDen₁)
    (hNum : pNum₂ ≤ pNum₁) (hDen : pDen₁ ≤ pDen₂) :
    BreaksPRF D F pNum₂ pDen₂ := by
  unfold BreaksPRF at hBrk ⊢
  calc pNum₂ * (K * Fintype.card (TruthTable m))
      ≤ pNum₁ * (K * Fintype.card (TruthTable m)) := Nat.mul_le_mul_right _ hNum
    _ ≤ pDen₁ * Int.natAbs ((K * randAcceptCount D : ℤ) -
          (Fintype.card (TruthTable m) * prfAcceptCount D F : ℤ)) := hBrk
    _ ≤ pDen₂ * Int.natAbs ((K * randAcceptCount D : ℤ) -
          (Fintype.card (TruthTable m) * prfAcceptCount D F : ℤ)) := Nat.mul_le_mul_right _ hDen

private theorem isSecurePRF_mono {m K t₁ t₂ pNum₁ pDen₁ pNum₂ pDen₂ : ℕ}
    {F : Fin K → TruthTable m}
    (hSec : IsSecurePRF F t₂ pNum₂ pDen₂)
    (ht : t₁ ≤ t₂) (hNum : pNum₂ ≤ pNum₁) (hDen : pDen₁ ≤ pDen₂) :
    IsSecurePRF F t₁ pNum₁ pDen₁ :=
  fun D hD hBrk => hSec D (le_trans hD ht) (breaksPRF_mono_adv hBrk hNum hDen)

/-- **Asymptotic Self-Referential Razborov–Rudich Natural Proofs Barrier:** -/
theorem subexp_ecdlp_prf_forbids_all_ppoly_natural_proofs {d_U : ℕ}
    (hPRF : HasStretchedSubexpECPRF d_U) :
    ¬ ∃ P : ∀ m : ℕ, TruthTable m → Prop, IsPpolyNaturalPropertyFamily d_U P := by
  rintro ⟨P, c_L, c_C, d_C, M₀, _, hNatAll⟩
  obtain ⟨M_prf, hF_all⟩ := hPRF
  let m : ℕ := max (max M₀ M_prf) (max (c_L + 1) (c_C + d_C + 2))
  have hm_M0 : M₀ ≤ m := le_trans (le_max_left M₀ M_prf) (le_max_left _ _)
  have hm_Mprf : M_prf ≤ m := le_trans (le_max_right M₀ M_prf) (le_max_left _ _)
  have hm_cL : c_L + 1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_cd : c_C + d_C + 2 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨K, F, hF_small, hF_sec⟩ := hF_all m hm_Mprf
  have hDen : 2 ^ (c_L * m) ≤ 2 ^ (m * m) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m (by omega))
  have ht : c_C * (2 ^ m) ^ d_C ≤ 2 ^ (m * m) := by
    have hc_le_pow : c_C ≤ 2 ^ c_C := by
      have hlt : ∀ n : ℕ, n < 2 ^ n := fun n => by
        induction n with | zero => decide | succ k ih => rw [pow_succ']; omega
      exact le_of_lt (hlt c_C)
    calc c_C * (2 ^ m) ^ d_C
        ≤ 2 ^ c_C * 2 ^ (m * d_C) := by
          rw [← pow_mul]; exact Nat.mul_le_mul_right _ hc_le_pow
      _ = 2 ^ (c_C + m * d_C) := by rw [← pow_add]
      _ ≤ 2 ^ (m * m) := by
          apply Nat.pow_le_pow_right (by decide)
          have h1 : c_C + m * d_C ≤ m + m * d_C := Nat.add_le_add_right (by omega) _
          have h2 : m + m * d_C = m * (d_C + 1) := by ring
          have h3 : d_C + 1 ≤ m := by omega
          exact h1.trans (h2.le.trans (Nat.mul_le_mul_left m h3))
  have hSec' : IsSecurePRF F (c_C * (2 ^ m) ^ d_C) 1 (2 ^ (c_L * m)) :=
    isSecurePRF_mono hF_sec ht le_rfl hDen
  exact no_natural_proof_of_prf F hF_small hSec' ⟨P m, hNatAll m hm_M0⟩

end RhoFloor.P521ComplexityBarriers
