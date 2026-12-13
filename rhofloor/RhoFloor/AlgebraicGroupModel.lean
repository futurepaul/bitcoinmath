module

public import RhoFloor.Secp256k1
public import RhoFloor.WeakCurveEdge
public import RhoFloor.HasseProof
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.LinearCombination

/-!
# Top Edge (Bitcoin Protocol Layer): Algebraic Group Model (AGM) for Schnorr & ECDSA on `secp256k1`

This module completes the **Top Edge (Bitcoin Protocol Layer)** of the `rhofloor` map, formalizing
tight zero-rewinding reductions from Bitcoin's two on-chain signature schemes (BIP-340 Taproot
Schnorr and Legacy/SegWit ECDSA) to `secp256k1` ECDLP in the **Algebraic Group Model** (AGM),
together with classic ECDSA cryptanalytic results and an honest representation-boundary caveat:

1. **Algebraic Group Model (`AGM`) Primitives on `Secp256k1.Subgroup` (Fuchsbauer–Kiltz–Loss,
   CRYPTO 2018):**
   * Polymorphic prime-order group AGM extraction (`AlgRepGen`, `SchnorrVerifyGen`,
     `primeOrder_agm_extract_unique`, `primeOrder_agm_schnorr_tight_dlog`,
     `primeOrder_agm_ecdsa_extract`).
   * Concrete `Secp256k1.Subgroup` algebraic representations (`AlgRep`, `AlgRepVec`),
     discrete-log linearity (`algRep_dlog_linear`, `algRepVec_dlog_linear`), signing-transcript
     collapse (`algRepVec_collapse_to_algRep`), and unique linear key extraction
     (`algRep_extract_unique`).

2. **Tight Zero-Rewinding Adaptive-ROM UF-KOA Schnorr AGM Reduction on `Secp256k1.Subgroup`:**
   * Full-point textbook verification `SchnorrVerify` and completeness (`schnorr_completeness`).
     *(Models key-only adaptive-ROM UF-KOA with `qS = 0` on full points `Q, R : Subgroup`, rather
     than x-only even-`Y` BIP-340 EUF-CMA with `qS > 0`; `algRepVec_collapse_to_algRep` supplies
     the signing-transcript collapse lemma.)*
   * Zero-forking 1-to-1 private-key extraction (`secp256k1_agm_schnorr_tight_dlog`):
     given `AlgRep Q R a b` and `SchnorrVerify Q R c s` with `c + b ≠ 0`,
     `(s - a) * (c + b)⁻¹ = x`.
   * Exact uniqueness of the single bad challenge `c = -b` (`secp256k1_agm_schnorr_bad_challenge_unique`).
   * Finite-counting tight advantage bounds (`secp256k1_agm_schnorr_exact_counting`,
     `secp256k1_agm_schnorr_advantage_bound`): at most `n` bad `(x, c)` pairs out of `n²`
     (`forgeProb ≤ extractProb + 1 / n`), generalized to any `qH` adaptive random-oracle queries
     (`secp256k1_agm_schnorr_adaptive_counting`, `secp256k1_agm_schnorr_adaptive_advantage_bound`:
     `forgeProb ≤ extractProb + qH / n`, eliminating the `O(√(qH / n))` forking-lemma loss in
     `RhoFloor.GenericFloor.secp256k1_schnorr_euf_cma`).

3. **Bitcoin Legacy / SegWit ECDSA Verification, Attacks & Nonce-Committed `ECDSA*` AGM Reduction:**
   * Exact SEC 1 / BIP-66 x-coordinate reduction `pointXModN` and verification `EcdsaVerify`
     (`secp256k1_ecdsa_verify`), plus honest completeness (`ecdsa_completeness`).
   * Classic nonce-reuse private-key extraction (`secp256k1_ecdsa_nonce_reuse_extract`):
     two signatures `(r, s₁)` and `(r, s₂)` sharing nonce `k` immediately leak both `k` and `x`.
   * BIP-62 / BIP-146 low-`s` transaction malleability (`secp256k1_ecdsa_s_malleability`,
     `secp256k1_ecdsa_s_malleability_distinct`): `(r, -s)` is always a distinct valid signature
     whenever `(r, s)` is valid.
   * Tight AGM reduction for **nonce-committed, group-output `ECDSA*`** (`z = H(R, m)`,
     `qH = 1, qS = 0`, where the adversary commits to `R = a•G + b•Q` before receiving `z` and
     `ecdsaVerifyPoint = ±R` — note that standard uncommitted Bitcoin ECDSA `z = H(m)` additionally
     requires idealizing `pointXModN` or extra conversion assumptions per FPS20):
     `secp256k1_agm_ecdsa_extract` (`(a * s - z) * (r - b * s)⁻¹ = x`), signed-fiber companion
     `secp256k1_agm_ecdsa_extract_neg`, unique bad-hash/bad-message characterization
     (`secp256k1_agm_ecdsa_bad_hash_unique`, `secp256k1_agm_ecdsa_bad_msg_unique`, plus sharpness
     witness `ecdsa_no_hash_forgery`), and finite-counting tight `1 / n` advantage bounds
     (`secp256k1_agm_ecdsa_exact_counting`, `secp256k1_agm_ecdsa_advantage_bound`).

4. **Honest AGM Transfer Caveat (`anomalous_agm_caveat` — Jaeger–Mohan, CRYPTO 2024):**
   * Links directly to `RhoFloor.WeakCurveEdge.weak_anomalous_curve_witness`: the anomalous curve
     `y² = x³ + 3x + 2` over `𝔽_5` (`#E(𝔽_5) = 5 = p`) satisfies the **exact same** abstract
     prime-order AGM Schnorr and ECDSA tight-extraction theorems (`Module (ZMod 5)`), YET
     collapses to single-division non-algebraic discrete log via `anomCurve5Iso`.
   * Formally underscores that the AGM yields tight reductions *conditional on ECDLP*, while
     non-generic bit-level hardness rests on concrete curve properties (`n ≠ p`, 254-bit embedding
     degree, cofactor `h = 1`, and the open Boolean circuit frontier).
-/

@[expose] public section

namespace RhoFloor.AlgebraicGroupModel

open RhoFloor.Secp256k1
open RhoFloor.WeakCurveEdge
open RhoFloor.HasseProof

/-! ## 1. Abstract Prime-Order AGM & Bitcoin `Secp256k1.Subgroup` AGM Primitives -/

/-! ### 1a. Polymorphic Prime-Order Group AGM Core -/

/-- An algebraic representation `R = a • g + b • Q` of a group element `R` relative to base
generator `g` and public key `Q` in a prime-order group `G` (`Module (ZMod q) G`). -/
def AlgRepGen {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g Q R : G) (a b : ZMod q) : Prop :=
  R = a • g + b • Q

/-- Schnorr verification equation `s • g = R + c • Q` in any prime-order group `G`. -/
def SchnorrVerifyGen {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g Q R : G) (c s : ZMod q) : Prop :=
  s • g = R + c • Q

/-- In a prime-order group `G` (`Module (ZMod q) G`, `q` prime), scalar multiplication by a
nonzero generator `g ≠ 0` is injective. -/
theorem primeOrder_smul_injective {q : ℕ} [Fact q.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] {g : G} (hg : g ≠ 0) :
    Function.Injective (fun x : ZMod q => x • g) := by
  intro a b hab
  dsimp only at hab
  have hsub : (a - b) • g = 0 := by
    rw [sub_smul, hab, sub_self]
  rcases smul_eq_zero.mp hsub with h0 | hg0
  · exact sub_eq_zero.mp h0
  · exact absurd hg0 hg

/-- Linearity of an algebraic representation in the discrete logarithm `x` of `Q = x • g`. -/
theorem primeOrder_agm_dlog_linear {q : ℕ} [Fact q.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] {g Q R : G} {x a b : ZMod q}
    (hQ : Q = x • g) (hRep : AlgRepGen g Q R a b) :
    R = (a + b * x) • g := by
  rw [hRep, hQ, smul_smul, ← add_smul]

/-- **Abstract prime-order AGM extraction:**
In any prime-order group `G` (`g ≠ 0`), combining `AlgRepGen g Q R a b` (`R = a • g + b • Q`)
with `R = s • g - c • Q` and `c + b ≠ 0` uniquely determines `x = (s - a) * (c + b)⁻¹`. -/
theorem primeOrder_agm_extract_unique {q : ℕ} [Fact q.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] {g Q R : G} (hg : g ≠ 0)
    {x a b s c : ZMod q}
    (hQ : Q = x • g)
    (hRep : AlgRepGen g Q R a b)
    (hEq : R = s • g - c • Q)
    (hden : c + b ≠ 0) :
    x = (s - a) * (c + b)⁻¹ := by
  have h1 : R = (a + b * x) • g := primeOrder_agm_dlog_linear hQ hRep
  have h2 : R = (s - c * x) • g := by
    rw [hEq, hQ, smul_smul, ← sub_smul]
  have hscalar : a + b * x = s - c * x :=
    primeOrder_smul_injective hg (h1.symm.trans h2)
  have hlin : (c + b) * x = s - a := by linear_combination hscalar
  calc x = x * 1 := (mul_one x).symm
    _ = x * ((c + b) * (c + b)⁻¹) := by rw [mul_inv_cancel₀ hden]
    _ = ((c + b) * x) * (c + b)⁻¹ := by ring
    _ = (s - a) * (c + b)⁻¹ := by rw [hlin]

/-- **Abstract prime-order Schnorr AGM tight extraction:**
Applies identically to every prime-order group `G` (both Bitcoin's `secp256k1` and anomalous
prime-order curves alike). -/
theorem primeOrder_agm_schnorr_tight_dlog {q : ℕ} [Fact q.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] {g Q R : G} (hg : g ≠ 0)
    {x a b c s : ZMod q}
    (hQ : Q = x • g)
    (hVer : SchnorrVerifyGen g Q R c s)
    (hRep : AlgRepGen g Q R a b)
    (hden : c + b ≠ 0) :
    (s - a) * (c + b)⁻¹ = x := by
  have hR : R = s • g - c • Q := eq_sub_of_add_eq hVer.symm
  exact (primeOrder_agm_extract_unique hg hQ hRep hR hden).symm

/-- **Abstract prime-order ECDSA AGM tight extraction:**
Applies identically to every prime-order group `G`. -/
theorem primeOrder_agm_ecdsa_extract {q : ℕ} [Fact q.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] {g Q : G} (hg : g ≠ 0)
    {x z r s a b : ZMod q}
    (hQ : Q = x • g)
    (hs : s ≠ 0)
    (hRep : AlgRepGen g Q ((z * s⁻¹) • g + (r * s⁻¹) • Q) a b)
    (hden : r - b * s ≠ 0) :
    (a * s - z) * (r - b * s)⁻¹ = x := by
  have h1 : (z * s⁻¹) • g + (r * s⁻¹) • Q = (a + b * x) • g :=
    primeOrder_agm_dlog_linear hQ hRep
  have h2 : (z * s⁻¹) • g + (r * s⁻¹) • Q = (z * s⁻¹ + r * s⁻¹ * x) • g := by
    rw [hQ, smul_smul, ← add_smul]
  have hscalar : z * s⁻¹ + r * s⁻¹ * x = a + b * x :=
    primeOrder_smul_injective hg (h2.symm.trans h1)
  have hmul : z + r * x = a * s + b * s * x := by
    have hmul' := congrArg (fun t => t * s) hscalar
    have hs1 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
    linear_combination hmul' - z * hs1 - r * x * hs1
  have hlin : (r - b * s) * x = a * s - z := by linear_combination hmul
  calc (a * s - z) * (r - b * s)⁻¹
      = ((r - b * s) * x) * (r - b * s)⁻¹ := by rw [hlin]
    _ = x * ((r - b * s) * (r - b * s)⁻¹) := by ring
    _ = x * 1 := by rw [mul_inv_cancel₀ hden]
    _ = x := mul_one x

/-! ### 1b. Concrete AGM Primitives on Bitcoin's `Secp256k1.Subgroup` -/

/-- **Algebraic Group Model (AGM) representation on Bitcoin's `secp256k1`:**
An algebraic adversary outputting group element `R ∈ Secp256k1.Subgroup` upon seeing generator
`gen` and public key `Q` must simultaneously output scalars `a, b ∈ ZMod n` explaining
`R = a • gen + b • Q`. -/
def AlgRep (Q R : Subgroup) (a b : ZMod n) : Prop :=
  R = a • gen + b • Q

/-- General multi-input AGM representation over an arbitrary finite basis of `k` previously
observed `secp256k1` group elements: `Z = ∑ i, coeffs i • basis i`. -/
def AlgRepVec {k : ℕ} (basis : Fin k → Subgroup) (Z : Subgroup) (coeffs : Fin k → ZMod n) : Prop :=
  Z = ∑ i : Fin k, coeffs i • basis i

/-- `AlgRep` is the `k = 2` specialization of `AlgRepVec` to the basis `![gen, Q]`. -/
theorem algRep_iff_algRepVec (Q R : Subgroup) (a b : ZMod n) :
    AlgRep Q R a b ↔ AlgRepVec ![gen, Q] R ![a, b] := by
  unfold AlgRep AlgRepVec
  simp [Fin.sum_univ_two]

/-- Linearity of `AlgRep` in the secret key `x`: if `Q = x • gen` and `AlgRep Q R a b`, then
`R = (a + b * x) • gen`. -/
theorem algRep_dlog_linear {Q R : Subgroup} {x a b : ZMod n}
    (hQ : Q = x • gen) (hRep : AlgRep Q R a b) :
    R = (a + b * x) • gen :=
  primeOrder_agm_dlog_linear hQ hRep

/-- Multi-input discrete-log linearity: if every basis element satisfies `basis i = dlogs i • gen`
and `AlgRepVec basis Z coeffs`, then `Z = (∑ i, coeffs i * dlogs i) • gen`. -/
theorem algRepVec_dlog_linear {k : ℕ} {basis : Fin k → Subgroup} {Z : Subgroup}
    {dlogs coeffs : Fin k → ZMod n}
    (hbasis : ∀ i, basis i = dlogs i • gen)
    (hRep : AlgRepVec basis Z coeffs) :
    Z = (∑ i : Fin k, coeffs i * dlogs i) • gen := by
  rw [hRep, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbasis i, smul_smul]

/-- **Signing-transcript collapse (Fuchsbauer–Kiltz–Loss, CRYPTO 2018):**
When an EUF-CMA reduction simulates `qS` Schnorr signing queries by setting
`R_i = s_i • gen - c_i • Q` (so each transcript point is already a known linear combination of
`gen` and `Q`), any multi-input algebraic representation
`R = a₀ • gen + b₀ • Q + ∑ i, γ i • R_i` collapses immediately into a 2-input `AlgRep Q R a' b'`
with `a' = a₀ + ∑ i, γ i * s_i` and `b' = b₀ - ∑ i, γ i * c_i`. -/
theorem algRepVec_collapse_to_algRep {qS : ℕ} {Q R : Subgroup}
    {Rs : Fin qS → Subgroup} {ss cs γ : Fin qS → ZMod n} {a₀ b₀ : ZMod n}
    (hSim : ∀ i : Fin qS, Rs i = ss i • gen - cs i • Q)
    (hRep : R = a₀ • gen + b₀ • Q + ∑ i : Fin qS, γ i • Rs i) :
    AlgRep Q R (a₀ + ∑ i : Fin qS, γ i * ss i) (b₀ - ∑ i : Fin qS, γ i * cs i) := by
  unfold AlgRep
  rw [hRep, add_smul, sub_smul, Finset.sum_smul, Finset.sum_smul]
  have hsum :
      (∑ i : Fin qS, γ i • Rs i) =
        (∑ i : Fin qS, (γ i * ss i) • gen) - (∑ i : Fin qS, (γ i * cs i) • Q) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hSim i, smul_sub, smul_smul, smul_smul]
  rw [hsum]
  abel

/-- **Unique AGM discrete-log extraction on Bitcoin's `secp256k1`:**
If `Q = x • gen`, `AlgRep Q R a b`, and `R = s • gen - c • Q` with `c + b ≠ 0`, then
`x = (s - a) * (c + b)⁻¹`. -/
theorem algRep_extract_unique {Q R : Subgroup} {x a b s c : ZMod n}
    (hQ : Q = x • gen)
    (hRep : AlgRep Q R a b)
    (hEq : R = s • gen - c • Q)
    (hden : c + b ≠ 0) :
    x = (s - a) * (c + b)⁻¹ :=
  primeOrder_agm_extract_unique gen_ne_zero hQ hRep hEq hden

/-! ## 2. Tight Zero-Rewinding BIP-340 Schnorr AGM Reduction on `Secp256k1.Subgroup` -/

/-- BIP-340 / standard Schnorr verification equation on Bitcoin's `secp256k1`:
`s • gen = R + c • Q`. -/
def SchnorrVerify (Q R : Subgroup) (c s : ZMod n) : Prop :=
  s • gen = R + c • Q

/-- Equivalent commitment-reconstruction form of Schnorr verification: `R = s • gen - c • Q`. -/
theorem schnorrVerify_iff_commit_eq (Q R : Subgroup) (c s : ZMod n) :
    SchnorrVerify Q R c s ↔ R = s • gen - c • Q := by
  unfold SchnorrVerify
  constructor
  · intro h
    exact eq_sub_of_add_eq h.symm
  · intro h
    exact eq_add_of_sub_eq h.symm

/-- **Schnorr completeness on `secp256k1`:**
An honest signature `R = k • gen`, `s = k + c * x` for secret key `x` and public key `Q = x • gen`
always satisfies `SchnorrVerify (x • gen) R c s`. -/
theorem schnorr_completeness (x k c : ZMod n) :
    SchnorrVerify (x • gen) (k • gen) c (k + c * x) := by
  unfold SchnorrVerify
  rw [add_smul, mul_smul]

/-- Explicit zero-rewinding AGM extractor for Schnorr signatures on `secp256k1`. -/
def schnorrAgmExtract (a b c s : ZMod n) : ZMod n :=
  (s - a) * (c + b)⁻¹

/-- **Tight Zero-Rewinding BIP-340 Schnorr AGM Reduction (`secp256k1`):**
Given ANY public key `Q = x • gen` and ANY valid Schnorr forgery `(R, c, s)` with AGM
representation `AlgRep Q R a b`, whenever `c + b ≠ 0` the explicit algebraic extractor recovers
the exact private key `(s - a) * (c + b)⁻¹ = x` in a **single run** with **zero rewinding** and
**zero square-root forking loss**. -/
theorem secp256k1_agm_schnorr_tight_dlog
    {Q R : Subgroup} {x a b c s : ZMod n}
    (hQ : Q = x • gen)
    (hVer : SchnorrVerify Q R c s)
    (hRep : AlgRep Q R a b)
    (hden : c + b ≠ 0) :
    (s - a) * (c + b)⁻¹ = x :=
  primeOrder_agm_schnorr_tight_dlog gen_ne_zero hQ hVer hRep hden

/-- **Unique Bad Challenge Theorem for Schnorr in the AGM:**
For any fixed algebraic commitment `(R, a, b)` with `AlgRep (x • gen) R a b`, there is **at most
one** bad challenge `c : ZMod n` (namely `c = -b`) where algebraic extraction can fail:
* For every `(c, s)`, either `c = -b` OR `SchnorrVerify (x • gen) R c s → (s - a) * (c + b)⁻¹ = x`.
* The bad challenge set `{c : ZMod n | c + b = 0}` equals `{-b}` and has exact cardinality `1`
  out of `n`. -/
theorem secp256k1_agm_schnorr_bad_challenge_unique
    (x : ZMod n) (R : Subgroup) (a b : ZMod n)
    (hRep : AlgRep (x • gen) R a b) :
    (∀ c s : ZMod n,
      c = -b ∨ (SchnorrVerify (x • gen) R c s → (s - a) * (c + b)⁻¹ = x)) ∧
    (Finset.univ.filter fun c : ZMod n => c + b = 0) = {-b} ∧
    (Finset.univ.filter fun c : ZMod n => c + b = 0).card = 1 := by
  have hfilt : (Finset.univ.filter fun c : ZMod n => c + b = 0) = {-b} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact add_eq_zero_iff_eq_neg
  refine ⟨fun c s => ?_, hfilt, by rw [hfilt, Finset.card_singleton]⟩
  by_cases hcb : c + b = 0
  · left
    exact add_eq_zero_iff_eq_neg.mp hcb
  · right
    intro hVer
    exact secp256k1_agm_schnorr_tight_dlog rfl hVer hRep hcb

/-- Single-challenge algebraic Schnorr adversary on `Secp256k1.Subgroup`: given public key `Q`,
it commits to `R = a • gen + b • Q` *before* observing the challenge `c : ZMod n`, and then
outputs response `s = respond Q c`. -/
structure SchnorrAlgAdversary where
  /-- Commitment point `R` output before seeing challenge `c`. -/
  commit : Subgroup → Subgroup
  /-- AGM coefficient `a` of `gen` in `R = a • gen + b • Q`. -/
  coeffG : Subgroup → ZMod n
  /-- AGM coefficient `b` of `Q` in `R = a • gen + b • Q`. -/
  coeffQ : Subgroup → ZMod n
  /-- Algebraic validity of the commitment. -/
  isAlg : ∀ Q : Subgroup, AlgRep Q (commit Q) (coeffG Q) (coeffQ Q)
  /-- Response scalar `s` output after seeing challenge `c`. -/
  respond : Subgroup → ZMod n → ZMod n

namespace SchnorrAlgAdversary

/-- Event that `A` produces a valid Schnorr forgery on secret key `x` and challenge `c`. -/
def forgesAt (A : SchnorrAlgAdversary) (x c : ZMod n) : Prop :=
  SchnorrVerify (x • gen) (A.commit (x • gen)) c (A.respond (x • gen) c)

/-- Single-run algebraic extractor for `A` (uses only public key `Q`, challenge `c`, and `A`'s
outputs — never the secret key `x`). -/
def extract (A : SchnorrAlgAdversary) (Q : Subgroup) (c : ZMod n) : ZMod n :=
  schnorrAgmExtract (A.coeffG Q) (A.coeffQ Q) c (A.respond Q c)

/-- All pairs `(x, c) ∈ ZMod n × ZMod n` on which `A` forges. -/
noncomputable def forgePairSet (A : SchnorrAlgAdversary) : Finset (ZMod n × ZMod n) :=
  open Classical in
  Finset.univ.filter fun xc => A.forgesAt xc.1 xc.2

/-- All pairs `(x, c) ∈ ZMod n × ZMod n` on which the algebraic extractor recovers `x`. -/
noncomputable def extractPairSet (A : SchnorrAlgAdversary) : Finset (ZMod n × ZMod n) :=
  open Classical in
  Finset.univ.filter fun xc => A.extract (xc.1 • gen) xc.2 = xc.1

/-- All pairs `(x, c) ∈ ZMod n × ZMod n` on which `A` forges *without* the extractor recovering
`x`. -/
noncomputable def badPairSet (A : SchnorrAlgAdversary) : Finset (ZMod n × ZMod n) :=
  open Classical in
  Finset.univ.filter fun xc => A.forgesAt xc.1 xc.2 ∧ A.extract (xc.1 • gen) xc.2 ≠ xc.1

end SchnorrAlgAdversary

/-- For every fixed secret key `x : ZMod n`, an algebraic Schnorr adversary can forge without
extraction on **at most 1** challenge `c : ZMod n`. -/
theorem secp256k1_agm_schnorr_bad_challenge_card_le_one
    (A : SchnorrAlgAdversary) (x : ZMod n) :
    (open Classical in
      (Finset.univ.filter fun c : ZMod n =>
        A.forgesAt x c ∧ A.extract (x • gen) c ≠ x).card) ≤ 1 := by
  classical
  have hsub :
      (Finset.univ.filter fun c : ZMod n => A.forgesAt x c ∧ A.extract (x • gen) c ≠ x) ⊆
        {-(A.coeffQ (x • gen))} := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [Finset.mem_singleton]
    rcases (secp256k1_agm_schnorr_bad_challenge_unique x (A.commit (x • gen))
      (A.coeffG (x • gen)) (A.coeffQ (x • gen)) (A.isAlg (x • gen))).1 c
      (A.respond (x • gen) c) with rfl | hExt
    · rfl
    · exact absurd (hExt hc.1) hc.2
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem card_filter_prod_graph_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α → β) (P : α × β → Prop) [DecidablePred P]
    (h : ∀ a b, P (a, b) → b = f a) :
    (Finset.univ.filter P).card ≤ Fintype.card α := by
  have hsub : Finset.univ.filter P ⊆ (Finset.univ : Finset α).image (fun a => (a, f a)) := by
    intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    refine Finset.mem_image.mpr ⟨ab.1, Finset.mem_univ _, ?_⟩
    exact Prod.ext rfl (h ab.1 ab.2 hab).symm
  calc (Finset.univ.filter P).card
      ≤ ((Finset.univ : Finset α).image (fun a => (a, f a))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset α).card := Finset.card_image_le
    _ = Fintype.card α := Finset.card_univ

private theorem card_filter_le_add_bad {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred fun a => P a ∧ ¬ Q a] :
    (Finset.univ.filter P).card ≤
      (Finset.univ.filter Q).card + (Finset.univ.filter fun a => P a ∧ ¬ Q a).card := by
  have hsub :
      Finset.univ.filter P ⊆
        (Finset.univ.filter Q) ∪ (Finset.univ.filter fun a => P a ∧ ¬ Q a) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hq : Q a
    · left; exact hq
    · right; exact ⟨ha, hq⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- **Exact Finite-Counting AGM Schnorr Bound on `secp256k1`:**
For every algebraic Schnorr adversary `A` outputting `(R, a, b)` before seeing challenge
`c : ZMod n`:
1. The number of pairs `(x, c) ∈ ZMod n × ZMod n` on which `A` forges *without* the algebraic
   extractor recovering `x` is **at most `n`** (out of `n²` total pairs).
2. Consequently, `forgePairSet.card ≤ extractPairSet.card + n`. -/
theorem secp256k1_agm_schnorr_exact_counting (A : SchnorrAlgAdversary) :
    A.badPairSet.card ≤ n ∧
    A.forgePairSet.card ≤ A.extractPairSet.card + n := by
  classical
  have hbad_le : A.badPairSet.card ≤ n := by
    unfold SchnorrAlgAdversary.badPairSet
    have hcard :=
      card_filter_prod_graph_le (fun x : ZMod n => -(A.coeffQ (x • gen)))
        (fun xc : ZMod n × ZMod n => A.forgesAt xc.1 xc.2 ∧ A.extract (xc.1 • gen) xc.2 ≠ xc.1)
        (fun x c hxc => by
          rcases (secp256k1_agm_schnorr_bad_challenge_unique x (A.commit (x • gen))
            (A.coeffG (x • gen)) (A.coeffQ (x • gen)) (A.isAlg (x • gen))).1 c
            (A.respond (x • gen) c) with hceq | hExt
          · exact hceq
          · exact absurd (hExt hxc.1) hxc.2)
    simpa only [ZMod.card] using hcard
  have hforge_le : A.forgePairSet.card ≤ A.extractPairSet.card + n := by
    have hsplit : A.forgePairSet.card ≤ A.extractPairSet.card + A.badPairSet.card := by
      unfold SchnorrAlgAdversary.forgePairSet SchnorrAlgAdversary.extractPairSet
        SchnorrAlgAdversary.badPairSet
      exact card_filter_le_add_bad
        (fun xc : ZMod n × ZMod n => A.forgesAt xc.1 xc.2)
        (fun xc : ZMod n × ZMod n => A.extract (xc.1 • gen) xc.2 = xc.1)
    exact hsplit.trans (Nat.add_le_add_left hbad_le _)
  exact ⟨hbad_le, hforge_le⟩

/-- **Tight AGM Schnorr Advantage Bound on `secp256k1` (`1 / n` additive slack):**
Over uniform `(x, c) ∈ ZMod n × ZMod n`,
$$\Pr[\text{forge}] \le \Pr[\text{extract } x] + \frac{1}{n},$$
matching Fuchsbauer–Kiltz–Loss (CRYPTO 2018) with **zero square-root loss** compared to the
`O(√(q_H / n))` Pointcheval–Stern ROM forking bound in `RhoFloor.GenericFloor`. -/
theorem secp256k1_agm_schnorr_advantage_bound (A : SchnorrAlgAdversary) :
    (A.forgePairSet.card : ℚ) / (n ^ 2 : ℚ) ≤
      (A.extractPairSet.card : ℚ) / (n ^ 2 : ℚ) + 1 / (n : ℚ) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
  have hcnt : (A.forgePairSet.card : ℚ) ≤ (A.extractPairSet.card : ℚ) + (n : ℚ) := by
    exact_mod_cast (secp256k1_agm_schnorr_exact_counting A).2
  have hdiv :
      (A.forgePairSet.card : ℚ) / ((n : ℚ) ^ 2) ≤
        ((A.extractPairSet.card : ℚ) + (n : ℚ)) / ((n : ℚ) ^ 2) :=
    div_le_div_of_nonneg_right hcnt (by positivity)
  have hrhs :
      ((A.extractPairSet.card : ℚ) + (n : ℚ)) / ((n : ℚ) ^ 2) =
        (A.extractPairSet.card : ℚ) / ((n : ℚ) ^ 2) + 1 / (n : ℚ) := by
    field_simp [hn_ne]
  simpa only [Nat.cast_pow] using hdiv.trans_eq hrhs

/-! ### 2b. Adaptive `qH`-Query Random-Oracle Schnorr AGM Tight Bound -/

/-- An adaptive `qH`-query algebraic Schnorr adversary in the AGM + Random Oracle Model:
each query `j : Fin qH` chooses its algebraic commitment `(R_j, a_j, b_j)` depending only on
public key `Q` and *strictly earlier* random-oracle challenges `c_0, …, c_{j-1}` (`causal`),
and after seeing all `qH` challenges `cs : Fin qH → ZMod n`, outputs an optional target query
index `chooseIdx Q cs : Option (Fin qH)` and response `respond Q cs : ZMod n`. -/
structure SchnorrAdaptiveAlgAdversary (qH : ℕ) where
  commit : Subgroup → Fin qH → (Fin qH → ZMod n) → Subgroup
  coeffG : Subgroup → Fin qH → (Fin qH → ZMod n) → ZMod n
  coeffQ : Subgroup → Fin qH → (Fin qH → ZMod n) → ZMod n
  /-- Causality: query `j`'s commitment & AGM coefficients depend only on challenges before `j`. -/
  causal : ∀ (Q : Subgroup) (j : Fin qH) (cs₁ cs₂ : Fin qH → ZMod n),
    (∀ i : Fin qH, i.val < j.val → cs₁ i = cs₂ i) →
    commit Q j cs₁ = commit Q j cs₂ ∧
    coeffG Q j cs₁ = coeffG Q j cs₂ ∧
    coeffQ Q j cs₁ = coeffQ Q j cs₂
  /-- AGM validity at every query `j`. -/
  isAlg : ∀ (Q : Subgroup) (j : Fin qH) (cs : Fin qH → ZMod n),
    AlgRep Q (commit Q j cs) (coeffG Q j cs) (coeffQ Q j cs)
  /-- Chosen forgery query index (or `none` to abort). -/
  chooseIdx : Subgroup → (Fin qH → ZMod n) → Option (Fin qH)
  /-- Final Schnorr response `s`. -/
  respond : Subgroup → (Fin qH → ZMod n) → ZMod n

namespace SchnorrAdaptiveAlgAdversary

/-- Event that `A` forges on key `x` and challenge transcript `cs : Fin qH → ZMod n`. -/
def forgesAt {qH : ℕ} (A : SchnorrAdaptiveAlgAdversary qH) (x : ZMod n)
    (cs : Fin qH → ZMod n) : Prop :=
  ∃ j : Fin qH,
    A.chooseIdx (x • gen) cs = some j ∧
    SchnorrVerify (x • gen) (A.commit (x • gen) j cs) (cs j) (A.respond (x • gen) cs)

/-- Zero-rewinding extractor for an adaptive `qH`-query algebraic Schnorr adversary. -/
def extract {qH : ℕ} (A : SchnorrAdaptiveAlgAdversary qH) (Q : Subgroup)
    (cs : Fin qH → ZMod n) : ZMod n :=
  match A.chooseIdx Q cs with
  | none => 0
  | some j => schnorrAgmExtract (A.coeffG Q j cs) (A.coeffQ Q j cs) (cs j) (A.respond Q cs)

/-- All challenge transcripts on which `A` forges for a fixed secret key `x`. -/
noncomputable def forgeSetAt {qH : ℕ} (A : SchnorrAdaptiveAlgAdversary qH) (x : ZMod n) :
    Finset (Fin qH → ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs => A.forgesAt x cs

/-- All challenge transcripts on which the extractor recovers `x` for a fixed secret key `x`. -/
noncomputable def extractSetAt {qH : ℕ} (A : SchnorrAdaptiveAlgAdversary qH) (x : ZMod n) :
    Finset (Fin qH → ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs => A.extract (x • gen) cs = x

/-- All challenge transcripts on which `A` forges without extraction for a fixed secret key `x`. -/
noncomputable def badSetAt {qH : ℕ} (A : SchnorrAdaptiveAlgAdversary qH) (x : ZMod n) :
    Finset (Fin qH → ZMod n) :=
  open Classical in
  Finset.univ.filter fun cs => A.forgesAt x cs ∧ A.extract (x • gen) cs ≠ x

end SchnorrAdaptiveAlgAdversary

/-- **Exact Adaptive `qH`-Query Counting Bound for Schnorr in the AGM:**
For every fixed secret key `x : ZMod n` and every adaptive `qH`-query algebraic adversary `A`,
`n * (badSetAt x).card ≤ qH * n ^ qH` (i.e., fraction `≤ qH / n` of all `n ^ qH` challenge
transcripts), and `n * (forgeSetAt x).card ≤ n * (extractSetAt x).card + qH * n ^ qH`. -/
theorem secp256k1_agm_schnorr_adaptive_counting {qH : ℕ}
    (A : SchnorrAdaptiveAlgAdversary qH) (x : ZMod n) :
    n * (A.badSetAt x).card ≤ qH * n ^ qH ∧
    n * (A.forgeSetAt x).card ≤ n * (A.extractSetAt x).card + qH * n ^ qH := by
  classical
  let hitSet : Fin qH → Finset (Fin qH → ZMod n) := fun j =>
    Finset.univ.filter fun cs => cs j = -(A.coeffQ (x • gen) j cs)
  have hbad_sub : A.badSetAt x ⊆ (Finset.univ : Finset (Fin qH)).biUnion hitSet := by
    intro cs hcs
    unfold SchnorrAdaptiveAlgAdversary.badSetAt at hcs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
    rcases hcs with ⟨⟨j, hj_idx, hj_ver⟩, hne⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (secp256k1_agm_schnorr_bad_challenge_unique x (A.commit (x • gen) j cs)
      (A.coeffG (x • gen) j cs) (A.coeffQ (x • gen) j cs) (A.isAlg (x • gen) j cs)).1
      (cs j) (A.respond (x • gen) cs) with hceq | hExt
    · exact hceq
    · exfalso
      apply hne
      unfold SchnorrAdaptiveAlgAdversary.extract
      rw [hj_idx]
      exact hExt hj_ver
  have hhit_card : ∀ j : Fin qH, n * (hitSet j).card ≤ n ^ qH := by
    intro j
    let drop : (Fin qH → ZMod n) → ({i : Fin qH // i ≠ j} → ZMod n) :=
      fun cs i => cs i.1
    have hinj : Set.InjOn drop (hitSet j : Set (Fin qH → ZMod n)) := by
      intro cs₁ h₁ cs₂ h₂ hdrop
      simp only [Finset.mem_coe, hitSet, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hne_eq : ∀ i : Fin qH, i ≠ j → cs₁ i = cs₂ i := fun i hij =>
        congrFun hdrop ⟨i, hij⟩
      have hlt_eq : ∀ i : Fin qH, i.val < j.val → cs₁ i = cs₂ i := by
        intro i hlt
        exact hne_eq i (fun h => by subst h; omega)
      have hcoeff := (A.causal (x • gen) j cs₁ cs₂ hlt_eq).2.2
      funext i
      by_cases hij : i = j
      · subst hij
        rw [h₁, h₂, hcoeff]
      · exact hne_eq i hij
    have hle_drop : (hitSet j).card ≤ Fintype.card ({i : Fin qH // i ≠ j} → ZMod n) := by
      calc (hitSet j).card
          = ((hitSet j).image drop).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset ({i : Fin qH // i ≠ j} → ZMod n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card ({i : Fin qH // i ≠ j} → ZMod n) := Finset.card_univ
    have hsub_card : Fintype.card {i : Fin qH // i ≠ j} = qH - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hpi_card : Fintype.card ({i : Fin qH // i ≠ j} → ZMod n) = n ^ (qH - 1) := by
      rw [Fintype.card_fun, ZMod.card, hsub_card]
    have hqH_pos : 1 ≤ qH := by have := j.isLt; omega
    calc n * (hitSet j).card
        ≤ n * n ^ (qH - 1) := Nat.mul_le_mul_left n (hle_drop.trans_eq hpi_card)
      _ = n ^ (qH - 1 + 1) := by rw [pow_succ, mul_comm]
      _ = n ^ qH := by rw [Nat.sub_add_cancel hqH_pos]
  have hbad_le : n * (A.badSetAt x).card ≤ qH * n ^ qH := by
    calc n * (A.badSetAt x).card
        ≤ n * ((Finset.univ : Finset (Fin qH)).biUnion hitSet).card :=
          Nat.mul_le_mul_left n (Finset.card_le_card hbad_sub)
      _ ≤ n * ∑ j : Fin qH, (hitSet j).card :=
          Nat.mul_le_mul_left n Finset.card_biUnion_le
      _ = ∑ j : Fin qH, n * (hitSet j).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin qH, n ^ qH := Finset.sum_le_sum (fun j _ => hhit_card j)
      _ = qH * n ^ qH := by simp
  have hforge_sub : A.forgeSetAt x ⊆ A.extractSetAt x ∪ A.badSetAt x := by
    intro cs hcs
    unfold SchnorrAdaptiveAlgAdversary.forgeSetAt at hcs
    unfold SchnorrAdaptiveAlgAdversary.extractSetAt SchnorrAdaptiveAlgAdversary.badSetAt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hExt : A.extract (x • gen) cs = x
    · left; exact hExt
    · right; exact ⟨hcs, hExt⟩
  have hforge_le : n * (A.forgeSetAt x).card ≤ n * (A.extractSetAt x).card + qH * n ^ qH := by
    have h1 : (A.forgeSetAt x).card ≤ (A.extractSetAt x).card + (A.badSetAt x).card :=
      (Finset.card_le_card hforge_sub).trans (Finset.card_union_le _ _)
    have h2 : n * (A.forgeSetAt x).card ≤
        n * (A.extractSetAt x).card + n * (A.badSetAt x).card := by
      calc n * (A.forgeSetAt x).card
          ≤ n * ((A.extractSetAt x).card + (A.badSetAt x).card) := Nat.mul_le_mul_left n h1
        _ = n * (A.extractSetAt x).card + n * (A.badSetAt x).card := Nat.mul_add _ _ _
    exact h2.trans (Nat.add_le_add_left hbad_le _)
  exact ⟨hbad_le, hforge_le⟩

/-- **Tight Adaptive `qH`-Query AGM Schnorr Advantage Bound on `secp256k1` (`qH / n` slack):**
For EVERY key `x : ZMod n` and EVERY adaptive `qH`-query algebraic adversary `A`,
$$\Pr_{cs}[\text{forge}] \le \Pr_{cs}[\text{extract } x] + \frac{q_H}{n},$$
achieving tight linear-in-`qH` additive slack with **zero rewinding** and **zero `√qH` loss**. -/
theorem secp256k1_agm_schnorr_adaptive_advantage_bound {qH : ℕ}
    (A : SchnorrAdaptiveAlgAdversary qH) (x : ZMod n) :
    ((A.forgeSetAt x).card : ℚ) / (n ^ qH : ℚ) ≤
      ((A.extractSetAt x).card : ℚ) / (n ^ qH : ℚ) + (qH : ℚ) / (n : ℚ) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
  have hpow_pos : (0 : ℚ) < (n : ℚ) ^ qH := pow_pos hn_pos qH
  have hpow_ne : (n : ℚ) ^ qH ≠ 0 := ne_of_gt hpow_pos
  have hcnt :
      (n : ℚ) * ((A.forgeSetAt x).card : ℚ) ≤
        (n : ℚ) * ((A.extractSetAt x).card : ℚ) + (qH : ℚ) * (n : ℚ) ^ qH := by
    exact_mod_cast (secp256k1_agm_schnorr_adaptive_counting A x).2
  have hden_pos : (0 : ℚ) < (n : ℚ) * (n : ℚ) ^ qH := mul_pos hn_pos hpow_pos
  have hdiv := div_le_div_of_nonneg_right hcnt (le_of_lt hden_pos)
  have hlhs :
      (n : ℚ) * ((A.forgeSetAt x).card : ℚ) / ((n : ℚ) * (n : ℚ) ^ qH) =
        ((A.forgeSetAt x).card : ℚ) / ((n : ℚ) ^ qH) := by
    field_simp [hn_ne, hpow_ne]
  have hrhs :
      ((n : ℚ) * ((A.extractSetAt x).card : ℚ) + (qH : ℚ) * (n : ℚ) ^ qH) /
          ((n : ℚ) * (n : ℚ) ^ qH) =
        ((A.extractSetAt x).card : ℚ) / ((n : ℚ) ^ qH) + (qH : ℚ) / (n : ℚ) := by
    field_simp [hn_ne, hpow_ne]
  rw [hlhs, hrhs] at hdiv
  simpa only [Nat.cast_pow] using hdiv

/-! ## 3. Bitcoin Legacy / SegWit ECDSA on `Secp256k1.Subgroup` -/

/-- **SEC 1 / BIP-66 ECDSA `x`-coordinate projection `R.x mod n`:**
Maps the point at infinity `0` to `0 : ZMod n`, and an affine point `(x, y)` on `secp256k1`
to `((x.val : ℕ) : ZMod n)`. -/
def pointXModN (P : Subgroup) : ZMod n :=
  match P.1 with
  | .zero => 0
  | .some x _ _ => (x.val : ZMod n)

@[simp]
theorem pointXModN_zero : pointXModN (0 : Subgroup) = 0 := rfl

/-- Negating a point on `secp256k1` preserves its affine `X`-coordinate and hence `pointXModN`. -/
theorem pointXModN_neg (P : Subgroup) : pointXModN (-P) = pointXModN P := by
  unfold pointXModN
  change
    (match -P.1 with
      | .zero => (0 : ZMod n)
      | .some x _ _ => (x.val : ZMod n)) =
    (match P.1 with
      | .zero => (0 : ZMod n)
      | .some x _ _ => (x.val : ZMod n))
  cases hP : P.1 with
  | zero =>
    change
      (match -(0 : affCurve.Point) with
        | .zero => (0 : ZMod n)
        | .some x _ _ => (x.val : ZMod n)) = 0
    rw [neg_zero]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]

/-- On `secp256k1` (`y² = x³ + 7`), any two affine points with the same `X`-coordinate are either
equal or negatives of each other. -/
theorem secp256k1_eq_or_eq_neg_of_x_eq {P₁ P₂ : Subgroup}
    {x y₁ y₂ : ZMod p}
    {h₁ : affCurve.Nonsingular x y₁} {h₂ : affCurve.Nonsingular x y₂}
    (hP₁ : P₁.1 = .some x y₁ h₁) (hP₂ : P₂.1 = .some x y₂ h₂) :
    P₁ = P₂ ∨ P₁ = -P₂ := by
  rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with heq | hneg
  · left
    apply Subtype.ext
    rw [hP₁, hP₂]
    subst heq
    rfl
  · right
    apply Subtype.ext
    change P₁.1 = -P₂.1
    rw [hP₁, hP₂, WeierstrassCurve.Affine.Point.neg_some]
    subst hneg
    rfl

/-- Verification curve point `R_ver = (z * s⁻¹) • gen + (r * s⁻¹) • Q` reconstructed by Bitcoin's
ECDSA verifier. -/
def ecdsaVerifyPoint (Q : Subgroup) (z r s : ZMod n) : Subgroup :=
  (z * s⁻¹) • gen + (r * s⁻¹) • Q

/-- **Bitcoin Legacy / SegWit ECDSA verification predicate on `Secp256k1.Subgroup`:**
`(r, s)` is a valid ECDSA signature on message hash `z : ZMod n` under public key `Q` iff
`r ≠ 0`, `s ≠ 0`, and `pointXModN ((z * s⁻¹) • gen + (r * s⁻¹) • Q) = r`. -/
def EcdsaVerify (Q : Subgroup) (z r s : ZMod n) : Prop :=
  r ≠ 0 ∧ s ≠ 0 ∧ pointXModN ((z * s⁻¹) • gen + (r * s⁻¹) • Q) = r

/-- Alias matching the `secp256k1_ecdsa_*` theorem naming convention. -/
abbrev secp256k1_ecdsa_verify := EcdsaVerify

/-- **ECDSA Completeness on Bitcoin's `secp256k1`:**
For any secret key `x`, message hash `z`, and nonzero nonce `k ≠ 0` with `R = k • gen`,
`r = pointXModN R ≠ 0`, and `s = k⁻¹ * (z + r * x) ≠ 0`, the signature `(r, s)` passes
`EcdsaVerify (x • gen) z r s`. -/
theorem ecdsa_completeness
    (x k z : ZMod n) (hk : k ≠ 0)
    (R : Subgroup) (hR : R = k • gen)
    (r : ZMod n) (hr_def : r = pointXModN R) (hr : r ≠ 0)
    (s : ZMod n) (hs_def : s = k⁻¹ * (z + r * x)) (hs : s ≠ 0) :
    EcdsaVerify (x • gen) z r s := by
  refine ⟨hr, hs, ?_⟩
  have hks : k * s = z + r * x := by
    rw [hs_def, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  have hk_eq : z * s⁻¹ + r * s⁻¹ * x = k := by
    calc z * s⁻¹ + r * s⁻¹ * x
        = (z + r * x) * s⁻¹ := by ring
      _ = (k * s) * s⁻¹ := by rw [hks]
      _ = k * (s * s⁻¹) := by ring
      _ = k * 1 := by rw [mul_inv_cancel₀ hs]
      _ = k := mul_one k
  have hpt : (z * s⁻¹) • gen + (r * s⁻¹) • (x • gen) = R := by
    rw [smul_smul, ← add_smul, hk_eq, hR]
  rw [hpt, hr_def]

/-- **Classic ECDSA Nonce-Reuse Private-Key Extraction on Bitcoin's `secp256k1`:**
If two ECDSA signatures `(r, s₁)` on message hash `z₁` and `(r, s₂)` on message hash `z₂` reuse
the same nonce `k ≠ 0` (`s₁ = k⁻¹ * (z₁ + r * x)` and `s₂ = k⁻¹ * (z₂ + r * x)`) with `r ≠ 0`
and `s₁ ≠ s₂`, then BOTH the ephemeral nonce `k` AND the Bitcoin private key `x` are immediately
recovered in closed form:
* `k = (z₁ - z₂) * (s₁ - s₂)⁻¹`, and
* `x = (s₂ * z₁ - s₁ * z₂) * (r * (s₁ - s₂))⁻¹`. -/
theorem secp256k1_ecdsa_nonce_reuse_extract
    {x k r z₁ z₂ s₁ s₂ : ZMod n}
    (hk : k ≠ 0) (hr : r ≠ 0)
    (hs₁ : s₁ = k⁻¹ * (z₁ + r * x))
    (hs₂ : s₂ = k⁻¹ * (z₂ + r * x))
    (hne : s₁ ≠ s₂) :
    k = (z₁ - z₂) * (s₁ - s₂)⁻¹ ∧
    x = (s₂ * z₁ - s₁ * z₂) * (r * (s₁ - s₂))⁻¹ := by
  have hks₁ : k * s₁ = z₁ + r * x := by
    rw [hs₁, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  have hks₂ : k * s₂ = z₂ + r * x := by
    rw [hs₂, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  have hsub_ne : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne
  have hden_ne : r * (s₁ - s₂) ≠ 0 := mul_ne_zero hr hsub_ne
  have hk_lin : k * (s₁ - s₂) = z₁ - z₂ := by linear_combination hks₁ - hks₂
  have hx_lin : r * (s₁ - s₂) * x = s₂ * z₁ - s₁ * z₂ := by
    linear_combination s₂ * hks₁ - s₁ * hks₂
  constructor
  · calc k = k * 1 := (mul_one k).symm
      _ = k * ((s₁ - s₂) * (s₁ - s₂)⁻¹) := by rw [mul_inv_cancel₀ hsub_ne]
      _ = (k * (s₁ - s₂)) * (s₁ - s₂)⁻¹ := by ring
      _ = (z₁ - z₂) * (s₁ - s₂)⁻¹ := by rw [hk_lin]
  · calc x = x * 1 := (mul_one x).symm
      _ = x * ((r * (s₁ - s₂)) * (r * (s₁ - s₂))⁻¹) := by rw [mul_inv_cancel₀ hden_ne]
      _ = (r * (s₁ - s₂) * x) * (r * (s₁ - s₂))⁻¹ := by ring
      _ = (s₂ * z₁ - s₁ * z₂) * (r * (s₁ - s₂))⁻¹ := by rw [hx_lin]

private theorem two_ne_zero_zmod_n : (2 : ZMod n) ≠ 0 := by
  intro h
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 2 < n := by decide
  omega

/-- **Bitcoin BIP-62 / BIP-146 ECDSA `s`-Malleability:**
Whenever `(r, s)` is a valid ECDSA signature on message hash `z` under public key `Q`, the
negated-`s` signature `(r, -s)` is ALSO valid, because negating `s` negates the verification
point `R_ver ↦ -R_ver`, which preserves the affine `X`-coordinate on `y² = x³ + 7`. -/
theorem secp256k1_ecdsa_s_malleability
    {Q : Subgroup} {z r s : ZMod n}
    (hVer : EcdsaVerify Q z r s) :
    EcdsaVerify Q z r (-s) := by
  rcases hVer with ⟨hr, hs, hX⟩
  refine ⟨hr, neg_ne_zero.mpr hs, ?_⟩
  have hneg_pt :
      (z * (-s)⁻¹) • gen + (r * (-s)⁻¹) • Q =
        -((z * s⁻¹) • gen + (r * s⁻¹) • Q) := by
    rw [inv_neg, mul_neg, mul_neg, neg_smul, neg_smul, neg_add]
  rw [hneg_pt, pointXModN_neg, hX]

/-- Stronger form of BIP-62 / BIP-146 malleability: because `secp256k1` has odd prime order `n`,
`(r, -s)` is strictly distinct from `(r, s)` (`-s ≠ s`). -/
theorem secp256k1_ecdsa_s_malleability_distinct
    {Q : Subgroup} {z r s : ZMod n}
    (hVer : EcdsaVerify Q z r s) :
    -s ≠ s ∧ EcdsaVerify Q z r (-s) := by
  refine ⟨?_, secp256k1_ecdsa_s_malleability hVer⟩
  intro heq
  have h2s : (2 : ZMod n) * s = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp h2s with h2 | hs0
  · exact two_ne_zero_zmod_n h2
  · exact hVer.2.1 hs0

/-- **Sharpness witness (ECDSA Key-Only / Chosen-Hash Forgery):**
Without hashing `z = H(m)`, ANY attacker who does not know `x` can pick arbitrary `a : ZMod n`
and `b ≠ 0`, form `R = a • gen + b • Q`, set `r = pointXModN R`, `s = r * b⁻¹`, and
`z = a * r * b⁻¹`, obtaining a valid ECDSA signature `(r, s)` on message hash `z` with
`ecdsaVerifyPoint Q z r s = R` and `r - b * s = 0` — demonstrating that the bad hash
`z = a * r * b⁻¹` in `secp256k1_agm_ecdsa_bad_msg_unique` is exact and unavoidable without
a random oracle / preimage-resistant hash function. -/
theorem ecdsa_no_hash_forgery (Q : Subgroup) (a b : ZMod n) (hb : b ≠ 0)
    (hr : pointXModN (a • gen + b • Q) ≠ 0) :
    let r := pointXModN (a • gen + b • Q)
    let s := r * b⁻¹
    let z := a * r * b⁻¹
    EcdsaVerify Q z r s ∧
    ecdsaVerifyPoint Q z r s = a • gen + b • Q ∧
    r - b * s = 0 := by
  intro r s z
  have hs : s ≠ 0 := mul_ne_zero hr (inv_ne_zero hb)
  have hzs : z * s⁻¹ = a := by
    dsimp only [z, s]
    have : a * r * b⁻¹ * (r * b⁻¹)⁻¹ = a * ((r * b⁻¹) * (r * b⁻¹)⁻¹) := by ring
    rw [this, mul_inv_cancel₀ hs, mul_one]
  have hrs : r * s⁻¹ = b := by
    dsimp only [s]
    rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  have hpt : ecdsaVerifyPoint Q z r s = a • gen + b • Q := by
    unfold ecdsaVerifyPoint
    rw [hzs, hrs]
  refine ⟨⟨hr, hs, ?_⟩, hpt, ?_⟩
  · change pointXModN (ecdsaVerifyPoint Q z r s) = r
    rw [hpt]
  · dsimp only [s]
    calc r - b * (r * b⁻¹) = r - r * (b * b⁻¹) := by ring
      _ = r - r * 1 := by rw [mul_inv_cancel₀ hb]
      _ = 0 := by ring

/-- Explicit zero-rewinding AGM extractor for ECDSA signatures on `secp256k1`. -/
def ecdsaAgmExtract (z r s a b : ZMod n) : ZMod n :=
  (a * s - z) * (r - b * s)⁻¹

/-- **Tight AGM ECDSA Reduction on Bitcoin's `secp256k1` (Fuchsbauer–Plouviez–Seurin, CRYPTO 2020):**
Given public key `Q = x • gen` and ANY valid ECDSA forgery `(r, s)` on message hash `z`
(`EcdsaVerify Q z r s`), if the algebraic adversary outputs a representation
`AlgRep Q R_ver a b` of the verification point `R_ver = (z * s⁻¹) • gen + (r * s⁻¹) • Q` with
`r - b * s ≠ 0`, then `(a * s - z) * (r - b * s)⁻¹ = x` recovers the exact private key `x` with
**zero rewinding**. -/
theorem secp256k1_agm_ecdsa_extract
    {Q : Subgroup} {x z r s a b : ZMod n}
    (hQ : Q = x • gen)
    (hVer : EcdsaVerify Q z r s)
    (hRep : AlgRep Q ((z * s⁻¹) • gen + (r * s⁻¹) • Q) a b)
    (hden : r - b * s ≠ 0) :
    (a * s - z) * (r - b * s)⁻¹ = x :=
  primeOrder_agm_ecdsa_extract gen_ne_zero hQ hVer.2.1 hRep hden

/-- Signed-fiber companion to `secp256k1_agm_ecdsa_extract`: when the adversary's algebraic
commitment `R` (`AlgRep Q R a b`) matches the negated verification point `R_ver = -R` (the
other point on `y² = x³ + 7` sharing `R.x`), we have `AlgRep Q R_ver (-a) (-b)`, so
`((-a) * s - z) * (r + b * s)⁻¹ = x` whenever `r + b * s ≠ 0`. -/
theorem secp256k1_agm_ecdsa_extract_neg
    {Q R : Subgroup} {x z r s a b : ZMod n}
    (hQ : Q = x • gen)
    (hVer : EcdsaVerify Q z r s)
    (hRep : AlgRep Q R a b)
    (hRneg : (z * s⁻¹) • gen + (r * s⁻¹) • Q = -R)
    (hden : r + b * s ≠ 0) :
    ((-a) * s - z) * (r + b * s)⁻¹ = x := by
  have hRepNeg : AlgRep Q ((z * s⁻¹) • gen + (r * s⁻¹) • Q) (-a) (-b) := by
    unfold AlgRep at hRep ⊢
    rw [hRneg, hRep, neg_add, neg_smul, neg_smul]
  have hden' : r - (-b) * s ≠ 0 := by
    have : r - (-b) * s = r + b * s := by ring
    rwa [this]
  have hExt := secp256k1_agm_ecdsa_extract hQ hVer hRepNeg hden'
  have hden_eq : r - (-b) * s = r + b * s := by ring
  rwa [hden_eq] at hExt

/-- **Unique Bad-Hash / Bad-Coefficient Characterization for AGM ECDSA:**
For any fixed `(r, s, a, b)` with `r ≠ 0` and `s ≠ 0`:
1. The extraction denominator vanishes iff `b = r * s⁻¹` (at most **one** bad `b`).
2. Whenever `AlgRep (x • gen) ((z * s⁻¹) • gen + (r * s⁻¹) • (x • gen)) a b` and `r - b * s = 0`,
   the message hash `z` is uniquely forced to `z = a * s` (equivalently `a = z * s⁻¹`), and
   `b ≠ 0` with `z = a * r * b⁻¹`.
3. The set `{z : ZMod n | z = a * s}` has exact cardinality `1` out of `n`. -/
theorem secp256k1_agm_ecdsa_bad_hash_unique
    (x z r s a b : ZMod n) (hr : r ≠ 0) (hs : s ≠ 0)
    (hRep : AlgRep (x • gen) ((z * s⁻¹) • gen + (r * s⁻¹) • (x • gen)) a b) :
    (r - b * s = 0 ↔ b = r * s⁻¹) ∧
    (r - b * s = 0 → z = a * s ∧ a = z * s⁻¹ ∧ b ≠ 0 ∧ z = a * r * b⁻¹) ∧
    (Finset.univ.filter fun z' : ZMod n => z' = a * s).card = 1 := by
  have hiff : r - b * s = 0 ↔ b = r * s⁻¹ := by
    constructor
    · intro h0
      have hrb : b * s = r := by linear_combination -h0
      calc b = b * 1 := (mul_one b).symm
        _ = b * (s * s⁻¹) := by rw [mul_inv_cancel₀ hs]
        _ = (b * s) * s⁻¹ := by ring
        _ = r * s⁻¹ := by rw [hrb]
    · intro hb
      rw [hb]
      calc r - r * s⁻¹ * s = r - r * (s⁻¹ * s) := by ring
        _ = r - r * 1 := by rw [inv_mul_cancel₀ hs]
        _ = 0 := by ring
  have h1 : (z * s⁻¹) • gen + (r * s⁻¹) • (x • gen) = (a + b * x) • gen :=
    algRep_dlog_linear rfl hRep
  have h2 : (z * s⁻¹) • gen + (r * s⁻¹) • (x • gen) = (z * s⁻¹ + r * s⁻¹ * x) • gen := by
    rw [smul_smul, ← add_smul]
  have hscalar : z * s⁻¹ + r * s⁻¹ * x = a + b * x :=
    smul_gen_bijective.injective (h2.symm.trans h1)
  have hmul : z + r * x = a * s + b * s * x := by
    have hmul' := congrArg (fun t => t * s) hscalar
    have hs1 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
    linear_combination hmul' - z * hs1 - r * x * hs1
  have hcard : (Finset.univ.filter fun z' : ZMod n => z' = a * s).card = 1 := by
    have hfilt : (Finset.univ.filter fun z' : ZMod n => z' = a * s) = {a * s} := by
      ext z'
      simp
    rw [hfilt, Finset.card_singleton]
  refine ⟨hiff, ?_, hcard⟩
  intro h0
  have hz_eq : z = a * s := by linear_combination hmul - x * h0
  have ha_eq : a = z * s⁻¹ := by
    calc a = a * 1 := (mul_one a).symm
      _ = a * (s * s⁻¹) := by rw [mul_inv_cancel₀ hs]
      _ = (a * s) * s⁻¹ := by ring
      _ = z * s⁻¹ := by rw [← hz_eq]
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_mul, sub_zero] at h0
    exact hr h0
  have hs_eq : s = r * b⁻¹ := by
    have hrb : b * s = r := by linear_combination -h0
    calc s = 1 * s := (one_mul s).symm
      _ = (b⁻¹ * b) * s := by rw [inv_mul_cancel₀ hb_ne]
      _ = b⁻¹ * (b * s) := by ring
      _ = b⁻¹ * r := by rw [hrb]
      _ = r * b⁻¹ := mul_comm _ _
  have hzarb : z = a * r * b⁻¹ := by
    rw [hz_eq, hs_eq]
    ring
  exact ⟨hz_eq, ha_eq, hb_ne, hzarb⟩

/-- **Unique Bad Message Hash Theorem for Pre-Committed AGM ECDSA (`≤ 1` out of `n`):**
Fix ANY secret key `x : ZMod n` and ANY algebraic commitment `(R, a, b)` with
`AlgRep (x • gen) R a b` and `r := pointXModN R ≠ 0` *before* observing the random-oracle
message hash `z : ZMod n`:
* Even allowing BOTH points in the affine `X`-coordinate fiber (`R_ver = R` OR `R_ver = -R`) and
  ANY response scalar `s : ZMod n`, if extraction fails then necessarily `b ≠ 0` AND
  `z = a * r * b⁻¹` (the **exact same** single bad message hash for both signs `+R` and `-R`!).
* Consequently, the set of bad message hashes `z : ZMod n` has cardinality **at most `1`**
  (and `0` when `b = 0`). -/
theorem secp256k1_agm_ecdsa_bad_msg_unique
    (x : ZMod n) (R : Subgroup) (a b : ZMod n)
    (hRep : AlgRep (x • gen) R a b)
    (hr : pointXModN R ≠ 0) :
    let r := pointXModN R
    (∀ z s : ZMod n,
      (EcdsaVerify (x • gen) z r s ∧
        ((ecdsaVerifyPoint (x • gen) z r s = R ∧ r - b * s = 0) ∨
         (ecdsaVerifyPoint (x • gen) z r s = -R ∧ r + b * s = 0))) →
      b ≠ 0 ∧ z = a * r * b⁻¹) ∧
    (open Classical in
      (Finset.univ.filter fun z : ZMod n =>
        ∃ s : ZMod n, EcdsaVerify (x • gen) z r s ∧
          ((ecdsaVerifyPoint (x • gen) z r s = R ∧ r - b * s = 0) ∨
           (ecdsaVerifyPoint (x • gen) z r s = -R ∧ r + b * s = 0))).card ≤ 1) := by
  intro r
  have hchar :
      ∀ z s : ZMod n,
        (EcdsaVerify (x • gen) z r s ∧
          ((ecdsaVerifyPoint (x • gen) z r s = R ∧ r - b * s = 0) ∨
           (ecdsaVerifyPoint (x • gen) z r s = -R ∧ r + b * s = 0))) →
        b ≠ 0 ∧ z = a * r * b⁻¹ := by
    rintro z s ⟨hVer, ⟨hReq, h0⟩ | ⟨hRneg, h0⟩⟩
    · have hRep' : AlgRep (x • gen) ((z * s⁻¹) • gen + (r * s⁻¹) • (x • gen)) a b := by
        change AlgRep (x • gen) (ecdsaVerifyPoint (x • gen) z r s) a b
        rwa [hReq]
      have hbad := (secp256k1_agm_ecdsa_bad_hash_unique x z r s a b hr hVer.2.1 hRep').2.1 h0
      exact ⟨hbad.2.2.1, hbad.2.2.2⟩
    · have hRepNeg : AlgRep (x • gen) ((z * s⁻¹) • gen + (r * s⁻¹) • (x • gen)) (-a) (-b) := by
        change AlgRep (x • gen) (ecdsaVerifyPoint (x • gen) z r s) (-a) (-b)
        unfold AlgRep at hRep ⊢
        rw [hRneg, hRep, neg_add, neg_smul, neg_smul]
      have h0' : r - (-b) * s = 0 := by linear_combination h0
      have hbad :=
        (secp256k1_agm_ecdsa_bad_hash_unique x z r s (-a) (-b) hr hVer.2.1 hRepNeg).2.1 h0'
      refine ⟨neg_ne_zero.mp hbad.2.2.1, ?_⟩
      rw [hbad.2.2.2, inv_neg]
      ring
  refine ⟨hchar, ?_⟩
  classical
  have hsub :
      (Finset.univ.filter fun z : ZMod n =>
        ∃ s : ZMod n, EcdsaVerify (x • gen) z r s ∧
          ((ecdsaVerifyPoint (x • gen) z r s = R ∧ r - b * s = 0) ∨
           (ecdsaVerifyPoint (x • gen) z r s = -R ∧ r + b * s = 0))) ⊆
        {a * r * b⁻¹} := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨s, hs⟩
    simp only [Finset.mem_singleton]
    exact (hchar z s hs).2
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Pre-committed algebraic ECDSA adversary on `Secp256k1.Subgroup`: given public key `Q`,
it commits to `R = a • gen + b • Q` *before* observing the message hash `z : ZMod n`, and
after seeing `z` outputs `s = respond Q z` attempting an ECDSA forgery with `r = pointXModN R`
and `R_ver ∈ {R, -R}`. -/
structure EcdsaAlgAdversary where
  commit : Subgroup → Subgroup
  coeffG : Subgroup → ZMod n
  coeffQ : Subgroup → ZMod n
  isAlg : ∀ Q : Subgroup, AlgRep Q (commit Q) (coeffG Q) (coeffQ Q)
  respond : Subgroup → ZMod n → ZMod n

namespace EcdsaAlgAdversary

/-- Event that `A` produces a valid ECDSA forgery matching its algebraic commitment fiber
`R_ver ∈ {R, -R}` on secret key `x` and message hash `z`. -/
def forgesAt (A : EcdsaAlgAdversary) (x z : ZMod n) : Prop :=
  let Q := x • gen
  let R := A.commit Q
  let r := pointXModN R
  let s := A.respond Q z
  EcdsaVerify Q z r s ∧
    (ecdsaVerifyPoint Q z r s = R ∨ ecdsaVerifyPoint Q z r s = -R)

/-- Single-run two-sign algebraic ECDSA extractor for `A` (uses only public key `Q`, hash `z`,
and `A`'s outputs — never `x`): tries the `+R` formula `(a * s - z) * (r - b * s)⁻¹`, verifies
against `Q`, and falls back to the `-R` formula `((-a) * s - z) * (r + b * s)⁻¹`. -/
noncomputable def extract (A : EcdsaAlgAdversary) (Q : Subgroup) (z : ZMod n) : ZMod n :=
  open Classical in
  let r := pointXModN (A.commit Q)
  let s := A.respond Q z
  let a := A.coeffG Q
  let b := A.coeffQ Q
  let xPos := ecdsaAgmExtract z r s a b
  if xPos • gen = Q then xPos else ecdsaAgmExtract z r s (-a) (-b)

/-- All pairs `(x, z) ∈ ZMod n × ZMod n` on which `A` forges. -/
noncomputable def forgePairSet (A : EcdsaAlgAdversary) : Finset (ZMod n × ZMod n) :=
  open Classical in
  Finset.univ.filter fun xz => A.forgesAt xz.1 xz.2

/-- All pairs `(x, z) ∈ ZMod n × ZMod n` on which the algebraic extractor recovers `x`. -/
noncomputable def extractPairSet (A : EcdsaAlgAdversary) : Finset (ZMod n × ZMod n) :=
  open Classical in
  Finset.univ.filter fun xz => A.extract (xz.1 • gen) xz.2 = xz.1

/-- All pairs `(x, z) ∈ ZMod n × ZMod n` on which `A` forges *without* extraction recovering `x`. -/
noncomputable def badPairSet (A : EcdsaAlgAdversary) : Finset (ZMod n × ZMod n) :=
  open Classical in
  Finset.univ.filter fun xz => A.forgesAt xz.1 xz.2 ∧ A.extract (xz.1 • gen) xz.2 ≠ xz.1

end EcdsaAlgAdversary

/-- **Exact Finite-Counting AGM ECDSA Bound on `secp256k1`:**
For every algebraic ECDSA adversary `A` committing to `(R, a, b)` before seeing message hash
`z : ZMod n`:
1. The number of pairs `(x, z) ∈ ZMod n × ZMod n` on which `A` forges (matching `R_ver = ±R`)
   *without* the algebraic extractor recovering `x` is **at most `n`** (out of `n²` total pairs).
2. Consequently, `forgePairSet.card ≤ extractPairSet.card + n`. -/
theorem secp256k1_agm_ecdsa_exact_counting (A : EcdsaAlgAdversary) :
    A.badPairSet.card ≤ n ∧
    A.forgePairSet.card ≤ A.extractPairSet.card + n := by
  classical
  let badHash : ZMod n → ZMod n := fun x =>
    A.coeffG (x • gen) * pointXModN (A.commit (x • gen)) * (A.coeffQ (x • gen))⁻¹
  have hbad_char :
      ∀ x z : ZMod n, A.forgesAt x z ∧ A.extract (x • gen) z ≠ x → z = badHash x := by
    rintro x z ⟨⟨hVer, hRcase⟩, hne⟩
    set Q := x • gen
    set R := A.commit Q
    set r := pointXModN R
    set s := A.respond Q z
    set a := A.coeffG Q
    set b := A.coeffQ Q
    have hRep : AlgRep Q R a b := A.isAlg Q
    have hExtractPos :
        ecdsaAgmExtract z r s a b = x → A.extract Q z = x := by
      intro hEq
      unfold EcdsaAlgAdversary.extract
      dsimp only
      have hchk : ecdsaAgmExtract z r s a b • gen = Q := by rw [hEq]
      split_ifs with h
      · exact hEq
      · exact absurd hchk h
    have hExtractNeg :
        ecdsaAgmExtract z r s (-a) (-b) = x → A.extract Q z = x := by
      intro hEq
      unfold EcdsaAlgAdversary.extract
      dsimp only
      split_ifs with hchk
      · exact smul_gen_bijective.injective hchk
      · exact hEq
    have hbad_cond :
        (ecdsaVerifyPoint Q z r s = R ∧ r - b * s = 0) ∨
        (ecdsaVerifyPoint Q z r s = -R ∧ r + b * s = 0) := by
      rcases hRcase with hReq | hRneg
      · left
        refine ⟨hReq, ?_⟩
        by_contra hden
        have hRep' : AlgRep Q ((z * s⁻¹) • gen + (r * s⁻¹) • Q) a b := by
          change AlgRep Q (ecdsaVerifyPoint Q z r s) a b
          rwa [hReq]
        have hEq : ecdsaAgmExtract z r s a b = x :=
          secp256k1_agm_ecdsa_extract rfl hVer hRep' hden
        exact hne (hExtractPos hEq)
      · right
        refine ⟨hRneg, ?_⟩
        by_contra hden
        have hEq : ecdsaAgmExtract z r s (-a) (-b) = x := by
          have hExt := secp256k1_agm_ecdsa_extract_neg rfl hVer hRep hRneg hden
          unfold ecdsaAgmExtract
          have hden_eq : r - (-b) * s = r + b * s := by ring
          rwa [hden_eq]
        exact hne (hExtractNeg hEq)
    exact ((secp256k1_agm_ecdsa_bad_msg_unique x R a b hRep hVer.1).1 z s ⟨hVer, hbad_cond⟩).2
  have hbad_le : A.badPairSet.card ≤ n := by
    unfold EcdsaAlgAdversary.badPairSet
    have hcard :=
      card_filter_prod_graph_le badHash
        (fun xz : ZMod n × ZMod n => A.forgesAt xz.1 xz.2 ∧ A.extract (xz.1 • gen) xz.2 ≠ xz.1)
        hbad_char
    simpa only [ZMod.card] using hcard
  have hforge_le : A.forgePairSet.card ≤ A.extractPairSet.card + n := by
    have hsplit : A.forgePairSet.card ≤ A.extractPairSet.card + A.badPairSet.card := by
      unfold EcdsaAlgAdversary.forgePairSet EcdsaAlgAdversary.extractPairSet
        EcdsaAlgAdversary.badPairSet
      exact card_filter_le_add_bad
        (fun xz : ZMod n × ZMod n => A.forgesAt xz.1 xz.2)
        (fun xz : ZMod n × ZMod n => A.extract (xz.1 • gen) xz.2 = xz.1)
    exact hsplit.trans (Nat.add_le_add_left hbad_le _)
  exact ⟨hbad_le, hforge_le⟩

/-- **Tight AGM ECDSA Advantage Bound on `secp256k1` (`1 / n` additive slack):**
Over uniform `(x, z) ∈ ZMod n × ZMod n`,
$$\Pr[\text{forge}] \le \Pr[\text{extract } x] + \frac{1}{n}.$$ -/
theorem secp256k1_agm_ecdsa_advantage_bound (A : EcdsaAlgAdversary) :
    (A.forgePairSet.card : ℚ) / (n ^ 2 : ℚ) ≤
      (A.extractPairSet.card : ℚ) / (n ^ 2 : ℚ) + 1 / (n : ℚ) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr n_prime.pos
  have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
  have hcnt : (A.forgePairSet.card : ℚ) ≤ (A.extractPairSet.card : ℚ) + (n : ℚ) := by
    exact_mod_cast (secp256k1_agm_ecdsa_exact_counting A).2
  have hdiv :
      (A.forgePairSet.card : ℚ) / ((n : ℚ) ^ 2) ≤
        ((A.extractPairSet.card : ℚ) + (n : ℚ)) / ((n : ℚ) ^ 2) :=
    div_le_div_of_nonneg_right hcnt (by positivity)
  have hrhs :
      ((A.extractPairSet.card : ℚ) + (n : ℚ)) / ((n : ℚ) ^ 2) =
        (A.extractPairSet.card : ℚ) / ((n : ℚ) ^ 2) + 1 / (n : ℚ) := by
    field_simp [hn_ne]
  simpa only [Nat.cast_pow] using hdiv.trans_eq hrhs

/-! ## 4. Honest AGM Transfer Caveat (Jaeger–Mohan CRYPTO 2024 / Anomalous-Curve Boundary) -/

/-- Every point on the anomalous curve `y² = x³ + 3x + 2` over `𝔽_5` has order dividing `5`. -/
theorem five_nsmul_anomCurve5 (P : anomCurve5.toAffine.Point) : (5 : ℕ) • P = 0 := by
  apply anomCurve5Iso.injective
  rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem anomCurve5_smul_val_mod (a : ℕ) (P : anomCurve5.toAffine.Point) :
    (a % 5) • P = a • P := by
  conv_rhs => rw [← Nat.div_add_mod a 5]
  rw [add_nsmul, mul_nsmul', five_nsmul_anomCurve5, zero_add]

/-- The anomalous curve `anomCurve5(𝔽_5)` (`#E(𝔽_5) = 5 = p`) is a 1-dimensional `ZMod 5`-vector
space in the *exact same* abstract algebraic sense as `Secp256k1.Subgroup` is over `ZMod n`. -/
instance instModuleZModFiveAnomCurve5 : Module (ZMod 5) anomCurve5.toAffine.Point where
  smul a P := a.val • P
  one_smul P := by
    change (1 : ZMod 5).val • P = P
    rw [ZMod.val_one, one_nsmul]
  mul_smul a b P := by
    change (a * b).val • P = a.val • (b.val • P)
    rw [ZMod.val_mul, anomCurve5_smul_val_mod, mul_nsmul']
  smul_zero a := by
    change a.val • (0 : anomCurve5.toAffine.Point) = 0
    exact nsmul_zero a.val
  smul_add a P Q := by
    change a.val • (P + Q) = a.val • P + a.val • Q
    exact nsmul_add P Q a.val
  add_smul a b P := by
    change (a + b).val • P = a.val • P + b.val • P
    rw [ZMod.val_add, anomCurve5_smul_val_mod, add_nsmul]
  zero_smul P := by
    change (0 : ZMod 5).val • P = 0
    rw [ZMod.val_zero, zero_nsmul]

theorem anomCurve5_zmod_smul_def (a : ZMod 5) (P : anomCurve5.toAffine.Point) :
    a • P = a.val • P := rfl

/-- **Honest AGM Transfer Caveat (Jaeger–Mohan, CRYPTO 2024 / Anomalous-Curve Boundary):**
The anomalous elliptic curve `y² = x³ + 3x + 2` over `𝔽_5` (`RhoFloor.WeakCurveEdge.anomCurve5`)
simultaneously satisfies:
1. Nonsingularity (`anomCurve5.Δ ≠ 0`) and anomalous prime order `#E(𝔽_5) = 5 = p`,
2. **The EXACT SAME tight zero-rewinding Schnorr AGM extraction identity** as `secp256k1`
   (`primeOrder_agm_schnorr_tight_dlog` over `ZMod 5`),
3. **The EXACT SAME tight zero-rewinding ECDSA AGM extraction identity** as `secp256k1`
   (`primeOrder_agm_ecdsa_extract` over `ZMod 5`),
4. **YET admits a non-algebraic linear-time discrete-log collapse** via `anomCurve5Iso : E(𝔽_5) ≃+ ZMod 5`:
   for every `x : ZMod 5`, `anomCurve5Iso (x • anomG5) * (anomCurve5Iso anomG5)⁻¹ = x`
   (linked directly to `RhoFloor.WeakCurveEdge.weak_anomalous_curve_witness`).

This formally witnesses the Jaeger–Mohan (CRYPTO 2024) representation boundary: the AGM proves
tight reductions *conditional on ECDLP*, and does **not** by itself certify ECDLP hardness against
bit-level non-algebraic attackers exploiting concrete curve structure. -/
theorem anomalous_agm_caveat :
    anomCurve5.Δ ≠ 0 ∧
    Fintype.card anomCurve5.toAffine.Point = 5 ∧
    (∀ (x a b c s : ZMod 5) (R : anomCurve5.toAffine.Point),
      SchnorrVerifyGen anomG5 (x • anomG5) R c s →
      AlgRepGen anomG5 (x • anomG5) R a b →
      c + b ≠ 0 →
      (s - a) * (c + b)⁻¹ = x) ∧
    (∀ (x z r s a b : ZMod 5),
      s ≠ 0 →
      AlgRepGen anomG5 (x • anomG5) ((z * s⁻¹) • anomG5 + (r * s⁻¹) • (x • anomG5)) a b →
      r - b * s ≠ 0 →
      (a * s - z) * (r - b * s)⁻¹ = x) ∧
    (∀ x : ZMod 5,
      anomCurve5Iso (x • anomG5) * (anomCurve5Iso anomG5)⁻¹ = x) := by
  have hw := weak_anomalous_curve_witness
  refine ⟨hw.1, hw.2.1, ?_, ?_, ?_⟩
  · intro x a b c s R hVer hRep hden
    exact primeOrder_agm_schnorr_tight_dlog anomG5_ne_zero rfl hVer hRep hden
  · intro x z r s a b hs hRep hden
    exact primeOrder_agm_ecdsa_extract anomG5_ne_zero rfl hs hRep hden
  · intro x
    rw [anomCurve5_zmod_smul_def, hw.2.2.2 x.val, ZMod.natCast_zmod_val]

/-- **Top-Edge Separation Summary (`secp256k1` vs. Anomalous AGM Caveat):**
Pairs the concrete non-generic structural defenses of Bitcoin's `secp256k1` — non-anomalousness
(`n ≠ p`), 254-bit embedding degree (`orderOf (p : ZMod n) > 2^253`), and unconditional cofactor
`h = 1` (`Secp256k1.Subgroup = ⊤` from `RhoFloor.HasseProof`) — alongside `anomalous_agm_caveat`
and the tight `1 / n` AGM reductions for both BIP-340 Schnorr and Legacy/SegWit ECDSA. -/
theorem secp256k1_agm_vs_anomalous_separation :
    Secp256k1.n ≠ Secp256k1.p ∧
    2 ^ 253 < orderOf (Secp256k1.p : ZMod Secp256k1.n) ∧
    (AddSubgroup.zmultiples Secp256k1.G).index = 1 ∧
    (∀ A : SchnorrAlgAdversary,
      (A.forgePairSet.card : ℚ) / (n ^ 2 : ℚ) ≤
        (A.extractPairSet.card : ℚ) / (n ^ 2 : ℚ) + 1 / (n : ℚ)) ∧
    (∀ A : EcdsaAlgAdversary,
      (A.forgePairSet.card : ℚ) / (n ^ 2 : ℚ) ≤
        (A.extractPairSet.card : ℚ) / (n ^ 2 : ℚ) + 1 / (n : ℚ)) ∧
    (∀ x : ZMod 5,
      anomCurve5Iso (x • anomG5) * (anomCurve5Iso anomG5)⁻¹ = x) :=
  ⟨Secp256k1.n_ne_p, Secp256k1.embedding_degree_gt, HasseProof.secp256k1_cofactor_one,
    secp256k1_agm_schnorr_advantage_bound, secp256k1_agm_ecdsa_advantage_bound,
    anomalous_agm_caveat.2.2.2.2⟩

end RhoFloor.AlgebraicGroupModel
