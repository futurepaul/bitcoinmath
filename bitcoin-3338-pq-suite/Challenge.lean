module

public import ChallengeModel

/-!
# Challenge statements

The standalone models are in `ChallengeModel`. Build `Solution` for the proofs.
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

open scoped BigOperators Matrix ComplexConjugate Polynomial

/-! ## Curve certificates, BBBV, and Fourier period finding -/

namespace RhoFloor.BitcoinPQShrincsVsP521Floor

theorem p521_n_nsmul_G : p521_n • p521_G = 0 := by sorry

theorem secp256k1_q_twist_prime : Nat.Prime secp256k1_q_twist := by sorry

theorem secp256k1_twist_audit :
    secp256k1_n_twist = 3 ^ 2 * 13 ^ 2 * 3319 * 22639 * secp256k1_q_twist ∧
    Nat.Prime 3 ∧ Nat.Prime 13 ∧ Nat.Prime 3319 ∧ Nat.Prime 22639 ∧
    Nat.Prime secp256k1_q_twist ∧
    2 ^ 219 < secp256k1_q_twist ∧ secp256k1_q_twist < 2 ^ 220 := by sorry

theorem p521_twist_audit :
    p521_n_twist = 5 * 7 * 69697531 * 635884237 * p521_q_twist ∧
    Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 69697531 ∧ Nat.Prime 635884237 ∧
    2 ^ 460 < p521_q_twist ∧ p521_q_twist < 2 ^ 461 ∧
    2 ^ 240 * secp256k1_q_twist < p521_q_twist := by sorry

theorem p521_mov_resistant_100 :
    ∀ k : ℕ, 1 ≤ k → k ≤ 100 → (p521_p : ZMod p521_n) ^ k ≠ 1 := by sorry

theorem secp256k1_mov_resistant_100 :
    ∀ k : ℕ, 1 ≤ k → k ≤ 100 → (Secp256k1.p : ZMod Secp256k1.n) ^ k ≠ 1 := by sorry

theorem bbbv_quantum_preimage_query_lb {N A T : ℕ} (hN : 0 < N) (alg : BBBVAlgo N A T)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : δ ^ 2 ≤ (1 / (N : ℝ)) *
      ∑ y : Fin N, l2Sq (alg.markedState y T le_rfl - alg.emptyState T le_rfl)) :
    (δ / 2) * Real.sqrt (N : ℝ) ≤ (T : ℝ) := by sorry

theorem shor_dual_character_support (n : ℕ) [NeZero n] (k r c d : ZMod n) :
    (d ≠ c * k → shorCosetQft2D n k r c d = 0) ∧
    (d = c * k → ‖shorCosetQft2D n k r c d‖ ^ 2 = 1 / (n : ℝ)) := by sorry

theorem shor_single_shot_success_prob (n : ℕ) [Fact n.Prime] (k r : ZMod n) :
    ∑ c ∈ Finset.univ.filter (fun c : ZMod n => c ≠ 0),
      ‖shorCosetQft2D n k r c (c * k)‖ ^ 2 = ((n : ℝ) - 1) / (n : ℝ) := by sorry

end RhoFloor.BitcoinPQShrincsVsP521Floor

/-! ## Compressed oracles and lattices -/

namespace RhoFloor.ZhandryCollisionAndLatticePQFloor

theorem zhandry_k_collision_prob_le {X N A T : ℕ} (hN : 1 ≤ N) (C : PhaseOracleChar N)
    (alg : CompressedOracleAlgo X N A T) {k : ℕ} (hk : 2 ≤ k) :
    l2Sq (projKColl k (alg.compState C T le_rfl)) ≤
      (1 / (((k - 1).factorial : ℝ) ^ 3)) * (((8 : ℝ) / 9) * ((T : ℝ) ^ 3) / (N : ℝ)) ^ (k - 1) := by sorry

theorem zhandry_quantum_collision_query_lb {X N A T : ℕ} (hN : 1 ≤ N) (C : PhaseOracleChar N)
    (alg : CompressedOracleAlgo X N A T) (outPair : AlgReg X N A → Fin X × Fin X)
    {p : ℝ} (hp : p ≤ trueCollisionProb C alg outPair) :
    p * (N : ℝ) ≤ 4 * (((T + 1 : ℕ) : ℝ) ^ 3) ∧
    Real.sqrt (p * (N : ℝ)) - 2 ≤ (2 * Real.sqrt 2 / 3) * Real.sqrt ((T : ℝ) ^ 3) := by sorry

theorem zhandry_unsalted_multitarget_preimage_le {X N A T : ℕ} (hN : 1 ≤ N) (C : PhaseOracleChar N)
    (alg : CompressedOracleAlgo X N A T) (outX : AlgReg X N A → Fin X)
    (Y_tgt : Finset (Fin N)) :
    trueTargetMapProb C alg outX (fun _ => Y_tgt) ≤
      2 * (Y_tgt.card : ℝ) * (((T + 1 : ℕ) : ℝ) ^ 2) / (N : ℝ) := by sorry

theorem zhandry_salted_adrs_multitarget_preimage_le {X N A T K M : ℕ} (hN : 1 ≤ N)
    (C : PhaseOracleChar N) (alg : CompressedOracleAlgo X N A T) (outX : AlgReg X N A → Fin X)
    (tag : Fin X → Fin K) (salt : Fin M → Fin K) (y_target : Fin M → Fin N)
    (hinj : Function.Injective salt) :
    trueTargetMapProb C alg outX (saltedTargetMap tag salt y_target) ≤
      2 * (((T + 1 : ℕ) : ℝ) ^ 2) / (N : ℝ) := by sorry

theorem sis_collision_iff_short_kernel {q n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) (B : ℕ) :
    (∃ x₁ x₂ : Fin m → ℤ, x₁ ≠ x₂ ∧ InSymBox B x₁ ∧ InSymBox B x₂ ∧
      ajtaiHash A x₁ = ajtaiHash A x₂) ↔
    (∃ z : Fin m → ℤ, IsSISSolution A (2 * B) z) := by sorry

theorem module_sis_iff_flattened_ajtai_sis {q N k ℓ : ℕ}
    (A : Fin k → Fin ℓ → (Fin N → ZMod q)) (z : Fin ℓ → Fin N → ℤ) :
    (moduleSisEval A z = 0 ↔
      moduleSisFlattenMat A *ᵥ (fun p : Fin ℓ × Fin N => (z p.1 p.2 : ZMod q)) = 0) ∧
    (∀ β : ℕ, (∀ c j, |z c j| ≤ (β : ℤ)) ↔ (∀ p : Fin ℓ × Fin N, |z p.1 p.2| ≤ (β : ℤ))) ∧
    (∑ c : Fin ℓ, ∑ j : Fin N, (z c j) ^ 2 = ∑ p : Fin ℓ × Fin N, (z p.1 p.2) ^ 2) := by sorry

theorem mldsa_q_prime : Nat.Prime mldsa_q := by sorry

theorem mldsa_ntt_512th_root :
    512 ∣ (mldsa_q - 1) ∧
    (1753 : ZMod mldsa_q) ^ 256 = -1 ∧
    (1753 : ZMod mldsa_q) ^ 512 = 1 := by sorry

theorem falcon_q_prime : Nat.Prime falcon_q := by sorry

theorem falcon_ntt_2048th_root :
    2048 ∣ (falcon_q - 1) ∧
    (7 : ZMod falcon_q) ^ 1024 = -1 ∧
    (7 : ZMod falcon_q) ^ 2048 = 1 := by sorry

theorem pigeonhole_sis_solution_exists {q n m : ℕ} [NeZero q]
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (B : ℕ) (hvol : q ^ n < (B + 1) ^ m) :
    ∃ z : Fin m → ℤ, IsSISSolution A B z ∧ ∑ j : Fin m, (z j) ^ 2 ≤ (m : ℤ) * (B : ℤ) ^ 2 := by sorry

end RhoFloor.ZhandryCollisionAndLatticePQFloor

/-! ## Hybrid signatures, threshold identities, and migration -/

namespace RhoFloor.BitcoinHybridAndThresholdSchnorrFloor

theorem secp256k1_n_prime : Nat.Prime secp256k1_n := by sorry

theorem hybrid_and_eufcma_advantage_le_min {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂)
    [Fintype S₁.Seed] [Fintype S₂.Seed]
    (h1pos : 0 < Fintype.card S₁.Seed) (h2pos : 0 < Fintype.card S₂.Seed)
    (adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sig₁ × Sig₂)) (ε₁ ε₂ : ℚ)
    (hbound₁ : ∀ s₂ : S₂.Seed,
      eufCmaAdv S₁ (reduceAndToLeft S₂ (S₂.keygen s₂).1 (S₂.keygen s₂).2 adv) ≤ ε₁)
    (hbound₂ : ∀ s₁ : S₁.Seed,
      eufCmaAdv S₂ (reduceAndToRight S₁ (S₁.keygen s₁).1 (S₁.keygen s₁).2 adv) ≤ ε₂) :
    eufCmaAdv (hybridAndScheme S₁ S₂) adv ≤ min ε₁ ε₂ := by sorry

theorem hybrid_or_broken_by_single_break {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂)
    (mStar : Msg) :
    (UniversalForgerOracle S₁ → Sig₂ →
      ∃ adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sig₁ × Sig₂),
        ∀ (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂),
          IsEUFCMAForgery (hybridOrScheme S₁ S₂) (pk₁, pk₂) (sk₁, sk₂) adv ∧
          (adv (pk₁, pk₂)).runLog ((hybridOrScheme S₁ S₂).sign (sk₁, sk₂)) = [] ∧
          ((adv (pk₁, pk₂)).runOut ((hybridOrScheme S₁ S₂).sign (sk₁, sk₂))).1 = mStar) ∧
    (UniversalForgerOracle S₂ → Sig₁ →
      ∃ adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sig₁ × Sig₂),
        ∀ (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂),
          IsEUFCMAForgery (hybridOrScheme S₁ S₂) (pk₁, pk₂) (sk₁, sk₂) adv ∧
          (adv (pk₁, pk₂)).runLog ((hybridOrScheme S₁ S₂).sign (sk₁, sk₂)) = [] ∧
          ((adv (pk₁, pk₂)).runOut ((hybridOrScheme S₁ S₂).sign (sk₁, sk₂))).1 = mStar) := by sorry

theorem hybrid_tagged_or_broken_by_single_break {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂)
    (mStar : Msg) :
    (UniversalForgerOracle S₁ →
      ∃ adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sum Sig₁ Sig₂),
        ∀ (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂),
          IsEUFCMAForgery (hybridTaggedOrScheme S₁ S₂) (pk₁, pk₂) (sk₁, sk₂) adv ∧
          (adv (pk₁, pk₂)).runLog ((hybridTaggedOrScheme S₁ S₂).sign (sk₁, sk₂)) = []) ∧
    (UniversalForgerOracle S₂ →
      ∃ adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sum Sig₁ Sig₂),
        ∀ (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂),
          IsEUFCMAForgery (hybridTaggedOrScheme S₁ S₂) (pk₁, pk₂) (sk₁, sk₂) adv ∧
          (adv (pk₁, pk₂)).runLog ((hybridTaggedOrScheme S₁ S₂).sign (sk₁, sk₂)) = []) := by sorry

theorem commit_reveal_with_sig_dual_defense
    {PK SK TxBody Sig PKHash Salt CommitDigest : Type}
    (S : KeyDerivedSigScheme PK SK TxBody Sig)
    (shor : InstantShorOracle S)
    (P : CommitRevealProtocol PK PKHash TxBody Salt CommitDigest)
    (pkHash : PKHash)
    (cHonest cAdv : Phase1Commit CommitDigest)
    (rHonest rAdv : Phase2Reveal PK TxBody Salt)
    (σHonest σAdv : Sig)
    (hHonest : ValidCommitRevealSpendWithSig S P pkHash cHonest rHonest σHonest)
    (hAdv : ValidCommitRevealSpendWithSig S P pkHash cAdv rAdv σAdv)
    (hDiff : rAdv.txBody ≠ rHonest.txBody)
    (hFrontRun : rAdv.revealHeight ≤ rHonest.revealHeight)
    (origin : AdvCommitOrigin P cHonest cAdv rHonest.revealHeight) :
    ((∃ pkPre : PK, IsHashPreimage P.H_pk pkHash pkPre) ∨
     (∃ x₁ x₂ : TxBody × Salt × PK, IsHashCollision P.H_commit x₁ x₂)) ∧
    S.verify rAdv.pk rAdv.txBody σAdv = true := by sorry

theorem schnorr_completeness {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    (g : G) (d k e : ZMod n) :
    (k + e * d) • g = k • g + e • (d • g) := by sorry

theorem musig2_two_nonce_agg_verification_exact {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    {ι : Type*} (S : Finset ι) (g : G)
    (d k₁ k₂ a : ι → ZMod n) (b e : ZMod n) :
    let Q : G := ∑ i ∈ S, a i • (d i • g)
    let R₁ : G := ∑ i ∈ S, k₁ i • g
    let R₂ : G := ∑ i ∈ S, k₂ i • g
    let R_agg : G := R₁ + b • R₂
    let s_part : ι → ZMod n := fun i => (k₁ i + b * k₂ i) + e * a i * d i
    (∑ i ∈ S, s_part i) • g = R_agg + e • Q := by sorry

theorem frost_two_nonce_threshold_schnorr_exact {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    {ι : Type*} [DecidableEq ι] {t : ℕ}
    (S : Finset ι) (g : G) (x : ι → ZMod n) (f : (ZMod n)[X])
    (d : ZMod n) (hd : f.eval 0 = d)
    (hcard : S.card = t) (hInj : Set.InjOn x S)
    (hdeg : f.degree < (t : WithBot ℕ))
    (dNonce eNonce rho : ι → ZMod n) (c : ZMod n) :
    let R_agg : G := ∑ i ∈ S, (dNonce i • g + rho i • (eNonce i • g))
    let P_group : G := d • g
    let s_part : ι → ZMod n :=
      fun i => (dNonce i + rho i * eNonce i) + c * lagrangeCoeffZero S x i * f.eval (x i)
    (∑ i ∈ S, s_part i) • g = R_agg + c • P_group := by sorry

theorem shamir_t_minus_1_uniform_count {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {ι : Type*} [DecidableEq ι] {t : ℕ} (T : Finset ι) (x : ι → K)
    (hcard : T.card + 1 = t) (hInj : Set.InjOn x T)
    (hNz : ∀ i ∈ T, x i ≠ 0) (y : ι → K) :
    (∀ d' : K,
      (Finset.univ.filter (fun c : Fin t → K =>
        (polyOfCoeffs c).eval 0 = d' ∧ ∀ i ∈ T, (polyOfCoeffs c).eval (x i) = y i)).card = 1) ∧
    (Finset.univ.filter (fun c : Fin t → K =>
      ∀ i ∈ T, (polyOfCoeffs c).eval (x i) = y i)).card = Fintype.card K := by sorry

theorem segwit_discount_and_commit_reveal_rescue_bounds :
    (migrationDays 100_000_000
      (maxBlockWeight / txWeightNoDiscount baseBytesMigration1in1out specFalcon512.witnessBytes) = 1152 ∧
     migrationDays 100_000_000
      (maxBlockWeight / txWeightNoDiscount baseBytesMigration1in1out specMldsa44.witnessBytes) = 2661 ∧
     migrationDays 100_000_000
      (maxBlockWeight / txWeightNoDiscount baseBytesMigration1in1out specShrincsStateless.witnessBytes) = 5556) ∧
    (txWeight baseBytesMigration1in1out 64 = 440 ∧
     txPerBlock baseBytesMigration1in1out 64 = 9090 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesMigration1in1out 64) = 77 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesMigration1in1out 64) = 138) ∧
    (txWeight baseBytesMigration1in1out 96 + txWeight baseBytesMigration1in1out 128 = 976 ∧
     maxBlockWeight / 976 = 4098 ∧
     migrationDays 100_000_000 (maxBlockWeight / 976) = 170 ∧
     migrationDays 180_000_000 (maxBlockWeight / 976) = 306 ∧
     txWeight baseBytesMigration1in1out 96 + txWeight baseBytesMigration1in1out 64 = 912 ∧
     maxBlockWeight / 912 = 4385 ∧
     migrationDays 100_000_000 (maxBlockWeight / 912) = 159 ∧
     migrationDays 180_000_000 (maxBlockWeight / 912) = 286) := by sorry

end RhoFloor.BitcoinHybridAndThresholdSchnorrFloor

/-! ## Inverse maps, Walsh bounds, and curve comparisons -/

namespace RhoFloor.InverseU3ClosureAndQac0Floor

open RhoFloor.Secp256k1

theorem inverse_u3_closed_of_schwartz_zippel {p : ℕ} [Fact p.Prime]
    (W : ZMod p → ℝ) (hW : ∀ x : ZMod p, |W x| ≤ 1)
    (bad : Finset (ZMod p × ZMod p)) {D_exc : ℕ} (hbad : bad.card ≤ D_exc * p)
    {B_good : ℝ} (hB_nonneg : 0 ≤ B_good)
    (hgood : ∀ hh : ZMod p × ZMod p, hh ∉ bad →
      ((1 / (p : ℝ)) * ∑ x : ZMod p, W x * W (x + hh.1) * W (x + hh.2) * W (x + hh.1 + hh.2)) ^ 2 ≤ B_good) :
    (1 / ((p : ℝ) ^ 2)) *
      ∑ hh : ZMod p × ZMod p,
        ((1 / (p : ℝ)) * ∑ x : ZMod p, W x * W (x + hh.1) * W (x + hh.2) * W (x + hh.1 + hh.2)) ^ 2
      ≤ B_good + (D_exc : ℝ) / (p : ℝ) := by sorry

theorem qac0_correlation_obstruction_of_flat_spectrum {m : ℕ}
    (f fC : (Fin m → Bool) → ℝ)
    (hf : ((2 : ℝ) ^ m)⁻¹ * ∑ x, (f x) ^ 2 ≤ 1)
    (hfC : ((2 : ℝ) ^ m)⁻¹ * ∑ x, (fC x) ^ 2 ≤ 1)
    {η τ : ℝ} (hη : 0 ≤ η) (k : ℕ)
    (hflat : ∀ S : Finset (Fin m), |walshCoeff f S| ≤ η)
    (hconc : walshWeightGe fC k ≤ τ) :
    |((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool, f x * fC x| ≤
      η * Real.sqrt ((∑ j ∈ Finset.range k, Nat.choose m j : ℕ) : ℝ) + Real.sqrt τ := by sorry

theorem crypto_walsh_qac0_degree_barriers :
    (4 * ∑ j ∈ Finset.range 10, Nat.choose 255 j < 2 ^ 56) ∧
    (4 * ∑ j ∈ Finset.range 8, Nat.choose 255 j < 2 ^ 48) ∧
    (4 * ∑ j ∈ Finset.range 21, Nat.choose 520 j < 2 ^ 122) ∧
    (4 * ∑ j ∈ Finset.range 19, Nat.choose 520 j < 2 ^ 112) := by sorry

theorem smart_c1_walsh_deg1_exact {m : ℕ} (hm : 1 ≤ m) :
    let i0 : Fin m := ⟨0, hm⟩
    let f : (Fin m → Bool) → ℝ := fun x => if x i0 then (-1 : ℝ) else 1
    walshCoeff f {i0} = 1 := by sorry

theorem secp256k1_eisenstein_prime_certified :
    secpPiC ^ 2 + secpPiC * secpPiV + secpPiV ^ 2 = Secp256k1.p ∧
    2 * secpPiC + secpPiV = Secp256k1.p + 1 - Secp256k1.n ∧
    (secpPiC - 1) ^ 2 + (secpPiC - 1) * secpPiV + secpPiV ^ 2 = Secp256k1.n ∧
    ((secpPiC : ZMod Secp256k1.p) - (secpPiV : ZMod Secp256k1.p) * (Secp256k1.beta : ZMod Secp256k1.p) = 0) ∧
    ((secpPiC : ZMod Secp256k1.n) - (secpPiV : ZMod Secp256k1.n) * (Secp256k1.lam : ZMod Secp256k1.n) = 1) ∧
    ((-(secpPiC : ℤ) - 1) % 3 = 0 ∧ (secpPiV : ℤ) % 3 = 0) := by sorry

theorem p521_non_cm_j_invariant_ne_0_1728 :
    let a521 := p521 - 3
    a521 % p521 ≠ 0 ∧
    b521 % p521 ≠ 0 ∧
    (4 * a521 ^ 3 + 27 * b521 ^ 2) % p521 ≠ 0 := by sorry

end RhoFloor.InverseU3ClosureAndQac0Floor
