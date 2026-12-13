module

public import Solution
import all RhoFloor.BitcoinPQShrincsVsP521Floor
import all RhoFloor.ZhandryCollisionAndLatticePQFloor
import all RhoFloor.BitcoinHybridAndThresholdSchnorrFloor
import all RhoFloor.InverseU3ClosureAndQac0Floor
import all RhoFloor.Primality
import all RhoFloor.Secp256k1
import all RhoFloor.FixedGenInverseU3AndU4Floor
meta import Lean

/-!
# Statement and foundation audit

Load the Challenge into a separate Lean environment. Check definition bodies and
inductive signatures, then compare the theorem statements. Check the transitive
axioms of every declaration in the ported library, including private declarations.
-/

set_option maxHeartbeats 0 in
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let solution ← getEnv
  let challenge ← importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  let models : List Name := [
    `RhoFloor.Primality.powModFuel,
    `RhoFloor.Primality.factorProd,
    `RhoFloor.Secp256k1.p,
    `RhoFloor.Secp256k1.n,
    `RhoFloor.Secp256k1.beta,
    `RhoFloor.Secp256k1.lam,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_a,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_Gx,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_Gy,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.secp256k1_n_twist,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.secp256k1_q_twist,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_twist,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_q_twist,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.BBBVAlgo,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.markedPhase,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.applyMarkedOracle,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.BBBVAlgo.emptyState,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.BBBVAlgo.markedState,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.l2Sq,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.zmodChar,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.shorCosetQft2D,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.l2Sq,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.PhaseOracleChar,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.stdDecompMat,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.stdDecompApply,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.phOSlot,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.cOSlot,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.DB,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.AlgReg,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.FullState,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.emptyDB,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.dbMult,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.dbHasKCollision,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.instDecidableDbHasKCollision,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.applySlotOp,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.compList,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.compAll,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.compAllState,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.emptyDBVec,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.unifDBVec,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.cO,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.phO',
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.algMatrixStep,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.CompressedOracleAlgo,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.CompressedOracleAlgo.compState,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.CompressedOracleAlgo.purifiedState,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.projDB,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.projKColl,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.dbValidPairCollision,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.instDecidableDbValidPairCollision,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.trueCollisionProb,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.trueTargetMapProb,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.saltedTargetMap,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.ajtaiHash,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.InSymBox,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.IsSISSolution,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.negacyclicMat,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.negacyclicMul,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.moduleSisEval,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.moduleSisFlattenMat,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.mldsa_q,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.falcon_q,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.secp256k1_n,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.SigScheme,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.OracleAdv,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.OracleAdv.runOut,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.OracleAdv.runLog,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.EUFCMAAdv,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.IsEUFCMAForgery,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.eufCmaWinCount,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.eufCmaAdv,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.hybridAndScheme,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.instFintypeHybridAndSeed,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.reduceAdvLeft,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.reduceAdvRight,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.reduceAndToLeft,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.reduceAndToRight,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.UniversalForgerOracle,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.hybridOrScheme,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.hybridTaggedOrScheme,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.IsHashCollision,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.IsHashPreimage,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.KeyDerivedSigScheme,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.InstantShorOracle,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.CommitRevealProtocol,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.Phase1Commit,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.Phase2Reveal,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.ValidCommitRevealSpend,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.ValidCommitRevealSpendWithSig,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.AdvCommitOrigin,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.lagrangeCoeffZero,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.polyOfCoeffs,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.maxBlockWeight,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.blocksPerDay,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.baseBytesMigration1in1out,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.txWeight,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.txWeightNoDiscount,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.txPerBlock,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.ceilDiv,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.migrationDays,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.SigSizeSpec,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.SigSizeSpec.witnessBytes,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.specFalcon512,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.specMldsa44,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.specShrincsStateless,
    `RhoFloor.InverseU3ClosureAndQac0Floor.delta3DiffCoeff,
    `RhoFloor.InverseU3ClosureAndQac0Floor.p521,
    `RhoFloor.InverseU3ClosureAndQac0Floor.b521,
    `RhoFloor.InverseU3ClosureAndQac0Floor.walshChar,
    `RhoFloor.InverseU3ClosureAndQac0Floor.walshCoeff,
    `RhoFloor.InverseU3ClosureAndQac0Floor.walshWeightGe,
    `RhoFloor.InverseU3ClosureAndQac0Floor.secpPiC,
    `RhoFloor.InverseU3ClosureAndQac0Floor.secpPiV
  ]
  let support : List Name := [
    `RhoFloor.BitcoinPQShrincsVsP521Floor.instFactP521PPrime,
    `RhoFloor.Secp256k1.instFactNPrime,
    `RhoFloor.Secp256k1.instFactPPrime,
    `RhoFloor.Primality.powModFuel_eq,
    `RhoFloor.Primality.powModFuel_cast_zmod,
    `RhoFloor.Primality.factorProd_pos,
    `RhoFloor.Primality.prime_dvd_factorProd,
    `RhoFloor.Primality.pocklington_prime,
    `RhoFloor.Primality.pocklington_single,
    `RhoFloor.Secp256k1.p_prime,
    `RhoFloor.Secp256k1.n_prime,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p_prime,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_equation,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_nonsingular
  ]
  let headlines : List Name := [
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.secp256k1_q_twist_prime,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.secp256k1_twist_audit,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_twist_audit,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.p521_mov_resistant_100,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.secp256k1_mov_resistant_100,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.bbbv_quantum_preimage_query_lb,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.shor_dual_character_support,
    `RhoFloor.BitcoinPQShrincsVsP521Floor.shor_single_shot_success_prob,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_k_collision_prob_le,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_quantum_collision_query_lb,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_unsalted_multitarget_preimage_le,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_salted_adrs_multitarget_preimage_le,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.sis_collision_iff_short_kernel,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.module_sis_iff_flattened_ajtai_sis,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.mldsa_q_prime,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.mldsa_ntt_512th_root,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.falcon_q_prime,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.falcon_ntt_2048th_root,
    `RhoFloor.ZhandryCollisionAndLatticePQFloor.pigeonhole_sis_solution_exists,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.secp256k1_n_prime,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.hybrid_and_eufcma_advantage_le_min,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.hybrid_or_broken_by_single_break,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.hybrid_tagged_or_broken_by_single_break,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.commit_reveal_with_sig_dual_defense,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.schnorr_completeness,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.musig2_two_nonce_agg_verification_exact,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.frost_two_nonce_threshold_schnorr_exact,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.shamir_t_minus_1_uniform_count,
    `RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.segwit_discount_and_commit_reveal_rescue_bounds,
    `RhoFloor.InverseU3ClosureAndQac0Floor.inverse_u3_closed_of_schwartz_zippel,
    `RhoFloor.InverseU3ClosureAndQac0Floor.qac0_correlation_obstruction_of_flat_spectrum,
    `RhoFloor.InverseU3ClosureAndQac0Floor.crypto_walsh_qac0_degree_barriers,
    `RhoFloor.InverseU3ClosureAndQac0Floor.smart_c1_walsh_deg1_exact,
    `RhoFloor.InverseU3ClosureAndQac0Floor.secp256k1_eisenstein_prime_certified,
    `RhoFloor.InverseU3ClosureAndQac0Floor.p521_non_cm_j_invariant_ne_0_1728
  ]
  for name in models ++ support ++ headlines do
    let some expected := challenge.find? name
      | throwError "Missing in Challenge: {name}"
    let some proved := solution.find? name
      | throwError "Missing in Solution: {name}"
    if expected.levelParams != proved.levelParams || expected.type != proved.type then
      throwError "Type or universe mismatch: {name}"
    if models.contains name then
      if expected.value? != proved.value? then
        throwError "Definition body mismatch: {name}"
      match expected, proved with
      | .inductInfo c, .inductInfo s =>
        if c.numParams != s.numParams || c.numIndices != s.numIndices || c.ctors != s.ctors then
          throwError "Inductive signature mismatch: {name}"
        for ctor in c.ctors do
          let some expectedCtor := challenge.find? ctor
            | throwError "Missing Challenge constructor: {ctor}"
          let some provedCtor := solution.find? ctor
            | throwError "Missing Solution constructor: {ctor}"
          if expectedCtor.levelParams != provedCtor.levelParams || expectedCtor.type != provedCtor.type then
            throwError "Constructor signature mismatch: {ctor}"
      | .defnInfo _, .defnInfo _ => pure ()
      | _, _ => throwError "Definition kind mismatch: {name}"
  let mut audited : Nat := 0
  let mut usedAxioms : List Name := []
  for i in [:solution.header.moduleNames.size] do
    let moduleName := solution.header.moduleNames[i]!
    if !moduleName.toString.startsWith "RhoFloor." then continue
    for name in solution.header.moduleData[i]!.constNames do
      for axiomName in (← Lean.collectAxioms name) do
        if !allowedAxioms.contains axiomName then
          throwError "Disallowed foundation {axiomName} used by {name}"
        if !usedAxioms.contains axiomName then
          usedAxioms := axiomName :: usedAxioms
      audited := audited + 1
  let foundations := String.intercalate ", " (allowedAxioms.filter usedAxioms.contains |>.map Name.toString)
  logInfo m!"Audit OK: {models.length} Challenge model declarations, {support.length} supporting facts, and {headlines.length} headline theorems match Solution. Checked {audited} library declarations. Foundations: [{foundations}]."
