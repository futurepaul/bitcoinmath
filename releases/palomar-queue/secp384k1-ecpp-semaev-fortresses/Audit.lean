module

public import Solution
meta import Lean

/-!
Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all foundations of every shared definition, inductive type & constructor,
structure projection, model theorem/instance, and all 49 headline theorems
(matching `comparator.json` 1-to-1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms Secp384k1Fortress.q373_twistOpt_prime
#print axioms Secp384k1Fortress.roasbeefTwistOptB11_n_prime
#print axioms Secp384k1Fortress.roasbeefTwistOptB11_p_prime
#print axioms Secp384k1Fortress.qTwRoasbeefTwistOpt_prime
#print axioms Secp384k1Fortress.callebtc384k1_n_prime
#print axioms Secp384k1Fortress.callebtc384k1_p_prime
#print axioms Secp384k1Fortress.qTwCallebtc_prime
#print axioms Secp384k1Fortress.q_calle_E1_prime
#print axioms Secp384k1Fortress.roasbeefMain384k1_n_prime
#print axioms Secp384k1Fortress.roasbeefMain384k1_p_prime
#print axioms Secp384k1Fortress.qTwRoasbeefMain_prime
#print axioms Secp384k1Fortress.roasbeefSmallC384k1_n_prime
#print axioms Secp384k1Fortress.roasbeefSmallC384k1_p_prime
#print axioms Secp384k1Fortress.qTwRoasbeefSmallC_prime
#print axioms Secp384k1Fortress.q333_leanCert_prime
#print axioms Secp384k1Fortress.roasbeefLeanCert384k1_n_prime
#print axioms Secp384k1Fortress.roasbeefLeanCert384k1_p_prime
#print axioms Secp384k1Fortress.qTwRoasbeefLeanCert_prime
#print axioms Secp384k1Fortress.all_secp384k1_eighteen_primes_certified
#print axioms Secp384k1Fortress.roasbeefTwistOptB11_n_nsmul_G
#print axioms Secp384k1Fortress.callebtc384k1_n_nsmul_G
#print axioms Secp384k1Fortress.roasbeefMain384k1_n_nsmul_G
#print axioms Secp384k1Fortress.roasbeefSmallC384k1_n_nsmul_G
#print axioms Secp384k1Fortress.roasbeefLeanCert384k1_n_nsmul_G
#print axioms Secp384k1Fortress.all_five_secp384k1_cofactor_one_and_bijective
#print axioms Secp384k1Fortress.roasbeefTwistOptB11_cheon_nm1_floor_unconditional
#print axioms Secp384k1Fortress.callebtc_vs_roasbeefTwistOptB11_cheon_separation_unconditional
#print axioms Secp384k1Fortress.roasbeefTwistOptB11_embedding_degree_exact
#print axioms Secp384k1Fortress.roasbeefTwistOptB11_doubling_order_exact
#print axioms Secp384k1Fortress.roasbeefLeanCert384k1_embedding_degree_exact
#print axioms Secp384k1Fortress.roasbeefLeanCert384k1_doubling_order_exact
#print axioms Secp384k1Fortress.roasbeefTwistOptB11_expSum_sharp_weil
#print axioms Secp384k1Fortress.callebtc384k1_expSum_sharp_weil
#print axioms Secp384k1Fortress.roasbeefMain384k1_expSum_sharp_weil
#print axioms Secp384k1Fortress.roasbeefSmallC384k1_expSum_sharp_weil
#print axioms Secp384k1Fortress.roasbeefLeanCert384k1_expSum_sharp_weil
#print axioms Secp384k1Fortress.secp384k1_macaulay_and_sparse_arithmetic
#print axioms Secp384k1Fortress.roasbeefTwistOptB11_semaev_pc_floor
#print axioms Secp384k1Fortress.all_secp384k1_semaev_pc_and_macaulay_floors
#print axioms Secp384k1Fortress.roasbeefTwistOptB11_plain_ggm_unconditional
#print axioms Secp384k1Fortress.roasbeefTwistOptB11_glv6_ggm_unconditional
#print axioms Secp384k1Fortress.roasbeefTwistOptB11_ai_ggm_unconditional
#print axioms Secp384k1Fortress.roasbeefTwistOptB11_seven_shield_semaev_pc_fortress
#print axioms Secp384k1Fortress.p521_embedding_degree_ge_2_128_unconditional
#print axioms Secp384k1Fortress.p521_twist_embedding_degree_ge_2_93_unconditional
#print axioms Secp384k1Fortress.p521_plain_ggm_half_gt_2pow260
#print axioms Secp384k1Fortress.p521_ai_ggm_floors
#print axioms Secp384k1Fortress.nist_p521_seven_shield_semaev_pc_fortress
#print axioms Secp384k1Fortress.secp256k1_secp384k1_p521_unconditional_ladder

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `Secp384k1Fortress.q373_twistOpt_prime,
    `Secp384k1Fortress.roasbeefTwistOptB11_n_prime,
    `Secp384k1Fortress.roasbeefTwistOptB11_p_prime,
    `Secp384k1Fortress.qTwRoasbeefTwistOpt_prime,
    `Secp384k1Fortress.callebtc384k1_n_prime,
    `Secp384k1Fortress.callebtc384k1_p_prime,
    `Secp384k1Fortress.qTwCallebtc_prime,
    `Secp384k1Fortress.q_calle_E1_prime,
    `Secp384k1Fortress.roasbeefMain384k1_n_prime,
    `Secp384k1Fortress.roasbeefMain384k1_p_prime,
    `Secp384k1Fortress.qTwRoasbeefMain_prime,
    `Secp384k1Fortress.roasbeefSmallC384k1_n_prime,
    `Secp384k1Fortress.roasbeefSmallC384k1_p_prime,
    `Secp384k1Fortress.qTwRoasbeefSmallC_prime,
    `Secp384k1Fortress.q333_leanCert_prime,
    `Secp384k1Fortress.roasbeefLeanCert384k1_n_prime,
    `Secp384k1Fortress.roasbeefLeanCert384k1_p_prime,
    `Secp384k1Fortress.qTwRoasbeefLeanCert_prime,
    `Secp384k1Fortress.all_secp384k1_eighteen_primes_certified,
    `Secp384k1Fortress.roasbeefTwistOptB11_n_nsmul_G,
    `Secp384k1Fortress.callebtc384k1_n_nsmul_G,
    `Secp384k1Fortress.roasbeefMain384k1_n_nsmul_G,
    `Secp384k1Fortress.roasbeefSmallC384k1_n_nsmul_G,
    `Secp384k1Fortress.roasbeefLeanCert384k1_n_nsmul_G,
    `Secp384k1Fortress.all_five_secp384k1_cofactor_one_and_bijective,
    `Secp384k1Fortress.roasbeefTwistOptB11_cheon_nm1_floor_unconditional,
    `Secp384k1Fortress.callebtc_vs_roasbeefTwistOptB11_cheon_separation_unconditional,
    `Secp384k1Fortress.roasbeefTwistOptB11_embedding_degree_exact,
    `Secp384k1Fortress.roasbeefTwistOptB11_doubling_order_exact,
    `Secp384k1Fortress.roasbeefLeanCert384k1_embedding_degree_exact,
    `Secp384k1Fortress.roasbeefLeanCert384k1_doubling_order_exact,
    `Secp384k1Fortress.roasbeefTwistOptB11_expSum_sharp_weil,
    `Secp384k1Fortress.callebtc384k1_expSum_sharp_weil,
    `Secp384k1Fortress.roasbeefMain384k1_expSum_sharp_weil,
    `Secp384k1Fortress.roasbeefSmallC384k1_expSum_sharp_weil,
    `Secp384k1Fortress.roasbeefLeanCert384k1_expSum_sharp_weil,
    `Secp384k1Fortress.secp384k1_macaulay_and_sparse_arithmetic,
    `Secp384k1Fortress.roasbeefTwistOptB11_semaev_pc_floor,
    `Secp384k1Fortress.all_secp384k1_semaev_pc_and_macaulay_floors,
    `Secp384k1Fortress.roasbeefTwistOptB11_plain_ggm_unconditional,
    `Secp384k1Fortress.roasbeefTwistOptB11_glv6_ggm_unconditional,
    `Secp384k1Fortress.roasbeefTwistOptB11_ai_ggm_unconditional,
    `Secp384k1Fortress.roasbeefTwistOptB11_seven_shield_semaev_pc_fortress,
    `Secp384k1Fortress.p521_embedding_degree_ge_2_128_unconditional,
    `Secp384k1Fortress.p521_twist_embedding_degree_ge_2_93_unconditional,
    `Secp384k1Fortress.p521_plain_ggm_half_gt_2pow260,
    `Secp384k1Fortress.p521_ai_ggm_floors,
    `Secp384k1Fortress.nist_p521_seven_shield_semaev_pc_fortress,
    `Secp384k1Fortress.secp256k1_secp384k1_p521_unconditional_ladder
  ]
  let definitionNames : List Name := [
    `Secp384k1Fortress.shortWeierstrass,
    `Secp384k1Fortress.affPointX,
    `Secp384k1Fortress.affPointY,
    `Secp384k1Fortress.affPointEquivOption,
    `Secp384k1Fortress.affPointFintype,
    `Secp384k1Fortress.J0CurveParams,
    `Secp384k1Fortress.J0CurveParams.p,
    `Secp384k1Fortress.J0CurveParams.b,
    `Secp384k1Fortress.J0CurveParams.n,
    `Secp384k1Fortress.J0CurveParams.t,
    `Secp384k1Fortress.J0CurveParams.s,
    `Secp384k1Fortress.J0CurveParams.curve,
    `Secp384k1Fortress.J0CurveParams.twistE0,
    `Secp384k1Fortress.J0CurveParams.twistE3,
    `Secp384k1Fortress.J0CurveParams.twistE1,
    `Secp384k1Fortress.J0CurveParams.twistE5,
    `Secp384k1Fortress.J0CurveParams.twistE2,
    `Secp384k1Fortress.J0CurveParams.twistE4,
    `Secp384k1Fortress.J0CurveParams.quadTwistOrder,
    `Secp384k1Fortress.J0CurveParams.sexticTwistE1Nat,
    `Secp384k1Fortress.AlgebraicCoreValid,
    `Secp384k1Fortress.GLVParams,
    `Secp384k1Fortress.GLVParams.beta,
    `Secp384k1Fortress.GLVParams.lam,
    `Secp384k1Fortress.GLVCubeRootValid,
    `Secp384k1Fortress.secp256k1,
    `Secp384k1Fortress.callebtc384k1,
    `Secp384k1Fortress.roasbeefMain384k1,
    `Secp384k1Fortress.roasbeefSmallC384k1,
    `Secp384k1Fortress.roasbeefTwistOptB11,
    `Secp384k1Fortress.roasbeefLeanCert384k1,
    `Secp384k1Fortress.allSecp384k1Candidates,
    `Secp384k1Fortress.glvRoasbeefTwistOptB11,
    `Secp384k1Fortress.secp256k1_q_twist,
    `Secp384k1Fortress.qTwCallebtc,
    `Secp384k1Fortress.qTwRoasbeefMain,
    `Secp384k1Fortress.qTwRoasbeefSmallC,
    `Secp384k1Fortress.qTwRoasbeefTwistOpt,
    `Secp384k1Fortress.qTwRoasbeefLeanCert,
    `Secp384k1Fortress.q_calle_E1,
    `Secp384k1Fortress.q373_twistOpt,
    `Secp384k1Fortress.q333_leanCert,
    `Secp384k1Fortress.cheonCost,
    `Secp384k1Fortress.cheonSDHCost,
    `Secp384k1Fortress.d_calle_nm1,
    `Secp384k1Fortress.G_roasbeefTwistOptB11_x,
    `Secp384k1Fortress.G_roasbeefTwistOptB11_y,
    `Secp384k1Fortress.G_callebtc384k1_x,
    `Secp384k1Fortress.G_callebtc384k1_y,
    `Secp384k1Fortress.G_roasbeefMain384k1_x,
    `Secp384k1Fortress.G_roasbeefMain384k1_y,
    `Secp384k1Fortress.G_roasbeefSmallC384k1_x,
    `Secp384k1Fortress.G_roasbeefSmallC384k1_y,
    `Secp384k1Fortress.G_roasbeefLeanCert384k1_x,
    `Secp384k1Fortress.G_roasbeefLeanCert384k1_y,
    `Secp384k1Fortress.HasOrderMultiplePoint,
    `Secp384k1Fortress.HasCofactorOneGenerator,
    `Secp384k1Fortress.HasShortWeierstrassCofactorOne,
    `Secp384k1Fortress.SatisfiesSharpWeil,
    `Secp384k1Fortress.p521_p,
    `Secp384k1Fortress.p521_a,
    `Secp384k1Fortress.p521_b,
    `Secp384k1Fortress.p521_n,
    `Secp384k1Fortress.p521_Gx,
    `Secp384k1Fortress.p521_Gy,
    `Secp384k1Fortress.p521_trace,
    `Secp384k1Fortress.p521_q_twist,
    `Secp384k1Fortress.p521_nm1_p391,
    `Secp384k1Fortress.p521_qtw_m1_q64,
    `Secp384k1Fortress.p521_qtw_m1_q365,
    `Secp384k1Fortress.p521_cm_q277,
    `Secp384k1Fortress.p521_seed_bytes_nat,
    `Secp384k1Fortress.drand48Step,
    `Secp384k1Fortress.drand48BytesNat,
    `Secp384k1Fortress.zmodChar,
    `Secp384k1Fortress.shorCosetQft2D,
    `Secp384k1Fortress.rnslLogicalQubits,
    `Secp384k1Fortress.glvElem,
    `Secp384k1Fortress.OrbitObs,
    `Secp384k1Fortress.OrbitObs.isZero,
    `Secp384k1Fortress.OrbitObs.hits,
    `Secp384k1Fortress.orbitObs,
    `Secp384k1Fortress.OrbitTree,
    `Secp384k1Fortress.OrbitTree.run,
    `Secp384k1Fortress.OrbitGenericAdv,
    `Secp384k1Fortress.OrbitGenericAdv.tree,
    `Secp384k1Fortress.OrbitGenericAdv.run,
    `Secp384k1Fortress.orbitWinCount,
    `Secp384k1Fortress.GLVGenericAdv,
    `Secp384k1Fortress.glvWinCount,
    `Secp384k1Fortress.PlainGenericAdv,
    `Secp384k1Fortress.plainWinCount,
    `Secp384k1Fortress.GenericTree,
    `Secp384k1Fortress.GenericTree.run,
    `Secp384k1Fortress.AIGenericAdversary,
    `Secp384k1Fortress.AIGenericAdversary.preprocess,
    `Secp384k1Fortress.AIGenericAdversary.online,
    `Secp384k1Fortress.runOnline,
    `Secp384k1Fortress.onlineWinCount,
    `Secp384k1Fortress.aiTotalWinCount,
    `Secp384k1Fortress.semaevS3,
    `Secp384k1Fortress.semaevS3A,
    `Secp384k1Fortress.semaevS3B,
    `Secp384k1Fortress.semaevS3C,
    `Secp384k1Fortress.p521S3Node,
    `Secp384k1Fortress.p521S3Weight,
    `Secp384k1Fortress.quadResultant,
    `Secp384k1Fortress.semaevS4,
    `Secp384k1Fortress.semaevS4GenCoeffs,
    `Secp384k1Fortress.semaevS4Coeffs,
    `Secp384k1Fortress.quarticDisc,
    `Secp384k1Fortress.semaevS4GenResolventRoot,
    `Secp384k1Fortress.semaevS4ResolventRoot,
    `Secp384k1Fortress.BoxIdx,
    `Secp384k1Fortress.BoxPoly,
    `Secp384k1Fortress.boxDeg,
    `Secp384k1Fortress.boxDec,
    `Secp384k1Fortress.boxInc,
    `Secp384k1Fortress.boxZero,
    `Secp384k1Fortress.wRaiseOp,
    `Secp384k1Fortress.MBoxIdx,
    `Secp384k1Fortress.MBoxPoly,
    `Secp384k1Fortress.mRaiseOp,
    `Secp384k1Fortress.mBoxZero,
    `Secp384k1Fortress.mBoxDelta,
    `Secp384k1Fortress.mBoxOne,
    `Secp384k1Fortress.mBoxTotalDeg,
    `Secp384k1Fortress.mBoxDec,
    `Secp384k1Fortress.mBoxInc,
    `Secp384k1Fortress.mBoxTop,
    `Secp384k1Fortress.varMul,
    `Secp384k1Fortress.truncVarMul,
    `Secp384k1Fortress.allCoords,
    `Secp384k1Fortress.monMul,
    `Secp384k1Fortress.polyMul,
    `Secp384k1Fortress.BoxAlg,
    `Secp384k1Fortress.BoxAlg.val,
    `Secp384k1Fortress.boxAlgCommRing,
    `Secp384k1Fortress.boxConst,
    `Secp384k1Fortress.boxAffine,
    `Secp384k1Fortress.HasMultidegLe,
    `Secp384k1Fortress.HasTotalDegLe,
    `Secp384k1Fortress.MultidegPC,
    `Secp384k1Fortress.TotalDegPC,
    `Secp384k1Fortress.PCStep,
    `Secp384k1Fortress.polySupportSize,
    `Secp384k1Fortress.proofMonomialSize
  ]
  let modelThms : List Name := [
    `Secp384k1Fortress.roasbeefTwistOptB11_n_ne_zero,
    `Secp384k1Fortress.callebtc384k1_n_ne_zero,
    `Secp384k1Fortress.roasbeefMain384k1_n_ne_zero,
    `Secp384k1Fortress.roasbeefSmallC384k1_n_ne_zero,
    `Secp384k1Fortress.roasbeefLeanCert384k1_n_ne_zero,
    `Secp384k1Fortress.p521_n_ne_zero,
    `Secp384k1Fortress.p521_q_twist_ne_zero,
    `Secp384k1Fortress.instNeZeroRoasbeefTwistOptB11N,
    `Secp384k1Fortress.instNeZeroCallebtc384k1N,
    `Secp384k1Fortress.instNeZeroRoasbeefMain384k1N,
    `Secp384k1Fortress.instNeZeroRoasbeefSmallC384k1N,
    `Secp384k1Fortress.instNeZeroRoasbeefLeanCert384k1N,
    `Secp384k1Fortress.instNeZeroP521N,
    `Secp384k1Fortress.instNeZeroP521QTwist,
    `Secp384k1Fortress.varMul_comm,
    `Secp384k1Fortress.polyMul_add_left,
    `Secp384k1Fortress.polyMul_smul_left,
    `Secp384k1Fortress.polyMul_one_left,
    `Secp384k1Fortress.varMul_polyMul,
    `Secp384k1Fortress.varMul_polyMul_right,
    `Secp384k1Fortress.polyMul_add_right,
    `Secp384k1Fortress.polyMul_smul_right,
    `Secp384k1Fortress.polyMul_zero_left,
    `Secp384k1Fortress.polyMul_zero_right,
    `Secp384k1Fortress.polyMul_one_right,
    `Secp384k1Fortress.polyMul_assoc,
    `Secp384k1Fortress.polyMul_comm
  ]
  let checkAxioms (nm : Name) : CommandElabM Unit := do
    for ax in ← Lean.collectAxioms nm do
      unless allowedAxioms.contains ax do
        throwError "Disallowed foundation {ax} used by {nm} in Solution"
  let checkAxiomsIn (env : Environment) (label : String) (nm : Name) : CommandElabM Unit := do
    let axs ← withoutModifyingEnv do
      setEnv env
      Lean.collectAxioms nm
    for ax in axs do
      unless allowedAxioms.contains ax do
        throwError "Disallowed foundation {ax} used by {nm} in {label}"
  for nm in definitionNames do
    let some ciC := envC.find? nm
      | throwError "Missing definition in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing definition in Solution: {nm}"
    unless ciC.levelParams == ciS.levelParams && ciC.type == ciS.type do
      throwError "Universe parameters or type differ for definition {nm}"
    unless ciC.value? == ciS.value? do
      throwError "Kernel expression differs for definition {nm}"
    match ciC, ciS with
    | .inductInfo ivC, .inductInfo ivS =>
        unless ivC.numParams == ivS.numParams && ivC.numIndices == ivS.numIndices &&
            ivC.ctors == ivS.ctors do
          throwError "Inductive metadata or constructor list differs for {nm}"
        for ctor in ivC.ctors do
          let some (.ctorInfo ctorC) := envC.find? ctor
            | throwError "Missing constructor in Challenge: {ctor}"
          let some (.ctorInfo ctorS) := envS.find? ctor
            | throwError "Missing constructor in Solution: {ctor}"
          unless ctorC.levelParams == ctorS.levelParams && ctorC.type == ctorS.type &&
              ctorC.numParams == ctorS.numParams && ctorC.numFields == ctorS.numFields do
            throwError "Constructor signature differs for {ctor}"
          checkAxioms ctor
          checkAxiomsIn envC "Challenge" ctor
    | .defnInfo _, .defnInfo _ => pure ()
    | _, _ => throwError "Unexpected declaration kind for {nm}"
    checkAxioms nm
    checkAxiomsIn envC "Challenge" nm
  for nm in modelThms do
    let some ciC := envC.find? nm
      | throwError "Missing model theorem/instance in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing model theorem/instance in Solution: {nm}"
    unless ciC.levelParams == ciS.levelParams && ciC.type == ciS.type do
      throwError "Universe parameters or type differ for model theorem/instance {nm}"
    checkAxioms nm
    checkAxiomsIn envC "Challenge" nm
  for nm in theoremNames do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or statement type differ for theorem {nm}"
    checkAxioms nm
  logInfo "Audit OK: all 147 Challenge definitions/inductives/projections (matching comparator.json 1-to-1, including all inductive constructors) and all 27 model theorems/instances match Solution identically with zero sorryAx in Challenge definitions, all 49 headline theorems (matching comparator.json 1-to-1) match Solution identically, and all audited Solution foundations lie strictly in {propext, Classical.choice, Quot.sound}."
