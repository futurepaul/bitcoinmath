module

public import Solution
meta import Lean

/-!
Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all foundations of every shared definition, inductive type & constructor,
structure projection, model theorem/instance, and all 31 headline theorems (matching
`comparator.json` 1-to-1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms BitcoinBIP32RPole.norm_mulChar_cubic_quadChar_sum_le
#print axioms BitcoinBIP32RPole.cubic_quadChar_proj_and_jac_hasOpNormLe
#print axioms BitcoinBIP32RPole.secp256k1_seven_not_cube
#print axioms BitcoinBIP32RPole.secp256k1_mulChar_jacobi_vanishing_and_bound
#print axioms BitcoinBIP32RPole.secp256k1_projective_valid_floors
#print axioms BitcoinBIP32RPole.secp256k1_jacobian_valid_floors
#print axioms BitcoinBIP32RPole.secp256k1_shared_bip340_lsb_floors
#print axioms BitcoinBIP32RPole.secp256k1_shared_bip340_msb_floors
#print axioms BitcoinBIP32RPole.p521_shared_bip340_lsb_floors
#print axioms BitcoinBIP32RPole.p521_shared_bip340_msb_floors
#print axioms BitcoinBIP32RPole.bijection_transport_opNorm
#print axioms BitcoinBIP32RPole.bijection_transport_floors
#print axioms BitcoinBIP32RPole.secp256k1_bip32_xpub_unconditional_floors
#print axioms BitcoinBIP32RPole.secp256k1_musig2_frost_adaptor_floors
#print axioms BitcoinBIP32RPole.secp256k1_schnorr_adaptor_floors
#print axioms BitcoinBIP32RPole.p521_bip32_xpub_and_musig2_unconditional_floors
#print axioms BitcoinBIP32RPole.elliptic_rPole_lang_expSum_sharp_weil_normalized
#print axioms BitcoinBIP32RPole.elliptic_rPole_lang_expSum_sharp_weil
#print axioms BitcoinBIP32RPole.cofactor_one_rPole_E1_sharp_weil
#print axioms BitcoinBIP32RPole.secp256k1_rPole_E1_sharp_weil
#print axioms BitcoinBIP32RPole.p521_rPole_E1_sharp_weil
#print axioms BitcoinBIP32RPole.cofactor_one_hasRPoleCoordBound
#print axioms BitcoinBIP32RPole.multichild_sineProd_fourier_le
#print axioms BitcoinBIP32RPole.multichild_raw_xor_fourier_and_opNorm
#print axioms BitcoinBIP32RPole.secp256k1_and_p521_multichild_independence
#print axioms BitcoinBIP32RPole.secp256k1_multichild_bip32_yParity_floors
#print axioms BitcoinBIP32RPole.secp256k1_multichild_bip32_xLsb_floors
#print axioms BitcoinBIP32RPole.p521_multichild_bip32_yParity_floors
#print axioms BitcoinBIP32RPole.p521_multichild_bip32_xLsb_floors
#print axioms BitcoinBIP32RPole.cofactor_one_multichild_xpub_and_musig2_transport
#print axioms BitcoinBIP32RPole.secp256k1_and_p521_multichild_xpub_and_musig2_floors

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `BitcoinBIP32RPole.norm_mulChar_cubic_quadChar_sum_le,
    `BitcoinBIP32RPole.cubic_quadChar_proj_and_jac_hasOpNormLe,
    `BitcoinBIP32RPole.secp256k1_seven_not_cube,
    `BitcoinBIP32RPole.secp256k1_mulChar_jacobi_vanishing_and_bound,
    `BitcoinBIP32RPole.secp256k1_projective_valid_floors,
    `BitcoinBIP32RPole.secp256k1_jacobian_valid_floors,
    `BitcoinBIP32RPole.secp256k1_shared_bip340_lsb_floors,
    `BitcoinBIP32RPole.secp256k1_shared_bip340_msb_floors,
    `BitcoinBIP32RPole.p521_shared_bip340_lsb_floors,
    `BitcoinBIP32RPole.p521_shared_bip340_msb_floors,
    `BitcoinBIP32RPole.bijection_transport_opNorm,
    `BitcoinBIP32RPole.bijection_transport_floors,
    `BitcoinBIP32RPole.secp256k1_bip32_xpub_unconditional_floors,
    `BitcoinBIP32RPole.secp256k1_musig2_frost_adaptor_floors,
    `BitcoinBIP32RPole.secp256k1_schnorr_adaptor_floors,
    `BitcoinBIP32RPole.p521_bip32_xpub_and_musig2_unconditional_floors,
    `BitcoinBIP32RPole.elliptic_rPole_lang_expSum_sharp_weil_normalized,
    `BitcoinBIP32RPole.elliptic_rPole_lang_expSum_sharp_weil,
    `BitcoinBIP32RPole.cofactor_one_rPole_E1_sharp_weil,
    `BitcoinBIP32RPole.secp256k1_rPole_E1_sharp_weil,
    `BitcoinBIP32RPole.p521_rPole_E1_sharp_weil,
    `BitcoinBIP32RPole.cofactor_one_hasRPoleCoordBound,
    `BitcoinBIP32RPole.multichild_sineProd_fourier_le,
    `BitcoinBIP32RPole.multichild_raw_xor_fourier_and_opNorm,
    `BitcoinBIP32RPole.secp256k1_and_p521_multichild_independence,
    `BitcoinBIP32RPole.secp256k1_multichild_bip32_yParity_floors,
    `BitcoinBIP32RPole.secp256k1_multichild_bip32_xLsb_floors,
    `BitcoinBIP32RPole.p521_multichild_bip32_yParity_floors,
    `BitcoinBIP32RPole.p521_multichild_bip32_xLsb_floors,
    `BitcoinBIP32RPole.cofactor_one_multichild_xpub_and_musig2_transport,
    `BitcoinBIP32RPole.secp256k1_and_p521_multichild_xpub_and_musig2_floors
  ]
  let definitionNames : List Name := [
    `BitcoinBIP32RPole.shortWeierstrass,
    `BitcoinBIP32RPole.affPointX,
    `BitcoinBIP32RPole.affPointY,
    `BitcoinBIP32RPole.affPointEquivOption,
    `BitcoinBIP32RPole.affPointFintype,
    `BitcoinBIP32RPole.shortWeierstrassPointMap,
    `BitcoinBIP32RPole.castWeierstrassHom,
    `BitcoinBIP32RPole.frobRingHom,
    `BitcoinBIP32RPole.frobPtK,
    `BitcoinBIP32RPole.tracePtK,
    `BitcoinBIP32RPole.tracePtBase,
    `BitcoinBIP32RPole.fieldFrobTrace,
    `BitcoinBIP32RPole.langEllipticCharSum,
    `BitcoinBIP32RPole.langEllipticSumSeq,
    `BitcoinBIP32RPole.powModFuel,
    `BitcoinBIP32RPole.factorProd,
    `BitcoinBIP32RPole.secp256k1_p,
    `BitcoinBIP32RPole.secp256k1_n,
    `BitcoinBIP32RPole.secp256k1_Gx,
    `BitcoinBIP32RPole.secp256k1_Gy,
    `BitcoinBIP32RPole.secp256k1_beta,
    `BitcoinBIP32RPole.secp256k1_curve,
    `BitcoinBIP32RPole.secp256k1_affCurve,
    `BitcoinBIP32RPole.secp256k1_G,
    `BitcoinBIP32RPole.p521_p,
    `BitcoinBIP32RPole.p521_a,
    `BitcoinBIP32RPole.p521_b,
    `BitcoinBIP32RPole.p521_n,
    `BitcoinBIP32RPole.p521_Gx,
    `BitcoinBIP32RPole.p521_Gy,
    `BitcoinBIP32RPole.p521_curve,
    `BitcoinBIP32RPole.p521_affCurve,
    `BitcoinBIP32RPole.p521_G,
    `BitcoinBIP32RPole.Cube,
    `BitcoinBIP32RPole.decodeNat,
    `BitcoinBIP32RPole.cubeToZMod,
    `BitcoinBIP32RPole.boolSign,
    `BitcoinBIP32RPole.boolSignMatrix,
    `BitcoinBIP32RPole.HasOpNormLe,
    `BitcoinBIP32RPole.SignRealizes,
    `BitcoinBIP32RPole.signRank,
    `BitcoinBIP32RPole.UPPProtocol,
    `BitcoinBIP32RPole.UPPProtocol.acceptProb,
    `BitcoinBIP32RPole.UPPProtocol.successProb,
    `BitcoinBIP32RPole.UPPProtocol.Computes,
    `BitcoinBIP32RPole.UPPProtocol.depth,
    `BitcoinBIP32RPole.UPPProtocol.leafCount,
    `BitcoinBIP32RPole.evalLTF,
    `BitcoinBIP32RPole.SeparableLTF,
    `BitcoinBIP32RPole.SeparableLTF.a,
    `BitcoinBIP32RPole.SeparableLTF.b,
    `BitcoinBIP32RPole.SeparableLTF.θ,
    `BitcoinBIP32RPole.SeparableLTF.eval,
    `BitcoinBIP32RPole.ThrOfLTF,
    `BitcoinBIP32RPole.ThrOfLTF.gates,
    `BitcoinBIP32RPole.ThrOfLTF.weights,
    `BitcoinBIP32RPole.ThrOfLTF.threshold,
    `BitcoinBIP32RPole.ThrOfLTF.eval,
    `BitcoinBIP32RPole.ThrOfLTF.weightSum,
    `BitcoinBIP32RPole.MajOfLTF,
    `BitcoinBIP32RPole.MajOfLTF.gates,
    `BitcoinBIP32RPole.MajOfLTF.threshold,
    `BitcoinBIP32RPole.MajOfLTF.eval,
    `BitcoinBIP32RPole.linSum,
    `BitcoinBIP32RPole.RealLTF,
    `BitcoinBIP32RPole.RealLTF.w,
    `BitcoinBIP32RPole.RealLTF.θ,
    `BitcoinBIP32RPole.RealLTF.eval,
    `BitcoinBIP32RPole.RealThrOfLTF,
    `BitcoinBIP32RPole.RealThrOfLTF.gates,
    `BitcoinBIP32RPole.RealThrOfLTF.top,
    `BitcoinBIP32RPole.RealThrOfLTF.eval,
    `BitcoinBIP32RPole.sineMask,
    `BitcoinBIP32RPole.secpTaprootYParity,
    `BitcoinBIP32RPole.secpTaprootXLsb,
    `BitcoinBIP32RPole.secpTaprootYParityBits,
    `BitcoinBIP32RPole.secpTaprootXLsbBits,
    `BitcoinBIP32RPole.p521TaprootYParity,
    `BitcoinBIP32RPole.p521TaprootXLsb,
    `BitcoinBIP32RPole.p521TaprootYParityBits,
    `BitcoinBIP32RPole.p521TaprootXLsbBits,
    `BitcoinBIP32RPole.zmodFourier,
    `BitcoinBIP32RPole.mulDivMatrix,
    `BitcoinBIP32RPole.mulDivSqMatrix,
    `BitcoinBIP32RPole.isSquareBool,
    `BitcoinBIP32RPole.secpProjectiveValid,
    `BitcoinBIP32RPole.secpJacobianValid,
    `BitcoinBIP32RPole.cubeToZModUnit,
    `BitcoinBIP32RPole.secpProjectiveValidBits,
    `BitcoinBIP32RPole.secpJacobianValidBits,
    `BitcoinBIP32RPole.ComputesSharedBIP340Bit,
    `BitcoinBIP32RPole.ComputesSharedBIP340BitBits,
    `BitcoinBIP32RPole.secpBip32XpubYParity,
    `BitcoinBIP32RPole.secpBip32XpubXLsb,
    `BitcoinBIP32RPole.secpMuSig2YParity,
    `BitcoinBIP32RPole.secpMuSig2XLsb,
    `BitcoinBIP32RPole.p521Bip32XpubYParity,
    `BitcoinBIP32RPole.p521Bip32XpubXLsb,
    `BitcoinBIP32RPole.p521MuSig2YParity,
    `BitcoinBIP32RPole.p521MuSig2XLsb,
    `BitcoinBIP32RPole.SecpPubKey255,
    `BitcoinBIP32RPole.P521PubKey520,
    `BitcoinBIP32RPole.poleOrd,
    `BitcoinBIP32RPole.rPoleDeg,
    `BitcoinBIP32RPole.multiPoleEvalK,
    `BitcoinBIP32RPole.multiPoleLangCharSum,
    `BitcoinBIP32RPole.multiPoleLangSumSeq,
    `BitcoinBIP32RPole.finXor,
    `BitcoinBIP32RPole.bip32XorParity,
    `BitcoinBIP32RPole.bip32XorMatrix,
    `BitcoinBIP32RPole.bip32XorMatrixBits,
    `BitcoinBIP32RPole.secpYCoord,
    `BitcoinBIP32RPole.secpXCoord,
    `BitcoinBIP32RPole.p521YCoord,
    `BitcoinBIP32RPole.p521XCoord,
    `BitcoinBIP32RPole.secpMultiChildYParity,
    `BitcoinBIP32RPole.secpMultiChildXLsb,
    `BitcoinBIP32RPole.secpMultiChildYParityBits,
    `BitcoinBIP32RPole.secpMultiChildXLsbBits,
    `BitcoinBIP32RPole.p521MultiChildYParity,
    `BitcoinBIP32RPole.p521MultiChildXLsb,
    `BitcoinBIP32RPole.p521MultiChildYParityBits,
    `BitcoinBIP32RPole.p521MultiChildXLsbBits,
    `BitcoinBIP32RPole.secpMultiChildXpubYParity,
    `BitcoinBIP32RPole.secpMultiChildXpubXLsb,
    `BitcoinBIP32RPole.p521MultiChildXpubYParity,
    `BitcoinBIP32RPole.p521MultiChildXpubXLsb,
    `BitcoinBIP32RPole.secpMultiChildMuSig2YParity,
    `BitcoinBIP32RPole.secpMultiChildMuSig2XLsb,
    `BitcoinBIP32RPole.p521MultiChildMuSig2YParity,
    `BitcoinBIP32RPole.p521MultiChildMuSig2XLsb,
    `BitcoinBIP32RPole.HasRPoleCoordBound,
    `BitcoinBIP32RPole.MultiChildConcreteFloors
  ]
  let modelThms : List Name := [
    `BitcoinBIP32RPole.shortWeierstrass_equation_iff,
    `BitcoinBIP32RPole.shortWeierstrass_negY,
    `BitcoinBIP32RPole.shortWeierstrass_addX,
    `BitcoinBIP32RPole.shortWeierstrass_addY,
    `BitcoinBIP32RPole.shortWeierstrass_nonsingular_iff,
    `BitcoinBIP32RPole.shortWeierstrass_nonsingular_map_iff,
    `BitcoinBIP32RPole.shortWeierstrass_slope_map,
    `BitcoinBIP32RPole.frobRingHom_apply,
    `BitcoinBIP32RPole.frobRingHom_algebraMap,
    `BitcoinBIP32RPole.powModFuel_eq,
    `BitcoinBIP32RPole.powModFuel_cast_zmod,
    `BitcoinBIP32RPole.factorProd_pos,
    `BitcoinBIP32RPole.prime_dvd_factorProd,
    `BitcoinBIP32RPole.pocklington_prime,
    `BitcoinBIP32RPole.pocklington_single,
    `BitcoinBIP32RPole.secp256k1_p_prime,
    `BitcoinBIP32RPole.instFactSecp256k1PPrime,
    `BitcoinBIP32RPole.secp256k1_n_ne_zero,
    `BitcoinBIP32RPole.instNeZeroSecp256k1N,
    `BitcoinBIP32RPole.secp256k1_curve_Δ_ne_zero,
    `BitcoinBIP32RPole.secp256k1_G_equation,
    `BitcoinBIP32RPole.secp256k1_G_nonsingular,
    `BitcoinBIP32RPole.secp256k1_G_ne_zero,
    `BitcoinBIP32RPole.p521_p_prime,
    `BitcoinBIP32RPole.instFactP521PPrime,
    `BitcoinBIP32RPole.p521_n_ne_zero,
    `BitcoinBIP32RPole.instNeZeroP521N,
    `BitcoinBIP32RPole.p521_curve_Δ_ne_zero,
    `BitcoinBIP32RPole.p521_G_equation,
    `BitcoinBIP32RPole.p521_G_nonsingular,
    `BitcoinBIP32RPole.p521_G_ne_zero,
    `BitcoinBIP32RPole.decodeNat_lt_two_pow,
    `BitcoinBIP32RPole.secp256k1_two_pow_255_lt_p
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
    let some thmC := envC.find? nm
      | throwError "Missing model theorem/instance in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing model theorem/instance in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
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
  logInfo s!"Audit OK: all {definitionNames.length} Challenge definitions/inductives/projections (matching comparator.json 1-to-1, including all inductive constructors) and {modelThms.length} model theorems/instances match Solution identically with zero sorryAx in Challenge definitions, all {theoremNames.length} headline theorems (matching comparator.json 1-to-1) match Solution identically, and all audited Solution foundations lie strictly in \{propext, Classical.choice, Quot.sound}."
