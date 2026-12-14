module

public import Solution
meta import Lean

/-!
Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all axioms of every shared definition, type, instance, model theorem, and
headline theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms BitcoinTaprootFullE1.elliptic_lang_expSum_sharp_weil_eta_ne_zero
#print axioms BitcoinTaprootFullE1.elliptic_lang_expSum_sharp_weil_eta_eq_zero
#print axioms BitcoinTaprootFullE1.elliptic_lang_expSum_zero_zero_eq_neg_one
#print axioms BitcoinTaprootFullE1.cofactor_one_full_E1_sharp_weil
#print axioms BitcoinTaprootFullE1.nist_type_a_neg3_full_E1_sharp_weil
#print axioms BitcoinTaprootFullE1.secp256k1_full_E1_sharp_weil
#print axioms BitcoinTaprootFullE1.p521_full_E1_sharp_weil
#print axioms BitcoinTaprootFullE1.secp256k1_yParity_exact_balance
#print axioms BitcoinTaprootFullE1.secp256k1_xLsb_unconditional_equidistribution
#print axioms BitcoinTaprootFullE1.secp256k1_taproot_yParity_unconditional_floors
#print axioms BitcoinTaprootFullE1.secp256k1_taproot_xLsb_unconditional_floors
#print axioms BitcoinTaprootFullE1.secp256k1_taproot_direct_signMatrix_opNorm_unconditional
#print axioms BitcoinTaprootFullE1.p521_taproot_yParity_unconditional_floors
#print axioms BitcoinTaprootFullE1.p521_taproot_xLsb_unconditional_floors

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theorems : List Name := [
    `BitcoinTaprootFullE1.elliptic_lang_expSum_sharp_weil_eta_ne_zero,
    `BitcoinTaprootFullE1.elliptic_lang_expSum_sharp_weil_eta_eq_zero,
    `BitcoinTaprootFullE1.elliptic_lang_expSum_zero_zero_eq_neg_one,
    `BitcoinTaprootFullE1.cofactor_one_full_E1_sharp_weil,
    `BitcoinTaprootFullE1.nist_type_a_neg3_full_E1_sharp_weil,
    `BitcoinTaprootFullE1.secp256k1_full_E1_sharp_weil,
    `BitcoinTaprootFullE1.p521_full_E1_sharp_weil,
    `BitcoinTaprootFullE1.secp256k1_yParity_exact_balance,
    `BitcoinTaprootFullE1.secp256k1_xLsb_unconditional_equidistribution,
    `BitcoinTaprootFullE1.secp256k1_taproot_yParity_unconditional_floors,
    `BitcoinTaprootFullE1.secp256k1_taproot_xLsb_unconditional_floors,
    `BitcoinTaprootFullE1.secp256k1_taproot_direct_signMatrix_opNorm_unconditional,
    `BitcoinTaprootFullE1.p521_taproot_yParity_unconditional_floors,
    `BitcoinTaprootFullE1.p521_taproot_xLsb_unconditional_floors
  ]
  let defs : List Name := [
    `BitcoinTaprootFullE1.shortWeierstrass,
    `BitcoinTaprootFullE1.affPointX,
    `BitcoinTaprootFullE1.affPointY,
    `BitcoinTaprootFullE1.affPointEquivOption,
    `BitcoinTaprootFullE1.affPointFintype,
    `BitcoinTaprootFullE1.shortWeierstrassPointMap,
    `BitcoinTaprootFullE1.castWeierstrassHom,
    `BitcoinTaprootFullE1.frobRingHom,
    `BitcoinTaprootFullE1.frobPtK,
    `BitcoinTaprootFullE1.tracePtK,
    `BitcoinTaprootFullE1.tracePtBase,
    `BitcoinTaprootFullE1.fieldFrobTrace,
    `BitcoinTaprootFullE1.langEllipticCharSum,
    `BitcoinTaprootFullE1.langEllipticSumSeq,
    `BitcoinTaprootFullE1.powModFuel,
    `BitcoinTaprootFullE1.factorProd,
    `BitcoinTaprootFullE1.secp256k1_p,
    `BitcoinTaprootFullE1.secp256k1_n,
    `BitcoinTaprootFullE1.secp256k1_Gx,
    `BitcoinTaprootFullE1.secp256k1_Gy,
    `BitcoinTaprootFullE1.instFactSecp256k1PPrime,
    `BitcoinTaprootFullE1.instNeZeroSecp256k1N,
    `BitcoinTaprootFullE1.secp256k1_curve,
    `BitcoinTaprootFullE1.secp256k1_affCurve,
    `BitcoinTaprootFullE1.secp256k1_G,
    `BitcoinTaprootFullE1.p521_p,
    `BitcoinTaprootFullE1.p521_a,
    `BitcoinTaprootFullE1.p521_b,
    `BitcoinTaprootFullE1.p521_n,
    `BitcoinTaprootFullE1.p521_Gx,
    `BitcoinTaprootFullE1.p521_Gy,
    `BitcoinTaprootFullE1.instFactP521PPrime,
    `BitcoinTaprootFullE1.instNeZeroP521N,
    `BitcoinTaprootFullE1.p521_curve,
    `BitcoinTaprootFullE1.p521_affCurve,
    `BitcoinTaprootFullE1.p521_G,
    `BitcoinTaprootFullE1.Cube,
    `BitcoinTaprootFullE1.decodeNat,
    `BitcoinTaprootFullE1.cubeToZMod,
    `BitcoinTaprootFullE1.boolSign,
    `BitcoinTaprootFullE1.boolSignMatrix,
    `BitcoinTaprootFullE1.HasOpNormLe,
    `BitcoinTaprootFullE1.SignRealizes,
    `BitcoinTaprootFullE1.signRank,
    `BitcoinTaprootFullE1.UPPProtocol,
    `BitcoinTaprootFullE1.UPPProtocol.leaf,
    `BitcoinTaprootFullE1.UPPProtocol.alice,
    `BitcoinTaprootFullE1.UPPProtocol.bob,
    `BitcoinTaprootFullE1.UPPProtocol.acceptProb,
    `BitcoinTaprootFullE1.UPPProtocol.successProb,
    `BitcoinTaprootFullE1.UPPProtocol.Computes,
    `BitcoinTaprootFullE1.UPPProtocol.depth,
    `BitcoinTaprootFullE1.UPPProtocol.leafCount,
    `BitcoinTaprootFullE1.evalLTF,
    `BitcoinTaprootFullE1.SeparableLTF,
    `BitcoinTaprootFullE1.SeparableLTF.mk,
    `BitcoinTaprootFullE1.SeparableLTF.eval,
    `BitcoinTaprootFullE1.ThrOfLTF,
    `BitcoinTaprootFullE1.ThrOfLTF.mk,
    `BitcoinTaprootFullE1.ThrOfLTF.eval,
    `BitcoinTaprootFullE1.ThrOfLTF.weightSum,
    `BitcoinTaprootFullE1.MajOfLTF,
    `BitcoinTaprootFullE1.MajOfLTF.mk,
    `BitcoinTaprootFullE1.MajOfLTF.eval,
    `BitcoinTaprootFullE1.linSum,
    `BitcoinTaprootFullE1.RealLTF,
    `BitcoinTaprootFullE1.RealLTF.mk,
    `BitcoinTaprootFullE1.RealLTF.eval,
    `BitcoinTaprootFullE1.RealThrOfLTF,
    `BitcoinTaprootFullE1.RealThrOfLTF.mk,
    `BitcoinTaprootFullE1.RealThrOfLTF.eval,
    `BitcoinTaprootFullE1.sineMask,
    `BitcoinTaprootFullE1.secpTaprootYParity,
    `BitcoinTaprootFullE1.secpTaprootXLsb,
    `BitcoinTaprootFullE1.secpTaprootYParityBits,
    `BitcoinTaprootFullE1.secpTaprootXLsbBits,
    `BitcoinTaprootFullE1.p521TaprootYParity,
    `BitcoinTaprootFullE1.p521TaprootXLsb,
    `BitcoinTaprootFullE1.p521TaprootYParityBits,
    `BitcoinTaprootFullE1.p521TaprootXLsbBits
  ]
  let modelThms : List Name := [
    `BitcoinTaprootFullE1.shortWeierstrass_equation_iff,
    `BitcoinTaprootFullE1.shortWeierstrass_negY,
    `BitcoinTaprootFullE1.shortWeierstrass_addX,
    `BitcoinTaprootFullE1.shortWeierstrass_addY,
    `BitcoinTaprootFullE1.shortWeierstrass_nonsingular_iff,
    `BitcoinTaprootFullE1.shortWeierstrass_nonsingular_map_iff,
    `BitcoinTaprootFullE1.shortWeierstrass_slope_map,
    `BitcoinTaprootFullE1.frobRingHom_apply,
    `BitcoinTaprootFullE1.frobRingHom_algebraMap,
    `BitcoinTaprootFullE1.powModFuel_eq,
    `BitcoinTaprootFullE1.powModFuel_cast_zmod,
    `BitcoinTaprootFullE1.factorProd_pos,
    `BitcoinTaprootFullE1.prime_dvd_factorProd,
    `BitcoinTaprootFullE1.pocklington_prime,
    `BitcoinTaprootFullE1.pocklington_single,
    `BitcoinTaprootFullE1.secp256k1_p_prime,
    `BitcoinTaprootFullE1.secp256k1_n_ne_zero,
    `BitcoinTaprootFullE1.secp256k1_curve_Δ_ne_zero,
    `BitcoinTaprootFullE1.secp256k1_G_equation,
    `BitcoinTaprootFullE1.secp256k1_G_nonsingular,
    `BitcoinTaprootFullE1.secp256k1_G_ne_zero,
    `BitcoinTaprootFullE1.p521_p_prime,
    `BitcoinTaprootFullE1.p521_n_ne_zero,
    `BitcoinTaprootFullE1.p521_curve_Δ_ne_zero,
    `BitcoinTaprootFullE1.p521_G_equation,
    `BitcoinTaprootFullE1.p521_G_nonsingular,
    `BitcoinTaprootFullE1.p521_G_ne_zero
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
  for nm in defs do
    let some ciC := envC.find? nm
      | throwError "Missing definition in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing definition in Solution: {nm}"
    unless ciC.levelParams == ciS.levelParams && ciC.type == ciS.type do
      throwError "Universe parameters or type differ for definition {nm}"
    unless ciC.value? == ciS.value? do
      throwError "Kernel expression differs for definition {nm}"
    checkAxioms nm
    checkAxiomsIn envC "Challenge" nm
  for nm in modelThms do
    let some thmC := envC.find? nm
      | throwError "Missing model theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing model theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or type differ for model theorem {nm}"
    checkAxioms nm
    checkAxiomsIn envC "Challenge" nm
  for nm in theorems do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or statement type differ for theorem {nm}"
    checkAxioms nm
  logInfo s!"Audit OK: all {defs.length} Challenge definitions/types/instances and {modelThms.length} model theorems match Solution identically with zero sorryAx in Challenge definitions, all {theorems.length} headline theorems match Solution identically, and all audited Solution foundations lie strictly in \{propext, Classical.choice, Quot.sound}."
