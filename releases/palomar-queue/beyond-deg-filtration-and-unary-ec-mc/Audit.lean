module

public import Solution
meta import Lean

/-!
Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all foundations of every shared definition, inductive type & constructor,
structure projection, and all 44 headline theorems (matching `comparator.json` 1-to-1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms BeyondDegUnaryEC.mcProgram_affine_topDegree_blade
#print axioms BeyondDegUnaryEC.mcCircuit_topDegree_blade_det
#print axioms BeyondDegUnaryEC.plucker_three_term_zero
#print axioms BeyondDegUnaryEC.hodge_dual_cross_rank_le_two
#print axioms BeyondDegUnaryEC.mc_ge_add_sub_one_of_plucker_obstruction
#print axioms BeyondDegUnaryEC.b2_nl_ge_add_sub_one_of_plucker_obstruction
#print axioms BeyondDegUnaryEC.mc_ge_add_sub_one_of_crossDet3_obstruction
#print axioms BeyondDegUnaryEC.b2_nl_ge_add_sub_one_of_crossDet3_obstruction
#print axioms BeyondDegUnaryEC.beyondSharpTarget_mc_ge_add_sub_one
#print axioms BeyondDegUnaryEC.modMul_253_mc_ge_21_on_valid
#print axioms BeyondDegUnaryEC.modMul_253_b2_nl_ge_21_on_valid
#print axioms BeyondDegUnaryEC.modMul_509_mc_ge_24_on_valid
#print axioms BeyondDegUnaryEC.modMul_509_b2_nl_ge_24_on_valid
#print axioms BeyondDegUnaryEC.p521_k15_faces_full_span
#print axioms BeyondDegUnaryEC.p521_modMul_mc_ge_1053_on_valid
#print axioms BeyondDegUnaryEC.p521_modMul_mc_ge_1053
#print axioms BeyondDegUnaryEC.p521_modMul_b2_nl_ge_1053_on_valid
#print axioms BeyondDegUnaryEC.p521_modMul_b2_nl_ge_1053
#print axioms BeyondDegUnaryEC.secp256k1_k12_faces_full_span
#print axioms BeyondDegUnaryEC.secp256k1_modMul_mc_ge_518_on_valid
#print axioms BeyondDegUnaryEC.secp256k1_modMul_mc_ge_518
#print axioms BeyondDegUnaryEC.secp256k1_modMul_b2_nl_ge_518_on_valid
#print axioms BeyondDegUnaryEC.secp256k1_modMul_b2_nl_ge_518
#print axioms BeyondDegUnaryEC.mc_ge_d_of_indep_mod_aff
#print axioms BeyondDegUnaryEC.norm_sum_stdAddChar_quadratic_eq_sqrt
#print axioms BeyondDegUnaryEC.quad_walsh_twist_le
#print axioms BeyondDegUnaryEC.quad_preimage_walsh_twist_le
#print axioms BeyondDegUnaryEC.elliptic_aff_walsh_twist_le
#print axioms BeyondDegUnaryEC.paired_sine_minorant
#print axioms BeyondDegUnaryEC.paired_sine_master_mc_and_maj
#print axioms BeyondDegUnaryEC.secp_bit255_band_sin_le
#print axioms BeyondDegUnaryEC.secp256k1_quad_lsb_floors
#print axioms BeyondDegUnaryEC.secp256k1_quad_msb_floors
#print axioms BeyondDegUnaryEC.p521_quad_lsb_floors
#print axioms BeyondDegUnaryEC.p521_quad_msb_floors
#print axioms BeyondDegUnaryEC.secp256k1_quad_low32_and_full_mc_ge_32
#print axioms BeyondDegUnaryEC.secp256k1_quad_low27_track25_sharing_ge_30
#print axioms BeyondDegUnaryEC.p521_quad_low95_and_full_mc_ge_95
#print axioms BeyondDegUnaryEC.p521_quad_low88_track25_sharing_ge_91
#print axioms BeyondDegUnaryEC.secp256k1_qr_sqrt_floors
#print axioms BeyondDegUnaryEC.p521_qr_sqrt_floors
#print axioms BeyondDegUnaryEC.secp256k1_forward_lift_x_floors
#print axioms BeyondDegUnaryEC.p521_forward_decompress_floors
#print axioms BeyondDegUnaryEC.track38_master_capstone

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `BeyondDegUnaryEC.mcProgram_affine_topDegree_blade,
    `BeyondDegUnaryEC.mcCircuit_topDegree_blade_det,
    `BeyondDegUnaryEC.plucker_three_term_zero,
    `BeyondDegUnaryEC.hodge_dual_cross_rank_le_two,
    `BeyondDegUnaryEC.mc_ge_add_sub_one_of_plucker_obstruction,
    `BeyondDegUnaryEC.b2_nl_ge_add_sub_one_of_plucker_obstruction,
    `BeyondDegUnaryEC.mc_ge_add_sub_one_of_crossDet3_obstruction,
    `BeyondDegUnaryEC.b2_nl_ge_add_sub_one_of_crossDet3_obstruction,
    `BeyondDegUnaryEC.beyondSharpTarget_mc_ge_add_sub_one,
    `BeyondDegUnaryEC.modMul_253_mc_ge_21_on_valid,
    `BeyondDegUnaryEC.modMul_253_b2_nl_ge_21_on_valid,
    `BeyondDegUnaryEC.modMul_509_mc_ge_24_on_valid,
    `BeyondDegUnaryEC.modMul_509_b2_nl_ge_24_on_valid,
    `BeyondDegUnaryEC.p521_k15_faces_full_span,
    `BeyondDegUnaryEC.p521_modMul_mc_ge_1053_on_valid,
    `BeyondDegUnaryEC.p521_modMul_mc_ge_1053,
    `BeyondDegUnaryEC.p521_modMul_b2_nl_ge_1053_on_valid,
    `BeyondDegUnaryEC.p521_modMul_b2_nl_ge_1053,
    `BeyondDegUnaryEC.secp256k1_k12_faces_full_span,
    `BeyondDegUnaryEC.secp256k1_modMul_mc_ge_518_on_valid,
    `BeyondDegUnaryEC.secp256k1_modMul_mc_ge_518,
    `BeyondDegUnaryEC.secp256k1_modMul_b2_nl_ge_518_on_valid,
    `BeyondDegUnaryEC.secp256k1_modMul_b2_nl_ge_518,
    `BeyondDegUnaryEC.mc_ge_d_of_indep_mod_aff,
    `BeyondDegUnaryEC.norm_sum_stdAddChar_quadratic_eq_sqrt,
    `BeyondDegUnaryEC.quad_walsh_twist_le,
    `BeyondDegUnaryEC.quad_preimage_walsh_twist_le,
    `BeyondDegUnaryEC.elliptic_aff_walsh_twist_le,
    `BeyondDegUnaryEC.paired_sine_minorant,
    `BeyondDegUnaryEC.paired_sine_master_mc_and_maj,
    `BeyondDegUnaryEC.secp_bit255_band_sin_le,
    `BeyondDegUnaryEC.secp256k1_quad_lsb_floors,
    `BeyondDegUnaryEC.secp256k1_quad_msb_floors,
    `BeyondDegUnaryEC.p521_quad_lsb_floors,
    `BeyondDegUnaryEC.p521_quad_msb_floors,
    `BeyondDegUnaryEC.secp256k1_quad_low32_and_full_mc_ge_32,
    `BeyondDegUnaryEC.secp256k1_quad_low27_track25_sharing_ge_30,
    `BeyondDegUnaryEC.p521_quad_low95_and_full_mc_ge_95,
    `BeyondDegUnaryEC.p521_quad_low88_track25_sharing_ge_91,
    `BeyondDegUnaryEC.secp256k1_qr_sqrt_floors,
    `BeyondDegUnaryEC.p521_qr_sqrt_floors,
    `BeyondDegUnaryEC.secp256k1_forward_lift_x_floors,
    `BeyondDegUnaryEC.p521_forward_decompress_floors,
    `BeyondDegUnaryEC.track38_master_capstone
  ]
  let definitionNames : List Name := [
    `BeyondDegUnaryEC.SecpCert12.BinTree,
    `BeyondDegUnaryEC.SecpCert12.BinTree.get,
    `BeyondDegUnaryEC.SecpCert12.faceMasksTree,
    `BeyondDegUnaryEC.SecpCert12.faceWidthsTree,
    `BeyondDegUnaryEC.SecpCert12.faceMask,
    `BeyondDegUnaryEC.SecpCert12.faceWidth,
    `BeyondDegUnaryEC.boolToZ2,
    `BeyondDegUnaryEC.z2ToBool,
    `BeyondDegUnaryEC.MCAffine,
    `BeyondDegUnaryEC.MCAffine.const,
    `BeyondDegUnaryEC.MCAffine.mask,
    `BeyondDegUnaryEC.MCAffine.eval,
    `BeyondDegUnaryEC.MCGate,
    `BeyondDegUnaryEC.MCGate.left,
    `BeyondDegUnaryEC.MCGate.right,
    `BeyondDegUnaryEC.MCProgram,
    `BeyondDegUnaryEC.MCProgram.evalWires,
    `BeyondDegUnaryEC.MCCircuit,
    `BeyondDegUnaryEC.MCCircuit.mcSize,
    `BeyondDegUnaryEC.MCCircuit.prog,
    `BeyondDegUnaryEC.MCCircuit.outputs,
    `BeyondDegUnaryEC.MCCircuit.eval,
    `BeyondDegUnaryEC.MCCircuit.computesOn,
    `BeyondDegUnaryEC.MCCircuit.computes,
    `BeyondDegUnaryEC.B2Op,
    `BeyondDegUnaryEC.isEssentialB2Op,
    `BeyondDegUnaryEC.isLinearB2Op,
    `BeyondDegUnaryEC.isAndTypeB2Op,
    `BeyondDegUnaryEC.B2Wire,
    `BeyondDegUnaryEC.instDecidableEqB2Wire,
    `BeyondDegUnaryEC.B2Wire.castSucc,
    `BeyondDegUnaryEC.B2Gate,
    `BeyondDegUnaryEC.B2Gate.op,
    `BeyondDegUnaryEC.B2Gate.left,
    `BeyondDegUnaryEC.B2Gate.right,
    `BeyondDegUnaryEC.B2Gate.mapWires,
    `BeyondDegUnaryEC.B2Program,
    `BeyondDegUnaryEC.B2Circuit,
    `BeyondDegUnaryEC.B2Circuit.size,
    `BeyondDegUnaryEC.B2Circuit.program,
    `BeyondDegUnaryEC.B2Circuit.outputs,
    `BeyondDegUnaryEC.B2Program.eval,
    `BeyondDegUnaryEC.B2Program.trace,
    `BeyondDegUnaryEC.B2Circuit.eval,
    `BeyondDegUnaryEC.B2Circuit.computesOn,
    `BeyondDegUnaryEC.B2Circuit.computes,
    `BeyondDegUnaryEC.B2Program.lines,
    `BeyondDegUnaryEC.B2Program.nonlinearGateCount,
    `BeyondDegUnaryEC.B2Circuit.nonlinearGateCount,
    `BeyondDegUnaryEC.linComb,
    `BeyondDegUnaryEC.affSubspace,
    `BeyondDegUnaryEC.F2Fun,
    `BeyondDegUnaryEC.monom,
    `BeyondDegUnaryEC.PolyLe,
    `BeyondDegUnaryEC.CoordFace,
    `BeyondDegUnaryEC.CoordFace.base,
    `BeyondDegUnaryEC.CoordFace.free,
    `BeyondDegUnaryEC.CoordFace.dim,
    `BeyondDegUnaryEC.facePoints,
    `BeyondDegUnaryEC.faceSum,
    `BeyondDegUnaryEC.faceRow,
    `BeyondDegUnaryEC.linProd,
    `BeyondDegUnaryEC.det3Z2,
    `BeyondDegUnaryEC.gf2Basis,
    `BeyondDegUnaryEC.beyondSharpTarget,
    `BeyondDegUnaryEC.bitsVal,
    `BeyondDegUnaryEC.natToBits,
    `BeyondDegUnaryEC.fstBits,
    `BeyondDegUnaryEC.sndBits,
    `BeyondDegUnaryEC.pairBits,
    `BeyondDegUnaryEC.ValidModMulPair,
    `BeyondDegUnaryEC.modMulBits,
    `BeyondDegUnaryEC.rectFace,
    `BeyondDegUnaryEC.p521Mod,
    `BeyondDegUnaryEC.ValidP521Pair,
    `BeyondDegUnaryEC.p521MulBits,
    `BeyondDegUnaryEC.p521RotFace15,
    `BeyondDegUnaryEC.secp256k1P,
    `BeyondDegUnaryEC.ValidSecp256k1Pair,
    `BeyondDegUnaryEC.secp256k1MulBits,
    `BeyondDegUnaryEC.secp256k1Faces12,
    `BeyondDegUnaryEC.eCircle,
    `BeyondDegUnaryEC.bitDecode,
    `BeyondDegUnaryEC.bitEncode,
    `BeyondDegUnaryEC.bitInner,
    `BeyondDegUnaryEC.z2SignR,
    `BeyondDegUnaryEC.walshRieszSum,
    `BeyondDegUnaryEC.HasBoolDegLe,
    `BeyondDegUnaryEC.ComputedByMajOfPolyDeg,
    `BeyondDegUnaryEC.sineMask,
    `BeyondDegUnaryEC.halfFreq,
    `BeyondDegUnaryEC.shortWeierstrass,
    `BeyondDegUnaryEC.ellipticAffSub,
    `BeyondDegUnaryEC.evenTwin,
    `BeyondDegUnaryEC.smallTwin,
    `BeyondDegUnaryEC.pairedSineAgree,
    `BeyondDegUnaryEC.pairedSineMinor,
    `BeyondDegUnaryEC.secp256k1_p,
    `BeyondDegUnaryEC.p521_p,
    `BeyondDegUnaryEC.p521_b,
    `BeyondDegUnaryEC.secpQuadLSB,
    `BeyondDegUnaryEC.secpQuadMSB,
    `BeyondDegUnaryEC.p521QuadLSB,
    `BeyondDegUnaryEC.p521QuadMSB,
    `BeyondDegUnaryEC.secpQuadLow,
    `BeyondDegUnaryEC.p521QuadLow,
    `BeyondDegUnaryEC.secpQuadFull,
    `BeyondDegUnaryEC.p521QuadFull,
    `BeyondDegUnaryEC.canonicalEvenSqrt,
    `BeyondDegUnaryEC.canonicalSmallSqrt,
    `BeyondDegUnaryEC.secpSqrtEvenMSB,
    `BeyondDegUnaryEC.secpSqrtSmallLSB,
    `BeyondDegUnaryEC.p521SqrtEvenMSB,
    `BeyondDegUnaryEC.p521SqrtSmallLSB,
    `BeyondDegUnaryEC.secpLiftXEvenMSB,
    `BeyondDegUnaryEC.secpLiftXSmallLSB,
    `BeyondDegUnaryEC.p521DecompressEvenMSB,
    `BeyondDegUnaryEC.p521DecompressSmallLSB
  ]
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
          checkAxiomsIn envS "Solution" ctor
          checkAxiomsIn envC "Challenge" ctor
    | .defnInfo _, .defnInfo _ => pure ()
    | _, _ => throwError "Unexpected declaration kind for {nm}"
    checkAxiomsIn envS "Solution" nm
    checkAxiomsIn envC "Challenge" nm
  for nm in theoremNames do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or statement type differ for theorem {nm}"
    checkAxiomsIn envS "Solution" nm
  logInfo s!"Audit OK: all {definitionNames.length} Challenge definitions (matching comparator.json 1-to-1, including all inductive constructors & structure projections) and all {theoremNames.length} headline theorem_names (matching comparator.json 1-to-1) match Solution identically, and all audited Challenge definitions and Solution foundations lie strictly in {allowedAxioms}."
