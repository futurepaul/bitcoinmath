module

public import Solution
meta import Lean

/-!
Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all foundations of every shared definition, inductive type & constructor,
structure projection, sorry-free model theorem/instance, and all 62 headline theorems
(matching `comparator.json` 1-to-1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms RieszWeilMC.walshRieszSum_eq_subsetRieszProd_univ
#print axioms RieszWeilMC.subsetRieszProd_eq_trigPoly
#print axioms RieszWeilMC.fejerKernel_eq_normSq_div
#print axioms RieszWeilMC.norm_fejerKernel_eq_re
#print axioms RieszWeilMC.fejerKernel_prime_avg_le
#print axioms RieszWeilMC.trapezoidal_prime_L1_bound
#print axioms RieszWeilMC.trapezoidal_exact_reproduction_general
#print axioms RieszWeilMC.trapezoidal_exact_reproduction_subset
#print axioms RieszWeilMC.trigPoly_modulus_L1_le_grid_L1
#print axioms RieszWeilMC.subset_riesz_shifted_dyadic_L1_le
#print axioms RieszWeilMC.subset_riesz_dyadic_L1_le
#print axioms RieszWeilMC.walsh_riesz_q4_dyadic_L1_le
#print axioms RieszWeilMC.modulus_walsh_riesz_L1_le_tight
#print axioms RieszWeilMC.modulus_subset_riesz_L1_le
#print axioms RieszWeilMC.discrete_dirichlet_even_grid_L1_le
#print axioms RieszWeilMC.shifted_geometric_modulus_L1_le
#print axioms RieszWeilMC.mc_affine_subspace_collapse
#print axioms RieszWeilMC.mc_lower_of_walsh_flat
#print axioms RieszWeilMC.mc_lower_of_weighted_minorant
#print axioms RieszWeilMC.maj_poly1_lower_of_walsh_flat
#print axioms RieszWeilMC.sineMask_eq_stdAddChar
#print axioms RieszWeilMC.sineMask_mul_lsb_eq_sin
#print axioms RieszWeilMC.sin_sq_le_sin_and_eCircle
#print axioms RieszWeilMC.taproot_cos_sq_minorant
#print axioms RieszWeilMC.bit_j_shifted_sin_minorant
#print axioms RieszWeilMC.smooth_cubic_shift_prod_not_isSquare
#print axioms RieszWeilMC.p521_full_E1_sharp_weil
#print axioms RieszWeilMC.p521_pure_lang_eq_neg_one
#print axioms RieszWeilMC.cofactor_one_validX_walsh_flat
#print axioms RieszWeilMC.cofactor_one_taproot_sym_mc_bound
#print axioms RieszWeilMC.cofactor_one_bip340_lift_x_mc_bound
#print axioms RieszWeilMC.cofactor_one_smul_x_lsb_mc_bound
#print axioms RieszWeilMC.cofactor_one_smul_x_msb_mc_bound
#print axioms RieszWeilMC.cofactor_one_smul_x_any_bit_mc_bound
#print axioms RieszWeilMC.secp256k1_isValidX_walsh_flat
#print axioms RieszWeilMC.p521_isValidX_walsh_flat
#print axioms RieszWeilMC.secp256k1_isValidX_mc_ge_21
#print axioms RieszWeilMC.secp256k1_isValidX_maj_xor_gt
#print axioms RieszWeilMC.p521_isValidX_mc_ge_46
#print axioms RieszWeilMC.p521_isValidX_maj_xor_gt
#print axioms RieszWeilMC.secp256k1_taproot_sym_ecdlp_mc_ge_19
#print axioms RieszWeilMC.p521_taproot_sym_ecdlp_mc_ge_44
#print axioms RieszWeilMC.secp256k1_bip340_lift_x_mc_ge_18
#print axioms RieszWeilMC.p521_bip340_lift_x_mc_ge_43
#print axioms RieszWeilMC.secp256k1_smul_x_lsb_mc_ge_20
#print axioms RieszWeilMC.secp256k1_smul_x_msb_mc_ge_20
#print axioms RieszWeilMC.secp256k1_smul_x_any_bit_mc_ge_12
#print axioms RieszWeilMC.p521_smul_x_lsb_mc_ge_45
#print axioms RieszWeilMC.p521_smul_x_msb_mc_ge_45
#print axioms RieszWeilMC.p521_smul_x_any_bit_mc_ge_36
#print axioms RieszWeilMC.arbitrary_bit_partition_gram_offdiag_le
#print axioms RieszWeilMC.secp256k1_isValidX_arbitrary_partition_signRank_ge_54
#print axioms RieszWeilMC.secp256k1_isValidX_arbitrary_partition_upp_ge_6
#print axioms RieszWeilMC.p521_isValidX_arbitrary_partition_signRank_ge_11760
#print axioms RieszWeilMC.p521_isValidX_arbitrary_partition_upp_ge_14
#print axioms RieszWeilMC.low_d_block_factorized_L1_le
#print axioms RieszWeilMC.cofactor_one_low_d_block_walsh_le
#print axioms RieszWeilMC.secp256k1_smul_low22_mc_ge_25
#print axioms RieszWeilMC.secp256k1_smul_low22_b2_nl_ge_25
#print axioms RieszWeilMC.p521_smul_low81_mc_ge_84
#print axioms RieszWeilMC.p521_smul_low81_b2_nl_ge_84
#print axioms RieszWeilMC.track33_unconditional_bitcoin_p521_master_capstone

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `RieszWeilMC.walshRieszSum_eq_subsetRieszProd_univ,
    `RieszWeilMC.subsetRieszProd_eq_trigPoly,
    `RieszWeilMC.fejerKernel_eq_normSq_div,
    `RieszWeilMC.norm_fejerKernel_eq_re,
    `RieszWeilMC.fejerKernel_prime_avg_le,
    `RieszWeilMC.trapezoidal_prime_L1_bound,
    `RieszWeilMC.trapezoidal_exact_reproduction_general,
    `RieszWeilMC.trapezoidal_exact_reproduction_subset,
    `RieszWeilMC.trigPoly_modulus_L1_le_grid_L1,
    `RieszWeilMC.subset_riesz_shifted_dyadic_L1_le,
    `RieszWeilMC.subset_riesz_dyadic_L1_le,
    `RieszWeilMC.walsh_riesz_q4_dyadic_L1_le,
    `RieszWeilMC.modulus_walsh_riesz_L1_le_tight,
    `RieszWeilMC.modulus_subset_riesz_L1_le,
    `RieszWeilMC.discrete_dirichlet_even_grid_L1_le,
    `RieszWeilMC.shifted_geometric_modulus_L1_le,
    `RieszWeilMC.mc_affine_subspace_collapse,
    `RieszWeilMC.mc_lower_of_walsh_flat,
    `RieszWeilMC.mc_lower_of_weighted_minorant,
    `RieszWeilMC.maj_poly1_lower_of_walsh_flat,
    `RieszWeilMC.sineMask_eq_stdAddChar,
    `RieszWeilMC.sineMask_mul_lsb_eq_sin,
    `RieszWeilMC.sin_sq_le_sin_and_eCircle,
    `RieszWeilMC.taproot_cos_sq_minorant,
    `RieszWeilMC.bit_j_shifted_sin_minorant,
    `RieszWeilMC.smooth_cubic_shift_prod_not_isSquare,
    `RieszWeilMC.p521_full_E1_sharp_weil,
    `RieszWeilMC.p521_pure_lang_eq_neg_one,
    `RieszWeilMC.cofactor_one_validX_walsh_flat,
    `RieszWeilMC.cofactor_one_taproot_sym_mc_bound,
    `RieszWeilMC.cofactor_one_bip340_lift_x_mc_bound,
    `RieszWeilMC.cofactor_one_smul_x_lsb_mc_bound,
    `RieszWeilMC.cofactor_one_smul_x_msb_mc_bound,
    `RieszWeilMC.cofactor_one_smul_x_any_bit_mc_bound,
    `RieszWeilMC.secp256k1_isValidX_walsh_flat,
    `RieszWeilMC.p521_isValidX_walsh_flat,
    `RieszWeilMC.secp256k1_isValidX_mc_ge_21,
    `RieszWeilMC.secp256k1_isValidX_maj_xor_gt,
    `RieszWeilMC.p521_isValidX_mc_ge_46,
    `RieszWeilMC.p521_isValidX_maj_xor_gt,
    `RieszWeilMC.secp256k1_taproot_sym_ecdlp_mc_ge_19,
    `RieszWeilMC.p521_taproot_sym_ecdlp_mc_ge_44,
    `RieszWeilMC.secp256k1_bip340_lift_x_mc_ge_18,
    `RieszWeilMC.p521_bip340_lift_x_mc_ge_43,
    `RieszWeilMC.secp256k1_smul_x_lsb_mc_ge_20,
    `RieszWeilMC.secp256k1_smul_x_msb_mc_ge_20,
    `RieszWeilMC.secp256k1_smul_x_any_bit_mc_ge_12,
    `RieszWeilMC.p521_smul_x_lsb_mc_ge_45,
    `RieszWeilMC.p521_smul_x_msb_mc_ge_45,
    `RieszWeilMC.p521_smul_x_any_bit_mc_ge_36,
    `RieszWeilMC.arbitrary_bit_partition_gram_offdiag_le,
    `RieszWeilMC.secp256k1_isValidX_arbitrary_partition_signRank_ge_54,
    `RieszWeilMC.secp256k1_isValidX_arbitrary_partition_upp_ge_6,
    `RieszWeilMC.p521_isValidX_arbitrary_partition_signRank_ge_11760,
    `RieszWeilMC.p521_isValidX_arbitrary_partition_upp_ge_14,
    `RieszWeilMC.low_d_block_factorized_L1_le,
    `RieszWeilMC.cofactor_one_low_d_block_walsh_le,
    `RieszWeilMC.secp256k1_smul_low22_mc_ge_25,
    `RieszWeilMC.secp256k1_smul_low22_b2_nl_ge_25,
    `RieszWeilMC.p521_smul_low81_mc_ge_84,
    `RieszWeilMC.p521_smul_low81_b2_nl_ge_84,
    `RieszWeilMC.track33_unconditional_bitcoin_p521_master_capstone
  ]
  let definitionNames : List Name := [
    `RieszWeilMC.shortWeierstrass,
    `RieszWeilMC.affPointX,
    `RieszWeilMC.affPointY,
    `RieszWeilMC.powModFuel,
    `RieszWeilMC.factorProd,
    `RieszWeilMC.secp256k1_p,
    `RieszWeilMC.secp256k1_n,
    `RieszWeilMC.secp256k1_Gx,
    `RieszWeilMC.secp256k1_Gy,
    `RieszWeilMC.secp256k1_curve,
    `RieszWeilMC.secp256k1_affCurve,
    `RieszWeilMC.secp256k1_G,
    `RieszWeilMC.p521_p,
    `RieszWeilMC.p521_a,
    `RieszWeilMC.p521_b,
    `RieszWeilMC.p521_n,
    `RieszWeilMC.p521_Gx,
    `RieszWeilMC.p521_Gy,
    `RieszWeilMC.p521_curve,
    `RieszWeilMC.p521_affCurve,
    `RieszWeilMC.p521_G,
    `RieszWeilMC.boolToZ2,
    `RieszWeilMC.z2ToBool,
    `RieszWeilMC.boolVecToZ2,
    `RieszWeilMC.MCAffine,
    `RieszWeilMC.MCAffine.const,
    `RieszWeilMC.MCAffine.mask,
    `RieszWeilMC.MCAffine.eval,
    `RieszWeilMC.MCGate,
    `RieszWeilMC.MCGate.left,
    `RieszWeilMC.MCGate.right,
    `RieszWeilMC.MCProgram,
    `RieszWeilMC.MCProgram.evalWires,
    `RieszWeilMC.MCCircuit,
    `RieszWeilMC.MCCircuit.mcSize,
    `RieszWeilMC.MCCircuit.prog,
    `RieszWeilMC.MCCircuit.outputs,
    `RieszWeilMC.MCCircuit.eval,
    `RieszWeilMC.MCCircuit.computes,
    `RieszWeilMC.B2Op,
    `RieszWeilMC.isEssentialB2Op,
    `RieszWeilMC.isLinearB2Op,
    `RieszWeilMC.isAndTypeB2Op,
    `RieszWeilMC.B2Wire,
    `RieszWeilMC.B2Wire.castSucc,
    `RieszWeilMC.B2Gate,
    `RieszWeilMC.B2Gate.op,
    `RieszWeilMC.B2Gate.left,
    `RieszWeilMC.B2Gate.right,
    `RieszWeilMC.B2Gate.mapWires,
    `RieszWeilMC.B2Program,
    `RieszWeilMC.B2Circuit,
    `RieszWeilMC.B2Circuit.size,
    `RieszWeilMC.B2Circuit.program,
    `RieszWeilMC.B2Circuit.outputs,
    `RieszWeilMC.B2Program.eval,
    `RieszWeilMC.B2Program.trace,
    `RieszWeilMC.B2Circuit.eval,
    `RieszWeilMC.B2Circuit.computes,
    `RieszWeilMC.B2Program.lines,
    `RieszWeilMC.B2Program.nonlinearGateCount,
    `RieszWeilMC.B2Circuit.nonlinearGateCount,
    `RieszWeilMC.linComb,
    `RieszWeilMC.affSubspace,
    `RieszWeilMC.chi,
    `RieszWeilMC.boolSign,
    `RieszWeilMC.boolSignMatrix,
    `RieszWeilMC.SignRealizes,
    `RieszWeilMC.signRank,
    `RieszWeilMC.UPPProtocol,
    `RieszWeilMC.UPPProtocol.acceptProb,
    `RieszWeilMC.UPPProtocol.successProb,
    `RieszWeilMC.UPPProtocol.Computes,
    `RieszWeilMC.UPPProtocol.depth,
    `RieszWeilMC.UPPProtocol.leafCount,
    `RieszWeilMC.eCircle,
    `RieszWeilMC.bitDecode,
    `RieszWeilMC.bitInner,
    `RieszWeilMC.z2SignR,
    `RieszWeilMC.walshRieszSum,
    `RieszWeilMC.subsetRieszProd,
    `RieszWeilMC.fejerKernel,
    `RieszWeilMC.trapKernel,
    `RieszWeilMC.HasBoolDegLe,
    `RieszWeilMC.ComputedByMajOfPolyDeg,
    `RieszWeilMC.vecToBool,
    `RieszWeilMC.sineMask,
    `RieszWeilMC.halfFreq,
    `RieszWeilMC.decodeFinBits,
    `RieszWeilMC.taprootMidScalarBit,
    `RieszWeilMC.isSquareBool,
    `RieszWeilMC.isValidSecpX,
    `RieszWeilMC.secpValidSign,
    `RieszWeilMC.isValidP521X,
    `RieszWeilMC.p521ValidSign,
    `RieszWeilMC.PartitionLeft,
    `RieszWeilMC.PartitionRight,
    `RieszWeilMC.mergePartitionBits,
    `RieszWeilMC.secp256k1SmulLow22,
    `RieszWeilMC.p521SmulLow81
  ]
  let modelThms : List Name := [
    `RieszWeilMC.shortWeierstrass_equation_iff,
    `RieszWeilMC.powModFuel_eq,
    `RieszWeilMC.powModFuel_cast_zmod,
    `RieszWeilMC.factorProd_pos,
    `RieszWeilMC.prime_dvd_factorProd,
    `RieszWeilMC.pocklington_prime,
    `RieszWeilMC.pocklington_single,
    `RieszWeilMC.secp256k1_p_prime,
    `RieszWeilMC.instFactSecp256k1PPrime,
    `RieszWeilMC.secp256k1_n_ne_zero,
    `RieszWeilMC.instNeZeroSecp256k1N,
    `RieszWeilMC.secp256k1_curve_Δ_ne_zero,
    `RieszWeilMC.secp256k1_G_equation,
    `RieszWeilMC.secp256k1_G_nonsingular,
    `RieszWeilMC.secp256k1_G_ne_zero,
    `RieszWeilMC.p521_p_prime,
    `RieszWeilMC.instFactP521PPrime,
    `RieszWeilMC.p521_n_ne_zero,
    `RieszWeilMC.instNeZeroP521N,
    `RieszWeilMC.p521_curve_Δ_ne_zero,
    `RieszWeilMC.p521_G_equation,
    `RieszWeilMC.p521_G_nonsingular,
    `RieszWeilMC.p521_G_ne_zero,
    `RieszWeilMC.instFintypePartitionLeft,
    `RieszWeilMC.instFintypePartitionRight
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
  for nm in modelThms do
    let some ciC := envC.find? nm
      | throwError "Missing model theorem/instance in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing model theorem/instance in Solution: {nm}"
    unless ciC.levelParams == ciS.levelParams && ciC.type == ciS.type do
      throwError "Universe parameters or type differ for model theorem/instance {nm}"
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
  logInfo s!"Audit OK: all {definitionNames.length} Challenge definitions (matching comparator.json 1-to-1, including all inductive constructors & structure projections), all {modelThms.length} sorry-free model theorems/instances, and all {theoremNames.length} headline theorem_names (matching comparator.json 1-to-1) match Solution identically, and all audited Solution foundations lie strictly in {allowedAxioms}."
