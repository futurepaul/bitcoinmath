module

public import Solution
meta import Lean

/-!
Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all foundations of every shared definition, inductive type & constructor,
structure projection, model theorem/instance, and all 60 headline theorems (matching
`comparator.json` 1-to-1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms BlockSquaring.trapKernel_reproduces_walshRieszSum
#print axioms BlockSquaring.trapKernel_prime_L1_subprime_le
#print axioms BlockSquaring.walshRiesz_dyadic_L1_le_1term
#print axioms BlockSquaring.walshRiesz_dyadic_L1_le_2term
#print axioms BlockSquaring.prime_walshRiesz_L1_subprime_1term
#print axioms BlockSquaring.prime_walshRiesz_L1_subprime_2term
#print axioms BlockSquaring.weierstrass_cubic_shift_not_isSquare
#print axioms BlockSquaring.p521_shift_resultant_no_roots
#print axioms BlockSquaring.p521_cubic_ne_zero
#print axioms BlockSquaring.p521_2shift_globally_smooth
#print axioms BlockSquaring.p521_globallyShiftSmooth
#print axioms BlockSquaring.secp256k1_shift_resultant_no_roots
#print axioms BlockSquaring.secp256k1_cubic_ne_zero
#print axioms BlockSquaring.secp256k1_2shift_globally_smooth
#print axioms BlockSquaring.secp256k1_globallyShiftSmooth
#print axioms BlockSquaring.shifted_cubic_finset_prod_not_isSquare
#print axioms BlockSquaring.deg2_block_squaring_corr_le
#print axioms BlockSquaring.deg_d_block_squaring_corr_le
#print axioms BlockSquaring.deg3_block_squaring_corr_le
#print axioms BlockSquaring.intThreshold_polyDeg_nat_ge
#print axioms BlockSquaring.majOfPolyDeg_nat_ge
#print axioms BlockSquaring.mcCircuit_helper_collapse_deg2
#print axioms BlockSquaring.helperGateCount_nat_ge_of_deg2_corr
#print axioms BlockSquaring.isValidSecpXMod_eq_true_iff
#print axioms BlockSquaring.isValidSecpXStrict_eq_true_iff
#print axioms BlockSquaring.isValidP521XMod_eq_true_iff
#print axioms BlockSquaring.isValidP521XStrict_eq_true_iff
#print axioms BlockSquaring.secp256k1_deg2_corr_1term_255
#print axioms BlockSquaring.secp256k1_deg2_corr_2term_255
#print axioms BlockSquaring.secp256k1_deg2_corr_2term_256_strict
#print axioms BlockSquaring.p521_deg2_corr_1term_520
#print axioms BlockSquaring.p521_deg2_corr_2term_520
#print axioms BlockSquaring.p521_deg2_corr_2term_521_strict
#print axioms BlockSquaring.secp256k1_deg3_corr_2term_255
#print axioms BlockSquaring.secp256k1_deg3_corr_2term_256_strict
#print axioms BlockSquaring.p521_deg3_corr_1term_520
#print axioms BlockSquaring.p521_deg3_corr_2term_520
#print axioms BlockSquaring.p521_deg3_corr_2term_521_strict
#print axioms BlockSquaring.secp256k1_255_thr_poly2_ge_62
#print axioms BlockSquaring.secp256k1_255_thr_poly2_ge_69
#print axioms BlockSquaring.secp256k1_255_maj_poly2_ge_69
#print axioms BlockSquaring.secp256k1_256_strict_thr_poly2_ge_79
#print axioms BlockSquaring.secp256k1_256_strict_maj_poly2_ge_79
#print axioms BlockSquaring.secp256k1_255_helper_ands_ge_6
#print axioms BlockSquaring.secp256k1_255_helper_ands_ge_7
#print axioms BlockSquaring.secp256k1_256_strict_helper_ands_ge_7
#print axioms BlockSquaring.secp256k1_255_thr_poly3_ge_5
#print axioms BlockSquaring.secp256k1_256_strict_thr_poly3_ge_5
#print axioms BlockSquaring.p521_520_thr_poly2_ge_13643
#print axioms BlockSquaring.p521_520_thr_poly2_ge_17330
#print axioms BlockSquaring.p521_520_maj_poly2_ge_17330
#print axioms BlockSquaring.p521_521_strict_thr_poly2_ge_19929
#print axioms BlockSquaring.p521_521_strict_maj_poly2_ge_19929
#print axioms BlockSquaring.p521_520_helper_ands_ge_14
#print axioms BlockSquaring.p521_520_helper_ands_ge_15
#print axioms BlockSquaring.p521_521_strict_helper_ands_ge_15
#print axioms BlockSquaring.p521_520_thr_poly3_ge_41
#print axioms BlockSquaring.p521_520_thr_poly3_ge_45
#print axioms BlockSquaring.p521_521_strict_thr_poly3_ge_48
#print axioms BlockSquaring.track34_master_capstone

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `BlockSquaring.trapKernel_reproduces_walshRieszSum,
    `BlockSquaring.trapKernel_prime_L1_subprime_le,
    `BlockSquaring.walshRiesz_dyadic_L1_le_1term,
    `BlockSquaring.walshRiesz_dyadic_L1_le_2term,
    `BlockSquaring.prime_walshRiesz_L1_subprime_1term,
    `BlockSquaring.prime_walshRiesz_L1_subprime_2term,
    `BlockSquaring.weierstrass_cubic_shift_not_isSquare,
    `BlockSquaring.p521_shift_resultant_no_roots,
    `BlockSquaring.p521_cubic_ne_zero,
    `BlockSquaring.p521_2shift_globally_smooth,
    `BlockSquaring.p521_globallyShiftSmooth,
    `BlockSquaring.secp256k1_shift_resultant_no_roots,
    `BlockSquaring.secp256k1_cubic_ne_zero,
    `BlockSquaring.secp256k1_2shift_globally_smooth,
    `BlockSquaring.secp256k1_globallyShiftSmooth,
    `BlockSquaring.shifted_cubic_finset_prod_not_isSquare,
    `BlockSquaring.deg2_block_squaring_corr_le,
    `BlockSquaring.deg_d_block_squaring_corr_le,
    `BlockSquaring.deg3_block_squaring_corr_le,
    `BlockSquaring.intThreshold_polyDeg_nat_ge,
    `BlockSquaring.majOfPolyDeg_nat_ge,
    `BlockSquaring.mcCircuit_helper_collapse_deg2,
    `BlockSquaring.helperGateCount_nat_ge_of_deg2_corr,
    `BlockSquaring.isValidSecpXMod_eq_true_iff,
    `BlockSquaring.isValidSecpXStrict_eq_true_iff,
    `BlockSquaring.isValidP521XMod_eq_true_iff,
    `BlockSquaring.isValidP521XStrict_eq_true_iff,
    `BlockSquaring.secp256k1_deg2_corr_1term_255,
    `BlockSquaring.secp256k1_deg2_corr_2term_255,
    `BlockSquaring.secp256k1_deg2_corr_2term_256_strict,
    `BlockSquaring.p521_deg2_corr_1term_520,
    `BlockSquaring.p521_deg2_corr_2term_520,
    `BlockSquaring.p521_deg2_corr_2term_521_strict,
    `BlockSquaring.secp256k1_deg3_corr_2term_255,
    `BlockSquaring.secp256k1_deg3_corr_2term_256_strict,
    `BlockSquaring.p521_deg3_corr_1term_520,
    `BlockSquaring.p521_deg3_corr_2term_520,
    `BlockSquaring.p521_deg3_corr_2term_521_strict,
    `BlockSquaring.secp256k1_255_thr_poly2_ge_62,
    `BlockSquaring.secp256k1_255_thr_poly2_ge_69,
    `BlockSquaring.secp256k1_255_maj_poly2_ge_69,
    `BlockSquaring.secp256k1_256_strict_thr_poly2_ge_79,
    `BlockSquaring.secp256k1_256_strict_maj_poly2_ge_79,
    `BlockSquaring.secp256k1_255_helper_ands_ge_6,
    `BlockSquaring.secp256k1_255_helper_ands_ge_7,
    `BlockSquaring.secp256k1_256_strict_helper_ands_ge_7,
    `BlockSquaring.secp256k1_255_thr_poly3_ge_5,
    `BlockSquaring.secp256k1_256_strict_thr_poly3_ge_5,
    `BlockSquaring.p521_520_thr_poly2_ge_13643,
    `BlockSquaring.p521_520_thr_poly2_ge_17330,
    `BlockSquaring.p521_520_maj_poly2_ge_17330,
    `BlockSquaring.p521_521_strict_thr_poly2_ge_19929,
    `BlockSquaring.p521_521_strict_maj_poly2_ge_19929,
    `BlockSquaring.p521_520_helper_ands_ge_14,
    `BlockSquaring.p521_520_helper_ands_ge_15,
    `BlockSquaring.p521_521_strict_helper_ands_ge_15,
    `BlockSquaring.p521_520_thr_poly3_ge_41,
    `BlockSquaring.p521_520_thr_poly3_ge_45,
    `BlockSquaring.p521_521_strict_thr_poly3_ge_48,
    `BlockSquaring.track34_master_capstone
  ]
  let definitionNames : List Name := [
    `BlockSquaring.powModFuel,
    `BlockSquaring.factorProd,
    `BlockSquaring.secp256k1_p,
    `BlockSquaring.p521_p,
    `BlockSquaring.p521_b,
    `BlockSquaring.boolToZ2,
    `BlockSquaring.z2ToBool,
    `BlockSquaring.MCAffine,
    `BlockSquaring.MCAffine.const,
    `BlockSquaring.MCAffine.mask,
    `BlockSquaring.MCAffine.eval,
    `BlockSquaring.MCGate,
    `BlockSquaring.MCGate.left,
    `BlockSquaring.MCGate.right,
    `BlockSquaring.MCProgram,
    `BlockSquaring.MCProgram.evalWires,
    `BlockSquaring.MCCircuit,
    `BlockSquaring.MCCircuit.mcSize,
    `BlockSquaring.MCCircuit.prog,
    `BlockSquaring.MCCircuit.outputs,
    `BlockSquaring.MCCircuit.eval,
    `BlockSquaring.MCCircuit.computes,
    `BlockSquaring.eCircle,
    `BlockSquaring.bitDecode,
    `BlockSquaring.bitInner,
    `BlockSquaring.z2SignR,
    `BlockSquaring.walshRieszSum,
    `BlockSquaring.fejerKernel,
    `BlockSquaring.trapKernel,
    `BlockSquaring.shiftedWeierstrassPoly,
    `BlockSquaring.GloballyShiftSmooth,
    `BlockSquaring.HasBoolDegLe,
    `BlockSquaring.iterBlockBound,
    `BlockSquaring.boolSign,
    `BlockSquaring.isQRBool,
    `BlockSquaring.ComputedByIntThresholdOfPolyDeg,
    `BlockSquaring.ComputedByMajOfPolyDeg,
    `BlockSquaring.mcWireReadByGate,
    `BlockSquaring.mcProgramHelperCount,
    `BlockSquaring.mcCircuitHelperCount,
    `BlockSquaring.affSubspace,
    `BlockSquaring.isValidSecpXMod,
    `BlockSquaring.isValidSecpXStrict,
    `BlockSquaring.isValidP521XMod,
    `BlockSquaring.isValidP521XStrict
  ]
  let modelThms : List Name := [
    `BlockSquaring.powModFuel_eq,
    `BlockSquaring.powModFuel_cast_zmod,
    `BlockSquaring.factorProd_pos,
    `BlockSquaring.prime_dvd_factorProd,
    `BlockSquaring.pocklington_prime,
    `BlockSquaring.pocklington_single,
    `BlockSquaring.secp256k1_p_prime,
    `BlockSquaring.instFactSecp256k1PPrime,
    `BlockSquaring.p521_p_prime,
    `BlockSquaring.instFactP521PPrime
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
