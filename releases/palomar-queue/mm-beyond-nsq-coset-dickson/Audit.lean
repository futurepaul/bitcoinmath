module

public import Solution
meta import Lean

/-! Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all transitive axioms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms MMBeyondNSq.coset_dickson_cross_polar_rank_le_two
#print axioms MMBeyondNSq.coset_dickson_coupled_B
#print axioms MMBeyondNSq.coset_dickson_coupled_A
#print axioms MMBeyondNSq.pureB_cross_polar_zero
#print axioms MMBeyondNSq.pureA_cross_polar_zero
#print axioms MMBeyondNSq.aff_mul_pureB_cross_polar_rank_le_one
#print axioms MMBeyondNSq.aff_mul_pureA_cross_polar_rank_le_one
#print axioms MMBeyondNSq.deg3_pureB_coset_dickson_peeling
#print axioms MMBeyondNSq.deg3_pureA_coset_dickson_peeling
#print axioms MMBeyondNSq.track30_pureB_prep_mc_f2mm
#print axioms MMBeyondNSq.track30_pureA_prep_mc_f2mm
#print axioms MMBeyondNSq.track30_deg3_mc_f2mm_d_mix
#print axioms MMBeyondNSq.track30_pureB_separation_exceeds_nsq
#print axioms MMBeyondNSq.wall30A_coupling_asymmetry_pureA
#print axioms MMBeyondNSq.wall30A_coupling_asymmetry_quadA_linB
#print axioms MMBeyondNSq.wall30B_product_subspace_uncoupled_cut
#print axioms MMBeyondNSq.wall30C_linear_span_trap_affA_quadB
#print axioms MMBeyondNSq.asymmetric_rect_extraction_sharp
#print axioms MMBeyondNSq.asymmetric_square_extraction_sharp
#print axioms MMBeyondNSq.asymmetric_square_exceeds_nsq_at_c1
#print axioms MMBeyondNSq.wall30D_balanced_product_annihilation
#print axioms MMBeyondNSq.coupled_diagonal_extraction_beyond_nsq
#print axioms MMBeyondNSq.offdiag_diagonal_extraction_beyond_nsq
#print axioms MMBeyondNSq.wall30D_diagonal_nilpotent_annihilation
#print axioms MMBeyondNSq.track30_deg3_matsq_sharp_quarter_nsq
#print axioms MMBeyondNSq.track30_deg3_matsq_beyond_nsq
#print axioms MMBeyondNSq.radical_free_quad_affine_const_codim_le
#print axioms MMBeyondNSq.tight_symp_half_rank_affine_collapse
#print axioms MMBeyondNSq.track30_tight_rank_bounded_deg4_beyond_track23
#print axioms MMBeyondNSq.track30_rank2_quad_factor_deg4_zero_d3_penalty
#print axioms MMBeyondNSq.wall30E_deg4_quarter_weight_dichotomy

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `MMBeyondNSq.coset_dickson_cross_polar_rank_le_two,
    `MMBeyondNSq.coset_dickson_coupled_B,
    `MMBeyondNSq.coset_dickson_coupled_A,
    `MMBeyondNSq.pureB_cross_polar_zero,
    `MMBeyondNSq.pureA_cross_polar_zero,
    `MMBeyondNSq.aff_mul_pureB_cross_polar_rank_le_one,
    `MMBeyondNSq.aff_mul_pureA_cross_polar_rank_le_one,
    `MMBeyondNSq.deg3_pureB_coset_dickson_peeling,
    `MMBeyondNSq.deg3_pureA_coset_dickson_peeling,
    `MMBeyondNSq.track30_pureB_prep_mc_f2mm,
    `MMBeyondNSq.track30_pureA_prep_mc_f2mm,
    `MMBeyondNSq.track30_deg3_mc_f2mm_d_mix,
    `MMBeyondNSq.track30_pureB_separation_exceeds_nsq,
    `MMBeyondNSq.wall30A_coupling_asymmetry_pureA,
    `MMBeyondNSq.wall30A_coupling_asymmetry_quadA_linB,
    `MMBeyondNSq.wall30B_product_subspace_uncoupled_cut,
    `MMBeyondNSq.wall30C_linear_span_trap_affA_quadB,
    `MMBeyondNSq.asymmetric_rect_extraction_sharp,
    `MMBeyondNSq.asymmetric_square_extraction_sharp,
    `MMBeyondNSq.asymmetric_square_exceeds_nsq_at_c1,
    `MMBeyondNSq.wall30D_balanced_product_annihilation,
    `MMBeyondNSq.coupled_diagonal_extraction_beyond_nsq,
    `MMBeyondNSq.offdiag_diagonal_extraction_beyond_nsq,
    `MMBeyondNSq.wall30D_diagonal_nilpotent_annihilation,
    `MMBeyondNSq.track30_deg3_matsq_sharp_quarter_nsq,
    `MMBeyondNSq.track30_deg3_matsq_beyond_nsq,
    `MMBeyondNSq.radical_free_quad_affine_const_codim_le,
    `MMBeyondNSq.tight_symp_half_rank_affine_collapse,
    `MMBeyondNSq.track30_tight_rank_bounded_deg4_beyond_track23,
    `MMBeyondNSq.track30_rank2_quad_factor_deg4_zero_d3_penalty,
    `MMBeyondNSq.wall30E_deg4_quarter_weight_dichotomy
  ]
  let definitionNames : List Name := [
    `MMBeyondNSq.MMRectBilinearDecomp,
    `MMBeyondNSq.MMRectBilinearDecomp.U,
    `MMBeyondNSq.MMRectBilinearDecomp.V,
    `MMBeyondNSq.MMRectBilinearDecomp.W,
    `MMBeyondNSq.mmRectBilinearDecomp_schoolbook,
    `MMBeyondNSq.mmRectTensorRank,
    `MMBeyondNSq.mmTensorRank,
    `MMBeyondNSq.f2MMTensorRank,
    `MMBeyondNSq.boolToZ2,
    `MMBeyondNSq.z2ToBool,
    `MMBeyondNSq.z2Sign,
    `MMBeyondNSq.MCAffine,
    `MMBeyondNSq.MCAffine.const,
    `MMBeyondNSq.MCAffine.mask,
    `MMBeyondNSq.MCAffine.evalZ2,
    `MMBeyondNSq.MCAffine.eval,
    `MMBeyondNSq.MCGate,
    `MMBeyondNSq.MCGate.lhs,
    `MMBeyondNSq.MCGate.rhs,
    `MMBeyondNSq.MCProgram,
    `MMBeyondNSq.MCCircuit,
    `MMBeyondNSq.MCCircuit.mcSize,
    `MMBeyondNSq.MCCircuit.program,
    `MMBeyondNSq.MCCircuit.outputs,
    `MMBeyondNSq.MCProgram.allWires,
    `MMBeyondNSq.MCProgram.wireZ2,
    `MMBeyondNSq.MCCircuit.eval,
    `MMBeyondNSq.MCCircuit.computes,
    `MMBeyondNSq.f2MMRect,
    `MMBeyondNSq.f2MM,
    `MMBeyondNSq.f2MatSq,
    `MMBeyondNSq.matRectIdxEquiv,
    `MMBeyondNSq.matRectIdx,
    `MMBeyondNSq.matIdx,
    `MMBeyondNSq.matRectFlattenEquivK,
    `MMBeyondNSq.packMatRectPair,
    `MMBeyondNSq.packMatPair,
    `MMBeyondNSq.f2Deriv,
    `MMBeyondNSq.f2DerivIter,
    `MMBeyondNSq.IsDegLe,
    `MMBeyondNSq.IsDegLeProgram,
    `MMBeyondNSq.polarForm,
    `MMBeyondNSq.degLeSubmodule,
    `MMBeyondNSq.degQuotDimOn,
    `MMBeyondNSq.degQuotDim,
    `MMBeyondNSq.cubicSpanDim,
    `MMBeyondNSq.wtZ2,
    `MMBeyondNSq.walshZ2,
    `MMBeyondNSq.IsPureB,
    `MMBeyondNSq.IsPureA,
    `MMBeyondNSq.pureBSubmodule,
    `MMBeyondNSq.pureASubmodule,
    `MMBeyondNSq.deg2PureBSubmodule,
    `MMBeyondNSq.deg2PureASubmodule,
    `MMBeyondNSq.mixedCubicSpanDimOnB,
    `MMBeyondNSq.mixedCubicSpanDimOnA,
    `MMBeyondNSq.mixedCubicSpanDimB,
    `MMBeyondNSq.mixedCubicSpanDimA,
    `MMBeyondNSq.d_mix,
    `MMBeyondNSq.IsDeg3OrPureBPrepOn,
    `MMBeyondNSq.IsDeg3OrPureAPrepOn,
    `MMBeyondNSq.IsDeg3OrPureBPrep,
    `MMBeyondNSq.IsDeg3OrPureAPrep,
    `MMBeyondNSq.HasSympHalfRankLe,
    `MMBeyondNSq.IsRadicalFree,
    `MMBeyondNSq.HasTightSympHalfRankLe,
    `MMBeyondNSq.IsTightRankBoundedAbove3,
    `MMBeyondNSq.deg4WallFn
  ]
  let propProjections : List Name := [
    `MMBeyondNSq.MMRectBilinearDecomp.spec
  ]
  let checkAxioms (nm : Name) : CommandElabM Unit := do
    for ax in ← Lean.collectAxioms nm do
      unless allowedAxioms.contains ax do
        throwError "Disallowed foundation {ax} used by {nm} in Solution"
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
    | .defnInfo _, .defnInfo _ => pure ()
    | _, _ => throwError "Unexpected declaration kind for {nm}"
    checkAxioms nm
  for nm in propProjections do
    let some ciC := envC.find? nm
      | throwError "Missing projection theorem in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing projection theorem in Solution: {nm}"
    unless ciC.levelParams == ciS.levelParams && ciC.type == ciS.type do
      throwError "Universe parameters or type differ for projection theorem {nm}"
    checkAxioms nm
  for nm in theoremNames do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or statement type differ for theorem {nm}"
    checkAxioms nm
  logInfo "Audit OK: all 69 Challenge definitions (68 definition_names matching comparator.json 1-to-1 + 1 Prop structure projection, including all inductive constructors) and all 31 headline theorem_names (matching comparator.json 1-to-1) match Solution identically, and all audited Solution foundations lie in {propext, Classical.choice, Quot.sound}."
