module

public import Solution
meta import Lean

/-!
Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all foundations of every shared definition, inductive type & constructor,
structure projection, and all 46 headline theorems (matching `comparator.json` 1-to-1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms QuotientDimDeg5Koszul.single_high_deg_gate_zero_cut_collapse
#print axioms QuotientDimDeg5Koszul.track36_single_deg4_zero_cut_dmix_mm
#print axioms QuotientDimDeg5Koszul.track36_single_deg4_zero_cut_mm
#print axioms QuotientDimDeg5Koszul.wedge22_mem_span_implies_factors_mem_span
#print axioms QuotientDimDeg5Koszul.peel_alt2_span_to_min_rank_add
#print axioms QuotientDimDeg5Koszul.sum_lin_mul_quad_isDegLe2_iff_wedge12
#print axioms QuotientDimDeg5Koszul.factorization_rigidity_s2_rank6_counterexample
#print axioms QuotientDimDeg5Koszul.quotient_dim_deg4_collapse_to_deg3_subspace
#print axioms QuotientDimDeg5Koszul.track36_quotient_dim_deg4_mm
#print axioms QuotientDimDeg5Koszul.track36_quotient_dim_deg4_quad_shifted_mm
#print axioms QuotientDimDeg5Koszul.track36_quotient_dim_deg4_linear_scale
#print axioms QuotientDimDeg5Koszul.cubicDiffWall_wt_exact
#print axioms QuotientDimDeg5Koszul.wall36A_quotient_dim_2cut_cubic_diff
#print axioms QuotientDimDeg5Koszul.separable_polarForm_matsq_outputs_tensor_rank_le
#print axioms QuotientDimDeg5Koszul.track36_unstructured_deg4_matsq_quarter_nsq
#print axioms QuotientDimDeg5Koszul.track36_unstructured_deg4_matsq_direct_7_6
#print axioms QuotientDimDeg5Koszul.track36_quotient_dim_deg4_matsq_quarter_nsq
#print axioms QuotientDimDeg5Koszul.track36_single_deg4_matsq_zero_cut
#print axioms QuotientDimDeg5Koszul.unstructured_deg4_collapse_to_deg3_subspace_on
#print axioms QuotientDimDeg5Koszul.track36_unstructured_deg4_dmix_mm
#print axioms QuotientDimDeg5Koszul.track36_quotient_dim_deg4_quad_shifted_dmix_mm
#print axioms QuotientDimDeg5Koszul.lin_mul_in_deg2PureB_cross_polar_rank_le_two
#print axioms QuotientDimDeg5Koszul.lin_mul_in_deg2PureA_cross_polar_rank_le_two
#print axioms QuotientDimDeg5Koszul.deg3_pureB_affine_stepped_peeling
#print axioms QuotientDimDeg5Koszul.deg3_pureA_affine_stepped_peeling
#print axioms QuotientDimDeg5Koszul.track36_pureB_prep_and_affine_stepped_mm
#print axioms QuotientDimDeg5Koszul.track36_pureA_prep_and_affine_stepped_mm
#print axioms QuotientDimDeg5Koszul.track36_deg3_or_affine_stepped_dmix_mm
#print axioms QuotientDimDeg5Koszul.peel_affine_stepped_to_22_program
#print axioms QuotientDimDeg5Koszul.track36_hybrid_22_and_affine_stepped_mm
#print axioms QuotientDimDeg5Koszul.track36_hybrid_22_and_affine_stepped_quotient_dim_mm
#print axioms QuotientDimDeg5Koszul.track36_hybrid_22_and_affine_stepped_matsq_quarter_nsq
#print axioms QuotientDimDeg5Koszul.track36_hybrid_22_and_affine_stepped_quotient_dim_matsq
#print axioms QuotientDimDeg5Koszul.isFiveFormSyzygyOn_of_koszul
#print axioms QuotientDimDeg5Koszul.f2Deriv_five_quad_mul_cubic
#print axioms QuotientDimDeg5Koszul.sum_quad_mul_cubic_isDegLe4_iff_syzygy
#print axioms QuotientDimDeg5Koszul.local_vanish_3form_eq_zero
#print axioms QuotientDimDeg5Koszul.exterior_5form_koszul_rigidity_on
#print axioms QuotientDimDeg5Koszul.exterior_5form_koszul_rigidity_s1
#print axioms QuotientDimDeg5Koszul.exterior_5form_koszul_rigidity_s2
#print axioms QuotientDimDeg5Koszul.finrank_fiveFormSyzygySubmodule_eq
#print axioms QuotientDimDeg5Koszul.galois_deg5_obstruction_family_general_s
#print axioms QuotientDimDeg5Koszul.deg5_s1_f2_6_counterexample_rank6
#print axioms QuotientDimDeg5Koszul.deg5_s2_f4_6_counterexample_rank12
#print axioms QuotientDimDeg5Koszul.deg5_s3_f8_6_counterexample_rank18
#print axioms QuotientDimDeg5Koszul.exterior_5form_koszul_threshold_exact_dichotomy

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `QuotientDimDeg5Koszul.single_high_deg_gate_zero_cut_collapse,
    `QuotientDimDeg5Koszul.track36_single_deg4_zero_cut_dmix_mm,
    `QuotientDimDeg5Koszul.track36_single_deg4_zero_cut_mm,
    `QuotientDimDeg5Koszul.wedge22_mem_span_implies_factors_mem_span,
    `QuotientDimDeg5Koszul.peel_alt2_span_to_min_rank_add,
    `QuotientDimDeg5Koszul.sum_lin_mul_quad_isDegLe2_iff_wedge12,
    `QuotientDimDeg5Koszul.factorization_rigidity_s2_rank6_counterexample,
    `QuotientDimDeg5Koszul.quotient_dim_deg4_collapse_to_deg3_subspace,
    `QuotientDimDeg5Koszul.track36_quotient_dim_deg4_mm,
    `QuotientDimDeg5Koszul.track36_quotient_dim_deg4_quad_shifted_mm,
    `QuotientDimDeg5Koszul.track36_quotient_dim_deg4_linear_scale,
    `QuotientDimDeg5Koszul.cubicDiffWall_wt_exact,
    `QuotientDimDeg5Koszul.wall36A_quotient_dim_2cut_cubic_diff,
    `QuotientDimDeg5Koszul.separable_polarForm_matsq_outputs_tensor_rank_le,
    `QuotientDimDeg5Koszul.track36_unstructured_deg4_matsq_quarter_nsq,
    `QuotientDimDeg5Koszul.track36_unstructured_deg4_matsq_direct_7_6,
    `QuotientDimDeg5Koszul.track36_quotient_dim_deg4_matsq_quarter_nsq,
    `QuotientDimDeg5Koszul.track36_single_deg4_matsq_zero_cut,
    `QuotientDimDeg5Koszul.unstructured_deg4_collapse_to_deg3_subspace_on,
    `QuotientDimDeg5Koszul.track36_unstructured_deg4_dmix_mm,
    `QuotientDimDeg5Koszul.track36_quotient_dim_deg4_quad_shifted_dmix_mm,
    `QuotientDimDeg5Koszul.lin_mul_in_deg2PureB_cross_polar_rank_le_two,
    `QuotientDimDeg5Koszul.lin_mul_in_deg2PureA_cross_polar_rank_le_two,
    `QuotientDimDeg5Koszul.deg3_pureB_affine_stepped_peeling,
    `QuotientDimDeg5Koszul.deg3_pureA_affine_stepped_peeling,
    `QuotientDimDeg5Koszul.track36_pureB_prep_and_affine_stepped_mm,
    `QuotientDimDeg5Koszul.track36_pureA_prep_and_affine_stepped_mm,
    `QuotientDimDeg5Koszul.track36_deg3_or_affine_stepped_dmix_mm,
    `QuotientDimDeg5Koszul.peel_affine_stepped_to_22_program,
    `QuotientDimDeg5Koszul.track36_hybrid_22_and_affine_stepped_mm,
    `QuotientDimDeg5Koszul.track36_hybrid_22_and_affine_stepped_quotient_dim_mm,
    `QuotientDimDeg5Koszul.track36_hybrid_22_and_affine_stepped_matsq_quarter_nsq,
    `QuotientDimDeg5Koszul.track36_hybrid_22_and_affine_stepped_quotient_dim_matsq,
    `QuotientDimDeg5Koszul.isFiveFormSyzygyOn_of_koszul,
    `QuotientDimDeg5Koszul.f2Deriv_five_quad_mul_cubic,
    `QuotientDimDeg5Koszul.sum_quad_mul_cubic_isDegLe4_iff_syzygy,
    `QuotientDimDeg5Koszul.local_vanish_3form_eq_zero,
    `QuotientDimDeg5Koszul.exterior_5form_koszul_rigidity_on,
    `QuotientDimDeg5Koszul.exterior_5form_koszul_rigidity_s1,
    `QuotientDimDeg5Koszul.exterior_5form_koszul_rigidity_s2,
    `QuotientDimDeg5Koszul.finrank_fiveFormSyzygySubmodule_eq,
    `QuotientDimDeg5Koszul.galois_deg5_obstruction_family_general_s,
    `QuotientDimDeg5Koszul.deg5_s1_f2_6_counterexample_rank6,
    `QuotientDimDeg5Koszul.deg5_s2_f4_6_counterexample_rank12,
    `QuotientDimDeg5Koszul.deg5_s3_f8_6_counterexample_rank18,
    `QuotientDimDeg5Koszul.exterior_5form_koszul_threshold_exact_dichotomy
  ]
  let definitionNames : List Name := [
    `QuotientDimDeg5Koszul.MMRectBilinearDecomp,
    `QuotientDimDeg5Koszul.MMRectBilinearDecomp.U,
    `QuotientDimDeg5Koszul.MMRectBilinearDecomp.V,
    `QuotientDimDeg5Koszul.MMRectBilinearDecomp.W,
    `QuotientDimDeg5Koszul.mmRectBilinearDecomp_schoolbook,
    `QuotientDimDeg5Koszul.mmRectTensorRank,
    `QuotientDimDeg5Koszul.mmTensorRank,
    `QuotientDimDeg5Koszul.f2MMTensorRank,
    `QuotientDimDeg5Koszul.boolToZ2,
    `QuotientDimDeg5Koszul.z2ToBool,
    `QuotientDimDeg5Koszul.MCAffine,
    `QuotientDimDeg5Koszul.MCAffine.const,
    `QuotientDimDeg5Koszul.MCAffine.mask,
    `QuotientDimDeg5Koszul.MCAffine.evalZ2,
    `QuotientDimDeg5Koszul.MCAffine.eval,
    `QuotientDimDeg5Koszul.MCGate,
    `QuotientDimDeg5Koszul.MCGate.lhs,
    `QuotientDimDeg5Koszul.MCGate.rhs,
    `QuotientDimDeg5Koszul.MCProgram,
    `QuotientDimDeg5Koszul.MCCircuit,
    `QuotientDimDeg5Koszul.MCCircuit.mcSize,
    `QuotientDimDeg5Koszul.MCCircuit.program,
    `QuotientDimDeg5Koszul.MCCircuit.outputs,
    `QuotientDimDeg5Koszul.MCProgram.allWires,
    `QuotientDimDeg5Koszul.MCProgram.wireZ2,
    `QuotientDimDeg5Koszul.MCCircuit.eval,
    `QuotientDimDeg5Koszul.MCCircuit.computes,
    `QuotientDimDeg5Koszul.f2MMRect,
    `QuotientDimDeg5Koszul.f2MM,
    `QuotientDimDeg5Koszul.f2MatSq,
    `QuotientDimDeg5Koszul.matRectIdxEquiv,
    `QuotientDimDeg5Koszul.matRectIdx,
    `QuotientDimDeg5Koszul.matIdx,
    `QuotientDimDeg5Koszul.matRectFlattenEquivK,
    `QuotientDimDeg5Koszul.packMatRectPair,
    `QuotientDimDeg5Koszul.packMatPair,
    `QuotientDimDeg5Koszul.f2Deriv,
    `QuotientDimDeg5Koszul.f2DerivIter,
    `QuotientDimDeg5Koszul.IsDegLe,
    `QuotientDimDeg5Koszul.IsDegLeProgram,
    `QuotientDimDeg5Koszul.polarForm,
    `QuotientDimDeg5Koszul.degLeSubmodule,
    `QuotientDimDeg5Koszul.degQuotDimOn,
    `QuotientDimDeg5Koszul.degQuotDim,
    `QuotientDimDeg5Koszul.wtZ2,
    `QuotientDimDeg5Koszul.IsAffineSteppedAbove,
    `QuotientDimDeg5Koszul.IsPureB,
    `QuotientDimDeg5Koszul.IsPureA,
    `QuotientDimDeg5Koszul.pureBSubmodule,
    `QuotientDimDeg5Koszul.pureASubmodule,
    `QuotientDimDeg5Koszul.deg2PureBSubmodule,
    `QuotientDimDeg5Koszul.deg2PureASubmodule,
    `QuotientDimDeg5Koszul.mixedCubicSpanDimOnB,
    `QuotientDimDeg5Koszul.mixedCubicSpanDimOnA,
    `QuotientDimDeg5Koszul.mixedCubicSpanDimB,
    `QuotientDimDeg5Koszul.mixedCubicSpanDimA,
    `QuotientDimDeg5Koszul.d_mix,
    `QuotientDimDeg5Koszul.Alt2FormOn,
    `QuotientDimDeg5Koszul.Alt2FormOn.bilin,
    `QuotientDimDeg5Koszul.restrictBilin,
    `QuotientDimDeg5Koszul.Alt2FormOn.restrict,
    `QuotientDimDeg5Koszul.Alt2Form,
    `QuotientDimDeg5Koszul.Alt2Form.mat,
    `QuotientDimDeg5Koszul.wedge12Eval,
    `QuotientDimDeg5Koszul.wedge22EvalBilin,
    `QuotientDimDeg5Koszul.wedge22Eval,
    `QuotientDimDeg5Koszul.IsDeg3OrUnstructured22Program,
    `QuotientDimDeg5Koszul.deg4GateCount,
    `QuotientDimDeg5Koszul.sympQuad,
    `QuotientDimDeg5Koszul.IsDeg3ClosedOnGoodGates,
    `QuotientDimDeg5Koszul.IsDeg3OrUnstructured22ProgramOn,
    `QuotientDimDeg5Koszul.IsQuadShiftedQuarticQuotientOn,
    `QuotientDimDeg5Koszul.cubicDiffWall,
    `QuotientDimDeg5Koszul.deg4GateCountOn,
    `QuotientDimDeg5Koszul.IsDeg3OrPureBOrAffineSteppedOn,
    `QuotientDimDeg5Koszul.IsDeg3OrPureBOrAffineStepped,
    `QuotientDimDeg5Koszul.IsDeg3OrPureAOrAffineSteppedOn,
    `QuotientDimDeg5Koszul.IsDeg3OrPureAOrAffineStepped,
    `QuotientDimDeg5Koszul.IsHybrid22AndAffineSteppedProgram,
    `QuotientDimDeg5Koszul.deg22GateCount,
    `QuotientDimDeg5Koszul.Alt3FormOn,
    `QuotientDimDeg5Koszul.Alt3FormOn.trilin,
    `QuotientDimDeg5Koszul.wedge12ToAlt3,
    `QuotientDimDeg5Koszul.wedge23EvalBilin,
    `QuotientDimDeg5Koszul.IsFiveFormSyzygyOn,
    `QuotientDimDeg5Koszul.IsFiveFormKoszulOn,
    `QuotientDimDeg5Koszul.fiveFormSyzygySubmodule
  ]
  let propProjections : List Name := [
    `QuotientDimDeg5Koszul.MMRectBilinearDecomp.spec,
    `QuotientDimDeg5Koszul.Alt2FormOn.alt,
    `QuotientDimDeg5Koszul.Alt2Form.symm,
    `QuotientDimDeg5Koszul.Alt2Form.diag_zero,
    `QuotientDimDeg5Koszul.Alt3FormOn.alt12,
    `QuotientDimDeg5Koszul.Alt3FormOn.alt23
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
  for nm in propProjections do
    let some ciC := envC.find? nm
      | throwError "Missing projection theorem in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing projection theorem in Solution: {nm}"
    unless ciC.levelParams == ciS.levelParams && ciC.type == ciS.type do
      throwError "Universe parameters or type differ for projection theorem {nm}"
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
  logInfo s!"Audit OK: all {definitionNames.length} Challenge definitions (matching comparator.json 1-to-1, including all inductive constructors & non-Prop structure projections), all {propProjections.length} Prop structure projections, and all {theoremNames.length} headline theorem_names (matching comparator.json 1-to-1) match Solution identically, and all audited Challenge definitions and Solution foundations lie strictly in {allowedAxioms}."
