module

public import Solution
meta import Lean

/-!
Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all foundations of every shared definition, inductive type & constructor,
structure projection, typeclass instance, and all 21 headline theorems
(matching `comparator.json` 1-to-1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms UniversalKoszul.toExtAlg_wedgeAlt
#print axioms UniversalKoszul.exterior_qfold_koszul_rigidity_ext_fin
#print axioms UniversalKoszul.exterior_kform_koszul_rigidity_all_s_k
#print axioms UniversalKoszul.finrank_ker_wedgeLeftAlt2_add_two
#print axioms UniversalKoszul.finrank_ker_wedgeLeftAlt2_eq_alt_sum
#print axioms UniversalKoszul.galois_kform_obstruction_family_all_s_k
#print axioms UniversalKoszul.exterior_kform_koszul_exact_dichotomy_all_s_k
#print axioms UniversalKoszul.f2DerivIter_mul_eq_wedgeAlt
#print axioms UniversalKoszul.exists_isDegLe_with_topFormOn
#print axioms UniversalKoszul.linear_quad_sum_unique
#print axioms UniversalKoszul.downward_koszul_collapse_to_deg3
#print axioms UniversalKoszul.unstructured_const_deg_D_collapse_to_deg3
#print axioms UniversalKoszul.track39_const_deg_D_unstructured_mm
#print axioms UniversalKoszul.track39_const_deg_D_unstructured_matsq_quarter_nsq
#print axioms UniversalKoszul.f2DerivIter_six_cubic_mul_cubic
#print axioms UniversalKoszul.cubic_wedge_cubic_wall_4_to_9
#print axioms UniversalKoszul.ag23_cartan_isotropic_4dim_f2_9
#print axioms UniversalKoszul.cubic_wedge_cubic_koszul_rigidity
#print axioms UniversalKoszul.cubic_mul_cubic_deg5_koszul_rigidity
#print axioms UniversalKoszul.galois_det3_contraction_rank_exact
#print axioms UniversalKoszul.galois_det3_koszul_rigidity_all_m_ge_11

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedFoundations : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `UniversalKoszul.toExtAlg_wedgeAlt,
    `UniversalKoszul.exterior_qfold_koszul_rigidity_ext_fin,
    `UniversalKoszul.exterior_kform_koszul_rigidity_all_s_k,
    `UniversalKoszul.finrank_ker_wedgeLeftAlt2_add_two,
    `UniversalKoszul.finrank_ker_wedgeLeftAlt2_eq_alt_sum,
    `UniversalKoszul.galois_kform_obstruction_family_all_s_k,
    `UniversalKoszul.exterior_kform_koszul_exact_dichotomy_all_s_k,
    `UniversalKoszul.f2DerivIter_mul_eq_wedgeAlt,
    `UniversalKoszul.exists_isDegLe_with_topFormOn,
    `UniversalKoszul.linear_quad_sum_unique,
    `UniversalKoszul.downward_koszul_collapse_to_deg3,
    `UniversalKoszul.unstructured_const_deg_D_collapse_to_deg3,
    `UniversalKoszul.track39_const_deg_D_unstructured_mm,
    `UniversalKoszul.track39_const_deg_D_unstructured_matsq_quarter_nsq,
    `UniversalKoszul.f2DerivIter_six_cubic_mul_cubic,
    `UniversalKoszul.cubic_wedge_cubic_wall_4_to_9,
    `UniversalKoszul.ag23_cartan_isotropic_4dim_f2_9,
    `UniversalKoszul.cubic_wedge_cubic_koszul_rigidity,
    `UniversalKoszul.cubic_mul_cubic_deg5_koszul_rigidity,
    `UniversalKoszul.galois_det3_contraction_rank_exact,
    `UniversalKoszul.galois_det3_koszul_rigidity_all_m_ge_11
  ]
  let definitionNames : List Name := [
    `UniversalKoszul.MMRectBilinearDecomp,
    `UniversalKoszul.MMRectBilinearDecomp.U,
    `UniversalKoszul.MMRectBilinearDecomp.V,
    `UniversalKoszul.MMRectBilinearDecomp.W,
    `UniversalKoszul.mmRectBilinearDecomp_schoolbook,
    `UniversalKoszul.mmRectTensorRank,
    `UniversalKoszul.mmTensorRank,
    `UniversalKoszul.f2MMTensorRank,
    `UniversalKoszul.boolToZ2,
    `UniversalKoszul.z2ToBool,
    `UniversalKoszul.MCAffine,
    `UniversalKoszul.MCAffine.const,
    `UniversalKoszul.MCAffine.mask,
    `UniversalKoszul.MCAffine.evalZ2,
    `UniversalKoszul.MCAffine.eval,
    `UniversalKoszul.MCGate,
    `UniversalKoszul.MCGate.lhs,
    `UniversalKoszul.MCGate.rhs,
    `UniversalKoszul.MCProgram,
    `UniversalKoszul.MCCircuit,
    `UniversalKoszul.MCCircuit.mcSize,
    `UniversalKoszul.MCCircuit.program,
    `UniversalKoszul.MCCircuit.outputs,
    `UniversalKoszul.MCProgram.allWires,
    `UniversalKoszul.MCProgram.wireZ2,
    `UniversalKoszul.MCCircuit.eval,
    `UniversalKoszul.MCCircuit.computes,
    `UniversalKoszul.f2MMRect,
    `UniversalKoszul.f2MM,
    `UniversalKoszul.f2MatSq,
    `UniversalKoszul.matRectIdxEquiv,
    `UniversalKoszul.matRectIdx,
    `UniversalKoszul.matIdx,
    `UniversalKoszul.matRectFlattenEquivK,
    `UniversalKoszul.packMatRectPair,
    `UniversalKoszul.packMatPair,
    `UniversalKoszul.f2Deriv,
    `UniversalKoszul.f2DerivIter,
    `UniversalKoszul.IsDegLe,
    `UniversalKoszul.polarForm,
    `UniversalKoszul.degLeSubmodule,
    `UniversalKoszul.degQuotDimOn,
    `UniversalKoszul.degQuotDim,
    `UniversalKoszul.Alt2FormOn,
    `UniversalKoszul.Alt2FormOn.bilin,
    `UniversalKoszul.ExtAlg,
    `UniversalKoszul.ExtAlg.coeff,
    `UniversalKoszul.ExtAlg.instZero,
    `UniversalKoszul.ExtAlg.instOne,
    `UniversalKoszul.ExtAlg.instAdd,
    `UniversalKoszul.ExtAlg.instNeg,
    `UniversalKoszul.ExtAlg.instSub,
    `UniversalKoszul.ExtAlg.instSMul,
    `UniversalKoszul.ExtAlg.instMul,
    `UniversalKoszul.ExtAlg.instCommRing,
    `UniversalKoszul.ExtAlg.instModule,
    `UniversalKoszul.ExtAlg.IsHomog,
    `UniversalKoszul.AltFormOn,
    `UniversalKoszul.alt2ToAltForm,
    `UniversalKoszul.wedgeAlt,
    `UniversalKoszul.toExtAlg,
    `UniversalKoszul.QSet,
    `UniversalKoszul.qfoldWedge,
    `UniversalKoszul.trivQFoldSubmodule,
    `UniversalKoszul.wedgeLeftAlt2,
    `UniversalKoszul.topFormOn,
    `UniversalKoszul.IsGoodDeg3Gate,
    `UniversalKoszul.nonDeg3GateCount,
    `UniversalKoszul.IsDeg3OrUnstructured2DProgram,
    `UniversalKoszul.wedgeLeftAlt3,
    `UniversalKoszul.contractAlt3
  ]
  let propProjections : List Name := [
    `UniversalKoszul.MMRectBilinearDecomp.spec,
    `UniversalKoszul.Alt2FormOn.alt
  ]
  let checkFoundationsIn (env : Environment) (label : String) (nm : Name) : CommandElabM Unit := do
    let axs ← withoutModifyingEnv do
      setEnv env
      Lean.collectAxioms nm
    for ax in axs do
      unless allowedFoundations.contains ax do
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
          checkFoundationsIn envS "Solution" ctor
          checkFoundationsIn envC "Challenge" ctor
    | .defnInfo _, .defnInfo _ => pure ()
    | _, _ => throwError "Unexpected declaration kind for {nm}"
    checkFoundationsIn envS "Solution" nm
    checkFoundationsIn envC "Challenge" nm
  for nm in propProjections do
    let some ciC := envC.find? nm
      | throwError "Missing projection theorem in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing projection theorem in Solution: {nm}"
    unless ciC.levelParams == ciS.levelParams && ciC.type == ciS.type do
      throwError "Universe parameters or type differ for projection theorem {nm}"
    checkFoundationsIn envS "Solution" nm
    checkFoundationsIn envC "Challenge" nm
  for nm in theoremNames do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or statement type differ for theorem {nm}"
    checkFoundationsIn envS "Solution" nm
  logInfo s!"Audit OK: all {definitionNames.length} Challenge definitions (matching comparator.json 1-to-1, including all inductive constructors, non-Prop structure projections, and ExtAlg instances), all {propProjections.length} Prop structure projections, and all {theoremNames.length} headline theorem_names (matching comparator.json 1-to-1) match Solution identically, and all audited Challenge definitions and Solution foundations lie strictly in {allowedFoundations}."
