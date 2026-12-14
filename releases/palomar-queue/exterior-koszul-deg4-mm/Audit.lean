module

public import Solution
meta import Lean

/-! Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all transitive axioms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms ExteriorKoszulDeg4.quad_mul_deg4_part_eq_wedge
#print axioms ExteriorKoszulDeg4.quad_mul_isDegLe3_iff_wedge_zero
#print axioms ExteriorKoszulDeg4.sum_quad_mul_isDegLe3_iff_syzygy
#print axioms ExteriorKoszulDeg4.exterior_threeForm_contraction_rigidity
#print axioms ExteriorKoszulDeg4.local_span_implies_global_span
#print axioms ExteriorKoszulDeg4.exterior_wedge_pair_symmetric_of_sum_zero
#print axioms ExteriorKoszulDeg4.exterior_wedge_pair_linear_independent
#print axioms ExteriorKoszulDeg4.exterior_4form_koszul_rigidity_on
#print axioms ExteriorKoszulDeg4.exterior_4form_koszul_rigidity_general_s
#print axioms ExteriorKoszulDeg4.exterior_4form_koszul_rigidity_s1
#print axioms ExteriorKoszulDeg4.exterior_4form_koszul_rigidity_s2
#print axioms ExteriorKoszulDeg4.finrank_syzygySubmodule_eq
#print axioms ExteriorKoszulDeg4.galois_obstruction_family_general_s
#print axioms ExteriorKoszulDeg4.s1_f2_4_counterexample_rank4
#print axioms ExteriorKoszulDeg4.s2_f4_4_counterexample_rank8
#print axioms ExteriorKoszulDeg4.s3_f8_4_counterexample_rank12
#print axioms ExteriorKoszulDeg4.exterior_4form_koszul_threshold_exact_dichotomy
#print axioms ExteriorKoszulDeg4.unstructured_deg4_collapse_to_deg3_subspace
#print axioms ExteriorKoszulDeg4.track35_unstructured_deg4_mm_peeling_tight
#print axioms ExteriorKoszulDeg4.track35_unstructured_deg4_mm_peeling
#print axioms ExteriorKoszulDeg4.track35_unstructured_deg4_mm_linear_scale
#print axioms ExteriorKoszulDeg4.fourier_quad_prod_four_term_field
#print axioms ExteriorKoszulDeg4.walsh_quad_prod_four_term_sum
#print axioms ExteriorKoszulDeg4.sympQuad_wt_exact
#print axioms ExteriorKoszulDeg4.disjointBentQuartic_wt_exact
#print axioms ExteriorKoszulDeg4.disjointBentQuartic_strict_quarter_weight
#print axioms ExteriorKoszulDeg4.disjointBentQuartic_bias_exact_int
#print axioms ExteriorKoszulDeg4.disjointBentQuartic_polarForm_rank_le
#print axioms ExteriorKoszulDeg4.disjointBentQuartic_polarForm_rank_ge
#print axioms ExteriorKoszulDeg4.deg4_gate_anatomy_and_polarform_rank_exact

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `ExteriorKoszulDeg4.quad_mul_deg4_part_eq_wedge,
    `ExteriorKoszulDeg4.quad_mul_isDegLe3_iff_wedge_zero,
    `ExteriorKoszulDeg4.sum_quad_mul_isDegLe3_iff_syzygy,
    `ExteriorKoszulDeg4.exterior_threeForm_contraction_rigidity,
    `ExteriorKoszulDeg4.local_span_implies_global_span,
    `ExteriorKoszulDeg4.exterior_wedge_pair_symmetric_of_sum_zero,
    `ExteriorKoszulDeg4.exterior_wedge_pair_linear_independent,
    `ExteriorKoszulDeg4.exterior_4form_koszul_rigidity_on,
    `ExteriorKoszulDeg4.exterior_4form_koszul_rigidity_general_s,
    `ExteriorKoszulDeg4.exterior_4form_koszul_rigidity_s1,
    `ExteriorKoszulDeg4.exterior_4form_koszul_rigidity_s2,
    `ExteriorKoszulDeg4.finrank_syzygySubmodule_eq,
    `ExteriorKoszulDeg4.galois_obstruction_family_general_s,
    `ExteriorKoszulDeg4.s1_f2_4_counterexample_rank4,
    `ExteriorKoszulDeg4.s2_f4_4_counterexample_rank8,
    `ExteriorKoszulDeg4.s3_f8_4_counterexample_rank12,
    `ExteriorKoszulDeg4.exterior_4form_koszul_threshold_exact_dichotomy,
    `ExteriorKoszulDeg4.unstructured_deg4_collapse_to_deg3_subspace,
    `ExteriorKoszulDeg4.track35_unstructured_deg4_mm_peeling_tight,
    `ExteriorKoszulDeg4.track35_unstructured_deg4_mm_peeling,
    `ExteriorKoszulDeg4.track35_unstructured_deg4_mm_linear_scale,
    `ExteriorKoszulDeg4.fourier_quad_prod_four_term_field,
    `ExteriorKoszulDeg4.walsh_quad_prod_four_term_sum,
    `ExteriorKoszulDeg4.sympQuad_wt_exact,
    `ExteriorKoszulDeg4.disjointBentQuartic_wt_exact,
    `ExteriorKoszulDeg4.disjointBentQuartic_strict_quarter_weight,
    `ExteriorKoszulDeg4.disjointBentQuartic_bias_exact_int,
    `ExteriorKoszulDeg4.disjointBentQuartic_polarForm_rank_le,
    `ExteriorKoszulDeg4.disjointBentQuartic_polarForm_rank_ge,
    `ExteriorKoszulDeg4.deg4_gate_anatomy_and_polarform_rank_exact
  ]
  let definitionNames : List Name := [
    `ExteriorKoszulDeg4.MMRectBilinearDecomp,
    `ExteriorKoszulDeg4.MMRectBilinearDecomp.U,
    `ExteriorKoszulDeg4.MMRectBilinearDecomp.V,
    `ExteriorKoszulDeg4.MMRectBilinearDecomp.W,
    `ExteriorKoszulDeg4.mmRectBilinearDecomp_schoolbook,
    `ExteriorKoszulDeg4.mmRectTensorRank,
    `ExteriorKoszulDeg4.mmTensorRank,
    `ExteriorKoszulDeg4.f2MMTensorRank,
    `ExteriorKoszulDeg4.boolToZ2,
    `ExteriorKoszulDeg4.z2ToBool,
    `ExteriorKoszulDeg4.z2Sign,
    `ExteriorKoszulDeg4.MCAffine,
    `ExteriorKoszulDeg4.MCAffine.const,
    `ExteriorKoszulDeg4.MCAffine.mask,
    `ExteriorKoszulDeg4.MCAffine.evalZ2,
    `ExteriorKoszulDeg4.MCAffine.eval,
    `ExteriorKoszulDeg4.MCGate,
    `ExteriorKoszulDeg4.MCGate.lhs,
    `ExteriorKoszulDeg4.MCGate.rhs,
    `ExteriorKoszulDeg4.MCProgram,
    `ExteriorKoszulDeg4.MCCircuit,
    `ExteriorKoszulDeg4.MCCircuit.mcSize,
    `ExteriorKoszulDeg4.MCCircuit.program,
    `ExteriorKoszulDeg4.MCCircuit.outputs,
    `ExteriorKoszulDeg4.MCProgram.allWires,
    `ExteriorKoszulDeg4.MCProgram.wireZ2,
    `ExteriorKoszulDeg4.MCCircuit.eval,
    `ExteriorKoszulDeg4.MCCircuit.computes,
    `ExteriorKoszulDeg4.f2MMRect,
    `ExteriorKoszulDeg4.f2MM,
    `ExteriorKoszulDeg4.f2Deriv,
    `ExteriorKoszulDeg4.f2DerivIter,
    `ExteriorKoszulDeg4.IsDegLe,
    `ExteriorKoszulDeg4.polarForm,
    `ExteriorKoszulDeg4.degLeSubmodule,
    `ExteriorKoszulDeg4.degQuotDimOn,
    `ExteriorKoszulDeg4.degQuotDim,
    `ExteriorKoszulDeg4.wtZ2,
    `ExteriorKoszulDeg4.walshZ2,
    `ExteriorKoszulDeg4.Alt2FormOn,
    `ExteriorKoszulDeg4.Alt2FormOn.bilin,
    `ExteriorKoszulDeg4.Alt2Form,
    `ExteriorKoszulDeg4.Alt2Form.mat,
    `ExteriorKoszulDeg4.Alt2Form.sympRank,
    `ExteriorKoszulDeg4.Alt2Form.zero,
    `ExteriorKoszulDeg4.Alt2Form.add,
    `ExteriorKoszulDeg4.wedge12Eval,
    `ExteriorKoszulDeg4.wedge22EvalBilin,
    `ExteriorKoszulDeg4.wedge22Eval,
    `ExteriorKoszulDeg4.IsFourFormSyzygy,
    `ExteriorKoszulDeg4.IsKoszulSyzygy,
    `ExteriorKoszulDeg4.IsFourFormSyzygyOn,
    `ExteriorKoszulDeg4.IsKoszulSyzygyOn,
    `ExteriorKoszulDeg4.syzygySubmodule,
    `ExteriorKoszulDeg4.IsDeg3OrUnstructured22Program,
    `ExteriorKoszulDeg4.deg4GateCount,
    `ExteriorKoszulDeg4.sympQuad,
    `ExteriorKoszulDeg4.disjointBentQuartic,
    `ExteriorKoszulDeg4.HasSeparableF2RankLe
  ]
  let propProjections : List Name := [
    `ExteriorKoszulDeg4.MMRectBilinearDecomp.spec,
    `ExteriorKoszulDeg4.Alt2FormOn.alt,
    `ExteriorKoszulDeg4.Alt2Form.symm,
    `ExteriorKoszulDeg4.Alt2Form.diag_zero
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
  logInfo "Audit OK: all 63 Challenge definitions (59 definition_names matching comparator.json 1-to-1 + 4 Prop structure projections, including all inductive constructors) and all 30 headline theorem_names (matching comparator.json 1-to-1) match Solution identically, and all audited Solution foundations lie in {propext, Classical.choice, Quot.sound}."
