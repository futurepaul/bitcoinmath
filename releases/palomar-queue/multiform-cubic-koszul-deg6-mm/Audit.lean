module

public import Solution
meta import Lean

/-!
Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all foundations of every shared definition, inductive type & constructor,
structure projection, and all 26 headline theorems (matching `comparator.json` 1-to-1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms MultiformCubicKoszul.cubic_wedge_cubic_koszul_rigidity_14
#print axioms MultiformCubicKoszul.cubic_mul_cubic_deg5_koszul_rigidity_14
#print axioms MultiformCubicKoszul.galois_det3_koszul_rigidity_all_m_ge_7
#print axioms MultiformCubicKoszul.exists_rigid_alt3_f2_10
#print axioms MultiformCubicKoszul.cubic_wedge_cubic_exact_min_dim_10
#print axioms MultiformCubicKoszul.multiform_lin_wedge_cubic_rigidity
#print axioms MultiformCubicKoszul.multiform_quad_wedge_cubic_rigidity
#print axioms MultiformCubicKoszul.multiform_cubic_wedge_cubic_koszul_rigidity
#print axioms MultiformCubicKoszul.galois_det3_multiform_contraction_rank_exact
#print axioms MultiformCubicKoszul.galois_det3_multiform_koszul_rigidity
#print axioms MultiformCubicKoszul.galois_cubic_obstruction_family_all_s
#print axioms MultiformCubicKoszul.multiform_cubic_koszul_bounds_all_s
#print axioms MultiformCubicKoszul.multiform_cubic_mul_cubic_deg5_collapse
#print axioms MultiformCubicKoszul.multiform_quad_mul_cubic_deg4_collapse
#print axioms MultiformCubicKoszul.multiform_lin_mul_cubic_deg3_collapse
#print axioms MultiformCubicKoszul.multiform_cubic_mul_cubic_deg3_zero_cut_collapse
#print axioms MultiformCubicKoszul.hybrid_lin_cubic_plus_quad_quad_decoupling
#print axioms MultiformCubicKoszul.hybrid_deg6_cubic_and_deg4_quad_collapse
#print axioms MultiformCubicKoszul.deg6_cubic_cubic_zero_cut_collapse_to_deg3
#print axioms MultiformCubicKoszul.track42_deg6_cubic_cubic_mm
#print axioms MultiformCubicKoszul.track42_deg6_cubic_cubic_matsq_quarter_nsq
#print axioms MultiformCubicKoszul.hybrid_deg6_cubic_and_deg4_collapse_to_deg3
#print axioms MultiformCubicKoszul.track42_hybrid_deg6_deg4_mm
#print axioms MultiformCubicKoszul.track42_hybrid_deg6_deg4_matsq_quarter_nsq
#print axioms MultiformCubicKoszul.low_contraction_rank_cubic_unbounded_kill_codim
#print axioms MultiformCubicKoszul.track42_master_capstone

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedFoundations : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `MultiformCubicKoszul.cubic_wedge_cubic_koszul_rigidity_14,
    `MultiformCubicKoszul.cubic_mul_cubic_deg5_koszul_rigidity_14,
    `MultiformCubicKoszul.galois_det3_koszul_rigidity_all_m_ge_7,
    `MultiformCubicKoszul.exists_rigid_alt3_f2_10,
    `MultiformCubicKoszul.cubic_wedge_cubic_exact_min_dim_10,
    `MultiformCubicKoszul.multiform_lin_wedge_cubic_rigidity,
    `MultiformCubicKoszul.multiform_quad_wedge_cubic_rigidity,
    `MultiformCubicKoszul.multiform_cubic_wedge_cubic_koszul_rigidity,
    `MultiformCubicKoszul.galois_det3_multiform_contraction_rank_exact,
    `MultiformCubicKoszul.galois_det3_multiform_koszul_rigidity,
    `MultiformCubicKoszul.galois_cubic_obstruction_family_all_s,
    `MultiformCubicKoszul.multiform_cubic_koszul_bounds_all_s,
    `MultiformCubicKoszul.multiform_cubic_mul_cubic_deg5_collapse,
    `MultiformCubicKoszul.multiform_quad_mul_cubic_deg4_collapse,
    `MultiformCubicKoszul.multiform_lin_mul_cubic_deg3_collapse,
    `MultiformCubicKoszul.multiform_cubic_mul_cubic_deg3_zero_cut_collapse,
    `MultiformCubicKoszul.hybrid_lin_cubic_plus_quad_quad_decoupling,
    `MultiformCubicKoszul.hybrid_deg6_cubic_and_deg4_quad_collapse,
    `MultiformCubicKoszul.deg6_cubic_cubic_zero_cut_collapse_to_deg3,
    `MultiformCubicKoszul.track42_deg6_cubic_cubic_mm,
    `MultiformCubicKoszul.track42_deg6_cubic_cubic_matsq_quarter_nsq,
    `MultiformCubicKoszul.hybrid_deg6_cubic_and_deg4_collapse_to_deg3,
    `MultiformCubicKoszul.track42_hybrid_deg6_deg4_mm,
    `MultiformCubicKoszul.track42_hybrid_deg6_deg4_matsq_quarter_nsq,
    `MultiformCubicKoszul.low_contraction_rank_cubic_unbounded_kill_codim,
    `MultiformCubicKoszul.track42_master_capstone
  ]
  let definitionNames : List Name := [
    `MultiformCubicKoszul.MMRectBilinearDecomp,
    `MultiformCubicKoszul.MMRectBilinearDecomp.U,
    `MultiformCubicKoszul.MMRectBilinearDecomp.V,
    `MultiformCubicKoszul.MMRectBilinearDecomp.W,
    `MultiformCubicKoszul.mmRectBilinearDecomp_schoolbook,
    `MultiformCubicKoszul.mmRectTensorRank,
    `MultiformCubicKoszul.mmTensorRank,
    `MultiformCubicKoszul.f2MMTensorRank,
    `MultiformCubicKoszul.boolToZ2,
    `MultiformCubicKoszul.z2ToBool,
    `MultiformCubicKoszul.MCAffine,
    `MultiformCubicKoszul.MCAffine.const,
    `MultiformCubicKoszul.MCAffine.mask,
    `MultiformCubicKoszul.MCAffine.evalZ2,
    `MultiformCubicKoszul.MCAffine.eval,
    `MultiformCubicKoszul.MCGate,
    `MultiformCubicKoszul.MCGate.lhs,
    `MultiformCubicKoszul.MCGate.rhs,
    `MultiformCubicKoszul.MCProgram,
    `MultiformCubicKoszul.MCCircuit,
    `MultiformCubicKoszul.MCCircuit.mcSize,
    `MultiformCubicKoszul.MCCircuit.program,
    `MultiformCubicKoszul.MCCircuit.outputs,
    `MultiformCubicKoszul.MCProgram.allWires,
    `MultiformCubicKoszul.MCProgram.wireZ2,
    `MultiformCubicKoszul.MCCircuit.eval,
    `MultiformCubicKoszul.MCCircuit.computes,
    `MultiformCubicKoszul.f2MMRect,
    `MultiformCubicKoszul.f2MM,
    `MultiformCubicKoszul.f2MatSq,
    `MultiformCubicKoszul.f2Deriv,
    `MultiformCubicKoszul.f2DerivIter,
    `MultiformCubicKoszul.IsDegLe,
    `MultiformCubicKoszul.polarForm,
    `MultiformCubicKoszul.degLeSubmodule,
    `MultiformCubicKoszul.degQuotDimOn,
    `MultiformCubicKoszul.degQuotDim,
    `MultiformCubicKoszul.Alt2FormOn,
    `MultiformCubicKoszul.Alt2FormOn.bilin,
    `MultiformCubicKoszul.AltFormOn,
    `MultiformCubicKoszul.alt2ToAltForm,
    `MultiformCubicKoszul.wedgeAlt,
    `MultiformCubicKoszul.topFormOn,
    `MultiformCubicKoszul.IsGoodDeg3Gate,
    `MultiformCubicKoszul.wedgeLeftAlt3,
    `MultiformCubicKoszul.contractAlt3,
    `MultiformCubicKoszul.linToAlt1,
    `MultiformCubicKoszul.multiWedgeAlt3,
    `MultiformCubicKoszul.cubicKoszulRankBound,
    `MultiformCubicKoszul.hybridCubicRankBound,
    `MultiformCubicKoszul.IsDeg3OrHighRankCubicCubicProgram,
    `MultiformCubicKoszul.IsDeg3OrHybridDeg4AndHighRankDeg6Program
  ]
  let propProjections : List Name := [
    `MultiformCubicKoszul.MMRectBilinearDecomp.spec,
    `MultiformCubicKoszul.Alt2FormOn.alt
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
  logInfo s!"Audit OK: all {definitionNames.length} Challenge definitions (matching comparator.json 1-to-1, including all inductive constructors & non-Prop structure projections), all {propProjections.length} Prop structure projections, and all {theoremNames.length} headline theorem_names (matching comparator.json 1-to-1) match Solution identically, and all audited Challenge definitions and Solution foundations lie strictly in {allowedFoundations}."
