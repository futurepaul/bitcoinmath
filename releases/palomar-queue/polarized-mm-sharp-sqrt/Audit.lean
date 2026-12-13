module

public import Solution
meta import Lean

/-! Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all transitive axioms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms PolarizedMMSharp.rect_row_filtration_sharp
#print axioms PolarizedMMSharp.polarized_sharp_square_extraction
#print axioms PolarizedMMSharp.polarized_sharp_square_obstruction
#print axioms PolarizedMMSharp.polarized_annihilation_threshold_exact_any_field
#print axioms PolarizedMMSharp.polarized_sharp_square_tensor_rank_lb_any_field
#print axioms PolarizedMMSharp.track19_subspace_deg2_sharp_square_tensor_rank_le
#print axioms PolarizedMMSharp.track19_subspace_deg2_sharp_linear_scale

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theorems : List Name := [
    `PolarizedMMSharp.rect_row_filtration_sharp,
    `PolarizedMMSharp.polarized_sharp_square_extraction,
    `PolarizedMMSharp.polarized_sharp_square_obstruction,
    `PolarizedMMSharp.polarized_annihilation_threshold_exact_any_field,
    `PolarizedMMSharp.polarized_sharp_square_tensor_rank_lb_any_field,
    `PolarizedMMSharp.track19_subspace_deg2_sharp_square_tensor_rank_le,
    `PolarizedMMSharp.track19_subspace_deg2_sharp_linear_scale
  ]
  let defs : List Name := [
    `PolarizedMMSharp.MMRectBilinearDecomp,
    `PolarizedMMSharp.MMRectBilinearDecomp.U,
    `PolarizedMMSharp.MMRectBilinearDecomp.V,
    `PolarizedMMSharp.MMRectBilinearDecomp.W,
    `PolarizedMMSharp.mmRectBilinearDecomp_schoolbook,
    `PolarizedMMSharp.mmRectTensorRank,
    `PolarizedMMSharp.mmTensorRank,
    `PolarizedMMSharp.f2MMTensorRank,
    `PolarizedMMSharp.boolToZ2,
    `PolarizedMMSharp.z2ToBool,
    `PolarizedMMSharp.MCAffine,
    `PolarizedMMSharp.MCAffine.const,
    `PolarizedMMSharp.MCAffine.mask,
    `PolarizedMMSharp.MCAffine.evalZ2,
    `PolarizedMMSharp.MCAffine.eval,
    `PolarizedMMSharp.MCGate,
    `PolarizedMMSharp.MCGate.lhs,
    `PolarizedMMSharp.MCGate.rhs,
    `PolarizedMMSharp.MCProgram,
    `PolarizedMMSharp.MCCircuit,
    `PolarizedMMSharp.MCCircuit.mcSize,
    `PolarizedMMSharp.MCCircuit.program,
    `PolarizedMMSharp.MCCircuit.outputs,
    `PolarizedMMSharp.MCProgram.allWires,
    `PolarizedMMSharp.MCProgram.wireZ2,
    `PolarizedMMSharp.MCCircuit.eval,
    `PolarizedMMSharp.MCCircuit.computes,
    `PolarizedMMSharp.f2MMRect,
    `PolarizedMMSharp.f2MM,
    `PolarizedMMSharp.f2Deriv,
    `PolarizedMMSharp.f2DerivIter,
    `PolarizedMMSharp.IsDegLe
  ]
  let propProjections : List Name := [
    `PolarizedMMSharp.MMRectBilinearDecomp.spec
  ]
  let checkAxioms (nm : Name) : CommandElabM Unit := do
    for ax in ← Lean.collectAxioms nm do
      unless allowedAxioms.contains ax do
        throwError "Disallowed foundation {ax} used by {nm} in Solution"
  for nm in defs do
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
  for nm in theorems do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or statement type differ for theorem {nm}"
    checkAxioms nm
  logInfo "Audit OK: all 33 Challenge definitions (32 types/defs/data projections + 1 Prop projection, including all inductive constructors) and 7 headline theorems match Solution identically, and all audited Solution foundations lie in {propext, Classical.choice, Quot.sound}."
