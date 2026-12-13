module

public import Solution
meta import Lean

/-! Compare the standalone `Challenge` interface with the verified `Solution` environment. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms TruncMul4MC8.mc_truncMul4_ge_8
#print axioms TruncMul4MC8.mc_truncMul4_le_8
#print axioms TruncMul4MC8.not_qmc_truncMul4_7
#print axioms TruncMul4MC8.mc_cycMul4_ge_8
#print axioms TruncMul4MC8.mc_cycMul4_le_8
#print axioms TruncMul4MC8.not_qmc_cycMul4_7

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theorems : List Name := [
    `TruncMul4MC8.mc_truncMul4_ge_8,
    `TruncMul4MC8.mc_truncMul4_le_8,
    `TruncMul4MC8.not_qmc_truncMul4_7,
    `TruncMul4MC8.mc_cycMul4_ge_8,
    `TruncMul4MC8.mc_cycMul4_le_8,
    `TruncMul4MC8.not_qmc_cycMul4_7
  ]
  let defs : List Name := [
    `TruncMul4MC8.Vec,
    `TruncMul4MC8.BFun,
    `TruncMul4MC8.MCAffine,
    `TruncMul4MC8.MCAffine.const,
    `TruncMul4MC8.MCAffine.mask,
    `TruncMul4MC8.MCAffine.eval,
    `TruncMul4MC8.MCGate,
    `TruncMul4MC8.MCGate.lhs,
    `TruncMul4MC8.MCGate.rhs,
    `TruncMul4MC8.MCProgram,
    `TruncMul4MC8.MCCircuit,
    `TruncMul4MC8.MCCircuit.mcSize,
    `TruncMul4MC8.MCCircuit.program,
    `TruncMul4MC8.MCCircuit.outputs,
    `TruncMul4MC8.MCProgram.allWires,
    `TruncMul4MC8.MCCircuit.eval,
    `TruncMul4MC8.MCCircuit.computes,
    `TruncMul4MC8.IsDepth1Program,
    `TruncMul4MC8.HasDepth1QMC,
    `TruncMul4MC8.truncMul4,
    `TruncMul4MC8.cycMul4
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
  for nm in theorems do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or statement type differ for theorem {nm}"
    checkAxioms nm
  logInfo "Audit OK: all 21 Challenge definitions (including inductive constructors and structure projections) and 6 headline theorems match Solution identically, and all audited Solution foundations lie in {propext, Classical.choice, Quot.sound}."
