module

public import Solution
meta import Lean

/-! Compare the standalone `Challenge` interface with the verified `Solution` environment. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms Det3MC7.mc_det3_le_8
#print axioms Det3MC7.mc_det3_ge_7
#print axioms Det3MC7.mc_det3_rk1_a0_le_6
#print axioms Det3MC7.mc_det3_rk1_a0_ge_6
#print axioms Det3MC7.mc_det3_rk1_a1_le_6
#print axioms Det3MC7.mc_det3_rk2_a0_le_7
#print axioms Det3MC7.mc_det3_rk2_a1_le_7
#print axioms Det3MC7.mc_det3_rk2_a1_ge_6
#print axioms Det3MC7.mc_det3_rk3_tr0_le_7
#print axioms Det3MC7.mc_det3_rk3_tr0_ge_6
#print axioms Det3MC7.mc_truncMul5_le_11
#print axioms Det3MC7.mc_truncMul_step
#print axioms Det3MC7.mc_truncMul_ge_of_base
#print axioms Det3MC7.mc_truncMul5_ge_10_of_truncMul4
#print axioms Det3MC7.mc_truncMul_ge_two_mul_of_truncMul4
#print axioms Det3MC7.mc_truncMul3_ge_5
#print axioms Det3MC7.mc_truncMul_ge_two_mul_sub_one
#print axioms Det3MC7.mc_truncMul5_ge_9

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theorems : List Name := [
    `Det3MC7.mc_det3_le_8,
    `Det3MC7.mc_det3_ge_7,
    `Det3MC7.mc_det3_rk1_a0_le_6,
    `Det3MC7.mc_det3_rk1_a0_ge_6,
    `Det3MC7.mc_det3_rk1_a1_le_6,
    `Det3MC7.mc_det3_rk2_a0_le_7,
    `Det3MC7.mc_det3_rk2_a1_le_7,
    `Det3MC7.mc_det3_rk2_a1_ge_6,
    `Det3MC7.mc_det3_rk3_tr0_le_7,
    `Det3MC7.mc_det3_rk3_tr0_ge_6,
    `Det3MC7.mc_truncMul5_le_11,
    `Det3MC7.mc_truncMul_step,
    `Det3MC7.mc_truncMul_ge_of_base,
    `Det3MC7.mc_truncMul5_ge_10_of_truncMul4,
    `Det3MC7.mc_truncMul_ge_two_mul_of_truncMul4,
    `Det3MC7.mc_truncMul3_ge_5,
    `Det3MC7.mc_truncMul_ge_two_mul_sub_one,
    `Det3MC7.mc_truncMul5_ge_9
  ]
  let defs : List Name := [
    `Det3MC7.Vec,
    `Det3MC7.BFun,
    `Det3MC7.MCAffine,
    `Det3MC7.MCAffine.const,
    `Det3MC7.MCAffine.mask,
    `Det3MC7.MCAffine.eval,
    `Det3MC7.MCGate,
    `Det3MC7.MCGate.lhs,
    `Det3MC7.MCGate.rhs,
    `Det3MC7.MCProgram,
    `Det3MC7.MCCircuit,
    `Det3MC7.MCCircuit.mcSize,
    `Det3MC7.MCCircuit.program,
    `Det3MC7.MCCircuit.outputs,
    `Det3MC7.MCProgram.allWires,
    `Det3MC7.MCCircuit.eval,
    `Det3MC7.MCCircuit.computes,
    `Det3MC7.IsDepth1Program,
    `Det3MC7.HasDepth1QMC,
    `Det3MC7.det3,
    `Det3MC7.det3_rk1_a0,
    `Det3MC7.det3_rk1_a1,
    `Det3MC7.det3_rk2_a0,
    `Det3MC7.det3_rk2_a1,
    `Det3MC7.det3_rk3_tr0,
    `Det3MC7.truncMul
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
  logInfo "Audit OK: all 26 Challenge definitions (including inductive constructors and structure projections) and 18 headline theorems match Solution identically, and all audited Solution foundations lie in {propext, Classical.choice, Quot.sound}."
