module

public import Solution
meta import Lean

/-! Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all transitive axioms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms ModMulMC.b2_to_mc_simulation
#print axioms ModMulMC.mcProgram_wire_mem_polyLe
#print axioms ModMulMC.mcProgram_gate_mem_polyLe
#print axioms ModMulMC.faceSum_eq_zero_of_mem_polyLe
#print axioms ModMulMC.mc_ge_of_face_rowSpan_finrank
#print axioms ModMulMC.mc_ge_add_sub_two_of_face_rank
#print axioms ModMulMC.mc_ge_of_face_full_span
#print axioms ModMulMC.b2_nl_ge_of_face_full_span
#print axioms ModMulMC.sharpness_degree_filtration_exact
#print axioms ModMulMC.p521_modMul_mc_ge_1052_on_valid
#print axioms ModMulMC.p521_modMul_mc_ge_1052
#print axioms ModMulMC.p521_modMul_b2_nl_ge_1052_on_valid
#print axioms ModMulMC.p521_modMul_b2_nl_ge_1052
#print axioms ModMulMC.secp256k1_modMul_mc_ge_515_on_valid
#print axioms ModMulMC.secp256k1_modMul_mc_ge_515
#print axioms ModMulMC.secp256k1_modMul_b2_nl_ge_515_on_valid
#print axioms ModMulMC.secp256k1_modMul_b2_nl_ge_515
#print axioms ModMulMC.track28_modmul_mc_master

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `ModMulMC.b2_to_mc_simulation,
    `ModMulMC.mcProgram_wire_mem_polyLe,
    `ModMulMC.mcProgram_gate_mem_polyLe,
    `ModMulMC.faceSum_eq_zero_of_mem_polyLe,
    `ModMulMC.mc_ge_of_face_rowSpan_finrank,
    `ModMulMC.mc_ge_add_sub_two_of_face_rank,
    `ModMulMC.mc_ge_of_face_full_span,
    `ModMulMC.b2_nl_ge_of_face_full_span,
    `ModMulMC.sharpness_degree_filtration_exact,
    `ModMulMC.p521_modMul_mc_ge_1052_on_valid,
    `ModMulMC.p521_modMul_mc_ge_1052,
    `ModMulMC.p521_modMul_b2_nl_ge_1052_on_valid,
    `ModMulMC.p521_modMul_b2_nl_ge_1052,
    `ModMulMC.secp256k1_modMul_mc_ge_515_on_valid,
    `ModMulMC.secp256k1_modMul_mc_ge_515,
    `ModMulMC.secp256k1_modMul_b2_nl_ge_515_on_valid,
    `ModMulMC.secp256k1_modMul_b2_nl_ge_515,
    `ModMulMC.track28_modmul_mc_master
  ]
  let definitionNames : List Name := [
    `ModMulMC.boolToZ2,
    `ModMulMC.MCAffine,
    `ModMulMC.MCAffine.const,
    `ModMulMC.MCAffine.mask,
    `ModMulMC.MCAffine.eval,
    `ModMulMC.MCGate,
    `ModMulMC.MCGate.left,
    `ModMulMC.MCGate.right,
    `ModMulMC.MCProgram,
    `ModMulMC.MCProgram.evalWires,
    `ModMulMC.MCCircuit,
    `ModMulMC.MCCircuit.mcSize,
    `ModMulMC.MCCircuit.prog,
    `ModMulMC.MCCircuit.outputs,
    `ModMulMC.MCCircuit.eval,
    `ModMulMC.MCCircuit.computesOn,
    `ModMulMC.MCCircuit.computes,
    `ModMulMC.B2Op,
    `ModMulMC.isEssentialB2Op,
    `ModMulMC.isLinearB2Op,
    `ModMulMC.isAndTypeB2Op,
    `ModMulMC.B2Wire,
    `ModMulMC.B2Wire.castSucc,
    `ModMulMC.B2Gate,
    `ModMulMC.B2Gate.op,
    `ModMulMC.B2Gate.left,
    `ModMulMC.B2Gate.right,
    `ModMulMC.B2Gate.mapWires,
    `ModMulMC.B2Program,
    `ModMulMC.B2Circuit,
    `ModMulMC.B2Circuit.size,
    `ModMulMC.B2Circuit.program,
    `ModMulMC.B2Circuit.outputs,
    `ModMulMC.B2Program.eval,
    `ModMulMC.B2Program.trace,
    `ModMulMC.B2Circuit.eval,
    `ModMulMC.B2Circuit.computesOn,
    `ModMulMC.B2Circuit.computes,
    `ModMulMC.B2Program.lines,
    `ModMulMC.B2Program.nonlinearGateCount,
    `ModMulMC.B2Circuit.nonlinearGateCount,
    `ModMulMC.F2Fun,
    `ModMulMC.monom,
    `ModMulMC.PolyLe,
    `ModMulMC.CoordFace,
    `ModMulMC.CoordFace.base,
    `ModMulMC.CoordFace.free,
    `ModMulMC.CoordFace.dim,
    `ModMulMC.facePoints,
    `ModMulMC.faceSum,
    `ModMulMC.faceRow,
    `ModMulMC.sharpTarget,
    `ModMulMC.bitsToNat,
    `ModMulMC.natToBits,
    `ModMulMC.leftHalf,
    `ModMulMC.rightHalf,
    `ModMulMC.xVal,
    `ModMulMC.yVal,
    `ModMulMC.ValidModMulPair,
    `ModMulMC.modMulBits,
    `ModMulMC.p521Mod,
    `ModMulMC.ValidP521Pair,
    `ModMulMC.p521MulBits,
    `ModMulMC.secp256k1P,
    `ModMulMC.ValidSecp256k1Pair,
    `ModMulMC.secp256k1MulBits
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
  for nm in theoremNames do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or statement type differ for theorem {nm}"
    checkAxioms nm
  logInfo "Audit OK: all 66 Challenge definitions (matching comparator.json 1-to-1, including all inductive constructors and structure projections) and all 18 headline theorem_names (matching comparator.json 1-to-1) match Solution identically, and all audited Solution foundations lie in {propext, Classical.choice, Quot.sound}."
