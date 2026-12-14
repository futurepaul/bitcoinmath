module

public import Solution
meta import Lean

/-! Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all transitive axioms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms BiasSharingGF2n.sharing_program_ge_d_add_m_sub_1
#print axioms BiasSharingGF2n.sharing_program_ge_d_add_m
#print axioms BiasSharingGF2n.sharing_program_ge_d_add_m_add_1
#print axioms BiasSharingGF2n.sharing_mcCircuit_ge_d_add_m
#print axioms BiasSharingGF2n.sharing_mcCircuit_ge_d_add_m_add_1
#print axioms BiasSharingGF2n.sharing_b2Circuit_nl_ge_d_add_m
#print axioms BiasSharingGF2n.sharing_b2Circuit_nl_ge_d_add_m_add_1
#print axioms BiasSharingGF2n.sharpness_m2_d2_three_ands
#print axioms BiasSharingGF2n.sharpness_m4_d2_six_ands
#print axioms BiasSharingGF2n.quadMap_mcCircuit_ge_d_add_m
#print axioms BiasSharingGF2n.quadMap_mcCircuit_ge_d_add_m_add_1
#print axioms BiasSharingGF2n.mc_fieldMulBool_ge_two_n
#print axioms BiasSharingGF2n.mc_fieldMulBool_ge_two_n_add_1
#print axioms BiasSharingGF2n.mc_gf2nMul_ge_two_n
#print axioms BiasSharingGF2n.mc_gf2nMul_ge_two_n_add_1
#print axioms BiasSharingGF2n.mc_gf2nGaloisMul_ge_two_n
#print axioms BiasSharingGF2n.mc_gf2nGaloisMul_ge_two_n_add_1
#print axioms BiasSharingGF2n.b2_nl_fieldMulBool_ge_two_n
#print axioms BiasSharingGF2n.b2_nl_fieldMulBool_ge_two_n_add_1
#print axioms BiasSharingGF2n.b2_nl_gf2nMul_ge_two_n_add_1
#print axioms BiasSharingGF2n.b2_nl_gf2nGaloisMul_ge_two_n_add_1
#print axioms BiasSharingGF2n.mc_gf2_5_ge_11
#print axioms BiasSharingGF2n.mc_aes_gf2_8_ge_17
#print axioms BiasSharingGF2n.b2_nl_aes_gf2_8_ge_17
#print axioms BiasSharingGF2n.mc_gcm_gf2_128_ge_257
#print axioms BiasSharingGF2n.b2_nl_gcm_gf2_128_ge_257
#print axioms BiasSharingGF2n.mc_nist_b233_ge_467
#print axioms BiasSharingGF2n.b2_nl_nist_b233_ge_467
#print axioms BiasSharingGF2n.mc_nist_b283_ge_567
#print axioms BiasSharingGF2n.b2_nl_nist_b283_ge_567

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theorems : List Name := [
    `BiasSharingGF2n.sharing_program_ge_d_add_m_sub_1,
    `BiasSharingGF2n.sharing_program_ge_d_add_m,
    `BiasSharingGF2n.sharing_program_ge_d_add_m_add_1,
    `BiasSharingGF2n.sharing_mcCircuit_ge_d_add_m,
    `BiasSharingGF2n.sharing_mcCircuit_ge_d_add_m_add_1,
    `BiasSharingGF2n.sharing_b2Circuit_nl_ge_d_add_m,
    `BiasSharingGF2n.sharing_b2Circuit_nl_ge_d_add_m_add_1,
    `BiasSharingGF2n.sharpness_m2_d2_three_ands,
    `BiasSharingGF2n.sharpness_m4_d2_six_ands,
    `BiasSharingGF2n.quadMap_mcCircuit_ge_d_add_m,
    `BiasSharingGF2n.quadMap_mcCircuit_ge_d_add_m_add_1,
    `BiasSharingGF2n.mc_fieldMulBool_ge_two_n,
    `BiasSharingGF2n.mc_fieldMulBool_ge_two_n_add_1,
    `BiasSharingGF2n.mc_gf2nMul_ge_two_n,
    `BiasSharingGF2n.mc_gf2nMul_ge_two_n_add_1,
    `BiasSharingGF2n.mc_gf2nGaloisMul_ge_two_n,
    `BiasSharingGF2n.mc_gf2nGaloisMul_ge_two_n_add_1,
    `BiasSharingGF2n.b2_nl_fieldMulBool_ge_two_n,
    `BiasSharingGF2n.b2_nl_fieldMulBool_ge_two_n_add_1,
    `BiasSharingGF2n.b2_nl_gf2nMul_ge_two_n_add_1,
    `BiasSharingGF2n.b2_nl_gf2nGaloisMul_ge_two_n_add_1,
    `BiasSharingGF2n.mc_gf2_5_ge_11,
    `BiasSharingGF2n.mc_aes_gf2_8_ge_17,
    `BiasSharingGF2n.b2_nl_aes_gf2_8_ge_17,
    `BiasSharingGF2n.mc_gcm_gf2_128_ge_257,
    `BiasSharingGF2n.b2_nl_gcm_gf2_128_ge_257,
    `BiasSharingGF2n.mc_nist_b233_ge_467,
    `BiasSharingGF2n.b2_nl_nist_b233_ge_467,
    `BiasSharingGF2n.mc_nist_b283_ge_567,
    `BiasSharingGF2n.b2_nl_nist_b283_ge_567
  ]
  let defs : List Name := [
    `BiasSharingGF2n.boolToZ2,
    `BiasSharingGF2n.z2ToBool,
    `BiasSharingGF2n.boolVecToZ2,
    `BiasSharingGF2n.MCAffine,
    `BiasSharingGF2n.MCAffine.const,
    `BiasSharingGF2n.MCAffine.mask,
    `BiasSharingGF2n.MCAffine.eval,
    `BiasSharingGF2n.MCGate,
    `BiasSharingGF2n.MCGate.left,
    `BiasSharingGF2n.MCGate.right,
    `BiasSharingGF2n.MCProgram,
    `BiasSharingGF2n.MCProgram.evalWires,
    `BiasSharingGF2n.MCCircuit,
    `BiasSharingGF2n.MCCircuit.mcSize,
    `BiasSharingGF2n.MCCircuit.prog,
    `BiasSharingGF2n.MCCircuit.outputs,
    `BiasSharingGF2n.MCCircuit.eval,
    `BiasSharingGF2n.MCCircuit.computes,
    `BiasSharingGF2n.B2Op,
    `BiasSharingGF2n.isEssentialB2Op,
    `BiasSharingGF2n.isLinearB2Op,
    `BiasSharingGF2n.isAndTypeB2Op,
    `BiasSharingGF2n.B2Wire,
    `BiasSharingGF2n.B2Wire.castSucc,
    `BiasSharingGF2n.B2Gate,
    `BiasSharingGF2n.B2Gate.op,
    `BiasSharingGF2n.B2Gate.left,
    `BiasSharingGF2n.B2Gate.right,
    `BiasSharingGF2n.B2Gate.mapWires,
    `BiasSharingGF2n.B2Program,
    `BiasSharingGF2n.B2Circuit,
    `BiasSharingGF2n.B2Circuit.size,
    `BiasSharingGF2n.B2Circuit.program,
    `BiasSharingGF2n.B2Circuit.outputs,
    `BiasSharingGF2n.B2Program.eval,
    `BiasSharingGF2n.B2Program.trace,
    `BiasSharingGF2n.B2Circuit.eval,
    `BiasSharingGF2n.B2Circuit.computes,
    `BiasSharingGF2n.B2Program.lines,
    `BiasSharingGF2n.B2Program.nonlinearGateCount,
    `BiasSharingGF2n.B2Circuit.nonlinearGateCount,
    `BiasSharingGF2n.linComb,
    `BiasSharingGF2n.prefixSpan,
    `BiasSharingGF2n.IsProductProgram,
    `BiasSharingGF2n.affSubspace,
    `BiasSharingGF2n.chi,
    `BiasSharingGF2n.HasBiasBound,
    `BiasSharingGF2n.F2Fun,
    `BiasSharingGF2n.f2Deriv,
    `BiasSharingGF2n.IsQuad,
    `BiasSharingGF2n.polarVal,
    `BiasSharingGF2n.polarForm,
    `BiasSharingGF2n.altRank,
    `BiasSharingGF2n.quadRank,
    `BiasSharingGF2n.fieldMulBool,
    `BiasSharingGF2n.gf2nMul,
    `BiasSharingGF2n.galoisFieldBasis,
    `BiasSharingGF2n.gf2nGaloisMul,
    `BiasSharingGF2n.polyGF32,
    `BiasSharingGF2n.polyAES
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
  logInfo "Audit OK: all 60 Challenge definitions (including inductive constructors and structure projections) and 30 headline theorems match Solution identically, and all audited Solution foundations lie in {propext, Classical.choice, Quot.sound}."
