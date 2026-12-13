module

public import Solution
import all RhoFloor.FiniteFieldMulMCFloor
import all RhoFloor.MulMCSuperLogStarFloor
import all RhoFloor.MulMCBoundedDepthLinearFloor
meta import Lean

/-!
# Statement and foundation audit

Load the Challenge into a separate Lean environment. Check definition bodies and
inductive signatures, then compare the theorem statements. Check the transitive
axioms of every declaration in the ported library, including private declarations.
-/

set_option maxHeartbeats 0 in
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let solution ← getEnv
  let challenge ← importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  let models : List Name := [
    `RhoFloor.MulMCSuperLogStarFloor.boolToZ2,
    `RhoFloor.MulMCSuperLogStarFloor.z2ToBool,
    `RhoFloor.MulMCSuperLogStarFloor.MCAffine,
    `RhoFloor.MulMCSuperLogStarFloor.MCAffine.eval,
    `RhoFloor.MulMCSuperLogStarFloor.MCGate,
    `RhoFloor.MulMCSuperLogStarFloor.MCProgram,
    `RhoFloor.MulMCSuperLogStarFloor.MCProgram.evalWires,
    `RhoFloor.MulMCSuperLogStarFloor.MCCircuit,
    `RhoFloor.MulMCSuperLogStarFloor.MCCircuit.eval,
    `RhoFloor.MulMCSuperLogStarFloor.MCCircuit.computes,
    `RhoFloor.MulMCSuperLogStarFloor.F2Fun,
    `RhoFloor.MulMCSuperLogStarFloor.f2Deriv,
    `RhoFloor.MulMCSuperLogStarFloor.IsQuad,
    `RhoFloor.MulMCSuperLogStarFloor.polarVal,
    `RhoFloor.MulMCSuperLogStarFloor.polarForm,
    `RhoFloor.MulMCSuperLogStarFloor.altRank,
    `RhoFloor.MulMCSuperLogStarFloor.quadRank,
    `RhoFloor.MulMCSuperLogStarFloor.IsDeg2Program,
    `RhoFloor.MulMCBoundedDepthLinearFloor.affDepth,
    `RhoFloor.MulMCBoundedDepthLinearFloor.progWireDepth,
    `RhoFloor.MulMCBoundedDepthLinearFloor.progMultDepth,
    `RhoFloor.MulMCBoundedDepthLinearFloor.mcCircuit_multDepth,
    `RhoFloor.MulMCBoundedDepthLinearFloor.progLayerCount,
    `RhoFloor.FiniteFieldMulMCFloor.fieldMulBool,
    `RhoFloor.FiniteFieldMulMCFloor.gf2nMul,
    `RhoFloor.FiniteFieldMulMCFloor.galoisFieldBasis,
    `RhoFloor.FiniteFieldMulMCFloor.gf2nGaloisMul,
    `RhoFloor.FiniteFieldMulMCFloor.fieldMulQuad,
    `RhoFloor.FiniteFieldMulMCFloor.B2Op,
    `RhoFloor.FiniteFieldMulMCFloor.isEssentialB2Op,
    `RhoFloor.FiniteFieldMulMCFloor.isLinearB2Op,
    `RhoFloor.FiniteFieldMulMCFloor.isAndTypeB2Op,
    `RhoFloor.FiniteFieldMulMCFloor.B2Wire,
    `RhoFloor.FiniteFieldMulMCFloor.B2Wire.castSucc,
    `RhoFloor.FiniteFieldMulMCFloor.B2Gate,
    `RhoFloor.FiniteFieldMulMCFloor.B2Gate.mapWires,
    `RhoFloor.FiniteFieldMulMCFloor.B2Program,
    `RhoFloor.FiniteFieldMulMCFloor.B2Circuit,
    `RhoFloor.FiniteFieldMulMCFloor.B2Program.eval,
    `RhoFloor.FiniteFieldMulMCFloor.B2Program.trace,
    `RhoFloor.FiniteFieldMulMCFloor.B2Circuit.eval,
    `RhoFloor.FiniteFieldMulMCFloor.B2Circuit.computes,
    `RhoFloor.FiniteFieldMulMCFloor.B2Program.lines,
    `RhoFloor.FiniteFieldMulMCFloor.B2Program.nonlinearGateCount,
    `RhoFloor.FiniteFieldMulMCFloor.B2Circuit.nonlinearGateCount,
    `RhoFloor.FiniteFieldMulMCFloor.polyGF4,
    `RhoFloor.FiniteFieldMulMCFloor.polyGF8,
    `RhoFloor.FiniteFieldMulMCFloor.polyGF16,
    `RhoFloor.FiniteFieldMulMCFloor.polyAES
  ]
  let support : List Name := [
    `RhoFloor.MulMCSuperLogStarFloor.z2_add_self,
    `RhoFloor.MulMCSuperLogStarFloor.z2_eq_zero_or_one,
    `RhoFloor.MulMCSuperLogStarFloor.z2_two_eq_zero,
    `RhoFloor.MulMCSuperLogStarFloor.z2_four_eq_zero,
    `RhoFloor.MulMCSuperLogStarFloor.z2_eq_iff_add_eq_zero,
    `RhoFloor.MulMCSuperLogStarFloor.isQuad_iff_deriv2_const,
    `RhoFloor.MulMCSuperLogStarFloor.polarVal_symm,
    `RhoFloor.MulMCSuperLogStarFloor.polarVal_add_left,
    `RhoFloor.MulMCBoundedDepthLinearFloor.progWireDepth_gate_pos,
    `RhoFloor.FiniteFieldMulMCFloor.fieldMulQuad_polarVal,
    `RhoFloor.FiniteFieldMulMCFloor.fieldMulQuad_isQuad
  ]
  let headlines : List Name := [
    `RhoFloor.FiniteFieldMulMCFloor.fieldMulQuad_quadRank_eq_two_n,
    `RhoFloor.FiniteFieldMulMCFloor.mc_gf2nMul_ge_two_n_sub_1,
    `RhoFloor.FiniteFieldMulMCFloor.b2_nl_gf2nMul_ge_two_n_sub_1,
    `RhoFloor.FiniteFieldMulMCFloor.mc_gf2nMul_ge_two_n_of_le_nine,
    `RhoFloor.FiniteFieldMulMCFloor.polyAES_irreducible,
    `RhoFloor.FiniteFieldMulMCFloor.mc_gf2_2_eq_3,
    `RhoFloor.FiniteFieldMulMCFloor.mc_gf2_3_eq_6,
    `RhoFloor.FiniteFieldMulMCFloor.mc_gf2_4_le_9,
    `RhoFloor.FiniteFieldMulMCFloor.mc_aes_gf2_8_ge_16,
    `RhoFloor.FiniteFieldMulMCFloor.mc_aes_gf2_8_le_24,
    `RhoFloor.FiniteFieldMulMCFloor.mc_gcm_gf2_128_ge_255,
    `RhoFloor.FiniteFieldMulMCFloor.mc_nist_b233_ge_465,
    `RhoFloor.FiniteFieldMulMCFloor.mc_nist_b283_ge_565,
    `RhoFloor.FiniteFieldMulMCFloor.gf2nMul_deg2_griesmer_linear,
    `RhoFloor.FiniteFieldMulMCFloor.gf2nMul_deg2_elias_bassalygo_linear,
    `RhoFloor.FiniteFieldMulMCFloor.gf2nMul_deg2_mrrw1_floor,
    `RhoFloor.FiniteFieldMulMCFloor.aes_poly_deg2_mc_ge_20,
    `RhoFloor.FiniteFieldMulMCFloor.gcm_gf2_128_deg2_mc_ge_425,
    `RhoFloor.FiniteFieldMulMCFloor.nist_b233_deg2_mc_ge_790,
    `RhoFloor.FiniteFieldMulMCFloor.nist_b283_deg2_mc_ge_964,
    `RhoFloor.FiniteFieldMulMCFloor.gf2nMul_depth2_layer_bottleneck
  ]
  for name in models ++ support ++ headlines do
    let some expected := challenge.find? name
      | throwError "Missing in Challenge: {name}"
    let some proved := solution.find? name
      | throwError "Missing in Solution: {name}"
    if expected.levelParams != proved.levelParams || expected.type != proved.type then
      throwError "Type or universe mismatch: {name}"
    if models.contains name then
      if expected.value? != proved.value? then
        throwError "Definition body mismatch: {name}"
      match expected, proved with
      | .inductInfo c, .inductInfo s =>
        if c.numParams != s.numParams || c.numIndices != s.numIndices || c.ctors != s.ctors then
          throwError "Inductive signature mismatch: {name}"
        for ctor in c.ctors do
          let some expectedCtor := challenge.find? ctor
            | throwError "Missing Challenge constructor: {ctor}"
          let some provedCtor := solution.find? ctor
            | throwError "Missing Solution constructor: {ctor}"
          if expectedCtor.levelParams != provedCtor.levelParams || expectedCtor.type != provedCtor.type then
            throwError "Constructor signature mismatch: {ctor}"
      | .defnInfo _, .defnInfo _ => pure ()
      | _, _ => throwError "Definition kind mismatch: {name}"
  let mut audited : Nat := 0
  let mut usedAxioms : List Name := []
  for i in [:solution.header.moduleNames.size] do
    let moduleName := solution.header.moduleNames[i]!
    if !moduleName.toString.startsWith "RhoFloor." then continue
    for name in solution.header.moduleData[i]!.constNames do
      for axiomName in (← Lean.collectAxioms name) do
        if !allowedAxioms.contains axiomName then
          throwError "Disallowed foundation {axiomName} used by {name}"
        if !usedAxioms.contains axiomName then
          usedAxioms := axiomName :: usedAxioms
      audited := audited + 1
  let foundations := String.intercalate ", " (allowedAxioms.filter usedAxioms.contains |>.map Name.toString)
  logInfo m!"Audit OK: {models.length} Challenge model declarations, {support.length} supporting facts, and {headlines.length} headline theorems match Solution. Checked {audited} library declarations. Foundations: [{foundations}]."
