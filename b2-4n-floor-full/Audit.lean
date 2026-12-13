module

public import Solution
import all RhoFloor.FullB2Beyond3nFloor
import all RhoFloor.Explicit4nAffineDisperserFloor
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
    `RhoFloor.FullB2Beyond3nFloor.B2Op,
    `RhoFloor.FullB2Beyond3nFloor.B2Wire,
    `RhoFloor.FullB2Beyond3nFloor.B2Wire.castSucc,
    `RhoFloor.FullB2Beyond3nFloor.B2Gate,
    `RhoFloor.FullB2Beyond3nFloor.B2Program,
    `RhoFloor.FullB2Beyond3nFloor.B2Circuit,
    `RhoFloor.FullB2Beyond3nFloor.B2Program.eval,
    `RhoFloor.FullB2Beyond3nFloor.B2Program.trace,
    `RhoFloor.FullB2Beyond3nFloor.B2Circuit.eval,
    `RhoFloor.FullB2Beyond3nFloor.boolToZ2,
    `RhoFloor.FullB2Beyond3nFloor.z2ToBool,
    `RhoFloor.FullB2Beyond3nFloor.boolVecToZ2,
    `RhoFloor.FullB2Beyond3nFloor.inAff,
    `RhoFloor.FullB2Beyond3nFloor.IsAffineDisperser,
    `RhoFloor.FullB2Beyond3nFloor.logDisperserDim,
    `RhoFloor.FullB2Beyond3nFloor.z2Sign,
    `RhoFloor.FullB2Beyond3nFloor.boolSign,
    `RhoFloor.FullB2Beyond3nFloor.z2Dot,
    `RhoFloor.FullB2Beyond3nFloor.walshCoeff,
    `RhoFloor.FullB2Beyond3nFloor.blockEncode,
    `RhoFloor.FullB2Beyond3nFloor.ecPointBits,
    `RhoFloor.FullB2Beyond3nFloor.secp256k1_p,
    `RhoFloor.FullB2Beyond3nFloor.secp256k1_Gx,
    `RhoFloor.FullB2Beyond3nFloor.secp256k1_Gy,
    `RhoFloor.FullB2Beyond3nFloor.secp256k1_G2x,
    `RhoFloor.FullB2Beyond3nFloor.secp256k1_G2y,
    `RhoFloor.FullB2Beyond3nFloor.p521_p,
    `RhoFloor.FullB2Beyond3nFloor.p521_a,
    `RhoFloor.FullB2Beyond3nFloor.p521_b,
    `RhoFloor.FullB2Beyond3nFloor.p521_Gx,
    `RhoFloor.FullB2Beyond3nFloor.p521_Gy,
    `RhoFloor.FullB2Beyond3nFloor.p521_G2x,
    `RhoFloor.FullB2Beyond3nFloor.p521_G2y,
    `RhoFloor.FullB2Beyond3nFloor.smart11_p,
    `RhoFloor.FullB2Beyond3nFloor.smart11_a,
    `RhoFloor.FullB2Beyond3nFloor.smart11_b,
    `RhoFloor.FullB2Beyond3nFloor.smart11_Gx,
    `RhoFloor.FullB2Beyond3nFloor.smart11_Gy,
    `RhoFloor.FullB2Beyond3nFloor.smart11_G2x,
    `RhoFloor.FullB2Beyond3nFloor.smart11_G2y,
    `RhoFloor.Explicit4nAffineDisperserFloor.bskWeight,
    `RhoFloor.Explicit4nAffineDisperserFloor.bskPow,
    `RhoFloor.Explicit4nAffineDisperserFloor.symDPStep,
    `RhoFloor.Explicit4nAffineDisperserFloor.symDP,
    `RhoFloor.Explicit4nAffineDisperserFloor.bskSymDP,
    `RhoFloor.Explicit4nAffineDisperserFloor.bskDimTight,
    `RhoFloor.Explicit4nAffineDisperserFloor.blockFieldEquiv,
    `RhoFloor.Explicit4nAffineDisperserFloor.bskFn,
    `RhoFloor.Explicit4nAffineDisperserFloor.galoisBasisEquiv,
    `RhoFloor.Explicit4nAffineDisperserFloor.galoisCoord0,
    `RhoFloor.Explicit4nAffineDisperserFloor.galoisBskFn,
    `RhoFloor.Explicit4nAffineDisperserFloor.padBoolFn,
    `RhoFloor.Explicit4nAffineDisperserFloor.gf2Zero,
    `RhoFloor.Explicit4nAffineDisperserFloor.gf2One,
    `RhoFloor.Explicit4nAffineDisperserFloor.gf2Add,
    `RhoFloor.Explicit4nAffineDisperserFloor.gf2MulX,
    `RhoFloor.Explicit4nAffineDisperserFloor.gf2MulList,
    `RhoFloor.Explicit4nAffineDisperserFloor.gf2Mul,
    `RhoFloor.Explicit4nAffineDisperserFloor.gf2Sq,
    `RhoFloor.Explicit4nAffineDisperserFloor.gf2Pow2m1,
    `RhoFloor.Explicit4nAffineDisperserFloor.symDPStepBits,
    `RhoFloor.Explicit4nAffineDisperserFloor.symDPBits,
    `RhoFloor.Explicit4nAffineDisperserFloor.bskFnBits,
    `RhoFloor.Explicit4nAffineDisperserFloor.monicPolyOfBits,
    `RhoFloor.Explicit4nAffineDisperserFloor.UniversalPairPotential,
    `RhoFloor.Explicit4nAffineDisperserFloor.PureANDChainTripletPotential,
    `RhoFloor.Explicit4nAffineDisperserFloor.FullB2HybridPairTripletPotential,
    `RhoFloor.Explicit4nAffineDisperserFloor.ExtendedLocalPotential
  ]
  let support : List Name := [

  ]
  let headlines : List Name := [
    `RhoFloor.FullB2Beyond3nFloor.affineDisperser_b2_size_ge_3n,
    `RhoFloor.FullB2Beyond3nFloor.affineDisperser_b2_size_ge_4n_minus_8d,
    `RhoFloor.FullB2Beyond3nFloor.mishra_santhanam_4n_minus_10d,
    `RhoFloor.FullB2Beyond3nFloor.exists_func_b2_size_ge_4n_sub_log,
    `RhoFloor.FullB2Beyond3nFloor.walsh_parseval_barrier,
    `RhoFloor.FullB2Beyond3nFloor.bitSurjective_pullback_b2_size_ge_4m_minus_8d,
    `RhoFloor.FullB2Beyond3nFloor.secp256k1_G_on_curve,
    `RhoFloor.FullB2Beyond3nFloor.secp256k1_G2_on_curve,
    `RhoFloor.FullB2Beyond3nFloor.secp256k1_opposite_lsb,
    `RhoFloor.FullB2Beyond3nFloor.secp256k1_multipoint_b2_size_ge_4m_minus_8d,
    `RhoFloor.FullB2Beyond3nFloor.p521_G_on_curve,
    `RhoFloor.FullB2Beyond3nFloor.p521_G2_on_curve,
    `RhoFloor.FullB2Beyond3nFloor.p521_opposite_lsb,
    `RhoFloor.FullB2Beyond3nFloor.p521_multipoint_b2_size_ge_4m_minus_8d,
    `RhoFloor.FullB2Beyond3nFloor.smart11_nonsingular,
    `RhoFloor.FullB2Beyond3nFloor.smart11_anomalous_order,
    `RhoFloor.FullB2Beyond3nFloor.smart11_G_and_G2_witness,
    `RhoFloor.FullB2Beyond3nFloor.smart_anomalous_multipoint_b2_size_ge_4m_minus_8d,
    `RhoFloor.Explicit4nAffineDisperserFloor.explicit_bsk_milestone_gt_3n,
    `RhoFloor.Explicit4nAffineDisperserFloor.explicit_bsk_milestone_gt_3_5n,
    `RhoFloor.Explicit4nAffineDisperserFloor.bskFnBits_b2_size_ge_4n_minus_8d,
    `RhoFloor.Explicit4nAffineDisperserFloor.exists_irred_monicPolyOfBits,
    `RhoFloor.Explicit4nAffineDisperserFloor.explicit_computable_bskBits_asymptotic_4n_sub_4_5,
    `RhoFloor.Explicit4nAffineDisperserFloor.universal_pair_farkas_le_4,
    `RhoFloor.Explicit4nAffineDisperserFloor.universal_pair_farkas_alpha_ge_4,
    `RhoFloor.Explicit4nAffineDisperserFloor.triplet_pure_and_chain_5n_tight,
    `RhoFloor.Explicit4nAffineDisperserFloor.full_b2_hybrid_triplet_barrier_4n,
    `RhoFloor.Explicit4nAffineDisperserFloor.extended_local_potential_barrier_4n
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
