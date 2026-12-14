module

public import Solution
meta import Lean

/-!
Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all foundations of every shared definition, inductive type & constructor,
structure projection, sorry-free model theorem/instance, and all 20 headline theorems
(matching `comparator.json` 1-to-1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms P521Sweep.p521_cubic_ne_zero
#print axioms P521Sweep.p521_generator_avg_maj_thr_and_signRank_unconditional
#print axioms P521Sweep.p521_generator_avg_tc0_depth2_ge_30_unconditional
#print axioms P521Sweep.sum_norm_indicatorFourierSum_fin_truncated_le
#print axioms P521Sweep.abs_sum_fin_shift_quadraticChar_eval_truncated_le
#print axioms P521Sweep.murogaWeightBound_32_le_86600T
#print axioms P521Sweep.p521_unconditional_singleKey_exp_floors_396_124
#print axioms P521Sweep.p521_unconditional_singleKey_exp_floors_396_125
#print axioms P521Sweep.p521_isValidP521X_unbounded_majOfLTF_gt_2pow56
#print axioms P521Sweep.p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33
#print axioms P521Sweep.p521_n_sub_one_gt_router_cutoffs
#print axioms P521Sweep.p521_xonly_non_antisym_rat_bank_floor
#print axioms P521Sweep.p521_xonly_non_antisym_poly_bank_floor
#print axioms P521Sweep.p521_xonly_shared_poly_wire_mobius_floor
#print axioms P521Sweep.p521_xonly_shared_poly_wire_affine_floor
#print axioms P521Sweep.p521_xonly_mobius_floor_2pow320
#print axioms P521Sweep.p521_xonly_poly_floor_2pow320
#print axioms P521Sweep.p521_shared_poly_wire_floors_2pow320
#print axioms P521Sweep.p521_xonly_router_floors_2pow256
#print axioms P521Sweep.track26_p521_unconditional_sweep_master

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `P521Sweep.p521_cubic_ne_zero,
    `P521Sweep.p521_generator_avg_maj_thr_and_signRank_unconditional,
    `P521Sweep.p521_generator_avg_tc0_depth2_ge_30_unconditional,
    `P521Sweep.sum_norm_indicatorFourierSum_fin_truncated_le,
    `P521Sweep.abs_sum_fin_shift_quadraticChar_eval_truncated_le,
    `P521Sweep.murogaWeightBound_32_le_86600T,
    `P521Sweep.p521_unconditional_singleKey_exp_floors_396_124,
    `P521Sweep.p521_unconditional_singleKey_exp_floors_396_125,
    `P521Sweep.p521_isValidP521X_unbounded_majOfLTF_gt_2pow56,
    `P521Sweep.p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33,
    `P521Sweep.p521_n_sub_one_gt_router_cutoffs,
    `P521Sweep.p521_xonly_non_antisym_rat_bank_floor,
    `P521Sweep.p521_xonly_non_antisym_poly_bank_floor,
    `P521Sweep.p521_xonly_shared_poly_wire_mobius_floor,
    `P521Sweep.p521_xonly_shared_poly_wire_affine_floor,
    `P521Sweep.p521_xonly_mobius_floor_2pow320,
    `P521Sweep.p521_xonly_poly_floor_2pow320,
    `P521Sweep.p521_shared_poly_wire_floors_2pow320,
    `P521Sweep.p521_xonly_router_floors_2pow256,
    `P521Sweep.track26_p521_unconditional_sweep_master
  ]
  let definitionNames : List Name := [
    `P521Sweep.shortWeierstrass,
    `P521Sweep.affPointX,
    `P521Sweep.affPointY,
    `P521Sweep.affPointEquivOption,
    `P521Sweep.p521_p,
    `P521Sweep.p521_a,
    `P521Sweep.p521_b,
    `P521Sweep.p521_n,
    `P521Sweep.p521_Gx,
    `P521Sweep.p521_Gy,
    `P521Sweep.p521_curve,
    `P521Sweep.p521_affCurve,
    `P521Sweep.p521_G,
    `P521Sweep.Cube,
    `P521Sweep.encodeNat,
    `P521Sweep.decodeNat,
    `P521Sweep.splitLowBits,
    `P521Sweep.boolSign,
    `P521Sweep.boolSignMatrix,
    `P521Sweep.SignRealizes,
    `P521Sweep.signRank,
    `P521Sweep.UPPProtocol,
    `P521Sweep.UPPProtocol.acceptProb,
    `P521Sweep.UPPProtocol.successProb,
    `P521Sweep.UPPProtocol.Computes,
    `P521Sweep.UPPProtocol.depth,
    `P521Sweep.UPPProtocol.leafCount,
    `P521Sweep.evalLTF,
    `P521Sweep.linSum,
    `P521Sweep.RealLTF,
    `P521Sweep.RealLTF.w,
    `P521Sweep.RealLTF.θ,
    `P521Sweep.RealLTF.eval,
    `P521Sweep.Depth2ThrCircuit,
    `P521Sweep.Depth2ThrCircuit.bottom,
    `P521Sweep.Depth2ThrCircuit.top,
    `P521Sweep.Depth2ThrCircuit.eval,
    `P521Sweep.Depth2MajCircuit,
    `P521Sweep.Depth2MajCircuit.bottom,
    `P521Sweep.Depth2MajCircuit.threshold,
    `P521Sweep.Depth2MajCircuit.eval,
    `P521Sweep.evalThSRealLTF,
    `P521Sweep.evalMajSRealLTF,
    `P521Sweep.murogaCoordBound,
    `P521Sweep.murogaWeightBound,
    `P521Sweep.weightedSum,
    `P521Sweep.TC0Layer,
    `P521Sweep.TC0Layer.inputs,
    `P521Sweep.TC0Layer.threshold,
    `P521Sweep.TC0Layer.eval,
    `P521Sweep.TC0DAG,
    `P521Sweep.TC0Circuit,
    `P521Sweep.TC0DAG.size,
    `P521Sweep.TC0DAG.evalWire,
    `P521Sweep.TC0Circuit.eval,
    `P521Sweep.indicatorFourierSum,
    `P521Sweep.swCurve,
    `P521Sweep.swAffCurve,
    `P521Sweep.swPtX,
    `P521Sweep.swPtY,
    `P521Sweep.p521_G_sw,
    `P521Sweep.swValidPred,
    `P521Sweep.swValidSet,
    `P521Sweep.swEvenYDlog,
    `P521Sweep.swLsbAtGen,
    `P521Sweep.isValidP521XNat,
    `P521Sweep.isValidP521XBool,
    `P521Sweep.p521SplitSignMatrix,
    `P521Sweep.swCubic,
    `P521Sweep.swReduceA,
    `P521Sweep.swReduceB,
    `P521Sweep.IsXOnlyRouter,
    `P521Sweep.RoutedRatBank,
    `P521Sweep.RoutedRatBank.route,
    `P521Sweep.RoutedRatBank.num,
    `P521Sweep.RoutedRatBank.den,
    `P521Sweep.RoutedRatBank.BranchDegreeLe,
    `P521Sweep.RoutedRatBank.SolvesExactECDLP,
    `P521Sweep.RoutedRatBank.IsUsedBucket,
    `P521Sweep.tracePoly,
    `P521Sweep.SharedPolyWireCircuit,
    `P521Sweep.SharedPolyWireCircuit.route,
    `P521Sweep.SharedPolyWireCircuit.wire,
    `P521Sweep.SharedPolyWireCircuit.coeffA,
    `P521Sweep.SharedPolyWireCircuit.coeffB,
    `P521Sweep.SharedPolyWireCircuit.coeffC,
    `P521Sweep.SharedPolyWireCircuit.coeffD,
    `P521Sweep.SharedPolyWireCircuit.toRatBank,
    `P521Sweep.SharedPolyWireCircuit.IsAffine
  ]
  let modelThms : List Name := [
    `P521Sweep.affPointFintype,
    `P521Sweep.shortWeierstrass_equation_iff,
    `P521Sweep.shortWeierstrass_negY,
    `P521Sweep.shortWeierstrass_addX,
    `P521Sweep.shortWeierstrass_addY,
    `P521Sweep.p521_p_prime,
    `P521Sweep.instFactP521PPrime,
    `P521Sweep.p521_n_ne_zero,
    `P521Sweep.instNeZeroP521N,
    `P521Sweep.p521_curve_Δ_ne_zero,
    `P521Sweep.p521_G_equation,
    `P521Sweep.p521_G_nonsingular,
    `P521Sweep.p521_G_ne_zero
  ]
  let checkAxiomsIn (env : Environment) (label : String) (nm : Name) : CommandElabM Unit := do
    let axs ← withoutModifyingEnv do
      setEnv env
      Lean.collectAxioms nm
    for ax in axs do
      unless allowedAxioms.contains ax do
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
          checkAxiomsIn envS "Solution" ctor
          checkAxiomsIn envC "Challenge" ctor
    | .defnInfo _, .defnInfo _ => pure ()
    | _, _ => throwError "Unexpected declaration kind for {nm}"
    checkAxiomsIn envS "Solution" nm
    checkAxiomsIn envC "Challenge" nm
  for nm in modelThms do
    let some ciC := envC.find? nm
      | throwError "Missing model theorem/instance in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing model theorem/instance in Solution: {nm}"
    unless ciC.levelParams == ciS.levelParams && ciC.type == ciS.type do
      throwError "Universe parameters or type differ for model theorem/instance {nm}"
    checkAxiomsIn envS "Solution" nm
    checkAxiomsIn envC "Challenge" nm
  for nm in theoremNames do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or type differ for theorem {nm}"
    checkAxiomsIn envS "Solution" nm
  logInfo s!"Audit OK: all {definitionNames.length} Challenge definitions (matching comparator.json 1-to-1, including all inductive constructors & structure projections), all {modelThms.length} sorry-free model theorems/instances, and all {theoremNames.length} headline theorem_names (matching comparator.json 1-to-1) match Solution identically, and all audited Solution foundations lie strictly in {allowedAxioms}."
