module

public import Solution
meta import Lean

/-! Compare declaration signatures and values and verify transitive proof foundations. -/

#print axioms AlgebraicRigidityIPS.legendreHankelF2_superlog_rigidity_any_delta
#print axioms AlgebraicRigidityIPS.circulantLegendreToeplitzF2_superlog_rigidity_any_delta
#print axioms AlgebraicRigidityIPS.tensor3_quad_f2_cp_superlog_rigidity
#print axioms AlgebraicRigidityIPS.bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional
#print axioms AlgebraicRigidityIPS.bounty4b_goldreich4_resxor_width_omega_m
#print axioms AlgebraicRigidityIPS.goldreich4_resxor_complete
#print axioms AlgebraicRigidityIPS.wave37_mac_resxor_entropy_and_bounty4b_master
#print axioms AlgebraicRigidityIPS.mignon_ressayre_hessian_lb_any_field
#print axioms AlgebraicRigidityIPS.hc4_exact_det_lb_f2
#print axioms AlgebraicRigidityIPS.orderOblivious_roabp_ipsLin_exp_lb_f2
#print axioms AlgebraicRigidityIPS.wave36b_hybrid_swap_fmm_and_bounty4b_master

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  let theorems : List Name := [
    `AlgebraicRigidityIPS.legendreHankelF2_superlog_rigidity_any_delta,
    `AlgebraicRigidityIPS.circulantLegendreToeplitzF2_superlog_rigidity_any_delta,
    `AlgebraicRigidityIPS.tensor3_quad_f2_cp_superlog_rigidity,
    `AlgebraicRigidityIPS.bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional,
    `AlgebraicRigidityIPS.bounty4b_goldreich4_resxor_width_omega_m,
    `AlgebraicRigidityIPS.goldreich4_resxor_complete,
    `AlgebraicRigidityIPS.wave37_mac_resxor_entropy_and_bounty4b_master,
    `AlgebraicRigidityIPS.mignon_ressayre_hessian_lb_any_field,
    `AlgebraicRigidityIPS.hc4_exact_det_lb_f2,
    `AlgebraicRigidityIPS.orderOblivious_roabp_ipsLin_exp_lb_f2,
    `AlgebraicRigidityIPS.wave36b_hybrid_swap_fmm_and_bounty4b_master
  ]
  let defs : List Name := [
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.add,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.coeff,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.coeff_add,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.coeff_eq_one_iff,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.coeff_mul,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.coeff_one,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.coeff_smul,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.coeff_zero,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.const,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.deg,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.ext_coeff,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.instAdd,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.instCommRing,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.instModuleZModOfNatNat,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.instMul,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.instNeg,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.instOne,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.instSMulZModOfNatNat,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.instSub,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.instZero,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.monomial,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.mul,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.mulCoeff,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.mulCoeff_eq_univ_sum,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.one,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.smulF2,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.var,
    `AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.zero,
    `AlgebraicRigidityIPS.BooleanPolynomials.DualLinear,
    `AlgebraicRigidityIPS.BooleanPolynomials.DualLinear.eval,
    `AlgebraicRigidityIPS.BooleanPolynomials.SplitBranchSyzygyTree,
    `AlgebraicRigidityIPS.BooleanPolynomials.SplitBranchSyzygyTree.depth,
    `AlgebraicRigidityIPS.BooleanPolynomials.SyzygyDegDCert,
    `AlgebraicRigidityIPS.BooleanPolynomials.pinPoly,
    `AlgebraicRigidityIPS.BooleanPolynomials.quadToBoolPoly,
    `AlgebraicRigidityIPS.DeterminantsAndIPS.AnyOrderRoABP,
    `AlgebraicRigidityIPS.DeterminantsAndIPS.HasExactDet,
    `AlgebraicRigidityIPS.DeterminantsAndIPS.K2mEdge,
    `AlgebraicRigidityIPS.DeterminantsAndIPS.ObliviousVar,
    `AlgebraicRigidityIPS.DeterminantsAndIPS.affineMatrixPoly,
    `AlgebraicRigidityIPS.DeterminantsAndIPS.hc4ZeroWitness,
    `AlgebraicRigidityIPS.DeterminantsAndIPS.hessianMatrix,
    `AlgebraicRigidityIPS.DeterminantsAndIPS.obliviousAxiomsF2,
    `AlgebraicRigidityIPS.DeterminantsAndIPS.obliviousFAxiomsF2,
    `AlgebraicRigidityIPS.DeterminantsAndIPS.obliviousG0F2,
    `AlgebraicRigidityIPS.Expansion.Goldreich4Spec,
    `AlgebraicRigidityIPS.Expansion.Goldreich4Spec.nbrs,
    `AlgebraicRigidityIPS.Expansion.Goldreich4Spec.toPrinter,
    `AlgebraicRigidityIPS.Expansion.Goldreich4Spec.vars,
    `AlgebraicRigidityIPS.Expansion.IsGoldreich4BoundaryExpander,
    `AlgebraicRigidityIPS.HybridSwap.deltaInt,
    `AlgebraicRigidityIPS.HybridSwap.id1Bit,
    `AlgebraicRigidityIPS.HybridSwap.singlet1Bit,
    `AlgebraicRigidityIPS.HybridSwap.swap1Bit,
    `AlgebraicRigidityIPS.HybridSwap.swapColRank,
    `AlgebraicRigidityIPS.HybridSwap.swapRowRank,
    `AlgebraicRigidityIPS.HybridSwap.ttnBits,
    `AlgebraicRigidityIPS.LocalMaps.BeamNullCert,
    `AlgebraicRigidityIPS.LocalMaps.QuadPrinter,
    `AlgebraicRigidityIPS.LocalMaps.QuadPrinter.Avoids,
    `AlgebraicRigidityIPS.LocalMaps.QuadPrinter.eval,
    `AlgebraicRigidityIPS.LocalMaps.QuadPrinter.subst,
    `AlgebraicRigidityIPS.LocalMaps.SplitBranchTree,
    `AlgebraicRigidityIPS.LocalMaps.SplitBranchTree.depth,
    `AlgebraicRigidityIPS.LocalMaps.f2_add_self,
    `AlgebraicRigidityIPS.LocalMaps.f2_eq_zero_or_one,
    `AlgebraicRigidityIPS.LocalMaps.goldreich4Printer,
    `AlgebraicRigidityIPS.LocalMaps.upperPairs,
    `AlgebraicRigidityIPS.PolynomialCalculus.IsPCValid,
    `AlgebraicRigidityIPS.PolynomialCalculus.NSProof,
    `AlgebraicRigidityIPS.PolynomialCalculus.NSProof.degree,
    `AlgebraicRigidityIPS.PolynomialCalculus.PCProof,
    `AlgebraicRigidityIPS.PolynomialCalculus.PCProof.monomialSize,
    `AlgebraicRigidityIPS.PolynomialCalculus.PCProof.varDegree,
    `AlgebraicRigidityIPS.PolynomialCalculus.PCStep,
    `AlgebraicRigidityIPS.PolynomialCalculus.polyVarDegree,
    `AlgebraicRigidityIPS.PolynomialModels.CutRoABP,
    `AlgebraicRigidityIPS.PolynomialModels.CutRoABP.evalBool,
    `AlgebraicRigidityIPS.PolynomialModels.IPSLinRefutation,
    `AlgebraicRigidityIPS.PolynomialModels.boolToRing,
    `AlgebraicRigidityIPS.PolynomialModels.hcPolyF2,
    `AlgebraicRigidityIPS.PolynomialModels.hcSum,
    `AlgebraicRigidityIPS.ResXor.IPVec,
    `AlgebraicRigidityIPS.ResXor.ResXorClause,
    `AlgebraicRigidityIPS.ResXor.ResXorClause.satisfied,
    `AlgebraicRigidityIPS.ResXor.ResXorLit,
    `AlgebraicRigidityIPS.ResXor.ResXorLit.falsityPoly,
    `AlgebraicRigidityIPS.ResXor.ResXorLit.satisfied,
    `AlgebraicRigidityIPS.ResXor.ResXorProof,
    `AlgebraicRigidityIPS.ResXor.ResXorProof.maxPolyDeg,
    `AlgebraicRigidityIPS.ResXor.ResXorProof.maxWidth,
    `AlgebraicRigidityIPS.ResXor.ResXorStep,
    `AlgebraicRigidityIPS.ResXor.clauseFalsityPoly,
    `AlgebraicRigidityIPS.ResXor.embedPosHom,
    `AlgebraicRigidityIPS.ResXor.evenLiteralIndex_lt,
    `AlgebraicRigidityIPS.ResXor.goldreich4MvPin,
    `AlgebraicRigidityIPS.ResXor.goldreich4PCAxioms,
    `AlgebraicRigidityIPS.ResXor.goldreich4PCRAxioms,
    `AlgebraicRigidityIPS.ResXor.goldreich4PCRProbAxioms,
    `AlgebraicRigidityIPS.ResXor.ipFiber,
    `AlgebraicRigidityIPS.ResXor.ipGadget,
    `AlgebraicRigidityIPS.ResXor.oddLiteralIndex_lt,
    `AlgebraicRigidityIPS.ResXor.pcrAxioms,
    `AlgebraicRigidityIPS.ResXor.pcrTwinAxioms,
    `AlgebraicRigidityIPS.ResXor.signZ2,
    `AlgebraicRigidityIPS.Rigidity.HasCPRankLe3,
    `AlgebraicRigidityIPS.Rigidity.IrredQuad,
    `AlgebraicRigidityIPS.Rigidity.circulantLegendreToeplitzF2,
    `AlgebraicRigidityIPS.Rigidity.exists_lowCPRank3_approx,
    `AlgebraicRigidityIPS.Rigidity.exists_lowRank_approx,
    `AlgebraicRigidityIPS.Rigidity.instFintypeIrredQuad,
    `AlgebraicRigidityIPS.Rigidity.legendreHankelF2,
    `AlgebraicRigidityIPS.Rigidity.matHammingDist,
    `AlgebraicRigidityIPS.Rigidity.matrixRigidity,
    `AlgebraicRigidityIPS.Rigidity.polyLegendreMatrix,
    `AlgebraicRigidityIPS.Rigidity.tensor3CPRigidity,
    `AlgebraicRigidityIPS.Rigidity.tensor3HammingDist,
    `AlgebraicRigidityIPS.Rigidity.tensor3QuadF2
  ]
  for nm in defs do
    let some ciC := envC.find? nm
      | throwError "Missing definition in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing definition in Solution: {nm}"
    if ciC.levelParams != ciS.levelParams then
      throwError "Universe parameter mismatch for {nm}"
    if ciC.type != ciS.type then
      throwError "Type mismatch for definition {nm}"
    if ciC.value? != ciS.value? then
      throwError "Value mismatch for definition {nm}"
    match ciC, ciS with
    | .inductInfo ivC, .inductInfo ivS =>
        if ivC.numParams != ivS.numParams || ivC.numIndices != ivS.numIndices ||
            ivC.ctors != ivS.ctors then
          throwError "Inductive metadata/constructor list mismatch for {nm}"
        for ctorNm in ivC.ctors do
          let some ctorC := envC.find? ctorNm
            | throwError "Missing constructor in Challenge: {ctorNm}"
          let some ctorS := envS.find? ctorNm
            | throwError "Missing constructor in Solution: {ctorNm}"
          if ctorC.levelParams != ctorS.levelParams || ctorC.type != ctorS.type then
            throwError "Constructor mismatch for {ctorNm}"
    | .inductInfo _, _ | _, .inductInfo _ =>
        throwError "Declaration kind mismatch for {nm}"
    | _, _ => pure ()
  for nm in theorems do
    let some ciC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    if ciC.levelParams != ciS.levelParams then
      throwError "Universe parameter mismatch for theorem {nm}"
    if ciC.type != ciS.type then
      throwError "Statement type mismatch between Challenge and Solution for {nm}"
  let declarations := envS.constants.fold (init := #[]) fun names name _ =>
    if (`AlgebraicRigidityIPS).isPrefixOf (privateToUserName name) then names.push name else names
  for name in declarations do
    let axs ← Lean.collectAxioms name
    for ax in axs do
      if !allowedAxioms.contains ax then
        throwError "Disallowed foundation {ax} used by {name} in Solution!"
  logInfo "Audit OK: 119 shared declarations and 11 headline theorems match exactly. All proof foundations lie in {propext, Classical.choice, Quot.sound}."
