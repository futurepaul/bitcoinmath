module

public import Solution
meta import Lean

/-! Compare declaration signatures and values and verify transitive proof foundations. -/

#print axioms CrossingWidthFreeFermion.crossing_hwy_width_lower_bound
#print axioms CrossingWidthFreeFermion.crossing_decomp_rate_floor_half
#print axioms CrossingWidthFreeFermion.crossing_width_exact_N3_gt_3
#print axioms CrossingWidthFreeFermion.crossing_orthogonal_wall_rho_one
#print axioms CrossingWidthFreeFermion.crossing_nonnegative_wall_rho_one
#print axioms CrossingWidthFreeFermion.crossing_frobenius_cancellation_energy_floor
#print axioms CrossingWidthFreeFermion.rational_locality_mode_density_lower_bound
#print axioms CrossingWidthFreeFermion.strict_partition_sqrt_entropy_floor
#print axioms CrossingWidthFreeFermion.free_fermion_unimodular_vandermonde
#print axioms CrossingWidthFreeFermion.anthropic_boson_vanishes_mod_p
#print axioms CrossingWidthFreeFermion.swap_1bit_nilpotent_iff_char2
#print axioms CrossingWidthFreeFermion.octonion_N7_char3_chernoff_rate_bound
#print axioms CrossingWidthFreeFermion.crossing_rate_complete_hierarchy

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  let theorems : List Name := [
    `CrossingWidthFreeFermion.crossing_hwy_width_lower_bound,
    `CrossingWidthFreeFermion.crossing_decomp_rate_floor_half,
    `CrossingWidthFreeFermion.crossing_width_exact_N3_gt_3,
    `CrossingWidthFreeFermion.crossing_orthogonal_wall_rho_one,
    `CrossingWidthFreeFermion.crossing_nonnegative_wall_rho_one,
    `CrossingWidthFreeFermion.crossing_frobenius_cancellation_energy_floor,
    `CrossingWidthFreeFermion.rational_locality_mode_density_lower_bound,
    `CrossingWidthFreeFermion.strict_partition_sqrt_entropy_floor,
    `CrossingWidthFreeFermion.free_fermion_unimodular_vandermonde,
    `CrossingWidthFreeFermion.anthropic_boson_vanishes_mod_p,
    `CrossingWidthFreeFermion.swap_1bit_nilpotent_iff_char2,
    `CrossingWidthFreeFermion.octonion_N7_char3_chernoff_rate_bound,
    `CrossingWidthFreeFermion.crossing_rate_complete_hierarchy
  ]
  let defs : List Name := [
    `CrossingWidthFreeFermion.crossingTensor,
    `CrossingWidthFreeFermion.rowFlat,
    `CrossingWidthFreeFermion.colFlat,
    `CrossingWidthFreeFermion.HasFactorRank,
    `CrossingWidthFreeFermion.frobInner,
    `CrossingWidthFreeFermion.frobNormSq,
    `CrossingWidthFreeFermion.swap1BitDiff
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
    if (`CrossingWidthFreeFermion).isPrefixOf (privateToUserName name) then names.push name else names
  for name in declarations do
    let axs ← Lean.collectAxioms name
    for ax in axs do
      if !allowedAxioms.contains ax then
        throwError "Disallowed foundation {ax} used by {name} in Solution!"
  logInfo "Audit OK: 7 shared declarations and 13 headline theorems match exactly. All proof foundations lie in {propext, Classical.choice, Quot.sound}."
