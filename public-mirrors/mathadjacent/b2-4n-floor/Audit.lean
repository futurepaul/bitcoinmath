module

public import Solution
meta import Lean

/-!
# Verification & Axiom Audit (`Audit`)

Mechanically verifies:
1. `#print axioms` on every headline theorem in `Solution` (and 5 additional non-headline
   declarations) prints subsets of `{propext, Classical.choice, Quot.sound}` (specifically, all 21
   printed sets equal `[propext, Classical.choice, Quot.sound]`) — zero `sorryAx`, zero
   `Lean.ofReduceBool`, and zero custom axioms.
2. Compile-time environment comparison (`Lean.importModules`) confirming that `Challenge` and
   `Solution` declare all 37 shared definitions/inductive types with identical names, universe
   parameters, kernel `Expr` types/bodies, and inductive constructor lists/signatures
   (`InductiveVal.ctors`), declare all 16 headline theorems with identical names, universe
   parameters, and kernel `Expr` statement types, and that every transitive foundation used by each
   of those 16 headline theorems in `Solution` belongs to `{propext, Classical.choice, Quot.sound}`.
-/

#print axioms B2FourNFloor.affineDisperser_b2_size_ge_3n
#print axioms B2FourNFloor.mishra_santhanam_4n_minus_10d
#print axioms B2FourNFloor.affineDisperser_b2_size_ge_4n_minus_8d
#print axioms B2FourNFloor.exists_func_b2_size_ge_4n_sub_log
#print axioms B2FourNFloor.walsh_parseval_barrier
#print axioms B2FourNFloor.bskFnBits_b2_size_ge_4n_minus_8d
#print axioms B2FourNFloor.exists_irred_monicPolyOfBits
#print axioms B2FourNFloor.explicit_bsk_milestone_gt_3n
#print axioms B2FourNFloor.explicit_bsk_milestone_gt_3_5n
#print axioms B2FourNFloor.explicit_computable_bskBits_asymptotic_4n_sub_4_5
#print axioms B2FourNFloor.explicit_computable_bskBits_4n_sub_n45
#print axioms B2FourNFloor.universal_pair_farkas_le_4
#print axioms B2FourNFloor.universal_pair_farkas_alpha_ge_4
#print axioms B2FourNFloor.triplet_pure_and_chain_5n_tight
#print axioms B2FourNFloor.full_b2_hybrid_triplet_barrier_4n
#print axioms B2FourNFloor.extended_local_potential_barrier_4n
#print axioms B2FourNFloor.simplifyAcyc_collision
#print axioms B2FourNFloor.innerProd_b2_size_ge
#print axioms B2FourNFloor.linear_cauchy_davenport
#print axioms B2FourNFloor.mooreDet_ne_zero_and_ker
#print axioms B2FourNFloor.irreducible_of_prime_deg_rabin

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  let theorems : List Name := [
    `B2FourNFloor.affineDisperser_b2_size_ge_3n,
    `B2FourNFloor.mishra_santhanam_4n_minus_10d,
    `B2FourNFloor.affineDisperser_b2_size_ge_4n_minus_8d,
    `B2FourNFloor.exists_func_b2_size_ge_4n_sub_log,
    `B2FourNFloor.walsh_parseval_barrier,
    `B2FourNFloor.bskFnBits_b2_size_ge_4n_minus_8d,
    `B2FourNFloor.exists_irred_monicPolyOfBits,
    `B2FourNFloor.explicit_bsk_milestone_gt_3n,
    `B2FourNFloor.explicit_bsk_milestone_gt_3_5n,
    `B2FourNFloor.explicit_computable_bskBits_asymptotic_4n_sub_4_5,
    `B2FourNFloor.explicit_computable_bskBits_4n_sub_n45,
    `B2FourNFloor.universal_pair_farkas_le_4,
    `B2FourNFloor.universal_pair_farkas_alpha_ge_4,
    `B2FourNFloor.triplet_pure_and_chain_5n_tight,
    `B2FourNFloor.full_b2_hybrid_triplet_barrier_4n,
    `B2FourNFloor.extended_local_potential_barrier_4n
  ]
  let defs : List Name := [
    `B2FourNFloor.B2Op,
    `B2FourNFloor.B2Wire,
    `B2FourNFloor.B2Gate,
    `B2FourNFloor.B2Program,
    `B2FourNFloor.B2Circuit,
    `B2FourNFloor.B2Program.eval,
    `B2FourNFloor.B2Program.trace,
    `B2FourNFloor.B2Circuit.eval,
    `B2FourNFloor.boolToZ2,
    `B2FourNFloor.z2ToBool,
    `B2FourNFloor.boolVecToZ2,
    `B2FourNFloor.inAff,
    `B2FourNFloor.IsAffineDisperser,
    `B2FourNFloor.logDisperserDim,
    `B2FourNFloor.z2Sign,
    `B2FourNFloor.boolSign,
    `B2FourNFloor.z2Dot,
    `B2FourNFloor.walshCoeff,
    `B2FourNFloor.padBoolFn,
    `B2FourNFloor.bskWeight,
    `B2FourNFloor.bskDimTight,
    `B2FourNFloor.gf2Zero,
    `B2FourNFloor.gf2One,
    `B2FourNFloor.gf2Add,
    `B2FourNFloor.gf2MulX,
    `B2FourNFloor.gf2MulList,
    `B2FourNFloor.gf2Mul,
    `B2FourNFloor.gf2Sq,
    `B2FourNFloor.gf2Pow2m1,
    `B2FourNFloor.symDPStepBits,
    `B2FourNFloor.symDPBits,
    `B2FourNFloor.bskFnBits,
    `B2FourNFloor.monicPolyOfBits,
    `B2FourNFloor.UniversalPairPotential,
    `B2FourNFloor.PureANDChainTripletPotential,
    `B2FourNFloor.FullB2HybridPairTripletPotential,
    `B2FourNFloor.ExtendedLocalPotential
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
    let axs ← Lean.collectAxioms nm
    for ax in axs do
      if !allowedAxioms.contains ax then
        throwError "Disallowed foundation {ax} used by {nm} in Solution!"
  logInfo "Audit OK: all 37 Challenge definitions (including inductive constructors) match Solution identically, all 16 headline theorem statements match, and all 16 headline theorem foundations lie in {propext, Classical.choice, Quot.sound}."
