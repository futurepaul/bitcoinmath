module

public import Solution
meta import Lean

/-! Compare the independently compiled interfaces and check the kernel axioms of every headline. -/

#print axioms RazborovSmolenskyAC0p.ac0p_parity_exponential_lower_bound
#print axioms RazborovSmolenskyAC0p.ac0pDAG_parity_exponential_lower_bound
#print axioms RazborovSmolenskyAC0p.parity_not_in_ac0p
#print axioms RazborovSmolenskyAC0p.ac0_2_mod3_exponential_lower_bound
#print axioms RazborovSmolenskyAC0p.mod3_not_in_ac0_2
#print axioms RazborovSmolenskyAC0p.ac0_2_maj_exponential_lower_bound
#print axioms RazborovSmolenskyAC0p.maj_not_in_ac0_2
#print axioms RazborovSmolenskyAC0p.mul_n_not_in_ac0p
#print axioms RazborovSmolenskyAC0p.mul_n_in_ac0_2
#print axioms RazborovSmolenskyAC0p.intAdd_in_ac0
#print axioms RazborovSmolenskyAC0p.intMul_not_in_ac0p
#print axioms RazborovSmolenskyAC0p.intMul_not_in_ac0_2

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  let theorems : List Name := [
    `RazborovSmolenskyAC0p.ac0p_parity_exponential_lower_bound,
    `RazborovSmolenskyAC0p.ac0pDAG_parity_exponential_lower_bound,
    `RazborovSmolenskyAC0p.parity_not_in_ac0p,
    `RazborovSmolenskyAC0p.ac0_2_mod3_exponential_lower_bound,
    `RazborovSmolenskyAC0p.mod3_not_in_ac0_2,
    `RazborovSmolenskyAC0p.ac0_2_maj_exponential_lower_bound,
    `RazborovSmolenskyAC0p.maj_not_in_ac0_2,
    `RazborovSmolenskyAC0p.mul_n_not_in_ac0p,
    `RazborovSmolenskyAC0p.mul_n_in_ac0_2,
    `RazborovSmolenskyAC0p.intAdd_in_ac0,
    `RazborovSmolenskyAC0p.intMul_not_in_ac0p,
    `RazborovSmolenskyAC0p.intMul_not_in_ac0_2
  ]
  let defs : List Name := [
    `RazborovSmolenskyAC0p.modqBool,
    `RazborovSmolenskyAC0p.AC0pCircuit,
    `RazborovSmolenskyAC0p.AC0pCircuit.eval,
    `RazborovSmolenskyAC0p.AC0pCircuit.evalList,
    `RazborovSmolenskyAC0p.AC0pCircuit.size,
    `RazborovSmolenskyAC0p.AC0pCircuit.sizeList,
    `RazborovSmolenskyAC0p.AC0pCircuit.depth,
    `RazborovSmolenskyAC0p.AC0pCircuit.depthList,
    `RazborovSmolenskyAC0p.AC0Circuit,
    `RazborovSmolenskyAC0p.AC0Circuit.eval,
    `RazborovSmolenskyAC0p.AC0Circuit.evalList,
    `RazborovSmolenskyAC0p.AC0Circuit.size,
    `RazborovSmolenskyAC0p.AC0Circuit.sizeList,
    `RazborovSmolenskyAC0p.AC0Circuit.depth,
    `RazborovSmolenskyAC0p.AC0Circuit.depthList,
    `RazborovSmolenskyAC0p.hammingWeight,
    `RazborovSmolenskyAC0p.modqFn,
    `RazborovSmolenskyAC0p.parityFn,
    `RazborovSmolenskyAC0p.mod3Fn,
    `RazborovSmolenskyAC0p.majFn,
    `RazborovSmolenskyAC0p.DAGWire,
    `RazborovSmolenskyAC0p.DAGGate,
    `RazborovSmolenskyAC0p.AC0pDAG,
    `RazborovSmolenskyAC0p.AC0pDAG.evalWire,
    `RazborovSmolenskyAC0p.AC0pDAG.evalGate,
    `RazborovSmolenskyAC0p.AC0pDAG.evalGateIdx,
    `RazborovSmolenskyAC0p.AC0pDAG.eval,
    `RazborovSmolenskyAC0p.AC0pDAG.size,
    `RazborovSmolenskyAC0p.AC0pDAG.wireDepth,
    `RazborovSmolenskyAC0p.AC0pDAG.gateDepth,
    `RazborovSmolenskyAC0p.AC0pDAG.depthGateIdx,
    `RazborovSmolenskyAC0p.AC0pDAG.depth,
    `RazborovSmolenskyAC0p.polyMulBit,
    `RazborovSmolenskyAC0p.mulFnBit,
    `RazborovSmolenskyAC0p.mulBitAC02Term,
    `RazborovSmolenskyAC0p.mulBitAC02Circuit,
    `RazborovSmolenskyAC0p.bitsToNat,
    `RazborovSmolenskyAC0p.intAddBit,
    `RazborovSmolenskyAC0p.intAddFnBit,
    `RazborovSmolenskyAC0p.varA,
    `RazborovSmolenskyAC0p.varB,
    `RazborovSmolenskyAC0p.carryAC0Circuit,
    `RazborovSmolenskyAC0p.xor3AC0Circuit,
    `RazborovSmolenskyAC0p.intAddAC0Circuit,
    `RazborovSmolenskyAC0p.intMulBit,
    `RazborovSmolenskyAC0p.intMulFnBit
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
  logInfo "Audit OK: all 46 Challenge definitions (including inductive constructors) and 12 headline theorems match Solution identically, and all headline foundations lie in {propext, Classical.choice, Quot.sound}."
