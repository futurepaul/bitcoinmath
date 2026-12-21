import Solution

/-! Run from the submission root. Audit the compiled proof before comparing every
statement to the actual source of the challenge. Missing theorems are errors. -/
open Lean Meta Elab Command
open ReadKDeMorganInfluence

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut theorems := 0
  let mut bad := 0
  let mut used : Array Name := #[]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (n, info) in env.constants.toList do
    let publicName := (privateToUserName? n).getD n
    if (`ReadKDeMorganInfluence).isPrefixOf publicName then
      count := count + 1
      if info matches .thmInfo _ then theorems := theorems + 1
      for ax in ← collectAxioms n do
        if !used.contains ax then used := used.push ax
        if !allowed.contains ax then
          bad := bad + 1
          logError m!"{n} depends on forbidden axiom {ax}"
  logInfo m!"declarations = {count}, theorems = {theorems}, axioms = {used}, offending_axioms = {bad}"
  unless count > 0 && bad == 0 do throwError "axiom audit failed"

run_cmd do
  let challenge ← IO.FS.readFile "Challenge.lean"
  let solution ← IO.FS.readFile "Solution.lean"
  let blocks := challenge.splitOn "\ntheorem "
  unless blocks.length == 5 do throwError "expected four challenge theorems"
  unless solution.startsWith (blocks.headD "") do throwError "definitions differ from Challenge.lean"
  let expected := ["read_k_totalInfluence_upper", "valiant_read_one_exact_lower",
    "valiant_read_two_exact_lower", "sublogarithmic_read_asymptotic"]
  for block in blocks.tail, short in expected do
    let head := short ++ " :"
    unless block.startsWith head do throwError "expected theorem {short}"
    let parts := (block.drop head.length).toString.splitOn ":= by\n  sorry"
    unless parts.length == 2 do throwError "cannot isolate type for {short}"
    let .ok stx := Parser.runParserCategory (← getEnv) `term (parts.headD "")
      | throwError "cannot parse type for {short}"
    let n := Name.str `ReadKDeMorganInfluence short
    let some (.thmInfo th) := (← getEnv).find? n
      | logError m!"missing theorem {n}"
        continue
    liftTermElabM do
      let type ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let type ← instantiateMVars type
      unless !type.hasMVar && type == th.type do
        throwError "signature mismatch for {n}\nexpected {type}\nfound {th.type}"
      logInfo m!"{n} exact signature, axioms = {← collectAxioms n}"
