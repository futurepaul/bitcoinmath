import Lean
import RhoFloor.Frontier.Track93

open Lean Meta Elab Command
open RhoFloor.Track93 RhoFloor.Track67

set_option pp.deepTerms true in
set_option pp.maxSteps 500000 in
run_meta do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/BRIEF.md"
  let [_, block] := brief.splitOn "### Kernel signatures\n\n```text\n"
    | throwError "Missing signatures"
  let [recorded, _] := block.splitOn "```"
    | throwError "Malformed signatures"
  let mut remaining := recorded
  let mut count := 0
  let cap := `RhoFloor.Track93.track93_master_capstone
  let info ← getConstInfo cap
  let some body := info.value? true | throwError "Missing proof"
  let mut todo := #[body]
  while !todo.isEmpty do
    let pf := todo.back!
    todo := todo.pop
    if pf.isAppOfArity ``And.intro 4 then
      todo := (todo.push pf.appArg!).push pf.appFn!.appArg!
    else
      let .const n _ := pf | throwError "Expected component"
      let ci ← getConstInfo n
      let e := mkConst n (ci.levelParams.map mkLevelParam)
      let fmt := f!"{← ppExpr e} : {← ppExpr ci.type}"
      let signature := fmt.pretty 120 ++ "\n"
      unless remaining.startsWith signature do throwError "BRIEF.md signature mismatch at {n}"
      remaining := (remaining.drop signature.length).toString
      count := count + 1
  unless remaining.isEmpty do throwError "Unexpected extra signature"
  IO.println s!"PASS {count} kernel signatures match BRIEF.md"

private def dependencies (env : Environment) (roots : Array Name) : IO Unit := do
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut base : Array Name := #[]
  let consts := env.checked.get.constants
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := consts.find? n | throw (IO.userError s!"Missing constant {n}")
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | .recInfo v =>
      for r in v.rules do todo := todo ++ r.rhs.getUsedConstants
    | .ctorInfo _ | .quotInfo _ => pure ()
    | _ =>
      unless #[`propext,`Classical.choice,`Quot.sound].contains n do
        throw (IO.userError s!"Unapproved dependency {n}")
      base := base.push n
  unless base.size == 3 do throw (IO.userError "Missing standard assumption")
  IO.println s!"Closure {seen.size} constants, assumptions {base.qsort Name.lt}"

private def isGeneratedHelper (n : Name) : Bool :=
  match n with
  | .str _ s =>
    s.startsWith "eq_" || s.startsWith "_proof_" || s.startsWith "_simp_" ||
    s == "sizeOf_spec" || s == "ofNat_ctorIdx" || s == "brecOn" ||
    s == "injEq" || s.startsWith "noConfusion" || s == "casesOn" ||
    s == "below" || s == "ibelow" || s == "recOn" || s == "inj" ||
    (s == "else_eq" && n.toString.contains "._sparseCasesOn_") || s == "congr_simp" || s.startsWith "_abel_" || s == "eq"
  | _ => false

private def cap := `RhoFloor.Track93.track93_master_capstone
private def umbrella := `RhoFloor.Frontier.Track93

private def leaves (expected : Std.HashSet Name) : MetaM Unit := do
  let info ← getConstInfo cap
  let some body := info.value? true | throwError "No capstone body"
  let mut todo := #[(info.type, body)]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let (ty,pf) := todo.back!
    todo := todo.pop
    if pf.isAppOfArity ``And.intro 4 then
      unless ty.isAppOfArity ``And 2 do throwError "Malformed conjunction"
      todo := todo.push (ty.appFn!.appArg!,pf.appFn!.appArg!)
      todo := todo.push (ty.appArg!,pf.appArg!)
    else
      let .const n _ := pf | throwError "Expected direct proof constant"
      unless expected.contains n do throwError "Unexpected proof {n}"
      if seen.contains n then throwError "Duplicate proof {n}"
      let wanted ← inferType (← mkConstWithFreshMVarLevels n)
      unless ← Meta.isDefEq ty wanted do throwError "Type mismatch {n}"
      unless pf.isConstOf n do throwError "Wrong proof {n}"
      seen := seen.insert n
  for n in expected do
    unless seen.contains n do throwError "Missing proof {n}"
  unless seen.size == expected.size do throwError "Coverage mismatch"
  IO.println s!"PASS direct proof constants and isDefEq {seen.size}/{expected.size}"

/-- Follow kernel types and bodies, including generated intermediates and private proofs.
Imported constants outside the pool cannot depend on declarations in these modules. -/
private def usedDefinitions (env : Environment) (pool : Std.HashSet Name) (root : Name) :
    IO Unit := do
  let consts := env.checked.get.constants
  let mut todo := #[root]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || !pool.contains n then continue
    seen := seen.insert n
    let some ci := consts.find? n | throw (IO.userError s!"Missing constant {n}")
    todo := todo ++ ci.type.getUsedConstants
    if let some v := ci.value? true then todo := todo ++ v.getUsedConstants
  let mut count := 0
  for n in pool do
    let some (.defnInfo _) := consts.find? n | continue
    if (env.getProjectionFnInfo? n).isSome || (declRangeExt.find? env n).isNone then continue
    unless seen.contains n do throw (IO.userError s!"Unreachable definition {n}")
    count := count + 1
  unless count > 0 do throw (IO.userError s!"No ranged definitions for {root}")
  IO.println s!"PASS {count} ranged definitions reachable from {root}"

private def moduleSizes : Array (Name × Array Nat) := #[
  (`RhoFloor.Frontier.Track93, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track93Assembly, #[11,2,13,4,0,6,2]),
  (`RhoFloor.Frontier.Track93Calibration, #[18,5,23,9,0,14,5]),
  (`RhoFloor.Frontier.Track93Collision, #[3,4,7,3,0,3,4]),
  (`RhoFloor.Frontier.Track93Construction, #[7,1,8,5,0,6,1]),
  (`RhoFloor.Frontier.Track93Cycles, #[6,0,6,5,0,5,0]),
  (`RhoFloor.Frontier.Track93DetectEight, #[4,8,12,3,1,4,8]),
  (`RhoFloor.Frontier.Track93Draws, #[15,2,17,9,0,12,2]),
  (`RhoFloor.Frontier.Track93Eight, #[20,21,41,8,0,14,21]),
  (`RhoFloor.Frontier.Track93Energy, #[15,7,22,4,2,10,7]),
  (`RhoFloor.Frontier.Track93Entropy, #[7,20,27,5,10,6,20]),
  (`RhoFloor.Frontier.Track93Events, #[8,4,12,5,0,6,4]),
  (`RhoFloor.Frontier.Track93Failure, #[15,4,19,8,0,12,4]),
  (`RhoFloor.Frontier.Track93Fixed, #[5,1,6,3,0,4,1]),
  (`RhoFloor.Frontier.Track93Geometry, #[11,5,16,5,1,7,5]),
  (`RhoFloor.Frontier.Track93Greedy, #[5,2,7,3,0,4,2]),
  (`RhoFloor.Frontier.Track93Isolation, #[3,2,5,3,0,3,2]),
  (`RhoFloor.Frontier.Track93Log, #[4,1,5,2,0,2,1]),
  (`RhoFloor.Frontier.Track93Matching, #[3,6,9,2,1,2,6]),
  (`RhoFloor.Frontier.Track93Matrix, #[10,0,10,4,0,8,0]),
  (`RhoFloor.Frontier.Track93Means, #[5,12,17,3,0,4,12]),
  (`RhoFloor.Frontier.Track93Pairs, #[5,5,10,4,0,4,4]),
  (`RhoFloor.Frontier.Track93Projection, #[8,2,10,3,0,5,2]),
  (`RhoFloor.Frontier.Track93Ramsey, #[4,5,9,3,1,3,5]),
  (`RhoFloor.Frontier.Track93Rank, #[10,1,11,5,0,7,1]),
  (`RhoFloor.Frontier.Track93Rates, #[7,2,9,4,0,6,2]),
  (`RhoFloor.Frontier.Track93Readings, #[7,4,11,5,0,5,4]),
  (`RhoFloor.Frontier.Track93Retained, #[4,8,12,3,3,4,8]),
  (`RhoFloor.Frontier.Track93Risk, #[3,4,7,3,0,3,4]),
  (`RhoFloor.Frontier.Track93Rows, #[17,7,24,9,0,13,7]),
  (`RhoFloor.Frontier.Track93Savings, #[6,7,13,5,0,5,7]),
  (`RhoFloor.Frontier.Track93Selection, #[10,8,18,4,0,5,8]),
  (`RhoFloor.Frontier.Track93Simplex, #[6,0,6,5,0,6,0]),
  (`RhoFloor.Frontier.Track93Slope, #[9,0,9,8,0,8,0]),
  (`RhoFloor.Frontier.Track93Syndrome, #[5,2,7,5,0,5,2]),
  (`RhoFloor.Frontier.Track93Table, #[9,1,10,5,0,6,1]),
  (`RhoFloor.Frontier.Track93Tail, #[8,7,15,3,3,5,7]),
  (`RhoFloor.Frontier.Track93Tiles, #[17,0,17,8,0,11,0]),
  (`RhoFloor.Frontier.Track93Uniform, #[12,1,13,7,0,9,1])]

private def audit (mods : Array Name) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  let mut distinctNames : Std.HashSet Name := {}
  let mut repeats : Std.HashMap Name Nat := {}
  let consts := env.checked.get.constants
  let mut expected : Std.HashSet Name := {}
  let mut hidden := 0
  let mut helpers := 0
  let mut hiddenThms := 0
  let mut capSeen := false
  IO.println "Module public private total publicSource privateSource publicThmInfo privateThmInfo"
  unless mods.size == moduleSizes.size do throwError "Unexpected inventory"
  for m in mods, row in moduleSizes do
    let some idx := env.getModuleIdx? m | throwError "Missing {m}"
    let data := env.header.moduleData[idx.toNat]!
    unless data.constNames.size == data.constants.size && !data.constNames.isEmpty do
      throwError "Incomplete module {m}"
    let mut pub := 0
    let mut priv := 0
    let mut gen := 0
    let mut hiddenInfo := 0
    for i in [:data.constNames.size] do
      let n := data.constNames[i]!
      let ci := data.constants[i]!
      let some canonical := consts.find? n | throwError "Missing kernel name {n}"
      unless ci.type == canonical.type && ci.value? true == canonical.value? true do
        throwError "Conflicting kernel declaration {n}"
      if distinctNames.contains n then
        repeats := repeats.insert n (repeats.getD n 1 + 1)
      distinctNames := distinctNames.insert n
      let .thmInfo _ := ci | continue
      let source := (Lean.declRangeExt.find? env n).isSome
      if isPrivateName n then
        hiddenInfo := hiddenInfo + 1
        if source then priv := priv + 1
      else if source && (env.getProjectionFnInfo? n).isSome then
        gen := gen + 1
      else if source then
        pub := pub + 1
        if m == umbrella then
          unless n == cap && !capSeen do throwError "Extra umbrella theorem {n}"
          capSeen := true
        else
          if expected.contains n then throwError "Duplicate source declaration {n}"
          expected := expected.insert n
      else
        unless isGeneratedHelper n do throwError "Unclassified public theorem {n}"
        gen := gen + 1
    let total := data.constNames.size
    let num := (data.constNames.filter isPrivateName).size
    unless row == (m, #[total-num,num,total,pub,priv,pub+gen,hiddenInfo]) do
      throwError "Module inventory changed at {m}"
    roots := roots ++ data.constNames
    hidden := hidden + num
    hiddenThms := hiddenThms + priv
    helpers := helpers + gen
    IO.println s!"{m} {total-num} {num} {total} {pub} {priv} {pub+gen} {hiddenInfo}"
  unless capSeen do throwError "No umbrella"
  for m in env.header.moduleNames do
    if m.toString.startsWith umbrella.toString && !mods.contains m then
      throwError "Imported module outside inventory {m}"
  IO.println s!"PASS {mods.size} modules {roots.size} entries {roots.size-hidden} public {hidden} private, {distinctNames.size} distinct kernel names"
  for n in repeats.keysArray.qsort Name.lt do
    IO.println s!"Repeated {n} ×{repeats.getD n 0} with identical types and bodies"
  IO.println s!"PASS {expected.size} source components + 1 capstone, {hiddenThms} private source theorems, {helpers} public helpers"
  leaves expected
  usedDefinitions env distinctNames cap
  dependencies env roots

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let mut mods := #[]
  for entry in ← System.FilePath.readDir "RhoFloor/Frontier" do
    if entry.fileName.startsWith "Track93" && entry.fileName.endsWith ".lean" then
      mods := mods.push (Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString)
  mods := mods.qsort fun a b => a.toString < b.toString
  let imports := mods.map fun m => ({ module := m, importAll := true } : Lean.Import)
  let env ← Lean.importModules imports {} (trustLevel := 0) (level := .private)
  let _ ← (audit mods).toIO { fileName := "Audit.lean", fileMap := default } { env := env }

-- Check the standalone program in the elaborator environment before --run imports the library.
run_cmd do
  -- The elaborator reference covers only the keyword. Reparse this command to include
  -- its body and trailing comments, then require the parser to have exhausted the file.
  let some pos := (← getRef).getPos? | throwError "Missing audit position"
  let some tail := (← getRef).getTailPos? | throwError "Missing audit tail"
  let source := (← getFileMap).source
  let suffix := (tail.extract source source.rawEndPos)
  let env ← getEnv
  match Parser.runParserCategory env `term suffix with
  | .error msg => throwError "Expected a single final body {msg}"
  | .ok _ => pure ()
  let input := Parser.mkInputContext source (← getFileName)
  let pm := { env := env, options := ← getOptions : Parser.ParserModuleContext }
  let (cmd, state, errors) := Parser.parseCommand input pm { pos } {}
  let some last := cmd.getTailPos? | throwError "No final position"
  let endState := Parser.whitespace.run input pm (Parser.getTokenTable env)
    ((Parser.mkParserState source).setPos last)
  unless !endState.hasError && input.atEnd endState.pos do
    throwError "Unexpected content after audit"
  unless !errors.hasErrors && input.atEnd state.pos do
    throwError "Audit must be the final command"
  let locals := env.checked.get.constants.map₂.toList.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
